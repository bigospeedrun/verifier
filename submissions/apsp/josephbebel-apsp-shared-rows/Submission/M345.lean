module

public import Submission.M110
public import Submission.M118
public import Submission.M13
public import Submission.M138
public import Submission.M142
public import Submission.M162
public import Submission.M167
public import Submission.M193
public import Submission.M196
public meta import Submission.M3
public import Submission.M50
public import Submission.M66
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
# Shared-rows 2.8532298: S1b-0, band ⇐ batches: the math (`ModSr2BandBatchMath`)

Prefix `sr2bbl`. `L = log₂ N ≥ 1`, `eX = srDyadicExpExact L X` (the spec words).

* `sr2bblEb c eB ew eG = min (c + ew − eB) (ew − eG − 1)` (truncated): the band shift, with
  `Kd' ≤ 2^c < 2 Kd'`. `sr2bbl_shift` (`ζ ≤ w − G`), `sr2bbl_kd` (`Kd' ≤ N^{B − w + ζ + η_b}`).
* `sr2bbl_M`: `2^{eR − eb} ≤ N^{R − ζ + η_b}` (groups per batch). `sr2bbl_cap`:
  `2^{eA} + capA ≤ N^{A + η_b}` (reads per group: closed once `≥ 2^{eA}`).
* `sr2bbl_nb_le`, `sr2bbl_nb_real`: the number of batches is at most
  `8192 N^{2η_s} (1 + nReads · Kd / N^{F − w})`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The band shift and the caps -/

/-- The band shift exponent `clamp(c − (eB − ew), 0, ew − eG − 1)`. -/
def sr2bblEb (c eB ew eG : ℕ) : ℕ := min (c + ew - eB) (ew - eG - 1)

theorem sr2bbl_exch {N : ℕ} (hL : 1 ≤ Nat.log2 N) (e : ℕ) :
    srExchRate N e = (e : ℚ) / (Nat.log2 N : ℚ) := by
  unfold srExchRate
  push_cast
  rw [max_eq_right (by exact_mod_cast hL : (1 : ℚ) ≤ (Nat.log2 N : ℚ))]

/-- `ζ = eb / L ≤ w − G`. -/
theorem sr2bbl_shift {N : ℕ} (hL : 1 ≤ Nat.log2 N) {w G : ℚ} (hG : 0 ≤ G) (hGw : G < w)
    (c eB : ℕ) :
    srExchRate N (sr2bblEb c eB (srDyadicExpExact (Nat.log2 N) w)
      (srDyadicExpExact (Nat.log2 N) G)) ≤ w - G := by
  set L := Nat.log2 N
  rw [show srExchRate N _ = _ from sr2bbl_exch hL _]
  change _ / (L : ℚ) ≤ _
  have hw0 : 0 ≤ w := by linarith
  have h1 := srDyadicExpExact_le_mul L hw0
  have h2 := srDyadicExpExact_ge_sub L hG
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  rw [div_le_iff₀ hLq]
  set eb := sr2bblEb c eB (srDyadicExpExact L w) (srDyadicExpExact L G)
  have hb : eb ≤ srDyadicExpExact L w - srDyadicExpExact L G - 1 := min_le_right _ _
  have hle : (eb : ℝ) ≤ (L : ℝ) * w - L * G := by
    rcases Nat.eq_zero_or_pos eb with h0 | hpos
    · rw [h0]; push_cast
      have hLr : (0 : ℝ) ≤ L := by positivity
      have : (G : ℝ) ≤ w := by exact_mod_cast hGw.le
      nlinarith
    · have : eb + 1 + srDyadicExpExact L G ≤ srDyadicExpExact L w := by omega
      have : (eb : ℝ) + 1 + srDyadicExpExact L G ≤ srDyadicExpExact L w := by exact_mod_cast this
      linarith
  have : ((eb : ℚ) : ℝ) ≤ (((w - G) * L : ℚ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- `Kd ≤ N^{B − w + ζ + η_b}`, from `Kd ≤ 2^c` or `Kd ≤ numJ ≤ N^{B − G + η_s}`. -/
theorem sr2bbl_kd {N : ℕ} (hL : 1 ≤ Nat.log2 N) {B w G ηs ηb : ℚ} (hG : 0 ≤ G) (hGw : G < w)
    (hwB : w < B) (hηs : 0 ≤ ηs) (hηb1 : 1 ≤ (Nat.log2 N : ℚ) * ηb)
    (hηb2 : 2 ≤ (Nat.log2 N : ℚ) * (ηb - ηs)) {Kd c : ℕ} (hc : Kd ≤ 2 ^ c)
    (hJ : Kd ≤ srExpSizeExact N (B - G + ηs)) :
    Kd ≤ srExpSizeExact N (B - w + srExchRate N (sr2bblEb c (srDyadicExpExact (Nat.log2 N) B)
      (srDyadicExpExact (Nat.log2 N) w) (srDyadicExpExact (Nat.log2 N) G)) + ηb) := by
  set L := Nat.log2 N with hLdef
  have hw0 : 0 ≤ w := by linarith
  have hB0 : 0 ≤ B := by linarith
  set eB := srDyadicExpExact L B
  set ew := srDyadicExpExact L w
  set eG := srDyadicExpExact L G
  set eb := sr2bblEb c eB ew eG with heb
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hηb0 : 0 ≤ ηb := by
    by_contra h; push_neg at h
    have : (L : ℚ) * ηb < 0 := mul_neg_of_pos_of_neg hLq h
    linarith
  have hz : srExchRate N eb = (eb : ℚ) / L := by rw [sr2bbl_exch hL eb]
  set r := B - w + srExchRate N eb + ηb with hr
  have hr0 : 0 ≤ r := by
    rw [hr, hz]; have : (0 : ℚ) ≤ (eb : ℚ) / L := by positivity
    linarith
  have hLr : (L : ℝ) * (r : ℝ) = ((L * (B - w) + eb + L * ηb : ℚ) : ℝ) := by
    rw [hr, hz]; push_cast; field_simp
  have eB1 := srDyadicExpExact_le_mul L hB0
  have ew1 := srDyadicExpExact_ge_sub L hw0
  have eG1 := srDyadicExpExact_le_mul L hG
  have h1 : (1 : ℝ) ≤ (L : ℝ) * ηb := by exact_mod_cast hηb1
  have h2 : (2 : ℝ) ≤ (L : ℝ) * (ηb - ηs) := by exact_mod_cast hηb2
  unfold srExpSizeExact
  rcases le_total (c + ew - eB) (ew - eG - 1) with hcase | hcase
  · have hebv : eb = c + ew - eB := by rw [heb, sr2bblEb, min_eq_left hcase]
    have hebr : ((c : ℝ) + ew - eB) ≤ eb := by
      have : c + ew ≤ (c + ew - eB) + eB := by omega
      have : ((c : ℕ) : ℝ) + ew ≤ ((c + ew - eB : ℕ) : ℝ) + eB := by exact_mod_cast this
      rw [hebv]; linarith
    have : c ≤ srDyadicExpExact L r := by
      rw [srDyadicExpExact_ge_iff L c hr0, hLr]
      push_cast at eB1 ew1 h1 ⊢
      nlinarith
    exact hc.trans (Nat.pow_le_pow_right (by norm_num) this)
  · have hebv : eb = ew - eG - 1 := by rw [heb, sr2bblEb, min_eq_right hcase]
    have hebr : ((ew : ℝ) - eG - 1) ≤ eb := by
      have : ew ≤ (ew - eG - 1) + eG + 1 := by omega
      have : ((ew : ℕ) : ℝ) ≤ ((ew - eG - 1 : ℕ) : ℝ) + eG + 1 := by exact_mod_cast this
      rw [hebv]; linarith
    have hs0 : 0 ≤ B - G + ηs := by linarith
    have : srDyadicExpExact L (B - G + ηs) ≤ srDyadicExpExact L r := by
      rw [srDyadicExpExact_ge_iff L _ hr0, hLr]
      have h0 := srDyadicExpExact_le_mul L hs0
      have ew2 := srDyadicExpExact_le_mul L hw0
      have eG2 := srDyadicExpExact_ge_sub L hG
      push_cast at h0 eB1 ew1 eG1 h1 h2 ew2 eG2 ⊢
      nlinarith
    exact hJ.trans (Nat.pow_le_pow_right (by norm_num) this)

/-- Groups per batch: `2^{eR − eb} ≤ N^{R − ζ + η_b}`. -/
theorem sr2bbl_M {N : ℕ} (hL : 1 ≤ Nat.log2 N) {R ηb : ℚ} (hR : 0 ≤ R) (hηb : 0 ≤ ηb) (eb : ℕ) :
    2 ^ (srDyadicExpExact (Nat.log2 N) R - eb) ≤
      srExpSizeExact N (R - srExchRate N eb + ηb) := by
  set L := Nat.log2 N
  unfold srExpSizeExact
  apply Nat.pow_le_pow_right (by norm_num)
  rcases le_total (srDyadicExpExact L R) eb with h | h
  · rw [Nat.sub_eq_zero_of_le h]; exact Nat.zero_le _
  · have hR1 := srDyadicExpExact_le_mul L hR
    have hz : srExchRate N eb = (eb : ℚ) / L := by rw [sr2bbl_exch hL eb]
    have hLq : (0 : ℚ) < L := by exact_mod_cast hL
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    have hr0 : 0 ≤ R - srExchRate N eb + ηb := by
      rw [hz]
      have : (eb : ℚ) ≤ L * R := by
        have : ((eb : ℚ) : ℝ) ≤ ((L * R : ℚ) : ℝ) := by
          push_cast; exact le_trans (by exact_mod_cast h) hR1
        exact_mod_cast this
      have : (eb : ℚ) / L ≤ R := by rw [div_le_iff₀ hLq]; linarith
      linarith
    rw [srDyadicExpExact_ge_iff L _ hr0, hz]
    have e1 : ((srDyadicExpExact L R - eb : ℕ) : ℝ) = (srDyadicExpExact L R : ℝ) - eb := by
      push_cast [h]; ring
    rw [e1]
    push_cast
    have : (L : ℝ) * ((eb : ℝ) / L) = eb := by field_simp
    have hηr : (0 : ℝ) ≤ ηb := by exact_mod_cast hηb
    have h3 : (0 : ℝ) ≤ (L : ℝ) * ηb := by positivity
    have h4 : (L : ℝ) * ((R : ℝ) - eb / L + ηb) = L * R - L * ((eb : ℝ) / L) + L * ηb := by ring
    rw [h4]; linarith

/-- Reads per group: `2^{eA} + capA ≤ N^{A + η_b}`. -/
theorem sr2bbl_cap {N : ℕ} {A ηs ηb : ℚ} (hA : 0 ≤ A) (hηs : 0 ≤ ηs)
    (hηb1 : 1 ≤ (Nat.log2 N : ℚ) * ηb) (hηb2 : 1 ≤ (Nat.log2 N : ℚ) * (ηb - ηs)) {capA : ℕ}
    (hcap : capA ≤ srExpSizeExact N (A + ηs)) :
    2 ^ srDyadicExpExact (Nat.log2 N) A + capA ≤ srExpSizeExact N (A + ηb) := by
  set L := Nat.log2 N
  have hηb0 : 0 ≤ ηb := by
    have : (0 : ℚ) ≤ L := by positivity
    nlinarith
  have hb0 : 0 ≤ A + ηb := by linarith
  have hs0 : 0 ≤ A + ηs := by linarith
  have h1 := srDyadicExpExact_le_mul L hA
  have h2 := srDyadicExpExact_le_mul L hs0
  have i1 : (1 : ℝ) ≤ (L : ℝ) * ηb := by exact_mod_cast hηb1
  have i2 : (1 : ℝ) ≤ (L : ℝ) * (ηb - ηs) := by exact_mod_cast hηb2
  have a1 : srDyadicExpExact L A + 1 ≤ srDyadicExpExact L (A + ηb) := by
    rw [srDyadicExpExact_ge_iff L _ hb0]; push_cast at h1 i1 ⊢; nlinarith
  have a2 : srDyadicExpExact L (A + ηs) + 1 ≤ srDyadicExpExact L (A + ηb) := by
    rw [srDyadicExpExact_ge_iff L _ hb0]; push_cast at h2 i2 ⊢; nlinarith
  change capA ≤ 2 ^ srDyadicExpExact L (A + ηs) at hcap
  change 2 ^ srDyadicExpExact L A + capA ≤ 2 ^ srDyadicExpExact L (A + ηb)
  have p1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) a1
  have p2 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) a2
  rw [pow_succ] at p1 p2
  have : 2 ^ srDyadicExpExact L (A + ηb) = 2 ^ (srDyadicExpExact L (A + ηb) - 1 + 1) := by
    congr 1; omega
  rw [this, pow_succ] at p1 p2 ⊢
  have p1' := Nat.le_of_mul_le_mul_right p1 (by norm_num)
  have p2' := Nat.le_of_mul_le_mul_right p2 (by norm_num)
  omega

/-! ## 2. The number of batches -/

/-- `nb ≤ 2 + numR / 2^{eR} + nReads · 2^{eb} / (2^{eA} 2^{eR})`. -/
theorem sr2bbl_nb_le {nb M ng gr ga eb eA eR numR nR : ℕ} (hM0 : 0 < M)
    (hM : 2 ^ eR ≤ M * 2 ^ eb) (hnb : nb * M ≤ ng + M) (hng : ng ≤ 1 + gr + ga)
    (hgr : gr * 2 ^ eb ≤ numR) (hga : ga * 2 ^ eA ≤ nR) :
    (nb : ℝ) ≤ 2 + (numR : ℝ) / 2 ^ eR + (nR : ℝ) * 2 ^ eb / (2 ^ eA * 2 ^ eR) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have hMr' : ((2 : ℝ) ^ eR) ≤ M * 2 ^ eb := by exact_mod_cast hM
  have hnbr : (nb : ℝ) * M ≤ ng + M := by exact_mod_cast hnb
  have hngr : (ng : ℝ) ≤ 1 + gr + ga := by exact_mod_cast hng
  have hgrr : (gr : ℝ) * 2 ^ eb ≤ numR := by exact_mod_cast hgr
  have hgar : (ga : ℝ) * 2 ^ eA ≤ nR := by exact_mod_cast hga
  have hR : (0 : ℝ) < 2 ^ eR := by positivity
  have hA : (0 : ℝ) < 2 ^ eA := by positivity
  have hb : (0 : ℝ) < 2 ^ eb := by positivity
  have hgr0 : (0 : ℝ) ≤ gr := by positivity
  have hga0 : (0 : ℝ) ≤ ga := by positivity
  have t1 : (gr : ℝ) ≤ M * ((numR : ℝ) / 2 ^ eR) := by
    rw [mul_div_assoc', le_div_iff₀ hR]
    calc (gr : ℝ) * 2 ^ eR ≤ gr * (M * 2 ^ eb) := mul_le_mul_of_nonneg_left hMr' hgr0
      _ = M * (gr * 2 ^ eb) := by ring
      _ ≤ M * numR := mul_le_mul_of_nonneg_left hgrr hMr.le
  have t2 : (ga : ℝ) ≤ M * ((nR : ℝ) * 2 ^ eb / (2 ^ eA * 2 ^ eR)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    calc (ga : ℝ) * (2 ^ eA * 2 ^ eR) ≤ ga * 2 ^ eA * (M * 2 ^ eb) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hMr' (by positivity)
      _ = M * 2 ^ eb * (ga * 2 ^ eA) := by ring
      _ ≤ M * 2 ^ eb * nR := mul_le_mul_of_nonneg_left hgar (by positivity)
      _ = M * (nR * 2 ^ eb) := by ring
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have : (nb : ℝ) * M ≤ M * (2 + (numR : ℝ) / 2 ^ eR + (nR : ℝ) * 2 ^ eb / (2 ^ eA * 2 ^ eR)) := by
    nlinarith
  nlinarith

/-- The number of batches in powers of `N`. -/
theorem sr2bbl_nb_real {N : ℕ} (hN : 1 ≤ N) {R A B w ηs : ℚ} (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hw : 0 ≤ w) (hηs : 0 ≤ ηs) (hR3 : R ≤ 3) (hA3 : A ≤ 3) (hB3 : B ≤ 3)
    {numR nR capA Kd c eb : ℕ}
    (hnumR : numR ≤ srExpSizeExact N (R + ηs)) (hcapA : capA ≤ srExpSizeExact N (A + ηs))
    (hnR : nR ≤ numR * capA) (hc : 2 ^ c ≤ 2 * Kd)
    (heb : eb = 0 ∨ 2 ^ eb * 2 ^ srDyadicExpExact (Nat.log2 N) B ≤
      2 ^ c * 2 ^ srDyadicExpExact (Nat.log2 N) w) :
    2 + (numR : ℝ) / 2 ^ srDyadicExpExact (Nat.log2 N) R +
        (nR : ℝ) * 2 ^ eb / (2 ^ srDyadicExpExact (Nat.log2 N) A *
          2 ^ srDyadicExpExact (Nat.log2 N) R) ≤
      8192 * (N : ℝ) ^ (2 * (ηs : ℝ)) *
        (1 + (nR : ℝ) * Kd / (N : ℝ) ^ (((R + A + B - w : ℚ) : ℝ))) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  -- lower bounds `2^{eX} ≥ N^X / 16`
  have low : ∀ X : ℚ, 0 ≤ X → X ≤ 3 →
      (N : ℝ) ^ (X : ℝ) ≤ 16 * (2 : ℝ) ^ srDyadicExpExact (Nat.log2 N) X := by
    intro X h0 h3
    have h := srExpSizeExact_ge_rpow hN h0
    unfold srExpSizeExact at h
    push_cast at h
    have h4 : (2 : ℝ) ^ ((X : ℝ) + 1) ≤ 16 := by
      have : (2 : ℝ) ^ ((X : ℝ) + 1) ≤ 2 ^ ((4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (X : ℝ) ≤ 3 := by exact_mod_cast h3
          linarith)
      norm_num at this; exact this
    have hp : (0 : ℝ) < 2 ^ ((X : ℝ) + 1) := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp] at h
    have hq : (0 : ℝ) ≤ 2 ^ srDyadicExpExact (Nat.log2 N) X := by positivity
    calc (N : ℝ) ^ (X : ℝ) ≤ 2 ^ srDyadicExpExact (Nat.log2 N) X * 2 ^ ((X : ℝ) + 1) := h
      _ ≤ 2 ^ srDyadicExpExact (Nat.log2 N) X * 16 := mul_le_mul_of_nonneg_left h4 hq
      _ = _ := by ring
  have lR := low R hR hR3
  have lA := low A hA hA3
  have lB := low B hB hB3
  have uR : (numR : ℝ) ≤ (N : ℝ) ^ (R : ℝ) * (N : ℝ) ^ (ηs : ℝ) := by
    rw [← Real.rpow_add hN0]
    have := srExpSizeExact_le_rpow hN (show 0 ≤ R + ηs by linarith)
    push_cast at this
    exact le_trans (by exact_mod_cast hnumR) this
  have uA : (capA : ℝ) ≤ (N : ℝ) ^ (A : ℝ) * (N : ℝ) ^ (ηs : ℝ) := by
    rw [← Real.rpow_add hN0]
    have := srExpSizeExact_le_rpow hN (show 0 ≤ A + ηs by linarith)
    push_cast at this
    exact le_trans (by exact_mod_cast hcapA) this
  have uw : (2 : ℝ) ^ srDyadicExpExact (Nat.log2 N) w ≤ (N : ℝ) ^ (w : ℝ) := by
    have := srExpSizeExact_le_rpow hN hw
    unfold srExpSizeExact at this
    exact_mod_cast this
  have h2s : (N : ℝ) ^ (2 * (ηs : ℝ)) = (N : ℝ) ^ (ηs : ℝ) * (N : ℝ) ^ (ηs : ℝ) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have hF : (N : ℝ) ^ (((R + A + B - w : ℚ) : ℝ)) =
      (N : ℝ) ^ (R : ℝ) * (N : ℝ) ^ (A : ℝ) * (N : ℝ) ^ (B : ℝ) / (N : ℝ) ^ (w : ℝ) := by
    push_cast
    rw [Real.rpow_sub hN0, Real.rpow_add hN0, Real.rpow_add hN0]
  have hNs1 : 1 ≤ (N : ℝ) ^ (ηs : ℝ) := Real.one_le_rpow hN1 (by exact_mod_cast hηs)
  have NR : (0 : ℝ) < (N : ℝ) ^ (R : ℝ) := by positivity
  have NA : (0 : ℝ) < (N : ℝ) ^ (A : ℝ) := by positivity
  have NB : (0 : ℝ) < (N : ℝ) ^ (B : ℝ) := by positivity
  have Nw : (0 : ℝ) < (N : ℝ) ^ (w : ℝ) := by positivity
  have hnRr : (nR : ℝ) ≤ numR * capA := by exact_mod_cast hnR
  have hcr : (2 : ℝ) ^ c ≤ 2 * Kd := by exact_mod_cast hc
  have heb' : eb = 0 ∨ (2 : ℝ) ^ eb * 2 ^ srDyadicExpExact (Nat.log2 N) B ≤
      2 ^ c * 2 ^ srDyadicExpExact (Nat.log2 N) w := by
    rcases heb with h | h
    · exact Or.inl h
    · exact Or.inr (by exact_mod_cast h)
  have aw0 : (0 : ℝ) < 2 ^ srDyadicExpExact (Nat.log2 N) w := by positivity
  rw [h2s, hF]
  clear h2s hF hnR hc heb low hnumR hcapA
  generalize (N : ℝ) ^ (R : ℝ) = PR at *
  generalize (N : ℝ) ^ (A : ℝ) = PA at *
  generalize (N : ℝ) ^ (B : ℝ) = PB at *
  generalize (N : ℝ) ^ (w : ℝ) = Pw at *
  generalize (N : ℝ) ^ (ηs : ℝ) = Ns at *
  generalize (2 : ℝ) ^ srDyadicExpExact (Nat.log2 N) R = aR at *
  generalize (2 : ℝ) ^ srDyadicExpExact (Nat.log2 N) A = aA at *
  generalize (2 : ℝ) ^ srDyadicExpExact (Nat.log2 N) B = aB at *
  generalize (2 : ℝ) ^ srDyadicExpExact (Nat.log2 N) w = aw at *
  have aR0 : 0 < aR := by linarith
  have aA0 : 0 < aA := by linarith
  have aB0 : 0 < aB := by linarith
  have nR0 : (0 : ℝ) ≤ nR := by positivity
  have numR0 : (0 : ℝ) ≤ numR := by positivity
  have K0 : (0 : ℝ) ≤ Kd := by positivity
  have Ns0 : 0 ≤ Ns := by linarith
  have t1 : (numR : ℝ) / aR ≤ 16 * Ns := by
    rw [div_le_iff₀ aR0]
    have := mul_le_mul_of_nonneg_right lR Ns0
    nlinarith
  have hP : 0 < PR * PA * PB := by positivity
  have hXX : 0 ≤ (nR : ℝ) * Kd / (PR * PA * PB / Pw) :=
    div_nonneg (by positivity) (div_pos hP Nw).le
  have t2 : (nR : ℝ) * 2 ^ eb / (aA * aR) ≤
      256 * (Ns * Ns) + 8192 * ((nR : ℝ) * Kd / (PR * PA * PB / Pw)) := by
    have hX : 0 ≤ 8192 * ((nR : ℝ) * Kd / (PR * PA * PB / Pw)) := by linarith
    rcases heb' with h0 | hle
    · rw [h0, pow_zero, mul_one, div_le_iff₀ (by positivity)]
      have e1 : (nR : ℝ) ≤ PR * Ns * (PA * Ns) :=
        hnRr.trans (mul_le_mul uR uA (by positivity) (by positivity))
      have e2 : PR * PA ≤ 256 * (aA * aR) := by
        have := mul_le_mul lR lA NA.le (by positivity); nlinarith
      have e3 : PR * Ns * (PA * Ns) = (PR * PA) * (Ns * Ns) := by ring
      have e4 := mul_le_mul_of_nonneg_right e2 (mul_nonneg Ns0 Ns0)
      have e5 : 0 ≤ 8192 * ((nR : ℝ) * Kd / (PR * PA * PB / Pw)) * (aA * aR) :=
        mul_nonneg hX (mul_pos aA0 aR0).le
      nlinarith
    · have hbw : (2 : ℝ) ^ eb * aB ≤ 2 * Kd * Pw :=
        hle.trans (mul_le_mul hcr uw aw0.le (by positivity))
      have e : (nR : ℝ) * Kd / (PR * PA * PB / Pw) = (nR : ℝ) * Kd * Pw / (PR * PA * PB) := by
        field_simp
      rw [e]
      have key : (nR : ℝ) * 2 ^ eb / (aA * aR) ≤ 8192 * ((nR : ℝ) * Kd * Pw / (PR * PA * PB)) := by
        rw [div_le_iff₀ (by positivity), show 8192 * ((nR : ℝ) * Kd * Pw / (PR * PA * PB)) *
          (aA * aR) = 8192 * (nR : ℝ) * Kd * Pw * (aA * aR) / (PR * PA * PB) by ring,
          le_div_iff₀ hP]
        have hABR : PR * PA * PB ≤ 4096 * (aA * aR * aB) := by
          have := mul_le_mul (mul_le_mul lR lA NA.le (by positivity)) lB NB.le (by positivity)
          nlinarith
        have f1 := mul_le_mul_of_nonneg_left hABR (show 0 ≤ (nR : ℝ) * 2 ^ eb by positivity)
        have f2 := mul_le_mul_of_nonneg_left hbw (show 0 ≤ (nR : ℝ) * (aA * aR) by positivity)
        nlinarith
      have : 0 ≤ 256 * (Ns * Ns) := by positivity
      linarith
  have hNN : Ns ≤ Ns * Ns := by nlinarith
  have hNN1 : 1 ≤ Ns * Ns := by nlinarith
  have : 8192 * (Ns * Ns) * (1 + (nR : ℝ) * Kd / (PR * PA * PB / Pw)) =
      8192 * (Ns * Ns) + 8192 * (Ns * Ns) * ((nR : ℝ) * Kd / (PR * PA * PB / Pw)) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_right hNN1 (show 0 ≤ 8192 * ((nR : ℝ) * Kd / (PR * PA * PB / Pw)) by linarith)
  nlinarith

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Shared-rows 2.8532298: S1b-0, the greedy two-cap grouping (`ModSr2BandBatchGroup`)

Prefix `sr2bbl`. The rows `0 .. numR` are cut greedily into groups: a group is closed before the
next row once it has `pb = 2^eb` rows or at least `capE = 2^{eA}` reads. Groups have at most `pb`
rows and at most `capE + capA` reads (`capA` bounds the reads of a row), and every closed group but
the last was closed by rows or by reads (`Sr2bblGroups.count`).

* `Sr2bblGInv`, `sr2bbl_ginv_keep`, `sr2bbl_ginv_close`, `sr2bbl_ginv_final_*`: the math.
* `sr2bblGBody` (args `[numR, E_OFF, pb, capE, GS, IDS]`): writes `GS[0..ng]` and the identity
  `IDS[q] = q` (`q < numR`), returns `ng`. `sr2bbl_group_meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The math -/

/-- Group boundaries `gs 0 = 0 < … < gs ng = numR`. -/
structure Sr2bblGroups (eOff : ℕ → ℕ) (numR pb capR capE : ℕ) (gs : ℕ → ℕ) (ng : ℕ) : Prop where
  zero : gs 0 = 0
  last : gs ng = numR
  smono : ∀ g < ng, gs g < gs (g + 1)
  rows : ∀ g < ng, gs (g + 1) - gs g ≤ pb
  reads : ∀ g < ng, eOff (gs (g + 1)) - eOff (gs g) ≤ capR
  count : ∃ gr ga, ng ≤ 1 + gr + ga ∧ gr * pb ≤ numR ∧ ga * capE ≤ eOff numR

theorem Sr2bblGroups.ge_self {eOff : ℕ → ℕ} {numR pb capR capE : ℕ} {gs : ℕ → ℕ} {ng : ℕ}
    (h : Sr2bblGroups eOff numR pb capR capE gs ng) : ∀ g ≤ ng, g ≤ gs g := by
  intro g hg
  induction g with
  | zero => exact Nat.zero_le _
  | succ g ih => have := h.smono g (by omega); have := ih (by omega); omega

theorem Sr2bblGroups.mono_le {eOff : ℕ → ℕ} {numR pb capR capE : ℕ} {gs : ℕ → ℕ} {ng : ℕ}
    (h : Sr2bblGroups eOff numR pb capR capE gs ng) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ ng) :
    gs i ≤ gs j := by
  induction j with
  | zero => rw [Nat.le_zero.mp hij]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h' | h'
    · rw [h']
    · exact (ih (by omega) (by omega)).trans (h.smono j (by omega)).le

theorem Sr2bblGroups.ng_le {eOff : ℕ → ℕ} {numR pb capR capE : ℕ} {gs : ℕ → ℕ} {ng : ℕ}
    (h : Sr2bblGroups eOff numR pb capR capE gs ng) : ng ≤ numR := by
  have := h.ge_self ng le_rfl; rw [h.last] at this; exact this

/-- The greedy grouping after the rows `< j`: closed groups `gs 0 .. gs ng`, the open group of
`cntR` rows and `cntE` reads. -/
structure Sr2bblGInv (eOff : ℕ → ℕ) (pb capE capA : ℕ) (gs : ℕ → ℕ) (ng j cntR cntE : ℕ) :
    Prop where
  zero : gs 0 = 0
  top : gs ng + cntR = j
  smono : ∀ g < ng, gs g < gs (g + 1)
  rows : ∀ g < ng, gs (g + 1) - gs g ≤ pb
  reads : ∀ g < ng, eOff (gs (g + 1)) - eOff (gs g) ≤ capE + capA
  cR : cntR ≤ pb
  cE : cntE + eOff (gs ng) = eOff j
  cEle : cntE ≤ capE + capA
  count : ∃ gr ga, ng ≤ gr + ga ∧ gr * pb ≤ gs ng ∧ ga * capE ≤ eOff (gs ng)

section math

variable {eOff : ℕ → ℕ} {pb capE capA : ℕ}

theorem sr2bbl_ginv_zero : Sr2bblGInv eOff pb capE capA (fun _ => 0) 0 0 0 0 :=
  ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), Nat.zero_le _, by simp, Nat.zero_le _,
    ⟨0, 0, le_rfl, by simp, by simp⟩⟩

theorem sr2bbl_ginv_keep {gs : ℕ → ℕ} {ng j cR cE : ℕ}
    (h : Sr2bblGInv eOff pb capE capA gs ng j cR cE) (hmono : eOff j ≤ eOff (j + 1))
    (hlen : eOff (j + 1) ≤ eOff j + capA) (h1 : cR ≠ pb) (h2 : cE < capE) :
    Sr2bblGInv eOff pb capE capA gs ng (j + 1) (cR + 1) (cE + (eOff (j + 1) - eOff j)) :=
  { zero := h.zero
    top := by have := h.top; omega
    smono := h.smono
    rows := h.rows
    reads := h.reads
    cR := by have := h.cR; omega
    cE := by have := h.cE; omega
    cEle := by omega
    count := h.count }

theorem sr2bbl_ginv_close {gs : ℕ → ℕ} {ng j cR cE : ℕ}
    (h : Sr2bblGInv eOff pb capE capA gs ng j cR cE) (hpb : 1 ≤ pb) (hcap : 1 ≤ capE)
    (hmono : eOff j ≤ eOff (j + 1)) (hlen : eOff (j + 1) ≤ eOff j + capA)
    (hc : cR = pb ∨ capE ≤ cE) :
    Sr2bblGInv eOff pb capE capA (Function.update gs (ng + 1) j) (ng + 1) (j + 1) 1
      (eOff (j + 1) - eOff j) := by
  have ht := h.top
  have hE := h.cE
  have hR1 : 1 ≤ cR := by
    rcases hc with hc | hc
    · omega
    · by_contra h0
      have : cR = 0 := by omega
      rw [this, Nat.add_zero] at ht
      rw [ht] at hE
      omega
  have u1 : ∀ g, g ≠ ng + 1 → Function.update gs (ng + 1) j g = gs g :=
    fun g hg => Function.update_of_ne hg _ _
  have u2 : Function.update gs (ng + 1) j (ng + 1) = j := by simp
  refine
    { zero := by rw [u1 0 (by omega)]; exact h.zero
      top := by rw [u2]
      smono := ?_
      rows := ?_
      reads := ?_
      cR := hpb
      cE := by rw [u2]; omega
      cEle := by omega
      count := ?_ }
  · intro g hg
    rw [u1 g (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hg | rfl
    · rw [u1 (g + 1) (by omega)]; exact h.smono g hg
    · rw [u2]; omega
  · intro g hg
    rw [u1 g (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hg | rfl
    · rw [u1 (g + 1) (by omega)]; exact h.rows g hg
    · rw [u2]; have := h.cR; omega
  · intro g hg
    rw [u1 g (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hg | rfl
    · rw [u1 (g + 1) (by omega)]; exact h.reads g hg
    · rw [u2]; have := h.cEle; omega
  · obtain ⟨gr, ga, h1, h2, h3⟩ := h.count
    rw [u2]
    rcases hc with hc | hc
    · refine ⟨gr + 1, ga, by omega, ?_, by omega⟩
      rw [Nat.succ_mul]; omega
    · refine ⟨gr, ga + 1, by omega, by omega, ?_⟩
      rw [Nat.succ_mul]; omega

theorem sr2bbl_ginv_final_pos {gs : ℕ → ℕ} {ng n cR cE : ℕ}
    (h : Sr2bblGInv eOff pb capE capA gs ng n cR cE) (hc : 0 < cR) :
    Sr2bblGroups eOff n pb (capE + capA) capE (Function.update gs (ng + 1) n) (ng + 1) := by
  have ht := h.top
  have hE := h.cE
  have u1 : ∀ g, g ≠ ng + 1 → Function.update gs (ng + 1) n g = gs g :=
    fun g hg => Function.update_of_ne hg _ _
  have u2 : Function.update gs (ng + 1) n (ng + 1) = n := by simp
  refine
    { zero := by rw [u1 0 (by omega)]; exact h.zero
      last := u2
      smono := ?_
      rows := ?_
      reads := ?_
      count := ?_ }
  · intro g hg
    rw [u1 g (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hg | rfl
    · rw [u1 (g + 1) (by omega)]; exact h.smono g hg
    · rw [u2]; omega
  · intro g hg
    rw [u1 g (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hg | rfl
    · rw [u1 (g + 1) (by omega)]; exact h.rows g hg
    · rw [u2]; have := h.cR; omega
  · intro g hg
    rw [u1 g (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hg | rfl
    · rw [u1 (g + 1) (by omega)]; exact h.reads g hg
    · rw [u2]; have := h.cEle; omega
  · obtain ⟨gr, ga, h1, h2, h3⟩ := h.count
    exact ⟨gr, ga, by omega, by omega, by omega⟩

theorem sr2bbl_ginv_final_zero {gs : ℕ → ℕ} {ng n cE : ℕ}
    (h : Sr2bblGInv eOff pb capE capA gs ng n 0 cE) :
    Sr2bblGroups eOff n pb (capE + capA) capE gs ng := by
  have ht := h.top
  have hE := h.cE
  rw [Nat.add_zero] at ht
  obtain ⟨gr, ga, h1, h2, h3⟩ := h.count
  exact ⟨h.zero, ht, h.smono, h.rows, h.reads, ⟨gr, ga, by omega, by omega, by
    rw [← ht]; omega⟩⟩

end math

/-! ## 2. The program -/

/-- Close the open group before row `j`: `ng += 1; GS[ng] := j`. -/
def sr2bblGClose : Stmt :=
  .set 7 (v 7 +' k 1) ;; .store (v 4 +' v 7) (v 6) ;; .set 8 (k 0) ;; .set 9 (k 0)

/-- Add row `j` to the open group. -/
def sr2bblGTail : Stmt := .set 8 (v 8 +' k 1) ;; .set 9 (v 9 +' v 10)

/-- One row: its length, close the group if it is full, add the row. -/
def sr2bblGRow : Stmt :=
  .set 10 (M (v 1 +' v 6 +' k 1) -' M (v 1 +' v 6)) ;;
  .ite (v 8 =' v 2) sr2bblGClose (.ite (v 9 <' v 3) .skip sr2bblGClose) ;; sr2bblGTail

/-- **The grouping procedure.** Args `[numR, E_OFF, pb, capE, GS, IDS]`. -/
def sr2bblGBody : Stmt :=
  .store (v 4) (k 0) ;; .set 7 (k 0) ;; .set 8 (k 0) ;; .set 9 (k 0) ;; .set 10 (k 0) ;;
  Stmt.for 6 (v 0) sr2bblGRow ;;
  .ite (k 0 <' v 8) (.set 7 (v 7 +' k 1) ;; .store (v 4 +' v 7) (v 0)) .skip ;;
  Stmt.for 6 (v 0) (.store (v 5 +' v 6) (v 6)) ;;
  .set 0 (v 7)

/-- The locals of the grouping loop. -/
abbrev sr2bblGL (numR EO pb capE GS IDS j ng cR cE len : ℕ) : List ℤ :=
  [(numR : ℤ), (EO : ℤ), (pb : ℤ), (capE : ℤ), (GS : ℤ), (IDS : ℤ), (j : ℤ), (ng : ℤ), (cR : ℤ),
    (cE : ℤ), (len : ℤ)]

/-- The hypotheses of the grouping procedure. -/
structure Sr2bblGHyp (lim : Limits) (numR EO pb capE capA GS IDS : ℕ) (eOff : ℕ → ℕ)
    (μ : ℕ → ℤ) : Prop where
  std : Std lim
  eo_mem : ∀ v ≤ numR, μ (EO + v) = eOff v
  eo_mono : ∀ v < numR, eOff v ≤ eOff (v + 1)
  eo_len : ∀ v < numR, eOff (v + 1) ≤ eOff v + capA
  pb1 : 1 ≤ pb
  cap1 : 1 ≤ capE
  eo_out : ∀ v ≤ numR, EO + v < GS ∨ GS + numR + 1 ≤ EO + v
  dis : GS + numR + 1 ≤ IDS ∨ IDS + numR ≤ GS
  gsp : GS + numR + 1 ≤ lim.space
  isp : IDS + numR ≤ lim.space
  eosp : EO + numR + 1 ≤ lim.space
  wd : eOff numR + capE + capA + pb ≤ lim.word

/-- The memory during the grouping loop. -/
def Sr2bblGMem (μ μ' : ℕ → ℤ) (numR GS : ℕ) (gs : ℕ → ℕ) (ng : ℕ) : Prop :=
  (∀ g ≤ ng, μ' (GS + g) = gs g) ∧ ∀ a, (a < GS ∨ GS + numR + 1 ≤ a) → μ' a = μ a

theorem sr2bbl_eo_le {numR : ℕ} {eOff : ℕ → ℕ} (h : ∀ v < numR, eOff v ≤ eOff (v + 1)) :
    ∀ a b, a ≤ b → b ≤ numR → eOff a ≤ eOff b := by
  intro a b hab hb
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with h' | h'
    · rw [h']
    · exact (ih (by omega) (by omega)).trans (h b (by omega))

section ram

variable {lim : Limits} {P : Program} {d : ℕ}

theorem sr2bbl_gclose_ends (hs : Std lim) {numR EO pb capE GS IDS j ng cR cE len : ℕ}
    {μ' : ℕ → ℤ} (hsp : GS + (ng + 1) < lim.space) :
    Ends lim P d sr2bblGClose ⟨frame (sr2bblGL numR EO pb capE GS IDS j ng cR cE len), μ'⟩ 20
      (fun σ' => σ' = ⟨frame (sr2bblGL numR EO pb capE GS IDS j (ng + 1) 0 0 len),
        Function.update μ' (GS + (ng + 1)) (j : ℤ)⟩) := by
  have h1 := hs.space_le
  unfold sr2bblGClose
  refine Ends.setToThen ((ng + 1 : ℕ) : ℤ) ?_ (by light_side) (by light_time)
  refine Ends.storeToThen (GS + (ng + 1)) (j : ℤ) ?_ (by light_side) (by light_time)
  refine Ends.setToThen 0 ?_ (by light_side) (by light_time)
  refine Ends.setTo 0 ?_ (by light_side) (by light_time)
  simp [sr2bblGL]

theorem sr2bbl_gtail_ends (hs : Std lim) {numR EO pb capE GS IDS j ng cR cE len : ℕ}
    {μ' : ℕ → ℤ} (hw : ((cR + 1 + (cE + len) : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d sr2bblGTail ⟨frame (sr2bblGL numR EO pb capE GS IDS j ng cR cE len), μ'⟩ 10
      (fun σ' => σ' = ⟨frame (sr2bblGL numR EO pb capE GS IDS j ng (cR + 1) (cE + len) len), μ'⟩) := by
  unfold sr2bblGTail
  refine Ends.setToThen ((cR + 1 : ℕ) : ℤ) ?_ (by light_side) (by light_time)
  refine Ends.setTo ((cE + len : ℕ) : ℤ) ?_ (by light_side) (by light_time)
  simp [sr2bblGL]

/-- The memory after closing a group. -/
theorem sr2bbl_gmem_close {μ μ' : ℕ → ℤ} {numR GS : ℕ} {gs : ℕ → ℕ} {ng j : ℕ}
    (hM : Sr2bblGMem μ μ' numR GS gs ng) (hng : ng + 1 ≤ numR) :
    Sr2bblGMem μ (Function.update μ' (GS + (ng + 1)) (j : ℤ)) numR GS
      (Function.update gs (ng + 1) j) (ng + 1) := by
  refine ⟨fun g hg => ?_, fun a ha => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hg) with hg | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hM.1 g (by omega)
    · simp
  · rw [Function.update_of_ne (by omega)]; exact hM.2 a ha

/-- **One row of the grouping loop.** -/
theorem sr2bbl_grow_ends {numR EO pb capE capA GS IDS : ℕ} {eOff : ℕ → ℕ} {μ : ℕ → ℤ}
    (H : Sr2bblGHyp lim numR EO pb capE capA GS IDS eOff μ) {j ng cR cE len : ℕ}
    {gs : ℕ → ℕ} {μ' : ℕ → ℤ} (hj : j < numR) (hI : Sr2bblGInv eOff pb capE capA gs ng j cR cE)
    (hM : Sr2bblGMem μ μ' numR GS gs ng) :
    Ends lim P d sr2bblGRow ⟨frame (sr2bblGL numR EO pb capE GS IDS j ng cR cE len), μ'⟩ 70
      (fun σ' => ∃ (ng' cR' cE' len' : ℕ) (gs' : ℕ → ℕ) (μ'' : ℕ → ℤ),
        σ' = ⟨frame (sr2bblGL numR EO pb capE GS IDS j ng' cR' cE' len'), μ''⟩ ∧
        Sr2bblGInv eOff pb capE capA gs' ng' (j + 1) cR' cE' ∧
        Sr2bblGMem μ μ'' numR GS gs' ng') := by
  have hs := H.std
  have h1 := hs.space_le
  have h2 := hs.const_le
  have hm1 : μ' (EO + j + 1) = (eOff (j + 1) : ℤ) := by
    rw [show EO + j + 1 = EO + (j + 1) by omega, hM.2 _ (H.eo_out (j + 1) (by omega)), H.eo_mem (j + 1) (by omega)]
  have hm0 : μ' (EO + j) = (eOff j : ℤ) := by
    rw [hM.2 _ (H.eo_out j (by omega)), H.eo_mem j (by omega)]
  have hmono := H.eo_mono j hj
  have hlen := H.eo_len j hj
  have hle := sr2bbl_eo_le H.eo_mono (j + 1) numR (by omega) le_rfl
  have hwd := H.wd
  have hgsp := H.gsp
  have heosp := H.eosp
  have hng : ng + 1 ≤ numR := by
    have := hI.top
    by_contra hc
    have : ng ≤ gs ng := by
      have key : ∀ g ≤ ng, g ≤ gs g := by
        intro g hg
        induction g with
        | zero => exact Nat.zero_le _
        | succ g ih => have := hI.smono g (by omega); have := ih (by omega); omega
      exact key ng le_rfl
    omega
  have hcE := hI.cE
  have hcEle := hI.cEle
  have hcR := hI.cR
  set len0 := eOff (j + 1) - eOff j with hlen0
  unfold sr2bblGRow
  refine Ends.setToThen ((len0 : ℕ) : ℤ) ?_
    (sr_gv_subN (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp))
      (by push_cast; omega)) (sr_gv_const (c := 1) (by omega)) (by push_cast; omega))
      (by omega) hm1)
      (sr_gv_load (sr_gv_addN (sr_gv_var (by simp)) (sr_gv_var (by simp)) (by push_cast; omega))
        (by omega) hm0) hmono (by push_cast; omega)) (by light_time)
  rw [show setLocal (sr2bblGL numR EO pb capE GS IDS j ng cR cE len) 10 ((len0 : ℕ) : ℤ) =
    sr2bblGL numR EO pb capE GS IDS j ng cR cE len0 by simp [sr2bblGL]]
  -- the close branch
  have hclose : cR = pb ∨ capE ≤ cE → ∀ T, 30 ≤ T →
      Ends lim P d (sr2bblGClose ;; sr2bblGTail)
        ⟨frame (sr2bblGL numR EO pb capE GS IDS j ng cR cE len0), μ'⟩ T
        (fun σ' => ∃ (ng' cR' cE' len' : ℕ) (gs' : ℕ → ℕ) (μ'' : ℕ → ℤ),
          σ' = ⟨frame (sr2bblGL numR EO pb capE GS IDS j ng' cR' cE' len'), μ''⟩ ∧
          Sr2bblGInv eOff pb capE capA gs' ng' (j + 1) cR' cE' ∧
          Sr2bblGMem μ μ'' numR GS gs' ng') := by
    intro hc T hT
    refine sr_next 20 (sr2bbl_gclose_ends hs (by omega)) (by omega) ?_
    rintro σ' rfl
    refine (sr2bbl_gtail_ends hs (by push_cast; omega)).mono (by omega) ?_
    rintro σ'' rfl
    refine ⟨ng + 1, 0 + 1, 0 + len0, len0, Function.update gs (ng + 1) j, _, rfl, ?_,
      sr2bbl_gmem_close hM hng⟩
    simpa using sr2bbl_ginv_close hI H.pb1 H.cap1 hmono hlen hc
  refine Ends.iteIffThen (cR = pb) (fun hc => hclose (Or.inl hc) _ (by light_time)) ?_
    (by light_side [sr2bblGL]) (by light_time)
  intro hc1
  refine Ends.iteIffThen (cE < capE) ?_ (fun hc => hclose (Or.inr (by omega)) _ (by light_time))
    (by light_side [sr2bblGL]) (by light_time)
  intro hc2
  refine Ends.skipThen ((sr2bbl_gtail_ends hs (by push_cast; omega)).mono (by light_time) ?_)
  rintro σ'' rfl
  exact ⟨ng, cR + 1, cE + len0, len0, gs, μ', rfl, sr2bbl_ginv_keep hI hmono hlen hc1 hc2, hM⟩

/-- The output of the grouping procedure. -/
def Sr2bblGOut (μ : ℕ → ℤ) (numR pb capE capA GS IDS : ℕ) (eOff : ℕ → ℕ) (r : ℤ)
    (μ' : ℕ → ℤ) : Prop :=
  ∃ (gs : ℕ → ℕ) (ng : ℕ), r = ng ∧ Sr2bblGroups eOff numR pb (capE + capA) capE gs ng ∧
    (∀ g ≤ ng, μ' (GS + g) = gs g) ∧ (∀ q < numR, μ' (IDS + q) = q) ∧
    ∀ a, (a < GS ∨ GS + numR + 1 ≤ a) → (a < IDS ∨ IDS + numR ≤ a) → μ' a = μ a

/-- The identity loop and the return. -/
theorem sr2bbl_gids_ends {numR EO pb capE capA GS IDS : ℕ} {eOff : ℕ → ℕ} {μ : ℕ → ℤ}
    (H : Sr2bblGHyp lim numR EO pb capE capA GS IDS eOff μ) {ng cR cE len : ℕ}
    {gs : ℕ → ℕ} {μ' : ℕ → ℤ} (hG : Sr2bblGroups eOff numR pb (capE + capA) capE gs ng)
    (hM : Sr2bblGMem μ μ' numR GS gs ng) :
    Ends lim P d (Stmt.for 6 (v 0) (.store (v 5 +' v 6) (v 6)) ;; .set 0 (v 7))
      ⟨frame (sr2bblGL numR EO pb capE GS IDS numR ng cR cE len), μ'⟩ (13 * numR + 10)
      (fun σ' => Sr2bblGOut μ numR pb capE capA GS IDS eOff (σ'.loc 0) σ'.mem) := by
  have hs := H.std
  have h1 := hs.space_le
  have h2 := hs.const_le
  have hisp := H.isp
  have hdis := H.dis
  have hngR := hG.ng_le
  refine sr_next (numR * 13 + 6) (Ends.for (fun j σ => ∃ μ'' : ℕ → ℤ,
      σ = ⟨frame (sr2bblGL numR EO pb capE GS IDS j ng cR cE len), μ''⟩ ∧
      (∀ q < j, μ'' (IDS + q) = q) ∧ ∀ a, (a < IDS ∨ IDS + j ≤ a) → μ'' a = μ' a) numR 5
    ?_ ?_ (Q := fun σ => ∃ μ'' : ℕ → ℤ,
      σ = ⟨frame (sr2bblGL numR EO pb capE GS IDS numR ng cR cE len), μ''⟩ ∧
      (∀ q < numR, μ'' (IDS + q) = q) ∧ ∀ a, (a < IDS ∨ IDS + numR ≤ a) → μ'' a = μ' a)
    ?_ ?_ (by omega) (by light_time)) (by omega) ?_
  · exact ⟨μ', by simp [update_frame_setLocal, sr2bblGL], fun q hq => absurd hq (Nat.not_lt_zero _),
      fun _ _ => rfl⟩
  · rintro j σ hj - ⟨μ'', rfl, hq, ho⟩
    refine Ends.storeTo (IDS + j) (j : ℤ) ?_ (by light_side [sr2bblGL]) (by light_time)
    refine ⟨by simp [sr2bblGL], Function.update μ'' (IDS + j) (j : ℤ),
      by simp [update_frame_setLocal, sr2bblGL], fun q hq' => ?_, fun a ha => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hq' with hq' | rfl
      · rw [Function.update_of_ne (by omega)]; exact hq q hq'
      · simp
    · rw [Function.update_of_ne (by omega)]; exact ho a (by omega)
  · rintro σ - ⟨μ'', rfl, hq, ho⟩
    exact ⟨μ'', rfl, hq, ho⟩
  · rintro j σ hj - ⟨μ'', rfl, -, -⟩
    exact ⟨by light_side [sr2bblGL], by simp [sr2bblGL]⟩
  · rintro σ ⟨μ'', rfl, hq, ho⟩
    refine Ends.setTo (ng : ℤ) ?_ (by light_side [sr2bblGL]) (by light_time)
    refine ⟨gs, ng, by simp, hG, fun g hg => ?_, hq, fun a ha ha' => ?_⟩
    · show μ'' (GS + g) = _
      rw [ho _ (by omega)]; exact hM.1 g hg
    · show μ'' a = _
      rw [ho _ ha']; exact hM.2 a ha

/-- **The grouping procedure.** -/
theorem sr2bbl_group_meets {numR EO pb capE capA GS IDS : ℕ} {eOff : ℕ → ℕ} {μ : ℕ → ℤ}
    (H : Sr2bblGHyp lim numR EO pb capE capA GS IDS eOff μ) {p : ℕ}
    (hp : P[p]? = some sr2bblGBody) :
    Meets lim P p d [(numR : ℤ), (EO : ℤ), (pb : ℤ), (capE : ℤ), (GS : ℤ), (IDS : ℤ)] μ
      (100 * numR + 100) (Sr2bblGOut μ numR pb capE capA GS IDS eOff) := by
  have hs := H.std
  have h1 := hs.space_le
  have h2 := hs.const_le
  have hgsp := H.gsp
  have hwd := H.wd
  refine Meets.of_body hp ?_
  unfold sr2bblGBody
  refine Ends.storeToThen GS 0 ?_ (by light_side) (by light_time)
  refine Ends.setToThen 0 ?_ (by light_side) (by light_time)
  refine Ends.setToThen 0 ?_ (by light_side) (by light_time)
  refine Ends.setToThen 0 ?_ (by light_side) (by light_time)
  refine Ends.setToThen 0 ?_ (by light_side) (by light_time)
  rw [show setLocal (setLocal (setLocal (setLocal [(numR : ℤ), (EO : ℤ), (pb : ℤ), (capE : ℤ),
    (GS : ℤ), (IDS : ℤ)] 7 0) 8 0) 9 0) 10 0 = sr2bblGL numR EO pb capE GS IDS 0 0 0 0 0 by
    simp [sr2bblGL]]
  refine sr_next (numR * 78 + 6) (Ends.for (fun j σ => ∃ (ng cR cE len : ℕ) (gs : ℕ → ℕ)
      (μ' : ℕ → ℤ), σ = ⟨frame (sr2bblGL numR EO pb capE GS IDS j ng cR cE len), μ'⟩ ∧
      Sr2bblGInv eOff pb capE capA gs ng j cR cE ∧ Sr2bblGMem μ μ' numR GS gs ng) numR 70
    ?_ ?_ (Q := fun σ => ∃ (ng cR cE len : ℕ) (gs : ℕ → ℕ)
      (μ' : ℕ → ℤ), σ = ⟨frame (sr2bblGL numR EO pb capE GS IDS numR ng cR cE len), μ'⟩ ∧
      Sr2bblGInv eOff pb capE capA gs ng numR cR cE ∧ Sr2bblGMem μ μ' numR GS gs ng)
    ?_ ?_ (by omega) (by light_time)) (by light_time) ?_
  · refine ⟨0, 0, 0, 0, fun _ => 0, Function.update μ GS 0,
      by simp [update_frame_setLocal, sr2bblGL], sr2bbl_ginv_zero, fun g hg => ?_,
      fun a ha => by rw [Function.update_of_ne (by omega)]⟩
    rw [Nat.le_zero.mp hg]; simp
  · rintro j σ hj - ⟨ng, cR, cE, len, gs, μ', rfl, hI, hM⟩
    refine (sr2bbl_grow_ends H hj hI hM).mono le_rfl ?_
    rintro σ' ⟨ng', cR', cE', len', gs', μ'', rfl, hI', hM'⟩
    exact ⟨by simp [sr2bblGL], ng', cR', cE', len', gs', μ'',
      by simp [update_frame_setLocal, sr2bblGL], hI', hM'⟩
  · rintro σ - ⟨ng, cR, cE, len, gs, μ', rfl, hI, hM⟩
    exact ⟨ng, cR, cE, len, gs, μ', rfl, hI, hM⟩
  · rintro j σ hj - ⟨ng, cR, cE, len, gs, μ', rfl, -, -⟩
    exact ⟨by light_side [sr2bblGL], by simp [sr2bblGL]⟩
  · rintro σ ⟨ng, cR, cE, len, gs, μ', rfl, hI, hM⟩
    have hngR : ng + 1 ≤ numR ∨ cR = 0 := by
      have := hI.top
      have key : ∀ g ≤ ng, g ≤ gs g := by
        intro g hg
        induction g with
        | zero => exact Nat.zero_le _
        | succ g ih => have := hI.smono g (by omega); have := ih (by omega); omega
      have := key ng le_rfl
      omega
    refine Ends.iteIffThen (0 < cR) (fun hc => ?_) (fun hc => ?_) (by light_side [sr2bblGL])
      (by light_time)
    · have hng1 : ng + 1 ≤ numR := by omega
      refine Ends.seqAssoc ?_
      refine Ends.setToThen ((ng + 1 : ℕ) : ℤ) ?_ (by light_side [sr2bblGL]) (by light_time)
      refine Ends.storeToThen (GS + (ng + 1)) (numR : ℤ) ?_ (by light_side [sr2bblGL])
        (by light_time)
      rw [show setLocal (sr2bblGL numR EO pb capE GS IDS numR ng cR cE len) 7 ((ng + 1 : ℕ) : ℤ)
        = sr2bblGL numR EO pb capE GS IDS numR (ng + 1) cR cE len by simp [sr2bblGL]]
      exact (sr2bbl_gids_ends H (sr2bbl_ginv_final_pos hI hc) (sr2bbl_gmem_close hM hng1)).mono
        (by light_time) fun _ h => h
    · refine Ends.skipThen ?_
      have hc0 : cR = 0 := by omega
      subst hc0
      exact (sr2bbl_gids_ends H (sr2bbl_ginv_final_zero hI) hM).mono (by light_time) fun _ h => h

end ram

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: S1b-0, the loop over batches (`ModSr2BandBatchLoop`)

## This file

Prefix `sr2bbl`. The procedure `sr2bblLBody iB m` gets the groups `GS[0..ng]` of the rows (identity
row array `IDS`), cuts them into batches of `nG = min M (ng − g0)` consecutive groups, writes the
batch offsets `GB[g] = GS[g0 + g] − GS[g0]` (`g ≤ nG`), calls the batch solver `iB` with
`ROWS = IDS + GS[g0]` and `OUT = OUT0 + 5 tot`, and adds up the counts.

Args `sr2bblLA = [N, numR, numI, numJ, 2^w, csr6, HIST, Kd, eb, ng, M, IDS, GS, GB, OUT0, SCR] ++ es`
(`c = 21 + m`: `g0, nG, out, tot, g, r, base`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The program -/

/-- The forwarded parameters `es` from local `o`. -/
def sr2bblEsArgs (o m : ℕ) : List Expr := (List.range m).map fun q => v (o + q)

/-- The batch call arguments. -/
def sr2bblCallArgs (m : ℕ) : List Expr :=
  (List.range 14).map (fun q => v q) ++
    [M (v 17 +' v (21 + m) +' v (21 + m + 1)) -' v (21 + m + 6), v (21 + m + 1),
      v 16 +' v (21 + m + 6), v 18, v (21 + m + 2), v 20] ++ sr2bblEsArgs 21 m

/-- The offsets of the batch. -/
def sr2bblGoff (m : ℕ) : Stmt :=
  Stmt.for (21 + m + 4) (v (21 + m + 1) +' k 1)
    (.store (v 18 +' v (21 + m + 4))
      (M (v 17 +' v (21 + m) +' v (21 + m + 4)) -' v (21 + m + 6)))

/-- The tail of one batch: the call and the counters. -/
def sr2bblCallT (iB m : ℕ) : Stmt :=
  .call iB (sr2bblCallArgs m) (21 + m + 5) ;;
  .set (21 + m + 2) (v (21 + m + 2) +' k 5 *' v (21 + m + 5)) ;;
  .set (21 + m + 3) (v (21 + m + 3) +' v (21 + m + 5)) ;;
  .set (21 + m) (v (21 + m) +' v (21 + m + 1))

/-- One batch. -/
def sr2bblIter (iB m : ℕ) : Stmt :=
  .set (21 + m + 1) (v 14 -' v (21 + m)) ;;
  .ite (v 15 <' v (21 + m + 1)) (.set (21 + m + 1) (v 15)) .skip ;;
  .set (21 + m + 6) (M (v 17 +' v (21 + m))) ;;
  sr2bblGoff m ;;
  sr2bblCallT iB m

/-- **The batch loop procedure.** -/
def sr2bblLBody (iB m : ℕ) : Stmt :=
  .set (21 + m) (k 0) ;; .set (21 + m + 2) (v 19) ;; .set (21 + m + 3) (k 0) ;;
  .while (v (21 + m) <' v 14) (sr2bblIter iB m) ;;
  .set 0 (v (21 + m + 3))

/-- The arguments of the batch loop. -/
def sr2bblLA {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (N : ℕ) (csr : SrListCsr inst μ) (HIST Kd eb ng M IDS GS GB OUT SCR : ℕ) (es : List ℕ) :
    List ℤ :=
  [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
    [(HIST : ℤ), (Kd : ℤ), (eb : ℤ), (ng : ℤ), (M : ℤ), (IDS : ℤ), (GS : ℤ), (GB : ℤ),
      (OUT : ℤ), (SCR : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))

/-- The first 14 words (shared with the batch call). -/
def sr2bblPre14 {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (N : ℕ) (csr : SrListCsr inst μ) (HIST Kd eb : ℕ) : List ℤ :=
  [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
    [(HIST : ℤ), (Kd : ℤ), (eb : ℤ)]

theorem sr2bbl_LA_split {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (N : ℕ) (csr : SrListCsr inst μ) (HIST Kd eb ng M IDS GS GB OUT SCR : ℕ)
    (es : List ℕ) :
    sr2bblLA N csr HIST Kd eb ng M IDS GS GB OUT SCR es = sr2bblPre14 N csr HIST Kd eb ++
      ([(ng : ℤ), (M : ℤ), (IDS : ℤ), (GS : ℤ), (GB : ℤ), (OUT : ℤ), (SCR : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ))) := by
  simp [sr2bblLA, sr2bblPre14]

theorem sr2bbl_pre14_len {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (N : ℕ) (csr : SrListCsr inst μ) (HIST Kd eb : ℕ) :
    (sr2bblPre14 N csr HIST Kd eb).length = 14 := by
  simp [sr2bblPre14, sr2stCsrArgs]

theorem sr2bbl_args_split {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (N : ℕ) (csr : SrListCsr inst μ) (HIST Kd eb nB nG ROWS GOFF : ℕ) :
    sr2bdArgs N csr HIST Kd eb nB nG ROWS GOFF = sr2bblPre14 N csr HIST Kd eb ++
      [(nB : ℤ), (nG : ℤ), (ROWS : ℤ), (GOFF : ℤ)] := by
  simp [sr2bdArgs, sr2bblPre14]

theorem sr2bbl_LA_get {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (N : ℕ) (csr : SrListCsr inst μ) (HIST Kd eb ng M IDS GS GB OUT SCR : ℕ) (es : List ℕ) :
    let A := sr2bblLA N csr HIST Kd eb ng M IDS GS GB OUT SCR es
    A.getD 1 0 = numR ∧ A.getD 6 0 = csr.E_OFF ∧ A.getD 14 0 = ng ∧ A.getD 15 0 = M ∧
    A.getD 16 0 = IDS ∧ A.getD 17 0 = GS ∧ A.getD 18 0 = GB ∧ A.getD 19 0 = OUT ∧
    A.getD 20 0 = SCR ∧
    ∀ q, A.getD (21 + q) 0 = (es.map (fun e : ℕ => (e : ℤ))).getD q 0 := by
  intro A
  simp only [A, sr2bblLA, sr2stCsrArgs, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, true_and]
  intro q
  rw [show 21 + q = q + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
    + 1 + 1 by omega]
  simp only [List.getD_cons_succ]

theorem sr2bbl_es_vals {loc : ℕ → ℤ} {μ : ℕ → ℤ} {o m : ℕ} {es : List ℕ} (hm : es.length = m)
    (h : ∀ q < m, loc (o + q) = (es.map (fun e : ℕ => (e : ℤ))).getD q 0) :
    (sr2bblEsArgs o m).map (·.val ⟨loc, μ⟩) = es.map (fun e : ℕ => (e : ℤ)) := by
  apply List.ext_getElem
  · simp [sr2bblEsArgs, hm]
  · intro q h1 h2
    simp only [sr2bblEsArgs, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply, Expr.val]
    have hq : q < m := by simpa [sr2bblEsArgs] using h1
    rw [h q hq, List.getD_eq_getElem _ _ h2, List.getElem_map]

theorem sr2bbl_callArgs_cost (m : ℕ) : ((sr2bblCallArgs m).map Expr.cost).sum = 29 + m := by
  have h1 : (((List.range 14).map fun q => v q).map Expr.cost).sum = 14 := by
    simp [List.map_map, Function.comp_def, Expr.cost]
  have h2 : ((sr2bblEsArgs 21 m).map Expr.cost).sum = m := by
    simp [sr2bblEsArgs, List.map_map, Function.comp_def, Expr.cost]
  simp only [sr2bblCallArgs, List.map_append, List.sum_append, h1, h2, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
  omega

/-! ## 2. Locals, hypotheses, invariant -/

/-- The locals between batches. -/
structure Sr2bblLLoc (A : List ℤ) (c g0 out tot : ℕ) (loc : ℕ → ℤ) : Prop where
  args : ∀ q < c, loc q = A.getD q 0
  g0 : loc c = g0
  out : loc (c + 2) = out
  tot : loc (c + 3) = tot

theorem Sr2bblLLoc.upd {A : List ℤ} {c g0 out tot : ℕ} {loc : ℕ → ℤ}
    (h : Sr2bblLLoc A c g0 out tot loc) {x : ℕ} (hx : c < x) (h2 : x ≠ c + 2) (h3 : x ≠ c + 3)
    (z : ℤ) : Sr2bblLLoc A c g0 out tot (Function.update loc x z) :=
  ⟨fun q hq => by rw [Function.update_of_ne (by omega)]; exact h.args q hq,
    by rw [Function.update_of_ne (by omega)]; exact h.g0,
    by rw [Function.update_of_ne (by omega)]; exact h.out,
    by rw [Function.update_of_ne (by omega)]; exact h.tot⟩

/-- The batch call contract at fixed parameters. -/
def Sr2bblBatchOK (lim : Limits) (P : Program) (dp iB : ℕ) (S : Sr2NodeSpec) (ηb : ℚ) (N : ℕ)
    (es : List ℕ) {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (HIST Kd eb SCR TB : ℕ) : Prop :=
  ∀ (μ : ℕ → ℤ) (csr : SrListCsr inst μ) (nB nG ROWS GOFF OUT : ℕ)
    (B : Sr2bdBatchIn csr N (S.st (es.map (srExchRate N))) ηb eb nB nG ROWS GOFF),
    Sr2bdPre S ηb N es inst μ csr lim HIST Kd eb SCR → ROWS + nB ≤ SCR → GOFF + nG + 1 ≤ SCR →
    OUT + 5 * (sr2bdSolsAt csr B.pos).card ≤ SCR →
    (∀ a, sr2bdIn csr HIST nB nG ROWS GOFF a →
      a < OUT ∨ OUT + 5 * (sr2bdSolsAt csr B.pos).card ≤ a) →
    Meets lim P iB (dp + 1)
      (sr2bdArgs N csr HIST Kd eb nB nG ROWS GOFF ++ [(OUT : ℤ), (SCR : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ))) μ TB
      (Sr2bdOut (sr2bdSolsAt csr B.pos) OUT SCR (fun _ => True) μ)

/-- The hypotheses of the batch loop. -/
structure Sr2bblLHyp (lim : Limits) (P : Program) (dp iB m : ℕ) (S : Sr2NodeSpec) (ηb : ℚ)
    (N : ℕ) (es : List ℕ) {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (μ0 : ℕ → ℤ) (csr0 : SrListCsr inst μ0) (HIST Kd eb ng M IDS GS GB OUT0 SCR SCRATCH capR capE
      TB : ℕ) (gs : ℕ → ℕ) : Prop where
  hm : es.length = m
  std : Std lim
  pre : Sr2bdPre S ηb N es inst μ0 csr0 lim HIST Kd eb SCRATCH
  grp : Sr2bblGroups csr0.eOff numR (2 ^ eb) capR capE gs ng
  capR : capR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + ηb)
  gsm : ∀ g ≤ ng, μ0 (GS + g) = gs g
  idm : ∀ q < numR, μ0 (IDS + q) = q
  M1 : 1 ≤ M
  Ms : M ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R - srExchRate N eb + ηb)
  l1 : SCRATCH ≤ IDS
  l2 : IDS + numR ≤ GS
  l3 : GS + numR + 1 ≤ GB
  l4 : GB + numR + 1 ≤ SCR
  l5 : SCR ≤ lim.space
  outB : OUT0 + 5 * (srListSols inst).card ≤ SCRATCH
  inDisj : ∀ a, (sr2stIn csr0 a ∨ (HIST ≤ a ∧ a < HIST + numR * numI * 2 ^ w)) →
    a < OUT0 ∨ OUT0 + 5 * (srListSols inst).card ≤ a
  depth : dp < lim.depth
  batch : Sr2bblBatchOK lim P dp iB S ηb N es inst HIST Kd eb SCR TB

/-- The solutions in the rows `< a`. -/
noncomputable def sr2bblSolsLt {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (a : ℕ) : Finset (SrSol numR numI numJ w) :=
  (srListSols inst).filter fun s => s.v.val < a

/-- The invariant between batches. -/
def Sr2bblLInv (m : ℕ) {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (μ0 : ℕ → ℤ) (A : List ℤ) (ng GB OUT0 SCR : ℕ) (gs : ℕ → ℕ) (σ : State) : Prop :=
  ∃ (g0 : ℕ) (Lacc : List (SrSol numR numI numJ w)),
    g0 ≤ ng ∧ Sr2bblLLoc A (21 + m) g0 (OUT0 + 5 * Lacc.length) Lacc.length σ.loc ∧
    Lacc.Nodup ∧ Lacc.toFinset = sr2bblSolsLt inst (gs g0) ∧
    Seg σ.mem OUT0 (Lacc.flatMap srSolWords) ∧
    ∀ a < SCR, (a < OUT0 ∨ OUT0 + 5 * Lacc.length ≤ a) → (a < GB ∨ GB + numR + 1 ≤ a) →
      σ.mem a = μ0 a

/-! ## 3. The offsets loop -/

section goff

variable {lim : Limits} {P : Program} {d : ℕ}

/-- **The offsets loop** writes `GB[g] = gs (g0 + g) − gs g0` for `g ≤ nG`. -/
theorem sr2bbl_goff_ends (hs : Std lim) {m : ℕ} {A : List ℤ} {g0 out tot nG base GS GB numR : ℕ}
    {gs : ℕ → ℕ} {loc μ : ℕ → ℤ} (L : Sr2bblLLoc A (21 + m) g0 out tot loc)
    (hGS : A.getD 17 0 = GS) (hGB : A.getD 18 0 = GB)
    (hnG : loc (21 + m + 1) = nG) (hbase : loc (21 + m + 6) = base) (hb : base = gs g0)
    (hmono : gs g0 ≤ gs (g0 + nG)) (hmono' : ∀ g ≤ nG, gs g0 ≤ gs (g0 + g))
    (hgs : ∀ g ≤ nG, μ (GS + (g0 + g)) = gs (g0 + g)) (hgsle : ∀ g ≤ nG, gs (g0 + g) ≤ numR)
    (hsp1 : GS + g0 + nG < lim.space) (hsp2 : GB + nG + 1 ≤ lim.space)
    (hdis : GB + nG + 1 ≤ GS ∨ GS + g0 + nG < GB) (hnum : numR ≤ lim.space) :
    Ends lim P d (sr2bblGoff m) ⟨loc, μ⟩ ((nG + 1) * 25 + 10)
      (fun σ' => Sr2bblLLoc A (21 + m) g0 out tot σ'.loc ∧ σ'.loc (21 + m + 1) = nG ∧
        σ'.loc (21 + m + 6) = base ∧
        (∀ g ≤ nG, σ'.mem (GB + g) = (gs (g0 + g) - gs g0 : ℕ)) ∧
        ∀ a, (a < GB ∨ GB + nG + 1 ≤ a) → σ'.mem a = μ a) := by
  have h1 := hs.space_le
  have h2 := hs.const_le
  have hw : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    omega
  have g17 : loc 17 = GS := by rw [L.args 17 (by omega), hGS]
  have g18 : loc 18 = GB := by rw [L.args 18 (by omega), hGB]
  unfold sr2bblGoff
  refine Ends.for (fun j σ => Sr2bblLLoc A (21 + m) g0 out tot σ.loc ∧ σ.loc (21 + m + 1) = nG ∧
      σ.loc (21 + m + 6) = base ∧ (∀ g < j, σ.mem (GB + g) = (gs (g0 + g) - gs g0 : ℕ)) ∧
      ∀ a, (a < GB ∨ GB + j ≤ a) → σ.mem a = μ a) (nG + 1) 12 ?_ ?_ ?_ ?_
    (hw (nG + 1) (by omega)) (by simp only [Expr.cost]; omega)
  · refine ⟨L.upd (by omega) (by omega) (by omega) _, ?_, ?_, fun g hg => absurd hg
      (Nat.not_lt_zero _), fun a _ => rfl⟩
    · simp only; rw [Function.update_of_ne (by omega)]; exact hnG
    · simp only; rw [Function.update_of_ne (by omega)]; exact hbase
  · rintro j ⟨loc', μ'⟩ hj hc ⟨Lj, hn, hbs, hw1, hw2⟩
    change loc' (21 + m + 4) = j at hc
    change Sr2bblLLoc A (21 + m) g0 out tot loc' at Lj
    change loc' (21 + m + 1) = nG at hn
    change loc' (21 + m + 6) = base at hbs
    change ∀ g < j, μ' (GB + g) = _ at hw1
    change ∀ a, (a < GB ∨ GB + j ≤ a) → μ' a = μ a at hw2
    have g17' : loc' 17 = GS := by rw [Lj.args 17 (by omega), hGS]
    have g18' : loc' 18 = GB := by rw [Lj.args 18 (by omega), hGB]
    have hj' : j ≤ nG := by omega
    have hrd : μ' (GS + g0 + j) = (gs (g0 + j) : ℤ) := by
      rw [show GS + g0 + j = GS + (g0 + j) by omega, hw2 _ (by omega), hgs j hj']
    have hg := hmono' j hj'
    have hle := hgsle j hj'
    refine sr_store (GB + j) ((gs (g0 + j) - gs g0 : ℕ) : ℤ) ?_
      ⟨sr_gv_addN (sr_gv_var g18') (sr_gv_var hc) (hw (GB + j) (by omega)),
        sr_gv_subN (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var g17') (sr_gv_var Lj.g0)
          (hw (GS + g0) (by omega))) (sr_gv_var hc) (hw (GS + g0 + j) (by omega))) (by omega) hrd)
          (sr_gv_var (by rw [hbs, hb])) hg (hw (gs (g0 + j) - gs g0) (by omega)), by omega⟩
      (by simp only [Expr.cost]; omega)
    refine ⟨hc, Lj.upd (by omega) (by omega) (by omega) _, ?_, ?_, fun g hg' => ?_, fun a ha => ?_⟩
    · simp only; rw [Function.update_of_ne (by omega)]; exact hn
    · simp only; rw [Function.update_of_ne (by omega)]; exact hbs
    · simp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hg' with hg' | rfl
      · rw [Function.update_of_ne (by omega)]; exact hw1 g hg'
      · simp
    · simp only; rw [Function.update_of_ne (by omega)]; exact hw2 a (by omega)
  · rintro σ - ⟨Lj, hn, hbs, hw1, hw2⟩
    exact ⟨Lj, hn, hbs, fun g hg => hw1 g (by omega), hw2⟩
  · rintro j ⟨loc', μ'⟩ hj - ⟨Lj, hn, -, -, -⟩
    exact (sr_gv_addN (sr_gv_var hn) (sr_gv_const (c := 1) (by omega)) (hw (nG + 1) (by omega)))

end goff

/-! ## 4. One batch -/

/-- Telescoping of the read counts of consecutive rows `base + k`. -/
theorem sr2bbl_reads_tel (eOff : ℕ → ℕ) (base nB a b : ℕ) (hab : a ≤ b) (hb : b ≤ nB)
    (hmono : ∀ k < nB, eOff (base + k) ≤ eOff (base + k + 1)) :
    ∑ k ∈ Finset.Ico a b, (if k < nB then eOff (base + k + 1) - eOff (base + k) else 0) =
      eOff (base + b) - eOff (base + a) := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]; simp
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [h]; simp
    · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega) (by omega), if_pos (by omega)]
      have h1 : eOff (base + a) ≤ eOff (base + b) := by
        have key : ∀ t, a + t ≤ b → eOff (base + a) ≤ eOff (base + (a + t)) := by
          intro t
          induction t with
          | zero => intro _; exact le_rfl
          | succ t iht =>
            intro ht
            exact (iht (by omega)).trans (by
              have := hmono (a + t) (by omega)
              rw [show base + (a + (t + 1)) = base + (a + t) + 1 by omega]; exact this)
        have := key (b - a) (by omega)
        rwa [show a + (b - a) = b by omega] at this
      have h2 := hmono b (by omega)
      rw [show base + (b + 1) = base + b + 1 by omega]
      omega

theorem sr2bbl_meas_lt {ng g0 M : ℕ} (hlt : g0 < ng) (hM : 1 ≤ M) :
    (ng - (g0 + min M (ng - g0)) + M - 1) / M < (ng - g0 + M - 1) / M := by
  rcases le_total M (ng - g0) with h | h
  · rw [min_eq_left h]
    have e1 : ng - g0 + M - 1 = (ng - (g0 + M) + M - 1) + M := by omega
    rw [e1, Nat.add_div_right _ (by omega)]
    omega
  · rw [min_eq_right h, show ng - (g0 + (ng - g0)) = 0 by omega, zero_add,
      Nat.div_eq_of_lt (by omega)]
    exact Nat.div_pos (by omega) (by omega)

section iter

variable {lim : Limits} {P : Program} {dp iB m : ℕ} {S : Sr2NodeSpec} {ηb : ℚ} {N : ℕ}
  {es : List ℕ} {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
  {csr0 : SrListCsr inst μ0} {HIST Kd eb ng M IDS GS GB OUT0 SCR SCRATCH capR capE TB : ℕ}
  {gs : ℕ → ℕ}

set_option maxHeartbeats 4000000 in
/-- **One batch.** -/
theorem sr2bbl_iter_ends
    (Hy : Sr2bblLHyp lim P dp iB m S ηb N es inst μ0 csr0 HIST Kd eb ng M IDS GS GB OUT0 SCR
      SCRATCH capR capE TB gs) {σ : State}
    (hI : Sr2bblLInv m inst μ0 (sr2bblLA N csr0 HIST Kd eb ng M IDS GS GB OUT0 SCR es) ng GB OUT0
      SCR gs σ) {g0 : ℕ} (hg0 : σ.loc (21 + m) = g0) (hlt : g0 < ng) :
    Ends lim P dp (sr2bblIter iB m) σ (TB + (min M ng + 1) * 25 + m + 120)
      (fun σ' => Sr2bblLInv m inst μ0 (sr2bblLA N csr0 HIST Kd eb ng M IDS GS GB OUT0 SCR es) ng GB
        OUT0 SCR gs σ' ∧ σ'.loc (21 + m) = ((g0 + min M (ng - g0) : ℕ) : ℤ)) := by
  obtain ⟨loc, μ⟩ := σ
  obtain ⟨g0', Lacc, hg0le, L, hnd, hfs, hseg, hkeep⟩ := hI
  change Sr2bblLLoc _ (21 + m) g0' _ _ loc at L
  change Seg μ OUT0 _ at hseg
  change ∀ a < SCR, _ → _ → μ a = μ0 a at hkeep
  change loc (21 + m) = g0 at hg0
  have hg0' : g0 = g0' := by have := L.g0; rw [hg0] at this; exact_mod_cast this
  subst hg0'
  have hs := Hy.std
  have hsw := hs.space_le
  have hcw := hs.const_le
  have hw : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    omega
  set A := sr2bblLA N csr0 HIST Kd eb ng M IDS GS GB OUT0 SCR es with hA
  obtain ⟨a1, a6, a14, a15, a16, a17, a18, a19, a20, aes⟩ :=
    sr2bbl_LA_get N csr0 HIST Kd eb ng M IDS GS GB OUT0 SCR es
  have hG := Hy.grp
  have hngR := hG.ng_le
  have l1 := Hy.l1; have l2 := Hy.l2; have l3 := Hy.l3; have l4 := Hy.l4; have l5 := Hy.l5
  have hout := Hy.outB
  have hdep := Hy.depth
  have hM1 := Hy.M1
  set len := Lacc.length with hlen
  have hLlen : len = (sr2bblSolsLt inst (gs g0)).card := by
    rw [hlen, ← hfs, List.toFinset_card_of_nodup hnd]
  have hLle : len ≤ (srListSols inst).card := by rw [hLlen]; exact Finset.card_filter_le _ _
  set nG := min M (ng - g0) with hnG
  have hnG1 : nG ≤ ng - g0 := min_le_right _ _
  have hnGM : nG ≤ M := min_le_left _ _
  have hnG0 : 1 ≤ nG := le_min hM1 (by omega)
  have hnGmin : nG ≤ min M ng := min_le_min_left _ (by omega)
  -- memory reads before the offsets
  have hgsμ : ∀ g ≤ ng, μ (GS + g) = gs g := by
    intro g hg
    rw [hkeep _ (by omega) (Or.inr (by omega)) (Or.inl (by omega))]
    exact Hy.gsm g hg
  have gv : ∀ q < 21 + m, loc q = A.getD q 0 := L.args
  have g14 : loc 14 = ng := by rw [gv 14 (by omega), a14]
  have g15 : loc 15 = M := by rw [gv 15 (by omega), a15]
  have g17 : loc 17 = GS := by rw [gv 17 (by omega), a17]
  -- the rest of the batch, from `nG`
  have hrest : ∀ loc' : ℕ → ℤ, Sr2bblLLoc A (21 + m) g0 (OUT0 + 5 * len) len loc' →
      loc' (21 + m + 1) = nG →
      Ends lim P dp (.set (21 + m + 6) (Light.M (v 17 +' v (21 + m))) ;; sr2bblGoff m ;;
        sr2bblCallT iB m) ⟨loc', μ⟩ (TB + (min M ng + 1) * 25 + m + 108)
        (fun σ' => Sr2bblLInv m inst μ0 A ng GB OUT0 SCR gs σ' ∧
          σ'.loc (21 + m) = ((g0 + min M (ng - g0) : ℕ) : ℤ)) := by
    intro loc' L' hn'
    have g17' : loc' 17 = GS := by rw [L'.args 17 (by omega), a17]
    refine sr_setThen (gs g0 : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_var g17') (sr_gv_var L'.g0)
      (hw (GS + g0) (by omega))) (by omega) (hgsμ g0 (by omega)))
      (by simp only [Expr.cost]; omega)
    have L2 := L'.upd (x := 21 + m + 6) (by omega) (by omega) (by omega) (gs g0 : ℤ)
    refine sr_next ((nG + 1) * 25 + 10) (sr2bbl_goff_ends hs L2 a17 a18
      (by rw [Function.update_of_ne (by omega)]; exact hn') (by simp) rfl
      (hG.mono_le (by omega) (by omega)) (fun g hg => hG.mono_le (by omega) (by omega))
      (fun g hg => hgsμ (g0 + g) (by omega))
      (fun g hg => by have := hG.mono_le (show g0 + g ≤ ng by omega) le_rfl; rw [hG.last] at this
                      exact this)
      (by omega) (by omega) (by omega) (by omega)) (by simp only [Expr.cost]; omega) ?_
    rintro ⟨loc1, μ1⟩ ⟨L1, hn1, hb1, hw1, hw2⟩
    change Sr2bblLLoc A (21 + m) g0 (OUT0 + 5 * len) len loc1 at L1
    change loc1 (21 + m + 1) = nG at hn1
    change loc1 (21 + m + 6) = (gs g0 : ℤ) at hb1
    change ∀ g ≤ nG, μ1 (GB + g) = _ at hw1
    change ∀ a, (a < GB ∨ GB + nG + 1 ≤ a) → μ1 a = μ a at hw2
    -- unchanged cells below `GB`
    have hμ1 : ∀ a < GB, (a < OUT0 ∨ OUT0 + 5 * len ≤ a) → μ1 a = μ0 a := by
      intro a ha ho
      rw [hw2 a (Or.inl ha)]
      exact hkeep a (by omega) ho (Or.inl ha)
    have hin0 : ∀ a, (sr2stIn csr0 a ∨ (HIST ≤ a ∧ a < HIST + numR * numI * 2 ^ w)) →
        μ1 a = μ0 a := by
      intro a ha
      have hlt : a < SCRATCH := by
        rcases ha with h | h
        · exact Hy.pre.room.below a h
        · have := Hy.pre.hist_below; omega
      refine hμ1 a (by omega) ?_
      rcases Hy.inDisj a ha with h | h
      · exact Or.inl h
      · right; omega
    have hcsr : ∀ a, sr2stIn csr0 a → μ1 a = μ0 a := fun a ha => hin0 a (Or.inl ha)
    set csr : SrListCsr inst μ1 := sr2nlCsrMove csr0 hcsr with hcsr_def
    have pre' := sr2brl_pre_move Hy.pre hcsr (fun a h1 h2 => hin0 a (Or.inr ⟨h1, h2⟩)) le_rfl
      (show SCRATCH ≤ SCR by omega)
    -- the batch
    set base := gs g0 with hbase
    have hend : gs (g0 + nG) ≤ numR := by
      have := hG.mono_le (show g0 + nG ≤ ng by omega) le_rfl; rw [hG.last] at this; exact this
    have hbe : base ≤ gs (g0 + nG) := hG.mono_le (by omega) (by omega)
    set nB := gs (g0 + nG) - base with hnB
    have hrowsm : ∀ k : Fin nB, μ1 (IDS + base + k.val) = ((⟨base + k.val, by omega⟩ : Fin numR).val
        : ℤ) := by
      intro k
      rw [show IDS + base + k.val = IDS + (base + k.val) by omega, hw2 _ (Or.inl (by omega)),
        hkeep _ (by omega) (Or.inr (by omega)) (Or.inl (by omega)), Hy.idm _ (by omega)]
    have heomono : ∀ k < nB, csr.eOff (base + k) ≤ csr.eOff (base + k + 1) :=
      fun k hk => csr0.heOff_mono (base + k) (by omega)
    let B : Sr2bdBatchIn csr N (S.st (es.map (srExchRate N))) ηb eb nB nG (IDS + base) GB :=
      { rows := fun k => ⟨base + k.val, by omega⟩
        goff := fun g => gs (g0 + g) - base
        rows_inj := fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
        rows_mem := hrowsm
        goff_zero := by simp [hbase]
        goff_end := rfl
        goff_mono := fun g hg => Nat.sub_le_sub_right (hG.smono (g0 + g) (by omega)).le _
        goff_mem := fun g hg => by rw [hw1 g hg]
        grp_rows := fun g hg => by
          have h1 := hG.rows (g0 + g) (by omega)
          have h2 : base ≤ gs (g0 + g) := hG.mono_le (by omega) (by omega)
          rw [show g0 + (g + 1) = g0 + g + 1 by omega]
          omega
        grp_reads := fun g hg => by
          have hsum := sr2bbl_reads_tel csr.eOff base nB (gs (g0 + g) - base)
            (gs (g0 + (g + 1)) - base) (Nat.sub_le_sub_right (by
              rw [show g0 + (g + 1) = g0 + g + 1 by omega]
              exact (hG.smono (g0 + g) (by omega)).le) _)
            (Nat.sub_le_sub_right (hG.mono_le (by omega) (by omega)) _) heomono
          have h2 : base ≤ gs (g0 + g) := hG.mono_le (by omega) (by omega)
          have h3 : gs (g0 + g) ≤ gs (g0 + (g + 1)) := by
            rw [show g0 + (g + 1) = g0 + g + 1 by omega]
            exact (hG.smono (g0 + g) (by omega)).le
          have e1 : base + (gs (g0 + g) - base) = gs (g0 + g) := by omega
          have e2 : base + (gs (g0 + (g + 1)) - base) = gs (g0 + (g + 1)) := by omega
          rw [e1, e2] at hsum
          have hr := hG.reads (g0 + g) (by omega)
          rw [show g0 + g + 1 = g0 + (g + 1) by omega] at hr
          have hcap := Hy.capR
          refine le_trans (le_of_eq ?_) ((hsum.le.trans hr).trans hcap)
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k < nB
          · rw [dif_pos hk, if_pos hk]
          · rw [dif_neg hk, if_neg hk]
        ngroups := hnGM.trans Hy.Ms }
    have hBsols : ∀ s, s ∈ sr2bdSolsAt csr B.pos ↔ s ∈ srListSols inst ∧ base ≤ s.v.val ∧
        s.v.val < gs (g0 + nG) := by
      intro s
      rw [sr2bdSolsAt_batch B s]
      constructor
      · rintro ⟨h1, k, hk⟩
        rw [← hk]; exact ⟨h1, by simp [B], by simp [B]; omega⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, ⟨s.v.val - base, by omega⟩, Fin.ext (by simp [B]; omega)⟩
    have hdisjB : Disjoint (sr2bblSolsLt inst base) (sr2bdSolsAt csr B.pos) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      rw [hBsols] at h2
      simp only [sr2bblSolsLt, Finset.mem_filter] at h1
      omega
    have hunion : sr2bblSolsLt inst base ∪ sr2bdSolsAt csr B.pos =
        sr2bblSolsLt inst (gs (g0 + nG)) := by
      ext s
      rw [Finset.mem_union, hBsols]
      simp only [sr2bblSolsLt, Finset.mem_filter]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        by_cases h : s.v.val < base
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, by omega, h2⟩
    have hcardB : len + (sr2bdSolsAt csr B.pos).card ≤ (srListSols inst).card := by
      rw [hLlen, ← Finset.card_union_of_disjoint hdisjB, hunion]
      exact Finset.card_filter_le _ _
    set OUT := OUT0 + 5 * len with hOUT
    have hoB : OUT + 5 * (sr2bdSolsAt csr B.pos).card ≤ SCR := by omega
    have hdB : ∀ a, sr2bdIn csr HIST nB nG (IDS + base) GB a →
        a < OUT ∨ OUT + 5 * (sr2bdSolsAt csr B.pos).card ≤ a := by
      intro a ha
      rcases ha with h | h | h | h
      · rcases Hy.inDisj a (Or.inl h) with h' | h'
        · left; omega
        · right; omega
      · rcases Hy.inDisj a (Or.inr h) with h' | h'
        · left; omega
        · right; omega
      · right; omega
      · right; omega
    have hR := Hy.batch μ1 csr nB nG (IDS + base) GB OUT B pre' (by omega) (by omega) hoB hdB
    -- the call
    have hm := Hy.hm
    have gO : loc1 (21 + m + 2) = ((OUT : ℕ) : ℤ) := L1.out
    have g16 : loc1 16 = IDS := by rw [L1.args 16 (by omega), a16]
    have g17'' : loc1 17 = GS := by rw [L1.args 17 (by omega), a17]
    have g18 : loc1 18 = GB := by rw [L1.args 18 (by omega), a18]
    have g20 : loc1 20 = SCR := by rw [L1.args 20 (by omega), a20]
    have hrdE : μ1 (GS + g0 + nG) = (gs (g0 + nG) : ℤ) := by
      rw [hw2 _ (Or.inl (by omega)), show GS + g0 + nG = GS + (g0 + nG) by omega]
      exact hgsμ _ (by omega)
    have gnB : SrGives lim ⟨loc1, μ1⟩ (Light.M (v 17 +' v (21 + m) +' v (21 + m + 1)) -' v (21 + m + 6))
        ((nB : ℕ) : ℤ) :=
      sr_gv_subN (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var g17'') (sr_gv_var L1.g0)
        (hw (GS + g0) (by omega))) (sr_gv_var hn1) (hw (GS + g0 + nG) (by omega))) (by omega)
        hrdE) (sr_gv_var hb1) hbe (hw nB (by omega))
    have gR : SrGives lim ⟨loc1, μ1⟩ (v 16 +' v (21 + m + 6)) ((IDS + base : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var g16) (sr_gv_var hb1) (hw (IDS + base) (by omega))
    unfold sr2bblCallT
    refine Ends.callThen hR ?_ ⟨fun e he => ?_, ?_⟩ (by omega)
      (by rw [sr2bbl_callArgs_cost]; simp only [Light.M, Expr.cost] at *; omega)
    rotate_left
    · simp only [sr2bblCallArgs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false, sr2bblEsArgs] at he
      rcases he with ((⟨q, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨q, -, rfl⟩)
      · trivial
      · exact gnB.1
      · trivial
      · exact gR.1
      · trivial
      · trivial
      · trivial
      · trivial
    · simp only [sr2bblCallArgs, List.map_append]
      rw [sr2brl_pre_vals (sr2bbl_pre14_len N csr0 HIST Kd eb)
        (sr2bbl_LA_split N csr0 HIST Kd eb ng M IDS GS GB OUT0 SCR es)
        (fun q hq => L1.args q (by omega)),
        sr2bbl_es_vals hm (fun q hq => (L1.args (21 + q) (by omega)).trans (aes q))]
      simp only [List.map_cons, List.map_nil]
      rw [gnB.2, gR.2]
      simp only [Expr.val, hn1, g18, gO, g20, sr2bbl_args_split, List.append_assoc,
        List.cons_append, List.nil_append]
      rfl
    intro r μ2 hpost
    obtain ⟨outList, hnd2, hfs2, hr, hseg2, hkeep2⟩ := hpost
    rw [sr2bbl_callArgs_cost]
    have hlen2 : outList.length = (sr2bdSolsAt csr B.pos).card := by
      rw [← List.toFinset_card_of_nodup hnd2, hfs2]
    have L3 := L1.upd (x := 21 + m + 5) (by omega) (by omega) (by omega) r
    have gr : Function.update loc1 (21 + m + 5) r (21 + m + 5) = ((outList.length : ℕ) : ℤ) := by
      simp [hr]
    refine sr_setThen ((OUT + 5 * outList.length : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var L3.out) (sr_gv_mulN (sr_gv_const (by omega)) (sr_gv_var gr)
        (hw _ (by omega))) (hw _ (by omega))) (by simp only [Expr.cost]; omega)
    refine sr_setThen ((len + outList.length : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var (by rw [Function.update_of_ne (by omega)]; exact L3.tot))
        (sr_gv_var (by rw [Function.update_of_ne (by omega)]; exact gr)) (hw _ (by omega)))
      (by simp only [Expr.cost]; omega)
    refine sr_set ((g0 + nG : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var (by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact L3.g0))
        (sr_gv_var (by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact hn1)) (hw _ (by omega)))
      (by simp only [Expr.cost]; omega)
    refine ⟨⟨g0 + nG, Lacc ++ outList, by omega, ⟨fun q hq => ?_, by simp, ?_, ?_⟩, ?_, ?_, ?_,
      ?_⟩, by simp [hnG]⟩
    · simp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact L3.args q hq
    · simp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self, List.length_append, hOUT, hlen]
      push_cast; ring
    · simp only
      rw [Function.update_of_ne (by omega), Function.update_self, List.length_append, hlen]
    · refine List.Nodup.append hnd hnd2 ?_
      intro x hx1 hx2
      have h1 : x ∈ sr2bblSolsLt inst base := by rw [← hfs]; exact List.mem_toFinset.2 hx1
      have h2 : x ∈ sr2bdSolsAt csr B.pos := by
        have := List.mem_toFinset.2 hx2; rw [hfs2] at this; exact this
      exact Finset.disjoint_left.1 hdisjB h1 h2
    · show (Lacc ++ outList).toFinset = sr2bblSolsLt inst (gs (g0 + nG))
      rw [List.toFinset_append, hfs, hfs2, hunion]
    · show Seg μ2 OUT0 ((Lacc ++ outList).flatMap srSolWords)
      rw [List.flatMap_append]
      refine sr2nl_seg_append ?_ ?_
      · refine Seg.congr hseg fun i hi => ?_
        rw [srSolWords_flatMap_length] at hi
        rw [hkeep2 (OUT0 + i) (by omega) trivial (Or.inl (by omega))]
        rw [hw2 _ (Or.inl (by omega))]
      · rw [srSolWords_flatMap_length]; exact hseg2
    · intro a ha hor hgb
      show μ2 a = μ0 a
      rw [List.length_append] at hor
      rw [hkeep2 a ha trivial (by omega), hw2 a (by omega)]
      exact hkeep a ha (by omega) hgb
  -- `nG`
  unfold sr2bblIter
  refine sr_setThen ((ng - g0 : ℕ) : ℤ) ?_ (sr_gv_subN (sr_gv_var g14) (sr_gv_var L.g0)
    (by omega) (hw _ (by omega))) (by simp only [Expr.cost]; omega)
  have L1 := L.upd (x := 21 + m + 1) (by omega) (by omega) (by omega) ((ng - g0 : ℕ) : ℤ)
  refine Ends.iteIffThen (M < ng - g0) (fun h => ?_) (fun h => ?_)
    ⟨⟨trivial, trivial⟩, ?_⟩ (by simp only [Cond.cost, Expr.cost]; omega)
  · refine sr_setThen (M : ℤ) ((hrest _ (L1.upd (by omega) (by omega) (by omega) _) (by
      simp [hnG, min_eq_left h.le])).mono (by simp only [Cond.cost, Expr.cost]; omega)
      fun _ h => h) (sr_gv_var (by rw [Function.update_of_ne (by omega)]; exact g15))
      (by simp only [Cond.cost, Expr.cost]; omega)
  · refine Ends.skipThen ((hrest _ L1 (by simp [hnG]; omega)).mono
      (by simp only [Cond.cost, Expr.cost]; omega) fun _ h => h)
  · simp only [Cond.Holds, Expr.val]
    rw [Function.update_of_ne (by omega), g15, Function.update_self]
    omega

/-- The output of the batch loop. -/
def Sr2bblLOut {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) (μ0 : ℕ → ℤ)
    (GB OUT0 SCR : ℕ) (r : ℤ) (μ' : ℕ → ℤ) : Prop :=
  ∃ L : List (SrSol numR numI numJ w), L.Nodup ∧ L.toFinset = srListSols inst ∧
    r = L.length ∧ Seg μ' OUT0 (L.flatMap srSolWords) ∧
    ∀ a < SCR, (a < OUT0 ∨ OUT0 + 5 * L.length ≤ a) → (a < GB ∨ GB + numR + 1 ≤ a) → μ' a = μ0 a

/-- The time of the batch loop. -/
def sr2bblLT (m ng M TB : ℕ) : ℕ := ((ng + M - 1) / M) * (TB + (min M ng + 1) * 25 + m + 124) + 20

set_option maxHeartbeats 1000000 in
/-- **The batch loop.** -/
theorem sr2bbl_loop_meets
    (Hy : Sr2bblLHyp lim P dp iB m S ηb N es inst μ0 csr0 HIST Kd eb ng M IDS GS GB OUT0 SCR
      SCRATCH capR capE TB gs) {p : ℕ} (hp : P[p]? = some (sr2bblLBody iB m)) :
    Meets lim P p dp (sr2bblLA N csr0 HIST Kd eb ng M IDS GS GB OUT0 SCR es) μ0
      (sr2bblLT m ng M TB) (Sr2bblLOut inst μ0 GB OUT0 SCR) := by
  have hs := Hy.std
  have hsw := hs.space_le
  have hcw := hs.const_le
  have hG := Hy.grp
  have l5 := Hy.l5
  have l4 := Hy.l4
  set A := sr2bblLA N csr0 HIST Kd eb ng M IDS GS GB OUT0 SCR es with hA
  obtain ⟨a1, a6, a14, a15, a16, a17, a18, a19, a20, aes⟩ :=
    sr2bbl_LA_get N csr0 HIST Kd eb ng M IDS GS GB OUT0 SCR es
  refine Meets.of_body hp ?_
  unfold sr2bblLBody sr2bblLT
  have hw : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    omega
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by simp only [Expr.cost]; omega)
  refine sr_setThen ((OUT0 : ℕ) : ℤ) ?_ (sr_gv_var (by
    rw [Function.update_of_ne (by omega)]; exact a19)) (by simp only [Expr.cost]; omega)
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by simp only [Expr.cost]; omega)
  set loc0 := Function.update (Function.update (Function.update (frame A) (21 + m) ((0 : ℕ) : ℤ))
    (21 + m + 2) ((OUT0 : ℕ) : ℤ)) (21 + m + 3) ((0 : ℕ) : ℤ) with hloc0
  have L0 : Sr2bblLLoc A (21 + m) 0 (OUT0 + 5 * ([] : List (SrSol numR numI numJ w)).length)
      ([] : List (SrSol numR numI numJ w)).length loc0 :=
    ⟨fun q hq => by
      rw [hloc0, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]; rfl,
      by rw [hloc0, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self],
      by simp [hloc0],
      by simp [hloc0]⟩
  have hI0 : Sr2bblLInv m inst μ0 A ng GB OUT0 SCR gs ⟨loc0, μ0⟩ :=
    ⟨0, [], Nat.zero_le _, L0, List.nodup_nil, by
      simp [sr2bblSolsLt, hG.zero], fun i hi => absurd hi (by simp),
      fun a _ _ _ => rfl⟩
  have hq0 : loc0 (21 + m) = 0 := L0.g0
  refine sr_next (((ng + M - 1) / M) * (TB + (min M ng + 1) * 25 + m + 124) + 4)
    (Ends.whileVariant (Sr2bblLInv m inst μ0 A ng GB OUT0 SCR gs)
      (fun σ => (ng - (σ.loc (21 + m)).toNat + M - 1) / M)
      (TB + (min M ng + 1) * 25 + m + 120) hI0 (fun σ _ => ⟨trivial, trivial⟩) ?_
      (Q := fun σ => Sr2bblLInv m inst μ0 A ng GB OUT0 SCR gs σ ∧ σ.loc (21 + m) = ng) ?_
      (by simp only [hq0, Cond.cost, Expr.cost, Int.toNat_zero, Nat.sub_zero]
          apply le_of_eq; ring))
    (by simp only [Expr.cost]; omega) ?_
  · rintro σ hI hc
    obtain ⟨g0, Lacc, hg0le, L, _⟩ := hI
    have hc' : σ.loc (21 + m) < σ.loc 14 := hc
    rw [L.g0, L.args 14 (by omega), a14] at hc'
    have hlt : g0 < ng := by exact_mod_cast hc'
    have hI' : Sr2bblLInv m inst μ0 A ng GB OUT0 SCR gs σ := ⟨g0, Lacc, hg0le, L, by assumption⟩
    refine (sr2bbl_iter_ends Hy hI' L.g0 hlt).mono le_rfl ?_
    rintro σ' ⟨hI'', hg'⟩
    refine ⟨hI'', ?_⟩
    simp only [hg', L.g0, Int.toNat_natCast]
    exact sr2bbl_meas_lt hlt Hy.M1
  · rintro σ hI hc
    obtain ⟨g0, Lacc, hg0le, L, rest⟩ := hI
    have hc' : ¬ σ.loc (21 + m) < σ.loc 14 := hc
    rw [L.g0, L.args 14 (by omega), a14] at hc'
    have : g0 = ng := by omega
    refine ⟨⟨g0, Lacc, hg0le, L, rest⟩, by rw [L.g0, this]⟩
  · rintro ⟨loc, μ⟩ ⟨⟨g0, Lacc, hg0le, L, hnd, hfs, hseg, hkeep⟩, hng⟩
    change loc (21 + m) = ng at hng
    have hg0 : g0 = ng := by have := L.g0; change loc (21 + m) = g0 at this; rw [hng] at this
                             exact_mod_cast this.symm
    subst hg0
    refine sr_set (Lacc.length : ℤ) ?_ (sr_gv_var L.tot) (by simp only [Expr.cost]; omega)
    refine ⟨Lacc, hnd, ?_, by simp, hseg, hkeep⟩
    rw [hfs, hG.last]
    ext s
    simp [sr2bblSolsLt, s.v.isLt]

end iter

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
# Shared-rows 2.8532298: S1b-0, small loops of the band prelude (`ModSr2BandBatchPre`)

Prefix `sr2bbl`.
* `sr2bblPow x t y`: `x := 2^{loc y}` (doubling loop, counter `t`), `sr2bbl_pow_ends`.
* `sr2bblClog cc p kd`: `cc := ⌈log₂ (loc kd)⌉`, `p := 2^cc`, `sr2bbl_clog_ends`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `x := 2^{loc y}`. -/
def sr2bblPow (x t y : ℕ) : Stmt :=
  .set x (k 1) ;; .set t (k 0) ;; .while (v t <' v y) (.set x (v x +' v x) ;; .set t (v t +' k 1))

/-- `cc := ⌈log₂ (loc kd)⌉`, `p := 2^cc`. -/
def sr2bblClog (cc p kd : ℕ) : Stmt :=
  .set cc (k 0) ;; .set p (k 1) ;; .while (v p <' v kd) (.set p (v p +' v p) ;; .set cc (v cc +' k 1))

section loops

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A doubling loop: after `i` rounds `x = 2^i`, `t = i`. -/
theorem sr2bbl_double_ends (hs : Std lim) {x t : ℕ} {c : Cond} {loc μ : ℕ → ℤ} {Q : State → Prop}
    (hxt : x ≠ t) (n : ℕ) (hw : ((2 ^ n : ℕ) : ℤ) ≤ lim.word)
    (hc : ∀ i ≤ n, ∀ loc' : ℕ → ℤ, loc' x = ((2 ^ i : ℕ) : ℤ) → loc' t = (i : ℤ) →
      (∀ q, q ≠ x → q ≠ t → loc' q = loc q) → c.Safe lim ⟨loc', μ⟩ ∧ (c.Holds ⟨loc', μ⟩ ↔ i < n))
    (hQ : ∀ loc' : ℕ → ℤ, loc' x = ((2 ^ n : ℕ) : ℤ) → loc' t = (n : ℤ) →
      (∀ q, q ≠ x → q ≠ t → loc' q = loc q) → Q ⟨loc', μ⟩) {T : ℕ}
    (hT : n * (c.cost + 9) + c.cost + 1 ≤ T) :
    Ends lim P d (.while c (.set x (v x +' v x) ;; .set t (v t +' k 1)))
      ⟨Function.update (Function.update loc x ((2 ^ 0 : ℕ) : ℤ)) t ((0 : ℕ) : ℤ), μ⟩ T Q := by
  have h1 := hs.space_le
  have h2 := hs.const_le
  refine Ends.whileConst (fun i σ => σ.mem = μ ∧ σ.loc x = ((2 ^ i : ℕ) : ℤ) ∧ σ.loc t = (i : ℤ) ∧
      (∀ q, q ≠ x → q ≠ t → σ.loc q = loc q) ∧ i ≤ n) n 8 ⟨rfl, by simp [hxt], by simp,
      fun q h1 h2 => by simp [h1, h2], Nat.zero_le _⟩ ?_ ?_ (by omega)
  · rintro i ⟨loc', μ'⟩ hi ⟨hm, hx, ht, ho, -⟩
    simp only at hm hx ht ho
    subst hm
    obtain ⟨hcs, hch⟩ := hc i hi.le loc' hx ht ho
    have hpow : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; ring
    have hwi : ((2 ^ (i + 1) : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hi) hw
    refine ⟨hcs, hch.2 hi, ?_⟩
    refine sr_setThen ((2 ^ (i + 1) : ℕ) : ℤ) ?_ (by
      rw [← hpow]; exact sr_gv_addN (sr_gv_var hx) (sr_gv_var hx) (by rw [hpow]; exact hwi))
      (by simp only [Expr.cost]; omega)
    refine sr_set ((i + 1 : ℕ) : ℤ) ⟨rfl, by simp [hxt], by simp, fun q h1 h2 => by
      simp [h1, h2, ho q h1 h2], by omega⟩
      (sr_gv_addN (sr_gv_var (by rw [Function.update_of_ne (Ne.symm hxt)]; exact ht))
        (sr_gv_const (by omega)) (le_trans (by exact_mod_cast (show i + 1 ≤ 2 ^ (i + 1) from
          (Nat.lt_two_pow_self).le)) hwi))
      (by simp only [Expr.cost]; omega)
  · rintro ⟨loc', μ'⟩ ⟨hm, hx, ht, ho, -⟩
    simp only at hm hx ht ho
    subst hm
    obtain ⟨hcs, hch⟩ := hc n le_rfl loc' hx ht ho
    exact ⟨hcs, fun h => absurd (hch.1 h) (lt_irrefl n), hQ loc' hx ht ho⟩

/-- **`x := 2^{loc y}`.** -/
theorem sr2bbl_pow_ends (hs : Std lim) {x t y n : ℕ} {loc μ : ℕ → ℤ} {Q : State → Prop}
    (hxt : x ≠ t) (hxy : y ≠ x) (hty : y ≠ t) (hy : loc y = n)
    (hw : ((2 ^ n : ℕ) : ℤ) ≤ lim.word)
    (hQ : ∀ loc' : ℕ → ℤ, loc' x = ((2 ^ n : ℕ) : ℤ) → loc' t = (n : ℤ) →
      (∀ q, q ≠ x → q ≠ t → loc' q = loc q) → Q ⟨loc', μ⟩) :
    Ends lim P d (sr2bblPow x t y) ⟨loc, μ⟩ (n * 12 + 10) Q := by
  have h2 := hs.const_le
  unfold sr2bblPow
  refine sr_setThen ((2 ^ 0 : ℕ) : ℤ) ?_ (sr_gv_const (c := 1) (by omega))
    (by simp only [Expr.cost]; omega)
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by simp only [Expr.cost]; omega)
  refine sr2bbl_double_ends (c := v t <' v y) hs hxt n hw (fun i hi loc' hx ht ho => ⟨⟨trivial, trivial⟩, ?_⟩) hQ
    (by simp only [Cond.cost, Expr.cost]; omega)
  change loc' t < loc' y ↔ i < n
  rw [ht, ho y hxy hty, hy]
  exact Int.ofNat_lt

/-- **`cc := ⌈log₂ Kd⌉`** for `1 ≤ Kd`: `Kd ≤ 2^cc < 2 Kd`. -/
theorem sr2bbl_clog_ends (hs : Std lim) {cc p kd Kd : ℕ} {loc μ : ℕ → ℤ} {Q : State → Prop}
    (hcp : p ≠ cc) (hk1 : kd ≠ p) (hk2 : kd ≠ cc) (hy : loc kd = Kd) (hK : 1 ≤ Kd)
    (hw : ((2 * Kd : ℕ) : ℤ) ≤ lim.word)
    (hQ : ∀ loc' : ℕ → ℤ, loc' p = ((2 ^ Nat.clog 2 Kd : ℕ) : ℤ) →
      loc' cc = (Nat.clog 2 Kd : ℤ) → (∀ q, q ≠ p → q ≠ cc → loc' q = loc q) → Q ⟨loc', μ⟩) :
    Ends lim P d (sr2bblClog cc p kd) ⟨loc, μ⟩ (Nat.clog 2 Kd * 12 + 10) Q := by
  have h2 := hs.const_le
  set c := Nat.clog 2 Kd with hc
  have hle : Kd ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) Kd
  have hmin : ∀ i < c, 2 ^ i < Kd := by
    intro i hi
    by_contra h
    have := Nat.clog_le_of_le_pow (b := 2) (not_lt.mp h)
    omega
  have h2c : 2 ^ c ≤ 2 * Kd := by
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · rw [h0]; omega
    · have := hmin (c - 1) (by omega)
      have e : 2 ^ c = 2 * 2 ^ (c - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
  unfold sr2bblClog
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by simp only [Expr.cost]; omega)
  refine sr_setThen ((2 ^ 0 : ℕ) : ℤ) ?_ (sr_gv_const (c := 1) (by omega))
    (by simp only [Expr.cost]; omega)
  rw [Function.update_comm (Ne.symm hcp)]
  refine sr2bbl_double_ends (c := v p <' v kd) hs hcp c (le_trans (by exact_mod_cast h2c) hw)
    (fun i hi loc' hx ht ho => ⟨⟨trivial, trivial⟩, ?_⟩) hQ
    (by simp only [Cond.cost, Expr.cost]; omega)
  change loc' p < loc' kd ↔ i < c
  rw [hx, ho kd hk1 hk2, hy]
  constructor
  · intro h
    by_contra h'
    have : 2 ^ c ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : (2 ^ i : ℕ) < Kd := by exact_mod_cast h
    omega
  · intro h
    exact_mod_cast hmin i h

end loops

/-! ## The exponent procedure -/

/-- `x := max x 1`. -/
def sr2bblMax1 (x : ℕ) : Stmt := .ite (v x <' k 1) (.set x (k 1)) .skip
/-- `x := min x y`. -/
def sr2bblMin (x y : ℕ) : Stmt := .ite (v y <' v x) (.set x (v y)) .skip

/-- `x := x − e` truncated at `0`. -/
def sr2bblTsub (x : ℕ) (e : Expr) : Stmt := .ite (v x <' e) (.set x (k 0)) (.set x (v x -' e))

/-- **The exponent procedure.** Args `[Kd, numJ, S]` with the spec words at `S`: returns
`K = max 1 (min Kd numJ)` and writes `eb, 2^eb, 2^{eR − eb}, 2^{eA}` at `S + 7 .. S + 10`. -/
def sr2bblPBody : Stmt :=
  .set 3 (v 0) ;; sr2bblMin 3 1 ;; sr2bblMax1 3 ;;
  sr2bblClog 4 5 3 ;;
  .set 6 (v 4 +' M (v 2 +' k 5)) ;; sr2bblTsub 6 (M (v 2 +' k 2)) ;;
  .set 7 (M (v 2 +' k 5)) ;; sr2bblTsub 7 (M (v 2 +' k 4) +' k 1) ;;
  sr2bblMin 6 7 ;;
  .store (v 2 +' k 7) (v 6) ;;
  sr2bblPow 9 8 6 ;; .store (v 2 +' k 8) (v 9) ;;
  .set 7 (M (v 2)) ;; sr2bblTsub 7 (v 6) ;; sr2bblPow 9 8 7 ;; .store (v 2 +' k 9) (v 9) ;;
  .set 7 (M (v 2 +' k 1)) ;; sr2bblPow 9 8 7 ;; .store (v 2 +' k 10) (v 9) ;;
  .set 0 (v 3)

/-- The degree cap `K = max 1 (min Kd numJ)`. -/
def sr2bblK (Kd numJ : ℕ) : ℕ := max 1 (min Kd numJ)

/-- The output of the exponent procedure. -/
def Sr2bblPOut (μ : ℕ → ℤ) (S Kd numJ eR eA eB eG ew : ℕ) (r : ℤ) (μ' : ℕ → ℤ) : Prop :=
  r = sr2bblK Kd numJ ∧
    μ' (S + 7) = (sr2bblEb (Nat.clog 2 (sr2bblK Kd numJ)) eB ew eG : ℕ) ∧
    μ' (S + 8) = ((2 ^ sr2bblEb (Nat.clog 2 (sr2bblK Kd numJ)) eB ew eG : ℕ) : ℤ) ∧
    μ' (S + 9) = ((2 ^ (eR - sr2bblEb (Nat.clog 2 (sr2bblK Kd numJ)) eB ew eG) : ℕ) : ℤ) ∧
    μ' (S + 10) = ((2 ^ eA : ℕ) : ℤ) ∧ ∀ a, (a < S + 7 ∨ S + 11 ≤ a) → μ' a = μ a

/-- The time of the exponent procedure. -/
def sr2bblPT (Kd numJ eR eA ew : ℕ) : ℕ :=
  12 * (Nat.clog 2 (sr2bblK Kd numJ) + eR + eA + ew) + 400

section proc

variable {lim : Limits} {P : Program} {d : ℕ}

theorem sr2bbl_frame2 {l : List ℤ} {x y : ℕ} {a b : ℤ} {loc' : ℕ → ℤ} (hxy : x ≠ y)
    (hx : loc' x = a) (hy : loc' y = b) (ho : ∀ q, q ≠ x → q ≠ y → loc' q = frame l q) :
    loc' = frame (setLocal (setLocal l x a) y b) := by
  funext q
  rw [frame_setLocal, frame_setLocal]
  by_cases h1 : q = y
  · subst h1; simp [hy]
  · by_cases h2 : q = x
    · subst h2; simp [h1, hx]
    · simp [h1, h2, ho q h2 h1]

theorem sr2bbl_fmax_then (hs : Std lim) {l : List ℤ} {x c0 : ℕ} {z : ℤ} {rest : Stmt}
    {μ : ℕ → ℤ} {T : ℕ} {Q : State → Prop} (hc0 : c0 ≤ 1) (hx : frame l x = z)
    (h : Ends lim P d rest ⟨frame (setLocal l x (max z c0)), μ⟩ (T - 6) Q) (hT : 6 ≤ T) :
    Ends lim P d (.ite (v x <' k c0) (.set x (k c0)) .skip ;; rest) ⟨frame l, μ⟩ T Q := by
  have h2 := hs.const_le
  refine Ends.iteIffThen (z < c0) (fun hz => ?_) (fun hz => ?_)
    ⟨⟨trivial, by simp [Expr.Safe]; omega⟩, by change frame l x < (c0 : ℤ) ↔ _; rw [hx]⟩
    (by simp only [Cond.cost, Expr.cost]; omega)
  · refine Ends.setToThen (c0 : ℤ) ?_ (by simp [Expr.Safe]; omega)
      (by simp only [Cond.cost, Expr.cost]; omega)
    rw [show max z (c0 : ℤ) = c0 by omega] at h
    exact h.mono (by simp only [Cond.cost, Expr.cost]; omega) fun _ h => h
  · refine Ends.skipThen ?_
    rw [show max z (c0 : ℤ) = z by omega, ← hx, ← update_frame_setLocal,
      Function.update_eq_self] at h
    exact h.mono (by simp only [Cond.cost, Expr.cost]; omega) fun _ h => h

theorem sr2bbl_fmin_then {l : List ℤ} {x y : ℕ} {a b : ℤ} {rest : Stmt}
    {μ : ℕ → ℤ} {T : ℕ} {Q : State → Prop} (hx : frame l x = a) (hy : frame l y = b)
    (h : Ends lim P d rest ⟨frame (setLocal l x (min a b)), μ⟩ (T - 6) Q) (hT : 6 ≤ T) :
    Ends lim P d (.ite (v y <' v x) (.set x (v y)) .skip ;; rest) ⟨frame l, μ⟩ T Q := by
  refine Ends.iteIffThen (b < a) (fun hz => ?_) (fun hz => ?_)
    ⟨⟨trivial, trivial⟩, by change frame l y < frame l x ↔ _; rw [hx, hy]⟩
    (by simp only [Cond.cost, Expr.cost]; omega)
  · refine Ends.setToThen b ?_ ⟨trivial, by change frame l y = b; exact hy⟩
      (by simp only [Cond.cost, Expr.cost]; omega)
    rw [show min a b = b by omega] at h
    exact h.mono (by simp only [Cond.cost, Expr.cost]; omega) fun _ h => h
  · refine Ends.skipThen ?_
    rw [show min a b = a by omega, ← hx, ← update_frame_setLocal,
      Function.update_eq_self] at h
    exact h.mono (by simp only [Cond.cost, Expr.cost]; omega) fun _ h => h

theorem sr2bbl_ftsub_then (hs : Std lim) {l : List ℤ} {x : ℕ} {e : Expr} {a b : ℕ} {rest : Stmt}
    {μ : ℕ → ℤ} {T : ℕ} {Q : State → Prop} (hx : frame l x = a)
    (he : SrGives lim ⟨frame l, μ⟩ e b) (hwa : (a : ℤ) ≤ lim.word)
    (h : Ends lim P d rest ⟨frame (setLocal l x ((a - b : ℕ) : ℤ)), μ⟩ (T - (2 * e.cost + 6)) Q)
    (hT : 2 * e.cost + 6 ≤ T) :
    Ends lim P d (sr2bblTsub x e ;; rest) ⟨frame l, μ⟩ T Q := by
  have h2 := hs.const_le
  unfold sr2bblTsub
  refine Ends.iteIffThen (a < b) (fun hz => ?_) (fun hz => ?_)
    ⟨⟨trivial, he.1⟩, by change frame l x < e.val _ ↔ _; rw [hx, he.2]; exact Int.ofNat_lt⟩
    (by simp only [Cond.cost, Expr.cost]; omega)
  · refine Ends.setToThen ((0 : ℕ) : ℤ) ?_ (by simp [Expr.Safe]; omega)
      (by simp only [Cond.cost, Expr.cost]; omega)
    rw [show a - b = 0 by omega] at h
    exact h.mono (by simp only [Cond.cost, Expr.cost]; omega) fun _ h => h
  · refine Ends.setToThen ((a - b : ℕ) : ℤ) ?_ (sr_gv_subN (sr_gv_var hx) he (by omega)
      (le_trans (by omega) hwa)) (by simp only [Cond.cost, Expr.cost]; omega)
    exact h.mono (by simp only [Cond.cost, Expr.cost]; omega) fun _ h => h

set_option maxHeartbeats 4000000 in
/-- **The exponent procedure.** -/
theorem sr2bbl_pre_meets (hs : Std lim) {S Kd numJ eR eA eB eG ew : ℕ} {μ : ℕ → ℤ} {p : ℕ}
    (hp : P[p]? = some sr2bblPBody) (m0 : μ S = eR) (m1 : μ (S + 1) = eA) (m2 : μ (S + 2) = eB)
    (m4 : μ (S + 4) = eG) (m5 : μ (S + 5) = ew) (hsp : S + 11 ≤ lim.space)
    (hw1 : 2 * numJ + eR + eA + eB + eG + ew + 4 ≤ lim.space)
    (hw2 : 2 ^ eR + 2 ^ eA + 2 ^ ew ≤ lim.space) :
    Meets lim P p d [(Kd : ℤ), (numJ : ℤ), (S : ℤ)] μ (sr2bblPT Kd numJ eR eA ew)
      (Sr2bblPOut μ S Kd numJ eR eA eB eG ew) := by
  have h1 := hs.space_le
  have h2 := hs.const_le
  have hw : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    omega
  set K := sr2bblK Kd numJ with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKle : K ≤ numJ + 1 := by
    simp only [hK, sr2bblK]; omega
  set c := Nat.clog 2 K with hc
  have hcle : 2 ^ c ≤ 2 * K := by
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · rw [h0]; omega
    · have := Nat.clog_le_of_le_pow (b := 2) (x := K) (y := c - 1)
      by_contra hlt
      have e : 2 ^ c = 2 * 2 ^ (c - 1) := by rw [← pow_succ']; congr 1; omega
      have : K ≤ 2 ^ (c - 1) := by omega
      have := Nat.clog_le_of_le_pow (b := 2) this
      omega
  have hcK : c ≤ 2 * K := le_trans (Nat.lt_two_pow_self).le hcle
  set e1 := c + ew - eB with he1
  set e2 := ew - (eG + 1) with he2
  set eb := sr2bblEb c eB ew eG with heb
  have hebv : eb = min e1 e2 := by simp only [heb, sr2bblEb, he1, he2]; congr 1
  have heb2 : eb ≤ ew := by rw [hebv]; omega
  have hpb : 2 ^ eb ≤ 2 ^ ew := Nat.pow_le_pow_right (by norm_num) heb2
  have hpM : 2 ^ (eR - eb) ≤ 2 ^ eR := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have gS : ∀ l : List ℤ, frame l 2 = S → ∀ q : ℕ, (q : ℤ) ≤ lim.word →
      S + q ≤ lim.space → SrGives lim ⟨frame l, μ⟩ (v 2 +' k q) ((S + q : ℕ) : ℤ) :=
    fun l hl q hq hq' => sr_gv_addN (sr_gv_var hl) (sr_gv_const hq) (hw _ hq')
  refine Meets.of_body hp ?_
  unfold sr2bblPBody sr2bblPT
  rw [← hK, ← hc]
  refine Ends.setToThen (Kd : ℤ) ?_ (by light_side) (by simp only [Light.M, Expr.cost, Cond.cost]; omega)
  refine sr2bbl_fmin_then (a := Kd) (b := numJ) (by simp) (by simp) ?_ (by simp only [Light.M, Expr.cost, Cond.cost]; omega)
  refine sr2bbl_fmax_then hs (c0 := 1) le_rfl (z := min (Kd : ℤ) numJ) (by simp) ?_
    (by simp only [Light.M, Expr.cost, Cond.cost]; omega)
  rw [show max (min (Kd : ℤ) numJ) ((1 : ℕ) : ℤ) = ((K : ℕ) : ℤ) by
    rw [hK, sr2bblK, Nat.cast_max, Nat.cast_min, max_comm]]
  have hT0 : 6 + 6 + 6 + 2 ≤ 20 := by norm_num
  refine sr_next (c * 12 + 10) (sr2bbl_clog_ends hs (cc := 4) (p := 5) (kd := 3) (by norm_num)
    (by norm_num) (by norm_num) (by simp) hK1 (hw (2 * K) (by omega))
    (Q := fun σ => σ = ⟨frame (setLocal (setLocal (setLocal (setLocal (setLocal
      [(Kd : ℤ), (numJ : ℤ), (S : ℤ)] 3 (Kd : ℤ)) 3 (min (Kd : ℤ) numJ)) 3 ((K : ℕ) : ℤ)) 4
      (c : ℤ)) 5 ((2 ^ c : ℕ) : ℤ)), μ⟩)
    (fun loc' hp hcc ho => by rw [sr2bbl_frame2 (by norm_num) hcc hp (fun q h1 h2 => ho q h2 h1)]))
    (by simp only [Light.M, Expr.cost, Cond.cost]; omega) ?_
  rintro σ rfl
  -- `e1 = c + ew − eB`
  have r5 : ∀ l : List ℤ, frame l 2 = S → SrGives lim ⟨frame l, μ⟩ (M (v 2 +' k 5)) (ew : ℤ) :=
    fun l hl => sr_gv_load (gS l hl 5 (by omega) (by omega)) (by omega) m5
  refine Ends.setToThen (((c + ew : ℕ) : ℤ)) ?_ (sr_gv_addN (sr_gv_var (by simp)) (r5 _ (by simp))
    (hw _ (by omega))) (by simp only [Light.M, Expr.cost, Cond.cost]; omega)
  refine sr2bbl_ftsub_then hs (a := c + ew) (b := eB) (by simp)
    (sr_gv_load (gS _ (by simp) 2 (by omega) (by omega)) (by omega) m2) (hw _ (by omega)) ?_
    (by simp only [Light.M, Expr.cost, Cond.cost]; omega)
  -- `e2 = ew − (eG + 1)`
  refine Ends.setToThen ((ew : ℕ) : ℤ) ?_ (r5 _ (by simp)) (by simp only [Light.M, Expr.cost, Cond.cost]; omega)
  refine sr2bbl_ftsub_then hs (a := ew) (b := eG + 1) (by simp)
    (sr_gv_addN (sr_gv_load (gS _ (by simp) 4 (by omega) (by omega)) (by omega) m4)
      (sr_gv_const (by omega)) (hw _ (by omega))) (hw _ (by omega)) ?_
    (by simp only [Light.M, Expr.cost, Cond.cost]; omega)
  -- `eb = min e1 e2`
  refine sr2bbl_fmin_then (a := ((c + ew - eB : ℕ) : ℤ)) (b := ((ew - (eG + 1) : ℕ) : ℤ))
    (by simp) (by simp) ?_ (by simp only [Light.M, Expr.cost, Cond.cost]; omega)
  rw [show min ((c + ew - eB : ℕ) : ℤ) ((ew - (eG + 1) : ℕ) : ℤ) = ((eb : ℕ) : ℤ) by
    rw [hebv, Nat.cast_min]]
  refine Ends.storeToThen (S + 7) ((eb : ℕ) : ℤ) ?_
    ⟨gS _ (by simp) 7 (by omega) (by omega), sr_gv_var (by simp), by omega⟩
    (by simp only [Light.M, Expr.cost, Cond.cost]; omega)
  -- `2^eb`
  refine sr_next (eb * 12 + 10) (sr2bbl_pow_ends hs (x := 9) (t := 8) (y := 6) (by norm_num)
    (by norm_num) (by norm_num) (by simp) (le_trans (by exact_mod_cast hpb) (hw (2 ^ ew) (le_trans (Nat.le_add_left _ _) hw2)))
    (Q := fun σ => σ = ⟨frame (setLocal (setLocal _ 9 ((2 ^ eb : ℕ) : ℤ)) 8 (eb : ℤ)),
      Function.update μ (S + 7) ((eb : ℕ) : ℤ)⟩)
    (fun loc' hp hcc ho => by rw [sr2bbl_frame2 (by norm_num) hp hcc ho]))
    (by simp only [Light.M, Expr.cost, Cond.cost]; omega) ?_
  rintro σ rfl
  refine Ends.storeToThen (S + 8) ((2 ^ eb : ℕ) : ℤ) ?_
    ⟨gS _ (by simp) 8 (by omega) (by omega), sr_gv_var (by simp), by omega⟩
    (by simp only [Light.M, Expr.cost, Cond.cost]; omega)
  -- `2^{eR − eb}`
  refine Ends.setToThen ((eR : ℕ) : ℤ) ?_ (sr_gv_load (a := S) (sr_gv_var (by simp)) (by omega) (by
    simp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact m0)) (by simp only [Light.M, Expr.cost, Cond.cost]; omega)
  refine sr2bbl_ftsub_then hs (a := eR) (b := eb) (by simp) (sr_gv_var (by simp))
    (hw _ (by omega)) ?_ (by simp only [Light.M, Expr.cost, Cond.cost]; omega)
  refine sr_next ((eR - eb) * 12 + 10) (sr2bbl_pow_ends hs (x := 9) (t := 8) (y := 7)
    (by norm_num) (by norm_num) (by norm_num) (by simp)
    (le_trans (by exact_mod_cast hpM) (hw (2 ^ eR) (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hw2)))
    (Q := fun σ => σ = ⟨frame (setLocal (setLocal _ 9 ((2 ^ (eR - eb) : ℕ) : ℤ)) 8
      ((eR - eb : ℕ) : ℤ)), Function.update (Function.update μ (S + 7) ((eb : ℕ) : ℤ)) (S + 8)
        ((2 ^ eb : ℕ) : ℤ)⟩)
    (fun loc' hp hcc ho => by rw [sr2bbl_frame2 (by norm_num) hp hcc ho]))
    (by simp only [Light.M, Expr.cost, Cond.cost]; omega) ?_
  rintro σ rfl
  refine Ends.storeToThen (S + 9) ((2 ^ (eR - eb) : ℕ) : ℤ) ?_
    ⟨gS _ (by simp) 9 (by omega) (by omega), sr_gv_var (by simp), by omega⟩
    (by simp only [Light.M, Expr.cost, Cond.cost]; omega)
  -- `2^{eA}`
  refine Ends.setToThen ((eA : ℕ) : ℤ) ?_ (sr_gv_load (gS _ (by simp) 1 (by omega) (by omega))
    (by omega) (by
      simp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact m1)) (by simp only [Light.M, Expr.cost, Cond.cost]; omega)
  refine sr_next (eA * 12 + 10) (sr2bbl_pow_ends hs (x := 9) (t := 8) (y := 7)
    (by norm_num) (by norm_num) (by norm_num) (by simp)
    (hw (2 ^ eA) (le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hw2))
    (Q := fun σ => σ = ⟨frame (setLocal (setLocal _ 9 ((2 ^ eA : ℕ) : ℤ)) 8 (eA : ℤ)),
      Function.update (Function.update (Function.update μ (S + 7) ((eb : ℕ) : ℤ)) (S + 8)
        ((2 ^ eb : ℕ) : ℤ)) (S + 9) ((2 ^ (eR - eb) : ℕ) : ℤ)⟩)
    (fun loc' hp hcc ho => by rw [sr2bbl_frame2 (by norm_num) hp hcc ho]))
    (by simp only [Light.M, Expr.cost, Cond.cost]; omega) ?_
  rintro σ rfl
  refine Ends.storeToThen (S + 10) ((2 ^ eA : ℕ) : ℤ) ?_
    ⟨gS _ (by simp) 10 (by omega) (by omega), sr_gv_var (by simp), by omega⟩
    (by simp only [Light.M, Expr.cost, Cond.cost]; omega)
  refine Ends.setTo ((K : ℕ) : ℤ) ?_ (sr_gv_var (by simp)) (by simp only [Light.M, Expr.cost, Cond.cost]; omega)
  refine ⟨by simp [hK], ?_, ?_, ?_, by simp, fun a ha => ?_⟩
  · simp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
  · simp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self]
  · simp only; rw [Function.update_of_ne (by omega), Function.update_self]
  · simp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

end proc

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Shared-rows 2.8532298: S1b-0, the band body (`ModSr2BandBatchBody`)

Prefix `sr2bbl`. The band procedure `sr2bblBBody iS m` (args `sr2bblBA`): spec call (exponents at
`SCRATCH`), the exponent procedure (index 1, `sr2bblPBody`), the grouping procedure (index 2,
`sr2bblGBody`, `IDS = SCRATCH + 11`, `GS = IDS + numR`), the batch loop (index 3, `sr2bblLBody`,
`GB = GS + numR + 1`, `SCR = GB + numR + 1`). `sr2bbl_body_meets` from `Sr2bblBHyp`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The band arguments. -/
def sr2bblBA {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (N : ℕ) (csr : SrListCsr inst μ) (Kd HIST SOLS SCRATCH : ℕ) (es : List ℕ) : List ℤ :=
  [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
    [(Kd : ℤ), (HIST : ℤ), (SOLS : ℤ), (SCRATCH : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))

/-- The batch-loop call arguments. -/
def sr2bblLArgs (m : ℕ) : List Expr :=
  [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 12, v (16 + m), Light.M (v 14 +' k 7), v (17 + m), Light.M (v 14 +' k 9), v 14 +' k 11,
      v 14 +' v 1 +' k 11, v 14 +' v 1 +' v 1 +' k 12, v 13,
      v 14 +' v 1 +' v 1 +' v 1 +' k 13] ++ sr2bblEsArgs 15 m

/-- The band body. -/
def sr2bblBBody (iS iB m : ℕ) : Stmt :=
  .call iS ([v 0, v 14] ++ sr2bblEsArgs 15 m) (15 + m) ;;
  .call 1 [v 11, v 3, v 14] (16 + m) ;;
  .call 2 [v 1, v 6, Light.M (v 14 +' k 8), Light.M (v 14 +' k 10), v 14 +' v 1 +' k 11,
    v 14 +' k 11] (17 + m) ;;
  .call 3 (sr2bblLArgs m) 0


theorem sr2bbl_BA_get {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (N : ℕ) (csr : SrListCsr inst μ) (Kd HIST SOLS SCRATCH : ℕ) (es : List ℕ) :
    let A := sr2bblBA N csr Kd HIST SOLS SCRATCH es
    A.getD 0 0 = N ∧ A.getD 1 0 = numR ∧ A.getD 2 0 = numI ∧ A.getD 3 0 = numJ ∧
    A.getD 4 0 = ((2 ^ w : ℕ) : ℤ) ∧ A.getD 5 0 = csr.T_TAB ∧ A.getD 6 0 = csr.E_OFF ∧
    A.getD 7 0 = csr.E_I ∧ A.getD 8 0 = csr.E_D ∧ A.getD 9 0 = csr.L_OFF ∧
    A.getD 10 0 = csr.L_VAL ∧ A.getD 11 0 = Kd ∧ A.getD 12 0 = HIST ∧ A.getD 13 0 = SOLS ∧
    A.getD 14 0 = SCRATCH ∧
    ∀ q, A.getD (15 + q) 0 = (es.map (fun e : ℕ => (e : ℤ))).getD q 0 := by
  intro A
  simp only [A, sr2bblBA, sr2stCsrArgs, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, true_and]
  intro q
  rw [show 15 + q = q + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [List.getD_cons_succ]

theorem sr2bbl_esArgs_cost (o m : ℕ) : ((sr2bblEsArgs o m).map Expr.cost).sum = m := by
  simp [sr2bblEsArgs, List.map_map, Function.comp_def, Expr.cost]

theorem sr2bbl_LArgs_cost (m : ℕ) : ((sr2bblLArgs m).map Expr.cost).sum ≤ 60 + m := by
  simp only [sr2bblLArgs, List.map_append, List.sum_append, sr2bbl_esArgs_cost,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Light.M, Expr.cost]
  omega

/-- The time of the band body. -/
def sr2bblBT (TS PT numR NB TB M m : ℕ) : ℕ :=
  TS + PT + 100 * numR + NB * (TB + (M + 1) * 25 + m + 124) + 2 * m + 400

/-- The hypotheses of the band body. -/
structure Sr2bblBHyp (lim : Limits) (P : Program) (dp iS iB m : ℕ) (S : Sr2NodeSpec) (ηb : ℚ)
    (N : ℕ) (es : List ℕ) {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (μ : ℕ → ℤ) (csr : SrListCsr inst μ) (Kd HIST SOLS SCRATCH : ℕ)
    (eR eA eB eX eG ew ed TS TB NB : ℕ) : Prop where
  hm : es.length = m
  std : Std lim
  depth : dp + 2 < lim.depth
  exps : sr2stSpecExps S N es = [(eR : ℤ), (eA : ℤ), (eB : ℤ), (eX : ℤ), (eG : ℤ), (ew : ℤ), (ed : ℤ)]
  spec : Meets lim P iS (dp + 1) ([(N : ℤ), (SCRATCH : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ TS
    (fun _ μ' => Seg μ' SCRATCH (sr2stSpecExps S N es) ∧ ∀ a < SCRATCH, μ' a = μ a)
  p1 : P[1]? = some sr2bblPBody
  p2 : P[2]? = some sr2bblGBody
  p3 : P[3]? = some (sr2bblLBody iB m)
  sp : SCRATCH + 3 * numR + 13 ≤ lim.space
  w1 : 2 * numJ + eR + eA + eB + eG + ew + 4 ≤ lim.space
  w2 : 2 ^ eR + 2 ^ eA + 2 ^ ew ≤ lim.space
  wd : csr.eOff numR + 2 ^ eA + inst.capA + 2 ^ ew ≤ lim.space
  pre : Sr2bdPre S ηb N es inst μ csr lim HIST (sr2bblK Kd numJ)
    (sr2bblEb (Nat.clog 2 (sr2bblK Kd numJ)) eB ew eG) SCRATCH
  capR : 2 ^ eA + inst.capA ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + ηb)
  Ms : 2 ^ (eR - sr2bblEb (Nat.clog 2 (sr2bblK Kd numJ)) eB ew eG) ≤
    srExpSizeExact N ((S.st (es.map (srExchRate N))).R -
      srExchRate N (sr2bblEb (Nat.clog 2 (sr2bblK Kd numJ)) eB ew eG) + ηb)
  outB : SOLS + 5 * (srListSols inst).card ≤ SCRATCH
  inDisj : ∀ a, (sr2stIn csr a ∨ (HIST ≤ a ∧ a < HIST + numR * numI * 2 ^ w)) →
    a < SOLS ∨ SOLS + 5 * (srListSols inst).card ≤ a
  batch : Sr2bblBatchOK lim P (dp + 1) iB S ηb N es inst HIST (sr2bblK Kd numJ)
    (sr2bblEb (Nat.clog 2 (sr2bblK Kd numJ)) eB ew eG) (SCRATCH + 3 * numR + 13) TB
  nb : ∀ ng gr ga, ng ≤ 1 + gr + ga →
    gr * 2 ^ sr2bblEb (Nat.clog 2 (sr2bblK Kd numJ)) eB ew eG ≤ numR →
    ga * 2 ^ eA ≤ csr.eOff numR →
    (ng + 2 ^ (eR - sr2bblEb (Nat.clog 2 (sr2bblK Kd numJ)) eB ew eG) - 1) /
      2 ^ (eR - sr2bblEb (Nat.clog 2 (sr2bblK Kd numJ)) eB ew eG) ≤ NB

theorem sr2bbl_LA_eq {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (N : ℕ) (csr : SrListCsr inst μ) (HIST Kd eb ng M IDS GS GB OUT SCR : ℕ) (es : List ℕ) :
    sr2bblLA N csr HIST Kd eb ng M IDS GS GB OUT SCR es =
      [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), (csr.T_TAB : ℤ),
        (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ), (csr.L_OFF : ℤ), (csr.L_VAL : ℤ),
        (HIST : ℤ), (Kd : ℤ), (eb : ℤ), (ng : ℤ), (M : ℤ), (IDS : ℤ), (GS : ℤ), (GB : ℤ),
        (OUT : ℤ), (SCR : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) := by
  simp [sr2bblLA, sr2stCsrArgs]

section body

variable {lim : Limits} {P : Program} {dp iS iB m : ℕ} {S : Sr2NodeSpec} {ηb : ℚ} {N : ℕ}
  {es : List ℕ} {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {Kd HIST SOLS SCRATCH eR eA eB eX eG ew ed TS TB NB : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The band body.** -/
theorem sr2bbl_body_meets
    (H : Sr2bblBHyp lim P dp iS iB m S ηb N es inst μ csr Kd HIST SOLS SCRATCH eR eA eB eX eG ew
      ed TS TB NB) {p : ℕ} (hp : P[p]? = some (sr2bblBBody iS iB m)) :
    Meets lim P p dp (sr2bblBA N csr Kd HIST SOLS SCRATCH es) μ
      (sr2bblBT TS (sr2bblPT Kd numJ eR eA ew) numR NB TB
        (2 ^ (eR - sr2bblEb (Nat.clog 2 (sr2bblK Kd numJ)) eB ew eG)) m)
      (sr2fsPost inst sr2stAll SOLS SCRATCH μ) := by
  have hs := H.std
  have h1 := hs.space_le
  have h2 := hs.const_le
  have hw : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    omega
  have hm := H.hm
  have sp := H.sp
  have hdep := H.depth
  set K := sr2bblK Kd numJ with hK
  set eb := sr2bblEb (Nat.clog 2 K) eB ew eG with heb
  set Mb := 2 ^ (eR - eb) with hMb
  set A := sr2bblBA N csr Kd HIST SOLS SCRATCH es with hA
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, aes⟩ :=
    sr2bbl_BA_get N csr Kd HIST SOLS SCRATCH es
  obtain ⟨XL, hXL⟩ : ∃ XL, XL = NB * (TB + (Mb + 1) * 25 + m + 124) := ⟨_, rfl⟩
  have hin : ∀ a, sr2stIn csr a → a < SCRATCH := H.pre.room.below
  refine Meets.of_body hp ?_
  unfold sr2bblBBody sr2bblBT
  rw [← hXL]
  have c1 : (([v 0, v 14] ++ sr2bblEsArgs 15 m).map Expr.cost).sum = 2 + m := by
    simp only [List.map_append, List.sum_append, sr2bbl_esArgs_cost]; simp [Expr.cost]
  have c4 := sr2bbl_LArgs_cost m
  -- the spec call
  refine Ends.callThen H.spec (fun r1 μ1 hp1 => ?_) ⟨fun e he => ?_, ?_⟩ (by omega)
    (by rw [c1]; omega)
  rotate_left
  · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with (rfl | rfl) | he
    · trivial
    · trivial
    · simp only [sr2bblEsArgs, List.mem_map, List.mem_range] at he
      obtain ⟨q, -, rfl⟩ := he
      trivial
  · simp only [List.map_append, List.map_cons, List.map_nil, Expr.val]
    rw [sr2bbl_es_vals hm (fun q hq => aes q)]
    simp only [frame] at a0 a14 ⊢
    rw [a0, a14]
  obtain ⟨hseg, hk1⟩ := hp1
  rw [H.exps] at hseg
  have m0 : μ1 SCRATCH = eR := by simpa using hseg 0 (by simp)
  have m1 : μ1 (SCRATCH + 1) = eA := by simpa using hseg 1 (by simp)
  have m2 : μ1 (SCRATCH + 2) = eB := by simpa using hseg 2 (by simp)
  have m4 : μ1 (SCRATCH + 4) = eG := by simpa using hseg 4 (by simp)
  have m5 : μ1 (SCRATCH + 5) = ew := by simpa using hseg 5 (by simp)
  set L1 := Function.update (frame A) (15 + m) r1 with hL1
  have l1 : ∀ q, q < 15 + m → L1 q = A.getD q 0 := fun q hq => by
    rw [hL1, Function.update_of_ne (by omega)]; rfl
  -- the exponent procedure
  have hPM := sr2bbl_pre_meets (d := dp + 1) hs H.p1 m0 m1 m2 m4 m5 (by omega) H.w1 H.w2
    (Kd := Kd) (numJ := numJ)
  refine Ends.callThen hPM (fun r2 μ2 hp2 => ?_)
    ⟨fun e he => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl <;> trivial, by
      simp only [List.map_cons, List.map_nil, Expr.val]
      rw [l1 11 (by omega), l1 3 (by omega), l1 14 (by omega), a11, a3, a14]⟩ (by omega)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  obtain ⟨hr2, n7, n8, n9, n10, hk2⟩ := hp2
  rw [← hK] at hr2 n7 n8 n9
  rw [← heb] at n7 n8 n9
  set L2 := Function.update L1 (16 + m) r2 with hL2
  have l2 : ∀ q, q < 15 + m → L2 q = A.getD q 0 := fun q hq => by
    rw [hL2, Function.update_of_ne (by omega)]; exact l1 q hq
  have hk12 : ∀ a < SCRATCH, μ2 a = μ a := fun a ha => by
    rw [hk2 a (Or.inl (by omega)), hk1 a ha]
  -- the grouping procedure
  have hpb : 2 ^ eb ≤ 2 ^ ew := Nat.pow_le_pow_right (by norm_num) (by
    simp only [heb, sr2bblEb]; omega)
  have hwd := H.wd
  have GH : Sr2bblGHyp lim numR csr.E_OFF (2 ^ eb) (2 ^ eA) inst.capA (SCRATCH + numR + 11)
      (SCRATCH + 11) csr.eOff μ2 :=
    { std := hs
      eo_mem := fun v hv => by
        rw [hk12 _ (hin _ (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
        exact csr.heOff_mem v hv
      eo_mono := fun v hv => csr.heOff_mono v hv
      eo_len := fun v hv => by
        have := csr.row_eLen_le ⟨v, hv⟩
        simp only at this; omega
      pb1 := Nat.one_le_two_pow
      cap1 := Nat.one_le_two_pow
      eo_out := fun v hv => Or.inl (by
        have := hin _ (Or.inr (Or.inl ⟨le_add_right le_rfl, by omega⟩) : sr2stIn csr (csr.E_OFF + v))
        omega)
      dis := Or.inr (by omega)
      gsp := by omega
      isp := by omega
      eosp := by
        have := hin _ (Or.inr (Or.inl ⟨le_add_right le_rfl, by omega⟩) :
          sr2stIn csr (csr.E_OFF + numR))
        omega
      wd := by
        have := hw _ hwd
        have hz : ((2 ^ eb : ℕ) : ℤ) ≤ ((2 ^ ew : ℕ) : ℤ) := by exact_mod_cast hpb
        push_cast at this hz ⊢; omega }
  have hGM := sr2bbl_group_meets (d := dp + 1) GH H.p2
  have g1 : SrGives lim ⟨L2, μ2⟩ (v 14) (SCRATCH : ℤ) := sr_gv_var (by rw [l2 14 (by omega), a14])
  have g1' : SrGives lim ⟨L2, μ2⟩ (v 1) (numR : ℤ) := sr_gv_var (by rw [l2 1 (by omega), a1])
  have gld : ∀ q z, q ≤ 12 → μ2 (SCRATCH + q) = z →
      SrGives lim ⟨L2, μ2⟩ (Light.M (v 14 +' k q)) z := fun q z hq hz =>
    sr_gv_load (sr_gv_addN g1 (sr_gv_const (by omega)) (hw _ (by omega))) (by omega) hz
  refine Ends.callThen hGM (fun r3 μ3 hp3 => ?_)
    ⟨fun e he => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · exact (gld 8 _ (by omega) n8).1
      · exact (gld 10 _ (by omega) n10).1
      · exact (sr_gv_addN (sr_gv_addN g1 g1' (hw _ (by omega))) (sr_gv_const (by omega))
          (hw _ (by omega))).1
      · exact (sr_gv_addN g1 (sr_gv_const (by omega)) (hw _ (by omega))).1, by
      simp only [List.map_cons, List.map_nil]
      rw [(gld 8 _ (by omega) n8).2, (gld 10 _ (by omega) n10).2,
        (sr_gv_addN (sr_gv_addN g1 g1' (hw _ (by omega))) (sr_gv_const (by omega))
          (hw _ (by omega))).2, (sr_gv_addN g1 (sr_gv_const (by omega)) (hw _ (by omega))).2]
      simp only [Expr.val]
      rw [l2 1 (by omega), l2 6 (by omega), a1, a6]⟩ (by omega)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Light.M,
      Expr.cost]; omega)
  obtain ⟨gs, ng, hr3, hG, hgsm, hidm, hk3⟩ := hp3
  set L3 := Function.update L2 (17 + m) r3 with hL3
  have l3 : ∀ q, q < 15 + m → L3 q = A.getD q 0 := fun q hq => by
    rw [hL3, Function.update_of_ne (by omega)]; exact l2 q hq
  have l3K : L3 (16 + m) = (K : ℤ) := by
    rw [hL3, Function.update_of_ne (by omega), hL2, Function.update_self, hr2]
  have l3g : L3 (17 + m) = (ng : ℤ) := by rw [hL3, Function.update_self, hr3]
  have hk23 : ∀ a < SCRATCH + 11, μ3 a = μ2 a := fun a ha =>
    hk3 a (Or.inl (by omega)) (Or.inl ha)
  have hk03 : ∀ a < SCRATCH, μ3 a = μ a := fun a ha => by rw [hk23 a (by omega), hk12 a ha]
  have h3 : ∀ a, sr2stIn csr a → μ3 a = μ a := fun a ha => hk03 a (hin a ha)
  have hhist : ∀ a, HIST ≤ a → a < HIST + numR * numI * 2 ^ w → μ3 a = μ a := fun a ha ha' =>
    hk03 a (by have := H.pre.hist_below; omega)
  have LH : Sr2bblLHyp lim P (dp + 1) iB m S ηb N es inst μ3 (sr2nlCsrMove csr h3) HIST K eb ng
      Mb (SCRATCH + 11) (SCRATCH + numR + 11) (SCRATCH + 2 * numR + 12) SOLS
      (SCRATCH + 3 * numR + 13) SCRATCH (2 ^ eA + inst.capA) (2 ^ eA) TB gs :=
    { hm := hm
      std := hs
      pre := sr2brl_pre_move H.pre h3 hhist le_rfl le_rfl
      grp := hG
      capR := H.capR
      gsm := hgsm
      idm := hidm
      M1 := Nat.one_le_two_pow
      Ms := H.Ms
      l1 := by omega
      l2 := by omega
      l3 := by omega
      l4 := by omega
      l5 := by omega
      outB := H.outB
      inDisj := H.inDisj
      depth := by omega
      batch := H.batch }
  have hLM := sr2bbl_loop_meets LH H.p3
  have hLT : sr2bblLT m ng Mb TB ≤ XL + 20 := by
    obtain ⟨gr, ga, hc1, hc2, hc3⟩ := hG.count
    have hnb := H.nb ng gr ga hc1 hc2 hc3
    unfold sr2bblLT
    rw [hXL]
    have := min_le_left Mb ng
    exact Nat.add_le_add_right (Nat.mul_le_mul hnb (by omega)) 20
  have hLM' := hLM.mono_time hLT
  -- the loop arguments
  have v3 : ∀ q, q < 15 + m → ∀ z, A.getD q 0 = z → Expr.val ⟨L3, μ3⟩ (v q) = z :=
    fun q hq z hz => by simp only [Expr.val]; rw [l3 q hq, hz]
  have f14 : SrGives lim ⟨L3, μ3⟩ (v 14) (SCRATCH : ℤ) := sr_gv_var (by rw [l3 14 (by omega), a14])
  have f1 : SrGives lim ⟨L3, μ3⟩ (v 1) (numR : ℤ) := sr_gv_var (by rw [l3 1 (by omega), a1])
  have fld : ∀ q z, q ≤ 10 → μ2 (SCRATCH + q) = z →
      SrGives lim ⟨L3, μ3⟩ (Light.M (v 14 +' k q)) z := fun q z hq hz =>
    sr_gv_load (sr_gv_addN f14 (sr_gv_const (by omega)) (hw _ (by omega))) (by omega)
      (by change μ3 (SCRATCH + q) = z; rw [hk23 _ (by omega)]; exact hz)
  have fI := sr_gv_addN f14 (sr_gv_const (c := 11) (by omega)) (hw _ (by omega))
  have fG := sr_gv_addN (sr_gv_addN f14 f1 (hw _ (by omega))) (sr_gv_const (c := 11) (by omega))
    (hw _ (by omega))
  have fB := sr_gv_addN (sr_gv_addN (sr_gv_addN f14 f1 (hw _ (by omega))) f1 (hw _ (by omega)))
    (sr_gv_const (c := 12) (by omega)) (hw _ (by omega))
  have fS := sr_gv_addN (sr_gv_addN (sr_gv_addN (sr_gv_addN f14 f1 (hw _ (by omega))) f1
    (hw _ (by omega))) f1 (hw _ (by omega))) (sr_gv_const (c := 13) (by omega)) (hw _ (by omega))
  have c2 : (List.map Expr.cost [v 11, v 3, v 14]).sum = 3 := by simp [Expr.cost]
  have c3 : (List.map Expr.cost [v 1, v 6, Light.M (v 14 +' k 8), Light.M (v 14 +' k 10),
      v 14 +' v 1 +' k 11, v 14 +' k 11]).sum ≤ 40 := by simp [Light.M, Expr.cost]
  rw [c1] at *
  refine Ends.callLast hLM' (fun r4 μ4 hp4 => ?_) ⟨fun e he => ?_, ?_⟩ (by omega)
    (by rw [c2]; omega)
  · obtain ⟨Lo, hnd, hfs, hr, hseg4, hk4⟩ := hp4
    refine ⟨Lo, hnd, by
      rw [show srListSolsMasked inst sr2stAll = srListSols inst by
        unfold srListSolsMasked sr2stAll; simp]; exact hfs, by simp [hr], hseg4,
      fun a ha hout => ?_⟩
    change μ4 a = μ a
    rw [hk4 a (by omega) hout (Or.inl (by omega)), hk03 a ha]
  · simp only [sr2bblLArgs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | he
    all_goals first
      | exact (fld 7 _ (by omega) n7).1
      | exact (fld 9 _ (by omega) n9).1
      | exact fI.1
      | exact fG.1
      | exact fB.1
      | exact fS.1
      | exact trivial
      | skip
    simp only [sr2bblEsArgs, List.mem_map, List.mem_range] at he
    obtain ⟨q, -, rfl⟩ := he
    trivial
  · rw [sr2bbl_LA_eq]
    simp only [sr2bblLArgs, List.map_append, List.map_cons, List.map_nil]
    rw [sr2bbl_es_vals hm (fun q hq => (l3 (15 + q) (by omega)).trans (aes q))]
    rw [v3 0 (by omega) _ a0, v3 1 (by omega) _ a1, v3 2 (by omega) _ a2, v3 3 (by omega) _ a3,
      v3 4 (by omega) _ a4, v3 5 (by omega) _ a5, v3 6 (by omega) _ a6, v3 7 (by omega) _ a7,
      v3 8 (by omega) _ a8, v3 9 (by omega) _ a9, v3 10 (by omega) _ a10,
      v3 12 (by omega) _ a12, v3 13 (by omega) _ a13, (fld 7 _ (by omega) n7).2,
      (fld 9 _ (by omega) n9).2, fI.2, fG.2, fB.2, fS.2]
    simp only [Expr.val, l3K, l3g]
    push_cast
    ring_nf
    rw [hMb]; push_cast; rfl

end body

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
# Shared-rows 2.8532298: S1b-0, need and cost of the band (`ModSr2BandBatchCost`)

Prefix `sr2bbl`. `sr2bblNeed` (spec need at `[N]`, batch need, words up to `64 (N+1)^4`, the
`3 numR + 13` scratch cells of the band), `sr2bbl_need_poly`, and the abstract cost bound
`sr2bbl_cost_abs`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The need of the band at `[N, numR, numI, numJ, 2^w]`. -/
def sr2bblNeedX (sS kS sB kB : ℕ) (a b c d e : ℕ) : ℕ :=
  polyBound sS kS [a] + polyBound sB kB [a, b, c, d, e] + 64 * (a + 1) ^ 4 + b * c * e +
    3 * b + 2 * d + 100

/-- The need of the band. -/
def sr2bblNeed (sS kS sB kB : ℕ) : List ℕ → Need
  | [a, b, c, d, e] =>
      { word := sr2bblNeedX sS kS sB kB a b c d e, cells := sr2bblNeedX sS kS sB kB a b c d e,
        depth := sr2bblNeedX sS kS sB kB a b c d e }
  | _ => ⟨0, 0, 0⟩

theorem sr2bbl_needX_poly (sS kS sB kB a b c d e : ℕ) :
    sr2bblNeedX sS kS sB kB a b c d e ≤ polyBound (sS + sB + 10) (kS + kB + 4) [a, b, c, d, e] := by
  set U := (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * (e + 1)))) with hU
  have hPB : ∀ s k, polyBound s k [a, b, c, d, e] = 2 ^ s * U ^ k := by
    intro s k; simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, hU]
  have hPS : polyBound sS kS [a] = 2 ^ sS * (a + 1) ^ kS := by
    simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hU1 : 1 ≤ U := by rw [hU]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have haU : a + 1 ≤ U := by
    rw [hU]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hbU : b * c * e ≤ U := by
    rw [hU]
    calc b * c * e ≤ (b + 1) * (c + 1) * (e + 1) := by gcongr <;> omega
      _ = 1 * ((b + 1) * ((c + 1) * (1 * (e + 1)))) := by ring
      _ ≤ (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * (e + 1)))) := by gcongr <;> omega
  have hbU' : b + 1 ≤ U := by
    rw [hU]
    calc b + 1 = 1 * ((b + 1) * (1 * (1 * 1))) := by ring
      _ ≤ (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * (e + 1)))) := by gcongr <;> omega
  have hdU : d + 1 ≤ U := by
    rw [hU]
    calc d + 1 = 1 * (1 * (1 * ((d + 1) * 1))) := by ring
      _ ≤ (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * (e + 1)))) := by gcongr <;> omega
  set k := kS + kB + 4
  have pk : ∀ j ≤ k, U ^ j ≤ U ^ k := fun j hj => Nat.pow_le_pow_right hU1 hj
  have h1 : (a + 1) ^ kS ≤ U ^ k := (Nat.pow_le_pow_left haU _).trans (pk _ (by omega))
  have h2 : U ^ kB ≤ U ^ k := pk _ (by omega)
  have h3 : (a + 1) ^ 4 ≤ U ^ k := (Nat.pow_le_pow_left haU _).trans (pk _ (by omega))
  have h4 : U ≤ U ^ k := by
    calc U = U ^ 1 := (pow_one U).symm
      _ ≤ U ^ k := pk _ (by omega)
  have h5 : 1 ≤ U ^ k := Nat.one_le_pow _ _ hU1
  have e1 : 2 ^ (sS + sB + 10) = 1024 * (2 ^ sS * 2 ^ sB) := by rw [pow_add, pow_add]; ring
  have g1 : 1 ≤ 2 ^ sS := Nat.one_le_two_pow
  have g2 : 1 ≤ 2 ^ sB := Nat.one_le_two_pow
  have hsum : 2 ^ sS + 2 ^ sB + 170 ≤ 1024 * (2 ^ sS * 2 ^ sB) := by nlinarith
  unfold sr2bblNeedX
  rw [hPB, hPB, hPS, e1]
  set V := U ^ k
  have t1 : 2 ^ sS * (a + 1) ^ kS ≤ 2 ^ sS * V := Nat.mul_le_mul_left _ h1
  have t2 : 2 ^ sB * U ^ kB ≤ 2 ^ sB * V := Nat.mul_le_mul_left _ h2
  have t3 : 1024 * (2 ^ sS * 2 ^ sB) * V ≥ (2 ^ sS + 2 ^ sB + 170) * V :=
    Nat.mul_le_mul_right _ hsum
  nlinarith

theorem sr2bbl_need_poly (sS kS sB kB : ℕ) : PolyNeedN (sr2bblNeed sS kS sB kB) := by
  refine ⟨sS + sB + 10, kS + kB + 4, fun ps => ?_⟩
  rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩⟩ <;>
    try simp [sr2bblNeed]
  have := sr2bbl_needX_poly sS kS sB kB a b c d e
  exact this

/-- **The abstract cost bound** of the band body. -/
theorem sr2bbl_cost_abs {TS PT numR NB TB Mb m KS KB : ℕ} {x y Nf Y CS CB : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hNf : y ≤ Nf) (hY : 1 ≤ Y) (hCS : 0 ≤ CS) (hCB : 0 ≤ CB)
    (hTS : (TS : ℝ) ≤ CS * x ^ KS) (hPT : (PT : ℝ) ≤ 664 * x) (hnumR : (numR : ℝ) ≤ Nf)
    (hNB : (NB : ℝ) ≤ 16384 * y * Y) (hTB : y * TB ≤ CB * x ^ KB * Nf)
    (hMb : y * ((Mb : ℝ) + 1) ≤ 2 * Nf) :
    (sr2bblBT TS PT numR NB TB Mb m : ℝ) ≤
      Y * ((CS + 1164 + 2 * m + 16384 * (CB + m + 174)) * x ^ (KS + KB + 1) * Nf) := by
  set X := x ^ (KS + KB + 1) with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hx
  have hxS : x ^ KS ≤ X := pow_le_pow_right₀ hx (by omega)
  have hxB : x ^ KB ≤ X := pow_le_pow_right₀ hx (by omega)
  have hxX : x ≤ X := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ X := pow_le_pow_right₀ hx (by omega)
  have hNf1 : 1 ≤ Nf := le_trans hy hNf
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hTB0 : (0 : ℝ) ≤ TB := by positivity
  have hMb0 : (0 : ℝ) ≤ Mb := by positivity
  have hXN : 1 ≤ X * Nf := one_le_mul_of_one_le_of_one_le hX1 hNf1
  -- the batch part
  have hinner : y * ((TB : ℝ) + (Mb + 1) * 25 + m + 124) ≤ (CB + m + 174) * X * Nf := by
    have a1 : y * (TB : ℝ) ≤ CB * X * Nf := by
      refine hTB.trans ?_
      have := mul_le_mul_of_nonneg_left hxB hCB
      nlinarith
    have a2 : y * (((Mb : ℝ) + 1) * 25) ≤ 50 * X * Nf := by nlinarith
    have a3 : y * ((m : ℝ) + 124) ≤ (m + 124) * X * Nf := by
      have : y ≤ X * Nf := by nlinarith
      nlinarith
    nlinarith
  have hbatch : (NB : ℝ) * ((TB : ℝ) + (Mb + 1) * 25 + m + 124) ≤
      Y * (16384 * ((CB + m + 174) * X * Nf)) := by
    have hpos : (0 : ℝ) ≤ (TB : ℝ) + (Mb + 1) * 25 + m + 124 := by positivity
    calc (NB : ℝ) * ((TB : ℝ) + (Mb + 1) * 25 + m + 124)
        ≤ 16384 * y * Y * ((TB : ℝ) + (Mb + 1) * 25 + m + 124) :=
          mul_le_mul_of_nonneg_right hNB hpos
      _ = 16384 * Y * (y * ((TB : ℝ) + (Mb + 1) * 25 + m + 124)) := by ring
      _ ≤ 16384 * Y * ((CB + m + 174) * X * Nf) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = Y * (16384 * ((CB + m + 174) * X * Nf)) := by ring
  -- the rest
  have hrest : (TS : ℝ) + PT + 100 * numR + 2 * m + 400 ≤ (CS + 1164 + 2 * m) * X * Nf := by
    have b1 : (TS : ℝ) ≤ CS * X * Nf := by
      refine hTS.trans ?_
      have := mul_le_mul_of_nonneg_left hxS hCS
      nlinarith
    have b2 : (PT : ℝ) ≤ 664 * X * Nf := by nlinarith
    have b3 : 100 * (numR : ℝ) ≤ 100 * X * Nf := by nlinarith
    have b4 : 2 * (m : ℝ) + 400 ≤ (2 * m + 400) * X * Nf := by nlinarith
    nlinarith
  unfold sr2bblBT
  push_cast
  have hY0 : (0 : ℝ) ≤ (CS + 1164 + 2 * m) * X * Nf := by positivity
  nlinarith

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
# Shared-rows 2.8532298: S1b-0 proved (`ModSr2BandBatchDone`)

`sr2bd_band_of_batch_done : type_of% @sr2bd_band_of_batch`. The band procedure `sr2bblBBody`
(`ModSr2BandBatchBody`) evaluates the spec exponents, the band shift `eb` and the powers
(`ModSr2BandBatchPre`), packs the rows into groups (`ModSr2BandBatchGroup`) and runs the batch
solver on batches of `2^{eR − eb}` groups (`ModSr2BandBatchLoop`). At `η_s ≤ min (η_b/4) (ε/8)`
there are at most `16384 N^{2η_s} (1 + nReads·Kd/N^{F−w})` batches (`ModSr2BandBatchMath`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Small facts -/

theorem sr2bbl_size_le_pow {N : ℕ} (hN : 1 ≤ N) {r : ℚ} (hr : 0 ≤ r) {k : ℕ} (hk : r ≤ k) :
    srExpSizeExact N r ≤ N ^ k := by
  have h1 := srExpSizeExact_le_rpow hN hr
  have h2 : (N : ℝ) ^ (r : ℝ) ≤ (N : ℝ) ^ ((k : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by exact_mod_cast hk)
  rw [Real.rpow_natCast] at h2
  exact_mod_cast h1.trans h2

theorem sr2bbl_dexp_le (L : ℕ) {r : ℚ} (hr : 0 ≤ r) {k : ℕ} (hk : r ≤ k) :
    srDyadicExpExact L r ≤ k * L := by
  have h1 := srDyadicExpExact_le_mul L hr
  have hk' : (r : ℝ) ≤ k := by exact_mod_cast hk
  have hL : (0 : ℝ) ≤ L := by positivity
  have : (L : ℝ) * (r : ℝ) ≤ ((k * L : ℕ) : ℝ) := by push_cast; nlinarith
  exact_mod_cast h1.trans this

theorem sr2bbl_es_le {N cD e : ℕ} (h : srExchRate N e ≤ cD) : e ≤ cD * max 1 (Nat.log2 N) := by
  unfold srExchRate at h
  have hpos : (0 : ℚ) < (max 1 (Nat.log2 N) : ℕ) := by exact_mod_cast (by omega : 0 < max 1 (Nat.log2 N))
  push_cast at hpos h
  rw [div_le_iff₀ hpos] at h
  exact_mod_cast h

theorem sr2bbl_clog_two {K : ℕ} (hK : 1 ≤ K) : 2 ^ Nat.clog 2 K ≤ 2 * K := by
  rcases Nat.eq_zero_or_pos (Nat.clog 2 K) with h0 | hpos
  · rw [h0]; omega
  · by_contra hlt
    have e : 2 ^ Nat.clog 2 K = 2 * 2 ^ (Nat.clog 2 K - 1) := by
      rw [← pow_succ']; congr 1; omega
    have : K ≤ 2 ^ (Nat.clog 2 K - 1) := by omega
    have := Nat.clog_le_of_le_pow (b := 2) this
    omega

theorem sr2bbl_deg_le_numJ {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (v : Fin numR) (i : Fin numI) (e : ZMod (2 ^ w)) : sr2stDeg inst v i e ≤ numJ := by
  unfold sr2stDeg
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The batch-count bound. -/
noncomputable def sr2bblNB (N : ℕ) (ηs : ℚ) (nR K : ℕ) (E : ℚ) : ℕ :=
  ⌊8192 * (N : ℝ) ^ (2 * (ηs : ℝ)) * (1 + (nR : ℝ) * K / (N : ℝ) ^ (E : ℝ))⌋₊

/-! ## 2. Cost -/

set_option maxHeartbeats 2000000 in
/-- **Cost of the band** (in terms of the state `R A B G w d`). -/
theorem sr2bbl_cost {N : ℕ} (hN : 1 ≤ N) {R A B G w d : ℚ} (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hB0 : 0 ≤ B) (hG : 0 ≤ G) (hGw : G ≤ w) (hw : w ≤ 1 / 3) (hBw : 1 / 4 ≤ B - w)
    (hdw : d ≤ w) (h3 : R + A + B ≤ 3) {ε : ℝ} (hε : 0 < ε) {ηs : ℚ} (hηs0 : 0 < ηs)
    (hηs1 : ηs ≤ 1 / 16) (hηsε : (ηs : ℝ) ≤ ε / 8)
    {numR numJ capA nR Kd m cD CS KS TB KB : ℕ} {CB : ℝ} (hCB : 0 ≤ CB)
    (hnumR : numR ≤ srExpSizeExact N (R + ηs)) (hcapA : capA ≤ srExpSizeExact N (A + ηs))
    (hnR : nR ≤ numR * capA) (hnumJ : numJ ≤ srExpSizeExact N (B - G + ηs))
    {es : List ℕ} (hm : es.length = m) (hes : ∀ e ∈ es, e ≤ cD * max 1 (Nat.log2 N))
    (hTB : (TB : ℝ) ≤ CB * (Real.log N + 1) ^ KB * (N : ℝ) ^ (((R + A + B - d : ℚ) : ℝ) + ε / 2)) :
    (sr2bblBT (CS * (Nat.log2 N + es.sum + 2) ^ KS)
        (sr2bblPT Kd numJ (srDyadicExpExact (Nat.log2 N) R) (srDyadicExpExact (Nat.log2 N) A)
          (srDyadicExpExact (Nat.log2 N) w)) numR
        (sr2bblNB N ηs nR (sr2bblK Kd numJ) (R + A + B - w)) TB
        (2 ^ (srDyadicExpExact (Nat.log2 N) R - sr2bblEb (Nat.clog 2 (sr2bblK Kd numJ))
          (srDyadicExpExact (Nat.log2 N) B) (srDyadicExpExact (Nat.log2 N) w)
          (srDyadicExpExact (Nat.log2 N) G))) m : ℝ) ≤
      (1 + (nR : ℝ) * Kd / (N : ℝ) ^ (((R + A + B - w : ℚ) : ℝ))) *
        ((CS * (4 + 2 * m * cD) ^ KS + 1164 + 2 * m + 16384 * (CB + m + 174)) *
          (Real.log N + 1) ^ (KS + KB + 1) * (N : ℝ) ^ (((R + A + B - d : ℚ) : ℝ) + ε)) := by
  set L := Nat.log2 N with hL
  set K := sr2bblK Kd numJ with hK
  set x := Real.log N + 1 with hx
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hx1 : 1 ≤ x := by linarith
  have hηr : (0 : ℝ) < ηs := by exact_mod_cast hηs0
  have hεη : 2 * (ηs : ℝ) ≤ ε / 4 := by linarith
  set E : ℝ := ((R + A + B - d : ℚ) : ℝ) with hE
  set Ew : ℝ := ((R + A + B - w : ℚ) : ℝ) with hEw
  have hE0 : (R : ℝ) + ηs ≤ E := by
    rw [hE]; have : R + ηs ≤ R + A + B - d := by linarith
    exact_mod_cast this
  have hRE : (R : ℝ) ≤ E := by rw [hE]; exact_mod_cast (by linarith : R ≤ R + A + B - d)
  have hEge : (0 : ℝ) ≤ E := le_trans (by exact_mod_cast hR) hRE
  set y := (N : ℝ) ^ (2 * (ηs : ℝ)) with hy
  set Nf := (N : ℝ) ^ (E + ε) with hNf
  have hy1 : 1 ≤ y := Real.one_le_rpow hN1 (by positivity)
  have hyNf : y ≤ Nf := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hP0 : 0 < (N : ℝ) ^ Ew := Real.rpow_pos_of_pos hN0 _
  set Y := 1 + (nR : ℝ) * Kd / (N : ℝ) ^ Ew with hY
  have hY1 : 1 ≤ Y := by
    have : 0 ≤ (nR : ℝ) * Kd / (N : ℝ) ^ Ew := by positivity
    linarith
  -- TS
  have hLm : ((max 1 L : ℕ) : ℝ) ≤ 2 * x := sr2so_log2_le hN
  have hLLm : (L : ℝ) ≤ ((max 1 L : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 L
  have hsum : es.sum ≤ m * (cD * max 1 L) := by
    have := sr2so_sum_le hes; rw [hm] at this; exact this
  have hTS : ((CS * (L + es.sum + 2) ^ KS : ℕ) : ℝ) ≤ (CS * (4 + 2 * m * cD) ^ KS) * x ^ KS := by
    have hb : ((L + es.sum + 2 : ℕ) : ℝ) ≤ (4 + 2 * m * cD) * x := by
      have hs' : (es.sum : ℝ) ≤ m * (cD * ((max 1 L : ℕ) : ℝ)) := by exact_mod_cast hsum
      have hmc : (0 : ℝ) ≤ m * cD := by positivity
      have e1 : (m : ℝ) * (cD * ((max 1 L : ℕ) : ℝ)) ≤ m * cD * (2 * x) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hLm hmc
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
      nlinarith
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
  -- PT
  have hc : Nat.clog 2 K ≤ 4 * L := by
    have hK1 : K ≤ srExpSizeExact N (B - G + ηs) := by
      have : K ≤ max 1 numJ := by simp only [hK, sr2bblK]; omega
      exact this.trans (max_le (srExpSizeExact_pos _ _) hnumJ)
    unfold srExpSizeExact at hK1
    exact (Nat.clog_le_of_le_pow hK1).trans
      (sr2bbl_dexp_le L (by linarith) (by push_cast; linarith))
  have hPT : ((sr2bblPT Kd numJ (srDyadicExpExact L R) (srDyadicExpExact L A)
      (srDyadicExpExact L w) : ℕ) : ℝ) ≤ 664 * x := by
    have e1 := sr2bbl_dexp_le L hR (k := 3) (by push_cast; linarith)
    have e2 := sr2bbl_dexp_le L hA (k := 3) (by push_cast; linarith)
    have e3 := sr2bbl_dexp_le L (le_trans hG hGw) (k := 1) (by push_cast; linarith)
    have hb : sr2bblPT Kd numJ (srDyadicExpExact L R) (srDyadicExpExact L A)
        (srDyadicExpExact L w) ≤ 132 * L + 400 := by
      unfold sr2bblPT; rw [← hK]; omega
    have hL2 := sr2brl_log2_le N
    have : ((sr2bblPT Kd numJ (srDyadicExpExact L R) (srDyadicExpExact L A)
      (srDyadicExpExact L w) : ℕ) : ℝ) ≤ 132 * L + 400 := by exact_mod_cast hb
    linarith
  -- numR
  have hnumRr : (numR : ℝ) ≤ Nf := by
    have h1 := srExpSizeExact_le_rpow hN (by linarith : (0 : ℚ) ≤ R + ηs)
    have h2 : (N : ℝ) ^ (((R + ηs : ℚ) : ℝ)) ≤ Nf :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
    exact (by exact_mod_cast hnumR : (numR : ℝ) ≤ srExpSizeExact N (R + ηs)).trans (h1.trans h2)
  -- NB
  have hnRP : (nR : ℝ) ≤ (N : ℝ) ^ Ew := by
    have h1 := srExpSizeExact_le_rpow hN (by linarith : (0 : ℚ) ≤ R + ηs)
    have h2 := srExpSizeExact_le_rpow hN (by linarith : (0 : ℚ) ≤ A + ηs)
    have h3' : (nR : ℝ) ≤ (N : ℝ) ^ (((R + ηs : ℚ) : ℝ)) * (N : ℝ) ^ (((A + ηs : ℚ) : ℝ)) := by
      have a1 : (nR : ℝ) ≤ (numR : ℝ) * capA := by exact_mod_cast hnR
      have a2 : (numR : ℝ) ≤ (N : ℝ) ^ (((R + ηs : ℚ) : ℝ)) :=
        (by exact_mod_cast hnumR : (numR : ℝ) ≤ srExpSizeExact N (R + ηs)).trans h1
      have a3 : (capA : ℝ) ≤ (N : ℝ) ^ (((A + ηs : ℚ) : ℝ)) :=
        (by exact_mod_cast hcapA : (capA : ℝ) ≤ srExpSizeExact N (A + ηs)).trans h2
      exact a1.trans (mul_le_mul a2 a3 (by positivity) (by positivity))
    rw [← Real.rpow_add hN0] at h3'
    have hq : (R + ηs) + (A + ηs) ≤ R + A + B - w := by linarith
    have hq' : ((R + ηs : ℚ) : ℝ) + ((A + ηs : ℚ) : ℝ) ≤ Ew := by rw [hEw]; exact_mod_cast hq
    exact h3'.trans (Real.rpow_le_rpow_of_exponent_le hN1 hq')
  have hNB : ((sr2bblNB N ηs nR K (R + A + B - w) : ℕ) : ℝ) ≤ 16384 * y * Y := by
    unfold sr2bblNB
    have hKK : (K : ℝ) ≤ Kd + 1 := by
      have : K ≤ Kd + 1 := by simp only [hK, sr2bblK]; omega
      exact_mod_cast this
    have hin : 1 + (nR : ℝ) * K / (N : ℝ) ^ Ew ≤ 2 * Y := by
      rw [hY]
      have hq : (nR : ℝ) / (N : ℝ) ^ Ew ≤ 1 := (div_le_one hP0).2 hnRP
      have : (nR : ℝ) * K / (N : ℝ) ^ Ew ≤ (nR : ℝ) * Kd / (N : ℝ) ^ Ew + (nR : ℝ) / (N : ℝ) ^ Ew := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith [(by positivity : (0 : ℝ) ≤ nR)])
          hP0.le
      have : 0 ≤ (nR : ℝ) * Kd / (N : ℝ) ^ Ew := by positivity
      linarith
    have h0 : 0 ≤ 8192 * y * (1 + (nR : ℝ) * K / (N : ℝ) ^ Ew) := by positivity
    refine (Nat.floor_le h0).trans ?_
    nlinarith
  -- TB
  have hTB' : y * TB ≤ CB * x ^ KB * Nf := by
    have h1 : y * (N : ℝ) ^ (E + ε / 2) ≤ Nf := by
      rw [hy, ← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hc0 : 0 ≤ CB * x ^ KB := by positivity
    calc y * TB ≤ y * (CB * x ^ KB * (N : ℝ) ^ (E + ε / 2)) :=
          mul_le_mul_of_nonneg_left hTB (by positivity)
      _ = CB * x ^ KB * (y * (N : ℝ) ^ (E + ε / 2)) := by ring
      _ ≤ CB * x ^ KB * Nf := mul_le_mul_of_nonneg_left h1 hc0
  -- Mb
  have hMb : y * (((2 ^ (srDyadicExpExact L R - sr2bblEb (Nat.clog 2 K) (srDyadicExpExact L B)
      (srDyadicExpExact L w) (srDyadicExpExact L G)) : ℕ) : ℝ) + 1) ≤ 2 * Nf := by
    have h1 : ((2 ^ (srDyadicExpExact L R - sr2bblEb (Nat.clog 2 K) (srDyadicExpExact L B)
        (srDyadicExpExact L w) (srDyadicExpExact L G)) : ℕ) : ℝ) ≤ (N : ℝ) ^ (R : ℝ) := by
      have a1 := srExpSizeExact_le_rpow hN hR
      have a2 : 2 ^ (srDyadicExpExact L R - sr2bblEb (Nat.clog 2 K) (srDyadicExpExact L B)
          (srDyadicExpExact L w) (srDyadicExpExact L G)) ≤ srExpSizeExact N R :=
        Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      refine le_trans ?_ a1
      exact_mod_cast a2
    have h2 : 1 ≤ (N : ℝ) ^ (R : ℝ) := Real.one_le_rpow hN1 (by exact_mod_cast hR)
    have h3' : y * (N : ℝ) ^ (R : ℝ) ≤ Nf := by
      rw [hy, ← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    nlinarith
  exact sr2bbl_cost_abs hx1 hy1 hyNf hY1 (by positivity) hCB hTS hPT hnumRr hNB hTB' hMb

/-! ## 3. S1b-0 -/

/-- The band program: the band body and its three procedures, the spec program and the batch
program behind them. -/
def sr2bblProg (m : ℕ) (PS : Program) (iS : ℕ) (PB : Program) (iB : ℕ) : Program :=
  Program.behind (Program.behind [sr2bblBBody (iS + 4) (iB + (4 + PS.length)) m, sr2bblPBody,
    sr2bblGBody, sr2bblLBody (iB + (4 + PS.length)) m] PS) PB

set_option maxHeartbeats 8000000 in
theorem sr2bd_band_of_batch_done : stub_pi% @sr2bd_band_of_batch.stmt := by
  intro S L m har hspec hset hF hbd h ε hε
  obtain ⟨ηB, N0B, PB, iB, stepsB, needB, CB, KB, hηB, hN0B, hCB, hpolyB, hSolB, hRateB⟩ :=
    h (ε / 2) (by positivity)
  obtain ⟨sB, kB, hbB⟩ := hpolyB
  obtain ⟨PS, iS, CS, KS, needS, hpolyS, hSolS⟩ := hspec
  obtain ⟨sS, kS, hbS⟩ := hpolyS
  obtain ⟨cD, hcD⟩ := sr2fs_bound_of_domBd hbd
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (by positivity : (0 : ℝ) < ε / 8)
  set ηs : ℚ := min (min (ηB / 4) (1 / 16)) q with hηs
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  have hηs0 : 0 < ηs := lt_min (lt_min (by linarith) (by norm_num)) hq0'
  have hηsB : ηs ≤ ηB / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hηs16 : ηs ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hηsε : (ηs : ℝ) ≤ ε / 8 := by
    have h1 : ηs ≤ q := min_le_right _ _
    have h2 : (ηs : ℝ) ≤ q := by exact_mod_cast h1
    linarith
  set N0 := max N0B (2 ^ (⌈4 / ηB⌉₊ + 1)) with hN0
  set C : ℝ := CS * (4 + 2 * m * cD) ^ KS + 1164 + 2 * m + 16384 * (CB + m + 174) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨ηs, N0, sr2bblProg m PS iS PB iB, 0,
    fun N es nReads Kd => ⌊(1 + (nReads : ℝ) * Kd / (N : ℝ) ^ (((sr2fsF (S.st (es.map
      (srExchRate N))) - S.w (es.map (srExchRate N)) : ℚ) : ℝ))) *
      sr2stBudget S C (KS + KB + 1) ε N (es.map (srExchRate N))⌋₊,
    sr2bblNeed sS kS sB kB, C, KS + KB + 1, hηs0, le_trans hN0B (le_max_left _ _), hC0,
    sr2bbl_need_poly sS kS sB kB, ?_, ?_⟩
  swap
  · intro N es nReads Kd hN hdom
    have hN1 : (1 : ℝ) ≤ N := by
      have : 1 ≤ N := le_trans (le_trans hN0B (le_max_left _ _)) hN
      exact_mod_cast this
    refine Nat.floor_le ?_
    unfold sr2stBudget
    have hl := Real.log_nonneg hN1
    refine mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hC0 (pow_nonneg (by linarith) _))
      (by positivity))
  intro R lim dp N es numR numI numJ w inst μ csr Kd HIST SOLS SCRATCH hN hdom hsize hord hdeg
    hh1 hh2 hhb hhd hneed hroom hout hdisj
  have hlen : es.length = m := by simpa using har _ hdom
  set xs := es.map (srExchRate N) with hxs
  set st := S.st xs with hst
  obtain ⟨parent, t, ht, inv⟩ := hset xs hdom
  have hF3 := hF xs hdom
  unfold sr2fsF at hF3
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  have i1 := inv.A_gt; have i2 := inv.B_gt; have i3 := inv.RXG; have i4 := inv.G_lt
  have i5 := inv.w_lt; have i6 := inv.dk; have i7 := inv.k_pos; have i8 := inv.G_nonneg
  have i9 := inv.X_le; have i10 := inv.X_nonneg; have i11 := inv.d_pos
  have hR0 : 0 ≤ st.R := by linarith
  have hA0 : 0 ≤ st.A := by linarith
  have hB0 : 0 ≤ st.B := by linarith
  have hw0 : 0 ≤ S.w xs := by linarith
  have hR3 : st.R ≤ 3 := by linarith
  have hA3 : st.A ≤ 3 := by linarith
  have hB3 : st.B ≤ 3 := by linarith
  have hGw : st.G ≤ S.w xs := i4.le
  have hw13 : S.w xs ≤ 1 / 3 := by linarith
  have hBw : 1 / 4 ≤ st.B - S.w xs := by linarith
  have hdw : S.d xs ≤ S.w xs := by linarith
  have hwB : S.w xs < st.B := by linarith
  have hNB' : N0B ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ^ (⌈4 / ηB⌉₊ + 1) ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN2
  set Lg := Nat.log2 N with hLg
  have hLgc : ⌈4 / ηB⌉₊ + 1 ≤ Lg := (Nat.le_log2 (by omega)).2 hN2
  have hL1 : 1 ≤ Lg := by omega
  have hLη : 4 ≤ (Lg : ℚ) * ηB := by
    have h1 : 4 / ηB ≤ (⌈4 / ηB⌉₊ : ℚ) := Nat.le_ceil _
    have h2 : ((⌈4 / ηB⌉₊ : ℕ) : ℚ) + 1 ≤ Lg := by exact_mod_cast hLgc
    have h3 : 4 ≤ (⌈4 / ηB⌉₊ : ℚ) * ηB := by rwa [div_le_iff₀ hηB] at h1
    nlinarith
  have hηb1 : 1 ≤ (Lg : ℚ) * ηB := by linarith
  have hηb2 : 2 ≤ (Lg : ℚ) * (ηB - ηs) := by
    have : (0 : ℚ) ≤ Lg := by positivity
    nlinarith
  have hηb2' : 1 ≤ (Lg : ℚ) * (ηB - ηs) := by linarith
  have hmask : srListSolsMasked inst sr2stAll = srListSols inst := by
    unfold srListSolsMasked sr2stAll; simp
  rw [hmask] at hout hdisj hhd
  obtain ⟨s1, s2, s3, s4, s5⟩ := hsize
  set KK := sr2bblK Kd numJ with hKK
  have hKK1 : 1 ≤ KK := le_max_left _ _
  set eB := srDyadicExpExact Lg st.B
  set ew := srDyadicExpExact Lg (S.w xs)
  set eG := srDyadicExpExact Lg st.G
  set eR := srDyadicExpExact Lg st.R
  set eA := srDyadicExpExact Lg st.A
  set eb := sr2bblEb (Nat.clog 2 KK) eB ew eG with heb
  set nR := csr.eOff numR with hnR
  -- the need
  have nw : ((sr2bblNeedX sS kS sB kB N numR numI numJ (2 ^ w) : ℕ) : ℤ) ≤ lim.word := hneed.word
  have nc : SCRATCH + sr2bblNeedX sS kS sB kB N numR numI numJ (2 ^ w) ≤ lim.space := hneed.cells
  have ns : (lim.space : ℤ) ≤ lim.word := hneed.space
  have nd : dp + sr2bblNeedX sS kS sB kB N numR numI numJ (2 ^ w) ≤ lim.depth := hneed.depth
  unfold sr2bblNeedX at nw nc nd
  have hbS1 := hbS [N]
  have hbB5 := hbB [N, numR, numI, numJ, 2 ^ w]
  have hneedS : (needS [N]).Ok lim SCRATCH (dp + 1) :=
    ⟨le_trans (by exact_mod_cast (hbS1.1.trans (by omega))) nw, by have := hbS1.2.1; omega, ns,
      by have := hbS1.2.2; omega⟩
  have hneedB : (needB [N, numR, numI, numJ, 2 ^ w]).Ok lim (SCRATCH + 3 * numR + 13)
      (dp + 1 + 1) :=
    ⟨le_trans (by exact_mod_cast (hbB5.1.trans (by omega))) nw, by have := hbB5.2.1; omega, ns,
      by have := hbB5.2.2; omega⟩
  have hstd : Std lim := ⟨ns, le_trans (by exact_mod_cast (Nat.le_add_left 100 _)) nw⟩
  -- word bounds
  have hP4 : N ^ 3 ≤ (N + 1) ^ 4 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hP4' : N ^ 4 ≤ (N + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have pR : 2 ^ eR ≤ N ^ 3 := sr2bbl_size_le_pow hN1 hR0 (by push_cast; linarith)
  have pA : 2 ^ eA ≤ N ^ 3 := sr2bbl_size_le_pow hN1 hA0 (by push_cast; linarith)
  have pB : 2 ^ eB ≤ N ^ 3 := sr2bbl_size_le_pow hN1 hB0 (by push_cast; linarith)
  have pG : 2 ^ eG ≤ N ^ 3 := sr2bbl_size_le_pow hN1 i8 (by push_cast; linarith)
  have pw : 2 ^ ew ≤ N ^ 3 := sr2bbl_size_le_pow hN1 hw0 (by push_cast; linarith)
  have pC : inst.capA ≤ N ^ 4 :=
    s4.trans (sr2bbl_size_le_pow hN1 (by linarith) (by push_cast; linarith))
  have qR : eR < 2 ^ eR := Nat.lt_two_pow_self
  have qA : eA < 2 ^ eA := Nat.lt_two_pow_self
  have qB : eB < 2 ^ eB := Nat.lt_two_pow_self
  have qG : eG < 2 ^ eG := Nat.lt_two_pow_self
  have qw : ew < 2 ^ ew := Nat.lt_two_pow_self
  have pE : nR ≤ numR * numI * 2 ^ w := by
    have := sr2stT_eOff_le csr numR le_rfl; rw [mul_assoc]; exact this
  -- the batch
  have hbatch : Sr2bblBatchOK lim (sr2bblProg m PS iS PB iB ++ R) (dp + 1)
      (iB + (4 + PS.length)) S ηB N es inst HIST KK eb (SCRATCH + 3 * numR + 13)
      (stepsB N es) := by
    intro μ' csr' nB nG ROWS GOFF OUT Bt hpre hrows hgoff hout' hdisj'
    have hM := hSolB [] lim (dp + 1 + 1) N es numR numI numJ w inst μ' csr' HIST KK eb nB nG ROWS
      GOFF OUT (SCRATCH + 3 * numR + 13) Bt hNB' hpre hrows hgoff hneedB hout' hdisj'
    have hM' := sr2cd_meets_behind (Q := Program.behind [sr2bblBBody (iS + 4)
      (iB + (4 + PS.length)) m, sr2bblPBody, sr2bblGBody, sr2bblLBody (iB + (4 + PS.length)) m]
      PS) hM
    have hlenQ : (Program.behind [sr2bblBBody (iS + 4) (iB + (4 + PS.length)) m, sr2bblPBody,
        sr2bblGBody, sr2bblLBody (iB + (4 + PS.length)) m] PS).length = 4 + PS.length := by
      simp [Program.behind]; omega
    rw [hlenQ] at hM'
    exact sr2cd_meets_prefix (B := sr2bblProg m PS iS PB iB)
      (by unfold sr2bblProg; exact List.prefix_rfl) hM' R
  -- the spec
  have hMS := hSolS [] lim (dp + 1) N es SCRATCH μ hlen hdom hneedS
  have hMS' := sr2cd_meets_prefix (B := sr2bblProg m PS iS PB iB)
    (by unfold sr2bblProg Program.behind; exact List.prefix_append _ _)
    (sr2cd_meets_behind (Q := [sr2bblBBody (iS + 4) (iB + (4 + PS.length)) m, sr2bblPBody,
      sr2bblGBody, sr2bblLBody (iB + (4 + PS.length)) m]) hMS) R
  have hJ : KK ≤ srExpSizeExact N (st.B - st.G + ηs) := by
    have : KK ≤ max 1 numJ := by simp only [hKK, sr2bblK]; omega
    exact this.trans (max_le (srExpSizeExact_pos _ _) s3)
  have H : Sr2bblBHyp lim (sr2bblProg m PS iS PB iB ++ R) dp (iS + 4) (iB + (4 + PS.length)) m S
      ηB N es inst μ csr Kd HIST SOLS SCRATCH eR eA eB (srDyadicExpExact Lg st.X) eG ew
      (srDyadicExpExact Lg (S.d xs)) (CS * (Nat.log2 N + es.sum + 2) ^ KS) (stepsB N es)
      (sr2bblNB N ηs nR KK (st.R + st.A + st.B - S.w xs)) :=
    { hm := hlen
      std := hstd
      depth := by omega
      exps := rfl
      spec := hMS'
      p1 := by simp [sr2bblProg, Program.behind]
      p2 := by simp [sr2bblProg, Program.behind]
      p3 := by simp [sr2bblProg, Program.behind]
      sp := by omega
      w1 := by omega
      w2 := by omega
      wd := by omega
      pre :=
        { dom := hdom
          size := ⟨s1.trans (sr2brl_size_mono N (by linarith)),
            s2.trans (sr2brl_size_mono N (by linarith)), s3.trans (sr2brl_size_mono N (by linarith)),
            s4.trans (sr2brl_size_mono N (by linarith)), s5.trans (sr2brl_size_mono N (by linarith))⟩
          ord := hord
          deg := fun v i e he => le_trans (le_min (hdeg v i e he) (sr2bbl_deg_le_numJ inst v i e))
            (le_max_right _ _)
          shift := sr2bbl_shift hL1 i8 i4 _ _
          kd := sr2bbl_kd hL1 i8 i4 hwB hηs0.le hηb1 hηb2 (Nat.le_pow_clog (by norm_num) KK) hJ
          hist := ⟨hh1, hh2⟩
          room := hroom
          hist_below := hhb }
      capR := sr2bbl_cap hA0 hηs0.le hηb1 hηb2' s4
      Ms := sr2bbl_M hL1 hR0 hηB.le eb
      outB := hout
      inDisj := fun a ha => ha.elim (hdisj a) (fun h => hhd a h.1 h.2)
      batch := hbatch
      nb := by
        intro ng gr ga hc1 hc2 hc3
        apply Nat.le_floor
        have hMle : 2 ^ eR ≤ 2 ^ (eR - eb) * 2 ^ eb := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hnbM : (ng + 2 ^ (eR - eb) - 1) / 2 ^ (eR - eb) * 2 ^ (eR - eb) ≤
            ng + 2 ^ (eR - eb) := by
          exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
        have hebc : eb = 0 ∨ 2 ^ eb * 2 ^ eB ≤ 2 ^ Nat.clog 2 KK * 2 ^ ew := by
          rcases Nat.eq_zero_or_pos eb with h0 | hpos
          · exact Or.inl h0
          · right
            rw [← pow_add, ← pow_add]
            apply Nat.pow_le_pow_right (by norm_num)
            simp only [heb, sr2bblEb] at hpos ⊢
            omega
        have h1 := sr2bbl_nb_le (Nat.pos_of_ne_zero (by positivity)) hMle hnbM hc1 hc2 hc3
        have h2 := sr2bbl_nb_real (N := N) hN1 hR0 hA0 hB0 hw0 hηs0.le hR3 hA3 hB3 s1 s4
          (sr2brl_eOff_le_cap csr numR le_rfl) (sr2bbl_clog_two hKK1) hebc
        exact h1.trans h2 }
  have hp0 : (sr2bblProg m PS iS PB iB ++ R)[0]? =
      some (sr2bblBBody (iS + 4) (iB + (4 + PS.length)) m) := by
    simp [sr2bblProg, Program.behind]
  refine (sr2bbl_body_meets H hp0).mono_time (Nat.le_floor ?_)
  have hTB := hRateB N es hNB' hdom
  unfold sr2stBudget sr2fsF at hTB
  have hes : ∀ e ∈ es, e ≤ cD * max 1 (Nat.log2 N) := fun e he =>
    sr2bbl_es_le (hcD xs hdom _ (List.mem_map_of_mem he))
  have hc := sr2bbl_cost (CS := CS) (KS := KS) (Kd := Kd) hN1 hR0 hA0 hB0 i8 hGw hw13 hBw hdw hF3
    hε hηs0 hηs16 hηsε hCB s1 s4 (sr2brl_eOff_le_cap csr numR le_rfl) s3 hlen hes hTB
  unfold sr2stBudget sr2fsF
  convert hc using 2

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
# Per-kid pipeline, math core: position records from merged kid solutions (`ModSr2StepCorrPipeRecs`)

The per-kid pipeline (`sr2so_pipe_rate`) runs the kid on the **merged reduced instance**
`sr2spInst c.ti hw sw`, which is `c.ti.reduce hw`, transposed when `sw`. It then expands every
merged kid solution through the inverse lists of its two merged records. The inverse lists are the
original CSR positions whose names match and whose values agree modulo `2^{w'}`
(`sr2spPreE`, `sr2spPreL`, read through the tuple header like `sr2scRecOK`).

Main result `sr2sp_expand_spec`. The expansion `sr2spExpand` of a duplicate-free list of all kid
solutions is duplicate-free, and its members are exactly the records solving at `w'`
(`sr2scRecOK`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The kid instance -/

/-- Names of the kid's first side (`cJ` when transposed). -/
def sr2spN1 (cI cJ : ℕ) (sw : Bool) : ℕ := cond sw cJ cI

/-- Names of the kid's second side. -/
def sr2spN2 (cI cJ : ℕ) (sw : Bool) : ℕ := cond sw cI cJ

/-- **The merged reduced kid instance**: the tuple instance reduced mod `2^{w'}` (equal residues
merged), transposed when `sw`. -/
def sr2spInst {cR cI cJ w w' : ℕ} (ti : SrListInst cR cI cJ w) (hw : w' ≤ w) :
    (sw : Bool) → SrListInst cR (sr2spN1 cI cJ sw) (sr2spN2 cI cJ sw) w'
  | false => ti.reduce hw
  | true => (ti.reduce hw).swap

/-! ## 2. Inverse lists (memory form) -/

/-- Original `E` positions of row `v` with name `i` and value `≡ d (mod 2^{w'})`. -/
def sr2spPreE (μ : ℕ → ℤ) (H w' v i d : ℕ) : Finset ℕ :=
  (Finset.Ico (μ ((μ (H + 5)).toNat + v)).toNat (μ ((μ (H + 5)).toNat + v + 1)).toNat).filter
    fun p => μ ((μ (H + 6)).toNat + p) = (i : ℤ) ∧
      μ ((μ (H + 7)).toNat + p) % ((2 ^ w' : ℕ) : ℤ) = (d : ℤ)

/-- Original `L` positions of cell `(v, j)` with value `≡ l (mod 2^{w'})`. -/
def sr2spPreL (μ : ℕ → ℤ) (H cJ w' v j l : ℕ) : Finset ℕ :=
  (Finset.Ico (μ ((μ (H + 8)).toNat + v * cJ + j)).toNat
      (μ ((μ (H + 8)).toNat + v * cJ + j + 1)).toNat).filter
    fun p => μ ((μ (H + 9)).toNat + p) % ((2 ^ w' : ℕ) : ℤ) = (l : ℤ)

/-- Inverse list of a record of the kid's first side (`E` side, or `L` side when transposed). -/
def sr2spPreA (sw : Bool) (μ : ℕ → ℤ) (H cJ w' v x y : ℕ) : Finset ℕ :=
  cond sw (sr2spPreL μ H cJ w' v x y) (sr2spPreE μ H w' v x y)

/-- Inverse list of a record of the kid's second side. -/
def sr2spPreB (sw : Bool) (μ : ℕ → ℤ) (H cJ w' v x y : ℕ) : Finset ℕ :=
  cond sw (sr2spPreE μ H w' v x y) (sr2spPreL μ H cJ w' v x y)

/-- **Expansion** of kid solutions into position records `(v, eP, j, lP)`, through inverse lists
`fA` (first side) and `fB` (second side), given as functions of `(row, name, value)`. -/
def sr2spExpand {cR n1 n2 w' : ℕ} (sw : Bool) (fA fB : ℕ → ℕ → ℕ → List ℕ)
    (sols : List (SrSol cR n1 n2 w')) : List (ℕ × ℕ × ℕ × ℕ) :=
  sols.flatMap fun s => (fA s.v.val s.i.val s.d.val).flatMap fun a =>
    (fB s.v.val s.j.val s.l.val).map fun b =>
      cond sw (s.v.val, b, s.i.val, a) (s.v.val, a, s.j.val, b)

/-! ## 3. The tuple CSR -/

/-- The CSR of a tuple with its header addresses; its `L` cells hold values of the instance. -/
theorem sr2sp_tup_csr {numR numJ w nP : ℕ} {μ : ℕ → ℤ} {H : ℕ} {c : Sr2Tup numR numJ w nP}
    (hat : Sr2TupAt μ H c) :
    ∃ csr : SrListCsr c.ti μ, μ (H + 4) = (csr.T_TAB : ℤ) ∧ μ (H + 5) = (csr.E_OFF : ℤ) ∧
      μ (H + 6) = (csr.E_I : ℤ) ∧ μ (H + 7) = (csr.E_D : ℤ) ∧ μ (H + 8) = (csr.L_OFF : ℤ) ∧
      μ (H + 9) = (csr.L_VAL : ℤ) ∧
      ∀ (v : Fin c.cR) (j : Fin c.cJ) (p : ℕ), csr.lOff (v.val * c.cJ + j.val) ≤ p →
        p < csr.lOff (v.val * c.cJ + j.val + 1) →
        ∃ l ∈ c.ti.L v j, μ (csr.L_VAL + p) = (l.val : ℤ) := by
  obtain ⟨csr, _, _, _, _, _, _, _, _, _, _, _, h4, h5, h6, h7, h8, h9, _, _, _, _, _, _, _,
    _, _, _, hlpre⟩ := hat
  refine ⟨csr, h4, h5, h6, h7, h8, h9, fun v j p hp1 hp2 => ?_⟩
  obtain ⟨-, l, -, hl, -⟩ := hlpre v j p hp1 hp2
  exact ⟨l, (csr.hl_mem_iff v j l).2 ⟨p, hp1, hp2, hl⟩, hl⟩

lemma sr2sp_reduce_val {w' w : ℕ} (hw : w' ≤ w) (x : ZMod (2 ^ w)) :
    (reduceMod hw x).val = x.val % 2 ^ w' := by
  unfold reduceMod
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

lemma sr2sp_reduce_int {w' w : ℕ} (hw : w' ≤ w) (x : ZMod (2 ^ w)) :
    reduceMod hw x = (((x.val : ℤ)) : ZMod (2 ^ w')) := by
  unfold reduceMod
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  push_cast; rfl

lemma sr2sp_dvd_iff {w' w : ℕ} (hw : w' ≤ w) (d l T : ZMod (2 ^ w)) :
    ((2 ^ w' : ℕ) : ℤ) ∣ (d.val : ℤ) + (l.val : ℤ) - (T.val : ℤ) ↔
      reduceMod hw d + reduceMod hw l = reduceMod hw T := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, sr2sp_reduce_int, sr2sp_reduce_int,
    sr2sp_reduce_int]
  push_cast
  constructor <;> intro h <;> linear_combination h

lemma sr2sp_mod_eq {w' w : ℕ} (hw : w' ≤ w) (x : ZMod (2 ^ w)) :
    (x.val : ℤ) % ((2 ^ w' : ℕ) : ℤ) = ((reduceMod hw x).val : ℤ) := by
  rw [sr2sp_reduce_val]; push_cast; rfl

/-! ## 4. Records of one tuple-oriented reduced solution -/

/-- `r` is a position record of the reduced key `(v, i, d, j, l)` (tuple orientation). -/
def sr2spRS (μ : ℕ → ℤ) (H cJ w' v i d j l : ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Prop :=
  r.1 = v ∧ r.2.2.1 = j ∧ r.2.1 ∈ sr2spPreE μ H w' v i d ∧ r.2.2.2 ∈ sr2spPreL μ H cJ w' v j l

/-- A record determines its reduced key. -/
theorem sr2sp_RS_unique {μ : ℕ → ℤ} {H cJ w' : ℕ} {r : ℕ × ℕ × ℕ × ℕ}
    {v i d j l v' i' d' j' l' : ℕ} (h : sr2spRS μ H cJ w' v i d j l r)
    (h' : sr2spRS μ H cJ w' v' i' d' j' l' r) :
    v = v' ∧ i = i' ∧ d = d' ∧ j = j' ∧ l = l' := by
  obtain ⟨hv, hj, he, hl⟩ := h
  obtain ⟨hv', hj', he', hl'⟩ := h'
  simp only [sr2spPreE, sr2spPreL, Finset.mem_filter] at he hl he' hl'
  refine ⟨hv.symm.trans hv', ?_, ?_, hj.symm.trans hj', ?_⟩
  · exact_mod_cast he.2.1.symm.trans he'.2.1
  · exact_mod_cast he.2.2.symm.trans he'.2.2
  · exact_mod_cast hl.2.symm.trans hl'.2

lemma sr2sp_int_toNat_le {x : ℤ} {n : ℕ} (h : x.toNat ≤ n) : x ≤ (n : ℤ) := by omega

lemma sr2sp_lt_int_toNat {x : ℤ} {n : ℕ} (h : n < x.toNat) : (n : ℤ) < x := by omega

/-- **Records solving at `w'` are the records of the reduced solutions.** -/
theorem sr2sp_recOK_iff {numR numJ w nP : ℕ} {μ : ℕ → ℤ} {H : ℕ} {c : Sr2Tup numR numJ w nP}
    (hat : Sr2TupAt μ H c) {w' : ℕ} (hw : w' ≤ w) (r : ℕ × ℕ × ℕ × ℕ) :
    sr2scRecOK μ H c.cR c.cJ w' r ↔
      ∃ t ∈ srListSols (c.ti.reduce hw),
        sr2spRS μ H c.cJ w' t.v.val t.i.val t.d.val t.j.val t.l.val r := by
  obtain ⟨csr, h4, h5, h6, h7, h8, h9, hlv⟩ := sr2sp_tup_csr hat
  obtain ⟨v, eP, j, lP⟩ := r
  have e4 : (μ (H + 4)).toNat = csr.T_TAB := by rw [h4]; simp
  have e5 : (μ (H + 5)).toNat = csr.E_OFF := by rw [h5]; simp
  have e6 : (μ (H + 6)).toNat = csr.E_I := by rw [h6]; simp
  have e7 : (μ (H + 7)).toNat = csr.E_D := by rw [h7]; simp
  have e8 : (μ (H + 8)).toNat = csr.L_OFF := by rw [h8]; simp
  have e9 : (μ (H + 9)).toNat = csr.L_VAL := by rw [h9]; simp
  simp only [sr2scRecOK, sr2spRS, sr2spPreE, sr2spPreL, Finset.mem_filter, Finset.mem_Ico,
    e4, e5, e6, e7, e8, e9]
  constructor
  · rintro ⟨hv, hj, he1, he2, hl1, hl2, hdvd⟩
    have hvo : μ (csr.E_OFF + v) = (csr.eOff v : ℤ) := csr.heOff_mem v hv.le
    have hvo' : μ (csr.E_OFF + v + 1) = (csr.eOff (v + 1) : ℤ) := csr.heOff_mem (v + 1) hv
    have hcell : v * c.cJ + j + 1 ≤ c.cR * c.cJ := by
      have : (v + 1) * c.cJ ≤ c.cR * c.cJ := Nat.mul_le_mul_right _ hv
      rw [Nat.succ_mul] at this; omega
    have hlo : μ (csr.L_OFF + v * c.cJ + j) = (csr.lOff (v * c.cJ + j) : ℤ) := by
      have := csr.hlOff_mem (v * c.cJ + j) (by omega); rwa [← Nat.add_assoc] at this
    have hlo' : μ (csr.L_OFF + v * c.cJ + j + 1) = (csr.lOff (v * c.cJ + j + 1) : ℤ) := by
      have := csr.hlOff_mem (v * c.cJ + j + 1) hcell
      rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
    rw [hvo] at he1; rw [hvo'] at he2; rw [hlo] at hl1; rw [hlo'] at hl2
    have he1' : csr.eOff v ≤ eP := by exact_mod_cast he1
    have he2' : eP < csr.eOff (v + 1) := by exact_mod_cast he2
    have hl1' : csr.lOff (v * c.cJ + j) ≤ lP := by exact_mod_cast hl1
    have hl2' : lP < csr.lOff (v * c.cJ + j + 1) := by exact_mod_cast hl2
    let V : Fin c.cR := ⟨v, hv⟩
    let J : Fin c.cJ := ⟨j, hj⟩
    have heP : eP < csr.eOff c.cR := lt_of_lt_of_le he2' (csr.eOff_mono_le (a := v + 1) hv le_rfl)
    obtain ⟨hEI, hED⟩ := csr.he_mem eP heP
    have hsound := csr.he_sound V eP he1' he2'
    obtain ⟨l, hlmem, hlval⟩ := hlv V J lP hl1' hl2'
    have hT := csr.hT (csr.eI eP) J
    rw [hEI, hED, hlval] at hdvd
    simp only [Int.toNat_natCast] at hdvd
    rw [hT] at hdvd
    have hred := (sr2sp_dvd_iff hw _ _ _).1 hdvd
    refine ⟨⟨V, csr.eI eP, reduceMod hw (csr.eD eP), J, reduceMod hw l⟩, ?_, rfl, rfl,
      ⟨⟨?_, ?_⟩, hEI, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_srListSols]
      exact ⟨Finset.mem_image_of_mem _ hsound, Finset.mem_image_of_mem _ hlmem, hred⟩
    · show (μ (csr.E_OFF + v)).toNat ≤ eP
      rw [hvo]; simpa using he1'
    · show eP < (μ (csr.E_OFF + v + 1)).toNat
      rw [hvo']; simpa using he2'
    · rw [hED, sr2sp_mod_eq hw]
    · show (μ (csr.L_OFF + v * c.cJ + j)).toNat ≤ lP
      rw [hlo]; simpa using hl1'
    · show lP < (μ (csr.L_OFF + v * c.cJ + j + 1)).toNat
      rw [hlo']; simpa using hl2'
    · rw [hlval, sr2sp_mod_eq hw]
  · rintro ⟨t, ht, rfl, rfl, ⟨⟨he1, he2⟩, hEI, hED⟩, ⟨hl1, hl2⟩, hLV⟩
    rw [mem_srListSols] at ht
    refine ⟨t.v.isLt, t.j.isLt, sr2sp_int_toNat_le he1, sr2sp_lt_int_toNat he2,
      sr2sp_int_toNat_le hl1, sr2sp_lt_int_toNat hl2, ?_⟩
    rw [hEI]
    simp only [Int.toNat_natCast]
    rw [csr.hT t.i t.j, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← ZMod.intCast_mod (μ (csr.E_D + eP)), hED, ← ZMod.intCast_mod (μ (csr.L_VAL + lP)), hLV]
    have h2 : t.d + t.l = reduceMod hw (c.ti.T t.i t.j) := ht.2.2
    rw [sr2sp_reduce_int hw (c.ti.T t.i t.j)] at h2
    push_cast at h2 ⊢
    simp only [ZMod.natCast_zmod_val]
    linear_combination h2

/-! ## 5. The expansion -/

/-- Reduced key of a kid solution in tuple orientation `(v, i, d, j, l)`. -/
def sr2spKey {cR n1 n2 w' : ℕ} (sw : Bool) (s : SrSol cR n1 n2 w') : ℕ × ℕ × ℕ × ℕ × ℕ :=
  cond sw (s.v.val, s.j.val, s.l.val, s.i.val, s.d.val) (s.v.val, s.i.val, s.d.val, s.j.val, s.l.val)

/-- Records of one kid solution. -/
def sr2spRecsOf {cR n1 n2 w' : ℕ} (sw : Bool) (fA fB : ℕ → ℕ → ℕ → List ℕ)
    (s : SrSol cR n1 n2 w') : List (ℕ × ℕ × ℕ × ℕ) :=
  (fA s.v.val s.i.val s.d.val).flatMap fun a =>
    (fB s.v.val s.j.val s.l.val).map fun b =>
      cond sw (s.v.val, b, s.i.val, a) (s.v.val, a, s.j.val, b)

theorem sr2spExpand_eq {cR n1 n2 w' : ℕ} (sw : Bool) (fA fB : ℕ → ℕ → ℕ → List ℕ)
    (sols : List (SrSol cR n1 n2 w')) :
    sr2spExpand sw fA fB sols = sols.flatMap (sr2spRecsOf sw fA fB) := rfl

theorem sr2sp_mem_recsOf {cR n1 n2 w' : ℕ} (sw : Bool) (fA fB : ℕ → ℕ → ℕ → List ℕ)
    (s : SrSol cR n1 n2 w') (μ : ℕ → ℤ) (H cJ : ℕ)
    (hA : ∀ a, a ∈ fA s.v.val s.i.val s.d.val ↔ a ∈ sr2spPreA sw μ H cJ w' s.v s.i s.d.val)
    (hB : ∀ b, b ∈ fB s.v.val s.j.val s.l.val ↔ b ∈ sr2spPreB sw μ H cJ w' s.v s.j s.l.val)
    (r : ℕ × ℕ × ℕ × ℕ) :
    r ∈ sr2spRecsOf sw fA fB s ↔
      sr2spRS μ H cJ w' (sr2spKey sw s).1 (sr2spKey sw s).2.1 (sr2spKey sw s).2.2.1
        (sr2spKey sw s).2.2.2.1 (sr2spKey sw s).2.2.2.2 r := by
  obtain ⟨v, eP, j, lP⟩ := r
  cases sw <;>
  · simp only [sr2spRecsOf, sr2spKey, sr2spRS, List.mem_flatMap, List.mem_map, hA, hB,
      sr2spPreA, sr2spPreB, cond, Prod.mk.injEq]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      aesop
    · rintro ⟨rfl, rfl, h1, h2⟩
      aesop

theorem sr2sp_recsOf_nodup {cR n1 n2 w' : ℕ} (sw : Bool) (fA fB : ℕ → ℕ → ℕ → List ℕ)
    (s : SrSol cR n1 n2 w') (hA : (fA s.v.val s.i.val s.d.val).Nodup)
    (hB : (fB s.v.val s.j.val s.l.val).Nodup) : (sr2spRecsOf sw fA fB s).Nodup := by
  unfold sr2spRecsOf
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => hB.map fun b b' h => ?_, hA.imp fun {a a'} hne => ?_⟩
  · cases sw <;> simpa [cond] using h
  · simp only [Function.onFun]
    rw [List.disjoint_left]
    intro r hr hr'
    simp only [List.mem_map] at hr hr'
    obtain ⟨b, -, rfl⟩ := hr
    obtain ⟨b', -, h⟩ := hr'
    cases sw <;> simp [cond] at h <;> omega

theorem sr2sp_key_inj {cR n1 n2 w' : ℕ} (sw : Bool) {s s' : SrSol cR n1 n2 w'}
    (h : sr2spKey sw s = sr2spKey sw s') : s = s' := by
  cases sw <;> simp only [sr2spKey, cond, Prod.mk.injEq] at h <;>
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact SrSol.ext (Fin.ext h1) (by first | exact Fin.ext h2 | exact Fin.ext h4)
      (by first | exact ZMod.val_injective _ h3 | exact ZMod.val_injective _ h5)
      (by first | exact Fin.ext h4 | exact Fin.ext h2)
      (by first | exact ZMod.val_injective _ h5 | exact ZMod.val_injective _ h3)

/-- Kid solutions are the reduced solutions, in tuple orientation through `sr2spKey`. -/
theorem sr2sp_sols_iff {cR cI cJ w w' : ℕ} (ti : SrListInst cR cI cJ w) (hw : w' ≤ w)
    (sw : Bool) (P : ℕ × ℕ × ℕ × ℕ × ℕ → Prop) :
    (∃ s ∈ srListSols (sr2spInst ti hw sw), P (sr2spKey sw s)) ↔
      ∃ t ∈ srListSols (ti.reduce hw), P (t.v.val, t.i.val, t.d.val, t.j.val, t.l.val) := by
  cases sw
  · rfl
  · change (∃ s ∈ srListSols ((ti.reduce hw).swap), P (sr2spKey true s)) ↔ _
    constructor
    · rintro ⟨s, hs, hP⟩
      refine ⟨s.swap, ?_, hP⟩
      rw [mem_srListSols] at hs ⊢
      simp only [SrListInst.swap, SrSol.swap] at hs ⊢
      exact ⟨hs.2.1, hs.1, by rw [add_comm]; exact hs.2.2⟩
    · rintro ⟨t, ht, hP⟩
      refine ⟨t.swap, ?_, hP⟩
      rw [mem_srListSols] at ht ⊢
      simp only [SrListInst.swap, SrSol.swap] at ht ⊢
      exact ⟨ht.2.1, ht.1, by rw [add_comm]; exact ht.2.2⟩

/-- **The expansion of all kid solutions is the set of records solving at `w'`, without
repetition.** -/
theorem sr2sp_expand_spec {numR numJ w nP : ℕ} {μ : ℕ → ℤ} {H : ℕ} {c : Sr2Tup numR numJ w nP}
    (hat : Sr2TupAt μ H c) {w' : ℕ} (hw : w' ≤ w) (sw : Bool)
    (sols : List (SrSol c.cR (sr2spN1 c.cI c.cJ sw) (sr2spN2 c.cI c.cJ sw) w'))
    (hnd : sols.Nodup) (hsols : ∀ s, s ∈ sols ↔ s ∈ srListSols (sr2spInst c.ti hw sw))
    (fA fB : ℕ → ℕ → ℕ → List ℕ)
    (hA : ∀ s ∈ sols, (fA s.v.val s.i.val s.d.val).Nodup ∧
      ∀ a, a ∈ fA s.v.val s.i.val s.d.val ↔ a ∈ sr2spPreA sw μ H c.cJ w' s.v s.i s.d.val)
    (hB : ∀ s ∈ sols, (fB s.v.val s.j.val s.l.val).Nodup ∧
      ∀ b, b ∈ fB s.v.val s.j.val s.l.val ↔ b ∈ sr2spPreB sw μ H c.cJ w' s.v s.j s.l.val) :
    (sr2spExpand sw fA fB sols).Nodup ∧
      ∀ r, r ∈ sr2spExpand sw fA fB sols ↔ sr2scRecOK μ H c.cR c.cJ w' r := by
  rw [sr2spExpand_eq]
  refine ⟨?_, fun r => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun s hs => sr2sp_recsOf_nodup sw fA fB s (hA s hs).1 (hB s hs).1, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ hnd
    intro s s' hs hs' hne
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro r hr hr'
    rw [sr2sp_mem_recsOf sw fA fB s μ H c.cJ (hA s hs).2 (hB s hs).2] at hr
    rw [sr2sp_mem_recsOf sw fA fB s' μ H c.cJ (hA s' hs').2 (hB s' hs').2] at hr'
    obtain ⟨e1, e2, e3, e4, e5⟩ := sr2sp_RS_unique hr hr'
    exact hne (sr2sp_key_inj sw (by
      rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff, Prod.ext_iff]
      exact ⟨e1, e2, e3, e4, e5⟩))
  · rw [List.mem_flatMap, sr2sp_recOK_iff hat hw r]
    have h1 : (∃ s ∈ sols, r ∈ sr2spRecsOf sw fA fB s) ↔
        ∃ s ∈ srListSols (sr2spInst c.ti hw sw), (fun k : ℕ × ℕ × ℕ × ℕ × ℕ =>
          sr2spRS μ H c.cJ w' k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 r) (sr2spKey sw s) := by
      constructor
      · rintro ⟨s, hs, hr⟩
        exact ⟨s, (hsols s).1 hs, (sr2sp_mem_recsOf sw fA fB s μ H c.cJ (hA s hs).2
          (hB s hs).2 r).1 hr⟩
      · rintro ⟨s, hs, hr⟩
        have hs' := (hsols s).2 hs
        exact ⟨s, hs', (sr2sp_mem_recsOf sw fA fB s μ H c.cJ (hA s hs').2 (hB s hs').2 r).2 hr⟩
    exact h1.trans (sr2sp_sols_iff c.ti hw sw
      (fun k => sr2spRS μ H c.cJ w' k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 r))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
| Stub | Part | Size |
|---|---|---|
| `sr2sp_recs_length_le` | math: duplicate-free solving records number at most `reducedSolCount c.ti hw` (inject into the unmerged reduced solutions through the CSR positions) | S |

**Glue plan** (`sr2so_pipe_rate_done`). Args `[N, 2^w, H, TUP, TEND, OUT, sw, ESP, W]`; scratch from
`W`:
1. spec call `Sr2SpecImpl K k` at `W` (args `M (ESP + q)`, `q < k`): 7 dyadic exponents;
2. scalars (inline loops): `w` (doubling to `2^w`), `POW` table `2^0 … 2^w`,
   `w' = min w (dyW + 4)`, and the caps **clamped**: `nI' = min(2^{dyA−dyX}, 2^{⌈log₂(n1+1)⌉})`,
   likewise `nJ'` (by `n2 + 1`), `a'` (by the largest row + 1), `b'`, and `S' = min(2^{dyR}, …)`
   clamped by `(E_tot + 1)(L_tot + 1)` (not by `cR`: the `Σ_v …/S` term needs the unclamped
   batch count; with this cap every interval pair fits in one batch exactly when it would with
   `S`). Each doubling loop stops at the cap, so it runs `O(log cap)` rounds and the `need` stays
   polynomial in `[N, 2^w, TEND − TUP]`;
3. `sr2sp_merge_rate` at `KB` (after `POW`). It needs `0 < cI, cJ` (else `cI` is unbounded by the
   region): the glue first returns `0` records when `μ (H+2) = 0` or `μ (H+3) = 0` (no record
   solves then: `j < cJ`, and `cI = 0` empties `E`);
4. mask word `1` at `MASK` (`mI = mJ = 0`), then the batcher top (`sr2bDrv_meets`, input = the
   kid CSR, output at `SOLS ≥ KEND`, `W0 = SOLS + 5·(E'_tot·n2 + 1)`), kid = the `SrNodeRate2`
   program at `es'` (`hk` → `Sr2bChildOK`, sizes by `Sr2NodePre` from the clamped caps);
5. `sr2sp_back_rate` writes the records at `OUT` (`#recs ≤ (TEND − TUP)^3` by
   `sr2sc_recs_le_region`).
Cost: spec `C (log₂N + es'.sum + 2)^K` (polylog by `Sr2DomBd`), scalars `O(w + E_tot + L_tot
+ n1 + n2 + 1)`, merge, batcher (`sr2bTotSteps`, batch count vs `sr2soPipeCost` with the clamped
caps), back `O((w+1) I + I)`. Per batch materialization `≤ 4 N^{F_K − d_K}` by `Sr2KidRoom`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Sizes -/

/-- Total `E` records of the tuple instance. -/
def sr2spEtot {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) : ℕ := ∑ v, sr2soERow c v

/-- Total `L` records of the tuple instance. -/
def sr2spLtot {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) : ℕ := ∑ v, sr2soLRow c v

/-- Pipeline arguments of the tuple's readable region (as in `Sr2SolsPipe`). -/
def Sr2spTupIn {numR numJ w nP : ℕ} (μ : ℕ → ℤ) (H TUP TEND : ℕ) (c : Sr2Tup numR numJ w nP) :
    Prop :=
  (∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) → Sr2TupAt μ'' H c) ∧
    TUP ≤ H ∧ H + 16 ≤ TEND

/-! ## 2. The merged kid instance in memory -/

/-- **The merged kid instance at `KB`** (memory `μ`), for the tuple at `H` in memory `μ0`.
Header `KB + 0 … KB + 9`: `T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL` of a CSR of
`sr2spInst c.ti hw sw`, then `GA, OA, GB, OB`. All arrays lie in `[KB + 10, KEND)`. The record at
first-side position `p` has inverse list `OA[gA p .. gA (p+1))`, and the record at second-side
position `p` (cell `(v, x)`) has inverse list `OB[gB p .. gB (p+1))`. These are the original
positions `sr2spPreA/B` (duplicate-free). -/
def Sr2spKidAt (μ0 : ℕ → ℤ) (H : ℕ) {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) {w' : ℕ}
    (hw : w' ≤ w) (sw : Bool) (μ : ℕ → ℤ) (KB KEND : ℕ) : Prop :=
  ∃ (csr : SrListCsr (sr2spInst c.ti hw sw) μ) (GA OA GB OB : ℕ) (gA gB : ℕ → ℕ),
    μ KB = (csr.T_TAB : ℤ) ∧ μ (KB + 1) = (csr.E_OFF : ℤ) ∧ μ (KB + 2) = (csr.E_I : ℤ) ∧
    μ (KB + 3) = (csr.E_D : ℤ) ∧ μ (KB + 4) = (csr.L_OFF : ℤ) ∧ μ (KB + 5) = (csr.L_VAL : ℤ) ∧
    μ (KB + 6) = (GA : ℤ) ∧ μ (KB + 7) = (OA : ℤ) ∧ μ (KB + 8) = (GB : ℤ) ∧
    μ (KB + 9) = (OB : ℤ) ∧
    -- placement
    KB + 10 ≤ csr.T_TAB ∧
      csr.T_TAB + sr2spN1 c.cI c.cJ sw * sr2spN2 c.cI c.cJ sw ≤ KEND ∧
    KB + 10 ≤ csr.E_OFF ∧ csr.E_OFF + c.cR + 1 ≤ KEND ∧
    KB + 10 ≤ csr.E_I ∧ csr.E_I + csr.eOff c.cR ≤ KEND ∧
    KB + 10 ≤ csr.E_D ∧ csr.E_D + csr.eOff c.cR ≤ KEND ∧
    KB + 10 ≤ csr.L_OFF ∧ csr.L_OFF + c.cR * sr2spN2 c.cI c.cJ sw + 1 ≤ KEND ∧
    KB + 10 ≤ csr.L_VAL ∧ csr.L_VAL + csr.lOff (c.cR * sr2spN2 c.cI c.cJ sw) ≤ KEND ∧
    KB + 10 ≤ GA ∧ GA + csr.eOff c.cR + 1 ≤ KEND ∧
    KB + 10 ≤ OA ∧ OA + gA (csr.eOff c.cR) ≤ KEND ∧
    KB + 10 ≤ GB ∧ GB + csr.lOff (c.cR * sr2spN2 c.cI c.cJ sw) + 1 ≤ KEND ∧
    KB + 10 ≤ OB ∧ OB + gB (csr.lOff (c.cR * sr2spN2 c.cI c.cJ sw)) ≤ KEND ∧
    -- `L` values are reduced words
    (∀ x < csr.lOff (c.cR * sr2spN2 c.cI c.cJ sw),
      0 ≤ μ (csr.L_VAL + x) ∧ μ (csr.L_VAL + x) < 2 ^ w') ∧
    -- inverse lists, first side
    (∀ p ≤ csr.eOff c.cR, μ (GA + p) = (gA p : ℤ)) ∧
    (∀ (v : Fin c.cR) (p : ℕ), csr.eOff v.val ≤ p → p < csr.eOff (v.val + 1) →
      ∃ lst : List ℕ, lst.Nodup ∧
        (∀ a, a ∈ lst ↔ a ∈ sr2spPreA sw μ0 H c.cJ w' v.val (csr.eI p).val (csr.eD p).val) ∧
        gA p + lst.length = gA (p + 1) ∧ ∀ t (ht : t < lst.length), μ (OA + gA p + t) = (lst[t] : ℤ)) ∧
    -- inverse lists, second side
    (∀ p ≤ csr.lOff (c.cR * sr2spN2 c.cI c.cJ sw), μ (GB + p) = (gB p : ℤ)) ∧
    (∀ (v : Fin c.cR) (x : Fin (sr2spN2 c.cI c.cJ sw)) (p : ℕ),
      csr.lOff (v.val * sr2spN2 c.cI c.cJ sw + x.val) ≤ p →
      p < csr.lOff (v.val * sr2spN2 c.cI c.cJ sw + x.val + 1) →
      ∃ lst : List ℕ, lst.Nodup ∧
        (∀ b, b ∈ lst ↔ b ∈ sr2spPreB sw μ0 H c.cJ w' v.val x.val (μ (csr.L_VAL + p)).toNat) ∧
        gB p + lst.length = gB (p + 1) ∧ ∀ t (ht : t < lst.length), μ (OB + gB p + t) = (lst[t] : ℤ))

/-- A table of the powers `2^0 … 2^n` at `POW`. -/
def Sr2spPow (μ : ℕ → ℤ) (POW n : ℕ) : Prop := ∀ b ≤ n, μ (POW + b) = ((2 ^ b : ℕ) : ℤ)

set_option linter.unusedVariables false in
/-- **Merge** (reduce, merge both sides, build the kid CSR). Args
`[H, w, w', sw, POW, KB]`; the tuple is readable in `[TUP, TEND)`, the power table `2^0 … 2^w` is
at `POW`, the output goes from `KB` on; nothing below `KB` changes. -/
def sr2sp_merge_rate.stmt (_ :
    ∃ (P : Program) (i : ℕ) (need : List ℕ → Need) (C : ℕ), PolyNeedN need ∧
      ∀ (R : Program) (lim : Limits) (dp : ℕ) (numR numJ w nP : ℕ) (c : Sr2Tup numR numJ w nP)
        (μ : ℕ → ℤ) (H TUP TEND POW KB w' : ℕ) (hw : w' ≤ w) (sw : Bool),
        Sr2spTupIn μ H TUP TEND c → TEND ≤ POW → Sr2spPow μ POW w → POW + w + 1 ≤ KB →
        0 < c.cI → 0 < c.cJ → (need [2 ^ w, TEND - TUP]).Ok lim KB dp →
        Meets lim (P ++ R) i dp
          [(H : ℤ), (w : ℤ), (w' : ℤ), (if sw then 1 else 0), (POW : ℤ), (KB : ℤ)] μ
          (C * ((w + 1) * (sr2spEtot c + sr2spLtot c + c.cR * (c.cI + c.cJ + 1) + c.cI * c.cJ +
            c.cR + c.cI + c.cJ + 1)))
          (fun res μ' => ∃ KEND : ℕ, res = (KEND : ℤ) ∧ KB ≤ KEND ∧
            KEND ≤ KB + (need [2 ^ w, TEND - TUP]).cells ∧
            Sr2spKidAt μ H c hw sw μ' KB KEND ∧ ∀ a < KB, μ' a = μ a)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Map back** (kid solutions to position records). Args
`[H, w', sw, KB, SOLS, nSols, POW, OUT, SCR]`. The kid solutions of the merged instance are at
`SOLS` (5 words each, `srSolWords`), the merged instance at `KB` (`Sr2spKidAt`), and the powers
`2^0 … 2^{w'}` at `POW`. Every solving position record is written at `OUT`, and nothing below
`OUT` changes. The region `[OUT, OUT + 4 (TEND − TUP)^3)` is free, and the reads lie outside it. -/
def sr2sp_back_rate.stmt (_ :
    ∃ (P : Program) (i : ℕ) (need : List ℕ → Need) (C : ℕ), PolyNeedN need ∧
      ∀ (R : Program) (lim : Limits) (dp : ℕ) (numR numJ w nP : ℕ) (c : Sr2Tup numR numJ w nP)
        (μ0 μ : ℕ → ℤ) (H TUP TEND KB KEND SOLS POW OUT SCR w' : ℕ) (hw : w' ≤ w) (sw : Bool)
        (sols : List (SrSol c.cR (sr2spN1 c.cI c.cJ sw) (sr2spN2 c.cI c.cJ sw) w')),
        Sr2spTupIn μ0 H TUP TEND c → (∀ a, TUP ≤ a → a < TEND → μ a = μ0 a) →
        Sr2spKidAt μ0 H c hw sw μ KB KEND →
        sols.Nodup → (∀ s, s ∈ sols ↔ s ∈ srListSols (sr2spInst c.ti hw sw)) →
        Seg μ SOLS (sols.flatMap srSolWords) → Sr2spPow μ POW w' →
        TEND ≤ OUT → OUT + 4 * (TEND - TUP) ^ 3 ≤ KB → KB ≤ KEND → KEND ≤ SOLS →
        SOLS + 5 * sols.length ≤ POW → POW + w' + 1 ≤ SCR →
        (need [2 ^ w, TEND - TUP]).Ok lim SCR dp →
        Meets lim (P ++ R) i dp
          [(H : ℤ), (w' : ℤ), (if sw then 1 else 0), (KB : ℤ), (SOLS : ℤ), (sols.length : ℤ),
            (POW : ℤ), (OUT : ℤ), (SCR : ℤ)] μ
          (C * ((w + 1) * sols.length + reducedSolCount c.ti hw + sr2spEtot c + sr2spLtot c +
            c.cR * (sr2spN2 c.cI c.cJ sw + 1) + 1))
          (fun res μ' => ∃ recs : List (ℕ × ℕ × ℕ × ℕ), recs.Nodup ∧
            (∀ r, r ∈ recs ↔ sr2scRecOK μ0 H c.cR c.cJ w' r) ∧
            res = (recs.length : ℤ) ∧ Seg μ' OUT (sr2scRecWords recs) ∧ ∀ a < OUT, μ' a = μ a)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Solving records number at most the unmerged reduced count.** -/
def sr2sp_recs_length_le.stmt {numR numJ w nP : ℕ} {μ : ℕ → ℤ} {H : ℕ}
    {c : Sr2Tup numR numJ w nP} (hat : Sr2TupAt μ H c) {w' : ℕ} (hw : w' ≤ w)
    (recs : List (ℕ × ℕ × ℕ × ℕ)) (hnd : recs.Nodup)
    (hrec : ∀ r ∈ recs, sr2scRecOK μ H c.cR c.cJ w' r) (_ :
    recs.length ≤ reducedSolCount c.ti hw) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Per-kid pipeline: CSR row lengths and solution counts (`ModSr2StepCorrPipeRows`)

* `sr2sp_row_e`: an `E` row of a CSR has `Σ_i |E v i|` positions;
* `sr2sp_cell_l`, `sr2sp_row_l`: with word `L` values, an `L` cell (row) has `|L v j|`
  (`Σ_j |L v j|`) positions;
* `sr2sp_kidSols_le`: the kid's solutions number at most `reducedSolCount` (the second missing
  cost lemma);
* `sr2sp_reduce_rowE_le`, `sr2sp_reduce_rowL_le`: merged rows are no longer than the tuple's.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

theorem sr2sp_row_e (csr : SrListCsr inst μ) (v : Fin numR) :
    csr.eOff (v.val + 1) - csr.eOff v.val = ∑ i, (inst.E v i).card := by
  classical
  let S : Finset (Fin numI × ZMod (2 ^ w)) := Finset.univ.filter fun q => q.2 ∈ inst.E v q.1
  have hcardS : S.card = ∑ i : Fin numI, (inst.E v i).card := by
    rw [Finset.card_filter]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext d; simp
  rw [← hcardS, ← Nat.card_Ico]
  refine le_antisymm ?_ ?_
  · refine Finset.card_le_card_of_injOn (fun p => (csr.eI p, csr.eD p)) ?_ ?_
    · intro p hp
      rcases Finset.mem_Ico.mp hp with ⟨hlo, hhi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, csr.he_sound v p hlo hhi⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_Ico.mp hp₁ with ⟨h1, h2⟩
      rcases Finset.mem_Ico.mp hp₂ with ⟨h3, h4⟩
      exact csr.he_nodup v p₁ p₂ h1 h2 h3 h4 (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  · refine Finset.card_le_card_of_surjOn (fun p => (csr.eI p, csr.eD p)) ?_
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    obtain ⟨p, h1, h2, h3, h4⟩ := csr.he_complete v q.1 q.2 hq'
    exact ⟨p, Finset.mem_Ico.mpr ⟨h1, h2⟩, by simp [h3, h4]⟩

/-- An `L` cell holds `|L v j|` positions when its values are words. -/
theorem sr2sp_cell_l (csr : SrListCsr inst μ)
    (hLV : ∀ x < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + x) ∧ μ (csr.L_VAL + x) < 2 ^ w)
    (v : Fin numR) (j : Fin numJ) :
    csr.lOff (v.val * numJ + j.val + 1) - csr.lOff (v.val * numJ + j.val) = (inst.L v j).card := by
  classical
  have hcell : v.val * numJ + j.val + 1 ≤ numR * numJ := by
    have : (v.val + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right _ v.isLt
    rw [Nat.succ_mul] at this; omega
  have hmono := csr.lOff_mono_le (a := v.val * numJ + j.val + 1) le_rfl hcell
  let f : ℕ → ZMod (2 ^ w) := fun p => ((μ (csr.L_VAL + p)).toNat : ZMod (2 ^ w))
  have hf : ∀ p, csr.lOff (v.val * numJ + j.val) ≤ p → p < csr.lOff (v.val * numJ + j.val + 1) →
      μ (csr.L_VAL + p) = ((f p).val : ℤ) := by
    intro p h1 h2
    have hp : p < csr.lOff (numR * numJ) := lt_of_lt_of_le h2 (csr.lOff_mono_le hcell le_rfl)
    obtain ⟨a, b⟩ := hLV p hp
    have hlt : (μ (csr.L_VAL + p)).toNat < 2 ^ w := by
      have e1 : ((μ (csr.L_VAL + p)).toNat : ℤ) = μ (csr.L_VAL + p) := Int.toNat_of_nonneg a
      have b' : μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ) := by push_cast; exact b
      omega
    simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    exact (Int.toNat_of_nonneg a).symm
  rw [← Nat.card_Ico]
  refine le_antisymm ?_ ?_
  · refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro p hp
      rcases Finset.mem_Ico.mp hp with ⟨h1, h2⟩
      exact (csr.hl_mem_iff v j (f p)).2 ⟨p, h1, h2, hf p h1 h2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_Ico.mp hp₁ with ⟨h1, h2⟩
      rcases Finset.mem_Ico.mp hp₂ with ⟨h3, h4⟩
      have e : μ (csr.L_VAL + p₁) = μ (csr.L_VAL + p₂) := by
        rw [hf p₁ h1 h2, hf p₂ h3 h4, heq]
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := csr.hl_sorted v j p₁ p₂ h1 h h4; omega
      · have := csr.hl_sorted v j p₂ p₁ h3 h h2; omega
  · refine Finset.card_le_card_of_surjOn f ?_
    intro l hl
    obtain ⟨p, h1, h2, h3⟩ := (csr.hl_mem_iff v j l).1 hl
    refine ⟨p, Finset.mem_Ico.mpr ⟨h1, h2⟩, ?_⟩
    simp only [f, h3, Int.toNat_natCast, ZMod.natCast_zmod_val]

/-- Telescoping a monotone offset array. -/
theorem sr2sp_tele (f : ℕ → ℕ) (a n : ℕ) (hm : ∀ t < n, f (a + t) ≤ f (a + t + 1)) :
    f (a + n) - f a = ∑ t ∈ Finset.range n, (f (a + t + 1) - f (a + t)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih (fun t ht => hm t (by omega))]
    have h1 := hm n (by omega)
    have h2 : f a ≤ f (a + n) := by
      clear ih; induction n with
      | zero => simp
      | succ n ih2 => exact (ih2 (fun t ht => hm t (by omega)) (hm n (by omega)) |>.trans
          (by rw [← Nat.add_assoc]; exact hm n (by omega)))
    rw [← Nat.add_assoc]; omega

/-- An `L` row holds `Σ_j |L v j|` positions. -/
theorem sr2sp_row_l (csr : SrListCsr inst μ)
    (hLV : ∀ x < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + x) ∧ μ (csr.L_VAL + x) < 2 ^ w)
    (v : Fin numR) :
    csr.lOff ((v.val + 1) * numJ) - csr.lOff (v.val * numJ) = ∑ j, (inst.L v j).card := by
  have hv : (v.val + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right _ v.isLt
  rw [Nat.succ_mul] at hv
  rw [Nat.succ_mul, sr2sp_tele csr.lOff (v.val * numJ) numJ (fun t ht =>
    csr.hlOff_mono _ (by omega)), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact sr2sp_cell_l csr hLV v j

/-- `E` total. -/
theorem sr2sp_tot_e (csr : SrListCsr inst μ) :
    csr.eOff numR = ∑ v : Fin numR, ∑ i, (inst.E v i).card := by
  have := sr2sp_tele csr.eOff 0 numR (fun t ht => csr.heOff_mono _ (by omega))
  simp only [Nat.zero_add, csr.heOff_zero, Nat.sub_zero] at this
  rw [this, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun v _ => sr2sp_row_e csr v

/-- `L` total. -/
theorem sr2sp_tot_l (csr : SrListCsr inst μ)
    (hLV : ∀ x < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + x) ∧ μ (csr.L_VAL + x) < 2 ^ w) :
    csr.lOff (numR * numJ) = ∑ v : Fin numR, ∑ j, (inst.L v j).card := by
  have key : ∀ n ≤ numR, csr.lOff (n * numJ) =
      ∑ v ∈ Finset.range n, (csr.lOff ((v + 1) * numJ) - csr.lOff (v * numJ)) := by
    intro n hn
    induction n with
    | zero => simp [csr.hlOff_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have : csr.lOff (n * numJ) ≤ csr.lOff ((n + 1) * numJ) :=
        csr.lOff_mono_le (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ hn)
      omega
  rw [key numR le_rfl, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun v _ => sr2sp_row_l csr hLV v

end

/-- **The kid's solutions number at most the reduced count.** -/
theorem sr2sp_kidSols_le {cR cI cJ w w' : ℕ} (ti : SrListInst cR cI cJ w) (hw : w' ≤ w)
    (sw : Bool) : (srListSols (sr2spInst ti hw sw)).card ≤ reducedSolCount ti hw := by
  classical
  let F := Finset.univ.filter fun s : SrSol cR cI cJ w =>
    s.d ∈ ti.E s.v s.i ∧ s.l ∈ ti.L s.v s.j ∧
    reduceMod hw s.d + reduceMod hw s.l = reduceMod hw (ti.T s.i s.j)
  let g : SrSol cR cI cJ w → SrSol cR cI cJ w' := fun s =>
    ⟨s.v, s.i, reduceMod hw s.d, s.j, reduceMod hw s.l⟩
  have hsub : srListSols (ti.reduce hw) ⊆ F.image g := by
    intro t ht
    rw [mem_srListSols] at ht
    obtain ⟨hd, hl, hs⟩ := ht
    simp only [SrListInst.reduce, Finset.mem_image] at hd hl hs
    obtain ⟨d, hdm, hd'⟩ := hd
    obtain ⟨l, hlm, hl'⟩ := hl
    refine Finset.mem_image.mpr ⟨⟨t.v, t.i, d, t.j, l⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdm, hlm, by rw [hd', hl']; exact hs⟩, ?_⟩
    cases t; simp only [g] at hd' hl' ⊢; rw [hd', hl']
  have h0 : (srListSols (ti.reduce hw)).card ≤ reducedSolCount ti hw :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  cases sw
  · exact h0
  · refine le_trans (le_of_eq ?_) h0
    show (srListSols (ti.reduce hw).swap).card = _
    refine Finset.card_bij (fun s _ => s.swap) ?_ (fun _ _ _ _ h => SrSol.swap_injective h) ?_
    · intro s hs
      have := (mem_srListSols_swap (ti.reduce hw).swap s).2 hs
      simpa using this
    · intro t ht
      refine ⟨t.swap, ?_, SrSol.swap_swap t⟩
      exact (mem_srListSols_swap (ti.reduce hw) t).2 ht

/-- Merged `E` rows are no longer than the tuple's. -/
theorem sr2sp_reduce_rowE_le {cR cI cJ w w' : ℕ} (ti : SrListInst cR cI cJ w) (hw : w' ≤ w)
    (v : Fin cR) : ∑ i, ((ti.reduce hw).E v i).card ≤ ∑ i, (ti.E v i).card :=
  Finset.sum_le_sum fun _ _ => Finset.card_image_le

/-- Merged `L` rows are no longer than the tuple's. -/
theorem sr2sp_reduce_rowL_le {cR cI cJ w w' : ℕ} (ti : SrListInst cR cI cJ w) (hw : w' ≤ w)
    (v : Fin cR) : ∑ j, ((ti.reduce hw).L v j).card ≤ ∑ j, (ti.L v j).card :=
  Finset.sum_le_sum fun _ _ => Finset.card_image_le

/-- The number of pairs of an `E` record and an `L` record in a common row. -/
theorem sr2sp_red_le_rows {cR cI cJ w w' : ℕ} (ti : SrListInst cR cI cJ w) (hw : w' ≤ w) :
    reducedSolCount ti hw ≤ ∑ v, (∑ i, (ti.E v i).card) * (∑ j, (ti.L v j).card) := by
  classical
  let A : Fin cR → Finset (Fin cI × ZMod (2 ^ w)) := fun v =>
    Finset.univ.filter fun q => q.2 ∈ ti.E v q.1
  let B : Fin cR → Finset (Fin cJ × ZMod (2 ^ w)) := fun v =>
    Finset.univ.filter fun q => q.2 ∈ ti.L v q.1
  have hA : ∀ v, (A v).card = ∑ i, (ti.E v i).card := fun v => by
    rw [Finset.card_filter]; simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]; congr 1; ext d; simp
  have hB : ∀ v, (B v).card = ∑ j, (ti.L v j).card := fun v => by
    rw [Finset.card_filter]; simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter]; congr 1; ext d; simp
  let S := Finset.univ.sigma fun v => A v ×ˢ B v
  have hS : S.card = ∑ v, (∑ i, (ti.E v i).card) * (∑ j, (ti.L v j).card) := by
    simp only [S, Finset.card_sigma, Finset.card_product, hA, hB]
  rw [← hS]
  unfold reducedSolCount
  refine Finset.card_le_card_of_injOn
    (fun s => (⟨s.v, ((s.i, s.d), (s.j, s.l))⟩ : Σ _ : Fin cR, _)) ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [Finset.mem_coe, S, A, B, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product,
      Finset.mem_filter, true_and]
    exact ⟨hs.1, hs.2.1⟩
  · intro s _ t _ h
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, ⟨⟨h2, h3⟩, h4, h5⟩⟩ := h
    cases s; cases t; simp_all

/-- `Σ_v e_v l_v ≤ (Σ e)(Σ l)`. -/
theorem sr2sp_sum_mul_le {ι : Type*} (s : Finset ι) (e l : ι → ℕ) :
    ∑ v ∈ s, e v * l v ≤ (∑ v ∈ s, e v) * (∑ v ∈ s, l v) := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun v hv => Nat.mul_le_mul_left _ (Finset.single_le_sum
    (fun _ _ => Nat.zero_le _) hv)

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Per-kid pipeline: the tuple's arrays lie in its region (`ModSr2StepCorrPipeTup`)

`sr2sp_tup_region` (the `−1` trick of `sr2so_tup_facts`): every array cell of the tuple CSR that
the pipeline reads lies in `[TUP, TEND)`. Consequences: `cR + 1`, `cR·cJ + 1`, `eOff cR`,
`lOff (cR cJ)`, `cI·cJ` are at most `X = TEND − TUP`, and the `L` values are words `< 2^w`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A position below `f n` of a monotone `f` with `f 0 = 0` lies in some cell `[f x, f (x+1))`. -/
theorem sr2sp_cell_of_lt {f : ℕ → ℕ} {n p : ℕ} (h0 : f 0 = 0) (hp : p < f n) :
    ∃ x < n, f x ≤ p ∧ p < f (x + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : p < f n
    · obtain ⟨x, hx, h1, h2⟩ := ih h
      exact ⟨x, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, hp⟩

/-- **The tuple's arrays lie in its region.** -/
theorem sr2sp_tup_region {numR numJ w nP : ℕ} {c : Sr2Tup numR numJ w nP} {μ : ℕ → ℤ}
    {H TUP TEND : ℕ}
    (hat : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) → Sr2TupAt μ'' H c)
    (hH : TUP ≤ H) (hH' : H + 16 ≤ TEND) :
    ∃ csr : SrListCsr c.ti μ,
      μ (H + 1) = (c.cR : ℤ) ∧ μ (H + 2) = (c.cI : ℤ) ∧ μ (H + 3) = (c.cJ : ℤ) ∧
      μ (H + 4) = (csr.T_TAB : ℤ) ∧ μ (H + 5) = (csr.E_OFF : ℤ) ∧
      μ (H + 6) = (csr.E_I : ℤ) ∧ μ (H + 7) = (csr.E_D : ℤ) ∧ μ (H + 8) = (csr.L_OFF : ℤ) ∧
      μ (H + 9) = (csr.L_VAL : ℤ) ∧
      (∀ x ≤ c.cR, TUP ≤ csr.E_OFF + x ∧ csr.E_OFF + x < TEND) ∧
      (∀ x ≤ c.cR * c.cJ, TUP ≤ csr.L_OFF + x ∧ csr.L_OFF + x < TEND) ∧
      (∀ p < csr.eOff c.cR, TUP ≤ csr.E_I + p ∧ csr.E_I + p < TEND ∧
        TUP ≤ csr.E_D + p ∧ csr.E_D + p < TEND) ∧
      (∀ p < csr.lOff (c.cR * c.cJ), TUP ≤ csr.L_VAL + p ∧ csr.L_VAL + p < TEND ∧
        0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w) ∧
      (∀ (i : Fin c.cI) (j : Fin c.cJ), TUP ≤ csr.T_TAB + i.val * c.cJ + j.val ∧
        csr.T_TAB + i.val * c.cJ + j.val < TEND) := by
  classical
  have hat0 := hat μ (fun _ _ _ => rfl)
  obtain ⟨-, -, -, -, -, -, -, -, -, h1, h2, h3, -⟩ := id hat0
  obtain ⟨csr, h4, h5, h6, h7, h8, h9, hlv⟩ := sr2sp_tup_csr hat0
  let μ'' : ℕ → ℤ := fun a => if TUP ≤ a ∧ a < TEND then μ a else -1
  have hag : ∀ a, TUP ≤ a → a < TEND → μ'' a = μ a := fun a h1 h2 => by simp [μ'', h1, h2]
  have hin : ∀ a, μ'' a ≠ -1 → TUP ≤ a ∧ a < TEND := by
    intro a ha; by_contra hc; exact ha (by simp [μ'', hc])
  have hin0 : ∀ a, 0 ≤ μ'' a → TUP ≤ a ∧ a < TEND := fun a h => hin a (by omega)
  obtain ⟨c2, g4, g5, g6, g7, g8, g9, glv⟩ := sr2sp_tup_csr (hat μ'' hag)
  have hH4 := hag (H + 4) (by omega) (by omega)
  have hH5 := hag (H + 5) (by omega) (by omega)
  have hH6 := hag (H + 6) (by omega) (by omega)
  have hH7 := hag (H + 7) (by omega) (by omega)
  have hH8 := hag (H + 8) (by omega) (by omega)
  have hH9 := hag (H + 9) (by omega) (by omega)
  have eT : c2.T_TAB = csr.T_TAB := by have := g4.symm.trans (hH4.trans h4); exact_mod_cast this
  have eE : c2.E_OFF = csr.E_OFF := by have := g5.symm.trans (hH5.trans h5); exact_mod_cast this
  have eI : c2.E_I = csr.E_I := by have := g6.symm.trans (hH6.trans h6); exact_mod_cast this
  have eD : c2.E_D = csr.E_D := by have := g7.symm.trans (hH7.trans h7); exact_mod_cast this
  have eL : c2.L_OFF = csr.L_OFF := by have := g8.symm.trans (hH8.trans h8); exact_mod_cast this
  have eV : c2.L_VAL = csr.L_VAL := by have := g9.symm.trans (hH9.trans h9); exact_mod_cast this
  -- offsets
  have rE : ∀ x ≤ c.cR, TUP ≤ csr.E_OFF + x ∧ csr.E_OFF + x < TEND := fun x hx => by
    have := c2.heOff_mem x hx
    rw [eE] at this
    exact hin0 _ (by rw [this]; positivity)
  have oE : ∀ x ≤ c.cR, c2.eOff x = csr.eOff x := fun x hx => by
    have a1 := c2.heOff_mem x hx
    have a2 := csr.heOff_mem x hx
    rw [eE, hag _ (rE x hx).1 (rE x hx).2, a2] at a1
    exact_mod_cast a1.symm
  have rL : ∀ x ≤ c.cR * c.cJ, TUP ≤ csr.L_OFF + x ∧ csr.L_OFF + x < TEND := fun x hx => by
    have := c2.hlOff_mem x hx
    rw [eL] at this
    exact hin0 _ (by rw [this]; positivity)
  have oL : ∀ x ≤ c.cR * c.cJ, c2.lOff x = csr.lOff x := fun x hx => by
    have a1 := c2.hlOff_mem x hx
    have a2 := csr.hlOff_mem x hx
    rw [eL, hag _ (rL x hx).1 (rL x hx).2, a2] at a1
    exact_mod_cast a1.symm
  refine ⟨csr, h1, h2, h3, h4, h5, h6, h7, h8, h9, rE, rL, fun p hp => ?_, fun p hp => ?_,
    fun i j => ?_⟩
  · rw [← oE _ le_rfl] at hp
    obtain ⟨a1, a2⟩ := c2.he_mem p hp
    rw [eI] at a1; rw [eD] at a2
    have r1 := hin0 _ (by rw [a1]; positivity)
    have r2 := hin0 _ (by rw [a2]; positivity)
    exact ⟨r1.1, r1.2, r2.1, r2.2⟩
  · rw [← oL _ le_rfl] at hp
    obtain ⟨x, hx, hx1, hx2⟩ := sr2sp_cell_of_lt c2.hlOff_zero hp
    have hcJ : 0 < c.cJ := Nat.pos_of_ne_zero fun h => by simp [h] at hx
    have hv : x / c.cJ < c.cR := by
      rw [Nat.div_lt_iff_lt_mul hcJ]; exact hx
    have hj : x % c.cJ < c.cJ := Nat.mod_lt _ hcJ
    have hxe : (⟨x / c.cJ, hv⟩ : Fin c.cR).val * c.cJ + (⟨x % c.cJ, hj⟩ : Fin c.cJ).val = x := by
      simp only; rw [Nat.mul_comm]; exact Nat.div_add_mod x c.cJ
    obtain ⟨l, hlm, hl⟩ := glv ⟨x / c.cJ, hv⟩ ⟨x % c.cJ, hj⟩ p (by rw [hxe]; exact hx1)
      (by rw [hxe]; exact hx2)
    rw [eV] at hl
    have r := hin0 _ (by rw [hl]; positivity)
    rw [hag _ r.1 r.2] at hl
    refine ⟨r.1, r.2, by rw [hl]; positivity, ?_⟩
    rw [hl]; exact_mod_cast l.val_lt
  · have := c2.hT i j
    rw [eT] at this
    exact hin0 _ (by rw [this]; positivity)

/-- Sizes of the tuple in its region. -/
theorem sr2sp_tup_sizes {numR numJ w nP : ℕ} {c : Sr2Tup numR numJ w nP} {μ : ℕ → ℤ}
    {TUP TEND : ℕ} (csr : SrListCsr c.ti μ)
    (rE : ∀ x ≤ c.cR, TUP ≤ csr.E_OFF + x ∧ csr.E_OFF + x < TEND)
    (rL : ∀ x ≤ c.cR * c.cJ, TUP ≤ csr.L_OFF + x ∧ csr.L_OFF + x < TEND)
    (rI : ∀ p < csr.eOff c.cR, TUP ≤ csr.E_I + p ∧ csr.E_I + p < TEND ∧
        TUP ≤ csr.E_D + p ∧ csr.E_D + p < TEND)
    (rV : ∀ p < csr.lOff (c.cR * c.cJ), TUP ≤ csr.L_VAL + p ∧ csr.L_VAL + p < TEND ∧
        0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w)
    (rT : ∀ (i : Fin c.cI) (j : Fin c.cJ), TUP ≤ csr.T_TAB + i.val * c.cJ + j.val ∧
        csr.T_TAB + i.val * c.cJ + j.val < TEND) :
    c.cR + 1 ≤ TEND - TUP ∧ c.cR * c.cJ + 1 ≤ TEND - TUP ∧ csr.eOff c.cR ≤ TEND - TUP ∧
      csr.lOff (c.cR * c.cJ) ≤ TEND - TUP ∧ c.cI * c.cJ ≤ TEND - TUP := by
  have a1 := rE 0 (Nat.zero_le _)
  have a2 := rE c.cR le_rfl
  have b1 := rL 0 (Nat.zero_le _)
  have b2 := rL (c.cR * c.cJ) le_rfl
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (csr.eOff c.cR) with h | h
    · omega
    · have := rI 0 h; have := rI (csr.eOff c.cR - 1) (by omega); omega
  · rcases Nat.eq_zero_or_pos (csr.lOff (c.cR * c.cJ)) with h | h
    · omega
    · have := rV 0 h; have := rV (csr.lOff (c.cR * c.cJ) - 1) (by omega); omega
  · rcases Nat.eq_zero_or_pos c.cI with h | h
    · simp [h]
    rcases Nat.eq_zero_or_pos c.cJ with h' | h'
    · simp [h']
    have e1 := rT ⟨0, h⟩ ⟨0, h'⟩
    have e2 := rT ⟨c.cI - 1, by omega⟩ ⟨c.cJ - 1, by omega⟩
    simp only at e1 e2
    have : (c.cI - 1) * c.cJ + c.cJ = c.cI * c.cJ := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h]
    omega

/-- `cI = 0` admits no CSR (the name map `eI : ℕ → Fin 0` is empty). -/
theorem sr2sp_cI_pos {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) : 0 < numI :=
  Nat.pos_of_ne_zero fun h => by have := csr.eI 0; rw [h] at this; exact this.elim0

/-- **Early return**: with `cJ = 0` no record solves, so `0` records satisfy the post. -/
theorem sr2sp_early_post {numR numJ w nP : ℕ} {c : Sr2Tup numR numJ w nP} (hcJ : c.cJ = 0)
    (μ : ℕ → ℤ) (H w' OUT : ℕ) : sr2soRecsPost μ H c.cR c.cJ w' OUT 0 μ := by
  refine ⟨[], List.nodup_nil, fun r => ⟨fun h => absurd h List.not_mem_nil, fun h => ?_⟩, rfl,
    fun i hi => absurd hi (by simp [sr2scRecWords]), fun _ _ => rfl⟩
  have := h.2.1; omega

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
# Per-kid pipeline: kid capacities fit the node precondition (`ModSr2StepCorrPipeCaps`)

The size facts that the glue `sr2so_pipe_rate_done` needs for `Sr2NodePre` at the batch caps
`sr2soCaps` and the order `sr2soOrd`. With `size r = 2^{⌊ℓ r⌋}`:
* `2^{⌊ℓA⌋ − ⌊ℓX⌋} ≤ 4 · size(A − X)`, since `⌊ℓA⌋ − ⌊ℓX⌋ ≤ ⌊ℓ(A − X)⌋ + 1` (`sr2spDy_sub_le`);
* `2^{w'} ≤ 16 · size(K.w)` for `w' = sr2soOrd`.
-/

namespace APSPResearch.Modular.SharedRows

/-- `⌊ℓA⌋ − ⌊ℓX⌋ ≤ ⌊ℓ(A − X)⌋ + 1` (truncated subtraction; exponents of negative rates are `0`). -/
theorem sr2spDy_sub_le (L : ℕ) (A X : ℚ) :
    srDyadicExpExact L A - srDyadicExpExact L X ≤ srDyadicExpExact L (A - X) + 1 := by
  rcases le_or_gt X 0 with hX | hX
  · rw [srDyadicExpExact_of_nonpos L hX, Nat.sub_zero]
    rcases le_or_gt A 0 with hA | hA
    · rw [srDyadicExpExact_of_nonpos L hA]; omega
    · have := srDyadicExpExact_mono L hA.le (show A ≤ A - X by linarith); omega
  · rcases le_or_gt A X with hAX | hAX
    · rcases le_or_gt A 0 with hA | hA
      · rw [srDyadicExpExact_of_nonpos L hA]; omega
      · have := srDyadicExpExact_mono L hA.le hAX; omega
    · have h := srDyadicExpExact_add_le_succ L hX.le (show 0 ≤ A - X by linarith)
      rw [show X + (A - X) = A by ring] at h
      omega

/-- The name-interval cap fits: `2^{⌊ℓA⌋ − ⌊ℓX⌋} ≤ 4 · size(A − X)`. -/
theorem sr2sp_nameCap_le (N : ℕ) (A X : ℚ) :
    2 ^ (srDyadicExpExact (Nat.log2 N) A - srDyadicExpExact (Nat.log2 N) X) ≤
      4 * srExpSizeExact N (A - X) := by
  unfold srExpSizeExact
  have h := sr2spDy_sub_le (Nat.log2 N) A X
  calc 2 ^ (srDyadicExpExact (Nat.log2 N) A - srDyadicExpExact (Nat.log2 N) X)
      ≤ 2 ^ (srDyadicExpExact (Nat.log2 N) (A - X) + 1) := Nat.pow_le_pow_right (by norm_num) h
    _ ≤ 4 * 2 ^ srDyadicExpExact (Nat.log2 N) (A - X) := by rw [pow_succ]; omega

/-- The call order fits: `2^{w'} ≤ 16 · size(K.w)`. -/
theorem sr2sp_ord_le (K : Sr2NodeSpec) (N : ℕ) (es' : List ℕ) (w : ℕ) :
    2 ^ sr2soOrd K N es' w ≤ 16 * srExpSizeExact N (K.w (es'.map (srExchRate N))) := by
  unfold sr2soOrd srExpSizeExact sr2soDy
  calc 2 ^ min w (srDyadicExpExact (Nat.log2 N) (K.w (es'.map (srExchRate N))) + 4)
      ≤ 2 ^ (srDyadicExpExact (Nat.log2 N) (K.w (es'.map (srExchRate N))) + 4) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _)
    _ = 16 * 2 ^ srDyadicExpExact (Nat.log2 N) (K.w (es'.map (srExchRate N))) := by
        rw [pow_add]; ring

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
# Per-kid pipeline: per-batch materialization fits the kid's room (`ModSr2StepCorrPipeRoom`)

`sr2sp_room`: with `size r = 2^{⌊log₂N · r⌋}` and `Sr2KidRoom s d`, `0 ≤ R`, each of
`size R · size A`, `size R · size B`, `size R · size (B − G)`, `size R`,
`size (A − X) · size (B − G)` is at most `N^{F − d}`, and `1 ≤ N^{F − d}`. (The clamped caps
are at most `size`, `4 size` for the name caps; see `sr2sp_nodePre`.)
-/

namespace APSPResearch.Modular.SharedRows

/-- `size r ≤ N^{max r 0}`. -/
theorem sr2sp_size_le {N : ℕ} (hN : 1 ≤ N) (r : ℚ) :
    (srExpSizeExact N r : ℝ) ≤ (N : ℝ) ^ (((max r 0 : ℚ)) : ℝ) := by
  rcases le_total 0 r with h | h
  · rw [max_eq_left h]; exact srExpSizeExact_le_rpow hN h
  · rw [max_eq_right h]
    unfold srExpSizeExact
    rw [srDyadicExpExact_of_nonpos _ h]; simp

theorem sr2sp_size_mul_le {N : ℕ} (hN : 1 ≤ N) (a b e : ℚ) (h : max a 0 + max b 0 ≤ e) :
    (srExpSizeExact N a : ℝ) * (srExpSizeExact N b : ℝ) ≤ (N : ℝ) ^ ((e : ℚ) : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc (srExpSizeExact N a : ℝ) * (srExpSizeExact N b : ℝ)
      ≤ (N : ℝ) ^ (((max a 0 : ℚ)) : ℝ) * (N : ℝ) ^ (((max b 0 : ℚ)) : ℝ) :=
        mul_le_mul (sr2sp_size_le hN a) (sr2sp_size_le hN b) (by positivity) (by positivity)
    _ = (N : ℝ) ^ (((max a 0 + max b 0 : ℚ)) : ℝ) := by
        rw [← Real.rpow_add hN0]; push_cast; ring_nf
    _ ≤ (N : ℝ) ^ ((e : ℚ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast h)

/-- **Per-batch materialization within the kid's room.** -/
theorem sr2sp_room {N : ℕ} (hN : 1 ≤ N) {s : Sr2Lists} {d : ℚ} (hR : 0 ≤ s.R)
    (hroom : Sr2KidRoom s d) :
    (srExpSizeExact N s.R : ℝ) * srExpSizeExact N s.A ≤ (N : ℝ) ^ (((sr2fsF s - d : ℚ)) : ℝ) ∧
    (srExpSizeExact N s.R : ℝ) * srExpSizeExact N s.B ≤ (N : ℝ) ^ (((sr2fsF s - d : ℚ)) : ℝ) ∧
    (srExpSizeExact N s.R : ℝ) * srExpSizeExact N (s.B - s.G) ≤
      (N : ℝ) ^ (((sr2fsF s - d : ℚ)) : ℝ) ∧
    (srExpSizeExact N s.R : ℝ) ≤ (N : ℝ) ^ (((sr2fsF s - d : ℚ)) : ℝ) ∧
    (1 : ℝ) ≤ (N : ℝ) ^ (((sr2fsF s - d : ℚ)) : ℝ) := by
  obtain ⟨hd0, hdA, hdB, hdAG, hdRXG⟩ := hroom
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold sr2fsF
  have hF : 0 ≤ s.R + s.A + s.B - d := by linarith
  have hRm : max s.R 0 = s.R := max_eq_left hR
  have hAm : max s.A 0 = s.A := max_eq_left (by linarith)
  have hBm : max s.B 0 = s.B := max_eq_left (by linarith)
  refine ⟨sr2sp_size_mul_le hN _ _ _ (by rw [hRm, hAm]; linarith),
    sr2sp_size_mul_le hN _ _ _ (by rw [hRm, hBm]; linarith),
    sr2sp_size_mul_le hN _ _ _ (by
      rw [hRm]; rcases le_total 0 (s.B - s.G) with h | h
      · rw [max_eq_left h]; linarith
      · rw [max_eq_right h]; linarith), ?_,
    Real.one_le_rpow hN1 (by exact_mod_cast hF)⟩
  calc (srExpSizeExact N s.R : ℝ) ≤ (N : ℝ) ^ (((max s.R 0 : ℚ)) : ℝ) := sr2sp_size_le hN _
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hRm]; exact_mod_cast (by linarith))

/-- `2^{⌊ℓa⌋ ∸ ⌊ℓx⌋} ≤ size a` (the truncated difference is at most `⌊ℓa⌋`). -/
theorem sr2sp_subCap_le_size (N : ℕ) (a x : ℚ) :
    2 ^ (srDyadicExpExact (Nat.log2 N) a - srDyadicExpExact (Nat.log2 N) x) ≤
      srExpSizeExact N a :=
  Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)

/-- **The two name caps together within the room**: `2^{dyA ∸ dyX} · 2^{dyB ∸ dyG} ≤ 16 N^{F−d}`. -/
theorem sr2sp_room_names {N : ℕ} (hN : 1 ≤ N) {s : Sr2Lists} {d : ℚ} (hR : 0 ≤ s.R)
    (hroom : Sr2KidRoom s d) :
    ((2 ^ (srDyadicExpExact (Nat.log2 N) s.A - srDyadicExpExact (Nat.log2 N) s.X) : ℕ) : ℝ) *
      ((2 ^ (srDyadicExpExact (Nat.log2 N) s.B - srDyadicExpExact (Nat.log2 N) s.G) : ℕ) : ℝ) ≤
      16 * (N : ℝ) ^ (((sr2fsF s - d : ℚ)) : ℝ) := by
  obtain ⟨hd0, hdA, hdB, hdAG, hdRXG⟩ := hroom
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hI4 : ((2 ^ (srDyadicExpExact (Nat.log2 N) s.A - srDyadicExpExact (Nat.log2 N) s.X) : ℕ)
      : ℝ) ≤ 4 * srExpSizeExact N (s.A - s.X) := by exact_mod_cast sr2sp_nameCap_le N s.A s.X
  have hJ4 : ((2 ^ (srDyadicExpExact (Nat.log2 N) s.B - srDyadicExpExact (Nat.log2 N) s.G) : ℕ)
      : ℝ) ≤ 4 * srExpSizeExact N (s.B - s.G) := by exact_mod_cast sr2sp_nameCap_le N s.B s.G
  have hIA : ((2 ^ (srDyadicExpExact (Nat.log2 N) s.A - srDyadicExpExact (Nat.log2 N) s.X) : ℕ)
      : ℝ) ≤ srExpSizeExact N s.A := by exact_mod_cast sr2sp_subCap_le_size N s.A s.X
  have hJB : ((2 ^ (srDyadicExpExact (Nat.log2 N) s.B - srDyadicExpExact (Nat.log2 N) s.G) : ℕ)
      : ℝ) ≤ srExpSizeExact N s.B := by exact_mod_cast sr2sp_subCap_le_size N s.B s.G
  have one : ∀ r : ℚ, r ≤ 0 → (srExpSizeExact N r : ℝ) = 1 := fun r hr => by
    unfold srExpSizeExact; rw [srDyadicExpExact_of_nonpos _ hr]; simp
  have hF1 : (1 : ℝ) ≤ (N : ℝ) ^ (((sr2fsF s - d : ℚ)) : ℝ) :=
    Real.one_le_rpow hN1 (by unfold sr2fsF; exact_mod_cast (by linarith))
  have hS : ∀ r : ℚ, max r 0 ≤ sr2fsF s - d →
      (srExpSizeExact N r : ℝ) ≤ (N : ℝ) ^ (((sr2fsF s - d : ℚ)) : ℝ) := fun r hr =>
    (sr2sp_size_le hN r).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast hr))
  have p0 : ∀ r : ℚ, (0 : ℝ) ≤ srExpSizeExact N r := fun r => by positivity
  have q0 : (0 : ℝ) ≤ ((2 ^ (srDyadicExpExact (Nat.log2 N) s.A -
      srDyadicExpExact (Nat.log2 N) s.X) : ℕ) : ℝ) := by positivity
  rcases le_total 0 (s.A - s.X) with h | h <;> rcases le_total 0 (s.B - s.G) with h' | h'
  · have hm := sr2sp_size_mul_le hN (s.A - s.X) (s.B - s.G) (sr2fsF s - d)
      (by rw [max_eq_left h, max_eq_left h']; unfold sr2fsF; linarith)
    have := mul_le_mul hI4 hJ4 (by positivity) (by linarith [p0 (s.A - s.X)])
    nlinarith
  · have hA := hS s.A (by rw [max_eq_left (by linarith)]; unfold sr2fsF; linarith)
    rw [one _ h'] at hJ4
    have := mul_le_mul hIA hJ4 (by positivity) (p0 _)
    nlinarith
  · have hB := hS s.B (by rw [max_eq_left (by linarith)]; unfold sr2fsF; linarith)
    rw [one _ h] at hI4
    have := mul_le_mul hI4 hJB (by positivity) (by norm_num)
    nlinarith
  · rw [one _ h] at hI4
    rw [one _ h'] at hJ4
    have := mul_le_mul hI4 hJ4 (by positivity) (by norm_num)
    nlinarith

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
# Map back, record emission (`ModSr2StepCorrBackEmit`)

`sr2bkInnerBody` writes the records `(a, b)` for one first-side position `a` and all `b` of a
second-side inverse list; `sr2bkOuterBody` runs it for every `a` of a first-side inverse list.
Records are `sr2bkRec sw v a nm b` (`(v, a, j, b)`, or `(v, b, i, a)` when transposed).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The record of the pair `(a, b)`. -/
def sr2bkRec (sw : Bool) (vv a nm b : ℕ) : ℕ × ℕ × ℕ × ℕ := cond sw (vv, b, nm, a) (vv, a, nm, b)

theorem sr2bk_words_length (l : List (ℕ × ℕ × ℕ × ℕ)) :
    (sr2scRecWords l).length = 4 * l.length := by
  induction l with
  | nil => simp [sr2scRecWords]
  | cons r l ih =>
    simp only [sr2scRecWords, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem sr2bk_words_append (l l' : List (ℕ × ℕ × ℕ × ℕ)) :
    sr2scRecWords (l ++ l') = sr2scRecWords l ++ sr2scRecWords l' := by
  simp [sr2scRecWords, List.flatMap_append]

theorem sr2bk_seg_snoc {μ μ' : ℕ → ℤ} {OC : ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (r : ℕ × ℕ × ℕ × ℕ) (h : Seg μ OC (sr2scRecWords l))
    (hk : ∀ a, OC ≤ a → a < OC + 4 * l.length → μ' a = μ a)
    (h0 : μ' (OC + 4 * l.length) = r.1) (h1 : μ' (OC + 4 * l.length + 1) = r.2.1)
    (h2 : μ' (OC + 4 * l.length + 2) = r.2.2.1) (h3 : μ' (OC + 4 * l.length + 3) = r.2.2.2) :
    Seg μ' OC (sr2scRecWords (l ++ [r])) := by
  rw [sr2bk_words_append, seg_append]
  refine ⟨h.congr fun i hi => ?_, ?_⟩
  · rw [sr2bk_words_length] at hi
    exact hk _ (by omega) (by omega)
  · rw [sr2bk_words_length]
    intro i hi
    simp only [sr2scRecWords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_cons, List.length_nil] at hi ⊢
    interval_cases i
    · simpa using h0
    · simpa [Nat.add_assoc] using h1
    · simpa [Nat.add_assoc] using h2
    · simpa [Nat.add_assoc] using h3

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## 1. One first-side position -/

/-- Args `[OC, sw, v, nm, a, b0, b1, OB]`, counter `8`: the record of `(a, OB[b])` at
`OC + 4 (b − b0)` for `b0 ≤ b < b1`. -/
def sr2bkInnerBody : Stmt :=
  Stmt.for 8 (v 6 -' v 5)
    (.ite (v 1 =' k 0)
      (.store (v 0 +' k 4 *' v 8) (v 2) ;; .store (v 0 +' k 4 *' v 8 +' k 1) (v 4) ;;
       .store (v 0 +' k 4 *' v 8 +' k 2) (v 3) ;;
       .store (v 0 +' k 4 *' v 8 +' k 3) (M (v 7 +' v 5 +' v 8)))
      (.store (v 0 +' k 4 *' v 8) (v 2) ;;
       .store (v 0 +' k 4 *' v 8 +' k 1) (M (v 7 +' v 5 +' v 8)) ;;
       .store (v 0 +' k 4 *' v 8 +' k 2) (v 3) ;; .store (v 0 +' k 4 *' v 8 +' k 3) (v 4)))

set_option maxHeartbeats 4000000 in
theorem sr2bkInner_meets {p : ℕ} (hp : P[p]? = some sr2bkInnerBody) {μ : ℕ → ℤ}
    {OC vv nm a b0 OB : ℕ} (sw : Bool) (lb : List ℕ)
    (hlb : ∀ t (ht : t < lb.length), μ (OB + b0 + t) = (lb[t] : ℤ))
    (hdis : OC + 4 * lb.length ≤ OB) (hOB : OB + b0 + lb.length ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw4 : (4 : ℤ) ≤ lim.word) :
    Meets lim P p d [(OC : ℤ), (if sw then 1 else 0), (vv : ℤ), (nm : ℤ), (a : ℤ), (b0 : ℤ),
        ((b0 + lb.length : ℕ) : ℤ), (OB : ℤ)] μ (60 * lb.length + 10)
      (fun _ μ' => Seg μ' OC (sr2scRecWords (lb.map fun b => sr2bkRec sw vv a nm b)) ∧
        ∀ x, (x < OC ∨ OC + 4 * lb.length ≤ x) → μ' x = μ x) := by
  refine Meets.of_body hp ?_
  set f : ℕ → ℕ × ℕ × ℕ × ℕ := fun b => sr2bkRec sw vv a nm b with hf
  set s : ℤ := if sw then 1 else 0 with hs
  let L : ℕ → List ℤ := fun j =>
    [(OC : ℤ), s, (vv : ℤ), (nm : ℤ), (a : ℤ), (b0 : ℤ), ((b0 + lb.length : ℕ) : ℤ), (OB : ℤ),
      (j : ℤ)]
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j μ' =>
    Seg μ' OC (sr2scRecWords ((lb.take j).map f)) ∧ ∀ x, (x < OC ∨ OC + 4 * j ≤ x) → μ' x = μ x
  refine Ends.forVar (fun j σ => ∃ μ', σ = ⟨frame (L j), μ'⟩ ∧ Inv j μ')
    lb.length (fun _ => 43) ⟨μ, ?_, ?_, fun _ _ => rfl⟩ ?_ ?_ ?_ (by omega) ?_
  · simp only [State.mk.injEq, and_true, update_frame_setLocal]
    simp [L, setLocal]
  · simp [sr2scRecWords, Seg]
  · rintro j σ hj - ⟨μ', rfl, hI1, hI2⟩
    have hb : μ' (OB + b0 + j) = (lb[j] : ℤ) := by
      rw [hI2 _ (Or.inr (by omega))]; exact hlb j hj
    have htake : lb.take (j + 1) = lb.take j ++ [lb[j]] := by
      rw [List.take_succ_eq_append_getElem hj]
    have hlen : ((lb.take j).map f).length = j := by simp; omega
    have hB : OC + 4 * j + 3 < lim.space := by omega
    have e0 : ((OC : ℤ) + 4 * (j : ℤ)).toNat = OC + 4 * j := by omega
    have e1 : ((OC : ℤ) + 4 * (j : ℤ) + 1).toNat = OC + 4 * j + 1 := by omega
    have e2 : ((OC : ℤ) + 4 * (j : ℤ) + 2).toNat = OC + 4 * j + 2 := by omega
    have e3 : ((OC : ℤ) + 4 * (j : ℤ) + 3).toNat = OC + 4 * j + 3 := by omega
    have eb : ((OB : ℤ) + (b0 : ℤ) + (j : ℤ)).toNat = OB + b0 + j := by omega
    have hfin : ∀ μ4 : ℕ → ℤ,
        (∀ x, (x < OC + 4 * j ∨ OC + 4 * j + 4 ≤ x) → μ4 x = μ' x) →
        μ4 (OC + 4 * j) = (f lb[j]).1 → μ4 (OC + 4 * j + 1) = (f lb[j]).2.1 →
        μ4 (OC + 4 * j + 2) = (f lb[j]).2.2.1 → μ4 (OC + 4 * j + 3) = (f lb[j]).2.2.2 →
        (∃ μ'', (⟨Function.update (frame (L j)) 8 ((j : ℤ) + 1), μ4⟩ : State) =
          ⟨frame (L (j + 1)), μ''⟩ ∧ Inv (j + 1) μ'') := by
      intro μ4 hk h0 h1 h2 h3
      refine ⟨μ4, ?_, ?_, ?_⟩
      · simp only [State.mk.injEq, and_true, update_frame_setLocal]
        simp [L, setLocal]
      · rw [htake, List.map_append, List.map_singleton]
        refine sr2bk_seg_snoc _ hI1 (fun x h1 h2 => hk x (Or.inl (by omega))) ?_ ?_ ?_ ?_ <;>
          rw [hlen] <;> assumption
      · intro x hx
        rw [hk x (by omega)]; exact hI2 x (by omega)
    refine Ends.ite 39 ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · simp only [Cond.Safe, Expr.Safe, frame, L, List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨trivial, by simp; omega⟩
    · intro hc
      have hsw0 : sw = false := by
        simp only [Cond.Holds, Expr.val, frame, L, List.getD_cons_succ, List.getD_cons_zero,
          hs] at hc
        cases sw <;> simp_all
      refine Ends.seq 7 32 ?_ (by omega)
      refine Ends.store ?_ ?_ ?_ (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero, abs_le]
        and_intros <;> first | trivial | omega
      · trivial
      · simp only [Limits.Addr, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero]; omega
      simp only [Expr.val, Op.eval, frame, L, List.getD_cons_succ, List.getD_cons_zero, e0]
      refine Ends.seq 9 23 ?_ (by omega)
      refine Ends.store ?_ ?_ ?_ (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero, abs_le]
        and_intros <;> first | trivial | omega
      · trivial
      · simp only [Limits.Addr, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero]; omega
      simp only [Expr.val, Op.eval, frame, L, List.getD_cons_succ, List.getD_cons_zero, e1]
      refine Ends.seq 9 14 ?_ (by omega)
      refine Ends.store ?_ ?_ ?_ (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero, abs_le]
        and_intros <;> first | trivial | omega
      · trivial
      · simp only [Limits.Addr, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero]; omega
      simp only [Expr.val, Op.eval, frame, L, List.getD_cons_succ, List.getD_cons_zero, e2]
      refine Ends.store ?_ ?_ ?_ (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero, abs_le]
        and_intros <;> first | trivial | omega
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero, abs_le, Limits.Addr]
        and_intros <;> first | trivial | omega
      · simp only [Limits.Addr, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero]; omega
      simp only [Expr.val, Op.eval, frame, L, List.getD_cons_succ, List.getD_cons_zero, e3]
      refine ⟨by simp [frame, L], hfin _ ?_ ?_ ?_ ?_ ?_⟩
      · intro x hx
        simp only [Function.update_apply, e0, e1, e2, e3, eb]
        split_ifs <;> first | omega | rfl
      · simp only [Function.update_apply]; split_ifs <;> first | omega | simp [hf, sr2bkRec, hsw0, hb, eb]
      · simp only [Function.update_apply]; split_ifs <;> first | omega | simp [hf, sr2bkRec, hsw0, hb, eb]
      · simp only [Function.update_apply]; split_ifs <;> first | omega | simp [hf, sr2bkRec, hsw0, hb, eb]
      · simp only [Function.update_apply]
        split_ifs <;> first | omega | simp [hf, sr2bkRec, hsw0, hb, eb]
    · intro hc
      have hsw1 : sw = true := by
        simp only [Cond.Holds, Expr.val, frame, L, List.getD_cons_succ, List.getD_cons_zero,
          hs] at hc
        cases sw <;> simp_all
      refine Ends.seq 7 32 ?_ (by omega)
      refine Ends.store ?_ ?_ ?_ (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero, abs_le]
        and_intros <;> first | trivial | omega
      · trivial
      · simp only [Limits.Addr, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero]; omega
      simp only [Expr.val, Op.eval, frame, L, List.getD_cons_succ, List.getD_cons_zero, e0]
      refine Ends.seq 14 18 ?_ (by omega)
      refine Ends.store ?_ ?_ ?_ (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero, abs_le]
        and_intros <;> first | trivial | omega
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero, abs_le, Limits.Addr]
        and_intros <;> first | trivial | omega
      · simp only [Limits.Addr, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero]; omega
      simp only [Expr.val, Op.eval, frame, L, List.getD_cons_succ, List.getD_cons_zero, e1, eb]
      refine Ends.seq 9 9 ?_ (by omega)
      refine Ends.store ?_ ?_ ?_ (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero, abs_le]
        and_intros <;> first | trivial | omega
      · trivial
      · simp only [Limits.Addr, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero]; omega
      simp only [Expr.val, Op.eval, frame, L, List.getD_cons_succ, List.getD_cons_zero, e2]
      refine Ends.store ?_ ?_ ?_ (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero, abs_le]
        and_intros <;> first | trivial | omega
      · trivial
      · simp only [Limits.Addr, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero]; omega
      simp only [Expr.val, Op.eval, frame, L, List.getD_cons_succ, List.getD_cons_zero, e3]
      have hne0 : ¬ (OB + b0 + j = OC + 4 * j) := by omega
      refine ⟨by simp [frame, L], hfin _ ?_ ?_ ?_ ?_ ?_⟩
      · intro x hx
        simp only [Function.update_apply, e0, e1, e2, e3, eb]
        split_ifs <;> first | omega | rfl
      · simp only [Function.update_apply]; split_ifs <;> first | omega | simp [hf, sr2bkRec, hsw1, hb, eb]
      · simp only [Function.update_apply]; split_ifs <;> first | omega | simp [hf, sr2bkRec, hsw1, hb, eb]
      · simp only [Function.update_apply]; split_ifs <;> first | omega | simp [hf, sr2bkRec, hsw1, hb, eb]
      · simp only [Function.update_apply]; split_ifs <;> first | omega | simp [hf, sr2bkRec, hsw1, hb, eb]
  · rintro σ - ⟨μ', rfl, hI1, hI2⟩
    rw [List.take_length] at hI1
    exact ⟨hI1, fun x hx => hI2 x hx⟩
  · rintro j σ hj - ⟨μ', rfl, -⟩
    simp only [Expr.Safe, Expr.val, Op.eval, frame, L, List.getD_cons_succ, List.getD_cons_zero,
      abs_le]
    refine ⟨⟨trivial, trivial, by push_cast; omega, by push_cast; omega⟩, by push_cast; omega⟩
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]; omega

/-! ## 2. All first-side positions -/

theorem sr2bk_flatMap_length (la lb : List ℕ) (h : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) :
    (la.flatMap fun a => lb.map (h a)).length = la.length * lb.length := by
  induction la with
  | nil => simp
  | cons a la ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
    ring

/-- Args `[OC, sw, v, nm, a0, a1, b0, b1, OA, OB]`, counter `10`, junk `11`: for
`a0 ≤ a < a1`, the records of `OA[a]` at `OC + 4 (a − a0)(b1 − b0)`. -/
def sr2bkOuterBody (iIn : ℕ) : Stmt :=
  Stmt.for 10 (v 5 -' v 4)
    (.call iIn [v 0 +' k 4 *' (v 10 *' (v 7 -' v 6)), v 1, v 2, v 3, M (v 8 +' v 4 +' v 10), v 6,
      v 7, v 9] 11)

set_option maxHeartbeats 4000000 in
theorem sr2bkOuter_meets {p iIn : ℕ} (hp : P[p]? = some (sr2bkOuterBody iIn))
    (hin : P[iIn]? = some sr2bkInnerBody) {μ : ℕ → ℤ}
    {OC vv nm a0 b0 OA OB : ℕ} (sw : Bool) (la lb : List ℕ)
    (hla : ∀ t (ht : t < la.length), μ (OA + a0 + t) = (la[t] : ℤ))
    (hlb : ∀ t (ht : t < lb.length), μ (OB + b0 + t) = (lb[t] : ℤ))
    (hdA : OC + 4 * (la.length * lb.length) ≤ OA) (hdB : OC + 4 * (la.length * lb.length) ≤ OB)
    (hOA : OA + a0 + la.length ≤ lim.space) (hOB : OB + b0 + lb.length ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw4 : (4 : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P p d [(OC : ℤ), (if sw then 1 else 0), (vv : ℤ), (nm : ℤ), (a0 : ℤ),
        ((a0 + la.length : ℕ) : ℤ), (b0 : ℤ), ((b0 + lb.length : ℕ) : ℤ), (OA : ℤ), (OB : ℤ)] μ
      (50 * la.length + 60 * (la.length * lb.length) + 10)
      (fun _ μ' => Seg μ' OC (sr2scRecWords (la.flatMap fun a =>
          lb.map fun b => sr2bkRec sw vv a nm b)) ∧
        ∀ x, (x < OC ∨ OC + 4 * (la.length * lb.length) ≤ x) → μ' x = μ x) := by
  refine Meets.of_body hp ?_
  set g : ℕ → List (ℕ × ℕ × ℕ × ℕ) := fun a => lb.map fun b => sr2bkRec sw vv a nm b with hg
  set nb := lb.length with hnb
  set s : ℤ := if sw then 1 else 0 with hs
  let L : ℕ → ℤ → List ℤ := fun j z =>
    [(OC : ℤ), s, (vv : ℤ), (nm : ℤ), (a0 : ℤ), ((a0 + la.length : ℕ) : ℤ), (b0 : ℤ),
      ((b0 + nb : ℕ) : ℤ), (OA : ℤ), (OB : ℤ), (j : ℤ), z]
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j μ' =>
    Seg μ' OC (sr2scRecWords ((la.take j).flatMap g)) ∧
      ∀ x, (x < OC ∨ OC + 4 * (j * nb) ≤ x) → μ' x = μ x
  have hglen : ∀ l : List ℕ, (l.flatMap g).length = l.length * nb := fun l =>
    sr2bk_flatMap_length l lb _
  refine Ends.forVar (fun j σ => ∃ μ' z, σ = ⟨frame (L j z), μ'⟩ ∧ Inv j μ')
    la.length (fun _ => 23 + (60 * nb + 10)) ⟨μ, 0, ?_, ?_, fun _ _ => rfl⟩ ?_ ?_ ?_
    (by omega) ?_
  · simp only [State.mk.injEq, and_true]
    funext y
    simp only [Function.update_apply, frame, L]
    rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | y <;> simp
  · simp [sr2scRecWords, Seg]
  · rintro j σ hj - ⟨μ', z, rfl, hI1, hI2⟩
    have hjn : (j + 1) * nb ≤ la.length * nb := Nat.mul_le_mul_right _ (by omega)
    have hjn' : (j + 1) * nb = j * nb + nb := by ring
    have ha : μ' (OA + a0 + j) = (la[j] : ℤ) := by
      rw [hI2 _ (Or.inr (by omega))]; exact hla j hj
    have hInner := sr2bkInner_meets (lim := lim) (d := d + 1) (μ := μ') (OC := OC + 4 * (j * nb))
      (vv := vv) (nm := nm) (a := la[j]) (b0 := b0) (OB := OB) hin sw lb
      (fun t ht => by rw [hI2 _ (Or.inr (by omega))]; exact hlb t ht) (by omega) hOB hsw hw4
    have htake : la.take (j + 1) = la.take j ++ [la[j]] := by
      rw [List.take_succ_eq_append_getElem hj]
    have hlj : ((la.take j).flatMap g).length = j * nb := by
      rw [hglen, List.length_take, Nat.min_eq_left (by omega)]
    refine Ends.callTo hInner ?_ ?_ hd (by simp [Expr.cost]; omega)
    · rintro r μ'' ⟨hW1, hW2⟩
      refine ⟨by simp [frame, setLocal, L], μ'', r, ?_, ?_, ?_⟩
      · rw [update_frame_setLocal]; simp [setLocal, L]
      · rw [htake, List.flatMap_append, sr2bk_words_append, seg_append]
        refine ⟨hI1.congr fun i hi => ?_, ?_⟩
        · rw [sr2bk_words_length, hlj] at hi
          exact hW2 _ (Or.inl (by omega))
        · rw [sr2bk_words_length, hlj]
          simpa [hg] using hW1
      · intro x hx
        rw [hW2 x (by omega)]; exact hI2 x (by omega)
    · have hjz : ((j : ℤ) * (((b0 + nb : ℕ) : ℤ) - (b0 : ℤ))) = ((j * nb : ℕ) : ℤ) := by
        push_cast; ring
      have e1 : ((OA : ℤ) + (a0 : ℤ) + (j : ℤ)).toNat = OA + a0 + j := by omega
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        List.map_cons, List.map_nil, Expr.Safe, Expr.val, Op.eval, frame, L,
        List.getD_cons_succ, List.getD_cons_zero, Limits.Addr, abs_le, hjz, e1, ha]
      refine ⟨?_, ?_⟩
      · and_intros <;> first | trivial | (push_cast; omega)
      · simp only [List.cons.injEq, and_true]
        refine ⟨by push_cast; ring, ?_⟩
        simp [hs, hnb]
  · rintro σ - ⟨μ', z, rfl, hI1, hI2⟩
    rw [List.take_length] at hI1
    exact ⟨hI1, fun x hx => hI2 x hx⟩
  · rintro j σ hj - ⟨μ', z, rfl, -⟩
    simp only [Expr.Safe, Expr.val, Op.eval, frame, L, List.getD_cons_succ, List.getD_cons_zero,
      abs_le]
    refine ⟨⟨trivial, trivial, by push_cast; omega, by push_cast; omega⟩, by push_cast; omega⟩
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    ring_nf; omega

end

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
# Map back, one kid solution (`ModSr2StepCorrBackSol`)

`sr2bkSolBody`: read the solution `(v, i, d, j, l)` at `SB`, look up its first-side position in the
direct-address table `TA` (key `TA + v·S + i·Q + d`), find its second-side position in the sorted
cell `(v, j)` (power-of-two search), and write the records of the two inverse lists at
`OUT + 4 cnt`. Returns `cnt + #records`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- Args `[cnt, SB, sw, S, n2, Q, TA, LV, LOFF, POW, w', GA, OA, GB, OB, OUT]`. -/
def sr2bkSolBody (iF iO : ℕ) : Stmt :=
  .set 16 (M (v 1)) ;; .set 17 (M (v 1 +' k 1)) ;; .set 18 (M (v 1 +' k 2)) ;;
  .set 19 (M (v 1 +' k 3)) ;; .set 20 (M (v 1 +' k 4)) ;;
  .set 21 (M (v 6 +' v 16 *' v 3 +' v 17 *' v 5 +' v 18)) ;;
  .set 22 (M (v 8 +' v 16 *' v 4 +' v 19)) ;; .set 23 (M (v 8 +' v 16 *' v 4 +' v 19 +' k 1)) ;;
  .call iF [v 7, v 22, v 23, v 20, v 9, v 10] 24 ;;
  .set 25 (M (v 11 +' v 21)) ;; .set 26 (M (v 11 +' v 21 +' k 1)) ;;
  .set 27 (M (v 13 +' v 24)) ;; .set 28 (M (v 13 +' v 24 +' k 1)) ;;
  .ite (v 2 =' k 0) (.set 29 (v 19)) (.set 29 (v 17)) ;;
  .ite (v 27 <' v 28)
    (.call iO [v 15 +' k 4 *' v 0, v 2, v 16, v 29, v 25, v 26, v 27, v 28, v 12, v 14] 30 ;;
     .set 0 (v 0 +' (v 26 -' v 25) *' (v 28 -' v 27)))
    .skip

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem sr2bkSol_meets {p iF iO iIn : ℕ} (hp : P[p]? = some (sr2bkSolBody iF iO))
    (hF : P[iF]? = some sr2bkFindBody) (hO : P[iO]? = some (sr2bkOuterBody iIn))
    (hIn : P[iIn]? = some sr2bkInnerBody) {μ : ℕ → ℤ}
    {cnt SB S n2 Q TA LV LOFF POW w' GA OA GB OB OUT : ℕ} (sw : Bool)
    {vv i dd j l pA pB lo hi gA0 gB0 : ℕ} (la lb : List ℕ)
    (hs0 : μ SB = vv) (hs1 : μ (SB + 1) = i) (hs2 : μ (SB + 2) = dd) (hs3 : μ (SB + 3) = j)
    (hs4 : μ (SB + 4) = l)
    (htab : μ (TA + vv * S + i * Q + dd) = pA)
    (hlo : μ (LOFF + vv * n2 + j) = lo) (hhi : μ (LOFF + vv * n2 + j + 1) = hi)
    (hPOW : ∀ b ≤ w', μ (POW + b) = ((2 ^ b : ℕ) : ℤ)) (hpB1 : lo ≤ pB) (hpB2 : pB < hi)
    (hlen : hi - lo ≤ 2 ^ w')
    (hsort : ∀ q1 q2, lo ≤ q1 → q1 < q2 → q2 < hi → μ (LV + q1) < μ (LV + q2))
    (hval : μ (LV + pB) = (l : ℤ))
    (hGA0 : μ (GA + pA) = gA0) (hGA1 : μ (GA + pA + 1) = ((gA0 + la.length : ℕ) : ℤ))
    (hla : ∀ t (ht : t < la.length), μ (OA + gA0 + t) = (la[t] : ℤ))
    (hGB0 : μ (GB + pB) = gB0) (hGB1 : μ (GB + pB + 1) = ((gB0 + lb.length : ℕ) : ℤ))
    (hlb : ∀ t (ht : t < lb.length), μ (OB + gB0 + t) = (lb[t] : ℤ))
    (hdA : OUT + 4 * cnt + 4 * (la.length * lb.length) ≤ OA)
    (hdB : OUT + 4 * cnt + 4 * (la.length * lb.length) ≤ OB)
    (hSB : SB + 4 < lim.space) (hTA : TA + vv * S + i * Q + dd < lim.space)
    (hLO : LOFF + vv * n2 + j + 1 < lim.space) (hGA : GA + pA + 1 < lim.space)
    (hGB : GB + pB + 1 < lim.space) (hOA : OA + gA0 + la.length ≤ lim.space)
    (hOB : OB + gB0 + lb.length ≤ lim.space) (hLV : LV + hi + 2 ^ w' ≤ lim.space)
    (hPS : POW + w' < lim.space)
    (hword : ((hi + 2 ^ w' + l + 1 : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw4 : (4 : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(cnt : ℤ), (SB : ℤ), (if sw then 1 else 0), (S : ℤ), (n2 : ℤ), (Q : ℤ),
        (TA : ℤ), (LV : ℤ), (LOFF : ℤ), (POW : ℤ), (w' : ℤ), (GA : ℤ), (OA : ℤ), (GB : ℤ),
        (OB : ℤ), (OUT : ℤ)] μ
      (40 * w' + 200 + 110 * (la.length * lb.length))
      (fun r μ' => r = ((cnt + la.length * lb.length : ℕ) : ℤ) ∧
        Seg μ' (OUT + 4 * cnt) (sr2scRecWords (la.flatMap fun a =>
          lb.map fun b => sr2bkRec sw vv a (cond sw i j) b)) ∧
        ∀ x, (x < OUT + 4 * cnt ∨ OUT + 4 * cnt + 4 * (la.length * lb.length) ≤ x) →
          μ' x = μ x) := by
  refine Meets.of_body hp ?_
  unfold sr2bkSolBody
  have m1 : μ ((SB : ℤ) + 1).toNat = (i : ℤ) := by
    rw [show ((SB : ℤ) + 1).toNat = SB + 1 by omega]; exact hs1
  have m2 : μ ((SB : ℤ) + 2).toNat = (dd : ℤ) := by
    rw [show ((SB : ℤ) + 2).toNat = SB + 2 by omega]; exact hs2
  have m3 : μ ((SB : ℤ) + 3).toNat = (j : ℤ) := by
    rw [show ((SB : ℤ) + 3).toNat = SB + 3 by omega]; exact hs3
  have m4 : μ ((SB : ℤ) + 4).toNat = (l : ℤ) := by
    rw [show ((SB : ℤ) + 4).toNat = SB + 4 by omega]; exact hs4
  have hmS : vv * S ≤ TA + vv * S + i * Q + dd := by omega
  have hmQ : i * Q ≤ TA + vv * S + i * Q + dd := by omega
  have hm2 : vv * n2 ≤ LOFF + vv * n2 + j + 1 := by omega
  have mt : μ ((TA : ℤ) + (vv : ℤ) * (S : ℤ) + (i : ℤ) * (Q : ℤ) + (dd : ℤ)).toNat = (pA : ℤ) := by
    rw [show ((TA : ℤ) + (vv : ℤ) * (S : ℤ) + (i : ℤ) * (Q : ℤ) + (dd : ℤ)) =
      ((TA + vv * S + i * Q + dd : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; exact htab
  have ml : μ ((LOFF : ℤ) + (vv : ℤ) * (n2 : ℤ) + (j : ℤ)).toNat = (lo : ℤ) := by
    rw [show ((LOFF : ℤ) + (vv : ℤ) * (n2 : ℤ) + (j : ℤ)) = ((LOFF + vv * n2 + j : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]; exact hlo
  have mh : μ ((LOFF : ℤ) + (vv : ℤ) * (n2 : ℤ) + (j : ℤ) + 1).toNat = (hi : ℤ) := by
    rw [show ((LOFF : ℤ) + (vv : ℤ) * (n2 : ℤ) + (j : ℤ) + 1) =
      ((LOFF + vv * n2 + j + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; exact hhi
  have hzS : ((vv : ℤ) * (S : ℤ)) = ((vv * S : ℕ) : ℤ) := by push_cast; ring
  have hzQ : ((i : ℤ) * (Q : ℤ)) = ((i * Q : ℕ) : ℤ) := by push_cast; ring
  have hz2 : ((vv : ℤ) * (n2 : ℤ)) = ((vv * n2 : ℕ) : ℤ) := by push_cast; ring
  light_head
  refine Ends.setToThen (vv : ℤ) ?_ ?_ ?_
  rotate_left
  · light_side [hs0]
  · light_time
  light_set (i : ℤ) using m1
  light_set (dd : ℤ) using m2
  light_set (j : ℤ) using m3
  light_set (l : ℤ) using m4
  have hTAz : (TA : ℤ) + (vv : ℤ) * (S : ℤ) + (i : ℤ) * (Q : ℤ) + (dd : ℤ) < lim.space := by
    rw [hzS, hzQ]; push_cast [← hzS]; exact_mod_cast hTA
  have hp1 : 0 ≤ (vv : ℤ) * (S : ℤ) := by positivity
  have hp2 : 0 ≤ (i : ℤ) * (Q : ℤ) := by positivity
  have hp3 : 0 ≤ (vv : ℤ) * (n2 : ℤ) := by positivity
  have hLOz : (LOFF : ℤ) + (vv : ℤ) * (n2 : ℤ) + (j : ℤ) + 1 < lim.space := by
    have : ((LOFF + vv * n2 + j + 1 : ℕ) : ℤ) < lim.space := by exact_mod_cast hLO
    push_cast at this; exact this
  light_set (pA : ℤ) using mt
  light_set (lo : ℤ) using ml
  light_set (hi : ℤ) using mh
  light_call (sr2bkFind_meets (lim := lim) (d := d + 1) (μ := μ) (LV := LV) (lo := lo) (hi := hi)
    (l := l) (POW := POW) (w' := w') (ps := pB) hF hPOW hpB1 hpB2 hlen hsort hval hword
    (by omega) hPS hsw) with r μ2 ⟨rfl, hμ2⟩
  subst μ2
  have mg0 : μ ((GA : ℤ) + (pA : ℤ)).toNat = (gA0 : ℤ) := by
    rw [show ((GA : ℤ) + (pA : ℤ)).toNat = GA + pA by omega]; exact hGA0
  have mg1 : μ ((GA : ℤ) + (pA : ℤ) + 1).toNat = ((gA0 + la.length : ℕ) : ℤ) := by
    rw [show ((GA : ℤ) + (pA : ℤ) + 1).toNat = GA + pA + 1 by omega]; exact hGA1
  have mb0 : μ ((GB : ℤ) + (pB : ℤ)).toNat = (gB0 : ℤ) := by
    rw [show ((GB : ℤ) + (pB : ℤ)).toNat = GB + pB by omega]; exact hGB0
  have mb1 : μ ((GB : ℤ) + (pB : ℤ) + 1).toNat = ((gB0 + lb.length : ℕ) : ℤ) := by
    rw [show ((GB : ℤ) + (pB : ℤ) + 1).toNat = GB + pB + 1 by omega]; exact hGB1
  light_set (gA0 : ℤ) using mg0
  light_set ((gA0 + la.length : ℕ) : ℤ) using mg1
  light_set (gB0 : ℤ) using mb0
  light_set ((gB0 + lb.length : ℕ) : ℤ) using mb1
  have hprod : (cnt : ℤ) + (la.length : ℤ) * (lb.length : ℤ) ≤ lim.space := by
    have : cnt + la.length * lb.length ≤ lim.space := by omega
    exact_mod_cast this
  have hp4 : 0 ≤ (la.length : ℤ) * (lb.length : ℤ) := by positivity
  light_if c1 c2 : (sw = false)
  all_goals first
    | (light_set ((cond sw i j : ℕ) : ℤ) using c1)
    | (light_set ((cond sw i j : ℕ) : ℤ) using c2)
  all_goals
    light_if c3 c4 : (0 < lb.length)
    · have hna : la.length ≤ la.length * lb.length := Nat.le_mul_of_pos_right _ c3
      light_head
      refine Ends.callToThen (sr2bkOuter_meets (lim := lim) (d := d + 1) (μ := μ)
        (OC := OUT + 4 * cnt)
        (vv := vv) (nm := cond sw i j) (a0 := gA0) (b0 := gB0) (OA := OA) (OB := OB) hO hIn sw
        la lb hla hlb (by omega) (by omega) hOA hOB hsw hw4 (by omega)) ?_ ?_ ?_ ?_
      rotate_left
      · light_side
      · omega
      · light_time
      rintro r μ3 ⟨hW1, hW2⟩
      light_set ((cnt + la.length * lb.length : ℕ) : ℤ)
      exact ⟨by simp [frame, setLocal], hW1, hW2⟩
    · light_skip
      have hlb0 : lb = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hlb0
      refine ⟨by simp [frame, setLocal], ?_, fun x _ => rfl⟩
      simp [sr2scRecWords, Seg]

end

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
# Map back, the loop over the kid solutions (`ModSr2StepCorrBackLoop`)

`sr2bkLoop_ends`: the loop `for t < nSols: cnt := sol(cnt, SOLS + 5 t, …)` of procedure `0`
(`ModSr2StepCorrBack`), with every fact it reads given per solution `t` (positions, cells,
inverse lists). It writes the records `(List.range nSols).flatMap (sr2bkRT …)` at `OUT`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The records of the `t`-th kid solution. -/
def sr2bkRT (sw : Bool) (sv si sj : ℕ → ℕ) (la lb : ℕ → List ℕ) (t : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  (la t).flatMap fun a => (lb t).map fun b => sr2bkRec sw (sv t) a (cond sw (si t) (sj t)) b

theorem sr2bk_range_fm_succ {α : Type} (f : ℕ → List α) (n : ℕ) :
    (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
  rw [List.range_succ, List.flatMap_append]; simp

theorem sr2bk_range_fm_mono {α : Type} (f : ℕ → List α) {j n : ℕ} (h : j ≤ n) :
    ((List.range j).flatMap f).length ≤ ((List.range n).flatMap f).length := by
  induction n with
  | zero => obtain rfl : j = 0 := by omega
            exact le_rfl
  | succ n ih =>
    rcases Nat.lt_or_ge j (n + 1) with h' | h'
    · rw [sr2bk_range_fm_succ, List.length_append]; have := ih (by omega); omega
    · obtain rfl : j = n + 1 := by omega
      exact le_rfl

theorem sr2bk_range_fm_sum {α : Type} (f : ℕ → List α) (n : ℕ) :
    ∑ j ∈ Finset.range n, (f j).length = ((List.range n).flatMap f).length := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, sr2bk_range_fm_succ, List.length_append]

theorem sr2bk_RT_length (sw : Bool) (sv si sj : ℕ → ℕ) (la lb : ℕ → List ℕ) (t : ℕ) :
    (sr2bkRT sw sv si sj la lb t).length = (la t).length * (lb t).length :=
  sr2bk_flatMap_length _ _ _

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- The frame of the loop: args `[H, w', sw, KB, SOLS, nS, POW, OUT, SCR]`, then
`cR, n1, n2, Q, (table result), cnt, t`. -/
def sr2bkLF (H w' : ℕ) (s : ℤ) (KB SOLS nS POW OUT SCR cR n1 n2 : ℕ) (z : ℤ) (c j : ℕ) :
    List ℤ :=
  [(H : ℤ), (w' : ℤ), s, (KB : ℤ), (SOLS : ℤ), (nS : ℤ), (POW : ℤ), (OUT : ℤ), (SCR : ℤ),
    (cR : ℤ), (n1 : ℤ), (n2 : ℤ), ((2 ^ w' : ℕ) : ℤ), z, (c : ℤ), (j : ℤ)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem sr2bkLoop_ends {iS iF iO iIn : ℕ} (hS : P[iS]? = some (sr2bkSolBody iF iO))
    (hF : P[iF]? = some sr2bkFindBody) (hO : P[iO]? = some (sr2bkOuterBody iIn))
    (hIn : P[iIn]? = some sr2bkInnerBody) {μ : ℕ → ℤ}
    {H w' KB SOLS nS POW OUT SCR cR n1 n2 LV LOFF GA OA GB OB : ℕ} (sw : Bool) (z : ℤ)
    (sv si sd sj sl pA pB lo hi gA0 gB0 : ℕ → ℕ) (la lb : ℕ → List ℕ)
    (l : List ℤ)
    (hl : frame l = frame [(H : ℤ), (w' : ℤ), (if sw then 1 else 0), (KB : ℤ), (SOLS : ℤ),
      (nS : ℤ), (POW : ℤ), (OUT : ℤ), (SCR : ℤ), (cR : ℤ), (n1 : ℤ), (n2 : ℤ),
      ((2 ^ w' : ℕ) : ℤ), z, (0 : ℤ)])
    -- the kid header
    (hk5 : μ (KB + 5) = LV) (hk4 : μ (KB + 4) = LOFF) (hk6 : μ (KB + 6) = GA)
    (hk7 : μ (KB + 7) = OA) (hk8 : μ (KB + 8) = GB) (hk9 : μ (KB + 9) = OB)
    -- per solution
    (hs0 : ∀ t < nS, μ (SOLS + 5 * t) = sv t) (hs1 : ∀ t < nS, μ (SOLS + 5 * t + 1) = si t)
    (hs2 : ∀ t < nS, μ (SOLS + 5 * t + 2) = sd t) (hs3 : ∀ t < nS, μ (SOLS + 5 * t + 3) = sj t)
    (hs4 : ∀ t < nS, μ (SOLS + 5 * t + 4) = sl t)
    (htab : ∀ t < nS, μ (SCR + sv t * (n1 * 2 ^ w') + si t * 2 ^ w' + sd t) = pA t)
    (hlo : ∀ t < nS, μ (LOFF + sv t * n2 + sj t) = lo t)
    (hhi : ∀ t < nS, μ (LOFF + sv t * n2 + sj t + 1) = hi t)
    (hPOW : ∀ b ≤ w', μ (POW + b) = ((2 ^ b : ℕ) : ℤ))
    (hpB1 : ∀ t < nS, lo t ≤ pB t) (hpB2 : ∀ t < nS, pB t < hi t)
    (hlen : ∀ t < nS, hi t - lo t ≤ 2 ^ w')
    (hsort : ∀ t < nS, ∀ q1 q2, lo t ≤ q1 → q1 < q2 → q2 < hi t → μ (LV + q1) < μ (LV + q2))
    (hval : ∀ t < nS, μ (LV + pB t) = (sl t : ℤ))
    (hGA0 : ∀ t < nS, μ (GA + pA t) = gA0 t)
    (hGA1 : ∀ t < nS, μ (GA + pA t + 1) = ((gA0 t + (la t).length : ℕ) : ℤ))
    (hla : ∀ t < nS, ∀ u (hu : u < (la t).length), μ (OA + gA0 t + u) = ((la t)[u] : ℤ))
    (hGB0 : ∀ t < nS, μ (GB + pB t) = gB0 t)
    (hGB1 : ∀ t < nS, μ (GB + pB t + 1) = ((gB0 t + (lb t).length : ℕ) : ℤ))
    (hlb : ∀ t < nS, ∀ u (hu : u < (lb t).length), μ (OB + gB0 t + u) = ((lb t)[u] : ℤ))
    -- the records are written below everything that is read
    (hB : OUT + 4 * ((List.range nS).flatMap (sr2bkRT sw sv si sj la lb)).length ≤ KB)
    (hKS : KB ≤ SOLS) (hKL : KB ≤ LOFF) (hKV : KB ≤ LV) (hKP : KB ≤ POW) (hKGA : KB ≤ GA)
    (hKOA : KB ≤ OA) (hKGB : KB ≤ GB) (hKOB : KB ≤ OB) (hKT : KB ≤ SCR)
    -- space
    (hSB : SOLS + 5 * nS ≤ lim.space) (hK9 : KB + 9 < lim.space)
    (hTA : ∀ t < nS, SCR + sv t * (n1 * 2 ^ w') + si t * 2 ^ w' + sd t < lim.space)
    (hn1Q : n1 * 2 ^ w' ≤ lim.space)
    (hLO : ∀ t < nS, LOFF + sv t * n2 + sj t + 1 < lim.space)
    (hGA : ∀ t < nS, GA + pA t + 1 < lim.space) (hGB : ∀ t < nS, GB + pB t + 1 < lim.space)
    (hOA : ∀ t < nS, OA + gA0 t + (la t).length ≤ lim.space)
    (hOB : ∀ t < nS, OB + gB0 t + (lb t).length ≤ lim.space)
    (hLV : ∀ t < nS, LV + hi t + 2 ^ w' ≤ lim.space) (hPS : POW + w' < lim.space)
    (hword : ∀ t < nS, ((hi t + 2 ^ w' + sl t + 1 : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : (100 : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Ends lim P d (Stmt.for 15 (v 5) (.call iS [v 14, v 4 +' k 5 *' v 15, v 2, v 10 *' v 12, v 11,
        v 12, v 8, M (v 3 +' k 5), M (v 3 +' k 4), v 6, v 1, M (v 3 +' k 6), M (v 3 +' k 7),
        M (v 3 +' k 8), M (v 3 +' k 9), v 7] 14)) ⟨frame l, μ⟩
      (nS * (40 * w' + 400) + 110 * ((List.range nS).flatMap (sr2bkRT sw sv si sj la lb)).length
        + 10)
      (fun σ' => ∃ μ', σ' = ⟨frame (sr2bkLF H w' (if sw then 1 else 0) KB SOLS nS POW OUT SCR
          cR n1 n2 z ((List.range nS).flatMap (sr2bkRT sw sv si sj la lb)).length nS), μ'⟩ ∧
        Seg μ' OUT (sr2scRecWords ((List.range nS).flatMap (sr2bkRT sw sv si sj la lb))) ∧
        ∀ a < OUT, μ' a = μ a) := by
  set RT := sr2bkRT sw sv si sj la lb with hRT
  set s : ℤ := if sw then 1 else 0 with hs
  let cF : ℕ → ℕ := fun j => ((List.range j).flatMap RT).length
  have hcF : ∀ j ≤ nS, cF j ≤ cF nS := fun j hj => sr2bk_range_fm_mono RT hj
  have hcFn : cF nS = ((List.range nS).flatMap RT).length := rfl
  have hcF1 : ∀ j, cF (j + 1) = cF j + (la j).length * (lb j).length := fun j => by
    simp only [cF]; rw [sr2bk_range_fm_succ, List.length_append, hRT, sr2bk_RT_length]
  let Lf : ℕ → ℕ → List ℤ := fun c j => sr2bkLF H w' s KB SOLS nS POW OUT SCR cR n1 n2 z c j
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j μ' =>
    Seg μ' OUT (sr2scRecWords ((List.range j).flatMap RT)) ∧
      ∀ x, (x < OUT ∨ OUT + 4 * cF j ≤ x) → μ' x = μ x
  refine Ends.forVar (fun j σ => ∃ μ', σ = ⟨frame (Lf (cF j) j), μ'⟩ ∧ Inv j μ')
    nS (fun j => 40 * w' + 390 + 110 * ((la j).length * (lb j).length))
    ⟨μ, ?_, ?_, fun _ _ => rfl⟩ ?_ ?_ ?_ (by push_cast; omega) ?_
  · simp only [State.mk.injEq, and_true]
    rw [hl]
    funext y
    simp only [Function.update_apply, frame, Lf, sr2bkLF, cF]
    rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | y <;> simp
  · simp [sr2scRecWords, Seg]
  · rintro j σ hj - ⟨μ', rfl, hI1, hI2⟩
    have hj1 := hcF (j + 1) hj
    rw [hcF1] at hj1
    have hjn := hcF j hj.le
    have hrd : ∀ a, KB ≤ a → μ' a = μ a := fun a ha => hI2 a (Or.inr (by omega))
    have hSol := sr2bkSol_meets (lim := lim) (d := d + 1) (μ := μ') (cnt := cF j)
      (SB := SOLS + 5 * j) (S := n1 * 2 ^ w') (n2 := n2) (Q := 2 ^ w') (TA := SCR) (LV := LV)
      (LOFF := LOFF) (POW := POW) (w' := w') (GA := GA) (OA := OA) (GB := GB) (OB := OB)
      (OUT := OUT) (vv := sv j) (i := si j) (dd := sd j) (j := sj j) (l := sl j) (pA := pA j)
      (pB := pB j) (lo := lo j) (hi := hi j) (gA0 := gA0 j) (gB0 := gB0 j)
      hS hF hO hIn sw (la j) (lb j)
      (by rw [hrd _ (by omega)]; exact hs0 j hj) (by rw [hrd _ (by omega)]; exact hs1 j hj)
      (by rw [hrd _ (by omega)]; exact hs2 j hj) (by rw [hrd _ (by omega)]; exact hs3 j hj)
      (by rw [hrd _ (by omega)]; exact hs4 j hj) (by rw [hrd _ (by omega)]; exact htab j hj)
      (by rw [hrd _ (by omega)]; exact hlo j hj) (by rw [hrd _ (by omega)]; exact hhi j hj)
      (fun b hb => by rw [hrd _ (by omega)]; exact hPOW b hb) (hpB1 j hj) (hpB2 j hj)
      (hlen j hj)
      (fun q1 q2 h1 h2 h3 => by
        rw [hrd _ (by omega), hrd _ (by omega)]; exact hsort j hj q1 q2 h1 h2 h3)
      (by rw [hrd _ (by omega)]; exact hval j hj)
      (by rw [hrd _ (by omega)]; exact hGA0 j hj) (by rw [hrd _ (by omega)]; exact hGA1 j hj)
      (fun u hu => by rw [hrd _ (by omega)]; exact hla j hj u hu)
      (by rw [hrd _ (by omega)]; exact hGB0 j hj) (by rw [hrd _ (by omega)]; exact hGB1 j hj)
      (fun u hu => by rw [hrd _ (by omega)]; exact hlb j hj u hu)
      (by omega) (by omega) (by omega) (hTA j hj) (hLO j hj) (hGA j hj) (hGB j hj) (hOA j hj)
      (hOB j hj) (hLV j hj) hPS (hword j hj) hsw (by omega) (by omega)
    refine Ends.callTo hSol ?_ ?_ (by omega) (by simp [Expr.cost]; omega)
    · rintro r μ'' ⟨hr, hW1, hW2⟩
      refine ⟨by simp [frame, setLocal, Lf, sr2bkLF], μ'', ?_, ?_, ?_⟩
      · rw [update_frame_setLocal]
        simp only [Lf, sr2bkLF, setLocal, hr, hcF1]
        push_cast; rfl
      · simp only [cF] at hW1 hW2 ⊢
        rw [sr2bk_range_fm_succ, sr2bk_words_append, seg_append]
        refine ⟨hI1.congr fun i hi => ?_, ?_⟩
        · rw [sr2bk_words_length] at hi
          exact hW2 _ (Or.inl (by omega))
        · rw [sr2bk_words_length]
          simpa [hRT, sr2bkRT] using hW1
      · intro x hx
        rw [hcF1] at hx
        rw [hW2 x (by omega)]; exact hI2 x (by omega)
    · have e5 : ((KB : ℤ) + ((5 : ℕ) : ℤ)).toNat = KB + 5 := by omega
      have e4 : ((KB : ℤ) + ((4 : ℕ) : ℤ)).toNat = KB + 4 := by omega
      have e6 : ((KB : ℤ) + ((6 : ℕ) : ℤ)).toNat = KB + 6 := by omega
      have e7 : ((KB : ℤ) + ((7 : ℕ) : ℤ)).toNat = KB + 7 := by omega
      have e8 : ((KB : ℤ) + ((8 : ℕ) : ℤ)).toNat = KB + 8 := by omega
      have e9 : ((KB : ℤ) + ((9 : ℕ) : ℤ)).toNat = KB + 9 := by omega
      have m5 := hrd (KB + 5) (by omega)
      have m4 := hrd (KB + 4) (by omega)
      have m6 := hrd (KB + 6) (by omega)
      have m7 := hrd (KB + 7) (by omega)
      have m8 := hrd (KB + 8) (by omega)
      have m9 := hrd (KB + 9) (by omega)
      have hjz : (SOLS : ℤ) + ((5 : ℕ) : ℤ) * (j : ℤ) = ((SOLS + 5 * j : ℕ) : ℤ) := by push_cast; ring
      have hqz : (n1 : ℤ) * ((2 ^ w' : ℕ) : ℤ) = ((n1 * 2 ^ w' : ℕ) : ℤ) := by push_cast; ring
      have hjS : 5 * j + 4 < lim.space := by omega
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        List.map_cons, List.map_nil, Expr.Safe, Expr.val, Op.eval, frame, Lf, sr2bkLF,
        List.getD_cons_succ, List.getD_cons_zero, Limits.Addr, abs_le, e4, e5, e6, e7, e8, e9,
        m4, m5, m6, m7, m8, m9, hk4, hk5, hk6, hk7, hk8, hk9, hjz, hqz]
      refine ⟨?_, ?_⟩
      · and_intros <;> first | trivial | omega
      · simp only [List.cons.injEq, and_true]
        exact ⟨trivial, trivial, by simp [hs]⟩
  · rintro σ - ⟨μ', rfl, hI1, hI2⟩
    exact ⟨μ', rfl, hI1, fun a ha => hI2 a (Or.inl ha)⟩
  · rintro j σ hj - ⟨μ', rfl, -⟩
    simp [Expr.Safe, Expr.val, frame, Lf, sr2bkLF, abs_le]
    try omega
  · have := sr2bk_range_fm_sum RT nS
    simp only [hRT, sr2bk_RT_length] at this
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      Expr.cost, ← Finset.mul_sum, this]
    rw [← hRT]
    ring_nf; omega

end

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Per-kid pipeline: the number of solving records (`ModSr2StepCorrPipeCount`)

`sr2sp_recs_length_le_done : type_of% @sr2sp_recs_length_le`. A solving record `(v, eP, j, lP)`
is the image of the unmerged reduced solution `(v, eI eP, eD eP, j, l)` under the map that sends a
solution to its two CSR positions. That map is well defined because positions are unique: the `E`
records of a row are distinct, and the `L` values of a cell are strictly increasing.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

/-- Position of an `E` record (`0` if absent). -/
noncomputable def sr2spPosE (csr : SrListCsr inst μ) (v : Fin numR) (i : Fin numI)
    (d : ZMod (2 ^ w)) : ℕ := by
  classical
  exact if h : ∃ p, csr.eOff v.val ≤ p ∧ p < csr.eOff (v.val + 1) ∧ csr.eI p = i ∧ csr.eD p = d
    then h.choose else 0

/-- Position of an `L` record (`0` if absent). -/
noncomputable def sr2spPosL (csr : SrListCsr inst μ) (v : Fin numR) (j : Fin numJ)
    (l : ZMod (2 ^ w)) : ℕ := by
  classical
  exact if h : ∃ p, csr.lOff (v.val * numJ + j.val) ≤ p ∧ p < csr.lOff (v.val * numJ + j.val + 1) ∧
      μ (csr.L_VAL + p) = (l.val : ℤ) then h.choose else 0

theorem sr2spPosE_eq (csr : SrListCsr inst μ) (v : Fin numR) (p : ℕ)
    (h1 : csr.eOff v.val ≤ p) (h2 : p < csr.eOff (v.val + 1)) :
    sr2spPosE csr v (csr.eI p) (csr.eD p) = p := by
  have hex : ∃ q, csr.eOff v.val ≤ q ∧ q < csr.eOff (v.val + 1) ∧ csr.eI q = csr.eI p ∧
      csr.eD q = csr.eD p := ⟨p, h1, h2, rfl, rfl⟩
  unfold sr2spPosE
  rw [dite_cond_eq_true (eq_true hex)]
  obtain ⟨q1, q2, q3, q4⟩ := hex.choose_spec
  exact csr.he_nodup v _ _ q1 q2 h1 h2 q3 q4

theorem sr2spPosL_eq (csr : SrListCsr inst μ) (v : Fin numR) (j : Fin numJ) (p : ℕ)
    (l : ZMod (2 ^ w)) (h1 : csr.lOff (v.val * numJ + j.val) ≤ p)
    (h2 : p < csr.lOff (v.val * numJ + j.val + 1)) (hl : μ (csr.L_VAL + p) = (l.val : ℤ)) :
    sr2spPosL csr v j l = p := by
  have hex : ∃ q, csr.lOff (v.val * numJ + j.val) ≤ q ∧ q < csr.lOff (v.val * numJ + j.val + 1) ∧
      μ (csr.L_VAL + q) = (l.val : ℤ) := ⟨p, h1, h2, hl⟩
  unfold sr2spPosL
  rw [dite_cond_eq_true (eq_true hex)]
  obtain ⟨q1, q2, q3⟩ := hex.choose_spec
  rcases lt_trichotomy hex.choose p with h | h | h
  · have := csr.hl_sorted v j _ _ q1 h h2; omega
  · exact h
  · have := csr.hl_sorted v j _ _ h1 h q2; omega

end

/-- **Solving records number at most the unmerged reduced count.** -/
theorem sr2sp_recs_length_le_done : stub_pi% @sr2sp_recs_length_le.stmt := by
  intro numR numJ w nP μ H c hat w' hw recs hnd hrec
  classical
  obtain ⟨csr, h4, h5, h6, h7, h8, h9, hlv⟩ := sr2sp_tup_csr hat
  let g : SrSol c.cR c.cI c.cJ w → ℕ × ℕ × ℕ × ℕ := fun s =>
    (s.v.val, sr2spPosE csr s.v s.i s.d, s.j.val, sr2spPosL csr s.v s.j s.l)
  let F := Finset.univ.filter fun s : SrSol c.cR c.cI c.cJ w =>
    s.d ∈ c.ti.E s.v s.i ∧ s.l ∈ c.ti.L s.v s.j ∧
    reduceMod hw s.d + reduceMod hw s.l = reduceMod hw (c.ti.T s.i s.j)
  have hsub : recs.toFinset ⊆ F.image g := by
    intro r hr
    rw [List.mem_toFinset] at hr
    have hok := hrec r hr
    obtain ⟨v, eP, j, lP⟩ := r
    have e4 : (μ (H + 4)).toNat = csr.T_TAB := by rw [h4]; simp
    have e5 : (μ (H + 5)).toNat = csr.E_OFF := by rw [h5]; simp
    have e6 : (μ (H + 6)).toNat = csr.E_I := by rw [h6]; simp
    have e7 : (μ (H + 7)).toNat = csr.E_D := by rw [h7]; simp
    have e8 : (μ (H + 8)).toNat = csr.L_OFF := by rw [h8]; simp
    have e9 : (μ (H + 9)).toNat = csr.L_VAL := by rw [h9]; simp
    simp only [sr2scRecOK, e4, e5, e6, e7, e8, e9] at hok
    obtain ⟨hv, hj, he1, he2, hl1, hl2, hdvd⟩ := hok
    have hvo : μ (csr.E_OFF + v) = (csr.eOff v : ℤ) := csr.heOff_mem v hv.le
    have hvo' : μ (csr.E_OFF + v + 1) = (csr.eOff (v + 1) : ℤ) := csr.heOff_mem (v + 1) hv
    have hcell : v * c.cJ + j + 1 ≤ c.cR * c.cJ := by
      have : (v + 1) * c.cJ ≤ c.cR * c.cJ := Nat.mul_le_mul_right _ hv
      rw [Nat.succ_mul] at this; omega
    have hlo : μ (csr.L_OFF + v * c.cJ + j) = (csr.lOff (v * c.cJ + j) : ℤ) := by
      have := csr.hlOff_mem (v * c.cJ + j) (by omega); rwa [← Nat.add_assoc] at this
    have hlo' : μ (csr.L_OFF + v * c.cJ + j + 1) = (csr.lOff (v * c.cJ + j + 1) : ℤ) := by
      have := csr.hlOff_mem (v * c.cJ + j + 1) hcell
      rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
    rw [hvo] at he1; rw [hvo'] at he2; rw [hlo] at hl1; rw [hlo'] at hl2
    have he1' : csr.eOff v ≤ eP := by exact_mod_cast he1
    have he2' : eP < csr.eOff (v + 1) := by exact_mod_cast he2
    have hl1' : csr.lOff (v * c.cJ + j) ≤ lP := by exact_mod_cast hl1
    have hl2' : lP < csr.lOff (v * c.cJ + j + 1) := by exact_mod_cast hl2
    let V : Fin c.cR := ⟨v, hv⟩
    let J : Fin c.cJ := ⟨j, hj⟩
    have heP : eP < csr.eOff c.cR :=
      lt_of_lt_of_le he2' (csr.eOff_mono_le (a := v + 1) hv le_rfl)
    obtain ⟨hEI, hED⟩ := csr.he_mem eP heP
    have hsound := csr.he_sound V eP he1' he2'
    obtain ⟨l, hlmem, hlval⟩ := hlv V J lP hl1' hl2'
    have hT := csr.hT (csr.eI eP) J
    rw [hEI, hED, hlval] at hdvd
    simp only [Int.toNat_natCast] at hdvd
    rw [hT] at hdvd
    have hred := (sr2sp_dvd_iff hw _ _ _).1 hdvd
    rw [Finset.mem_image]
    refine ⟨⟨V, csr.eI eP, csr.eD eP, J, l⟩, ?_, ?_⟩
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hsound, hlmem, hred⟩
    · simp only [g]
      rw [sr2spPosE_eq csr V eP he1' he2', sr2spPosL_eq csr V J lP l hl1' hl2' hlval]
  calc recs.length = recs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (F.image g).card := Finset.card_le_card hsub
    _ ≤ F.card := Finset.card_image_le
    _ = reducedSolCount c.ti hw := rfl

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
# Map back, math (`ModSr2StepCorrBackMath`)

* `sr2bk_eOff_le_tot`: the kid's first side has at most `E_tot + L_tot` records;
* `sr2bk_region`: `cR < TEND − TUP` and `cI · cJ ≤ TEND − TUP` (the tuple lives in its region);
* `sr2bk_key_inj`: the direct-address keys `x·(n1·Q) + i·Q + d` are injective;
* `sr2bk_sol_words`: reading the 5 words of the `t`-th solution.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

/-- A CSR row has at most `∑ i, |E v i|` records. -/
theorem sr2bk_row_le (csr : SrListCsr inst μ) (v : Fin numR) :
    csr.eOff (v.val + 1) - csr.eOff v.val ≤ ∑ i : Fin numI, (inst.E v i).card := by
  let S : Finset (Fin numI × ZMod (2 ^ w)) :=
    Finset.univ.filter fun q => q.2 ∈ inst.E v q.1
  have hcardS : S.card = ∑ i : Fin numI, (inst.E v i).card := by
    rw [Finset.card_filter]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext d; simp
  have hle : csr.eOff (v.val + 1) - csr.eOff v.val ≤ S.card := by
    let rng := Finset.Ico (csr.eOff v.val) (csr.eOff (v.val + 1))
    have hcard_rng : rng.card = csr.eOff (v.val + 1) - csr.eOff v.val := Nat.card_Ico _ _
    rw [← hcard_rng]
    refine Finset.card_le_card_of_injOn (fun p => (csr.eI p, csr.eD p)) ?_ ?_
    · intro p hp
      rcases Finset.mem_Ico.mp hp with ⟨hlo, hhi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, csr.he_sound v p hlo hhi⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_Ico.mp hp₁ with ⟨h1, h2⟩
      rcases Finset.mem_Ico.mp hp₂ with ⟨h3, h4⟩
      exact csr.he_nodup v p₁ p₂ h1 h2 h3 h4 (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  exact hle.trans hcardS.le

/-- The first side has at most `∑ v, ∑ i, |E v i|` records. -/
theorem sr2bk_eOff_le_sum (csr : SrListCsr inst μ) :
    csr.eOff numR ≤ ∑ v : Fin numR, ∑ i : Fin numI, (inst.E v i).card := by
  let rs : ℕ → ℕ := fun v => if h : v < numR then ∑ i : Fin numI, (inst.E ⟨v, h⟩ i).card else 0
  have hsum : ∑ v : Fin numR, ∑ i : Fin numI, (inst.E v i).card =
      ∑ v ∈ Finset.range numR, rs v := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [rs, v.isLt]
  rw [hsum]
  have key : ∀ k ≤ numR, csr.eOff k ≤ ∑ v ∈ Finset.range k, rs v := by
    intro k
    induction k with
    | zero => intro _; simp [csr.heOff_zero]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := sr2bk_row_le csr ⟨k, by omega⟩
      have h3 := csr.heOff_mono k (by omega)
      have h5 : csr.eOff (k + 1) - csr.eOff k ≤ rs k := by
        simp only [rs, dif_pos (show k < numR by omega)]; exact h2
      rw [Finset.sum_range_succ]
      omega
  exact key numR le_rfl

end

/-- The kid's first side has at most `E_tot + L_tot` records. -/
theorem sr2bk_eOff_le_tot {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) {w' : ℕ} (hw : w' ≤ w)
    (sw : Bool) {μ : ℕ → ℤ} (csr : SrListCsr (sr2spInst c.ti hw sw) μ) :
    csr.eOff c.cR ≤ sr2spEtot c + sr2spLtot c := by
  refine (sr2bk_eOff_le_sum csr).trans ?_
  cases sw
  · have : ∑ v : Fin c.cR, ∑ i : Fin (sr2spN1 c.cI c.cJ false),
        ((sr2spInst c.ti hw false).E v i).card ≤ sr2spEtot c := by
      unfold sr2spEtot sr2soERow
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun i _ => ?_
      exact Finset.card_image_le
    omega
  · have : ∑ v : Fin c.cR, ∑ i : Fin (sr2spN1 c.cI c.cJ true),
        ((sr2spInst c.ti hw true).E v i).card ≤ sr2spLtot c := by
      unfold sr2spLtot sr2soLRow
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun i _ => ?_
      exact Finset.card_image_le
    omega

/-- The tuple lives in its region: `cR < TEND − TUP` and `cI · cJ ≤ TEND − TUP`. -/
theorem sr2bk_region {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) (μ : ℕ → ℤ)
    (H TUP TEND : ℕ) (hat : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) →
      Sr2TupAt μ'' H c) :
    c.cR < TEND - TUP ∧ c.cI * c.cJ ≤ TEND - TUP := by
  obtain ⟨T_TAB, E_OFF, _E_I, _E_D, _L_OFF, _L_VAL, _eOff, _lOff, _eI, _eD, _h4, _h5, _h6, _h7,
    _h8, _h9, hE, _hEP, _hL, _hLV, hT⟩ :=
    sr2scl_reg c μ H TUP TEND hat
  have h0 := (hE 0 (Nat.zero_le _)).1
  have h1 := (hE c.cR le_rfl).1
  refine ⟨by omega, ?_⟩
  rcases Nat.eq_zero_or_pos c.cI with hI | hI
  · simp [hI]
  rcases Nat.eq_zero_or_pos c.cJ with hJ | hJ
  · simp [hJ]
  have ha : TUP ≤ T_TAB := by simpa using (hT ⟨0, hI⟩ ⟨0, hJ⟩).1
  have hb : T_TAB + (c.cI - 1) * c.cJ + (c.cJ - 1) < TEND :=
    (hT ⟨c.cI - 1, by omega⟩ ⟨c.cJ - 1, by omega⟩).2
  have : (c.cI - 1) * c.cJ + c.cJ = c.cI * c.cJ := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hI]
  omega

/-- The direct-address keys are injective. -/
theorem sr2bk_key_inj {n1 Q x x' i i' d d' : ℕ} (hi : i < n1) (hi' : i' < n1) (hd : d < Q)
    (hd' : d' < Q) (h : x * (n1 * Q) + i * Q + d = x' * (n1 * Q) + i' * Q + d') :
    x = x' ∧ i = i' ∧ d = d' := by
  have hQ : 0 < Q := by omega
  have hn : 0 < n1 := by omega
  have e1 : x * (n1 * Q) + i * Q + d = (x * n1 + i) * Q + d := by ring
  have e2 : x' * (n1 * Q) + i' * Q + d' = (x' * n1 + i') * Q + d' := by ring
  rw [e1, e2] at h
  have hmod : ∀ a b m : ℕ, b < m → (a * m + b) % m = b := fun a b m hb => by
    rw [show a * m + b = b + a * m by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have hdd : d = d' := by rw [← hmod _ _ _ hd, h, hmod _ _ _ hd']
  subst hdd
  have h2 : x * n1 + i = x' * n1 + i' := Nat.eq_of_mul_eq_mul_right hQ (Nat.add_right_cancel h)
  have hii : i = i' := by rw [← hmod _ _ _ hi, h2, hmod _ _ _ hi']
  subst hii
  exact ⟨Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel h2), rfl, rfl⟩

/-- The key is below the table size. -/
theorem sr2bk_key_lt {n1 Q x nC i d : ℕ} (hx : x < nC) (hi : i < n1) (hd : d < Q) :
    x * (n1 * Q) + i * Q + d < nC * (n1 * Q) := by
  have e1 : x * (n1 * Q) + i * Q + d = (x * n1 + i) * Q + d := by ring
  have h2 : (x * n1 + i + 1) * Q ≤ nC * (n1 * Q) := by
    have : x * n1 + i + 1 ≤ nC * n1 := by
      have := Nat.mul_le_mul_right n1 (show x + 1 ≤ nC by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    calc (x * n1 + i + 1) * Q ≤ nC * n1 * Q := Nat.mul_le_mul_right Q this
      _ = nC * (n1 * Q) := by ring
  have e3 : (x * n1 + i + 1) * Q = (x * n1 + i) * Q + Q := by ring
  have : (x * n1 + i) * Q + d < (x * n1 + i + 1) * Q := by rw [e3]; omega
  omega


/-- A position below `off n` lies in some row. -/
theorem sr2bk_row_of (off : ℕ → ℕ) (h0 : off 0 = 0) {n p : ℕ} (hp : p < off n) :
    ∃ v < n, off v ≤ p ∧ p < off (v + 1) := by
  induction n with
  | zero => rw [h0] at hp; omega
  | succ n ih =>
    by_cases h : p < off n
    · obtain ⟨v, hv, h1, h2⟩ := ih h; exact ⟨v, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, hp⟩

/-- A function increasing step by step below `n` is bounded by its value at `n`. -/
theorem sr2bk_chain (f : ℕ → ℕ) {n : ℕ} (h : ∀ q < n, f q ≤ f (q + 1)) : ∀ q ≤ n, f q ≤ f n := by
  intro q hq
  obtain ⟨-, h2⟩ := sr2bk_sum_tele (fun y => f (q + y)) (n - q)
    (fun y hy => by simpa [Nat.add_assoc] using h (q + y) (by omega))
  simpa [Nat.add_sub_cancel' hq] using h2

theorem sr2bk_lt_mul {a R j J : ℕ} (ha : a < R) (hj : j < J) : a * J + j < R * J := by
  have : (a + 1) * J ≤ R * J := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- The five words of the `t`-th solution. -/
theorem sr2bk_sol_words {cR n1 n2 w' : ℕ} {μ : ℕ → ℤ} {a : ℕ} {sols : List (SrSol cR n1 n2 w')}
    (h : Seg μ a (sols.flatMap srSolWords)) {t : ℕ} (ht : t < sols.length) :
    μ (a + 5 * t) = (sols[t].v.val : ℤ) ∧ μ (a + 5 * t + 1) = (sols[t].i.val : ℤ) ∧
      μ (a + 5 * t + 2) = (sols[t].d.val : ℤ) ∧ μ (a + 5 * t + 3) = (sols[t].j.val : ℤ) ∧
      μ (a + 5 * t + 4) = (sols[t].l.val : ℤ) := by
  induction sols generalizing a t with
  | nil => simp at ht
  | cons s rest ih =>
    rw [List.flatMap_cons, seg_append, srSolWords_length] at h
    obtain ⟨h1, h2⟩ := h
    cases t with
    | zero =>
      refine ⟨by simpa [srSolWords] using h1 0 (by simp [srSolWords]), by simpa [srSolWords] using h1 1 (by simp [srSolWords]),
        by simpa [srSolWords] using h1 2 (by simp [srSolWords]), by simpa [srSolWords] using h1 3 (by simp [srSolWords]),
        by simpa [srSolWords] using h1 4 (by simp [srSolWords])⟩
    | succ t =>
      have := ih h2 (t := t) (by simpa using ht)
      simp only [List.getElem_cons_succ]
      rw [show a + 5 * (t + 1) = a + 5 + 5 * t by ring]
      exact this

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Map back, procedure `0` (`ModSr2StepCorrBackMain`)

`sr2bkMainBody`, args `[H, w', sw, KB, SOLS, nS, POW, OUT, SCR]`: if `nS = 0` return `0`;
otherwise read `cR, n1, n2` from the tuple header and `Q = 2^{w'}` from `POW`, build the
direct-address table of the kid's first side at `SCR` (`sr2bkTabBody`), run the loop over the
solutions (`sr2bkLoop_ends`), and return the number of records.

`sr2bkMain_meets` states it with every fact it reads given abstractly (natural numbers, per
solution `t`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Procedure `0`. -/
def sr2bkMainBody (iTab iSol : ℕ) : Stmt :=
  .ite (v 5 =' k 0) (.set 0 (k 0))
   (.set 9 (M (v 0 +' k 1)) ;;
    .ite (v 2 =' k 0) (.set 10 (M (v 0 +' k 2)) ;; .set 11 (M (v 0 +' k 3)))
      (.set 10 (M (v 0 +' k 3)) ;; .set 11 (M (v 0 +' k 2))) ;;
    .set 12 (M (v 6 +' v 1)) ;;
    .call iTab [v 8, M (v 3 +' k 1), v 9, v 10 *' v 12, M (v 3 +' k 2), v 12, M (v 3 +' k 3)] 13 ;;
    .set 14 (k 0) ;;
    Stmt.for 15 (v 5) (.call iSol [v 14, v 4 +' k 5 *' v 15, v 2, v 10 *' v 12, v 11, v 12, v 8,
        M (v 3 +' k 5), M (v 3 +' k 4), v 6, v 1, M (v 3 +' k 6), M (v 3 +' k 7), M (v 3 +' k 8),
        M (v 3 +' k 9), v 7] 14) ;;
    .set 0 (v 14))

section
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem sr2bkMain_meets {p iT iRow iS iF iO iIn : ℕ} (hp : P[p]? = some (sr2bkMainBody iT iS))
    (hTb : P[iT]? = some (sr2bkTabBody iRow)) (hRow : P[iRow]? = some sr2bkRowBody)
    (hS : P[iS]? = some (sr2bkSolBody iF iO))
    (hF : P[iF]? = some sr2bkFindBody) (hO : P[iO]? = some (sr2bkOuterBody iIn))
    (hIn : P[iIn]? = some sr2bkInnerBody) {μ : ℕ → ℤ}
    {H w' KB SOLS nS POW OUT SCR cR n1 n2 EOFF EI ED LV LOFF GA OA GB OB : ℕ} (sw : Bool)
    (off aE bE : ℕ → ℕ)
    (sv si sd sj sl pA pB lo hi gA0 gB0 : ℕ → ℕ) (la lb : ℕ → List ℕ)
    -- the tuple header and the powers of two
    (hH1 : μ (H + 1) = cR) (hH2 : μ (H + 2) = (cond sw n2 n1 : ℕ))
    (hH3 : μ (H + 3) = (cond sw n1 n2 : ℕ))
    (hPOW : ∀ b ≤ w', μ (POW + b) = ((2 ^ b : ℕ) : ℤ))
    -- the kid header
    (hk1 : μ (KB + 1) = EOFF) (hk2 : μ (KB + 2) = EI) (hk3 : μ (KB + 3) = ED)
    (hk5 : μ (KB + 5) = LV) (hk4 : μ (KB + 4) = LOFF) (hk6 : μ (KB + 6) = GA)
    (hk7 : μ (KB + 7) = OA) (hk8 : μ (KB + 8) = GB) (hk9 : μ (KB + 9) = OB)
    -- the first side
    (hoff : ∀ x ≤ cR, μ (EOFF + x) = (off x : ℤ)) (hmono : ∀ x < cR, off x ≤ off (x + 1))
    (hEI : ∀ q < off cR, μ (EI + q) = (aE q : ℤ)) (hED : ∀ q < off cR, μ (ED + q) = (bE q : ℤ))
    (haE : ∀ q < off cR, aE q < n1) (hbE : ∀ q < off cR, bE q < 2 ^ w')
    (hinjE : ∀ x < cR, ∀ q q', off x ≤ q → q < off (x + 1) → off x ≤ q' → q' < off (x + 1) →
      aE q = aE q' → bE q = bE q' → q = q')
    -- per solution
    (hs0 : ∀ t < nS, μ (SOLS + 5 * t) = sv t) (hs1 : ∀ t < nS, μ (SOLS + 5 * t + 1) = si t)
    (hs2 : ∀ t < nS, μ (SOLS + 5 * t + 2) = sd t) (hs3 : ∀ t < nS, μ (SOLS + 5 * t + 3) = sj t)
    (hs4 : ∀ t < nS, μ (SOLS + 5 * t + 4) = sl t)
    (hpA : ∀ t < nS, sv t < cR ∧ off (sv t) ≤ pA t ∧ pA t < off (sv t + 1) ∧ aE (pA t) = si t ∧
      bE (pA t) = sd t)
    (hlo : ∀ t < nS, μ (LOFF + sv t * n2 + sj t) = lo t)
    (hhi : ∀ t < nS, μ (LOFF + sv t * n2 + sj t + 1) = hi t)
    (hpB1 : ∀ t < nS, lo t ≤ pB t) (hpB2 : ∀ t < nS, pB t < hi t)
    (hlen : ∀ t < nS, hi t - lo t ≤ 2 ^ w')
    (hsort : ∀ t < nS, ∀ q1 q2, lo t ≤ q1 → q1 < q2 → q2 < hi t → μ (LV + q1) < μ (LV + q2))
    (hval : ∀ t < nS, μ (LV + pB t) = (sl t : ℤ))
    (hGA0 : ∀ t < nS, μ (GA + pA t) = gA0 t)
    (hGA1 : ∀ t < nS, μ (GA + pA t + 1) = ((gA0 t + (la t).length : ℕ) : ℤ))
    (hla : ∀ t < nS, ∀ u (hu : u < (la t).length), μ (OA + gA0 t + u) = ((la t)[u] : ℤ))
    (hGB0 : ∀ t < nS, μ (GB + pB t) = gB0 t)
    (hGB1 : ∀ t < nS, μ (GB + pB t + 1) = ((gB0 t + (lb t).length : ℕ) : ℤ))
    (hlb : ∀ t < nS, ∀ u (hu : u < (lb t).length), μ (OB + gB0 t + u) = ((lb t)[u] : ℤ))
    -- the records are written below everything that is read; all is read below `SCR`
    (hB : OUT + 4 * ((List.range nS).flatMap (sr2bkRT sw sv si sj la lb)).length ≤ KB)
    (hKS : KB ≤ SOLS) (hKL : KB ≤ LOFF) (hKV : KB ≤ LV) (hKP : KB ≤ POW) (hKGA : KB ≤ GA)
    (hKOA : KB ≤ OA) (hKGB : KB ≤ GB) (hKOB : KB ≤ OB)
    (hHs : H + 3 < SCR) (hSB : SOLS + 5 * nS ≤ SCR) (hK9 : KB + 9 < SCR)
    (hEO : EOFF + cR + 1 ≤ SCR) (hEIs : EI + off cR ≤ SCR) (hEDs : ED + off cR ≤ SCR)
    (hLO : ∀ t < nS, LOFF + sv t * n2 + sj t + 1 < SCR)
    (hGA : ∀ t < nS, GA + pA t + 1 < SCR) (hGB : ∀ t < nS, GB + pB t + 1 < SCR)
    (hOA : ∀ t < nS, OA + gA0 t + (la t).length ≤ SCR)
    (hOB : ∀ t < nS, OB + gB0 t + (lb t).length ≤ SCR)
    (hLVs : ∀ t < nS, LV + hi t ≤ SCR) (hPS : POW + w' < SCR)
    -- space and words
    (hTS : 0 < nS → SCR + cR * (n1 * 2 ^ w') < lim.space)
    (hLV : ∀ t < nS, LV + hi t + 2 ^ w' ≤ lim.space)
    (hword : ∀ t < nS, ((hi t + 2 ^ w' + sl t + 1 : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : (100 : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(H : ℤ), (w' : ℤ), (if sw then 1 else 0), (KB : ℤ), (SOLS : ℤ), (nS : ℤ),
        (POW : ℤ), (OUT : ℤ), (SCR : ℤ)] μ
      (nS * (40 * w' + 400) + 110 * ((List.range nS).flatMap (sr2bkRT sw sv si sj la lb)).length
        + 40 * cR + 50 * off cR + 200)
      (fun r μ' => r = (((List.range nS).flatMap (sr2bkRT sw sv si sj la lb)).length : ℤ) ∧
        Seg μ' OUT (sr2scRecWords ((List.range nS).flatMap (sr2bkRT sw sv si sj la lb))) ∧
        ∀ a < OUT, μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2bkMainBody
  light_if c0 c0' : (nS = 0)
  · subst c0
    light_set (0 : ℤ)
    exact ⟨by simp [frame, setLocal], by simp [sr2scRecWords, Seg], fun _ _ => rfl⟩
  have hnS : 0 < nS := by omega
  have hTS := hTS hnS
  have hoffle : ∀ x ≤ cR, off x ≤ off cR := sr2bk_chain off hmono
  have mH1 : μ ((H : ℤ) + 1).toNat = (cR : ℤ) := by
    rw [show ((H : ℤ) + 1).toNat = H + 1 by omega]; exact hH1
  have mH2 : μ ((H : ℤ) + 2).toNat = ((cond sw n2 n1 : ℕ) : ℤ) := by
    rw [show ((H : ℤ) + 2).toNat = H + 2 by omega]; exact hH2
  have mH3 : μ ((H : ℤ) + 3).toNat = ((cond sw n1 n2 : ℕ) : ℤ) := by
    rw [show ((H : ℤ) + 3).toNat = H + 3 by omega]; exact hH3
  have mQ : μ ((POW : ℤ) + (w' : ℤ)).toNat = ((2 ^ w' : ℕ) : ℤ) := by
    rw [show ((POW : ℤ) + (w' : ℤ)).toNat = POW + w' by omega]; exact hPOW w' le_rfl
  have mQ' : μ (POW + w') = (2 : ℤ) ^ w' := by rw [hPOW w' le_rfl]; push_cast; rfl
  light_set (cR : ℤ) using mH1
  have mk1 : μ ((KB : ℤ) + 1).toNat = (EOFF : ℤ) := by
    rw [show ((KB : ℤ) + 1).toNat = KB + 1 by omega]; exact hk1
  have mk2 : μ ((KB : ℤ) + 2).toNat = (EI : ℤ) := by
    rw [show ((KB : ℤ) + 2).toNat = KB + 2 by omega]; exact hk2
  have mk3 : μ ((KB : ℤ) + 3).toNat = (ED : ℤ) := by
    rw [show ((KB : ℤ) + 3).toNat = KB + 3 by omega]; exact hk3
  obtain ⟨h01, -⟩ := hpA 0 hnS
  have hcR : 0 < cR := by omega
  have hn1Q : n1 * 2 ^ w' ≤ cR * (n1 * 2 ^ w') := Nat.le_mul_of_pos_left _ hcR
  have hkey : ∀ x < cR, ∀ q, off x ≤ q → q < off (x + 1) →
      SCR + x * (n1 * 2 ^ w') + aE q * 2 ^ w' + bE q < lim.space := by
    intro x hx q h1 h2
    have hq : q < off cR := lt_of_lt_of_le h2 (hoffle (x + 1) hx)
    have := sr2bk_key_lt (n1 := n1) (Q := 2 ^ w') hx (haE q hq) (hbE q hq)
    omega
  have hinj : ∀ x x' q q', x < cR → off x ≤ q → q < off (x + 1) → x' < cR → off x' ≤ q' →
      q' < off (x' + 1) → SCR + x * (n1 * 2 ^ w') + aE q * 2 ^ w' + bE q =
        SCR + x' * (n1 * 2 ^ w') + aE q' * 2 ^ w' + bE q' → x = x' ∧ q = q' := by
    intro x x' q q' hx h1 h2 hx' h3 h4 he
    have hq : q < off cR := lt_of_lt_of_le h2 (hoffle (x + 1) hx)
    have hq' : q' < off cR := lt_of_lt_of_le h4 (hoffle (x' + 1) hx')
    obtain ⟨rfl, e1, e2⟩ := sr2bk_key_inj (x := x) (x' := x') (haE q hq) (haE q' hq') (hbE q hq) (hbE q' hq')
      (by omega)
    exact ⟨rfl, hinjE x hx q q' h1 h2 h3 h4 e1 e2⟩
  have hQz1 : (n1 : ℤ) * (2 : ℤ) ^ w' ≤ lim.space := by
    have : n1 * 2 ^ w' ≤ lim.space := by omega
    exact_mod_cast this
  have hQz0 : 0 ≤ (n1 : ℤ) * (2 : ℤ) ^ w' := by positivity
  light_if c1 c2 : (sw = false)
  on_goal 1 =>
    light_set (n1 : ℤ) using mH2, c1
    light_set (n2 : ℤ) using mH3, c1
  on_goal 2 =>
    light_set (n1 : ℤ) using mH3, c2
    light_set (n2 : ℤ) using mH2, c2
  all_goals
    light_set ((2 ^ w' : ℕ) : ℤ) using mQ, mQ'
    light_call (sr2bkTab_meets (lim := lim) (d := d + 1) (μ := μ) (TAB := SCR) (OFF := EOFF)
      (nC := cR) (S := n1 * 2 ^ w') (A := EI) (K := 2 ^ w') (B := ED) hTb hRow off aE bE hoff
      hmono hEI hED hEO hEIs hEDs (by omega) (by omega) hkey hinj hsw (by omega))
      using mk1, mk2, mk3 with z μT ⟨hT1, hT2⟩
    have hTlow : ∀ a < SCR, μT a = μ a := fun a ha =>
      hT2 a (fun x _ q _ _ he => by omega)
    light_set (0 : ℤ)
    light_piece (sr2bkLoop_ends (lim := lim) (d := d) (μ := μT) (H := H) (w' := w') (KB := KB)
      (SOLS := SOLS) (nS := nS) (POW := POW) (OUT := OUT) (SCR := SCR) (cR := cR) (n1 := n1)
      (n2 := n2) (LV := LV) (LOFF := LOFF) (GA := GA) (OA := OA) (GB := GB) (OB := OB)
      hS hF hO hIn sw z sv si sd sj sl pA pB lo hi gA0 gB0 la lb _ (by simp only [setLocal])
      (by rw [hTlow _ (by omega)]; exact hk5) (by rw [hTlow _ (by omega)]; exact hk4)
      (by rw [hTlow _ (by omega)]; exact hk6) (by rw [hTlow _ (by omega)]; exact hk7)
      (by rw [hTlow _ (by omega)]; exact hk8) (by rw [hTlow _ (by omega)]; exact hk9)
      (fun t ht => by rw [hTlow _ (by omega)]; exact hs0 t ht)
      (fun t ht => by rw [hTlow _ (by omega)]; exact hs1 t ht)
      (fun t ht => by rw [hTlow _ (by omega)]; exact hs2 t ht)
      (fun t ht => by rw [hTlow _ (by omega)]; exact hs3 t ht)
      (fun t ht => by rw [hTlow _ (by omega)]; exact hs4 t ht)
      (fun t ht => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hpA t ht
        have := hT1 (sv t) h1 (pA t) h2 h3
        rw [h4, h5] at this; exact this)
      (fun t ht => by have := hLO t ht; rw [hTlow _ (by omega)]; exact hlo t ht)
      (fun t ht => by have := hLO t ht; rw [hTlow _ (by omega)]; exact hhi t ht)
      (fun b hb => by rw [hTlow _ (by omega)]; exact hPOW b hb)
      hpB1 hpB2 hlen
      (fun t ht q1 q2 h1 h2 h3 => by
        have := hLVs t ht
        rw [hTlow _ (by omega), hTlow _ (by omega)]; exact hsort t ht q1 q2 h1 h2 h3)
      (fun t ht => by
        have := hLVs t ht; have := hpB2 t ht
        rw [hTlow _ (by omega)]; exact hval t ht)
      (fun t ht => by have := hGA t ht; rw [hTlow _ (by omega)]; exact hGA0 t ht)
      (fun t ht => by have := hGA t ht; rw [hTlow _ (by omega)]; exact hGA1 t ht)
      (fun t ht u hu => by have := hOA t ht; rw [hTlow _ (by omega)]; exact hla t ht u hu)
      (fun t ht => by have := hGB t ht; rw [hTlow _ (by omega)]; exact hGB0 t ht)
      (fun t ht => by have := hGB t ht; rw [hTlow _ (by omega)]; exact hGB1 t ht)
      (fun t ht u hu => by have := hOB t ht; rw [hTlow _ (by omega)]; exact hlb t ht u hu)
      hB hKS hKL hKV hKP hKGA hKOA hKGB hKOB (by omega) (by omega) (by omega)
      (fun t ht => by
        obtain ⟨h1, -, h3, h4, h5⟩ := hpA t ht
        have hq : pA t < off cR := by have := hoffle (sv t + 1) h1; omega
        have := sr2bk_key_lt (n1 := n1) (Q := 2 ^ w') h1 (h4 ▸ haE _ hq) (h5 ▸ hbE _ hq)
        omega)
      (by omega)
      (fun t ht => by have := hLO t ht; omega) (fun t ht => by have := hGA t ht; omega)
      (fun t ht => by have := hGB t ht; omega) (fun t ht => by have := hOA t ht; omega)
      (fun t ht => by have := hOB t ht; omega) hLV (by omega) hword hsw hw hd)
      with σ' ⟨μ', rfl, hL1, hL2⟩
    light_set ((((List.range nS).flatMap (sr2bkRT sw sv si sj la lb)).length : ℕ) : ℤ) using sr2bkLF
    exact ⟨by simp [frame, setLocal, sr2bkLF], hL1, fun a ha => (hL2 a ha).trans (hTlow a (by omega))⟩

end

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
# Map back: `sr2sp_back_rate_done` (`ModSr2StepCorrBack`)

Procedure `0` (`sr2bkMainBody`, `ModSr2StepCorrBackMain`; args
`[H, w', sw, KB, SOLS, nSols, POW, OUT, SCR]`): if there are no kid solutions,
return `0`. Otherwise read `cR, n1, n2` from the tuple header and `Q = 2^{w'}` from `POW`, build
the direct-address table of the kid's first side at `SCR` (`sr2bkTabBody`, key
`SCR + v·(n1 Q) + i·Q + d`, `cR · n1 · Q ≤ (TEND − TUP)^2 2^w` cells), then for every kid solution
run `sr2bkSolBody` (table lookup, power-of-two search in the second-side cell, records of the two
inverse lists). The records are `sr2spExpand` of the solutions (`sr2sp_expand_spec`).

Cost `O(cR + E_kid + (w'+1)·#sols + #recs)`, with `E_kid ≤ E_tot + L_tot`
(`sr2bk_eOff_le_tot`) and `#recs ≤ I` (`sr2sp_recs_length_le_done`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The program. -/
def sr2bkProg : Program :=
  [sr2bkMainBody 2 6, sr2bkRowBody, sr2bkTabBody 1, sr2bkFindBody, sr2bkInnerBody,
    sr2bkOuterBody 4, sr2bkSolBody 3 5]

/-- Need, args `[2^w, TEND − TUP]`: the table (`≤ X^2 2^w` cells, twice for slack). -/
def sr2bkNeed (ps : List ℕ) : Need :=
  { word := 100, cells := 2 * (ps.getD 1 0 ^ 2 * ps.getD 0 0) + 4, depth := 4 }

theorem sr2bk_getD_le (ps : List ℕ) (i : ℕ) : ps.getD i 0 + 1 ≤ (ps.map (· + 1)).prod := by
  induction ps generalizing i with
  | nil => simp
  | cons a t ih =>
    have h1 : 1 ≤ (t.map (· + 1)).prod := by
      have := Light.one_le_polyBound 0 1 t; simpa [polyBound] using this
    cases i with
    | zero => simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]; nlinarith
    | succ i =>
      simp only [List.getD_cons_succ, List.map_cons, List.prod_cons]
      have := ih i; nlinarith

theorem sr2bkNeed_poly : PolyNeedN sr2bkNeed := by
  refine ⟨7, 3, fun ps => ?_⟩
  set P := (ps.map (· + 1)).prod with hP
  have hP1 : 1 ≤ P := by have := Light.one_le_polyBound 0 1 ps; simpa [polyBound] using this
  have h0 := sr2bk_getD_le ps 0
  have h1 := sr2bk_getD_le ps 1
  have hpb : polyBound 7 3 ps = 2 ^ 7 * P ^ 3 := rfl
  have hX : ps.getD 1 0 ^ 2 * ps.getD 0 0 ≤ P ^ 3 := by
    calc ps.getD 1 0 ^ 2 * ps.getD 0 0 ≤ P ^ 2 * P :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
      _ = P ^ 3 := by ring
  have hP3 : 1 ≤ P ^ 3 := Nat.one_le_pow _ _ hP1
  rw [hpb]
  simp only [sr2bkNeed]
  refine ⟨by omega, by omega, by omega⟩

/-- The records of one kid solution, as the emission writes them. -/
theorem sr2bk_recsOf_eq {cR n1 n2 w' : ℕ} (sw : Bool) (fA fB : ℕ → ℕ → ℕ → List ℕ)
    (s : SrSol cR n1 n2 w') :
    ((fA s.v.val s.i.val s.d.val).flatMap fun a => (fB s.v.val s.j.val s.l.val).map fun b =>
      sr2bkRec sw s.v.val a (cond sw s.i.val s.j.val) b) = sr2spRecsOf sw fA fB s := by
  cases sw <;> rfl

theorem sr2bk_expand_take {cR n1 n2 w' : ℕ} (sw : Bool) (fA fB : ℕ → ℕ → ℕ → List ℕ)
    (sols : List (SrSol cR n1 n2 w')) {t : ℕ} (ht : t < sols.length) :
    sr2spExpand sw fA fB (sols.take (t + 1)) =
      sr2spExpand sw fA fB (sols.take t) ++ sr2spRecsOf sw fA fB sols[t] := by
  rw [List.take_succ_eq_append_getElem ht, sr2spExpand_eq, sr2spExpand_eq, List.flatMap_append]
  simp


set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem sr2sp_back_rate_done : stub_pi% @sr2sp_back_rate.stmt := by
  refine ⟨sr2bkProg, 0, sr2bkNeed, 500, sr2bkNeed_poly, ?_⟩
  intro R lim dp numR numJ w nP c μ0 μ H TUP TEND KB KEND SOLS POW OUT SCR w' hw sw sols htup
    hagr hkid hnd hsols hseg hpow hO1 hO2 hK1 hK2 hS hP hneed
  classical
  set X := TEND - TUP with hX
  have htup1 := htup.1
  have hat0 : Sr2TupAt μ0 H c := htup1 μ0 (fun _ _ _ => rfl)
  obtain ⟨-, hH, hH'⟩ := htup
  obtain ⟨csr, GA, OA, GB, OB, gA, gB, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9,
    pT1, pT2, pE1, pE2, pI1, pI2, pD1, pD2, pL1, pL2, pV1, pV2, pGA1, pGA2, pOA1, pOA2, pGB1,
    pGB2, pOB1, pOB2, hLVr, hGA, hInvA, hGB, hInvB⟩ := hkid
  -- the inverse-list functions
  let posA : ℕ → ℕ → ℕ → ℕ := fun x y z =>
    if h : ∃ p, csr.eOff x ≤ p ∧ p < csr.eOff (x + 1) ∧ (csr.eI p).val = y ∧ (csr.eD p).val = z
    then Classical.choose h else 0
  let posB : ℕ → ℕ → ℕ → ℕ := fun x y z =>
    if h : ∃ p, csr.lOff (x * sr2spN2 c.cI c.cJ sw + y) ≤ p ∧ p < csr.lOff (x * sr2spN2 c.cI c.cJ sw + y + 1) ∧
      μ (csr.L_VAL + p) = (z : ℤ)
    then Classical.choose h else 0
  let rdA : ℕ → List ℕ := fun p =>
    (List.range (gA (p + 1) - gA p)).map fun t => (μ (OA + gA p + t)).toNat
  let rdB : ℕ → List ℕ := fun p =>
    (List.range (gB (p + 1) - gB p)).map fun t => (μ (OB + gB p + t)).toNat
  let fA : ℕ → ℕ → ℕ → List ℕ := fun x y z => rdA (posA x y z)
  let fB : ℕ → ℕ → ℕ → List ℕ := fun x y z => rdB (posB x y z)
  -- positions of a kid solution
  have hsolA : ∀ s ∈ sols, csr.eOff s.v.val ≤ posA s.v.val s.i.val s.d.val ∧
      posA s.v.val s.i.val s.d.val < csr.eOff (s.v.val + 1) ∧
      csr.eI (posA s.v.val s.i.val s.d.val) = s.i ∧ csr.eD (posA s.v.val s.i.val s.d.val) = s.d := by
    intro s hs
    have hm := (mem_srListSols _ s).1 ((hsols s).1 hs)
    obtain ⟨p, h1, h2, h3, h4⟩ := csr.he_complete s.v s.i s.d hm.1
    have hex : ∃ p, csr.eOff s.v.val ≤ p ∧ p < csr.eOff (s.v.val + 1) ∧
        (csr.eI p).val = s.i.val ∧ (csr.eD p).val = s.d.val := ⟨p, h1, h2, by rw [h3], by rw [h4]⟩
    have hc := Classical.choose_spec hex
    have he : posA s.v.val s.i.val s.d.val = Classical.choose hex := by simp only [posA, dif_pos hex]
    have heq : Classical.choose hex = p :=
      csr.he_nodup s.v _ _ hc.1 hc.2.1 h1 h2 (Fin.ext (hc.2.2.1.trans (by rw [h3])))
        (ZMod.val_injective _ (hc.2.2.2.trans (by rw [h4])))
    rw [he, heq]
    exact ⟨h1, h2, h3, h4⟩
  have hsolB : ∀ s ∈ sols, csr.lOff (s.v.val * sr2spN2 c.cI c.cJ sw + s.j.val) ≤ posB s.v.val s.j.val s.l.val ∧
      posB s.v.val s.j.val s.l.val < csr.lOff (s.v.val * sr2spN2 c.cI c.cJ sw + s.j.val + 1) ∧
      μ (csr.L_VAL + posB s.v.val s.j.val s.l.val) = (s.l.val : ℤ) := by
    intro s hs
    have hm := (mem_srListSols _ s).1 ((hsols s).1 hs)
    obtain ⟨p, h1, h2, h3⟩ := (csr.hl_mem_iff s.v s.j s.l).1 hm.2.1
    have hex : ∃ p, csr.lOff (s.v.val * sr2spN2 c.cI c.cJ sw + s.j.val) ≤ p ∧
        p < csr.lOff (s.v.val * sr2spN2 c.cI c.cJ sw + s.j.val + 1) ∧ μ (csr.L_VAL + p) = (s.l.val : ℤ) :=
      ⟨p, h1, h2, h3⟩
    have hc := Classical.choose_spec hex
    have he : posB s.v.val s.j.val s.l.val = Classical.choose hex := by simp only [posB, dif_pos hex]
    have heq : Classical.choose hex = p := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := csr.hl_sorted s.v s.j _ _ hc.1 hlt h2; rw [hc.2.2, h3] at this; omega
      · have := csr.hl_sorted s.v s.j _ _ h1 hlt hc.2.1; rw [hc.2.2, h3] at this; omega
    rw [he, heq]
    exact ⟨h1, h2, h3⟩
  -- the inverse lists of a kid solution
  have hlistA : ∀ s ∈ sols, ∃ lst : List ℕ, fA s.v.val s.i.val s.d.val = lst ∧ lst.Nodup ∧
      (∀ a, a ∈ lst ↔ a ∈ sr2spPreA sw μ0 H c.cJ w' s.v s.i s.d.val) ∧
      gA (posA s.v.val s.i.val s.d.val) + lst.length = gA (posA s.v.val s.i.val s.d.val + 1) ∧
      ∀ t (ht : t < lst.length), μ (OA + gA (posA s.v.val s.i.val s.d.val) + t) = (lst[t] : ℤ) := by
    intro s hs
    obtain ⟨h1, h2, h3, h4⟩ := hsolA s hs
    obtain ⟨lst, hnd', hmem, hlen, hval⟩ := hInvA s.v _ h1 h2
    refine ⟨lst, ?_, hnd', ?_, hlen, hval⟩
    · show rdA _ = lst
      apply List.ext_getElem
      · simp only [rdA, List.length_map, List.length_range]; omega
      · intro t h1' h2'
        simp only [rdA, List.getElem_map, List.getElem_range]
        rw [hval t h2']; simp
    · intro a; rw [hmem a, h3, h4]
  have hlistB : ∀ s ∈ sols, ∃ lst : List ℕ, fB s.v.val s.j.val s.l.val = lst ∧ lst.Nodup ∧
      (∀ b, b ∈ lst ↔ b ∈ sr2spPreB sw μ0 H c.cJ w' s.v s.j s.l.val) ∧
      gB (posB s.v.val s.j.val s.l.val) + lst.length = gB (posB s.v.val s.j.val s.l.val + 1) ∧
      ∀ t (ht : t < lst.length), μ (OB + gB (posB s.v.val s.j.val s.l.val) + t) = (lst[t] : ℤ) := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hsolB s hs
    obtain ⟨lst, hnd', hmem, hlen, hval⟩ := hInvB s.v s.j _ h1 h2
    refine ⟨lst, ?_, hnd', ?_, hlen, hval⟩
    · show rdB _ = lst
      apply List.ext_getElem
      · simp only [rdB, List.length_map, List.length_range]; omega
      · intro t h1' h2'
        simp only [rdB, List.getElem_map, List.getElem_range]
        rw [hval t h2']; simp
    · intro b; rw [hmem b, h3, Int.toNat_natCast]
  have hA : ∀ s ∈ sols, (fA s.v.val s.i.val s.d.val).Nodup ∧
      ∀ a, a ∈ fA s.v.val s.i.val s.d.val ↔ a ∈ sr2spPreA sw μ0 H c.cJ w' s.v s.i s.d.val := by
    intro s hs
    obtain ⟨lst, he, hnd', hmem, -⟩ := hlistA s hs
    rw [he]; exact ⟨hnd', hmem⟩
  have hB : ∀ s ∈ sols, (fB s.v.val s.j.val s.l.val).Nodup ∧
      ∀ b, b ∈ fB s.v.val s.j.val s.l.val ↔ b ∈ sr2spPreB sw μ0 H c.cJ w' s.v s.j s.l.val := by
    intro s hs
    obtain ⟨lst, he, hnd', hmem, -⟩ := hlistB s hs
    rw [he]; exact ⟨hnd', hmem⟩
  obtain ⟨hrnd, hrmem⟩ := sr2sp_expand_spec hat0 hw sw sols hnd hsols fA fB hA hB
  set recs := sr2spExpand sw fA fB sols with hrecs
  have hrecX : recs.length ≤ X ^ 3 :=
    sr2sc_recs_le_region_done c μ0 H TUP TEND htup1 hH hH' recs hrnd (fun r hr => (hrmem r).1 hr)
  have hrecI : recs.length ≤ reducedSolCount c.ti hw :=
    sr2sp_recs_length_le_done hat0 hw recs hrnd (fun r hr => (hrmem r).1 hr)
  have hEkid : csr.eOff c.cR ≤ sr2spEtot c + sr2spLtot c := sr2bk_eOff_le_tot c hw sw csr
  -- the solutions, word by word
  obtain ⟨sv, hsv⟩ : ∃ f : ℕ → ℕ, ∀ t (ht : t < sols.length), f t = sols[t].v.val :=
    ⟨fun t => if h : t < sols.length then sols[t].v.val else 0, fun t ht => by simp [ht]⟩
  obtain ⟨si, hsi⟩ : ∃ f : ℕ → ℕ, ∀ t (ht : t < sols.length), f t = sols[t].i.val :=
    ⟨fun t => if h : t < sols.length then sols[t].i.val else 0, fun t ht => by simp [ht]⟩
  obtain ⟨sd, hsd⟩ : ∃ f : ℕ → ℕ, ∀ t (ht : t < sols.length), f t = sols[t].d.val :=
    ⟨fun t => if h : t < sols.length then sols[t].d.val else 0, fun t ht => by simp [ht]⟩
  obtain ⟨sj, hsj⟩ : ∃ f : ℕ → ℕ, ∀ t (ht : t < sols.length), f t = sols[t].j.val :=
    ⟨fun t => if h : t < sols.length then sols[t].j.val else 0, fun t ht => by simp [ht]⟩
  obtain ⟨sl, hsl⟩ : ∃ f : ℕ → ℕ, ∀ t (ht : t < sols.length), f t = sols[t].l.val :=
    ⟨fun t => if h : t < sols.length then sols[t].l.val else 0, fun t ht => by simp [ht]⟩
  have hRTeq : ∀ t (ht : t < sols.length), sr2bkRT sw sv si sj (fun t => fA (sv t) (si t) (sd t))
      (fun t => fB (sv t) (sj t) (sl t)) t = sr2spRecsOf sw fA fB sols[t] := by
    intro t ht
    simp only [sr2bkRT]
    rw [hsv t ht, hsi t ht, hsd t ht, hsj t ht, hsl t ht]
    exact sr2bk_recsOf_eq sw fA fB sols[t]
  have hfull : ∀ t ≤ sols.length, (List.range t).flatMap (sr2bkRT sw sv si sj
      (fun t => fA (sv t) (si t) (sd t)) (fun t => fB (sv t) (sj t) (sl t))) =
      sr2spExpand sw fA fB (sols.take t) := by
    intro t
    induction t with
    | zero => intro _; simp [sr2spExpand_eq]
    | succ t ih =>
      intro ht
      rw [sr2bk_range_fm_succ, ih (by omega), sr2bk_expand_take sw fA fB sols (by omega),
        hRTeq t (by omega)]
  have hall := hfull sols.length le_rfl
  rw [List.take_length, ← hrecs] at hall
  -- sizes
  obtain ⟨hcRX, hIJX⟩ := sr2bk_region c μ0 H TUP TEND htup1
  have hn12 : sr2spN1 c.cI c.cJ sw * sr2spN2 c.cI c.cJ sw = c.cI * c.cJ := by
    cases sw <;> simp [sr2spN1, sr2spN2, Nat.mul_comm]
  have hww : 2 ^ w' ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hXX : 2 ^ w ≤ X ^ 2 * 2 ^ w := Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < X) 2)
  have hNc : SCR + (2 * (X ^ 2 * 2 ^ w) + 4) ≤ lim.space := by
    have := hneed.cells; simpa [sr2bkNeed] using this
  have hNw : (100 : ℤ) ≤ lim.word := by have := hneed.word; simpa [sr2bkNeed] using this
  have hNs := hneed.space
  have hNd : dp + 4 ≤ lim.depth := by have := hneed.depth; simpa [sr2bkNeed] using this
  -- the tuple header
  obtain ⟨_, _, _, _, _, _, _, _, -, hP1, hP2, hP3, -⟩ := hat0
  have hH1 : μ (H + 1) = (c.cR : ℤ) := by rw [hagr _ (by omega) (by omega)]; exact hP1
  have hH2 : μ (H + 2) = ((cond sw (sr2spN2 c.cI c.cJ sw) (sr2spN1 c.cI c.cJ sw) : ℕ) : ℤ) := by
    rw [hagr _ (by omega) (by omega), hP2]; cases sw <;> rfl
  have hH3 : μ (H + 3) = ((cond sw (sr2spN1 c.cI c.cJ sw) (sr2spN2 c.cI c.cJ sw) : ℕ) : ℤ) := by
    rw [hagr _ (by omega) (by omega), hP3]; cases sw <;> rfl
  -- chains
  have heOc := sr2bk_chain csr.eOff csr.heOff_mono
  have hlOc := sr2bk_chain csr.lOff csr.hlOff_mono
  have hgAm : ∀ p < csr.eOff c.cR, gA p ≤ gA (p + 1) := by
    intro p hp
    obtain ⟨v, hv, h1, h2⟩ := sr2bk_row_of csr.eOff csr.heOff_zero hp
    obtain ⟨lst, -, -, hl, -⟩ := hInvA ⟨v, hv⟩ p h1 h2
    omega
  have hgAc := sr2bk_chain gA hgAm
  have hgBm : ∀ p < csr.lOff (c.cR * sr2spN2 c.cI c.cJ sw), gB p ≤ gB (p + 1) := by
    intro p hp
    obtain ⟨x, hx, h1, h2⟩ := sr2bk_row_of csr.lOff csr.hlOff_zero hp
    have hn2 : 0 < sr2spN2 c.cI c.cJ sw := Nat.pos_of_ne_zero fun h => by simp [h] at hx
    have hxe : x / sr2spN2 c.cI c.cJ sw * sr2spN2 c.cI c.cJ sw + x % sr2spN2 c.cI c.cJ sw = x :=
      Nat.div_add_mod' x _
    have hxv : x / sr2spN2 c.cI c.cJ sw < c.cR := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    obtain ⟨lst, -, -, hl, -⟩ := hInvB ⟨x / sr2spN2 c.cI c.cJ sw, hxv⟩
      ⟨x % sr2spN2 c.cI c.cJ sw, Nat.mod_lt _ hn2⟩ p (by simpa only [hxe] using h1)
      (by simpa only [hxe] using h2)
    omega
  have hgBc := sr2bk_chain gB hgBm
  -- per solution
  have hvlt : ∀ t < sols.length, sv t < c.cR := fun t ht => by rw [hsv t ht]; exact sols[t].v.isLt
  have hilt : ∀ t < sols.length, si t < sr2spN1 c.cI c.cJ sw := fun t ht => by
    rw [hsi t ht]; exact sols[t].i.isLt
  have hjlt : ∀ t < sols.length, sj t < sr2spN2 c.cI c.cJ sw := fun t ht => by
    rw [hsj t ht]; exact sols[t].j.isLt
  have hllt : ∀ t < sols.length, sl t < 2 ^ w' := fun t ht => by
    rw [hsl t ht]; exact ZMod.val_lt _
  have hidx : ∀ t < sols.length, sv t * sr2spN2 c.cI c.cJ sw + sj t <
      c.cR * sr2spN2 c.cI c.cJ sw := fun t ht => sr2bk_lt_mul (hvlt t ht) (hjlt t ht)
  have hpAlt : ∀ t < sols.length, posA (sv t) (si t) (sd t) < csr.eOff c.cR := fun t ht => by
    rw [hsv t ht, hsi t ht, hsd t ht]
    have := (hsolA _ (List.getElem_mem ht)).2.1
    have := heOc (sols[t].v.val + 1) sols[t].v.isLt
    omega
  have hpBlt : ∀ t < sols.length, posB (sv t) (sj t) (sl t) <
      csr.lOff (sv t * sr2spN2 c.cI c.cJ sw + sj t + 1) := fun t ht => by
    rw [hsv t ht, hsj t ht, hsl t ht]
    exact (hsolB _ (List.getElem_mem ht)).2.1
  have hhic : ∀ t < sols.length, csr.lOff (sv t * sr2spN2 c.cI c.cJ sw + sj t + 1) ≤
      csr.lOff (c.cR * sr2spN2 c.cI c.cJ sw) := fun t ht => hlOc _ (hidx t ht)
  have hlaE : ∀ t < sols.length, gA (posA (sv t) (si t) (sd t)) +
      (fA (sv t) (si t) (sd t)).length = gA (posA (sv t) (si t) (sd t) + 1) := fun t ht => by
    rw [hsv t ht, hsi t ht, hsd t ht]
    obtain ⟨lst, he, -, -, hl, -⟩ := hlistA _ (List.getElem_mem ht)
    rw [he, hl]
  have hlbE : ∀ t < sols.length, gB (posB (sv t) (sj t) (sl t)) +
      (fB (sv t) (sj t) (sl t)).length = gB (posB (sv t) (sj t) (sl t) + 1) := fun t ht => by
    rw [hsv t ht, hsj t ht, hsl t ht]
    obtain ⟨lst, he, -, -, hl, -⟩ := hlistB _ (List.getElem_mem ht)
    rw [he, hl]
  have hmain := sr2bkMain_meets (lim := lim) (d := dp) (P := sr2bkProg ++ R) (μ := μ)
    (H := H) (w' := w') (KB := KB) (SOLS := SOLS) (nS := sols.length) (POW := POW) (OUT := OUT)
    (SCR := SCR) (cR := c.cR) (n1 := sr2spN1 c.cI c.cJ sw) (n2 := sr2spN2 c.cI c.cJ sw)
    (EOFF := csr.E_OFF) (EI := csr.E_I) (ED := csr.E_D) (LV := csr.L_VAL) (LOFF := csr.L_OFF)
    (GA := GA) (OA := OA) (GB := GB) (OB := OB) (p := 0) (iT := 2) (iRow := 1) (iS := 6)
    (iF := 3) (iO := 5) (iIn := 4)
    (by simp [sr2bkProg]) (by simp [sr2bkProg]) (by simp [sr2bkProg]) (by simp [sr2bkProg])
    (by simp [sr2bkProg]) (by simp [sr2bkProg]) (by simp [sr2bkProg])
    sw csr.eOff (fun q => (csr.eI q).val) (fun q => (csr.eD q).val)
    sv si sd sj sl (fun t => posA (sv t) (si t) (sd t)) (fun t => posB (sv t) (sj t) (sl t))
    (fun t => csr.lOff (sv t * sr2spN2 c.cI c.cJ sw + sj t))
    (fun t => csr.lOff (sv t * sr2spN2 c.cI c.cJ sw + sj t + 1))
    (fun t => gA (posA (sv t) (si t) (sd t))) (fun t => gB (posB (sv t) (sj t) (sl t)))
    (fun t => fA (sv t) (si t) (sd t)) (fun t => fB (sv t) (sj t) (sl t))
    hH1 hH2 hH3 hpow k1 k2 k3 k5 k4 k6 k7 k8 k9
    csr.heOff_mem csr.heOff_mono (fun q hq => (csr.he_mem q hq).1)
    (fun q hq => (csr.he_mem q hq).2) (fun q _ => (csr.eI q).isLt) (fun q _ => ZMod.val_lt _)
    (fun x hx q q' h1 h2 h3 h4 e1 e2 => csr.he_nodup ⟨x, hx⟩ q q' h1 h2 h3 h4 (Fin.ext e1)
      (ZMod.val_injective _ e2))
    (fun t ht => by rw [hsv t ht]; exact (sr2bk_sol_words hseg ht).1)
    (fun t ht => by rw [hsi t ht]; exact (sr2bk_sol_words hseg ht).2.1)
    (fun t ht => by rw [hsd t ht]; exact (sr2bk_sol_words hseg ht).2.2.1)
    (fun t ht => by rw [hsj t ht]; exact (sr2bk_sol_words hseg ht).2.2.2.1)
    (fun t ht => by rw [hsl t ht]; exact (sr2bk_sol_words hseg ht).2.2.2.2)
    (fun t ht => by
      have hv := hvlt t ht
      rw [hsv t ht, hsi t ht, hsd t ht] at *
      obtain ⟨h1, h2, h3, h4⟩ := hsolA _ (List.getElem_mem ht)
      exact ⟨hv, h1, h2, by rw [h3], by rw [h4]⟩)
    (fun t ht => by
      rw [Nat.add_assoc]; exact csr.hlOff_mem _ (hidx t ht).le)
    (fun t ht => by
      rw [Nat.add_assoc, Nat.add_assoc]; exact csr.hlOff_mem _ (hidx t ht))
    (fun t ht => by
      rw [hsv t ht, hsj t ht, hsl t ht]; exact (hsolB _ (List.getElem_mem ht)).1)
    hpBlt
    (fun t ht => by rw [hsv t ht, hsj t ht]; exact csr.hl_len sols[t].v sols[t].j)
    (fun t ht q1 q2 h1 h2 h3 => by
      rw [hsv t ht, hsj t ht] at h1 h3
      exact csr.hl_sorted sols[t].v sols[t].j q1 q2 h1 h2 h3)
    (fun t ht => by
      rw [hsv t ht, hsj t ht, hsl t ht]; exact (hsolB _ (List.getElem_mem ht)).2.2)
    (fun t ht => hGA _ (hpAlt t ht).le)
    (fun t ht => by
      rw [Nat.add_assoc, hGA _ (hpAlt t ht), hlaE t ht])
    (fun t ht u hu => by
      have key : ∀ a b e : ℕ, a = sols[t].v.val → b = sols[t].i.val → e = sols[t].d.val →
          ∀ u (hu : u < (fA a b e).length),
            μ (OA + gA (posA a b e) + u) = ((fA a b e)[u] : ℤ) := by
        rintro a b e rfl rfl rfl u hu
        obtain ⟨lst, he, -, -, -, hv⟩ := hlistA _ (List.getElem_mem ht)
        subst he
        exact hv u hu
      exact key _ _ _ (hsv t ht) (hsi t ht) (hsd t ht) u hu)
    (fun t ht => hGB _ (by have := hpBlt t ht; have := hhic t ht; omega))
    (fun t ht => by
      rw [Nat.add_assoc, hGB _ (by have := hpBlt t ht; have := hhic t ht; omega), hlbE t ht])
    (fun t ht u hu => by
      have key : ∀ a b e : ℕ, a = sols[t].v.val → b = sols[t].j.val → e = sols[t].l.val →
          ∀ u (hu : u < (fB a b e).length),
            μ (OB + gB (posB a b e) + u) = ((fB a b e)[u] : ℤ) := by
        rintro a b e rfl rfl rfl u hu
        obtain ⟨lst, he, -, -, -, hv⟩ := hlistB _ (List.getElem_mem ht)
        subst he
        exact hv u hu
      exact key _ _ _ (hsv t ht) (hsj t ht) (hsl t ht) u hu)
    (by rw [hall]; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (by have := heOc 0 (Nat.zero_le _); omega) (by omega) (by omega) (by omega)
    (fun t ht => by have := hidx t ht; omega)
    (fun t ht => by have := hpAlt t ht; omega)
    (fun t ht => by have := hpBlt t ht; have := hhic t ht; omega)
    (fun t ht => by
      have := hlaE t ht; have := hgAc (posA (sv t) (si t) (sd t) + 1) (hpAlt t ht); omega)
    (fun t ht => by
      have := hlbE t ht; have := hpBlt t ht; have := hhic t ht
      have := hgBc (posB (sv t) (sj t) (sl t) + 1) (by omega); omega)
    (fun t ht => by have := hhic t ht; omega) (by omega)
    (fun hn => by
      have h1 := hilt 0 hn; have h2 := hjlt 0 hn
      have hn1 : sr2spN1 c.cI c.cJ sw ≤ X := by
        have := Nat.le_mul_of_pos_right (sr2spN1 c.cI c.cJ sw) (show 0 < sr2spN2 c.cI c.cJ sw by omega)
        omega
      have : c.cR * (sr2spN1 c.cI c.cJ sw * 2 ^ w') ≤ X ^ 2 * 2 ^ w := by
        calc c.cR * (sr2spN1 c.cI c.cJ sw * 2 ^ w') ≤ X * (X * 2 ^ w) :=
              Nat.mul_le_mul hcRX.le (Nat.mul_le_mul hn1 hww)
          _ = X ^ 2 * 2 ^ w := by ring
      omega)
    (fun t ht => by have := hhic t ht; omega)
    (fun t ht => by
      have := hhic t ht; have := hllt t ht
      have : (((csr.lOff (sv t * sr2spN2 c.cI c.cJ sw + sj t + 1)) + 2 ^ w' + sl t + 1 : ℕ) : ℤ) ≤
          lim.space := by exact_mod_cast (show _ ≤ lim.space by omega)
      omega)
    hNs hNw (by omega)
  refine hmain.mono ?_ ?_
  · rw [hall]
    have e1 : sols.length * (40 * w' + 400) = 40 * (sols.length * w') + 400 * sols.length := by
      ring
    have e2 : (w + 1) * sols.length = w * sols.length + sols.length := by ring
    have h1 : sols.length * w' ≤ w * sols.length := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hw
    have h2 : c.cR ≤ c.cR * (sr2spN2 c.cI c.cJ sw + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [e1]
    omega
  · rintro r μ' ⟨hr, hseg', hlow⟩
    rw [hall] at hr hseg'
    exact ⟨recs, hrnd, hrmem, hr, hseg', hlow⟩

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Merge: abstract sides for the kid CSR (`ModSr2StepCorrMergeCsr`)

* `Sr2mgcSrc`: an original side (records `a < n` with row, name, full value) that lists the residue
  sets `S v i` exactly;
* `sr2mgc_red_mem`: the reduced sets `(S v i).image reduceMod` are the groups of the sorted side;
* `sr2mgc_off`: `akkCsr_off` of a monotone key along the groups;
* `Sr2mgcOut` and `sr2mgc_out_of`: the memory output of one side (`Sr2mgSideOut`) in terms of the
  groups `sr2mgGr` and representatives `sr2mgRep`;
* `sr2mgc_seg`: a segment of a duplicate-free list.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- An original side: records `a < n` with row `row a < cR`, name `nm a < nX`, full value `x a`,
listing the residue sets `S v i` exactly. -/
structure Sr2mgcSrc (cR nX w n : ℕ) (row nm x : ℕ → ℕ)
    (S : Fin cR → Fin nX → Finset (ZMod (2 ^ w))) : Prop where
  row_lt : ∀ a < n, row a < cR
  nm_lt : ∀ a < n, nm a < nX
  sound : ∀ a (ha : a < n), ∃ z ∈ S ⟨row a, row_lt a ha⟩ ⟨nm a, nm_lt a ha⟩, z.val = x a
  complete : ∀ v i z, z ∈ S v i → ∃ a < n, row a = v.val ∧ nm a = i.val ∧ x a = z.val

section
variable {cR nX w w' n : ℕ} {row nm x : ℕ → ℕ} {S : Fin cR → Fin nX → Finset (ZMod (2 ^ w))}
  {ord : List ℕ}

/-- The reduced sets are the groups. -/
theorem sr2mgc_red_mem (hw : w' ≤ w) (hsrc : Sr2mgcSrc cR nX w n row nm x S)
    (hS : Sr2mgSorted row nm x nX w' n ord) (v : Fin cR) (i : Fin nX) (z' : ZMod (2 ^ w')) :
    z' ∈ (S v i).image (reduceMod hw) ↔
      ∃ t < (sr2mgGr row nm x nX w' ord).length, row (sr2mgRep row nm x nX w' ord t) = v.val ∧
        nm (sr2mgRep row nm x nX w' ord t) = i.val ∧
        x (sr2mgRep row nm x nX w' ord t) % 2 ^ w' = z'.val := by
  constructor
  · intro hz'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
    obtain ⟨a, ha, h1, h2, h3⟩ := hsrc.complete v i z hz
    obtain ⟨t, ht, e1, e2, e3⟩ := hS.cover ha
    refine ⟨t, ht, e1.trans h1, e2.trans h2, ?_⟩
    rw [e3, h3, sr2sp_reduce_val]
  · rintro ⟨t, ht, h1, h2, h3⟩
    have hr := hS.rep_lt ht
    obtain ⟨z, hz, hzx⟩ := hsrc.sound _ hr
    have e1 : (⟨row (sr2mgRep row nm x nX w' ord t), hsrc.row_lt _ hr⟩ : Fin cR) = v := Fin.ext h1
    have e2 : (⟨nm (sr2mgRep row nm x nX w' ord t), hsrc.nm_lt _ hr⟩ : Fin nX) = i := Fin.ext h2
    rw [e1, e2] at hz
    refine Finset.mem_image.2 ⟨z, hz, ?_⟩
    apply ZMod.val_injective
    rw [sr2sp_reduce_val, hzx, h3]

/-- A key that is a monotone function of `κ` on the records is monotone along the groups. -/
theorem sr2mgc_key_mono (hS : Sr2mgSorted row nm x nX w' n ord) (F : ℕ → ℕ)
    (hF : ∀ a b, a ≤ b → F a ≤ F b) (ky : ℕ → ℕ) (hky : ∀ a < n, ky a = F (row a * nX + nm a)) :
    ∀ t1 t2, t1 ≤ t2 → t2 < (sr2mgGr row nm x nX w' ord).length →
      ky (sr2mgRep row nm x nX w' ord t1) ≤ ky (sr2mgRep row nm x nX w' ord t2) := by
  intro t1 t2 h12 ht2
  have h := hS.key_mono F hF t1 t2 h12 ht2
  rw [hky _ (hS.rep_lt (by omega)), hky _ (hS.rep_lt ht2)]
  exact h

end

/-- Offsets of a monotone key with all values below `B`. -/
theorem sr2mgc_off (key : ℕ → ℕ) (len B : ℕ)
    (hmono : ∀ t1 t2, t1 ≤ t2 → t2 < len → key t1 ≤ key t2) (hB : ∀ t < len, key t < B) :
    akkCsr_off key len B = len ∧ (∀ b, akkCsr_off key len b ≤ len) ∧
      ∀ b t, t < len → ((akkCsr_off key len b ≤ t ∧ t < akkCsr_off key len (b + 1)) ↔ key t = b) := by
  refine ⟨?_, fun b => (sr2mg_akkOff_iff key len b hmono).1,
    fun b t ht => sr2mg_akkOff_range key len b t hmono ht⟩
  obtain ⟨h1, h2⟩ := sr2mg_akkOff_iff key len B hmono
  by_contra hne
  have := (h2 (akkCsr_off key len B) (by omega)).2 (hB _ (by omega))
  omega

theorem sr2mgc_off_mono (key : ℕ → ℕ) (len b : ℕ) : akkCsr_off key len b ≤ akkCsr_off key len (b + 1) := by
  rw [akkCsr_off_succ]; omega

/-- `a·n + b = c·n + d` with `b, d < n` gives `a = c`, `b = d`. -/
theorem sr2mgc_divmod {a b c d n : ℕ} (hb : b < n) (hd : d < n) (h : a * n + b = c * n + d) :
    a = c ∧ b = d := by
  have hab : a = c := by
    rcases Nat.lt_trichotomy a c with hlt | heq | hgt
    · have : (a + 1) * n ≤ c * n := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · exact heq
    · have : (c + 1) * n ≤ a * n := Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  subst hab
  exact ⟨rfl, by omega⟩

/-! ## The memory output of one side -/

/-- The output of one side at `BASE` in terms of the groups. -/
def Sr2mgcOut (μ' : ℕ → ℤ) (row nm x ky : ℕ → ℕ) (nX w' n nO BASE END : ℕ) (ord : List ℕ) :
    Prop :=
  ∃ GS ORD OFFO : ℕ, BASE + 5 ≤ ORD ∧ ORD + n ≤ GS ∧ GS + 4 * n + 1 ≤ OFFO ∧ OFFO + nO + 1 ≤ END ∧
    μ' BASE = (GS : ℤ) ∧ μ' (BASE + 1) = ((GS + n + 1 : ℕ) : ℤ) ∧
    μ' (BASE + 2) = ((GS + n + 1 + n : ℕ) : ℤ) ∧ μ' (BASE + 3) = (OFFO : ℤ) ∧
    μ' (BASE + 4) = (ORD : ℤ) ∧
    (∀ s < n, μ' (ORD + s) = (ord.getD s 0 : ℤ)) ∧
    (∀ t < (sr2mgGr row nm x nX w' ord).length,
      μ' (GS + t) = ((sr2mgGr row nm x nX w' ord).getD t 0 : ℤ) ∧
      μ' (GS + n + 1 + t) = (nm (sr2mgRep row nm x nX w' ord t) : ℤ) ∧
      μ' (GS + n + 1 + n + t) = ((x (sr2mgRep row nm x nX w' ord t) % 2 ^ w' : ℕ) : ℤ)) ∧
    μ' (GS + (sr2mgGr row nm x nX w' ord).length) = (n : ℤ) ∧
    (∀ b ≤ nO, μ' (OFFO + b) = (akkCsr_off (fun t => ky (sr2mgRep row nm x nX w' ord t))
        (sr2mgGr row nm x nX w' ord).length b : ℤ))

theorem sr2mgc_out_of {μs μ' : ℕ → ℤ} {off : ℕ → ℕ}
    {nCell q g NA VA w' nX mO fO nK nO n BASE END : ℕ}
    (h : Sr2mgSideOut μs μ' off nCell q g NA VA w' nX mO fO nK nO n BASE END)
    (hlen : (sr2mgOrd μs off nCell q g NA VA w' nX nK n).length = n) :
    Sr2mgcOut μ' (fun a => sr2mgCellOf off nCell a / q) (sr2mgNameOf μs off nCell q g NA)
      (sr2mgXv μs VA) (sr2mgOk μs off nCell q g NA mO fO) nX w' n nO BASE END
      (sr2mgOrd μs off nCell q g NA VA w' nX nK n) := by
  obtain ⟨GS, ORD, OFFO, b1, b2, b3, b4, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hG : sr2mgSt (sr2mgRk (sr2mgKap μs off nCell q g NA nX) (sr2mgRv μs VA w') (2 ^ w'))
      (sr2mgOrd μs off nCell q g NA VA w' nX nK n) n =
      sr2mgGr (fun a => sr2mgCellOf off nCell a / q) (sr2mgNameOf μs off nCell q g NA)
        (sr2mgXv μs VA) nX w' (sr2mgOrd μs off nCell q g NA VA w' nX nK n) := by
    unfold sr2mgGr; rw [hlen]; rfl
  rw [hG] at h7 h8 h9
  exact ⟨GS, ORD, OFFO, b1, b2, b3, b4, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ## Segments -/

theorem sr2mgc_seg {ord : List ℕ} (hnd : ord.Nodup) {A B : ℕ} (hAB : A ≤ B) (hB : B ≤ ord.length) :
    ((ord.drop A).take (B - A)).Nodup ∧
    (∀ a, a ∈ (ord.drop A).take (B - A) ↔ ∃ s, A ≤ s ∧ s < B ∧ ord.getD s 0 = a) ∧
    ((ord.drop A).take (B - A)).length = B - A ∧
    ∀ t (ht : t < ((ord.drop A).take (B - A)).length),
      ((ord.drop A).take (B - A))[t] = ord.getD (A + t) 0 := by
  have hlen : ((ord.drop A).take (B - A)).length = B - A := by
    simp only [List.length_take, List.length_drop]; omega
  have hget : ∀ t (ht : t < ((ord.drop A).take (B - A)).length),
      ((ord.drop A).take (B - A))[t] = ord.getD (A + t) 0 := by
    intro t ht
    rw [List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ _ (by omega)]
  refine ⟨hnd.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _)), fun a => ?_, hlen,
    hget⟩
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨A + t, by omega, by omega, (hget t ht).symm⟩
  · rintro ⟨s, h1, h2, rfl⟩
    exact ⟨s - A, by omega, by rw [hget _ (by omega), Nat.add_sub_cancel' h1]⟩

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Merge: the kid CSR with inverse lists from two sorted sides (`ModSr2StepCorrMergeKidAt`)

`Sr2mgcKid` is the body of `Sr2spKidAt` for an abstract kid instance `inst` and abstract inverse
list sets `PA`, `PB`. `sr2mgc_kid` builds it from the two side outputs (`Sr2mgcOut`), the sources
(`Sr2mgcSrc`) and the sorted orders: the kid's first side is side A (key = row), the second side is
side B (key = `row·n2 + name`), the table is at `ENDB`, the header at `KB … KB + 9`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `Sr2spKidAt` for an abstract instance and abstract inverse-list sets. -/
def Sr2mgcKid {cR n1 n2 w' : ℕ} (inst : SrListInst cR n1 n2 w') (PA PB : ℕ → ℕ → ℕ → Finset ℕ)
    (μ : ℕ → ℤ) (KB KEND : ℕ) : Prop :=
  ∃ (csr : SrListCsr inst μ) (GA OA GB OB : ℕ) (gA gB : ℕ → ℕ),
    μ KB = (csr.T_TAB : ℤ) ∧ μ (KB + 1) = (csr.E_OFF : ℤ) ∧ μ (KB + 2) = (csr.E_I : ℤ) ∧
    μ (KB + 3) = (csr.E_D : ℤ) ∧ μ (KB + 4) = (csr.L_OFF : ℤ) ∧ μ (KB + 5) = (csr.L_VAL : ℤ) ∧
    μ (KB + 6) = (GA : ℤ) ∧ μ (KB + 7) = (OA : ℤ) ∧ μ (KB + 8) = (GB : ℤ) ∧
    μ (KB + 9) = (OB : ℤ) ∧
    KB + 10 ≤ csr.T_TAB ∧ csr.T_TAB + n1 * n2 ≤ KEND ∧
    KB + 10 ≤ csr.E_OFF ∧ csr.E_OFF + cR + 1 ≤ KEND ∧
    KB + 10 ≤ csr.E_I ∧ csr.E_I + csr.eOff cR ≤ KEND ∧
    KB + 10 ≤ csr.E_D ∧ csr.E_D + csr.eOff cR ≤ KEND ∧
    KB + 10 ≤ csr.L_OFF ∧ csr.L_OFF + cR * n2 + 1 ≤ KEND ∧
    KB + 10 ≤ csr.L_VAL ∧ csr.L_VAL + csr.lOff (cR * n2) ≤ KEND ∧
    KB + 10 ≤ GA ∧ GA + csr.eOff cR + 1 ≤ KEND ∧
    KB + 10 ≤ OA ∧ OA + gA (csr.eOff cR) ≤ KEND ∧
    KB + 10 ≤ GB ∧ GB + csr.lOff (cR * n2) + 1 ≤ KEND ∧
    KB + 10 ≤ OB ∧ OB + gB (csr.lOff (cR * n2)) ≤ KEND ∧
    (∀ x < csr.lOff (cR * n2), 0 ≤ μ (csr.L_VAL + x) ∧ μ (csr.L_VAL + x) < 2 ^ w') ∧
    (∀ p ≤ csr.eOff cR, μ (GA + p) = (gA p : ℤ)) ∧
    (∀ (v : Fin cR) (p : ℕ), csr.eOff v.val ≤ p → p < csr.eOff (v.val + 1) →
      ∃ lst : List ℕ, lst.Nodup ∧
        (∀ a, a ∈ lst ↔ a ∈ PA v.val (csr.eI p).val (csr.eD p).val) ∧
        gA p + lst.length = gA (p + 1) ∧ ∀ t (ht : t < lst.length), μ (OA + gA p + t) = (lst[t] : ℤ)) ∧
    (∀ p ≤ csr.lOff (cR * n2), μ (GB + p) = (gB p : ℤ)) ∧
    (∀ (v : Fin cR) (x : Fin n2) (p : ℕ),
      csr.lOff (v.val * n2 + x.val) ≤ p →
      p < csr.lOff (v.val * n2 + x.val + 1) →
      ∃ lst : List ℕ, lst.Nodup ∧
        (∀ b, b ∈ lst ↔ b ∈ PB v.val x.val (μ (csr.L_VAL + p)).toNat) ∧
        gB p + lst.length = gB (p + 1) ∧ ∀ t (ht : t < lst.length), μ (OB + gB p + t) = (lst[t] : ℤ))

theorem sr2mgc_kidAt_of {numR numJ w nP : ℕ} {c : Sr2Tup numR numJ w nP} {w' : ℕ} {hw : w' ≤ w}
    {sw : Bool} {μ μ' : ℕ → ℤ} {H KB KEND : ℕ}
    (h : Sr2mgcKid (sr2spInst c.ti hw sw) (sr2spPreA sw μ H c.cJ w') (sr2spPreB sw μ H c.cJ w') μ'
      KB KEND) : Sr2spKidAt μ H c hw sw μ' KB KEND := h

section
variable {cR n1 n2 w w' : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The kid CSR from two sorted sides.** -/
theorem sr2mgc_kid (hw : w' ≤ w) {inst : SrListInst cR n1 n2 w'} {PA PB : ℕ → ℕ → ℕ → Finset ℕ}
    {μ' : ℕ → ℤ} {KB ENDA ENDB nA nB : ℕ}
    {rowA nmA xA kyA rowB nmB xB kyB : ℕ → ℕ} {ordA ordB : List ℕ}
    {SA : Fin cR → Fin n1 → Finset (ZMod (2 ^ w))} {SB : Fin cR → Fin n2 → Finset (ZMod (2 ^ w))}
    (hEi : ∀ v i, inst.E v i = (SA v i).image (reduceMod hw))
    (hLi : ∀ v j, inst.L v j = (SB v j).image (reduceMod hw))
    (hn1 : 0 < n1) (hn2 : 0 < n2)
    (srcA : Sr2mgcSrc cR n1 w nA rowA nmA xA SA) (srcB : Sr2mgcSrc cR n2 w nB rowB nmB xB SB)
    (sA : Sr2mgSorted rowA nmA xA n1 w' nA ordA) (sB : Sr2mgSorted rowB nmB xB n2 w' nB ordB)
    (hkA : ∀ a < nA, kyA a = rowA a) (hkB : ∀ a < nB, kyB a = rowB a * n2 + nmB a)
    (hPA : ∀ v < cR, ∀ i < n1, ∀ d b,
      b ∈ PA v i d ↔ b < nA ∧ rowA b = v ∧ nmA b = i ∧ xA b % 2 ^ w' = d)
    (hPB : ∀ v < cR, ∀ j < n2, ∀ l b,
      b ∈ PB v j l ↔ b < nB ∧ rowB b = v ∧ nmB b = j ∧ xB b % 2 ^ w' = l)
    (oA : Sr2mgcOut μ' rowA nmA xA kyA n1 w' nA cR (KB + 10) ENDA ordA)
    (oB : Sr2mgcOut μ' rowB nmB xB kyB n2 w' nB (cR * n2) ENDA ENDB ordB)
    (hT : ∀ (i : Fin n1) (j : Fin n2), μ' (ENDB + (i.val * n2 + j.val)) = ((inst.T i j).val : ℤ))
    (hK0 : μ' KB = (ENDB : ℤ)) (hK1 : μ' (KB + 1) = μ' (KB + 13))
    (hK2 : μ' (KB + 2) = μ' (KB + 11)) (hK3 : μ' (KB + 3) = μ' (KB + 12))
    (hK4 : μ' (KB + 4) = μ' (ENDA + 3)) (hK5 : μ' (KB + 5) = μ' (ENDA + 2))
    (hK6 : μ' (KB + 6) = μ' (KB + 10)) (hK7 : μ' (KB + 7) = μ' (KB + 14))
    (hK8 : μ' (KB + 8) = μ' ENDA) (hK9 : μ' (KB + 9) = μ' (ENDA + 4)) :
    Sr2mgcKid inst PA PB μ' KB (ENDB + n1 * n2 + w') := by
  obtain ⟨GSA, ORDA, OFA, a1, a2, a3, a4, aG, aN, aV, aO, aR, aOrd, aGrp, aEnd, aOff⟩ := oA
  obtain ⟨GSB, ORDB, OFB, b1, b2, b3, b4, bG, bN, bV, bO, bR, bOrd, bGrp, bEnd, bOff⟩ := oB
  have lA := sA.len
  have lB := sB.len
  have gAl := sA.gr_len_le
  have gBl := sB.gr_len_le
  -- monotone keys
  have hkA' : ∀ a < nA, kyA a = (rowA a * n1 + nmA a) / n1 := by
    intro a ha
    rw [hkA a ha, Nat.add_comm, Nat.add_mul_div_right _ _ hn1, Nat.div_eq_of_lt (srcA.nm_lt a ha),
      Nat.zero_add]
  have mA := sr2mgc_key_mono sA (· / n1) (fun a b h => Nat.div_le_div_right h) kyA hkA'
  have mB := sr2mgc_key_mono sB id (fun a b h => h) kyB hkB
  obtain ⟨oA1, oA2, oA3⟩ := sr2mgc_off _ _ cR mA (fun t ht => by
    show kyA _ < cR
    rw [hkA _ (sA.rep_lt ht)]; exact srcA.row_lt _ (sA.rep_lt ht))
  obtain ⟨oB1, oB2, oB3⟩ := sr2mgc_off _ _ (cR * n2) mB (fun t ht => by
    show kyB _ < cR * n2
    rw [hkB _ (sB.rep_lt ht)]
    exact sr2bk_lt_mul (srcB.row_lt _ (sB.rep_lt ht)) (srcB.nm_lt _ (sB.rep_lt ht)))
  -- rows of the first side
  have rA : ∀ (v p : ℕ), akkCsr_off (fun t => kyA (sr2mgRep rowA nmA xA n1 w' ordA t))
      (sr2mgGr rowA nmA xA n1 w' ordA).length v ≤ p →
      p < akkCsr_off (fun t => kyA (sr2mgRep rowA nmA xA n1 w' ordA t))
        (sr2mgGr rowA nmA xA n1 w' ordA).length (v + 1) →
      p < (sr2mgGr rowA nmA xA n1 w' ordA).length ∧ rowA (sr2mgRep rowA nmA xA n1 w' ordA p) = v := by
    intro v p h1 h2
    have hp : p < (sr2mgGr rowA nmA xA n1 w' ordA).length := lt_of_lt_of_le h2 (oA2 _)
    refine ⟨hp, ?_⟩
    have e : kyA (sr2mgRep rowA nmA xA n1 w' ordA p) = v := (oA3 v p hp).1 ⟨h1, h2⟩
    rwa [hkA _ (sA.rep_lt hp)] at e
  have rA' : ∀ (v p : ℕ), p < (sr2mgGr rowA nmA xA n1 w' ordA).length →
      rowA (sr2mgRep rowA nmA xA n1 w' ordA p) = v →
      akkCsr_off (fun t => kyA (sr2mgRep rowA nmA xA n1 w' ordA t))
        (sr2mgGr rowA nmA xA n1 w' ordA).length v ≤ p ∧
      p < akkCsr_off (fun t => kyA (sr2mgRep rowA nmA xA n1 w' ordA t))
        (sr2mgGr rowA nmA xA n1 w' ordA).length (v + 1) := by
    intro v p hp hr
    exact (oA3 v p hp).2 (show kyA _ = v by rw [hkA _ (sA.rep_lt hp)]; exact hr)
  -- cells of the second side
  have kB : ∀ (idx t : ℕ), akkCsr_off (fun t => kyB (sr2mgRep rowB nmB xB n2 w' ordB t))
      (sr2mgGr rowB nmB xB n2 w' ordB).length idx ≤ t →
      t < akkCsr_off (fun t => kyB (sr2mgRep rowB nmB xB n2 w' ordB t))
        (sr2mgGr rowB nmB xB n2 w' ordB).length (idx + 1) →
      t < (sr2mgGr rowB nmB xB n2 w' ordB).length ∧
        sr2mgKk rowB nmB n2 (sr2mgRep rowB nmB xB n2 w' ordB t) = idx := by
    intro idx t h1 h2
    have ht : t < (sr2mgGr rowB nmB xB n2 w' ordB).length := lt_of_lt_of_le h2 (oB2 _)
    refine ⟨ht, ?_⟩
    have e : kyB (sr2mgRep rowB nmB xB n2 w' ordB t) = idx := (oB3 idx t ht).1 ⟨h1, h2⟩
    rw [hkB _ (sB.rep_lt ht)] at e
    exact e
  have rB : ∀ (v x p : ℕ), x < n2 →
      akkCsr_off (fun t => kyB (sr2mgRep rowB nmB xB n2 w' ordB t))
        (sr2mgGr rowB nmB xB n2 w' ordB).length (v * n2 + x) ≤ p →
      p < akkCsr_off (fun t => kyB (sr2mgRep rowB nmB xB n2 w' ordB t))
        (sr2mgGr rowB nmB xB n2 w' ordB).length (v * n2 + x + 1) →
      p < (sr2mgGr rowB nmB xB n2 w' ordB).length ∧ rowB (sr2mgRep rowB nmB xB n2 w' ordB p) = v ∧
        nmB (sr2mgRep rowB nmB xB n2 w' ordB p) = x := by
    intro v x p hx h1 h2
    obtain ⟨hp, e⟩ := kB _ p h1 h2
    exact ⟨hp, sr2mgc_divmod (srcB.nm_lt _ (sB.rep_lt hp)) hx e⟩
  have rB' : ∀ p < (sr2mgGr rowB nmB xB n2 w' ordB).length,
      akkCsr_off (fun t => kyB (sr2mgRep rowB nmB xB n2 w' ordB t))
        (sr2mgGr rowB nmB xB n2 w' ordB).length
        (rowB (sr2mgRep rowB nmB xB n2 w' ordB p) * n2 + nmB (sr2mgRep rowB nmB xB n2 w' ordB p)) ≤ p ∧
      p < akkCsr_off (fun t => kyB (sr2mgRep rowB nmB xB n2 w' ordB t))
        (sr2mgGr rowB nmB xB n2 w' ordB).length
        (rowB (sr2mgRep rowB nmB xB n2 w' ordB p) * n2 + nmB (sr2mgRep rowB nmB xB n2 w' ordB p) + 1) := by
    intro p hp
    exact (oB3 _ p hp).2 (show kyB _ = _ from hkB _ (sB.rep_lt hp))
  -- the CSR
  let eI : ℕ → Fin n1 := fun p => ⟨nmA (sr2mgRep rowA nmA xA n1 w' ordA p) % n1, Nat.mod_lt _ hn1⟩
  let eD : ℕ → ZMod (2 ^ w') := fun p => ((xA (sr2mgRep rowA nmA xA n1 w' ordA p) : ℕ) : ZMod (2 ^ w'))
  have heIv : ∀ p < (sr2mgGr rowA nmA xA n1 w' ordA).length,
      (eI p).val = nmA (sr2mgRep rowA nmA xA n1 w' ordA p) := fun p hp =>
    Nat.mod_eq_of_lt (srcA.nm_lt _ (sA.rep_lt hp))
  have heDv : ∀ p, (eD p).val = xA (sr2mgRep rowA nmA xA n1 w' ordA p) % 2 ^ w' := fun p =>
    ZMod.val_natCast _ _
  let csr : SrListCsr inst μ' :=
    { T_TAB := ENDB, E_OFF := OFA, E_I := GSA + nA + 1, E_D := GSA + nA + 1 + nA, L_OFF := OFB,
      L_VAL := GSB + nB + 1 + nB,
      eOff := akkCsr_off (fun t => kyA (sr2mgRep rowA nmA xA n1 w' ordA t))
        (sr2mgGr rowA nmA xA n1 w' ordA).length
      eI := eI, eD := eD
      lOff := akkCsr_off (fun t => kyB (sr2mgRep rowB nmB xB n2 w' ordB t))
        (sr2mgGr rowB nmB xB n2 w' ordB).length
      hT := fun i j => by rw [Nat.add_assoc]; exact hT i j
      heOff_zero := akkCsr_off_zero _ _
      heOff_mono := fun v _ => sr2mgc_off_mono _ _ v
      heOff_mem := fun v hv => aOff v hv
      he_mem := fun p hp => by
        rw [oA1] at hp
        exact ⟨(aGrp p hp).2.1.trans (by rw [heIv p hp]), (aGrp p hp).2.2.trans (by rw [heDv p])⟩
      he_sound := fun v p h1 h2 => by
        obtain ⟨hp, hrow⟩ := rA v.val p h1 h2
        rw [hEi]
        exact (sr2mgc_red_mem hw srcA sA v (eI p) (eD p)).2
          ⟨p, hp, hrow, (heIv p hp).symm, (heDv p).symm⟩
      he_nodup := fun v p1 p2 h1 h2 h3 h4 hi hd => by
        obtain ⟨hp1, r1⟩ := rA _ _ h1 h2
        obtain ⟨hp2, r2⟩ := rA _ _ h3 h4
        have e1 := congrArg Fin.val hi
        rw [heIv p1 hp1, heIv p2 hp2] at e1
        have e2 := congrArg ZMod.val hd
        rw [heDv, heDv] at e2
        exact sA.rep_inj hp1 hp2 (r1.trans r2.symm) e1 e2
      he_complete := fun v i d hd => by
        rw [hEi] at hd
        obtain ⟨t, ht, h1, h2, h3⟩ := (sr2mgc_red_mem hw srcA sA v i d).1 hd
        obtain ⟨r1, r2⟩ := rA' v.val t ht h1
        exact ⟨t, r1, r2, Fin.ext ((heIv t ht).trans h2), ZMod.val_injective _ ((heDv t).trans h3)⟩
      hlOff_zero := akkCsr_off_zero _ _
      hlOff_mono := fun idx _ => sr2mgc_off_mono _ _ idx
      hlOff_mem := fun idx hidx => bOff idx hidx
      hl_len := fun v j => by
        refine sr2mg_strict_len_le (fun t => xB (sr2mgRep rowB nmB xB n2 w' ordB t) % 2 ^ w') _ _
          (2 ^ w') (fun t1 t2 h1 h12 h2 => ?_) (fun t _ _ => Nat.mod_lt _ (by positivity))
        obtain ⟨-, k1⟩ := kB _ t1 h1 (by omega)
        obtain ⟨ht2, k2⟩ := kB _ t2 (by omega) h2
        exact sB.rr_strict h12 ht2 (k1.trans k2.symm)
      hl_sorted := fun v j p1 p2 h1 h12 h2 => by
        obtain ⟨hp1, k1⟩ := kB _ p1 h1 (by omega)
        obtain ⟨hp2, k2⟩ := kB _ p2 (by omega) h2
        rw [(bGrp p1 hp1).2.2, (bGrp p2 hp2).2.2]
        exact_mod_cast sB.rr_strict h12 hp2 (k1.trans k2.symm)
      hl_mem_iff := fun v j l => by
        rw [hLi, sr2mgc_red_mem hw srcB sB v j l]
        constructor
        · rintro ⟨t, ht, h1, h2, h3⟩
          obtain ⟨r1, r2⟩ := rB' t ht
          rw [h1, h2] at r1 r2
          exact ⟨t, r1, r2, by rw [(bGrp t ht).2.2, h3]⟩
        · rintro ⟨p, h1, h2, h3⟩
          obtain ⟨hp, e1, e2⟩ := rB v.val j.val p j.isLt h1 h2
          rw [(bGrp p hp).2.2] at h3
          exact ⟨p, hp, e1, e2, by exact_mod_cast h3⟩ }
  -- inverse lists
  have ndA : ordA.Nodup := sA.perm.nodup_iff.2 List.nodup_range
  have ndB : ordB.Nodup := sB.perm.nodup_iff.2 List.nodup_range
  have gEA : ∀ p, sr2mgEnd (sr2mgRank rowA nmA xA n1 w') ordA ordA.length p =
      (sr2mgGr rowA nmA xA n1 w' ordA).getD (p + 1) nA := by
    intro p
    show (sr2mgGr rowA nmA xA n1 w' ordA).getD (p + 1) ordA.length = _
    rw [lA]
  have gEB : ∀ p, sr2mgEnd (sr2mgRank rowB nmB xB n2 w' ) ordB ordB.length p =
      (sr2mgGr rowB nmB xB n2 w' ordB).getD (p + 1) nB := by
    intro p
    show (sr2mgGr rowB nmB xB n2 w' ordB).getD (p + 1) ordB.length = _
    rw [lB]
  have invA : ∀ (v : Fin cR) (p : ℕ), csr.eOff v.val ≤ p → p < csr.eOff (v.val + 1) →
      ∃ lst : List ℕ, lst.Nodup ∧
        (∀ a, a ∈ lst ↔ a ∈ PA v.val (csr.eI p).val (csr.eD p).val) ∧
        (sr2mgGr rowA nmA xA n1 w' ordA).getD p nA + lst.length =
          (sr2mgGr rowA nmA xA n1 w' ordA).getD (p + 1) nA ∧
        ∀ t (ht : t < lst.length),
          μ' (ORDA + (sr2mgGr rowA nmA xA n1 w' ordA).getD p nA + t) = (lst[t] : ℤ) := by
    intro v p h1 h2
    obtain ⟨hp, hrow⟩ := rA v.val p h1 h2
    have e0 : (sr2mgGr rowA nmA xA n1 w' ordA).getD p nA = (sr2mgGr rowA nmA xA n1 w' ordA).getD p 0 := by
      rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hp]
    have hlt : (sr2mgGr rowA nmA xA n1 w' ordA).getD p nA <
        (sr2mgGr rowA nmA xA n1 w' ordA).getD (p + 1) nA := by
      rw [← gEA, List.getD_eq_getElem _ _ hp]; exact sr2mgEnd_gt hp
    have hle : (sr2mgGr rowA nmA xA n1 w' ordA).getD (p + 1) nA ≤ ordA.length := by
      rw [← gEA]; exact sr2mgEnd_le hp
    obtain ⟨s1, s2, s3, s4⟩ := sr2mgc_seg ndA hlt.le hle
    refine ⟨_, s1, fun a => ?_, by omega, fun t ht => ?_⟩
    · rw [s2 a, hPA v.val v.isLt _ (csr.eI p).isLt _ a]
      show _ ↔ a < nA ∧ rowA a = v.val ∧ nmA a = (eI p).val ∧ xA a % 2 ^ w' = (eD p).val
      rw [heIv p hp, heDv p, ← hrow, ← sA.run_mem hp a, ← gEA, e0]
    · rw [s4 t ht, Nat.add_assoc, aOrd _ (by omega)]
  have invB : ∀ (v : Fin cR) (x : Fin n2) (p : ℕ),
      csr.lOff (v.val * n2 + x.val) ≤ p → p < csr.lOff (v.val * n2 + x.val + 1) →
      ∃ lst : List ℕ, lst.Nodup ∧
        (∀ b, b ∈ lst ↔ b ∈ PB v.val x.val (μ' (csr.L_VAL + p)).toNat) ∧
        (sr2mgGr rowB nmB xB n2 w' ordB).getD p nB + lst.length =
          (sr2mgGr rowB nmB xB n2 w' ordB).getD (p + 1) nB ∧
        ∀ t (ht : t < lst.length),
          μ' (ORDB + (sr2mgGr rowB nmB xB n2 w' ordB).getD p nB + t) = (lst[t] : ℤ) := by
    intro v x p h1 h2
    obtain ⟨hp, hrow, hnm⟩ := rB v.val x.val p x.isLt h1 h2
    have e0 : (sr2mgGr rowB nmB xB n2 w' ordB).getD p nB = (sr2mgGr rowB nmB xB n2 w' ordB).getD p 0 := by
      rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hp]
    have hlt : (sr2mgGr rowB nmB xB n2 w' ordB).getD p nB <
        (sr2mgGr rowB nmB xB n2 w' ordB).getD (p + 1) nB := by
      rw [← gEB, List.getD_eq_getElem _ _ hp]; exact sr2mgEnd_gt hp
    have hle : (sr2mgGr rowB nmB xB n2 w' ordB).getD (p + 1) nB ≤ ordB.length := by
      rw [← gEB]; exact sr2mgEnd_le hp
    have hval : (μ' (csr.L_VAL + p)).toNat = xB (sr2mgRep rowB nmB xB n2 w' ordB p) % 2 ^ w' := by
      show (μ' (GSB + nB + 1 + nB + p)).toNat = _
      rw [(bGrp p hp).2.2, Int.toNat_natCast]
    obtain ⟨s1, s2, s3, s4⟩ := sr2mgc_seg ndB hlt.le hle
    refine ⟨_, s1, fun a => ?_, by omega, fun t ht => ?_⟩
    · rw [s2 a, hPB v.val v.isLt _ x.isLt _ a, hval, ← hrow, ← hnm, ← sB.run_mem hp a, ← gEB, e0]
    · rw [s4 t ht, Nat.add_assoc, bOrd _ (by omega)]
  have hAl : csr.eOff cR = (sr2mgGr rowA nmA xA n1 w' ordA).length := oA1
  have hBl : csr.lOff (cR * n2) = (sr2mgGr rowB nmB xB n2 w' ordB).length := oB1
  have gAe : (sr2mgGr rowA nmA xA n1 w' ordA).getD (sr2mgGr rowA nmA xA n1 w' ordA).length nA = nA :=
    List.getD_eq_default _ _ le_rfl
  have gBe : (sr2mgGr rowB nmB xB n2 w' ordB).getD (sr2mgGr rowB nmB xB n2 w' ordB).length nB = nB :=
    List.getD_eq_default _ _ le_rfl
  refine ⟨csr, GSA, ORDA, GSB, ORDB, fun p => (sr2mgGr rowA nmA xA n1 w' ordA).getD p nA,
    fun p => (sr2mgGr rowB nmB xB n2 w' ordB).getD p nB, hK0,
    hK1.trans (by rw [show KB + 13 = KB + 10 + 3 by omega]; exact aO),
    hK2.trans (by rw [show KB + 11 = KB + 10 + 1 by omega]; exact aN),
    hK3.trans (by rw [show KB + 12 = KB + 10 + 2 by omega]; exact aV),
    hK4.trans bO, hK5.trans bV, hK6.trans aG,
    hK7.trans (by rw [show KB + 14 = KB + 10 + 4 by omega]; exact aR), hK8.trans bG, hK9.trans bR,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun x hx => ?_, fun p hp => ?_, invA, fun p hp => ?_, invB⟩
  all_goals try (show _ ≤ _; (try dsimp only [csr]); (try simp only [oA1, oB1, gAe, gBe]); omega)
  · rw [hBl] at hx
    show 0 ≤ μ' (GSB + nB + 1 + nB + x) ∧ μ' (GSB + nB + 1 + nB + x) < 2 ^ w'
    rw [(bGrp x hx).2.2]
    exact ⟨by positivity, by exact_mod_cast Nat.mod_lt _ (by positivity)⟩
  · rw [hAl] at hp
    beta_reduce
    rcases Nat.lt_or_ge p (sr2mgGr rowA nmA xA n1 w' ordA).length with h | h
    · rw [(aGrp p h).1, List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]
    · have : p = (sr2mgGr rowA nmA xA n1 w' ordA).length := by omega
      subst this
      rw [aEnd, gAe]
  · rw [hBl] at hp
    beta_reduce
    rcases Nat.lt_or_ge p (sr2mgGr rowB nmB xB n2 w' ordB).length with h | h
    · rw [(bGrp p h).1, List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]
    · have : p = (sr2mgGr rowB nmB xB n2 w' ordB).length := by omega
      subst this
      rw [bEnd, gBe]

end

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Merge: the tuple's two sides as merge inputs (`ModSr2StepCorrMergeSrc`)

From a CSR of the tuple instance (`csr : SrListCsr ti μ`):
* `sr2mgs_reg`: region facts of the tuple in terms of `csr`;
* `sr2mgs_srcE`, `sr2mgs_srcL`: the `E` data (`q = 1, g = 1`) and the `L` data (`q = cJ, g = 0`)
  are sources (`Sr2mgcSrc`) of `ti.E` resp. `ti.L`, read in any memory `μ1` that agrees on them;
* `sr2mgs_preE`, `sr2mgs_preL`: membership in `sr2spPreE` / `sr2spPreL`;
* `sr2mgs_inE`, `sr2mgs_inL`: the side inputs `Sr2mgSideIn`;
* `sr2mgs_sorted`: a source gives the sorted order `Sr2mgSorted`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A source gives the sorted order. -/
theorem sr2mgs_sorted {μ1 : ℕ → ℤ} {off : ℕ → ℕ} {N q g NA VA cR nX w w' n : ℕ}
    {S : Fin cR → Fin nX → Finset (ZMod (2 ^ w))}
    (h : Sr2mgcSrc cR nX w n (fun a => sr2mgCellOf off N a / q) (sr2mgNameOf μ1 off N q g NA)
      (sr2mgXv μ1 VA) S) :
    Sr2mgSorted (fun a => sr2mgCellOf off N a / q) (sr2mgNameOf μ1 off N q g NA) (sr2mgXv μ1 VA)
      nX w' n (sr2mgOrd μ1 off N q g NA VA w' nX (cR * nX) n) :=
  sr2mg_ord_sorted (fun a ha => sr2bk_lt_mul (h.row_lt a ha) (h.nm_lt a ha)) h.nm_lt

section
variable {cR cI cJ w : ℕ} {ti : SrListInst cR cI cJ w} {μ : ℕ → ℤ}

/-- The row of an `E` position. -/
theorem sr2mgs_eRow (csr : SrListCsr ti μ) {a : ℕ} (ha : a < csr.eOff cR) :
    ∃ v < cR, csr.eOff v ≤ a ∧ a < csr.eOff (v + 1) ∧ sr2mgCellOf csr.eOff cR a = v := by
  obtain ⟨v, hv, h1, h2⟩ := sr2bk_row_of csr.eOff csr.heOff_zero ha
  exact ⟨v, hv, h1, h2, sr2mgCellOf_eq csr.heOff_mono hv h1 h2⟩

/-- The cell of an `L` position. -/
theorem sr2mgs_lCell (csr : SrListCsr ti μ) (hcJ : 0 < cJ) {a : ℕ} (ha : a < csr.lOff (cR * cJ)) :
    ∃ v < cR, ∃ j < cJ, csr.lOff (v * cJ + j) ≤ a ∧ a < csr.lOff (v * cJ + j + 1) ∧
      sr2mgCellOf csr.lOff (cR * cJ) a / cJ = v ∧ sr2mgCellOf csr.lOff (cR * cJ) a % cJ = j := by
  obtain ⟨x, hx, h1, h2⟩ := sr2bk_row_of csr.lOff csr.hlOff_zero ha
  have hc := sr2mgCellOf_eq csr.hlOff_mono hx h1 h2
  have hxe : x / cJ * cJ + x % cJ = x := Nat.div_add_mod' x cJ
  have hxv : x / cJ < cR := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  refine ⟨x / cJ, hxv, x % cJ, Nat.mod_lt _ hcJ, by rwa [hxe], by rwa [hxe], by rw [hc], by rw [hc]⟩

theorem sr2mgs_off_chain (csr : SrListCsr ti μ) {v : ℕ} (hv : v ≤ cR) : csr.eOff v ≤ csr.eOff cR :=
  sr2bk_chain csr.eOff csr.heOff_mono v hv

theorem sr2mgs_loff_chain (csr : SrListCsr ti μ) {x : ℕ} (hx : x ≤ cR * cJ) :
    csr.lOff x ≤ csr.lOff (cR * cJ) :=
  sr2bk_chain csr.lOff csr.hlOff_mono x hx

/-- The `E` data is a source of `ti.E`. -/
theorem sr2mgs_srcE (csr : SrListCsr ti μ) {μ1 : ℕ → ℤ} {NA VA : ℕ}
    (hNA : 0 < csr.eOff cR → NA = csr.E_I) (hVA : 0 < csr.eOff cR → VA = csr.E_D)
    (hag : ∀ p < csr.eOff cR, μ1 (csr.E_I + p) = μ (csr.E_I + p) ∧
      μ1 (csr.E_D + p) = μ (csr.E_D + p)) :
    Sr2mgcSrc cR cI w (csr.eOff cR) (fun a => sr2mgCellOf csr.eOff cR a / 1)
      (sr2mgNameOf μ1 csr.eOff cR 1 1 NA) (sr2mgXv μ1 VA) ti.E := by
  have hrec : ∀ a < csr.eOff cR, sr2mgNameOf μ1 csr.eOff cR 1 1 NA a = (csr.eI a).val ∧
      sr2mgXv μ1 VA a = (csr.eD a).val := by
    intro a ha
    rw [hNA (by omega), hVA (by omega)]
    unfold sr2mgNameOf sr2mgXv
    rw [if_pos rfl, (hag a ha).1, (hag a ha).2, (csr.he_mem a ha).1, (csr.he_mem a ha).2]
    exact ⟨Int.toNat_natCast _, Int.toNat_natCast _⟩
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun v i z hz => ?_⟩
  · obtain ⟨v, hv, -, -, hc⟩ := sr2mgs_eRow csr ha
    simp only [Nat.div_one, hc]; exact hv
  · rw [(hrec a ha).1]; exact (csr.eI a).isLt
  · obtain ⟨v, hv, h1, h2, hc⟩ := sr2mgs_eRow csr ha
    have e1 : (⟨sr2mgCellOf csr.eOff cR a / 1, by simp only [Nat.div_one, hc]; exact hv⟩ : Fin cR) =
        ⟨v, hv⟩ := Fin.ext (by simp only [Nat.div_one, hc])
    have e2 : (⟨sr2mgNameOf μ1 csr.eOff cR 1 1 NA a, by rw [(hrec a ha).1]; exact (csr.eI a).isLt⟩ :
        Fin cI) = csr.eI a := Fin.ext (hrec a ha).1
    refine ⟨csr.eD a, ?_, (hrec a ha).2.symm⟩
    convert csr.he_sound ⟨v, hv⟩ a h1 h2 using 2
  · obtain ⟨p, h1, h2, h3, h4⟩ := csr.he_complete v i z hz
    have hp : p < csr.eOff cR := lt_of_lt_of_le h2 (sr2mgs_off_chain csr v.isLt)
    refine ⟨p, hp, ?_, by rw [(hrec p hp).1, h3], by rw [(hrec p hp).2, h4]⟩
    simp only [Nat.div_one]
    exact sr2mgCellOf_eq csr.heOff_mono v.isLt h1 h2

/-- The `L` data is a source of `ti.L`. -/
theorem sr2mgs_srcL (csr : SrListCsr ti μ) (hcJ : 0 < cJ) {μ1 : ℕ → ℤ} {NA VA : ℕ}
    (hVA : 0 < csr.lOff (cR * cJ) → VA = csr.L_VAL)
    (hag : ∀ p < csr.lOff (cR * cJ), μ1 (csr.L_VAL + p) = μ (csr.L_VAL + p))
    (hval : ∀ (v : Fin cR) (j : Fin cJ) (p : ℕ), csr.lOff (v.val * cJ + j.val) ≤ p →
      p < csr.lOff (v.val * cJ + j.val + 1) → ∃ l ∈ ti.L v j, μ (csr.L_VAL + p) = (l.val : ℤ)) :
    Sr2mgcSrc cR cJ w (csr.lOff (cR * cJ)) (fun a => sr2mgCellOf csr.lOff (cR * cJ) a / cJ)
      (sr2mgNameOf μ1 csr.lOff (cR * cJ) cJ 0 NA) (sr2mgXv μ1 VA) ti.L := by
  have hnm : ∀ a, sr2mgNameOf μ1 csr.lOff (cR * cJ) cJ 0 NA a = sr2mgCellOf csr.lOff (cR * cJ) a % cJ := by
    intro a; unfold sr2mgNameOf; rw [if_neg (by norm_num)]
  have hx : ∀ a < csr.lOff (cR * cJ), sr2mgXv μ1 VA a = (μ (csr.L_VAL + a)).toNat := by
    intro a ha; unfold sr2mgXv; rw [hVA (by omega), hag a ha]
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun v j z hz => ?_⟩
  · obtain ⟨v, hv, j, hj, -, -, e1, -⟩ := sr2mgs_lCell csr hcJ ha
    simp only [e1]; exact hv
  · obtain ⟨v, hv, j, hj, -, -, -, e2⟩ := sr2mgs_lCell csr hcJ ha
    rw [hnm, e2]; exact hj
  · obtain ⟨v, hv, j, hj, h1, h2, e1, e2⟩ := sr2mgs_lCell csr hcJ ha
    obtain ⟨l, hl, hlv⟩ := hval ⟨v, hv⟩ ⟨j, hj⟩ a h1 h2
    refine ⟨l, ?_, by rw [hx a ha, hlv, Int.toNat_natCast]⟩
    convert hl using 2
    · exact Fin.ext e1
    · exact Fin.ext (by simp only [hnm, e2])
  · obtain ⟨p, h1, h2, h3⟩ := (csr.hl_mem_iff v j z).1 hz
    have hidx : v.val * cJ + j.val + 1 ≤ cR * cJ := sr2bk_lt_mul v.isLt j.isLt
    have hp : p < csr.lOff (cR * cJ) := lt_of_lt_of_le h2 (sr2mgs_loff_chain csr hidx)
    have hc := sr2mgCellOf_eq csr.hlOff_mono (show v.val * cJ + j.val < cR * cJ by omega) h1 h2
    have hd := sr2mgc_divmod (Nat.mod_lt _ hcJ) j.isLt
      ((Nat.div_add_mod' (sr2mgCellOf csr.lOff (cR * cJ) p) cJ).trans hc)
    refine ⟨p, hp, hd.1, by rw [hnm]; exact hd.2, by rw [hx p hp, h3, Int.toNat_natCast]⟩

/-- The records of the `E` data. -/
theorem sr2mgs_eRec (csr : SrListCsr ti μ) {μ1 : ℕ → ℤ} {NA VA : ℕ}
    (hNA : 0 < csr.eOff cR → NA = csr.E_I) (hVA : 0 < csr.eOff cR → VA = csr.E_D)
    (hag : ∀ p < csr.eOff cR, μ1 (csr.E_I + p) = μ (csr.E_I + p) ∧
      μ1 (csr.E_D + p) = μ (csr.E_D + p)) :
    ∀ a < csr.eOff cR, sr2mgNameOf μ1 csr.eOff cR 1 1 NA a = (csr.eI a).val ∧
      sr2mgXv μ1 VA a = (csr.eD a).val := by
  intro a ha
  rw [hNA (by omega), hVA (by omega)]
  unfold sr2mgNameOf sr2mgXv
  rw [if_pos rfl, (hag a ha).1, (hag a ha).2, (csr.he_mem a ha).1, (csr.he_mem a ha).2]
  exact ⟨Int.toNat_natCast _, Int.toNat_natCast _⟩

/-- Membership in `sr2spPreE`. -/
theorem sr2mgs_preE (csr : SrListCsr ti μ) {μ1 : ℕ → ℤ} {NA VA H w' : ℕ}
    (h5 : μ (H + 5) = csr.E_OFF) (h6 : μ (H + 6) = csr.E_I) (h7 : μ (H + 7) = csr.E_D)
    (hNA : 0 < csr.eOff cR → NA = csr.E_I) (hVA : 0 < csr.eOff cR → VA = csr.E_D)
    (hag : ∀ p < csr.eOff cR, μ1 (csr.E_I + p) = μ (csr.E_I + p) ∧
      μ1 (csr.E_D + p) = μ (csr.E_D + p))
    {v : ℕ} (hv : v < cR) (i d b : ℕ) :
    b ∈ sr2spPreE μ H w' v i d ↔ b < csr.eOff cR ∧ sr2mgCellOf csr.eOff cR b / 1 = v ∧
      sr2mgNameOf μ1 csr.eOff cR 1 1 NA b = i ∧ sr2mgXv μ1 VA b % 2 ^ w' = d := by
  have hrec := sr2mgs_eRec csr hNA hVA hag
  unfold sr2spPreE
  rw [h5, h6, h7]
  simp only [Int.toNat_natCast, Finset.mem_filter, Finset.mem_Ico]
  rw [show csr.E_OFF + v + 1 = csr.E_OFF + (v + 1) by omega, csr.heOff_mem v hv.le,
    csr.heOff_mem (v + 1) hv]
  simp only [Int.toNat_natCast]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hb : b < csr.eOff cR := lt_of_lt_of_le h2 (sr2mgs_off_chain csr hv)
    obtain ⟨e1, e2⟩ := hrec b hb
    refine ⟨hb, by rw [Nat.div_one]; exact sr2mgCellOf_eq csr.heOff_mono hv h1 h2, ?_, ?_⟩
    · rw [e1]; rw [(csr.he_mem b hb).1] at h3; exact_mod_cast h3
    · rw [e2]; rw [(csr.he_mem b hb).2] at h4; exact_mod_cast h4
  · rintro ⟨hb, hc, h3, h4⟩
    obtain ⟨e1, e2⟩ := hrec b hb
    obtain ⟨v', hv', h1, h2, hc'⟩ := sr2mgs_eRow csr hb
    rw [Nat.div_one] at hc
    have : v' = v := hc'.symm.trans hc
    subst this
    refine ⟨⟨h1, h2⟩, ?_, ?_⟩
    · rw [(csr.he_mem b hb).1, ← e1, h3]
    · rw [(csr.he_mem b hb).2, ← e2, ← h4]; push_cast; rfl

/-- Membership in `sr2spPreL`. -/
theorem sr2mgs_preL (csr : SrListCsr ti μ) (hcJ : 0 < cJ) {μ1 : ℕ → ℤ} {NA VA H w' : ℕ}
    (h8 : μ (H + 8) = csr.L_OFF) (h9 : μ (H + 9) = csr.L_VAL)
    (hVA : 0 < csr.lOff (cR * cJ) → VA = csr.L_VAL)
    (hag : ∀ p < csr.lOff (cR * cJ), μ1 (csr.L_VAL + p) = μ (csr.L_VAL + p))
    (hval : ∀ (v : Fin cR) (j : Fin cJ) (p : ℕ), csr.lOff (v.val * cJ + j.val) ≤ p →
      p < csr.lOff (v.val * cJ + j.val + 1) → ∃ l ∈ ti.L v j, μ (csr.L_VAL + p) = (l.val : ℤ))
    {v j : ℕ} (hv : v < cR) (hj : j < cJ) (l b : ℕ) :
    b ∈ sr2spPreL μ H cJ w' v j l ↔ b < csr.lOff (cR * cJ) ∧
      sr2mgCellOf csr.lOff (cR * cJ) b / cJ = v ∧
      sr2mgNameOf μ1 csr.lOff (cR * cJ) cJ 0 NA b = j ∧ sr2mgXv μ1 VA b % 2 ^ w' = l := by
  have hnm : ∀ a, sr2mgNameOf μ1 csr.lOff (cR * cJ) cJ 0 NA a =
      sr2mgCellOf csr.lOff (cR * cJ) a % cJ := by
    intro a; unfold sr2mgNameOf; rw [if_neg (by norm_num)]
  have hx : ∀ a < csr.lOff (cR * cJ), sr2mgXv μ1 VA a = (μ (csr.L_VAL + a)).toNat := by
    intro a ha; unfold sr2mgXv; rw [hVA (by omega), hag a ha]
  have hidx : v * cJ + j + 1 ≤ cR * cJ := sr2bk_lt_mul hv hj
  unfold sr2spPreL
  rw [h8, h9]
  simp only [Int.toNat_natCast, Finset.mem_filter, Finset.mem_Ico]
  rw [show csr.L_OFF + v * cJ + j + 1 = csr.L_OFF + (v * cJ + j + 1) by omega,
    show csr.L_OFF + v * cJ + j = csr.L_OFF + (v * cJ + j) by omega, csr.hlOff_mem _ hidx,
    csr.hlOff_mem _ (by omega)]
  simp only [Int.toNat_natCast, hnm]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hb : b < csr.lOff (cR * cJ) := lt_of_lt_of_le h2 (sr2mgs_loff_chain csr hidx)
    have hc := sr2mgCellOf_eq csr.hlOff_mono (show v * cJ + j < cR * cJ by omega) h1 h2
    have hd := sr2mgc_divmod (Nat.mod_lt _ hcJ) hj
      ((Nat.div_add_mod' (sr2mgCellOf csr.lOff (cR * cJ) b) cJ).trans hc)
    obtain ⟨l', -, hl'⟩ := hval ⟨v, hv⟩ ⟨j, hj⟩ b h1 h2
    refine ⟨hb, hd.1, hd.2, ?_⟩
    rw [hx b hb, hl', Int.toNat_natCast]; rw [hl'] at h3; exact_mod_cast h3
  · rintro ⟨hb, hc, h3, h4⟩
    obtain ⟨v', hv', j', hj', h1, h2, e1, e2⟩ := sr2mgs_lCell csr hcJ hb
    have : v' = v := e1.symm.trans hc
    subst this
    have : j' = j := e2.symm.trans h3
    subst this
    obtain ⟨l', -, hl'⟩ := hval ⟨v', hv'⟩ ⟨j', hj'⟩ b h1 h2
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [hx b hb, hl', Int.toNat_natCast] at h4
    rw [hl', ← h4]; push_cast; rfl

/-- The side input of the `E` data. -/
theorem sr2mgs_inE (csr : SrListCsr ti μ) {NA VA mO fO nO nK LIM : ℕ}
    (hNA : 0 < csr.eOff cR → NA = csr.E_I) (hVA : 0 < csr.eOff cR → VA = csr.E_D)
    (hkey : ∀ r < cR, ∀ i < cI, r * mO + fO * i < nO) (hK : cR * cI ≤ nK)
    (b1 : csr.E_OFF + cR < LIM) (b2 : NA + csr.eOff cR ≤ LIM) (b3 : VA + csr.eOff cR ≤ LIM)
    (b4 : 1 ≤ LIM) :
    Sr2mgSideIn μ csr.eOff csr.E_OFF 1 1 NA VA w cI mO fO cR nO nK (csr.eOff cR) LIM := by
  have src := sr2mgs_srcE csr (μ1 := μ) hNA hVA (fun p _ => ⟨rfl, rfl⟩)
  refine ⟨Nat.one_pos, le_rfl, csr.heOff_mem, csr.heOff_mono, csr.heOff_zero, rfl,
    fun a ha _ => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, b1, b2, b3, b4⟩
  · rw [hNA (by omega), (csr.he_mem a ha).1]; positivity
  · rw [hVA (by omega), (csr.he_mem a ha).2, Int.toNat_natCast]
    exact ⟨by positivity, ZMod.val_lt _⟩
  · exact lt_of_lt_of_le (sr2bk_lt_mul (src.row_lt a ha) (src.nm_lt a ha)) hK
  · exact hkey _ (src.row_lt a ha) _ (src.nm_lt a ha)

/-- The side input of the `L` data. -/
theorem sr2mgs_inL (csr : SrListCsr ti μ) (hcJ : 0 < cJ) {NA VA mO fO nO nK LIM : ℕ}
    (hVA : 0 < csr.lOff (cR * cJ) → VA = csr.L_VAL)
    (hval : ∀ (v : Fin cR) (j : Fin cJ) (p : ℕ), csr.lOff (v.val * cJ + j.val) ≤ p →
      p < csr.lOff (v.val * cJ + j.val + 1) → ∃ l ∈ ti.L v j, μ (csr.L_VAL + p) = (l.val : ℤ))
    (hkey : ∀ r < cR, ∀ j < cJ, r * mO + fO * j < nO) (hK : cR * cJ ≤ nK)
    (b1 : csr.L_OFF + cR * cJ < LIM) (b2 : NA + csr.lOff (cR * cJ) ≤ LIM)
    (b3 : VA + csr.lOff (cR * cJ) ≤ LIM) (b4 : cJ ≤ LIM) :
    Sr2mgSideIn μ csr.lOff csr.L_OFF cJ 0 NA VA w cJ mO fO (cR * cJ) nO nK (csr.lOff (cR * cJ))
      LIM := by
  have src := sr2mgs_srcL csr hcJ (μ1 := μ) (NA := NA) hVA (fun p _ => rfl) hval
  refine ⟨hcJ, by norm_num, csr.hlOff_mem, csr.hlOff_mono, csr.hlOff_zero, rfl,
    fun a ha h => absurd h (by norm_num), fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, b1, b2,
    b3, b4⟩
  · obtain ⟨v, hv, j, hj, h1, h2, -, -⟩ := sr2mgs_lCell csr hcJ ha
    obtain ⟨l, -, hl⟩ := hval ⟨v, hv⟩ ⟨j, hj⟩ a h1 h2
    rw [hVA (by omega), hl, Int.toNat_natCast]
    exact ⟨by positivity, ZMod.val_lt _⟩
  · exact lt_of_lt_of_le (sr2bk_lt_mul (src.row_lt a ha) (src.nm_lt a ha)) hK
  · exact hkey _ (src.row_lt a ha) _ (src.nm_lt a ha)

end

/-- Region facts of the tuple in terms of its CSR. -/
theorem sr2mgs_reg {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) (μ : ℕ → ℤ) (H TUP TEND : ℕ)
    (hat : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) → Sr2TupAt μ'' H c)
    (csr : SrListCsr c.ti μ) (h4 : μ (H + 4) = csr.T_TAB) (h5 : μ (H + 5) = csr.E_OFF)
    (h6 : μ (H + 6) = csr.E_I) (h7 : μ (H + 7) = csr.E_D) (h8 : μ (H + 8) = csr.L_OFF)
    (h9 : μ (H + 9) = csr.L_VAL) (hcJ : 0 < c.cJ) :
    (∀ v ≤ c.cR, TUP ≤ csr.E_OFF + v ∧ csr.E_OFF + v < TEND) ∧
    (∀ p < csr.eOff c.cR, TUP ≤ csr.E_I + p ∧ csr.E_I + p < TEND ∧ TUP ≤ csr.E_D + p ∧
      csr.E_D + p < TEND) ∧
    (∀ idx ≤ c.cR * c.cJ, TUP ≤ csr.L_OFF + idx ∧ csr.L_OFF + idx < TEND) ∧
    (∀ p < csr.lOff (c.cR * c.cJ), TUP ≤ csr.L_VAL + p ∧ csr.L_VAL + p < TEND) ∧
    (∀ i < c.cI, ∀ j < c.cJ, TUP ≤ csr.T_TAB + i * c.cJ + j ∧ csr.T_TAB + i * c.cJ + j < TEND) := by
  obtain ⟨T', EO', EI', ED', LO', LV', eOff', lOff', eI', eD', g4, g5, g6, g7, g8, g9, hE, hEP,
    hL, hLV, hT⟩ := sr2scl_reg c μ H TUP TEND hat
  have e4 : T' = csr.T_TAB := by have := g4.symm.trans h4; exact_mod_cast this
  have e5 : EO' = csr.E_OFF := by have := g5.symm.trans h5; exact_mod_cast this
  have e6 : EI' = csr.E_I := by have := g6.symm.trans h6; exact_mod_cast this
  have e7 : ED' = csr.E_D := by have := g7.symm.trans h7; exact_mod_cast this
  have e8 : LO' = csr.L_OFF := by have := g8.symm.trans h8; exact_mod_cast this
  have e9 : LV' = csr.L_VAL := by have := g9.symm.trans h9; exact_mod_cast this
  subst e4 e5 e6 e7 e8 e9
  have eo : ∀ v ≤ c.cR, eOff' v = csr.eOff v := by
    intro v hv
    have := (hE v hv).2.1.symm.trans (csr.heOff_mem v hv); exact_mod_cast this
  have lo : ∀ x ≤ c.cR * c.cJ, lOff' x = csr.lOff x := by
    intro x hx
    have := (hL x hx).2.symm.trans (csr.hlOff_mem x hx); exact_mod_cast this
  refine ⟨fun v hv => (hE v hv).1, fun p hp => ?_, fun x hx => (hL x hx).1, fun p hp => ?_,
    fun i hi j hj => hT ⟨i, hi⟩ ⟨j, hj⟩⟩
  · rw [← eo _ le_rfl] at hp
    obtain ⟨a1, a2, -⟩ := hEP p hp
    exact ⟨a1.1, a1.2, a2.1, a2.2⟩
  · obtain ⟨v, hv, j, hj, h1, h2, -, -⟩ := sr2mgs_lCell csr hcJ hp
    have hidx : v * c.cJ + j + 1 ≤ c.cR * c.cJ := sr2bk_lt_mul hv hj
    exact hLV ⟨v, hv⟩ ⟨j, hj⟩ p (by rw [lo (v * c.cJ + j) (by omega)]; exact h1) (by rw [lo _ hidx]; exact h2)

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
# Merge: `sr2sp_merge_rate_done` (`ModSr2StepCorrMergeDone`)

Program `[main, side, ttab, ext, desc, pass, grp, akkBuildCsrBody, gr, sel]`, entry `0`
(`sr2mgMain_meets`). The tuple's `E` data (`q = 1, g = 1`) and `L` data (`q = cJ, g = 0`) are the
two sides (side A is the kid's first side: `E`, or `L` when `sw`). The kid CSR with inverse lists
is `sr2mgc_kid` (`ModSr2StepCorrMergeKidAt`) from the sources `sr2mgs_srcE/L`
(`ModSr2StepCorrMergeSrc`). Need `[2^w, D]`: word `2^w`, cells `O(D·2^w + D²)`, depth `5`.
Cost `6000 (w+1)(E_tot + L_tot + cR(cI+cJ+1) + cI cJ + cR + cI + cJ + 1)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The program. -/
def sr2mgdProg : Program :=
  [sr2mgMainBody 1 2 8 9, sr2mgSideBody 3 5 6 7, sr2mgTtabBody 4, sr2mgExtBody 4, sr2mgDescBody,
    sr2mgPassBody 7, sr2mgGrpBody, akkBuildCsrBody, sr2mgGrBody, sr2mgSelBody]

/-- Need, args `[2^w, TEND − TUP]`. -/
def sr2mgdNeed (ps : List ℕ) : Need :=
  { word := ps.getD 0 0
    cells := 100 + 40 * ps.getD 1 0 + 2 * (ps.getD 1 0 * ps.getD 0 0) +
      8 * (ps.getD 1 0 * ps.getD 1 0) + ps.getD 0 0
    depth := 5 }

theorem sr2mgd_getD_le (ps : List ℕ) (i : ℕ) : ps.getD i 0 + 1 ≤ (ps.map (· + 1)).prod := by
  induction ps generalizing i with
  | nil => simp
  | cons a t ih =>
    have h1 : 1 ≤ (t.map (· + 1)).prod := by
      have := Light.one_le_polyBound 0 1 t; simpa [polyBound] using this
    cases i with
    | zero => simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]; nlinarith
    | succ i =>
      simp only [List.getD_cons_succ, List.map_cons, List.prod_cons]
      have := ih i; nlinarith

theorem sr2mgdNeed_poly : PolyNeedN sr2mgdNeed := by
  refine ⟨8, 2, fun ps => ?_⟩
  set P := (ps.map (· + 1)).prod with hP
  have hP1 : 1 ≤ P := by have := Light.one_le_polyBound 0 1 ps; simpa [polyBound] using this
  have h0 := sr2mgd_getD_le ps 0
  have h1 := sr2mgd_getD_le ps 1
  have hpb : polyBound 8 2 ps = 2 ^ 8 * (P * P) := by rw [← pow_two]; rfl
  have a1 : ps.getD 1 0 * ps.getD 0 0 ≤ P * P := Nat.mul_le_mul (by omega) (by omega)
  have a2 : ps.getD 1 0 * ps.getD 1 0 ≤ P * P := Nat.mul_le_mul (by omega) (by omega)
  have a3 : P ≤ P * P := Nat.le_mul_of_pos_left _ (by omega)
  rw [hpb]
  simp only [sr2mgdNeed]
  refine ⟨by omega, by omega, by omega⟩

/-- The cost of the main procedure. -/
theorem sr2mgd_cost {nA nCA nB nCB nXA nXB cR w w' S : ℕ} (hw : w' ≤ w)
    (hA : nA + nB ≤ S) (hC : nCA + nCB ≤ S) (hK : cR * nXA + cR * nXB ≤ S) (hR : cR ≤ S)
    (hT : nXA * nXB ≤ S) (h1 : 1 ≤ S) :
    sr2mgMainSteps nA nCA nB nCB nXA nXB cR w w' ≤ 6000 * ((w + 1) * S) := by
  unfold sr2mgMainSteps sr2mgSideSteps sr2mgTtabSteps
  have i1 : (nA + nCA) * (40 * w + 200) + (nB + nCB) * (40 * w + 200) ≤ 80 * (w * S) + 400 * S := by
    have e : (nA + nCA) * (40 * w + 200) + (nB + nCB) * (40 * w + 200) =
        (nA + nCA + nB + nCB) * (40 * w + 200) := by ring
    rw [e]
    calc (nA + nCA + nB + nCB) * (40 * w + 200) ≤ (2 * S) * (40 * w + 200) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 80 * (w * S) + 400 * S := by ring
  have i2 : w' * (300 * nA + 600) + w' * (300 * nB + 600) ≤ 1500 * (w * S) := by
    have e : w' * (300 * nA + 600) + w' * (300 * nB + 600) = w' * (300 * (nA + nB) + 1200) := by
      ring
    rw [e]
    calc w' * (300 * (nA + nB) + 1200) ≤ w * (300 * S + 1200 * S) := Nat.mul_le_mul hw (by omega)
      _ = 1500 * (w * S) := by ring
  have i4 : nXA * nXB * (40 * w + 100) ≤ 40 * (w * S) + 100 * S := by
    calc nXA * nXB * (40 * w + 100) ≤ S * (40 * w + 100) := Nat.mul_le_mul_right _ hT
      _ = 40 * (w * S) + 100 * S := by ring
  have e : 6000 * ((w + 1) * S) = 6000 * (w * S) + 6000 * S := by ring
  rw [e]
  omega

theorem sr2mgd_mul_le {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B) : a * b ≤ A * B := Nat.mul_le_mul ha hb

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem sr2sp_merge_rate_done : stub_pi% @sr2sp_merge_rate.stmt := by
  refine ⟨sr2mgdProg, 0, sr2mgdNeed, 6000, sr2mgdNeed_poly, ?_⟩
  intro R lim dp numR numJ w nP c μ H TUP TEND POW KB w' hw sw htup hTP hpow hPK hcI hcJ hneed
  classical
  have hat : Sr2TupAt μ H c := htup.1 μ (fun _ _ _ => rfl)
  obtain ⟨hreg, hTH, hHT⟩ := htup
  obtain ⟨csr, h4, h5, h6, h7, h8, h9, hval⟩ := sr2sp_tup_csr hat
  obtain ⟨_, _, _, _, _, _, _, _, -, hP1, hP2, hP3, -⟩ := hat
  obtain ⟨rE, rEP, rL, rLV, rT⟩ := sr2mgs_reg c μ H TUP TEND hreg csr h4 h5 h6 h7 h8 h9 hcJ
  -- the need
  have hNc : KB + (sr2mgdNeed [2 ^ w, TEND - TUP]).cells ≤ lim.space := hneed.cells
  have hNw : ((2 ^ w : ℕ) : ℤ) ≤ lim.word := hneed.word
  have hNs : (lim.space : ℤ) ≤ lim.word := hneed.space
  have hNd : dp + 5 ≤ lim.depth := hneed.depth
  have hcellsE : (sr2mgdNeed [2 ^ w, TEND - TUP]).cells = 100 + 40 * (TEND - TUP) +
      2 * ((TEND - TUP) * 2 ^ w) + 8 * ((TEND - TUP) * (TEND - TUP)) + 2 ^ w := rfl
  -- sizes
  have hRD : c.cR + 1 ≤ TEND - TUP := by
    have := rE 0 (Nat.zero_le _); have := rE c.cR le_rfl; omega
  have hRJD : c.cR * c.cJ + 1 ≤ TEND - TUP := by
    have := rL 0 (Nat.zero_le _); have := rL (c.cR * c.cJ) le_rfl; omega
  have hED : csr.eOff c.cR ≤ TEND - TUP := by
    rcases Nat.eq_zero_or_pos (csr.eOff c.cR) with h | h
    · omega
    · have := rEP 0 h; have := rEP (csr.eOff c.cR - 1) (by omega); omega
  have hLD : csr.lOff (c.cR * c.cJ) ≤ TEND - TUP := by
    rcases Nat.eq_zero_or_pos (csr.lOff (c.cR * c.cJ)) with h | h
    · omega
    · have := rLV 0 h; have := rLV (csr.lOff (c.cR * c.cJ) - 1) (by omega); omega
  have hIJ : c.cI * c.cJ ≤ TEND - TUP := (sr2bk_region c μ H TUP TEND hreg).2
  have hID : c.cI ≤ TEND - TUP := le_trans (Nat.le_mul_of_pos_right _ hcJ) hIJ
  have hJD : c.cJ ≤ TEND - TUP := le_trans (Nat.le_mul_of_pos_left _ hcI) hIJ
  have hw2 : w' < 2 ^ w := lt_of_le_of_lt hw (Nat.lt_two_pow_self)
  have hT0 := rT 0 hcI 0 hcJ
  -- totals
  have hLVw : ∀ x < csr.lOff (c.cR * c.cJ), 0 ≤ μ (csr.L_VAL + x) ∧ μ (csr.L_VAL + x) < 2 ^ w := by
    intro x hx
    obtain ⟨v, hv, j, hj, h1, h2, -, -⟩ := sr2mgs_lCell csr hcJ hx
    obtain ⟨l, -, hl⟩ := hval ⟨v, hv⟩ ⟨j, hj⟩ x h1 h2
    rw [hl]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt l⟩
  have hEt : csr.eOff c.cR = sr2spEtot c := sr2sp_tot_e csr
  have hLt : csr.lOff (c.cR * c.cJ) = sr2spLtot c := sr2sp_tot_l csr hLVw
  -- the pointers read by the main procedure
  obtain ⟨EI, hEI⟩ : ∃ x : ℕ, x = if 0 < csr.eOff c.cR then csr.E_I else 0 := ⟨_, rfl⟩
  obtain ⟨ED, hEDd⟩ : ∃ x : ℕ, x = if 0 < csr.eOff c.cR then csr.E_D else 0 := ⟨_, rfl⟩
  obtain ⟨LV, hLVd⟩ : ∃ x : ℕ, x = if 0 < csr.lOff (c.cR * c.cJ) then csr.L_VAL else 0 := ⟨_, rfl⟩
  have hEI1 : 0 < csr.eOff c.cR → EI = csr.E_I := fun h => by rw [hEI, if_pos h]
  have hED1 : 0 < csr.eOff c.cR → ED = csr.E_D := fun h => by rw [hEDd, if_pos h]
  have hLV1 : 0 < csr.lOff (c.cR * c.cJ) → LV = csr.L_VAL := fun h => by rw [hLVd, if_pos h]
  have hEI0 : csr.eOff c.cR = 0 → EI = 0 := fun h => by rw [hEI, if_neg (by omega)]
  have hED0 : csr.eOff c.cR = 0 → ED = 0 := fun h => by rw [hEDd, if_neg (by omega)]
  have hLV0 : csr.lOff (c.cR * c.cJ) = 0 → LV = 0 := fun h => by rw [hLVd, if_neg (by omega)]
  have bEI : EI + csr.eOff c.cR ≤ KB := by
    rcases Nat.eq_zero_or_pos (csr.eOff c.cR) with h | h
    · rw [hEI0 h, h]; omega
    · rw [hEI1 h]; have := rEP (csr.eOff c.cR - 1) (by omega); omega
  have bED : ED + csr.eOff c.cR ≤ KB := by
    rcases Nat.eq_zero_or_pos (csr.eOff c.cR) with h | h
    · rw [hED0 h, h]; omega
    · rw [hED1 h]; have := rEP (csr.eOff c.cR - 1) (by omega); omega
  have bLV : LV + csr.lOff (c.cR * c.cJ) ≤ KB := by
    rcases Nat.eq_zero_or_pos (csr.lOff (c.cR * c.cJ)) with h | h
    · rw [hLV0 h, h]; omega
    · rw [hLV1 h]; have := rLV (csr.lOff (c.cR * c.cJ) - 1) (by omega); omega
  have hagE : ∀ (μ1 : ℕ → ℤ), (∀ a < KB, μ1 a = μ a) → ∀ p < csr.eOff c.cR,
      μ1 (csr.E_I + p) = μ (csr.E_I + p) ∧ μ1 (csr.E_D + p) = μ (csr.E_D + p) := by
    intro μ1 h1 p hp
    have := rEP p hp
    exact ⟨h1 _ (by omega), h1 _ (by omega)⟩
  have hagL : ∀ (μ1 : ℕ → ℤ), (∀ a < KB, μ1 a = μ a) → ∀ p < csr.lOff (c.cR * c.cJ),
      μ1 (csr.L_VAL + p) = μ (csr.L_VAL + p) := by
    intro μ1 h1 p hp
    have := rLV p hp
    exact h1 _ (by omega)
  -- the hypotheses of the main procedure
  have hH : μ (H + 1) = c.cR ∧ μ (H + 2) = c.cI ∧ μ (H + 3) = c.cJ ∧ μ (H + 4) = csr.T_TAB ∧
      μ (H + 5) = csr.E_OFF ∧ μ (H + 8) = csr.L_OFF ∧
      μ (csr.E_OFF + c.cR) = csr.eOff c.cR ∧ μ (csr.L_OFF + c.cR * c.cJ) = csr.lOff (c.cR * c.cJ) ∧
      (0 < csr.eOff c.cR → μ (H + 6) = EI ∧ μ (H + 7) = ED) ∧
      (0 < csr.lOff (c.cR * c.cJ) → μ (H + 9) = LV) ∧
      (csr.eOff c.cR = 0 → EI = 0 ∧ ED = 0) ∧ (csr.lOff (c.cR * c.cJ) = 0 → LV = 0) :=
    ⟨hP1, hP2, hP3, h4, h5, h8, csr.heOff_mem _ le_rfl, csr.hlOff_mem _ le_rfl,
      fun h => ⟨by rw [hEI1 h, h6], by rw [hED1 h, h7]⟩, fun h => by rw [hLV1 h, h9],
      fun h => ⟨hEI0 h, hED0 h⟩, hLV0⟩
  have hB : H + 10 ≤ KB ∧ c.cR ≤ KB ∧ c.cI ≤ KB ∧ c.cJ ≤ KB ∧ csr.T_TAB ≤ KB ∧ EI ≤ KB ∧
      ED ≤ KB ∧ LV ≤ KB ∧ csr.eOff c.cR ≤ KB ∧ csr.lOff (c.cR * c.cJ) ≤ KB ∧
      csr.E_OFF + c.cR < KB ∧ csr.L_OFF + c.cR * c.cJ < KB := by
    have := rE c.cR le_rfl; have := rL (c.cR * c.cJ) le_rfl
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega⟩
  have hInA : Sr2mgSideIn μ (cond sw csr.lOff csr.eOff) (cond sw csr.L_OFF csr.E_OFF)
      (cond sw c.cJ 1) (cond sw 0 1) (cond sw LV EI) (cond sw LV ED) w (cond sw c.cJ c.cI) 1 0
      (cond sw (c.cR * c.cJ) c.cR) c.cR (c.cR * cond sw c.cJ c.cI)
      (cond sw (csr.lOff (c.cR * c.cJ)) (csr.eOff c.cR)) KB := by
    have := rE c.cR le_rfl; have := rL (c.cR * c.cJ) le_rfl
    cases sw
    · exact sr2mgs_inE csr hEI1 hED1 (fun r hr i _ => by simpa using hr) le_rfl (by omega) bEI bED
        (by omega)
    · exact sr2mgs_inL csr hcJ hLV1 hval (fun r hr j _ => by simpa using hr) le_rfl (by omega) bLV
        bLV (by omega)
  have hInB : Sr2mgSideIn μ (cond sw csr.eOff csr.lOff) (cond sw csr.E_OFF csr.L_OFF)
      (cond sw 1 c.cJ) (cond sw 1 0) (cond sw EI LV) (cond sw ED LV) w (cond sw c.cI c.cJ)
      (cond sw c.cI c.cJ) 1 (cond sw c.cR (c.cR * c.cJ)) (c.cR * cond sw c.cI c.cJ)
      (c.cR * cond sw c.cI c.cJ) (cond sw (csr.eOff c.cR) (csr.lOff (c.cR * c.cJ))) KB := by
    have := rE c.cR le_rfl; have := rL (c.cR * c.cJ) le_rfl
    cases sw
    · exact sr2mgs_inL csr hcJ hLV1 hval (fun r hr j hj => by rw [Nat.one_mul]; exact sr2bk_lt_mul hr hj)
        le_rfl (by omega) bLV bLV (by omega)
    · exact sr2mgs_inE csr hEI1 hED1 (fun r hr i hi => by rw [Nat.one_mul]; exact sr2bk_lt_mul hr hi)
        le_rfl (by omega) bEI bED (by omega)
  -- the table
  let Tv : ℕ → ℕ → ℕ := fun i j => if h : i < c.cI ∧ j < c.cJ then (c.ti.T ⟨i, h.1⟩ ⟨j, h.2⟩).val else 0
  have hTv : ∀ (i : Fin c.cI) (j : Fin c.cJ), Tv i.val j.val = (c.ti.T i j).val := fun i j => by
    simp only [Tv, dif_pos (show i.val < c.cI ∧ j.val < c.cJ from ⟨i.isLt, j.isLt⟩)]
  have hTm : ∀ i < cond sw c.cJ c.cI, ∀ j < cond sw c.cI c.cJ,
      μ (csr.T_TAB + i * cond sw 1 c.cJ + j * cond sw c.cJ 1) =
        ((cond sw (Tv j i) (Tv i j) : ℕ) : ℤ) ∧ cond sw (Tv j i) (Tv i j) < 2 ^ w ∧
        csr.T_TAB + i * cond sw 1 c.cJ + j * cond sw c.cJ 1 < KB := by
    cases sw
    · intro i hi j hj
      have e := hTv ⟨i, hi⟩ ⟨j, hj⟩
      have r := rT i hi j hj
      simp only [Bool.cond_false, Nat.mul_one] at e ⊢
      rw [e, csr.hT ⟨i, hi⟩ ⟨j, hj⟩]
      exact ⟨rfl, ZMod.val_lt _, by omega⟩
    · intro i hi j hj
      have e := hTv ⟨j, hj⟩ ⟨i, hi⟩
      have r := rT j hj i hi
      simp only [Bool.cond_true, Nat.mul_one] at e ⊢
      rw [e, show csr.T_TAB + i + j * c.cJ = csr.T_TAB + j * c.cJ + i by omega, csr.hT ⟨j, hj⟩ ⟨i, hi⟩]
      exact ⟨rfl, ZMod.val_lt _, by omega⟩
  -- space
  have hnA : cond sw (csr.lOff (c.cR * c.cJ)) (csr.eOff c.cR) ≤ TEND - TUP := by cases sw <;> simpa
  have hnB : cond sw (csr.eOff c.cR) (csr.lOff (c.cR * c.cJ)) ≤ TEND - TUP := by cases sw <;> simpa
  have hxA : cond sw c.cJ c.cI ≤ TEND - TUP := by cases sw <;> simpa
  have hxB : cond sw c.cI c.cJ ≤ TEND - TUP := by cases sw <;> simpa
  have hprod : cond sw c.cJ c.cI * cond sw c.cI c.cJ = c.cI * c.cJ := by
    cases sw <;> simp [Nat.mul_comm]
  have hcells : 10 + sr2mgSideCells (cond sw (csr.lOff (c.cR * c.cJ)) (csr.eOff c.cR)) w'
      (c.cR * cond sw c.cJ c.cI) c.cR +
      sr2mgSideCells (cond sw (csr.eOff c.cR) (csr.lOff (c.cR * c.cJ))) w'
      (c.cR * cond sw c.cI c.cJ) (c.cR * cond sw c.cI c.cJ) + c.cI * c.cJ + w' ≤
      (sr2mgdNeed [2 ^ w, TEND - TUP]).cells := by
    rw [hcellsE]
    unfold sr2mgSideCells
    have m1 := sr2mgd_mul_le hnA hw2.le
    have m2 := sr2mgd_mul_le hnB hw2.le
    have m3 := sr2mgd_mul_le (show c.cR ≤ TEND - TUP by omega) hxA
    have m4 := sr2mgd_mul_le (show c.cR ≤ TEND - TUP by omega) hxB
    omega
  have hmain := sr2mgMain_meets (lim := lim) (P := sr2mgdProg ++ R) (p := 0) (iSide := 1)
    (iTtab := 2) (iGr := 8) (iSel := 9) (iExt := 3) (iPass := 5) (iGrp := 6) (iCsr := 7) (iDesc := 4)
    (d := dp) (by simp [sr2mgdProg]) (by simp [sr2mgdProg]) (by simp [sr2mgdProg])
    (by simp [sr2mgdProg]) (by simp [sr2mgdProg]) (by simp [sr2mgdProg]) (by simp [sr2mgdProg])
    (by simp [sr2mgdProg]) (by simp [sr2mgdProg]) (by simp [sr2mgdProg])
    (μ := μ) (H := H) (w := w) (w' := w') (POW := POW) (KB := KB) sw
    (cR := c.cR) (cI := c.cI) (cJ := c.cJ) (TT := csr.T_TAB) (EO := csr.E_OFF) (EI := EI) (ED := ED)
    (LO := csr.L_OFF) (LV := LV) (nE := csr.eOff c.cR) (nL := csr.lOff (c.cR * c.cJ))
    (nA := cond sw (csr.lOff (c.cR * c.cJ)) (csr.eOff c.cR))
    (nB := cond sw (csr.eOff c.cR) (csr.lOff (c.cR * c.cJ)))
    (cond sw csr.lOff csr.eOff) (cond sw csr.eOff csr.lOff) (fun i j => cond sw (Tv j i) (Tv i j))
    (by exact_mod_cast hH) hB hInA hInB hTm ⟨hcI, hcJ⟩ hw (fun b hb => hpow b hb.le) (by omega)
    (by omega) hNs hNw (by omega)
  refine hmain.mono ?_ ?_
  · refine sr2mgd_cost hw ?_ ?_ ?_ (by omega) ?_ (by omega)
    · cases sw <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
    · have : c.cR * c.cJ ≤ c.cR * (c.cI + c.cJ + 1) := Nat.mul_le_mul_left _ (by omega)
      cases sw <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
    · have : c.cR * c.cI + c.cR * c.cJ ≤ c.cR * (c.cI + c.cJ + 1) := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      cases sw <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega
    · rw [hprod]; omega
  · rintro res μ' ⟨ENDA, ENDB, μA, hres, hEA1, hEA2, hEAB, hEB2, hμA, oA, oB, hTab, hK0, hK1, hK2,
      hK3, hK4, hK5, hK6, hK7, hK8, hK9, hlow⟩
    refine ⟨ENDB + cond sw c.cJ c.cI * cond sw c.cI c.cJ + w', hres, by omega, by omega, ?_, hlow⟩
    cases sw
    · simp only [Bool.cond_false] at oA oB hTab
      have srcA := sr2mgs_srcE csr (μ1 := μ) hEI1 hED1 (fun _ _ => ⟨rfl, rfl⟩)
      have srcB := sr2mgs_srcL csr hcJ (μ1 := μA) (NA := LV) hLV1 (hagL μA hμA) hval
      have sA := sr2mgs_sorted (w' := w') srcA
      have sB := sr2mgs_sorted (w' := w') srcB
      exact sr2mgc_kidAt_of (sr2mgc_kid hw (inst := sr2spInst c.ti hw false)
        (SA := c.ti.E) (SB := c.ti.L) (fun _ _ => rfl) (fun _ _ => rfl) hcI hcJ srcA srcB sA sB
        (fun a _ => by simp only [sr2mgOk, Nat.mul_one, Nat.zero_mul, Nat.add_zero])
        (fun a _ => by simp only [sr2mgOk, Nat.one_mul, sr2spN1, sr2spN2, Bool.cond_false, Bool.cond_true])
        (fun v hv i _ d b => sr2mgs_preE csr h5 h6 h7 hEI1 hED1 (fun _ _ => ⟨rfl, rfl⟩) hv i d b)
        (fun v hv j hj l b => sr2mgs_preL csr hcJ h8 h9 hLV1 (hagL μA hμA) hval hv hj l b)
        (sr2mgc_out_of oA sA.len) (sr2mgc_out_of oB sB.len)
        (fun i j => by
          show μ' (ENDB + (i.val * c.cJ + j.val)) = (((reduceMod hw (c.ti.T i j)).val : ℕ) : ℤ)
          rw [hTab i.val i.isLt j.val j.isLt]
          rw [sr2sp_reduce_val, ← hTv i j])
        hK0 hK1 hK2 hK3 hK4 hK5 hK6 hK7 hK8 hK9)
    · simp only [Bool.cond_true] at oA oB hTab
      have srcA := sr2mgs_srcL csr hcJ (μ1 := μ) (NA := LV) hLV1 (fun _ _ => rfl) hval
      have srcB := sr2mgs_srcE csr (μ1 := μA) hEI1 hED1 (hagE μA hμA)
      have sA := sr2mgs_sorted (w' := w') srcA
      have sB := sr2mgs_sorted (w' := w') srcB
      exact sr2mgc_kidAt_of (sr2mgc_kid hw (inst := sr2spInst c.ti hw true)
        (SA := c.ti.L) (SB := c.ti.E) (fun _ _ => rfl) (fun _ _ => rfl) hcJ hcI srcA srcB sA sB
        (fun a _ => by simp only [sr2mgOk, Nat.mul_one, Nat.zero_mul, Nat.add_zero])
        (fun a _ => by simp only [sr2mgOk, Nat.one_mul, sr2spN1, sr2spN2, Bool.cond_false, Bool.cond_true])
        (fun v hv i hi d b => sr2mgs_preL csr hcJ h8 h9 hLV1 (fun _ _ => rfl) hval hv hi d b)
        (fun v hv j _ l b => sr2mgs_preE csr h5 h6 h7 hEI1 hED1 (hagE μA hμA) hv j l b)
        (sr2mgc_out_of oA sA.len) (sr2mgc_out_of oB sB.len)
        (fun i j => by
          show μ' (ENDB + (i.val * c.cI + j.val)) = (((reduceMod hw (c.ti.T j i)).val : ℕ) : ℤ)
          rw [hTab i.val i.isLt j.val j.isLt]
          rw [sr2sp_reduce_val, ← hTv j i])
        hK0 hK1 hK2 hK3 hK4 hK5 hK6 hK7 hK8 hK9)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows root primary driver: base layer for the split `Ends` proof (`ModSr2TopEndsBase`)

The plan-core interface `SrRootPrimaryPlanCore` (with the `READ_IDX`/layout obligations of its
`hPlanSpec`), `SrRootPrimaryPlanFactory.toCore`, arithmetic helpers, the register block
`srTe_regs_ends` (`v 27 … v 53`) and the call/ite budget combinators used by the stage lemmas in
`ModSr2TopEndsS34`, `ModSr2TopEndsS2c`, `ModSr2TopEndsS2ab`, `ModSr2TopEndsTail`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light Filter

lemma srTe_lOff_root_le {x : ListInst} {w : ℕ} {μ1 : ℕ → ℤ}
    (hq : x.q = 2 ^ w) (hn1 : 1 ≤ x.n) (csr : SrListCsr (rootInstOfListInst x w) μ1) :
    csr.lOff (x.n * x.n) ≤ x.n * x.n * x.q := by
  have hstep : ∀ k ≤ x.n * x.n, csr.lOff k ≤ k * 2 ^ w := by
    intro k hk; induction k with
    | zero => rw [csr.hlOff_zero]; simp
    | succ k ih =>
      have hle := csr.hlOff_mono k (by omega)
      have hdiff : csr.lOff (k + 1) - csr.lOff k ≤ 2 ^ w := by
        have hl := csr.hl_len ⟨k / x.n, (Nat.div_lt_iff_lt_mul hn1).mpr (by omega)⟩
          ⟨k % x.n, Nat.mod_lt k hn1⟩
        have hidx : k / x.n * x.n + k % x.n = k := Nat.div_add_mod' k x.n
        simpa [hidx] using hl
      have hk1 := ih (by omega)
      have h3 : csr.lOff (k + 1) ≤ csr.lOff k + 2 ^ w := by omega
      calc csr.lOff (k + 1) ≤ k * 2 ^ w + 2 ^ w := by omega
        _ = (k + 1) * 2 ^ w := by ring
  rw [hq]; exact hstep _ le_rfl

/-- Window-generic core of a route-A planner factory: the fields of `SrRootPrimaryPlanFactory`
used by `srRootPrimarySolve_spec`, with the integer `q`-window abstracted to `win n q`.
Both `SrRootPrimaryPlanFactory` (window `srQWinLo`) and the 2.8532298 factory (window
`srQWinLo2`) map into it. -/
structure SrRootPrimaryPlanCore where
  N0 : ℕ
  M : ℕ
  kThreshNum : ℕ
  P_plan : Program
  iPlan : ℕ
  iBins : ℕ
  iDebits : ℕ
  tPlan : ℕ → ℕ → ℕ → ℕ
  tBins : ℕ → ℕ → ℕ → ℕ
  tDebits : ℕ → ℕ → ℕ → ℕ
  planNeed : List ℕ → Need
  win : ℕ → ℕ → Prop
  hN0 : 16 ≤ N0
  hkThresh_hi : kThreshNum < 90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  hPlanSpec :
    ∀ (Rext : Program) (lim : Limits) (dp : ℕ) (x : ListInst) (w fr : ℕ)
      (μ _μ1 μ2 : ℕ → ℤ)
      (csr : SrListCsr (rootInstOfListInst x w) μ2)
      (R B : ℕ)
      (ctx : SrRootPrimaryTallyCtx R B)
      (T_MASKED READ_BLK READ_I READ_D READ_IDX H_FULL PLAN_SCR : ℕ)
      (readBlk readI : Fin R → Fin x.n) (readD : Fin R → ZMod (2 ^ w))
      (tallyStatic tallyOut : ℕ → Prop),
      x.Pre μ fr → x.q = 2 ^ w →
      N0 ≤ x.n → win x.n x.q →
      1 ≤ x.K → x.K ≤ 2 ^ ((Nat.log2 x.n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) →
      1 ≤ R → R ≤ x.n * x.n → B = Nat.log2 (8 * x.K) + 1 →
      (planNeed [x.n, x.q, x.K]).Ok lim PLAN_SCR (dp + 1) →
      srRootPlanCtxMem ctx x.n x.q w x.K csr.T_TAB csr.E_OFF csr.E_I csr.E_D csr.L_OFF csr.L_VAL
        x.ey T_MASKED READ_BLK READ_I READ_D READ_IDX H_FULL PLAN_SCR μ2 →
      (∀ i j : Fin x.n, μ2 (T_MASKED + i.val * x.n + j.val) =
        if srRootEyMask x i j = true then (((rootInstOfListInst x w).T i j).val : ℤ) else -1) →
      (∀ r : Fin R, μ2 (READ_BLK + r.val) = ((readBlk r).val : ℤ) ∧
        μ2 (READ_I + r.val) = ((readI r).val : ℤ) ∧
        μ2 (READ_D + r.val) = ((readD r).val : ℤ)) →
      (∀ r : Fin R, μ2 (READ_IDX + (readBlk r).val * x.n + (readI r).val) = (r.val : ℤ)) →
      (∀ (v j : Fin x.n) (δ : ZMod (2 ^ w)),
        μ2 (H_FULL + (v.val * x.n + j.val) * x.q + δ.val) =
          (srDemHist (rootInstOfListInst x w) (srRootEyMask x) w v j δ : ℤ)) →
      (∀ a < fr, μ2 a = μ a) →
      (∀ a, tallyStatic a ↔ a < ctx.TALLY_CTX + 32) →
      (∀ a, tallyOut a ↔ ctx.RAW_OUT - 3 * (x.n * x.n * 2 ^ B) ≤ a) →
      ctx.RAW_OUT + 2 * (x.n * x.n * 2 ^ B) = ctx.ACC_CNT →
      ctx.ACC_CNT + x.n * x.n * 2 ^ B = ctx.ACC_SUM →
      ctx.ACC_SUM + x.n * x.n * 2 ^ B = ctx.NPIECES_CELL →
      ctx.NPIECES_CELL + 1 = ctx.BDESC_BASE →
      ctx.BDESC_BASE + 56 * (x.n * x.n) = ctx.RDESC_BASE →
      ctx.RDESC_BASE + 96 * (x.n * x.n) = PLAN_SCR →
      ctx.TALLY_CTX + 32 ≤ ctx.RAW_OUT - 3 * (x.n * x.n * 2 ^ B) →
      (fr + 64 ≤ csr.T_TAB ∧ csr.T_TAB + x.n * x.n ≤ csr.E_OFF ∧ csr.E_OFF + x.n + 1 ≤ csr.E_I ∧
        csr.E_I + x.n * x.n ≤ csr.E_D ∧ csr.E_D + x.n * x.n ≤ csr.L_OFF ∧
        csr.L_OFF + x.n * x.n + 1 ≤ csr.L_VAL ∧ csr.L_VAL + x.n * x.n * x.q ≤ T_MASKED ∧
        T_MASKED + x.n * x.n ≤ READ_BLK ∧ READ_BLK + x.n * x.n ≤ READ_I ∧
        READ_I + x.n * x.n ≤ READ_D ∧ READ_D + x.n * x.n ≤ READ_IDX ∧
        READ_IDX + x.n * x.n ≤ H_FULL ∧ H_FULL + x.n * x.n * x.q ≤ ctx.TALLY_CTX) →
      (∀ b i : Fin x.n, (∀ r : Fin R, ¬(readBlk r = b ∧ readI r = i)) →
        μ2 (READ_IDX + b.val * x.n + i.val) = -1) →
      (∀ r : Fin R, (rootInstOfListInst x w).E (readBlk r) (readI r) = {readD r}) →
      (∀ p < csr.lOff (x.n * x.n),
        0 ≤ μ2 (csr.L_VAL + p) ∧ μ2 (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ)) →
      SrRootPrimaryPlanSpec lim (P_plan ++ Rext) iPlan iBins iDebits (n := x.n)
        ctx (srInstSolSetMasked (rootInstOfListInst x w) (srRootEyMask x) readBlk readI readD)
        (tPlan x.n x.q x.K) (tBins x.n x.q x.K) (tDebits x.n x.q x.K)
        tallyStatic tallyOut μ2 dp


lemma srTe_tw {n t : ℕ} (hn : 1 ≤ n) : 2 * t ≤ 4 * n * n * (t + 1) := by
  have h1 : 1 ≤ n * n := Nat.mul_pos hn hn
  have h2 : 4 * n * n * (t + 1) = 4 * (n * n) * (t + 1) := by ring
  rw [h2]; nlinarith

lemma srTe_X1 {c L g : ℕ} (hc : 0 < c) (hL : 1 ≤ L) : c * L ≤ c * L ^ 3 * (g + 2) := by
  have : L ≤ L ^ 3 := by nlinarith [Nat.one_le_pow 2 L (by omega), pow_succ L 2]
  calc c * L ≤ c * L ^ 3 := Nat.mul_le_mul_left _ this
    _ ≤ c * L ^ 3 * (g + 2) := Nat.le_mul_of_pos_right _ (by omega)

lemma srTe_X2 {c L g : ℕ} (hc : 0 < c) (hL : 1 ≤ L) : c * L * L ≤ c * L ^ 3 * (g + 2) := by
  have : L * L ≤ L ^ 3 := by nlinarith [pow_succ L 2, sq L]
  calc c * L * L = c * (L * L) := by ring
    _ ≤ c * L ^ 3 := Nat.mul_le_mul_left _ this
    _ ≤ c * L ^ 3 * (g + 2) := Nat.le_mul_of_pos_right _ (by omega)

lemma srTe_X4 {c L g : ℕ} (hc : 0 < c) (hL : 1 ≤ L) : g + 2 ≤ c * L ^ 3 * (g + 2) := by
  have : 1 ≤ c * L ^ 3 := Nat.mul_pos hc (Nat.one_le_pow 3 L (by omega))
  nlinarith

lemma srTe_lin_lt {A B i j n : ℕ} (hi : i < n) (hj : j < n) (hAB : A + n * n ≤ B) :
    A + i * n + j < B := by
  have := srTs_idx_lt hi hj; omega

lemma srTe_hist_lt {A B v j d n q : ℕ} (hv : v < n) (hj : j < n) (hd : d < q)
    (hAB : A + n * n * q ≤ B) : A + (v * n + j) * q + d < B := by
  have h1 := srTs_idx_lt hv hj
  have h2 : (v * n + j) * q + d < n * n * q := by
    calc (v * n + j) * q + d < (v * n + j) * q + q := by omega
      _ = (v * n + j + 1) * q := by ring
      _ ≤ n * n * q := Nat.mul_le_mul_right _ h1
  omega

lemma srTe_log2_meets {lim : Limits} {P : Program} {p d n : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some srLog2Body) (hn : 1 ≤ n) (hw : ((2 * n + 2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(n : ℤ)] μ (srLog2Steps n)
      fun r μ' => r = (Nat.log2 n : ℤ) ∧ μ' = μ := by
  obtain ⟨body, hb, he⟩ := srLog2_meets (lim := lim) (d := d) (μ := μ) hp hn hw
  exact ⟨body, hb, he.mono le_rfl fun _ h => ⟨h.2, h.1⟩⟩

lemma srTe_pow2_meets {lim : Limits} {P : Program} {p d e : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some srPow2ScalarBody) (hw : ((2 ^ (e + 1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(e : ℤ)] μ (srPow2ScalarSteps e)
      fun r μ' => r = ((2 ^ e : ℕ) : ℤ) ∧ μ' = μ := by
  have hle : 2 ^ e ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ e)
  obtain ⟨body, hb, he⟩ := srPow2Scalar_meets (lim := lim) (d := d) (μ := μ) (e := e) hp
    (le_trans (by exact_mod_cast hle) hw)
  exact ⟨body, hb, he.mono le_rfl fun _ h => ⟨h.2, h.1⟩⟩

lemma srTe_div_meets {lim : Limits} {P : Program} {p d a b : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some srDivNatBody) (hb : 1 ≤ b) (hw : ((a + b + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(a : ℤ), (b : ℤ)] μ (srDivNatSteps a b)
      fun r μ' => r = ((a / b : ℕ) : ℤ) ∧ μ' = μ := by
  obtain ⟨body, hbd, he⟩ := srDivNat_meets (lim := lim) (d := d) (μ := μ) hp hb hw
  exact ⟨body, hbd, he.mono le_rfl fun _ h => ⟨h.2, h.1⟩⟩

lemma srTe_readE {x : ListInst} {w : ℕ} {b i : Fin x.n} {d : ZMod (2 ^ w)}
    (h : d ∈ (rootInstOfListInst x w).E b i) : (rootInstOfListInst x w).E b i = {d} := by
  simp only [rootInstOfListInst, SrListInst.ofRoot] at h ⊢
  split_ifs at h ⊢ with hc
  · rw [Finset.mem_singleton] at h; rw [h]
  · simp at h

lemma srTe_gv_cast {lim : Limits} {σ : State} {e : Expr} {a b : ℕ}
    (h : SrGives lim σ e (a : ℤ)) (hab : a = b) : SrGives lim σ e (b : ℤ) := hab ▸ h

set_option maxHeartbeats 1000000 in
/-- The register block `v 27 .. v 53` of `srRootPrimarySolveBody`: the monotone arena pointers. -/
theorem srTe_regs_ends {lim : Limits} {P : Program} {d T : ℕ} {rest : Stmt} {loc μ : ℕ → ℤ}
    {Q : State → Prop} {n q K SCRATCH L B twoB M_p powMp pow2Mp nPow nn : ℕ}
    {T_MASKED READ_BLK READ_I READ_D READ_IDX CANDS SIEVE_SCR PHI X_OUT Y_OUT Z_OUT H_FULL TALLY_CTX KNOWN
      POOL_OUT CHOSEN COLL_ARR AUX COLL_OUT BUCKETS RAW_OUT ACC_CNT ACC_SUM NPIECES_CELL BDESC_BASE RDESC_BASE PLAN_SCR : ℕ}
    (h0 : loc 0 = (n : ℤ)) (h1 : loc 1 = (q : ℤ)) (h2 : loc 2 = (K : ℤ))
    (h13 : loc 13 = (SCRATCH : ℤ)) (h18 : loc 18 = (L : ℤ)) (h19 : loc 19 = (B : ℤ))
    (h20 : loc 20 = (twoB : ℤ)) (h22 : loc 22 = (M_p : ℤ)) (h23 : loc 23 = (powMp : ℤ))
    (h24 : loc 24 = (pow2Mp : ℤ)) (h25 : loc 25 = (nPow : ℤ)) (h26 : loc 26 = (nn : ℤ))
    (hq1 : 1 ≤ q) (hnP : 1 ≤ nPow) (htB : 1 ≤ twoB)
        (e27 : T_MASKED = SCRATCH) (e28 : READ_BLK = T_MASKED + nn) (e29 : READ_I = READ_BLK + nn)
    (e30 : READ_D = READ_I + nn) (e31 : READ_IDX = READ_D + nn) (e32 : CANDS = READ_IDX + nn)
    (e33 : SIEVE_SCR = CANDS + 2 * pow2Mp) (e34 : PHI = SIEVE_SCR + 2 * powMp) (e35 : X_OUT = PHI + 1)
    (e36 : Y_OUT = X_OUT + nPow * nPow * q) (e37 : Z_OUT = Y_OUT + nPow * nPow * q) (e38 : H_FULL = Z_OUT + nPow * nPow * (2 * q - 1))
    (e39 : TALLY_CTX = H_FULL + nn * q) (e40 : KNOWN = TALLY_CTX + 32) (e41 : POOL_OUT = KNOWN + 2 * (nn * K + nn * twoB))
    (e42 : CHOSEN = POOL_OUT + n) (e43 : COLL_ARR = CHOSEN + 2 * B) (e44 : AUX = COLL_ARR + pow2Mp)
    (e45 : COLL_OUT = AUX + (2 * L + M_p + 3 * n)) (e46 : BUCKETS = COLL_OUT + 1) (e47 : RAW_OUT = BUCKETS + 3 * nn * twoB)
    (e48 : ACC_CNT = RAW_OUT + 2 * nn * twoB) (e49 : ACC_SUM = ACC_CNT + nn * twoB) (e50 : NPIECES_CELL = ACC_SUM + nn * twoB)
    (e51 : BDESC_BASE = NPIECES_CELL + 1) (e52 : RDESC_BASE = BDESC_BASE + 56 * nn) (e53 : PLAN_SCR = RDESC_BASE + 96 * nn)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : (1024 : ℤ) ≤ lim.word) (hT : 400 ≤ T)
    (hPS : PLAN_SCR ≤ lim.space)
    (hrest : ∀ loc' : ℕ → ℤ, (∀ i < 27, loc' i = loc i) →
      loc' 27 = (T_MASKED : ℤ) → loc' 28 = (READ_BLK : ℤ) → loc' 29 = (READ_I : ℤ) →
      loc' 30 = (READ_D : ℤ) → loc' 31 = (READ_IDX : ℤ) → loc' 32 = (CANDS : ℤ) →
      loc' 33 = (SIEVE_SCR : ℤ) → loc' 34 = (PHI : ℤ) → loc' 35 = (X_OUT : ℤ) →
      loc' 36 = (Y_OUT : ℤ) → loc' 37 = (Z_OUT : ℤ) → loc' 38 = (H_FULL : ℤ) →
      loc' 39 = (TALLY_CTX : ℤ) → loc' 40 = (KNOWN : ℤ) → loc' 41 = (POOL_OUT : ℤ) →
      loc' 42 = (CHOSEN : ℤ) → loc' 43 = (COLL_ARR : ℤ) → loc' 44 = (AUX : ℤ) →
      loc' 45 = (COLL_OUT : ℤ) → loc' 46 = (BUCKETS : ℤ) → loc' 47 = (RAW_OUT : ℤ) →
      loc' 48 = (ACC_CNT : ℤ) → loc' 49 = (ACC_SUM : ℤ) → loc' 50 = (NPIECES_CELL : ℤ) →
      loc' 51 = (BDESC_BASE : ℤ) → loc' 52 = (RDESC_BASE : ℤ) → loc' 53 = (PLAN_SCR : ℤ) →
      Ends lim P d rest ⟨loc', μ⟩ (T - 400) Q) :
    Ends lim P d
      (.set 27 (v 13) ;;                         -- T_MASKED
       .set 28 (v 27 +' v 26) ;;                 -- READ_BLK
       .set 29 (v 28 +' v 26) ;;                 -- READ_I
       .set 30 (v 29 +' v 26) ;;                 -- READ_D
       .set 31 (v 30 +' v 26) ;;                 -- READ_IDX
       .set 32 (v 31 +' v 26) ;;                 -- CANDS
       .set 33 (v 32 +' k 2 *' v 24) ;;          -- SIEVE_SCR
       .set 34 (v 33 +' k 2 *' v 23) ;;          -- PHI
       .set 35 (v 34 +' k 1) ;;                  -- X_OUT
       .set 36 (v 35 +' v 25 *' v 25 *' v 1) ;;  -- Y_OUT
       .set 37 (v 36 +' v 25 *' v 25 *' v 1) ;;  -- Z_OUT
       .set 38 (v 37 +' v 25 *' v 25 *' (k 2 *' v 1 -' k 1)) ;; -- H_FULL (= ipFr)
       .set 39 (v 38 +' v 26 *' v 1) ;;          -- TALLY_CTX
       .set 40 (v 39 +' k 32) ;;                 -- KNOWN
       .set 41 (v 40 +' k 2 *' (v 26 *' v 2 +' v 26 *' v 20)) ;; -- POOL_OUT
       .set 42 (v 41 +' v 0) ;;                  -- CHOSEN
       .set 43 (v 42 +' k 2 *' v 19) ;;          -- COLL_ARR
       .set 44 (v 43 +' v 24) ;;                 -- AUX
       .set 45 (v 44 +' k 2 *' v 18 +' v 22 +' k 3 *' v 0) ;; -- COLL_OUT
       .set 46 (v 45 +' k 1) ;;                  -- BUCKETS (= TALLY_OUT_START)
       .set 47 (v 46 +' k 3 *' v 26 *' v 20) ;;  -- RAW_OUT
       .set 48 (v 47 +' k 2 *' v 26 *' v 20) ;;  -- ACC_CNT
       .set 49 (v 48 +' v 26 *' v 20) ;;         -- ACC_SUM
       .set 50 (v 49 +' v 26 *' v 20) ;;         -- NPIECES_CELL
       .set 51 (v 50 +' k 1) ;;                  -- BDESC_BASE
       .set 52 (v 51 +' k 56 *' v 26) ;;         -- RDESC_BASE
       .set 53 (v 52 +' k 96 *' v 26) ;;         -- PLAN_SCR
       rest) ⟨loc, μ⟩ T Q := by
  have hsp : (PLAN_SCR : ℤ) ≤ lim.word := by omega
  have hqq : q ≤ nPow * nPow * q := Nat.le_mul_of_pos_left _ (Nat.mul_pos hnP hnP)
  have hnq : nPow * nPow ≤ nPow * nPow * q := Nat.le_mul_of_pos_right _ hq1
  have hnq2 : nPow * nPow ≤ nPow * nPow * (2 * q - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h3n : 3 * nn ≤ 3 * nn * twoB := Nat.le_mul_of_pos_right _ htB
  have h2n : 2 * nn ≤ 2 * nn * twoB := Nat.le_mul_of_pos_right _ htB
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  refine sr_setThen (T_MASKED : ℤ) ?_ (srTe_gv_cast (a := SCRATCH) (sr_gv_var h13) e27.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (READ_BLK : ℤ) ?_
    (srTe_gv_cast (a := T_MASKED + nn) (sr_gv_addN (a := T_MASKED) (b := nn) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_var (by simp [h26])) (by omega))
      e28.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (READ_I : ℤ) ?_
    (srTe_gv_cast (a := READ_BLK + nn) (sr_gv_addN (a := READ_BLK) (b := nn) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_var (by simp [h26])) (by omega))
      e29.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (READ_D : ℤ) ?_
    (srTe_gv_cast (a := READ_I + nn) (sr_gv_addN (a := READ_I) (b := nn) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_var (by simp [h26])) (by omega))
      e30.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (READ_IDX : ℤ) ?_
    (srTe_gv_cast (a := READ_D + nn) (sr_gv_addN (a := READ_D) (b := nn) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_var (by simp [h26])) (by omega))
      e31.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (CANDS : ℤ) ?_
    (srTe_gv_cast (a := READ_IDX + nn) (sr_gv_addN (a := READ_IDX) (b := nn) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_var (by simp [h26])) (by omega))
      e32.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (SIEVE_SCR : ℤ) ?_
    (srTe_gv_cast (a := CANDS + 2 * pow2Mp) (sr_gv_addN (a := CANDS) (b := 2 * pow2Mp) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_mulN (a := 2) (b := pow2Mp) (sr_gv_const (c := 2) (by omega)) (sr_gv_var (by simp [h24])) (by omega)) (by omega))
      e33.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (PHI : ℤ) ?_
    (srTe_gv_cast (a := SIEVE_SCR + 2 * powMp) (sr_gv_addN (a := SIEVE_SCR) (b := 2 * powMp) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_mulN (a := 2) (b := powMp) (sr_gv_const (c := 2) (by omega)) (sr_gv_var (by simp [h23])) (by omega)) (by omega))
      e34.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (X_OUT : ℤ) ?_
    (srTe_gv_cast (a := PHI + 1) (sr_gv_addN (a := PHI) (b := 1) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_const (c := 1) (by omega)) (by omega))
      e35.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (Y_OUT : ℤ) ?_
    (srTe_gv_cast (a := X_OUT + nPow * nPow * q) (sr_gv_addN (a := X_OUT) (b := nPow * nPow * q) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_mulN (a := nPow * nPow) (b := q) (sr_gv_mulN (a := nPow) (b := nPow) (sr_gv_var (by simp [h25])) (sr_gv_var (by simp [h25])) (by omega)) (sr_gv_var (by simp [h1])) (by omega)) (by omega))
      e36.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (Z_OUT : ℤ) ?_
    (srTe_gv_cast (a := Y_OUT + nPow * nPow * q) (sr_gv_addN (a := Y_OUT) (b := nPow * nPow * q) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_mulN (a := nPow * nPow) (b := q) (sr_gv_mulN (a := nPow) (b := nPow) (sr_gv_var (by simp [h25])) (sr_gv_var (by simp [h25])) (by omega)) (sr_gv_var (by simp [h1])) (by omega)) (by omega))
      e37.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (H_FULL : ℤ) ?_
    (srTe_gv_cast (a := Z_OUT + nPow * nPow * (2 * q - 1)) (sr_gv_addN (a := Z_OUT) (b := nPow * nPow * (2 * q - 1)) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_mulN (a := nPow * nPow) (b := 2 * q - 1) (sr_gv_mulN (a := nPow) (b := nPow) (sr_gv_var (by simp [h25])) (sr_gv_var (by simp [h25])) (by omega)) (sr_gv_subN (a := 2 * q) (b := 1) (sr_gv_mulN (a := 2) (b := q) (sr_gv_const (c := 2) (by omega)) (sr_gv_var (by simp [h1])) (by omega)) (sr_gv_const (c := 1) (by omega)) (by omega) (by omega)) (by omega)) (by omega))
      e38.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (TALLY_CTX : ℤ) ?_
    (srTe_gv_cast (a := H_FULL + nn * q) (sr_gv_addN (a := H_FULL) (b := nn * q) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_mulN (a := nn) (b := q) (sr_gv_var (by simp [h26])) (sr_gv_var (by simp [h1])) (by omega)) (by omega))
      e39.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (KNOWN : ℤ) ?_
    (srTe_gv_cast (a := TALLY_CTX + 32) (sr_gv_addN (a := TALLY_CTX) (b := 32) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_const (c := 32) (by omega)) (by omega))
      e40.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (POOL_OUT : ℤ) ?_
    (srTe_gv_cast (a := KNOWN + 2 * (nn * K + nn * twoB)) (sr_gv_addN (a := KNOWN) (b := 2 * (nn * K + nn * twoB)) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_mulN (a := 2) (b := nn * K + nn * twoB) (sr_gv_const (c := 2) (by omega)) (sr_gv_addN (a := nn * K) (b := nn * twoB) (sr_gv_mulN (a := nn) (b := K) (sr_gv_var (by simp [h26])) (sr_gv_var (by simp [h2])) (by omega)) (sr_gv_mulN (a := nn) (b := twoB) (sr_gv_var (by simp [h26])) (sr_gv_var (by simp [h20])) (by omega)) (by omega)) (by omega)) (by omega))
      e41.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (CHOSEN : ℤ) ?_
    (srTe_gv_cast (a := POOL_OUT + n) (sr_gv_addN (a := POOL_OUT) (b := n) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_var (by simp [h0])) (by omega))
      e42.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (COLL_ARR : ℤ) ?_
    (srTe_gv_cast (a := CHOSEN + 2 * B) (sr_gv_addN (a := CHOSEN) (b := 2 * B) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_mulN (a := 2) (b := B) (sr_gv_const (c := 2) (by omega)) (sr_gv_var (by simp [h19])) (by omega)) (by omega))
      e43.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (AUX : ℤ) ?_
    (srTe_gv_cast (a := COLL_ARR + pow2Mp) (sr_gv_addN (a := COLL_ARR) (b := pow2Mp) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_var (by simp [h24])) (by omega))
      e44.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (COLL_OUT : ℤ) ?_
    (srTe_gv_cast (a := AUX + 2 * L + M_p + 3 * n) (sr_gv_addN (a := AUX + 2 * L + M_p) (b := 3 * n) (sr_gv_addN (a := AUX + 2 * L) (b := M_p) (sr_gv_addN (a := AUX) (b := 2 * L) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_mulN (a := 2) (b := L) (sr_gv_const (c := 2) (by omega)) (sr_gv_var (by simp [h18])) (by omega)) (by omega)) (sr_gv_var (by simp [h22])) (by omega)) (sr_gv_mulN (a := 3) (b := n) (sr_gv_const (c := 3) (by omega)) (sr_gv_var (by simp [h0])) (by omega)) (by omega))
      (by omega))
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (BUCKETS : ℤ) ?_
    (srTe_gv_cast (a := COLL_OUT + 1) (sr_gv_addN (a := COLL_OUT) (b := 1) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_const (c := 1) (by omega)) (by omega))
      e46.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (RAW_OUT : ℤ) ?_
    (srTe_gv_cast (a := BUCKETS + 3 * nn * twoB) (sr_gv_addN (a := BUCKETS) (b := 3 * nn * twoB) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_mulN (a := 3 * nn) (b := twoB) (sr_gv_mulN (a := 3) (b := nn) (sr_gv_const (c := 3) (by omega)) (sr_gv_var (by simp [h26])) (by omega)) (sr_gv_var (by simp [h20])) (by omega)) (by omega))
      e47.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (ACC_CNT : ℤ) ?_
    (srTe_gv_cast (a := RAW_OUT + 2 * nn * twoB) (sr_gv_addN (a := RAW_OUT) (b := 2 * nn * twoB) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_mulN (a := 2 * nn) (b := twoB) (sr_gv_mulN (a := 2) (b := nn) (sr_gv_const (c := 2) (by omega)) (sr_gv_var (by simp [h26])) (by omega)) (sr_gv_var (by simp [h20])) (by omega)) (by omega))
      e48.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (ACC_SUM : ℤ) ?_
    (srTe_gv_cast (a := ACC_CNT + nn * twoB) (sr_gv_addN (a := ACC_CNT) (b := nn * twoB) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_mulN (a := nn) (b := twoB) (sr_gv_var (by simp [h26])) (sr_gv_var (by simp [h20])) (by omega)) (by omega))
      e49.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (NPIECES_CELL : ℤ) ?_
    (srTe_gv_cast (a := ACC_SUM + nn * twoB) (sr_gv_addN (a := ACC_SUM) (b := nn * twoB) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_mulN (a := nn) (b := twoB) (sr_gv_var (by simp [h26])) (sr_gv_var (by simp [h20])) (by omega)) (by omega))
      e50.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (BDESC_BASE : ℤ) ?_
    (srTe_gv_cast (a := NPIECES_CELL + 1) (sr_gv_addN (a := NPIECES_CELL) (b := 1) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_const (c := 1) (by omega)) (by omega))
      e51.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (RDESC_BASE : ℤ) ?_
    (srTe_gv_cast (a := BDESC_BASE + 56 * nn) (sr_gv_addN (a := BDESC_BASE) (b := 56 * nn) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_mulN (a := 56) (b := nn) (sr_gv_const (c := 56) (by omega)) (sr_gv_var (by simp [h26])) (by omega)) (by omega))
      e52.symm)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (PLAN_SCR : ℤ) ?_
    (srTe_gv_cast (a := RDESC_BASE + 96 * nn) (sr_gv_addN (a := RDESC_BASE) (b := 96 * nn) (sr_gv_var (Function.update_self _ _ _)) (sr_gv_mulN (a := 96) (b := nn) (sr_gv_const (c := 96) (by omega)) (sr_gv_var (by simp [h26])) (by omega)) (by omega))
      e53.symm)
    (by simp only [Expr.cost]; omega)
  refine (hrest _ (fun i hi => by simp (disch := omega) only [Function.update_of_ne])
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)).mono
    (by simp only [Expr.cost]; omega) (fun _ h => h)

/-- Transport a CSR to a memory that agrees with the old one below `BND`, above all six arrays. -/
def srTe_csrBelow {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ μ' : ℕ → ℤ}
    (csr : SrListCsr inst μ) (BND : ℕ) (h : ∀ a < BND, μ' a = μ a)
    (h1 : csr.T_TAB + numI * numJ ≤ BND) (h2 : csr.E_OFF + numR + 1 ≤ BND)
    (h3 : csr.E_I + csr.eOff numR ≤ BND) (h4 : csr.E_D + csr.eOff numR ≤ BND)
    (h5 : csr.L_OFF + numR * numJ + 1 ≤ BND) (h6 : csr.L_VAL + csr.lOff (numR * numJ) ≤ BND) :
    SrListCsr inst μ' :=
  srListCsr_of_mem_eq csr (fun a _ ha => h a (by omega)) (fun a _ ha => h a (by omega))
    (fun a _ ha => h a (by omega)) (fun a _ ha => h a (by omega)) (fun a _ ha => h a (by omega))
    (fun a _ ha => h a (by omega))

lemma srTe_reads_disj {EO EI ED RB RI RD n R a : ℕ} (h1 : EO + n + 1 ≤ RB) (h2 : EI + R ≤ RB)
    (h3 : ED + R ≤ RB) (h4 : RB + R ≤ RI) (h5 : RI + R ≤ RD) :
    let outR := (RB ≤ a ∧ a < RB + R) ∨ (RI ≤ a ∧ a < RI + R) ∨ (RD ≤ a ∧ a < RD + R)
    let inR := (EO ≤ a ∧ a < EO + n + 1) ∨ (EI ≤ a ∧ a < EI + R) ∨ (ED ≤ a ∧ a < ED + R)
    ¬ (outR ∧ inR) ∧ ¬ ((RB ≤ a ∧ a < RB + R) ∧ (RI ≤ a ∧ a < RI + R)) ∧
      ¬ ((RB ≤ a ∧ a < RB + R) ∧ (RD ≤ a ∧ a < RD + R)) ∧
      ¬ ((RI ≤ a ∧ a < RI + R) ∧ (RD ≤ a ∧ a < RD + R)) := by
  intro outR inR
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨ho | ho | ho, hi | hi | hi⟩ <;> omega
  all_goals rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; omega

/-- `Ends.callThen` with an explicit continuation budget `T2` (no truncated subtraction). -/
theorem srTe_call {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {T T' p x : ℕ}
    {args : List Expr} {vals : List ℤ} {R : ℤ → (ℕ → ℤ) → Prop} {Q : State → Prop} {s : Stmt}
    (T2 : ℕ) (hm : Meets lim P p (d + 1) vals μ T' R)
    (h : ∀ r μ', R r μ' → Ends lim P d s ⟨Function.update loc x r, μ'⟩ T2 Q)
    (ha : (∀ e ∈ args, Expr.Safe lim ⟨loc, μ⟩ e) ∧ args.map (fun e => Expr.val ⟨loc, μ⟩ e) = vals)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum + 2 + T' + T2 ≤ T) :
    Ends lim P d (.call p args x ;; s) ⟨loc, μ⟩ T Q :=
  Ends.callThen hm (fun r μ' hr => (h r μ' hr).mono (by omega) fun _ h => h) ha hd (by omega)

/-- `Ends.iteLast` with an explicit branch budget `T2`. -/
theorem srTe_ite {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {c : Cond} {s₁ s₂ : Stmt}
    {Q : State → Prop} (T2 : ℕ)
    (h1 : Cond.Holds σ c → Ends lim P d s₁ σ T2 Q) (h2 : ¬Cond.Holds σ c → Ends lim P d s₂ σ T2 Q)
    (hs : Cond.Safe lim σ c) (hT : c.cost + 1 + T2 ≤ T) : Ends lim P d (.ite c s₁ s₂) σ T Q :=
  Ends.iteLast (fun h => (h1 h).mono (by omega) fun _ h => h)
    (fun h => (h2 h).mono (by omega) fun _ h => h) hs (by omega)

/-- Stages 1a–4 of the fast path of `srRootPrimarySolveBody` (everything after `v 53`). -/
def srTeTailStmt (iMaskT iBuildReads iBuildReadIdx iPrimeCands iDemHist iRecov iKnownToSols : ℕ) :
    Stmt :=
  .call iMaskT [v 0, v 5, v 14, v 27] 54 ;;
  .call iBuildReads [v 0, v 6, v 7, v 8, v 28, v 29, v 30] 54 ;;
  .ite (v 54 =' k 0)
    (.set 0 (k 0))
    (.call iBuildReadIdx [v 0, v 54, v 28, v 29, v 31] 55 ;;
     .call iPrimeCands [v 22, v 32, v 33] 55 ;;
     .call iDemHist [v 0, v 25, v 1, k 2, v 18, v 6, v 7, v 8, v 27,
                     v 34, v 35, v 36, v 37, v 38, v 38] 56 ;;
     srRootPrimaryStage34Stmt iRecov iKnownToSols)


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
# Shared-rows root primary driver: stages 3–4 (planner call, tally, recovery) (`ModSr2TopEndsS34`)
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light Filter

/-- The `L_VAL` range clause of a CSR survives a memory that agrees below the bound. -/
theorem srTe_lrBelow {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ μ' : ℕ → ℤ}
    (csr : SrListCsr inst μ) (BND : ℕ) (h : ∀ a < BND, μ' a = μ a)
    (h6 : csr.L_VAL + csr.lOff (numR * numJ) ≤ BND)
    (hLR : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ)) :
    ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ' (csr.L_VAL + p) ∧ μ' (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ) := by
  intro p hp
  rw [h _ (by omega)]; exact hLR p hp

set_option maxHeartbeats 2000000 in
/-- Stages 3–4 of the fast path (the planner call and `srRootPrimarySolve_stage34_ends`), from the
memory `μ6` after the demand histogram. -/
theorem srTe_s34_ends (F : SrRootPrimaryPlanCore) {C_p : ℕ}
    {P_hist : Program} {iHist : ℕ} {T_hist : List ℕ → ℕ} {need_hist : List ℕ → Need}
    (hHistSol : SolvesN incProdTask P_hist iHist T_hist need_hist)
    (Rext : Program) (lim : Limits) (dp : ℕ) (x : ListInst) (w fr : ℕ) (μ μ1 : ℕ → ℤ)
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w)
    (hnF : F.N0 ≤ x.n) (hn1 : 1 ≤ x.n)
    (hwin : F.win x.n x.q)
    (hpres1 : ∀ a < fr, μ1 a = μ a)
    (csr : SrListCsr (rootInstOfListInst x w) μ1)
    (hLR : ∀ p < csr.lOff (x.n * x.n),
      0 ≤ μ1 (csr.L_VAL + p) ∧ μ1 (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (hparam3 : μ1 (fr + 3) = ((Nat.log 4 (x.n * x.n * x.K + 1) + 1 : ℕ) : ℤ))
    (hKpos : 1 ≤ x.K) (hK_le : x.K ≤ srRootKThresh F.kThreshNum x.n)
    {L B M_p : ℕ} {xPars : List ℕ}
    (hB_def : B = Nat.log2 (8 * x.K) + 1)
    (hxPars : xPars =
      [(incMixDims [IncFactor.dense 1 1 1 1] 1).BC, (incMixDims [IncFactor.dense 1 1 1 1] 1).AB,
       (incMixDims [IncFactor.dense 1 1 1 1] 1).AC, (incMixDims [IncFactor.dense 1 1 1 1] 1).ACU,
       (incMixDims [IncFactor.dense 1 1 1 1] 1).ABU, (incMixDims [IncFactor.dense 1 1 1 1] 1).CU,
       L, x.q, x.n, incSize (incMixDims [IncFactor.dense 1 1 1 1] 1) L x.q] ++
      incUsPars (incMixUs [IncFactor.dense 1 1 1 1] 1))
    (hL2 : 2 ≤ L) (hBL : B ≤ L) (hnL : x.n ≤ 2 ^ L) (h8K : 8 * x.K ≤ 2 ^ B)
    (hPcard : L ^ 3 ≤ (Nat.primesLE (2 ^ M_p - 1)).card)
    {PARAM_OUT T_TAB E_OFF E_I E_D L_OFF L_VAL SOLS_OUT SCRATCH : ℕ}
    {T_MASKED READ_BLK READ_I READ_D READ_IDX CANDS SIEVE_SCR PHI X_OUT Y_OUT Z_OUT H_FULL TALLY_CTX
      KNOWN POOL_OUT CHOSEN COLL_ARR AUX COLL_OUT BUCKETS RAW_OUT ACC_CNT ACC_SUM NPIECES_CELL
      BDESC_BASE RDESC_BASE PLAN_SCR : ℕ}
    (hT_eq : csr.T_TAB = T_TAB) (hEo_eq : csr.E_OFF = E_OFF) (hEi_eq : csr.E_I = E_I)
    (hEd_eq : csr.E_D = E_D) (hLo_eq : csr.L_OFF = L_OFF) (hLv_eq : csr.L_VAL = L_VAL)
    (ePO : PARAM_OUT = fr) (eTT : T_TAB = PARAM_OUT + 64) (eEO : E_OFF = T_TAB + x.n * x.n)
    (eEI : E_I = E_OFF + x.n + 1) (eED : E_D = E_I + x.n * x.n) (eLO : L_OFF = E_D + x.n * x.n)
    (eLV : L_VAL = L_OFF + x.n * x.n + 1)
    (eSO : SOLS_OUT = L_VAL + x.n * x.n * x.q + 2 * x.q + (w + 1))
    (eSC : SCRATCH = SOLS_OUT + 5 * (x.n * x.n) * x.K + 1)
    (e27 : T_MASKED = SCRATCH) (e28 : READ_BLK = T_MASKED + x.n * x.n)
    (e29 : READ_I = READ_BLK + x.n * x.n) (e30 : READ_D = READ_I + x.n * x.n)
    (e31 : READ_IDX = READ_D + x.n * x.n) (e32 : CANDS = READ_IDX + x.n * x.n)
    (e33 : SIEVE_SCR = CANDS + 2 * (2 ^ M_p * 2 ^ M_p)) (e34 : PHI = SIEVE_SCR + 2 * 2 ^ M_p)
    (e35 : X_OUT = PHI + 1) (e36 : Y_OUT = X_OUT + 2 ^ L * 2 ^ L * x.q)
    (e37 : Z_OUT = Y_OUT + 2 ^ L * 2 ^ L * x.q)
    (e38 : H_FULL = Z_OUT + 2 ^ L * 2 ^ L * (2 * x.q - 1))
    (e39 : TALLY_CTX = H_FULL + x.n * x.n * x.q) (e40 : KNOWN = TALLY_CTX + 32)
    (e41 : POOL_OUT = KNOWN + 2 * (x.n * x.n * x.K + x.n * x.n * 2 ^ B)) (e42 : CHOSEN = POOL_OUT + x.n)
    (e43 : COLL_ARR = CHOSEN + 2 * B) (e44 : AUX = COLL_ARR + 2 ^ M_p * 2 ^ M_p)
    (e45 : COLL_OUT = AUX + (2 * L + M_p + 3 * x.n)) (e46 : BUCKETS = COLL_OUT + 1)
    (e47 : RAW_OUT = BUCKETS + 3 * (x.n * x.n) * 2 ^ B)
    (e48 : ACC_CNT = RAW_OUT + 2 * (x.n * x.n) * 2 ^ B)
    (e49 : ACC_SUM = ACC_CNT + x.n * x.n * 2 ^ B) (e50 : NPIECES_CELL = ACC_SUM + x.n * x.n * 2 ^ B)
    (e51 : BDESC_BASE = NPIECES_CELL + 1) (e52 : RDESC_BASE = BDESC_BASE + 56 * (x.n * x.n))
    (e53 : PLAN_SCR = RDESC_BASE + 96 * (x.n * x.n))
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw_base : ((4 * (x.n * x.n * x.K + 1) * (x.n * x.n * x.K + 1) + 4 * 2 ^ (2 * M_p) + 4 * 2 ^ L +
      4 * x.q + 1024 : ℕ) : ℤ) ≤ lim.word)
    (hdp : dp + 22 ≤ lim.depth) (hPS64 : PLAN_SCR + 64 ≤ lim.space)
    (hHist_need : (need_hist xPars).Ok lim H_FULL (dp + 4))
    (hPlan_need : (F.planNeed [x.n, x.q, x.K]).Ok lim PLAN_SCR (dp + 10))
    (loc : ℕ → ℤ) {T : ℕ}
    (hl0 : loc 0 = (x.n : ℤ)) (hl1 : loc 1 = (x.q : ℤ)) (hl2 : loc 2 = (x.K : ℤ))
    (hl3 : loc 3 = ((w + 1 : ℕ) : ℤ)) (hl4 : loc 4 = (PARAM_OUT : ℤ)) (hl5 : loc 5 = (T_TAB : ℤ))
    (hl6 : loc 6 = (E_OFF : ℤ)) (hl7 : loc 7 = (E_I : ℤ)) (hl8 : loc 8 = (E_D : ℤ))
    (hl9 : loc 9 = (L_OFF : ℤ)) (hl10 : loc 10 = (L_VAL : ℤ)) (hl12 : loc 12 = (SOLS_OUT : ℤ))
    (hl14 : loc 14 = (x.ey : ℤ)) (hl18 : loc 18 = (L : ℤ)) (hl19 : loc 19 = (B : ℤ))
    (hl22 : loc 22 = (M_p : ℤ)) (hl25 : loc 25 = ((2 ^ L : ℕ) : ℤ))
    (hl27 : loc 27 = (T_MASKED : ℤ)) (hl28 : loc 28 = (READ_BLK : ℤ)) (hl29 : loc 29 = (READ_I : ℤ))
    (hl30 : loc 30 = (READ_D : ℤ)) (hl31 : loc 31 = (READ_IDX : ℤ)) (hl32 : loc 32 = (CANDS : ℤ))
    (hl33 : loc 33 = (SIEVE_SCR : ℤ)) (hl34 : loc 34 = (PHI : ℤ)) (hl35 : loc 35 = (X_OUT : ℤ))
    (hl36 : loc 36 = (Y_OUT : ℤ)) (hl37 : loc 37 = (Z_OUT : ℤ)) (hl38 : loc 38 = (H_FULL : ℤ))
    (hl39 : loc 39 = (TALLY_CTX : ℤ)) (hl40 : loc 40 = (KNOWN : ℤ)) (hl41 : loc 41 = (POOL_OUT : ℤ))
    (hl42 : loc 42 = (CHOSEN : ℤ)) (hl43 : loc 43 = (COLL_ARR : ℤ)) (hl44 : loc 44 = (AUX : ℤ))
    (hl45 : loc 45 = (COLL_OUT : ℤ)) (hl46 : loc 46 = (BUCKETS : ℤ)) (hl47 : loc 47 = (RAW_OUT : ℤ))
    (hl48 : loc 48 = (ACC_CNT : ℤ)) (hl49 : loc 49 = (ACC_SUM : ℤ))
    (hl50 : loc 50 = (NPIECES_CELL : ℤ)) (hl51 : loc 51 = (BDESC_BASE : ℤ))
    (hl52 : loc 52 = (RDESC_BASE : ℤ)) (hl53 : loc 53 = (PLAN_SCR : ℤ))
    (loc6 μ6 : ℕ → ℤ) (hlo6 : ∀ i < 54, loc6 i = loc i)
    (hl54 : loc6 54 = ((csr.eOff x.n : ℕ) : ℤ)) (hl55 : loc6 55 = ((((Nat.primesLE (2 ^ M_p - 1)).card * 2 ^ M_p) : ℕ) : ℤ))
    (hRpos : 1 ≤ csr.eOff x.n)
    (hlow6 : (∀ a < T_MASKED, μ6 a = μ1 a)) (hTM6 : (∀ i j : Fin x.n, μ6 (T_MASKED + i.val * x.n + j.val) =
      if srRootEyMask x i j = true then (((rootInstOfListInst x w).T i j).val : ℤ) else -1))
    (hRead6 : (∀ p : Fin (csr.eOff x.n), μ6 (READ_BLK + p.val) = ((srCsrReadBlk csr p).val : ℤ) ∧
      μ6 (READ_I + p.val) = ((csr.eI p.val).val : ℤ) ∧ μ6 (READ_D + p.val) = ((csr.eD p.val).val : ℤ)))
    (hIdx6 : (∀ r : Fin (csr.eOff x.n),
      μ6 (READ_IDX + (srCsrReadBlk csr r).val * x.n + (csr.eI r.val).val) = (r.val : ℤ)))
    (hnone6 : (∀ b' i' : Fin x.n, (∀ r : Fin (csr.eOff x.n), ¬(srCsrReadBlk csr r = b' ∧ csr.eI r.val = i')) →
      μ6 (READ_IDX + b'.val * x.n + i'.val) = -1))
    (hCands6 : (∀ c : Fin ((Nat.primesLE (2 ^ M_p - 1)).card * 2 ^ M_p), μ6 (CANDS + 2 * c.val) = ((srPrimeCandAt M_p c).1 : ℤ) ∧
      μ6 (CANDS + 2 * c.val + 1) = ((srPrimeCandAt M_p c).2 : ℤ)))
    (hHfull6 : (∀ (v j : Fin x.n) (δ : ZMod (2 ^ w)), μ6 (H_FULL + (v.val * x.n + j.val) * x.q + δ.val) =
      (srDemHist (rootInstOfListInst x w) (srRootEyMask x) w v j δ : ℤ)))
    (hT : (srOracleFreeRecoverySteps (Nat.log 4 (x.n * x.n * x.K + 1) + 1)
      (srRootPrimaryTallySteps (x.n * x.n) (2 ^ B) (F.tPlan x.n x.q x.K) (F.tBins x.n x.q x.K)
        (F.tDebits x.n x.q x.K))
      x.n L B (2 ^ M_p * 2 ^ M_p) M_p x.K (x.n * x.n) + srKnownToSubSolsSteps (x.n * x.n * x.K) + 400) ≤ T) :
    Ends lim (srRootPrimarySolveProg C_p F.kThreshNum F.P_plan P_hist F.iPlan F.iBins F.iDebits iHist ++ Rext) (dp + 2) (srRootPrimaryStage34Stmt ((Program.behind F.P_plan P_hist).length + 28) ((Program.behind F.P_plan P_hist).length + 29)) ⟨loc6, μ6⟩ T
      (fun σ => ∃ outList : List (SrSol x.n x.n x.n w),
        outList.Nodup ∧ (∀ s, s ∈ outList ↔ s ∈ srFilteredRootSols x w) ∧
        σ.loc 0 = (outList.length : ℤ) ∧ Seg σ.mem SOLS_OUT (outList.flatMap srSolWords) ∧
        (∀ a < fr, σ.mem a = μ1 a)) := by
  set P0 := Program.behind F.P_plan P_hist
  set b := P0.length
  set helpers : Program := [
    srLog2Body, srDivNatBody, srPow2ScalarBody, srPow2Body, srBinSearchBody,
    srTransposeEyBody, srDirectDictMaskedBody (b + 3) (b + 4),
    srRootDirectFallbackBody (b + 5) (b + 6), srMaskRootTBody,
    srBuildRootReadsBody, srBuildReadIdxBody, sieveBody,
    srBuildPrimeCandsBody (b + 11), srPackRootHistXBody, srPackRootHistYBody,
    srExtractRootHistFoldBody,
    srRootDemHistBody (b + 13) (b + 14) (iHist + F.P_plan.length) (b + 15),
    srSubAccFromRawBody, srAdaptBucketsBody,
    srRootPrimaryTallyBody F.iPlan F.iBins F.iDebits (b + 17) (b + 18),
    srPrimeParityHashBody, srBitSufArrBody, srBuildTryPoolBody (b + 20),
    srSubtractKnownBody, srOracleFreeCollBody, srGreedyBitSelectBody,
    srOracleFreeBitSelectBody (b + 21) (b + 22) (b + 19) (b + 23) (b + 24) (b + 25),
    srTwoMarkPeelBody,
    srOracleFreeRecoveryLoopBody (b + 26) (b + 19) (b + 23) (b + 27),
    srKnownToSubSolsBody,
    srRootPrimarySolveBody C_p F.kThreshNum (b + 0) (b + 1) (b + 2) (b + 7)
      (b + 8) (b + 9) (b + 10) (b + 12) (b + 16) (b + 28) (b + 29)
  ]
  set P := srRootPrimarySolveProg C_p F.kThreshNum F.P_plan P_hist F.iPlan F.iBins F.iDebits iHist ++ Rext
  have hP_as_P0 : P = P0 ++ (helpers ++ Rext) := by
    dsimp only [P, srRootPrimarySolveProg, P0, helpers, b]; rw [List.append_assoc]
  have hP_as_Plan : P = F.P_plan ++ (P_hist.map (Stmt.shift F.P_plan.length) ++ (helpers ++ Rext)) := by
    rw [hP_as_P0]; dsimp only [P0, Program.behind]; rw [List.append_assoc]
  have hP_get : ∀ idx (hidx : idx < 31), P[b + idx]? = helpers[idx]? := by
    intro idx hidx
    rw [hP_as_P0, List.getElem?_append_right (by exact Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by dsimp only [helpers]; simpa using hidx)]
  -- Word / space facts (proved in a small context: `hw_base` makes `omega` slow)
  have hpowM : 2 ^ M_p ≤ 2 ^ (2 * M_p) := Nat.pow_le_pow_right (by norm_num) (by clear * - ; omega)
  have hw1024 : (1024 : ℤ) ≤ lim.word := by clear * - hw_base; omega
  have hw1 : (1 : ℤ) ≤ lim.word := by clear * - hw_base; omega
  have hw2Q : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word := by rw [← hq]; clear * - hw_base; omega
  have hhist_w : ((x.n + 1 : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base hnL; omega
  have hw_L : ((2 * 2 ^ L + 1 : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base; omega
  have hw_M : ((2 ^ M_p : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base hpowM; omega
  have hw_2M : ((2 * 2 ^ M_p : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base hpowM; omega
  have hw_coll : ((4 * (x.n * x.n * x.K + 1) * (x.n * x.n * x.K + 1) : ℕ) : ℤ) ≤ lim.word := by
    clear * - hw_base; omega
  have hpow_le : 2 ^ M_p ≤ 2 ^ M_p * 2 ^ M_p := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hnn_le : x.n * x.n ≤ x.n * x.n * x.q := Nat.le_mul_of_pos_right _ (by rw [hq]; exact Nat.two_pow_pos _)
  set R := csr.eOff x.n
  have hR_le_nn : R ≤ (x.n * x.n) := (srCsrRead_root_props hpre hq csr).1
  have hRprops := srCsrRead_root_props hpre hq csr
  have hlOff_le : csr.lOff (x.n * x.n) ≤ x.n * x.n * x.q := srTe_lOff_root_le hq hn1 csr
  have hb1 : csr.T_TAB + x.n * x.n ≤ T_MASKED := by rw [hT_eq]; clear * - eEO eEI eED eLO eLV eSO eSC e27 hR_le_nn hlOff_le; omega
  have hb2 : csr.E_OFF + x.n + 1 ≤ T_MASKED := by rw [hEo_eq]; clear * - eEO eEI eED eLO eLV eSO eSC e27 hR_le_nn hlOff_le; omega
  have hb3 : csr.E_I + csr.eOff x.n ≤ T_MASKED := by rw [hEi_eq]; clear * - eEO eEI eED eLO eLV eSO eSC e27 hR_le_nn hlOff_le; omega
  have hb4 : csr.E_D + csr.eOff x.n ≤ T_MASKED := by rw [hEd_eq]; clear * - eEO eEI eED eLO eLV eSO eSC e27 hR_le_nn hlOff_le; omega
  have hb5 : csr.L_OFF + x.n * x.n + 1 ≤ T_MASKED := by rw [hLo_eq]; clear * - eEO eEI eED eLO eLV eSO eSC e27 hR_le_nn hlOff_le; omega
  have hb6 : csr.L_VAL + csr.lOff (x.n * x.n) ≤ T_MASKED := by rw [hLv_eq]; clear * - eEO eEI eED eLO eLV eSO eSC e27 hR_le_nn hlOff_le; omega
  set readBlk : Fin R → Fin x.n := srCsrReadBlk csr
  set readI : Fin R → Fin x.n := fun r => csr.eI r.val
  set readD : Fin R → ZMod (2 ^ w) := fun r => csr.eD r.val
  have hC_le_pow2Mp : (Nat.primesLE (2 ^ M_p - 1)).card * 2 ^ M_p ≤ 2 ^ M_p * 2 ^ M_p :=
    Nat.mul_le_mul_right _ (by
      have hsub : Nat.primesLE (2 ^ M_p - 1) ⊆ Finset.range (2 ^ M_p) := fun p hp =>
        Finset.mem_range.mpr (by
          have h1 := (Nat.mem_primesLE.mp hp).1; have h2 := Nat.two_pow_pos M_p; clear * - h1 h2; omega)
      exact le_trans (Finset.card_le_card hsub) (by simp))
  set μ7 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update μ6 (TALLY_CTX + 0) (R : ℤ)) (TALLY_CTX + 1) (BDESC_BASE : ℤ))
    (TALLY_CTX + 2) (RDESC_BASE : ℤ)) (TALLY_CTX + 3) (RAW_OUT : ℤ))
    (TALLY_CTX + 4) (ACC_CNT : ℤ)) (TALLY_CTX + 5) (ACC_SUM : ℤ))
    (TALLY_CTX + 6) (NPIECES_CELL : ℤ)) (TALLY_CTX + 7) (x.n : ℤ))
    (TALLY_CTX + 8) (x.q : ℤ)) (TALLY_CTX + 9) ((w + 1 : ℕ) : ℤ))
    (TALLY_CTX + 10) (x.K : ℤ)) (TALLY_CTX + 11) (B : ℤ))
    (TALLY_CTX + 12) (T_TAB : ℤ)) (TALLY_CTX + 13) (E_OFF : ℤ))
    (TALLY_CTX + 14) (E_I : ℤ)) (TALLY_CTX + 15) (E_D : ℤ))
    (TALLY_CTX + 16) (L_OFF : ℤ)) (TALLY_CTX + 17) (L_VAL : ℤ))
    (TALLY_CTX + 18) (x.ey : ℤ)) (TALLY_CTX + 19) (T_MASKED : ℤ))
    (TALLY_CTX + 20) (READ_BLK : ℤ)) (TALLY_CTX + 21) (READ_I : ℤ))
    (TALLY_CTX + 22) (READ_D : ℤ)) (TALLY_CTX + 23) (READ_IDX : ℤ))
    (TALLY_CTX + 24) (H_FULL : ℤ)) (TALLY_CTX + 25) (PLAN_SCR : ℤ)
  have hpres7 : ∀ a, a < TALLY_CTX ∨ TALLY_CTX + 26 ≤ a → μ7 a = μ6 a := by
    intro a ha
    have hout (i : ℕ) (hi : i < 26) : a ≠ TALLY_CTX + i := by
      clear * - ha hi
      omega
    simp (disch := exact hout _ (by decide)) only [μ7, Function.update_of_ne]
  let ctx : SrRootPrimaryTallyCtx R B :=
    { TALLY_CTX := TALLY_CTX, BDESC_BASE := BDESC_BASE, RDESC_BASE := RDESC_BASE,
      RAW_OUT := RAW_OUT, ACC_CNT := ACC_CNT, ACC_SUM := ACC_SUM, NPIECES_CELL := NPIECES_CELL }
  have kFRT : T_MASKED ≤ TALLY_CTX := by clear * - e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39; omega
  let hcsr7 : SrListCsr (rootInstOfListInst x w) μ7 :=
    srTe_csrBelow csr T_MASKED (fun a ha => by rw [hpres7 a (Or.inl (lt_of_lt_of_le ha kFRT))]; exact hlow6 a ha)
      hb1 hb2 hb3 hb4 hb5 hb6
  have hc7T : hcsr7.T_TAB = T_TAB := hT_eq
  have hc7EO : hcsr7.E_OFF = E_OFF := hEo_eq
  have hc7EI : hcsr7.E_I = E_I := hEi_eq
  have hc7ED : hcsr7.E_D = E_D := hEd_eq
  have hc7LO : hcsr7.L_OFF = L_OFF := hLo_eq
  have hc7LV : hcsr7.L_VAL = L_VAL := hLv_eq
  have hLR7 : ∀ p < hcsr7.lOff (x.n * x.n),
      0 ≤ μ7 (hcsr7.L_VAL + p) ∧ μ7 (hcsr7.L_VAL + p) < ((2 ^ w : ℕ) : ℤ) :=
    srTe_lrBelow csr T_MASKED (fun a ha => by rw [hpres7 a (Or.inl (lt_of_lt_of_le ha kFRT))]; exact hlow6 a ha)
      hb6 hLR
  clear_value hcsr7
  have hctxMem7 : srRootPlanCtxMem ctx x.n x.q w x.K hcsr7.T_TAB hcsr7.E_OFF hcsr7.E_I
      hcsr7.E_D hcsr7.L_OFF hcsr7.L_VAL x.ey T_MASKED READ_BLK READ_I READ_D READ_IDX
      H_FULL PLAN_SCR μ7 := by
    rw [hc7T, hc7EO, hc7EI, hc7ED, hc7LO, hc7LV]
    dsimp only [srRootPlanCtxMem, ctx]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp (config := {decide := true}) only [μ7, Function.update_apply,
        Nat.add_left_cancel_iff, ite_true, ite_false]
  have hnB3 : 3 * (x.n * x.n) * 2 ^ B = 3 * (x.n * x.n * 2 ^ B) := by ring
  have kTM : READ_BLK ≤ TALLY_CTX := by clear * - e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39; omega
  have kFR : fr + 64 ≤ T_MASKED := by clear * - ePO eTT eEO eEI eED eLO eLV eSO eSC e27; omega
  have kC : CANDS ≤ TALLY_CTX := by clear * - e33 e34 e35 e36 e37 e38 e39; omega
  have kRD : ∀ k, k < x.n * x.n → READ_BLK + k < TALLY_CTX ∧ READ_I + k < TALLY_CTX ∧ READ_D + k < TALLY_CTX := by
    intro k hk; refine ⟨?_, ?_, ?_⟩ <;> (clear * - hk e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39; omega)
  have a_TM : ∀ i j : Fin x.n, μ7 (T_MASKED + i.val * x.n + j.val) =
      if srRootEyMask x i j = true then (((rootInstOfListInst x w).T i j).val : ℤ) else -1 := by
    intro i j
    have hlt : T_MASKED + i.val * x.n + j.val < READ_BLK := srTe_lin_lt i.isLt j.isLt e28.symm.le
    have h2 : T_MASKED + i.val * x.n + j.val < TALLY_CTX := lt_of_lt_of_le hlt kTM
    exact ((hpres7 _ (Or.inl h2)).trans (hTM6 i j))
  have a_RD : ∀ r : Fin R, μ7 (READ_BLK + r.val) = ((readBlk r).val : ℤ) ∧
      μ7 (READ_I + r.val) = ((readI r).val : ℤ) ∧ μ7 (READ_D + r.val) = ((readD r).val : ℤ) := by
    intro r
    obtain ⟨h1, h2, h3⟩ := kRD r.val (lt_of_lt_of_le r.isLt hR_le_nn)
    exact ⟨(hpres7 _ (Or.inl h1)).trans (hRead6 r).1, (hpres7 _ (Or.inl h2)).trans (hRead6 r).2.1,
      (hpres7 _ (Or.inl h3)).trans (hRead6 r).2.2⟩
  have a_IX : ∀ r : Fin R, μ7 (READ_IDX + (readBlk r).val * x.n + (readI r).val) = (r.val : ℤ) := by
    intro r
    have hlt : READ_IDX + (readBlk r).val * x.n + (readI r).val < CANDS :=
      srTe_lin_lt (readBlk r).isLt (readI r).isLt e32.symm.le
    have h2 : READ_IDX + (readBlk r).val * x.n + (readI r).val < TALLY_CTX := lt_of_lt_of_le hlt kC
    exact ((hpres7 _ (Or.inl h2)).trans (hIdx6 r))
  have a_HI : ∀ (v j : Fin x.n) (δ : ZMod (2 ^ w)), μ7 (H_FULL + (v.val * x.n + j.val) * x.q + δ.val) =
      (srDemHist (rootInstOfListInst x w) (srRootEyMask x) w v j δ : ℤ) := by
    intro v j δ
    have hlt : H_FULL + (v.val * x.n + j.val) * x.q + δ.val < TALLY_CTX :=
      srTe_hist_lt v.isLt j.isLt (by rw [hq]; exact ZMod.val_lt δ) e39.symm.le
    exact ((hpres7 _ (Or.inl hlt)).trans (hHfull6 v j δ))
  have a_LO : ∀ a < fr, μ7 a = μ a := by
    intro a ha
    have h2 : a < T_MASKED := lt_of_lt_of_le ha (by clear * - kFR; omega)
    have h1 : a < TALLY_CTX := lt_of_lt_of_le h2 kFRT
    rw [hpres7 a (Or.inl h1), hlow6 a h2, hpres1 a ha]
  have a_OUT : ∀ a, (fun a => BUCKETS ≤ a) a ↔ ctx.RAW_OUT - 3 * (x.n * x.n * 2 ^ B) ≤ a := by
    have h : ctx.RAW_OUT - 3 * (x.n * x.n * 2 ^ B) = BUCKETS := by
      dsimp only [ctx]; rw [e47, hnB3]; exact Nat.add_sub_cancel _ _
    intro a; rw [h]
  have a_ST : ctx.TALLY_CTX + 32 ≤ ctx.RAW_OUT - 3 * (x.n * x.n * 2 ^ B) := by
    have h : ctx.RAW_OUT - 3 * (x.n * x.n * 2 ^ B) = BUCKETS := by
      dsimp only [ctx]; rw [e47, hnB3]; exact Nat.add_sub_cancel _ _
    rw [h]; dsimp only [ctx]; clear * - e40 e41 e42 e43 e44 e45 e46; omega
  have a_LAY : fr + 64 ≤ hcsr7.T_TAB ∧ hcsr7.T_TAB + x.n * x.n ≤ hcsr7.E_OFF ∧
      hcsr7.E_OFF + x.n + 1 ≤ hcsr7.E_I ∧ hcsr7.E_I + x.n * x.n ≤ hcsr7.E_D ∧
      hcsr7.E_D + x.n * x.n ≤ hcsr7.L_OFF ∧ hcsr7.L_OFF + x.n * x.n + 1 ≤ hcsr7.L_VAL ∧
      hcsr7.L_VAL + x.n * x.n * x.q ≤ T_MASKED ∧ T_MASKED + x.n * x.n ≤ READ_BLK ∧
      READ_BLK + x.n * x.n ≤ READ_I ∧ READ_I + x.n * x.n ≤ READ_D ∧ READ_D + x.n * x.n ≤ READ_IDX ∧
      READ_IDX + x.n * x.n ≤ H_FULL ∧ H_FULL + x.n * x.n * x.q ≤ ctx.TALLY_CTX := by
    rw [hc7T, hc7EO, hc7EI, hc7ED, hc7LO, hc7LV]; dsimp only [ctx]
    exact ⟨by simpa only [ePO] using eTT.symm.le,
      eEO.symm.le, eEI.symm.le, eED.symm.le, eLO.symm.le, eLV.symm.le,
      by clear * - eSO eSC e27; omega,
      e28.symm.le, e29.symm.le, e30.symm.le, e31.symm.le,
      by clear * - e32 e33 e34 e35 e36 e37 e38; omega,
      e39.symm.le⟩
  have a_NO : ∀ b' i' : Fin x.n, (∀ r : Fin R, ¬(readBlk r = b' ∧ readI r = i')) →
      μ7 (READ_IDX + b'.val * x.n + i'.val) = -1 := by
    intro b' i' h
    have hlt : READ_IDX + b'.val * x.n + i'.val < CANDS := srTe_lin_lt b'.isLt i'.isLt e32.symm.le
    have h2 : READ_IDX + b'.val * x.n + i'.val < TALLY_CTX := lt_of_lt_of_le hlt kC
    exact ((hpres7 _ (Or.inl h2)).trans (hnone6 b' i' h))
  have hPlanSpec := F.hPlanSpec (P_hist.map (Stmt.shift F.P_plan.length) ++ (helpers ++ Rext))
    lim (dp + 9) x w fr μ μ1 μ7 hcsr7 R B ctx
    T_MASKED READ_BLK READ_I READ_D READ_IDX H_FULL PLAN_SCR
    readBlk readI readD (fun a => a < TALLY_CTX + 32) (fun a => BUCKETS ≤ a)
    hpre hq hnF hwin hKpos hK_le hRpos hR_le_nn hB_def hPlan_need hctxMem7
    a_TM a_RD a_IX a_HI a_LO (fun _ => Iff.rfl) a_OUT
    (by dsimp only [ctx]; rw [e48]; ring)
    (by dsimp only [ctx]; rw [e49])
    (by dsimp only [ctx]; rw [e50])
    (by dsimp only [ctx]; rw [e51])
    (by dsimp only [ctx]; rw [e52])
    (by dsimp only [ctx]; rw [e53])
    a_ST a_LAY a_NO
    (fun r => srTe_readE (hRprops.2.2.2.1 r)) hLR7
  rw [← hP_as_Plan] at hPlanSpec
  have hl : ∀ i, i < 54 → ∀ z : ℤ, loc i = z → loc6 i = z := fun i hi z h => (hlo6 i hi).trans h
  have hStage34 := srRootPrimarySolve_stage34_ends (P := P) (dp := dp + 2) (x := x) (w := w) (fr := fr)
    (R := R) (B := B) (L := L) (M_p := M_p) (C := (Nat.primesLE (2 ^ M_p - 1)).card * 2 ^ M_p)
    (tPlan := F.tPlan x.n x.q x.K) (tBins := F.tBins x.n x.q x.K) (tDebits := F.tDebits x.n x.q x.K)
    (loc := loc6) (μ1 := μ1) (μ6 := μ6) (readBlk := readBlk) (readI := readI) (readD := readD)
    (hP_get 17 (by decide)) (hP_get 18 (by decide)) (hP_get 19 (by decide)) (hP_get 20 (by decide))
    (hP_get 21 (by decide)) (hP_get 22 (by decide)) (hP_get 23 (by decide)) (hP_get 24 (by decide))
    (hP_get 25 (by decide)) (hP_get 26 (by decide)) (hP_get 27 (by decide)) (hP_get 28 (by decide))
    (hP_get 29 (by decide)) hq hn1 hL2 hBL hnL h8K hR_le_nn hPcard rfl hC_le_pow2Mp
    (by clear * - hdp; omega) hsw hw1024 hw2Q
    hw_L hw_M hw_coll
    ePO.symm.le eTT.symm.le
    (by clear * - eEO eEI eED eLO eLV eSO; omega) (by clear * - eSC e27; omega)
    e28.symm.le e29.symm.le e30.symm.le (by clear * - e31 e32; omega)
    (by clear * - e33 e34 e35 e36 e37 e38 e39; omega) e40.symm e41.symm e42.symm e43.symm e44.symm e45.symm e46.symm e47.symm e48.symm
    e49.symm e50.symm e51.symm e52.symm e53.symm (by clear * - hPS64; omega)
    (hl 0 (by decide) _ hl0) (hl 1 (by decide) _ hl1) (hl 2 (by decide) _ hl2)
    (hl 3 (by decide) _ hl3) (hl 4 (by decide) _ hl4) (hl 5 (by decide) _ hl5)
    (hl 6 (by decide) _ hl6) (hl 7 (by decide) _ hl7) (hl 8 (by decide) _ hl8)
    (hl 9 (by decide) _ hl9) (hl 10 (by decide) _ hl10) (hl 12 (by decide) _ hl12)
    (hl 14 (by decide) _ hl14) (hl 18 (by decide) _ hl18) (hl 19 (by decide) _ hl19)
    (hl 22 (by decide) _ hl22) (hl 27 (by decide) _ hl27) (hl 28 (by decide) _ hl28)
    (hl 29 (by decide) _ hl29) (hl 30 (by decide) _ hl30) (hl 31 (by decide) _ hl31)
    (hl 32 (by decide) _ hl32) (hl 38 (by decide) _ hl38) (hl 39 (by decide) _ hl39)
    (hl 40 (by decide) _ hl40) (hl 41 (by decide) _ hl41) (hl 42 (by decide) _ hl42)
    (hl 43 (by decide) _ hl43) (hl 44 (by decide) _ hl44) (hl 45 (by decide) _ hl45)
    (hl 46 (by decide) _ hl46) (hl 47 (by decide) _ hl47) (hl 48 (by decide) _ hl48)
    (hl 49 (by decide) _ hl49) (hl 50 (by decide) _ hl50) (hl 51 (by decide) _ hl51)
    (hl 52 (by decide) _ hl52) (hl 53 (by decide) _ hl53) hl54 hl55
    (fun a ha => hlow6 a (lt_of_lt_of_le ha (by clear * - kFR; omega)))
    (by rw [ePO]; exact ((hlow6 _ (by clear * - kFR; omega)).trans (hparam3)))
    (fun i j => by
      have hlt : T_TAB + i.val * x.n + j.val < T_MASKED := srTe_lin_lt i.isLt j.isLt (by rw [← hT_eq]; exact hb1)
      rw [← hT_eq]; exact ((hlow6 _ (by rw [hT_eq]; exact hlt)).trans (csr.hT i j)))
    (fun r => hRead6 r) (fun c => hCands6 c)
    hRprops.2.2.1 hRprops.2.2.2.1 hRprops.2.2.2.2.1 hRprops.2.2.2.2.2.1 hRprops.2.2.2.2.2.2.1
    hPlanSpec
  exact hStage34.mono (by clear * - hT; omega) (fun _ h => h)


end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Shared-rows root primary driver: stage 2c (demand histogram) (`ModSr2TopEndsS2c`)
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light Filter

set_option maxHeartbeats 2000000 in
/-- Stage 2c of the fast path (the demand histogram), then `srTe_s34_ends`. -/
theorem srTe_s2c_ends (F : SrRootPrimaryPlanCore) {C_p : ℕ}
    {P_hist : Program} {iHist : ℕ} {T_hist : List ℕ → ℕ} {need_hist : List ℕ → Need}
    (hHistSol : SolvesN incProdTask P_hist iHist T_hist need_hist)
    (Rext : Program) (lim : Limits) (dp : ℕ) (x : ListInst) (w fr : ℕ) (μ μ1 : ℕ → ℤ)
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w)
    (hnF : F.N0 ≤ x.n) (hn1 : 1 ≤ x.n)
    (hwin : F.win x.n x.q)
    (hpres1 : ∀ a < fr, μ1 a = μ a)
    (csr : SrListCsr (rootInstOfListInst x w) μ1)
    (hLR : ∀ p < csr.lOff (x.n * x.n),
      0 ≤ μ1 (csr.L_VAL + p) ∧ μ1 (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (hparam3 : μ1 (fr + 3) = ((Nat.log 4 (x.n * x.n * x.K + 1) + 1 : ℕ) : ℤ))
    (hKpos : 1 ≤ x.K) (hK_le : x.K ≤ srRootKThresh F.kThreshNum x.n)
    {L B M_p : ℕ} {xPars : List ℕ}
    (hB_def : B = Nat.log2 (8 * x.K) + 1)
    (hxPars : xPars =
      [(incMixDims [IncFactor.dense 1 1 1 1] 1).BC, (incMixDims [IncFactor.dense 1 1 1 1] 1).AB,
       (incMixDims [IncFactor.dense 1 1 1 1] 1).AC, (incMixDims [IncFactor.dense 1 1 1 1] 1).ACU,
       (incMixDims [IncFactor.dense 1 1 1 1] 1).ABU, (incMixDims [IncFactor.dense 1 1 1 1] 1).CU,
       L, x.q, x.n, incSize (incMixDims [IncFactor.dense 1 1 1 1] 1) L x.q] ++
      incUsPars (incMixUs [IncFactor.dense 1 1 1 1] 1))
    (hL2 : 2 ≤ L) (hBL : B ≤ L) (hnL : x.n ≤ 2 ^ L) (h8K : 8 * x.K ≤ 2 ^ B)
    (hPcard : L ^ 3 ≤ (Nat.primesLE (2 ^ M_p - 1)).card)
    {PARAM_OUT T_TAB E_OFF E_I E_D L_OFF L_VAL SOLS_OUT SCRATCH : ℕ}
    {T_MASKED READ_BLK READ_I READ_D READ_IDX CANDS SIEVE_SCR PHI X_OUT Y_OUT Z_OUT H_FULL TALLY_CTX
      KNOWN POOL_OUT CHOSEN COLL_ARR AUX COLL_OUT BUCKETS RAW_OUT ACC_CNT ACC_SUM NPIECES_CELL
      BDESC_BASE RDESC_BASE PLAN_SCR : ℕ}
    (hT_eq : csr.T_TAB = T_TAB) (hEo_eq : csr.E_OFF = E_OFF) (hEi_eq : csr.E_I = E_I)
    (hEd_eq : csr.E_D = E_D) (hLo_eq : csr.L_OFF = L_OFF) (hLv_eq : csr.L_VAL = L_VAL)
    (ePO : PARAM_OUT = fr) (eTT : T_TAB = PARAM_OUT + 64) (eEO : E_OFF = T_TAB + x.n * x.n)
    (eEI : E_I = E_OFF + x.n + 1) (eED : E_D = E_I + x.n * x.n) (eLO : L_OFF = E_D + x.n * x.n)
    (eLV : L_VAL = L_OFF + x.n * x.n + 1)
    (eSO : SOLS_OUT = L_VAL + x.n * x.n * x.q + 2 * x.q + (w + 1))
    (eSC : SCRATCH = SOLS_OUT + 5 * (x.n * x.n) * x.K + 1)
    (e27 : T_MASKED = SCRATCH) (e28 : READ_BLK = T_MASKED + x.n * x.n)
    (e29 : READ_I = READ_BLK + x.n * x.n) (e30 : READ_D = READ_I + x.n * x.n)
    (e31 : READ_IDX = READ_D + x.n * x.n) (e32 : CANDS = READ_IDX + x.n * x.n)
    (e33 : SIEVE_SCR = CANDS + 2 * (2 ^ M_p * 2 ^ M_p)) (e34 : PHI = SIEVE_SCR + 2 * 2 ^ M_p)
    (e35 : X_OUT = PHI + 1) (e36 : Y_OUT = X_OUT + 2 ^ L * 2 ^ L * x.q)
    (e37 : Z_OUT = Y_OUT + 2 ^ L * 2 ^ L * x.q)
    (e38 : H_FULL = Z_OUT + 2 ^ L * 2 ^ L * (2 * x.q - 1))
    (e39 : TALLY_CTX = H_FULL + x.n * x.n * x.q) (e40 : KNOWN = TALLY_CTX + 32)
    (e41 : POOL_OUT = KNOWN + 2 * (x.n * x.n * x.K + x.n * x.n * 2 ^ B)) (e42 : CHOSEN = POOL_OUT + x.n)
    (e43 : COLL_ARR = CHOSEN + 2 * B) (e44 : AUX = COLL_ARR + 2 ^ M_p * 2 ^ M_p)
    (e45 : COLL_OUT = AUX + (2 * L + M_p + 3 * x.n)) (e46 : BUCKETS = COLL_OUT + 1)
    (e47 : RAW_OUT = BUCKETS + 3 * (x.n * x.n) * 2 ^ B)
    (e48 : ACC_CNT = RAW_OUT + 2 * (x.n * x.n) * 2 ^ B)
    (e49 : ACC_SUM = ACC_CNT + x.n * x.n * 2 ^ B) (e50 : NPIECES_CELL = ACC_SUM + x.n * x.n * 2 ^ B)
    (e51 : BDESC_BASE = NPIECES_CELL + 1) (e52 : RDESC_BASE = BDESC_BASE + 56 * (x.n * x.n))
    (e53 : PLAN_SCR = RDESC_BASE + 96 * (x.n * x.n))
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw_base : ((4 * (x.n * x.n * x.K + 1) * (x.n * x.n * x.K + 1) + 4 * 2 ^ (2 * M_p) + 4 * 2 ^ L +
      4 * x.q + 1024 : ℕ) : ℤ) ≤ lim.word)
    (hdp : dp + 22 ≤ lim.depth) (hPS64 : PLAN_SCR + 64 ≤ lim.space)
    (hHist_need : (need_hist xPars).Ok lim H_FULL (dp + 4))
    (hPlan_need : (F.planNeed [x.n, x.q, x.K]).Ok lim PLAN_SCR (dp + 10))
    (loc : ℕ → ℤ) {T : ℕ}
    (hl0 : loc 0 = (x.n : ℤ)) (hl1 : loc 1 = (x.q : ℤ)) (hl2 : loc 2 = (x.K : ℤ))
    (hl3 : loc 3 = ((w + 1 : ℕ) : ℤ)) (hl4 : loc 4 = (PARAM_OUT : ℤ)) (hl5 : loc 5 = (T_TAB : ℤ))
    (hl6 : loc 6 = (E_OFF : ℤ)) (hl7 : loc 7 = (E_I : ℤ)) (hl8 : loc 8 = (E_D : ℤ))
    (hl9 : loc 9 = (L_OFF : ℤ)) (hl10 : loc 10 = (L_VAL : ℤ)) (hl12 : loc 12 = (SOLS_OUT : ℤ))
    (hl14 : loc 14 = (x.ey : ℤ)) (hl18 : loc 18 = (L : ℤ)) (hl19 : loc 19 = (B : ℤ))
    (hl22 : loc 22 = (M_p : ℤ)) (hl25 : loc 25 = ((2 ^ L : ℕ) : ℤ))
    (hl27 : loc 27 = (T_MASKED : ℤ)) (hl28 : loc 28 = (READ_BLK : ℤ)) (hl29 : loc 29 = (READ_I : ℤ))
    (hl30 : loc 30 = (READ_D : ℤ)) (hl31 : loc 31 = (READ_IDX : ℤ)) (hl32 : loc 32 = (CANDS : ℤ))
    (hl33 : loc 33 = (SIEVE_SCR : ℤ)) (hl34 : loc 34 = (PHI : ℤ)) (hl35 : loc 35 = (X_OUT : ℤ))
    (hl36 : loc 36 = (Y_OUT : ℤ)) (hl37 : loc 37 = (Z_OUT : ℤ)) (hl38 : loc 38 = (H_FULL : ℤ))
    (hl39 : loc 39 = (TALLY_CTX : ℤ)) (hl40 : loc 40 = (KNOWN : ℤ)) (hl41 : loc 41 = (POOL_OUT : ℤ))
    (hl42 : loc 42 = (CHOSEN : ℤ)) (hl43 : loc 43 = (COLL_ARR : ℤ)) (hl44 : loc 44 = (AUX : ℤ))
    (hl45 : loc 45 = (COLL_OUT : ℤ)) (hl46 : loc 46 = (BUCKETS : ℤ)) (hl47 : loc 47 = (RAW_OUT : ℤ))
    (hl48 : loc 48 = (ACC_CNT : ℤ)) (hl49 : loc 49 = (ACC_SUM : ℤ))
    (hl50 : loc 50 = (NPIECES_CELL : ℤ)) (hl51 : loc 51 = (BDESC_BASE : ℤ))
    (hl52 : loc 52 = (RDESC_BASE : ℤ)) (hl53 : loc 53 = (PLAN_SCR : ℤ))
    (loc5 μ5 : ℕ → ℤ) (hlo5 : ∀ i < 54, loc5 i = loc i)
    (hl54 : loc5 54 = ((csr.eOff x.n : ℕ) : ℤ)) (hl55 : loc5 55 = ((((Nat.primesLE (2 ^ M_p - 1)).card * 2 ^ M_p) : ℕ) : ℤ))
    (hRpos : 1 ≤ csr.eOff x.n)
    (hlow5 : (∀ a < T_MASKED, μ5 a = μ1 a)) (hTM5 : (∀ i j : Fin x.n, μ5 (T_MASKED + i.val * x.n + j.val) =
      if srRootEyMask x i j = true then (((rootInstOfListInst x w).T i j).val : ℤ) else -1))
    (hRead5 : (∀ p : Fin (csr.eOff x.n), μ5 (READ_BLK + p.val) = ((srCsrReadBlk csr p).val : ℤ) ∧
      μ5 (READ_I + p.val) = ((csr.eI p.val).val : ℤ) ∧ μ5 (READ_D + p.val) = ((csr.eD p.val).val : ℤ)))
    (hIdx5 : (∀ r : Fin (csr.eOff x.n),
      μ5 (READ_IDX + (srCsrReadBlk csr r).val * x.n + (csr.eI r.val).val) = (r.val : ℤ)))
    (hnone5 : (∀ b' i' : Fin x.n, (∀ r : Fin (csr.eOff x.n), ¬(srCsrReadBlk csr r = b' ∧ csr.eI r.val = i')) →
      μ5 (READ_IDX + b'.val * x.n + i'.val) = -1))
    (hCands5 : (∀ c : Fin ((Nat.primesLE (2 ^ M_p - 1)).card * 2 ^ M_p), μ5 (CANDS + 2 * c.val) = ((srPrimeCandAt M_p c).1 : ℤ) ∧
      μ5 (CANDS + 2 * c.val + 1) = ((srPrimeCandAt M_p c).2 : ℤ)))
    (hT : srRootDemHistSteps x.n 1 L w (x.n * x.n) (T_hist xPars) + (srOracleFreeRecoverySteps (Nat.log 4 (x.n * x.n * x.K + 1) + 1)
      (srRootPrimaryTallySteps (x.n * x.n) (2 ^ B) (F.tPlan x.n x.q x.K) (F.tBins x.n x.q x.K)
        (F.tDebits x.n x.q x.K))
      x.n L B (2 ^ M_p * 2 ^ M_p) M_p x.K (x.n * x.n) + srKnownToSubSolsSteps (x.n * x.n * x.K) + 400) + 50 ≤ T) :
    Ends lim (srRootPrimarySolveProg C_p F.kThreshNum F.P_plan P_hist F.iPlan F.iBins F.iDebits iHist ++ Rext) (dp + 2) (.call ((Program.behind F.P_plan P_hist).length + 16) [v 0, v 25, v 1, k 2, v 18, v 6, v 7, v 8, v 27,
        v 34, v 35, v 36, v 37, v 38, v 38] 56 ;; (srRootPrimaryStage34Stmt ((Program.behind F.P_plan P_hist).length + 28) ((Program.behind F.P_plan P_hist).length + 29))) ⟨loc5, μ5⟩ T
      (fun σ => ∃ outList : List (SrSol x.n x.n x.n w),
        outList.Nodup ∧ (∀ s, s ∈ outList ↔ s ∈ srFilteredRootSols x w) ∧
        σ.loc 0 = (outList.length : ℤ) ∧ Seg σ.mem SOLS_OUT (outList.flatMap srSolWords) ∧
        (∀ a < fr, σ.mem a = μ1 a)) := by
  set P0 := Program.behind F.P_plan P_hist
  set b := P0.length
  set helpers : Program := [
    srLog2Body, srDivNatBody, srPow2ScalarBody, srPow2Body, srBinSearchBody,
    srTransposeEyBody, srDirectDictMaskedBody (b + 3) (b + 4),
    srRootDirectFallbackBody (b + 5) (b + 6), srMaskRootTBody,
    srBuildRootReadsBody, srBuildReadIdxBody, sieveBody,
    srBuildPrimeCandsBody (b + 11), srPackRootHistXBody, srPackRootHistYBody,
    srExtractRootHistFoldBody,
    srRootDemHistBody (b + 13) (b + 14) (iHist + F.P_plan.length) (b + 15),
    srSubAccFromRawBody, srAdaptBucketsBody,
    srRootPrimaryTallyBody F.iPlan F.iBins F.iDebits (b + 17) (b + 18),
    srPrimeParityHashBody, srBitSufArrBody, srBuildTryPoolBody (b + 20),
    srSubtractKnownBody, srOracleFreeCollBody, srGreedyBitSelectBody,
    srOracleFreeBitSelectBody (b + 21) (b + 22) (b + 19) (b + 23) (b + 24) (b + 25),
    srTwoMarkPeelBody,
    srOracleFreeRecoveryLoopBody (b + 26) (b + 19) (b + 23) (b + 27),
    srKnownToSubSolsBody,
    srRootPrimarySolveBody C_p F.kThreshNum (b + 0) (b + 1) (b + 2) (b + 7)
      (b + 8) (b + 9) (b + 10) (b + 12) (b + 16) (b + 28) (b + 29)
  ]
  set P := srRootPrimarySolveProg C_p F.kThreshNum F.P_plan P_hist F.iPlan F.iBins F.iDebits iHist ++ Rext
  have hP_as_P0 : P = P0 ++ (helpers ++ Rext) := by
    dsimp only [P, srRootPrimarySolveProg, P0, helpers, b]; rw [List.append_assoc]
  have hP_get : ∀ idx (hidx : idx < 31), P[b + idx]? = helpers[idx]? := by
    intro idx hidx
    rw [hP_as_P0, List.getElem?_append_right (by exact Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by dsimp only [helpers]; simpa using hidx)]
  have hpDemHist : P[b + 16]? = some (srRootDemHistBody (b + 13) (b + 14) (iHist + F.P_plan.length) (b + 15)) :=
    hP_get 16 (by decide)
  -- Word / space facts (proved in a small context: `hw_base` makes `omega` slow)
  have hpowM : 2 ^ M_p ≤ 2 ^ (2 * M_p) := Nat.pow_le_pow_right (by norm_num) (by clear * - ; omega)
  have hw1024 : (1024 : ℤ) ≤ lim.word := by clear * - hw_base; omega
  have hw1 : (1 : ℤ) ≤ lim.word := by clear * - hw_base; omega
  have hw2Q : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word := by rw [← hq]; clear * - hw_base; omega
  have hhist_w : ((x.n + 1 : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base hnL; omega
  have hw_L : ((2 * 2 ^ L + 1 : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base; omega
  have hw_M : ((2 ^ M_p : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base hpowM; omega
  have hw_2M : ((2 * 2 ^ M_p : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base hpowM; omega
  have hw_coll : ((4 * (x.n * x.n * x.K + 1) * (x.n * x.n * x.K + 1) : ℕ) : ℤ) ≤ lim.word := by
    clear * - hw_base; omega
  have hpow_le : 2 ^ M_p ≤ 2 ^ M_p * 2 ^ M_p := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hnn_le : x.n * x.n ≤ x.n * x.n * x.q := Nat.le_mul_of_pos_right _ (by rw [hq]; exact Nat.two_pow_pos _)
  obtain ⟨S34, hS34⟩ : ∃ v, v = (srOracleFreeRecoverySteps (Nat.log 4 (x.n * x.n * x.K + 1) + 1)
      (srRootPrimaryTallySteps (x.n * x.n) (2 ^ B) (F.tPlan x.n x.q x.K) (F.tBins x.n x.q x.K)
        (F.tDebits x.n x.q x.K))
      x.n L B (2 ^ M_p * 2 ^ M_p) M_p x.K (x.n * x.n) + srKnownToSubSolsSteps (x.n * x.n * x.K) + 400) := ⟨_, rfl⟩
  rw [← hS34] at hT
  set R := csr.eOff x.n
  have hR_le_nn : R ≤ (x.n * x.n) := (srCsrRead_root_props hpre hq csr).1
  have hlOff_le : csr.lOff (x.n * x.n) ≤ x.n * x.n * x.q := srTe_lOff_root_le hq hn1 csr
  have hb1 : csr.T_TAB + x.n * x.n ≤ T_MASKED := by rw [hT_eq]; clear * - eEO eEI eED eLO eLV eSO eSC e27 hR_le_nn hlOff_le; omega
  have hb2 : csr.E_OFF + x.n + 1 ≤ T_MASKED := by rw [hEo_eq]; clear * - eEO eEI eED eLO eLV eSO eSC e27 hR_le_nn hlOff_le; omega
  have hb3 : csr.E_I + csr.eOff x.n ≤ T_MASKED := by rw [hEi_eq]; clear * - eEO eEI eED eLO eLV eSO eSC e27 hR_le_nn hlOff_le; omega
  have hb4 : csr.E_D + csr.eOff x.n ≤ T_MASKED := by rw [hEd_eq]; clear * - eEO eEI eED eLO eLV eSO eSC e27 hR_le_nn hlOff_le; omega
  have hb5 : csr.L_OFF + x.n * x.n + 1 ≤ T_MASKED := by rw [hLo_eq]; clear * - eEO eEI eED eLO eLV eSO eSC e27 hR_le_nn hlOff_le; omega
  have hb6 : csr.L_VAL + csr.lOff (x.n * x.n) ≤ T_MASKED := by rw [hLv_eq]; clear * - eEO eEI eED eLO eLV eSO eSC e27 hR_le_nn hlOff_le; omega
  let hcsr5 : SrListCsr (rootInstOfListInst x w) μ5 := srTe_csrBelow csr T_MASKED hlow5 hb1 hb2 hb3 hb4 hb5 hb6
  have hc5EO : hcsr5.E_OFF = E_OFF := hEo_eq
  have hc5EI : hcsr5.E_I = E_I := hEi_eq
  have hc5ED : hcsr5.E_D = E_D := hEd_eq
  have kPhi : READ_BLK ≤ PHI := by clear * - e29 e30 e31 e32 e33 e34; omega
  have kC : CANDS ≤ PHI := by clear * - e33 e34; omega
  have kTM : T_MASKED ≤ PHI := by clear * - e28 kPhi; omega
  let arHist : SrRootHistArena x.n 1 L w R lim.space :=
    { E_OFF := E_OFF, E_I := E_I, E_D := E_D, T_MASKED := T_MASKED,
      PHI := PHI, X_OUT := X_OUT, Y_OUT := Y_OUT, Z_OUT := Z_OUT, ipFr := H_FULL, H_FULL := H_FULL,
      hin_EO := by rw [← hEo_eq]; exact hb2.trans kTM,
      hin_EI := by rw [← hEi_eq]; exact hb3.trans kTM,
      hin_ED := by rw [← hEd_eq]; exact hb4.trans kTM,
      hin_TM := e28.symm.le.trans kPhi, ho1 := e35.symm.le,
      ho2 := by rw [one_mul, ← hq]; show X_OUT + 2 ^ L * 2 ^ L * x.q ≤ Y_OUT; exact e36.symm.le,
      ho3 := by rw [one_mul, ← hq]; show Y_OUT + 2 ^ L * 2 ^ L * x.q ≤ Z_OUT; exact e37.symm.le,
      ho4 := by rw [one_mul, ← hq]; show Z_OUT + 2 ^ L * 2 ^ L * (2 * x.q - 1) ≤ H_FULL; exact e38.symm.le,
      ho5 := le_rfl, ho6 := by rw [← hq]; clear * - e39 e40 e41 e42 e43 e44 e45 e46 e47 e48 e49 e50 e51 e52 e53 hPS64; omega }
  have hpars_eq : incProdTask.pars
      (srRootHistInst 1 L (rootInstOfListInst x w) (srRootEyMask x) x.n arHist.PHI arHist.X_OUT arHist.Y_OUT arHist.Z_OUT) =
      xPars := by rw [hxPars, hq]; rfl
  have hDem_m : Meets lim P (b + 16) (dp + 3)
      [(x.n : ℤ), (2 ^ L : ℤ), (x.q : ℤ), (2 : ℤ), (L : ℤ),
       (E_OFF : ℤ), (E_I : ℤ), (E_D : ℤ), (T_MASKED : ℤ),
       (PHI : ℤ), (X_OUT : ℤ), (Y_OUT : ℤ), (Z_OUT : ℤ),
       (H_FULL : ℤ), (H_FULL : ℤ)] μ5
      (srRootDemHistSteps x.n 1 L w (x.n * x.n) (T_hist xPars))
      fun _ μ6 =>
        (∀ (v j : Fin x.n) (δ : ZMod (2 ^ w)),
          μ6 (H_FULL + (v.val * x.n + j.val) * x.q + δ.val) =
            (srDemHist (rootInstOfListInst x w) (srRootEyMask x) w v j δ : ℤ)) ∧
        (∀ a < PHI, μ6 a = μ5 a) := by
    refine Meets.of_body hpDemHist ?_
    rw [hP_as_P0]
    have h1 := srRootDemHist_ends (R := helpers ++ Rext) (dp := dp + 3) (srSolvesN_behind_sol hHistSol) hcsr5 arHist
      hc5EO hc5EI hc5ED
      hTM5
      (by rw [← hP_as_P0]; exact hP_get 13 (by decide)) (by rw [← hP_as_P0]; exact hP_get 14 (by decide))
      (by rw [← hP_as_P0]; exact hP_get 15 (by decide)) hn1
      (by simp [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow])
      (by simp [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow])
      (by simpa [one_mul] using hnL)
      (by clear * - hdp; omega)
      hsw hw1 hhist_w hw2Q (by rw [hpars_eq]; exact hHist_need)
    dsimp only at h1
    rw [hpars_eq] at h1
    have h1' := h1.mono (T' := srRootDemHistSteps x.n 1 L w (x.n * x.n) (T_hist xPars))
      (Q' := fun σ => (∀ (v j : Fin x.n) (δ : ZMod (2 ^ w)),
          σ.mem (H_FULL + (v.val * x.n + j.val) * x.q + δ.val) =
            (srDemHist (rootInstOfListInst x w) (srRootEyMask x) w v j δ : ℤ)) ∧
        (∀ a < PHI, σ.mem a = μ5 a))
      (by have hRc : hcsr5.eOff x.n = R := rfl
          unfold srRootDemHistSteps srPackRootHistXSteps; rw [hRc]; clear * - hR_le_nn; omega)
      fun _ h => ⟨by simpa [arHist, hq] using h.2.1, h.2.2⟩
    simpa [arHist, hq] using h1'
  refine srTe_call S34 hDem_m ?_
    ⟨fun e he => by simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact trivial | (simp [Expr.Safe]; clear * - hw1024; omega),
     by simp [Expr.val, hlo5, hl0, hl25, hl1, hl18, hl6, hl7, hl8, hl27, hl34, hl35, hl36, hl37, hl38]⟩
    (by clear * - hdp; omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]; clear * - hT; omega)
  rintro r56 μ6 ⟨hHfull6, hpres6⟩
  have hlo6 : ∀ i < 54, Function.update loc5 56 r56 i = loc i := fun i hi => by
    rw [Function.update_of_ne (by clear * - hi; omega)]; exact hlo5 i hi
  exact srTe_s34_ends F hHistSol Rext lim dp x w fr μ μ1 hpre hq hnF hn1 hwin hpres1 csr hLR hparam3 hKpos hK_le hB_def hxPars hL2 hBL hnL h8K hPcard hT_eq hEo_eq hEi_eq hEd_eq hLo_eq hLv_eq ePO eTT eEO eEI eED eLO eLV eSO eSC e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41 e42 e43 e44 e45 e46 e47 e48 e49 e50 e51 e52 e53 hsw hw_base hdp hPS64 hHist_need hPlan_need loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl12 hl14 hl18 hl19 hl22 hl25 hl27 hl28 hl29 hl30 hl31 hl32 hl33 hl34 hl35 hl36 hl37 hl38 hl39 hl40 hl41 hl42 hl43 hl44 hl45 hl46 hl47 hl48 hl49 hl50 hl51 hl52 hl53 (Function.update loc5 56 r56) μ6 hlo6
    (by rw [Function.update_of_ne (by norm_num)]; exact hl54)
    (by rw [Function.update_of_ne (by norm_num)]; exact hl55) hRpos
    (fun a ha => (hpres6 a (lt_of_lt_of_le ha kTM)).trans (hlow5 a ha))
    (fun i j => by
      have hlt : T_MASKED + i.val * x.n + j.val < READ_BLK := srTe_lin_lt i.isLt j.isLt e28.symm.le
      exact ((hpres6 _ (lt_of_lt_of_le hlt kPhi)).trans (hTM5 i j)))
    (fun r => by
      have hr := r.isLt; refine ⟨?_, ?_, ?_⟩
      · exact ((hpres6 _ (by clear * - hr hR_le_nn e29 e30 e31 e32 kC; omega)).trans ((hRead5 r).1))
      · exact ((hpres6 _ (by clear * - hr hR_le_nn e29 e30 e31 e32 kC; omega)).trans ((hRead5 r).2.1))
      · exact ((hpres6 _ (by clear * - hr hR_le_nn e29 e30 e31 e32 kC; omega)).trans ((hRead5 r).2.2)))
    (fun r => by
      have hlt : READ_IDX + (srCsrReadBlk csr r).val * x.n + (csr.eI r.val).val < CANDS :=
        srTe_lin_lt (srCsrReadBlk csr r).isLt (csr.eI r.val).isLt e32.symm.le
      exact ((hpres6 _ (lt_of_lt_of_le hlt kC)).trans (hIdx5 r)))
    (fun b' i' h => by
      have hlt : READ_IDX + b'.val * x.n + i'.val < CANDS := srTe_lin_lt b'.isLt i'.isLt e32.symm.le
      exact ((hpres6 _ (lt_of_lt_of_le hlt kC)).trans (hnone5 b' i' h)))
    (fun c => by
      have hc := c.isLt
      have hC_le : ((Nat.primesLE (2 ^ M_p - 1)).card * 2 ^ M_p) ≤ 2 ^ M_p * 2 ^ M_p := Nat.mul_le_mul_right _ (by
        have hsub : Nat.primesLE (2 ^ M_p - 1) ⊆ Finset.range (2 ^ M_p) := fun p hp =>
          Finset.mem_range.mpr (by have h1 := (Nat.mem_primesLE.mp hp).1; have h2 := Nat.two_pow_pos M_p; clear * - h1 h2; omega)
        exact le_trans (Finset.card_le_card hsub) (by simp))
      exact ⟨by exact ((hpres6 _ (by clear * - hc hC_le e33 e34; omega)).trans ((hCands5 c).1)),
             by exact ((hpres6 _ (by clear * - hc hC_le e33 e34; omega)).trans ((hCands5 c).2))⟩)
    hHfull6 (le_of_eq hS34.symm)


end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# W16(a) affine kind RAM, K test: the procedure (`ModSr2LayAffineKindRamQKProc`)

Prefix `sr2lakqk`. The body is `sr2lnkrtEdBw 5 4 5 iDiv iPow iLog 16 (sr2lakqkProg nTy Rm tys)`
(ModSr2LayNestedKindRamEdBw), args `[|pre|, FR, LAY, MT, SC]`, block base `PB = SC`.
**`sr2lakqk_meets`**: it returns `sr2lakqkA lay pre` and keeps every cell below `SC`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP Sr2lkriIns

theorem sr2lakqk_prog_wf (nTy Rm : ℕ) (tys : ℕ → Sr2lakTy) :
    (sr2lakqkProg nTy Rm tys).Wf 46 := by
  simp [sr2lakqkProg, sr2lakqkPInit, sr2lakqkPBody, sr2lakqkPOdo, sr2lakqkPBlk, sr2lakqkPVt,
    sr2lakqkPWt, sr2lakqkPRow, sr2lakqkPDig, seqL, Sr2lnkreiP.Wf, Sr2lkriIns.offs,
    Sr2lnkreiP.wr, Sr2lkriIns.o]

/-- The time of the K procedure. -/
def sr2lakqkTT (nTy Rm dZ R nB : ℕ) : ℕ := 50 + sr2lakqkTP nTy Rm dZ R nB + 10

set_option maxHeartbeats 2000000 in
/-- **The K procedure.** -/
theorem sr2lakqk_meets {lim : Limits} {P : Program} {p iDiv iPow iLog dp nTy Rm R : ℕ}
    {lay : Sr2lakLay}
    (hp : P[p]? = some (sr2lnkrtEdBw 5 4 5 iDiv iPow iLog 16 (sr2lakqkProg nTy Rm lay.tys)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {pre : List ℕ} {FR LAY MT SC : ℕ} {μ : ℕ → ℤ}
    (hdig : Sr2lcDigitsAt μ FR pre) (hlay : Seg μ LAY (sr2lakqLay lay))
    (hFR : FR + pre.length ≤ SC) (hLAY : LAY + (sr2lakqLay lay).length ≤ SC)
    (hH : Sr2lakqkHB lay pre Rm nTy R lim.word)
    (hKS : SC + 46 + 2 * Rm + lay.dZ ≤ lim.space) (hSW : (lim.space : ℤ) ≤ lim.word)
    (hPW : ((17 ^ lay.dZ : ℕ) : ℤ) ≤ lim.word)
    (hAW : ((sr2lakqkA lay pre : ℕ) : ℤ) ≤ lim.word) (hd : dp < lim.depth) :
    Meets lim P p dp [(pre.length : ℤ), (FR : ℤ), (LAY : ℤ), (MT : ℤ), (SC : ℤ)] μ
      (sr2lakqkTT nTy Rm lay.dZ R lay.nB) fun res μ' =>
        res = (sr2lakqkA lay pre : ℤ) ∧ ∀ a < SC, μ' a = μ a := by
  set args : List ℤ := [(pre.length : ℤ), (FR : ℤ), (LAY : ℤ), (MT : ℤ), (SC : ℤ)] with hargs
  set μ0 := sr2lnkrtEdIn SC args μ with hμ0
  have hout : ∀ x < SC, μ0 x = μ x := fun x hx => sr2lnkrtEd_in_out (Or.inl hx)
  have hget : ∀ i (hi : i < 5), μ0 (SC + i) = args.getD i 0 := fun i hi =>
    sr2lnkrtEd_in_get (by simpa [hargs] using hi)
  set g0 : ℕ → ℤ := fun o => μ0 (SC + o) with hg0
  have hRep : Sr2lakqkRep SC 46 μ0 g0 μ0 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hEN : sr2lakqkEN lay pre FR LAY μ0 :=
    ⟨fun s hs => by rw [hout _ (by omega), hdig s hs, List.getD_eq_getElem],
      sr2lakqep_seg_of hlay hLAY hout⟩
  have hsq := sr2lakqk_prog (nTy := nTy) (R := R) (g := g0) (ν := μ0)
    (by simp [hg0, hget 0 (by norm_num), hargs]) (by simp [hg0, hget 1 (by norm_num), hargs])
    (by simp [hg0, hget 2 (by norm_num), hargs]) (by simp [hg0, hget 4 (by norm_num), hargs])
    hEN hH hFR hLAY (by omega) hSW hPW hAW
  obtain ⟨hok, hT, ⟨g', ν', hrep, hv⟩, hkeep⟩ := hsq μ0 hRep
  have hm := sr2lnkrtEdBw_meets (lim := lim) (dp := dp) hp hdiv hpow hlog (args := args)
    (by simp [hargs]) (by norm_num) (by simp [hargs]) le_rfl (by norm_num) (by norm_num)
    (by omega) hSW hd (sr2lakqk_prog_wf nTy Rm lay.tys) hok
  rw [← hμ0] at hm
  refine hm.mono (by unfold sr2lnkrtEdBwT sr2lakqkTT; omega) fun res μ' ⟨h1, h2⟩ => ⟨?_, ?_⟩
  · rw [h2, hrep.1 16 (by norm_num), hv]
  · intro a ha; rw [h1, hkeep a ha, hout a ha]

end APSPResearch.Modular.SharedRows

end
end

module

public import Submission.M109
public import Submission.M117
public import Submission.M119
public import Submission.M132
public import Submission.M137
public import Submission.M143
public import Submission.M151
public import Submission.M163
public import Submission.M164
public import Submission.M173
public import Submission.M187
public import Submission.M193
public import Submission.M194
public import Submission.M199
public import Submission.M20
public meta import Submission.M3
public import Submission.M345
public import Submission.M35
public import Submission.M50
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
# Per-kid pipeline: the parts of the cost and the time arithmetic (`ModSr2StepCorrPipeCostD`)

`sr2soPipeCost = Nd (PQ + Z) + (Nw + w + 1) red + (w + 1) th` (`sr2sp_pc_eq`, by `rfl`), the
batcher time bound `sr2spBbat`, and `sr2sp_time_abs`: the top time, from bounds on its pieces, is
at most `C Lr^K N^ε · sr2soPipeCost`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The parts of the pipeline cost -/

section Parts
variable (K : Sr2NodeSpec) (N : ℕ) (es' : List ℕ) {numR numJ w nP : ℕ}
  (c : Sr2Tup numR numJ w nP) (sw : Bool)

/-- `N^{F − d}`. -/
noncomputable def sr2spNd : ℝ :=
  (N : ℝ) ^ (((sr2fsF (K.st (es'.map (srExchRate N))) - K.d (es'.map (srExchRate N)) : ℚ)) : ℝ)

/-- `N^{w − d}`. -/
noncomputable def sr2spNw : ℝ :=
  (N : ℝ) ^ (((K.w (es'.map (srExchRate N)) - K.d (es'.map (srExchRate N)) : ℚ)) : ℝ)

/-- `P = 1 + n1/nI` (nominal caps). -/
noncomputable def sr2spP : ℝ :=
  1 + (if sw then (c.cJ : ℝ) else (c.cI : ℝ)) / ((sr2soCaps K N es').2.1 : ℝ)

/-- `Q = 1 + n2/nJ`. -/
noncomputable def sr2spQ : ℝ :=
  1 + (if sw then (c.cI : ℝ) else (c.cJ : ℝ)) / ((sr2soCaps K N es').2.2.1 : ℝ)

/-- `S⁻¹ Σ_v (P + r1 v / a)(Q + r2 v / b)`. -/
noncomputable def sr2spZ : ℝ :=
  (∑ v, (sr2spP K N es' c sw +
      (if sw then (sr2soLRow c v : ℝ) else (sr2soERow c v : ℝ)) / ((sr2soCaps K N es').2.2.2.1 : ℝ)) *
    (sr2spQ K N es' c sw +
      (if sw then (sr2soERow c v : ℝ) else (sr2soLRow c v : ℝ)) / ((sr2soCaps K N es').2.2.2.2 : ℝ))) /
    ((sr2soCaps K N es').1 : ℝ)

/-- The third term. -/
noncomputable def sr2spTh : ℝ :=
  (c.cR : ℝ) * sr2spP K N es' c sw * sr2spQ K N es' c sw +
    ∑ v, ((if sw then (sr2soLRow c v : ℝ) else (sr2soERow c v : ℝ)) +
      (if sw then (sr2soERow c v : ℝ) else (sr2soLRow c v : ℝ))) +
    (c.cR : ℝ) * ((if sw then (c.cJ : ℝ) else (c.cI : ℝ)) + (if sw then (c.cI : ℝ) else (c.cJ : ℝ)) + 1) +
    (c.cI : ℝ) * c.cJ + (if sw then (c.cJ : ℝ) else (c.cI : ℝ)) +
    (if sw then (c.cI : ℝ) else (c.cJ : ℝ)) + 1

/-- The reduced count at the call order. -/
noncomputable def sr2spRed : ℝ := (reducedSolCount c.ti (sr2soOrd_le K N es' w) : ℝ)

theorem sr2sp_pc_eq : sr2soPipeCost K N es' c sw =
    sr2spNd K N es' * (sr2spP K N es' c sw * sr2spQ K N es' c sw + sr2spZ K N es' c sw) +
      (sr2spNw K N es' + w + 1) * sr2spRed K N es' c + (w + 1) * sr2spTh K N es' c sw := rfl

/-- The constant of the batcher time. -/
def sr2spC1 (kk : ℕ) : ℝ := 40000 + 4 * kk

/-- **The batcher time bound.** -/
noncomputable def sr2spBbat (kk : ℕ) (Ck : ℝ) (Kk : ℕ) (ε : ℝ) : ℝ :=
  sr2spC1 kk * (sr2spNd K N es' * (sr2spP K N es' c sw * sr2spQ K N es' c sw + sr2spZ K N es' c sw) +
      (w + 1) * sr2spRed K N es' c + (w + 1) * sr2spTh K N es' c sw) +
    Ck * (Real.log (N : ℝ) + 1) ^ Kk * (N : ℝ) ^ ε *
      (sr2spC1 kk * sr2spNd K N es' * (sr2spP K N es' c sw * sr2spQ K N es' c sw + sr2spZ K N es' c sw) +
        sr2spNw K N es' * sr2spRed K N es' c)

end Parts

section Facts
variable (K : Sr2NodeSpec) (N : ℕ) (es' : List ℕ) {numR numJ w nP : ℕ}
  (c : Sr2Tup numR numJ w nP) (sw : Bool)

theorem sr2sp_P_ge : 1 ≤ sr2spP K N es' c sw := by
  unfold sr2spP
  have : 0 ≤ (if sw then (c.cJ : ℝ) else (c.cI : ℝ)) / ((sr2soCaps K N es').2.1 : ℝ) := by
    split_ifs <;> positivity
  linarith

theorem sr2sp_Q_ge : 1 ≤ sr2spQ K N es' c sw := by
  unfold sr2spQ
  have : 0 ≤ (if sw then (c.cI : ℝ) else (c.cJ : ℝ)) / ((sr2soCaps K N es').2.2.1 : ℝ) := by
    split_ifs <;> positivity
  linarith

theorem sr2sp_Z_nonneg : 0 ≤ sr2spZ K N es' c sw := by
  have hP := sr2sp_P_ge K N es' c sw
  have hQ := sr2sp_Q_ge K N es' c sw
  unfold sr2spZ
  refine div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg ?_ ?_) (Nat.cast_nonneg _)
  · have : 0 ≤ (if sw then (sr2soLRow c v : ℝ) else (sr2soERow c v : ℝ)) /
        ((sr2soCaps K N es').2.2.2.1 : ℝ) := by split_ifs <;> positivity
    linarith
  · have : 0 ≤ (if sw then (sr2soERow c v : ℝ) else (sr2soLRow c v : ℝ)) /
        ((sr2soCaps K N es').2.2.2.2 : ℝ) := by split_ifs <;> positivity
    linarith

theorem sr2sp_Nd_nonneg : 0 ≤ sr2spNd K N es' := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem sr2sp_Nw_nonneg : 0 ≤ sr2spNw K N es' := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem sr2sp_red_nonneg : 0 ≤ sr2spRed K N es' c := Nat.cast_nonneg _

theorem sr2sp_rows_sum : ∑ v, ((if sw then (sr2soLRow c v : ℝ) else (sr2soERow c v : ℝ)) +
      (if sw then (sr2soERow c v : ℝ) else (sr2soLRow c v : ℝ))) =
    (sr2spEtot c : ℝ) + sr2spLtot c := by
  unfold sr2spEtot sr2spLtot
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases sw <;> simp; ring

/-- Lower bounds of the third term. -/
theorem sr2sp_th_ge :
    1 ≤ sr2spTh K N es' c sw ∧
    ((sr2spEtot c + sr2spLtot c + c.cR * (c.cI + c.cJ + 1) + c.cI * c.cJ + c.cR + c.cI + c.cJ + 1 :
      ℕ) : ℝ) ≤ sr2spTh K N es' c sw ∧
    ((sr2spEtot c + sr2spLtot c + c.cR * (sr2spN2 c.cI c.cJ sw + 1) + 1 : ℕ) : ℝ) ≤
      sr2spTh K N es' c sw ∧
    ((c.cI + c.cJ + sr2spEtot c + sr2spLtot c + 1 : ℕ) : ℝ) ≤ sr2spTh K N es' c sw := by
  have hP := sr2sp_P_ge K N es' c sw
  have hQ := sr2sp_Q_ge K N es' c sw
  have hPQ : (c.cR : ℝ) ≤ (c.cR : ℝ) * sr2spP K N es' c sw * sr2spQ K N es' c sw := by
    have h0 : (0 : ℝ) ≤ c.cR := Nat.cast_nonneg _
    have : 1 ≤ sr2spP K N es' c sw * sr2spQ K N es' c sw := by nlinarith
    nlinarith
  have hn : (if sw then (c.cJ : ℝ) else (c.cI : ℝ)) + (if sw then (c.cI : ℝ) else (c.cJ : ℝ)) =
      (c.cI : ℝ) + c.cJ := by cases sw <;> simp <;> ring
  have hn2 : ((sr2spN2 c.cI c.cJ sw : ℕ) : ℝ) ≤ (c.cI : ℝ) + c.cJ := by
    cases sw <;> simp [sr2spN2]
  have eth : sr2spTh K N es' c sw = (c.cR : ℝ) * sr2spP K N es' c sw * sr2spQ K N es' c sw +
      ((sr2spEtot c : ℝ) + sr2spLtot c) + (c.cR : ℝ) * ((c.cI : ℝ) + c.cJ + 1) +
      (c.cI : ℝ) * c.cJ + ((c.cI : ℝ) + c.cJ) + 1 := by
    unfold sr2spTh
    rw [sr2sp_rows_sum, hn, ← hn]; ring
  have h0R : (0 : ℝ) ≤ c.cR := Nat.cast_nonneg _
  have h0I : (0 : ℝ) ≤ c.cI := Nat.cast_nonneg _
  have h0J : (0 : ℝ) ≤ c.cJ := Nat.cast_nonneg _
  have h0E : (0 : ℝ) ≤ sr2spEtot c := Nat.cast_nonneg _
  have h0L : (0 : ℝ) ≤ sr2spLtot c := Nat.cast_nonneg _
  have hIJ : (0 : ℝ) ≤ (c.cI : ℝ) * c.cJ := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [eth] <;> push_cast
  · nlinarith
  · nlinarith
  · have : (c.cR : ℝ) * ((sr2spN2 c.cI c.cJ sw : ℕ) + 1) ≤ (c.cR : ℝ) * ((c.cI : ℝ) + c.cJ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) h0R
    nlinarith
  · nlinarith

end Facts

theorem sr2sp_C1_ge (kk : ℕ) : 30000 ≤ sr2spC1 kk := by
  unfold sr2spC1; have : (0 : ℝ) ≤ kk := Nat.cast_nonneg _; linarith

theorem sr2sp_Bbat_nonneg (K : Sr2NodeSpec) {N : ℕ} (es' : List ℕ) {numR numJ w nP : ℕ}
    (c : Sr2Tup numR numJ w nP) (sw : Bool) (kk : ℕ) {Ck : ℝ} (Kk : ℕ) (ε : ℝ) (hN : 1 ≤ N)
    (hCk : 0 ≤ Ck) : 0 ≤ sr2spBbat K N es' c sw kk Ck Kk ε := by
  have hP := sr2sp_P_ge K N es' c sw
  have hQ := sr2sp_Q_ge K N es' c sw
  have hZ := sr2sp_Z_nonneg K N es' c sw
  have hNd := sr2sp_Nd_nonneg K N es'
  have hNw := sr2sp_Nw_nonneg K N es'
  have hr := sr2sp_red_nonneg K N es' c
  have hth := (sr2sp_th_ge K N es' c sw).1
  have hc1 := sr2sp_C1_ge kk
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  have hNe : 0 ≤ (N : ℝ) ^ ε := Real.rpow_nonneg (by linarith) _
  have hPQ : 0 ≤ sr2spP K N es' c sw * sr2spQ K N es' c sw := by positivity
  unfold sr2spBbat
  have : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have h1 : 0 ≤ sr2spNd K N es' * (sr2spP K N es' c sw * sr2spQ K N es' c sw + sr2spZ K N es' c sw) :=
    by positivity
  have h2 : 0 ≤ sr2spC1 kk * sr2spNd K N es' *
      (sr2spP K N es' c sw * sr2spQ K N es' c sw + sr2spZ K N es' c sw) := by positivity
  have h3 : 0 ≤ (w + 1 : ℝ) * sr2spRed K N es' c := by positivity
  have h4 : 0 ≤ (w + 1 : ℝ) * sr2spTh K N es' c sw := by positivity
  have h5 : 0 ≤ sr2spNw K N es' * sr2spRed K N es' c := by positivity
  have h6 : 0 ≤ Ck * (Real.log (N : ℝ) + 1) ^ Kk * (N : ℝ) ^ ε := by positivity
  have h7 := mul_nonneg h6 (add_nonneg h2 h5)
  have h8 := mul_nonneg (by linarith : (0 : ℝ) ≤ sr2spC1 kk) (add_nonneg (add_nonneg h1 h3) h4)
  linarith

theorem sr2sp_pc_ge (K : Sr2NodeSpec) (N : ℕ) (es' : List ℕ) {numR numJ w nP : ℕ}
    (c : Sr2Tup numR numJ w nP) (sw : Bool) : 1 ≤ sr2soPipeCost K N es' c sw := by
  rw [sr2sp_pc_eq]
  have hP := sr2sp_P_ge K N es' c sw
  have hQ := sr2sp_Q_ge K N es' c sw
  have hZ := sr2sp_Z_nonneg K N es' c sw
  have hNd := sr2sp_Nd_nonneg K N es'
  have hNw := sr2sp_Nw_nonneg K N es'
  have hr := sr2sp_red_nonneg K N es' c
  have hth := (sr2sp_th_ge K N es' c sw).1
  have : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have h1 : 0 ≤ sr2spNd K N es' * (sr2spP K N es' c sw * sr2spQ K N es' c sw + sr2spZ K N es' c sw) :=
    by have : 0 ≤ sr2spP K N es' c sw * sr2spQ K N es' c sw := by positivity
       positivity
  have h3 : 0 ≤ (sr2spNw K N es' + w + 1 : ℝ) * sr2spRed K N es' c := by positivity
  have h4 : sr2spTh K N es' c sw ≤ (w + 1 : ℝ) * sr2spTh K N es' c sw := by nlinarith
  linarith

theorem sr2sp_hundred {a b c d : ℝ} (ha : 100 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    100 ≤ a * b * c * d := by
  have h1 : a ≤ a * b := le_mul_of_one_le_right (by linarith) hb
  have h2 : a * b ≤ a * b * c := le_mul_of_one_le_right (by nlinarith) hc
  have h3 : a * b * c ≤ a * b * c * d := le_mul_of_one_le_right (by nlinarith) hd
  linarith

theorem sr2sp_th_cRPQ (K : Sr2NodeSpec) (N : ℕ) (es' : List ℕ) {numR numJ w nP : ℕ}
    (c : Sr2Tup numR numJ w nP) (sw : Bool) :
    (c.cR : ℝ) * sr2spP K N es' c sw * sr2spQ K N es' c sw ≤ sr2spTh K N es' c sw := by
  unfold sr2spTh
  have h1 : 0 ≤ ∑ v, ((if sw then (sr2soLRow c v : ℝ) else (sr2soERow c v : ℝ)) +
      (if sw then (sr2soERow c v : ℝ) else (sr2soLRow c v : ℝ))) :=
    Finset.sum_nonneg fun v _ => by split_ifs <;> positivity
  have h2 : (0 : ℝ) ≤ (c.cR : ℝ) * ((if sw then (c.cJ : ℝ) else (c.cI : ℝ)) +
      (if sw then (c.cI : ℝ) else (c.cJ : ℝ)) + 1) := by split_ifs <;> positivity
  have h3 : (0 : ℝ) ≤ (c.cI : ℝ) * c.cJ := by positivity
  have h4 : (0 : ℝ) ≤ (if sw then (c.cJ : ℝ) else (c.cI : ℝ)) := by split_ifs <;> positivity
  have h5 : (0 : ℝ) ≤ (if sw then (c.cI : ℝ) else (c.cJ : ℝ)) := by split_ifs <;> positivity
  linarith

/-- The node cost of one batch: `L (Nd + Iw Nw)` with `L = C Lr^K N^ε`. -/
theorem sr2sp_fsCost_eq (K : Sr2NodeSpec) {N : ℕ} (es' : List ℕ) (hN : 1 ≤ N) (C : ℝ) (Kk : ℕ)
    (ε : ℝ) (Iw : ℕ) :
    sr2fsCost C Kk ε N (K.st (es'.map (srExchRate N))) (K.w (es'.map (srExchRate N)))
        (K.d (es'.map (srExchRate N))) Iw =
      C * (Real.log (N : ℝ) + 1) ^ Kk * (N : ℝ) ^ ε *
        (sr2spNd K N es' + (Iw : ℝ) * sr2spNw K N es') := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold sr2fsCost sr2spNd sr2spNw
  set F := sr2fsF (K.st (es'.map (srExchRate N)))
  set wo := K.w (es'.map (srExchRate N))
  set d := K.d (es'.map (srExchRate N))
  have e1 : (N : ℝ) ^ ((((F - d : ℚ)) : ℝ) + ε) = (N : ℝ) ^ (((F - d : ℚ)) : ℝ) * (N : ℝ) ^ ε :=
    Real.rpow_add hN0 _ _
  have e2 : (N : ℝ) ^ (((F - d : ℚ)) : ℝ) =
      (N : ℝ) ^ (((F - wo : ℚ)) : ℝ) * (N : ℝ) ^ (((wo - d : ℚ)) : ℝ) := by
    rw [← Real.rpow_add hN0]; congr 1; push_cast; ring
  have hp : (0 : ℝ) < (N : ℝ) ^ (((F - wo : ℚ)) : ℝ) := Real.rpow_pos_of_pos hN0 _
  rw [e1, e2]
  field_simp

/-- **The batcher arithmetic.** The terms of `sr2bTotSteps_split` against the batcher bound. -/
theorem sr2sp_bat_arith {n1 cR NE P' Q' nI' nJ' Sg NB bs Sc kk card P Q Z S Nd Nw red th wr L : ℝ}
    (hP' : P' ≤ P) (hQ' : Q' ≤ Q) (hP'0 : 0 ≤ P') (hQ'0 : 0 ≤ Q') (hP1 : 1 ≤ P) (hQ1 : 1 ≤ Q)
    (hsmall : n1 + cR + NE + 3 ≤ 4 * th) (hcR : 0 ≤ cR) (hcRPQ : cR * P * Q ≤ th)
    (hnn : nI' * nJ' + nI' + 1 ≤ 48 * Nd) (hSg : Sg ≤ 4 * S * Z) (hSNd : S ≤ Nd) (hS0 : 0 < S)
    (hNB : NB ≤ P' * Q' + Sg / S) (hbs : bs ≤ 1360 * Nd) (hbs0 : 0 ≤ bs) (hNB0 : 0 ≤ NB)
    (hSc : Sc ≤ L * (NB * Nd + Nw * red)) (hcard : card ≤ red) (hkk : 0 ≤ kk) (hZ : 0 ≤ Z)
    (hred : 0 ≤ red) (hNd : 1 ≤ Nd) (hNw : 0 ≤ Nw) (hth : 0 ≤ th) (hwr : 0 ≤ wr) (hL : 0 ≤ L) :
    300 * (n1 + cR + NE + cR * P' * (Q' + 1) + P' * (Q' + 1) * (nI' * nJ' + nI' + 1) + 3) +
        100 * Sg + NB * bs + (Sc + kk * NB) + 100 * card ≤
      (40000 + 4 * kk) * (Nd * (P * Q + Z) + (wr + 1) * red + (wr + 1) * th) +
        L * ((40000 + 4 * kk) * Nd * (P * Q + Z) + Nw * red) := by
  have hPQ : 1 ≤ P * Q := by nlinarith
  have hSgS : Sg / S ≤ 4 * Z := by rw [div_le_iff₀ hS0]; linarith
  have hNB' : NB ≤ P * Q + 4 * Z := by
    have : P' * Q' ≤ P * Q := mul_le_mul hP' hQ' hQ'0 (by linarith)
    linarith
  have hQ2 : Q' + 1 ≤ 2 * Q := by linarith
  have h1 : cR * P' * (Q' + 1) ≤ 2 * th := by
    have : P' * (Q' + 1) ≤ P * (2 * Q) := mul_le_mul hP' hQ2 (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left this hcR
    nlinarith
  have h2 : P' * (Q' + 1) * (nI' * nJ' + nI' + 1) ≤ 96 * (P * Q) * Nd := by
    have hA : P' * (Q' + 1) ≤ 2 * (P * Q) := by
      have := mul_le_mul hP' hQ2 (by linarith) (by linarith); nlinarith
    have hB0 : 0 ≤ P' * (Q' + 1) := by positivity
    have hn0 : 0 ≤ nI' * nJ' + nI' + 1 ∨ nI' * nJ' + nI' + 1 < 0 := le_or_gt _ _
    rcases hn0 with hn0 | hn0
    · calc P' * (Q' + 1) * (nI' * nJ' + nI' + 1) ≤ (2 * (P * Q)) * (48 * Nd) :=
            mul_le_mul hA hnn hn0 (by positivity)
        _ = 96 * (P * Q) * Nd := by ring
    · have : P' * (Q' + 1) * (nI' * nJ' + nI' + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB0 hn0.le
      have : 0 ≤ 96 * (P * Q) * Nd := by positivity
      linarith
  have h3 : 100 * Sg ≤ 400 * Nd * Z := by
    have : S * Z ≤ Nd * Z := mul_le_mul_of_nonneg_right hSNd hZ
    nlinarith
  have hPQZ : 0 ≤ P * Q + 4 * Z := by positivity
  have h4 : NB * bs ≤ 1360 * Nd * (P * Q + 4 * Z) := by
    calc NB * bs ≤ (P * Q + 4 * Z) * (1360 * Nd) := mul_le_mul hNB' hbs hbs0 hPQZ
      _ = 1360 * Nd * (P * Q + 4 * Z) := by ring
  have h5 : kk * NB ≤ kk * Nd * (P * Q + 4 * Z) := by
    have : NB ≤ Nd * (P * Q + 4 * Z) := by nlinarith
    have := mul_le_mul_of_nonneg_left this hkk
    linarith
  have h6 : Sc ≤ L * ((40000 + 4 * kk) * Nd * (P * Q + Z) + Nw * red) := by
    refine hSc.trans (mul_le_mul_of_nonneg_left ?_ hL)
    have : NB * Nd ≤ (P * Q + 4 * Z) * Nd := mul_le_mul_of_nonneg_right hNB' (by linarith)
    have e1 : 0 ≤ Nd * (P * Q) := by positivity
    have e2 : 0 ≤ Nd * Z := by positivity
    have e3 : 0 ≤ kk * (Nd * (P * Q)) := by positivity
    have e4 : 0 ≤ kk * (Nd * Z) := by positivity
    have : (P * Q + 4 * Z) * Nd ≤ (40000 + 4 * kk) * Nd * (P * Q + Z) := by
      have q1 : (P * Q + 4 * Z) * Nd = Nd * (P * Q) + 4 * (Nd * Z) := by ring
      have q2 : (40000 + 4 * kk) * Nd * (P * Q + Z) = 40000 * (Nd * (P * Q)) + 40000 * (Nd * Z) +
          4 * (kk * (Nd * (P * Q))) + 4 * (kk * (Nd * Z)) := by ring
      rw [q1, q2]; linarith
    linarith
  have hth' : 0 ≤ kk * th := by positivity
  have hwth : 0 ≤ wr * th := by positivity
  have hkwth : 0 ≤ kk * (wr * th) := by positivity
  have hkr : 0 ≤ kk * red := by positivity
  have hwr' : 0 ≤ wr * red := by positivity
  have hkwr : 0 ≤ kk * (wr * red) := by positivity
  have e1 : 0 ≤ Nd * (P * Q) := by positivity
  have e2 : 0 ≤ Nd * Z := by positivity
  have e3 : 0 ≤ kk * (Nd * (P * Q)) := by positivity
  have e4 : 0 ≤ kk * (Nd * Z) := by positivity
  have hR : (40000 + 4 * kk) * (Nd * (P * Q + Z) + (wr + 1) * red + (wr + 1) * th) =
      40000 * (Nd * (P * Q)) + 40000 * (Nd * Z) + 4 * (kk * (Nd * (P * Q))) +
        4 * (kk * (Nd * Z)) + 40000 * (wr * red) + 40000 * red + 4 * (kk * (wr * red)) +
        4 * (kk * red) + 40000 * (wr * th) + 40000 * th + 4 * (kk * (wr * th)) + 4 * (kk * th) := by
    ring
  have hL1 : 300 * (n1 + cR + NE + cR * P' * (Q' + 1) + P' * (Q' + 1) * (nI' * nJ' + nI' + 1) + 3) ≤
      1800 * th + 28800 * (Nd * (P * Q)) := by
    have : 96 * (P * Q) * Nd = 96 * (Nd * (P * Q)) := by ring
    linarith
  have h3' : 100 * Sg ≤ 400 * (Nd * Z) := by linarith
  have h4' : NB * bs ≤ 1360 * (Nd * (P * Q)) + 5440 * (Nd * Z) := by
    have : 1360 * Nd * (P * Q + 4 * Z) = 1360 * (Nd * (P * Q)) + 5440 * (Nd * Z) := by ring
    linarith
  have h5' : kk * NB ≤ kk * (Nd * (P * Q)) + 4 * (kk * (Nd * Z)) := by
    have : kk * Nd * (P * Q + 4 * Z) = kk * (Nd * (P * Q)) + 4 * (kk * (Nd * Z)) := by ring
    linarith
  rw [hR]
  linarith

/-- **The time arithmetic of the top.** -/
theorem sr2sp_time_abs {Tsp Tm Tb Tk To : ℕ}
    {Nd Nw PQ Z red wr th Lr Nε Ck c1 Cm Cb Co Cs A : ℝ} {Kk Ks : ℕ}
    (hNd : 0 ≤ Nd) (hNw : 0 ≤ Nw) (hPQ : 0 ≤ PQ) (hZ : 0 ≤ Z) (hred : 0 ≤ red) (hwr : 0 ≤ wr)
    (hth : 1 ≤ th) (hLr : 1 ≤ Lr) (hNε : 1 ≤ Nε) (hCk : 0 ≤ Ck) (hc1 : 0 ≤ c1) (hCm : 0 ≤ Cm)
    (hCb : 0 ≤ Cb) (hCo : 0 ≤ Co) (hCs : 0 ≤ Cs) (hA : 0 ≤ A)
    (hsp : (Tsp : ℝ) ≤ Cs * (A * Lr) ^ Ks)
    (hm : (Tm : ℝ) ≤ Cm * ((wr + 1) * th))
    (hb : (Tb : ℝ) ≤ c1 * (Nd * (PQ + Z) + (wr + 1) * red + (wr + 1) * th) +
      Ck * Lr ^ Kk * Nε * (c1 * Nd * (PQ + Z) + Nw * red) + 1)
    (hk : (Tk : ℝ) ≤ Cb * ((wr + 1) * red + (wr + 1) * th))
    (ho : (To : ℝ) ≤ Co * ((wr + 1) * th)) :
    ((Tsp + Tm + Tb + Tk + To : ℕ) : ℝ) ≤
      ((c1 + Cm + Cb + Co + 1) + ((c1 + Cm + Cb + Co + 1) + 1) * Ck + Cs * A ^ Ks) *
        Lr ^ (Kk + Ks) * Nε * (Nd * (PQ + Z) + (Nw + wr + 1) * red + (wr + 1) * th) := by
  set X := Nd * (PQ + Z) + (wr + 1) * red + (wr + 1) * th with hX
  set c1' := c1 + Cm + Cb + Co + 1 with hc1'
  have hY1 : 1 ≤ (wr + 1) * th := by nlinarith
  have hR0 : 0 ≤ (wr + 1) * red := by positivity
  have hD0 : 0 ≤ Nd * (PQ + Z) := by positivity
  have hYX : (wr + 1) * th ≤ X := by linarith
  have hRYX : (wr + 1) * red + (wr + 1) * th ≤ X := by linarith
  have hX1 : 1 ≤ X := le_trans hY1 hYX
  have hLk : 0 ≤ Ck * Lr ^ Kk * Nε := by
    have : (0 : ℝ) ≤ Lr := by linarith
    have : (0 : ℝ) ≤ Nε := by linarith
    positivity
  have hkid : Ck * Lr ^ Kk * Nε * (c1 * Nd * (PQ + Z) + Nw * red) ≤
      Ck * Lr ^ Kk * Nε * (c1' * Nd * (PQ + Z) + Nw * red) := by
    refine mul_le_mul_of_nonneg_left ?_ hLk
    have : c1 * (Nd * (PQ + Z)) ≤ c1' * (Nd * (PQ + Z)) :=
      mul_le_mul_of_nonneg_right (by rw [hc1']; linarith) hD0
    nlinarith
  have hspr : (Tsp : ℝ) ≤ Cs * A ^ Ks * Lr ^ Ks := by rw [mul_pow] at hsp; linarith
  have e1 : Cm * ((wr + 1) * th) ≤ Cm * X := mul_le_mul_of_nonneg_left hYX hCm
  have e2 : Cb * ((wr + 1) * red + (wr + 1) * th) ≤ Cb * X := mul_le_mul_of_nonneg_left hRYX hCb
  have e3 : Co * ((wr + 1) * th) ≤ Co * X := mul_le_mul_of_nonneg_left hYX hCo
  have hT : ((Tsp + Tm + Tb + Tk + To : ℕ) : ℝ) ≤ c1' * X +
      Ck * Lr ^ Kk * Nε * (c1' * Nd * (PQ + Z) + Nw * red) + Cs * A ^ Ks * Lr ^ Ks := by
    push_cast
    have : c1' * X = c1 * X + Cm * X + Cb * X + Co * X + X := by rw [hc1']; ring
    linarith
  exact sr2sp_cost_fin hNd hNw hPQ hZ hred hwr hth hLr hNε hCk (by rw [hc1']; linarith)
    (by positivity) hT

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
# Per-kid pipeline: the batcher time (`ModSr2StepCorrPipeBatT`)

`sr2spb_time`: the batcher's steps `sr2bTotSteps` (with the kid's steps per batch and `kk`
argument steps) are at most `sr2spBbat`. From `sr2bTotSteps_split`, the clamp lemmas, the room
lemmas, the kid node cost, and `sr2sp_bat_arith`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Rows
variable {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) {w' : ℕ} (hw : w' ≤ w) (sw : Bool)

/-- Kid `E` rows are at most the tuple's oriented first rows. -/
theorem sr2spb_rowE (v : Fin c.cR) :
    ∑ i, ((sr2spInst c.ti hw sw).E v i).card ≤ cond sw (sr2soLRow c v) (sr2soERow c v) := by
  cases sw
  · exact sr2sp_reduce_rowE_le c.ti hw v
  · exact sr2sp_reduce_rowL_le c.ti hw v

/-- Kid `L` rows are at most the tuple's oriented second rows. -/
theorem sr2spb_rowL (v : Fin c.cR) :
    ∑ j, ((sr2spInst c.ti hw sw).L v j).card ≤ cond sw (sr2soERow c v) (sr2soLRow c v) := by
  cases sw
  · exact sr2sp_reduce_rowL_le c.ti hw v
  · exact sr2sp_reduce_rowE_le c.ti hw v

theorem sr2spb_R1_eq : (∑ v, cond sw (sr2soLRow c v) (sr2soERow c v)) = sr2sptR1 c sw := by
  cases sw <;> rfl

theorem sr2spb_R2_eq : (∑ v, cond sw (sr2soERow c v) (sr2soLRow c v)) = sr2sptR2 c sw := by
  cases sw <;> rfl

theorem sr2spb_row_le_R1 (v : Fin c.cR) : cond sw (sr2soLRow c v) (sr2soERow c v) ≤ sr2sptR1 c sw := by
  rw [← sr2spb_R1_eq]
  exact Finset.single_le_sum (f := fun v => cond sw (sr2soLRow c v) (sr2soERow c v))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

theorem sr2spb_row_le_R2 (v : Fin c.cR) : cond sw (sr2soERow c v) (sr2soLRow c v) ≤ sr2sptR2 c sw := by
  rw [← sr2spb_R2_eq]
  exact Finset.single_le_sum (f := fun v => cond sw (sr2soERow c v) (sr2soLRow c v))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

theorem sr2spb_cast_r1 (v : Fin c.cR) :
    ((cond sw (sr2soLRow c v) (sr2soERow c v) : ℕ) : ℝ) =
      if sw then (sr2soLRow c v : ℝ) else (sr2soERow c v : ℝ) := by cases sw <;> rfl

theorem sr2spb_cast_r2 (v : Fin c.cR) :
    ((cond sw (sr2soERow c v) (sr2soLRow c v) : ℕ) : ℝ) =
      if sw then (sr2soERow c v : ℝ) else (sr2soLRow c v : ℝ) := by cases sw <;> rfl

theorem sr2spb_cast_n1 :
    ((sr2spN1 c.cI c.cJ sw : ℕ) : ℝ) = if sw then (c.cJ : ℝ) else (c.cI : ℝ) := by
  cases sw <;> rfl

theorem sr2spb_cast_n2 :
    ((sr2spN2 c.cI c.cJ sw : ℕ) : ℝ) = if sw then (c.cI : ℝ) else (c.cJ : ℝ) := by
  cases sw <;> rfl

end Rows

/-- Kid `E` total is at most the oriented first total. -/
theorem sr2spb_NE_le {numR numJ w nP : ℕ} {c : Sr2Tup numR numJ w nP} {w' : ℕ} (hw : w' ≤ w)
    {sw : Bool} {μ2 : ℕ → ℤ} (csr : SrListCsr (sr2spInst c.ti hw sw) μ2) :
    csr.eOff c.cR ≤ sr2sptR1 c sw := by
  rw [sr2sp_tot_e csr, ← sr2spb_R1_eq]
  exact Finset.sum_le_sum fun v _ => sr2spb_rowE c hw sw v

/-- Kid `L` total is at most the oriented second total. -/
theorem sr2spb_NL_le {numR numJ w nP : ℕ} {c : Sr2Tup numR numJ w nP} {w' : ℕ} (hw : w' ≤ w)
    {sw : Bool} {μ2 : ℕ → ℤ} (csr : SrListCsr (sr2spInst c.ti hw sw) μ2)
    (hLV : ∀ x < csr.lOff (c.cR * sr2spN2 c.cI c.cJ sw),
      0 ≤ μ2 (csr.L_VAL + x) ∧ μ2 (csr.L_VAL + x) < 2 ^ w') :
    csr.lOff (c.cR * sr2spN2 c.cI c.cJ sw) ≤ sr2sptR2 c sw := by
  rw [sr2sp_tot_l csr hLV, ← sr2spb_R2_eq]
  exact Finset.sum_le_sum fun v _ => sr2spb_rowL c hw sw v

/-- `⌈n/x⌉ ≤ n` for `x ≥ 1`. -/
theorem sr2spb_cp_le (n x : ℕ) (hx : 0 < x) : sr2CP n x ≤ n := by
  unfold sr2CP
  have : (n + x - 1) / x < n + 1 := by
    rw [Nat.div_lt_iff_lt_mul hx]
    have : n ≤ n * x := Nat.le_mul_of_pos_right _ hx
    rw [Nat.add_mul, Nat.one_mul]; omega
  omega

/-- Monotonicity of `polyBound` on five parameters. -/
theorem sr2spb_pb5 {s k a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℕ} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2)
    (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) :
    polyBound s k [a1, a2, a3, a4, a5] ≤ polyBound s k [b1, b2, b3, b4, b5] := by
  unfold polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  gcongr

/-- A clamped cap is at most `2 n` for the threshold `log₂ n + 1`. -/
theorem sr2spb_cap_le (e n : ℕ) (hn : 1 ≤ n) : 2 ^ min e (Nat.log 2 n + 1) ≤ 2 * n :=
  (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)).trans (sr2spt_pow_log_le n hn)

/-- The clamped `S` is at most `2(r1+1) · 2(r2+1)`. -/
theorem sr2spb_capS_le (e r1 r2 : ℕ) :
    2 ^ min e ((Nat.log 2 (r1 + 1) + 1) + (Nat.log 2 (r2 + 1) + 1)) ≤
      (2 * (r1 + 1)) * (2 * (r2 + 1)) := by
  calc 2 ^ min e ((Nat.log 2 (r1 + 1) + 1) + (Nat.log 2 (r2 + 1) + 1))
      ≤ 2 ^ ((Nat.log 2 (r1 + 1) + 1) + (Nat.log 2 (r2 + 1) + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
    _ = 2 ^ (Nat.log 2 (r1 + 1) + 1) * 2 ^ (Nat.log 2 (r2 + 1) + 1) := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul (sr2spt_pow_log_le _ (by omega)) (sr2spt_pow_log_le _ (by omega))

/-- With `reduceMod le_rfl = id`, the full-order reduced count is at most the solutions. -/
theorem sr2spb_rsc_le {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) :
    reducedSolCountMasked inst mask le_rfl ≤ (srListSols inst).card := by
  classical
  unfold reducedSolCountMasked srListSols
  refine Finset.card_le_card fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  have hid : ∀ x : ZMod (2 ^ w), reduceMod (le_refl w) x = x := fun x => by
    simp [reduceMod]
  rw [hid, hid, hid] at hs
  exact hs.2

/-- The batch count with the clamped `S`. -/
theorem sr2spb_nb {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {S nI nJ a b e t : ℕ} (hSd : S = 2 ^ min e t) (hnI : 0 < nI)
    (hnJ : 0 < nJ) (ha : 0 < a) (hb : 0 < b)
    (hlt : csr.eOff numR * csr.lOff (numR * numJ) < 2 ^ t) :
    ((∑ p ∈ Finset.range (sr2CP numI nI), ∑ q ∈ Finset.range (sr2CP numJ nJ),
      sr2bNB csr S nI nJ a b p q : ℕ) : ℝ) ≤
      ((sr2CP numI nI : ℕ) : ℝ) * ((sr2CP numJ nJ : ℕ) : ℝ) +
      (∑ v : Fin numR, ((sr2CP numI nI : ℕ) +
        ((csr.eOff (v.val + 1) - csr.eOff v.val : ℕ) : ℝ) / (a : ℝ)) *
      ((sr2CP numJ nJ : ℕ) + ((csr.lOff ((v.val + 1) * numJ) - csr.lOff (v.val * numJ) : ℕ) :
        ℝ) / (b : ℝ))) / (2 : ℝ) ^ e := by
  subst hSd
  obtain ⟨pc1, pc2⟩ := sr2bPairs_counts csr nI nJ a b hnI hnJ ha hb
  have hc := sr2sp_nb_clamp (Finset.range (sr2CP numI nI) ×ˢ Finset.range (sr2CP numJ nJ))
    (fun x => (sr2bPairs csr nI nJ a b x.1 x.2).length) (e := e) (t := t)
    (fun x _ => lt_of_le_of_lt (pc1 x.1 x.2) hlt)
  rw [Finset.card_product, Finset.card_range, Finset.card_range, Finset.sum_product, Nat.cast_mul]
    at hc
  dsimp only at hc
  refine le_trans (le_of_eq ?_) (hc.trans ?_)
  · simp only [sr2bNB, sr2CP]
  · rw [Finset.sum_product]
    dsimp only
    exact add_le_add le_rfl (div_le_div_of_nonneg_right pc2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) e))

/-- The per-batch steps are at most `1360 N^{F-d}`. -/
theorem sr2spb_bs {N : ℕ} {s : Sr2Lists} {Nd : ℝ} {S nJ a b eR eJ eA eB tS t2 tA tB : ℕ}
    (heR : eR = sr2soDy N s.R) (heJ : eJ = sr2soDy N s.B - sr2soDy N s.G) (heA : eA = sr2soDy N s.A)
    (heB : eB = sr2soDy N s.B) (hSd : S = 2 ^ min eR tS) (hnJd : nJ = 2 ^ min eJ t2)
    (had : a = 2 ^ min eA tA) (hbd : b = 2 ^ min eB tB)
    (rA : (srExpSizeExact N s.R : ℝ) * srExpSizeExact N s.A ≤ Nd)
    (rB : (srExpSizeExact N s.R : ℝ) * srExpSizeExact N s.B ≤ Nd)
    (rBG : (srExpSizeExact N s.R : ℝ) * srExpSizeExact N (s.B - s.G) ≤ Nd)
    (rR : (srExpSizeExact N s.R : ℝ) ≤ Nd) (rNd : 1 ≤ Nd) :
    ((sr2bBatchSteps S nJ a b : ℕ) : ℝ) ≤ 1360 * Nd := by
  subst heR heJ heA heB hSd hnJd had hbd
  have q1 : ((2 : ℝ) ^ min (sr2soDy N s.R) tS) ≤ (srExpSizeExact N s.R : ℝ) := by
    exact_mod_cast sr2sp_pow_min_le (sr2soDy N s.R) tS
  have q2 : ((2 : ℝ) ^ min (sr2soDy N s.A) tA) ≤ (srExpSizeExact N s.A : ℝ) := by
    exact_mod_cast sr2sp_pow_min_le (sr2soDy N s.A) tA
  have q3 : ((2 : ℝ) ^ min (sr2soDy N s.B) tB) ≤ (srExpSizeExact N s.B : ℝ) := by
    exact_mod_cast sr2sp_pow_min_le (sr2soDy N s.B) tB
  have q4 : ((2 : ℝ) ^ min (sr2soDy N s.B - sr2soDy N s.G) t2) ≤
      4 * (srExpSizeExact N (s.B - s.G) : ℝ) := by
    exact_mod_cast (sr2sp_pow_min_le _ t2).trans (sr2sp_nameCap_le N s.B s.G)
  have z2 : (0 : ℝ) ≤ (srExpSizeExact N s.R : ℝ) := by positivity
  have m1 := mul_le_mul q1 q2 (by positivity) z2
  have m2 := mul_le_mul q1 q4 (by positivity) z2
  have m3 := mul_le_mul q1 q3 (by positivity) z2
  unfold sr2bBatchSteps
  push_cast
  linarith [m1, m2, m3, q1, rA, rB, rBG, rR, rNd]

set_option maxHeartbeats 2000000 in
/-- **The batcher time.** The caps are `2^{min e t}` with the nominal exponents `e` of `K` and
thresholds `t` above the clamped quantities. -/
theorem sr2spb_time {K : Sr2NodeSpec} {kk N0 : ℕ} {steps : ℕ → List ℕ → ℕ → ℕ} {Ck : ℝ} {Kk : ℕ}
    {ε : ℝ}
    (hkT : ∀ (N : ℕ) (es : List ℕ) (Iw : ℕ), N0 ≤ N → K.dom (es.map (srExchRate N)) →
      (steps N es Iw : ℝ) ≤
        sr2fsCost Ck Kk ε N (K.st (es.map (srExchRate N))) (K.w (es.map (srExchRate N)))
          (K.d (es.map (srExchRate N))) Iw)
    (hCk : 0 ≤ Ck) {N : ℕ} {es' : List ℕ} {numR numJ w nP : ℕ} {c : Sr2Tup numR numJ w nP}
    {sw : Bool} (hN0 : N0 ≤ N) (hN1 : 1 ≤ N) (hdom : K.dom (es'.map (srExchRate N)))
    (hR0 : 0 ≤ (K.st (es'.map (srExchRate N))).R)
    (hroom : Sr2KidRoom (K.st (es'.map (srExchRate N))) (K.d (es'.map (srExchRate N))))
    {μ2 : ℕ → ℤ} (csr : SrListCsr (sr2spInst c.ti (sr2soOrd_le K N es' w) sw) μ2)
    (hLV : ∀ x < csr.lOff (c.cR * sr2spN2 c.cI c.cJ sw),
      0 ≤ μ2 (csr.L_VAL + x) ∧ μ2 (csr.L_VAL + x) < 2 ^ sr2soOrd K N es' w)
    {S nI nJ a b eR eI eJ eA eB tS t1 t2 tA tB : ℕ}
    (heR : eR = sr2soDy N (K.st (es'.map (srExchRate N))).R)
    (heI : eI = sr2soDy N (K.st (es'.map (srExchRate N))).A -
      sr2soDy N (K.st (es'.map (srExchRate N))).X)
    (heJ : eJ = sr2soDy N (K.st (es'.map (srExchRate N))).B -
      sr2soDy N (K.st (es'.map (srExchRate N))).G)
    (heA : eA = sr2soDy N (K.st (es'.map (srExchRate N))).A)
    (heB : eB = sr2soDy N (K.st (es'.map (srExchRate N))).B)
    (hSd : S = 2 ^ min eR tS) (hnId : nI = 2 ^ min eI t1) (hnJd : nJ = 2 ^ min eJ t2)
    (had : a = 2 ^ min eA tA) (hbd : b = 2 ^ min eB tB)
    (h1 : sr2spN1 c.cI c.cJ sw < 2 ^ t1)
    (h2 : sr2spN2 c.cI c.cJ sw < 2 ^ t2) (hA : sr2sptR1 c sw < 2 ^ tA)
    (hB : sr2sptR2 c sw < 2 ^ tB) (hSt : sr2sptR1 c sw * sr2sptR2 c sw < 2 ^ tS)
    (hS : 0 < S) (hnI : 0 < nI) (hnJ : 0 < nJ) (ha : 0 < a) (hb : 0 < b)
    (mask : Fin (sr2spN1 c.cI c.cJ sw) → Fin (sr2spN2 c.cI c.cJ sw) → Bool) :
    (sr2bTotSteps csr (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) mask
      (fun β => steps N es' (reducedSolCountMasked
        (sr2BatchChild (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) β)
        (sr2BatchMask (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) mask β) le_rfl) + kk) : ℝ) ≤
      sr2spBbat K N es' c sw kk Ck Kk ε := by
  classical
  have hw := sr2soOrd_le K N es' w
  -- the split
  have hsplit := sr2bTotSteps_split csr S nI nJ a b hS hnI hnJ ha hb mask
    (fun β => steps N es' (reducedSolCountMasked
      (sr2BatchChild (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) β)
      (sr2BatchMask (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) mask β) le_rfl) + kk)
  beta_reduce at hsplit
  refine hsplit.trans ?_
  -- room
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨rA, rB, rBG, rR, rNd⟩ := sr2sp_room hN1 hR0 hroom
  have rn := sr2sp_room_names hN1 hR0 hroom
  have hNd : sr2spNd K N es' = (N : ℝ) ^ (((sr2fsF (K.st (es'.map (srExchRate N))) -
      K.d (es'.map (srExchRate N)) : ℚ)) : ℝ) := rfl
  rw [← hNd] at rA rB rBG rR rNd rn
  have hPg := sr2sp_P_ge K N es' c sw
  have hQg := sr2sp_Q_ge K N es' c sw
  have hZ := sr2sp_Z_nonneg K N es' c sw
  have hNw := sr2sp_Nw_nonneg K N es'
  have hred := sr2sp_red_nonneg K N es' c
  obtain ⟨th1, th2, -, -⟩ := sr2sp_th_ge K N es' c sw
  have hcRPQ := sr2sp_th_cRPQ K N es' c sw
  have hNe : (0 : ℝ) ≤ (N : ℝ) ^ ε := Real.rpow_nonneg (by linarith) _
  have hLr : (0 : ℝ) ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1r; linarith
  have hL : 0 ≤ Ck * (Real.log (N : ℝ) + 1) ^ Kk * (N : ℝ) ^ ε := by positivity
  -- the nominal caps
  have cS : ((sr2soCaps K N es').1 : ℝ) = (2 : ℝ) ^ eR := by rw [heR]; simp [sr2soCaps]
  have cI : ((sr2soCaps K N es').2.1 : ℝ) = (2 : ℝ) ^ eI := by rw [heI]; simp [sr2soCaps]
  have cJ : ((sr2soCaps K N es').2.2.1 : ℝ) = (2 : ℝ) ^ eJ := by rw [heJ]; simp [sr2soCaps]
  have cA : ((sr2soCaps K N es').2.2.2.1 : ℝ) = (2 : ℝ) ^ eA := by rw [heA]; simp [sr2soCaps]
  have cB : ((sr2soCaps K N es').2.2.2.2 : ℝ) = (2 : ℝ) ^ eB := by rw [heB]; simp [sr2soCaps]
  have hS0 : (0 : ℝ) < (2 : ℝ) ^ eR := by positivity
  have hSNd : (2 : ℝ) ^ eR ≤ sr2spNd K N es' := by
    have e : (2 : ℝ) ^ eR = (srExpSizeExact N (K.st (es'.map (srExchRate N))).R : ℝ) := by
      rw [heR]; simp [srExpSizeExact, sr2soDy]
    rw [e]; exact rR
  -- kid rows
  have hEv : ∀ v : Fin c.cR, csr.eOff (v.val + 1) - csr.eOff v.val ≤
      cond sw (sr2soLRow c v) (sr2soERow c v) := fun v => by
    rw [sr2sp_row_e csr v]; exact sr2spb_rowE c hw sw v
  have hLv : ∀ v : Fin c.cR, csr.lOff ((v.val + 1) * sr2spN2 c.cI c.cJ sw) -
      csr.lOff (v.val * sr2spN2 c.cI c.cJ sw) ≤ cond sw (sr2soERow c v) (sr2soLRow c v) :=
    fun v => by rw [sr2sp_row_l csr hLV v]; exact sr2spb_rowL c hw sw v
  have hNE := sr2spb_NE_le hw csr
  have hNL := sr2spb_NL_le hw csr hLV
  have hn1le : sr2spN1 c.cI c.cJ sw ≤ c.cI + c.cJ := by
    cases sw <;> simp only [sr2spN1, cond] <;> omega
  have hR1le : sr2sptR1 c sw ≤ sr2spEtot c + sr2spLtot c := by
    cases sw <;> simp only [sr2sptR1, cond] <;> omega
  -- P', Q'
  have hPc : ((sr2CP (sr2spN1 c.cI c.cJ sw) nI : ℕ) : ℝ) ≤ sr2spP K N es' c sw := by
    have := sr2sp_cp_clamp (e := eI) h1
    unfold sr2spP; rw [cI, ← sr2spb_cast_n1, hnId]; exact this
  have hQc : ((sr2CP (sr2spN2 c.cI c.cJ sw) nJ : ℕ) : ℝ) ≤ sr2spQ K N es' c sw := by
    have := sr2sp_cp_clamp (e := eJ) h2
    unfold sr2spQ; rw [cJ, ← sr2spb_cast_n2, hnJd]; exact this
  -- the row sum
  have hSZ : (2 : ℝ) ^ eR * sr2spZ K N es' c sw =
      ∑ v, (sr2spP K N es' c sw + (if sw then (sr2soLRow c v : ℝ) else (sr2soERow c v : ℝ)) /
          (2 : ℝ) ^ eA) *
        (sr2spQ K N es' c sw + (if sw then (sr2soERow c v : ℝ) else (sr2soLRow c v : ℝ)) /
          (2 : ℝ) ^ eB) := by
    unfold sr2spZ; rw [cA, cB, cS]; field_simp
  have hSg : (∑ v : Fin c.cR, ((sr2CP (sr2spN1 c.cI c.cJ sw) nI : ℕ) +
        ((csr.eOff (v.val + 1) - csr.eOff v.val : ℕ) : ℝ) / (a : ℝ)) *
      ((sr2CP (sr2spN2 c.cI c.cJ sw) nJ : ℕ) +
        ((csr.lOff ((v.val + 1) * sr2spN2 c.cI c.cJ sw) -
          csr.lOff (v.val * sr2spN2 c.cI c.cJ sw) : ℕ) : ℝ) / (b : ℝ))) ≤
      4 * (2 : ℝ) ^ eR * sr2spZ K N es' c sw := by
    rw [mul_assoc, hSZ, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hr1 : (0 : ℝ) ≤ (if sw then (sr2soLRow c v : ℝ) else (sr2soERow c v : ℝ)) /
        (2 : ℝ) ^ eA := by split_ifs <;> positivity
    have hr2 : (0 : ℝ) ≤ (if sw then (sr2soERow c v : ℝ) else (sr2soLRow c v : ℝ)) /
        (2 : ℝ) ^ eB := by split_ifs <;> positivity
    have e1 : ((sr2CP (sr2spN1 c.cI c.cJ sw) nI : ℕ) : ℝ) +
        ((csr.eOff (v.val + 1) - csr.eOff v.val : ℕ) : ℝ) / (a : ℝ) ≤
        2 * (sr2spP K N es' c sw +
          (if sw then (sr2soLRow c v : ℝ) else (sr2soERow c v : ℝ)) / (2 : ℝ) ^ eA) := by
      have hlt : csr.eOff (v.val + 1) - csr.eOff v.val < 2 ^ tA :=
        lt_of_le_of_lt ((hEv v).trans (sr2spb_row_le_R1 c sw v)) hA
      have d1 : ((csr.eOff (v.val + 1) - csr.eOff v.val : ℕ) : ℝ) / (a : ℝ) ≤
          ((csr.eOff (v.val + 1) - csr.eOff v.val : ℕ) : ℝ) / (2 : ℝ) ^ eA + 1 := by
        rw [had]; exact sr2sp_div_clamp hlt
      have d2 : ((csr.eOff (v.val + 1) - csr.eOff v.val : ℕ) : ℝ) / (2 : ℝ) ^ eA ≤
          (if sw then (sr2soLRow c v : ℝ) else (sr2soERow c v : ℝ)) / (2 : ℝ) ^ eA := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [← sr2spb_cast_r1]; exact_mod_cast hEv v
      linarith
    have e2 : ((sr2CP (sr2spN2 c.cI c.cJ sw) nJ : ℕ) : ℝ) +
        ((csr.lOff ((v.val + 1) * sr2spN2 c.cI c.cJ sw) -
          csr.lOff (v.val * sr2spN2 c.cI c.cJ sw) : ℕ) : ℝ) / (b : ℝ) ≤
        2 * (sr2spQ K N es' c sw +
          (if sw then (sr2soERow c v : ℝ) else (sr2soLRow c v : ℝ)) / (2 : ℝ) ^ eB) := by
      have hlt : csr.lOff ((v.val + 1) * sr2spN2 c.cI c.cJ sw) -
          csr.lOff (v.val * sr2spN2 c.cI c.cJ sw) < 2 ^ tB :=
        lt_of_le_of_lt ((hLv v).trans (sr2spb_row_le_R2 c sw v)) hB
      have d1 : ((csr.lOff ((v.val + 1) * sr2spN2 c.cI c.cJ sw) -
          csr.lOff (v.val * sr2spN2 c.cI c.cJ sw) : ℕ) : ℝ) / (b : ℝ) ≤
          ((csr.lOff ((v.val + 1) * sr2spN2 c.cI c.cJ sw) -
            csr.lOff (v.val * sr2spN2 c.cI c.cJ sw) : ℕ) : ℝ) / (2 : ℝ) ^ eB + 1 := by
        rw [hbd]; exact sr2sp_div_clamp hlt
      have d2 : ((csr.lOff ((v.val + 1) * sr2spN2 c.cI c.cJ sw) -
          csr.lOff (v.val * sr2spN2 c.cI c.cJ sw) : ℕ) : ℝ) / (2 : ℝ) ^ eB ≤
          (if sw then (sr2soERow c v : ℝ) else (sr2soLRow c v : ℝ)) / (2 : ℝ) ^ eB := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [← sr2spb_cast_r2]; exact_mod_cast hLv v
      linarith
    calc _ ≤ (2 * (sr2spP K N es' c sw +
            (if sw then (sr2soLRow c v : ℝ) else (sr2soERow c v : ℝ)) / (2 : ℝ) ^ eA)) *
          (2 * (sr2spQ K N es' c sw +
            (if sw then (sr2soERow c v : ℝ) else (sr2soLRow c v : ℝ)) / (2 : ℝ) ^ eB)) :=
          mul_le_mul e1 e2 (by positivity) (by linarith)
      _ = _ := by ring
  -- the batch count
  have hNB := sr2spb_nb csr hSd hnI hnJ ha hb (lt_of_le_of_lt (Nat.mul_le_mul hNE hNL) hSt)
  -- the per-batch steps
  have hbs := sr2spb_bs heR heJ heA heB hSd hnJd had hbd rA rB rBG rR rNd
  -- the kid calls
  have hIs := sr2bPlan_reduced_card_sum csr hS hnI hnJ ha hb mask (le_refl (sr2soOrd K N es' w))
  have hsol : (srListSols (sr2spInst c.ti hw sw)).card ≤ reducedSolCount c.ti hw :=
    sr2sp_kidSols_le c.ti hw sw
  have hcnt : (Finset.univ : Finset (sr2bIdx csr S nI nJ a b)).card =
      ∑ p ∈ Finset.range (sr2CP (sr2spN1 c.cI c.cJ sw) nI),
        ∑ q ∈ Finset.range (sr2CP (sr2spN2 c.cI c.cJ sw) nJ), sr2bNB csr S nI nJ a b p q := by
    have := sr2bc_sum_idx csr (S := S) (nI := nI) (nJ := nJ) (a := a) (b := b) (fun _ _ _ => 1)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at this
    rw [Finset.card_univ, this]
    simp
  have hSc : ∑ β, ((steps N es' (reducedSolCountMasked
      (sr2BatchChild (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) β)
      (sr2BatchMask (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) mask β) le_rfl) : ℕ) : ℝ) ≤
      Ck * (Real.log (N : ℝ) + 1) ^ Kk * (N : ℝ) ^ ε *
        (((∑ p ∈ Finset.range (sr2CP (sr2spN1 c.cI c.cJ sw) nI),
          ∑ q ∈ Finset.range (sr2CP (sr2spN2 c.cI c.cJ sw) nJ),
          sr2bNB csr S nI nJ a b p q : ℕ) : ℝ) * sr2spNd K N es' +
          sr2spNw K N es' * sr2spRed K N es' c) := by
    refine (Finset.sum_le_sum fun β _ => (hkT N es' _ hN0 hdom).trans
      (le_of_eq (sr2sp_fsCost_eq K es' hN1 Ck Kk ε _))).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
      hcnt]
    refine mul_le_mul_of_nonneg_left ?_ hL
    have hI : (∑ β, ((reducedSolCountMasked
        (sr2BatchChild (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) β)
        (sr2BatchMask (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) mask β) le_rfl : ℕ) : ℝ)) ≤
        sr2spRed K N es' c := by
      rw [← Nat.cast_sum, hIs]
      unfold sr2spRed
      exact_mod_cast (sr2spb_rsc_le _ mask).trans hsol
    have := mul_le_mul_of_nonneg_right hI hNw
    linarith
  have hcard : ((srListSolsMasked (sr2spInst c.ti hw sw) mask).card : ℝ) ≤ sr2spRed K N es' c := by
    unfold sr2spRed
    exact_mod_cast (Finset.card_filter_le _ _).trans hsol
  -- small terms
  have hsmall : ((sr2spN1 c.cI c.cJ sw : ℕ) : ℝ) + c.cR + csr.eOff c.cR + 3 ≤
      4 * sr2spTh K N es' c sw := by
    have hle : sr2spN1 c.cI c.cJ sw + c.cR + csr.eOff c.cR + 1 ≤ sr2spEtot c + sr2spLtot c +
        c.cR * (c.cI + c.cJ + 1) + c.cI * c.cJ + c.cR + c.cI + c.cJ + 1 := by omega
    have := le_trans ((Nat.cast_le (α := ℝ)).mpr hle) th2
    push_cast at this
    linarith
  have hnn : (nI : ℝ) * (nJ : ℝ) + (nI : ℝ) + 1 ≤ 48 * sr2spNd K N es' := by
    have x1 : nI ≤ 2 ^ eI := by rw [hnId]; exact sr2sp_pow_min_le _ _
    have x2 : nJ ≤ 2 ^ eJ := by rw [hnJd]; exact sr2sp_pow_min_le _ _
    have y1 : 1 ≤ 2 ^ eI := Nat.one_le_two_pow
    have y2 : 1 ≤ 2 ^ eJ := Nat.one_le_two_pow
    have m1 := Nat.mul_le_mul x1 x2
    have m2 : 2 ^ eI ≤ 2 ^ eI * 2 ^ eJ := Nat.le_mul_of_pos_right _ y2
    have m3 : 1 ≤ 2 ^ eI * 2 ^ eJ := Nat.mul_le_mul y1 y2
    have hle : nI * nJ + nI + 1 ≤ 3 * (2 ^ eI * 2 ^ eJ) := by omega
    have hc := (Nat.cast_le (α := ℝ)).mpr hle
    have rn' : ((2 ^ eI : ℕ) : ℝ) * ((2 ^ eJ : ℕ) : ℝ) ≤ 16 * sr2spNd K N es' := by
      rw [heI, heJ]; exact rn
    push_cast at hc rn'
    linarith
  -- assemble
  have key := sr2sp_bat_arith (n1 := ((sr2spN1 c.cI c.cJ sw : ℕ) : ℝ)) (cR := (c.cR : ℝ))
    (NE := (csr.eOff c.cR : ℝ)) (kk := (kk : ℝ)) (wr := (w : ℝ)) hPc hQc (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hPg hQg hsmall (Nat.cast_nonneg _) hcRPQ hnn hSg hSNd hS0 hNB hbs
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hSc hcard (Nat.cast_nonneg _) hZ hred rNd hNw
    (by linarith) (Nat.cast_nonneg _) hL
  have hcst : ∀ f : sr2bIdx csr S nI nJ a b → ℕ, ∑ β, ((f β + kk : ℕ) : ℝ) =
      ∑ β, (f β : ℝ) + (kk : ℝ) *
        ((∑ p ∈ Finset.range (sr2CP (sr2spN1 c.cI c.cJ sw) nI),
          ∑ q ∈ Finset.range (sr2CP (sr2spN2 c.cI c.cJ sw) nJ),
          sr2bNB csr S nI nJ a b p q : ℕ) : ℝ) := by
    intro f
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcnt]
    push_cast
    ring
  rw [hcst]
  unfold sr2spBbat sr2spC1
  linarith [key]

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
# Per-kid pipeline: the batcher call (`ModSr2StepCorrPipeBat`)

`sr2sp_bat`: the family `hBt` of `sr2sp_top_ends` for the linked program, with the time
`⌈sr2spBbat⌉₊`, from `sr2bDrv_meets` and `sr2bChildOK_of_rate` (kid family through
`sr2sp_link_meets 3`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 2. The batcher family -/

/-- The family `hBt` of `sr2sp_top_ends`. -/
def Sr2spBatFam (lim : Limits) (P : Program) (d : ℕ) (K : Sr2NodeSpec) (N : ℕ) (es' : List ℕ)
    {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) (sw : Bool) (H TUP TEND W Km Tb : ℕ) :
    Prop :=
  ∀ (μS : ℕ → ℤ) (KB KEND : ℕ) (μ2 : ℕ → ℤ), W + 8 + w ≤ KB →
      KB ≤ W + 12 + w + 4 * (TEND - TUP) →
      Sr2spKidAt μS H c (sr2soOrd_le K N es' w) sw μ2 KB KEND → μ2 KEND = 1 → KB ≤ KEND →
      KEND ≤ KB + Km →
      Meets lim P 2 (d + 1) (sr2spBatVals μ2 N c.cR (sr2spN1 c.cI c.cJ sw) (sr2spN2 c.cI c.cJ sw)
          (sr2soOrd K N es' w) KB KEND (sr2spPow2 KEND (TEND - TUP) + sr2soOrd K N es' w + 1)
          (sr2sptCaps N (K.st (es'.map (srExchRate N))) (sr2spN1 c.cI c.cJ sw)
            (sr2spN2 c.cI c.cJ sw) (sr2sptR1 c sw) (sr2sptR2 c sw)).1
          (sr2sptCaps N (K.st (es'.map (srExchRate N))) (sr2spN1 c.cI c.cJ sw)
            (sr2spN2 c.cI c.cJ sw) (sr2sptR1 c sw) (sr2sptR2 c sw)).2.1
          (sr2sptCaps N (K.st (es'.map (srExchRate N))) (sr2spN1 c.cI c.cJ sw)
            (sr2spN2 c.cI c.cJ sw) (sr2sptR1 c sw) (sr2sptR2 c sw)).2.2.1
          (sr2sptCaps N (K.st (es'.map (srExchRate N))) (sr2spN1 c.cI c.cJ sw)
            (sr2spN2 c.cI c.cJ sw) (sr2sptR1 c sw) (sr2sptR2 c sw)).2.2.2.1
          (sr2sptCaps N (K.st (es'.map (srExchRate N))) (sr2spN1 c.cI c.cJ sw)
            (sr2spN2 c.cI c.cJ sw) (sr2sptR1 c sw) (sr2sptR2 c sw)).2.2.2.2
          (sr2CP (sr2spN1 c.cI c.cJ sw) (sr2sptCaps N (K.st (es'.map (srExchRate N)))
            (sr2spN1 c.cI c.cJ sw) (sr2spN2 c.cI c.cJ sw) (sr2sptR1 c sw) (sr2sptR2 c sw)).2.1)
          (sr2CP (sr2spN2 c.cI c.cJ sw) (sr2sptCaps N (K.st (es'.map (srExchRate N)))
            (sr2spN1 c.cI c.cJ sw) (sr2spN2 c.cI c.cJ sw) (sr2sptR1 c sw) (sr2sptR2 c sw)).2.2.1)
          es') μ2 Tb
        (sr2sptBatPost (sr2spInst c.ti (sr2soOrd_le K N es' w) sw) (KEND + 1)
          (sr2spPow2 KEND (TEND - TUP) + sr2soOrd K N es' w + 1) μ2)

theorem sr2spb_cond_le {p q X : ℕ} (hp : p ≤ X) (hq : q ≤ X) (b : Bool) : cond b p q ≤ X := by
  cases b <;> assumption

theorem sr2spb_le_cond {p q X : ℕ} (hp : X ≤ p) (hq : X ≤ q) (b : Bool) : X ≤ cond b p q := by
  cases b <;> assumption

/-- The space, word and depth bounds of the batcher call. -/
theorem sr2spb_space {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {lim : Limits} {S nI nJ a b W0 W Km KEND X w0 PB dp : ℕ}
    (hnI : 0 < nI) (hR : numR ≤ X) (hI : numI ≤ X) (hJ : numJ ≤ X) (hE : csr.eOff numR ≤ X)
    (hL : csr.lOff (numR * numJ) ≤ X) (hX1 : 1 ≤ X)
    (hS : S ≤ (2 * X + 2) * (2 * X + 2)) (hnIY : nI ≤ 2 * X + 2) (hnJY : nJ ≤ 2 * X + 2)
    (haY : a ≤ 2 * X + 2) (hbY : b ≤ 2 * X + 2) (hww : w ≤ w0)
    (hW0 : W0 = sr2spPow2 KEND X + w + 1) (hK : KEND ≤ W + 12 + w0 + 4 * X + Km)
    (hspB : W + Km + 1000 * (2 ^ w0 + 1) * (2 * X + 2) ^ 4 + PB ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hdep : dp + 3 + PB ≤ lim.depth) :
    (sr2bAd csr W0 S nI nJ a b).SCR + PB ≤ lim.space ∧
    (sr2bAd csr W0 S nI nJ a b).BLV + S * b + 2 ^ (w + 1) ≤ lim.space ∧
    ((sr2bWd csr W0 S nI nJ a b + sr2bWs csr S nI nJ a b + 1 : ℕ) : ℤ) ≤ lim.word ∧
    dp + 1 + 1 < lim.depth := by
  obtain ⟨eKEY, eSRC, eDST, eCNT, eBT, eBM, eBEO, eBEI, eBED, eBP, eBLO, eBLV, ePAIRS, eSCR⟩ :=
    sr2bAd_eqs csr W0 S nI nJ a b
  have hP : sr2CP numI nI ≤ X := (sr2spb_cp_le numI nI hnI).trans hI
  have hpw : 2 ^ w ≤ 2 ^ w0 := Nat.pow_le_pow_right (by norm_num) hww
  have hwlt : w0 < 2 ^ w0 := Nat.lt_two_pow_self
  generalize hY : 2 * X + 2 = Y at *
  have hY1 : 1 ≤ Y := by omega
  have hXY : X ≤ Y := by omega
  have q1 : Y ≤ Y * Y := Nat.le_mul_of_pos_left _ hY1
  have q2 : Y * Y ≤ Y * Y * Y := Nat.le_mul_of_pos_right _ hY1
  have q3 : Y * Y * Y ≤ Y ^ 4 := by
    rw [show Y ^ 4 = Y * Y * Y * Y by ring]; exact Nat.le_mul_of_pos_right _ hY1
  have q4 : X * X ≤ Y * Y := Nat.mul_le_mul hXY hXY
  have q5 : X * X * X ≤ Y * Y * Y := Nat.mul_le_mul q4 hXY
  have m1 : numR * sr2CP numI nI ≤ X * X := Nat.mul_le_mul hR hP
  have m2 : nI * nJ ≤ Y * Y := Nat.mul_le_mul hnIY hnJY
  have m3 : S * a ≤ Y * Y * Y := Nat.mul_le_mul hS haY
  have m4 : S * nJ ≤ Y * Y * Y := Nat.mul_le_mul hS hnJY
  have m5 : S * b ≤ Y * Y * Y := Nat.mul_le_mul hS hbY
  have m6 : numR * csr.eOff numR * csr.lOff (numR * numJ) ≤ X * X * X :=
    Nat.mul_le_mul (Nat.mul_le_mul hR hE) hL
  have m7 : numR * numJ ≤ X * X := Nat.mul_le_mul hR hJ
  have m8 : csr.eOff numR * csr.lOff (numR * numJ) ≤ X * X := Nat.mul_le_mul hE hL
  have hY4 : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ hY1
  have hbig : 1000 * (2 ^ w0 + 1) * Y ^ 4 = 1000 * (2 ^ w0 * Y ^ 4) + 1000 * Y ^ 4 := by ring
  have hpwY : 2 ^ w0 ≤ 2 ^ w0 * Y ^ 4 := Nat.le_mul_of_pos_right _ hY4
  have hW0e : W0 = KEND + 1 + 5 * (X * X * X) + w + 1 := by rw [hW0]; unfold sr2spPow2; ring
  rw [hbig] at hspB
  have hn0 : 0 ≤ numI := Nat.zero_le _
  have hSCR : (sr2bAd csr W0 S nI nJ a b).SCR + 4 * 2 ^ w0 + 100 * Y ^ 4 ≤
      W + Km + 1000 * (2 ^ w0 * Y ^ 4) + 1000 * Y ^ 4 := by
    rw [eSCR, ePAIRS, eBLV, eBLO, eBP, eBED, eBEI, eBEO, eBM, eBT, eCNT, eDST, eSRC, eKEY, hW0e]
    linarith
  have hPAIRS : (sr2bAd csr W0 S nI nJ a b).BLV + S * b ≤ (sr2bAd csr W0 S nI nJ a b).SCR := by
    rw [eSCR, ePAIRS]; exact Nat.le_add_right _ _
  refine ⟨by linarith, by rw [pow_succ]; linarith, ?_, by linarith⟩
  have : sr2bWd csr W0 S nI nJ a b + sr2bWs csr S nI nJ a b + 1 ≤ lim.space := by
    unfold sr2bWd sr2bWs; linarith
  exact le_trans (by exact_mod_cast this) hsw

/-- A need under a polynomial bound fits. -/
theorem sr2spb_needOk {needk : List ℕ → Need} {sk kq : ℕ}
    (hkb : ∀ ps, (needk ps).word ≤ polyBound sk kq ps ∧ (needk ps).cells ≤ polyBound sk kq ps ∧
      (needk ps).depth ≤ polyBound sk kq ps)
    {ps : List ℕ} {lim : Limits} {fr d PB : ℕ} (hpq : polyBound sk kq ps ≤ PB)
    (hc : fr + PB ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + PB ≤ lim.depth) :
    (needk ps).Ok lim fr d := by
  obtain ⟨k1, k2, k3⟩ := hkb ps
  refine ⟨?_, by omega, hsw, by omega⟩
  have : (needk ps).word ≤ lim.space := by omega
  exact le_trans (by exact_mod_cast this) hsw

/-- **The batcher call of the pipeline.** -/
theorem sr2sp_bat {K : Sr2NodeSpec} {kk is im ib ik : ℕ} {Psp Pm Pb Pk R : Program} {N0 : ℕ}
    {steps : ℕ → List ℕ → ℕ → ℕ} {needk : List ℕ → Need} {sk kq : ℕ} {Ck : ℝ} {Kk : ℕ} {ε : ℝ}
    (hkM : ∀ R, Sr2bRateFam K N0 (Pk ++ R) ik steps needk)
    (hkb : ∀ ps, (needk ps).word ≤ polyBound sk kq ps ∧ (needk ps).cells ≤ polyBound sk kq ps ∧
      (needk ps).depth ≤ polyBound sk kq ps)
    (hkT : ∀ (N : ℕ) (es : List ℕ) (Iw : ℕ), N0 ≤ N → K.dom (es.map (srExchRate N)) →
      (steps N es Iw : ℝ) ≤
        sr2fsCost Ck Kk ε N (K.st (es.map (srExchRate N))) (K.w (es.map (srExchRate N)))
          (K.d (es.map (srExchRate N))) Iw)
    (hCk : 0 ≤ Ck)
    {lim : Limits} {dp N H TUP TEND W Km : ℕ} {es' : List ℕ} {numR numJ w nP : ℕ}
    {c : Sr2Tup numR numJ w nP} {sw : Bool} {μ : ℕ → ℤ}
    (hN0 : N0 ≤ N) (hN1 : 1 ≤ N) (hdom : K.dom (es'.map (srExchRate N)))
    (hR0 : 0 ≤ (K.st (es'.map (srExchRate N))).R)
    (hroom : Sr2KidRoom (K.st (es'.map (srExchRate N))) (K.d (es'.map (srExchRate N))))
    (hk : es'.length = kk)
    (hat : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) → Sr2TupAt μ'' H c)
    (hH : TUP ≤ H) (hH' : H + 16 ≤ TEND) (hcJ : 1 ≤ c.cJ)
    (hspB : W + Km + 1000 * (2 ^ w + 1) * (2 * (TEND - TUP) + 2) ^ 4 +
      polyBound sk kq [N, (2 * (TEND - TUP) + 2) ^ 2, 2 * (TEND - TUP) + 2, 2 * (TEND - TUP) + 2,
        2 ^ w] ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hdep : dp + 3 + polyBound sk kq [N, (2 * (TEND - TUP) + 2) ^ 2, 2 * (TEND - TUP) + 2,
      2 * (TEND - TUP) + 2, 2 ^ w] ≤ lim.depth) :
    Sr2spBatFam lim (sr2spProg kk is im ib ik Psp Pm Pb Pk ++ R) dp K N es' c sw H TUP TEND W Km
      ⌈sr2spBbat K N es' c sw kk Ck Kk ε⌉₊ := by
  classical
  intro μS KB KEND μ2 hKB1 hKB2 hkid hmask hKK hKm
  -- the tuple
  obtain ⟨csrT, -, -, -, -, -, -, -, -, -, rE, rL, rI, rV, rT⟩ := sr2sp_tup_region hat hH hH'
  obtain ⟨z1, z2, z3, z4, z5⟩ := sr2sp_tup_sizes csrT rE rL rI rV rT
  have hLVT : ∀ x < csrT.lOff (c.cR * c.cJ), 0 ≤ μ (csrT.L_VAL + x) ∧ μ (csrT.L_VAL + x) < 2 ^ w :=
    fun x hx => ⟨(rV x hx).2.2.1, (rV x hx).2.2.2⟩
  have hEt : sr2spEtot c = csrT.eOff c.cR := (sr2sp_tot_e csrT).symm
  have hLt : sr2spLtot c = csrT.lOff (c.cR * c.cJ) := (sr2sp_tot_l csrT hLVT).symm
  have hcI := sr2sp_cI_pos csrT
  have hcIJ : c.cI ≤ c.cI * c.cJ := Nat.le_mul_of_pos_right _ hcJ
  have hcJI : c.cJ ≤ c.cI * c.cJ := Nat.le_mul_of_pos_left _ hcI
  -- the kid
  obtain ⟨csr, GA, OA, GB, OB, gA, gB, eT, eEO, eEI, eED, eLO, eLV, -, -, -, -, pT1, pT2, pEO1,
    pEO2, pEI1, pEI2, pED1, pED2, pLO1, pLO2, pLV1, pLV2, -, -, -, -, -, -, -, -, hLV, -⟩ := hkid
  have hw := sr2soOrd_le K N es' w
  have hNE := sr2spb_NE_le hw csr
  have hsols := sr2spt_sols_le csrT hLVT z3 z4 hw sw
  have hNL := sr2spb_NL_le hw csr hLV
  -- sizes
  have hcIX : c.cI ≤ TEND - TUP := by omega
  have hcJX : c.cJ ≤ TEND - TUP := by omega
  have hEX : sr2spEtot c ≤ TEND - TUP := by omega
  have hLX : sr2spLtot c ≤ TEND - TUP := by omega
  have hn1X : sr2spN1 c.cI c.cJ sw ≤ TEND - TUP := sr2spb_cond_le hcJX hcIX sw
  have hn2X : sr2spN2 c.cI c.cJ sw ≤ TEND - TUP := sr2spb_cond_le hcIX hcJX sw
  have hn1p : 1 ≤ sr2spN1 c.cI c.cJ sw := sr2spb_le_cond hcJ (show 1 ≤ c.cI from hcI) sw
  have hn2p : 1 ≤ sr2spN2 c.cI c.cJ sw := sr2spb_le_cond (show 1 ≤ c.cI from hcI) hcJ sw
  have hR1X : sr2sptR1 c sw ≤ TEND - TUP := sr2spb_cond_le hLX hEX sw
  have hR2X : sr2sptR2 c sw ≤ TEND - TUP := sr2spb_cond_le hEX hLX sw
  -- thresholds
  have h1 := sr2sp_lt_pow_log (sr2spN1 c.cI c.cJ sw)
  have h2 := sr2sp_lt_pow_log (sr2spN2 c.cI c.cJ sw)
  have hA : sr2sptR1 c sw < 2 ^ (Nat.log 2 (sr2sptR1 c sw + 1) + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (sr2sp_lt_pow_log _).le
  have hB : sr2sptR2 c sw < 2 ^ (Nat.log 2 (sr2sptR2 c sw + 1) + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (sr2sp_lt_pow_log _).le
  have hSt : sr2sptR1 c sw * sr2sptR2 c sw <
      2 ^ ((Nat.log 2 (sr2sptR1 c sw + 1) + 1) + (Nat.log 2 (sr2sptR2 c sw + 1) + 1)) := by
    rw [pow_add]; exact Nat.mul_lt_mul'' hA hB
  have hS := Nat.two_pow_pos (min (sr2soDy N (K.st (es'.map (srExchRate N))).R)
    ((Nat.log 2 (sr2sptR1 c sw + 1) + 1) + (Nat.log 2 (sr2sptR2 c sw + 1) + 1)))
  have hnI := Nat.two_pow_pos (min (sr2soDy N (K.st (es'.map (srExchRate N))).A -
    sr2soDy N (K.st (es'.map (srExchRate N))).X) (Nat.log 2 (sr2spN1 c.cI c.cJ sw) + 1))
  have hnJ := Nat.two_pow_pos (min (sr2soDy N (K.st (es'.map (srExchRate N))).B -
    sr2soDy N (K.st (es'.map (srExchRate N))).G) (Nat.log 2 (sr2spN2 c.cI c.cJ sw) + 1))
  have ha := Nat.two_pow_pos (min (sr2soDy N (K.st (es'.map (srExchRate N))).A)
    (Nat.log 2 (sr2sptR1 c sw + 1) + 1))
  have hb := Nat.two_pow_pos (min (sr2soDy N (K.st (es'.map (srExchRate N))).B)
    (Nat.log 2 (sr2sptR2 c sw + 1) + 1))
  -- the time
  have htime := sr2spb_time (kk := kk) hkT hCk hN0 hN1 hdom hR0 hroom csr hLV rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl h1 h2 hA hB hSt hS hnI hnJ ha hb (sr2maMemMask μ2 KEND 0 0)
  -- the child family
  have hfam : Sr2bRateFam K N0 (sr2spProg kk is im ib ik Psp Pm Pb Pk ++ R)
      (ik + sr2spOff Psp Pm Pb Pk 3) steps needk := by
    intro lim' dp' N' es'' nR nI'' nJ'' w'' inst' m' a1 a2 a3 a4 a5 a6 a7 a8 a9 μ' csr' g1 g2 g3 g4
      g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21
    exact sr2sp_link_meets 3 (by norm_num) (hkM [] lim' dp' N' es'' nR nI'' nJ'' w'' inst' m' a1 a2
      a3 a4 a5 a6 a7 a8 a9 μ' csr' g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18
      g19 g20 g21) R
  -- the mask is all true
  have hmall : srListSolsMasked (sr2spInst c.ti hw sw) (sr2maMemMask μ2 KEND 0 0) =
      srListSols (sr2spInst c.ti hw sw) := by
    unfold srListSolsMasked
    refine Finset.filter_true_of_mem fun s _ => ?_
    simp [sr2maMemMask, hmask]
  -- the size facts of the kid call
  have hSR := (sr2sp_pow_min_le (sr2soDy N (K.st (es'.map (srExchRate N))).R)
    ((Nat.log 2 (sr2sptR1 c sw + 1) + 1) + (Nat.log 2 (sr2sptR2 c sw + 1) + 1))).trans
    (Nat.le_mul_of_pos_left (srExpSizeExact N (K.st (es'.map (srExchRate N))).R)
      (show 0 < 4 by norm_num))
  have hSI := (sr2sp_pow_min_le (sr2soDy N (K.st (es'.map (srExchRate N))).A -
    sr2soDy N (K.st (es'.map (srExchRate N))).X) (Nat.log 2 (sr2spN1 c.cI c.cJ sw) + 1)).trans
    (sr2sp_nameCap_le N (K.st (es'.map (srExchRate N))).A (K.st (es'.map (srExchRate N))).X)
  have hSJ := (sr2sp_pow_min_le (sr2soDy N (K.st (es'.map (srExchRate N))).B -
    sr2soDy N (K.st (es'.map (srExchRate N))).G) (Nat.log 2 (sr2spN2 c.cI c.cJ sw) + 1)).trans
    (sr2sp_nameCap_le N (K.st (es'.map (srExchRate N))).B (K.st (es'.map (srExchRate N))).G)
  have hSA := (sr2sp_pow_min_le (sr2soDy N (K.st (es'.map (srExchRate N))).A)
    (Nat.log 2 (sr2sptR1 c sw + 1) + 1)).trans
    (Nat.le_mul_of_pos_left (srExpSizeExact N (K.st (es'.map (srExchRate N))).A)
      (show 0 < 4 by norm_num))
  have hSB := (sr2sp_pow_min_le (sr2soDy N (K.st (es'.map (srExchRate N))).B)
    (Nat.log 2 (sr2sptR2 c sw + 1) + 1)).trans
    (Nat.le_mul_of_pos_left (srExpSizeExact N (K.st (es'.map (srExchRate N))).B)
      (show 0 < 4 by norm_num))
  -- cap bounds
  have hS'Y := (sr2spb_capS_le (sr2soDy N (K.st (es'.map (srExchRate N))).R) (sr2sptR1 c sw)
    (sr2sptR2 c sw)).trans (Nat.mul_le_mul (show 2 * (sr2sptR1 c sw + 1) ≤ 2 * (TEND - TUP) + 2 by
      omega) (show 2 * (sr2sptR2 c sw + 1) ≤ 2 * (TEND - TUP) + 2 by omega))
  have hnIY := (sr2spb_cap_le (sr2soDy N (K.st (es'.map (srExchRate N))).A -
    sr2soDy N (K.st (es'.map (srExchRate N))).X) _ hn1p).trans
    (show 2 * sr2spN1 c.cI c.cJ sw ≤ 2 * (TEND - TUP) + 2 by omega)
  have hnJY := (sr2spb_cap_le (sr2soDy N (K.st (es'.map (srExchRate N))).B -
    sr2soDy N (K.st (es'.map (srExchRate N))).G) _ hn2p).trans
    (show 2 * sr2spN2 c.cI c.cJ sw ≤ 2 * (TEND - TUP) + 2 by omega)
  have haY := (sr2spb_cap_le (sr2soDy N (K.st (es'.map (srExchRate N))).A) (sr2sptR1 c sw + 1)
    (by omega)).trans (show 2 * (sr2sptR1 c sw + 1) ≤ 2 * (TEND - TUP) + 2 by omega)
  have hbY := (sr2spb_cap_le (sr2soDy N (K.st (es'.map (srExchRate N))).B) (sr2sptR2 c sw + 1)
    (by omega)).trans (show 2 * (sr2sptR2 c sw + 1) ≤ 2 * (TEND - TUP) + 2 by omega)
  have hP' := (sr2spb_cp_le (sr2spN1 c.cI c.cJ sw) _ hnI).trans hn1X
  have hpw : 2 ^ sr2soOrd K N es' w ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hX1 : 1 ≤ TEND - TUP := by omega
  have hX3 : (TEND - TUP) * (TEND - TUP) ≤ (TEND - TUP) * (TEND - TUP) * (TEND - TUP) :=
    Nat.le_mul_of_pos_right _ hX1
  have e3 : 5 * (TEND - TUP) * (TEND - TUP) * (TEND - TUP) =
      5 * ((TEND - TUP) * (TEND - TUP) * (TEND - TUP)) := by ring
  obtain ⟨hcells, hspace, hW, hd⟩ := sr2spb_space csr (W0 := sr2spPow2 KEND (TEND - TUP) +
    sr2soOrd K N es' w + 1) hnI (by omega) hn1X hn2X (hNE.trans hR1X) (hNL.trans hR2X) hX1 hS'Y
    hnIY hnJY haY hbY hw rfl (by omega) hspB hsw hdep
  have hIn : ∀ y, Sr2bInCell csr KEND 0 0 y →
      y < sr2spPow2 KEND (TEND - TUP) + sr2soOrd K N es' w + 1 ∧ (y < KEND + 1 ∨
      KEND + 1 + 5 * (srListSolsMasked (sr2spInst c.ti hw sw) (sr2maMemMask μ2 KEND 0 0)).card ≤
        y) := by
    intro y hy
    have : y ≤ KEND := by
      rcases hy with h | h | h | h | h | h | ⟨i, -, j, -, rfl⟩ <;> omega
    exact ⟨by unfold sr2spPow2; omega, Or.inl (by omega)⟩
  have hOut : KEND + 1 + 5 * (srListSolsMasked (sr2spInst c.ti hw sw)
      (sr2maMemMask μ2 KEND 0 0)).card ≤ sr2spPow2 KEND (TEND - TUP) + sr2soOrd K N es' w + 1 := by
    rw [hmall]; unfold sr2spPow2; omega
  have hdrv := sr2bDrv_meets csr (lim := lim) (dp := dp + 1)
    (sr2spIx (ik + sr2spOff Psp Pm Pb Pk 3))
    (sr2sp_prog_bat (kk := kk) (is := is) (im := im) (ib := ib) R) hS hnI hnJ ha hb hLV N es' hk
    KEND 0 0 (KEND + 1) (sr2spPow2 KEND (TEND - TUP) + sr2soOrd K N es' w + 1) _
    (sr2bChildOK_of_rate csr hfam hS hnI hnJ ha hb (sr2maMemMask μ2 KEND 0 0) N es'
      (sr2spPow2 KEND (TEND - TUP) + sr2soOrd K N es' w + 1) hN0 hdom
      hSR hSI hSJ hSA hSB (sr2sp_ord_le K N es' w)
      (sr2spb_needOk hkb (sr2spb_pb5 le_rfl (hS'Y.trans_eq (sq _).symm) hnIY hnJY hpw) hcells hsw
        (by omega)) hspace)
    hIn hOut (by omega) hsw hW hd
  rw [← eT, ← eEO, ← eEI, ← eED, ← eLO, ← eLV, Nat.cast_zero] at hdrv
  refine Meets.mono hdrv ?_ ?_
  · exact Nat.cast_le.mp (htime.trans (Nat.le_ceil _))
  · rintro r μ3 ⟨l, hnd, hset, hr, hseg, hfr⟩
    refine ⟨l, hnd, fun x => ?_, hr, hseg, hfr⟩
    rw [← List.mem_toFinset, hset, hmall]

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
# Per-kid pipeline: the theorem (`ModSr2StepCorrPipe`)

`sr2so_pipe_rate_done : type_of% @sr2so_pipe_rate`. The program is `sr2spProg` (front, then the
spec, merge, back and kid programs). Procedure `0` is `sr2spTop`: with `cJ = 0` it returns `0` at
once (`sr2sp_top_early`), otherwise `sr2sp_top_ends` with the spec, merge and back calls from
`sr2sp_link_meets 0/1/2` and the batcher from `sr2sp_bat`. The time is assembled by
`sr2sp_time_abs`.
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch.Modular.SharedRows

open Light

local macro "sr2sp_cost" : tactic => `(tactic| (simp only [Expr.cost, Cond.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega))

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- **The early return** (`cJ = 0`). -/
theorem sr2sp_top_early {K : Sr2NodeSpec} {kk iS iM iB : ℕ}
    {N w H TUP TEND OUT ESP W : ℕ} {sw : Bool} {es' : List ℕ} {numR numJ nP : ℕ}
    {c : Sr2Tup numR numJ w nP} {μ : ℕ → ℤ}
    (hat : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) → Sr2TupAt μ'' H c)
    (hH : TUP ≤ H) (hH' : H + 16 ≤ TEND) (hcJ0 : c.cJ = 0) (hsp : TEND ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d (sr2spTop kk iS iM iB)
      ⟨frame [(N : ℤ), ((2 ^ w : ℕ) : ℤ), (H : ℤ), (TUP : ℤ), (TEND : ℤ), (OUT : ℤ),
        (if sw then 1 else 0), (ESP : ℤ), (W : ℤ)], μ⟩ 100
      (fun σ => sr2soRecsPost μ H c.cR c.cJ (sr2soOrd K N es' w) OUT (σ.loc 0) σ.mem) := by
  obtain ⟨csr, m1, m2, m3, -⟩ := sr2sp_tup_region hat hH hH'
  have hcI := sr2sp_cI_pos csr
  set F := frame [(N : ℤ), ((2 ^ w : ℕ) : ℤ), (H : ℤ), (TUP : ℤ), (TEND : ℤ), (OUT : ℤ),
    (if sw then 1 else 0), (ESP : ℤ), (W : ℤ)] with hF
  have f2 : F 2 = H := rfl
  unfold sr2spTop
  have q2 : ((H : ℤ) + 2).toNat = H + 2 := by omega
  have q3 : ((H : ℤ) + 3).toNat = H + 3 := by omega
  refine Ends.setThen ?_ (by
    simp only [Expr.Safe, Expr.val, Op.eval, f2, Limits.Addr, abs_le]; push_cast
    refine ⟨⟨trivial, by omega, by omega, by omega⟩, by omega, by omega⟩) (by sr2sp_cost)
  have e9 : Expr.val ⟨F, μ⟩ (M (v 2 +' k 2)) = c.cI := by
    simp only [Expr.val, Op.eval, f2]; push_cast; rw [q2, m2]
  rw [e9]
  refine Ends.setThen ?_ (by
    simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, f2, Limits.Addr, abs_le]
    push_cast
    refine ⟨⟨trivial, by omega, by omega, by omega⟩, by omega, by omega⟩) (by sr2sp_cost)
  have e10 : Expr.val ⟨Function.update F 9 (c.cI : ℤ), μ⟩ (M (v 2 +' k 3)) = c.cJ := by
    simp only [Expr.val, Op.eval, Function.update_apply, f2]; push_cast; rw [q3, m3]
  rw [e10]
  set L0 := Function.update (Function.update F 9 (c.cI : ℤ)) 10 (c.cJ : ℤ) with hL0
  have l9 : L0 9 = c.cI := by simp [hL0]
  have l10 : L0 10 = c.cJ := by simp [hL0]
  have h1w : (1 : ℤ) ≤ lim.word := by omega
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) ⟨trivial, by simp [Expr.Safe]; omega⟩
    (by sr2sp_cost)
  · exfalso; simp [Cond.Holds, Expr.val, l9] at hc; omega
  refine Ends.iteLast (fun hc' => ?_) (fun hc' => ?_) ⟨trivial, by simp [Expr.Safe]; omega⟩
    (by sr2sp_cost)
  · refine Ends.setLast ?_ (by simp [Expr.Safe]; omega) (by sr2sp_cost)
    simpa [Expr.val] using sr2sp_early_post hcJ0 μ H (sr2soOrd K N es' w) OUT
  · exfalso; simp [Cond.Holds, Expr.val, l10] at hc'; omega

end

/-- Room for the scalars and tables inside `1000 (M+1)(2X+2)^4`. -/
theorem sr2sp_big (X w : ℕ) :
    2 * w + 4 * X + 5 * X * X * X + 4 * 2 ^ w + 40 ≤ 1000 * (2 ^ w + 1) * (2 * X + 2) ^ 4 ∧
      2 ^ (w + 1) * (2 * X + 2) ^ 4 ≤ 1000 * (2 ^ w + 1) * (2 * X + 2) ^ 4 := by
  set Y := (2 * X + 2) ^ 4 with hY
  have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ (by omega)
  have hXY : X * X * X ≤ Y := by
    calc X * X * X ≤ (2 * X + 2) * (2 * X + 2) * (2 * X + 2) * 1 := by
          rw [mul_one]; gcongr <;> omega
      _ ≤ (2 * X + 2) * (2 * X + 2) * (2 * X + 2) * (2 * X + 2) := by gcongr; omega
      _ = Y := by rw [hY]; ring
  have h2 : 2 * X + 2 ≤ Y := by
    calc 2 * X + 2 = (2 * X + 2) * 1 := by ring
      _ ≤ (2 * X + 2) * (2 * X + 2) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
      _ = Y := by rw [hY]; ring
  have hw : w < 2 ^ w := Nat.lt_two_pow_self
  have e2 : 2 ^ (w + 1) * Y = 2 * (2 ^ w * Y) := by rw [pow_succ]; ring
  have e3 : 5 * X * X * X = 5 * (X * X * X) := by ring
  rw [e2, e3]
  generalize 2 ^ w = M at hw ⊢
  have hMY : M ≤ M * Y := Nat.le_mul_of_pos_right _ hY1
  have e : 1000 * (M + 1) * Y = 1000 * (M * Y) + 1000 * Y := by ring
  rw [e]
  constructor <;> omega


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
# Hub planner core, stage C decoder: the nonempty table (`ModSr2Hub2PlanQCoreCDecNe`)

Prefix `sr2h2qccd`. `sr2h2qccdNeBody` (args `L_OFF, L_VAL, n², 2^w, NE`, cells `NE[0, n²)`
already `0`): `NE[idx] := 1` iff the root `L` slice `idx` holds an in-range entry
(`0 ≤ x < 2^w`), i.e. iff `L v j` is nonempty (`sr2h2qccd_ne_meets`). A variant of the planner's
donor table `sr2h2qDonBody` (ModSr2Hub2PlanQBodyDon) whose output is readable by the expression
language (`ld` reads `toNat`, so a `−1` would be indistinguishable from a key `0`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The nonempty table** (args `L_OFF, L_VAL, n², 2^w, NE`). -/
def sr2h2qccdNeBody : Stmt :=
  .for 5 (v 2)
    (.set 6 (M (v 0 +' v 5)) ;; .set 7 (M (v 0 +' v 5 +' k 1)) ;;
     .while (v 6 <' v 7)
       (.set 8 (M (v 1 +' v 6)) ;;
        .ite (v 8 <' k 0) .skip (.ite (v 8 <' v 3) (.store (v 4 +' v 5) (k 1)) .skip) ;;
        .set 6 (v 6 +' k 1)))

/-- Time of the nonempty table. -/
def sr2h2qccdNeT (n nL : ℕ) : ℕ := 60 * (n * n) + 40 * nL + 20

/-- An in-range key word. -/
def sr2h2qccdInR (w : ℕ) (x : ℤ) : Prop := 0 ≤ x ∧ x < ((2 ^ w : ℕ) : ℤ)

section Ne

variable {n w : ℕ} {inst : SrListInst n n n w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)

/-- The sum of the slice lengths. -/
theorem sr2h2qccd_lOff_tel : ∀ m ≤ n * n,
    ∑ j ∈ Finset.range m, (csr.lOff (j + 1) - csr.lOff j) = csr.lOff m := by
  intro m
  induction m with
  | zero => intro _; simp [csr.hlOff_zero]
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ, ih (by omega)]
    have := csr.lOff_mono_le (show m ≤ m + 1 by omega) hm
    omega

/-- The flag `c` of slice `i` after its positions below `P`. -/
def sr2h2qccdOK (i P : ℕ) (c : ℤ) : Prop :=
  (c = 0 ∧ ∀ p, csr.lOff i ≤ p → p < P → ¬ sr2h2qccdInR w (μ0 (csr.L_VAL + p))) ∨
  (c = 1 ∧ ∃ p, csr.lOff i ≤ p ∧ p < P ∧ sr2h2qccdInR w (μ0 (csr.L_VAL + p)))

/-- The invariant after the slices below `i`. -/
def sr2h2qccdInv (NE i : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ a, (a < NE ∨ NE + i ≤ a) → μ' a = μ0 a) ∧
  ∀ i' < i, sr2h2qccdOK csr i' (csr.lOff (i' + 1)) (μ' (NE + i'))

theorem sr2h2qccd_ok_start {i : ℕ} : sr2h2qccdOK csr i (csr.lOff i) 0 :=
  Or.inl ⟨rfl, fun _ h1 h2 => absurd h2 (not_lt.2 h1)⟩

theorem sr2h2qccd_ok_skip {i P : ℕ} {c : ℤ} (h : sr2h2qccdOK csr i P c)
    (hx : ¬ sr2h2qccdInR w (μ0 (csr.L_VAL + P))) : sr2h2qccdOK csr i (P + 1) c := by
  rcases h with ⟨hc, hno⟩ | ⟨hc, p, h1, h2, h3⟩
  · refine Or.inl ⟨hc, fun p h1 h2 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | rfl
    · exact hno p h1 h
    · exact hx
  · exact Or.inr ⟨hc, p, h1, by omega, h3⟩

theorem sr2h2qccd_ok_hit {i P : ℕ} (hP : csr.lOff i ≤ P)
    (hx : sr2h2qccdInR w (μ0 (csr.L_VAL + P))) : sr2h2qccdOK csr i (P + 1) 1 :=
  Or.inr ⟨rfl, P, hP, Nat.lt_succ_self P, hx⟩

/-- The flag of a finished slice is the nonemptiness of `L v j`. -/
theorem sr2h2qccd_ok_done (v j : Fin n) {c : ℤ}
    (h : sr2h2qccdOK csr (v.val * n + j.val) (csr.lOff (v.val * n + j.val + 1)) c) :
    c = if (inst.L v j).Nonempty then 1 else 0 := by
  rcases h with ⟨rfl, hno⟩ | ⟨rfl, p, h1, h2, ⟨hx0, hx1⟩⟩
  · have hE : ¬ (inst.L v j).Nonempty := by
      rintro ⟨l, hl⟩
      obtain ⟨p, h1, h2, h3⟩ := (csr.hl_mem_iff v j l).1 hl
      have := ZMod.val_lt l
      exact hno p h1 h2 ⟨by rw [h3]; positivity, by rw [h3]; exact_mod_cast this⟩
    rw [if_neg hE]
  · have hxlt : (μ0 (csr.L_VAL + p)).toNat < 2 ^ w := by omega
    have hval : (((μ0 (csr.L_VAL + p)).toNat : ℕ) : ZMod (2 ^ w)).val =
        (μ0 (csr.L_VAL + p)).toNat := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxlt]
    have hl : (((μ0 (csr.L_VAL + p)).toNat : ℕ) : ZMod (2 ^ w)) ∈ inst.L v j := by
      rw [csr.hl_mem_iff]
      refine ⟨p, h1, h2, ?_⟩
      rw [hval]; omega
    rw [if_pos ⟨_, hl⟩]

theorem sr2h2qccd_inv_step {NE i : ℕ} {μ' μ'' : ℕ → ℤ} (hI : sr2h2qccdInv csr NE i μ')
    (hfr : ∀ a, a ≠ NE + i → μ'' a = μ' a)
    (hok : sr2h2qccdOK csr i (csr.lOff (i + 1)) (μ'' (NE + i))) :
    sr2h2qccdInv csr NE (i + 1) μ'' := by
  obtain ⟨h1, h2⟩ := hI
  refine ⟨fun a ha => by rw [hfr a (by omega)]; exact h1 a (by omega), fun i' hi' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | rfl
  · rw [hfr _ (by omega)]; exact h2 i' h
  · exact hok

/-- **The nonempty table.** -/
theorem sr2h2qccd_ne_meets {lim : Limits} {P : Program} {pI d : ℕ}
    (hp : P[pI]? = some sr2h2qccdNeBody) {NE : ℕ}
    (hl1 : csr.L_OFF + n * n + 1 ≤ NE) (hl2 : csr.L_VAL + csr.lOff (n * n) ≤ NE)
    (hsp : NE + n * n ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (h2w : ((2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hinit : ∀ a < n * n, μ0 (NE + a) = 0) :
    Meets lim P pI d [(csr.L_OFF : ℤ), (csr.L_VAL : ℤ), ((n * n : ℕ) : ℤ), ((2 ^ w : ℕ) : ℤ),
      (NE : ℤ)] μ0 (sr2h2qccdNeT n (csr.lOff (n * n))) fun _ μ' =>
        (∀ a, (a < NE ∨ NE + n * n ≤ a) → μ' a = μ0 a) ∧
        ∀ v j : Fin n, μ' (NE + v.val * n + j.val) = if (inst.L v j).Nonempty then 1 else 0 := by
  refine Meets.of_body hp ?_
  have hnw : ((n * n : ℕ) : ℤ) ≤ lim.word := by omega
  have hstart : sr2h2qccdInv csr NE 0 μ0 :=
    ⟨fun _ _ => rfl, fun i' h => absurd h (Nat.not_lt_zero _)⟩
  refine sr2h2q_forShapeVar (β := ℤ × ℤ × ℤ)
    (fun i s μ' => ⟨frame [(csr.L_OFF : ℤ), (csr.L_VAL : ℤ), ((n * n : ℕ) : ℤ),
      ((2 ^ w : ℕ) : ℤ), (NE : ℤ), (i : ℤ), s.1, s.2.1, s.2.2], μ'⟩)
    (fun i μ' => sr2h2qccdInv csr NE i μ') (n * n)
    (fun i => 40 * (csr.lOff (i + 1) - csr.lOff i) + 50) (0, 0, 0) hstart ?_ ?_ ?_ ?_ ?_ ?_
    hnw ?_
  · intro i s μ' hi hI
    have hrd : ∀ a, a < NE → μ' a = μ0 a := fun a ha => hI.1 a (Or.inl ha)
    have hlo := csr.hlOff_mem i hi.le
    have hhi := csr.hlOff_mem (i + 1) hi
    have hlo' : μ' (csr.L_OFF + i) = (csr.lOff i : ℤ) := by rw [hrd _ (by omega)]; exact hlo
    have hhi' : μ' (csr.L_OFF + i + 1) = (csr.lOff (i + 1) : ℤ) := by
      rw [hrd _ (by omega)]; exact hhi
    have hmono := csr.lOff_mono_le (show i ≤ i + 1 by omega) hi
    have hlen := csr.lOff_mono_le (show i + 1 ≤ n * n by omega) le_rfl
    have hD0 : μ' (NE + i) = 0 := by
      rw [hI.1 _ (Or.inr le_rfl)]; exact hinit i hi
    light_set ((csr.lOff i : ℕ) : ℤ) using hlo'
    light_set ((csr.lOff (i + 1) : ℕ) : ℤ) using hhi', sr2h2q_toNat_add1
    refine Ends.whileConst (fun jj σ => ∃ (x : ℤ) (μ'' : ℕ → ℤ), σ = ⟨frame [(csr.L_OFF : ℤ),
        (csr.L_VAL : ℤ), ((n * n : ℕ) : ℤ), ((2 ^ w : ℕ) : ℤ), (NE : ℤ), (i : ℤ),
        ((csr.lOff i + jj : ℕ) : ℤ), ((csr.lOff (i + 1) : ℕ) : ℤ), x], μ''⟩ ∧
        (∀ a, a ≠ NE + i → μ'' a = μ' a) ∧
        sr2h2qccdOK csr i (csr.lOff i + jj) (μ'' (NE + i)))
      (csr.lOff (i + 1) - csr.lOff i) 36
      ⟨s.2.2, μ', by simp, fun _ _ => rfl, by rw [hD0, add_zero]; exact sr2h2qccd_ok_start csr⟩
      ?_ ?_ ?_
    · rintro jj _ hj ⟨x, μ'', rfl, hfr, hok⟩
      have hqlt : csr.lOff i + jj < csr.lOff (i + 1) := by omega
      obtain ⟨q, hqdef⟩ : ∃ q, csr.lOff i + jj = q := ⟨_, rfl⟩
      rw [hqdef] at hqlt hok ⊢
      have hX : μ'' (csr.L_VAL + q) = μ0 (csr.L_VAL + q) := by
        rw [hfr _ (by omega)]; exact hrd _ (by omega)
      refine ⟨⟨trivial, trivial⟩, by simp; omega, ?_⟩
      light_set (μ0 (csr.L_VAL + q)) using hX
      light_if h1 h2 : μ0 (csr.L_VAL + q) < 0
      · light_set ((q + 1 : ℕ) : ℤ)
        refine ⟨μ0 (csr.L_VAL + q), μ'', ?_, hfr, ?_⟩
        · simp only [setLocal]
          rw [show csr.lOff i + (jj + 1) = q + 1 by omega]
        · rw [show csr.lOff i + (jj + 1) = q + 1 by omega]
          exact sr2h2qccd_ok_skip csr hok fun h => by have := h.1; omega
      · light_if h3 h4 : μ0 (csr.L_VAL + q) < ((2 ^ w : ℕ) : ℤ)
        · light_store (NE + i) (1 : ℤ)
          light_set ((q + 1 : ℕ) : ℤ)
          refine ⟨μ0 (csr.L_VAL + q), Function.update μ'' (NE + i) 1, ?_, fun a ha => ?_, ?_⟩
          · simp only [setLocal]
            rw [show csr.lOff i + (jj + 1) = q + 1 by omega]
          · rw [Function.update_of_ne ha]; exact hfr a ha
          · rw [show csr.lOff i + (jj + 1) = q + 1 by omega, Function.update_self]
            exact sr2h2qccd_ok_hit csr (by omega) ⟨by omega, h3⟩
        · light_set ((q + 1 : ℕ) : ℤ)
          refine ⟨μ0 (csr.L_VAL + q), μ'', ?_, hfr, ?_⟩
          · simp only [setLocal]
            rw [show csr.lOff i + (jj + 1) = q + 1 by omega]
          · rw [show csr.lOff i + (jj + 1) = q + 1 by omega]
            exact sr2h2qccd_ok_skip csr hok fun h => by have := h.2; omega
    · rintro _ ⟨x, μ'', rfl, hfr, hok⟩
      refine ⟨⟨trivial, trivial⟩, by simp; omega, ?_⟩
      refine ⟨(((csr.lOff i + (csr.lOff (i + 1) - csr.lOff i) : ℕ) : ℤ),
        ((csr.lOff (i + 1) : ℕ) : ℤ), x), μ'', rfl, ?_⟩
      rw [show csr.lOff i + (csr.lOff (i + 1) - csr.lOff i) = csr.lOff (i + 1) by omega]
        at hok
      exact sr2h2qccd_inv_step csr hI hfr hok
    · simp only [Cond.cost, Expr.cost]
      omega
  · intro s μ' hI
    refine ⟨fun a ha => hI.1 a ha, fun v j => ?_⟩
    have hvj : v.val * n + j.val < n * n := by
      have := Nat.mul_le_mul_right n v.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
    rw [show NE + v.val * n + j.val = NE + (v.val * n + j.val) by omega]
    exact sr2h2qccd_ok_done csr v j (hI.2 _ hvj)
  · rw [update_frame_setLocal]
    simp only [setLocal]
    rw [← sr2h2q_frame_pad, ← sr2h2q_frame_pad, ← sr2h2q_frame_pad]
    rfl
  · intro j s μ' hj _
    simp
  · intro j s μ'; simp
  · intro j s μ'; simp [update_frame_setLocal]
  · simp only [Expr.cost, sr2h2qccdNeT]
    have h1 : ∑ j ∈ Finset.range (n * n), (1 + (40 * (csr.lOff (j + 1) - csr.lOff j) + 50) + 7) =
        40 * csr.lOff (n * n) + 58 * (n * n) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, sr2h2qccd_lOff_tel csr _ le_rfl]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    rw [h1]
    omega

end Ne

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage C decoder: functionality of the root frame (`ModSr2Hub2PlanQCoreCDecFn`)

Prefix `sr2h2qccd`. A copy of section `Func` of `ModSr2Hub2PlanQCoreCMath` (`sr2h2qccm_func`,
`sr2h2qccm_dec_ok`), so that the decoder files do not depend on the unstable hRP/hMP parts of
CMath. `sr2h2qccd_dec_ok`: the canonical decoder decodes every enabled donor.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Func

/-- `func` of a mixed frame from the address-level decoding (the `func` part of `sr2lnkf_ok`). -/
theorem sr2h2qccd_lnkf_func {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {ent : List IncFactor × ℕ} {t : ℕ}
    (A : Sr2lnkfAddr ent t numR numJ nP) (φs : ℕ → ℕ → ℕ → ℕ → ℤ)
    (hfunc : ∀ (v₁ v₂ : Fin numR) (j₁ j₂ : Fin numJ), (inst.L v₁ j₁).Nonempty →
      (inst.L v₂ j₂).Nonempty → A.outer (v₁, π j₁) = A.outer (v₂, π j₂) →
      A.mpre v₁ j₁ = A.mpre v₂ j₂ →
      (∀ s < t, ∀ g < (sr2lnkfUs ent).length, A.abu v₁ j₁ s g = A.abu v₂ j₂ s g) → j₁ = j₂)
    (v₁ v₂ : Fin numR) (j₁ j₂ : Fin numJ) (h₁ : (inst.L v₁ j₁).Nonempty)
    (h₂ : (inst.L v₂ j₂).Nonempty)
    (hb : ((sr2lnkfFrame A φs).bin (v₁, π j₁)).val / (sr2lnkfFrame A φs).dims.ACU ^
        (sr2lnkfFrame A φs).t =
      ((sr2lnkfFrame A φs).bin (v₂, π j₂)).val / (sr2lnkfFrame A φs).dims.ACU ^
        (sr2lnkfFrame A φs).t)
    (hm : (sr2lnkfFrame A φs).mid v₁ j₁ = (sr2lnkfFrame A φs).mid v₂ j₂) : j₁ = j₂ := by
  obtain ⟨hA, hB, -⟩ := sr2lnkf_prods ent
  obtain ⟨-, -, -, -, pB, -⟩ := sr2lnkf_mixDims_pos ent.2 ent.1
  have hdims := sr2lnkf_dims A φs
  have pB' : 0 < (sr2lnkfB ent).prod := hB ▸ pB
  have hb' : A.binN (v₁, π j₁) / (sr2lnkfA ent).prod ^ t =
      A.binN (v₂, π j₂) / (sr2lnkfA ent).prod ^ t := by
    have := hb; rw [hdims, ← hA] at this; exact this
  simp only [Sr2lnkfAddr.binN, sr2lnkf_enc_div (A.acu_ok _)] at hb'
  have hm' : A.midN v₁ j₁ = A.midN v₂ j₂ := congrArg Fin.val hm
  obtain ⟨hpre, hdig⟩ := sr2lnkf_enc_inj pB' (A.abu_ok v₁ j₁) (A.abu_ok v₂ j₂) hm'
  exact hfunc v₁ v₂ j₁ j₂ h₁ h₂ hb' hpre fun s hs g hg =>
    hdig s hs g (by rw [sr2lnkf_lenB]; exact hg)

/-- `func` of an affine frame from `hloc` and `hpts` alone. -/
theorem sr2h2qccd_lakf_func {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {ent : List IncFactor × ℕ} {t : ℕ} {loc : Sr2lakLoc}
    {D : Sr2lakPts numR numJ nP} (hloc : Sr2lakLocOK ent loc) (hD : Sr2lakPtsOK inst π ent t loc D)
    (v₁ v₂ : Fin numR) (j₁ j₂ : Fin numJ) (h₁ : (inst.L v₁ j₁).Nonempty)
    (h₂ : (inst.L v₂ j₂).Nonempty)
    (hb : ((sr2lakfFrame ent t loc D π).bin (v₁, π j₁)).val /
        (sr2lakfFrame ent t loc D π).dims.ACU ^ (sr2lakfFrame ent t loc D π).t =
      ((sr2lakfFrame ent t loc D π).bin (v₂, π j₂)).val /
        (sr2lakfFrame ent t loc D π).dims.ACU ^ (sr2lakfFrame ent t loc D π).t)
    (hm : (sr2lakfFrame ent t loc D π).mid v₁ j₁ = (sr2lakfFrame ent t loc D π).mid v₂ j₂) :
    j₁ = j₂ := by
  refine sr2h2qccd_lnkf_func (inst := inst) (sr2lakfAddr ent t loc D π) loc.tabs ?_ v₁ v₂ j₁ j₂
    h₁ h₂ hb hm
  intro v₁ v₂ j₁ j₂ h₁ h₂ ho hm habu
  refine hD.dec v₁ v₂ j₁ j₂ h₁ h₂ ho hm fun s hs g hg => ?_
  exact sr2lakf_key_of_abu hloc hg (fun c hc => (hD.inc v₁ j₁ h₁ s hs g hg c hc).2.1)
    (fun c hc => (hD.inc v₂ j₂ h₂ s hs g hg c hc).2.1) (habu s hs g hg)

variable {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A}

/-- **The root frame is functional** at every digit vector (sub-pools with `A.OK`). -/
theorem sr2h2qccd_func (hM : 10 ^ 98 ≤ M) {p : ℕ → Fin nPools} (hAok : A.OK p)
    (v₁ v₂ j₁ j₂ : Fin E.x.n) (h₁ : ((rootInstOfListInst E.x E.w).L v₁ j₁).Nonempty)
    (h₂ : ((rootInstOfListInst E.x E.w).L v₂ j₂).Nonempty)
    (hb : ((sr2h2qccF M A φ).bin (v₁, A.sub j₁)).val /
        (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t =
      ((sr2h2qccF M A φ).bin (v₂, A.sub j₂)).val /
        (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t)
    (hm : (sr2h2qccF M A φ).mid v₁ j₁ = (sr2h2qccF M A φ).mid v₂ j₂) : j₁ = j₂ :=
  sr2h2qccd_lakf_func (inst := rootInstOfListInst E.x E.w)
    (sr2lag_locOK (sr2hrp_layOK hM E.x.n) (φ : Sr2lakDig (sr2hrdLay M E.x.n)))
    (sr2hrd_ptsOK (sr2hrtRecC_done M hM) A.hn hAok.hsubdec hAok.hrk
      (φ : Sr2lakDig (sr2hrdLay M E.x.n))) v₁ v₂ j₁ j₂ h₁ h₂ hb hm

/-- **The canonical decoder decodes every enabled donor** (no size clauses needed). -/
theorem sr2h2qccd_dec_ok (hM : 10 ^ 98 ≤ M) {p : ℕ → Fin nPools} (hAok : A.OK p)
    (v j : Fin E.x.n) (hne : ((rootInstOfListInst E.x E.w).L v j).Nonempty) :
    sr2h2qccDec M A φ (((sr2h2qccF M A φ).bin (v, A.sub j)).val /
      (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t) ((sr2h2qccF M A φ).mid v j) = j := by
  classical
  have hP : ∃ v' : Fin E.x.n, ∃ j' : Fin E.x.n,
      ((rootInstOfListInst E.x E.w).L v' j').Nonempty ∧
      ((sr2h2qccF M A φ).bin (v', A.sub j')).val /
        (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t =
        ((sr2h2qccF M A φ).bin (v, A.sub j)).val /
          (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t ∧
      (sr2h2qccF M A φ).mid v' j' = (sr2h2qccF M A φ).mid v j := ⟨v, j, hne, rfl, rfl⟩
  unfold sr2h2qccDec
  rw [dite_cond_eq_true (eq_true hP)]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (Classical.choose_spec hP)
  exact sr2h2qccd_func hM hAok _ _ _ _ h1 hne h2 h3

end Func

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage C decoder: the scattered table decodes (`ModSr2Hub2PlanQCoreCDecOk`)

Prefix `sr2h2qccd`. Pure math. The scatter (`sr2lake3Sc`, rounds `i < N = n²`, value `N − i`)
with addresses `sr2h2qccdAdr` (`K0 = nOut·nMid` for an empty `L v j`, else
`(bin / ACU^t)·nMid + mid`, where `i = v·n + j`), followed by the decode
`T ↦ if T = 0 then 0 else (N − T) % n`, gives the canonical decoder `sr2h2qccDec` on every cell
`c·nMid + m`, `c < nOut` (`sr2h2qccd_dec_val`). Uses `sr2h2qccd_dec_ok` (functionality of the
frame, ModSr2Hub2PlanQCoreCMath), hence no size clause.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The last write of a scatter, or nothing. -/
theorem sr2h2qccd_sc_cases (n0 : ℕ) (adr : ℕ → ℕ) (c0 : ℕ → ℤ) :
    ∀ m, ∀ x, (sr2lake3Sc n0 adr c0 m x = c0 x ∧ ∀ i < m, adr i ≠ x) ∨
      ∃ i < m, adr i = x ∧ sr2lake3Sc n0 adr c0 m x = ((n0 - i : ℕ) : ℤ) := by
  intro m
  induction m with
  | zero => intro x; exact Or.inl ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro x
    simp only [sr2lake3Sc]
    by_cases h : adr m = x
    · rw [if_pos h]; exact Or.inr ⟨m, Nat.lt_succ_self m, h, rfl⟩
    · rw [if_neg h]
      rcases ih x with ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩
      · refine Or.inl ⟨h1, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h2 i hi
        · exact h
      · exact Or.inr ⟨i, by omega, h1, h2⟩

section Dec

variable (M : ℕ) {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)

/-- The junk address `K0 = nOut·nMid`. -/
noncomputable abbrev sr2h2qccdK0 : ℕ := (sr2h2qccF M A φ).nOut * (sr2h2qccF M A φ).nMid

/-- **The scatter address** of round `i = v·n + j`. -/
noncomputable def sr2h2qccdAdr (i : ℕ) : ℕ := by
  classical
  exact if h : i < E.x.n * E.x.n then
    (if ((rootInstOfListInst E.x E.w).L ⟨i / E.x.n, Nat.div_lt_of_lt_mul h⟩
        ⟨i % E.x.n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h)⟩).Nonempty then
      ((sr2h2qccF M A φ).bin (⟨i / E.x.n, Nat.div_lt_of_lt_mul h⟩,
          A.sub ⟨i % E.x.n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h)⟩)).val /
        (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t * (sr2h2qccF M A φ).nMid +
      ((sr2h2qccF M A φ).mid ⟨i / E.x.n, Nat.div_lt_of_lt_mul h⟩
          ⟨i % E.x.n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h)⟩).val
    else sr2h2qccdK0 M A φ)
  else sr2h2qccdK0 M A φ

/-- The address of `(v, j)`. -/
theorem sr2h2qccd_adr_vj (v j : Fin E.x.n) :
    sr2h2qccdAdr M A φ (v.val * E.x.n + j.val) =
      if ((rootInstOfListInst E.x E.w).L v j).Nonempty then
        ((sr2h2qccF M A φ).bin (v, A.sub j)).val /
          (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t * (sr2h2qccF M A φ).nMid +
        ((sr2h2qccF M A φ).mid v j).val
      else sr2h2qccdK0 M A φ := by
  have hn : 0 < E.x.n := A.hn
  have hlt : v.val * E.x.n + j.val < E.x.n * E.x.n := by
    have := Nat.mul_le_mul_right E.x.n (Nat.succ_le_of_lt v.isLt)
    rw [Nat.succ_mul] at this; have := j.isLt; omega
  have hv : (v.val * E.x.n + j.val) / E.x.n = v.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hj : (v.val * E.x.n + j.val) % E.x.n = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have ev : (⟨(v.val * E.x.n + j.val) / E.x.n, Nat.div_lt_of_lt_mul hlt⟩ : Fin E.x.n) = v :=
    Fin.ext hv
  have ej : (⟨(v.val * E.x.n + j.val) % E.x.n, Nat.mod_lt _ hn⟩ : Fin E.x.n) = j := Fin.ext hj
  unfold sr2h2qccdAdr
  rw [dif_pos hlt]
  simp only [ev, ej]

/-- The address of a round `i < n²` in terms of `v = i / n`, `j = i % n`. -/
theorem sr2h2qccd_adr_split {n i : ℕ} (hn : 0 < n) (hi : i < n * n) :
    ∃ v j : Fin n, i = v.val * n + j.val := by
  refine ⟨⟨i / n, Nat.div_lt_of_lt_mul hi⟩, ⟨i % n, Nat.mod_lt _ hn⟩, ?_⟩
  simp only
  have := Nat.div_add_mod i n
  rw [Nat.mul_comm] at this; omega

/-- `nBin = nOut·ACU^t` at the root frame. -/
theorem sr2h2qccd_nBin : (sr2h2qccF M A φ).nBin =
    (sr2h2qccF M A φ).nOut * (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t := by
  show _ * (sr2lnkfA _).prod ^ _ = _
  rw [(sr2lnkf_prods _).1]
  rfl

/-- The outer bin of a point is below `nOut`. -/
theorem sr2h2qccd_bin_div_lt (P : Fin E.x.n × Fin A.nSub) :
    ((sr2h2qccF M A φ).bin P).val / (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t <
      (sr2h2qccF M A φ).nOut := by
  have h : ((sr2h2qccF M A φ).bin P).val <
      (sr2h2qccF M A φ).nOut * (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t :=
    (sr2h2qccd_nBin M A φ) ▸ ((sr2h2qccF M A φ).bin P).isLt
  have hpos : 0 < (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at h; omega
  exact (Nat.div_lt_iff_lt_mul hpos).2 h

/-- Every scatter address is at most the junk cell `K0`. -/
theorem sr2h2qccd_adr_le (i : ℕ) : sr2h2qccdAdr M A φ i ≤ sr2h2qccdK0 M A φ := by
  classical
  unfold sr2h2qccdAdr
  split_ifs with h1 h2
  · have hb := sr2h2qccd_bin_div_lt M A φ (⟨i / E.x.n, Nat.div_lt_of_lt_mul h1⟩,
      A.sub ⟨i % E.x.n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1)⟩)
    have hm := ((sr2h2qccF M A φ).mid ⟨i / E.x.n, Nat.div_lt_of_lt_mul h1⟩
      ⟨i % E.x.n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1)⟩).isLt
    show _ ≤ (sr2h2qccF M A φ).nOut * (sr2h2qccF M A φ).nMid
    have := Nat.mul_le_mul_right (sr2h2qccF M A φ).nMid (Nat.succ_le_of_lt hb)
    rw [Nat.succ_mul] at this
    omega
  · exact le_rfl
  · exact le_rfl

/-- **The decoded cell is the canonical decoder.** -/
theorem sr2h2qccd_dec_val (hM : 10 ^ 98 ≤ M) {p : ℕ → Fin nPools} (hAok : A.OK p) {c : ℕ}
    (hc : c < (sr2h2qccF M A φ).nOut) (m : Fin (sr2h2qccF M A φ).nMid) :
    (if (sr2lake3Sc (E.x.n * E.x.n) (sr2h2qccdAdr M A φ) (fun _ => 0) (E.x.n * E.x.n)
          (c * (sr2h2qccF M A φ).nMid + m.val)).toNat = 0 then 0
      else (E.x.n * E.x.n - (sr2lake3Sc (E.x.n * E.x.n) (sr2h2qccdAdr M A φ) (fun _ => 0)
          (E.x.n * E.x.n) (c * (sr2h2qccF M A φ).nMid + m.val)).toNat) % E.x.n) =
      (sr2h2qccDec M A φ c m).val := by
  classical
  have hn : 0 < E.x.n := A.hn
  have hm := m.isLt
  have hx : c * (sr2h2qccF M A φ).nMid + m.val < sr2h2qccdK0 M A φ := by
    show c * (sr2h2qccF M A φ).nMid + m.val < (sr2h2qccF M A φ).nOut * (sr2h2qccF M A φ).nMid
    have := Nat.mul_le_mul_right (sr2h2qccF M A φ).nMid (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul] at this; omega
  rcases sr2h2qccd_sc_cases (E.x.n * E.x.n) (sr2h2qccdAdr M A φ) (fun _ => 0) (E.x.n * E.x.n)
      (c * (sr2h2qccF M A φ).nMid + m.val) with ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩
  · rw [h1]
    simp only [Int.toNat_zero, if_true]
    unfold sr2h2qccDec
    rw [dif_neg]
    rintro ⟨v, j, hne, hb, hmid⟩
    refine h2 (v.val * E.x.n + j.val) ?_ ?_
    · have := Nat.mul_le_mul_right E.x.n (Nat.succ_le_of_lt v.isLt)
      rw [Nat.succ_mul] at this; have := j.isLt; omega
    · rw [sr2h2qccd_adr_vj, if_pos hne, hb, hmid]
  · rw [h2]
    have hpos : E.x.n * E.x.n - i ≠ 0 := by omega
    simp only [Int.toNat_natCast, hpos, if_false]
    rw [show E.x.n * E.x.n - (E.x.n * E.x.n - i) = i by omega]
    obtain ⟨v, j, rfl⟩ := sr2h2qccd_adr_split A.hn hi
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    rw [sr2h2qccd_adr_vj] at h1
    by_cases hne : ((rootInstOfListInst E.x E.w).L v j).Nonempty
    · rw [if_pos hne] at h1
      have hmid := ((sr2h2qccF M A φ).mid v j).isLt
      have hq : ((sr2h2qccF M A φ).bin (v, A.sub j)).val / (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t = c := by
        have e1 := congrArg (· / (sr2h2qccF M A φ).nMid) h1
        rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hmid,
          Nat.zero_add, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hm, Nat.zero_add] at e1
      have hmm : (sr2h2qccF M A φ).mid v j = m := by
        have e1 := congrArg (· % (sr2h2qccF M A φ).nMid) h1
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid, Nat.add_comm,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm] at e1
        exact Fin.ext e1
      rw [← hq, ← hmm, sr2h2qccd_dec_ok hM hAok v j hne]
    · rw [if_neg hne] at h1
      omega

end Dec

/-- **The size clauses the decoder's time and word bounds need** (to be discharged after the
`hRP` refactor: the `nOut` clause is `sr2h2qc_nOut`, the others follow from `hMP` and the entry
window as in ModSr2Hub2PlanQCoreCMath). Stated with the stage hypotheses only (`A.OK p`,
`pe ≤ peB`), so it does not depend on `Sr2hpySel.OK`. -/
def Sr2h2qccdSz (M : ℕ) : Prop :=
  ∃ c0 N1 : ℕ, ∀ (N0 : ℕ) (planNeed : List ℕ → Light.Need) (E : Sr2PlanEnv), N1 ≤ N0 →
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A), A.OK p →
      (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).pe (sr2lcDigits φ) ≤
        (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).peB →
      (sr2h2qccF M A φ).nOut ≤ 2 ^ (Nat.log2 E.x.n * 35 / 100) ∧
      (sr2h2qccF M A φ).nMid ≤ 2 ^ c0 * E.x.n ∧
      (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t ≤ 2 ^ c0 * E.x.n ∧
      (sr2h2qccF M A φ).t ≤ c0 * (Nat.log2 E.x.n + 1) ∧
      1 ≤ (sr2h2qccF M A φ).dims.ACU ∧ (sr2h2qccF M A φ).dims.ACU ≤ 2 ^ c0 * E.x.n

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
# Hub planner core, stage C decoder: the second half of the body (`ModSr2Hub2PlanQCoreCDecRest`)

Prefix `sr2h2qccd`. The calls `NE`, scatter, decode and the final return, at a memory in which the
zero fill and the header are done (`sr2h2qccd_rest`). Everything is stated for a generic
`SrListInst n n n w` with its CSR, the tables as functions and one size bound `Z`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The nonempty flag of round `i`. -/
def sr2h2qccdNeI {n w : ℕ} (inst : SrListInst n n n w) (i : ℕ) : ℕ := by
  classical
  exact if h : i < n * n then
    (if (inst.L ⟨i / n, Nat.div_lt_of_lt_mul h⟩
      ⟨i % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h)⟩).Nonempty
    then 1 else 0) else 0

theorem sr2h2qccd_neI_vj {n w : ℕ} (inst : SrListInst n n n w) (v j : Fin n) :
    sr2h2qccdNeI inst (v.val * n + j.val) =
      if (inst.L v j).Nonempty then 1 else 0 := by
  classical
  have hn : 0 < n := by have := v.isLt; omega
  have hlt : v.val * n + j.val < n * n := by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt v.isLt)
    rw [Nat.succ_mul] at this; have := j.isLt; omega
  have hv : (v.val * n + j.val) / n = v.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hj : (v.val * n + j.val) % n = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have ev : (⟨(v.val * n + j.val) / n, Nat.div_lt_of_lt_mul hlt⟩ : Fin n) = v := Fin.ext hv
  have ej : (⟨(v.val * n + j.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hj
  unfold sr2h2qccdNeI
  rw [dif_pos hlt]
  simp only [ev, ej]

theorem sr2h2qccd_neI_le {n w : ℕ} (inst : SrListInst n n n w) (i : ℕ) :
    sr2h2qccdNeI inst i ≤ 1 := by
  unfold sr2h2qccdNeI
  split_ifs <;> omega

/-- The scatter only reads the start cells on the scattered range. -/
theorem sr2h2qccd_sc_congr {n K : ℕ} (adr : ℕ → ℕ) {c0 c1 : ℕ → ℤ}
    (h : ∀ x < K, c0 x = c1 x) : ∀ m, ∀ x < K,
      sr2lake3Sc n adr c0 m x = sr2lake3Sc n adr c1 m x := by
  intro m
  induction m with
  | zero => intro x hx; exact h x hx
  | succ m ih => intro x hx; simp only [sr2lake3Sc]; rw [ih x hx]

/-- The scatter cells over zero lie in `[0, n]`. -/
theorem sr2h2qccd_sc_range (n : ℕ) (adr : ℕ → ℕ) (m x : ℕ) :
    0 ≤ sr2lake3Sc n adr (fun _ => 0) m x ∧ sr2lake3Sc n adr (fun _ => 0) m x ≤ n := by
  rcases sr2h2qccd_sc_cases n adr (fun _ => 0) m x with ⟨h1, -⟩ | ⟨i, -, -, h2⟩
  · rw [h1]; omega
  · rw [h2]; exact ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.sub_le _ _⟩

/-- The decoded value of cell `x`. -/
def sr2h2qccdDecV (N n : ℕ) (adr : ℕ → ℕ) (x : ℕ) : ℕ :=
  if (sr2lake3Sc N adr (fun _ => 0) N x).toNat = 0 then 0
  else (N - (sr2lake3Sc N adr (fun _ => 0) N x).toNat) % n

/-- The scratch depth of the two expression procedures. -/
def sr2h2qccdD : ℕ := max (3 + sr2lnkrexDep sr2h2qccdSE) (3 + sr2lnkrexDep sr2h2qccdDE)

/-- Time of the second half. -/
def sr2h2qccdRestT (n nL N K0 Z P0t tt : ℕ) : ℕ :=
  sr2h2qccdNeT n nL + sr2lake3FillT N (sr2h2qccdSET N n Z P0t tt + 40) +
    sr2lake3FillT K0 (sr2lnkrexmLdT N n + 500 + 40) + 400

/-- The tail of the body: `NE`, scatter, decode, return `H + 12`. -/
def sr2h2qccdTail (iNe iSc iDe : ℕ) : Stmt :=
  .call iNe [v 9, v 10, v 21, v 8, v 20] 23 ;;
  .call iSc [v 6, v 21, v 22, v 22 +' k 12] 23 ;;
  .call iDe [v 6, v 19, v 22, v 22 +' k 12] 23 ;;
  .set 0 (v 22 +' k 12)

set_option maxHeartbeats 4000000 in
/-- **The tail of the body.** -/
theorem sr2h2qccd_rest {lim : Limits} {Prog : Program}
    {dd iNe iSc iDe iX1 iX2 iDiv iPow iLog : ℕ}
    (hNe : Prog[iNe]? = some sr2h2qccdNeBody)
    (hSc : Prog[iSc]? = some (sr2lake3ScatBody iX1))
    (hDe : Prog[iDe]? = some (sr2lake3FillBody iX2))
    (hX1 : Prog[iX1]? = some (sr2lake3XBody iDiv iPow iLog sr2h2qccdSE))
    (hX2 : Prog[iX2]? = some (sr2lake3XBody iDiv iPow iLog sr2h2qccdDE))
    (hdiv : Prog[iDiv]? = some srDivNatBody) (hpow : Prog[iPow]? = some paPow2Body)
    (hlog : Prog[iLog]? = some srLog2Body)
    {n w nSub SUB ACU t nMid BIN MID K0 R1 NE nL Z : ℕ} {x0 x1 x2 x3 x4 x5 x18 : ℤ}
    {μH : ℕ → ℤ} {inst : SrListInst n n n w} (csr : SrListCsr inst μH) (r0 : ℤ)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dd + 2 < lim.depth)
    (hNE : NE = R1 + K0 + 1)
    (hsp : NE + n * n + 12 + sr2h2qccdD ≤ lim.space)
    (hZW : ((16 * (2 * Z + 2) : ℕ) : ℤ) ≤ lim.word)
    (hqW : ((2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hl1 : csr.L_OFF + n * n + 1 ≤ NE) (hl2 : csr.L_VAL + csr.lOff (n * n) ≤ NE)
    (hnL : csr.lOff (n * n) = nL)
    (hn1 : 1 ≤ n) (hACU : 1 ≤ ACU)
    (h0 : μH (NE + n * n) = n) (h1 : μH (NE + n * n + 1) = nSub)
    (h2 : μH (NE + n * n + 2) = SUB) (h3 : μH (NE + n * n + 3) = BIN)
    (h4 : μH (NE + n * n + 4) = MID) (h5 : μH (NE + n * n + 5) = ACU)
    (h6 : μH (NE + n * n + 6) = t) (h7 : μH (NE + n * n + 7) = nMid)
    (h8 : μH (NE + n * n + 8) = NE) (h9 : μH (NE + n * n + 9) = K0)
    (h10 : μH (NE + n * n + 10) = R1) (h11 : μH (NE + n * n + 11) = ((n * n : ℕ) : ℤ))
    (hz1 : ∀ x < K0 + 1, μH (R1 + x) = 0) (hz2 : ∀ a < n * n, μH (NE + a) = 0)
    (subF binF midF : ℕ → ℕ)
    (hsT : ∀ j < n, μH (SUB + j) = subF j) (hbT : ∀ x < n * nSub, μH (BIN + x) = binF x)
    (hmT : ∀ i < n * n, μH (MID + i) = midF i)
    (aSB : SUB + n ≤ R1) (aBI : BIN + n * nSub ≤ R1) (aMI : MID + n * n ≤ R1)
    (hnZ : n ≤ Z) (hNZ : n * n ≤ Z) (hnSZ : nSub ≤ Z) (hP0Z : ACU ≤ Z) (httZ : t + 1 ≤ Z)
    (hnMZ : nMid ≤ Z) (hK0Z : K0 ≤ Z) (hnsZ : n * nSub ≤ Z) (hpowZ : ACU ^ t ≤ Z)
    (hsubZ : ∀ j < n, subF j < nSub) (hbinZ : ∀ x < n * nSub, binF x ≤ Z)
    (hmidZ : ∀ i < n * n, midF i ≤ Z)
    (hresZ : ∀ i < n * n,
      binF (i / n * nSub + subF (i % n)) / ACU ^ t * nMid + midF i ≤ Z)
    (hadrle : ∀ i < n * n,
      sr2h2qccdAdrG n nSub K0 (ACU ^ t) nMid (sr2h2qccdNeI inst) subF binF midF i ≤ K0) :
    Ends lim Prog dd (sr2h2qccdTail iNe iSc iDe)
      ⟨frame [x0, x1, x2, x3, x4, x5, (R1 : ℤ), (n : ℤ), ((2 ^ w : ℕ) : ℤ), (csr.L_OFF : ℤ),
        (csr.L_VAL : ℤ), (nSub : ℤ), (SUB : ℤ), (ACU : ℤ), (t : ℤ), (nMid : ℤ), (BIN : ℤ),
        (MID : ℤ), x18, (K0 : ℤ), (NE : ℤ), ((n * n : ℕ) : ℤ), ((NE + n * n : ℕ) : ℤ), r0], μH⟩
      (sr2h2qccdRestT n nL (n * n) K0 Z (ACU ^ t) t) fun σ =>
        σ.loc 0 = ((NE + n * n + 12 : ℕ) : ℤ) ∧ (∀ a < R1, σ.mem a = μH a) ∧
        ∀ x < K0, σ.mem (R1 + x) =
          ((sr2h2qccdDecV (n * n) n
            (sr2h2qccdAdrG n nSub K0 (ACU ^ t) nMid (sr2h2qccdNeI inst) subF binF midF) x : ℕ) : ℤ) := by
  subst hNE hnL
  unfold sr2h2qccdTail sr2h2qccdRestT
  have hw0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  have hZw : (Z : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : Z ≤ 16 * (2 * Z + 2))) hZW
  have hspw : ((R1 + K0 + 1 + n * n + 12 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : R1 + K0 + 1 + n * n + 12 ≤ lim.space)) hsw
  -- the NE call
  light_call (sr2h2qccd_ne_meets (d := dd + 1) csr hNe hl1 hl2 (by omega) hsw hqW hz2)
    with r1 μN ⟨hN1, hN2⟩
  -- the NE table at `μN`
  have hMH : ∀ a, (a < R1 + K0 + 1 ∨ R1 + K0 + 1 + n * n ≤ a) → μN a = μH a := hN1
  have hneT : ∀ i < n * n, μN (R1 + K0 + 1 + i) = ((sr2h2qccdNeI inst i : ℕ) : ℤ) := by
    intro i hi
    obtain ⟨v, j, rfl⟩ := sr2h2qccd_adr_split (by omega : 0 < n) hi
    rw [sr2h2qccd_neI_vj, ← Nat.add_assoc, hN2 v j]
    by_cases h : (inst.L v j).Nonempty <;> simp [h]
  have hhd : ∀ k, k < 12 → ∀ x, μH (R1 + K0 + 1 + n * n + k) = x → μN (R1 + K0 + 1 + n * n + k) = x :=
    fun k hk x hx => by rw [hN1 _ (Or.inr (by omega))]; exact hx
  have hsubN : ∀ j < n, μN (SUB + j) = subF j := fun j hj => by
    rw [hMH _ (Or.inl (by omega))]; exact hsT j hj
  have hbinN : ∀ x < n * nSub, μN (BIN + x) = binF x := fun x hx => by
    rw [hMH _ (Or.inl (by omega))]; exact hbT x hx
  have hmidN : ∀ i < n * n, μN (MID + i) = midF i := fun i hi => by
    rw [hMH _ (Or.inl (by omega))]; exact hmT i hi
  have hzN : ∀ x < K0 + 1, μN (R1 + x) = 0 := fun x hx => by
    rw [hMH _ (Or.inl (by omega))]; exact hz1 x hx
  -- the scatter
  have hGs : ∀ i < n * n, ∀ μc : ℕ → ℤ,
      (∀ x < R1 + K0 + 1 + n * n + 12, (x < R1 ∨ R1 + K0 + 1 ≤ x) → μc x = μN x) →
      Sr2lnkrexG lim.word lim.space (R1 + K0 + 1 + n * n + 12) sr2h2qccdD
        (sr2lnkrtEdIn (R1 + K0 + 1 + n * n + 12)
          [((R1 + K0 + 1 + n * n : ℕ) : ℤ), ((R1 + K0 + 1 + n * n + 12 : ℕ) : ℤ), (i : ℤ)] μc)
        sr2h2qccdSE [R1 + K0 + 1 + n * n, R1 + K0 + 1 + n * n + 12, i]
        (sr2h2qccdAdrG n nSub K0 (ACU ^ t) nMid (sr2h2qccdNeI inst) subF binF midF i)
        (sr2h2qccdSET (n * n) n Z (ACU ^ t) t) := by
    intro i hi μc hagr
    have hrd : ∀ x < R1 + K0 + 1 + n * n + 12, (x < R1 ∨ R1 + K0 + 1 ≤ x) →
        sr2lnkrtEdIn (R1 + K0 + 1 + n * n + 12)
          [((R1 + K0 + 1 + n * n : ℕ) : ℤ), ((R1 + K0 + 1 + n * n + 12 : ℕ) : ℤ), (i : ℤ)] μc x =
          μN x := fun x hx hx' => by rw [sr2lake3_edIn_lt hx]; exact hagr x hx hx'
    have hB : ∀ k, k < 12 → ∀ y : ℤ, μH (R1 + K0 + 1 + n * n + k) = y →
        sr2lnkrtEdIn (R1 + K0 + 1 + n * n + 12)
          [((R1 + K0 + 1 + n * n : ℕ) : ℤ), ((R1 + K0 + 1 + n * n + 12 : ℕ) : ℤ), (i : ℤ)] μc
          (R1 + K0 + 1 + n * n + k) = y := fun k hk y hy => by
      rw [hrd _ (by omega) (Or.inr (by omega)), hN1 _ (Or.inr (by omega))]; exact hy
    have hA : ∀ a, a < R1 → ∀ y : ℤ, μH a = y →
        sr2lnkrtEdIn (R1 + K0 + 1 + n * n + 12)
          [((R1 + K0 + 1 + n * n : ℕ) : ℤ), ((R1 + K0 + 1 + n * n + 12 : ℕ) : ℤ), (i : ℤ)] μc
          a = y := fun a ha y hy => by
      rw [hrd _ (by omega) (Or.inl ha), hN1 _ (Or.inl (by omega))]; exact hy
    refine sr2h2qccd_sE_mem (H := R1 + K0 + 1 + n * n) (NE := R1 + K0 + 1) (N := n * n)
      (Z := Z) (nS := nSub) (SB := SUB) (BI := BIN) (MI := MID) (P0 := ACU) (tt := t)
      (nM := nMid) (K0 := K0) (n := n) (sr2h2qccdNeI inst) subF binF midF rfl
      (hB 0 (by omega) _ h0) (hB 1 (by omega) _ h1) (hB 2 (by omega) _ h2)
      (hB 3 (by omega) _ h3) (hB 4 (by omega) _ h4) (hB 5 (by omega) _ h5)
      (hB 6 (by omega) _ h6) (hB 7 (by omega) _ h7) (hB 8 (by omega) _ h8)
      (hB 9 (by omega) _ h9) ?_ (fun j hj => hA _ (by omega) _ (hsT j hj))
      (fun x hx => hA _ (by omega) _ (hbT x hx)) (fun i hi => hA _ (by omega) _ (hmT i hi))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hsw hn1 hACU hi
      hnZ hNZ hnSZ hP0Z httZ hnMZ hK0Z hnsZ hpowZ hsubZ hbinZ hmidZ
      (fun i _ => sr2h2qccd_neI_le inst i) hresZ hZW
    intro i hi
    rw [hrd _ (by omega) (Or.inr (by omega)), hneT i hi]
  have hSc' := sr2lake3ScatX_meets (d := dd + 1) (q := iX1) (A := R1) (n := n * n) (K := K0 + 1)
    (H := R1 + K0 + 1 + n * n) (PB := R1 + K0 + 1 + n * n + 12) (D := sr2h2qccdD)
    (t := sr2h2qccdSET (n * n) n Z (ACU ^ t) t) (μ := μN)
    hSc hX1 hdiv hpow hlog
    (sr2h2qccdAdrG n nSub K0 (ACU ^ t) nMid (sr2h2qccdNeI inst) subF binF midF)
    (by omega) (le_max_left _ _) (by omega) hsw
    (by have : ((n * n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : n * n ≤ lim.space)
        omega) (by omega)
    (fun i hi => by have := hadrle i hi; omega) (fun i hi μc hagr => hGs i hi μc hagr)
  light_call hSc' with r2 μS ⟨hr2, hS1, hS2⟩
  -- the decode
  have hZc : ∀ x < K0 + 1, sr2lake3Sc (n * n) (sr2h2qccdAdrG n nSub K0 (ACU ^ t) nMid
      (sr2h2qccdNeI inst) subF binF midF) (fun x => μN (R1 + x)) (n * n) x =
      sr2lake3Sc (n * n) (sr2h2qccdAdrG n nSub K0 (ACU ^ t) nMid (sr2h2qccdNeI inst) subF binF
        midF) (fun _ => 0) (n * n) x := fun x hx =>
    sr2h2qccd_sc_congr _ (fun x hx => hzN x hx) _ x hx
  have hGd : ∀ i < K0, ∀ μc : ℕ → ℤ,
      (∀ i' < i, μc (R1 + i') = ((sr2h2qccdDecV (n * n) n (sr2h2qccdAdrG n nSub K0 (ACU ^ t) nMid
        (sr2h2qccdNeI inst) subF binF midF) i' : ℕ) : ℤ)) →
      (∀ x < R1 + K0 + 1 + n * n + 12, (x < R1 ∨ R1 + i ≤ x) → μc x = μS x) →
      Sr2lnkrexG lim.word lim.space (R1 + K0 + 1 + n * n + 12) sr2h2qccdD
        (sr2lnkrtEdIn (R1 + K0 + 1 + n * n + 12)
          [((R1 + K0 + 1 + n * n : ℕ) : ℤ), ((R1 + K0 + 1 + n * n + 12 : ℕ) : ℤ), (i : ℤ)] μc)
        sr2h2qccdDE [R1 + K0 + 1 + n * n, R1 + K0 + 1 + n * n + 12, i]
        (sr2h2qccdDecV (n * n) n (sr2h2qccdAdrG n nSub K0 (ACU ^ t) nMid (sr2h2qccdNeI inst)
          subF binF midF) i) (sr2lnkrexmLdT (n * n) n + 500) := by
    intro i hi μc _ hagr
    have hrd : ∀ x < R1 + K0 + 1 + n * n + 12, R1 + i ≤ x →
        sr2lnkrtEdIn (R1 + K0 + 1 + n * n + 12)
          [((R1 + K0 + 1 + n * n : ℕ) : ℤ), ((R1 + K0 + 1 + n * n + 12 : ℕ) : ℤ), (i : ℤ)] μc x =
          μS x := fun x hx hx' => by rw [sr2lake3_edIn_lt hx]; exact hagr x hx (Or.inr hx')
    have hB : ∀ k, k < 12 → ∀ y : ℤ, μH (R1 + K0 + 1 + n * n + k) = y →
        sr2lnkrtEdIn (R1 + K0 + 1 + n * n + 12)
          [((R1 + K0 + 1 + n * n : ℕ) : ℤ), ((R1 + K0 + 1 + n * n + 12 : ℕ) : ℤ), (i : ℤ)] μc
          (R1 + K0 + 1 + n * n + k) = y := fun k hk y hy => by
      rw [hrd _ (by omega) (by omega), hS2 _ (by omega) (Or.inr (by omega)),
        hN1 _ (Or.inr (by omega))]; exact hy
    have hTz := sr2h2qccd_sc_range (n * n) (sr2h2qccdAdrG n nSub K0 (ACU ^ t) nMid
      (sr2h2qccdNeI inst) subF binF midF) (n * n) i
    have hTi : sr2lnkrtEdIn (R1 + K0 + 1 + n * n + 12)
          [((R1 + K0 + 1 + n * n : ℕ) : ℤ), ((R1 + K0 + 1 + n * n + 12 : ℕ) : ℤ), (i : ℤ)] μc
          (R1 + i) = (((sr2lake3Sc (n * n) (sr2h2qccdAdrG n nSub K0 (ACU ^ t) nMid
            (sr2h2qccdNeI inst) subF binF midF) (fun _ => 0) (n * n) i).toNat : ℕ) : ℤ) := by
      rw [hrd _ (by omega) le_rfl, hS1 i (by omega), hZc i (by omega)]
      exact (Int.toNat_of_nonneg hTz.1).symm
    have key := sr2h2qccd_dE (H := R1 + K0 + 1 + n * n) (i := i) (R1 := R1) (N := n * n)
      (n := n) (T := (sr2lake3Sc (n * n) (sr2h2qccdAdrG n nSub K0 (ACU ^ t) nMid
            (sr2h2qccdNeI inst) subF binF midF) (fun _ => 0) (n * n) i).toNat)
      (W := lim.word) (S := lim.space) (PB := R1 + K0 + 1 + n * n + 12) (D := sr2h2qccdD)
      (hB 10 (by omega) _ h10) (hB 11 (by omega) _ h11) (hB 0 (by omega) _ h0) hTi
      (by omega) (by omega) (by omega) hsw hn1
      (by have := hTz.2; omega) (by
        have : 16 * (n * n + n + 2) ≤ 16 * (2 * Z + 2) := by omega
        exact le_trans (by exact_mod_cast this) hZW)
    exact key
  have hFd := sr2lake3FillX_meets (d := dd + 1) (q := iX2) (A := R1) (n := K0)
    (H := R1 + K0 + 1 + n * n) (PB := R1 + K0 + 1 + n * n + 12) (D := sr2h2qccdD)
    (t := sr2lnkrexmLdT (n * n) n + 500) (μ := μS) hDe hX2 hdiv hpow hlog
    (sr2h2qccdDecV (n * n) n (sr2h2qccdAdrG n nSub K0 (ACU ^ t) nMid (sr2h2qccdNeI inst)
      subF binF midF)) (by omega) (le_max_right _ _) (by omega) hsw (by omega)
    (fun i hi μc h1 h2 => hGd i hi μc h1 h2)
  light_call hFd with r3 μD ⟨hr3, hD1, hD2⟩
  light_set ((R1 + K0 + 1 + n * n + 12 : ℕ) : ℤ)
  dsimp only
  refine ⟨by simp [frame, setLocal], fun a ha => ?_, fun x hx => ?_⟩
  · rw [hD2 a (by omega) (Or.inl ha), hS2 a (by omega) (Or.inl ha), hN1 a (Or.inl (by omega))]
  · exact hD1 x hx

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage C decoder: the body (`ModSr2Hub2PlanQCoreCDecBody`)

Prefix `sr2h2qccd`. The body `sr2h2qccdBody` (args `[TC, nPools, POOL_IN, BASE, RA, RB, R1]`):
loads `n, q, L_OFF, L_VAL` (TC), `nSub, SUB` (BASE+5/6), `ACU` (RB+6), `t, nMid, BIN, MID, nOut`
(the frame header at RB+9), zero-fills `[R1, R1+K0+1+n²)` (`K0 = nOut·nMid`), stores the 12 header
words at `H = R1+K0+1+n²`, then runs `sr2h2qccdTail` (`sr2h2qccd_rest`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The stage body. -/
def sr2h2qccdBody (iF iNe iSc iDe : ℕ) : Stmt :=
  .set 7 (M (v 0 +' k 7)) ;; .set 8 (M (v 0 +' k 8)) ;; .set 9 (M (v 0 +' k 16)) ;;
  .set 10 (M (v 0 +' k 17)) ;; .set 11 (M (v 3 +' k 5)) ;; .set 12 (M (v 3 +' k 6)) ;;
  .set 13 (M (v 5 +' k 6)) ;; .set 14 (M (v 5 +' k 10)) ;; .set 15 (M (v 5 +' k 13)) ;;
  .set 16 (M (v 5 +' k 14)) ;; .set 17 (M (v 5 +' k 16)) ;; .set 18 (M (v 5 +' k 20)) ;;
  .set 19 (v 18 *' v 15) ;; .set 20 (v 6 +' v 19 +' k 1) ;; .set 21 (v 7 *' v 7) ;;
  .set 22 (v 20 +' v 21) ;;
  .call iF [v 19 +' k 1 +' v 21, v 6, k 0] 23 ;;
  .store (v 22) (v 7) ;; .store (v 22 +' k 1) (v 11) ;; .store (v 22 +' k 2) (v 12) ;;
  .store (v 22 +' k 3) (v 16) ;; .store (v 22 +' k 4) (v 17) ;; .store (v 22 +' k 5) (v 13) ;;
  .store (v 22 +' k 6) (v 14) ;; .store (v 22 +' k 7) (v 15) ;; .store (v 22 +' k 8) (v 20) ;;
  .store (v 22 +' k 9) (v 19) ;; .store (v 22 +' k 10) (v 6) ;; .store (v 22 +' k 11) (v 21) ;;
  sr2h2qccdTail iNe iSc iDe

/-- The memory after the twelve header stores. -/
def sr2h2qccdHdrM (μ : ℕ → ℤ) (H : ℕ) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℤ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update μ H a0) (H + 1) a1) (H + 2) a2) (H + 3) a3) (H + 4) a4)
    (H + 5) a5) (H + 6) a6) (H + 7) a7) (H + 8) a8) (H + 9) a9) (H + 10) a10) (H + 11) a11

theorem sr2h2qccd_hdrM_out (μ : ℕ → ℤ) (H : ℕ) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℤ)
    {a : ℕ} (ha : a < H ∨ H + 12 ≤ a) :
    sr2h2qccdHdrM μ H a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a = μ a := by
  unfold sr2h2qccdHdrM
  simp (disch := omega) only [Function.update_of_ne]

theorem sr2h2qccd_hdrM_at (μ : ℕ → ℤ) (H : ℕ) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℤ) :
    sr2h2qccdHdrM μ H a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 H = a0 ∧
    sr2h2qccdHdrM μ H a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (H + 1) = a1 ∧
    sr2h2qccdHdrM μ H a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (H + 2) = a2 ∧
    sr2h2qccdHdrM μ H a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (H + 3) = a3 ∧
    sr2h2qccdHdrM μ H a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (H + 4) = a4 ∧
    sr2h2qccdHdrM μ H a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (H + 5) = a5 ∧
    sr2h2qccdHdrM μ H a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (H + 6) = a6 ∧
    sr2h2qccdHdrM μ H a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (H + 7) = a7 ∧
    sr2h2qccdHdrM μ H a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (H + 8) = a8 ∧
    sr2h2qccdHdrM μ H a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (H + 9) = a9 ∧
    sr2h2qccdHdrM μ H a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (H + 10) = a10 ∧
    sr2h2qccdHdrM μ H a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (H + 11) = a11 := by
  unfold sr2h2qccdHdrM
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := omega) only [Function.update_of_ne, Function.update_self]

/-- Time of the body. -/
def sr2h2qccdBodyT (n nL K0 Z P0t tt : ℕ) : ℕ :=
  sr2h2qccdRestT n nL (n * n) K0 Z P0t tt + sr2lbFillTime (K0 + 1 + n * n) + 8000

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **The body run.** -/
theorem sr2h2qccd_body_meets {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) {Prog : Program}
    {p d iF iNe iSc iDe iX1 iX2 iDiv iPow iLog : ℕ}
    (hp : Prog[p]? = some (sr2h2qccdBody iF iNe iSc iDe))
    (hF : Prog[iF]? = some sr2lbFill) (hNe : Prog[iNe]? = some sr2h2qccdNeBody)
    (hSc : Prog[iSc]? = some (sr2lake3ScatBody iX1))
    (hDe : Prog[iDe]? = some (sr2lake3FillBody iX2))
    (hX1 : Prog[iX1]? = some (sr2lake3XBody iDiv iPow iLog sr2h2qccdSE))
    (hX2 : Prog[iX2]? = some (sr2lake3XBody iDiv iPow iLog sr2h2qccdDE))
    (hdiv : Prog[iDiv]? = some srDivNatBody) (hpow : Prog[iPow]? = some paPow2Body)
    (hlog : Prog[iLog]? = some srLog2Body)
    {nPools POOL_IN BASE RA RB R1 : ℕ} {μ : ℕ → ℤ}
    (hstat : ∀ a, a < E.ctx.TALLY_CTX + 32 → μ a = E.μ2 a)
    {nSub SUB ACU t nMid BIN MID nOut K0 Z : ℕ} (hK0 : K0 = nOut * nMid)
    (e11 : μ (BASE + 5) = (nSub : ℤ)) (e12 : μ (BASE + 6) = (SUB : ℤ))
    (e13 : μ (RB + 6) = (ACU : ℤ)) (e14 : μ (RB + 10) = (t : ℤ)) (e15 : μ (RB + 13) = (nMid : ℤ))
    (e16 : μ (RB + 14) = (BIN : ℤ)) (e17 : μ (RB + 16) = (MID : ℤ))
    (e18 : μ (RB + 20) = (nOut : ℤ))
    (hTR : E.ctx.TALLY_CTX + 32 ≤ R1) (hBR : BASE + 7 ≤ R1) (hRBR : RB + 21 ≤ R1)
    (hsw : (E.lim.space : ℤ) ≤ E.lim.word) (hd : d + 2 < E.lim.depth)
    (hsp : R1 + K0 + 1 + E.x.n * E.x.n + 12 + sr2h2qccdD ≤ E.lim.space)
    (hZW : ((16 * (2 * Z + 2) : ℕ) : ℤ) ≤ E.lim.word)
    (hqZ : E.x.q ≤ Z) (hn1 : 1 ≤ E.x.n) (hACU : 1 ≤ ACU)
    (subF binF midF : ℕ → ℕ)
    (hsT : ∀ j < E.x.n, μ (SUB + j) = subF j) (hbT : ∀ x < E.x.n * nSub, μ (BIN + x) = binF x)
    (hmT : ∀ i < E.x.n * E.x.n, μ (MID + i) = midF i)
    (aSB : SUB + E.x.n ≤ R1) (aBI : BIN + E.x.n * nSub ≤ R1) (aMI : MID + E.x.n * E.x.n ≤ R1)
    (hnZ : E.x.n ≤ Z) (hNZ : E.x.n * E.x.n ≤ Z) (hnSZ : nSub ≤ Z) (hP0Z : ACU ≤ Z)
    (httZ : t + 1 ≤ Z) (hnMZ : nMid ≤ Z) (hK0Z : K0 ≤ Z) (hnsZ : E.x.n * nSub ≤ Z)
    (hpowZ : ACU ^ t ≤ Z) (hsubZ : ∀ j < E.x.n, subF j < nSub)
    (hbinZ : ∀ x < E.x.n * nSub, binF x ≤ Z) (hmidZ : ∀ i < E.x.n * E.x.n, midF i ≤ Z)
    (hresZ : ∀ i < E.x.n * E.x.n,
      binF (i / E.x.n * nSub + subF (i % E.x.n)) / ACU ^ t * nMid + midF i ≤ Z)
    (hadrle : ∀ i < E.x.n * E.x.n,
      sr2h2qccdAdrG E.x.n nSub K0 (ACU ^ t) nMid
        (sr2h2qccdNeI (rootInstOfListInst E.x E.w)) subF binF midF i ≤ K0) :
    Meets E.lim Prog p d [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ),
        (RA : ℤ), (RB : ℤ), (R1 : ℤ)] μ
      (sr2h2qccdBodyT E.x.n (E.csr.lOff (E.x.n * E.x.n)) K0 Z (ACU ^ t) t)
      fun r μ' => r = ((R1 + K0 + 1 + E.x.n * E.x.n + 12 : ℕ) : ℤ) ∧ (∀ a < R1, μ' a = μ a) ∧
        ∀ x < K0, μ' (R1 + x) =
          ((sr2h2qccdDecV (E.x.n * E.x.n) E.x.n
            (sr2h2qccdAdrG E.x.n nSub K0 (ACU ^ t) nMid
              (sr2h2qccdNeI (rootInstOfListInst E.x E.w)) subF binF midF) x : ℕ) : ℤ) := by
  obtain ⟨N2, hN2⟩ : ∃ N2, E.x.n * E.x.n = N2 := ⟨_, rfl⟩
  rw [hN2] at hsp hNZ aMI
  have hq : E.x.q = 2 ^ E.w := hOk.hq
  obtain ⟨-, -, -, -, -, h7, h8, -, -, -, -, -, h16, h17, -, -, -⟩ := sr2h2q_ld_of hOk hstat
  have hlay := hOk.hcsrLay
  have hl7 := hOk.hl7
  have hlo := sr2h2q_lOff_le E.csr (E.x.n * E.x.n) le_rfl
  have hqq : E.x.n * E.x.n * 2 ^ E.w = E.x.n * E.x.n * E.x.q := by rw [hq]
  have hw0 : (0 : ℤ) ≤ E.lim.space := Int.natCast_nonneg _
  have hZw : (Z : ℤ) ≤ E.lim.word := le_trans (by exact_mod_cast (by omega : Z ≤ 16 * (2 * Z + 2))) hZW
  have hspw : ((R1 + K0 + 1 + N2 + 12 : ℕ) : ℤ) ≤ E.lim.word :=
    le_trans (by exact_mod_cast (by omega : R1 + K0 + 1 + N2 + 12 ≤ E.lim.space)) hsw
  have h8' : μ ((E.ctx.TALLY_CTX : ℤ) + 8).toNat = ((2 ^ E.w : ℕ) : ℤ) := by
    rw [h8, hq]
  have h11 : μ ((BASE : ℤ) + 5).toNat = (nSub : ℤ) := by
    rw [show ((BASE : ℤ) + 5).toNat = BASE + 5 by omega]; exact e11
  have h12 : μ ((BASE : ℤ) + 6).toNat = (SUB : ℤ) := by
    rw [show ((BASE : ℤ) + 6).toNat = BASE + 6 by omega]; exact e12
  have h13 : μ ((RB : ℤ) + 6).toNat = (ACU : ℤ) := by
    rw [show ((RB : ℤ) + 6).toNat = RB + 6 by omega]; exact e13
  have h14 : μ ((RB : ℤ) + 10).toNat = (t : ℤ) := by
    rw [show ((RB : ℤ) + 10).toNat = RB + 10 by omega]; exact e14
  have h15 : μ ((RB : ℤ) + 13).toNat = (nMid : ℤ) := by
    rw [show ((RB : ℤ) + 13).toNat = RB + 13 by omega]; exact e15
  have h16' : μ ((RB : ℤ) + 14).toNat = (BIN : ℤ) := by
    rw [show ((RB : ℤ) + 14).toNat = RB + 14 by omega]; exact e16
  have h17' : μ ((RB : ℤ) + 16).toNat = (MID : ℤ) := by
    rw [show ((RB : ℤ) + 16).toNat = RB + 16 by omega]; exact e17
  have h18 : μ ((RB : ℤ) + 20).toNat = (nOut : ℤ) := by
    rw [show ((RB : ℤ) + 20).toNat = RB + 20 by omega]; exact e18
  have zK0 : (nOut : ℤ) * (nMid : ℤ) = (K0 : ℤ) := by rw [hK0]; push_cast; ring
  have zN : (E.x.n : ℤ) * (E.x.n : ℤ) = (N2 : ℤ) := by rw [← hN2]; push_cast; ring
  have hHz : ((R1 + K0 + 1 : ℕ) : ℤ) + (N2 : ℤ) =
      ((R1 + K0 + 1 + N2 : ℕ) : ℤ) := (Nat.cast_add _ _).symm
  obtain ⟨F0, hF0⟩ : ∃ F0, K0 + 1 + N2 = F0 := ⟨_, rfl⟩
  have hFa : (K0 : ℤ) + 1 + (N2 : ℤ) = (F0 : ℤ) := by rw [← hF0]; push_cast; ring
  refine Meets.of_body hp ?_
  unfold sr2h2qccdBody sr2h2qccdBodyT sr2h2qccdRestT sr2lbFillTime
  rw [hN2]
  light_set (E.x.n : ℤ) using h7
  light_set ((2 ^ E.w : ℕ) : ℤ) using h8'
  light_set (E.csr.L_OFF : ℤ) using h16
  light_set (E.csr.L_VAL : ℤ) using h17
  light_set (nSub : ℤ) using h11
  light_set (SUB : ℤ) using h12
  light_set (ACU : ℤ) using h13
  light_set (t : ℤ) using h14
  light_set (nMid : ℤ) using h15
  light_set (BIN : ℤ) using h16'
  light_set (MID : ℤ) using h17'
  light_set (nOut : ℤ) using h18
  light_set (K0 : ℤ) using zK0
  light_set ((R1 + K0 + 1 : ℕ) : ℤ)
  light_set (N2 : ℤ) using zN
  light_set ((R1 + K0 + 1 + N2 : ℕ) : ℤ) using hHz
  light_call (Meets.of_body (Q := fun _ μ' =>
      (∀ q < F0, μ' (R1 + q) = 0) ∧
      ∀ a, (a < R1 ∨ R1 + F0 ≤ a) → μ' a = μ a)
      hF (sr2lbFill_ends 0 hsw (by omega))) using hFa, sr2lbFillTime with r1 μF ⟨hf1, hf2⟩
  light_store (R1 + K0 + 1 + N2) (E.x.n : ℤ) using sr2lbFillTime
  light_store (R1 + K0 + 1 + N2 + 1) (nSub : ℤ) using sr2lbFillTime
  light_store (R1 + K0 + 1 + N2 + 2) (SUB : ℤ) using sr2lbFillTime
  light_store (R1 + K0 + 1 + N2 + 3) (BIN : ℤ) using sr2lbFillTime
  light_store (R1 + K0 + 1 + N2 + 4) (MID : ℤ) using sr2lbFillTime
  light_store (R1 + K0 + 1 + N2 + 5) (ACU : ℤ) using sr2lbFillTime
  light_store (R1 + K0 + 1 + N2 + 6) (t : ℤ) using sr2lbFillTime
  light_store (R1 + K0 + 1 + N2 + 7) (nMid : ℤ) using sr2lbFillTime
  light_store (R1 + K0 + 1 + N2 + 8) ((R1 + K0 + 1 : ℕ) : ℤ) using sr2lbFillTime
  light_store (R1 + K0 + 1 + N2 + 9) (K0 : ℤ) using sr2lbFillTime
  light_store (R1 + K0 + 1 + N2 + 10) (R1 : ℤ) using sr2lbFillTime
  light_store (R1 + K0 + 1 + N2 + 11) ((N2 : ℕ) : ℤ) using sr2lbFillTime
  subst hN2 hF0
  have houtF : ∀ a, (a < R1 + K0 + 1 + E.x.n * E.x.n ∨ R1 + K0 + 1 + E.x.n * E.x.n + 12 ≤ a) →
      sr2h2qccdHdrM μF (R1 + K0 + 1 + E.x.n * E.x.n) (E.x.n : ℤ) (nSub : ℤ) (SUB : ℤ) (BIN : ℤ)
        (MID : ℤ) (ACU : ℤ) (t : ℤ) (nMid : ℤ) ((R1 + K0 + 1 : ℕ) : ℤ) (K0 : ℤ) (R1 : ℤ)
        ((E.x.n * E.x.n : ℕ) : ℤ) a = μF a := fun a ha =>
    sr2h2qccd_hdrM_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha
  have hout : ∀ a, a < R1 → sr2h2qccdHdrM μF (R1 + K0 + 1 + E.x.n * E.x.n) (E.x.n : ℤ) (nSub : ℤ) (SUB : ℤ) (BIN : ℤ)
        (MID : ℤ) (ACU : ℤ) (t : ℤ) (nMid : ℤ) ((R1 + K0 + 1 : ℕ) : ℤ) (K0 : ℤ) (R1 : ℤ)
        ((E.x.n * E.x.n : ℕ) : ℤ) a = μ a :=
    fun a ha => by rw [houtF a (Or.inl (by omega)), hf2 a (Or.inl ha)]
  have hat := sr2h2qccd_hdrM_at μF (R1 + K0 + 1 + E.x.n * E.x.n) (E.x.n : ℤ) (nSub : ℤ)
    (SUB : ℤ) (BIN : ℤ) (MID : ℤ) (ACU : ℤ) (t : ℤ) (nMid : ℤ) ((R1 + K0 + 1 : ℕ) : ℤ) (K0 : ℤ)
    (R1 : ℤ) ((E.x.n * E.x.n : ℕ) : ℤ)
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hat
  have hagr : ∀ a, a < E.ctx.TALLY_CTX → sr2h2qccdHdrM μF (R1 + K0 + 1 + E.x.n * E.x.n)
      (E.x.n : ℤ) (nSub : ℤ) (SUB : ℤ) (BIN : ℤ) (MID : ℤ) (ACU : ℤ) (t : ℤ) (nMid : ℤ)
      ((R1 + K0 + 1 : ℕ) : ℤ) (K0 : ℤ) (R1 : ℤ) ((E.x.n * E.x.n : ℕ) : ℤ) a = E.μ2 a :=
    fun a ha => by rw [hout a (by omega), hstat a (by omega)]
  have hμ : ∀ a, a < R1 → sr2h2qccdHdrM μF (R1 + K0 + 1 + E.x.n * E.x.n)
      (E.x.n : ℤ) (nSub : ℤ) (SUB : ℤ) (BIN : ℤ) (MID : ℤ) (ACU : ℤ) (t : ℤ) (nMid : ℤ)
      ((R1 + K0 + 1 : ℕ) : ℤ) (K0 : ℤ) (R1 : ℤ) ((E.x.n * E.x.n : ℕ) : ℤ) a = μ a :=
    fun a ha => hout a ha
  have hlo' : (sr2h2qCsrAt hOk _ hagr).lOff (E.x.n * E.x.n) ≤ E.x.n * E.x.n * E.x.q := by
    rw [sr2h2q_csrAt_lOff]; omega
  have hqW : ((2 ^ E.w : ℕ) : ℤ) ≤ E.lim.word := by
    rw [← hq]; exact le_trans (by exact_mod_cast hqZ) hZw
  refine (sr2h2qccd_rest hNe hSc hDe hX1 hX2 hdiv hpow hlog (sr2h2qCsrAt hOk _ hagr) r1 hsw
    (by omega) rfl (by omega) hZW hqW (by simp only [sr2h2q_csrAt_L_OFF]; omega)
    (by simp only [sr2h2q_csrAt_L_VAL, sr2h2q_csrAt_lOff]; omega) rfl hn1 hACU
    a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    (fun x hx => by rw [houtF _ (Or.inl (by omega)), hf1 x (by omega)])
    (fun a ha => by
      rw [houtF _ (Or.inl (by omega)), show R1 + K0 + 1 + a = R1 + (K0 + 1 + a) by ring,
        hf1 _ (by omega)])
    subF binF midF
    (fun j hj => by rw [hout _ (by omega)]; exact hsT j hj)
    (fun x hx => by rw [hout _ (by omega)]; exact hbT x hx)
    (fun i hi => by rw [hout _ (by omega)]; exact hmT i hi)
    aSB aBI aMI hnZ hNZ hnSZ hP0Z httZ hnMZ hK0Z hnsZ hpowZ hsubZ hbinZ hmidZ hresZ
    hadrle).mono ?_ ?_
  · light_time [sr2h2qccdRestT, sr2lbFillTime]
  · rintro σ ⟨h1, h2, h3⟩
    exact ⟨h1, fun a ha => by rw [h2 a ha, hμ a ha], h3⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage C decoder: the time bound (`ModSr2Hub2PlanQCoreCDecTm`)

Prefix `sr2h2qccd`. `sr2h2qccd_bodyT_le`: the body time is at most `20000 (Λ+2)² (n² + K0 + nL)`
when every word is below `2^Λ`; then the budget `sr2plBudget C 2 (27/10) n`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2h2qccd_ldT_le {x y Z Λ : ℕ} (hx : x ≤ Z) (hy : y ≤ Z) (hZ : Nat.log2 Z ≤ Λ) :
    sr2lnkrexmLdT x y ≤ 1000 * (Λ + 2) ^ 2 := by
  refine (sr2lnkrexm_ldT_mono hx hy).trans ?_
  unfold sr2lnkrexmLdT srLog2Steps
  generalize Nat.log2 Z = l at *
  nlinarith [Nat.mul_le_mul hZ hZ]

theorem sr2h2qccd_bodyT_le {n nL K0 Z P0t t Λ : ℕ} (hn : 1 ≤ n) (hnZ : n ≤ Z) (hNZ : n * n ≤ Z)
    (hPZ : P0t ≤ Z) (hZl : Nat.log2 Z ≤ Λ) (ht : t ≤ Λ) :
    sr2h2qccdBodyT n nL K0 Z P0t t ≤ 20000 * (Λ + 2) ^ 2 * (n * n + K0 + nL) := by
  have h1 := sr2h2qccd_ldT_le hNZ hnZ hZl
  have h1' := sr2h2qccd_ldT_le (x := n * n) (y := n) hNZ hnZ hZl
  have h2 := sr2h2qccd_ldT_le (x := Z) (y := P0t) le_rfl hPZ hZl
  unfold sr2h2qccdBodyT sr2h2qccdRestT sr2h2qccdNeT sr2lake3FillT sr2h2qccdSET sr2lbFillTime
  generalize hW : (Λ + 2) ^ 2 = W at *
  have hW4 : 4 ≤ W := by rw [← hW]; nlinarith
  have hΛ : Λ ≤ W := by rw [← hW]; nlinarith
  have hn2 : 1 ≤ n * n := Nat.one_le_iff_ne_zero.2 (by positivity)
  generalize hl1 : sr2lnkrexmLdT (n * n) n = a at *
  generalize hl2 : sr2lnkrexmLdT Z P0t = b at *
  nlinarith [Nat.mul_le_mul (le_refl (n * n)) h1', Nat.mul_le_mul_left (n * n) h2,
    Nat.mul_le_mul_left K0 h1']

theorem sr2h2qccd_X_le {n q nL K0 cK : ℕ} (hn : 1 ≤ n) (hq1 : 1 ≤ q)
    (hq : q ≤ 16 * 2 ^ (Nat.log2 n * 799647887 / 2500000000)) (hnL : nL ≤ n * n * q)
    (hK0 : K0 ≤ cK * (n * n)) :
    n * n + K0 + nL ≤ 4 * (cK + 17) * 2 ^ (Nat.log2 n * 27 / 10) := by
  generalize hL : Nat.log2 n = L at *
  have hn2 : n < 2 ^ (L + 1) := hL ▸ Nat.lt_log2_self
  have hnn : n * n ≤ 4 * 2 ^ (2 * L) := by
    have := Nat.mul_le_mul hn2.le hn2.le
    have e : 2 ^ (L + 1) * 2 ^ (L + 1) = 4 * 2 ^ (2 * L) := by ring
    omega
  have hE : 2 ^ (2 * L) * 2 ^ (L * 799647887 / 2500000000) ≤ 2 ^ (L * 27 / 10) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hf : 1 ≤ 2 ^ (L * 799647887 / 2500000000) := Nat.one_le_two_pow
  have h1 : n * n * q ≤ 4 * 2 ^ (2 * L) * (16 * 2 ^ (L * 799647887 / 2500000000)) :=
    Nat.mul_le_mul hnn hq
  have h2 : 2 ^ (2 * L) ≤ 2 ^ (2 * L) * 2 ^ (L * 799647887 / 2500000000) :=
    Nat.le_mul_of_pos_right _ hf
  have h3 : K0 ≤ cK * (4 * 2 ^ (2 * L)) := hK0.trans (Nat.mul_le_mul_left _ hnn)
  have h4 : cK * 2 ^ (2 * L) ≤ cK * (2 ^ (2 * L) * 2 ^ (L * 799647887 / 2500000000)) :=
    Nat.mul_le_mul_left _ h2
  have h5 : cK * (2 ^ (2 * L) * 2 ^ (L * 799647887 / 2500000000)) ≤ cK * 2 ^ (L * 27 / 10) :=
    Nat.mul_le_mul_left _ hE
  generalize 2 ^ (2 * L) = a at *
  generalize 2 ^ (L * 799647887 / 2500000000) = b at *
  generalize 2 ^ (L * 27 / 10) = c at *
  nlinarith

theorem sr2h2qccd_time_le {n q nL K0 Z P0t t Λ cK cΛ : ℕ} (hn : 1 ≤ n) (hq1 : 1 ≤ q)
    (hq : q ≤ 16 * 2 ^ (Nat.log2 n * 799647887 / 2500000000)) (hnL : nL ≤ n * n * q)
    (hK0 : K0 ≤ cK * (n * n)) (hnZ : n ≤ Z) (hNZ : n * n ≤ Z) (hPZ : P0t ≤ Z)
    (hZl : Nat.log2 Z ≤ Λ) (ht : t ≤ Λ) (hΛ : Λ + 2 ≤ cΛ * (Nat.log2 n + 1)) :
    sr2h2qccdBodyT n nL K0 Z P0t t ≤
      sr2plBudget (80000 * (cΛ * cΛ) * (cK + 17)) 2 (27 / 10) n := by
  have h1 := sr2h2qccd_bodyT_le (nL := nL) (K0 := K0) hn hnZ hNZ hPZ hZl ht
  have h2 := sr2h2qccd_X_le hn hq1 hq hnL hK0
  unfold sr2plBudget srExpSizeExact
  rw [show srDyadicExpExact (Nat.log2 n) (27 / 10) = Nat.log2 n * 27 / 10 from
    srDyadicExpExact_of_num_den _ (by norm_num [Rat.num_div_eq_of_coprime])
      (by norm_num [Rat.den_div_eq_of_coprime])]
  generalize Nat.log2 n * 27 / 10 = e at *
  generalize 2 ^ e = c at *
  have h3 : (Λ + 2) ^ 2 ≤ cΛ * cΛ * (Nat.log2 n + 1) ^ 2 := by
    calc (Λ + 2) ^ 2 ≤ (cΛ * (Nat.log2 n + 1)) ^ 2 := Nat.pow_le_pow_left hΛ 2
      _ = _ := by ring
  generalize (Nat.log2 n + 1) ^ 2 = w at *
  generalize (Λ + 2) ^ 2 = W at *
  have := Nat.mul_le_mul_left (20000 * W) h2
  have h4 := Nat.mul_le_mul_right (4 * (cK + 17) * c) (Nat.mul_le_mul_left 20000 h3)
  nlinarith


/-! ## The word bound `Z` -/

def sr2h2qccdCC (c0 : ℕ) : ℕ := 64 * 2 ^ c0 + c0 + 18

def sr2h2qccdZf (c0 n : ℕ) : ℕ := sr2h2qccdCC c0 * ((n + 1) * (n + 1))

def sr2h2qccdLam (c0 L : ℕ) : ℕ := sr2h2qccdCC c0 + 2 * L + 4 + c0 * (L + 1)

theorem sr2h2qccd_pow_le {n x : ℕ} (hn : 1 ≤ n) (hx : x ≤ Nat.log2 n) : 2 ^ x ≤ n :=
  (Nat.pow_le_pow_right (by norm_num) hx).trans (Nat.log2_self_le (by omega))

theorem sr2h2qccd_Zf_log {c0 n : ℕ} (hn : 1 ≤ n) :
    Nat.log2 (sr2h2qccdZf c0 n) ≤ sr2h2qccdLam c0 (Nat.log2 n) := by
  have hn2 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hcc : sr2h2qccdCC c0 < 2 ^ sr2h2qccdCC c0 := Nat.lt_two_pow_self
  have h1 : (n + 1) * (n + 1) ≤ 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) :=
    Nat.mul_le_mul hn2 hn2
  have hlt : sr2h2qccdZf c0 n < 2 ^ (sr2h2qccdLam c0 (Nat.log2 n)) := by
    unfold sr2h2qccdZf sr2h2qccdLam
    have e : 2 ^ (sr2h2qccdCC c0 + 2 * Nat.log2 n + 4 + c0 * (Nat.log2 n + 1)) =
        2 ^ sr2h2qccdCC c0 * (2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1)) *
          (4 * 2 ^ (c0 * (Nat.log2 n + 1))) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      simp only [← pow_add]
      congr 1; ring
    have h4 : 1 ≤ 2 ^ (c0 * (Nat.log2 n + 1)) := Nat.one_le_two_pow
    rw [e]
    generalize 2 ^ sr2h2qccdCC c0 = a at *
    generalize 2 ^ (Nat.log2 n + 1) = b at *
    generalize 2 ^ (c0 * (Nat.log2 n + 1)) = c at *
    generalize sr2h2qccdCC c0 = k at *
    have hp : 0 < (n + 1) * (n + 1) := by positivity
    have h5 := Nat.mul_lt_mul_of_pos_right hcc hp
    have h6 := Nat.mul_le_mul_left a h1
    have h7 := Nat.le_mul_of_pos_right (a * (b * b)) (by omega : 0 < 4 * c)
    omega
  have hz : sr2h2qccdZf c0 n ≠ 0 := by
    unfold sr2h2qccdZf
    exact Nat.mul_ne_zero (by unfold sr2h2qccdCC; omega) (Nat.mul_ne_zero (by omega) (by omega))
  exact (Nat.log2_lt hz).2 hlt |>.le


set_option maxHeartbeats 2000000 in
theorem sr2h2qccd_zb {c0 n q nSub nOut nMid ACU PT t : ℕ} (hn : 1 ≤ n)
    (hq : q ≤ 16 * 2 ^ (Nat.log2 n * 799647887 / 2500000000))
    (hnSub : nSub ≤ 64 * 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98))
    (hO : nOut ≤ 2 ^ (Nat.log2 n * 35 / 100)) (hM : nMid ≤ 2 ^ c0 * n) (hP : PT ≤ 2 ^ c0 * n)
    (hA : ACU ≤ 2 ^ c0 * n) (ht : t ≤ c0 * (Nat.log2 n + 1)) :
    q ≤ sr2h2qccdZf c0 n ∧ n * n ≤ sr2h2qccdZf c0 n ∧ nSub ≤ sr2h2qccdZf c0 n ∧
      ACU ≤ sr2h2qccdZf c0 n ∧ t + 1 ≤ sr2h2qccdZf c0 n ∧ nMid ≤ sr2h2qccdZf c0 n ∧
      nOut * nMid ≤ sr2h2qccdZf c0 n ∧ n * nSub ≤ sr2h2qccdZf c0 n ∧ PT ≤ sr2h2qccdZf c0 n ∧
      nOut * PT ≤ sr2h2qccdZf c0 n ∧ nOut * nMid ≤ 2 ^ c0 * (n * n) := by
  have a1 : 2 ^ (Nat.log2 n * 799647887 / 2500000000) ≤ n := sr2h2qccd_pow_le hn (by omega)
  have a2 : 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) ≤ n := sr2h2qccd_pow_le hn (by omega)
  have a3 : nOut ≤ n := (hO.trans (sr2h2qccd_pow_le hn (by omega)))
  have hL : Nat.log2 n < n := lt_of_lt_of_le Nat.lt_two_pow_self (sr2h2qccd_pow_le hn le_rfl)
  have hq' : q ≤ 16 * n := hq.trans (Nat.mul_le_mul_left _ a1)
  have hs' : nSub ≤ 64 * n := hnSub.trans (Nat.mul_le_mul_left _ a2)
  have ht' : t ≤ c0 * n := ht.trans (Nat.mul_le_mul_left _ hL)
  have hu : 1 ≤ 2 ^ c0 := Nat.one_le_two_pow
  clear a1 a2 hq hnSub hO
  unfold sr2h2qccdZf sr2h2qccdCC
  generalize 2 ^ c0 = u at *
  have hK : nOut * nMid ≤ u * (n * n) := by
    calc nOut * nMid ≤ n * (u * n) := Nat.mul_le_mul a3 hM
      _ = u * (n * n) := by ring
  have hnP : nOut * PT ≤ u * (n * n) := by
    calc nOut * PT ≤ n * (u * n) := Nat.mul_le_mul a3 hP
      _ = u * (n * n) := by ring
  generalize hW : (n + 1) * (n + 1) = W
  have hW1 : n * n ≤ W := by rw [← hW]; nlinarith
  have hW2 : n ≤ W := le_trans (Nat.le_mul_self n) hW1
  have hW3 : 1 ≤ W := le_trans hn hW2
  have b1 : u * (n * n) ≤ u * W := Nat.mul_le_mul_left u hW1
  have b2 : u * n ≤ u * W := Nat.mul_le_mul_left u hW2
  have b3 : c0 * n ≤ c0 * W := Nat.mul_le_mul_left c0 hW2
  have b4 : 1 ≤ u * W := Nat.mul_le_mul hu hW3
  have b5 : W ≤ u * W := Nat.le_mul_of_pos_left W hu
  have b6 : n * nSub ≤ 64 * (n * n) := by
    calc n * nSub ≤ n * (64 * n) := Nat.mul_le_mul_left n hs'
      _ = 64 * (n * n) := by ring
  have e : (64 * u + c0 + 18) * W = 64 * (u * W) + c0 * W + 18 * W := by ring
  rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hK⟩ <;> linarith [Nat.zero_le (c0 * W)]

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
# Hub planner core, stage C decoder: reading the context (`ModSr2Hub2PlanQCoreCDecCtx`)

Prefix `sr2h2qccd`. Stable region facts force every cell they read as a natural number into the
region (`sr2h2qccd_mem`). `sr2h2qccd_frm`: the frame header words and the `BIN`/`MID` tables of
`Sr2h2qccFrAt` at `S` (frame at `S + 6`) and their location in `[S, R)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **A cell read as a natural number lies in the region.** -/
theorem sr2h2qccd_mem {P : (ℕ → ℤ) → Prop} {μ : ℕ → ℤ} {S R a : ℕ} (h : Sr2h2qcLoc P μ S R)
    (hP : ∀ μ'' : ℕ → ℤ, (∀ b, S ≤ b → b < R → μ'' b = μ b) → P μ'' → 0 ≤ μ'' a) :
    S ≤ a ∧ a < R := by
  by_contra hc
  have hag : ∀ b, S ≤ b → b < R → Function.update μ a (-1) b = μ b := fun b h1 h2 =>
    Function.update_of_ne (by omega) _ _
  have := hP _ hag (h _ hag)
  simp at this

/-- The pieces of a frame in memory that the decoder reads. -/
theorem sr2h2qccd_fa {numR numJ nP : ℕ} {μ : ℕ → ℤ} {OUT : ℕ} {menu : List (List IncFactor × ℕ)}
    {F : Sr2lcFrame numR numJ nP} (h : Sr2lcFrameAt μ OUT menu F) :
    ∃ BIN MID : ℕ, μ (OUT + 1) = (F.t : ℤ) ∧ μ (OUT + 4) = (F.nMid : ℤ) ∧
      μ (OUT + 5) = (BIN : ℤ) ∧ μ (OUT + 7) = (MID : ℤ) ∧ μ (OUT + 11) = (F.nOut : ℤ) ∧
      (∀ (v : Fin numR) (a : Fin nP), μ (BIN + v.val * nP + a.val) = ((F.bin (v, a)).val : ℤ)) ∧
      (∀ (v : Fin numR) (j : Fin numJ), μ (MID + v.val * numJ + j.val) = ((F.mid v j).val : ℤ)) := by
  obtain ⟨ie, BIN, ROW, MID, PHI, PCL, -, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -, htb,
    -, htm, -⟩ := h
  exact ⟨BIN, MID, c1, c4, c5, c7, c11, htb, htm⟩

/-- **The frame of region C**: header words, `BIN`/`MID` tables, locations. -/
theorem sr2h2qccd_frm {E : Sr2PlanEnv} {nSub : ℕ} {F : Sr2lcFrame E.x.n E.x.n nSub} {μ : ℕ → ℤ}
    {S R : ℕ} (hC : Sr2h2qcLoc (Sr2h2qccFrAt F S) μ S R) (hn : 0 < E.x.n) (hs : 0 < nSub) :
    ∃ BIN MID : ℕ, μ (S + 6 + 5) = (BIN : ℤ) ∧ μ (S + 6 + 7) = (MID : ℤ) ∧
      μ (S + 3) = (F.dims.ACU : ℤ) ∧ μ (S + 6 + 1) = (F.t : ℤ) ∧ μ (S + 6 + 4) = (F.nMid : ℤ) ∧
      μ (S + 6 + 11) = (F.nOut : ℤ) ∧ S + 6 + 11 < R ∧ BIN + E.x.n * nSub ≤ R ∧
      MID + E.x.n * E.x.n ≤ R ∧
      (∀ (v : Fin E.x.n) (a : Fin nSub), μ (BIN + v.val * nSub + a.val) = ((F.bin (v, a)).val : ℤ)) ∧
      (∀ (v j : Fin E.x.n), μ (MID + v.val * E.x.n + j.val) = ((F.mid v j).val : ℤ)) := by
  have fa : ∀ μ'' : ℕ → ℤ, (∀ b, S ≤ b → b < R → μ'' b = μ b) → Sr2lcFrameAt μ'' (S + 6) [F.ent] F :=
    fun μ'' hag => (hC μ'' hag).2.2.2.2.2.2
  obtain ⟨-, -, -, hACU, -, -, hfa⟩ := sr2h2qc_loc_now hC
  obtain ⟨BIN, MID, g1, g4, g5, g7, g11, hb, hm⟩ := sr2h2qccd_fa hfa
  have m5 : S ≤ S + 6 + 5 ∧ S + 6 + 5 < R := sr2h2qccd_mem hC fun μ'' hag _ => by
    obtain ⟨BIN', -, -, -, g5', -⟩ := sr2h2qccd_fa (fa μ'' hag)
    rw [g5']; positivity
  have m7 : S ≤ S + 6 + 7 ∧ S + 6 + 7 < R := sr2h2qccd_mem hC fun μ'' hag _ => by
    obtain ⟨-, MID', -, -, -, g7', -⟩ := sr2h2qccd_fa (fa μ'' hag)
    rw [g7']; positivity
  have m11 : S ≤ S + 6 + 11 ∧ S + 6 + 11 < R := sr2h2qccd_mem hC fun μ'' hag _ => by
    obtain ⟨-, -, -, -, -, -, g11', -⟩ := sr2h2qccd_fa (fa μ'' hag)
    rw [g11']; positivity
  have hT : ∀ μ'' : ℕ → ℤ, (∀ b, S ≤ b → b < R → μ'' b = μ b) →
      (∀ (v : Fin E.x.n) (a : Fin nSub), μ'' (BIN + v.val * nSub + a.val) = ((F.bin (v, a)).val : ℤ)) ∧
      (∀ (v j : Fin E.x.n), μ'' (MID + v.val * E.x.n + j.val) = ((F.mid v j).val : ℤ)) := by
    intro μ'' hag
    obtain ⟨BIN', MID', -, -, g5', g7', -, hb', hm'⟩ := sr2h2qccd_fa (fa μ'' hag)
    have eB : (BIN' : ℤ) = BIN := by rw [← g5', ← g5, hag _ m5.1 m5.2]
    have eM : (MID' : ℤ) = MID := by rw [← g7', ← g7, hag _ m7.1 m7.2]
    have eB' : BIN' = BIN := by exact_mod_cast eB
    have eM' : MID' = MID := by exact_mod_cast eM
    subst eB' eM'
    exact ⟨hb', hm'⟩
  have hlast : ∀ k l : ℕ, 0 < k → 0 < l → (k - 1) * l + (l - 1) + 1 = k * l := by
    intro k l hk hl
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have mB := sr2h2qccd_mem (a := BIN + (E.x.n - 1) * nSub + (nSub - 1)) hC fun μ'' hag _ => by
    rw [(hT μ'' hag).1 ⟨E.x.n - 1, by omega⟩ ⟨nSub - 1, by omega⟩]; positivity
  have mM := sr2h2qccd_mem (a := MID + (E.x.n - 1) * E.x.n + (E.x.n - 1)) hC fun μ'' hag _ => by
    rw [(hT μ'' hag).2 ⟨E.x.n - 1, by omega⟩ ⟨E.x.n - 1, by omega⟩]; positivity
  have l1 := hlast E.x.n nSub hn hs
  have l2 := hlast E.x.n E.x.n hn hn
  refine ⟨BIN, MID, g5, g7, hACU, g1, g4, g11, m11.2, by omega, by omega, hb, hm⟩

/-- **Region A**: `nSub`, the `SUB` table and their location. -/
theorem sr2h2qccd_sub {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools} {μ : ℕ → ℤ}
    {S R : ℕ} (h : Sr2h2qcLoc (Sr2h2qcSubAt A S) μ S R) :
    ∃ SUB : ℕ, μ S = (A.nSub : ℤ) ∧ μ (S + 1) = (SUB : ℤ) ∧
      (∀ j : Fin E.x.n, μ (SUB + j.val) = ((A.sub j).val : ℤ)) ∧ SUB + E.x.n ≤ R ∧
      S + 1 < R := by
  obtain ⟨SUB, -, -, e0, e1, -, -, hs, -, -⟩ := sr2h2qc_loc_now h
  have m1 : S ≤ S + 1 ∧ S + 1 < R := sr2h2qccd_mem h fun μ'' _ h => by
    obtain ⟨SUB', -, -, -, f1, -⟩ := h
    rw [f1]; positivity
  have hT : ∀ μ'' : ℕ → ℤ, (∀ b, S ≤ b → b < R → μ'' b = μ b) →
      ∀ j : Fin E.x.n, μ'' (SUB + j.val) = ((A.sub j).val : ℤ) := by
    intro μ'' hag
    obtain ⟨SUB', -, -, -, f1, -, -, fs, -, -⟩ := h μ'' hag
    have : (SUB' : ℤ) = SUB := by rw [← f1, ← e1, hag _ m1.1 m1.2]
    have h' : SUB' = SUB := by exact_mod_cast this
    subst h'
    exact fs
  have hn := A.hn
  have mS := sr2h2qccd_mem (a := SUB + (E.x.n - 1)) h fun μ'' hag _ => by
    rw [hT μ'' hag ⟨E.x.n - 1, by omega⟩]; positivity
  exact ⟨SUB, e0, e1, hs, by omega, m1.2⟩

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
# Hub planner core, stage C decoder: table functions and the address bridge (`ModSr2Hub2PlanQCoreCDecBr`)

Prefix `sr2h2qccd`. The functions `sr2h2qccdSubF`, `sr2h2qccdBinF`, `sr2h2qccdMidF` (the `SUB`,
`BIN`, `MID` tables indexed by a single natural), their table facts at a memory, and
`sr2h2qccd_adrG_eq`: the run's address `sr2h2qccdAdrG` is `sr2h2qccdAdr` of `CDecOk`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Tab

variable (M : ℕ) {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)

/-- The `SUB` table as a function. -/
def sr2h2qccdSubF (j : ℕ) : ℕ := if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0

/-- The `BIN` table as a function of `v·nSub + a`. -/
noncomputable def sr2h2qccdBinF (x : ℕ) : ℕ :=
  if h : x < E.x.n * A.nSub then
    ((sr2h2qccF M A φ).bin (⟨x / A.nSub, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm] at h; exact h)⟩,
      ⟨x % A.nSub, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h)⟩)).val else 0

/-- The `MID` table as a function of `v·n + j`. -/
noncomputable def sr2h2qccdMidF (i : ℕ) : ℕ :=
  if h : i < E.x.n * E.x.n then
    ((sr2h2qccF M A φ).mid ⟨i / E.x.n, Nat.div_lt_of_lt_mul h⟩
      ⟨i % E.x.n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h)⟩).val else 0

theorem sr2h2qccd_div_mod {a b : ℕ} (v : ℕ) (hb : a < b) : (v * b + a) / b = v ∧ (v * b + a) % b = a := by
  have hb0 : 0 < b := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb0, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem sr2h2qccd_binF_vj (v : Fin E.x.n) (a : Fin A.nSub) :
    sr2h2qccdBinF M A φ (v.val * A.nSub + a.val) = ((sr2h2qccF M A φ).bin (v, a)).val := by
  have hlt : v.val * A.nSub + a.val < E.x.n * A.nSub := by
    have := Nat.mul_le_mul_right A.nSub (Nat.succ_le_of_lt v.isLt)
    rw [Nat.succ_mul] at this; have := a.isLt; omega
  obtain ⟨h1, h2⟩ := sr2h2qccd_div_mod v.val a.isLt
  unfold sr2h2qccdBinF
  rw [dif_pos hlt]
  have e1 : (⟨(v.val * A.nSub + a.val) / A.nSub, Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm A.nSub E.x.n]; exact hlt)⟩ : Fin E.x.n) = v := Fin.ext h1
  have e2 : (⟨(v.val * A.nSub + a.val) % A.nSub, Nat.mod_lt _ (by
    have := a.isLt; omega)⟩ : Fin A.nSub) = a := Fin.ext h2
  simp only [e1, e2]

theorem sr2h2qccd_midF_vj (v j : Fin E.x.n) :
    sr2h2qccdMidF M A φ (v.val * E.x.n + j.val) = ((sr2h2qccF M A φ).mid v j).val := by
  have hlt : v.val * E.x.n + j.val < E.x.n * E.x.n := by
    have := Nat.mul_le_mul_right E.x.n (Nat.succ_le_of_lt v.isLt)
    rw [Nat.succ_mul] at this; have := j.isLt; omega
  obtain ⟨h1, h2⟩ := sr2h2qccd_div_mod v.val j.isLt
  unfold sr2h2qccdMidF
  rw [dif_pos hlt]
  have e1 : (⟨(v.val * E.x.n + j.val) / E.x.n, Nat.div_lt_of_lt_mul hlt⟩ : Fin E.x.n) = v :=
    Fin.ext h1
  have e2 : (⟨(v.val * E.x.n + j.val) % E.x.n, Nat.mod_lt _ (by have := j.isLt; omega)⟩ :
      Fin E.x.n) = j := Fin.ext h2
  simp only [e1, e2]

/-- A cell index splits as `v·m + a`. -/
theorem sr2h2qccd_split {x m k : ℕ} (hx : x < k * m) :
    ∃ (v a : ℕ), v < k ∧ a < m ∧ x = v * m + a :=
  ⟨x / m, x % m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm] at hx; exact hx),
    Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx),
    by have := Nat.div_add_mod x m; rw [Nat.mul_comm] at this; omega⟩

/-- **The run's address is the scatter address of `CDecOk`.** -/
theorem sr2h2qccd_adrG_eq (i : ℕ) (hi : i < E.x.n * E.x.n) :
    sr2h2qccdAdrG E.x.n A.nSub (sr2h2qccdK0 M A φ) ((sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t)
      (sr2h2qccF M A φ).nMid (sr2h2qccdNeI (rootInstOfListInst E.x E.w))
      (sr2h2qccdSubF A) (sr2h2qccdBinF M A φ) (sr2h2qccdMidF M A φ) i =
      sr2h2qccdAdr M A φ i := by
  obtain ⟨v, j, rfl⟩ := sr2h2qccd_adr_split A.hn hi
  rw [sr2h2qccd_adr_vj]
  obtain ⟨h1, h2⟩ := sr2h2qccd_div_mod v.val j.isLt
  unfold sr2h2qccdAdrG
  have hs : sr2h2qccdSubF A j.val = (A.sub j).val := by
    unfold sr2h2qccdSubF; rw [dif_pos j.isLt]
  rw [sr2h2qccd_neI_vj, h1, h2, hs, sr2h2qccd_binF_vj, sr2h2qccd_midF_vj]
  by_cases hne : ((rootInstOfListInst E.x E.w).L v j).Nonempty <;> simp [hne]
end Tab

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage C decoder: the top run (`ModSr2Hub2PlanQCoreCDecTop`)

Prefix `sr2h2qccd`. `sr2h2qccd_top`: the contract `Sr2h2qccSpecDec` for fixed `A, φ`, given the size
bounds as hypotheses.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Tab2

variable (M : ℕ) {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)

/-- The table `BIN` entries are below `nBin`. -/
theorem sr2h2qccd_binF_lt (x : ℕ) (hx : x < E.x.n * A.nSub) :
    sr2h2qccdBinF M A φ x < (sr2h2qccF M A φ).nOut * (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t := by
  obtain ⟨v, a, hv, ha, rfl⟩ := sr2h2qccd_split hx
  have := sr2h2qccd_binF_vj M A φ ⟨v, hv⟩ ⟨a, ha⟩
  simp only at this
  rw [this, ← sr2h2qccd_nBin]
  exact ((sr2h2qccF M A φ).bin _).isLt

/-- The table `MID` entries are below `nMid`. -/
theorem sr2h2qccd_midF_lt (i : ℕ) (hi : i < E.x.n * E.x.n) :
    sr2h2qccdMidF M A φ i < (sr2h2qccF M A φ).nMid := by
  obtain ⟨v, a, hv, ha, rfl⟩ := sr2h2qccd_split hi
  have := sr2h2qccd_midF_vj M A φ ⟨v, hv⟩ ⟨a, ha⟩
  simp only at this
  rw [this]
  exact ((sr2h2qccF M A φ).mid _ _).isLt

/-- The `SUB` entries are below `nSub`. -/
theorem sr2h2qccd_subF_lt (j : ℕ) (hj : j < E.x.n) : sr2h2qccdSubF A j < A.nSub := by
  unfold sr2h2qccdSubF; rw [dif_pos hj]; exact (A.sub _).isLt

/-- **The decoded address bound without the emptiness test.** -/
theorem sr2h2qccd_res_le (i : ℕ) (hi : i < E.x.n * E.x.n) :
    sr2h2qccdBinF M A φ (i / E.x.n * A.nSub + sr2h2qccdSubF A (i % E.x.n)) /
        (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t * (sr2h2qccF M A φ).nMid +
      sr2h2qccdMidF M A φ i ≤ sr2h2qccdK0 M A φ := by
  obtain ⟨v, j, rfl⟩ := sr2h2qccd_adr_split A.hn hi
  obtain ⟨h1, h2⟩ := sr2h2qccd_div_mod v.val j.isLt
  rw [h1, h2]
  have hs : sr2h2qccdSubF A j.val = (A.sub j).val := by
    unfold sr2h2qccdSubF; rw [dif_pos j.isLt]
  rw [hs, sr2h2qccd_binF_vj, sr2h2qccd_midF_vj]
  have hb := sr2h2qccd_bin_div_lt M A φ (v, A.sub j)
  have hm := ((sr2h2qccF M A φ).mid v j).isLt
  show _ ≤ (sr2h2qccF M A φ).nOut * (sr2h2qccF M A φ).nMid
  have := Nat.mul_le_mul_right (sr2h2qccF M A φ).nMid (Nat.succ_le_of_lt hb)
  rw [Nat.succ_mul] at this
  omega

end Tab2


section Top

variable (M : ℕ) {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)

/-- The size bounds the run needs, as one proposition. -/
def Sr2h2qccdZ (Z : ℕ) : Prop :=
  E.x.q ≤ Z ∧ E.x.n * E.x.n ≤ Z ∧ A.nSub ≤ Z ∧ (sr2h2qccF M A φ).dims.ACU ≤ Z ∧
    (sr2h2qccF M A φ).t + 1 ≤ Z ∧ (sr2h2qccF M A φ).nMid ≤ Z ∧ sr2h2qccdK0 M A φ ≤ Z ∧
    E.x.n * A.nSub ≤ Z ∧ (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t ≤ Z ∧
    (sr2h2qccF M A φ).nOut * (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t ≤ Z

/-- The scatter depends on the addresses of the rounds below `m` only. -/
theorem sr2h2qccd_sc_adr (n : ℕ) (a b : ℕ → ℕ) (c0 : ℕ → ℤ) :
    ∀ m, (∀ i < m, a i = b i) → ∀ x, sr2lake3Sc n a c0 m x = sr2lake3Sc n b c0 m x := by
  intro m
  induction m with
  | zero => intro _ x; rfl
  | succ m ih =>
    intro h x
    simp only [sr2lake3Sc]
    rw [h m (Nat.lt_succ_self m), ih (fun i hi => h i (by omega)) x]

set_option maxHeartbeats 8000000 in
/-- **The decoder stage at fixed `A, φ`.** -/
theorem sr2h2qccd_top (hM : 10 ^ 98 ≤ M) {N0 : ℕ} {planNeed : List ℕ → Need}
    (hOk : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E) {Prog : Program}
    {i d iF iNe iSc iDe iX1 iX2 iDiv iPow iLog : ℕ} {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools}
    {μ0 : ℕ → ℤ} (hpre : Sr2PlanCallPre E d nPools POOL_IN p μ0) (hBASE : E.PLAN_SCR ≤ BASE)
    (hp : Prog[i]? = some (sr2h2qccdBody iF iNe iSc iDe))
    (hF : Prog[iF]? = some sr2lbFill) (hNe : Prog[iNe]? = some sr2h2qccdNeBody)
    (hSc : Prog[iSc]? = some (sr2lake3ScatBody iX1))
    (hDe : Prog[iDe]? = some (sr2lake3FillBody iX2))
    (hX1 : Prog[iX1]? = some (sr2lake3XBody iDiv iPow iLog sr2h2qccdSE))
    (hX2 : Prog[iX2]? = some (sr2lake3XBody iDiv iPow iLog sr2h2qccdDE))
    (hdiv : Prog[iDiv]? = some srDivNatBody) (hpow : Prog[iPow]? = some paPow2Body)
    (hlog : Prog[iLog]? = some srLog2Body)
    {T ext Z : ℕ} {nd : Need} {μ : ℕ → ℤ} {RA RB R1 : ℕ}
    (ctx : Sr2h2qcCtxB M E p BASE μ0 μ RA RB A φ) (hRB : RB + 3 ≤ R1)
    (hFr : Sr2h2qcLoc (Sr2h2qccFrAt (sr2h2qccF M A φ) (RB + 3)) μ (RB + 3) R1)
    (hnd : nd.Ok E.lim R1 (d + 3))
    (hcells : sr2h2qccdK0 M A φ + 1 + E.x.n * E.x.n + 12 + sr2h2qccdD ≤ nd.cells)
    (hword : 16 * (2 * Z + 2) ≤ nd.word) (hdep : 6 ≤ nd.depth)
    (hext : sr2h2qccdK0 M A φ + 1 + E.x.n * E.x.n + 12 ≤ ext)
    (hZ : Sr2h2qccdZ M A φ Z) (hACU : 1 ≤ (sr2h2qccF M A φ).dims.ACU)
    (hT : sr2h2qccdBodyT E.x.n (E.csr.lOff (E.x.n * E.x.n)) (sr2h2qccdK0 M A φ) Z
      ((sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t) (sr2h2qccF M A φ).t ≤ T) :
    Meets E.lim Prog i (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, R1]) μ T fun r μ' =>
      ∃ R2 : ℕ, Sr2h2qcRet R1 ext μ r μ' R2 ∧ Sr2h2qcLoc (Sr2h2qccDecAt M A φ R1) μ' R1 R2 := by
  obtain ⟨hqZ, hNZ, hnSZ, hP0Z, httZ, hnMZ, hK0Z, hnsZ, hpowZ, hbnZ⟩ := hZ
  have hn := A.hn
  have hA := ctx.1
  have hAok := hA.2.1
  obtain ⟨SUB, e0, e1, hsubv, hSUBlt, hS1⟩ := sr2h2qccd_sub hA.2.2.2
  obtain ⟨BIN, MID, g5, g7, g3, g1, g4, g11, m11, aBI, aMI, hbv, hmv⟩ :=
    sr2h2qccd_frm hFr hn (A.sub ⟨0, hn⟩).pos
  have hlay := hOk.hcsrLay
  have hl1 := hOk.hl1
  have hl2 := hOk.hl2
  have hl3 := hOk.hl3
  have hl4 := hOk.hl4
  have hl5 := hOk.hl5
  have hl6 := hOk.hl6
  have hl7 := hOk.hl7
  have hTB : E.ctx.TALLY_CTX + 32 ≤ BASE := by omega
  have hstat : ∀ a, a < E.ctx.TALLY_CTX + 32 → μ a = E.μ2 a := fun a ha => by
    rw [hA.1 a (by omega)]; exact hpre.2.2.2.1 a ((hOk.hstat a).2 ha)
  have o1 := hA.2.2.1
  have o2 := ctx.2.1
  have hsp : R1 + sr2h2qccdK0 M A φ + 1 + E.x.n * E.x.n + 12 + sr2h2qccdD ≤ E.lim.space := by
    have := hnd.cells; omega
  have hZW : ((16 * (2 * Z + 2) : ℕ) : ℤ) ≤ E.lim.word :=
    le_trans (by exact_mod_cast hword) hnd.word
  have hfr : sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, R1] =
      [(E.ctx.TALLY_CTX : ℤ), nPools, POOL_IN, BASE, RA, RB, R1] := by
    simp [sr2h2qcArgs]
  have e11 : μ (BASE + 5) = (A.nSub : ℤ) := by rw [e0]
  have e12 : μ (BASE + 6) = (SUB : ℤ) := e1
  have e13 : μ (RB + 6) = ((sr2h2qccF M A φ).dims.ACU : ℤ) := g3
  have e14 : μ (RB + 10) = ((sr2h2qccF M A φ).t : ℤ) := g1
  have e15 : μ (RB + 13) = ((sr2h2qccF M A φ).nMid : ℤ) := g4
  have e16 : μ (RB + 14) = (BIN : ℤ) := g5
  have e17 : μ (RB + 16) = (MID : ℤ) := g7
  have e18 : μ (RB + 20) = ((sr2h2qccF M A φ).nOut : ℤ) := g11
  have hsT : ∀ j < E.x.n, μ (SUB + j) = (sr2h2qccdSubF A j : ℕ) := fun j hj => by
    have := hsubv ⟨j, hj⟩
    unfold sr2h2qccdSubF; rw [dif_pos hj]; exact this
  have hbT : ∀ x < E.x.n * A.nSub, μ (BIN + x) = (sr2h2qccdBinF M A φ x : ℕ) := fun x hx => by
    obtain ⟨v, a, hv, ha, rfl⟩ := sr2h2qccd_split hx
    rw [← Nat.add_assoc, hbv ⟨v, hv⟩ ⟨a, ha⟩, sr2h2qccd_binF_vj M A φ ⟨v, hv⟩ ⟨a, ha⟩]
  have hmT : ∀ i < E.x.n * E.x.n, μ (MID + i) = (sr2h2qccdMidF M A φ i : ℕ) := fun x hx => by
    obtain ⟨v, a, hv, ha, rfl⟩ := sr2h2qccd_split hx
    rw [← Nat.add_assoc, hmv ⟨v, hv⟩ ⟨a, ha⟩, sr2h2qccd_midF_vj M A φ ⟨v, hv⟩ ⟨a, ha⟩]
  have hbody := sr2h2qccd_body_meets (d := d + 3) hOk hp hF hNe hSc hDe hX1 hX2 hdiv hpow hlog
    (nPools := nPools) (POOL_IN := POOL_IN) (BASE := BASE) (RA := RA) (RB := RB) (R1 := R1)
    (μ := μ) hstat (nSub := A.nSub) (SUB := SUB) (ACU := (sr2h2qccF M A φ).dims.ACU)
    (t := (sr2h2qccF M A φ).t) (nMid := (sr2h2qccF M A φ).nMid) (BIN := BIN) (MID := MID)
    (nOut := (sr2h2qccF M A φ).nOut) (K0 := sr2h2qccdK0 M A φ) (Z := Z) rfl
    e11 e12 e13 e14 e15 e16 e17 e18 (by omega) (by omega) (by omega) hnd.space (by have := hnd.depth; omega)
    hsp hZW hqZ hn hACU (sr2h2qccdSubF A) (sr2h2qccdBinF M A φ) (sr2h2qccdMidF M A φ)
    hsT hbT hmT (by omega) aBI aMI (le_trans (Nat.le_mul_self _) hNZ) hNZ hnSZ hP0Z httZ hnMZ hK0Z hnsZ hpowZ
    (fun j hj => sr2h2qccd_subF_lt A j hj)
    (fun x hx => le_trans (sr2h2qccd_binF_lt M A φ x hx).le hbnZ)
    (fun x hx => le_trans (sr2h2qccd_midF_lt M A φ x hx).le hnMZ)
    (fun i hi => le_trans (sr2h2qccd_res_le M A φ i hi) hK0Z)
    (fun i hi => by rw [sr2h2qccd_adrG_eq M A φ i hi]; exact sr2h2qccd_adr_le M A φ i)
  rw [hfr]
  refine (hbody.mono hT ?_)
  rintro r μ' ⟨hr, hlo, hx⟩
  refine ⟨R1 + sr2h2qccdK0 M A φ + 1 + E.x.n * E.x.n + 12, ⟨hr, by omega, by omega, fun a ha => hlo a ha⟩, ?_⟩
  intro μ'' hag c hc m
  have hm := m.isLt
  have hx' : c * (sr2h2qccF M A φ).nMid + m.val < sr2h2qccdK0 M A φ := by
    show c * (sr2h2qccF M A φ).nMid + m.val < (sr2h2qccF M A φ).nOut * (sr2h2qccF M A φ).nMid
    have := Nat.mul_le_mul_right (sr2h2qccF M A φ).nMid (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul] at this; omega
  rw [Nat.add_assoc, hag _ (by omega) (by omega), hx _ hx']
  have hv := sr2h2qccd_dec_val M A φ hM hAok hc m
  rw [← hv]
  unfold sr2h2qccdDecV
  rw [sr2h2qccd_sc_adr _ _ (sr2h2qccdAdr M A φ) _ _ (fun i hi => sr2h2qccd_adrG_eq M A φ i hi)]

end Top

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage C decoder: the library (`ModSr2Hub2PlanQCoreCDecLib`)

Prefix `sr2h2qccd`. `sr2h2qccd_lib : 10^12 ≤ M → Sr2h2qccdSz M → Sr2h2qcLib (Sr2h2qccSpecDec M)`.
Code `[body, fill, ne, scat, fillB, XSE, XDE, div, pow2, log2]`, entry `0`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light ThreeSumApsp

def sr2h2qccdCode (o : ℕ) : List Stmt :=
  [sr2h2qccdBody (o + 1) (o + 2) (o + 3) (o + 4), sr2lbFill, sr2h2qccdNeBody,
    sr2lake3ScatBody (o + 5), sr2lake3FillBody (o + 6),
    sr2lake3XBody (o + 7) (o + 8) (o + 9) sr2h2qccdSE,
    sr2lake3XBody (o + 7) (o + 8) (o + 9) sr2h2qccdDE, srDivNatBody, paPow2Body, srLog2Body]

/-- The need of the decoder stage at the size constant `c0`. -/
def sr2h2qccdNeed (c0 : ℕ) (ps : List ℕ) : Need :=
  ⟨16 * (2 * sr2h2qccdZf c0 (ps.getD 0 0) + 2),
    sr2h2qccdZf c0 (ps.getD 0 0) + ps.getD 0 0 * ps.getD 0 0 + 13 + sr2h2qccdD, 6⟩

/-- The extent of the decoder stage. -/
def sr2h2qccdExt (c0 : ℕ) (ps : List ℕ) : ℕ :=
  sr2h2qccdZf c0 (ps.getD 0 0) + ps.getD 0 0 * ps.getD 0 0 + 13

theorem sr2h2qccd_getD_le (ps : List ℕ) : ps.getD 0 0 + 1 ≤ (ps.map (· + 1)).prod := by
  cases ps with
  | nil => simp
  | cons x t =>
    simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]
    have : 1 ≤ (t.map (· + 1)).prod := by
      apply List.one_le_prod_of_one_le
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, _, rfl⟩ := hy; omega
    nlinarith

/-- Both bounds in one: `Zf + n² + 13 + D ≤ (CC + 14 + D)·P²`. -/
theorem sr2h2qccd_ext_le (c0 : ℕ) (ps : List ℕ) :
    sr2h2qccdZf c0 (ps.getD 0 0) + ps.getD 0 0 * ps.getD 0 0 + 13 + sr2h2qccdD ≤
      (sr2h2qccdCC c0 + 14 + sr2h2qccdD) * (ps.map (· + 1)).prod ^ 2 := by
  have h0 := sr2h2qccd_getD_le ps
  unfold sr2h2qccdZf
  generalize (ps.map (· + 1)).prod = P at *
  generalize ps.getD 0 0 = n at *
  generalize sr2h2qccdCC c0 = k
  generalize sr2h2qccdD = D
  have h1 : (n + 1) * (n + 1) ≤ P ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul h0 h0
  have h2 : n * n ≤ P ^ 2 := le_trans (Nat.mul_le_mul (by omega) (by omega)) h1
  have h3 : 1 ≤ P ^ 2 := le_trans (by nlinarith) h1
  have h4 := Nat.mul_le_mul_left k h1
  nlinarith

theorem sr2h2qccd_need_poly (c0 : ℕ) : PolyNeedN (sr2h2qccdNeed c0) := by
  refine ⟨32 * (sr2h2qccdCC c0 + 14 + sr2h2qccdD) + 32, 2, fun ps => ?_⟩
  have h := sr2h2qccd_ext_le c0 ps
  have hlt : 32 * (sr2h2qccdCC c0 + 14 + sr2h2qccdD) + 32 <
      2 ^ (32 * (sr2h2qccdCC c0 + 14 + sr2h2qccdD) + 32) := Nat.lt_two_pow_self
  have hP : 1 ≤ (ps.map (· + 1)).prod ^ 2 := by
    have := sr2h2qccd_getD_le ps
    exact Nat.one_le_pow _ _ (by omega)
  unfold polyBound sr2h2qccdNeed
  generalize (ps.map (· + 1)).prod ^ 2 = Q at *
  generalize 2 ^ (32 * (sr2h2qccdCC c0 + 14 + sr2h2qccdD) + 32) = B at *
  generalize sr2h2qccdZf c0 (ps.getD 0 0) = Z at *
  generalize sr2h2qccdCC c0 + 14 + sr2h2qccdD = K at *
  simp only
  have h1 : Z + 1 ≤ K * Q := by omega
  have h2 : 32 * K + 32 ≤ B := hlt.le
  have h3 : (32 * K + 32) * Q ≤ B * Q := Nat.mul_le_mul_right Q h2
  have h4 : K * Q ≥ 1 := le_trans (by omega) h1
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

set_option maxHeartbeats 8000000 in
/-- **The library.** -/
theorem sr2h2qccd_lib {M : ℕ} (hM : 10 ^ 98 ≤ M) (hSz : Sr2h2qccdSz M) :
    Sr2h2qcLib (Sr2h2qccSpecDec M) := by
  obtain ⟨c0, N1, hSz⟩ := hSz
  refine ⟨sr2h2qccdCode, 0, N1, 80000 * ((sr2h2qccdCC c0 + c0 + 8) * (sr2h2qccdCC c0 + c0 + 8)) *
    (2 ^ c0 + 17), 2, 27 / 10, sr2h2qccdNeed c0, sr2h2qccdExt c0, sr2h2qccd_need_poly c0,
    ⟨sr2h2qccdCC c0 + 14 + sr2h2qccdD, 2, fun ps => ?_⟩, by norm_num, by norm_num, ?_⟩
  · have h := sr2h2qccd_ext_le c0 ps
    have hlt : sr2h2qccdCC c0 + 14 + sr2h2qccdD < 2 ^ (sr2h2qccdCC c0 + 14 + sr2h2qccdD) :=
      Nat.lt_two_pow_self
    have hP : 1 ≤ (ps.map (· + 1)).prod ^ 2 := by
      have := sr2h2qccd_getD_le ps
      exact Nat.one_le_pow _ _ (by omega)
    unfold polyBound sr2h2qccdExt
    generalize (ps.map (· + 1)).prod ^ 2 = Q at *
    generalize 2 ^ (sr2h2qccdCC c0 + 14 + sr2h2qccdD) = B at *
    generalize sr2h2qccdCC c0 + 14 + sr2h2qccdD = K at *
    have h3 := Nat.mul_le_mul_right Q hlt.le
    omega
  intro Prog o hAt planNeed E hOk d nPools POOL_IN BASE p μ0 hpre hBASE
  have q0 : Prog[o + 0]? = some (sr2h2qccdBody (o + 1) (o + 2) (o + 3) (o + 4)) := by
    simpa [sr2h2qccdCode] using hAt 0 (by simp [sr2h2qccdCode])
  have q1 : Prog[o + 1]? = some sr2lbFill := by
    simpa [sr2h2qccdCode] using hAt 1 (by simp [sr2h2qccdCode])
  have q2 : Prog[o + 2]? = some sr2h2qccdNeBody := by
    simpa [sr2h2qccdCode] using hAt 2 (by simp [sr2h2qccdCode])
  have q3 : Prog[o + 3]? = some (sr2lake3ScatBody (o + 5)) := by
    simpa [sr2h2qccdCode] using hAt 3 (by simp [sr2h2qccdCode])
  have q4 : Prog[o + 4]? = some (sr2lake3FillBody (o + 6)) := by
    simpa [sr2h2qccdCode] using hAt 4 (by simp [sr2h2qccdCode])
  have q5 : Prog[o + 5]? = some (sr2lake3XBody (o + 7) (o + 8) (o + 9) sr2h2qccdSE) := by
    simpa [sr2h2qccdCode] using hAt 5 (by simp [sr2h2qccdCode])
  have q6 : Prog[o + 6]? = some (sr2lake3XBody (o + 7) (o + 8) (o + 9) sr2h2qccdDE) := by
    simpa [sr2h2qccdCode] using hAt 6 (by simp [sr2h2qccdCode])
  have q7 : Prog[o + 7]? = some srDivNatBody := by
    simpa [sr2h2qccdCode] using hAt 7 (by simp [sr2h2qccdCode])
  have q8 : Prog[o + 8]? = some paPow2Body := by
    simpa [sr2h2qccdCode] using hAt 8 (by simp [sr2h2qccdCode])
  have q9 : Prog[o + 9]? = some srLog2Body := by
    simpa [sr2h2qccdCode] using hAt 9 (by simp [sr2h2qccdCode])
  intro μ RA RB R1 A φ ctx hRB hFr hnd
  obtain ⟨hnO, hnM, hPT, ht, hA1, hA2⟩ :=
    hSz N1 planNeed E le_rfl hOk nPools p A φ ctx.1.2.1 ctx.2.2.1
  have hn : 1 ≤ E.x.n := A.hn
  have hq1 : 1 ≤ E.x.q := by
    have := hOk.hwinLo; unfold srQWinLo2 at this; have := @Nat.one_le_two_pow (srQWinExp2 E.x.n)
    omega
  have hqw : E.x.q ≤ 16 * 2 ^ (Nat.log2 E.x.n * 799647887 / 2500000000) := by
    have := hOk.hwinHi; unfold srQWinLo2 srQWinExp2 at this; exact this
  have hlo := sr2h2q_lOff_le E.csr (E.x.n * E.x.n) le_rfl
  have hqq : E.csr.lOff (E.x.n * E.x.n) ≤ E.x.n * E.x.n * E.x.q := by rw [hOk.hq]; exact hlo
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11⟩ :=
    sr2h2qccd_zb (c0 := c0) (n := E.x.n) (q := E.x.q) (nSub := A.nSub)
      (nOut := (sr2h2qccF M A φ).nOut) (nMid := (sr2h2qccF M A φ).nMid)
      (ACU := (sr2h2qccF M A φ).dims.ACU) (PT := (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t)
      (t := (sr2h2qccF M A φ).t) hn hqw ctx.1.2.1.hnSub hnO hnM hPT hA2 ht
  have hT := sr2h2qccd_time_le (n := E.x.n) (q := E.x.q) (nL := E.csr.lOff (E.x.n * E.x.n))
    (K0 := sr2h2qccdK0 M A φ) (Z := sr2h2qccdZf c0 E.x.n)
    (P0t := (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t) (t := (sr2h2qccF M A φ).t)
    (Λ := sr2h2qccdLam c0 (Nat.log2 E.x.n)) (cK := 2 ^ c0) (cΛ := sr2h2qccdCC c0 + c0 + 8)
    hn hq1 hqw hqq z11 (le_trans (Nat.le_mul_self _) z2) z2 z9
    (sr2h2qccd_Zf_log hn)
    (by unfold sr2h2qccdLam; nlinarith [Nat.zero_le (c0 * Nat.log2 E.x.n)])
    (by unfold sr2h2qccdLam; nlinarith [Nat.zero_le (c0 * Nat.log2 E.x.n)])
  have z7' : sr2h2qccdK0 M A φ ≤ sr2h2qccdZf c0 E.x.n := z7
  have hnd' : (sr2h2qccdNeed c0 [E.x.n, E.x.q, E.x.K]).Ok E.lim R1 (d + 3) := hnd
  have hcells := hnd'.cells
  refine sr2h2qccd_top M A φ hM hOk hpre hBASE q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 ctx hRB hFr hnd
    ?_ ?_ ?_ ?_ ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10⟩ hA1 hT
  · simp only [sr2h2qccdNeed, List.getD_cons_zero]; omega
  · simp only [sr2h2qccdNeed, List.getD_cons_zero]; omega
  · simp [sr2h2qccdNeed]
  · simp only [sr2h2qccdExt, List.getD_cons_zero]; omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage C decoder: the outer-bin bound without `S.OK` (`ModSr2Hub2PlanQCoreCDecSzO`)

Prefix `sr2h2qccd`. `sr2h2qccd_nOut`: `nOut ≤ 2^{⌊0.35 log₂ n⌋}` from `A.OK p` and `pe ≤ peB`
only (a copy of `sr2h2qc_nOut_done` that avoids `Sr2hpySel.OK`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qccd_exp_le (L : ℕ) :
    srDyadicExpExact L (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ≤ L * 35 / 100 := by
  have hb : sr2LSPrimaryRec.b ≤ 34 / 100 := by decide +kernel
  have h0 := sr2hr_Bstar_nonneg.1
  have h := srDyadicExpExact_mono L (a := sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (b := 35 / 100) (by positivity) (by linarith)
  have e : srDyadicExpExact L (35 / 100) = L * 7 / 20 :=
    srDyadicExpExact_of_num_den L (by norm_num [Rat.num_div_eq_of_coprime])
      (by norm_num [Rat.den_div_eq_of_coprime])
  omega

/-- `sr2hrm_test_le` with the estimator bound as a hypothesis. -/
theorem sr2h2qccd_test_le (D : Sr2hrmData) {E : Sr2PlanEnv} {M nSub : ℕ}
    (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ) (φ : Sr2lakDig (D.lay M E.x.n))
    (hpe0 : D.pe M E nSub sub srk (sr2lcDigits φ) ≤ D.Dn * D.nT M E nSub sub srk)
    (hθ : ∀ i : Fin (D.T M E nSub sub srk).length, 0 < ((D.T M E nSub sub srk).get i).2)
    (i : Fin (D.T M E nSub sub srk).length) :
    ((((D.T M E nSub sub srk).get i).1 φ : ℚ) : ℝ) ≤
      (((D.T M E nSub sub srk).get i).2 : ℝ) *
        ((D.T M E nSub sub srk).length + 1 / (D.Dn : ℝ)) := by
  have hpe : ⌊(D.Dn : ℚ) * D.potT M E nSub sub srk φ⌋₊ ≤ D.Dn * D.nT M E nSub sub srk := by
    rw [← sr2hrm_pe_full D M E nSub sub srk φ]; exact hpe0
  have hpot := sr2hrm_floor_lt D.hDn hpe
  have hle : D.tv M E nSub sub srk i φ / D.th M E nSub sub srk i ≤
      D.potT M E nSub sub srk φ :=
    Finset.single_le_sum (f := fun i => D.tv M E nSub sub srk i φ / D.th M E nSub sub srk i)
      (fun j _ => div_nonneg (D.hT M E nSub sub srk j φ) (hθ j).le) (Finset.mem_univ i)
  have hq : ((D.T M E nSub sub srk).get i).1 φ ≤
      ((D.T M E nSub sub srk).get i).2 * ((D.T M E nSub sub srk).length + 1 / (D.Dn : ℚ)) := by
    have := (div_le_iff₀ (hθ i)).1 (hle.trans hpot.le)
    rw [mul_comm]; exact this
  have h2 := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at h2
  exact h2

theorem sr2h2qccd_nOut {M : ℕ} (hM : 10 ^ 98 ≤ M) : ∃ N1 : ℕ,
    ∀ (N0 : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 →
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A), A.OK p →
      (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).pe (sr2lcDigits φ) ≤
        (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).peB →
      (sr2h2qccF M A φ).nOut ≤ 2 ^ (Nat.log2 E.x.n * 35 / 100) := by
  obtain ⟨N2, hMn⟩ := sr2hrd_means_of (sr2hrh_thr_of sr2hrj_indMeans) sr2hrn_outTh M hM
  refine ⟨max (max N2 16) (2 ^ (10 ^ 98 * M)), fun N0 planNeed E hN1 hOk nPools p A φ hA hpe => ?_⟩
  have hN2 : N2 ≤ N0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN1
  have hN16 : 16 ≤ N0 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN1
  have hnM : 2 ^ (10 ^ 98 * M) ≤ E.x.n := le_trans (le_trans (le_max_right _ _) hN1) hOk.hN0
  have hL : 10 ^ 98 * M ≤ Nat.log2 E.x.n := by
    rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by norm_num) hnM
  have hT : Sr2hrdTB M E A.sub A.srk φ := sr2h2qccd_test_le sr2hrdD A.sub A.srk φ hpe
    (hMn N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E hN2 hN16 hOk A.nSub A.sub A.srk hA.hpool).1
  have hOut : ((sr2h2qccF M A φ).nOut : ℚ) ≤ 7 * sr2hrdTh3 M E A.nSub := by
    have := sr2hrd_tb_out hT
    unfold sr2hrdOut at this
    rw [dif_pos A.hn] at this
    exact this
  have ht := (sr2hrnq_theta hM hL hA.hnSub).1
  have h32 := (sr2hrnq_theta hM hL hA.hnSub).2
  have hX : ((sr2h2qccF M A φ).nOut : ℚ) ≤
      (srExpSizeExact E.x.n (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) := by
    unfold sr2hrdTh3 at hOut
    generalize (srExpSizeExact E.x.n (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) = X at *
    generalize 2 * (sr2lagNInvS (sr2hrdLay M E.x.n) A.nSub : ℚ) *
      2 ^ (17 * (sr2hrdLay M E.x.n).mF) / 17 ^ (sr2hrdLay M E.x.n).dX = θ at *
    linarith
  have hX' : (sr2h2qccF M A φ).nOut ≤
      srExpSizeExact E.x.n (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by exact_mod_cast hX
  exact hX'.trans (Nat.pow_le_pow_right (by norm_num) (sr2h2qccd_exp_le _))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage C decoder: the size clauses (`ModSr2Hub2PlanQCoreCDecSzR`)

Prefix `sr2h2qccd`. `sr2h2qccd_sz : 10^14 ≤ M → Sr2h2qccdSz M` with `c0 = M + 1`.
Every power `(2^a)^T` with `a ≤ M·q`, `q (1 + 10^{-9}) ≤ 1`, `10^9 M T ≤ (10^9+1)(L+1) + 10^9 M` is
at most `2^{M+1} n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qccd_aT {a T L M : ℕ} {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q * (1 + 1 / 10 ^ 92) ≤ 1)
    (ha : (a : ℚ) ≤ M * q) (hT : 10 ^ 92 * (M * T) ≤ (10 ^ 92 + 1) * (L + 1) + 10 ^ 92 * M) :
    a * T ≤ L + 1 + M := by
  have hT' : (M : ℚ) * T ≤ (1 + 1 / 10 ^ 92) * (L + 1) + M := by
    have : ((10 ^ 92 * (M * T) : ℕ) : ℚ) ≤ (((10 ^ 92 + 1) * (L + 1) + 10 ^ 92 * M : ℕ) : ℚ) := by
      exact_mod_cast hT
    push_cast at this
    linarith
  have hq : q ≤ 1 := by nlinarith
  have hMT : (0 : ℚ) ≤ (M : ℚ) * T := by positivity
  have h1 : (a : ℚ) * T ≤ M * q * T := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
  have h2 : (a : ℚ) * T ≤ L + 1 + M := by
    have hL : (0 : ℚ) ≤ (L : ℚ) + 1 := by positivity
    have hM0 : (0 : ℚ) ≤ M := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hT' hq0]
  exact_mod_cast h2

theorem sr2h2qccd_pow_T {a T n M : ℕ} {q : ℚ} (hn : 1 ≤ n) (hq0 : 0 ≤ q)
    (hq1 : q * (1 + 1 / 10 ^ 92) ≤ 1) (ha : (a : ℚ) ≤ M * q)
    (hT : 10 ^ 92 * (M * T) ≤ (10 ^ 92 + 1) * (Nat.log2 n + 1) + 10 ^ 92 * M) :
    (2 ^ a) ^ T ≤ 2 ^ (M + 1) * n := by
  rw [← pow_mul]
  have h := sr2h2qccd_aT hq0 hq1 ha hT
  calc 2 ^ (a * T) ≤ 2 ^ (Nat.log2 n + 1 + M) := Nat.pow_le_pow_right (by norm_num) h
    _ = 2 ^ (M + 1) * 2 ^ Nat.log2 n := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (M + 1) * n := Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))


theorem sr2h2qccd_t_le (M n : ℕ) (hM : 0 < M) : sr2hplT M n ≤ Nat.log2 n + 1 := by
  have hbw := sr2hpl_bw_pos hM
  have hnB : sr2hplNB M n ≤ Nat.log2 n + 1 := by
    unfold sr2hplNB
    rw [Nat.add_div_right _ hbw]
    have := Nat.div_le_self (Nat.log2 n) (sr2hplBw M)
    omega
  have h1 : 1 ≤ sr2hplNB M n := by
    unfold sr2hplNB
    exact (Nat.le_div_iff_mul_le hbw).2 (by omega)
  unfold sr2hplT
  exact max_le (by omega) ((Nat.div_le_self _ _).trans hnB)

section Main

variable {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ}

theorem sr2h2qccd_rootDims (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A) (ks : List ℕ)
    (he : (sr2h2qccDat M A φ).ent = sr2hbRootEnt M ks) :
    (sr2h2qccF M A φ).dims = incDimsPow (ShareDims.ofAxes sr2hplA M) ks.sum := by
  show incMixDims (sr2h2qccDat M A φ).ent.1 (sr2h2qccDat M A φ).ent.2 = _
  rw [he]; exact (sr2hr_rootEnt_dims (sr2hpl_menu M) ks).1

theorem sr2h2qccd_nMid_eq (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A) :
    (sr2h2qccF M A φ).nMid = (sr2h2qccDat M A φ).pts.nMP *
      (sr2h2qccF M A φ).dims.ABU ^ (sr2h2qccF M A φ).t := by
  show _ * (sr2lnkfB _).prod ^ _ = _
  rw [(sr2lnkf_prods _).2.1]
  rfl

end Main

set_option maxHeartbeats 4000000 in
/-- **The size clauses of the decoder stage.** -/
theorem sr2h2qccd_sz {M : ℕ} (hM : 10 ^ 98 ≤ M) : Sr2h2qccdSz M := by
  obtain ⟨N1, hN1⟩ := sr2h2qccd_nOut (M := M) (by omega)
  refine ⟨M + 1, N1, fun N0 planNeed E hN hOk nPools p A φ hA hpe => ?_⟩
  have hO := hN1 N0 planNeed E hN hOk nPools p A φ hA hpe
  have hn : 1 ≤ E.x.n := A.hn
  obtain ⟨ks, he, -, -, hlog, hup, -, -⟩ := sr2hpl_ent' (by omega) (sr2hrt_fac M) (sr2hpl_menu M)
    (sr2hrt_nO_le M) (sr2hrt_apt_le M) (φ : Sr2lakDig (sr2hrdLay M E.x.n))
  have hd := sr2h2qccd_rootDims A φ ks he
  have ht : (sr2h2qccF M A φ).t = sr2hplT M E.x.n := rfl
  have htp := sr2hpl_t_pos M E.x.n
  have htl := sr2h2qccd_t_le M E.x.n (by omega)
  obtain ⟨-, hw, hl', hm, hdd⟩ := sr2hrnn_A_fields
  have hup' : 10 ^ 92 * (M * (sr2hplT M E.x.n * ks.sum)) ≤
      (10 ^ 92 + 1) * (Nat.log2 E.x.n + 1) + 10 ^ 92 * M := hup
  have hfl : ∀ q : ℚ, 0 ≤ q → q * (1 + 1 / 10 ^ 92) ≤ 1 →
      (2 ^ ⌊(M : ℚ) * q⌋₊) ^ ((sr2h2qccF M A φ).t * ks.sum) ≤ 2 ^ (M + 1) * E.x.n :=
    fun q h0 h1 => sr2h2qccd_pow_T hn h0 h1 (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) h0))
      hup'
  have hACU : (sr2h2qccF M A φ).dims.ACU =
      (2 ^ ⌊(M : ℚ) * (sr2hplA.r - sr2hplA.d)⌋₊) ^ ks.sum := by rw [hd]; rfl
  have hAB : (sr2h2qccF M A φ).dims.AB =
      (2 ^ ⌊(M : ℚ) * (sr2hplA.w - sr2hplA.m)⌋₊) ^ ks.sum := by rw [hd]; rfl
  have hABU : (sr2h2qccF M A φ).dims.ABU = (2 ^ ⌊(M : ℚ) * sr2hplA.m⌋₊) ^ ks.sum := by
    rw [hd]; rfl
  have hacu : (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t ≤ 2 ^ (M + 1) * E.x.n := by
    rw [hACU, ← pow_mul, mul_comm ks.sum]
    refine hfl _ ?_ ?_ <;> rw [hl', hdd] <;> norm_num
  have hacu1 : 1 ≤ (sr2h2qccF M A φ).dims.ACU := by
    rw [hACU]; exact Nat.one_le_pow _ _ (Nat.one_le_two_pow)
  have hmp : (sr2h2qccDat M A φ).pts.nMP ≤ (sr2h2qccF M A φ).dims.AB ^ (sr2h2qccF M A φ).t :=
    sr2h2qccm_hMP (E := E) (nPools := nPools) hM A φ
  have hmid : (sr2h2qccF M A φ).nMid ≤ 2 ^ (M + 1) * E.x.n := by
    rw [sr2h2qccd_nMid_eq]
    refine le_trans (Nat.mul_le_mul hmp le_rfl) ?_
    have e : ((2 ^ ⌊(M : ℚ) * (sr2hplA.w - sr2hplA.m)⌋₊) ^ ks.sum) ^ (sr2h2qccF M A φ).t *
        ((2 ^ ⌊(M : ℚ) * sr2hplA.m⌋₊) ^ ks.sum) ^ (sr2h2qccF M A φ).t =
        (2 ^ (⌊(M : ℚ) * (sr2hplA.w - sr2hplA.m)⌋₊ + ⌊(M : ℚ) * sr2hplA.m⌋₊)) ^
          ((sr2h2qccF M A φ).t * ks.sum) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
      congr 1; ring
    rw [hAB, hABU, e]
    refine sr2h2qccd_pow_T (q := sr2hplA.w) hn ?_ ?_ ?_ hup'
    · rw [hw]; norm_num
    · rw [hw]; norm_num
    · have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (by rw [hw, hm]; norm_num :
        (0 : ℚ) ≤ sr2hplA.w - sr2hplA.m))
      have h2 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (by rw [hm]; norm_num :
        (0 : ℚ) ≤ sr2hplA.m))
      push_cast
      nlinarith
  refine ⟨hO, hmid, hacu, ?_, hacu1, ?_⟩
  · exact le_trans htl (Nat.le_mul_of_pos_left _ (by omega))
  · exact le_trans (Nat.le_self_pow (by omega) _) hacu


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage C decoder: done (`ModSr2Hub2PlanQCoreCDecDone`)
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcc_dec_done : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLib (Sr2h2qccSpecDec M) :=
  fun M hM => sr2h2qccd_lib (by omega) (sr2h2qccd_sz hM)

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
# Hub planner core, stage B: the potential expression (`ModSr2Hub2PlanQCoreBPeEx`)

Prefix `sr2h2qcBpx`. The last step of the potential procedure is one `sr2lnkrex` expression
`sr2h2qcBpxE` with arguments (levels)

  `0 A₀, 1 A₀[], 2 A₁, 3 A₁[], 4 AI, 5 AX, 6 LAY, 7 SC`

(block at `SC`, argument `7`). It loads `nB = LAY[0]` and the five scalars at
`S₀ = LAY + 28 + 18 nB`, forms the four fractions of `sr2h2qcBF` and the capped value
`sr2lnkreVal 1 5 f 4` (the division runs only when `P < 5 Q`, so its quotient is `< 5`).

* `sr2h2qcBpx_ev`: the value is `sr2lnkreVal 1 5 (sr2h2qcBpxF …) 4`;
* `sr2h2qcBpx_ok`: the safety `sr2lnkrexOk` from bounds `≤ G` of the inputs and
  `10 (3 (G+1)^3 + 1)^5 ≤ W`;
* `sr2h2qcBpx_T`: the time is at most `1500`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- **The potential expression.** -/
def sr2h2qcBpxE : Sr2lnkrexE :=
  lett (add (add (v 6) (c 28)) (mul (c 18) (ld (v 6)))) <|
  lett (ld (v 8)) <|
  lett (ld (add (v 8) (c 1))) <|
  lett (ld (add (v 8) (c 2))) <|
  lett (ld (add (v 8) (c 3))) <|
  lett (ld (add (v 8) (c 4))) <|
  lett (lt (v 1) (c 1) (c 1) (v 1)) <|
  lett (lt (v 3) (c 1) (c 1) (v 3)) <|
  lett (mul (c 9) (v 4)) <|
  lett (add (mul (v 11) (v 13)) (mul (mul (v 9) (v 10)) (add (v 13) (v 5)))) <|
  lett (mul (add (v 11) (mul (mul (c 2) (v 9)) (v 10))) (v 13)) <|
  lett (add (mul (c 0) (v 14)) (mul (v 0) (c 1))) <|
  lett (mul (c 1) (v 14)) <|
  lett (add (mul (v 19) (v 15)) (mul (v 2) (v 20))) <|
  lett (mul (v 20) (v 15)) <|
  lett (add (mul (v 21) (v 12)) (mul (v 16) (v 22))) <|
  lett (mul (v 22) (v 12)) <|
  lett (add (mul (v 23) (v 18)) (mul (v 17) (v 24))) <|
  lett (mul (v 24) (v 18)) <|
  lt (mul (c 1) (v 25)) (mul (c 5) (v 26)) (div (mul (c 1) (v 25)) (v 26)) (c 5)

/-- The four fractions from the raw inputs (`s₀ … s₄` the scalars). -/
def sr2h2qcBpxF (a0 e0 a1 e1 ai ax s0 s1 s2 s3 s4 : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a0, max 1 e0)
  | 1 => (a1, max 1 e1)
  | 2 => (9 * ai, s3)
  | _ => (s2 * s4 + s0 * s1 * (s4 + ax), (s2 + 2 * s0 * s1) * s4)

theorem sr2h2qcBpx_max (x : ℕ) : (if x < 1 then 1 else x) = max 1 x := by
  split_ifs with h <;> omega

/-- The memory facts read by the expression. -/
structure Sr2h2qcBpxMem (ν : ℕ → ℤ) (LAY nB s0 s1 s2 s3 s4 : ℕ) : Prop where
  h0 : ν LAY = nB
  h1 : ν (LAY + 28 + 18 * nB) = s0
  h2 : ν (LAY + 28 + 18 * nB + 1) = s1
  h3 : ν (LAY + 28 + 18 * nB + 2) = s2
  h4 : ν (LAY + 28 + 18 * nB + 3) = s3
  h5 : ν (LAY + 28 + 18 * nB + 4) = s4

set_option maxHeartbeats 4000000 in
theorem sr2h2qcBpx_ev {ν : ℕ → ℤ} {a0 e0 a1 e1 ai ax LAY SC nB s0 s1 s2 s3 s4 : ℕ}
    (hm : Sr2h2qcBpxMem ν LAY nB s0 s1 s2 s3 s4) :
    sr2lnkrexEv ν sr2h2qcBpxE [a0, e0, a1, e1, ai, ax, LAY, SC] =
      sr2lnkreVal 1 5 (sr2h2qcBpxF a0 e0 a1 e1 ai ax s0 s1 s2 s3 s4) 4 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hm
  have e1' : (ν LAY).toNat = nB := by rw [h0]; simp
  have e2' : ν (LAY + 28 + 18 * nB) = s0 := h1
  simp only [sr2h2qcBpxE, sr2lnkrexEv, List.getD_cons_succ, List.getD_cons_zero,
    List.cons_append, List.nil_append, e1', h1, h2, h3, h4, h5, Int.toNat_natCast,
    sr2h2qcBpx_max]
  simp only [sr2lnkreVal, sr2lnkreF, sr2lnkreStep, sr2h2qcBpxF]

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
# Hub planner core, stage B: safety and time of the potential expression (`ModSr2Hub2PlanQCoreBPeOk`)

Prefix `sr2h2qcBpo`. **`sr2h2qcBpo_okT`**: if the inputs and scalars are `≤ G`, the loaded
addresses lie below the block `PB ≤ S`, `S ≤ W`, and `10 Z^5 ≤ W` for `Z = 9 (G+1)^3 + 1`, then
`sr2h2qcBpxE` is safe (`sr2lnkrexOk`) and takes at most `sr2h2qcBpoT` steps.

The proof walks the `lett` chain (`sr2h2qcBpo_lett`), generalizing each bound value with a
bound `c·Z^k` (`c ≤ 10`, `k ≤ 5`).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

section Chain

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2h2qcBpo_lett {a b : Sr2lnkrexE} {env : List ℕ} {x ta T : ℕ}
    (hEv : sr2lnkrexEv ν a env = x) (hOk : sr2lnkrexOk W S PB D ν a env)
    (hT : sr2lnkrexT ν a env ≤ ta) (hle : ta + 15 ≤ T)
    (hb : sr2lnkrexOk W S PB D ν b (env ++ [x]) ∧ sr2lnkrexT ν b (env ++ [x]) ≤ T - (ta + 15)) :
    sr2lnkrexOk W S PB D ν (.lett a b) env ∧ sr2lnkrexT ν (.lett a b) env ≤ T := by
  subst hEv
  exact ⟨⟨hOk, hb.1⟩, by simp only [sr2lnkrexT]; omega⟩

/-- Feed the safety, evaluation and cost facts to one let step together. -/
private theorem sr2h2qcBpo_lett_pack {a b : Sr2lnkrexE} {env : List ℕ} {x ta T : ℕ}
    (ha : sr2lnkrexOk W S PB D ν a env ∧ sr2lnkrexEv ν a env = x ∧ sr2lnkrexT ν a env ≤ ta)
    (hle : ta + 15 ≤ T)
    (hb : sr2lnkrexOk W S PB D ν b (env ++ [x]) ∧ sr2lnkrexT ν b (env ++ [x]) ≤ T - (ta + 15)) :
    sr2lnkrexOk W S PB D ν (.lett a b) env ∧ sr2lnkrexT ν (.lett a b) env ≤ T :=
  sr2h2qcBpo_lett ha.2.1 ha.1 ha.2.2 hle hb

end Chain

/-- The time bound of the expression. -/
def sr2h2qcBpoT : ℕ := 10000

theorem sr2h2qcBpo_cz {Z : ℕ} (hZ : 1 ≤ Z) {c k : ℕ} (hc : c ≤ 10) (hk : k ≤ 5) :
    c * Z ^ k ≤ 10 * Z ^ 5 :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right hZ hk)

set_option maxHeartbeats 8000000 in
/-- **Safety and time of the potential expression.** -/
theorem sr2h2qcBpo_okT {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}
    {a0 e0 a1 e1 ai ax LAY SC nB s0 s1 s2 s3 s4 G : ℕ}
    (hm : Sr2h2qcBpxMem ν LAY nB s0 s1 s2 s3 s4)
    (ha0 : a0 ≤ G) (he0 : e0 ≤ G) (ha1 : a1 ≤ G) (he1 : e1 ≤ G) (hai : ai ≤ G) (hax : ax ≤ G)
    (hs0 : s0 ≤ G) (hs1 : s1 ≤ G) (hs2 : s2 ≤ G) (hs3 : s3 ≤ G) (hs4 : s4 ≤ G)
    (hA : LAY + 28 + 18 * nB + 4 < PB) (hPB : PB ≤ S) (hSC : SC ≤ S) (hSW : (S : ℤ) ≤ W)
    (hW : ((10 * (9 * (G + 1) ^ 3 + 1) ^ 5 : ℕ) : ℤ) ≤ W) :
    sr2lnkrexOk W S PB D ν sr2h2qcBpxE [a0, e0, a1, e1, ai, ax, LAY, SC] ∧
      sr2lnkrexT ν sr2h2qcBpxE [a0, e0, a1, e1, ai, ax, LAY, SC] ≤ sr2h2qcBpoT := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hm
  set Z := 9 * (G + 1) ^ 3 + 1 with hZdef
  have hZ1 : 1 ≤ Z := by omega
  have hGZ : G + 1 ≤ Z := by
    have : G + 1 ≤ (G + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  have hG2 : G * G + G * G * (G + G) ≤ Z := by
    have : G * G + G * G * (G + G) ≤ 3 * (G + 1) ^ 3 := by nlinarith
    omega
  have h9 : 9 * G ≤ Z := by
    have : G + 1 ≤ (G + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  set Wn := 10 * Z ^ 5 with hWn
  have hc : ∀ x : ℕ, x ≤ Wn → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hW
  have hcz : ∀ x c k : ℕ, x ≤ c * Z ^ k → c ≤ 10 → k ≤ 5 → (x : ℤ) ≤ W := fun x c k hx h1 h2 =>
    hc x (hx.trans (sr2h2qcBpo_cz hZ1 h1 h2))
  have hZW : Z ≤ Wn := by
    have := sr2h2qcBpo_cz hZ1 (c := 1) (k := 1) (by norm_num) (by norm_num); simpa using this
  have hcS : ∀ x : ℕ, x ≤ S → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hSW
  have hGW : ∀ x : ℕ, x ≤ G → (x : ℤ) ≤ W := fun x hx => hc x (by omega)
  have h30 : 30 ≤ Wn := by
    have h1 : Z ≤ Z ^ 5 := Nat.le_self_pow (by norm_num) Z
    have h2 : 1 ≤ (G + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h3 : 10 ≤ Z := by omega
    rw [hWn]; omega
  have hkW : ∀ x : ℕ, x ≤ 30 → (x : ℤ) ≤ W := fun x hx => hc x (by omega)
  have e0' : (ν LAY).toNat = nB := by rw [h0]; simp
  unfold sr2h2qcBpxE sr2h2qcBpoT
  -- level 8: S₀
  refine sr2h2qcBpo_lett (x := LAY + 28 + 18 * nB) (ta := 200) ?_ ?_ ?_ (by decide) ?_
  · show sr2lnkrexEv ν (add (add (v 6) (c 28)) (mul (c 18) (ld (v 6))))
      [a0, e0, a1, e1, ai, ax, LAY, SC] = _
    simp only [sr2lnkrexEv, List.getD_cons_succ, List.getD_cons_zero, e0']
  · simp only [sr2lnkrexOk, sr2lnkrexEv, List.length_cons, List.length_nil, List.getD_cons_succ,
      List.getD_cons_zero, h0]
    refine ⟨⟨⟨by omega, hcS _ (by omega)⟩, hkW _ (by norm_num), hcS _ (by omega)⟩,
      ⟨hkW _ (by norm_num), ⟨⟨by omega, hcS _ (by omega)⟩, by omega, Or.inl (by omega),
        by positivity, hcS _ (by omega)⟩, hcS _ (by omega)⟩, hcS _ (by omega)⟩
  · simp only [sr2lnkrexT]; omega
  -- levels 9 … 13: the scalars
  have hld : ∀ (i s : ℕ) (env : List ℕ), i ≤ 4 →
      ν (LAY + 28 + 18 * nB + i) = s → s ≤ G → env.getD 8 0 = LAY + 28 + 18 * nB → 8 < env.length →
      sr2lnkrexOk W S PB D ν (ld (add (v 8) (c i))) env ∧
        sr2lnkrexEv ν (ld (add (v 8) (c i))) env = s ∧ sr2lnkrexT ν (ld (add (v 8) (c i))) env ≤ 100 := by
    intro i s env hi hs hsG he hl
    simp only [sr2lnkrexOk, sr2lnkrexEv, sr2lnkrexT, he, hs, Int.toNat_natCast]
    refine ⟨⟨⟨⟨hl, hcS _ (by omega)⟩, hkW _ (by omega), hcS _ (by omega)⟩, by omega,
      Or.inl (by omega), by positivity, hGW _ hsG⟩, by trivial, by omega⟩
  have hld0 : ∀ (s : ℕ) (env : List ℕ), ν (LAY + 28 + 18 * nB) = s → s ≤ G →
      env.getD 8 0 = LAY + 28 + 18 * nB → 8 < env.length →
      sr2lnkrexOk W S PB D ν (ld (v 8)) env ∧ sr2lnkrexEv ν (ld (v 8)) env = s ∧
        sr2lnkrexT ν (ld (v 8)) env ≤ 100 := by
    intro s env hs hsG he hl
    simp only [sr2lnkrexOk, sr2lnkrexEv, sr2lnkrexT, he, hs, Int.toNat_natCast]
    refine ⟨⟨⟨hl, hcS _ (by omega)⟩, by omega, Or.inl (by omega), by positivity, hGW _ hsG⟩,
      by trivial, by omega⟩
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett_pack (x := s0) (ta := 100) ?_ (by decide) ?_
  · exact hld0 s0 _ h1 hs0 (by rfl) (by simp)
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett_pack (x := s1) (ta := 100) ?_ (by decide) ?_
  · exact hld 1 s1 _ (by decide) h2 hs1 (by rfl) (by simp)
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett_pack (x := s2) (ta := 100) ?_ (by decide) ?_
  · exact hld 2 s2 _ (by decide) h3 hs2 (by rfl) (by simp)
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett_pack (x := s3) (ta := 100) ?_ (by decide) ?_
  · exact hld 3 s3 _ (by decide) h4 hs3 (by rfl) (by simp)
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett_pack (x := s4) (ta := 100) ?_ (by decide) ?_
  · exact hld 4 s4 _ (by decide) h5 hs4 (by rfl) (by simp)
  -- levels 14, 15: max 1 of the empty-prefix values
  have hmx : ∀ (i e : ℕ) (env : List ℕ), env.getD i 0 = e → i < env.length → e ≤ G →
      sr2lnkrexOk W S PB D ν (lt (v i) (c 1) (c 1) (v i)) env ∧
        sr2lnkrexEv ν (lt (v i) (c 1) (c 1) (v i)) env = (if e < 1 then 1 else e) ∧
        sr2lnkrexT ν (lt (v i) (c 1) (c 1) (v i)) env ≤ 100 := by
    intro i e env he hl heG
    simp only [sr2lnkrexOk, sr2lnkrexEv, sr2lnkrexT, he]
    refine ⟨⟨⟨hl, hGW _ heG⟩, hkW _ (by norm_num), ?_⟩, by trivial,
      by split_ifs <;> omega⟩
    split_ifs
    · exact hkW _ (by norm_num)
    · exact ⟨hl, hGW _ heG⟩
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett_pack (x := (if e0 < 1 then 1 else e0)) (ta := 100) ?_ (by decide) ?_
  · exact hmx 1 e0 _ (by rfl) (by simp) he0
  have b14 : (if e0 < 1 then 1 else e0) ≤ Z := by split_ifs <;> omega
  have b14' : 1 ≤ (if e0 < 1 then 1 else e0) := by split_ifs <;> omega
  generalize (if e0 < 1 then 1 else e0) = x14 at b14 b14' ⊢
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett_pack (x := (if e1 < 1 then 1 else e1)) (ta := 100) ?_ (by decide) ?_
  · exact hmx 3 e1 _ (by rfl) (by simp) he1
  have b15 : (if e1 < 1 then 1 else e1) ≤ Z := by split_ifs <;> omega
  generalize (if e1 < 1 then 1 else e1) = x15 at b15 ⊢
  clear hld hld0 hmx
  -- level 16: 9·AI
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett (x := 9 * ai) (ta := 100) (by simp [sr2lnkrexEv]) ?_
    (by simp [sr2lnkrexT]) (by decide) ?_
  · simp only [sr2lnkrexOk, sr2lnkrexEv, List.length_cons, List.length_nil, List.getD_cons_succ,
      List.getD_cons_zero]
    exact ⟨hkW _ (by norm_num), ⟨by omega, hGW _ hai⟩, hc _ (by omega)⟩
  have b16 : 9 * ai ≤ Z := by omega
  generalize 9 * ai = x16 at b16 ⊢
  -- level 17: the test-3 numerator
  have m1 : s2 * s4 ≤ G * G := Nat.mul_le_mul hs2 hs4
  have m2 : s0 * s1 ≤ G * G := Nat.mul_le_mul hs0 hs1
  have m3 : s0 * s1 * (s4 + ax) ≤ G * G * (G + G) := Nat.mul_le_mul m2 (by omega)
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett (x := s2 * s4 + s0 * s1 * (s4 + ax)) (ta := 300)
    (by simp [sr2lnkrexEv]) ?_ (by simp [sr2lnkrexT]) (by decide) ?_
  · simp only [sr2lnkrexOk, sr2lnkrexEv, List.length_cons, List.length_nil, List.getD_cons_succ,
      List.getD_cons_zero]
    refine ⟨⟨⟨by omega, hGW _ hs2⟩, ⟨by omega, hGW _ hs4⟩, hc _ (by omega)⟩,
      ⟨⟨⟨by omega, hGW _ hs0⟩, ⟨by omega, hGW _ hs1⟩, hc _ (by omega)⟩,
        ⟨⟨by omega, hGW _ hs4⟩, ⟨by omega, hGW _ hax⟩, hc _ (by omega)⟩, hc _ (by omega)⟩,
      hc _ (by omega)⟩
  have b17 : s2 * s4 + s0 * s1 * (s4 + ax) ≤ Z := by omega
  generalize s2 * s4 + s0 * s1 * (s4 + ax) = x17 at b17 ⊢
  -- level 18: the test-3 denominator
  have m4 : 2 * s0 * s1 ≤ G * G + G * G := by nlinarith
  have m5 : (s2 + 2 * s0 * s1) * s4 ≤ G * G + G * G * (G + G) := by nlinarith
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett (x := (s2 + 2 * s0 * s1) * s4) (ta := 300)
    (by simp [sr2lnkrexEv]) ?_ (by simp [sr2lnkrexT]) (by decide) ?_
  · simp only [sr2lnkrexOk, sr2lnkrexEv, List.length_cons, List.length_nil, List.getD_cons_succ,
      List.getD_cons_zero]
    have hGG : G * G ≤ Z := by nlinarith
    refine ⟨⟨⟨by omega, hGW _ hs2⟩, ⟨⟨hkW _ (by norm_num), ⟨by omega, hGW _ hs0⟩, hc _ (by omega)⟩,
      ⟨by omega, hGW _ hs1⟩, hc _ (by nlinarith)⟩, hc _ (by nlinarith)⟩,
      ⟨by omega, hGW _ hs4⟩, hc _ (by omega)⟩
  have b18 : (s2 + 2 * s0 * s1) * s4 ≤ Z := by omega
  generalize (s2 + 2 * s0 * s1) * s4 = x18 at b18 ⊢
  clear m1 m2 m3 m4 m5 h1 h2 h3 h4 h5 e0' h0
  -- levels 19 … 26: the fraction sums
  have hmul : ∀ x y a b i j : ℕ, x ≤ a * Z ^ i → y ≤ b * Z ^ j → x * y ≤ (a * b) * Z ^ (i + j) :=
    fun x y a b i j hx hy => by
      calc x * y ≤ (a * Z ^ i) * (b * Z ^ j) := Nat.mul_le_mul hx hy
        _ = (a * b) * Z ^ (i + j) := by ring
  have z1 : ∀ x, x ≤ Z → x ≤ 1 * Z ^ 1 := fun x hx => by simpa using hx
  have hpq : ∀ (i j k l : ℕ) (env : List ℕ) (x y u w a b c' d : ℕ) (p q : ℕ),
      env.getD i 0 = x → env.getD j 0 = y → env.getD k 0 = u → env.getD l 0 = w →
      i < env.length → j < env.length → k < env.length → l < env.length →
      x ≤ a * Z ^ p → y ≤ b * Z ^ q → u ≤ c' * Z ^ q → w ≤ d * Z ^ p →
      a * b + c' * d ≤ 10 → p + q ≤ 5 → a ≤ 10 → b ≤ 10 → c' ≤ 10 → d ≤ 10 →
      sr2lnkrexOk W S PB D ν (add (mul (v i) (v j)) (mul (v k) (v l))) env ∧
        sr2lnkrexEv ν (add (mul (v i) (v j)) (mul (v k) (v l))) env = x * y + u * w ∧
        sr2lnkrexT ν (add (mul (v i) (v j)) (mul (v k) (v l))) env ≤ 120 := by
    intro i j k l env x y u w a b c' d p q hi hj hk hl li lj lk ll hx hy hu hw hab hpq' ha10 hb10 hc10 hd10
    simp only [sr2lnkrexOk, sr2lnkrexEv, sr2lnkrexT, hi, hj, hk, hl]
    have e1 := hmul x y a b p q hx hy
    have e2 := hmul u w c' d q p hu hw
    rw [add_comm q p] at e2
    refine ⟨⟨⟨⟨li, hcz _ _ _ hx ha10 (by omega)⟩, ⟨lj, hcz _ _ _ hy hb10 (by omega)⟩,
      hcz _ _ _ e1 (by omega) hpq'⟩,
      ⟨⟨lk, hcz _ _ _ hu hc10 (by omega)⟩, ⟨ll, hcz _ _ _ hw hd10 (by omega)⟩,
        hcz _ _ _ e2 (by omega) hpq'⟩,
      hcz (x * y + u * w) (a * b + c' * d) (p + q) (by rw [add_mul]; omega) hab hpq'⟩,
      by trivial, by omega⟩
  have hm2 : ∀ (i j : ℕ) (env : List ℕ) (x y a b p q : ℕ),
      env.getD i 0 = x → env.getD j 0 = y → i < env.length → j < env.length →
      x ≤ a * Z ^ p → y ≤ b * Z ^ q → a * b ≤ 10 → p + q ≤ 5 → a ≤ 10 → b ≤ 10 →
      sr2lnkrexOk W S PB D ν (mul (v i) (v j)) env ∧
        sr2lnkrexEv ν (mul (v i) (v j)) env = x * y ∧
        sr2lnkrexT ν (mul (v i) (v j)) env ≤ 100 := by
    intro i j env x y a b p q hi hj li lj hx hy hab hpq' ha hb
    simp only [sr2lnkrexOk, sr2lnkrexEv, sr2lnkrexT, hi, hj]
    exact ⟨⟨⟨li, hcz _ _ _ hx ha (by omega)⟩, ⟨lj, hcz _ _ _ hy hb (by omega)⟩,
      hcz _ _ _ (hmul x y a b p q hx hy) hab hpq'⟩, by trivial, by omega⟩
  have u0 : ∀ x, x ≤ Z → x ≤ 1 * Z ^ 1 := fun x hx => by rw [one_mul, pow_one]; exact hx
  have hGZ' : G ≤ Z := by omega
  -- level 19: P₁ = 0·b₀ + a₀·1
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett (x := 0 * x14 + a0 * 1) (ta := 120) (by simp [sr2lnkrexEv]) ?_
    (by simp [sr2lnkrexT]) (by decide) ?_
  · simp only [sr2lnkrexOk, sr2lnkrexEv, List.length_cons, List.length_nil, List.getD_cons_succ,
      List.getD_cons_zero]
    exact ⟨⟨hkW _ (by norm_num), ⟨by omega, hc _ (by omega)⟩, hc _ (by omega)⟩,
      ⟨⟨by omega, hGW _ ha0⟩, hkW _ (by norm_num), hGW _ (by omega)⟩, hc _ (by omega)⟩
  have b19 : 0 * x14 + a0 * 1 ≤ 1 * Z ^ 1 := u0 _ (by omega)
  generalize 0 * x14 + a0 * 1 = x19 at b19 ⊢
  -- level 20: Q₁ = 1·b₀
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett (x := 1 * x14) (ta := 100) (by simp [sr2lnkrexEv]) ?_
    (by simp [sr2lnkrexT]) (by decide) ?_
  · simp only [sr2lnkrexOk, sr2lnkrexEv, List.length_cons, List.length_nil, List.getD_cons_succ,
      List.getD_cons_zero]
    exact ⟨hkW _ (by norm_num), ⟨by omega, hc _ (by omega)⟩, hc _ (by omega)⟩
  have b20 : 1 * x14 ≤ 1 * Z ^ 1 := u0 _ (by omega)
  generalize 1 * x14 = x20 at b20 ⊢
  -- level 21: P₂
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett_pack (x := x19 * x15 + a1 * x20) (ta := 120) ?_ (by decide) ?_
  · exact hpq 19 15 2 20 _ x19 x15 a1 x20 1 1 1 1 1 1 (by rfl) (by rfl) (by rfl) (by rfl)
      (by simp) (by simp) (by simp) (by simp) b19 (u0 _ b15) (u0 _ (by omega)) b20
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have b21 : x19 * x15 + a1 * x20 ≤ 2 * Z ^ 2 := by
    have h1 := hmul x19 x15 1 1 1 1 b19 (u0 _ b15)
    have h2 := hmul a1 x20 1 1 1 1 (u0 _ (by omega)) b20
    simp only [mul_one, one_mul, Nat.reduceAdd] at h1 h2
    omega
  generalize x19 * x15 + a1 * x20 = x21 at b21 ⊢
  -- level 22: Q₂
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett_pack (x := x20 * x15) (ta := 100) ?_ (by decide) ?_
  · exact hm2 20 15 _ x20 x15 1 1 1 1 (by rfl) (by rfl) (by simp) (by simp) b20 (u0 _ b15)
      (by decide) (by decide) (by decide) (by decide)
  have b22 : x20 * x15 ≤ 1 * Z ^ 2 := hmul x20 x15 1 1 1 1 b20 (u0 _ b15)
  generalize x20 * x15 = x22 at b22 ⊢
  -- level 23: P₃
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett_pack (x := x21 * s3 + x16 * x22) (ta := 120) ?_ (by decide) ?_
  · exact hpq 21 12 16 22 _ x21 s3 x16 x22 2 1 1 1 2 1 (by rfl) (by rfl) (by rfl) (by rfl)
      (by simp) (by simp) (by simp) (by simp) b21 (u0 _ (by omega)) (u0 _ b16) b22
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have b23 : x21 * s3 + x16 * x22 ≤ 3 * Z ^ 3 := by
    have h1 := hmul x21 s3 2 1 2 1 b21 (u0 _ (by omega))
    have h2 := hmul x16 x22 1 1 1 2 (u0 _ b16) b22
    simp only [mul_one, one_mul, Nat.reduceAdd] at h1 h2
    omega
  generalize x21 * s3 + x16 * x22 = x23 at b23 ⊢
  -- level 24: Q₃
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett_pack (x := x22 * s3) (ta := 100) ?_ (by decide) ?_
  · exact hm2 22 12 _ x22 s3 1 1 2 1 (by rfl) (by rfl) (by simp) (by simp) b22 (u0 _ (by omega))
      (by decide) (by decide) (by decide) (by decide)
  have b24 : x22 * s3 ≤ 1 * Z ^ 3 := hmul x22 s3 1 1 2 1 b22 (u0 _ (by omega))
  generalize x22 * s3 = x24 at b24 ⊢
  -- level 25: P₄
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett_pack (x := x23 * x18 + x17 * x24) (ta := 120) ?_ (by decide) ?_
  · exact hpq 23 18 17 24 _ x23 x18 x17 x24 3 1 1 1 3 1 (by rfl) (by rfl) (by rfl) (by rfl)
      (by simp) (by simp) (by simp) (by simp) b23 (u0 _ b18) (u0 _ b17) b24
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have b25 : x23 * x18 + x17 * x24 ≤ 4 * Z ^ 4 := by
    have h1 := hmul x23 x18 3 1 3 1 b23 (u0 _ b18)
    have h2 := hmul x17 x24 1 1 1 3 (u0 _ b17) b24
    simp only [mul_one, one_mul, Nat.reduceAdd] at h1 h2
    omega
  generalize x23 * x18 + x17 * x24 = x25 at b25 ⊢
  -- level 26: Q₄
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  refine sr2h2qcBpo_lett_pack (x := x24 * x18) (ta := 100) ?_ (by decide) ?_
  · exact hm2 24 18 _ x24 x18 1 1 3 1 (by rfl) (by rfl) (by simp) (by simp) b24 (u0 _ b18)
      (by decide) (by decide) (by decide) (by decide)
  have b26 : x24 * x18 ≤ 1 * Z ^ 4 := hmul x24 x18 1 1 3 1 b24 (u0 _ b18)
  generalize x24 * x18 = x26 at b26 ⊢
  simp only [List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub]
  -- the capped division
  have hZ4 : 1 ≤ Z ^ 4 := Nat.one_le_pow _ _ hZ1
  simp only [sr2lnkrexOk, sr2lnkrexEv, sr2lnkrexT, List.length_cons, List.length_nil,
    List.getD_cons_succ, List.getD_cons_zero]
  refine ⟨⟨⟨hkW _ (by norm_num), ⟨by omega, hcz _ _ _ b25 (by norm_num) (by norm_num)⟩,
      hcz _ 4 4 (by omega) (by norm_num) (by norm_num)⟩,
    ⟨hkW _ (by norm_num), ⟨by omega, hcz _ _ _ b26 (by norm_num) (by norm_num)⟩,
      hcz _ 5 4 (by omega) (by norm_num) (by norm_num)⟩, ?_⟩, ?_⟩
  · split_ifs with hlt
    · refine ⟨⟨hkW _ (by norm_num), ⟨by omega, hcz _ _ _ b25 (by norm_num) (by norm_num)⟩,
        hcz _ 4 4 (by omega) (by norm_num) (by norm_num)⟩,
        ⟨by omega, hcz _ _ _ b26 (by norm_num) (by norm_num)⟩, by omega,
        hcz _ 6 4 (by omega) (by norm_num) (by norm_num)⟩
    · exact hkW _ (by norm_num)
  · split_ifs with hlt
    · have hq : 1 * x25 / x26 < 5 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)
      unfold srDivNatSteps
      omega
    · omega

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
# Hub planner core, stage B: the potential procedure's body (`ModSr2Hub2PlanQCoreBPeMain`)

Prefix `sr2h2qcBpm`. The body (args `0 |pre|, 1 FR, 2 LAY, 3 MT, 4 SC`):

```
5 := C₀(|pre|, …)   6 := C₀(0, …)   7 := C₁(|pre|, …)   8 := C₁(0, …)
9 := PI(|pre|, …)   10 := X(|pre|, …)
0 := E(5, 6, 7, 8, 9, 10, LAY, SC)
```

with the same frame `[·, FR, LAY, MT, SC]` for the six tests. **`sr2h2qcBpm_meets`**: with
abstract contracts for the seven callees (each stated at every memory that agrees with the input
below `SC`, returning its value and keeping memory below `SC`), the body returns the value of
`E` and keeps memory below `SC`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The test arguments `[x, FR, LAY, MT, SC]`. -/
def sr2h2qcBpmTA (x : Expr) : List Expr := [x, v 1, v 2, v 3, v 4]

/-- **The body.** -/
def sr2h2qcBpmMain (iC0 iC1 iPI iX iE : ℕ) : Stmt :=
  .call iC0 (sr2h2qcBpmTA (v 0)) 5 ;; (.call iC0 (sr2h2qcBpmTA (k 0)) 6 ;;
  (.call iC1 (sr2h2qcBpmTA (v 0)) 7 ;; (.call iC1 (sr2h2qcBpmTA (k 0)) 8 ;;
  (.call iPI (sr2h2qcBpmTA (v 0)) 9 ;; (.call iX (sr2h2qcBpmTA (v 0)) 10 ;;
   .call iE [v 5, v 6, v 7, v 8, v 9, v 10, v 2, v 4] 0)))))

/-- A callee contract: at every memory that agrees with `μ` below `SC`, return `val` and keep
memory below `SC`. -/
def Sr2h2qcBpmC (lim : Limits) (P : Program) (i d : ℕ) (vals : List ℤ) (μ : ℕ → ℤ) (SC T : ℕ)
    (val : ℕ) : Prop :=
  ∀ μ' : ℕ → ℤ, (∀ a < SC, μ' a = μ a) →
    Meets lim P i d vals μ' T fun r μ'' => r = (val : ℤ) ∧ ∀ a < SC, μ'' a = μ' a

section Step

variable {lim : Limits} {P : Program} {d : ℕ}

/-- One call step of the body. -/
theorem sr2h2qcBpm_step {i x : ℕ} {args : List Expr} {vals : List ℤ} {μ μ' : ℕ → ℤ}
    {loc : ℕ → ℤ} {SC T T' Tt val : ℕ} {s : Stmt} {Q : State → Prop}
    (hp : Sr2h2qcBpmC lim P i (d + 1) vals μ SC T val) (hag : ∀ a < SC, μ' a = μ a)
    (ha : (∀ e ∈ args, e.Safe lim ⟨loc, μ'⟩) ∧ args.map (·.val ⟨loc, μ'⟩) = vals)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum + 2 + T + T' ≤ Tt)
    (hrest : ∀ μ'' : ℕ → ℤ, (∀ a < SC, μ'' a = μ a) →
      Ends lim P d s ⟨Function.update loc x (val : ℤ), μ''⟩ T' Q) :
    Ends lim P d (.call i args x ;; s) ⟨loc, μ'⟩ Tt Q := by
  refine Ends.callThen (hp μ' hag) (fun r μ'' ⟨hr, hk⟩ => ?_) ha hd (by omega)
  subst hr
  exact (hrest μ'' fun a ha' => (hk a ha').trans (hag a ha')).mono (by omega) fun _ h => h

end Step

/-- The test-argument values at a local frame. -/
theorem sr2h2qcBpm_ta_val {loc μ : ℕ → ℤ} {x : Expr} {lim : Limits} {xv FR LAY MT SC : ℤ}
    (h1 : loc 1 = FR) (h2 : loc 2 = LAY) (h3 : loc 3 = MT) (h4 : loc 4 = SC)
    (hx : x.val ⟨loc, μ⟩ = xv) (hxs : x.Safe lim ⟨loc, μ⟩) :
    (∀ e ∈ sr2h2qcBpmTA x, e.Safe lim ⟨loc, μ⟩) ∧
      (sr2h2qcBpmTA x).map (·.val ⟨loc, μ⟩) = [xv, FR, LAY, MT, SC] := by
  refine ⟨fun e he => ?_, ?_⟩
  · simp only [sr2h2qcBpmTA, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact hxs
    all_goals trivial
  · simp [sr2h2qcBpmTA, Expr.val, hx, h1, h2, h3, h4]

theorem sr2h2qcBpm_ta_cost (x : Expr) :
    ((sr2h2qcBpmTA x).map Expr.cost).sum = x.cost + 4 := by
  simp [sr2h2qcBpmTA, Expr.cost]

set_option maxHeartbeats 2000000 in
/-- **The body meets its contract** (abstract callees). -/
theorem sr2h2qcBpm_meets {lim : Limits} {P : Program} {p iC0 iC1 iPI iX iE dp : ℕ}
    (hp : P[p]? = some (sr2h2qcBpmMain iC0 iC1 iPI iX iE)) {μ : ℕ → ℤ}
    {len FR LAY MT SC c0 c0e c1 c1e ai ax val T0 T0e T1 T1e TI TX TE : ℕ}
    (hC0 : Sr2h2qcBpmC lim P iC0 (dp + 1) [(len : ℤ), FR, LAY, MT, SC] μ SC T0 c0)
    (hC0e : Sr2h2qcBpmC lim P iC0 (dp + 1) [(0 : ℤ), FR, LAY, MT, SC] μ SC T0e c0e)
    (hC1 : Sr2h2qcBpmC lim P iC1 (dp + 1) [(len : ℤ), FR, LAY, MT, SC] μ SC T1 c1)
    (hC1e : Sr2h2qcBpmC lim P iC1 (dp + 1) [(0 : ℤ), FR, LAY, MT, SC] μ SC T1e c1e)
    (hPI : Sr2h2qcBpmC lim P iPI (dp + 1) [(len : ℤ), FR, LAY, MT, SC] μ SC TI ai)
    (hX : Sr2h2qcBpmC lim P iX (dp + 1) [(len : ℤ), FR, LAY, MT, SC] μ SC TX ax)
    (hE : Sr2h2qcBpmC lim P iE (dp + 1) [(c0 : ℤ), c0e, c1, c1e, ai, ax, LAY, SC] μ SC TE val)
    (hd : dp < lim.depth) (hw : (0 : ℤ) ≤ lim.word) :
    Meets lim P p dp [(len : ℤ), FR, LAY, MT, SC] μ
      (T0 + T0e + T1 + T1e + TI + TX + TE + 100)
      fun r μ' => r = (val : ℤ) ∧ ∀ a < SC, μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcBpmMain
  set A : List ℤ := [(len : ℤ), FR, LAY, MT, SC] with hA
  have f1 : frame A 1 = FR := rfl
  have f2 : frame A 2 = LAY := rfl
  have f3 : frame A 3 = MT := rfl
  have f4 : frame A 4 = SC := rfl
  have hk0 : (k 0).Safe lim ⟨frame A, μ⟩ := by simpa [Expr.Safe] using hw
  refine sr2h2qcBpm_step (T' := T0e + T1 + T1e + TI + TX + TE + 90) hC0 (fun _ _ => rfl)
    (sr2h2qcBpm_ta_val f1 f2 f3 f4 rfl trivial) hd
    (by rw [sr2h2qcBpm_ta_cost]; simp [Expr.cost]; omega) fun μ1 h1 => ?_
  have hk0' : ∀ (l : ℕ → ℤ) (m : ℕ → ℤ), (k 0).Safe lim ⟨l, m⟩ := fun l m => by
    simpa [Expr.Safe] using hw
  refine sr2h2qcBpm_step (T' := T1 + T1e + TI + TX + TE + 75) hC0e h1
    (sr2h2qcBpm_ta_val (by simp [hA]) (by simp [hA]) (by simp [hA]) (by simp [hA]) rfl
      (hk0' _ _)) hd
    (by rw [sr2h2qcBpm_ta_cost]; simp [Expr.cost]; omega) fun μ2 h2 => ?_
  refine sr2h2qcBpm_step (T' := T1e + TI + TX + TE + 60) hC1 h2
    (sr2h2qcBpm_ta_val (by simp [hA]) (by simp [hA]) (by simp [hA]) (by simp [hA])
      (by simp [Expr.val]; rfl) trivial) hd
    (by rw [sr2h2qcBpm_ta_cost]; simp [Expr.cost]; omega) fun μ3 h3 => ?_
  refine sr2h2qcBpm_step (T' := TI + TX + TE + 45) hC1e h3
    (sr2h2qcBpm_ta_val (by simp [hA]) (by simp [hA]) (by simp [hA]) (by simp [hA]) rfl
      (hk0' _ _)) hd
    (by rw [sr2h2qcBpm_ta_cost]; simp [Expr.cost]; omega) fun μ4 h4 => ?_
  refine sr2h2qcBpm_step (T' := TX + TE + 30) hPI h4
    (sr2h2qcBpm_ta_val (by simp [hA]) (by simp [hA]) (by simp [hA]) (by simp [hA])
      (by simp [Expr.val]; rfl) trivial) hd
    (by rw [sr2h2qcBpm_ta_cost]; simp [Expr.cost]; omega) fun μ5 h5 => ?_
  refine sr2h2qcBpm_step (T' := TE + 15) hX h5
    (sr2h2qcBpm_ta_val (by simp [hA]) (by simp [hA]) (by simp [hA]) (by simp [hA])
      (by simp [Expr.val]; rfl) trivial) hd
    (by rw [sr2h2qcBpm_ta_cost]; simp [Expr.cost]; omega) fun μ6 h6 => ?_
  refine Ends.callLast (hE μ6 h6) (fun r μ7 ⟨hr, hk⟩ => ?_) ⟨fun e he => ?_, ?_⟩ hd
    (by simp [Expr.cost]; omega)
  · simp only [Function.update_self]
    exact ⟨hr, fun a ha => (hk a ha).trans (h6 a ha)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [Expr.val, hA]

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
# Hub planner stage E, math: the canonical pieces of a tuple (`ModSr2Hub2PlanQCoreEMPc`)

Prefix `sr2h2qem`. Generic over a per-cell weight `F τ v j x` (`v` the row's block, `j` the
column name, `x` the layer). The key value of a key `(τ, cr, cc)` is
`Σ_{rows r} Σ_{x ∈ r.layers} Σ_{j ∈ colCh (cc/2), sub j = x.D.pool} F τ r.v j x`
(`sr2h2qemKV`). Summed over the keys of `τ` it is
`2 · Σ_{x ∈ rows τ} Σ_{j ∈ cols τ, sub j = x.D.pool} F τ x.R.block j x` (`sr2h2qem_tuple_sum`):
the row chunks, the mass chunks, the blocks and the column chunks partition, and the slab half
doubles. `sr2h2qem_keys_sum`: the weighted sum over all keys.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Generic list lemmas -/

theorem sr2h2qem_tag_part {α : Type*} (L : List (α × ℕ)) (g : α × ℕ → ℕ) (K : ℕ)
    (hK : ∀ y ∈ L, y.2 < K) :
    ∑ cl ∈ range K, ((L.filter fun y => decide (y.2 = cl)).map g).sum = (L.map g).sum := by
  simp_rw [sr2h2mn_filter_ite]
  rw [sr2h2mn_sum_comm]
  congr 1
  refine List.map_congr_left fun y hy => ?_
  simp only [decide_eq_true_eq]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (hK y hy))]

theorem sr2h2qem_tagM_fst {α : Type*} (m : α → ℕ) (cap : ℕ) :
    ∀ (l : List α) (acc : ℕ), (sr2hp2cTagM m cap l acc).map Prod.fst = l
  | [], _ => rfl
  | x :: t, acc => by
    simp only [sr2hp2cTagM, List.map_cons]
    rw [sr2h2qem_tagM_fst m cap t]

theorem sr2h2qem_tagM_le {α : Type*} (m : α → ℕ) (cap : ℕ) :
    ∀ (l : List α) (acc : ℕ), ∀ y ∈ sr2hp2cTagM m cap l acc, y.2 ≤ (acc + (l.map m).sum) / cap
  | [], _ => by simp [sr2hp2cTagM]
  | x :: t, acc => by
    intro y hy
    simp only [sr2hp2cTagM, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact Nat.div_le_div_right (by omega)
    · have := sr2h2qem_tagM_le m cap t (acc + m x) y hy
      simp only [List.map_cons, List.sum_cons]
      rwa [← add_assoc]

/-- **Mass chunks partition a list.** -/
theorem sr2h2qem_mch_sum {α : Type*} (m : α → ℕ) (cap : ℕ) (l : List α) (ψ : α → ℕ) (K : ℕ)
    (hK : (l.map m).sum / cap < K) :
    ∑ cl ∈ range K, ((sr2hp2cMCh m cap l cl).map ψ).sum = (l.map ψ).sum := by
  unfold sr2hp2cMCh
  simp_rw [List.map_map]
  rw [sr2h2qem_tag_part _ _ K fun y hy => by
    have := sr2h2qem_tagM_le m cap l 0 y hy
    rw [zero_add] at this; omega]
  conv_rhs => rw [← sr2h2qem_tagM_fst m cap l 0]
  rw [List.map_map]

theorem sr2h2qem_flatMap_sum {α β M : Type*} [AddCommMonoid M] (l : List α) (F : α → List β)
    (g : β → M) : ((l.flatMap F).map g).sum = (l.map fun a => ((F a).map g).sum).sum := by
  rw [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]; rfl

theorem sr2h2qem_range_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

theorem sr2h2qem_range_two (φ : ℕ → ℕ) : ∀ K : ℕ,
    ∑ cc ∈ range (2 * K), φ (cc / 2) = 2 * ∑ c ∈ range K, φ c
  | 0 => by simp
  | K + 1 => by
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sr2h2qem_range_two φ K, sum_range_succ]
    have h1 : (2 * K) / 2 = K := by omega
    have h2 : (2 * K + 1) / 2 = K := by omega
    rw [h1, h2]; ring

theorem sr2h2qem_filterMap_sum {α β : Type*} (l : List α) (F : α → Option β) (g : β → ℕ)
    (G : α → ℕ) (hs : ∀ a b, F a = some b → g b = G a) (hn : ∀ a, F a = none → G a = 0) :
    ((l.filterMap F).map g).sum = (l.map G).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.filterMap_cons]
    cases hF : F a with
    | none => simp only [List.map_cons, List.sum_cons, hn a hF, zero_add]; exact ih
    | some b => simp only [List.map_cons, List.sum_cons, hs a b hF, ih]

/-! ## 2. Per-tuple partition -/

section Part

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)
  (F : ℕ → Fin E.x.n → Fin E.x.n → (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub) → ℕ)

/-- Weight of a layer `x` of block `v` on column list `cs`. -/
def sr2h2qemPsi (τ : ℕ) (cs : List (Fin E.x.n)) (v : Fin E.x.n)
    (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) : ℕ :=
  (cs.map fun j => if sub j = x.2.2 then F τ v j x else 0).sum

/-- **Key value** of `(τ, cr, cc)`. -/
noncomputable def sr2h2qemKV (τ cr cc : ℕ) : ℕ :=
  ((sr2hp2cRowsK E sub Fr lab τ cr cc).map fun r =>
    (r.2.map (sr2h2qemPsi E sub F τ (sr2hp2cColCh E sub Fr lab τ (cc / 2)) r.1)).sum).sum

/-- **Tuple value**: over the tuple's rows and columns. -/
noncomputable def sr2h2qemTV (τ : ℕ) : ℕ :=
  ((sr2hpcRows E sub Fr lab τ).map fun x =>
    sr2h2qemPsi E sub F τ (sr2hpcCols E sub Fr lab τ) x.1.1 x).sum

theorem sr2h2qem_psi_zero (τ c : ℕ) (v : Fin E.x.n)
    (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub))
    (hF : ∀ τ v j x, ¬ ((rootInstOfListInst E.x E.w).L x.2.1 j).Nonempty → F τ v j x = 0)
    (hx : ((sr2hp2cColCh E sub Fr lab τ c).any fun j => sr2hpcEn E sub x.2 j) = false) :
    sr2h2qemPsi E sub F τ (sr2hp2cColCh E sub Fr lab τ c) v x = 0 := by
  unfold sr2h2qemPsi
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
  by_cases hs : sub j = x.2.2
  · rw [if_pos hs]
    exact hF _ _ _ _ fun hne => by
      have : (sr2hp2cColCh E sub Fr lab τ c).any (fun j => sr2hpcEn E sub x.2 j) = true :=
        List.any_eq_true.2 ⟨j, hj, by simp [sr2hpcEn, hs, hne]⟩
      rw [this] at hx; exact Bool.noConfusion hx
  · rw [if_neg hs]

/-- Mass chunks of a block. -/
theorem sr2h2qem_nrp_sum (τ c : ℕ) (v : Fin E.x.n)
    (ψ : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub) → ℕ) :
    ∑ cl ∈ range (sr2hp2cNRP E sub Fr lab τ c v),
        ((sr2hp2cLayCh E sub Fr lab τ c v cl).map ψ).sum =
      ((sr2hp2cLays E sub Fr lab τ c v).map ψ).sum := by
  unfold sr2hp2cNRP
  split_ifs with h
  · rw [h]; simp
  · unfold sr2hp2cLayCh
    refine sr2h2qem_mch_sum _ _ _ _ _ ?_
    unfold sr2hp2cMassV; omega

/-- **Packed rows of a column chunk.** -/
theorem sr2h2qem_rowPcs_sum (hF : ∀ τ v j x, ¬ ((rootInstOfListInst E.x E.w).L x.2.1 j).Nonempty → F τ v j x = 0) (τ c : ℕ) :
    ((sr2hp2cRowPcs E sub Fr lab τ c).map fun r =>
        (r.2.map (sr2h2qemPsi E sub F τ (sr2hp2cColCh E sub Fr lab τ c) r.1)).sum).sum =
      ((sr2hpcRows E sub Fr lab τ).map fun x =>
        sr2h2qemPsi E sub F τ (sr2hp2cColCh E sub Fr lab τ c) x.1.1 x).sum := by
  set ψ := sr2h2qemPsi E sub F τ (sr2hp2cColCh E sub Fr lab τ c) with hψ
  unfold sr2hp2cRowPcs
  rw [sr2h2qem_flatMap_sum]
  have e1 : ∀ v : Fin E.x.n,
      (((List.range (sr2hp2cNRP E sub Fr lab τ c v)).map fun cl =>
          (v, sr2hp2cLayCh E sub Fr lab τ c v cl)).map fun r => (r.2.map (ψ r.1)).sum).sum =
        (((sr2hpcRows E sub Fr lab τ).filter fun x => decide (x.1.1 = v)).map
          fun x => ψ x.1.1 x).sum := by
    intro v
    rw [List.map_map]
    rw [show ((fun r : Fin E.x.n × List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) =>
        (r.2.map (ψ r.1)).sum) ∘ fun cl => (v, sr2hp2cLayCh E sub Fr lab τ c v cl)) =
        fun cl => ((sr2hp2cLayCh E sub Fr lab τ c v cl).map (ψ v)).sum from rfl]
    rw [sr2h2qem_range_sum, sr2h2qem_nrp_sum]
    have e : sr2hp2cLays E sub Fr lab τ c v =
        ((sr2hpcRows E sub Fr lab τ).filter fun x => decide (x.1.1 = v)).filter
          (fun x => (sr2hp2cColCh E sub Fr lab τ c).any fun j => sr2hpcEn E sub x.2 j) := by
      unfold sr2hp2cLays; rw [List.filter_filter]; congr 1; funext x; exact Bool.and_comm _ _
    rw [e, sr2h2mn_filter_zero _ _ _ fun x _ hx => sr2h2qem_psi_zero E sub Fr lab F τ c v x hF
      (by simpa using hx)]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    rw [(decide_eq_true_iff.1 (List.mem_filter.1 hx).2)]
  rw [List.map_congr_left fun v _ => e1 v]
  exact sr2h2mn_fiber (sr2hpcRows E sub Fr lab τ)
    (fun x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub) => x.1.1) _

/-- Column chunks of a layer. -/
theorem sr2h2qem_colCh_sum (τ : ℕ) (v : Fin E.x.n)
    (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :
    ∑ c ∈ range (sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))),
        sr2h2qemPsi E sub F τ (sr2hp2cColCh E sub Fr lab τ c) v x =
      sr2h2qemPsi E sub F τ (sr2hpcCols E sub Fr lab τ) v x := by
  unfold sr2h2qemPsi sr2hp2cColCh
  exact sr2h2mn_chunk_sum _ _ (sr2hpc_BC_pos _)

/-- **The keys of a tuple**: twice the tuple value. -/
theorem sr2h2qem_tuple_sum (hF : ∀ τ v j x, ¬ ((rootInstOfListInst E.x E.w).L x.2.1 j).Nonempty → F τ v j x = 0) (τ : ℕ) :
    ∑ cc ∈ range (2 * sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))),
      ∑ cr ∈ range (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ (cc / 2))
          (sr2hpcBR (sr2hpcParT E lab τ))),
        sr2h2qemKV E sub Fr lab F τ cr cc = 2 * sr2h2qemTV E sub Fr lab F τ := by
  have e1 : ∀ cc, ∑ cr ∈ range (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ (cc / 2))
      (sr2hpcBR (sr2hpcParT E lab τ))), sr2h2qemKV E sub Fr lab F τ cr cc =
      ((sr2hpcRows E sub Fr lab τ).map fun x =>
        sr2h2qemPsi E sub F τ (sr2hp2cColCh E sub Fr lab τ (cc / 2)) x.1.1 x).sum := by
    intro cc
    unfold sr2h2qemKV sr2hp2cRowsK
    rw [sr2h2mn_chunk_sum _ _ (sr2hpc_BR_pos _), sr2h2qem_rowPcs_sum E sub Fr lab F hF]
  simp_rw [e1]
  rw [sr2h2qem_range_two (fun c => ((sr2hpcRows E sub Fr lab τ).map fun x =>
    sr2h2qemPsi E sub F τ (sr2hp2cColCh E sub Fr lab τ c) x.1.1 x).sum)]
  congr 1
  rw [sr2h2mn_sum_comm]
  unfold sr2h2qemTV
  congr 1
  exact List.map_congr_left fun x _ => sr2h2qem_colCh_sum E sub Fr lab F τ x.1.1 x

/-- A key without layers has value `0`. -/
theorem sr2h2qem_kv_tag (τ cr cc : ℕ) (h : sr2hp2cTag E sub Fr lab τ cr cc = none) :
    sr2h2qemKV E sub Fr lab F τ cr cc = 0 := by
  unfold sr2hp2cTag at h
  rw [Option.map_eq_none_iff, List.head?_eq_none_iff, List.flatMap_eq_nil_iff] at h
  unfold sr2h2qemKV
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
  rw [h r hr]; rfl

/-- **All keys**, weighted by a function of the tuple. -/
theorem sr2h2qem_keys_sum (hF : ∀ τ v j x, ¬ ((rootInstOfListInst E.x E.w).L x.2.1 j).Nonempty → F τ v j x = 0) (h : ℕ → ℕ) :
    ((sr2hp2cKeys E sub Fr lab).map fun k =>
        h k.1.val * sr2h2qemKV E sub Fr lab F k.1.val k.2.2.1 k.2.2.2).sum =
      ∑ τ : Fin lab.nT, h τ.val * (2 * sr2h2qemTV E sub Fr lab F τ.val) := by
  unfold sr2hp2cKeys
  rw [sr2h2qem_flatMap_sum, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← sr2h2qem_tuple_sum E sub Fr lab F hF, Finset.mul_sum, sr2h2qem_flatMap_sum, sr2h2qem_range_sum]
  refine Finset.sum_congr rfl fun cc _ => ?_
  rw [Finset.mul_sum, sr2h2qem_filterMap_sum _ _ _
    (fun cr => h τ.val * sr2h2qemKV E sub Fr lab F τ.val cr cc)
    (fun a b hb => by obtain ⟨b', -, rfl⟩ := Option.map_eq_some_iff.1 hb; rfl)
    (fun a ha => by
      rw [Option.map_eq_none_iff] at ha
      rw [sr2h2qem_kv_tag E sub Fr lab F _ _ _ ha, mul_zero]),
    sr2h2qem_range_sum]

end Part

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
# Hub planner stage E: `Iw` over all masked reads (`ModSr2Hub2PlanQCoreEIw`)

Prefix `sr2h2qcE`. The estimator's per-piece count `pcIwF2` is `Iw` with the slab replaced by
all masked reads `i : Fin n` (the RAM reads it from the full masked histogram `E.H_FULL`):
* `sr2h2qcE_iw_le`: `Iw2 ≤ IwF2` at every phase;
* `sr2h2qcE_iwF_sum`: `Σ_ξ IwF2 = (2^w)^{#classes} / 2^{wRed} · pcCand2` (exact mean; `pcCand2`
  counts all masked reads);
* `Sr2hpySel.testWF`, `sr2h2qcE_testW_le`, `sr2h2qcE_testWF_sum`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)

/-- The cell count of `IwF2` at row `r'`, column `j'`, read `i`. -/
def sr2h2qcECell (r' : Fin (G.pcs pc).rows.length) (j' : Fin (G.pcs pc).cols.length)
    (i : Fin E.x.n) : ℕ :=
  if srRootEyMask E.x i (G.pcJ pc j') = true then
    ((G.pcAct pc r' j').map fun x =>
      ∑ l0 ∈ (rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j'),
        ∑ e ∈ (rootInstOfListInst E.x E.w).E (G.pcV pc r') i,
          if reduceMod (G.pcs pc).hwRed (l0 + G.pcSh pc x) + reduceMod (G.pcs pc).hwRed e =
            reduceMod (G.pcs pc).hwRed ((rootInstOfListInst E.x E.w).T i (G.pcJ pc j'))
          then 1 else 0).sum
  else 0

/-- **`Iw` over all masked reads.** -/
def pcIwF2 : ℕ :=
  ∑ r' : Fin (G.pcs pc).rows.length, ∑ j' : Fin (G.pcs pc).cols.length, ∑ i : Fin E.x.n,
    G.sr2h2qcECell pc r' j' i

/-- **`Iw2 ≤ IwF2`**: the slab reads are among all reads. -/
theorem sr2h2qcE_iw_le : G.pcIw2 pc ≤ G.pcIwF2 pc := by
  classical
  rw [G.sr2h2s_iw2_eq pc]
  unfold pcIwF2
  refine Finset.sum_le_sum fun r' _ => Finset.sum_le_sum fun j' _ => ?_
  have e : ∀ i' : Fin (G.pcs pc).slab.length,
      (if G.pcMask2 pc j' i' = true then
        ((G.pcAct pc r' j').map fun x =>
          ∑ l0 ∈ (rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j'),
            ∑ e ∈ (rootInstOfListInst E.x E.w).E (G.pcV pc r') (G.pcI pc i'),
              if reduceMod (G.pcs pc).hwRed (l0 + G.pcSh pc x) + reduceMod (G.pcs pc).hwRed e =
                reduceMod (G.pcs pc).hwRed ((rootInstOfListInst E.x E.w).T (G.pcI pc i')
                  (G.pcJ pc j')) then 1 else 0).sum
      else 0) = G.sr2h2qcECell pc r' j' (G.pcI pc i') := fun i' => rfl
  simp only [e]
  rw [← Finset.sum_image (f := G.sr2h2qcECell pc r' j') (fun a _ b _ h => G.pcI_inj pc h)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Sr2hp2Geo

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

/-- **Phase sum of `IwF2`**: `Σ_ξ IwF2 = (2^w)^{#classes} / 2^{wRed} · pcCand2`. -/
theorem sr2h2qcE_iwF_sum {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (hS : S.OK orig)
    (pc : Fin S.nPc2) :
    ∑ ξ : Fin S.Fr.F.nCls → ZMod (2 ^ E.w), ((S.geo2 orig (S.extξ ξ)).pcIwF2 pc : ℝ) =
      (2 ^ E.w : ℝ) ^ S.Fr.F.nCls / 2 ^ (S.pcs2 pc).wRed *
        ((S.geo2 orig S.Fr.ξ).pcCand2 pc : ℝ) := by
  classical
  set G0 := S.geo2 orig S.Fr.ξ with hG0
  set hw := (S.pcs2 pc).hwRed
  set K : ℝ := (2 ^ E.w : ℝ) ^ S.Fr.F.nCls / 2 ^ (S.pcs2 pc).wRed
  have hsh : ∀ (ξ : Fin S.Fr.F.nCls → ZMod (2 ^ E.w)) (x : G0.Lay),
      (S.geo2 orig (S.extξ ξ)).pcSh pc x = ξ (S.Fr.F.cls x.1) - ξ (S.Fr.F.cls x.2) := by
    intro ξ x
    show S.extξ ξ (S.Fr.F.cls x.1).val - S.extξ ξ (S.Fr.F.cls x.2).val = _
    rw [sr2hpz_extξ, sr2hpz_extξ]
  set cong : (Fin S.Fr.F.nCls → ZMod (2 ^ E.w)) → Fin (G0.pcs pc).cols.length →
      Fin E.x.n → G0.Lay → ZMod (2 ^ E.w) → ZMod (2 ^ E.w) → ℝ :=
    fun ξ j' i x l0 e =>
      if reduceMod hw (l0 + (ξ (S.Fr.F.cls x.1) - ξ (S.Fr.F.cls x.2))) + reduceMod hw e =
        reduceMod hw ((rootInstOfListInst E.x E.w).T i (G0.pcJ pc j'))
      then 1 else 0 with hcong
  have hiw : ∀ ξ : Fin S.Fr.F.nCls → ZMod (2 ^ E.w),
      ((S.geo2 orig (S.extξ ξ)).pcIwF2 pc : ℝ) =
        ∑ r' : Fin (G0.pcs pc).rows.length, ∑ j' : Fin (G0.pcs pc).cols.length,
          ∑ i : Fin E.x.n,
          if srRootEyMask E.x i (G0.pcJ pc j') = true then
            ((G0.pcAct pc r' j').map fun x =>
              ∑ l0 ∈ (rootInstOfListInst E.x E.w).L x.2.1 (G0.pcJ pc j'),
                ∑ e ∈ (rootInstOfListInst E.x E.w).E (G0.pcV pc r') i,
                  cong ξ j' i x l0 e).sum
          else 0 := by
    intro ξ
    unfold Sr2hp2Geo.pcIwF2 Sr2hp2Geo.sr2h2qcECell
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_list_sum,
      List.map_map, Function.comp_def, hcong, ← hsh]
    rfl
  have hterm : ∀ (r' : Fin (G0.pcs pc).rows.length) (j' : Fin (G0.pcs pc).cols.length)
      (i : Fin E.x.n), ∀ x ∈ G0.pcAct pc r' j', ∀ l0 e,
      ∑ ξ : Fin S.Fr.F.nCls → ZMod (2 ^ E.w), cong ξ j' i x l0 e = K := by
    intro r' j' i x hx l0 e
    have hne := S.sr2h2s_lay_cls hS S.Fr.ξ pc r' (List.mem_filter.1 hx).1
    have := sr2lcPh_sumξ hw hne l0
      (reduceMod hw ((rootInstOfListInst E.x E.w).T i (G0.pcJ pc j')) - reduceMod hw e)
    refine (Finset.sum_congr rfl fun ξ _ => ?_).trans this
    simp only [hcong]
    refine if_congr ?_ rfl rfl
    rw [eq_sub_iff_add_eq, add_comm l0]
  rw [Finset.sum_congr rfl fun ξ _ => hiw ξ]
  rw [Finset.sum_comm]
  unfold Sr2hp2Geo.pcCand2
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hm : srRootEyMask E.x i (G0.pcJ pc j') = true
  · rw [if_pos hm, Finset.sum_congr rfl fun ξ _ => if_pos hm]
    refine (Sr2hp2Geo.sr2h2s_list_sum_comm Finset.univ (G0.pcAct pc r' j') (fun x ξ =>
      ∑ l0 ∈ (rootInstOfListInst E.x E.w).L x.2.1 (G0.pcJ pc j'),
        ∑ e ∈ (rootInstOfListInst E.x E.w).E (G0.pcV pc r') i,
          cong ξ j' i x l0 e)).trans ?_
    rw [List.map_map, ← List.sum_map_mul_right, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    simp only [Function.comp_apply]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun l0 _ => Finset.sum_comm]
    rw [Finset.sum_congr rfl fun l0 _ => Finset.sum_congr rfl fun e _ =>
      hterm r' j' i x hx l0 e]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  · rw [if_neg hm, Finset.sum_congr rfl fun ξ _ => if_neg hm]
    simp

/-- **`IwF`-based phase tests** (the estimator's targets). -/
noncomputable def testWF {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w))
    (t : Fin 3) : ℝ :=
  if t.val < 2 then
    ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
        (S.rc (S.rk2 pc)).val = t.val ∧ (S.pcs2 pc).tail = false),
      S.wt2 pc * ((S.geo2 orig ξ).pcIwF2 pc : ℝ)
  else ∑ pc : Fin S.nPc2, 2 * ((S.geo2 orig ξ).pcIwF2 pc : ℝ)

theorem sr2h2qcE_testW_le {nPools : ℕ} (orig : Fin S.nSub → Fin nPools)
    (ξ : ℕ → ZMod (2 ^ E.w)) (t : Fin 3) : S.testW orig ξ t ≤ S.testWF orig ξ t := by
  unfold testW testWF
  have h : ∀ pc, ((S.geo2 orig ξ).pcIw2 pc : ℝ) ≤ ((S.geo2 orig ξ).pcIwF2 pc : ℝ) := fun pc => by
    exact_mod_cast (S.geo2 orig ξ).sr2h2qcE_iw_le pc
  split_ifs
  · exact Finset.sum_le_sum fun pc _ => mul_le_mul_of_nonneg_left (h pc) (S.sr2h2s_wt2_nonneg pc)
  · exact Finset.sum_le_sum fun pc _ => by linarith [h pc]

/-- **The `IwF` tests average to the candidate bounds.** -/
theorem sr2h2qcE_testWF_sum {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (hS : S.OK orig)
    (t : Fin 3) :
    ∑ ξ : Fin S.Fr.F.nCls → ZMod (2 ^ E.w), S.testWF orig (S.extξ ξ) t =
      (Fintype.card (Fin S.Fr.F.nCls → ZMod (2 ^ E.w)) : ℝ) * S.candTest2 orig t := by
  classical
  have hcard : (Fintype.card (Fin S.Fr.F.nCls → ZMod (2 ^ E.w)) : ℝ) =
      (2 ^ E.w : ℝ) ^ S.Fr.F.nCls := by simp [ZMod.card]
  have hpos : (0 : ℝ) < (2 ^ E.w : ℝ) ^ S.Fr.F.nCls := by positivity
  have hsum : ∀ pc : Fin S.nPc2,
      ∑ ξ : Fin S.Fr.F.nCls → ZMod (2 ^ E.w), ((S.geo2 orig (S.extξ ξ)).pcIwF2 pc : ℝ) =
        (2 ^ E.w : ℝ) ^ S.Fr.F.nCls *
          (((S.geo2 orig S.Fr.ξ).pcCand2 pc : ℝ) / 2 ^ (S.pcs2 pc).wRed) := by
    intro pc
    rw [S.sr2h2qcE_iwF_sum orig hS pc]
    ring
  unfold testWF candTest2
  rw [hcard]
  split_ifs with ht
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun pc _ => ?_
    rw [← Finset.mul_sum, hsum pc]; ring
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun pc _ => ?_
    rw [← Finset.mul_sum, hsum pc]; ring

end Sr2hpySel

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner stage E, math: the integer phase objective (`ModSr2Hub2PlanQCoreEMDef`)

Prefix `sr2h2qem`. Definitions shared with the stage-E RAM (agreed interface). For a selection
`S`, `inst = rootInstOfListInst E.x E.w`, `mask = srRootEyMask E.x`, `par τ = sr2hpcParT E lab τ`,
frame edges `x = (u, j, v, a) ∈ sr2lcEdges inst S.sub S.Fr.F`:
* `sr2h2qemK τ`: the `wt2` exponent `⌈L·(w_f(x) − d_f(x))⌉` (as `ℕ`; `≥ 0` for non-tails);
* `sr2h2qemCost x d = Σ_{l0 ∈ L(u,j)} H_r[v,j][red_r(l0 + d)]`, `H_r = srDemHist … r` (the fold
  of `H_FULL`, `srDemHist_fold_eq`), `r = wRed (etup x)`;
* `sr2h2qemCandE x = |L(u,j)|·H_0[v,j][0]`; class weights `sr2h2qemCW t τ`;
  `sr2h2qemCandN t = Σ_x CW t (etup x)·CandE x` (`= 2^w · candTest2 t`);
* `sr2h2qemD t = max 1 (CandN t)`, the tuple weight `sr2h2qemΩ τ`;
* the phase edges `sr2h2qemEdges S lst hne` (receiver class `a`, donor class `b`,
  `cost d = Ω (etup x) · Cost x d`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

/-- The `wt2` exponent of tuple `τ`: `⌈L·(w_f(x) − d_f(x))⌉` (`0` if negative). -/
noncomputable def sr2h2qemK (τ : ℕ) : ℕ :=
  (⌈(Nat.log2 (sr2hpcParT E S.dat.lab τ).N : ℚ) *
    (srFamOrder2 (sr2hpcParT E S.dat.lab τ).f
        (srExchRate (sr2hpcParT E S.dat.lab τ).N (sr2hpcParT E S.dat.lab τ).e) -
      srFamSaving2 (sr2hpcParT E S.dat.lab τ).f
        (srExchRate (sr2hpcParT E S.dat.lab τ).N (sr2hpcParT E S.dat.lab τ).e))⌉).toNat

theorem sr2h2qem_wRed_le (τ : ℕ) : (sr2hpcParT E S.dat.lab τ).wRed ≤ E.w :=
  (sr2hpc_par_W E _).1

/-- **Edge cost** at phase difference `d = ξ_R − ξ_D`:
`Σ_{l0 ∈ L(u,j)} H_r[v,j][red_r(l0 + d)]`. -/
noncomputable def sr2h2qemCost (x : Sr2lcEdge E.x.n E.x.n S.nSub) (d : ZMod (2 ^ E.w)) : ℕ :=
  ∑ l0 ∈ (rootInstOfListInst E.x E.w).L x.1 x.2.1,
    srDemHist (rootInstOfListInst E.x E.w) (srRootEyMask E.x)
      (sr2hpcParT E S.dat.lab (S.dat.lab.etup x)).wRed x.2.2.1 x.2.1
      (reduceMod (S.sr2h2qem_wRed_le (S.dat.lab.etup x)) (l0 + d))

/-- Candidate count of an edge: `|L(u,j)|·H_0[v,j]`. -/
noncomputable def sr2h2qemCandE (x : Sr2lcEdge E.x.n E.x.n S.nSub) : ℕ :=
  ((rootInstOfListInst E.x E.w).L x.1 x.2.1).card *
    srDemHist (rootInstOfListInst E.x E.w) (srRootEyMask E.x) 0 x.2.2.1 x.2.1 0

/-- Moment class of tuple `τ` (as `S.rc`). -/
noncomputable def sr2h2qemRc (τ : ℕ) : ℕ := if S.dat.lab.pop τ = 0 then 0 else 1

/-- **Class weight** of tuple `τ` in candidate bound `t` (scaled by `2^w`). -/
noncomputable def sr2h2qemCW (t : Fin 3) (τ : ℕ) : ℕ :=
  if τ < S.dat.lab.nT then
    (if t.val < 2 then
      (if S.sr2h2qemRc τ = t.val ∧ (sr2hpcParT E S.dat.lab τ).tail = false then
        2 ^ S.sr2h2qemK τ * 2 ^ (E.w - (sr2hpcParT E S.dat.lab τ).wRed) * 2 else 0)
    else 4 * 2 ^ (E.w - (sr2hpcParT E S.dat.lab τ).wRed))
  else 0

/-- **Scaled candidate bound** `2^w · candTest2 t`, over the frame edges. -/
noncomputable def sr2h2qemCandN (t : Fin 3) : ℕ :=
  ∑ x ∈ sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F,
    S.sr2h2qemCW t (S.dat.lab.etup x) * S.sr2h2qemCandE x

/-- The integer test weights `D t = max 1 (CandN t)`. -/
noncomputable def sr2h2qemD (t : Fin 3) : ℕ := max 1 (S.sr2h2qemCandN t)

/-- **Tuple weight** `Ω τ = [¬tail]·2^K·Π_{s ≠ rc} D s + 2·D 0·D 1` (`0` for `τ ≥ nT`). -/
noncomputable def sr2h2qemΩ (τ : ℕ) : ℕ :=
  if τ < S.dat.lab.nT then
    (if (sr2hpcParT E S.dat.lab τ).tail = true then 0 else
      2 ^ S.sr2h2qemK τ *
        (if S.dat.lab.pop τ = 0 then S.sr2h2qemD 1 * S.sr2h2qemD 2
          else S.sr2h2qemD 0 * S.sr2h2qemD 2)) +
    2 * S.sr2h2qemD 0 * S.sr2h2qemD 1
  else 0

/-- **The phase edges** of an edge list. -/
noncomputable def sr2h2qemEdges (lst : List (Sr2lcEdge E.x.n E.x.n S.nSub))
    (hne : ∀ e : Fin lst.length, S.Fr.F.cls (lst[e].2.2.1, lst[e].2.2.2) ≠
      S.Fr.F.cls (lst[e].1, S.sub lst[e].2.1))
    (e : Fin lst.length) : PhaseEdge S.Fr.F.nCls (2 ^ E.w) where
  a := S.Fr.F.cls (lst[e].2.2.1, lst[e].2.2.2)
  b := S.Fr.F.cls (lst[e].1, S.sub lst[e].2.1)
  hne := hne e
  cost := fun d => S.sr2h2qemΩ (S.dat.lab.etup lst[e]) *
    S.sr2h2qemCost lst[e] ((d.val : ℕ) : ZMod (2 ^ E.w))

/-- The edge classes differ (frame edges join distinct points, classes are injective). -/
theorem sr2h2qem_hne {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (lst : List (Sr2lcEdge E.x.n E.x.n S.nSub))
    (hsub : ∀ x ∈ lst, x ∈ sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F) :
    ∀ e : Fin lst.length, S.Fr.F.cls (lst[e].2.2.1, lst[e].2.2.2) ≠
      S.Fr.F.cls (lst[e].1, S.sub lst[e].2.1) := fun e h =>
  (Finset.mem_filter.1 (hsub _ (List.getElem_mem e.isLt))).2.2.1
    (S.sr2hpz_cls_inj hS h).symm

end Sr2hpySel

/-! ## RAM-facing arithmetic -/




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
# Hub planner stage E, math: pieces to frame edges (`ModSr2Hub2PlanQCoreEMEd`)

Prefix `sr2h2qem`.
* `sr2h2qem_tv_edges`: a tuple value (rows × columns of the tuple) is the sum over the frame
  edges of the tuple (pair-level labelling), for a weight vanishing at empty donors;
* `sr2h2qem_pc_kv`: a merged piece's cell sum `Σ_{r', j'} Σ_{x ∈ act} φ` is its key value;
* `sr2h2qem_iwF_kv`, `sr2h2qem_cand_kv`: `pcIwF2`, `pcCand2` as cell sums.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section TV

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)
  (F : ℕ → Fin E.x.n → Fin E.x.n → (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub) → ℕ)

/-- **A tuple value over the tuple's frame edges.** -/
theorem sr2h2qem_tv_edges (hpair : Sr2lakEtupPair sub lab) (τ : ℕ)
    (hF : ∀ v j x, ¬ ((rootInstOfListInst E.x E.w).L x.2.1 j).Nonempty → F τ v j x = 0) :
    sr2h2qemTV E sub Fr lab F τ =
      ∑ y ∈ (sr2lcEdges (rootInstOfListInst E.x E.w) sub Fr.F).filter (fun y => lab.etup y = τ),
        F τ y.2.2.1 y.2.1 ((y.2.2.1, y.2.2.2), (y.1, sub y.2.1)) := by
  classical
  set inst := rootInstOfListInst E.x E.w
  unfold sr2h2qemTV sr2h2qemPsi
  rw [← List.sum_toFinset _ (sr2hpc_rows_nodup E sub Fr lab τ)]
  simp_rw [← List.sum_toFinset _ (sr2hpc_cols_nodup E sub Fr lab τ)]
  rw [← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun a _ _ => (a.1.2.1, a.2, a.1.1.1, a.1.1.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x, j⟩ h₁ h₂
    obtain ⟨hx, -⟩ := Finset.mem_product.1 h₁
    have hx' := List.mem_toFinset.1 hx
    have hs : sub j = x.2.2 := by by_contra h; exact h₂ (if_neg h)
    have hL : (inst.L x.2.1 j).Nonempty := by
      by_contra hL; rw [if_pos hs, hF _ _ _ hL] at h₂; exact h₂ rfl
    obtain ⟨hb, hr, hne, -⟩ := (sr2hpc_mem_rows E sub Fr lab).1 hx'
    have ht := (sr2hpc_rtup E sub Fr lab hpair hx' j hs hL).2
    have hD : (x.2.1, sub j) = x.2 := by rw [hs]
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, ?_, ?_, ?_⟩, ht⟩
    · show (x.2.1, sub j) ≠ x.1
      rw [hD]; exact fun h => hne (h.symm)
    · show Fr.F.bin (x.2.1, sub j) = Fr.F.bin x.1
      rw [hD]; exact hb.symm
    · show Fr.F.row (x.2.1, sub j) = Fr.F.row x.1
      rw [hD]; exact hr.symm
  · rintro ⟨x, j⟩ h₁ h₂ ⟨y, j'⟩ h₁' h₂' he
    have hs : sub j = x.2.2 := by by_contra h; exact h₂ (if_neg h)
    have hs' : sub j' = y.2.2 := by by_contra h; exact h₂' (if_neg h)
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3, h4⟩ := he
    subst h2
    have : x = y := by
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
      obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
      simp only at h1 h3 h4 hs hs'
      subst h1 h3 h4
      rw [← hs, ← hs']
    rw [this]
  · rintro ⟨u, j, v, a⟩ hb h₂
    obtain ⟨hb', ht⟩ := Finset.mem_filter.1 hb
    obtain ⟨-, hL, hne, hbin, hrow⟩ := Finset.mem_filter.1 hb'
    have hx : ((v, a), (u, sub j)) ∈ sr2hpcRows E sub Fr lab τ :=
      (sr2hpc_mem_rows E sub Fr lab).2
        ⟨hbin.symm, hrow.symm, fun h => hne h.symm, j, (sr2hpc_en_iff E sub).2 ⟨rfl, hL⟩, ht⟩
    have hj := (sr2hpc_rtup E sub Fr lab hpair hx j rfl hL).1
    refine ⟨(((v, a), (u, sub j)), j), ?_, ?_, rfl⟩
    · exact Finset.mem_product.2 ⟨List.mem_toFinset.2 hx, List.mem_toFinset.2 hj⟩
    · show (if sub j = sub j then F τ v j ((v, a), (u, sub j)) else 0) ≠ 0
      rw [if_pos rfl]; exact h₂
  · rintro ⟨x, j⟩ h₁ h₂
    have hs : sub j = x.2.2 := by by_contra h; exact h₂ (if_neg h)
    simp only [if_pos hs]
    have hD : (x.2.1, sub j) = x.2 := by rw [hs]
    rw [hD]

end TV

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

/-- Cell sums of a list piece (generic). -/
theorem sr2h2qem_cells_list (R : List (Fin E.x.n × List ((Fin E.x.n × Fin S.nSub) × (Fin E.x.n × Fin S.nSub))))
    (C : List (Fin E.x.n)) (τ : ℕ)
    (F : ℕ → Fin E.x.n → Fin E.x.n → (Fin E.x.n × Fin S.nSub) × (Fin E.x.n × Fin S.nSub) → ℕ) :
    ∑ r' : Fin R.length, ∑ j' : Fin C.length,
        (((R.get r').2.filter fun x => decide (S.sub (C.get j') = x.2.2)).map
          (F τ (R.get r').1 (C.get j'))).sum =
      (R.map fun r => (r.2.map (sr2h2qemPsi E S.sub F τ C r.1)).sum).sum := by
  have e1 : ∀ r' : Fin R.length, ∑ j' : Fin C.length,
      (((R.get r').2.filter fun x => decide (S.sub (C.get j') = x.2.2)).map
        (F τ (R.get r').1 (C.get j'))).sum =
      ((R.get r').2.map (sr2h2qemPsi E S.sub F τ C (R.get r').1)).sum := by
    intro r'
    simp_rw [sr2h2mn_filter_ite]
    rw [sr2h2mn_sum_comm]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    unfold sr2h2qemPsi
    simp only [decide_eq_true_eq]
    exact Fin.sum_univ_fun_getElem C (fun j => if S.sub j = x.2.2 then
      F τ (R.get r').1 j x else 0)
  rw [Finset.sum_congr rfl fun r' _ => e1 r']
  exact Fin.sum_univ_fun_getElem R (fun r => (r.2.map (sr2h2qemPsi E S.sub F τ C r.1)).sum)

/-- **A merged piece's cell sum is its key value.** -/
theorem sr2h2qem_pc_kv {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w))
    (pc : Fin S.nPc2)
    (F : ℕ → Fin E.x.n → Fin E.x.n → (Fin E.x.n × Fin S.nSub) × (Fin E.x.n × Fin S.nSub) → ℕ) :
    ∑ r' : Fin ((S.geo2 orig ξ).pcs pc).rows.length,
      ∑ j' : Fin ((S.geo2 orig ξ).pcs pc).cols.length,
        (((S.geo2 orig ξ).pcAct pc r' j').map
          (F (S.keys2.get pc).1.val ((S.geo2 orig ξ).pcV pc r') ((S.geo2 orig ξ).pcJ pc j'))).sum =
      sr2h2qemKV E S.sub S.Fr S.dat.lab F (S.keys2.get pc).1.val (S.keys2.get pc).2.2.1
        (S.keys2.get pc).2.2.2 :=
  S.sr2h2qem_cells_list (sr2hp2cRowsK E S.sub S.Fr S.dat.lab (S.keys2.get pc).1.val
    (S.keys2.get pc).2.2.1 (S.keys2.get pc).2.2.2)
    (sr2hp2cColCh E S.sub S.Fr S.dat.lab (S.keys2.get pc).1.val ((S.keys2.get pc).2.2.2 / 2))
    (S.keys2.get pc).1.val F

/-- The `IwF2` cell weight at phases `ξ`: `Σ_{l0 ∈ L(D, j)} H_r[v, j][red(l0 + ξ_R − ξ_D)]`. -/
noncomputable def sr2h2qemFI (ξ : ℕ → ZMod (2 ^ E.w)) (τ : ℕ) (v j : Fin E.x.n)
    (x : (Fin E.x.n × Fin S.nSub) × (Fin E.x.n × Fin S.nSub)) : ℕ :=
  ∑ l0 ∈ (rootInstOfListInst E.x E.w).L x.2.1 j,
    srDemHist (rootInstOfListInst E.x E.w) (srRootEyMask E.x) (sr2hpcParT E S.dat.lab τ).wRed v j
      (reduceMod (S.sr2h2qem_wRed_le τ)
        (l0 + (ξ (S.Fr.F.cls x.1).val - ξ (S.Fr.F.cls x.2).val)))

/-- The candidate cell weight `|L(D, j)|·H_0[v, j]`. -/
noncomputable def sr2h2qemFC (_τ : ℕ) (v j : Fin E.x.n)
    (x : (Fin E.x.n × Fin S.nSub) × (Fin E.x.n × Fin S.nSub)) : ℕ :=
  ((rootInstOfListInst E.x E.w).L x.2.1 j).card *
    srDemHist (rootInstOfListInst E.x E.w) (srRootEyMask E.x) 0 v j 0

theorem sr2h2qem_sum_ite_list {α : Type*} (s : Finset (Fin E.x.n)) (p : Fin E.x.n → Prop)
    [DecidablePred p] (l : List α) (f : Fin E.x.n → α → ℕ) :
    ∑ i ∈ s, (if p i then (l.map (f i)).sum else 0) =
      (l.map fun x => ∑ i ∈ s, if p i then f i x else 0).sum := by
  rw [← sr2h2mn_sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- **`IwF2` as a cell sum.** -/
theorem sr2h2qem_iwF_cells {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w))
    (pc : Fin S.nPc2) :
    (S.geo2 orig ξ).pcIwF2 pc =
      ∑ r' : Fin ((S.geo2 orig ξ).pcs pc).rows.length,
        ∑ j' : Fin ((S.geo2 orig ξ).pcs pc).cols.length,
          (((S.geo2 orig ξ).pcAct pc r' j').map
            (S.sr2h2qemFI ξ (S.keys2.get pc).1.val ((S.geo2 orig ξ).pcV pc r')
              ((S.geo2 orig ξ).pcJ pc j'))).sum := by
  classical
  unfold Sr2hp2Geo.pcIwF2 Sr2hp2Geo.sr2h2qcECell
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [sr2h2qem_sum_ite_list]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  unfold sr2h2qemFI srDemHist
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hm : srRootEyMask E.x i ((S.geo2 orig ξ).pcJ pc j') = true
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_congr rfl fun l0 _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine if_congr ?_ rfl rfl
    rw [srDemHist_castHom_eq (S.sr2h2qem_wRed_le _), map_sub]
    change _ ↔ reduceMod (S.sr2h2qem_wRed_le _) _ - reduceMod (S.sr2h2qem_wRed_le _) _ = _
    rw [sub_eq_iff_eq_add, eq_comm]
    rfl
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]

end Sr2hpySel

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
# Hub planner stage E, math: the dyadic weights are integers (`ModSr2Hub2PlanQCoreEMWt`)

Prefix `sr2h2qem`. On a non-tail tuple the family's order exceeds its saving
(`sr2h2qem_ow_nonneg`, anchor arithmetic), so `wt2 = 2^K` with `K = sr2h2qemK τ ∈ ℕ`
(`sr2h2qem_wt2_eq`). The three exact weights `Π_{s ≠ t} D s` (`sr2h2qem_wt_val`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- **Order ≥ saving** on a family's range `[anchorL, stop]`. -/
theorem sr2h2qem_ow_nonneg (f : Fin 6) (x : ℚ) (h1 : srFamAnchorL2 f ≤ x)
    (h2 : x ≤ srFamStop2 f) : 0 ≤ srFamOrder2 f x - srFamSaving2 f x := by
  fin_cases f <;>
    simp only [srFamOrder2, srFamSaving2, srFamAnchorL2, srFamAnchorR2, srFamAnchorW0_2,
      srFamAnchorW1_2, srFamAnchorD0_2, srFamAnchorD1_2, srFamStop2] at * <;>
    norm_num at * <;> linarith

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

theorem sr2h2qem_ceil_nonneg (τ : ℕ) (ht : (sr2hpcParT E S.dat.lab τ).tail = false) :
    0 ≤ ⌈(Nat.log2 (sr2hpcParT E S.dat.lab τ).N : ℚ) *
      (srFamOrder2 (sr2hpcParT E S.dat.lab τ).f
          (srExchRate (sr2hpcParT E S.dat.lab τ).N (sr2hpcParT E S.dat.lab τ).e) -
        srFamSaving2 (sr2hpcParT E S.dat.lab τ).f
          (srExchRate (sr2hpcParT E S.dat.lab τ).N (sr2hpcParT E S.dat.lab τ).e))⌉ := by
  obtain ⟨-, -, hI, -⟩ := sr2hpc_par_F E (S.dat.lab.sig τ) ht
  refine Int.ceil_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_)
  exact sr2h2qem_ow_nonneg _ _ hI.1 hI.2

/-- **The dyadic weight of a non-tail merged piece is `2^K`.** -/
theorem sr2h2qem_wt2_eq (pc : Fin S.nPc2) (ht : (S.pcs2 pc).tail = false) :
    S.wt2 pc = (2 : ℝ) ^ (S.sr2h2qemK (S.keys2.get pc).1.val) := by
  have h0 := S.sr2h2qem_ceil_nonneg (S.keys2.get pc).1.val ht
  unfold wt2 sr2h2qemK
  rw [← zpow_natCast, Int.toNat_of_nonneg h0]
  rfl

/-- The three exact weights. -/
theorem sr2h2qem_wt_val (D : Fin 3 → ℝ) :
    sr2h2qcEWt D 0 = D 1 * D 2 ∧ sr2h2qcEWt D 1 = D 0 * D 2 ∧ sr2h2qcEWt D 2 = D 0 * D 1 := by
  unfold sr2h2qcEWt
  refine ⟨?_, ?_, ?_⟩
  · rw [show (univ.erase (0 : Fin 3)) = {1, 2} by decide, prod_pair (by decide)]
  · rw [show (univ.erase (1 : Fin 3)) = {0, 2} by decide, prod_pair (by decide)]
  · rw [show (univ.erase (2 : Fin 3)) = {0, 1} by decide, prod_pair (by decide)]

end Sr2hpySel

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
# Hub planner stage E, math: the weighted objective over frame edges (`ModSr2Hub2PlanQCoreEMObj`)

Prefix `sr2h2qem`.
* `sr2h2qem_pcs_edges`: a tuple-weighted sum of piece key values is twice the edge sum;
* `sr2h2qemObj ξ = Σ_{x ∈ edges} Ω (etup x) · Cost x (ξ_R − ξ_D)` (the RAM's objective) and
  **`sr2h2qem_obj`**: `Σ_t (Π_{s≠t} D s)·testWF ξ t = 2·sr2h2qemObj ξ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Sum by fibres of a tuple index (the summand vanishes at `τ ≥ nT`). -/
theorem sr2h2qem_fiber_sum {α : Type*} (s : Finset α) (et : α → ℕ) (nT : ℕ)
    (φ : ℕ → α → ℕ) (h0 : ∀ τ x, nT ≤ τ → φ τ x = 0) :
    ∑ τ : Fin nT, ∑ x ∈ s.filter (fun x => et x = τ.val), φ τ.val x = ∑ x ∈ s, φ (et x) x := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun τ => ∑ x ∈ s.filter (fun x => et x = τ), φ τ x) nT]
  rw [← Finset.sum_filter_of_ne (p := fun x => et x < nT) (fun x _ hx => by
      by_contra hc; exact hx (h0 _ _ (not_lt.1 hc)))]
  rw [← Finset.sum_fiberwise_of_maps_to (s := s.filter (fun x => et x < nT)) (t := range nT)
    (g := et) (fun x hx => Finset.mem_range.2 (Finset.mem_filter.1 hx).2)]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [Finset.filter_filter]
  have hτ' := Finset.mem_range.1 hτ
  refine Finset.sum_congr ?_ fun x hx => ?_
  · ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ hτ', h2⟩
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
  · rw [(Finset.mem_filter.1 hx).2.2]

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

/-- **Pieces to edges**: a tuple-weighted sum of key values. -/
theorem sr2h2qem_pcs_edges {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (h : ℕ → ℕ) (h0 : ∀ τ, S.dat.lab.nT ≤ τ → h τ = 0)
    (F : ℕ → Fin E.x.n → Fin E.x.n → (Fin E.x.n × Fin S.nSub) × (Fin E.x.n × Fin S.nSub) → ℕ)
    (hF : ∀ τ v j x, ¬ ((rootInstOfListInst E.x E.w).L x.2.1 j).Nonempty → F τ v j x = 0) :
    ∑ pc : Fin S.nPc2, h (S.keys2.get pc).1.val *
        sr2h2qemKV E S.sub S.Fr S.dat.lab F (S.keys2.get pc).1.val (S.keys2.get pc).2.2.1
          (S.keys2.get pc).2.2.2 =
      2 * ∑ x ∈ sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F,
        h (S.dat.lab.etup x) * F (S.dat.lab.etup x) x.2.2.1 x.2.1
          ((x.2.2.1, x.2.2.2), (x.1, S.sub x.2.1)) := by
  have e1 : ∑ pc : Fin S.nPc2, h (S.keys2.get pc).1.val *
        sr2h2qemKV E S.sub S.Fr S.dat.lab F (S.keys2.get pc).1.val (S.keys2.get pc).2.2.1
          (S.keys2.get pc).2.2.2 =
      (S.keys2.map fun k => h k.1.val * sr2h2qemKV E S.sub S.Fr S.dat.lab F k.1.val k.2.2.1
        k.2.2.2).sum := by
    simp only [List.get_eq_getElem]
    exact Fin.sum_univ_fun_getElem _ (fun k : Fin S.dat.lab.nT × Fin S.Fr.F.nOut × ℕ × ℕ =>
      h k.1.val * sr2h2qemKV E S.sub S.Fr S.dat.lab F k.1.val k.2.2.1 k.2.2.2)
  rw [e1, sr2h2qem_keys_sum E S.sub S.Fr S.dat.lab F hF]
  simp_rw [sr2h2qem_tv_edges E S.sub S.Fr S.dat.lab F hS.hpair _ (hF _)]
  rw [← sr2h2qem_fiber_sum _ S.dat.lab.etup S.dat.lab.nT
    (fun τ x => h τ * F τ x.2.2.1 x.2.1 ((x.2.2.1, x.2.2.2), (x.1, S.sub x.2.1)))
    (fun τ x hτ => by simp only [h0 τ hτ, zero_mul]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- **The RAM's phase objective**: `Σ_{x ∈ edges} Ω (etup x) · Cost x (ξ_R − ξ_D)`. -/
noncomputable def sr2h2qemObj (ξ : ℕ → ZMod (2 ^ E.w)) : ℕ :=
  ∑ x ∈ sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F,
    S.sr2h2qemΩ (S.dat.lab.etup x) *
      S.sr2h2qemCost x (ξ (S.Fr.F.cls (x.2.2.1, x.2.2.2)).val - ξ (S.Fr.F.cls (x.1, S.sub x.2.1)).val)

theorem sr2h2qem_Ω_zero (τ : ℕ) (hτ : S.dat.lab.nT ≤ τ) : S.sr2h2qemΩ τ = 0 := by
  unfold sr2h2qemΩ; rw [if_neg (by omega)]

/-- The `Ω`-weighted `IwF2` over pieces is twice the objective. -/
theorem sr2h2qem_iwF_obj {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (ξ : ℕ → ZMod (2 ^ E.w)) :
    ∑ pc : Fin S.nPc2, S.sr2h2qemΩ (S.keys2.get pc).1.val * (S.geo2 orig ξ).pcIwF2 pc =
      2 * S.sr2h2qemObj ξ := by
  simp_rw [S.sr2h2qem_iwF_cells orig ξ, S.sr2h2qem_pc_kv orig ξ]
  rw [S.sr2h2qem_pcs_edges hS _ S.sr2h2qem_Ω_zero (S.sr2h2qemFI ξ) (fun τ v j x hL => by
    unfold sr2h2qemFI; rw [Finset.not_nonempty_iff_eq_empty.1 hL, Finset.sum_empty])]
  rfl

/-- The coefficient of one piece in the weighted tests. -/
theorem sr2h2qem_coef (pc : Fin S.nPc2) {nPools : ℕ} (orig : Fin S.nSub → Fin nPools)
    (ξ : ℕ → ZMod (2 ^ E.w)) :
    (S.sr2h2qemD 1 : ℝ) * S.sr2h2qemD 2 *
        (if (S.rc (S.rk2 pc)).val = (0 : Fin 3).val ∧ (S.pcs2 pc).tail = false then
          S.wt2 pc * ((S.geo2 orig ξ).pcIwF2 pc : ℝ) else 0) +
      (S.sr2h2qemD 0 : ℝ) * S.sr2h2qemD 2 *
        (if (S.rc (S.rk2 pc)).val = (1 : Fin 3).val ∧ (S.pcs2 pc).tail = false then
          S.wt2 pc * ((S.geo2 orig ξ).pcIwF2 pc : ℝ) else 0) +
      (S.sr2h2qemD 0 : ℝ) * S.sr2h2qemD 1 * (2 * ((S.geo2 orig ξ).pcIwF2 pc : ℝ)) =
    (S.sr2h2qemΩ (S.keys2.get pc).1.val : ℝ) * ((S.geo2 orig ξ).pcIwF2 pc : ℝ) := by
  have hτ : (S.keys2.get pc).1.val < S.dat.lab.nT := (S.keys2.get pc).1.isLt
  have htl : (S.pcs2 pc).tail = (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val).tail := rfl
  have hrc : S.rc (S.rk2 pc) = if S.dat.lab.pop (S.keys2.get pc).1.val = 0 then 0 else 1 := rfl
  unfold sr2h2qemΩ
  rw [if_pos hτ]
  cases ht : (S.pcs2 pc).tail
  · have hw := S.sr2h2qem_wt2_eq pc ht
    rw [htl] at ht
    rw [hw, hrc]
    simp only [ht, Bool.false_eq_true, ↓reduceIte, and_true]
    by_cases hp : S.dat.lab.pop (S.keys2.get pc).1.val = 0
    · simp only [hp, ↓reduceIte, Fin.isValue, Fin.val_zero, Fin.val_one, zero_ne_one]
      push_cast; ring
    · simp only [hp, ↓reduceIte, Fin.isValue, Fin.val_zero, Fin.val_one, one_ne_zero]
      push_cast; ring
  · rw [htl] at ht
    simp only [ht, Bool.true_eq_false, and_false, ↓reduceIte]
    push_cast; ring

/-- **The weighted tests are twice the objective.** -/
theorem sr2h2qem_obj {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (ξ : ℕ → ZMod (2 ^ E.w)) :
    ∑ t, sr2h2qcEWt (fun t => (S.sr2h2qemD t : ℝ)) t * S.testWF orig ξ t =
      2 * (S.sr2h2qemObj ξ : ℝ) := by
  obtain ⟨w0, w1, w2⟩ := sr2h2qem_wt_val (fun t => (S.sr2h2qemD t : ℝ))
  rw [Fin.sum_univ_three, w0, w1, w2]
  unfold testWF
  rw [if_pos (by decide), if_pos (by decide), if_neg (by decide), Finset.sum_filter,
    Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun pc _ => S.sr2h2qem_coef pc orig ξ]
  have h := S.sr2h2qem_iwF_obj hS ξ
  have h' : ((∑ pc : Fin S.nPc2, S.sr2h2qemΩ (S.keys2.get pc).1.val *
      (S.geo2 orig ξ).pcIwF2 pc : ℕ) : ℝ) = ((2 * S.sr2h2qemObj ξ : ℕ) : ℝ) := by rw [h]
  push_cast at h'
  exact h'

end Sr2hpySel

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
# Hub planner stage E, math: the candidate bounds over frame edges (`ModSr2Hub2PlanQCoreEMCand`)

Prefix `sr2h2qem`. **`sr2h2qem_candN`**: `CandN t = 2^w · candTest2 t` (the RAM's integer
candidate bound, a sum over frame edges of `CW t (etup x) · |L(u,j)|·H_0[v,j]`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

/-- **`pcCand2` as a cell sum.** -/
theorem sr2h2qem_cand_cells {nPools : ℕ} (orig : Fin S.nSub → Fin nPools)
    (ξ : ℕ → ZMod (2 ^ E.w)) (pc : Fin S.nPc2) :
    (S.geo2 orig ξ).pcCand2 pc =
      ∑ r' : Fin ((S.geo2 orig ξ).pcs pc).rows.length,
        ∑ j' : Fin ((S.geo2 orig ξ).pcs pc).cols.length,
          (((S.geo2 orig ξ).pcAct pc r' j').map
            (S.sr2h2qemFC (S.keys2.get pc).1.val ((S.geo2 orig ξ).pcV pc r')
              ((S.geo2 orig ξ).pcJ pc j'))).sum := by
  classical
  unfold Sr2hp2Geo.pcCand2
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun j' _ => ?_
  have e : ∀ i : Fin E.x.n,
      (if srRootEyMask E.x i ((S.geo2 orig ξ).pcJ pc j') = true then
        (((S.geo2 orig ξ).pcAct pc r' j').map fun x =>
            ((rootInstOfListInst E.x E.w).L x.2.1 ((S.geo2 orig ξ).pcJ pc j')).card).sum *
          ((rootInstOfListInst E.x E.w).E ((S.geo2 orig ξ).pcV pc r') i).card
      else 0) =
      if srRootEyMask E.x i ((S.geo2 orig ξ).pcJ pc j') = true then
        (((S.geo2 orig ξ).pcAct pc r' j').map fun x =>
            ((rootInstOfListInst E.x E.w).L x.2.1 ((S.geo2 orig ξ).pcJ pc j')).card *
          ((rootInstOfListInst E.x E.w).E ((S.geo2 orig ξ).pcV pc r') i).card).sum
      else 0 := by
    intro i
    split_ifs
    · rw [List.sum_map_mul_right]
    · rfl
  rw [Finset.sum_congr rfl fun i _ => e i, sr2h2qem_sum_ite_list]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  unfold sr2h2qemFC srDemHist
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hm : srRootEyMask E.x i ((S.geo2 orig ξ).pcJ pc j') = true
  · simp only [hm, ↓reduceIte]
    have : Subsingleton (ZMod (2 ^ 0)) := (show Subsingleton (ZMod 1) from inferInstance)
    rw [Finset.filter_true_of_mem fun d _ => Subsingleton.elim _ _]
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, mul_zero]

/-- Half the class weight. -/
noncomputable def sr2h2qemCH (t : Fin 3) (τ : ℕ) : ℕ :=
  if τ < S.dat.lab.nT then
    (if t.val < 2 then
      (if S.sr2h2qemRc τ = t.val ∧ (sr2hpcParT E S.dat.lab τ).tail = false then
        2 ^ S.sr2h2qemK τ * 2 ^ (E.w - (sr2hpcParT E S.dat.lab τ).wRed) else 0)
    else 2 * 2 ^ (E.w - (sr2hpcParT E S.dat.lab τ).wRed))
  else 0

theorem sr2h2qem_CW_eq (t : Fin 3) (τ : ℕ) : S.sr2h2qemCW t τ = 2 * S.sr2h2qemCH t τ := by
  unfold sr2h2qemCW sr2h2qemCH
  split_ifs <;> ring

/-- `CandN` over pieces. -/
theorem sr2h2qem_candN_pcs {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (t : Fin 3) :
    S.sr2h2qemCandN t = ∑ pc : Fin S.nPc2,
      S.sr2h2qemCH t (S.keys2.get pc).1.val * (S.geo2 orig S.Fr.ξ).pcCand2 pc := by
  simp_rw [S.sr2h2qem_cand_cells orig S.Fr.ξ, S.sr2h2qem_pc_kv orig S.Fr.ξ]
  rw [S.sr2h2qem_pcs_edges hS _ (fun τ hτ => by unfold sr2h2qemCH; rw [if_neg (by omega)])
    S.sr2h2qemFC (fun τ v j x hL => by
      unfold sr2h2qemFC; rw [Finset.not_nonempty_iff_eq_empty.1 hL, Finset.card_empty, zero_mul])]
  unfold sr2h2qemCandN
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sr2h2qem_CW_eq]
  show _ = 2 * (_ * S.sr2h2qemCandE x)
  ring

theorem sr2h2qem_rc_val (pc : Fin S.nPc2) :
    (S.rc (S.rk2 pc)).val = S.sr2h2qemRc (S.keys2.get pc).1.val := by
  show (if S.dat.lab.pop (S.keys2.get pc).1.val = 0 then (0 : Fin 2) else 1).val = _
  unfold sr2h2qemRc
  split_ifs <;> rfl

theorem sr2h2qem_pow_split (r : ℕ) (hr : r ≤ E.w) :
    (2 : ℝ) ^ E.w = 2 ^ (E.w - r) * 2 ^ r := by
  rw [← pow_add, Nat.sub_add_cancel hr]

/-- **The integer candidate bounds**: `CandN t = 2^w · candTest2 t`. -/
theorem sr2h2qem_candN {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (t : Fin 3) : (S.sr2h2qemCandN t : ℝ) = 2 ^ E.w * S.candTest2 orig t := by
  rw [S.sr2h2qem_candN_pcs hS t]
  push_cast
  unfold candTest2
  by_cases ht : t.val < 2
  · rw [if_pos ht, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun pc _ => ?_
    have hτ : (S.keys2.get pc).1.val < S.dat.lab.nT := (S.keys2.get pc).1.isLt
    have htl : (S.pcs2 pc).tail = (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val).tail := rfl
    have hwr : (S.pcs2 pc).wRed = (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val).wRed := rfl
    unfold sr2h2qemCH
    rw [if_pos hτ, if_pos ht, S.sr2h2qem_rc_val pc, htl]
    split_ifs with hc
    · rw [S.sr2h2qem_wt2_eq pc (htl ▸ hc.2), hwr,
        sr2h2qem_pow_split _ (S.sr2h2qem_wRed_le (S.keys2.get pc).1.val)]
      push_cast
      field_simp
    · simp
  · rw [if_neg ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun pc _ => ?_
    have hτ : (S.keys2.get pc).1.val < S.dat.lab.nT := (S.keys2.get pc).1.isLt
    have hwr : (S.pcs2 pc).wRed = (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val).wRed := rfl
    unfold sr2h2qemCH
    rw [if_pos hτ, if_neg ht, hwr,
      sr2h2qem_pow_split _ (S.sr2h2qem_wRed_le (S.keys2.get pc).1.val)]
    push_cast
    field_simp

end Sr2hpySel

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
# Hub planner stage E, math: the final reduction (`ModSr2Hub2PlanQCoreEMMain`)

Prefix `sr2h2qem`. **`sr2h2qem_phase`**: if the RAM's phases `g : Fin nCls → Fin 2^w` satisfy
the greedy bound `2^w · phaseObj (sr2h2qemEdges S lst hne) g ≤ phaseTableSum …` (stage D's edge
list `lst`) and `S.Fr.ξ = sr2lcExt (g ·)`, then `Sr2h2sPhase S orig`.

Route: `phaseObj g = sr2h2qemObj (ext g)` (`sr2h2qem_phaseObj_eq`, the `Fin Q ↔ ZMod` cast);
`Σ_t (Π_{s≠t} D s)·testWF = 2·Obj` (`sr2h2qem_obj`); `CandN t = 2^w·candTest2 t`
(`sr2h2qem_candN`); then `sr2h2qcE_three` with `D t = max 1 (CandN t)`, `c = 2^w`, and
`test2 ≤ testW ≤ testWF`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2h2qem_fin_sub_cast {Q : ℕ} [NeZero Q] (x y : Fin Q) :
    (((x - y : Fin Q).val : ℕ) : ZMod Q) = (x.val : ZMod Q) - (y.val : ZMod Q) := by
  rw [Fin.sub_def]
  simp only
  rw [ZMod.natCast_mod]
  push_cast [Nat.cast_sub y.isLt.le]
  simp; ring

theorem sr2h2qem_castFin_bij (w : ℕ) :
    Function.Bijective (fun d : Fin (2 ^ w) => ((d.val : ℕ) : ZMod (2 ^ w))) := by
  have : NeZero (2 ^ w) := ⟨by positivity⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun d₁ d₂ h => ?_, by simp [ZMod.card]⟩
  have := congrArg ZMod.val h
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt d₁.isLt, Nat.mod_eq_of_lt d₂.isLt] at this
  exact Fin.ext this

theorem sr2h2qem_ext_cls {w n : ℕ} (ξ : Fin n → ZMod (2 ^ w)) (i : Fin n) :
    sr2lcExt ξ i.val = ξ i := by
  simp [sr2lcExt]

/-- Summing over `Fin`-valued phases is summing over `ZMod`-valued phases. -/
theorem sr2h2qem_sum_cast {V w : ℕ} {β : Type*} [AddCommMonoid β]
    (Φ : (Fin V → ZMod (2 ^ w)) → β) :
    ∑ g : Fin V → Fin (2 ^ w), Φ (fun c => (((g c).val : ℕ) : ZMod (2 ^ w))) = ∑ ξ, Φ ξ :=
  Fintype.sum_equiv
    (Equiv.piCongrRight fun _ => Equiv.ofBijective _ (sr2h2qem_castFin_bij w)) _ _
    (fun _ => rfl)

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

/-- **The phase objective of the edge list is the RAM objective** at the cast phases. -/
theorem sr2h2qem_phaseObj_eq (lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)) (hnd : lst.Nodup)
    (hset : lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F)
    (hne : ∀ e : Fin lst.length, S.Fr.F.cls (lst[e].2.2.1, lst[e].2.2.2) ≠
      S.Fr.F.cls (lst[e].1, S.sub lst[e].2.1))
    (g : Fin S.Fr.F.nCls → Fin (2 ^ E.w)) :
    haveI : NeZero (2 ^ E.w) := ⟨by positivity⟩
    phaseObj (S.sr2h2qemEdges lst hne) g =
      S.sr2h2qemObj (sr2lcExt fun c => (((g c).val : ℕ) : ZMod (2 ^ E.w))) := by
  have : NeZero (2 ^ E.w) := ⟨by positivity⟩
  set ξ : ℕ → ZMod (2 ^ E.w) := sr2lcExt fun c => (((g c).val : ℕ) : ZMod (2 ^ E.w))
  set f : Sr2lcEdge E.x.n E.x.n S.nSub → ℕ := fun x => S.sr2h2qemΩ (S.dat.lab.etup x) *
    S.sr2h2qemCost x (ξ (S.Fr.F.cls (x.2.2.1, x.2.2.2)).val - ξ (S.Fr.F.cls (x.1, S.sub x.2.1)).val)
  have hlist : ∑ e : Fin lst.length, f lst[e] = S.sr2h2qemObj ξ := by
    refine (Fin.sum_univ_fun_getElem lst f).trans ?_
    unfold sr2h2qemObj
    rw [← hset, List.sum_toFinset _ hnd]
  rw [← hlist]
  unfold phaseObj
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [sr2h2qemEdges, f, ξ, sr2h2qem_ext_cls]
  rw [sr2h2qem_fin_sub_cast]

/-- **The final reduction of stage E.** -/
theorem sr2h2qem_phase {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)) (hnd : lst.Nodup)
    (hset : lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F)
    (hne : ∀ e : Fin lst.length, S.Fr.F.cls (lst[e].2.2.1, lst[e].2.2.2) ≠
      S.Fr.F.cls (lst[e].1, S.sub lst[e].2.1))
    (g : Fin S.Fr.F.nCls → Fin (2 ^ E.w))
    (hg : haveI : NeZero (2 ^ E.w) := ⟨by positivity⟩
      2 ^ E.w * phaseObj (S.sr2h2qemEdges lst hne) g ≤ phaseTableSum (S.sr2h2qemEdges lst hne))
    (hξ : S.Fr.ξ = sr2lcExt fun c => (((g c).val : ℕ) : ZMod (2 ^ E.w))) :
    Sr2h2sPhase S orig := by
  have : NeZero (2 ^ E.w) := ⟨by positivity⟩
  set edges := S.sr2h2qemEdges lst hne
  set ξ0 : Fin S.Fr.F.nCls → ZMod (2 ^ E.w) := fun c => (((g c).val : ℕ) : ZMod (2 ^ E.w))
  -- averaging, in `ℕ`
  have havg : (2 ^ E.w) ^ S.Fr.F.nCls * phaseObj edges g ≤ ∑ g', phaseObj edges g' := by
    have hs := sr2h2qcE_sum_obj edges
    refine Nat.le_of_mul_le_mul_left ?_ (NeZero.pos (2 ^ E.w))
    calc 2 ^ E.w * ((2 ^ E.w) ^ S.Fr.F.nCls * phaseObj edges g)
        = (2 ^ E.w) ^ S.Fr.F.nCls * (2 ^ E.w * phaseObj edges g) := by ring
      _ ≤ (2 ^ E.w) ^ S.Fr.F.nCls * phaseTableSum edges := Nat.mul_le_mul_left _ hg
      _ = 2 ^ E.w * ∑ g', phaseObj edges g' := hs.symm
  have hsum : ∑ g', phaseObj edges g' = ∑ ξ : Fin S.Fr.F.nCls → ZMod (2 ^ E.w),
      S.sr2h2qemObj (S.extξ ξ) := by
    rw [Finset.sum_congr rfl fun g' _ => S.sr2h2qem_phaseObj_eq lst hnd hset hne g']
    exact sr2h2qem_sum_cast (fun ξ => S.sr2h2qemObj (sr2lcExt ξ))
  have h0 : phaseObj edges g = S.sr2h2qemObj (S.extξ ξ0) := S.sr2h2qem_phaseObj_eq lst hnd hset hne g
  have hcard : (Fintype.card (Fin S.Fr.F.nCls → ZMod (2 ^ E.w)) : ℝ) =
      ((2 ^ E.w) ^ S.Fr.F.nCls : ℕ) := by simp [ZMod.card]
  -- the three tests
  have hD : ∀ t, (0 : ℝ) < (S.sr2h2qemD t : ℝ) := fun t => by
    unfold sr2h2qemD; exact_mod_cast lt_of_lt_of_le one_pos (le_max_left _ _)
  have h3 := sr2h2qcE_three (X := Fin S.Fr.F.nCls → ZMod (2 ^ E.w))
    (fun t ξ => S.testWF orig (S.extξ ξ) t) (fun t => S.candTest2 orig t)
    (fun t => (S.sr2h2qemD t : ℝ)) (2 ^ E.w) ξ0
    (fun t ξ => by
      unfold testWF
      split_ifs
      · exact Finset.sum_nonneg fun pc _ => mul_nonneg (S.sr2h2s_wt2_nonneg pc) (Nat.cast_nonneg _)
      · exact Finset.sum_nonneg fun pc _ => by positivity)
    (fun t => S.sr2h2qcE_testWF_sum orig hS t) (by positivity) hD
    (fun t => by
      rw [← S.sr2h2qem_candN hS t]; unfold sr2h2qemD; exact_mod_cast le_max_right _ _)
    (fun t ht => by
      have h := S.sr2h2qem_candN hS t
      have hpos : (0 : ℝ) < (S.sr2h2qemCandN t : ℝ) := by rw [h]; positivity
      have h1 : 1 ≤ S.sr2h2qemCandN t := by exact_mod_cast hpos
      rw [← h]; unfold sr2h2qemD; rw [max_eq_right h1])
    (by
      simp_rw [S.sr2h2qem_obj hS]
      rw [← Finset.mul_sum, hcard, ← h0]
      have : (((2 ^ E.w) ^ S.Fr.F.nCls * phaseObj edges g : ℕ) : ℝ) ≤
          ((∑ ξ : Fin S.Fr.F.nCls → ZMod (2 ^ E.w), S.sr2h2qemObj (S.extξ ξ) : ℕ) : ℝ) := by
        rw [← hsum]; exact_mod_cast havg
      push_cast at this ⊢
      linarith)
  intro t
  have e1 := S.sr2h2s_test2_le_W orig S.Fr.ξ t
  have e2 := S.sr2h2qcE_testW_le orig S.Fr.ξ t
  have hξ' : S.Fr.ξ = S.extξ ξ0 := hξ
  rw [hξ'] at e1 e2 ⊢
  have := h3 t
  linarith

end Sr2hpySel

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
# Hub planner stage E, math: word bounds of the integer objective (`ModSr2Hub2PlanQCoreEMWords`)

Prefix `sr2h2qem`.
Root instances have `|L|, |E| ≤ 1`, so `H_r ≤ n` and `Cost ≤ n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Order − saving is at most `1` on a family's range. -/
theorem sr2h2qem_ow_le (f : Fin 6) (x : ℚ) (h1 : srFamAnchorL2 f ≤ x)
    (h2 : x ≤ srFamStop2 f) : srFamOrder2 f x - srFamSaving2 f x ≤ 1 := by
  fin_cases f <;>
    simp only [srFamOrder2, srFamSaving2, srFamAnchorL2, srFamAnchorR2, srFamAnchorW0_2,
      srFamAnchorW1_2, srFamAnchorD0_2, srFamAnchorD1_2, srFamStop2] at * <;>
    norm_num at * <;> linarith

/-- The final arithmetic. -/
theorem sr2h2qem_arith (n q Q0 A : ℕ) (hq : q ≤ 16 * Q0) (hQA : Q0 * A ≤ n) (hA : 1 ≤ A)
    (hn : 1000 ≤ n) :
    75 * n ^ 12 * (q * A) ^ 3 ≤ n ^ 17 ∧ 75 * n ^ 9 * (q * A) ^ 2 ≤ n ^ 17 ∧
      5 * n ^ 4 * (q * A) ≤ n ^ 17 ∧ 4 * n * q ≤ n ^ 17 := by
  have hqA : q * A ≤ 16 * n := by
    calc q * A ≤ 16 * Q0 * A := Nat.mul_le_mul_right _ hq
      _ = 16 * (Q0 * A) := by ring
      _ ≤ 16 * n := Nat.mul_le_mul_left _ hQA
  have hq' : q ≤ 16 * n :=
    calc q = q * 1 := by ring
      _ ≤ q * A := Nat.mul_le_mul_left _ hA
      _ ≤ 16 * n := hqA
  have h1 : (q * A) ^ 3 ≤ (16 * n) ^ 3 := Nat.pow_le_pow_left hqA 3
  have h2 : (q * A) ^ 2 ≤ (16 * n) ^ 2 := Nat.pow_le_pow_left hqA 2
  have hn2 : 307200 ≤ n ^ 2 := by nlinarith
  have hp : ∀ k, k ≤ 15 → n ^ k ≤ n ^ 15 := fun k hk => Nat.pow_le_pow_right (by omega) hk
  have hfin : ∀ c k, c ≤ 307200 → k ≤ 15 → c * n ^ k ≤ n ^ 17 := fun c k hc hk =>
    calc c * n ^ k ≤ 307200 * n ^ 15 := Nat.mul_le_mul hc (hp k hk)
      _ ≤ n ^ 2 * n ^ 15 := Nat.mul_le_mul_right _ hn2
      _ = n ^ 17 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc 75 * n ^ 12 * (q * A) ^ 3 ≤ 75 * n ^ 12 * (16 * n) ^ 3 := Nat.mul_le_mul_left _ h1
      _ = 307200 * n ^ 15 := by ring
      _ ≤ n ^ 17 := hfin _ _ le_rfl le_rfl
  · calc 75 * n ^ 9 * (q * A) ^ 2 ≤ 75 * n ^ 9 * (16 * n) ^ 2 := Nat.mul_le_mul_left _ h2
      _ = 19200 * n ^ 11 := by ring
      _ ≤ n ^ 17 := hfin _ _ (by norm_num) (by norm_num)
  · calc 5 * n ^ 4 * (q * A) ≤ 5 * n ^ 4 * (16 * n) := Nat.mul_le_mul_left _ hqA
      _ = 80 * n ^ 5 := by ring
      _ ≤ n ^ 17 := hfin _ _ (by norm_num) (by norm_num)
  · calc 4 * n * q ≤ 4 * n * (16 * n) := Nat.mul_le_mul_left _ hq'
      _ = 64 * n ^ 2 := by ring
      _ ≤ n ^ 17 := hfin _ _ (by norm_num) (by norm_num)

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

theorem sr2h2qem_H_le (r : ℕ) (v j : Fin E.x.n) (δ : ZMod (2 ^ r)) :
    srDemHist (rootInstOfListInst E.x E.w) (srRootEyMask E.x) r v j δ ≤ E.x.n := by
  unfold srDemHist
  calc _ ≤ ∑ _i : Fin E.x.n, 1 := Finset.sum_le_sum fun i _ => by
        split_ifs
        · exact (Finset.card_filter_le _ _).trans (sr2h2md_root_E_card _ _ _ _)
        · exact Nat.zero_le _
    _ = E.x.n := by simp

theorem sr2h2qem_cost_le (x : Sr2lcEdge E.x.n E.x.n S.nSub) (d : ZMod (2 ^ E.w)) :
    S.sr2h2qemCost x d ≤ E.x.n := by
  unfold sr2h2qemCost
  calc _ ≤ ((rootInstOfListInst E.x E.w).L x.1 x.2.1).card • E.x.n :=
        Finset.sum_le_card_nsmul _ _ _ fun l0 _ => sr2h2qem_H_le _ _ _ _
    _ ≤ 1 • E.x.n := Nat.mul_le_mul_right _ (sr2h2md_root_L_card _ _ _ _)
    _ = E.x.n := one_smul _ _

theorem sr2h2qem_candE_le (x : Sr2lcEdge E.x.n E.x.n S.nSub) : S.sr2h2qemCandE x ≤ E.x.n := by
  unfold sr2h2qemCandE
  calc _ ≤ 1 * E.x.n := Nat.mul_le_mul (sr2h2md_root_L_card _ _ _ _) (sr2h2qem_H_le _ _ _ _)
    _ = E.x.n := one_mul _

/-- `2^K ≤ n` on non-tail tuples. -/
theorem sr2h2qem_powK_le (τ : ℕ) (ht : (sr2hpcParT E S.dat.lab τ).tail = false)
    (hn : 0 < E.x.n) : 2 ^ S.sr2h2qemK τ ≤ E.x.n := by
  obtain ⟨-, -, hI, -⟩ := sr2hpc_par_F E (S.dat.lab.sig τ) ht
  have hle := sr2h2qem_ow_le _ _ hI.1 hI.2
  have hN : (sr2hpcParT E S.dat.lab τ).N = sr2hpcN E.x.n := rfl
  have hL : Nat.log2 (sr2hpcParT E S.dat.lab τ).N ≤ Nat.log2 E.x.n := by
    rw [hN]; unfold sr2hpcN; rw [Nat.log2_two_pow]; omega
  have hK : S.sr2h2qemK τ ≤ Nat.log2 (sr2hpcParT E S.dat.lab τ).N := by
    unfold sr2h2qemK
    rw [Int.toNat_le, Int.ceil_le]
    push_cast
    have h0 : (0 : ℚ) ≤ (Nat.log2 (sr2hpcParT E S.dat.lab τ).N : ℚ) := Nat.cast_nonneg _
    nlinarith
  calc 2 ^ S.sr2h2qemK τ ≤ 2 ^ Nat.log2 E.x.n := Nat.pow_le_pow_right (by norm_num) (hK.trans hL)
    _ ≤ E.x.n := Nat.log2_self_le (by omega)

theorem sr2h2qem_CW_le (hn : 0 < E.x.n) (t : Fin 3) (τ : ℕ) :
    S.sr2h2qemCW t τ ≤ 4 * E.x.n * 2 ^ E.w := by
  have hr : 2 ^ (E.w - (sr2hpcParT E S.dat.lab τ).wRed) ≤ 2 ^ E.w :=
    Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  unfold sr2h2qemCW
  split_ifs with h1 h2 h3
  · have hK := S.sr2h2qem_powK_le τ h3.2 hn
    calc 2 ^ S.sr2h2qemK τ * 2 ^ (E.w - (sr2hpcParT E S.dat.lab τ).wRed) * 2
        ≤ E.x.n * 2 ^ E.w * 2 := by gcongr
      _ = 2 * (E.x.n * 2 ^ E.w) := by ring
      _ ≤ 4 * (E.x.n * 2 ^ E.w) := by omega
      _ = 4 * E.x.n * 2 ^ E.w := by ring
  · exact Nat.zero_le _
  · calc 4 * 2 ^ (E.w - (sr2hpcParT E S.dat.lab τ).wRed) ≤ 4 * 1 * 2 ^ E.w := by
          rw [mul_one]; exact Nat.mul_le_mul_left _ hr
      _ ≤ 4 * E.x.n * 2 ^ E.w := by gcongr; omega
  · exact Nat.zero_le _

/-- **Word bounds of the integer objective.** -/
theorem sr2h2qem_words (hn : 1000 ≤ E.x.n)
    (hq : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n)
    (hEd : (sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F).card ≤
      E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100)) :
    (∀ x d, S.sr2h2qemCost x d ≤ E.x.n) ∧ (∀ x, S.sr2h2qemCandE x ≤ E.x.n) ∧
    (∀ t τ, S.sr2h2qemCW t τ ≤ E.x.n ^ 17) ∧ (∀ t, S.sr2h2qemCandN t ≤ E.x.n ^ 17) ∧
    (∀ t, S.sr2h2qemD t ≤ E.x.n ^ 17) ∧ (∀ τ, S.sr2h2qemΩ τ ≤ E.x.n ^ 17) ∧
    ∀ (lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)), lst.Nodup →
      lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F →
      ∀ hne, haveI : NeZero (2 ^ E.w) := ⟨by positivity⟩
        phaseTableSum (S.sr2h2qemEdges lst hne) ≤ E.x.n ^ 17 := by
  set n := E.x.n with hn_def
  set q := 2 ^ E.w with hq_def
  set A := 2 ^ (Nat.log2 n * 38 / 100) with hA_def
  set Q0 := 2 ^ srQWinExp2 n with hQ0
  set nE := (sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F).card with hnE
  have hn0 : 0 < n := by omega
  have hA1 : 1 ≤ A := Nat.one_le_two_pow
  have hQA : Q0 * A ≤ n := by
    rw [hQ0, hA_def, ← pow_add]
    refine (Nat.pow_le_pow_right (by norm_num) ?_).trans (Nat.log2_self_le (by omega))
    unfold srQWinExp2; omega
  obtain ⟨a1, a2, a3, a4⟩ := sr2h2qem_arith n q Q0 A hq hQA hA1 hn
  set B := nE * (4 * n * q * n) + 1 with hB
  have hqA1 : 1 ≤ q * A := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hBb : B ≤ 5 * n ^ 4 * (q * A) := by
    have h1 : nE * (4 * n * q * n) ≤ 4 * n ^ 4 * (q * A) := by
      calc nE * (4 * n * q * n) ≤ n ^ 2 * A * (4 * n * q * n) := Nat.mul_le_mul_right _ hEd
        _ = 4 * n ^ 4 * (q * A) := by ring
    have h2 : 1 ≤ n ^ 4 * (q * A) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B = nE * (4 * n * q * n) + 1 := hB
      _ ≤ 4 * n ^ 4 * (q * A) + n ^ 4 * (q * A) := Nat.add_le_add h1 h2
      _ = 5 * n ^ 4 * (q * A) := by ring
  have hCN : ∀ t, S.sr2h2qemCandN t ≤ nE * (4 * n * q * n) := fun t => by
    unfold sr2h2qemCandN
    refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_).trans (le_of_eq (smul_eq_mul _ _))
    exact Nat.mul_le_mul (S.sr2h2qem_CW_le hn0 t _) (S.sr2h2qem_candE_le x)
  have hD : ∀ t, S.sr2h2qemD t ≤ B := fun t => by
    unfold sr2h2qemD; exact max_le (by rw [hB]; omega) ((hCN t).trans (by rw [hB]; omega))
  have hΩ : ∀ τ, S.sr2h2qemΩ τ ≤ 3 * n * (B * B) := fun τ => by
    unfold sr2h2qemΩ
    split_ifs with h1 h2 h3
    · calc 0 + 2 * S.sr2h2qemD 0 * S.sr2h2qemD 1 ≤ 2 * B * B := by
            rw [zero_add, mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hD 0) (hD 1))
        _ ≤ 3 * n * (B * B) := by nlinarith
    · have hK := S.sr2h2qem_powK_le τ (by simpa using h2) hn0
      calc 2 ^ S.sr2h2qemK τ * (S.sr2h2qemD 1 * S.sr2h2qemD 2) + 2 * S.sr2h2qemD 0 * S.sr2h2qemD 1
          ≤ n * (B * B) + 2 * B * B := by
            rw [mul_assoc 2]
            exact Nat.add_le_add (Nat.mul_le_mul hK (Nat.mul_le_mul (hD 1) (hD 2)))
              (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hD 0) (hD 1)))
        _ ≤ 3 * n * (B * B) := by nlinarith
    · have hK := S.sr2h2qem_powK_le τ (by simpa using h2) hn0
      calc 2 ^ S.sr2h2qemK τ * (S.sr2h2qemD 0 * S.sr2h2qemD 2) + 2 * S.sr2h2qemD 0 * S.sr2h2qemD 1
          ≤ n * (B * B) + 2 * B * B := by
            rw [mul_assoc 2]
            exact Nat.add_le_add (Nat.mul_le_mul hK (Nat.mul_le_mul (hD 0) (hD 2)))
              (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hD 0) (hD 1)))
        _ ≤ 3 * n * (B * B) := by nlinarith
    · exact Nat.zero_le _
  have hBB : 3 * n * (B * B) ≤ 75 * n ^ 9 * (q * A) ^ 2 := by
    have := Nat.mul_le_mul hBb hBb
    calc 3 * n * (B * B) ≤ 3 * n * (5 * n ^ 4 * (q * A) * (5 * n ^ 4 * (q * A))) :=
          Nat.mul_le_mul_left _ this
      _ = 75 * n ^ 9 * (q * A) ^ 2 := by ring
  refine ⟨S.sr2h2qem_cost_le, S.sr2h2qem_candE_le, fun t τ => (S.sr2h2qem_CW_le hn0 t τ).trans a4,
    fun t => ((hCN t).trans (by rw [hB]; omega)).trans (hBb.trans a3),
    fun t => (hD t).trans (hBb.trans a3), fun τ => (hΩ τ).trans (hBB.trans a2), ?_⟩
  intro lst hnd hset hne
  have : NeZero (2 ^ E.w) := ⟨by positivity⟩
  have hlen : lst.length = nE := by rw [hnE, ← hset, List.toFinset_card_of_nodup hnd]
  unfold phaseTableSum
  calc ∑ e : Fin lst.length, ∑ d : Fin (2 ^ E.w), (S.sr2h2qemEdges lst hne e).cost d
      ≤ ∑ _e : Fin lst.length, ∑ _d : Fin (2 ^ E.w), 3 * n * (B * B) * n :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun d _ =>
          Nat.mul_le_mul (hΩ _) (S.sr2h2qem_cost_le _ _)
    _ = nE * (q * (3 * n * (B * B) * n)) := by simp [hlen, hq_def]
    _ ≤ n ^ 2 * A * (q * (75 * n ^ 9 * (q * A) ^ 2 * n)) :=
        Nat.mul_le_mul hEd (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hBB))
    _ = 75 * n ^ 12 * (q * A) ^ 3 := by ring
    _ ≤ n ^ 17 := a1

end Sr2hpySel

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
# Hub planner stage E: the greedy phases and the reduction (`ModSr2Hub2PlanQCoreEGPhase`)

Prefix `sr2h2qeg`. `sr2h2qeg_phase_meets`: from the edge records, the buckets, the descriptors, the
residue and histogram tables (semantic forms below) the greedy class loop writes phases `g`
at `PH` with `Sr2h2sPhase` for the selection with `ξ = sr2lcExt g`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qeg_len_le (x : ListInst) (w : ℕ) (u j : Fin x.n) (lv : ℕ → ℕ) (qlo qhi : ℕ)
    (hinj : Set.InjOn (fun q => ((lv q : ℕ) : ZMod (2 ^ w))) (Finset.Ico qlo qhi : Set ℕ))
    (himg : (Finset.Ico qlo qhi).image (fun q => ((lv q : ℕ) : ZMod (2 ^ w))) =
      (rootInstOfListInst x w).L u j) : qhi - qlo ≤ 1 := by
  have h := sr2h2md_root_L_card x w u j
  rw [← himg, Finset.card_image_of_injOn hinj, Nat.card_Ico] at h
  exact h

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)

/-- The selection with the phases `ξ`. -/
abbrev withξ (ξ : ℕ → ZMod (2 ^ E.w)) : Sr2hpySel E sr2hrdD.rg M :=
  { S with Fr := { S.Fr with ξ := ξ } }

/-- **The procedure's sums are the edge costs of `sr2h2qemEdges`.** -/
theorem sr2h2qeg_hcost (lst : List (Sr2lcEdge E.x.n E.x.n S.nSub))
    (hne : ∀ e : Fin lst.length, S.Fr.F.cls (lst[e].2.2.1, lst[e].2.2.2) ≠
      S.Fr.F.cls (lst[e].1, S.sub lst[e].2.1))
    (p : ℕ) (hp : p < lst.length) (Ωf mf qlo qhi : ℕ) (hvf : ℕ → ℕ) (lv : ℕ → ℕ)
    (hΩ : Ωf = S.sr2h2qemΩ (S.dat.lab.etup lst[p]))
    (hm : mf = 2 ^ (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed)
    (hv : ∀ x, hvf x = srDemHist (rootInstOfListInst E.x E.w) (srRootEyMask E.x)
      (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed lst[p].2.2.1 lst[p].2.1
      ((x : ℕ) : ZMod (2 ^ (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed)))
    (hlv : ∀ q, qlo ≤ q → q < qhi → lv q < 2 ^ E.w)
    (hinj : Set.InjOn (fun q => ((lv q : ℕ) : ZMod (2 ^ E.w))) (Finset.Ico qlo qhi : Set ℕ))
    (himg : (Finset.Ico qlo qhi).image (fun q => ((lv q : ℕ) : ZMod (2 ^ E.w))) =
      (rootInstOfListInst E.x E.w).L lst[p].1 lst[p].2.1)
    (ξo dir s : ℕ) (hξo : ξo < 2 ^ E.w) (hs : s < 2 ^ E.w) (hdir : dir = 0 ∨ dir = 1) :
    haveI : NeZero (2 ^ E.w) := ⟨by positivity⟩
    sr2h2qerESum (2 ^ E.w) Ωf mf hvf ξo dir lv qlo qhi s =
      sr2lcpECost (S.sr2h2qemEdges lst hne) p ξo dir s := by
  have : NeZero (2 ^ E.w) := ⟨by positivity⟩
  rw [sr2h2qer_ecost_df _ p hp]
  have hr := S.sr2h2qem_wRed_le (S.dat.lab.etup lst[p])
  have hvf' : hvf = fun x => srDemHist (rootInstOfListInst E.x E.w) (srRootEyMask E.x)
      (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed lst[p].2.2.1 lst[p].2.1
      ((x : ℕ) : ZMod (2 ^ (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed)) :=
    funext hv
  subst hΩ hm
  rw [hvf']
  rw [sr2h2qeg_esum_eq hr _ _ _ lv qlo qhi hlv hinj himg ξo dir s hξo hs hdir]
  simp only [sr2h2qemEdges, sr2h2qemCost]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The greedy pass and the reduction.** -/
theorem sr2h2qeg_phase_meets {nPools : ℕ} {orig : Fin S.nSub → Fin nPools}
    (hS : ∀ ξ, (S.withξ ξ).OK orig)
    (lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)) (hnd : lst.Nodup)
    (hset : lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F)
    (hne : ∀ e : Fin lst.length, S.Fr.F.cls (lst[e].2.2.1, lst[e].2.2.2) ≠
      S.Fr.F.cls (lst[e].1, S.sub lst[e].2.1))
    {P : Program} {i iPE d : ℕ} {μ : ℕ → ℤ} {EA HEAD NXT BUF PH LV : ℕ}
    (hP : P[i]? = some (sr2lcpGBody iPE)) (hPE : P[iPE]? = some sr2h2qerPEBody)
    (ca cb qlo qhi HBr dsc Ωf REDf mf : ℕ → ℕ) (hvf : ℕ → ℕ → ℕ) (lv : ℕ → ℕ)
    (hca : ∀ p (hp : p < lst.length), ca p = (S.Fr.F.cls (lst[p].2.2.1, lst[p].2.2.2)).val)
    (hcb : ∀ p (hp : p < lst.length), cb p = (S.Fr.F.cls (lst[p].1, S.sub lst[p].2.1)).val)
    (hrec : ∀ p < lst.length, μ (EA + 6 * p) = (ca p : ℤ) ∧ μ (EA + 6 * p + 1) = (cb p : ℤ) ∧
      μ (EA + 6 * p + 2) = (qlo p : ℤ) ∧ μ (EA + 6 * p + 3) = (qhi p : ℤ) ∧
      μ (EA + 6 * p + 4) = (HBr p : ℤ) ∧ μ (EA + 6 * p + 5) = (dsc p : ℤ))
    (hLL : ∀ c < S.Fr.F.nCls, Sr2lcpLL μ NXT (μ (HEAD + c))
      (sr2lcpBk (fun q => max (ca q) (cb q)) lst.length c))
    (hD : ∀ p < lst.length, μ (dsc p) = (Ωf p : ℤ) ∧ μ (dsc p + 1) = (REDf p : ℤ) ∧
      (∀ n < 3 * 2 ^ E.w, μ (REDf p + n) = ((n % mf p : ℕ) : ℤ)) ∧
      (∀ x < mf p, μ (HBr p + x) = (hvf p x : ℤ)) ∧
      ∀ q, qlo p ≤ q → q < qhi p → μ (LV + q) = (lv q : ℤ) ∧ lv q < 2 ^ E.w)
    (hgeo : ∀ p < lst.length, 0 < mf p ∧ qlo p ≤ qhi p ∧ REDf p + 3 * 2 ^ E.w ≤ BUF ∧
      HBr p + mf p ≤ BUF ∧ LV + qhi p ≤ BUF ∧ dsc p + 2 ≤ BUF)
    (hΩ : ∀ p (hp : p < lst.length), Ωf p = S.sr2h2qemΩ (S.dat.lab.etup lst[p]))
    (hm : ∀ p (hp : p < lst.length),
      mf p = 2 ^ (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed)
    (hv : ∀ p (hp : p < lst.length) x, hvf p x = srDemHist (rootInstOfListInst E.x E.w)
      (srRootEyMask E.x) (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed lst[p].2.2.1
      lst[p].2.1 ((x : ℕ) : ZMod (2 ^ (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed)))
    (hinj : ∀ p (hp : p < lst.length),
      Set.InjOn (fun q => ((lv q : ℕ) : ZMod (2 ^ E.w))) (Finset.Ico (qlo p) (qhi p) : Set ℕ))
    (himg : ∀ p (hp : p < lst.length), (Finset.Ico (qlo p) (qhi p)).image
      (fun q => ((lv q : ℕ) : ZMod (2 ^ E.w))) =
      (rootInstOfListInst E.x E.w).L lst[p].1 lst[p].2.1)
    (bEA : EA + 6 * lst.length ≤ BUF) (bH : HEAD + S.Fr.F.nCls ≤ BUF)
    (bN : NXT + lst.length ≤ BUF) (bBP : BUF + 2 ^ E.w ≤ PH)
    (hsp : PH + S.Fr.F.nCls ≤ E.lim.space) (hsw : (E.lim.space : ℤ) ≤ E.lim.word)
    (h6w : (6 : ℤ) ≤ E.lim.word) (hQw : (3 * 2 ^ E.w : ℤ) ≤ E.lim.word)
    (hn : 1000 ≤ E.x.n) (hq : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n)
    (hEd : (sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F).card ≤
      E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100))
    (hword : ((E.x.n ^ 17 : ℕ) : ℤ) ≤ E.lim.word) (hd : d < E.lim.depth) :
    haveI : NeZero (2 ^ E.w) := ⟨by positivity⟩
    Meets E.lim P i d [(S.Fr.F.nCls : ℤ), ((2 ^ E.w : ℕ) : ℤ), ((0 : ℕ) : ℤ), (PH : ℤ),
      (HEAD : ℤ), (NXT : ℤ), (BUF : ℤ), (EA : ℤ), (LV : ℤ), ((0 : ℕ) : ℤ)] μ
      (sr2lcpGTime (2 ^ E.w) S.Fr.F.nCls (sr2lcpBk (fun q => max (ca q) (cb q)) lst.length)
        (fun p => sr2h2qerPETime (2 ^ E.w) (qlo p) (qhi p)))
      fun _ μ' => (∃ ξ : ℕ → ZMod (2 ^ E.w), Sr2h2sPhase (S.withξ ξ) orig ∧
          Sr2lcPhasesAt μ' PH S.Fr.F.nCls ξ) ∧
        ∀ a, (a < PH ∨ PH + S.Fr.F.nCls ≤ a) → (a < BUF ∨ BUF + 2 ^ E.w ≤ a) → μ' a = μ a := by
  have : NeZero (2 ^ E.w) := ⟨by positivity⟩
  have hsub : ∀ x ∈ lst, x ∈ sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F := fun x hx => by
    rw [← hset]; exact List.mem_toFinset.2 hx
  have hwords := (S.sr2h2qem_words hn hq hEd).2.2.2.2.2.2 lst hnd hset hne
  set edges := S.sr2h2qemEdges lst hne with hedges
  have hmeets := sr2h2qeg_meets (lim := E.lim) (P := P) (i := i) (iPE := iPE) (d := d) (μ := μ)
    (EA := EA) (HEAD := HEAD) (NXT := NXT) (BUF := BUF) (PH := PH) (LV := LV) edges hP hPE
    ca cb qlo qhi HBr dsc Ωf REDf mf hvf lv
    (fun p hp => hca p hp) (fun p hp => hcb p hp)
    (fun p hp => by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hrec p hp
      refine ⟨?_, ?_, a3, a4, a5, a6⟩
      · rw [a1, hca p hp]; rfl
      · rw [a2, hcb p hp]; rfl)
    hLL hD hgeo
    (fun p hp ξo hξo dir hdir s hs => S.sr2h2qeg_hcost lst hne p hp (Ωf p) (mf p) (qlo p) (qhi p)
      (hvf p) lv (hΩ p hp) (hm p hp) (hv p hp) (fun q h1 h2 => (hD p hp).2.2.2.2 q h1 h2 |>.2)
      (hinj p hp) (himg p hp) ξo dir s hξo hs hdir)
    bEA bH bN bBP hsp hsw h6w hQw (le_trans (by exact_mod_cast hwords) hword) hd
  refine hmeets.mono le_rfl fun r μ' h => ⟨?_, h.2⟩
  set g := greedyPhase edges with hg
  set ξ : ℕ → ZMod (2 ^ E.w) := sr2lcExt fun c => (((g c).val : ℕ) : ZMod (2 ^ E.w)) with hξ
  refine ⟨ξ, ?_, fun c hc => ?_⟩
  · exact (S.withξ ξ).sr2h2qem_phase (hS ξ) lst hnd hset hne g (greedyPhase_bound edges) rfl
  · rw [h.1 c hc]
    have : ξ c = (((g ⟨c, hc⟩).val : ℕ) : ZMod (2 ^ E.w)) := sr2h2qem_ext_cls
      (fun c => (((g c).val : ℕ) : ZMod (2 ^ E.w))) ⟨c, hc⟩
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (g ⟨c, hc⟩).isLt]

end Sr2hpySel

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
# Hub planner stage E: time arithmetic of the greedy (`ModSr2Hub2PlanQCoreEGTime`)

Prefix `sr2h2qeg`. `sr2h2qeg_time_arith`: `nE·(74Q + 261) + 40V + 10 ≤ 20000·n^{2.7}`-size
for `nE ≤ n²·2^{⌊0.38 L⌋}`, `Q ≤ 16·2^{srQWinExp2 n}`, `V ≤ 64 n²`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qeg_S (n : ℕ) : srExpSizeExact n (27 / 10) = 2 ^ (Nat.log2 n * 27 / 10) := by
  unfold srExpSizeExact srDyadicExpExact
  have h1 : ((27 : ℚ) / 10).num = 27 := by norm_num
  have h2 : ((27 : ℚ) / 10).den = 10 := by norm_num
  rw [h1, h2]; rfl

theorem sr2h2qeg_n_sq (n : ℕ) : n ^ 2 ≤ 4 * 2 ^ (2 * Nat.log2 n) := by
  have h : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : n ^ 2 ≤ (2 ^ (Nat.log2 n + 1)) ^ 2 := Nat.pow_le_pow_left h.le 2
  calc n ^ 2 ≤ (2 ^ (Nat.log2 n + 1)) ^ 2 := h2
    _ = 4 * 2 ^ (2 * Nat.log2 n) := by
      rw [← pow_mul]; rw [show (Nat.log2 n + 1) * 2 = 2 * Nat.log2 n + 2 by ring, pow_add]; ring

theorem sr2h2qeg_fin (a b X Y Z : ℕ) (h1 : a ≤ Z) (h2 : Z ≤ 6000 * Y)
    (h3 : b ≤ 40 * (64 * (4 * X))) (h4 : X ≤ Y) (hY : 1 ≤ Y) :
    a + b + 10 ≤ 20000 * Y := by omega

theorem sr2h2qeg_time_arith (n nE Q V : ℕ) (_hn : 1 ≤ n)
    (hE : nE ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100))
    (hQ : Q ≤ 16 * 2 ^ srQWinExp2 n) (hV : V ≤ 64 * n ^ 2) :
    nE * (74 * Q + 261) + 40 * V + 10 ≤ 20000 * srExpSizeExact n (27 / 10) := by
  rw [sr2h2qeg_S]
  set L := Nat.log2 n with hL
  have hsq := sr2h2qeg_n_sq n
  have hexp : 2 * L + Nat.log2 n * 38 / 100 + srQWinExp2 n ≤ L * 27 / 10 := by
    unfold srQWinExp2; omega
  have hA : 2 ^ (2 * L) * 2 ^ (L * 38 / 100) * 2 ^ srQWinExp2 n ≤ 2 ^ (L * 27 / 10) := by
    rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hexp
  have hB : 2 ^ (2 * L) ≤ 2 ^ (L * 27 / 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 1 ≤ 2 ^ srQWinExp2 n := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (L * 38 / 100) := Nat.one_le_two_pow
  have h3 : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
  have hnE : nE * (74 * Q + 261) ≤ 4 * 2 ^ (2 * L) * 2 ^ (L * 38 / 100) * (74 * Q + 261) :=
    Nat.mul_le_mul_right _ (hE.trans (Nat.mul_le_mul_right _ hsq))
  have hQ' : 74 * Q + 261 ≤ 1500 * 2 ^ srQWinExp2 n := by omega
  have hnE2 : nE * (74 * Q + 261) ≤ 4 * 2 ^ (2 * L) * 2 ^ (L * 38 / 100) *
      (1500 * 2 ^ srQWinExp2 n) := hnE.trans (Nat.mul_le_mul_left _ hQ')
  have hV' : 40 * V ≤ 40 * (64 * (4 * 2 ^ (2 * L))) :=
    Nat.mul_le_mul_left _ ((hV.trans (Nat.mul_le_mul_left _ hsq)))
  have e1 : 4 * 2 ^ (2 * L) * 2 ^ (L * 38 / 100) * (1500 * 2 ^ srQWinExp2 n) =
      6000 * (2 ^ (2 * L) * 2 ^ (L * 38 / 100) * 2 ^ srQWinExp2 n) := by ring
  have : 6000 * (2 ^ (2 * L) * 2 ^ (L * 38 / 100) * 2 ^ srQWinExp2 n) ≤ 6000 * 2 ^ (L * 27 / 10) :=
    Nat.mul_le_mul_left _ hA
  exact sr2h2qeg_fin _ _ _ _ _ hnE2 (e1 ▸ this) hV' hB (Nat.one_le_two_pow)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner stage E: the facts handed to the greedy (`ModSr2Hub2PlanQCoreEGIn`)

Prefix `sr2h2qeg`. `Sr2h2qegIn S lst μ …`: the post of the RAM steps 1-3 in semantic form (edge
records, buckets, descriptors, residue and histogram tables, the donor keys). It is exactly the
memory hypothesis block of `sr2h2qeg_phase_meets`. `sr2h2qeg_in_meets` restates that theorem
with the block as a structure.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The memory facts of the greedy pass. `BUF` is the end of all data, `PH = BUF + 2^w`. -/
structure Sr2h2qegIn {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)
    (lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)) (μ : ℕ → ℤ) (EA HEAD NXT BUF LV : ℕ)
    (ca cb qlo qhi HBr dsc Ωf REDf mf : ℕ → ℕ) (hvf : ℕ → ℕ → ℕ) (lv : ℕ → ℕ) : Prop where
  hca : ∀ p (hp : p < lst.length), ca p = (S.Fr.F.cls (lst[p].2.2.1, lst[p].2.2.2)).val
  hcb : ∀ p (hp : p < lst.length), cb p = (S.Fr.F.cls (lst[p].1, S.sub lst[p].2.1)).val
  hrec : ∀ p < lst.length, μ (EA + 6 * p) = (ca p : ℤ) ∧ μ (EA + 6 * p + 1) = (cb p : ℤ) ∧
    μ (EA + 6 * p + 2) = (qlo p : ℤ) ∧ μ (EA + 6 * p + 3) = (qhi p : ℤ) ∧
    μ (EA + 6 * p + 4) = (HBr p : ℤ) ∧ μ (EA + 6 * p + 5) = (dsc p : ℤ)
  hLL : ∀ c < S.Fr.F.nCls, Sr2lcpLL μ NXT (μ (HEAD + c))
    (sr2lcpBk (fun q => max (ca q) (cb q)) lst.length c)
  hD : ∀ p < lst.length, μ (dsc p) = (Ωf p : ℤ) ∧ μ (dsc p + 1) = (REDf p : ℤ) ∧
    (∀ n < 3 * 2 ^ E.w, μ (REDf p + n) = ((n % mf p : ℕ) : ℤ)) ∧
    (∀ x < mf p, μ (HBr p + x) = (hvf p x : ℤ)) ∧
    ∀ q, qlo p ≤ q → q < qhi p → μ (LV + q) = (lv q : ℤ) ∧ lv q < 2 ^ E.w
  hgeo : ∀ p < lst.length, 0 < mf p ∧ qlo p ≤ qhi p ∧ REDf p + 3 * 2 ^ E.w ≤ BUF ∧
    HBr p + mf p ≤ BUF ∧ LV + qhi p ≤ BUF ∧ dsc p + 2 ≤ BUF
  hΩ : ∀ p (hp : p < lst.length), Ωf p = S.sr2h2qemΩ (S.dat.lab.etup lst[p])
  hm : ∀ p (hp : p < lst.length),
    mf p = 2 ^ (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed
  hv : ∀ p (hp : p < lst.length) x, hvf p x = srDemHist (rootInstOfListInst E.x E.w)
    (srRootEyMask E.x) (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed lst[p].2.2.1
    lst[p].2.1 ((x : ℕ) : ZMod (2 ^ (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed))
  hinj : ∀ p (hp : p < lst.length),
    Set.InjOn (fun q => ((lv q : ℕ) : ZMod (2 ^ E.w))) (Finset.Ico (qlo p) (qhi p) : Set ℕ)
  himg : ∀ p (hp : p < lst.length), (Finset.Ico (qlo p) (qhi p)).image
    (fun q => ((lv q : ℕ) : ZMod (2 ^ E.w))) =
    (rootInstOfListInst E.x E.w).L lst[p].1 lst[p].2.1
  bEA : EA + 6 * lst.length ≤ BUF
  bH : HEAD + S.Fr.F.nCls ≤ BUF
  bN : NXT + lst.length ≤ BUF

/-- Every edge has at most one donor key. -/
theorem Sr2h2qegIn.len_le {E : Sr2PlanEnv} {M : ℕ} {S : Sr2hpySel E sr2hrdD.rg M}
    {lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)} {μ : ℕ → ℤ} {EA HEAD NXT BUF LV : ℕ}
    {ca cb qlo qhi HBr dsc Ωf REDf mf : ℕ → ℕ} {hvf : ℕ → ℕ → ℕ} {lv : ℕ → ℕ}
    (I : Sr2h2qegIn S lst μ EA HEAD NXT BUF LV ca cb qlo qhi HBr dsc Ωf REDf mf hvf lv) :
    ∀ p < lst.length, qhi p - qlo p ≤ 1 := fun p hp =>
  sr2h2qeg_len_le E.x E.w lst[p].1 lst[p].2.1 lv (qlo p) (qhi p) (I.hinj p hp) (I.himg p hp)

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
# Hub planner stage E: the tail of the stage body (`ModSr2Hub2PlanQCoreEGTail`)

Prefix `sr2h2qeg`. After the pre-stage call (result `R1` in local 8, `RD` in local 7) the tail loads the
header `[PH, V, Q, HEAD, NXT, EA, LV]` at `RD`, rebuilds locals `0..9` as the greedy's arguments
`[V, Q, 0, PH, HEAD, NXT, R1, EA, LV, 0]`, calls the greedy `iG` and returns `PH + V`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The tail of the stage body. -/
def sr2h2qegTail (iG : ℕ) : Stmt :=
  .set 0 (M (v 7 +' k 1)) ;; (.set 1 (M (v 7 +' k 2)) ;; (.set 2 (k 0) ;;
  (.set 3 (M (v 7)) ;; (.set 4 (M (v 7 +' k 3)) ;; (.set 5 (M (v 7 +' k 4)) ;;
  (.set 6 (v 8) ;; (.set 8 (M (v 7 +' k 6)) ;; (.set 7 (M (v 7 +' k 5)) ;; (.set 9 (k 0) ;;
  (sr2h2qcCall iG 10 ;; .set 0 (v 3 +' v 0)))))))))))

/-- The greedy's argument list. -/
def sr2h2qegArgs (V Q PH HEAD NXT R1 EA LV : ℕ) : List ℤ :=
  [(V : ℤ), (Q : ℤ), 0, (PH : ℤ), (HEAD : ℤ), (NXT : ℤ), (R1 : ℤ), (EA : ℤ), (LV : ℤ), 0]

theorem sr2h2qeg_gv_hdr {lim : Limits} {loc μ : ℕ → ℤ} {RD j : ℕ} {x : ℤ}
    (h7 : loc 7 = (RD : ℤ)) (hj : j ≤ 6) (hw6 : 6 ≤ lim.word) (hsp : RD + 7 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hm : μ (RD + j) = x) :
    SrGives lim ⟨loc, μ⟩ (M (v 7 +' k j)) x := by
  have hle : ((RD + j : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : RD + j ≤ lim.space)) hsw
  refine sr_gv_load (a := RD + j) (sr_gv_addN (sr_gv_var h7) (sr_gv_const (c := j) (by omega)) hle)
    (by omega) hm

set_option maxHeartbeats 4000000 in
theorem sr2h2qeg_tail {lim : Limits} {P : Program} {d iG : ℕ} {μ : ℕ → ℤ} {T TG : ℕ}
    {Q' : State → Prop} {V Q PH HEAD NXT R1 EA LV RD : ℕ} (a0 a1 a2 a3 a4 a5 a6 : ℤ)
    (hhd : μ RD = (PH : ℤ) ∧ μ (RD + 1) = (V : ℤ) ∧ μ (RD + 2) = (Q : ℤ) ∧
      μ (RD + 3) = (HEAD : ℤ) ∧ μ (RD + 4) = (NXT : ℤ) ∧ μ (RD + 5) = (EA : ℤ) ∧
      μ (RD + 6) = (LV : ℤ))
    (hw6 : 6 ≤ lim.word) (hsp : RD + 7 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hPV : PH + V ≤ lim.space) (hd : d < lim.depth)
    (hG : Meets lim P iG (d + 1) (sr2h2qegArgs V Q PH HEAD NXT R1 EA LV) μ TG
      (fun r μ' => Q' ⟨Function.update (frame (sr2h2qegArgs V Q PH HEAD NXT R1 EA LV ++ [r])) 0
        ((PH + V : ℕ) : ℤ), μ'⟩))
    (hT : 400 + TG ≤ T) :
    Ends lim P d (sr2h2qegTail iG)
      ⟨frame [a0, a1, a2, a3, a4, a5, a6, (RD : ℤ), (R1 : ℤ)], μ⟩ T Q' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hhd
  unfold sr2h2qegTail
  have key : ∀ loc : ℕ → ℤ, loc = frame (sr2h2qegArgs V Q PH HEAD NXT R1 EA LV) →
      ∀ T' : ℕ, 30 + TG ≤ T' →
      Ends lim P d (sr2h2qcCall iG 10 ;; .set 0 (v 3 +' v 0)) ⟨loc, μ⟩ T' Q' := by
    rintro loc rfl T' hT'
    refine sr2h2qc_stepThen (L := sr2h2qegArgs V Q PH HEAD NXT R1 EA LV) hG (fun r μ' hr => ?_)
      hd (by simp only [sr2h2qegArgs, List.length_cons, List.length_nil]; omega)
    have g3 : SrGives lim ⟨frame (sr2h2qegArgs V Q PH HEAD NXT R1 EA LV ++ [r]), μ'⟩ (v 3)
        (PH : ℤ) := sr_gv_var (by simp [frame, sr2h2qegArgs])
    have g0 : SrGives lim ⟨frame (sr2h2qegArgs V Q PH HEAD NXT R1 EA LV ++ [r]), μ'⟩ (v 0)
        (V : ℤ) := sr_gv_var (by simp [frame, sr2h2qegArgs])
    have hle : ((PH + V : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast hPV) hsw
    exact sr_set (((PH + V : ℕ) : ℤ)) hr (sr_gv_addN g3 g0 hle)
      (by simp only [Expr.cost, sr2h2qegArgs, List.length_cons, List.length_nil]; omega)
  have hg : ∀ (loc : ℕ → ℤ) (j : ℕ) (x : ℤ), loc 7 = (RD : ℤ) → j ≤ 6 → μ (RD + j) = x →
      SrGives lim ⟨loc, μ⟩ (M (v 7 +' k j)) x := fun loc j x h7 hj hm =>
    sr2h2qeg_gv_hdr h7 hj hw6 hsp hsw hm
  have hz : (0 : ℤ) ≤ lim.word := by omega
  have k0 : SrGives lim ⟨frame [a0, a1, a2, a3, a4, a5, a6, (RD : ℤ), (R1 : ℤ)], μ⟩ (k 0) ((0 : ℕ) : ℤ) :=
    sr_gv_const (c := 0) hz
  refine sr_setThen (V : ℤ) ?_ (hg _ 1 _ (by simp [frame]) (by omega) h1) (by simp [Expr.cost]; omega)
  refine sr_setThen (Q : ℤ) ?_ (hg _ 2 _ (by simp [frame]) (by omega) h2) (by simp [Expr.cost]; omega)
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (c := 0) hz) (by simp [Expr.cost]; omega)
  refine sr_setThen (PH : ℤ) ?_ (sr_gv_load (a := RD) (sr_gv_var (by simp [frame])) (by omega) h0)
    (by simp [Expr.cost]; omega)
  refine sr_setThen (HEAD : ℤ) ?_ (hg _ 3 _ (by simp [frame]) (by omega) h3) (by simp [Expr.cost]; omega)
  refine sr_setThen (NXT : ℤ) ?_ (hg _ 4 _ (by simp [frame]) (by omega) h4) (by simp [Expr.cost]; omega)
  refine sr_setThen (R1 : ℤ) ?_ (sr_gv_var (by simp [frame])) (by simp [Expr.cost]; omega)
  refine sr_setThen (LV : ℤ) ?_ (hg _ 6 _ (by simp [frame]) (by omega) h6) (by simp [Expr.cost]; omega)
  refine sr_setThen (EA : ℤ) ?_ (hg _ 5 _ (by simp [frame]) (by omega) h5) (by simp [Expr.cost]; omega)
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (c := 0) hz) (by simp [Expr.cost]; omega)
  refine key _ ?_ _ (by simp [Expr.cost]; omega)
  funext r
  simp only [sr2h2qegArgs, frame, Function.update_apply]
  rcases (by omega : r < 10 ∨ 10 ≤ r) with hr | hr
  · interval_cases r <;> simp
  · simp only [show r ≠ 9 by omega, show r ≠ 7 by omega, show r ≠ 8 by omega, show r ≠ 6 by omega,
      show r ≠ 5 by omega, show r ≠ 4 by omega, show r ≠ 3 by omega, show r ≠ 2 by omega,
      show r ≠ 1 by omega, show r ≠ 0 by omega, if_false]
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner stage E: the contract of the pre-stage and the stage (`ModSr2Hub2PlanQCoreEGTop`)

Prefix `sr2h2qce`. Stage E = the **pre-stage** (RAM steps 1-3: CTX words, the histogram folds, the
D-weights, the RED table, the edge records, descriptors and buckets) followed by the greedy pass
(`sr2lcpGBody`, `sr2h2qerPEBody`) and the return `PH + V`.

The pre-stage's region at `RD` has the header `[PH, V, Q, HEAD, NXT, EA, LV]`
(`PH = R1 + 2^w`, `R1` its end) and everything else below `R1`; its post is `Sr2h2qceFacts`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The post of the pre-stage** at its end `R1`, memory `μ`. -/
def Sr2h2qceFacts (M : ℕ) (E : Sr2PlanEnv) {nPools : ℕ} (A : Sr2h2qcSub E nPools)
    (φ : Sr2h2qcDig M A) (Fr : Sr2hpxFr E A.nSub) (RD R1 : ℕ) (μ : ℕ → ℤ) : Prop :=
  ∃ (lst : List (Sr2lcEdge E.x.n E.x.n (A.sel M φ Fr).nSub)) (EA HEAD NXT LV : ℕ)
    (ca cb qlo qhi HBr dsc Ωf REDf mf : ℕ → ℕ) (hvf : ℕ → ℕ → ℕ) (lv : ℕ → ℕ),
    lst.Nodup ∧ lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) (A.sel M φ Fr).sub
      (A.sel M φ Fr).Fr.F ∧
    μ RD = ((R1 + 2 ^ E.w : ℕ) : ℤ) ∧ μ (RD + 1) = ((A.sel M φ Fr).Fr.F.nCls : ℤ) ∧
    μ (RD + 2) = ((2 ^ E.w : ℕ) : ℤ) ∧ μ (RD + 3) = (HEAD : ℤ) ∧ μ (RD + 4) = (NXT : ℤ) ∧
    μ (RD + 5) = (EA : ℤ) ∧ μ (RD + 6) = (LV : ℤ) ∧ RD + 7 ≤ R1 ∧
    Sr2h2qegIn (A.sel M φ Fr) lst μ EA HEAD NXT R1 LV ca cb qlo qhi HBr dsc Ωf REDf mf hvf lv

/-- **The contract of the pre-stage**: stage arguments `[TC, nPools, POOL_IN, BASE, RA..RD]`. -/
def Sr2h2qcSpecEPre (M : ℕ) : Sr2h2qcSpec := fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ (μ : ℕ → ℤ) (RA RB RC RD : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (Fr : Sr2hpxFr E A.nSub),
    Sr2h2qcCtxD M E p BASE μ0 μ RA RB RC RD A φ Fr → nd.Ok E.lim RD (d + 3) →
    Meets E.lim Prog i (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD]) μ T
      fun r μ' => ∃ R1 : ℕ, Sr2h2qcRet RD ext μ r μ' R1 ∧ Sr2h2qceFacts M E A φ Fr RD R1 μ'

set_option linter.unusedVariables false in
def sr2h2qce_pre.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLib (Sr2h2qcSpecEPre M)) :
    Prop := True

/-- **The class count** of a frame selected by the (frame-only) rule: `nCls ≤ 64 n²`
(proved in `ModSr2Hub2PlanQCoreEGNcls`; taken as a hypothesis by `sr2h2qc_E_of_ncls`). -/
def Sr2h2qceNcls : Prop := ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 : ℕ,
    ∀ (N0 : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 →
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nPools : ℕ) (S : Sr2hpySel E sr2hrdD.rg M) (orig : Fin S.nSub → Fin nPools), S.OK orig →
      S.Fr.F.nCls ≤ 64 * E.x.n ^ 2

theorem sr2h2qce_q_le {n w : ℕ} (hn : 1000 ≤ n) (hq : 2 ^ w ≤ 16 * 2 ^ srQWinExp2 n) :
    3 * 2 ^ w ≤ n ^ 17 := by
  have h1 : 2 ^ srQWinExp2 n ≤ n := by
    refine le_trans (Nat.pow_le_pow_right (by norm_num) (show srQWinExp2 n ≤ Nat.log2 n by
      unfold srQWinExp2; omega)) (Nat.log2_self_le (by omega))
  have h2 : n ^ 2 ≤ n ^ 17 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 48 * n ≤ n ^ 2 := by nlinarith
  omega

set_option maxHeartbeats 4000000 in
/-- **The greedy pass from the pre-stage's facts.** -/
theorem sr2h2qce_greedy {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {R1 : ℕ} {μ : ℕ → ℤ}
    (lst : List (Sr2lcEdge E.x.n E.x.n (A.sel M φ Fr).nSub)) (hnd : lst.Nodup)
    (hset : lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) (A.sel M φ Fr).sub
      (A.sel M φ Fr).Fr.F)
    {EA HEAD NXT LV : ℕ} {ca cb qlo qhi HBr dsc Ωf REDf mf : ℕ → ℕ} {hvf : ℕ → ℕ → ℕ}
    {lv : ℕ → ℕ}
    (I : Sr2h2qegIn (A.sel M φ Fr) lst μ EA HEAD NXT R1 LV ca cb qlo qhi HBr dsc Ωf REDf mf hvf lv)
    (hS : ∀ ξ : ℕ → ZMod (2 ^ E.w), (A.sel M φ { Fr with ξ := ξ }).OK A.orig)
    {P : Program} {iG iPE d : ℕ}
    (hP : P[iG]? = some (sr2lcpGBody iPE)) (hPE : P[iPE]? = some sr2h2qerPEBody)
    (hsp : R1 + 2 ^ E.w + (A.sel M φ Fr).Fr.F.nCls ≤ E.lim.space)
    (hsw : (E.lim.space : ℤ) ≤ E.lim.word) (h6w : (6 : ℤ) ≤ E.lim.word)
    (hn : 1000 ≤ E.x.n) (hq : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n)
    (hEd : (sr2lcEdges (rootInstOfListInst E.x E.w) (A.sel M φ Fr).sub (A.sel M φ Fr).Fr.F).card ≤
      E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100))
    (hV : (A.sel M φ Fr).Fr.F.nCls ≤ 64 * E.x.n ^ 2)
    (hword : ((E.x.n ^ 17 : ℕ) : ℤ) ≤ E.lim.word) (hd : d < E.lim.depth) :
    Meets E.lim P iG d (sr2h2qegArgs (A.sel M φ Fr).Fr.F.nCls (2 ^ E.w) (R1 + 2 ^ E.w)
        HEAD NXT R1 EA LV) μ (20000 * srExpSizeExact E.x.n (27 / 10))
      fun _ μ' => (∃ ξ : ℕ → ZMod (2 ^ E.w), Sr2h2sPhase (A.sel M φ { Fr with ξ := ξ }) A.orig ∧
          Sr2lcPhasesAt μ' (R1 + 2 ^ E.w) (A.sel M φ Fr).Fr.F.nCls ξ) ∧
        ∀ a, (a < R1 + 2 ^ E.w ∨ R1 + 2 ^ E.w + (A.sel M φ Fr).Fr.F.nCls ≤ a) →
          (a < R1 ∨ R1 + 2 ^ E.w ≤ a) → μ' a = μ a := by
  have hne := (A.sel M φ Fr).sr2h2qem_hne (hS Fr.ξ) lst (fun x hx => by
    rw [← hset]; exact List.mem_toFinset.2 hx)
  have hQw : (3 * 2 ^ E.w : ℤ) ≤ E.lim.word :=
    le_trans (by exact_mod_cast sr2h2qce_q_le hn hq) hword
  have hm := (A.sel M φ Fr).sr2h2qeg_phase_meets (orig := A.orig) hS lst hnd hset hne hP hPE
    ca cb qlo qhi HBr dsc Ωf REDf mf hvf lv I.hca I.hcb I.hrec I.hLL I.hD I.hgeo I.hΩ I.hm I.hv
    I.hinj I.himg I.bEA I.bH I.bN (le_refl _) hsp hsw h6w hQw hn hq hEd hword hd
  refine hm.mono ?_ fun r μ' h => h
  have h1 := sr2h2qeg_time_le (fun q => max (ca q) (cb q)) lst.length
    (A.sel M φ Fr).Fr.F.nCls (2 ^ E.w) qlo qhi I.len_le
  have h2 := sr2h2qeg_time_arith E.x.n lst.length (2 ^ E.w) (A.sel M φ Fr).Fr.F.nCls
    (by omega) (by
      rw [← List.toFinset_card_of_nodup hnd, hset]; exact hEd) hq hV
  omega

/-! ## The code, the need and the extent -/

/-- The stage body: the pre-stage call, then the tail. -/
def sr2h2qceBody (iP iG : ℕ) : Stmt := sr2h2qcCall iP 8 ;; sr2h2qegTail iG

/-- The stage code at `o`: body, greedy, edge procedure, then the pre-stage. -/
def sr2h2qceCode (c : ℕ → List Stmt) (e o : ℕ) : List Stmt :=
  [sr2h2qceBody (sr2h2qcOff [c] (o + 3) 0 + e) (o + 1), sr2lcpGBody (o + 2), sr2h2qerPEBody] ++
    sr2h2qcCat [c] (o + 3)

theorem sr2h2qce_code_body {Prog : Program} {o : ℕ} {c : ℕ → List Stmt} {e : ℕ}
    (h : sr2hbAt Prog o (sr2h2qceCode c e o)) :
    Prog[o]? = some (sr2h2qceBody (sr2h2qcOff [c] (o + 3) 0 + e) (o + 1)) := by
  have := h 0 (by simp [sr2h2qceCode])
  simpa [sr2h2qceCode] using this

theorem sr2h2qce_code_G {Prog : Program} {o : ℕ} {c : ℕ → List Stmt} {e : ℕ}
    (h : sr2hbAt Prog o (sr2h2qceCode c e o)) :
    Prog[o + 1]? = some (sr2lcpGBody (o + 2)) := by
  have := h 1 (by simp [sr2h2qceCode])
  simpa [sr2h2qceCode] using this

theorem sr2h2qce_code_PE {Prog : Program} {o : ℕ} {c : ℕ → List Stmt} {e : ℕ}
    (h : sr2hbAt Prog o (sr2h2qceCode c e o)) :
    Prog[o + 2]? = some sr2h2qerPEBody := by
  have := h 2 (by simp [sr2h2qceCode])
  simpa [sr2h2qceCode] using this

theorem sr2h2qce_code_stage {Prog : Program} {o : ℕ} {c : ℕ → List Stmt} {e : ℕ}
    (h : sr2hbAt Prog o (sr2h2qceCode c e o)) :
    sr2hbAt Prog (sr2h2qcOff [c] (o + 3) 0) (c (sr2h2qcOff [c] (o + 3) 0)) :=
  sr2h2qc_cat_at [c] (o + 3) 0 (by simp) (by
    have := sr2h2qc_at_right h
    simpa using this)

/-- The stage's extent: the pre-stage's, then `Q + V`. -/
def sr2h2qceExt (xP : List ℕ → ℕ) (ps : List ℕ) : ℕ :=
  xP ps + ps.getD 1 0 + 64 * ps.getD 0 0 ^ 2

/-- The stage's need. -/
def sr2h2qceNeed (nP : List ℕ → Need) (xP : List ℕ → ℕ) (ps : List ℕ) : Need where
  word := (nP ps).word + ps.getD 0 0 ^ 17 + 100
  cells := sr2h2qceExt xP ps + (nP ps).cells + 8
  depth := 6 + (nP ps).depth

theorem sr2h2qce_const_pb (c : ℕ) : ∃ s k : ℕ, ∀ ps : List ℕ, c ≤ polyBound s k ps :=
  ⟨c, 0, fun ps => by
    unfold polyBound
    simp only [pow_zero, mul_one]
    exact Nat.lt_two_pow_self.le⟩

theorem sr2h2qce_el_le (l : List ℕ) (i : ℕ) : l.getD i 0 + 1 ≤ (l.map (· + 1)).prod := by
  induction l generalizing i with
  | nil => simp
  | cons x t ih =>
    have h1 : 1 ≤ (t.map (· + 1)).prod := by
      apply List.one_le_prod_of_one_le
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, _, rfl⟩ := hy; omega
    cases i with
    | zero => simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]; nlinarith
    | succ i =>
      have := ih i
      simp only [List.getD_cons_succ, List.map_cons, List.prod_cons]
      nlinarith

theorem sr2h2qce_el_pb (ps : List ℕ) (i k : ℕ) : ps.getD i 0 ^ k ≤ polyBound 0 k ps := by
  unfold polyBound
  rw [pow_zero, one_mul]
  exact Nat.pow_le_pow_left (by have := sr2h2qce_el_le ps i; omega) k

theorem sr2h2qce_ext_poly {xP : List ℕ → ℕ} (hx : ∃ s k : ℕ, ∀ ps, xP ps ≤ polyBound s k ps) :
    ∃ s k : ℕ, ∀ ps, sr2h2qceExt xP ps ≤ polyBound s k ps := by
  obtain ⟨s1, k1, h1⟩ := hx
  refine ⟨s1 + 7, k1 + 2, fun ps => ?_⟩
  have e := sr2h2qc_pb_add s1 7 (k1 + 2) ps
  have m1 := sr2h2qc_pb_mono (show s1 ≤ s1 by omega) (show k1 ≤ k1 + 2 by omega) ps
  have m2 := sr2h2qc_pb_mono (show 0 ≤ s1 by omega) (show 1 ≤ k1 + 2 by omega) ps
  have m3 := sr2h2qc_pb_mono (show 0 ≤ s1 by omega) (show 2 ≤ k1 + 2 by omega) ps
  have a1 := h1 ps
  have a2 := sr2h2qce_el_pb ps 1 1
  have a3 := sr2h2qce_el_pb ps 0 2
  simp only [pow_one] at a2
  unfold sr2h2qceExt
  omega

theorem sr2h2qce_need_poly {nP : List ℕ → Need} {xP : List ℕ → ℕ} (hn : PolyNeedN nP)
    (hx : ∃ s k : ℕ, ∀ ps, xP ps ≤ polyBound s k ps) : PolyNeedN (sr2h2qceNeed nP xP) := by
  obtain ⟨s1, k1, h1⟩ := hn
  obtain ⟨s2, k2, h2⟩ := sr2h2qce_ext_poly hx
  obtain ⟨s3, k3, h3⟩ := sr2h2qce_const_pb 100
  obtain ⟨s4, k4, h4⟩ := sr2h2qce_const_pb 8
  obtain ⟨s5, k5, h5⟩ := sr2h2qce_const_pb 6
  let S := s1 + s2 + s3 + s4 + s5
  let K := k1 + k2 + k3 + k4 + k5 + 17
  have m : ∀ s k, s ≤ S → k ≤ K → ∀ ps, polyBound s k ps ≤ polyBound S K ps :=
    fun s k hs hk ps => sr2h2qc_pb_mono hs hk ps
  have e := fun ps => sr2h2qc_pb_add S 3 K ps
  refine ⟨S + 3, K, fun ps => ⟨?_, ?_, ?_⟩⟩
  · have a := m 0 17 (by omega) (by omega) ps
    have b := m s1 k1 (by omega) (by omega) ps
    have c := m s3 k3 (by omega) (by omega) ps
    have := sr2h2qce_el_pb ps 0 17
    have := (h1 ps).1
    have := h3 ps
    have := e ps
    simp only [sr2h2qceNeed]
    omega
  · have b := m s1 k1 (by omega) (by omega) ps
    have c := m s2 k2 (by omega) (by omega) ps
    have d := m s4 k4 (by omega) (by omega) ps
    have := (h1 ps).2.1
    have := h2 ps
    have := h4 ps
    have := e ps
    simp only [sr2h2qceNeed]
    omega
  · have b := m s1 k1 (by omega) (by omega) ps
    have c := m s5 k5 (by omega) (by omega) ps
    have := (h1 ps).2.2
    have := h5 ps
    have := e ps
    simp only [sr2h2qceNeed]
    omega

theorem sr2h2qce_bud (C k n : ℕ) :
    20500 * srExpSizeExact n (27 / 10) ≤ sr2plBudget (C + 20500) k (27 / 10) n -
      sr2plBudget C k (27 / 10) n := by
  rw [sr2h2qc_bud_add]
  have h1 : 1 ≤ (Nat.log2 n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  have : 20500 * srExpSizeExact n (27 / 10) ≤ sr2plBudget 20500 k (27 / 10) n := by
    unfold sr2plBudget
    calc 20500 * srExpSizeExact n (27 / 10) = 20500 * 1 * srExpSizeExact n (27 / 10) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) le_rfl
  omega



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner stage E: the class count (`ModSr2Hub2PlanQCoreEGNcls`)

`sr2h2qc_ncls_done`: `nCls ≤ 64 n²` of a selected frame, from `S.OK`: the frame is the affine frame
(`nCls = numR · nP = n · nSub`) and `hnSub : nSub ≤ 64 · 2^{⌊.68 lg n⌋} ≤ 64 n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcn_pow_le (n : ℕ) (hn : 0 < n) : 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) ≤ n :=
  le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.log2_self_le (by omega))

theorem sr2h2qcn_ncls_eq {E : Sr2PlanEnv} {M : ℕ} {nPools : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)
    (orig : Fin S.nSub → Fin nPools) (hS : S.OK orig) :
    S.Fr.F.nCls = E.x.n * S.nSub := by
  rw [hS.frame]; rfl

theorem sr2h2qc_ncls_done : ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 : ℕ,
    ∀ (N0 : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 →
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nPools : ℕ) (S : Sr2hpySel E sr2hrdD.rg M) (orig : Fin S.nSub → Fin nPools), S.OK orig →
      S.Fr.F.nCls ≤ 64 * E.x.n ^ 2 := by
  intro M _
  refine ⟨0, fun N0 planNeed E _ _ nPools S orig hS => ?_⟩
  rw [sr2h2qcn_ncls_eq S orig hS]
  have h1 := hS.hnSub
  have h2 := sr2h2qcn_pow_le E.x.n S.hn
  have h3 : S.nSub ≤ 64 * E.x.n := le_trans h1 (by omega)
  calc E.x.n * S.nSub ≤ E.x.n * (64 * E.x.n) := Nat.mul_le_mul_left _ h3
    _ = 64 * E.x.n ^ 2 := by ring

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
# Hub planner stage E: the tuple parameters in integer form (`ModSr2Hub2PlanQCoreERPar`)

Prefix `sr2h2qer`. The child parameters `sr2hpcPar E sig` that stage E needs (`tail`, `wRed`,
and the weight exponent `K = ⌈L·(order − saving)⌉₊`) as ℕ formulas in `e = sig.sum` and
`L = Nat.log2 N` (`L ≥ 1`), for the RAM's expression compiler:
* `sr2h2qer_tail_iff`: `tail ↔ 79 L < 250 e`;
* `sr2h2qer_fam_eq`: the family is `sr2h2qerFamN e L` (first stop above `e / L`);
* `sr2h2qer_wRed_eq`: `wRed = if tail then w else min w (sr2h2qerOrdN e L + 3)`;
* `sr2h2qer_K_eq`: the weight exponent is `sr2h2qerKN e L`.
The per-family constants: `L·order = (A L + B e)/C`, `L·(order − saving) = (A' L + B' e)/C'`.
-/

namespace APSPResearch.Modular.SharedRows

/-! ## Constant tables -/

/-- The family of `x = e / L`: the first `g` with `x ≤ stop g` (`5` if none). -/
def sr2h2qerFamN (e L : ℕ) : ℕ :=
  if e * 20000 ≤ 621 * L then 0 else if e * 20000 ≤ 891 * L then 1 else
  if e * 40000 ≤ 3783 * L then 2 else if e * 1000000000 ≤ 204899697 * L then 3 else
  if e * 1000000 ≤ 285937 * L then 4 else 5

/-- `L·order`: positive and negative parts of `A`, `B`, and `C`. -/
def sr2h2qerOAp : List ℕ := [4418967, 2126709, 1516143, 4621371, 16041, 16041]
def sr2h2qerOBp : List ℕ := [0, 100000, 710000, 0, 0, 0]
def sr2h2qerOBm : List ℕ := [1364000, 0, 0, 1054000, 0, 0]
def sr2h2qerOC : List ℕ := [13800000, 6750000, 5002500, 14782800, 50000, 50000]

/-- `L·(order − saving)`: `A' > 0`, `B' < 0`, `C'`. -/
def sr2h2qerKA : List ℕ := [40158686084457, 45752979507363, 3151940536267941, 92577065673719913,
  179295424002863213, 23569705602949831]
def sr2h2qerKB : List ℕ := [127833994820000, 119379107540000, 6328883956960000, 292825446486500000,
  552318491124000000, 73191622935000000]
def sr2h2qerKC : List ℕ := [230000000000000, 270000000000000, 20010000000000000, 554355000000000000,
  810590000000000000, 100210000000000000]

/-- `⌊max 0 (L·order)⌋`. -/
def sr2h2qerOrdN (e L : ℕ) : ℕ :=
  (sr2h2qerOAp.getD (sr2h2qerFamN e L) 0 * L + sr2h2qerOBp.getD (sr2h2qerFamN e L) 0 * e -
    sr2h2qerOBm.getD (sr2h2qerFamN e L) 0 * e) / sr2h2qerOC.getD (sr2h2qerFamN e L) 0

/-- `⌈max 0 (L·(order − saving))⌉`. -/
def sr2h2qerKN (e L : ℕ) : ℕ :=
  (sr2h2qerKA.getD (sr2h2qerFamN e L) 0 * L - sr2h2qerKB.getD (sr2h2qerFamN e L) 0 * e +
    sr2h2qerKC.getD (sr2h2qerFamN e L) 0 - 1) / sr2h2qerKC.getD (sr2h2qerFamN e L) 0

/-! ## Rounding -/

theorem sr2h2qer_ceil_nat (m C : ℕ) (hC : 0 < C) : ⌈(m : ℚ) / C⌉₊ = (m + C - 1) / C := by
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
    have := Nat.lt_div_mul_add (a := m + C - 1) hC
    have h : m ≤ (m + C - 1) / C * C := by omega
    exact_mod_cast h
  · rw [Nat.div_le_iff_le_mul_add_pred hC]
    have h1 : (m : ℚ) / C ≤ ⌈(m : ℚ) / C⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : m ≤ ⌈(m : ℚ) / C⌉₊ * C := by exact_mod_cast h1
    rw [mul_comm]; omega

theorem sr2h2qer_floor_sub (A B C : ℕ) :
    ⌊max 0 (((A : ℚ) - B) / C)⌋.toNat = (A - B) / C := by
  rw [Int.floor_toNat]
  rcases le_or_gt B A with h | h
  · have e : ((A : ℚ) - B) = ((A - B : ℕ) : ℚ) := by push_cast [h]; ring
    rw [e, max_eq_right (by positivity), Rat.natFloor_natCast_div_natCast]
  · rw [max_eq_left, show A - B = 0 by omega]
    · simp
    · apply div_nonpos_of_nonpos_of_nonneg
      · have : (A : ℚ) < B := by exact_mod_cast h
        linarith
      · positivity

theorem sr2h2qer_ceil_sub (A B C : ℕ) (hC : 0 < C) :
    (⌈((A : ℚ) - B) / C⌉).toNat = (A - B + C - 1) / C := by
  rw [Int.ceil_toNat]
  rcases le_or_gt B A with h | h
  · have e : ((A : ℚ) - B) = ((A - B : ℕ) : ℚ) := by push_cast [h]; ring
    rw [e, sr2h2qer_ceil_nat _ _ hC]
  · have hneg : ((A : ℚ) - B) / C ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · have : (A : ℚ) < B := by exact_mod_cast h
        linarith
      · positivity
    rw [Nat.ceil_eq_zero.2 hneg]
    have : A - B = 0 := by omega
    rw [this, zero_add, Nat.div_eq_of_lt (by omega)]

/-! ## The family identities -/

theorem sr2h2qer_ord_id (f : Fin 6) (e L : ℕ) (hL : L ≠ 0) :
    (L : ℚ) * srFamOrder2 f ((e : ℚ) / L) =
      (((sr2h2qerOAp.getD f 0 * L + sr2h2qerOBp.getD f 0 * e : ℕ) : ℚ) -
        ((sr2h2qerOBm.getD f 0 * e : ℕ) : ℚ)) / (sr2h2qerOC.getD f 0 : ℚ) := by
  have hL' : (L : ℚ) ≠ 0 := by exact_mod_cast hL
  fin_cases f <;>
    simp [srFamOrder2, srFamAnchorL2, srFamAnchorR2, srFamAnchorW0_2, srFamAnchorW1_2,
      sr2h2qerOAp, sr2h2qerOBp, sr2h2qerOBm, sr2h2qerOC] <;> field_simp <;> ring

theorem sr2h2qer_os_id (f : Fin 6) (e L : ℕ) (hL : L ≠ 0) :
    (L : ℚ) * (srFamOrder2 f ((e : ℚ) / L) - srFamSaving2 f ((e : ℚ) / L)) =
      (((sr2h2qerKA.getD f 0 * L : ℕ) : ℚ) - ((sr2h2qerKB.getD f 0 * e : ℕ) : ℚ)) /
        (sr2h2qerKC.getD f 0 : ℚ) := by
  have hL' : (L : ℚ) ≠ 0 := by exact_mod_cast hL
  fin_cases f <;>
    simp [srFamOrder2, srFamSaving2, srFamAnchorL2, srFamAnchorR2, srFamAnchorW0_2,
      srFamAnchorW1_2, srFamAnchorD0_2, srFamAnchorD1_2,
      sr2h2qerKA, sr2h2qerKB, sr2h2qerKC] <;> field_simp <;> ring

/-! ## The parameters -/

theorem sr2h2qer_dyadic (L : ℕ) (r : ℚ) :
    srDyadicExpExact L r = ⌊max 0 ((L : ℚ) * r)⌋.toNat := by
  unfold srDyadicExpExact
  rw [Int.floor_toNat]
  rcases le_or_gt 0 r with h | h
  · have hn : 0 ≤ r.num := Rat.num_nonneg.2 h
    have e : (L : ℚ) * r = ((L * r.num.toNat : ℕ) : ℚ) / (r.den : ℚ) := by
      have h1 : ((r.num.toNat : ℕ) : ℚ) = (r.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hn
      rw [Nat.cast_mul, h1, mul_div_assoc, Rat.num_div_den]
    rw [max_eq_right (by positivity), e, Rat.natFloor_natCast_div_natCast]
  · have hn : r.num < 0 := Rat.num_neg.2 h
    rw [Int.toNat_of_nonpos hn.le, mul_zero, Nat.zero_div, max_eq_left]
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le

section
variable (E : Sr2PlanEnv) (sig : List ℕ)

/-- The base exponent `L = log₂ N`. -/
theorem sr2h2qer_logN : Nat.log2 (sr2hpcPar E sig).N = Nat.log2 E.x.n * 199401 / 200000 := by
  show Nat.log2 (2 ^ ((Nat.log2 E.x.n * 199401) / 200000)) = _
  rw [Nat.log2_two_pow]

theorem sr2h2qer_x (hL : 1 ≤ Nat.log2 E.x.n * 199401 / 200000) :
    srExchRate (sr2hpcPar E sig).N (sr2hpcPar E sig).e =
      (sig.sum : ℚ) / ((Nat.log2 E.x.n * 199401 / 200000 : ℕ) : ℚ) := by
  unfold srExchRate
  rw [sr2h2qer_logN, max_eq_right (by exact_mod_cast hL)]
  rfl

theorem sr2h2qer_tail_iff (hL : 1 ≤ Nat.log2 E.x.n * 199401 / 200000) :
    (sr2hpcPar E sig).tail = true ↔ 79 * (Nat.log2 E.x.n * 199401 / 200000) < 250 * sig.sum := by
  rw [sr2hpc_par_tail, sr2h2qer_x E sig hL]
  obtain ⟨L, hLd⟩ : ∃ L, L = Nat.log2 E.x.n * 199401 / 200000 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = sig.sum := ⟨_, rfl⟩
  rw [← hLd, ← he]
  rw [← hLd] at hL
  have hL' : (0 : ℚ) < L := by exact_mod_cast hL
  unfold srTail2
  rw [div_lt_div_iff₀ (by norm_num) hL']
  constructor <;> intro h
  · have : ((79 * L : ℕ) : ℚ) < ((250 * e : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_mul]; push_cast; linarith
    exact_mod_cast this
  · have : ((79 * L : ℕ) : ℚ) < ((250 * e : ℕ) : ℚ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_mul] at this; push_cast at this; linarith

theorem sr2h2qer_famN_lt (e L : ℕ) : sr2h2qerFamN e L < 6 := by
  unfold sr2h2qerFamN; split_ifs <;> omega

theorem sr2h2qer_fam_eq (hL : 1 ≤ Nat.log2 E.x.n * 199401 / 200000)
    (htl : (sr2hpcPar E sig).tail = false) :
    (sr2hpcPar E sig).f = ⟨sr2h2qerFamN sig.sum (Nat.log2 E.x.n * 199401 / 200000),
      sr2h2qer_famN_lt _ _⟩ := by
  have hnt : ¬ (79 * (Nat.log2 E.x.n * 199401 / 200000) < 250 * sig.sum) := by
    rw [← sr2h2qer_tail_iff E sig hL]; simp [htl]
  show sr2hpcFam _ = _
  have hx := sr2h2qer_x E sig hL
  show sr2hpcFam (srExchRate (sr2hpcPar E sig).N (sr2hpcPar E sig).e) = _
  rw [hx]
  set L := Nat.log2 E.x.n * 199401 / 200000
  set e := sig.sum
  have hL' : (0 : ℚ) < L := by exact_mod_cast hL
  have key : ∀ (a b : ℕ), 0 < b → ((e : ℚ) / L ≤ (a : ℚ) / b ↔ e * b ≤ a * L) := by
    intro a b hb
    rw [div_le_div_iff₀ hL' (by exact_mod_cast hb)]
    constructor <;> intro h
    · exact_mod_cast h
    · exact_mod_cast h
  have key2 : ∀ (a b : ℕ), 0 < b → (¬ e * b ≤ a * L → (a : ℚ) / b < (e : ℚ) / L) := by
    intro a b hb h; exact lt_of_not_ge fun h' => h ((key a b hb).1 h')
  unfold sr2h2qerFamN
  split_ifs with h0 h1 h2 h3 h4
  · exact sr2hpc_fam_eq (by have := (key 621 20000 (by norm_num)).2 h0; simpa [srFamStop2] using this)
      (fun g hg => absurd hg (by simp))
  · refine sr2hpc_fam_eq (by have := (key 891 20000 (by norm_num)).2 h1
                             simpa [srFamStop2] using this) (fun g hg => ?_)
    fin_cases g
    · have := key2 621 20000 (by norm_num) h0; simpa [srFamStop2] using this
    all_goals simp [Fin.lt_def] at hg
  · refine sr2hpc_fam_eq (by have := (key 3783 40000 (by norm_num)).2 h2
                             simpa [srFamStop2] using this) (fun g hg => ?_)
    fin_cases g
    · have := key2 621 20000 (by norm_num) h0; simpa [srFamStop2] using this
    · have := key2 891 20000 (by norm_num) h1; simpa [srFamStop2] using this
    all_goals simp [Fin.lt_def] at hg
  · refine sr2hpc_fam_eq (by have := (key 204899697 1000000000 (by norm_num)).2 h3
                             simpa [srFamStop2] using this) (fun g hg => ?_)
    fin_cases g
    · have := key2 621 20000 (by norm_num) h0; simpa [srFamStop2] using this
    · have := key2 891 20000 (by norm_num) h1; simpa [srFamStop2] using this
    · have := key2 3783 40000 (by norm_num) h2; simpa [srFamStop2] using this
    all_goals simp [Fin.lt_def] at hg
  · refine sr2hpc_fam_eq (by have := (key 285937 1000000 (by norm_num)).2 h4
                             simpa [srFamStop2] using this) (fun g hg => ?_)
    fin_cases g
    · have := key2 621 20000 (by norm_num) h0; simpa [srFamStop2] using this
    · have := key2 891 20000 (by norm_num) h1; simpa [srFamStop2] using this
    · have := key2 3783 40000 (by norm_num) h2; simpa [srFamStop2] using this
    · have := key2 204899697 1000000000 (by norm_num) h3; simpa [srFamStop2] using this
    all_goals simp [Fin.lt_def] at hg
  · have h5 : e * 250 ≤ 79 * L := by omega
    refine sr2hpc_fam_eq (by have := (key 79 250 (by norm_num)).2 h5
                             simpa [srFamStop2] using this) (fun g hg => ?_)
    fin_cases g
    · have := key2 621 20000 (by norm_num) h0; simpa [srFamStop2] using this
    · have := key2 891 20000 (by norm_num) h1; simpa [srFamStop2] using this
    · have := key2 3783 40000 (by norm_num) h2; simpa [srFamStop2] using this
    · have := key2 204899697 1000000000 (by norm_num) h3; simpa [srFamStop2] using this
    · have := key2 285937 1000000 (by norm_num) h4; simpa [srFamStop2] using this
    all_goals simp [Fin.lt_def] at hg

end

theorem sr2h2qer_KC_pos (k : ℕ) (hk : k < 6) : 0 < sr2h2qerKC.getD k 0 := by
  interval_cases k <;> decide


section
variable (E : Sr2PlanEnv) (sig : List ℕ)

theorem sr2h2qer_wRed_eq (hL : 1 ≤ Nat.log2 E.x.n * 199401 / 200000) :
    (sr2hpcPar E sig).wRed =
      if 79 * (Nat.log2 E.x.n * 199401 / 200000) < 250 * sig.sum then E.w
      else min E.w (sr2h2qerOrdN sig.sum (Nat.log2 E.x.n * 199401 / 200000) + 3) := by
  have hti := sr2h2qer_tail_iff E sig hL
  by_cases ht : 79 * (Nat.log2 E.x.n * 199401 / 200000) < 250 * sig.sum
  · rw [if_pos ht]
    have : (sr2hpcPar E sig).tail = true := hti.2 ht
    simp only [sr2hpcPar] at this ⊢
    simp only [decide_eq_true_eq] at this
    rw [if_pos this]
  · rw [if_neg ht]
    have htf : (sr2hpcPar E sig).tail = false := by
      cases h : (sr2hpcPar E sig).tail
      · rfl
      · exact absurd (hti.1 h) ht
    have hf := sr2h2qer_fam_eq E sig hL htf
    have hx := sr2h2qer_x E sig hL
    have hnt : ¬ srTail2 < srExchRate (sr2hpcN E.x.n) sig.sum := by
      intro h; have : (sr2hpcPar E sig).tail = true := by simp [sr2hpcPar, h]
      rw [this] at htf; exact absurd htf (by decide)
    show (if srTail2 < srExchRate (sr2hpcN E.x.n) sig.sum then E.w
      else min E.w (srDyadicExpExact (Nat.log2 (sr2hpcN E.x.n))
        (srFamOrder2 (sr2hpcFam (srExchRate (sr2hpcN E.x.n) sig.sum))
          (srExchRate (sr2hpcN E.x.n) sig.sum)) + 3)) = _
    rw [if_neg hnt]
    congr 2
    have hf' : sr2hpcFam (srExchRate (sr2hpcN E.x.n) sig.sum) =
        ⟨sr2h2qerFamN sig.sum (Nat.log2 E.x.n * 199401 / 200000), sr2h2qer_famN_lt _ _⟩ := hf
    have hx' : srExchRate (sr2hpcN E.x.n) sig.sum =
        (sig.sum : ℚ) / ((Nat.log2 E.x.n * 199401 / 200000 : ℕ) : ℚ) := hx
    have hlog : Nat.log2 (sr2hpcN E.x.n) = Nat.log2 E.x.n * 199401 / 200000 := sr2h2qer_logN E sig
    rw [hf', hx', hlog, sr2h2qer_dyadic, sr2h2qer_ord_id _ _ _ (by omega), sr2h2qer_floor_sub]
    rfl

theorem sr2h2qer_K_eq (hL : 1 ≤ Nat.log2 E.x.n * 199401 / 200000)
    (htf : (sr2hpcPar E sig).tail = false) :
    (⌈(Nat.log2 (sr2hpcPar E sig).N : ℚ) *
      (srFamOrder2 (sr2hpcPar E sig).f
          (srExchRate (sr2hpcPar E sig).N (sr2hpcPar E sig).e) -
        srFamSaving2 (sr2hpcPar E sig).f
          (srExchRate (sr2hpcPar E sig).N (sr2hpcPar E sig).e))⌉).toNat =
      sr2h2qerKN sig.sum (Nat.log2 E.x.n * 199401 / 200000) := by
  rw [sr2h2qer_fam_eq E sig hL htf, sr2h2qer_x E sig hL, sr2h2qer_logN,
    sr2h2qer_os_id _ _ _ (by omega), sr2h2qer_ceil_sub _ _ _ (sr2h2qer_KC_pos _ (sr2h2qer_famN_lt _ _))]
  rfl

end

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
# Hub planner stage E: tuple-parameter expressions (`ModSr2Hub2PlanQCoreERExA`)

Prefix `sr2h2qer`. Building blocks for the per-edge expressions of stage E
(ModSr2LayNestedKindRamPeEx), with `Sr2lnkrexG` lemmas: context words `sr2h2qerCx`,
the family `sr2h2qerFamE` (= `sr2h2qerFamN`), the order `sr2h2qerOrdE` (= `sr2h2qerOrdN`),
the exponent `sr2h2qerKE` (= `sr2h2qerKN`) and the capped signature sum `sr2h2qerEcF`
(= `min (Σ sig) (L + 1)`).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE Finset

/-! ## Expressions -/

/-- Context word `k` (the context address is env level `3`). -/
def sr2h2qerCx (k : ℕ) : Sr2lnkrexE := .ld (.add (.v 3) (.c k))

/-- The family of `(e, L)` at levels `le`, `lL`. -/
def sr2h2qerFamE (le lL : ℕ) : Sr2lnkrexE :=
  .lt (.mul (.c 621) (.v lL)) (.mul (.c 20000) (.v le))
    (.lt (.mul (.c 891) (.v lL)) (.mul (.c 20000) (.v le))
      (.lt (.mul (.c 3783) (.v lL)) (.mul (.c 40000) (.v le))
        (.lt (.mul (.c 204899697) (.v lL)) (.mul (.c 1000000000) (.v le))
          (.lt (.mul (.c 285937) (.v lL)) (.mul (.c 1000000) (.v le)) (.c 5) (.c 4))
          (.c 3)) (.c 2)) (.c 1)) (.c 0)

/-- `OrdN e L`, with `e, L, f` at levels `le, lL, lf`. -/
def sr2h2qerOrdE (le lL lf : ℕ) : Sr2lnkrexE :=
  .div (.sub (.add (.mul (.tab sr2h2qerOAp (.v lf)) (.v lL)) (.mul (.tab sr2h2qerOBp (.v lf)) (.v le)))
    (.mul (.tab sr2h2qerOBm (.v lf)) (.v le))) (.tab sr2h2qerOC (.v lf))

/-- `KN e L`. -/
def sr2h2qerKE (le lL lf : ℕ) : Sr2lnkrexE :=
  .div (.sub (.add (.sub (.mul (.tab sr2h2qerKA (.v lf)) (.v lL)) (.mul (.tab sr2h2qerKB (.v lf)) (.v le)))
    (.tab sr2h2qerKC (.v lf))) (.c 1)) (.tab sr2h2qerKC (.v lf))

/-- The signature word `r` of the class record at level `lC` (`r` at level `lj`). -/
def sr2h2qerSgE (lC lj : ℕ) : Sr2lnkrexE := .ld (.add (.add (.v lC) (.c 1)) (.v lj))

/-- One capped accumulation step (`L` at `lL`, record at `lC`, index `lj`, accumulator `lj+1`). -/
def sr2h2qerEcB (lL lC lj : ℕ) : Sr2lnkrexE :=
  .lt (sr2h2qerSgE lC lj) (.add (.v lL) (.c 2))
    (.lt (.add (.v (lj + 1)) (sr2h2qerSgE lC lj)) (.add (.v lL) (.c 1))
      (.add (.v (lj + 1)) (sr2h2qerSgE lC lj)) (.add (.v lL) (.c 1)))
    (.add (.v lL) (.c 1))

/-- The capped signature sum over `nb` (context word 2) entries. -/
def sr2h2qerEcF (lL lC lj : ℕ) : Sr2lnkrexE := .red .fold (sr2h2qerCx 2) (.c 0) (sr2h2qerEcB lL lC lj)

/-! ## Arithmetic of the tables -/

theorem sr2h2qer_tabs (f : ℕ) (hf : f < 6) :
    sr2h2qerOAp.getD f 0 ≤ sr2h2qerOC.getD f 0 ∧ sr2h2qerOBp.getD f 0 ≤ sr2h2qerOC.getD f 0 ∧
    sr2h2qerOBm.getD f 0 ≤ 10 ^ 8 ∧ sr2h2qerOC.getD f 0 ≤ 10 ^ 8 ∧ 0 < sr2h2qerOC.getD f 0 ∧
    sr2h2qerKA.getD f 0 ≤ sr2h2qerKC.getD f 0 ∧ sr2h2qerKB.getD f 0 ≤ 10 ^ 18 ∧
    sr2h2qerKC.getD f 0 ≤ 10 ^ 18 ∧ 0 < sr2h2qerKC.getD f 0 := by
  interval_cases f <;> simp [sr2h2qerOAp, sr2h2qerOBp, sr2h2qerOBm, sr2h2qerOC, sr2h2qerKA,
    sr2h2qerKB, sr2h2qerKC]

theorem sr2h2qer_OrdN_le (e L : ℕ) : sr2h2qerOrdN e L ≤ L + e := by
  unfold sr2h2qerOrdN
  obtain ⟨a1, a2, -, -, a5, -⟩ := sr2h2qer_tabs _ (sr2h2qer_famN_lt e L)
  generalize sr2h2qerOAp.getD (sr2h2qerFamN e L) 0 = A at *
  generalize sr2h2qerOBp.getD (sr2h2qerFamN e L) 0 = B at *
  generalize sr2h2qerOC.getD (sr2h2qerFamN e L) 0 = C at *
  refine Nat.div_le_of_le_mul ?_
  have := Nat.mul_le_mul_right L a1
  have := Nat.mul_le_mul_right e a2
  have : C * (L + e) = C * L + C * e := by ring
  omega

theorem sr2h2qer_KN_le (e L : ℕ) : sr2h2qerKN e L ≤ L + 1 := by
  unfold sr2h2qerKN
  obtain ⟨-, -, -, -, -, a6, -, -, a9⟩ := sr2h2qer_tabs _ (sr2h2qer_famN_lt e L)
  generalize sr2h2qerKA.getD (sr2h2qerFamN e L) 0 = A at *
  generalize sr2h2qerKC.getD (sr2h2qerFamN e L) 0 = C at *
  refine Nat.div_le_of_le_mul ?_
  have := Nat.mul_le_mul_right L a6
  have : C * (L + 1) = C * L + C := by ring
  omega

/-! ## `Sr2lnkrexG` lemmas -/

section
variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem sr2h2qer_g_val {e : Sr2lnkrexE} {v v' t : ℕ} (h : Sr2lnkrexG W S PB D ν e env v t)
    (hv : v = v') : Sr2lnkrexG W S PB D ν e env v' t := hv ▸ h

theorem sr2h2qer_gv {k x : ℕ} (hk : env.getD k 0 = x) (hl : k < env.length) (hW : (x : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.v k) env x 15 := by
  subst hk; exact Sr2lnkrexG.v hl hW

theorem sr2h2qer_gcx {k CTX x : ℕ} (hC : env.getD 3 0 = CTX) (h3 : 3 < env.length)
    (hCW : ((CTX + k : ℕ) : ℤ) ≤ W) (hS : CTX + k < S) (hPB : CTX + k < PB)
    (hv : ν (CTX + k) = x) (hW : (x : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2h2qerCx k) env x 60 := by
  have hk : ((k : ℕ) : ℤ) ≤ W := le_trans (by push_cast; omega) hCW
  have hc : ((CTX : ℕ) : ℤ) ≤ W := le_trans (by push_cast; omega) hCW
  exact Sr2lnkrexG.ldv (Sr2lnkrexG.add (sr2h2qer_gv hC h3 hc) (Sr2lnkrexG.c hk) hCW) hS
    (Or.inl hPB) hv hW

theorem sr2h2qer_gmc {c l x : ℕ} (hk : env.getD l 0 = x) (hl : l < env.length)
    (hW : ((c * x : ℕ) : ℤ) ≤ W) (hcW : (c : ℤ) ≤ W) (hxW : (x : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.mul (.c c) (.v l)) env (c * x) 45 :=
  Sr2lnkrexG.mul (Sr2lnkrexG.c hcW) (sr2h2qer_gv hk hl hxW) hW

theorem sr2h2qer_gfam {le lL e L : ℕ} (hle : env.getD le 0 = e) (hlL : env.getD lL 0 = L)
    (hle' : le < env.length) (hlL' : lL < env.length) (he : e ≤ L + 1)
    (hW : ((10 ^ 18 * (L + 3) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2h2qerFamE le lL) env (sr2h2qerFamN e L) 1000 := by
  have hLW : ∀ x ≤ 10 ^ 18 * (L + 3), (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hW
  have b : ∀ c : ℕ, c ≤ 10 ^ 9 → ∀ x ≤ L + 1, ((c * x : ℕ) : ℤ) ≤ W := fun c hc x hx =>
    hLW _ (by have := Nat.mul_le_mul hc hx; nlinarith)
  have bc : ∀ c : ℕ, c ≤ 10 ^ 9 → (c : ℤ) ≤ W := fun c hc => hLW _ (by nlinarith)
  have bL : (L : ℤ) ≤ W := hLW _ (by nlinarith)
  have be : (e : ℤ) ≤ W := hLW _ (by nlinarith)
  have m := fun c (hc : c ≤ 10 ^ 9) => sr2h2qer_gmc (S := S) (PB := PB) (D := D) (ν := ν) (c := c)
    hlL hlL' (b c hc L (by omega)) (bc c hc) bL
  have m' := fun c (hc : c ≤ 10 ^ 9) => sr2h2qer_gmc (S := S) (PB := PB) (D := D) (ν := ν) (c := c)
    hle hle' (b c hc e he) (bc c hc) be
  have k := fun c (hc : c ≤ 10 ^ 9) => Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := env) (bc c hc)
  refine (sr2h2qer_g_val (Sr2lnkrexG.lt (m 621 (by norm_num)) (m' 20000 (by norm_num))
    (fun _ => Sr2lnkrexG.lt (m 891 (by norm_num)) (m' 20000 (by norm_num))
      (fun _ => Sr2lnkrexG.lt (m 3783 (by norm_num)) (m' 40000 (by norm_num))
        (fun _ => Sr2lnkrexG.lt (m 204899697 (by norm_num)) (m' 1000000000 (by norm_num))
          (fun _ => Sr2lnkrexG.lt (m 285937 (by norm_num)) (m' 1000000 (by norm_num))
            (fun _ => k 5 (by norm_num)) (fun _ => k 4 (by norm_num)))
          (fun _ => k 3 (by norm_num)))
        (fun _ => k 2 (by norm_num)))
      (fun _ => k 1 (by norm_num)))
    (fun _ => k 0 (by norm_num))) ?_).mono (by norm_num)
  unfold sr2h2qerFamN
  split_ifs <;> omega

theorem sr2h2qer_gtab {l : List ℕ} {lf f : ℕ} (hlf : env.getD lf 0 = f) (hlf' : lf < env.length)
    (hfW : (f : ℤ) ≤ W) (hl : ∀ y ∈ l, (y : ℤ) ≤ W) (hlen : (l.length : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.tab l (.v lf)) env (l.getD f 0) (15 + 15 * (l.length + 1)) :=
  Sr2lnkrexG.tab (sr2h2qer_gv hlf hlf' hfW) hl hlen

theorem sr2h2qer_tabsW (L : ℕ) (hW : ((10 ^ 18 * (L + 3) : ℕ) : ℤ) ≤ W) :
    (∀ y ∈ sr2h2qerOAp, (y : ℤ) ≤ W) ∧ (∀ y ∈ sr2h2qerOBp, (y : ℤ) ≤ W) ∧
    (∀ y ∈ sr2h2qerOBm, (y : ℤ) ≤ W) ∧ (∀ y ∈ sr2h2qerOC, (y : ℤ) ≤ W) ∧
    (∀ y ∈ sr2h2qerKA, (y : ℤ) ≤ W) ∧ (∀ y ∈ sr2h2qerKB, (y : ℤ) ≤ W) ∧
    (∀ y ∈ sr2h2qerKC, (y : ℤ) ≤ W) ∧ ((6 : ℕ) : ℤ) ≤ W := by
  have hLW : ∀ x ≤ 10 ^ 18 * (L + 3), (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hW
  have h : ∀ l : List ℕ, (∀ y ∈ l, y ≤ 10 ^ 18) → ∀ y ∈ l, (y : ℤ) ≤ W :=
    fun l h y hy => hLW y (le_trans (h y hy) (by nlinarith))
  refine ⟨h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide),
    h _ (by decide), h _ (by decide), hLW 6 (by nlinarith)⟩

theorem sr2h2qer_gord {le lL lf e L : ℕ} (hle : env.getD le 0 = e) (hlL : env.getD lL 0 = L)
    (hlf : env.getD lf 0 = sr2h2qerFamN e L)
    (hle' : le < env.length) (hlL' : lL < env.length) (hlf' : lf < env.length) (he : e ≤ L + 1)
    (hW : ((10 ^ 18 * (L + 3) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2h2qerOrdE le lL lf) env (sr2h2qerOrdN e L)
      (700 + 30 * sr2h2qerOrdN e L) := by
  have hf6 := sr2h2qer_famN_lt e L
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := sr2h2qer_tabs _ hf6
  have hLW : ∀ x ≤ 10 ^ 18 * (L + 3), (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hW
  obtain ⟨w1, w2, w3, w4, -, -, -, w8⟩ := sr2h2qer_tabsW L hW
  have hfW : ((sr2h2qerFamN e L : ℕ) : ℤ) ≤ W := hLW _ (by nlinarith)
  have tA := sr2h2qer_gtab (S := S) (PB := PB) (D := D) (ν := ν) (l := sr2h2qerOAp) hlf hlf' hfW w1 w8
  have tB := sr2h2qer_gtab (S := S) (PB := PB) (D := D) (ν := ν) (l := sr2h2qerOBp) hlf hlf' hfW w2 w8
  have tM := sr2h2qer_gtab (S := S) (PB := PB) (D := D) (ν := ν) (l := sr2h2qerOBm) hlf hlf' hfW w3 w8
  have tC := sr2h2qer_gtab (S := S) (PB := PB) (D := D) (ν := ν) (l := sr2h2qerOC) hlf hlf' hfW w4 w8
  have vL := sr2h2qer_gv (S := S) (PB := PB) (D := D) (ν := ν) hlL hlL' (hLW L (by nlinarith))
  have ve := sr2h2qer_gv (S := S) (PB := PB) (D := D) (ν := ν) hle hle' (hLW e (by nlinarith))
  unfold sr2h2qerOrdN
  generalize sr2h2qerOAp.getD (sr2h2qerFamN e L) 0 = A at *
  generalize sr2h2qerOBp.getD (sr2h2qerFamN e L) 0 = B at *
  generalize sr2h2qerOBm.getD (sr2h2qerFamN e L) 0 = Bm at *
  generalize sr2h2qerOC.getD (sr2h2qerFamN e L) 0 = C at *
  have hAL : A * L ≤ 10 ^ 8 * L := Nat.mul_le_mul_right L (by omega)
  have hBe : B * e ≤ 10 ^ 8 * (L + 1) := Nat.mul_le_mul (by omega) he
  have hMe : Bm * e ≤ 10 ^ 8 * (L + 1) := Nat.mul_le_mul (by omega) he
  have := Sr2lnkrexG.div (Sr2lnkrexG.sub (Sr2lnkrexG.add (Sr2lnkrexG.mul tA vL (hLW _ (by nlinarith)))
    (Sr2lnkrexG.mul tB ve (hLW _ (by nlinarith))) (hLW _ (by nlinarith)))
    (Sr2lnkrexG.mul tM ve (hLW _ (by nlinarith)))) tC a5 (hLW _ (by omega))
  refine this.mono ?_
  simp only [srDivNatSteps, sr2h2qerOAp, sr2h2qerOBp, sr2h2qerOBm, sr2h2qerOC, List.length]
  omega

theorem sr2h2qer_gK {le lL lf e L : ℕ} (hle : env.getD le 0 = e) (hlL : env.getD lL 0 = L)
    (hlf : env.getD lf 0 = sr2h2qerFamN e L)
    (hle' : le < env.length) (hlL' : lL < env.length) (hlf' : lf < env.length) (he : e ≤ L + 1)
    (hW : ((10 ^ 18 * (L + 3) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2h2qerKE le lL lf) env (sr2h2qerKN e L)
      (700 + 30 * sr2h2qerKN e L) := by
  have hf6 := sr2h2qer_famN_lt e L
  obtain ⟨-, -, -, -, -, a6, a7, a8, a9⟩ := sr2h2qer_tabs _ hf6
  have hLW : ∀ x ≤ 10 ^ 18 * (L + 3), (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hW
  obtain ⟨-, -, -, -, w5, w6, w7, w8⟩ := sr2h2qer_tabsW L hW
  have hfW : ((sr2h2qerFamN e L : ℕ) : ℤ) ≤ W := hLW _ (by nlinarith)
  have tA := sr2h2qer_gtab (S := S) (PB := PB) (D := D) (ν := ν) (l := sr2h2qerKA) hlf hlf' hfW w5 w8
  have tB := sr2h2qer_gtab (S := S) (PB := PB) (D := D) (ν := ν) (l := sr2h2qerKB) hlf hlf' hfW w6 w8
  have tC := sr2h2qer_gtab (S := S) (PB := PB) (D := D) (ν := ν) (l := sr2h2qerKC) hlf hlf' hfW w7 w8
  have vL := sr2h2qer_gv (S := S) (PB := PB) (D := D) (ν := ν) hlL hlL' (hLW L (by nlinarith))
  have ve := sr2h2qer_gv (S := S) (PB := PB) (D := D) (ν := ν) hle hle' (hLW e (by nlinarith))
  have c1 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 1)
    (hLW 1 (by nlinarith))
  unfold sr2h2qerKN
  generalize sr2h2qerKA.getD (sr2h2qerFamN e L) 0 = A at *
  generalize sr2h2qerKB.getD (sr2h2qerFamN e L) 0 = B at *
  generalize sr2h2qerKC.getD (sr2h2qerFamN e L) 0 = C at *
  have hAL : A * L ≤ 10 ^ 18 * L := Nat.mul_le_mul_right L (by omega)
  have hBe : B * e ≤ 10 ^ 18 * (L + 1) := Nat.mul_le_mul (by omega) he
  have := Sr2lnkrexG.div (Sr2lnkrexG.sub (Sr2lnkrexG.add (Sr2lnkrexG.sub
    (Sr2lnkrexG.mul tA vL (hLW _ (by nlinarith))) (Sr2lnkrexG.mul tB ve (hLW _ (by nlinarith))))
    tC (hLW _ (by omega))) c1) tC a9 (hLW _ (by omega))
  refine this.mono ?_
  simp only [srDivNatSteps, sr2h2qerKA, sr2h2qerKB, sr2h2qerKC, List.length]
  omega

theorem sr2h2qer_getD_app {k : ℕ} (l : List ℕ) (hk : k < env.length) :
    (env ++ l).getD k 0 = env.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem sr2h2qer_getD_app2 (a b : ℕ) :
    (env ++ [a, b]).getD env.length 0 = a ∧ (env ++ [a, b]).getD (env.length + 1) 0 = b := by
  constructor <;> simp [List.getD_eq_getElem?_getD]

theorem sr2h2qer_gecf {lL lC L CB CTX nb : ℕ} {sg : List ℕ}
    (hL : env.getD lL 0 = L) (hC : env.getD lC 0 = CB) (hlL : lL < env.length)
    (hlC : lC < env.length) (hC3 : env.getD 3 0 = CTX) (h3 : 3 < env.length)
    (hCW : ((CTX + 2 : ℕ) : ℤ) ≤ W) (hS : CTX + 2 < S) (hPB : CTX + 2 < PB)
    (hnb : ν (CTX + 2) = nb) (hsg : sg.length = nb)
    (hsgv : ∀ r (hr : r < sg.length), ν (CB + 1 + r) = (sg[r] : ℤ))
    (hsgS : CB + 1 + nb ≤ S) (hsgPB : CB + 1 + nb ≤ PB)
    (hsgW : ∀ r (hr : r < sg.length), ((sg[r] : ℕ) : ℤ) ≤ W)
    (hW : ((CB + 1 + nb + 2 * L + 4 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2h2qerEcF lL lC env.length) env (min sg.sum (L + 1))
      (100 + nb * 650) := by
  have hLW : ∀ x ≤ CB + 1 + nb + 2 * L + 4, (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hW
  have hn := sr2h2qer_gcx (S := S) (PB := PB) (D := D) (ν := ν) (k := 2) hC3 h3 hCW hS hPB hnb
    (hLW _ (by omega))
  have := Sr2lnkrexG.red (k := .fold) (b := sr2h2qerEcB lL lC env.length) (tb := 600)
    (fun j => min (sg.take j).sum (L + 1)) (Sr2lnkrexG.c (hLW 0 (by omega))) hn
    (by have := hLW (nb + 1) (by omega); push_cast at this; exact this) (by simp) ?_
  · rw [show min (List.take nb sg).sum (L + 1) = min sg.sum (L + 1) by
      rw [← hsg, List.take_length]] at this
    exact this.mono (by omega)
  intro j hj
  set a := min (List.take j sg).sum (L + 1) with ha
  have hjs : j < sg.length := by omega
  set s := sg[j] with hs
  refine ⟨min (List.take (j + 1) sg).sum (L + 1), ?_, by simp [sr2lnkrexCmb], hLW _ (by omega)⟩
  show Sr2lnkrexG W S PB D ν (sr2h2qerEcB lL lC env.length) (env ++ [j, a]) _ 600
  obtain ⟨g1, g2⟩ := sr2h2qer_getD_app2 (env := env) j a
  have gL : (env ++ [j, a]).getD lL 0 = L := by rw [sr2h2qer_getD_app _ hlL, hL]
  have gC : (env ++ [j, a]).getD lC 0 = CB := by rw [sr2h2qer_getD_app _ hlC, hC]
  have hlen : (env ++ [j, a]).length = env.length + 2 := by simp
  have vL := sr2h2qer_gv (S := S) (PB := PB) (D := D) (ν := ν) gL (by omega) (hLW L (by omega))
  have vC := sr2h2qer_gv (S := S) (PB := PB) (D := D) (ν := ν) gC (by omega) (hLW CB (by omega))
  have vj := sr2h2qer_gv (S := S) (PB := PB) (D := D) (ν := ν) g1 (by omega) (hLW j (by omega))
  have va := sr2h2qer_gv (S := S) (PB := PB) (D := D) (ν := ν) g2 (by omega) (hLW a (by omega))
  have c1 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [j, a])
    (n := 1) (hLW 1 (by omega))
  have c2 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [j, a])
    (n := 2) (hLW 2 (by omega))
  have hsW := hsgW j hjs
  have sg' : Sr2lnkrexG W S PB D ν (sr2h2qerSgE lC env.length) (env ++ [j, a]) s 95 :=
    Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.add vC c1 (hLW _ (by omega))) vj (hLW _ (by omega)))
      (by omega) (Or.inl (by omega)) (by rw [hsgv j hjs]) hsW
  have hL1 := Sr2lnkrexG.add vL c1 (hLW _ (by omega))
  have hL2 := Sr2lnkrexG.add vL c2 (hLW _ (by omega))
  have hsum : (List.take (j + 1) sg).sum = (List.take j sg).sum + s := by
    rw [List.sum_take_succ _ _ hjs]
  have haL : a ≤ L + 1 := min_le_right _ _
  have inner : s < L + 2 → Sr2lnkrexG W S PB D ν
      (.lt (.add (.v (env.length + 1)) (sr2h2qerSgE lC env.length)) (.add (.v lL) (.c 1))
        (.add (.v (env.length + 1)) (sr2h2qerSgE lC env.length)) (.add (.v lL) (.c 1)))
      (env ++ [j, a]) (if a + s < L + 1 then a + s else L + 1) 400 :=
    fun hs2 => by
      have hA := Sr2lnkrexG.add va sg' (hLW (a + s) (by omega))
      exact (Sr2lnkrexG.lt hA hL1 (fun _ => hA) (fun _ => hL1)).mono (by norm_num)
  refine (sr2h2qer_g_val (Sr2lnkrexG.lt sg' hL2 inner (fun _ => hL1)) ?_).mono
    (by norm_num)
  rw [hsum]
  split_ifs <;> omega

end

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
# Hub planner stage E: the tuple prefix of the per-edge expressions (`ModSr2Hub2PlanQCoreERExB`)

Prefix `sr2h2qer`. `sr2h2qerPre b` runs at the fill environment `[N, OUT, PB, CTX, p]`
(ModSr2LayAffineKindRamFrX) of edge `p`; the context record `CTX` holds `0 EDG, 1 CLS, 2 nb,
3 n, 4 w`. It reads the tuple `τ` of edge `p` (EDG word `5p + 5`) and, if `τ < |cls|`, binds
`5 τ, 6 |cls|, 7 L, 8 CB, 9 e, 10 tail, 11 f, 12 K2, 13 r` and runs `b`; else it runs `b0`.
`L = log2 n · 199401 / 200000`, `CB` the class record of `τ`, `e = min (Σ sig) (L + 1)`,
`tail = [79 L < 250 e]`, `K2 = [¬tail]·2^{KN e L}`, `r = tail ? w : min w (OrdN e L + 3)`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE Finset

/-- **The tuple prefix.** -/
def sr2h2qerPre (b b0 : Sr2lnkrexE) : Sr2lnkrexE :=
  .lett (.ld (.add (.add (.add (sr2h2qerCx 0) (.c 1)) (.mul (.c 5) (.v 4))) (.c 4))) <|
  .lett (.ld (sr2h2qerCx 1)) <|
  .lt (.v 5) (.v 6)
    (.lett (.div (.mul (.log2 (sr2h2qerCx 3)) (.c 199401)) (.c 200000)) <|
     .lett (.add (.add (sr2h2qerCx 1) (.c 1)) (.mul (.add (.c 1) (sr2h2qerCx 2)) (.v 5))) <|
     .lett (sr2h2qerEcF 7 8 9) <|
     .lett (.lt (.mul (.c 79) (.v 7)) (.mul (.c 250) (.v 9)) (.c 1) (.c 0)) <|
     .lett (sr2h2qerFamE 9 7) <|
     .lett (.eq (.v 10) (.c 1) (.c 0) (.pow2 (sr2h2qerKE 9 7 11))) <|
     .lett (.eq (.v 10) (.c 1) (sr2h2qerCx 4)
       (.lt (.add (sr2h2qerOrdE 9 7 11) (.c 3)) (sr2h2qerCx 4) (.add (sr2h2qerOrdE 9 7 11) (.c 3))
         (sr2h2qerCx 4))) <|
     b)
    b0

/-- `L`. -/
def sr2h2qerLv (n : ℕ) : ℕ := Nat.log2 n * 199401 / 200000
/-- The tail flag. -/
def sr2h2qerTl (L e : ℕ) : ℕ := if 79 * L < 250 * e then 1 else 0
/-- `[¬tail]·2^K`. -/
def sr2h2qerK2 (L e : ℕ) : ℕ := if 79 * L < 250 * e then 0 else 2 ^ sr2h2qerKN e L
/-- The order. -/
def sr2h2qerRv (w L e : ℕ) : ℕ := if 79 * L < 250 * e then w else min w (sr2h2qerOrdN e L + 3)

/-- The bound environment of the body. -/
def sr2h2qerPreEnv (a0 a1 a2 CTX p τ : ℕ) (cls : List (ℕ × List ℕ)) (CLS nb n w : ℕ) : List ℕ :=
  [a0, a1, a2, CTX, p, τ, cls.length, sr2h2qerLv n, CLS + 1 + (1 + nb) * τ,
    min (cls.getD τ (0, [])).2.sum (sr2h2qerLv n + 1),
    sr2h2qerTl (sr2h2qerLv n) (min (cls.getD τ (0, [])).2.sum (sr2h2qerLv n + 1)),
    sr2h2qerFamN (min (cls.getD τ (0, [])).2.sum (sr2h2qerLv n + 1)) (sr2h2qerLv n),
    sr2h2qerK2 (sr2h2qerLv n) (min (cls.getD τ (0, [])).2.sum (sr2h2qerLv n + 1)),
    sr2h2qerRv w (sr2h2qerLv n) (min (cls.getD τ (0, [])).2.sum (sr2h2qerLv n + 1))]

/-- Time of the prefix. -/
def sr2h2qerPreT (n nb : ℕ) : ℕ := 8000 + 700 * nb + 400 * (Nat.log2 n + 1)

section
variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
theorem sr2h2qer_pre_G {b b0 : Sr2lnkrexE} {a0 a1 a2 CTX p EDG CLS nb n w τ y tb y0 tb0 : ℕ}
    {cls : List (ℕ × List ℕ)}
    (hc0 : ν CTX = EDG) (hc1 : ν (CTX + 1) = CLS) (hc2 : ν (CTX + 2) = nb)
    (hc3 : ν (CTX + 3) = n) (hc4 : ν (CTX + 4) = w) (hcPB : CTX + 5 ≤ PB)
    (hτ : ν (EDG + 1 + 5 * p + 4) = τ) (hτPB : EDG + 1 + 5 * p + 4 < PB) (hτW : (τ : ℤ) ≤ W)
    (hC : ν CLS = cls.length)
    (hCq : ∀ t (ht : t < cls.length), (cls[t]).2.length = nb ∧
      ∀ r (hr : r < (cls[t]).2.length), ν (CLS + 1 + (1 + nb) * t + 1 + r) = ((cls[t]).2[r] : ℤ))
    (hCPB : CLS + 1 + (1 + nb) * cls.length ≤ PB)
    (hsigW : ∀ t (ht : t < cls.length) r (hr : r < (cls[t]).2.length), ((cls[t]).2[r] : ℤ) ≤ W)
    (hwW : w ≤ S) (hPS : PB ≤ S)
    (hW : ((S + 10 ^ 18 * (n + 3) + 2 ^ (Nat.log2 n + 2) : ℕ) : ℤ) ≤ W)
    (hb : τ < cls.length →
      Sr2lnkrexG W S PB D ν b (sr2h2qerPreEnv a0 a1 a2 CTX p τ cls CLS nb n w) y tb)
    (hb0 : ¬ τ < cls.length → Sr2lnkrexG W S PB D ν b0 [a0, a1, a2, CTX, p, τ, cls.length] y0 tb0) :
    Sr2lnkrexG W S PB D ν (sr2h2qerPre b b0) [a0, a1, a2, CTX, p]
      (if τ < cls.length then y else y0) (sr2h2qerPreT n nb + tb + tb0) := by
  set BW := S + 10 ^ 18 * (n + 3) + 2 ^ (Nat.log2 n + 2) with hBW
  have hr2 : 0 < 2 ^ (Nat.log2 n + 2) := by positivity
  have hLW : ∀ x ≤ BW, (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hW
  have hn2 : n + 2 ≤ 10 ^ 18 * (n + 3) := by omega
  have hlog := Nat.log2_le_self n
  have hlenPB : cls.length ≤ PB := by
    have := Nat.le_mul_of_pos_left cls.length (show 0 < 1 + nb by omega); omega
  set L := sr2h2qerLv n with hLdef
  have hLn : L ≤ Nat.log2 n := by simp only [hLdef, sr2h2qerLv]; omega
  -- context words
  have cx : ∀ {env : List ℕ} (k x : ℕ), env.getD 3 0 = CTX → 3 < env.length → k ≤ 4 →
      ν (CTX + k) = x → x ≤ BW → Sr2lnkrexG W S PB D ν (sr2h2qerCx k) env x 60 :=
    fun k x h3 h3' hk hv hx => sr2h2qer_gcx h3 h3' (hLW _ (by omega)) (by omega) (by omega) hv
      (hLW _ hx)
  have hEDG : EDG ≤ BW := by omega
  have g0 := cx (env := [a0, a1, a2, CTX, p]) 0 EDG rfl (by simp) (by omega)
    (by simpa using hc0) hEDG
  have gp := sr2h2qer_gv (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [a0, a1, a2, CTX, p]) (k := 4) (x := p) rfl (by simp) (hLW _ (by omega))
  have gτ : Sr2lnkrexG W S PB D ν
      (.ld (.add (.add (.add (sr2h2qerCx 0) (.c 1)) (.mul (.c 5) (.v 4))) (.c 4)))
      [a0, a1, a2, CTX, p] τ 400 :=
    (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.add (Sr2lnkrexG.add g0
      (Sr2lnkrexG.c (hLW 1 (by omega))) (hLW _ (by omega)))
      (Sr2lnkrexG.mul (Sr2lnkrexG.c (hLW 5 (by omega))) gp (hLW _ (by omega))) (hLW _ (by omega)))
      (Sr2lnkrexG.c (hLW 4 (by omega))) (hLW _ (by omega))) (by omega) (Or.inl hτPB) hτ hτW).mono
      (by norm_num)
  have gC1 := cx (env := [a0, a1, a2, CTX, p, τ]) 1 CLS rfl (by simp) (by omega) hc1 (by omega)
  have gnT : Sr2lnkrexG W S PB D ν (.ld (sr2h2qerCx 1)) [a0, a1, a2, CTX, p, τ] cls.length 75 :=
    Sr2lnkrexG.ldv gC1 (by omega) (Or.inl (by omega)) hC (hLW _ (by
      have := Nat.le_mul_of_pos_left cls.length (show 0 < 1 + nb by omega); omega))
  have hbr : τ < cls.length → Sr2lnkrexG W S PB D ν
      (.lett (.div (.mul (.log2 (sr2h2qerCx 3)) (.c 199401)) (.c 200000)) <|
       .lett (.add (.add (sr2h2qerCx 1) (.c 1)) (.mul (.add (.c 1) (sr2h2qerCx 2)) (.v 5))) <|
       .lett (sr2h2qerEcF 7 8 9) <|
       .lett (.lt (.mul (.c 79) (.v 7)) (.mul (.c 250) (.v 9)) (.c 1) (.c 0)) <|
       .lett (sr2h2qerFamE 9 7) <|
       .lett (.eq (.v 10) (.c 1) (.c 0) (.pow2 (sr2h2qerKE 9 7 11))) <|
       .lett (.eq (.v 10) (.c 1) (sr2h2qerCx 4)
         (.lt (.add (sr2h2qerOrdE 9 7 11) (.c 3)) (sr2h2qerCx 4) (.add (sr2h2qerOrdE 9 7 11) (.c 3))
           (sr2h2qerCx 4))) <| b)
      [a0, a1, a2, CTX, p, τ, cls.length] y (7000 + 700 * nb + 300 * (Nat.log2 n + 1) + tb) := by
    intro hτl
    obtain ⟨hsl, hsv⟩ := hCq τ hτl
    have hgetD : cls.getD τ (0, []) = cls[τ] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hτl]
    set sg := (cls[τ]).2 with hsg
    set CB := CLS + 1 + (1 + nb) * τ with hCB
    have hCBb : CB + 1 + nb ≤ CLS + 1 + (1 + nb) * cls.length := by
      have : (1 + nb) * (τ + 1) ≤ (1 + nb) * cls.length := Nat.mul_le_mul_left _ hτl
      have : (1 + nb) * (τ + 1) = (1 + nb) * τ + 1 + nb := by ring
      omega
    set e := min sg.sum (L + 1) with he
    have heL : e ≤ L + 1 := min_le_right _ _
    -- L
    have gn := cx (env := [a0, a1, a2, CTX, p, τ, cls.length]) 3 n rfl (by simp) (by omega) hc3
      (by omega)
    have gL : Sr2lnkrexG W S PB D ν (.div (.mul (.log2 (sr2h2qerCx 3)) (.c 199401)) (.c 200000))
        [a0, a1, a2, CTX, p, τ, cls.length] L (400 + 30 * Nat.log2 n + 30 * L) := by
      have := Sr2lnkrexG.div (Sr2lnkrexG.mul (Sr2lnkrexG.log2 gn (hLW (2 * n + 2) (by omega)))
        (Sr2lnkrexG.c (hLW 199401 (by omega))) (hLW _ (by omega)))
        (Sr2lnkrexG.c (hLW 200000 (by omega))) (by norm_num) (hLW _ (by omega))
      refine this.mono ?_
      simp only [srDivNatSteps, srLog2Steps, hLdef, sr2h2qerLv]
      omega
    -- CB
    have gC1' := cx (env := [a0, a1, a2, CTX, p, τ, cls.length, L]) 1 CLS rfl (by simp) (by omega)
      hc1 (by omega)
    have gC2 := cx (env := [a0, a1, a2, CTX, p, τ, cls.length, L]) 2 nb rfl (by simp) (by omega)
      hc2 (by omega)
    have hτb : (1 + nb) * τ ≤ CLS + 1 + (1 + nb) * cls.length := by omega
    have gCB : Sr2lnkrexG W S PB D ν
        (.add (.add (sr2h2qerCx 1) (.c 1)) (.mul (.add (.c 1) (sr2h2qerCx 2)) (.v 5)))
        [a0, a1, a2, CTX, p, τ, cls.length, L] CB 300 := by
      have g5 := sr2h2qer_gv (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (env := [a0, a1, a2, CTX, p, τ, cls.length, L]) (k := 5) (x := τ) rfl (by simp)
        (hLW τ (by omega))
      have c1 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (env := [a0, a1, a2, CTX, p, τ, cls.length, L]) (n := 1) (hLW 1 (by omega))
      have h1 := Sr2lnkrexG.add gC1' c1 (hLW (CLS + 1) (by omega))
      have h2 := Sr2lnkrexG.add c1 gC2 (hLW (1 + nb) (by omega))
      have h3 := Sr2lnkrexG.mul h2 g5 (hLW ((1 + nb) * τ) (by omega))
      exact (Sr2lnkrexG.add h1 h3 (hLW (CLS + 1 + (1 + nb) * τ) (by omega))).mono (by norm_num)
    -- e
    have ge : Sr2lnkrexG W S PB D ν (sr2h2qerEcF 7 8 9) [a0, a1, a2, CTX, p, τ, cls.length, L, CB]
        e (100 + nb * 650) :=
      sr2h2qer_gecf (env := [a0, a1, a2, CTX, p, τ, cls.length, L, CB]) (lL := 7) (lC := 8) (L := L) (CB := CB) (CTX := CTX) (nb := nb) (sg := sg) rfl rfl
        (by simp) (by simp) rfl (by simp) (hLW _ (by omega)) (by omega) (by omega) hc2 hsl
        (fun r hr => by rw [hsv r hr]) (by omega) (by omega) (fun r hr => hsigW τ hτl r hr)
        (hLW _ (by omega))
    -- tail
    set tl := sr2h2qerTl L e with htl
    have gt : Sr2lnkrexG W S PB D ν (.lt (.mul (.c 79) (.v 7)) (.mul (.c 250) (.v 9)) (.c 1) (.c 0))
        [a0, a1, a2, CTX, p, τ, cls.length, L, CB, e] tl 112 := by
      have := Sr2lnkrexG.lt (sr2h2qer_gmc (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := [a0, a1, a2, CTX, p, τ, cls.length, L, CB, e]) (c := 79) (l := 7) (x := L) rfl (by simp) (hLW _ (by omega))
          (hLW _ (by omega)) (hLW _ (by omega)))
        (sr2h2qer_gmc (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := [a0, a1, a2, CTX, p, τ, cls.length, L, CB, e]) (c := 250) (l := 9) (x := e) rfl (by simp) (hLW _ (by omega))
          (hLW _ (by omega)) (hLW _ (by omega)))
        (fun _ => Sr2lnkrexG.c (hLW 1 (by omega))) (fun _ => Sr2lnkrexG.c (hLW 0 (by omega)))
      exact (sr2h2qer_g_val this (by simp only [htl, sr2h2qerTl])).mono (by norm_num)
    -- family
    have hW18 : ((10 ^ 18 * (L + 3) : ℕ) : ℤ) ≤ W := hLW _ (by omega)
    have gf : Sr2lnkrexG W S PB D ν (sr2h2qerFamE 9 7)
        [a0, a1, a2, CTX, p, τ, cls.length, L, CB, e, tl] (sr2h2qerFamN e L) 1000 :=
      sr2h2qer_gfam rfl rfl (by simp) (by simp) heL hW18
    -- K2
    set K2 := sr2h2qerK2 L e with hK2
    have hKN := sr2h2qer_KN_le e L
    have hpowK : 2 ^ sr2h2qerKN e L ≤ 2 ^ (Nat.log2 n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow2 : 2 ^ (Nat.log2 n + 2) = 2 * 2 ^ (Nat.log2 n + 1) := by ring
    have gk : Sr2lnkrexG W S PB D ν (.eq (.v 10) (.c 1) (.c 0) (.pow2 (sr2h2qerKE 9 7 11)))
        [a0, a1, a2, CTX, p, τ, cls.length, L, CB, e, tl, sr2h2qerFamN e L] K2
        (900 + 60 * (L + 1)) := by
      have gK := sr2h2qer_gK (env := [a0, a1, a2, CTX, p, τ, cls.length, L, CB, e, tl,
        sr2h2qerFamN e L]) (S := S) (PB := PB) (D := D) (ν := ν) (le := 9) (lL := 7) (lf := 11)
        rfl rfl rfl (by simp) (by simp) (by simp) heL hW18
      have := Sr2lnkrexG.eq (sr2h2qer_gv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := [a0, a1, a2, CTX, p, τ, cls.length, L, CB, e, tl, sr2h2qerFamN e L]) (k := 10) (x := tl) rfl (by simp)
          (hLW _ (by simp only [htl, sr2h2qerTl]; split_ifs <;> omega)))
        (Sr2lnkrexG.c (hLW 1 (by omega))) (fun _ => Sr2lnkrexG.c (hLW 0 (by omega)))
        (fun _ => Sr2lnkrexG.pow2 gK (hLW (2 ^ sr2h2qerKN e L + sr2h2qerKN e L + 1) (by omega)))
      refine (sr2h2qer_g_val this ?_).mono ?_
      · simp only [htl, hK2, sr2h2qerTl, sr2h2qerK2]; split_ifs <;> simp_all
      · simp only [List.getD_cons_succ, List.getD_cons_zero, max_def]; split_ifs <;> omega
    -- r
    set rv := sr2h2qerRv w L e with hrv
    have hOrd := sr2h2qer_OrdN_le e L
    have gr : Sr2lnkrexG W S PB D ν
        (.eq (.v 10) (.c 1) (sr2h2qerCx 4)
          (.lt (.add (sr2h2qerOrdE 9 7 11) (.c 3)) (sr2h2qerCx 4) (.add (sr2h2qerOrdE 9 7 11) (.c 3))
            (sr2h2qerCx 4)))
        [a0, a1, a2, CTX, p, τ, cls.length, L, CB, e, tl, sr2h2qerFamN e L, K2] rv
        (2000 + 60 * (2 * L + 1)) := by
      set env := [a0, a1, a2, CTX, p, τ, cls.length, L, CB, e, tl, sr2h2qerFamN e L, K2] with henv
      have gO := sr2h2qer_gord (env := env) (S := S) (PB := PB) (D := D) (ν := ν) (le := 9) (lL := 7)
        (lf := 11) rfl rfl rfl (by simp [henv]) (by simp [henv]) (by simp [henv]) heL hW18
      have gw := cx (env := env) 4 w rfl (by simp [henv]) (by omega) hc4 (by omega)
      have gO3 := Sr2lnkrexG.add gO (Sr2lnkrexG.c (hLW 3 (by omega))) (hLW (sr2h2qerOrdN e L + 3)
        (by omega))
      have := Sr2lnkrexG.eq (sr2h2qer_gv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (k := 10) (x := tl) rfl (by simp [henv])
          (hLW _ (by simp only [htl, sr2h2qerTl]; split_ifs <;> omega)))
        (Sr2lnkrexG.c (hLW 1 (by omega))) (fun _ => gw)
        (fun _ => Sr2lnkrexG.lt gO3 gw (fun _ => gO3) (fun _ => gw))
      refine (sr2h2qer_g_val this ?_).mono ?_
      · simp only [htl, hrv, sr2h2qerTl, sr2h2qerRv, henv, List.getD_cons_succ, List.getD_cons_zero,
          min_def]
        split_ifs <;> first | omega | contradiction
      · simp only [henv, List.getD_cons_succ, List.getD_cons_zero, max_def]; split_ifs <;> omega
    have hbody := hb hτl
    have hpe : sr2h2qerPreEnv a0 a1 a2 CTX p τ cls CLS nb n w =
        [a0, a1, a2, CTX, p, τ, cls.length, L, CB, e, tl, sr2h2qerFamN e L, K2, rv] := by
      unfold sr2h2qerPreEnv; rw [hgetD]
    rw [hpe] at hbody
    refine (Sr2lnkrexG.lett gL (Sr2lnkrexG.lett gCB (Sr2lnkrexG.lett ge (Sr2lnkrexG.lett gt
      (Sr2lnkrexG.lett gf (Sr2lnkrexG.lett gk (Sr2lnkrexG.lett gr hbody))))))).mono ?_
    omega
  have := Sr2lnkrexG.lett gτ (Sr2lnkrexG.lett gnT (Sr2lnkrexG.lt
    (sr2h2qer_gv (k := 5) (x := τ) rfl (by simp) hτW)
    (sr2h2qer_gv (k := 6) (x := cls.length) rfl (by simp) (hLW _ (by
      have := Nat.le_mul_of_pos_left cls.length (show 0 < 1 + nb by omega); omega)))
    hbr hb0))
  refine this.mono ?_
  simp only [sr2h2qerPreT]
  have := max_le (show 7000 + 700 * nb + 300 * (Nat.log2 n + 1) + tb ≤
    7000 + 700 * nb + 300 * (Nat.log2 n + 1) + tb + tb0 by omega)
    (show tb0 ≤ 7000 + 700 * nb + 300 * (Nat.log2 n + 1) + tb + tb0 by omega)
  omega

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
# Hub planner stage E: the edge-field expressions (`ModSr2Hub2PlanQCoreERExC`)

Prefix `sr2h2qer`. Expressions at a fill environment (level `3` the context `CTX`, level `4`
the edge `p`) reading the edge record `EDG + 1 + 5p + k` (`sr2h2qerEw k`, `EDG` = context
word `0`) and the context words `cw` (`sr2h2qerCx k`, `k < 21`). The record fields:
`sr2h2qerRaE` (`PCL[v·nP + a]`), `sr2h2qerRbE` (`PCL[u·nP + SUB[j]]`), `sr2h2qerQloE`
(`LOFF[u·n + j]`), `sr2h2qerQhiE` (`LOFF[u·n + j + 1]`), `sr2h2qerWtE` (`DSC + 2p`).
Context words: `3 n, 6 PCL, 12 LOFF, 13 SUB, 15 nP, 16 DSC`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- Edge word `k` of edge `p` (level 4). -/
def sr2h2qerEw (k : ℕ) : Sr2lnkrexE :=
  .ld (.add (.add (.add (sr2h2qerCx 0) (.c 1)) (.mul (.c 5) (.v 4))) (.c k))

def sr2h2qerRaE : Sr2lnkrexE :=
  .ld (.add (.add (sr2h2qerCx 6) (.mul (sr2h2qerEw 2) (sr2h2qerCx 15))) (sr2h2qerEw 3))
def sr2h2qerRbE : Sr2lnkrexE :=
  .ld (.add (.add (sr2h2qerCx 6) (.mul (sr2h2qerEw 0) (sr2h2qerCx 15)))
    (.ld (.add (sr2h2qerCx 13) (sr2h2qerEw 1))))
def sr2h2qerQloE : Sr2lnkrexE :=
  .ld (.add (sr2h2qerCx 12) (.add (.mul (sr2h2qerEw 0) (sr2h2qerCx 3)) (sr2h2qerEw 1)))
def sr2h2qerQhiE : Sr2lnkrexE :=
  .ld (.add (.add (sr2h2qerCx 12) (.add (.mul (sr2h2qerEw 0) (sr2h2qerCx 3)) (sr2h2qerEw 1))) (.c 1))
def sr2h2qerWtE : Sr2lnkrexE := .add (sr2h2qerCx 16) (.mul (.c 2) (.v 4))

/-- The context and the edge record seen by the expressions. -/
structure Sr2h2qerRd (W : ℤ) (S PB : ℕ) (ν : ℕ → ℤ) (env : List ℕ) (CTX : ℕ) (cw er : List ℕ) (p : ℕ) :
    Prop where
  h3 : env.getD 3 0 = CTX
  h4 : env.getD 4 0 = p
  hlen : 4 < env.length
  hcw : ∀ k < 21, ν (CTX + k) = (cw.getD k 0 : ℤ)
  hcwPB : CTX + 21 ≤ PB
  her : ∀ k < 5, ν (cw.getD 0 0 + 1 + 5 * p + k) = (er.getD k 0 : ℤ)
  herPB : cw.getD 0 0 + 1 + 5 * p + 5 ≤ PB
  hPS : PB ≤ S
  hS4 : 4 ≤ S
  hSW : (S : ℤ) ≤ W
  hcwW : ∀ k < 21, (cw.getD k 0 : ℤ) ≤ W
  herS : ∀ k < 5, er.getD k 0 ≤ S

section
variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env cw er : List ℕ} {CTX p : ℕ}

theorem Sr2h2qerRd.le {R : Sr2h2qerRd W S PB ν env CTX cw er p} {x : ℕ} (hx : x ≤ S) : (x : ℤ) ≤ W :=
  le_trans (by exact_mod_cast hx) R.hSW

theorem Sr2h2qerRd.gcx (R : Sr2h2qerRd W S PB ν env CTX cw er p) {k : ℕ} (hk : k < 21) :
    Sr2lnkrexG W S PB D ν (sr2h2qerCx k) env (cw.getD k 0) 60 :=
  sr2h2qer_gcx R.h3 (by have := R.hlen; omega) (R.le (by have := R.hcwPB; have := R.hPS; omega))
    (by have := R.hcwPB; have := R.hPS; omega) (by have := R.hcwPB; omega) (R.hcw k hk)
    (R.hcwW k hk)

theorem Sr2h2qerRd.gew (R : Sr2h2qerRd W S PB ν env CTX cw er p) {k : ℕ} (hk : k < 5) :
    Sr2lnkrexG W S PB D ν (sr2h2qerEw k) env (er.getD k 0) 400 := by
  have hb := R.herPB; have hP := R.hPS
  have gp := sr2h2qer_gv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) R.h4
    (by have := R.hlen; omega) (R.le (x := p) (by omega))
  exact (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.add (Sr2lnkrexG.add (R.gcx (k := 0) (by omega))
      (Sr2lnkrexG.c (R.le (by omega))) (R.le (by omega)))
      (Sr2lnkrexG.mul (Sr2lnkrexG.c (R.le (x := 5) (by omega))) gp (R.le (by omega)))
      (R.le (by omega)))
      (Sr2lnkrexG.c (R.le (by omega))) (R.le (by omega))) (by omega) (Or.inl (by omega))
      (R.her k hk) (R.le (R.herS k hk))).mono (by norm_num)

theorem sr2h2qer_g_ra (R : Sr2h2qerRd W S PB ν env CTX cw er p) {ca : ℕ}
    (hA : cw.getD 6 0 + er.getD 2 0 * cw.getD 15 0 + er.getD 3 0 < PB)
    (hv : ν (cw.getD 6 0 + er.getD 2 0 * cw.getD 15 0 + er.getD 3 0) = ca) (hcaW : (ca : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2h2qerRaE env ca 1100 := by
  have hP := R.hPS
  exact (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.add (R.gcx (k := 6) (by omega))
    (Sr2lnkrexG.mul (R.gew (k := 2) (by omega)) (R.gcx (k := 15) (by omega)) (R.le (by omega)))
    (R.le (by omega))) (R.gew (k := 3) (by omega)) (R.le (by omega))) (by omega) (Or.inl hA) hv
    hcaW).mono (by norm_num)

theorem sr2h2qer_g_rb (R : Sr2h2qerRd W S PB ν env CTX cw er p) {sj cb : ℕ}
    (hS1 : cw.getD 13 0 + er.getD 1 0 < PB) (hsj : ν (cw.getD 13 0 + er.getD 1 0) = sj)
    (hA : cw.getD 6 0 + er.getD 0 0 * cw.getD 15 0 + sj < PB)
    (hv : ν (cw.getD 6 0 + er.getD 0 0 * cw.getD 15 0 + sj) = cb) (hcbW : (cb : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2h2qerRbE env cb 1600 := by
  have hP := R.hPS
  have gs := Sr2lnkrexG.ldv (D := D) (Sr2lnkrexG.add (R.gcx (k := 13) (by omega))
    (R.gew (k := 1) (by omega)) (R.le (by omega))) (by omega) (Or.inl hS1) hsj (R.le (by omega))
  exact (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.add (R.gcx (k := 6) (by omega))
    (Sr2lnkrexG.mul (R.gew (k := 0) (by omega)) (R.gcx (k := 15) (by omega)) (R.le (by omega)))
    (R.le (by omega))) gs (R.le (by omega))) (by omega) (Or.inl hA) hv hcbW).mono (by norm_num)

theorem sr2h2qer_g_qlo (R : Sr2h2qerRd W S PB ν env CTX cw er p) {q : ℕ}
    (hA : cw.getD 12 0 + (er.getD 0 0 * cw.getD 3 0 + er.getD 1 0) < PB)
    (hv : ν (cw.getD 12 0 + (er.getD 0 0 * cw.getD 3 0 + er.getD 1 0)) = q) (hqW : (q : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2h2qerQloE env q 1100 := by
  have hP := R.hPS
  exact (Sr2lnkrexG.ldv (Sr2lnkrexG.add (R.gcx (k := 12) (by omega))
    (Sr2lnkrexG.add (Sr2lnkrexG.mul (R.gew (k := 0) (by omega)) (R.gcx (k := 3) (by omega))
      (R.le (by omega))) (R.gew (k := 1) (by omega)) (R.le (by omega))) (R.le (by omega)))
    (by omega) (Or.inl hA) hv hqW).mono (by norm_num)

theorem sr2h2qer_g_qhi (R : Sr2h2qerRd W S PB ν env CTX cw er p) {q : ℕ}
    (hA : cw.getD 12 0 + (er.getD 0 0 * cw.getD 3 0 + er.getD 1 0) + 1 < PB)
    (hv : ν (cw.getD 12 0 + (er.getD 0 0 * cw.getD 3 0 + er.getD 1 0) + 1) = q) (hqW : (q : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2h2qerQhiE env q 1200 := by
  have hP := R.hPS
  exact (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.add (R.gcx (k := 12) (by omega))
    (Sr2lnkrexG.add (Sr2lnkrexG.mul (R.gew (k := 0) (by omega)) (R.gcx (k := 3) (by omega))
      (R.le (by omega))) (R.gew (k := 1) (by omega)) (R.le (by omega))) (R.le (by omega)))
    (Sr2lnkrexG.c (R.le (by omega))) (R.le (by omega)))
    (by omega) (Or.inl hA) hv hqW).mono (by norm_num)

theorem sr2h2qer_g_wt (R : Sr2h2qerRd W S PB ν env CTX cw er p) (hB : cw.getD 16 0 + 2 * p ≤ S) :
    Sr2lnkrexG W S PB D ν sr2h2qerWtE env (cw.getD 16 0 + 2 * p) 200 :=
  have := R.hS4
  (Sr2lnkrexG.add (R.gcx (k := 16) (by omega)) (Sr2lnkrexG.mul (Sr2lnkrexG.c (R.le (by omega)))
    (sr2h2qer_gv R.h4 (by have := R.hlen; omega) (R.le (by omega))) (R.le (by omega)))
    (R.le hB)).mono (by norm_num)

end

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
# Hub planner stage E: the tuple-dependent edge expressions (`ModSr2Hub2PlanQCoreERExD`)

Prefix `sr2h2qer`. Bodies for `sr2h2qerPre` (levels `8 CB, 10 tail, 12 K2, 13 r`), with the
context words `4 w, 5 HB, 7 Q, 8 RED, 9 D0, 10 D1, 11 D2, 14 nnQ`:
* `sr2h2qerHBrE rE`: `HB + r·nnQ + (v·n + j)·2^r` (the folded histogram row of order `r`);
* `sr2h2qerRedE rE`: `RED + 3·Q·r` (the residue table of order `r`);
* `sr2h2qerOmE`: `[¬tail]·K2·(pop = 0 ? D1·D2 : D0·D2) + 2·D0·D1`;
* `sr2h2qerCWE t`: the candidate weight of class `t`, times `sr2h2qerCandE` (`|L(u,j)|·H0(v,j)`).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

def sr2h2qerHBrE (rE : Sr2lnkrexE) : Sr2lnkrexE :=
  .add (.add (sr2h2qerCx 5) (.mul rE (sr2h2qerCx 14)))
    (.mul (.add (.mul (sr2h2qerEw 2) (sr2h2qerCx 3)) (sr2h2qerEw 1)) (.pow2 rE))

def sr2h2qerRedE (rE : Sr2lnkrexE) : Sr2lnkrexE :=
  .add (sr2h2qerCx 8) (.mul (.mul (.c 3) (sr2h2qerCx 7)) rE)

def sr2h2qerOmE : Sr2lnkrexE :=
  .add (.eq (.v 10) (.c 1) (.c 0)
      (.mul (.v 12) (.eq (.ld (.v 8)) (.c 0) (.mul (sr2h2qerCx 10) (sr2h2qerCx 11))
        (.mul (sr2h2qerCx 9) (sr2h2qerCx 11)))))
    (.mul (.mul (.c 2) (sr2h2qerCx 9)) (sr2h2qerCx 10))

/-- `2^{w − r}`. -/
def sr2h2qerPwE : Sr2lnkrexE := .pow2 (.sub (sr2h2qerCx 4) (.v 13))

/-- The non-tail weight `[¬tail]·K2·2^{w−r}·2`. -/
def sr2h2qerXE : Sr2lnkrexE := .eq (.v 10) (.c 1) (.c 0) (.mul (.mul (.v 12) sr2h2qerPwE) (.c 2))

def sr2h2qerCWE (t : ℕ) : Sr2lnkrexE :=
  if t = 0 then .eq (.ld (.v 8)) (.c 0) sr2h2qerXE (.c 0)
  else if t = 1 then .eq (.ld (.v 8)) (.c 0) (.c 0) sr2h2qerXE
  else .mul (.c 4) sr2h2qerPwE

def sr2h2qerCandE : Sr2lnkrexE :=
  .mul (.sub sr2h2qerQhiE sr2h2qerQloE)
    (.ld (.add (sr2h2qerCx 5) (.add (.mul (sr2h2qerEw 2) (sr2h2qerCx 3)) (sr2h2qerEw 1))))

/-! ## Values -/

def sr2h2qerOmV (tl pop K2 D0 D1 D2 : ℕ) : ℕ :=
  (if tl = 1 then 0 else K2 * (if pop = 0 then D1 * D2 else D0 * D2)) + 2 * D0 * D1

def sr2h2qerXV (tl K2 w r : ℕ) : ℕ := if tl = 1 then 0 else K2 * 2 ^ (w - r) * 2

def sr2h2qerCWV (t tl pop K2 w r : ℕ) : ℕ :=
  if t = 0 then (if pop = 0 then sr2h2qerXV tl K2 w r else 0)
  else if t = 1 then (if pop = 0 then 0 else sr2h2qerXV tl K2 w r)
  else 4 * 2 ^ (w - r)

section
variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env cw er : List ℕ} {CTX p : ℕ}

theorem sr2h2qer_g_hbr (R : Sr2h2qerRd W S PB ν env CTX cw er p) {rE : Sr2lnkrexE} {r tr : ℕ}
    (hr : Sr2lnkrexG W S PB D ν rE env r tr)
    (hA : cw.getD 5 0 + r * cw.getD 14 0 + (er.getD 2 0 * cw.getD 3 0 + er.getD 1 0) * 2 ^ r ≤ S)
    (hP : ((2 ^ r + r + 1 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2h2qerHBrE rE) env
      (cw.getD 5 0 + r * cw.getD 14 0 + (er.getD 2 0 * cw.getD 3 0 + er.getD 1 0) * 2 ^ r)
      (2 * tr + 1500 + 30 * r) := by
  have h1 : r * cw.getD 14 0 ≤ S := by omega
  have h2 : (er.getD 2 0 * cw.getD 3 0 + er.getD 1 0) * 2 ^ r ≤ S := by omega
  have h3 : er.getD 2 0 * cw.getD 3 0 + er.getD 1 0 ≤ S := by
    have := Nat.le_mul_of_pos_right (er.getD 2 0 * cw.getD 3 0 + er.getD 1 0)
      (show 0 < 2 ^ r by positivity)
    omega
  exact (Sr2lnkrexG.add (Sr2lnkrexG.add (R.gcx (k := 5) (by omega))
    (Sr2lnkrexG.mul hr (R.gcx (k := 14) (by omega)) (R.le h1)) (R.le (by omega)))
    (Sr2lnkrexG.mul (Sr2lnkrexG.add (Sr2lnkrexG.mul (R.gew (k := 2) (by omega))
      (R.gcx (k := 3) (by omega)) (R.le (by omega))) (R.gew (k := 1) (by omega)) (R.le h3))
      (Sr2lnkrexG.pow2 hr hP) (R.le h2)) (R.le hA)).mono (by omega)

theorem sr2h2qer_g_red (R : Sr2h2qerRd W S PB ν env CTX cw er p) {rE : Sr2lnkrexE} {r tr : ℕ}
    (hr : Sr2lnkrexG W S PB D ν rE env r tr)
    (hA : cw.getD 8 0 + 3 * cw.getD 7 0 * r ≤ S) (h3Q : 3 * cw.getD 7 0 ≤ S) :
    Sr2lnkrexG W S PB D ν (sr2h2qerRedE rE) env (cw.getD 8 0 + 3 * cw.getD 7 0 * r) (tr + 300) :=
  have := R.hS4
  (Sr2lnkrexG.add (R.gcx (k := 8) (by omega)) (Sr2lnkrexG.mul (Sr2lnkrexG.mul
    (Sr2lnkrexG.c (R.le (by omega))) (R.gcx (k := 7) (by omega)) (R.le h3Q)) hr (R.le (by omega)))
    (R.le hA)).mono (by omega)

/-- The class word `pop` at level `8`. -/
theorem sr2h2qer_g_pop (R : Sr2h2qerRd W S PB ν env CTX cw er p) {CB pop : ℕ}
    (h8 : env.getD 8 0 = CB) (hl : 13 < env.length) (hCB : CB < PB) (hv : ν CB = pop)
    (hpW : (pop : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.ld (.v 8)) env pop 30 :=
  Sr2lnkrexG.ldv (sr2h2qer_gv h8 (by omega) (R.le (by have := R.hPS; omega))) (by
    have := R.hPS; omega) (Or.inl hCB) hv hpW

theorem sr2h2qer_g_om (R : Sr2h2qerRd W S PB ν env CTX cw er p) {CB pop tl K2 : ℕ}
    (h8 : env.getD 8 0 = CB) (h10 : env.getD 10 0 = tl) (h12 : env.getD 12 0 = K2)
    (hl : 13 < env.length) (hCB : CB < PB) (hv : ν CB = pop) (hpW : (pop : ℤ) ≤ W)
    (htl : tl ≤ 1) (hK : tl ≠ 1 → 1 ≤ K2)
    (hW : ((sr2h2qerOmV tl pop K2 (cw.getD 9 0) (cw.getD 10 0) (cw.getD 11 0) : ℕ) : ℤ) ≤ W)
    (hW2 : ((2 * cw.getD 9 0 : ℕ) : ℤ) ≤ W) (hK2W : (K2 : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2h2qerOmE env
      (sr2h2qerOmV tl pop K2 (cw.getD 9 0) (cw.getD 10 0) (cw.getD 11 0)) 1000 := by
  unfold sr2h2qerOmV at hW ⊢
  set D0 := cw.getD 9 0
  set D1 := cw.getD 10 0
  set D2 := cw.getD 11 0
  set A := (if tl = 1 then 0 else K2 * (if pop = 0 then D1 * D2 else D0 * D2))
  have hle : ∀ x ≤ A + 2 * D0 * D1, (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hW
  have hP := R.hPS
  have := R.hS4
  have gpop := sr2h2qer_g_pop (D := D) R h8 hl hCB hv hpW
  have c0 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 0)
    (R.le (by omega))
  have c1 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 1)
    (R.le (by omega))
  have c2 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 2)
    (R.le (by omega))
  have hB : 2 * D0 * D1 ≤ A + 2 * D0 * D1 := by omega
  have g2D0 := Sr2lnkrexG.mul c2 (R.gcx (D := D) (k := 9) (by omega))
    hW2
  have hBt := Sr2lnkrexG.mul g2D0 (R.gcx (D := D) (k := 10) (by omega)) (hle _ hB)
  have hAt : Sr2lnkrexG W S PB D ν (.eq (.v 10) (.c 1) (.c 0)
      (.mul (.v 12) (.eq (.ld (.v 8)) (.c 0) (.mul (sr2h2qerCx 10) (sr2h2qerCx 11))
        (.mul (sr2h2qerCx 9) (sr2h2qerCx 11))))) env A 800 := by
    have gtl := sr2h2qer_gv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) h10 (by omega)
      (R.le (x := tl) (by omega))
    refine (Sr2lnkrexG.eq (tq := 700) (vq := K2 * (if pop = 0 then D1 * D2 else D0 * D2)) gtl c1
      (fun _ => c0) (fun htl1 => ?_)).mono ?_
    · have hK2 := hK htl1
      have hA : A = K2 * (if pop = 0 then D1 * D2 else D0 * D2) := if_neg htl1
      have gK := sr2h2qer_gv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) h12 (by omega)
        hK2W
      have hin : Sr2lnkrexG W S PB D ν (.eq (.ld (.v 8)) (.c 0) (.mul (sr2h2qerCx 10) (sr2h2qerCx 11))
          (.mul (sr2h2qerCx 9) (sr2h2qerCx 11))) env (if pop = 0 then D1 * D2 else D0 * D2) 300 := by
        refine (Sr2lnkrexG.eq (tp := 200) (tq := 200) (vp := D1 * D2) (vq := D0 * D2) gpop c0
          (fun h => ?_) (fun h => ?_)).mono (by omega)
        · exact (Sr2lnkrexG.mul (R.gcx (k := 10) (by omega)) (R.gcx (k := 11) (by omega))
            (hle _ (by rw [hA, if_pos h]; nlinarith [Nat.mul_le_mul_right (D1 * D2) hK2]))).mono (by omega)
        · exact (Sr2lnkrexG.mul (R.gcx (k := 9) (by omega)) (R.gcx (k := 11) (by omega))
            (hle _ (by rw [hA, if_neg h]; nlinarith [Nat.mul_le_mul_right (D0 * D2) hK2]))).mono (by omega)
      exact (Sr2lnkrexG.mul gK hin (hle _ (by rw [hA]; omega))).mono (by norm_num)
    · norm_num
  have := Sr2lnkrexG.add hAt hBt (hle _ le_rfl)
  refine (sr2h2qer_g_val this ?_).mono (by norm_num)
  · rfl

theorem sr2h2qer_g_pw (R : Sr2h2qerRd W S PB ν env CTX cw er p) {r : ℕ}
    (h13 : env.getD 13 0 = r) (hl : 13 < env.length) (hrS : r ≤ S)
    (hP : ((2 ^ (cw.getD 4 0 - r) + (cw.getD 4 0 - r) + 1 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2h2qerPwE env (2 ^ (cw.getD 4 0 - r)) (200 + 30 * (cw.getD 4 0 - r)) :=
  (Sr2lnkrexG.pow2 (Sr2lnkrexG.sub (R.gcx (k := 4) (by omega)) (sr2h2qer_gv h13 (by omega) (R.le hrS)))
    hP).mono (by omega)

theorem sr2h2qer_g_x (R : Sr2h2qerRd W S PB ν env CTX cw er p) {r tl K2 : ℕ}
    (h10 : env.getD 10 0 = tl) (h12 : env.getD 12 0 = K2) (h13 : env.getD 13 0 = r)
    (hl : 13 < env.length) (hrS : r ≤ S) (htl : tl ≤ 1)
    (hP : ((2 ^ (cw.getD 4 0 - r) + (cw.getD 4 0 - r) + 1 : ℕ) : ℤ) ≤ W)
    (hX : tl ≠ 1 → ((K2 * 2 ^ (cw.getD 4 0 - r) * 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2h2qerXE env (sr2h2qerXV tl K2 (cw.getD 4 0) r)
      (400 + 30 * (cw.getD 4 0 - r)) := by
  have hP' := R.hPS
  have := R.hS4
  have gtl := sr2h2qer_gv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) h10 (by omega)
    (R.le (x := tl) (by omega))
  have c0 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 0)
    (R.le (by omega))
  have c1 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 1)
    (R.le (by omega))
  have c2 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 2)
    (R.le (by omega))
  have hb : tl ≠ 1 → Sr2lnkrexG W S PB D ν (.mul (.mul (.v 12) sr2h2qerPwE) (.c 2)) env
      (K2 * 2 ^ (cw.getD 4 0 - r) * 2) (300 + 30 * (cw.getD 4 0 - r)) := fun h => by
    have hx := hX h
    have hk1 : ((K2 * 2 ^ (cw.getD 4 0 - r) : ℕ) : ℤ) ≤ W :=
      le_trans (by exact_mod_cast (by omega : K2 * 2 ^ (cw.getD 4 0 - r) ≤
        K2 * 2 ^ (cw.getD 4 0 - r) * 2)) hx
    have hk0 : ((K2 : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast
      (Nat.le_mul_of_pos_right K2 (show 0 < 2 ^ (cw.getD 4 0 - r) by positivity))) hk1
    exact (Sr2lnkrexG.mul (Sr2lnkrexG.mul (sr2h2qer_gv h12 (by omega) hk0)
      (sr2h2qer_g_pw (D := D) R h13 hl hrS hP) hk1) c2 hx).mono (by omega)
  by_cases h : tl = 1
  · refine (sr2h2qer_g_val (Sr2lnkrexG.eq (vq := 0) (tq := 0) gtl c1 (fun _ => c0) (fun h' => (h' h).elim)) ?_).mono ?_
    · simp [sr2h2qerXV, h]
    · simp only [max_def]; split_ifs <;> omega
  · refine (sr2h2qer_g_val (Sr2lnkrexG.eq (vp := 0) (tp := 0) gtl c1 (fun h' => (h h').elim) (fun _ => hb h)) ?_).mono ?_
    · simp [sr2h2qerXV, h]
    · simp only [max_def]; split_ifs <;> omega

theorem sr2h2qer_g_cw (R : Sr2h2qerRd W S PB ν env CTX cw er p) (t : ℕ) {CB pop r tl K2 : ℕ}
    (h8 : env.getD 8 0 = CB) (h10 : env.getD 10 0 = tl) (h12 : env.getD 12 0 = K2)
    (h13 : env.getD 13 0 = r) (hl : 13 < env.length) (hCB : CB < PB) (hv : ν CB = pop)
    (hpW : (pop : ℤ) ≤ W) (hrS : r ≤ S) (htl : tl ≤ 1)
    (hP : ((2 ^ (cw.getD 4 0 - r) + (cw.getD 4 0 - r) + 1 : ℕ) : ℤ) ≤ W)
    (hX : tl ≠ 1 → ((K2 * 2 ^ (cw.getD 4 0 - r) * 2 : ℕ) : ℤ) ≤ W)
    (h4 : ((4 * 2 ^ (cw.getD 4 0 - r) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2h2qerCWE t) env (sr2h2qerCWV t tl pop K2 (cw.getD 4 0) r)
      (600 + 30 * (cw.getD 4 0 - r)) := by
  have hP' := R.hPS
  have := R.hS4
  have gp := sr2h2qer_g_pop (D := D) R h8 hl hCB hv hpW
  have gx := sr2h2qer_g_x (D := D) R h10 h12 h13 hl hrS htl hP hX
  have c0 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 0)
    (R.le (by omega))
  unfold sr2h2qerCWE sr2h2qerCWV
  rcases Nat.lt_trichotomy t 1 with ht | rfl | ht
  · have ht0 : t = 0 := by omega
    subst ht0
    simp only [if_true]
    refine (Sr2lnkrexG.eq gp c0 (fun _ => gx) (fun _ => c0)).mono ?_
    simp only [max_def]; split_ifs <;> omega
  · simp only [one_ne_zero, if_false, if_true]
    refine (sr2h2qer_g_val (Sr2lnkrexG.eq gp c0 (fun _ => c0) (fun _ => gx)) ?_).mono ?_
    · split_ifs <;> rfl
    · simp only [max_def]; split_ifs <;> omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact (Sr2lnkrexG.mul (Sr2lnkrexG.c (R.le (by omega))) (sr2h2qer_g_pw (D := D) R h13 hl hrS hP)
      h4).mono (by omega)

theorem sr2h2qer_g_cand (R : Sr2h2qerRd W S PB ν env CTX cw er p) {qlo qhi h0 : ℕ}
    (hA : cw.getD 12 0 + (er.getD 0 0 * cw.getD 3 0 + er.getD 1 0) + 1 < PB)
    (hlo : ν (cw.getD 12 0 + (er.getD 0 0 * cw.getD 3 0 + er.getD 1 0)) = qlo)
    (hhi : ν (cw.getD 12 0 + (er.getD 0 0 * cw.getD 3 0 + er.getD 1 0) + 1) = qhi)
    (hqW : (qhi : ℤ) ≤ W) (hqlW : (qlo : ℤ) ≤ W)
    (hH : cw.getD 5 0 + (er.getD 2 0 * cw.getD 3 0 + er.getD 1 0) < PB)
    (hh : ν (cw.getD 5 0 + (er.getD 2 0 * cw.getD 3 0 + er.getD 1 0)) = h0) (hhW : (h0 : ℤ) ≤ W)
    (hW : (((qhi - qlo) * h0 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2h2qerCandE env ((qhi - qlo) * h0) 4000 := by
  have hP := R.hPS
  have hdW : ((qhi - qlo : ℕ) : ℤ) ≤ W := le_trans (by push_cast; omega) hqW
  exact (Sr2lnkrexG.mul (Sr2lnkrexG.sub (sr2h2qer_g_qhi (D := D) R hA hhi hqW)
    (sr2h2qer_g_qlo (D := D) R (by omega) hlo hqlW))
    (Sr2lnkrexG.ldv (Sr2lnkrexG.add (R.gcx (k := 5) (by omega)) (Sr2lnkrexG.add (Sr2lnkrexG.mul
      (R.gew (k := 2) (by omega)) (R.gcx (k := 3) (by omega)) (R.le (by omega)))
      (R.gew (k := 1) (by omega)) (R.le (by omega))) (R.le (by omega))) (by omega) (Or.inl hH) hh
      hhW) hW).mono (by norm_num)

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
# Hub planner stage E: the complete per-edge expressions (`ModSr2Hub2PlanQCoreERExE`)

Prefix `sr2h2qer`. The tuple prefix `sr2h2qerPre` around the bodies of ModSr2Hub2PlanQCoreERExD,
at the fill environment `[N, OUT, PB, CTX, p]` of edge `p`:
* `sr2h2qerHBrF`: `HB + R·nnQ + (v·n + j)·2^R`, `R = sr2h2qerRo` (the order of `τ`, `w` if
  `τ ≥ |cls|`);
* `sr2h2qerRedF`: `RED + 3·Q·R`;
* `sr2h2qerOmF`: `Ω` of `τ` (`0` if `τ ≥ |cls|`);
* `sr2h2qerCWF t`: `CW_t(τ)·|L(u,j)|·H0(v,j)` (`0` if `τ ≥ |cls|`).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

def sr2h2qerHBrF : Sr2lnkrexE := sr2h2qerPre (sr2h2qerHBrE (.v 13)) (sr2h2qerHBrE (sr2h2qerCx 4))
def sr2h2qerRedF : Sr2lnkrexE := sr2h2qerPre (sr2h2qerRedE (.v 13)) (sr2h2qerRedE (sr2h2qerCx 4))
def sr2h2qerOmF : Sr2lnkrexE := sr2h2qerPre sr2h2qerOmE (.c 0)
def sr2h2qerCWF (t : ℕ) : Sr2lnkrexE := sr2h2qerPre (.mul (sr2h2qerCWE t) sr2h2qerCandE) (.c 0)

/-- The capped signature sum of `τ`. -/
def sr2h2qerEo (cls : List (ℕ × List ℕ)) (n τ : ℕ) : ℕ :=
  min (cls.getD τ (0, [])).2.sum (sr2h2qerLv n + 1)

/-- The order used for edge tuple `τ`. -/
def sr2h2qerRo (cls : List (ℕ × List ℕ)) (n w τ : ℕ) : ℕ :=
  if τ < cls.length then sr2h2qerRv w (sr2h2qerLv n) (sr2h2qerEo cls n τ) else w

theorem sr2h2qer_Rv_le (w L e : ℕ) : sr2h2qerRv w L e ≤ w := by
  unfold sr2h2qerRv; split_ifs <;> omega

theorem sr2h2qer_Ro_le (cls : List (ℕ × List ℕ)) (n w τ : ℕ) : sr2h2qerRo cls n w τ ≤ w := by
  unfold sr2h2qerRo; split_ifs
  · exact sr2h2qer_Rv_le _ _ _
  · exact le_rfl

/-- The class table seen by the expressions. -/
structure Sr2h2qerCl (W : ℤ) (PB : ℕ) (ν : ℕ → ℤ) (CLS nb : ℕ) (cls : List (ℕ × List ℕ)) :
    Prop where
  hC : ν CLS = cls.length
  hCq : ∀ t (ht : t < cls.length), (cls[t]).2.length = nb ∧
    ∀ r (hr : r < (cls[t]).2.length), ν (CLS + 1 + (1 + nb) * t + 1 + r) = ((cls[t]).2[r] : ℤ)
  hpop : ∀ t (ht : t < cls.length), ν (CLS + 1 + (1 + nb) * t) = ((cls[t]).1 : ℤ)
  hCPB : CLS + 1 + (1 + nb) * cls.length ≤ PB
  hsigW : ∀ t (ht : t < cls.length) r (hr : r < (cls[t]).2.length), ((cls[t]).2[r] : ℤ) ≤ W
  hpopW : ∀ t (ht : t < cls.length), ((cls[t]).1 : ℤ) ≤ W

section
variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {cw er : List ℕ} {CTX p : ℕ}

theorem Sr2h2qerRd.ext {env : List ℕ} (R : Sr2h2qerRd W S PB ν env CTX cw er p) (env' : List ℕ)
    (h3 : env'.getD 3 0 = CTX) (h4 : env'.getD 4 0 = p) (hl : 4 < env'.length) :
    Sr2h2qerRd W S PB ν env' CTX cw er p :=
  { R with h3 := h3, h4 := h4, hlen := hl }

/-- The prefix, from the reader structures. -/
theorem sr2h2qer_preR {b b0 : Sr2lnkrexE} {a0 a1 a2 y tb y0 tb0 : ℕ} {cls : List (ℕ × List ℕ)}
    (R : Sr2h2qerRd W S PB ν [a0, a1, a2, CTX, p] CTX cw er p)
    (Cl : Sr2h2qerCl W PB ν (cw.getD 1 0) (cw.getD 2 0) cls) (hwS : cw.getD 4 0 ≤ S)
    (hW : ((S + 10 ^ 18 * (cw.getD 3 0 + 3) + 2 ^ (Nat.log2 (cw.getD 3 0) + 2) : ℕ) : ℤ) ≤ W)
    (hb : er.getD 4 0 < cls.length → Sr2lnkrexG W S PB D ν b
      (sr2h2qerPreEnv a0 a1 a2 CTX p (er.getD 4 0) cls (cw.getD 1 0) (cw.getD 2 0) (cw.getD 3 0)
        (cw.getD 4 0)) y tb)
    (hb0 : ¬ er.getD 4 0 < cls.length →
      Sr2lnkrexG W S PB D ν b0 [a0, a1, a2, CTX, p, er.getD 4 0, cls.length] y0 tb0) :
    Sr2lnkrexG W S PB D ν (sr2h2qerPre b b0) [a0, a1, a2, CTX, p]
      (if er.getD 4 0 < cls.length then y else y0)
      (sr2h2qerPreT (cw.getD 3 0) (cw.getD 2 0) + tb + tb0) := by
  have hc : ∀ k < 21, ν (CTX + k) = (cw.getD k 0 : ℤ) := R.hcw
  have h0 := hc 0 (by omega); rw [Nat.add_zero] at h0
  have := R.herPB; have := R.hcwPB; have := R.hPS
  exact sr2h2qer_pre_G h0 (hc 1 (by omega)) (hc 2 (by omega)) (hc 3 (by omega)) (hc 4 (by omega))
    (by omega) (R.her 4 (by omega)) (by omega) (R.le (R.herS 4 (by omega))) Cl.hC Cl.hCq Cl.hCPB
    Cl.hsigW hwS R.hPS hW hb hb0

end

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
# Hub planner stage E: the input facts of the per-edge fills (`ModSr2Hub2PlanQCoreERIn`)

Prefix `sr2h2qer`. `Sr2h2qerIn W S IN PB μ CTX E cw er`: the context words `cw` at `CTX`, the
edge records `er p = [v', j, v, a, τ]` at `EDG + 1 + 5p` (`EDG = cw 0`) of the input memory `μ`,
all below `IN`; `IN ≤ PB ≤ S ≤ W`. A memory `ν` agreeing with `μ` below `IN` gives the reader
structure `Sr2h2qerRd` of every edge.
-/

namespace APSPResearch.Modular.SharedRows

structure Sr2h2qerIn (W : ℤ) (S IN PB : ℕ) (μ : ℕ → ℤ) (CTX E : ℕ) (cw : List ℕ)
    (er : ℕ → List ℕ) : Prop where
  hcw : ∀ k < 21, μ (CTX + k) = (cw.getD k 0 : ℤ)
  hcwIN : CTX + 21 ≤ IN
  her : ∀ p < E, ∀ k < 5, μ (cw.getD 0 0 + 1 + 5 * p + k) = ((er p).getD k 0 : ℤ)
  herIN : cw.getD 0 0 + 1 + 5 * E ≤ IN
  hIP : IN ≤ PB
  hPS : PB ≤ S
  hS4 : 4 ≤ S
  hSW : (S : ℤ) ≤ W
  hcwW : ∀ k < 21, (cw.getD k 0 : ℤ) ≤ W
  herS : ∀ p < E, ∀ k < 5, (er p).getD k 0 ≤ S

theorem Sr2h2qerIn.rd {W : ℤ} {S IN PB : ℕ} {μ ν : ℕ → ℤ} {CTX E : ℕ} {cw : List ℕ}
    {er : ℕ → List ℕ} (I : Sr2h2qerIn W S IN PB μ CTX E cw er)
    (hag : ∀ a < IN, ν a = μ a) {p : ℕ} (hp : p < E) {env : List ℕ}
    (h3 : env.getD 3 0 = CTX) (h4 : env.getD 4 0 = p) (hl : 4 < env.length) :
    Sr2h2qerRd W S PB ν env CTX cw (er p) p where
  h3 := h3
  h4 := h4
  hlen := hl
  hcw k hk := by rw [hag _ (by have := I.hcwIN; omega)]; exact I.hcw k hk
  hcwPB := by have := I.hcwIN; have := I.hIP; omega
  her k hk := by
    have := I.herIN
    rw [hag _ (by omega)]; exact I.her p hp k hk
  herPB := by have := I.herIN; have := I.hIP; omega
  hPS := I.hPS
  hS4 := I.hS4
  hSW := I.hSW
  hcwW := I.hcwW
  herS := I.herS p hp

theorem Sr2h2qerCl.congr {W : ℤ} {IN PB : ℕ} {μ ν : ℕ → ℤ} {CLS nb : ℕ}
    {cls : List (ℕ × List ℕ)} (C : Sr2h2qerCl W IN μ CLS nb cls) (hIP : IN ≤ PB)
    (hag : ∀ a < IN, ν a = μ a) : Sr2h2qerCl W PB ν CLS nb cls where
  hC := by rw [hag _ (by have := C.hCPB; omega)]; exact C.hC
  hCq t ht := by
    refine ⟨(C.hCq t ht).1, fun r hr => ?_⟩
    have h1 := C.hCPB
    have h2 : (1 + nb) * (t + 1) ≤ (1 + nb) * cls.length := Nat.mul_le_mul_left _ ht
    have h3 := (C.hCq t ht).1
    rw [hag _ (by nlinarith)]; exact (C.hCq t ht).2 r hr
  hpop t ht := by
    have h1 := C.hCPB
    have h2 : (1 + nb) * (t + 1) ≤ (1 + nb) * cls.length := Nat.mul_le_mul_left _ ht
    rw [hag _ (by nlinarith)]; exact C.hpop t ht
  hCPB := le_trans C.hCPB hIP
  hsigW := C.hsigW
  hpopW := C.hpopW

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
# Hub planner stage E: values of the order-dependent edge fields (`ModSr2Hub2PlanQCoreERVal`)

Prefix `sr2h2qer`. At the reader `R` of edge `p` (record `er = [v', j, v, a, τ]`, context `cw`),
class table `cls`:
* `sr2h2qerHBrV`: `HB + Ro·nnQ + (v·n + j)·2^Ro` (`sr2h2qer_g_HBrF`);
* `sr2h2qerRedV`: `RED + 3·Q·Ro` (`sr2h2qer_g_RedF`);
with `Ro = sr2h2qerRo cls n w τ` (ExE).
-/

namespace APSPResearch.Modular.SharedRows

def sr2h2qerHBrV (cls : List (ℕ × List ℕ)) (cw er : List ℕ) : ℕ :=
  cw.getD 5 0 + sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0) * cw.getD 14 0 +
    (er.getD 2 0 * cw.getD 3 0 + er.getD 1 0) *
      2 ^ sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0)

def sr2h2qerRedV (cls : List (ℕ × List ℕ)) (cw er : List ℕ) : ℕ :=
  cw.getD 8 0 + 3 * cw.getD 7 0 * sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0)

section
variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {cw er : List ℕ} {CTX p : ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2h2qer_g_HBrF {a0 a1 a2 : ℕ} {cls : List (ℕ × List ℕ)}
    (R : Sr2h2qerRd W S PB ν [a0, a1, a2, CTX, p] CTX cw er p)
    (Cl : Sr2h2qerCl W PB ν (cw.getD 1 0) (cw.getD 2 0) cls) (hwS : cw.getD 4 0 ≤ S)
    (hW : ((S + 10 ^ 18 * (cw.getD 3 0 + 3) + 2 ^ (Nat.log2 (cw.getD 3 0) + 2) : ℕ) : ℤ) ≤ W)
    (hA : sr2h2qerHBrV cls cw er ≤ S)
    (hP : ((2 ^ sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0) +
      sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0) + 1 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2h2qerHBrF [a0, a1, a2, CTX, p] (sr2h2qerHBrV cls cw er)
      (sr2h2qerPreT (cw.getD 3 0) (cw.getD 2 0) + 3300 + 60 * cw.getD 4 0) := by
  have hS4 := R.hS4
  have hPS := R.hPS
  have hb : er.getD 4 0 < cls.length →
      Sr2lnkrexG W S PB D ν (sr2h2qerHBrE (.v 13))
        (sr2h2qerPreEnv a0 a1 a2 CTX p (er.getD 4 0) cls (cw.getD 1 0) (cw.getD 2 0) (cw.getD 3 0)
          (cw.getD 4 0)) (sr2h2qerHBrV cls cw er) (1650 + 30 * cw.getD 4 0) := by
    intro hτ
    have hro : sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0) =
        sr2h2qerRv (cw.getD 4 0) (sr2h2qerLv (cw.getD 3 0))
          (sr2h2qerEo cls (cw.getD 3 0) (er.getD 4 0)) := by
      unfold sr2h2qerRo; rw [if_pos hτ]
    have h13 : (sr2h2qerPreEnv a0 a1 a2 CTX p (er.getD 4 0) cls (cw.getD 1 0) (cw.getD 2 0)
        (cw.getD 3 0) (cw.getD 4 0)).getD 13 0 = sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0)
          (er.getD 4 0) := by
      rw [hro]; simp [sr2h2qerPreEnv, sr2h2qerEo]
    have R' := R.ext (sr2h2qerPreEnv a0 a1 a2 CTX p (er.getD 4 0) cls (cw.getD 1 0) (cw.getD 2 0)
      (cw.getD 3 0) (cw.getD 4 0)) (by simp [sr2h2qerPreEnv]) (by simp [sr2h2qerPreEnv])
      (by simp [sr2h2qerPreEnv])
    have hr := sr2h2qer_gv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) h13
      (by simp [sr2h2qerPreEnv])
      (R.le (le_trans (sr2h2qer_Ro_le cls _ _ _) hwS))
    have := sr2h2qer_Ro_le cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0)
    exact (sr2h2qer_g_hbr R' hr hA hP).mono (by omega)
  have hb0 : ¬ er.getD 4 0 < cls.length →
      Sr2lnkrexG W S PB D ν (sr2h2qerHBrE (sr2h2qerCx 4))
        [a0, a1, a2, CTX, p, er.getD 4 0, cls.length] (sr2h2qerHBrV cls cw er) (1650 + 30 * cw.getD 4 0) := by
    intro hτ
    have hro : sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0) = cw.getD 4 0 := by
      unfold sr2h2qerRo; rw [if_neg hτ]
    have R' := R.ext [a0, a1, a2, CTX, p, er.getD 4 0, cls.length] (by simp) (by simp) (by simp)
    have hr := R'.gcx (D := D) (k := 4) (by omega)
    unfold sr2h2qerHBrV at hA ⊢
    rw [hro] at hA ⊢
    rw [hro] at hP
    exact (sr2h2qer_g_hbr R' hr hA hP).mono (by omega)
  have := sr2h2qer_preR R Cl hwS hW hb hb0
  rw [ite_self] at this
  exact this.mono (by omega)

set_option maxHeartbeats 4000000 in
theorem sr2h2qer_g_RedF {a0 a1 a2 : ℕ} {cls : List (ℕ × List ℕ)}
    (R : Sr2h2qerRd W S PB ν [a0, a1, a2, CTX, p] CTX cw er p)
    (Cl : Sr2h2qerCl W PB ν (cw.getD 1 0) (cw.getD 2 0) cls) (hwS : cw.getD 4 0 ≤ S)
    (hW : ((S + 10 ^ 18 * (cw.getD 3 0 + 3) + 2 ^ (Nat.log2 (cw.getD 3 0) + 2) : ℕ) : ℤ) ≤ W)
    (hA : sr2h2qerRedV cls cw er ≤ S)
    (h3Q : 3 * cw.getD 7 0 ≤ S) :
    Sr2lnkrexG W S PB D ν sr2h2qerRedF [a0, a1, a2, CTX, p] (sr2h2qerRedV cls cw er)
      (sr2h2qerPreT (cw.getD 3 0) (cw.getD 2 0) + 800) := by
  have hS4 := R.hS4
  have hPS := R.hPS
  have hb : er.getD 4 0 < cls.length →
      Sr2lnkrexG W S PB D ν (sr2h2qerRedE (.v 13))
        (sr2h2qerPreEnv a0 a1 a2 CTX p (er.getD 4 0) cls (cw.getD 1 0) (cw.getD 2 0) (cw.getD 3 0)
          (cw.getD 4 0)) (sr2h2qerRedV cls cw er) (400) := by
    intro hτ
    have hro : sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0) =
        sr2h2qerRv (cw.getD 4 0) (sr2h2qerLv (cw.getD 3 0))
          (sr2h2qerEo cls (cw.getD 3 0) (er.getD 4 0)) := by
      unfold sr2h2qerRo; rw [if_pos hτ]
    have h13 : (sr2h2qerPreEnv a0 a1 a2 CTX p (er.getD 4 0) cls (cw.getD 1 0) (cw.getD 2 0)
        (cw.getD 3 0) (cw.getD 4 0)).getD 13 0 = sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0)
          (er.getD 4 0) := by
      rw [hro]; simp [sr2h2qerPreEnv, sr2h2qerEo]
    have R' := R.ext (sr2h2qerPreEnv a0 a1 a2 CTX p (er.getD 4 0) cls (cw.getD 1 0) (cw.getD 2 0)
      (cw.getD 3 0) (cw.getD 4 0)) (by simp [sr2h2qerPreEnv]) (by simp [sr2h2qerPreEnv])
      (by simp [sr2h2qerPreEnv])
    have hr := sr2h2qer_gv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) h13
      (by simp [sr2h2qerPreEnv])
      (R.le (le_trans (sr2h2qer_Ro_le cls _ _ _) hwS))
    have := sr2h2qer_Ro_le cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0)
    exact (sr2h2qer_g_red R' hr hA h3Q).mono (by omega)
  have hb0 : ¬ er.getD 4 0 < cls.length →
      Sr2lnkrexG W S PB D ν (sr2h2qerRedE (sr2h2qerCx 4))
        [a0, a1, a2, CTX, p, er.getD 4 0, cls.length] (sr2h2qerRedV cls cw er) (400) := by
    intro hτ
    have hro : sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0) = cw.getD 4 0 := by
      unfold sr2h2qerRo; rw [if_neg hτ]
    have R' := R.ext [a0, a1, a2, CTX, p, er.getD 4 0, cls.length] (by simp) (by simp) (by simp)
    have hr := R'.gcx (D := D) (k := 4) (by omega)
    unfold sr2h2qerRedV at hA ⊢
    rw [hro] at hA ⊢
    exact (sr2h2qer_g_red R' hr hA h3Q).mono (by omega)
  have := sr2h2qer_preR R Cl hwS hW hb hb0
  rw [ite_self] at this
  exact this.mono (by omega)

/-- The weight `Ω` of an edge: `0` outside the class table. -/
def sr2h2qerOmVal (cls : List (ℕ × List ℕ)) (cw er : List ℕ) : ℕ :=
  if er.getD 4 0 < cls.length then
    sr2h2qerOmV (sr2h2qerTl (sr2h2qerLv (cw.getD 3 0)) (sr2h2qerEo cls (cw.getD 3 0) (er.getD 4 0)))
      (cls.getD (er.getD 4 0) (0, [])).1
      (sr2h2qerK2 (sr2h2qerLv (cw.getD 3 0)) (sr2h2qerEo cls (cw.getD 3 0) (er.getD 4 0)))
      (cw.getD 9 0) (cw.getD 10 0) (cw.getD 11 0)
  else 0

theorem sr2h2qer_getD_eq (cls : List (ℕ × List ℕ)) (t : ℕ) (h : t < cls.length) :
    cls.getD t (0, []) = cls[t] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem sr2h2qer_Tl_le (L e : ℕ) : sr2h2qerTl L e ≤ 1 := by
  unfold sr2h2qerTl; split_ifs <;> omega

theorem sr2h2qer_K2_pos (L e : ℕ) : sr2h2qerTl L e ≠ 1 → 1 ≤ sr2h2qerK2 L e := by
  unfold sr2h2qerTl sr2h2qerK2; split_ifs <;> simp [Nat.one_le_two_pow]

set_option maxHeartbeats 4000000 in
theorem sr2h2qer_g_OmF {a0 a1 a2 : ℕ} {cls : List (ℕ × List ℕ)}
    (R : Sr2h2qerRd W S PB ν [a0, a1, a2, CTX, p] CTX cw er p)
    (Cl : Sr2h2qerCl W PB ν (cw.getD 1 0) (cw.getD 2 0) cls) (hwS : cw.getD 4 0 ≤ S)
    (hW : ((S + 10 ^ 18 * (cw.getD 3 0 + 3) + 2 ^ (Nat.log2 (cw.getD 3 0) + 2) : ℕ) : ℤ) ≤ W)
    (hτ : er.getD 4 0 < cls.length →
      ((sr2h2qerOmVal cls cw er : ℕ) : ℤ) ≤ W ∧
      ((sr2h2qerK2 (sr2h2qerLv (cw.getD 3 0)) (sr2h2qerEo cls (cw.getD 3 0) (er.getD 4 0)) : ℕ) : ℤ) ≤ W ∧
      ((2 * cw.getD 9 0 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2h2qerOmF [a0, a1, a2, CTX, p] (sr2h2qerOmVal cls cw er)
      (sr2h2qerPreT (cw.getD 3 0) (cw.getD 2 0) + 1100) := by
  have hS4 := R.hS4
  have hPS := R.hPS
  have hb : er.getD 4 0 < cls.length →
      Sr2lnkrexG W S PB D ν sr2h2qerOmE
        (sr2h2qerPreEnv a0 a1 a2 CTX p (er.getD 4 0) cls (cw.getD 1 0) (cw.getD 2 0) (cw.getD 3 0)
          (cw.getD 4 0)) (sr2h2qerOmVal cls cw er) 1000 := by
    intro hτl
    obtain ⟨h1, h2, h3⟩ := hτ hτl
    have R' := R.ext (sr2h2qerPreEnv a0 a1 a2 CTX p (er.getD 4 0) cls (cw.getD 1 0) (cw.getD 2 0)
      (cw.getD 3 0) (cw.getD 4 0)) (by simp [sr2h2qerPreEnv]) (by simp [sr2h2qerPreEnv])
      (by simp [sr2h2qerPreEnv])
    have hgetD : cls.getD (er.getD 4 0) (0, []) = cls[er.getD 4 0] := by
      exact sr2h2qer_getD_eq _ _ hτl
    have hv : ν (cw.getD 1 0 + 1 + (1 + cw.getD 2 0) * er.getD 4 0) =
        (((cls.getD (er.getD 4 0) (0, [])).1 : ℕ) : ℤ) := by
      rw [hgetD]; exact Cl.hpop _ hτl
    have hCB : cw.getD 1 0 + 1 + (1 + cw.getD 2 0) * er.getD 4 0 < PB := by
      have h1 := Cl.hCPB
      have h2 : (1 + cw.getD 2 0) * (er.getD 4 0 + 1) ≤ (1 + cw.getD 2 0) * cls.length :=
        Nat.mul_le_mul_left _ hτl
      nlinarith
    have hOm : sr2h2qerOmVal cls cw er = sr2h2qerOmV
        (sr2h2qerTl (sr2h2qerLv (cw.getD 3 0)) (sr2h2qerEo cls (cw.getD 3 0) (er.getD 4 0)))
        (cls.getD (er.getD 4 0) (0, [])).1
        (sr2h2qerK2 (sr2h2qerLv (cw.getD 3 0)) (sr2h2qerEo cls (cw.getD 3 0) (er.getD 4 0)))
        (cw.getD 9 0) (cw.getD 10 0) (cw.getD 11 0) := by
      unfold sr2h2qerOmVal; rw [if_pos hτl]
    rw [hOm] at h1 ⊢
    exact sr2h2qer_g_om (D := D) R' (by simp [sr2h2qerPreEnv]) (by simp [sr2h2qerPreEnv, sr2h2qerEo])
      (by simp [sr2h2qerPreEnv, sr2h2qerEo]) (by simp [sr2h2qerPreEnv]) hCB hv
      (by rw [hgetD]; exact Cl.hpopW _ hτl) (sr2h2qer_Tl_le _ _) (sr2h2qer_K2_pos _ _) h1 h3 h2
  have hb0 : ¬ er.getD 4 0 < cls.length →
      Sr2lnkrexG W S PB D ν (.c 0) [a0, a1, a2, CTX, p, er.getD 4 0, cls.length] (sr2h2qerOmVal cls cw er) 10 := by
    intro hτl
    have : sr2h2qerOmVal cls cw er = 0 := by unfold sr2h2qerOmVal; rw [if_neg hτl]
    rw [this]
    exact Sr2lnkrexG.c (by have := R.le (x := 0) (by omega); simpa using this)
  have := sr2h2qer_preR R Cl hwS hW hb hb0
  rw [ite_self] at this
  exact this.mono (by omega)

end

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
# Hub planner stage E: the candidate-weight expression (`ModSr2Hub2PlanQCoreERCwf`)

Prefix `sr2h2qer`. `sr2h2qerCwVal t`: the value of `sr2h2qerCWF t` at an edge, namely
`CW_t(τ) · ((qhi − qlo) · h0)` (`0` outside the class table); `sr2h2qer_g_CWF`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The tuple part `CW_t(τ)` of the candidate weight. -/
def sr2h2qerCwT (t : ℕ) (cls : List (ℕ × List ℕ)) (cw er : List ℕ) : ℕ :=
  if er.getD 4 0 < cls.length then
    sr2h2qerCWV t (sr2h2qerTl (sr2h2qerLv (cw.getD 3 0)) (sr2h2qerEo cls (cw.getD 3 0) (er.getD 4 0)))
      (cls.getD (er.getD 4 0) (0, []) ).1
      (sr2h2qerK2 (sr2h2qerLv (cw.getD 3 0)) (sr2h2qerEo cls (cw.getD 3 0) (er.getD 4 0)))
      (cw.getD 4 0) (sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0))
  else 0

/-- The value of `sr2h2qerCWF t` at an edge with `|L| = qhi − qlo` and `H0 = h0`. -/
def sr2h2qerCwVal (t : ℕ) (cls : List (ℕ × List ℕ)) (cw er : List ℕ) (qlo qhi h0 : ℕ) : ℕ :=
  sr2h2qerCwT t cls cw er * ((qhi - qlo) * h0)

section
variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {cw er : List ℕ} {CTX p : ℕ}

set_option maxHeartbeats 8000000 in
theorem sr2h2qer_g_CWF (t : ℕ) {a0 a1 a2 qlo qhi h0 : ℕ} {cls : List (ℕ × List ℕ)}
    (R : Sr2h2qerRd W S PB ν [a0, a1, a2, CTX, p] CTX cw er p)
    (Cl : Sr2h2qerCl W PB ν (cw.getD 1 0) (cw.getD 2 0) cls) (hwS : cw.getD 4 0 ≤ S)
    (hW : ((S + 10 ^ 18 * (cw.getD 3 0 + 3) + 2 ^ (Nat.log2 (cw.getD 3 0) + 2) : ℕ) : ℤ) ≤ W)
    (hA : cw.getD 12 0 + (er.getD 0 0 * cw.getD 3 0 + er.getD 1 0) + 1 < PB)
    (hlo : ν (cw.getD 12 0 + (er.getD 0 0 * cw.getD 3 0 + er.getD 1 0)) = qlo)
    (hhi : ν (cw.getD 12 0 + (er.getD 0 0 * cw.getD 3 0 + er.getD 1 0) + 1) = qhi)
    (hqW : (qhi : ℤ) ≤ W) (hqlW : (qlo : ℤ) ≤ W)
    (hH : cw.getD 5 0 + (er.getD 2 0 * cw.getD 3 0 + er.getD 1 0) < PB)
    (hh : ν (cw.getD 5 0 + (er.getD 2 0 * cw.getD 3 0 + er.getD 1 0)) = h0) (hhW : (h0 : ℤ) ≤ W)
    (hcand : (((qhi - qlo) * h0 : ℕ) : ℤ) ≤ W)
    (hτ : er.getD 4 0 < cls.length →
      ((sr2h2qerCwVal t cls cw er qlo qhi h0 : ℕ) : ℤ) ≤ W ∧
      ((2 ^ (cw.getD 4 0 - sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0)) +
        (cw.getD 4 0 - sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0)) + 1 : ℕ) : ℤ) ≤ W ∧
      (sr2h2qerTl (sr2h2qerLv (cw.getD 3 0)) (sr2h2qerEo cls (cw.getD 3 0) (er.getD 4 0)) ≠ 1 →
        ((sr2h2qerK2 (sr2h2qerLv (cw.getD 3 0)) (sr2h2qerEo cls (cw.getD 3 0) (er.getD 4 0)) *
          2 ^ (cw.getD 4 0 - sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0)) * 2 : ℕ) : ℤ) ≤ W) ∧
      ((4 * 2 ^ (cw.getD 4 0 - sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0)) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2h2qerCWF t) [a0, a1, a2, CTX, p]
      (sr2h2qerCwVal t cls cw er qlo qhi h0)
      (sr2h2qerPreT (cw.getD 3 0) (cw.getD 2 0) + 6000 + 30 * cw.getD 4 0) := by
  have hS4 := R.hS4
  have hPS := R.hPS
  have hb : er.getD 4 0 < cls.length →
      Sr2lnkrexG W S PB D ν (.mul (sr2h2qerCWE t) sr2h2qerCandE)
        (sr2h2qerPreEnv a0 a1 a2 CTX p (er.getD 4 0) cls (cw.getD 1 0) (cw.getD 2 0) (cw.getD 3 0)
          (cw.getD 4 0)) (sr2h2qerCwVal t cls cw er qlo qhi h0)
        (5000 + 30 * cw.getD 4 0) := by
    intro hτl
    obtain ⟨h1, h2, h3, h4⟩ := hτ hτl
    have R' := R.ext (sr2h2qerPreEnv a0 a1 a2 CTX p (er.getD 4 0) cls (cw.getD 1 0) (cw.getD 2 0)
      (cw.getD 3 0) (cw.getD 4 0)) (by simp [sr2h2qerPreEnv]) (by simp [sr2h2qerPreEnv])
      (by simp [sr2h2qerPreEnv])
    have hgetD := sr2h2qer_getD_eq cls _ hτl
    have hv : ν (cw.getD 1 0 + 1 + (1 + cw.getD 2 0) * er.getD 4 0) =
        (((cls.getD (er.getD 4 0) (0, [])).1 : ℕ) : ℤ) := by
      rw [hgetD]; exact Cl.hpop _ hτl
    have hCB : cw.getD 1 0 + 1 + (1 + cw.getD 2 0) * er.getD 4 0 < PB := by
      have h1 := Cl.hCPB
      have h2 : (1 + cw.getD 2 0) * (er.getD 4 0 + 1) ≤ (1 + cw.getD 2 0) * cls.length :=
        Nat.mul_le_mul_left _ hτl
      nlinarith
    have hro : sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0) =
        sr2h2qerRv (cw.getD 4 0) (sr2h2qerLv (cw.getD 3 0))
          (sr2h2qerEo cls (cw.getD 3 0) (er.getD 4 0)) := by
      unfold sr2h2qerRo; rw [if_pos hτl]
    have hrle := sr2h2qer_Ro_le cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0)
    have gcw := sr2h2qer_g_cw (D := D) R' t (by simp [sr2h2qerPreEnv]) (by simp [sr2h2qerPreEnv, sr2h2qerEo])
      (by simp [sr2h2qerPreEnv, sr2h2qerEo]) (by rw [hro]; simp [sr2h2qerPreEnv, sr2h2qerEo])
      (by simp [sr2h2qerPreEnv]) hCB hv (by rw [hgetD]; exact Cl.hpopW _ hτl) (by omega)
      (sr2h2qer_Tl_le _ _) h2 h3 h4
    have gcd := sr2h2qer_g_cand (D := D) R' hA hlo hhi hqW hqlW hH hh hhW hcand
    have hOm : sr2h2qerCwVal t cls cw er qlo qhi h0 =
        sr2h2qerCWV t (sr2h2qerTl (sr2h2qerLv (cw.getD 3 0)) (sr2h2qerEo cls (cw.getD 3 0) (er.getD 4 0)))
          (cls.getD (er.getD 4 0) (0, [])).1
          (sr2h2qerK2 (sr2h2qerLv (cw.getD 3 0)) (sr2h2qerEo cls (cw.getD 3 0) (er.getD 4 0)))
          (cw.getD 4 0) (sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) (er.getD 4 0)) *
          ((qhi - qlo) * h0) := by
      unfold sr2h2qerCwVal sr2h2qerCwT; rw [if_pos hτl]
    rw [hOm] at h1 ⊢
    exact (Sr2lnkrexG.mul gcw gcd h1).mono (by omega)
  have hb0 : ¬ er.getD 4 0 < cls.length →
      Sr2lnkrexG W S PB D ν (.c 0) [a0, a1, a2, CTX, p, er.getD 4 0, cls.length]
        (sr2h2qerCwVal t cls cw er qlo qhi h0) 10 := by
    intro hτl
    have : sr2h2qerCwVal t cls cw er qlo qhi h0 = 0 := by
      unfold sr2h2qerCwVal sr2h2qerCwT; rw [if_neg hτl]; simp
    rw [this]
    exact Sr2lnkrexG.c (by have := R.le (x := 0) (by omega); simpa using this)
  have := sr2h2qer_preR R Cl hwS hW hb hb0
  rw [ite_self] at this
  exact this.mono (by omega)

end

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
# Hub planner stage E: the strided fill procedure (`ModSr2Hub2PlanQCoreERFill`)

Prefix `sr2h2qer`. `sr2h2qerFillBody iE K`: for `i < n`, `M[OUT + K·i] := e(i)`, where `e` is the
expression procedure `iE` (`sr2lnkrexBody 5 2 …`) at the environment `[n, OUT, PB, CTX, i]`
(as `sr2lakrfxBody`, which is the case `K = 1`). The expression may read every cell below `PB`
outside `[OUT, OUT + K·n)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The strided fill procedure. Locals: `0 n, 1 OUT, 2 PB, 3 CTX, 4 i, 5 x`. -/
def sr2h2qerFillBody (iE K : ℕ) : Stmt :=
  Stmt.for 4 (v 0)
    (.call iE [v 0, v 1, v 2, v 3, v 4] 5 ;; .store (v 1 +' k K *' v 4) (v 5))

/-- Time of the strided fill. -/
def sr2h2qerFillT (n tE : ℕ) : ℕ := n * (tE + 140) + 10

/-- The memory after `j` rounds. -/
def sr2h2qerFM (μ : ℕ → ℤ) (OUT K : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℤ
  | 0 => μ
  | j + 1 => Function.update (sr2h2qerFM μ OUT K f j) (OUT + K * j) (f j : ℤ)

theorem sr2h2qer_FM_at (μ : ℕ → ℤ) (OUT K : ℕ) (f : ℕ → ℕ) (hK : 0 < K) :
    ∀ j i, i < j → sr2h2qerFM μ OUT K f j (OUT + K * i) = f i := by
  intro j
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    intro i hi
    simp only [sr2h2qerFM]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [Function.update_of_ne (by
        intro h'; have := Nat.eq_of_mul_eq_mul_left hK (by omega : K * i = K * j); omega)]
      exact ih i h
    · simp

theorem sr2h2qer_FM_out (μ : ℕ → ℤ) (OUT K : ℕ) (f : ℕ → ℕ) :
    ∀ j a, (∀ i < j, a ≠ OUT + K * i) → sr2h2qerFM μ OUT K f j a = μ a := by
  intro j
  induction j with
  | zero => intro a _; rfl
  | succ j ih =>
    intro a ha
    simp only [sr2h2qerFM]
    rw [Function.update_of_ne (ha j (by omega))]
    exact ih a fun i hi => ha i (by omega)

theorem sr2h2qer_stride_out {OUT K n a : ℕ} (hK : 0 < K) (ha : a < OUT ∨ OUT + K * n ≤ a) :
    ∀ i < n, a ≠ OUT + K * i := by
  intro i hi h
  have : K * i < K * n := Nat.mul_lt_mul_of_pos_left hi hK
  omega

set_option maxHeartbeats 4000000 in
/-- **The strided fill procedure meets** its contract. -/
theorem sr2h2qerFill_meets {lim : Limits} {P : Program} {p iE iDiv iPow iLog d D K : ℕ}
    {e : Sr2lnkrexE} (hp : P[p]? = some (sr2h2qerFillBody iE K))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {n OUT PB CTX tE : ℕ} {f : ℕ → ℕ} (hK : 0 < K)
    (hOP : OUT + K * n ≤ PB) (hD : 5 + sr2lnkrexDep e ≤ D) (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hKw : (K : ℤ) ≤ lim.word) (hCTX : (CTX : ℤ) ≤ lim.word)
    (hd : d + 1 < lim.depth)
    (hval : ∀ i < n, ∀ ν : ℕ → ℤ, Sr2lakrfxAg μ ν OUT (K * n) PB →
      Sr2lnkrexG lim.word lim.space PB D ν e (sr2lakrfxEnv n OUT PB CTX i) (f i) tE) :
    Meets lim P p d [(n : ℤ), (OUT : ℤ), (PB : ℤ), (CTX : ℤ)] μ (sr2h2qerFillT n tE)
      (fun _ μ' => (∀ i < n, μ' (OUT + K * i) = (f i : ℤ)) ∧
        ∀ a < PB, (∀ i < n, a ≠ OUT + K * i) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2h2qerFillBody sr2h2qerFillT
  have hn : n ≤ lim.space := by
    have := Nat.le_mul_of_pos_left n hK; omega
  refine Ends.for (fun j σ => ∃ (x : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [(n : ℤ), (OUT : ℤ), (PB : ℤ),
      (CTX : ℤ), (j : ℤ), x], μ'⟩ ∧ ∀ a < PB, μ' a = sr2h2qerFM μ OUT K f j a) n
      (tE + 125) ?start ?round ?done ?bound
    (by omega) (by simp only [Expr.cost]; nlinarith)
  case start =>
    refine ⟨0, μ, ?_, fun a _ => ?_⟩
    · simp only [State.mk.injEq, and_true]
      funext i
      simp only [frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp
    · rfl
  case bound =>
    rintro j σ - - ⟨x, μ', rfl, -⟩
    simp
  case done =>
    rintro σ - ⟨x, μ', rfl, hM⟩
    refine ⟨fun i hi => ?_, fun a ha ha' => ?_⟩
    · show μ' (OUT + K * i) = _
      have : K * i < K * n := Nat.mul_lt_mul_of_pos_left hi hK
      rw [hM _ (by omega), sr2h2qer_FM_at μ OUT K f hK n i hi]
    · show μ' a = _
      rw [hM _ ha, sr2h2qer_FM_out μ OUT K f n a ha']
  case round =>
    rintro j σ hj - ⟨x, μ', rfl, hM⟩
    have hag : Sr2lakrfxAg μ (sr2lnkrtEdIn PB [(n : ℤ), (OUT : ℤ), (PB : ℤ), (CTX : ℤ), (j : ℤ)] μ')
        OUT (K * n) PB := by
      intro a ha hout
      have e1 : sr2lnkrtEdIn PB [(n : ℤ), (OUT : ℤ), (PB : ℤ), (CTX : ℤ), (j : ℤ)] μ' a = μ' a := by
        unfold sr2lnkrtEdIn sr2lnkrtEdInN; rw [ite_eq_right_iff.mpr (by intro h; simp at h; omega)]
      rw [e1, hM a ha, sr2h2qer_FM_out μ OUT K f j a (fun i hi =>
        sr2h2qer_stride_out hK (by omega) i (by omega))]
    have hG := hval j hj _ hag
    have henv : ([(n : ℤ), (OUT : ℤ), (PB : ℤ), (CTX : ℤ), (j : ℤ)] : List ℤ).map Int.toNat =
        sr2lakrfxEnv n OUT PB CTX j := by
      simp [sr2lakrfxEnv]
    have hcall := sr2lnkrex_meets (lim := lim) (P := P) (dp := d + 1) (p := iE) (na := 5) (pb := 2)
      (PB := PB) (D := D) (e := e)
      (args := [(n : ℤ), (OUT : ℤ), (PB : ℤ), (CTX : ℤ), (j : ℤ)]) (μ := μ') hE hdiv hpow hlog rfl
      (by omega) (by simp) hD hsp hsw hd
      (by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> positivity)
      (by rw [henv]; exact hG.2.1)
    rw [henv, hG.1] at hcall
    have hT := hG.2.2
    refine (hcall.mono (T' := 10 * 5 + tE + 10) (by omega) (fun _ _ h => h)) |> fun hc => ?_
    light_call hc with r μ'' ⟨rfl, hm⟩
    have hfj : ((f j : ℕ) : ℤ) ≤ lim.word := hG.le
    have hKj : K * j < K * n := Nat.mul_lt_mul_of_pos_left hj hK
    have hKj' : K * j ≤ lim.space := by omega
    have hKjw : ((K * j : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hKj') hsw
    have hOw : ((OUT + K * j : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega :
      OUT + K * j ≤ lim.space)) hsw
    light_store (OUT + K * j) ((f j : ℕ) : ℤ) using hKjw, hOw
    refine ⟨by simp, ((f j : ℕ) : ℤ), Function.update μ'' (OUT + K * j) ((f j : ℕ) : ℤ), ?_, ?_⟩
    · simp only [State.mk.injEq, and_true]
      funext i
      simp only [frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp
    · intro a ha
      simp only [sr2h2qerFM, Function.update_apply]
      split_ifs with h
      · rfl
      · rw [hm a ha, hM a ha]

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
# Hub planner stage E: the summing procedure (`ModSr2Hub2PlanQCoreERDsum`)

Prefix `sr2h2qer`. `sr2h2qerSumBody`, args `[0 E, 1 T, 2 OUT]`: `M[OUT] := max 1 (Σ_{i<E} M[T + i])`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2h2qerSumBody : Stmt :=
  .store (v 2) (k 0) ;;
  Stmt.for 3 (v 0) (.store (v 2) (M (v 2) +' M (v 1 +' v 3))) ;;
  .ite (M (v 2) <' k 1) (.store (v 2) (k 1)) .skip

def sr2h2qerSumT (E : ℕ) : ℕ := 40 * E + 200

set_option maxHeartbeats 4000000 in
theorem sr2h2qerSum_meets {lim : Limits} {P : Program} {p d : ℕ} {μ : ℕ → ℤ} {E T OUT : ℕ}
    (x : ℕ → ℕ) (hp : P[p]? = some sr2h2qerSumBody) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hx : ∀ i < E, μ (T + i) = (x i : ℤ)) (hsp : T + E ≤ lim.space) (hO : OUT < lim.space)
    (hdisj : OUT < T ∨ T + E ≤ OUT) (hs : ((∑ i ∈ Finset.range E, x i : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(E : ℤ), (T : ℤ), (OUT : ℤ)] μ (sr2h2qerSumT E) fun _ μ' =>
      μ' OUT = ((max 1 (∑ i ∈ Finset.range E, x i) : ℕ) : ℤ) ∧ ∀ a, a ≠ OUT → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2h2qerSumBody sr2h2qerSumT
  let L0 : List ℤ := [(E : ℤ), (T : ℤ), (OUT : ℤ)]
  have hnw : (E : ℤ) ≤ lim.word := by omega
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hpart : ∀ j ≤ E, ((∑ i ∈ Finset.range j, x i : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    le_trans (by exact_mod_cast Finset.sum_le_sum_of_subset (Finset.range_mono hj)) hs
  light_store OUT (0 : ℤ) using L0
  let I : ℕ → (ℕ → ℤ) → Prop := fun j μ' =>
    μ' OUT = ((∑ i ∈ Finset.range j, x i : ℕ) : ℤ) ∧ ∀ a, a ≠ OUT → μ' a = μ a
  have hloop : Ends lim P d (Stmt.for 3 (v 0) (.store (v 2) (M (v 2) +' M (v 1 +' v 3))))
      ⟨frame L0, Function.update μ OUT 0⟩ (40 * E + 20) fun σ => σ.loc = frame (setLocal L0 3 E) ∧ I E σ.mem := by
    refine Ends.forFrame I E ⟨by simp, fun a ha => by simp [Function.update_of_ne ha]⟩ ?_
      (fun μ' h => ⟨rfl, h⟩) ?_ hnw (by light_time)
    · intro j μ' hj ⟨hi1, hi2⟩
      have e2 : μ' (T + j) = (x j : ℤ) := by
        rw [hi2 _ (by omega)]; exact hx j hj
      have hj1 := hpart (j + 1) hj
      have hsucc : ((∑ i ∈ Finset.range (j + 1), x i : ℕ) : ℤ) = ((∑ i ∈ Finset.range j, x i : ℕ) : ℤ) + (x j : ℤ) := by
        rw [Finset.sum_range_succ]; push_cast; ring
      have hj2 : (∑ i ∈ Finset.range j, (x i : ℤ)) + (x j : ℤ) ≤ lim.word := by
        have := hj1; rw [hsucc] at this; push_cast at this ⊢; exact this
      have hm0 : (0 : ℤ) ≤ ∑ i ∈ Finset.range j, (x i : ℤ) := Finset.sum_nonneg (fun i _ => by positivity)
      light_store OUT ((∑ i ∈ Finset.range (j + 1), x i : ℕ) : ℤ) using L0, hi1, e2, hsucc, hm0
      refine ⟨by simp [L0], by simp, fun a ha => ?_⟩
      dsimp only
      rw [Function.update_of_ne ha]; exact hi2 a ha
    · intro j μ' _ _; light_side [L0]
  refine Ends.next _ (hloop.mono le_rfl fun σ h => ?_) ?_
  · obtain ⟨σl, σm⟩ := σ
    obtain ⟨hl, h1, h2⟩ := h
    dsimp only at hl h1 h2
    subst hl
    light_if hlt hge : (((∑ i ∈ Finset.range E, x i : ℕ) : ℤ) < 1) using L0, h1
    · have h0 : ∑ i ∈ Finset.range E, x i = 0 := by omega
      light_store OUT (1 : ℤ) using L0
      refine ⟨?_, fun a ha => ?_⟩
      · simp [h0]
      · dsimp only; rw [Function.update_of_ne ha]; exact h2 a ha
    · light_skip
      refine ⟨?_, h2⟩
      show σm OUT = _
      rw [h1]
      have : 1 ≤ ∑ i ∈ Finset.range E, x i := by omega
      simp [max_eq_right this]
  · simp only [Expr.cost]; omega

end APSPResearch.Modular.SharedRows

end
end

module

public import Submission.M122
public meta import Submission.M3
public import Submission.M38
public import Submission.M50
public import Submission.M51
public import Submission.M56
public import Submission.M65
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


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
# Shared-Rows Outer Reduction: Top-Level APSP Reduction

Combines:
- `sr2oMain_solves` + `sr2oNeed_poly` (`ModSrOuterDriver`)
- `modCount_of_polyProd_done` + `modPolyProd_rate_done` (`CountRate`, `9/4` Uznański curve)
- `modTally_rate_done` (`TallyRate`, sorting tally)
- `modPrimes_window_done` (prime supply in `[g, 2Q]`)
- `SrModListSolved (799647887 / 2500000000) (14266149 / 5000000)` (unweighted modular listing hypothesis)
- `apsp_of_AERate` (`ModTop`)

to prove the top-level outer reduction theorem:
```lean
theorem sr2o_apsp_target_2853230_of_srModList
    (hList : SrModListSolved (799647887 / 2500000000) (14266149 / 5000000)) :
    EndStatement.APSP.SolvedInTime (14266149 / 5000000)
```
-/

namespace APSPResearch
namespace Modular

open Light Filter Finset

private theorem srSup_le_real {N : ℕ} {f : ℕ → ℕ} {B : ℝ} (h : ∀ i ≤ N, (f i : ℝ) ≤ B) :
    (((Finset.range (N + 1)).sup f : ℕ) : ℝ) ≤ B := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup (Finset.range (N + 1))
    ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ f
  rw [heq]
  exact h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

private theorem srNatLog2_le_real {m : ℕ} (hm : 1 ≤ m) :
    (Nat.log 2 m : ℝ) ≤ 2 * (Real.log (m : ℝ) + 1) := by
  have h2 : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
    have h1 := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow] at h1
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  nlinarith [(Nat.cast_nonneg (α := ℝ) (Nat.log 2 m)),
    Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast hm)]

private theorem srCountRate_done : CountRate :=
  modCount_of_polyProd_done
    (modPolyProd_rate_done _ (by intro s hs; simp at hs; subst hs; norm_num))

private theorem srEmodTime_le (V : ℕ) : emodTime V 1 ≤ 80 * (Nat.log 2 V + 2) + 80 := by
  unfold emodTime emodRounds
  have h1 : (V / 1).size ≤ Nat.log 2 V + 1 := by
    rw [Nat.div_one, Nat.size_le]
    exact Nat.lt_pow_succ_log_self (by norm_num) V
  omega

/-- Algebraic real-valued upper bound on `srFastPathT` in terms of its parameters. -/
private theorem srFastPathT_real_le
    {nn R psLen sLen sMax V tCnt tLst tTal : ℕ}
    (hnn : 1 ≤ nn) (hR : 1 ≤ R) (hps : 1 ≤ psLen) (hs : 1 ≤ sLen) (hsM : 1 ≤ sMax) :
    (srFastPathT nn R psLen sLen sMax V tCnt tLst tTal : ℝ) ≤
      1000000 * ((R : ℝ) ^ 2 * (sLen : ℝ) * (sMax : ℝ) * (psLen : ℝ) *
        ((Nat.log 2 V + 2 : ℕ) : ℝ) * (nn : ℝ)) +
      1000 * ((R : ℝ) * (psLen : ℝ) + (R : ℝ) ^ 2) * (tCnt : ℝ) +
      1000 * ((R : ℝ) ^ 2 * (sLen : ℝ) * (sMax : ℝ)) * (tLst : ℝ) +
      (tTal : ℝ) := by
  set LV := Nat.log 2 V + 2
  have hLV : 1 ≤ LV := by omega
  have he : emodTime V 1 ≤ 80 * LV + 80 := srEmodTime_le V
  have hMod : srModArrT nn V 1 ≤ 200 * (nn * LV) := by
    unfold srModArrT
    have h1 : emodTime V 1 + 40 ≤ 140 * LV := by omega
    calc nn * (emodTime V 1 + 40) + 30
        ≤ nn * (140 * LV) + 30 * (nn * LV) := by
          apply Nat.add_le_add (Nat.mul_le_mul_left nn h1)
          exact Nat.le_mul_of_pos_right 30 (Nat.mul_pos hnn hLV)
      _ ≤ 200 * (nn * LV) := by ring_nf; omega
  have hFill : srFillT nn ≤ 50 * nn := by unfold srFillT; omega
  have hMin : srMinUpdT nn ≤ 70 * nn := by unfold srMinUpdT; omega
  have hSub : srSubFlagT nn ≤ 70 * nn := by unfold srSubFlagT; omega
  have hCov : srCoverT nn ≤ 80 * nn := by unfold srCoverT; omega
  have hBest : srBestIdxT nn psLen ≤ 200 * (psLen * nn) := by
    unfold srBestIdxT srCountCovT
    have h1 : 50 * nn + 30 + 50 ≤ 130 * nn := by omega
    calc psLen * (50 * nn + 30 + 50) + 40
        ≤ psLen * (130 * nn) + 40 * (psLen * nn) := by
          apply Nat.add_le_add (Nat.mul_le_mul_left psLen h1)
          exact Nat.le_mul_of_pos_right 40 (Nat.mul_pos hps hnn)
      _ ≤ 200 * (psLen * nn) := by ring_nf; omega
  have hPhB : srFilterPhaseBT nn psLen R ≤ 500 * (R * psLen * nn) := by
    unfold srFilterPhaseBT
    have h1 : srBestIdxT nn psLen + srCoverT nn + 100 ≤ 400 * (psLen * nn) := by
      have : nn ≤ psLen * nn := Nat.le_mul_of_pos_left nn hps
      have : 1 ≤ psLen * nn := Nat.mul_pos hps hnn
      omega
    calc R * (srBestIdxT nn psLen + srCoverT nn + 100) + 50
        ≤ R * (400 * (psLen * nn)) + 50 * (R * psLen * nn) := by
          apply Nat.add_le_add (Nat.mul_le_mul_left R h1)
          exact Nat.le_mul_of_pos_right 50 (Nat.mul_pos (Nat.mul_pos hR hps) hnn)
      _ ≤ 500 * (R * psLen * nn) := by ring_nf; omega
  have hPhA : srFilterPhaseAT nn psLen V tCnt ≤ 1500 * (psLen * nn * LV) + psLen * tCnt := by
    unfold srFilterPhaseAT
    have h1 : 3 * srModArrT nn V 1 + tCnt + srMinUpdT nn + 200 ≤ 900 * (nn * LV) + tCnt := by
      have : nn ≤ nn * LV := Nat.le_mul_of_pos_right nn hLV
      have : 1 ≤ nn * LV := Nat.mul_pos hnn hLV
      omega
    have h2 : psLen * (3 * srModArrT nn V 1 + tCnt + srMinUpdT nn + 200) ≤
        900 * (psLen * nn * LV) + psLen * tCnt := by
      calc psLen * (3 * srModArrT nn V 1 + tCnt + srMinUpdT nn + 200)
          ≤ psLen * (900 * (nn * LV) + tCnt) := Nat.mul_le_mul_left psLen h1
        _ = 900 * (psLen * nn * LV) + psLen * tCnt := by ring
    have h3 : nn ≤ psLen * nn * LV :=
      (Nat.le_mul_of_pos_left nn hps).trans (Nat.le_mul_of_pos_right _ hLV)
    have h4 : 1 ≤ psLen * nn * LV := Nat.mul_pos (Nat.mul_pos hps hnn) hLV
    omega
  have hOneS : srListOneST nn V sMax tLst ≤ 1000 * (sMax * nn * LV) + 2 * (sMax * tLst) := by
    unfold srListOneST
    have h1 : 2 * srModArrT nn V 1 + 2 * tLst + 200 ≤ 600 * (nn * LV) + 2 * tLst := by
      have : 1 ≤ nn * LV := Nat.mul_pos hnn hLV
      omega
    have h2 : sMax * (2 * srModArrT nn V 1 + 2 * tLst + 200) ≤
        600 * (sMax * nn * LV) + 2 * (sMax * tLst) := by
      calc sMax * (2 * srModArrT nn V 1 + 2 * tLst + 200)
          ≤ sMax * (600 * (nn * LV) + 2 * tLst) := Nat.mul_le_mul_left sMax h1
        _ = 600 * (sMax * nn * LV) + 2 * (sMax * tLst) := by ring
    have h3 : 1 ≤ sMax * nn * LV := Nat.mul_pos (Nat.mul_pos hsM hnn) hLV
    omega
  have hCls : srListClassT nn V sLen sMax tCnt tLst ≤
      3000 * (sLen * sMax * nn * LV) + tCnt + 2 * (sLen * sMax * tLst) := by
    unfold srListClassT
    have h1 : 2 * srModArrT nn V 1 + srListOneST nn V sMax tLst + 200 ≤
        1600 * (sMax * nn * LV) + 2 * (sMax * tLst) := by
      have : nn * LV ≤ sMax * nn * LV := by
        have := Nat.le_mul_of_pos_left (nn * LV) hsM; linarith
      have : 1 ≤ sMax * nn * LV := Nat.mul_pos (Nat.mul_pos hsM hnn) hLV
      omega
    have h2 : sLen * (2 * srModArrT nn V 1 + srListOneST nn V sMax tLst + 200) ≤
        1600 * (sLen * sMax * nn * LV) + 2 * (sLen * sMax * tLst) := by
      calc sLen * (2 * srModArrT nn V 1 + srListOneST nn V sMax tLst + 200)
          ≤ sLen * (1600 * (sMax * nn * LV) + 2 * (sMax * tLst)) := Nat.mul_le_mul_left sLen h1
        _ = 1600 * (sLen * sMax * nn * LV) + 2 * (sLen * sMax * tLst) := by ring
    have h3 : nn * LV ≤ sLen * sMax * nn * LV := by
      have := Nat.le_mul_of_pos_left (nn * LV) (Nat.mul_pos hs hsM); linarith
    have h4 : nn ≤ sLen * sMax * nn * LV := (Nat.le_mul_of_pos_right nn hLV).trans h3
    have h5 : 1 ≤ sLen * sMax * nn * LV := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hs hsM) hnn) hLV
    omega
  have hInn : srPass2InnerT nn R V sLen sMax tCnt tLst ≤
      4000 * (R * sLen * sMax * nn * LV) + R * tCnt + 2 * (R * sLen * sMax * tLst) := by
    unfold srPass2InnerT
    have h1 : 40 * nn + 20 + srListClassT nn V sLen sMax tCnt tLst + 100 ≤
        3500 * (sLen * sMax * nn * LV) + tCnt + 2 * (sLen * sMax * tLst) := by
      have hnn_le : nn ≤ sLen * sMax * nn * LV := by
        have h := Nat.le_mul_of_pos_left (nn * LV) (Nat.mul_pos hs hsM)
        exact (Nat.le_mul_of_pos_right nn hLV).trans (h.trans_eq (by ring))
      have hpos : 1 ≤ sLen * sMax * nn * LV := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hs hsM) hnn) hLV
      linarith only [hCls, hnn_le, hpos]
    have h2 : R * (40 * nn + 20 + srListClassT nn V sLen sMax tCnt tLst + 100) ≤
        3500 * (R * sLen * sMax * nn * LV) + R * tCnt + 2 * (R * sLen * sMax * tLst) := by
      calc R * (40 * nn + 20 + srListClassT nn V sLen sMax tCnt tLst + 100)
          ≤ R * (3500 * (sLen * sMax * nn * LV) + tCnt + 2 * (sLen * sMax * tLst)) :=
            Nat.mul_le_mul_left R h1
        _ = 3500 * (R * sLen * sMax * nn * LV) + R * tCnt + 2 * (R * sLen * sMax * tLst) := by ring
    have h3 : 1 ≤ R * sLen * sMax * nn * LV :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hR hs) hsM) hnn) hLV
    linarith only [h2, h3]
  set M0 := R * sLen * sMax * psLen * nn * LV
  have hM0_pos : 1 ≤ M0 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hR hs) hsM) hps) hnn) hLV
  have hP2 : srPass2LoopT nn R psLen sLen sMax V tCnt tLst ≤
      10000 * (R * M0) + (R * psLen + R * R) * tCnt + 2 * (R * R * sLen * sMax * tLst) := by
    unfold srPass2LoopT
    have h_a : psLen * nn * LV ≤ M0 :=
      (Nat.le_mul_of_pos_left (psLen * nn * LV) (Nat.mul_pos (Nat.mul_pos hR hs) hsM)).trans_eq (by dsimp [M0]; ring)
    have h_b : R * psLen * nn ≤ M0 :=
      (Nat.le_mul_of_pos_right (R * psLen * nn) (Nat.mul_pos (Nat.mul_pos hs hsM) hLV)).trans_eq (by dsimp [M0]; ring)
    have h_c : R * sLen * sMax * nn * LV ≤ M0 :=
      (Nat.le_mul_of_pos_right (R * sLen * sMax * nn * LV) hps).trans_eq (by dsimp [M0]; ring)
    have h_d : nn ≤ M0 :=
      ((Nat.le_mul_of_pos_left nn hps).trans (Nat.le_mul_of_pos_right _ hLV)).trans h_a
    have h1 : srFillT nn + (40 * nn + 20) + srFilterPhaseAT nn psLen V tCnt + srFilterPhaseBT nn psLen R +
        srPass2InnerT nn R V sLen sMax tCnt tLst + 200 ≤
        7000 * M0 + (psLen + R) * tCnt + 2 * (R * sLen * sMax * tLst) := by
      have hpa : 1500 * (psLen * nn * LV) ≤ 1500 * M0 := Nat.mul_le_mul_left 1500 h_a
      have hpb : 500 * (R * psLen * nn) ≤ 500 * M0 := Nat.mul_le_mul_left 500 h_b
      have hpc : 4000 * (R * sLen * sMax * nn * LV) ≤ 4000 * M0 := Nat.mul_le_mul_left 4000 h_c
      have hpd : (psLen + R) * tCnt = psLen * tCnt + R * tCnt := by ring
      linarith only [hFill, hPhA, hPhB, hInn, hpa, hpb, hpc, hpd, h_d, hM0_pos]
    have h2 : R * (srFillT nn + (40 * nn + 20) + srFilterPhaseAT nn psLen V tCnt + srFilterPhaseBT nn psLen R +
        srPass2InnerT nn R V sLen sMax tCnt tLst + 200) ≤
        7000 * (R * M0) + (R * psLen + R * R) * tCnt + 2 * (R * R * sLen * sMax * tLst) := by
      calc _ ≤ R * (7000 * M0 + (psLen + R) * tCnt + 2 * (R * sLen * sMax * tLst)) :=
            Nat.mul_le_mul_left R h1
        _ = 7000 * (R * M0) + (R * psLen + R * R) * tCnt + 2 * (R * R * sLen * sMax * tLst) := by ring
    have h3 : 1 ≤ R * M0 := Nat.mul_pos hR hM0_pos
    linarith only [h2, h3]
  have hFP : srFastPathT nn R psLen sLen sMax V tCnt tLst tTal ≤
      20000 * (R * M0) + (2 * (R * psLen) + R * R) * tCnt + 2 * (R * R * sLen * sMax * tLst) + tTal := by
    unfold srFastPathT
    have hRM0_pos : 1 ≤ R * M0 := Nat.mul_pos hR hM0_pos
    have h_a : psLen * nn * LV ≤ R * M0 :=
      ((Nat.le_mul_of_pos_left (psLen * nn * LV) (Nat.mul_pos (Nat.mul_pos hR hs) hsM)).trans_eq (by dsimp [M0]; ring)).trans
        (Nat.le_mul_of_pos_left M0 hR)
    have h_b : R * psLen * nn ≤ R * M0 :=
      ((Nat.le_mul_of_pos_right (R * psLen * nn) (Nat.mul_pos (Nat.mul_pos hs hsM) hLV)).trans_eq (by dsimp [M0]; ring)).trans
        (Nat.le_mul_of_pos_left M0 hR)
    have h_d : nn ≤ R * M0 :=
      ((Nat.le_mul_of_pos_left nn hps).trans (Nat.le_mul_of_pos_right _ hLV)).trans h_a
    have h_t : psLen * tCnt ≤ R * psLen * tCnt :=
      (Nat.le_mul_of_pos_left (psLen * tCnt) hR).trans_eq (by ring)
    have hpa : 1500 * (psLen * nn * LV) ≤ 1500 * (R * M0) := Nat.mul_le_mul_left 1500 h_a
    have hpb : 500 * (R * psLen * nn) ≤ 500 * (R * M0) := Nat.mul_le_mul_left 500 h_b
    have hpt : (2 * (R * psLen) + R * R) * tCnt = R * psLen * tCnt + (R * psLen + R * R) * tCnt := by ring
    linarith only [hFill, hPhA, hPhB, hP2, hSub, hpa, hpb, h_d, h_t, hpt, hRM0_pos]
  have hFPR : (srFastPathT nn R psLen sLen sMax V tCnt tLst tTal : ℝ) ≤
      ((20000 * (R * M0) + (2 * (R * psLen) + R * R) * tCnt + 2 * (R * R * sLen * sMax * tLst) + tTal : ℕ) : ℝ) :=
    Nat.cast_le.2 hFP
  refine hFPR.trans ?_
  dsimp only [M0, LV]
  push_cast
  have h01 : (0 : ℝ) ≤ (R : ℝ) ^ 2 * (sLen : ℝ) * (sMax : ℝ) * (psLen : ℝ) *
      ((Nat.log 2 V : ℝ) + 2) * (nn : ℝ) := by positivity
  have h02 : (0 : ℝ) ≤ (R : ℝ) * (psLen : ℝ) * (tCnt : ℝ) := by positivity
  have h03 : (0 : ℝ) ≤ (R : ℝ) ^ 2 * (tCnt : ℝ) := by positivity
  have h04 : (0 : ℝ) ≤ (R : ℝ) ^ 2 * (sLen : ℝ) * (sMax : ℝ) * (tLst : ℝ) := by positivity
  have he1 : (20000 : ℝ) * ((R : ℝ) * ((R : ℝ) * (sLen : ℝ) * (sMax : ℝ) * (psLen : ℝ) * (nn : ℝ) * ((Nat.log 2 V : ℝ) + 2))) =
      20000 * ((R : ℝ) ^ 2 * (sLen : ℝ) * (sMax : ℝ) * (psLen : ℝ) * ((Nat.log 2 V : ℝ) + 2) * (nn : ℝ)) := by ring
  have he2 : (2 * ((R : ℝ) * (psLen : ℝ)) + (R : ℝ) * (R : ℝ)) * (tCnt : ℝ) =
      2 * ((R : ℝ) * (psLen : ℝ) * (tCnt : ℝ)) + (R : ℝ) ^ 2 * (tCnt : ℝ) := by ring
  have he2' : 1000 * ((R : ℝ) * (psLen : ℝ) + (R : ℝ) ^ 2) * (tCnt : ℝ) =
      1000 * ((R : ℝ) * (psLen : ℝ) * (tCnt : ℝ)) + 1000 * ((R : ℝ) ^ 2 * (tCnt : ℝ)) := by ring
  have he3 : (2 : ℝ) * ((R : ℝ) * (R : ℝ) * (sLen : ℝ) * (sMax : ℝ) * (tLst : ℝ)) =
      2 * ((R : ℝ) ^ 2 * (sLen : ℝ) * (sMax : ℝ) * (tLst : ℝ)) := by ring
  have he3' : 1000 * ((R : ℝ) ^ 2 * (sLen : ℝ) * (sMax : ℝ)) * (tLst : ℝ) =
      1000 * ((R : ℝ) ^ 2 * (sLen : ℝ) * (sMax : ℝ) * (tLst : ℝ)) := by ring
  linarith only [h01, h02, h03, h04, he1, he2, he2', he3, he3']

set_option maxHeartbeats 800000 in
set_option linreal false in
/-- Pointwise bound on `sr2oFastMainT C0 TC TL TT n U` for large `n` and `1 ≤ U ≤ n ^ deg`. -/
private theorem srFastMainT_point
    {C0 deg Kcap CT n U : ℕ} {TC TL TT : List ℕ → ℕ} {a ε CC CL A_QS A_Qp A_N A_tot : ℝ}
    (hε : 0 < ε) (hn16 : 16 ≤ n) (hU : 1 ≤ U) (hUdeg : U ≤ n ^ deg)
    (hA_QS_def : A_QS = 16 * ((C0 : ℝ) + 1) * (((deg + 4 : ℕ) : ℝ) + 3) * 4)
    (hA_Qp_def : A_Qp = 2 * A_QS)
    (hA_N_def : A_N = 16 * (2 * A_QS) * (4 * A_QS) * (6 * (Kcap : ℝ) + 1))
    (hA_tot_def : A_tot =
      1000000 * (16 * (2 * A_QS) * (2 * A_QS) * (2 * A_Qp) * (2 * (deg + 6 : ℝ))) +
      1000 * (4 * (2 * A_Qp) + 16) * (max CC 0 * (4 * A_Qp ^ 2) ^ (1 + min (ε / 8) 1)) +
      1000 * (16 * (2 * A_QS) * (2 * A_QS)) * max CL 0 +
      (CT : ℝ) * (A_N + 2) * (2 * (20 + (A_N + 2))) +
      1000000 * (deg + 10 : ℝ) + 100000)
    (hVal : ∀ H ≤ (deg + 4) * srB n,
      2 * (H + 2) * sr2oG C0 n H ≤ ((Finset.Ioc (sr2oG C0 n H) (2 * sr2oQp C0 n H)).filter Nat.Prime).card ∧
      H + 3 ≤ ((Finset.Ioc 0 (2 * srQS C0 n H)).filter Nat.Prime).card ∧
      2 * (2 * srQS C0 n H) * (2 * sr2oQp C0 n H) * (2 * sr2oQp C0 n H) ≤ sr2oQ n ∧
      sr2oQp C0 n H ≤ n ∧ srQS C0 n H ≤ n ∧
      (sr2oF2 C0 n H : ℝ) ≤ (Kcap : ℝ) * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * (Real.log (n : ℝ) + 1) ^ 8)
    (hnC : ∀ q : ℕ, 1 ≤ q → q ≤ n ^ 3 →
      (TC [n, q] : ℝ) ≤ CC * (n : ℝ) ^ ((9 : ℝ) / 4 + min (ε / 8) 1) * (q : ℝ) ^ (1 + min (ε / 8) 1))
    (hnL : ∀ q K : ℕ,
      (n : ℝ) ^ (sr2oP : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ 4 * (n : ℝ) ^ (sr2oP : ℝ) →
      (K : ℝ) ≤ (((6 * Kcap + 8 : ℕ) : ℝ) + 1) * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * (Real.log (n : ℝ) + 1) ^ (6 * Kcap + 8) →
      (TL [n, q, K] : ℝ) ≤ CL * (n : ℝ) ^ (a + min (ε / 8) 1))
    (hrT : ∀ N : ℕ, TT [n, N] ≤ CT * ((N + n * n + 1) * (Nat.log 2 (N + n * n) + 1)))
    (hKpow : A_tot * (Real.log (n : ℝ) + 1) ^ 30 ≤ (n : ℝ) ^ (ε / 2))
    (hLogBig : (A_N + 2) * (Real.log (n : ℝ) + 1) ^ 14 ≤ (n : ℝ) ^ (1 : ℝ)) :
    (sr2oMainFuel C0 TC TL TT n U : ℝ) ≤
      1 * (n : ℝ) ^ (max a (max (3 - (sr2oP : ℝ)) (9 / 4 + 3 * (sr2oP : ℝ) / 2)) + ε) := by
  set a' : ℝ := max a (max (3 - (sr2oP : ℝ)) (9 / 4 + 3 * (sr2oP : ℝ) / 2)) with ha'_def
  have ha_le : a ≤ a' := le_max_left _ _
  have h3p_le : 3 - (sr2oP : ℝ) ≤ a' := (le_max_left _ _).trans (le_max_right _ _)
  have hflt_le : 9 / 4 + 3 * (sr2oP : ℝ) / 2 ≤ a' := (le_max_right _ _).trans (le_max_right _ _)
  have hp_pos : (0 : ℝ) < (sr2oP : ℝ) := sr2oP_pos
  have hp_lt1 : (sr2oP : ℝ) < 1 := sr2oP_lt_one
  have h2p_le : 2 + (sr2oP : ℝ) / 2 ≤ a' := by linarith only [hflt_le, hp_pos]
  set ε' : ℝ := min (ε / 8) 1 with hε'_def
  have hε' : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le8 : ε' ≤ ε / 8 := min_le_left _ _
  set κH : ℕ := deg + 4 with hκH_def
  set κL : ℕ := 6 * Kcap + 8 with hκL_def
  set CC' : ℝ := max CC 0
  set CL' : ℝ := max CL 0
  have hA_QS_pos : 1 ≤ A_QS := by
    rw [hA_QS_def]; nlinarith only [(Nat.cast_nonneg (α := ℝ) C0), (Nat.cast_nonneg (α := ℝ) (deg + 4))]
  have hA_Qp_pos : 1 ≤ A_Qp := by rw [hA_Qp_def]; linarith only [hA_QS_pos]
  have hA_N_pos : 1 ≤ A_N := by
    rw [hA_N_def]
    have h1 : (1 : ℝ) ≤ 6 * (Kcap : ℝ) + 1 := by linarith only [(Nat.cast_nonneg (α := ℝ) Kcap)]
    calc (1 : ℝ) ≤ 16 * (2 * 1) * (4 * 1) * 1 := by norm_num
      _ ≤ 16 * (2 * A_QS) * (4 * A_QS) * (6 * (Kcap : ℝ) + 1) := by gcongr
  have hn1 : 1 ≤ n := by omega
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnR0 : (0 : ℝ) < (n : ℝ) := by linarith only [hnR1]
  set L : ℝ := Real.log (n : ℝ) + 1 with hL_def
  have hL1 : 1 ≤ L := by linarith only [Real.log_nonneg hnR1, hL_def]
  have hL0 : 0 < L := by linarith only [hL1]
  -- Bound H = sr2oH U ≤ κH * srB n
  have hH_le : sr2oH U ≤ κH * srB n := by
    have h4U : 4 * U + 4 ≤ n ^ (deg + 3) := by
      have h1 : 4 * U + 4 ≤ 8 * U := by omega
      have h2 : 8 * U ≤ 8 * n ^ deg := Nat.mul_le_mul_left 8 hUdeg
      have h3 : 8 ≤ n ^ 3 := by
        calc 8 ≤ 16 := by omega
          _ ≤ n := hn16
          _ = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ 3 := Nat.pow_le_pow_right hn1 (by omega)
      calc 4 * U + 4 ≤ 8 * n ^ deg := h1.trans h2
        _ ≤ n ^ 3 * n ^ deg := Nat.mul_le_mul_right _ h3
        _ = n ^ (deg + 3) := by rw [← pow_add, add_comm]
    have hlog1 : Nat.log 2 (4 * U + 4) ≤ Nat.log 2 (n ^ (deg + 3)) := Nat.log_mono_right h4U
    have hlog2 : Nat.log 2 (n ^ (deg + 3)) ≤ (deg + 3) * (Nat.log 2 n + 1) := by
      have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hpow : n ^ (deg + 3) < (2 ^ (Nat.log 2 n + 1)) ^ (deg + 3) :=
        Nat.pow_lt_pow_left hlt (by omega)
      rw [← pow_mul, mul_comm] at hpow
      have := Nat.log_lt_of_lt_pow (by positivity) hpow
      omega
    have hBpos : 1 ≤ srB n := srB_pos n
    unfold sr2oH srB
    dsimp only [κH]
    nlinarith only [hlog1, hlog2, Nat.zero_le (Nat.log 2 n)]
  -- Extract Sr2oValid and parameter bounds from hVal
  obtain ⟨hPs_card, hS_card, hmod_le, hQp_le, hQS_le, hF2_le⟩ := hVal (sr2oH U) hH_le
  have hValid : Sr2oValid C0 n (sr2oH U) := ⟨hQp_le, hQS_le, hmod_le, hPs_card, hS_card⟩
  -- Unfold sr2oMainFuel on the valid branch
  have hFuelEq : sr2oMainFuel C0 TC TL TT n U = sr2oFastMainT C0 TC TL TT n U := by
    unfold sr2oMainFuel; rw [if_pos hValid]
  rw [hFuelEq]
  -- Bound B, R, QS, Qp, sLen, psLen, V, tCnt, tLst, tTal
  have hB_le : (srB n : ℝ) ≤ 2 * L := by
    unfold srB
    have h2 : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (by positivity) h2
      rwa [Real.log_pow] at h1
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    push_cast
    nlinarith only [hlog, hlog2, hL_def, (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)), Real.log_nonneg hnR1]
  have hR_le : (srR n : ℝ) ≤ 4 * L := by unfold srR; push_cast; linarith
  have hH3_le : ((sr2oH U + 3 : ℕ) : ℝ) ≤ ((κH : ℝ) + 3) * (2 * L) := by
    have h1 : (sr2oH U : ℝ) ≤ (κH : ℝ) * (srB n : ℝ) := by exact_mod_cast hH_le
    push_cast
    nlinarith only [h1, hB_le, hL1, (Nat.cast_nonneg (α := ℝ) κH)]
  have hQS_leR : (srQS C0 n (sr2oH U) : ℝ) ≤ A_QS * L ^ 2 := by
    have h1 : (srQS C0 n (sr2oH U) : ℝ) =
        16 * ((C0 : ℝ) + 1) * ((sr2oH U + 3 : ℕ) : ℝ) * (srB n : ℝ) := by
      unfold srQS; push_cast; ring
    rw [h1]
    have h2 : 16 * ((C0 : ℝ) + 1) * ((sr2oH U + 3 : ℕ) : ℝ) * (srB n : ℝ) ≤
        16 * ((C0 : ℝ) + 1) * (((κH : ℝ) + 3) * (2 * L)) * (2 * L) := by
      gcongr
    refine h2.trans_eq ?_
    rw [hA_QS_def]; ring
  have hg_leR : (sr2oG C0 n (sr2oH U) : ℝ) ≤ 2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2) := by
    have hg1 : sr2oG C0 n (sr2oH U) ≤ 2 ^ (sr2oExpQ n / 2) := by
      unfold sr2oG
      have : 1 ≤ 2 ^ (sr2oExpQ n / 2) := Nat.one_le_pow _ _ (by norm_num)
      exact max_le this (Nat.div_le_self _ _)
    have hq_hi : (sr2oQ n : ℝ) ≤ 4 * (n : ℝ) ^ (sr2oP : ℝ) := (sr2oQ_bounds hn1).2
    have hsq : ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (sr2oP : ℝ) := by
      have h1 : (2 ^ (sr2oExpQ n / 2)) ^ 2 ≤ sr2oQ n := by
        unfold sr2oQ; rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact le_trans (by exact_mod_cast h1) hq_hi
    have hsq2 : (2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2)) ^ 2 = 4 * (n : ℝ) ^ (sr2oP : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR0.le]; norm_num
    have h2 : ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2) := by
      nlinarith only [hsq, hsq2, Real.rpow_nonneg hnR0.le ((sr2oP : ℝ) / 2),
        (Nat.cast_nonneg (α := ℝ) (2 ^ (sr2oExpQ n / 2)))]
    exact le_trans (by exact_mod_cast hg1) h2
  have hQp_leR : (sr2oQp C0 n (sr2oH U) : ℝ) ≤ A_Qp * L ^ 2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2) := by
    have h1 : (sr2oQp C0 n (sr2oH U) : ℝ) = (srQS C0 n (sr2oH U) : ℝ) * (sr2oG C0 n (sr2oH U) : ℝ) := by
      unfold sr2oQp srQS; push_cast; ring
    rw [h1]
    calc (srQS C0 n (sr2oH U) : ℝ) * (sr2oG C0 n (sr2oH U) : ℝ)
        ≤ (A_QS * L ^ 2) * (2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2)) := by gcongr
      _ = A_Qp * L ^ 2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2) := by rw [hA_Qp_def]; ring
  set sLen := ((Finset.Ioc 0 (2 * srQS C0 n (sr2oH U))).filter Nat.Prime).card
  set psLen := ((Finset.Ioc (sr2oG C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U))).filter Nat.Prime).card
  have hsLen_pos : 1 ≤ sLen := by omega
  have hpsLen_pos : 1 ≤ psLen := by
    have hg := sr2oG_pos C0 n (sr2oH U)
    exact (Nat.le_mul_of_pos_right 1 hg).trans
      ((Nat.mul_le_mul_right _ (show 1 ≤ 2 * (sr2oH U + 2) by omega)).trans hPs_card)
  have hsLen_le : sLen ≤ 2 * srQS C0 n (sr2oH U) := by
    calc sLen ≤ (Finset.Ioc 0 (2 * srQS C0 n (sr2oH U))).card := Finset.card_filter_le _ _
      _ = 2 * srQS C0 n (sr2oH U) := by simp
  have hpsLen_le : psLen ≤ 2 * sr2oQp C0 n (sr2oH U) := by
    calc psLen ≤ (Finset.Ioc (sr2oG C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U))).card := Finset.card_filter_le _ _
      _ ≤ 2 * sr2oQp C0 n (sr2oH U) := by simp
  have hsLen_leR : (sLen : ℝ) ≤ 2 * A_QS * L ^ 2 := by
    calc (sLen : ℝ) ≤ 2 * (srQS C0 n (sr2oH U) : ℝ) := by exact_mod_cast hsLen_le
      _ ≤ 2 * (A_QS * L ^ 2) := by gcongr
      _ = 2 * A_QS * L ^ 2 := by ring
  have hpsLen_leR : (psLen : ℝ) ≤ 2 * A_Qp * L ^ 2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2) := by
    calc (psLen : ℝ) ≤ 2 * (sr2oQp C0 n (sr2oH U) : ℝ) := by exact_mod_cast hpsLen_le
      _ ≤ 2 * (A_Qp * L ^ 2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2)) := by gcongr
      _ = 2 * A_Qp * L ^ 2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2) := by ring
  -- Bound V and Nat.log 2 V + 2
  set V := 8 * U + 16 + 2 * (2 * srQS C0 n (sr2oH U)) * (2 * sr2oQp C0 n (sr2oH U)) * (2 * sr2oQp C0 n (sr2oH U))
  have hV_le : V ≤ n ^ (deg + 5) := by
    have h1 : 8 * U + 16 ≤ 24 * n ^ deg := by
      have h1' : 1 ≤ n ^ deg := Nat.one_le_pow _ _ hn1; linarith only [hUdeg, h1']
    have h2 : 2 * (2 * srQS C0 n (sr2oH U)) * (2 * sr2oQp C0 n (sr2oH U)) * (2 * sr2oQp C0 n (sr2oH U)) ≤ 16 * n ^ 3 := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul hQS_le hQp_le) hQp_le
      calc 2 * (2 * srQS C0 n (sr2oH U)) * (2 * sr2oQp C0 n (sr2oH U)) * (2 * sr2oQp C0 n (sr2oH U))
          = 16 * (srQS C0 n (sr2oH U) * sr2oQp C0 n (sr2oH U) * sr2oQp C0 n (sr2oH U)) := by ring
        _ ≤ 16 * (n * n * n) := Nat.mul_le_mul_left 16 h
        _ = 16 * n ^ 3 := by ring
    have hnd : n ^ deg ≤ n ^ (deg + 3) := Nat.pow_le_pow_right hn1 (by omega)
    have hn3 : n ^ 3 ≤ n ^ (deg + 3) := Nat.pow_le_pow_right hn1 (by omega)
    have h40 : 40 ≤ n ^ 2 := by nlinarith only [hn16]
    calc V ≤ 24 * n ^ deg + 16 * n ^ 3 := by dsimp [V]; linarith only [h1, h2]
      _ ≤ 40 * n ^ (deg + 3) := by linarith only [hnd, hn3]
      _ ≤ n ^ 2 * n ^ (deg + 3) := Nat.mul_le_mul_right _ h40
      _ = n ^ (deg + 5) := by rw [← pow_add, add_comm]
  have hLogV_leR : ((Nat.log 2 V + 2 : ℕ) : ℝ) ≤ 2 * (deg + 6 : ℝ) * L := by
    have h1 : Nat.log 2 V ≤ Nat.log 2 (n ^ (deg + 5)) := Nat.log_mono_right hV_le
    have h2 : (Nat.log 2 (n ^ (deg + 5)) : ℝ) ≤ 2 * (Real.log ((n ^ (deg + 5) : ℕ) : ℝ) + 1) :=
      srNatLog2_le_real (Nat.one_le_pow _ _ hn1)
    have h3 : Real.log ((n ^ (deg + 5) : ℕ) : ℝ) = ((deg + 5 : ℕ) : ℝ) * Real.log (n : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR1
    have h1R : (Nat.log 2 V : ℝ) ≤ (Nat.log 2 (n ^ (deg + 5)) : ℝ) := Nat.cast_le.2 h1
    rw [h3] at h2
    push_cast at h2 ⊢
    nlinarith only [h1R, h2, hL1, hlog0, hL_def, (Nat.cast_nonneg (α := ℝ) deg)]
  -- Bound tCnt
  set tCnt := (Finset.range (4 * sr2oQp C0 n (sr2oH U) * sr2oQp C0 n (sr2oH U) + 1)).sup
    (fun M => if 1 ≤ M then TC [n, M] else 0)
  have htCnt_le : (tCnt : ℝ) ≤
      CC' * (4 * A_Qp ^ 2) ^ (1 + ε') * L ^ 8 * (n : ℝ) ^ ((9 : ℝ) / 4 + (sr2oP : ℝ) + 2 * ε') := by
    refine srSup_le_real fun M hM => ?_
    by_cases hM1 : 1 ≤ M
    · rw [if_pos hM1]
      have hM_n3 : M ≤ n ^ 3 := by
        have h1 : 4 * sr2oQp C0 n (sr2oH U) * sr2oQp C0 n (sr2oH U) ≤ 4 * n * n := by
          have := Nat.mul_le_mul hQp_le hQp_le; linarith only [this]
        have h2 : 4 * n * n ≤ n ^ 3 := by
          have : 4 ≤ n := by linarith only [hn16]
          calc 4 * n * n = 4 * (n * n) := by ring
            _ ≤ n * (n * n) := Nat.mul_le_mul_right _ this
            _ = n ^ 3 := by ring
        linarith only [hM, h1, h2]
      have hM_bound : (M : ℝ) ≤ (4 * A_Qp ^ 2) * L ^ 4 * (n : ℝ) ^ (sr2oP : ℝ) := by
        have h1 : (M : ℝ) ≤ 4 * (sr2oQp C0 n (sr2oH U) : ℝ) ^ 2 := by
          have hM' : (M : ℝ) ≤ (4 * sr2oQp C0 n (sr2oH U) * sr2oQp C0 n (sr2oH U) : ℕ) := Nat.cast_le.2 hM
          push_cast at hM'; nlinarith only [hM']
        have h2 : (sr2oQp C0 n (sr2oH U) : ℝ) ^ 2 ≤ (A_Qp * L ^ 2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hQp_leR 2
        have h3 : ((n : ℝ) ^ ((sr2oP : ℝ) / 2)) ^ 2 = (n : ℝ) ^ (sr2oP : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnR0.le]; congr 1; ring
        calc (M : ℝ) ≤ 4 * (sr2oQp C0 n (sr2oH U) : ℝ) ^ 2 := h1
          _ ≤ 4 * (A_Qp * L ^ 2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2)) ^ 2 := by gcongr
          _ = 4 * A_Qp ^ 2 * L ^ 4 * ((n : ℝ) ^ ((sr2oP : ℝ) / 2)) ^ 2 := by ring
          _ = (4 * A_Qp ^ 2) * L ^ 4 * (n : ℝ) ^ (sr2oP : ℝ) := by rw [h3]
      have hC := hnC M hM1 hM_n3
      have hMe : (M : ℝ) ^ (1 + ε') ≤
          (4 * A_Qp ^ 2) ^ (1 + ε') * L ^ 8 * (n : ℝ) ^ ((sr2oP : ℝ) + ε') := by
        have hM1p : (M : ℝ) ^ (1 + ε') ≤ ((4 * A_Qp ^ 2) * L ^ 4 * (n : ℝ) ^ (sr2oP : ℝ)) ^ (1 + ε') :=
          Real.rpow_le_rpow (Nat.cast_nonneg M) hM_bound (by positivity)
        have hmul1 : ((4 * A_Qp ^ 2) * L ^ 4 * (n : ℝ) ^ (sr2oP : ℝ)) ^ (1 + ε') =
            (4 * A_Qp ^ 2) ^ (1 + ε') * (L ^ 4) ^ (1 + ε') * ((n : ℝ) ^ (sr2oP : ℝ)) ^ (1 + ε') := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
        have hL4 : (L ^ 4) ^ (1 + ε') ≤ L ^ 8 := by
          rw [← Real.rpow_natCast L 4, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast L 8]
          exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num; linarith only [hε'_le1])
        have hnp : ((n : ℝ) ^ (sr2oP : ℝ)) ^ (1 + ε') ≤ (n : ℝ) ^ ((sr2oP : ℝ) + ε') := by
          rw [← Real.rpow_mul hnR0.le]
          exact Real.rpow_le_rpow_of_exponent_le hnR1 (by nlinarith only [hp_lt1, hε'])
        calc (M : ℝ) ^ (1 + ε')
            ≤ (4 * A_Qp ^ 2) ^ (1 + ε') * (L ^ 4) ^ (1 + ε') * ((n : ℝ) ^ (sr2oP : ℝ)) ^ (1 + ε') := by
                rw [← hmul1]; exact hM1p
          _ ≤ (4 * A_Qp ^ 2) ^ (1 + ε') * L ^ 8 * (n : ℝ) ^ ((sr2oP : ℝ) + ε') := by gcongr
      calc (TC [n, M] : ℝ) ≤ CC * (n : ℝ) ^ ((9 : ℝ) / 4 + ε') * (M : ℝ) ^ (1 + ε') := hC
        _ ≤ CC' * (n : ℝ) ^ ((9 : ℝ) / 4 + ε') * (M : ℝ) ^ (1 + ε') := by
            gcongr; exact le_max_left _ _
        _ ≤ CC' * (n : ℝ) ^ ((9 : ℝ) / 4 + ε') *
              ((4 * A_Qp ^ 2) ^ (1 + ε') * L ^ 8 * (n : ℝ) ^ ((sr2oP : ℝ) + ε')) := by gcongr
        _ = CC' * (4 * A_Qp ^ 2) ^ (1 + ε') * L ^ 8 *
              ((n : ℝ) ^ ((9 : ℝ) / 4 + ε') * (n : ℝ) ^ ((sr2oP : ℝ) + ε')) := by ring
        _ = CC' * (4 * A_Qp ^ 2) ^ (1 + ε') * L ^ 8 * (n : ℝ) ^ ((9 : ℝ) / 4 + (sr2oP : ℝ) + 2 * ε') := by
            rw [← Real.rpow_add hnR0]; ring_nf
    · rw [if_neg hM1]; simp only [Nat.cast_zero]; positivity
  -- Bound tLst
  set F2 := (2 * (n / sr2oG C0 n (sr2oH U) + 1)) / sr2oG C0 n (sr2oH U) + 1
  have hF2_le' : (F2 : ℝ) ≤ (Kcap : ℝ) * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * L ^ 8 := by
    have hle : F2 ≤ sr2oF2 C0 n (sr2oH U) := by unfold sr2oF2 sr2oF1; dsimp [F2]; omega
    exact le_trans (Nat.cast_le.2 hle) hF2_le
  set tLst := TL [n, sr2oQ n, 6 * F2]
  have htLst_le : (tLst : ℝ) ≤ CL' * (n : ℝ) ^ (a + ε') := by
    have hq_b := sr2oQ_bounds hn1
    have h6F2 : ((6 * F2 : ℕ) : ℝ) ≤ ((κL : ℝ) + 1) * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * L ^ κL := by
      have h1 : (F2 : ℝ) ≤ (Kcap : ℝ) * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * L ^ 8 := hF2_le'
      have h2 : L ^ 8 ≤ L ^ κL := pow_le_pow_right₀ hL1 (by dsimp [κL]; omega)
      have h3 : (6 * (Kcap : ℝ)) ≤ (κL : ℝ) + 1 := by dsimp [κL]; push_cast; linarith only []
      calc ((6 * F2 : ℕ) : ℝ) = 6 * (F2 : ℝ) := by push_cast; ring
        _ ≤ 6 * ((Kcap : ℝ) * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * L ^ 8) := by gcongr
        _ = (6 * (Kcap : ℝ)) * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * L ^ 8 := by ring
        _ ≤ ((κL : ℝ) + 1) * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * L ^ κL := by gcongr
    have hL := hnL (sr2oQ n) (6 * F2) hq_b.1 hq_b.2 h6F2
    exact hL.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  -- Bound Nmax and tTal
  set Nmax := srR n * (srR n * (sLen * (2 * (2 * srQS C0 n (sr2oH U)) * (n * n * (6 * F2)))))
  set tTal := (Finset.range (Nmax + 1)).sup (fun N => TT [n, N])
  have hNmax_leR : (Nmax : ℝ) ≤ A_N * L ^ 14 * (n : ℝ) ^ (3 - (sr2oP : ℝ)) := by
    have h6F2 : ((6 * F2 : ℕ) : ℝ) ≤ (6 * (Kcap : ℝ) + 1) * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * L ^ 8 := by
      have h1 : (0 : ℝ) ≤ (n : ℝ) ^ (1 - (sr2oP : ℝ)) * L ^ 8 := by positivity
      push_cast; nlinarith only [hF2_le', h1]
    have hnn_np : ((n * n : ℕ) : ℝ) * (n : ℝ) ^ (1 - (sr2oP : ℝ)) = (n : ℝ) ^ (3 - (sr2oP : ℝ)) := by
      have h2 : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; push_cast; ring
      rw [h2, ← Real.rpow_add hnR0]; congr 1; ring
    have hN1 : (Nmax : ℝ) = (srR n : ℝ) ^ 2 * (sLen : ℝ) * (4 * (srQS C0 n (sr2oH U) : ℝ)) *
        ((n * n : ℕ) : ℝ) * ((6 * F2 : ℕ) : ℝ) := by
      dsimp [Nmax]; push_cast; ring
    rw [hN1]
    calc (srR n : ℝ) ^ 2 * (sLen : ℝ) * (4 * (srQS C0 n (sr2oH U) : ℝ)) * ((n * n : ℕ) : ℝ) * ((6 * F2 : ℕ) : ℝ)
        ≤ (4 * L) ^ 2 * (2 * A_QS * L ^ 2) * (4 * (A_QS * L ^ 2)) * ((n * n : ℕ) : ℝ) *
            ((6 * (Kcap : ℝ) + 1) * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * L ^ 8) := by gcongr
      _ = A_N * L ^ 14 * (((n * n : ℕ) : ℝ) * (n : ℝ) ^ (1 - (sr2oP : ℝ))) := by rw [hA_N_def]; ring
      _ = A_N * L ^ 14 * (n : ℝ) ^ (3 - (sr2oP : ℝ)) := by rw [hnn_np]
  have htTal_le : (tTal : ℝ) ≤
      (CT : ℝ) * (A_N + 2) * (2 * (20 + (A_N + 2))) * L ^ 16 * (n : ℝ) ^ (3 - (sr2oP : ℝ)) := by
    refine srSup_le_real fun N hN => ?_
    have hT1 : (TT [n, N] : ℝ) ≤
        (CT : ℝ) * (((N + n * n + 1 : ℕ) : ℝ) * ((Nat.log 2 (N + n * n) + 1 : ℕ) : ℝ)) := by
      exact_mod_cast hrT N
    have hN_le : (N : ℝ) ≤ A_N * L ^ 14 * (n : ℝ) ^ (3 - (sr2oP : ℝ)) :=
      le_trans (Nat.cast_le.2 hN) hNmax_leR
    have hnn_le : ((n * n : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 - (sr2oP : ℝ)) := by
      have h2 : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; push_cast; ring
      rw [h2]; exact Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith only [hp_lt1])
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (3 - (sr2oP : ℝ)) :=
      Real.one_le_rpow hnR1 (by linarith only [hp_lt1])
    have hL14 : (1 : ℝ) ≤ L ^ 14 := one_le_pow₀ hL1
    have hNsum : ((N + n * n + 1 : ℕ) : ℝ) ≤ (A_N + 2) * L ^ 14 * (n : ℝ) ^ (3 - (sr2oP : ℝ)) := by
      push_cast
      have h1 : ((n : ℝ) * (n : ℝ)) ≤ L ^ 14 * (n : ℝ) ^ (3 - (sr2oP : ℝ)) := by
        calc (n : ℝ) * (n : ℝ) = ((n * n : ℕ) : ℝ) := by push_cast; ring
          _ ≤ 1 * (n : ℝ) ^ (3 - (sr2oP : ℝ)) := by linarith only [hnn_le]
          _ ≤ L ^ 14 * (n : ℝ) ^ (3 - (sr2oP : ℝ)) := by gcongr
      have h2 : (1 : ℝ) ≤ L ^ 14 * (n : ℝ) ^ (3 - (sr2oP : ℝ)) := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ L ^ 14 * (n : ℝ) ^ (3 - (sr2oP : ℝ)) := by gcongr
      linarith only [hN_le, h1, h2]
    have hNlog : ((Nat.log 2 (N + n * n) + 1 : ℕ) : ℝ) ≤ 2 * (20 + (A_N + 2)) * L := by
      have hNpos : 1 ≤ N + n * n := by nlinarith only [hn1, Nat.zero_le N]
      have h1 : (Nat.log 2 (N + n * n) : ℝ) ≤ 2 * (Real.log ((N + n * n : ℕ) : ℝ) + 1) :=
        srNatLog2_le_real hNpos
      have h2 : ((N + n * n : ℕ) : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
        have hA : (A_N + 2) * L ^ 14 ≤ (n : ℝ) ^ (1 : ℝ) := hLogBig
        rw [Real.rpow_one] at hA
        have h3 : ((N + n * n : ℕ) : ℝ) ≤ (A_N + 2) * L ^ 14 * (n : ℝ) ^ (3 - (sr2oP : ℝ)) := by
          have hle1 : ((N + n * n : ℕ) : ℝ) ≤ ((N + n * n + 1 : ℕ) : ℝ) := by push_cast; linarith only []
          exact hle1.trans hNsum
        have h4 : (n : ℝ) ^ (3 - (sr2oP : ℝ)) ≤ (n : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith only [hp_pos])
        calc ((N + n * n : ℕ) : ℝ) ≤ (A_N + 2) * L ^ 14 * (n : ℝ) ^ (3 - (sr2oP : ℝ)) := h3
          _ ≤ (n : ℝ) * (n : ℝ) ^ (3 : ℝ) := by gcongr
          _ = (n : ℝ) ^ (4 : ℕ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have h3 : Real.log ((N + n * n : ℕ) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
        have := Real.log_le_log (by exact_mod_cast hNpos) h2
        rwa [Real.log_pow] at this
      have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR1
      push_cast
      nlinarith only [h1, h3, hL1, hlog0, hL_def, hA_N_pos]
    calc (TT [n, N] : ℝ)
        ≤ (CT : ℝ) * (((N + n * n + 1 : ℕ) : ℝ) * ((Nat.log 2 (N + n * n) + 1 : ℕ) : ℝ)) := hT1
      _ ≤ (CT : ℝ) * (((A_N + 2) * L ^ 14 * (n : ℝ) ^ (3 - (sr2oP : ℝ))) *
            (2 * (20 + (A_N + 2)) * L)) := by gcongr
      _ ≤ (CT : ℝ) * (((A_N + 2) * L ^ 14 * (n : ℝ) ^ (3 - (sr2oP : ℝ))) *
            (2 * (20 + (A_N + 2)) * L ^ 2)) := by
          gcongr; nlinarith only [hL1]
      _ = (CT : ℝ) * (A_N + 2) * (2 * (20 + (A_N + 2))) * L ^ 16 * (n : ℝ) ^ (3 - (sr2oP : ℝ)) := by ring
  -- Combine all terms of sr2oFastMainT
  have hPowGe : ∀ e : ℝ, e ≤ a' + 2 * ε' → (n : ℝ) ^ e ≤ (n : ℝ) ^ (a' + 2 * ε') :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hnR1 he
  have hPowPos : (1 : ℝ) ≤ (n : ℝ) ^ (a' + 2 * ε') :=
    Real.one_le_rpow hnR1 (by linarith only [h2p_le, hp_pos, hε'])
  have hLpow : ∀ k ≤ 30, L ^ k ≤ L ^ 30 := fun k hk => pow_le_pow_right₀ hL1 hk
  have hFP_real := srFastPathT_real_le (nn := n * n) (R := srR n) (psLen := psLen) (sLen := sLen)
    (sMax := 2 * srQS C0 n (sr2oH U)) (V := V) (tCnt := tCnt) (tLst := tLst) (tTal := tTal)
    (Nat.mul_pos hn1 hn1) (by unfold srR; have := srB_pos n; omega) hpsLen_pos hsLen_pos
    (by
      have hqs : 1 ≤ srQS C0 n (sr2oH U) := by
        unfold srQS
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (srB_pos n)
      linarith only [hqs])
  -- Bound the 4 terms of srFastPathT_real_le
  have hT1 : 1000000 * ((srR n : ℝ) ^ 2 * (sLen : ℝ) * ((2 * srQS C0 n (sr2oH U) : ℕ) : ℝ) *
        (psLen : ℝ) * ((Nat.log 2 V + 2 : ℕ) : ℝ) * ((n * n : ℕ) : ℝ)) ≤
      (1000000 * (16 * (2 * A_QS) * (2 * A_QS) * (2 * A_Qp) * (2 * (deg + 6 : ℝ)))) *
        L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') := by
    have hnn_p : ((n * n : ℕ) : ℝ) * (n : ℝ) ^ ((sr2oP : ℝ) / 2) ≤ (n : ℝ) ^ (a' + 2 * ε') := by
      have h2 : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; push_cast; ring
      rw [h2, ← Real.rpow_add hnR0]
      exact hPowGe _ (by linarith only [h2p_le, hε'])
    have h2QS : ((2 * srQS C0 n (sr2oH U) : ℕ) : ℝ) ≤ 2 * A_QS * L ^ 2 := by
      push_cast; linarith only [hQS_leR]
    have hL9 : L ^ 9 ≤ L ^ 30 := hLpow 9 (by omega)
    calc 1000000 * ((srR n : ℝ) ^ 2 * (sLen : ℝ) * ((2 * srQS C0 n (sr2oH U) : ℕ) : ℝ) *
            (psLen : ℝ) * ((Nat.log 2 V + 2 : ℕ) : ℝ) * ((n * n : ℕ) : ℝ))
        ≤ 1000000 * ((4 * L) ^ 2 * (2 * A_QS * L ^ 2) * (2 * A_QS * L ^ 2) *
            (2 * A_Qp * L ^ 2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2)) * (2 * (deg + 6 : ℝ) * L) * ((n * n : ℕ) : ℝ)) := by
            gcongr
      _ = (1000000 * (16 * (2 * A_QS) * (2 * A_QS) * (2 * A_Qp) * (2 * (deg + 6 : ℝ)))) *
            L ^ 9 * (((n * n : ℕ) : ℝ) * (n : ℝ) ^ ((sr2oP : ℝ) / 2)) := by ring
      _ ≤ (1000000 * (16 * (2 * A_QS) * (2 * A_QS) * (2 * A_Qp) * (2 * (deg + 6 : ℝ)))) *
            L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') := by gcongr
  have hT2 : 1000 * ((srR n : ℝ) * (psLen : ℝ) + (srR n : ℝ) ^ 2) * (tCnt : ℝ) ≤
      (1000 * (4 * (2 * A_Qp) + 16) * (CC' * (4 * A_Qp ^ 2) ^ (1 + ε'))) *
        L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') := by
    have hnp0 : (1 : ℝ) ≤ (n : ℝ) ^ ((sr2oP : ℝ) / 2) := Real.one_le_rpow hnR1 (by positivity)
    have hRp : (srR n : ℝ) * (psLen : ℝ) + (srR n : ℝ) ^ 2 ≤
        (4 * (2 * A_Qp) + 16) * L ^ 3 * (n : ℝ) ^ ((sr2oP : ℝ) / 2) := by
      have h1 : (srR n : ℝ) * (psLen : ℝ) ≤ (4 * L) * (2 * A_Qp * L ^ 2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2)) := by gcongr
      have h2 : (srR n : ℝ) ^ 2 ≤ (4 * L) ^ 2 := by gcongr
      have h3 : (4 * L) ^ 2 ≤ 16 * L ^ 3 * (n : ℝ) ^ ((sr2oP : ℝ) / 2) := by
        have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by omega)
        calc (4 * L) ^ 2 = 16 * L ^ 2 * 1 := by ring
          _ ≤ 16 * L ^ 3 * (n : ℝ) ^ ((sr2oP : ℝ) / 2) := by gcongr
      linarith only [h1, h2, h3]
    have hnp_flt : (n : ℝ) ^ ((sr2oP : ℝ) / 2) * (n : ℝ) ^ ((9 : ℝ) / 4 + (sr2oP : ℝ) + 2 * ε') ≤
        (n : ℝ) ^ (a' + 2 * ε') := by
      rw [← Real.rpow_add hnR0]
      exact hPowGe _ (by linarith only [hflt_le])
    have hL11 : L ^ 11 ≤ L ^ 30 := hLpow 11 (by omega)
    calc 1000 * ((srR n : ℝ) * (psLen : ℝ) + (srR n : ℝ) ^ 2) * (tCnt : ℝ)
        ≤ 1000 * ((4 * (2 * A_Qp) + 16) * L ^ 3 * (n : ℝ) ^ ((sr2oP : ℝ) / 2)) *
            (CC' * (4 * A_Qp ^ 2) ^ (1 + ε') * L ^ 8 * (n : ℝ) ^ ((9 : ℝ) / 4 + (sr2oP : ℝ) + 2 * ε')) := by
            gcongr
      _ = (1000 * (4 * (2 * A_Qp) + 16) * (CC' * (4 * A_Qp ^ 2) ^ (1 + ε'))) *
            L ^ 11 * ((n : ℝ) ^ ((sr2oP : ℝ) / 2) * (n : ℝ) ^ ((9 : ℝ) / 4 + (sr2oP : ℝ) + 2 * ε')) := by ring
      _ ≤ (1000 * (4 * (2 * A_Qp) + 16) * (CC' * (4 * A_Qp ^ 2) ^ (1 + ε'))) *
            L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') := by gcongr
  have hT3 : 1000 * ((srR n : ℝ) ^ 2 * (sLen : ℝ) * ((2 * srQS C0 n (sr2oH U) : ℕ) : ℝ)) * (tLst : ℝ) ≤
      (1000 * (16 * (2 * A_QS) * (2 * A_QS)) * CL') * L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') := by
    have h2QS : ((2 * srQS C0 n (sr2oH U) : ℕ) : ℝ) ≤ 2 * A_QS * L ^ 2 := by push_cast; linarith only [hQS_leR]
    have hL6 : L ^ 6 ≤ L ^ 30 := hLpow 6 (by omega)
    have hna : (n : ℝ) ^ (a + ε') ≤ (n : ℝ) ^ (a' + 2 * ε') := hPowGe _ (by linarith only [ha_le, hε'])
    calc 1000 * ((srR n : ℝ) ^ 2 * (sLen : ℝ) * ((2 * srQS C0 n (sr2oH U) : ℕ) : ℝ)) * (tLst : ℝ)
        ≤ 1000 * ((4 * L) ^ 2 * (2 * A_QS * L ^ 2) * (2 * A_QS * L ^ 2)) * (CL' * (n : ℝ) ^ (a + ε')) := by
            gcongr
      _ = (1000 * (16 * (2 * A_QS) * (2 * A_QS)) * CL') * L ^ 6 * (n : ℝ) ^ (a + ε') := by ring
      _ ≤ (1000 * (16 * (2 * A_QS) * (2 * A_QS)) * CL') * L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') := by gcongr
  have hT4 : (tTal : ℝ) ≤
      ((CT : ℝ) * (A_N + 2) * (2 * (20 + (A_N + 2)))) * L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') := by
    have hL16 : L ^ 16 ≤ L ^ 30 := hLpow 16 (by omega)
    have hn3p : (n : ℝ) ^ (3 - (sr2oP : ℝ)) ≤ (n : ℝ) ^ (a' + 2 * ε') := hPowGe _ (by linarith only [h3p_le, hε'])
    calc (tTal : ℝ)
        ≤ (CT : ℝ) * (A_N + 2) * (2 * (20 + (A_N + 2))) * L ^ 16 * (n : ℝ) ^ (3 - (sr2oP : ℝ)) := htTal_le
      _ ≤ ((CT : ℝ) * (A_N + 2) * (2 * (20 + (A_N + 2)))) * L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') := by gcongr
  -- Bound the small setup/sieve/shift prefix terms of sr2oFastMainT
  set preNat : ℕ :=
    bitsTime (4 * U + 4) + (40 * srB n + 40) + (30 * srB n + 100) + (40 * srB n + 100) +
    (30 * srB n + 100) + (40 * srB n + 100) + (30 * (2 ^ (sr2oExpQ n / 2)) + 100) +
    (30 * n + 100) + (30 * (2 * (n / sr2oG C0 n (sr2oH U) + 1)) + 100) +
    sieveTime (max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U))) +
    3 * srScanLeT (max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U)) + 1) +
    shiftTime n + 5000
  have hPre : (preNat : ℝ) ≤
      (1000000 * (deg + 10 : ℝ) + 100000) * L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') := by
    have hm_le : max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U)) ≤ 2 * n :=
      max_le (Nat.mul_le_mul_left 2 hQS_le) (Nat.mul_le_mul_left 2 hQp_le)
    have hbits : bitsTime (4 * U + 4) ≤ 20 * (κH * srB n) + 20 := by
      unfold bitsTime; have : Nat.log 2 (4 * U + 4) + 1 = sr2oH U := rfl; linarith only [this, hH_le]
    have hhq : 2 ^ (sr2oExpQ n / 2) ≤ 2 * n := by
      have h1 : 2 ^ (sr2oExpQ n / 2) ≤ sr2oQ n := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)
      exact h1.trans (sr2oQ_le_two_n hn1)
    have hF1 : n / sr2oG C0 n (sr2oH U) + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.div_le_self _ _)
    have hsieve : sieveTime (max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U))) ≤ 30 * n * (srB n + 6) + 35 := by
      unfold sieveTime
      have hlogm : Nat.log 2 (max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U))) ≤ Nat.log 2 (2 * n) :=
        Nat.log_mono_right hm_le
      have hlog2n : Nat.log 2 (2 * n) ≤ srB n := by
        unfold srB
        have : 2 * n < 2 ^ (Nat.log 2 n + 2) := by
          have h : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
          rw [show Nat.log 2 n + 2 = (Nat.log 2 n + 1) + 1 by omega, pow_succ']
          exact Nat.mul_lt_mul_of_pos_left h (by norm_num : 0 < 2)
        have hlt := Nat.log_lt_of_lt_pow (by linarith only [hn1]) this
        linarith only [hlt]
      have h1 : 15 * max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U)) ≤ 30 * n := by linarith only [hm_le]
      have h2 := Nat.mul_le_mul h1 (show Nat.log 2 (max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U))) + 5 ≤ srB n + 6 by linarith only [hlogm, hlog2n])
      linarith only [h2]
    have hscan : 3 * srScanLeT (max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U)) + 1) ≤ 300 * n + 400 := by
      unfold srScanLeT; linarith only [hm_le]
    have hshift : shiftTime n ≤ 300 * (n * n) := by
      unfold shiftTime; nlinarith only [hn1]
    have hB_n : srB n ≤ n + 1 := Nat.succ_le_succ (Nat.log_le_self 2 n)
    have hPreNat : preNat ≤ (1000 * (κH + 10)) * (n * n) := by
      dsimp only [preNat]
      have hB_nn : srB n ≤ 2 * n := by linarith only [hB_n, hn1]
      have h1 : bitsTime (4 * U + 4) ≤ 40 * κH * n + 20 := by
        have := Nat.mul_le_mul_left κH hB_nn; linarith only [hbits, this]
      have h2 : sieveTime (max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U))) ≤ 30 * n * (2 * n + 6) + 35 := by
        have := Nat.mul_le_mul_left (30 * n) (show srB n + 6 ≤ 2 * n + 6 by linarith only [hB_nn])
        linarith only [hsieve, this]
      have hn_nn : n ≤ n * n := Nat.le_mul_of_pos_left n hn1
      have h16_nn : 16 ≤ n * n := by nlinarith only [hn16]
      have hκn : 40 * κH * n ≤ 40 * κH * (n * n) := Nat.mul_le_mul_left (40 * κH) hn_nn
      nlinarith only [h1, h2, hhq, hF1, hscan, hshift, hB_nn, hn_nn, h16_nn, hκn, hn16]
    have hPreR : (preNat : ℝ) ≤ ((1000 * (κH + 10) : ℕ) : ℝ) * ((n * n : ℕ) : ℝ) := by
      exact_mod_cast hPreNat
    have hnn_le : ((n * n : ℕ) : ℝ) ≤ (n : ℝ) ^ (a' + 2 * ε') := by
      have h2 : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; push_cast; ring
      rw [h2]; exact hPowGe _ (by linarith only [h2p_le, hp_pos, hε'])
    have hL30 : (1 : ℝ) ≤ L ^ 30 := one_le_pow₀ hL1
    have hK_le : ((1000 * (κH + 10) : ℕ) : ℝ) ≤ 1000000 * (deg + 10 : ℝ) + 100000 := by
      dsimp [κH]; push_cast; linarith only [(Nat.cast_nonneg (α := ℝ) deg)]
    calc (preNat : ℝ) ≤ ((1000 * (κH + 10) : ℕ) : ℝ) * ((n * n : ℕ) : ℝ) := hPreR
      _ ≤ (1000000 * (deg + 10 : ℝ) + 100000) * (1 * (n : ℝ) ^ (a' + 2 * ε')) := by
          rw [one_mul]; gcongr
      _ ≤ (1000000 * (deg + 10 : ℝ) + 100000) * (L ^ 30 * (n : ℝ) ^ (a' + 2 * ε')) := by gcongr
      _ = (1000000 * (deg + 10 : ℝ) + 100000) * L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') := by ring
  -- Final assembly
  have hMain : (sr2oFastMainT C0 TC TL TT n U : ℝ) ≤ A_tot * L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') := by
    have hEqNat : sr2oFastMainT C0 TC TL TT n U =
        preNat + srFastPathT (n * n) (srR n) psLen sLen (2 * srQS C0 n (sr2oH U)) V tCnt tLst tTal := by
      unfold sr2oFastMainT; dsimp only [preNat, psLen, sLen, V, tCnt, tLst, tTal, Nmax, F2]
      generalize srFastPathT (n * n) (srR n) _ _ _ _ _ _ _ = fp
      generalize bitsTime (4 * U + 4) = b1
      generalize sieveTime (max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U))) = b2
      generalize srScanLeT (max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U)) + 1) = b3
      generalize shiftTime n = b4
      clear * -; omega
    have hEq : (sr2oFastMainT C0 TC TL TT n U : ℝ) =
        (preNat : ℝ) + (srFastPathT (n * n) (srR n) psLen sLen (2 * srQS C0 n (sr2oH U)) V tCnt tLst tTal : ℝ) := by
      rw [hEqNat, Nat.cast_add]
    rw [hEq]
    have hsum : A_tot * L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') =
        (1000000 * (16 * (2 * A_QS) * (2 * A_QS) * (2 * A_Qp) * (2 * (deg + 6 : ℝ)))) * L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') +
        (1000 * (4 * (2 * A_Qp) + 16) * (CC' * (4 * A_Qp ^ 2) ^ (1 + ε'))) * L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') +
        (1000 * (16 * (2 * A_QS) * (2 * A_QS)) * CL') * L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') +
        ((CT : ℝ) * (A_N + 2) * (2 * (20 + (A_N + 2)))) * L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') +
        (1000000 * (deg + 10 : ℝ) + 100000) * L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') := by
      rw [hA_tot_def]; simp only [add_mul, add_assoc]
    linarith only [hFP_real, hT1, hT2, hT3, hT4, hPre, hsum]
  calc (sr2oFastMainT C0 TC TL TT n U : ℝ)
      ≤ A_tot * L ^ 30 * (n : ℝ) ^ (a' + 2 * ε') := hMain
    _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (a' + 2 * ε') :=
        mul_le_mul_of_nonneg_right hKpow (Real.rpow_nonneg hnR0.le _)
    _ = (n : ℝ) ^ (a' + (2 * ε' + ε / 2)) := by rw [← Real.rpow_add hnR0]; ring_nf
    _ ≤ 1 * (n : ℝ) ^ (a' + ε) := by
        rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith only [hε'_le8, hε])

/-- **Native all-edges Exact Triangle rate** from unweighted modular listing at `sr2oP`. -/
theorem sr2oMain_AERate {a : ℝ} (hList : SrModListRate sr2oP a) :
    AERate (max a (max (3 - (sr2oP : ℝ)) (9 / 4 + 3 * (sr2oP : ℝ) / 2))) := by
  obtain ⟨c, hc, hPr⟩ := modPrimes_window_done
  obtain ⟨C0, hC0_nat⟩ := exists_nat_ge (1 / c)
  have hC0 : (1 : ℝ) ≤ c * ((C0 : ℝ) + 1) := by
    have h1 : 1 / c ≤ (C0 : ℝ) := hC0_nat
    have h2 : 1 ≤ c * (C0 : ℝ) := by rwa [div_le_iff₀' hc] at h1
    linarith only [h2, hc]
  intro ε hε
  set ε' : ℝ := min (ε / 8) 1 with hε'_def
  have hε' : 0 < ε' := lt_min (by positivity) (by norm_num)
  obtain ⟨PC, eC, TC, needC, hsC, ⟨sC, kC, hbdC⟩, hrC⟩ := srCountRate_done ε' hε'
  obtain ⟨PL, eL, TL, needL, hsL, ⟨sL, kL, hbdL⟩, hrL⟩ := hList ε' hε'
  obtain ⟨PT, eT, TT, needT, hsT, ⟨sT, kT, hbdT⟩, CT, hrT⟩ := modTally_rate_done
  let Q1 := Program.behind PC PL
  let Q2 := Program.behind Q1 PT
  let ix : Sr2oIx := ⟨eC, eL + PC.length, eT + Q1.length, Q2.length⟩
  have hC1 : SolvesN countTask Q1 eC TC needC := hsC.append _
  have hC2 : SolvesN countTask Q2 ix.pCnt TC needC := hC1.append _
  have hL1 : SolvesN listTask Q1 (eL + PC.length) TL needL := SolvesN.behind hsL PC
  have hL2 : SolvesN listTask Q2 ix.pLst TL needL := hL1.append _
  have hT2 : SolvesN tallyTask Q2 ix.pTal TT needT := SolvesN.behind hsT Q1
  let s0 := sC + sL + sT
  let k0 := kC + kL + kT
  have hpoly_up : ∀ {need : List ℕ → Need} {s k : ℕ},
      (∀ ps, (need ps).word ≤ polyBound s k ps ∧ (need ps).cells ≤ polyBound s k ps ∧
        (need ps).depth ≤ polyBound s k ps) →
      s ≤ s0 → k ≤ k0 →
      ∀ ps, (need ps).word ≤ polyBound s0 k0 ps ∧ (need ps).cells ≤ polyBound s0 k0 ps ∧
        (need ps).depth ≤ polyBound s0 k0 ps := by
    intro need s k h hs hk ps
    have hm := polyBound_mono hs hk ps
    exact ⟨(h ps).1.trans hm, (h ps).2.1.trans hm, (h ps).2.2.trans hm⟩
  refine ⟨Q2 ++ sr2oProcs C0 ix, ix.pMain, sr2oMainFuel C0 TC TL TT, sr2oNeed C0 s0 k0,
    sr2oMain_solves rfl hC2 hL2 hT2
      (hpoly_up hbdC (by omega) (by omega))
      (hpoly_up hbdL (by omega) (by omega))
      (hpoly_up hbdT (by omega) (by omega)),
    sr2oNeed_poly C0 s0 k0, ?_⟩
  intro deg
  obtain ⟨Kcap, hValEv⟩ := sr2oParams_valid_eventually (C0 := C0) hc hPr hC0 (deg + 4)
  obtain ⟨CC, hCC⟩ := hrC 3
  obtain ⟨CL, hCL⟩ := hrL (6 * Kcap + 8)
  let κH : ℕ := deg + 4
  let A_QS : ℝ := 16 * ((C0 : ℝ) + 1) * ((κH : ℝ) + 3) * 4
  let A_Qp : ℝ := 2 * A_QS
  let A_N : ℝ := 16 * (2 * A_QS) * (4 * A_QS) * (6 * (Kcap : ℝ) + 1)
  let A_tot : ℝ :=
    1000000 * (16 * (2 * A_QS) * (2 * A_QS) * (2 * A_Qp) * (2 * (deg + 6 : ℝ))) +
    1000 * (4 * (2 * A_Qp) + 16) * (max CC 0 * (4 * A_Qp ^ 2) ^ (1 + ε')) +
    1000 * (16 * (2 * A_QS) * (2 * A_QS)) * max CL 0 +
    (CT : ℝ) * (A_N + 2) * (2 * (20 + (A_N + 2))) +
    1000000 * (deg + 10 : ℝ) + 100000
  have hK_poly := sr_eventually_log_pow_le 30 A_tot (r := ε / 2) (by positivity)
  have hLog_big := sr_eventually_log_pow_le 14 (A_N + 2) (r := 1) (by norm_num)
  refine ⟨1, ?_⟩
  filter_upwards [hValEv, hCC, hCL, hK_poly, hLog_big, eventually_ge_atTop 16] with
    n hVal hnC hnL hKpow hLogBig hn16
  intro U hU hUdeg
  exact srFastMainT_point hε hn16 hU hUdeg rfl rfl rfl rfl hVal hnC hnL (hrT n) hKpow hLogBig


end Modular
end APSPResearch

end
end

module

public import Submission.M119
public import Submission.M120
public import Submission.M13
public import Submission.M149
public import Submission.M173
public import Submission.M187
public import Submission.M193
public meta import Submission.M3
public import Submission.M345
public import Submission.M51
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Hub planner core, stage F: the address-free local-steps clause (`ModSr2Hub2PlanQCoreFLoc`)

Prefix `sr2h2qcf`. `Sr2hrb2Loc` is stated at an address record `Ad`, which stage F cannot build.
Here the same bound is proved for the geometric local steps `sr2h2qcfLocG` (equal to
`locSteps (pcRec p Ad pc)` for every `Ad`), without `Ad`. The proof is the one of
`sr2h2f_loc_done` with `sr2h2qcf_lhs` in place of `sr2h2ld_lhs`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The local steps of piece `pc` from the geometry alone. -/
def sr2h2qcfLocG {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc) : ℕ :=
  1000 * ((G.pcs pc).rows.length * (G.pcs pc).cols.length +
    (G.pcs pc).rows.length * (G.pcs pc).slab.length +
    (G.pcs pc).cols.length * (G.pcs pc).slab.length + G.pcEOut pc + G.pcLOut pc + G.pcNPre pc +
    2 ^ ((G.pcs pc).wRed + (G.pcs pc).s) + (G.pcs pc).rows.length + (G.pcs pc).slab.length +
    (G.pcs pc).cols.length + G.pcIw2 pc + G.pcSol2 pc + E.x.n + 1)

/-- **The address-free local-steps clause.** -/
def Sr2hrb2LocFree : Prop :=
  ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ k₀ N1 : ℕ, ∀ k, k₀ ≤ k → ∀ (N0 kThreshNum : ℕ)
    (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 →
    Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (S : Sr2hpySel E sr2hrdD.rg M)
      (orig : Fin S.nSub → Fin nPools),
      Sr2hrb2Ctx M E p S orig →
      (((S.geo2 orig S.Fr.ξ).nPc : ℝ) +
          ∑ pc, (sr2h2qcfLocG (S.geo2 orig S.Fr.ξ) pc : ℝ) +
          ∑ pc ∈ Finset.univ.filter
              (fun pc => ((S.geo2 orig S.Fr.ξ).pcs pc).tail = true),
            (1000 * ((((S.geo2 orig S.Fr.ξ).pcs pc).rows.length : ℝ) + 1) *
              (E.x.n + E.x.q + 1) : ℝ)) ≤
        ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ^ k *
          (E.x.n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)

/-- **One merged piece** (geometry form). -/
theorem sr2h2qcf_piece_gen {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools)
    (hq : E.x.q = 2 ^ E.w) (pc : Fin G.nPc)
    (bR PM : ℕ) (hR : (G.pcs pc).rows.length ≤ bR) (hJ : (G.pcs pc).cols.length ≤ bR)
    (hI : (G.pcs pc).slab.length ≤ E.x.n) (hJn : (G.pcs pc).cols.length ≤ E.x.n) (hbR1 : 1 ≤ bR)
    (hPM : G.pcNPre pc = PM) (hs : (G.pcs pc).s = 1) :
    (1 : ℝ) + (sr2h2qcfLocG G pc : ℝ) +
        (if (G.pcs pc).tail = true then
          (1000 * ((G.pcs pc).rows.length + 1) * (E.x.n + E.x.q + 1) : ℝ) else 0) ≤
      1000 * (13 * (bR : ℝ) * (E.x.n + E.x.q + 1) + 2 * (PM : ℝ) +
        ((G.pcIw2 pc + G.pcSol2 pc : ℕ) : ℝ)) := by
  have heO := sr2h2lp_eOut_le G pc
  have hlO := sr2h2lp_lOut_le G pc
  have hW : 2 ^ ((G.pcs pc).wRed + (G.pcs pc).s) ≤ 2 * E.x.q := by
    rw [hs, pow_succ, hq, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (G.pcs pc).hwRed)
  have hloc : ((sr2h2qcfLocG G pc : ℕ) : ℝ) = 1000 * (((G.pcs pc).rows.length : ℝ) *
      (G.pcs pc).cols.length + (G.pcs pc).rows.length * (G.pcs pc).slab.length +
      (G.pcs pc).cols.length * (G.pcs pc).slab.length + G.pcEOut pc + G.pcLOut pc + G.pcNPre pc +
      ((2 ^ ((G.pcs pc).wRed + (G.pcs pc).s) : ℕ) : ℝ) + (G.pcs pc).rows.length +
      (G.pcs pc).slab.length + (G.pcs pc).cols.length + G.pcIw2 pc + G.pcSol2 pc + E.x.n + 1) := by
    unfold sr2h2qcfLocG
    push_cast
    rfl
  rw [hloc]
  have hT : (if (G.pcs pc).tail = true then
      (1000 * ((G.pcs pc).rows.length + 1) * (E.x.n + E.x.q + 1) : ℝ) else 0) ≤
      1000 * (((G.pcs pc).rows.length : ℝ) + 1) * (E.x.n + E.x.q + 1) := by
    split_ifs
    · exact le_rfl
    · positivity
  have hPMr : ((G.pcNPre pc : ℕ) : ℝ) = (PM : ℝ) := by rw [hPM]
  have := sr2h2lp_arith (R := ((G.pcs pc).rows.length : ℝ)) (J := ((G.pcs pc).cols.length : ℝ))
    (I := ((G.pcs pc).slab.length : ℝ)) (n := (E.x.n : ℝ)) (q := (E.x.q : ℝ)) (bR := (bR : ℝ))
    (PM := (PM : ℝ)) (eO := (G.pcEOut pc : ℝ)) (lO := (G.pcLOut pc : ℝ)) (nP := (G.pcNPre pc : ℝ))
    (W := ((2 ^ ((G.pcs pc).wRed + (G.pcs pc).s) : ℕ) : ℝ))
    (Iw := (G.pcIw2 pc : ℝ)) (sl := (G.pcSol2 pc : ℝ))
    (by exact_mod_cast hR) (by exact_mod_cast hJ) (by exact_mod_cast hI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by exact_mod_cast hbR1) (by exact_mod_cast hJn)
    (by rw [← hPMr]; exact_mod_cast heO) (by exact_mod_cast hlO) hPMr
    (by exact_mod_cast hW) hT
  rw [Nat.cast_add]
  exact this


theorem sr2h2qcf_lay_eq {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) :
    ((G.nPc : ℝ) + ∑ pc, (sr2h2qcfLocG G pc : ℝ) +
        ∑ pc ∈ Finset.univ.filter (fun pc => (G.pcs pc).tail = true),
          (1000 * (((G.pcs pc).rows.length : ℝ) + 1) * (E.x.n + E.x.q + 1) : ℝ)) =
      ∑ pc : Fin G.nPc, ((1 : ℝ) + (sr2h2qcfLocG G pc : ℝ) +
        (if (G.pcs pc).tail = true then
          (1000 * (((G.pcs pc).rows.length : ℝ) + 1) * (E.x.n + E.x.q + 1) : ℝ) else 0)) :=
  sr2h2ld_sum_gen _ _ _

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)

set_option maxHeartbeats 1600000 in
/-- **One merged piece**: its count, local steps and tail probes. -/
theorem sr2h2qcf_piece (hq : E.x.q = 2 ^ E.w) {nPools : ℕ} (orig : Fin S.nSub → Fin nPools)
    (pc : Fin S.nPc2) :
    (1 : ℝ) + (sr2h2qcfLocG (S.geo2 orig S.Fr.ξ) pc : ℝ) +
        (if ((S.geo2 orig S.Fr.ξ).pcs pc).tail = true then
          (1000 * (((S.geo2 orig S.Fr.ξ).pcs pc).rows.length + 1) * (E.x.n + E.x.q + 1) : ℝ)
        else 0) ≤
      1000 * (13 * (sr2hpcBR (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) : ℝ) *
          (E.x.n + E.x.q + 1) +
        2 * (sr2h2lkPM E S.sub S.Fr S.dat.lab (S.keys2.get pc).1.val
          (S.keys2.get pc).2.2.1 (S.keys2.get pc).2.2.2 : ℝ) +
        (((S.geo2 orig S.Fr.ξ).pcIw2 pc + (S.geo2 orig S.Fr.ξ).pcSol2 pc : ℕ) : ℝ)) := by
  have hJn : ((S.geo2 orig S.Fr.ξ).pcs pc).cols.length ≤ E.x.n := by
    have hnd : ((S.geo2 orig S.Fr.ξ).pcs pc).cols.Nodup :=
      sr2hpc_ch_nodup (sr2hpc_cols_nodup E S.sub S.Fr S.dat.lab _) _ _
    have := hnd.length_le_card
    simpa using this
  have hbR1 : 1 ≤ sr2hpcBR (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) := by
    unfold sr2hpcBR srExpSizeExact; exact Nat.one_le_two_pow
  exact sr2h2qcf_piece_gen (S.geo2 orig S.Fr.ξ) hq pc _ _ (S.sr2h2lp_R_le orig S.Fr.ξ pc)
    (S.sr2h2lp_J_le orig S.Fr.ξ pc) (S.sr2h2lp_I_le orig S.Fr.ξ pc) hJn hbR1
    (S.sr2h2lp_nPre_PM orig S.Fr.ξ pc) rfl

set_option maxHeartbeats 1600000 in
/-- The local-steps sum as a sum of per-piece terms. -/
theorem sr2h2qcf_lhs (hq : E.x.q = 2 ^ E.w) {nPools : ℕ}
    (orig : Fin S.nSub → Fin nPools) :
    (((S.geo2 orig S.Fr.ξ).nPc : ℝ) +
        ∑ pc, (sr2h2qcfLocG (S.geo2 orig S.Fr.ξ) pc : ℝ) +
        ∑ pc ∈ Finset.univ.filter
            (fun pc => ((S.geo2 orig S.Fr.ξ).pcs pc).tail = true),
          (1000 * ((((S.geo2 orig S.Fr.ξ).pcs pc).rows.length : ℝ) + 1) *
            (E.x.n + E.x.q + 1) : ℝ)) ≤
      1000 * (13 * ((E.x.n : ℝ) + E.x.q + 1) *
          ∑ pc : Fin S.nPc2, (sr2hpcBR (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) : ℝ) +
        2 * ∑ pc : Fin S.nPc2, (S.sr2h2lsPM pc : ℝ) + S.test2 orig S.Fr.ξ 2) := by
  rw [sr2h2qcf_lay_eq (S.geo2 orig S.Fr.ξ), S.sr2h2ld_test2_two]
  exact sr2h2ld_sum_le (n := S.nPc2) _ _ _ _ _ (fun pc => S.sr2h2qcf_piece hq orig pc)

end Sr2hpySel

set_option maxHeartbeats 3200000 in
theorem sr2h2qcf_loc_free : Sr2hrb2LocFree := by
  intro M hM
  refine ⟨1, 2 ^ (2 ^ (55 + 3 * M)), ?_⟩
  intro k hk N0 kThreshNum planNeed E hN1 hN0 hOk nPools p S orig hC
  have hnN : 2 ^ (2 ^ (55 + 3 * M)) ≤ E.x.n := le_trans hN1 hOk.hN0
  have hn0 : E.x.n ≠ 0 := by
    have : 0 < 2 ^ (2 ^ (55 + 3 * M)) := by positivity
    omega
  have hn1 : 1 ≤ E.x.n := Nat.one_le_iff_ne_zero.2 hn0
  have hlgB : 2 ^ (55 + 3 * M) ≤ Nat.log2 E.x.n := (Nat.le_log2 hn0).2 hnN
  have h31 : 55 ≤ 2 ^ (55 + 3 * M) :=
    le_trans (by norm_num) (Nat.lt_two_pow_self (n := 55 + 3 * M)).le
  have hL1 : 1 ≤ sr2h2msL E.x.n := by
    show 1 ≤ Nat.log2 E.x.n * 199401 / 200000
    exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  have hS : S.OK orig := hC.1
  have hph : Sr2h2sPhase S orig := hC.2.1
  have hT : Sr2hrdTB M E S.sub S.srk S.φ := hC.2.2.2
  have h_lhs := S.sr2h2qcf_lhs hOk.hq orig
  have h_bR := S.sr2h2ls_bR hS hT hM hL1
  have h_PM := S.sr2h2ls_PM hS hT hM
  have h_t2 := S.sr2h2ld_test hOk.hwinLo hOk.hq hph
  have hc0 := S.sr2h2ld_cnt hC hM hL1 0 hn1
  have hc1 := S.sr2h2ld_cnt hC hM hL1 1 hn1
  obtain ⟨Bq0, hsec0, hBq0⟩ := sr2h2mf_Bq hM E.x.n 0 (by norm_num)
  obtain ⟨Bq1, hsec1, hBq1⟩ := sr2h2mf_Bq hM E.x.n 1 (by norm_num)
  have hBq00 : (0 : ℝ) ≤ (Bq0 : ℝ) := by
    refine le_trans (Finset.sum_nonneg fun c _ => ?_) (hsec0 0 0)
    split_ifs
    · exact sr2lateSec_nonneg _ c
    · exact le_rfl
  have hBq10 : (0 : ℝ) ≤ (Bq1 : ℝ) := by
    refine le_trans (Finset.sum_nonneg fun c _ => ?_) (hsec1 0 0)
    split_ifs
    · exact sr2lateSec_nonneg _ c
    · exact le_rfl
  have hCl0 : ((sr2hrdCls M E S.sub 0 S.φ : ℚ) : ℝ) ≤
      28 * (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) * (Bq0 : ℝ) := by
    have h := S.sr2h2ld_T7 hT 0 Bq0 hsec0
    exact le_of_le_of_eq h (by ring)
  have hCl1 : ((sr2hrdCls M E S.sub 1 S.φ : ℚ) : ℝ) ≤
      28 * (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) * (Bq1 : ℝ) := by
    have h := S.sr2h2ld_T7 hT 1 Bq1 hsec1
    exact le_of_le_of_eq h (by ring)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := S.sr2h2ld_root hS hM hOk.hwinLo hOk.hwinHi
  set lg := Nat.log2 E.x.n
  set K := (2 : ℝ) ^ (M : ℝ)
  set b := ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)
  set Nb := (E.x.n : ℝ) ^ b
  have hb0 : 0 ≤ b := by simp only [b]; norm_num [srPrimaryBill2, sr2hb2Delta]
  have h2n : (2 : ℝ) ^ (lg : ℝ) ≤ (E.x.n : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.log2_self_le hn0
  have hPb : ∀ r : ℝ, r ≤ b → sr2h2lnP lg r ≤ Nb := fun r hr =>
    (sr2h2ln_P_mono lg hr).trans (sr2h2ln_P_le lg h2n hb0)
  have hgl := (Rat.cast_le (K := ℝ)).2 sr2h2ld_gain_lo
  push_cast at hgl
  have hg1 := Sr2hpySel.sr2h2ld_g 1
  obtain ⟨x1, x2, x3, x4⟩ := sr2h2ld_exps (g0 := ((sr2h2mfG 0 : ℚ) : ℝ))
    (g1 := ((sr2h2mfG 1 : ℚ) : ℝ)) hgl hg1.1
  have hK1 : (1 : ℝ) ≤ K := sr2h2mu_one_le (Nat.cast_nonneg _)
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hlS0 : (0 : ℝ) ≤ ((sr2hrdLay M E.x.n).labS : ℝ) := Nat.cast_nonneg _
  have hlT0 : (0 : ℝ) ≤ ((sr2hrdLay M E.x.n).labT : ℝ) := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub : ℝ) :=
    Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n : ℝ) := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ) := Nat.cast_nonneg _
  have hμ0 : (0 : ℝ) ≤ ((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ (E.x.n : ℝ) + E.x.q + 1 := by positivity
  have hnq0 : (0 : ℝ) ≤ (E.x.n : ℝ) / E.x.q := by positivity
  have hNb0 : 0 ≤ Nb := by simp only [Nb]; positivity
  have hK3 : (0 : ℝ) ≤ K ^ 3 := by positivity
  have hnu := sr2h2md2_nu
  have ha := sr2h2ln_an r1 r2 r3 r4 r5 r6 hlS0 hlT0 hJ0 hR0 hD0 hQ0
  have ha' : ((E.x.n : ℝ) + E.x.q + 1) *
      (sr2h2lcAn E.x.n (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
          (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) *
        (2 * (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) *
          (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ))) ≤ 158384 * K ^ 3 * Nb := by
    refine le_trans (le_of_eq ?_) (ha.trans (mul_le_mul_of_nonneg_left (hPb _ x1)
      (mul_nonneg (by norm_num) hK3)))
    unfold sr2h2lcAn; rw [hnu]; push_cast; ring
  have hbt : ∀ (mm : Fin 2) (Bq : ℚ), (Bq : ℝ) ≤ 3 * (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * ((lg : ℝ) + M)) *
        (2 : ℝ) ^ (-((1 - 1 / 10 ^ 92 : ℝ) * ((sr2h2mfG mm.val : ℚ) : ℝ) * (lg : ℝ))) →
      0 ≤ (Bq : ℝ) →
      (2 + (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) -
        199401 / 200000 * (1 - ((sr2h2msU mm.val : ℚ) : ℝ)) * (79 / 250) +
        (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * ((sr2h2mfG mm.val : ℚ) : ℝ)) + 1 / 10 ^ 7 : ℝ) ≤ b →
      ((E.x.n : ℝ) + E.x.q + 1) *
          sr2h2lcAt E.x.n (sr2h2msU mm.val)
            (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
            (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) *
        (28 * (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) * (Bq : ℝ)) ≤
        3319680 * K ^ 3 * Nb := by
    intro mm Bq hBq hBq0 hx
    have hu0 : (0 : ℝ) ≤ ((sr2h2msU mm.val : ℚ) : ℝ) := by exact_mod_cast sr2h2ms_U_nonneg _
    have hu1 : ((sr2h2msU mm.val : ℚ) : ℝ) ≤ 1 := by exact_mod_cast Sr2hpySel.sr2h2lc_U_le _
    have hLm : ((sr2h2msL E.x.n : ℕ) : ℝ) ≤ (lg : ℝ) := by
      have : sr2h2msL E.x.n ≤ lg := by
        show Nat.log2 E.x.n * 199401 / 200000 ≤ lg
        exact Nat.div_le_of_le_mul (by omega)
      exact_mod_cast this
    have h := sr2h2ln_at (g := ((sr2h2mfG mm.val : ℚ) : ℝ)) hu0 hu1 (Nat.cast_nonneg _) hLm r9 r1 r2 r5 hBq hlS0 hlT0 hJ0
      hR0 hQ0 hBq0
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left (hPb _ hx)
      (mul_nonneg (by norm_num) hK3)))
    unfold sr2h2lcAt; push_cast; ring
  have hb0' := hbt 0 Bq0 hBq0 hBq00 x3
  have hb1' := hbt 1 Bq1 hBq1 hBq10 x4
  have hc := sr2h2ln_mu r4 r5 r6 r7 hμ0 hD0 hQ0
  have hc' : ((E.x.n : ℝ) + E.x.q + 1) *
      (8 * ((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) : ℕ) : ℝ) *
        (sr2h2lmD (sr2hrdLay M E.x.n) : ℝ) /
          (2 : ℝ) ^ ((sr2h2msL E.x.n : ℝ) * ((1 - srNu2 : ℚ) : ℝ))) ≤ 1216 * K * Nb := by
    rw [hnu]
    exact hc.trans (mul_le_mul_of_nonneg_left (hPb _ x1) (mul_nonneg (by norm_num) hK0))
  have hd := sr2h2ln_iw r4 r7 r8 hμ0 hD0 hnq0
  have hd' := hd.trans (mul_le_mul_of_nonneg_left (hPb _ x2) (mul_nonneg (by norm_num) hK0))
  have hfin := sr2h2ld_fin h_lhs h_bR (by linarith) h_t2 hc0 hc1 hCl0 hCl1 ha' hb0' hb1' hc' hd'
    le_rfl hQ0 (sr2h2lc_At_nonneg _ _ _ _) (sr2h2lc_At_nonneg _ _ _ _) hnq0
    (mul_nonneg hμ0 hD0) hK1 hNb0
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ hNb0)
  have h1 : (2 : ℝ) ^ 55 * K ^ 3 = ((2 ^ (55 + 3 * M) : ℕ) : ℝ) := by
    simp only [K]; rw [Real.rpow_natCast]; push_cast; ring
  have h2 : ((2 ^ (55 + 3 * M) : ℕ) : ℝ) ≤ ((lg + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ^ (55 + 3 * M) ≤ lg + 1)
  have h3 : ((lg + 1 : ℕ) : ℝ) ≤ ((lg + 1 : ℕ) : ℝ) ^ k := by
    have : (1 : ℝ) ≤ ((lg + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ lg + 1)
    calc ((lg + 1 : ℕ) : ℝ) = ((lg + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ this hk
  rw [h1]; exact h2.trans h3

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage F: the materializer time (`ModSr2Hub2PlanQCoreFTime`)

Prefix `sr2h2qcf`. Proves `sr2h2qcf_time` from the address-free local-steps clause
(`sr2h2qcf_loc_free`): per piece `sr2h2qcfT ≤ 500·(log₂ n + 1)·sr2h2qcfLocG`, summed, then
`n^{bill+δ} ≤ n^r ≤ 2^{r+1} · srExpSizeExact n r` at `r = srCeilExp2Q`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- `log₂` of the incidence count: at most `2·log₂ n + 2`. -/
theorem sr2h2qcf_log_le {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n * (2 * n)) :
    Nat.log 2 m ≤ 2 * Nat.log2 n + 2 := by
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : n * (2 * n) < 2 ^ (2 * Nat.log2 n + 3) := by
    have h3 : n * n < 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) := Nat.mul_self_lt_mul_self h1
    have h4 : (2 : ℕ) ^ (2 * Nat.log2 n + 3) = 2 * (2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1)) := by
      rw [← pow_add, ← pow_succ']; congr 1; ring
    rw [h4]; nlinarith
  have h5 : n * (2 * n) ≠ 0 := by positivity
  calc Nat.log 2 m ≤ Nat.log 2 (n * (2 * n)) := Nat.log_mono_right hm
    _ ≤ 2 * Nat.log2 n + 2 := by
      have := Nat.log_lt_of_lt_pow h5 h2
      omega

/-- The arithmetic of one piece. -/
theorem sr2h2qcf_arith (nI P R J I n lg Lo : ℕ) (hI : nI ≤ P) (hlog : Nat.log 2 nI ≤ 2 * lg + 2)
    (hLo : 1000 * (R * J + R * I + J * I + P + R + J + I + n + 1) ≤ Lo) :
    sr2h2rPcT nI R J I n ≤ 500 * (lg + 1) * Lo := by
  unfold sr2h2rPcT
  set A := R * J + R * I + J * I + R + J + I + n + 1 with hA
  have hA1 : 1 ≤ A := by omega
  have h1 : (nI + 1) * (Nat.log 2 nI + 2) ≤ (P + 1) * (4 * (lg + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : 1000 * (A + P) ≤ Lo := by rw [hA]; nlinarith
  have h3 : 100000 * ((P + 1) * (4 * (lg + 1)) + A) ≤ 500 * (lg + 1) * (1000 * (A + P)) := by
    nlinarith [Nat.zero_le (lg * A), Nat.zero_le (lg * P), Nat.zero_le P]
  calc _ ≤ 100000 * ((P + 1) * (4 * (lg + 1)) + A) := by
        have : R * J + R * I + J * I + R + J + I + n + 1 = A := rfl
        nlinarith
    _ ≤ 500 * (lg + 1) * (1000 * (A + P)) := h3
    _ ≤ 500 * (lg + 1) * Lo := Nat.mul_le_mul_left _ h2

/-- The time of one piece. -/
theorem sr2h2qcf_T_le {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (hP : G.pcNPre pc ≤ E.x.n * (2 * E.x.n)) (hn : 1 ≤ E.x.n) :
    sr2h2qcfT G pc ≤ 500 * (Nat.log2 E.x.n + 1) * sr2h2qcfLocG G pc := by
  have hI := sr2h2qcf_nInc_le G pc
  unfold sr2h2qcfT
  refine sr2h2qcf_arith _ (G.pcNPre pc) _ _ _ _ _ _ hI
    (sr2h2qcf_log_le hn (hI.trans hP)) ?_
  unfold sr2h2qcfLocG
  refine Nat.mul_le_mul_left _ ?_
  have := Nat.zero_le (G.pcEOut pc + G.pcLOut pc + 2 ^ ((G.pcs pc).wRed + (G.pcs pc).s) +
    G.pcIw2 pc + G.pcSol2 pc)
  omega

/-- The real arithmetic of the final bound. -/
theorem sr2h2qcf_real {n k T Λ : ℕ} (hn : 1 ≤ n) (hT : T ≤ 500 * (Nat.log2 n + 1) * Λ)
    (hΛ : (Λ : ℝ) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) ^ k *
      (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)) :
    T ≤ sr2plBudget 16000 (k + 1) srCeilExp2Q n := by
  have hbr : (srPrimaryBill2 + sr2hb2Delta : ℚ) ≤ srCeilExp2Q :=
    (srCeil_gt_bill_add (by norm_num [sr2hb2Delta])).le
  have hr4 : (srCeilExp2Q : ℚ) ≤ 4 := by linarith [srCeil_le_143_50]
  have hr0 : (0 : ℚ) ≤ srCeilExp2Q := srCeil_nonneg
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) ≤ ((srCeilExp2Q : ℚ) : ℝ) := by
    exact_mod_cast hbr
  have hnb : (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) ≤
      (n : ℝ) ^ ((srCeilExp2Q : ℚ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hb
  have hge := srExpSizeExact_ge_rpow hn hr0
  have h2 : (2 : ℝ) ^ (((srCeilExp2Q : ℚ) : ℝ) + 1) ≤ 32 := by
    have h4 : ((srCeilExp2Q : ℚ) : ℝ) ≤ 4 := by exact_mod_cast hr4
    calc (2 : ℝ) ^ (((srCeilExp2Q : ℚ) : ℝ) + 1) ≤ (2 : ℝ) ^ ((5 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = 32 := by rw [Real.rpow_natCast]; norm_num
  have h2p : (0 : ℝ) < (2 : ℝ) ^ (((srCeilExp2Q : ℚ) : ℝ) + 1) := by positivity
  have hnr : (n : ℝ) ^ ((srCeilExp2Q : ℚ) : ℝ) ≤ 32 * (srExpSizeExact n srCeilExp2Q : ℝ) := by
    have : (n : ℝ) ^ ((srCeilExp2Q : ℚ) : ℝ) ≤
        (2 : ℝ) ^ (((srCeilExp2Q : ℚ) : ℝ) + 1) * (srExpSizeExact n srCeilExp2Q : ℝ) := by
      have := mul_le_mul_of_nonneg_left hge h2p.le
      rwa [← mul_assoc, mul_one_div_cancel h2p.ne', one_mul] at this
    refine this.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
  have hL0 : (0 : ℝ) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) ^ k := by positivity
  have hfin : (T : ℝ) ≤ ((sr2plBudget 16000 (k + 1) srCeilExp2Q n : ℕ) : ℝ) := by
    have h1 : (T : ℝ) ≤ 500 * ((Nat.log2 n + 1 : ℕ) : ℝ) * Λ := by exact_mod_cast hT
    unfold sr2plBudget
    push_cast
    have hlg : (0 : ℝ) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (T : ℝ) ≤ 500 * ((Nat.log2 n + 1 : ℕ) : ℝ) * Λ := h1
      _ ≤ 500 * ((Nat.log2 n + 1 : ℕ) : ℝ) * (((Nat.log2 n + 1 : ℕ) : ℝ) ^ k *
            (32 * (srExpSizeExact n srCeilExp2Q : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (hΛ.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hnb.trans hnr) hL0
      _ = _ := by push_cast; ring
  exact_mod_cast hfin

/-- The local steps sum is bounded by the total of the clause. -/
theorem sr2h2qcf_sum_of_total {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) {B : ℝ}
    (h : (G.nPc : ℝ) + ∑ pc, (sr2h2qcfLocG G pc : ℝ) +
      ∑ pc ∈ Finset.univ.filter (fun pc => (G.pcs pc).tail = true),
        (1000 * (((G.pcs pc).rows.length : ℝ) + 1) * (E.x.n + E.x.q + 1) : ℝ) ≤ B) :
    (((∑ pc, sr2h2qcfLocG G pc : ℕ)) : ℝ) ≤ B := by
  have h0 : (0 : ℝ) ≤ (G.nPc : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ ∑ pc ∈ Finset.univ.filter (fun pc => (G.pcs pc).tail = true),
        (1000 * (((G.pcs pc).rows.length : ℝ) + 1) * (E.x.n + E.x.q + 1) : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  push_cast
  linarith

/-- **The materializer time of stage F.** -/
theorem sr2h2qcf_time_done : Sr2h2qcfTime := by
  intro M hM
  obtain ⟨k₀, NL, hkL⟩ := sr2h2qcf_loc_free M hM
  obtain ⟨N2, hMn⟩ := sr2hrd_means_of (sr2hrh_thr_of sr2hrj_indMeans) sr2hrn_outTh M hM
  refine ⟨max (max NL N2) 16, 16000, k₀ + 1, ?_⟩
  intro N0 planNeed E hN1 hOk nPools p S orig hOK2 hsub
  rw [max_le_iff, max_le_iff] at hN1
  obtain ⟨⟨hNL, hN2⟩, hN16⟩ := hN1
  obtain ⟨hS, hPh⟩ := hOK2
  have hT : Sr2hrdTB M E S.sub S.srk S.φ := sr2hrm_test_le sr2hrdD S hS
    (hMn N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E hN2 hN16 hOk S.nSub S.sub S.srk hS.hpool).1
  have hlab := sr2hrp_lab M hM E S orig hS hT
  have hG : (S.geo2 orig S.Fr.ξ).Ok p := sr2h2y_ok S orig p hS hlab hsub
  have hC : Sr2hrb2Ctx M E p S orig := ⟨hS, hPh, hG, hT⟩
  have hn : 1 ≤ E.x.n := by have := hOk.hN0; omega
  have hL := hkL k₀ le_rfl N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E hNL hN16 hOk nPools p S orig hC
  have hPc : ∀ pc, sr2h2qcfT (S.geo2 orig S.Fr.ξ) pc ≤
      500 * (Nat.log2 E.x.n + 1) * sr2h2qcfLocG (S.geo2 orig S.Fr.ξ) pc := fun pc =>
    sr2h2qcf_T_le _ pc (S.sr2h2qa_nPre_le orig S.Fr.ξ pc) hn
  have hSum : ∑ pc, sr2h2qcfT (S.geo2 orig S.Fr.ξ) pc ≤
      500 * (Nat.log2 E.x.n + 1) * ∑ pc, sr2h2qcfLocG (S.geo2 orig S.Fr.ξ) pc := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun pc _ => hPc pc
  refine sr2h2qcf_real hn hSum ?_
  exact sr2h2qcf_sum_of_total _ hL

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage F: the piece tables (`ModSr2Hub2PlanQCoreF`)

Prefix `sr2h2qcf`.
The code is the RAM stage's code. The time is
`sr2plBudget (C_R + C_t) (k_R + k_t) srCeilExp2Q n`, which covers both the RAM run and
`Σ sr2h2qT`. Since every table fixes `incOff R` (`sr2h2qcf_incOff_eq`), that sum is the
address-free `Σ sr2h2qcfT`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcf_okN0 {N0 N0' : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (h : Sr2PlanEnv.Ok N0' 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E) (hN : N0 ≤ N0') :
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E :=
  { h with hN0 := le_trans hN h.hN0 }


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
# Hub planner core, stage G RAM: pure facts of the pass tables (`ModSr2Hub2PlanQCoreGRPostM`)

Prefix `sr2h2qcgrm`. For `sr2h2qcgr_post`:
* `sr2h2qcgrm_sl_pw`, `sr2h2qcgrm_sl_mem`, `sr2h2qcgrm_sl_len`: the in-range root slice of a cell
  is strictly increasing, holds exactly the `L` values, and has length `|L v j|`;
* `sr2h2qcgrm_keep_iff`, `sr2h2qcgrm_len_eq`, `sr2h2qcgrm_lOff_tot`: the bin offsets total the
  bin's `L` mass;
* `sr2h2qcgrm_don_eq`: the donor cells encode the geometry's donors.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Slice

variable (E : Sr2PlanEnv)

theorem sr2h2qcgrm_cell_lt (v j : Fin E.x.n) : v.val * E.x.n + j.val < E.x.n * E.x.n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ v.isLt)

theorem sr2h2qcgrm_div (v j : Fin E.x.n) : (v.val * E.x.n + j.val) / E.x.n = v.val := by
  have hn : 0 < E.x.n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, zero_add]

theorem sr2h2qcgrm_mod (v j : Fin E.x.n) : (v.val * E.x.n + j.val) % E.x.n = j.val := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

theorem sr2h2qcgrm_V (v j : Fin E.x.n) :
    sr2h2qcgrV E (sr2h2qcgrm_cell_lt E v j) = v := Fin.ext (sr2h2qcgrm_div E v j)

theorem sr2h2qcgrm_J (v j : Fin E.x.n) :
    sr2h2qcgrJ E (sr2h2qcgrm_cell_lt E v j) = j := Fin.ext (sr2h2qcgrm_mod E v j)

/-- The in-range slice is strictly increasing. -/
theorem sr2h2qcgrm_sl_pw (v j : Fin E.x.n) :
    (sr2h2qcgrSl E (v.val * E.x.n + j.val)).Pairwise (· < ·) := by
  unfold sr2h2qcgrSl
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) List.pairwise_lt_range
  rw [List.mem_range] at ha hb
  have := E.csr.hl_sorted v j (E.csr.lOff (v.val * E.x.n + j.val) + a)
    (E.csr.lOff (v.val * E.x.n + j.val) + b) (by omega) (by omega) (by omega)
  simpa only [Nat.add_assoc] using this

/-- The in-range slice holds exactly the `L` values. -/
theorem sr2h2qcgrm_sl_mem (v j : Fin E.x.n) (x : ℤ) :
    x ∈ sr2h2qcgrSl E (v.val * E.x.n + j.val) ↔
      ∃ l ∈ (rootInstOfListInst E.x E.w).L v j, (l.val : ℤ) = x := by
  unfold sr2h2qcgrSl
  simp only [List.mem_filter, List.mem_map, List.mem_range, sr2h2qcgrInR, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, h0, h1⟩
    have hlt : (E.μ2 (E.csr.L_VAL + E.csr.lOff (v.val * E.x.n + j.val) + k)).toNat < 2 ^ E.w := by
      omega
    refine ⟨((E.μ2 (E.csr.L_VAL + E.csr.lOff (v.val * E.x.n + j.val) + k)).toNat : ZMod (2 ^ E.w)),
      (E.csr.hl_mem_iff v j _).2 ⟨E.csr.lOff (v.val * E.x.n + j.val) + k, by omega, by omega, ?_⟩,
      ?_⟩
    · rw [ZMod.val_natCast_of_lt hlt, ← Nat.add_assoc]; omega
    · rw [ZMod.val_natCast_of_lt hlt]; omega
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨p, h1, h2, h3⟩ := (E.csr.hl_mem_iff v j l).1 hl
    have hlt : l.val < 2 ^ E.w := ZMod.val_lt l
    refine ⟨⟨p - E.csr.lOff (v.val * E.x.n + j.val), by omega, ?_⟩, by omega, by omega⟩
    rw [Nat.add_assoc, Nat.add_sub_cancel' h1, h3]

/-- The in-range slice has length `|L v j|`. -/
theorem sr2h2qcgrm_sl_len (v j : Fin E.x.n) :
    (sr2h2qcgrSl E (v.val * E.x.n + j.val)).length =
      ((rootInstOfListInst E.x E.w).L v j).card := by
  have hnd : (sr2h2qcgrSl E (v.val * E.x.n + j.val)).Nodup :=
    (sr2h2qcgrm_sl_pw E v j).imp fun h => ne_of_lt h
  rw [← List.toFinset_card_of_nodup hnd]
  have : (sr2h2qcgrSl E (v.val * E.x.n + j.val)).toFinset =
      ((rootInstOfListInst E.x E.w).L v j).image fun l => (l.val : ℤ) := by
    ext x
    rw [List.mem_toFinset, sr2h2qcgrm_sl_mem, Finset.mem_image]
  rw [this, Finset.card_image_of_injective]
  intro a b h
  simp only [Nat.cast_inj] at h
  exact ZMod.val_injective _ h

end Slice

section Bin

variable {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub) (sub : Fin E.x.n → Fin nSub)

theorem sr2h2qcgrm_keep_iff (b : ℕ) (v j : Fin E.x.n) :
    sr2h2qcgrKeep Fr sub b (v.val * E.x.n + j.val) = true ↔ (Fr.outer (v, sub j)).val = b := by
  unfold sr2h2qcgrKeep
  rw [dif_pos (sr2h2qcgrm_cell_lt E v j), sr2h2qcgrm_V, sr2h2qcgrm_J, decide_eq_true_iff]

/-- The cell length is the bin's `L` mass of the cell. -/
theorem sr2h2qcgrm_len_eq (b : Fin Fr.F.nOut) (v j : Fin E.x.n) :
    sr2h2qcgrLen Fr sub b.val (v.val * E.x.n + j.val) =
      ((srBinRestrictInst (rootInstOfListInst E.x E.w) sub Fr.outer b).L v j).card := by
  unfold sr2h2qcgrLen srBinRestrictInst
  simp only
  by_cases h : Fr.outer (v, sub j) = b
  · rw [if_pos ((sr2h2qcgrm_keep_iff Fr sub b.val v j).2 (by rw [h])), if_pos h,
      sr2h2qcgrm_sl_len]
  · rw [if_neg h, if_neg, Finset.card_empty]
    rw [sr2h2qcgrm_keep_iff]
    exact fun h' => h (Fin.ext h')

/-- **The bin offsets total the bin's `L` mass.** -/
theorem sr2h2qcgrm_lOff_tot (b : Fin Fr.F.nOut) :
    sr2h2qcgrLOff Fr sub b.val (E.x.n * E.x.n) =
      ∑ v : Fin E.x.n, ∑ j : Fin E.x.n,
        ((srBinRestrictInst (rootInstOfListInst E.x E.w) sub Fr.outer b).L v j).card := by
  unfold sr2h2qcgrLOff
  rw [Finset.sum_range (fun c => sr2h2qcgrLen Fr sub b.val c),
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
  rw [finProdFinEquiv_apply_val, ← sr2h2qcgrm_len_eq]
  congr 1
  simp only
  ring

/-- `Nonempty` of a bin cell, in RAM terms. -/
theorem sr2h2qcgrm_ne_iff (b : Fin Fr.F.nOut) (v j : Fin E.x.n) :
    ((srBinRestrictInst (rootInstOfListInst E.x E.w) sub Fr.outer b).L v j).Nonempty ↔
      (sr2h2qcgrKeep Fr sub b.val (v.val * E.x.n + j.val) &&
        !(sr2h2qcgrSl E (v.val * E.x.n + j.val)).isEmpty) = true := by
  rw [← Finset.card_pos, ← sr2h2qcgrm_len_eq]
  unfold sr2h2qcgrLen
  cases hk : sr2h2qcgrKeep Fr sub b.val (v.val * E.x.n + j.val)
  · simp
  · simp only [if_true, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.isEmpty_eq_false_iff, ne_eq]
    constructor
    · intro h h'; rw [h'] at h; simp at h
    · intro h; exact List.length_pos_iff.2 h

/-- **The donor cells encode the bin's donors** (`Sr2hpGeo.donors`, row major). -/
theorem sr2h2qcgrm_don_eq (b : Fin Fr.F.nOut) :
    sr2h2qcgrDon Fr sub b.val =
      ((List.finRange E.x.n).flatMap fun v =>
        ((List.finRange E.x.n).filter fun j =>
          decide ((srBinRestrictInst (rootInstOfListInst E.x E.w) sub Fr.outer b).L v j).Nonempty).map
          fun j => (v, j)).map (fun x => x.1.val * E.x.n + x.2.val) := by
  rw [List.map_flatMap]
  unfold sr2h2qcgrDon
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1
  funext v
  rw [List.map_map, List.filter_map, List.map_map]
  congr 1
  congr 1
  funext j
  simp only [Function.comp_apply]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, sr2h2qcgrm_ne_iff]

end Bin

section Q

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hpGeo E nPools)

theorem sr2h2qcgrm_qs_succ (b : Fin G.nOuter) :
    sr2h2qcgrQs G (b.val + 1) = sr2h2qcgrQs G b.val + (G.qList b).length := by
  unfold sr2h2qcgrQs
  rw [Finset.sum_range_succ, dif_pos b.isLt]

theorem sr2h2qcgrm_qs_mono {a b : ℕ} (h : a ≤ b) : sr2h2qcgrQs G a ≤ sr2h2qcgrQs G b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem sr2h2qcgrm_filter_len {m : ℕ} (p : Fin m → Prop) [DecidablePred p] :
    ((List.finRange m).filter fun s => decide (p s)).length = (Finset.univ.filter p).card := by
  rw [Fin.univ_def]
  simp [Finset.filter, Multiset.filter_coe]

theorem sr2h2qcgrm_qList_len (b : Fin G.nOuter) :
    (G.qList b).length = ∑ r : Fin E.R,
      (Finset.univ.filter fun s : Fin G.nSub => G.outerOf (E.readBlk r, s) = b).card := by
  unfold Sr2hpGeo.qList
  rw [List.length_flatMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  rw [List.length_map, sr2h2qcgrm_filter_len]

/-- The queries of all bins: every pair `(r, s)` once. -/
theorem sr2h2qcgrm_qs_tot : sr2h2qcgrQs G G.nOuter = E.R * G.nSub := by
  unfold sr2h2qcgrQs
  rw [Finset.sum_range (fun c => if h : c < G.nOuter then (G.qList ⟨c, h⟩).length else 0)]
  simp only [Fin.is_lt, dif_pos, Fin.eta]
  simp only [sr2h2qcgrm_qList_len]
  rw [Finset.sum_comm]
  have : ∀ r : Fin E.R, ∑ b : Fin G.nOuter,
      (Finset.univ.filter fun s : Fin G.nSub => G.outerOf (E.readBlk r, s) = b).card = G.nSub := by
    intro r
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun s => G.outerOf (E.readBlk r, s))
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)), Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun r _ => this r, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Bin `b`'s queries lie inside the global arrays. -/
theorem sr2h2qcgrm_qs_le (b : Fin G.nOuter) :
    sr2h2qcgrQs G b.val + (G.qList b).length ≤ E.R * G.nSub := by
  rw [← sr2h2qcgrm_qs_succ, ← sr2h2qcgrm_qs_tot]
  exact sr2h2qcgrm_qs_mono G b.isLt

end Q

section Csr

variable {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub) (sub : Fin E.x.n → Fin nSub)

theorem sr2h2qcgrm_lOff_succ (b c : ℕ) :
    sr2h2qcgrLOff Fr sub b (c + 1) = sr2h2qcgrLOff Fr sub b c + sr2h2qcgrLen Fr sub b c := by
  unfold sr2h2qcgrLOff; rw [Finset.sum_range_succ]

theorem sr2h2qcgrm_len_le (b : ℕ) (v j : Fin E.x.n) :
    sr2h2qcgrLen Fr sub b (v.val * E.x.n + j.val) ≤ 2 ^ E.w := by
  unfold sr2h2qcgrLen
  split_ifs
  · refine le_trans (List.length_filter_le _ _) ?_
    rw [List.length_map, List.length_range]
    exact E.csr.hl_len v j
  · exact Nat.zero_le _

theorem sr2h2qcgrm_frOK {M : ℕ} {S : Sr2hpySel E sr2hrdD.rg M} {nPools : ℕ}
    {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig) :
    Sr2lcFrameOK [S.dat.ent] (rootInstOfListInst E.x E.w) S.sub S.Fr.F := by
  rw [hS.frame]
  exact sr2lakf_ok (List.mem_singleton_self _) hS.hI hS.hRP hS.hMP hS.hloc hS.hpts

/-- **The bin CSR**: `T` and `E` of a root CSR `rc`, `L` from pass L. -/
def sr2h2qcgrBinCsr (b : Fin Fr.F.nOut) {μ : ℕ → ℤ}
    (rc : SrListCsr (rootInstOfListInst E.x E.w) μ) (LO LV : ℕ)
    (hLO : ∀ idx ≤ E.x.n * E.x.n, μ (LO + idx) = (sr2h2qcgrLOff Fr sub b.val idx : ℤ))
    (hLV : ∀ c < E.x.n * E.x.n, sr2h2qcgrKeep Fr sub b.val c = true →
      ∀ k (hk : k < (sr2h2qcgrSl E c).length),
        μ (LV + sr2h2qcgrLOff Fr sub b.val c + k) = (sr2h2qcgrSl E c)[k]) :
    SrListCsr (srBinRestrictInst (rootInstOfListInst E.x E.w) sub Fr.outer b) μ where
  T_TAB := rc.T_TAB
  E_OFF := rc.E_OFF
  E_I := rc.E_I
  E_D := rc.E_D
  L_OFF := LO
  L_VAL := LV
  eOff := rc.eOff
  eI := rc.eI
  eD := rc.eD
  lOff := sr2h2qcgrLOff Fr sub b.val
  hT := rc.hT
  heOff_zero := rc.heOff_zero
  heOff_mono := rc.heOff_mono
  heOff_mem := rc.heOff_mem
  he_mem := rc.he_mem
  he_sound := rc.he_sound
  he_nodup := rc.he_nodup
  he_complete := rc.he_complete
  hlOff_zero := by simp [sr2h2qcgrLOff]
  hlOff_mono := fun idx _ => by rw [sr2h2qcgrm_lOff_succ]; omega
  hlOff_mem := hLO
  hl_len := fun v j => by
    rw [sr2h2qcgrm_lOff_succ, Nat.add_sub_cancel_left]
    exact sr2h2qcgrm_len_le Fr sub b.val v j
  hl_sorted := fun v j p₁ p₂ h1 h12 h2 => by
    rw [sr2h2qcgrm_lOff_succ] at h2
    unfold sr2h2qcgrLen at h2
    split_ifs at h2 with hk
    · have e1 := hLV _ (sr2h2qcgrm_cell_lt E v j) hk (p₁ - sr2h2qcgrLOff Fr sub b.val
        (v.val * E.x.n + j.val)) (by omega)
      have e2 := hLV _ (sr2h2qcgrm_cell_lt E v j) hk (p₂ - sr2h2qcgrLOff Fr sub b.val
        (v.val * E.x.n + j.val)) (by omega)
      rw [Nat.add_assoc, Nat.add_sub_cancel' h1] at e1
      rw [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at e2
      rw [e1, e2]
      exact List.pairwise_iff_getElem.1 (sr2h2qcgrm_sl_pw E v j) _ _ _ _ (by omega)
    · omega
  hl_mem_iff := fun v j l => by
    simp only [srBinRestrictInst]
    rw [sr2h2qcgrm_lOff_succ]
    unfold sr2h2qcgrLen
    by_cases ho : Fr.outer (v, sub j) = b
    · have hk : sr2h2qcgrKeep Fr sub b.val (v.val * E.x.n + j.val) = true :=
        (sr2h2qcgrm_keep_iff Fr sub b.val v j).2 (by rw [ho])
      rw [if_pos ho, if_pos hk]
      have hm : l ∈ (rootInstOfListInst E.x E.w).L v j ↔
          (l.val : ℤ) ∈ sr2h2qcgrSl E (v.val * E.x.n + j.val) := by
        rw [sr2h2qcgrm_sl_mem]
        constructor
        · exact fun h => ⟨l, h, rfl⟩
        · rintro ⟨l', hl', he⟩
          have : l' = l := ZMod.val_injective _ (by exact_mod_cast he)
          rwa [← this]
      rw [hm, List.mem_iff_getElem]
      constructor
      · rintro ⟨k, hk', he⟩
        refine ⟨sr2h2qcgrLOff Fr sub b.val (v.val * E.x.n + j.val) + k, by omega, by omega, ?_⟩
        rw [← Nat.add_assoc, hLV _ (sr2h2qcgrm_cell_lt E v j) hk k hk', he]
      · rintro ⟨p, h1, h2, he⟩
        refine ⟨p - sr2h2qcgrLOff Fr sub b.val (v.val * E.x.n + j.val), by omega, ?_⟩
        rw [← he, ← hLV _ (sr2h2qcgrm_cell_lt E v j) hk _ (by omega), Nat.add_assoc,
          Nat.add_sub_cancel' h1]
    · have hk : sr2h2qcgrKeep Fr sub b.val (v.val * E.x.n + j.val) = false := by
        cases h : sr2h2qcgrKeep Fr sub b.val (v.val * E.x.n + j.val)
        · rfl
        · exact absurd (Fin.ext ((sr2h2qcgrm_keep_iff Fr sub b.val v j).1 h)) ho
      rw [if_neg ho, hk]
      simp only [Finset.notMem_empty, false_iff, Bool.false_eq_true, if_false, Nat.add_zero]
      rintro ⟨p, h1, h2, -⟩
      omega

end Csr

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
# Hub planner core, stage G RAM: the input tables lie in their regions (`ModSr2Hub2PlanQCoreGRPostA`)

Prefix `sr2h2qcgra`. A stable predicate (`Sr2h2qcLoc`) that forces a cell to a natural number
forces the cell into its region: in the memory that is `-1` outside the region the predicate
still holds (`sr2h2qcgra_junk`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The memory that agrees with `μ` on `[S, R)` and is `-1` elsewhere. -/
def sr2h2qcgraJ (μ : ℕ → ℤ) (S R : ℕ) : ℕ → ℤ := fun a => if S ≤ a ∧ a < R then μ a else -1

theorem sr2h2qcgra_junk {P : (ℕ → ℤ) → Prop} {μ : ℕ → ℤ} {S R : ℕ} (h : Sr2h2qcLoc P μ S R) :
    P (sr2h2qcgraJ μ S R) :=
  h _ fun a h1 h2 => by simp [sr2h2qcgraJ, h1, h2]

theorem sr2h2qcgra_in {μ : ℕ → ℤ} {S R a : ℕ} {x : ℤ} (hx : 0 ≤ x)
    (h : sr2h2qcgraJ μ S R a = x) : S ≤ a ∧ a < R ∧ μ a = x := by
  unfold sr2h2qcgraJ at h
  split_ifs at h with hc
  · exact ⟨hc.1, hc.2, h⟩
  · omega

/-- Region A: the sub-pool table lies below `RA`. -/
theorem sr2h2qcgra_regA {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools} {μ : ℕ → ℤ}
    {BASE RA SUB : ℕ} (h : Sr2h2qcLoc (Sr2h2qcSubAt A (BASE + 5)) μ (BASE + 5) RA)
    (eSUB : μ (BASE + 6) = (SUB : ℤ)) : SUB + E.x.n ≤ RA := by
  obtain ⟨SUB', -, -, -, h1, -, -, hs, -, -⟩ := sr2h2qcgra_junk h
  obtain ⟨-, -, e1⟩ := sr2h2qcgra_in (by positivity) h1
  have e : SUB' = SUB := by rw [show BASE + 5 + 1 = BASE + 6 by omega, eSUB] at e1; omega
  subst e
  have hn := A.hn
  obtain ⟨-, h2, -⟩ := sr2h2qcgra_in (by positivity) (hs ⟨E.x.n - 1, by omega⟩)
  simp only at h2
  omega

/-- Region C: the frame tables `ROW`, `MID`, `Φ` and the decoder lie below `RC`. -/
theorem sr2h2qcgra_regC {E : Sr2PlanEnv} {nSub : ℕ} {Fr : Sr2hpxFr E nSub} {μ : ℕ → ℤ}
    {RB RC FRM DEC ROW MID PHI : ℕ} (h : Sr2h2qcLoc (Sr2h2qcFrmAt Fr RB) μ RB RC)
    (hsub : 0 < nSub) (hn : 0 < E.x.n) (hΦ : ∀ x ∈ Fr.F.Φ, x = 0 ∨ x = 1)
    (hΦp : 0 < Fr.F.Φ.length)
    (eFRM : μ RB = (FRM : ℤ)) (eDEC : μ (RB + 1) = (DEC : ℤ)) (eROW : μ (FRM + 6) = (ROW : ℤ))
    (eMID : μ (FRM + 7) = (MID : ℤ)) (ePHI : μ (FRM + 8) = (PHI : ℤ)) :
    ROW + E.x.n * nSub ≤ RC ∧ MID + E.x.n * E.x.n ≤ RC ∧ PHI + Fr.F.Φ.length ≤ RC ∧
      ∀ c < Fr.F.nOut, DEC + c * Fr.F.nMid + Fr.F.nMid ≤ RC := by
  obtain ⟨FRM', DEC', h0, h1, -, -, -, -, -, -, -, ⟨ie, BIN, ROW', MID', PHI', PCL, -, -, -, -,
    -, -, -, h6, h7, h8, -, -, -, -, -, hrow, hmid, hphi⟩, hdec⟩ := sr2h2qcgra_junk h
  obtain ⟨-, -, e0⟩ := sr2h2qcgra_in (by positivity) h0
  obtain ⟨-, -, e1⟩ := sr2h2qcgra_in (by positivity) h1
  have eF : FRM' = FRM := by rw [eFRM] at e0; omega
  have eD : DEC' = DEC := by rw [eDEC] at e1; omega
  subst eF eD
  obtain ⟨-, -, e6⟩ := sr2h2qcgra_in (by positivity) h6
  obtain ⟨-, -, e7⟩ := sr2h2qcgra_in (by positivity) h7
  obtain ⟨-, -, e8⟩ := sr2h2qcgra_in (by positivity) h8
  have eR : ROW' = ROW := by rw [eROW] at e6; omega
  have eM : MID' = MID := by rw [eMID] at e7; omega
  have eP : PHI' = PHI := by rw [ePHI] at e8; omega
  subst eR eM eP
  have hnMid : 0 < Fr.F.nMid := Nat.lt_of_le_of_lt (Nat.zero_le _) (Fr.F.mid ⟨0, hn⟩ ⟨0, hn⟩).isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨-, h2, -⟩ := sr2h2qcgra_in (by positivity)
      (hrow ⟨E.x.n - 1, by omega⟩ ⟨nSub - 1, by omega⟩)
    simp only at h2
    have : (E.x.n - 1) * nSub + nSub = E.x.n * nSub := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    omega
  · obtain ⟨-, h2, -⟩ := sr2h2qcgra_in (by positivity)
      (hmid ⟨E.x.n - 1, by omega⟩ ⟨E.x.n - 1, by omega⟩)
    simp only at h2
    have : (E.x.n - 1) * E.x.n + E.x.n = E.x.n * E.x.n := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    omega
  · have hx := hphi (Fr.F.Φ.length - 1) (by omega)
    have hb := hΦ _ (List.getElem_mem (by omega : Fr.F.Φ.length - 1 < Fr.F.Φ.length))
    have hnn : (0 : ℤ) ≤ Fr.F.Φ[Fr.F.Φ.length - 1] := by rcases hb with hb | hb <;> omega
    obtain ⟨-, h2, -⟩ := sr2h2qcgra_in hnn hx
    omega
  · intro c hc
    obtain ⟨-, h2, -⟩ := sr2h2qcgra_in (by positivity) (hdec c hc ⟨Fr.F.nMid - 1, by omega⟩)
    simp only at h2
    omega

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
# Hub planner core, stage G RAM: the bin arenas (`ModSr2Hub2PlanQCoreGRPostL`)

Prefix `sr2h2qcgrp`. For `sr2h2qcgr_post`:
* `sr2h2qcgrp_lrange`: the compacted `L` words of a bin are in range `[0, 2^w)`;
* `sr2h2qcgrp_don_get`: the donor words decode to the geometry's donors;
* `Sr2h2qcgrpBnd`, `sr2h2qcgrpAr`, `sr2h2qcgrpAb`: the arena of every bin (fields of
  `sr2h2qcgrWords`) and the address record;
* `sr2h2qcgrp_words`: the frame words of a bin are `sr2h2qcgrWords`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Range

variable {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub) (sub : Fin E.x.n → Fin nSub)

theorem sr2h2qcgrp_sl_inR (c : ℕ) {x : ℤ} (hx : x ∈ sr2h2qcgrSl E c) :
    0 ≤ x ∧ x < ((2 ^ E.w : ℕ) : ℤ) := by
  unfold sr2h2qcgrSl at hx
  have h := (List.mem_filter.1 hx).2
  unfold sr2h2qcgrInR at h
  exact of_decide_eq_true h

theorem sr2h2qcgrp_lrange_aux {μ : ℕ → ℤ} (b LV : ℕ)
    (hLV : ∀ c < E.x.n * E.x.n, sr2h2qcgrKeep Fr sub b c = true →
      ∀ k (hk : k < (sr2h2qcgrSl E c).length),
        μ (LV + sr2h2qcgrLOff Fr sub b c + k) = (sr2h2qcgrSl E c)[k]) :
    ∀ idx ≤ E.x.n * E.x.n, ∀ q < sr2h2qcgrLOff Fr sub b idx,
      0 ≤ μ (LV + q) ∧ μ (LV + q) < ((2 ^ E.w : ℕ) : ℤ) := by
  intro idx
  induction idx with
  | zero => intro _ q hq; simp [sr2h2qcgrLOff] at hq
  | succ c ih =>
    intro hc q hq
    rw [sr2h2qcgrm_lOff_succ] at hq
    by_cases h1 : q < sr2h2qcgrLOff Fr sub b c
    · exact ih (by omega) q h1
    · unfold sr2h2qcgrLen at hq
      split_ifs at hq with hk
      · have e := hLV c (by omega) hk (q - sr2h2qcgrLOff Fr sub b c) (by omega)
        rw [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at e
        rw [e]
        exact sr2h2qcgrp_sl_inR c (List.getElem_mem _)
      · omega

/-- **The compacted `L` words of a bin are in range.** -/
theorem sr2h2qcgrp_lrange {μ : ℕ → ℤ} (b LV : ℕ)
    (hLV : ∀ c < E.x.n * E.x.n, sr2h2qcgrKeep Fr sub b c = true →
      ∀ k (hk : k < (sr2h2qcgrSl E c).length),
        μ (LV + sr2h2qcgrLOff Fr sub b c + k) = (sr2h2qcgrSl E c)[k]) :
    ∀ q < sr2h2qcgrLOff Fr sub b (E.x.n * E.x.n),
      0 ≤ μ (LV + q) ∧ μ (LV + q) < ((2 ^ E.w : ℕ) : ℤ) :=
  sr2h2qcgrp_lrange_aux Fr sub b LV hLV _ le_rfl

end Range

section Don

variable {E : Sr2PlanEnv}

theorem sr2h2qcgrp_don_get {Dn : List ℕ} {ds : List (Fin E.x.n × Fin E.x.n)}
    (h : Dn = ds.map fun x => x.1.val * E.x.n + x.2.val) (k : ℕ) (hk : k < ds.length) :
    ∃ hk' : k < Dn.length, Dn[k] / E.x.n = (ds[k]).1.val ∧ Dn[k] % E.x.n = (ds[k]).2.val := by
  subst h
  refine ⟨by rw [List.length_map]; exact hk, ?_⟩
  rw [List.getElem_map]
  exact ⟨sr2h2qcgrm_div E _ _, sr2h2qcgrm_mod E _ _⟩

end Don

section Arena

variable {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub)

/-- The arena bounds of bin `b` (inputs below `AX = ROW_QUOT`, the raw block in space). -/
def Sr2h2qcgrpBnd (nQ nD tL SUB ROW MID PHI DEC P1 LO LV DN Q qs AX b : ℕ) : Prop :=
  SUB + E.x.n ≤ AX ∧ P1 + E.x.n * nSub + E.x.n * nSub ≤ AX ∧ ROW + E.x.n * nSub ≤ AX ∧
  P1 + 2 * (E.x.n * nSub) + E.x.n * nSub ≤ AX ∧ LV + tL ≤ AX ∧ LO + E.x.n * E.x.n + 1 ≤ AX ∧
  MID + E.x.n * E.x.n ≤ AX ∧ DN + 2 * nD ≤ AX ∧ DEC + b * Fr.F.nMid + Fr.F.nMid ≤ AX ∧
  E.T_MASKED + E.x.n * E.x.n ≤ AX ∧ Q + Fr.F.nOut + 1 + qs + nQ ≤ AX ∧
  Q + Fr.F.nOut + 1 + E.R * nSub + qs + nQ ≤ AX ∧ E.READ_BLK + E.R ≤ AX ∧
  E.READ_I + E.R ≤ AX ∧ E.READ_D + E.R ≤ AX ∧
  PHI + Fr.F.dims.ACU * Fr.F.dims.ABU * Fr.F.dims.CU ≤ AX ∧
  sr2h2qcgrIp Fr AX + 2 * nQ ≤ E.lim.space

/-- **The arena of bin `b`**: the fields of `sr2h2qcgrWords`. -/
def sr2h2qcgrpAr {nBin nQ nD tL : ℕ} (SUB ROW MID PHI DEC P1 LO LV DN Q qs AX b : ℕ)
    (h : Sr2h2qcgrpBnd Fr nQ nD tL SUB ROW MID PHI DEC P1 LO LV DN Q qs AX b) :
    SrCyclicPackArena E.x.n E.x.n E.x.n E.w nSub nBin Fr.F.nRow Fr.F.nMid E.R nQ nD tL
      Fr.F.dims Fr.F.t E.lim.space where
  POOL := SUB
  POINT_BIN := P1 + E.x.n * nSub
  POINT_ROW := ROW
  POINT_PHASE := P1 + 2 * (E.x.n * nSub)
  L_VAL := LV
  L_OFF := LO
  LEFT_MID := MID
  DONORS := DN
  DECODE := DEC + b * Fr.F.nMid
  T_TAB := E.T_MASKED
  Q_READ := Q + Fr.F.nOut + 1 + qs
  Q_POOL := Q + Fr.F.nOut + 1 + E.R * nSub + qs
  READ_BLK := E.READ_BLK
  READ_I := E.READ_I
  READ_D := E.READ_D
  PHI_IN := PHI
  ROW_QUOT := AX
  ROW_REM := AX + Fr.F.nRow
  MID_QUOT := AX + 2 * Fr.F.nRow
  MID_REM := AX + 2 * Fr.F.nRow + Fr.F.nMid
  PHI_OUT := sr2h2qcgrPO Fr AX
  X_OUT := sr2h2qcgrXO Fr AX
  Y_OUT := sr2h2qcgrYO Fr AX
  Z_OUT := sr2h2qcgrZO Fr AX
  ipFr := sr2h2qcgrIp Fr AX
  RAW_OUT := sr2h2qcgrIp Fr AX
  hin_P := h.1
  hin_PB := h.2.1
  hin_PR := h.2.2.1
  hin_PP := h.2.2.2.1
  hin_LV := h.2.2.2.2.1
  hin_LO := h.2.2.2.2.2.1
  hin_LM := h.2.2.2.2.2.2.1
  hin_DON := h.2.2.2.2.2.2.2.1
  hin_DEC := by have := h.2.2.2.2.2.2.2.2.1; omega
  hin_T := h.2.2.2.2.2.2.2.2.2.1
  hin_QR := by have := h.2.2.2.2.2.2.2.2.2.2.1; omega
  hin_QP := by have := h.2.2.2.2.2.2.2.2.2.2.2.1; omega
  hin_RB := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  hin_RI := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  hin_RD := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  hin_PHI := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  ho1 := le_rfl
  ho2 := by omega
  ho3 := by omega
  ho4 := by unfold sr2h2qcgrPO; omega
  ho5 := le_rfl
  ho6 := le_rfl
  ho7 := le_rfl
  ho8 := le_rfl
  ho9 := le_rfl
  ho10 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

variable {nPools : ℕ} (sub : Fin E.x.n → Fin nSub) (orig : Fin nSub → Fin nPools)

/-- The frame geometry with no pieces. -/
abbrev sr2h2qcgrpGx : Sr2hpGeo E nPools := sr2hpxGeo Fr sub orig 0 Fin.elim0

/-- **The address record**: `ORIG_POOL = ORIG`, `AUX_END = AX`, the bin arenas, no pieces. -/
def sr2h2qcgrpAb (SUB ROW MID PHI DEC P1 Q ORIG POOL_IN AX : ℕ) (LO LV DN : ℕ → ℕ)
    (img : ℕ → ℤ)
    (hb : ∀ b : Fin Fr.F.nOut, Sr2h2qcgrpBnd Fr ((sr2h2qcgrpGx Fr sub orig).qList b).length
      ((sr2h2qcgrpGx Fr sub orig).donors b).length ((sr2h2qcgrpGx Fr sub orig).totalL b)
      SUB ROW MID PHI DEC P1 (LO b) (LV b) (DN b) Q (sr2h2qcgrQs (sr2h2qcgrpGx Fr sub orig) b)
      AX b) :
    Sr2hpAddr E (sr2h2qcgrpGx Fr sub orig) where
  ORIG_POOL := ORIG
  POOL_IN := POOL_IN
  AUX_END := AX
  img := img
  ar b := sr2h2qcgrpAr Fr SUB ROW MID PHI DEC P1 (LO b) (LV b) (DN b) Q
    (sr2h2qcgrQs (sr2h2qcgrpGx Fr sub orig) b) AX b (hb b)
  pc i := i.elim0


end Arena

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
# Hub planner core, stage G RAM: the bins' inputs in memory (`ModSr2Hub2PlanQCoreGRPostI`)

Prefix `sr2h2qcgrp`. `sr2h2qcgrp_inMem`: a memory that holds the static block (below
`TALLY_CTX`), the region A and C tables, the pass tables and the three AUX cells satisfies
`InMem` for every bin of the address record `sr2h2qcgrpAb`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section InMem

variable {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
  {nSub nPools : ℕ}

theorem sr2h2qcgrp_st_T (hE : Sr2PlanEnv.Ok N0 kT planNeed E) (i j : Fin E.x.n) :
    E.T_MASKED + i.val * E.x.n + j.val < E.ctx.TALLY_CTX := by
  have := hE.hcsrLay
  have := sr2h2qcgrm_cell_lt E i j
  omega

theorem sr2h2qcgrp_st_R (hE : Sr2PlanEnv.Ok N0 kT planNeed E) (r : Fin E.R) :
    E.READ_BLK + r.val < E.ctx.TALLY_CTX ∧ E.READ_I + r.val < E.ctx.TALLY_CTX ∧
      E.READ_D + r.val < E.ctx.TALLY_CTX := by
  have := hE.hcsrLay
  have := hE.hRn
  have := r.isLt
  omega

/-- **`InMem` for every bin.** -/
theorem sr2h2qcgrp_inMem (hE : Sr2PlanEnv.Ok N0 kT planNeed E) (Fr : Sr2hpxFr E nSub)
    (sub : Fin E.x.n → Fin nSub) (orig : Fin nSub → Fin nPools) {SUB ROW MID PHI DEC P1 Q ORIG POOL_IN AX R1 R2 : ℕ}
    {LO LV DN : ℕ → ℕ} {img : ℕ → ℤ} {hb} {μ : ℕ → ℤ}
    (hst : ∀ a, a < E.ctx.TALLY_CTX → μ a = E.μ2 a)
    (hSUB : ∀ j : Fin E.x.n, μ (SUB + j.val) = ((sub j).val : ℤ))
    (hORIG : ∀ s : Fin nSub, μ (ORIG + s.val) = ((orig s).val : ℤ))
    (hROW : ∀ (v : Fin E.x.n) (a : Fin nSub),
      μ (ROW + v.val * nSub + a.val) = ((Fr.F.row (v, a)).val : ℤ))
    (hMID : ∀ (v j : Fin E.x.n), μ (MID + v.val * E.x.n + j.val) = ((Fr.F.mid v j).val : ℤ))
    (hPHI : Seg μ PHI Fr.F.Φ)
    (hDEC : ∀ c < Fr.F.nOut, ∀ m : Fin Fr.F.nMid,
      μ (DEC + c * Fr.F.nMid + m.val) = ((Fr.dec c m).val : ℤ))
    (hP : Sr2h2qcgrPtsAt Fr P1 μ) (hL : Sr2h2qcgrLAt Fr sub R1 R2 LO LV DN μ)
    (hQ : Sr2h2qcgrQAt (sr2h2qcgrpGx Fr sub orig) Q μ)
    (hx : 3 ≤ AX) (hx1 : μ (AX - 1) = (E.ctx.RAW_OUT : ℤ)) (hx2 : μ (AX - 2) = (nPools : ℤ))
    (hx3 : μ (AX - 3) = (ORIG : ℤ)) (b : Fin Fr.F.nOut) :
    ((sr2h2qcgrpGx Fr sub orig).binRec
      (sr2h2qcgrpAb Fr sub orig SUB ROW MID PHI DEC P1 Q ORIG POOL_IN AX LO LV DN img hb)
      b).InMem μ := by
  obtain ⟨-, -, -, -, -, -, -, -, hLO, hLV, hDN⟩ := hL b b.isLt
  refine ⟨⟨sr2h2qcgrBinCsr Fr sub b (sr2h2qCsrAt hE μ hst) (LO b) (LV b) hLO hLV, rfl, rfl,
    sr2h2qcgrm_lOff_tot Fr sub b, sr2h2qcgrp_lrange Fr sub b (LV b) hLV⟩,
    fun i j => ?_, hSUB, fun v a => ⟨(hP v a).2.1, hROW v a, (hP v a).2.2⟩, hMID,
    fun k hk => ?_, fun m => hDEC b b.isLt m, fun q => hQ.2 b q, fun r => ?_, hPHI, hx, hx1,
    hx2, hx3, hORIG⟩
  · exact (hst _ (sr2h2qcgrp_st_T hE i j)).trans (hE.hTm i j)
  · have hd : sr2h2qcgrDon Fr sub b.val =
        ((sr2h2qcgrpGx Fr sub orig).donors b).map fun x => x.1.val * E.x.n + x.2.val :=
      sr2h2qcgrm_don_eq Fr sub b
    obtain ⟨hk', e1, e2⟩ := sr2h2qcgrp_don_get hd k hk
    obtain ⟨d1, d2⟩ := hDN k hk'
    refine ⟨d1.trans ?_, d2.trans ?_⟩
    · rw [e1]; rfl
    · rw [e2]; rfl
  · obtain ⟨a1, a2, a3⟩ := sr2h2qcgrp_st_R hE r
    obtain ⟨e1, e2, e3⟩ := hE.hreads r
    exact ⟨(hst _ a1).trans e1, (hst _ a2).trans e2, (hst _ a3).trans e3⟩

end InMem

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
# Hub planner core, stage G RAM: regions, agreement and arena bounds (`ModSr2Hub2PlanQCoreGRPostR`)

Prefix `sr2h2qcgrp`. For `sr2h2qcgr_post`:
* `sr2h2qcgrp_subAt`, `sr2h2qcgrp_frmAt`: the region A and C tables at a memory that agrees on
  the region, at the header values read in the stage memory;
* `sr2h2qcgrp_agree`: a memory that agrees with the post memory on the core's region
  (`Sr2h2qAgree`) agrees with the static block, with the pass-P..Q memory on `[BASE + 5, RC)`
  and `[RF, R3)`, and with the post memory on the AUX cells;
* `sr2h2qcgrp_bnd`: the arena bounds of a bin.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Region A at an agreeing memory. -/
theorem sr2h2qcgrp_subAt {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools}
    {μ μ'' : ℕ → ℤ} {BASE RA SUB ORIG : ℕ}
    (h : Sr2h2qcLoc (Sr2h2qcSubAt A (BASE + 5)) μ (BASE + 5) RA)
    (eSUB : μ (BASE + 6) = (SUB : ℤ)) (eORIG : μ (BASE + 8) = (ORIG : ℤ))
    (hag : ∀ a, BASE + 5 ≤ a → a < RA → μ'' a = μ a) :
    (∀ j : Fin E.x.n, μ'' (SUB + j.val) = ((A.sub j).val : ℤ)) ∧
      ∀ s : Fin A.nSub, μ'' (ORIG + s.val) = ((A.orig s).val : ℤ) := by
  obtain ⟨S1, -, O1, -, h1, -, h3, -, -, -⟩ := sr2h2qcgra_junk h
  obtain ⟨-, i1, -⟩ := sr2h2qcgra_in (by positivity) h1
  obtain ⟨-, i3, -⟩ := sr2h2qcgra_in (by positivity) h3
  obtain ⟨S2, -, O2, -, g1, -, g3, gs, -, go⟩ := h μ'' hag
  rw [hag _ (by omega) i1, show BASE + 5 + 1 = BASE + 6 by omega, eSUB] at g1
  rw [hag _ (by omega) i3, show BASE + 5 + 3 = BASE + 8 by omega, eORIG] at g3
  have e1 : S2 = SUB := by omega
  have e3 : O2 = ORIG := by omega
  subst e1 e3
  exact ⟨gs, go⟩

/-- Region C at an agreeing memory. -/
theorem sr2h2qcgrp_frmAt {E : Sr2PlanEnv} {nSub : ℕ} {Fr : Sr2hpxFr E nSub} {μ μ'' : ℕ → ℤ}
    {RB RC FRM DEC ROW MID PHI : ℕ} (h : Sr2h2qcLoc (Sr2h2qcFrmAt Fr RB) μ RB RC)
    (eFRM : μ RB = (FRM : ℤ)) (eDEC : μ (RB + 1) = (DEC : ℤ)) (eROW : μ (FRM + 6) = (ROW : ℤ))
    (eMID : μ (FRM + 7) = (MID : ℤ)) (ePHI : μ (FRM + 8) = (PHI : ℤ))
    (hag : ∀ a, RB ≤ a → a < RC → μ'' a = μ a) :
    (∀ (v : Fin E.x.n) (a : Fin nSub),
      μ'' (ROW + v.val * nSub + a.val) = ((Fr.F.row (v, a)).val : ℤ)) ∧
    (∀ (v j : Fin E.x.n), μ'' (MID + v.val * E.x.n + j.val) = ((Fr.F.mid v j).val : ℤ)) ∧
    Seg μ'' PHI Fr.F.Φ ∧
    (∀ c < Fr.F.nOut, ∀ m : Fin Fr.F.nMid,
      μ'' (DEC + c * Fr.F.nMid + m.val) = ((Fr.dec c m).val : ℤ)) := by
  obtain ⟨F1, D1, h0, h1, -, -, -, -, -, -, -, ⟨-, -, R1, M1, P1, -, -, -, -, -, -, -, -, h6,
    h7, h8, -, -, -, -, -, -, -, -⟩, -⟩ := sr2h2qcgra_junk h
  obtain ⟨-, i0, e0⟩ := sr2h2qcgra_in (by positivity) h0
  obtain ⟨-, i1, e1⟩ := sr2h2qcgra_in (by positivity) h1
  have eF : F1 = FRM := by rw [eFRM] at e0; omega
  subst eF
  obtain ⟨j6, i6, -⟩ := sr2h2qcgra_in (by positivity) h6
  obtain ⟨j7, i7, -⟩ := sr2h2qcgra_in (by positivity) h7
  obtain ⟨j8, i8, -⟩ := sr2h2qcgra_in (by positivity) h8
  obtain ⟨F2, D2, g0, g1, -, -, -, -, -, -, -, ⟨-, -, R2, M2, P2, -, -, -, -, -, -, -, -, g6,
    g7, g8, -, -, -, -, -, grow, gmid, gphi⟩, gdec⟩ := h μ'' hag
  rw [hag _ le_rfl i0, eFRM] at g0
  rw [hag _ (by omega) i1, eDEC] at g1
  have eF2 : F2 = F1 := by omega
  have eD2 : D2 = DEC := by omega
  subst eF2 eD2
  rw [hag _ j6 i6, eROW] at g6
  rw [hag _ j7 i7, eMID] at g7
  rw [hag _ j8 i8, ePHI] at g8
  have eR : R2 = ROW := by omega
  have eM : M2 = MID := by omega
  have eP : P2 = PHI := by omega
  subst eR eM eP
  exact ⟨grow, gmid, gphi, gdec⟩

/-- **Agreement.** -/
theorem sr2h2qcgrp_agree {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hE : Sr2PlanEnv.Ok N0 kT planNeed E) {μ0 μ3 μ4 μ'' : ℕ → ℤ}
    {BASE FREE0 PEND RC RF R3 : ℕ}
    (hpst : ∀ a, E.tallyStatic a → μ0 a = E.μ2 a) (hBASE : E.PLAN_SCR ≤ BASE)
    (hlow : ∀ a < BASE, μ3 a = μ0 a) (hB5 : BASE + 5 ≤ RC) (hRC : RC ≤ FREE0) (hPF : PEND ≤ RF) (hCF : RC ≤ RF)
    (hFR : RF ≤ R3)
    (wk : ∀ a < R3, ¬ (E.ctx.BDESC_BASE ≤ a ∧ a < E.ctx.RDESC_BASE) →
      ¬ (BASE ≤ a ∧ a < BASE + 5) → μ4 a = μ3 a)
    (hag : Sr2h2qAgree E BASE FREE0 PEND (R3 + 3) μ4 μ'') :
    (∀ a, a < E.ctx.TALLY_CTX → μ'' a = E.μ2 a) ∧
    (∀ a, BASE + 5 ≤ a → a < RC → μ'' a = μ3 a) ∧
    (∀ a, RF ≤ a → a < R3 → μ'' a = μ3 a) ∧
    (∀ a, R3 ≤ a → a < R3 + 3 → μ'' a = μ4 a) := by
  obtain ⟨ag1, -, ag3, ag4⟩ := hag
  have l1 := hE.hl1; have l2 := hE.hl2; have l3 := hE.hl3; have l4 := hE.hl4
  have l5 := hE.hl5; have l6 := hE.hl6; have l7 := hE.hl7
  unfold sr2hbTallyLo at ag1
  refine ⟨fun a ha => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ag4 a (by omega) h2⟩
  · rw [ag1 a (by omega), wk a (by omega) (by omega) (by omega), hlow a (by omega)]
    exact hpst a ((hE.hstat a).2 (by omega))
  · rw [ag3 a (by omega) (by omega), wk a (by omega) (by omega) (by omega)]
  · rw [ag4 a (by omega) (by omega), wk a (by omega) (by omega) (by omega)]

/-- **The arena bounds of a bin.** -/
theorem sr2h2qcgrp_bnd {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hE : Sr2PlanEnv.Ok N0 kT planNeed E) {nSub : ℕ} (Fr : Sr2hpxFr E nSub)
    {nQ nD tL SUB ROW MID PHI DEC P1 LO LV DN Q qs b BASE RA RC R1 R2 R3 : ℕ}
    (hBASE : E.PLAN_SCR ≤ BASE) (hB5 : BASE + 5 ≤ RA) (hA : SUB + E.x.n ≤ RA) (hAC : RA ≤ RC)
    (hROW : ROW + E.x.n * nSub ≤ RC) (hMID : MID + E.x.n * E.x.n ≤ RC)
    (hPHI : PHI + Fr.F.dims.ACU * Fr.F.dims.ABU * Fr.F.dims.CU ≤ RC)
    (hDEC : DEC + b * Fr.F.nMid + Fr.F.nMid ≤ RC) (hCF : RC ≤ P1)
    (h1 : P1 + 3 * (E.x.n * nSub) ≤ R1) (h12 : R1 ≤ LO) (hLO : LO + E.x.n * E.x.n + 1 ≤ LV)
    (hLV : LV + tL ≤ DN) (hDN : DN + 2 * nD ≤ R2) (hR2 : R2 = Q)
    (h3 : Q + Fr.F.nOut + 1 + 2 * (E.R * nSub) ≤ R3) (hq : qs + nQ ≤ E.R * nSub)
    (hsp : sr2h2qcgrIp Fr (R3 + 3) + 2 * (E.R * nSub) ≤ E.lim.space) :
    Sr2h2qcgrpBnd Fr nQ nD tL SUB ROW MID PHI DEC P1 LO LV DN Q qs (R3 + 3) b := by
  have c := hE.hcsrLay
  have l1 := hE.hl1; have l2 := hE.hl2; have l3 := hE.hl3; have l4 := hE.hl4
  have l5 := hE.hl5; have l6 := hE.hl6; have l7 := hE.hl7
  have hRn := hE.hRn
  subst hR2
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage G RAM: the post (`ModSr2Hub2PlanQCoreGRPost`)

Prefix `sr2h2qcgrp`. **`sr2h2qcgr_post_done : type_of% @sr2h2qcgr_post`**: the pass tables and
pass W's words give `Sr2h2qcgRaw` with the address record `sr2h2qcgrpAb` (ModSr2Hub2PlanQCoreGRPostL).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcgrp_ip_ge {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub) (AX : ℕ) :
    AX ≤ sr2h2qcgrIp Fr AX := by
  unfold sr2h2qcgrIp sr2h2qcgrZO sr2h2qcgrYO sr2h2qcgrXO sr2h2qcgrPO
  omega

theorem sr2h2qcgrp_don_len {E : Sr2PlanEnv} {nSub nPools : ℕ} (Fr : Sr2hpxFr E nSub)
    (sub : Fin E.x.n → Fin nSub) (orig : Fin nSub → Fin nPools) (b : Fin Fr.F.nOut) :
    (sr2h2qcgrDon Fr sub b.val).length = ((sr2h2qcgrpGx Fr sub orig).donors b).length := by
  have hd : sr2h2qcgrDon Fr sub b.val =
      ((sr2h2qcgrpGx Fr sub orig).donors b).map fun x => x.1.val * E.x.n + x.2.val :=
    sr2h2qcgrm_don_eq Fr sub b
  rw [hd, List.length_map]

theorem sr2h2qcgrp_qs_len {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hpGeo E nPools)
    (b : Fin G.nOuter) :
    sr2h2qcgrQs G (b.val + 1) - sr2h2qcgrQs G b.val = (G.qList b).length := by
  rw [sr2h2qcgrm_qs_succ]; omega

/-- **The post over a frame variable.** -/
theorem sr2h2qcgrp_core {N0 : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hE : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E) {nPools POOL_IN BASE : ℕ}
    {μ0 μ3 μ4 : ℕ → ℤ} {A : Sr2h2qcSub E nPools} {Fr : Sr2hpxFr E A.nSub} {nPc : ℕ}
    {pcs : Fin nPc → Sr2hp2PcG E A.nSub Fr.F.nOut}
    {Tb : Sr2h2qcTabD (⟨sr2hpxGeo Fr A.sub A.orig 0 Fin.elim0, nPc, pcs⟩ : Sr2hp2Geo E nPools)}
    {RA RB RC RF R1 R2 R3 : ℕ} {LO LV DN : ℕ → ℕ} {SUB ORIG FRM DEC ROW MID PHI : ℕ}
    (hpst : ∀ a, E.tallyStatic a → μ0 a = E.μ2 a) (hBASE : E.PLAN_SCR ≤ BASE)
    (hlow : ∀ a < BASE, μ3 a = μ0 a) (hB5 : BASE + 5 ≤ RA)
    (hSA : Sr2h2qcLoc (Sr2h2qcSubAt A (BASE + 5)) μ3 (BASE + 5) RA) (hAB : RA ≤ RB)
    (hBC : RB ≤ RC) (hFrm : Sr2h2qcLoc (Sr2h2qcFrmAt Fr RB) μ3 RB RC)
    (hlen : Fr.F.Φ.length = Fr.F.dims.ACU * Fr.F.dims.ABU * Fr.F.dims.CU)
    (hbinΦ : ∀ x ∈ Fr.F.Φ, x = 0 ∨ x = 1)
    (hpos : 0 < Fr.F.dims.ACU ∧ 0 < Fr.F.dims.ABU ∧ 0 < Fr.F.dims.CU)
    (hCF0 : RC ≤ Tb.FREE0) (hFP : Tb.FREE0 ≤ Tb.PEND) (hPF : Tb.PEND ≤ RF)
    (h1 : RF + 3 * (E.x.n * A.nSub) ≤ R1) (h12 : R1 ≤ R2)
    (h3 : R2 + Fr.F.nOut + 1 + 2 * (E.R * A.nSub) ≤ R3)
    (hP : Sr2h2qcLoc (Sr2h2qcgrPtsAt Fr RF) μ3 RF R1)
    (hL : Sr2h2qcLoc (Sr2h2qcgrLAt Fr A.sub R1 R2 LO LV DN) μ3 R1 R2)
    (hQ : Sr2h2qcLoc (Sr2h2qcgrQAt (sr2h2qcgrpGx Fr A.sub A.orig) R2) μ3 R2 R3)
    (eSUB : μ3 (BASE + 6) = (SUB : ℤ)) (eORIG : μ3 (BASE + 8) = (ORIG : ℤ))
    (eFRM : μ3 RB = (FRM : ℤ)) (eDEC : μ3 (RB + 1) = (DEC : ℤ)) (eROW : μ3 (FRM + 6) = (ROW : ℤ))
    (eMID : μ3 (FRM + 7) = (MID : ℤ)) (ePHI : μ3 (FRM + 8) = (PHI : ℤ))
    (wk : ∀ a < R3, ¬ (E.ctx.BDESC_BASE ≤ a ∧ a < E.ctx.RDESC_BASE) →
      ¬ (BASE ≤ a ∧ a < BASE + 5) → μ4 a = μ3 a)
    (w0 : μ4 R3 = (ORIG : ℤ)) (w1 : μ4 (R3 + 1) = (nPools : ℤ))
    (w2 : μ4 (R3 + 2) = (E.ctx.RAW_OUT : ℤ))
    (wd : ∀ b < Fr.F.nOut, ∀ j < srRootBinDescStride,
      μ4 (E.ctx.BDESC_BASE + b * srRootBinDescStride + j) =
        (sr2h2qcgrWords Fr SUB ROW MID PHI DEC RF (LO b) (LV b) (DN b)
          (sr2h2qcgrDon Fr A.sub b).length R2
          (sr2h2qcgrQs (sr2h2qcgrpGx Fr A.sub A.orig) b)
          (sr2h2qcgrQs (sr2h2qcgrpGx Fr A.sub A.orig) (b + 1) -
            sr2h2qcgrQs (sr2h2qcgrpGx Fr A.sub A.orig) b) (R3 + 3) b).getD j 0)
    (r0 : μ4 BASE = (Fr.F.nOut : ℤ)) (r1 : μ4 (BASE + 1) = (nPc : ℤ))
    (r2 : μ4 (BASE + 2) = (Tb.PTS : ℤ)) (r3 : μ4 (BASE + 3) = (Tb.FREE0 : ℤ))
    (r4 : μ4 (BASE + 4) = ((R3 + 3 : ℕ) : ℤ))
    (hsp : sr2h2qcgrIp Fr (R3 + 3) + 2 * (E.R * A.nSub) ≤ E.lim.space) :
    Sr2h2qcgRaw E ⟨sr2hpxGeo Fr A.sub A.orig 0 Fin.elim0, nPc, pcs⟩ Tb POOL_IN BASE
      (sr2h2qcgrIp Fr (R3 + 3)) μ4 := by
  have hA := sr2h2qcgra_regA hSA eSUB
  have hsub : 0 < A.nSub := Nat.lt_of_le_of_lt (Nat.zero_le _) (A.sub ⟨0, A.hn⟩).isLt
  have hΦp : 0 < Fr.F.Φ.length := by
    rw [hlen]; exact Nat.mul_pos (Nat.mul_pos hpos.1 hpos.2.1) hpos.2.2
  obtain ⟨cR, cM, cP, cD⟩ :=
    sr2h2qcgra_regC hFrm hsub A.hn hbinΦ hΦp eFRM eDEC eROW eMID ePHI
  have hL3 := sr2h2qc_loc_now hL
  have hb : ∀ b : Fin Fr.F.nOut, Sr2h2qcgrpBnd Fr
      ((sr2h2qcgrpGx Fr A.sub A.orig).qList b).length
      ((sr2h2qcgrpGx Fr A.sub A.orig).donors b).length
      ((sr2h2qcgrpGx Fr A.sub A.orig).totalL b) SUB ROW MID PHI DEC RF (LO b) (LV b) (DN b) R2
      (sr2h2qcgrQs (sr2h2qcgrpGx Fr A.sub A.orig) b) (R3 + 3) b := by
    intro b
    obtain ⟨-, -, -, -, b1, b2, b3, b4, -, -, -⟩ := hL3 b b.isLt
    have tl : sr2h2qcgrLOff Fr A.sub b.val (E.x.n * E.x.n) =
        (sr2h2qcgrpGx Fr A.sub A.orig).totalL b := sr2h2qcgrm_lOff_tot Fr A.sub b
    rw [tl] at b3
    rw [sr2h2qcgrp_don_len Fr A.sub A.orig b] at b4
    have hq : sr2h2qcgrQs (sr2h2qcgrpGx Fr A.sub A.orig) b.val +
        ((sr2h2qcgrpGx Fr A.sub A.orig).qList b).length ≤ E.R * A.nSub :=
      sr2h2qcgrm_qs_le (sr2h2qcgrpGx Fr A.sub A.orig) b
    exact sr2h2qcgrp_bnd hE Fr hBASE hB5 hA (by omega) cR cM (by rw [← hlen]; exact cP)
      (cD b b.isLt) (by omega) h1 (by omega) b2 b3 b4 rfl h3 hq hsp
  have hRC : RC ≤ RF := by omega
  have hFR : RF ≤ R3 := by omega
  refine ⟨sr2h2qcgrpAb Fr A.sub A.orig SUB ROW MID PHI DEC RF R2 ORIG POOL_IN (R3 + 3) LO LV DN
    μ4 hb, rfl, r0, r1, r2, r3, r4, (show Tb.PEND ≤ R3 + 3 by omega), sr2h2qcgrp_ip_ge Fr _, fun μ'' hag b => ?_,
    fun b j => ?_, fun b => rfl, fun b => le_rfl⟩
  · obtain ⟨g1, g2, g3, g4⟩ := sr2h2qcgrp_agree hE hpst hBASE hlow (by omega) hCF0
      (by omega) hRC hFR wk hag
    obtain ⟨hSUB, hORIG⟩ := sr2h2qcgrp_subAt hSA eSUB eORIG
      fun a h1 h2 => g2 a h1 (by omega)
    obtain ⟨hROW, hMID, hPHI, hDEC⟩ := sr2h2qcgrp_frmAt hFrm eFRM eDEC eROW eMID ePHI
      fun a h1 h2 => g2 a (by omega) h2
    refine sr2h2qcgrp_inMem hE Fr A.sub A.orig (fun a ha => g1 a ha) hSUB hORIG hROW hMID
      hPHI hDEC (hP μ'' fun a h1 h2 => g3 a h1 (by omega))
      (hL μ'' fun a h1 h2 => g3 a (by omega) (by omega))
      (hQ μ'' fun a h1 h2 => g3 a (by omega) h2) (by omega) ?_ ?_ ?_ b
    · rw [show R3 + 3 - 1 = R3 + 2 by omega, g4 _ (by omega) (by omega), w2]
    · rw [show R3 + 3 - 2 = R3 + 1 by omega, g4 _ (by omega) (by omega), w1]
    · rw [show R3 + 3 - 3 = R3 by omega, g4 _ le_rfl (by omega), w0]
  · rw [wd b.val b.isLt j.val j.isLt, sr2h2qcgrp_don_len Fr A.sub A.orig b,
      sr2h2qcgrp_qs_len (sr2h2qcgrpGx Fr A.sub A.orig) b]
    rfl

/-- **The post** (`sr2h2qcgr_post`). -/
theorem sr2h2qcgr_post_done : stub_pi% @sr2h2qcgr_post.stmt := by
  intro M hM N0 planNeed E hE d nPools POOL_IN BASE p μ0 μ3 μ4 hpre hBASE TF RA RB RC RD RE RF R1
    R2 R3 LO LV DN A φ Fr ξ Tb SUB ORIG FRM DEC ROW MID PHI hctx h1 h12 h3 hP hL hQ eSUB eORIG
    eFRM eDEC eROW eMID ePHI wk w0 w1 w2 wd r0 r1 r2 r3 r4 hsp
  obtain ⟨⟨⟨⟨⟨⟨hlow, -, hB5, hSA⟩, hAB, -, -⟩, hBC, hOK, -, hFrm⟩, hCD, -⟩, hDE, -, -⟩, hEF,
    hTabs⟩ := hctx
  obtain ⟨-, -, -, -, t4, t5, -, -, -, t10, t11, -⟩ := hTabs
  have hfo := sr2h2qcgrm_frOK (hOK ξ)
  exact sr2h2qcgrp_core (Fr := { Fr with ξ := ξ }) hE hpre.2.2.2.1 hBASE hlow hB5 hSA hAB hBC
    hFrm hfo.lenΦ hfo.binΦ ⟨hfo.pos.2.2.2.1, hfo.pos.2.2.2.2.1, hfo.pos.2.2.2.2.2⟩ (by omega)
    (le_trans (Nat.le_add_right _ _) t10) t11 h1 h12 h3 hP hL hQ eSUB eORIG eFRM eDEC eROW eMID
    ePHI wk w0 w1 w2 wd r0 r1 r2 r3 r4 hsp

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
# Hub planner core, stage G RAM, pass L: the word scan (`ModSr2Hub2PlanQCoreGRLS`)

Prefix `sr2h2qcgrl`. `sr2h2qcgrlScan` (args `0 LVAL, 1 p, 2 e, 3 Q, 4 DST, 5 k`) copies the words
`x = LVAL[t]`, `p ≤ t < e`, with `0 ≤ x < Q`, in order, to `DST[k], DST[k+1], …`, and returns the
new `k` (`sr2h2qcgrl_scan_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A word in `[0, Q)`. -/
def sr2h2qcgrlIn (Q : ℕ) (x : ℤ) : Bool := decide (0 ≤ x ∧ x < (Q : ℤ))

/-- The in-range words among the `i` words from `A`. -/
def sr2h2qcgrlF (μ : ℕ → ℤ) (A Q i : ℕ) : List ℤ :=
  ((List.range i).map fun t => μ (A + t)).filter (sr2h2qcgrlIn Q)

theorem sr2h2qcgrl_F_succ (μ : ℕ → ℤ) (A Q i : ℕ) :
    sr2h2qcgrlF μ A Q (i + 1) = sr2h2qcgrlF μ A Q i ++
      (if sr2h2qcgrlIn Q (μ (A + i)) then [μ (A + i)] else []) := by
  unfold sr2h2qcgrlF
  rw [List.range_succ, List.map_append, List.filter_append]
  congr 1
  simp only [List.map_cons, List.map_nil]
  by_cases h : sr2h2qcgrlIn Q (μ (A + i)) = true <;> simp [h]

theorem sr2h2qcgrl_F_len (μ : ℕ → ℤ) (A Q i : ℕ) : (sr2h2qcgrlF μ A Q i).length ≤ i := by
  unfold sr2h2qcgrlF
  exact (List.length_filter_le _ _).trans (by simp)

/-- The scan. -/
def sr2h2qcgrlScan : Stmt :=
  .while (v 1 <' v 2)
    (.set 6 (M (v 0 +' v 1)) ;;
     .ite (v 6 <' k 0) .skip
       (.ite (v 6 <' v 3) (.store (v 4 +' v 5) (v 6) ;; .set 5 (v 5 +' k 1)) .skip) ;;
     .set 1 (v 1 +' k 1)) ;;
  .set 0 (v 5)

/-- Time of the scan of `m` words. -/
def sr2h2qcgrlScanT (m : ℕ) : ℕ := 40 * m + 10

/-- **The scan.** -/
theorem sr2h2qcgrl_scan_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {LVAL p e Q DST k : ℕ} (hpe : p ≤ e) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hQ : (Q : ℤ) ≤ lim.word) (hrd : LVAL + e ≤ DST) (hsp : DST + k + (e - p) ≤ lim.space) :
    Ends lim P d sr2h2qcgrlScan ⟨frame [(LVAL : ℤ), (p : ℤ), (e : ℤ), (Q : ℤ), (DST : ℤ), (k : ℤ)],
      μ⟩ (sr2h2qcgrlScanT (e - p)) fun σ =>
      σ.loc 0 = ((k + (sr2h2qcgrlF μ (LVAL + p) Q (e - p)).length : ℕ) : ℤ) ∧
      (∀ t (ht : t < (sr2h2qcgrlF μ (LVAL + p) Q (e - p)).length),
        σ.mem (DST + k + t) = (sr2h2qcgrlF μ (LVAL + p) Q (e - p))[t]) ∧
      (∀ a, (a < DST + k ∨ DST + k + (sr2h2qcgrlF μ (LVAL + p) Q (e - p)).length ≤ a) →
        σ.mem a = μ a) := by
  have hsp0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  unfold sr2h2qcgrlScanT
  rw [← sr2h2q_frame_pad]
  refine Ends.pieceThen (T₁ := (e - p) * (3 + 1 + 34) + (3 + 1))
    (R := fun σ => ∃ (x : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [(LVAL : ℤ), (e : ℤ), (e : ℤ), (Q : ℤ),
      (DST : ℤ), ((k + (sr2h2qcgrlF μ (LVAL + p) Q (e - p)).length : ℕ) : ℤ), x], μ'⟩ ∧
      (∀ t (ht : t < (sr2h2qcgrlF μ (LVAL + p) Q (e - p)).length),
        μ' (DST + k + t) = (sr2h2qcgrlF μ (LVAL + p) Q (e - p))[t]) ∧
      (∀ a, (a < DST + k ∨ DST + k + (sr2h2qcgrlF μ (LVAL + p) Q (e - p)).length ≤ a) →
        μ' a = μ a))
    (Ends.whileConst (fun i σ => ∃ (x : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [(LVAL : ℤ),
        ((p + i : ℕ) : ℤ), (e : ℤ), (Q : ℤ), (DST : ℤ),
        ((k + (sr2h2qcgrlF μ (LVAL + p) Q i).length : ℕ) : ℤ), x], μ'⟩ ∧
        (∀ t (ht : t < (sr2h2qcgrlF μ (LVAL + p) Q i).length),
          μ' (DST + k + t) = (sr2h2qcgrlF μ (LVAL + p) Q i)[t]) ∧
        (∀ a, (a < DST + k ∨ DST + k + (sr2h2qcgrlF μ (LVAL + p) Q i).length ≤ a) → μ' a = μ a))
      (e - p) 34 ⟨0, μ, by simp [sr2h2qcgrlF], fun t ht => by simp [sr2h2qcgrlF] at ht,
        fun _ _ => rfl⟩ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)) ?_ (by omega)
  · rintro i _ hi ⟨x, μ', rfl, hval, hfr⟩
    have hlen := sr2h2qcgrl_F_len μ (LVAL + p) Q i
    have hX : μ' (LVAL + p + i) = μ (LVAL + p + i) := hfr _ (Or.inl (by omega))
    refine ⟨⟨trivial, trivial⟩, by simp; omega, ?_⟩
    have hX' : μ' ((LVAL : ℤ) + ((p + i : ℕ) : ℤ)).toNat = μ (LVAL + p + i) := by
      rw [show ((LVAL : ℤ) + ((p + i : ℕ) : ℤ)).toNat = LVAL + p + i by omega]; exact hX
    have hFs := sr2h2qcgrl_F_succ μ (LVAL + p) Q i
    have hX'' : μ' ((LVAL : ℤ) + ((p : ℤ) + (i : ℤ))).toNat = μ (LVAL + p + i) := by
      rw [show ((LVAL : ℤ) + ((p : ℤ) + (i : ℤ))).toNat = LVAL + p + i by omega]; exact hX
    light_set (μ (LVAL + p + i)) using hX', hX''
    light_if h1 h2 : μ (LVAL + p + i) < 0
    · have hn : sr2h2qcgrlIn Q (μ (LVAL + p + i)) = false := by
        simp [sr2h2qcgrlIn]; intro h; omega
      rw [hn, if_neg (by simp), List.append_nil] at hFs
      light_set ((p + (i + 1) : ℕ) : ℤ)
      refine ⟨μ (LVAL + p + i), μ', ?_, ?_, ?_⟩
      · simp [hFs]
      · intro t ht; simp only [hFs] at ht ⊢; exact hval t ht
      · intro a ha; simp only [hFs] at ha; exact hfr a ha
    · light_if h3 h4 : μ (LVAL + p + i) < (Q : ℤ)
      · have hy : sr2h2qcgrlIn Q (μ (LVAL + p + i)) = true := by
          simp [sr2h2qcgrlIn]; omega
        rw [hy, if_pos rfl] at hFs
        light_store (DST + (k + (sr2h2qcgrlF μ (LVAL + p) Q i).length)) (μ (LVAL + p + i))
        light_set ((k + (sr2h2qcgrlF μ (LVAL + p) Q i).length + 1 : ℕ) : ℤ)
        light_set ((p + (i + 1) : ℕ) : ℤ)
        refine ⟨μ (LVAL + p + i), Function.update μ' (DST + (k + (sr2h2qcgrlF μ (LVAL + p) Q i).length))
          (μ (LVAL + p + i)), ?_, ?_, ?_⟩
        · simp only [hFs, List.length_append, List.length_singleton, setLocal, Nat.add_assoc]
        · intro t ht
          simp only [hFs, List.length_append, List.length_singleton] at ht ⊢
          rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht' | rfl
          · rw [Function.update_of_ne (by omega), List.getElem_append_left ht']
            exact hval t ht'
          · rw [show DST + k + (sr2h2qcgrlF μ (LVAL + p) Q i).length =
              DST + (k + (sr2h2qcgrlF μ (LVAL + p) Q i).length) by omega, Function.update_self,
              List.getElem_append_right (by omega)]
            simp
        · intro a ha
          simp only [hFs, List.length_append, List.length_singleton] at ha
          rw [Function.update_of_ne (by omega)]
          exact hfr a (by omega)
      · have hn : sr2h2qcgrlIn Q (μ (LVAL + p + i)) = false := by
          simp [sr2h2qcgrlIn]; intro _; omega
        rw [hn, if_neg (by simp), List.append_nil] at hFs
        light_set ((p + (i + 1) : ℕ) : ℤ)
        refine ⟨μ (LVAL + p + i), μ', ?_, ?_, ?_⟩
        · simp [hFs]
        · intro t ht; simp only [hFs] at ht ⊢; exact hval t ht
        · intro a ha; simp only [hFs] at ha; exact hfr a ha
  · rintro _ ⟨x, μ', rfl, hval, hfr⟩
    have he : p + (e - p) = e := by omega
    rw [he] at *
    refine ⟨⟨trivial, trivial⟩, by simp, x, μ', rfl, hval, hfr⟩
  · rintro _ ⟨x, μ', rfl, hval, hfr⟩
    light_set ((k + (sr2h2qcgrlF μ (LVAL + p) Q (e - p)).length : ℕ) : ℤ)
    exact ⟨by simp, hval, hfr⟩

/-- **The scan** as a procedure. -/
theorem sr2h2qcgrl_scan_meets {lim : Limits} {P : Program} {iS d : ℕ}
    (hS : P[iS]? = some sr2h2qcgrlScan) {μ : ℕ → ℤ}
    {LVAL p e Q DST k : ℕ} (hpe : p ≤ e) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hQ : (Q : ℤ) ≤ lim.word) (hrd : LVAL + e ≤ DST) (hsp : DST + k + (e - p) ≤ lim.space) :
    Meets lim P iS d [(LVAL : ℤ), (p : ℤ), (e : ℤ), (Q : ℤ), (DST : ℤ), (k : ℤ)] μ
      (sr2h2qcgrlScanT (e - p)) fun r μ' =>
      r = ((k + (sr2h2qcgrlF μ (LVAL + p) Q (e - p)).length : ℕ) : ℤ) ∧
      (∀ t (ht : t < (sr2h2qcgrlF μ (LVAL + p) Q (e - p)).length),
        μ' (DST + k + t) = (sr2h2qcgrlF μ (LVAL + p) Q (e - p))[t]) ∧
      (∀ a, (a < DST + k ∨ DST + k + (sr2h2qcgrlF μ (LVAL + p) Q (e - p)).length ≤ a) →
        μ' a = μ a) :=
  Meets.of_body hS (sr2h2qcgrl_scan_ends hpe hsw hQ hrd hsp)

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
# Hub planner core, stage G RAM, pass L: the cells of one bin (`ModSr2Hub2PlanQCoreGRLC`)

Prefix `sr2h2qcgrl`. `sr2h2qcgrlCells iS` (args `0 n, 1 nSub, 2 SUB, 3 RF, 4 LOFF, 5 LVAL, 6 Q,
7 b, 8 LO, 9 LV`; locals `10 k, 11 v, 12 j`) runs over the cells `c = v·n + j` in row-major order.
It writes `LO[c] := k`, and for a kept cell (`OUTER[v·nSub + SUB[j]] = b`) it scans the root words
`LVAL[LOFF[c] .. LOFF[c+1])` into `LV[k ..]` (`sr2h2qcgrlScan` at `iS`). Then `LO[n²] := k`, and
it returns `k`. `sr2h2qcgrl_cells_meets` states the run on abstract data `Sr2h2qcgrlD`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The abstract data of one bin's cell pass. -/
structure Sr2h2qcgrlD where
  n : ℕ
  LVAL : ℕ
  Q : ℕ
  b : ℕ
  lo : ℕ → ℕ
  ou : ℕ → ℕ → ℕ
  μ : ℕ → ℤ

namespace Sr2h2qcgrlD

variable (D : Sr2h2qcgrlD)

/-- Cell `c` is kept. -/
def kp (c : ℕ) : Bool := decide (D.ou (c / D.n) (c % D.n) = D.b)

/-- The in-range root words of cell `c`. -/
def wd (c : ℕ) : List ℤ := sr2h2qcgrlF D.μ (D.LVAL + D.lo c) D.Q (D.lo (c + 1) - D.lo c)

/-- The length of cell `c` in the bin. -/
def ln (c : ℕ) : ℕ := if D.kp c then (D.wd c).length else 0

/-- The offsets. -/
def of (C : ℕ) : ℕ := ∑ c ∈ Finset.range C, D.ln c

theorem of_succ (C : ℕ) : D.of (C + 1) = D.of C + D.ln C := Finset.sum_range_succ _ _

theorem ln_le (c : ℕ) : D.ln c ≤ D.lo (c + 1) - D.lo c := by
  unfold ln; split_ifs
  · exact sr2h2qcgrl_F_len _ _ _ _
  · exact Nat.zero_le _

theorem of_le {C0 : ℕ} (hQ : ∀ c < C0, D.lo (c + 1) - D.lo c ≤ D.Q) :
    ∀ C ≤ C0, D.of C ≤ C * D.Q
  | 0, _ => by simp [of]
  | C + 1, hC => by
    rw [of_succ, Nat.succ_mul]
    have := of_le hQ C (by omega); have := D.ln_le C; have := hQ C (by omega); omega

theorem of_mono {C C' : ℕ} (h : C ≤ C') : D.of C ≤ D.of C' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- The memory after the cells below `C` (`μ0` the entry memory). -/
def Inv (μ0 : ℕ → ℤ) (LO LV C : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ c < C, μ' (LO + c) = (D.of c : ℤ)) ∧
  (∀ c < C, D.kp c = true → ∀ t (ht : t < (D.wd c).length),
    μ' (LV + D.of c + t) = (D.wd c)[t]) ∧
  (∀ a, (a < LO ∨ LO + C ≤ a) → (a < LV ∨ LV + D.of C ≤ a) → μ' a = μ0 a)

end Sr2h2qcgrlD

/-- The cell pass of one bin. -/
def sr2h2qcgrlCells (iS : ℕ) : Stmt :=
  .set 10 (k 0) ;; .set 12 (k 0) ;;
  .for 11 (v 0) (.for 12 (v 0)
    (.store (v 8 +' v 11 *' v 0 +' v 12) (v 10) ;;
     .ite (M (v 3 +' v 11 *' v 1 +' M (v 2 +' v 12)) =' v 7)
       (.call iS [v 5, M (v 4 +' v 11 *' v 0 +' v 12), M (v 4 +' v 11 *' v 0 +' v 12 +' k 1), v 6,
         v 9, v 10] 10)
       .skip)) ;;
  .store (v 8 +' v 0 *' v 0) (v 10) ;;
  .set 0 (v 10)

/-- Time of the cell pass. -/
def sr2h2qcgrlCellsT (n Q : ℕ) : ℕ := n * (n * (40 * Q + 128) + 14) + 40

theorem sr2h2qcgrl_F_congr {μ μ' : ℕ → ℤ} {A Q i : ℕ} (h : ∀ t < i, μ' (A + t) = μ (A + t)) :
    sr2h2qcgrlF μ' A Q i = sr2h2qcgrlF μ A Q i := by
  unfold sr2h2qcgrlF
  congr 1
  exact List.map_congr_left fun t ht => h t (List.mem_range.1 ht)

theorem sr2h2qcgrl_dm {v j n : ℕ} (hj : j < n) : (v * n + j) / n = v ∧ (v * n + j) % n = j := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem sr2h2qcgrl_cell_lt {v j n : ℕ} (hv : v < n) (hj : j < n) : v * n + j < n * n := by
  have := Nat.mul_le_mul_right n hv
  rw [Nat.succ_mul] at this; omega

set_option maxHeartbeats 8000000 in
/-- One round of the cell pass: the cell `c = vv·n + j`. -/
theorem sr2h2qcgrl_round {lim : Limits} {P : Program} {iS d : ℕ}
    (hS : P[iS]? = some sr2h2qcgrlScan)
    (hd : d < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hw : (100 : ℤ) ≤ lim.word)
    (D : Sr2h2qcgrlD) {μ : ℕ → ℤ} {nSub SUB RF LOFF LO LV : ℕ} (sub : ℕ → ℕ)
    (hsub : ∀ j < D.n, μ (SUB + j) = (sub j : ℤ))
    (hou : ∀ v < D.n, ∀ j < D.n,
      μ (RF + v * nSub + sub j) = (D.ou v j : ℤ) ∧ RF + v * nSub + sub j < LO)
    (hlo : ∀ c ≤ D.n * D.n, μ (LOFF + c) = (D.lo c : ℤ))
    (hmono : ∀ c < D.n * D.n, D.lo c ≤ D.lo (c + 1) ∧ D.lo (c + 1) ≤ D.lo (D.n * D.n))
    (hlen : ∀ c < D.n * D.n, D.lo (c + 1) - D.lo c ≤ D.Q)
    (hwd : ∀ a < D.LVAL + D.lo (D.n * D.n), μ a = D.μ a)
    (l1 : SUB + D.n ≤ LO) (l2 : LOFF + D.n * D.n < LO) (l3 : D.LVAL + D.lo (D.n * D.n) ≤ LO)
    (l4 : LO + D.n * D.n + 1 ≤ LV) (l5 : LV + D.n * D.n * D.Q ≤ lim.space)
    (hQw : (D.Q : ℤ) ≤ lim.word) (hlLO : ∀ c ≤ D.n * D.n, D.lo c ≤ D.lo (D.n * D.n)) {vv j : ℕ} (hv : vv < D.n) (hj : j < D.n) {μ'' : ℕ → ℤ}
    (hI1 : ∀ c < vv * D.n + j, μ'' (LO + c) = (D.of c : ℤ))
    (hI2 : ∀ c < vv * D.n + j, D.kp c = true → ∀ t (ht : t < (D.wd c).length),
      μ'' (LV + D.of c + t) = (D.wd c)[t])
    (hI3 : ∀ a, (a < LO ∨ LO + (vv * D.n + j) ≤ a) → (a < LV ∨ LV + D.of (vv * D.n + j) ≤ a) →
      μ'' a = μ a) :
    Ends lim P d
      (.store (v 8 +' v 11 *' v 0 +' v 12) (v 10) ;;
       .ite (M (v 3 +' v 11 *' v 1 +' M (v 2 +' v 12)) =' v 7)
         (.call iS [v 5, M (v 4 +' v 11 *' v 0 +' v 12), M (v 4 +' v 11 *' v 0 +' v 12 +' k 1),
           v 6, v 9, v 10] 10)
         .skip)
      ⟨frame [(D.n : ℤ), (nSub : ℤ), (SUB : ℤ), (RF : ℤ), (LOFF : ℤ), (D.LVAL : ℤ),
          (D.Q : ℤ), (D.b : ℤ), (LO : ℤ), (LV : ℤ), (D.of (vv * D.n + j) : ℤ), (vv : ℤ),
          (j : ℤ)], μ''⟩ (40 * D.Q + 120) fun σ' =>
      σ'.loc 12 = j ∧ ∃ μ3 : ℕ → ℤ,
        ({ σ' with loc := Function.update σ'.loc 12 ((j : ℤ) + 1) } : State) =
          ⟨frame [(D.n : ℤ), (nSub : ℤ), (SUB : ℤ), (RF : ℤ), (LOFF : ℤ), (D.LVAL : ℤ),
            (D.Q : ℤ), (D.b : ℤ), (LO : ℤ), (LV : ℤ), (D.of (vv * D.n + (j + 1)) : ℤ), (vv : ℤ),
            ((j + 1 : ℕ) : ℤ)], μ3⟩ ∧ D.Inv μ LO LV (vv * D.n + (j + 1)) μ3 := by
  set c := vv * D.n + j with hc
  have hcn : c < D.n * D.n := sr2h2qcgrl_cell_lt hv hj
  have hcd := sr2h2qcgrl_dm (v := vv) hj
  rw [← hc] at hcd
  have hc1 : vv * D.n + (j + 1) = c + 1 := by omega
  rw [hc1]
  have hofc := D.of_le hlen c hcn.le
  have hQc : c * D.Q + D.Q ≤ D.n * D.n * D.Q := by
    have := Nat.mul_le_mul_right D.Q (show c + 1 ≤ D.n * D.n from hcn)
    rwa [Nat.add_one_mul] at this
  have hlc := hlen c hcn
  have hsucc := D.of_succ c
  have hlnc := D.ln_le c
  have hlo1 := hmono c hcn
  have hlS : D.LVAL + D.lo (c + 1) ≤ LO := by omega
  have hcZ : (vv : ℤ) * (D.n : ℤ) = (c : ℤ) - (j : ℤ) := by rw [hc]; push_cast; ring
  have hsj := hsub j hj
  obtain ⟨hoj, hojlt⟩ := hou vv hv j hj
  have hZ2 : (vv : ℤ) * (nSub : ℤ) = ((vv * nSub : ℕ) : ℤ) := by push_cast; ring
  light_store (LO + c) (D.of c : ℤ) using hcZ
  generalize hμs : Function.update μ'' (LO + c) (D.of c : ℤ) = μs
  have hμsv : ∀ a, a ≠ LO + c → μs a = μ'' a := fun a ha => by
    rw [← hμs]; exact Function.update_of_ne ha _ _
  have hlow : ∀ a < LO, μs a = μ a := fun a ha => by
    rw [hμsv a (by omega)]; exact hI3 a (Or.inl ha) (Or.inl (by omega))
  have fS : μs ((SUB : ℤ) + (j : ℤ)).toNat = (sub j : ℤ) := by
    rw [show ((SUB : ℤ) + (j : ℤ)) = ((SUB + j : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast,
      hlow _ (by omega)]; exact hsj
  have fO : μs ((RF : ℤ) + (vv : ℤ) * (nSub : ℤ) + ((sub j : ℕ) : ℤ)).toNat = (D.ou vv j : ℤ) := by
    rw [show ((RF : ℤ) + (vv : ℤ) * (nSub : ℤ) + ((sub j : ℕ) : ℤ)) =
      ((RF + vv * nSub + sub j : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast,
      hlow _ hojlt]; exact hoj
  have fL0 : μs ((LOFF : ℤ) + (vv : ℤ) * (D.n : ℤ) + (j : ℤ)).toNat = (D.lo c : ℤ) := by
    rw [show ((LOFF : ℤ) + (vv : ℤ) * (D.n : ℤ) + (j : ℤ)) = ((LOFF + c : ℕ) : ℤ) by
      rw [hc]; push_cast; ring, Int.toNat_natCast, hlow _ (by omega)]; exact hlo c hcn.le
  have fL1 : μs ((LOFF : ℤ) + (vv : ℤ) * (D.n : ℤ) + (j : ℤ) + 1).toNat = (D.lo (c + 1) : ℤ) := by
    rw [show ((LOFF : ℤ) + (vv : ℤ) * (D.n : ℤ) + (j : ℤ) + 1) = ((LOFF + (c + 1) : ℕ) : ℤ) by
      rw [hc]; push_cast; ring, Int.toNat_natCast, hlow _ (by omega)]; exact hlo (c + 1) hcn
  have hkp : D.kp c = decide (D.ou vv j = D.b) := by
    unfold Sr2h2qcgrlD.kp; rw [hcd.1, hcd.2]
  have fS' : μs (SUB + j) = (sub j : ℤ) := by rw [hlow _ (by omega)]; exact hsj
  have fO' : μs (RF + vv * nSub + sub j) = (D.ou vv j : ℤ) := by rw [hlow _ hojlt]; exact hoj
  have fL0' : μs (LOFF + vv * D.n + j) = (D.lo c : ℤ) := by
    rw [hlow _ (by omega), show LOFF + vv * D.n + j = LOFF + c by omega]; exact hlo c hcn.le
  have fL1' : μs (LOFF + vv * D.n + j + 1) = (D.lo (c + 1) : ℤ) := by
    rw [hlow _ (by omega), show LOFF + vv * D.n + j + 1 = LOFF + (c + 1) by omega]
    exact hlo (c + 1) hcn
  light_if h1 h2 : D.ou vv j = D.b using fS, fO, fS', fO'
  · -- a kept cell
    unfold Sr2h2qcgrlD.ln at hsucc hlnc
    rw [hkp, decide_eq_true h1, if_pos rfl] at hsucc hlnc
    have hwdc : sr2h2qcgrlF μs (D.LVAL + D.lo c) D.Q (D.lo (c + 1) - D.lo c) = D.wd c := by
      unfold Sr2h2qcgrlD.wd
      exact sr2h2qcgrl_F_congr fun t ht => by rw [hlow _ (by omega), hwd _ (by omega)]
    have hcall := sr2h2qcgrl_scan_meets (d := d + 1) (μ := μs) (LVAL := D.LVAL) (p := D.lo c)
      (e := D.lo (c + 1)) (Q := D.Q) (DST := LV) (k := D.of c) hS hlo1.1 hsw hQw (by omega)
      (by omega)
    rw [hwdc] at hcall
    have tS : sr2h2qcgrlScanT (D.lo (c + 1) - D.lo c) = 40 * (D.lo (c + 1) - D.lo c) + 10 := rfl
    light_call hcall using fL0, fL1, fL0', fL1', tS with r μ3 ⟨rfl, hp, hq⟩
    refine ⟨by simp, μ3, ?_, fun c' hc' => ?_, fun c' hc' hk t ht => ?_, fun a ha1 ha2 => ?_⟩
    · simp [update_frame_setLocal, hsucc]
    · rw [hq _ (Or.inl (by omega))]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | rfl
      · rw [hμsv _ (by omega)]; exact hI1 c' h
      · rw [← hμs, Function.update_self]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | rfl
      · have h1' := D.of_mono (show c' + 1 ≤ c by omega)
        have h2' := D.of_succ c'
        unfold Sr2h2qcgrlD.ln at h2'; rw [if_pos hk] at h2'
        rw [hq _ (Or.inl (by omega)), hμsv _ (by omega)]; exact hI2 c' h hk t ht
      · exact hp t ht
    · rw [hq _ (by omega), hμsv _ (by omega)]; exact hI3 a (by omega) (by omega)
  · -- a cell of another bin
    have hnk : D.kp c = false := by rw [hkp]; exact decide_eq_false h2
    unfold Sr2h2qcgrlD.ln at hsucc
    rw [hnk, if_neg (by simp), Nat.add_zero] at hsucc
    light_skip
    refine ⟨by simp, μs, ?_, fun c' hc' => ?_, fun c' hc' hk t ht => ?_, fun a ha1 ha2 => ?_⟩
    · simp [update_frame_setLocal, hsucc]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | rfl
      · rw [hμsv _ (by omega)]; exact hI1 c' h
      · rw [← hμs, Function.update_self]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | rfl
      · have h1' := D.of_mono (show c' + 1 ≤ c by omega)
        have h2' := D.of_succ c'
        unfold Sr2h2qcgrlD.ln at h2'; rw [if_pos hk] at h2'
        rw [hμsv _ (by omega)]; exact hI2 c' h hk t ht
      · rw [hnk] at hk; exact absurd hk (by simp)
    · rw [hμsv _ (by omega)]; exact hI3 a (by omega) (by omega)

set_option maxHeartbeats 8000000 in
/-- **The cell pass of one bin.** -/
theorem sr2h2qcgrl_cells_meets {lim : Limits} {P : Program} {iS iC d : ℕ}
    (hS : P[iS]? = some sr2h2qcgrlScan) (hC : P[iC]? = some (sr2h2qcgrlCells iS))
    (hd : d < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hw : (100 : ℤ) ≤ lim.word)
    (D : Sr2h2qcgrlD) {μ : ℕ → ℤ} {nSub SUB RF LOFF LO LV : ℕ} (sub : ℕ → ℕ)
    (hsub : ∀ j < D.n, μ (SUB + j) = (sub j : ℤ))
    (hou : ∀ v < D.n, ∀ j < D.n,
      μ (RF + v * nSub + sub j) = (D.ou v j : ℤ) ∧ RF + v * nSub + sub j < LO)
    (hlo : ∀ c ≤ D.n * D.n, μ (LOFF + c) = (D.lo c : ℤ))
    (hmono : ∀ c < D.n * D.n, D.lo c ≤ D.lo (c + 1) ∧ D.lo (c + 1) ≤ D.lo (D.n * D.n))
    (hlen : ∀ c < D.n * D.n, D.lo (c + 1) - D.lo c ≤ D.Q)
    (hwd : ∀ a < D.LVAL + D.lo (D.n * D.n), μ a = D.μ a)
    (l1 : SUB + D.n ≤ LO) (l2 : LOFF + D.n * D.n < LO) (l3 : D.LVAL + D.lo (D.n * D.n) ≤ LO)
    (l4 : LO + D.n * D.n + 1 ≤ LV) (l5 : LV + D.n * D.n * D.Q ≤ lim.space)
    (hQw : (D.Q : ℤ) ≤ lim.word) :
    Meets lim P iC d [(D.n : ℤ), (nSub : ℤ), (SUB : ℤ), (RF : ℤ), (LOFF : ℤ), (D.LVAL : ℤ),
        (D.Q : ℤ), (D.b : ℤ), (LO : ℤ), (LV : ℤ)] μ (sr2h2qcgrlCellsT D.n D.Q) fun r μ' =>
      r = (D.of (D.n * D.n) : ℤ) ∧ (∀ c ≤ D.n * D.n, μ' (LO + c) = (D.of c : ℤ)) ∧
      (∀ c < D.n * D.n, D.kp c = true → ∀ t (ht : t < (D.wd c).length),
        μ' (LV + D.of c + t) = (D.wd c)[t]) ∧
      (∀ a, (a < LO ∨ LO + D.n * D.n + 1 ≤ a) → (a < LV ∨ LV + D.of (D.n * D.n) ≤ a) →
        μ' a = μ a) := by
  have hof := D.of_le hlen (D.n * D.n) le_rfl
  have hofn : ∀ c ≤ D.n * D.n, D.of c ≤ D.of (D.n * D.n) := fun c hc => D.of_mono hc
  have hnn : D.n * D.n < lim.space := by omega
  have hQs : D.n * D.n * D.Q ≤ lim.space := by omega
  have hlLO : ∀ c ≤ D.n * D.n, D.lo c ≤ D.lo (D.n * D.n) := fun c hc => by
    rcases Nat.lt_or_ge c (D.n * D.n) with h | h
    · exact (hmono c h).1.trans (hmono c h).2
    · rw [show c = D.n * D.n by omega]
  have hTT : D.n * (1 + (D.n * (40 * D.Q + 128) + 6) + 7) + 1 + 5 + 4 ≤
      D.n * (D.n * (40 * D.Q + 128) + 14) + 40 := by ring_nf; omega
  refine Meets.of_body hC ?_
  unfold sr2h2qcgrlCells sr2h2qcgrlCellsT
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  refine Ends.pieceThen (T₁ := D.n * (1 + (D.n * (40 * D.Q + 128) + 6) + 7) + 1 + 5)
    (R := fun σ => ∃ (jj : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [(D.n : ℤ), (nSub : ℤ), (SUB : ℤ), (RF : ℤ), (LOFF : ℤ), (D.LVAL : ℤ),
        (D.Q : ℤ), (D.b : ℤ), (LO : ℤ), (LV : ℤ), (D.of (D.n * D.n) : ℤ), (D.n : ℤ), jj], μ'⟩ ∧
      D.Inv μ LO LV (D.n * D.n) μ')
    (Ends.for (i := 11) (fun vv σ => ∃ (jj : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [(D.n : ℤ), (nSub : ℤ), (SUB : ℤ), (RF : ℤ), (LOFF : ℤ), (D.LVAL : ℤ),
        (D.Q : ℤ), (D.b : ℤ), (LO : ℤ), (LV : ℤ), (D.of (vv * D.n) : ℤ), (vv : ℤ), jj], μ'⟩ ∧
      D.Inv μ LO LV (vv * D.n) μ') D.n (D.n * (40 * D.Q + 128) + 6) ?_ ?_ ?_ ?_ (by omega)
      (by simp only [Expr.cost]; omega)) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨0, μ, ?_, fun c hc => by simp at hc, fun c hc => by simp at hc, fun a _ _ => rfl⟩
    simp [update_frame_setLocal, Sr2h2qcgrlD.of]
  · rintro vv _ hv - ⟨jj, μ', rfl, hinv⟩
    refine Ends.for (i := 12) (fun j σ => ∃ μ'' : ℕ → ℤ,
        σ = ⟨frame [(D.n : ℤ), (nSub : ℤ), (SUB : ℤ), (RF : ℤ), (LOFF : ℤ), (D.LVAL : ℤ),
          (D.Q : ℤ), (D.b : ℤ), (LO : ℤ), (LV : ℤ), (D.of (vv * D.n + j) : ℤ), (vv : ℤ),
          (j : ℤ)], μ''⟩ ∧ D.Inv μ LO LV (vv * D.n + j) μ'') D.n (40 * D.Q + 120) ?_ ?_ ?_ ?_
      (by omega) (le_of_eq (by simp only [Expr.cost]; ring))
    · exact ⟨μ', by simp [update_frame_setLocal], by simpa using hinv⟩
    · rintro j _ hj - ⟨μ'', rfl, hI1, hI2, hI3⟩
      exact sr2h2qcgrl_round hS hd hsw hw D sub hsub hou hlo hmono hlen hwd l1 l2 l3 l4 l5 hQw
        hlLO hv hj hI1 hI2 hI3
    · rintro _ - ⟨μ'', rfl, hI⟩
      refine ⟨by simp, (D.n : ℤ), μ'', ?_, ?_⟩
      · rw [Nat.add_one_mul]; simp [update_frame_setLocal]
      · rw [Nat.add_one_mul]; exact hI
    · rintro j _ - - ⟨μ'', rfl, -⟩; exact ⟨by simp, by simp⟩
  · rintro _ - ⟨jj, μ', rfl, hI⟩; exact ⟨jj, μ', rfl, hI⟩
  · rintro j _ - - ⟨jj, μ', rfl, -⟩; exact ⟨by simp, by simp⟩
  · rintro _ ⟨jj, μ', rfl, hI1, hI2, hI3⟩
    light_store (LO + D.n * D.n) (D.of (D.n * D.n) : ℤ)
    light_set (D.of (D.n * D.n) : ℤ)
    refine ⟨rfl, fun c hc => ?_, fun c hc hk t ht => ?_, fun a h1 h2 => ?_⟩ <;> dsimp only
    · rcases Nat.lt_or_ge c (D.n * D.n) with h | h
      · rw [Function.update_of_ne (by omega)]; exact hI1 c h
      · rw [show c = D.n * D.n by omega, Function.update_self]
    · have e1 := D.of_mono (show c + 1 ≤ D.n * D.n by omega)
      have e2 := D.of_succ c
      unfold Sr2h2qcgrlD.ln at e2; rw [if_pos hk] at e2
      rw [Function.update_of_ne (by omega)]
      exact hI2 c hc hk t ht
    · rw [Function.update_of_ne (by omega)]
      exact hI3 a (by omega) h2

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
# Hub planner core, stage G RAM, pass L: the donors of one bin (`ModSr2Hub2PlanQCoreGRLD`)

Prefix `sr2h2qcgrl`. `sr2h2qcgrlDon` (args `0 n, 1 LO, 2 DN`; locals `3 nd, 4 v, 5 j`) runs over the
cells `c = v·n + j` in row-major order and, when `LO[c] < LO[c+1]`, writes `v, j` at
`DN + 2·nd` and counts `nd`; it returns `nd` (`sr2h2qcgrl_don_meets`). `sr2h2qcgrl_flat` turns the
row-major nested filter of the spec into one filter over `range (n·n)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The nested row-major filter is the filter over all cells. -/
theorem sr2h2qcgrl_flat (p : ℕ → Bool) (n : ℕ) : ∀ m,
    (List.range m).flatMap (fun v => ((List.range n).filter fun j => p (v * n + j)).map
      (v * n + ·)) = (List.range (m * n)).filter p
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, sr2h2qcgrl_flat p n m, Nat.add_one_mul,
      List.range_add, List.filter_append, List.filter_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl

/-- The donor cells below `C`. -/
def sr2h2qcgrlDC (of : ℕ → ℕ) (C : ℕ) : List ℕ :=
  (List.range C).filter fun c => decide (of c < of (c + 1))

theorem sr2h2qcgrl_DC_succ (of : ℕ → ℕ) (C : ℕ) :
    sr2h2qcgrlDC of (C + 1) = sr2h2qcgrlDC of C ++
      (if of C < of (C + 1) then [C] else []) := by
  unfold sr2h2qcgrlDC
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : of C < of (C + 1) <;> simp [h]

theorem sr2h2qcgrl_DC_len (of : ℕ → ℕ) (C : ℕ) : (sr2h2qcgrlDC of C).length ≤ C := by
  unfold sr2h2qcgrlDC
  exact (List.length_filter_le _ _).trans (by simp)


/-- The donor pass. -/
def sr2h2qcgrlDon : Stmt :=
  .set 3 (k 0) ;; .set 5 (k 0) ;;
  .for 4 (v 0) (.for 5 (v 0)
    (.ite (M (v 1 +' v 4 *' v 0 +' v 5) <' M (v 1 +' v 4 *' v 0 +' v 5 +' k 1))
      (.store (v 2 +' v 3 +' v 3) (v 4) ;; .store (v 2 +' v 3 +' v 3 +' k 1) (v 5) ;;
        .set 3 (v 3 +' k 1))
      .skip)) ;;
  .set 0 (v 3)

/-- Time of the donor pass. -/
def sr2h2qcgrlDonT (n : ℕ) : ℕ := n * (n * 68 + 14) + 30

/-- The memory after the donors below `C`. -/
def sr2h2qcgrlDI (n : ℕ) (of : ℕ → ℕ) (μ0 : ℕ → ℤ) (DN C : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ t (ht : t < (sr2h2qcgrlDC of C).length),
    μ' (DN + 2 * t) = (((sr2h2qcgrlDC of C)[t] / n : ℕ) : ℤ) ∧
    μ' (DN + 2 * t + 1) = (((sr2h2qcgrlDC of C)[t] % n : ℕ) : ℤ)) ∧
  (∀ a, (a < DN ∨ DN + 2 * (sr2h2qcgrlDC of C).length ≤ a) → μ' a = μ0 a)

set_option maxHeartbeats 4000000 in
/-- One round of the donor pass. -/
theorem sr2h2qcgrl_don_round {lim : Limits} {P : Program} {d : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) {n LO DN : ℕ} (of : ℕ → ℕ) {μ : ℕ → ℤ}
    (hof : ∀ c ≤ n * n, μ (LO + c) = (of c : ℤ)) (l1 : LO + n * n < DN)
    (l2 : DN + 2 * (n * n) ≤ lim.space) {vv j : ℕ} (hv : vv < n) (hj : j < n) {μ'' : ℕ → ℤ}
    (hI : sr2h2qcgrlDI n of μ DN (vv * n + j) μ'') :
    Ends lim P d
      (.ite (M (v 1 +' v 4 *' v 0 +' v 5) <' M (v 1 +' v 4 *' v 0 +' v 5 +' k 1))
        (.store (v 2 +' v 3 +' v 3) (v 4) ;; .store (v 2 +' v 3 +' v 3 +' k 1) (v 5) ;;
          .set 3 (v 3 +' k 1))
        .skip)
      ⟨frame [(n : ℤ), (LO : ℤ), (DN : ℤ),
        ((sr2h2qcgrlDC of (vv * n + j)).length : ℤ), (vv : ℤ), (j : ℤ)], μ''⟩ 60 fun σ' =>
      σ'.loc 5 = j ∧ ∃ μ3 : ℕ → ℤ,
        ({ σ' with loc := Function.update σ'.loc 5 ((j : ℤ) + 1) } : State) =
          ⟨frame [(n : ℤ), (LO : ℤ), (DN : ℤ),
            ((sr2h2qcgrlDC of (vv * n + (j + 1))).length : ℤ), (vv : ℤ),
            ((j + 1 : ℕ) : ℤ)], μ3⟩ ∧ sr2h2qcgrlDI n of μ DN (vv * n + (j + 1)) μ3 := by
  set c := vv * n + j with hc
  have hcn : c < n * n := sr2h2qcgrl_cell_lt hv hj
  have hcd := sr2h2qcgrl_dm (v := vv) hj
  rw [← hc] at hcd
  have hc1 : vv * n + (j + 1) = c + 1 := by omega
  rw [hc1]
  have hcZ : (vv : ℤ) * (n : ℤ) = (c : ℤ) - (j : ℤ) := by rw [hc]; push_cast; ring
  have hlen := sr2h2qcgrl_DC_len of c
  have hsucc := sr2h2qcgrl_DC_succ of c
  obtain ⟨hI1, hI2⟩ := hI
  have fA : μ'' ((LO : ℤ) + (vv : ℤ) * (n : ℤ) + (j : ℤ)).toNat = (of c : ℤ) := by
    rw [show ((LO : ℤ) + (vv : ℤ) * (n : ℤ) + (j : ℤ)) = ((LO + c : ℕ) : ℤ) by
      rw [hc]; push_cast; ring, Int.toNat_natCast, hI2 _ (Or.inl (by omega))]
    exact hof c hcn.le
  have fB : μ'' ((LO : ℤ) + (vv : ℤ) * (n : ℤ) + (j : ℤ) + 1).toNat = (of (c + 1) : ℤ) := by
    rw [show ((LO : ℤ) + (vv : ℤ) * (n : ℤ) + (j : ℤ) + 1) = ((LO + (c + 1) : ℕ) : ℤ) by
      rw [hc]; push_cast; ring, Int.toNat_natCast, hI2 _ (Or.inl (by omega))]
    exact hof (c + 1) hcn
  light_if h1 h2 : of c < of (c + 1) using fA, fB
  · rw [if_pos h1] at hsucc
    set L := (sr2h2qcgrlDC of c).length with hL
    light_store (DN + 2 * L) (vv : ℤ)
    light_store (DN + 2 * L + 1) (j : ℤ)
    light_set ((L + 1 : ℕ) : ℤ)
    refine ⟨by simp, Function.update (Function.update μ'' (DN + 2 * L) (vv : ℤ)) (DN + 2 * L + 1)
      (j : ℤ), ?_, fun t ht => ?_, fun a ha => ?_⟩
    · simp [update_frame_setLocal, hsucc, hL]
    · simp only [hsucc, List.length_append, hL, List.length_singleton] at ht ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
      · have hl : t < (sr2h2qcgrlDC of c).length := by omega
        refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            List.getElem_append_left hl]
          exact (hI1 t hl).1
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            List.getElem_append_left hl]
          exact (hI1 t hl).2
      · subst h
        have hl : (sr2h2qcgrlDC of c).length ≤ (sr2h2qcgrlDC of c).length := le_rfl
        refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_self,
            List.getElem_append_right hl]
          simp [hcd.1, hL]
        · rw [Function.update_self, List.getElem_append_right hl]
          simp [hcd.2, hL]
    · simp only [hsucc, List.length_append, hL, List.length_singleton] at ha
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hI2 a (by omega)
  · rw [if_neg h2, List.append_nil] at hsucc
    light_skip
    refine ⟨by simp, μ'', ?_, fun t ht => ?_, fun a ha => ?_⟩
    · simp [update_frame_setLocal, hsucc]
    · simp only [hsucc] at ht ⊢; exact hI1 t ht
    · simp only [hsucc] at ha; exact hI2 a ha

set_option maxHeartbeats 4000000 in
/-- **The donor pass.** -/
theorem sr2h2qcgrl_don_meets {lim : Limits} {P : Program} {iD d : ℕ}
    (hD : P[iD]? = some sr2h2qcgrlDon) (hsw : (lim.space : ℤ) ≤ lim.word) {n LO DN : ℕ}
    (of : ℕ → ℕ) {μ : ℕ → ℤ}
    (hof : ∀ c ≤ n * n, μ (LO + c) = (of c : ℤ)) (l1 : LO + n * n < DN)
    (l2 : DN + 2 * (n * n) ≤ lim.space) :
    Meets lim P iD d [(n : ℤ), (LO : ℤ), (DN : ℤ)] μ (sr2h2qcgrlDonT n) fun r μ' =>
      r = ((sr2h2qcgrlDC of (n * n)).length : ℤ) ∧ sr2h2qcgrlDI n of μ DN (n * n) μ' := by
  have hnn : n * n < lim.space := by omega
  have hnw : (n : ℤ) ≤ lim.word := by
    have : n ≤ lim.space := (Nat.le_mul_self n).trans hnn.le
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  refine Meets.of_body hD ?_
  unfold sr2h2qcgrlDon sr2h2qcgrlDonT
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  refine Ends.pieceThen (T₁ := n * (n * 68 + 14) + 6)
    (R := fun σ => ∃ (jj : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [(n : ℤ), (LO : ℤ), (DN : ℤ), ((sr2h2qcgrlDC of (n * n)).length : ℤ),
        (n : ℤ), jj], μ'⟩ ∧ sr2h2qcgrlDI n of μ DN (n * n) μ')
    (Ends.for (i := 4) (fun vv σ => ∃ (jj : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [(n : ℤ), (LO : ℤ), (DN : ℤ), ((sr2h2qcgrlDC of (vv * n)).length : ℤ),
        (vv : ℤ), jj], μ'⟩ ∧ sr2h2qcgrlDI n of μ DN (vv * n) μ') n
      (n * 68 + 6) ?_ ?_ ?_ ?_ hnw (by simp only [Expr.cost]; ring_nf; omega)) ?_
      (by simp only [Expr.cost]; omega)
  · refine ⟨0, μ, ?_, fun t ht => by simp [sr2h2qcgrlDC] at ht, fun a _ => rfl⟩
    simp [update_frame_setLocal, sr2h2qcgrlDC]
  · rintro vv _ hv - ⟨jj, μ', rfl, hinv⟩
    refine Ends.for (i := 5) (fun j σ => ∃ μ'' : ℕ → ℤ,
        σ = ⟨frame [(n : ℤ), (LO : ℤ), (DN : ℤ), ((sr2h2qcgrlDC of (vv * n + j)).length : ℤ),
          (vv : ℤ), (j : ℤ)], μ''⟩ ∧ sr2h2qcgrlDI n of μ DN (vv * n + j) μ'') n 60 ?_ ?_ ?_ ?_
      hnw (by simp only [Expr.cost]; ring_nf; omega)
    · exact ⟨μ', by simp [update_frame_setLocal], by simpa using hinv⟩
    · rintro j _ hj - ⟨μ'', rfl, hI⟩
      exact sr2h2qcgrl_don_round hsw of hof l1 l2 hv hj hI
    · rintro _ - ⟨μ'', rfl, hI⟩
      refine ⟨by simp, (n : ℤ), μ'', ?_, ?_⟩
      · rw [Nat.add_one_mul]; simp [update_frame_setLocal]
      · rw [Nat.add_one_mul]; exact hI
    · rintro j _ - - ⟨μ'', rfl, -⟩; exact ⟨by simp, by simp⟩
  · rintro _ - ⟨jj, μ', rfl, hI⟩; exact ⟨jj, μ', rfl, hI⟩
  · rintro j _ - - ⟨jj, μ', rfl, -⟩; exact ⟨by simp, by simp⟩
  · rintro _ ⟨jj, μ', rfl, hI⟩
    light_set ((sr2h2qcgrlDC of (n * n)).length : ℤ)
    exact ⟨rfl, hI⟩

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
# Hub planner core, stage G RAM, pass L: one bin (`ModSr2Hub2PlanQCoreGRLB`)

Prefix `sr2h2qcgrl`. `sr2h2qcgrlBin iC iD` (args `0 n, 1 nSub, 2 SUB, 3 RF, 4 LOFF, 5 LVAL, 6 Q,
7 b, 8 LO, 9 HDR`; locals `10 LV, 11 K, 12 DN, 13 nd`) runs the cell pass (`iC`) with
`LV = LO + n² + 1`, then the donor pass (`iD`) at `DN = LV + K`, writes the header
`[LO, LV, DN, nd]` at `HDR`, and returns `DN + 2·nd` (`sr2h2qcgrl_bin_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Words that the bin takes from `LO` on. -/
def sr2h2qcgrlSz (D : Sr2h2qcgrlD) : ℕ :=
  D.n * D.n + 1 + D.of (D.n * D.n) + 2 * (sr2h2qcgrlDC D.of (D.n * D.n)).length

/-- What the bin leaves in memory. -/
def Sr2h2qcgrlBinAt (D : Sr2h2qcgrlD) (HDR LO : ℕ) (μ : ℕ → ℤ) : Prop :=
  μ HDR = (LO : ℤ) ∧ μ (HDR + 1) = ((LO + D.n * D.n + 1 : ℕ) : ℤ) ∧
  μ (HDR + 2) = ((LO + D.n * D.n + 1 + D.of (D.n * D.n) : ℕ) : ℤ) ∧
  μ (HDR + 3) = ((sr2h2qcgrlDC D.of (D.n * D.n)).length : ℤ) ∧
  (∀ c ≤ D.n * D.n, μ (LO + c) = (D.of c : ℤ)) ∧
  (∀ c < D.n * D.n, D.kp c = true → ∀ t (ht : t < (D.wd c).length),
    μ (LO + D.n * D.n + 1 + D.of c + t) = (D.wd c)[t]) ∧
  (∀ t (ht : t < (sr2h2qcgrlDC D.of (D.n * D.n)).length),
    μ (LO + D.n * D.n + 1 + D.of (D.n * D.n) + 2 * t) =
      (((sr2h2qcgrlDC D.of (D.n * D.n))[t] / D.n : ℕ) : ℤ) ∧
    μ (LO + D.n * D.n + 1 + D.of (D.n * D.n) + 2 * t + 1) =
      (((sr2h2qcgrlDC D.of (D.n * D.n))[t] % D.n : ℕ) : ℤ))

/-- `BinAt` only reads `[HDR, HDR + 4)` and `[LO, LO + sz)`. -/
theorem sr2h2qcgrl_binAt_congr {D : Sr2h2qcgrlD} {HDR LO : ℕ} {μ μ' : ℕ → ℤ}
    (h : Sr2h2qcgrlBinAt D HDR LO μ)
    (hag : ∀ a, (HDR ≤ a ∧ a < HDR + 4) ∨ (LO ≤ a ∧ a < LO + sr2h2qcgrlSz D) → μ' a = μ a) :
    Sr2h2qcgrlBinAt D HDR LO μ' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  unfold sr2h2qcgrlSz at hag
  refine ⟨by rw [hag _ (by omega)]; exact h0, by rw [hag _ (by omega)]; exact h1,
    by rw [hag _ (by omega)]; exact h2, by rw [hag _ (by omega)]; exact h3,
    fun c hc => by rw [hag _ (by omega)]; exact h4 c hc, fun c hc hk t ht => ?_,
    fun t ht => ⟨by rw [hag _ (by omega)]; exact (h6 t ht).1,
      by rw [hag _ (by omega)]; exact (h6 t ht).2⟩⟩
  have e1 := D.of_succ c
  have e2 := D.of_mono (show c + 1 ≤ D.n * D.n by omega)
  unfold Sr2h2qcgrlD.ln at e1; rw [if_pos hk] at e1
  rw [hag _ (by omega)]; exact h5 c hc hk t ht

/-- One bin. -/
def sr2h2qcgrlBin (iC iD : ℕ) : Stmt :=
  .set 10 (v 8 +' v 0 *' v 0 +' k 1) ;;
  .call iC [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 10] 11 ;;
  .set 12 (v 10 +' v 11) ;;
  .call iD [v 0, v 8, v 12] 13 ;;
  .store (v 9) (v 8) ;; .store (v 9 +' k 1) (v 10) ;; .store (v 9 +' k 2) (v 12) ;;
  .store (v 9 +' k 3) (v 13) ;;
  .set 0 (v 12 +' v 13 +' v 13)

/-- Time of one bin. -/
def sr2h2qcgrlBinT (n Q : ℕ) : ℕ := sr2h2qcgrlCellsT n Q + sr2h2qcgrlDonT n + 100

set_option maxHeartbeats 8000000 in
/-- **One bin.** -/
theorem sr2h2qcgrl_bin_meets {lim : Limits} {P : Program} {iS iC iD iB d : ℕ}
    (hS : P[iS]? = some sr2h2qcgrlScan) (hC : P[iC]? = some (sr2h2qcgrlCells iS))
    (hD : P[iD]? = some sr2h2qcgrlDon) (hB : P[iB]? = some (sr2h2qcgrlBin iC iD))
    (hd : d + 2 < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hw : (100 : ℤ) ≤ lim.word)
    (D : Sr2h2qcgrlD) {μ : ℕ → ℤ} {nSub SUB RF LOFF LO HDR : ℕ} (sub : ℕ → ℕ)
    (hsub : ∀ j < D.n, μ (SUB + j) = (sub j : ℤ))
    (hou : ∀ v < D.n, ∀ j < D.n,
      μ (RF + v * nSub + sub j) = (D.ou v j : ℤ) ∧ RF + v * nSub + sub j < HDR)
    (hlo : ∀ c ≤ D.n * D.n, μ (LOFF + c) = (D.lo c : ℤ))
    (hmono : ∀ c < D.n * D.n, D.lo c ≤ D.lo (c + 1) ∧ D.lo (c + 1) ≤ D.lo (D.n * D.n))
    (hlen : ∀ c < D.n * D.n, D.lo (c + 1) - D.lo c ≤ D.Q)
    (hwd : ∀ a < D.LVAL + D.lo (D.n * D.n), μ a = D.μ a)
    (l1 : SUB + D.n ≤ HDR) (l2 : LOFF + D.n * D.n < HDR)
    (l3 : D.LVAL + D.lo (D.n * D.n) ≤ HDR) (lh : HDR + 4 ≤ LO)
    (l5 : LO + D.n * D.n + 1 + D.n * D.n * D.Q + 2 * (D.n * D.n) ≤ lim.space)
    (hQw : (D.Q : ℤ) ≤ lim.word) :
    Meets lim P iB d [(D.n : ℤ), (nSub : ℤ), (SUB : ℤ), (RF : ℤ), (LOFF : ℤ), (D.LVAL : ℤ),
        (D.Q : ℤ), (D.b : ℤ), (LO : ℤ), (HDR : ℤ)] μ (sr2h2qcgrlBinT D.n D.Q) fun r μ' =>
      r = ((LO + sr2h2qcgrlSz D : ℕ) : ℤ) ∧ Sr2h2qcgrlBinAt D HDR LO μ' ∧
      ∀ a, (a < HDR ∨ HDR + 4 ≤ a) → (a < LO ∨ LO + sr2h2qcgrlSz D ≤ a) → μ' a = μ a := by
  have hof := D.of_le hlen (D.n * D.n) le_rfl
  have hDC := sr2h2qcgrl_DC_len D.of (D.n * D.n)
  refine Meets.of_body hB ?_
  unfold sr2h2qcgrlBin sr2h2qcgrlBinT
  light_set ((LO + D.n * D.n + 1 : ℕ) : ℤ)
  have hC1 := sr2h2qcgrl_cells_meets (d := d + 1) hS hC (by omega) hsw hw D (μ := μ) (nSub := nSub)
    (SUB := SUB) (RF := RF) (LOFF := LOFF) (LO := LO) (LV := LO + D.n * D.n + 1) sub hsub
    (fun v hv j hj => ⟨(hou v hv j hj).1, by have := (hou v hv j hj).2; omega⟩) hlo hmono hlen
    hwd (by omega) (by omega) (by omega) le_rfl (by omega) hQw
  light_call hC1 with r1 μ1 ⟨rfl, hc1, hc2, hc3⟩
  light_set ((LO + D.n * D.n + 1 + D.of (D.n * D.n) : ℕ) : ℤ)
  have hD1 := sr2h2qcgrl_don_meets (d := d + 1) (μ := μ1) (n := D.n) (LO := LO)
    (DN := LO + D.n * D.n + 1 + D.of (D.n * D.n)) hD hsw D.of hc1 (by omega) (by omega)
  light_call hD1 with r2 μ2 ⟨rfl, hd1, hd2⟩
  set ND := (sr2h2qcgrlDC D.of (D.n * D.n)).length with hND
  light_store HDR (LO : ℤ)
  light_store (HDR + 1) ((LO + D.n * D.n + 1 : ℕ) : ℤ)
  light_store (HDR + 2) ((LO + D.n * D.n + 1 + D.of (D.n * D.n) : ℕ) : ℤ)
  light_store (HDR + 3) (ND : ℤ)
  have hsz : sr2h2qcgrlSz D = D.n * D.n + 1 + D.of (D.n * D.n) + 2 * ND := by
    rfl
  light_set ((LO + sr2h2qcgrlSz D : ℕ) : ℤ) using hsz
  refine ⟨by simp, ⟨?_, ?_, ?_, ?_, fun c hc => ?_, fun c hc hk t ht => ?_, fun t ht => ?_⟩,
    fun a h1 h2 => ?_⟩
  all_goals dsimp only
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      hd2 _ (Or.inl (by omega))]
    exact hc1 c hc
  · have e1 := D.of_succ c
    have e2 := D.of_mono (show c + 1 ≤ D.n * D.n by omega)
    unfold Sr2h2qcgrlD.ln at e1; rw [if_pos hk] at e1
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      hd2 _ (Or.inl (by omega))]
    exact hc2 c hc hk t ht
  · refine ⟨?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact (hd1 t ht).1
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact (hd1 t ht).2
  · rw [hsz] at h2
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      hd2 _ (by omega), hc3 _ (by omega) (by omega)]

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
# Hub planner core, stage G RAM, pass L: the pass body (`ModSr2Hub2PlanQCoreGRLT`)

Prefix `sr2h2qcgrl`. `sr2h2qcgrlTop iB` runs on the frame `[TC, nPools, POOL_IN, BASE, RA, RB, RC,
RD, RE, RF, R1]`. It reads `n = TC[7]`, `nSub = BASE[5]`, `SUB = BASE[6]`, `nOut = RB[0][11]`,
`LOFF = TC[16]`, `LVAL = TC[17]`, `q = TC[8]`. It then runs one bin (`iB`, `sr2h2qcgrlBin`) for
each `b < nOut`, with the header at `R1 + 4b` and the bin's data from `cur b` on, where
`cur 0 = R1 + 4·nOut` and `cur (b+1) = cur b + sz b`. It returns `cur nOut`
(`sr2h2qcgrl_top_ends`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The pass body. -/
def sr2h2qcgrlTop (iB : ℕ) : Stmt :=
  .set 11 (M (v 0 +' k 7)) ;;
  .set 12 (M (v 3 +' k 5)) ;;
  .set 13 (M (v 3 +' k 6)) ;;
  .set 14 (M (M (v 5) +' k 11)) ;;
  .set 15 (M (v 0 +' k 16)) ;;
  .set 16 (M (v 0 +' k 17)) ;;
  .set 17 (M (v 0 +' k 8)) ;;
  .set 18 (v 10 +' k 4 *' v 14) ;;
  .for 19 (v 14) (.call iB [v 11, v 12, v 13, v 9, v 15, v 16, v 17, v 19, v 18,
    v 10 +' k 4 *' v 19] 18) ;;
  .set 0 (v 18)

/-- The data of bin `b`. -/
def sr2h2qcgrlDb (D0 : Sr2h2qcgrlD) (b : ℕ) : Sr2h2qcgrlD := { D0 with b := b }

/-- Where the bins' data start. -/
def sr2h2qcgrlCur (D0 : Sr2h2qcgrlD) (S : ℕ) : ℕ → ℕ
  | 0 => S
  | b + 1 => sr2h2qcgrlCur D0 S b + sr2h2qcgrlSz (sr2h2qcgrlDb D0 b)

/-- Time of the pass body. -/
def sr2h2qcgrlTopT (n Q nOut : ℕ) : ℕ := nOut * (sr2h2qcgrlBinT n Q + 28) + 100

/-- The largest bin. -/
def sr2h2qcgrlSzM (n Q : ℕ) : ℕ := n * n + 1 + n * n * Q + 2 * (n * n)

theorem sr2h2qcgrl_sz_le (D : Sr2h2qcgrlD)
    (hlen : ∀ c < D.n * D.n, D.lo (c + 1) - D.lo c ≤ D.Q) :
    sr2h2qcgrlSz D ≤ sr2h2qcgrlSzM D.n D.Q := by
  unfold sr2h2qcgrlSz sr2h2qcgrlSzM
  have := D.of_le hlen (D.n * D.n) le_rfl
  have := sr2h2qcgrl_DC_len D.of (D.n * D.n)
  omega

theorem sr2h2qcgrl_cur_mono (D0 : Sr2h2qcgrlD) (S : ℕ) {b b' : ℕ} (h : b ≤ b') :
    sr2h2qcgrlCur D0 S b ≤ sr2h2qcgrlCur D0 S b' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp only [sr2h2qcgrlCur]; omega)

theorem sr2h2qcgrl_cur_le (D0 : Sr2h2qcgrlD) (S : ℕ)
    (hlen : ∀ c < D0.n * D0.n, D0.lo (c + 1) - D0.lo c ≤ D0.Q) :
    ∀ b, sr2h2qcgrlCur D0 S b ≤ S + b * sr2h2qcgrlSzM D0.n D0.Q
  | 0 => by simp [sr2h2qcgrlCur]
  | b + 1 => by
    simp only [sr2h2qcgrlCur]
    have := sr2h2qcgrl_cur_le D0 S hlen b
    have : sr2h2qcgrlSz (sr2h2qcgrlDb D0 b) ≤ sr2h2qcgrlSzM D0.n D0.Q :=
      sr2h2qcgrl_sz_le (sr2h2qcgrlDb D0 b) hlen
    rw [Nat.add_one_mul]; omega

set_option maxHeartbeats 8000000 in
/-- **The pass body.** -/
theorem sr2h2qcgrl_top_ends {lim : Limits} {P : Program} {iS iC iD iB d : ℕ}
    (hS : P[iS]? = some sr2h2qcgrlScan) (hC : P[iC]? = some (sr2h2qcgrlCells iS))
    (hD : P[iD]? = some sr2h2qcgrlDon) (hB : P[iB]? = some (sr2h2qcgrlBin iC iD))
    (hd : d + 3 < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hw : (100 : ℤ) ≤ lim.word)
    (D0 : Sr2h2qcgrlD) {μ : ℕ → ℤ} {a1 a2 a4 a6 a7 a8 : ℤ}
    {TC BASE RB RF R1 nSub SUB FRM nOut LOFF : ℕ} (sub : ℕ → ℕ)
    (eN : μ (TC + 7) = (D0.n : ℤ)) (eS : μ (BASE + 5) = (nSub : ℤ))
    (eU : μ (BASE + 6) = (SUB : ℤ)) (eF : μ RB = (FRM : ℤ))
    (eO : μ (FRM + 11) = (nOut : ℤ)) (eL : μ (TC + 16) = (LOFF : ℤ))
    (eV : μ (TC + 17) = (D0.LVAL : ℤ)) (eQ : μ (TC + 8) = (D0.Q : ℤ))
    (m1 : TC + 17 < lim.space) (m2 : BASE + 6 < lim.space) (m3 : RB < lim.space)
    (m4 : FRM + 11 < lim.space)
    (hsub : ∀ j < D0.n, μ (SUB + j) = (sub j : ℤ))
    (hou : ∀ b, ∀ v < D0.n, ∀ j < D0.n,
      μ (RF + v * nSub + sub j) = ((sr2h2qcgrlDb D0 b).ou v j : ℤ) ∧ RF + v * nSub + sub j < R1)
    (hlo : ∀ c ≤ D0.n * D0.n, μ (LOFF + c) = (D0.lo c : ℤ))
    (hmono : ∀ c < D0.n * D0.n, D0.lo c ≤ D0.lo (c + 1) ∧ D0.lo (c + 1) ≤ D0.lo (D0.n * D0.n))
    (hlen : ∀ c < D0.n * D0.n, D0.lo (c + 1) - D0.lo c ≤ D0.Q)
    (hwd : ∀ a < D0.LVAL + D0.lo (D0.n * D0.n), μ a = D0.μ a)
    (l1 : SUB + D0.n ≤ R1) (l2 : LOFF + D0.n * D0.n < R1)
    (l3 : D0.LVAL + D0.lo (D0.n * D0.n) ≤ R1)
    (l5 : R1 + 4 * nOut + nOut * sr2h2qcgrlSzM D0.n D0.Q ≤ lim.space)
    (hQw : (D0.Q : ℤ) ≤ lim.word) {T : ℕ} (hT : sr2h2qcgrlTopT D0.n D0.Q nOut ≤ T) :
    Ends lim P d (sr2h2qcgrlTop iB)
      ⟨frame [(TC : ℤ), a1, a2, (BASE : ℤ), a4, (RB : ℤ), a6, a7, a8, (RF : ℤ), (R1 : ℤ)], μ⟩
      T fun σ =>
        σ.loc 0 = (sr2h2qcgrlCur D0 (R1 + 4 * nOut) nOut : ℤ) ∧
        (∀ b < nOut, Sr2h2qcgrlBinAt (sr2h2qcgrlDb D0 b) (R1 + 4 * b)
          (sr2h2qcgrlCur D0 (R1 + 4 * nOut) b) σ.mem) ∧
        ∀ a < R1, σ.mem a = μ a := by
  have eN' : μ ((TC : ℤ) + 7).toNat = (D0.n : ℤ) := by
    rw [show ((TC : ℤ) + 7).toNat = TC + 7 by omega]; exact eN
  have eS' : μ ((BASE : ℤ) + 5).toNat = (nSub : ℤ) := by
    rw [show ((BASE : ℤ) + 5).toNat = BASE + 5 by omega]; exact eS
  have eU' : μ ((BASE : ℤ) + 6).toNat = (SUB : ℤ) := by
    rw [show ((BASE : ℤ) + 6).toNat = BASE + 6 by omega]; exact eU
  have eF' : μ ((RB : ℤ)).toNat = (FRM : ℤ) := by simpa using eF
  have eO' : μ ((FRM : ℤ) + 11).toNat = (nOut : ℤ) := by
    rw [show ((FRM : ℤ) + 11).toNat = FRM + 11 by omega]; exact eO
  have eL' : μ ((TC : ℤ) + 16).toNat = (LOFF : ℤ) := by
    rw [show ((TC : ℤ) + 16).toNat = TC + 16 by omega]; exact eL
  have eV' : μ ((TC : ℤ) + 17).toNat = (D0.LVAL : ℤ) := by
    rw [show ((TC : ℤ) + 17).toNat = TC + 17 by omega]; exact eV
  have eQ' : μ ((TC : ℤ) + 8).toNat = (D0.Q : ℤ) := by
    rw [show ((TC : ℤ) + 8).toNat = TC + 8 by omega]; exact eQ
  have hcl := sr2h2qcgrl_cur_le D0 (R1 + 4 * nOut) hlen
  have hSz : ∀ b, sr2h2qcgrlSz (sr2h2qcgrlDb D0 b) ≤ sr2h2qcgrlSzM D0.n D0.Q := fun b =>
    sr2h2qcgrl_sz_le (sr2h2qcgrlDb D0 b) hlen
  have hcN : sr2h2qcgrlCur D0 (R1 + 4 * nOut) nOut ≤ lim.space := by
    have := hcl nOut; omega
  have hcS : ∀ b, R1 + 4 * nOut ≤ sr2h2qcgrlCur D0 (R1 + 4 * nOut) b := fun b =>
    sr2h2qcgrl_cur_mono D0 _ (Nat.zero_le b)
  unfold sr2h2qcgrlTop
  unfold sr2h2qcgrlTopT at hT
  light_set (D0.n : ℤ) using eN, eN'
  light_set (nSub : ℤ) using eS, eS'
  light_set (SUB : ℤ) using eU, eU'
  light_set (nOut : ℤ) using eF, eF', eO, eO'
  light_set (LOFF : ℤ) using eL, eL'
  light_set (D0.LVAL : ℤ) using eV, eV'
  light_set (D0.Q : ℤ) using eQ, eQ'
  light_set ((R1 + 4 * nOut : ℕ) : ℤ)
  have hTe : nOut * (1 + (sr2h2qcgrlBinT D0.n D0.Q + 20) + 7) =
      nOut * (sr2h2qcgrlBinT D0.n D0.Q + 28) := by ring
  refine Ends.pieceThen (T₁ := nOut * (1 + (sr2h2qcgrlBinT D0.n D0.Q + 20) + 7) + 1 + 5)
    (R := fun σ => ∃ (μ' : ℕ → ℤ),
      σ = ⟨frame [(TC : ℤ), a1, a2, (BASE : ℤ), a4, (RB : ℤ), a6, a7, a8, (RF : ℤ), (R1 : ℤ),
        (D0.n : ℤ), (nSub : ℤ), (SUB : ℤ), (nOut : ℤ), (LOFF : ℤ), (D0.LVAL : ℤ), (D0.Q : ℤ),
        (sr2h2qcgrlCur D0 (R1 + 4 * nOut) nOut : ℤ), (nOut : ℤ)], μ'⟩ ∧
      (∀ b < nOut, Sr2h2qcgrlBinAt (sr2h2qcgrlDb D0 b) (R1 + 4 * b)
        (sr2h2qcgrlCur D0 (R1 + 4 * nOut) b) μ') ∧ ∀ a < R1, μ' a = μ a)
    (Ends.for (i := 19) (fun j σ => ∃ (μ' : ℕ → ℤ),
      σ = ⟨frame [(TC : ℤ), a1, a2, (BASE : ℤ), a4, (RB : ℤ), a6, a7, a8, (RF : ℤ), (R1 : ℤ),
        (D0.n : ℤ), (nSub : ℤ), (SUB : ℤ), (nOut : ℤ), (LOFF : ℤ), (D0.LVAL : ℤ), (D0.Q : ℤ),
        (sr2h2qcgrlCur D0 (R1 + 4 * nOut) j : ℤ), (j : ℤ)], μ'⟩ ∧
      (∀ b < j, Sr2h2qcgrlBinAt (sr2h2qcgrlDb D0 b) (R1 + 4 * b)
        (sr2h2qcgrlCur D0 (R1 + 4 * nOut) b) μ') ∧
      ∀ a, (a < R1 ∨ (R1 + 4 * j ≤ a ∧ a < R1 + 4 * nOut) ∨
        sr2h2qcgrlCur D0 (R1 + 4 * nOut) j ≤ a) → μ' a = μ a)
      nOut (sr2h2qcgrlBinT D0.n D0.Q + 20) ?_ ?_ ?_ ?_ (by omega) le_rfl) ?_
      (by simp only [Expr.cost]; omega)
  · refine ⟨μ, ?_, fun b hb => by simp at hb, fun a _ => rfl⟩
    simp [update_frame_setLocal, sr2h2qcgrlCur]
  · rintro j _ hj - ⟨μ', rfl, hI1, hI2⟩
    have hc1 := sr2h2qcgrl_cur_mono D0 (R1 + 4 * nOut) (show j + 1 ≤ nOut by omega)
    have hcj : sr2h2qcgrlCur D0 (R1 + 4 * nOut) (j + 1) =
        sr2h2qcgrlCur D0 (R1 + 4 * nOut) j + sr2h2qcgrlSz (sr2h2qcgrlDb D0 j) := rfl
    have hsj := hSz j
    have hlj := hcl j
    have hjm : j * sr2h2qcgrlSzM D0.n D0.Q + sr2h2qcgrlSzM D0.n D0.Q ≤
        nOut * sr2h2qcgrlSzM D0.n D0.Q := by
      have := Nat.mul_le_mul_right (sr2h2qcgrlSzM D0.n D0.Q) (show j + 1 ≤ nOut from hj)
      rwa [Nat.add_one_mul] at this
    have hag : ∀ a < R1, μ' a = μ a := fun a ha => hI2 a (Or.inl ha)
    have hSzE : sr2h2qcgrlSzM D0.n D0.Q =
        D0.n * D0.n + 1 + D0.n * D0.n * D0.Q + 2 * (D0.n * D0.n) := rfl
    have hjn : j < nOut := hj
    have hcSj := hcS j
    have k1 : ∀ j' < D0.n, μ' (SUB + j') = (sub j' : ℤ) := fun j' hj' => by
      rw [hag (SUB + j') (by omega)]; exact hsub j' hj'
    have k2 : ∀ v < D0.n, ∀ j' < D0.n,
        μ' (RF + v * nSub + sub j') = ((sr2h2qcgrlDb D0 j).ou v j' : ℤ) ∧
          RF + v * nSub + sub j' < R1 + 4 * j := fun v hv j' hj' => by
      obtain ⟨h1, h2⟩ := hou j v hv j' hj'
      exact ⟨by rw [hag _ h2]; exact h1, by omega⟩
    have k3 : ∀ c ≤ D0.n * D0.n, μ' (LOFF + c) = (D0.lo c : ℤ) := fun c hc => by
      rw [hag (LOFF + c) (by omega)]; exact hlo c hc
    have k4 : ∀ a < D0.LVAL + D0.lo (D0.n * D0.n), μ' a = D0.μ a := fun a ha => by
      rw [hag a (by omega)]; exact hwd a ha
    have k5 : sr2h2qcgrlCur D0 (R1 + 4 * nOut) j + D0.n * D0.n + 1 + D0.n * D0.n * D0.Q +
        2 * (D0.n * D0.n) ≤ lim.space := by omega
    have hB1 : Meets lim P iB (d + 1) [(D0.n : ℤ), (nSub : ℤ), (SUB : ℤ), (RF : ℤ), (LOFF : ℤ),
        (D0.LVAL : ℤ), (D0.Q : ℤ), (j : ℤ), ((sr2h2qcgrlCur D0 (R1 + 4 * nOut) j : ℕ) : ℤ),
        ((R1 + 4 * j : ℕ) : ℤ)] μ' (sr2h2qcgrlBinT D0.n D0.Q) fun r μ'' =>
      r = ((sr2h2qcgrlCur D0 (R1 + 4 * nOut) j + sr2h2qcgrlSz (sr2h2qcgrlDb D0 j) : ℕ) : ℤ) ∧
      Sr2h2qcgrlBinAt (sr2h2qcgrlDb D0 j) (R1 + 4 * j) (sr2h2qcgrlCur D0 (R1 + 4 * nOut) j) μ'' ∧
      ∀ a, (a < R1 + 4 * j ∨ R1 + 4 * j + 4 ≤ a) →
        (a < sr2h2qcgrlCur D0 (R1 + 4 * nOut) j ∨
          sr2h2qcgrlCur D0 (R1 + 4 * nOut) j + sr2h2qcgrlSz (sr2h2qcgrlDb D0 j) ≤ a) →
        μ'' a = μ' a := sr2h2qcgrl_bin_meets (d := d + 1) hS hC hD hB (by omega) hsw hw
      (sr2h2qcgrlDb D0 j) (μ := μ') (nSub := nSub) (SUB := SUB) (RF := RF) (LOFF := LOFF)
      (LO := sr2h2qcgrlCur D0 (R1 + 4 * nOut) j) (HDR := R1 + 4 * j) sub k1 k2 k3
      hmono hlen k4 (show SUB + D0.n ≤ R1 + 4 * j by omega)
      (show LOFF + D0.n * D0.n < R1 + 4 * j by omega)
      (show D0.LVAL + D0.lo (D0.n * D0.n) ≤ R1 + 4 * j by omega)
      (show R1 + 4 * j + 4 ≤ sr2h2qcgrlCur D0 (R1 + 4 * nOut) j by omega) k5 hQw
    light_call hB1 with r μ'' ⟨rfl, hb1, hb2⟩
    refine ⟨by simp, μ'', ?_, fun b hb => ?_, fun a ha => ?_⟩
    · simp [update_frame_setLocal, hcj]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h | rfl
      · have hcb := sr2h2qcgrl_cur_mono D0 (R1 + 4 * nOut) (show b + 1 ≤ j by omega)
        have hcb' : sr2h2qcgrlCur D0 (R1 + 4 * nOut) (b + 1) =
            sr2h2qcgrlCur D0 (R1 + 4 * nOut) b + sr2h2qcgrlSz (sr2h2qcgrlDb D0 b) := rfl
        have hcSb := hcS b
        exact sr2h2qcgrl_binAt_congr (hI1 b h) fun a ha => hb2 a (by omega) (by omega)
      · exact hb1
    · rw [hb2 a (by omega) (by omega)]; exact hI2 a (by omega)
  · rintro _ - ⟨μ', rfl, hI1, hI2⟩
    exact ⟨μ', rfl, hI1, fun a ha => hI2 a (Or.inl ha)⟩
  · rintro j _ - - ⟨μ', rfl, -⟩; exact ⟨by simp, by simp⟩
  · rintro _ ⟨μ', rfl, hI1, hI2⟩
    light_set (sr2h2qcgrlCur D0 (R1 + 4 * nOut) nOut : ℤ)
    exact ⟨by simp, hI1, hI2⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W7 RAM, step 4: the batcher driver, definitions (`ModSr2BatchRamDrvDefs`)

The batcher is one top procedure (`sr2bTopBody`) that calls six stage procedures and the child:

* `prep` (`sr2bPrepStmt`, which calls the library `countSort`): once;
* for every interval pair `(p, q)`, `p < P = ⌈numI/nI⌉`, `q < Qn = ⌈numJ/nJ⌉`: `pairs`
  (returns `NP`, the number of piece pairs), `sub` (sub-table and mask);
* for every batch `c` with `c·S < NP`: `be` (`E` side), `bl` (`L` side), the child at
  `OUT + 5·cnt`, `out` (back-pointers), `cnt += res`.

**Arguments of the top procedure** (`m = es.length` trailing child parameters `es`):
`0: N, 1: numR, 2: numI, 3: numJ, 4: 2^w, 5: T_TAB, 6: E_OFF, 7: E_I, 8: E_D, 9: L_OFF,
10: L_VAL, 11: MASK, 12: mI, 13: mJ, 14: OUT, 15: W0 (workspace), 16: S, 17: nI, 18: nJ, 19: a,
20: b, 21: P, 22: Qn, 23 … 22+m: es`. The mask cell of `(i, j)` is `MASK + i·mI + j·mJ`.

**Child call**: `[N, S, nI, nJ, 2^w, BT, BEO, BEI, BED, BLO, BLV, BM, OUT + 5·cnt, SCRc] ++ es`
(the `SrNodeRate2` argument shape).

**Workspace** (`sr2bAddrOf`, all from `W0`): `DIVT = W0` (`numI`), `KEY`, `SRC`, `DST` (`NE` each,
`NE = eOff numR`), `CNT` (`numR·P + 1`), `BT`, `BM` (`nI·nJ` each), `BEO` (`S + 1`), `BEI`, `BED`
(`S·a` each), `BP` (`S`), `BLO` (`S·nJ + 1`), `BLV` (`S·b`), `PAIRS` (`3·numR·NE·NL`,
`NL = lOff (numR·numJ)`), then the child scratch `SCRc`.

Scratch locals of the top body: `B = 23 + m`; `B+0: NE, B+1: NL, B+2..B+15: KEY … SCRc,
B+16: p, B+17: q, B+18: c, B+19: NP, B+20: cnt, B+21: res, B+22: sink, B+23: OUTc,
B+24: p·nI, B+25: q·nJ, B+26: c·S`.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-! ## 1. Procedure indices and bodies -/

/-- Procedure numbers of the batcher's parts in the linked program. -/
structure Sr2bIx where
  top : ℕ
  prep : ℕ
  pairs : ℕ
  sub : ℕ
  be : ℕ
  bl : ℕ
  out : ℕ
  cs : ℕ
  kid : ℕ

def sr2bPrepBody (ix : Sr2bIx) : Stmt := sr2bPrepStmt ix.cs

def sr2bPairsBody : Stmt := sr2bPairsStmt ;; .set 0 (v 18)

def sr2bOutBody : Stmt := sr2bOutStmt 0 1 5 2 3 4

/-- Child arguments. -/
def sr2bKidArgs (m : ℕ) : List Expr :=
  [v 0, v 16, v 17, v 18, v 4, v (29 + m), v (31 + m), v (32 + m), v (33 + m), v (35 + m),
    v (36 + m), v (30 + m), v (46 + m), v (38 + m)] ++ (List.range m).map fun j => v (23 + j)

/-- The batch loop (one batch per round). -/
def sr2bBatchLoop (ix : Sr2bIx) (m : ℕ) : Stmt :=
  .while (v (41 + m) *' v 16 <' v (42 + m))
    (.set (49 + m) (v (41 + m) *' v 16) ;;
     .call ix.be [v (49 + m), v 16, v (42 + m), v (37 + m), v (28 + m), v 21, v (39 + m), v 19,
       v (27 + m), v 7, v 8, v (47 + m), v (31 + m), v (32 + m), v (33 + m), v (34 + m)] (45 + m) ;;
     .call ix.bl [v (49 + m), v 16 *' v 18, v (42 + m), v (37 + m), v 9, v 10, v 3, v (48 + m),
       v 18, v 20, v (35 + m), v (36 + m)] (45 + m) ;;
     .set (46 + m) (v 14 +' k 5 *' v (43 + m)) ;;
     .call ix.kid (sr2bKidArgs m) (44 + m) ;;
     .call ix.out [v (46 + m), v (44 + m), v (34 + m), v (47 + m), v (48 + m)] (45 + m) ;;
     .set (43 + m) (v (43 + m) +' v (44 + m)) ;;
     .set (41 + m) (v (41 + m) +' k 1))

/-- One interval pair `(p, q)`. -/
def sr2bPQBody (ix : Sr2bIx) (m : ℕ) : Stmt :=
  .call ix.pairs [v (39 + m), v (40 + m), v 1, v 3, v 21, v 19, v 20, v 18, v (28 + m), v 9,
    v (37 + m)] (42 + m) ;;
  .set (47 + m) (v (39 + m) *' v 17) ;;
  .set (48 + m) (v (40 + m) *' v 18) ;;
  .call ix.sub [k 0, v 17, v 18, v 2, v 3, v 5, v 11, v 12, v 13, v (47 + m), v (48 + m),
    v (29 + m), v (30 + m)] (45 + m) ;;
  .set (41 + m) (k 0) ;;
  sr2bBatchLoop ix m ;;
  .set (40 + m) (v (40 + m) +' k 1)

/-- Computing the workspace addresses. -/
def sr2bAddrStmt (m : ℕ) : Stmt :=
  .set (23 + m) (M (v 6 +' v 1)) ;;
  .set (24 + m) (M (v 9 +' v 1 *' v 3)) ;;
  .set (25 + m) (v 15 +' v 2) ;;
  .set (26 + m) (v (25 + m) +' v (23 + m)) ;;
  .set (27 + m) (v (26 + m) +' v (23 + m)) ;;
  .set (28 + m) (v (27 + m) +' v (23 + m)) ;;
  .set (29 + m) (v (28 + m) +' v 1 *' v 21 +' k 1) ;;
  .set (30 + m) (v (29 + m) +' v 17 *' v 18) ;;
  .set (31 + m) (v (30 + m) +' v 17 *' v 18) ;;
  .set (32 + m) (v (31 + m) +' v 16 +' k 1) ;;
  .set (33 + m) (v (32 + m) +' v 16 *' v 19) ;;
  .set (34 + m) (v (33 + m) +' v 16 *' v 19) ;;
  .set (35 + m) (v (34 + m) +' v 16) ;;
  .set (36 + m) (v (35 + m) +' v 16 *' v 18 +' k 1) ;;
  .set (37 + m) (v (36 + m) +' v 16 *' v 20) ;;
  .set (38 + m) (v (37 + m) +' v (24 + m) *' v (23 + m) *' v 1 *' k 3)

/-- **The top procedure of the batcher.** Returns the number of records written at `OUT`. -/
def sr2bTopBody (ix : Sr2bIx) (m : ℕ) : Stmt :=
  sr2bAddrStmt m ;;
  .call ix.prep [v 1, v 2, v 17, v 21, v 6, v 7, v 15, v (25 + m), v (26 + m), k 0, k 0, k 0,
    k 0, k 0, v (27 + m), v (28 + m)] (45 + m) ;;
  .set (43 + m) (k 0) ;;
  .set (39 + m) (k 0) ;;
  .while (v (39 + m) <' v 21)
    (.set (40 + m) (k 0) ;;
     .while (v (40 + m) <' v 22) (sr2bPQBody ix m) ;;
     .set (39 + m) (v (39 + m) +' k 1)) ;;
  .set 0 (v (43 + m))

/-- The program holds the batcher's procedures at the numbers `ix`. -/
def Sr2bProgOK (Prog : Program) (ix : Sr2bIx) (m : ℕ) : Prop :=
  Prog[ix.top]? = some (sr2bTopBody ix m) ∧ Prog[ix.prep]? = some (sr2bPrepBody ix) ∧
  Prog[ix.pairs]? = some sr2bPairsBody ∧ Prog[ix.sub]? = some sr2bSubStmt ∧
  Prog[ix.be]? = some sr2bBuildEStmt ∧ Prog[ix.bl]? = some sr2bBuildLStmt ∧
  Prog[ix.out]? = some sr2bOutBody ∧ Prog[ix.cs]? = some countSortBody

/-! ## 2. The workspace -/

/-- Workspace addresses. -/
structure Sr2bAddr where
  KEY : ℕ
  SRC : ℕ
  DST : ℕ
  CNT : ℕ
  BT : ℕ
  BM : ℕ
  BEO : ℕ
  BEI : ℕ
  BED : ℕ
  BP : ℕ
  BLO : ℕ
  BLV : ℕ
  PAIRS : ℕ
  SCR : ℕ

/-- Workspace addresses from `W0` (`NE = eOff numR`, `NL = lOff (numR·numJ)`). -/
def sr2bAddrOf (W0 numR numI NE NL P S nI nJ a b : ℕ) : Sr2bAddr :=
  let KEY := W0 + numI
  let SRC := KEY + NE
  let DST := SRC + NE
  let CNT := DST + NE
  let BT := CNT + numR * P + 1
  let BM := BT + nI * nJ
  let BEO := BM + nI * nJ
  let BEI := BEO + S + 1
  let BED := BEI + S * a
  let BP := BED + S * a
  let BLO := BP + S
  let BLV := BLO + S * nJ + 1
  let PAIRS := BLV + S * b
  ⟨KEY, SRC, DST, CNT, BT, BM, BEO, BEI, BED, BP, BLO, BLV, PAIRS,
    PAIRS + 3 * numR * NE * NL⟩

section Drv
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  (csr : SrListCsr inst μ)

/-- The workspace of the batcher on `csr`. -/
def sr2bAd (W0 S nI nJ a b : ℕ) : Sr2bAddr :=
  sr2bAddrOf W0 numR numI (csr.eOff numR) (csr.lOff (numR * numJ)) (sr2CP numI nI) S nI nJ a b

/-! ## 3. The child hypothesis -/

/-- **Generic child hypothesis**: procedure `iK` solves every batch instance `β` of the plan,
called with the batch CSR in the workspace, the batch mask at `BM`, and output at any `OUTc`
whose records fit below `W0`; it takes `cst β` steps. -/
def Sr2bChildOK (lim : Limits) (Prog : Program) (iK dp : ℕ) {S nI nJ a b : ℕ}
    (plan : Sr2BatchPlan inst S nI nJ a b (sr2bIdx csr S nI nJ a b))
    (eyMask : Fin numI → Fin numJ → Bool) (N : ℕ) (es : List ℕ) (W0 : ℕ)
    (cst : sr2bIdx csr S nI nJ a b → ℕ) : Prop :=
  ∀ (β : sr2bIdx csr S nI nJ a b) (μ' : ℕ → ℤ) (csr' : SrListCsr (sr2BatchChild plan β) μ')
    (OUTc : ℕ),
    csr'.T_TAB = (sr2bAd csr W0 S nI nJ a b).BT → csr'.E_OFF = (sr2bAd csr W0 S nI nJ a b).BEO →
    csr'.E_I = (sr2bAd csr W0 S nI nJ a b).BEI → csr'.E_D = (sr2bAd csr W0 S nI nJ a b).BED →
    csr'.L_OFF = (sr2bAd csr W0 S nI nJ a b).BLO → csr'.L_VAL = (sr2bAd csr W0 S nI nJ a b).BLV →
    csr'.eOff S ≤ S * a → csr'.lOff (S * nJ) ≤ S * b →
    (∀ (i : Fin nI) (j : Fin nJ), μ' ((sr2bAd csr W0 S nI nJ a b).BM + i.val * nJ + j.val) =
      if sr2BatchMask plan eyMask β i j then 1 else 0) →
    OUTc + 5 * (srListSolsMasked (sr2BatchChild plan β) (sr2BatchMask plan eyMask β)).card ≤ W0 →
    Meets lim Prog iK (dp + 1)
      ([(N : ℤ), (S : ℤ), (nI : ℤ), (nJ : ℤ), ((2 ^ w : ℕ) : ℤ),
        ((sr2bAd csr W0 S nI nJ a b).BT : ℤ), ((sr2bAd csr W0 S nI nJ a b).BEO : ℤ),
        ((sr2bAd csr W0 S nI nJ a b).BEI : ℤ), ((sr2bAd csr W0 S nI nJ a b).BED : ℤ),
        ((sr2bAd csr W0 S nI nJ a b).BLO : ℤ), ((sr2bAd csr W0 S nI nJ a b).BLV : ℤ),
        ((sr2bAd csr W0 S nI nJ a b).BM : ℤ), (OUTc : ℤ), ((sr2bAd csr W0 S nI nJ a b).SCR : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ))) μ'
      (cst β)
      (sr2fsPost (sr2BatchChild plan β) (sr2BatchMask plan eyMask β) OUTc
        (sr2bAd csr W0 S nI nJ a b).SCR μ')

/-! ## 4. Time -/

/-- Steps of one batch besides the child: `E` side, `L` side, back-pointers, glue. -/
def sr2bBatchSteps (S nJ a b : ℕ) : ℕ := 140 * S + 50 * (S * a) + 210 * (S * nJ) +
  30 * (S * b) + 300

variable {S nI nJ a b : ℕ}

/-- Cost of batch `(p, q, c)` (child, back-pointers and the rest), `0` outside the index range. -/
noncomputable def sr2bCostPQC (plan : Sr2BatchPlan inst S nI nJ a b (sr2bIdx csr S nI nJ a b))
    (eyMask : Fin numI → Fin numJ → Bool) (cst : sr2bIdx csr S nI nJ a b → ℕ) (p q c : ℕ) : ℕ :=
  if h : p < sr2CP numI nI ∧ q < sr2CP numJ nJ ∧ c < sr2bNB csr S nI nJ a b p q then
    let β : sr2bIdx csr S nI nJ a b := ⟨(⟨p, h.1⟩, ⟨q, h.2.1⟩), ⟨c, h.2.2⟩⟩
    sr2bBatchSteps S nJ a b + cst β +
      100 * (srListSolsMasked (sr2BatchChild plan β) (sr2BatchMask plan eyMask β)).card
  else 0

/-- **Total steps of the batcher.** -/
noncomputable def sr2bTotSteps (plan : Sr2BatchPlan inst S nI nJ a b (sr2bIdx csr S nI nJ a b))
    (eyMask : Fin numI → Fin numJ → Bool) (cst : sr2bIdx csr S nI nJ a b → ℕ) : ℕ :=
  sr2bPrepSteps numR numI (sr2CP numI nI) (csr.eOff numR) + 500 +
  ∑ p ∈ Finset.range (sr2CP numI nI), (30 + ∑ q ∈ Finset.range (sr2CP numJ nJ),
    (sr2bPairsSteps numR (fun u => sr2bNE csr nI a u p) (fun u => sr2bNL csr nJ b u q) +
      sr2bSubSteps nI nJ + 100 +
      ∑ c ∈ Finset.range (sr2bNB csr S nI nJ a b p q), sr2bCostPQC csr plan eyMask cst p q c))

end Drv

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Per-kid pipeline: program text (`ModSr2StepCorrPipeBody`)

Program layout:
`0: sr2spTop`, `1: akkLgLog2Body`, `2 … 9`: the batcher (`sr2spIx`: top, prep, pairs, sub, be,
bl, out, countSort), then behind them (`sr2cdLink`) the spec program, merge, back and the kid
program (entries `iS iM iB iK`, absolute).

**Arguments** `0..8`: `N, 2^w, H, TUP, TEND, OUT, sw, ESP, W`; `es'` at `ESP`, `k = |es'|`.

**Locals** (`9 …`):
`9 cI`, `10 cJ` (early return `0` if either is `0`), `11` spec sink, `12 w = log₂ 2^w`,
`13 cR`, `14 n1`, `15 n2` (oriented), `16 Etot = eOff cR`, `17 Ltot = lOff (cR cJ)`,
`18 r1`, `19 r2` (oriented totals), `20 t1 = log₂ n1 + 1`, `21 t2 = log₂ n2 + 1`,
`22 tA = log₂ (r1+1) + 1`, `23 tB = log₂ (r2+1) + 1`, `24 LT = w + t1 + t2 + tA + tB`,
`25 POW = W + 7` (table `2^0 … 2^LT`), `26 b`, `27 x` (table loop), clamped exponents
`28 eS = min(dyR, tA+tB)`, `29 eI = min(dyA ∸ dyX, t1)`, `30 eJ = min(dyB ∸ dyG, t2)`,
`31 ea = min(dyA, tA)`, `32 eb = min(dyB, tB)`, caps `33 S'`, `34 nI'`, `35 nJ'`, `36 a'`,
`37 b'` (table reads), `38 P = ⌈n1/nI'⌉`, `39 Q = ⌈n2/nJ'⌉` (counting loops),
`40 w' = min(w, dyW+4)`, `41 2^{w'}`, `42 KB = POW + LT + 1`, `43 KEND` (merge; also `MASK`),
`44 SOLS = KEND + 1`, `45 X = TEND − TUP`, `46 POW2 = SOLS + 5X³` (table `2^0 … 2^{w'}`),
`47 W0 = POW2 + w' + 1`, `48 nSols` (batcher). The back call writes the result to local `0`.

The spec writes `dyR, dyA, dyB, dyX, dyG, dyW, dyD` at `W … W+6`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Procedure numbers of the batcher inside the pipeline program. -/
def sr2spIx (iK : ℕ) : Sr2bIx := ⟨2, 3, 4, 5, 6, 7, 8, 9, iK⟩

/-- `a := min(a, b)` on locals. -/
def sr2spMin (a b : ℕ) : Stmt := .ite (v b <' v a) (.set a (v b)) .skip

/-- `x := log₂ (e) + 1` (procedure `1` is `akkLgLog2Body`). -/
def sr2spLg1 (x : ℕ) (e : Expr) : Stmt := .call 1 [e] x ;; .set x (v x +' k 1)

/-- Table `2^0 … 2^n` at `base` (`n` in local `cnt`), with the counter `26` and power `27`. -/
def sr2spTab (base cnt : ℕ) : Stmt :=
  .set 26 (k 0) ;; .set 27 (k 1) ;;
  .while (v 26 <' v cnt +' k 1)
    (.store (v base +' v 26) (v 27) ;; .set 27 (v 27 +' v 27) ;; .set 26 (v 26 +' k 1))

/-- `dst := ⌈n/d⌉` by counting (locals `dst, d, n`, `d > 0`). -/
def sr2spCeil (dst d n : ℕ) : Stmt :=
  .set dst (k 0) ;; .while (v dst *' v d <' v n) (.set dst (v dst +' k 1))

/-- Spec call arguments `[N, W] ++ es'` (`es'` read from `ESP`). -/
def sr2spSpecArgs (kk : ℕ) : List Expr :=
  [v 0, v 8] ++ (List.range kk).map fun q => M (v 7 +' k q)

/-- Stage A: spec call, `w`, sizes and oriented totals. -/
def sr2spStA (kk iS : ℕ) : Stmt :=
  .call iS (sr2spSpecArgs kk) 11 ;;
  .call 1 [v 1] 12 ;;
  .set 13 (M (v 2 +' k 1)) ;;
  .ite (v 6 =' k 1) (.set 14 (v 10) ;; .set 15 (v 9)) (.set 14 (v 9) ;; .set 15 (v 10)) ;;
  .set 16 (M (M (v 2 +' k 5) +' v 13)) ;;
  .set 17 (M (M (v 2 +' k 8) +' v 13 *' v 10)) ;;
  .ite (v 6 =' k 1) (.set 18 (v 17) ;; .set 19 (v 16)) (.set 18 (v 16) ;; .set 19 (v 17))

/-- Stage B: the log exponents, the table at `POW = W + 7`. -/
def sr2spStB : Stmt :=
  sr2spLg1 20 (v 14) ;; sr2spLg1 21 (v 15) ;;
  sr2spLg1 22 (v 18 +' k 1) ;; sr2spLg1 23 (v 19 +' k 1) ;;
  .set 24 (v 12 +' v 20 +' v 21 +' v 22 +' v 23) ;;
  .set 25 (v 8 +' k 7) ;;
  sr2spTab 25 24

/-- Stage C: clamped exponents, caps, `P`, `Q`, `w'`, `2^{w'}`, `KB`. -/
def sr2spStC : Stmt :=
  .set 28 (M (v 8)) ;; .set 26 (v 22 +' v 23) ;; sr2spMin 28 26 ;;
  .set 29 (k 0) ;;
  .ite (M (v 8 +' k 3) <' M (v 8 +' k 1)) (.set 29 (M (v 8 +' k 1) -' M (v 8 +' k 3))) .skip ;;
  sr2spMin 29 20 ;;
  .set 30 (k 0) ;;
  .ite (M (v 8 +' k 4) <' M (v 8 +' k 2)) (.set 30 (M (v 8 +' k 2) -' M (v 8 +' k 4))) .skip ;;
  sr2spMin 30 21 ;;
  .set 31 (M (v 8 +' k 1)) ;; sr2spMin 31 22 ;;
  .set 32 (M (v 8 +' k 2)) ;; sr2spMin 32 23 ;;
  .set 33 (M (v 25 +' v 28)) ;; .set 34 (M (v 25 +' v 29)) ;; .set 35 (M (v 25 +' v 30)) ;;
  .set 36 (M (v 25 +' v 31)) ;; .set 37 (M (v 25 +' v 32)) ;;
  sr2spCeil 38 34 14 ;; sr2spCeil 39 35 15 ;;
  .set 40 (M (v 8 +' k 5)) ;; sr2spMin 40 12 ;; .set 40 (v 40 +' k 4) ;; sr2spMin 40 12 ;;
  .set 41 (M (v 25 +' v 40)) ;;
  .set 42 (v 25 +' v 24 +' k 1)

/-- Batcher arguments (`sr2bTopArgs` shape, `es'` read from `ESP`). -/
def sr2spBatArgs (kk : ℕ) : List Expr :=
  [v 0, v 13, v 14, v 15, v 41, M (v 42), M (v 42 +' k 1), M (v 42 +' k 2), M (v 42 +' k 3),
    M (v 42 +' k 4), M (v 42 +' k 5), v 43, k 0, k 0, v 44, v 47, v 33, v 34, v 35, v 36, v 37,
    v 38, v 39] ++ (List.range kk).map fun q => M (v 7 +' k q)

/-- Stage D: merge, mask word, layout, second table, batcher, back. -/
def sr2spStD (kk iM iB : ℕ) : Stmt :=
  .call iM [v 2, v 12, v 40, v 6, v 25, v 42] 43 ;;
  .store (v 43) (k 1) ;;
  .set 44 (v 43 +' k 1) ;;
  .set 45 (v 4 -' v 3) ;;
  .set 46 (v 44 +' k 5 *' v 45 *' v 45 *' v 45) ;;
  .set 47 (v 46 +' v 40 +' k 1) ;;
  sr2spTab 46 40 ;;
  .call 2 (sr2spBatArgs kk) 48 ;;
  .call iB [v 2, v 40, v 6, v 42, v 44, v 48, v 46, v 5, v 47] 0

/-- **Procedure `0` of the pipeline.** -/
def sr2spTop (kk iS iM iB : ℕ) : Stmt :=
  .set 9 (M (v 2 +' k 2)) ;; .set 10 (M (v 2 +' k 3)) ;;
  .ite (v 9 <' k 1) (.set 0 (k 0))
    (.ite (v 10 <' k 1) (.set 0 (k 0))
      (sr2spStA kk iS ;; sr2spStB ;; sr2spStC ;; sr2spStD kk iM iB))

/-- The procedures in front: top, `log₂`, the batcher's eight procedures (kid at `iK`). -/
def sr2spFront (kk iS iM iB iK : ℕ) : Program :=
  [sr2spTop kk iS iM iB, akkLgLog2Body, sr2bTopBody (sr2spIx iK) kk,
    sr2bPrepBody (sr2spIx iK), sr2bPairsBody, sr2bSubStmt, sr2bBuildEStmt, sr2bBuildLStmt,
    sr2bOutBody, countSortBody]

theorem sr2sp_front_progOK (kk iS iM iB iK : ℕ) (R : Program) :
    Sr2bProgOK (sr2spFront kk iS iM iB iK ++ R) (sr2spIx iK) kk := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
# Per-kid pipeline: stage A (`ModSr2StepCorrPipeStA`)

`sr2sp_lg1_ends` (`x := log₂ e + 1`), the spec-call arguments (`sr2sp_esArgs_val`), and
`sr2sp_stA_ends`: the spec call at `W`, `w = log₂ 2^w`, `cR`, the oriented name counts and the
oriented totals, in continuation style.
-/

namespace APSPResearch.Modular.SharedRows

open Light

local macro "sr2sp_cost" : tactic => `(tactic| (simp only [Expr.cost, Cond.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega))

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- `log₂` as procedure `1`. -/
theorem sr2sp_lg_meets {μ : ℕ → ℤ} {n : ℕ} (hP : P[1]? = some akkLgLog2Body) (hn : 1 ≤ n)
    (hw : ((2 * n + 2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P 1 d [(n : ℤ)] μ (20 * Nat.log 2 n + 25)
      (fun r μ' => r = (Nat.log 2 n : ℤ) ∧ μ' = μ) :=
  Meets.of_body hP ((akkLgLog2_ends hn hw).mono le_rfl fun _ h => h)

/-- **`x := log₂ e + 1`**, then the rest. -/
theorem sr2sp_lg1_ends {loc μ : ℕ → ℤ} {x n T : ℕ} {e : Expr} {s : Stmt} {Q : State → Prop}
    (hP : P[1]? = some akkLgLog2Body) (hd : d < lim.depth) (hn : 1 ≤ n)
    (hw : ((2 * n + 2 : ℕ) : ℤ) ≤ lim.word) (he : e.Safe lim ⟨loc, μ⟩)
    (hv : e.val ⟨loc, μ⟩ = (n : ℤ))
    (hrest : Ends lim P d s ⟨Function.update loc x ((Nat.log 2 n + 1 : ℕ) : ℤ), μ⟩ T Q) :
    Ends lim P d (sr2spLg1 x e ;; s) ⟨loc, μ⟩ (T + e.cost + 20 * Nat.log 2 n + 31) Q := by
  have hlg : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  unfold sr2spLg1
  have hc : ([e].map Expr.cost).sum = e.cost := by simp
  have hw0 : ((Nat.log 2 n : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : ((Nat.log 2 n + 1 : ℕ) : ℤ) ≤ ((2 * n + 2 : ℕ) : ℤ) := by
      exact_mod_cast (by omega : Nat.log 2 n + 1 ≤ 2 * n + 2)
    push_cast at this hw; linarith
  have hw1 : (0 : ℤ) ≤ lim.word := by push_cast at hw; linarith
  refine Ends.seqAssoc ?_
  refine Ends.callThen (sr2sp_lg_meets hP hn hw) (fun r μ' hp => ?_)
    ⟨fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact he, by simp [hv]⟩ hd
    (by rw [hc]; omega)
  obtain ⟨rfl, hμ⟩ := hp
  rw [hμ]
  refine Ends.setThen ?_ ?_ (by simp only [Expr.cost]; omega)
  · have e1 : Function.update (Function.update loc x ((Nat.log 2 n : ℕ) : ℤ)) x
        (Expr.val ⟨Function.update loc x ((Nat.log 2 n : ℕ) : ℤ), μ⟩ (v x +' k 1)) =
        Function.update loc x ((Nat.log 2 n + 1 : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, Function.update_self, Function.update_idem]; push_cast; rfl
    rw [e1]
    exact hrest.mono (by rw [hc]; simp only [Expr.cost]; omega) (fun _ h => h)
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_self, abs_le]
    have : (1 : ℤ) ≤ lim.word := by
      have := (by exact_mod_cast (by omega : 1 ≤ 2 * n + 2) : ((1 : ℕ) : ℤ) ≤ ((2 * n + 2 : ℕ) : ℤ))
      push_cast at this; linarith
    refine ⟨trivial, by exact_mod_cast this, by linarith, hw0⟩

/-- The parameter arguments `M (ESP + q)`, `q < kk`. -/
theorem sr2sp_esArgs_val {σ : State} {ESP kk : ℕ} {es' : List ℕ} (h7 : σ.loc 7 = (ESP : ℤ))
    (hk : es'.length = kk) (hesp : ∀ q (hq : q < es'.length), σ.mem (ESP + q) = (es'[q] : ℤ)) :
    ((List.range kk).map fun q => M (v 7 +' k q)).map (·.val σ) =
      es'.map (fun e : ℕ => (e : ℤ)) := by
  subst hk
  apply List.ext_getElem (by simp)
  intro q h1 h2
  simp only [List.map_map, List.getElem_map, List.getElem_range, Function.comp, Expr.val,
    Op.eval, h7]
  rw [show ((ESP : ℤ) + (q : ℤ)).toNat = ESP + q by omega]
  exact hesp q (by simpa using h2)

theorem sr2sp_esArgs_safe {σ : State} {ESP kk : ℕ} (h7 : σ.loc 7 = (ESP : ℤ))
    (hsp : ESP + kk ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    ∀ e ∈ (List.range kk).map (fun q => M (v 7 +' k q)), e.Safe lim σ := by
  intro e he
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨q, hq, rfl⟩ := he
  simp only [Expr.Safe, Expr.val, Op.eval, h7, Limits.Addr, abs_le]
  push_cast
  refine ⟨⟨trivial, by omega, by omega, by omega⟩, by omega, by omega⟩

theorem sr2sp_esArgs_cost (kk : ℕ) :
    (((List.range kk).map fun q => M (v 7 +' k q)).map Expr.cost).sum = 4 * kk := by
  simp only [List.map_map, Function.comp_def, Expr.cost]
  simp [Nat.mul_comm]

/-- Orientation swap: `ite (v6 = 1) (a := y; b := x) (a := x; b := y)`. -/
theorem sr2sp_orient_ends {loc μ : ℕ → ℤ} {a b x y T : ℕ} {sw : Bool} {X Y : ℤ} {s : Stmt}
    {Q : State → Prop} (hw1 : (1 : ℤ) ≤ lim.word) (h6 : loc 6 = if sw then 1 else 0)
    (hx : loc x = X) (hy : loc y = Y) (hax : a ≠ x) (hay : a ≠ y)
    (hrest : Ends lim P d s ⟨Function.update (Function.update loc a (cond sw Y X)) b
      (cond sw X Y), μ⟩ (T - 8) Q) (hT : 8 ≤ T) :
    Ends lim P d (.ite (v 6 =' k 1) (.set a (v y) ;; .set b (v x))
      (.set a (v x) ;; .set b (v y)) ;; s) ⟨loc, μ⟩ T Q := by
  have hc3 : Cond.cost (v 6 =' k 1) = 3 := rfl
  have hc1 : Expr.cost (v x) = 1 := rfl
  have hc2 : Expr.cost (v y) = 1 := rfl
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_) ⟨trivial, by exact_mod_cast hw1⟩
    (by rw [hc3]; omega)
  · have hs : sw = true := by
      cases sw
      · simp [Cond.Holds, Expr.val, h6] at hc
      · rfl
    subst hs
    refine Ends.seqAssoc (Ends.setThen (Ends.setThen ?_ trivial (by rw [hc1]; omega))
      trivial (by rw [hc2]; omega))
    have e : Function.update (Function.update loc a (Expr.val ⟨loc, μ⟩ (v y))) b
        (Expr.val ⟨Function.update loc a (Expr.val ⟨loc, μ⟩ (v y)), μ⟩ (v x)) =
        Function.update (Function.update loc a (cond true Y X)) b (cond true X Y) := by
      simp [Expr.val, Function.update_of_ne hax.symm, hx, hy]
    rw [e]
    exact hrest.mono (by rw [hc1, hc2, hc3]; omega) (fun _ h => h)
  · have hs : sw = false := by
      cases sw
      · rfl
      · simp [Cond.Holds, Expr.val, h6] at hc
    subst hs
    refine Ends.seqAssoc (Ends.setThen (Ends.setThen ?_ trivial (by rw [hc2]; omega))
      trivial (by rw [hc1]; omega))
    have e : Function.update (Function.update loc a (Expr.val ⟨loc, μ⟩ (v x))) b
        (Expr.val ⟨Function.update loc a (Expr.val ⟨loc, μ⟩ (v x)), μ⟩ (v y)) =
        Function.update (Function.update loc a (cond false Y X)) b (cond false X Y) := by
      simp [Expr.val, Function.update_of_ne hay.symm, hx, hy]
    rw [e]
    exact hrest.mono (by rw [hc1, hc2, hc3]; omega) (fun _ h => h)

/-- **Stage A** (`sr2spStA`), in continuation style. -/
theorem sr2sp_stA_ends {loc μ : ℕ → ℤ} {kk iS N w H ESP W cI cJ cR EO LO Et Lt Tsp T : ℕ}
    {sw : Bool} {es' : List ℕ} {exps : List ℤ} {s : Stmt} {Q : State → Prop}
    (hP1 : P[1]? = some akkLgLog2Body) (hd : d < lim.depth)
    (h0 : loc 0 = (N : ℤ)) (h1 : loc 1 = ((2 ^ w : ℕ) : ℤ)) (h2 : loc 2 = (H : ℤ))
    (h6 : loc 6 = if sw then 1 else 0) (h7 : loc 7 = (ESP : ℤ)) (h8 : loc 8 = (W : ℤ))
    (h9 : loc 9 = (cI : ℤ)) (h10 : loc 10 = (cJ : ℤ)) (hk : es'.length = kk)
    (hesp : ∀ q (hq : q < es'.length), μ (ESP + q) = (es'[q] : ℤ)) (hEW : ESP + kk ≤ W)
    (hWs : W ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hww : ((2 * 2 ^ w + 2 : ℕ) : ℤ) ≤ lim.word)
    (hHW : H + 9 < W) (hEOW : EO + cR < W) (hLOW : LO + cR * cJ < W)
    (m1 : μ (H + 1) = (cR : ℤ)) (m5 : μ (H + 5) = (EO : ℤ)) (m8 : μ (H + 8) = (LO : ℤ))
    (mE : μ (EO + cR) = (Et : ℤ)) (mL : μ (LO + cR * cJ) = (Lt : ℤ))
    (hspec : Meets lim P iS (d + 1) ([(N : ℤ), (W : ℤ)] ++ es'.map (fun e : ℕ => (e : ℤ))) μ Tsp
      (fun _ μ' => Seg μ' W exps ∧ ∀ a < W, μ' a = μ a))
    (hrest : ∀ μ' : ℕ → ℤ, Seg μ' W exps → (∀ a < W, μ' a = μ a) → ∀ loc' : ℕ → ℤ,
      (∀ j, (j < 11 ∨ 19 < j) → loc' j = loc j) → loc' 12 = (w : ℤ) → loc' 13 = (cR : ℤ) →
      loc' 14 = (sr2spN1 cI cJ sw : ℤ) → loc' 15 = (sr2spN2 cI cJ sw : ℤ) →
      loc' 16 = (Et : ℤ) → loc' 17 = (Lt : ℤ) → loc' 18 = (cond sw Lt Et : ℤ) →
      loc' 19 = (cond sw Et Lt : ℤ) → Ends lim P d s ⟨loc', μ'⟩ T Q) :
    Ends lim P d (sr2spStA kk iS ;; s) ⟨loc, μ⟩ (T + Tsp + 4 * kk + 20 * w + 200) Q := by
  have hWw : (W : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hWs) hsw
  have hpw : (2 : ℤ) ≤ lim.word := by push_cast at hww; have := Nat.one_le_two_pow (n := w); omega
  unfold sr2spStA
  refine Ends.seqAssoc ?_
  have hcA : ((sr2spSpecArgs kk).map Expr.cost).sum = 4 * kk + 2 := by
    simp only [sr2spSpecArgs, List.map_append, List.sum_append, sr2sp_esArgs_cost]
    simp [Expr.cost]; omega
  refine Ends.callThen hspec (fun r μ' hp => ?_) ⟨?_, ?_⟩ hd (by rw [hcA]; omega)
  rotate_left
  · intro e he
    simp only [sr2spSpecArgs, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with (rfl | rfl) | he
    · trivial
    · trivial
    · exact sr2sp_esArgs_safe (σ := ⟨loc, μ⟩) h7 (by omega) hsw e he
  · simp only [sr2spSpecArgs, List.map_append, List.map_cons, List.map_nil, Expr.val, h0, h8]
    rw [sr2sp_esArgs_val (σ := ⟨loc, μ⟩) h7 hk hesp]
  obtain ⟨hseg, hkeep⟩ := hp
  set L1 := Function.update loc 11 r with hL1
  have l1 : ∀ j, j ≠ 11 → L1 j = loc j := fun j hj => by simp [hL1, hj]
  -- log of 2^w
  refine Ends.seqAssoc ?_
  have hlog := sr2sp_lg_meets (lim := lim) (d := d + 1) (μ := μ') hP1 (Nat.one_le_two_pow)
    hww
  rw [Nat.log_pow (by norm_num)] at hlog
  refine Ends.callThen hlog (fun r2 μ2 hp2 => ?_)
    ⟨fun e he => by simp only [List.mem_singleton] at he; subst he; trivial,
      by simp [Expr.val, l1 1 (by omega), h1]⟩ hd (by sr2sp_cost)
  obtain ⟨rfl, hμ2⟩ := hp2
  rw [hμ2]
  set L2 := Function.update L1 12 (w : ℤ) with hL2
  have l2 : ∀ j, j ≠ 11 → j ≠ 12 → L2 j = loc j := fun j hj hj' => by simp [hL2, hj', l1 j hj]
  have k1 : μ' (H + 1) = cR := by rw [hkeep _ (by omega), m1]
  have k5 : μ' (H + 5) = EO := by rw [hkeep _ (by omega), m5]
  have k8 : μ' (H + 8) = LO := by rw [hkeep _ (by omega), m8]
  have kE : μ' (EO + cR) = Et := by rw [hkeep _ (by omega), mE]
  have kL : μ' (LO + cR * cJ) = Lt := by rw [hkeep _ (by omega), mL]
  have g2 : L2 2 = H := by rw [l2 2 (by omega) (by omega), h2]
  have g6 : L2 6 = if sw then 1 else 0 := by rw [l2 6 (by omega) (by omega), h6]
  have g9 : L2 9 = cI := by rw [l2 9 (by omega) (by omega), h9]
  have g10 : L2 10 = cJ := by rw [l2 10 (by omega) (by omega), h10]
  -- cR
  refine Ends.seqAssoc (Ends.setThen ?_ (by
    simp only [Expr.Safe, Expr.val, Op.eval, g2, Limits.Addr, abs_le]; push_cast
    refine ⟨⟨trivial, by omega, by omega, by omega⟩, by omega, by omega⟩)
    (by sr2sp_cost))
  have e13 : Expr.val ⟨L2, μ'⟩ (M (v 2 +' k 1)) = cR := by
    simp only [Expr.val, Op.eval, g2]
    push_cast; rw [show ((H : ℤ) + 1).toNat = H + 1 by omega, k1]
  rw [e13]
  set L3 := Function.update L2 13 (cR : ℤ) with hL3
  have l3 : ∀ j, j ≠ 11 → j ≠ 12 → j ≠ 13 → L3 j = loc j := fun j a b c => by
    simp [hL3, c, l2 j a b]
  -- orientation of the name counts
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  refine Ends.seqAssoc (sr2sp_orient_ends (loc := L3) (x := 9) (y := 10) (a := 14) (b := 15)
    (X := cI) (Y := cJ) hw1 (by rw [l3 6 (by omega) (by omega) (by omega), h6])
    (by rw [l3 9 (by omega) (by omega) (by omega), h9])
    (by rw [l3 10 (by omega) (by omega) (by omega), h10]) (by omega) (by omega) ?_
    (by sr2sp_cost))
  set L4 := Function.update (Function.update L3 14 (cond sw (cJ : ℤ) cI)) 15 (cond sw (cI : ℤ) cJ)
    with hL4
  have g4 : ∀ j, j ≠ 14 → j ≠ 15 → L4 j = L3 j := fun j a b => by simp [hL4, a, b]
  have g4_2 : L4 2 = H := by rw [g4 2 (by omega) (by omega), hL3,
    Function.update_of_ne (by omega), g2]
  have g4_13 : L4 13 = cR := by rw [g4 13 (by omega) (by omega), hL3, Function.update_self]
  have g4_10 : L4 10 = cJ := by rw [g4 10 (by omega) (by omega), l3 10 (by omega) (by omega)
    (by omega), h10]
  -- Etot
  refine Ends.seqAssoc (Ends.setThen ?_ (by
    simp only [Expr.Safe, Expr.val, Op.eval, g4_2, g4_13, Limits.Addr, abs_le]
    push_cast; rw [show ((H : ℤ) + 5).toNat = H + 5 by omega, k5]; push_cast
    refine ⟨⟨⟨⟨trivial, by omega, by omega, by omega⟩, by omega, by omega⟩, trivial, by omega,
      by omega⟩, by omega, by omega⟩)
    (by sr2sp_cost))
  have e16 : Expr.val ⟨L4, μ'⟩ (M (M (v 2 +' k 5) +' v 13)) = Et := by
    simp only [Expr.val, Op.eval, g4_2, g4_13]
    push_cast; rw [show ((H : ℤ) + 5).toNat = H + 5 by omega, k5,
      show ((EO : ℤ) + (cR : ℤ)).toNat = EO + cR by omega, kE]
  rw [e16]
  set L5 := Function.update L4 16 (Et : ℤ) with hL5
  have g5 : ∀ j, j ≠ 16 → L5 j = L4 j := fun j a => by simp [hL5, a]
  -- Ltot
  have hcc : ((cR * cJ : ℕ) : ℤ) ≤ lim.word := by
    have : ((cR * cJ : ℕ) : ℤ) ≤ (W : ℤ) := by exact_mod_cast (by omega : cR * cJ ≤ W)
    linarith
  push_cast at hcc
  refine Ends.seqAssoc (Ends.setThen ?_ (by
    simp only [Expr.Safe, Expr.val, Op.eval, g5 2 (by omega), g5 13 (by omega),
      g5 10 (by omega), g4_2, g4_13, g4_10, Limits.Addr, abs_le]
    push_cast; rw [show ((H : ℤ) + 8).toNat = H + 8 by omega, k8]
    have h0c : (0 : ℤ) ≤ (cR : ℤ) * cJ := by positivity
    refine ⟨⟨⟨⟨trivial, by omega, by omega, by omega⟩, by omega, by omega⟩, ⟨trivial, trivial,
      by omega, by omega⟩, by push_cast; omega, by push_cast; omega⟩, by push_cast; omega,
      by push_cast; omega⟩)
    (by sr2sp_cost))
  have e17 : Expr.val ⟨L5, μ'⟩ (M (M (v 2 +' k 8) +' v 13 *' v 10)) = Lt := by
    simp only [Expr.val, Op.eval, g5 2 (by omega), g5 13 (by omega), g5 10 (by omega), g4_2,
      g4_13, g4_10]
    push_cast; rw [show ((H : ℤ) + 8).toNat = H + 8 by omega, k8,
      show ((LO : ℤ) + (cR : ℤ) * (cJ : ℤ)).toNat = LO + cR * cJ by push_cast; omega, kL]
  rw [e17]
  set L6 := Function.update L5 17 (Lt : ℤ) with hL6
  refine sr2sp_orient_ends (loc := L6) (x := 16) (y := 17) (a := 18) (b := 19) (X := Et) (Y := Lt) hw1
    (by simp only [hL6, hL5, Function.update_of_ne (show (6 : ℕ) ≠ 17 by omega),
      Function.update_of_ne (show (6 : ℕ) ≠ 16 by omega)]
        rw [g4 6 (by omega) (by omega), l3 6 (by omega) (by omega) (by omega), h6])
    (by simp [hL6, hL5]) (by simp [hL6]) (by omega) (by omega)
    ((hrest μ' hseg hkeep _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono (by sr2sp_cost) (fun _ h => h))
    (by sr2sp_cost)
  · intro j hj
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hL6,
      Function.update_of_ne (by omega), g5 j (by omega), g4 j (by omega) (by omega),
      l3 j (by omega) (by omega) (by omega)]
  · simp [hL6, hL5, hL4, hL3, hL2]
  · simp [hL6, hL5, hL4, hL3]
  · simp only [sr2spN1]; cases sw <;> simp [hL6, hL5, hL4]
  · simp only [sr2spN2]; cases sw <;> simp [hL6, hL5, hL4]
  · simp [hL6, hL5]
  · simp [hL6]
  · cases sw <;> simp
  · cases sw <;> simp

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
# Per-kid pipeline: the small loops (`ModSr2StepCorrPipeLoops`)

`sr2sp_tab_ends` (the power table `sr2spTab`), `sr2sp_ceil_ends` (the counting division
`sr2spCeil`), `sr2sp_min_ends` (`sr2spMin`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Loops
variable {lim : Limits} {P : Program} {d : ℕ}

/-- **The power table** `2^0 … 2^n` at `B`. -/
theorem sr2sp_tab_ends {loc μ : ℕ → ℤ} {base cnt B n : ℕ} (hb26 : base ≠ 26) (hb27 : base ≠ 27)
    (hc26 : cnt ≠ 26) (hc27 : cnt ≠ 27) (hB : loc base = B) (hn : loc cnt = n)
    (hsp : B + n + 1 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hpw : ((2 ^ (n + 1) : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (sr2spTab base cnt) ⟨loc, μ⟩ (20 * n + 30)
      (fun σ => (∀ j, j ≠ 26 → j ≠ 27 → σ.loc j = loc j) ∧ Sr2spPow σ.mem B n ∧
        ∀ a, (a < B ∨ B + n + 1 ≤ a) → σ.mem a = μ a) := by
  have hBw : ((B + n + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp) hsw
  have hw2 : (2 : ℤ) ≤ lim.word := le_trans (by
    have : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (by omega) 2
    exact_mod_cast this) hpw
  let I : ℕ → State → Prop := fun t σ =>
    σ.loc 26 = t ∧ σ.loc 27 = ((2 ^ t : ℕ) : ℤ) ∧ (∀ j, j ≠ 26 → j ≠ 27 → σ.loc j = loc j) ∧
      (∀ b < t, σ.mem (B + b) = ((2 ^ b : ℕ) : ℤ)) ∧ ∀ a, (a < B ∨ B + t ≤ a) → σ.mem a = μ a
  unfold sr2spTab
  refine Ends.setThen (Ends.setThen ((Ends.while I (n + 1) (fun _ => 13) ?_ ?_ ?_).mono ?_
    (fun _ h => h)) (by simp only [Expr.Safe]; push_cast; omega) (by simp [Expr.cost]))
    (by simp only [Expr.Safe]; push_cast; omega) (by simp [Expr.cost])
  · refine ⟨by simp, by simp, fun j h1 h2 => by simp [Function.update_of_ne h1,
      Function.update_of_ne h2], fun b hb => absurd hb (Nat.not_lt_zero _), fun _ _ => rfl⟩
  · rintro t ⟨loc', μ'⟩ ht ⟨h26, h27, hl, hm, hk⟩
    dsimp only at h26 h27 hl hm hk
    have hcn : loc' cnt = n := by rw [hl cnt hc26 hc27, hn]
    have hbs : loc' base = B := by rw [hl base hb26 hb27, hB]
    have h2t : ((2 ^ t : ℕ) : ℤ) * 2 ≤ lim.word := by
      have : 2 ^ t * 2 ≤ 2 ^ (n + 1) := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact le_trans (by exact_mod_cast this) hpw
    have h2t0 : (0 : ℤ) ≤ ((2 ^ t : ℕ) : ℤ) := by positivity
    have hBt : ((B : ℤ) + (t : ℤ)).toNat = B + t := by omega
    have hsp' : B + t < lim.space := by omega
    push_cast at hBw
    refine ⟨?_, by simp only [Cond.Holds, Expr.val, Op.eval, h26, hcn]; push_cast; omega, ?_⟩
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, hcn, abs_le]
      push_cast
      exact ⟨trivial, trivial, by omega, by omega, by omega⟩
    refine Ends.storeThen (Ends.setThen (Ends.set ?_ (by simp [Expr.cost]) ?_) ?_
      (by simp [Expr.cost])) ?_ (by simp [Expr.cost])
    · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply,
        show (26 : ℕ) ≠ 27 by omega, if_false, h26, abs_le]
      push_cast; refine ⟨trivial, by omega, by omega, by omega⟩
    · simp only [Expr.val, Op.eval, Function.update_apply, show (26 : ℕ) ≠ 27 by omega,
        if_false, if_true, h26, h27, hbs, hBt]
      refine ⟨by simp, by simp; push_cast; ring, fun j j1 j2 => by simp [j1, j2, hl j j1 j2], ?_,
        ?_⟩
      · intro b hb
        dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
        · rw [Function.update_of_ne (by omega)]; exact hm b hb
        · rw [Function.update_self]
      · intro a ha
        dsimp only
        rw [Function.update_of_ne (by omega)]
        exact hk a (by omega)
    · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, if_true, h27, abs_le]
      refine ⟨trivial, trivial, by omega, by omega⟩
    · simp only [Expr.Safe, Limits.Addr, Expr.val, Op.eval, hbs, h26, abs_le]
      push_cast
      refine ⟨⟨trivial, trivial, by omega, by omega⟩, trivial, by omega, by omega⟩
  · rintro ⟨loc', μ'⟩ ⟨h26, h27, hl, hm, hk⟩
    dsimp only at h26 h27 hl hm hk
    have hcn : loc' cnt = n := by rw [hl cnt hc26 hc27, hn]
    push_cast at hBw
    refine ⟨?_, by simp [Cond.Holds, Expr.val, Op.eval, h26, hcn], hl,
      fun b hb => hm b (by omega), fun a ha => hk a (by omega)⟩
    simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, hcn, abs_le]
    push_cast
    exact ⟨trivial, trivial, by omega, by omega, by omega⟩
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Cond.cost, Expr.cost]
    omega

/-- **Counting division**: `dst := ⌈n/d⌉ = sr2CP n d`. -/
theorem sr2sp_ceil_ends {loc μ : ℕ → ℤ} {dst dl nl D n : ℕ} (hdd : dst ≠ dl) (hdn : dst ≠ nl)
    (hD : loc dl = D) (hn : loc nl = n) (hD0 : 0 < D)
    (hw : (((sr2CP n D + 1) * D : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (sr2spCeil dst dl nl) ⟨loc, μ⟩ (12 * sr2CP n D + 20)
      (fun σ => σ.loc = Function.update loc dst (sr2CP n D : ℤ) ∧ σ.mem = μ) := by
  set c := sr2CP n D with hc
  have hcD : n ≤ c * D := by
    rw [hc, sr2CP, Nat.mul_comm]
    have h1 := Nat.div_add_mod (n + D - 1) D
    have h2 := Nat.mod_lt (n + D - 1) hD0
    generalize D * ((n + D - 1) / D) = y at h1 ⊢
    omega
  have hcD' : ∀ t < c, t * D < n := by
    intro t ht
    rw [hc, sr2CP] at ht
    by_contra h
    have h3 : (n + D - 1) / D < t + 1 := by
      rw [Nat.div_lt_iff_lt_mul hD0, Nat.add_mul, Nat.one_mul]
      generalize t * D = y at h ⊢
      omega
    omega
  let I : ℕ → State → Prop := fun t σ =>
    σ.loc = Function.update loc dst (t : ℤ) ∧ σ.mem = μ
  unfold sr2spCeil
  have hDn : ∀ t ≤ c, ((t * D : ℕ) : ℤ) ≤ lim.word := fun t ht =>
    le_trans (by exact_mod_cast Nat.mul_le_mul_right D (by omega : t ≤ c + 1)) hw
  have hw1 : (1 : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))) hw
  refine Ends.setThen ((Ends.while I c (fun _ => 4) ⟨rfl, rfl⟩ ?_ ?_).mono ?_
    (fun _ h => h)) (by simp only [Expr.Safe]; push_cast; omega) (by simp [Expr.cost])
  · rintro t ⟨loc', μ'⟩ ht ⟨hl, hm⟩
    dsimp only at hl hm
    subst hl hm
    have h1 := hDn t ht.le
    have h2 := hDn (t + 1) ht
    refine ⟨⟨⟨trivial, trivial, ?_⟩, trivial⟩, ?_, Ends.set ⟨trivial,
      (by simp only [Expr.Safe]; push_cast; omega), ?_⟩ (by simp [Expr.cost]) ⟨?_, rfl⟩⟩
    · simp only [Expr.val, Op.eval, Function.update_self, Function.update_of_ne hdd.symm, hD,
        abs_le]; push_cast at h1 ⊢; constructor <;> nlinarith
    · simp only [Cond.Holds, Expr.val, Op.eval, Function.update_self,
        Function.update_of_ne hdd.symm, Function.update_of_ne hdn.symm, hD, hn]
      exact_mod_cast hcD' t ht
    · simp only [Expr.val, Op.eval, Function.update_self, abs_le]
      have : ((t + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by
        exact_mod_cast Nat.le_mul_of_pos_right (t + 1) hD0) h2
      push_cast at this; constructor <;> omega
    · simp only [Expr.val, Op.eval, Function.update_self, Function.update_idem]
      push_cast; rfl
  · rintro ⟨loc', μ'⟩ ⟨hl, hm⟩
    dsimp only at hl hm
    subst hl hm
    have h1 := hDn c le_rfl
    refine ⟨⟨⟨trivial, trivial, ?_⟩, trivial⟩, ?_, rfl, rfl⟩
    · simp only [Expr.val, Op.eval, Function.update_self, Function.update_of_ne hdd.symm, hD,
        abs_le]; push_cast at h1 ⊢; constructor <;> nlinarith
    · simp only [Cond.Holds, Expr.val, Op.eval, Function.update_self,
        Function.update_of_ne hdd.symm, Function.update_of_ne hdn.symm, hD, hn, not_lt]
      exact_mod_cast hcD
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Cond.cost, Expr.cost]
    omega

/-- `a := min(a, b)`. -/
theorem sr2sp_min_ends {loc μ : ℕ → ℤ} {a b : ℕ} {x y : ℤ} (ha : loc a = x) (hb : loc b = y) :
    Ends lim P d (sr2spMin a b) ⟨loc, μ⟩ 6
      (fun σ => σ.loc = Function.update loc a (min x y) ∧ σ.mem = μ) := by
  unfold sr2spMin
  refine Ends.ite 2 ⟨trivial, trivial⟩ (fun h => Ends.set trivial (by simp [Expr.cost]) ?_)
    (fun h => Ends.skip ?_) (by simp [Cond.cost, Expr.cost])
  · simp only [Cond.Holds, Expr.val, ha, hb] at h
    refine ⟨?_, rfl⟩
    simp only [Expr.val, hb, min_eq_right h.le]
  · simp only [Cond.Holds, Expr.val, ha, hb, not_lt] at h
    refine ⟨?_, rfl⟩
    rw [min_eq_left h, ← ha, Function.update_eq_self]

end Loops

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
# Per-kid pipeline: stage B (`ModSr2StepCorrPipeStB`)

`sr2sp_stB_ends`: the four log exponents `t1 = log₂ n1 + 1`, `t2`, `tA = log₂ (r1+1) + 1`, `tB`,
`LT = w + t1 + t2 + tA + tB`, `POW = W + 7`, and the table `2^0 … 2^LT` at `POW`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

local macro "sr2sp_cost" : tactic => `(tactic| (simp only [Expr.cost, Cond.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega))

/-- The exponent sum of stage B. -/
def sr2spLT (w n1 n2 r1 r2 : ℕ) : ℕ :=
  w + (Nat.log 2 n1 + 1) + (Nat.log 2 n2 + 1) + (Nat.log 2 (r1 + 1) + 1) + (Nat.log 2 (r2 + 1) + 1)

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- **Stage B** (`sr2spStB`), in continuation style. -/
theorem sr2sp_stB_ends {loc μ : ℕ → ℤ} {W w n1 n2 r1 r2 T : ℕ} {s : Stmt} {Q : State → Prop}
    (hP1 : P[1]? = some akkLgLog2Body) (hd : d < lim.depth)
    (h8 : loc 8 = (W : ℤ)) (h12 : loc 12 = (w : ℤ)) (h14 : loc 14 = (n1 : ℤ))
    (h15 : loc 15 = (n2 : ℤ)) (h18 : loc 18 = (r1 : ℤ)) (h19 : loc 19 = (r2 : ℤ))
    (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2)
    (hsp : W + 7 + sr2spLT w n1 n2 r1 r2 + 1 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hpw : ((2 ^ (sr2spLT w n1 n2 r1 r2 + 1) : ℕ) : ℤ) ≤ lim.word)
    (hw1 : ((2 * n1 + 2 : ℕ) : ℤ) ≤ lim.word) (hw2 : ((2 * n2 + 2 : ℕ) : ℤ) ≤ lim.word)
    (hw3 : ((2 * (r1 + 1) + 2 : ℕ) : ℤ) ≤ lim.word) (hw4 : ((2 * (r2 + 1) + 2 : ℕ) : ℤ) ≤ lim.word)
    (hrest : ∀ μ' : ℕ → ℤ, Sr2spPow μ' (W + 7) (sr2spLT w n1 n2 r1 r2) →
      (∀ a, (a < W + 7 ∨ W + 7 + sr2spLT w n1 n2 r1 r2 + 1 ≤ a) → μ' a = μ a) →
      ∀ loc' : ℕ → ℤ, (∀ j, (j < 20 ∨ 27 < j) → loc' j = loc j) →
      loc' 20 = ((Nat.log 2 n1 + 1 : ℕ) : ℤ) → loc' 21 = ((Nat.log 2 n2 + 1 : ℕ) : ℤ) →
      loc' 22 = ((Nat.log 2 (r1 + 1) + 1 : ℕ) : ℤ) → loc' 23 = ((Nat.log 2 (r2 + 1) + 1 : ℕ) : ℤ) →
      loc' 24 = (sr2spLT w n1 n2 r1 r2 : ℤ) → loc' 25 = ((W + 7 : ℕ) : ℤ) →
      Ends lim P d s ⟨loc', μ'⟩ T Q) :
    Ends lim P d (sr2spStB ;; s) ⟨loc, μ⟩ (T + 40 * sr2spLT w n1 n2 r1 r2 + 300) Q := by
  set LT := sr2spLT w n1 n2 r1 r2 with hLT
  set a1 := Nat.log 2 n1 with ha1
  set a2 := Nat.log 2 n2 with ha2
  set a3 := Nat.log 2 (r1 + 1) with ha3
  set a4 := Nat.log 2 (r2 + 1) with ha4
  have hW : ((W + 7 + LT + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp) hsw
  have hone : (1 : ℤ) ≤ lim.word := by push_cast at hW; omega
  have hr1 : ((r1 : ℤ) + 1) ≤ lim.word := by push_cast at hw3; omega
  have hr2 : ((r2 : ℤ) + 1) ≤ lim.word := by push_cast at hw4; omega
  have hLTp : (2 : ℤ) ^ (LT + 1) ≤ lim.word := by exact_mod_cast hpw
  have hLTw : ((LT : ℕ) : ℤ) + 1 ≤ lim.word := by
    have := Nat.lt_two_pow_self (n := LT + 1)
    have : ((LT + 1 : ℕ) : ℤ) ≤ ((2 ^ (LT + 1) : ℕ) : ℤ) := by exact_mod_cast this.le
    push_cast at this hpw; omega
  have hLTe : LT = w + (a1 + 1) + (a2 + 1) + (a3 + 1) + (a4 + 1) := by rw [hLT]; rfl
  unfold sr2spStB
  -- the four logs
  refine Ends.seqAssoc ?_
  refine (sr2sp_lg1_ends (loc := loc) (μ := μ) (e := v 14) (x := 20) (n := n1)
    (T := T + 20 * LT + 74 + (4 + 20 * a4 + 31) + (4 + 20 * a3 + 31) + (2 + 20 * a2 + 31))
    hP1 hd hn1 hw1 trivial (by simp [Expr.val, h14]) ?_).mono
    (by simp only [Expr.cost]; omega) (fun _ h => h)
  set L1 := Function.update loc 20 ((a1 + 1 : ℕ) : ℤ) with hL1
  refine Ends.seqAssoc ?_
  refine (sr2sp_lg1_ends (loc := L1) (μ := μ) (e := v 15) (x := 21) (n := n2)
    (T := T + 20 * LT + 74 + (4 + 20 * a4 + 31) + (4 + 20 * a3 + 31))
    hP1 hd hn2 hw2 trivial (by simp [Expr.val, hL1, h15]) ?_).mono
    (by simp only [Expr.cost]; omega) (fun _ h => h)
  set L2 := Function.update L1 21 ((a2 + 1 : ℕ) : ℤ) with hL2
  refine Ends.seqAssoc ?_
  refine (sr2sp_lg1_ends (loc := L2) (μ := μ) (e := v 18 +' k 1) (x := 22) (n := r1 + 1)
    (T := T + 20 * LT + 74 + (4 + 20 * a4 + 31))
    hP1 hd (by omega) hw3 ⟨trivial, by simpa using hone, by
      simp only [Expr.val, Op.eval, hL2, hL1, Function.update_of_ne (show (18 : ℕ) ≠ 21 by omega),
        Function.update_of_ne (show (18 : ℕ) ≠ 20 by omega), h18, abs_le]; push_cast; omega⟩
    (by simp [Expr.val, Op.eval, hL2, hL1, h18]) ?_).mono
    (by simp only [Expr.cost]; omega) (fun _ h => h)
  set L3 := Function.update L2 22 ((a3 + 1 : ℕ) : ℤ) with hL3
  refine Ends.seqAssoc ?_
  refine (sr2sp_lg1_ends (loc := L3) (μ := μ) (e := v 19 +' k 1) (x := 23) (n := r2 + 1) (T := T + 20 * LT + 74)
    hP1 hd (by omega) hw4 ⟨trivial, by simpa using hone, by
      simp only [Expr.val, Op.eval, hL3, hL2, hL1, Function.update_of_ne (show (19 : ℕ) ≠ 22 by omega),
        Function.update_of_ne (show (19 : ℕ) ≠ 21 by omega),
        Function.update_of_ne (show (19 : ℕ) ≠ 20 by omega), h19, abs_le]; push_cast; omega⟩
    (by simp [Expr.val, Op.eval, hL3, hL2, hL1, h19]) ?_).mono
    (by simp only [Expr.cost]; omega) (fun _ h => h)
  set L4 := Function.update L3 23 ((a4 + 1 : ℕ) : ℤ) with hL4
  have g12 : L4 12 = w := by simp [hL4, hL3, hL2, hL1, h12]
  have g8 : L4 8 = W := by simp [hL4, hL3, hL2, hL1, h8]
  -- LT and POW
  have eLT : Expr.val ⟨L4, μ⟩ (v 12 +' v 20 +' v 21 +' v 22 +' v 23) = (LT : ℤ) := by
    simp [Expr.val, Op.eval, hL4, hL3, hL2, hL1, h12, hLT, sr2spLT]; ring
  have hLT0 : 0 ≤ (w : ℤ) := by positivity
  refine Ends.seqAssoc (Ends.setThen ?_ ?_ (by sr2sp_cost))
  rotate_left
  · simp [Expr.Safe, Expr.val, Op.eval, abs_le, hL4, hL3, hL2, hL1, h12]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
  rw [eLT]
  set L5 := Function.update L4 24 (LT : ℤ) with hL5
  refine Ends.seqAssoc (Ends.setThen ?_ ⟨trivial, by simp only [Expr.Safe]; push_cast at hW ⊢; omega,
    by simp only [Expr.val, Op.eval, hL5, Function.update_of_ne (show (8 : ℕ) ≠ 24 by omega), g8,
      abs_le]; push_cast at hW ⊢; omega⟩ (by sr2sp_cost))
  have e25 : Expr.val ⟨L5, μ⟩ (v 8 +' k 7) = ((W + 7 : ℕ) : ℤ) := by
    simp [Expr.val, Op.eval, hL5, g8]
  rw [e25]
  set L6 := Function.update L5 25 ((W + 7 : ℕ) : ℤ) with hL6
  refine Ends.pieceThen (sr2sp_tab_ends (base := 25) (cnt := 24) (B := W + 7) (n := LT)
    (by omega) (by omega) (by omega) (by omega) (by simp [hL6]) (by simp [hL6, hL5]) hsp hsw hpw)
    (fun σ ⟨hl, hpow, hm⟩ => ?_) (by sr2sp_cost)
  obtain ⟨loc', μ'⟩ := σ
  have hl' : ∀ j, j ≠ 26 → j ≠ 27 → loc' j = L6 j := hl
  refine (hrest μ' hpow hm loc' (fun j hj => ?_) ?_ ?_ ?_ ?_ ?_ ?_).mono (by sr2sp_cost)
    (fun _ h => h)
  · rw [hl' j (by omega) (by omega)]
    simp [hL6, hL5, hL4, hL3, hL2, hL1, Function.update_apply, show j ≠ 25 by omega,
      show j ≠ 24 by omega, show j ≠ 23 by omega, show j ≠ 22 by omega, show j ≠ 21 by omega,
      show j ≠ 20 by omega]
  all_goals rw [hl' _ (by omega) (by omega)]; simp [hL6, hL5, hL4, hL3, hL2, hL1]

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
# Per-kid pipeline: stage D (`ModSr2StepCorrPipeStD`)

`sr2sp_stD_ends`: the merge call, the mask word at `KEND`, `SOLS = KEND + 1`, `X = TEND − TUP`,
`POW2 = SOLS + 5X³`, `W0 = POW2 + w' + 1`, the table `2^0 … 2^{w'}` at `POW2`, the batcher call
and the back call. The three calls are hypotheses (`Meets` on the memories that arise).
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch.Modular.SharedRows

open Light

local macro "sr2sp_cost" : tactic => `(tactic| (simp only [Expr.cost, Cond.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega))

/-- `POW2 = KEND + 1 + 5 X³`. -/
def sr2spPow2 (KEND X : ℕ) : ℕ := KEND + 1 + 5 * X * X * X

/-- Values of the batcher arguments. -/
def sr2spBatVals (μ2 : ℕ → ℤ) (N cR n1 n2 w' KB KEND W0 S' nI' nJ' a' b' Pc Qc : ℕ)
    (es' : List ℕ) : List ℤ :=
  [(N : ℤ), (cR : ℤ), (n1 : ℤ), (n2 : ℤ), ((2 ^ w' : ℕ) : ℤ), μ2 KB, μ2 (KB + 1), μ2 (KB + 2),
    μ2 (KB + 3), μ2 (KB + 4), μ2 (KB + 5), (KEND : ℤ), 0, 0, ((KEND + 1 : ℕ) : ℤ), (W0 : ℤ),
    (S' : ℤ), (nI' : ℤ), (nJ' : ℤ), (a' : ℤ), (b' : ℤ), (Pc : ℤ), (Qc : ℤ)] ++
    es'.map (fun e : ℕ => (e : ℤ))

section
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **Stage D** (`sr2spStD`). -/
theorem sr2sp_stD_ends {loc μ : ℕ → ℤ}
    {kk iM iB N H TUP TEND OUT ESP w w' cR n1 n2 POW KB S' nI' nJ' a' b' Pc Qc Tm Tb Tk : ℕ}
    {swb : ℤ} {es' : List ℕ} {Rm : ℤ → (ℕ → ℤ) → Prop}
    {Rb : ℕ → (ℕ → ℤ) → (ℕ → ℤ) → ℤ → (ℕ → ℤ) → Prop} {Rk : ℤ → (ℕ → ℤ) → Prop}
    (h0 : loc 0 = (N : ℤ)) (h2 : loc 2 = (H : ℤ)) (h3 : loc 3 = (TUP : ℤ))
    (h4 : loc 4 = (TEND : ℤ)) (h5 : loc 5 = (OUT : ℤ)) (h6 : loc 6 = swb)
    (h7 : loc 7 = (ESP : ℤ)) (h12 : loc 12 = (w : ℤ)) (h13 : loc 13 = (cR : ℤ))
    (h14 : loc 14 = (n1 : ℤ)) (h15 : loc 15 = (n2 : ℤ)) (h25 : loc 25 = (POW : ℤ))
    (h33 : loc 33 = (S' : ℤ)) (h34 : loc 34 = (nI' : ℤ)) (h35 : loc 35 = (nJ' : ℤ))
    (h36 : loc 36 = (a' : ℤ)) (h37 : loc 37 = (b' : ℤ)) (h38 : loc 38 = (Pc : ℤ))
    (h39 : loc 39 = (Qc : ℤ)) (h40 : loc 40 = (w' : ℤ)) (h41 : loc 41 = ((2 ^ w' : ℕ) : ℤ))
    (h42 : loc 42 = (KB : ℤ)) (hTT : TUP ≤ TEND) (hk : es'.length = kk) (hd : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hTw : (TEND : ℤ) ≤ lim.word) (hw64 : (64 : ℤ) ≤ lim.word) (hpw : ((2 ^ (w' + 1) : ℕ) : ℤ) ≤ lim.word)
    (hM : Meets lim P iM (d + 1) [(H : ℤ), (w : ℤ), (w' : ℤ), swb, (POW : ℤ), (KB : ℤ)] μ Tm Rm)
    (hM' : ∀ r μ1, Rm r μ1 → ∃ KEND : ℕ, r = (KEND : ℤ) ∧
      sr2spPow2 KEND (TEND - TUP) + w' + 1 ≤ lim.space ∧ KB + 6 ≤ lim.space ∧
      ESP + kk ≤ KEND ∧ KB ≤ KEND ∧ (∀ q (hq : q < es'.length), μ1 (ESP + q) = (es'[q] : ℤ)))
    (hB : ∀ (KEND : ℕ) (μ1 : ℕ → ℤ), Rm (KEND : ℤ) μ1 → ∀ μ2 : ℕ → ℤ, μ2 KEND = 1 →
      Sr2spPow μ2 (sr2spPow2 KEND (TEND - TUP)) w' →
      (∀ a, a ≠ KEND → (a < sr2spPow2 KEND (TEND - TUP) ∨
        sr2spPow2 KEND (TEND - TUP) + w' + 1 ≤ a) → μ2 a = μ1 a) →
      Meets lim P 2 (d + 1) (sr2spBatVals μ2 N cR n1 n2 w' KB KEND
        (sr2spPow2 KEND (TEND - TUP) + w' + 1) S' nI' nJ' a' b' Pc Qc es') μ2 Tb
        (Rb KEND μ1 μ2))
    (hK : ∀ (KEND : ℕ) (μ1 μ2 : ℕ → ℤ) (r : ℤ) (μ3 : ℕ → ℤ), Rm (KEND : ℤ) μ1 →
      Rb KEND μ1 μ2 r μ3 → ∃ nS : ℕ, r = (nS : ℤ) ∧
      Meets lim P iB (d + 1) [(H : ℤ), (w' : ℤ), swb, (KB : ℤ), ((KEND + 1 : ℕ) : ℤ), (nS : ℤ),
        (sr2spPow2 KEND (TEND - TUP) : ℤ), (OUT : ℤ),
        ((sr2spPow2 KEND (TEND - TUP) + w' + 1 : ℕ) : ℤ)] μ3 Tk Rk) :
    Ends lim P d (sr2spStD kk iM iB) ⟨loc, μ⟩ (Tm + Tb + Tk + 20 * w' + 4 * kk + 300)
      (fun σ => Rk (σ.loc 0) σ.mem) := by
  unfold sr2spStD
  refine Ends.callThen hM (fun r μ1 hp => ?_) ⟨by simp, by simp [Expr.val, h2, h12, h40, h6,
    h25, h42]⟩ hd (by sr2sp_cost)
  obtain ⟨KEND, rfl, hlay, hKB, hES, hKBE, hes1⟩ := hM' r μ1 hp
  set X := TEND - TUP with hX
  have hP2e : sr2spPow2 KEND X = KEND + 1 + 5 * X * X * X := rfl
  set POW2 := sr2spPow2 KEND X with hP2
  have hspw : ((POW2 + w' + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hlay) hsw
  have hX1 : 5 * X ≤ 5 * X * X * X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · simp [h]
    · have : 1 ≤ X * X := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc 5 * X = 5 * X * 1 := by ring
        _ ≤ 5 * X * (X * X) := Nat.mul_le_mul_left _ this
        _ = 5 * X * X * X := by ring
  have hX2 : 5 * X * X ≤ 5 * X * X * X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  push_cast at hspw
  have hKEND : KEND < lim.space := by rw [hP2e] at hlay; omega
  -- the mask word
  refine Ends.storeThen ?_ ⟨trivial, by simp only [Expr.Safe]; push_cast; omega, by
    simp [Limits.Addr, Expr.val]; omega⟩ (by sr2sp_cost)
  simp only [Expr.val, Function.update_self, Int.toNat_natCast, Nat.cast_one]
  set μ1' := Function.update μ1 KEND 1 with hμ1'
  -- SOLS, X, POW2, W0
  refine Ends.setThen ?_ ⟨trivial, by simp only [Expr.Safe]; push_cast; omega, by
    simp [Expr.val, Op.eval, abs_le]; omega⟩ (by sr2sp_cost)
  refine Ends.setThen ?_ ⟨trivial, trivial, by
    simp [Expr.val, Op.eval, Function.update_apply, abs_le, h3, h4]; omega⟩ (by sr2sp_cost)
  have eX : ((TEND : ℤ) - (TUP : ℤ)) = (X : ℤ) := by rw [hX]; push_cast [hTT]; ring
  have hXw : ((5 * X * X * X : ℕ) : ℤ) ≤ POW2 := by rw [hP2e]; push_cast; omega
  have hP2w : (POW2 : ℤ) ≤ lim.word := by push_cast at hspw ⊢; omega
  have hXz : ((5 * X * X * X : ℕ) : ℤ) ≤ POW2 := by rw [hP2e]; push_cast; omega
  have hX1z : ((5 * X : ℕ) : ℤ) ≤ ((5 * X * X * X : ℕ) : ℤ) := by exact_mod_cast hX1
  have hX2z : ((5 * X * X : ℕ) : ℤ) ≤ ((5 * X * X * X : ℕ) : ℤ) := by exact_mod_cast hX2
  push_cast at hXz hX1z hX2z
  have hX0 : (0 : ℤ) ≤ X := by positivity
  have hX0' : (0 : ℤ) ≤ 5 * X * X := by positivity
  have hX0'' : (0 : ℤ) ≤ 5 * X * X * X := by positivity
  refine Ends.setThen ?_ ⟨trivial, ⟨⟨⟨⟨by simp only [Expr.Safe]; push_cast; omega, trivial, by
      simp [Expr.val, Op.eval, abs_le, Function.update_apply, h3, h4, eX]
      first | exact ⟨by linarith, by linarith⟩ | linarith⟩, trivial, by
      simp [Expr.val, Op.eval, abs_le, Function.update_apply, h3, h4, eX]
      first | exact ⟨by linarith, by linarith⟩ | linarith⟩, trivial, by
      simp [Expr.val, Op.eval, abs_le, Function.update_apply, h3, h4, eX]
      first | exact ⟨by linarith, by linarith⟩ | linarith⟩, by
      simp [Expr.val, Op.eval, abs_le, Function.update_apply, h3, h4, eX]
      rw [hP2e] at hP2w; push_cast at hP2w
      first | exact ⟨by linarith, by linarith⟩ | linarith⟩⟩
    (by sr2sp_cost)
  have e46 : ∀ L : ℕ → ℤ, L 44 = ((KEND + 1 : ℕ) : ℤ) → L 45 = (X : ℤ) →
      Expr.val ⟨L, μ1'⟩ (v 44 +' k 5 *' v 45 *' v 45 *' v 45) = (POW2 : ℤ) := by
    intro L a b; simp only [Expr.val, Op.eval, a, b, hP2e]; push_cast; ring
  rw [e46 _ (by simp [Function.update_apply]) (by simp [Function.update_apply, h3, h4, eX])]
  refine Ends.setThen ?_ ⟨⟨trivial, trivial, by
      simp [Expr.val, Op.eval, abs_le, Function.update_apply, h40]; omega⟩, by
      simp only [Expr.Safe]; push_cast; omega, by
      simp [Expr.val, Op.eval, abs_le, Function.update_apply, h40]; omega⟩ (by sr2sp_cost)
  -- the second table
  refine Ends.pieceThen (sr2sp_tab_ends (base := 46) (cnt := 40) (B := POW2) (n := w')
    (by omega) (by omega) (by omega) (by omega) (by simp [Function.update_apply])
    (by simp [Function.update_apply, h40]) hlay hsw hpw) (fun σ ⟨hl, hpow, hm⟩ => ?_)
    (by sr2sp_cost)
  obtain ⟨L2, μ2⟩ := σ
  simp only at hl hpow hm
  have hkeep : ∀ a, a ≠ KEND → (a < POW2 ∨ POW2 + w' + 1 ≤ a) → μ2 a = μ1 a := fun a h1 h2 => by
    rw [hm a h2, hμ1', Function.update_of_ne h1]
  have hm2 : μ2 KEND = 1 := by rw [hm KEND (by left; rw [hP2e]; omega), hμ1', Function.update_self]
  have hL : ∀ j, (j < 26 ∨ (27 < j ∧ j < 43)) → L2 j = loc j := by
    intro j hj
    rw [hl j (by omega) (by omega)]
    simp [Function.update_apply, show j ≠ 43 by omega, show j ≠ 44 by omega,
      show j ≠ 45 by omega, show j ≠ 46 by omega, show j ≠ 47 by omega]
  have hes2 : ∀ q (hq : q < es'.length), μ2 (ESP + q) = (es'[q] : ℤ) := fun q hq => by
    rw [hkeep _ (by omega) (by left; rw [hP2e]; omega), hes1 q hq]
  have l43 : L2 43 = KEND := by rw [hl 43 (by omega) (by omega)]; simp
  have l44 : L2 44 = ((KEND + 1 : ℕ) : ℤ) := by rw [hl 44 (by omega) (by omega)]; simp
  have l46 : L2 46 = POW2 := by rw [hl 46 (by omega) (by omega)]; simp
  have l47 : L2 47 = ((POW2 + w' + 1 : ℕ) : ℤ) := by
    rw [hl 47 (by omega) (by omega)]; simp [Expr.val, Op.eval, Function.update_apply, h40]
  have hca : ((sr2spBatArgs kk).map Expr.cost).sum = 39 + 4 * kk := by
    simp only [sr2spBatArgs, List.map_append, List.sum_append, sr2sp_esArgs_cost]
    simp [Expr.cost] <;> omega
  have k0 := hL 0 (by omega); have k2 := hL 2 (by omega); have k5 := hL 5 (by omega)
  have k6 := hL 6 (by omega); have k7 := hL 7 (by omega); have k13 := hL 13 (by omega)
  have k14 := hL 14 (by omega); have k15 := hL 15 (by omega); have k33 := hL 33 (by omega)
  have k34 := hL 34 (by omega); have k35 := hL 35 (by omega); have k36 := hL 36 (by omega)
  have k37 := hL 37 (by omega); have k38 := hL 38 (by omega); have k39 := hL 39 (by omega)
  have k40 := hL 40 (by omega); have k41 := hL 41 (by omega); have k42 := hL 42 (by omega)
  rw [h0] at k0; rw [h2] at k2; rw [h5] at k5; rw [h6] at k6; rw [h7] at k7; rw [h13] at k13
  rw [h14] at k14; rw [h15] at k15; rw [h33] at k33; rw [h34] at k34; rw [h35] at k35
  rw [h36] at k36; rw [h37] at k37; rw [h38] at k38; rw [h39] at k39; rw [h40] at k40
  rw [h41] at k41; rw [h42] at k42
  have h0w : (0 : ℤ) ≤ lim.word := by omega
  -- the batcher
  refine Ends.callThen (hB KEND μ1 hp μ2 hm2 hpow hkeep) (fun r μ3 hp3 => ?_) ⟨?_, ?_⟩ hd
    (by simp only [Expr.cost, Cond.cost, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]; omega)
  rotate_left
  · have hq : ∀ q : ℕ, q ≤ 5 → (M (v 42 +' k q)).Safe lim ⟨L2, μ2⟩ := fun q hq => by
      simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, abs_le, k42]; push_cast
      refine ⟨⟨trivial, by omega, by omega, by omega⟩, by omega, by omega⟩
    have hq0 : (M (v 42)).Safe lim ⟨L2, μ2⟩ := by
      simp only [Expr.Safe, Expr.val, Limits.Addr, k42]; refine ⟨trivial, by omega, by omega⟩
    have hk0 : (k 0).Safe lim ⟨L2, μ2⟩ := by simp only [Expr.Safe]; push_cast; omega
    rw [sr2spBatArgs, List.forall_mem_append]
    refine ⟨?_, sr2sp_esArgs_safe (σ := ⟨L2, μ2⟩) k7 (by omega) hsw⟩
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    exact ⟨trivial, trivial, trivial, trivial, trivial, hq0, hq 1 (by norm_num),
      hq 2 (by norm_num), hq 3 (by norm_num), hq 4 (by norm_num), hq 5 (by norm_num), trivial,
      hk0, hk0, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      by simp⟩
  · simp only [sr2spBatArgs, sr2spBatVals, List.map_append]
    rw [sr2sp_esArgs_val (σ := ⟨L2, μ2⟩) k7 hk hes2]
    have a1 : ((KB : ℤ) + ((1 : ℕ) : ℤ)).toNat = KB + 1 := by omega
    have a2 : ((KB : ℤ) + ((2 : ℕ) : ℤ)).toNat = KB + 2 := by omega
    have a3 : ((KB : ℤ) + ((3 : ℕ) : ℤ)).toNat = KB + 3 := by omega
    have a4 : ((KB : ℤ) + ((4 : ℕ) : ℤ)).toNat = KB + 4 := by omega
    have a5 : ((KB : ℤ) + ((5 : ℕ) : ℤ)).toNat = KB + 5 := by omega
    simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, l43, l44, l47, k0, k13, k14, k15,
      k41, k42, k33, k34, k35, k36, k37, k38, k39, a1, a2, a3, a4, a5, Int.toNat_natCast]
    simp
    exact hP2
  -- the back call
  obtain ⟨nS, rfl, hK3⟩ := hK KEND μ1 μ2 r μ3 hp hp3
  refine Ends.callLast hK3 (fun r' μ' h => by simpa using h) ⟨fun e he => ?_, ?_⟩ hd
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [Expr.val, Function.update_apply, l44, l46, l47, k2, k40, k6, k42, k5]
    exact hP2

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
# Per-kid pipeline: stage C (`ModSr2StepCorrPipeStC`)

`sr2sp_stC_ends`: the clamped exponents `eS = min(dyR, tA+tB)`, `eI = min(dyA ∸ dyX, t1)`,
`eJ = min(dyB ∸ dyG, t2)`, `ea = min(dyA, tA)`, `eb = min(dyB, tB)`, the caps `2^e` read from the
table at `POW`, `P = ⌈n1/nI'⌉`, `Q = ⌈n2/nJ'⌉`, `w' = min(w, dyW + 4)`, `2^{w'}` and
`KB = POW + LT + 1`, in continuation style.
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch.Modular.SharedRows

open Light

local macro "sr2sp_cost" : tactic => `(tactic| (simp only [Expr.cost, Cond.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega))

section
variable {lim : Limits} {P : Program} {d : ℕ}

theorem sr2sp_cp_le_self (n D : ℕ) (hD : 0 < D) : sr2CP n D ≤ n := by
  unfold sr2CP
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  · apply Nat.div_le_of_le_mul
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by omega⟩
    rw [show m + 1 + (e + 1) - 1 = m + e + 1 by omega]
    nlinarith

/-- `x := (b ∸ a)` by a guarded subtraction (`x` holds `0` before). -/
theorem sr2sp_tsub_ends {loc μ : ℕ → ℤ} {x A B T : ℕ} {ea eb : Expr} {s : Stmt}
    {Q : State → Prop} (hx : loc x = 0) (hA : ea.val ⟨loc, μ⟩ = (A : ℤ))
    (hB : eb.val ⟨loc, μ⟩ = (B : ℤ)) (hsa : ea.Safe lim ⟨loc, μ⟩) (hsb : eb.Safe lim ⟨loc, μ⟩)
    (hBw : (B : ℤ) ≤ lim.word) (hA0 : (0 : ℤ) ≤ lim.word)
    (hrest : Ends lim P d s ⟨Function.update loc x ((B - A : ℕ) : ℤ), μ⟩
      (T - (2 * (ea.cost + eb.cost) + 4)) Q) (hT : 2 * (ea.cost + eb.cost) + 4 ≤ T) :
    Ends lim P d (.ite (ea <' eb) (.set x (eb -' ea)) .skip ;; s) ⟨loc, μ⟩ T Q := by
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_) ⟨hsa, hsb⟩ (by simp only [Cond.cost]; omega)
  · simp only [Cond.Holds, hA, hB] at hc
    have hc' : A < B := by exact_mod_cast hc
    refine Ends.setThen ?_ ⟨hsb, hsa, by
      simp only [Expr.val, Op.eval, hA, hB, abs_le]; constructor <;> omega⟩
      (by simp only [Expr.cost, Cond.cost]; omega)
    have e : Expr.val ⟨loc, μ⟩ (eb -' ea) = ((B - A : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, hA, hB]; push_cast [hc'.le]; ring
    rw [e]
    exact hrest.mono (by simp only [Expr.cost, Cond.cost]; omega) (fun _ h => h)
  · simp only [Cond.Holds, hA, hB, not_lt] at hc
    have hc' : B ≤ A := by exact_mod_cast hc
    refine Ends.skipThen ?_
    have e : Function.update loc x ((B - A : ℕ) : ℤ) = loc := by
      rw [show B - A = 0 by omega, Nat.cast_zero, ← hx, Function.update_eq_self]
    rw [e] at hrest
    exact hrest.mono (by simp only [Expr.cost, Cond.cost]; omega) (fun _ h => h)

/-- Reading `2^e` from the table. -/
theorem sr2sp_tab_read {loc μ : ℕ → ℤ} {POW n e : ℕ} {xb xe : ℕ} (hpow : Sr2spPow μ POW n)
    (hb : loc xb = (POW : ℤ)) (he : loc xe = (e : ℤ)) (hen : e ≤ n)
    (hsp : POW + n + 1 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    (M (v xb +' v xe)).Safe lim ⟨loc, μ⟩ ∧
      (M (v xb +' v xe)).val ⟨loc, μ⟩ = ((2 ^ e : ℕ) : ℤ) := by
  have h1 : ((POW : ℤ) + (e : ℤ)).toNat = POW + e := by omega
  simp only [Expr.Safe, Expr.val, Op.eval, hb, he, h1, Limits.Addr, abs_le]
  refine ⟨⟨⟨trivial, trivial, by omega, by omega⟩, by omega, by omega⟩, hpow e hen⟩

/-- `x := 2^e` read from the table, then the rest. -/
theorem sr2sp_tab_setThen {loc μ : ℕ → ℤ} {POW n e x xb xe T : ℕ} {s : Stmt} {Q : State → Prop}
    (hpow : Sr2spPow μ POW n) (hb : loc xb = (POW : ℤ)) (he : loc xe = (e : ℤ)) (hen : e ≤ n)
    (hsp : POW + n + 1 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hrest : Ends lim P d s ⟨Function.update loc x ((2 ^ e : ℕ) : ℤ), μ⟩ (T - 5) Q)
    (hT : 5 ≤ T) : Ends lim P d (.set x (M (v xb +' v xe)) ;; s) ⟨loc, μ⟩ T Q := by
  obtain ⟨hs, hv⟩ := sr2sp_tab_read hpow hb he hen hsp hsw
  refine Ends.setThen ?_ hs (by simp only [Expr.cost]; omega)
  rw [hv]
  exact hrest.mono (by simp only [Expr.cost]; omega) (fun _ h => h)

set_option maxHeartbeats 4000000 in
/-- **Stage C** (`sr2spStC`), in continuation style. -/
theorem sr2sp_stC_ends {loc μ : ℕ → ℤ} {W w n1 n2 t1 t2 tA tB LT POW DR DA DB DX DG DW T : ℕ}
    {s : Stmt} {Q : State → Prop}
    (h8 : loc 8 = (W : ℤ)) (h12 : loc 12 = (w : ℤ)) (h14 : loc 14 = (n1 : ℤ))
    (h15 : loc 15 = (n2 : ℤ)) (h20 : loc 20 = (t1 : ℤ)) (h21 : loc 21 = (t2 : ℤ))
    (h22 : loc 22 = (tA : ℤ)) (h23 : loc 23 = (tB : ℤ)) (h24 : loc 24 = (LT : ℤ))
    (h25 : loc 25 = (POW : ℤ)) (hLT : LT = w + t1 + t2 + tA + tB)
    (r0 : μ W = (DR : ℤ)) (r1 : μ (W + 1) = (DA : ℤ))
    (r2 : μ (W + 2) = (DB : ℤ)) (r3 : μ (W + 3) = (DX : ℤ))
    (r4 : μ (W + 4) = (DG : ℤ)) (r5 : μ (W + 5) = (DW : ℤ))
    (hpow : Sr2spPow μ POW LT) (hWs : W + 6 ≤ lim.space) (hPs : POW + LT + 1 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hDA : (DA : ℤ) ≤ lim.word) (hDB : (DB : ℤ) ≤ lim.word)
    (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2) (ht1 : 2 ^ t1 ≤ 2 * n1) (ht2 : 2 ^ t2 ≤ 2 * n2)
    (hc1 : (((n1 + 1) * (2 * n1) : ℕ) : ℤ) ≤ lim.word)
    (hc2 : (((n2 + 1) * (2 * n2) : ℕ) : ℤ) ≤ lim.word)
    (hw4 : ((w + 4 : ℕ) : ℤ) ≤ lim.word)
    (hrest : ∀ loc' : ℕ → ℤ, (∀ j, (j < 26 ∨ 42 < j) → loc' j = loc j) →
      loc' 28 = ((min DR (tA + tB) : ℕ) : ℤ) → loc' 29 = ((min (DA - DX) t1 : ℕ) : ℤ) →
      loc' 30 = ((min (DB - DG) t2 : ℕ) : ℤ) → loc' 31 = ((min DA tA : ℕ) : ℤ) →
      loc' 32 = ((min DB tB : ℕ) : ℤ) →
      loc' 33 = ((2 ^ min DR (tA + tB) : ℕ) : ℤ) → loc' 34 = ((2 ^ min (DA - DX) t1 : ℕ) : ℤ) →
      loc' 35 = ((2 ^ min (DB - DG) t2 : ℕ) : ℤ) → loc' 36 = ((2 ^ min DA tA : ℕ) : ℤ) →
      loc' 37 = ((2 ^ min DB tB : ℕ) : ℤ) →
      loc' 38 = (sr2CP n1 (2 ^ min (DA - DX) t1) : ℤ) →
      loc' 39 = (sr2CP n2 (2 ^ min (DB - DG) t2) : ℤ) →
      loc' 40 = ((min w (DW + 4) : ℕ) : ℤ) → loc' 41 = ((2 ^ min w (DW + 4) : ℕ) : ℤ) →
      loc' 42 = ((POW + LT + 1 : ℕ) : ℤ) → Ends lim P d s ⟨loc', μ⟩ T Q) :
    Ends lim P d (sr2spStC ;; s) ⟨loc, μ⟩ (T + 12 * n1 + 12 * n2 + 400) Q := by
  have hPw : ((POW + LT + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hPs) hsw
  have hWw : ((W + 6 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hWs) hsw
  push_cast at hPw hWw hw4
  have q1 : ((W : ℤ) + 1).toNat = W + 1 := by omega
  have q2 : ((W : ℤ) + 2).toNat = W + 2 := by omega
  have q3 : ((W : ℤ) + 3).toNat = W + 3 := by omega
  have q4 : ((W : ℤ) + 4).toNat = W + 4 := by omega
  have q5 : ((W : ℤ) + 5).toNat = W + 5 := by omega
  unfold sr2spStC
  -- eS
  refine Ends.seqAssoc (Ends.setThen ?_ (by
    simp [Expr.Safe, Expr.val, Limits.Addr, h8, q1, q2, q3, q4, q5]; omega) (by sr2sp_cost))
  refine Ends.seqAssoc (Ends.setThen ?_ (by
    simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, abs_le, h22, h23]; omega)
    (by sr2sp_cost))
  refine Ends.seqAssoc (Ends.pieceThen (sr2sp_min_ends (a := 28) (b := 26) (x := (DR : ℤ))
    (y := ((tA + tB : ℕ) : ℤ)) (by simp [Expr.val, h8, q1, q2, q3, q4, q5, r0])
    (by simp [Expr.val, Op.eval, h22, h23])) (fun σ ⟨hl, hm⟩ => ?_) (by sr2sp_cost))
  obtain ⟨L1, μ1⟩ := σ
  simp only at hl hm
  subst hl hm
  -- eI
  refine Ends.seqAssoc (Ends.setThen ?_ (by simp [Expr.Safe]; omega) (by sr2sp_cost))
  refine Ends.seqAssoc (sr2sp_tsub_ends (x := 29) (A := DX) (B := DA)
    (by simp [Expr.val]) (by simp [Expr.val, Op.eval, Function.update_apply, h8, q1, q2, q3, q4, q5, r3])
    (by simp [Expr.val, Op.eval, Function.update_apply, h8, q1, q2, q3, q4, q5, r1])
    (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, Limits.Addr, abs_le, h8, q1, q2, q3, q4, q5];
        omega)
    (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, Limits.Addr, abs_le, h8, q1, q2, q3, q4, q5];
        omega) hDA (by omega) ?_ (by sr2sp_cost))
  refine Ends.seqAssoc (Ends.pieceThen (sr2sp_min_ends (a := 29) (b := 20)
    (x := ((DA - DX : ℕ) : ℤ)) (y := (t1 : ℤ)) (by simp) (by simp [Function.update_apply, h20]))
    (fun σ ⟨hl, hm⟩ => ?_) (by sr2sp_cost))
  obtain ⟨L2, μ2⟩ := σ
  simp only at hl hm
  subst hl hm
  -- eJ
  refine Ends.seqAssoc (Ends.setThen ?_ (by simp [Expr.Safe]; omega) (by sr2sp_cost))
  refine Ends.seqAssoc (sr2sp_tsub_ends (x := 30) (A := DG) (B := DB)
    (by simp [Expr.val]) (by simp [Expr.val, Op.eval, Function.update_apply, h8, q1, q2, q3, q4, q5, r4])
    (by simp [Expr.val, Op.eval, Function.update_apply, h8, q1, q2, q3, q4, q5, r2])
    (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, Limits.Addr, abs_le, h8, q1, q2, q3, q4, q5];
        omega)
    (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, Limits.Addr, abs_le, h8, q1, q2, q3, q4, q5];
        omega) hDB (by omega) ?_ (by sr2sp_cost))
  refine Ends.seqAssoc (Ends.pieceThen (sr2sp_min_ends (a := 30) (b := 21)
    (x := ((DB - DG : ℕ) : ℤ)) (y := (t2 : ℤ)) (by simp) (by simp [Function.update_apply, h21]))
    (fun σ ⟨hl, hm⟩ => ?_) (by sr2sp_cost))
  obtain ⟨L3, μ3⟩ := σ
  simp only at hl hm
  subst hl hm
  -- ea, eb
  refine Ends.seqAssoc (Ends.setThen ?_ (by
    simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, Limits.Addr, abs_le, h8, q1, q2, q3, q4, q5]; omega)
    (by sr2sp_cost))
  refine Ends.seqAssoc (Ends.pieceThen (sr2sp_min_ends (a := 31) (b := 22)
    (x := (DA : ℤ)) (y := (tA : ℤ)) (by simp [Expr.val, Op.eval, h8, q1, q2, q3, q4, q5, r1])
    (by simp [Function.update_apply, h22])) (fun σ ⟨hl, hm⟩ => ?_) (by sr2sp_cost))
  obtain ⟨L4, μ4⟩ := σ
  simp only at hl hm
  subst hl hm
  refine Ends.seqAssoc (Ends.setThen ?_ (by
    simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, Limits.Addr, abs_le, h8, q1, q2, q3, q4, q5]; omega)
    (by sr2sp_cost))
  refine Ends.seqAssoc (Ends.pieceThen (sr2sp_min_ends (a := 32) (b := 23)
    (x := (DB : ℤ)) (y := (tB : ℤ)) (by simp [Expr.val, Op.eval, Function.update_apply, h8, q1, q2, q3, q4, q5, r2])
    (by simp [Function.update_apply, h23])) (fun σ ⟨hl, hm⟩ => ?_) (by sr2sp_cost))
  obtain ⟨L5, μ5⟩ := σ
  simp only at hl hm
  subst hl hm
  -- the caps
  have hlt : ∀ a b : ℕ, a ≤ b → b ≤ LT → a ≤ LT := fun a b h1 h2 => h1.trans h2
  refine Ends.seqAssoc (sr2sp_tab_setThen (x := 33) (e := min DR (tA + tB)) hpow
    (by simp [Function.update_apply, h25]) (by simp [Function.update_apply])
    (by omega) hPs hsw ?_ (by sr2sp_cost))
  refine Ends.seqAssoc (sr2sp_tab_setThen (x := 34) (e := min (DA - DX) t1) hpow
    (by simp [Function.update_apply, h25]) (by simp [Function.update_apply])
    (by omega) hPs hsw ?_ (by sr2sp_cost))
  refine Ends.seqAssoc (sr2sp_tab_setThen (x := 35) (e := min (DB - DG) t2) hpow
    (by simp [Function.update_apply, h25]) (by simp [Function.update_apply])
    (by omega) hPs hsw ?_ (by sr2sp_cost))
  refine Ends.seqAssoc (sr2sp_tab_setThen (x := 36) (e := min DA tA) hpow
    (by simp [Function.update_apply, h25]) (by simp [Function.update_apply])
    (by omega) hPs hsw ?_ (by sr2sp_cost))
  refine Ends.seqAssoc (sr2sp_tab_setThen (x := 37) (e := min DB tB) hpow
    (by simp [Function.update_apply, h25]) (by simp [Function.update_apply])
    (by omega) hPs hsw ?_ (by sr2sp_cost))
  -- P and Q
  have hD1 : 2 ^ min (DA - DX) t1 ≤ 2 * n1 :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _)).trans ht1
  have hD2 : 2 ^ min (DB - DG) t2 ≤ 2 * n2 :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _)).trans ht2
  have hcp1 := sr2sp_cp_le_self n1 (2 ^ min (DA - DX) t1) (Nat.two_pow_pos _)
  have hcp2 := sr2sp_cp_le_self n2 (2 ^ min (DB - DG) t2) (Nat.two_pow_pos _)
  have hcw1 : (((sr2CP n1 (2 ^ min (DA - DX) t1) + 1) * 2 ^ min (DA - DX) t1 : ℕ) : ℤ) ≤
      lim.word := le_trans (by exact_mod_cast Nat.mul_le_mul (by omega) hD1) hc1
  have hcw2 : (((sr2CP n2 (2 ^ min (DB - DG) t2) + 1) * 2 ^ min (DB - DG) t2 : ℕ) : ℤ) ≤
      lim.word := le_trans (by exact_mod_cast Nat.mul_le_mul (by omega) hD2) hc2
  refine Ends.seqAssoc (Ends.pieceThen (sr2sp_ceil_ends (dst := 38) (dl := 34) (nl := 14)
    (D := 2 ^ min (DA - DX) t1) (n := n1) (by omega) (by omega)
    (by simp [Function.update_apply]) (by simp [Function.update_apply, h14])
    (Nat.two_pow_pos _) hcw1) (fun σ ⟨hl, hm⟩ => ?_) (by sr2sp_cost))
  obtain ⟨L6, μ6⟩ := σ
  simp only at hl hm
  subst hl hm
  refine Ends.seqAssoc (Ends.pieceThen (sr2sp_ceil_ends (dst := 39) (dl := 35) (nl := 15)
    (D := 2 ^ min (DB - DG) t2) (n := n2) (by omega) (by omega)
    (by simp [Function.update_apply]) (by simp [Function.update_apply, h15])
    (Nat.two_pow_pos _) hcw2) (fun σ ⟨hl, hm⟩ => ?_) (by sr2sp_cost))
  obtain ⟨L7, μ7⟩ := σ
  simp only at hl hm
  subst hl hm
  -- w'
  refine Ends.seqAssoc (Ends.setThen ?_ (by
    simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, Limits.Addr, abs_le, h8, q5];
    omega) (by sr2sp_cost))
  refine Ends.seqAssoc (Ends.pieceThen (sr2sp_min_ends (a := 40) (b := 12)
    (x := (DW : ℤ)) (y := (w : ℤ)) (by simp [Expr.val, Op.eval, h8, q5, r5])
    (by simp [Function.update_apply, h12])) (fun σ ⟨hl, hm⟩ => ?_) (by sr2sp_cost))
  obtain ⟨L8, μ8⟩ := σ
  simp only at hl hm
  subst hl hm
  refine Ends.seqAssoc (Ends.setThen ?_ (by
    simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, abs_le]; omega) (by sr2sp_cost))
  refine Ends.seqAssoc (Ends.pieceThen (sr2sp_min_ends (a := 40) (b := 12)
    (x := ((min w (DW + 4) : ℕ) : ℤ) + 0 + ((min DW w : ℕ) : ℤ) + 4 - ((min w (DW + 4) : ℕ) : ℤ))
    (y := (w : ℤ)) (by simp [Expr.val, Op.eval]; omega)
    (by simp [Function.update_apply, h12])) (fun σ ⟨hl, hm⟩ => ?_) (by sr2sp_cost))
  obtain ⟨L9, μ9⟩ := σ
  simp only at hl hm
  subst hl hm
  refine Ends.seqAssoc (sr2sp_tab_setThen (x := 41) (e := min w (DW + 4)) hpow
    (by simp [Function.update_apply, h25]) (by simp [Function.update_apply] <;> omega)
    (by omega) hPs hsw ?_ (by sr2sp_cost))
  refine Ends.setThen ?_ (by
    simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, abs_le, h24, h25]; omega)
    (by sr2sp_cost)
  refine (hrest _ (fun j hj => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono
    (by sr2sp_cost) (fun _ h => h)
  · simp [Function.update_apply, show j ≠ 26 by omega, show j ≠ 28 by omega,
      show j ≠ 29 by omega, show j ≠ 30 by omega, show j ≠ 31 by omega, show j ≠ 32 by omega,
      show j ≠ 33 by omega, show j ≠ 34 by omega, show j ≠ 35 by omega, show j ≠ 36 by omega,
      show j ≠ 37 by omega, show j ≠ 38 by omega, show j ≠ 39 by omega, show j ≠ 40 by omega,
      show j ≠ 41 by omega, show j ≠ 42 by omega]
  all_goals simp [Function.update_apply, Expr.val, Op.eval, h24, h25]
  all_goals omega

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
# W7 RAM, step 4: output bookkeeping of the batcher (`ModSr2BatchRamDrvOut`)

* `Sr2bOutInv`: after the batches `done`, the output region holds the expanded child outputs of
  those batches, in order (`sr2bAcc`); `Sr2bOutInv.snoc` adds one batch, `Sr2bOutInv.final`
  closes with `sr2Batch_list`, and `Sr2bOutInv.cnt_add_le` bounds the room needed by the next
  batch (`cnt + #sols_β ≤ #sols`).
* The batch order of the RAM driver: `sr2bBq p q` (the batches of `(p, q)`), `sr2bBp p q`
  (`q' < q`), `sr2bBall p` (`p' < p`); `sr2bBall P` is duplicate-free and complete, and every
  prefix `Ball p ++ Bp p q ++ (Bq p q).take c` is a prefix of it.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Concatenation of two segments. -/
lemma sr2bSeg_append {μ : ℕ → ℤ} {a : ℕ} {l₁ l₂ : List ℤ} (h₁ : Seg μ a l₁)
    (h₂ : Seg μ (a + l₁.length) l₂) : Seg μ a (l₁ ++ l₂) := by
  intro i hi
  by_cases h : i < l₁.length
  · rw [List.getElem_append_left h]; exact h₁ i h
  · rw [List.getElem_append_right (by omega)]
    have := h₂ (i - l₁.length) (by simp at hi; omega)
    rwa [show a + l₁.length + (i - l₁.length) = a + i by omega] at this

section OutInv
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {S nI nJ a b : ℕ} {ι : Type}
  (plan : Sr2BatchPlan inst S nI nJ a b ι) (eyMask : Fin numI → Fin numJ → Bool)

/-- The original records written for the batches `done` (child outputs `outs`). -/
def sr2bAcc (outs : ι → List (SrSol S nI nJ w)) (done : List ι) : List (SrSol numR numI numJ w) :=
  done.flatMap fun β => (outs β).filterMap (sr2BatchExpand plan β)

/-- **Output invariant** after the batches `done`: `cnt` records at `OUT`. -/
def Sr2bOutInv (OUT : ℕ) (done : List ι) (cnt : ℕ) (mem : ℕ → ℤ) : Prop :=
  ∃ outs : ι → List (SrSol S nI nJ w),
    (∀ β ∈ done, (outs β).Nodup ∧
      (outs β).toFinset = srListSolsMasked (sr2BatchChild plan β) (sr2BatchMask plan eyMask β)) ∧
    Seg mem OUT ((sr2bAcc plan outs done).flatMap srSolWords) ∧
    cnt = (sr2bAcc plan outs done).length

lemma sr2b_filterMap_len (β : ι) :
    ∀ out : List (SrSol S nI nJ w),
      (∀ s' ∈ out, s' ∈ srListSolsMasked (sr2BatchChild plan β) (sr2BatchMask plan eyMask β)) →
      (out.filterMap (sr2BatchExpand plan β)).length = out.length
  | [], _ => rfl
  | s' :: out, h => by
    obtain ⟨s, he, -⟩ := sr2Batch_sound plan eyMask _ β s'
      (by rw [sr2SolsBy_add]; exact h s' List.mem_cons_self)
    rw [List.filterMap_cons_some he, List.length_cons, List.length_cons,
      sr2b_filterMap_len β out fun t ht => h t (List.mem_cons_of_mem _ ht)]

lemma sr2b_out_len {β : ι} {out : List (SrSol S nI nJ w)} (hnd : out.Nodup)
    (hfs : out.toFinset = srListSolsMasked (sr2BatchChild plan β) (sr2BatchMask plan eyMask β)) :
    (out.filterMap (sr2BatchExpand plan β)).length =
      (srListSolsMasked (sr2BatchChild plan β) (sr2BatchMask plan eyMask β)).card := by
  rw [sr2b_filterMap_len plan eyMask β out fun s hs => by rw [← hfs]; exact List.mem_toFinset.mpr hs,
    ← hfs, List.toFinset_card_of_nodup hnd]

lemma sr2bAcc_len {outs : ι → List (SrSol S nI nJ w)} {done : List ι}
    (h : ∀ β ∈ done, (outs β).Nodup ∧
      (outs β).toFinset = srListSolsMasked (sr2BatchChild plan β) (sr2BatchMask plan eyMask β)) :
    (sr2bAcc plan outs done).length =
      (done.map fun β => (srListSolsMasked (sr2BatchChild plan β)
        (sr2BatchMask plan eyMask β)).card).sum := by
  unfold sr2bAcc
  rw [List.length_flatMap]
  congr 1
  exact List.map_congr_left fun β hβ => sr2b_out_len plan eyMask (h β hβ).1 (h β hβ).2

lemma sr2bOutInv_nil (OUT : ℕ) (mem : ℕ → ℤ) : Sr2bOutInv plan eyMask OUT [] 0 mem :=
  ⟨fun _ => [], fun _ h => absurd h List.not_mem_nil, by simp [sr2bAcc], by simp [sr2bAcc]⟩

lemma Sr2bOutInv.congr {OUT cnt : ℕ} {done : List ι} {mem mem' : ℕ → ℤ}
    (h : Sr2bOutInv plan eyMask OUT done cnt mem)
    (hk : ∀ y, OUT ≤ y → y < OUT + 5 * cnt → mem' y = mem y) :
    Sr2bOutInv plan eyMask OUT done cnt mem' := by
  obtain ⟨outs, ho, hs, hc⟩ := h
  refine ⟨outs, ho, hs.congr fun i hi => hk _ (by omega) ?_, hc⟩
  rw [srSolWords_flatMap_length] at hi; omega

lemma Sr2bOutInv.snoc {OUT cnt : ℕ} {done : List ι} {mem mem' : ℕ → ℤ} {β : ι}
    {out : List (SrSol S nI nJ w)}
    (h : Sr2bOutInv plan eyMask OUT done cnt mem) (hβ : β ∉ done) (hnd : out.Nodup)
    (hfs : out.toFinset = srListSolsMasked (sr2BatchChild plan β) (sr2BatchMask plan eyMask β))
    (hk : ∀ y, OUT ≤ y → y < OUT + 5 * cnt → mem' y = mem y)
    (hseg : Seg mem' (OUT + 5 * cnt) ((out.filterMap (sr2BatchExpand plan β)).flatMap srSolWords)) :
    Sr2bOutInv plan eyMask OUT (done ++ [β]) (cnt + out.length) mem' := by
  classical
  obtain ⟨outs, ho, hs, hc⟩ := h.congr plan eyMask hk
  have e : sr2bAcc plan (Function.update outs β out) done = sr2bAcc plan outs done := by
    unfold sr2bAcc
    refine List.flatMap_congr fun β' hβ' => ?_
    rw [Function.update_of_ne (fun h => hβ (by rw [← h]; exact hβ'))]
  have e2 : sr2bAcc plan (Function.update outs β out) (done ++ [β]) =
      sr2bAcc plan outs done ++ out.filterMap (sr2BatchExpand plan β) := by
    rw [← e]; unfold sr2bAcc; simp
  refine ⟨Function.update outs β out, fun β' hβ' => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hβ' with h' | h'
    · rw [Function.update_of_ne (fun h => hβ (by rw [← h]; exact h'))]; exact ho β' h'
    · rw [List.mem_singleton.mp h', Function.update_self]; exact ⟨hnd, hfs⟩
  · rw [e2, List.flatMap_append]
    refine sr2bSeg_append hs ?_
    rw [srSolWords_flatMap_length, ← hc]; exact hseg
  · rw [e2, List.length_append, ← hc,
      sr2b_filterMap_len plan eyMask β out fun s hs => by
        rw [← hfs]; exact List.mem_toFinset.mpr hs]

/-- Room for the next batch: `cnt + #sols_β ≤ #sols`. -/
lemma Sr2bOutInv.cnt_add_le [Fintype ι] {OUT cnt : ℕ} {done : List ι} {mem : ℕ → ℤ} {β : ι}
    (h : Sr2bOutInv plan eyMask OUT done cnt mem) (hnd : (done ++ [β]).Nodup) :
    cnt + (srListSolsMasked (sr2BatchChild plan β) (sr2BatchMask plan eyMask β)).card ≤
      (srListSolsMasked inst eyMask).card := by
  classical
  obtain ⟨outs, ho, -, hc⟩ := h
  rw [hc, sr2bAcc_len plan eyMask ho, ← sr2Batch_masked_card_sum plan eyMask]
  set g := fun β => (srListSolsMasked (sr2BatchChild plan β) (sr2BatchMask plan eyMask β)).card
  have : (done.map g).sum + g β = ((done ++ [β]).map g).sum := by simp
  rw [show (srListSolsMasked (sr2BatchChild plan β) (sr2BatchMask plan eyMask β)).card = g β
    from rfl, this, ← List.sum_toFinset g hnd]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **Closing**: when `done` lists every batch once, the output is the masked solution list. -/
lemma Sr2bOutInv.final {OUT cnt : ℕ} {done : List ι} {mem : ℕ → ℤ}
    (h : Sr2bOutInv plan eyMask OUT done cnt mem) (hnd : done.Nodup) (hall : ∀ β, β ∈ done) :
    ∃ outList : List (SrSol numR numI numJ w), outList.Nodup ∧
      outList.toFinset = srListSolsMasked inst eyMask ∧ cnt = outList.length ∧
      Seg mem OUT (outList.flatMap srSolWords) := by
  obtain ⟨outs, ho, hs, hc⟩ := h
  obtain ⟨h1, h2⟩ := sr2Batch_list plan eyMask done hnd hall outs fun β => ho β (hall β)
  exact ⟨_, h1, h2, hc, hs⟩

end OutInv

/-! ## The batch order of the driver -/

section Order
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  (csr : SrListCsr inst μ) (S nI nJ a b : ℕ)

/-- The batches of interval pair `(p, q)`. -/
def sr2bBq (p q : ℕ) : List (sr2bIdx csr S nI nJ a b) :=
  if h : p < sr2CP numI nI ∧ q < sr2CP numJ nJ then
    (List.finRange (sr2bNB csr S nI nJ a b p q)).map fun c => ⟨(⟨p, h.1⟩, ⟨q, h.2⟩), c⟩
  else []

/-- The batches of `(p, q')`, `q' < q`. -/
def sr2bBp (p q : ℕ) : List (sr2bIdx csr S nI nJ a b) :=
  (List.range q).flatMap (sr2bBq csr S nI nJ a b p)

/-- The batches of `(p', q)`, `p' < p`. -/
def sr2bBall (p : ℕ) : List (sr2bIdx csr S nI nJ a b) :=
  (List.range p).flatMap fun p' => sr2bBp csr S nI nJ a b p' (sr2CP numJ nJ)

variable {csr S nI nJ a b}

lemma mem_sr2bBq {p q : ℕ} {β : sr2bIdx csr S nI nJ a b} :
    β ∈ sr2bBq csr S nI nJ a b p q ↔ β.1.1.val = p ∧ β.1.2.val = q := by
  unfold sr2bBq
  split_ifs with h
  · simp only [List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨β.2, rfl⟩
  · simp only [List.not_mem_nil, false_iff]
    rintro ⟨rfl, rfl⟩; exact h ⟨β.1.1.isLt, β.1.2.isLt⟩

lemma sr2bBq_nodup (p q : ℕ) : (sr2bBq csr S nI nJ a b p q).Nodup := by
  unfold sr2bBq
  split_ifs with h
  · refine (List.nodup_finRange _).map fun c c' e => ?_
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e; exact e
  · exact List.nodup_nil

lemma sr2bBq_length (p q : ℕ) (hp : p < sr2CP numI nI) (hq : q < sr2CP numJ nJ) :
    (sr2bBq csr S nI nJ a b p q).length = sr2bNB csr S nI nJ a b p q := by
  unfold sr2bBq; rw [dif_pos ⟨hp, hq⟩]; simp

lemma sr2bBq_get (p q c : ℕ) (hp : p < sr2CP numI nI) (hq : q < sr2CP numJ nJ)
    (hc : c < (sr2bBq csr S nI nJ a b p q).length) :
    (sr2bBq csr S nI nJ a b p q)[c] =
      ⟨(⟨p, hp⟩, ⟨q, hq⟩), ⟨c, by rwa [sr2bBq_length p q hp hq] at hc⟩⟩ := by
  unfold sr2bBq
  simp only [dif_pos (And.intro hp hq), List.getElem_map, List.getElem_finRange]
  rfl

lemma mem_sr2bBp {p q : ℕ} {β : sr2bIdx csr S nI nJ a b} :
    β ∈ sr2bBp csr S nI nJ a b p q ↔ β.1.1.val = p ∧ β.1.2.val < q := by
  unfold sr2bBp
  simp only [List.mem_flatMap, List.mem_range, mem_sr2bBq]
  constructor
  · rintro ⟨q', hq', h1, rfl⟩; exact ⟨h1, hq'⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, h2, h1, rfl⟩

lemma mem_sr2bBall {p : ℕ} {β : sr2bIdx csr S nI nJ a b} :
    β ∈ sr2bBall csr S nI nJ a b p ↔ β.1.1.val < p := by
  unfold sr2bBall
  simp only [List.mem_flatMap, List.mem_range, mem_sr2bBp]
  constructor
  · rintro ⟨p', hp', rfl, -⟩; exact hp'
  · intro h; exact ⟨_, h, rfl, β.1.2.isLt⟩

lemma sr2bBp_nodup (p q : ℕ) : (sr2bBp csr S nI nJ a b p q).Nodup := by
  unfold sr2bBp
  refine List.nodup_flatMap.mpr ⟨fun q _ => sr2bBq_nodup p q, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro q₁ q₂ _ _ hne β h₁ h₂
  exact hne ((mem_sr2bBq.mp h₁).2.symm.trans (mem_sr2bBq.mp h₂).2)

lemma sr2bBall_nodup (p : ℕ) : (sr2bBall csr S nI nJ a b p).Nodup := by
  unfold sr2bBall
  refine List.nodup_flatMap.mpr ⟨fun p _ => sr2bBp_nodup p _, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro p₁ p₂ _ _ hne β h₁ h₂
  exact hne ((mem_sr2bBp.mp h₁).1.symm.trans (mem_sr2bBp.mp h₂).1)

lemma sr2bBp_succ (p q : ℕ) :
    sr2bBp csr S nI nJ a b p (q + 1) = sr2bBp csr S nI nJ a b p q ++ sr2bBq csr S nI nJ a b p q := by
  unfold sr2bBp; rw [List.range_succ, List.flatMap_append]; simp

lemma sr2bBall_succ (p : ℕ) :
    sr2bBall csr S nI nJ a b (p + 1) =
      sr2bBall csr S nI nJ a b p ++ sr2bBp csr S nI nJ a b p (sr2CP numJ nJ) := by
  unfold sr2bBall; rw [List.range_succ, List.flatMap_append]; simp

lemma sr2bBp_prefix (p : ℕ) {q q' : ℕ} (h : q ≤ q') :
    sr2bBp csr S nI nJ a b p q <+: sr2bBp csr S nI nJ a b p q' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => rw [sr2bBp_succ]; exact ih.trans (List.prefix_append _ _)

lemma sr2bBall_prefix {p p' : ℕ} (h : p ≤ p') :
    sr2bBall csr S nI nJ a b p <+: sr2bBall csr S nI nJ a b p' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => rw [sr2bBall_succ]; exact ih.trans (List.prefix_append _ _)

/-- The batches done before `(p, q, c)`, with `(p, q, c)` itself, form a prefix of the full
order. -/
lemma sr2bDone_prefix {p q c : ℕ} (hp : p < sr2CP numI nI) (hq : q < sr2CP numJ nJ) :
    sr2bBall csr S nI nJ a b p ++ sr2bBp csr S nI nJ a b p q ++
        (sr2bBq csr S nI nJ a b p q).take c <+:
      sr2bBall csr S nI nJ a b (sr2CP numI nI) := by
  refine List.IsPrefix.trans ?_ (sr2bBall_prefix (Nat.succ_le_of_lt hp))
  rw [sr2bBall_succ, List.append_assoc]
  refine (List.prefix_append_right_inj _).mpr ?_
  refine List.IsPrefix.trans ?_ (sr2bBp_prefix p (Nat.succ_le_of_lt hq))
  rw [sr2bBp_succ]
  exact (List.prefix_append_right_inj _).mpr (List.take_prefix _ _)

lemma sr2bBall_all (β : sr2bIdx csr S nI nJ a b) : β ∈ sr2bBall csr S nI nJ a b (sr2CP numI nI) :=
  mem_sr2bBall.mpr β.1.1.isLt

lemma sr2bDone_take_succ {p q c : ℕ} (hp : p < sr2CP numI nI) (hq : q < sr2CP numJ nJ)
    (hc : c < sr2bNB csr S nI nJ a b p q) :
    (sr2bBq csr S nI nJ a b p q).take (c + 1) =
      (sr2bBq csr S nI nJ a b p q).take c ++ [⟨(⟨p, hp⟩, ⟨q, hq⟩), ⟨c, hc⟩⟩] := by
  have hc' : c < (sr2bBq csr S nI nJ a b p q).length := by rwa [sr2bBq_length p q hp hq]
  rw [List.take_succ, List.getElem?_eq_getElem hc', sr2bBq_get p q c hp hq hc']
  rfl

end Order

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
# W7 RAM, step 4: the stage procedures of the batcher (`ModSr2BatchRamDrvStg`)

One `Meets` lemma per stage procedure of `Sr2bProgOK` (prep, pairs, sub, be, bl, out), stated
on the argument lists the driver passes; plus the input-cell predicate `Sr2bInCell`, the word
bounds `sr2bWd` (with addresses) and `sr2bWs` (sizes only) and the fixed locals `Sr2bTopLoc` of the top procedure.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-! ## 1. Stage specifications -/

section Stages
variable {lim : Limits} {Prog : Program} {d : ℕ}

theorem sr2bPrep_meets (ix : Sr2bIx) (hP : Prog[ix.prep]? = some (sr2bPrepBody ix))
    (hCS : Prog[ix.cs]? = some countSortBody) (hd : d < lim.depth)
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {nI DIVT KEY SRC DST CNT : ℕ} (hnI : 0 < nI)
    (L : Sr2bPrepLay lim numR numI nI (sr2CP numI nI) (csr.eOff numR) csr.E_OFF csr.E_I
      DIVT KEY SRC DST CNT) :
    Meets lim Prog ix.prep d
      [(numR : ℤ), (numI : ℤ), (nI : ℤ), (sr2CP numI nI : ℤ), (csr.E_OFF : ℤ), (csr.E_I : ℤ),
        (DIVT : ℤ), (KEY : ℤ), (SRC : ℤ), 0, 0, 0, 0, 0, (DST : ℤ), (CNT : ℤ)] μ
      (sr2bPrepSteps numR numI (sr2CP numI nI) (csr.eOff numR)) fun _ μ' =>
      (∀ x < csr.eOff numR, μ' (DST + x) = (sr2bInv csr nI x : ℤ)) ∧
      (∀ t ≤ numR * sr2CP numI nI, μ' (CNT + t) = (sr2bSt csr nI t : ℤ)) ∧
      (∀ a, Outside DIVT numI a → Outside KEY (csr.eOff numR) a → Outside SRC (csr.eOff numR) a →
        Outside DST (csr.eOff numR) a → Outside CNT (numR * sr2CP numI nI + 1) a → μ' a = μ a) :=
  Meets.of_body hP ((sr2bPrep_ends csr hnI hCS hd L rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl).mono le_rfl fun _ h => h.2)

theorem sr2bPairs_meets (ix : Sr2bIx) (hP : Prog[ix.pairs]? = some sr2bPairsBody)
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {nI nJ a b p q CNT PAIRS : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hp : p < sr2CP numI nI)
    (L : Sr2bPairsLay lim numR numJ (sr2CP numI nI) nJ q
      (csr.eOff numR + csr.lOff (numR * numJ)) a b CNT csr.L_OFF PAIRS
      (sr2bPairs csr nI nJ a b p q).length)
    (hC : ∀ t ≤ numR * sr2CP numI nI, μ (CNT + t) = (sr2bSt csr nI t : ℤ)) :
    Meets lim Prog ix.pairs d
      [(p : ℤ), (q : ℤ), (numR : ℤ), (numJ : ℤ), (sr2CP numI nI : ℤ), (a : ℤ), (b : ℤ), (nJ : ℤ),
        (CNT : ℤ), (csr.L_OFF : ℤ), (PAIRS : ℤ)] μ
      (sr2bPairsSteps numR (fun u => sr2bNE csr nI a u p) (fun u => sr2bNL csr nJ b u q) + 2)
      fun r μ' => r = ((sr2bPairs csr nI nJ a b p q).length : ℤ) ∧
        μ' = sr2bPairsMem μ PAIRS (sr2bPairs csr nI nJ a b p q)
          (sr2bPairs csr nI nJ a b p q).length := by
  refine Meets.of_body hP ?_
  unfold sr2bPairsBody
  refine sr_next _ (sr2bPairsCsr_ends csr ha hb hp L hC rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl) (by omega) ?_
  rintro ⟨l1, μ1⟩ ⟨-, h18, hμ⟩
  refine sr_set _ ?_ (sr_gv_var h18) (by simp [Expr.cost])
  exact ⟨by simp, hμ⟩

theorem sr2bSub_meets (ix : Sr2bIx) (hP : Prog[ix.sub]? = some sr2bSubStmt)
    {nI nJ numI numJ TT MASK mI mJ OI OJ BT BM : ℕ} {μ : ℕ → ℤ}
    (L : Sr2bSubLay lim nI nJ numI numJ TT MASK mI mJ BT BM) (hOI : OI ≤ numI) (hOJ : OJ ≤ numJ) :
    Meets lim Prog ix.sub d
      [0, (nI : ℤ), (nJ : ℤ), (numI : ℤ), (numJ : ℤ), (TT : ℤ), (MASK : ℤ), (mI : ℤ), (mJ : ℤ),
        (OI : ℤ), (OJ : ℤ), (BT : ℤ), (BM : ℤ)] μ
      (sr2bSubSteps nI nJ) fun _ μ' =>
        μ' = sr2bSubMem μ nJ numI numJ TT MASK mI mJ OI OJ BT BM (nI * nJ) :=
  Meets.of_body hP ((sr2bSub_ends L hOI hOJ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl).mono le_rfl fun _ h => h.2)

theorem sr2bBE_meets (ix : Sr2bIx) (hP : Prog[ix.be]? = some sr2bBuildEStmt)
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {S nI nJ a b : ℕ} {μ0 : ℕ → ℤ}
    (ha : 0 < a) (hnI : 0 < nI) (β : sr2bIdx csr S nI nJ a b)
    {PAIRS CNT DST BEO BEI BED BP Wd : ℕ}
    (L : Sr2bBuildELay lim S (sr2bPrOf csr S nI nJ a b β).length PAIRS CNT
      (numR * sr2CP numI nI + 1) DST (csr.eOff numR) csr.E_I csr.E_D (csr.eOff numR)
      BEO BEI BED BP (S * a) Wd)
    (hWd : csr.eOff numR + numR * sr2CP numI nI + numI + 2 ^ w + a + β.2.val * S + S + 1 ≤ Wd)
    (hPm : ∀ x < 3 * (sr2bPrOf csr S nI nJ a b β).length,
      μ0 (PAIRS + x) = ((sr2bTriples (sr2bPrOf csr S nI nJ a b β)).getD x 0 : ℤ))
    (hCm : ∀ t ≤ numR * sr2CP numI nI, μ0 (CNT + t) = (sr2bSt csr nI t : ℤ))
    (hDm : ∀ x < csr.eOff numR, μ0 (DST + x) = (sr2bInv csr nI x : ℤ))
    (hEm : ∀ e < csr.eOff numR,
      μ0 (csr.E_I + e) = ((csr.eI e).val : ℤ) ∧ μ0 (csr.E_D + e) = ((csr.eD e).val : ℤ)) :
    Meets lim Prog ix.be d
      [((β.2.val * S : ℕ) : ℤ), (S : ℤ), ((sr2bPrOf csr S nI nJ a b β).length : ℤ), (PAIRS : ℤ),
        (CNT : ℤ), (sr2CP numI nI : ℤ), (β.1.1.val : ℤ), (a : ℤ), (DST : ℤ), (csr.E_I : ℤ),
        (csr.E_D : ℤ), ((β.1.1.val * nI : ℕ) : ℤ), (BEO : ℤ), (BEI : ℤ), (BED : ℤ), (BP : ℤ)] μ0
      (140 * S + 50 * (S * a) + 30) fun _ μ' =>
      (∀ r ≤ S, μ' (BEO + r) = (sr2bOff (fun r => (sr2bBE csr S nI nJ a b β r).length) r : ℤ)) ∧
      Sr2bEInv μ0 μ' BEO BEI BED BP S (S * a) (sr2bBE csr S nI nJ a b β)
        (sr2bBPv (sr2bTU (sr2bPrOf csr S nI nJ a b β)) (β.2.val * S)
          (sr2bPrOf csr S nI nJ a b β).length) S :=
  Meets.of_body hP ((sr2bBuildECsr_ends csr ha hnI β L hWd hPm hCm hDm hEm rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).mono le_rfl fun _ h => h.2)

theorem sr2bBL_meets (ix : Sr2bIx) (hP : Prog[ix.bl]? = some sr2bBuildLStmt)
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {S nI nJ a b : ℕ} {μ0 : ℕ → ℤ}
    (hnJ : 0 < nJ) (hb : 0 < b) (β : sr2bIdx csr S nI nJ a b)
    (hLV : ∀ x < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + x) ∧ μ (csr.L_VAL + x) < 2 ^ w)
    {PAIRS BLO BLV Wd : ℕ}
    (L : Sr2bBuildLLay lim (sr2bPrOf csr S nI nJ a b β).length PAIRS (numR * numJ) csr.L_OFF
      (csr.lOff (numR * numJ)) csr.L_VAL (S * nJ) BLO BLV (S * b) Wd)
    (hWd : csr.lOff (numR * numJ) + b + β.2.val * S + S * nJ + numJ + nJ + numR * numJ + 1 ≤ Wd)
    (hPm : ∀ x < 3 * (sr2bPrOf csr S nI nJ a b β).length,
      μ0 (PAIRS + x) = ((sr2bTriples (sr2bPrOf csr S nI nJ a b β)).getD x 0 : ℤ))
    (hLOm : ∀ y ≤ numR * numJ, μ0 (csr.L_OFF + y) = (csr.lOff y : ℤ))
    (hLVm : ∀ x < csr.lOff (numR * numJ), μ0 (csr.L_VAL + x) = μ (csr.L_VAL + x)) :
    Meets lim Prog ix.bl d
      [((β.2.val * S : ℕ) : ℤ), ((S * nJ : ℕ) : ℤ), ((sr2bPrOf csr S nI nJ a b β).length : ℤ),
        (PAIRS : ℤ), (csr.L_OFF : ℤ), (csr.L_VAL : ℤ), (numJ : ℤ), ((β.1.2.val * nJ : ℕ) : ℤ),
        (nJ : ℤ), (b : ℤ), (BLO : ℤ), (BLV : ℤ)] μ0
      (210 * (S * nJ) + 30 * (S * b) + 30) fun _ μ' =>
      (∀ i ≤ S * nJ, μ' (BLO + i) =
        (sr2bOff (fun r => (sr2bBL csr S nI nJ a b β r).length) i : ℤ)) ∧
      Sr2bLInv μ0 μ' BLO BLV (S * nJ) (S * b) (sr2bBL csr S nI nJ a b β) (S * nJ) :=
  Meets.of_body hP ((sr2bBuildLCsr_ends csr hnJ hb β hLV L hWd hPm hLOm hLVm rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl).mono le_rfl fun _ h => h.2)

theorem sr2bOut_meets (ix : Sr2bIx) (hP : Prog[ix.out]? = some sr2bOutBody)
    {S nI nJ w base BP OI OJ : ℕ} {μ : ℕ → ℤ} (L : List (SrSol S nI nJ w)) (bp : Fin S → ℕ)
    (hseg : Seg μ base (L.flatMap srSolWords))
    (hbp : ∀ s : Fin S, μ (BP + s.val) = ((bp s : ℕ) : ℤ))
    (hdisj : BP + S ≤ base ∨ base + 5 * L.length ≤ BP)
    (hsp : base + 5 * L.length ≤ lim.space) (hspB : BP + S ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw5 : (5 : ℤ) ≤ lim.word)
    (hwI : ((nI + OI : ℕ) : ℤ) ≤ lim.word) (hwJ : ((nJ + OJ : ℕ) : ℤ) ≤ lim.word) :
    Meets lim Prog ix.out d [(base : ℤ), (L.length : ℤ), (BP : ℤ), (OI : ℤ), (OJ : ℤ)] μ
      (100 * L.length + 10) fun _ μ' =>
      μ' = sr2bOutMem μ base (L.flatMap (sr2bRec bp OI OJ)) L.length ∧
      Seg μ' base (L.flatMap (sr2bRec bp OI OJ)) :=
  Meets.of_body hP ((sr2bOut_ends (rb := 0) (rn := 1) (rc := 5) (rB := 2) (rI := 3) (rJ := 4) (base := base)
    (BP := BP) (OI := OI) (OJ := OJ) L bp
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl hseg hbp hdisj
    hsp hspB hsw hw5 hwI hwJ).mono le_rfl fun _ h => h.2)

end Stages

/-! ## 2. Driver data -/

section Drv
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  (csr : SrListCsr inst μ)

/-- Input cells: the CSR arrays and the mask cells. -/
def Sr2bInCell (MASK mI mJ : ℕ) (y : ℕ) : Prop :=
  (csr.T_TAB ≤ y ∧ y < csr.T_TAB + numI * numJ) ∨ (csr.E_OFF ≤ y ∧ y < csr.E_OFF + numR + 1) ∨
  (csr.E_I ≤ y ∧ y < csr.E_I + csr.eOff numR) ∨ (csr.E_D ≤ y ∧ y < csr.E_D + csr.eOff numR) ∨
  (csr.L_OFF ≤ y ∧ y < csr.L_OFF + numR * numJ + 1) ∨
  (csr.L_VAL ≤ y ∧ y < csr.L_VAL + csr.lOff (numR * numJ)) ∨
  (∃ i < numI, ∃ j < numJ, y = MASK + i * mI + j * mJ)

/-- Word bound of the batcher. -/
def sr2bWd (W0 S nI nJ a b : ℕ) : ℕ :=
  (sr2bAd csr W0 S nI nJ a b).SCR + 2 ^ w + numI + numJ + numR * numJ +
    numR * sr2CP numI nI + nI + nJ + a + b + S + numR + 1

/-- Size-only word bound of the batcher: the values the `E`/`L` builders compute (no address).
`NE = eOff numR`, `NL = lOff (numR·numJ)`; the pair list has at most `NE·NL` entries. -/
def sr2bWs (S nI nJ a b : ℕ) : ℕ :=
  2 ^ w + numI + numJ + numR * numJ + numR * sr2CP numI nI + nI + nJ + a + b + S + S * nJ +
    numR + csr.eOff numR * csr.lOff (numR * numJ) + csr.eOff numR + csr.lOff (numR * numJ) + 1

/-- The fixed locals of the top procedure after the address computation. -/
structure Sr2bTopLoc (m N : ℕ) (es : List ℕ) (MASK mI mJ OUT W0 S nI nJ a b : ℕ)
    (loc : ℕ → ℤ) : Prop where
  l0 : loc 0 = (N : ℤ)
  l1 : loc 1 = (numR : ℤ)
  l2 : loc 2 = (numI : ℤ)
  l3 : loc 3 = (numJ : ℤ)
  l4 : loc 4 = ((2 ^ w : ℕ) : ℤ)
  l5 : loc 5 = (csr.T_TAB : ℤ)
  l6 : loc 6 = (csr.E_OFF : ℤ)
  l7 : loc 7 = (csr.E_I : ℤ)
  l8 : loc 8 = (csr.E_D : ℤ)
  l9 : loc 9 = (csr.L_OFF : ℤ)
  l10 : loc 10 = (csr.L_VAL : ℤ)
  l11 : loc 11 = (MASK : ℤ)
  l12 : loc 12 = (mI : ℤ)
  l13 : loc 13 = (mJ : ℤ)
  l14 : loc 14 = (OUT : ℤ)
  l15 : loc 15 = (W0 : ℤ)
  l16 : loc 16 = (S : ℤ)
  l17 : loc 17 = (nI : ℤ)
  l18 : loc 18 = (nJ : ℤ)
  l19 : loc 19 = (a : ℤ)
  l20 : loc 20 = (b : ℤ)
  l21 : loc 21 = (sr2CP numI nI : ℤ)
  l22 : loc 22 = (sr2CP numJ nJ : ℤ)
  les : ∀ j < m, loc (23 + j) = ((es.getD j 0 : ℕ) : ℤ)
  lNE : loc (23 + m) = (csr.eOff numR : ℤ)
  lNL : loc (24 + m) = (csr.lOff (numR * numJ) : ℤ)
  lKEY : loc (25 + m) = ((sr2bAd csr W0 S nI nJ a b).KEY : ℤ)
  lSRC : loc (26 + m) = ((sr2bAd csr W0 S nI nJ a b).SRC : ℤ)
  lDST : loc (27 + m) = ((sr2bAd csr W0 S nI nJ a b).DST : ℤ)
  lCNT : loc (28 + m) = ((sr2bAd csr W0 S nI nJ a b).CNT : ℤ)
  lBT : loc (29 + m) = ((sr2bAd csr W0 S nI nJ a b).BT : ℤ)
  lBM : loc (30 + m) = ((sr2bAd csr W0 S nI nJ a b).BM : ℤ)
  lBEO : loc (31 + m) = ((sr2bAd csr W0 S nI nJ a b).BEO : ℤ)
  lBEI : loc (32 + m) = ((sr2bAd csr W0 S nI nJ a b).BEI : ℤ)
  lBED : loc (33 + m) = ((sr2bAd csr W0 S nI nJ a b).BED : ℤ)
  lBP : loc (34 + m) = ((sr2bAd csr W0 S nI nJ a b).BP : ℤ)
  lBLO : loc (35 + m) = ((sr2bAd csr W0 S nI nJ a b).BLO : ℤ)
  lBLV : loc (36 + m) = ((sr2bAd csr W0 S nI nJ a b).BLV : ℤ)
  lPAIRS : loc (37 + m) = ((sr2bAd csr W0 S nI nJ a b).PAIRS : ℤ)
  lSCR : loc (38 + m) = ((sr2bAd csr W0 S nI nJ a b).SCR : ℤ)

variable {csr}

lemma Sr2bTopLoc.congr {m N : ℕ} {es : List ℕ} {MASK mI mJ OUT W0 S nI nJ a b : ℕ}
    {loc loc' : ℕ → ℤ} (h : Sr2bTopLoc csr m N es MASK mI mJ OUT W0 S nI nJ a b loc)
    (e : ∀ i < 39 + m, loc' i = loc i) : Sr2bTopLoc csr m N es MASK mI mJ OUT W0 S nI nJ a b loc' :=
  ⟨by rw [e _ (by omega), h.l0], by rw [e _ (by omega), h.l1], by rw [e _ (by omega), h.l2],
    by rw [e _ (by omega), h.l3], by rw [e _ (by omega), h.l4], by rw [e _ (by omega), h.l5],
    by rw [e _ (by omega), h.l6], by rw [e _ (by omega), h.l7], by rw [e _ (by omega), h.l8],
    by rw [e _ (by omega), h.l9], by rw [e _ (by omega), h.l10], by rw [e _ (by omega), h.l11],
    by rw [e _ (by omega), h.l12], by rw [e _ (by omega), h.l13], by rw [e _ (by omega), h.l14],
    by rw [e _ (by omega), h.l15], by rw [e _ (by omega), h.l16], by rw [e _ (by omega), h.l17],
    by rw [e _ (by omega), h.l18], by rw [e _ (by omega), h.l19], by rw [e _ (by omega), h.l20],
    by rw [e _ (by omega), h.l21], by rw [e _ (by omega), h.l22],
    fun j hj => by rw [e _ (by omega), h.les j hj],
    by rw [e _ (by omega), h.lNE], by rw [e _ (by omega), h.lNL], by rw [e _ (by omega), h.lKEY],
    by rw [e _ (by omega), h.lSRC], by rw [e _ (by omega), h.lDST], by rw [e _ (by omega), h.lCNT],
    by rw [e _ (by omega), h.lBT], by rw [e _ (by omega), h.lBM], by rw [e _ (by omega), h.lBEO],
    by rw [e _ (by omega), h.lBEI], by rw [e _ (by omega), h.lBED], by rw [e _ (by omega), h.lBP],
    by rw [e _ (by omega), h.lBLO], by rw [e _ (by omega), h.lBLV],
    by rw [e _ (by omega), h.lPAIRS], by rw [e _ (by omega), h.lSCR]⟩

/-- Setting a scratch local keeps the fixed locals. -/
lemma Sr2bTopLoc.update {m N : ℕ} {es : List ℕ} {MASK mI mJ OUT W0 S nI nJ a b : ℕ}
    {loc : ℕ → ℤ} (h : Sr2bTopLoc csr m N es MASK mI mJ OUT W0 S nI nJ a b loc) {x : ℕ}
    (hx : 39 + m ≤ x) (z : ℤ) :
    Sr2bTopLoc csr m N es MASK mI mJ OUT W0 S nI nJ a b (Function.update loc x z) :=
  h.congr fun i hi => Function.update_of_ne (by omega) _ _

/-- The child arguments evaluate to the child's argument list. -/
lemma sr2bKidArgs_val {m N : ℕ} {es : List ℕ} {MASK mI mJ OUT W0 S nI nJ a b : ℕ}
    {loc mem : ℕ → ℤ} (h : Sr2bTopLoc csr m N es MASK mI mJ OUT W0 S nI nJ a b loc)
    (hm : es.length = m) {OUTc : ℕ} (hO : loc (46 + m) = (OUTc : ℤ)) :
    (sr2bKidArgs m).map (·.val ⟨loc, mem⟩) =
      [(N : ℤ), (S : ℤ), (nI : ℤ), (nJ : ℤ), ((2 ^ w : ℕ) : ℤ),
        ((sr2bAd csr W0 S nI nJ a b).BT : ℤ), ((sr2bAd csr W0 S nI nJ a b).BEO : ℤ),
        ((sr2bAd csr W0 S nI nJ a b).BEI : ℤ), ((sr2bAd csr W0 S nI nJ a b).BED : ℤ),
        ((sr2bAd csr W0 S nI nJ a b).BLO : ℤ), ((sr2bAd csr W0 S nI nJ a b).BLV : ℤ),
        ((sr2bAd csr W0 S nI nJ a b).BM : ℤ), (OUTc : ℤ), ((sr2bAd csr W0 S nI nJ a b).SCR : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) := by
  unfold sr2bKidArgs
  rw [List.map_append]
  congr 1
  · simp only [List.map, Expr.val, h.l0, h.l16, h.l17, h.l18, h.l4, h.lBT, h.lBEO, h.lBEI,
      h.lBED, h.lBLO, h.lBLV, h.lBM, hO, h.lSCR]
  · subst hm
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.map_map, List.getElem_map, List.getElem_range, Function.comp, Expr.val]
    rw [h.les j (by simpa using h1), List.getD_eq_getElem _ _ (by simpa using h1)]

lemma sr2bKidArgs_safe {lim : Limits} {m : ℕ} {σ : State} :
    ∀ e ∈ sr2bKidArgs m, e.Safe lim σ := by
  intro e he
  unfold sr2bKidArgs at he
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at he
  rcases he with h | ⟨j, -, rfl⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> trivial
  · trivial

lemma sr2bKidArgs_cost (m : ℕ) : ((sr2bKidArgs m).map Expr.cost).sum = 14 + m := by
  unfold sr2bKidArgs
  rw [List.map_append, List.sum_append]
  have : ((List.range m).map fun j => v (23 + j)).map Expr.cost = List.replicate m 1 := by
    apply List.ext_getElem (by simp)
    intro j _ _; simp [Expr.cost]
  rw [this, List.sum_replicate]
  simp [Expr.cost]

end Drv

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
# W7 RAM, step 4: hypotheses and region layouts of the batcher (`ModSr2BatchRamDrvLay`)

`Sr2bHyp` bundles the hypotheses of `sr2bDrv_meets`; from it the layouts of the stages follow
(`Sr2bHyp.prepLay`, `pairsLay`, `subLay`, `beLay`, `blLay`). The pair list of `(p, q)` has at most
`numR · NE · NL` entries (`sr2bPairs_len_le`), so the `PAIRS` region is large enough, and a
nonempty pair list forces `NE, NL > 0` (the `E`/`L` value regions are then genuine input cells).
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

section Lay
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  (csr : SrListCsr inst μ)

lemma sr2b_ceil_le_self {c a : ℕ} (ha : 0 < a) : (c + a - 1) / a ≤ c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  · apply Nat.div_le_of_le_mul
    have h1 : a * c = a * (c - 1) + a := by
      rw [← Nat.mul_succ]; congr 1; omega
    have h2 : c - 1 ≤ a * (c - 1) := Nat.le_mul_of_pos_left _ ha
    omega

lemma sr2bNE_le {nI a : ℕ} (ha : 0 < a) (v p : ℕ) : sr2bNE csr nI a v p ≤ csr.eOff numR :=
  (sr2b_ceil_le_self ha).trans (Nat.count_le _)

lemma sr2bNL_le {nJ b : ℕ} (hb : 0 < b) {v : ℕ} (hv : v < numR) (q : ℕ) :
    sr2bNL csr nJ b v q ≤ csr.lOff (numR * numJ) := by
  refine (sr2b_ceil_le_self hb).trans ?_
  have : v * numJ + min ((q + 1) * nJ) numJ ≤ numR * numJ := by
    have : (v + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right _ hv
    rw [Nat.succ_mul] at this; have := min_le_right ((q + 1) * nJ) numJ; omega
  have := csr.lOff_mono_le this le_rfl
  unfold sr2bLEnd; omega

lemma sr2bPairs_len_le {nI nJ a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p q : ℕ) :
    (sr2bPairs csr nI nJ a b p q).length ≤ numR * csr.eOff numR * csr.lOff (numR * numJ) := by
  unfold sr2bPairs
  rw [List.length_flatMap]
  have : ∀ x ∈ (List.range numR).map (fun v => ((List.range (sr2bNE csr nI a v p)).flatMap
      fun k => (List.range (sr2bNL csr nJ b v q)).map fun m => (v, k, m)).length),
      x ≤ csr.eOff numR * csr.lOff (numR * numJ) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hv
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate,
      smul_eq_mul]
    exact Nat.mul_le_mul (sr2bNE_le csr ha v p) (sr2bNL_le csr hb hv q)
  have := List.sum_le_card_nsmul _ _ this
  simp only [List.length_map, List.length_range, smul_eq_mul] at this
  rw [Nat.mul_assoc]; exact this

lemma sr2bc_sum_cntEq (kf : ℕ → ℕ) (K : Finset ℕ) (j : ℕ) :
    ∑ k ∈ K, cntEq kf k j = Nat.count (fun i => kf i ∈ K) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [cntEq_succ, Finset.sum_add_distrib, ih, Nat.count_succ]
    congr 1
    rw [Finset.sum_ite_eq]

lemma sr2bc_list_sum_range (g : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ v ∈ Finset.range n, g v :=
  by intros; rfl

/-- Piece pairs of `(p, q)`: `Σ_v NE(v, p) · NL(v, q)`. -/
lemma sr2bc_pairs_len {nI nJ a b : ℕ} (p q : ℕ) :
    (sr2bPairs csr nI nJ a b p q).length =
      ∑ v ∈ Finset.range numR, sr2bNE csr nI a v p * sr2bNL csr nJ b v q := by
  unfold sr2bPairs
  rw [List.length_flatMap, ← sr2bc_list_sum_range]
  congr 1
  apply List.map_congr_left
  intro v _
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate,
    smul_eq_mul]

/-- All rows' buckets of one interval `p` cover at most the `E` records. -/
lemma sr2bc_sumV_le {nI : ℕ} (hnI : 0 < nI) (p : ℕ) :
    ∑ v ∈ Finset.range numR, sr2bCntE csr nI v p ≤ csr.eOff numR := by
  unfold sr2bCntE
  rcases Nat.eq_zero_or_pos (sr2CP numI nI) with hP | hP
  · rcases Nat.eq_zero_or_pos (csr.eOff numR) with hE | hE
    · rw [hE]; simp [cntEq]
    · exfalso
      obtain ⟨u, hu, h1, h2⟩ := sr2bRow_exists csr hE
      have h0 : 0 < numI := Nat.lt_of_le_of_lt (Nat.zero_le _) (csr.eI 0).isLt
      have := sr2_lt_ceil hnI h0
      change 0 / nI < sr2CP numI nI at this
      rw [Nat.zero_div] at this
      omega
  · rw [← Finset.sum_image (f := fun k => cntEq (sr2bKf csr nI) k (csr.eOff numR))
      (g := fun v => v * sr2CP numI nI + p) (fun x _ y _ h => by
        have h' : x * sr2CP numI nI = y * sr2CP numI nI := by simpa using h
        exact Nat.eq_of_mul_eq_mul_right hP h'),
      sr2bc_sum_cntEq]
    exact Nat.count_le _

/-- Piece pairs of `(p, q)`: at most `NE · NL`. -/
lemma sr2bPairs_len_le2 {nI nJ a b : ℕ} (hnI : 0 < nI) (ha : 0 < a) (hb : 0 < b) (p q : ℕ) :
    (sr2bPairs csr nI nJ a b p q).length ≤ csr.eOff numR * csr.lOff (numR * numJ) := by
  rw [sr2bc_pairs_len]
  calc ∑ v ∈ Finset.range numR, sr2bNE csr nI a v p * sr2bNL csr nJ b v q
      ≤ ∑ v ∈ Finset.range numR, sr2bCntE csr nI v p * csr.lOff (numR * numJ) :=
        Finset.sum_le_sum fun v hv => Nat.mul_le_mul
          (show sr2bNE csr nI a v p ≤ sr2bCntE csr nI v p from sr2b_ceil_le_self ha)
          (sr2bNL_le csr hb (Finset.mem_range.mp hv) q)
    _ = (∑ v ∈ Finset.range numR, sr2bCntE csr nI v p) * csr.lOff (numR * numJ) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ csr.eOff numR * csr.lOff (numR * numJ) :=
        Nat.mul_le_mul_right _ (sr2bc_sumV_le csr hnI p)

lemma sr2bPairs_pos {nI nJ a b : ℕ} (ha : 0 < a) (hb : 0 < b) {p q : ℕ}
    (h : 0 < (sr2bPairs csr nI nJ a b p q).length) :
    0 < csr.eOff numR ∧ 0 < csr.lOff (numR * numJ) := by
  have := sr2bPairs_len_le csr ha hb (nI := nI) (nJ := nJ) p q
  rcases Nat.eq_zero_or_pos (csr.eOff numR) with h1 | h1
  · rw [h1, Nat.mul_zero, Nat.zero_mul] at this; omega
  rcases Nat.eq_zero_or_pos (csr.lOff (numR * numJ)) with h2 | h2
  · rw [h2, Nat.mul_zero] at this; omega
  exact ⟨h1, h2⟩

/-- The address equations of the workspace. -/
lemma sr2bAd_eqs (W0 S nI nJ a b : ℕ) :
    (sr2bAd csr W0 S nI nJ a b).KEY = W0 + numI ∧
    (sr2bAd csr W0 S nI nJ a b).SRC = (sr2bAd csr W0 S nI nJ a b).KEY + csr.eOff numR ∧
    (sr2bAd csr W0 S nI nJ a b).DST = (sr2bAd csr W0 S nI nJ a b).SRC + csr.eOff numR ∧
    (sr2bAd csr W0 S nI nJ a b).CNT = (sr2bAd csr W0 S nI nJ a b).DST + csr.eOff numR ∧
    (sr2bAd csr W0 S nI nJ a b).BT =
      (sr2bAd csr W0 S nI nJ a b).CNT + numR * sr2CP numI nI + 1 ∧
    (sr2bAd csr W0 S nI nJ a b).BM = (sr2bAd csr W0 S nI nJ a b).BT + nI * nJ ∧
    (sr2bAd csr W0 S nI nJ a b).BEO = (sr2bAd csr W0 S nI nJ a b).BM + nI * nJ ∧
    (sr2bAd csr W0 S nI nJ a b).BEI = (sr2bAd csr W0 S nI nJ a b).BEO + S + 1 ∧
    (sr2bAd csr W0 S nI nJ a b).BED = (sr2bAd csr W0 S nI nJ a b).BEI + S * a ∧
    (sr2bAd csr W0 S nI nJ a b).BP = (sr2bAd csr W0 S nI nJ a b).BED + S * a ∧
    (sr2bAd csr W0 S nI nJ a b).BLO = (sr2bAd csr W0 S nI nJ a b).BP + S ∧
    (sr2bAd csr W0 S nI nJ a b).BLV = (sr2bAd csr W0 S nI nJ a b).BLO + S * nJ + 1 ∧
    (sr2bAd csr W0 S nI nJ a b).PAIRS = (sr2bAd csr W0 S nI nJ a b).BLV + S * b ∧
    (sr2bAd csr W0 S nI nJ a b).SCR = (sr2bAd csr W0 S nI nJ a b).PAIRS +
      3 * (numR * csr.eOff numR * csr.lOff (numR * numJ)) := by
  simp only [sr2bAd, sr2bAddrOf, true_and]; ring

/-- The word bound without the `2^w` term. -/
lemma sr2bWd_ge (W0 S nI nJ a b : ℕ) :
    (sr2bAd csr W0 S nI nJ a b).SCR + numI + numJ + numR * numJ + numR * sr2CP numI nI + nI + nJ +
      a + b + S + numR + 1 ≤ sr2bWd csr W0 S nI nJ a b := by
  unfold sr2bWd; generalize 2 ^ w = W2; omega

lemma sr2bWd_eq (W0 S nI nJ a b : ℕ) : sr2bWd csr W0 S nI nJ a b =
    (sr2bAd csr W0 S nI nJ a b).SCR + 2 ^ w + numI + numJ + numR * numJ +
      numR * sr2CP numI nI + nI + nJ + a + b + S + numR + 1 := rfl



/-- **Hypotheses of the batcher** (those of `sr2bDrv_meets`). -/
structure Sr2bHyp (lim : Limits) (Prog : Program) (dp : ℕ) (ix : Sr2bIx) (m : ℕ)
    (S nI nJ a b N : ℕ) (es : List ℕ) (MASK mI mJ OUT W0 : ℕ)
    (cst : sr2bIdx csr S nI nJ a b → ℕ) : Prop where
  hProg : Sr2bProgOK Prog ix m
  hS : 0 < S
  hnI : 0 < nI
  hnJ : 0 < nJ
  ha : 0 < a
  hb : 0 < b
  hLV : ∀ x < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + x) ∧ μ (csr.L_VAL + x) < 2 ^ w
  hm : es.length = m
  hK : Sr2bChildOK csr lim Prog ix.kid dp (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb)
    (sr2maMemMask μ MASK mI mJ) N es W0 cst
  hIn : ∀ y, Sr2bInCell csr MASK mI mJ y → y < W0 ∧
    (y < OUT ∨ OUT + 5 * (srListSolsMasked inst (sr2maMemMask μ MASK mI mJ)).card ≤ y)
  hOut : OUT + 5 * (srListSolsMasked inst (sr2maMemMask μ MASK mI mJ)).card ≤ W0
  hsp : (sr2bAd csr W0 S nI nJ a b).SCR ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hW : ((sr2bWd csr W0 S nI nJ a b + sr2bWs csr S nI nJ a b + 1 : ℕ) : ℤ) ≤ lim.word
  hd : dp + 1 < lim.depth

variable {csr}
variable {lim : Limits} {Prog : Program} {dp : ℕ} {ix : Sr2bIx} {m S nI nJ a b N : ℕ}
  {es : List ℕ} {MASK mI mJ OUT W0 : ℕ} {cst : sr2bIdx csr S nI nJ a b → ℕ}

namespace Sr2bHyp
variable (H : Sr2bHyp csr lim Prog dp ix m S nI nJ a b N es MASK mI mJ OUT W0 cst)
include H

lemma eo_in : csr.E_OFF + numR + 1 ≤ W0 := by
  have := (H.hIn (csr.E_OFF + numR) (Or.inr (Or.inl ⟨by omega, by omega⟩))).1; omega

lemma lo_in : csr.L_OFF + numR * numJ + 1 ≤ W0 := by
  have := (H.hIn (csr.L_OFF + numR * numJ)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))).1; omega

lemma ei_in (h : 0 < csr.eOff numR) : csr.E_I + csr.eOff numR ≤ W0 := by
  have := (H.hIn (csr.E_I + (csr.eOff numR - 1))
    (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))).1; omega

lemma ed_in (h : 0 < csr.eOff numR) : csr.E_D + csr.eOff numR ≤ W0 := by
  have := (H.hIn (csr.E_D + (csr.eOff numR - 1))
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))).1; omega

lemma lv_in (h : 0 < csr.lOff (numR * numJ)) : csr.L_VAL + csr.lOff (numR * numJ) ≤ W0 := by
  have := (H.hIn (csr.L_VAL + (csr.lOff (numR * numJ) - 1))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))).1; omega

lemma nl_le : csr.lOff (numR * numJ) ≤ W0 := by
  rcases Nat.eq_zero_or_pos (csr.lOff (numR * numJ)) with h | h
  · omega
  · have := H.lv_in h; omega

lemma t_in (hI : 0 < numI) (hJ : 0 < numJ) : csr.T_TAB + numI * numJ ≤ W0 := by
  have hp : 0 < numI * numJ := Nat.mul_pos hI hJ
  have := (H.hIn (csr.T_TAB + (numI * numJ - 1)) (Or.inl ⟨by omega, by omega⟩)).1; omega

lemma mask_in {i j : ℕ} (hi : i < numI) (hj : j < numJ) : MASK + i * mI + j * mJ < W0 :=
  (H.hIn _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩))))))).1

lemma wd (x : ℕ) (hx : x ≤ sr2bWd csr W0 S nI nJ a b) : (x : ℤ) ≤ lim.word := by
  have := H.hW; push_cast at this; omega

/-- The size bound is below the full word bound. -/
lemma ws_le : sr2bWs csr S nI nJ a b ≤ sr2bWd csr W0 S nI nJ a b := by
  have hnl := H.nl_le
  have hNN : csr.eOff numR * csr.lOff (numR * numJ) ≤
      numR * csr.eOff numR * csr.lOff (numR * numJ) := by
    rcases Nat.eq_zero_or_pos numR with h | h
    · subst h; simp [csr.heOff_zero]
    · rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ h
  have e := (sr2bAd_eqs csr W0 S nI nJ a b)
  obtain ⟨eKEY, eSRC, eDST, eCNT, eBT, eBM, eBEO, eBEI, eBED, eBP, eBLO, eBLV, ePAIRS, eSCR⟩ := e
  rw [sr2bWd_eq]; unfold sr2bWs; generalize 2 ^ w = W2
  omega

lemma ws2 : ((sr2bWs csr S nI nJ a b + sr2bWs csr S nI nJ a b + 1 : ℕ) : ℤ) ≤ lim.word := by
  have h1 := H.hW; have h2 := H.ws_le; push_cast at h1 ⊢; omega

/-- Space and word facts of the workspace. -/
lemma scr_le : (sr2bAd csr W0 S nI nJ a b).SCR ≤ sr2bWd csr W0 S nI nJ a b := by
  have := sr2bWd_ge csr W0 S nI nJ a b; omega

lemma prepLay : Sr2bPrepLay lim numR numI nI (sr2CP numI nI) (csr.eOff numR) csr.E_OFF csr.E_I
    W0 (sr2bAd csr W0 S nI nJ a b).KEY (sr2bAd csr W0 S nI nJ a b).SRC
    (sr2bAd csr W0 S nI nJ a b).DST (sr2bAd csr W0 S nI nJ a b).CNT := by
  have hsp := H.hsp
  have heo := H.eo_in
  have hei := H.ei_in
  have hsc := H.scr_le
  simp only [sr2bAd, sr2bAddrOf] at hsp hsc ⊢
  refine ⟨by omega, fun h => by have := hei h; omega, by omega, by omega, by omega, by omega,
    by omega, by unfold Apart; omega, by unfold Apart; omega, by unfold Apart; omega,
    by unfold Apart; omega, by unfold Apart; omega, by unfold Apart; omega, by unfold Apart; omega,
    by unfold Apart; omega, by unfold Apart; omega, by unfold Apart; omega, by unfold Apart; omega,
    fun h => by have := hei h; unfold Apart; omega, ?_, ?_, H.hsw, H.wd _ ?_⟩
  · rcases Nat.eq_zero_or_pos (csr.eOff numR) with h | h
    · unfold Apart; omega
    · have := hei h; unfold Apart; omega
  · rcases Nat.eq_zero_or_pos (csr.eOff numR) with h | h
    · unfold Apart; omega
    · have := hei h; unfold Apart; omega
  · have := sr2bWd_ge csr W0 S nI nJ a b; simp only [sr2bAd, sr2bAddrOf] at this; omega

lemma pairs_room (p q : ℕ) :
    (sr2bAd csr W0 S nI nJ a b).PAIRS + 3 * (sr2bPairs csr nI nJ a b p q).length ≤
      (sr2bAd csr W0 S nI nJ a b).SCR := by
  have := sr2bPairs_len_le csr H.ha H.hb (nI := nI) (nJ := nJ) p q
  have := (sr2bAd_eqs csr W0 S nI nJ a b).2.2.2.2.2.2.2.2.2.2.2.2.2
  omega

lemma pairsLay {p q : ℕ} (hq : q < sr2CP numJ nJ) :
    Sr2bPairsLay lim numR numJ (sr2CP numI nI) nJ q (csr.eOff numR + csr.lOff (numR * numJ)) a b
      (sr2bAd csr W0 S nI nJ a b).CNT csr.L_OFF (sr2bAd csr W0 S nI nJ a b).PAIRS
      (sr2bPairs csr nI nJ a b p q).length := by
  have hsp := H.hsp
  have hlo := H.lo_in
  have hnl := H.nl_le
  have hr := H.pairs_room p q
  have hq' := ((sr2b_lt_ceil_iff H.hnJ).mp hq).le
  simp only [sr2bAd, sr2bAddrOf] at hsp hr ⊢
  refine ⟨by omega, by omega, by omega, by unfold Apart; omega, by unfold Apart; omega, hq', H.hsw,
    H.wd _ ?_⟩
  have := sr2bWd_ge csr W0 S nI nJ a b; simp only [sr2bAd, sr2bAddrOf] at this; omega

lemma subLay (hI : 0 < numI) (hJ : 0 < numJ) :
    Sr2bSubLay lim nI nJ numI numJ csr.T_TAB MASK mI mJ (sr2bAd csr W0 S nI nJ a b).BT
      (sr2bAd csr W0 S nI nJ a b).BM := by
  have hsp := H.hsp
  have ht := H.t_in hI hJ
  have hm := fun i (hi : i < numI) j (hj : j < numJ) => H.mask_in (mI := mI) hi hj
  simp only [sr2bAd, sr2bAddrOf] at hsp ⊢
  refine ⟨by omega, by omega, by omega, fun i hi j hj => by have := hm i hi j hj; omega,
    by omega, by omega, by omega, fun i hi j hj => by have := hm i hi j hj; omega,
    fun i hi j hj => by have := hm i hi j hj; omega, H.hsw, H.wd 1 ?_, H.wd _ ?_, H.wd _ ?_,
    H.wd _ ?_, H.wd _ ?_⟩ <;> (have := sr2bWd_ge csr W0 S nI nJ a b; omega)

lemma beLay (β : sr2bIdx csr S nI nJ a b) (hpos : 0 < (sr2bPrOf csr S nI nJ a b β).length) :
    Sr2bBuildELay lim S (sr2bPrOf csr S nI nJ a b β).length (sr2bAd csr W0 S nI nJ a b).PAIRS
      (sr2bAd csr W0 S nI nJ a b).CNT (numR * sr2CP numI nI + 1) (sr2bAd csr W0 S nI nJ a b).DST
      (csr.eOff numR) csr.E_I csr.E_D (csr.eOff numR) (sr2bAd csr W0 S nI nJ a b).BEO
      (sr2bAd csr W0 S nI nJ a b).BEI (sr2bAd csr W0 S nI nJ a b).BED
      (sr2bAd csr W0 S nI nJ a b).BP (S * a) (sr2bWs csr S nI nJ a b) := by
  have hNE := (sr2bPairs_pos csr H.ha H.hb hpos).1
  have hsp := H.hsp
  have hei := H.ei_in hNE
  have hed := H.ed_in hNE
  have hr : (sr2bAd csr W0 S nI nJ a b).PAIRS + 3 * (sr2bPrOf csr S nI nJ a b β).length ≤
      (sr2bAd csr W0 S nI nJ a b).SCR := H.pairs_room _ _
  simp only [sr2bAd, sr2bAddrOf] at hsp hr ⊢
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by unfold Apart; omega, by unfold Apart; omega, by unfold Apart; omega, by unfold Apart; omega,
    by unfold Apart; omega, by unfold Apart; omega, fun y hy => ?_, H.hsw, H.ws2⟩
  unfold Outside; omega

lemma blLay (β : sr2bIdx csr S nI nJ a b) (hpos : 0 < (sr2bPrOf csr S nI nJ a b β).length) :
    Sr2bBuildLLay lim (sr2bPrOf csr S nI nJ a b β).length (sr2bAd csr W0 S nI nJ a b).PAIRS
      (numR * numJ) csr.L_OFF (csr.lOff (numR * numJ)) csr.L_VAL (S * nJ)
      (sr2bAd csr W0 S nI nJ a b).BLO (sr2bAd csr W0 S nI nJ a b).BLV (S * b)
      (sr2bWs csr S nI nJ a b) := by
  have hNL := (sr2bPairs_pos csr H.ha H.hb hpos).2
  have hsp := H.hsp
  have hlv := H.lv_in hNL
  have hlo := H.lo_in
  have hr : (sr2bAd csr W0 S nI nJ a b).PAIRS + 3 * (sr2bPrOf csr S nI nJ a b β).length ≤
      (sr2bAd csr W0 S nI nJ a b).SCR := H.pairs_room _ _
  obtain ⟨eKEY, eSRC, eDST, eCNT, eBT, eBM, eBEO, eBEI, eBED, eBP, eBLO, eBLV, ePAIRS, eSCR⟩ :=
    sr2bAd_eqs csr W0 S nI nJ a b
  refine ⟨by omega, by omega, by omega, by omega, by omega, by unfold Apart; omega, fun y hy => ?_,
    H.hsw, H.ws2⟩
  unfold Outside; omega

end Sr2bHyp

end Lay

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
# W7 RAM, step 4: one round of the batch loop (`ModSr2BatchRamDrvBat`)

`sr2bRound_ends`: one round of `sr2bBatchLoop` (batch `β = (p, q, c)`) keeps the batch-loop
invariant `Sr2bBInv` and advances `c`; it builds the `E` side, the `L` side, calls the child on the
batch CSR (`sr2bBatchCsr`) with output at `OUT + 5·cnt`, and rewrites the child's records in
place to original records (`sr2bRecs_eq_expand`).
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-! ## 1. Small rules with explicit costs -/

section Rules
variable {lim : Limits} {P : Program} {d : ℕ}

lemma sr2b_setThen {x T c0 : ℕ} {e : Expr} {s : Stmt} {loc μ : ℕ → ℤ} {Q : State → Prop}
    (val : ℤ) (hc0 : e.cost = c0) (he : SrGives lim ⟨loc, μ⟩ e val) (hT : c0 + 1 ≤ T)
    (hs : Ends lim P d s ⟨Function.update loc x val, μ⟩ (T - (c0 + 1)) Q) :
    Ends lim P d (.set x e ;; s) ⟨loc, μ⟩ T Q := by
  subst hc0; exact sr_setThen val hs he hT

lemma sr2b_set {x T c0 : ℕ} {e : Expr} {loc μ : ℕ → ℤ} {Q : State → Prop}
    (val : ℤ) (hc0 : e.cost = c0) (he : SrGives lim ⟨loc, μ⟩ e val) (hT : c0 + 1 ≤ T)
    (hQ : Q ⟨Function.update loc x val, μ⟩) :
    Ends lim P d (.set x e) ⟨loc, μ⟩ T Q := by
  subst hc0; exact sr_set val hQ he hT

lemma sr2b_callThen {p x T T' c0 : ℕ} {args : List Expr} {vals : List ℤ} {s : Stmt}
    {loc μ : ℕ → ℤ} {R : ℤ → (ℕ → ℤ) → Prop} {Q : State → Prop}
    (hc0 : (args.map Expr.cost).sum = c0) (hp : Meets lim P p (d + 1) vals μ T' R)
    (ha : ∀ e ∈ args, e.Safe lim ⟨loc, μ⟩) (hv : args.map (·.val ⟨loc, μ⟩) = vals)
    (hd : d < lim.depth) (hT : c0 + 2 + T' ≤ T)
    (h : ∀ r μ', R r μ' → Ends lim P d s ⟨Function.update loc x r, μ'⟩ (T - (c0 + 2 + T')) Q) :
    Ends lim P d (.call p args x ;; s) ⟨loc, μ⟩ T Q := by
  subst hc0; exact Ends.callThen hp h ⟨ha, hv⟩ hd hT


lemma sr2b_safe_all {σ : State} :
    ∀ {args : List Expr}, List.Forall (fun e => e.Safe lim σ) args → ∀ e ∈ args, e.Safe lim σ
  | [], _ => fun _ h => absurd h List.not_mem_nil
  | e :: l, h => by
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | h'
    · exact (List.forall_cons _ _ _).mp h |>.1
    · exact sr2b_safe_all ((List.forall_cons _ _ _).mp h |>.2) e' h'

end Rules

/-! ## 2. Memory predicates and the batch-loop invariant -/

section Bat
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  (csr : SrListCsr inst μ)

/-- `DST` and `CNT` hold the sorted order and the bucket starts. -/
def Sr2bWsDC (W0 S nI nJ a b : ℕ) (mem : ℕ → ℤ) : Prop :=
  (∀ x < csr.eOff numR, mem ((sr2bAd csr W0 S nI nJ a b).DST + x) = (sr2bInv csr nI x : ℤ)) ∧
  (∀ t ≤ numR * sr2CP numI nI,
    mem ((sr2bAd csr W0 S nI nJ a b).CNT + t) = (sr2bSt csr nI t : ℤ))

/-- `PAIRS`, `BT`, `BM` hold the pairs, the sub-table and the sub-mask of `(p, q)`. -/
def Sr2bWsPQ (W0 S nI nJ a b MASK mI mJ p q : ℕ) (mem : ℕ → ℤ) : Prop :=
  (∀ x < 3 * (sr2bPairs csr nI nJ a b p q).length, mem ((sr2bAd csr W0 S nI nJ a b).PAIRS + x) =
    ((sr2bTriples (sr2bPairs csr nI nJ a b p q)).getD x 0 : ℤ)) ∧
  (∀ c < nI * nJ, mem ((sr2bAd csr W0 S nI nJ a b).BT + c) =
    sr2bSubT μ nJ numI numJ csr.T_TAB (p * nI) (q * nJ) c) ∧
  (∀ c < nI * nJ, mem ((sr2bAd csr W0 S nI nJ a b).BM + c) =
    sr2bSubM μ nJ numI numJ MASK mI mJ (p * nI) (q * nJ) c)

/-- The memory changed only outside the stage data regions `[W0, BEO)` and `[PAIRS, SCR)`. -/
def Sr2bFr (W0 S nI nJ a b : ℕ) (mem mem' : ℕ → ℤ) : Prop :=
  ∀ y, (W0 ≤ y ∧ y < (sr2bAd csr W0 S nI nJ a b).BEO) ∨
    ((sr2bAd csr W0 S nI nJ a b).PAIRS ≤ y ∧ y < (sr2bAd csr W0 S nI nJ a b).SCR) →
    mem' y = mem y

/-- Cells below `W0` outside the written records are the input's. -/
def Sr2bKeep (W0 OUT cnt : ℕ) (mem : ℕ → ℤ) : Prop :=
  ∀ y < W0, (y < OUT ∨ OUT + 5 * cnt ≤ y) → mem y = μ y

variable {csr}


lemma Sr2bWsDC.fr {W0 S nI nJ a b : ℕ} {m1 m2 : ℕ → ℤ} (h : Sr2bWsDC csr W0 S nI nJ a b m1)
    (hf : Sr2bFr csr W0 S nI nJ a b m1 m2) : Sr2bWsDC csr W0 S nI nJ a b m2 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, -⟩ := sr2bAd_eqs csr W0 S nI nJ a b
  exact ⟨fun x hx => (hf _ (Or.inl ⟨by omega, by omega⟩)).trans (h.1 x hx),
    fun t ht => (hf _ (Or.inl ⟨by omega, by omega⟩)).trans (h.2 t ht)⟩

lemma Sr2bWsPQ.fr {W0 S nI nJ a b MASK mI mJ p q : ℕ} {m1 m2 : ℕ → ℤ}
    (h : Sr2bWsPQ csr W0 S nI nJ a b MASK mI mJ p q m1) (hf : Sr2bFr csr W0 S nI nJ a b m1 m2)
    (hr : (sr2bAd csr W0 S nI nJ a b).PAIRS + 3 * (sr2bPairs csr nI nJ a b p q).length ≤
      (sr2bAd csr W0 S nI nJ a b).SCR) : Sr2bWsPQ csr W0 S nI nJ a b MASK mI mJ p q m2 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, -⟩ := sr2bAd_eqs csr W0 S nI nJ a b
  exact ⟨fun x hx => (hf _ (Or.inr ⟨by omega, by omega⟩)).trans (h.1 x hx),
    fun c hc => (hf _ (Or.inl ⟨by omega, by omega⟩)).trans (h.2.1 c hc),
    fun c hc => (hf _ (Or.inl ⟨by omega, by omega⟩)).trans (h.2.2 c hc)⟩

variable {lim : Limits} {Prog : Program} {dp : ℕ} {ix : Sr2bIx} {m S nI nJ a b N : ℕ}
  {es : List ℕ} {MASK mI mJ OUT W0 : ℕ} {cst : sr2bIdx csr S nI nJ a b → ℕ}

/-- The plan of the hypotheses. -/
noncomputable abbrev Sr2bHyp.plan (H : Sr2bHyp csr lim Prog dp ix m S nI nJ a b N es MASK mI mJ OUT W0 cst) :
    Sr2BatchPlan inst S nI nJ a b (sr2bIdx csr S nI nJ a b) :=
  sr2bPlan csr S nI nJ a b H.hS H.hnI H.hnJ H.ha H.hb

/-- **Batch-loop invariant** before batch `c` of `(p, q)`. -/
def Sr2bBInv (H : Sr2bHyp csr lim Prog dp ix m S nI nJ a b N es MASK mI mJ OUT W0 cst)
    (p q c : ℕ) (σ : State) : Prop :=
  c ≤ sr2bNB csr S nI nJ a b p q ∧ Sr2bTopLoc csr m N es MASK mI mJ OUT W0 S nI nJ a b σ.loc ∧
  σ.loc (39 + m) = (p : ℤ) ∧ σ.loc (40 + m) = (q : ℤ) ∧ σ.loc (41 + m) = (c : ℤ) ∧
  σ.loc (42 + m) = ((sr2bPairs csr nI nJ a b p q).length : ℤ) ∧
  σ.loc (47 + m) = ((p * nI : ℕ) : ℤ) ∧ σ.loc (48 + m) = ((q * nJ : ℕ) : ℤ) ∧
  Sr2bWsDC csr W0 S nI nJ a b σ.mem ∧ Sr2bWsPQ csr W0 S nI nJ a b MASK mI mJ p q σ.mem ∧
  ∃ cnt : ℕ, σ.loc (43 + m) = (cnt : ℤ) ∧
    cnt ≤ (srListSolsMasked inst (sr2maMemMask μ MASK mI mJ)).card ∧
    Sr2bKeep (μ := μ) W0 OUT cnt σ.mem ∧
    Sr2bOutInv H.plan (sr2maMemMask μ MASK mI mJ) OUT
      (sr2bBall csr S nI nJ a b p ++ sr2bBp csr S nI nJ a b p q ++
        (sr2bBq csr S nI nJ a b p q).take c) cnt σ.mem

/-- The body of the batch loop. -/
def sr2bBatchBody (ix : Sr2bIx) (m : ℕ) : Stmt :=
  .set (49 + m) (v (41 + m) *' v 16) ;;
  .call ix.be [v (49 + m), v 16, v (42 + m), v (37 + m), v (28 + m), v 21, v (39 + m), v 19,
    v (27 + m), v 7, v 8, v (47 + m), v (31 + m), v (32 + m), v (33 + m), v (34 + m)] (45 + m) ;;
  .call ix.bl [v (49 + m), v 16 *' v 18, v (42 + m), v (37 + m), v 9, v 10, v 3, v (48 + m),
    v 18, v 20, v (35 + m), v (36 + m)] (45 + m) ;;
  .set (46 + m) (v 14 +' k 5 *' v (43 + m)) ;;
  .call ix.kid (sr2bKidArgs m) (44 + m) ;;
  .call ix.out [v (46 + m), v (44 + m), v (34 + m), v (47 + m), v (48 + m)] (45 + m) ;;
  .set (43 + m) (v (43 + m) +' v (44 + m)) ;;
  .set (41 + m) (v (41 + m) +' k 1)

lemma sr2bBatchLoop_eq (ix : Sr2bIx) (m : ℕ) :
    sr2bBatchLoop ix m = .while (v (41 + m) *' v 16 <' v (42 + m)) (sr2bBatchBody ix m) := rfl

/-! ## 3. One round -/

lemma sr2bOff_lt_tot {f : ℕ → ℕ} {r t S : ℕ} (hr : r < S) (ht : t < f r) :
    sr2bOff f r + t < sr2bOff f S := by
  have := sr2bOff_mono f (Nat.succ_le_of_lt hr); rw [sr2bOff_succ] at this; omega

set_option maxHeartbeats 8000000 in
/-- **One round of the batch loop** (batch `β`). -/
theorem sr2bRound_ends
    (H : Sr2bHyp csr lim Prog dp ix m S nI nJ a b N es MASK mI mJ OUT W0 cst)
    (β : sr2bIdx csr S nI nJ a b) {σ : State}
    (hI : Sr2bBInv H β.1.1.val β.1.2.val β.2.val σ) :
    Ends lim Prog dp (sr2bBatchBody ix m) σ
      (sr2bBatchSteps S nJ a b + (cst β + m) +
        100 * (srListSolsMasked (sr2BatchChild H.plan β)
          (sr2BatchMask H.plan (sr2maMemMask μ MASK mI mJ) β)).card - 6)
      (Sr2bBInv H β.1.1.val β.1.2.val (β.2.val + 1)) := by
  obtain ⟨loc, mem⟩ := σ
  obtain ⟨-, T, g39, g40, g41, g42, g47, g48, hDC, hPQ, cnt, g43, hcnt, hkeep, hout⟩ := hI
  dsimp only at T g39 g40 g41 g42 g47 g48 hDC hPQ g43 hkeep hout
  set p := β.1.1.val with hpdef
  set q := β.1.2.val with hqdef
  set c := β.2.val with hcdef
  have hp : p < sr2CP numI nI := β.1.1.isLt
  have hq : q < sr2CP numJ nJ := β.1.2.isLt
  have hc : c < sr2bNB csr S nI nJ a b p q := β.2.isLt
  have hS := H.hS
  have hd := H.hd
  have hsp := H.hsp
  have hOut := H.hOut
  have hsw := H.hsw
  have hscr := H.scr_le
  have hWd := H.wd
  have hwg := sr2bWd_ge csr W0 S nI nJ a b
  have hroomP := H.pairs_room p q
  have hPrle := sr2bPairs_len_le csr H.ha H.hb (nI := nI) (nJ := nJ) p q
  have hPrle2 := sr2bPairs_len_le2 csr H.hnI H.ha H.hb (nJ := nJ) p q
  obtain ⟨eKEY, eSRC, eDST, eCNT, eBT, eBM, eBEO, eBEI, eBED, eBP, eBLO, eBLV, ePAIRS, eSCR⟩ :=
    sr2bAd_eqs csr W0 S nI nJ a b
  have hT0 : ∀ y, Sr2bInCell csr MASK mI mJ y → mem y = μ y := fun y hy => by
    obtain ⟨h1, h2⟩ := H.hIn y hy; exact hkeep y h1 (by omega)
  set plan := H.plan with hplan
  set eyM := sr2maMemMask μ MASK mI mJ with heyM
  set Pr := sr2bPairs csr nI nJ a b p q with hPr
  set sols := srListSolsMasked inst eyM with hsols
  set solsβ := srListSolsMasked (sr2BatchChild plan β) (sr2BatchMask plan eyM β) with hsolsβ
  have ecS : c * S = β.2.val * S := rfl
  have epI : p * nI = β.1.1.val * nI := rfl
  have eqJ : q * nJ = β.1.2.val * nJ := rfl
  have eNB : sr2bNB csr S nI nJ a b p q = sr2bNB csr S nI nJ a b β.1.1.val β.1.2.val := rfl
  have ePrL : (sr2bPrOf csr S nI nJ a b β).length = Pr.length := rfl
  have ePrL' : (sr2bPairs csr nI nJ a b β.1.1.val β.1.2.val).length = Pr.length := rfl
  have hcS : c * S < Pr.length := (sr2b_lt_ceil_iff hS).mp hc
  have hpos : 0 < Pr.length := by omega
  have hNE0 := (sr2bPairs_pos csr H.ha H.hb hpos).1
  have hNL0 := (sr2bPairs_pos csr H.ha H.hb hpos).2
  have hW0 : W0 ≤ (sr2bAd csr W0 S nI nJ a b).KEY := by omega
  -- the next batch fits in the output region
  have hβeq : (⟨(⟨p, hp⟩, ⟨q, hq⟩), ⟨c, hc⟩⟩ : sr2bIdx csr S nI nJ a b) = β := rfl
  have hpre := sr2bDone_prefix (csr := csr) (S := S) (nI := nI) (nJ := nJ) (a := a) (b := b)
    (c := c + 1) hp hq
  rw [sr2bDone_take_succ hp hq hc, hβeq, ← List.append_assoc] at hpre
  have hnd : (sr2bBall csr S nI nJ a b p ++ sr2bBp csr S nI nJ a b p q ++
      (sr2bBq csr S nI nJ a b p q).take c ++ [β]).Nodup := hpre.sublist.nodup (sr2bBall_nodup _)
  have hroom : cnt + solsβ.card ≤ sols.card := hout.cnt_add_le plan eyM hnd
  have hβnot : β ∉ sr2bBall csr S nI nJ a b p ++ sr2bBp csr S nI nJ a b p q ++
      (sr2bBq csr S nI nJ a b p q).take c := by
    intro h; exact (List.nodup_append.mp hnd).2.2 β h β (List.mem_singleton_self β) rfl
  unfold sr2bBatchBody sr2bBatchSteps
  -- 1. `c·S`
  refine sr2b_setThen ((c * S : ℕ) : ℤ) (c0 := 3) rfl
    (sr_gv_mulN (sr_gv_var g41) (sr_gv_var T.l16) (hWd _ (by omega))) (by omega) ?_
  set loc1 := Function.update loc (49 + m) ((c * S : ℕ) : ℤ) with hloc1
  have T1 : Sr2bTopLoc csr m N es MASK mI mJ OUT W0 S nI nJ a b loc1 := T.update (by omega) _
  have u1 : ∀ i, i < 49 + m → loc1 i = loc i := fun i hi => Function.update_of_ne (by omega) _ _
  -- 2. the `E` side
  have hPm0 : ∀ x < 3 * Pr.length, mem ((sr2bAd csr W0 S nI nJ a b).PAIRS + x) = ((sr2bTriples Pr).getD x 0 : ℤ) := hPQ.1
  refine sr2b_callThen (c0 := 16) rfl (sr2bBE_meets ix H.hProg.2.2.2.2.1 csr H.ha H.hnI β (H.beLay β hpos)
    (by unfold sr2bWs; generalize 2 ^ w = W2; omega) hPm0 hDC.2 hDC.1
    (fun e he => ⟨(hT0 _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))).trans (csr.he_mem e he).1,
      (hT0 _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))).trans (csr.he_mem e he).2⟩))
    (sr2b_safe_all (by simp only [List.Forall]; trivial)) ?_ (by omega) (by omega) ?_
  · have h49 : loc1 (49 + m) = ((c * S : ℕ) : ℤ) := by rw [hloc1, Function.update_self]
    simp only [List.map_cons, List.map_nil, Expr.val, h49, u1 _ (by omega : 16 < 49 + m), T.l16,
      u1 _ (by omega : 42 + m < 49 + m), g42, u1 _ (by omega : 37 + m < 49 + m), T.lPAIRS,
      u1 _ (by omega : 28 + m < 49 + m), T.lCNT, u1 _ (by omega : 21 < 49 + m), T.l21,
      u1 _ (by omega : 39 + m < 49 + m), g39, u1 _ (by omega : 19 < 49 + m), T.l19,
      u1 _ (by omega : 27 + m < 49 + m), T.lDST, u1 _ (by omega : 7 < 49 + m), T.l7,
      u1 _ (by omega : 8 < 49 + m), T.l8, u1 _ (by omega : 47 + m < 49 + m), g47,
      u1 _ (by omega : 31 + m < 49 + m), T.lBEO, u1 _ (by omega : 32 + m < 49 + m), T.lBEI,
      u1 _ (by omega : 33 + m < 49 + m), T.lBED, u1 _ (by omega : 34 + m < 49 + m), T.lBP]
    try rfl
  rintro r1 μ1 ⟨hBO1, hEI1⟩
  have fr1 : ∀ y, y < (sr2bAd csr W0 S nI nJ a b).BEO ∨ (sr2bAd csr W0 S nI nJ a b).BLO ≤ y → μ1 y = mem y := fun y hy =>
    hEI1.2.2 y (by unfold Outside; omega) (by unfold Outside; omega) (by unfold Outside; omega)
      (by unfold Outside; omega)
  set loc2 := Function.update loc1 (45 + m) r1 with hloc2
  have u2 : ∀ i, i < 45 + m → loc2 i = loc i := fun i hi =>
    (Function.update_of_ne (by omega) _ _).trans (u1 i (by omega))
  have g49 : loc2 (49 + m) = ((c * S : ℕ) : ℤ) := by
    rw [hloc2, Function.update_of_ne (by omega), hloc1, Function.update_self]
  -- 3. the `L` side
  have hPm1 : ∀ x < 3 * Pr.length, μ1 ((sr2bAd csr W0 S nI nJ a b).PAIRS + x) = ((sr2bTriples Pr).getD x 0 : ℤ) :=
    fun x hx => (fr1 _ (Or.inr (by omega))).trans (hPm0 x hx)
  have hLOm1 : ∀ y ≤ numR * numJ, μ1 (csr.L_OFF + y) = (csr.lOff y : ℤ) := fun y hy => by
    have := H.lo_in
    rw [fr1 _ (Or.inl (by omega)), hT0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by omega, by omega⟩)))))]
    exact csr.hlOff_mem y hy
  have hLVm1 : ∀ x < csr.lOff (numR * numJ), μ1 (csr.L_VAL + x) = μ (csr.L_VAL + x) := fun x hx => by
    have := H.lv_in hNL0
    rw [fr1 _ (Or.inl (by omega)), hT0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by omega, by omega⟩))))))]
  have hSnJ : (S * nJ : ℤ) ≤ lim.word := by
    have := hWd (S * nJ) (by omega); push_cast at this; exact this
  refine sr2b_callThen (c0 := 14) rfl (sr2bBL_meets ix H.hProg.2.2.2.2.2.1 csr H.hnJ H.hb β H.hLV
    (H.blLay β hpos) (by unfold sr2bWs; generalize 2 ^ w = W2; omega) hPm1 hLOm1 hLVm1)
    (sr2b_safe_all ?_) ?_ (by omega) (by omega) ?_
  · simp only [List.Forall, Expr.Safe, true_and, and_true, Op.eval, Expr.val,
      u2 _ (by omega : 16 < 45 + m), u2 _ (by omega : 18 < 45 + m), T.l16, T.l18]
    rw [abs_of_nonneg (by positivity)]; exact hSnJ
  · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, g49,
      u2 _ (by omega : 16 < 45 + m), T.l16, u2 _ (by omega : 18 < 45 + m), T.l18,
      u2 _ (by omega : 42 + m < 45 + m), g42, u2 _ (by omega : 37 + m < 45 + m), T.lPAIRS,
      u2 _ (by omega : 9 < 45 + m), T.l9, u2 _ (by omega : 10 < 45 + m), T.l10,
      u2 _ (by omega : 3 < 45 + m), T.l3, u2 _ (by omega : 20 < 45 + m), T.l20,
      u2 _ (by omega : 35 + m < 45 + m), T.lBLO, u2 _ (by omega : 36 + m < 45 + m), T.lBLV]
    rw [show loc2 (48 + m) = ((q * nJ : ℕ) : ℤ) by
      rw [hloc2, Function.update_of_ne (by omega), hloc1, Function.update_of_ne (by omega), g48]]
    push_cast; rfl
  rintro r2 μ2 ⟨hLO2, hLI2⟩
  have fr2 : ∀ y, y < (sr2bAd csr W0 S nI nJ a b).BLO ∨ (sr2bAd csr W0 S nI nJ a b).PAIRS ≤ y → μ2 y = μ1 y := fun y hy =>
    hLI2.2.2 y (by unfold Outside; omega) (by unfold Outside; omega)
  set loc3 := Function.update loc2 (45 + m) r2 with hloc3
  -- 4. `OUTc`
  set OUTc := OUT + 5 * cnt with hOUTc
  have u3 : ∀ i, i < 45 + m → loc3 i = loc i := fun i hi =>
    (Function.update_of_ne (by omega) _ _).trans (u2 i hi)
  refine sr2b_setThen ((OUTc : ℕ) : ℤ) (c0 := 5) rfl
    (sr_gv_addN (sr_gv_var (by rw [u3 14 (by omega), T.l14]))
      (sr_gv_mulN (sr_gv_const (hWd 5 (by omega)))
        (sr_gv_var (by rw [u3 _ (by omega : 43 + m < 45 + m), g43])) (hWd _ (by omega)))
      (hWd _ (by omega))) (by omega) ?_
  set loc4 := Function.update loc3 (46 + m) ((OUTc : ℕ) : ℤ) with hloc4
  have T4 : Sr2bTopLoc csr m N es MASK mI mJ OUT W0 S nI nJ a b loc4 :=
    T.congr fun i hi => by
      rw [hloc4, Function.update_of_ne (by omega), u3 i (by omega)]
  -- 5. the child
  have fr12 : ∀ y, y < (sr2bAd csr W0 S nI nJ a b).BEO ∨ (sr2bAd csr W0 S nI nJ a b).PAIRS ≤ y → μ2 y = mem y := fun y hy =>
    (fr2 y (by omega)).trans (fr1 y (by omega))
  have hTb : ∀ (i : Fin nI) (j : Fin nJ), μ2 ((sr2bAd csr W0 S nI nJ a b).BT + i.val * nJ + j.val) =
      ((sr2BatchT plan β i j).val : ℤ) := fun i j => by
    have hij := sr2ma_cell_lt i.isLt j.isLt
    have h := sr2bSub_T (MASK := 0) (mI := 0) (mJ := 0) (BT := 0) (BM := 0) plan β csr.hT i j
    rw [Nat.add_assoc, fr12 _ (Or.inl (by omega)), hPQ.2.1 _ hij]
    exact h
  have hMb : ∀ (i : Fin nI) (j : Fin nJ), μ2 ((sr2bAd csr W0 S nI nJ a b).BM + i.val * nJ + j.val) =
      if sr2BatchMask plan eyM β i j then 1 else 0 := fun i j => by
    have hij := sr2ma_cell_lt i.isLt j.isLt
    rw [Nat.add_assoc, fr12 _ (Or.inl (by omega)), hPQ.2.2 _ hij]
    exact sr2bSub_M plan β i j
  have hBEoff := sr2bBE_off_le csr β S
  have hEO2 : ∀ r ≤ S, μ2 ((sr2bAd csr W0 S nI nJ a b).BEO + r) =
      (sr2bOff (fun r => (sr2bBE csr S nI nJ a b β r).length) r : ℤ) := fun r hr => by
    rw [fr2 _ (Or.inl (by omega)), hBO1 r hr]
  have hEW2 : ∀ r < S, ∀ t (ht : t < (sr2bBE csr S nI nJ a b β r).length),
      μ2 ((sr2bAd csr W0 S nI nJ a b).BEI + (sr2bOff (fun r => (sr2bBE csr S nI nJ a b β r).length) r + t)) =
        (((sr2bBE csr S nI nJ a b β r)[t]'ht).1 : ℤ) ∧
      μ2 ((sr2bAd csr W0 S nI nJ a b).BED + (sr2bOff (fun r => (sr2bBE csr S nI nJ a b β r).length) r + t)) =
        (((sr2bBE csr S nI nJ a b β r)[t]'ht).2 : ℤ) := fun r hr t ht => by
    have hlt := sr2bOff_lt_tot (f := fun r => (sr2bBE csr S nI nJ a b β r).length) hr ht
    rw [fr2 _ (Or.inl (by omega)), fr2 _ (Or.inl (by omega))]
    exact hEI1.2.1 r hr t ht
  let csr' := sr2bBatchCsr csr H.hS H.hnI H.hnJ H.ha H.hb H.hLV β μ2 (sr2bAd csr W0 S nI nJ a b).BT (sr2bAd csr W0 S nI nJ a b).BEO (sr2bAd csr W0 S nI nJ a b).BEI (sr2bAd csr W0 S nI nJ a b).BED (sr2bAd csr W0 S nI nJ a b).BLO
    (sr2bAd csr W0 S nI nJ a b).BLV hTb hEO2 hEW2 hLO2 hLI2.2.1
  have hOUTβ : OUTc + 5 * solsβ.card ≤ W0 := by omega
  refine sr2b_callThen (sr2bKidArgs_cost m) (H.hK β μ2 csr' OUTc rfl rfl rfl rfl rfl rfl hBEoff
    (sr2bBL_off_tight csr H.hnJ β) hMb hOUTβ) sr2bKidArgs_safe
    (sr2bKidArgs_val T4 H.hm (by rw [hloc4, Function.update_self])) (by omega) (by omega) ?_
  rintro r3 μ3 ⟨outList, hnd3, hfs3, hres3, hseg3, hfr3⟩
  have hlen : outList.length = solsβ.card := by
    exact (List.toFinset_card_of_nodup hnd3).symm.trans (congrArg Finset.card hfs3)
  have fr3 : ∀ y, y < (sr2bAd csr W0 S nI nJ a b).SCR → (y < OUTc ∨ OUTc + 5 * outList.length ≤ y) → μ3 y = μ2 y :=
    fun y h1 h2 => hfr3 y h1 h2
  set loc5 := Function.update loc4 (44 + m) r3 with hloc5
  have u5 : ∀ i, i ≠ 44 + m → i ≠ 45 + m → i ≠ 46 + m → i ≠ 49 + m → loc5 i = loc i :=
    fun i h1 h2 h3 h4 => by
      rw [hloc5, Function.update_of_ne h1, hloc4, Function.update_of_ne h3, hloc3,
        Function.update_of_ne h2, hloc2, Function.update_of_ne h2, hloc1, Function.update_of_ne h4]
  -- 6. back-pointers
  set bp : Fin S → ℕ := fun s => sr2bBPv (sr2bTU (sr2bPrOf csr S nI nJ a b β)) (β.2.val * S)
    (sr2bPrOf csr S nI nJ a b β).length s.val with hbp
  have hbp3 : ∀ s : Fin S, μ3 ((sr2bAd csr W0 S nI nJ a b).BP + s.val) = ((bp s : ℕ) : ℤ) := fun s => by
    have := s.isLt
    rw [fr3 _ (by omega) (Or.inr (by omega)), fr2 _ (Or.inl (by omega))]
    exact (hEI1.1 s.val s.isLt).2
  have hw5 : (5 : ℤ) ≤ lim.word := hWd 5 (by omega)
  have hwI : ((nI + p * nI : ℕ) : ℤ) ≤ lim.word := hWd _ (by
    have := ((sr2b_lt_ceil_iff H.hnI).mp hp); omega)
  have hwJ : ((nJ + q * nJ : ℕ) : ℤ) ≤ lim.word := hWd _ (by
    have := ((sr2b_lt_ceil_iff H.hnJ).mp hq); omega)
  refine sr2b_callThen (c0 := 5) rfl (sr2bOut_meets ix H.hProg.2.2.2.2.2.2.1 (OI := p * nI)
    (OJ := q * nJ) outList bp hseg3 hbp3 (Or.inr (by omega)) (by omega) (by omega) hsw hw5 hwI hwJ)
    (sr2b_safe_all (by simp only [List.Forall]; trivial)) ?_ (by omega) (by omega) ?_
  · have e46 : loc5 (46 + m) = ((OUTc : ℕ) : ℤ) := by
      rw [hloc5, Function.update_of_ne (by omega), hloc4, Function.update_self]
    have e44 : loc5 (44 + m) = (outList.length : ℤ) := by
      rw [hloc5, Function.update_self, hres3]
    simp only [List.map_cons, List.map_nil, Expr.val, e46, e44,
      u5 (34 + m) (by omega) (by omega) (by omega) (by omega), T.lBP,
      u5 (47 + m) (by omega) (by omega) (by omega) (by omega), g47,
      u5 (48 + m) (by omega) (by omega) (by omega) (by omega), g48]
  rintro r4 μ4 ⟨hμ4, hseg4⟩
  have fr4 : ∀ y, (y < OUTc ∨ OUTc + 5 * outList.length ≤ y) → μ4 y = μ3 y := fun y hy => by
    rw [hμ4]; exact sr2bOutMem_out hy
  set loc6 := Function.update loc5 (45 + m) r4 with hloc6
  have u6 : ∀ i, i ≠ 44 + m → i ≠ 45 + m → i ≠ 46 + m → i ≠ 49 + m → loc6 i = loc i :=
    fun i h1 h2 h3 h4 => by rw [hloc6, Function.update_of_ne h2, u5 i h1 h2 h3 h4]
  -- 7. `cnt += res`, `c += 1`
  refine sr2b_setThen (((cnt + outList.length : ℕ)) : ℤ) (c0 := 3) rfl
    (sr_gv_addN (sr_gv_var (by rw [u6 _ (by omega) (by omega) (by omega) (by omega), g43]))
      (sr_gv_var (by rw [hloc6, Function.update_of_ne (by omega), hloc5, Function.update_self,
        hres3])) (hWd _ (by omega))) (by omega) ?_
  refine sr2b_set (((c + 1 : ℕ)) : ℤ) (c0 := 3) rfl
    (sr_gv_addN (sr_gv_var (by
        rw [Function.update_of_ne (by omega), u6 _ (by omega) (by omega) (by omega) (by omega),
          g41]))
      (sr_gv_const (hWd 1 (by omega))) (hWd _ (by
        have := Nat.le_mul_of_pos_right c hS; omega)))
    (by omega) ?_
  -- the invariant after the round
  have fr34 : ∀ y, y < (sr2bAd csr W0 S nI nJ a b).SCR → (y < (sr2bAd csr W0 S nI nJ a b).BEO ∨ (sr2bAd csr W0 S nI nJ a b).PAIRS ≤ y) →
      (y < OUTc ∨ OUTc + 5 * outList.length ≤ y) → μ4 y = mem y := fun y h1 h2 h3 => by
    rw [fr4 y h3, fr3 y h1 h3]; exact fr12 y h2
  have hFr : Sr2bFr csr W0 S nI nJ a b mem μ4 := fun y hy =>
    fr34 y (by omega) (by omega) (Or.inr (by omega))
  have u7 : ∀ i, i ≠ 41 + m → i ≠ 43 + m → i ≠ 44 + m → i ≠ 45 + m → i ≠ 46 + m → i ≠ 49 + m →
      Function.update (Function.update loc6 (43 + m) ((cnt + outList.length : ℕ) : ℤ)) (41 + m)
        ((c + 1 : ℕ) : ℤ) i = loc i := fun i h0 h1 h2 h3 h4 h5 => by
    rw [Function.update_of_ne h0, Function.update_of_ne h1, u6 i h2 h3 h4 h5]
  have hbp' : ∀ s x, plan.slot β s = some x → bp s = x.1.val :=
    fun s x h => sr2bBPv_slot csr β s x h
  have hmem : ∀ s' ∈ outList, s' ∈ solsβ := fun s hs => by
    have h := List.mem_toFinset.mpr hs; rw [hfs3] at h; exact h
  have e : outList.flatMap (sr2bRec bp (p * nI) (q * nJ)) =
      (outList.filterMap (sr2BatchExpand plan β)).flatMap srSolWords :=
    sr2bRecs_eq_expand plan eyM β bp hbp' outList hmem
  rw [e] at hseg4
  have hout' := hout.snoc plan eyM hβnot hnd3 hfs3
    (fun y h1 h2 => fr34 y (by omega) (Or.inl (by omega)) (Or.inl (by omega))) hseg4
  refine ⟨by omega, T.congr fun i hi => u7 i (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega),
    by dsimp only; rw [u7 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g39],
    by dsimp only; rw [u7 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g40],
    by dsimp only; rw [Function.update_self],
    by dsimp only; rw [u7 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g42],
    by dsimp only; rw [u7 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g47],
    by dsimp only; rw [u7 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g48],
    hDC.fr hFr, hPQ.fr hFr hroomP, cnt + outList.length,
    by dsimp only; rw [Function.update_of_ne (by omega), Function.update_self],
    by show cnt + outList.length ≤ sols.card; omega, ?_, ?_⟩
  · intro y hy h
    dsimp only
    by_cases h' : y < OUT
    · rw [fr34 y (by omega) (Or.inl (by omega)) (Or.inl (by omega))]
      exact hkeep y hy (Or.inl h')
    · rw [fr34 y (by omega) (Or.inl (by omega)) (Or.inr (by omega))]
      exact hkeep y hy (Or.inr (by omega))
  · dsimp only
    rw [sr2bDone_take_succ hp hq hc, hβeq, ← List.append_assoc]
    exact hout'

end Bat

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
# W7 RAM, step 4: the batch loop and one interval pair (`ModSr2BatchRamDrvPQ`)

* `sr2bBatchLoop_ends`: the batch loop of `(p, q)` runs all `sr2bNB … p q` rounds;
* `sr2bPQ_ends`: one interval pair (`pairs`, `sub`, the batch loop, `q += 1`) keeps the `q`-loop
  invariant `Sr2bQInv`.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-- The CSR over a memory that agrees with the input cells. -/
def sr2bCsrAt {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ μ' : ℕ → ℤ}
    (csr : SrListCsr inst μ) {MASK mI mJ : ℕ}
    (h : ∀ y, Sr2bInCell csr MASK mI mJ y → μ' y = μ y) : SrListCsr inst μ' where
  T_TAB := csr.T_TAB
  E_OFF := csr.E_OFF
  E_I := csr.E_I
  E_D := csr.E_D
  L_OFF := csr.L_OFF
  L_VAL := csr.L_VAL
  eOff := csr.eOff
  eI := csr.eI
  eD := csr.eD
  lOff := csr.lOff
  hT := fun i j => by
    have hij : i.val * numJ + j.val < numI * numJ := sr2ma_cell_lt i.isLt j.isLt
    rw [h _ (Or.inl ⟨by omega, by omega⟩)]; exact csr.hT i j
  heOff_zero := csr.heOff_zero
  heOff_mono := csr.heOff_mono
  heOff_mem := fun v hv => by
    rw [h _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact csr.heOff_mem v hv
  he_mem := fun p hp => by
    rw [h _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))),
      h _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))]
    exact csr.he_mem p hp
  he_sound := csr.he_sound
  he_nodup := csr.he_nodup
  he_complete := csr.he_complete
  hlOff_zero := csr.hlOff_zero
  hlOff_mono := csr.hlOff_mono
  hlOff_mem := fun idx hidx => by
    rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))]
    exact csr.hlOff_mem idx hidx
  hl_len := csr.hl_len
  hl_sorted := fun v j p₁ p₂ h1 h2 h3 => by
    have hhi := csr.lOff_mono_le (show v.val * numJ + j.val + 1 ≤ numR * numJ by
      have := Nat.mul_le_mul_right numJ v.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega)
      le_rfl
    rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))),
      h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))]
    exact csr.hl_sorted v j p₁ p₂ h1 h2 h3
  hl_mem_iff := fun v j l => by
    rw [csr.hl_mem_iff v j l]
    have hhi := csr.lOff_mono_le (show v.val * numJ + j.val + 1 ≤ numR * numJ by
      have := Nat.mul_le_mul_right numJ v.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega)
      le_rfl
    constructor <;> rintro ⟨p, h1, h2, h3⟩ <;> refine ⟨p, h1, h2, ?_⟩
    · rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))]
      exact h3
    · rwa [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))] at h3

/-- `pairs` over a memory that agrees with the input cells. -/
theorem sr2bPairs_meetsAt {lim : Limits} {Prog : Program} {d : ℕ} (ix : Sr2bIx)
    (hP : Prog[ix.pairs]? = some sr2bPairsBody)
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ μ' : ℕ → ℤ}
    (csr : SrListCsr inst μ) {MASK mI mJ : ℕ}
    (h : ∀ y, Sr2bInCell csr MASK mI mJ y → μ' y = μ y) {nI nJ a b p q CNT PAIRS : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hp : p < sr2CP numI nI)
    (L : Sr2bPairsLay lim numR numJ (sr2CP numI nI) nJ q
      (csr.eOff numR + csr.lOff (numR * numJ)) a b CNT csr.L_OFF PAIRS
      (sr2bPairs csr nI nJ a b p q).length)
    (hC : ∀ t ≤ numR * sr2CP numI nI, μ' (CNT + t) = (sr2bSt csr nI t : ℤ)) :
    Meets lim Prog ix.pairs d
      [(p : ℤ), (q : ℤ), (numR : ℤ), (numJ : ℤ), (sr2CP numI nI : ℤ), (a : ℤ), (b : ℤ), (nJ : ℤ),
        (CNT : ℤ), (csr.L_OFF : ℤ), (PAIRS : ℤ)] μ'
      (sr2bPairsSteps numR (fun u => sr2bNE csr nI a u p) (fun u => sr2bNL csr nJ b u q) + 2)
      fun r μ'' => r = ((sr2bPairs csr nI nJ a b p q).length : ℤ) ∧
        μ'' = sr2bPairsMem μ' PAIRS (sr2bPairs csr nI nJ a b p q)
          (sr2bPairs csr nI nJ a b p q).length :=
  sr2bPairs_meets ix hP (sr2bCsrAt csr h) ha hb hp L hC

section PQ
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ}
variable {lim : Limits} {Prog : Program} {dp : ℕ} {ix : Sr2bIx} {m S nI nJ a b N : ℕ}
  {es : List ℕ} {MASK mI mJ OUT W0 : ℕ} {cst : sr2bIdx csr S nI nJ a b → ℕ}

lemma sr2bCostPQC_eq (H : Sr2bHyp csr lim Prog dp ix m S nI nJ a b N es MASK mI mJ OUT W0 cst)
    (β : sr2bIdx csr S nI nJ a b) :
    sr2bCostPQC csr H.plan (sr2maMemMask μ MASK mI mJ) (fun β => cst β + m) β.1.1.val β.1.2.val
      β.2.val = sr2bBatchSteps S nJ a b + (cst β + m) +
        100 * (srListSolsMasked (sr2BatchChild H.plan β)
          (sr2BatchMask H.plan (sr2maMemMask μ MASK mI mJ) β)).card := by
  unfold sr2bCostPQC
  rw [dif_pos ⟨β.1.1.isLt, β.1.2.isLt, β.2.isLt⟩]

set_option maxHeartbeats 2000000 in
/-- **The batch loop of `(p, q)`.** -/
theorem sr2bBatchLoop_ends
    (H : Sr2bHyp csr lim Prog dp ix m S nI nJ a b N es MASK mI mJ OUT W0 cst)
    {p q : ℕ} (hp : p < sr2CP numI nI) (hq : q < sr2CP numJ nJ) {σ : State}
    (hI : Sr2bBInv H p q 0 σ) :
    Ends lim Prog dp (sr2bBatchLoop ix m) σ
      (∑ c ∈ Finset.range (sr2bNB csr S nI nJ a b p q),
        sr2bCostPQC csr H.plan (sr2maMemMask μ MASK mI mJ) (fun β => cst β + m) p q c + 6)
      (Sr2bBInv H p q (sr2bNB csr S nI nJ a b p q)) := by
  rw [sr2bBatchLoop_eq]
  have hS := H.hS
  have hcond : ∀ c (σ : State), Sr2bBInv H p q c σ →
      (v (41 + m) *' v 16 <' v (42 + m)).Safe lim σ ∧
      ((v (41 + m) *' v 16 <' v (42 + m)).Holds σ ↔ c < sr2bNB csr S nI nJ a b p q) := by
    rintro c σ ⟨hc, T, -, -, g41, g42, -⟩
    have hcS : c * S ≤ (sr2bPairs csr nI nJ a b p q).length + S := by
      have := Nat.div_mul_le_self ((sr2bPairs csr nI nJ a b p q).length + S - 1) S
      have := Nat.mul_le_mul_right S hc
      unfold sr2bNB at *; omega
    have hroom := H.pairs_room p q
    have hsc := H.scr_le
    have hwg := sr2bWd_ge csr W0 S nI nJ a b
    have hPrle := sr2bPairs_len_le csr H.ha H.hb (nI := nI) (nJ := nJ) p q
    have hw := H.wd (c * S) (by omega)
    refine ⟨⟨⟨trivial, trivial, ?_⟩, trivial⟩, ?_⟩
    · simp only [Expr.val, Op.eval, g41, T.l16]
      rw [abs_of_nonneg (by positivity)]; push_cast at hw; exact hw
    · simp only [Cond.Holds, Expr.val, Op.eval, g41, T.l16, g42]
      have key : c < sr2bNB csr S nI nJ a b p q ↔
          c * S < (sr2bPairs csr nI nJ a b p q).length := sr2b_lt_ceil_iff hS
      rw [key]; norm_cast
  refine (Ends.while (Sr2bBInv H p q) (sr2bNB csr S nI nJ a b p q)
    (fun c => sr2bCostPQC csr H.plan (sr2maMemMask μ MASK mI mJ) (fun β => cst β + m) p q c - 6)
    hI ?_ ?_).mono ?_ fun _ h => h
  · intro c σ hc hIc
    obtain ⟨hs, hh⟩ := hcond c σ hIc
    refine ⟨hs, hh.mpr hc, ?_⟩
    have := sr2bRound_ends (ix := ix) H ⟨(⟨p, hp⟩, ⟨q, hq⟩), ⟨c, hc⟩⟩ hIc
    rw [← sr2bCostPQC_eq H] at this
    exact this
  · intro σ hIn
    obtain ⟨hs, hh⟩ := hcond _ σ hIn
    exact ⟨hs, fun h => absurd (hh.mp h) (lt_irrefl _), hIn⟩
  · have hc : (v (41 + m) *' v 16 <' v (42 + m)).cost = 5 := rfl
    rw [hc]
    refine Nat.add_le_add_right (Finset.sum_le_sum fun c hc' => ?_) _
    have hge : 6 ≤ sr2bCostPQC csr H.plan (sr2maMemMask μ MASK mI mJ) (fun β => cst β + m) p q c := by
      have hc'' := Finset.mem_range.mp hc'
      have := sr2bCostPQC_eq H ⟨(⟨p, hp⟩, ⟨q, hq⟩), ⟨c, hc''⟩⟩
      dsimp only at this; rw [this]; unfold sr2bBatchSteps; omega
    omega

/-- The `q`-loop invariant before interval pair `(p, q)`. -/
def Sr2bQInv (H : Sr2bHyp csr lim Prog dp ix m S nI nJ a b N es MASK mI mJ OUT W0 cst)
    (p q : ℕ) (σ : State) : Prop :=
  q ≤ sr2CP numJ nJ ∧ Sr2bTopLoc csr m N es MASK mI mJ OUT W0 S nI nJ a b σ.loc ∧
  σ.loc (39 + m) = (p : ℤ) ∧ σ.loc (40 + m) = (q : ℤ) ∧ Sr2bWsDC csr W0 S nI nJ a b σ.mem ∧
  ∃ cnt : ℕ, σ.loc (43 + m) = (cnt : ℤ) ∧
    cnt ≤ (srListSolsMasked inst (sr2maMemMask μ MASK mI mJ)).card ∧
    Sr2bKeep (μ := μ) W0 OUT cnt σ.mem ∧
    Sr2bOutInv H.plan (sr2maMemMask μ MASK mI mJ) OUT
      (sr2bBall csr S nI nJ a b p ++ sr2bBp csr S nI nJ a b p q) cnt σ.mem

/-- The time of interval pair `(p, q)` without the loop test. -/
noncomputable def sr2bPQSteps (H : Sr2bHyp csr lim Prog dp ix m S nI nJ a b N es MASK mI mJ OUT W0 cst)
    (p q : ℕ) : ℕ :=
  sr2bPairsSteps numR (fun u => sr2bNE csr nI a u p) (fun u => sr2bNL csr nJ b u q) +
    sr2bSubSteps nI nJ + 100 +
    ∑ c ∈ Finset.range (sr2bNB csr S nI nJ a b p q),
      sr2bCostPQC csr H.plan (sr2maMemMask μ MASK mI mJ) (fun β => cst β + m) p q c

lemma sr2bSubT_congr {μa μb : ℕ → ℤ} {nJ numI numJ TT OI OJ c : ℕ}
    (h : ∀ i < numI, ∀ j < numJ, μa (TT + i * numJ + j) = μb (TT + i * numJ + j)) :
    sr2bSubT μa nJ numI numJ TT OI OJ c = sr2bSubT μb nJ numI numJ TT OI OJ c := by
  unfold sr2bSubT; split_ifs with h1
  · exact h _ h1.1 _ h1.2
  · rfl

lemma sr2bSubM_congr {μa μb : ℕ → ℤ} {nJ numI numJ MASK mI mJ OI OJ c : ℕ}
    (h : ∀ i < numI, ∀ j < numJ, μa (MASK + i * mI + j * mJ) = μb (MASK + i * mI + j * mJ)) :
    sr2bSubM μa nJ numI numJ MASK mI mJ OI OJ c = sr2bSubM μb nJ numI numJ MASK mI mJ OI OJ c := by
  unfold sr2bSubM
  by_cases h1 : OI + c / nJ < numI ∧ OJ + c % nJ < numJ
  · rw [h _ h1.1 _ h1.2]
  · rw [if_neg (by tauto), if_neg (by tauto)]

set_option maxHeartbeats 8000000 in
/-- **One interval pair `(p, q)`.** -/
theorem sr2bPQ_ends (H : Sr2bHyp csr lim Prog dp ix m S nI nJ a b N es MASK mI mJ OUT W0 cst)
    {p q : ℕ} (hp : p < sr2CP numI nI) (hq : q < sr2CP numJ nJ) {σ : State}
    (hI : Sr2bQInv H p q σ) :
    Ends lim Prog dp (sr2bPQBody ix m) σ (sr2bPQSteps H p q - 4) (Sr2bQInv H p (q + 1)) := by
  obtain ⟨loc, mem⟩ := σ
  obtain ⟨-, T, g39, g40, hDC, cnt, g43, hcnt, hkeep, hout⟩ := hI
  dsimp only at T g39 g40 hDC g43 hkeep hout
  set Pr := sr2bPairs csr nI nJ a b p q with hPr
  obtain ⟨eKEY, eSRC, eDST, eCNT, eBT, eBM, eBEO, eBEI, eBED, eBP, eBLO, eBLV, ePAIRS, eSCR⟩ :=
    sr2bAd_eqs csr W0 S nI nJ a b
  have hsp := H.hsp
  have hd := H.hd
  have hOut := H.hOut
  have hsc := H.scr_le
  have hroomP := H.pairs_room p q
  have hroomP' : (sr2bAd csr W0 S nI nJ a b).PAIRS + 3 * Pr.length ≤
      (sr2bAd csr W0 S nI nJ a b).SCR := H.pairs_room p q
  have hWd := H.wd
  have hwg := sr2bWd_ge csr W0 S nI nJ a b
  have hpI := (sr2b_lt_ceil_iff H.hnI).mp hp
  have hqJ := (sr2b_lt_ceil_iff H.hnJ).mp hq
  have hI0 : 0 < numI := by
    rcases Nat.eq_zero_or_pos numI with h | h
    · rw [h] at hpI; omega
    · exact h
  have hJ0 : 0 < numJ := by
    rcases Nat.eq_zero_or_pos numJ with h | h
    · rw [h] at hqJ; omega
    · exact h
  have hT0 : ∀ y, Sr2bInCell csr MASK mI mJ y → mem y = μ y := fun y hy => by
    obtain ⟨h1, h2⟩ := H.hIn y hy; exact hkeep y h1 (by omega)
  have ht := H.t_in hI0 hJ0
  unfold sr2bPQBody sr2bPQSteps
  -- 1. pairs
  refine sr2b_callThen (c0 := 11) rfl (sr2bPairs_meetsAt ix H.hProg.2.2.1 csr hT0 H.ha H.hb hp
    (H.pairsLay hq) hDC.2) (sr2b_safe_all (by simp only [List.Forall]; trivial)) ?_ (by omega)
    (by omega) ?_
  · simp only [List.map_cons, List.map_nil, Expr.val, g39, g40, T.l1, T.l3, T.l21, T.l19, T.l20,
      T.l18, T.lCNT, T.l9, T.lPAIRS]
  rintro r1 μ1 ⟨hr1, hμ1⟩
  have fr1 : ∀ y, Outside (sr2bAd csr W0 S nI nJ a b).PAIRS (3 * Pr.length) y → μ1 y = mem y := fun y hy => by
    rw [hμ1]; exact sr2bPairsMem_out hy
  set loc1 := Function.update loc (42 + m) r1 with hloc1
  -- 2. offsets
  refine sr2b_setThen ((p * nI : ℕ) : ℤ) (c0 := 3) rfl
    (sr_gv_mulN (sr_gv_var (by rw [hloc1, Function.update_of_ne (by omega), g39]))
      (sr_gv_var (by rw [hloc1, Function.update_of_ne (by omega), T.l17])) (hWd _ (by
        omega))) (by omega) ?_
  refine sr2b_setThen ((q * nJ : ℕ) : ℤ) (c0 := 3) rfl
    (sr_gv_mulN (sr_gv_var (by
        rw [Function.update_of_ne (by omega), hloc1, Function.update_of_ne (by omega), g40]))
      (sr_gv_var (by
        rw [Function.update_of_ne (by omega), hloc1, Function.update_of_ne (by omega), T.l18]))
      (hWd _ (by omega))) (by omega) ?_
  set loc3 := Function.update (Function.update loc1 (47 + m) ((p * nI : ℕ) : ℤ)) (48 + m)
    ((q * nJ : ℕ) : ℤ) with hloc3
  have u3 : ∀ i, i ≠ 42 + m → i ≠ 47 + m → i ≠ 48 + m → loc3 i = loc i := fun i h1 h2 h3 => by
    rw [hloc3, Function.update_of_ne h3, Function.update_of_ne h2, hloc1, Function.update_of_ne h1]
  -- 3. sub-table and mask
  refine sr2b_callThen (c0 := 13) rfl (sr2bSub_meets ix H.hProg.2.2.2.1 (H.subLay hI0 hJ0)
    (OI := p * nI) (OJ := q * nJ) (by omega) (by omega))
    (sr2b_safe_all ?_) ?_ (by omega) (by omega) ?_
  · simp only [List.Forall, Expr.Safe, true_and, and_true]
    exact hWd 0 (Nat.zero_le _)
  · simp only [List.map_cons, List.map_nil, Expr.val, Nat.cast_ofNat,
      u3 17 (by omega) (by omega) (by omega), u3 18 (by omega) (by omega) (by omega),
      u3 2 (by omega) (by omega) (by omega), u3 3 (by omega) (by omega) (by omega),
      u3 5 (by omega) (by omega) (by omega), u3 11 (by omega) (by omega) (by omega),
      u3 12 (by omega) (by omega) (by omega), u3 13 (by omega) (by omega) (by omega),
      u3 (29 + m) (by omega) (by omega) (by omega), u3 (30 + m) (by omega) (by omega) (by omega),
      T.l17, T.l18, T.l2, T.l3, T.l5, T.l11, T.l12, T.l13, T.lBT, T.lBM]
    rw [hloc3, Function.update_self, Function.update_of_ne (by omega), Function.update_self]
    simp
  rintro r2 μ2 hμ2
  have fr2 : ∀ y, (y < (sr2bAd csr W0 S nI nJ a b).BT ∨ (sr2bAd csr W0 S nI nJ a b).BM + nI * nJ ≤ y) → μ2 y = μ1 y := fun y hy => by
    rw [hμ2]; exact sr2bSubMem_out (by omega) (by omega)
  have fr12 : ∀ y, (y < (sr2bAd csr W0 S nI nJ a b).BT ∨ (sr2bAd csr W0 S nI nJ a b).BEO ≤ y) → (y < (sr2bAd csr W0 S nI nJ a b).PAIRS ∨ (sr2bAd csr W0 S nI nJ a b).SCR ≤ y) → μ2 y = mem y :=
    fun y h1 h2 => by rw [fr2 y (by omega), fr1 y (by unfold Outside; omega)]
  set loc4 := Function.update loc3 (45 + m) r2 with hloc4
  -- 4. `c := 0`, the batch loop
  refine sr2b_setThen (0 : ℤ) (c0 := 1) rfl (sr_gv_const (c := 0) (hWd 0 (Nat.zero_le _)))
    (by omega) ?_
  set loc5 := Function.update loc4 (41 + m) ((0 : ℕ) : ℤ) with hloc5
  have u5 : ∀ i, i ≠ 41 + m → i ≠ 42 + m → i ≠ 45 + m → i ≠ 47 + m → i ≠ 48 + m →
      loc5 i = loc i := fun i h0 h1 h2 h3 h4 => by
    rw [hloc5, Function.update_of_ne h0, hloc4, Function.update_of_ne h2, u3 i h1 h3 h4]
  have hmT : ∀ i < numI, ∀ j < numJ, mem (csr.T_TAB + i * numJ + j) =
      μ (csr.T_TAB + i * numJ + j) := by
    intro i hi j hj
    have := sr2ma_cell_lt hi hj
    exact hT0 _ (Or.inl ⟨by omega, by omega⟩)
  have hmM : ∀ i < numI, ∀ j < numJ, mem (MASK + i * mI + j * mJ) =
      μ (MASK + i * mI + j * mJ) := fun i hi j hj =>
    hT0 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩))))))
  have hI0' : Sr2bBInv H p q 0 ⟨loc5, μ2⟩ := by
    unfold Sr2bBInv; dsimp only
    refine ⟨Nat.zero_le _, T.congr fun i hi => u5 i (by omega) (by omega) (by omega) (by omega)
        (by omega),
      by rw [u5 _ (by omega) (by omega) (by omega) (by omega) (by omega), g39],
      by rw [u5 _ (by omega) (by omega) (by omega) (by omega) (by omega), g40],
      by rw [hloc5, Function.update_self],
      by rw [hloc5, Function.update_of_ne (by omega), hloc4, Function.update_of_ne (by omega),
        hloc3, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hloc1,
        Function.update_self, hr1],
      by rw [hloc5, Function.update_of_ne (by omega), hloc4, Function.update_of_ne (by omega),
        hloc3, Function.update_of_ne (by omega), Function.update_self],
      by rw [hloc5, Function.update_of_ne (by omega), hloc4, Function.update_of_ne (by omega),
        hloc3, Function.update_self],
      ⟨fun x hx => (fr12 _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hDC.1 x hx),
        fun t ht => (fr12 _ (Or.inl (by omega)) (Or.inl (by omega))).trans (hDC.2 t ht)⟩,
      ⟨fun x hx => by
          rw [fr2 _ (Or.inr (by omega)), hμ1]
          exact wrote_done hx,
        fun c hc => by
          rw [hμ2]; simp only [sr2bSubMem]
          rw [if_pos (by omega), Nat.add_sub_cancel_left]
          refine sr2bSubT_congr fun i hi j hj => ?_
          rw [fr1 _ (by unfold Outside; have := sr2ma_cell_lt hi hj; omega), hmT i hi j hj],
        fun c hc => by
          rw [hμ2]; simp only [sr2bSubMem]
          rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
          refine sr2bSubM_congr fun i hi j hj => ?_
          have := H.mask_in (mI := mI) (mJ := mJ) hi hj
          rw [fr1 _ (by unfold Outside; omega), hmM i hi j hj]⟩,
      cnt, by rw [u5 _ (by omega) (by omega) (by omega) (by omega) (by omega), g43], hcnt,
      fun y hy h => (fr12 y (Or.inl (by omega)) (Or.inl (by omega))).trans (hkeep y hy h), ?_⟩
    rw [List.take_zero, List.append_nil]
    exact hout.congr _ _ fun y h1 h2 => fr12 y (Or.inl (by omega)) (Or.inl (by omega))
  refine sr_next _ (sr2bBatchLoop_ends H hp hq hI0') (by omega) ?_
  rintro ⟨loc6, μ6⟩ ⟨-, T6, h39, h40, -, -, -, -, hDC6, -, cnt6, h43, hcnt6, hkeep6, hout6⟩
  dsimp only at T6 h39 h40 hDC6 h43 hkeep6 hout6
  -- 5. `q += 1`
  refine sr2b_set ((q + 1 : ℕ) : ℤ) (c0 := 3) rfl
    (sr_gv_addN (sr_gv_var h40) (sr_gv_const (hWd 1 (by omega)))
      (hWd _ (by have : sr2CP numJ nJ ≤ numJ := sr2b_ceil_le_self H.hnJ; omega))) (by omega) ?_
  unfold Sr2bQInv; dsimp only
  refine ⟨by omega, T6.update (by omega) _,
    by rw [Function.update_of_ne (by omega), h39], by rw [Function.update_self], hDC6, cnt6,
    by rw [Function.update_of_ne (by omega), h43], hcnt6, hkeep6, ?_⟩
  rw [List.take_of_length_le (by rw [sr2bBq_length p q hp hq])] at hout6
  rw [sr2bBp_succ, ← List.append_assoc]
  exact hout6

end PQ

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
# Per-kid pipeline: the merged kid instance survives writes above it (`ModSr2StepCorrPipeKidAt`)

`sr2sp_kidAt_congr`: `Sr2spKidAt … μ KB KEND` holds for every `μ'` that agrees with `μ` on
`[KB, KEND)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Monotone prefix values from one-step growth on positions below `n`. -/
theorem sr2sp_mono_of_step {g : ℕ → ℕ} {n : ℕ} (h : ∀ p < n, g p ≤ g (p + 1)) :
    ∀ p q, p ≤ q → q ≤ n → g p ≤ g q := by
  intro p q hpq hq
  induction q with
  | zero => obtain rfl : p = 0 := by omega
            exact le_rfl
  | succ q ih =>
    rcases Nat.lt_or_ge p (q + 1) with h1 | h1
    · exact (ih (by omega) (by omega)).trans (h q (by omega))
    · obtain rfl : p = q + 1 := by omega
      exact le_rfl

theorem sr2sp_kidAt_congr {μ0 : ℕ → ℤ} {H : ℕ} {numR numJ w nP : ℕ} {c : Sr2Tup numR numJ w nP}
    {w' : ℕ} {hw : w' ≤ w} {sw : Bool} {μ μ' : ℕ → ℤ} {KB KEND : ℕ}
    (h : Sr2spKidAt μ0 H c hw sw μ KB KEND) (hag : ∀ a, KB ≤ a → a < KEND → μ' a = μ a) :
    Sr2spKidAt μ0 H c hw sw μ' KB KEND := by
  obtain ⟨csr, GA, OA, GB, OB, gA, gB, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9,
    p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20,
    hLV, gAm, gAl, gBm, gBl⟩ := h
  have hin : ∀ y, Sr2bInCell csr KB 0 0 y → μ' y = μ y := by
    intro y hy
    simp only [Sr2bInCell] at hy
    refine hag y ?_ ?_ <;> rcases hy with h | h | h | h | h | h | ⟨i, hi, j, hj, rfl⟩ <;> omega
  -- `gA`, `gB` grow
  have gAs : ∀ p < csr.eOff c.cR, gA p ≤ gA (p + 1) := by
    intro p hp
    obtain ⟨v, hv, h1, h2⟩ := sr2sp_cell_of_lt csr.heOff_zero hp
    obtain ⟨lst, -, -, hl, -⟩ := gAl ⟨v, hv⟩ p h1 h2
    omega
  have gBs : ∀ p < csr.lOff (c.cR * sr2spN2 c.cI c.cJ sw), gB p ≤ gB (p + 1) := by
    intro p hp
    obtain ⟨x, hx, h1, h2⟩ := sr2sp_cell_of_lt csr.hlOff_zero hp
    have hn : 0 < sr2spN2 c.cI c.cJ sw := Nat.pos_of_ne_zero fun h => by simp [h] at hx
    have hv : x / sr2spN2 c.cI c.cJ sw < c.cR := by rw [Nat.div_lt_iff_lt_mul hn]; exact hx
    have hj : x % sr2spN2 c.cI c.cJ sw < sr2spN2 c.cI c.cJ sw := Nat.mod_lt _ hn
    have hxe : x / sr2spN2 c.cI c.cJ sw * sr2spN2 c.cI c.cJ sw +
        x % sr2spN2 c.cI c.cJ sw = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    obtain ⟨lst, -, -, hl, -⟩ := gBl ⟨_, hv⟩ ⟨_, hj⟩ p (by simp only; rw [hxe]; exact h1)
      (by simp only; rw [hxe]; exact h2)
    omega
  have gAmono := sr2sp_mono_of_step gAs
  have gBmono := sr2sp_mono_of_step gBs
  have hLB : ∀ x < csr.lOff (c.cR * sr2spN2 c.cI c.cJ sw), μ' (csr.L_VAL + x) =
      μ (csr.L_VAL + x) := fun x hx => hag _ (by omega) (by omega)
  refine ⟨sr2bCsrAt csr hin, GA, OA, GB, OB, gA, gB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20,
    fun x hx => by rw [show (sr2bCsrAt csr hin).L_VAL = csr.L_VAL from rfl, hLB x hx]; exact hLV x hx,
    fun p hp => ?_, fun v p h1 h2 => ?_, fun p hp => ?_, fun v x p h1 h2 => ?_⟩
  · rw [hag _ (by omega) (by omega)]; exact e0
  · rw [hag _ (by omega) (by omega)]; exact e1
  · rw [hag _ (by omega) (by omega)]; exact e2
  · rw [hag _ (by omega) (by omega)]; exact e3
  · rw [hag _ (by omega) (by omega)]; exact e4
  · rw [hag _ (by omega) (by omega)]; exact e5
  · rw [hag _ (by omega) (by omega)]; exact e6
  · rw [hag _ (by omega) (by omega)]; exact e7
  · rw [hag _ (by omega) (by omega)]; exact e8
  · rw [hag _ (by omega) (by omega)]; exact e9
  · have : p ≤ csr.eOff c.cR := hp
    rw [hag _ (by omega) (by omega)]; exact gAm p hp
  · obtain ⟨lst, hnd, hmem, hlen, hval⟩ := gAl v p h1 h2
    have hp : p < csr.eOff c.cR :=
      lt_of_lt_of_le h2 (csr.eOff_mono_le (a := v.val + 1) v.isLt le_rfl)
    have hg := gAmono (p + 1) (csr.eOff c.cR) (by omega) le_rfl
    refine ⟨lst, hnd, hmem, hlen, fun t ht => ?_⟩
    rw [hag _ (by omega) (by omega)]; exact hval t ht
  · have : p ≤ csr.lOff (c.cR * sr2spN2 c.cI c.cJ sw) := hp
    rw [hag _ (by omega) (by omega)]; exact gBm p hp
  · obtain ⟨lst, hnd, hmem, hlen, hval⟩ := gBl v x p h1 h2
    have hcell : v.val * sr2spN2 c.cI c.cJ sw + x.val + 1 ≤ c.cR * sr2spN2 c.cI c.cJ sw := by
      have : (v.val + 1) * sr2spN2 c.cI c.cJ sw ≤ c.cR * sr2spN2 c.cI c.cJ sw :=
        Nat.mul_le_mul_right _ v.isLt
      rw [Nat.succ_mul] at this; have := x.isLt; omega
    have hp : p < csr.lOff (c.cR * sr2spN2 c.cI c.cJ sw) :=
      lt_of_lt_of_le h2 (csr.lOff_mono_le hcell le_rfl)
    have hg := gBmono (p + 1) (csr.lOff (c.cR * sr2spN2 c.cI c.cJ sw)) (by omega) le_rfl
    refine ⟨lst, hnd, fun b => ?_, hlen, fun t ht => ?_⟩
    · rw [show (sr2bCsrAt csr hin).L_VAL = csr.L_VAL from rfl, hLB p hp]; exact hmem b
    · rw [hag _ (by omega) (by omega)]; exact hval t ht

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
# Per-kid pipeline: definitions and helpers of the top (`ModSr2StepCorrPipeTopDefs`)

The clamped caps `sr2sptCaps`, the oriented totals, the batcher post in list form, and size
bounds (`log₂ n + 1 ≤ n`, `LT ≤ w + 4X + 2`, `2^{LT+1} ≤ 2^{w+1}(2X+2)^4`, #kid sols `≤ X²`).
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch.Modular.SharedRows

open Light

local macro "sr2sp_cost" : tactic => `(tactic| (simp only [Expr.cost, Cond.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega))

/-- The clamped caps `(S', nI', nJ', a', b')` of the pipeline. -/
def sr2sptCaps (N : ℕ) (s : Sr2Lists) (n1 n2 r1 r2 : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (2 ^ min (sr2soDy N s.R) ((Nat.log 2 (r1 + 1) + 1) + (Nat.log 2 (r2 + 1) + 1)),
    2 ^ min (sr2soDy N s.A - sr2soDy N s.X) (Nat.log 2 n1 + 1),
    2 ^ min (sr2soDy N s.B - sr2soDy N s.G) (Nat.log 2 n2 + 1),
    2 ^ min (sr2soDy N s.A) (Nat.log 2 (r1 + 1) + 1),
    2 ^ min (sr2soDy N s.B) (Nat.log 2 (r2 + 1) + 1))

/-- Oriented totals `r1, r2` (the kid's `E` side first). -/
def sr2sptR1 {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) (sw : Bool) : ℕ :=
  cond sw (sr2spLtot c) (sr2spEtot c)

def sr2sptR2 {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) (sw : Bool) : ℕ :=
  cond sw (sr2spEtot c) (sr2spLtot c)

/-- The batcher post in list form (all-true mask). -/
def sr2sptBatPost {cR n1 n2 w' : ℕ} (inst : SrListInst cR n1 n2 w') (OUT W0 : ℕ)
    (μ2 : ℕ → ℤ) : ℤ → (ℕ → ℤ) → Prop := fun r μ3 =>
  ∃ sols : List (SrSol cR n1 n2 w'), sols.Nodup ∧ (∀ s, s ∈ sols ↔ s ∈ srListSols inst) ∧
    r = (sols.length : ℤ) ∧ Seg μ3 OUT (sols.flatMap srSolWords) ∧
    ∀ a < W0, (a < OUT ∨ OUT + 5 * sols.length ≤ a) → μ3 a = μ2 a

theorem sr2spt_pow_log_le (n : ℕ) (hn : 1 ≤ n) : 2 ^ (Nat.log 2 n + 1) ≤ 2 * n := by
  have := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  rw [pow_succ]; omega

theorem sr2spt_log_le (n : ℕ) (hn : 1 ≤ n) : Nat.log 2 n + 1 ≤ n := by
  have h1 := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have h2 : Nat.log 2 n < 2 ^ (Nat.log 2 n) := Nat.lt_two_pow_self
  omega

theorem sr2spt_LT_le {w n1 n2 r1 r2 X : ℕ} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (h1X : n1 ≤ X)
    (h2X : n2 ≤ X) (r1X : r1 ≤ X) (r2X : r2 ≤ X) : sr2spLT w n1 n2 r1 r2 ≤ w + 4 * X + 2 := by
  unfold sr2spLT
  have := sr2spt_log_le n1 h1; have := sr2spt_log_le n2 h2
  have := sr2spt_log_le (r1 + 1) (by omega); have := sr2spt_log_le (r2 + 1) (by omega)
  omega

theorem sr2spt_LT_pow {w n1 n2 r1 r2 X : ℕ} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (h1X : n1 ≤ X)
    (h2X : n2 ≤ X) (r1X : r1 ≤ X) (r2X : r2 ≤ X) :
    2 ^ (sr2spLT w n1 n2 r1 r2 + 1) ≤ 2 ^ (w + 1) * (2 * X + 2) ^ 4 := by
  unfold sr2spLT
  have e : w + (Nat.log 2 n1 + 1) + (Nat.log 2 n2 + 1) + (Nat.log 2 (r1 + 1) + 1) +
      (Nat.log 2 (r2 + 1) + 1) + 1 = (w + 1) + (Nat.log 2 n1 + 1) + (Nat.log 2 n2 + 1) +
      (Nat.log 2 (r1 + 1) + 1) + (Nat.log 2 (r2 + 1) + 1) := by ring
  rw [e, pow_add, pow_add, pow_add, pow_add]
  have a1 := (sr2spt_pow_log_le n1 h1).trans (show 2 * n1 ≤ 2 * X + 2 by omega)
  have a2 := (sr2spt_pow_log_le n2 h2).trans (show 2 * n2 ≤ 2 * X + 2 by omega)
  have a3 := (sr2spt_pow_log_le (r1 + 1) (by omega)).trans (show 2 * (r1 + 1) ≤ 2 * X + 2 by omega)
  have a4 := (sr2spt_pow_log_le (r2 + 1) (by omega)).trans (show 2 * (r2 + 1) ≤ 2 * X + 2 by omega)
  calc 2 ^ (w + 1) * 2 ^ (Nat.log 2 n1 + 1) * 2 ^ (Nat.log 2 n2 + 1) *
        2 ^ (Nat.log 2 (r1 + 1) + 1) * 2 ^ (Nat.log 2 (r2 + 1) + 1)
      ≤ 2 ^ (w + 1) * (2 * X + 2) * (2 * X + 2) * (2 * X + 2) * (2 * X + 2) := by gcongr
    _ = 2 ^ (w + 1) * (2 * X + 2) ^ 4 := by ring

/-- The kid's solutions number at most `X²` (rows of the tuple in its region). -/
theorem sr2spt_sols_le {numR numJ w nP : ℕ} {c : Sr2Tup numR numJ w nP} {μ : ℕ → ℤ} {X : ℕ}
    (csr : SrListCsr c.ti μ)
    (hLV : ∀ x < csr.lOff (c.cR * c.cJ), 0 ≤ μ (csr.L_VAL + x) ∧ μ (csr.L_VAL + x) < 2 ^ w)
    (hE : csr.eOff c.cR ≤ X) (hL : csr.lOff (c.cR * c.cJ) ≤ X) {w' : ℕ} (hw : w' ≤ w)
    (sw : Bool) : (srListSols (sr2spInst c.ti hw sw)).card ≤ X * X := by
  have h1 := sr2sp_kidSols_le c.ti hw sw
  have h2 := sr2sp_red_le_rows c.ti hw
  have h3 := sr2sp_sum_mul_le Finset.univ (fun v => ∑ i, (c.ti.E v i).card)
    (fun v => ∑ j, (c.ti.L v j).card)
  rw [← sr2sp_tot_e csr, ← sr2sp_tot_l csr hLV] at h3
  have h4 : csr.eOff c.cR * csr.lOff (c.cR * c.cJ) ≤ X * X := Nat.mul_le_mul hE hL
  omega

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
# Per-kid pipeline: stage D inside the top (`ModSr2StepCorrPipeTopD`)

`sr2spt_D`: stage D (`sr2sp_stD_ends`) with the merge, batcher and back calls given as families
at the values the top computes. It supplies the memory bookkeeping: the merged instance moves
from the merge's memory to the batcher's and the back's (`sr2sp_kidAt_congr`), the power table
`2^0 … 2^{w'}` survives the batcher, and the records transfer to the caller's memory
(`sr2sc_recOK_congr_done`).
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- **Stage D of the top.** -/
theorem sr2spt_D {K : Sr2NodeSpec} {kk iM iB Km Tm Tb Tk : ℕ}
    {N w H TUP TEND OUT ESP W LT S' nI' nJ' a' b' Pc Qc : ℕ} {sw : Bool} {es' : List ℕ}
    {numR numJ nP : ℕ} {c : Sr2Tup numR numJ w nP} {μ μB loc : ℕ → ℤ}
    (hat : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) → Sr2TupAt μ'' H c)
    (hH : TUP ≤ H) (hH' : H + 16 ≤ TEND) (hTO : TEND ≤ OUT)
    (hOE : OUT + 4 * (TEND - TUP) ^ 3 ≤ ESP) (hk : es'.length = kk) (hEW : ESP + kk ≤ W)
    (hesp : ∀ q (hq : q < es'.length), μB (ESP + q) = (es'[q] : ℤ))
    (hagB : ∀ a < W, μB a = μ a) (hpowB : Sr2spPow μB (W + 7) LT) (hLTw : w ≤ LT)
    (hLT4 : LT ≤ w + 4 * (TEND - TUP) + 2)
    (hsols : (srListSols (sr2spInst c.ti (sr2soOrd_le K N es' w) sw)).card ≤
      (TEND - TUP) * (TEND - TUP))
    (h0 : loc 0 = (N : ℤ)) (h2 : loc 2 = (H : ℤ)) (h3 : loc 3 = (TUP : ℤ))
    (h4 : loc 4 = (TEND : ℤ)) (h5 : loc 5 = (OUT : ℤ)) (h6 : loc 6 = if sw then 1 else 0)
    (h7 : loc 7 = (ESP : ℤ)) (h12 : loc 12 = (w : ℤ)) (h13 : loc 13 = (c.cR : ℤ))
    (h14 : loc 14 = (sr2spN1 c.cI c.cJ sw : ℤ)) (h15 : loc 15 = (sr2spN2 c.cI c.cJ sw : ℤ))
    (h25 : loc 25 = ((W + 7 : ℕ) : ℤ))
    (h33 : loc 33 = (S' : ℤ)) (h34 : loc 34 = (nI' : ℤ)) (h35 : loc 35 = (nJ' : ℤ))
    (h36 : loc 36 = (a' : ℤ)) (h37 : loc 37 = (b' : ℤ)) (h38 : loc 38 = (Pc : ℤ))
    (h39 : loc 39 = (Qc : ℤ)) (h40 : loc 40 = (sr2soOrd K N es' w : ℤ))
    (h41 : loc 41 = ((2 ^ sr2soOrd K N es' w : ℕ) : ℤ))
    (h42 : loc 42 = ((W + 7 + LT + 1 : ℕ) : ℤ))
    (hd : d < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : (64 : ℤ) ≤ lim.word)
    (hspace : W + 2 * w + 4 * (TEND - TUP) +
      5 * (TEND - TUP) * (TEND - TUP) * (TEND - TUP) + Km + 20 ≤ lim.space)
    (hpw2 : ((2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word)
    (hMg : ∀ (μ' : ℕ → ℤ) (KB : ℕ), Sr2spTupIn μ' H TUP TEND c → Sr2spPow μ' (W + 7) w →
      W + 8 + w ≤ KB → KB ≤ W + 12 + w + 4 * (TEND - TUP) →
      Meets lim P iM (d + 1) [(H : ℤ), (w : ℤ), (sr2soOrd K N es' w : ℤ),
          (if sw then 1 else 0), ((W + 7 : ℕ) : ℤ), (KB : ℤ)] μ' Tm
        (fun res μ'' => ∃ KEND : ℕ, res = (KEND : ℤ) ∧ KB ≤ KEND ∧ KEND ≤ KB + Km ∧
          Sr2spKidAt μ' H c (sr2soOrd_le K N es' w) sw μ'' KB KEND ∧ ∀ a < KB, μ'' a = μ' a))
    (hBt : ∀ (μS : ℕ → ℤ) (KB KEND : ℕ) (μ2 : ℕ → ℤ), W + 8 + w ≤ KB →
      KB ≤ W + 12 + w + 4 * (TEND - TUP) →
      Sr2spKidAt μS H c (sr2soOrd_le K N es' w) sw μ2 KB KEND → μ2 KEND = 1 → KB ≤ KEND →
      KEND ≤ KB + Km →
      Meets lim P 2 (d + 1) (sr2spBatVals μ2 N c.cR (sr2spN1 c.cI c.cJ sw) (sr2spN2 c.cI c.cJ sw)
          (sr2soOrd K N es' w) KB KEND (sr2spPow2 KEND (TEND - TUP) + sr2soOrd K N es' w + 1)
          S' nI' nJ' a' b' Pc Qc es') μ2 Tb
        (sr2sptBatPost (sr2spInst c.ti (sr2soOrd_le K N es' w) sw) (KEND + 1)
          (sr2spPow2 KEND (TEND - TUP) + sr2soOrd K N es' w + 1) μ2))
    (hBk : ∀ (μ0 : ℕ → ℤ) (KB KEND : ℕ) (μ3 : ℕ → ℤ)
      (sols : List (SrSol c.cR (sr2spN1 c.cI c.cJ sw) (sr2spN2 c.cI c.cJ sw)
        (sr2soOrd K N es' w))),
      Sr2spTupIn μ0 H TUP TEND c → (∀ a, TUP ≤ a → a < TEND → μ3 a = μ0 a) →
      Sr2spKidAt μ0 H c (sr2soOrd_le K N es' w) sw μ3 KB KEND → sols.Nodup →
      (∀ s, s ∈ sols ↔ s ∈ srListSols (sr2spInst c.ti (sr2soOrd_le K N es' w) sw)) →
      Seg μ3 (KEND + 1) (sols.flatMap srSolWords) →
      Sr2spPow μ3 (sr2spPow2 KEND (TEND - TUP)) (sr2soOrd K N es' w) →
      W + 8 + w ≤ KB → KB ≤ W + 12 + w + 4 * (TEND - TUP) → KB ≤ KEND → KEND ≤ KB + Km →
      KEND + 1 + 5 * sols.length ≤ sr2spPow2 KEND (TEND - TUP) →
      Meets lim P iB (d + 1) [(H : ℤ), (sr2soOrd K N es' w : ℤ), (if sw then 1 else 0),
          (KB : ℤ), ((KEND + 1 : ℕ) : ℤ), (sols.length : ℤ), (sr2spPow2 KEND (TEND - TUP) : ℤ),
          (OUT : ℤ), ((sr2spPow2 KEND (TEND - TUP) + sr2soOrd K N es' w + 1 : ℕ) : ℤ)] μ3 Tk
        (fun res μ' => ∃ recs : List (ℕ × ℕ × ℕ × ℕ), recs.Nodup ∧
          (∀ r, r ∈ recs ↔ sr2scRecOK μ0 H c.cR c.cJ (sr2soOrd K N es' w) r) ∧
          res = (recs.length : ℤ) ∧ Seg μ' OUT (sr2scRecWords recs) ∧ ∀ a < OUT, μ' a = μ3 a)) :
    Ends lim P d (sr2spStD kk iM iB) ⟨loc, μB⟩
      (Tm + Tb + Tk + 20 * sr2soOrd K N es' w + 4 * kk + 300)
      (fun σ => sr2soRecsPost μ H c.cR c.cJ (sr2soOrd K N es' w) OUT (σ.loc 0) σ.mem) := by
  have hX16 : 16 ≤ TEND - TUP := by omega
  have hWs : W ≤ lim.space := by omega
  have hTw : (TEND : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : TEND ≤ lim.space)) hsw
  have hw'w := sr2soOrd_le K N es' w
  have hpw' : ((2 ^ (sr2soOrd K N es' w + 1) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hpw2
  have hTupB : Sr2spTupIn μB H TUP TEND c :=
    ⟨fun μ'' hag => hat μ'' (fun a h1 h2 => (hag a h1 h2).trans (hagB a (by omega))), hH, hH'⟩
  have hpowBw : Sr2spPow μB (W + 7) w := fun b hb => hpowB b (by omega)
  have hX3 : (TEND - TUP) * (TEND - TUP) ≤ (TEND - TUP) * (TEND - TUP) * (TEND - TUP) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have e5 : 5 * (TEND - TUP) * (TEND - TUP) * (TEND - TUP) =
      5 * ((TEND - TUP) * (TEND - TUP) * (TEND - TUP)) := by ring
  refine sr2sp_stD_ends (w' := sr2soOrd K N es' w) (KB := W + 7 + LT + 1) (POW := W + 7)
    (Rb := fun KEND μ1 μ2 r μ3 =>
      sr2sptBatPost (sr2spInst c.ti (sr2soOrd_le K N es' w) sw) (KEND + 1)
          (sr2spPow2 KEND (TEND - TUP) + sr2soOrd K N es' w + 1) μ2 r μ3 ∧
        Sr2spKidAt μB H c (sr2soOrd_le K N es' w) sw μ2 (W + 7 + LT + 1) KEND ∧
        Sr2spPow μ2 (sr2spPow2 KEND (TEND - TUP)) (sr2soOrd K N es' w) ∧
        ∀ a, a ≠ KEND → (a < sr2spPow2 KEND (TEND - TUP) ∨
          sr2spPow2 KEND (TEND - TUP) + sr2soOrd K N es' w + 1 ≤ a) → μ2 a = μ1 a)
    h0 h2 h3 h4 h5 h6 h7 h12 h13 h14 h15 h25 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42
    (by omega) hk hd hsw hTw hw64 hpw'
    (hMg μB _ hTupB hpowBw (by omega) (by omega)) ?_ ?_ ?_
  · rintro r μ1 ⟨KEND, hr, hKB, hKm, -, hbelow⟩
    refine ⟨KEND, hr, by unfold sr2spPow2; omega, by omega, by omega, hKB,
      fun q hq => by rw [hbelow _ (by omega), hesp q hq]⟩
  · rintro KEND μ1 ⟨KEND', hr, hKB, hKm, hkid, -⟩ μ2 hm2 hpow2 hag21
    have e : KEND' = KEND := by exact_mod_cast hr.symm
    subst e
    have hkid2 : Sr2spKidAt μB H c (sr2soOrd_le K N es' w) sw μ2 (W + 7 + LT + 1) KEND' :=
      sr2sp_kidAt_congr hkid (fun a h1 h2 => hag21 a (by omega)
        (Or.inl (by unfold sr2spPow2; omega)))
    exact (hBt μB _ KEND' μ2 (by omega) (by omega) hkid2 hm2 hKB hKm).mono le_rfl
      (fun r μ3 h => ⟨h, hkid2, hpow2, hag21⟩)
  · rintro KEND μ1 μ2 r μ3 ⟨KEND', hr', hKB, hKm, hkid, hbelow⟩
      ⟨⟨sols, hnd, hiff, hr, hseg, hkeep3⟩, hkid2, hpow2, hag21⟩
    have e : KEND' = KEND := by exact_mod_cast hr'.symm
    subst e
    have hlen : sols.length = (srListSols (sr2spInst c.ti (sr2soOrd_le K N es' w) sw)).card := by
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext s; simp [hiff]
    have hP2 : sr2spPow2 KEND' (TEND - TUP) = KEND' + 1 +
        5 * ((TEND - TUP) * (TEND - TUP) * (TEND - TUP)) := by unfold sr2spPow2; ring
    have hag3 : ∀ a, TUP ≤ a → a < TEND → μ3 a = μB a := fun a h1 h2 => by
      rw [hkeep3 a (by omega) (Or.inl (by omega)), hag21 a (by omega) (Or.inl (by omega)),
        hbelow a (by omega)]
    have hkid3 : Sr2spKidAt μB H c (sr2soOrd_le K N es' w) sw μ3 (W + 7 + LT + 1) KEND' :=
      sr2sp_kidAt_congr hkid2 (fun a h1 h2 => hkeep3 a (by omega) (Or.inl (by omega)))
    have hpow3 : Sr2spPow μ3 (sr2spPow2 KEND' (TEND - TUP)) (sr2soOrd K N es' w) :=
      fun b hb => by rw [hkeep3 _ (by omega) (Or.inr (by omega))]; exact hpow2 b hb
    refine ⟨sols.length, hr, ?_⟩
    refine (hBk μB _ KEND' μ3 sols hTupB hag3 hkid3 hnd hiff hseg hpow3 (by omega) (by omega)
      hKB hKm (by omega)).mono le_rfl ?_
    rintro res μ' ⟨recs, hnd', hiff', hres, hseg', hkeep'⟩
    refine ⟨recs, hnd', fun r => (hiff' r).trans (sr2sc_recOK_congr_done c μ μB H TUP TEND hat
      hH hH' (fun a h1 h2 => hagB a (by omega)) _ r), hres, hseg', fun a ha => ?_⟩
    rw [hkeep' a ha, hkeep3 a (by omega) (Or.inl (by omega)),
      hag21 a (by omega) (Or.inl (by omega)), hbelow a (by omega), hagB a (by omega)]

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
# Per-kid pipeline: one `Ends` for `sr2spTop` (`ModSr2StepCorrPipeTop`)

The early returns, then stages A–C through their continuations, then stage D
(`sr2spt_D`, `ModSr2StepCorrPipeTopD`).
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch.Modular.SharedRows

open Light

local macro "sr2sp_cost" : tactic => `(tactic| (simp only [Expr.cost, Cond.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega))

section
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The top procedure of the pipeline.** -/
theorem sr2sp_top_ends {K : Sr2NodeSpec} {kk iS iM iB Km Tsp Tm Tb Tk : ℕ}
    {N w H TUP TEND OUT ESP W : ℕ} {sw : Bool} {es' : List ℕ} {numR numJ nP : ℕ}
    {c : Sr2Tup numR numJ w nP} {μ : ℕ → ℤ}
    (hP1 : P[1]? = some akkLgLog2Body)
    (hat : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) → Sr2TupAt μ'' H c)
    (hH : TUP ≤ H) (hH' : H + 16 ≤ TEND) (hTO : TEND ≤ OUT)
    (hOE : OUT + 4 * (TEND - TUP) ^ 3 ≤ ESP)
    (hesp : ∀ q (hq : q < es'.length), μ (ESP + q) = (es'[q] : ℤ)) (hk : es'.length = kk)
    (hEW : ESP + kk ≤ W)
    (hd : d < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : (64 : ℤ) ≤ lim.word)
    (hspace : W + 2 * w + 4 * (TEND - TUP) +
      5 * (TEND - TUP) * (TEND - TUP) * (TEND - TUP) + Km + 20 ≤ lim.space)
    (hpw : ((2 ^ (w + 1) * (2 * (TEND - TUP) + 2) ^ 4 : ℕ) : ℤ) ≤ lim.word)
    (hDA : ((sr2soDy N (K.st (es'.map (srExchRate N))).A : ℕ) : ℤ) ≤ lim.word)
    (hDB : ((sr2soDy N (K.st (es'.map (srExchRate N))).B : ℕ) : ℤ) ≤ lim.word)
    (hSp : Meets lim P iS (d + 1) ([(N : ℤ), (W : ℤ)] ++ es'.map (fun e : ℕ => (e : ℤ))) μ Tsp
      (fun _ μ' => Seg μ' W (sr2stSpecExps K N es') ∧ ∀ a < W, μ' a = μ a))
    (hMg : ∀ (μ' : ℕ → ℤ) (KB : ℕ), Sr2spTupIn μ' H TUP TEND c → Sr2spPow μ' (W + 7) w →
      W + 8 + w ≤ KB → KB ≤ W + 12 + w + 4 * (TEND - TUP) →
      Meets lim P iM (d + 1) [(H : ℤ), (w : ℤ), (sr2soOrd K N es' w : ℤ),
          (if sw then 1 else 0), ((W + 7 : ℕ) : ℤ), (KB : ℤ)] μ' Tm
        (fun res μ'' => ∃ KEND : ℕ, res = (KEND : ℤ) ∧ KB ≤ KEND ∧ KEND ≤ KB + Km ∧
          Sr2spKidAt μ' H c (sr2soOrd_le K N es' w) sw μ'' KB KEND ∧ ∀ a < KB, μ'' a = μ' a))
    (hBt : ∀ (μS : ℕ → ℤ) (KB KEND : ℕ) (μ2 : ℕ → ℤ), W + 8 + w ≤ KB →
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
          (sr2spPow2 KEND (TEND - TUP) + sr2soOrd K N es' w + 1) μ2))
    (hBk : ∀ (μ0 : ℕ → ℤ) (KB KEND : ℕ) (μ3 : ℕ → ℤ)
      (sols : List (SrSol c.cR (sr2spN1 c.cI c.cJ sw) (sr2spN2 c.cI c.cJ sw)
        (sr2soOrd K N es' w))),
      Sr2spTupIn μ0 H TUP TEND c → (∀ a, TUP ≤ a → a < TEND → μ3 a = μ0 a) →
      Sr2spKidAt μ0 H c (sr2soOrd_le K N es' w) sw μ3 KB KEND → sols.Nodup →
      (∀ s, s ∈ sols ↔ s ∈ srListSols (sr2spInst c.ti (sr2soOrd_le K N es' w) sw)) →
      Seg μ3 (KEND + 1) (sols.flatMap srSolWords) →
      Sr2spPow μ3 (sr2spPow2 KEND (TEND - TUP)) (sr2soOrd K N es' w) →
      W + 8 + w ≤ KB → KB ≤ W + 12 + w + 4 * (TEND - TUP) → KB ≤ KEND → KEND ≤ KB + Km →
      KEND + 1 + 5 * sols.length ≤ sr2spPow2 KEND (TEND - TUP) →
      Meets lim P iB (d + 1) [(H : ℤ), (sr2soOrd K N es' w : ℤ), (if sw then 1 else 0),
          (KB : ℤ), ((KEND + 1 : ℕ) : ℤ), (sols.length : ℤ), (sr2spPow2 KEND (TEND - TUP) : ℤ),
          (OUT : ℤ), ((sr2spPow2 KEND (TEND - TUP) + sr2soOrd K N es' w + 1 : ℕ) : ℤ)] μ3 Tk
        (fun res μ' => ∃ recs : List (ℕ × ℕ × ℕ × ℕ), recs.Nodup ∧
          (∀ r, r ∈ recs ↔ sr2scRecOK μ0 H c.cR c.cJ (sr2soOrd K N es' w) r) ∧
          res = (recs.length : ℤ) ∧ Seg μ' OUT (sr2scRecWords recs) ∧ ∀ a < OUT, μ' a = μ3 a)) :
    Ends lim P d (sr2spTop kk iS iM iB)
      ⟨frame [(N : ℤ), ((2 ^ w : ℕ) : ℤ), (H : ℤ), (TUP : ℤ), (TEND : ℤ), (OUT : ℤ),
        (if sw then 1 else 0), (ESP : ℤ), (W : ℤ)], μ⟩
      (Tsp + Tm + Tb + Tk + 8 * kk + 80 * w + 60 * (c.cI + c.cJ + sr2spEtot c + sr2spLtot c) +
        2000)
      (fun σ => sr2soRecsPost μ H c.cR c.cJ (sr2soOrd K N es' w) OUT (σ.loc 0) σ.mem) := by
  obtain ⟨csr, m1, m2, m3, m4, m5, m6, m7, m8, m9, rE, rL, rI, rV, rT⟩ :=
    sr2sp_tup_region hat hH hH'
  obtain ⟨s1, s2, s3, s4, s5⟩ := sr2sp_tup_sizes csr rE rL rI rV rT
  have hcI := sr2sp_cI_pos csr
  set X := TEND - TUP with hX
  have hX16 : 16 ≤ X := by omega
  have hLV : ∀ x < csr.lOff (c.cR * c.cJ), 0 ≤ μ (csr.L_VAL + x) ∧ μ (csr.L_VAL + x) < 2 ^ w :=
    fun x hx => ⟨(rV x hx).2.2.1, (rV x hx).2.2.2⟩
  have hEt : csr.eOff c.cR = sr2spEtot c := sr2sp_tot_e csr
  have hLt : csr.lOff (c.cR * c.cJ) = sr2spLtot c := sr2sp_tot_l csr hLV
  have mE : μ (csr.E_OFF + c.cR) = (sr2spEtot c : ℤ) := by rw [csr.heOff_mem _ le_rfl, hEt]
  have mL : μ (csr.L_OFF + c.cR * c.cJ) = (sr2spLtot c : ℤ) := by
    rw [csr.hlOff_mem _ le_rfl, hLt]
  have hEX : sr2spEtot c ≤ X := hEt ▸ s3
  have hLX : sr2spLtot c ≤ X := hLt ▸ s4
  have hEO := rE c.cR le_rfl
  have hLO := rL (c.cR * c.cJ) le_rfl
  have hWs : W ≤ lim.space := by omega
  have hWw : (W : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hWs) hsw
  have hX4 : (2 * X + 2) ^ 4 ≥ 2 * X + 2 := by
    have : 1 ≤ (2 * X + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc 2 * X + 2 = (2 * X + 2) * 1 := by ring
      _ ≤ (2 * X + 2) * (2 * X + 2) ^ 3 := Nat.mul_le_mul_left _ this
      _ = (2 * X + 2) ^ 4 := by ring
  have hw2 : 2 * 2 ^ w + 2 ≤ 2 ^ (w + 1) * (2 * X + 2) ^ 4 := by
    rw [pow_succ]; nlinarith [Nat.one_le_two_pow (n := w)]
  have hwX : (2 * X + 2) ^ 4 ≤ 2 ^ (w + 1) * (2 * X + 2) ^ 4 :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hwX' : 2 ^ (w + 1) ≤ 2 ^ (w + 1) * (2 * X + 2) ^ 4 :=
    Nat.le_mul_of_pos_right _ (pow_pos (by omega) 4)
  have hpwi : (2 * X + 2 : ℤ) ^ 4 ≤ lim.word := by
    have : (((2 * X + 2) ^ 4 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hwX) hpw
    push_cast at this; exact this
  set F := frame [(N : ℤ), ((2 ^ w : ℕ) : ℤ), (H : ℤ), (TUP : ℤ), (TEND : ℤ), (OUT : ℤ),
    (if sw then 1 else 0), (ESP : ℤ), (W : ℤ)] with hF
  have f0 : F 0 = N := rfl
  have f1 : F 1 = ((2 ^ w : ℕ) : ℤ) := rfl
  have f2 : F 2 = H := rfl
  have f3 : F 3 = TUP := rfl
  have f4 : F 4 = TEND := rfl
  have f5 : F 5 = OUT := rfl
  have f6 : F 6 = if sw then 1 else 0 := rfl
  have f7 : F 7 = ESP := rfl
  have f8 : F 8 = W := rfl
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
  have l0 : ∀ j, j ≠ 9 → j ≠ 10 → L0 j = F j := fun j a b => by simp [hL0, a, b]
  have l9 : L0 9 = c.cI := by simp [hL0]
  have l10 : L0 10 = c.cJ := by simp [hL0]
  have h1w : (1 : ℤ) ≤ lim.word := by omega
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) ⟨trivial, by simp [Expr.Safe]; omega⟩
    (by sr2sp_cost)
  · exfalso; simp [Cond.Holds, Expr.val, l9] at hc; omega
  have hcJ' : ¬ ((c.cJ : ℤ) < 1) → 1 ≤ c.cJ := fun h => by omega
  refine Ends.iteLast (fun hc' => ?_) (fun hc' => ?_) ⟨trivial, by simp [Expr.Safe]; omega⟩
    (by sr2sp_cost)
  · have hcJ0 : c.cJ = 0 := by simp [Cond.Holds, Expr.val, l10] at hc'; omega
    refine Ends.setLast ?_ (by simp [Expr.Safe]; omega) (by sr2sp_cost)
    simpa [Expr.val] using sr2sp_early_post hcJ0 μ H (sr2soOrd K N es' w) OUT
  have hcJ : 1 ≤ c.cJ := by simp [Cond.Holds, Expr.val, l10] at hc'; omega
  -- sizes of the main branch
  have hIJ1 : c.cI ≤ X := le_trans (Nat.le_mul_of_pos_right _ (by omega)) s5
  have hIJ2 : c.cJ ≤ X := le_trans (Nat.le_mul_of_pos_left _ (by omega)) s5
  have hn1 : 1 ≤ sr2spN1 c.cI c.cJ sw := by cases sw <;> simp [sr2spN1] <;> omega
  have hn2 : 1 ≤ sr2spN2 c.cI c.cJ sw := by cases sw <;> simp [sr2spN2] <;> omega
  have hn1X : sr2spN1 c.cI c.cJ sw ≤ X := by cases sw <;> simp [sr2spN1] <;> omega
  have hn2X : sr2spN2 c.cI c.cJ sw ≤ X := by cases sw <;> simp [sr2spN2] <;> omega
  have hr1X : sr2sptR1 c sw ≤ X := by cases sw <;> simp [sr2sptR1] <;> omega
  have hr2X : sr2sptR2 c sw ≤ X := by cases sw <;> simp [sr2sptR2] <;> omega
  have hnn : sr2spN1 c.cI c.cJ sw + sr2spN2 c.cI c.cJ sw = c.cI + c.cJ := by
    cases sw <;> simp [sr2spN1, sr2spN2] <;> omega
  have hrr : sr2sptR1 c sw + sr2sptR2 c sw = sr2spEtot c + sr2spLtot c := by
    cases sw <;> simp [sr2sptR1, sr2sptR2] <;> omega
  have hLT4 := sr2spt_LT_le (w := w) hn1 hn2 hn1X hn2X hr1X hr2X
  have hLTs : sr2spLT w (sr2spN1 c.cI c.cJ sw) (sr2spN2 c.cI c.cJ sw) (sr2sptR1 c sw)
      (sr2sptR2 c sw) ≤ w + sr2spN1 c.cI c.cJ sw + sr2spN2 c.cI c.cJ sw + sr2sptR1 c sw +
        sr2sptR2 c sw + 2 := by
    unfold sr2spLT
    have := sr2spt_log_le _ hn1; have := sr2spt_log_le _ hn2
    have := sr2spt_log_le (sr2sptR1 c sw + 1) (by omega)
    have := sr2spt_log_le (sr2sptR2 c sw + 1) (by omega)
    omega
  have hLTw : w + 4 ≤ sr2spLT w (sr2spN1 c.cI c.cJ sw) (sr2spN2 c.cI c.cJ sw) (sr2sptR1 c sw)
      (sr2sptR2 c sw) := by unfold sr2spLT; omega
  have hLTp : ((2 ^ (sr2spLT w (sr2spN1 c.cI c.cJ sw) (sr2spN2 c.cI c.cJ sw) (sr2sptR1 c sw)
      (sr2sptR2 c sw) + 1) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (Nat.cast_le.mpr (sr2spt_LT_pow (w := w) hn1 hn2 hn1X hn2X hr1X hr2X)) hpw
  have hLTl : sr2spLT w (sr2spN1 c.cI c.cJ sw) (sr2spN2 c.cI c.cJ sw) (sr2sptR1 c sw)
      (sr2sptR2 c sw) + 1 < 2 ^ (sr2spLT w (sr2spN1 c.cI c.cJ sw) (sr2spN2 c.cI c.cJ sw)
        (sr2sptR1 c sw) (sr2sptR2 c sw) + 1) := Nat.lt_two_pow_self
  have hXw : ∀ x : ℕ, x ≤ (2 * X + 2) ^ 4 → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (show (x : ℤ) ≤ (((2 * X + 2) ^ 4 : ℕ) : ℤ) by exact_mod_cast hx)
      (by push_cast; exact hpwi)
  have hX4' : 4 * X + 4 ≤ (2 * X + 2) ^ 4 := by
    have : 2 ≤ (2 * X + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ 2 * X + 2) 3)
    calc 4 * X + 4 = (2 * X + 2) * 2 := by ring
      _ ≤ (2 * X + 2) * (2 * X + 2) ^ 3 := Nat.mul_le_mul_left _ this
      _ = (2 * X + 2) ^ 4 := by ring
  have hXX : (X + 1) * (2 * X) ≤ (2 * X + 2) ^ 4 := by
    calc (X + 1) * (2 * X) ≤ (2 * X + 2) * (2 * X + 2) := by nlinarith
      _ ≤ (2 * X + 2) ^ 4 := by
        have : 1 ≤ (2 * X + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
        nlinarith
  have hc1 := hXw _ (le_trans (Nat.mul_le_mul (show sr2spN1 c.cI c.cJ sw + 1 ≤ X + 1 by omega)
    (show 2 * sr2spN1 c.cI c.cJ sw ≤ 2 * X by omega)) hXX)
  have hc2 := hXw _ (le_trans (Nat.mul_le_mul (show sr2spN2 c.cI c.cJ sw + 1 ≤ X + 1 by omega)
    (show 2 * sr2spN2 c.cI c.cJ sw ≤ 2 * X by omega)) hXX)
  have hpw2 : ((2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hwX') hpw
  have hw'w : sr2soOrd K N es' w ≤ w := sr2soOrd_le K N es' w
  have hsols := sr2spt_sols_le csr hLV s3 s4 (sr2soOrd_le K N es' w) sw
  refine (sr2sp_stA_ends
    (T := Tm + Tb + Tk + 20 * sr2soOrd K N es' w + 4 * kk + 300 +
      12 * sr2spN1 c.cI c.cJ sw + 12 * sr2spN2 c.cI c.cJ sw + 400 +
      40 * sr2spLT w (sr2spN1 c.cI c.cJ sw) (sr2spN2 c.cI c.cJ sw) (sr2sptR1 c sw)
        (sr2sptR2 c sw) + 300)
    (cI := c.cI) (cJ := c.cJ) (cR := c.cR) (EO := csr.E_OFF)
    (LO := csr.L_OFF) (Et := sr2spEtot c) (Lt := sr2spLtot c) (exps := sr2stSpecExps K N es')
    (sw := sw) hP1 hd (by rw [l0 0 (by omega) (by omega), f0])
    (by rw [l0 1 (by omega) (by omega), f1]) (by rw [l0 2 (by omega) (by omega), f2])
    (by rw [l0 6 (by omega) (by omega), f6]) (by rw [l0 7 (by omega) (by omega), f7])
    (by rw [l0 8 (by omega) (by omega), f8]) l9 l10 hk hesp hEW hWs hsw
    (le_trans (by exact_mod_cast hw2) hpw) (by omega) (by omega) (by omega) m1 m5 m8 mE mL hSp
    (fun μA hseg hkeep LA hlA a12 a13 a14 a15 a16 a17 a18 a19 => ?_)).mono
    (by simp only [Expr.cost, Cond.cost]; omega) (fun _ h => h)
  have eA : ∀ j, j < 9 → LA j = F j := fun j hj => by
    rw [hlA j (Or.inl (by omega)), l0 j (by omega) (by omega)]
  have a18' : LA 18 = (sr2sptR1 c sw : ℤ) := by rw [a18]; cases sw <;> rfl
  have a19' : LA 19 = (sr2sptR2 c sw : ℤ) := by rw [a19]; cases sw <;> rfl
  refine sr2sp_stB_ends hP1 hd (by rw [eA 8 (by omega), f8]) a12 a14 a15 a18' a19' hn1 hn2
    (by omega) hsw hLTp (hXw _ (by omega)) (hXw _ (by omega)) (hXw _ (by omega))
    (hXw _ (by omega)) (fun μB hpowB hkeepB LB hlB b20 b21 b22 b23 b24 b25 => ?_)
  have hagB : ∀ a < W, μB a = μ a := fun a ha => by
    rw [hkeepB a (Or.inl (by omega)), hkeep a ha]
  have eB : ∀ j, j < 20 → LB j = LA j := fun j hj => hlB j (Or.inl hj)
  have hS : ∀ q (hq : q < (sr2stSpecExps K N es').length),
      μB (W + q) = (sr2stSpecExps K N es')[q] := fun q hq => by
    rw [hkeepB _ (Or.inl (by simp [sr2stSpecExps] at hq; omega))]; exact hseg q hq
  have r0 := hS 0 (by simp [sr2stSpecExps])
  have r1 := hS 1 (by simp [sr2stSpecExps])
  have r2 := hS 2 (by simp [sr2stSpecExps])
  have r3 := hS 3 (by simp [sr2stSpecExps])
  have r4 := hS 4 (by simp [sr2stSpecExps])
  have r5 := hS 5 (by simp [sr2stSpecExps])
  simp only [sr2stSpecExps, List.map_cons, List.map_nil, List.getElem_cons_zero,
    List.getElem_cons_succ, Nat.add_zero] at r0 r1 r2 r3 r4 r5
  refine sr2sp_stC_ends (POW := W + 7) (W := W) (w := w)
    (LT := sr2spLT w (sr2spN1 c.cI c.cJ sw) (sr2spN2 c.cI c.cJ sw) (sr2sptR1 c sw)
      (sr2sptR2 c sw)) (by rw [eB 8 (by omega), eA 8 (by omega), f8])
    (by rw [eB 12 (by omega), a12]) (by rw [eB 14 (by omega), a14])
    (by rw [eB 15 (by omega), a15]) b20 b21 b22 b23 b24 b25 rfl r0 r1 r2 r3 r4 r5 hpowB
    (by omega) (by have := hLT4; omega) hsw hDA hDB hn1 hn2 (sr2spt_pow_log_le _ hn1)
    (sr2spt_pow_log_le _ hn2) hc1 hc2
    (le_trans (Nat.cast_le.mpr (show w + 4 ≤ 2 ^ (sr2spLT w (sr2spN1 c.cI c.cJ sw)
      (sr2spN2 c.cI c.cJ sw) (sr2sptR1 c sw) (sr2sptR2 c sw) + 1) by omega)) hLTp) (fun LC hlC c28 c29 c30 c31 c32 c33
      c34 c35 c36 c37 c38 c39 c40 c41 c42 => ?_)
  have eC : ∀ j, j < 20 → LC j = LA j := fun j hj => by rw [hlC j (Or.inl (by omega)), eB j hj]
  exact sr2spt_D (Km := Km) hat hH hH' hTO hOE hk hEW
    (fun q hq => by rw [hagB _ (by omega), hesp q hq]) hagB hpowB (by omega) (by omega) hsols
    (by rw [eC 0 (by omega), eA 0 (by omega), f0]) (by rw [eC 2 (by omega), eA 2 (by omega), f2])
    (by rw [eC 3 (by omega), eA 3 (by omega), f3]) (by rw [eC 4 (by omega), eA 4 (by omega), f4])
    (by rw [eC 5 (by omega), eA 5 (by omega), f5]) (by rw [eC 6 (by omega), eA 6 (by omega), f6])
    (by rw [eC 7 (by omega), eA 7 (by omega), f7]) (by rw [eC 12 (by omega), a12])
    (by rw [eC 13 (by omega), a13]) (by rw [eC 14 (by omega), a14])
    (by rw [eC 15 (by omega), a15]) (by rw [hlC 25 (Or.inl (by omega)), b25])
    c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 hd hsw hw64 hspace hpw2 hMg hBt hBk
end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Per-kid pipeline: linking (`ModSr2StepCorrPipeLink`)

The pipeline program: the ten front procedures (`sr2spFront`), then behind them (`sr2cdLink`) the
spec program, the merge, the back program and the kid program. Entries are shifted by
`sr2spOff`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The four programs behind the front: spec, merge, back, kid. -/
def sr2spPs (Psp Pm Pb Pk : Program) : ℕ → Program
  | 0 => Psp
  | 1 => Pm
  | 2 => Pb
  | _ => Pk

/-- Offset of program `j` behind the front. -/
def sr2spOff (Psp Pm Pb Pk : Program) (j : ℕ) : ℕ :=
  10 + ∑ t ∈ Finset.range j, (sr2spPs Psp Pm Pb Pk t).length

/-- **The pipeline program** (entries `is, im, ib, ik` inside the four programs). -/
def sr2spProg (kk is im ib ik : ℕ) (Psp Pm Pb Pk : Program) : Program :=
  sr2cdLink (sr2spFront kk (is + sr2spOff Psp Pm Pb Pk 0) (im + sr2spOff Psp Pm Pb Pk 1)
    (ib + sr2spOff Psp Pm Pb Pk 2) (ik + sr2spOff Psp Pm Pb Pk 3)) (sr2spPs Psp Pm Pb Pk) 4

section
variable {kk is im ib ik : ℕ} {Psp Pm Pb Pk : Program}

theorem sr2sp_front_len (kk iS iM iB iK : ℕ) : (sr2spFront kk iS iM iB iK).length = 10 := rfl

theorem sr2sp_prog_front :
    sr2spFront kk (is + sr2spOff Psp Pm Pb Pk 0) (im + sr2spOff Psp Pm Pb Pk 1)
      (ib + sr2spOff Psp Pm Pb Pk 2) (ik + sr2spOff Psp Pm Pb Pk 3) <+:
      sr2spProg kk is im ib ik Psp Pm Pb Pk :=
  sr2cdLink_prefix _ _ (Nat.zero_le 4)

theorem sr2sp_prog_get0 (R : Program) :
    (sr2spProg kk is im ib ik Psp Pm Pb Pk ++ R)[0]? =
      some (sr2spTop kk (is + sr2spOff Psp Pm Pb Pk 0) (im + sr2spOff Psp Pm Pb Pk 1)
        (ib + sr2spOff Psp Pm Pb Pk 2)) := by
  obtain ⟨t, ht⟩ := (sr2sp_prog_front (kk := kk) (is := is) (im := im) (ib := ib) (ik := ik)
    (Psp := Psp) (Pm := Pm) (Pb := Pb) (Pk := Pk))
  rw [← ht, List.append_assoc]; rfl

theorem sr2sp_prog_get1 (R : Program) :
    (sr2spProg kk is im ib ik Psp Pm Pb Pk ++ R)[1]? = some akkLgLog2Body := by
  obtain ⟨t, ht⟩ := (sr2sp_prog_front (kk := kk) (is := is) (im := im) (ib := ib) (ik := ik)
    (Psp := Psp) (Pm := Pm) (Pb := Pb) (Pk := Pk))
  rw [← ht, List.append_assoc]; rfl

theorem sr2sp_prog_bat (R : Program) :
    Sr2bProgOK (sr2spProg kk is im ib ik Psp Pm Pb Pk ++ R)
      (sr2spIx (ik + sr2spOff Psp Pm Pb Pk 3)) kk := by
  obtain ⟨t, ht⟩ := (sr2sp_prog_front (kk := kk) (is := is) (im := im) (ib := ib) (ik := ik)
    (Psp := Psp) (Pm := Pm) (Pb := Pb) (Pk := Pk))
  rw [← ht, List.append_assoc]
  exact sr2sp_front_progOK _ _ _ _ _ _

/-- **A call into program `j` behind the front.** -/
theorem sr2sp_link_meets (j : ℕ) (hj : j < 4) {lim : Limits} {p d T : ℕ} {vals : List ℤ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (h : Meets lim (sr2spPs Psp Pm Pb Pk j ++ []) p d vals μ T post) (R : Program) :
    Meets lim (sr2spProg kk is im ib ik Psp Pm Pb Pk ++ R) (p + sr2spOff Psp Pm Pb Pk j) d vals μ
      T post := by
  have hb := sr2cd_meets_behind
    (Q := sr2cdLink (sr2spFront kk (is + sr2spOff Psp Pm Pb Pk 0) (im + sr2spOff Psp Pm Pb Pk 1)
      (ib + sr2spOff Psp Pm Pb Pk 2) (ik + sr2spOff Psp Pm Pb Pk 3)) (sr2spPs Psp Pm Pb Pk) j) h
  rw [sr2cdLink_length, sr2sp_front_len] at hb
  have hpre := sr2cdLink_prefix (sr2spFront kk (is + sr2spOff Psp Pm Pb Pk 0)
    (im + sr2spOff Psp Pm Pb Pk 1) (ib + sr2spOff Psp Pm Pb Pk 2) (ik + sr2spOff Psp Pm Pb Pk 3))
    (sr2spPs Psp Pm Pb Pk) (show j + 1 ≤ 4 by omega)
  exact sr2cd_meets_prefix hpre (by simpa [sr2cdLink, sr2spOff] using hb) R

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
# Per-kid pipeline: the need (`ModSr2StepCorrPipeNeed`)

Args `[N, M, X]` (`M = 2^w`, `X = TEND − TUP`). One bound `B` (`sr2spnB`) covers the spec need at
`[N]`, the merge and back needs at `[M, X]`, the kid need (`polyBound sk kk` at
`[N, (2X+2)², 2X+2, 2X+2, M]`, which bounds the kid need at the clamped caps), the tables and the
batcher workspace (`1000 (M+1)(2X+2)^4`), the forwarded parameters `Bs (N+1)` and `N`. The need is
`B` words, `B` cells and depth `B + 3` (the kid runs two levels below the top).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The one bound of the pipeline need. -/
def sr2spnB (needS needm needb : List ℕ → Need) (sk kk Bs N M X : ℕ) : ℕ :=
  (needS [N]).word + (needS [N]).cells + (needS [N]).depth +
    (needm [M, X]).word + (needm [M, X]).cells + (needm [M, X]).depth +
    (needb [M, X]).word + (needb [M, X]).cells + (needb [M, X]).depth +
    polyBound sk kk [N, (2 * X + 2) ^ 2, 2 * X + 2, 2 * X + 2, M] +
    1000 * (M + 1) * (2 * X + 2) ^ 4 + Bs * (N + 1) + N + 100

/-- **The need of the pipeline.** -/
def sr2spNeed (needS needm needb : List ℕ → Need) (sk kk Bs : ℕ) (ps : List ℕ) : Need :=
  let B := sr2spnB needS needm needb sk kk Bs (ps.getD 0 0) (ps.getD 1 0) (ps.getD 2 0)
  { word := B, cells := B, depth := B + 3 }

theorem sr2spn_getD3_le (ps : List ℕ) :
    (ps.getD 0 0 + 1) * (ps.getD 1 0 + 1) * (ps.getD 2 0 + 1) ≤ (ps.map (· + 1)).prod := by
  match ps with
  | [] => simp
  | [a] => simp
  | [a, b] => simp
  | a :: b :: c :: t =>
    have h1 : 1 ≤ (t.map (· + 1)).prod := by
      have := Light.one_le_polyBound 0 1 t; simpa [polyBound] using this
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.prod_cons]
    calc (a + 1) * (b + 1) * (c + 1) = (a + 1) * ((b + 1) * ((c + 1) * 1)) := by ring
      _ ≤ (a + 1) * ((b + 1) * ((c + 1) * (t.map (· + 1)).prod)) := by gcongr

theorem sr2spNeed_poly {needS needm needb : List ℕ → Need} (hS : PolyNeedN needS)
    (hm : PolyNeedN needm) (hb : PolyNeedN needb) (sk kk Bs : ℕ) :
    PolyNeedN (sr2spNeed needS needm needb sk kk Bs) := by
  obtain ⟨s1, k1, h1⟩ := hS
  obtain ⟨s2, k2, h2⟩ := hm
  obtain ⟨s3, k3, h3⟩ := hb
  set K := k1 + k2 + k3 + 4 * kk + 5 with hK
  set Ct := 3 * 2 ^ s1 + 3 * 2 ^ s2 + 3 * 2 ^ s3 + 2 ^ sk * 45 ^ kk + 16000 + Bs + 210 with hCt
  refine ⟨Ct, K, fun ps => ?_⟩
  set P := (ps.map (· + 1)).prod with hP
  set N := ps.getD 0 0 with hN
  set M := ps.getD 1 0 with hM
  set X := ps.getD 2 0 with hX
  have hP1 : 1 ≤ P := by have := Light.one_le_polyBound 0 1 ps; simpa [polyBound] using this
  have hg3 : (N + 1) * (M + 1) * (X + 1) ≤ P := sr2spn_getD3_le ps
  have hNP : N + 1 ≤ P := le_trans (by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))) hg3
  have hMXP : (M + 1) * (X + 1) ≤ P := le_trans (by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)) hg3
  have hXP : X + 1 ≤ P := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hMXP
  have hPK : ∀ a, a ≤ K → P ^ a ≤ P ^ K := fun a ha => Nat.pow_le_pow_right hP1 ha
  have hpb : polyBound Ct K ps = 2 ^ Ct * P ^ K := rfl
  have hCt2 : Ct ≤ 2 ^ Ct := (Nat.lt_two_pow_self).le
  have hone : 1 ≤ P ^ K := Nat.one_le_pow _ _ hP1
  -- the spec
  have eS : (needS [N]).word + (needS [N]).cells + (needS [N]).depth ≤ 3 * 2 ^ s1 * P ^ K := by
    obtain ⟨b1, b2, b3⟩ := h1 [N]
    have : polyBound s1 k1 [N] ≤ 2 ^ s1 * P ^ K := by
      simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hNP _).trans (hPK _ (by omega)))
    nlinarith
  have eM : (needm [M, X]).word + (needm [M, X]).cells + (needm [M, X]).depth ≤
      3 * 2 ^ s2 * P ^ K := by
    obtain ⟨b1, b2, b3⟩ := h2 [M, X]
    have : polyBound s2 k2 [M, X] ≤ 2 ^ s2 * P ^ K := by
      simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hMXP _).trans (hPK _ (by omega)))
    nlinarith
  have eB : (needb [M, X]).word + (needb [M, X]).cells + (needb [M, X]).depth ≤
      3 * 2 ^ s3 * P ^ K := by
    obtain ⟨b1, b2, b3⟩ := h3 [M, X]
    have : polyBound s3 k3 [M, X] ≤ 2 ^ s3 * P ^ K := by
      simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hMXP _).trans (hPK _ (by omega)))
    nlinarith
  -- the kid
  have eK : polyBound sk kk [N, (2 * X + 2) ^ 2, 2 * X + 2, 2 * X + 2, M] ≤
      2 ^ sk * 45 ^ kk * P ^ K := by
    have hprod : (N + 1) * (((2 * X + 2) ^ 2 + 1) * ((2 * X + 2 + 1) * ((2 * X + 2 + 1) *
        (M + 1)))) ≤ 45 * P ^ 4 := by
      have hx1 : (2 * X + 2) ^ 2 + 1 ≤ 5 * (X + 1) ^ 2 := by
        have : 1 ≤ (X + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
        have e : (2 * X + 2) ^ 2 = 4 * (X + 1) ^ 2 := by ring
        omega
      have hx2 : 2 * X + 2 + 1 ≤ 3 * (X + 1) := by omega
      calc (N + 1) * (((2 * X + 2) ^ 2 + 1) * ((2 * X + 2 + 1) * ((2 * X + 2 + 1) * (M + 1))))
          ≤ (N + 1) * ((5 * (X + 1) ^ 2) * ((3 * (X + 1)) * ((3 * (X + 1)) * (M + 1)))) := by
            gcongr
        _ = 45 * (((N + 1) * (M + 1) * (X + 1)) * (X + 1) * (X + 1) * (X + 1)) := by ring
        _ ≤ 45 * (P * P * P * P) := by gcongr
        _ = 45 * P ^ 4 := by ring
    simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    calc 2 ^ sk * ((N + 1) * (((2 * X + 2) ^ 2 + 1) * ((2 * X + 2 + 1) * ((2 * X + 2 + 1) *
          (M + 1))))) ^ kk
        ≤ 2 ^ sk * (45 * P ^ 4) ^ kk := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod _)
      _ = 2 ^ sk * 45 ^ kk * P ^ (4 * kk) := by rw [mul_pow, ← pow_mul, mul_assoc]
      _ ≤ 2 ^ sk * 45 ^ kk * P ^ K := Nat.mul_le_mul_left _ (hPK _ (by omega))
  -- the tables
  have eT : 1000 * (M + 1) * (2 * X + 2) ^ 4 ≤ 16000 * P ^ K := by
    have : (M + 1) * (X + 1) ^ 4 ≤ P ^ 4 := by
      calc (M + 1) * (X + 1) ^ 4 = ((M + 1) * (X + 1)) * (X + 1) * (X + 1) * (X + 1) := by ring
        _ ≤ P * P * P * P := by gcongr
        _ = P ^ 4 := by ring
    have h4 := hPK 4 (by omega)
    calc 1000 * (M + 1) * (2 * X + 2) ^ 4 = 16000 * ((M + 1) * (X + 1) ^ 4) := by ring
      _ ≤ 16000 * P ^ K := Nat.mul_le_mul_left _ (this.trans h4)
  have eN : Bs * (N + 1) + N ≤ (Bs + 1) * P ^ K := by
    have h1 := hPK 1 (by omega); rw [pow_one] at h1
    have h2 : Bs * (N + 1) ≤ Bs * P ^ K := Nat.mul_le_mul_left _ (hNP.trans h1)
    have h3 : (Bs + 1) * P ^ K = Bs * P ^ K + P ^ K := by ring
    omega
  have hsum : sr2spnB needS needm needb sk kk Bs N M X + 3 ≤ Ct * P ^ K := by
    have e : Ct * P ^ K = 3 * 2 ^ s1 * P ^ K + 3 * 2 ^ s2 * P ^ K + 3 * 2 ^ s3 * P ^ K +
        2 ^ sk * 45 ^ kk * P ^ K + 16000 * P ^ K + (Bs + 1) * P ^ K + 209 * P ^ K := by
      rw [hCt]; ring
    rw [e]; unfold sr2spnB
    have : 3 ≤ 209 * P ^ K := by omega
    omega
  have hfin : Ct * P ^ K ≤ polyBound Ct K ps := by rw [hpb]; exact Nat.mul_le_mul_right _ hCt2
  refine ⟨?_, ?_, ?_⟩
  · change sr2spnB needS needm needb sk kk Bs N M X ≤ polyBound Ct K ps; omega
  · change sr2spnB needS needm needb sk kk Bs N M X ≤ polyBound Ct K ps; omega
  · change sr2spnB needS needm needb sk kk Bs N M X + 3 ≤ polyBound Ct K ps; omega

/-- The pieces of `B`. -/
theorem sr2spn_parts (needS needm needb : List ℕ → Need) (sk kk Bs N M X : ℕ) :
    (needS [N]).word + (needS [N]).cells + (needS [N]).depth ≤
        sr2spnB needS needm needb sk kk Bs N M X ∧
      (needm [M, X]).word + (needm [M, X]).cells + (needm [M, X]).depth +
          (needb [M, X]).word + (needb [M, X]).cells + (needb [M, X]).depth +
          polyBound sk kk [N, (2 * X + 2) ^ 2, 2 * X + 2, 2 * X + 2, M] +
          1000 * (M + 1) * (2 * X + 2) ^ 4 + Bs * (N + 1) + N + 100 ≤
        sr2spnB needS needm needb sk kk Bs N M X := by
  unfold sr2spnB; omega

/-- What the pipeline reads off its need. -/
theorem sr2sp_need_ok {needS needm needb : List ℕ → Need} {sk kk Bs : ℕ} {lim : Limits}
    {W dp N M X : ℕ} (h : (sr2spNeed needS needm needb sk kk Bs [N, M, X]).Ok lim W dp) :
    W + sr2spnB needS needm needb sk kk Bs N M X ≤ lim.space ∧ (lim.space : ℤ) ≤ lim.word ∧
      dp + sr2spnB needS needm needb sk kk Bs N M X + 3 ≤ lim.depth := by
  obtain ⟨-, hc, hs, hd⟩ := h
  simp only [sr2spNeed, List.getD_cons_zero, List.getD_cons_succ] at hc hd
  exact ⟨hc, hs, by omega⟩

/-- A sub-need inside the pipeline need. -/
theorem sr2sp_need_sub {lim : Limits} {W dp B : ℕ} (hB : W + B ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp + B + 3 ≤ lim.depth) {r : Need} {W' d' : ℕ}
    (hw : r.word ≤ B) (hc : W' + r.cells ≤ W + B) (hdp : d' + r.depth ≤ dp + B + 3) :
    r.Ok lim W' d' :=
  ⟨le_trans (by exact_mod_cast (hw.trans (show B ≤ lim.space by omega))) hsw, by omega, hsw,
    by omega⟩

/-- A word bound inside the pipeline need. -/
theorem sr2sp_need_word {lim : Limits} {W B : ℕ} (hB : W + B ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) {x : ℕ} (hx : x ≤ W + B) : (x : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast hx.trans hB) hsw

/-- **The spec words are words**: run the spec at the zero memory; the run keeps every value a
word (`Exec.bounded`). -/
theorem sr2sp_spec_word {K : Sr2NodeSpec} {kk is Cs Ks : ℕ} {Psp : Program}
    {needS : List ℕ → Need}
    (hSm : ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (OUT : ℕ) (μ : ℕ → ℤ),
      es.length = kk → K.dom (es.map (srExchRate N)) →
      (needS [N]).Ok lim OUT dp →
      Meets lim (Psp ++ R) is dp ([(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
        (Cs * (Nat.log2 N + es.sum + 2) ^ Ks)
        (fun _ μ' => Seg μ' OUT (sr2stSpecExps K N es) ∧ ∀ a < OUT, μ' a = μ a))
    {lim : Limits} {dp N W : ℕ} {es' : List ℕ} (hk : es'.length = kk)
    (hdom : K.dom (es'.map (srExchRate N))) (hok : (needS [N]).Ok lim W dp)
    (hN : (N : ℤ) ≤ lim.word) (hW : (W : ℤ) ≤ lim.word) (hes : ∀ e ∈ es', (e : ℤ) ≤ lim.word) :
    ∀ q (hq : q < (sr2stSpecExps K N es').length), (sr2stSpecExps K N es')[q] ≤ lim.word := by
  intro q hq
  obtain ⟨body, -, σ', cnt, hex, -, hpost⟩ := hSm [] lim dp N es' W (fun _ => 0) hk hdom hok
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hW
  have hargs : ∀ x ∈ ([(N : ℤ), (W : ℤ)] ++ es'.map (fun e : ℕ => (e : ℤ))), |x| ≤ lim.word := by
    intro x hx
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨e, he, rfl⟩
    · rw [abs_of_nonneg (by positivity)]; exact hN
    · rw [abs_of_nonneg (by positivity)]; exact hW
    · rw [abs_of_nonneg (by positivity)]; exact hes e he
  have hB := Exec.bounded hex (bounded_frame hargs (fun a => by simpa using hw0))
  have h1 := hpost.1 q hq
  have h2 := hB.2 (W + q)
  rw [h1] at h2
  exact le_trans (le_abs_self _) h2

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
# Per-kid pipeline: clamped caps versus nominal caps (`ModSr2StepCorrPipeClamp`)

The glue clamps each cap `2^e` (nominal, from the spec's dyadic exponents) to `2^{min e t}`, where
`2^t` exceeds the quantity the cap is compared with. Then every count that the batcher pays is
at most its nominal value (up to a constant):

* `sr2sp_cp_le_real`: `⌈n/x⌉ ≤ n/x + 1`;
* `sr2sp_cp_clamp`: `⌈n/2^{min e t}⌉ ≤ 1 + n/2^e` when `n < 2^t`;
* `sr2sp_div_clamp`: `r/2^{min e t} ≤ r/2^e + 1` when `r < 2^t`;
* `sr2sp_nb_clamp`: `Σ_i ⌈f i/2^{min e t}⌉ ≤ #s + Σ_i f i / 2^e` when every `f i < 2^t`
  (the batch count with the clamped `S`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2sp_cp_le_real (n x : ℕ) (hx : 0 < x) :
    ((sr2CP n x : ℕ) : ℝ) ≤ (n : ℝ) / x + 1 := by
  unfold sr2CP
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have h1 : (n + x - 1) / x * x ≤ n + x - 1 := Nat.div_mul_le_self _ _
  have h2 : (((n + x - 1) / x : ℕ) : ℝ) * x ≤ n + x := by
    have : (n + x - 1) / x * x ≤ n + x := by omega
    exact_mod_cast this
  rw [div_add_one hxr.ne', le_div_iff₀ hxr]
  exact h2

theorem sr2sp_cp_le_one {n x : ℕ} (hn : n ≤ x) (hx : 0 < x) : sr2CP n x ≤ 1 := by
  unfold sr2CP
  rw [Nat.div_le_iff_le_mul_add_pred hx]; omega


/-- The clamped interval count is at most the nominal `1 + n/2^e`. -/
theorem sr2sp_cp_clamp {n e t : ℕ} (hnt : n < 2 ^ t) :
    ((sr2CP n (2 ^ min e t) : ℕ) : ℝ) ≤ 1 + (n : ℝ) / 2 ^ e := by
  rcases le_total e t with h | h
  · rw [min_eq_left h]
    have := sr2sp_cp_le_real n (2 ^ e) (Nat.two_pow_pos _)
    push_cast at this; linarith
  · rw [min_eq_right h]
    have h1 := sr2sp_cp_le_one hnt.le (Nat.two_pow_pos t : 0 < 2 ^ t)
    have h2 : (0 : ℝ) ≤ (n : ℝ) / 2 ^ e := by positivity
    have h3 : ((sr2CP n (2 ^ t) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith

/-- A clamped piece count `r/2^{min e t}` is at most `r/2^e + 1` when `r < 2^t`. -/
theorem sr2sp_div_clamp {r e t : ℕ} (hrt : r < 2 ^ t) :
    (r : ℝ) / ((2 ^ min e t : ℕ) : ℝ) ≤ (r : ℝ) / 2 ^ e + 1 := by
  rcases le_total e t with h | h
  · rw [min_eq_left h]; push_cast; linarith
  · rw [min_eq_right h]
    have h2 : (0 : ℝ) ≤ (r : ℝ) / 2 ^ e := by positivity
    have h3 : (r : ℝ) / ((2 ^ t : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hrt.le
    linarith

/-- **Batch count with the clamped `S`.** -/
theorem sr2sp_nb_clamp {ι : Type*} (s : Finset ι) (f : ι → ℕ) {e t : ℕ}
    (hf : ∀ i ∈ s, f i < 2 ^ t) :
    ((∑ i ∈ s, sr2CP (f i) (2 ^ min e t) : ℕ) : ℝ) ≤ (s.card : ℝ) + (∑ i ∈ s, (f i : ℝ)) / 2 ^ e := by
  rcases le_total e t with h | h
  · rw [min_eq_left h]
    push_cast
    calc ∑ i ∈ s, ((sr2CP (f i) (2 ^ e) : ℕ) : ℝ) ≤ ∑ i ∈ s, ((f i : ℝ) / 2 ^ e + 1) :=
          Finset.sum_le_sum fun i _ => by
            have := sr2sp_cp_le_real (f i) (2 ^ e) (Nat.two_pow_pos _)
            push_cast at this; exact this
      _ = (s.card : ℝ) + (∑ i ∈ s, (f i : ℝ)) / 2 ^ e := by
          rw [Finset.sum_add_distrib, Finset.sum_div]; simp; ring
  · rw [min_eq_right h]
    have h1 : ∑ i ∈ s, sr2CP (f i) (2 ^ t) ≤ s.card := by
      calc ∑ i ∈ s, sr2CP (f i) (2 ^ t) ≤ ∑ _i ∈ s, 1 :=
            Finset.sum_le_sum fun i hi =>
              sr2sp_cp_le_one (hf i hi).le (Nat.two_pow_pos t)
        _ = s.card := by simp
    have h2 : (0 : ℝ) ≤ (∑ i ∈ s, (f i : ℝ)) / 2 ^ e := by positivity
    have h3 : ((∑ i ∈ s, sr2CP (f i) (2 ^ t) : ℕ) : ℝ) ≤ s.card := by exact_mod_cast h1
    linarith

/-- `n < 2^{log₂ n + 1}`. -/
theorem sr2sp_lt_pow_log (n : ℕ) : n < 2 ^ (Nat.log 2 n + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) n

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
# Per-kid pipeline: the final cost absorption (`ModSr2StepCorrPipeCostR`)

`sr2sp_cost_fin`: once the time of the pipeline is bounded by
`c1 · (Nd (PQ + Z) + (w+1) red + (w+1) th) + Lk · (c1 Nd (PQ + Z) + Nw red) + c3 Lr^{K3}`
(glue, merge, back and batcher overhead; kid calls with `Lk = Ck Lr^{Kk} N^ε`; the spec call),
it is at most `C Lr^K N^ε · sr2soPipeCost`, where the pipeline cost reads
`Nd (PQ + Z) + (Nw + w + 1) red + (w+1) th` with `Nd = N^{F−d}`, `Nw = N^{w_K − d}`,
`th ≥ 1` the third term.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2sp_cost_fin {T Nd Nw PQ Z red wr th Lr Nε Ck c1 c3 : ℝ} {Kk K3 : ℕ}
    (hNd : 0 ≤ Nd) (hNw : 0 ≤ Nw) (hPQ : 0 ≤ PQ) (hZ : 0 ≤ Z) (hred : 0 ≤ red) (hwr : 0 ≤ wr)
    (hth : 1 ≤ th) (hLr : 1 ≤ Lr) (hNε : 1 ≤ Nε) (hCk : 0 ≤ Ck) (hc1 : 0 ≤ c1) (hc3 : 0 ≤ c3)
    (hT : T ≤ c1 * (Nd * (PQ + Z) + (wr + 1) * red + (wr + 1) * th) +
      Ck * Lr ^ Kk * Nε * (c1 * Nd * (PQ + Z) + Nw * red) + c3 * Lr ^ K3) :
    T ≤ (c1 + (c1 + 1) * Ck + c3) * Lr ^ (Kk + K3) * Nε *
      (Nd * (PQ + Z) + (Nw + wr + 1) * red + (wr + 1) * th) := by
  set pc := Nd * (PQ + Z) + (Nw + wr + 1) * red + (wr + 1) * th with hpc
  have hA0 : 0 ≤ Nd * (PQ + Z) := by positivity
  have hB0 : 0 ≤ Nw * red := by positivity
  have hpc1 : 1 ≤ pc := by
    have : 0 ≤ (Nw + wr + 1) * red := by positivity
    have : th ≤ (wr + 1) * th := by nlinarith
    linarith
  have hpc0 : 0 ≤ pc := by linarith
  have hLK : 1 ≤ Lr ^ (Kk + K3) := one_le_pow₀ hLr
  have hLKk : Lr ^ Kk ≤ Lr ^ (Kk + K3) := pow_le_pow_right₀ hLr (by omega)
  have hLK3 : Lr ^ K3 ≤ Lr ^ (Kk + K3) := pow_le_pow_right₀ hLr (by omega)
  have hM1 : 1 ≤ Lr ^ (Kk + K3) * Nε := one_le_mul_of_one_le_of_one_le hLK hNε
  -- the three parts
  have e1 : Nd * (PQ + Z) + (wr + 1) * red + (wr + 1) * th ≤ pc := by
    have : (wr + 1) * red ≤ (Nw + wr + 1) * red := by nlinarith
    linarith
  have e2 : c1 * Nd * (PQ + Z) + Nw * red ≤ (c1 + 1) * pc := by
    have h1 : c1 * Nd * (PQ + Z) ≤ c1 * pc := by
      have : Nd * (PQ + Z) ≤ pc := by
        have : 0 ≤ (wr + 1) * red + (wr + 1) * th := by positivity
        linarith
      calc c1 * Nd * (PQ + Z) = c1 * (Nd * (PQ + Z)) := by ring
        _ ≤ c1 * pc := mul_le_mul_of_nonneg_left this hc1
    have h2 : Nw * red ≤ pc := by
      have : Nw * red ≤ (Nw + wr + 1) * red := by nlinarith
      have : 0 ≤ (wr + 1) * th := by positivity
      linarith
    linarith
  have f1 : c1 * (Nd * (PQ + Z) + (wr + 1) * red + (wr + 1) * th) ≤
      c1 * (Lr ^ (Kk + K3) * Nε * pc) := by
    refine mul_le_mul_of_nonneg_left (e1.trans ?_) hc1
    nlinarith
  have f2 : Ck * Lr ^ Kk * Nε * (c1 * Nd * (PQ + Z) + Nw * red) ≤
      (c1 + 1) * Ck * (Lr ^ (Kk + K3) * Nε * pc) := by
    have hk0 : 0 ≤ Ck * Lr ^ Kk * Nε := by
      have : (0 : ℝ) ≤ Lr := by linarith
      positivity
    calc Ck * Lr ^ Kk * Nε * (c1 * Nd * (PQ + Z) + Nw * red)
        ≤ Ck * Lr ^ Kk * Nε * ((c1 + 1) * pc) := mul_le_mul_of_nonneg_left e2 hk0
      _ = (c1 + 1) * Ck * (Lr ^ Kk * Nε * pc) := by ring
      _ ≤ (c1 + 1) * Ck * (Lr ^ (Kk + K3) * Nε * pc) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : (0 : ℝ) ≤ Nε * pc := by positivity
          have h := mul_le_mul_of_nonneg_right hLKk this
          linarith [h]
  have f3 : c3 * Lr ^ K3 ≤ c3 * (Lr ^ (Kk + K3) * Nε * pc) := by
    refine mul_le_mul_of_nonneg_left ?_ hc3
    have : 1 ≤ Nε * pc := one_le_mul_of_one_le_of_one_le hNε hpc1
    have h0 : (0 : ℝ) ≤ Lr ^ (Kk + K3) := by linarith
    nlinarith
  calc T ≤ _ := hT
    _ ≤ c1 * (Lr ^ (Kk + K3) * Nε * pc) + (c1 + 1) * Ck * (Lr ^ (Kk + K3) * Nε * pc) +
        c3 * (Lr ^ (Kk + K3) * Nε * pc) := by linarith
    _ = _ := by ring

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Per-kid pipeline: the clamped caps fit the kid's node precondition (`ModSr2StepCorrPipePre`)

`sr2sp_nodePre`: with the clamped caps `S' = 2^{min(dyR, tS)}`, `nI' = 2^{min(dyA ∸ dyX, t1)}`,
`nJ' = 2^{min(dyB ∸ dyG, t2)}`, `a' = 2^{min(dyA, tA)}`, `b' = 2^{min(dyB, tB)}` and the order
`w' = sr2soOrd`, every instance with these sizes and caps satisfies `Sr2NodePre` at the kid's
state and nominal order.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2sp_pow_min_le (e t : ℕ) : 2 ^ min e t ≤ 2 ^ e :=
  Nat.pow_le_pow_right (by norm_num) (Nat.min_le_left _ _)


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
# W7 RAM, step 4: the batcher driver (`ModSr2BatchRamDrv`)

`sr2bDrv_meets`: the top procedure `sr2bTopBody` (`ModSr2BatchRamDrvDefs`) lists, at `OUT`, every
masked solution of the input instance exactly once (`sr2fsPost`), given a child procedure that
solves every batch instance of the RAM plan `sr2bPlan` (generic hypothesis `Sr2bChildOK`).
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

section Drv
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ}
variable {lim : Limits} {Prog : Program} {dp : ℕ} {ix : Sr2bIx} {m S nI nJ a b N : ℕ}
  {es : List ℕ} {MASK mI mJ OUT W0 : ℕ} {cst : sr2bIdx csr S nI nJ a b → ℕ}

/-- The argument list of the top procedure. -/
def sr2bTopArgs (csr : SrListCsr inst μ) (N : ℕ) (es : List ℕ) (MASK mI mJ OUT W0 S nI nJ a b : ℕ) :
    List ℤ :=
  [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), (csr.T_TAB : ℤ),
    (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ), (csr.L_OFF : ℤ), (csr.L_VAL : ℤ),
    (MASK : ℤ), (mI : ℤ), (mJ : ℤ), (OUT : ℤ), (W0 : ℤ), (S : ℤ), (nI : ℤ), (nJ : ℤ),
    (a : ℤ), (b : ℤ), (sr2CP numI nI : ℤ), (sr2CP numJ nJ : ℤ)] ++
    es.map (fun e : ℕ => (e : ℤ))

lemma sr2b_gv_nat {σ : State} {e : Expr} {x y : ℕ} (h : SrGives lim σ e (x : ℤ)) (hxy : x = y) :
    SrGives lim σ e (y : ℤ) := hxy ▸ h

/-- `x := e ; s` with the new locals abstracted. -/
lemma sr2b_setThen' {P : Program} {d x T c0 : ℕ} {e : Expr} {s : Stmt} {loc μ : ℕ → ℤ}
    {Q : State → Prop} (val : ℤ) (hc0 : e.cost = c0) (he : SrGives lim ⟨loc, μ⟩ e val)
    (hT : c0 + 1 ≤ T)
    (hs : ∀ loc' : ℕ → ℤ, (∀ i, i ≠ x → loc' i = loc i) → loc' x = val →
      Ends lim P d s ⟨loc', μ⟩ (T - (c0 + 1)) Q) :
    Ends lim P d (.set x e ;; s) ⟨loc, μ⟩ T Q :=
  sr2b_setThen val hc0 he hT (hs _ (fun i hi => Function.update_of_ne hi _ _)
    (Function.update_self _ _ _))

lemma sr2b_set' {P : Program} {d x T c0 : ℕ} {e : Expr} {loc μ : ℕ → ℤ}
    {Q : State → Prop} (val : ℤ) (hc0 : e.cost = c0) (he : SrGives lim ⟨loc, μ⟩ e val)
    (hT : c0 + 1 ≤ T)
    (hs : ∀ loc' : ℕ → ℤ, (∀ i, i ≠ x → loc' i = loc i) → loc' x = val → Q ⟨loc', μ⟩) :
    Ends lim P d (.set x e) ⟨loc, μ⟩ T Q :=
  sr2b_set val hc0 he hT (hs _ (fun i hi => Function.update_of_ne hi _ _)
    (Function.update_self _ _ _))

set_option maxHeartbeats 8000000 in
/-- The address computation. -/
theorem sr2bAddr_ends
    (H : Sr2bHyp csr lim Prog dp ix m S nI nJ a b N es MASK mI mJ OUT W0 cst) :
    Ends lim Prog dp (sr2bAddrStmt m) ⟨frame (sr2bTopArgs csr N es MASK mI mJ OUT W0 S nI nJ a b),
      μ⟩ 100 fun σ => Sr2bTopLoc csr m N es MASK mI mJ OUT W0 S nI nJ a b σ.loc ∧ σ.mem = μ := by
  set L0 := frame (sr2bTopArgs csr N es MASK mI mJ OUT W0 S nI nJ a b) with hL0
  have hm := H.hm
  have f : ∀ i (h : i < 23), L0 i = ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ),
      ((2 ^ w : ℕ) : ℤ), (csr.T_TAB : ℤ), (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ),
      (csr.L_OFF : ℤ), (csr.L_VAL : ℤ), (MASK : ℤ), (mI : ℤ), (mJ : ℤ), (OUT : ℤ), (W0 : ℤ),
      (S : ℤ), (nI : ℤ), (nJ : ℤ), (a : ℤ), (b : ℤ), (sr2CP numI nI : ℤ),
      (sr2CP numJ nJ : ℤ)] : List ℤ)[i]'(by simpa using h) := fun i h => by
    rw [hL0, frame, sr2bTopArgs, List.getD_append _ _ _ _ (by simpa using h),
      List.getD_eq_getElem]
  have fes : ∀ j < m, L0 (23 + j) = ((es.getD j 0 : ℕ) : ℤ) := fun j hj => by
    rw [hL0, frame, sr2bTopArgs, List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by omega)]; simp
  have gB0 : ∀ i, i < 23 + m → L0 i = L0 i := fun _ _ => rfl
  obtain ⟨eKEY, eSRC, eDST, eCNT, eBT, eBM, eBEO, eBEI, eBED, eBP, eBLO, eBLV, ePAIRS, eSCR⟩ :=
    sr2bAd_eqs csr W0 S nI nJ a b
  have hWd := H.wd
  have hwg := sr2bWd_ge csr W0 S nI nJ a b
  have heo := H.eo_in
  have hlo := H.lo_in
  have hsp := H.hsp
  have hnl := H.nl_le
  have hPrle : numR * csr.eOff numR * csr.lOff (numR * numJ) ≤ (sr2bAd csr W0 S nI nJ a b).SCR := by omega
  have hx1 : csr.lOff (numR * numJ) * csr.eOff numR ≤
      numR * csr.eOff numR * csr.lOff (numR * numJ) := by
    rcases Nat.eq_zero_or_pos numR with h | h
    · subst h; simp [csr.heOff_zero]
    · calc csr.lOff (numR * numJ) * csr.eOff numR =
            1 * csr.eOff numR * csr.lOff (numR * numJ) := by ring
        _ ≤ numR * csr.eOff numR * csr.lOff (numR * numJ) := by gcongr; omega
  have hx2 : csr.lOff (numR * numJ) * csr.eOff numR * numR =
      numR * csr.eOff numR * csr.lOff (numR * numJ) := by ring
  have hx3 : csr.lOff (numR * numJ) * csr.eOff numR * numR * 3 =
      3 * (numR * csr.eOff numR * csr.lOff (numR * numJ)) := by ring
  unfold sr2bAddrStmt
  -- set 23 + m
  refine sr2b_setThen' ((csr.eOff numR : ℕ) : ℤ) (c0 := 4) rfl
    (sr_gv_load (sr_gv_addN (sr_gv_var (by rw [gB0 6 (by clear * -; omega)]; exact f 6 (by clear * -; omega))) (sr_gv_var (by rw [gB0 1 (by clear * -; omega)]; exact f 1 (by clear * -; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega) (csr.heOff_mem numR le_rfl))
    (by clear * -; omega) fun l1 e1 n1 => ?_
  have gB1 : ∀ i, i < 23 + m → l1 i = L0 i := fun i hi => (e1 i (by clear * - hi; omega)).trans (gB0 i hi)
  have a23_1 : l1 (23 + m) = ((csr.eOff numR : ℕ) : ℤ) := n1
  -- set 24 + m
  refine sr2b_setThen' ((csr.lOff (numR * numJ) : ℕ) : ℤ) (c0 := 6) rfl
    (sr_gv_load (sr_gv_addN (sr_gv_var (by rw [gB1 9 (by clear * -; omega)]; exact f 9 (by clear * -; omega))) (sr_gv_mulN (sr_gv_var (by rw [gB1 1 (by clear * -; omega)]; exact f 1 (by clear * -; omega))) (sr_gv_var (by rw [gB1 3 (by clear * -; omega)]; exact f 3 (by clear * -; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega) (csr.hlOff_mem _ le_rfl))
    (by clear * -; omega) fun l2 e2 n2 => ?_
  have gB2 : ∀ i, i < 23 + m → l2 i = L0 i := fun i hi => (e2 i (by clear * - hi; omega)).trans (gB1 i hi)
  have a23_2 := (e2 (23 + m) (by clear * -; omega)).trans a23_1
  have a24_2 : l2 (24 + m) = ((csr.lOff (numR * numJ) : ℕ) : ℤ) := n2
  -- set 25 + m
  refine sr2b_setThen' (((sr2bAd csr W0 S nI nJ a b).KEY : ℕ) : ℤ) (c0 := 3) rfl
    (sr2b_gv_nat (sr_gv_addN (sr_gv_var (by rw [gB2 15 (by clear * -; omega)]; exact f 15 (by clear * -; omega))) (sr_gv_var (by rw [gB2 2 (by clear * -; omega)]; exact f 2 (by clear * -; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) eKEY.symm)
    (by clear * -; omega) fun l3 e3 n3 => ?_
  have gB3 : ∀ i, i < 23 + m → l3 i = L0 i := fun i hi => (e3 i (by clear * - hi; omega)).trans (gB2 i hi)
  have a23_3 := (e3 (23 + m) (by clear * -; omega)).trans a23_2
  have a24_3 := (e3 (24 + m) (by clear * -; omega)).trans a24_2
  have a25_3 : l3 (25 + m) = (((sr2bAd csr W0 S nI nJ a b).KEY : ℕ) : ℤ) := n3
  -- set 26 + m
  refine sr2b_setThen' (((sr2bAd csr W0 S nI nJ a b).SRC : ℕ) : ℤ) (c0 := 3) rfl
    (sr2b_gv_nat (sr_gv_addN (sr_gv_var a25_3) (sr_gv_var a23_3) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) eSRC.symm)
    (by clear * -; omega) fun l4 e4 n4 => ?_
  have gB4 : ∀ i, i < 23 + m → l4 i = L0 i := fun i hi => (e4 i (by clear * - hi; omega)).trans (gB3 i hi)
  have a23_4 := (e4 (23 + m) (by clear * -; omega)).trans a23_3
  have a24_4 := (e4 (24 + m) (by clear * -; omega)).trans a24_3
  have a25_4 := (e4 (25 + m) (by clear * -; omega)).trans a25_3
  have a26_4 : l4 (26 + m) = (((sr2bAd csr W0 S nI nJ a b).SRC : ℕ) : ℤ) := n4
  -- set 27 + m
  refine sr2b_setThen' (((sr2bAd csr W0 S nI nJ a b).DST : ℕ) : ℤ) (c0 := 3) rfl
    (sr2b_gv_nat (sr_gv_addN (sr_gv_var a26_4) (sr_gv_var a23_4) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) eDST.symm)
    (by clear * -; omega) fun l5 e5 n5 => ?_
  have gB5 : ∀ i, i < 23 + m → l5 i = L0 i := fun i hi => (e5 i (by clear * - hi; omega)).trans (gB4 i hi)
  have a23_5 := (e5 (23 + m) (by clear * -; omega)).trans a23_4
  have a24_5 := (e5 (24 + m) (by clear * -; omega)).trans a24_4
  have a25_5 := (e5 (25 + m) (by clear * -; omega)).trans a25_4
  have a26_5 := (e5 (26 + m) (by clear * -; omega)).trans a26_4
  have a27_5 : l5 (27 + m) = (((sr2bAd csr W0 S nI nJ a b).DST : ℕ) : ℤ) := n5
  -- set 28 + m
  refine sr2b_setThen' (((sr2bAd csr W0 S nI nJ a b).CNT : ℕ) : ℤ) (c0 := 3) rfl
    (sr2b_gv_nat (sr_gv_addN (sr_gv_var a27_5) (sr_gv_var a23_5) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) eCNT.symm)
    (by clear * -; omega) fun l6 e6 n6 => ?_
  have gB6 : ∀ i, i < 23 + m → l6 i = L0 i := fun i hi => (e6 i (by clear * - hi; omega)).trans (gB5 i hi)
  have a23_6 := (e6 (23 + m) (by clear * -; omega)).trans a23_5
  have a24_6 := (e6 (24 + m) (by clear * -; omega)).trans a24_5
  have a25_6 := (e6 (25 + m) (by clear * -; omega)).trans a25_5
  have a26_6 := (e6 (26 + m) (by clear * -; omega)).trans a26_5
  have a27_6 := (e6 (27 + m) (by clear * -; omega)).trans a27_5
  have a28_6 : l6 (28 + m) = (((sr2bAd csr W0 S nI nJ a b).CNT : ℕ) : ℤ) := n6
  -- set 29 + m
  refine sr2b_setThen' (((sr2bAd csr W0 S nI nJ a b).BT : ℕ) : ℤ) (c0 := 7) rfl
    (sr2b_gv_nat (sr_gv_addN (sr_gv_addN (sr_gv_var a28_6) (sr_gv_mulN (sr_gv_var (by rw [gB6 1 (by clear * -; omega)]; exact f 1 (by clear * -; omega))) (sr_gv_var (by rw [gB6 21 (by clear * -; omega)]; exact f 21 (by clear * -; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (sr_gv_const (hWd 1 (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) eBT.symm)
    (by clear * -; omega) fun l7 e7 n7 => ?_
  have gB7 : ∀ i, i < 23 + m → l7 i = L0 i := fun i hi => (e7 i (by clear * - hi; omega)).trans (gB6 i hi)
  have a23_7 := (e7 (23 + m) (by clear * -; omega)).trans a23_6
  have a24_7 := (e7 (24 + m) (by clear * -; omega)).trans a24_6
  have a25_7 := (e7 (25 + m) (by clear * -; omega)).trans a25_6
  have a26_7 := (e7 (26 + m) (by clear * -; omega)).trans a26_6
  have a27_7 := (e7 (27 + m) (by clear * -; omega)).trans a27_6
  have a28_7 := (e7 (28 + m) (by clear * -; omega)).trans a28_6
  have a29_7 : l7 (29 + m) = (((sr2bAd csr W0 S nI nJ a b).BT : ℕ) : ℤ) := n7
  -- set 30 + m
  refine sr2b_setThen' (((sr2bAd csr W0 S nI nJ a b).BM : ℕ) : ℤ) (c0 := 5) rfl
    (sr2b_gv_nat (sr_gv_addN (sr_gv_var a29_7) (sr_gv_mulN (sr_gv_var (by rw [gB7 17 (by clear * -; omega)]; exact f 17 (by clear * -; omega))) (sr_gv_var (by rw [gB7 18 (by clear * -; omega)]; exact f 18 (by clear * -; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) eBM.symm)
    (by clear * -; omega) fun l8 e8 n8 => ?_
  have gB8 : ∀ i, i < 23 + m → l8 i = L0 i := fun i hi => (e8 i (by clear * - hi; omega)).trans (gB7 i hi)
  have a23_8 := (e8 (23 + m) (by clear * -; omega)).trans a23_7
  have a24_8 := (e8 (24 + m) (by clear * -; omega)).trans a24_7
  have a25_8 := (e8 (25 + m) (by clear * -; omega)).trans a25_7
  have a26_8 := (e8 (26 + m) (by clear * -; omega)).trans a26_7
  have a27_8 := (e8 (27 + m) (by clear * -; omega)).trans a27_7
  have a28_8 := (e8 (28 + m) (by clear * -; omega)).trans a28_7
  have a29_8 := (e8 (29 + m) (by clear * -; omega)).trans a29_7
  have a30_8 : l8 (30 + m) = (((sr2bAd csr W0 S nI nJ a b).BM : ℕ) : ℤ) := n8
  -- set 31 + m
  refine sr2b_setThen' (((sr2bAd csr W0 S nI nJ a b).BEO : ℕ) : ℤ) (c0 := 5) rfl
    (sr2b_gv_nat (sr_gv_addN (sr_gv_var a30_8) (sr_gv_mulN (sr_gv_var (by rw [gB8 17 (by clear * -; omega)]; exact f 17 (by clear * -; omega))) (sr_gv_var (by rw [gB8 18 (by clear * -; omega)]; exact f 18 (by clear * -; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) eBEO.symm)
    (by clear * -; omega) fun l9 e9 n9 => ?_
  have gB9 : ∀ i, i < 23 + m → l9 i = L0 i := fun i hi => (e9 i (by clear * - hi; omega)).trans (gB8 i hi)
  have a23_9 := (e9 (23 + m) (by clear * -; omega)).trans a23_8
  have a24_9 := (e9 (24 + m) (by clear * -; omega)).trans a24_8
  have a25_9 := (e9 (25 + m) (by clear * -; omega)).trans a25_8
  have a26_9 := (e9 (26 + m) (by clear * -; omega)).trans a26_8
  have a27_9 := (e9 (27 + m) (by clear * -; omega)).trans a27_8
  have a28_9 := (e9 (28 + m) (by clear * -; omega)).trans a28_8
  have a29_9 := (e9 (29 + m) (by clear * -; omega)).trans a29_8
  have a30_9 := (e9 (30 + m) (by clear * -; omega)).trans a30_8
  have a31_9 : l9 (31 + m) = (((sr2bAd csr W0 S nI nJ a b).BEO : ℕ) : ℤ) := n9
  -- set 32 + m
  refine sr2b_setThen' (((sr2bAd csr W0 S nI nJ a b).BEI : ℕ) : ℤ) (c0 := 5) rfl
    (sr2b_gv_nat (sr_gv_addN (sr_gv_addN (sr_gv_var a31_9) (sr_gv_var (by rw [gB9 16 (by clear * -; omega)]; exact f 16 (by clear * -; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (sr_gv_const (hWd 1 (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) eBEI.symm)
    (by clear * -; omega) fun l10 e10 n10 => ?_
  have gB10 : ∀ i, i < 23 + m → l10 i = L0 i := fun i hi => (e10 i (by clear * - hi; omega)).trans (gB9 i hi)
  have a23_10 := (e10 (23 + m) (by clear * -; omega)).trans a23_9
  have a24_10 := (e10 (24 + m) (by clear * -; omega)).trans a24_9
  have a25_10 := (e10 (25 + m) (by clear * -; omega)).trans a25_9
  have a26_10 := (e10 (26 + m) (by clear * -; omega)).trans a26_9
  have a27_10 := (e10 (27 + m) (by clear * -; omega)).trans a27_9
  have a28_10 := (e10 (28 + m) (by clear * -; omega)).trans a28_9
  have a29_10 := (e10 (29 + m) (by clear * -; omega)).trans a29_9
  have a30_10 := (e10 (30 + m) (by clear * -; omega)).trans a30_9
  have a31_10 := (e10 (31 + m) (by clear * -; omega)).trans a31_9
  have a32_10 : l10 (32 + m) = (((sr2bAd csr W0 S nI nJ a b).BEI : ℕ) : ℤ) := n10
  -- set 33 + m
  refine sr2b_setThen' (((sr2bAd csr W0 S nI nJ a b).BED : ℕ) : ℤ) (c0 := 5) rfl
    (sr2b_gv_nat (sr_gv_addN (sr_gv_var a32_10) (sr_gv_mulN (sr_gv_var (by rw [gB10 16 (by clear * -; omega)]; exact f 16 (by clear * -; omega))) (sr_gv_var (by rw [gB10 19 (by clear * -; omega)]; exact f 19 (by clear * -; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) eBED.symm)
    (by clear * -; omega) fun l11 e11 n11 => ?_
  have gB11 : ∀ i, i < 23 + m → l11 i = L0 i := fun i hi => (e11 i (by clear * - hi; omega)).trans (gB10 i hi)
  have a23_11 := (e11 (23 + m) (by clear * -; omega)).trans a23_10
  have a24_11 := (e11 (24 + m) (by clear * -; omega)).trans a24_10
  have a25_11 := (e11 (25 + m) (by clear * -; omega)).trans a25_10
  have a26_11 := (e11 (26 + m) (by clear * -; omega)).trans a26_10
  have a27_11 := (e11 (27 + m) (by clear * -; omega)).trans a27_10
  have a28_11 := (e11 (28 + m) (by clear * -; omega)).trans a28_10
  have a29_11 := (e11 (29 + m) (by clear * -; omega)).trans a29_10
  have a30_11 := (e11 (30 + m) (by clear * -; omega)).trans a30_10
  have a31_11 := (e11 (31 + m) (by clear * -; omega)).trans a31_10
  have a32_11 := (e11 (32 + m) (by clear * -; omega)).trans a32_10
  have a33_11 : l11 (33 + m) = (((sr2bAd csr W0 S nI nJ a b).BED : ℕ) : ℤ) := n11
  -- set 34 + m
  refine sr2b_setThen' (((sr2bAd csr W0 S nI nJ a b).BP : ℕ) : ℤ) (c0 := 5) rfl
    (sr2b_gv_nat (sr_gv_addN (sr_gv_var a33_11) (sr_gv_mulN (sr_gv_var (by rw [gB11 16 (by clear * -; omega)]; exact f 16 (by clear * -; omega))) (sr_gv_var (by rw [gB11 19 (by clear * -; omega)]; exact f 19 (by clear * -; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) eBP.symm)
    (by clear * -; omega) fun l12 e12 n12 => ?_
  have gB12 : ∀ i, i < 23 + m → l12 i = L0 i := fun i hi => (e12 i (by clear * - hi; omega)).trans (gB11 i hi)
  have a23_12 := (e12 (23 + m) (by clear * -; omega)).trans a23_11
  have a24_12 := (e12 (24 + m) (by clear * -; omega)).trans a24_11
  have a25_12 := (e12 (25 + m) (by clear * -; omega)).trans a25_11
  have a26_12 := (e12 (26 + m) (by clear * -; omega)).trans a26_11
  have a27_12 := (e12 (27 + m) (by clear * -; omega)).trans a27_11
  have a28_12 := (e12 (28 + m) (by clear * -; omega)).trans a28_11
  have a29_12 := (e12 (29 + m) (by clear * -; omega)).trans a29_11
  have a30_12 := (e12 (30 + m) (by clear * -; omega)).trans a30_11
  have a31_12 := (e12 (31 + m) (by clear * -; omega)).trans a31_11
  have a32_12 := (e12 (32 + m) (by clear * -; omega)).trans a32_11
  have a33_12 := (e12 (33 + m) (by clear * -; omega)).trans a33_11
  have a34_12 : l12 (34 + m) = (((sr2bAd csr W0 S nI nJ a b).BP : ℕ) : ℤ) := n12
  -- set 35 + m
  refine sr2b_setThen' (((sr2bAd csr W0 S nI nJ a b).BLO : ℕ) : ℤ) (c0 := 3) rfl
    (sr2b_gv_nat (sr_gv_addN (sr_gv_var a34_12) (sr_gv_var (by rw [gB12 16 (by clear * -; omega)]; exact f 16 (by clear * -; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) eBLO.symm)
    (by clear * -; omega) fun l13 e13 n13 => ?_
  have gB13 : ∀ i, i < 23 + m → l13 i = L0 i := fun i hi => (e13 i (by clear * - hi; omega)).trans (gB12 i hi)
  have a23_13 := (e13 (23 + m) (by clear * -; omega)).trans a23_12
  have a24_13 := (e13 (24 + m) (by clear * -; omega)).trans a24_12
  have a25_13 := (e13 (25 + m) (by clear * -; omega)).trans a25_12
  have a26_13 := (e13 (26 + m) (by clear * -; omega)).trans a26_12
  have a27_13 := (e13 (27 + m) (by clear * -; omega)).trans a27_12
  have a28_13 := (e13 (28 + m) (by clear * -; omega)).trans a28_12
  have a29_13 := (e13 (29 + m) (by clear * -; omega)).trans a29_12
  have a30_13 := (e13 (30 + m) (by clear * -; omega)).trans a30_12
  have a31_13 := (e13 (31 + m) (by clear * -; omega)).trans a31_12
  have a32_13 := (e13 (32 + m) (by clear * -; omega)).trans a32_12
  have a33_13 := (e13 (33 + m) (by clear * -; omega)).trans a33_12
  have a34_13 := (e13 (34 + m) (by clear * -; omega)).trans a34_12
  have a35_13 : l13 (35 + m) = (((sr2bAd csr W0 S nI nJ a b).BLO : ℕ) : ℤ) := n13
  -- set 36 + m
  refine sr2b_setThen' (((sr2bAd csr W0 S nI nJ a b).BLV : ℕ) : ℤ) (c0 := 7) rfl
    (sr2b_gv_nat (sr_gv_addN (sr_gv_addN (sr_gv_var a35_13) (sr_gv_mulN (sr_gv_var (by rw [gB13 16 (by clear * -; omega)]; exact f 16 (by clear * -; omega))) (sr_gv_var (by rw [gB13 18 (by clear * -; omega)]; exact f 18 (by clear * -; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (sr_gv_const (hWd 1 (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) eBLV.symm)
    (by clear * -; omega) fun l14 e14 n14 => ?_
  have gB14 : ∀ i, i < 23 + m → l14 i = L0 i := fun i hi => (e14 i (by clear * - hi; omega)).trans (gB13 i hi)
  have a23_14 := (e14 (23 + m) (by clear * -; omega)).trans a23_13
  have a24_14 := (e14 (24 + m) (by clear * -; omega)).trans a24_13
  have a25_14 := (e14 (25 + m) (by clear * -; omega)).trans a25_13
  have a26_14 := (e14 (26 + m) (by clear * -; omega)).trans a26_13
  have a27_14 := (e14 (27 + m) (by clear * -; omega)).trans a27_13
  have a28_14 := (e14 (28 + m) (by clear * -; omega)).trans a28_13
  have a29_14 := (e14 (29 + m) (by clear * -; omega)).trans a29_13
  have a30_14 := (e14 (30 + m) (by clear * -; omega)).trans a30_13
  have a31_14 := (e14 (31 + m) (by clear * -; omega)).trans a31_13
  have a32_14 := (e14 (32 + m) (by clear * -; omega)).trans a32_13
  have a33_14 := (e14 (33 + m) (by clear * -; omega)).trans a33_13
  have a34_14 := (e14 (34 + m) (by clear * -; omega)).trans a34_13
  have a35_14 := (e14 (35 + m) (by clear * -; omega)).trans a35_13
  have a36_14 : l14 (36 + m) = (((sr2bAd csr W0 S nI nJ a b).BLV : ℕ) : ℤ) := n14
  -- set 37 + m
  refine sr2b_setThen' (((sr2bAd csr W0 S nI nJ a b).PAIRS : ℕ) : ℤ) (c0 := 5) rfl
    (sr2b_gv_nat (sr_gv_addN (sr_gv_var a36_14) (sr_gv_mulN (sr_gv_var (by rw [gB14 16 (by clear * -; omega)]; exact f 16 (by clear * -; omega))) (sr_gv_var (by rw [gB14 20 (by clear * -; omega)]; exact f 20 (by clear * -; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) ePAIRS.symm)
    (by clear * -; omega) fun l15 e15 n15 => ?_
  have gB15 : ∀ i, i < 23 + m → l15 i = L0 i := fun i hi => (e15 i (by clear * - hi; omega)).trans (gB14 i hi)
  have a23_15 := (e15 (23 + m) (by clear * -; omega)).trans a23_14
  have a24_15 := (e15 (24 + m) (by clear * -; omega)).trans a24_14
  have a25_15 := (e15 (25 + m) (by clear * -; omega)).trans a25_14
  have a26_15 := (e15 (26 + m) (by clear * -; omega)).trans a26_14
  have a27_15 := (e15 (27 + m) (by clear * -; omega)).trans a27_14
  have a28_15 := (e15 (28 + m) (by clear * -; omega)).trans a28_14
  have a29_15 := (e15 (29 + m) (by clear * -; omega)).trans a29_14
  have a30_15 := (e15 (30 + m) (by clear * -; omega)).trans a30_14
  have a31_15 := (e15 (31 + m) (by clear * -; omega)).trans a31_14
  have a32_15 := (e15 (32 + m) (by clear * -; omega)).trans a32_14
  have a33_15 := (e15 (33 + m) (by clear * -; omega)).trans a33_14
  have a34_15 := (e15 (34 + m) (by clear * -; omega)).trans a34_14
  have a35_15 := (e15 (35 + m) (by clear * -; omega)).trans a35_14
  have a36_15 := (e15 (36 + m) (by clear * -; omega)).trans a36_14
  have a37_15 : l15 (37 + m) = (((sr2bAd csr W0 S nI nJ a b).PAIRS : ℕ) : ℤ) := n15
  -- set 38 + m
  refine sr2b_set' (((sr2bAd csr W0 S nI nJ a b).SCR : ℕ) : ℤ) (c0 := 9) rfl
    (sr2b_gv_nat (sr_gv_addN (sr_gv_var a37_15) (sr_gv_mulN (sr_gv_mulN (sr_gv_mulN (sr_gv_var a24_15) (sr_gv_var a23_15) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (sr_gv_var (by rw [gB15 1 (by clear * -; omega)]; exact f 1 (by clear * -; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (sr_gv_const (hWd 3 (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (hWd _ (by clear * - hwg heo hlo hsp hnl hPrle hx1 hx2 hx3 eKEY eSRC eDST eCNT eBT eBM eBEO eBEI eBED eBP eBLO eBLV ePAIRS eSCR; omega))) (by rw [eSCR, hx3]))
    (by clear * -; omega) fun l16 e16 n16 => ?_
  have gB16 : ∀ i, i < 23 + m → l16 i = L0 i := fun i hi => (e16 i (by clear * - hi; omega)).trans (gB15 i hi)
  have a23_16 := (e16 (23 + m) (by clear * -; omega)).trans a23_15
  have a24_16 := (e16 (24 + m) (by clear * -; omega)).trans a24_15
  have a25_16 := (e16 (25 + m) (by clear * -; omega)).trans a25_15
  have a26_16 := (e16 (26 + m) (by clear * -; omega)).trans a26_15
  have a27_16 := (e16 (27 + m) (by clear * -; omega)).trans a27_15
  have a28_16 := (e16 (28 + m) (by clear * -; omega)).trans a28_15
  have a29_16 := (e16 (29 + m) (by clear * -; omega)).trans a29_15
  have a30_16 := (e16 (30 + m) (by clear * -; omega)).trans a30_15
  have a31_16 := (e16 (31 + m) (by clear * -; omega)).trans a31_15
  have a32_16 := (e16 (32 + m) (by clear * -; omega)).trans a32_15
  have a33_16 := (e16 (33 + m) (by clear * -; omega)).trans a33_15
  have a34_16 := (e16 (34 + m) (by clear * -; omega)).trans a34_15
  have a35_16 := (e16 (35 + m) (by clear * -; omega)).trans a35_15
  have a36_16 := (e16 (36 + m) (by clear * -; omega)).trans a36_15
  have a37_16 := (e16 (37 + m) (by clear * -; omega)).trans a37_15
  have a38_16 : l16 (38 + m) = (((sr2bAd csr W0 S nI nJ a b).SCR : ℕ) : ℤ) := n16
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun j hj => (gB16 _ (by clear * - hj; omega)).trans (fes j hj), a23_16, a24_16, a25_16, a26_16, a27_16, a28_16,
    a29_16, a30_16, a31_16, a32_16, a33_16, a34_16, a35_16, a36_16, a37_16, a38_16⟩, rfl⟩
  all_goals (rw [gB16 _ (by clear * -; omega), f _ (by clear * -; omega)]; try rfl)

/-- The `p`-loop invariant before interval row `p`. -/
def Sr2bPInv (H : Sr2bHyp csr lim Prog dp ix m S nI nJ a b N es MASK mI mJ OUT W0 cst)
    (p : ℕ) (σ : State) : Prop :=
  p ≤ sr2CP numI nI ∧ Sr2bTopLoc csr m N es MASK mI mJ OUT W0 S nI nJ a b σ.loc ∧
  σ.loc (39 + m) = (p : ℤ) ∧ Sr2bWsDC csr W0 S nI nJ a b σ.mem ∧
  ∃ cnt : ℕ, σ.loc (43 + m) = (cnt : ℤ) ∧
    cnt ≤ (srListSolsMasked inst (sr2maMemMask μ MASK mI mJ)).card ∧
    Sr2bKeep (μ := μ) W0 OUT cnt σ.mem ∧
    Sr2bOutInv H.plan (sr2maMemMask μ MASK mI mJ) OUT (sr2bBall csr S nI nJ a b p) cnt σ.mem

set_option maxHeartbeats 4000000 in
/-- **One interval row `p`**: all `q`. -/
theorem sr2bRow_ends (H : Sr2bHyp csr lim Prog dp ix m S nI nJ a b N es MASK mI mJ OUT W0 cst)
    {p : ℕ} (hp : p < sr2CP numI nI) {σ : State} (hI : Sr2bPInv H p σ) :
    Ends lim Prog dp
      (.set (40 + m) (k 0) ;;
       .while (v (40 + m) <' v 22) (sr2bPQBody ix m) ;;
       .set (39 + m) (v (39 + m) +' k 1)) σ
      (30 + ∑ q ∈ Finset.range (sr2CP numJ nJ), sr2bPQSteps H p q - 4) (Sr2bPInv H (p + 1)) := by
  obtain ⟨loc, mem⟩ := σ
  obtain ⟨-, T, g39, hDC, cnt, g43, hcnt, hkeep, hout⟩ := hI
  dsimp only at T g39 hDC g43 hkeep hout
  have hWd := H.wd
  have hwg := sr2bWd_ge csr W0 S nI nJ a b
  have hpI := (sr2b_lt_ceil_iff H.hnI).mp hp
  have hge : ∀ q, 100 ≤ sr2bPQSteps H p q := fun q => by unfold sr2bPQSteps; omega
  refine sr2b_setThen ((0 : ℕ) : ℤ) (c0 := 1) rfl (sr_gv_const (hWd 0 (Nat.zero_le _))) (by omega)
    ?_
  have hQ0 : Sr2bQInv H p 0 ⟨Function.update loc (40 + m) ((0 : ℕ) : ℤ), mem⟩ := by
    unfold Sr2bQInv; dsimp only
    exact ⟨Nat.zero_le _, T.update (by omega) _, by rw [Function.update_of_ne (by omega), g39],
      Function.update_self _ _ _, hDC, cnt, by rw [Function.update_of_ne (by omega), g43], hcnt,
      hkeep, by simpa [sr2bBp] using hout⟩
  have hcond : ∀ q (σ : State), Sr2bQInv H p q σ → (v (40 + m) <' v 22).Safe lim σ ∧
      ((v (40 + m) <' v 22).Holds σ ↔ q < sr2CP numJ nJ) := by
    intro q σ ⟨_, T', _, h40, _⟩
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    simp only [Cond.Holds, Expr.val, h40, T'.l22]; norm_cast
  have hc : (v (40 + m) <' v 22).cost = 3 := rfl
  have hsum : ∑ i ∈ Finset.range (sr2CP numJ nJ),
      ((v (40 + m) <' v 22).cost + 1 + (sr2bPQSteps H p i - 4)) =
      ∑ q ∈ Finset.range (sr2CP numJ nJ), sr2bPQSteps H p q :=
    Finset.sum_congr rfl fun q _ => by rw [hc]; have := hge q; omega
  have hIb : sr2CP numI nI ≤ numI := sr2b_ceil_le_self H.hnI
  refine sr_next _ (Ends.while (Sr2bQInv H p) (sr2CP numJ nJ) (fun q => sr2bPQSteps H p q - 4)
    hQ0 (fun q σ hq hIq => ⟨(hcond q σ hIq).1, (hcond q σ hIq).2.mpr hq,
      sr2bPQ_ends H hp hq hIq⟩)
    (fun σ hIn => ⟨(hcond _ σ hIn).1, fun h => absurd ((hcond _ σ hIn).2.mp h) (lt_irrefl _),
      hIn⟩)) ?_ ?_
  · omega
  rintro ⟨loc', mem'⟩ ⟨-, T', h39, h40, hDC', cnt', h43, hcnt', hkeep', hout'⟩
  dsimp only at T' h39 h40 hDC' h43 hkeep' hout'
  refine sr2b_set ((p + 1 : ℕ) : ℤ) (c0 := 3) rfl
    (sr_gv_addN (sr_gv_var h39) (sr_gv_const (hWd 1 (by omega))) (hWd _ (by omega))) (by omega)
    ?_
  unfold Sr2bPInv; dsimp only
  refine ⟨by omega, T'.update (by omega) _, Function.update_self _ _ _, hDC', cnt',
      by rw [Function.update_of_ne (by omega), h43], hcnt', hkeep', ?_⟩
  rw [sr2bBall_succ]; exact hout'

set_option maxHeartbeats 4000000 in
/-- **The batcher's top procedure**, in terms of the bundled hypotheses. -/
theorem sr2bTop_meets (H : Sr2bHyp csr lim Prog dp ix m S nI nJ a b N es MASK mI mJ OUT W0 cst) :
    Meets lim Prog ix.top dp (sr2bTopArgs csr N es MASK mI mJ OUT W0 S nI nJ a b) μ
      (sr2bTotSteps csr H.plan (sr2maMemMask μ MASK mI mJ) (fun β => cst β + m))
      (sr2fsPost inst (sr2maMemMask μ MASK mI mJ) OUT W0 μ) := by
  refine Meets.of_body H.hProg.1 ?_
  have hWd := H.wd
  have hwg := sr2bWd_ge csr W0 S nI nJ a b
  have hsp := H.hsp
  have hOut := H.hOut
  obtain ⟨eKEY, eSRC, eDST, eCNT, eBT, eBM, eBEO, eBEI, eBED, eBP, eBLO, eBLV, ePAIRS, eSCR⟩ :=
    sr2bAd_eqs csr W0 S nI nJ a b
  have hT : sr2bTotSteps csr H.plan (sr2maMemMask μ MASK mI mJ) (fun β => cst β + m) =
      sr2bPrepSteps numR numI (sr2CP numI nI) (csr.eOff numR) + 500 +
        ∑ p ∈ Finset.range (sr2CP numI nI),
          (30 + ∑ q ∈ Finset.range (sr2CP numJ nJ), sr2bPQSteps H p q) := rfl
  rw [hT]
  unfold sr2bTopBody
  refine sr_next 100 (sr2bAddr_ends H) (by omega) ?_
  rintro ⟨loc, mem⟩ ⟨T, hmem⟩
  change mem = μ at hmem
  change Sr2bTopLoc csr m N es MASK mI mJ OUT W0 S nI nJ a b loc at T
  subst mem
  -- prep
  refine sr2b_callThen (c0 := 16) rfl (sr2bPrep_meets ix H.hProg.2.1 H.hProg.2.2.2.2.2.2.2 H.hd
    csr H.hnI H.prepLay) (sr2b_safe_all ?_) ?_ (by have := H.hd; omega) (by omega) ?_
  · simp only [List.Forall, Expr.Safe, true_and, and_true]
    have h0 : ((0 : ℕ) : ℤ) ≤ lim.word := hWd 0 (Nat.zero_le _)
    exact ⟨h0, h0, h0, h0, h0⟩
  · simp only [List.map_cons, List.map_nil, Expr.val, T.l1, T.l2, T.l17, T.l21, T.l6, T.l7, T.l15,
      T.lKEY, T.lSRC, T.lDST, T.lCNT]
    simp
  rintro r1 μ1 ⟨hD1, hC1, hfr1⟩
  have hk1 : ∀ y < W0, μ1 y = μ y := fun y hy =>
    hfr1 y (by unfold Outside; omega) (by unfold Outside; omega) (by unfold Outside; omega)
      (by unfold Outside; omega) (by unfold Outside; omega)
  set loc1 := Function.update loc (45 + m) r1 with hloc1
  refine sr2b_setThen ((0 : ℕ) : ℤ) (c0 := 1) rfl (sr_gv_const (hWd 0 (Nat.zero_le _))) (by omega)
    ?_
  refine sr2b_setThen ((0 : ℕ) : ℤ) (c0 := 1) rfl (sr_gv_const (hWd 0 (Nat.zero_le _))) (by omega)
    ?_
  set loc3 := Function.update (Function.update loc1 (43 + m) ((0 : ℕ) : ℤ)) (39 + m)
    ((0 : ℕ) : ℤ) with hloc3
  have hP0 : Sr2bPInv H 0 ⟨loc3, μ1⟩ := by
    unfold Sr2bPInv; dsimp only
    exact ⟨Nat.zero_le _, T.congr fun i hi => by
        rw [hloc3, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hloc1,
          Function.update_of_ne (by omega)],
      Function.update_self _ _ _, ⟨hD1, hC1⟩, 0,
      by rw [hloc3, Function.update_of_ne (by omega), Function.update_self], Nat.zero_le _,
      fun y hy _ => hk1 y hy, sr2bOutInv_nil _ _ _ _⟩
  have hcond : ∀ p (σ : State), Sr2bPInv H p σ → (v (39 + m) <' v 21).Safe lim σ ∧
      ((v (39 + m) <' v 21).Holds σ ↔ p < sr2CP numI nI) := by
    intro p σ ⟨_, T', h39, _⟩
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    simp only [Cond.Holds, Expr.val, h39, T'.l21]; norm_cast
  have hc : (v (39 + m) <' v 21).cost = 3 := rfl
  have hsum : ∑ i ∈ Finset.range (sr2CP numI nI),
      ((v (39 + m) <' v 21).cost + 1 +
        (30 + ∑ q ∈ Finset.range (sr2CP numJ nJ), sr2bPQSteps H i q - 4)) =
      ∑ p ∈ Finset.range (sr2CP numI nI),
        (30 + ∑ q ∈ Finset.range (sr2CP numJ nJ), sr2bPQSteps H p q) :=
    Finset.sum_congr rfl fun q _ => by rw [hc]; omega
  refine sr_next _ (Ends.while (Sr2bPInv H) (sr2CP numI nI)
    (fun p => 30 + ∑ q ∈ Finset.range (sr2CP numJ nJ), sr2bPQSteps H p q - 4)
    hP0 (fun p σ hp hIp => ⟨(hcond p σ hIp).1, (hcond p σ hIp).2.mpr hp, sr2bRow_ends H hp hIp⟩)
    (fun σ hIn => ⟨(hcond _ σ hIn).1, fun h => absurd ((hcond _ σ hIn).2.mp h) (lt_irrefl _),
      hIn⟩)) ?_ ?_
  · omega
  rintro ⟨locf, memf⟩ ⟨-, Tf, -, -, cnt, h43, -, hkeep, hout⟩
  dsimp only at Tf h43 hkeep hout
  obtain ⟨outList, hnd, hfs, hcn, hseg⟩ := hout.final _ _ (sr2bBall_nodup _) sr2bBall_all
  refine sr2b_set ((cnt : ℕ) : ℤ) (c0 := 1) rfl (sr_gv_var h43) (by omega) ?_
  refine ⟨outList, hnd, hfs, by dsimp only; rw [Function.update_self, hcn], hseg, fun y hy h => ?_⟩
  exact hkeep y hy (by rw [hcn]; exact h)

end Drv

/-- **The RAM batcher (W7).** Arguments `[N, numR, numI, numJ, 2^w, T_TAB, E_OFF, E_I, E_D,
L_OFF, L_VAL, MASK, mI, mJ, OUT, W0, S, nI, nJ, a, b, ⌈numI/nI⌉, ⌈numJ/nJ⌉] ++ es`. The input
(CSR and the mask cells `MASK + i·mI + j·mJ`) lies below `W0` and outside the output region; the
workspace is `[W0, SCRc)` (`sr2bAd`), the child's scratch starts at `SCRc`. The time charges the
child call's argument evaluation (`m` steps) to the child: `cst β + m` per batch. -/
theorem sr2bDrv_meets {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {lim : Limits} {Prog : Program} {dp : ℕ} (ix : Sr2bIx) {m : ℕ}
    (hProg : Sr2bProgOK Prog ix m) {S nI nJ a b : ℕ}
    (hS : 0 < S) (hnI : 0 < nI) (hnJ : 0 < nJ) (ha : 0 < a) (hb : 0 < b)
    (hLV : ∀ x < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + x) ∧ μ (csr.L_VAL + x) < 2 ^ w)
    (N : ℕ) (es : List ℕ) (hm : es.length = m) (MASK mI mJ OUT W0 : ℕ)
    (cst : sr2bIdx csr S nI nJ a b → ℕ)
    (hK : Sr2bChildOK csr lim Prog ix.kid dp (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb)
      (sr2maMemMask μ MASK mI mJ) N es W0 cst)
    (hIn : ∀ y, Sr2bInCell csr MASK mI mJ y → y < W0 ∧
      (y < OUT ∨ OUT + 5 * (srListSolsMasked inst (sr2maMemMask μ MASK mI mJ)).card ≤ y))
    (hOut : OUT + 5 * (srListSolsMasked inst (sr2maMemMask μ MASK mI mJ)).card ≤ W0)
    (hsp : (sr2bAd csr W0 S nI nJ a b).SCR ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hW : ((sr2bWd csr W0 S nI nJ a b + sr2bWs csr S nI nJ a b + 1 : ℕ) : ℤ) ≤ lim.word)
    (hd : dp + 1 < lim.depth) :
    Meets lim Prog ix.top dp
      ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), (csr.T_TAB : ℤ),
        (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ), (csr.L_OFF : ℤ), (csr.L_VAL : ℤ),
        (MASK : ℤ), (mI : ℤ), (mJ : ℤ), (OUT : ℤ), (W0 : ℤ), (S : ℤ), (nI : ℤ), (nJ : ℤ),
        (a : ℤ), (b : ℤ), (sr2CP numI nI : ℤ), (sr2CP numJ nJ : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2bTotSteps csr (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) (sr2maMemMask μ MASK mI mJ)
        (fun β => cst β + m))
      (sr2fsPost inst (sr2maMemMask μ MASK mI mJ) OUT W0 μ) :=
  sr2bTop_meets (cst := cst) ⟨hProg, hS, hnI, hnJ, ha, hb, hLV, hm, hK, hIn, hOut, hsp, hsw, hW, hd⟩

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
# W7 RAM batcher: consumer corollaries (`ModSr2BatchRamDrvCor`)

* `Sr2bRateFam`: the `Meets` family of `SrNodeRate2` at a fixed program (`hM R` of the rate
  statement has exactly this type with `Prog := P ++ R`).
* `sr2bChildOK_of_rate`: the batcher's child hypothesis `Sr2bChildOK` from that family, with
  `cst β = steps N es I_β` (the reduced incidence count of batch `β`).
* `sr2bPlan_reduced_card_sum`, `sr2bPlan_masked_card_sum`: the batches of `sr2bPlan` partition
  the solutions exactly.
* `sr2bPairs_counts`: piece-pair counts. Each `(p, q)` has at most `E·L` piece pairs, and the total
  is at most `Σ_v (P + e_v/a)(Q + l_v/b)`. This is the shape of `Sr2spPairsHyp`.
* `sr2bTotSteps_split`: the batcher time, split into a per-interval part, a per-batch part, the
  child time and `100·#solutions`. This is the shape of `Sr2spTimeHyp`, with constant `+ 3`.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-- The `Meets` family of `SrNodeRate2` (for spec `K`) at program `Prog` and index `iK`. -/
def Sr2bRateFam (K : Sr2NodeSpec) (N0 : ℕ) (Prog : Program) (iK : ℕ)
    (steps : ℕ → List ℕ → ℕ → ℕ) (need : List ℕ → Need) : Prop :=
  ∀ (lim : Limits) (dp : ℕ)
    (N : ℕ) (es : List ℕ) (numR numI numJ w : ℕ)
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    (T_TAB E_OFF E_I E_D L_OFF L_VAL EY_MASK SOLS_OUT SCRATCH : ℕ) (μ : ℕ → ℤ)
    (csr : SrListCsr inst μ),
    N0 ≤ N → K.dom (es.map (srExchRate N)) →
    Sr2NodePre N (K.st (es.map (srExchRate N))) (K.w (es.map (srExchRate N)))
      numR numI numJ w inst →
    csr.T_TAB = T_TAB → csr.E_OFF = E_OFF → csr.E_I = E_I →
    csr.E_D = E_D → csr.L_OFF = L_OFF → csr.L_VAL = L_VAL →
    (∀ (i : Fin numI) (j : Fin numJ),
      μ (EY_MASK + i.val * numJ + j.val) = if eyMask i j then 1 else 0) →
    (need [N, numR, numI, numJ, 2 ^ w]).Ok lim SCRATCH dp →
    T_TAB + numI * numJ ≤ SCRATCH →
    E_OFF + numR + 1 ≤ SCRATCH →
    E_I + csr.eOff numR ≤ SCRATCH →
    E_D + csr.eOff numR ≤ SCRATCH →
    L_OFF + numR * numJ + 1 ≤ SCRATCH →
    L_VAL + csr.lOff (numR * numJ) ≤ SCRATCH →
    L_VAL + csr.lOff (numR * numJ) + 2 ^ (w + 1) ≤ lim.space →
    EY_MASK + numI * numJ ≤ SCRATCH →
    SOLS_OUT + 5 * (srListSolsMasked inst eyMask).card ≤ SCRATCH →
    (∀ a, (T_TAB ≤ a ∧ a < T_TAB + numI * numJ) ∨
          (E_OFF ≤ a ∧ a < E_OFF + numR + 1) ∨
          (E_I ≤ a ∧ a < E_I + csr.eOff numR) ∨
          (E_D ≤ a ∧ a < E_D + csr.eOff numR) ∨
          (L_OFF ≤ a ∧ a < L_OFF + numR * numJ + 1) ∨
          (L_VAL ≤ a ∧ a < L_VAL + csr.lOff (numR * numJ)) ∨
          (EY_MASK ≤ a ∧ a < EY_MASK + numI * numJ) →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst eyMask).card ≤ a) →
    Meets lim Prog iK dp
      ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ),
        (T_TAB : ℤ), (E_OFF : ℤ), (E_I : ℤ), (E_D : ℤ), (L_OFF : ℤ), (L_VAL : ℤ),
        (EY_MASK : ℤ), (SOLS_OUT : ℤ), (SCRATCH : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (steps N es (reducedSolCountMasked inst eyMask le_rfl))
      (sr2fsPost inst eyMask SOLS_OUT SCRATCH μ)

section Cor
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  (csr : SrListCsr inst μ)

/-- **(a) The child hypothesis from the rate family.** -/
theorem sr2bChildOK_of_rate {K : Sr2NodeSpec} {N0 : ℕ} {Prog : Program} {iK : ℕ}
    {steps : ℕ → List ℕ → ℕ → ℕ} {need : List ℕ → Need}
    (hM : Sr2bRateFam K N0 Prog iK steps need)
    {lim : Limits} {dp S nI nJ a b : ℕ} (hS : 0 < S) (hnI : 0 < nI) (hnJ : 0 < nJ) (ha : 0 < a)
    (hb : 0 < b) (eyMask : Fin numI → Fin numJ → Bool) (N : ℕ) (es : List ℕ) (W0 : ℕ)
    (hN : N0 ≤ N) (hdom : K.dom (es.map (srExchRate N)))
    (hSR : S ≤ 4 * srExpSizeExact N (K.st (es.map (srExchRate N))).R)
    (hSI : nI ≤ 4 * srExpSizeExact N ((K.st (es.map (srExchRate N))).A -
      (K.st (es.map (srExchRate N))).X))
    (hSJ : nJ ≤ 4 * srExpSizeExact N ((K.st (es.map (srExchRate N))).B -
      (K.st (es.map (srExchRate N))).G))
    (hSA : a ≤ 4 * srExpSizeExact N (K.st (es.map (srExchRate N))).A)
    (hSB : b ≤ 4 * srExpSizeExact N (K.st (es.map (srExchRate N))).B)
    (hSw : 2 ^ w ≤ 16 * srExpSizeExact N (K.w (es.map (srExchRate N))))
    (hneed : (need [N, S, nI, nJ, 2 ^ w]).Ok lim (sr2bAd csr W0 S nI nJ a b).SCR (dp + 1))
    (hspace : (sr2bAd csr W0 S nI nJ a b).BLV + S * b + 2 ^ (w + 1) ≤ lim.space) :
    Sr2bChildOK csr lim Prog iK dp (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) eyMask N es W0
      (fun β => steps N es (reducedSolCountMasked
        (sr2BatchChild (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) β)
        (sr2BatchMask (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) eyMask β) le_rfl)) := by
  intro β μ' csr' OUTc hT hEO hEI hED hLO hLV hEt hLt hMb hOut
  obtain ⟨eKEY, eSRC, eDST, eCNT, eBT, eBM, eBEO, eBEI, eBED, eBP, eBLO, eBLV, ePAIRS, eSCR⟩ :=
    sr2bAd_eqs csr W0 S nI nJ a b
  exact hM lim (dp + 1) N es S nI nJ w _ _ _ _ _ _ _ _ _ OUTc _ μ' csr' hN hdom
    ⟨hSR, hSI, hSJ, hSA, hSB, hSw⟩ hT hEO hEI hED hLO hLV hMb hneed
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (fun y _ => Or.inr (by omega))

/-- The batches of `sr2bPlan` partition the reduced incidence count exactly. -/
theorem sr2bPlan_reduced_card_sum {S nI nJ a b : ℕ} (hS : 0 < S) (hnI : 0 < nI) (hnJ : 0 < nJ)
    (ha : 0 < a) (hb : 0 < b) (eyMask : Fin numI → Fin numJ → Bool) {w' : ℕ} (hw : w' ≤ w) :
    ∑ β : sr2bIdx csr S nI nJ a b,
      reducedSolCountMasked (sr2BatchChild (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) β)
        (sr2BatchMask (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) eyMask β) hw =
      reducedSolCountMasked inst eyMask hw :=
  sr2Batch_reduced_card_sum _ eyMask hw

/-- The batches of `sr2bPlan` partition the masked solutions exactly. -/
theorem sr2bPlan_masked_card_sum {S nI nJ a b : ℕ} (hS : 0 < S) (hnI : 0 < nI) (hnJ : 0 < nJ)
    (ha : 0 < a) (hb : 0 < b) (eyMask : Fin numI → Fin numJ → Bool) :
    ∑ β : sr2bIdx csr S nI nJ a b,
      (srListSolsMasked (sr2BatchChild (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) β)
        (sr2BatchMask (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) eyMask β)).card =
      (srListSolsMasked inst eyMask).card :=
  sr2Batch_masked_card_sum _ eyMask

/-! ## (b) Piece-pair counts -/

lemma sr2bc_lt_cp {k c a : ℕ} (ha : 0 < a) : k < sr2CP c a ↔ k * a < c := sr2b_lt_ceil_iff ha

lemma sr2bc_ceil_le_real {c a : ℕ} (ha : 0 < a) :
    (((c + a - 1) / a : ℕ) : ℝ) ≤ (c : ℝ) / a + 1 := by
  have h1 : (c + a - 1) / a * a ≤ c + a := by
    have := Nat.div_mul_le_self (c + a - 1) a; omega
  have h2 : (((c + a - 1) / a : ℕ) : ℝ) * (a : ℝ) ≤ (c : ℝ) + a := by exact_mod_cast h1
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [div_add_one ha'.ne', le_div_iff₀ ha']; exact h2

/-- Row `v`'s first-piece buckets cover at most the row. -/
lemma sr2bc_sumP_le {nI : ℕ} (hnI : 0 < nI) {v : ℕ} (hv : v < numR) :
    ∑ p ∈ Finset.range (sr2CP numI nI), sr2bCntE csr nI v p ≤
      csr.eOff (v + 1) - csr.eOff v := by
  unfold sr2bCntE
  rw [← Finset.sum_image (f := fun k => cntEq (sr2bKf csr nI) k (csr.eOff numR))
    (g := fun p => v * sr2CP numI nI + p) (fun x _ y _ h => by simpa using h),
    sr2bc_sum_cntEq, Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (csr.eOff numR)).filter (fun i => sr2bKf csr nI i ∈
      (Finset.range (sr2CP numI nI)).image (fun p => v * sr2CP numI nI + p)) ⊆
      Finset.Ico (csr.eOff v) (csr.eOff (v + 1)) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hi
    obtain ⟨hiE, p, hp, hk⟩ := hi
    rw [Finset.mem_range] at hp
    obtain ⟨u, hu, h1, h2⟩ := sr2bRow_exists csr hiE
    have hk' := hk.symm
    unfold sr2bKf at hk'
    rw [sr2bKey_eq csr hu h1 h2] at hk'
    have := (sr2b_key_inj (sr2_lt_ceil hnI (csr.eI i).isLt) hp hk').1
    subst this
    exact Finset.mem_Ico.mpr ⟨h1, h2⟩
  have := Finset.card_le_card hsub
  rwa [Nat.card_Ico] at this

/-- Row `v`'s second-piece ranges cover at most the row. -/
lemma sr2bc_sumQ_le {nJ : ℕ} (hnJ : 0 < nJ) {v : ℕ} (hv : v < numR) :
    ∑ q ∈ Finset.range (sr2CP numJ nJ), (sr2bLEnd csr nJ v q - sr2bLBase csr nJ v q) ≤
      csr.lOff ((v + 1) * numJ) - csr.lOff (v * numJ) := by
  have hrow : (v + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right _ hv
  have e2 : (v + 1) * numJ = v * numJ + numJ := Nat.succ_mul v numJ
  have key : ∀ k, k ≤ sr2CP numJ nJ →
      ∑ q ∈ Finset.range k, (sr2bLEnd csr nJ v q - sr2bLBase csr nJ v q) + csr.lOff (v * numJ) ≤
        csr.lOff (v * numJ + min (k * nJ) numJ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkJ : k * nJ < numJ := (sr2bc_lt_cp hnJ).mp (by omega)
      have ih' := ih (by omega)
      rw [min_eq_left hkJ.le] at ih'
      rw [Finset.sum_range_succ]
      have e1 : (k + 1) * nJ = k * nJ + nJ := Nat.succ_mul k nJ
      have hmono := csr.lOff_mono_le (a := v * numJ + k * nJ)
        (b := v * numJ + min ((k + 1) * nJ) numJ) (by omega) (by omega)
      have hE : sr2bLEnd csr nJ v k = csr.lOff (v * numJ + min ((k + 1) * nJ) numJ) := rfl
      have hB : sr2bLBase csr nJ v k = csr.lOff (v * numJ + k * nJ) := rfl
      rw [hE, hB]
      clear ih
      omega
  have hQ : ¬ sr2CP numJ nJ * nJ < numJ := (sr2bc_lt_cp hnJ).not.mp (lt_irrefl _)
  have := key _ le_rfl
  rw [min_eq_right (by omega), ← e2] at this
  omega

/-- First pieces of row `v` over all intervals `p`. -/
lemma sr2bc_sumNE_le {nI a : ℕ} (hnI : 0 < nI) (ha : 0 < a) {v : ℕ} (hv : v < numR) :
    (∑ p ∈ Finset.range (sr2CP numI nI), (sr2bNE csr nI a v p : ℝ)) ≤
      (sr2CP numI nI : ℝ) + ((csr.eOff (v + 1) - csr.eOff v : ℕ) : ℝ) / a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h2 : ((∑ p ∈ Finset.range (sr2CP numI nI), sr2bCntE csr nI v p : ℕ) : ℝ) ≤
      ((csr.eOff (v + 1) - csr.eOff v : ℕ) : ℝ) := by
    exact_mod_cast sr2bc_sumP_le csr hnI hv
  push_cast at h2
  have h3 : (∑ p ∈ Finset.range (sr2CP numI nI), (sr2bCntE csr nI v p : ℝ)) / a ≤
      ((csr.eOff (v + 1) - csr.eOff v : ℕ) : ℝ) / a := by gcongr
  calc (∑ p ∈ Finset.range (sr2CP numI nI), (sr2bNE csr nI a v p : ℝ))
      ≤ ∑ p ∈ Finset.range (sr2CP numI nI), ((sr2bCntE csr nI v p : ℝ) / a + 1) :=
        Finset.sum_le_sum fun p _ => sr2bc_ceil_le_real (c := sr2bCntE csr nI v p) ha
    _ = (∑ p ∈ Finset.range (sr2CP numI nI), (sr2bCntE csr nI v p : ℝ)) / a +
          (sr2CP numI nI : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div]; simp
    _ ≤ _ := by linarith

/-- **(b) Piece-pair counts** (the shape of `Sr2spPairsHyp`). -/
theorem sr2bPairs_counts (nI nJ a b : ℕ) (hnI : 0 < nI) (hnJ : 0 < nJ) (ha : 0 < a)
    (hb : 0 < b) :
    (∀ p q, (sr2bPairs csr nI nJ a b p q).length ≤ csr.eOff numR * csr.lOff (numR * numJ)) ∧
    (∑ p ∈ Finset.range (sr2CP numI nI), ∑ q ∈ Finset.range (sr2CP numJ nJ),
        ((sr2bPairs csr nI nJ a b p q).length : ℝ)) ≤
      ∑ v : Fin numR, ((sr2CP numI nI : ℝ) +
          ((csr.eOff (v.val + 1) - csr.eOff v.val : ℕ) : ℝ) / a) *
        ((sr2CP numJ nJ : ℝ) +
          ((csr.lOff ((v.val + 1) * numJ) - csr.lOff (v.val * numJ) : ℕ) : ℝ) / b) := by
  refine ⟨fun p q => ?_, ?_⟩
  · rw [sr2bc_pairs_len]
    calc ∑ v ∈ Finset.range numR, sr2bNE csr nI a v p * sr2bNL csr nJ b v q
        ≤ ∑ v ∈ Finset.range numR, sr2bCntE csr nI v p * csr.lOff (numR * numJ) :=
          Finset.sum_le_sum fun v hv => Nat.mul_le_mul
            (show sr2bNE csr nI a v p ≤ sr2bCntE csr nI v p from sr2b_ceil_le_self ha)
            (sr2bNL_le csr hb (Finset.mem_range.mp hv) q)
      _ = (∑ v ∈ Finset.range numR, sr2bCntE csr nI v p) * csr.lOff (numR * numJ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ csr.eOff numR * csr.lOff (numR * numJ) :=
          Nat.mul_le_mul_right _ (sr2bc_sumV_le csr hnI p)
  · have hcast : ∀ p q, ((sr2bPairs csr nI nJ a b p q).length : ℝ) =
        ∑ v ∈ Finset.range numR, (sr2bNE csr nI a v p : ℝ) * (sr2bNL csr nJ b v q : ℝ) := by
      intro p q; rw [sr2bc_pairs_len]; push_cast; rfl
    simp_rw [hcast]
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm,
      Fin.sum_univ_eq_sum_range (fun v => ((sr2CP numI nI : ℝ) +
          ((csr.eOff (v + 1) - csr.eOff v : ℕ) : ℝ) / a) *
        ((sr2CP numJ nJ : ℝ) +
          ((csr.lOff ((v + 1) * numJ) - csr.lOff (v * numJ) : ℕ) : ℝ) / b)) numR]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [Finset.mem_range] at hv
    rw [← Finset.sum_mul_sum]
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hE := sr2bc_sumNE_le csr hnI ha hv
    have hL : (∑ q ∈ Finset.range (sr2CP numJ nJ), (sr2bNL csr nJ b v q : ℝ)) ≤
        (sr2CP numJ nJ : ℝ) + ((csr.lOff ((v + 1) * numJ) - csr.lOff (v * numJ) : ℕ) : ℝ) / b := by
      have h2 : ((∑ q ∈ Finset.range (sr2CP numJ nJ),
          (sr2bLEnd csr nJ v q - sr2bLBase csr nJ v q) : ℕ) : ℝ) ≤
          ((csr.lOff ((v + 1) * numJ) - csr.lOff (v * numJ) : ℕ) : ℝ) := by
        exact_mod_cast sr2bc_sumQ_le csr hnJ hv
      rw [Nat.cast_sum] at h2
      have h3 : (∑ q ∈ Finset.range (sr2CP numJ nJ),
            ((sr2bLEnd csr nJ v q - sr2bLBase csr nJ v q : ℕ) : ℝ)) / b ≤
          ((csr.lOff ((v + 1) * numJ) - csr.lOff (v * numJ) : ℕ) : ℝ) / b := by gcongr
      calc (∑ q ∈ Finset.range (sr2CP numJ nJ), (sr2bNL csr nJ b v q : ℝ))
          ≤ ∑ q ∈ Finset.range (sr2CP numJ nJ),
              (((sr2bLEnd csr nJ v q - sr2bLBase csr nJ v q : ℕ) : ℝ) / b + 1) :=
            Finset.sum_le_sum fun q _ =>
              sr2bc_ceil_le_real (c := sr2bLEnd csr nJ v q - sr2bLBase csr nJ v q) hb
        _ = (∑ q ∈ Finset.range (sr2CP numJ nJ),
              ((sr2bLEnd csr nJ v q - sr2bLBase csr nJ v q : ℕ) : ℝ)) / b +
              (sr2CP numJ nJ : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div]; simp
        _ ≤ _ := by linarith
    exact mul_le_mul hE hL (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

/-! ## (b) Time split -/

/-- Sums over the batch index are triple sums over `(p, q, c)`. -/
lemma sr2bc_sum_idx {S nI nJ a b : ℕ} (g : ℕ → ℕ → ℕ → ℕ) :
    ∑ p ∈ Finset.range (sr2CP numI nI), ∑ q ∈ Finset.range (sr2CP numJ nJ),
      ∑ c ∈ Finset.range (sr2bNB csr S nI nJ a b p q), g p q c =
      ∑ β : sr2bIdx csr S nI nJ a b, g β.1.1.val β.1.2.val β.2.val := by
  rw [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_range]

/-- The `pairs` stage time: `140 numR + 20 + 50 |Pr| + 40 Σ_u NE(u, p)`. -/
lemma sr2bc_pairsSteps_eq {nI nJ a b : ℕ} (p q : ℕ) :
    sr2bPairsSteps numR (fun u => sr2bNE csr nI a u p) (fun u => sr2bNL csr nJ b u q) =
      140 * numR + 20 + 50 * (sr2bPairs csr nI nJ a b p q).length +
        40 * ∑ u ∈ Finset.range numR, sr2bNE csr nI a u p := by
  unfold sr2bPairsSteps
  rw [sr2bc_pairs_len, Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun u _ => (show 140 + sr2bNE csr nI a u p *
      (sr2bNL csr nJ b u q * 50 + 40) = 140 + (50 * (sr2bNE csr nI a u p * sr2bNL csr nJ b u q) +
        40 * sr2bNE csr nI a u p) by ring)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- **(b) Time of the batcher, split** (the shape of `Sr2spTimeHyp`, with `+ 3`). -/
theorem sr2bTotSteps_split (S nI nJ a b : ℕ) (hS : 0 < S) (hnI : 0 < nI) (hnJ : 0 < nJ)
    (ha : 0 < a) (hb : 0 < b) (eyMask : Fin numI → Fin numJ → Bool)
    (cst : sr2bIdx csr S nI nJ a b → ℕ) :
    (sr2bTotSteps csr (sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb) eyMask cst : ℝ) ≤
      300 * ((numI : ℝ) + numR + csr.eOff numR + numR * sr2CP numI nI * (sr2CP numJ nJ + 1) +
        sr2CP numI nI * (sr2CP numJ nJ + 1) * (nI * nJ + nI + 1) + 3) +
      100 * (∑ v : Fin numR, ((sr2CP numI nI : ℝ) +
          ((csr.eOff (v.val + 1) - csr.eOff v.val : ℕ) : ℝ) / a) *
        ((sr2CP numJ nJ : ℝ) +
          ((csr.lOff ((v.val + 1) * numJ) - csr.lOff (v.val * numJ) : ℕ) : ℝ) / b)) +
      ((∑ p ∈ Finset.range (sr2CP numI nI), ∑ q ∈ Finset.range (sr2CP numJ nJ),
        sr2bNB csr S nI nJ a b p q : ℕ) : ℝ) * (sr2bBatchSteps S nJ a b : ℝ) +
      ∑ β, (cst β : ℝ) + 100 * ((srListSolsMasked inst eyMask).card : ℝ) := by
  set plan := sr2bPlan csr S nI nJ a b hS hnI hnJ ha hb with hplan
  set P := sr2CP numI nI with hPdef
  set Q := sr2CP numJ nJ with hQdef
  set bs := sr2bBatchSteps S nJ a b with hbs
  set X := ∑ v : Fin numR, ((P : ℝ) +
      ((csr.eOff (v.val + 1) - csr.eOff v.val : ℕ) : ℝ) / a) *
    ((Q : ℝ) + ((csr.lOff ((v.val + 1) * numJ) - csr.lOff (v.val * numJ) : ℕ) : ℝ) / b) with hX
  -- batch part
  have hsig : ∑ p ∈ Finset.range P, ∑ q ∈ Finset.range Q,
      ∑ c ∈ Finset.range (sr2bNB csr S nI nJ a b p q), sr2bCostPQC csr plan eyMask cst p q c =
      (∑ p ∈ Finset.range P, ∑ q ∈ Finset.range Q, sr2bNB csr S nI nJ a b p q) * bs +
        ∑ β, cst β + 100 * (srListSolsMasked inst eyMask).card := by
    rw [sr2bc_sum_idx csr (fun p q c => sr2bCostPQC csr plan eyMask cst p q c)]
    have h1 : (∑ p ∈ Finset.range P, ∑ q ∈ Finset.range Q, sr2bNB csr S nI nJ a b p q) * bs =
        ∑ β : sr2bIdx csr S nI nJ a b, bs := by
      rw [← sr2bc_sum_idx csr (S := S) (a := a) (b := b) (fun _ _ _ => bs), Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp
    rw [h1, ← sr2bPlan_masked_card_sum csr hS hnI hnJ ha hb eyMask, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    unfold sr2bCostPQC
    rw [dif_pos ⟨β.1.1.isLt, β.1.2.isLt, β.2.isLt⟩]
  -- the total in ℕ
  have hTn : sr2bTotSteps csr plan eyMask cst =
      sr2bPrepSteps numR numI P (csr.eOff numR) + 500 + 30 * P +
        (∑ p ∈ Finset.range P, ∑ q ∈ Finset.range Q,
          sr2bPairsSteps numR (fun u => sr2bNE csr nI a u p) (fun u => sr2bNL csr nJ b u q)) +
        P * Q * sr2bSubSteps nI nJ + 100 * (P * Q) +
        ((∑ p ∈ Finset.range P, ∑ q ∈ Finset.range Q, sr2bNB csr S nI nJ a b p q) * bs +
          ∑ β, cst β + 100 * (srListSolsMasked inst eyMask).card) := by
    rw [← hsig]
    unfold sr2bTotSteps
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  -- pairs part
  have hpairs : (∑ p ∈ Finset.range P, ∑ q ∈ Finset.range Q,
      (sr2bPairsSteps numR (fun u => sr2bNE csr nI a u p) (fun u => sr2bNL csr nJ b u q) : ℝ)) =
      (140 * numR + 20) * P * Q +
        50 * (∑ p ∈ Finset.range P, ∑ q ∈ Finset.range Q,
          ((sr2bPairs csr nI nJ a b p q).length : ℝ)) +
        40 * Q * ∑ u ∈ Finset.range numR, ∑ p ∈ Finset.range P, (sr2bNE csr nI a u p : ℝ) := by
    simp only [sr2bc_pairsSteps_eq]
    push_cast
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.range P) (t := Finset.range numR)]
    ring
  have hY : (∑ p ∈ Finset.range P, ∑ q ∈ Finset.range Q,
      ((sr2bPairs csr nI nJ a b p q).length : ℝ)) ≤ X :=
    (sr2bPairs_counts csr nI nJ a b hnI hnJ ha hb).2
  have hZ : (Q : ℝ) * ∑ u ∈ Finset.range numR, ∑ p ∈ Finset.range P, (sr2bNE csr nI a u p : ℝ) ≤
      X := by
    rw [hX, Fin.sum_univ_eq_sum_range (fun v => ((P : ℝ) +
        ((csr.eOff (v + 1) - csr.eOff v : ℕ) : ℝ) / a) *
      ((Q : ℝ) + ((csr.lOff ((v + 1) * numJ) - csr.lOff (v * numJ) : ℕ) : ℝ) / b)) numR,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [Finset.mem_range] at hv
    have hE := sr2bc_sumNE_le csr hnI ha hv
    have h0 : (0 : ℝ) ≤ ∑ p ∈ Finset.range P, (sr2bNE csr nI a v p : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hl : (0 : ℝ) ≤ ((csr.lOff ((v + 1) * numJ) - csr.lOff (v * numJ) : ℕ) : ℝ) / b := by
      positivity
    have hq : (0 : ℝ) ≤ Q := by positivity
    calc (Q : ℝ) * ∑ p ∈ Finset.range P, (sr2bNE csr nI a v p : ℝ)
        = (∑ p ∈ Finset.range P, (sr2bNE csr nI a v p : ℝ)) * Q := by ring
      _ ≤ ((P : ℝ) + ((csr.eOff (v + 1) - csr.eOff v : ℕ) : ℝ) / a) *
          ((Q : ℝ) + ((csr.lOff ((v + 1) * numJ) - csr.lOff (v * numJ) : ℕ) : ℝ) / b) :=
        mul_le_mul hE (by linarith) hq (by linarith)
  have hX0 : (0 : ℝ) ≤ X := Finset.sum_nonneg fun _ _ => by positivity
  rw [hTn]
  push_cast
  rw [hpairs]
  unfold sr2bPrepSteps sr2bSubSteps
  push_cast
  have m1 : (0 : ℝ) ≤ (numR : ℝ) * P := by positivity
  have m2 : (0 : ℝ) ≤ (numR : ℝ) * P * Q := by positivity
  have m3 : (0 : ℝ) ≤ (P : ℝ) * Q * (nI * nJ) := by positivity
  have m4 : (0 : ℝ) ≤ (P : ℝ) * (nI * nJ) := by positivity
  have m5 : (0 : ℝ) ≤ (P : ℝ) * Q * nI := by positivity
  have m6 : (0 : ℝ) ≤ (P : ℝ) * nI := by positivity
  have m7 : (0 : ℝ) ≤ (P : ℝ) * Q := by positivity
  have m8 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have m9 : (0 : ℝ) ≤ (numI : ℝ) := by positivity
  have m10 : (0 : ℝ) ≤ (numR : ℝ) := by positivity
  have m11 : (0 : ℝ) ≤ (csr.eOff numR : ℝ) := by positivity
  set Y := ∑ p ∈ Finset.range P, ∑ q ∈ Finset.range Q,
    ((sr2bPairs csr nI nJ a b p q).length : ℝ) with hYd
  set Z := ∑ u ∈ Finset.range numR, ∑ p ∈ Finset.range P, (sr2bNE csr nI a u p : ℝ) with hZd
  set C := ∑ β, (cst β : ℝ) with hCd
  linarith [hY, hZ, hX0]

end Cor

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage F RAM, part Z: the time budget (`ModSr2Hub2PlanQCoreFRamZTime`)

Prefix `sr2h2qcfz`. A part with time `T ≤ A·(nE + nT + 1)·(log₂ n + 1)^j`, where `nE`, `nT` are at most the
edge bound `n²·2^{⌊0.38·log₂ n⌋}` and `3A ≤ 2^22`, fits `sr2plBudget 1 j srCeilExp2Q n` once
`log₂ n ≥ 100`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The dyadic exponent `⌊L · srCeilExp2Q⌋`: `⌊2.46 L⌋ ≤ · ≤ 3L`, and the edge budget for `L ≥ 100`
(from `srCeil_dyadic`, the ceiling specification in ModSr2Params). -/
theorem sr2h2qcfz_expo_bounds (L : ℕ) :
    246 * L / 100 ≤ srDyadicExpExact L srCeilExp2Q ∧ srDyadicExpExact L srCeilExp2Q ≤ 3 * L ∧
      (100 ≤ L → 22 + (2 * (L + 1) + L * 38 / 100) ≤ srDyadicExpExact L srCeilExp2Q) :=
  srCeil_dyadic L

theorem sr2h2qcfz_edge_bud (n : ℕ) (hL : 100 ≤ Nat.log2 n) :
    2 ^ 22 * (n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100)) ≤ srExpSizeExact n srCeilExp2Q := by
  have hn : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : n ^ 2 ≤ 2 ^ (2 * (Nat.log2 n + 1)) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left hn.le 2
  unfold srExpSizeExact
  calc 2 ^ 22 * (n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100))
      ≤ 2 ^ 22 * (2 ^ (2 * (Nat.log2 n + 1)) * 2 ^ (Nat.log2 n * 38 / 100)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
    _ = 2 ^ (22 + (2 * (Nat.log2 n + 1) + Nat.log2 n * 38 / 100)) := by
        rw [pow_add, pow_add]
    _ ≤ 2 ^ srDyadicExpExact (Nat.log2 n) srCeilExp2Q :=
        Nat.pow_le_pow_right (by norm_num) ((sr2h2qcfz_expo_bounds _).2.2 hL)


end APSPResearch.Modular.SharedRows

end
end

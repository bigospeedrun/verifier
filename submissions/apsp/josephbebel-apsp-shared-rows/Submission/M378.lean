module

public import Submission.M13
public import Submission.M164
public import Submission.M187
import all Submission.M187
public import Submission.M190
public import Submission.M194
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
/-- **Stage G, the RAM half.** -/
theorem sr2h2qcg_ram_done : stub_pi% @sr2h2qcg_ram.stmt := by
  intro M hM
  obtain ⟨cP, eP, NP, CP, kP, xP, ndP, exP, hnP, hxP, h0P, h1P, hP⟩ := sr2h2qcgr_P_done M hM
  obtain ⟨cL, eL, NL, CL, kL, xL, ndL, exL, hnL, hxL, h0L, h1L, hL⟩ := sr2h2qcgr_L_done M hM
  obtain ⟨cQ, eQ, NQ, CQ, kQ, xQ, ndQ, exQ, hnQ, hxQ, h0Q, h1Q, hQ⟩ := sr2h2qcgr_Q_done M hM
  obtain ⟨cW, eW, NW, CW, kW, xW, ndW, exW, hnW, hxW, h0W, h1W, hW⟩ := sr2h2qcgr_W_done M hM
  refine ⟨sr2h2qcgrCode [cP, cL, cQ, cW] [eP, eL, eQ, eW], 0, max (max NP NL) (max NQ NW),
    CP + CL + CQ + CW + 100, kP + kL + kQ + kW, 27 / 10,
    sr2h2qcgrNeed ndP ndL ndQ ndW exP exL exQ exW, sr2h2qcgrExt exP exL exQ exW,
    sr2h2qcgr_need_poly hnP hnL hnQ hnW hxP hxL hxQ hxW, sr2h2qcgr_ext_poly hxP hxL hxQ hxW,
    by norm_num, le_rfl, ?_⟩
  intro Prog o hAt planNeed E hOk d nPools POOL_IN BASE p μ0 hpre hBASE
  intro μ TF RA RB RC RD RE RF A φ Fr ξ Tb hctx hN
  have hNw := hN.word
  have hNc := hN.cells
  have hNd := hN.depth
  have hNs := hN.space
  simp only [sr2h2qcgrNeed, List.getD_cons_zero] at hNw hNc hNd
  have hpre1 : Sr2PlanCallPre E (d + 1) nPools POOL_IN p μ0 := ⟨by omega, hpre.2⟩
  have hok : ∀ {N : ℕ}, N ≤ max (max NP NL) (max NQ NW) → Sr2PlanEnv.Ok N 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E :=
    fun hle => sr2h2qcg_envOk_mono hOk hle
  have HP := hP Prog _ (sr2h2qcgr_code_stage hAt 0 (by simp)) planNeed E
    (hok (by omega)) (d + 1) nPools POOL_IN BASE p μ0 hpre1 hBASE
  have HL := hL Prog _ (sr2h2qcgr_code_stage hAt 1 (by simp)) planNeed E
    (hok (by omega)) (d + 1) nPools POOL_IN BASE p μ0 hpre1 hBASE
  have HQ := hQ Prog _ (sr2h2qcgr_code_stage hAt 2 (by simp)) planNeed E
    (hok (by omega)) (d + 1) nPools POOL_IN BASE p μ0 hpre1 hBASE
  have HW := hW Prog _ (sr2h2qcgr_code_stage hAt 3 (by simp)) planNeed E
    (hok (by omega)) (d + 1) nPools POOL_IN BASE p μ0 hpre1 hBASE
  have hTot : 100 + sr2plBudget CP kP xP E.x.n + sr2plBudget CL kL xL E.x.n +
      sr2plBudget CQ kQ xQ E.x.n + sr2plBudget CW kW xW E.x.n ≤
      sr2plBudget (CP + CL + CQ + CW + 100) (kP + kL + kQ + kW) (27 / 10) E.x.n := by
    simp only [sr2h2qc_bud_add]
    have := sr2h2qc_bud_mono (C := CP) E.x.n (show kP ≤ kP + kL + kQ + kW by omega) h0P h1P
    have := sr2h2qc_bud_mono (C := CL) E.x.n (show kL ≤ kP + kL + kQ + kW by omega) h0L h1L
    have := sr2h2qc_bud_mono (C := CQ) E.x.n (show kQ ≤ kP + kL + kQ + kW by omega) h0Q h1Q
    have := sr2h2qc_bud_mono (C := CW) E.x.n (show kW ≤ kP + kL + kQ + kW by omega) h0W h1W
    have := sr2h2qc_bud_const 100 (kP + kL + kQ + kW) (27 / 10) E.x.n
    omega
  have hd3 : d + 3 < E.lim.depth := by omega
  have hR3 := sr2h2qcgr_raw_le (nSub := A.nSub) hOk.hRn (sr2h2qcgr_nSub_le hctx.1.1.1.1.1.2.1)
  refine Meets.of_body (sr2h2qcgr_code_body hAt) ?_
  unfold sr2h2qcgrBody
  -- P: the points
  refine sr2h2qc_stepThen (L := sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE, RF])
    (HP μ TF RA RB RC RD RE RF A φ Fr ξ Tb hctx (sr2h2qc_needOk hN
      (by simp only [sr2h2qcgrNeed]; omega) (by simp only [sr2h2qcgrNeed]; omega)
      (by simp only [sr2h2qcgrNeed]; omega)))
    (fun r1 μ1 h1 => ?_) hd3
    (by simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega)
  obtain ⟨R1, ⟨rfl, hR1a, hR1b, hk1⟩, hR1c, hPloc⟩ := h1
  rw [sr2h2qc_args_snoc]
  have hctx1 := sr2h2qcgr_ctxF_keep hctx hk1
  -- L: the bin CSRs
  refine sr2h2qc_stepThen (L := sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE, RF, R1])
    (HL μ1 TF RA RB RC RD RE RF R1 A φ Fr ξ Tb hctx1 hR1c hPloc (sr2h2qc_needOk hN
      (by simp only [sr2h2qcgrNeed]; omega) (by simp only [sr2h2qcgrNeed]; omega)
      (by simp only [sr2h2qcgrNeed]; omega)))
    (fun r2 μ2 h2 => ?_) hd3
    (by simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega)
  obtain ⟨R2, LO, LV, DN, ⟨rfl, hR2a, hR2b, hk2⟩, hLloc⟩ := h2
  rw [sr2h2qc_args_snoc]
  have hctx2 := sr2h2qcgr_ctxF_keep hctx1 fun a ha => hk2 a (by omega)
  have hPloc2 := sr2h2qc_loc_keep hPloc fun a _ h2 => hk2 a h2
  -- Q: the query sort
  refine sr2h2qc_stepThen
    (L := sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE, RF, R1, R2])
    (HQ μ2 TF RA RB RC RD RE RF R1 R2 A φ Fr ξ Tb hctx2 hR1c hR2a hPloc2 (sr2h2qc_needOk hN
      (by simp only [sr2h2qcgrNeed]; omega) (by simp only [sr2h2qcgrNeed]; omega)
      (by simp only [sr2h2qcgrNeed]; omega)))
    (fun r3 μ3 h3 => ?_) hd3
    (by simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega)
  obtain ⟨R3, ⟨rfl, hR3a, hR3b, hk3⟩, hR3c, hQloc⟩ := h3
  rw [sr2h2qc_args_snoc]
  have hctx3 := sr2h2qcgr_ctxF_keep hctx2 fun a ha => hk3 a (by omega)
  have hPloc3 := sr2h2qc_loc_keep hPloc2 fun a _ h2 => hk3 a (by omega)
  have hLloc3 := sr2h2qc_loc_keep hLloc fun a _ h2 => hk3 a h2
  -- the header values
  have hA := sr2h2qc_loc_now hctx3.1.1.1.1.1.2.2.2
  obtain ⟨SUB, SRK, ORIG, -, eSUB, -, eORIG, -, -, -⟩ := hA
  have hC := sr2h2qc_loc_now hctx3.1.1.1.2.2.2.2
  obtain ⟨FRM, DEC, eFRM, eDEC, -, -, -, -, -, -, -, ⟨ie, BIN, ROW, MID, PHI, PCL, -, -, -,
    -, -, -, -, eROW, eMID, ePHI, -⟩, -⟩ := hC
  -- W: the words
  refine sr2h2qc_stepThen
    (L := sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE, RF, R1, R2, R3])
    (HW μ3 TF RA RB RC RD RE RF R1 R2 R3 LO LV DN A φ Fr ξ Tb SUB ORIG FRM DEC ROW MID PHI
      hctx3 hR1c hR3c hPloc3 hLloc3 hQloc (by simpa using eSUB) (by simpa using eORIG) eFRM eDEC eROW eMID ePHI
      (sr2h2qc_needOk hN (by simp only [sr2h2qcgrNeed]; omega)
        (by simp only [sr2h2qcgrNeed]; omega) (by simp only [sr2h2qcgrNeed]; omega)))
    (fun r4 μ4 h4 => ?_) hd3
    (by simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega)
  obtain ⟨rfl, hR4b, wk, w0, w1, w2, wd, r0, r1, r2, r3, r4⟩ := h4
  rw [sr2h2qc_args_snoc]
  have hfr : frame (sr2h2qcArgs E nPools POOL_IN BASE
      ([RA, RB, RC, RD, RE, RF, R1, R2, R3] ++ [sr2h2qcgrIp Fr (R3 + 3)])) =
      frame [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ), (RA : ℤ), (RB : ℤ),
        (RC : ℤ), (RD : ℤ), (RE : ℤ), (RF : ℤ), (R1 : ℤ), (R2 : ℤ), (R3 : ℤ),
        ((sr2h2qcgrIp Fr (R3 + 3) : ℕ) : ℤ)] := by
    simp [sr2h2qcArgs]
  rw [hfr]
  refine Ends.set ?_ ?_ ?_
  · simp
  · simp [Expr.cost]
    simp only [sr2h2qc_args_len, List.length_cons, List.length_nil] at hTot ⊢
    omega
  have hIp : R3 + 3 ≤ sr2h2qcgrIp Fr (R3 + 3) := by
    unfold sr2h2qcgrIp sr2h2qcgrZO sr2h2qcgrYO sr2h2qcgrXO sr2h2qcgrPO; omega
  simp
  refine ⟨by omega, by unfold sr2h2qcgrExt; omega, ?_, ?_⟩
  · intro a ha h1 h2
    rw [wk a (by omega) (by omega) (by omega), hk3 a (by omega), hk2 a (by omega), hk1 a ha]
  · exact sr2h2qcgr_post_done hM hOk hpre hBASE hctx3 hR1c hR2a hR3c hPloc3 hLloc3 hQloc
      (by simpa using eSUB) (by simpa using eORIG) eFRM eDEC eROW eMID ePHI wk w0 w1 w2 wd r0 r1 r2 r3 r4
      (by omega)
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
/-- **Stage G, the bins.** -/
theorem sr2h2qc_G_done : stub_pi% @sr2h2qc_G.stmt := by
  intro M hM need_IP hIP
  obtain ⟨code, entry, N0r, C, k, e, nR, ext, hnR, hext, he0, he1, hram⟩ := sr2h2qcg_ram_done M hM
  obtain ⟨N1, W, hW, hok⟩ := sr2h2qcg_ok_done M hM need_IP hIP
  refine ⟨code, entry, max N0r N1, C, k, e, sr2h2qcgNeed nR W ext, ext,
    sr2h2qcg_need_poly hnR hW hext, hext, he0, he1, ?_⟩
  intro Prog o hat planNeed E hE d nPools POOL_IN BASE p μ0 hpre hscr μ TF RA RB RC RD RE RF A φ Fr
    ξ Tb hctx hnd
  have hR := hram Prog o hat planNeed E (sr2h2qcg_envOk_mono hE (le_max_left _ _)) d nPools
    POOL_IN BASE p μ0 hpre hscr μ TF RA RB RC RD RE RF A φ Fr ξ Tb hctx
    (hnd.mono (le_max_left _ _) (by simp only [sr2h2qcgNeed]; omega)
      (by simp only [sr2h2qcgNeed]; omega))
  refine hR.mono le_rfl ?_
  rintro r μ' ⟨RG, hr, hRF, hRG, hkeep, Ab, hPI, h0, h1, h2, h3, h4, hPE, hAE, hIn, hD, hRQ,
    hip⟩
  refine ⟨RG, hr, hRF, hRG, hkeep, Ab, hPI, h0, h1, h2, h3, h4, hPE, hAE, hIn, hD, hRQ, ?_⟩
  have hOK := hctx.1.1.1.2.2.1 ξ
  have hBd := hctx.1.1.1.2.2.2.1
  have hsub := hctx.1.1.1.1.1.2.1.horig
  have hWok : (W [E.x.n, E.x.q, E.x.K]).Ok E.lim RG (d + 3) :=
    hnd.mono (le_max_right _ _) (by simp only [sr2h2qcgNeed]; omega)
      (by simp only [sr2h2qcgNeed]; omega)
  exact hok (max N0r N1) planNeed E (le_max_right _ _) hE nPools p
    (A.sel M φ { Fr with ξ := ξ }) A.orig hOK hBd.1 hBd.2 hsub Ab RG d hWok hip
end APSPResearch.Modular.SharedRows

end
end

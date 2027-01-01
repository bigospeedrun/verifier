module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Submission.M110
public import Submission.M119
public import Submission.M13
public import Submission.M163
public import Submission.M164
public import Submission.M170
public import Submission.M173
import all Submission.M173
public import Submission.M187
import all Submission.M187
public import Submission.M193
public import Submission.M194
import all Submission.M194
public import Submission.M345
public import Submission.M347
import all Submission.M347
public import Submission.M351
public import Submission.M356
public import Submission.M364
public import Submission.M365
public import Submission.M366
public import Submission.M367
public import Submission.M39
public import Submission.M50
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
Helpers for `hCin`: `|Rdq| <= nRd`, `|SlL| <= nR nRd`, `|ColL| <= nR n` (runs are nodup subsets of `[0, n)`), `bC <= N + 1`,
and the word bound `2 (capC + capC + bC) + 2 <= word` from the layout.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A read-block list has at most `nRd` entries. -/
theorem sr2h2qcfzq_rdq_len_le (nRd : ℕ) (bl ri blk : ℕ → ℕ) (q : ℕ) :
    (sr2h2qcfcRdq nRd bl ri blk q).length ≤ nRd := by
  unfold sr2h2qcfcRdq
  rw [sr2h2qcfc_rdb_len]
  have h1 : sr2h2qcfrrLt ((sr2h2qcfcRsort nRd bl ri).map fun r => r.getD 0 0) ((blk q : ℤ) + 1) ≤ nRd := by
    unfold sr2h2qcfrrLt
    refine le_trans List.countP_le_length ?_
    rw [List.length_map]
    unfold sr2h2qcfcRsort
    rw [APSPResearch.Frontier.h2q3ngk_sorted_length]
    simp [sr2h2qcfcRdList]
  omega

/-- `|SlL| <= nR nRd`. -/
theorem sr2h2qcfzq_slL_len_le (nR nRd : ℕ) (tq : ℕ → ℤ) (blk : ℕ → ℕ) (rd : ℕ → List ℕ)
    (h : ∀ q < nR, (rd q).length ≤ nRd) : (sr2h2qcfcSlL nR tq blk rd).length ≤ nR * nRd := by
  rw [sr2h2qcfzd_slL_len]
  calc ∑ q ∈ Finset.range nR, (sr2h2qcfcSlRd tq blk rd q).length ≤ ∑ q ∈ Finset.range nR, nRd := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [Finset.mem_range] at hq
        unfold sr2h2qcfcSlRd sr2h2qcfcSlRun
        split_ifs
        · simp
        · exact h q hq
    _ = nR * nRd := by simp

/-- A nodup list of names below `n` has at most `n` entries. -/
theorem sr2h2qcfzq_nodup_len_le {n : ℕ} {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ j ∈ l, j < n) : l.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hnd]
  calc l.toFinset.card ≤ (Finset.range n).card :=
        Finset.card_le_card fun j hj => by
          rw [List.mem_toFinset] at hj; rw [Finset.mem_range]; exact hlt j hj
    _ = n := Finset.card_range n

/-- `|ColL| <= nR n` for runs that are nodup lists below `n`. -/
theorem sr2h2qcfzq_colL_len_le (nR n : ℕ) (tq : ℕ → ℤ) (run : ℕ → List ℕ)
    (h : ∀ q < nR, (run q).Nodup ∧ ∀ j ∈ run q, j < n) : (sr2h2qcfcColL nR tq run).length ≤ nR * n := by
  rw [sr2h2qcfzd_colL_len]
  calc ∑ q ∈ Finset.range nR, (run q).length ≤ ∑ q ∈ Finset.range nR, n := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [Finset.mem_range] at hq
        exact sr2h2qcfzq_nodup_len_le (h q hq).1 (h q hq).2
    _ = nR * n := by simp

/-- `bC <= N + 1`. -/
theorem sr2h2qcfzq_BC_le {E : Sr2PlanEnv} (P : Sr2hpyPar E) : sr2hpcBC P ≤ P.N + 1 := by
  rcases Nat.eq_zero_or_pos P.N with h0 | h0
  · unfold sr2hpcBC
    split_ifs with ht
    · omega
    · unfold srExpSizeExact
      have hr : 1 - srNu2 - srExchRate P.N P.e ≤ 1 := by
        have : 0 ≤ srExchRate P.N P.e := by unfold srExchRate; positivity
        have h2 : (0 : ℚ) ≤ srNu2 := by unfold srNu2; norm_num
        linarith
      have := sr2h2qcfzb_dyad_le (Nat.log2 P.N) hr
      rw [h0] at this ⊢
      simp at this
      simp [this]
  · exact le_trans (sr2h2qcfzb_BC_le P h0) (Nat.le_succ _)

/-- The word bound of C's buffers: `2 (capC + capC + bC) + 2 <= word`. -/
theorem sr2h2qcfzq_Cwb {lim : Limits} (z : Sr2h2qcfzlLay) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : lim.space = z.space) (hn4 : 4 ≤ z.n) {bC : ℕ} (hb : bC ≤ z.n + 1) :
    2 * ((z.capC + z.capC + bC : ℕ) : ℤ) + 2 ≤ lim.word := by
  have lc := z.lay_c
  have h4 : 4 * z.n ≤ z.n * z.n := Nat.mul_le_mul_right _ hn4
  have : 2 * (z.capC + z.capC + bC) + 2 ≤ z.space := by omega
  have h2 : ((2 * (z.capC + z.capC + bC) + 2 : ℕ) : ℤ) ≤ lim.space := by
    rw [hsp]; exact_mod_cast this
  push_cast at h2 ⊢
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
`sr2h2qcfzq_Pw`: from the entry bundle and P's post, the nine words `PAR + 10 tau + j` are the tuple parameters
`[tail, N, f, e, wRed, s, BR, BC, cap]` of `sr2hpcParT E lab tau` (`lab = (A.sel M phi Fr).dat.lab`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzq_Pw {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ μz μ1 : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z)
    (hzk : ∀ x, x < z.RE → μz x = μ x)
    (hP : Sr2h2qcfzpPPost z (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ) μz μ1) :
    ∀ τ < z.nT, ∀ j < 9, μ1 (z.PAR + 10 * τ + j) =
      (([if (sr2hpcParT E (A.sel M φ Fr).dat.lab τ).tail then 1 else 0, (sr2hpcParT E (A.sel M φ Fr).dat.lab τ).N,
        (sr2hpcParT E (A.sel M φ Fr).dat.lab τ).f.val, (sr2hpcParT E (A.sel M φ Fr).dat.lab τ).e,
        (sr2hpcParT E (A.sel M φ Fr).dat.lab τ).wRed, (sr2hpcParT E (A.sel M φ Fr).dat.lab τ).s,
        sr2hpcBR (sr2hpcParT E (A.sel M φ Fr).dat.lab τ), sr2hpcBC (sr2hpcParT E (A.sel M φ Fr).dat.lab τ),
        sr2hp2cCap E (sr2hpcParT E (A.sel M φ Fr).dat.lab τ)] : List ℕ).getD j 0 : ℕ) := by
  obtain ⟨⟨⟨⟨⟨hag, hAOK, hBA, hLocA⟩, hAB, hpe, hLocB⟩, hBC, hselOK, hBd, hLocC⟩, hCD, hLocD⟩, hDE, hPhase, hLocE⟩ := H.hC
  obtain ⟨EDG, CLS, lst, d0, d1, dR, -, dlen, -, hcn, hsg, dE, dC⟩ := sr2h2qcfzp_regD (A.sel M φ Fr) hLocD
  have vCLS : (μ (RC + 1)).toNat = CLS := sr2h2qcfzq_toNat d1
  have hT := H.hzT
  rw [vCLS, hcn] at hT
  have hnT : z.nT = (A.sel M φ Fr).dat.lab.nT := by exact_mod_cast hT.symm
  intro τ hτ j hj
  obtain ⟨x, hx, hw⟩ := hsg τ (by omega)
  have h1 := hP.1 τ hτ j hj
  have hCe := (sr2h2qcfzq_P H).1
  have e0 : μz ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).CLS + 2 + 2 * τ) =
      μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).CLS + 2 + 2 * τ) := hzk _ (by omega)
  rw [e0] at h1
  have e1 : (μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).CLS + 2 + 2 * τ)).toNat = x := by
    show (μ ((μ (RC + 1)).toNat + 2 + 2 * τ)).toNat = x
    rw [vCLS, hw]; simp
  rw [h1, e1]
  have e2 : (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).w = E.w := rfl
  rw [e2, H.hzn]
  have := sr2h2qcfrp_words_eq E [x]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at this
  rw [this]
  have hpar : sr2hpcParT E (A.sel M φ Fr).dat.lab τ = sr2hpcPar E [x] := by
    show sr2hpcPar E ((A.sel M φ Fr).dat.lab.sig τ) = _
    rw [hx]
  rw [hpar]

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


namespace APSPResearch.Modular.SharedRows

open Light

/-- Layout: `RD + 6 nE <= CO` (rows of R lie below `CO`, where G starts writing). -/
theorem sr2h2qcfzq_rd_CO (z : Sr2h2qcfzlLay) : z.RD + 6 * z.nE ≤ z.CO := by
  have := z.hRO; have := z.hPRJ; have := z.hBLK; have := z.hBO; have := z.hCNTR; have := z.hPCL
  have := z.hPH; have := z.hORIG; have := z.hCO
  omega

theorem sr2h2qcfzq_CNTR_CO (z : Sr2h2qcfzlLay) : z.CNTR + 2 ≤ z.CO := by
  have := z.hPCL; have := z.hPH; have := z.hORIG; have := z.hCO
  omega

theorem sr2h2qcfzq_G_low (z : Sr2h2qcfzlLay) : z.CO ≤ z.CJ ∧ z.CO ≤ z.CM ∧ z.CO ≤ z.POS := by
  have lg := z.lay_g
  have := z.hCJ; have := z.hJINV; have := z.hCM; have := z.hPOS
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
`sr2h2qcfzc3_Cin` = ZP16 `sr2h2qcfzq_Cin` for the bundle `Sr2h2qcfzc3CIn` (per-tuple `bCf τ = sr2hpcBC (sr2hpcParT E lab τ)`,
read from the P words `PAR + 10 τ + 7`). Same hypotheses as `sr2h2qcfzq_Cin` MINUS `hz7` (no store of 1 at `PAR+7` is needed any more).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The C input `hCin`.** -/
theorem sr2h2qcfzc3_Cin {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ μz μ1 μ2 μ3 : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z)
    (hn4 : 4 ≤ z.n) (hzk : ∀ x, x < z.RE → μz x = μ x)
    (ed : ℕ → ℕ → ℕ) (sb : ℕ → ℕ)
    (hDl : sr2h2qcfrrDl z.n z.nSub z.nE ed sb = sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab)
    (hAll : (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length ≤ z.nE)
    (hsbl : ∀ j, (if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0 : ℕ) < z.nSub)
    (hP : Sr2h2qcfzpPPost z (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ) μz μ1)
    (hR : Sr2h2qcfzpRPost z ed sb μ1 μ2)
    (hG : Sr2h2qcfzpGPost z E.csr.lOff (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) μ2 μ3)
    (hk3 : ∀ x, x < z.RE + 4 → μ3 x = μz x) :
    μ3 z.CNTR = ((sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length : ℤ) ∧
    (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length ≤ z.nE ∧
    Sr2h2qcfzc3CIn E.lim z (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ) μ3
      (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length
      (sr2h2qcfzdTq (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
      (sr2h2qcfzbD1 (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
      (sr2h2qcfzbD2 (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
      (sr2h2qcfzbLo E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
        (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
      (sr2h2qcfzdBk (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
      (sr2h2qcfzbRun E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
        (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
      (sr2h2qcfzdBl E) (sr2h2qcfzdRi E)
      (fun τ => sr2hpcBC (sr2hpcParT E (A.sel M φ Fr).dat.lab τ)) := by
  -- notation
  obtain ⟨hCJ', hCM', hPOS'⟩ := sr2h2qcfzq_G_low z
  have hrdCO := sr2h2qcfzq_rd_CO z
  have hCNCO := sr2h2qcfzq_CNTR_CO z
  have lg := z.lay_g
  have lr := z.lay_r
  have lc := z.lay_c
  have hsw : (E.lim.space : ℤ) ≤ E.lim.word := H.hStd.space_le
  have hsp := H.hsp
  have hnT : z.nT = (A.sel M φ Fr).dat.lab.nT := by
    obtain ⟨⟨⟨⟨⟨hag, hAOK, hBA, hLocA⟩, hAB, hpe, hLocB⟩, hBC, hselOK, hBd, hLocC⟩, hCD, hLocD⟩, hDE, hPhase, hLocE⟩ := H.hC
    obtain ⟨EDG, CLS, lst, d0, d1, dR, -, dlen, -, hcn, hsg, dE, dC⟩ := sr2h2qcfzp_regD (A.sel M φ Fr) hLocD
    have vCLS : (μ (RC + 1)).toNat = CLS := sr2h2qcfzq_toNat d1
    have hT := H.hzT
    rw [vCLS, hcn] at hT
    exact_mod_cast hT.symm
  -- rows
  have hR1 := hR.1
  rw [hDl] at hR1
  have hRows : sr2h2qcfrrRows μ3 z.RD (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab) := by
    intro k hk f hf
    rw [sr2h2qcfzp_G_below z hG hCJ' hCM' hPOS' _ (by omega)]
    exact hR1 k hk f hf
  have hcnt : μ3 z.CNTR = ((sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length : ℤ) := by
    rw [sr2h2qcfzp_G_below z hG hCJ' hCM' hPOS' _ (by omega), hR.2.2.2.2.1, hDl]
  have hpos := sr2h2qcfzc_hpos H.hOk
  have hsb' : ∀ (j : ℕ) (h : j < E.x.n), (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) j =
      (A.sub ⟨j, h⟩).val := fun j h => by simp [dif_pos h]
  have hG1 := hG.1
  have hG2 := hG.2.1
  have hG3 := hG.2.2.1
  simp only [H.hzn, H.hzSub] at hG1 hG2 hG3
  have hSeg : ∀ k < E.x.n * A.nSub, SegN μ3 (z.CJ + sr2h2qcfgPre E.csr.lOff E.x.n A.nSub
      (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) k)
      ((sr2h2qcfgCl E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
        (E.x.n * E.x.n) k).map (· % E.x.n)) := fun k hk => (hG3 k hk).1
  have hnw : (E.x.n : ℤ) ≤ E.lim.word := by
    have : z.n ≤ E.lim.space := by have := z.hCM; have := z.hJINV; omega
    rw [H.hzn] at this
    exact le_trans (by exact_mod_cast this) hsw
  have hnTw : ((A.sel M φ Fr).dat.lab.nT : ℤ) ≤ E.lim.word := by
    rw [← hnT]; exact sr2h2qcfzq_nT_w H
  have hKn : ((E.x.n * A.nSub : ℕ) : ℤ) ≤ E.lim.word := by
    have : z.n * z.nSub ≤ E.lim.space := by omega
    rw [H.hzn, H.hzSub] at this
    exact le_trans (by exact_mod_cast this) hsw
  have hbr := sr2h2qcfza_brC E A.sub Fr (A.sel M φ Fr).dat.lab E.csr.lOff
    (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) (by have h := hsbl; rwa [H.hzSub] at h) hsb' hpos
    (lim := E.lim) (μ := μ3) (RD0 := z.RD) (CO := z.CO) (CJ := z.CJ) hRows hG1 hG2 hSeg hnw hnTw hKn
  simp only [] at hbr
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19⟩ := hbr
  have hRn := H.hOk.hRn
  obtain ⟨-, sRB, sRI, -, -⟩ := sr2h2qcfzp_statrng H.hOk H.hB
  have hTC : E.ctx.TALLY_CTX + 22 ≤ z.RE := (sr2h2qcfzq_rd' H).hTCb
  have hstR : ∀ k (hk : k < E.R), μ3 (E.READ_BLK + k) = ((E.readBlk ⟨k, hk⟩).val : ℤ) ∧
      μ3 (E.READ_I + k) = ((E.readI ⟨k, hk⟩).val : ℤ) := by
    intro k hk
    obtain ⟨a1, a2, -⟩ := sr2h2qcgrp_st_R H.hOk ⟨k, hk⟩
    obtain ⟨e1, e2, -⟩ := H.hOk.hreads ⟨k, hk⟩
    simp only [] at a1 a2
    refine ⟨?_, ?_⟩
    · rw [hk3 _ (by omega), hzk _ (by omega), H.hst _ ((H.hOk.hstat _).2 (by omega))]; exact e1
    · rw [hk3 _ (by omega), hzk _ (by omega), H.hst _ ((H.hOk.hstat _).2 (by omega))]; exact e2
  have hn100 : 2 ^ 100 ≤ E.x.n := le_trans H.hN100 H.hOk.hN0
  have hnM : 4 * M ≤ E.x.n := le_trans H.hNM H.hOk.hN0
  have hqw : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n := by
    have h1 := H.hOk.hq; have h2 := H.hOk.hwinHi
    unfold srQWinLo2 at h2
    omega
  have hNle := (sr2h2qcfzb_par_le H.hM (A.sel M φ Fr) hn100 hnM hqw 0).1
  have hBm : ∀ τ < z.nT, sr2hpcBC (sr2hpcParT E (A.sel M φ Fr).dat.lab τ) ≤ E.x.n + 1 := fun τ _ => by
    have := sr2h2qcfzq_BC_le (sr2hpcParT E (A.sel M φ Fr).dat.lab τ)
    have hN := (sr2h2qcfzb_par_le H.hM (A.sel M φ Fr) hn100 hnM hqw τ).1
    omega
  have hpar7 : ∀ τ < z.nT, μ3 (z.PAR + 10 * τ + 7) =
      ((sr2hpcBC (sr2hpcParT E (A.sel M φ Fr).dat.lab τ) : ℕ) : ℤ) := fun τ hτ => by
    have e3 : μ3 (z.PAR + 10 * τ + 7) = μ2 (z.PAR + 10 * τ + 7) := by
      apply hG.2.2.2
      intro h
      have := z.hPAR; have := z.hPOS; have := z.hCM; have := z.hJINV; have := z.hCJ; have := z.hCO
      have := z.hRO; have := z.hPCL
      omega
    have e2 : μ2 (z.PAR + 10 * τ + 7) = μ1 (z.PAR + 10 * τ + 7) :=
      hR.2.2.2.2.2.2 _ (Or.inr (by have := z.hPAR; omega))
    rw [e3, e2]
    have hpw := sr2h2qcfzq_Pw H hzk hP τ hτ 7 (by norm_num)
    simpa using hpw
  have hnR : (((sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length : ℕ) : ℤ) ≤ E.lim.word := by
    have : (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length ≤ E.lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsw
  refine ⟨hcnt, hAll, ?_⟩
  unfold Sr2h2qcfzc3CIn
  simp only [H.hzn, H.hzSub, H.hzRd]
  refine ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, (by rw [hnT]; exact o10), o11, ?c12, ?c13, o12, ?c15, ?c16, ?c17, ?c18, o13, o14, o15,
    o16, o17, o18, hnR, hpar7, ?c1b, hBm, ?cw⟩
  case c12 =>
    intro k hk
    show μ3 (E.READ_BLK + k) = _
    simp only [sr2h2qcfzdBl, dif_pos hk]
    exact (hstR k hk).1
  case c13 =>
    intro k hk
    show μ3 (E.READ_I + k) = _
    simp only [sr2h2qcfzdRi, dif_pos hk]
    exact (hstR k hk).2
  case c15 =>
    have := sr2h2qcfzq_colL_len_le (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length E.x.n
      (sr2h2qcfzdTq (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
      (sr2h2qcfzbRun E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
        (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
      (fun q hq => ⟨(o19 q hq).1, fun j hj => by
        obtain ⟨h, -⟩ := ((o19 q hq).2 j).1 hj
        exact h⟩)
    calc _ ≤ _ := this
      _ ≤ z.nE * E.x.n := Nat.mul_le_mul_right _ hAll
      _ = z.capC := by rw [z.hcapC, H.hzn]
  case c16 =>
    have := sr2h2qcfzq_slL_len_le (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length E.R
      (sr2h2qcfzdTq (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
      (sr2h2qcfzdBk (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
      (sr2h2qcfcRdq E.R (sr2h2qcfzdBl E) (sr2h2qcfzdRi E)
        (sr2h2qcfzdBk (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab)))
      (fun q _ => sr2h2qcfzq_rdq_len_le _ _ _ _ q)
    calc _ ≤ _ := this
      _ ≤ z.nE * E.R := Nat.mul_le_mul_right _ hAll
      _ = z.capS := by rw [z.hcapS, H.hzRd]
  case c17 => show E.READ_BLK + E.R ≤ z.RE; omega
  case c18 => show E.READ_I + E.R ≤ z.RE; omega
  case c1b =>
    intro τ _
    exact sr2hpc_BC_pos _
  case cw =>
    have := sr2h2qcfzq_Cwb z hsw hsp hn4 (bC := z.n + 1) le_rfl
    rw [H.hzn] at this
    exact this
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
`sr2h2qcfzq_copies_in`: the source bounds `hs1 hs2 hs3` of `sr2h2qcfzp_copies`.
`sr2h2qcfzq_copies_data`: after the copies (post of `sr2h2qcfzp_copies` at the entry memory), `PCL`, `PH`, `ORIG` hold the frame classes,
the phases `xi` and the original pools.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzq_copies_in {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z) :
    (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).clsS + z.n * z.nSub ≤ z.RE ∧
    (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).PHs + z.nCls ≤ z.RE ∧
    (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).ORIGs + z.nSub ≤ z.RE := by
  obtain ⟨⟨⟨⟨⟨hag, hAOK, hBA, hLocA⟩, hAB, hpe, hLocB⟩, hBC, hselOK, hBd, hLocC⟩, hCD, hLocD⟩, hDE, hPhase, hLocE⟩ := H.hC
  have hn : 0 < E.x.n := A.hn
  have hnS : 0 < A.nSub := Fin.pos (A.sub ⟨0, hn⟩)
  have hle := sr2h2qc_ctxE_le H.hC
  have hRE := H.hRE
  obtain ⟨SUB, SRK, ORIG, a0, a1, a3, aS, aO, aR, aSUB, aORIG⟩ := sr2h2qcfzp_regA hLocA
  obtain ⟨FRM, f0, fR, fFRM, fnC, ⟨PCL, fc, -, fP⟩, -⟩ := sr2h2qcfzp_regC hn hnS hLocC
  obtain ⟨PH, e0, eR, ePH⟩ := sr2h2qcfzp_regE (E := E) (nCls := Fr.F.nCls) (ξ := ξ)
    (Fin.pos (Fr.F.cls (⟨0, hn⟩, ⟨0, hnS⟩))) hLocE
  have vORIG : (μ (BASE + 8)).toNat = ORIG := sr2h2qcfzq_toNat a3
  have vFRM : (μ RB).toNat = FRM := sr2h2qcfzq_toNat f0
  have vcls : (μ (FRM + 10)).toNat = PCL := sr2h2qcfzq_toNat fc
  have vPH : (μ RD).toNat = PH := sr2h2qcfzq_toNat e0
  refine ⟨?_, ?_, ?_⟩
  · show (μ ((μ RB).toNat + 10)).toNat + z.n * z.nSub ≤ z.RE
    rw [vFRM, vcls, H.hzn, H.hzSub]; omega
  · show (μ RD).toNat + z.nCls ≤ z.RE
    rw [vPH, H.hzCls]; omega
  · show (μ (BASE + 8)).toNat + z.nSub ≤ z.RE
    rw [vORIG, H.hzSub]; omega

/-- The contents of `PCL`, `PH`, `ORIG` after the copies. -/
theorem sr2h2qcfzq_copies_data {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ μc : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z)
    (h1 : ∀ i < z.n * z.nSub, μc (z.PCL + i) =
      μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).clsS + i))
    (h2 : ∀ i < z.nCls, μc (z.PH + i) = μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).PHs + i))
    (h3 : ∀ i < z.nSub, μc (z.ORIG + i) = μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).ORIGs + i)) :
    (∀ (v : Fin E.x.n) (a : Fin A.nSub), μc (z.PCL + (v.val * A.nSub + a.val)) = ((Fr.F.cls (v, a)).val : ℕ)) ∧
    (∀ c : Fin Fr.F.nCls, μc (z.PH + c.val) = ((ξ c.val).val : ℕ)) ∧
    (∀ s : Fin A.nSub, μc (z.ORIG + s.val) = ((A.orig s).val : ℕ)) := by
  obtain ⟨⟨⟨⟨⟨hag, hAOK, hBA, hLocA⟩, hAB, hpe, hLocB⟩, hBC, hselOK, hBd, hLocC⟩, hCD, hLocD⟩, hDE, hPhase, hLocE⟩ := H.hC
  have hn : 0 < E.x.n := A.hn
  have hnS : 0 < A.nSub := Fin.pos (A.sub ⟨0, hn⟩)
  obtain ⟨SUB, SRK, ORIG, a0, a1, a3, aS, aO, aR, aSUB, aORIG⟩ := sr2h2qcfzp_regA hLocA
  obtain ⟨FRM, f0, fR, fFRM, fnC, ⟨PCL, fc, fcls, fP⟩, -⟩ := sr2h2qcfzp_regC hn hnS hLocC
  obtain ⟨PH, e0, eR, ePH⟩ := sr2h2qcfzp_regE (E := E) (nCls := Fr.F.nCls) (ξ := ξ)
    (Fin.pos (Fr.F.cls (⟨0, hn⟩, ⟨0, hnS⟩))) hLocE
  have vORIG : (μ (BASE + 8)).toNat = ORIG := sr2h2qcfzq_toNat a3
  have vFRM : (μ RB).toNat = FRM := sr2h2qcfzq_toNat f0
  have vcls : (μ (FRM + 10)).toNat = PCL := sr2h2qcfzq_toNat fc
  have vPH : (μ RD).toNat = PH := sr2h2qcfzq_toNat e0
  have hLocE' := hLocE
  obtain ⟨PH', e0', hph⟩ := sr2h2qc_loc_now hLocE
  have hPHe : PH' = PH := by
    have := e0.symm.trans e0'
    exact_mod_cast this.symm
  subst hPHe
  refine ⟨?_, ?_, ?_⟩
  · intro v a
    have hlt : v.val * A.nSub + a.val < z.n * z.nSub := by
      rw [H.hzn, H.hzSub]
      calc v.val * A.nSub + a.val < v.val * A.nSub + A.nSub := by omega
        _ = (v.val + 1) * A.nSub := by ring
        _ ≤ E.x.n * A.nSub := Nat.mul_le_mul_right _ v.isLt
    rw [h1 _ hlt]
    show μ ((μ ((μ RB).toNat + 10)).toNat + _) = _
    rw [vFRM, vcls]
    rw [← Nat.add_assoc]; exact fcls v a
  · intro c
    rw [h2 c.val (by rw [H.hzCls]; exact c.isLt)]
    show μ ((μ RD).toNat + _) = _
    rw [vPH]
    exact hph c.val c.isLt
  · intro s
    rw [h3 s.val (by rw [H.hzSub]; exact s.isLt)]
    show μ ((μ (BASE + 8)).toNat + _) = _
    rw [vORIG]
    exact aO s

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
`sr2h2qcfzq_OBin`: from the entry bundle and a memory `μz` that agrees with the entry memory below `z.RE`, the hypotheses
`hCloc hRCle hpw hnb htw hBIN hRB7` of the chain's OB piece for the transported frame `sr2h2qcfzqCast H.hzSub.symm Fr : Sr2hpxFr E z.nSub`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzq_OBin {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ μz : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z)
    (hzk : ∀ x, x < z.RE → μz x = μ x)
    (hpw : (2 * ((Fr.F.dims.ACU ^ Fr.F.t : ℕ) : ℤ) + 2) ≤ E.lim.word)
    (hnb : (2 * (Fr.F.nBin : ℤ) + 2) ≤ E.lim.word) (htw : (Fr.F.t : ℤ) ≤ E.lim.word) :
    Sr2h2qcLoc (Sr2h2qcFrmAt (sr2h2qcfzqCast H.hzSub.symm Fr) (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RB)
      μz (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RB (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RC ∧
    (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RC ≤ z.RE ∧
    (2 * (((sr2h2qcfzqCast H.hzSub.symm Fr).F.dims.ACU ^ (sr2h2qcfzqCast H.hzSub.symm Fr).F.t : ℕ) : ℤ) + 2 ≤ E.lim.word) ∧
    (2 * ((sr2h2qcfzqCast H.hzSub.symm Fr).F.nBin : ℤ) + 2 ≤ E.lim.word) ∧
    (((sr2h2qcfzqCast H.hzSub.symm Fr).F.t : ℕ) : ℤ) ≤ E.lim.word ∧
    sr2h2qcfobBin μz (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RB + z.n * z.nSub ≤ z.RE ∧
    (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RB + 7 ≤ z.RE := by
  obtain ⟨⟨⟨⟨⟨hag, hAOK, hBA, hLocA⟩, hAB, hpe, hLocB⟩, hBC, hselOK, hBd, hLocC⟩, hCD, hLocD⟩, hDE, hPhase, hLocE⟩ := H.hC
  have hn : 0 < E.x.n := A.hn
  have hnS : 0 < A.nSub := Fin.pos (A.sub ⟨0, hn⟩)
  have hrd := sr2h2qcfzq_rd' H
  have hRC := hrd.hRCb
  have hRD := hrd.hRDb
  have hRE := H.hRE
  have hle := sr2h2qc_ctxE_le H.hC
  obtain ⟨FRM, f0, fR, fFRM, fnC, ⟨PCL, fc, -, -⟩, ⟨BIN, fb5, fbin, fBINR⟩⟩ := sr2h2qcfzp_regC hn hnS hLocC
  have hRCRE : RC ≤ z.RE := by have := hle.2.2.1; omega
  refine ⟨?_, hRCRE, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ' hag'
    rw [sr2h2qcfzqCast_at]
    exact hLocC μ' (fun a h1 h2 => by rw [hag' a h1 h2, hzk a (by omega)])
  · rw [sr2h2qcfzqCast_acu, sr2h2qcfzqCast_t]; exact hpw
  · rw [sr2h2qcfzqCast_nBin]; exact hnb
  · rw [sr2h2qcfzqCast_t]; exact htw
  · have e0 : μz RB = μ RB := hzk _ (by omega)
    have e5 : μz (FRM + 5) = μ (FRM + 5) := hzk _ (by omega)
    have hb : sr2h2qcfobBin μz RB = BIN := by
      simp only [sr2h2qcfobBin, sr2h2qcfobFrm]
      show (μz ((μz RB).toNat + 5)).toNat = BIN
      rw [e0, f0, Int.toNat_natCast, e5, fb5]; simp
    show sr2h2qcfobBin μz RB + z.n * z.nSub ≤ z.RE
    rw [hb, H.hzn, H.hzSub]
    omega
  · show RB + 7 ≤ z.RE
    omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
`sr2h2qcfzq_obsz`: for the frame `Fr` of stage C (`Fr.F = sr2h2qccF M A phi`): `t <= c0 (log n + 1)`, `ACU^t <= 2^c0 n`, `nBin <= 2^c0 n^2`, and the word
bounds `hpw hnb htw` of OB from `10^11 (n+1)^4 <= word`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzq_obsz {M : ℕ} (hM : 10 ^ 98 ≤ M) : ∃ c0 N1 : ℕ,
    ∀ (N0 : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 →
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A) (Fr : Sr2hpxFr E A.nSub), A.OK p →
      (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).pe (sr2lcDigits φ) ≤
        (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).peB → Fr.F = sr2h2qccF M A φ →
      ∀ {w : ℤ}, (10 ^ 11 * (E.x.n + 1) ^ 4 : ℤ) ≤ w →
      Fr.F.t ≤ c0 * (Nat.log2 E.x.n + 1) ∧ Fr.F.dims.ACU ^ Fr.F.t ≤ 2 ^ c0 * E.x.n ∧
      Fr.F.nBin ≤ 2 ^ c0 * (E.x.n * E.x.n) ∧
      (2 * ((Fr.F.dims.ACU ^ Fr.F.t : ℕ) : ℤ) + 2 ≤ w) ∧ (2 * (Fr.F.nBin : ℤ) + 2 ≤ w) ∧ ((Fr.F.t : ℤ) ≤ w) := by
  obtain ⟨c0, N1, hN1⟩ := sr2h2qccd_sz hM
  refine ⟨c0, max N1 (2 ^ (c0 + 2)), fun N0 planNeed E hN hOk nPools p A φ Fr hA hpe hF w hw => ?_⟩
  obtain ⟨hout, -, hacu, ht, -, -⟩ := hN1 N0 planNeed E (le_trans (le_max_left _ _) hN) hOk nPools p A φ hA hpe
  have hn : 2 ^ (c0 + 2) ≤ E.x.n := le_trans (le_trans (le_max_right _ _) hN) hOk.hN0
  rw [← hF] at hout hacu ht
  have h35 : 2 ^ (Nat.log2 E.x.n * 35 / 100) ≤ E.x.n :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.log2_self_le (by have := A.hn; omega))
  have hnOut : Fr.F.nOut ≤ E.x.n := le_trans hout h35
  have hbin : Fr.F.nBin ≤ 2 ^ c0 * (E.x.n * E.x.n) :=
    calc Fr.F.nBin ≤ Fr.F.nOut * Fr.F.dims.ACU ^ Fr.F.t := Fr.hbin
      _ ≤ E.x.n * (2 ^ c0 * E.x.n) := Nat.mul_le_mul hnOut hacu
      _ = 2 ^ c0 * (E.x.n * E.x.n) := by ring
  have hlog : Nat.log2 E.x.n + 1 ≤ E.x.n := by
    have := Nat.lt_two_pow_self (n := Nat.log2 E.x.n)
    have := Nat.log2_self_le (n := E.x.n) (by have := A.hn; omega)
    omega
  have hc : c0 < E.x.n := by
    have := Nat.lt_two_pow_self (n := c0)
    have : 2 ^ c0 ≤ 2 ^ (c0 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h4 : (4 : ℕ) * 2 ^ c0 ≤ E.x.n := by
    have : 2 ^ (c0 + 2) = 4 * 2 ^ c0 := by ring
    omega
  refine ⟨ht, hacu, hbin, ?_, ?_, ?_⟩
  all_goals
    have hq : ((E.x.n : ℤ) + 1) ^ 4 ≤ w := le_trans (by nlinarith [pow_nonneg (by positivity : (0:ℤ) ≤ (E.x.n:ℤ) + 1) 4]) hw
    have hnz : (4 : ℤ) * 2 ^ c0 ≤ E.x.n := by exact_mod_cast h4
    have hc1 : (1 : ℤ) ≤ 2 ^ c0 := one_le_pow₀ (by norm_num)
    have hnn : (0 : ℤ) ≤ E.x.n := Int.natCast_nonneg _
  · have h1 : ((Fr.F.dims.ACU ^ Fr.F.t : ℕ) : ℤ) ≤ 2 ^ c0 * E.x.n := by exact_mod_cast hacu
    nlinarith [pow_nonneg (by positivity : (0:ℤ) ≤ (E.x.n:ℤ) + 1) 4, sq_nonneg ((E.x.n : ℤ) + 1), sq_nonneg (E.x.n : ℤ), mul_nonneg hnn hnn]
  · have h1 : (Fr.F.nBin : ℤ) ≤ 2 ^ c0 * (E.x.n * E.x.n) := by exact_mod_cast hbin
    nlinarith [pow_nonneg (by positivity : (0:ℤ) ≤ (E.x.n:ℤ) + 1) 4, mul_nonneg hnn hnn, mul_nonneg (mul_nonneg hnn hnn) hnn, mul_nonneg (mul_nonneg hnn hnn) (mul_nonneg hnn hnn)]
  · have h1 : (Fr.F.t : ℤ) ≤ c0 * (Nat.log2 E.x.n + 1) := by exact_mod_cast ht
    have h2 : ((Nat.log2 E.x.n + 1 : ℕ) : ℤ) ≤ E.x.n := by exact_mod_cast hlog
    have h3 : (c0 : ℤ) ≤ E.x.n := by exact_mod_cast hc.le
    push_cast at h2
    nlinarith [pow_nonneg (by positivity : (0:ℤ) ≤ (E.x.n:ℤ) + 1) 4, mul_nonneg hnn hnn, mul_nonneg (mul_nonneg hnn hnn) hnn, mul_nonneg (mul_nonneg hnn hnn) (mul_nonneg hnn hnn)]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Copies of `sr2h2qcfzc_bodyT_le`, `sr2h2qcfzc_time_le`, `sr2h2qcfzd_c_time` where the hypothesis `capC <= sum |run|` is replaced by
`Nat.size capC <= 5 (log2 n + 1)` (`capC` enters only through `Nat.size capC`; the layout has `capC = nE * n`).
-/

namespace APSPResearch.Modular.SharedRows

set_option maxHeartbeats 1600000 in
theorem sr2h2qcfzq_bodyT_le {nT n nRd nR capC Lc Ls X L1 : ℕ} {cl sl : ℕ → ℕ}
    (hnT : nT ≤ X) (hn : n ≤ X) (hnRd : nRd ≤ X) (hnR : nR ≤ X) (hcap : Nat.size capC ≤ L1)
    (hLc : Lc ≤ X) (hLs : Ls ≤ X) (hcl : ∑ q ∈ Finset.range nR, cl q ≤ X)
    (hsl : ∑ q ∈ Finset.range nR, sl q ≤ X) (hL : Nat.log 2 X + 1 ≤ L1) (hS : Nat.size X ≤ L1) :
    sr2h2qcfcBodyT nT n nRd nR capC Lc Ls cl sl ≤ 20000 * (X + 1) * L1 ^ 2 := by
  unfold sr2h2qcfcBodyT sr2h2qcfcRbT sr2h2qcfcNchT sr2h2qcfcNchRoundT sr2h2qcfcRdRecsT
    sr2h2qcfcRdRoundT sr2h2qcfrrRoffT
  have a1 := sr2h2qcfzc_loop_le nR cl
  have a2 := sr2h2qcfzc_loopS_le nR sl
  have a3 := sr2h2qcfzc_sdo_le (nT := nT) hLc hL
  have a4 := sr2h2qcfzc_sdo_le (nT := nT) hLs hL
  have h1 : Nat.log 2 nRd + 1 ≤ L1 :=
    le_trans (Nat.add_le_add_right (Nat.log_mono_right hnRd) 1) hL
  have h2 : (nRd + 1) * (Nat.log 2 nRd + 1) ≤ (X + 1) * L1 := Nat.mul_le_mul (by omega) h1
  have hL1 : 1 ≤ L1 := by omega
  have h3 : Nat.size capC ≤ L1 := hcap
  have h4 : a1sKQT (Nat.size capC) ≤ 30 * (L1 + 1) ^ 2 := by
    unfold a1sKQT
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have h5 : nT * (a1sKQT (Nat.size capC) + 200 + 10) + 100 ≤ X * (30 * (L1 + 1) ^ 2 + 210) + 100 :=
    Nat.add_le_add_right (Nat.mul_le_mul hnT (by omega)) 100
  have h6 : (X + 1) * L1 ≥ X := by nlinarith
  have h7 : L1 ^ 2 ≥ L1 := by nlinarith
  have h8 : (L1 + 1) ^ 2 ≤ 4 * L1 ^ 2 := by nlinarith
  nlinarith [Nat.zero_le (X * L1), Nat.zero_le (X * L1 ^ 2), Nat.zero_le (L1 ^ 2)]


theorem sr2h2qcfzq_time_le {n nE nT nR nRd capC Lc Ls K k kW : ℕ} {cl sl : ℕ → ℕ}
    (hL : 100 ≤ Nat.log2 n) (hn : 1 ≤ n)
    (hE : nE ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100))
    (hT : nT ≤ K * (Nat.log2 n + 1) ^ k * 2 ^ (246 * Nat.log2 n / 100))
    (hR : nR ≤ nE) (hRd : nRd ≤ n * n)
    (hcap : Nat.size capC ≤ 5 * (Nat.log2 n + 1)) (hLc : Lc ≤ ∑ q ∈ Finset.range nR, cl q)
    (hLs : Ls ≤ ∑ q ∈ Finset.range nR, sl q)
    (hW : ∑ q ∈ Finset.range nR, cl q + ∑ q ∈ Finset.range nR, sl q ≤
      (Nat.log2 n + 1) ^ kW * srExpSizeExact n srCeilExp2Q)
    (hX : nT + nE + n * n + (∑ q ∈ Finset.range nR, cl q + ∑ q ∈ Finset.range nR, sl q) ≤ n ^ 5) :
    sr2h2qcfcBodyT nT n nRd nR capC Lc Ls cl sl ≤
      sr2plBudget (500000 * (K + 4)) (k + kW + 2) srCeilExp2Q n := by
  set lg := Nat.log2 n with hlg
  set s := srExpSizeExact n srCeilExp2Q with hs
  set Sc := ∑ q ∈ Finset.range nR, cl q
  set Ss := ∑ q ∈ Finset.range nR, sl q
  set X := nT + nE + n * n + (Sc + Ss) with hXdef
  have hn1 : n < 2 ^ (lg + 1) := Nat.lt_log2_self
  have hXlt : X < 2 ^ (5 * (lg + 1)) := by
    have : n ^ 5 < (2 ^ (lg + 1)) ^ 5 := Nat.pow_lt_pow_left hn1 (by norm_num)
    rw [← pow_mul] at this
    calc X ≤ n ^ 5 := hX
      _ < _ := by rw [mul_comm]; exact this
  have hsize : Nat.size X ≤ 5 * (lg + 1) := Nat.size_le.2 hXlt
  have hlogX : Nat.log 2 X + 1 ≤ 5 * (lg + 1) := by
    rcases Nat.eq_zero_or_pos X with h0 | h0
    · rw [h0]; simp; omega
    · have := Nat.log_lt_of_lt_pow h0.ne' hXlt
      omega
  have hbody := sr2h2qcfzq_bodyT_le (nT := nT) (n := n) (nRd := nRd) (nR := nR) (capC := capC)
    (Lc := Lc) (Ls := Ls) (X := X) (L1 := 5 * (lg + 1)) (cl := cl) (sl := sl)
    (by omega) (by nlinarith) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hlogX hsize
  refine hbody.trans ?_
  -- the budget side
  have hB : 1 ≤ n ^ 2 * 2 ^ (lg * 38 / 100) :=
    Nat.mul_pos (Nat.pow_pos hn) (Nat.two_pow_pos _)
  have hb := sr2h2qcfz_edge_bud n hL
  have h1 : n ^ 2 * 2 ^ (lg * 38 / 100) ≤ s := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hb
  have hs2 : 2 ^ (246 * lg / 100) ≤ s := by
    show _ ≤ srExpSizeExact n srCeilExp2Q
    unfold srExpSizeExact
    exact Nat.pow_le_pow_right (by norm_num) (sr2h2qcfz_expo_bounds _).1
  have hnn : n * n ≤ s := by
    have : n * n ≤ n ^ 2 * 2 ^ (lg * 38 / 100) := by
      calc n * n = n ^ 2 := by ring
        _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  set Q := (lg + 1) ^ k
  set P := (lg + 1) ^ kW
  have hQ : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have h2 : nT ≤ K * Q * s := hT.trans (Nat.mul_le_mul_left _ hs2)
  have h3 : X + 1 ≤ (K + 4) * (Q * P) * s := by
    have e1 : K * Q * s ≤ K * (Q * P) * s := by
      apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left
      exact Nat.le_mul_of_pos_right _ hP
    have e2 : P * s ≤ (Q * P) * s := by
      apply Nat.mul_le_mul_right; exact Nat.le_mul_of_pos_left _ hQ
    have e3 : s ≤ (Q * P) * s := Nat.le_mul_of_pos_left _ (by positivity)
    have e4 : nE + 1 ≤ 2 * s := by omega
    nlinarith
  unfold sr2plBudget
  have hpow : (lg + 1) ^ (k + kW + 2) = Q * P * (lg + 1) ^ 2 := by
    simp only [Q, P]; ring
  rw [hpow]
  have : 20000 * (X + 1) * (5 * (lg + 1)) ^ 2 = 500000 * (X + 1) * (lg + 1) ^ 2 := by ring
  rw [this]
  calc 500000 * (X + 1) * (lg + 1) ^ 2 ≤ 500000 * ((K + 4) * (Q * P) * s) * (lg + 1) ^ 2 := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; exact h3
    _ = _ := by ring


set_option maxHeartbeats 3200000 in
/-- **Part C time, all hypotheses of `sr2h2qcfzq_time_le` discharged.** -/
theorem sr2h2qcfzq_c_time : ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 C kk : ℕ,
    ∀ (N0 kT : ℕ) (planNeed : List ℕ → Light.Need) (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 →
    Sr2PlanEnv.Ok N0 kT planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (S : Sr2hpySel E sr2hrdD.rg M)
      (orig : Fin S.nSub → Fin nPools), Sr2hrb2Ctx M E p S orig →
    ∀ (nE capC Lc Ls : ℕ) (run : ℕ → List ℕ),
      nE ≤ E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100) →
      (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)).length ≤ nE →
      (∀ q < (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)).length,
        (run q).Nodup ∧ ∀ j, j ∈ run q ↔ sr2h2qcfzdEnN E S.sub
          ((((sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)).getD q []).getD 3 0).toNat)
          ((((sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)).getD q []).getD 4 0).toNat) j) →
      Nat.size capC ≤ 5 * (Nat.log2 E.x.n + 1) →
      Lc ≤ ∑ q ∈ Finset.range (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)).length,
        (run q).length →
      Ls ≤ ∑ q ∈ Finset.range (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)).length,
        (sr2h2qcfcSlRd (sr2h2qcfzdTq (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)))
          (sr2h2qcfzdBk (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)))
          (sr2h2qcfcRdq E.R (sr2h2qcfzdBl E) (sr2h2qcfzdRi E)
            (sr2h2qcfzdBk (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)))) q).length →
      sr2h2qcfcBodyT S.dat.lab.nT E.x.n E.R
        (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)).length capC Lc Ls
        (fun q => (run q).length)
        (fun q => (sr2h2qcfcSlRd (sr2h2qcfzdTq (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)))
          (sr2h2qcfzdBk (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)))
          (sr2h2qcfcRdq E.R (sr2h2qcfzdBl E) (sr2h2qcfzdRi E)
            (sr2h2qcfzdBk (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)))) q).length) ≤
        sr2plBudget C kk srCeilExp2Q E.x.n := by
  intro M hM
  obtain ⟨k₀, N1w, hW⟩ := sr2h2qcfzc_W_real M hM
  obtain ⟨K, kT, hNT⟩ := sr2h2qcfznt_exists (M := M) (by omega)
  obtain ⟨La, hLa⟩ := sr2h2qcfzd_polylog K kT
  obtain ⟨Lb, hLb⟩ := sr2h2qcfzd_polylog 1 (k₀ + 1)
  refine ⟨max N1w (2 ^ (max (max La Lb) 100)), 500000 * (K + 4), kT + (k₀ + 1) + 2, ?_⟩
  intro N0 kT' planNeed E hN1 h16 hOk nPools p S orig hC nE capC Lc Ls run hE hR hrun hcap hLc hLs
  have hN1w : N1w ≤ N0 := le_trans (le_max_left _ _) hN1
  have hNL : 2 ^ (max (max La Lb) 100) ≤ N0 := le_trans (le_max_right _ _) hN1
  have hn0 : N0 ≤ E.x.n := hOk.hN0
  have hn : 1 ≤ E.x.n := by omega
  have hlg : max (max La Lb) 100 ≤ Nat.log2 E.x.n :=
    (Nat.le_log2 (by omega)).2 (le_trans hNL hn0)
  have hL100 : 100 ≤ Nat.log2 E.x.n := le_trans (le_max_right _ _) hlg
  have hLa' : La ≤ Nat.log2 E.x.n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlg
  have hLb' : Lb ≤ Nat.log2 E.x.n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlg
  have hW' := hW k₀ le_rfl N0 kT' planNeed E hN1w h16 hOk nPools p S orig hC
  -- the sums
  have hcl := sr2h2qcfzd_cl_sum E S.sub S.Fr S.dat.lab hrun
  have hsl := sr2h2qcfzd_sl_sum E S.sub S.Fr S.dat.lab (n := E.x.n) (rd :=
    sr2h2qcfcRdq E.R (sr2h2qcfzdBl E) (sr2h2qcfzdRi E)
      (sr2h2qcfzdBk (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab))))
    (fun q _ => sr2h2qcfzd_rdq_le hOk _ q)
  set RDl := (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)).length with hRDl
  set Sc := ∑ q ∈ Finset.range RDl, (run q).length with hSc
  set Ss := ∑ q ∈ Finset.range RDl,
    (sr2h2qcfcSlRd (sr2h2qcfzdTq (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)))
      (sr2h2qcfzdBk (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)))
      (sr2h2qcfcRdq E.R (sr2h2qcfzdBl E) (sr2h2qcfzdRi E)
        (sr2h2qcfzdBk (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)))) q).length with hSs
  have hΛ : (((Sc + Ss : ℕ)) : ℝ) ≤ 2 * (((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ^ k₀ *
      (E.x.n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)) := by
    refine le_trans ?_ hW'
    have : Sc + Ss ≤ (∑ τ : Fin S.dat.lab.nT,
        ((sr2hpcRows E S.sub S.Fr S.dat.lab τ.val).map (sr2h2qcfzcG E S.sub)).sum) +
        E.x.n * ∑ τ : Fin S.dat.lab.nT, (sr2hp2cBlocks E S.sub S.Fr S.dat.lab τ.val).length := by
      have h1 : Sc = ∑ τ : Fin S.dat.lab.nT,
          ((sr2hpcRows E S.sub S.Fr S.dat.lab τ.val).map (sr2h2qcfzcG E S.sub)).sum := hcl
      have h2 : Ss ≤ E.x.n * ∑ τ : Fin S.dat.lab.nT,
          (sr2hp2cBlocks E S.sub S.Fr S.dat.lab τ.val).length := hsl
      omega
    exact_mod_cast this
  have hWn : Sc + Ss ≤ (Nat.log2 E.x.n + 1) ^ (k₀ + 1) * srExpSizeExact E.x.n srCeilExp2Q :=
    sr2h2qcfzd_real hn (by omega) hΛ
  have hKQ : K * (Nat.log2 E.x.n + 1) ^ kT ≤ 2 ^ Nat.log2 E.x.n := hLa _ hLa'
  have hP : (Nat.log2 E.x.n + 1) ^ (k₀ + 1) ≤ 2 ^ Nat.log2 E.x.n := by
    simpa using hLb _ hLb'
  have hT := hNT E S
  have hX : S.dat.lab.nT + nE + E.x.n * E.x.n + (Sc + Ss) ≤ E.x.n ^ 5 :=
    sr2h2qcfzd_X_le (by omega) hE hT hKQ hWn hP
  exact sr2h2qcfzq_time_le (n := E.x.n) (nE := nE) (nT := S.dat.lab.nT) (nR := RDl) (nRd := E.R)
    (capC := capC) (Lc := Lc) (Ls := Ls) (K := K) (k := kT) (kW := k₀ + 1)
    (cl := fun q => (run q).length) (sl := fun q => (sr2h2qcfcSlRd (sr2h2qcfzdTq (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)))
          (sr2h2qcfzdBk (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)))
          (sr2h2qcfcRdq E.R (sr2h2qcfzdBl E) (sr2h2qcfzdRi E)
            (sr2h2qcfzdBk (sr2h2qcfrrAll S.dat.lab.nT (sr2hpcRows E S.sub S.Fr S.dat.lab)))) q).length) hL100 hn hE hT hR hOk.hRn hcap hLc hLs hWn hX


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
DECISION (item 5, JINV). Nobody zeroes `JINV` (n words at `CJ + n n`, the scratch `hJ0` of W's input) and the entry contract says nothing about memory above `RE`.
Fix with NO new library and NO contract change: the body gets one extra statement `sr2h2qcfzqZero o` right after the copies:
`store JINV := 0 ;; Copy(n - 1, SRC = JINV, st = 0, DST = JINV + 1)` (the library `sr2h2qcfw2Copy` at `o+1+33`, stride 0 copies the zero cell). Time `O(n)`.
`sr2h2qcfzq_zero`: post `∀ j < n, μ' (JINV + j) = 0` and memory unchanged outside `[JINV, JINV + n)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Zero-fill of `JINV` (register 50), `n` = register 9. -/
def sr2h2qcfzqZero (o : ℕ) : Stmt :=
  .store (v 50) (k 0) ;; .call (o + 1 + 33) [v 9 -' k 1, v 50, k 0, v 50 +' k 1] 76 ;;
  .store (v 53 +' k 7) (k 1)

def sr2h2qcfzqZeroT (n : ℕ) : ℕ := sr2h2qcfw2CopyT n + 300

set_option maxHeartbeats 16000000 in
theorem sr2h2qcfzq_zero {o : ℕ} (hStd : Std lim) (hpl : P[o + 1 + 33]? = some sr2h2qcfw2Copy)
    (hd : d < lim.depth) {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) (hz : Sr2h2qcfzpZ lim z) :
    Ends lim P d (sr2h2qcfzqZero o) ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ⟩
      (sr2h2qcfzqZeroT z.n)
      fun σ => ∃ μ' : ℕ → ℤ, σ = ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ'⟩ ∧
        (∀ j < z.n, μ' (z.JINV + j) = 0) ∧ μ' (z.PAR + 7) = 1 ∧
        ∀ x, (x < z.JINV ∨ z.JINV + z.n ≤ x) → x ≠ z.PAR + 7 → μ' x = μ x := by
  have hsw : (lim.space : ℤ) ≤ lim.word := hStd.space_le
  have hsp : z.TJ + 5 * z.cap ≤ z.space := z.hfit
  have h2 := hrd.hsp
  have hn1 := hrd.hn1
  have hCM := z.hCM
  have sCM := hz.s_CM
  have bJ := hz.b_JINV
  have bn : (z.n : ℤ) ≤ lim.word := by
    have h : z.n ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast h) hsw
  have hn1' := hrd.hn1
  unfold sr2h2qcfzqZero sr2h2qcfzpRegs
  have hj0 : ((z.JINV : ℤ)).toNat = z.JINV := by omega
  light_store (z.JINV) (0 : ℤ) using hj0, sr2h2qcfzqZeroT, sr2h2qcfw2CopyT
  light_call (sr2h2qcfw2Copy_meets (d := d + 1) (cnt := z.n - 1) (SRC := z.JINV) (st := 0)
    (DST := z.JINV + 1) hpl (μ := Function.update μ z.JINV 0)
    (by intro i hi i' hi'; omega) (by omega) (by intro i hi; omega) hsw)
    using sr2h2qcfzqZeroT, sr2h2qcfw2CopyT with r μ1 ⟨hr, hc1, hf1⟩
  have lc := z.lay_c
  have hPJ : z.JINV + z.n ≤ z.PAR := by have := z.hPAR; have := z.hPOS; omega
  have hp7 : ((z.PAR : ℤ) + 7).toNat = z.PAR + 7 := by omega
  light_store (z.PAR + 7) (1 : ℤ) using hp7, sr2h2qcfzqZeroT, sr2h2qcfw2CopyT
  refine ⟨Function.update μ1 (z.PAR + 7) 1, ?_, ?_, ?_, ?_⟩
  · subst hr
    simp [setLocal]
  · intro j hj
    rw [Function.update_of_ne (by omega)]
    by_cases e : j = 0
    · subst e
      rw [Nat.add_zero, hf1 _ (by omega)]; simp
    · have := hc1 (j - 1) (by omega)
      rw [show z.JINV + 1 + (j - 1) = z.JINV + j by omega] at this
      rw [this]; simp
  · simp
  · intro x hx hx7
    rw [Function.update_of_ne hx7, hf1 _ (by omega), Function.update_of_ne (by omega)]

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


namespace APSPResearch.Modular.SharedRows

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Layout: `RE + 4 <= PCL`. -/
theorem sr2h2qcfzq_RE_PCL (z : Sr2h2qcfzlLay) : z.RE + 4 ≤ z.PCL := by
  have := z.hWS; have := z.hRO; have := z.hPRJ; have := z.hBLK; have := z.hBO; have := z.hRD
  have := z.hCNTR; have := z.hPCL; have := z.hRW; have := z.hLO
  omega

/-- Layout: `ORIG + nSub <= CO`, `CO <= CJ`, `CJ + n n <= JINV`, `JINV + n <= PAR`. -/
theorem sr2h2qcfzq_JINV_PAR (z : Sr2h2qcfzlLay) : z.PCL ≤ z.JINV ∧ z.JINV + z.n ≤ z.PAR := by
  have := z.hORIG; have := z.hPH; have := z.hCO; have := z.hCJ; have := z.hJINV
  have := z.hCM; have := z.hPOS; have := z.hPAR
  omega

/-- The explicit time of part C at the true witnesses (so that the time sum can bound it). -/
noncomputable def sr2h2qcfzqCT (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
    (lab : Sr2lvtLab E.x.n E.x.n nSub) (z : Sr2h2qcfzlLay) : ℕ :=
  Sr2h2qcfzpCT z (sr2h2qcfzbAll E sub Fr lab).length (sr2h2qcfzdTq (sr2h2qcfzbAll E sub Fr lab))
    (sr2h2qcfzdBk (sr2h2qcfzbAll E sub Fr lab))
    (sr2h2qcfzbRun E.csr.lOff E.x.n nSub (fun j => if h : j < E.x.n then (sub ⟨j, h⟩).val else 0)
      (sr2h2qcfzbAll E sub Fr lab))
    (sr2h2qcfzdBl E) (sr2h2qcfzdRi E) + 100

/-- **The explicit time** of the run: copies (`CopiesT + 300`), zero, then P, R, G, C, OB (each with its `+100` slack). -/
noncomputable def sr2h2qcfzqRunT (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
    (lab : Sr2lvtLab E.x.n E.x.n nSub) (z : Sr2h2qcfzlLay) : ℕ :=
  (sr2h2qcfzpCopiesT z.n z.nSub z.nCls + 300) + sr2h2qcfzqZeroT z.n +
  ((sr2h2qcfrpT z.n z.nT + 100) + (sr2h2qcfrrBodyT z.nT z.nE + 100) + (sr2h2qcfgT z.n z.nSub + 100) +
    sr2h2qcfzqCT E sub Fr lab z + (sr2h2qcfobT (E.x.n * z.nSub) Fr.F.t (Nat.size Fr.F.nBin) + 100))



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
`sr2h2qcfzc3_run` = ZP21 `sr2h2qcfzq_run` for `Sr2h2qcfzc3Pl` and the bundle `Sr2h2qcfzc3CIn/CPost` at
`bCf := fun τ => sr2hpcBC (sr2hpcParT E lab τ)`. The program text (copies ;; zero ;; P ;; R ;; G ;; C ;; OB) and the time
`sr2h2qcfzqRunT` are unchanged (the zero step is now harmless but kept so the body is the same as ZF's).
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 64000000 in
/-- **The run.** From the entry (after the prologue): copies, zero, P, R, G, C, OB. -/
theorem sr2h2qcfzc3_run {o : ℕ} {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z)
    (hl : Sr2h2qcfzc3Pl P o) (hpl : P[o + 1 + 33]? = some sr2h2qcfw2Copy) (hd : d + 5 ≤ E.lim.depth)
    (hn4 : 4 ≤ z.n)
    (hpw : (2 * ((Fr.F.dims.ACU ^ Fr.F.t : ℕ) : ℤ) + 2) ≤ E.lim.word)
    (hnb : (2 * (Fr.F.nBin : ℤ) + 2) ≤ E.lim.word) (htw : (Fr.F.t : ℤ) ≤ E.lim.word) :
    Ends E.lim P d (sr2h2qcfzpCopies o ;; sr2h2qcfzqZero o ;; sr2h2qcfzpCallP o ;; sr2h2qcfzpCallR o ;;
        sr2h2qcfzpCallG o ;; sr2h2qcfzpCallC o ;; sr2h2qcfzpCallOB o)
      ⟨frame (sr2h2qcfzpRegs z (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ)), μ⟩
      (sr2h2qcfzqRunT E A.sub Fr (A.sel M φ Fr).dat.lab z)
      fun σ => ∃ μc μz μ1 μ2 μ3 μ4 μ5 : ℕ → ℤ,
        σ = ⟨frame (sr2h2qcfzpRegs z (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ) ++ [0]), μ5⟩ ∧
        -- copies
        (∀ i < z.n * z.nSub, μc (z.PCL + i) = μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).clsS + i)) ∧
        (∀ i < z.nCls, μc (z.PH + i) = μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).PHs + i)) ∧
        (∀ i < z.nSub, μc (z.ORIG + i) = μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).ORIGs + i)) ∧
        (∀ x, (x < z.PCL ∨ z.ORIG + z.nSub ≤ x) → μc x = μ x) ∧
        -- zero
        (∀ j < z.n, μz (z.JINV + j) = 0) ∧ μz (z.PAR + 7) = 1 ∧
        (∀ x, (x < z.JINV ∨ z.JINV + z.n ≤ x) → x ≠ z.PAR + 7 → μz x = μc x) ∧
        -- P R G C OB
        Sr2h2qcfzpPPost z (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ) μz μ1 ∧
        (∃ lst : List (Sr2lcEdge E.x.n E.x.n A.nSub), z.nE = lst.length ∧
          sr2h2qcfrrDl z.n z.nSub z.nE (sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst) (sr2h2qczSb A.sub lst) =
            sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab ∧
          Sr2h2qcfzpRPost z (sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst) (sr2h2qczSb A.sub lst) μ1 μ2) ∧
        Sr2h2qcfzpGPost z E.csr.lOff (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) μ2 μ3 ∧
        μ3 z.CNTR = ((sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length : ℤ) ∧
        Sr2h2qcfzc3CIn E.lim z (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ) μ3
          (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length
          (sr2h2qcfzdTq (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzbD1 (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzbD2 (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzbLo E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
            (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzdBk (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzbRun E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
            (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzdBl E) (sr2h2qcfzdRi E)
          (fun τ => sr2hpcBC (sr2hpcParT E (A.sel M φ Fr).dat.lab τ)) ∧
        Sr2h2qcfzc3CPost z (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length
          (sr2h2qcfzdTq (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzdBk (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzbRun E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
            (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzdBl E) (sr2h2qcfzdRi E)
          (fun τ => sr2hpcBC (sr2hpcParT E (A.sel M φ Fr).dat.lab τ)) μ3 μ4 ∧
        Sr2h2qcfzpOBPost z (sr2h2qcfzqCast H.hzSub.symm Fr) μ4 μ5 := by
  have hrd := sr2h2qcfzq_rd' H
  have hz := sr2h2qcfzp_Z H.hStd z hrd.hsp hrd.hn1
  have hStd := H.hStd
  have hRP := sr2h2qcfzq_RE_PCL z
  have hJP := sr2h2qcfzq_JINV_PAR z
  have hREw := hz.hREw
  -- copies
  obtain ⟨hs1, hs2, hs3⟩ := sr2h2qcfzq_copies_in H
  have hpC := sr2h2qcfzp_copies hStd hpl (by omega : d < E.lim.depth) z _ hrd hz hs1 hs2 hs3
  light_piece hpC using sr2h2qcfzqRunT, sr2h2qcfzqZeroT with σ ⟨μc, rfl, hc1, hc2, hc3, hco⟩
  have hkc : ∀ x, x < z.RE → μc x = μ x := fun x hx => hco x (Or.inl (by omega))
  have hrdc := sr2h2qcfzp_rd_keep hrd hkc
  -- zero
  have hpZ := sr2h2qcfzq_zero hStd hpl (by omega : d < E.lim.depth) z _ hrdc hz
  light_piece hpZ using sr2h2qcfzqRunT, sr2h2qcfzqZeroT with σ ⟨μz, rfl, hz0, hz7, hzo⟩
  have hzk : ∀ x, x < z.RE → μz x = μ x := fun x hx => by
    rw [hzo x (Or.inl (by omega)) (by omega), hkc x hx]
  have hrdz := sr2h2qcfzp_rd_keep hrd hzk
  -- the data at the entry memory
  obtain ⟨lst, hnE, hed, hsb, hbd, hτ, hj, hKw, hEn, hSUBe, hDl, hBl, hAll⟩ := sr2h2qcfzq_R H
  obtain ⟨mLo, mono, loW, mSb, sbl, hLOe, hGw⟩ := sr2h2qcfzq_G H
  obtain ⟨hCe, hWn, hE⟩ := sr2h2qcfzq_P H
  have hww := sr2h2qcfzq_ww H
  obtain ⟨hCloc, hRCle, hpw', hnb', htw', hBIN, hRB7⟩ := sr2h2qcfzq_OBin (μz := μz) H hzk hpw hnb htw
  have hch := sr2h2qcfzc3_chain2 (E := E) hStd hl hd z _ hrdz hz hCe hWn hww
    (fun τ hτ' => by rw [hzk _ (by omega)]; exact hE τ hτ')
    (sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst) (sr2h2qczSb A.sub lst)
    (fun q hq f hf => by rw [hzk _ (by omega)]; exact hed q hq f hf)
    (fun q hq => by have := hj q hq; rw [hzk _ (by omega)]; exact hsb q hq)
    hbd hτ hj hKw hEn hSUBe
    E.csr.lOff (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
    (fun t ht => by rw [hzk _ (by omega)]; exact mLo t ht) mono loW
    (fun j hj' => by rw [hzk _ (by omega)]; exact mSb j hj') sbl hLOe hGw
    (sr2h2qcfzqCT E A.sub Fr (A.sel M φ Fr).dat.lab z)
    (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length
    (sr2h2qcfzdTq (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
    (sr2h2qcfzbD1 (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
    (sr2h2qcfzbD2 (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
    (sr2h2qcfzbLo E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
      (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
    (sr2h2qcfzdBk (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
    (sr2h2qcfzbRun E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
      (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
    (sr2h2qcfzdBl E) (sr2h2qcfzdRi E)
    (fun τ => sr2hpcBC (sr2hpcParT E (A.sel M φ Fr).dat.lab τ))
    (fun μ1 μ2 μ3 hP hR hG hk3 => by
      obtain ⟨c1, c2, c3⟩ := sr2h2qcfzc3_Cin (μ := μ) (μz := μz) H hn4 hzk
        (sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst) (sr2h2qczSb A.sub lst) hDl hAll sbl hP hR hG hk3
      exact ⟨c1, c2, c3, by unfold sr2h2qcfzqCT Sr2h2qcfzc3CT Sr2h2qcfzpCT; exact le_refl _⟩)
    H.hzn (sr2h2qcfzqCast H.hzSub.symm Fr) hCloc hRCle hpw' hnb' htw' hBIN hRB7
  rw [sr2h2qcfzqCast_t, sr2h2qcfzqCast_nBin] at hch
  refine Ends.pieceLast hch (fun σ h => ?_) ?_
  · obtain ⟨μ1, μ2, μ3, μ4, μ5, rfl, hP, hR, hG, h3, hCI, hC, hO⟩ := h
    exact ⟨μc, μz, μ1, μ2, μ3, μ4, μ5, rfl, hc1, hc2, hc3, hco, hz0, hz7, hzo, hP, ⟨lst, hnE, hDl, hR⟩, hG, h3, hCI, hC, hO⟩
  · light_time [sr2h2qcfzqRunT]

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
Generic list facts for `flatMap` over `range nT` (index of the `u`-th element of block `τ`, count of tags below `τ`), and
`sr2h2qcfzq_colDd`: `Dd (NSorted ColL) = sr2h2qcfcAll nT (Cols)` for the true witnesses of C.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzq_sum_range_succ {α : Type*} (f : ℕ → List α) (τ : ℕ) :
    ((List.range (τ + 1)).map fun t => (f t).length).sum =
      ((List.range τ).map fun t => (f t).length).sum + (f τ).length := by
  rw [List.range_succ, List.map_append, List.sum_append]; simp

theorem sr2h2qcfzq_sum_mono {α : Type*} (f : ℕ → List α) {a b : ℕ} (h : a ≤ b) :
    ((List.range a).map fun t => (f t).length).sum ≤ ((List.range b).map fun t => (f t).length).sum := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => rw [sr2h2qcfzq_sum_range_succ]; omega

theorem sr2h2qcfzq_flat_len {α : Type*} (f : ℕ → List α) (nT : ℕ) :
    ((List.range nT).flatMap f).length = ((List.range nT).map fun t => (f t).length).sum := by
  induction nT with
  | zero => simp
  | succ m ih =>
    rw [sr2h2qcfzq_sum_range_succ, List.range_succ, List.flatMap_append, List.length_append, ih]; simp

/-- The `u`-th element of block `τ` of a flattened list. -/
theorem sr2h2qcfzq_flat_getD {α : Type*} (f : ℕ → List α) (d : α) :
    ∀ (nT τ u : ℕ), τ < nT → u < (f τ).length →
      ((List.range nT).flatMap f).getD (((List.range τ).map fun t => (f t).length).sum + u) d = (f τ).getD u d := by
  intro nT
  induction nT with
  | zero => intro τ u h; omega
  | succ m ih =>
    intro τ u hτ hu
    rw [List.range_succ, List.flatMap_append]
    by_cases hlt : τ < m
    · have h1 := sr2h2qcfzq_sum_mono f (show τ + 1 ≤ m by omega)
      rw [sr2h2qcfzq_sum_range_succ] at h1
      have hl := sr2h2qcfzq_flat_len f m
      simp only [List.getD_eq_getElem?_getD] at ih ⊢
      rw [List.getElem?_append_left (by omega)]
      exact ih τ u hlt hu
    · have hτm : τ = m := by omega
      subst hτm
      have hl := sr2h2qcfzq_flat_len f τ
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega)]
      simp [hl]

/-- Number of tags below `τ`. -/
theorem sr2h2qcfzq_lt_all (C : ℕ → List ℕ) :
    ∀ (nT τ : ℕ), τ ≤ nT →
      sr2h2qcfrrLt ((sr2h2qcfcAll nT C).map fun r => r.getD 0 0) (τ : ℤ) =
        ((List.range τ).map fun t => (C t).length).sum := by
  intro nT
  induction nT with
  | zero => intro τ h; have : τ = 0 := by omega
            subst this; simp [sr2h2qcfcAll, sr2h2qcfrrLt]
  | succ m ih =>
    intro τ hτ
    have hsplit : sr2h2qcfcAll (m + 1) C = sr2h2qcfcAll m C ++ (C m).map (sr2h2qcfcRec m) := by
      simp [sr2h2qcfcAll, List.range_succ, List.flatMap_append]
    have htags : ∀ r ∈ sr2h2qcfcAll m C, r.getD 0 0 < (m : ℤ) := by
      intro r hr
      rw [sr2h2qcfc_mem_all] at hr
      obtain ⟨t, ht, j, -, rfl⟩ := hr
      simp [sr2h2qcfcRec]; exact_mod_cast ht
    rw [hsplit, List.map_append]
    unfold sr2h2qcfrrLt
    rw [List.countP_append]
    by_cases hle : τ ≤ m
    · have := ih τ hle
      unfold sr2h2qcfrrLt at this
      rw [this]
      have h0 : List.countP (fun t => decide (t < (τ : ℤ))) (List.map (fun r => r.getD 0 0) ((C m).map (sr2h2qcfcRec m))) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        simp only [List.map_map, List.mem_map, Function.comp] at ha
        obtain ⟨j, -, rfl⟩ := ha
        simp [sr2h2qcfcRec]; exact_mod_cast hle
      rw [h0]; rfl
    · have hτm : τ = m + 1 := by omega
      subst hτm
      have h1 : List.countP (fun t => decide (t < ((m + 1 : ℕ) : ℤ))) (List.map (fun r => r.getD 0 0) (sr2h2qcfcAll m C)) =
          (List.map (fun r => r.getD 0 0) (sr2h2qcfcAll m C)).length := by
        rw [List.countP_eq_length]
        intro a ha
        simp only [List.mem_map] at ha
        obtain ⟨r, hr, rfl⟩ := ha
        have := htags r hr
        simp only [decide_eq_true_eq]; push_cast; omega
      have h2 : List.countP (fun t => decide (t < ((m + 1 : ℕ) : ℤ))) (List.map (fun r => r.getD 0 0) ((C m).map (sr2h2qcfcRec m))) =
          (List.map (fun r => r.getD 0 0) ((C m).map (sr2h2qcfcRec m))).length := by
        rw [List.countP_eq_length]
        intro a ha
        simp only [List.map_map, List.mem_map, Function.comp] at ha
        obtain ⟨j, -, rfl⟩ := ha
        simp [sr2h2qcfcRec]
      rw [h1, h2, sr2h2qcfzq_sum_range_succ]
      simp only [List.length_map]
      have hl := sr2h2qcfzq_flat_len (fun τ => (C τ).map (sr2h2qcfcRec τ)) m
      unfold sr2h2qcfcAll
      rw [hl]
      simp

section Col

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub) (clo sb : ℕ → ℕ)

theorem sr2h2qcfzq_runq (hsbl : ∀ j, sb j < nSub)
    (hsb : ∀ (j : ℕ) (h : j < E.x.n), sb j = (sub ⟨j, h⟩).val)
    (hpos : ∀ (d1 j : ℕ) (h1 : d1 < E.x.n) (hj : j < E.x.n),
      0 < sr2h2qcfgD clo (d1 * E.x.n + j) ↔ ((rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ ⟨j, hj⟩).Nonempty)
    {q : ℕ} (hq : q < (sr2h2qcfzbAll E sub Fr lab).length) :
    (sr2h2qcfzbRun clo E.x.n nSub sb (sr2h2qcfzbAll E sub Fr lab) q).Nodup ∧
    ∀ j, j ∈ sr2h2qcfzbRun clo E.x.n nSub sb (sr2h2qcfzbAll E sub Fr lab) q ↔
      sr2h2qcfzdEnN E sub (sr2h2qcfzbD1 (sr2h2qcfzbAll E sub Fr lab) q) (sr2h2qcfzbD2 (sr2h2qcfzbAll E sub Fr lab) q) j := by
  obtain ⟨τ, hτ, x, hx, e0, e1, e3, e4, -⟩ := sr2h2qcfzb_words E sub Fr lab hq
  have := sr2h2qcfzb_run_spec E sub clo sb hsbl hsb hpos (sr2h2qcfzbD1 (sr2h2qcfzbAll E sub Fr lab) q)
    (sr2h2qcfzbD2 (sr2h2qcfzbAll E sub Fr lab) q) (by rw [e3]; exact x.2.1.isLt) (by rw [e4]; exact x.2.2.isLt)
  exact this

/-- Membership in the column emit list of C is membership in the emit list of the math layer. -/
theorem sr2h2qcfzq_colL_mem (hsbl : ∀ j, sb j < nSub)
    (hsb : ∀ (j : ℕ) (h : j < E.x.n), sb j = (sub ⟨j, h⟩).val)
    (hpos : ∀ (d1 j : ℕ) (h1 : d1 < E.x.n) (hj : j < E.x.n),
      0 < sr2h2qcfgD clo (d1 * E.x.n + j) ↔ ((rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ ⟨j, hj⟩).Nonempty)
    (y : List ℤ) :
    y ∈ sr2h2qcfcColL (sr2h2qcfzbAll E sub Fr lab).length (sr2h2qcfzdTq (sr2h2qcfzbAll E sub Fr lab))
        (sr2h2qcfzbRun clo E.x.n nSub sb (sr2h2qcfzbAll E sub Fr lab)) ↔
      y ∈ sr2h2qcfcEmit lab.nT (sr2hpcRows E sub Fr lab) (sr2h2qcfcColRun E sub) := by
  rw [sr2h2qcfc_mem_emit]
  unfold sr2h2qcfcColL
  rw [sr2h2qcfc_fm_mem]
  constructor
  · rintro ⟨q, hq, hy⟩
    unfold sr2h2qcfcColApp at hy
    rw [sr2h2qcfc_capp_mem] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    obtain ⟨τ, hτ, x, hx, e0, e1, e3, e4, -⟩ := sr2h2qcfzb_words E sub Fr lab hq
    obtain ⟨-, hrun⟩ := sr2h2qcfzq_runq E sub Fr lab clo sb hsbl hsb hpos hq
    obtain ⟨hjn, h1, h2, hen⟩ := (hrun j).1 hj
    refine ⟨τ, hτ, x, hx, j, ?_, ?_⟩
    · unfold sr2h2qcfcColRun
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      refine ⟨⟨j, hjn⟩, ?_, rfl⟩
      have h3 : (⟨sr2h2qcfzbD1 (sr2h2qcfzbAll E sub Fr lab) q, h1⟩ : Fin E.x.n) = x.2.1 := Fin.ext e3
      have h4 : (⟨sr2h2qcfzbD2 (sr2h2qcfzbAll E sub Fr lab) q, h2⟩ : Fin nSub) = x.2.2 := Fin.ext e4
      rw [h3, h4] at hen
      exact hen
    · simp only [sr2h2qcfcRecZ, sr2h2qcfcRec, e0]
  · rintro ⟨τ, hτ, x, hx, j, hj, rfl⟩
    have hmem : sr2h2qcfrrRec τ x ∈ sr2h2qcfzbAll E sub Fr lab := by
      unfold sr2h2qcfzbAll sr2h2qcfrrAll
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨τ, hτ, x, hx, rfl⟩
    obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.1 hmem
    have hget : (sr2h2qcfzbAll E sub Fr lab).getD q [] = sr2h2qcfrrRec τ x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]; simpa using hqe
    have e0 : sr2h2qcfzdTq (sr2h2qcfzbAll E sub Fr lab) q = τ := by
      simp only [sr2h2qcfzdTq, hget, sr2h2qcfrrRec]; simp
    have e3 : sr2h2qcfzbD1 (sr2h2qcfzbAll E sub Fr lab) q = x.2.1.val := by
      simp only [sr2h2qcfzbD1, hget, sr2h2qcfrrRec]; simp
    have e4 : sr2h2qcfzbD2 (sr2h2qcfzbAll E sub Fr lab) q = x.2.2.val := by
      simp only [sr2h2qcfzbD2, hget, sr2h2qcfrrRec]; simp
    obtain ⟨-, hrun⟩ := sr2h2qcfzq_runq E sub Fr lab clo sb hsbl hsb hpos hq
    refine ⟨q, hq, ?_⟩
    unfold sr2h2qcfcColApp
    rw [sr2h2qcfc_capp_mem]
    refine ⟨j, ?_, ?_⟩
    · rw [hrun]
      unfold sr2h2qcfcColRun at hj
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hj
      obtain ⟨j', hj', rfl⟩ := hj
      refine ⟨j'.isLt, by rw [e3]; exact x.2.1.isLt, by rw [e4]; exact x.2.2.isLt, ?_⟩
      have h3 : (⟨sr2h2qcfzbD1 (sr2h2qcfzbAll E sub Fr lab) q, by rw [e3]; exact x.2.1.isLt⟩ : Fin E.x.n) = x.2.1 := Fin.ext e3
      have h4 : (⟨sr2h2qcfzbD2 (sr2h2qcfzbAll E sub Fr lab) q, by rw [e4]; exact x.2.2.isLt⟩ : Fin nSub) = x.2.2 := Fin.ext e4
      rw [h3, h4]
      exact hj'
    · simp only [sr2h2qcfcRecZ, sr2h2qcfcRec, e0]

theorem sr2h2qcfzq_colDd (hsbl : ∀ j, sb j < nSub)
    (hsb : ∀ (j : ℕ) (h : j < E.x.n), sb j = (sub ⟨j, h⟩).val)
    (hpos : ∀ (d1 j : ℕ) (h1 : d1 < E.x.n) (hj : j < E.x.n),
      0 < sr2h2qcfgD clo (d1 * E.x.n + j) ↔ ((rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ ⟨j, hj⟩).Nonempty) :
    sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted
      (sr2h2qcfcColL (sr2h2qcfzbAll E sub Fr lab).length (sr2h2qcfzdTq (sr2h2qcfzbAll E sub Fr lab))
        (sr2h2qcfzbRun clo E.x.n nSub sb (sr2h2qcfzbAll E sub Fr lab)))) =
      sr2h2qcfcAll lab.nT (fun τ => (sr2hpcCols E sub Fr lab τ).map Fin.val) :=
  sr2h2qcfc_sort_dd lab.nT (sr2hpcRows E sub Fr lab) (sr2h2qcfcColRun E sub)
    (fun τ => (sr2hpcCols E sub Fr lab τ).map Fin.val) (sr2h2qcfc_cols_sorted E sub Fr lab)
    (fun τ _ j => sr2h2qcfc_cols_mem E sub Fr lab τ j) _
    (sr2h2qcfzq_colL_mem E sub Fr lab clo sb hsbl hsb hpos)

end Col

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
`sr2h2qcfzq_slDd`: `Dd (NSorted SlL) = sr2h2qcfcAll nT (Slab)` for the true witnesses of C (tags `zdTq All`, blocks `zdBk All`, reads
`sr2h2qcfcRdq E.R zdBl zdRi`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Sl

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2h2qcfzq_slabRun_mem (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) (i : ℕ) :
    i ∈ sr2h2qcfcSlabRun E x ↔ ∃ r < E.R, sr2h2qcfzdBl E r = x.1.1.val ∧ sr2h2qcfzdRi E r = i := by
  unfold sr2h2qcfcSlabRun
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r.val, r.isLt, ?_, ?_⟩
    · simp [sr2h2qcfzdBl, r.isLt, hr]
    · simp [sr2h2qcfzdRi, r.isLt]
  · rintro ⟨r, hr, h1, h2⟩
    refine ⟨⟨r, hr⟩, ?_, ?_⟩
    · apply Fin.ext
      simpa [sr2h2qcfzdBl, hr] using h1
    · simpa [sr2h2qcfzdRi, hr] using h2

/-- A skipped row has an unskipped predecessor with the same tag and block. -/
theorem sr2h2qcfzq_skip_chain (tq : ℕ → ℤ) (blk : ℕ → ℕ) :
    ∀ q, ∃ q' ≤ q, sr2h2qcfcSkB tq blk q' = false ∧ tq q' = tq q ∧ blk q' = blk q := by
  intro q
  induction q with
  | zero => exact ⟨0, le_rfl, by simp [sr2h2qcfcSkB], rfl, rfl⟩
  | succ m ih =>
    by_cases hsk : sr2h2qcfcSkB tq blk (m + 1) = true
    · simp only [sr2h2qcfcSkB, decide_eq_true_eq] at hsk
      obtain ⟨-, h1, h2⟩ := hsk
      simp only [Nat.add_sub_cancel] at h1 h2
      obtain ⟨q', hq', e1, e2, e3⟩ := ih
      exact ⟨q', by omega, e1, by rw [e2, h1], by rw [e3, h2]⟩
    · exact ⟨m + 1, le_rfl, by simpa using hsk, rfl, rfl⟩

variable (clo sb : ℕ → ℕ)

theorem sr2h2qcfzq_slL_mem (y : List ℤ) :
    y ∈ sr2h2qcfcSlL (sr2h2qcfzbAll E sub Fr lab).length (sr2h2qcfzdTq (sr2h2qcfzbAll E sub Fr lab))
        (sr2h2qcfzdBk (sr2h2qcfzbAll E sub Fr lab))
        (sr2h2qcfcRdq E.R (sr2h2qcfzdBl E) (sr2h2qcfzdRi E) (sr2h2qcfzdBk (sr2h2qcfzbAll E sub Fr lab))) ↔
      y ∈ sr2h2qcfcEmit lab.nT (sr2hpcRows E sub Fr lab) (sr2h2qcfcSlabRun E) := by
  rw [sr2h2qcfc_mem_emit]
  unfold sr2h2qcfcSlL
  rw [sr2h2qcfc_fm_mem]
  constructor
  · rintro ⟨q, hq, hy⟩
    unfold sr2h2qcfcSlApp at hy
    rw [sr2h2qcfc_capp_mem] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    obtain ⟨τ, hτ, x, hx, e0, e1, e3, e4, -⟩ := sr2h2qcfzb_words E sub Fr lab hq
    unfold sr2h2qcfcSlRd sr2h2qcfcSlRun at hi
    have hi' : i ∈ sr2h2qcfcRdq E.R (sr2h2qcfzdBl E) (sr2h2qcfzdRi E) (sr2h2qcfzdBk (sr2h2qcfzbAll E sub Fr lab)) q := by
      split_ifs at hi with hsk
      · simp at hi
      · exact hi
    unfold sr2h2qcfcRdq sr2h2qcfcRsort at hi'
    obtain ⟨r, hr, hb, hri⟩ := (sr2h2qcfc_rdb_iff _ _ _ _ _).1 hi'
    refine ⟨τ, hτ, x, hx, i, ?_, ?_⟩
    · rw [sr2h2qcfzq_slabRun_mem]
      exact ⟨r, hr, by rw [hb, e1], hri⟩
    · simp only [sr2h2qcfcRecZ, sr2h2qcfcRec, e0]
  · rintro ⟨τ, hτ, x, hx, i, hi, rfl⟩
    have hmem : sr2h2qcfrrRec τ x ∈ sr2h2qcfzbAll E sub Fr lab := by
      unfold sr2h2qcfzbAll sr2h2qcfrrAll
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨τ, hτ, x, hx, rfl⟩
    obtain ⟨q0, hq0, hqe⟩ := List.mem_iff_getElem.1 hmem
    have hget : (sr2h2qcfzbAll E sub Fr lab).getD q0 [] = sr2h2qcfrrRec τ x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq0]; simpa using hqe
    have e0 : sr2h2qcfzdTq (sr2h2qcfzbAll E sub Fr lab) q0 = τ := by
      simp only [sr2h2qcfzdTq, hget, sr2h2qcfrrRec]; simp
    have e1 : sr2h2qcfzdBk (sr2h2qcfzbAll E sub Fr lab) q0 = x.1.1.val := by
      simp only [sr2h2qcfzdBk, hget, sr2h2qcfrrRec]; simp
    obtain ⟨q, hqle, hsk, ht, hb⟩ := sr2h2qcfzq_skip_chain (sr2h2qcfzdTq (sr2h2qcfzbAll E sub Fr lab))
      (sr2h2qcfzdBk (sr2h2qcfzbAll E sub Fr lab)) q0
    refine ⟨q, by omega, ?_⟩
    unfold sr2h2qcfcSlApp
    rw [sr2h2qcfc_capp_mem]
    rw [sr2h2qcfzq_slabRun_mem] at hi
    obtain ⟨r, hr, hb', hri⟩ := hi
    refine ⟨i, ?_, ?_⟩
    · unfold sr2h2qcfcSlRd sr2h2qcfcSlRun
      rw [hsk]
      simp only [Bool.false_eq_true, ite_false]
      unfold sr2h2qcfcRdq sr2h2qcfcRsort
      exact (sr2h2qcfc_rdb_iff _ _ _ _ _).2 ⟨r, hr, by rw [hb, e1]; exact hb', hri⟩
    · simp only [sr2h2qcfcRecZ, sr2h2qcfcRec, ht, e0]

theorem sr2h2qcfzq_slDd :
    sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted
      (sr2h2qcfcSlL (sr2h2qcfzbAll E sub Fr lab).length (sr2h2qcfzdTq (sr2h2qcfzbAll E sub Fr lab))
        (sr2h2qcfzdBk (sr2h2qcfzbAll E sub Fr lab))
        (sr2h2qcfcRdq E.R (sr2h2qcfzdBl E) (sr2h2qcfzdRi E) (sr2h2qcfzdBk (sr2h2qcfzbAll E sub Fr lab))))) =
      sr2h2qcfcAll lab.nT (fun τ => (sr2hpcSlab E sub Fr lab τ).map Fin.val) :=
  sr2h2qcfc_sort_dd lab.nT (sr2hpcRows E sub Fr lab) (sr2h2qcfcSlabRun E)
    (fun τ => (sr2hpcSlab E sub Fr lab τ).map Fin.val) (sr2h2qcfc_slab_sorted E sub Fr lab)
    (fun τ _ j => sr2h2qcfc_slab_mem E sub Fr lab τ j) _
    (sr2h2qcfzq_slL_mem E sub Fr lab)

end Sl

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
`sr2h2qcfzq_ddlen_le`: the dedup sort has at most as many records as its input.
`sr2h2qcfzq_cpost`: from the post `Sr2h2qcfzpCPost` of C at the true witnesses: the `coff soff cw sw` facts of `Sr2h2qcfzkCP` (at the memory after C)
and the chunk-count words under the hypothesis per-tuple `bCf τ = sr2hpcBC (parT τ)` (ZC3's `Sr2h2qcfzc3CPost`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzq_fold_len (S acc : List (List ℤ)) :
    (S.foldl sr2h2qcfrrStep acc).length ≤ acc.length + S.length := by
  induction S generalizing acc with
  | nil => simp
  | cons x t ih =>
    rw [List.foldl_cons]
    have h := ih (sr2h2qcfrrStep acc x)
    have h2 : (sr2h2qcfrrStep acc x).length ≤ acc.length + 1 := by
      unfold sr2h2qcfrrStep
      split_ifs <;> simp
    simp only [List.length_cons]
    omega

theorem sr2h2qcfzq_ddlen_le (S : List (List ℤ)) :
    (sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted S)).length ≤ S.length := by
  unfold sr2h2qcfrrDd APSPResearch.Frontier.h2Q3NSorted
  rw [List.length_reverse]
  have := sr2h2qcfzq_fold_len (S.insertionSort fun a b => a ≤ b) []
  simpa [(List.perm_insertionSort _ S).length_eq] using this


section CPost

variable {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2h2qcfzq_C0_eq (τ : ℕ) :
    sr2h2qcfzbC0 sub Fr lab τ =
      ((List.range τ).map fun t => (((sr2hpcCols E sub Fr lab t).map Fin.val).map (sr2h2qcfcRec t)).length).sum := by
  unfold sr2h2qcfzbC0; simp

theorem sr2h2qcfzq_S0_eq (τ : ℕ) :
    sr2h2qcfzbS0 sub Fr lab τ =
      ((List.range τ).map fun t => (((sr2hpcSlab E sub Fr lab t).map Fin.val).map (sr2h2qcfcRec t)).length).sum := by
  unfold sr2h2qcfzbS0; simp

/-- Generic: the words of the sorted-set list `sr2h2qcfcAll nT C`. -/
theorem sr2h2qcfzq_all_word (C : ℕ → List ℕ) {nT τ u : ℕ} (hτ : τ < nT) (hu : u < (C τ).length) :
    ((sr2h2qcfcAll nT C).getD (((List.range τ).map fun t => ((C t).map (sr2h2qcfcRec t)).length).sum + u) []).getD 1 0
      = ((C τ)[u] : ℤ) := by
  have := sr2h2qcfzq_flat_getD (fun t => (C t).map (sr2h2qcfcRec t)) [] nT τ u hτ (by simpa using hu)
  unfold sr2h2qcfcAll
  rw [this]
  simp [List.getD_eq_getElem?_getD, hu, sr2h2qcfcRec]

theorem sr2h2qcfzq_all_idx (C : ℕ → List ℕ) {nT τ u : ℕ} (hτ : τ < nT) (hu : u < (C τ).length) :
    ((List.range τ).map fun t => ((C t).map (sr2h2qcfcRec t)).length).sum + u < (sr2h2qcfcAll nT C).length := by
  have h1 := sr2h2qcfzq_sum_mono (fun t => (C t).map (sr2h2qcfcRec t)) (show τ + 1 ≤ nT by omega)
  rw [sr2h2qcfzq_sum_range_succ] at h1
  have hl := sr2h2qcfzq_flat_len (fun t => (C t).map (sr2h2qcfcRec t)) nT
  unfold sr2h2qcfcAll
  rw [hl]
  simp only [List.length_map] at h1 ⊢
  omega


variable (clo sb : ℕ → ℕ)

set_option maxHeartbeats 8000000 in
theorem sr2h2qcfzq_cpost (z : Sr2h2qcfzlLay) (hsbl : ∀ j, sb j < nSub)
    (hsb : ∀ (j : ℕ) (h : j < E.x.n), sb j = (sub ⟨j, h⟩).val)
    (hpos : ∀ (d1 j : ℕ) (h1 : d1 < E.x.n) (hj : j < E.x.n),
      0 < sr2h2qcfgD clo (d1 * E.x.n + j) ↔ ((rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ ⟨j, hj⟩).Nonempty)
    (hnT : z.nT = lab.nT) (hRd : z.nRd = E.R) {μ3 μ4 : ℕ → ℤ}
    (hC : Sr2h2qcfzc3CPost z (sr2h2qcfzbAll E sub Fr lab).length (sr2h2qcfzdTq (sr2h2qcfzbAll E sub Fr lab))
      (sr2h2qcfzdBk (sr2h2qcfzbAll E sub Fr lab)) (sr2h2qcfzbRun clo E.x.n nSub sb (sr2h2qcfzbAll E sub Fr lab))
      (sr2h2qcfzdBl E) (sr2h2qcfzdRi E) (fun τ => sr2hpcBC (sr2hpcParT E lab τ)) μ3 μ4)
    (hcapC : (sr2h2qcfcColL (sr2h2qcfzbAll E sub Fr lab).length (sr2h2qcfzdTq (sr2h2qcfzbAll E sub Fr lab))
        (sr2h2qcfzbRun clo E.x.n nSub sb (sr2h2qcfzbAll E sub Fr lab))).length ≤ z.capC)
    (hcapS : (sr2h2qcfcSlL (sr2h2qcfzbAll E sub Fr lab).length (sr2h2qcfzdTq (sr2h2qcfzbAll E sub Fr lab))
        (sr2h2qcfzdBk (sr2h2qcfzbAll E sub Fr lab))
        (sr2h2qcfcRdq z.nRd (sr2h2qcfzdBl E) (sr2h2qcfzdRi E) (sr2h2qcfzdBk (sr2h2qcfzbAll E sub Fr lab)))).length ≤ z.capS) :
    (∀ τ ≤ lab.nT, μ4 (z.COFF + τ) = ((sr2h2qcfzbC0 sub Fr lab τ : ℕ) : ℤ)) ∧
    (∀ τ ≤ lab.nT, μ4 (z.SOFF + τ) = ((sr2h2qcfzbS0 sub Fr lab τ : ℕ) : ℤ)) ∧
    (∀ τ < lab.nT, ∀ u (hu : u < (sr2hpcCols E sub Fr lab τ).length),
      μ4 (z.CW + 6 * (sr2h2qcfzbC0 sub Fr lab τ + u) + 1) = ((sr2hpcCols E sub Fr lab τ)[u]).val ∧
      sr2h2qcfzbC0 sub Fr lab τ + u < z.capC) ∧
    (∀ τ < lab.nT, ∀ u (hu : u < (sr2hpcSlab E sub Fr lab τ).length),
      μ4 (z.SW + 6 * (sr2h2qcfzbS0 sub Fr lab τ + u) + 1) = ((sr2hpcSlab E sub Fr lab τ)[u]).val ∧
      sr2h2qcfzbS0 sub Fr lab τ + u < z.capS) ∧
    (∀ τ < lab.nT, μ4 (z.PAR + 10 * τ + 9) = (sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ)) : ℕ)) := by
  have hDc := sr2h2qcfzq_colDd E sub Fr lab clo sb hsbl hsb hpos
  have hDs := sr2h2qcfzq_slDd E sub Fr lab
  unfold Sr2h2qcfzc3CPost at hC
  rw [hRd] at hC hcapS
  obtain ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8⟩ := hC
  rw [hDc] at hC1
  rw [hDs] at hC4
  have tagC : sr2h2qcfcTags (sr2h2qcfcColL (sr2h2qcfzbAll E sub Fr lab).length (sr2h2qcfzdTq (sr2h2qcfzbAll E sub Fr lab))
        (sr2h2qcfzbRun clo E.x.n nSub sb (sr2h2qcfzbAll E sub Fr lab))) =
      (sr2h2qcfcAll lab.nT (fun τ => (sr2hpcCols E sub Fr lab τ).map Fin.val)).map (fun r => r.getD 0 0) := by
    unfold sr2h2qcfcTags; rw [hDc]
  have tagS : sr2h2qcfcTags (sr2h2qcfcSlL (sr2h2qcfzbAll E sub Fr lab).length (sr2h2qcfzdTq (sr2h2qcfzbAll E sub Fr lab))
        (sr2h2qcfzdBk (sr2h2qcfzbAll E sub Fr lab))
        (sr2h2qcfcRdq E.R (sr2h2qcfzdBl E) (sr2h2qcfzdRi E) (sr2h2qcfzdBk (sr2h2qcfzbAll E sub Fr lab)))) =
      (sr2h2qcfcAll lab.nT (fun τ => (sr2hpcSlab E sub Fr lab τ).map Fin.val)).map (fun r => r.getD 0 0) := by
    unfold sr2h2qcfcTags; rw [hDs]
  have lenC := sr2h2qcfzq_ddlen_le (sr2h2qcfcColL (sr2h2qcfzbAll E sub Fr lab).length (sr2h2qcfzdTq (sr2h2qcfzbAll E sub Fr lab))
        (sr2h2qcfzbRun clo E.x.n nSub sb (sr2h2qcfzbAll E sub Fr lab)))
  have lenS := sr2h2qcfzq_ddlen_le (sr2h2qcfcSlL (sr2h2qcfzbAll E sub Fr lab).length (sr2h2qcfzdTq (sr2h2qcfzbAll E sub Fr lab))
        (sr2h2qcfzdBk (sr2h2qcfzbAll E sub Fr lab))
        (sr2h2qcfcRdq E.R (sr2h2qcfzdBl E) (sr2h2qcfzdRi E) (sr2h2qcfzdBk (sr2h2qcfzbAll E sub Fr lab))))
  rw [hDc] at lenC
  rw [hDs] at lenS
  have hltC : ∀ τ ≤ lab.nT, sr2h2qcfrrLt ((sr2h2qcfcAll lab.nT (fun τ => (sr2hpcCols E sub Fr lab τ).map Fin.val)).map
      (fun r => r.getD 0 0)) (τ : ℤ) = sr2h2qcfzbC0 sub Fr lab τ := fun τ hτ => by
    rw [sr2h2qcfzq_lt_all _ lab.nT τ hτ, sr2h2qcfzq_C0_eq sub Fr lab τ]; simp
  have hltS : ∀ τ ≤ lab.nT, sr2h2qcfrrLt ((sr2h2qcfcAll lab.nT (fun τ => (sr2hpcSlab E sub Fr lab τ).map Fin.val)).map
      (fun r => r.getD 0 0)) (τ : ℤ) = sr2h2qcfzbS0 sub Fr lab τ := fun τ hτ => by
    rw [sr2h2qcfzq_lt_all _ lab.nT τ hτ, sr2h2qcfzq_S0_eq sub Fr lab τ]; simp
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ u hu => ?_, fun τ hτ u hu => ?_, fun τ hτ => ?_⟩
  · rw [hC2 τ (by omega), tagC, hltC τ hτ]
  · rw [hC5 τ (by omega), tagS, hltS τ hτ]
  · have hidx := sr2h2qcfzq_all_idx (fun τ => (sr2hpcCols E sub Fr lab τ).map Fin.val) hτ (by simpa using hu)
    have hw := sr2h2qcfzq_all_word (fun τ => (sr2hpcCols E sub Fr lab τ).map Fin.val) hτ (by simpa using hu)
    rw [← sr2h2qcfzq_C0_eq sub Fr lab τ] at hidx hw
    refine ⟨?_, by omega⟩
    have := hC1 _ hidx 1 (by norm_num)
    rw [this, hw]
    simp
  · have hidx := sr2h2qcfzq_all_idx (fun τ => (sr2hpcSlab E sub Fr lab τ).map Fin.val) hτ (by simpa using hu)
    have hw := sr2h2qcfzq_all_word (fun τ => (sr2hpcSlab E sub Fr lab τ).map Fin.val) hτ (by simpa using hu)
    rw [← sr2h2qcfzq_S0_eq sub Fr lab τ] at hidx hw
    refine ⟨?_, by omega⟩
    have := hC4 _ hidx 1 (by norm_num)
    rw [this, hw]
    simp
  · rw [hC7 τ (by omega), tagC]
    have h1 := hltC (τ + 1) (by omega)
    have h0 := hltC τ (by omega)
    unfold sr2h2qcfzc3NchVal sr2hpcNCh
    beta_reduce
    have hd : sr2h2qcfrrLt ((sr2h2qcfcAll lab.nT fun τ => (sr2hpcCols E sub Fr lab τ).map Fin.val).map (fun r => r.getD 0 0))
        ((τ + 1 : ℕ) : ℤ) -
        sr2h2qcfrrLt ((sr2h2qcfcAll lab.nT fun τ => (sr2hpcCols E sub Fr lab τ).map Fin.val).map (fun r => r.getD 0 0))
        (τ : ℤ) = (sr2hpcCols E sub Fr lab τ).length := by
      rw [h1, h0, sr2h2qcfzq_C0_eq sub Fr lab (τ + 1), sr2h2qcfzq_C0_eq sub Fr lab τ, sr2h2qcfzq_sum_range_succ]
      simp
    rw [hd]

end CPost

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
`sr2h2qcfzq_keep`: from the posts of P, R, G, C, OB (memories `μz μ1 μ2 μ3 μ4 μ5`), which addresses of `μ5` still hold what an earlier memory had.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzq_lay_order (z : Sr2h2qcfzlLay) :
    z.CNTR + 2 ≤ z.CO ∧ z.CO + (z.n * z.nSub + 1) ≤ z.CJ ∧ z.CJ + z.n * z.n ≤ z.JINV ∧ z.JINV + z.n ≤ z.CM ∧
    z.CM + z.n * z.n ≤ z.POS ∧ z.POS + z.n * z.nSub ≤ z.PAR ∧ z.PAR + 10 * z.nT + 8 ≤ z.RS ∧
    z.RS ≤ z.CNTS + 1 ∧ z.CNTS + 1 ≤ z.OB ∧ z.PCL ≤ z.CO ∧ z.ORIG + z.nSub = z.CO := by
  have := z.hPCL; have := z.hPH; have := z.hORIG; have := z.hCO; have := z.hCJ; have := z.hJINV
  have := z.hCM; have := z.hPOS; have := z.hPAR; have := z.hRS; have := z.hWSR; have := z.hRBO
  have := z.hCB; have := z.hWSC; have := z.hCW; have := z.hCOFF; have := z.hCNTC; have := z.hSB
  have := z.hWSS; have := z.hSW; have := z.hSOFF; have := z.hCNTS; have := z.hOB
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem sr2h2qcfzq_keep {E : Sr2PlanEnv} (z : Sr2h2qcfzlLay) {a : Sr2h2qcfzpVals}
    {ed : ℕ → ℕ → ℕ} {sb lo gsb : ℕ → ℕ} {nR : ℕ} {tq : ℕ → ℤ} {blk : ℕ → ℕ} {run : ℕ → List ℕ} {bl ri : ℕ → ℕ} {bCf : ℕ → ℕ}
    {Frc : Sr2hpxFr E z.nSub} {μz μ1 μ2 μ3 μ4 μ5 : ℕ → ℤ}
    (hP : Sr2h2qcfzpPPost z a μz μ1) (hR : Sr2h2qcfzpRPost z ed sb μ1 μ2)
    (hG : Sr2h2qcfzpGPost z lo gsb μ2 μ3) (hC : Sr2h2qcfzc3CPost z nR tq blk run bl ri bCf μ3 μ4)
    (hO : Sr2h2qcfzpOBPost z Frc μ4 μ5) :
    (∀ x, x < z.CO → μ5 x = μ2 x) ∧
    (∀ x, x < z.PAR → μ5 x = μ3 x) ∧
    (∀ x, z.PAR ≤ x → x < z.RS → (∀ τ < z.nT, x ≠ z.PAR + 10 * τ + 9) → μ5 x = μ1 x) ∧
    (∀ x, z.CNTR + 2 ≤ x → x < z.PAR → ¬ ((z.CO ≤ x ∧ x < z.CO + z.n * z.nSub + 1) ∨ (z.POS ≤ x ∧ x < z.POS + z.n * z.nSub) ∨
      (z.CJ ≤ x ∧ x < z.CJ + z.n * z.n) ∨ (z.CM ≤ x ∧ x < z.CM + z.n * z.n)) → μ5 x = μ1 x) ∧
    (∀ x, z.RS ≤ x → x < z.OB → μ5 x = μ4 x) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := sr2h2qcfzq_lay_order z
  have hw9 : ∀ x, x < z.PAR → ∀ τ < z.nT, x ≠ z.PAR + 10 * τ + 9 := fun x hx τ _ => by omega
  have k5 : ∀ x, x < z.OB → μ5 x = μ4 x := fun x hx => hO.2 x (Or.inl hx)
  have k4 : ∀ x, x < z.RS → (∀ τ < z.nT, x ≠ z.PAR + 10 * τ + 9) → μ4 x = μ3 x :=
    fun x hx h9 => hC.2.2.2.2.2.2.2 x (Or.inl hx) h9
  have k3 : ∀ x, x < z.CO → μ3 x = μ2 x := fun x hx => hG.2.2.2 x (by omega)
  have k3b : ∀ x, z.PAR ≤ x → μ3 x = μ2 x := fun x hx => hG.2.2.2 x (by omega)
  have k2 : ∀ x, z.CNTR + 2 ≤ x → μ2 x = μ1 x := fun x hx => hR.2.2.2.2.2.2 x (Or.inr hx)
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x h1 h2 h9 => ?_, fun x h1 h2 h3 => ?_, fun x h1 h2 => ?_⟩
  · rw [k5 x (by omega), k4 x (by omega) (hw9 x (by omega)), k3 x hx]
  · rw [k5 x (by omega), k4 x (by omega) (hw9 x hx)]
  · rw [k5 x (by omega), k4 x h2 h9, k3b x h1, k2 x (by omega)]
  · rw [k5 x (by omega), k4 x (by omega) (hw9 x h2), hG.2.2.2 x h3, k2 x h1]
  · exact k5 x h2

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
`sr2h2qcfzq_hcard`: `sr2h2qcfgD E.csr.lOff (d1 n + j) = |L d1 j|` (field `hcard` of `Sr2h2qcfzkIn`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzq_hcard {N0 kT : ℕ} {planNeed : List ℕ → Light.Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) (d1 j : ℕ) (h1 : d1 < E.x.n) (hj : j < E.x.n) :
    sr2h2qcfgD E.csr.lOff (d1 * E.x.n + j) = ((rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ ⟨j, hj⟩).card := by
  have hmem := E.csr.hl_mem_iff ⟨d1, h1⟩ ⟨j, hj⟩
  have hsort := E.csr.hl_sorted ⟨d1, h1⟩ ⟨j, hj⟩
  simp only [] at hmem hsort
  set lo := E.csr.lOff (d1 * E.x.n + j) with hlo
  set hi := E.csr.lOff (d1 * E.x.n + j + 1) with hhi
  have hrange : ∀ p, lo ≤ p → p < hi →
      0 ≤ E.μ2 (E.csr.L_VAL + p) ∧ E.μ2 (E.csr.L_VAL + p) < ((2 ^ E.w : ℕ) : ℤ) := by
    intro p hp1 hp2
    have hq : d1 * E.x.n + j < E.x.n * E.x.n := by
      have hn : (d1 + 1) * E.x.n ≤ E.x.n * E.x.n := Nat.mul_le_mul_right _ h1
      nlinarith
    have hmono : ∀ a b, a ≤ b → b ≤ E.x.n * E.x.n → E.csr.lOff a ≤ E.csr.lOff b := by
      intro a b hab hb
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ b hab ih => exact (ih (by omega)).trans (E.csr.hlOff_mono b (by omega))
    have hp : p < E.csr.lOff (E.x.n * E.x.n) :=
      lt_of_lt_of_le hp2 (hmono _ _ (by omega) (by omega))
    obtain ⟨h0, h2⟩ := hOk.hLR p hp
    exact ⟨h0, by exact_mod_cast h2⟩
  let g : ℕ → ZMod (2 ^ E.w) := fun p => ((E.μ2 (E.csr.L_VAL + p)).toNat : ZMod (2 ^ E.w))
  have hgval : ∀ p, lo ≤ p → p < hi → ((g p).val : ℤ) = E.μ2 (E.csr.L_VAL + p) := by
    intro p hp1 hp2
    obtain ⟨h0, h2⟩ := hrange p hp1 hp2
    show (((E.μ2 (E.csr.L_VAL + p)).toNat : ZMod (2 ^ E.w)).val : ℤ) = _
    rw [ZMod.val_natCast_of_lt]
    · exact Int.toNat_of_nonneg h0
    · have : ((E.μ2 (E.csr.L_VAL + p)).toNat : ℤ) < ((2 ^ E.w : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg h0]; exact h2
      exact_mod_cast this
  have hL : (rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ ⟨j, hj⟩ = (Finset.Ico lo hi).image g := by
    ext l
    rw [Finset.mem_image]
    constructor
    · intro hl
      obtain ⟨p, h1', h2', h3⟩ := (hmem l).1 hl
      refine ⟨p, Finset.mem_Ico.2 ⟨h1', h2'⟩, ?_⟩
      apply ZMod.val_injective
      have := hgval p h1' h2'
      omega
    · rintro ⟨p, hp, rfl⟩
      rw [Finset.mem_Ico] at hp
      refine (hmem _).2 ⟨p, hp.1, hp.2, ?_⟩
      exact (hgval p hp.1 hp.2).symm
  rw [hL, Finset.card_image_of_injOn, Nat.card_Ico]
  · unfold sr2h2qcfgD; rfl
  · intro p hp q hq hpq
    simp only [Finset.coe_Ico, Set.mem_Ico] at hp hq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hsort p q hp.1 h hq.2
      have e1 := hgval p hp.1 hp.2
      have e2 := hgval q hq.1 hq.2
      have : ((g p).val : ℤ) = (g q).val := by rw [hpq]
      omega
    · have := hsort q p hq.1 h hp.2
      have e1 := hgval p hp.1 hp.2
      have e2 := hgval q hq.1 hq.2
      have : ((g p).val : ℤ) = (g q).val := by rw [hpq]
      omega


theorem sr2h2qcfzq_nT {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z) :
    z.nT = (A.sel M φ Fr).dat.lab.nT := by
  obtain ⟨⟨⟨⟨⟨hag, hAOK, hBA, hLocA⟩, hAB, hpe, hLocB⟩, hBC, hselOK, hBd, hLocC⟩, hCD, hLocD⟩, hDE, hPhase, hLocE⟩ := H.hC
  obtain ⟨EDG, CLS, lst, d0, d1, dR, -, dlen, -, hcn, hsg, dE, dC⟩ := sr2h2qcfzp_regD (A.sel M φ Fr) hLocD
  have vCLS : (μ (RC + 1)).toNat = CLS := sr2h2qcfzq_toNat d1
  have hT := H.hzT
  rw [vCLS, hcn] at hT
  exact_mod_cast hT.symm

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
`Sr2h2qcfzqPre`: `Sr2h2qcfzkIn` (ZF) at the stage's `A.sub`, `Fr`, `lab = (A.sel M φ Fr).dat.lab`, `clo = E.csr.lOff`, `sb = (j < n ? A.sub j : 0)`, plus `hJ0 hPCL hPH hORIG`.
(`Fr` vs `{Fr with ξ := ξ}`: all K/W quantities of `Fr` are `rfl`-equal for both; `hPH` is about the stage's `ξ`.)
`sr2h2qcfzq_pre3`: from the post of the run.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def Sr2h2qcfzqPre (M : ℕ) {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (Fr : Sr2hpxFr E A.nSub) (ξ : ℕ → ZMod (2 ^ E.w)) (μ : ℕ → ℤ) (z : Sr2h2qcfzlLay) : Prop :=
  Sr2h2qcfzkIn A.sub Fr (A.sel M φ Fr).dat.lab E.lim μ z E.csr.lOff
      (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) ∧
  (∀ j < E.x.n, μ (z.JINV + j) = 0) ∧
  (∀ (v : Fin E.x.n) (a : Fin A.nSub), μ (z.PCL + (v.val * A.nSub + a.val)) = ((Fr.F.cls (v, a)).val : ℕ)) ∧
  (∀ c : Fin Fr.F.nCls, μ (z.PH + c.val) = ((ξ c.val).val : ℕ)) ∧
  (∀ s : Fin A.nSub, μ (z.ORIG + s.val) = ((A.orig s).val : ℕ))

/-- The post of `sr2h2qcfzq_run3` without the state clause. -/
def Sr2h2qcfzq3Rest {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ} {POOL_IN BASE : ℕ} {RA RB RC RD RE : ℕ}
    {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {z : Sr2h2qcfzlLay}
    (hzSub : z.nSub = A.nSub) (μ μc μz μ1 μ2 μ3 μ4 μ5 : ℕ → ℤ) : Prop :=
        -- copies
        (∀ i < z.n * z.nSub, μc (z.PCL + i) = μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).clsS + i)) ∧
        (∀ i < z.nCls, μc (z.PH + i) = μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).PHs + i)) ∧
        (∀ i < z.nSub, μc (z.ORIG + i) = μ ((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).ORIGs + i)) ∧
        (∀ x, (x < z.PCL ∨ z.ORIG + z.nSub ≤ x) → μc x = μ x) ∧
        -- zero
        (∀ j < z.n, μz (z.JINV + j) = 0) ∧ μz (z.PAR + 7) = 1 ∧
        (∀ x, (x < z.JINV ∨ z.JINV + z.n ≤ x) → x ≠ z.PAR + 7 → μz x = μc x) ∧
        -- P R G C OB
        Sr2h2qcfzpPPost z (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ) μz μ1 ∧
        (∃ lst : List (Sr2lcEdge E.x.n E.x.n A.nSub), z.nE = lst.length ∧
          sr2h2qcfrrDl z.n z.nSub z.nE (sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst) (sr2h2qczSb A.sub lst) =
            sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab ∧
          Sr2h2qcfzpRPost z (sr2h2qczEd (A.sel M φ Fr).dat.lab.etup lst) (sr2h2qczSb A.sub lst) μ1 μ2) ∧
        Sr2h2qcfzpGPost z E.csr.lOff (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) μ2 μ3 ∧
        μ3 z.CNTR = ((sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length : ℤ) ∧
        Sr2h2qcfzc3CIn E.lim z (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ) μ3
          (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length
          (sr2h2qcfzdTq (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzbD1 (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzbD2 (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzbLo E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
            (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzdBk (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzbRun E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
            (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzdBl E) (sr2h2qcfzdRi E)
          (fun τ => sr2hpcBC (sr2hpcParT E (A.sel M φ Fr).dat.lab τ)) ∧
        Sr2h2qcfzc3CPost z (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length
          (sr2h2qcfzdTq (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzdBk (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzbRun E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
            (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab))
          (sr2h2qcfzdBl E) (sr2h2qcfzdRi E)
          (fun τ => sr2hpcBC (sr2hpcParT E (A.sel M φ Fr).dat.lab τ)) μ3 μ4 ∧
        Sr2h2qcfzpOBPost z (sr2h2qcfzqCast hzSub.symm Fr) μ4 μ5

theorem sr2h2qcfzq_lay_C (z : Sr2h2qcfzlLay) :
    z.RS ≤ z.CW ∧ z.CW + 6 * z.capC ≤ z.COFF ∧ z.COFF + z.nT + 1 ≤ z.OB ∧ z.RS ≤ z.SW ∧
    z.SW + 6 * z.capS ≤ z.SOFF ∧ z.SOFF + z.nT + 1 ≤ z.OB ∧ z.RS ≤ z.COFF ∧ z.RS ≤ z.SOFF ∧
    z.PAR + 10 * z.nT + 8 ≤ z.RS ∧ z.RD + 6 * z.nE ≤ z.CO ∧
    z.RO + z.nT + 1 ≤ z.CO ∧ z.PCL + z.n * z.nSub ≤ z.CO ∧ z.PH + z.nCls ≤ z.CO := by
  have := z.hRS; have := z.hWSR; have := z.hRBO; have := z.hCB; have := z.hWSC; have := z.hCW
  have := z.hCOFF; have := z.hCNTC; have := z.hSB; have := z.hWSS; have := z.hSW; have := z.hSOFF
  have := z.hCNTS; have := z.hOB; have := z.hRD; have := z.hRO; have := z.hPRJ; have := z.hBLK
  have := z.hBO; have := z.hCNTR; have := z.hPCL; have := z.hPH; have := z.hORIG; have := z.hCO
  have := z.hWS
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega⟩

/-- Pre-bridge from the pieces of the run. -/
theorem sr2h2qcfzq_pre3 {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z)
    {μc μz μ1 μ2 μ3 μ4 μ5 : ℕ → ℤ}
    (h : Sr2h2qcfzq3Rest (M := M) (POOL_IN := POOL_IN) (BASE := BASE) (RA := RA) (RB := RB) (RC := RC) (RD := RD)
      (RE := RE) (A := A) (φ := φ) (Fr := Fr) (z := z) H.hzSub μ μc μz μ1 μ2 μ3 μ4 μ5) :
    Sr2h2qcfzqPre M A φ Fr ξ μ5 z := by
  obtain ⟨hc1, hc2, hc3, hco, hz0, hz7, hzo, hP, ⟨lst, hnE, hDl, hR⟩, hG, h3, hCI, hC, hO⟩ := h
  have hzn := H.hzn
  have hzS := H.hzSub
  have hOkk := H.hOk
  obtain ⟨k1, k2, k3, k4, k5⟩ := sr2h2qcfzq_keep z hP hR hG hC hO
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hAll⟩ := sr2h2qcfzq_R H
  obtain ⟨-, -, -, -, sbl0, -, -⟩ := sr2h2qcfzq_G H
  have sbl : ∀ j, (if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0 : ℕ) < A.nSub := fun j => by
    have := sbl0 j; rw [hzS] at this; exact this
  obtain ⟨lC1, lC2, lC3, lC4, lC5, lC6, lC7, lC8, lC9, lC10, lC11, lC12, lC13⟩ := sr2h2qcfzq_lay_C z
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := sr2h2qcfzq_lay_order z
  have hnT := sr2h2qcfzq_nT H
  have hzk : ∀ x, x < z.RE → μz x = μ x := fun x hx => by
    have := sr2h2qcfzq_RE_PCL z
    have := sr2h2qcfzq_JINV_PAR z
    rw [hzo x (Or.inl (by omega)) (by omega), hco x (Or.inl (by omega))]
  have hPw := sr2h2qcfzq_Pw H hzk hP
  have hG' := hG
  unfold Sr2h2qcfzpGPost at hG'
  rw [hzn, hzS] at hG'
  have hsbf : ∀ j (hj : j < E.x.n), (if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) = (A.sub ⟨j, hj⟩).val :=
    fun j hj => by simp [hj]
  -- chunk facts
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, -⟩ := hCI
  have hcp := sr2h2qcfzq_cpost A.sub Fr (A.sel M φ Fr).dat.lab E.csr.lOff
    (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) z sbl hsbf (sr2h2qcfzc_hpos hOkk) hnT H.hzRd hC c15 c16
  obtain ⟨pc, ps, pcw, psw, pn⟩ := hcp
  have hlt : ∀ x, x < z.OB → μ5 x = μ4 x := fun x hx => hO.2 x (Or.inl hx)
  have hword : ∀ τ < z.nT, ∀ j < 9, μ5 (z.PAR + 10 * τ + j) =
      (([if (sr2hpcParT E (A.sel M φ Fr).dat.lab τ).tail then 1 else 0, (sr2hpcParT E (A.sel M φ Fr).dat.lab τ).N,
        (sr2hpcParT E (A.sel M φ Fr).dat.lab τ).f.val, (sr2hpcParT E (A.sel M φ Fr).dat.lab τ).e,
        (sr2hpcParT E (A.sel M φ Fr).dat.lab τ).wRed, (sr2hpcParT E (A.sel M φ Fr).dat.lab τ).s,
        sr2hpcBR (sr2hpcParT E (A.sel M φ Fr).dat.lab τ), sr2hpcBC (sr2hpcParT E (A.sel M φ Fr).dat.lab τ),
        sr2hp2cCap E (sr2hpcParT E (A.sel M φ Fr).dat.lab τ)] : List ℕ).getD j 0 : ℕ) := by
    intro τ hτ j hj
    rw [k3 _ (by omega) (by omega) (fun τ' _ => by omega)]
    exact hPw τ hτ j hj
  have hnn : E.x.n * E.x.n = z.n * z.n := by rw [hzn]
  have hns : E.x.n * A.nSub = z.n * z.nSub := by rw [hzn, hzS]
  have hmid : ∀ x, z.CNTR + 2 ≤ x → (x < z.CO ∨ (z.JINV ≤ x ∧ x < z.JINV + z.n)) → μ5 x = μz x := by
    intro x hx1 hx2
    have e1 := k4 x hx1 (by omega) (by omega)
    rw [e1]
    have := hP.2 x (Or.inl (by omega))
    exact this
  have hlt : ∀ x, x < z.OB → μ5 x = μ4 x := fun x hx => hO.2 x (Or.inl hx)
  have := z.hPCL; have := z.hPH; have := z.hORIG; have := z.hCO; have := z.hJINV; have := z.hCJ; have := z.hCM
  have hlab : z.nT = (A.sel M φ Fr).dat.lab.nT := hnT
  have hAllF : (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length ≤ z.nE := hAll
  have hR1 : sr2h2qcfrrRows μ2 z.RD (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab) := hDl ▸ hR.1
  have hR2 : ∀ τ ≤ (A.sel M φ Fr).dat.lab.nT, μ2 (z.RO + τ) =
      ((sr2h2qcfrrLt ((sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).map fun r => r.getD 0 0) τ : ℕ) : ℤ) := by
    intro τ hτ
    have := hR.2.1 τ (by omega)
    rw [hDl] at this
    exact this
  -- G at μ3 (rewritten to E.x.n)
  obtain ⟨g1, g2, g3, -⟩ := hG'
  have hpreLe : ∀ k < E.x.n * A.nSub, sr2h2qcfgPre E.csr.lOff E.x.n A.nSub
      (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) k +
      (sr2h2qcfgCl E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
        (E.x.n * E.x.n) k).length ≤ E.x.n * E.x.n := by
    intro k hk
    have h1 := sr2h2qcfg_pre_succ E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) k
    have h2 := sr2h2qcfg_pre_mono E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
      (show k + 1 ≤ E.x.n * A.nSub by omega)
    unfold sr2h2qcfgCnt at h1
    omega
  refine ⟨⟨hzn, hzS, hlab, H.hsp.symm, ?_, ?_, ?_, sbl, fun j h => hsbf j h, sr2h2qcfzc_hpos hOkk,
    sr2h2qcfzq_hcard hOkk, ?_, g2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- hRD
    refine sr2h2qcfrrRows_mono hR1 (fun x h1 h2 => k1 x (by have := hAllF; omega))
  · -- hRO
    intro τ hτ
    rw [k1 _ (by omega)]
    exact hR2 τ hτ
  · exact hAllF
  · -- hCO
    intro i hi
    rw [k2 _ (by omega)]
    exact g1 i (by omega)
  · -- hSeg
    intro k hk
    have hh := hpreLe k hk
    refine Seg.congr (g3 k hk).1 (fun i hi => ?_)
    simp only [List.length_map] at hi
    exact k2 _ (by omega)
  · -- hSegM
    intro k hk
    have hh := hpreLe k hk
    refine Seg.congr (g3 k hk).2 (fun i hi => ?_)
    simp only [List.length_map] at hi
    exact k2 _ (by omega)
  · -- hCP
    refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_,
      fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ u hu => ?_, fun τ hτ u hu => ?_⟩
    · have := hword τ (by omega) 0 (by norm_num); simpa using this
    · have := hword τ (by omega) 1 (by norm_num); simpa using this
    · have := hword τ (by omega) 2 (by norm_num); simpa using this
    · have := hword τ (by omega) 3 (by norm_num); simpa using this
    · have := hword τ (by omega) 4 (by norm_num); simpa using this
    · have := hword τ (by omega) 5 (by norm_num); simpa using this
    · have := hword τ (by omega) 7 (by norm_num); simpa using this
    · rw [k5 _ (by omega) (by omega)]; exact pc τ hτ
    · rw [k5 _ (by omega) (by omega)]; exact ps τ hτ
    · obtain ⟨e, hc⟩ := pcw τ hτ u hu
      rw [k5 _ (by omega) (by omega)]; exact e
    · obtain ⟨e, hc⟩ := psw τ hτ u hu
      rw [k5 _ (by omega) (by omega)]; exact e
  · intro τ hτ; have := hword τ (by omega) 6 (by norm_num); simpa using this
  · intro τ hτ; have := hword τ (by omega) 8 (by norm_num); simpa using this
  · intro τ hτ
    rw [hlt _ (by omega)]
    exact pn τ hτ
  · -- hOB
    intro v s
    have h := H.hzSub.symm
    have := hO.1 v (Fin.cast h s)
    rw [sr2h2qcfzqCast_outer] at this
    have e1 : Fin.cast h.symm (Fin.cast h s) = s := Fin.ext rfl
    rw [e1] at this
    have e2 : z.OB + v.val * z.nSub + (Fin.cast h s).val = z.OB + v.val * A.nSub + s.val := by
      show z.OB + v.val * z.nSub + s.val = _
      rw [hzS]
    rw [e2] at this
    exact this
  · exact H.hStd.space_le
  · have := H.hWd; unfold sr2h2qcfzqWd at this; push_cast at this; exact this
  · -- hJ0
    intro j hj
    rw [hmid _ (by omega) (Or.inr ⟨by omega, by omega⟩)]
    exact hz0 j (by omega)
  · -- hPCL
    intro v a
    have h := Nat.mul_le_mul_right A.nSub (Nat.succ_le_of_lt v.isLt)
    rw [Nat.succ_mul] at h
    have := a.isLt
    rw [hmid _ (by omega) (Or.inl (by omega)), hzo _ (Or.inl (by omega)) (by omega)]
    exact (sr2h2qcfzq_copies_data H hc1 hc2 hc3).1 v a
  · -- hPH
    intro c
    have := c.isLt
    have := H.hzCls
    rw [hmid _ (by omega) (Or.inl (by omega)), hzo _ (Or.inl (by omega)) (by omega)]
    exact (sr2h2qcfzq_copies_data H hc1 hc2 hc3).2.1 c
  · -- hORIG
    intro s
    have := s.isLt
    rw [hmid _ (by omega) (Or.inl (by omega)), hzo _ (Or.inl (by omega)) (by omega)]
    exact (sr2h2qcfzq_copies_data H hc1 hc2 hc3).2.2 s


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
* `sr2h2qcfzgNeed Kc kc`: `word = sr2h2qcfzk_needWord Kc kc n`, `cells = 14 Kc (n+1)^(kc+3) + 600 (n+1)^5`, `depth = 12` (at `[n,q,K]`); `sr2h2qcfzg_need_poly`.
* `sr2h2qcfzgExt`: `4 + n^3`, `sr2h2qcfzg_ext_poly`.
* `sr2hbAt` append lemma.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2h2qcfzgNeed (Kc kc : ℕ) : List ℕ → Need
  | [n, _, _] => ⟨sr2h2qcfzk_needWord Kc kc n, 14 * Kc * (n + 1) ^ (kc + 3) + 600 * (n + 1) ^ 5, 12⟩
  | _ => ⟨0, 0, 0⟩


theorem sr2h2qcfzg_pb (s k : ℕ) (n q K : ℕ) :
    polyBound s k [n, q, K] = 2 ^ s * ((n + 1) * (q + 1) * (K + 1)) ^ k := by
  simp [polyBound, mul_assoc]

theorem sr2h2qcfzg_pow_le (n q K a k : ℕ) (h : a ≤ k) : (n + 1) ^ a ≤ ((n + 1) * (q + 1) * (K + 1)) ^ k := by
  calc (n + 1) ^ a ≤ (n + 1) ^ k := Nat.pow_le_pow_right (by omega) h
    _ ≤ _ := Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (q * K), Nat.zero_le (n * q), Nat.zero_le (n*K), Nat.zero_le (n*q*K)]) k

set_option linreal false in
theorem sr2h2qcfzg_need_poly (Kc kc : ℕ) : PolyNeedN (sr2h2qcfzgNeed Kc kc) := by
  refine ⟨11 + 11 + 7 + Nat.log2 (Kc + 1) + 12 + Kc * 0 + 14 * Kc + 600 + 10 ^ 11 * (Kc + 2) + 20, 7 + kc + 3 + 5 + 12, ?_⟩
  intro ps
  match ps with
  | [] => simp [sr2h2qcfzgNeed]
  | [a] => simp [sr2h2qcfzgNeed]
  | [a, b] => simp [sr2h2qcfzgNeed]
  | [n, q, K] =>
    rw [sr2h2qcfzg_pb]
    simp only [sr2h2qcfzgNeed, sr2h2qcfzk_needWord]
    set P := (n + 1) * (q + 1) * (K + 1) with hP
    have hP1 : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have a7 : (n + 1) ^ 7 ≤ P ^ (7 + kc + 3 + 5 + 12) := sr2h2qcfzg_pow_le n q K _ _ (by omega)
    have a3 : (n + 1) ^ (kc + 3) ≤ P ^ (7 + kc + 3 + 5 + 12) := sr2h2qcfzg_pow_le n q K _ _ (by omega)
    have a5 : (n + 1) ^ 5 ≤ P ^ (7 + kc + 3 + 5 + 12) := sr2h2qcfzg_pow_le n q K _ _ (by omega)
    have a0 : 1 ≤ P ^ (7 + kc + 3 + 5 + 12) := Nat.one_le_pow _ _ hP1
    have hs : (2 : ℕ) ^ (11 + 11 + 7 + Nat.log2 (Kc + 1) + 12 + Kc * 0 + 14 * Kc + 600 + 10 ^ 11 * (Kc + 2) + 20) ≥
        10 ^ 11 * (Kc + 2) + 14 * Kc + 600 + 20 := by
      have := Nat.lt_two_pow_self (n := 10 ^ 11 * (Kc + 2) + 14 * Kc + 600 + 20)
      refine le_trans this.le (Nat.pow_le_pow_right (by norm_num) (by omega))
    generalize (2 : ℕ) ^ (11 + 11 + 7 + Nat.log2 (Kc + 1) + 12 + Kc * 0 + 14 * Kc + 600 + 10 ^ 11 * (Kc + 2) + 20) = S at *
    generalize P ^ (7 + kc + 3 + 5 + 12) = Q at *
    generalize (n + 1) ^ 7 = u at *
    generalize (n + 1) ^ (kc + 3) = v at *
    generalize (n + 1) ^ 5 = w at *
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [Nat.mul_le_mul hs a0, Nat.mul_le_mul_left Kc a3, Nat.mul_le_mul_left (10 ^ 11) a7]
    · nlinarith [Nat.mul_le_mul hs a0, Nat.mul_le_mul_left Kc a3]
    · nlinarith [Nat.mul_le_mul hs a0]
  | _ :: _ :: _ :: _ :: _ => simp [sr2h2qcfzgNeed]


theorem sr2hbAt_append {P : Program} {o : ℕ} {l1 l2 : List Stmt} (h : sr2hbAt P o (l1 ++ l2)) :
    sr2hbAt P o l1 ∧ sr2hbAt P (o + l1.length) l2 := by
  constructor
  · intro k hk
    have := h k (by simp; omega)
    rw [List.getElem_append_left hk] at this
    exact this
  · intro k hk
    have := h (l1.length + k) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at this
    simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using this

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
`sr2h2qcfzg_C0_le : sr2h2qcfzbC0 sub Fr lab τ ≤ sr2h2qcfzkRo sub Fr lab τ * n` and
`sr2h2qcfzg_S0_le : sr2h2qcfzbS0 sub Fr lab τ ≤ sr2h2qcfzkRo sub Fr lab τ * E.R`
(with `Ro nT = |All| ≤ nE` these give `hcapC : C0 ≤ nE * n`, `hcapS : S0 ≤ nE * nRd`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section G5

variable {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2h2qcfzg_cols_len (τ : ℕ) : (sr2hpcCols E sub Fr lab τ).length ≤ (sr2hpcRows E sub Fr lab τ).length * E.x.n := by
  rcases Nat.eq_zero_or_pos (sr2hpcRows E sub Fr lab τ).length with h | h
  · have : sr2hpcRows E sub Fr lab τ = [] := List.length_eq_zero_iff.1 h
    unfold sr2hpcCols
    rw [this]; simp
  · unfold sr2hpcCols
    calc _ ≤ (List.finRange E.x.n).length := List.length_filter_le _ _
      _ = E.x.n := by simp
      _ ≤ _ := Nat.le_mul_of_pos_left _ h

theorem sr2h2qcfzg_slab_len (τ : ℕ) : (sr2hpcSlab E sub Fr lab τ).length ≤ (sr2hpcRows E sub Fr lab τ).length * E.R := by
  classical
  have hnd : (sr2hpcSlab E sub Fr lab τ).Nodup := (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : (sr2hpcSlab E sub Fr lab τ).toFinset ⊆
      ((sr2hpcRows E sub Fr lab τ).toFinset ×ˢ (Finset.univ : Finset (Fin E.R))).image (fun xr => E.readI xr.2) := by
    intro i hi
    rw [List.mem_toFinset] at hi
    unfold sr2hpcSlab at hi
    rw [List.mem_filter] at hi
    have := hi.2
    rw [List.any_eq_true] at this
    obtain ⟨x, hx, hxi⟩ := this
    rw [decide_eq_true_iff] at hxi
    obtain ⟨r, hr1, hr2⟩ := hxi
    rw [Finset.mem_image]
    exact ⟨(x, r), by simp [hx], hr2⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, List.toFinset_card_of_nodup (sr2hpc_rows_nodup E sub Fr lab τ)]
  simp

theorem sr2h2qcfzg_C0_le (τ : ℕ) : sr2h2qcfzbC0 sub Fr lab τ ≤ sr2h2qcfzkRo sub Fr lab τ * E.x.n := by
  unfold sr2h2qcfzbC0 sr2h2qcfzkRo
  induction τ with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, add_mul]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact Nat.add_le_add ih (sr2h2qcfzg_cols_len sub Fr lab t)

theorem sr2h2qcfzg_S0_le (τ : ℕ) : sr2h2qcfzbS0 sub Fr lab τ ≤ sr2h2qcfzkRo sub Fr lab τ * E.R := by
  unfold sr2h2qcfzbS0 sr2h2qcfzkRo
  induction τ with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, add_mul]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact Nat.add_le_add ih (sr2h2qcfzg_slab_len sub Fr lab t)

end G5
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
ZT1 (this file), all need `hL : 100 <= Nat.log2 n`, `hn : 1 <= n`:
* `sr2h2qcfzt_n2_time`: `T <= A n^2 (L+1)^j -> T <= sr2plBudget A j srCeilExp2Q n`.
* `sr2h2qcfzt_P` (`hT : nT <= K (L+1)^k 2^(246 L/100)`): `sr2h2qcfrpT n nT + 100 <= sr2plBudget (2*1350 + 1350 K) (2+k) srCeilExp2Q n`.
* `sr2h2qcfzt_R` (`hE : nE <= n^2 2^(L 38/100)`, `hT`): `sr2h2qcfrrBodyT nT nE + 100 <= sr2plBudget (2*16000 + 16000 K) (1+k) ..`.
* `sr2h2qcfzt_G` (`hSub : nSub <= 64 * 2^(L*68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001/10^98)`): `sr2h2qcfgT n nSub + 100 <= sr2plBudget 5000 0 ..`.
* helpers `sr2h2qcfzt_nSub_le` (`nSub <= 64 n`), `_nnSub` (`n nSub <= 64 n^2`), `_logE`.
ZT2 (`ModSr2Hub2PlanQCoreFRamZT2`):
* `sr2h2qcfzt_copies`: `(CopiesT n nSub nCls + 300) + ZeroT n <= sr2plBudget 50000 0 ..` (needs `hCls : nCls <= 64 n^2`, from `sr2h2qc_ncls_done`).
* `sr2h2qcfzt_OB`: `obT (n nSub) t (size nBin) + 100 <= sr2plBudget (64 (30 (c0+3)^2 + 20) + 12 c0 + 160) 2 ..` (needs `t <= c0 (L+1)`, `nBin <= 2^c0 (n n)`, from `sr2h2qcfzq_obsz`).
* `sr2h2qcfzt_plus_const`: `T <= budget C k -> T + c <= budget (C+c) k` (use for K: `BT <= budget` then `+100`).
* **`sr2h2qcfzt_master` = `sr2h2qcfzt_total`**: with `hE hT hSub hCls ht hbin`, `hTC : TC <= sr2plBudget Cc kc` (C: from `sr2h2qcfzq_c_time`, `TC` = C's time incl. its +100), `hTK : TK <= sr2plBudget Ck kk` (K call time `BT+100`, via ZP10 `sr2h2qcfzk_time` + `plus_const`), `hTW : TW <= sr2plBudget Cw kw` (W: `bsBodyT` from ZB22 plus its call glue), `hglue : glue <= Cg`:
  `(CopiesT n nSub nCls + 300) + ZeroT n + 3155 + (rpT n nT + 100) + (rrBodyT nT nE + 100) + (gT n nSub + 100) + TC + (obT (n*nSub) t (size nBin) + 100) + TK + TW + glue
   <= sr2plBudget (50000 + 3155 + (2*1350+1350 K) + (2*16000+16000 K) + 5000 + Cc + (64(30(c0+3)^2+20)+12 c0+160) + Ck + Cw + Cg) (2 + k + kc + kk + kw) srCeilExp2Q n`.
  Exponent bookkeeping: the only non-trivial exponents are `nT ~ n^2.46` (P, R: times `(L+1)^poly`) and `n^2` (copies, G, OB); all `<= n^2.853`-budget for `L >= 100` via `sr2h2qcfz_edge_bud`; no exponent problem.
  Rearrange the sum with `omega`/`linarith` to the order of `sr2h2qcfzq_runT`.
PITFALLS: nT is NOT bounded by the edge count (`sr2h2qcfznt`); R and P use `sr2h2qcfznt_time_of`.
-/

namespace APSPResearch.Modular.SharedRows

/-- `n^2 <= s` (budget size) for `log2 n >= 100`. -/
theorem sr2h2qcfzt_n2_le {n : ℕ} (hL : 100 ≤ Nat.log2 n) (hn : 1 ≤ n) :
    n ^ 2 ≤ srExpSizeExact n srCeilExp2Q := by
  have hb := sr2h2qcfz_edge_bud n hL
  refine le_trans ?_ hb
  calc n ^ 2 ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    _ ≤ 2 ^ 22 * (n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100)) :=
      Nat.le_mul_of_pos_left _ (by positivity)

/-- A time `A n^2 (log2 n + 1)^j` fits the budget. -/
theorem sr2h2qcfzt_n2_time {A j n T : ℕ} (hL : 100 ≤ Nat.log2 n) (hn : 1 ≤ n)
    (hX : T ≤ A * n ^ 2 * (Nat.log2 n + 1) ^ j) : T ≤ sr2plBudget A j srCeilExp2Q n := by
  have := sr2h2qcfzt_n2_le hL hn
  unfold sr2plBudget
  refine hX.trans ?_
  calc A * n ^ 2 * (Nat.log2 n + 1) ^ j ≤ A * srExpSizeExact n srCeilExp2Q * (Nat.log2 n + 1) ^ j :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
    _ = _ := by ring

/-- **P time.** -/
theorem sr2h2qcfzt_P {n nT K k : ℕ} (hL : 100 ≤ Nat.log2 n) (hn : 1 ≤ n)
    (hT : nT ≤ K * (Nat.log2 n + 1) ^ k * 2 ^ (246 * Nat.log2 n / 100)) :
    sr2h2qcfrpT n nT + 100 ≤ sr2plBudget (2 * 1350 + 1350 * K) (2 + k) srCeilExp2Q n := by
  apply sr2h2qcfznt_time_of (nE := 0) hL (Nat.zero_le _) hT hn
  unfold sr2h2qcfrpT sr2h2qcfrpTupT a1sKQT
  have hlog : Nat.log 2 n = Nat.log2 n := (Nat.log2_eq_log_two).symm
  rw [hlog]
  set lg := Nat.log2 n
  set L := sr2h2qcfrpL n with hLdef
  have hLle : L ≤ lg := by unfold sr2h2qcfrpL at hLdef; omega
  have hsz : Nat.size L ≤ lg := Nat.size_le.2 (lt_of_le_of_lt hLle (Nat.lt_two_pow_self))
  have h1 : (Nat.size L + 1) ^ 2 ≤ (lg + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : 1 ≤ (lg + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : lg ≤ (lg + 1) ^ 2 := by nlinarith
  set Y := (lg + 1) ^ 2
  have h4 : nT * (3 * (30 * (Nat.size L + 1) ^ 2) + 30 * L + 560 + 60) ≤ nT * (740 * Y) :=
    Nat.mul_le_mul_left _ (by omega)
  have h5 : nT * (740 * Y) ≤ 1350 * (nT) * Y := by nlinarith [Nat.zero_le (nT * Y)]
  have h6 : 1350 * (0 + nT + 1) * Y = 1350 * nT * Y + 1350 * Y := by ring
  omega

/-- `2^(lg*68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001/10^98) <= n`. -/
theorem sr2h2qcfzt_pow_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) ≤ n :=
  le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.log2_self_le (by omega))

/-- `nSub <= 64 n`. -/
theorem sr2h2qcfzt_nSub_le {n nSub : ℕ} (hn : 1 ≤ n)
    (hSub : nSub ≤ 64 * 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) : nSub ≤ 64 * n :=
  hSub.trans (Nat.mul_le_mul_left _ (sr2h2qcfzt_pow_le hn))

/-- `log2 nE + 1 <= 3 (log2 n + 1)`. -/
theorem sr2h2qcfzt_logE {n nE : ℕ} (hn : 1 ≤ n) (hE : nE ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100)) :
    Nat.log 2 nE + 1 ≤ 3 * (Nat.log2 n + 1) := by
  have hn1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : n ^ 2 < 2 ^ (2 * (Nat.log2 n + 1)) := by
    rw [pow_mul']; exact Nat.pow_lt_pow_left hn1 (by norm_num)
  have h3 : 2 ^ (Nat.log2 n * 38 / 100) ≤ 2 ^ (Nat.log2 n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : nE < 2 ^ (3 * (Nat.log2 n + 1)) := by
    calc nE ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100) := hE
      _ ≤ n ^ 2 * 2 ^ (Nat.log2 n) := Nat.mul_le_mul_left _ h3
      _ < 2 ^ (2 * (Nat.log2 n + 1)) * 2 ^ (Nat.log2 n + 1) :=
          Nat.mul_lt_mul_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      _ = 2 ^ (3 * (Nat.log2 n + 1)) := by rw [← pow_add]; congr 1; omega
  rcases Nat.eq_zero_or_pos nE with h0 | h0
  · rw [h0]; simp; omega
  · have := Nat.log_lt_of_lt_pow h0.ne' h4
    omega

/-- **R time.** -/
theorem sr2h2qcfzt_R {n nE nT K k : ℕ} (hL : 100 ≤ Nat.log2 n) (hn : 1 ≤ n)
    (hE : nE ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100))
    (hT : nT ≤ K * (Nat.log2 n + 1) ^ k * 2 ^ (246 * Nat.log2 n / 100)) :
    sr2h2qcfrrBodyT nT nE + 100 ≤ sr2plBudget (2 * 16000 + 16000 * K) (1 + k) srCeilExp2Q n := by
  apply sr2h2qcfznt_time_of (A := 16000) hL hE hT hn
  have hlog := sr2h2qcfzt_logE hn hE
  unfold sr2h2qcfrrBodyT sr2h2qcfrrRecsT sr2h2qcfrrDdT sr2h2qcfrrRoffT sr2h2qcfrrPrjT sr2h2qcfrrEdgeT
  set lg := Nat.log2 n
  have hY : 1 ≤ (lg + 1) ^ 1 := by simp
  simp only [pow_one]
  set Y := lg + 1
  set X := nE + nT + 1
  have h1 : (nE + 1) * (Nat.log 2 nE + 1) * (6 + 1) ≤ X * (3 * Y) * 7 := by
    apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul (by omega) hlog
  have h2 : X ≤ X * Y := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : X * (3 * Y) * 7 = 21 * (X * Y) := by ring
  have hX : X = nE + nT + 1 := rfl
  have h5 : 5200 * X ≤ 5200 * (X * Y) := Nat.mul_le_mul_left _ h2
  have h6 : 16000 * X * Y = 16000 * (X * Y) := by ring
  rw [h6]
  generalize (nE + 1) * (Nat.log 2 nE + 1) * (6 + 1) = Z at h1 ⊢
  generalize X * Y = W at h3 h5 ⊢
  omega

/-- `n * nSub <= 64 n^2`. -/
theorem sr2h2qcfzt_nnSub {n nSub : ℕ} (hn : 1 ≤ n)
    (hSub : nSub ≤ 64 * 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) : n * nSub ≤ 64 * n ^ 2 := by
  have := Nat.mul_le_mul_left n (sr2h2qcfzt_nSub_le hn hSub)
  calc n * nSub ≤ n * (64 * n) := this
    _ = 64 * n ^ 2 := by ring

/-- **G time.** -/
theorem sr2h2qcfzt_G {n nSub : ℕ} (hL : 100 ≤ Nat.log2 n) (hn : 1 ≤ n)
    (hSub : nSub ≤ 64 * 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) :
    sr2h2qcfgT n nSub + 100 ≤ sr2plBudget 5000 0 srCeilExp2Q n := by
  apply sr2h2qcfzt_n2_time hL hn
  have h := sr2h2qcfzt_nnSub hn hSub
  unfold sr2h2qcfgT sr2h2qcfglT
  have h1 : n ≤ n ^ 2 := by nlinarith
  have h2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have h3 : n * (n * (60 + 8) + 14) = 68 * n ^ 2 + 14 * n := by ring
  have h4 : n * (n * (70 + 8) + 14) = 78 * n ^ 2 + 14 * n := by ring
  rw [h3, h4]
  simp only [pow_zero, mul_one]
  nlinarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage F RAM, time bounds of copies, Zero, OB and the master sum (`ModSr2Hub2PlanQCoreFRamZT2`), prefix `sr2h2qcfzt`
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfzt_bud_add' (C₁ C₂ k n : ℕ) :
    sr2plBudget C₁ k srCeilExp2Q n + sr2plBudget C₂ k srCeilExp2Q n =
      sr2plBudget (C₁ + C₂) k srCeilExp2Q n := by
  unfold sr2plBudget; ring

theorem sr2h2qcfzt_plus_const {T C k c n : ℕ} (h : T ≤ sr2plBudget C k srCeilExp2Q n) :
    T + c ≤ sr2plBudget (C + c) k srCeilExp2Q n := by
  have := sr2h2qcfzc_bud_const c k srCeilExp2Q n
  rw [← sr2h2qcfzt_bud_add']
  omega

/-- **Copies and Zero time.** -/
theorem sr2h2qcfzt_copies {n nSub nCls : ℕ} (hL : 100 ≤ Nat.log2 n) (hn : 1 ≤ n)
    (hSub : nSub ≤ 64 * 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) (hCls : nCls ≤ 64 * n ^ 2) :
    (sr2h2qcfzpCopiesT n nSub nCls + 300) + sr2h2qcfzqZeroT n ≤ sr2plBudget 50000 0 srCeilExp2Q n := by
  apply sr2h2qcfzt_n2_time hL hn
  have h1 := sr2h2qcfzt_nnSub hn hSub
  have h2 := sr2h2qcfzt_nSub_le hn hSub
  have h3 : n ≤ n ^ 2 := by nlinarith
  have h4 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have h5 : nSub ≤ 64 * n ^ 2 := by omega
  unfold sr2h2qcfzpCopiesT sr2h2qcfzqZeroT sr2h2qcfw2CopyT
  simp only [pow_zero, mul_one]
  generalize n ^ 2 = m at *
  omega

/-- **OB time.** -/
theorem sr2h2qcfzt_OB {n nSub c0 t nBin : ℕ} (hL : 100 ≤ Nat.log2 n) (hn : 1 ≤ n)
    (hSub : nSub ≤ 64 * 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98))
    (ht : t ≤ c0 * (Nat.log2 n + 1)) (hbin : nBin ≤ 2 ^ c0 * (n * n)) :
    sr2h2qcfobT (n * nSub) t (Nat.size nBin) + 100 ≤
      sr2plBudget (64 * (30 * (c0 + 3) ^ 2 + 20) + 12 * c0 + 160) 2 srCeilExp2Q n := by
  apply sr2h2qcfzt_n2_time hL hn
  have hN := sr2h2qcfzt_nnSub hn hSub
  have hn1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hn2 : n * n < 2 ^ (2 * (Nat.log2 n + 1)) := by
    rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' hn1 hn1
  have hb : nBin < 2 ^ (c0 + 2 * (Nat.log2 n + 1)) := by
    rw [pow_add]
    calc nBin ≤ 2 ^ c0 * (n * n) := hbin
      _ < 2 ^ c0 * 2 ^ (2 * (Nat.log2 n + 1)) := Nat.mul_lt_mul_of_pos_left hn2 (by positivity)
  have hS : Nat.size nBin ≤ c0 + 2 * (Nat.log2 n + 1) := Nat.size_le.2 hb
  set lg := Nat.log2 n
  set Y := lg + 1 with hY
  have hS1 : Nat.size nBin + 1 ≤ (c0 + 3) * Y := by nlinarith
  have hS2 : (Nat.size nBin + 1) ^ 2 ≤ (c0 + 3) ^ 2 * Y ^ 2 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hS1 2
  have hY1 : 1 ≤ Y ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hB : 1 ≤ n ^ 2 * Y ^ 2 := Nat.mul_pos (Nat.pow_pos hn) hY1
  unfold sr2h2qcfobT a1sKQT
  generalize hQ : (Nat.size nBin + 1) ^ 2 = Q at hS2
  set B := n ^ 2 * Y ^ 2 with hBdef
  have e1 : n * nSub * (30 * Q + 20) ≤ 64 * n ^ 2 * (30 * ((c0 + 3) ^ 2 * Y ^ 2) + 20) :=
    Nat.mul_le_mul hN (by omega)
  have e2 : 64 * n ^ 2 * (30 * ((c0 + 3) ^ 2 * Y ^ 2) + 20) ≤ 64 * (30 * (c0 + 3) ^ 2 + 20) * B := by
    have : 20 * (n ^ 2) ≤ 20 * (n ^ 2 * Y ^ 2) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hY1)
    rw [hBdef]; nlinarith
  have e3 : 12 * t ≤ 12 * c0 * B := by
    have h1 : t ≤ c0 * Y := ht
    have h2 : Y ≤ Y ^ 2 := by nlinarith
    have h3 : Y ≤ B := le_trans h2 (Nat.le_mul_of_pos_left _ (Nat.pow_pos hn))
    nlinarith
  have e4 : 160 ≤ 160 * B := Nat.le_mul_of_pos_right _ hB
  have : (64 * (30 * (c0 + 3) ^ 2 + 20) + 12 * c0 + 160) * n ^ 2 * (lg + 1) ^ 2 =
      (64 * (30 * (c0 + 3) ^ 2 + 20) + 12 * c0 + 160) * B := by rw [hBdef]; ring
  rw [this]
  generalize 64 * (30 * (c0 + 3) ^ 2 + 20) = a at *
  nlinarith

theorem sr2h2qcfzt_bud_eq (C k n : ℕ) :
    sr2plBudget C k srCeilExp2Q n = C * sr2plBudget 1 k srCeilExp2Q n := by
  unfold sr2plBudget; ring

/-- **The master time inequality.** All pieces of the stage-F run `Copies ;; Zero ;; Pro ;; P ;; R ;; G ;; C ;; OB ;; K ;; W`
plus `glue`, in terms of the size facts (`hE hT hSub hCls hOBt hOBbin`: `nE <= n^2 2^(.38 L)`, `nT <= K (L+1)^k 2^(2.46 L)`,
`nSub <= 64 2^(.68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 L)`, `nCls <= 64 n^2`, `t <= c0 (L+1)`, `nBin <= 2^c0 n^2`; `L = log2 n >= 100`) and the budgets of the
parts C, K, W. -/
theorem sr2h2qcfzt_master {n nE nT nSub nCls K k c0 t nBin TC TK TW glue Cc kc Ck kk Cw kw Cg : ℕ}
    (hL : 100 ≤ Nat.log2 n) (hn : 1 ≤ n)
    (hE : nE ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100))
    (hT : nT ≤ K * (Nat.log2 n + 1) ^ k * 2 ^ (246 * Nat.log2 n / 100))
    (hSub : nSub ≤ 64 * 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) (hCls : nCls ≤ 64 * n ^ 2)
    (ht : t ≤ c0 * (Nat.log2 n + 1)) (hbin : nBin ≤ 2 ^ c0 * (n * n))
    (hTC : TC ≤ sr2plBudget Cc kc srCeilExp2Q n) (hTK : TK ≤ sr2plBudget Ck kk srCeilExp2Q n)
    (hTW : TW ≤ sr2plBudget Cw kw srCeilExp2Q n) (hglue : glue ≤ Cg) :
    (sr2h2qcfzpCopiesT n nSub nCls + 300) + sr2h2qcfzqZeroT n + 3155 + (sr2h2qcfrpT n nT + 100) +
      (sr2h2qcfrrBodyT nT nE + 100) + (sr2h2qcfgT n nSub + 100) + TC +
      (sr2h2qcfobT (n * nSub) t (Nat.size nBin) + 100) + TK + TW + glue ≤
    sr2plBudget (50000 + 3155 + (2 * 1350 + 1350 * K) + (2 * 16000 + 16000 * K) + 5000 + Cc +
      (64 * (30 * (c0 + 3) ^ 2 + 20) + 12 * c0 + 160) + Ck + Cw + Cg) (2 + k + kc + kk + kw)
      srCeilExp2Q n := by
  have hcz := sr2h2qcfzt_copies hL hn hSub hCls
  have hP := sr2h2qcfzt_P hL hn hT
  have hR := sr2h2qcfzt_R hL hn hE hT
  have hG := sr2h2qcfzt_G hL hn hSub
  have hO := sr2h2qcfzt_OB hL hn hSub ht hbin
  have m := fun {C C' k k' : ℕ} (hC : C ≤ C') (hk : k ≤ k') => sr2h2qcfzc_bud_mono (n := n) srCeilExp2Q hC hk
  have e := fun C => sr2h2qcfzt_bud_eq C (2 + k + kc + kk + kw) n
  have f : ∀ {T C k' : ℕ}, T ≤ sr2plBudget C k' srCeilExp2Q n → k' ≤ 2 + k + kc + kk + kw →
      T ≤ C * sr2plBudget 1 (2 + k + kc + kk + kw) srCeilExp2Q n := fun {T C k'} h hk =>
    (h.trans (m (le_refl C) hk)).trans (le_of_eq (e C))
  have a1 := f hcz (by omega)
  have a2 := f hP (by omega)
  have a3 := f hR (by omega)
  have a4 := f hG (by omega)
  have a5 := f hO (by omega)
  have a6 := f hTC (by omega)
  have a7 := f hTK (by omega)
  have a8 := f hTW (by omega)
  have a9 := f (sr2h2qcfzc_bud_const 3155 0 srCeilExp2Q n) (by omega)
  have a10 := f (hglue.trans (sr2h2qcfzc_bud_const Cg 0 srCeilExp2Q n)) (by omega)
  rw [e]
  nlinarith

/- `sr2h2qcfzt_total` is `sr2h2qcfzt_master` (alias removed: `theorem x := ..` is not valid syntax). -/

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2h2qcfzg_ctx : ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 : ℕ,
    ∀ (N0 : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 →
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (S : Sr2hpySel E sr2hrdD.rg M)
      (orig : Fin S.nSub → Fin nPools), S.OK2 orig → (∀ j : Fin E.x.n, p j.val = orig (S.sub j)) →
      Sr2hrb2Ctx M E p S orig := by
  intro M hM
  obtain ⟨N2, hMn⟩ := sr2hrd_means_of (sr2hrh_thr_of sr2hrj_indMeans) sr2hrn_outTh M hM
  refine ⟨N2, fun N0 planNeed E hN2 hN16 hOk nPools p S orig hOK2 hsub => ?_⟩
  obtain ⟨hS, hPh⟩ := hOK2
  have hT : Sr2hrdTB M E S.sub S.srk S.φ := sr2hrm_test_le sr2hrdD S hS
    (hMn N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E hN2 hN16 hOk S.nSub S.sub S.srk hS.hpool).1
  have hlab := sr2hrp_lab M hM E S orig hS hT
  have hG : (S.geo2 orig S.Fr.ξ).Ok p := sr2h2y_ok S orig p hS hlab hsub
  exact ⟨hS, hPh, hG, hT⟩

/-- The real bound to the natural budget form `(L+1)^kW · s`. -/
theorem sr2h2qcfzg_real_nat {n k nG : ℕ} (hL : 100 ≤ Nat.log2 n) (hn : 1 ≤ n)
    (h : (nG : ℝ) ≤ 2 * (((Nat.log2 n + 1 : ℕ) : ℝ) ^ k *
      (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ))) :
    nG ≤ (Nat.log2 n + 1) ^ (k + 5) * srExpSizeExact n srCeilExp2Q := by
  have hL1 : 2 ≤ Nat.log2 n + 1 := by omega
  have h2 : (nG : ℝ) ≤ (((Nat.log2 n + 1 : ℕ) : ℝ) ^ (k + 1) *
      (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)) := by
    refine h.trans ?_
    have : (2 : ℝ) * ((Nat.log2 n + 1 : ℕ) : ℝ) ^ k ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) ^ (k + 1) := by
      rw [pow_succ, mul_comm _ ((Nat.log2 n + 1 : ℕ) : ℝ)]
      have h2' : (2 : ℝ) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) := by exact_mod_cast hL1
      have : (0 : ℝ) ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) ^ k := by positivity
      nlinarith
    have hp : (0 : ℝ) ≤ (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) := by positivity
    nlinarith
  have hT : nG ≤ 500 * (Nat.log2 n + 1) * nG := by
    have : 1 ≤ 500 * (Nat.log2 n + 1) := by omega
    exact Nat.le_mul_of_pos_left _ (by omega)
  have := sr2h2qcf_real hn (k := k + 1) (T := nG) (Λ := nG) hT (by exact_mod_cast h2)
  refine this.trans ?_
  unfold sr2plBudget
  have hc : 16000 ≤ (Nat.log2 n + 1) ^ 3 := by
    calc 16000 ≤ 101 ^ 3 := by norm_num
      _ ≤ (Nat.log2 n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc 16000 * (Nat.log2 n + 1) ^ (k + 1 + 1) * srExpSizeExact n srCeilExp2Q
      ≤ (Nat.log2 n + 1) ^ 3 * (Nat.log2 n + 1) ^ (k + 1 + 1) * srExpSizeExact n srCeilExp2Q := by
        gcongr
    _ = (Nat.log2 n + 1) ^ (k + 5) * srExpSizeExact n srCeilExp2Q := by ring

/-- **The size facts of a selection.** -/
theorem sr2h2qcfzg_sizes : ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 K k kW : ℕ,
    ∀ (N0 : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 → 2 ^ 100 ≤ N0 →
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (S : Sr2hpySel E sr2hrdD.rg M)
      (orig : Fin S.nSub → Fin nPools), S.OK2 orig → (∀ j : Fin E.x.n, p j.val = orig (S.sub j)) →
      100 ≤ Nat.log2 E.x.n ∧
      (sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F).card ≤
        E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100) ∧
      S.dat.lab.nT ≤ K * (Nat.log2 E.x.n + 1) ^ k * 2 ^ (246 * Nat.log2 E.x.n / 100) ∧
      S.nSub ≤ 64 * E.x.n ∧ S.Fr.F.nCls ≤ 64 * E.x.n ^ 2 ∧
      (∑ τ : Fin S.dat.lab.nT, ((sr2hpcRows E S.sub S.Fr S.dat.lab τ.val).map (sr2h2qcfzcG E S.sub)).sum) ≤
        (Nat.log2 E.x.n + 1) ^ kW * srExpSizeExact E.x.n srCeilExp2Q := by
  intro M hM
  obtain ⟨Na, hEd⟩ := sr2h2qc_edges_done M hM
  obtain ⟨Nb, hCl⟩ := sr2h2qc_ncls_done M hM
  obtain ⟨Nc, hCx⟩ := sr2h2qcfzg_ctx M hM
  obtain ⟨K, k, hNT⟩ := sr2h2qcfznt_exists (M := M) (by omega)
  obtain ⟨k₀, Nd, hW⟩ := sr2h2qcfzc_W_real M hM
  refine ⟨max (max (max Na Nb) Nc) Nd, K, k, k₀ + 5, fun N0 planNeed E hN h100 hOk nPools p S orig hOK2 hsub => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNa, hNb⟩, hNc⟩, hNd⟩ := hN
  have hn0 : N0 ≤ E.x.n := hOk.hN0
  have h16 : 16 ≤ N0 := le_trans (by norm_num) h100
  have hn1 : 1 ≤ E.x.n := by have : 16 ≤ E.x.n := le_trans h16 hn0; omega
  have hL : 100 ≤ Nat.log2 E.x.n := by
    have h2 : 2 ^ 100 ≤ E.x.n := le_trans h100 hn0
    exact (Nat.le_log2 (by omega)).2 h2
  have hC := hCx N0 planNeed E hNc h16 hOk nPools p S orig hOK2 hsub
  refine ⟨hL, hEd N0 planNeed E hNa hOk nPools S orig hOK2.1, hNT E S, ?_, hCl N0 planNeed E hNb hOk nPools S orig hOK2.1, ?_⟩
  · have h1 := hOK2.1.hnSub
    have h2 := sr2h2qcn_pow_le E.x.n S.hn
    omega
  · have hw := hW k₀ le_rfl N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E hNd h16 hOk nPools p S orig hC
    have hw2 : ((∑ τ : Fin S.dat.lab.nT,
          ((sr2hpcRows E S.sub S.Fr S.dat.lab τ.val).map (sr2h2qcfzcG E S.sub)).sum : ℕ) : ℝ) ≤
        2 * (((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ^ k₀ *
          (E.x.n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)) := by
      have : (0 : ℝ) ≤ (E.x.n : ℝ) * ((∑ τ : Fin S.dat.lab.nT,
          (sr2hp2cBlocks E S.sub S.Fr S.dat.lab τ.val).length : ℕ) : ℝ) := by positivity
      linarith
    exact sr2h2qcfzg_real_nat hL hn1 hw2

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
`sr2h2qcfzg_ent`: from the stage context (`Sr2h2qcCtxE`, `Sr2PlanCallPre`, `PLAN_SCR ≤ BASE`, `Need.Ok` of `sr2h2qcfzgNeed Kc kc`) construct
the layout record `z` (`sr2h2qcfzg_mk`) and `Sr2h2qcfzqEnt ... z`, together with the size facts about `z`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzg_regD {E : Sr2PlanEnv} {M : ℕ} (Sl : Sr2hpySel E sr2hrdD.rg M) {μ : ℕ → ℤ} {S R : ℕ}
    (hD : Sr2h2qcLoc (Sr2h2qcLabAt Sl S) μ S R) :
    ∃ (EDG CLS : ℕ) (lst : List (Sr2lcEdge E.x.n E.x.n Sl.nSub)),
      μ S = (EDG : ℤ) ∧ μ (S + 1) = (CLS : ℤ) ∧ lst.Nodup ∧
      lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) Sl.sub Sl.Fr.F ∧
      μ EDG = (lst.length : ℤ) ∧ μ CLS = (Sl.dat.lab.nT : ℤ) := by
  obtain ⟨EDG, CLS, nb, h0, h1, h2, ⟨lst, hnd, hfin, hlen, hedge, hclsn, hcls⟩, hnb⟩ := sr2h2qc_loc_now hD
  refine ⟨EDG, CLS, lst, h0, h1, hnd, hfin, hlen, ?_⟩
  rw [hclsn]; simp

theorem sr2h2qcfzg_hst {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) {BASE : ℕ} (hB : E.PLAN_SCR ≤ BASE) {μ0 μ : ℕ → ℤ}
    (hag : ∀ a < BASE, μ a = μ0 a) (hs0 : ∀ a, E.tallyStatic a → μ0 a = E.μ2 a) :
    ∀ a, E.tallyStatic a → μ a = E.μ2 a := by
  intro a ha
  have h1 := (hOk.hstat a).1 ha
  have := hOk.hl1; have := hOk.hl2; have := hOk.hl3; have := hOk.hl4; have := hOk.hl5; have := hOk.hl6
  have := hOk.hl7
  have hlt : a < BASE := by omega
  rw [hag a hlt, hs0 a ha]

theorem sr2h2qcfzg_pow_log (n k : ℕ) (hn : 1 ≤ n) (h : k ≤ 3 * Nat.log2 n) : 2 ^ (k) ≤ n ^ 3 := by
  have h1 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  calc 2 ^ k ≤ 2 ^ (3 * Nat.log2 n) := Nat.pow_le_pow_right (by norm_num) h
    _ = (2 ^ Nat.log2 n) ^ 3 := by rw [pow_mul']
    _ ≤ n ^ 3 := Nat.pow_le_pow_left h1 3

theorem sr2h2qcfzg_nT_poly {n Kc kc nT : ℕ} (hn : 1 ≤ n)
    (h : nT ≤ Kc * (Nat.log2 n + 1) ^ kc * 2 ^ (246 * Nat.log2 n / 100)) :
    nT ≤ Kc * (n + 1) ^ (kc + 3) := by
  have h1 : Nat.log2 n + 1 ≤ n + 1 := by
    have h1 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
    have h2 : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
    omega
  have h2 : 2 ^ (246 * Nat.log2 n / 100) ≤ (n + 1) ^ 3 :=
    (sr2h2qcfzg_pow_log n _ hn (by omega)).trans (Nat.pow_le_pow_left (by omega) 3)
  calc nT ≤ Kc * (Nat.log2 n + 1) ^ kc * 2 ^ (246 * Nat.log2 n / 100) := h
    _ ≤ Kc * (n + 1) ^ kc * (n + 1) ^ 3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)) h2
    _ = Kc * (n + 1) ^ (kc + 3) := by ring

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 8000000 in
theorem sr2h2qcfzg_ent : ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 Kc kc kW : ℕ,
    ∀ (N0 : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 → 2 ^ 100 ≤ N0 → 4 * M ≤ N0 →
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nPools d POOL_IN BASE : ℕ) (p : ℕ → Fin nPools) (μ0 μ : ℕ → ℤ) (RA RB RC RD RE : ℕ)
      (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A) (Fr : Sr2hpxFr E A.nSub) (ξ : ℕ → ZMod (2 ^ E.w)),
    Sr2PlanCallPre E d nPools POOL_IN p μ0 → E.PLAN_SCR ≤ BASE →
    Sr2h2qcCtxE M E p BASE μ0 μ RA RB RC RD RE A φ Fr ξ →
    (sr2h2qcfzgNeed Kc kc [E.x.n, E.x.q, E.x.K]).Ok E.lim RE (d + 3) →
    ∃ z : Sr2h2qcfzlLay,
      Sr2h2qcfzqEnt (kT := 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z ∧
      100 ≤ Nat.log2 E.x.n ∧
      z.nE ≤ E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100) ∧
      (A.sel M φ Fr).dat.lab.nT ≤ Kc * (Nat.log2 E.x.n + 1) ^ kc * 2 ^ (246 * Nat.log2 E.x.n / 100) ∧
      A.nSub ≤ 64 * E.x.n ∧ Fr.F.nCls ≤ 64 * E.x.n ^ 2 ∧
      (∑ τ : Fin (A.sel M φ Fr).dat.lab.nT,
        ((sr2hpcRows E A.sub Fr (A.sel M φ Fr).dat.lab τ.val).map (sr2h2qcfzcG E A.sub)).sum) ≤
        (Nat.log2 E.x.n + 1) ^ kW * srExpSizeExact E.x.n srCeilExp2Q := by
  intro M hM
  obtain ⟨Ns, K, k, kW, hSz⟩ := sr2h2qcfzg_sizes M hM
  obtain ⟨Nm, hMath⟩ := sr2h2qcfzq_math hM
  refine ⟨max Ns (max Nm 16), K, k, kW, fun N0 planNeed E hN h100 hNM hOk nPools d POOL_IN BASE p μ0 μ RA RB RC RD RE
    A φ Fr ξ hPre hB hC hneed => ?_⟩
  obtain ⟨hNs, hNm⟩ := max_le_iff.1 hN
  obtain ⟨hNm', h16⟩ := max_le_iff.1 hNm
  have hC' := hC
  obtain ⟨⟨⟨⟨⟨hag, hAOK, hBA, hLocA⟩, hAB, hpe, hLocB⟩, hBC, hselOK, hBd, hLocC⟩, hCD, hLocD⟩, hDE, hPhase, hLocE⟩ := hC'
  have hOKS : (A.sel M φ { Fr with ξ := ξ }).OK A.orig := hselOK ξ
  have hsub : ∀ j : Fin E.x.n, p j.val = A.orig ((A.sel M φ { Fr with ξ := ξ }).sub j) := hAOK.horig
  have hOK2 : (A.sel M φ { Fr with ξ := ξ }).OK2 A.orig := ⟨hOKS, hPhase⟩
  obtain ⟨hL, hEdge, hT, hSub, hCls, hlen⟩ := hSz N0 planNeed E hNs h100 hOk nPools p (A.sel M φ { Fr with ξ := ξ }) A.orig hOK2 hsub
  obtain ⟨-, hLab⟩ := hMath N0 planNeed E hNm' hOk nPools p (A.sel M φ { Fr with ξ := ξ }) A.orig hOKS hPhase hsub
  have hn1 : 1 ≤ E.x.n := by have := hOk.hN0; have : 2 ^ 100 ≤ E.x.n := le_trans h100 this; omega
  obtain ⟨EDG, CLS, lst, h0, h1, hnd, hfin, hlen', hcls⟩ := sr2h2qcfzg_regD (A.sel M φ Fr) hLocD
  have hnE : lst.length ≤ E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100) :=
    sr2h2qcfzb_nE E A.sub Fr lst hnd hfin hEdge
  have hn3 : E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100) ≤ E.x.n ^ 3 := by
    have := sr2h2qcn_pow_le E.x.n A.hn
    have h2 : 2 ^ (Nat.log2 E.x.n * 38 / 100) ≤ E.x.n :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.log2_self_le (by omega))
    calc E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100) ≤ E.x.n ^ 2 * E.x.n := Nat.mul_le_mul_left _ h2
      _ = E.x.n ^ 3 := by ring
  have hnT := sr2h2qcfzg_nT_poly hn1 hT
  have hRd : E.R ≤ E.x.n * E.x.n := hOk.hRn
  have hCells := sr2h2qcfzg_cells_le (n := E.x.n) (nSub := A.nSub) (nE := lst.length) (nT := (A.sel M φ Fr).dat.lab.nT)
    (nRd := E.R) (nCls := Fr.F.nCls) (hnE.trans hn3) hSub hRd hCls
  have hnc := hneed.cells
  simp only [sr2h2qcfzgNeed] at hnc
  have hnw := hneed.word
  simp only [sr2h2qcfzgNeed, sr2h2qcfzk_needWord] at hnw
  have hfit : RE + sr2h2qcfzgCells E.x.n A.nSub lst.length (A.sel M φ Fr).dat.lab.nT E.R Fr.F.nCls ≤ E.lim.space := by
    have : 14 * (A.sel M φ Fr).dat.lab.nT ≤ 14 * K * (E.x.n + 1) ^ (k + 3) := by
      have := Nat.mul_le_mul_left 14 hnT; rw [← mul_assoc] at this; exact this
    omega
  have hWd : (sr2h2qcfzqWd E.x.n : ℤ) ≤ E.lim.word := by
    refine le_trans ?_ hnw
    unfold sr2h2qcfzqWd
    have h4 : (E.x.n + 1) ^ 4 ≤ (E.x.n + 1) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
    have : 10 ^ 11 * (E.x.n + 1) ^ 4 ≤ 10 ^ 11 * ((E.x.n + 1) ^ 7 + K * (E.x.n + 1) ^ (k + 3)) := by
      have := Nat.zero_le (K * (E.x.n + 1) ^ (k + 3))
      nlinarith
    exact_mod_cast this
  refine ⟨sr2h2qcfzg_mk RE E.x.n A.nSub lst.length (A.sel M φ Fr).dat.lab.nT E.R Fr.F.nCls E.lim.space hfit,
    ?_, hL, hnE, hT, hSub, hCls, hlen⟩
  have hspace : (E.lim.space : ℤ) ≤ E.lim.word := hneed.space
  have h100w : (100 : ℤ) ≤ E.lim.word := by
    refine le_trans ?_ hnw
    have : 100 ≤ 10 ^ 11 * ((E.x.n + 1) ^ 7 + K * (E.x.n + 1) ^ (k + 3)) := by
      have : 1 ≤ (E.x.n + 1) ^ 7 := Nat.one_le_pow _ _ (by omega)
      nlinarith [Nat.zero_le (K * (E.x.n + 1) ^ (k + 3))]
    exact_mod_cast this
  refine ⟨?hM, hOk, h100, hNM, ⟨hspace, h100w⟩, sr2h2qcfzg_hst hOk hB hag hPre.2.2.2.1, hB, hC, hWd, hLab,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  case hM => exact hM
  · show μ ((μ RC).toNat) = ((lst.length : ℕ) : ℤ)
    rw [h0]; simpa using hlen'
  · show μ ((μ (RC + 1)).toNat) = (((A.sel M φ Fr).dat.lab.nT : ℕ) : ℤ)
    rw [h1]; simpa using hcls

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
`sr2h2qcfzg_hX`: `Sr2h2qcfzkEx3 K k A.sub Fr lab E.lim z E.csr.lOff` from the entry bundle, the size facts and `hnb`.
`sr2h2qcfzg_capC`, `sr2h2qcfzg_capS`: `C0 ≤ z.capC`, `S0 ≤ z.capS`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section G8

variable {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}

theorem sr2h2qcfzg_all_le
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z) :
    sr2h2qcfzkRo A.sub Fr (A.sel M φ Fr).dat.lab (A.sel M φ Fr).dat.lab.nT ≤ z.nE := by
  obtain ⟨lst, -, -, -, -, -, -, -, -, -, -, -, hAll⟩ := sr2h2qcfzq_R H
  have e : (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length =
      sr2h2qcfzkRo A.sub Fr (A.sel M φ Fr).dat.lab (A.sel M φ Fr).dat.lab.nT := by
    unfold sr2h2qcfzbAll sr2h2qcfrrAll sr2h2qcfzkRo
    rw [List.length_flatMap, sr2h2qcfzk_lsum]
    simp
  rw [← e]; exact hAll

theorem sr2h2qcfzg_capC
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z) :
    sr2h2qcfzbC0 A.sub Fr (A.sel M φ Fr).dat.lab (A.sel M φ Fr).dat.lab.nT ≤ z.capC := by
  have h1 := sr2h2qcfzg_C0_le A.sub Fr (A.sel M φ Fr).dat.lab (A.sel M φ Fr).dat.lab.nT
  have h2 := sr2h2qcfzg_all_le H
  have h3 := z.hcapC
  have h4 := H.hzn
  rw [h3, h4]
  exact h1.trans (Nat.mul_le_mul_right _ h2)

theorem sr2h2qcfzg_capS
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z) :
    sr2h2qcfzbS0 A.sub Fr (A.sel M φ Fr).dat.lab (A.sel M φ Fr).dat.lab.nT ≤ z.capS := by
  have h1 := sr2h2qcfzg_S0_le A.sub Fr (A.sel M φ Fr).dat.lab (A.sel M φ Fr).dat.lab.nT
  have h2 := sr2h2qcfzg_all_le H
  have h3 := z.hcapS
  have h4 := H.hzRd
  rw [h3, h4]
  exact h1.trans (Nat.mul_le_mul_right _ h2)

theorem sr2h2qcfzg_hX {K k : ℕ}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z)
    (hnE : z.nE ≤ E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100))
    (hSub : A.nSub ≤ 64 * E.x.n)
    (hT : (A.sel M φ Fr).dat.lab.nT ≤ K * (Nat.log2 E.x.n + 1) ^ k * 2 ^ (246 * Nat.log2 E.x.n / 100))
    (hnb : (2 * (Fr.F.nBin : ℤ) + 2) ≤ E.lim.word)
    (hW7 : (sr2h2qcfzk_needWord K k E.x.n : ℤ) ≤ E.lim.word) :
    Sr2h2qcfzkEx3 K k A.sub Fr (A.sel M φ Fr).dat.lab E.lim z E.csr.lOff := by
  have hn100 : 2 ^ 100 ≤ E.x.n := le_trans H.hN100 H.hOk.hN0
  have hn1 : 1 ≤ E.x.n := by omega
  have hnM : 4 * M ≤ E.x.n := le_trans H.hNM H.hOk.hN0
  have hqw : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n := by
    have h1 := H.hOk.hq; have h2 := H.hOk.hwinHi
    unfold srQWinLo2 at h2
    omega
  have hWd' : ((10 ^ 11 * (E.x.n + 1) ^ 4 : ℕ) : ℤ) ≤ E.lim.word := by
    have := H.hWd; unfold sr2h2qcfzqWd at this; exact this
  refine ⟨⟨⟨sr2h2qcfzg_capC H, ?_⟩, sr2h2qcfzk_hNn_of H.hM (A.sel M φ Fr) hn100 hnM hqw, hnE,
    sr2h2qcfzk_hDw_of H.hOk hn1 hWd', sr2h2qcfzk_hOBw_of Fr hnb⟩, hSub, sr2h2qcfzk_hqn_of H.hOk hn1, hT, hW7⟩
  rw [← sr2h2qcfzq_nT H]; exact sr2h2qcfzq_nT_w H

end G8
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
`sr2h2qcfzg_TC`: `sr2h2qcfzqCT E A.sub Fr lab z ≤ sr2plBudget (C + 100) kk srCeilExp2Q n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzg_run_spec (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub)
    (Fr : Sr2hpxFr E nSub) (lab : Sr2lvtLab E.x.n E.x.n nSub) (clo : ℕ → ℕ) (sb : ℕ → ℕ)
    (hsbl : ∀ j, sb j < nSub) (hsb : ∀ (j : ℕ) (h : j < E.x.n), sb j = (sub ⟨j, h⟩).val)
    (hpos : ∀ (d1 j : ℕ) (h1 : d1 < E.x.n) (hj : j < E.x.n),
      0 < sr2h2qcfgD clo (d1 * E.x.n + j) ↔ ((rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ ⟨j, hj⟩).Nonempty) :
    ∀ q < (sr2h2qcfzbAll E sub Fr lab).length,
      (sr2h2qcfzbRun clo E.x.n nSub sb (sr2h2qcfzbAll E sub Fr lab) q).Nodup ∧
      ∀ j, j ∈ sr2h2qcfzbRun clo E.x.n nSub sb (sr2h2qcfzbAll E sub Fr lab) q ↔
        sr2h2qcfzdEnN E sub ((((sr2h2qcfzbAll E sub Fr lab).getD q []).getD 3 0).toNat)
          ((((sr2h2qcfzbAll E sub Fr lab).getD q []).getD 4 0).toNat) j := by
  intro q hq
  obtain ⟨τ, hτ, x, hx, e0, e1, e3, e4, ew⟩ := sr2h2qcfzb_words E sub Fr lab hq
  have d1l : sr2h2qcfzbD1 (sr2h2qcfzbAll E sub Fr lab) q < E.x.n := by rw [e3]; exact x.2.1.isLt
  have d2l : sr2h2qcfzbD2 (sr2h2qcfzbAll E sub Fr lab) q < nSub := by rw [e4]; exact x.2.2.isLt
  exact sr2h2qcfzb_run_spec E sub clo sb hsbl hsb hpos _ _ d1l d2l

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzg_size_capC {n nE : ℕ} (hn : 1 ≤ n) (hL : 100 ≤ Nat.log2 n)
    (hE : nE ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100)) : Nat.size (nE * n) ≤ 5 * (Nat.log2 n + 1) := by
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (Nat.log2 n * 38 / 100) ≤ n :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.log2_self_le (by omega))
  have h3 : nE * n < 2 ^ (4 * (Nat.log2 n + 1)) := by
    calc nE * n ≤ (n ^ 2 * n) * n := Nat.mul_le_mul (hE.trans (Nat.mul_le_mul_left _ h2)) le_rfl
      _ = n ^ 4 := by ring
      _ < (2 ^ (Nat.log2 n + 1)) ^ 4 := Nat.pow_lt_pow_left h1 (by norm_num)
      _ = 2 ^ (4 * (Nat.log2 n + 1)) := by rw [← pow_mul]; ring_nf
  have := Nat.size_le.2 h3
  omega

theorem sr2h2qcfzg_CT_irr (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
    (ξ : ℕ → ZMod (2 ^ E.w)) (lab : Sr2lvtLab E.x.n E.x.n nSub) (z : Sr2h2qcfzlLay) :
    sr2h2qcfzqCT E sub { Fr with ξ := ξ } lab z = sr2h2qcfzqCT E sub Fr lab z := rfl

theorem sr2h2qcfzg_all_irr (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
    (ξ : ℕ → ZMod (2 ^ E.w)) (lab : Sr2lvtLab E.x.n E.x.n nSub) :
    sr2h2qcfzbAll E sub { Fr with ξ := ξ } lab = sr2h2qcfzbAll E sub Fr lab := rfl

theorem sr2h2qcfzg_TC : ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 C kk : ℕ,
    ∀ (N0 kT : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 →
    Sr2PlanEnv.Ok N0 kT planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
      (Fr : Sr2hpxFr E A.nSub) (ξ : ℕ → ZMod (2 ^ E.w)),
    Sr2hrb2Ctx M E p (A.sel M φ { Fr with ξ := ξ }) A.orig →
    ∀ {POOL_IN BASE : ℕ} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {z : Sr2h2qcfzlLay},
    Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z →
    100 ≤ Nat.log2 E.x.n →
    z.nE ≤ E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100) →
    sr2h2qcfzqCT E A.sub Fr (A.sel M φ Fr).dat.lab z ≤ sr2plBudget C kk srCeilExp2Q E.x.n := by
  intro M hM
  obtain ⟨N1, C, kk, h⟩ := sr2h2qcfzq_c_time M hM
  refine ⟨N1, C + 100, kk, fun N0 kT planNeed E hN1 h16 hOk nPools p A φ Fr ξ hC POOL_IN BASE μ0 μ RA RB RC RD RE z H hL hE => ?_⟩
  have hn1 : 1 ≤ E.x.n := by have := hOk.hN0; omega
  have hAll := sr2h2qcfzg_all_le H
  have hAll' : (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length ≤ z.nE := by
    have e : (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length =
        sr2h2qcfzkRo A.sub Fr (A.sel M φ Fr).dat.lab (A.sel M φ Fr).dat.lab.nT := by
      unfold sr2h2qcfzbAll sr2h2qcfrrAll sr2h2qcfzkRo
      rw [List.length_flatMap, sr2h2qcfzk_lsum]
      simp
    rw [e]; exact hAll
  have hsbl : ∀ j, (if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0 : ℕ) < A.nSub := fun j => by
    by_cases hj : j < E.x.n
    · simp only [hj, dite_true]; exact (A.sub ⟨j, hj⟩).isLt
    · simp only [hj, dite_false]; exact Fin.pos (A.sub ⟨0, A.hn⟩)
  have hsb : ∀ (j : ℕ) (hj : j < E.x.n), (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) j =
      (A.sub ⟨j, hj⟩).val := fun j hj => by simp [hj]
  have hrs := sr2h2qcfzg_run_spec E A.sub { Fr with ξ := ξ } (A.sel M φ Fr).dat.lab E.csr.lOff
    (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) hsbl hsb (sr2h2qcfzc_hpos H.hOk)
  have hcap : Nat.size z.capC ≤ 5 * (Nat.log2 E.x.n + 1) := by
    rw [z.hcapC, H.hzn]
    exact sr2h2qcfzg_size_capC hn1 hL hE
  refine (le_of_eq (sr2h2qcfzg_CT_irr E A.sub Fr ξ _ z).symm).trans ?_
  have hnR : (sr2h2qcfzbAll E A.sub { Fr with ξ := ξ } (A.sel M φ Fr).dat.lab).length ≤ z.nE := by
    exact (le_of_eq (congrArg List.length (sr2h2qcfzg_all_irr E A.sub Fr ξ _))).trans hAll'
  have hnTe : z.nT = (A.sel M φ Fr).dat.lab.nT := sr2h2qcfzq_nT H
  generalize { Fr with ξ := ξ } = Fr' at *
  have hb := h N0 kT planNeed E hN1 h16 hOk nPools p (A.sel M φ Fr') A.orig hC z.nE z.capC
    (sr2h2qcfcColL (sr2h2qcfzbAll E A.sub Fr' (A.sel M φ Fr).dat.lab).length
      (sr2h2qcfzdTq (sr2h2qcfzbAll E A.sub Fr' (A.sel M φ Fr).dat.lab))
      (sr2h2qcfzbRun E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
        (sr2h2qcfzbAll E A.sub Fr' (A.sel M φ Fr).dat.lab))).length
    (sr2h2qcfcSlL (sr2h2qcfzbAll E A.sub Fr' (A.sel M φ Fr).dat.lab).length
      (sr2h2qcfzdTq (sr2h2qcfzbAll E A.sub Fr' (A.sel M φ Fr).dat.lab))
      (sr2h2qcfzdBk (sr2h2qcfzbAll E A.sub Fr' (A.sel M φ Fr).dat.lab))
      (sr2h2qcfcRdq z.nRd (sr2h2qcfzdBl E) (sr2h2qcfzdRi E)
        (sr2h2qcfzdBk (sr2h2qcfzbAll E A.sub Fr' (A.sel M φ Fr).dat.lab)))).length
    (sr2h2qcfzbRun E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
      (sr2h2qcfzbAll E A.sub Fr' (A.sel M φ Fr).dat.lab)) hE hnR hrs hcap
    (le_of_eq (sr2h2qcfzd_colL_len _ _ _)) (by rw [H.hzRd]; exact le_of_eq (sr2h2qcfzd_slL_len _ _ _ _))
  have hrd := H.hzRd
  have hzn := H.hzn
  have hnTe' : z.nT = (A.sel M φ Fr').dat.lab.nT := hnTe
  refine le_trans (le_of_eq ?_) (sr2h2qcfzt_plus_const hb)
  unfold sr2h2qcfzqCT Sr2h2qcfzpCT
  rw [hrd, hzn, hnTe']
  rfl

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
`sr2h2qcfzg_TK`: `hTK` of `sr2h2qcfzk_run` with `TK := sr2plBudget ((60+608+6000+100)(K+4) + 100) (k+kW) srCeilExp2Q n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzg_TK {M N0 kT K k kW : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    (hL : 100 ≤ Nat.log2 E.x.n)
    (hnE : z.nE ≤ E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100))
    (hT : (A.sel M φ Fr).dat.lab.nT ≤ K * (Nat.log2 E.x.n + 1) ^ k * 2 ^ (246 * Nat.log2 E.x.n / 100))
    (hlen : (∑ τ : Fin (A.sel M φ Fr).dat.lab.nT,
        ((sr2hpcRows E A.sub Fr (A.sel M φ Fr).dat.lab τ.val).map (sr2h2qcfzcG E A.sub)).sum) ≤
        (Nat.log2 E.x.n + 1) ^ kW * srExpSizeExact E.x.n srCeilExp2Q)
    (hn1 : 1 ≤ E.x.n) :
    ∀ μ5, Sr2h2qcfzqPre M A φ Fr ξ μ5 z →
      (sr2h2qcfzkG z μ5).BT + 100 ≤
        sr2plBudget ((60 + 608 + 6000 + 100) * (K + 4) + 100) (k + kW) srCeilExp2Q E.x.n := by
  intro μ5 hP
  have H := hP.1
  have hlen' : ∑ τ ∈ Finset.range (A.sel M φ Fr).dat.lab.nT,
      ∑ i ∈ Finset.range ((sr2h2qcfzkG z μ5).nR τ), (sr2h2qcfzkG z μ5).lenR τ i ≤
      (Nat.log2 E.x.n + 1) ^ kW * srExpSizeExact E.x.n srCeilExp2Q := by
    refine le_trans (le_of_eq ?_) hlen
    have e := Fin.sum_univ_eq_sum_range (fun τ => ((sr2hpcRows E A.sub Fr (A.sel M φ Fr).dat.lab τ).map (sr2h2qcfzcG E A.sub)).sum)
      (A.sel M φ Fr).dat.lab.nT
    rw [e]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    have hτ' := Finset.mem_range.1 hτ
    rw [← Sr2h2qcfkG.nTot_eq]
    exact sr2h2qcfzk_nTot_eq H hτ'
  have := sr2h2qcfzk_time_g (n := E.x.n) (K := K) (k := k) (kW := kW) (nG := (Nat.log2 E.x.n + 1) ^ kW * srExpSizeExact E.x.n srCeilExp2Q)
    H rfl hL hn1 hnE hT le_rfl hlen'
  exact sr2h2qcfzt_plus_const this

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
`sr2h2qcfzgCode o = [body] ++ sr2h2qcfzc3H o ++ [OB] ++ sr2h2qcfzkLib (o+2+37)`:
body at `o` (`sr2h2qcfzkBody o (sr2h2qcfzqZero o)`), helpers (parts P R G C, W body and its sub-procedures; entry 17 = ZC3's per-tuple Nch)
at `o+1 .. o+37`, OB at `o+38`, K's 15 procedures at `o+39 .. o+53`.
`sr2h2qcfzg_place`: the placement facts used by `sr2h2qcfzk_run`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2h2qcfzgCode (o : ℕ) : List Stmt :=
  [sr2h2qcfzkBody o (sr2h2qcfzqZero o)] ++ sr2h2qcfzc3H o ++ [sr2h2qcfobBody (o + 1 + 1)] ++ sr2h2qcfzkLib (o + 2 + 37)

theorem sr2h2qcfzg_place {P : Program} {o : ℕ} (h : sr2hbAt P o (sr2h2qcfzgCode o)) :
    P[o]? = some (sr2h2qcfzkBody o (sr2h2qcfzqZero o)) ∧ sr2hbAt P (o + 1) (sr2h2qcfzc3H o) ∧
    P[o + 1 + 37]? = some (sr2h2qcfobBody (o + 1 + 1)) ∧ sr2hbAt P (o + 2 + 37) (sr2h2qcfzkLib (o + 2 + 37)) := by
  unfold sr2h2qcfzgCode at h
  obtain ⟨h1, h2⟩ := sr2hbAt_append h
  obtain ⟨h3, h4⟩ := sr2hbAt_append h1
  obtain ⟨h5, h6⟩ := sr2hbAt_append h3
  have e1 : ([sr2h2qcfzkBody o (sr2h2qcfzqZero o)] : List Stmt).length = 1 := rfl
  have e2 := sr2h2qcfzc3H_len o
  have e3 : ([sr2h2qcfobBody (o + 1 + 1)] : List Stmt).length = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using h5 0 (by simp)
  · rw [e1] at h6; exact h6
  · have := h4 0 (by simp)
    simp only [List.length_append, e1, e2, List.getElem_cons_zero] at this
    simpa [Nat.add_assoc] using this
  · simp only [List.length_append, e1, e2, e3] at h2
    have : o + (1 + 37 + 1) = o + 2 + 37 := by omega
    rw [this] at h2
    exact h2

theorem sr2h2qcfzg_copy_pl {P : Program} {o : ℕ} (h : sr2hbAt P (o + 1) (sr2h2qcfzc3H o)) :
    P[o + 1 + 33]? = some sr2h2qcfw2Copy := by
  have := h 33 (by simp [sr2h2qcfzc3H_len])
  have e : (sr2h2qcfzc3H o)[33]'(by simp [sr2h2qcfzc3H_len]) = sr2h2qcfw2Copy := by
    simp [sr2h2qcfzc3H, sr2h2qcfzaH]
  rw [e] at this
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


namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzw_below {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z)
    {μc μz μ1 μ2 μ3 μ4 μ5 : ℕ → ℤ}
    (h : Sr2h2qcfzq3Rest (M := M) (POOL_IN := POOL_IN) (BASE := BASE) (RA := RA) (RB := RB) (RC := RC) (RD := RD)
      (RE := RE) (A := A) (φ := φ) (Fr := Fr) (z := z) H.hzSub μ μc μz μ1 μ2 μ3 μ4 μ5) :
    ∀ x, x < z.RE → μ5 x = μ x := by
  obtain ⟨hc1, hc2, hc3, hco, hz0, hz7, hzo, hP, ⟨lst, hnE, hDl, hR⟩, hG, h3, hCI, hC, hO⟩ := h
  obtain ⟨k1, k2, k3, k4, k5⟩ := sr2h2qcfzq_keep z hP hR hG hC hO
  intro x hx
  have h1 := sr2h2qcfzq_RE_PCL z
  have h2 := sr2h2qcfzq_JINV_PAR z
  have h4 := sr2h2qcfzq_lay_order z
  have hRW : z.RE + 4 ≤ z.RW := by have := z.hRW; have := z.hLO; omega
  have hPA : z.RW ≤ z.PAR := by
    have := z.hWS; have := z.hRO; have := z.hPRJ; have := z.hBLK; have := z.hBO; have := z.hRD
    have := z.hCNTR; have := z.hPCL; have := z.hRW; omega
  rw [k1 x (by omega), hR.2.2.2.2.2.2 x (Or.inl (by omega)), hP.2 x (Or.inl (by omega)),
    hzo x (Or.inl (by omega)) (by omega), hco x (Or.inl (by omega))]


set_option maxHeartbeats 64000000 in
/-- `sr2h2qcfzq_prefix` with the frame below `z.RE`. -/
theorem sr2h2qcfzw_prefix {o : ℕ} {M N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    {P : Program} {d : ℕ}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z)
    (hl : Sr2h2qcfzc3Pl P o) (hpl : P[o + 1 + 33]? = some sr2h2qcfw2Copy) (hd : d + 5 ≤ E.lim.depth)
    (hn4 : 4 ≤ z.n)
    (hpw : (2 * ((Fr.F.dims.ACU ^ Fr.F.t : ℕ) : ℤ) + 2) ≤ E.lim.word)
    (hnb : (2 * (Fr.F.nBin : ℤ) + 2) ≤ E.lim.word) (htw : (Fr.F.t : ℤ) ≤ E.lim.word) :
    Ends E.lim P d (sr2h2qcfzpPro ;; sr2h2qcfzpCopies o ;; sr2h2qcfzqZero o ;; sr2h2qcfzpCallP o ;;
        sr2h2qcfzpCallR o ;; sr2h2qcfzpCallG o ;; sr2h2qcfzpCallC o ;; sr2h2qcfzpCallOB o)
      ⟨frame [(((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).TC : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).nPools : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).POOLIN : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).BASE : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RA : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RB : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RC : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RD : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RE : ℕ) : ℤ)], μ⟩
      (3155 + sr2h2qcfzqRunT E A.sub Fr (A.sel M φ Fr).dat.lab z)
      fun σ => ∃ μ5, σ = ⟨frame (sr2h2qcfzpRegs z (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ) ++ [0]), μ5⟩ ∧
        Sr2h2qcfzqPre M A φ Fr ξ μ5 z ∧ ∀ x, x < z.RE → μ5 x = μ x := by
  have hpro := sr2h2qcfzp_pro (P := P) (d := d) H.hStd z _ (sr2h2qcfzq_rd' H)
  have hrun := sr2h2qcfzc3_run (P := P) (d := d) H hl hpl hd hn4 hpw hnb htw
  light_piece hpro with σ rfl
  light_piece hrun using sr2h2qcfzqRunT with σ ⟨μc, μz, μ1, μ2, μ3, μ4, μ5, hσ, hrest⟩
  exact ⟨μ5, hσ, sr2h2qcfzq_pre3 (μc := μc) (μz := μz) (μ1 := μ1) (μ2 := μ2) (μ3 := μ3) (μ4 := μ4) (μ5 := μ5) H hrest,
    sr2h2qcfzw_below (μc := μc) (μz := μz) (μ1 := μ1) (μ2 := μ2) (μ3 := μ3) (μ4 := μ4) (μ5 := μ5) H hrest⟩

theorem sr2h2qcfzw_runK {o : ℕ} {M N0 kT K k : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    {P : Program} {d : ℕ}
    (H : Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z)
    (hl : Sr2h2qcfzc3Pl P o) (hpl : P[o + 1 + 33]? = some sr2h2qcfw2Copy) (hlK : Sr2h2qcfzkPl P (o + 2 + 37))
    (hd : d + 5 ≤ E.lim.depth) (hn4 : 4 ≤ z.n)
    (hpw : (2 * ((Fr.F.dims.ACU ^ Fr.F.t : ℕ) : ℤ) + 2) ≤ E.lim.word)
    (hnb : (2 * (Fr.F.nBin : ℤ) + 2) ≤ E.lim.word) (htw : (Fr.F.t : ℤ) ≤ E.lim.word)
    (TK : ℕ)
    (hTK : ∀ μ5, Sr2h2qcfzqPre M A φ Fr ξ μ5 z → (sr2h2qcfzkG z μ5).BT + 100 ≤ TK)
    (hX : ∀ μ5, Sr2h2qcfzqPre M A φ Fr ξ μ5 z →
      Sr2h2qcfzkEx3 K k A.sub Fr (A.sel M φ Fr).dat.lab E.lim z E.csr.lOff) :
    Ends E.lim P d ((sr2h2qcfzpPro ;; sr2h2qcfzpCopies o ;; sr2h2qcfzqZero o ;; sr2h2qcfzpCallP o ;;
        sr2h2qcfzpCallR o ;; sr2h2qcfzpCallG o ;; sr2h2qcfzpCallC o ;; sr2h2qcfzpCallOB o) ;;
        sr2h2qcfzkCallK (o + 2 + 37))
      ⟨frame [(((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).TC : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).nPools : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).POOLIN : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).BASE : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RA : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RB : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RC : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RD : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RE : ℕ) : ℤ)], μ⟩
      (3155 + sr2h2qcfzqRunT E A.sub Fr (A.sel M φ Fr).dat.lab z + TK)
      fun σ => ∃ μ5 μ' : ℕ → ℤ,
        σ = ⟨frame (sr2h2qcfzpRegs z (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ) ++ [0]), μ'⟩ ∧
        Sr2h2qcfzqPre M A φ Fr ξ μ5 z ∧ (∀ x, x < z.RE → μ5 x = μ x) ∧
        Sr2h2qcfkBodyOK E.lim (sr2h2qcfzkG z μ5) E A.sub Fr (A.sel M φ Fr).dat.lab ∧
        μ' z.CNT = (((sr2hp2cKeys E A.sub Fr (A.sel M φ Fr).dat.lab).length : ℕ) : ℤ) ∧
        SegN μ' z.KEYS (sr2h2qcfkKeyW E A.sub Fr (A.sel M φ Fr).dat.lab) ∧
        SegN μ' z.PRW (sr2h2qcfkPrwW E A.sub Fr (A.sel M φ Fr).dat.lab) ∧
        SegN μ' z.LAY (sr2h2qcfkLayW E A.sub Fr (A.sel M φ Fr).dat.lab) ∧
        SegN μ' z.LAYI ((sr2h2qcfzkG z μ5).layIG (sr2h2qcfzkG z μ5).nT) ∧
        ∀ x, ¬ (sr2h2qcfzkG z μ5).Wg x → μ' x = μ5 x := by
  have hpre := sr2h2qcfzw_prefix H hl hpl hd hn4 hpw hnb htw
  have hrd := sr2h2qcfzq_rd' H
  have hz := sr2h2qcfzp_Z H.hStd z hrd.hsp hrd.hn1
  refine Ends.seq _ TK (hpre.mono le_rfl ?_) le_rfl
  rintro σ ⟨μ5, rfl, hP, hb⟩
  have hXP := hX μ5 hP
  have hOK := sr2h2qcfzk_bodyOK hP.1 hXP
  have hK := sr2h2qcfzk_callK (d := d) H.hStd hlK (by omega) z (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ) hz hOK
  refine (hK.mono (hTK μ5 hP) ?_)
  rintro σ ⟨μ', rfl, h1⟩
  exact ⟨μ5, μ', rfl, hP, hb, hOK, h1⟩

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
Prefix `sr2h2qcfzb`. `sr2h2qcfzb_env`: from `Sr2h2qcfzbIn` an `Sr2h2qcfw2Env` whose arrays are the memory words (read with `toNat`),
sizes are the data sizes and `Mem μ` holds. `sr2h2qcfzb_lay_le`: the sizes of the inputs are below `TJ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzb_lay_le (z : Sr2h2qcfzbLay) :
    z.RD + 6 * z.nRD ≤ z.TJ ∧ z.PCL + z.n * z.nSub ≤ z.TJ ∧ z.PH + z.nCls ≤ z.TJ ∧
    z.ORIG + z.nSub ≤ z.TJ ∧ z.CO + (z.n * z.nSub + 1) ≤ z.TJ ∧ z.CJ + z.ncj ≤ z.TJ ∧
    z.JINV + z.n ≤ z.TJ ∧ z.TJ + 5 * z.cap ≤ z.space ∧ z.LO ≤ z.RD ∧ z.JINV + z.n ≤ z.PAR := by
  have := z.hTJ; have := z.hCNT; have := z.hPRT; have := z.hLAYI
  have := z.hPRW; have := z.hKEYS; have := z.hSOFF; have := z.hSW; have := z.hCOFF; have := z.hCW
  have := z.hPAR; have := z.hJINV; have := z.hCJ; have := z.hCO; have := z.hORIG; have := z.hPH
  have := z.hPCL; have := z.hRD; have := z.hspace
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, z.hspace, z.hRD, z.hPAR⟩ <;> omega

theorem sr2h2qcfzb_rdnn {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
    (lab : Sr2lvtLab E.x.n E.x.n nSub) {q : ℕ} (hq : q < (sr2h2qcfzbAll E sub Fr lab).length)
    {f : ℕ} (hf : f < 6) : 0 ≤ ((sr2h2qcfzbAll E sub Fr lab).getD q []).getD f 0 := by
  obtain ⟨τ, hτ, x, hx, -, -, -, -, ew⟩ := sr2h2qcfzb_words E sub Fr lab hq
  rw [ew f hf]
  interval_cases f <;> simp [sr2h2qcfrrRec]

/-- Every cell of `CJ` below the offset of key `k` holds a name below `n`. -/
theorem sr2h2qcfzb_cj_lt {n nSub : ℕ} (hn : 0 < n) {μ : ℕ → ℤ} {CJ : ℕ} (clo sb : ℕ → ℕ)
    (hSeg : ∀ k < n * nSub, SegN μ (CJ + sr2h2qcfgPre clo n nSub sb k)
      ((sr2h2qcfgCl clo n nSub sb (n * n) k).map (· % n))) :
    ∀ k ≤ n * nSub, ∀ p < sr2h2qcfgPre clo n nSub sb k, ∃ y : ℕ, μ (CJ + p) = y ∧ y < n := by
  intro k
  induction k with
  | zero => intro _ p hp; simp [sr2h2qcfg_pre_zero] at hp
  | succ k ih =>
    intro hk p hp
    rw [sr2h2qcfg_pre_succ] at hp
    by_cases h : p < sr2h2qcfgPre clo n nSub sb k
    · exact ih (by omega) p h
    · have hl : p - sr2h2qcfgPre clo n nSub sb k <
          ((sr2h2qcfgCl clo n nSub sb (n * n) k).map (· % n)).length := by
        simp only [List.length_map, sr2h2qcfgCnt] at hp ⊢; omega
      have := (hSeg k (by omega)).getElem hl
      refine ⟨((sr2h2qcfgCl clo n nSub sb (n * n) k).map (· % n))[p - sr2h2qcfgPre clo n nSub sb k], ?_, ?_⟩
      · have e : CJ + p = CJ + sr2h2qcfgPre clo n nSub sb k + (p - sr2h2qcfgPre clo n nSub sb k) := by omega
        rw [e, this]
      · simp only [List.getElem_map]; exact Nat.mod_lt _ hn

/-- The defining equations of the environment built by `sr2h2qcfzb_env`. -/
structure Sr2h2qcfzbEnvEq {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
    (lab : Sr2lvtLab E.x.n E.x.n nSub) {lim : Limits} (μ : ℕ → ℤ) (z : Sr2h2qcfzbLay) (clo sb : ℕ → ℕ)
    (e : Sr2h2qcfw2Env lim) : Prop where
  hnRD : e.nRD = (sr2h2qcfzbAll E sub Fr lab).length
  hn : e.n = E.x.n
  hnSub : e.nSub = nSub
  hnCls : e.nCls = Fr.F.nCls
  hncj : e.ncj = sr2h2qcfgPre clo E.x.n nSub sb (E.x.n * nSub)
  hRD : e.RD = z.RD
  hPCL : e.PCL = z.PCL
  hPH : e.PH = z.PH
  hORIG : e.ORIG = z.ORIG
  hMW : e.MW = 2 ^ E.w
  hCO : e.CO = z.CO
  hCJ : e.CJ = z.CJ
  hJINV : e.JINV = z.JINV
  hTJ : e.TJ = z.TJ
  hcap : e.cap = z.cap
  hrd : ∀ i f, e.rd i f = (μ (z.RD + 6 * i + f)).toNat
  horig : ∀ a, e.orig a = (μ (z.ORIG + a)).toNat
  hpcl : ∀ w, e.pcl w = (μ (z.PCL + w)).toNat
  hph : ∀ c, e.ph c = (μ (z.PH + c)).toNat
  hco : ∀ q, e.co q = (μ (z.CO + q)).toNat
  hcj : ∀ p, e.cj p = (μ (z.CJ + p)).toNat
  hjinv : ∀ j, e.jinv j = 0

section Env

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {nPools : ℕ} {orig : Fin nSub → Fin nPools} {lim : Limits}
  {μ : ℕ → ℤ} {z : Sr2h2qcfzbLay} {LI : List ℕ} {clo sb : ℕ → ℕ}

set_option maxHeartbeats 3200000 in
theorem sr2h2qcfzb_env (hI : Sr2h2qcfzbIn sub Fr lab orig lim μ z LI clo sb) (hn1 : 0 < E.x.n) :
    ∃ e : Sr2h2qcfw2Env lim, Sr2h2qcfzbEnvEq sub Fr lab μ z clo sb e ∧ e.Mem μ := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, -, -⟩ := sr2h2qcfzb_lay_le z
  have hn := hI.hn; have hs := hI.hnSub; have hc := hI.hnCls; have hsp := hI.hspace
  have hRD := hI.hnRD
  have hncj := hI.hncj
  rw [hn, hs] at l2 l5
  rw [hc] at l3
  have : NeZero (2 ^ E.w) := ⟨by positivity⟩
  -- the arrays
  have hrd : ∀ i < (sr2h2qcfzbAll E sub Fr lab).length, ∀ f < 6, ∃ k : ℕ, μ (z.RD + 6 * i + f) = k ∧
      (f = 1 → k < E.x.n) ∧ (f = 2 → k < nSub) ∧ (f = 3 → k < E.x.n) ∧ (f = 4 → k < nSub) := by
    intro i hi f hf
    obtain ⟨x, w1, w2, w3, w4⟩ := sr2h2qcfzb_rdw sub Fr lab hi
    have hm := hI.hRD i hi f hf
    have hnn := sr2h2qcfzb_rdnn sub Fr lab hi hf
    refine ⟨((μ (z.RD + 6 * i + f)).toNat), (Int.toNat_of_nonneg (hm ▸ hnn)).symm, ?_, ?_, ?_, ?_⟩
    · rintro rfl; rw [hm, w1] at *; simp only [Int.toNat_natCast]; exact x.1.1.isLt
    · rintro rfl; rw [hm, w2]; simp only [Int.toNat_natCast]; exact x.1.2.isLt
    · rintro rfl; rw [hm, w3]; simp only [Int.toNat_natCast]; exact x.2.1.isLt
    · rintro rfl; rw [hm, w4]; simp only [Int.toNat_natCast]; exact x.2.2.isLt
  have hpcl : ∀ w < E.x.n * nSub, ∃ k : ℕ, μ (z.PCL + w) = k ∧ k < Fr.F.nCls := by
    intro w hw
    have hs0 : 0 < nSub := by
      rcases Nat.eq_zero_or_pos nSub with h | h
      · subst h; simp at hw
      · exact h
    have hv : w / nSub < E.x.n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hw)
    have ha : w % nSub < nSub := Nat.mod_lt _ hs0
    have := hI.hPCL ⟨w / nSub, hv⟩ ⟨w % nSub, ha⟩
    simp only [] at this
    rw [Nat.div_add_mod'] at this
    exact ⟨_, this, (Fr.F.cls (⟨w / nSub, hv⟩, ⟨w % nSub, ha⟩)).isLt⟩
  have hph : ∀ c < Fr.F.nCls, ∃ k : ℕ, μ (z.PH + c) = k ∧ k < 2 ^ E.w :=
    fun c hc => ⟨_, hI.hPH ⟨c, hc⟩, ZMod.val_lt _⟩
  have hor : ∀ a < nSub, ∃ k : ℕ, μ (z.ORIG + a) = k ∧ k ≤ lim.space := fun a ha =>
    ⟨_, hI.hORIG ⟨a, ha⟩, by have := (orig ⟨a, ha⟩).isLt; have := hI.hpools; omega⟩
  have hco : ∀ q ≤ E.x.n * nSub, ∃ k : ℕ, μ (z.CO + q) = k ∧ k = sr2h2qcfgPre clo E.x.n nSub sb q :=
    fun q hq => ⟨_, hI.hCO q hq, rfl⟩
  have hcj : ∀ p < sr2h2qcfgPre clo E.x.n nSub sb (E.x.n * nSub), ∃ k : ℕ, μ (z.CJ + p) = k ∧ k < E.x.n :=
    fun p hp => sr2h2qcfzb_cj_lt hn1 clo sb hI.hSeg _ le_rfl p hp
  have hwd : 64 * (2 ^ E.w + E.x.n * nSub + E.x.n + nSub + Fr.F.nCls +
      sr2h2qcfgPre clo E.x.n nSub sb (E.x.n * nSub) + (sr2h2qcfzbAll E sub Fr lab).length + z.cap + 1) ≤
      lim.word := hI.hword
  -- the environment
  refine ⟨{
      nRD := (sr2h2qcfzbAll E sub Fr lab).length
      n := E.x.n
      nSub := nSub
      nCls := Fr.F.nCls
      ncj := sr2h2qcfgPre clo E.x.n nSub sb (E.x.n * nSub)
      RD := z.RD
      PCL := z.PCL
      PH := z.PH
      ORIG := z.ORIG
      MW := 2 ^ E.w
      CO := z.CO
      CJ := z.CJ
      JINV := z.JINV
      TJ := z.TJ
      cap := z.cap
      rd := fun i f => (μ (z.RD + 6 * i + f)).toNat
      pcl := fun w => (μ (z.PCL + w)).toNat
      ph := fun c => (μ (z.PH + c)).toNat
      orig := fun a => (μ (z.ORIG + a)).toNat
      co := fun q => (μ (z.CO + q)).toNat
      cj := fun p => (μ (z.CJ + p)).toNat
      jinv := fun _ => 0
      hrdB := ?_
      hpclB := ?_
      hphB := ?_
      horigB := ?_
      hcoM := ?_
      hcoB := ?_
      hcjB := ?_
      hjinvB := fun _ _ => Nat.zero_le _
      spRD := ?_
      spPCL := ?_
      spPH := ?_
      spORIG := ?_
      spCO := ?_
      spCJ := ?_
      spJ := ?_
      spW := ?_
      dRD := Or.inl ?_
      dPCL := Or.inl ?_
      dPH := Or.inl ?_
      dORIG := Or.inl ?_
      dCO := Or.inl ?_
      dCJ := Or.inl ?_
      dJ := Or.inl ?_
      hsw := hI.hsw
      hword := hwd }, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩, ?_⟩
  · intro i hi
    obtain ⟨k1, h1, a1, -, -, -⟩ := hrd i hi 1 (by norm_num)
    obtain ⟨k2, h2, -, a2, -, -⟩ := hrd i hi 2 (by norm_num)
    obtain ⟨k3, h3, -, -, a3, -⟩ := hrd i hi 3 (by norm_num)
    obtain ⟨k4, h4, -, -, -, a4⟩ := hrd i hi 4 (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (μ (z.RD + 6 * i + 1)).toNat < E.x.n; rw [h1, Int.toNat_natCast]; exact a1 rfl
    · show (μ (z.RD + 6 * i + 2)).toNat < nSub; rw [h2, Int.toNat_natCast]; exact a2 rfl
    · show (μ (z.RD + 6 * i + 3)).toNat < E.x.n; rw [h3, Int.toNat_natCast]; exact a3 rfl
    · show (μ (z.RD + 6 * i + 4)).toNat < nSub; rw [h4, Int.toNat_natCast]; exact a4 rfl
  · intro w hw
    obtain ⟨k, h, a⟩ := hpcl w hw
    show (μ (z.PCL + w)).toNat < Fr.F.nCls; rw [h, Int.toNat_natCast]; exact a
  · intro c hc
    obtain ⟨k, h, a⟩ := hph c hc
    show (μ (z.PH + c)).toNat < 2 ^ E.w; rw [h, Int.toNat_natCast]; exact a
  · intro a ha
    obtain ⟨k, h, b⟩ := hor a ha
    show (μ (z.ORIG + a)).toNat ≤ lim.space; rw [h, Int.toNat_natCast]; exact b
  · intro q q' hq hq'
    obtain ⟨k, h, e⟩ := hco q (by omega)
    obtain ⟨k', h', e'⟩ := hco q' hq'
    show (μ (z.CO + q)).toNat ≤ (μ (z.CO + q')).toNat
    rw [h, h', Int.toNat_natCast, Int.toNat_natCast, e, e']
    exact sr2h2qcfg_pre_mono _ _ _ _ hq
  · obtain ⟨k, h, e⟩ := hco (E.x.n * nSub) le_rfl
    show (μ (z.CO + E.x.n * nSub)).toNat ≤ sr2h2qcfgPre clo E.x.n nSub sb (E.x.n * nSub)
    rw [h, Int.toNat_natCast, e]
  · intro p hp
    obtain ⟨k, h, a⟩ := hcj p hp
    show (μ (z.CJ + p)).toNat < E.x.n; rw [h, Int.toNat_natCast]; exact a
  · show z.RD + 6 * (sr2h2qcfzbAll E sub Fr lab).length ≤ lim.space; omega
  · show z.PCL + E.x.n * nSub ≤ lim.space; omega
  · show z.PH + Fr.F.nCls ≤ lim.space; omega
  · show z.ORIG + nSub ≤ lim.space; omega
  · show z.CO + E.x.n * nSub + 1 ≤ lim.space; omega
  · show z.CJ + sr2h2qcfgPre clo E.x.n nSub sb (E.x.n * nSub) ≤ lim.space; omega
  · show z.JINV + E.x.n ≤ lim.space; omega
  · show z.TJ + 5 * z.cap ≤ lim.space; omega
  · show z.RD + 6 * (sr2h2qcfzbAll E sub Fr lab).length ≤ z.TJ; omega
  · show z.PCL + E.x.n * nSub ≤ z.TJ; omega
  · show z.PH + Fr.F.nCls ≤ z.TJ; omega
  · show z.ORIG + nSub ≤ z.TJ; omega
  · show z.CO + E.x.n * nSub + 1 ≤ z.TJ; omega
  · show z.CJ + sr2h2qcfgPre clo E.x.n nSub sb (E.x.n * nSub) ≤ z.TJ; omega
  · show z.JINV + E.x.n ≤ z.TJ; omega
  · have hnn : ∀ x (k : ℕ), μ x = k → μ x = ((μ x).toNat : ℤ) := fun x k h => by rw [h, Int.toNat_natCast]
    refine ⟨fun i hi f hf => ?_, fun w hw => ?_, fun c hc => ?_, fun a ha => ?_, fun q hq => ?_,
      fun p hp => ?_, fun j hj => ?_⟩
    · obtain ⟨k, h, -⟩ := hrd i hi f hf; exact hnn _ _ h
    · obtain ⟨k, h, -⟩ := hpcl w hw; exact hnn _ _ h
    · obtain ⟨k, h, -⟩ := hph c hc; exact hnn _ _ h
    · obtain ⟨k, h, -⟩ := hor a ha; exact hnn _ _ h
    · obtain ⟨k, h, -⟩ := hco q hq; exact hnn _ _ h
    · obtain ⟨k, h, -⟩ := hcj p hp; exact hnn _ _ h
    · exact hI.hJ0 j hj
end Env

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
Prefix `sr2h2qcfzb`. `sr2h2qcfzbRunM μ CO CJ k` is the run of key `k` as read by the layer procedure (`Sr2h2qcfw2Env.run`).
`sr2h2qcfzb_runM_eq`: it equals the `% n` names of G's cell list; `sr2h2qcfzb_cl_sorted`: that list is sorted.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The run of key `k` read from `CO`/`CJ`. -/
def sr2h2qcfzbRunM (μ : ℕ → ℤ) (CO CJ k : ℕ) : List ℕ :=
  (List.range ((μ (CO + (k + 1))).toNat - (μ (CO + k)).toNat)).map fun u =>
    (μ (CJ + (μ (CO + k)).toNat + u)).toNat

theorem sr2h2qcfzb_runM_eq {n nSub : ℕ} (hn : 0 < n) {μ : ℕ → ℤ} {CO CJ : ℕ} (clo sb : ℕ → ℕ)
    (hCO : ∀ i ≤ n * nSub, μ (CO + i) = (sr2h2qcfgPre clo n nSub sb i : ℕ))
    (hSeg : ∀ k < n * nSub, SegN μ (CJ + sr2h2qcfgPre clo n nSub sb k)
      ((sr2h2qcfgCl clo n nSub sb (n * n) k).map (· % n)))
    {k : ℕ} (hk : k < n * nSub) :
    sr2h2qcfzbRunM μ CO CJ k = (sr2h2qcfgCl clo n nSub sb (n * n) k).map (· % n) := by
  unfold sr2h2qcfzbRunM
  rw [hCO k hk.le, hCO (k + 1) hk, Int.toNat_natCast, Int.toNat_natCast, sr2h2qcfg_pre_succ]
  have hc : sr2h2qcfgCnt clo n nSub sb (n * n) k = (sr2h2qcfgCl clo n nSub sb (n * n) k).length := rfl
  have e : sr2h2qcfgPre clo n nSub sb k + sr2h2qcfgCnt clo n nSub sb (n * n) k -
      sr2h2qcfgPre clo n nSub sb k = (sr2h2qcfgCl clo n nSub sb (n * n) k).length := by omega
  rw [e]
  apply List.ext_getElem
  · simp
  · intro u h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hu : u < ((sr2h2qcfgCl clo n nSub sb (n * n) k).map (· % n)).length := by simpa using h2
    have := (hSeg k hk).getElem hu
    rw [this]
    simp only [List.getElem_map, Int.toNat_natCast]

/-- The cell list of a key is ascending in `% n` (all its cells have the same row block). -/
theorem sr2h2qcfzb_cl_sorted {n nSub : ℕ} (clo sb : ℕ → ℕ) (hsbl : ∀ j, sb j < nSub) (key : ℕ) :
    ((sr2h2qcfgCl clo n nSub sb (n * n) key).map (· % n)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  unfold sr2h2qcfgCl
  have hlt : ((List.range (n * n)).filter fun q =>
      decide (0 < sr2h2qcfgD clo q ∧ sr2h2qcfgKey n nSub sb q = key)).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  refine List.Pairwise.imp_of_mem ?_ hlt
  intro a b ha hb hab
  simp only [List.mem_filter, decide_eq_true_eq] at ha hb
  have ha2 := ha.2.2
  have hb2 := hb.2.2
  unfold sr2h2qcfgKey at ha2 hb2
  have := sr2h2qcfzb_key_inj (hsbl _) (hsbl _) (ha2.trans hb2.symm)
  by_cases hn : n = 0
  · subst hn; simp at ha
  · have hdiv : a / n = b / n := this.1
    have h1 := Nat.div_add_mod a n
    have h2 := Nat.div_add_mod b n
    rw [hdiv] at h1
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
Prefix `sr2h2qcfzb`. `sr2h2qcfzbDD_eqs`: the fields of `sr2h2qcfzbDD LI kk` (rows, columns, slab, parameters) in terms of the key.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section DDEqs

variable {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2h2qcfzb_slab_filt (τ h : ℕ) :
    sr2h2qcfw2Filt (fun u => (((sr2hpcSlab E sub Fr lab τ)[u]?).map Fin.val).getD 0) (fun i => i % 2) h
      (sr2hpcSlab E sub Fr lab τ).length = (sr2hpcSlabH E sub Fr lab τ h).map Fin.val := by
  unfold sr2h2qcfw2Filt sr2hpcSlabH
  have hm : (List.range (sr2hpcSlab E sub Fr lab τ).length).map
      (fun u => (((sr2hpcSlab E sub Fr lab τ)[u]?).map Fin.val).getD 0) =
      (sr2hpcSlab E sub Fr lab τ).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro u h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getElem?_eq_getElem (by simpa using h2)]
      simp
  rw [hm, List.filter_map]
  congr 1

theorem sr2h2qcfzbDD_eqs {LI : List ℕ} {kk : ℕ} (hkk : kk < (sr2hp2cKeys E sub Fr lab).length) :
    let k := (sr2hp2cKeys E sub Fr lab)[kk]
    let d := sr2h2qcfzbDD sub Fr lab LI kk
    d.R = (sr2hp2cRowsK E sub Fr lab k.1.val k.2.2.1 k.2.2.2).length ∧
    d.cs = (sr2hp2cColCh E sub Fr lab k.1.val (k.2.2.2 / 2)).map Fin.val ∧
    d.slab = (sr2hpcSlabH E sub Fr lab k.1.val (k.2.2.2 % 2)).map Fin.val ∧
    d.tail = (if (sr2hpcParT E lab k.1.val).tail then 1 else 0) ∧
    d.N = (sr2hpcParT E lab k.1.val).N ∧ d.f = (sr2hpcParT E lab k.1.val).f.val ∧
    d.ev = (sr2hpcParT E lab k.1.val).e ∧ d.wRed = (sr2hpcParT E lab k.1.val).wRed ∧
    d.s = (sr2hpcParT E lab k.1.val).s ∧
    (∀ r, d.rowv r = (((sr2hp2cRowsK E sub Fr lab k.1.val k.2.2.1 k.2.2.2)[r]?).map fun x => x.1.val).getD 0) := by
  intro k d
  have hd : d = sr2h2qcfzbDD sub Fr lab LI kk := rfl
  have hk := List.getElem_mem hkk
  generalize hKK : (sr2hp2cKeys E sub Fr lab)[kk] = k' at hk
  have hk' : k = k' := hKK
  subst hk'
  clear hk hKK
  have hsl : d.slab = (sr2hpcSlabH E sub Fr lab k.1.val (k.2.2.2 % 2)).map Fin.val := by
    have e1 : d.par = k.2.2.2 % 2 := by
      rw [hd]; unfold sr2h2qcfzbDD; rw [dif_pos hkk]; rfl
    have e2 : d.sCnt = (sr2hpcSlab E sub Fr lab k.1.val).length := by
      show d.s1 - d.s0 = _
      rw [hd]; unfold sr2h2qcfzbDD; rw [dif_pos hkk]; simp only [k]; omega
    have e3 : d.xs = fun u => (((sr2hpcSlab E sub Fr lab k.1.val)[u]?).map Fin.val).getD 0 := by
      rw [hd]; unfold sr2h2qcfzbDD; rw [dif_pos hkk]
    show sr2h2qcfw2Filt d.xs (fun i => i % 2) d.par d.sCnt = _
    rw [e1, e2, e3]
    exact sr2h2qcfzb_slab_filt sub Fr lab _ _
  rw [hd] at hsl ⊢
  unfold sr2h2qcfzbDD at hsl ⊢
  rw [dif_pos hkk] at hsl ⊢
  exact ⟨rfl, rfl, hsl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩


theorem sr2h2qcfzb_zmod_sub {w : ℕ} (a b : ZMod (2 ^ w)) :
    (a - b).val = if a.val < b.val then a.val + 2 ^ w - b.val else a.val - b.val := by
  have : NeZero (2 ^ w) := ⟨by positivity⟩
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  split_ifs with h
  · have e : a - b = ((a.val + 2 ^ w - b.val : ℕ) : ZMod (2 ^ w)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
      have : ((2 ^ w : ℕ) : ZMod (2 ^ w)) = 0 := ZMod.natCast_self _
      push_cast at this
      rw [Nat.cast_pow, Nat.cast_ofNat] at *
      simp [this]
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · exact ZMod.val_sub (by omega)

/-- Reading a layer from the four words of an RD row. -/
def sr2h2qcfzbDec (n nSub : ℕ) (rd : ℕ → ℕ → ℕ) (x0 : (Fin n × Fin nSub) × (Fin n × Fin nSub)) (idx : ℕ) :
    (Fin n × Fin nSub) × (Fin n × Fin nSub) :=
  if h : rd idx 1 < n ∧ rd idx 2 < nSub ∧ rd idx 3 < n ∧ rd idx 4 < nSub then
    ((⟨rd idx 1, h.1⟩, ⟨rd idx 2, h.2.1⟩), (⟨rd idx 3, h.2.2.1⟩, ⟨rd idx 4, h.2.2.2⟩))
  else x0

theorem sr2h2qcfzb_dec_of {n nSub : ℕ} {rd : ℕ → ℕ → ℕ} {x0 : (Fin n × Fin nSub) × (Fin n × Fin nSub)}
    {idx : ℕ} {x : (Fin n × Fin nSub) × (Fin n × Fin nSub)} (h1 : rd idx 1 = x.1.1.val)
    (h2 : rd idx 2 = x.1.2.val) (h3 : rd idx 3 = x.2.1.val) (h4 : rd idx 4 = x.2.2.val) :
    sr2h2qcfzbDec n nSub rd x0 idx = x := by
  have h : rd idx 1 < n ∧ rd idx 2 < nSub ∧ rd idx 3 < n ∧ rd idx 4 < nSub :=
    ⟨h1 ▸ x.1.1.isLt, h2 ▸ x.1.2.isLt, h3 ▸ x.2.1.isLt, h4 ▸ x.2.2.isLt⟩
  unfold sr2h2qcfzbDec
  rw [dif_pos h]
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  simp only [Prod.mk.injEq, Fin.ext_iff]
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

theorem sr2h2qcfzb_layL_len :
    (sr2h2qcfzbLayL sub Fr lab).length =
      sr2h2qcfkLayOff E sub Fr lab (sr2h2qcfkTC E sub Fr lab).length := by
  unfold sr2h2qcfzbLayL sr2h2qcfkLayOff sr2h2qcfkNL
  rw [List.take_length, List.length_flatMap]
  simp [List.length_flatMap]

theorem sr2h2qcfzbDD_LS {LI : List ℕ} {kk : ℕ} (hkk : kk < (sr2hp2cKeys E sub Fr lab).length) (r : ℕ) :
    ∀ idx ∈ (sr2h2qcfzbDD sub Fr lab LI kk).LS r, ∃ m < ((sr2h2qcfzbDD sub Fr lab LI kk).LS r).length,
      idx = LI.getD ((sr2h2qcfzbDD sub Fr lab LI kk).lo r + m) 0 := by
  intro idx hm
  have hm' := hm
  unfold sr2h2qcfzbDD at hm' ⊢
  rw [dif_pos hkk] at hm' ⊢
  simp only [List.mem_map, List.mem_range] at hm'
  obtain ⟨m, hmlt, rfl⟩ := hm'
  exact ⟨m, by simpa using hmlt, rfl⟩

end DDEqs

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
Prefix `sr2h2qcfzb`. `sr2h2qcfzb_link`: for the data `sr2h2qcfzbDD LI kk` and the environment of `sr2h2qcfzb_env`, the link `Sr2h2qcfw2Link` to the
merged geometry `S.geo2 orig S.Fr.ξ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 6400000 in
theorem sr2h2qcfzb_link {E : Sr2PlanEnv} {M nPools : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)
    (orig : Fin S.nSub → Fin nPools) {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzbLay} {LI : List ℕ}
    {clo sb : ℕ → ℕ} (hI : Sr2h2qcfzbIn S.sub S.Fr S.dat.lab orig lim μ z LI clo sb) (hn1 : 0 < E.x.n)
    {e : Sr2h2qcfw2Env lim} (hE : Sr2h2qcfzbEnvEq S.sub S.Fr S.dat.lab μ z clo sb e)
    (K : Sr2h2qcfw2Glob lim) (hKe : K.e = e) {kk : ℕ} (hk : kk < (S.geo2 orig S.Fr.ξ).nPc) :
    Nonempty (Sr2h2qcfw2Link (S.geo2 orig S.Fr.ξ) ⟨kk, hk⟩ K (sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI kk)) := by
  subst hKe
  have hkk : kk < (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length := hk
  obtain ⟨hR_, hcs_, hsl_, htail_, hN_, hf_, hev_, hwR_, hs_, hrv_⟩ :=
    sr2h2qcfzbDD_eqs S.sub S.Fr S.dat.lab (LI := LI) hkk
  set x0 : (Fin E.x.n × Fin S.nSub) × (Fin E.x.n × Fin S.nSub) :=
    ((⟨0, hn1⟩, S.sub ⟨0, hn1⟩), (⟨0, hn1⟩, S.sub ⟨0, hn1⟩)) with hx0
  have hnS : K.e.nSub = S.nSub := hE.hnSub
  have hLlen := sr2h2qcfzb_layL_len S.sub S.Fr S.dat.lab
  -- the words of a layer row
  have hrdw : ∀ idx (h : idx < (sr2h2qcfzbAll E S.sub S.Fr S.dat.lab).length) f (hf : f < 6) (v : ℕ),
      ((sr2h2qcfzbAll E S.sub S.Fr S.dat.lab).getD idx []).getD f 0 = (v : ℤ) → K.e.rd idx f = v := by
    intro idx h f hf v hv
    rw [hE.hrd, hI.hRD idx h f hf, hv, Int.toNat_natCast]
  have hidx : ∀ g (hg : g < (sr2h2qcfzbLayL S.sub S.Fr S.dat.lab).length),
      K.e.rd (LI.getD g 0) 1 = ((sr2h2qcfzbLayL S.sub S.Fr S.dat.lab)[g]).1.1.val ∧
      K.e.rd (LI.getD g 0) 2 = ((sr2h2qcfzbLayL S.sub S.Fr S.dat.lab)[g]).1.2.val ∧
      K.e.rd (LI.getD g 0) 3 = ((sr2h2qcfzbLayL S.sub S.Fr S.dat.lab)[g]).2.1.val ∧
      K.e.rd (LI.getD g 0) 4 = ((sr2h2qcfzbLayL S.sub S.Fr S.dat.lab)[g]).2.2.val := by
    intro g hg
    obtain ⟨hlt, w1, w2, w3, w4⟩ := hI.hLI g hg
    exact ⟨hrdw _ hlt 1 (by norm_num) _ w1, hrdw _ hlt 2 (by norm_num) _ w2,
      hrdw _ hlt 3 (by norm_num) _ w3, hrdw _ hlt 4 (by norm_num) _ w4⟩
  have hdecg : ∀ g (hg : g < (sr2h2qcfzbLayL S.sub S.Fr S.dat.lab).length),
      sr2h2qcfzbDec E.x.n S.nSub K.e.rd x0 (LI.getD g 0) = (sr2h2qcfzbLayL S.sub S.Fr S.dat.lab)[g] := by
    intro g hg
    obtain ⟨a1, a2, a3, a4⟩ := hidx g hg
    exact sr2h2qcfzb_dec_of a1 a2 a3 a4
  -- the layers of the rows are layer indices
  have hLSg : ∀ i < (sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI kk).R,
      ∀ idx ∈ (sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI kk).LS i,
      ∃ g, ∃ hg : g < (sr2h2qcfzbLayL S.sub S.Fr S.dat.lab).length, idx = LI.getD g 0 := by
    intro i hi idx hidxm
    have hrf := sr2h2qcfzb_rowFacts S.sub S.Fr S.dat.lab hI.hPRW hI.hLAYI hI.hLIlen hkk hi
    obtain ⟨m, hm, rfl⟩ := sr2h2qcfzbDD_LS S.sub S.Fr S.dat.lab hkk i idx hidxm
    exact ⟨_, by have := hrf.2.2.2.2.2; omega, rfl⟩
  refine ⟨
    { hn := hE.hn, hR := hR_, hcs := hcs_, hnd := sr2h2qcfzb_colCh_nodup S.sub S.Fr S.dat.lab _ _,
      hIlen := ?_, hI := ?_, hrowv := ?_, htail := ?_, hN := hN_, hf := hf_, he := hev_, hwRed := hwR_,
      hs := hs_, decode := sr2h2qcfzbDec E.x.n S.nSub K.e.rd x0,
      shF := fun x => sr2h2qcfw2Sh (2 ^ E.w) (K.e.ph (K.e.pcl (x.1.1.val * S.nSub + x.1.2.val)))
        (K.e.ph (K.e.pcl (x.2.1.val * S.nSub + x.2.2.val))),
      poolF := fun x => (orig x.1.2).val,
      run := fun x => sr2h2qcfzbRunM μ z.CO z.CJ (x.2.1.val * S.nSub + x.2.2.val),
      hLS := ?_, hsh := ?_, hpool := fun _ _ _ => rfl, hrun := ?_, hd3 := ?_, hshI := ?_,
      hpoolI := ?_, hrunI := ?_ }⟩
  · have h := congrArg List.length hsl_
    rw [List.length_map] at h
    exact h
  · intro i h1 h2
    exact (List.getElem_of_eq hsl_ h1).trans (List.getElem_map _)
  · intro r'
    have hl : r'.val < (sr2hp2cRowsK E S.sub S.Fr S.dat.lab ((sr2hp2cKeys E S.sub S.Fr S.dat.lab)[kk]).1.val
        ((sr2hp2cKeys E S.sub S.Fr S.dat.lab)[kk]).2.2.1 ((sr2hp2cKeys E S.sub S.Fr S.dat.lab)[kk]).2.2.2).length :=
      r'.isLt
    rw [hrv_, List.getElem?_eq_getElem hl]
    rfl
  · rw [htail_]
    show ((if (sr2hpcParT E S.dat.lab ((sr2hp2cKeys E S.sub S.Fr S.dat.lab)[kk]).1.val).tail then 1 else 0 : ℕ) : ℤ) = _
    have ht : ((S.geo2 orig S.Fr.ξ).pcs ⟨kk, hk⟩).tail =
        (sr2hpcParT E S.dat.lab ((sr2hp2cKeys E S.sub S.Fr S.dat.lab)[kk]).1.val).tail := rfl
    rw [ht]
    split_ifs <;> simp
  · intro i hi
    have hi' : i < (sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI kk).R := hR_ ▸ hi
    obtain ⟨h, e⟩ := sr2h2qcfzb_LS_eq S.sub S.Fr S.dat.lab
      (decode := sr2h2qcfzbDec E.x.n S.nSub K.e.rd x0) hdecg hkk hi'
    exact List.Perm.of_eq e
  · intro r' x hx
    have p1 : K.e.pcl (x.1.1.val * S.nSub + x.1.2.val) = (S.Fr.F.cls (x.1.1, x.1.2)).val := by
      rw [hE.hpcl, hI.hPCL x.1.1 x.1.2, Int.toNat_natCast]
    have p2 : K.e.pcl (x.2.1.val * S.nSub + x.2.2.val) = (S.Fr.F.cls (x.2.1, x.2.2)).val := by
      rw [hE.hpcl, hI.hPCL x.2.1 x.2.2, Int.toNat_natCast]
    have q1 : K.e.ph (S.Fr.F.cls (x.1.1, x.1.2)).val = (S.Fr.ξ (S.Fr.F.cls (x.1.1, x.1.2)).val).val := by
      rw [hE.hph, hI.hPH (S.Fr.F.cls (x.1.1, x.1.2)), Int.toNat_natCast]
    have q2 : K.e.ph (S.Fr.F.cls (x.2.1, x.2.2)).val = (S.Fr.ξ (S.Fr.F.cls (x.2.1, x.2.2)).val).val := by
      rw [hE.hph, hI.hPH (S.Fr.F.cls (x.2.1, x.2.2)), Int.toNat_natCast]
    show (S.Fr.ξ (S.Fr.F.cls x.1).val - S.Fr.ξ (S.Fr.F.cls x.2).val).val = _
    simp only [p1, p2, q1, q2]
    rw [sr2h2qcfzb_zmod_sub]
    unfold sr2h2qcfw2Sh
    rfl
  · intro r' x hx
    have hk' : x.2.1.val * S.nSub + x.2.2.val < E.x.n * S.nSub := by
      have i1 := x.2.1.isLt
      have i2 : x.2.2.val < S.nSub := x.2.2.isLt
      calc _ < (x.2.1.val + 1) * S.nSub := by rw [Nat.add_mul]; omega
        _ ≤ E.x.n * S.nSub := Nat.mul_le_mul_right _ i1
    show (sr2h2qcfzbRunM μ z.CO z.CJ (x.2.1.val * S.nSub + x.2.2.val)).Nodup ∧ _
    rw [sr2h2qcfzb_runM_eq hn1 clo sb hI.hCO hI.hSeg hk']
    obtain ⟨hnd', hmem⟩ := sr2h2qcfzb_run_spec E S.sub clo sb hI.hsbl hI.hsb hI.hpos x.2.1.val x.2.2.val
      x.2.1.isLt x.2.2.isLt
    refine ⟨hnd', fun j => (hmem j).trans ?_⟩
    constructor
    · rintro ⟨hj, h1, h2, hen⟩
      refine ⟨⟨j, hj⟩, rfl, ?_⟩
      unfold sr2hpcEn at hen
      obtain ⟨hs, hne⟩ := of_decide_eq_true hen
      exact ⟨decide_eq_true hs, decide_eq_true hne⟩
    · rintro ⟨jf, rfl, h1, h2⟩
      refine ⟨jf.isLt, x.2.1.isLt, x.2.2.isLt, ?_⟩
      unfold sr2hpcEn
      exact decide_eq_true ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  · intro i hi idx hm
    obtain ⟨g, hg, rfl⟩ := hLSg i hi idx hm
    obtain ⟨a1, a2, a3, a4⟩ := hidx g hg
    show K.e.rd _ 3 = (sr2h2qcfzbDec E.x.n S.nSub K.e.rd x0 _).2.1.val
    rw [hdecg g hg]; exact a3
  · intro i hi idx hm
    obtain ⟨g, hg, rfl⟩ := hLSg i hi idx hm
    obtain ⟨a1, a2, a3, a4⟩ := hidx g hg
    show sr2h2qcfw2Sh K.e.MW (K.e.ph (K.e.pcl (K.e.rd _ 1 * K.e.nSub + K.e.rd _ 2)))
      (K.e.ph (K.e.pcl (K.e.rd _ 3 * K.e.nSub + K.e.rd _ 4))) = sr2h2qcfw2Sh (2 ^ E.w) _ _
    rw [hdecg g hg, hE.hMW, hnS, a1, a2, a3, a4]
  · intro i hi idx hm
    obtain ⟨g, hg, rfl⟩ := hLSg i hi idx hm
    obtain ⟨a1, a2, a3, a4⟩ := hidx g hg
    show K.e.orig (K.e.rd _ 2) = (orig (sr2h2qcfzbDec E.x.n S.nSub K.e.rd x0 _).1.2).val
    rw [hdecg g hg, a2, hE.horig, hI.hORIG, Int.toNat_natCast]
  · intro i hi idx hm
    obtain ⟨g, hg, rfl⟩ := hLSg i hi idx hm
    obtain ⟨a1, a2, a3, a4⟩ := hidx g hg
    show K.e.run _ = sr2h2qcfzbRunM μ z.CO z.CJ ((sr2h2qcfzbDec E.x.n S.nSub K.e.rd x0 _).2.1.val * S.nSub +
      (sr2h2qcfzbDec E.x.n S.nSub K.e.rd x0 _).2.2.val)
    rw [hdecg g hg]
    simp only [Sr2h2qcfw2Env.run, Sr2h2qcfw2Env.key, sr2h2qcfzbRunM, hE.hco, hE.hcj, a3, a4, hnS, Nat.add_assoc]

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
Prefix `sr2h2qcfzb`. Monotonicity of the column and slab totals, `R > 0` for a key.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Num

variable {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2h2qcfzb_C0_mono {a b : ℕ} (h : a ≤ b) : sr2h2qcfzbC0 sub Fr lab a ≤ sr2h2qcfzbC0 sub Fr lab b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [sr2h2qcfzb_C0_succ]; omega

theorem sr2h2qcfzb_S0_mono {a b : ℕ} (h : a ≤ b) : sr2h2qcfzbS0 sub Fr lab a ≤ sr2h2qcfzbS0 sub Fr lab b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [sr2h2qcfzb_S0_succ]; omega

theorem sr2h2qcfzb_R_pos {LI : List ℕ} {kk : ℕ} (hkk : kk < (sr2hp2cKeys E sub Fr lab).length) :
    0 < (sr2h2qcfzbDD sub Fr lab LI kk).R := by
  obtain ⟨hR, -⟩ := sr2h2qcfzbDD_eqs sub Fr lab (LI := LI) hkk
  have hk := List.getElem_mem hkk
  obtain ⟨-, -, hrl⟩ := sr2h2qcfzb_blk sub Fr lab hk
  have hBR := sr2hpc_BR_pos (sr2hpcParT E lab ((sr2hp2cKeys E sub Fr lab)[kk]).1.val)
  rw [hR]
  unfold sr2hp2cRowsK sr2hpcCh
  simp only [List.length_take, List.length_drop]
  omega

theorem sr2h2qcfzbDD_eqs2 {LI : List ℕ} {kk : ℕ} (hkk : kk < (sr2hp2cKeys E sub Fr lab).length) :
    let k := (sr2hp2cKeys E sub Fr lab)[kk]
    let d := sr2h2qcfzbDD sub Fr lab LI kk
    d.τ = k.1.val ∧ d.cc = k.2.2.2 ∧ d.bC = sr2hpcBC (sr2hpcParT E lab k.1.val) ∧
    d.c0 = sr2h2qcfzbC0 sub Fr lab k.1.val ∧
    d.c1 = sr2h2qcfzbC0 sub Fr lab k.1.val + (sr2hpcCols E sub Fr lab k.1.val).length ∧
    d.s0 = sr2h2qcfzbS0 sub Fr lab k.1.val ∧
    d.s1 = sr2h2qcfzbS0 sub Fr lab k.1.val + (sr2hpcSlab E sub Fr lab k.1.val).length ∧
    (∀ u, d.xs u = (((sr2hpcSlab E sub Fr lab k.1.val)[u]?).map Fin.val).getD 0) := by
  intro k d
  have hd : d = sr2h2qcfzbDD sub Fr lab LI kk := rfl
  rw [hd]; unfold sr2h2qcfzbDD; rw [dif_pos hkk]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

end Num

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2h2qcfzb`. Record counts of prefixes of the layer list are bounded by the total count.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfzb_flat_prefix {α β : Type _} {l₁ l₂ : List α} (h : l₁ <+: l₂) (f : α → List β) :
    (l₁.flatMap f).length ≤ (l₂.flatMap f).length := by
  obtain ⟨t, rfl⟩ := h
  simp [List.flatMap_append]

theorem sr2h2qcfzb_Fl_prefix (LS : ℕ → List ℕ) {a b : ℕ} (h : a ≤ b) :
    sr2h2qcfw2Fl LS a <+: sr2h2qcfw2Fl LS b := by
  induction b, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ b _ ih => rw [sr2h2qcfw2Fl_succ]; exact ih.trans (List.prefix_append _ _)

/-- Capacity of the record list of the layers before `(r, m)` and of the layers of the row prefix. -/
theorem sr2h2qcfzb_cap_pre (LS : ℕ → List ℕ) (f : ℕ → List (ℕ × ℕ × ℕ × ℕ)) {R r m : ℕ} (hr : r < R) :
    ((sr2h2qcfw2Fl LS r ++ (LS r).take m).flatMap f).length ≤ ((sr2h2qcfw2Fl LS R).flatMap f).length := by
  apply sr2h2qcfzb_flat_prefix
  have h1 : sr2h2qcfw2Fl LS r ++ (LS r).take m <+: sr2h2qcfw2Fl LS (r + 1) := by
    rw [sr2h2qcfw2Fl_succ]
    exact List.prefix_append_right_inj _ |>.2 (List.take_prefix m (LS r))
  exact h1.trans (sr2h2qcfzb_Fl_prefix LS hr)

theorem sr2h2qcfzb_cap_all (LS : ℕ → List ℕ) (f : ℕ → List (ℕ × ℕ × ℕ × ℕ)) {R r : ℕ} (hr : r ≤ R) :
    ((sr2h2qcfw2Fl LS r).flatMap f).length ≤ ((sr2h2qcfw2Fl LS R).flatMap f).length :=
  sr2h2qcfzb_flat_prefix (sr2h2qcfzb_Fl_prefix LS hr) f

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
Prefix `sr2h2qcfzb`. `sr2h2qcfzb_run_idx`: the cell run of a layer row is sorted, nodup, below `n`. `sr2h2qcfzb_LS_lt`: the layers of the rows of a key are rows of RD.
`sr2h2qcfzb_cs_sorted`: the column names of a piece are strictly increasing.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzb_nodup_len {n : ℕ} {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n) :
    l.length ≤ n := by
  have := Finset.card_le_card (s := l.toFinset) (t := Finset.range n)
    (fun x hx => Finset.mem_range.2 (hlt x (List.mem_toFinset.1 hx)))
  rwa [List.toFinset_card_of_nodup hnd, Finset.card_range] at this



/-- Generic form of the `hcap` capacity fact of a piece. -/
theorem sr2h2qcfzb_hcap_gen {lim : Limits} (K : Sr2h2qcfw2Glob lim) (d : Sr2h2qcfw2PcData) (n B : ℕ)
    (hrl : ∀ idx < K.e.nRD, (K.e.run idx).length ≤ n)
    (hlt : ∀ r < d.R, ∀ idx ∈ d.LS r, idx < K.e.nRD)
    (hnInc : (K.A d).length ≤ B) (hcap : K.e.cap = B + n + 1) :
    ∀ r < d.R, ∀ m < (d.LS r).length,
      ((sr2h2qcfw2Fl d.LS r ++ (d.LS r).take m).flatMap (K.ek d).recs).length +
        ((K.ek d).co ((K.ek d).key ((d.LS r).getD m 0) + 1) -
          (K.ek d).co ((K.ek d).key ((d.LS r).getD m 0))) ≤ K.e.cap := by
  intro r hr m hm
  have h1 := sr2h2qcfzb_cap_pre d.LS (K.ek d).recs (r := r) (m := m) hr
  have h2 := hrl _ (hlt r hr _ (sr2h2qcfw2_getD_mem (d.LS r) hm))
  rw [Sr2h2qcfw2Env.run_length] at h2
  have h3 : (K.ek d).co ((K.ek d).key ((d.LS r).getD m 0) + 1) -
      (K.ek d).co ((K.ek d).key ((d.LS r).getD m 0)) =
      K.e.co (K.e.key ((d.LS r).getD m 0) + 1) - K.e.co (K.e.key ((d.LS r).getD m 0)) := rfl
  rw [h3]
  have h4 : (K.A d).length = ((sr2h2qcfw2Fl d.LS d.R).flatMap (K.ek d).recs).length := rfl
  omega

section Run

variable {E : Sr2PlanEnv} {M nPools : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)
    (orig : Fin S.nSub → Fin nPools) {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzbLay} {LI : List ℕ}
    {clo sb : ℕ → ℕ}

theorem sr2h2qcfzb_run_idx (hI : Sr2h2qcfzbIn S.sub S.Fr S.dat.lab orig lim μ z LI clo sb) (hn1 : 0 < E.x.n)
    {e : Sr2h2qcfw2Env lim} (hE : Sr2h2qcfzbEnvEq S.sub S.Fr S.dat.lab μ z clo sb e) {idx : ℕ}
    (hidx : idx < e.nRD) :
    (e.run idx).Pairwise (· ≤ ·) ∧ (e.run idx).Nodup ∧ ∀ j ∈ e.run idx, j < E.x.n := by
  have hq : idx < (sr2h2qcfzbAll E S.sub S.Fr S.dat.lab).length := hE.hnRD ▸ hidx
  obtain ⟨x, w1, w2, w3, w4⟩ := sr2h2qcfzb_rdw S.sub S.Fr S.dat.lab hq
  have r3 : e.rd idx 3 = x.2.1.val := by
    rw [hE.hrd, hI.hRD idx hq 3 (by norm_num), w3, Int.toNat_natCast]
  have r4 : e.rd idx 4 = x.2.2.val := by
    rw [hE.hrd, hI.hRD idx hq 4 (by norm_num), w4, Int.toNat_natCast]
  have hk' : x.2.1.val * S.nSub + x.2.2.val < E.x.n * S.nSub := by
    have i1 := x.2.1.isLt
    have i2 : x.2.2.val < S.nSub := x.2.2.isLt
    calc _ < (x.2.1.val + 1) * S.nSub := by rw [Nat.add_mul]; omega
      _ ≤ E.x.n * S.nSub := Nat.mul_le_mul_right _ i1
  have hrun : e.run idx = sr2h2qcfzbRunM μ z.CO z.CJ (x.2.1.val * S.nSub + x.2.2.val) := by
    simp only [Sr2h2qcfw2Env.run, Sr2h2qcfw2Env.key, sr2h2qcfzbRunM, hE.hco, hE.hcj, r3, r4, hE.hnSub, Nat.add_assoc]
  rw [hrun, sr2h2qcfzb_runM_eq hn1 clo sb hI.hCO hI.hSeg hk']
  obtain ⟨hnd', -⟩ := sr2h2qcfzb_run_spec E S.sub clo sb hI.hsbl hI.hsb hI.hpos x.2.1.val x.2.2.val
    x.2.1.isLt x.2.2.isLt
  refine ⟨sr2h2qcfzb_cl_sorted clo sb hI.hsbl _, hnd', ?_⟩
  intro j hj
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hj
  exact Nat.mod_lt _ hn1

theorem sr2h2qcfzb_LS_lt (hI : Sr2h2qcfzbIn S.sub S.Fr S.dat.lab orig lim μ z LI clo sb)
    {e : Sr2h2qcfw2Env lim} (hE : Sr2h2qcfzbEnvEq S.sub S.Fr S.dat.lab μ z clo sb e) {kk : ℕ}
    (hkk : kk < (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length) {r : ℕ}
    (hr : r < (sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI kk).R) :
    ∀ idx ∈ (sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI kk).LS r, idx < e.nRD := by
  intro idx hmem
  obtain ⟨m, hm, rfl⟩ := sr2h2qcfzbDD_LS S.sub S.Fr S.dat.lab (LI := LI) hkk r idx hmem
  have h6 := (sr2h2qcfzb_rowFacts S.sub S.Fr S.dat.lab hI.hPRW hI.hLAYI hI.hLIlen hkk hr).2.2.2.2.2
  have hLlen := sr2h2qcfzb_layL_len S.sub S.Fr S.dat.lab
  obtain ⟨hlt', -⟩ := hI.hLI ((sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI kk).lo r + m) (by omega)
  rw [hE.hnRD]
  exact hlt'

theorem sr2h2qcfzb_cs_sorted {kk : ℕ} (hkk : kk < (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length) :
    ((sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI kk).cs).Pairwise (· < ·) := by
  obtain ⟨-, hcs, -⟩ := sr2h2qcfzbDD_eqs S.sub S.Fr S.dat.lab (LI := LI) hkk
  rw [hcs]
  unfold sr2hp2cColCh sr2hpcCh
  rw [List.pairwise_map]
  have hc : (sr2hpcCols E S.sub S.Fr S.dat.lab ((sr2hp2cKeys E S.sub S.Fr S.dat.lab)[kk]).1.val).Pairwise
      (· < ·) := by
    unfold sr2hpcCols
    exact (List.pairwise_lt_finRange _).filter _
  exact hc.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))

end Run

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
Prefix `sr2h2qcfzb`. `sr2h2qcfzbGlob` is the global record of W for the layout `z`; `sr2h2qcfzb_pcFacts` proves `Sr2h2qcfw2PcFacts` of key `kk`, given the three
capacity facts (which come from the budget, see `ZB20`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The global record of part W at the layout `z`. -/
def sr2h2qcfzbGlob {lim : Limits} (μ : ℕ → ℤ) (z : Sr2h2qcfzbLay) (e : Sr2h2qcfw2Env lim) (nPc : ℕ) :
    Sr2h2qcfw2Glob lim where
  μ0 := μ
  e := e
  RE := z.RE
  KEYS := z.KEYS
  PRW := z.PRW
  LAY := z.LAYI
  PAR := z.PAR
  CW := z.CW
  COFF := z.COFF
  SW := z.SW
  SOFF := z.SOFF
  PRT := z.PRT
  LO := z.LO
  nPc := nPc

/-- The chain of the memory map, in the form used for positions below `TJ`. -/
theorem sr2h2qcfzb_lay_chain (z : Sr2h2qcfzbLay) :
    z.JINV + z.n ≤ z.PAR ∧ z.PAR + 10 * z.nT ≤ z.CW ∧ z.JINV + z.n ≤ z.CW ∧
    z.CW + 6 * z.nCW + 1 ≤ z.TJ ∧ z.JINV + z.n ≤ z.COFF ∧ z.COFF + (z.nT + 1) ≤ z.TJ ∧
    z.JINV + z.n ≤ z.SW ∧ z.SW + 6 * z.nSW + 1 ≤ z.TJ ∧ z.JINV + z.n ≤ z.SOFF ∧
    z.SOFF + (z.nT + 1) ≤ z.TJ ∧ z.JINV + z.n ≤ z.KEYS ∧ z.KEYS + 6 * z.nKeys ≤ z.TJ ∧
    z.JINV + z.n ≤ z.PRW ∧ z.PRW + (3 * z.nRows + 3) ≤ z.TJ ∧ z.JINV + z.n ≤ z.LAYI ∧
    z.LAYI + (z.nLays + 1) ≤ z.TJ ∧ z.PRT + z.n ≤ z.TJ ∧ z.TJ + 5 * z.cap ≤ z.space ∧
    z.cap = z.B + z.n + 1 ∧ z.n + 1 ≤ z.TJ ∧ z.nT ≤ z.TJ ∧ z.nCW ≤ z.TJ ∧ z.nSW ≤ z.TJ ∧
    z.nKeys ≤ z.TJ ∧ z.nRows ≤ z.TJ ∧ z.nLays ≤ z.TJ := by
  have := z.hTJ; have := z.hCNT; have := z.hPRT; have := z.hLAYI
  have := z.hPRW; have := z.hKEYS; have := z.hSOFF; have := z.hSW; have := z.hCOFF; have := z.hCW
  have := z.hPAR; have := z.hspace; have := z.hcap
  and_intros <;> omega

set_option maxHeartbeats 6400000 in
theorem sr2h2qcfzb_pcFacts {E : Sr2PlanEnv} {M nPools : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)
    (orig : Fin S.nSub → Fin nPools) {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzbLay} {LI : List ℕ}
    {clo sb : ℕ → ℕ} (hI : Sr2h2qcfzbIn S.sub S.Fr S.dat.lab orig lim μ z LI clo sb) (hn1 : 0 < E.x.n)
    {e : Sr2h2qcfw2Env lim} (hE : Sr2h2qcfzbEnvEq S.sub S.Fr S.dat.lab μ z clo sb e)
    (hpar : ∀ τ, (sr2hpcParT E S.dat.lab τ).N ≤ E.x.n ∧ (sr2hpcParT E S.dat.lab τ).e ≤ E.x.n ∧
      (sr2hpcParT E S.dat.lab τ).wRed ≤ E.x.n ∧ (sr2hpcParT E S.dat.lab τ).s ≤ E.x.n ∧
      (sr2hpcParT E S.dat.lab τ).f.val ≤ E.x.n)
    {kk : ℕ} (hkk : kk < (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length)
    (hrl : ∀ idx < e.nRD, (e.run idx).length ≤ E.x.n)
    (hsum : (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length +
      ∑ j ∈ Finset.range (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length,
        (sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).szZ
          (sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI j) ≤ z.B) :
    Sr2h2qcfw2PcFacts (sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length)
      (sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI kk) kk := by
  have hTJ := hE.hTJ
  have hJI := hE.hJINV
  have hnN := hE.hn
  have hnRD := hE.hnRD
  have hcape := hE.hcap
  have hLay := sr2h2qcfzb_lay_chain z
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21,
    y22, y23, y24, y25, y26⟩ := hLay
  have hsp := hI.hspace
  have hzn := hI.hn
  have := hI.hnT; have := hI.hnKeys; have := hI.hnCW
  have := hI.hnSW; have := hI.hnRows; have := hI.hnLays
  have hnsp : E.x.n ≤ lim.space := by omega
  have hk := List.getElem_mem hkk
  obtain ⟨hτlt, -, -⟩ := sr2h2qcfzb_key_mem S.sub S.Fr S.dat.lab hk
  have hccle := sr2h2qcfzb_cc_le hk
  obtain ⟨kτ, kcc, krow, kR⟩ := sr2h2qcfzb_keyFacts S.sub S.Fr S.dat.lab hI.hKEYS (LI := LI) hkk
  obtain ⟨p0, p1, p2, p3, p4, p5, p7, c0, c1, s0, s1, hcle, hst, hss, hJ, hcol, hnd, hlt, hxs, hprt, hxw⟩ :=
    sr2h2qcfzb_cpFacts S.sub S.Fr S.dat.lab hI.hCP (LI := LI) hkk hnsp
  obtain ⟨eτ, ecc, ebC, ec0, ec1, es0, es1, exs⟩ := sr2h2qcfzbDD_eqs2 S.sub S.Fr S.dat.lab (LI := LI) hkk
  obtain ⟨eR, ecs, esl, etail, eN, ef, eev, ewR, es, erv⟩ := sr2h2qcfzbDD_eqs S.sub S.Fr S.dat.lab (LI := LI) hkk
  have hRpos := sr2h2qcfzb_R_pos S.sub S.Fr S.dat.lab (LI := LI) hkk
  have hrf := fun r (hr : r < (sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI kk).R) =>
    sr2h2qcfzb_rowFacts S.sub S.Fr S.dat.lab hI.hPRW hI.hLAYI hI.hLIlen hkk hr
  set d := sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI kk with hd
  obtain ⟨-, -, -, -, hrow0, -⟩ := hrf 0 hRpos
  -- the parameter bounds
  rw [← eτ] at ebC ec0 ec1 es0 es1 exs eN ef eev ewR es etail
  have hpt := hpar d.τ
  have hNpos : 0 < (sr2hpcParT E S.dat.lab d.τ).N := by
    show 0 < 2 ^ ((Nat.log2 E.x.n * 199401) / 200000)
    positivity
  have hbC : d.bC ≤ E.x.n := by
    rw [ebC]
    exact le_trans (sr2h2qcfzb_BC_le _ hNpos) hpt.1
  have hC1 : d.c1 ≤ z.nCW := by
    have h1 : d.c1 = sr2h2qcfzbC0 S.sub S.Fr S.dat.lab (d.τ + 1) := by
      rw [sr2h2qcfzb_C0_succ, ec1]
    have h2 := sr2h2qcfzb_C0_mono S.sub S.Fr S.dat.lab (a := d.τ + 1) (b := S.dat.lab.nT) (by omega)
    omega
  have hS1 : d.s1 ≤ z.nSW := by
    have h1 : d.s1 = sr2h2qcfzbS0 S.sub S.Fr S.dat.lab (d.τ + 1) := by
      rw [sr2h2qcfzb_S0_succ, es1]
    have h2 := sr2h2qcfzb_S0_mono S.sub S.Fr S.dat.lab (a := d.τ + 1) (b := S.dat.lab.nT) (by omega)
    omega
  have htl : d.tail ≤ 1 := by rw [etail]; split_ifs <;> omega
  have hsC : d.sCnt = (sr2hpcSlab E S.sub S.Fr S.dat.lab d.τ).length := by
    have : d.sCnt = d.s1 - d.s0 := rfl
    rw [this, es0, es1]; omega
  have hxl : ∀ u < d.sCnt, d.xs u < E.x.n := by
    intro u hu
    have hu2 : u < (sr2hpcSlab E S.sub S.Fr S.dat.lab d.τ).length := by omega
    rw [exs u, List.getElem?_eq_getElem hu2]
    exact ((sr2hpcSlab E S.sub S.Fr S.dat.lab d.τ)[u]).isLt
  have hLlen := sr2h2qcfzb_layL_len S.sub S.Fr S.dat.lab
  have hLS : ∀ r (hr : r < d.R), ∀ m < (d.LS r).length, (d.LS r).getD m 0 < e.nRD := by
    intro r hr m hm
    exact sr2h2qcfzb_LS_lt S orig hI hE hkk hr _ (sr2h2qcfw2_getD_mem (d.LS r) hm)
  have hszk : (sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).szZ d ≤ z.B := by
    have h1 : (sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).szZ d ≤
        ∑ j ∈ Finset.range (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length,
        (sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).szZ
          (sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI j) :=
      Finset.single_le_sum (f := fun j => (sr2h2qcfzbGlob μ z e
        (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).szZ (sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hkk)
    omega
  have hszk' : 17 + d.R + (d.R + 1) + 4 * (sr2h2qcfzbGlob μ z e
      (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).nInc d + d.J + d.sCnt ≤ z.B := hszk
  have hRc : d.R + 1 ≤ z.cap := by omega
  have hnInc : ((sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).A d).length ≤ z.B := by
    have : ((sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).nInc d) =
      ((sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).A d).length := rfl
    omega
  have hAcap : ∀ r ≤ d.R, ((sr2h2qcfw2Fl d.LS r).flatMap
      ((sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).ek d).recs).length ≤ z.cap := by
    intro r hr
    have := sr2h2qcfzb_cap_all d.LS ((sr2h2qcfzbGlob μ z e
      (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).ek d).recs hr
    have h4 : ((sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).A d).length =
      ((sr2h2qcfw2Fl d.LS d.R).flatMap
      ((sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).ek d).recs).length := rfl
    omega
  have hcap0 := sr2h2qcfzb_hcap_gen (sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length) d
    E.x.n z.B (fun idx h => hrl idx h)
    (fun r hr idx hm => sr2h2qcfzb_LS_lt S orig hI hE hkk hr idx hm) hnInc
    (by show e.cap = z.B + E.x.n + 1; omega)
  refine ⟨kτ, kcc, krow, kR, p0, p1, p2, p3, p4, p5, p7, c0, c1, s0, s1, ?_, ?_, hcle, hst, hss, hJ, hcol,
    hnd, ?_, hxs, hprt, hxw, fun i hi => (hrf i hi).1, ?_, hRc.trans hcape.symm.le,
    hcap0,
    fun r hr => (hAcap r hr).trans hcape.symm.le, ?_, ?_, ?_, ?_, ?_⟩
  · show z.KEYS + 6 * kk + 5 < e.TJ ∧ z.PAR + 10 * d.τ + 7 < e.TJ ∧ z.COFF + d.τ + 1 < e.TJ ∧
      z.SOFF + d.τ + 1 < e.TJ
    refine ⟨by omega, by omega, by omega, by omega⟩
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  · intro j hj
    have := hlt j hj
    show j < e.n
    omega
  · refine ⟨?_, ?_, ?_, fun r hr => (hrf r hr).2.1, fun r hr => (hrf r hr).2.2.1, ?_, ?_, ?_⟩
    · show d.R + 1 ≤ e.cap
      omega
    · show z.PRW + 3 * d.rowLo + 3 * d.R + 3 ≤ lim.space
      omega
    · intro x h1 h2
      have h1' : z.PRW + 3 * d.rowLo ≤ x := h1
      have h2' : x < z.PRW + 3 * d.rowLo + 3 * d.R + 3 := h2
      show x < e.TJ ∨ e.TJ + 5 * e.cap ≤ x
      omega
    · intro r hr m hm
      have h6 := (hrf r hr).2.2.2.2.2
      refine ⟨(hrf r hr).2.2.2.1 m hm, Or.inl ?_, ?_, hLS r hr m hm⟩
      · show z.LAYI + d.lo r + m < e.TJ
        omega
      · show z.LAYI + d.lo r + m < lim.space
        omega
    · intro r hr
      have h6 := (hrf r hr).2.2.2.2.2
      omega
    · intro r hr
      have h6 := (hrf r hr).2.2.2.2.2
      omega
  · intro u hu
    show (z.CW + 6 * (d.c0 + d.st + u) + 1 < e.JINV ∨ e.JINV + e.n ≤ z.CW + 6 * (d.c0 + d.st + u) + 1) ∧
      z.CW + 6 * (d.c0 + d.st + u) + 1 < e.TJ
    refine ⟨Or.inr (by omega), by omega⟩
  · intro r hr
    have h6 := (hrf r hr).2.2.2.2.2
    refine ⟨Or.inr ?_, Or.inr ?_, fun m hm => Or.inr ?_⟩
    · show e.JINV + e.n ≤ z.PRW + 3 * d.rowLo + 3 * r + 1
      omega
    · show e.JINV + e.n ≤ z.PRW + 3 * d.rowLo + 3 * r + 2
      omega
    · show e.JINV + e.n ≤ z.LAYI + d.lo r + m
      omega
  · intro u hu
    have := hxl u hu
    show z.SW + 6 * (d.s0 + u) + 1 < e.TJ ∧ z.PRT + d.xs u < e.TJ
    refine ⟨by omega, by omega⟩
  · intro i hi
    show z.PRW + 3 * (d.rowLo + i) < e.TJ
    omega
  · show z.PRW + 3 * d.rowLo ≤ e.TJ ∧ z.CW + 6 * (d.c0 + d.st) + 1 ≤ e.TJ ∧ z.SW + 6 * d.s0 + 1 ≤ e.TJ
    refine ⟨by omega, by omega, by omega⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2h2qcfzb`. `sr2h2qcfzb_globOK`, `sr2h2qcfzb_bodyOK`, and `sr2h2qcfza_brW`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzb_PE_gen {lim : Limits} (K : Sr2h2qcfw2Glob lim) (dd : ℕ → Sr2h2qcfw2PcData)
    (z : Sr2h2qcfzbLay) (hRE : K.RE = z.RE)
    (hsum : K.nPc + ∑ j ∈ Finset.range K.nPc, K.szZ (dd j) ≤ z.B) (hRes : K.Res dd K.nPc ≤ z.B)
    (hsp : z.space = lim.space) : K.Fk dd K.nPc + K.Res dd K.nPc ≤ lim.space := by
  have hF := K.Fk_le_szZ dd (k := K.nPc) le_rfl
  have hP := z.pend_le hsum hRes
  omega

section Fin

variable {E : Sr2PlanEnv} {M nPools : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)
    (orig : Fin S.nSub → Fin nPools) {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzbLay} {LI : List ℕ}
    {clo sb : ℕ → ℕ}

set_option maxHeartbeats 1600000 in
theorem sr2h2qcfzb_globOK (hI : Sr2h2qcfzbIn S.sub S.Fr S.dat.lab orig lim μ z LI clo sb)
    {e : Sr2h2qcfw2Env lim} (hE : Sr2h2qcfzbEnvEq S.sub S.Fr S.dat.lab μ z clo sb e) (hMem : e.Mem μ)
    (nPc : ℕ) : Sr2h2qcfw2GlobOK (sr2h2qcfzbGlob μ z e nPc) := by
  have hn := hI.hn
  have hs := hI.hnSub
  have hRD := z.hRD; have hPCL := z.hPCL; have hPH := z.hPH; have hORIG := z.hORIG
  have hCO := z.hCO; have hCJ := z.hCJ; have hJINV := z.hJINV; have hPAR := z.hPAR
  have hCW := z.hCW; have hCOFF := z.hCOFF; have hSW := z.hSW; have hSOFF := z.hSOFF
  have hKEYS := z.hKEYS; have hPRW := z.hPRW; have hLAYI := z.hLAYI; have hPRT := z.hPRT
  have hCNT := z.hCNT; have hTJ := z.hTJ; have hspace := z.hspace; have hsp := hI.hspace
  have hncj := hI.hncj; have hnRD := hI.hnRD
  have hc := hI.hnCls
  rw [hn, hs] at hPH hCJ
  rw [hs] at hCO
  rw [hc] at hORIG
  have eTJ := hE.hTJ
  have eJ := hE.hJINV
  have enn := hE.hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show z.LO ≤ z.KEYS; omega
  · show z.LO ≤ z.PRW; omega
  · show z.LO ≤ z.LAYI; omega
  · show z.LO ≤ z.PAR; omega
  · show z.LO ≤ z.CW; omega
  · show z.LO ≤ z.COFF; omega
  · show z.LO ≤ z.SW; omega
  · show z.LO ≤ z.SOFF; omega
  · show z.LO ≤ z.PRT; omega
  · show z.LO ≤ e.TJ; omega
  · intro x hx
    change e.Arr x at hx
    simp only [Sr2h2qcfw2Env.Arr, hE.hRD, hE.hPCL, hE.hPH, hE.hORIG, hE.hCO, hE.hCJ] at hx
    show z.LO ≤ x
    omega
  · show z.LO ≤ e.JINV; omega
  · intro x hx
    change e.Arr x at hx
    simp only [Sr2h2qcfw2Env.Arr, hE.hRD, hE.hPCL, hE.hPH, hE.hORIG, hE.hCO, hE.hCJ, hE.hnRD, hE.hn,
      hE.hnSub, hE.hnCls, hE.hncj] at hx
    show x < e.JINV ∨ e.JINV + e.n ≤ x
    left
    omega
  · exact ((Sr2h2qcfw2Env.mem_iff e μ).1 hMem).1
  · intro j hj
    show μ (e.JINV + j) = 0
    rw [hE.hJINV]
    exact hI.hJ0 j (by rw [← hE.hn]; exact hj)
  · show z.LO ≤ lim.space; omega

set_option maxHeartbeats 3200000 in
theorem sr2h2qcfzb_bodyOK (hI : Sr2h2qcfzbIn S.sub S.Fr S.dat.lab orig lim μ z LI clo sb) (hn1 : 0 < E.x.n)
    {e : Sr2h2qcfw2Env lim} (hE : Sr2h2qcfzbEnvEq S.sub S.Fr S.dat.lab μ z clo sb e) (hMem : e.Mem μ)
    (hpar : ∀ τ, (sr2hpcParT E S.dat.lab τ).N ≤ E.x.n ∧ (sr2hpcParT E S.dat.lab τ).e ≤ E.x.n ∧
      (sr2hpcParT E S.dat.lab τ).wRed ≤ E.x.n ∧ (sr2hpcParT E S.dat.lab τ).s ≤ E.x.n ∧
      (sr2hpcParT E S.dat.lab τ).f.val ≤ E.x.n)
    (hrl : ∀ idx < e.nRD, (e.run idx).length ≤ E.x.n)
    (hsum : (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length +
      ∑ j ∈ Finset.range (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length,
        (sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).szZ
          (sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI j) ≤ z.B)
    (hRes : (sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).Res
      (fun j => sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI j) (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length ≤ z.B) :
    Sr2h2qcfw2BodyOK (sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length)
      (fun j => sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI j) z.CNT := by
  have hnN := hE.hn
  have eTJ := hE.hTJ
  have hzn := hI.hn
  have hsp := hI.hspace
  obtain ⟨c1, c2, c3⟩ := z.cnt_ok
  obtain ⟨q1, q2⟩ := z.prt_ok
  refine ⟨sr2h2qcfzb_globOK S orig hI hE hMem _, fun kk hkk =>
    sr2h2qcfzb_pcFacts S orig hI hn1 hE hpar hkk hrl hsum, ?_, ⟨c1, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact hI.hCNT
  · show z.CNT < e.TJ
    omega
  · show z.CNT < z.PRT ∨ z.PRT + e.n ≤ z.CNT
    omega
  · intro i hi
    exact hI.hCP.prt i (by rw [← hnN]; exact hi)
  · show z.PRT + e.n ≤ e.TJ
    omega
  · exact z.fit hsum
  · exact sr2h2qcfzb_PE_gen _ _ z rfl hsum hRes hsp

end Fin

set_option maxHeartbeats 8000000 in
/-- **The W bridge.** For `n ≥ N1`, from the word-level inputs `Sr2h2qcfzbIn` (and a layout whose bound `z.B` covers the budget) there are an
environment, the global record `K = sr2h2qcfzbGlob μ z e nPc` and the piece data `dd k = sr2h2qcfzbDD .. LI k` such that every piece is linked to
the merged geometry, `Sr2h2qcfw2BodyOK`, the column lists are strictly increasing, the cell runs are sorted, and `K.bsBodyT dd ≤ sr2plBudget ..`. -/
theorem sr2h2qcfza_brW : ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 kk : ℕ,
    ∀ (N0 kT : ℕ) (planNeed : List ℕ → Light.Need) (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 →
    Sr2PlanEnv.Ok N0 kT planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (S : Sr2hpySel E sr2hrdD.rg M)
      (orig : Fin S.nSub → Fin nPools), Sr2hrb2Ctx M E p S orig →
    ∀ {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzbLay} {LI : List ℕ} {clo sb : ℕ → ℕ},
      Sr2h2qcfzbIn S.sub S.Fr S.dat.lab orig lim μ z LI clo sb →
      sr2plBudget 16000 (kk + 1) srCeilExp2Q E.x.n ≤ z.B →
      ∃ (e : Sr2h2qcfw2Env lim) (K : Sr2h2qcfw2Glob lim) (dd : ℕ → Sr2h2qcfw2PcData),
        Sr2h2qcfzbEnvEq S.sub S.Fr S.dat.lab μ z clo sb e ∧ e.Mem μ ∧
        K = sr2h2qcfzbGlob μ z e (S.geo2 orig S.Fr.ξ).nPc ∧
        dd = (fun k => sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI k) ∧
        K.nPc = (S.geo2 orig S.Fr.ξ).nPc ∧ K.e.n = E.x.n ∧
        (∀ k (hk : k < (S.geo2 orig S.Fr.ξ).nPc),
          Nonempty (Sr2h2qcfw2Link (S.geo2 orig S.Fr.ξ) ⟨k, hk⟩ K (dd k))) ∧
        Sr2h2qcfw2BodyOK K dd z.CNT ∧
        (∀ k < K.nPc, (dd k).cs.Pairwise (· < ·)) ∧
        (∀ idx < K.e.nRD, (K.e.run idx).Pairwise (· ≤ ·)) ∧
        K.bsBodyT dd ≤ sr2plBudget 16000 (kk + 1) srCeilExp2Q E.x.n ∧
        K.Fk dd K.nPc + K.Res dd K.nPc ≤ z.RE + 4 + 2 * z.B := by
  intro M hM
  obtain ⟨k₀, NL, hkL⟩ := sr2h2qcf_loc_free M hM
  refine ⟨max (max NL (2 ^ 100)) (4 * M), k₀ + 2, ?_⟩
  intro N0 kT planNeed E hN1 h16 hOk nPools p S orig hC lim μ z LI clo sb hI hBz
  have hNL : NL ≤ N0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN1
  have hN100 : 2 ^ 100 ≤ N0 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN1
  have h4M : 4 * M ≤ N0 := le_trans (le_max_right _ _) hN1
  have hn0 : N0 ≤ E.x.n := hOk.hN0
  have hn : 1 ≤ E.x.n := by omega
  have hn1 : 0 < E.x.n := hn
  have hq : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n := by
    have := hOk.hwinHi; rw [← hOk.hq]; unfold srQWinLo2 at this; exact this
  have hpar := fun τ => sr2h2qcfzb_par_le hM S (le_trans hN100 hn0) (le_trans h4M hn0) hq τ
  obtain ⟨e, hE, hMem⟩ := sr2h2qcfzb_env hI hn1
  obtain ⟨K, hK⟩ : ∃ K, K = sr2h2qcfzbGlob μ z e (S.geo2 orig S.Fr.ξ).nPc := ⟨_, rfl⟩
  obtain ⟨dd, hdd⟩ : ∃ dd : ℕ → Sr2h2qcfw2PcData, dd = fun k => sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI k :=
    ⟨_, rfl⟩
  have hKe : K.e = e := by rw [hK]; rfl
  have hnPc : K.nPc = (S.geo2 orig S.Fr.ξ).nPc := by rw [hK]; rfl
  have hnK : K.e.n = E.x.n := by rw [hKe]; exact hE.hn
  have hlink : ∀ k (hk : k < (S.geo2 orig S.Fr.ξ).nPc),
      Sr2h2qcfw2Link (S.geo2 orig S.Fr.ξ) ⟨k, hk⟩ K (dd k) := fun k hk => by
    rw [hdd]; exact Classical.choice (sr2h2qcfzb_link S orig hI hn1 hE K hKe hk)
  have hrun : ∀ idx < e.nRD, (e.run idx).Pairwise (· ≤ ·) ∧ (e.run idx).Nodup ∧ ∀ j ∈ e.run idx, j < E.x.n :=
    fun idx h => sr2h2qcfzb_run_idx S orig hI hn1 hE h
  have hrl : ∀ idx < e.nRD, (e.run idx).length ≤ E.x.n := fun idx h =>
    sr2h2qcfzb_nodup_len (hrun idx h).2.1 (hrun idx h).2.2
  have hcs : ∀ k < K.nPc, (dd k).cc ≤ 2 * K.e.n ∧ (dd k).sCnt ≤ K.e.n := by
    intro k hk
    have hkk : k < (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length := by rw [hnPc] at hk; exact hk
    obtain ⟨eτ, ecc, -, -, -, es0, es1, -⟩ := sr2h2qcfzbDD_eqs2 S.sub S.Fr S.dat.lab (LI := LI) hkk
    have hcc := sr2h2qcfzb_cc_le (List.getElem_mem hkk)
    have hsl := sr2h2qcfzb_slab_len (E := E) (sub := S.sub) (Fr := S.Fr) (lab := S.dat.lab) ((sr2hp2cKeys E S.sub S.Fr S.dat.lab)[k]).1.val
    have h1 : (dd k).sCnt = (dd k).s1 - (dd k).s0 := rfl
    rw [hdd] at h1 ⊢
    rw [hnK]
    simp only [] at h1 ⊢
    refine ⟨by omega, by omega⟩
  have hrs : ∀ k < K.nPc, ∀ r < (dd k).R, ∀ idx ∈ (dd k).LS r, (K.e.run idx).Pairwise (· ≤ ·) := by
    intro k hk r hr idx hm
    have hkk : k < (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length := by rw [hnPc] at hk; exact hk
    rw [hdd] at hr hm
    rw [hKe]
    exact (hrun idx (sr2h2qcfzb_LS_lt S orig hI hE hkk hr idx hm)).1
  -- the budget
  have hNl : 100 ≤ Nat.log2 E.x.n := (Nat.le_log2 (by omega)).2 (le_trans hN100 hn0)
  have hsz : Nat.size E.x.n ≤ Nat.log2 E.x.n + 1 := Nat.size_le.2 Nat.lt_log2_self
  have hL := hkL k₀ le_rfl N0 kT planNeed E hNL h16 hOk nPools p S orig hC
  have hS := sr2h2qcf_sum_of_total (S.geo2 orig S.Fr.ξ) hL
  have hT := sr2h2qcfzdw_core (S.geo2 orig S.Fr.ξ) (fun pc => sr2h2qcfwbs_chunkOK S orig S.Fr.ξ pc)
    K dd (g := Nat.log2 E.x.n + 1) (by omega) hsz hn hnPc hnK hlink hcs hrs
  have hΛ := sr2h2qcfzdw_real hn (by omega) hS
  have hB := sr2h2qcf_real hn hT hΛ
  have hsumB := le_trans (sr2h2qcfzb_sum_le K dd) hB
  have hRes : K.Res dd K.nPc ≤ ∑ pc, sr2h2qcfLocG (S.geo2 orig S.Fr.ξ) pc := by
    unfold Sr2h2qcfw2Glob.Res
    rw [hnPc, ← Fin.sum_univ_eq_sum_range (fun j => sr2h2rPcSz (K.nInc (dd j)) (dd j).R
      (dd j).J (dd j).slab.length K.e.n) (S.geo2 orig S.Fr.ξ).nPc]
    exact Finset.sum_le_sum fun pc _ => sr2h2qcfzb_res_le (hlink pc.val pc.isLt)
  have hRes2 : K.Res dd K.nPc ≤ sr2plBudget 16000 (k₀ + 2 + 1) srCeilExp2Q E.x.n := by
    refine sr2h2qcf_real hn ?_ hΛ
    generalize ∑ pc, sr2h2qcfLocG (S.geo2 orig S.Fr.ξ) pc = Z at hRes ⊢
    have hg : 1 ≤ Nat.log2 E.x.n + 1 := by omega
    have : Z ≤ (Nat.log2 E.x.n + 1) * ((Nat.log2 E.x.n + 1) * Z) :=
      le_trans (Nat.le_mul_of_pos_left _ hg) (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hg))
    calc K.Res dd K.nPc ≤ Z := hRes
      _ ≤ 500 * (Nat.log2 E.x.n + 1) * ((Nat.log2 E.x.n + 1) * Z + 8 * (E.x.n + 1)) := by
        nlinarith [Nat.zero_le (E.x.n)]
  have hsum : (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length +
      ∑ j ∈ Finset.range (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length,
        (sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).szZ
          (sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI j) ≤ z.B := by
    have h1 : K.nPc + ∑ j ∈ Finset.range K.nPc, K.szZ (dd j) ≤ z.B := le_trans hsumB hBz
    rw [hK, hdd] at h1
    exact h1
  have hResB : (sr2h2qcfzbGlob μ z e (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length).Res
      (fun j => sr2h2qcfzbDD S.sub S.Fr S.dat.lab LI j) (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length ≤ z.B := by
    have h1 : K.Res dd K.nPc ≤ z.B := le_trans hRes2 hBz
    rw [hK, hdd] at h1
    exact h1
  refine ⟨e, K, dd, hE, hMem, hK, hdd, hnPc, hnK, fun k hk => ⟨hlink k hk⟩, ?_, ?_, ?_, ?_⟩
  · rw [hK, hdd]
    exact sr2h2qcfzb_bodyOK S orig hI hn1 hE hMem hpar hrl hsum hResB
  · intro k hk
    have hkk : k < (sr2hp2cKeys E S.sub S.Fr S.dat.lab).length := by rw [hnPc] at hk; exact hk
    rw [hdd]
    exact sr2h2qcfzb_cs_sorted S hkk
  · intro idx hidx
    rw [hKe] at hidx ⊢
    exact (hrun idx hidx).1
  · refine ⟨hB, ?_⟩
    have hRB : K.Res dd K.nPc ≤ z.B := le_trans hRes2 hBz
    have hF := K.Fk_le_szZ dd (k := K.nPc) le_rfl
    have hs1 : K.nPc + ∑ j ∈ Finset.range K.nPc, K.szZ (dd j) ≤ z.B := le_trans hsumB hBz
    have hRE : K.RE = z.RE := by rw [hK]; rfl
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
For K's data `g = sr2h2qcfzkG z μ5` with `Sr2h2qcfkBodyOK`: the totals `LayOff/RowOff |TC|`, `|keys|` equal the cursor `g.cur g.nT`, `|layIG nT| = (cur nT).1`,
every `layIG` entry is a row `< |All|`, and `LayW` words are `rd (RD + 6 x + 1 + s)` of the `layIG` entries (K's `layG_rel`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzw_dd_mem (Rs : List ℕ) : ∀ i ∈ sr2h2qclDD Rs, i ∈ Rs := by
  have key : ∀ (Rs acc : List ℕ), (∀ i ∈ acc, i ∈ acc) → ∀ i ∈ Rs.foldl sr2h2qclStep acc, i ∈ acc ∨ i ∈ Rs := by
    intro Rs
    induction Rs with
    | nil => intro acc _ i hi; exact Or.inl hi
    | cons a t ih =>
      intro acc h i hi
      simp only [List.foldl_cons] at hi
      have := ih (sr2h2qclStep acc a) (fun _ h => h) i hi
      rcases this with h1 | h1
      · unfold sr2h2qclStep at h1
        split_ifs at h1
        · exact Or.inl h1
        · simp at h1
          rcases h1 with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (by simp [h1])
      · exact Or.inr (List.mem_cons_of_mem _ h1)
  intro i hi
  have := key Rs [] (fun _ h => h) i hi
  simpa using this

section Cnt

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {g : Sr2h2qcfkG}

theorem sr2h2qcfzw_layOff (hK : Sr2h2qcfkBodyOK lim g E sub Fr lab) :
    sr2h2qcfkLayOff E sub Fr lab (sr2h2qcfkTC E sub Fr lab).length = (g.cur g.nT).1 := by
  unfold sr2h2qcfkLayOff
  rw [List.take_of_length_le le_rfl, sr2h2qcfkm2_TC_eq, sr2h2qcfkm2_tc_sum_all, hK.hnT]
  have h := (g.cur_eq _ hK.hN g.nT le_rfl).1
  rw [hK.hnT] at h
  rw [h]
  refine Finset.sum_congr rfl fun τ hτ => Finset.sum_congr rfl fun c hc => ?_
  exact sr2h2qcfkm2_NL_eq (hK.hblk τ (by rw [hK.hnT]; simpa using hτ) c (by simpa using hc))

theorem sr2h2qcfzw_rowOff (hK : Sr2h2qcfkBodyOK lim g E sub Fr lab) :
    sr2h2qcfkRowOff E sub Fr lab (sr2h2qcfkTC E sub Fr lab).length = (g.cur g.nT).2.1 := by
  unfold sr2h2qcfkRowOff
  rw [List.take_of_length_le le_rfl, sr2h2qcfkm2_TC_eq, sr2h2qcfkm2_tc_sum_all, hK.hnT]
  have h := (g.cur_eq _ hK.hN g.nT le_rfl).2.1
  rw [hK.hnT] at h
  rw [h]
  refine Finset.sum_congr rfl fun τ hτ => Finset.sum_congr rfl fun c hc => ?_
  exact sr2h2qcfkm2_NR_eq (hK.hblk τ (by rw [hK.hnT]; simpa using hτ) c (by simpa using hc))

theorem sr2h2qcfzw_keys (hK : Sr2h2qcfkBodyOK lim g E sub Fr lab) :
    (sr2hp2cKeys E sub Fr lab).length = (g.cur g.nT).2.2 := by
  have hb := sr2h2qcfkm2_bridge (E := E) (sub := sub) (Fr := Fr) (lab := lab) g.Ds
    (fun τ hτ c hc => hK.hblk τ (by rw [hK.hnT]; exact hτ) c hc)
  have h := (g.cur_eq _ hK.hN g.nT le_rfl).2.2
  rw [hK.hnT] at h ⊢
  rw [h]
  exact hb.2.2.2.symm

theorem sr2h2qcfzw_layIT_len (τ : ℕ) : (g.layIT τ).length = g.nLτ τ := by
  unfold Sr2h2qcfkG.layIT Sr2h2qcfkG.nLτ
  rw [List.length_flatMap]
  simp only [List.length_map]
  rw [sr2h2qcfkm2_list_sum_range]
  exact Finset.sum_congr rfl fun c _ => (g.nL_eq_dd τ c).symm

theorem sr2h2qcfzw_layIG_len (t : ℕ) : (g.layIG t).length = (g.cur t).1 := by
  induction t with
  | zero => simp [Sr2h2qcfkG.layIG, Sr2h2qcfkG.cur]
  | succ t ih =>
    rw [Sr2h2qcfkG.layIG_succ, List.length_append, ih, sr2h2qcfzw_layIT_len]
    rfl

theorem sr2h2qcfzw_all_len : (sr2h2qcfzbAll E sub Fr lab).length = sr2h2qcfzkRo sub Fr lab lab.nT := by
  unfold sr2h2qcfzbAll sr2h2qcfrrAll sr2h2qcfzkRo
  rw [List.length_flatMap, sr2h2qcfzk_lsum]
  simp

theorem sr2h2qcfzw_item_row (g : Sr2h2qcfkG) (τ : ℕ) : ∀ y ∈ g.itemsT τ, y.2.1 < g.nR τ := by
  intro y hy
  unfold Sr2h2qcfkG.itemsT at hy
  rw [List.mem_flatMap] at hy
  obtain ⟨i, hi, hy⟩ := hy
  rw [List.mem_map] at hy
  obtain ⟨jj, -, rfl⟩ := hy
  exact List.mem_range.1 hi

end Cnt

section Lay

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub} {lim : Limits} {μ : ℕ → ℤ} {z : Sr2h2qcfzlLay} {clo sb : ℕ → ℕ}
  {g : Sr2h2qcfkG}

theorem sr2h2qcfzw_layI_lt (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb)
    (hK : Sr2h2qcfkBodyOK lim (sr2h2qcfzkG z μ) E sub Fr lab) :
    ∀ x ∈ (sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT, x < (sr2h2qcfzbAll E sub Fr lab).length := by
  intro x hx
  unfold Sr2h2qcfkG.layIG at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨τ, hτ, hx⟩ := hx
  have hτ' : τ < lab.nT := by rw [← hK.hnT]; exact List.mem_range.1 hτ
  unfold Sr2h2qcfkG.layIT at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨c, -, hx⟩ := hx
  rw [List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have h1 := sr2h2qcfzw_dd_mem _ i hi
  have h2 : i < (sr2h2qcfzkG z μ).nR τ := by
    simp only [Sr2h2qcfkG.Ds] at h1
    rw [List.mem_map] at h1
    obtain ⟨y, hy, rfl⟩ := h1
    exact sr2h2qcfzw_item_row _ τ y (List.mem_of_mem_filter hy)
  have hRo1 := sr2h2qcfzk_ro H (τ := τ + 1) (by omega)
  have hRo0 := sr2h2qcfzk_ro H (τ := τ) (by omega)
  have hnR := sr2h2qcfzk_nR H hτ'
  have hmono : sr2h2qcfzkRo sub Fr lab (τ + 1) ≤ sr2h2qcfzkRo sub Fr lab lab.nT := by
    unfold sr2h2qcfzkRo
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hs : sr2h2qcfzkRo sub Fr lab (τ + 1) = sr2h2qcfzkRo sub Fr lab τ + (sr2hpcRows E sub Fr lab τ).length := by
    unfold sr2h2qcfzkRo; rw [Finset.sum_range_succ]
  rw [sr2h2qcfzw_all_len]
  omega

theorem sr2h2qcfzw_layW_eq :
    (sr2h2qcfzbLayL sub Fr lab).flatMap (fun x => [x.1.1.val, x.1.2.val, x.2.1.val, x.2.2.val]) =
      sr2h2qcfkLayW E sub Fr lab := by
  unfold sr2h2qcfzbLayL sr2h2qcfkLayW
  simp only [List.flatMap_assoc]

theorem sr2h2qcfzw_layG_eq (hK : Sr2h2qcfkBodyOK lim g E sub Fr lab) :
    g.layG g.nT = sr2h2qcfkLayW E sub Fr lab := by
  have hb := sr2h2qcfkm2_bridge (E := E) (sub := sub) (Fr := Fr) (lab := lab) g.Ds
    (fun τ hτ c hc => hK.hblk τ (by rw [hK.hnT]; exact hτ) c hc)
  rw [g.layG_eq _ hK.hN, hK.hnT]
  exact hb.1

theorem sr2h2qcfzw_layrel (hK : Sr2h2qcfkBodyOK lim g E sub Fr lab) :
    Sr2h2qcfkG.LRel g.rdW (sr2h2qcfkLayW E sub Fr lab) (g.layIG g.nT) := by
  rw [← sr2h2qcfzw_layG_eq hK]
  refine g.layG_rel g.nT fun τ hτ c hc => ?_
  rw [hK.hN τ hτ] at hc
  exact (hK.hblk τ hτ c hc).good

theorem sr2h2qcfzw_LayL_len (hK : Sr2h2qcfkBodyOK lim g E sub Fr lab) :
    (g.layIG g.nT).length = (sr2h2qcfzbLayL sub Fr lab).length := by
  have h1 := (sr2h2qcfzw_layrel hK).1
  have h2 : (sr2h2qcfkLayW E sub Fr lab).length = 4 * (sr2h2qcfzbLayL sub Fr lab).length := by
    rw [← sr2h2qcfzw_layW_eq (sub := sub) (Fr := Fr) (lab := lab), List.length_flatMap]
    simp [List.sum_const_nat]
    ring
  omega

theorem sr2h2qcfzw_hLI (H : Sr2h2qcfzkIn sub Fr lab lim μ z clo sb)
    (hK : Sr2h2qcfkBodyOK lim (sr2h2qcfzkG z μ) E sub Fr lab) :
    ∀ gi (hg : gi < (sr2h2qcfzbLayL sub Fr lab).length),
      ((sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT).getD gi 0 < (sr2h2qcfzbAll E sub Fr lab).length ∧
      (((sr2h2qcfzbAll E sub Fr lab).getD (((sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT).getD gi 0) []).getD 1 0 =
        (((sr2h2qcfzbLayL sub Fr lab)[gi]).1.1.val : ℤ)) ∧
      (((sr2h2qcfzbAll E sub Fr lab).getD (((sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT).getD gi 0) []).getD 2 0 =
        (((sr2h2qcfzbLayL sub Fr lab)[gi]).1.2.val : ℤ)) ∧
      (((sr2h2qcfzbAll E sub Fr lab).getD (((sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT).getD gi 0) []).getD 3 0 =
        (((sr2h2qcfzbLayL sub Fr lab)[gi]).2.1.val : ℤ)) ∧
      (((sr2h2qcfzbAll E sub Fr lab).getD (((sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT).getD gi 0) []).getD 4 0 =
        (((sr2h2qcfzbLayL sub Fr lab)[gi]).2.2.val : ℤ)) := by
  intro gi hg
  have hlen := sr2h2qcfzw_LayL_len (g := sr2h2qcfzkG z μ) hK
  have hgi : gi < ((sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT).length := by omega
  have hrel := sr2h2qcfzw_layrel hK
  have hlt := sr2h2qcfzw_layI_lt H hK
  have hmem : ∀ x ∈ (sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT, x < (sr2h2qcfzbAll E sub Fr lab).length := hlt
  have hx : ((sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT).getD gi 0 ∈
      (sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT := by
    rw [List.getD_eq_getElem _ _ hgi]; exact List.getElem_mem _
  have hxlt := hmem _ hx
  have hw : ∀ s < 4, (sr2h2qcfkLayW E sub Fr lab).getD (4 * gi + s) 0 =
      (sr2h2qcfzkG z μ).rdW (((sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT).getD gi 0) s := fun s hs =>
    hrel.2 gi hgi s hs
  have hf : ∀ s < 4, (sr2h2qcfkLayW E sub Fr lab).getD (4 * gi + s) 0 =
      (([((sr2h2qcfzbLayL sub Fr lab)[gi]).1.1.val, ((sr2h2qcfzbLayL sub Fr lab)[gi]).1.2.val,
        ((sr2h2qcfzbLayL sub Fr lab)[gi]).2.1.val, ((sr2h2qcfzbLayL sub Fr lab)[gi]).2.2.val] : List ℕ)[s]?).getD 0 := by
    intro s hs
    rw [← sr2h2qcfzw_layW_eq (sub := sub) (Fr := Fr) (lab := lab), List.getD_eq_getElem?_getD,
      sr2h2qcfzb_flat_fixed _ _ 4 (fun _ _ => rfl) gi hg s hs]
  have hrd : ∀ s < 4, (sr2h2qcfzkG z μ).rdW (((sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT).getD gi 0) s =
      ((μ (z.RD + 6 * (((sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT).getD gi 0) + (1 + s))).toNat) := by
    intro s hs
    show (μ (z.RD + 6 * _ + 1 + s)).toNat = _
    rw [Nat.add_assoc (z.RD + 6 * _) 1 s]
  have hRDw : ∀ s < 4, μ (z.RD + 6 * (((sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT).getD gi 0) + (1 + s)) =
      ((sr2h2qcfzbAll E sub Fr lab).getD (((sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT).getD gi 0) []).getD (1 + s) 0 :=
    fun s hs => H.hRD _ hxlt (1 + s) (by omega)
  have hnn := sr2h2qcfzb_rdw sub Fr lab hxlt
  generalize ((sr2h2qcfzkG z μ).layIG (sr2h2qcfzkG z μ).nT).getD gi 0 = x at hxlt hw hrd hRDw hnn ⊢
  obtain ⟨x', e1, e2, e3, e4⟩ := hnn
  have k0 := hw 0 (by norm_num); have k1 := hw 1 (by norm_num); have k2 := hw 2 (by norm_num); have k3 := hw 3 (by norm_num)
  have f0 := hf 0 (by norm_num); have f1 := hf 1 (by norm_num); have f2 := hf 2 (by norm_num); have f3 := hf 3 (by norm_num)
  have r0 := hrd 0 (by norm_num); have r1 := hrd 1 (by norm_num); have r2 := hrd 2 (by norm_num); have r3 := hrd 3 (by norm_num)
  have d0 := hRDw 0 (by norm_num); have d1 := hRDw 1 (by norm_num); have d2 := hRDw 2 (by norm_num); have d3 := hRDw 3 (by norm_num)
  simp only [Nat.add_zero, Nat.mul_zero] at k0 f0 r0 d0
  refine ⟨hxlt, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    rw [d0, e1] at r0
    rw [r0] at k0
    simp at k0 f0
    omega
  · rw [e2]
    have d1' : μ (z.RD + 6 * x + 2) = _ := d1
    rw [d1', e2] at r1
    rw [r1] at k1
    simp at k1 f1
    omega
  · rw [e3]
    have d2' : μ (z.RD + 6 * x + 3) = _ := d2
    rw [d2', e3] at r2
    rw [r2] at k2
    simp at k2 f2
    omega
  · rw [e4]
    have d3' : μ (z.RD + 6 * x + 4) = _ := d3
    rw [d3', e4] at r3
    rw [r3] at k3
    simp at k3 f3
    omega

end Lay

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
`sr2h2qcfzwLay z : Sr2h2qcfzbLay` (W's memory map from `Sr2h2qcfzlLay`): same addresses, with the capacities `nRD := nE`, `ncj := n*n`, `nCW := capC`, `nSW := capS`,
`nKeys := KeyCap`, `nRows := PrwCap`, `nLays := LayCap`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzw_chain (z : Sr2h2qcfzlLay) :
    z.LO ≤ z.RD ∧ z.RD + 6 * z.nE ≤ z.PCL ∧ z.PCL + z.n * z.nSub ≤ z.PH ∧ z.PH + z.nCls ≤ z.ORIG ∧
    z.ORIG + z.nSub ≤ z.CO ∧ z.CO + (z.n * z.nSub + 1) ≤ z.CJ ∧ z.CJ + z.n * z.n ≤ z.JINV ∧
    z.JINV + z.n ≤ z.PAR ∧ z.PAR + 10 * z.nT ≤ z.CW ∧ z.CW + 6 * z.capC ≤ z.COFF ∧
    z.COFF + (z.nT + 1) ≤ z.SW ∧ z.SW + 6 * z.capS ≤ z.SOFF ∧ z.SOFF + (z.nT + 1) ≤ z.KEYS ∧
    z.KEYS + 6 * z.KeyCap ≤ z.PRW ∧ z.PRW + (3 * z.PrwCap + 3) ≤ z.LAYI ∧
    z.LAYI + (z.LayCap + 1) ≤ z.PRT ∧ z.PRT + z.n ≤ z.CNT ∧ z.CNT + 1 ≤ z.TJ := by
  have := z.hRW; have := z.hLO; have := z.hWS; have := z.hRD; have := z.hRO; have := z.hPRJ; have := z.hBLK
  have := z.hBO; have := z.hCNTR; have := z.hPCL; have := z.hPH; have := z.hORIG; have := z.hCO; have := z.hCJ
  have := z.hJINV; have := z.hCM; have := z.hPOS; have := z.hPAR; have := z.hRS; have := z.hWSR; have := z.hRBO
  have := z.hCB; have := z.hWSC; have := z.hCW; have := z.hCOFF; have := z.hCNTC; have := z.hSB; have := z.hWSS
  have := z.hSW; have := z.hSOFF; have := z.hCNTS; have := z.hOB; have := z.hSCR; have := z.hLAY; have := z.hKEYS
  have := z.hPRW; have := z.hLAYI; have := z.hPRT; have := z.hCNT; have := z.hTJ
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Every input region of K and W below `SCR` ends at or before `SCR`. -/
theorem sr2h2qcfzw_lo (z : Sr2h2qcfzlLay) :
    z.RD + 6 * z.nE ≤ z.SCR ∧ z.PCL + z.n * z.nSub ≤ z.SCR ∧ z.PH + z.nCls ≤ z.SCR ∧ z.ORIG + z.nSub ≤ z.SCR ∧
    z.CO + (z.n * z.nSub + 1) ≤ z.SCR ∧ z.CJ + z.n * z.n ≤ z.SCR ∧ z.JINV + z.n ≤ z.SCR ∧
    z.PAR + 10 * z.nT ≤ z.SCR ∧ z.CW + 6 * z.capC ≤ z.SCR ∧ z.COFF + (z.nT + 1) ≤ z.SCR ∧
    z.SW + 6 * z.capS ≤ z.SCR ∧ z.SOFF + (z.nT + 1) ≤ z.SCR ∧ z.RO + (z.nT + 1) ≤ z.SCR ∧ z.CM + z.n * z.n ≤ z.SCR ∧
    z.OB + z.n * z.nSub ≤ z.SCR := by
  have := z.hSCR; have := z.hOB; have := z.hCNTS
  have h := sr2h2qcfzw_chain z
  have := z.hRO; have := z.hWS; have := z.hRD; have := z.hPRJ; have := z.hBLK; have := z.hBO; have := z.hCNTR
  have := z.hPCL; have := z.hCM; have := z.hPOS; have := z.hPAR; have := z.hRS; have := z.hWSR; have := z.hRBO
  have := z.hCB; have := z.hWSC; have := z.hCW; have := z.hCOFF; have := z.hCNTC; have := z.hSB; have := z.hWSS
  have := z.hSW; have := z.hSOFF; have := z.hRW; have := z.hLO
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, -⟩ := h
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega⟩

/-- The layout of part W inside the layout of the stage. -/
def sr2h2qcfzwLay (z : Sr2h2qcfzlLay) : Sr2h2qcfzbLay where
  RE := z.RE
  B := z.B
  n := z.n
  nSub := z.nSub
  nCls := z.nCls
  ncj := z.n * z.n
  nT := z.nT
  nCW := z.capC
  nSW := z.capS
  nKeys := z.KeyCap
  nRows := z.PrwCap
  nLays := z.LayCap
  nRD := z.nE
  space := z.space
  LO := z.LO
  RD := z.RD
  PCL := z.PCL
  PH := z.PH
  ORIG := z.ORIG
  CO := z.CO
  CJ := z.CJ
  JINV := z.JINV
  PAR := z.PAR
  CW := z.CW
  COFF := z.COFF
  SW := z.SW
  SOFF := z.SOFF
  KEYS := z.KEYS
  PRW := z.PRW
  LAYI := z.LAYI
  PRT := z.PRT
  CNT := z.CNT
  TJ := z.TJ
  cap := z.cap
  hLO := z.hLO
  hRD := (sr2h2qcfzw_chain z).1
  hPCL := (sr2h2qcfzw_chain z).2.1
  hPH := (sr2h2qcfzw_chain z).2.2.1
  hORIG := (sr2h2qcfzw_chain z).2.2.2.1
  hCO := (sr2h2qcfzw_chain z).2.2.2.2.1
  hCJ := (sr2h2qcfzw_chain z).2.2.2.2.2.1
  hJINV := (sr2h2qcfzw_chain z).2.2.2.2.2.2.1
  hPAR := (sr2h2qcfzw_chain z).2.2.2.2.2.2.2.1
  hCW := (sr2h2qcfzw_chain z).2.2.2.2.2.2.2.2.1
  hCOFF := (sr2h2qcfzw_chain z).2.2.2.2.2.2.2.2.2.1
  hSW := (sr2h2qcfzw_chain z).2.2.2.2.2.2.2.2.2.2.1
  hSOFF := (sr2h2qcfzw_chain z).2.2.2.2.2.2.2.2.2.2.2.1
  hKEYS := (sr2h2qcfzw_chain z).2.2.2.2.2.2.2.2.2.2.2.2.1
  hPRW := (sr2h2qcfzw_chain z).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  hLAYI := (sr2h2qcfzw_chain z).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  hPRT := (sr2h2qcfzw_chain z).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  hCNT := (sr2h2qcfzw_chain z).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  hTJ := (sr2h2qcfzw_chain z).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  hcap := z.hcap
  hspace := z.hfit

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
`sr2h2qcfzwMem z μ'`: the memory after K with the PRT parity table (W's own `ParB` writes it later; W's `G.μ0` is this memory).
`sr2h2qcfzw_conv`: from `Sr2h2qcfzqPre μ5`, K's `BodyOK` and K's post at `μ'`, the W input bundle `Sr2h2qcfzbIn` at `sr2h2qcfzwMem z μ'`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The memory after K with the PRT parity table written (the `μ0` of part W). -/
def sr2h2qcfzwMem (z : Sr2h2qcfzlLay) (μ' : ℕ → ℤ) : ℕ → ℤ := fun x =>
  if z.PRT ≤ x ∧ x < z.PRT + z.n then (((x - z.PRT) % 2 : ℕ) : ℤ) else μ' x

theorem sr2h2qcfzw_mem_eq {z : Sr2h2qcfzlLay} {μ' : ℕ → ℤ} {x : ℕ} (h : x < z.PRT ∨ z.PRT + z.n ≤ x) :
    sr2h2qcfzwMem z μ' x = μ' x := by
  unfold sr2h2qcfzwMem
  rw [if_neg (by omega)]

theorem sr2h2qcfzw_mem_prt {z : Sr2h2qcfzlLay} {μ' : ℕ → ℤ} {i : ℕ} (h : i < z.n) :
    sr2h2qcfzwMem z μ' (z.PRT + i) = ((i % 2 : ℕ) : ℤ) := by
  unfold sr2h2qcfzwMem
  rw [if_pos (by omega)]
  simp

theorem sr2h2qcfzw_notWg (z : Sr2h2qcfzlLay) (μ5 : ℕ → ℤ) {x : ℕ} (h : x < z.SCR) :
    ¬ (sr2h2qcfzkG z μ5).Wg x := by
  have := z.hLAY; have := z.hKEYS; have := z.hPRW; have := z.hLAYI; have := z.hPRT; have := z.hCNT
  unfold Sr2h2qcfkG.Wg sr2h2qcfzkG
  simp only
  omega

/-- Memory facts of the regions below `SCR` and outside `PRT` transfer from `μ5` to the memory of W. -/
theorem sr2h2qcfzw_mem_lo {z : Sr2h2qcfzlLay} {μ5 μ' : ℕ → ℤ}
    (hfr : ∀ x, ¬ (sr2h2qcfzkG z μ5).Wg x → μ' x = μ5 x) {x : ℕ} (h : x < z.SCR) :
    sr2h2qcfzwMem z μ' x = μ5 x := by
  have := z.hLAY; have := z.hKEYS; have := z.hPRW; have := z.hLAYI; have := z.hPRT; have := z.hCNT
  rw [sr2h2qcfzw_mem_eq (by omega), hfr x (sr2h2qcfzw_notWg z μ5 h)]

section Len

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub}

theorem sr2h2qcfzw_keyW_len : (sr2h2qcfkKeyW E sub Fr lab).length = 6 * (sr2hp2cKeys E sub Fr lab).length := by
  rw [sr2h2qcfzb_keyW_eq, List.length_flatMap]
  simp [sr2h2qcfzbKw, List.sum_const_nat]
  ring

theorem sr2h2qcfzw_prwW_len : (sr2h2qcfkPrwW E sub Fr lab).length =
    3 * sr2h2qcfkRowOff E sub Fr lab (sr2h2qcfkTC E sub Fr lab).length := by
  have h := sr2h2qcfzb_rowOff_eq sub Fr lab (i := (sr2h2qcfkTC E sub Fr lab).length) le_rfl
  rw [List.take_of_length_le (by simp)] at h
  unfold sr2h2qcfkPrwW
  rw [List.length_flatMap, ← h]

end Len

set_option maxHeartbeats 8000000 in
theorem sr2h2qcfzw_conv {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    {μ5 μ' : ℕ → ℤ}
    (hP : Sr2h2qcfzqPre M A φ Fr ξ μ5 z)
    (hK : Sr2h2qcfkBodyOK E.lim (sr2h2qcfzkG z μ5) E A.sub Fr (A.sel M φ Fr).dat.lab)
    (hzCls : z.nCls = Fr.F.nCls)
    (hcapC : sr2h2qcfzbC0 A.sub Fr (A.sel M φ Fr).dat.lab (A.sel M φ Fr).dat.lab.nT ≤ z.capC)
    (hcapS : sr2h2qcfzbS0 A.sub Fr (A.sel M φ Fr).dat.lab (A.sel M φ Fr).dat.lab.nT ≤ z.capS)
    (hfr : ∀ x, ¬ (sr2h2qcfzkG z μ5).Wg x → μ' x = μ5 x)
    (hcnt : μ' z.CNT = (((sr2hp2cKeys E A.sub Fr (A.sel M φ Fr).dat.lab).length : ℕ) : ℤ))
    (hkey : SegN μ' z.KEYS (sr2h2qcfkKeyW E A.sub Fr (A.sel M φ Fr).dat.lab))
    (hprw : SegN μ' z.PRW (sr2h2qcfkPrwW E A.sub Fr (A.sel M φ Fr).dat.lab))
    (hlayi : SegN μ' z.LAYI ((sr2h2qcfzkG z μ5).layIG (sr2h2qcfzkG z μ5).nT))
    (hword : 64 * (2 ^ E.w + E.x.n * A.nSub + E.x.n + A.nSub + Fr.F.nCls +
      sr2h2qcfgPre E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
        (E.x.n * A.nSub) + (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length + z.cap + 1) ≤ E.lim.word)
    (hpools : nPools ≤ E.lim.space) :
    Sr2h2qcfzbIn A.sub { Fr with ξ := ξ } (A.sel M φ Fr).dat.lab A.orig E.lim (sr2h2qcfzwMem z μ')
      (sr2h2qcfzwLay z) ((sr2h2qcfzkG z μ5).layIG (sr2h2qcfzkG z μ5).nT) E.csr.lOff
      (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) := by
  obtain ⟨H, hJ0, hPCL, hPH, hORIG⟩ := hP
  have hcaps := sr2h2qcfzk_caps H
  have hLO := sr2h2qcfzw_layOff hK
  have hRO := sr2h2qcfzw_rowOff hK
  have hKY := sr2h2qcfzw_keys hK
  have hLg := sr2h2qcfzw_layIG_len (g := sr2h2qcfzkG z μ5) (sr2h2qcfzkG z μ5).nT
  have hch := sr2h2qcfzw_chain z
  have hnT : (sr2h2qcfzkG z μ5).nT = z.nT := rfl
  have hLayCap : (sr2h2qcfzkG z μ5).LayCap = z.LayCap := rfl
  have hPrwCap : (sr2h2qcfzkG z μ5).PrwCap = z.PrwCap := rfl
  have hKeyCap : (sr2h2qcfzkG z μ5).KeyCap = z.KeyCap := rfl
  have hscr1 := z.hLAY; have hscr2 := z.hKEYS; have hscr3 := z.hPRW; have hscr4 := z.hLAYI
  have hscr5 := z.hPRT; have hscr6 := z.hCNT
  have hSCR := z.hSCR; have hOB := z.hOB; have hCNTS := z.hCNTS; have hSOFF := z.hSOFF
  have hSW := z.hSW; have hCOFF := z.hCOFF; have hCW := z.hCW; have hPAR := z.hPAR; have hCM := z.hCM
  have hJINV := z.hJINV; have hCJ := z.hCJ; have hCO := z.hCO; have hRDz := z.hRD
  have hPCLz := z.hPCL; have hPHz := z.hPH; have hORIGz := z.hORIG
  have hn := H.hn
  have hnS := H.hnSub
  have hlo := sr2h2qcfzw_lo z
  -- the generic transfer of a region below `SCR`
  have lo : ∀ x, x < z.SCR → sr2h2qcfzwMem z μ' x = μ5 x := fun x hx => sr2h2qcfzw_mem_lo hfr hx
  refine
    { hn := H.hn, hnSub := H.hnSub, hnCls := hzCls, hspace := H.hspace
      hnRD := H.hAll
      hncj := ?hncj, hnT := ?hnT, hnKeys := ?hnKeys, hnCW := hcapC, hnSW := hcapS, hnRows := ?hnRows,
      hnLays := ?hnLays, hLIlen := ?hLIlen
      hRD := ?hRD, hPCL := ?hPCL, hPH := ?hPH, hORIG := ?hORIG
      hsbl := H.hsbl, hsb := H.hsb, hpos := H.hpos, hCO := ?hCO, hPre := H.hPre, hSeg := ?hSeg, hJ0 := ?hJ0
      hKEYS := ?hKEYS, hPRW := ?hPRW, hLAYI := ?hLAYI, hCNT := ?hCNT, hLI := ?hLI, hCP := ?hCP
      hsw := H.hsw, hword := hword, hpools := hpools }
  case hncj =>
    show _ ≤ z.n * z.n
    rw [hn]; exact H.hPre
  case hnT => exact H.hnT.symm.le
  case hnKeys =>
    show (sr2hp2cKeys E A.sub Fr (A.sel M φ Fr).dat.lab).length ≤ z.KeyCap
    rw [hKY]; exact hcaps.2.2
  case hnRows =>
    show sr2h2qcfkRowOff E A.sub Fr (A.sel M φ Fr).dat.lab (sr2h2qcfkTC E A.sub Fr (A.sel M φ Fr).dat.lab).length ≤ z.PrwCap
    rw [hRO]; exact hcaps.2.1
  case hnLays =>
    show sr2h2qcfkLayOff E A.sub Fr (A.sel M φ Fr).dat.lab (sr2h2qcfkTC E A.sub Fr (A.sel M φ Fr).dat.lab).length ≤ z.LayCap
    rw [hLO]; exact hcaps.1
  case hLIlen =>
    show _ = sr2h2qcfkLayOff E A.sub Fr (A.sel M φ Fr).dat.lab (sr2h2qcfkTC E A.sub Fr (A.sel M φ Fr).dat.lab).length
    rw [hLO]; exact hLg
  case hRD =>
    refine sr2h2qcfrrRows_mono H.hRD (fun x h1 h2 => ?_)
    have := H.hAll
    have h6 : 6 * (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length ≤ 6 * z.nE := by omega
    have h1' : z.RD ≤ x := h1
    have h2' : x < z.RD + 6 * (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length := h2
    exact lo x (by omega)
  case hPCL =>
    intro v a
    have h := Nat.mul_le_mul_right A.nSub (Nat.succ_le_of_lt v.isLt)
    rw [Nat.succ_mul] at h
    have := a.isLt
    have h1 := hlo.2.1
    rw [hn, hnS] at h1
    show sr2h2qcfzwMem z μ' (z.PCL + _) = _
    rw [lo _ (by omega)]
    exact hPCL v a
  case hPH =>
    intro c
    have : c.val < Fr.F.nCls := c.isLt
    have h1 := hlo.2.2.1
    rw [hzCls] at h1
    show sr2h2qcfzwMem z μ' (z.PH + _) = _
    rw [lo _ (by omega)]
    exact hPH c
  case hORIG =>
    intro s
    have := s.isLt
    have h1 := hlo.2.2.2.1
    rw [hnS] at h1
    show sr2h2qcfzwMem z μ' (z.ORIG + _) = _
    rw [lo _ (by omega)]
    exact hORIG s
  case hCO =>
    intro i hi
    have h1 := hlo.2.2.2.2.1
    rw [hn, hnS] at h1
    show sr2h2qcfzwMem z μ' (z.CO + _) = _
    rw [lo _ (by omega)]
    exact H.hCO i hi
  case hSeg =>
    intro k hk
    have hpreLe : sr2h2qcfgPre E.csr.lOff E.x.n A.nSub
        (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) k +
        (sr2h2qcfgCl E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
          (E.x.n * E.x.n) k).length ≤ E.x.n * E.x.n := by
      have h1 := sr2h2qcfg_pre_succ E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) k
      have h2 := sr2h2qcfg_pre_mono E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
        (show k + 1 ≤ E.x.n * A.nSub by omega)
      have h3 := H.hPre
      unfold sr2h2qcfgCnt at h1
      omega
    have h1 := hlo.2.2.2.2.2.1
    rw [hn] at h1
    refine Seg.congr (H.hSeg k hk) (fun i hi => ?_)
    simp only [List.length_map] at hi
    show sr2h2qcfzwMem z μ' (z.CJ + _ + i) = _
    rw [lo _ (by omega)]
    rfl
  case hJ0 =>
    intro j hj
    have h1 := hlo.2.2.2.2.2.2.1
    rw [hn] at h1
    show sr2h2qcfzwMem z μ' (z.JINV + j) = 0
    rw [lo _ (by omega)]
    exact hJ0 j hj
  case hKEYS =>
    have hh : SegN (sr2h2qcfzwMem z μ') z.KEYS (sr2h2qcfkKeyW E A.sub Fr (A.sel M φ Fr).dat.lab) := by
      refine Seg.congr hkey (fun i hi => ?_)
      simp only [List.length_map] at hi
      have hi := hi.trans_eq (sr2h2qcfzw_keyW_len (E := E) (sub := A.sub) (Fr := Fr) (lab := (A.sel M φ Fr).dat.lab))
      rw [sr2h2qcfzw_mem_eq (by omega)]
    exact hh
  case hPRW =>
    have hh : SegN (sr2h2qcfzwMem z μ') z.PRW (sr2h2qcfkPrwW E A.sub Fr (A.sel M φ Fr).dat.lab) := by
      refine Seg.congr hprw (fun i hi => ?_)
      simp only [List.length_map] at hi
      have hi := hi.trans_eq (sr2h2qcfzw_prwW_len (E := E) (sub := A.sub) (Fr := Fr) (lab := (A.sel M φ Fr).dat.lab))
      rw [hRO] at hi
      have := hcaps.2.1
      rw [hPrwCap] at this
      rw [sr2h2qcfzw_mem_eq (by omega)]
    exact hh
  case hLAYI =>
    have hh : SegN (sr2h2qcfzwMem z μ') z.LAYI ((sr2h2qcfzkG z μ5).layIG (sr2h2qcfzkG z μ5).nT) := by
      refine Seg.congr hlayi (fun i hi => ?_)
      simp only [List.length_map] at hi
      have := hcaps.1
      rw [hLayCap] at this
      rw [sr2h2qcfzw_mem_eq (by omega)]
    exact hh
  case hCNT =>
    have h1 := z.hCNT
    show sr2h2qcfzwMem z μ' z.CNT = _
    rw [sr2h2qcfzw_mem_eq (by omega)]
    exact hcnt
  case hLI =>
    have hh := sr2h2qcfzw_hLI H hK
    exact hh
  case hCP =>
    have hnT' : z.nT = (A.sel M φ Fr).dat.lab.nT := H.hnT
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := hlo
    have hCPm : Sr2h2qcfzkCP A.sub Fr (A.sel M φ Fr).dat.lab (sr2h2qcfzwMem z μ') z.PAR z.COFF z.CW z.SW z.SOFF := by
      refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_,
        fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ u hu => ?_, fun τ hτ u hu => ?_⟩
      · rw [lo _ (by omega)]; exact H.hCP.par0 τ hτ
      · rw [lo _ (by omega)]; exact H.hCP.par1 τ hτ
      · rw [lo _ (by omega)]; exact H.hCP.par2 τ hτ
      · rw [lo _ (by omega)]; exact H.hCP.par3 τ hτ
      · rw [lo _ (by omega)]; exact H.hCP.par4 τ hτ
      · rw [lo _ (by omega)]; exact H.hCP.par5 τ hτ
      · rw [lo _ (by omega)]; exact H.hCP.par7 τ hτ
      · rw [lo _ (by omega)]; exact H.hCP.coff τ hτ
      · rw [lo _ (by omega)]; exact H.hCP.soff τ hτ
      · have e1 := sr2h2qcfzb_C0_succ (sub := A.sub) (Fr := Fr) (lab := (A.sel M φ Fr).dat.lab) τ
        have e2 := sr2h2qcfzb_C0_mono (sub := A.sub) (Fr := Fr) (lab := (A.sel M φ Fr).dat.lab) (a := τ + 1) (b := ((A.sel M φ Fr).dat.lab).nT) (by omega)
        rw [lo _ (by omega)]; exact H.hCP.cw τ hτ u hu
      · have e1 := sr2h2qcfzb_S0_succ (sub := A.sub) (Fr := Fr) (lab := (A.sel M φ Fr).dat.lab) τ
        have e2 := sr2h2qcfzb_S0_mono (sub := A.sub) (Fr := Fr) (lab := (A.sel M φ Fr).dat.lab) (a := τ + 1) (b := ((A.sel M φ Fr).dat.lab).nT) (by omega)
        rw [lo _ (by omega)]; exact H.hCP.sw τ hτ u hu
    have hh := Sr2h2qcfzkCP.toZb (PRT := z.PRT) hCPm (fun i hi => sr2h2qcfzw_mem_prt (by omega))
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hh
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩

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
`sr2h2qcfzw_callW`: `Ends` of the W call `sr2h2qcfzpCallW o` from `frame (regs ++ [0])` at the actual memory `μ'` in time `G.bsBodyT dd + 100`.
`G` is any W global record whose argument list `G.BL CNT` is the register values (`hBL`); `G.μ0` is the memory with the PRT parity table.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The part of `Sr2h2qcfzaPl` that the W call uses (helpers at `o+1+22 .. o+1+36`). -/
structure Sr2h2qcfzwWPl (P : Program) (o : ℕ) : Prop where
  hParB : P[o + 1 + 22]? = some sr2h2qcfw2ParB
  hPc : P[o + 1 + 23]? = some (sr2h2qcfw2Pc (o + 1 + 25) (o + 1 + 26) (o + 1 + 27) (o + 1 + 32))
  hSz : P[o + 1 + 24]? = some sr2h2qcfw2Sz1
  hHalf : P[o + 1 + 25]? = some sr2h2qcfw2Half
  hMin : P[o + 1 + 26]? = some sr2h2qcfw2Min
  hInc : P[o + 1 + 27]? = some (sr2h2qcfwbsIncPass (o + 1 + 28) (o + 1 + 29))
  hJ : P[o + 1 + 28]? = some sr2h2qcfw2JSet
  hRows : P[o + 1 + 29]? = some (sr2h2qcfwbsRows (o + 1 + 30))
  hLay : P[o + 1 + 30]? = some (sr2h2qcfwbsLay (o + 1 + 31))
  hLB : P[o + 1 + 31]? = some sr2h2qcfwbsLB
  hPcB : P[o + 1 + 32]? = some (sr2h2qcfw2PcB (o + 1 + 33) (o + 1 + 34) (o + 1 + 35))
  hCopy : P[o + 1 + 33]? = some sr2h2qcfw2Copy
  hSlab : P[o + 1 + 34]? = some sr2h2qcfw2SlabF
  hHdr : P[o + 1 + 35]? = some sr2h2qcfw2Hdr
  hWbody : P[o + 1 + 36]? = some (sr2h2qcfw2Body (o + 1 + 22) (o + 1 + 23) (o + 1 + 24))


variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem sr2h2qcfzw_callW {o : ℕ} (hStd : Std lim) (hl : Sr2h2qcfzwWPl P o) (hd : d + 6 ≤ lim.depth)
    {μ' : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals) (hz : Sr2h2qcfzpZ lim z) (hRE : a.RE = z.RE)
    {G : Sr2h2qcfw2Glob lim} {dd : ℕ → Sr2h2qcfw2PcData} {CNT : ℕ} (hok : Sr2h2qcfw2BodyOK G dd CNT)
    (hcsS : ∀ k < G.nPc, (dd k).cs.Pairwise (· < ·))
    (hrunS : ∀ idx < G.e.nRD, (G.e.run idx).Pairwise (· ≤ ·))
    (hE : ∀ x, G.LO ≤ x → (x < G.PRT ∨ G.PRT + G.e.n ≤ x) → μ' x = G.μ0 x)
    (hBL : G.BL CNT = [((z.RE : ℕ) : ℤ), ((z.KEYS : ℕ) : ℤ), ((z.PRW : ℕ) : ℤ), ((z.LAYI : ℕ) : ℤ),
      ((z.RD : ℕ) : ℤ), ((z.PAR : ℕ) : ℤ), ((z.CW : ℕ) : ℤ), ((z.COFF : ℕ) : ℤ), ((z.SW : ℕ) : ℤ),
      ((z.SOFF : ℕ) : ℤ), ((z.CO : ℕ) : ℤ), ((z.CJ : ℕ) : ℤ), ((z.n : ℕ) : ℤ), ((z.nSub : ℕ) : ℤ),
      ((z.PCL : ℕ) : ℤ), ((z.PH : ℕ) : ℤ), ((z.ORIG : ℕ) : ℤ), ((a.MW : ℕ) : ℤ), ((z.CNT : ℕ) : ℤ),
      ((z.JINV : ℕ) : ℤ), ((z.PRT : ℕ) : ℤ), ((z.TJ : ℕ) : ℤ), ((z.cap : ℕ) : ℤ)]) :
    Ends lim P d (sr2h2qcfzpCallW o) ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ'⟩ (G.bsBodyT dd + 100)
      fun σ => ∃ μ'' : ℕ → ℤ, σ = ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ''⟩ ∧
        μ'' G.RE = G.nPc ∧ μ'' (G.RE + 1) = ((G.RE + 4 : ℕ) : ℤ) ∧
        μ'' (G.RE + 2) = ((G.Fk dd G.nPc : ℕ) : ℤ) ∧
        μ'' (G.RE + 3) = ((G.Fk dd G.nPc + G.Res dd G.nPc : ℕ) : ℤ) ∧
        (∀ k < G.nPc, μ'' (G.RE + 4 + k) = ((G.Fk dd k : ℕ) : ℤ)) ∧
        (∀ k < G.nPc, G.TabW (dd k) (G.Fk dd k) μ'') ∧
        ∀ x, (x < G.RE ∨ G.Fk dd G.nPc ≤ x) → (x < G.e.TJ ∨ G.e.TJ + 5 * G.e.cap ≤ x) →
          (x < G.PRT ∨ G.PRT + G.e.n ≤ x) → μ'' x = μ' x := by
  have hM := sr2h2qcfwbsBody_meets (P := P) (d := d + 1) hl.hWbody hl.hParB hl.hPc hl.hSz hl.hHalf hl.hMin hl.hInc hl.hJ
    hl.hRows hl.hLay hl.hLB hl.hPcB hl.hCopy hl.hSlab hl.hHdr (by omega) hok hcsS hrunS hE
  rw [hBL] at hM
  have := hz.b_RD; have := hz.b_PAR; have := hz.b_CW; have := hz.b_COFF; have := hz.b_CO
  have := hz.b_CJ; have := hz.b_KEYS; have := hz.b_PRW; have := hz.b_CNT; have := hz.b_LAYI
  unfold sr2h2qcfzpCallW sr2h2qcfzpRegs
  light_call hM using Sr2h2qcfw2Glob.bsBodyT with r μ1 ⟨hr, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨μ1, ?_, h1, h2, h3, h4, h5, h6, h7⟩
  subst hr
  simp [setLocal]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
`sr2h2qcfzw_run`: the whole body `sr2h2qcfzkBody o (sr2h2qcfzqZero o)` = prefix + K + W + `0 := μ[RE+3]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Sim

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Every run of `s` is a run of `s'` (brackets of `;;` do not matter). -/
def Sr2h2qcfzwSim (lim : Limits) (P : Program) (d : ℕ) (s s' : Stmt) : Prop :=
  ∀ σ σ' c, Exec lim P d s σ σ' c → Exec lim P d s' σ σ' c

theorem sr2h2qcfzw_sim_assoc (a b c : Stmt) : Sr2h2qcfzwSim lim P d ((a ;; b) ;; c) (a ;; (b ;; c)) := by
  intro σ σ' n h
  cases h with
  | seq h12 h3 =>
    cases h12 with
    | seq h1 h2 =>
      have := Exec.seq h1 (Exec.seq h2 h3)
      rwa [← Nat.add_assoc] at this

theorem sr2h2qcfzw_sim_cons {a X Y W : Stmt} (h : Sr2h2qcfzwSim lim P d (X ;; Y) W) :
    Sr2h2qcfzwSim lim P d ((a ;; X) ;; Y) (a ;; W) := by
  intro σ σ' n he
  cases he with
  | seq h12 h3 =>
    cases h12 with
    | seq h1 h2 =>
      have := Exec.seq h1 (h _ _ _ (Exec.seq h2 h3))
      rwa [← Nat.add_assoc] at this

theorem sr2h2qcfzw_sim_refl (s : Stmt) : Sr2h2qcfzwSim lim P d s s := fun _ _ _ h => h

theorem sr2h2qcfzw_sim_trans {a b c : Stmt} (h1 : Sr2h2qcfzwSim lim P d a b) (h2 : Sr2h2qcfzwSim lim P d b c) :
    Sr2h2qcfzwSim lim P d a c := fun _ _ _ h => h2 _ _ _ (h1 _ _ _ h)

theorem sr2h2qcfzw_ends_sim {s s' : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}
    (hs : Sr2h2qcfzwSim lim P d s s') (h : Ends lim P d s σ T Q) : Ends lim P d s' σ T Q := by
  obtain ⟨σ', c, he, hc, hq⟩ := h
  exact ⟨σ', c, hs _ _ _ he, hc, hq⟩

end Sim

theorem sr2h2qcfzw_RE_le {lim : Limits} (K : Sr2h2qcfw2Glob lim) (dd : ℕ → Sr2h2qcfw2PcData) :
    K.RE ≤ K.Fk dd K.nPc + K.Res dd K.nPc := by
  have := K.Fk_ge dd K.nPc
  omega


set_option maxHeartbeats 16000000 in
theorem sr2h2qcfzw_run (M : ℕ) (hM : 10 ^ 98 ≤ M) : ∃ N1 kk : ℕ,
    ∀ {o N0 kT Kx kx : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv} {nPools : ℕ}
    {POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)} {z : Sr2h2qcfzlLay}
    {P : Program} {d : ℕ},
    N1 ≤ N0 →
    Sr2h2qcfzqEnt (kT := kT) M N0 planNeed E POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z →
    Sr2h2qcfzc3Pl P o → P[o + 1 + 33]? = some sr2h2qcfw2Copy → Sr2h2qcfzkPl P (o + 2 + 37) →
    Sr2h2qcfzwWPl P o → d + 6 ≤ E.lim.depth → 4 ≤ z.n →
    (2 * ((Fr.F.dims.ACU ^ Fr.F.t : ℕ) : ℤ) + 2) ≤ E.lim.word →
    (2 * (Fr.F.nBin : ℤ) + 2) ≤ E.lim.word → (Fr.F.t : ℤ) ≤ E.lim.word →
    Sr2hrb2Ctx M E p (A.sel M φ { Fr with ξ := ξ }) A.orig →
    sr2h2qcfzbC0 A.sub Fr (A.sel M φ Fr).dat.lab (A.sel M φ Fr).dat.lab.nT ≤ z.capC →
    sr2h2qcfzbS0 A.sub Fr (A.sel M φ Fr).dat.lab (A.sel M φ Fr).dat.lab.nT ≤ z.capS →
    64 * (2 ^ E.w + E.x.n * A.nSub + E.x.n + A.nSub + Fr.F.nCls +
      sr2h2qcfgPre E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
        (E.x.n * A.nSub) + (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length + z.cap + 1) ≤ E.lim.word →
    nPools ≤ E.lim.space →
    sr2plBudget 16000 (kk + 1) srCeilExp2Q E.x.n ≤ z.B →
    ∀ (TK : ℕ),
    (∀ μ5, Sr2h2qcfzqPre M A φ Fr ξ μ5 z → (sr2h2qcfzkG z μ5).BT + 100 ≤ TK) →
    (∀ μ5, Sr2h2qcfzqPre M A φ Fr ξ μ5 z →
      Sr2h2qcfzkEx3 Kx kx A.sub Fr (A.sel M φ Fr).dat.lab E.lim z E.csr.lOff) →
    Ends E.lim P d (sr2h2qcfzkBody o (sr2h2qcfzqZero o))
      ⟨frame [(((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).TC : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).nPools : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).POOLIN : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).BASE : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RA : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RB : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RC : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RD : ℕ) : ℤ),
        (((sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RE : ℕ) : ℤ)], μ⟩
      (3155 + sr2h2qcfzqRunT E A.sub Fr (A.sel M φ Fr).dat.lab z + TK +
        (sr2plBudget 16000 (kk + 1) srCeilExp2Q E.x.n + 100) + 10)
      (fun σ => ∃ (μ' : ℕ → ℤ) (RF : ℕ), σ.mem = μ' ∧ σ.loc 0 = RF ∧
        z.RE ≤ RF ∧ RF ≤ z.RE + 4 + 2 * z.B ∧ RF ≤ z.space ∧ (∀ a < z.RE, μ' a = μ a) ∧
        ∃ Tb, Sr2h2qcfTabsAt ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ) Tb z.RE RF μ') := by
  obtain ⟨N1, kk, hbr⟩ := sr2h2qcfza_brW M hM
  refine ⟨N1, kk, ?_⟩
  intro o N0 kT Kx kx planNeed E nPools POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ z P d
    hN1 H hl hpl hlK hlW hd hn4 hpw hnb htw hctx hcapC hcapS hword hpools hBud TK hTK hX
  have hK := sr2h2qcfzw_runK (d := d) H hl hpl hlK (by omega) hn4 hpw hnb htw TK hTK hX
  have hrd := sr2h2qcfzq_rd' H
  have hz := sr2h2qcfzp_Z H.hStd z hrd.hsp hrd.hn1
  have hsim : Sr2h2qcfzwSim E.lim P d ((((sr2h2qcfzpPro ;; sr2h2qcfzpCopies o ;; sr2h2qcfzqZero o ;; sr2h2qcfzpCallP o ;; sr2h2qcfzpCallR o ;; sr2h2qcfzpCallG o ;; sr2h2qcfzpCallC o ;; sr2h2qcfzpCallOB o)) ;; sr2h2qcfzkCallK (o + 2 + 37)) ;;
      (sr2h2qcfzpCallW o ;; .set 0 (Expr.load (v 8 +' k 3)))) (sr2h2qcfzkBody o (sr2h2qcfzqZero o)) := by
    refine sr2h2qcfzw_sim_trans (sr2h2qcfzw_sim_assoc _ _ _) ?_
    unfold sr2h2qcfzkBody
    repeat refine sr2h2qcfzw_sim_cons ?_
    exact sr2h2qcfzw_sim_refl _
  refine sr2h2qcfzw_ends_sim hsim ?_
  refine Ends.seq _ (sr2plBudget 16000 (kk + 1) srCeilExp2Q E.x.n + 100 + 10) (hK.mono le_rfl ?_) (by omega)
  rintro σ ⟨μ5, μ', rfl, hP, hbelow, hOKK, hcnt, hkey, hprw, hlay, hlayi, hfr⟩
  have hconv := sr2h2qcfzw_conv hP hOKK H.hzCls hcapC hcapS hfr hcnt hkey hprw hlayi hword hpools
  obtain ⟨e, K', dd, hEq, hMem, hKeq, hdd, hnPc, hnK, hlink, hbok, hcs, hrun, hT, hRF⟩ :=
    hbr N0 kT planNeed E hN1 (by have := H.hN100; omega) H.hOk nPools p (A.sel M φ { Fr with ξ := ξ }) A.orig
      hctx hconv hBud
  subst hKeq
  have hE : ∀ x, (sr2h2qcfzbGlob (sr2h2qcfzwMem z μ') (sr2h2qcfzwLay z) e
      (((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ).nPc)).LO ≤ x →
      (x < z.PRT ∨ z.PRT + (e.n) ≤ x) → μ' x = sr2h2qcfzwMem z μ' x := by
    intro x _ hx
    have hn : e.n = z.n := by rw [hEq.hn, H.hzn]
    rw [hn] at hx
    exact (sr2h2qcfzw_mem_eq hx).symm
  have hW := sr2h2qcfzw_callW (d := d) H.hStd hlW (by omega) z (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ)
    hz hrd.hRE hbok hcs hrun hE ?hBL
  case hBL =>
    have hMW : (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).MW = 2 ^ E.w := H.hOk.hq
    have hn : e.n = z.n := by rw [hEq.hn, H.hzn]
    have hnS : e.nSub = z.nSub := (hEq.hnSub : e.nSub = A.nSub).trans H.hzSub.symm
    unfold Sr2h2qcfw2Glob.BL
    show [((z.RE : ℕ) : ℤ), ((z.KEYS : ℕ) : ℤ), ((z.PRW : ℕ) : ℤ), ((z.LAYI : ℕ) : ℤ), ((e.RD : ℕ) : ℤ),
      ((z.PAR : ℕ) : ℤ), ((z.CW : ℕ) : ℤ), ((z.COFF : ℕ) : ℤ), ((z.SW : ℕ) : ℤ), ((z.SOFF : ℕ) : ℤ),
      ((e.CO : ℕ) : ℤ), ((e.CJ : ℕ) : ℤ), ((e.n : ℕ) : ℤ), ((e.nSub : ℕ) : ℤ), ((e.PCL : ℕ) : ℤ),
      ((e.PH : ℕ) : ℤ), ((e.ORIG : ℕ) : ℤ), ((e.MW : ℕ) : ℤ), ((z.CNT : ℕ) : ℤ), ((e.JINV : ℕ) : ℤ),
      ((z.PRT : ℕ) : ℤ), ((e.TJ : ℕ) : ℤ), ((e.cap : ℕ) : ℤ)] = _
    rw [hEq.hRD, hEq.hCO, hEq.hCJ, hn, hnS, hEq.hPCL, hEq.hPH, hEq.hORIG, hEq.hMW, hMW, hEq.hJINV, hEq.hTJ,
      hEq.hcap]
    rfl
  refine Ends.seq (sr2plBudget 16000 (kk + 1) srCeilExp2Q E.x.n + 100) 10 (hW.mono (Nat.add_le_add_right hT 100) ?_) le_rfl
  rintro σ ⟨μ'', rfl, h0, h1, h2, h3, htp, htab, hfrm⟩
  have hPE := hbok.hPE
  have hspz : E.lim.space = z.space := H.hsp
  have hREz : (sr2h2qcfzqVals E nPools POOL_IN BASE RA RB RC RD RE μ).RE = z.RE := hrd.hRE
  have h3' : μ'' (z.RE + 3) = (((sr2h2qcfzbGlob (sr2h2qcfzwMem z μ') (sr2h2qcfzwLay z) e
      (((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ).nPc)).Fk dd _ +
      (sr2h2qcfzbGlob (sr2h2qcfzwMem z μ') (sr2h2qcfzwLay z) e
      (((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ).nPc)).Res dd _ : ℕ) : ℤ) := h3
  have hStd := H.hStd
  have hREsp := hz.hREsp
  refine Ends.set ?_ ?_ ?_
  · light_side [sr2h2qcfzpRegs, frame, hREz, h3']
  · light_time
  · have hlo1 := (sr2h2qcfzw_lo z).1
    have hlay := z.hLAY; have := z.hKEYS; have := z.hPRW; have := z.hLAYI; have := z.hPRT; have := z.hCNT
    have := z.hTJ; have := z.hRD; have := z.hWS; have := z.hRW; have := z.hLO
    have hRElt : z.RE < z.SCR := by omega
    have hSCRTJ : z.SCR ≤ z.PRT ∧ z.PRT ≤ z.TJ := by omega
    refine ⟨μ'', _, rfl, ?_, ?_, hRF, ?_, ?_, ?_⟩
    · simp [Expr.val, sr2h2qcfzpRegs, frame, hREz]
      rw [show ((z.RE : ℤ) + 3).toNat = z.RE + 3 by omega]
      exact h3'
    · exact sr2h2qcfzw_RE_le (sr2h2qcfzbGlob (sr2h2qcfzwMem z μ') (sr2h2qcfzwLay z) e _) dd
    · rw [← hspz]; exact hPE
    · intro a ha
      have h1 := hfrm a (Or.inl ha) (Or.inl (show a < e.TJ by have hTJe : e.TJ = z.TJ := hEq.hTJ; omega)) (Or.inl (show a < z.PRT by omega))
      exact h1.trans ((hfr a (sr2h2qcfzw_notWg z μ5 (by omega))).trans (hbelow a ha))
    · exact ⟨_, sr2h2qcfw2_tabs hnPc (fun k => Classical.choice (hlink k.val k.isLt)) h0 h1 h2 h3 htp htab le_rfl⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzh_place {P : Program} {o : ℕ} (h : sr2hbAt P o (sr2h2qcfzgCode o)) :
    P[o]? = some (sr2h2qcfzkBody o (sr2h2qcfzqZero o)) ∧ Sr2h2qcfzc3Pl P o ∧
    P[o + 1 + 33]? = some sr2h2qcfw2Copy ∧ Sr2h2qcfzkPl P (o + 2 + 37) ∧ Sr2h2qcfzwWPl P o := by
  obtain ⟨h0, h1, h2, h3⟩ := sr2h2qcfzg_place h
  have key : ∀ k (hk : k < (sr2h2qcfzc3H o).length), P[o + 1 + k]? = some ((sr2h2qcfzc3H o)[k]'hk) := h1
  refine ⟨h0, sr2h2qcfzc3_pl h1 h2, sr2h2qcfzg_copy_pl h1, sr2h2qcfzk_pl h3, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | exact key 22 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 23 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 24 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 25 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 26 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 27 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 28 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 29 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 30 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 31 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 32 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 33 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 34 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH]) | exact key 35 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])
  | exact key 36 (by simp [sr2h2qcfzc3H, sr2h2qcfzaH])

/-- The extent of stage F: `4 + 2 n^3`. -/
def sr2h2qcfzhExt : List ℕ → ℕ
  | [n, _, _] => 4 + 2 * n ^ 3
  | _ => 0

theorem sr2h2qcfzh_ext_poly : ∃ s k' : ℕ, ∀ ps, sr2h2qcfzhExt ps ≤ polyBound s k' ps := by
  refine ⟨4, 3, ?_⟩
  intro ps
  match ps with
  | [n, q, K] =>
    rw [sr2h2qcfzg_pb]
    simp only [sr2h2qcfzhExt]
    have h := sr2h2qcfzg_pow_le n q K 3 3 le_rfl
    have h1 : n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ n) 3
    have h2 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc 4 + 2 * n ^ 3 ≤ 16 * (n + 1) ^ 3 := by omega
      _ = 2 ^ 4 * (n + 1) ^ 3 := by norm_num
      _ ≤ 2 ^ 4 * ((n + 1) * (q + 1) * (K + 1)) ^ 3 := Nat.mul_le_mul_left _ h
  | [] => simp [sr2h2qcfzhExt]
  | [a] => simp [sr2h2qcfzhExt]
  | [a, b] => simp [sr2h2qcfzhExt]
  | _ :: _ :: _ :: _ :: _ => simp [sr2h2qcfzhExt]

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
* `sr2h2qcfzh_wordpoly`: W's polynomial word hypothesis from `10^11 (n+1)^7 ≤ word`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfzh_wordpoly {n nSub nCls g a cap w W : ℕ} (hw : w ≤ 16 * n) (hs : nSub ≤ 64 * n)
    (hc : nCls ≤ 64 * n ^ 2) (hg : g ≤ n * n) (ha : a ≤ n ^ 3) (hcap : cap = n * n * n + n + 1)
    (hW : 10 ^ 11 * (n + 1) ^ 7 ≤ W) :
    64 * (w + n * nSub + n + nSub + nCls + g + a + cap + 1) ≤ W := by
  have e3 : n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ n) 3
  have e2 : n ^ 2 ≤ (n + 1) ^ 3 := le_trans (Nat.pow_le_pow_left (Nat.le_succ n) 2) (Nat.pow_le_pow_right (by omega) (by omega))
  have e1 : n ≤ (n + 1) ^ 3 := le_trans (Nat.le_succ n) (le_trans (Nat.le_self_pow (by omega) _) le_rfl)
  have e0 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have e7 : (n + 1) ^ 3 ≤ (n + 1) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : n * nSub ≤ 64 * n ^ 2 := by
    calc n * nSub ≤ n * (64 * n) := Nat.mul_le_mul_left _ hs
      _ = 64 * n ^ 2 := by ring
  have h2 : n * n = n ^ 2 := by ring
  have h3 : n * n * n = n ^ 3 := by ring
  rw [h3] at hcap
  rw [h2] at hg
  generalize (n + 1) ^ 3 = t at *
  generalize (n + 1) ^ 7 = u at *
  generalize n ^ 3 = c3 at *
  generalize n ^ 2 = c2 at *
  nlinarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
`sr2h2qcfzh_bud_cube C k : ∃ L0, ∀ n, L0 ≤ Nat.log2 n → sr2plBudget C k srCeilExp2Q n ≤ n ^ 3`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfzh_poly_exp (C k : ℕ) : ∃ m0 : ℕ, ∀ m, m0 ≤ m → C * (8 * m + 8) ^ k ≤ 2 ^ m := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k (one_lt_two : (1 : ℝ) < 2)).bound
    (c := 1 / ((C : ℝ) * 16 ^ k + 1)) (by positivity)
  rw [Filter.eventually_atTop] at h
  obtain ⟨m1, hm1⟩ := h
  refine ⟨max m1 1, fun m hm => ?_⟩
  have hm1' := hm1 m (le_trans (le_max_left _ _) hm)
  have hm0 : 1 ≤ m := le_trans (le_max_right _ _) hm
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hm1'
  have hpos : (0 : ℝ) < (C : ℝ) * 16 ^ k + 1 := by positivity
  have h1 : (m : ℝ) ^ k * ((C : ℝ) * 16 ^ k + 1) ≤ 2 ^ m := by
    have h5 : (m : ℝ) ^ k * ((C : ℝ) * 16 ^ k + 1) ≤ 1 / ((C : ℝ) * 16 ^ k + 1) * 2 ^ m * ((C : ℝ) * 16 ^ k + 1) :=
      mul_le_mul_of_nonneg_right hm1' hpos.le
    calc _ ≤ _ := h5
      _ = 2 ^ m := by field_simp
  have h2 : C * (8 * m + 8) ^ k ≤ C * 16 ^ k * m ^ k := by
    have : (8 * m + 8) ^ k ≤ (16 * m) ^ k := Nat.pow_le_pow_left (by omega) k
    calc C * (8 * m + 8) ^ k ≤ C * (16 * m) ^ k := Nat.mul_le_mul_left _ this
      _ = C * 16 ^ k * m ^ k := by rw [mul_pow]; ring
  have h3 : ((C * 16 ^ k * m ^ k : ℕ) : ℝ) ≤ 2 ^ m := by
    push_cast
    have : (0 : ℝ) ≤ (m : ℝ) ^ k := by positivity
    nlinarith
  have h4 : ((C * (8 * m + 8) ^ k : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
    push_cast
    exact le_trans (by exact_mod_cast h2) h3
  exact_mod_cast h4

theorem sr2h2qcfzh_ceil_le : srCeilExp2Q ≤ 143 / 50 := srCeil_le_143_50

theorem sr2h2qcfzh_size_le (n : ℕ) : srExpSizeExact n srCeilExp2Q ≤ 2 ^ (Nat.log2 n * 143 / 50) := by
  have h1 : srExpSizeExact n srCeilExp2Q ≤ srExpSizeExact n (143 / 50) :=
    srExpSizeExact_mono n srCeil_nonneg sr2h2qcfzh_ceil_le
  refine h1.trans (le_of_eq ?_)
  unfold srExpSizeExact
  rw [srDyadicExpExact_of_num_den _ (num := 143) (den := 50) (by norm_num) (by norm_num)]

theorem sr2h2qcfzh_bud_cube (C k : ℕ) : ∃ L0 : ℕ, ∀ n, L0 ≤ Nat.log2 n →
    sr2plBudget C k srCeilExp2Q n ≤ n ^ 3 := by
  obtain ⟨m0, hm0⟩ := sr2h2qcfzh_poly_exp C k
  refine ⟨8 * m0 + 8, fun n hL => ?_⟩
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hL
    · exact h
  set L := Nat.log2 n with hLdef
  have h2L : 2 ^ L ≤ n := Nat.log2_self_le (by omega)
  have hm : m0 ≤ L / 8 := by omega
  have h1 := hm0 (L / 8) hm
  have h2 : (L + 1) ≤ 8 * (L / 8) + 8 := by omega
  have h3 : C * (L + 1) ^ k ≤ 2 ^ (L / 8) :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 k)) h1
  unfold sr2plBudget
  have h4 := sr2h2qcfzh_size_le n
  calc C * (L + 1) ^ k * srExpSizeExact n srCeilExp2Q ≤ 2 ^ (L / 8) * 2 ^ (L * 143 / 50) :=
        Nat.mul_le_mul h3 h4
    _ = 2 ^ (L / 8 + L * 143 / 50) := by rw [pow_add]
    _ ≤ 2 ^ (3 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = (2 ^ L) ^ 3 := by rw [mul_comm, pow_mul]
    _ ≤ n ^ 3 := Nat.pow_le_pow_left h2L 3

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
`sr2h2qcfzh_lib : ∀ M, 10^98 ≤ M → Sr2h2qcLibF (Sr2h2qcfSpecR M)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 64000000 in
theorem sr2h2qcfzh_lib : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLibF (Sr2h2qcfSpecR M) := by
  intro M hM
  obtain ⟨N1w, kkW, hW⟩ := sr2h2qcfzw_run M hM
  obtain ⟨Ne, Kc, kc, kW, hEnt⟩ := sr2h2qcfzg_ent M hM
  obtain ⟨Ntc, Ctc, kktc, hTCx⟩ := sr2h2qcfzg_TC M hM
  obtain ⟨c0, Nob, hOb⟩ := sr2h2qcfzq_obsz hM
  obtain ⟨Nc, hCtx⟩ := sr2h2qcfzg_ctx M hM
  obtain ⟨L0, hL0⟩ := sr2h2qcfzh_bud_cube 16000 (kkW + 1)
  obtain ⟨N0, hN0⟩ : ∃ N0, N0 = max (max (max (max N1w Ne) (max Ntc Nob)) (max Nc (2 ^ L0))) (max (2 ^ 100) (4 * M)) :=
    ⟨_, rfl⟩
  refine ⟨sr2h2qcfzgCode, 0, N0,
    50000 + 3155 + (2 * 1350 + 1350 * Kc) + (2 * 16000 + 16000 * Kc) + 5000 + Ctc +
      (64 * (30 * (c0 + 3) ^ 2 + 20) + 12 * c0 + 160) + ((60 + 608 + 6000 + 100) * (Kc + 4) + 100) +
      (16000 + 100) + 10,
    2 + kc + kktc + (kc + kW) + (kkW + 1), srCeilExp2Q, sr2h2qcfzgNeed Kc kc, sr2h2qcfzhExt,
    sr2h2qcfzg_need_poly Kc kc, sr2h2qcfzh_ext_poly, srCeil_nonneg, le_rfl, ?_⟩
  have b1 : N1w ≤ N0 := by rw [hN0]; omega
  have b2 : Ne ≤ N0 := by rw [hN0]; omega
  have b3 : Ntc ≤ N0 := by rw [hN0]; omega
  have b4 : Nob ≤ N0 := by rw [hN0]; omega
  have b5 : Nc ≤ N0 := by rw [hN0]; omega
  have b6 : 2 ^ L0 ≤ N0 := by rw [hN0]; omega
  have b7 : 2 ^ 100 ≤ N0 := by rw [hN0]; omega
  have b8 : 4 * M ≤ N0 := by rw [hN0]; omega
  intro Prog o hPl planNeed E hOk d nPools POOL_IN BASE p μ0 hPre hB
  intro μ RA RB RC RD RE A φ Fr ξ hC hneed
  have hn0 := hOk.hN0
  have hn100 : 2 ^ 100 ≤ E.x.n := le_trans b7 hn0
  have hn1 : 1 ≤ E.x.n := le_trans (Nat.one_le_two_pow) hn100
  have hL : 100 ≤ Nat.log2 E.x.n := (Nat.le_log2 (by omega)).2 hn100
  have h16 : 16 ≤ N0 := le_trans (by norm_num) b7
  obtain ⟨z, H, hL', hnE, hT, hSub, hCls, hlen⟩ :=
    hEnt N0 planNeed E b2 b7 b8 hOk nPools d POOL_IN BASE p μ0 μ RA RB RC RD RE A φ Fr ξ hPre hB hC hneed
  obtain ⟨hp0, hl3, hcp, hkl, hwl⟩ := sr2h2qcfzh_place hPl
  have hC' := hC
  obtain ⟨⟨⟨⟨⟨hag, hAOK, hBA, hLocA⟩, hAB, hpe, hLocB⟩, hBC, hselOK, hBd, hLocC⟩, hCD, hLocD⟩, hDE, hPhase, hLocE⟩ := hC'
  have hOKS := hselOK ξ
  have hctx := hCtx N0 planNeed E b5 h16 hOk nPools p (A.sel M φ { Fr with ξ := ξ }) A.orig ⟨hOKS, hPhase⟩ hAOK.horig
  have hneedW := hneed.word
  have hW7 : ((sr2h2qcfzk_needWord Kc kc E.x.n : ℕ) : ℤ) ≤ E.lim.word := by
    simpa only [sr2h2qcfzgNeed] using hneedW
  have hw7 : ((10 ^ 11 * (E.x.n + 1) ^ 7 : ℕ) : ℤ) ≤ E.lim.word := by
    refine le_trans ?_ hW7
    unfold sr2h2qcfzk_needWord
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hWd : ((10 ^ 11 * (E.x.n + 1) ^ 4 : ℕ) : ℤ) ≤ E.lim.word := by
    have := H.hWd; unfold sr2h2qcfzqWd at this; exact this
  have hF : Fr.F = sr2h2qccF M A φ := hOKS.frame
  obtain ⟨htF, hacu, hbinF, hpw, hnb, htw⟩ := hOb N0 planNeed E b4 hOk nPools p A φ Fr hAOK hpe hF
    (w := E.lim.word) (by exact_mod_cast hWd)
  have hsbl : ∀ j, (if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0 : ℕ) < A.nSub := fun j => by
    by_cases hj : j < E.x.n
    · simp only [hj, dite_true]; exact (A.sub ⟨j, hj⟩).isLt
    · simp only [hj, dite_false]; exact Fin.pos (A.sub ⟨0, A.hn⟩)
  have hpre := sr2h2qcfg_pre_le E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0) hsbl
  have hAll := sr2h2qcfzg_all_le H
  have hAll' : (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length ≤ z.nE := by
    have e : (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length =
        sr2h2qcfzkRo A.sub Fr (A.sel M φ Fr).dat.lab (A.sel M φ Fr).dat.lab.nT := by
      unfold sr2h2qcfzbAll sr2h2qcfrrAll sr2h2qcfzkRo
      rw [List.length_flatMap, sr2h2qcfzk_lsum]
      simp
    rw [e]; exact hAll
  have hn3 : z.nE ≤ E.x.n ^ 3 := by
    have h2 : 2 ^ (Nat.log2 E.x.n * 38 / 100) ≤ E.x.n :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.log2_self_le (by omega))
    calc z.nE ≤ E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100) := hnE
      _ ≤ E.x.n ^ 2 * E.x.n := Nat.mul_le_mul_left _ h2
      _ = E.x.n ^ 3 := by ring
  have hword : 64 * (2 ^ E.w + E.x.n * A.nSub + E.x.n + A.nSub + Fr.F.nCls +
      sr2h2qcfgPre E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
        (E.x.n * A.nSub) + (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length + z.cap + 1) ≤ E.lim.word := by
    have hcap : z.cap = E.x.n * E.x.n * E.x.n + E.x.n + 1 := by
      rw [z.hcap, z.hB, H.hzn]
    have h := sr2h2qcfzh_wordpoly (n := E.x.n) (nSub := A.nSub) (nCls := Fr.F.nCls)
      (g := sr2h2qcfgPre E.csr.lOff E.x.n A.nSub (fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0)
        (E.x.n * A.nSub))
      (a := (sr2h2qcfzbAll E A.sub Fr (A.sel M φ Fr).dat.lab).length) (cap := z.cap) (w := 2 ^ E.w)
      (W := 10 ^ 11 * (E.x.n + 1) ^ 7) (sr2h2qcfzk_hqn_of hOk hn1) hSub hCls hpre (hAll'.trans hn3) hcap le_rfl
    have h' := le_trans (Int.ofNat_le.2 h) hw7
    exact_mod_cast h'
  have hpools : nPools ≤ E.lim.space := by
    have h1 := hPre.2.2.1
    have h2 := hOk.hl1; have h3 := hOk.hl2; have h4 := hOk.hl3; have h5 := hOk.hl4; have h6 := hOk.hl5
    have h7 := hOk.hl6
    have h8 := hOk.hneed.cells
    have hnn : 1 ≤ E.x.n * E.x.n := Nat.mul_pos hn1 hn1
    have : 2 ^ E.B ≤ E.x.n * E.x.n * 2 ^ E.B := Nat.le_mul_of_pos_left _ hnn
    omega
  have hBud : sr2plBudget 16000 (kkW + 1) srCeilExp2Q E.x.n ≤ z.B := by
    rw [z.hB, H.hzn]
    have := hL0 E.x.n ((Nat.le_log2 (by omega)).2 (le_trans b6 hn0))
    refine this.trans (le_of_eq ?_)
    ring
  have hdep := hneed.depth
  simp only [sr2h2qcfzgNeed] at hdep
  have hn4 : 4 ≤ z.n := by
    rw [H.hzn]; exact le_trans (by norm_num) hn100
  have hTK : ∀ μ5, Sr2h2qcfzqPre M A φ Fr ξ μ5 z → (sr2h2qcfzkG z μ5).BT + 100 ≤
      sr2plBudget ((60 + 608 + 6000 + 100) * (Kc + 4) + 100) (kc + kW) srCeilExp2Q E.x.n :=
    fun μ5 hP => sr2h2qcfzg_TK (N0 := N0) (kT := 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) (planNeed := planNeed) (POOL_IN := POOL_IN) (BASE := BASE) (p := p) (μ0 := μ0) (μ := μ) (RA := RA) (RB := RB) (RC := RC) (RD := RD) (RE := RE) (K := Kc) (k := kc) (kW := kW) hL hnE hT hlen hn1 μ5 hP
  have hX : ∀ μ5, Sr2h2qcfzqPre M A φ Fr ξ μ5 z →
      Sr2h2qcfzkEx3 Kc kc A.sub Fr (A.sel M φ Fr).dat.lab E.lim z E.csr.lOff := fun μ5 _ =>
    sr2h2qcfzg_hX H hnE hSub hT hnb hW7
  have hE := hW (d := d + 3) (o := o) (N0 := N0) (kT := 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) (Kx := Kc) (kx := kc) b1 H hl3 hcp hkl hwl
    (by omega) hn4 hpw hnb htw hctx (sr2h2qcfzg_capC H) (sr2h2qcfzg_capS H) hword hpools hBud _ hTK hX
  have hTC := hTCx N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E b3 h16 hOk nPools p A φ Fr ξ hctx H hL hnE
  have hnTe := sr2h2qcfzq_nT H
  have hm := sr2h2qcfzt_master (n := E.x.n) (nE := z.nE) (nT := (A.sel M φ Fr).dat.lab.nT) (nSub := A.nSub)
    (nCls := Fr.F.nCls) (K := Kc) (k := kc) (c0 := c0) (t := Fr.F.t) (nBin := Fr.F.nBin)
    (TC := sr2h2qcfzqCT E A.sub Fr (A.sel M φ Fr).dat.lab z)
    (TK := sr2plBudget ((60 + 608 + 6000 + 100) * (Kc + 4) + 100) (kc + kW) srCeilExp2Q E.x.n)
    (TW := sr2plBudget 16000 (kkW + 1) srCeilExp2Q E.x.n + 100) (glue := 10) (Cc := Ctc) (kc := kktc)
    (Ck := (60 + 608 + 6000 + 100) * (Kc + 4) + 100) (kk := kc + kW) (Cw := 16000 + 100) (kw := kkW + 1) (Cg := 10)
    hL hn1 hnE hT hAOK.hnSub hCls htF hbinF hTC le_rfl (sr2h2qcfzt_plus_const le_rfl) le_rfl
  have hT' : 3155 + sr2h2qcfzqRunT E A.sub Fr (A.sel M φ Fr).dat.lab z +
      sr2plBudget ((60 + 608 + 6000 + 100) * (Kc + 4) + 100) (kc + kW) srCeilExp2Q E.x.n +
      (sr2plBudget 16000 (kkW + 1) srCeilExp2Q E.x.n + 100) + 10 ≤
      sr2plBudget (50000 + 3155 + (2 * 1350 + 1350 * Kc) + (2 * 16000 + 16000 * Kc) + 5000 + Ctc +
        (64 * (30 * (c0 + 3) ^ 2 + 20) + 12 * c0 + 160) + ((60 + 608 + 6000 + 100) * (Kc + 4) + 100) +
        (16000 + 100) + 10) (2 + kc + kktc + (kc + kW) + (kkW + 1)) srCeilExp2Q E.x.n := by
    refine le_trans (le_of_eq ?_) hm
    unfold sr2h2qcfzqRunT
    rw [H.hzn, H.hzSub, H.hzCls, hnTe]
    omega
  refine Meets.of_body hp0 (hE.mono hT' ?_)
  rintro σ ⟨μ', RF, hmem, h0, h1, h2, h3, h4, Tb, hTb⟩
  subst hmem
  have hRE := H.hRE
  have hB3 : z.B = E.x.n * E.x.n * E.x.n := by rw [z.hB, H.hzn]
  subst hRE
  refine ⟨RF, ⟨h0, h1, ?_, h4⟩, Tb, hTb⟩
  simp only [sr2h2qcfzhExt]
  rw [hB3] at h2
  have e : E.x.n * E.x.n * E.x.n = E.x.n ^ 3 := by ring
  omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcf_ram_done : stub_pi% @sr2h2qcf_ram.stmt := sr2h2qcfzh_lib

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
# Affine wTups prep, prologue (`ModSr2LayAffineKindRamTuAT4a`)

Prefix `sr2lakat4`.

`sr2lakat4Pro x : Stmt` is a statement FRAGMENT (not a procedure) of the prep body; the locals
`0..17+m` are the top args (`sr2lake3sArgs`), `b = 18 + m`. It computes, in locals
`b+0 H = O+G, b+1 PB = PARB+np+8, b+2 A0 = H+48, b+3 REL = O = TUP+2G, b+4 WT, b+5 WS, b+6 NTb,
b+7 17^dZ, b+8 17^dX, b+9 labT, b+10 labS, b+11 UT, b+12 US, b+13 tgtW, b+14 srcW, b+15 EDG,
b+16 CLS (= M[TUP]), b+17 LAY = TUP+G, b+18 G` (b+19.. scratch), where `G = cG*S^dG`
(`sr2lkrwPolyE`), `EDG = PARB - bE`, `bE = cE*S^dE`. Header region `H..H+47` is free (AT1 uses
H..H+7, AT2b H..H+41), tables start at `A0`. Group-1 call args: `[v b, .., v (b+12), v 1, v 3, v 11,
v (b+13), v (b+14)]`.
Sequence: G, LAY, O; layw `[PARB+4, LAY, O]`; REL `[FR, LAY, O]`; H, A0, PB, bE, EDG; record
reads (dX dZ labS labT US OS FS UT OT FT) from LAY; p17(dX), p17(dZ) at scratch PB; NTb, pow2 x2,
tgtW, srcW; wEdges `[sr2lcArgs, FR, TUP(=OUTC), EDG, es, PARB]` (LAST memory-changing call); CLS.

**`sr2lakat4_pro_meets`** (statement in the file): callee facts are HYPOTHESES in the sr2lake8 style:
`hLay` (layw at the call memory, post `Seg LAY ∧ kept < LAY ∧ kept >= PARB`), `hRel` (REL at any
memory agreeing below LAY with Seg LAY and kept >= PARB; post `r = RelEnd ∧ RelAt O ∧ kept < O ∧
kept >= PARB`), `hEd` (wEdges at any memory agreeing with μ below TUP and on `[PARB, PARB+np)`;
post `∃ CLS END, r = END ∧ μ' TUP = CLS ∧ EDG ≤ CLS ∧ CLS ≤ END ∧ END ≤ PARB ∧ RE μ' CLS END ∧
kept < EDG except TUP`). Arithmetic hyps: `G ≥ |record|`, `G ≥ NTb·WT + WT`, `TUP+3G+48 ≤ EDG`,
`PARB+np+8+sr2lake6P17D ≤ space`, one word bound `WB` (sum of all values incl. NTb, tgtW, srcW,
G, PB), `(cG+1)S^(dG+1) ≤ word`, `(cE+1)S^(dE+1) ≤ word`. Post: locals as listed (frame kept),
`∃ CLS END` wEdges post, `Seg LAY record`, `Sr2lake4RelAt O φ`, memory below TUP kept.
Time `sr2lakat4T x TLay TRel TEd dX dZ (UT+OT+FT) (US+OS+FS)`.

**Sentinel (main-approved):** `TUP + 2^(w+1) ≤ PARB` is to be discharged in AT4b from `PARB = TUP + bnd`, `bnd = c·S^d ≥ 2·S ≥ 2^(w+1)` for the package's chosen `c ≥ c0 ≥ 2`, `d ≥ d0 ≥ 1` (`S = N+numR+numI+numJ+2^w+1`), a per-value fact; the need word/cells include the polynomial `2^(w+1)` term.

**REMAINING for AT4 (file AT4b, not started):** discharge `hLay`/`hRel`/`hEd` from the packages:
`Sr2lake0LayW.meets` and `Sr2lake4RelSpec` at `{lim with space := PARB}` + `sr2lvkpae_restrict`
(ModSr2LayVisKindProjRamEdP; gives the `kept >= PARB` clause), with `Sr2lcPre` at the restricted
lim: NOT derivable directly (`Sr2Room.sentinel` needs `L_VAL+lOff+2^(w+1) ≤ PARB`); use the
clamped CSR `sr2lkrcCsr`/`sr2nlCsrMove` (ModSr2LayKindRamLibTupsClamp) and the extra hypothesis
`TUP + 2^(w+1) ≤ PARB`. `hEd` from `Sr2lake2WEdges` (via `Sr2lake2Pkg ... sr2lake2EdF`, instantiated at
`c d ≥ c0_ed,d0_ed`, bE = sr2lkrwBnd c d): needs `Sr2lcPre` at `TUP`->`OUTC=TUP`, digits `FR+nd ≤ TUP`,
`Seg μ PARB parOf`, need Ok at `PARB+np`, all transferable from memory below TUP.
Pitfalls: omega is super slow when the context holds `Int.toNat` facts (2^k case splits) or many
M2-cell facts: pass toNat facts inline in `a4set ... using (show ...)`, and `clear * -` before
omega in helper haves; use `Ends.setVal` (not `setValThen`) for the LAST statement; `subst M5` (not
`subst hM5`) keeps the older memory name; compile ≈ 5 min, 16 GB cap fine.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- More layout record fields. -/
theorem sr2lakat4_seg_fields2 {μ : ℕ → ℤ} {LAY : ℕ} {lay : Sr2lakLay}
    (h : Seg μ LAY (sr2lakqLay lay)) :
    μ (LAY + 21) = (lay.US : ℤ) ∧ μ (LAY + 22) = (lay.OS : ℤ) ∧ μ (LAY + 23) = (lay.FS : ℤ) ∧
      μ (LAY + 24) = (lay.UT : ℤ) ∧ μ (LAY + 25) = (lay.OT : ℤ) ∧ μ (LAY + 26) = (lay.FT : ℤ) := by
  have e : ∀ i, i < 28 → i < (sr2lakqLay lay).length := fun i hi => by
    simp [sr2lakqLay, sr2lakqHdr]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h 21 (e 21 (by norm_num))]; simp [sr2lakqLay, sr2lakqHdr]
  · rw [h 22 (e 22 (by norm_num))]; simp [sr2lakqLay, sr2lakqHdr]
  · rw [h 23 (e 23 (by norm_num))]; simp [sr2lakqLay, sr2lakqHdr]
  · rw [h 24 (e 24 (by norm_num))]; simp [sr2lakqLay, sr2lakqHdr]
  · rw [h 25 (e 25 (by norm_num))]; simp [sr2lakqLay, sr2lakqHdr]
  · rw [h 26 (e 26 (by norm_num))]; simp [sr2lakqLay, sr2lakqHdr]


/-- Procedure indices and constants. -/
structure Sr2lakat4Ix where
  m : ℕ
  np : ℕ
  cG : ℕ
  dG : ℕ
  cE : ℕ
  dE : ℕ
  iLay : ℕ
  iRel : ℕ
  iP17 : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  iEd : ℕ

/-- The wEdges call args. -/
def sr2lakat4EdArgs (m : ℕ) : List Expr :=
  (List.range 15).map v ++ [v 16, v (18 + m + 15)] ++ (List.range m).map (fun i => v (17 + i)) ++
    [v (17 + m)]




set_option hygiene false in
local macro "a4side" : tactic => `(tactic| (simp (disch := (set_option lincert false in omega)) [Expr.Gives, Expr.Safe, Expr.val, Op.eval,
  Function.update_of_ne, abs_le, -abs_mul, Limits.Addr, sr2lake4RelArgs,
  h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB] <;> omega))

set_option hygiene false in
local macro "a4set " z:term:max " using " hs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| refine Ends.setValThen $z ?_ (by simp (disch := (set_option lincert false in omega)) [Expr.Gives, Expr.Safe, Expr.val, Op.eval,
    Function.update_of_ne, abs_le, -abs_mul, Limits.Addr, sr2lake4RelArgs,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB, $hs,*] <;> omega)
    (by light_time [sr2lkrwPolyE_cost, List.map_append, List.sum_append, sr2lake8_es_cost, sr2lakat4EdArgs]))

theorem sr2lakat4_mul2_gives {lim : Limits} {loc μm : ℕ → ℤ} {i j : ℕ} {a b : ℕ}
    (hi : loc i = a) (hj : loc j = b) (hW : ((a * b : ℕ) : ℤ) ≤ lim.word) :
    (v i *' v j).Gives lim ⟨loc, μm⟩ ((a * b : ℕ) : ℤ) := by
  simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, hi, hj, true_and]
  push_cast at hW ⊢
  refine ⟨?_, rfl⟩
  rw [abs_of_nonneg (by positivity)]; exact hW

theorem sr2lakat4_ntb_gives {lim : Limits} {loc μm : ℕ → ℤ} {i7 i8 i9 i10 : ℕ} {a b p q : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (l10 : loc i10 = a) (l9 : loc i9 = b)
    (l8 : loc i8 = p) (l7 : loc i7 = q) (hW : ((a * b * a * b * p * q : ℕ) : ℤ) ≤ lim.word) :
    (v i10 *' v i9 *' v i10 *' v i9 *' v i8 *' v i7).Gives lim ⟨loc, μm⟩
      ((a * b * a * b * p * q : ℕ) : ℤ) := by
  have n1 : a * b ≤ a * b * a * b * p * q := by
    calc a * b ≤ a * b * a := Nat.le_mul_of_pos_right _ ha
      _ ≤ a * b * a * b := Nat.le_mul_of_pos_right _ hb
      _ ≤ a * b * a * b * p := Nat.le_mul_of_pos_right _ hp
      _ ≤ _ := Nat.le_mul_of_pos_right _ hq
  have n2 : a * b * a ≤ a * b * a * b * p * q := le_trans (Nat.le_mul_of_pos_right _ hb)
    (le_trans (Nat.le_mul_of_pos_right _ hp) (Nat.le_mul_of_pos_right _ hq))
  have n3 : a * b * a * b ≤ a * b * a * b * p * q :=
    le_trans (Nat.le_mul_of_pos_right _ hp) (Nat.le_mul_of_pos_right _ hq)
  have n4 : a * b * a * b * p ≤ a * b * a * b * p * q := Nat.le_mul_of_pos_right _ hq
  have z1 : ((a * b : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast n1) hW
  have z2 : ((a * b * a : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast n2) hW
  have z3 : ((a * b * a * b : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast n3) hW
  have z4 : ((a * b * a * b * p : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast n4) hW
  simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, l10, l9, l8, l7, true_and]
  push_cast at z1 z2 z3 z4 hW ⊢
  have p1 : (0 : ℤ) ≤ (a : ℤ) * b := by positivity
  have p2 : (0 : ℤ) ≤ (a : ℤ) * b * a := by positivity
  have p3 : (0 : ℤ) ≤ (a : ℤ) * b * a * b := by positivity
  have p4 : (0 : ℤ) ≤ (a : ℤ) * b * a * b * p := by positivity
  have p5 : (0 : ℤ) ≤ (a : ℤ) * b * a * b * p * q := by positivity
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, rfl⟩ <;> rw [abs_le] <;> constructor <;> linarith

theorem sr2lakat4_cr15 : (List.map (Expr.cost ∘ v) (List.range 15)).sum = 15 := by
  simp [List.range_succ, Expr.cost]

theorem sr2lakat4_crm (m : ℕ) :
    (List.map (Expr.cost ∘ fun i => v (17 + i)) (List.range m)).sum = m := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [Expr.cost]

theorem sr2lakat4_addr_lt {REL n WT c k : ℕ} (hc : c < n) (hk : k < WT) :
    REL + c * WT + k < REL + n * WT := by
  have : c * WT + k < n * WT := by
    calc c * WT + k < c * WT + WT := by omega
      _ = (c + 1) * WT := by ring
      _ ≤ n * WT := Nat.mul_le_mul_right _ hc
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


set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Finset

/-- A sum over indices of a list equals the sum over the mapped list. -/
theorem sr2lakat10_sum_getD {α : Type*} (l : List α) (d : α) (g : α → ℕ) :
    ∑ τ ∈ range l.length, g (l.getD τ d) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]; ring

/-- The complement of the crossing target bits: `|CmF| + |CrF| = FT`. -/
theorem sr2lakat10_cmF {lay : Sr2lakLay} (φ : Sr2lakDig lay) (τ : Sr2lagTb) :
    (sr2lagCmF φ τ).length + (sr2lagCrF φ τ).length = lay.FT := by
  unfold sr2lagCmF sr2lagCrF
  have h := List.length_eq_length_filter_add (l := List.range lay.FT)
    (f := fun k => decide (k ∈ (List.range lay.FT).filter fun k =>
      sr2lagIsSrcF (lay := lay) (sr2lagSrcF φ τ ((sr2lagPos lay true false).getD k (0, 0, 0)))))
  rw [List.length_range] at h
  have e1 : ((List.range lay.FT).filter fun k => decide (k ∈ (List.range lay.FT).filter fun k =>
      sr2lagIsSrcF (lay := lay) (sr2lagSrcF φ τ ((sr2lagPos lay true false).getD k (0, 0, 0))))) =
      (List.range lay.FT).filter fun k =>
      sr2lagIsSrcF (lay := lay) (sr2lagSrcF φ τ ((sr2lagPos lay true false).getD k (0, 0, 0))) := by
    apply List.filter_congr
    intro k hk
    simp [List.mem_filter, hk]
  have e2 : ((List.range lay.FT).filter fun k => (decide (k ∉ (List.range lay.FT).filter fun k =>
      sr2lagIsSrcF (lay := lay) (sr2lagSrcF φ τ ((sr2lagPos lay true false).getD k (0, 0, 0)))))) =
      (List.range lay.FT).filter fun k => !decide (k ∈ (List.range lay.FT).filter fun k =>
      sr2lagIsSrcF (lay := lay) (sr2lagSrcF φ τ ((sr2lagPos lay true false).getD k (0, 0, 0)))) := by
    apply List.filter_congr; intro k _; simp
  rw [e2]
  rw [e1] at h
  omega

theorem sr2lakat10_cmO {lay : Sr2lakLay} (φ : Sr2lakDig lay) (τ : Sr2lagTb) :
    (sr2lagCmO φ τ).length + (sr2lagCrO φ τ).length = lay.OT := by
  unfold sr2lagCmO sr2lagCrO
  have h := List.length_eq_length_filter_add (l := List.range lay.OT)
    (f := fun k => decide (k ∈ (List.range lay.OT).filter fun k =>
      sr2lagIsSrcO (lay := lay) (sr2lagSrcO φ τ ((sr2lagPos lay false false).getD k (0, 0, 0)))))
  rw [List.length_range] at h
  have e1 : ((List.range lay.OT).filter fun k => decide (k ∈ (List.range lay.OT).filter fun k =>
      sr2lagIsSrcO (lay := lay) (sr2lagSrcO φ τ ((sr2lagPos lay false false).getD k (0, 0, 0))))) =
      (List.range lay.OT).filter fun k =>
      sr2lagIsSrcO (lay := lay) (sr2lagSrcO φ τ ((sr2lagPos lay false false).getD k (0, 0, 0))) := by
    apply List.filter_congr
    intro k hk
    simp [List.mem_filter, hk]
  have e2 : ((List.range lay.OT).filter fun k => (decide (k ∉ (List.range lay.OT).filter fun k =>
      sr2lagIsSrcO (lay := lay) (sr2lagSrcO φ τ ((sr2lagPos lay false false).getD k (0, 0, 0)))))) =
      (List.range lay.OT).filter fun k => !decide (k ∈ (List.range lay.OT).filter fun k =>
      sr2lagIsSrcO (lay := lay) (sr2lagSrcO φ τ ((sr2lagPos lay false false).getD k (0, 0, 0)))) := by
    apply List.filter_congr; intro k _; simp
  rw [e2]
  rw [e1] at h
  omega

/-- `|CmF| + |CmO| + σ = FT + OT`. -/
theorem sr2lakat10_cm {lay : Sr2lakLay} (φ : Sr2lakDig lay) (τ : Sr2lagTb) :
    (sr2lagCmF φ τ).length + (sr2lagCmO φ τ).length + sr2lagSig φ τ = lay.FT + lay.OT := by
  have h1 := sr2lakat10_cmF φ τ
  have h2 := sr2lakat10_cmO φ τ
  unfold sr2lagSig
  omega

/-- **Row identity**: `2^σ · cR = 2^UT · NOvT · 2^{FT+OT}` (constant in the base tuple). -/
theorem sr2lakat10_cR_sig {lay : Sr2lakLay} (φ : Sr2lakDig lay) (τ : Sr2lagTb) (numR : ℕ) :
    2 ^ sr2lagSig φ τ * (2 ^ lay.UT * sr2lagNOvT lay numR *
      2 ^ ((sr2lagCmF φ τ).length + (sr2lagCmO φ τ).length)) =
    2 ^ lay.UT * sr2lagNOvT lay numR * 2 ^ (lay.FT + lay.OT) := by
  rw [← sr2lakat10_cm φ τ, pow_add, pow_add]; ring

/-- **Column identity**: `2^σ · cJ = (numJ/nP+1) · 2^US · NOvS · 2^{FS+OS}`. -/
theorem sr2lakat10_cJ_sig {lay : Sr2lakLay} (φ : Sr2lakDig lay) (τ : Sr2lagTb) (numJ nP : ℕ) :
    2 ^ sr2lagSig φ τ * ((numJ / nP + 1) * (2 ^ lay.US * sr2lagNOvS lay nP) *
      2 ^ ((sr2lagNcF φ τ).length + (sr2lagNcO φ τ).length)) =
    (numJ / nP + 1) * (2 ^ lay.US * sr2lagNOvS lay nP) * 2 ^ (lay.FS + lay.OS) := by
  rw [← sr2lakzi_nc φ τ, pow_add, pow_add]; ring

theorem sr2lakat10_sum_flatMap {α : Type*} (l : List ℕ) (G : ℕ → List α) (f : α → ℕ) :
    ((l.flatMap G).map f).sum = (l.map fun c => ((G c).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem sr2lakat10_sum_range_list (M : ℕ) (F : ℕ → ℕ) :
    ((List.range M).map F).sum = ∑ c ∈ range M, F c :=
  by intros; rfl

/-- **Sum over the tuple list = weighted sum over base codes** (inequality form):
`Σ_{τ < nT} h (tbAt τ) ≤ Σ_{c < NTb} 2^{σ(c)} h(tbOf c)`. -/
theorem sr2lakat10_sum_tups {lay : Sr2lakLay} (φ : Sr2lakDig lay) (h : Sr2lagTb → ℕ) :
    ∑ τ ∈ range (sr2lagTups φ).length, h (sr2lagTbAt φ τ) ≤
      ∑ c ∈ range (sr2lagNTb lay), 2 ^ sr2lagSig φ (sr2lagTbOf lay c) * h (sr2lagTbOf lay c) := by
  have e : ∀ τ, h (sr2lagTbAt φ τ) =
      (fun p : ℕ × ℕ => h (sr2lagTbOf lay p.1)) ((sr2lagTups φ).getD τ (0, 0)) := fun τ => rfl
  simp only [e]
  rw [sr2lakat10_sum_getD (sr2lagTups φ) (0, 0) (fun p : ℕ × ℕ => h (sr2lagTbOf lay p.1))]
  unfold sr2lagTups
  rw [sr2lakat10_sum_flatMap, sr2lakat10_sum_range_list]
  refine Finset.sum_le_sum fun c _ => ?_
  split_ifs
  · simp [Function.comp_def, List.map_const', List.sum_replicate]
  · simp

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
# AT10b: small-eta name count (`sr2lakat10_cJ`): `cJ * 2^s <= N^(B - y - G + sigma/4 + 16 q + 9 eta)`.
Copy of `sr2lakzn_cJ` with the budget `16 q + 9 eta` instead of `kEta * eta` and the `2^s` kept (so no
`r >= 0` side condition). Prefix `sr2lakat10`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Names

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

set_option maxHeartbeats 4000000 in
include hk hL in
/-- **Name count times `2^s`**: `cJ * 2^s ≤ N^{B − y − G + σ/4 + (16 q + 9 η)}` (`q = η/δ`; small-eta variant of `sr2lakzn_cJ`). -/
theorem sr2lakat10_cJ (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)
    (hN1 : 1 ≤ Nat.log2 N) (hℓ : 8 * sr2lakznC L n ≤ (Nat.log2 N : ℝ) * sr2LSlack)
    (hdom : S.dom (es.map (srExchRate N)))
    (φ : Sr2lakDig (sr2lakLay L n η N es)) (τ : Sr2lagTb) {s : ℕ} (hs : s ≤ sr2lagSig φ τ)
    {numJ nP SLOTS : ℕ} (hJ : numJ ≤ nP * SLOTS)
    (hS : SLOTS ≤ srExpSizeExact N (S.w (es.map (srExchRate N)) -
      (S.st (es.map (srExchRate N))).G + η))
    (hP : nP ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      S.w (es.map (srExchRate N)) + η)) :
    ((((numJ / nP + 1) * (2 ^ (sr2lakLay L n η N es).US * sr2lagNOvS (sr2lakLay L n η N es) nP) *
        2 ^ ((sr2lagNcF φ τ).length + (sr2lagNcO φ τ).length) * 2 ^ s : ℕ)) : ℝ) ≤
      (N : ℝ) ^ (((S.st (es.map (srExchRate N))).B -
        L.mix (es.map (srExchRate N)) (fun j => (L.pop j 0).y) -
        (S.st (es.map (srExchRate N))).G + sr2LSlack / 4 + (16 * (η / sr2lnksDel L) + 9 * η) : ℚ) : ℝ) := by
  obtain ⟨parent, tt, htt, hinv⟩ := hset _ hdom
  have hFb := hF _ hdom
  have hFd : sr2fsF (S.st (es.map (srExchRate N))) = (S.st (es.map (srExchRate N))).R +
      (S.st (es.map (srExchRate N))).A + (S.st (es.map (srExchRate N))).B := rfl
  have i1 := hinv.dk; have i2 := hinv.w_lt; have i3 := hinv.A_gt; have i4 := hinv.B_gt
  have i5 := hinv.G_nonneg; have i6 := hinv.G_lt; have i7 := hinv.k_pos; have i8 := hinv.d_pos
  have i9 := hinv.RG
  have hσ := sr2LSlack_pos
  have hσ1 : sr2LSlack ≤ 1 := by sr2_slack
  obtain ⟨hq0, hq1⟩ := sr2lakrk_q hk hL hη hηm
  have hKη := sr2lakrk_Kη hk hL n hη.le
  have hRs : (0 : ℚ) ≤ ∑ j, |(L.blk j).s.R| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKq : 16 * (η / sr2lnksDel L) + 9 * η ≤ 16 * (η / sr2lnksDel L) + 9 * η := le_rfl
  obtain ⟨hXr, hSr, hYr⟩ := sr2lakzn_real hk hL n hbig hη hηm hdom
  have hbw : (0 : ℝ) < sr2lakBw L n := by
    rcases Nat.eq_zero_or_pos (sr2lakBw L n) with h | h
    · rw [h] at hbig; simp at hbig; linarith
    · exact_mod_cast h
  have hbigR : (8 : ℝ) ≤ sr2lakBw L n * ((sr2LSlack : ℚ) : ℝ) := by exact_mod_cast hbig
  set ℓ := Nat.log2 N with hℓd
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hN1
  have hLr : sr2lnksLr L η N = ((ℓ : ℝ) + 1) * (1 + ((η / sr2lnksDel L : ℚ) : ℝ)) := by
    show ((((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) : ℚ) : ℝ) = _
    push_cast; ring
  have hLr0 : 0 ≤ sr2lnksLr L η N := by
    rw [hLr]; have : (0 : ℝ) ≤ ((η / sr2lnksDel L : ℚ) : ℝ) := by exact_mod_cast hq0
    positivity
  -- Σ ns ≤ Lr σ / 8 + nb
  have hSn : (sr2lakznS L n η N es : ℝ) ≤ sr2lnksLr L η N * ((sr2LSlack : ℚ) : ℝ) / 8 + L.nb := by
    have h8 : 8 * sr2lnksLr L η N ≤ sr2lnksLr L η N * ((sr2LSlack : ℚ) : ℝ) * sr2lakBw L n := by
      nlinarith
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc hbw
    nlinarith
  -- exponents of the pool sizes
  have h0S : (0 : ℚ) ≤ S.w (es.map (srExchRate N)) - (S.st (es.map (srExchRate N))).G + η := by
    linarith
  have h0P : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) + η := by
    linarith
  have hES := srDyadicExpExact_le_mul ℓ h0S
  have hEP := srDyadicExpExact_le_mul ℓ h0P
  set ES := srDyadicExpExact ℓ (S.w (es.map (srExchRate N)) - (S.st (es.map (srExchRate N))).G + η)
  set EP := srDyadicExpExact ℓ ((S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) + η)
  have hnat := sr2lakzn_cJ_nat hk hL n η N es hbig φ τ hs hJ (ES := ES) (EP := EP) hS hP
  set X := sr2lakznX L n η N es
  set Y := sr2lakznY L n η N es
  set Sn := sr2lakznS L n η N es
  set M := max (EP + Sn) Y with hM
  set cJ := (numJ / nP + 1) * (2 ^ (sr2lakLay L n η N es).US * sr2lagNOvS (sr2lakLay L n η N es) nP) *
    2 ^ ((sr2lagNcF φ τ).length + (sr2lagNcO φ τ).length) with hcJ
  -- the real exponent bound
  have hCb : (0 : ℝ) ≤ sr2lakBw L n * ((∑ j, ((L.blk j).s.B - (L.blk j).w) : ℚ) : ℝ) := by
    refine mul_nonneg hbw.le ?_
    have : (0 : ℚ) ≤ ∑ j, ((L.blk j).s.B - (L.blk j).w) := Finset.sum_nonneg fun j _ => by
      have := sr2lakzn_blk hk hL n hbig j
      linarith [this.2.2.2.2.1, this.2.2.2.2.2]
    exact_mod_cast this
  have hC : 8 * (5 + (L.nb : ℝ) + sr2lakBw L n * ((∑ j, ((L.blk j).s.B - (L.blk j).w) : ℚ) : ℝ)) ≤
      (ℓ : ℝ) * ((sr2LSlack : ℚ) : ℝ) := hℓ
  have hBw0 : (0 : ℝ) ≤ (((S.st (es.map (srExchRate N))).B : ℚ) : ℝ) -
      ((S.w (es.map (srExchRate N)) : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) := by linarith
    exact_mod_cast this
  have hBw3 : (((S.st (es.map (srExchRate N))).B : ℚ) : ℝ) -
      ((S.w (es.map (srExchRate N)) : ℚ) : ℝ) ≤ 3 := by
    have : (S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) ≤ 3 := by linarith
    exact_mod_cast this
  have hKqR : 16 * ((η / sr2lnksDel L : ℚ) : ℝ) + 9 * (η : ℝ) ≤ (((16 * (η / sr2lnksDel L) + 9 * η) : ℚ) : ℝ) := by
    exact_mod_cast hKq
  have hYr' := hYr
  push_cast at hES hEP hYr'
  obtain ⟨hc1, hc2⟩ := sr2lakzn_arith (ℓ := (ℓ : ℝ)) (y := ((L.mix (es.map (srExchRate N))
      (fun j => (L.pop j 0).y) : ℚ) : ℝ)) (G := (((S.st (es.map (srExchRate N))).G : ℚ) : ℝ))
    hℓR (by exact_mod_cast hq0) (by exact_mod_cast hq1) (by exact_mod_cast hσ)
    (by exact_mod_cast hσ1) (by exact_mod_cast hη.le) hKqR hBw0 hBw3 hLr hES hEP hSn
    (by push_cast; exact hYr') hXr hC (Nat.cast_nonneg _) hCb
  set r0 : ℝ := (ℓ : ℝ) * ((((S.st (es.map (srExchRate N))).B : ℚ) : ℝ) -
      ((L.mix (es.map (srExchRate N)) (fun j => (L.pop j 0).y) : ℚ) : ℝ) -
      (((S.st (es.map (srExchRate N))).G : ℚ) : ℝ) + ((sr2LSlack : ℚ) : ℝ) / 4 +
      (((16 * (η / sr2lnksDel L) + 9 * η) : ℚ) : ℝ)) with hr0
  have hreal : ((2 + ES + M : ℕ) : ℝ) ≤ r0 + X := by
    rcases le_total (EP + Sn) Y with h | h
    · rw [hM, max_eq_right h]; push_cast; linarith
    · rw [hM, max_eq_left h]; push_cast; linarith
  -- integer conclusion
  have hcJ0 : 0 < cJ := by rw [hcJ]; unfold sr2lagNOvS; positivity
  have h1 : (((cJ * 2 ^ s : ℕ)) : ℝ) * (2 : ℝ) ^ X ≤ (2 : ℝ) ^ (((2 + ES + M : ℕ)) : ℝ) := by
    rw [Real.rpow_natCast]
    have := hnat
    exact_mod_cast (by calc cJ * 2 ^ s * 2 ^ X ≤ 2 ^ (2 + ES + M) := hnat)
  have h2 : (2 : ℝ) ^ (((2 + ES + M : ℕ)) : ℝ) ≤ (2 : ℝ) ^ (r0 + X) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hreal
  have h3 : (2 : ℝ) ^ (r0 + X) = (2 : ℝ) ^ r0 * (2 : ℝ) ^ X := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
  have hX0 : (0 : ℝ) < (2 : ℝ) ^ X := by positivity
  have h4 : (((cJ * 2 ^ s : ℕ)) : ℝ) ≤ (2 : ℝ) ^ r0 := by
    have := h1.trans (h2.trans h3.le)
    exact le_of_mul_le_mul_right this hX0
  have hone : (1 : ℝ) ≤ (((cJ * 2 ^ s : ℕ)) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hr00 : 0 ≤ r0 := by
    by_contra hc
    push Not at hc
    have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hc
    linarith
  set r1 : ℚ := (S.st (es.map (srExchRate N))).B -
        L.mix (es.map (srExchRate N)) (fun j => (L.pop j 0).y) -
        (S.st (es.map (srExchRate N))).G + sr2LSlack / 4 + (16 * (η / sr2lnksDel L) + 9 * η) with hr1
  have hr0e : r0 = (ℓ : ℝ) * (r1 : ℝ) + 0 - (0:ℝ) := by
    rw [hr0, hr1]; push_cast; ring
  have hr10 : (0 : ℝ) ≤ (r1 : ℝ) := by
    have : 0 ≤ (ℓ : ℝ) * (r1 : ℝ) := by rw [hr0e] at hr00; linarith
    exact nonneg_of_mul_nonneg_right this (by linarith)
  have h5 : (2 : ℝ) ^ r0 = ((2 : ℝ) ^ (ℓ : ℝ)) ^ (r1 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num), hr0e]; ring_nf
  have h6 : (2 : ℝ) ^ (ℓ : ℝ) ≤ N := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.log2_self_le (by rintro rfl; exact absurd hN1 (by decide))
  refine h4.trans ?_
  rw [h5]
  exact Real.rpow_le_rpow (by positivity) h6 hr10

end Names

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
# AT10c: node facts and the label/row real bounds (prefix `sr2lakat10`)

* `sr2lakat10_node`: `mix y + k + d <= B` and `mix t <= R + G - 2/3` (block-level mixing, as `sr2lakzh_node`).
* `sr2lakat10_q`: `q = eta/delta <= sigma/8`.
* `sr2lakat10_NTb`: `NTb <= CS*CK * N^(mix y + mix t + k + 2q)`.
* `sr2lakat10_RowR`: `RowR <= CR * N^(R - mix t + eta + q * sum|R_j|)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch.Modular.SharedRows

open Finset

section Node

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (n : ℕ)

include hk hL in
theorem sr2lakat10_blk (hbw : 0 < sr2lakBw L n) (j : Fin L.nb) :
    (L.pop j 0).y + sr2stBlockK (L.blk j) + (L.blk j).d ≤ (L.blk j).s.B ∧
      (L.pop j 0).t ≤ (L.blk j).s.R + (L.blk j).s.G - 2 / 3 := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  obtain ⟨hy, ht⟩ := sr2lakrk_pop hk hL j hr (p := 0) (by norm_num)
  have hK : sr2stBlockK (L.blk j) = a.k := by unfold sr2stBlockK; rw [hr]
  have hcr : sr2stCrossCap (L.blk j) =
      (sr2LEvalF a pw.1).source + (sr2LEvalO a pw.1 pw.2).source := by
    unfold sr2stCrossCap; rw [hr]
  have hc0 := (sr2lakzv_tgt_nonneg hk hL n hbw j).2
  have h1 := hA.state.dk; have h2 := hA.binFit; have h4 := hA.state.RG
  have hσ := sr2LSlack_pos
  rw [hcr] at hc0
  rw [hK, hy, ht]
  constructor <;> linarith

include hk hL in
theorem sr2lakat10_node (hbw : 0 < sr2lakBw L n) {xs : List ℚ} (hxs : S.dom xs) :
    L.mix xs (fun j => (L.pop j 0).y) + L.k xs + S.d xs ≤ (S.st xs).B ∧
      L.mix xs (fun j => (L.pop j 0).t) ≤ (S.st xs).R + (S.st xs).G - 2 / 3 := by
  have hlam := hL.lam_nonneg xs hxs
  have hsum := hL.lam_sum xs hxs
  have hst := hL.st xs hxs
  have hd := hL.d xs hxs
  have hR : (S.st xs).R = L.mix xs (fun j => (L.blk j).s.R) := by rw [hst]; rfl
  have hB : (S.st xs).B = L.mix xs (fun j => (L.blk j).s.B) := by rw [hst]; rfl
  have hG : (S.st xs).G = L.mix xs (fun j => (L.blk j).s.G) := by rw [hst]; rfl
  constructor
  · have h := sr2lakzh_mix_le hlam (fun j => (sr2lakat10_blk hk hL n hbw j).1)
    simp only [sr2lakzh_mix_add] at h
    unfold Sr2LaySpec.k
    rw [hB]
    linarith
  · have h := sr2lakzh_mix_le hlam (fun j => (sr2lakat10_blk hk hL n hbw j).2)
    have e : L.mix xs (fun j => (L.blk j).s.R + (L.blk j).s.G - 2 / 3) =
        L.mix xs (fun j => (L.blk j).s.R) + L.mix xs (fun j => (L.blk j).s.G) - 2 / 3 := by
      have h23 : ∑ j, L.lam xs j * (2 / 3 : ℚ) = 2 / 3 := by rw [← Finset.sum_mul, hsum]; ring
      unfold Sr2LaySpec.mix
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, h23]
    rw [e] at h
    rw [hR, hG]; exact h

include hk hL in
theorem sr2lakat10_q {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) :
    η / sr2lnksDel L ≤ sr2LSlack / 8 ∧ η ≤ sr2LSlack / 8 := by
  have hδ := sr2laksg_del_pos hk hL
  have hδe : sr2lakeDel L = sr2lnksDel L := by unfold sr2lakeDel; simp only [hδ, ↓reduceIte]
  have hRs := sr2lakeRs_nonneg L
  have hσ := sr2LSlack_pos
  have hle := sr2lnksDel_le_slack L
  have hE : η ≤ sr2LSlack / 8 * sr2lnksDel L := by
    calc η ≤ sr2lakEmax L := hηm
      _ = sr2LSlack * sr2lnksDel L / (8 * (1 + sr2lakeRs L)) := by unfold sr2lakEmax; rw [hδe]
      _ ≤ sr2LSlack / 8 * sr2lnksDel L := by
        rw [div_le_iff₀ (by positivity)]
        have : 0 ≤ sr2LSlack * sr2lnksDel L * sr2lakeRs L := by positivity
        nlinarith
  refine ⟨(div_le_iff₀ hδ).2 hE, ?_⟩
  have h1 : sr2LSlack / 8 * sr2lnksDel L ≤ sr2LSlack / 8 * 1 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : sr2LSlack ≤ 1 := by sr2_slack
    linarith
  linarith

end Node

section Real

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (n : ℕ)

/-- Constant of `sr2lakat10_NTb`. -/
noncomputable def sr2lakat10CN (L : Sr2LaySpec) (n : ℕ) : ℝ := sr2lakzhCS L n * sr2lakzhCK L n

/-- Constant of `sr2lakat10_RowR` (same as in `sr2lakec_ntbwt`). -/
noncomputable def sr2lakat10CR (L : Sr2LaySpec) (n : ℕ) : ℝ :=
  1 + (2 : ℝ) ^ ((2 * ∑ j, |(L.blk j).s.R| : ℚ) : ℝ) *
      (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, ((L.blk j).s.R - (L.pop j 0).t) : ℚ) : ℝ))

include hk hL in
theorem sr2lakat10_NTb (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    ((sr2lagNTb (sr2lakLay L n η N es) : ℕ) : ℝ) ≤ sr2lakat10CN L n * (N : ℝ) ^
      ((L.mix (es.map (srExchRate N)) (fun j => (L.pop j 0).y) +
        L.mix (es.map (srExchRate N)) (fun j => (L.pop j 0).t) + L.k (es.map (srExchRate N)) +
        2 * (η / sr2lnksDel L) : ℚ) : ℝ) := by
  set lay := sr2lakLay L n η N es with hlay
  set xs := es.map (srExchRate N) with hxs
  have hg : ∀ j, 0 ≤ sr2stBlockK (L.blk j) ∧ sr2stBlockK (L.blk j) ≤ 1 := fun j => by
    obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
    have := sr2lakrk_rates01 hk hL j hr
    unfold sr2stBlockK; rw [hr]; exact ⟨this.2.2.2.1, this.2.2.2.2⟩
  have hKEY := (sr2lakrk_key_exp hk hL n hbig η N es).trans
    (sr2lakrk_pow hk hL n hη hηm hN hdom _ (fun j => (hg j).1) (fun j => (hg j).2) 0)
  rw [sr2lakzh_pow0] at hKEY
  have hST := sr2lakrk_ST hk hL n hbig hη hηm hN hdom (p := 0) (by norm_num) 0
  rw [sr2lakzh_pow0] at hST
  have e1 : ((lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ : ℕ) : ℝ) ≤
      sr2lakzhCK L n * (N : ℝ) ^ (((L.k xs + η / sr2lnksDel L : ℚ)) : ℝ) := by
    unfold sr2lakzhCK; unfold Sr2LaySpec.k; exact hKEY
  have e2 : ((lay.labS * lay.labT : ℕ) : ℝ) ≤ sr2lakzhCS L n * (N : ℝ) ^
      (((L.mix xs (fun j => (L.pop j 0).y) + L.mix xs (fun j => (L.pop j 0).t) +
        η / sr2lnksDel L : ℚ)) : ℝ) := hST
  have hE : sr2lagNTb lay = (lay.labS * lay.labT) * (lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ) := by
    unfold sr2lagNTb; ring
  have hCK0 : 0 ≤ sr2lakzhCK L n := by unfold sr2lakzhCK; positivity
  have hCS0 : 0 ≤ sr2lakzhCS L n := by unfold sr2lakzhCS; positivity
  rw [hE, Nat.cast_mul]
  have hp := mul_le_mul e2 e1 (Nat.cast_nonneg _) (by positivity)
  rw [sr2lakzh_mul hN] at hp
  refine hp.trans (le_of_eq ?_)
  unfold sr2lakat10CN
  congr 2
  push_cast; ring_nf

include hk hL in
theorem sr2lakat10_RowR (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {numR : ℕ}
    (hR : numR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η)) :
    ((2 ^ (sr2lakLay L n η N es).UT * sr2lagNOvT (sr2lakLay L n η N es) numR *
        2 ^ ((sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT) : ℕ) : ℝ) ≤
      sr2lakat10CR L n * (N : ℝ) ^ (((S.st (es.map (srExchRate N))).R -
        L.mix (es.map (srExchRate N)) (fun j => (L.pop j 0).t) +
        (η + η / sr2lnksDel L * ∑ j, |(L.blk j).s.R|) : ℚ) : ℝ) := by
  have h := sr2lakrk_CR hk hL n hbig hη hηm hN hdom hR (p := 0) (by norm_num) 0
  rw [sr2lakzh_pow0] at h
  exact h

end Real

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
# AT10d: the tuple-core counts (I1)-(I4) at one good digit vector (prefix `sr2lakat10`)

See `sr2lakat10_main`. All bounds are `<= sr2lcPow (sr2lakat10C L n) 0 N (F - d + kEta * eta)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **Exponent arithmetic** (pure rationals). -/
theorem sr2lakat10_arith {y t kk dd R A B G X w σ η q P K : ℚ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 1000) (hq0 : 0 ≤ q) (hq : q ≤ σ / 8) (hη0 : 0 ≤ η) (hη : η ≤ σ / 8)
    (hP : 0 ≤ P) (hK : 16 * q + P + 9 * η ≤ K)
    (hdk : σ ≤ w - dd - kk) (hw : σ ≤ 1 / 3 - w) (hA : σ ≤ A - 3 / 4) (hB : σ ≤ B - 3 / 4)
    (hG0 : 0 ≤ G) (hGw : G < w) (hX0 : 0 ≤ X) (hXw : X ≤ w) (hk : σ ≤ kk) (hd : σ ≤ dd)
    (n1 : y + kk + dd ≤ B) (n2 : t ≤ R + G - 2 / 3) (hy : 0 ≤ y) (ht : 0 ≤ t)  :
    let eSR := (y + t + kk + 2 * q) + (R - t + (η + P))
    let eNT := y + t + kk + 2 * q
    let r1 := B - y - G + σ / 4 + (16 * q + 9 * η)
    let E := R + A + B - dd + K
    eSR ≤ E ∧ eNT + r1 ≤ E ∧ eSR + r1 ≤ E ∧ A - X + η + (eNT + r1) ≤ E ∧ A + η + eSR ≤ E := by
  intro eSR eNT r1 E
  simp only [eSR, eNT, r1, E]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

section Main

variable {S : Sr2NodeSpec} {L : Sr2LaySpec}

/-- The final constant. -/
noncomputable def sr2lakat10C (L : Sr2LaySpec) (n : ℕ) : ℝ := 2 * sr2lakat10CN L n * sr2lakat10CR L n

/-- **The bound** `sr2lcPow C 0 N (F - d + kEta eta)`. -/
noncomputable def sr2lakat10P (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℝ :=
  sr2lcPow (sr2lakat10C L n) 0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
    sr2lakKη L n * η)

/-- **The counts of the tuple core** for a tuple system with `nT` tuples of sizes `cR, cJ`. -/
def Sr2lakat10Cnt (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)
    (numI capA nT : ℕ) (cR cJ : ℕ → ℕ) : Prop :=
  (nT : ℝ) ≤ sr2lakat10P S L n η N es ∧
  ((∑ τ ∈ range nT, cR τ : ℕ) : ℝ) ≤ sr2lakat10P S L n η N es ∧
  ((∑ τ ∈ range nT, cJ τ : ℕ) : ℝ) ≤ sr2lakat10P S L n η N es ∧
  ((∑ τ ∈ range nT, cR τ * cJ τ : ℕ) : ℝ) ≤ sr2lakat10P S L n η N es ∧
  ((numI * ∑ τ ∈ range nT, (cJ τ + 1) : ℕ) : ℝ) ≤ sr2lakat10P S L n η N es ∧
  ((capA * ∑ τ ∈ range nT, cR τ : ℕ) : ℝ) ≤ sr2lakat10P S L n η N es

/-- **Assembly** from the real-valued size bounds (abstract exponents). -/
theorem sr2lakat10_cnt_of {CN CR : ℝ} (hCN : 0 ≤ CN) (hCR : 1 ≤ CR) {N : ℕ} (hN : 1 ≤ N)
    {eSR eNJ r1 aI aA E : ℚ} {nT numI capA : ℕ} {cR cJ : ℕ → ℕ}
    (hSR : ((∑ τ ∈ range nT, cR τ : ℕ) : ℝ) ≤ (CN * CR) * (N : ℝ) ^ ((eSR : ℚ) : ℝ))
    (hSJ : ((∑ τ ∈ range nT, cJ τ : ℕ) : ℝ) ≤ CN * (N : ℝ) ^ ((eNJ : ℚ) : ℝ))
    (hJb : ∀ τ ∈ range nT, (cJ τ : ℝ) ≤ (N : ℝ) ^ ((r1 : ℚ) : ℝ)) (hcJ1 : ∀ τ ∈ range nT, 1 ≤ cJ τ)
    (hI : (numI : ℝ) ≤ (N : ℝ) ^ ((aI : ℚ) : ℝ)) (hA : (capA : ℝ) ≤ (N : ℝ) ^ ((aA : ℚ) : ℝ))
    (e1 : eSR ≤ E) (e2 : eNJ ≤ E) (e3 : eSR + r1 ≤ E) (e4 : aI + eNJ ≤ E) (e5 : aA + eSR ≤ E) :
    ((nT : ℝ) ≤ 2 * CN * CR * (N : ℝ) ^ ((E : ℚ) : ℝ)) ∧
    ((∑ τ ∈ range nT, cR τ : ℕ) : ℝ) ≤ 2 * CN * CR * (N : ℝ) ^ ((E : ℚ) : ℝ) ∧
    ((∑ τ ∈ range nT, cJ τ : ℕ) : ℝ) ≤ 2 * CN * CR * (N : ℝ) ^ ((E : ℚ) : ℝ) ∧
    ((∑ τ ∈ range nT, cR τ * cJ τ : ℕ) : ℝ) ≤ 2 * CN * CR * (N : ℝ) ^ ((E : ℚ) : ℝ) ∧
    ((numI * ∑ τ ∈ range nT, (cJ τ + 1) : ℕ) : ℝ) ≤ 2 * CN * CR * (N : ℝ) ^ ((E : ℚ) : ℝ) ∧
    ((capA * ∑ τ ∈ range nT, cR τ : ℕ) : ℝ) ≤ 2 * CN * CR * (N : ℝ) ^ ((E : ℚ) : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have mono : ∀ a b : ℚ, a ≤ b → (N : ℝ) ^ ((a : ℚ) : ℝ) ≤ (N : ℝ) ^ ((b : ℚ) : ℝ) := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast h)
  have hpos : ∀ a : ℚ, 0 < (N : ℝ) ^ ((a : ℚ) : ℝ) := fun a => Real.rpow_pos_of_pos hN0 _
  have hCNR : CN ≤ CN * CR := by nlinarith
  have hC0 : 0 ≤ CN * CR := by nlinarith
  have hSRn : 0 ≤ ((∑ τ ∈ range nT, cR τ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hSR' : ((∑ τ ∈ range nT, cR τ : ℕ) : ℝ) ≤ 2 * CN * CR * (N : ℝ) ^ ((E : ℚ) : ℝ) := by
    refine hSR.trans ?_
    have := mul_le_mul_of_nonneg_left (mono _ _ e1) hC0
    nlinarith [hpos E]
  have hSJ' : ((∑ τ ∈ range nT, cJ τ : ℕ) : ℝ) ≤ 2 * CN * CR * (N : ℝ) ^ ((E : ℚ) : ℝ) := by
    refine hSJ.trans ?_
    have := mul_le_mul_of_nonneg_left (mono _ _ e2) hCN
    nlinarith [hpos E]
  have hnT : (nT : ℝ) ≤ ((∑ τ ∈ range nT, cJ τ : ℕ) : ℝ) := by
    have : nT ≤ ∑ τ ∈ range nT, cJ τ := by
      calc nT = ∑ τ ∈ range nT, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum hcJ1
    exact_mod_cast this
  refine ⟨hnT.trans hSJ', hSR', hSJ', ?_, ?_, ?_⟩
  · -- I1
    have h1 : ((∑ τ ∈ range nT, cR τ * cJ τ : ℕ) : ℝ) ≤
        ((∑ τ ∈ range nT, cR τ : ℕ) : ℝ) * (N : ℝ) ^ ((r1 : ℚ) : ℝ) := by
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun τ hτ => ?_
      exact mul_le_mul_of_nonneg_left (hJb τ hτ) (Nat.cast_nonneg _)
    refine h1.trans ?_
    have h2 := mul_le_mul hSR (le_refl ((N : ℝ) ^ ((r1 : ℚ) : ℝ))) (hpos r1).le (by positivity)
    refine h2.trans ?_
    rw [mul_assoc, ← Real.rpow_add hN0]
    have := mul_le_mul_of_nonneg_left (mono _ _ e3) hC0
    push_cast at this ⊢
    nlinarith [hpos E]
  · -- I2
    have hsum : ((∑ τ ∈ range nT, (cJ τ + 1) : ℕ) : ℝ) ≤ 2 * ((∑ τ ∈ range nT, cJ τ : ℕ) : ℝ) := by
      have : ∑ τ ∈ range nT, (cJ τ + 1) ≤ 2 * ∑ τ ∈ range nT, cJ τ := by
        rw [Finset.sum_add_distrib]
        have : ∑ τ ∈ range nT, 1 ≤ ∑ τ ∈ range nT, cJ τ := Finset.sum_le_sum hcJ1
        simp only [Finset.sum_const, card_range, smul_eq_mul, mul_one] at this ⊢
        omega
      exact_mod_cast this
    rw [Nat.cast_mul]
    have h1 : (numI : ℝ) * ((∑ τ ∈ range nT, (cJ τ + 1) : ℕ) : ℝ) ≤
        (N : ℝ) ^ ((aI : ℚ) : ℝ) * (2 * (CN * (N : ℝ) ^ ((eNJ : ℚ) : ℝ))) :=
      mul_le_mul hI (hsum.trans (by linarith [hSJ])) (Nat.cast_nonneg _) (hpos aI).le
    refine h1.trans ?_
    have e : (N : ℝ) ^ ((aI : ℚ) : ℝ) * (2 * (CN * (N : ℝ) ^ ((eNJ : ℚ) : ℝ))) =
        2 * CN * (N : ℝ) ^ (((aI + eNJ : ℚ)) : ℝ) := by
      rw [Rat.cast_add, Real.rpow_add hN0]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (mono _ _ e4) (by positivity : (0 : ℝ) ≤ 2 * CN)
    have h3 : 2 * CN ≤ 2 * CN * CR := by nlinarith
    nlinarith [hpos E, hpos (aI + eNJ)]
  · rw [Nat.cast_mul]
    have h1 : (capA : ℝ) * ((∑ τ ∈ range nT, cR τ : ℕ) : ℝ) ≤
        (N : ℝ) ^ ((aA : ℚ) : ℝ) * ((CN * CR) * (N : ℝ) ^ ((eSR : ℚ) : ℝ)) :=
      mul_le_mul hA hSR hSRn (hpos aA).le
    refine h1.trans ?_
    have e : (N : ℝ) ^ ((aA : ℚ) : ℝ) * ((CN * CR) * (N : ℝ) ^ ((eSR : ℚ) : ℝ)) =
        (CN * CR) * (N : ℝ) ^ (((aA + eSR : ℚ)) : ℝ) := by
      rw [Rat.cast_add, Real.rpow_add hN0]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (mono _ _ e5) hC0
    nlinarith [hpos E, hpos (aA + eSR)]

variable (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (n : ℕ)

include hk hL in
/-- **(I1)-(I4) for the affine labelling at one digit vector.** Hypotheses as in `sr2lakzn_cJ`
(`hset hF hbig hη hηm hN1 hℓ hdom`, pool facts `hJ hS hP`) plus the `Sr2lcPre.size` facts `hR hI hA`.
Conclusion: `nT`, `Σ cR`, `Σ cJ`, `Σ cR cJ`, `numI Σ (cJ+1)`, `capA Σ cR` are all
`≤ sr2lcPow (sr2lakat10C L n) 0 N (F - d + kEta eta)`. -/
theorem sr2lakat10_main (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)
    {N : ℕ} (hN1 : 1 ≤ Nat.log2 N) (hℓ : 8 * sr2lakznC L n ≤ (Nat.log2 N : ℝ) * sr2LSlack)
    {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    {numR numI numJ nP capA SLOTS : ℕ}
    (hR : numR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η))
    (hI : numI ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A - (S.st (es.map (srExchRate N))).X + η))
    (hA : capA ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η))
    (hJ : numJ ≤ nP * SLOTS)
    (hS : SLOTS ≤ srExpSizeExact N (S.w (es.map (srExchRate N)) -
      (S.st (es.map (srExchRate N))).G + η))
    (hP : nP ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      S.w (es.map (srExchRate N)) + η))
    {π : Fin numJ → Fin nP} (v₀ : Fin numR) (j₀ : Fin numJ)
    (φ : Sr2lakDig (sr2lakLay L n η N es)) :
    Sr2lakat10Cnt S L n η N es numI capA (sr2lagLab φ π v₀ j₀).nT (sr2lagLab φ π v₀ j₀).cR
      (sr2lagLab φ π v₀ j₀).cJ := by
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact absurd hN1 (by decide)
    · exact h
  set xs := es.map (srExchRate N) with hxs
  have hσ := sr2LSlack_pos
  have hbw : 0 < sr2lakBw L n := by
    rcases Nat.eq_zero_or_pos (sr2lakBw L n) with h | h
    · rw [h] at hbig; simp at hbig; linarith
    · exact h
  have hδ := sr2laksg_del_pos hk hL
  obtain ⟨hq0, -⟩ := sr2lakrk_q hk hL hη hηm
  obtain ⟨hq8, hη8⟩ := sr2lakat10_q hk hL hη hηm
  obtain ⟨n1, n2⟩ := sr2lakat10_node hk hL n hbw hdom
  obtain ⟨hyt, hmt, hmy⟩ := sr2lakec_yt hk hL xs hdom
  have hKη := sr2lakrk_Kη hk hL n hη.le
  have hRs : (0 : ℚ) ≤ ∑ j, |(L.blk j).s.R| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨parent, tt, htt, hinv⟩ := hset _ hdom
  have hFd : sr2fsF (S.st xs) = (S.st xs).R + (S.st xs).A + (S.st xs).B := rfl
  set q := η / sr2lnksDel L with hq
  -- the label/row bounds
  have hNTb := sr2lakat10_NTb hk hL n hbig hη hηm hN hdom
  have hRow := sr2lakat10_RowR hk hL n hbig hη hηm hN hdom hR
  have hNTb0 : 0 ≤ ((sr2lagNTb (sr2lakLay L n η N es) : ℕ) : ℝ) := Nat.cast_nonneg _
  -- sum of cR
  have hSRn : ∑ τ ∈ range (sr2lagTups φ).length, (sr2lagLab φ π v₀ j₀).cR τ ≤
      sr2lagNTb (sr2lakLay L n η N es) * (2 ^ (sr2lakLay L n η N es).UT * sr2lagNOvT (sr2lakLay L n η N es) numR * 2 ^ ((sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT)) := by
    have h := sr2lakat10_sum_tups φ (fun b => 2 ^ (sr2lakLay L n η N es).UT * sr2lagNOvT (sr2lakLay L n η N es) numR *
      2 ^ ((sr2lagCmF φ b).length + (sr2lagCmO φ b).length))
    refine h.trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl (fun c _ => sr2lakat10_cR_sig φ (sr2lagTbOf (sr2lakLay L n η N es) c) numR)]
    simp
  have hSR : ((∑ τ ∈ range (sr2lagLab φ π v₀ j₀).nT, (sr2lagLab φ π v₀ j₀).cR τ : ℕ) : ℝ) ≤
      (sr2lakat10CN L n * sr2lakat10CR L n) * (N : ℝ) ^ ((((L.mix xs (fun j => (L.pop j 0).y) +
        L.mix xs (fun j => (L.pop j 0).t) + L.k xs + 2 * q) +
        ((S.st xs).R - L.mix xs (fun j => (L.pop j 0).t) +
          (η + q * ∑ j, |(L.blk j).s.R|)) : ℚ)) : ℝ) := by
    have h1 : ((∑ τ ∈ range (sr2lagLab φ π v₀ j₀).nT, (sr2lagLab φ π v₀ j₀).cR τ : ℕ) : ℝ) ≤
        ((sr2lagNTb (sr2lakLay L n η N es) : ℕ) : ℝ) * ((2 ^ (sr2lakLay L n η N es).UT * sr2lagNOvT (sr2lakLay L n η N es) numR * 2 ^ ((sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT) : ℕ) : ℝ) := by
      exact_mod_cast hSRn
    refine h1.trans ?_
    have hCN0 : 0 ≤ sr2lakat10CN L n := by unfold sr2lakat10CN sr2lakzhCS sr2lakzhCK; positivity
    have h2 := mul_le_mul hNTb hRow (Nat.cast_nonneg _) (mul_nonneg hCN0 (by positivity))
    refine h2.trans (le_of_eq ?_)
    have := sr2lakzh_mul hN (sr2lakat10CN L n) (sr2lakat10CR L n)
      (L.mix xs (fun j => (L.pop j 0).y) + L.mix xs (fun j => (L.pop j 0).t) + L.k xs + 2 * q)
      ((S.st xs).R - L.mix xs (fun j => (L.pop j 0).t) + (η + q * ∑ j, |(L.blk j).s.R|))
    rw [this]
  -- the name counts
  have hJbb : ∀ b : Sr2lagTb, ((((numJ / nP + 1) * (2 ^ (sr2lakLay L n η N es).US *
        sr2lagNOvS (sr2lakLay L n η N es) nP) *
        2 ^ ((sr2lagNcF φ b).length + (sr2lagNcO φ b).length) * 2 ^ sr2lagSig φ b : ℕ)) : ℝ) ≤
      (N : ℝ) ^ ((((S.st xs).B - L.mix xs (fun j => (L.pop j 0).y) - (S.st xs).G +
        sr2LSlack / 4 + (16 * q + 9 * η) : ℚ)) : ℝ) :=
    fun b => sr2lakat10_cJ hk hL n η N es hset hF hbig hη hηm hN1 hℓ hdom φ b le_rfl hJ hS hP
  have hSJn : ∑ τ ∈ range (sr2lagTups φ).length, (sr2lagLab φ π v₀ j₀).cJ τ ≤
      ∑ c ∈ range (sr2lagNTb (sr2lakLay L n η N es)), 2 ^ sr2lagSig φ (sr2lagTbOf (sr2lakLay L n η N es) c) *
        ((numJ / nP + 1) * (2 ^ (sr2lakLay L n η N es).US * sr2lagNOvS (sr2lakLay L n η N es) nP) *
        2 ^ ((sr2lagNcF φ (sr2lagTbOf (sr2lakLay L n η N es) c)).length +
          (sr2lagNcO φ (sr2lagTbOf (sr2lakLay L n η N es) c)).length)) :=
    sr2lakat10_sum_tups φ (fun b => (numJ / nP + 1) * (2 ^ (sr2lakLay L n η N es).US *
      sr2lagNOvS (sr2lakLay L n η N es) nP) * 2 ^ ((sr2lagNcF φ b).length + (sr2lagNcO φ b).length))
  have hSJ : ((∑ τ ∈ range (sr2lagLab φ π v₀ j₀).nT, (sr2lagLab φ π v₀ j₀).cJ τ : ℕ) : ℝ) ≤
      sr2lakat10CN L n * (N : ℝ) ^ ((((L.mix xs (fun j => (L.pop j 0).y) +
        L.mix xs (fun j => (L.pop j 0).t) + L.k xs + 2 * q) +
        ((S.st xs).B - L.mix xs (fun j => (L.pop j 0).y) - (S.st xs).G +
        sr2LSlack / 4 + (16 * q + 9 * η)) : ℚ)) : ℝ) := by
    have h1 : ((∑ τ ∈ range (sr2lagLab φ π v₀ j₀).nT, (sr2lagLab φ π v₀ j₀).cJ τ : ℕ) : ℝ) ≤
        ((sr2lagNTb (sr2lakLay L n η N es) : ℕ) : ℝ) * (N : ℝ) ^ ((((S.st xs).B -
          L.mix xs (fun j => (L.pop j 0).y) - (S.st xs).G + sr2LSlack / 4 + (16 * q + 9 * η) : ℚ)) : ℝ) := by
      have h2 : ((∑ τ ∈ range (sr2lagLab φ π v₀ j₀).nT, (sr2lagLab φ π v₀ j₀).cJ τ : ℕ) : ℝ) ≤
          ∑ c ∈ range (sr2lagNTb (sr2lakLay L n η N es)),
            ((2 ^ sr2lagSig φ (sr2lagTbOf (sr2lakLay L n η N es) c) *
        ((numJ / nP + 1) * (2 ^ (sr2lakLay L n η N es).US * sr2lagNOvS (sr2lakLay L n η N es) nP) *
        2 ^ ((sr2lagNcF φ (sr2lagTbOf (sr2lakLay L n η N es) c)).length +
          (sr2lagNcO φ (sr2lagTbOf (sr2lakLay L n η N es) c)).length)) : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hSJn
      refine h2.trans ?_
      have h3 : ∀ c ∈ range (sr2lagNTb (sr2lakLay L n η N es)),
          ((2 ^ sr2lagSig φ (sr2lagTbOf (sr2lakLay L n η N es) c) *
        ((numJ / nP + 1) * (2 ^ (sr2lakLay L n η N es).US * sr2lagNOvS (sr2lakLay L n η N es) nP) *
        2 ^ ((sr2lagNcF φ (sr2lagTbOf (sr2lakLay L n η N es) c)).length +
          (sr2lagNcO φ (sr2lagTbOf (sr2lakLay L n η N es) c)).length)) : ℕ) : ℝ) ≤
          (N : ℝ) ^ ((((S.st xs).B - L.mix xs (fun j => (L.pop j 0).y) - (S.st xs).G +
            sr2LSlack / 4 + (16 * q + 9 * η) : ℚ)) : ℝ) := fun c _ => by
        have := hJbb (sr2lagTbOf (sr2lakLay L n η N es) c)
        rw [Nat.mul_comm]; exact this
      refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
      simp
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_right hNTb (Real.rpow_nonneg (Nat.cast_nonneg N) ((((S.st xs).B -
          L.mix xs (fun j => (L.pop j 0).y) - (S.st xs).G + sr2LSlack / 4 + (16 * q + 9 * η) : ℚ)) : ℝ))
    refine h2.trans (le_of_eq ?_)
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [mul_assoc, ← Real.rpow_add hN0, ← Rat.cast_add]
  have hJb : ∀ τ ∈ range (sr2lagLab φ π v₀ j₀).nT, ((sr2lagLab φ π v₀ j₀).cJ τ : ℝ) ≤
      (N : ℝ) ^ ((((S.st xs).B - L.mix xs (fun j => (L.pop j 0).y) - (S.st xs).G +
        sr2LSlack / 4 + (16 * q + 9 * η) : ℚ)) : ℝ) := fun τ _ => by
    refine le_trans ?_ (hJbb (sr2lagTbAt φ τ))
    have : (sr2lagLab φ π v₀ j₀).cJ τ ≤ (sr2lagLab φ π v₀ j₀).cJ τ * 2 ^ sr2lagSig φ (sr2lagTbAt φ τ) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    exact_mod_cast this
  have hcJ1 : ∀ τ ∈ range (sr2lagLab φ π v₀ j₀).nT, 1 ≤ (sr2lagLab φ π v₀ j₀).cJ τ := fun τ _ => by
    show 1 ≤ (numJ / nP + 1) * (2 ^ (sr2lakLay L n η N es).US * sr2lagNOvS (sr2lakLay L n η N es) nP) *
      2 ^ ((sr2lagNcF φ (sr2lagTbAt φ τ)).length + (sr2lagNcO φ (sr2lagTbAt φ τ)).length)
    unfold sr2lagNOvS
    have : 0 < (numJ / nP + 1) * (2 ^ (sr2lakLay L n η N es).US * (nP / (sr2lakLay L n η N es).srcW + 1)) *
      2 ^ ((sr2lagNcF φ (sr2lagTbAt φ τ)).length + (sr2lagNcO φ (sr2lagTbAt φ τ)).length) := by positivity
    omega
  -- numI, capA
  have hX0 := hinv.X_nonneg
  have hXw := hinv.X_le
  have hw3 := hinv.w_lt
  have hA3 := hinv.A_gt
  have hσ1 : sr2LSlack ≤ 1 / 1000 := by sr2_slack
  have hIr : (numI : ℝ) ≤ (N : ℝ) ^ ((((S.st xs).A - (S.st xs).X + η : ℚ)) : ℝ) :=
    (Nat.cast_le.2 hI).trans (srExpSizeExact_le_rpow hN (by linarith))
  have hAr : (capA : ℝ) ≤ (N : ℝ) ^ ((((S.st xs).A + η : ℚ)) : ℝ) :=
    (Nat.cast_le.2 hA).trans (srExpSizeExact_le_rpow hN (by linarith))
  have hqq : 16 * q + q * ∑ j, |(L.blk j).s.R| + 9 * η ≤ sr2lakKη L n * η := by
    have e : (16 + ∑ j, |(L.blk j).s.R|) * q = 16 * q + q * ∑ j, |(L.blk j).s.R| := by ring
    have := hKη
    linarith
  have har := sr2lakat10_arith (y := L.mix xs (fun j => (L.pop j 0).y)) (t := L.mix xs (fun j => (L.pop j 0).t))
    (kk := L.k xs) (dd := S.d xs) (R := (S.st xs).R) (A := (S.st xs).A) (B := (S.st xs).B)
    (G := (S.st xs).G) (X := (S.st xs).X) (w := S.w xs) (σ := sr2LSlack) (η := η) (q := q)
    (P := q * ∑ j, |(L.blk j).s.R|) (K := sr2lakKη L n * η)
    hσ hσ1 hq0 hq8 hη.le hη8 (mul_nonneg hq0 hRs) hqq hinv.dk hinv.w_lt hinv.A_gt hinv.B_gt
    hinv.G_nonneg hinv.G_lt hX0 hXw hinv.k_pos hinv.d_pos n1 n2 hmy hmt
  dsimp only at har
  obtain ⟨a1, a2, a3, a4, a5⟩ := har
  have hCN0 : 0 ≤ sr2lakat10CN L n := by unfold sr2lakat10CN sr2lakzhCS sr2lakzhCK; positivity
  have hCR1 : 1 ≤ sr2lakat10CR L n := by
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 * ∑ j, |(L.blk j).s.R| : ℚ) : ℝ) *
        (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, ((L.blk j).s.R - (L.pop j 0).t) : ℚ) : ℝ)) := by
      positivity
    unfold sr2lakat10CR
    linarith
  have key := sr2lakat10_cnt_of hCN0 hCR1 hN (E := sr2fsF (S.st xs) - S.d xs + sr2lakKη L n * η)
    hSR hSJ hJb hcJ1 hIr hAr
    (by rw [hFd]; linarith) (by rw [hFd]; linarith) (by rw [hFd]; linarith)
    (by rw [hFd]; linarith) (by rw [hFd]; linarith)
  unfold Sr2lakat10Cnt sr2lakat10P sr2lcPow sr2lakat10C
  simpa only [pow_zero, mul_one] using key

end Main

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
# AT12d: extraction of the edge/class table data from `Sr2lcEdgesAt`, and its congruence

Prefix `sr2lakat12`. `sr2lakat12_extract`: from `Sr2lcEdgesAt μ EDG CLS nb ..` with `μ EDG = nE`, `μ CLS = nC` get functions
`ed pop sg` reading the tables, and `nC = cls.length`, `nE = lst.length`.  `sr2lakat12_edges_congr`: `Sr2lcEdgesAt`
transfers to a memory agreeing on `[EDG, A)` (`CLS = EDG+1+5nE`, `CLS+1+(1+nb)|cls| <= A`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lakat12_extract {numR numI numJ w nP : ℕ} {μ1 : ℕ → ℤ} {EDG CLS nb nE nC : ℕ}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    {etup : Sr2lcEdge numR numJ nP → ℕ} {cls : List (ℕ × List ℕ)}
    (hE : Sr2lcEdgesAt μ1 EDG CLS nb inst π F etup cls) (hmE : μ1 EDG = (nE : ℤ))
    (hmC : μ1 CLS = (nC : ℤ)) :
    nC = cls.length ∧ ∃ (ed : ℕ → ℕ → ℕ) (pop : ℕ → ℕ) (sg : ℕ → ℕ → ℕ),
      (∀ q < nE, ∀ t < 5, μ1 (EDG + 1 + 5 * q + t) = (ed q t : ℤ)) ∧
      (∀ τ < nC, μ1 (CLS + 1 + (1 + nb) * τ) = (pop τ : ℤ)) ∧
      (∀ τ < nC, ∀ r < nb, μ1 (CLS + 1 + (1 + nb) * τ + 1 + r) = (sg τ r : ℤ)) := by
  obtain ⟨lst, -, -, hlen, hed, hCL, hcl⟩ := hE
  have hnE : nE = lst.length := by rw [hmE] at hlen; exact_mod_cast hlen
  have hnC : nC = cls.length := by rw [hmC] at hCL; exact_mod_cast hCL
  refine ⟨hnC, fun q t => if h : q < lst.length then
      (if t = 0 then (lst[q]).1.val else if t = 1 then (lst[q]).2.1.val else if t = 2 then
        (lst[q]).2.2.1.val else if t = 3 then (lst[q]).2.2.2.val else etup lst[q]) else 0,
    fun τ => if h : τ < cls.length then (cls[τ]).1 else 0,
    fun τ r => if h : τ < cls.length then (cls[τ]).2.getD r 0 else 0, ?_, ?_, ?_⟩
  · intro q hq t ht
    have hq' : q < lst.length := hnE ▸ hq
    obtain ⟨h0, h1, h2, h3, h4⟩ := hed q hq'
    beta_reduce
    simp only [hq', dite_true]
    interval_cases t
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4
  · intro τ hτ
    have hτ' : τ < cls.length := hnC ▸ hτ
    simp only [hτ', dite_true]
    exact (hcl τ hτ').1
  · intro τ hτ r hr
    have hτ' : τ < cls.length := hnC ▸ hτ
    obtain ⟨-, hl, hv⟩ := hcl τ hτ'
    simp only [hτ', dite_true]
    have hr' : r < (cls[τ]).2.length := by omega
    rw [hv r hr']
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr']

theorem sr2lakat12_edges_congr {numR numI numJ w nP : ℕ} {μa μb : ℕ → ℤ} {EDG CLS nb nE A : ℕ}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    {etup : Sr2lcEdge numR numJ nP → ℕ} {cls : List (ℕ × List ℕ)}
    (hE : Sr2lcEdgesAt μa EDG CLS nb inst π F etup cls) (hmE : μa EDG = (nE : ℤ))
    (hC : CLS = EDG + 1 + 5 * nE) (hA : CLS + 1 + (1 + nb) * cls.length ≤ A)
    (heq : ∀ a, EDG ≤ a → a < A → μb a = μa a) :
    Sr2lcEdgesAt μb EDG CLS nb inst π F etup cls := by
  obtain ⟨lst, hnd, hset, hlen, hed, hCL, hcl⟩ := hE
  have hnE : nE = lst.length := by rw [hmE] at hlen; exact_mod_cast hlen
  refine ⟨lst, hnd, hset, ?_, ?_, ?_, ?_⟩
  · rw [heq EDG le_rfl (by omega)]; exact hlen
  · intro q hq
    have hq' : q < nE := hnE ▸ hq
    obtain ⟨h0, h1, h2, h3, h4⟩ := hed q hq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [heq _ (by omega) (by omega)]; exact h0
    · rw [heq _ (by omega) (by omega)]; exact h1
    · rw [heq _ (by omega) (by omega)]; exact h2
    · rw [heq _ (by omega) (by omega)]; exact h3
    · rw [heq _ (by omega) (by omega)]; exact h4
  · rw [heq CLS (by omega) (by omega)]; exact hCL
  · intro τ hτ
    have hm : (1 + nb) * τ + (1 + nb) ≤ (1 + nb) * cls.length := by
      have := Nat.mul_le_mul_left (1 + nb) hτ; rw [Nat.mul_succ] at this; exact this
    obtain ⟨h0, h1, h2⟩ := hcl τ hτ
    refine ⟨?_, h1, ?_⟩
    · rw [heq _ (by omega) (by omega)]; exact h0
    · intro r hr
      rw [heq _ (by omega) (by omega)]; exact h2 r hr

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lakat30_cnt6 {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {N : ℕ} {es : List ℕ}
    {numI capA nT Cn : ℕ} {cR cJ : ℕ → ℕ}
    (h : Sr2lakat10Cnt S L n η N es numI capA nT cR cJ) (hC : ⌈sr2lakat10P S L n η N es⌉₊ ≤ Cn) :
    nT ≤ Cn ∧ ∑ τ ∈ range nT, cR τ ≤ Cn ∧ ∑ τ ∈ range nT, cJ τ ≤ Cn ∧ ∑ τ ∈ range nT, cR τ * cJ τ ≤ Cn ∧
    numI * ∑ τ ∈ range nT, (cJ τ + 1) ≤ Cn ∧ capA * ∑ τ ∈ range nT, cR τ ≤ Cn := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have key : ∀ x : ℕ, (x : ℝ) ≤ sr2lakat10P S L n η N es → x ≤ Cn := fun x hx =>
    (Nat.cast_le.1 (hx.trans (Nat.le_ceil _))).trans hC
  exact ⟨key _ h1, key _ h2, key _ h3, key _ h4, key _ h5, key _ h6⟩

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


set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lakat25_extract {numR numI numJ w nP : ℕ} {μ1 : ℕ → ℤ} {EDG CLS nb nE nC np K : ℕ}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    {etup : Sr2lcEdge numR numJ nP → ℕ} {cls : List (ℕ × List ℕ)}
    (hE : Sr2lcEdgesAt μ1 EDG CLS nb inst π F etup cls) (hmE : μ1 EDG = (nE : ℤ))
    (hmC : μ1 CLS = (nC : ℤ))
    (hetup : ∀ x ∈ sr2lcEdges inst π F, etup x < cls.length)
    (hpopb : ∀ c ∈ cls, c.1 < np) (hsigb : ∀ c ∈ cls, c.2.length = nb ∧ ∀ σ ∈ c.2, σ ≤ K) :
    nC = cls.length ∧ ∃ (ed : ℕ → ℕ → ℕ) (pop : ℕ → ℕ) (sg : ℕ → ℕ → ℕ),
      (∀ q < nE, ∀ t < 5, μ1 (EDG + 1 + 5 * q + t) = (ed q t : ℤ)) ∧
      (∀ τ < nC, μ1 (CLS + 1 + (1 + nb) * τ) = (pop τ : ℤ)) ∧
      (∀ τ < nC, ∀ r < nb, μ1 (CLS + 1 + (1 + nb) * τ + 1 + r) = (sg τ r : ℤ)) ∧
      (∀ q < nE, ed q 0 < numR ∧ ed q 1 < numJ ∧ ed q 2 < numR ∧ ed q 3 < nP ∧ ed q 4 < nC) ∧
      (∀ τ < nC, pop τ < np) ∧ (∀ τ < nC, ∀ r < nb, sg τ r ≤ K) := by
  have hE' := hE
  obtain ⟨lst, -, hset, hlen, hed, hCL, hcl⟩ := hE'
  have hnE : nE = lst.length := by rw [hmE] at hlen; exact_mod_cast hlen
  have hnC : nC = cls.length := by rw [hmC] at hCL; exact_mod_cast hCL
  obtain ⟨-, ed, pop, sg, h1, h2, h3⟩ := sr2lakat12_extract hE hmE hmC
  refine ⟨hnC, ed, pop, sg, h1, h2, h3, ?_, ?_, ?_⟩
  · intro q hq
    have hq' : q < lst.length := hnE ▸ hq
    have hmem : lst[q] ∈ sr2lcEdges inst π F := by
      rw [← hset]; exact List.mem_toFinset.2 (List.getElem_mem hq')
    have := hetup _ hmem
    have e0 : ∀ t, t < 5 → (μ1 (EDG + 1 + 5 * q + t) = (ed q t : ℤ)) := fun t ht => h1 q hq t ht
    obtain ⟨a0, a1, a2, a3, a4⟩ := hed q hq'
    have f0 := h1 q hq 0 (by norm_num)
    have f1 := h1 q hq 1 (by norm_num)
    have f2 := h1 q hq 2 (by norm_num)
    have f3 := h1 q hq 3 (by norm_num)
    have f4 := h1 q hq 4 (by norm_num)
    simp only [Nat.add_zero] at f0
    have g0 : ed q 0 = (lst[q]).1.val := by rw [a0] at f0; exact_mod_cast f0.symm
    have g1 : ed q 1 = (lst[q]).2.1.val := by rw [a1] at f1; exact_mod_cast f1.symm
    have g2 : ed q 2 = (lst[q]).2.2.1.val := by rw [a2] at f2; exact_mod_cast f2.symm
    have g3 : ed q 3 = (lst[q]).2.2.2.val := by rw [a3] at f3; exact_mod_cast f3.symm
    have g4 : ed q 4 = etup lst[q] := by rw [a4] at f4; exact_mod_cast f4.symm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [g0]; exact (lst[q]).1.isLt
    · rw [g1]; exact (lst[q]).2.1.isLt
    · rw [g2]; exact (lst[q]).2.2.1.isLt
    · rw [g3]; exact (lst[q]).2.2.2.isLt
    · rw [g4, hnC]; exact this
  · intro τ hτ
    have hτ' : τ < cls.length := hnC ▸ hτ
    obtain ⟨b0, -, -⟩ := hcl τ hτ'
    have f := h2 τ hτ
    rw [b0] at f
    have : pop τ = (cls[τ]).1 := by exact_mod_cast f.symm
    rw [this]; exact hpopb _ (List.getElem_mem hτ')
  · intro τ hτ r hr
    have hτ' : τ < cls.length := hnC ▸ hτ
    obtain ⟨-, hl, hv⟩ := hcl τ hτ'
    have hr' : r < (cls[τ]).2.length := by omega
    have f := h3 τ hτ r hr
    rw [hv r hr'] at f
    have : sg τ r = (cls[τ]).2[r] := by exact_mod_cast f.symm
    rw [this]; exact (hsigb _ (List.getElem_mem hτ')).2 _ (List.getElem_mem hr')

end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
set_option linter.unusedSimpArgs false
namespace APSPResearch.Modular.SharedRows
open Light
section
variable {lim : Limits} {P : Program} {d : ℕ}
end
set_option maxHeartbeats 8000000 in
theorem sr2so_pipe_rate_done : stub_pi% @sr2so_pipe_rate.stmt := by
  intro K kk hk hspec har hbd ε hε
  obtain ⟨N0, Pk, ik, steps, needk, Ck, Kk, hN01, hCk, ⟨sk, kq, hkb⟩, hkM, hkT⟩ := hk ε hε
  obtain ⟨Psp, is, Cs, Ks, needS, hSpoly, hSm⟩ := hspec
  obtain ⟨Pm, im, needm, Cm, hmpoly, hMm⟩ := sr2sp_merge_rate_done
  obtain ⟨Pb, ib, needb, Cb, hbpoly, hBm⟩ := sr2sp_back_rate_done
  obtain ⟨B1, hB1⟩ := sr2so_es_le hbd
  have hC1 := sr2sp_C1_ge kk
  have hc0 : (0 : ℝ) ≤ sr2spC1 kk + (Cm : ℝ) + 2 * (Cb : ℝ) + (8 * (kk : ℝ) + 2140) + 1 := by
    have : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ Cm := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ Cb := Nat.cast_nonneg _
    linarith
  have hCfin : (0 : ℝ) ≤ (sr2spC1 kk + (Cm : ℝ) + 2 * (Cb : ℝ) + (8 * (kk : ℝ) + 2140) + 1) +
      ((sr2spC1 kk + (Cm : ℝ) + 2 * (Cb : ℝ) + (8 * (kk : ℝ) + 2140) + 1) + 1) * Ck +
      (Cs : ℝ) * (((2 * (kk * B1 + 3) : ℕ) : ℝ)) ^ Ks := by
    have : 0 ≤ ((sr2spC1 kk + (Cm : ℝ) + 2 * (Cb : ℝ) + (8 * (kk : ℝ) + 2140) + 1) + 1) * Ck :=
      mul_nonneg (by linarith) hCk
    have : (0 : ℝ) ≤ (Cs : ℝ) * (((2 * (kk * B1 + 3) : ℕ) : ℝ)) ^ Ks := by positivity
    linarith
  refine ⟨N0, sr2spProg kk is im ib ik Psp Pm Pb Pk, 0, sr2spNeed needS needm needb sk kq B1,
    (sr2spC1 kk + (Cm : ℝ) + 2 * (Cb : ℝ) + (8 * (kk : ℝ) + 2140) + 1) +
      ((sr2spC1 kk + (Cm : ℝ) + 2 * (Cb : ℝ) + (8 * (kk : ℝ) + 2140) + 1) + 1) * Ck +
      (Cs : ℝ) * (((2 * (kk * B1 + 3) : ℕ) : ℝ)) ^ Ks, Kk + Ks, hN01, hCfin,
    sr2spNeed_poly hSpoly hmpoly hbpoly sk kq B1, ?_⟩
  intro R lim dp N es' numR numJ w nP c sw μ H TUP TEND OUT ESP W hN0 hdom hR0 hroom hat hH hH'
    hTO hOE hesp hEW hneed
  have hk' : es'.length = kk := by simpa using har _ hdom
  have hN1 : 1 ≤ N := le_trans hN01 hN0
  set X := TEND - TUP with hX
  obtain ⟨hB, hsw, hdep⟩ := sr2sp_need_ok hneed
  obtain ⟨pS, pR⟩ := sr2spn_parts needS needm needb sk kq B1 N (2 ^ w) X
  set Bv := sr2spnB needS needm needb sk kq B1 N (2 ^ w) X with hBv
  obtain ⟨hbig1, hbig2⟩ := sr2sp_big X w
  have hword : ∀ x : ℕ, x ≤ W + Bv → (x : ℤ) ≤ lim.word := fun x hx => sr2sp_need_word hB hsw hx
  have hsub : ∀ {r : Need} {W' d' : ℕ}, r.word ≤ Bv → W' + r.cells ≤ W + Bv →
      d' + r.depth ≤ dp + Bv + 3 → r.Ok lim W' d' := fun hw hc hd =>
    sr2sp_need_sub hB hsw hdep hw hc hd
  -- the spec words
  have hLgN : max 1 (Nat.log2 N) ≤ N := by
    rw [Nat.log2_eq_log_two]; exact max_le hN1 (Nat.log_le_self 2 N)
  have hes : ∀ e ∈ es', e ≤ B1 * (N + 1) := fun e he =>
    (hB1 N es' hdom e he).trans (Nat.mul_le_mul_left _ (by omega))
  have hspw := sr2sp_spec_word hSm hk' hdom (hsub (by omega) (by omega) (by omega) (d' := dp))
    (hword N (by omega)) (hword W (by omega)) (fun e he => hword e (by have := hes e he; omega))
  have hDA : ((sr2soDy N (K.st (es'.map (srExchRate N))).A : ℕ) : ℤ) ≤ lim.word := by
    have := hspw 1 (by simp [sr2stSpecExps]); simpa [sr2stSpecExps, sr2soDy] using this
  have hDB : ((sr2soDy N (K.st (es'.map (srExchRate N))).B : ℕ) : ℤ) ≤ lim.word := by
    have := hspw 2 (by simp [sr2stSpecExps]); simpa [sr2stSpecExps, sr2soDy] using this
  -- the reals
  set Lr : ℝ := Real.log (N : ℝ) + 1 with hLr
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hLr1 : 1 ≤ Lr := by have := Real.log_nonneg hN1r; linarith
  have hNε : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN1r hε.le
  have hpc1 := sr2sp_pc_ge K N es' c sw
  have hceil : ∀ T : ℕ, (T : ℝ) ≤ ((sr2spC1 kk + (Cm : ℝ) + 2 * (Cb : ℝ) + (8 * (kk : ℝ) + 2140) + 1) +
      ((sr2spC1 kk + (Cm : ℝ) + 2 * (Cb : ℝ) + (8 * (kk : ℝ) + 2140) + 1) + 1) * Ck +
      (Cs : ℝ) * (((2 * (kk * B1 + 3) : ℕ) : ℝ)) ^ Ks) * Lr ^ (Kk + Ks) * (N : ℝ) ^ ε *
        sr2soPipeCost K N es' c sw →
      T ≤ ⌈((sr2spC1 kk + (Cm : ℝ) + 2 * (Cb : ℝ) + (8 * (kk : ℝ) + 2140) + 1) +
      ((sr2spC1 kk + (Cm : ℝ) + 2 * (Cb : ℝ) + (8 * (kk : ℝ) + 2140) + 1) + 1) * Ck +
      (Cs : ℝ) * (((2 * (kk * B1 + 3) : ℕ) : ℝ)) ^ Ks) * Lr ^ (Kk + Ks) * (N : ℝ) ^ ε *
        sr2soPipeCost K N es' c sw⌉₊ := fun T h => Nat.cast_le.mp (h.trans (Nat.le_ceil _))
  refine Meets.of_body (sr2sp_prog_get0 R) ?_
  by_cases hcJ0 : c.cJ = 0
  · refine (sr2sp_top_early (K := K) (es' := es') hat hH hH' hcJ0 (by omega) hsw).mono
      (hceil _ ?_) (fun _ h => h)
    have h100 : (100 : ℝ) ≤ (sr2spC1 kk + (Cm : ℝ) + 2 * (Cb : ℝ) + (8 * (kk : ℝ) + 2140) + 1) +
        ((sr2spC1 kk + (Cm : ℝ) + 2 * (Cb : ℝ) + (8 * (kk : ℝ) + 2140) + 1) + 1) * Ck +
        (Cs : ℝ) * (((2 * (kk * B1 + 3) : ℕ) : ℝ)) ^ Ks := by
      have : 0 ≤ ((sr2spC1 kk + (Cm : ℝ) + 2 * (Cb : ℝ) + (8 * (kk : ℝ) + 2140) + 1) + 1) * Ck :=
        mul_nonneg (by linarith) hCk
      have : (0 : ℝ) ≤ (Cs : ℝ) * (((2 * (kk * B1 + 3) : ℕ) : ℝ)) ^ Ks := by positivity
      have : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ Cm := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ Cb := Nat.cast_nonneg _
      linarith
    exact le_trans (by norm_num) (sr2sp_hundred h100 (one_le_pow₀ hLr1 (n := Kk + Ks)) hNε hpc1)
  have hcJ : 1 ≤ c.cJ := by omega
  obtain ⟨csr0, -⟩ := sr2sp_tup_region hat hH hH'
  have hcI := sr2sp_cI_pos csr0
  have hpow2 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hEW' : ESP + kk ≤ W := by rw [← hk']; exact hEW
  have hd0 : dp < lim.depth := by omega
  have hsp0 : W + 2 * w + 4 * X + 5 * X * X * X + (needm [2 ^ w, X]).cells + 20 ≤ lim.space := by
    omega
  have hpw0 : 2 ^ (w + 1) * (2 * X + 2) ^ 4 ≤ W + Bv := by omega
  have hTop := sr2sp_top_ends (P := sr2spProg kk is im ib ik Psp Pm Pb Pk ++ R) (d := dp)
    (K := K) (kk := kk) (iS := is + sr2spOff Psp Pm Pb Pk 0) (iM := im + sr2spOff Psp Pm Pb Pk 1)
    (iB := ib + sr2spOff Psp Pm Pb Pk 2) (Km := (needm [2 ^ w, X]).cells)
    (Tsp := Cs * (Nat.log2 N + es'.sum + 2) ^ Ks)
    (Tm := Cm * ((w + 1) * (sr2spEtot c + sr2spLtot c + c.cR * (c.cI + c.cJ + 1) + c.cI * c.cJ +
      c.cR + c.cI + c.cJ + 1)))
    (Tb := ⌈sr2spBbat K N es' c sw kk Ck Kk ε⌉₊)
    (Tk := Cb * ((w + 1) * reducedSolCount c.ti (sr2soOrd_le K N es' w) +
      reducedSolCount c.ti (sr2soOrd_le K N es' w) + sr2spEtot c + sr2spLtot c +
      c.cR * (sr2spN2 c.cI c.cJ sw + 1) + 1))
    (N := N) (w := w) (H := H) (TUP := TUP) (TEND := TEND) (OUT := OUT) (ESP := ESP) (W := W)
    (sw := sw) (es' := es') (c := c) (μ := μ)
    (sr2sp_prog_get1 R) hat hH hH' hTO hOE hesp hk' hEW' hd0 hsw (hword 64 (by omega))
    hsp0 (hword _ hpw0) hDA hDB ?_ ?_ ?_ ?_
  rotate_left
  · -- the spec
    exact sr2sp_link_meets 0 (by norm_num)
      (hSm [] lim (dp + 1) N es' W μ hk' hdom (hsub (by omega) (by omega) (by omega))) R
  · -- the merge
    intro μ' KB hin hpow hKB1 hKB2
    exact sr2sp_link_meets 1 (by norm_num)
      (hMm [] lim (dp + 1) numR numJ w nP c μ' H TUP TEND (W + 7) KB (sr2soOrd K N es' w)
        (sr2soOrd_le K N es' w) sw hin (by omega) hpow (by omega) hcI (by omega)
        (by rw [← hX]; exact hsub (by omega) (by omega) (by omega))) R
  · -- the batcher
    exact sr2sp_bat (R := R) (is := is) (im := im) (ib := ib) (Psp := Psp) (Pm := Pm) (Pb := Pb)
      hkM hkb hkT hCk hN0 hN1 hdom hR0 hroom hk' hat hH hH' hcJ (by rw [← hX]; omega) hsw (by rw [← hX]; omega)
  · -- the back
    intro μ0 KB KEND μ3 sols hin hag hkid hnd hiff hseg hpow h1 h2 h3 h4 h5
    have hlen : sols.length ≤ reducedSolCount c.ti (sr2soOrd_le K N es' w) := by
      have h := sr2sp_kidSols_le c.ti (sr2soOrd_le K N es' w) sw
      have e : sols.toFinset = srListSols (sr2spInst c.ti (sr2soOrd_le K N es' w) sw) := by
        ext s; simp [hiff]
      rw [← List.toFinset_card_of_nodup hnd, e]; exact h
    have hP2 : sr2spPow2 KEND X = KEND + 1 + 5 * X * X * X := rfl
    have hw' := sr2soOrd_le K N es' w
    have hb := hBm [] lim (dp + 1) numR numJ w nP c μ0 μ3 H TUP TEND KB KEND (KEND + 1)
      (sr2spPow2 KEND X) OUT (sr2spPow2 KEND X + sr2soOrd K N es' w + 1) (sr2soOrd K N es' w)
      (sr2soOrd_le K N es' w) sw sols hin hag hkid hnd hiff hseg hpow hTO (by rw [← hX]; omega) h3
      (by omega) h5 le_rfl (by rw [← hX]; exact hsub (by omega) (by rw [hP2]; omega) (by omega))
    refine (sr2sp_link_meets 2 (by norm_num) hb R).mono
      (Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left (w + 1) hlen; omega))
      (fun _ _ h => h)
  -- the time
  refine hTop.mono (hceil _ ?_) (fun _ h => h)
  -- the pieces
  have hPg := sr2sp_P_ge K N es' c sw
  have hQg := sr2sp_Q_ge K N es' c sw
  have hZ := sr2sp_Z_nonneg K N es' c sw
  have hNd := sr2sp_Nd_nonneg K N es'
  have hNw := sr2sp_Nw_nonneg K N es'
  have hred := sr2sp_red_nonneg K N es' c
  obtain ⟨th1, th2, th3, th4⟩ := sr2sp_th_ge K N es' c sw
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hw1 : ((w + 1 : ℕ) : ℝ) = (w : ℝ) + 1 := by push_cast; ring
  -- the spec time
  set Lg := max 1 (Nat.log2 N) with hLg
  have hLg1 : 1 ≤ Lg := le_max_left _ _
  have hsum : es'.sum ≤ kk * (B1 * Lg) := by
    have := sr2so_sum_le (l := es') (c := B1 * Lg) (hB1 N es' hdom)
    rwa [hk'] at this
  have hbase : Nat.log2 N + es'.sum + 2 ≤ (kk * B1 + 3) * Lg := by
    have e : (kk * B1 + 3) * Lg = kk * (B1 * Lg) + 3 * Lg := by ring
    have : Nat.log2 N ≤ Lg := le_max_right _ _
    omega
  have hLgr : ((Lg : ℕ) : ℝ) ≤ 2 * Lr := sr2so_log2_le hN1
  have hbr : ((Nat.log2 N + es'.sum + 2 : ℕ) : ℝ) ≤ ((2 * (kk * B1 + 3) : ℕ) : ℝ) * Lr := by
    have h1 : ((Nat.log2 N + es'.sum + 2 : ℕ) : ℝ) ≤ ((kk * B1 + 3 : ℕ) : ℝ) * (Lg : ℝ) := by
      exact_mod_cast hbase
    have h2 : ((kk * B1 + 3 : ℕ) : ℝ) * (Lg : ℝ) ≤ ((kk * B1 + 3 : ℕ) : ℝ) * (2 * Lr) :=
      mul_le_mul_of_nonneg_left hLgr (Nat.cast_nonneg _)
    refine (h1.trans h2).trans (le_of_eq ?_)
    push_cast; ring
  have hsp : ((Cs * (Nat.log2 N + es'.sum + 2) ^ Ks : ℕ) : ℝ) ≤
      (Cs : ℝ) * (((2 * (kk * B1 + 3) : ℕ) : ℝ) * Lr) ^ Ks := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hbr Ks)
      (Nat.cast_nonneg _)
  -- the merge time
  have hm : ((Cm * ((w + 1) * (sr2spEtot c + sr2spLtot c + c.cR * (c.cI + c.cJ + 1) +
      c.cI * c.cJ + c.cR + c.cI + c.cJ + 1)) : ℕ) : ℝ) ≤
      (Cm : ℝ) * (((w : ℝ) + 1) * sr2spTh K N es' c sw) := by
    rw [Nat.cast_mul, Nat.cast_mul, hw1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left th2 (by positivity))
      (Nat.cast_nonneg _)
  -- the batcher time
  have hb : ((⌈sr2spBbat K N es' c sw kk Ck Kk ε⌉₊ : ℕ) : ℝ) ≤
      sr2spBbat K N es' c sw kk Ck Kk ε + 1 :=
    (Nat.ceil_lt_add_one (sr2sp_Bbat_nonneg K es' c sw kk Kk ε hN1 hCk)).le
  -- the back time
  have hkb' : ((Cb * ((w + 1) * reducedSolCount c.ti (sr2soOrd_le K N es' w) +
      reducedSolCount c.ti (sr2soOrd_le K N es' w) + sr2spEtot c + sr2spLtot c +
      c.cR * (sr2spN2 c.cI c.cJ sw + 1) + 1) : ℕ) : ℝ) ≤
      2 * (Cb : ℝ) * (((w : ℝ) + 1) * sr2spRed K N es' c +
        ((w : ℝ) + 1) * sr2spTh K N es' c sw) := by
    have e : (w + 1) * reducedSolCount c.ti (sr2soOrd_le K N es' w) +
        reducedSolCount c.ti (sr2soOrd_le K N es' w) + sr2spEtot c + sr2spLtot c +
        c.cR * (sr2spN2 c.cI c.cJ sw + 1) + 1 =
        (w + 1) * reducedSolCount c.ti (sr2soOrd_le K N es' w) +
        reducedSolCount c.ti (sr2soOrd_le K N es' w) +
        (sr2spEtot c + sr2spLtot c + c.cR * (sr2spN2 c.cI c.cJ sw + 1) + 1) := by ring
    rw [e, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul, hw1]
    have hr : (sr2spRed K N es' c) = (reducedSolCount c.ti (sr2soOrd_le K N es' w) : ℝ) := rfl
    rw [← hr]
    have h1 : sr2spRed K N es' c ≤ ((w : ℝ) + 1) * sr2spRed K N es' c := by nlinarith
    have h2 : sr2spTh K N es' c sw ≤ ((w : ℝ) + 1) * sr2spTh K N es' c sw := by nlinarith
    have hC : (0 : ℝ) ≤ Cb := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left (show ((w : ℝ) + 1) * sr2spRed K N es' c +
        sr2spRed K N es' c + ((sr2spEtot c + sr2spLtot c + c.cR * (sr2spN2 c.cI c.cJ sw + 1) + 1
          : ℕ) : ℝ) ≤ 2 * (((w : ℝ) + 1) * sr2spRed K N es' c +
            ((w : ℝ) + 1) * sr2spTh K N es' c sw) by linarith) hC
    linarith
  -- the rest
  have ho : ((8 * kk + 80 * w + 60 * (c.cI + c.cJ + sr2spEtot c + sr2spLtot c) + 2000 : ℕ) : ℝ) ≤
      (8 * (kk : ℝ) + 2140) * (((w : ℝ) + 1) * sr2spTh K N es' c sw) := by
    push_cast at th4 ⊢
    have hk0 : (0 : ℝ) ≤ kk := Nat.cast_nonneg _
    have a1 : (kk : ℝ) ≤ kk * sr2spTh K N es' c sw := by nlinarith
    have a2 : (w : ℝ) ≤ w * sr2spTh K N es' c sw := by nlinarith
    have a3 : (0 : ℝ) ≤ kk * w * sr2spTh K N es' c sw := by positivity
    nlinarith
  have hT := sr2sp_time_abs hNd hNw (mul_nonneg (by linarith) (by linarith)) hZ hred hw0 th1 hLr1
    hNε hCk (by linarith) (Nat.cast_nonneg _) (by positivity) (by positivity) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hsp hm hb hkb' ho
  rw [sr2sp_pc_eq]
  refine le_trans (le_of_eq ?_) hT
  push_cast; ring
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
set_option maxHeartbeats 8000000 in
theorem sr2h2qce_pre_done : stub_pi% @sr2h2qce_pre.stmt := by
  intro M hM
  obtain ⟨N1, hEd⟩ := sr2h2qc_edges_done M hM
  obtain ⟨N2, hCl⟩ := sr2h2qc_ncls_done M hM
  obtain ⟨N3, hLab⟩ := sr2h2qpm_lab M hM
  refine ⟨sr2h2qpCode, 0, max (max N1 N2) (max N3 (max M 1000)), 10 ^ 7, 1, 27 / 10,
    sr2h2qpdNeed, fun ps => polyBound 8 5 ps, sr2h2qpd_need_poly, ⟨8, 5, fun _ => le_rfl⟩,
    by norm_num, le_rfl, ?_⟩
  intro Prog o hAt planNeed E hOk d nPools POOL_IN BASE p μ0 hpre hBASE
  intro μ RA RB RC RD A φ Fr hC hN
  have hN0 := hOk.hN0
  have hn1000 : 1000 ≤ E.x.n := le_trans (by omega) hN0
  have hMn : M ≤ E.x.n := le_trans (by omega) hN0
  have hM0 : 0 < M := by omega
  have hS : ∀ ξ : ℕ → ZMod (2 ^ E.w), (A.sel M φ { Fr with ξ := ξ }).OK A.orig := hC.1.2.2.1
  have hS0 : (A.sel M φ Fr).OK A.orig := hS Fr.ξ
  have hEdge := hEd _ planNeed E (by omega) hOk nPools (A.sel M φ Fr) A.orig hS0
  have hNcls := hCl _ planNeed E (by omega) hOk nPools (A.sel M φ Fr) A.orig hS0
  have hlab := hLab _ planNeed E (by omega) hOk nPools (A.sel M φ Fr) A.orig hS0
  have hq : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n := by
    have := hOk.hwinHi; rw [← hOk.hq]; unfold srQWinLo2 at this; exact this
  obtain ⟨⟨⟨⟨hbase, -, hBA, hlocA⟩, hAB, -, -⟩, hBC, -, -, hlocC⟩, hCD, hlocD⟩ := hC
  obtain ⟨SUB, hnP, hSUB, hb6, -, bSUB, hT⟩ := sr2h2qdx_sub hlocA
  have key := sr2h2qpd_core (S := A.sel M φ Fr) (orig := A.orig) hOk hAt hpre hBASE hbase hBA
    hAB hBC hCD hnP hSUB hb6 (hT μ (fun _ _ _ => rfl)) bSUB hlocC hlocD hS0 hlab hn1000 hM0 hMn hq
    hEdge hNcls hN
  exact key
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
/-- **Stage E**, given the class count (`ModSr2Hub2PlanQCoreEGFinal` discharges it). -/
theorem sr2h2qc_E_of_ncls (hNcls : Sr2h2qceNcls) : stub_pi% @sr2h2qc_E.stmt := by
  intro M hM
  obtain ⟨cP, eP, NP, CP, kP, xP, ndP, exP, hnP, hxP, h0P, h1P, hP⟩ := sr2h2qce_pre_done M hM
  obtain ⟨N1, hEd⟩ := sr2h2qc_edges_done M hM
  obtain ⟨N2, hCl⟩ := hNcls M hM
  refine ⟨sr2h2qceCode cP eP, 0, max (max NP N1) (max N2 1000), CP + 20500, kP, 27 / 10,
    sr2h2qceNeed ndP exP, sr2h2qceExt exP, sr2h2qce_need_poly hnP hxP, sr2h2qce_ext_poly hxP,
    by norm_num, le_rfl, ?_⟩
  intro Prog o hAt planNeed E hOk d nPools POOL_IN BASE p μ0 hpre hBASE
  intro μ RA RB RC RD A φ Fr hC hN
  have hNc := hN.cells
  have hNd := hN.depth
  have hNs := hN.space
  have hNw := hN.word
  simp only [sr2h2qceNeed, sr2h2qceExt] at hNc hNd hNw
  have hOkP : Sr2PlanEnv.Ok NP 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E :=
    { hOk with hN0 := le_trans (by omega) hOk.hN0 }
  have hn1000 : 1000 ≤ E.x.n := le_trans (by omega) hOk.hN0
  have hpre1 : Sr2PlanCallPre E (d + 1) nPools POOL_IN p μ0 := ⟨by omega, hpre.2⟩
  have HE := hP Prog _ (sr2h2qce_code_stage hAt) planNeed E hOkP (d + 1) nPools POOL_IN BASE p μ0
    hpre1 hBASE
  have hS : ∀ ξ : ℕ → ZMod (2 ^ E.w), (A.sel M φ { Fr with ξ := ξ }).OK A.orig := hC.1.2.2.1
  have hS0 : (A.sel M φ Fr).OK A.orig := hS Fr.ξ
  have hEdge := hEd (max (max NP N1) (max N2 1000)) planNeed E (by omega) hOk nPools (A.sel M φ Fr)
    A.orig hS0
  have hV := hCl (max (max NP N1) (max N2 1000)) planNeed E (by omega) hOk nPools (A.sel M φ Fr)
    A.orig hS0
  have hq : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n := by
    have := hOk.hwinHi; rw [← hOk.hq]; unfold srQWinLo2 at this; exact this
  have hBud := sr2h2qce_bud CP kP E.x.n
  have hBm := sr2h2qc_bud_mono (C := CP) E.x.n (le_refl kP) h0P h1P
  have hS1 : 1 ≤ srExpSizeExact E.x.n (27 / 10) := Nat.one_le_two_pow
  have hd3 : d + 3 < E.lim.depth := by omega
  refine Meets.of_body (sr2h2qce_code_body hAt) ?_
  unfold sr2h2qceBody
  refine sr2h2qc_stepThen (L := sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD])
    (HE μ RA RB RC RD A φ Fr hC (sr2h2qc_needOk hN (by simp only [sr2h2qceNeed]; omega)
      (by simp only [sr2h2qceNeed]; omega) (by simp only [sr2h2qceNeed]; omega)))
    (fun r1 μ1 h1 => ?_) hd3
    (by simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega)
  obtain ⟨R1, ⟨rfl, h11, h1e, hk1⟩, lst, EA, HEAD, NXT, LV, ca, cb, qlo, qhi, HBr, dsc, Ωf, REDf,
    mf, hvf, lv, hnd, hset, hRD, hVV, hQQ, hHEAD, hNXT, hEA, hLV, h7, I⟩ := h1
  rw [sr2h2qc_args_snoc]
  have hfr : frame (sr2h2qcArgs E nPools POOL_IN BASE ([RA, RB, RC, RD] ++ [R1])) =
      frame [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ), (RA : ℤ), (RB : ℤ),
        (RC : ℤ), (RD : ℤ), (R1 : ℤ)] := by
    simp [sr2h2qcArgs]
  rw [hfr]
  have hq' : E.x.q = 2 ^ E.w := hOk.hq
  have hxq : ([E.x.n, E.x.q, E.x.K] : List ℕ).getD 1 0 = E.x.q := rfl
  have hxn : ([E.x.n, E.x.q, E.x.K] : List ℕ).getD 0 0 = E.x.n := rfl
  rw [hxq, hxn] at hNc
  rw [hxn] at hNw
  have hsp : R1 + 2 ^ E.w + (A.sel M φ Fr).Fr.F.nCls ≤ E.lim.space := by omega
  have hwd : ∀ x : ℕ, x ≤ (ndP [E.x.n, E.x.q, E.x.K]).word + E.x.n ^ 17 + 100 →
      (x : ℤ) ≤ E.lim.word := fun x hx => le_trans (Nat.cast_le.2 hx) hNw
  have hG := sr2h2qce_greedy (hS := hS) lst hnd hset I
    (sr2h2qce_code_G hAt) (sr2h2qce_code_PE hAt) hsp hNs (by exact_mod_cast hwd 6 (by omega))
    hn1000 hq hEdge hV (hwd _ (by omega)) (d := d + 4) (by omega)
  refine sr2h2qeg_tail (E.ctx.TALLY_CTX : ℤ) (nPools : ℤ) (POOL_IN : ℤ) (BASE : ℤ) (RA : ℤ)
    (RB : ℤ) (RC : ℤ) ⟨hRD, hVV, hQQ, hHEAD, hNXT, hEA, hLV⟩ (by exact_mod_cast hwd 6 (by omega))
    (by omega) hNs (by omega) (by omega)
    (hG.mono le_rfl (fun r μ' h => ?_))
    (by simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega)
  obtain ⟨⟨ξ, hph, hpa⟩, hfz⟩ := h
  have hQpos : 0 < 2 ^ E.w := by positivity
  have hext : sr2h2qceExt exP [E.x.n, E.x.q, E.x.K] = exP [E.x.n, E.x.q, E.x.K] + E.x.q +
      64 * E.x.n ^ 2 := rfl
  simp only [Function.update_self]
  refine ⟨R1 + 2 ^ E.w + (A.sel M φ Fr).Fr.F.nCls, ⟨rfl, by omega, by omega, fun a ha => ?_⟩, ξ,
    hph, fun μ'' hag => ?_⟩
  · rw [hfz a (Or.inl (by omega)) (Or.inl (by omega)), hk1 a ha]
  · refine ⟨R1 + 2 ^ E.w, ?_, fun c hc => ?_⟩
    · rw [hag RD le_rfl (by omega), hfz RD (Or.inl (by omega)) (Or.inl (by omega))]; exact hRD
    · have hc' : c < (A.sel M φ Fr).Fr.F.nCls := hc
      rw [hag _ (by omega) (by omega)]; exact hpa c hc
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2h2qc_E_done : stub_pi% @sr2h2qc_E.stmt :=
  sr2h2qc_E_of_ncls fun M hM => sr2h2qc_ncls_done M hM
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
/-- **Stage F, the piece tables.** -/
theorem sr2h2qc_F_done : stub_pi% @sr2h2qc_F.stmt := by
  intro M hM
  obtain ⟨c, en, NR, CR, kR, eR, nd, ex, hnd, hex, h0, h1, hR⟩ := sr2h2qcf_ram_done M hM
  obtain ⟨N1, Ct, kt, ht⟩ := sr2h2qcf_time_done M hM
  have hc0 : (0 : ℚ) ≤ srCeilExp2Q := srCeil_nonneg
  refine ⟨c, en, max NR N1, CR + Ct, kR + kt, srCeilExp2Q, nd, ex, hnd, hex, hc0, le_rfl, ?_⟩
  intro Prog o hAt planNeed E hOk d nPools POOL_IN BASE p μ0 hpre hBASE μ RA RB RC RD RE A φ Fr ξ
    hC hN
  have hOkR : Sr2PlanEnv.Ok NR 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E := sr2h2qcf_okN0 hOk (le_max_left _ _)
  have hB1 : sr2plBudget CR kR eR E.x.n ≤ sr2plBudget (CR + Ct) (kR + kt) srCeilExp2Q E.x.n := by
    rw [sr2h2qc_bud_add]
    have := sr2h2qc_bud_mono (C := CR) E.x.n (show kR ≤ kR + kt by omega) h0 h1
    omega
  have hB2 : sr2plBudget Ct kt srCeilExp2Q E.x.n ≤
      sr2plBudget (CR + Ct) (kR + kt) srCeilExp2Q E.x.n := by
    rw [sr2h2qc_bud_add]
    have := sr2h2qc_bud_mono (C := Ct) E.x.n (show kt ≤ kR + kt by omega) hc0 le_rfl
    omega
  have hOK2 : (A.sel M φ { Fr with ξ := ξ }).OK2 A.orig := ⟨hC.1.1.2.2.1 ξ, hC.2.2.1⟩
  have hT := ht (max NR N1) planNeed E (le_max_right _ _) hOk nPools p (A.sel M φ { Fr with ξ := ξ })
    A.orig hOK2 hC.1.1.1.1.2.1.horig
  refine (hR Prog o hAt planNeed E hOkR d nPools POOL_IN BASE p μ0 hpre hBASE μ RA RB RC RD RE A
    φ Fr ξ hC hN).mono hB1 fun r μ' ⟨RF, hRet, Tb, hTb⟩ => ⟨RF, hRet, Tb, ?_⟩
  exact sr2h2qcf_tabsAt hTb (hT.trans hB2)
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
section Words
variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}
end Words
namespace Sr2hpySel
variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M) {nPools : ℕ}
  (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w))
end Sr2hpySel
/-- **The math facts of the hub core.** -/
theorem sr2h2qc_math_done : stub_pi% @sr2h2qc_math.stmt := by
  intro M hM N0c _hH
  obtain ⟨kB, NB, hkB⟩ := sr2hrn_binScale_done M hM
  obtain ⟨kL, NL, hkL⟩ := sr2h2f_loc_done M hM
  obtain ⟨N2, hMn⟩ := sr2hrd_means_of (sr2hrh_thr_of sr2hrj_indMeans) sr2hrn_outTh M hM
  obtain ⟨Nc, hNcL⟩ := sr2h2r_nPieces_le kL
  obtain ⟨NP, hNPL⟩ := sr2h2qa_polylog kB
  refine ⟨max (max (max NB NL) (max N2 Nc)) (max (max NP 16) (2 ^ (2 * N0c))),
    fun N0 planNeed E hN1 hOk nPools p S orig hQ hsub hw Ad => ?_⟩
  rw [max_le_iff, max_le_iff, max_le_iff, max_le_iff, max_le_iff, max_le_iff] at hN1
  obtain ⟨⟨⟨hNB, hNL⟩, hN2, hNc'⟩, ⟨hNP', hN16⟩, hn2'⟩ := hN1
  have hNc : Nc ≤ E.x.n := hNc'.trans hOk.hN0
  have hnP : NP ≤ E.x.n := hNP'.trans hOk.hN0
  have hn2 : 2 ^ (2 * N0c) ≤ E.x.n := hn2'.trans hOk.hN0
  have hn16 : 16 ≤ E.x.n := hN16.trans hOk.hN0
  obtain ⟨hS, hPh⟩ := hQ
  have hT : Sr2hrdTB M E S.sub S.srk S.φ := sr2hrm_test_le sr2hrdD S hS
    (hMn N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E hN2 hN16 hOk S.nSub S.sub S.srk hS.hpool).1
  have hlab := sr2hrp_lab M hM E S orig hS hT
  have hG : (S.geo2 orig S.Fr.ξ).Ok p := sr2h2y_ok S orig p hS hlab hsub
  have hG4 := sr2hpy_ok S orig p hS hlab hsub
  have hC : Sr2hrb2Ctx M E p S orig := ⟨hS, hPh, hG, hT⟩
  -- `nOuter`
  have hOut : (S.geo2 orig S.Fr.ξ).base.nOuter ≤ E.x.n * E.x.n := by
    have hBS := (S.sr2h2s_binScale_iff orig p Ad kB).2
      (hkB kB le_rfl N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E hNB hN16 hOk nPools p S orig (S.sr2h2sAddr orig Ad)
        ⟨hS, hG4, hT⟩)
    have h1 : (S.geo2 orig S.Fr.ξ).base.nOuter ≤ (Nat.log2 E.x.n + 1) ^ kB *
        srExpSizeExact E.x.n (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := hBS.1
    exact h1.trans (Nat.mul_le_mul (hNPL E.x.n hnP) (sr2h2qa_size_le S.hn sr2h2qa_b_le))
  -- `nPc`
  have hPc : (S.geo2 orig S.Fr.ξ).nPc ≤ E.x.n * E.x.n :=
    hNcL E nPools p (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad) hNc
      (hkL kL le_rfl N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E hNL hN16 hOk nPools p S orig Ad hC)
  refine ⟨hOut, hPc, fun k => S.sr2h2qm_pcOK orig S.Fr.ξ hn2 k, ?_⟩
  exact sr2h2qa_words _ (by omega) hOk.hRn hw (S.sr2h2qa_fgn_count orig S.Fr.ξ p Ad hPc)
    (S.sr2h2qa_fgn_name orig S.Fr.ξ p Ad)
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
/-- **L2**: the materializer and the core give the planner library. -/
theorem sr2h2q_lib_of (hW : Sr2h2rPieceW)
    (hCoreW : ∀ M : ℕ, 10 ^ 98 ≤ M → ∀ (need_IP : List ℕ → Need), PolyNeedN need_IP →
      ∀ N0c : ℕ, Sr2h2qHyps → Sr2h2qCoreW sr2hrdD.rg M need_IP N0c) :
    ∀ M : ℕ, 10 ^ 98 ≤ M → ∀ need_IP : List ℕ → Need, PolyNeedN need_IP →
      ∀ (N0c : ℕ) (needC : List ℕ → Need), PolyNeedN needC → Sr2h2qHyps →
      Sr2h2qPlanLib sr2hrdD.rg (fun S orig => S.OK2 orig) M need_IP N0c needC := by
  intro M hM need_IP hIP N0c needC hC hH
  obtain ⟨cCode, cEntry, N0q, CQ, kQ, eQ, coreNeed, aBnd, hcN, haB, heQ0, heQ1, hcore⟩ :=
    hCoreW M hM need_IP hIP N0c hH
  obtain ⟨mCode, mEntry, hmat⟩ := hW
  obtain ⟨sC, kC, hsC⟩ := hC
  refine ⟨sr2h2qCode cCode mCode cEntry mEntry, 0, max N0q 16, 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 2 * CQ + 2 ^ 40, kQ,
    max eQ (27 / 10), sr2h2qPlanNeed coreNeed aBnd sC kC, le_max_right _ _, by norm_num,
    by norm_num, sr2h2q_planNeed_poly_done hcN haB sC kC, le_trans heQ0 (le_max_left _ _), ?_, ?_⟩
  · rcases le_total eQ (27 / 10) with h | h
    · rw [max_eq_right h]
      rw [srCeilExp2_eq]; exact_mod_cast srCeil_ge_27_10
    · rw [max_eq_left h]; exact heQ1
  intro Prog o hAt E hOk d nPools POOL_IN p μ hpre hd
  have hAt0 : ∀ k (hk : k < 5), Prog[o + k]? = some ((sr2h2qCode cCode mCode cEntry mEntry o)[k]'
      (by simp [sr2h2qCode]; omega)) := fun k hk => hAt k _
  have hC0 := hAt0 0 (by norm_num)
  have hF := hAt0 1 (by norm_num)
  have hD := hAt0 2 (by norm_num)
  have hDo := hAt0 3 (by norm_num)
  have hMo := hAt0 4 (by norm_num)
  simp only [sr2h2qCode, List.getElem_append_left, List.length_cons,
    List.length_nil] at hC0 hF hD hDo hMo
  have hcAt : sr2hbAt Prog (o + 5) (cCode (o + 5)) := by
    intro k hk
    have := hAt (5 + k) (by simp [sr2h2qCode]; omega)
    rw [← add_assoc] at this
    rw [this]
    simp only [sr2h2qCode, List.append_assoc]
    rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)]
    congr 1; simp
  have hmAt : sr2hbAt Prog (o + 5 + (cCode (o + 5)).length) (mCode (o + 5 + (cCode (o + 5)).length)) := by
    intro k hk
    have := hAt (5 + (cCode (o + 5)).length + k) (by simp [sr2h2qCode]; omega)
    rw [show o + (5 + (cCode (o + 5)).length + k) = o + 5 + (cCode (o + 5)).length + k by omega]
      at this
    rw [this]
    simp only [sr2h2qCode, List.append_assoc]
    rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
    congr 1; simp
    congr 1
    omega
  have hOkq : Sr2PlanEnv.Ok N0q 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 (sr2h2qPlanNeed coreNeed aBnd sC kC) E :=
    sr2h2q_ok_N0 hOk (le_max_left _ _)
  have hdep := hOk.hneed.depth
  simp only [sr2h2qPlanNeed] at hdep
  refine Meets.of_body (by simpa using hC0) ((sr2h2q_body_ends_done hF hD hDo hMo hsC hOkq hpre hd
    (fun BASE μ' hpre' hB hN => hcore Prog (o + 5) hcAt _ E hOkq d nPools POOL_IN BASE p μ' hpre'
      hB hN) ?_).mono (sr2h2q_time_le_done hOkq CQ kQ heQ0) fun _ h => h)
  intro G pc μ' CB DENSE DON MODT SCR PT FREE DESC a hstab hIn hJ hsz hsp hdesc hmodt hdisj
  have hw := hOk.hneed.word
  simp only [sr2h2qPlanNeed, List.getD_cons_zero, List.getD_cons_succ] at hw
  have hN16 : 16 ≤ E.x.n := le_trans (le_max_right _ _) hOk.hN0
  have hn3 : 16 * 16 * 16 ≤ E.x.n * E.x.n * E.x.n :=
    Nat.mul_le_mul (Nat.mul_le_mul hN16 hN16) hN16
  have hn3' : (4096 : ℤ) ≤ (E.x.n : ℤ) * E.x.n * E.x.n := by exact_mod_cast hn3
  have hstd : Std E.lim := ⟨hOk.hneed.space, by push_cast at hw; omega⟩
  refine (hmat Prog _ hmAt E.lim (d + 2) hstd (by omega) _ _ _ E hOk nPools p G pc μ' CB DENSE DON
    MODT SCR POOL_IN PT FREE DESC a hstab hIn hJ hsz hsp hdesc hmodt hdisj ?_).mono le_rfl ?_
  · have hq := hOk.hq
    rw [pow_succ, ← hq]
    push_cast at hw ⊢
    omega
  · rintro r μ'' ⟨pa, END, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨pa, END, h1, ⟨h2, h4, h5, h6, h7, h8, h9⟩, h3, h10, h11⟩
end APSPResearch.Modular.SharedRows

end
end

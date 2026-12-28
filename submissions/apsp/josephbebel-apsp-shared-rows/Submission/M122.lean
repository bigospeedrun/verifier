module

public import Submission.M121
public meta import Submission.M3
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


namespace APSPResearch
namespace Modular

open Finset Light
open scoped Classical

private theorem srEndsSeq {lim : Limits} {P : Program} {d : ℕ} {s1 s2 : Stmt}
    {σ : State} {T1 T : ℕ} {Q R : State → Prop}
    (h1 : Ends lim P d s1 σ T1 Q) (hT : T1 ≤ T)
    (h2 : ∀ σ', Q σ' → Ends lim P d s2 σ' (T - T1) R) :
    Ends lim P d (s1 ;; s2) σ T R :=
  Ends.seq T1 (T - T1) (h1.mono le_rfl h2) (by omega)

local macro "sr_cost" : tactic => `(tactic| (
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]
  clear * -; omega))

private theorem srNeedCells_base (C0 s0 k0 n U : ℕ) :
    20 * (n * n) + 8 * n + 4 * srR n + 16 * n * n * n + 2500000000 + 8 * U + 1000000000 * srB n + 1024 ≤
      sr2oNeedCells C0 s0 k0 n U := by
  unfold sr2oNeedCells; dsimp only; omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
/-- **Main correctness theorem**: `Q ++ sr2oProcs C0 ix` solves `Light.Sec3.aeTask` at `ix.pMain`
within `sr2oMainFuel C0 TC TL TT` steps and need `sr2oNeed C0 s0 k0`. -/
theorem sr2oMain_solves {C0 s0 k0 : ℕ} {Q : Program} {ix : Sr2oIx}
    {TC TL TT : List ℕ → ℕ} {needC needL needT : List ℕ → Need}
    (hbase : Q.length = ix.base)
    (hCnt : SolvesN countTask Q ix.pCnt TC needC)
    (hLst : SolvesN listTask Q ix.pLst TL needL)
    (hTal : SolvesN tallyTask Q ix.pTal TT needT)
    (hbdC : ∀ q, (needC q).word ≤ polyBound s0 k0 q ∧ (needC q).cells ≤ polyBound s0 k0 q ∧
      (needC q).depth ≤ polyBound s0 k0 q)
    (hbdL : ∀ q, (needL q).word ≤ polyBound s0 k0 q ∧ (needL q).cells ≤ polyBound s0 k0 q ∧
      (needL q).depth ≤ polyBound s0 k0 q)
    (hbdT : ∀ q, (needT q).word ≤ polyBound s0 k0 q ∧ (needT q).cells ≤ polyBound s0 k0 q ∧
      (needT q).depth ≤ polyBound s0 k0 q) :
    Solves Light.Sec3.aeTask (Q ++ sr2oProcs C0 ix) ix.pMain
      (sr2oMainFuel C0 TC TL TT) (sr2oNeed C0 s0 k0) := by
  refine ⟨sr2oMainBody C0 ix, ?_, fun Rext lim d x μ fr hpre hok => ?_⟩
  · rw [Sr2oIx.pMain, ← hbase, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
  obtain ⟨⟨n, U, ab, bc, ac, AB, BC, AC⟩, out⟩ := x
  have hn := hpre.n_pos; have hU := hpre.U_pos
  have hbAB := hpre.belowAB; have hbBC := hpre.belowBC; have hbAC := hpre.belowAC
  have hbOut := hpre.belowOut
  simp only at hn hU hbAB hbBC hbAC hbOut hok ⊢
  obtain ⟨hword_ok, hcells_ok, hsw, hdepth_ok⟩ := hok
  dsimp only [Light.Sec3.aeTask] at hword_ok hcells_ok hdepth_ok ⊢
  set Pprog := (Q ++ sr2oProcs C0 ix) ++ Rext
  have hp0 : Pprog[ix.pBits]? = some bitsBody := by rw [Sr2oIx.pBits, ← hbase]; exact sr2oGetElem_of_append (i := 0) rfl Rext
  have hp2 : Pprog[ix.pLog]? = some FlD.logBody := by rw [Sr2oIx.pLog, ← hbase]; exact sr2oGetElem_of_append (i := 2) rfl Rext
  have hp3 : Pprog[ix.pDiv]? = some FlD.divBody := by rw [Sr2oIx.pDiv, ← hbase]; exact sr2oGetElem_of_append (i := 3) rfl Rext
  have hp4 : Pprog[ix.pPow]? = some FlD.powBody := by rw [Sr2oIx.pPow, ← hbase]; exact sr2oGetElem_of_append (i := 4) rfl Rext
  have hp5 : Pprog[ix.pSieve]? = some sieveBody := by rw [Sr2oIx.pSieve, ← hbase]; exact sr2oGetElem_of_append (i := 5) rfl Rext
  have hp10 : Pprog[ix.pScan]? = some srScanLeBody := by rw [Sr2oIx.pScan, ← hbase]; exact sr2oGetElem_of_append (i := 10) rfl Rext
  -- Set all concrete parameters
  set nn := n * n with hnn_def; set H := sr2oH U with hH_def; set B := srB n with hB_def
  set eQ := sr2oExpQ n with heQ_def; set q := sr2oQ n with hq_def; set halfQ := 2 ^ (eQ / 2) with hhalfQ_def
  set D := srD C0 n H with hD_def; set g := sr2oG C0 n H with hg_def
  set QS := srQS C0 n H with hQS_def; set Qp := sr2oQp C0 n H with hQp_def
  set R := srR n with hR_def; set F1 := n / g + 1 with hF1_def; set F2 := (2 * F1) / g + 1 with hF2_def
  have hB_pos : 1 ≤ B := srB_pos n
  have hB_le : B ≤ n + 1 := Nat.succ_le_succ (Nat.log_le_self 2 n)
  have heQ_le : eQ ≤ B := sr2oExpQ_le_B n
  have hq_le : q ≤ 2 * n := sr2oQ_le_two_n hn
  have hhalfQ_le : halfQ ≤ q := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self eQ 2)
  have hD_pos : 1 ≤ D := by
    dsimp [D, srD]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (Nat.succ_pos _) 2))
      (pow_pos (Nat.succ_pos _) 2)) (pow_pos hB_pos 2)
  have hg_pos : 1 ≤ g := sr2oG_pos C0 n H
  have hg_le : g ≤ 2 * n := by
    dsimp [g, sr2oG]; rw [← heQ_def]; exact max_le (by omega) ((Nat.div_le_self _ _).trans (by omega))
  have hF1_le : F1 ≤ n + 1 := by dsimp [F1]; have := Nat.div_le_self n g; omega
  have hF2_le : F2 ≤ 2 * n + 3 := by dsimp [F2]; have := Nat.div_le_self (2 * F1) g; omega
  have hnnn : n ≤ nn := Nat.le_mul_of_pos_left n hn
  have hM_base : 20 * nn + 8 * n + 4 * R + 16 * n * n * n + 2500000000 + 8 * U + 1000000000 * B + 1024 ≤
      sr2oNeedCells C0 s0 k0 n U := srNeedCells_base C0 s0 k0 n U
  have hM_le : sr2oNeedCells C0 s0 k0 n U ≤ lim.space := by
    simp only [sr2oNeed] at hcells_ok; omega
  have hM_w : ∀ a : ℕ, a ≤ sr2oNeedCells C0 s0 k0 n U → (a : ℤ) ≤ lim.word := fun a ha =>
    le_trans (by exact_mod_cast (ha.trans hM_le)) hsw
  have hD_eq : D = 256 * (C0 + 1) * (C0 + 1) * (H + 3) * (H + 3) * B * B := by
    dsimp [D, srD]; ring
  have hQS_eq : QS = 16 * (C0 + 1) * (H + 3) * B := by dsimp [QS, srQS]
  have hQp_eq : Qp = QS * g := by dsimp [Qp, sr2oQp, QS, srQS]; ring
  have hD_le_M : D ≤ sr2oNeedCells C0 s0 k0 n U := by
    unfold sr2oNeedCells; dsimp only; rw [← hH_def, ← hB_def]
    have : D ≤ D * (n + 1) := Nat.le_mul_of_pos_right D (Nat.succ_pos n)
    rw [hD_eq] at this; omega
  have hQS_le_M : QS ≤ sr2oNeedCells C0 s0 k0 n U := by
    unfold sr2oNeedCells; dsimp only; rw [← hH_def, ← hB_def]
    have : QS ≤ QS * (n + 1) := Nat.le_mul_of_pos_right QS (Nat.succ_pos n)
    rw [hQS_eq] at this; omega
  have hQp_le_word : (Qp : ℤ) ≤ lim.word := by
    have h1 : Qp ≤ 2 * (QS * (n + 1)) := by
      rw [hQp_eq]; have : QS * g ≤ QS * (2 * (n + 1)) := Nat.mul_le_mul_left QS (by omega)
      linarith
    have h2 : QS * (n + 1) ≤ sr2oNeedCells C0 s0 k0 n U := by
      unfold sr2oNeedCells; dsimp only; rw [← hH_def, ← hB_def, hQS_eq]; omega
    simp only [sr2oNeed] at hword_ok; omega
  have hdep_le : d + 12 ≤ lim.depth := by simp only [sr2oNeed] at hdepth_ok; omega
  -- Helper: any quantity ≤ lim.space fits in lim.word
  have hsp_w : ∀ a : ℕ, a ≤ lim.space → (a : ℤ) ≤ lim.word := fun a ha =>
    le_trans (by exact_mod_cast ha) hsw
  have hW_M : ((16 * sr2oNeedCells C0 s0 k0 n U : ℕ) : ℤ) ≤ lim.word := by
    simp only [sr2oNeed] at hword_ok; omega
  have hW_U : ((16 * (8 * U + 16) : ℕ) : ℤ) ≤ lim.word := by
    simp only [sr2oNeed] at hword_ok; omega
  have hW_n3 : ((16 * (16 * n * n * n) : ℕ) : ℤ) ≤ lim.word := by
    simp only [sr2oNeed] at hword_ok; omega
  -- Common fuel bound for the parameter prefix + branch
  have hT_pre : bitsTime (4 * U + 4) + (40 * B + 40) + (30 * B + 100) + (40 * B + 100) +
      (30 * B + 100) + (40 * B + 100) + (30 * halfQ + 100) + (30 * n + 100) + (30 * (2 * F1) + 100) + 1000 ≤
      sr2oMainFuel C0 TC TL TT n U := by
    unfold sr2oMainFuel sr2oFastMainT sr2oBruteMainT
    dsimp only; rw [← hH_def, ← hB_def, ← heQ_def, ← hg_def, ← hF1_def, ← hhalfQ_def]
    split_ifs <;> omega
  unfold sr2oMainBody
  simp only [List.cons_append, List.nil_append]
  -- 1. set 7 := n * n
  have hnn_w : (nn : ℤ) ≤ lim.word := hM_w nn (by omega)
  refine Ends.setToThen (nn : ℤ) ?_
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame]; rw [← Nat.cast_mul, ← hnn_def]; exact ⟨hnn_w, rfl⟩)
    (by simp [Expr.cost]; omega)
  simp only [setLocal]
  -- 2. H := bitsBody(4 * U + 4)
  have hbits := bits_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ) (W := 4 * U + 4) hp0
    (by omega) (by push_cast at hW_U ⊢; omega)
  refine Ends.callToThen hbits ?_ ?_ (by omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, Op.eval, frame]⟩
    intro e he; simp at he; subst he
    simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]
    push_cast at hW_U
    exact ⟨⟨by omega, trivial, by omega⟩, by omega, by omega⟩
  rintro _ μ' ⟨rfl, hμ'⟩; rw [hμ']
  rw [show Nat.log 2 (4 * U + 4) + 1 = H from rfl]
  simp only [setLocal]
  -- 3. B := FlD.logBody(n)
  have hlog := FlD.log_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ) (n := n) hp2 hn
    (hM_w (2 * n + 2) (by omega))
  rw [show flB n = B from rfl] at hlog
  refine Ends.callToThen hlog ?_ ?_ (by omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, frame]⟩
    intro e he; simp at he; subst he; simp [Expr.Safe]
  rintro _ μ' ⟨rfl, hμ'⟩; rw [hμ']
  simp only [setLocal]
  -- 4. eQ := divBody(B * 799647887 + 2499999999, 2500000000)
  have h100M : (2500000000 : ℤ) ≤ lim.word := hM_w 2500000000 (by omega)
  have hB31_le : B * 799647887 + 2499999999 + 2500000000 + 2 ≤ 16 * sr2oNeedCells C0 s0 k0 n U := by
    have h1 : 2500000000 + 1000000000 * B + 1024 ≤ sr2oNeedCells C0 s0 k0 n U := by
      unfold sr2oNeedCells; dsimp only; rw [← hB_def]; omega
    omega
  have hdiv1 := (FlD.div_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ)
    (a := B * 799647887 + 2499999999) (b := 2500000000) hp3 (by norm_num) (by
      have hR : ((B * 799647887 + 2499999999 + 2500000000 + 2 : ℕ) : ℤ) ≤ ((16 * sr2oNeedCells C0 s0 k0 n U : ℕ) : ℤ) := by
        exact_mod_cast hB31_le
      exact hR.trans hW_M)).mono_time
    (T' := 30 * B + 40) (by have : (B * 799647887 + 2499999999) / 2500000000 ≤ B := heQ_le; omega)
  refine Ends.callToThen hdiv1 ?_ ?_ (by omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, Op.eval, frame]⟩
    intro e he; simp at he; rcases he with rfl | rfl
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]
      have hR : ((B * 799647887 + 2499999999 : ℕ) : ℤ) ≤ lim.word :=
        le_trans (by exact_mod_cast (Nat.le_trans (Nat.le_add_right _ (2500000000 + 2)) hB31_le)) hW_M
      push_cast at hR
      exact ⟨⟨trivial, by omega, by omega⟩, by omega, by omega⟩
    · simp [Expr.Safe]; exact h100M
  rintro _ μ' ⟨rfl, hμ'⟩; rw [hμ']
  rw [show (B * 799647887 + 2499999999) / 2500000000 = eQ from rfl]
  simp only [setLocal]
  have hM_base : 20 * nn + 8 * n + 4 * R + 2500000000 + 8 * U + 1000000000 * B + 1024 ≤
      sr2oNeedCells C0 s0 k0 n U := by
    unfold sr2oNeedCells; dsimp only; rw [← hB_def, ← hR_def, ← hnn_def]; omega
  -- 5. q := powBody(eQ)
  have hpow1 := (FlD.pow_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ) (e := eQ) hp4
    (hM_w (2 ^ eQ + eQ + 2) (by have : 2 ^ eQ = q := rfl; omega))).mono_time
    (T' := 40 * B + 40) (by omega)
  refine Ends.callToThen hpow1 ?_ ?_ (by omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, frame]⟩; intro e he; simp at he; subst he; simp [Expr.Safe]
  rintro _ μ' ⟨rfl, hμ'⟩; rw [hμ']
  rw [show 2 ^ eQ = q from rfl]
  simp only [setLocal]
  -- 6. halfQ := powBody(divBody(eQ, 2))
  have hdiv2 := (FlD.div_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ)
    (a := eQ) (b := 2) hp3 (by norm_num)
    (hM_w (eQ + 2 + 2) (by omega))).mono_time
    (T' := 30 * B + 40) (by have := Nat.div_le_self eQ 2; omega)
  refine Ends.callToThen hdiv2 ?_ ?_ (by omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, frame]⟩
    intro e he; simp at he; rcases he with rfl | rfl <;> simp [Expr.Safe]
    exact hM_w 2 (by omega)
  rintro _ μ' ⟨rfl, hμ'⟩; rw [hμ']
  simp only [setLocal]
  have hpow2 := (FlD.pow_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ) (e := eQ / 2) hp4
    (hM_w (2 ^ (eQ / 2) + eQ / 2 + 2) (by omega))).mono_time
    (T' := 40 * B + 40) (by have := Nat.div_le_self eQ 2; omega)
  refine Ends.callToThen hpow2 ?_ ?_ (by omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, frame]⟩; intro e he; simp at he; subst he; simp [Expr.Safe]
  rintro _ μ' ⟨rfl, hμ'⟩; rw [hμ']
  rw [show 2 ^ (eQ / 2) = halfQ from rfl]
  simp only [setLocal]
  -- 7. set 13 := D
  have hDw : (D : ℤ) ≤ lim.word := hM_w D hD_le_M
  refine Ends.setToThen (D : ℤ) ?_ ?_ (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, Op.eval, frame, hD_eq]⟩
    simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]
    have hD4 : 256 * (C0 + 1) * (C0 + 1) * (H + 3) * (H + 3) * B ≤ D := by
      rw [hD_eq]; exact Nat.le_mul_of_pos_right _ hB_pos
    have hD3 : 256 * (C0 + 1) * (C0 + 1) * (H + 3) * (H + 3) ≤ D :=
      (Nat.le_mul_of_pos_right _ hB_pos).trans hD4
    have hD2 : 256 * (C0 + 1) * (C0 + 1) * (H + 3) ≤ D :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hD3
    have hD1 : 256 * (C0 + 1) * (C0 + 1) ≤ D :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hD2
    have hH3w : ((H + 3 : ℕ) : ℤ) ≤ lim.word := by
      have : H + 3 ≤ D := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) (Nat.succ_pos _))).trans hD2
      omega
    have h3w : (3 : ℤ) ≤ lim.word := hM_w 3 (by omega)
    refine ⟨⟨⟨⟨by omega, ⟨trivial, h3w, by push_cast at hH3w; omega⟩, ?_⟩,
      ⟨trivial, h3w, by push_cast at hH3w; omega⟩, ?_⟩, trivial, ?_⟩, trivial, ?_⟩
    · have : ((256 * (C0 + 1) * (C0 + 1) : ℕ) : ℤ) * ((H : ℤ) + (3 : ℕ)) = ((256 * (C0 + 1) * (C0 + 1) * (H + 3) : ℕ) : ℤ) := by push_cast; ring
      rw [this]; omega
    · have : ((256 * (C0 + 1) * (C0 + 1) : ℕ) : ℤ) * ((H : ℤ) + (3 : ℕ)) * ((H : ℤ) + (3 : ℕ)) = ((256 * (C0 + 1) * (C0 + 1) * (H + 3) * (H + 3) : ℕ) : ℤ) := by push_cast; ring
      rw [this]; omega
    · have : ((256 * (C0 + 1) * (C0 + 1) : ℕ) : ℤ) * ((H : ℤ) + (3 : ℕ)) * ((H : ℤ) + (3 : ℕ)) * (B : ℤ) = ((256 * (C0 + 1) * (C0 + 1) * (H + 3) * (H + 3) * B : ℕ) : ℤ) := by push_cast; ring
      rw [this]; omega
    · have : ((256 * (C0 + 1) * (C0 + 1) : ℕ) : ℤ) * ((H : ℤ) + (3 : ℕ)) * ((H : ℤ) + (3 : ℕ)) * (B : ℤ) * (B : ℤ) = (D : ℤ) := by rw [hD_eq]; push_cast; ring
      rw [this]; omega
  simp only [setLocal]
  -- 8. g := max 1 (halfQ / D)
  have hdiv3 := (FlD.div_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ)
    (a := halfQ) (b := D) hp3 hD_pos (by
      have h1 : halfQ + D + 2 ≤ 16 * sr2oNeedCells C0 s0 k0 n U := by
        have := hD_le_M; have : halfQ ≤ sr2oNeedCells C0 s0 k0 n U := by unfold sr2oNeedCells; dsimp only; omega
        omega
      exact le_trans (by exact_mod_cast h1) hW_M)).mono_time
    (T' := 30 * halfQ + 40) (by have := Nat.div_le_self halfQ D; omega)
  refine Ends.callToThen hdiv3 ?_ ?_ (by omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, frame]⟩
    intro e he; simp at he; rcases he with rfl | rfl <;> simp [Expr.Safe]
  rintro _ μ' ⟨rfl, hμ'⟩; rw [hμ']
  simp only [setLocal]
  have hw1 : (1 : ℤ) ≤ lim.word := hM_w 1 (by omega)
  refine srEndsSeq (T1 := 12) (Q := fun σ => σ = ⟨frame [(n : ℤ), U, ab, bc, ac, out, fr, nn, H, B,
      eQ, q, halfQ, D, g], μ⟩)
    (Ends.ite 8 (by simp [Cond.Safe, Expr.Safe]; exact hw1)
      (fun hlt => ?_) (fun hge => ?_) (by sr_cost)) (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  · simp only [Cond.Holds, Expr.val, frame, List.getD_cons_zero, List.getD_cons_succ] at hlt
    have hg1 : g = 1 := by dsimp [g, sr2oG]; rw [← heQ_def, ← hhalfQ_def, ← hD_def]; exact max_eq_left (by omega)
    refine Ends.setTo (1 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe]; exact hw1) (by sr_cost)
    simp [setLocal, hg1]
  · simp only [Cond.Holds, Expr.val, frame, List.getD_cons_zero, List.getD_cons_succ] at hge
    have hg2 : g = halfQ / D := by dsimp [g, sr2oG]; rw [← heQ_def, ← hhalfQ_def, ← hD_def]; exact max_eq_right (by omega)
    exact Ends.skip (by simp [hg2])
  rintro σ rfl
  -- 9. QS, Qp, R, F1, F2
  have hQS_pos : 1 ≤ QS := by rw [hQS_eq]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB_pos
  have hH3_le_QS : H + 3 ≤ QS := by
    rw [hQS_eq]; exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 16 * (C0 + 1))).trans (Nat.le_mul_of_pos_right _ hB_pos)
  have hg_le_2Qp : g ≤ 2 * Qp := by rw [hQp_eq]; exact (Nat.le_mul_of_pos_left _ hQS_pos).trans (by omega)
  have hQSw : (QS : ℤ) ≤ lim.word := hM_w QS hQS_le_M
  refine Ends.setToThen (QS : ℤ) ?_ ?_ (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, Op.eval, frame, hQS_eq]⟩
    simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]
    have h1 : 16 * (C0 + 1) ≤ QS := by
      rw [hQS_eq]; exact (Nat.le_mul_of_pos_right _ (by omega : 0 < H + 3)).trans (Nat.le_mul_of_pos_right _ hB_pos)
    have h2 : 16 * (C0 + 1) * (H + 3) ≤ QS := by rw [hQS_eq]; exact Nat.le_mul_of_pos_right _ hB_pos
    have hH3w : ((H + 3 : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 hH3_le_QS) hQSw
    have h3w : (3 : ℤ) ≤ lim.word := hM_w 3 (by omega)
    have h1w : ((16 * (C0 + 1) : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 h1) hQSw
    have h2w : ((16 * (C0 + 1) * (H + 3) : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 h2) hQSw
    have h2p : (0 : ℤ) ≤ 16 * ((C0 : ℤ) + 1) * ((H : ℤ) + 3) := by positivity
    push_cast at hH3w h1w h2w ⊢
    refine ⟨⟨by omega, ⟨trivial, h3w, by omega, by omega⟩, by linarith only [h2p, hw1], by omega⟩, trivial,
      by have hQSe : (16 * ((C0 : ℤ) + 1)) * ((H : ℤ) + 3) * (B : ℤ) = (QS : ℤ) := by rw [hQS_eq]; push_cast; ring
         rw [hQSe]; omega,
      by have hQSe : (16 * ((C0 : ℤ) + 1)) * ((H : ℤ) + 3) * (B : ℤ) = (QS : ℤ) := by rw [hQS_eq]; push_cast; ring
         rw [hQSe]; omega⟩
  simp only [setLocal]
  refine Ends.setToThen (Qp : ℤ) ?_
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, hQp_eq]; rw [hQp_eq] at hQp_le_word; push_cast at hQp_le_word; exact hQp_le_word) (by simp [Expr.cost]; omega)
  simp only [setLocal]
  have hRw : (R : ℤ) ≤ lim.word := hM_w R (by omega)
  refine Ends.setToThen (R : ℤ) ?_
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, hR_def, srR]; omega) (by simp [Expr.cost]; omega)
  simp only [setLocal]
  -- F1 := n / g + 1
  have hdiv4 := (FlD.div_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ)
    (a := n) (b := g) hp3 hg_pos (hM_w (n + g + 2) (by omega))).mono_time
    (T' := 30 * n + 40) (by have := Nat.div_le_self n g; omega)
  refine Ends.callToThen hdiv4 ?_ ?_ (by omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, frame]⟩; intro e he; simp at he; rcases he with rfl | rfl <;> simp [Expr.Safe]
  rintro _ μ' ⟨rfl, hμ'⟩; rw [hμ']
  simp only [setLocal]
  have hF1w : (F1 : ℤ) ≤ lim.word := hM_w F1 (by omega)
  refine Ends.setToThen (F1 : ℤ) ?_
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le, hF1_def]; omega) (by simp [Expr.cost]; omega)
  simp only [setLocal]
  -- F2 := (2 * F1) / g + 1
  have hdiv5 := (FlD.div_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ)
    (a := 2 * F1) (b := g) hp3 hg_pos (hM_w (2 * F1 + g + 2) (by omega))).mono_time
    (T' := 30 * (2 * F1) + 40) (by have := Nat.div_le_self (2 * F1) g; omega)
  refine Ends.callToThen hdiv5 ?_ ?_ (by omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, Op.eval, frame]⟩
    intro e he; simp at he; rcases he with rfl | rfl <;> simp [Expr.Safe, Expr.val, Op.eval, frame]
    exact ⟨hM_w 2 (by omega), by omega⟩
  rintro _ μ' ⟨rfl, hμ'⟩; rw [hμ']
  simp only [setLocal]
  have hF2w : (F2 : ℤ) ≤ lim.word := hM_w F2 (by omega)
  refine Ends.setToThen (F2 : ℤ) ?_
    (by
      have hdiv0 : (0 : ℤ) ≤ ((2 * F1 / g : ℕ) : ℤ) := Int.natCast_nonneg _
      have hF2w' : ((2 * F1 / g : ℕ) : ℤ) + 1 ≤ lim.word := by
        simpa only [hF2_def, Nat.cast_add, Nat.cast_one] using hF2w
      simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le, hF2_def, Nat.cast_one]
      refine ⟨⟨trivial, hw1, by linarith only [hdiv0, hw1], by linarith only [hF2w']⟩, by push_cast; rfl⟩) (by simp [Expr.cost]; omega)
  simp only [setLocal]
  -- 10. Pre-sieve validity check into local 26 (ok)
  refine Ends.setToThen (1 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe]; exact hw1) (by simp [Expr.cost]; omega)
  simp only [setLocal]
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  let ok1 : ℕ := if Qp ≤ n then 1 else 0
  refine srEndsSeq (T1 := 12) (Q := fun σ => σ = ⟨frame [(n : ℤ), U, ab, bc, ac, out, fr, nn, H, B,
      eQ, q, halfQ, D, g, QS, Qp, R, F1, F2, 0, 0, 0, 0, 0, 0, ok1], μ⟩)
    (Ends.ite 8 (by simp [Cond.Safe, Expr.Safe]) (fun hlt => ?_) (fun hge => ?_) (by sr_cost))
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  · simp only [Cond.Holds, Expr.val, frame, List.getD_cons_zero, List.getD_cons_succ] at hlt
    have hok1 : ok1 = 0 := by dsimp [ok1]; rw [if_neg (by omega)]
    refine Ends.setTo (0 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe]; exact hw0) (by sr_cost)
    simp [setLocal, hok1]
  · simp only [Cond.Holds, Expr.val, frame, List.getD_cons_zero, List.getD_cons_succ] at hge
    have hok1 : ok1 = 1 := by dsimp [ok1]; rw [if_pos (by omega)]
    exact Ends.skip (by simp [hok1])
  rintro σ rfl
  let ok2 : ℕ := if Qp ≤ n ∧ QS ≤ n then 1 else 0
  refine srEndsSeq (T1 := 12) (Q := fun σ => σ = ⟨frame [(n : ℤ), U, ab, bc, ac, out, fr, nn, H, B,
      eQ, q, halfQ, D, g, QS, Qp, R, F1, F2, 0, 0, 0, 0, 0, 0, ok2], μ⟩)
    (Ends.ite 8 (by simp [Cond.Safe, Expr.Safe]) (fun hlt => ?_) (fun hge => ?_) (by sr_cost))
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  · simp only [Cond.Holds, Expr.val, frame, List.getD_cons_zero, List.getD_cons_succ] at hlt
    have hok2 : ok2 = 0 := by dsimp [ok2]; rw [if_neg (by omega)]
    refine Ends.setTo (0 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe]; exact hw0) (by sr_cost)
    simp [setLocal, hok2]
  · simp only [Cond.Holds, Expr.val, frame, List.getD_cons_zero, List.getD_cons_succ] at hge
    have hok2 : ok2 = ok1 := by dsimp [ok2, ok1]; by_cases h1 : Qp ≤ n <;> simp [h1, show QS ≤ n by omega]
    exact Ends.skip (by simp [hok2])
  rintro σ rfl
  let ok3 : ℕ := if Qp ≤ n ∧ QS ≤ n ∧ 2 * (2 * QS) * (2 * Qp) * (2 * Qp) ≤ q then 1 else 0
  refine srEndsSeq (T1 := 24) (Q := fun σ => σ = ⟨frame [(n : ℤ), U, ab, bc, ac, out, fr, nn, H, B,
      eQ, q, halfQ, D, g, QS, Qp, R, F1, F2, 0, 0, 0, 0, 0, 0, ok3], μ⟩)
    (Ends.ite 18 (by simp [Cond.Safe, Expr.Safe]; exact hw1) (fun heq => ?_) (fun hne => ?_) (by sr_cost))
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  · simp only [Cond.Holds, Expr.val, frame, List.getD_cons_zero, List.getD_cons_succ] at heq
    have hQle : Qp ≤ n ∧ QS ≤ n := by dsimp [ok2] at heq; split_ifs at heq with h' <;> [exact h'; omega]
    have h16n : 16 * QS * Qp * Qp ≤ 16 * n * n * n :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hQle.2) hQle.1) hQle.1
    have h16w : ((16 * QS * Qp * Qp : ℕ) : ℤ) ≤ lim.word :=
      le_trans (Nat.cast_le.2 h16n) (by omega)
    have hQp_pos : 1 ≤ Qp := by rw [hQp_eq]; exact Nat.mul_pos hQS_pos hg_pos
    have h16a : 16 * QS ≤ 16 * QS * Qp * Qp :=
      (Nat.le_mul_of_pos_right _ hQp_pos).trans (Nat.le_mul_of_pos_right _ hQp_pos)
    have h16b : 16 * QS * Qp ≤ 16 * QS * Qp * Qp := Nat.le_mul_of_pos_right _ hQp_pos
    have h16aw : ((16 * QS : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 h16a) h16w
    have h16bw : ((16 * QS * Qp : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 h16b) h16w
    refine Ends.ite 8 (by
      simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]
      have hp1 : (0 : ℤ) ≤ 16 * (QS : ℤ) * Qp := by positivity
      have hp2 : (0 : ℤ) ≤ 16 * (QS : ℤ) * Qp * Qp := by positivity
      push_cast at h16w h16aw h16bw ⊢
      refine ⟨trivial, ⟨⟨⟨hM_w 16 (by omega), trivial, by omega, by omega⟩,
        trivial, by linarith only [hp1, hw1], by omega⟩, trivial, by linarith only [hp2, hw1], by omega⟩⟩)
      (fun hlt => ?_) (fun hge => ?_) (by sr_cost)
    · simp only [Cond.Holds, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ] at hlt
      have h16eq : (((16 : ℕ) : ℤ) * (QS : ℤ) * Qp * Qp) = ((2 * (2 * QS) * (2 * Qp) * (2 * Qp) : ℕ) : ℤ) := by push_cast; ring
      have hok3 : ok3 = 0 := by
        dsimp [ok3]; refine if_neg fun h' => ?_
        have hqle : ((2 * (2 * QS) * (2 * Qp) * (2 * Qp) : ℕ) : ℤ) ≤ (q : ℤ) := Nat.cast_le.2 h'.2.2
        rw [h16eq] at hlt; linarith only [hlt, hqle]
      refine Ends.setTo (0 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe]; exact hw0) (by sr_cost)
      simp [setLocal, hok3]
    · simp only [Cond.Holds, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ] at hge
      have h16eq : (((16 : ℕ) : ℤ) * (QS : ℤ) * Qp * Qp) = ((2 * (2 * QS) * (2 * Qp) * (2 * Qp) : ℕ) : ℤ) := by push_cast; ring
      have hok3 : ok3 = 1 := by
        dsimp [ok3]; refine if_pos ⟨hQle.1, hQle.2, ?_⟩
        rw [h16eq] at hge
        have : ((2 * (2 * QS) * (2 * Qp) * (2 * Qp) : ℕ) : ℤ) ≤ (q : ℤ) := not_lt.1 hge
        exact Nat.cast_le.1 this
      exact Ends.skip (by simp [hok3, show ok2 = 1 by dsimp [ok2]; rw [if_pos hQle]])
  · simp only [Cond.Holds, Expr.val, frame, List.getD_cons_zero, List.getD_cons_succ] at hne
    have hnot : ¬ (Qp ≤ n ∧ QS ≤ n) := by intro h'; apply hne; dsimp [ok2]; rw [if_pos h']; rfl
    have hok3 : ok3 = 0 := by dsimp [ok3]; rw [if_neg (fun h' => hnot ⟨h'.1, h'.2.1⟩)]
    exact Ends.skip (by simp [hok3, show ok2 = 0 by dsimp [ok2]; rw [if_neg hnot]])
  rintro σ rfl
  -- 11-12. Sieve + 3 scans + final branch via sr2oMainSieve_meets
  let m := max (2 * QS) (2 * Qp)
  let sLen := (Sieve.primesBelow (2 * QS + 1)).length
  let iLo := (Sieve.primesBelow (g + 1)).length
  let iHi := (Sieve.primesBelow (2 * Qp + 1)).length
  let Tsieve := sieveTime (if ok3 = 1 then m else 0) + 3 * srScanLeT ((if ok3 = 1 then m else 0) + 1) + 200
  have hTsieve_le : Tsieve + 20 + (sr2oMainBranchT C0 TC TL TT n U + 20) ≤
      sr2oMainFuel C0 TC TL TT n U -
      (bitsTime (4 * U + 4) + (40 * B + 40) + (30 * B + 100) + (40 * B + 100) +
        (30 * B + 100) + (40 * B + 100) + (30 * halfQ + 100) + (30 * n + 100) + (30 * (2 * F1) + 100) + 600) := by
    by_cases hval : Sr2oValid C0 n H
    · have hok3_1 : ok3 = 1 := by dsimp [ok3]; rw [if_pos ⟨hval.1, hval.2.1, hval.2.2.1⟩]
      have hsLen_eq : sLen = ((Finset.Ioc 0 (2 * QS)).filter Nat.Prime).card := sr2oPrimesBelow_card_eq_Ioc _
      have hps_eq : iHi - iLo = ((Finset.Ioc g (2 * Qp)).filter Nat.Prime).card :=
        sr2oPrimesBelow_diff_eq_Ioc hg_le_2Qp
      unfold sr2oMainFuel sr2oFastMainT sr2oMainBranchT
      dsimp only
      rw [if_pos hval, if_pos hval]
      dsimp only [Tsieve]
      rw [if_pos hok3_1]
      rw [← hH_def, ← hg_def, ← hQS_def, ← hQp_def, ← hB_def, ← heQ_def, ← hhalfQ_def, ← hF1_def, ← hF2_def, ← hq_def, ← hnn_def, ← hR_def]
      rw [sr2oPrimesBelow_diff_eq_Ioc hg_le_2Qp, sr2oPrimesBelow_card_eq_Ioc]
      generalize sieveTime m = ts; generalize srScanLeT (m + 1) = tsc
      generalize bitsTime (4 * U + 4) = tb; generalize shiftTime n = tsh
      generalize srFastPathT nn R ((Finset.Ioc g (2 * Qp)).filter Nat.Prime).card
        ((Finset.Ioc 0 (2 * QS)).filter Nat.Prime).card (2 * QS)
        (8 * U + 16 + 2 * (2 * QS) * (2 * Qp) * (2 * Qp))
        ((Finset.range (4 * Qp * Qp + 1)).sup fun M => if 1 ≤ M then TC [n, M] else 0)
        (TL [n, q, 6 * F2])
        ((Finset.range (R * (R * (((Finset.Ioc 0 (2 * QS)).filter Nat.Prime).card *
          (2 * (2 * QS) * (nn * (6 * F2))))) + 1)).sup fun N => TT [n, N]) = tfp
      clear * -; omega
    · unfold sr2oMainFuel sr2oBruteMainT sr2oMainBranchT
      dsimp only
      rw [if_neg hval, if_neg hval]
      dsimp only [Tsieve]
      split_ifs with hok3_1
      · have hQle : Qp ≤ n ∧ QS ≤ n := by
          by_contra h'
          have h0 : ok3 = 0 := by dsimp [ok3]; rw [if_neg (fun hc => h' ⟨hc.1, hc.2.1⟩)]
          have : (0 : ℕ) = 1 := h0.symm.trans hok3_1; norm_num at this
        have hm_le : m ≤ 2 * n := max_le (Nat.mul_le_mul_left 2 hQle.2) (Nat.mul_le_mul_left 2 hQle.1)
        have hs1 : sieveTime m ≤ sieveTime (2 * n) := by
          unfold sieveTime
          exact Nat.add_le_add_right
            (Nat.mul_le_mul (Nat.mul_le_mul_left 15 hm_le) (Nat.add_le_add_right (Nat.log_mono_right hm_le) 5)) 35
        have hs2 : srScanLeT (m + 1) ≤ srScanLeT (2 * n + 1) := by unfold srScanLeT; linarith only [hm_le]
        rw [← hH_def, ← hg_def, ← hB_def, ← heQ_def, ← hhalfQ_def, ← hF1_def]
        generalize sieveTime m = ts1 at hs1 ⊢; generalize sieveTime (2 * n) = ts2 at hs1 ⊢
        generalize srScanLeT (m + 1) = tsc1 at hs2 ⊢; generalize srScanLeT (2 * n + 1) = tsc2 at hs2 ⊢
        generalize bitsTime (4 * U + 4) = tb; generalize shiftTime n = tsh; generalize srAeBruteT n = tbr
        clear * - hs1 hs2; omega
      · have hs1 : sieveTime 0 ≤ sieveTime (2 * n) := by unfold sieveTime; clear * -; omega
        have hs2 : srScanLeT 1 ≤ srScanLeT (2 * n + 1) := by unfold srScanLeT; clear * -; omega
        rw [← hH_def, ← hg_def, ← hB_def, ← heQ_def, ← hhalfQ_def, ← hF1_def]
        generalize sieveTime 0 = ts1 at hs1 ⊢; generalize sieveTime (2 * n) = ts2 at hs1 ⊢
        generalize srScanLeT 1 = tsc1 at hs2 ⊢; generalize srScanLeT (2 * n + 1) = tsc2 at hs2 ⊢
        generalize bitsTime (4 * U + 4) = tb; generalize shiftTime n = tsh; generalize srAeBruteT n = tbr
        clear * - hs1 hs2; omega
  exact (sr2oMainSieve_meets (Rext := Rext) hbase hCnt hLst hTal hbdC hbdL hbdT hpre hword_ok hcells_ok hsw hdepth_ok
    hQS_le_M hQp_le_word).mono
    (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, ← hH_def, ← hg_def, ← hQS_def, ← hQp_def, ← hq_def]
      dsimp only [Tsieve, ok3, m] at hTsieve_le
      generalize sr2oMainFuel C0 TC TL TT n U = tf at hTsieve_le ⊢
      generalize bitsTime (4 * U + 4) = tb at hTsieve_le ⊢
      generalize sieveTime (if (if Qp ≤ n ∧ QS ≤ n ∧ 2 * (2 * QS) * (2 * Qp) * (2 * Qp) ≤ q then 1 else 0) = 1 then max (2 * QS) (2 * Qp) else 0) = ts1 at hTsieve_le ⊢
      generalize srScanLeT ((if (if Qp ≤ n ∧ QS ≤ n ∧ 2 * (2 * QS) * (2 * Qp) * (2 * Qp) ≤ q then 1 else 0) = 1 then max (2 * QS) (2 * Qp) else 0) + 1) = ts2 at hTsieve_le ⊢
      generalize sr2oMainBranchT C0 TC TL TT n U = tbr at hTsieve_le ⊢
      clear * - hTsieve_le; omega)
    (fun _ h => h)

end Modular
end APSPResearch

end
end

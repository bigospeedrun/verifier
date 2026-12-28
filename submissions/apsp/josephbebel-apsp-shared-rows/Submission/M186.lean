module

public import Submission.M109
public import Submission.M117
public import Submission.M119
public import Submission.M126
public import Submission.M13
public import Submission.M130
public import Submission.M131
public import Submission.M132
public import Submission.M134
public import Submission.M139
public import Submission.M142
public import Submission.M149
public import Submission.M151
public import Submission.M160
public import Submission.M165
public import Submission.M166
public import Submission.M167
public import Submission.M169
public import Submission.M170
public import Submission.M171
public meta import Submission.M3
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Hub redesign, root moment: widths of the root layout (`ModSr2Hub2RootMomWd`)

Prefix `sr2h2mw`. At the root layout `lay = sr2hrdLay M n` (`B = nB` blocks of width
`bw = sr2hrtBw M`), with `p = srCert2.p`, `y = aff.y`, `t = aff.t`:

* `labS ≤ 2^{B·W(y)}` (`sr2h2mw_labS_le`, `bw ≥ 10^5`: no truncation of `rl`);
* `labT ≤ 2^{B·W(t)}` (`sr2h2mw_labT_le`);
* `srcW ≤ 2^{B·bw·(1−p)}` (`sr2h2mw_srcW_le`: the fixed and omitted source rates sum to
  `0.67250347 ≤ 1 − p − y = 0.67250348`);
* `tgtW ≤ 2^{B·bw}` (`sr2h2mw_tgtW_le`: `t + fT + oT` rates `≈ 0.99996 ≤ 1`);
* `CR0·labT ≤ numR + tgtW` (`sr2h2mw_CR0_le`) and the source analogue
  `CJ0'·labS ≤ (numJ/nP + 1)(nP + srcW)` (`sr2h2mw_CJ0_le`), for any layout.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Site sums -/

theorem sr2h2mw_sites_le (bw : ℕ) (sites : List (ℕ × ℚ)) (c : ℕ → ℕ)
    (h : ∀ s ∈ sites, 0 ≤ s.2) :
    (((sites.map fun s => sr2lakrW bw s.2 * c s.1).sum : ℕ) : ℚ) ≤
      bw * (sites.map fun s => s.2 * (c s.1 : ℚ)).sum := by
  induction sites with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons]
    push_cast
    have h1 := sr2hrnn_W_le bw (h s (List.mem_cons_self ..))
    have h2 := ih fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
    push_cast at h2
    have h3 : (sr2lakrW bw s.2 : ℚ) * (c s.1 : ℚ) ≤ (bw * s.2) * (c s.1 : ℚ) :=
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    nlinarith

theorem sr2h2mw_compl (bw : ℕ) (sites : List (ℕ × ℚ)) :
    (sites.map fun s => sr2lakrW bw s.2 * (17 - Sr2lakTy.pop s.1)).sum +
        (sites.map fun s => sr2lakrW bw s.2 * Sr2lakTy.pop s.1).sum =
      17 * (sites.map fun s => sr2lakrW bw s.2).sum := by
  induction sites with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hp := sr2lalp_pop_le s.1
    have e : sr2lakrW bw s.2 * (17 - Sr2lakTy.pop s.1) + sr2lakrW bw s.2 * Sr2lakTy.pop s.1 =
        17 * sr2lakrW bw s.2 := by
      rw [← mul_add, Nat.sub_add_cancel hp, mul_comm]
    nlinarith

/-- `fS` and `oS` of a mask list as site sums. -/
theorem sr2h2mw_pop_eq (bw : ℕ) (sites : List (ℕ × ℚ)) :
    ((sr2lakrMasks bw sites).map Sr2lakTy.pop).sum =
      (sites.map fun s => sr2lakrW bw s.2 * Sr2lakTy.pop s.1).sum :=
  sr2hrnn_pop_masks bw sites

/-- `17·|masks| − pop` as a site sum. -/
theorem sr2h2mw_cpop_eq (bw : ℕ) (sites : List (ℕ × ℚ)) :
    17 * (sr2lakrMasks bw sites).length - ((sr2lakrMasks bw sites).map Sr2lakTy.pop).sum =
      (sites.map fun s => sr2lakrW bw s.2 * (17 - Sr2lakTy.pop s.1)).sum := by
  rw [sr2h2mw_pop_eq, sr2lakry_masks_len]
  have := sr2h2mw_compl bw sites
  omega

/-! ## Rates of the root template -/

section Rates

variable (M : ℕ)

theorem sr2h2mw_ty_fS : (sr2hrtTy M).fS =
    (srCert2Primary.aff.F.sites.map fun s =>
      sr2lakrW (sr2hrtBw M) s.2 * Sr2lakTy.pop s.1).sum :=
  sr2h2mw_pop_eq _ _

theorem sr2h2mw_ty_oS : (sr2hrtTy M).oS =
    (srCert2Primary.aff.O.sites.map fun s =>
      sr2lakrW (sr2hrtBw M) s.2 * Sr2lakTy.pop s.1).sum :=
  sr2h2mw_pop_eq _ _

theorem sr2h2mw_ty_fT : (sr2hrtTy M).fT =
    (srCert2Primary.aff.F.sites.map fun s =>
      sr2lakrW (sr2hrtBw M) s.2 * (17 - Sr2lakTy.pop s.1)).sum :=
  sr2h2mw_cpop_eq _ _

theorem sr2h2mw_ty_oT : (sr2hrtTy M).oT =
    (srCert2Primary.aff.O.sites.map fun s =>
      sr2lakrW (sr2hrtBw M) s.2 * (17 - Sr2lakTy.pop s.1)).sum :=
  sr2h2mw_cpop_eq _ _

private theorem sr2h2mw_pops : Sr2lakTy.pop 2973 = 8 ∧ Sr2lakTy.pop 12271 = 12 ∧
    Sr2lakTy.pop 14079 = 12 ∧ Sr2lakTy.pop 24063 = 13 ∧ Sr2lakTy.pop 24543 = 13 ∧
    Sr2lakTy.pop 28671 = 14 ∧ Sr2lakTy.pop 339 = 5 ∧ Sr2lakTy.pop 295 = 5 ∧
    Sr2lakTy.pop 355 = 5 ∧ Sr2lakTy.pop 1175 = 6 ∧ Sr2lakTy.pop 1239 = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Source rates: `W(y) + fS + oS ≤ bw·(1 − p)`. -/
theorem sr2h2mw_src_rate :
    ((sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y + (sr2hrtTy M).fS + (sr2hrtTy M).oS : ℕ) : ℚ) ≤
      sr2hrtBw M * (1 - srCert2.p) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, q1, q2, q3, q4, q5⟩ := sr2h2mw_pops
  have hF := sr2h2mw_sites_le (sr2hrtBw M) srCert2Primary.aff.F.sites Sr2lakTy.pop
    (by intro s hs; simp only [srCert2Primary, List.mem_cons, List.not_mem_nil] at hs
        rcases hs with h | h | h | h | h | h | h <;> (try subst h) <;> norm_num at *)
  have hO := sr2h2mw_sites_le (sr2hrtBw M) srCert2Primary.aff.O.sites Sr2lakTy.pop
    (by intro s hs; simp only [srCert2Primary, List.mem_cons, List.not_mem_nil] at hs
        rcases hs with h | h | h | h | h | h <;> (try subst h) <;> norm_num at *)
  have hy := sr2hrnn_W_le (sr2hrtBw M) (q := srCert2Primary.aff.y) (by norm_num [srCert2Primary])
  rw [sr2h2mw_ty_fS, sr2h2mw_ty_oS]
  push_cast
  have e1 : (srCert2Primary.aff.F.sites.map fun s => s.2 * (Sr2lakTy.pop s.1 : ℚ)).sum =
      2855318238705563 / 10000000000000000 := by
    simp only [srCert2Primary, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p1, p2, p3,
      p4, p5, p6]
    norm_num
  have e2 : (srCert2Primary.aff.O.sites.map fun s => s.2 * (Sr2lakTy.pop s.1 : ℚ)).sum =
      1931749219607223 / 5000000000000000 := by
    simp only [srCert2Primary, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, q1, q2, q3,
      q4, q5]
    norm_num
  rw [e1] at hF; rw [e2] at hO
  have hb : (0 : ℚ) ≤ sr2hrtBw M := Nat.cast_nonneg _
  have hy' : (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y : ℚ) ≤ sr2hrtBw M * (20647941 / 2500000000) := by
    simpa [srCert2Primary] using hy
  have hp : (1 - srCert2.p : ℚ) = 1 - 799647887 / 2500000000 := by
    norm_num [srCert2]
  rw [hp]
  push_cast at hF hO
  nlinarith

/-- Target rates: `W(t) + fT + oT ≤ bw`. -/
theorem sr2h2mw_tgt_rate :
    ((sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t + (sr2hrtTy M).fT + (sr2hrtTy M).oT : ℕ) : ℚ) ≤
      sr2hrtBw M := by
  obtain ⟨p1, p2, p3, p4, p5, p6, q1, q2, q3, q4, q5⟩ := sr2h2mw_pops
  have hF := sr2h2mw_sites_le (sr2hrtBw M) srCert2Primary.aff.F.sites (fun m => 17 - Sr2lakTy.pop m)
    (by intro s hs; simp only [srCert2Primary, List.mem_cons, List.not_mem_nil] at hs
        rcases hs with h | h | h | h | h | h | h <;> (try subst h) <;> norm_num at *)
  have hO := sr2h2mw_sites_le (sr2hrtBw M) srCert2Primary.aff.O.sites (fun m => 17 - Sr2lakTy.pop m)
    (by intro s hs; simp only [srCert2Primary, List.mem_cons, List.not_mem_nil] at hs
        rcases hs with h | h | h | h | h | h <;> (try subst h) <;> norm_num at *)
  have ht := sr2hrnn_W_le (sr2hrtBw M) (q := srCert2Primary.aff.t) (by norm_num [srCert2Primary])
  rw [sr2h2mw_ty_fT, sr2h2mw_ty_oT]
  push_cast
  have e1 : (srCert2Primary.aff.F.sites.map fun s => s.2 * ((17 - Sr2lakTy.pop s.1 : ℕ) : ℚ)).sum =
      473774319767223 / 5000000000000000 := by
    simp only [srCert2Primary, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p1, p2, p3,
      p4, p5, p6]
    norm_num
  have e2 : (srCert2Primary.aff.O.sites.map fun s => s.2 * ((17 - Sr2lakTy.pop s.1 : ℕ) : ℚ)).sum =
      4511250770192777 / 5000000000000000 := by
    simp only [srCert2Primary, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, q1, q2, q3,
      q4, q5]
    norm_num
  have hb : (0 : ℚ) ≤ sr2hrtBw M := Nat.cast_nonneg _
  have ht' : (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t : ℚ) ≤ sr2hrtBw M * (2994981 / 1000000000) := by
    simpa [srCert2Primary] using ht
  rw [e1] at hF; rw [e2] at hO
  push_cast at hF hO
  linarith

/-- **No truncation of the spare label bits**: `ap + ⌈log₂ 17^{sp}⌉ ≤ W(y)` (`bw ≥ 10^5`). -/
theorem sr2h2mw_ap_clog (hbw : 10 ^ 5 ≤ sr2hrtBw M) :
    (sr2hrtTy M).ap + Nat.clog 2 (17 ^ (sr2hrtTy M).sp) ≤
      sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y := by
  set bw := sr2hrtBw M
  set kx := srCert2Primary.aff.k - srCert2Primary.aff.y - srCert2Primary.aff.t -
    srCert2Primary.aff.z
  obtain ⟨hd1, -⟩ := sr2hrnq_dX M
  have hsd := sr2hrnn_sp_dX M
  have hnJ := sr2hrnn_nJ_le M
  -- 17^sp · 2^{W(kx)} ≤ 2^{W(xf) + 5}
  have h1 : 17 ^ (sr2hrtTy M).sp * 2 ^ sr2lakrW bw kx ≤ 2 ^ (sr2lakrW bw srCert2Primary.aff.xf + 5) := by
    calc 17 ^ (sr2hrtTy M).sp * 2 ^ sr2lakrW bw kx ≤ 17 ^ (sr2hrtTy M).sp * (32 * 17 ^ sr2hrtDXb M) :=
          Nat.mul_le_mul_left _ hd1
      _ = 32 * 17 ^ (sr2hrtTy M).nJ := by rw [← hsd, pow_add]; ring
      _ ≤ 32 * 2 ^ sr2lakrW bw srCert2Primary.aff.xf := Nat.mul_le_mul_left _ hnJ
      _ = _ := by rw [pow_add]; ring
  -- rates
  have hW := fun q (hq : (0 : ℚ) ≤ q) => sr2hrnq_W_bds M q hq
  have hkx0 : (0 : ℚ) ≤ kx := by simp only [kx]; norm_num [srCert2Primary]
  have hle : sr2lakrW bw kx ≤ sr2lakrW bw srCert2Primary.aff.xf + 5 := by
    have : 2 ^ sr2lakrW bw kx ≤ 2 ^ (sr2lakrW bw srCert2Primary.aff.xf + 5) :=
      le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h1
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  have h2 : 17 ^ (sr2hrtTy M).sp ≤ 2 ^ (sr2lakrW bw srCert2Primary.aff.xf + 5 - sr2lakrW bw kx) := by
    have e : 2 ^ (sr2lakrW bw srCert2Primary.aff.xf + 5) =
        2 ^ (sr2lakrW bw srCert2Primary.aff.xf + 5 - sr2lakrW bw kx) * 2 ^ sr2lakrW bw kx := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [e] at h1
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  have hc : Nat.clog 2 (17 ^ (sr2hrtTy M).sp) ≤
      sr2lakrW bw srCert2Primary.aff.xf + 5 - sr2lakrW bw kx :=
    Nat.clog_le_of_le_pow h2
  have hap : (sr2hrtTy M).ap = sr2lakrW bw srCert2Primary.aff.vy := rfl
  have a1 := (hW srCert2Primary.aff.vy (by norm_num [srCert2Primary])).2
  have a2 := (hW srCert2Primary.aff.xf (by norm_num [srCert2Primary])).2
  have a3 := (hW kx hkx0).1
  have a4 := (hW srCert2Primary.aff.y (by norm_num [srCert2Primary])).1
  have hb : (10 ^ 5 : ℚ) ≤ bw := by exact_mod_cast hbw
  have key : (sr2lakrW bw srCert2Primary.aff.vy : ℚ) + sr2lakrW bw srCert2Primary.aff.xf + 5 -
      sr2lakrW bw kx ≤ sr2lakrW bw srCert2Primary.aff.y := by
    simp only [sr2hrnqW, kx] at a1 a2 a3 a4 ⊢
    simp only [srCert2Primary] at a1 a2 a3 a4 ⊢
    norm_num at a1 a2 a3 a4 ⊢
    linarith
  have key' : sr2lakrW bw srCert2Primary.aff.vy + (sr2lakrW bw srCert2Primary.aff.xf + 5 -
      sr2lakrW bw kx) ≤ sr2lakrW bw srCert2Primary.aff.y := by
    have : ((sr2lakrW bw srCert2Primary.aff.vy + (sr2lakrW bw srCert2Primary.aff.xf + 5 -
        sr2lakrW bw kx) : ℕ) : ℚ) ≤ sr2lakrW bw srCert2Primary.aff.y := by
      rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; linarith
    exact_mod_cast this
  rw [hap]; omega

end Rates

/-! ## The layout ranges -/

section Lay

variable (M n : ℕ)

theorem sr2h2mw_labS_le (hbw : 10 ^ 5 ≤ sr2hrtBw M) :
    (sr2hrdLay M n).labS ≤ 2 ^ (sr2hplNB M n * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y) := by
  unfold Sr2lakLay.labS Sr2lakLay.AP Sr2lakLay.SP Sr2lakLay.RL
  rw [sr2hrnq_tot, sr2hrnq_tot, sr2hrnq_tot]
  set B := sr2hplNB M n
  have hc := sr2h2mw_ap_clog M hbw
  have hrl : (sr2hrtTy M).rl = sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y - (sr2hrtTy M).ap -
      Nat.clog 2 (17 ^ (sr2hrtTy M).sp) := rfl
  have h17 : 17 ^ (sr2hrtTy M).sp ≤ 2 ^ Nat.clog 2 (17 ^ (sr2hrtTy M).sp) :=
    Nat.le_pow_clog (by norm_num) _
  have e : 2 ^ (B * (sr2hrtTy M).ap) * 17 ^ (B * (sr2hrtTy M).sp) * 2 ^ (B * (sr2hrtTy M).rl) =
      (2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).rl) * 17 ^ (sr2hrtTy M).sp) ^ B := by
    ring
  rw [e, pow_mul']
  apply Nat.pow_le_pow_left
  calc 2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).rl) * 17 ^ (sr2hrtTy M).sp
      ≤ 2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).rl) * 2 ^ Nat.clog 2 (17 ^ (sr2hrtTy M).sp) :=
        Nat.mul_le_mul_left _ h17
    _ = 2 ^ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y := by
        rw [← pow_add]; congr 1; omega

theorem sr2h2mw_labT_le :
    (sr2hrdLay M n).labT ≤ 2 ^ (sr2hplNB M n * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t) := by
  unfold Sr2lakLay.labT Sr2lakLay.TP Sr2lakLay.RT
  rw [sr2hrnq_tot, sr2hrnq_tot, ← pow_add, ← mul_add]
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.mul_le_mul_left
  have htp : (sr2hrtTy M).tp ≤ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t :=
    sr2hrnn_W_mono _ (by norm_num [srCert2Primary])
  have hrt : (sr2hrtTy M).rt = sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t - (sr2hrtTy M).tp := rfl
  omega

/-- `srcW ≤ 2^{B·bw·(1−p)}`. -/
theorem sr2h2mw_srcW_le (hbw : 10 ^ 5 ≤ sr2hrtBw M) :
    ((sr2hrdLay M n).srcW : ℝ) ≤
      (2 : ℝ) ^ (((sr2hplNB M n * sr2hrtBw M : ℕ) : ℝ) * ((1 - srCert2.p : ℚ) : ℝ)) := by
  have hS := sr2h2mw_labS_le M n hbw
  set B := sr2hplNB M n
  have hu : (sr2hrtTy M).uS = sr2lakrW (sr2hrtBw M) (1 - srCert2.p) -
      sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y - (sr2hrtTy M).fS - (sr2hrtTy M).oS := rfl
  have hr := sr2h2mw_src_rate M
  have h1 : (sr2hrdLay M n).srcW ≤ 2 ^ (B * max (sr2lakrW (sr2hrtBw M) (1 - srCert2.p))
      (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y + (sr2hrtTy M).fS + (sr2hrtTy M).oS)) := by
    unfold Sr2lakLay.srcW Sr2lakLay.US Sr2lakLay.OS Sr2lakLay.FS
    rw [sr2hrnq_tot, sr2hrnq_tot, sr2hrnq_tot]
    calc 2 ^ (B * (sr2hrtTy M).uS) * 2 ^ (B * (sr2hrtTy M).oS) * 2 ^ (B * (sr2hrtTy M).fS) *
          (sr2hrdLay M n).labS
        ≤ 2 ^ (B * (sr2hrtTy M).uS) * 2 ^ (B * (sr2hrtTy M).oS) * 2 ^ (B * (sr2hrtTy M).fS) *
          2 ^ (B * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y) := Nat.mul_le_mul_left _ hS
      _ = 2 ^ (B * ((sr2hrtTy M).uS + (sr2hrtTy M).oS + (sr2hrtTy M).fS +
            sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y)) := by
          rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ ≤ _ := by
          apply Nat.pow_le_pow_right (by norm_num)
          apply Nat.mul_le_mul_left
          rw [hu]; omega
  set mx := max (sr2lakrW (sr2hrtBw M) (1 - srCert2.p))
      (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y + (sr2hrtTy M).fS + (sr2hrtTy M).oS) with hmx
  have hw := sr2hrnn_W_le (sr2hrtBw M) (q := 1 - srCert2.p) (by norm_num [srCert2])
  have hm : (mx : ℚ) ≤ sr2hrtBw M * (1 - srCert2.p) := by
    rw [hmx, Nat.cast_max]; exact max_le hw hr
  have hmR : (mx : ℝ) ≤ (sr2hrtBw M : ℝ) * ((1 - srCert2.p : ℚ) : ℝ) := by
    have : ((mx : ℚ) : ℝ) ≤ ((sr2hrtBw M * (1 - srCert2.p) : ℚ) : ℝ) := by exact_mod_cast hm
    push_cast at this ⊢; exact this
  have h2 : ((B * mx : ℕ) : ℝ) ≤ ((B * sr2hrtBw M : ℕ) : ℝ) * ((1 - srCert2.p : ℚ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmR (Nat.cast_nonneg _)
  calc ((sr2hrdLay M n).srcW : ℝ) ≤ (((2 ^ (B * mx) : ℕ)) : ℝ) := by exact_mod_cast h1
    _ = (2 : ℝ) ^ (((B * mx : ℕ) : ℝ)) := by rw [Real.rpow_natCast]; push_cast; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2

/-- `tgtW ≤ 2^{B·bw}`. -/
theorem sr2h2mw_tgtW_le :
    (sr2hrdLay M n).tgtW ≤ 2 ^ (sr2hplNB M n * sr2hrtBw M) := by
  have hT := sr2h2mw_labT_le M n
  set B := sr2hplNB M n
  have hu : (sr2hrtTy M).uT = sr2lakrW (sr2hrtBw M) 1 - sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t -
      (sr2hrtTy M).fT - (sr2hrtTy M).oT := rfl
  have hr : sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t + (sr2hrtTy M).fT + (sr2hrtTy M).oT ≤
      sr2hrtBw M := by exact_mod_cast sr2h2mw_tgt_rate M
  have hw1 : sr2lakrW (sr2hrtBw M) 1 = sr2hrtBw M := by
    unfold sr2lakrW; simp
  unfold Sr2lakLay.tgtW Sr2lakLay.UT Sr2lakLay.OT Sr2lakLay.FT
  rw [sr2hrnq_tot, sr2hrnq_tot, sr2hrnq_tot]
  calc 2 ^ (B * (sr2hrtTy M).uT) * 2 ^ (B * (sr2hrtTy M).oT) * 2 ^ (B * (sr2hrtTy M).fT) *
        (sr2hrdLay M n).labT
      ≤ 2 ^ (B * (sr2hrtTy M).uT) * 2 ^ (B * (sr2hrtTy M).oT) * 2 ^ (B * (sr2hrtTy M).fT) *
        2 ^ (B * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t) := Nat.mul_le_mul_left _ hT
    _ = 2 ^ (B * ((sr2hrtTy M).uT + (sr2hrtTy M).oT + (sr2hrtTy M).fT +
          sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t)) := by
        rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
    _ ≤ _ := by
        apply Nat.pow_le_pow_right (by norm_num)
        apply Nat.mul_le_mul_left
        rw [hu, hw1]; omega

end Lay

/-! ## The tuple constants times the label ranges (any layout) -/

theorem sr2h2mw_CR0_le (lay : Sr2lakLay) (numR : ℕ) :
    ((sr2latuCR0 lay numR : ℕ) : ℝ) * (lay.labT : ℝ) ≤ (numR : ℝ) + (lay.tgtW : ℝ) := by
  have htW : 0 < lay.tgtW := by
    unfold Sr2lakLay.tgtW Sr2lakLay.labT; positivity
  have e : ((sr2latuCR0 lay numR : ℕ) : ℝ) * (lay.labT : ℝ) =
      ((numR / lay.tgtW + 1 : ℕ) : ℝ) * (lay.tgtW : ℝ) := by
    unfold sr2latuCR0 sr2lagNOvT Sr2lakLay.tgtW
    push_cast; ring
  rw [e]
  have h1 : ((numR / lay.tgtW : ℕ) : ℝ) ≤ (numR : ℝ) / lay.tgtW := Nat.cast_div_le
  have h2 : (0 : ℝ) < lay.tgtW := by exact_mod_cast htW
  push_cast
  rw [add_mul, one_mul]
  have : ((numR / lay.tgtW : ℕ) : ℝ) * lay.tgtW ≤ numR := by
    calc ((numR / lay.tgtW : ℕ) : ℝ) * lay.tgtW ≤ (numR : ℝ) / lay.tgtW * lay.tgtW :=
          mul_le_mul_of_nonneg_right h1 h2.le
      _ = numR := by field_simp
  linarith

theorem sr2h2mw_CJ0_le (lay : Sr2lakLay) (numJ nP : ℕ) :
    (((numJ / nP + 1) * (2 ^ lay.US * sr2lagNOvS lay nP) * 2 ^ (lay.FS + lay.OS) : ℕ) : ℝ) *
        (lay.labS : ℝ) ≤ ((numJ / nP + 1 : ℕ) : ℝ) * ((nP : ℝ) + (lay.srcW : ℝ)) := by
  have hsW : 0 < lay.srcW := by
    unfold Sr2lakLay.srcW Sr2lakLay.labS; positivity
  have e : (((numJ / nP + 1) * (2 ^ lay.US * sr2lagNOvS lay nP) * 2 ^ (lay.FS + lay.OS) : ℕ) : ℝ) *
        (lay.labS : ℝ) = ((numJ / nP + 1 : ℕ) : ℝ) * (((nP / lay.srcW + 1 : ℕ) : ℝ) * lay.srcW) := by
    unfold sr2lagNOvS Sr2lakLay.srcW
    push_cast; ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h1 : ((nP / lay.srcW : ℕ) : ℝ) ≤ (nP : ℝ) / lay.srcW := Nat.cast_div_le
  have h2 : (0 : ℝ) < lay.srcW := by exact_mod_cast hsW
  push_cast
  rw [add_mul, one_mul]
  have : ((nP / lay.srcW : ℕ) : ℝ) * lay.srcW ≤ nP := by
    calc ((nP / lay.srcW : ℕ) : ℝ) * lay.srcW ≤ (nP : ℝ) / lay.srcW * lay.srcW :=
          mul_le_mul_of_nonneg_right h1 h2.le
      _ = nP := by field_simp
  linarith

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
# W16(a) affine kind RAM, pe engine: the PI and X RAM contracts (`ModSr2LayAffineKindRamQEN`)

Prefix `sr2lakqen`. This file proves `sr2lakqi_proc_done` and `sr2lakqx_proc_done`
(`Sr2lakqProc` for the PI and X tests). The procedures come from `sr2lakqep_pi_meets` and
`sr2lakqep_x_meets` (ModSr2LayAffineKindRamQEP).

* Sizes. Every dimension the procedures read (`dZ, RHO, dX, mF ≤ t`, `dIn ≤ 7t`,
  `OffP ≤ t²`) is at most `t = Wc · nB`, and `nB ≤ nb · Bc(η) · (log₂ N + 1)` holds for every
  `η > 0` (`sr2lakrv_ns_le`). The word `2^{27 t} + Rc + 400 (t+1)² + 2^22` is therefore polynomial
  in `N`, with `Rc = 272 · Wc!` bounding `rad`.
* Time. `T ≤ (2300 + 30 Rc) · 17^d · Sz²`, and `17^d ≤ NTb` because `labS, labT ≥ 1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSectionVars false

/-! ## 1. Arithmetic -/

/-- The word of a size `t`. -/
def sr2lakqenWd (Rc t : ℕ) : ℕ := 2 ^ (27 * t) + Rc + 400 * (t + 1) ^ 2 + 2 ^ 22

theorem sr2lakqen_wb {d R B St rad Rc t w : ℕ} (hd : d ≤ t) (hR : R ≤ t) (hB : B ≤ t * t + t)
    (hSt : St ≤ 7 * t) (hrad : rad ≤ Rc) (hw : w + 1 ≤ 2 ^ 22) :
    17 ^ d * (w + 1) ^ R + rad + 300 * d + B + R * St + R + 300 ≤ sr2lakqenWd Rc t := by
  unfold sr2lakqenWd
  have h1 : 17 ^ d * (w + 1) ^ R ≤ 2 ^ (27 * t) := by
    calc 17 ^ d * (w + 1) ^ R ≤ 32 ^ t * (2 ^ 22) ^ t :=
          Nat.mul_le_mul ((Nat.pow_le_pow_left (by norm_num) d).trans
            (Nat.pow_le_pow_right (by norm_num) hd))
            ((Nat.pow_le_pow_left hw R).trans (Nat.pow_le_pow_right (by positivity) hR))
      _ = 2 ^ (27 * t) := by
          rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  have h2 : R * St ≤ t * (7 * t) := Nat.mul_le_mul hR hSt
  have h3 : (t + 1) ^ 2 = t * t + 2 * t + 1 := by ring
  nlinarith

/-- The time constant. -/
def sr2lakqenC (Rc : ℕ) : ℕ := 2300 + 30 * Rc

theorem sr2lakqen_T_le {tp d R rad Rc Z Q : ℕ} (htp : tp ≤ 210) (hd : d ≤ Z) (hR : R ≤ Z)
    (hZ : 1 ≤ Z) (hrad : rad ≤ Rc) (hQ : 17 ^ d ≤ Q) :
    sr2lakqepT tp d R rad ≤ sr2lakqenC Rc * (Q + 1) * Z ^ 2 := by
  unfold sr2lakqepT sr2lakqeT sr2lakqeTB sr2lakqeTR sr2lakqenC
  set E := 17 ^ d with hE
  have hE1 : 1 ≤ E := Nat.one_le_pow _ _ (by norm_num)
  have hZZ : 1 ≤ Z * Z := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hdZ : d ≤ Z * Z := hd.trans (Nat.le_mul_of_pos_left _ hZ)
  have hRZ : R ≤ Z * Z := hR.trans (Nat.le_mul_of_pos_left _ hZ)
  have hRd : R * d ≤ Z * Z := Nat.mul_le_mul hR hd
  have hRdr : R * (d * (800 + 30 * rad)) ≤ Z * Z * (800 + 30 * Rc) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul hRd (by omega)
  have hin : 100 + 130 * d + R * (300 + d * (800 + 30 * rad) + 30) + 30 ≤
      (1390 + 30 * Rc) * (Z * Z) := by
    have : R * (300 + d * (800 + 30 * rad) + 30) = 330 * R + R * (d * (800 + 30 * rad)) := by ring
    rw [this]; nlinarith
  have hm : (E - 1) * (100 + 130 * d + R * (300 + d * (800 + 30 * rad) + 30) + 30) ≤
      E * ((1390 + 30 * Rc) * (Z * Z)) :=
    Nat.mul_le_mul (Nat.sub_le _ _) hin
  have hEQ : E ≤ Q + 1 := by omega
  have hc : 50 + (tp + (140 + 110 * d + (30 + 0))) + 10 ≤ 900 * (Z * Z) := by omega
  calc _ ≤ 900 * (Z * Z) + E * ((1390 + 30 * Rc) * (Z * Z)) := by
        have := hm; omega
    _ ≤ 900 * (E * (Z * Z)) + E * ((1390 + 30 * Rc) * (Z * Z)) := by
        have : Z * Z ≤ E * (Z * Z) := Nat.le_mul_of_pos_left _ hE1
        omega
    _ = (2290 + 30 * Rc) * E * (Z * Z) := by ring
    _ ≤ (2300 + 30 * Rc) * (Q + 1) * Z ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hEQ) le_rfl

/-! ## 2. Sizes at the recipe layout -/

section Sz

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

/-- `Rc = 272 · Wc!`. -/
noncomputable def sr2lakqenRc (L : Sr2LaySpec) (n : ℕ) : ℕ := 272 * Nat.factorial (sr2lakzwWc L n)

/-- The size bound `t(N) = Wc · nb · Bc(η) · (log₂ N + 1)`. -/
noncomputable def sr2lakqenTN (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) : ℕ :=
  sr2lakzwWc L n * (L.nb * sr2lakrvB (sr2lakrvBc L n η) N)

structure Sr2lakqenSz (lay : Sr2lakLay) (t : ℕ) : Prop where
  dX : lay.dX ≤ t
  dZ : lay.dZ ≤ t
  mF : lay.mF ≤ t
  rho : lay.RHO ≤ t
  dIn : lay.dIn ≤ 7 * t
  offP : sr2lagOffP lay ≤ t * t

include hk hL in
theorem sr2lakqen_sz {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    Sr2lakqenSz (sr2lakLay L n η N es) (sr2lakqenTN L n η N) := by
  set lay := sr2lakLay L n η N es with hlay
  set W := sr2lakzwWc L n
  set T := W * lay.nB with hT
  have hge := sr2lakzw_Wc_ge L n
  have tl : ∀ f : Sr2lakTy → ℕ, (∀ j : Fin L.nb, f (sr2lakTy L n j) ≤ W) → lay.tot f ≤ T :=
    fun f hf => sr2lakzw_tot_le L n η N es f hf
  have hmF : lay.mF ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hSP : lay.SP ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hAP : lay.AP ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hRL : lay.RL ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hTP : lay.TP ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hRT : lay.RT ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hRHO : lay.RHO ≤ T := tl _ fun j => by
    have := hge j; unfold sr2lakzwWt at this; show (sr2lakTy L n j).rho ≤ W; omega
  have hdX : lay.dX ≤ T := sr2lakzw_blk_le L n η N es (sr2lakDXk L n) fun j => by
    have := hge j; omega
  have hdZ : lay.dZ ≤ T := sr2lakzw_blk_le L n η N es (sr2lakDZk L n) fun j => by
    have := hge j; omega
  have hdIn : lay.dIn ≤ 7 * T := by unfold Sr2lakLay.dIn; omega
  have hnB : lay.nB ≤ L.nb * sr2lakrvB (sr2lakrvBc L n η) N := by
    rw [hlay, sr2lakzw_nB_eq]
    calc ∑ j : Fin L.nb, sr2lakNs L n η N es j ≤ ∑ _j : Fin L.nb, sr2lakrvB (sr2lakrvBc L n η) N :=
          Finset.sum_le_sum fun j _ => sr2lakrv_ns_le hk hL n hη.le hdom j
      _ = _ := by simp
  have hTt : T ≤ sr2lakqenTN L n η N := Nat.mul_le_mul_left _ hnB
  refine ⟨hdX.trans hTt, hdZ.trans hTt, hmF.trans hTt, hRHO.trans hTt, hdIn.trans (by omega), ?_⟩
  unfold sr2lagOffP
  exact Nat.mul_le_mul (hmF.trans hTt) (hdX.trans hTt)

theorem sr2lakqen_ntb (lay : Sr2lakLay) : 17 ^ lay.dZ ≤ sr2lagNTb lay ∧ 17 ^ lay.dX ≤ sr2lagNTb lay := by
  have hS := sr2lalb_labS_pos lay
  have hT := sr2lalb_labT_pos lay
  have h1 : 1 ≤ 17 ^ lay.dX := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 1 ≤ 17 ^ lay.dZ := Nat.one_le_pow _ _ (by norm_num)
  unfold sr2lagNTb
  constructor
  · apply Nat.le_mul_of_pos_left; positivity
  · calc 17 ^ lay.dX ≤ lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX := by
          apply Nat.le_mul_of_pos_left; positivity
      _ ≤ _ := by apply Nat.le_mul_of_pos_right; positivity

/-! ## 3. The need -/

/-- The need of the PI/X procedures. -/
noncomputable def sr2lakqenNeed (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (ps : List ℕ) : Need :=
  ⟨sr2lakqenWd (sr2lakqenRc L n) (sr2lakqenTN L n η (ps.getD 0 0)),
    40 + sr2lakqenTN L n η (ps.getD 0 0), 1⟩

theorem sr2lakqen_need_poly (L : Sr2LaySpec) (n : ℕ) (η : ℚ) : PolyNeedN (sr2lakqenNeed L n η) := by
  have e : ∀ N, sr2lakqenTN L n η N =
      (sr2lakzwWc L n * L.nb * sr2lakrvBc L n η) * (Nat.log2 N + 1) := fun N => by
    unfold sr2lakqenTN sr2lakrvB; ring
  set a := sr2lakzwWc L n * L.nb * sr2lakrvBc L n η
  have hT : Sr2lakrvPB fun N => sr2lakqenTN L n η N := by
    simp only [e]; exact sr2lakrv_pb_mul (sr2lakrv_pb_const a) sr2lakrv_pb_log
  refine sr2lakrv_polyNeedN (f := fun N => ⟨sr2lakqenWd (sr2lakqenRc L n) (sr2lakqenTN L n η N),
    40 + sr2lakqenTN L n η N, 1⟩) (fun ps => rfl) ?_ ?_ (sr2lakrv_pb_const 1)
  · show Sr2lakrvPB fun N => 2 ^ (27 * sr2lakqenTN L n η N) + sr2lakqenRc L n +
      400 * (sr2lakqenTN L n η N + 1) ^ 2 + 2 ^ 22
    simp only [e, ← mul_assoc]
    refine sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_exp _)
      (sr2lakrv_pb_const _)) (sr2lakrv_pb_mul (sr2lakrv_pb_const 400) (sr2lakrv_pb_pow ?_ 2)))
      (sr2lakrv_pb_const _)
    exact sr2lakrv_pb_add (sr2lakrv_pb_mul (sr2lakrv_pb_const a) sr2lakrv_pb_log)
      (sr2lakrv_pb_const 1)
  · exact sr2lakrv_pb_add (sr2lakrv_pb_const 40) hT

end Sz

/-! ## 4. The PI contract -/

section Proc

variable {S : Sr2NodeSpec} {L : Sr2LaySpec}

/-- The PI code. -/
def sr2lakqenCodeI (base : ℕ) : List Stmt :=
  [sr2lnkrtEdBw 5 4 5 (base + 1) (base + 2) (base + 3) 17 (.seq sr2lakqepProPI sr2lakqeCore),
    srDivNatBody, paPow2Body, srLog2Body]

/-- The X code. -/
def sr2lakqenCodeX (base : ℕ) : List Stmt :=
  [sr2lnkrtEdBw 5 4 5 (base + 1) (base + 2) (base + 3) 17 (.seq sr2lakqepProX sr2lakqeCore),
    srDivNatBody, paPow2Body, srLog2Body]

theorem sr2lakqen_okI {lay : Sr2lakLay} {pre : List ℕ} {FR SC t Rc : ℕ} {lim : Limits}
    (hsz : Sr2lakqenSz lay t) (hrad : sr2lagRad lay ≤ Rc) (hlt : ∀ x ∈ pre, x < sr2lagRad lay)
    (hfr : FR + pre.length ≤ SC) (hok : (⟨sr2lakqenWd Rc t, 40 + t, 1⟩ : Need).Ok lim SC 0) :
    sr2lakqepOkPI lay pre FR SC lim.word lim.space := by
  have hc := hok.cells
  have hw := hok.word
  have hs := hok.space
  simp only at hc hw
  refine ⟨hfr, by have := hsz.dZ; omega, hs, hlt, le_trans ?_ hw⟩
  have := sr2lakqen_wb (w := 1 + 17 + 0) (B := sr2lagOffP lay + lay.dX) hsz.dZ hsz.rho
    (by have := hsz.offP; have := hsz.dX; omega) hsz.dIn hrad (by norm_num)
  exact_mod_cast this

theorem sr2lakqen_okX {lay : Sr2lakLay} {pre : List ℕ} {FR SC t Rc : ℕ} {lim : Limits}
    (hsz : Sr2lakqenSz lay t) (hrad : sr2lagRad lay ≤ Rc) (hlt : ∀ x ∈ pre, x < sr2lagRad lay)
    (hfr : FR + pre.length ≤ SC) (hok : (⟨sr2lakqenWd Rc t, 40 + t, 1⟩ : Need).Ok lim SC 0) :
    sr2lakqepOkX lay pre FR SC lim.word lim.space := by
  have hc := hok.cells
  have hw := hok.word
  have hs := hok.space
  simp only at hc hw
  refine ⟨⟨hfr, by have := hsz.dX; omega, hs, hlt, le_trans ?_ hw⟩, le_trans ?_ hw⟩
  · have := sr2lakqen_wb (w := 2 ^ 17 + 32 + 17 * 2 ^ 17 + 34) (B := 0) (St := lay.dX) hsz.dX hsz.mF
      (by omega) (by have := hsz.dX; omega) hrad (by norm_num)
    exact_mod_cast this
  · have : (2 ^ 22 : ℕ) ≤ sr2lakqenWd Rc t := by
      unfold sr2lakqenWd; exact Nat.le_add_left _ _
    exact_mod_cast this

theorem sr2lakqen_valI (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    {pre : List ℕ} (hlen : pre.length ≤ sr2lagND (sr2lakLay L n η N es))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es)) :
    sr2lakqValI L n η N es numR numI numJ w nP inst π pre =
      sr2lakqiF (sr2lakLay L n η N es) pre := by
  unfold sr2lakqValI sr2lakqA
  rw [sr2lakqi_eq pre hlen hlt, Nat.floor_natCast]

theorem sr2lakqen_valX (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    {pre : List ℕ} (hlen : pre.length ≤ sr2lagND (sr2lakLay L n η N es))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es)) :
    sr2lakqValX L n η N es numR numI numJ w nP inst π pre =
      sr2lakqxF (sr2lakLay L n η N es) pre := by
  unfold sr2lakqValX sr2lakqA
  rw [sr2lakqx_eq pre hlen hlt, Nat.floor_natCast]

theorem sr2lakqen_ok0 {r : Need} {lim : Limits} {SC dp : ℕ} (h : r.Ok lim SC dp) (h1 : r.depth = 1) :
    r.Ok lim SC 0 ∧ dp < lim.depth :=
  ⟨⟨h.word, h.cells, h.space, by have := h.depth; omega⟩, by have := h.depth; omega⟩

end Proc

/-! ## 5. The contracts -/

/-- **PI test procedure.** -/
theorem sr2lakqi_proc_done : stub_pi% @sr2lakqi_proc.stmt := by
  intro S L hk hL hset m har hlam hbd
  refine ⟨0, fun n _ _ => ⟨{
    code := fun _ base => sr2lakqenCodeI base
    T := fun η N es => sr2lakqepT 210 (sr2lakLay L n η N es).dZ (sr2lakLay L n η N es).RHO
      (sr2lagRad (sr2lakLay L n η N es))
    need := sr2lakqenNeed L n
    hneed := fun η _ => sr2lakqen_need_poly L n η
    C := sr2lakqenC (sr2lakqenRc L n)
    K := 2
    hT := fun η N es hη hdom => by
      have hsz := sr2lakqen_sz hk hL n hη hdom
      exact sr2lakqen_T_le (by norm_num) (by unfold sr2lakqSz; omega)
        (by unfold sr2lakqSz; omega) (by unfold sr2lakqSz; omega) (sr2lakzw_rad_le L n η N es)
        (sr2lakqen_ntb _).1
    meets := fun η P base hcode lim dp N es numR numI numJ w nP inst π pre μ FR LAY MT SC hη hdom
        hlen hlt hdig hfr hlay hlayl _ _ hok => by
      have hsz := sr2lakqen_sz hk hL n hη hdom
      have hp := hcode 0 (by simp [sr2lakqenCodeI])
      have hdiv := hcode 1 (by simp [sr2lakqenCodeI])
      have hpow := hcode 2 (by simp [sr2lakqenCodeI])
      have hlog := hcode 3 (by simp [sr2lakqenCodeI])
      simp only [sr2lakqenCodeI, add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at hp hdiv hpow hlog
      obtain ⟨hok0, hd⟩ := sr2lakqen_ok0 hok rfl
      refine (sr2lakqep_pi_meets hp hdiv hpow hlog hdig hlay hlayl
        (sr2lakqen_okI hsz (sr2lakzw_rad_le L n η N es) hlt hfr hok0) hd).mono le_rfl
        fun res μ' ⟨h1, h2⟩ => ⟨?_, h2⟩
      rw [h1, sr2lakqen_valI L n η N es inst π hlen hlt] }⟩⟩

/-- **X test procedure.** -/
theorem sr2lakqx_proc_done : stub_pi% @sr2lakqx_proc.stmt := by
  intro S L hk hL hset m har hlam hbd
  refine ⟨0, fun n _ _ => ⟨{
    code := fun _ base => sr2lakqenCodeX base
    T := fun η N es => sr2lakqepT 115 (sr2lakLay L n η N es).dX (sr2lakLay L n η N es).mF
      (sr2lagRad (sr2lakLay L n η N es))
    need := sr2lakqenNeed L n
    hneed := fun η _ => sr2lakqen_need_poly L n η
    C := sr2lakqenC (sr2lakqenRc L n)
    K := 2
    hT := fun η N es hη hdom => by
      have hsz := sr2lakqen_sz hk hL n hη hdom
      exact sr2lakqen_T_le (by norm_num) (by unfold sr2lakqSz; omega)
        (by unfold sr2lakqSz; omega) (by unfold sr2lakqSz; omega) (sr2lakzw_rad_le L n η N es)
        (sr2lakqen_ntb _).2
    meets := fun η P base hcode lim dp N es numR numI numJ w nP inst π pre μ FR LAY MT SC hη hdom
        hlen hlt hdig hfr hlay hlayl _ _ hok => by
      have hsz := sr2lakqen_sz hk hL n hη hdom
      have hp := hcode 0 (by simp [sr2lakqenCodeX])
      have hdiv := hcode 1 (by simp [sr2lakqenCodeX])
      have hpow := hcode 2 (by simp [sr2lakqenCodeX])
      have hlog := hcode 3 (by simp [sr2lakqenCodeX])
      simp only [sr2lakqenCodeX, add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at hp hdiv hpow hlog
      obtain ⟨hok0, hd⟩ := sr2lakqen_ok0 hok rfl
      refine (sr2lakqep_x_meets hp hdiv hpow hlog hdig hlay hlayl
        (sr2lakqen_okX hsz (sr2lakzw_rad_le L n η N es) hlt hfr hok0) hd).mono le_rfl
        fun res μ' ⟨h1, h2⟩ => ⟨?_, h2⟩
      rw [h1, sr2lakqen_valX L n η N es inst π hlen hlt] }⟩⟩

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
# W16(a) affine kind RAM, E0 mass table: the contract (`ModSr2LayAffineKindRamE0MDone`)

Prefix `sr2lake0m`. **`sr2lake0_mass_done : type_of% @sr2lake0_mass`.**

The code is `[outer, inner, div, pow2, log2]`:
* `outer` calls `inner` with the args and the block base `PB = MT + labS · labT + 1`
  (`labS, labT` read from the layout record);
* `inner = sr2lnkrtEdBw 17 16 17 … 0 sr2lake0mProg` (ModSr2LayAffineKindRamE0MProg).

The table `[MT, MT + labS·labT]` is the mass table: the pass sums are the masses
`sr2lattMu` (`sr2lake0m_acc_eq`) and the total is `sr2lattMuTot` (`sr2lake0m_tot_eq'`); the card
`|L v' j|` is the CSR offset difference (`sr2lcp_card_L`).

* Need: word `2 (numR + numJ) + 3 TU + Mb + 10`, cells `2 (numR + numJ) + Mb + 50`, depth 2, with
  `Mb = 2^{35 t}` (`labS · labT ≤ 17^{dIn} ≤ 2^{35 t}`, `t = sr2lakqenTN`) and
  `TU = Wu · nb · Bc(η) (log₂ N + 1)` (`US + OS + FS, UT + OT + FT ≤ 3 TU`).
* Time: `1000 (NTb + 6 Wu Sz + 4 Isz + 3) + 400 ≤ C (NTb + Isz + 1) Sz` (`C = 1000 (6 Wu + 10) + 400`, `K = 1`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSectionVars false

/-! ## 1. The context of an instance -/

section Ctx

variable (lay : Sr2lakLay) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
  {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (π : Fin numJ → Fin nP)

/-- The context of the mass program on an instance. -/
def sr2lake0mCtx (POOL LAY MT : ℕ) : Sr2lake0mC where
  numR := numR
  numJ := numJ
  nP := nP
  POOL := POOL
  LOFF := csr.L_OFF
  LAY := LAY
  MT := MT
  PB := MT + lay.labS * lay.labT + 1
  labS := lay.labS
  labT := lay.labT
  US := lay.US
  OS := lay.OS
  FS := lay.FS
  UT := lay.UT
  OT := lay.OT
  FT := lay.FT
  pj := fun j => if h : j < numJ then (π ⟨j, h⟩).val else 0
  lo := csr.lOff

theorem sr2lake0m_lab_iff {ls lt i labT : ℕ} (hlt : lt < labT) :
    ls * labT + lt = i ↔ ls = i / labT ∧ lt = i % labT := by
  have hT : 0 < labT := by omega
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt hlt, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · rintro ⟨rfl, rfl⟩
    rw [Nat.mul_comm]; exact Nat.div_add_mod i labT

theorem sr2lake0m_lS_eq (POOL LAY MT a : ℕ) :
    (sr2lake0mCtx lay inst csr π POOL LAY MT).lS a = sr2lagLabS lay a := by
  simp only [Sr2lake0mC.lS, sr2lake0mCtx, Sr2lake0mC.xS, sr2lagLabS, pow_add]

theorem sr2lake0m_lT_eq (POOL LAY MT v : ℕ) :
    (sr2lake0mCtx lay inst csr π POOL LAY MT).lT v = sr2lagLabT lay v := by
  simp only [Sr2lake0mC.lT, sr2lake0mCtx, Sr2lake0mC.xT, sr2lagLabT, pow_add]

variable {lay inst csr π}

theorem sr2lake0m_cnt_eq (hlr : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (POOL LAY MT : ℕ) (v : Fin numR) (j : Fin numJ) :
    (sr2lake0mCtx lay inst csr π POOL LAY MT).cnt v j = (inst.L v j).card := by
  rw [sr2lcp_card_L csr hlr v j]; rfl

/-- **The table cells are the masses.** -/
theorem sr2lake0m_acc_eq (hlr : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (POOL LAY MT i : ℕ) (hT : 0 < lay.labT) :
    (sr2lake0mCtx lay inst csr π POOL LAY MT).acc numR 0 i =
      sr2lattMu lay inst π (i / lay.labT) (i % lay.labT) := by
  set c := sr2lake0mCtx lay inst csr π POOL LAY MT with hc
  unfold Sr2lake0mC.acc sr2lattMu
  simp only [range_zero, sum_empty, add_zero]
  show ∑ v' ∈ range numR, ∑ j' ∈ range numJ, c.w v' j' i = _
  rw [Finset.sum_range]
  refine sum_congr rfl fun v _ => ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun j _ => ?_
  unfold Sr2lake0mC.w Sr2lake0mC.ix
  have hpj : c.pj j.val = (π j).val := by simp [hc, sr2lake0mCtx, j.isLt]
  have hlab : c.labT = lay.labT := rfl
  rw [hpj, sr2lake0m_lS_eq, sr2lake0m_lT_eq, hlab, sr2lake0m_cnt_eq hlr]
  have hlt : sr2lagLabT lay v.val < lay.labT := Nat.mod_lt _ hT
  by_cases h : sr2lagLabS lay (π j).val = i / lay.labT ∧ sr2lagLabT lay v.val = i % lay.labT
  · rw [if_pos ((sr2lake0m_lab_iff hlt).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((sr2lake0m_lab_iff hlt).1 h')), if_neg h]

/-- **The total is the installed mass.** -/
theorem sr2lake0m_tot_eq' (hlr : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (POOL LAY MT : ℕ) :
    (sr2lake0mCtx lay inst csr π POOL LAY MT).tot numR 0 = sr2lattMuTot inst := by
  set c := sr2lake0mCtx lay inst csr π POOL LAY MT with hc
  unfold Sr2lake0mC.tot sr2lattMuTot
  simp only [range_zero, sum_empty, add_zero]
  show ∑ v' ∈ range numR, ∑ j' ∈ range numJ, c.cnt v' j' = _
  rw [Finset.sum_range]
  refine sum_congr rfl fun v _ => ?_
  rw [Finset.sum_range]
  exact sum_congr rfl fun j _ => sr2lake0m_cnt_eq hlr POOL LAY MT v j

end Ctx

/-! ## 2. Sizes -/

section Sz

/-- The width constant of the unused/omitted/fixed fields. -/
noncomputable def sr2lake0mWu (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  1 + ∑ j : Fin L.nb, ((sr2lakTy L n j).uS + (sr2lakTy L n j).oS + (sr2lakTy L n j).fS +
    (sr2lakTy L n j).uT + (sr2lakTy L n j).oT + (sr2lakTy L n j).fT)

theorem sr2lake0m_Wu_ge (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) :
    (sr2lakTy L n j).uS + (sr2lakTy L n j).oS + (sr2lakTy L n j).fS +
      (sr2lakTy L n j).uT + (sr2lakTy L n j).oT + (sr2lakTy L n j).fT ≤ sr2lake0mWu L n := by
  unfold sr2lake0mWu
  have := Finset.single_le_sum (f := fun j : Fin L.nb => (sr2lakTy L n j).uS +
    (sr2lakTy L n j).oS + (sr2lakTy L n j).fS + (sr2lakTy L n j).uT + (sr2lakTy L n j).oT +
    (sr2lakTy L n j).fT) (fun _ _ => Nat.zero_le _) (mem_univ j)
  omega

theorem sr2lake0m_x_le (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    (sr2lakLay L n η N es).US + (sr2lakLay L n η N es).OS + (sr2lakLay L n η N es).FS ≤
        3 * (sr2lake0mWu L n * (sr2lakLay L n η N es).nB) ∧
      (sr2lakLay L n η N es).UT + (sr2lakLay L n η N es).OT + (sr2lakLay L n η N es).FT ≤
        3 * (sr2lake0mWu L n * (sr2lakLay L n η N es).nB) := by
  have hg := sr2lake0m_Wu_ge L n
  have t : ∀ f : Sr2lakTy → ℕ, (∀ j : Fin L.nb, f (sr2lakTy L n j) ≤ sr2lake0mWu L n) →
      (sr2lakLay L n η N es).tot f ≤ sr2lake0mWu L n * (sr2lakLay L n η N es).nB :=
    fun f hf => sr2lakzw_tot_le L n η N es f hf
  have h1 := t (·.uS) fun j => by have := hg j; (try dsimp only); omega
  have h2 := t (·.oS) fun j => by have := hg j; (try dsimp only); omega
  have h3 := t (·.fS) fun j => by have := hg j; (try dsimp only); omega
  have h4 := t (·.uT) fun j => by have := hg j; (try dsimp only); omega
  have h5 := t (·.oT) fun j => by have := hg j; (try dsimp only); omega
  have h6 := t (·.fT) fun j => by have := hg j; (try dsimp only); omega
  unfold Sr2lakLay.US Sr2lakLay.OS Sr2lakLay.FS Sr2lakLay.UT Sr2lakLay.OT Sr2lakLay.FT
  omega

variable {S : Sr2NodeSpec} {L : Sr2LaySpec}

theorem sr2lake0m_nB_le (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ}
    (hη : 0 < η) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    (sr2lakLay L n η N es).nB ≤ L.nb * sr2lakrvB (sr2lakrvBc L n η) N := by
  rw [sr2lakzw_nB_eq]
  calc ∑ j : Fin L.nb, sr2lakNs L n η N es j ≤ ∑ _j : Fin L.nb, sr2lakrvB (sr2lakrvBc L n η) N :=
        Finset.sum_le_sum fun j _ => sr2lakrv_ns_le hk hL n hη.le hdom j
    _ = _ := by simp

/-- The table bound `2^{35 t}`. -/
noncomputable def sr2lake0mMb (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) : ℕ :=
  2 ^ (35 * sr2lakqenTN L n η N)

/-- The field bound `TU`. -/
noncomputable def sr2lake0mTU (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) : ℕ :=
  sr2lake0mWu L n * (L.nb * sr2lakrvB (sr2lakrvBc L n η) N)

theorem sr2lake0m_M_le (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ}
    (hη : 0 < η) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT ≤ sr2lake0mMb L n η N := by
  have hsz := sr2lakqen_sz hk hL n hη hdom
  have hd := hsz.dIn
  set lay := sr2lakLay L n η N es
  set t := sr2lakqenTN L n η N
  unfold Sr2lakLay.dIn at hd
  unfold sr2lake0mMb
  calc lay.labS * lay.labT = 2 ^ lay.AP * 17 ^ lay.SP * 2 ^ lay.RL * (2 ^ lay.TP * 2 ^ lay.RT) :=
        rfl
    _ ≤ 17 ^ lay.AP * 17 ^ lay.SP * 17 ^ lay.RL * (17 ^ lay.TP * 17 ^ lay.RT) := by
        gcongr <;> norm_num
    _ = 17 ^ (lay.AP + lay.SP + lay.RL + lay.TP + lay.RT) := by simp only [pow_add]; ring
    _ ≤ 17 ^ (7 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ 32 ^ (7 * t) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (35 * t) := by
        rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]; ring_nf

theorem sr2lake0m_xS_le (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ}
    (hη : 0 < η) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    (sr2lakLay L n η N es).US + (sr2lakLay L n η N es).OS + (sr2lakLay L n η N es).FS ≤
        3 * sr2lake0mTU L n η N ∧
      (sr2lakLay L n η N es).UT + (sr2lakLay L n η N es).OT + (sr2lakLay L n η N es).FT ≤
        3 * sr2lake0mTU L n η N := by
  have h := sr2lake0m_x_le L n η N es
  have hb := Nat.mul_le_mul_left (sr2lake0mWu L n) (sr2lake0m_nB_le hk hL n hη hdom)
  unfold sr2lake0mTU
  omega

end Sz

/-! ## 3. The need -/

/-- The need. -/
noncomputable def sr2lake0mNeed (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (ps : List ℕ) : Need :=
  ⟨2 * (ps.getD 1 0 + ps.getD 3 0) + (3 * sr2lake0mTU L n η (ps.getD 0 0) +
      sr2lake0mMb L n η (ps.getD 0 0) + 10),
    2 * (ps.getD 1 0 + ps.getD 3 0) + (sr2lake0mMb L n η (ps.getD 0 0) + 50), 2⟩

theorem sr2lake0m_polyN {need : List ℕ → Need} {f : ℕ → ℕ} (hf : Sr2lakrvPB f)
    (h : ∀ ps, (need ps).word ≤ 2 * (ps.getD 1 0 + ps.getD 3 0) + f (ps.getD 0 0) ∧
      (need ps).cells ≤ 2 * (ps.getD 1 0 + ps.getD 3 0) + f (ps.getD 0 0) ∧
      (need ps).depth ≤ 2) : PolyNeedN need := by
  obtain ⟨A, e, hA⟩ := hf
  refine ⟨A + 6, e + 1, fun ps => ?_⟩
  have h0 := sr2lakrv_getD_le_prod ps 0
  have h1 := sr2lakrv_getD_le_prod ps 1
  have h3 := sr2lakrv_getD_le_prod ps 3
  set P := (ps.map (· + 1)).prod with hP
  have hP1 : 1 ≤ P := by omega
  have hpe : P ^ e ≤ P ^ (e + 1) := Nat.pow_le_pow_right hP1 (by omega)
  have hp1 : P ≤ P ^ (e + 1) := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ (e + 1) := Nat.pow_le_pow_right hP1 (by omega)
  have hfN : f (ps.getD 0 0) ≤ A * P ^ (e + 1) :=
    (hA _).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h0 e).trans hpe))
  have hA2 : A + 6 ≤ 2 ^ (A + 6) := Nat.lt_two_pow_self.le
  have key : 2 * (ps.getD 1 0 + ps.getD 3 0) + f (ps.getD 0 0) + 2 ≤ 2 ^ (A + 6) * P ^ (e + 1) := by
    have : 2 * (ps.getD 1 0 + ps.getD 3 0) + 2 ≤ 6 * P ^ (e + 1) := by omega
    calc 2 * (ps.getD 1 0 + ps.getD 3 0) + f (ps.getD 0 0) + 2
        ≤ (A + 6) * P ^ (e + 1) := by rw [Nat.add_mul]; omega
      _ ≤ 2 ^ (A + 6) * P ^ (e + 1) := Nat.mul_le_mul_right _ hA2
  have hpb : polyBound (A + 6) (e + 1) ps = 2 ^ (A + 6) * P ^ (e + 1) := rfl
  obtain ⟨hw, hc, hd⟩ := h ps
  rw [hpb]
  exact ⟨by omega, by omega, by omega⟩

theorem sr2lake0m_need_poly (L : Sr2LaySpec) (n : ℕ) (η : ℚ) : PolyNeedN (sr2lake0mNeed L n η) := by
  set a := sr2lakzwWc L n * L.nb * sr2lakrvBc L n η
  have eT : ∀ N, sr2lakqenTN L n η N = a * (Nat.log2 N + 1) := fun N => by
    unfold sr2lakqenTN sr2lakrvB; ring
  have eU : ∀ N, sr2lake0mTU L n η N =
      (sr2lake0mWu L n * L.nb * sr2lakrvBc L n η) * (Nat.log2 N + 1) := fun N => by
    unfold sr2lake0mTU sr2lakrvB; ring
  have hMb : Sr2lakrvPB fun N => sr2lake0mMb L n η N := by
    have : ∀ N, sr2lake0mMb L n η N = 2 ^ ((35 * a) * (Nat.log2 N + 1)) := fun N => by
      show 2 ^ (35 * sr2lakqenTN L n η N) = _; rw [eT]; congr 1; ring
    simp only [this]; exact sr2lakrv_pb_exp _
  have hTU : Sr2lakrvPB fun N => sr2lake0mTU L n η N := by
    simp only [eU]; exact sr2lakrv_pb_mul (sr2lakrv_pb_const _) sr2lakrv_pb_log
  refine sr2lake0m_polyN (f := fun N => 3 * sr2lake0mTU L n η N + sr2lake0mMb L n η N + 50)
    (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_mul (sr2lakrv_pb_const 3) hTU) hMb)
      (sr2lakrv_pb_const 50)) fun ps => ?_
  simp only [sr2lake0mNeed]
  omega

/-! ## 4. The code and the wrapper -/

/-- The block base expression `MT + labS · labT + 1`. -/
def sr2lake0mPBe : Expr := v 15 +' (.load (v 14 +' k 18) *' .load (v 14 +' k 19)) +' k 1

/-- The outer procedure: call the inner one with the block base appended. -/
def sr2lake0mOuter (base : ℕ) : Stmt :=
  .call (base + 1) (((List.range 16).map fun i => v i) ++ [sr2lake0mPBe]) 0

/-- **The code** `[outer, inner, div, pow2, log2]`. -/
def sr2lake0mCode (base : ℕ) : List Stmt :=
  [sr2lake0mOuter base, sr2lnkrtEdBw 17 16 17 (base + 2) (base + 3) (base + 4) 0 sr2lake0mProg,
    srDivNatBody, paPow2Body, srLog2Body]

theorem sr2lake0m_vals16 (args : List ℤ) (hlen : args.length = 16) (μ : ℕ → ℤ) :
    ((List.range 16).map fun i => v i).map (·.val ⟨frame args, μ⟩) = args := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.map_map, List.getElem_map, List.getElem_range, Function.comp, Expr.val, frame]
    rw [List.getD_eq_getElem _ _ h2]

theorem sr2lake0m_cost16 : (((List.range 16).map fun i => v i).map Expr.cost).sum = 16 := by
  decide

section Wrap

variable {lim : Limits} {P : Program} {base dp : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The wrapper meets.** -/
theorem sr2lake0m_meets (hcode : ∀ j < (sr2lake0mCode base).length,
      P[base + j]? = (sr2lake0mCode base)[j]?)
    {c : Sr2lake0mC} (hH : Sr2lake0mH c lim.word lim.space) {μ : ℕ → ℤ} (hM : Sr2lake0mM c μ)
    {args : List ℤ} (hlen : args.length = 16) (a1 : args.getD 1 0 = c.numR)
    (a3 : args.getD 3 0 = c.numJ) (a9 : args.getD 9 0 = c.LOFF) (a11 : args.getD 11 0 = c.nP)
    (a12 : args.getD 12 0 = c.POOL) (a14 : args.getD 14 0 = c.LAY)
    (a15 : args.getD 15 0 = c.MT) (hPB : c.PB = c.MT + c.labS * c.labT + 1)
    (hd : dp + 2 ≤ lim.depth) :
    Meets lim P base dp args μ (sr2lake0mT c + 250) fun _ μ' =>
      (∀ i < c.M, μ' (c.MT + i) = c.acc c.numR 0 i) ∧
        μ' (c.MT + c.M) = (max 1 (c.tot c.numR 0) : ℕ) ∧ ∀ x < c.MT, μ' x = μ x := by
  have hp0 := hcode 0 (by simp [sr2lake0mCode])
  have hp1 := hcode 1 (by simp [sr2lake0mCode])
  have hdiv := hcode 2 (by simp [sr2lake0mCode])
  have hpow := hcode 3 (by simp [sr2lake0mCode])
  have hlog := hcode 4 (by simp [sr2lake0mCode])
  simp only [sr2lake0mCode, add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at hp0 hp1 hdiv hpow hlog
  have hmt := hH.mt; have hsp := hH.sp; have hsw := hH.sw; have hlay := hH.lay
  unfold Sr2lake0mC.LTB at hsp
  unfold Sr2lake0mC.M at hmt
  set args17 := args ++ [(c.PB : ℤ)] with h17
  have hlen17 : args17.length = 17 := by simp [h17, hlen]
  set μ0 := sr2lnkrtEdIn c.PB args17 μ with hμ0
  have hout : ∀ x < c.PB, μ0 x = μ x := fun x hx => sr2lnkrtEd_in_out (Or.inl hx)
  have hget : ∀ o < 17, μ0 (c.PB + o) = args17.getD o 0 := fun o ho =>
    sr2lnkrtEd_in_get (by rw [hlen17]; exact ho)
  have hg : ∀ o < 16, μ0 (c.PB + o) = args.getD o 0 := fun o ho => by
    rw [hget o (by omega), h17, List.getD_append _ _ _ _ (by omega)]
  have hM0 : Sr2lake0mM c μ0 := sr2lake0m_M_of hM hH fun x hx => hout x (by omega)
  obtain ⟨hok, hT, ⟨g', ν', hrep, hpost⟩, -⟩ := sr2lake0m_prog_spec hH (g := fun o => μ0 (c.PB + o))
    hM0 (by rw [hg 1 (by norm_num), a1]) (by rw [hg 3 (by norm_num), a3])
    (by rw [hg 9 (by norm_num), a9]) (by rw [hg 11 (by norm_num), a11])
    (by rw [hg 12 (by norm_num), a12]) (by rw [hg 14 (by norm_num), a14])
    (by rw [hg 15 (by norm_num), a15])
    (by rw [hget 16 (by norm_num), h17, List.getD_append_right _ _ _ _ (by omega)]
        simp [hlen])
    μ0 ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hPB16 : args17.getD 16 0 = (c.PB : ℤ) := by
    rw [h17, List.getD_append_right _ _ _ _ (by omega)]; simp [hlen]
  have hin := sr2lnkrtEdBw_meets (lim := lim) (dp := dp + 1) hp1 hdiv hpow hlog (args := args17)
    hlen17 (by norm_num) hPB16 le_rfl (by norm_num) (by norm_num) (by omega) hsw (by omega)
    sr2lake0m_prog_wf hok
  rw [← hμ0] at hin
  refine Meets.of_body hp0 ?_
  unfold sr2lake0mOuter
  have hW : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hsw
  have hLS : μ (c.LAY + 18) = c.labS := hM.labS
  have hLT : μ (c.LAY + 19) = c.labT := hM.labT
  refine Ends.callLast hin (fun r μ' ⟨hμ', _⟩ => ?_) ⟨fun e he => ?_, ?_⟩ (by omega) ?_
  · subst hμ'
    dsimp only
    refine ⟨fun i hi => ?_, ?_, fun x hx => ?_⟩
    · rw [hrep.2 _ (Or.inl (by unfold Sr2lake0mC.M at hi; omega)), hpost.1 i hi]
    · rw [hrep.2 _ (Or.inl (by unfold Sr2lake0mC.M; omega)), hpost.2.1]
    · rw [hrep.2 _ (Or.inl (by omega)), hpost.2.2 x hx, hout x (by omega)]
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at he
    rcases he with ⟨i, _, rfl⟩ | rfl
    · trivial
    · have e18 : ((c.LAY : ℤ) + 18).toNat = c.LAY + 18 := by omega
      have e19 : ((c.LAY : ℤ) + 19).toNat = c.LAY + 19 := by omega
      have hA : ∀ n : ℕ, n ≤ lim.space → |(n : ℤ)| ≤ lim.word := fun n hn => by
        rw [abs_of_nonneg (by positivity)]; exact hW n hn
      simp only [sr2lake0mPBe, Expr.Safe, Expr.val, Op.eval, frame, Limits.Addr, true_and]
      rw [a14, a15]
      simp only [Nat.cast_ofNat, e18, e19, hLS, hLT]
      repeat' apply And.intro
      all_goals first
        | positivity
        | (exact_mod_cast hW 18 (by omega)) | (exact_mod_cast hW 19 (by omega))
        | (exact_mod_cast hW 1 (by omega))
        | (exact_mod_cast hA (c.LAY + 18) (by omega)) | (exact_mod_cast hA (c.LAY + 19) (by omega))
        | (exact_mod_cast (show c.LAY + 18 < lim.space by omega))
        | (exact_mod_cast (show c.LAY + 19 < lim.space by omega))
        | (exact_mod_cast hA (c.labS * c.labT) (by omega))
        | (exact_mod_cast hA (c.MT + c.labS * c.labT) (by omega))
        | (exact_mod_cast hA (c.MT + c.labS * c.labT + 1) (by omega))
  · rw [List.map_append, sr2lake0m_vals16 args hlen μ, h17]
    congr 1
    simp only [List.map_cons, List.map_nil, sr2lake0mPBe, Expr.val, Op.eval, frame]
    rw [a14, a15]
    have e18 : ((c.LAY : ℤ) + 18).toNat = c.LAY + 18 := by omega
    have e19 : ((c.LAY : ℤ) + 19).toNat = c.LAY + 19 := by omega
    simp only [Nat.cast_ofNat, e18, e19, hLS, hLT, hPB]
    push_cast; ring_nf
  · rw [List.map_append, List.sum_append, sr2lake0m_cost16]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sr2lake0mPBe, Expr.cost]
    unfold sr2lnkrtEdBwT
    omega

end Wrap

/-! ## 5. The contract -/

theorem sr2lake0m_hT_le (A I Z Wu : ℕ) (hZ : 1 ≤ Z) :
    1000 * (A + 6 * (Wu * Z) + 4 * I + 3) + 400 ≤ (1000 * (6 * Wu + 10) + 400) * (A + I + 1) * Z ^ 1 := by
  rw [pow_one]
  have h1 : Z ≤ (A + I + 1) * Z := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : A + I + 1 ≤ (A + I + 1) * Z := Nat.le_mul_of_pos_right _ hZ
  have h3 : Wu * Z ≤ Wu * ((A + I + 1) * Z) := Nat.mul_le_mul_left _ h1
  have e : (1000 * (6 * Wu + 10) + 400) * (A + I + 1) * Z =
      6000 * (Wu * ((A + I + 1) * Z)) + 10400 * ((A + I + 1) * Z) := by ring
  rw [e]
  omega

theorem sr2lake0m_M_le_ntb (lay : Sr2lakLay) : lay.labS * lay.labT ≤ sr2lagNTb lay := by
  have h1 : 1 ≤ lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ := by
    have := sr2lalb_labS_pos lay; have := sr2lalb_labT_pos lay
    have : 0 < lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ := by positivity
    omega
  calc lay.labS * lay.labT = lay.labS * lay.labT * 1 := (mul_one _).symm
    _ ≤ lay.labS * lay.labT * (lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ) :=
        Nat.mul_le_mul_left _ h1
    _ = sr2lagNTb lay := by unfold sr2lagNTb; ring

set_option maxHeartbeats 4000000 in
/-- **(M) The mass-table writer.** -/
theorem sr2lake0_mass_done : stub_pi% @sr2lake0_mass.stmt := by
  intro S L hk hL hset m har hlam hbd
  refine ⟨0, fun n _ _ => ⟨{
    code := fun _ base => sr2lake0mCode base
    T := fun η N es => 1000 * (sr2lagNTb (sr2lakLay L n η N es) +
      6 * (sr2lake0mWu L n * sr2lakqSz (sr2lakLay L n η N es)) + 4 * sr2lake0Isz S η N es + 3) + 400
    need := sr2lake0mNeed L n
    hneed := fun η _ => sr2lake0m_need_poly L n η
    C := 1000 * (6 * sr2lake0mWu L n + 10) + 400
    K := 1
    hT := fun η N es _ _ => sr2lake0m_hT_le _ _ _ _ (by unfold sr2lakqSz; omega)
    meets := fun η P base hcode lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS LAY MT hη
        hpre hlay hlayl hok => ?_ }⟩⟩
  set lay := sr2lakLay L n η N es with hlayd
  set c := sr2lake0mCtx lay inst csr π POOL LAY MT with hc
  have hdom := hpre.dom
  have hMb := sr2lake0m_M_le hk hL n hη hdom
  have hxS := sr2lake0m_xS_le hk hL n hη hdom
  rw [← hlayd] at hMb hxS
  have hw := hok.word
  have hcells := hok.cells
  have hsw := hok.space
  have hdep := hok.depth
  simp only [sr2lake0mNeed, sr2lkrwPs, List.getD_cons_succ, List.getD_cons_zero] at hw hcells hdep
  obtain ⟨hpoolμ, -, -, -, hnPle, -, -, -⟩ := hpre.pool
  have hroom := hpre.room
  have hlen28 := sr2lakqep_lay_len lay
  have hS1 := sr2lalb_labS_pos lay
  have hT1 := sr2lalb_labT_pos lay
  have hSle : lay.labS ≤ lay.labS * lay.labT := Nat.le_mul_of_pos_right _ hT1
  have hTle : lay.labT ≤ lay.labS * lay.labT := Nat.le_mul_of_pos_left _ hS1
  have hloff : csr.L_OFF + numR * numJ < MT := hpre.room.below _ (by
    unfold sr2stIn; right; right; right; right; left; omega)
  have hsent := hroom.sentinel
  have hW : ∀ x : ℕ, x ≤ 2 * (numR + numJ) + (3 * sr2lake0mTU L n η N + sr2lake0mMb L n η N + 10) →
      (x : ℤ) ≤ lim.word := fun x hx => le_trans (by exact_mod_cast hx) hw
  have hH : Sr2lake0mH c lim.word lim.space :=
    { labS1 := hS1
      labT1 := hT1
      lay := by show LAY + 27 ≤ MT; omega
      pool := hpre.pool_below
      loff := hloff
      mt := le_rfl
      sp := by
        show MT + lay.labS * lay.labT + 1 + 46 + nP + numR ≤ lim.space
        omega
      sw := hsw
      pj := fun j hj => by
        show (if h : j < numJ then (π ⟨j, h⟩).val else 0) < nP
        rw [dif_pos (show j < numJ from hj)]; exact (π _).isLt
      mono := fun k hk' => csr.hlOff_mono k hk'
      lo_le := (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hsent)
      wS := hW _ (by show 2 * nP + (lay.US + lay.OS + lay.FS) + lay.labS + 2 ≤ _; omega)
      wT := hW _ (by show 2 * numR + (lay.UT + lay.OT + lay.FT) + lay.labT + 2 ≤ _; omega)
      wJ := hW _ (by show numJ + 1 ≤ _; omega) }
  have hdr : ∀ i, i < 28 → μ (LAY + i) = (((sr2lakqHdr lay).getD i 0 : ℕ) : ℤ) := fun i hi =>
    sr2lakqep_hdr hlay hi
  have hM : Sr2lake0mM c μ :=
    { labS := by have h := hdr 18 (by norm_num); simp [sr2lakqHdr] at h; exact h
      labT := by have h := hdr 19 (by norm_num); simp [sr2lakqHdr] at h; exact h
      US := by have h := hdr 21 (by norm_num); simp [sr2lakqHdr] at h; exact h
      OS := by have h := hdr 22 (by norm_num); simp [sr2lakqHdr] at h; exact h
      FS := by have h := hdr 23 (by norm_num); simp [sr2lakqHdr] at h; exact h
      UT := by have h := hdr 24 (by norm_num); simp [sr2lakqHdr] at h; exact h
      OT := by have h := hdr 25 (by norm_num); simp [sr2lakqHdr] at h; exact h
      FT := by have h := hdr 26 (by norm_num); simp [sr2lakqHdr] at h; exact h
      pool := fun j hj => by
        show μ (POOL + j) = ((if h : j < numJ then (π ⟨j, h⟩).val else 0 : ℕ) : ℤ)
        rw [dif_pos (show j < numJ from hj)]; exact hpoolμ ⟨j, hj⟩
      loff := fun k hk' => csr.hlOff_mem k hk' }
  have hm := sr2lake0m_meets (lim := lim) (P := P) (base := base) (dp := dp) hcode hH hM
    (args := sr2lcArgs csr N nP POOL SLOTS ++ [(LAY : ℤ), (MT : ℤ)])
    (by simp [sr2lcArgs, sr2stCsrArgs]) (by simp [sr2lcArgs, sr2stCsrArgs, hc, sr2lake0mCtx])
    (by simp [sr2lcArgs, sr2stCsrArgs, hc, sr2lake0mCtx])
    (by simp [sr2lcArgs, sr2stCsrArgs, hc, sr2lake0mCtx])
    (by simp [sr2lcArgs, sr2stCsrArgs, hc, sr2lake0mCtx])
    (by simp [sr2lcArgs, sr2stCsrArgs, hc, sr2lake0mCtx])
    (by simp [sr2lcArgs, sr2stCsrArgs, hc, sr2lake0mCtx])
    (by simp [sr2lcArgs, sr2stCsrArgs, hc, sr2lake0mCtx]) rfl (by omega)
  have hlr : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ) := fun p hp => by
    push_cast; exact hroom.lrange p hp
  refine hm.mono ?_ fun _ μ' ⟨h1, h2, h3⟩ => ⟨fun i hi => ?_, h3⟩
  · -- time
    have hTle := sr2lake0m_T_le c
    have hsz := hpre.size
    obtain ⟨hR, -, hJ, hA, hB⟩ := hsz
    have hntb := sr2lake0m_M_le_ntb lay
    have hx := sr2lake0m_x_le L n η N es
    rw [← hlayd] at hx
    have hnB : lay.nB ≤ sr2lakqSz lay := by unfold sr2lakqSz; omega
    have hWnB : sr2lake0mWu L n * lay.nB ≤ sr2lake0mWu L n * sr2lakqSz lay :=
      Nat.mul_le_mul_left _ hnB
    set sR := srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η)
    set sJ := srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      (S.st (es.map (srExchRate N))).G + η)
    have hsR : 1 ≤ sR := srExpSizeExact_pos _ _
    have hsJ : 1 ≤ sJ := srExpSizeExact_pos _ _
    have hI : sr2lake0Isz S η N es = sR * sJ + srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η) +
        srExpSizeExact N ((S.st (es.map (srExchRate N))).B + η) := rfl
    have hRJ : numR * numJ ≤ sR * sJ := Nat.mul_le_mul hR hJ
    have hR' : sR ≤ sR * sJ := Nat.le_mul_of_pos_right _ hsJ
    have hJ' : sJ ≤ sR * sJ := Nat.le_mul_of_pos_left _ hsR
    have ec : c.M = lay.labS * lay.labT := rfl
    have exS : c.xS = lay.US + lay.OS + lay.FS := rfl
    have exT : c.xT = lay.UT + lay.OT + lay.FT := rfl
    have enP : c.nP = nP := rfl
    have enR : c.numR = numR := rfl
    have enJ : c.numJ = numJ := rfl
    rw [ec, exS, exT, enP, enR, enJ] at hTle
    show sr2lake0mT c + 250 ≤ 1000 * (sr2lagNTb lay + 6 * (sr2lake0mWu L n * sr2lakqSz lay) +
      4 * sr2lake0Isz S η N es + 3) + 400
    rw [hI]
    omega
  · -- the table
    have hlenM : (sr2lakqMass lay inst π).length = lay.labS * lay.labT + 1 := by
      simp [sr2lakqMass]
    rw [hlenM] at hi
    by_cases hi' : i < lay.labS * lay.labT
    · have e : μ' (MT + i) = (c.acc numR 0 i : ℤ) := h1 i hi'
      rw [e, (sr2lake0m_acc_eq hlr POOL LAY MT i hT1 :
        c.acc numR 0 i = sr2lattMu lay inst π (i / lay.labT) (i % lay.labT))]
      simp [sr2lakqMass, List.getElem_append, hi']
    · have hiM : i = lay.labS * lay.labT := by omega
      subst hiM
      have e : μ' (MT + lay.labS * lay.labT) = ((max 1 (c.tot numR 0) : ℕ) : ℤ) := h2
      rw [(sr2lake0m_tot_eq' hlr POOL LAY MT : c.tot numR 0 = sr2lattMuTot inst)] at e
      rw [e]
      simp [sr2lakqMass, List.getElem_append]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage A: the sub-pool chunking, math (`ModSr2Hub2PlanQCoreAMath`)

Prefix `sr2h2qca`. The one-pass chunking that stage A runs (ModSr2Hub2PlanQCoreA): names
`t = 0, …, n−1` in turn, `u = p t`. Each pool keeps an in-chunk rank `rk u ∈ [0, SL)` and the id
`cur u` of its open chunk. If `rk u = 0`, a fresh chunk id `ns` is opened (`cur u := ns`,
`orig ns := u`, `ns += 1`). Then `sub t := cur u`, `srk t := rk u`, `rk u := rk u + 1 mod SL`.

* `sr2h2qcaRun SL pu t`: the state after `t` names (`Sr2h2qcaSt`).
* `sr2h2qca_final`: the facts behind `Sr2h2qcSub.OK` (ranges, refinement, injectivity, mass
  `SL·ns ≤ n + SL·nP`).
* `sr2h2qca_SL_pool`, `sr2h2qca_nSub`: the numeric bounds at `SL = sr2hpySL n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The chunking state. -/
structure Sr2h2qcaSt where
  rk : ℕ → ℕ
  cur : ℕ → ℕ
  orig : ℕ → ℕ
  sub : ℕ → ℕ
  srk : ℕ → ℕ
  ns : ℕ

/-- One step: name `t` of pool `u`. -/
def Sr2h2qcaSt.step (SL : ℕ) (st : Sr2h2qcaSt) (t u : ℕ) : Sr2h2qcaSt where
  rk := Function.update st.rk u (if st.rk u + 1 = SL then 0 else st.rk u + 1)
  cur := if st.rk u = 0 then Function.update st.cur u st.ns else st.cur
  orig := if st.rk u = 0 then Function.update st.orig st.ns u else st.orig
  sub := Function.update st.sub t (if st.rk u = 0 then st.ns else st.cur u)
  srk := Function.update st.srk t (st.rk u)
  ns := if st.rk u = 0 then st.ns + 1 else st.ns

/-- The state after the first `t` names. -/
def sr2h2qcaRun (SL : ℕ) (pu : ℕ → ℕ) : ℕ → Sr2h2qcaSt
  | 0 => ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0⟩
  | t + 1 => (sr2h2qcaRun SL pu t).step SL t (pu t)

/-- The deficit of an open chunk. -/
def sr2h2qcaDef (SL r : ℕ) : ℕ := if r = 0 then 0 else SL - r

/-- The invariant after `t` names. -/
structure Sr2h2qcaInv (SL nP : ℕ) (pu : ℕ → ℕ) (t : ℕ) (st : Sr2h2qcaSt) : Prop where
  ns_le : st.ns ≤ t
  rk_lt : ∀ u, st.rk u < SL
  sub_lt : ∀ i < t, st.sub i < st.ns
  srk_lt : ∀ i < t, st.srk i < SL
  orig_sub : ∀ i < t, st.orig (st.sub i) = pu i
  orig_lt : ∀ s < st.ns, st.orig s < nP
  cur_ok : ∀ u, st.rk u ≠ 0 → st.cur u < st.ns ∧ st.orig (st.cur u) = u
  dec : ∀ i < t, ∀ u, st.rk u ≠ 0 → st.sub i = st.cur u → st.srk i < st.rk u
  mass : SL * st.ns = t + ∑ u ∈ range nP, sr2h2qcaDef SL (st.rk u)

theorem sr2h2qca_inv0 {SL nP : ℕ} {pu : ℕ → ℕ} (hSL : 1 ≤ SL) :
    Sr2h2qcaInv SL nP pu 0 (sr2h2qcaRun SL pu 0) where
  ns_le := le_rfl
  rk_lt := fun _ => hSL
  sub_lt := fun _ h => absurd h (Nat.not_lt_zero _)
  srk_lt := fun _ h => absurd h (Nat.not_lt_zero _)
  orig_sub := fun _ h => absurd h (Nat.not_lt_zero _)
  orig_lt := fun _ h => absurd h (Nat.not_lt_zero _)
  cur_ok := fun _ h => absurd rfl h
  dec := fun _ h => absurd h (Nat.not_lt_zero _)
  mass := by simp [sr2h2qcaRun, sr2h2qcaDef]

/-- The mass after updating one open rank. -/
theorem sr2h2qca_sum_upd (SL nP u : ℕ) (hu : u < nP) (f : ℕ → ℕ) (x : ℕ) :
    ∑ v ∈ range nP, sr2h2qcaDef SL (Function.update f u x v) + sr2h2qcaDef SL (f u) =
      ∑ v ∈ range nP, sr2h2qcaDef SL (f v) + sr2h2qcaDef SL x := by
  have hm : u ∈ range nP := mem_range.2 hu
  rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm]
  have : ∑ v ∈ (range nP).erase u, sr2h2qcaDef SL (Function.update f u x v) =
      ∑ v ∈ (range nP).erase u, sr2h2qcaDef SL (f v) :=
    sum_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)]
  rw [this, Function.update_self]
  ring

theorem sr2h2qca_def_step {SL r : ℕ} (hr : r < SL) :
    sr2h2qcaDef SL (if r + 1 = SL then 0 else r + 1) + 1 =
      sr2h2qcaDef SL r + (if r = 0 then SL else 0) := by
  unfold sr2h2qcaDef
  by_cases h1 : r + 1 = SL
  · rw [if_pos h1]; by_cases h2 : r = 0 <;> simp [h2] <;> omega
  · rw [if_neg h1, if_neg (by omega : r + 1 ≠ 0)]; by_cases h2 : r = 0 <;> simp [h2] <;> omega

theorem sr2h2qca_mass_step {SL nP : ℕ} {pu : ℕ → ℕ} {t : ℕ} {st : Sr2h2qcaSt}
    (hu : pu t < nP) (h : Sr2h2qcaInv SL nP pu t st) :
    SL * (st.step SL t (pu t)).ns =
      t + 1 + ∑ v ∈ range nP, sr2h2qcaDef SL ((st.step SL t (pu t)).rk v) := by
  have hm := h.mass
  have hl := sr2h2qca_def_step (h.rk_lt (pu t))
  have hs := sr2h2qca_sum_upd SL nP (pu t) hu st.rk
    (if st.rk (pu t) + 1 = SL then 0 else st.rk (pu t) + 1)
  show SL * (if st.rk (pu t) = 0 then st.ns + 1 else st.ns) = t + 1 + ∑ v ∈ range nP,
    sr2h2qcaDef SL (Function.update st.rk (pu t)
      (if st.rk (pu t) + 1 = SL then 0 else st.rk (pu t) + 1) v)
  generalize ∑ v ∈ range nP, sr2h2qcaDef SL (Function.update st.rk (pu t)
      (if st.rk (pu t) + 1 = SL then 0 else st.rk (pu t) + 1) v) = A at hs ⊢
  generalize ∑ v ∈ range nP, sr2h2qcaDef SL (st.rk v) = B at hs hm
  generalize sr2h2qcaDef SL (st.rk (pu t)) = D at hs hl
  generalize sr2h2qcaDef SL (if st.rk (pu t) + 1 = SL then 0 else st.rk (pu t) + 1) = D' at hs hl
  split_ifs at hl ⊢
  · rw [mul_add, mul_one]; omega
  · omega

theorem sr2h2qca_inv_step {SL nP : ℕ} {pu : ℕ → ℕ} {t : ℕ} {st : Sr2h2qcaSt}
    (hSL : 1 ≤ SL) (hu : pu t < nP) (h : Sr2h2qcaInv SL nP pu t st) :
    Sr2h2qcaInv SL nP pu (t + 1) (st.step SL t (pu t)) := by
  have hmass := sr2h2qca_mass_step hu h
  generalize hu_def : pu t = u at hu hmass ⊢
  have hr := h.rk_lt u
  by_cases h0 : st.rk u = 0
  · -- a fresh chunk
    have hns := h.ns_le
    refine
      { ns_le := ?_, rk_lt := ?_, sub_lt := ?_, srk_lt := ?_, orig_sub := ?_, orig_lt := ?_,
        cur_ok := ?_, dec := ?_, mass := hmass }
    · simp only [Sr2h2qcaSt.step, h0, ↓reduceIte]; omega
    · intro v
      simp only [Sr2h2qcaSt.step, Function.update_apply]
      split_ifs <;> first | omega | exact h.rk_lt v
    · intro i hi
      simp only [Sr2h2qcaSt.step, h0, ↓reduceIte, Function.update_apply]
      split_ifs with hit
      · omega
      · have := h.sub_lt i (by omega); omega
    · intro i hi
      simp only [Sr2h2qcaSt.step, Function.update_apply]
      split_ifs with hit
      · omega
      · exact h.srk_lt i (by omega)
    · intro i hi
      simp only [Sr2h2qcaSt.step, h0, ↓reduceIte, Function.update_apply]
      by_cases hit : i = t
      · subst hit; simp [hu_def]
      · rw [if_neg hit]
        have := h.sub_lt i (by omega)
        rw [if_neg (by omega)]
        exact h.orig_sub i (by omega)
    · intro s hs
      simp only [Sr2h2qcaSt.step, h0, ↓reduceIte, Function.update_apply] at hs ⊢
      split_ifs with hs'
      · exact hu
      · exact h.orig_lt s (by omega)
    · intro v hv
      simp only [Sr2h2qcaSt.step, h0, ↓reduceIte, Function.update_apply] at hv ⊢
      by_cases hvu : v = u
      · subst hvu; simp
      · rw [if_neg hvu] at hv ⊢
        obtain ⟨h1, h2⟩ := h.cur_ok v hv
        rw [if_neg (by omega)]
        exact ⟨by omega, h2⟩
    · intro i hi v hv hsub
      simp only [Sr2h2qcaSt.step, h0, ↓reduceIte, Function.update_apply] at hv hsub ⊢
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte] at hv hsub ⊢
        by_cases hit : i = t
        · subst hit; simp only [↓reduceIte]; split_ifs at hv ⊢ <;> omega
        · rw [if_neg hit] at hsub ⊢
          have := h.sub_lt i (by omega); omega
      · rw [if_neg hvu] at hv hsub ⊢
        obtain ⟨h1, -⟩ := h.cur_ok v hv
        by_cases hit : i = t
        · subst hit; simp only [↓reduceIte] at hsub; omega
        · rw [if_neg hit] at hsub ⊢
          exact h.dec i (by omega) v hv hsub
  · -- the open chunk
    obtain ⟨hc1, hc2⟩ := h.cur_ok u h0
    refine
      { ns_le := ?_, rk_lt := ?_, sub_lt := ?_, srk_lt := ?_, orig_sub := ?_, orig_lt := ?_,
        cur_ok := ?_, dec := ?_, mass := hmass }
    · simp only [Sr2h2qcaSt.step, h0, ↓reduceIte]; have := h.ns_le; omega
    · intro v
      simp only [Sr2h2qcaSt.step, Function.update_apply]
      split_ifs <;> first | omega | exact h.rk_lt v
    · intro i hi
      simp only [Sr2h2qcaSt.step, h0, ↓reduceIte, Function.update_apply]
      split_ifs with hit
      · exact hc1
      · exact h.sub_lt i (by omega)
    · intro i hi
      simp only [Sr2h2qcaSt.step, Function.update_apply]
      split_ifs with hit
      · omega
      · exact h.srk_lt i (by omega)
    · intro i hi
      simp only [Sr2h2qcaSt.step, h0, ↓reduceIte, Function.update_apply]
      split_ifs with hit
      · subst hit; rw [hc2, hu_def]
      · exact h.orig_sub i (by omega)
    · intro s hs
      simp only [Sr2h2qcaSt.step, h0, ↓reduceIte] at hs ⊢
      exact h.orig_lt s hs
    · intro v hv
      simp only [Sr2h2qcaSt.step, h0, ↓reduceIte, Function.update_apply] at hv ⊢
      by_cases hvu : v = u
      · subst hvu; exact ⟨hc1, hc2⟩
      · rw [if_neg hvu] at hv
        exact h.cur_ok v hv
    · intro i hi v hv hsub
      simp only [Sr2h2qcaSt.step, h0, ↓reduceIte, Function.update_apply] at hv hsub ⊢
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte] at hv ⊢
        split_ifs at hv with hS
        · exact absurd rfl hv
        · rw [if_neg hS]
          by_cases hit : i = t
          · subst hit; simp only [↓reduceIte]; omega
          · rw [if_neg hit] at hsub ⊢
            have := h.dec i (by omega) v h0 hsub; omega
      · rw [if_neg hvu] at hv ⊢
        by_cases hit : i = t
        · subst hit
          simp only [↓reduceIte] at hsub
          obtain ⟨-, hv2⟩ := h.cur_ok v hv
          exact (Ne.symm hvu (hc2.symm.trans ((congrArg st.orig hsub).trans hv2))).elim
        · rw [if_neg hit] at hsub ⊢
          exact h.dec i (by omega) v hv hsub

theorem sr2h2qca_inv {SL nP : ℕ} {pu : ℕ → ℕ} {n : ℕ} (hSL : 1 ≤ SL)
    (hpu : ∀ i < n, pu i < nP) : ∀ t ≤ n, Sr2h2qcaInv SL nP pu t (sr2h2qcaRun SL pu t)
  | 0, _ => sr2h2qca_inv0 hSL
  | t + 1, ht => sr2h2qca_inv_step hSL (hpu t (by omega)) (sr2h2qca_inv hSL hpu t (by omega))

/-- Entries `i < t` are frozen. -/
theorem sr2h2qca_frozen (SL : ℕ) (pu : ℕ → ℕ) (i : ℕ) : ∀ t, i < t →
    (sr2h2qcaRun SL pu t).sub i = (sr2h2qcaRun SL pu (i + 1)).sub i ∧
      (sr2h2qcaRun SL pu t).srk i = (sr2h2qcaRun SL pu (i + 1)).srk i
  | 0, h => absurd h (Nat.not_lt_zero _)
  | t + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · obtain ⟨h1, h2⟩ := sr2h2qca_frozen SL pu i t h
      show (Function.update _ t _) i = _ ∧ (Function.update _ t _) i = _
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact ⟨h1, h2⟩
    · exact ⟨rfl, rfl⟩

/-- **The chunking facts** after all `n` names. -/
theorem sr2h2qca_final {SL nP n : ℕ} {pu : ℕ → ℕ} (hSL : 1 ≤ SL) (hpu : ∀ i < n, pu i < nP) :
    (∀ i < n, (sr2h2qcaRun SL pu n).sub i < (sr2h2qcaRun SL pu n).ns) ∧
    (∀ i < n, (sr2h2qcaRun SL pu n).srk i < SL) ∧
    (∀ i < n, (sr2h2qcaRun SL pu n).orig ((sr2h2qcaRun SL pu n).sub i) = pu i) ∧
    (∀ s < (sr2h2qcaRun SL pu n).ns, (sr2h2qcaRun SL pu n).orig s < nP) ∧
    (∀ i₁ < n, ∀ i₂ < n, (sr2h2qcaRun SL pu n).sub i₁ = (sr2h2qcaRun SL pu n).sub i₂ →
      (sr2h2qcaRun SL pu n).srk i₁ = (sr2h2qcaRun SL pu n).srk i₂ → i₁ = i₂) ∧
    (sr2h2qcaRun SL pu n).ns ≤ n ∧
    SL * (sr2h2qcaRun SL pu n).ns ≤ n + SL * nP := by
  have hI := sr2h2qca_inv hSL hpu n le_rfl
  refine ⟨hI.sub_lt, hI.srk_lt, hI.orig_sub, hI.orig_lt, ?_, hI.ns_le, ?_⟩
  · -- injectivity: compare at the time of the later name
    have key : ∀ i₁ i₂, i₁ < i₂ → i₂ < n →
        (sr2h2qcaRun SL pu n).sub i₁ = (sr2h2qcaRun SL pu n).sub i₂ →
        (sr2h2qcaRun SL pu n).srk i₁ = (sr2h2qcaRun SL pu n).srk i₂ → False := by
      intro i₁ i₂ h12 h2n hs hr
      obtain ⟨a1, b1⟩ := sr2h2qca_frozen SL pu i₁ n (by omega)
      obtain ⟨a2, b2⟩ := sr2h2qca_frozen SL pu i₂ n h2n
      obtain ⟨a1', b1'⟩ := sr2h2qca_frozen SL pu i₁ i₂ h12
      rw [a1, a2, ← a1'] at hs
      rw [b1, b2, ← b1'] at hr
      have hJ := sr2h2qca_inv hSL hpu i₂ (by omega)
      set st := sr2h2qcaRun SL pu i₂ with hst
      have e1 : (sr2h2qcaRun SL pu (i₂ + 1)).sub i₂ =
          if st.rk (pu i₂) = 0 then st.ns else st.cur (pu i₂) := by
        show (Function.update _ i₂ _) i₂ = _; rw [Function.update_self]
      have e2 : (sr2h2qcaRun SL pu (i₂ + 1)).srk i₂ = st.rk (pu i₂) := by
        show (Function.update _ i₂ _) i₂ = _; rw [Function.update_self]
      rw [e1] at hs
      rw [e2] at hr
      split_ifs at hs with h0
      · have := hJ.sub_lt i₁ h12; omega
      · have := hJ.dec i₁ h12 (pu i₂) h0 hs; omega
    intro i₁ h1 i₂ h2 hs hr
    rcases lt_trichotomy i₁ i₂ with h | h | h
    · exact (key i₁ i₂ h h2 hs hr).elim
    · exact h
    · exact (key i₂ i₁ h h1 hs.symm hr.symm).elim
  · have hm := hI.mass
    have hle : ∑ u ∈ range nP, sr2h2qcaDef SL ((sr2h2qcaRun SL pu n).rk u) ≤
        ∑ _u ∈ range nP, SL := sum_le_sum fun u _ => by unfold sr2h2qcaDef; split_ifs <;> omega
    simp only [sum_const, card_range, smul_eq_mul] at hle
    rw [hm]; nlinarith

/-! ## Numeric bounds at `SL = sr2hpySL n` -/

theorem sr2h2qca_nu_num : (1 - srNu2).num.toNat = 6217 := by
  rw [show (1 - srNu2 : ℚ) = 6217 / 6250 by norm_num [srNu2]]; decide +kernel

theorem sr2h2qca_nu_den : (1 - srNu2).den = 6250 := by
  rw [show (1 - srNu2 : ℚ) = 6217 / 6250 by norm_num [srNu2]]; decide +kernel

/-- `SL ≤ 4·N^{1−ν}`. -/
theorem sr2h2qca_SL_pool (n : ℕ) :
    sr2hpySL n ≤ 4 * srExpSizeExact (sr2hpcN n) (1 - srNu2) := by
  unfold sr2hpySL srExpSizeExact srDyadicExpExact sr2hpcN
  rw [Nat.log2_two_pow, sr2h2qca_nu_num, sr2h2qca_nu_den]
  rw [show 4 * 2 ^ (Nat.log2 n * 199401 / 200000 * 6217 / 6250) =
    2 ^ (Nat.log2 n * 199401 / 200000 * 6217 / 6250 + 2) by rw [pow_add]; ring]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The exponent bookkeeping of the sub-pool count. -/
theorem sr2h2qca_exp (L : ℕ) :
    L + 1 ≤ L * 799647887 / 2500000000 + (L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98 + 3) := by
  omega

/-- `n / SL ≤ 8·2^{⌊0.68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001·log₂ n⌋}`. -/
theorem sr2h2qca_div_SL (n : ℕ) :
    n / sr2hpySL n ≤ 8 * 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set L := Nat.log2 n
  have hlt : n < 2 ^ (L + 1) := Nat.lt_log2_self
  have he := sr2h2qca_exp L
  unfold sr2hpySL
  set e := L * 799647887 / 2500000000
  set f := L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98
  have hel : e ≤ L + 1 := by omega
  have h1 : n / 2 ^ e ≤ 2 ^ (L + 1) / 2 ^ e := Nat.div_le_div_right hlt.le
  rw [Nat.pow_div hel (by norm_num)] at h1
  have h2 : 2 ^ (L + 1 - e) ≤ 2 ^ (f + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_add] at h2
  omega

/-- The pool count `nPools ≤ 2^B ≤ 16·2^{⌊0.68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001·log₂ n⌋}`. -/
theorem sr2h2qca_nPools {N0 : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E) {nPools : ℕ} (h : nPools ≤ 2 ^ E.B) :
    nPools ≤ 16 * 2 ^ (Nat.log2 E.x.n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) := by
  have hB := hOk.hB
  have hK1 := hOk.hK1
  have hK := hOk.hKthr
  have h8 : 2 ^ Nat.log2 (8 * E.x.K) ≤ 8 * E.x.K := Nat.log2_self_le (by omega)
  rw [hB, pow_succ] at h
  rw [show (10 : ℕ) ^ 98 = 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 from rfl]
  omega

/-- **The sub-pool count** from the mass bound. -/
theorem sr2h2qca_nSub {n nP ns : ℕ} (hm : sr2hpySL n * ns ≤ n + sr2hpySL n * nP)
    (hP : nP ≤ 16 * 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) :
    ns ≤ 64 * 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) := by
  have hSL := sr2hpySL_pos n
  have hd := sr2h2qca_div_SL n
  have h1 : ns - nP ≤ n / sr2hpySL n := by
    rw [Nat.le_div_iff_mul_le hSL]
    have : (ns - nP) * sr2hpySL n = sr2hpySL n * ns - sr2hpySL n * nP := by
      rw [Nat.mul_comm, Nat.mul_sub]
    omega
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
# Hub planner core, stage A: the chunking loop (`ModSr2Hub2PlanQCoreARam`)

Prefix `sr2h2qca`. The procedure `sr2h2qcaMainBody`, args
`[n, PIN, SL, NS, nP, SUB, SRK, ORIG, RK, CUR]` with `SUB = NS + 4`, `SRK = SUB + n`,
`ORIG = SRK + n`, `RK = ORIG + n`, `CUR = RK + nP` (counter `10`, scratch `11 u`, `12 r`):

```
for t < n:
  u := M[PIN + t];  r := M[RK + u];  M[SRK + t] := r
  if r = 0 then M[CUR + u] := M[NS];  M[ORIG + M[NS]] := u;  M[NS] := M[NS] + 1
  M[SUB + t] := M[CUR + u]
  if r + 1 = SL then M[RK + u] := 0 else M[RK + u] := r + 1
```

It runs `sr2h2qcaRun SL pu` (ModSr2Hub2PlanQCoreAMath) on memory: `sr2h2qcaMain_meets`, from
`RK`, `CUR` zero and `M[NS] = 0`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Code -/

/-- One round. -/
def sr2h2qcaRound : Stmt :=
  .set 11 (M (v 1 +' v 10)) ;;
  .set 12 (M (v 8 +' v 11)) ;;
  .store (v 6 +' v 10) (v 12) ;;
  .ite (v 12 =' k 0)
    (.store (v 9 +' v 11) (M (v 3)) ;; .store (v 7 +' M (v 3)) (v 11) ;;
      .store (v 3) (M (v 3) +' k 1))
    .skip ;;
  .store (v 5 +' v 10) (M (v 9 +' v 11)) ;;
  .ite (v 12 +' k 1 =' v 2) (.store (v 8 +' v 11) (k 0)) (.store (v 8 +' v 11) (v 12 +' k 1))

/-- The chunking procedure. -/
def sr2h2qcaMainBody : Stmt := Stmt.for 10 (v 0) sr2h2qcaRound

/-- Its time. -/
def sr2h2qcaMainT (n : ℕ) : ℕ := 68 * n + 6

/-- The arguments. -/
def sr2h2qcaMainArgs (n PIN SL NS nP : ℕ) : List ℤ :=
  [(n : ℤ), (PIN : ℤ), (SL : ℤ), (NS : ℤ), (nP : ℤ), ((NS + 4 : ℕ) : ℤ), ((NS + 4 + n : ℕ) : ℤ),
    ((NS + 4 + 2 * n : ℕ) : ℤ), ((NS + 4 + 3 * n : ℕ) : ℤ), ((NS + 4 + 3 * n + nP : ℕ) : ℤ)]

/-! ## 2. The memory invariant -/

/-- The memory after `t` names, state `st`. -/
structure Sr2h2qcaMem (n NS nP : ℕ) (μ0 μ : ℕ → ℤ) (t : ℕ) (st : Sr2h2qcaSt) : Prop where
  rk : ∀ u < nP, μ (NS + 4 + 3 * n + u) = (st.rk u : ℤ)
  cur : ∀ u < nP, st.rk u ≠ 0 → μ (NS + 4 + 3 * n + nP + u) = (st.cur u : ℤ)
  ns : μ NS = (st.ns : ℤ)
  orig : ∀ s < st.ns, μ (NS + 4 + 2 * n + s) = (st.orig s : ℤ)
  sub : ∀ i < t, μ (NS + 4 + i) = (st.sub i : ℤ)
  srk : ∀ i < t, μ (NS + 4 + n + i) = (st.srk i : ℤ)
  keep : ∀ a, (a < NS ∨ NS + 4 + 3 * n + 2 * nP ≤ a) → μ a = μ0 a

/-- Memory update facts with address arithmetic. -/
macro "qca_upd" : tactic =>
  `(tactic| simp (disch := omega) only [Function.update_of_ne, Function.update_self])

/-- **After the round of a fresh chunk** (`rk u = 0`). -/
theorem sr2h2qca_post_fresh {SL n NS nP t : ℕ} {pu : ℕ → ℕ} {μ0 μ : ℕ → ℤ} {st : Sr2h2qcaSt}
    (ht : t < n) (hu : pu t < nP) (h : Sr2h2qcaMem n NS nP μ0 μ t st) (hns : st.ns ≤ t)
    (h0 : st.rk (pu t) = 0) {z : ℤ}
    (hz : z = (((if st.rk (pu t) + 1 = SL then 0 else st.rk (pu t) + 1 : ℕ)) : ℤ)) :
    Sr2h2qcaMem n NS nP μ0
      (Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update μ (NS + 4 + n + t) (st.rk (pu t) : ℤ))
        (NS + 4 + 3 * n + nP + pu t) (st.ns : ℤ)) (NS + 4 + 2 * n + st.ns) (pu t : ℤ))
        NS ((st.ns : ℤ) + 1)) (NS + 4 + t) (st.ns : ℤ))
        (NS + 4 + 3 * n + pu t) z)
      (t + 1) (st.step SL t (pu t)) where
  rk := by
    intro w hv
    by_cases hvu : w = pu t
    · subst hvu; simp [Sr2h2qcaSt.step, hz]
    · qca_upd
      simp only [Sr2h2qcaSt.step, Function.update_of_ne hvu]
      exact h.rk w hv
  cur := by
    intro w hv hv0
    by_cases hvu : w = pu t
    · subst hvu; qca_upd; simp [Sr2h2qcaSt.step, h0]
    · qca_upd
      simp only [Sr2h2qcaSt.step, h0, ↓reduceIte, Function.update_of_ne hvu]
      exact h.cur w hv (by simpa [Sr2h2qcaSt.step, Function.update_of_ne hvu] using hv0)
  ns := by
    qca_upd
    simp [Sr2h2qcaSt.step, h0]
  orig := by
    intro s hs
    simp only [Sr2h2qcaSt.step, h0, ↓reduceIte] at hs ⊢
    by_cases hss : s = st.ns
    · subst hss; qca_upd
    · qca_upd
      exact h.orig s (by omega)
  sub := by
    intro i hi
    by_cases hit : i = t
    · subst hit; qca_upd; simp [Sr2h2qcaSt.step, h0]
    · qca_upd
      simp only [Sr2h2qcaSt.step, Function.update_of_ne hit]
      exact h.sub i (by omega)
  srk := by
    intro i hi
    by_cases hit : i = t
    · subst hit; qca_upd; simp [Sr2h2qcaSt.step]
    · qca_upd
      simp only [Sr2h2qcaSt.step, Function.update_of_ne hit]
      exact h.srk i (by omega)
  keep := by
    intro a ha
    qca_upd
    exact h.keep a ha

/-- **After the round of an open chunk** (`rk u ≠ 0`). -/
theorem sr2h2qca_post_open {SL n NS nP t : ℕ} {pu : ℕ → ℕ} {μ0 μ : ℕ → ℤ} {st : Sr2h2qcaSt}
    (ht : t < n) (hu : pu t < nP) (h : Sr2h2qcaMem n NS nP μ0 μ t st) (hns : st.ns ≤ t)
    (h0 : st.rk (pu t) ≠ 0) {z : ℤ}
    (hz : z = (((if st.rk (pu t) + 1 = SL then 0 else st.rk (pu t) + 1 : ℕ)) : ℤ)) :
    Sr2h2qcaMem n NS nP μ0
      (Function.update (Function.update
        (Function.update μ (NS + 4 + n + t) (st.rk (pu t) : ℤ))
        (NS + 4 + t) (st.cur (pu t) : ℤ))
        (NS + 4 + 3 * n + pu t) z)
      (t + 1) (st.step SL t (pu t)) where
  rk := by
    intro w hv
    by_cases hvu : w = pu t
    · subst hvu; simp [Sr2h2qcaSt.step, hz]
    · qca_upd
      simp only [Sr2h2qcaSt.step, Function.update_of_ne hvu]
      exact h.rk w hv
  cur := by
    intro w hv hv0
    qca_upd
    simp only [Sr2h2qcaSt.step, h0, ↓reduceIte]
    by_cases hvu : w = pu t
    · subst hvu; exact h.cur _ hv h0
    · exact h.cur w hv (by simpa [Sr2h2qcaSt.step, Function.update_of_ne hvu] using hv0)
  ns := by
    qca_upd
    simp [Sr2h2qcaSt.step, h0, h.ns]
  orig := by
    intro s hs
    simp only [Sr2h2qcaSt.step, h0, ↓reduceIte] at hs ⊢
    qca_upd
    exact h.orig s hs
  sub := by
    intro i hi
    by_cases hit : i = t
    · subst hit; qca_upd; simp [Sr2h2qcaSt.step, h0]
    · qca_upd
      simp only [Sr2h2qcaSt.step, Function.update_of_ne hit]
      exact h.sub i (by omega)
  srk := by
    intro i hi
    by_cases hit : i = t
    · subst hit; qca_upd; simp [Sr2h2qcaSt.step]
    · qca_upd
      simp only [Sr2h2qcaSt.step, Function.update_of_ne hit]
      exact h.srk i (by omega)
  keep := by
    intro a ha
    qca_upd
    exact h.keep a ha

/-! ## 3. The round and the loop -/

set_option maxHeartbeats 2000000 in
/-- **One round.** -/
theorem sr2h2qca_round {lim : Limits} {P : Program} {d : ℕ} {n PIN SL NS nP t : ℕ}
    {SUB SRK ORIG RK CUR : ℕ} (hSUB : SUB = NS + 4) (hSRK : SRK = NS + 4 + n)
    (hORIG : ORIG = NS + 4 + 2 * n) (hRK : RK = NS + 4 + 3 * n) (hCUR : CUR = NS + 4 + 3 * n + nP)
    {pu : ℕ → ℕ} {μ0 μ : ℕ → ℤ} {st : Sr2h2qcaSt} {x11 x12 : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hsp : NS + 4 + 3 * n + 2 * nP ≤ lim.space)
    (hPIN : PIN + n ≤ NS) (hSLs : SL ≤ lim.space)
    (hpin : ∀ i < n, μ0 (PIN + i) = (pu i : ℤ)) (hpu : ∀ i < n, pu i < nP) (ht : t < n)
    (hI : Sr2h2qcaInv SL nP pu t st) (hM : Sr2h2qcaMem n NS nP μ0 μ t st) :
    Ends lim P d sr2h2qcaRound
      ⟨frame [(n : ℤ), (PIN : ℤ), (SL : ℤ), (NS : ℤ), (nP : ℤ), (SUB : ℤ), (SRK : ℤ), (ORIG : ℤ),
        (RK : ℤ), (CUR : ℤ), (t : ℤ), x11, x12], μ⟩ 60
      fun σ' => Sr2h2qcaMem n NS nP μ0 σ'.mem (t + 1) (st.step SL t (pu t)) := by
  have hu := hpu t ht
  have hpt : μ (PIN + t) = (pu t : ℤ) := by rw [hM.keep _ (by omega)]; exact hpin t ht
  have hr : μ (RK + pu t) = (st.rk (pu t) : ℤ) := by rw [hRK]; exact hM.rk _ hu
  have hrl := hI.rk_lt (pu t)
  have hnsl := hI.ns_le
  have hw0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  unfold sr2h2qcaRound
  refine Ends.setToThen ((pu t : ℕ) : ℤ) ?_ (by light_side [hpt]) (by light_time)
  refine Ends.setToThen ((st.rk (pu t) : ℕ) : ℤ) ?_ (by light_side [hr]) (by light_time)
  refine Ends.storeToThen (SRK + t) (st.rk (pu t) : ℤ) ?_ (by light_side) (by light_time)
  by_cases h0 : st.rk (pu t) = 0
  · have e1 : Function.update μ (SRK + t) (st.rk (pu t) : ℤ) NS = (st.ns : ℤ) := by
      qca_upd; exact hM.ns
    refine Ends.iteThen (fun _ => ?_) (fun hc => absurd (by light_side [h0]) hc) (by light_side)
      (by light_time)
    refine Ends.seqAssoc ?_
    refine Ends.storeToThen (CUR + pu t) (st.ns : ℤ) ?_ (by light_side [e1])
      (by light_time)
    refine Ends.seqAssoc ?_
    have e2 : Function.update (Function.update μ (SRK + t) (st.rk (pu t) : ℤ))
        (CUR + pu t) (st.ns : ℤ) NS = (st.ns : ℤ) := by
      qca_upd; exact hM.ns
    refine Ends.storeToThen (ORIG + st.ns) (pu t : ℤ) ?_ (by light_side [e2])
      (by light_time)
    have e3 : Function.update (Function.update (Function.update μ (SRK + t)
        (st.rk (pu t) : ℤ)) (CUR + pu t) (st.ns : ℤ))
        (ORIG + st.ns) (pu t : ℤ) NS = (st.ns : ℤ) := by
      qca_upd; exact hM.ns
    refine Ends.storeToThen NS ((st.ns : ℤ) + 1) ?_ (by light_side [e3]) (by light_time)
    have e4 : Function.update (Function.update (Function.update (Function.update μ
        (SRK + t) (st.rk (pu t) : ℤ)) (CUR + pu t) (st.ns : ℤ))
        (ORIG + st.ns) (pu t : ℤ)) NS ((st.ns : ℤ) + 1)
        (CUR + pu t) = (st.ns : ℤ) := by
      qca_upd
    refine Ends.storeToThen (SUB + t) (st.ns : ℤ) ?_ (by light_side [e4]) (by light_time)
    refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by light_side) (by light_time)
    · refine Ends.storeTo (RK + pu t) 0 ?_ (by light_side) (by light_time)
      have : st.rk (pu t) + 1 = SL := by simp at hc; omega
      subst hSUB hSRK hORIG hRK hCUR
      exact sr2h2qca_post_fresh ht hu hM hnsl h0 (by simp [this])
    · refine Ends.storeTo (RK + pu t) ((st.rk (pu t) : ℤ) + 1) ?_ (by light_side)
        (by light_time)
      have : st.rk (pu t) + 1 ≠ SL := by
        intro h; exact hc (by simp; omega)
      subst hSUB hSRK hORIG hRK hCUR
      exact sr2h2qca_post_fresh ht hu hM hnsl h0 (by simp [this])
  · have hc0 : μ (CUR + pu t) = (st.cur (pu t) : ℤ) := by rw [hCUR]; exact hM.cur _ hu h0
    have e1 : Function.update μ (SRK + t) (st.rk (pu t) : ℤ)
        (CUR + pu t) = (st.cur (pu t) : ℤ) := by
      qca_upd; exact hc0
    refine Ends.iteThen (fun hc => absurd (by simpa using hc) h0) (fun _ => ?_) (by light_side)
      (by light_time)
    refine Ends.skipThen ?_
    refine Ends.storeToThen (SUB + t) (st.cur (pu t) : ℤ) ?_ (by light_side [e1])
      (by light_time)
    refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by light_side) (by light_time)
    · refine Ends.storeTo (RK + pu t) 0 ?_ (by light_side) (by light_time)
      have : st.rk (pu t) + 1 = SL := by simp at hc; omega
      subst hSUB hSRK hORIG hRK hCUR
      exact sr2h2qca_post_open ht hu hM hnsl h0 (by simp [this])
    · refine Ends.storeTo (RK + pu t) ((st.rk (pu t) : ℤ) + 1) ?_ (by light_side)
        (by light_time)
      have : st.rk (pu t) + 1 ≠ SL := by
        intro h; exact hc (by simp; omega)
      subst hSUB hSRK hORIG hRK hCUR
      exact sr2h2qca_post_open ht hu hM hnsl h0 (by simp [this])

/-- **The chunking procedure meets** its contract. -/
theorem sr2h2qcaMain_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2h2qcaMainBody) {n PIN SL NS nP : ℕ} {pu : ℕ → ℕ} {μ : ℕ → ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hsp : NS + 4 + 3 * n + 2 * nP ≤ lim.space)
    (hPIN : PIN + n ≤ NS) (hSL : 1 ≤ SL) (hSLs : SL ≤ lim.space)
    (hpin : ∀ i < n, μ (PIN + i) = (pu i : ℤ)) (hpu : ∀ i < n, pu i < nP)
    (hrk0 : ∀ u < nP, μ (NS + 4 + 3 * n + u) = 0) (hns0 : μ NS = 0) :
    Meets lim P p d (sr2h2qcaMainArgs n PIN SL NS nP) μ (sr2h2qcaMainT n) fun _ μ' =>
      Sr2h2qcaMem n NS nP μ μ' n (sr2h2qcaRun SL pu n) := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcaMainBody sr2h2qcaMainT
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  refine Ends.forScratch [11, 12]
    (fun t μ' => Sr2h2qcaMem n NS nP μ μ' t (sr2h2qcaRun SL pu t)) n 60 ?_ ?_ ?_ ?_
    (by simp [sr2h2qcaRound]) (by simp) hnw (by simp only [Expr.cost]; omega)
  · exact
      { rk := fun u hu => by rw [hrk0 u hu]; rfl
        cur := fun _ _ h => absurd rfl h
        ns := by rw [hns0]; rfl
        orig := fun _ h => absurd h (Nat.not_lt_zero _)
        sub := fun _ h => absurd h (Nat.not_lt_zero _)
        srk := fun _ h => absurd h (Nat.not_lt_zero _)
        keep := fun _ _ => rfl }
  · intro t loc' μ' ht hM
    have hfr : setLocal (refreshLocals (sr2h2qcaMainArgs n PIN SL NS nP) loc' [11, 12]) 10 t =
        sr2h2qcaMainArgs n PIN SL NS nP ++ [(t : ℤ), loc' 11, loc' 12] := by
      simp [sr2h2qcaMainArgs]
    rw [hfr]
    exact sr2h2qca_round rfl rfl rfl rfl rfl hw hsp hPIN hSLs hpin hpu ht
      (sr2h2qca_inv hSL hpu t ht.le) hM
  · intro loc' μ' h; exact h
  · intro t loc' μ' _ _
    simp [sr2h2qcaMainArgs]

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
# Shared-rows 2.8532298: S1b-2b, pure math of the group CSR (`ModSr2BandRound2GcsrMath`)

Prefix `sr2gc`. The group CSR builder (`ModSr2BandRound2GcsrMain`) works on plain functions:
`eo` (read offsets), `eIv`, `eDv` (read words), `rw`, `xv` (batch rows and rotations), `go`
(group offsets), `lo`, `lv` (list offsets and values). Here:

* residues: `sr2gcSub d x Q = (d − x) mod Q`, `sr2gcAdd a x Q = (a + x) mod Q` without division;
* the pairs of a group (`Sr2gcGrpE`) and the values of a group list (`Sr2gcGrpL`), and their
  bridges to `sr2bd2GInst` (`sr2gc_grpE_iff`, `sr2gc_grpL_iff`);
* the `L` lists `sr2gcLR` (sorted by construction);
* counting: the group reads and the group list values fit the source arrays.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Residues -/

/-- `(d − x) mod Q` for `d, x < Q`. -/
def sr2gcSub (d x Q : ℕ) : ℕ := if d < x then d + Q - x else d - x

/-- `(a + x) mod Q` for `a, x < Q`. -/
def sr2gcAdd (a x Q : ℕ) : ℕ := if a + x < Q then a + x else a + x - Q

theorem sr2gc_sub_lt {d x Q : ℕ} (hd : d < Q) (hx : x < Q) : sr2gcSub d x Q < Q := by
  unfold sr2gcSub; split_ifs <;> omega

theorem sr2gc_add_lt {a x Q : ℕ} (ha : a < Q) (hx : x < Q) : sr2gcAdd a x Q < Q := by
  unfold sr2gcAdd; split_ifs <;> omega

theorem sr2gc_sub_cast {Q d x : ℕ} (hx : x < Q) :
    ((sr2gcSub d x Q : ℕ) : ZMod Q) = (d : ZMod Q) - (x : ZMod Q) := by
  unfold sr2gcSub; split_ifs with h
  · rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  · rw [Nat.cast_sub (by omega)]

theorem sr2gc_add_cast {Q a x : ℕ} :
    ((sr2gcAdd a x Q : ℕ) : ZMod Q) = (a : ZMod Q) + (x : ZMod Q) := by
  unfold sr2gcAdd; split_ifs with h
  · rw [Nat.cast_add]
  · rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, sub_zero]

theorem sr2gc_val_eq {w s : ℕ} (hs : s < 2 ^ w) (d : ZMod (2 ^ w)) :
    d.val = s ↔ d = (s : ZMod (2 ^ w)) := by
  constructor
  · rintro rfl; rw [ZMod.natCast_zmod_val]
  · rintro rfl; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hs]

/-- The key of a pair: `i · Q + d`. -/
theorem sr2gc_key_inj {Q a b a' b' : ℕ} (hb : b < Q) (hb' : b' < Q) (h : a * Q + b = a' * Q + b') :
    a = a' ∧ b = b' := by
  have h1 := sr2cr_divmod (ρ := a) hb
  have h2 := sr2cr_divmod (ρ := a') hb'
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-! ## 2. Group pairs and group lists, on plain functions -/

/-- The pair of read `p` of a row rotated by `x`. -/
def sr2gcPair (eIv eDv : ℕ → ℕ) (Q x p : ℕ) : ℕ × ℕ := (eIv p, sr2gcSub (eDv p) x Q)

/-- The pairs of the registered reads in `[lo, hi)`, rotated by `x`. -/
def Sr2gcRowE (eIv eDv : ℕ → ℕ) (reg : Finset ℕ) (Q x lo hi : ℕ) (e : ℕ × ℕ) : Prop :=
  ∃ p, lo ≤ p ∧ p < hi ∧ p ∈ reg ∧ e = sr2gcPair eIv eDv Q x p

/-- The pairs of the batch indices `[a, b)`. -/
def Sr2gcGrpE (eo eIv eDv rw xv : ℕ → ℕ) (reg : Finset ℕ) (Q a b : ℕ) (e : ℕ × ℕ) : Prop :=
  ∃ k, a ≤ k ∧ k < b ∧ Sr2gcRowE eIv eDv reg Q (xv k) (eo (rw k)) (eo (rw k + 1)) e

/-- The values of the list cells `[lo, hi)`, rotated by `x`. -/
def Sr2gcRowL (lv : ℕ → ℕ) (Q x lo hi y : ℕ) : Prop :=
  ∃ q, lo ≤ q ∧ q < hi ∧ y = sr2gcAdd (lv q) x Q

/-- The values of column `j` of the batch indices `[a, b)`. -/
def Sr2gcGrpL (lo lv rw xv : ℕ → ℕ) (numJ Q a b j y : ℕ) : Prop :=
  ∃ k, a ≤ k ∧ k < b ∧ Sr2gcRowL lv Q (xv k) (lo (rw k * numJ + j)) (lo (rw k * numJ + j + 1)) y

/-- The group list of the flat cell `idx = g · numJ + j`: the values in increasing order. -/
noncomputable def sr2gcLR (lo lv rw xv go : ℕ → ℕ) (numJ Q nG idx : ℕ) : List ℕ := by
  classical
  exact if idx < nG * numJ then
    (List.range Q).filter fun y =>
      decide (Sr2gcGrpL lo lv rw xv numJ Q (go (idx / numJ)) (go (idx / numJ + 1)) (idx % numJ) y)
  else []

theorem sr2gc_LR_sorted (lo lv rw xv go : ℕ → ℕ) (numJ Q nG idx : ℕ) :
    (sr2gcLR lo lv rw xv go numJ Q nG idx).Pairwise (· < ·) := by
  classical
  unfold sr2gcLR
  split_ifs
  · exact (List.pairwise_lt_range).filter _
  · exact List.Pairwise.nil

theorem sr2gc_LR_lt {lo lv rw xv go : ℕ → ℕ} {numJ Q nG idx y : ℕ}
    (hy : y ∈ sr2gcLR lo lv rw xv go numJ Q nG idx) : y < Q := by
  classical
  unfold sr2gcLR at hy
  split_ifs at hy
  · exact List.mem_range.1 (List.mem_filter.1 hy).1
  · simp at hy

theorem sr2gc_LR_mem {lo lv rw xv go : ℕ → ℕ} {numJ Q nG g j y : ℕ} (hg : g < nG) (hj : j < numJ) :
    y ∈ sr2gcLR lo lv rw xv go numJ Q nG (g * numJ + j) ↔
      y < Q ∧ Sr2gcGrpL lo lv rw xv numJ Q (go g) (go (g + 1)) j y := by
  classical
  obtain ⟨h1, h2⟩ := sr2cr_divmod (ρ := g) hj
  unfold sr2gcLR
  rw [if_pos (sr2cr_lt_mul hg hj), h1, h2]
  simp

theorem sr2gc_LR_eq {lo lv rw xv go : ℕ → ℕ} {numJ Q nG g j : ℕ} (hg : g < nG) (hj : j < numJ)
    (S : ℕ → Prop) [DecidablePred S]
    (hS : ∀ y < Q, S y ↔ Sr2gcGrpL lo lv rw xv numJ Q (go g) (go (g + 1)) j y) :
    sr2gcLR lo lv rw xv go numJ Q nG (g * numJ + j) = (List.range Q).filter fun y => decide (S y) := by
  classical
  obtain ⟨h1, h2⟩ := sr2cr_divmod (ρ := g) hj
  unfold sr2gcLR
  rw [if_pos (sr2cr_lt_mul hg hj), h1, h2]
  refine List.filter_congr fun y hy => ?_
  have := hS y (List.mem_range.1 hy)
  simp only [decide_eq_decide]
  exact this.symm

/-! ## 3. Counting -/

theorem sr2gc_sum_groups (go : ℕ → ℕ) (nG nB : ℕ) (h0 : go 0 = 0) (hE : go nG = nB)
    (hm : ∀ g < nG, go g ≤ go (g + 1)) (f : ℕ → ℕ) :
    ∑ g ∈ Finset.range nG, ∑ k ∈ Finset.Ico (go g) (go (g + 1)), f k =
      ∑ k ∈ Finset.range nB, f k := by
  have h2 : ∀ n ≤ nG, ∑ k ∈ Finset.range (go n), f k =
      ∑ g ∈ Finset.range n, ∑ k ∈ Finset.Ico (go g) (go (g + 1)), f k := by
    intro n hn
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih (by omega), Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive _ (Nat.zero_le _) (hm n (by omega))]
  rw [← h2 nG le_rfl, hE]

theorem sr2gc_tele (F : ℕ → ℕ) (n : ℕ) (hm : ∀ r < n, F r ≤ F (r + 1)) :
    ∑ r ∈ Finset.range n, (F (r + 1) - F r) = F n - F 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (fun r hr => hm r (by omega))]
    have h1 := hm n (by omega)
    have h2 : F 0 ≤ F n := by
      clear ih h1
      induction n with
      | zero => exact le_rfl
      | succ n ih' => exact (ih' (fun r hr => hm r (by omega))).trans (hm n (by omega))
    omega

/-- Distinct rows: a sum over the batch is at most the sum over all rows. -/
theorem sr2gc_sum_rows_le (rw : ℕ → ℕ) (nB numR : ℕ) (hr : ∀ k < nB, rw k < numR)
    (hinj : ∀ k < nB, ∀ k' < nB, rw k = rw k' → k = k') (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range nB, f (rw k) ≤ ∑ r ∈ Finset.range numR, f r := by
  classical
  rw [← Finset.sum_image (g := rw) (fun a ha b hb h =>
    hinj a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb) h)]
  refine Finset.sum_le_sum_of_subset fun r hr' => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hr'
  exact Finset.mem_range.2 (hr k (Finset.mem_range.1 hk))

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
# Shared-rows 2.8532298: S1b-2b, the `E` row of the group CSR (`ModSr2BandRound2GcsrE`)

Prefix `sr2gc`. `sr2gcERowBody` scans the reads `p ∈ [lo, hi)` of one batch row with rotation `x`:
a registered read (`REG[p] = 1`) gives the pair `(i, d) = (E_I[p], E_D[p] − x mod Q)` with key
`i·Q + d`; if `MARK[key] ≠ st` (the stamp of the group) the pair is new: `MARK[key] := st` and the
pair is appended at `OEI + pos`, `OED + pos`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Memory predicates -/

/-- `acc` is written at `OEI + base`, `OED + base`. -/
def Sr2gcWr (μ : ℕ → ℤ) (OEI OED base : ℕ) (acc : List (ℕ × ℕ)) : Prop :=
  ∀ t (ht : t < acc.length), μ (OEI + (base + t)) = ((acc[t]).1 : ℤ) ∧
    μ (OED + (base + t)) = ((acc[t]).2 : ℤ)

/-- The mark table holds stamps in `[0, st]`, and `st` exactly at the keys of `acc`. -/
def Sr2gcMk (μ : ℕ → ℤ) (MARK nI Q st : ℕ) (acc : List (ℕ × ℕ)) : Prop :=
  ∀ key < nI * Q, 0 ≤ μ (MARK + key) ∧ μ (MARK + key) ≤ st ∧
    (μ (MARK + key) = st ↔ ∃ e ∈ acc, e.1 * Q + e.2 = key)

/-- The pairs are in range. -/
def Sr2gcBd (nI Q : ℕ) (acc : List (ℕ × ℕ)) : Prop := ∀ e ∈ acc, e.1 < nI ∧ e.2 < Q

/-- The cells that the `E` part may write from position `pos` on. -/
def Sr2gcEW (OEI OED MARK nRd nIQ pos a : ℕ) : Prop :=
  (OEI + pos ≤ a ∧ a < OEI + nRd) ∨ (OED + pos ≤ a ∧ a < OED + nRd) ∨ (MARK ≤ a ∧ a < MARK + nIQ)

/-- The layout of the `E` part. -/
structure Sr2gcELay (lim : Limits) (OEI OED MARK nRd nI Q : ℕ) : Prop where
  std : Std lim
  o1 : OEI + nRd ≤ OED
  o2 : OED + nRd ≤ MARK
  sp : MARK + nI * Q ≤ lim.space
  wQ : ((2 * Q : ℕ) : ℤ) ≤ lim.word

/-! ## 2. The row scan -/

/-- **One row.** Args `[EI, ED, REG, MARK, Q, x, st, lo, hi, OEI, OED, pos]`; returns the new
`pos`. Locals `12 key`, `13 d`. -/
def sr2gcERowBody : Stmt :=
  .while (v 7 <' v 8)
    (.ite (M (v 2 +' v 7) =' k 1)
       (.set 13 (M (v 1 +' v 7)) ;;
        .ite (v 13 <' v 5) (.set 13 (v 13 +' v 4 -' v 5)) (.set 13 (v 13 -' v 5)) ;;
        .set 12 (M (v 0 +' v 7) *' v 4 +' v 13) ;;
        .ite (M (v 3 +' v 12) =' v 6) .skip
          (.store (v 3 +' v 12) (v 6) ;;
           .store (v 9 +' v 11) (M (v 0 +' v 7)) ;;
           .store (v 10 +' v 11) (v 13) ;;
           .set 11 (v 11 +' k 1)))
       .skip ;;
     .set 7 (v 7 +' k 1)) ;;
  .set 0 (v 11)

/-- The locals of the row scan. -/
abbrev sr2gcERL (EI ED REG MARK Q x st p hi OEI OED pos : ℕ) (a b : ℤ) : List ℤ :=
  [(EI : ℤ), (ED : ℤ), (REG : ℤ), (MARK : ℤ), (Q : ℤ), (x : ℤ), (st : ℤ), (p : ℤ), (hi : ℤ),
    (OEI : ℤ), (OED : ℤ), (pos : ℤ), a, b]

/-! ## 2. Appending a pair -/

theorem sr2gc_mk_mem {μ : ℕ → ℤ} {MARK nI Q st : ℕ} {acc : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (hB : Sr2gcBd nI Q acc) (he : e.2 < Q) :
    (∃ e' ∈ acc, e'.1 * Q + e'.2 = e.1 * Q + e.2) ↔ e ∈ acc := by
  constructor
  · rintro ⟨e', h1, h2⟩
    obtain ⟨a1, a2⟩ := sr2gc_key_inj (hB e' h1).2 he h2
    have : e' = e := Prod.ext a1 a2
    rw [← this]; exact h1
  · intro h; exact ⟨e, h, rfl⟩

/-- Appending a new pair: the three stores. -/
theorem sr2gc_push {μ : ℕ → ℤ} {OEI OED MARK nRd nI Q st base : ℕ} {acc : List (ℕ × ℕ)}
    {e : ℕ × ℕ} (o1 : OEI + nRd ≤ OED) (o2 : OED + nRd ≤ MARK) (hl : base + acc.length < nRd)
    (he1 : e.1 < nI) (he2 : e.2 < Q)
    (hW : Sr2gcWr μ OEI OED base acc) (hM : Sr2gcMk μ MARK nI Q st acc)
    (hnew : e ∉ acc) (hB : Sr2gcBd nI Q acc) :
    Sr2gcWr (Function.update (Function.update (Function.update μ (MARK + (e.1 * Q + e.2)) (st : ℤ))
        (OEI + (base + acc.length)) (e.1 : ℤ)) (OED + (base + acc.length)) (e.2 : ℤ))
        OEI OED base (acc ++ [e]) ∧
      Sr2gcMk (Function.update (Function.update (Function.update μ (MARK + (e.1 * Q + e.2))
        (st : ℤ)) (OEI + (base + acc.length)) (e.1 : ℤ)) (OED + (base + acc.length)) (e.2 : ℤ))
        MARK nI Q st (acc ++ [e]) ∧
      Sr2gcBd nI Q (acc ++ [e]) := by
  have hk : e.1 * Q + e.2 < nI * Q := sr2cr_lt_mul he1 he2
  refine ⟨fun t ht => ?_, fun key hkey => ?_, fun e' he' => ?_⟩
  · rw [List.length_append, List.length_singleton] at ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | ht
    · rw [List.getElem_append_left ht]
      obtain ⟨w1, w2⟩ := hW t ht
      refine ⟨?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]; exact w1
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]; exact w2
    · subst ht
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_singleton]
      refine ⟨?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_self]
      · rw [Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    by_cases hkk : key = e.1 * Q + e.2
    · subst hkk
      rw [Function.update_self]
      refine ⟨by positivity, le_rfl, ?_⟩
      simp only [true_iff]
      exact ⟨e, List.mem_append_right _ (List.mem_singleton_self e), rfl⟩
    · rw [Function.update_of_ne (by omega)]
      obtain ⟨m1, m2, m3⟩ := hM key hkey
      refine ⟨m1, m2, ?_⟩
      rw [m3]
      constructor
      · rintro ⟨e', h1, h2⟩; exact ⟨e', List.mem_append_left _ h1, h2⟩
      · rintro ⟨e', h1, h2⟩
        rcases List.mem_append.1 h1 with h1 | h1
        · exact ⟨e', h1, h2⟩
        · rw [List.mem_singleton.1 h1] at h2; exact absurd h2.symm hkk
  · rcases List.mem_append.1 he' with h | h
    · exact hB e' h
    · rw [List.mem_singleton.1 h]; exact ⟨he1, he2⟩

theorem sr2gc_rowE_hi {eIv eDv : ℕ → ℕ} {reg : Finset ℕ} {Q x lo hi hi' : ℕ} {e : ℕ × ℕ}
    (h : ∀ p, lo ≤ p → (p < hi' ↔ p < hi)) :
    Sr2gcRowE eIv eDv reg Q x lo hi' e ↔ Sr2gcRowE eIv eDv reg Q x lo hi e := by
  constructor
  · rintro ⟨p, h1, h2, h3, h4⟩; exact ⟨p, h1, (h p h1).1 h2, h3, h4⟩
  · rintro ⟨p, h1, h2, h3, h4⟩; exact ⟨p, h1, (h p h1).2 h2, h3, h4⟩

section ram

variable {lim : Limits} {P : Program} {d : ℕ}

theorem sr2gc_frame_pad (l : List ℤ) : frame l = frame (l ++ [0, 0]) := by
  have := frame_append_zeros l 2
  simpa using this.symm

theorem sr2gc_frame_pad4 (l : List ℤ) : frame l = frame (l ++ [0, 0, 0, 0]) := by
  have := frame_append_zeros l 4
  simpa using this.symm

/-- **Counting loops with a cost per round.** As `Ends.for`, with the cost `b j` of round `j`. -/
theorem sr2gc_for_var {σ : State} {i : ℕ} {hi : Expr} {body : Stmt} {Q : State → Prop}
    (I : ℕ → State → Prop) (n : ℕ) (b : ℕ → ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 })
    (round : ∀ (j : ℕ) (σ : State), j < n → σ.loc i = j → I j σ → Ends lim P d body σ (b j)
      fun σ' => σ'.loc i = j ∧ I (j + 1) { σ' with loc := Function.update σ'.loc i ((j : ℤ) + 1) })
    (done : ∀ σ : State, σ.loc i = n → I n σ → Q σ)
    (bound : ∀ (j : ℕ) (σ : State), j ≤ n → σ.loc i = j → I j σ → hi.Safe lim σ ∧ hi.val σ = n)
    (hn : (n : ℤ) ≤ lim.word) :
    Ends lim P d (Stmt.for i hi body) σ
      (∑ j ∈ Finset.range n, (hi.cost + b j + 7) + hi.cost + 5) Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine Ends.seq 2 (∑ j ∈ Finset.range n, (hi.cost + b j + 7) + hi.cost + 3)
    (Ends.set (by simpa using h0) (by simp) ?_) (by omega)
  refine (Ends.while (fun j σ => σ.loc i = j ∧ I j σ) n (fun j => b j + 4)
    ⟨by simp, by simpa using start⟩ ?_ ?_).mono (le_of_eq ?_) fun _ h => h
  · rintro j σ hj ⟨hc, hI⟩
    obtain ⟨hs, hv⟩ := bound j σ hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, Ends.seq (b j) 4 ((round j σ hj hc hI).mono le_rfl ?_) le_rfl⟩
    · change σ.loc i < hi.val σ
      rw [hc, hv]
      exact_mod_cast hj
    · rintro σ' ⟨hc', hI'⟩
      have hval : (v i +' k 1).val σ' = (j : ℤ) + 1 := by simp [hc']
      have hj' : (j : ℤ) + 1 ≤ n := by exact_mod_cast hj
      refine Ends.set ⟨trivial, ?_, ?_⟩ (by simp) ⟨?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |(v i +' k 1).val σ'| ≤ lim.word
        rw [hval, abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact hI'
  · rintro σ ⟨hc, hI⟩
    obtain ⟨hs, hv⟩ := bound n σ le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, done σ hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc, hv]
    exact lt_irrefl _
  · simp only [Cond.cost, Expr.cost]
    rw [Finset.sum_congr rfl (fun j _ => show 1 + hi.cost + 1 + 1 + (b j + 4) = hi.cost + b j + 7
      by ring)]
    ring

set_option maxHeartbeats 4000000 in
/-- **The row scan.** -/
theorem sr2gc_erow_meets {ip : ℕ} (hp : P[ip]? = some sr2gcERowBody)
    {μ : ℕ → ℤ} {EI ED REG MARK Q x st lo hi OEI OED nRd nI base : ℕ}
    {eIv eDv : ℕ → ℕ} {reg : Finset ℕ} {acc : List (ℕ × ℕ)}
    (L : Sr2gcELay lim OEI OED MARK nRd nI Q)
    (hrd : ∀ p, lo ≤ p → p < hi → μ (EI + p) = eIv p ∧ μ (ED + p) = eDv p ∧
      μ (REG + p) = (if p ∈ reg then 1 else 0) ∧ eIv p < nI ∧ eDv p < Q ∧
      EI + p < OEI ∧ ED + p < OEI ∧ REG + p < OEI)
    (hx : x < Q) (hst : ((st : ℕ) : ℤ) ≤ lim.word)
    (hpos : base + acc.length + (hi - lo) ≤ nRd)
    (hW : Sr2gcWr μ OEI OED base acc) (hM : Sr2gcMk μ MARK nI Q st acc) (hB : Sr2gcBd nI Q acc)
    (hN : acc.Nodup) :
    Meets lim P ip d [(EI : ℤ), (ED : ℤ), (REG : ℤ), (MARK : ℤ), (Q : ℤ), (x : ℤ), (st : ℤ),
        (lo : ℤ), (hi : ℤ), (OEI : ℤ), (OED : ℤ), ((base + acc.length : ℕ) : ℤ)] μ
      (100 * (hi - lo) + 10)
      (fun r μ' => ∃ acc' : List (ℕ × ℕ), r = ((base + acc'.length : ℕ) : ℤ) ∧
        Sr2gcWr μ' OEI OED base acc' ∧ Sr2gcMk μ' MARK nI Q st acc' ∧ Sr2gcBd nI Q acc' ∧
        acc'.Nodup ∧ acc'.length ≤ acc.length + (hi - lo) ∧
        (∀ e, e ∈ acc' ↔ e ∈ acc ∨ Sr2gcRowE eIv eDv reg Q x lo hi e) ∧
        ∀ a, ¬ Sr2gcEW OEI OED MARK nRd (nI * Q) (base + acc.length) a → μ' a = μ a) := by
  have hs := L.std
  have h1 := hs.space_le
  have h2 := hs.const_le
  have o1 := L.o1
  have o2 := L.o2
  have osp := L.sp
  have owQ := L.wQ
  refine Meets.of_body hp ?_
  unfold sr2gcERowBody
  set pos0 := base + acc.length with hpos0
  let I : ℕ → State → Prop := fun i σ => ∃ (acc' : List (ℕ × ℕ)) (μ' : ℕ → ℤ) (a b : ℤ) (p q : ℕ),
    p = lo + i ∧ q = base + acc'.length ∧ pos0 ≤ q ∧
    σ = ⟨frame (sr2gcERL EI ED REG MARK Q x st p hi OEI OED q a b), μ'⟩ ∧
    Sr2gcWr μ' OEI OED base acc' ∧ Sr2gcMk μ' MARK nI Q st acc' ∧ Sr2gcBd nI Q acc' ∧
    acc'.Nodup ∧ acc'.length ≤ acc.length + i ∧
    (∀ e, e ∈ acc' ↔ e ∈ acc ∨ Sr2gcRowE eIv eDv reg Q x lo (lo + i) e) ∧
    ∀ a, ¬ Sr2gcEW OEI OED MARK nRd (nI * Q) pos0 a → μ' a = μ a
  have hloop : Ends lim P d (.while (v 7 <' v 8)
    (.ite (M (v 2 +' v 7) =' k 1)
       (.set 13 (M (v 1 +' v 7)) ;;
        .ite (v 13 <' v 5) (.set 13 (v 13 +' v 4 -' v 5)) (.set 13 (v 13 -' v 5)) ;;
        .set 12 (M (v 0 +' v 7) *' v 4 +' v 13) ;;
        .ite (M (v 3 +' v 12) =' v 6) .skip
          (.store (v 3 +' v 12) (v 6) ;;
           .store (v 9 +' v 11) (M (v 0 +' v 7)) ;;
           .store (v 10 +' v 11) (v 13) ;;
           .set 11 (v 11 +' k 1)))
       .skip ;;
     .set 7 (v 7 +' k 1)))
      ⟨frame (sr2gcERL EI ED REG MARK Q x st lo hi OEI OED pos0 0 0), μ⟩
      ((hi - lo) * (3 + 1 + 90) + (3 + 1)) (I (hi - lo)) := by
    refine Ends.whileConst I (hi - lo) 90 ⟨acc, μ, 0, 0, lo, pos0, by omega, rfl, le_rfl, rfl, hW, hM, hB,
      hN, by omega,
      fun e => ⟨Or.inl, fun h => h.elim id fun ⟨_, h1, h2, _⟩ => absurd h2 (by omega)⟩,
      fun _ _ => rfl⟩ ?_ ?_ le_rfl
    · rintro i σ hin ⟨acc', μ', a, b, p, q, hpd, hqd, hq0, rfl, hW', hM', hB', hN', hlen', hmem', hfr'⟩
      have hp1 : p < hi := by omega
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hrd p (by omega) hp1
      have hkeep : ∀ y, y < OEI → μ' y = μ y := fun y hy => hfr' y (by unfold Sr2gcEW; omega)
      have m_reg : μ' (REG + p) = if p ∈ reg then 1 else 0 := by
        rw [hkeep _ r8]; exact r3
      have m_ed : μ' (ED + p) = eDv p := by rw [hkeep _ r7]; exact r2
      have m_ei : μ' (EI + p) = eIv p := by rw [hkeep _ r6]; exact r1
      have hq : q < nRd := by omega
      have hmemS : ∀ e, Sr2gcRowE eIv eDv reg Q x lo (lo + (i + 1)) e ↔
          Sr2gcRowE eIv eDv reg Q x lo (lo + i) e ∨ (p ∈ reg ∧ e = sr2gcPair eIv eDv Q x p) := by
        intro e
        constructor
        · rintro ⟨p', h1, h2, h3, h4⟩
          rcases Nat.lt_or_ge p' (lo + i) with h | h
          · exact Or.inl ⟨p', h1, h, h3, h4⟩
          · have : p' = p := by omega
            subst this; exact Or.inr ⟨h3, h4⟩
        · rintro (⟨p', h1, h2, h3, h4⟩ | ⟨h3, h4⟩)
          · exact ⟨p', h1, by omega, h3, h4⟩
          · exact ⟨p, by omega, by omega, h3, h4⟩
      refine ⟨by light_side [sr2gcERL], by simp [sr2gcERL]; omega, ?_⟩
      by_cases hr : p ∈ reg
      · have m1 : μ' (REG + p) = 1 := by rw [m_reg, if_pos hr]
        light_if c1 nc1 : (p ∈ reg) using sr2gcERL, m1, hr
        · obtain ⟨dd, hdd⟩ : ∃ dd, dd = sr2gcSub (eDv p) x Q := ⟨_, rfl⟩
          have hddQ : dd < Q := by rw [hdd]; exact sr2gc_sub_lt r5 hx
          light_set (eDv p : ℤ) using sr2gcERL, m_ed
          light_if c2 nc2 : (eDv p < x) using sr2gcERL
          on_goal 1 =>
            have hdd' : dd = eDv p + Q - x := by rw [hdd, sr2gcSub, if_pos c2]
            light_set (dd : ℤ) using sr2gcERL, hdd'
          on_goal 2 =>
            have hdd' : dd = eDv p - x := by rw [hdd, sr2gcSub, if_neg nc2]
            light_set (dd : ℤ) using sr2gcERL, hdd'
          all_goals
            obtain ⟨key, hkd⟩ : ∃ key, key = eIv p * Q + dd := ⟨_, rfl⟩
            have hkey : key < nI * Q := by rw [hkd]; exact sr2cr_lt_mul r4 hddQ
            have hkZ : (key : ℤ) = (eIv p : ℤ) * (Q : ℤ) + (dd : ℤ) := by rw [hkd]; push_cast; ring
            have hkZ0 : 0 ≤ (eIv p : ℤ) * (Q : ℤ) := by positivity
            have hkZ1 : (key : ℤ) < ((nI * Q : ℕ) : ℤ) := by exact_mod_cast hkey
            light_set (key : ℤ) using sr2gcERL, m_ei, hkZ
            have hmk : μ' (MARK + key) = (st : ℤ) ↔ (eIv p, dd) ∈ acc' := by
              rw [(hM' key hkey).2.2, ← sr2gc_mk_mem (μ := μ') (MARK := MARK) (st := st) hB' hddQ, hkd]
            light_if c3 nc3 : ((eIv p, dd) ∈ acc') using sr2gcERL, hmk
            · light_set ((p + 1 : ℕ) : ℤ) using sr2gcERL
              refine ⟨acc', μ', key, dd, p + 1, q, by omega, hqd, hq0, by simp [sr2gcERL], hW', hM', hB',
                hN', by omega, fun e => ?_, hfr'⟩
              have hc : sr2gcPair eIv eDv Q x p ∈ acc' := by rw [sr2gcPair, ← hdd]; exact c3
              rw [hmemS, hmem']
              constructor
              · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inl h)
              · rintro (h | h | ⟨_, rfl⟩)
                · exact Or.inl h
                · exact Or.inr h
                · exact (hmem' _).1 hc
            · have hps := sr2gc_push (e := (eIv p, dd)) o1 o2 (by omega) r4 hddQ hW' hM' nc3 hB'
              dsimp only at hps
              rw [← hkd, ← hqd] at hps
              obtain ⟨w1, w2, w3⟩ := hps
              light_store (MARK + key) (st : ℤ) using sr2gcERL
              have m_ei2 : Function.update μ' (MARK + key) (st : ℤ) (EI + p) = eIv p := by
                rw [Function.update_of_ne (by omega)]; exact m_ei
              light_store (OEI + q) (eIv p : ℤ) using sr2gcERL, m_ei2
              light_store (OED + q) (dd : ℤ) using sr2gcERL
              light_set ((q + 1 : ℕ) : ℤ) using sr2gcERL
              light_set ((p + 1 : ℕ) : ℤ) using sr2gcERL
              have hpe : sr2gcPair eIv eDv Q x p = (eIv p, dd) := by rw [sr2gcPair, hdd]
              refine ⟨acc' ++ [(eIv p, dd)], _, key, dd, p + 1, q + 1, by omega,
                by simp; omega, by omega, by simp [sr2gcERL], w1, w2, w3, ?_, by simp; omega,
                fun e => ?_, fun y hy => ?_⟩
              · exact List.Nodup.append hN' (List.nodup_singleton _) (List.disjoint_singleton.2 nc3)
              · rw [List.mem_append, List.mem_singleton, hmem', hmemS, hpe]
                constructor
                · rintro ((h | h) | h)
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr ⟨hr, h⟩)
                · rintro (h | h | ⟨_, h⟩)
                  · exact Or.inl (Or.inl h)
                  · exact Or.inl (Or.inr h)
                  · exact Or.inr h
              · unfold Sr2gcEW at hy
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega)]
                exact hfr' y (by unfold Sr2gcEW; omega)
        · exact absurd hr nc1
      · have m0 : μ' (REG + p) = 0 := by rw [m_reg, if_neg hr]
        light_if c1 nc1 : (p ∈ reg) using sr2gcERL, m0, hr
        · exact absurd c1 hr
        · light_set ((p + 1 : ℕ) : ℤ) using sr2gcERL
          refine ⟨acc', μ', a, b, p + 1, q, by omega, hqd, hq0, by simp [sr2gcERL], hW', hM', hB',
            hN', by omega, fun e => ?_, hfr'⟩
          rw [hmemS, hmem']
          constructor
          · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inl h)
          · rintro (h | h | ⟨h, _⟩)
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h hr
    · rintro σ ⟨acc', μ', a, b, p, q, hpd, hqd, hq0, rfl, rest⟩
      exact ⟨by light_side [sr2gcERL], by simp [sr2gcERL]; omega,
        ⟨acc', μ', a, b, p, q, hpd, hqd, hq0, rfl, rest⟩⟩
  rw [sr2gc_frame_pad]
  refine sr_next _ hloop (by omega) ?_
  rintro σ ⟨acc', μ', a, b, p, q, hpd, hqd, hq0, rfl, hW', hM', hB', hN', hlen', hmem', hfr'⟩
  refine Ends.setTo (q : ℤ) ?_ (by light_side [sr2gcERL]) (by light_time)
  refine ⟨acc', by simp [hqd], hW', hM', hB', hN', by omega, fun e => ?_, hfr'⟩
  rw [hmem']
  exact or_congr_right (sr2gc_rowE_hi fun p hp => ⟨fun h => by omega, fun h => by omega⟩)

end ram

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
# Shared-rows 2.8532298: S1b-2b, the `E` part of the group CSR (`ModSr2BandRound2GcsrEG`)

Prefix `sr2gc`. `sr2gcEGrpBody` runs the row scan (`sr2gcERowBody`) over the batch indices
`k ∈ [GOFF[g], GOFF[g+1])` of group `g`, with stamp `g + 1`; `sr2gcEPartBody` runs the groups and
writes the offsets `OEO[g+1]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The inputs of the `E` part, on plain functions. -/
structure Sr2gcEIn (μ : ℕ → ℤ) (EO EI ED ROWS GOFF XI REG nB nG numR nI Q OEI : ℕ)
    (eo eIv eDv rw xv go : ℕ → ℕ) (reg : Finset ℕ) : Prop where
  goE : go nG = nB
  gom : ∀ g < nG, go g ≤ go (g + 1)
  goM : ∀ g ≤ nG, μ (GOFF + g) = go g
  goA : GOFF + nG < OEI
  rwM : ∀ k < nB, μ (ROWS + k) = rw k ∧ μ (XI + k) = xv k ∧ rw k < numR ∧ xv k < Q ∧
    ROWS + k < OEI ∧ XI + k < OEI
  eoM : ∀ r ≤ numR, μ (EO + r) = eo r
  eoA : EO + numR < OEI
  eom : ∀ r < numR, eo r ≤ eo (r + 1)
  rd : ∀ k < nB, ∀ p, eo (rw k) ≤ p → p < eo (rw k + 1) →
    μ (EI + p) = eIv p ∧ μ (ED + p) = eDv p ∧ μ (REG + p) = (if p ∈ reg then 1 else 0) ∧
      eIv p < nI ∧ eDv p < Q ∧ EI + p < OEI ∧ ED + p < OEI ∧ REG + p < OEI

/-- Row length of batch index `k`. -/
def sr2gcRL (eo rw : ℕ → ℕ) (k : ℕ) : ℕ := eo (rw k + 1) - eo (rw k)

theorem sr2gc_go_le {go : ℕ → ℕ} {nG nB : ℕ} (goE : go nG = nB)
    (gom : ∀ g < nG, go g ≤ go (g + 1)) {g : ℕ} (hg : g ≤ nG) : go g ≤ nB := by
  have key : ∀ t, g + t ≤ nG → go g ≤ go (g + t) := by
    intro t
    induction t with
    | zero => intro _; exact le_rfl
    | succ t ih => intro h; exact (ih (by omega)).trans (gom _ (by omega))
  rw [← goE]
  have := key (nG - g) (by omega)
  rwa [show g + (nG - g) = nG by omega] at this

theorem sr2gc_grpE_succ {eo eIv eDv rw xv : ℕ → ℕ} {reg : Finset ℕ} {Q a b : ℕ} (hab : a ≤ b)
    (e : ℕ × ℕ) :
    Sr2gcGrpE eo eIv eDv rw xv reg Q a (b + 1) e ↔ Sr2gcGrpE eo eIv eDv rw xv reg Q a b e ∨
      Sr2gcRowE eIv eDv reg Q (xv b) (eo (rw b)) (eo (rw b + 1)) e := by
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    rcases Nat.lt_or_ge k b with h | h
    · exact Or.inl ⟨k, h1, h, h3⟩
    · have : k = b := by omega
      subst this; exact Or.inr h3
  · rintro (⟨k, h1, h2, h3⟩ | h)
    · exact ⟨k, h1, by omega, h3⟩
    · exact ⟨b, hab, by omega, h⟩

/-! ## 1. The group body -/

/-- **One group.** Args `[EO, EI, ED, Q, ROWS, GOFF, XI, REG, nG, OEO, OEI, OED, MARK, g, pos]`;
returns the new `pos`. Locals `15 k, 16 kend, 17 r, 18 x`. -/
def sr2gcEGrpBody (iR : ℕ) : Stmt :=
  .set 15 (M (v 5 +' v 13)) ;;
  .set 16 (M (v 5 +' v 13 +' k 1)) ;;
  .while (v 15 <' v 16)
    (.set 17 (M (v 4 +' v 15)) ;;
     .set 18 (M (v 6 +' v 15)) ;;
     .call iR [v 1, v 2, v 7, v 12, v 3, v 18, v 13 +' k 1, M (v 0 +' v 17),
       M (v 0 +' v 17 +' k 1), v 10, v 11, v 14] 14 ;;
     .set 15 (v 15 +' k 1)) ;;
  .set 0 (v 14)

/-- The locals of the group body. -/
abbrev sr2gcEGL (EO EI ED Q ROWS GOFF XI REG nG OEO OEI OED MARK g pos kk ke : ℕ) (r x : ℤ) :
    List ℤ :=
  [(EO : ℤ), (EI : ℤ), (ED : ℤ), (Q : ℤ), (ROWS : ℤ), (GOFF : ℤ), (XI : ℤ), (REG : ℤ), (nG : ℤ),
    (OEO : ℤ), (OEI : ℤ), (OED : ℤ), (MARK : ℤ), (g : ℤ), (pos : ℤ), (kk : ℤ), (ke : ℤ), r, x]

/-- Time of a group. -/
def sr2gcEGrpT (eo rw : ℕ → ℕ) (a b : ℕ) : ℕ :=
  ∑ k ∈ Finset.Ico a b, (100 * sr2gcRL eo rw k + 100) + 30

section ram

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **One group.** -/
theorem sr2gc_egrp_meets {iG iR : ℕ} (hpG : P[iG]? = some (sr2gcEGrpBody iR))
    (hpR : P[iR]? = some sr2gcERowBody) (hdp : d < lim.depth)
    {μ : ℕ → ℤ} {EO EI ED ROWS GOFF XI REG nB nG numR nI Q OEO OEI OED MARK nRd g base : ℕ}
    {eo eIv eDv rw xv go : ℕ → ℕ} {reg : Finset ℕ}
    (L : Sr2gcELay lim OEI OED MARK nRd nI Q)
    (H : Sr2gcEIn μ EO EI ED ROWS GOFF XI REG nB nG numR nI Q OEI eo eIv eDv rw xv go reg)
    (hg : g < nG) (hgw : ((g + 1 : ℕ) : ℤ) ≤ lim.word)
    (hmk : ∀ key < nI * Q, 0 ≤ μ (MARK + key) ∧ μ (MARK + key) ≤ g)
    (hpos : base + ∑ k ∈ Finset.Ico (go g) (go (g + 1)), sr2gcRL eo rw k ≤ nRd) :
    Meets lim P iG d [(EO : ℤ), (EI : ℤ), (ED : ℤ), (Q : ℤ), (ROWS : ℤ), (GOFF : ℤ), (XI : ℤ),
        (REG : ℤ), (nG : ℤ), (OEO : ℤ), (OEI : ℤ), (OED : ℤ), (MARK : ℤ), (g : ℤ), (base : ℤ)] μ
      (sr2gcEGrpT eo rw (go g) (go (g + 1)))
      (fun r μ' => ∃ acc : List (ℕ × ℕ), r = ((base + acc.length : ℕ) : ℤ) ∧
        Sr2gcWr μ' OEI OED base acc ∧ Sr2gcMk μ' MARK nI Q (g + 1) acc ∧ Sr2gcBd nI Q acc ∧
        acc.Nodup ∧ acc.length ≤ ∑ k ∈ Finset.Ico (go g) (go (g + 1)), sr2gcRL eo rw k ∧
        (∀ e, e ∈ acc ↔ Sr2gcGrpE eo eIv eDv rw xv reg Q (go g) (go (g + 1)) e) ∧
        ∀ a, ¬ Sr2gcEW OEI OED MARK nRd (nI * Q) base a → μ' a = μ a) := by
  have hs := L.std
  have h1 := hs.space_le
  have h2 := hs.const_le
  have o1 := L.o1
  have o2 := L.o2
  have osp := L.sp
  have goA := H.goA
  have eoA := H.eoA
  have hg1 : go (g + 1) ≤ nB := sr2gc_go_le H.goE H.gom (by omega)
  have hgm := H.gom g hg
  set n := go (g + 1) - go g with hn
  set S : ℕ → ℕ := fun j => ∑ t ∈ Finset.range j, sr2gcRL eo rw (go g + t) with hS
  have hSn : ∑ k ∈ Finset.Ico (go g) (go (g + 1)), sr2gcRL eo rw k = S n :=
    Finset.sum_Ico_eq_sum_range _ _ _
  have hSs : ∀ j, S (j + 1) = S j + sr2gcRL eo rw (go g + j) := fun j => Finset.sum_range_succ _ _
  have hSm : ∀ j ≤ n, S j ≤ S n := fun j hj =>
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hj)
  rw [hSn] at hpos ⊢
  have m0 : μ (GOFF + g) = go g := H.goM g hg.le
  have m1 : μ ((GOFF : ℤ) + (g : ℤ) + 1).toNat = go (g + 1) := by
    rw [show ((GOFF : ℤ) + (g : ℤ) + 1).toNat = GOFF + (g + 1) by omega]; exact H.goM _ hg
  obtain ⟨LT, hLTd⟩ : ∃ LT, LT = ∑ i ∈ Finset.range n, (4 + (100 * sr2gcRL eo rw (go g + i) + 90)) + 4 :=
    ⟨_, rfl⟩
  have hLT2 : LT + 24 ≤ sr2gcEGrpT eo rw (go g) (go (g + 1)) := by
    rw [hLTd, sr2gcEGrpT, Finset.sum_Ico_eq_sum_range, ← hn]
    have := Finset.sum_le_sum (s := Finset.range n)
      (f := fun i => 4 + (100 * sr2gcRL eo rw (go g + i) + 90))
      (g := fun i => 100 * sr2gcRL eo rw (go g + i) + 100) (fun i _ => by omega)
    omega
  refine Meets.of_body hpG ?_
  unfold sr2gcEGrpBody
  rw [sr2gc_frame_pad4]
  light_set (go g : ℤ) using m0
  light_set (go (g + 1) : ℤ) using m1
  rw [show setLocal (setLocal ([(EO : ℤ), (EI : ℤ), (ED : ℤ), (Q : ℤ), (ROWS : ℤ), (GOFF : ℤ),
    (XI : ℤ), (REG : ℤ), (nG : ℤ), (OEO : ℤ), (OEI : ℤ), (OED : ℤ), (MARK : ℤ), (g : ℤ),
    (base : ℤ)] ++ [0, 0, 0, 0]) 15 (go g : ℤ)) 16 (go (g + 1) : ℤ) =
    sr2gcEGL EO EI ED Q ROWS GOFF XI REG nG OEO OEI OED MARK g base (go g) (go (g + 1)) 0 0 by
    simp [sr2gcEGL]]
  let J : ℕ → State → Prop := fun j σ => ∃ (acc : List (ℕ × ℕ)) (μ' : ℕ → ℤ) (r x : ℤ) (kk q : ℕ),
    kk = go g + j ∧ q = base + acc.length ∧
    σ = ⟨frame (sr2gcEGL EO EI ED Q ROWS GOFF XI REG nG OEO OEI OED MARK g q kk (go (g + 1)) r x),
      μ'⟩ ∧
    Sr2gcWr μ' OEI OED base acc ∧ Sr2gcMk μ' MARK nI Q (g + 1) acc ∧ Sr2gcBd nI Q acc ∧
    acc.Nodup ∧ acc.length ≤ S j ∧
    (∀ e, e ∈ acc ↔ Sr2gcGrpE eo eIv eDv rw xv reg Q (go g) (go g + j) e) ∧
    ∀ a, ¬ Sr2gcEW OEI OED MARK nRd (nI * Q) base a → μ' a = μ a
  have hloop0 := Ends.while (lim := lim) (P := P) (d := d) (c := v 15 <' v 16)
    (s := .set 17 (M (v 4 +' v 15)) ;;
     .set 18 (M (v 6 +' v 15)) ;;
     .call iR [v 1, v 2, v 7, v 12, v 3, v 18, v 13 +' k 1, M (v 0 +' v 17),
       M (v 0 +' v 17 +' k 1), v 10, v 11, v 14] 14 ;;
     .set 15 (v 15 +' k 1))
    (σ := ⟨frame (sr2gcEGL EO EI ED Q ROWS GOFF XI REG nG OEO OEI OED MARK g base (go g)
      (go (g + 1)) 0 0), μ⟩) (Q := J n) J n (fun j => 100 * sr2gcRL eo rw (go g + j) + 90)
    ⟨[], μ, 0, 0, go g, base, by omega, by simp, rfl, fun t ht => by simp at ht,
      fun key hk => ⟨(hmk key hk).1, by have := (hmk key hk).2; push_cast; omega,
        ⟨fun h => by have := (hmk key hk).2; push_cast at h; omega,
         fun ⟨e, he, _⟩ => by simp at he⟩⟩,
      fun e he => by simp at he, List.nodup_nil, by simp,
      fun e => ⟨fun h => by simp at h, fun ⟨k, h1, h2, _⟩ => absurd h2 (by omega)⟩,
      fun _ _ => rfl⟩ ?_ ?_
  · have hloop := hloop0.mono (T' := LT) (by
      simp only [Cond.cost, Expr.cost, hLTd]; apply le_of_eq; ring_nf) (fun _ h => h)
    refine sr_next _ hloop (by light_time) ?_
    rintro σ ⟨acc, μ', r, x, kk, q, hkk, hq, rfl, hW, hM, hB, hN, hlen, hmem, hfr⟩
    rw [show go g + n = go (g + 1) by omega] at hmem
    refine Ends.setTo (q : ℤ) ?_ (by light_side [sr2gcEGL]) (by light_time)
    exact ⟨acc, by simp [hq], hW, hM, hB, hN, hlen, hmem, hfr⟩
  · rintro j σ hj ⟨acc, μ', r, x, kk, q, hkk, hq, rfl, hW, hM, hB, hN, hlen, hmem, hfr⟩
    have hk : kk < nB := by omega
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := H.rwM kk hk
    have hkeep : ∀ y, y < OEI → μ' y = μ y := fun y hy => hfr y (by unfold Sr2gcEW; omega)
    have m_r : μ' (ROWS + kk) = rw kk := by rw [hkeep _ w5]; exact w1
    have m_x : μ' (XI + kk) = xv kk := by rw [hkeep _ w6]; exact w2
    have m_lo : μ' (EO + rw kk) = eo (rw kk) := by
      rw [hkeep _ (by omega)]; exact H.eoM _ w3.le
    have m_hi : μ' ((EO : ℤ) + (rw kk : ℤ) + 1).toNat = eo (rw kk + 1) := by
      rw [show ((EO : ℤ) + (rw kk : ℤ) + 1).toNat = EO + (rw kk + 1) by omega,
        hkeep _ (by omega)]; exact H.eoM _ w3
    have hrd' : ∀ p, eo (rw kk) ≤ p → p < eo (rw kk + 1) →
        μ' (EI + p) = eIv p ∧ μ' (ED + p) = eDv p ∧ μ' (REG + p) = (if p ∈ reg then 1 else 0) ∧
        eIv p < nI ∧ eDv p < Q ∧ EI + p < OEI ∧ ED + p < OEI ∧ REG + p < OEI := by
      intro p hp1 hp2
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := H.rd kk hk p hp1 hp2
      exact ⟨by rw [hkeep _ a6]; exact a1, by rw [hkeep _ a7]; exact a2,
        by rw [hkeep _ a8]; exact a3, a4, a5, a6, a7, a8⟩
    have hSj := hSs j
    have hSj1 := hSm (j + 1) (by omega)
    have hposR : base + acc.length + (eo (rw kk + 1) - eo (rw kk)) ≤ nRd := by
      have : sr2gcRL eo rw (go g + j) = eo (rw kk + 1) - eo (rw kk) := by rw [← hkk]; rfl
      omega
    have hRL : sr2gcRL eo rw (go g + j) = eo (rw kk + 1) - eo (rw kk) := by rw [← hkk]; rfl
    refine ⟨by light_side [sr2gcEGL], by simp [sr2gcEGL]; omega, ?_⟩
    light_set (rw kk : ℤ) using sr2gcEGL, m_r
    light_set (xv kk : ℤ) using sr2gcEGL, m_x
    light_call (sr2gc_erow_meets (d := d + 1) (st := g + 1) hpR L hrd' w4 hgw hposR hW hM hB hN)
      using sr2gcEGL, hq, m_lo, m_hi with r2 μ2 ⟨acc2, hr2, hW2, hM2, hB2, hN2, hlen2, hmem2, hfr2⟩
    light_set ((kk + 1 : ℕ) : ℤ) using sr2gcEGL
    refine ⟨acc2, μ2, (rw kk : ℤ), (xv kk : ℤ), kk + 1, base + acc2.length, by omega, rfl,
      by simp [sr2gcEGL, hr2], hW2, hM2, hB2, hN2, ?_, fun e => ?_, fun a ha => ?_⟩
    · have : sr2gcRL eo rw (go g + j) = eo (rw kk + 1) - eo (rw kk) := by rw [← hkk]; rfl
      omega
    · rw [hmem2, hmem, show go g + (j + 1) = kk + 1 by omega,
        sr2gc_grpE_succ (by omega), show go g + j = kk by omega]
    · rw [hfr2 a (fun h => ha (by unfold Sr2gcEW at *; omega)), hfr a ha]
  · rintro σ ⟨acc, μ', r, x, kk, q, hkk, hq, rfl, rest⟩
    exact ⟨by light_side [sr2gcEGL], by simp [sr2gcEGL]; omega,
      ⟨acc, μ', r, x, kk, q, hkk, hq, rfl, rest⟩⟩

end ram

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
# Shared-rows 2.8532298: S1b-2b, all groups of the `E` part (`ModSr2BandRound2GcsrEP`)

Prefix `sr2gc`. `sr2gcEPartBody` writes `OEO[0] = 0`, then for every group `g` runs the group body
(`sr2gcEGrpBody`) and writes `OEO[g+1]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2gc_off_congr {f f' : ℕ → ℕ} {n : ℕ} (h : ∀ r < n, f r = f' r) :
    sr2bOff f n = sr2bOff f' n :=
  Finset.sum_congr rfl fun r hr => h r (Finset.mem_range.1 hr)

theorem Sr2gcEIn.congr {μ μ' : ℕ → ℤ} {EO EI ED ROWS GOFF XI REG nB nG numR nI Q A0 : ℕ}
    {eo eIv eDv rw xv go : ℕ → ℕ} {reg : Finset ℕ}
    (H : Sr2gcEIn μ EO EI ED ROWS GOFF XI REG nB nG numR nI Q A0 eo eIv eDv rw xv go reg)
    (h : ∀ a < A0, μ' a = μ a) :
    Sr2gcEIn μ' EO EI ED ROWS GOFF XI REG nB nG numR nI Q A0 eo eIv eDv rw xv go reg where
  goE := H.goE
  gom := H.gom
  goM g hg := by have := H.goA; rw [h _ (by omega)]; exact H.goM g hg
  goA := H.goA
  rwM k hk := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H.rwM k hk
    exact ⟨by rw [h _ a5]; exact a1, by rw [h _ a6]; exact a2, a3, a4, a5, a6⟩
  eoM r hr := by have := H.eoA; rw [h _ (by omega)]; exact H.eoM r hr
  eoA := H.eoA
  eom := H.eom
  rd k hk p h1 h2 := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := H.rd k hk p h1 h2
    exact ⟨by rw [h _ a6]; exact a1, by rw [h _ a7]; exact a2, by rw [h _ a8]; exact a3, a4, a5,
      a6, a7, a8⟩

theorem Sr2gcEIn.mono {μ : ℕ → ℤ} {EO EI ED ROWS GOFF XI REG nB nG numR nI Q A0 A1 : ℕ}
    {eo eIv eDv rw xv go : ℕ → ℕ} {reg : Finset ℕ}
    (H : Sr2gcEIn μ EO EI ED ROWS GOFF XI REG nB nG numR nI Q A0 eo eIv eDv rw xv go reg)
    (h : A0 ≤ A1) :
    Sr2gcEIn μ EO EI ED ROWS GOFF XI REG nB nG numR nI Q A1 eo eIv eDv rw xv go reg where
  goE := H.goE
  gom := H.gom
  goM := H.goM
  goA := by have := H.goA; omega
  rwM k hk := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H.rwM k hk
    exact ⟨a1, a2, a3, a4, by omega, by omega⟩
  eoM := H.eoM
  eoA := by have := H.eoA; omega
  eom := H.eom
  rd k hk p h1 h2 := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := H.rd k hk p h1 h2
    exact ⟨a1, a2, a3, a4, a5, by omega, by omega, by omega⟩

/-- **The `E` part.** Args `[EO, EI, ED, Q, ROWS, GOFF, XI, REG, nG, OEO, OEI, OED, MARK]`;
returns `0`. Locals `13 g, 14 pos`. -/
def sr2gcEPartBody (iG : ℕ) : Stmt :=
  .store (v 9) (k 0) ;;
  .set 14 (k 0) ;;
  Stmt.for 13 (v 8)
    (.call iG [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14] 14 ;;
     .store (v 9 +' v 13 +' k 1) (v 14)) ;;
  .set 0 (k 0)

abbrev sr2gcEPL (EO EI ED Q ROWS GOFF XI REG nG OEO OEI OED MARK g pos : ℕ) : List ℤ :=
  [(EO : ℤ), (EI : ℤ), (ED : ℤ), (Q : ℤ), (ROWS : ℤ), (GOFF : ℤ), (XI : ℤ), (REG : ℤ), (nG : ℤ),
    (OEO : ℤ), (OEI : ℤ), (OED : ℤ), (MARK : ℤ), (g : ℤ), (pos : ℤ)]

/-- Time of the `E` part. -/
def sr2gcEPartT (eo rw go : ℕ → ℕ) (nG : ℕ) : ℕ :=
  ∑ g ∈ Finset.range nG, (sr2gcEGrpT eo rw (go g) (go (g + 1)) + 40) + 20

section ram

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The `E` part.** -/
theorem sr2gc_epart_meets {iP iG iR : ℕ} (hpP : P[iP]? = some (sr2gcEPartBody iG))
    (hpG : P[iG]? = some (sr2gcEGrpBody iR)) (hpR : P[iR]? = some sr2gcERowBody)
    (hdp : d + 1 < lim.depth)
    {μ : ℕ → ℤ} {EO EI ED ROWS GOFF XI REG nB nG numR nI Q OEO OEI OED MARK nRd : ℕ}
    {eo eIv eDv rw xv go : ℕ → ℕ} {reg : Finset ℕ}
    (L : Sr2gcELay lim OEI OED MARK nRd nI Q)
    (H : Sr2gcEIn μ EO EI ED ROWS GOFF XI REG nB nG numR nI Q OEO eo eIv eDv rw xv go reg)
    (hOO : OEO + nG + 1 ≤ OEI)
    (hmk : ∀ key < nI * Q, μ (MARK + key) = 0)
    (hcnt : ∑ k ∈ Finset.range nB, sr2gcRL eo rw k ≤ nRd) :
    Meets lim P iP d [(EO : ℤ), (EI : ℤ), (ED : ℤ), (Q : ℤ), (ROWS : ℤ), (GOFF : ℤ), (XI : ℤ),
        (REG : ℤ), (nG : ℤ), (OEO : ℤ), (OEI : ℤ), (OED : ℤ), (MARK : ℤ)] μ
      (sr2gcEPartT eo rw go nG)
      (fun _ μ' => ∃ eR : ℕ → List (ℕ × ℕ),
        (∀ g < nG, (eR g).Nodup ∧ Sr2gcBd nI Q (eR g) ∧
          ∀ e, e ∈ eR g ↔ Sr2gcGrpE eo eIv eDv rw xv reg Q (go g) (go (g + 1)) e) ∧
        (∀ g ≤ nG, μ' (OEO + g) = (sr2bOff (fun g => (eR g).length) g : ℤ)) ∧
        (∀ g < nG, Sr2gcWr μ' OEI OED (sr2bOff (fun g => (eR g).length) g) (eR g)) ∧
        sr2bOff (fun g => (eR g).length) nG ≤ ∑ k ∈ Finset.range nB, sr2gcRL eo rw k ∧
        ∀ a, ¬ (OEO ≤ a ∧ a < OEO + nG + 1) → ¬ Sr2gcEW OEI OED MARK nRd (nI * Q) 0 a →
          μ' a = μ a) := by
  have hs := L.std
  have h1 := hs.space_le
  have h2 := hs.const_le
  have o1 := L.o1
  have o2 := L.o2
  have osp := L.sp
  have goA := H.goA
  have hnB : go nG = nB := H.goE
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ, T = fun j => sr2gcEGrpT eo rw (go j) (go (j + 1)) := ⟨_, rfl⟩
  have hTj : ∀ j, sr2gcEGrpT eo rw (go j) (go (j + 1)) = T j := fun j => by rw [hT]
  have hc8 : (v 8).cost = 1 := rfl
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ Finset.range nG, (T j + 40) := ⟨_, rfl⟩
  have hsum : ∑ j ∈ Finset.range nG, ((v 8).cost + (T j + 30) + 7) ≤ S := by
    rw [hS]; exact Finset.sum_le_sum fun j _ => by rw [hc8]; omega
  let I : ℕ → State → Prop := fun g σ => ∃ (eR : ℕ → List (ℕ × ℕ)) (μ' : ℕ → ℤ) (pos : ℕ),
    pos = sr2bOff (fun g => (eR g).length) g ∧
    σ = ⟨frame (sr2gcEPL EO EI ED Q ROWS GOFF XI REG nG OEO OEI OED MARK g pos), μ'⟩ ∧
    (∀ g' < g, (eR g').Nodup ∧ Sr2gcBd nI Q (eR g') ∧
      ∀ e, e ∈ eR g' ↔ Sr2gcGrpE eo eIv eDv rw xv reg Q (go g') (go (g' + 1)) e) ∧
    (∀ g' ≤ g, μ' (OEO + g') = (sr2bOff (fun g => (eR g).length) g' : ℤ)) ∧
    (∀ g' < g, Sr2gcWr μ' OEI OED (sr2bOff (fun g => (eR g).length) g') (eR g')) ∧
    (∀ key < nI * Q, 0 ≤ μ' (MARK + key) ∧ μ' (MARK + key) ≤ g) ∧
    pos ≤ ∑ k ∈ Finset.range (go g), sr2gcRL eo rw k ∧
    ∀ a, ¬ (OEO ≤ a ∧ a < OEO + nG + 1) → ¬ Sr2gcEW OEI OED MARK nRd (nI * Q) 0 a → μ' a = μ a
  refine Meets.of_body hpP ?_
  unfold sr2gcEPartBody sr2gcEPartT
  simp only [hTj]
  rw [← hS, sr2gc_frame_pad]
  light_store OEO (0 : ℤ)
  light_set (0 : ℤ)
  rw [show setLocal ([(EO : ℤ), (EI : ℤ), (ED : ℤ), (Q : ℤ), (ROWS : ℤ), (GOFF : ℤ),
      (XI : ℤ), (REG : ℤ), (nG : ℤ), (OEO : ℤ), (OEI : ℤ), (OED : ℤ), (MARK : ℤ)] ++ [0, 0]) 14 0 =
      sr2gcEPL EO EI ED Q ROWS GOFF XI REG nG OEO OEI OED MARK 0 0 by simp [sr2gcEPL]]
  have hloop := sr2gc_for_var (lim := lim) (P := P) (d := d) (i := 13) (hi := v 8)
    (body := .call iG [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13,
      v 14] 14 ;; .store (v 9 +' v 13 +' k 1) (v 14))
    (σ := ⟨frame (sr2gcEPL EO EI ED Q ROWS GOFF XI REG nG OEO OEI OED MARK 0 0),
      Function.update μ OEO 0⟩)
    (Q := I nG) I nG (fun j => T j + 30) ?_ ?_ (fun σ _ h => h) ?_ (by omega)
  · refine sr_next _ (hloop.mono (T' := S + 6) (by omega) fun _ h => h) (by light_time) ?_
    rintro σ ⟨eR, μ', pos, hpos, rfl, hE, hO, hW, hM, hcnt', hfr⟩
    refine Ends.setTo 0 ?_ (by light_side [sr2gcEPL]) (by light_time)
    exact ⟨eR, hE, hO, hW, by rw [← hpos, ← hnB]; exact hcnt', hfr⟩
  · refine ⟨fun _ => [], Function.update μ OEO 0, 0, by simp [sr2bOff], ?_,
      fun g' h => absurd h (by omega), fun g' hg' => ?_, fun g' h => absurd h (by omega),
      fun key hk => ?_, by simp, fun a ha hb => ?_⟩
    · simp [update_frame_setLocal, sr2gcEPL]
    · rw [Nat.le_zero.1 hg']; simp [sr2bOff]
    · rw [Function.update_of_ne (by omega), hmk key hk]; simp
    · rw [Function.update_of_ne (by omega)]
  · rintro j σ hj hc ⟨eR, μ', pos, hpos, rfl, hE, hO, hW, hM, hcnt', hfr⟩
    have hOEO : ∀ a, a < OEO → μ' a = μ a := fun a ha =>
      hfr a (by omega) (fun h => by unfold Sr2gcEW at h; omega)
    have H' := (H.congr hOEO).mono (show OEO ≤ OEI by omega)
    have hgw : ((j + 1 : ℕ) : ℤ) ≤ lim.word := by
      have : ((j + 1 : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (show j + 1 ≤ lim.space by omega)
      omega
    have hgj := H.gom j hj
    have hg1 : go (j + 1) ≤ nB := sr2gc_go_le H.goE H.gom (by omega)
    have hsplit := Finset.sum_range_add_sum_Ico (sr2gcRL eo rw) hgj
    have hsub : ∑ k ∈ Finset.range (go (j + 1)), sr2gcRL eo rw k ≤
        ∑ k ∈ Finset.range nB, sr2gcRL eo rw k :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hg1)
    have hposR : pos + ∑ k ∈ Finset.Ico (go j) (go (j + 1)), sr2gcRL eo rw k ≤ nRd := by omega
    have hTjj := hTj j
    light_call (sr2gc_egrp_meets (d := d + 1) (base := pos) (OEO := OEO) hpG hpR (by omega) L H' hj hgw hM hposR)
      using sr2gcEPL with r2 μ2 ⟨acc, rfl, hW2, hM2, hB2, hN2, hlen2, hmem2, hfr2⟩
    have hjA : OEO + j + 1 < OEI := by omega
    light_store (OEO + j + 1) ((pos + acc.length : ℕ) : ℤ) using sr2gcEPL
    have hoff : ∀ g' ≤ j, sr2bOff (fun g => ((fun g => if g = j then acc else eR g) g).length) g' =
        sr2bOff (fun g => (eR g).length) g' := fun g' hg' =>
      sr2gc_off_congr fun r hr => by simp only [if_neg (show r ≠ j by omega)]
    have hoff1 : sr2bOff (fun g => ((fun g => if g = j then acc else eR g) g).length) (j + 1) =
        pos + acc.length := by
      rw [sr2bOff_succ, hoff j le_rfl, ← hpos]; simp
    have hfr2' : ∀ a, a < OEI + pos → μ2 a = μ' a := fun a ha =>
      hfr2 a (fun h => by unfold Sr2gcEW at h; omega)
    refine ⟨by simp [sr2gcEPL], fun g => if g = j then acc else eR g,
      Function.update μ2 (OEO + j + 1) ((pos + acc.length : ℕ) : ℤ), pos + acc.length, hoff1.symm,
      ?_, fun g' hg' => ?_, fun g' hg' => ?_, fun g' hg' => ?_, fun key hk => ?_, ?_,
      fun a ha hb => ?_⟩
    · simp [update_frame_setLocal, sr2gcEPL]
    · rcases Nat.lt_or_ge g' j with h | h
      · simp only [if_neg (show g' ≠ j by omega)]; exact hE g' h
      · obtain rfl : g' = j := by omega
        simp only [if_pos rfl]; exact ⟨hN2, hB2, hmem2⟩
    · rcases Nat.lt_or_ge g' (j + 1) with h | h
      · rw [Function.update_of_ne (by omega), hfr2' _ (by omega), hO g' (by omega), hoff g' (by omega)]
      · obtain rfl : g' = j + 1 := by omega
        rw [show OEO + (j + 1) = OEO + j + 1 by omega, Function.update_self, hoff1]
    · rcases Nat.lt_or_ge g' j with h | h
      · rw [hoff g' h.le]; simp only [if_neg (show g' ≠ j by omega)]
        have hm := sr2bOff_mono (fun g => (eR g).length) (show g' + 1 ≤ j by omega)
        rw [sr2bOff_succ, ← hpos] at hm
        intro t ht
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          hfr2' _ (by omega), hfr2 _ (fun h => by unfold Sr2gcEW at h; omega)]
        exact hW g' h t ht
      · obtain rfl : g' = j := by omega
        rw [hoff g' le_rfl, ← hpos]; simp only [if_pos rfl]
        intro t ht
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hW2 t ht
    · obtain ⟨m1, m2, -⟩ := hM2 key hk
      rw [Function.update_of_ne (by omega)]
      exact ⟨m1, by exact_mod_cast m2⟩
    · omega
    · rw [Function.update_of_ne (by omega), hfr2 a (fun h => hb (by unfold Sr2gcEW at h ⊢; omega)),
        hfr a ha hb]
  · rintro j σ hj hc ⟨eR, μ', pos, hpos, rfl, -⟩
    exact ⟨trivial, by simp [sr2gcEPL]⟩

end ram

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
# Shared-rows 2.8532298: S1b-2b, the `L` rows and the scan (`ModSr2BandRound2GcsrL`)

Prefix `sr2gc`. `sr2gcLRowBody` stamps `BUF[(LV[q] + x) mod Q] := st` for the list cells
`q ∈ [lo, hi)`; `sr2gcLScanBody` appends, in increasing order, every `y < Q` with `BUF[y] = st` at
`OLV + pos`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The buffer holds stamps in `[0, st]`, and `st` exactly on `S`. -/
def Sr2gcBuf (μ : ℕ → ℤ) (BUF Q st : ℕ) (S : ℕ → Prop) : Prop :=
  ∀ y < Q, 0 ≤ μ (BUF + y) ∧ μ (BUF + y) ≤ st ∧ (μ (BUF + y) = st ↔ S y)

/-- **One list row.** Args `[LV, BUF, Q, x, st, lo, hi]`; returns `0`. Local `7 y`. -/
def sr2gcLRowBody : Stmt :=
  .while (v 5 <' v 6)
    (.set 7 (M (v 0 +' v 5) +' v 3) ;;
     .ite (v 7 <' v 2) .skip (.set 7 (v 7 -' v 2)) ;;
     .store (v 1 +' v 7) (v 4) ;;
     .set 5 (v 5 +' k 1)) ;;
  .set 0 (k 0)

/-- **The scan.** Args `[BUF, Q, st, OLV, pos]`; returns the new `pos`. Local `5 y`. -/
def sr2gcLScanBody : Stmt :=
  Stmt.for 5 (v 1)
    (.ite (M (v 0 +' v 5) =' v 2) (.store (v 3 +' v 4) (v 5) ;; .set 4 (v 4 +' k 1)) .skip) ;;
  .set 0 (v 4)

abbrev sr2gcLRL (LV BUF Q x st q hi : ℕ) (y : ℤ) : List ℤ :=
  [(LV : ℤ), (BUF : ℤ), (Q : ℤ), (x : ℤ), (st : ℤ), (q : ℤ), (hi : ℤ), y]

abbrev sr2gcLSL (BUF Q st OLV pos y : ℕ) : List ℤ :=
  [(BUF : ℤ), (Q : ℤ), (st : ℤ), (OLV : ℤ), (pos : ℤ), (y : ℤ)]

theorem sr2gc_frame_pad1 (l : List ℤ) : frame l = frame (l ++ [0]) := by
  have := frame_append_zeros l 1
  simpa using this.symm

/-- `l` is written at `OLV + pos`. -/
def Sr2gcLW (μ : ℕ → ℤ) (OLV pos : ℕ) (l : List ℕ) : Prop :=
  ∀ t (ht : t < l.length), μ (OLV + (pos + t)) = ((l[t] : ℕ) : ℤ)

theorem sr2gc_LW_snoc {μ : ℕ → ℤ} {OLV pos : ℕ} {l : List ℕ} (hW : Sr2gcLW μ OLV pos l) (x : ℕ) :
    Sr2gcLW (Function.update μ (OLV + (pos + l.length)) (x : ℤ)) OLV pos (l ++ [x]) := by
  intro t ht
  rw [List.length_append, List.length_singleton] at ht
  rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | ht
  · rw [List.getElem_append_left ht, Function.update_of_ne (by omega)]; exact hW t ht
  · subst ht
    rw [List.getElem_append_right (by omega)]
    simp

theorem sr2gc_filter_succ (S : ℕ → Prop) [DecidablePred S] (j : ℕ) :
    (List.range (j + 1)).filter (fun y => decide (S y)) =
      (List.range j).filter (fun y => decide (S y)) ++ (if S j then [j] else []) := by
  rw [List.range_succ, List.filter_append]
  by_cases h : S j <;> simp [h]

theorem sr2gc_filter_len_le (S : ℕ → Prop) [DecidablePred S] (j : ℕ) :
    ((List.range j).filter (fun y => decide (S y))).length ≤ j :=
  (List.length_filter_le _ _).trans (by simp)

section ram

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **One list row.** -/
theorem sr2gc_lrow_meets {ip : ℕ} (hp : P[ip]? = some sr2gcLRowBody)
    {μ : ℕ → ℤ} {LV BUF Q x st lo hi : ℕ} {lv : ℕ → ℕ} {S : ℕ → Prop}
    (hs : Std lim) (hsp : BUF + Q ≤ lim.space) (hwQ : ((2 * Q : ℕ) : ℤ) ≤ lim.word)
    (hst : ((st : ℕ) : ℤ) ≤ lim.word)
    (hrd : ∀ q, lo ≤ q → q < hi → μ (LV + q) = lv q ∧ lv q < Q ∧ LV + q < BUF)
    (hx : x < Q) (hB : Sr2gcBuf μ BUF Q st S) :
    Meets lim P ip d [(LV : ℤ), (BUF : ℤ), (Q : ℤ), (x : ℤ), (st : ℤ), (lo : ℤ), (hi : ℤ)] μ
      (30 * (hi - lo) + 10)
      (fun r μ' => r = 0 ∧ Sr2gcBuf μ' BUF Q st (fun y => S y ∨ Sr2gcRowL lv Q x lo hi y) ∧
        ∀ a, (a < BUF ∨ BUF + Q ≤ a) → μ' a = μ a) := by
  have h1 := hs.space_le
  have h2 := hs.const_le
  refine Meets.of_body hp ?_
  unfold sr2gcLRowBody
  let I : ℕ → State → Prop := fun i σ => ∃ (μ' : ℕ → ℤ) (y : ℤ) (q : ℕ), q = lo + i ∧
    σ = ⟨frame (sr2gcLRL LV BUF Q x st q hi y), μ'⟩ ∧
    Sr2gcBuf μ' BUF Q st (fun y => S y ∨ Sr2gcRowL lv Q x lo q y) ∧
    ∀ a, (a < BUF ∨ BUF + Q ≤ a) → μ' a = μ a
  have hloop : Ends lim P d (.while (v 5 <' v 6)
    (.set 7 (M (v 0 +' v 5) +' v 3) ;;
     .ite (v 7 <' v 2) .skip (.set 7 (v 7 -' v 2)) ;;
     .store (v 1 +' v 7) (v 4) ;;
     .set 5 (v 5 +' k 1)))
      ⟨frame (sr2gcLRL LV BUF Q x st lo hi 0), μ⟩
      ((hi - lo) * (3 + 1 + 25) + (3 + 1)) (I (hi - lo)) := by
    refine Ends.whileConst I (hi - lo) 25 ⟨μ, 0, lo, by omega, rfl, fun y hy => ?_,
      fun _ _ => rfl⟩ ?_ ?_ le_rfl
    · obtain ⟨b1, b2, b3⟩ := hB y hy
      refine ⟨b1, b2, ?_⟩
      rw [b3]
      exact ⟨Or.inl, fun h => h.elim id fun ⟨_, h1, h2, _⟩ => absurd h2 (by omega)⟩
    · rintro i σ hin ⟨μ', yy, q, hqd, rfl, hB', hfr⟩
      obtain ⟨r1, r2, r3⟩ := hrd q (by omega) (by omega)
      have m_lv : μ' (LV + q) = lv q := by rw [hfr _ (Or.inl r3)]; exact r1
      refine ⟨by light_side [sr2gcLRL], by simp [sr2gcLRL]; omega, ?_⟩
      obtain ⟨y, hyd⟩ : ∃ y, y = sr2gcAdd (lv q) x Q := ⟨_, rfl⟩
      have hyQ : y < Q := by rw [hyd]; exact sr2gc_add_lt r2 hx
      light_set ((lv q + x : ℕ) : ℤ) using sr2gcLRL, m_lv
      light_if c1 nc1 : (lv q + x < Q) using sr2gcLRL
      on_goal 1 =>
        have hy' : y = lv q + x := by rw [hyd, sr2gcAdd, if_pos c1]
        rw [show (((lv q + x : ℕ) : ℤ)) = (y : ℤ) by rw [hy']]
      on_goal 2 =>
        have hy' : y = lv q + x - Q := by rw [hyd, sr2gcAdd, if_neg nc1]
        light_set (y : ℤ) using sr2gcLRL, hy'
      all_goals
        light_store (BUF + y) (st : ℤ) using sr2gcLRL
        light_set ((q + 1 : ℕ) : ℤ) using sr2gcLRL
        refine ⟨Function.update μ' (BUF + y) (st : ℤ), (y : ℤ), q + 1, by omega, by simp [sr2gcLRL], fun y' hy' => ?_, fun a ha => ?_⟩
        · by_cases hyy : y' = y
          · subst hyy
            rw [Function.update_self]
            refine ⟨by positivity, le_rfl, ?_⟩
            simp only [true_iff]
            exact Or.inr ⟨q, by omega, by omega, hyd⟩
          · rw [Function.update_of_ne (by omega)]
            obtain ⟨b1, b2, b3⟩ := hB' y' hy'
            refine ⟨b1, b2, ?_⟩
            rw [b3]
            constructor
            · rintro (h | ⟨q', h1, h2, h3⟩)
              · exact Or.inl h
              · exact Or.inr ⟨q', h1, by omega, h3⟩
            · rintro (h | ⟨q', h1, h2, h3⟩)
              · exact Or.inl h
              · rcases Nat.lt_or_ge q' q with h | h
                · exact Or.inr ⟨q', h1, h, h3⟩
                · have : q' = q := by omega
                  subst this
                  exact absurd (h3.trans hyd.symm) hyy
        · rw [Function.update_of_ne (by omega)]; exact hfr a ha
    · rintro σ ⟨μ', yy, q, hqd, rfl, rest⟩
      exact ⟨by light_side [sr2gcLRL], by simp [sr2gcLRL]; omega, ⟨μ', yy, q, hqd, rfl, rest⟩⟩
  rw [sr2gc_frame_pad1]
  refine sr_next _ hloop (by omega) ?_
  rintro σ ⟨μ', yy, q, hqd, rfl, hB', hfr⟩
  refine Ends.setTo 0 ?_ (by light_side [sr2gcLRL]) (by light_time)
  refine ⟨by simp, fun y hy => ?_, hfr⟩
  obtain ⟨b1, b2, b3⟩ := hB' y hy
  refine ⟨b1, b2, ?_⟩
  rw [b3]
  refine or_congr_right ⟨fun ⟨q', h1, h2, h3⟩ => ⟨q', h1, by omega, h3⟩,
    fun ⟨q', h1, h2, h3⟩ => ⟨q', h1, by omega, h3⟩⟩

set_option maxHeartbeats 4000000 in
/-- **The scan.** -/
theorem sr2gc_lscan_meets {ip : ℕ} (hp : P[ip]? = some sr2gcLScanBody)
    {μ : ℕ → ℤ} {BUF Q st OLV pos : ℕ} {S : ℕ → Prop} [DecidablePred S]
    (hs : Std lim) (hsp : BUF + Q ≤ lim.space) (hQw : ((2 * Q : ℕ) : ℤ) ≤ lim.word)
    (hB : ∀ y < Q, (μ (BUF + y) = st ↔ S y)) (hO : OLV + pos + Q ≤ BUF) :
    Meets lim P ip d [(BUF : ℤ), (Q : ℤ), (st : ℤ), (OLV : ℤ), (pos : ℤ)] μ (30 * Q + 10)
      (fun r μ' => r = ((pos + ((List.range Q).filter fun y => decide (S y)).length : ℕ) : ℤ) ∧
        Sr2gcLW μ' OLV pos ((List.range Q).filter fun y => decide (S y)) ∧
        ∀ a, (a < OLV + pos ∨ OLV + pos + ((List.range Q).filter fun y => decide (S y)).length ≤ a) →
          μ' a = μ a) := by
  have h1 := hs.space_le
  have h2 := hs.const_le
  refine Meets.of_body hp ?_
  unfold sr2gcLScanBody
  rw [sr2gc_frame_pad1]
  let F : ℕ → List ℕ := fun j => (List.range j).filter fun y => decide (S y)
  let I : ℕ → State → Prop := fun j σ => ∃ (μ' : ℕ → ℤ) (pp : ℕ), pp = pos + (F j).length ∧
    σ = ⟨frame (sr2gcLSL BUF Q st OLV pp j), μ'⟩ ∧ Sr2gcLW μ' OLV pos (F j) ∧
    ∀ a, (a < OLV + pos ∨ OLV + pos + (F j).length ≤ a) → μ' a = μ a
  refine sr_next (Q * (1 + 16 + 7) + 1 + 5) (Ends.for I Q 16 ?_ ?_ (Q := I Q) (fun σ _ h => h) ?_
    (by omega) le_rfl) (by omega) ?_
  · exact ⟨μ, pos, by simp [F], by simp [update_frame_setLocal, sr2gcLSL],
      fun t ht => by simp [F] at ht, fun _ _ => rfl⟩
  · rintro j σ hj hc ⟨μ', pp, hpp, rfl, hW, hfr⟩
    have hFl : (F j).length ≤ j := sr2gc_filter_len_le S j
    have hFs : F (j + 1) = F j ++ (if S j then [j] else []) := sr2gc_filter_succ S j
    have hBj : μ' (BUF + j) = st ↔ S j := by rw [hfr _ (Or.inr (by omega))]; exact hB j hj
    by_cases hS : S j
    · light_if c1 nc1 : (S j) using sr2gcLSL, hBj, hS
      · light_store (OLV + pp) (j : ℤ) using sr2gcLSL
        light_set ((pp + 1 : ℕ) : ℤ) using sr2gcLSL
        refine ⟨by simp [sr2gcLSL], Function.update μ' (OLV + pp) (j : ℤ), pp + 1, ?_,
          by simp [update_frame_setLocal, sr2gcLSL], ?_, fun a ha => ?_⟩
        · rw [hFs, if_pos hS]; simp; omega
        · rw [hFs, if_pos hS, hpp]
          exact sr2gc_LW_snoc hW j
        · rw [hFs, if_pos hS] at ha
          simp only [List.length_append, List.length_singleton] at ha
          rw [Function.update_of_ne (by omega)]; exact hfr a (by omega)
      · exact absurd hS nc1
    · light_if c1 nc1 : (S j) using sr2gcLSL, hBj, hS
      · exact absurd c1 hS
      · light_skip
        refine ⟨by simp [sr2gcLSL], μ', pp, ?_, by simp [update_frame_setLocal, sr2gcLSL], ?_,
          fun a ha => ?_⟩
        · rw [hFs, if_neg hS]; simp; omega
        · rw [hFs, if_neg hS, List.append_nil]; exact hW
        · rw [hFs, if_neg hS, List.append_nil] at ha; exact hfr a ha
  · rintro j σ hj hc ⟨μ', pp, hpp, rfl, -⟩
    exact ⟨by light_side [sr2gcLSL], by simp [sr2gcLSL]⟩
  · rintro σ ⟨μ', pp, hpp, rfl, hW, hfr⟩
    refine Ends.setTo (pp : ℤ) ?_ (by light_side [sr2gcLSL]) (by light_time)
    exact ⟨by simp [hpp, F], hW, hfr⟩

end ram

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
# Shared-rows 2.8532298: S1b-2b, the `L` cells of the group CSR (`ModSr2BandRound2GcsrLC`)

Prefix `sr2gc`. `sr2gcLCellBody` builds the group list of the flat cell `idx = g·numJ + j`: it
stamps `st = idx + 1` at the rotated values of the lists `(rows k, j)`, `k ∈ [GOFF[g], GOFF[g+1])`
(`sr2gcLRowBody`), scans the stamps in order (`sr2gcLScanBody`) and writes `OLO[idx + 1]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The inputs of the `L` part, on plain functions. -/
structure Sr2gcLIn (μ : ℕ → ℤ) (LO LV ROWS GOFF XI nB nG numR numJ Q A0 : ℕ)
    (lo lv rw xv go : ℕ → ℕ) : Prop where
  goE : go nG = nB
  gom : ∀ g < nG, go g ≤ go (g + 1)
  goM : ∀ g ≤ nG, μ (GOFF + g) = go g
  goA : GOFF + nG < A0
  rwM : ∀ k < nB, μ (ROWS + k) = rw k ∧ μ (XI + k) = xv k ∧ rw k < numR ∧ xv k < Q ∧
    ROWS + k < A0 ∧ XI + k < A0
  loM : ∀ c ≤ numR * numJ, μ (LO + c) = lo c
  loA : LO + numR * numJ < A0
  lom : ∀ c < numR * numJ, lo c ≤ lo (c + 1)
  lvM : ∀ q < lo (numR * numJ), μ (LV + q) = lv q ∧ lv q < Q
  lvA : ∀ q < lo (numR * numJ), LV + q < A0
  hlen : ∀ r < numR, ∀ j < numJ, lo (r * numJ + j + 1) - lo (r * numJ + j) ≤ Q

theorem sr2gc_mono_le {f : ℕ → ℕ} {N : ℕ} (h : ∀ c < N, f c ≤ f (c + 1)) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ N) : f a ≤ f b := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (ih (by omega)).trans (h _ (by omega))

theorem sr2gc_buf_congr {μ : ℕ → ℤ} {BUF Q st : ℕ} {S S' : ℕ → Prop} (hB : Sr2gcBuf μ BUF Q st S)
    (h : ∀ y < Q, S y ↔ S' y) : Sr2gcBuf μ BUF Q st S' := fun y hy => by
  obtain ⟨b1, b2, b3⟩ := hB y hy
  exact ⟨b1, b2, b3.trans (h y hy)⟩

theorem sr2gc_grpL_succ {lo lv rw xv : ℕ → ℕ} {numJ Q a b j : ℕ} (hab : a ≤ b) (y : ℕ) :
    Sr2gcGrpL lo lv rw xv numJ Q a (b + 1) j y ↔ Sr2gcGrpL lo lv rw xv numJ Q a b j y ∨
      Sr2gcRowL lv Q (xv b) (lo (rw b * numJ + j)) (lo (rw b * numJ + j + 1)) y := by
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    rcases Nat.lt_or_ge k b with h | h
    · exact Or.inl ⟨k, h1, h, h3⟩
    · have : k = b := by omega
      subst this; exact Or.inr h3
  · rintro (⟨k, h1, h2, h3⟩ | h)
    · exact ⟨k, h1, by omega, h3⟩
    · exact ⟨b, hab, by omega, h⟩

/-- **One cell.** Args `[LO, LV, numJ, Q, ROWS, GOFF, XI, nG, OLO, OLV, BUF, g, j, pos]`; returns
the new `pos`. Locals `14 st, 15 k, 16 kend, 17 x, 18 c`. -/
def sr2gcLCellBody (iR iS : ℕ) : Stmt :=
  .set 14 (v 11 *' v 2 +' v 12 +' k 1) ;;
  .set 15 (M (v 5 +' v 11)) ;;
  .set 16 (M (v 5 +' v 11 +' k 1)) ;;
  .while (v 15 <' v 16)
    (.set 18 (M (v 4 +' v 15) *' v 2 +' v 12) ;;
     .set 17 (M (v 6 +' v 15)) ;;
     .call iR [v 1, v 10, v 3, v 17, v 14, M (v 0 +' v 18), M (v 0 +' v 18 +' k 1)] 17 ;;
     .set 15 (v 15 +' k 1)) ;;
  .call iS [v 10, v 3, v 14, v 9, v 13] 13 ;;
  .store (v 8 +' v 14) (v 13) ;;
  .set 0 (v 13)

abbrev sr2gcLCL (LO LV numJ Q ROWS GOFF XI nG OLO OLV BUF g j pos st kk ke : ℕ) (x c : ℤ) :
    List ℤ :=
  [(LO : ℤ), (LV : ℤ), (numJ : ℤ), (Q : ℤ), (ROWS : ℤ), (GOFF : ℤ), (XI : ℤ), (nG : ℤ), (OLO : ℤ),
    (OLV : ℤ), (BUF : ℤ), (g : ℤ), (j : ℤ), (pos : ℤ), (st : ℤ), (kk : ℤ), (ke : ℤ), x, c]

/-- Time of a cell. -/
def sr2gcCellT (Q a b : ℕ) : ℕ := (b - a) * (30 * Q + 60) + 30 * Q + 60

theorem sr2gc_frame_pad5 (l : List ℤ) : frame l = frame (l ++ [0, 0, 0, 0, 0]) := by
  have := frame_append_zeros l 5
  simpa using this.symm

section ram

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- **One cell.** -/
theorem sr2gc_lcell_meets {iC iR iS : ℕ} (hpC : P[iC]? = some (sr2gcLCellBody iR iS))
    (hpR : P[iR]? = some sr2gcLRowBody) (hpS : P[iS]? = some sr2gcLScanBody) (hdp : d < lim.depth)
    {μ : ℕ → ℤ} {LO LV ROWS GOFF XI nB nG numR numJ Q OLO OLV BUF g j pos : ℕ}
    {lo lv rw xv go : ℕ → ℕ}
    (hs : Std lim) (H : Sr2gcLIn μ LO LV ROWS GOFF XI nB nG numR numJ Q OLO lo lv rw xv go)
    (hg : g < nG) (hj : j < numJ)
    (hO1 : OLO + nG * numJ + 1 ≤ OLV) (hO2 : OLV + pos + Q ≤ BUF) (hsp : BUF + Q ≤ lim.space)
    (hwQ : ((2 * Q : ℕ) : ℤ) ≤ lim.word)
    (hbuf : ∀ y < Q, 0 ≤ μ (BUF + y) ∧ μ (BUF + y) ≤ g * numJ + j) :
    Meets lim P iC d [(LO : ℤ), (LV : ℤ), (numJ : ℤ), (Q : ℤ), (ROWS : ℤ), (GOFF : ℤ), (XI : ℤ),
        (nG : ℤ), (OLO : ℤ), (OLV : ℤ), (BUF : ℤ), (g : ℤ), (j : ℤ), (pos : ℤ)] μ
      (sr2gcCellT Q (go g) (go (g + 1)))
      (fun r μ' => r = ((pos + (sr2gcLR lo lv rw xv go numJ Q nG (g * numJ + j)).length : ℕ) : ℤ) ∧
        Sr2gcLW μ' OLV pos (sr2gcLR lo lv rw xv go numJ Q nG (g * numJ + j)) ∧
        μ' (OLO + (g * numJ + j + 1)) = r ∧
        (∀ y < Q, 0 ≤ μ' (BUF + y) ∧ μ' (BUF + y) ≤ g * numJ + j + 1) ∧
        ∀ a, (a < BUF ∨ BUF + Q ≤ a) → a ≠ OLO + (g * numJ + j + 1) →
          (a < OLV + pos ∨ OLV + pos + (sr2gcLR lo lv rw xv go numJ Q nG (g * numJ + j)).length ≤ a) →
          μ' a = μ a) := by
  have h1 := hs.space_le
  have h2 := hs.const_le
  have goA := H.goA
  have loA := H.loA
  have hg1 : go (g + 1) ≤ nB := H.goE ▸ sr2gc_mono_le H.gom (by omega) le_rfl
  have hgm := H.gom g hg
  have hidx : g * numJ + j < nG * numJ := sr2cr_lt_mul hg hj
  obtain ⟨st, hst⟩ : ∃ st, st = g * numJ + j + 1 := ⟨_, rfl⟩
  have hstZ : (st : ℤ) = (g : ℤ) * (numJ : ℤ) + (j : ℤ) + 1 := by rw [hst]; push_cast; ring
  have hgZ : 0 ≤ (g : ℤ) * (numJ : ℤ) := by positivity
  have hgZ2 : (g : ℤ) * (numJ : ℤ) + (j : ℤ) + 1 ≤ ((nG * numJ : ℕ) : ℤ) := by
    rw [← hstZ]; exact_mod_cast (show st ≤ nG * numJ by omega)
  have hstw : ((st : ℕ) : ℤ) ≤ lim.word := by
    have : st ≤ lim.space := by omega
    have : ((st : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast this
    omega
  have m0 : μ (GOFF + g) = go g := H.goM g hg.le
  have m1 : μ ((GOFF : ℤ) + (g : ℤ) + 1).toNat = go (g + 1) := by
    rw [show ((GOFF : ℤ) + (g : ℤ) + 1).toNat = GOFF + (g + 1) by omega]; exact H.goM _ hg
  set n := go (g + 1) - go g with hn
  have hmul : n * (3 + 1 + (30 * Q + 50)) ≤ n * (30 * Q + 60) := Nat.mul_le_mul_left _ (by omega)
  unfold sr2gcCellT
  obtain ⟨LT, hLTd⟩ : ∃ LT, LT = n * (3 + 1 + (30 * Q + 50)) + (3 + 1) := ⟨_, rfl⟩
  have hLT2 : LT ≤ n * (30 * Q + 60) + 4 := by omega
  rw [← hn]
  generalize n * (30 * Q + 60) = NN at hLT2 ⊢
  refine Meets.of_body hpC ?_
  unfold sr2gcLCellBody
  rw [sr2gc_frame_pad5]
  light_set (st : ℤ) using hstZ
  light_set (go g : ℤ) using m0
  light_set (go (g + 1) : ℤ) using m1
  rw [show setLocal (setLocal (setLocal ([(LO : ℤ), (LV : ℤ), (numJ : ℤ), (Q : ℤ), (ROWS : ℤ),
    (GOFF : ℤ), (XI : ℤ), (nG : ℤ), (OLO : ℤ), (OLV : ℤ), (BUF : ℤ), (g : ℤ), (j : ℤ), (pos : ℤ)] ++
    [0, 0, 0, 0, 0]) 14 (st : ℤ)) 15 (go g : ℤ)) 16 (go (g + 1) : ℤ) =
    sr2gcLCL LO LV numJ Q ROWS GOFF XI nG OLO OLV BUF g j pos st (go g) (go (g + 1)) 0 0 by
    simp [sr2gcLCL]]
  let J : ℕ → State → Prop := fun jj σ => ∃ (μ' : ℕ → ℤ) (x c : ℤ) (kk : ℕ), kk = go g + jj ∧
    σ = ⟨frame (sr2gcLCL LO LV numJ Q ROWS GOFF XI nG OLO OLV BUF g j pos st kk (go (g + 1)) x c),
      μ'⟩ ∧
    Sr2gcBuf μ' BUF Q st (fun y => Sr2gcGrpL lo lv rw xv numJ Q (go g) kk j y) ∧
    ∀ a, (a < BUF ∨ BUF + Q ≤ a) → μ' a = μ a
  have hloop : Ends lim P d (.while (v 15 <' v 16)
    (.set 18 (M (v 4 +' v 15) *' v 2 +' v 12) ;;
     .set 17 (M (v 6 +' v 15)) ;;
     .call iR [v 1, v 10, v 3, v 17, v 14, M (v 0 +' v 18), M (v 0 +' v 18 +' k 1)] 17 ;;
     .set 15 (v 15 +' k 1)))
      ⟨frame (sr2gcLCL LO LV numJ Q ROWS GOFF XI nG OLO OLV BUF g j pos st (go g) (go (g + 1)) 0 0),
        μ⟩ LT (J n) := by
    rw [hLTd]
    refine Ends.whileConst J n (30 * Q + 50) ⟨μ, 0, 0, go g, by omega, rfl, fun y hy => ?_,
      fun _ _ => rfl⟩ ?_ ?_ le_rfl
    · obtain ⟨b1, b2⟩ := hbuf y hy
      refine ⟨b1, by omega, ⟨fun h => by omega, fun ⟨k, h1, h2, _⟩ => absurd h2 (by omega)⟩⟩
    · rintro jj σ hjj ⟨μ', x, c, kk, hkk, rfl, hB, hfr⟩
      have hk : kk < nB := by omega
      obtain ⟨w1, w2, w3, w4, w5, w6⟩ := H.rwM kk hk
      have hc : rw kk * numJ + j < numR * numJ := sr2cr_lt_mul w3 hj
      obtain ⟨cc, hcc⟩ : ∃ cc, cc = rw kk * numJ + j := ⟨_, rfl⟩
      have hcZ : (cc : ℤ) = (rw kk : ℤ) * (numJ : ℤ) + (j : ℤ) := by rw [hcc]; push_cast; ring
      have hcZ0 : 0 ≤ (rw kk : ℤ) * (numJ : ℤ) := by positivity
      have hcZ2 : (cc : ℤ) < ((numR * numJ : ℕ) : ℤ) := by rw [hcc]; exact_mod_cast hc
      have hkeep : ∀ a, a < BUF → μ' a = μ a := fun a ha => hfr a (Or.inl ha)
      have m_r : μ' (ROWS + kk) = rw kk := by rw [hkeep _ (by omega)]; exact w1
      have m_x : μ' (XI + kk) = xv kk := by rw [hkeep _ (by omega)]; exact w2
      have m_lo : μ' (LO + cc) = lo cc := by
        rw [hkeep _ (by omega)]; exact H.loM _ (by omega)
      have m_hi : μ' ((LO : ℤ) + (cc : ℤ) + 1).toNat = lo (cc + 1) := by
        rw [show ((LO : ℤ) + (cc : ℤ) + 1).toNat = LO + (cc + 1) by omega, hkeep _ (by omega)]
        exact H.loM _ (by omega)
      have hlm := sr2gc_mono_le H.lom (show cc + 1 ≤ numR * numJ by omega) le_rfl
      have hlm0 := H.lom cc (by omega)
      have hrd : ∀ q, lo cc ≤ q → q < lo (cc + 1) → μ' (LV + q) = lv q ∧ lv q < Q ∧
          LV + q < BUF := by
        intro q hq1 hq2
        obtain ⟨v1, v2⟩ := H.lvM q (by omega)
        have v3 := H.lvA q (by omega)
        exact ⟨by rw [hkeep _ (by omega)]; exact v1, v2, by omega⟩
      have hlenq : lo (cc + 1) - lo cc ≤ Q := by rw [hcc]; exact H.hlen _ w3 _ hj
      have hmq : 30 * (lo (cc + 1) - lo cc) ≤ 30 * Q := by omega
      refine ⟨by light_side [sr2gcLCL], by simp [sr2gcLCL]; omega, ?_⟩
      light_set (cc : ℤ) using sr2gcLCL, m_r, hcZ
      light_set (xv kk : ℤ) using sr2gcLCL, m_x
      light_call (sr2gc_lrow_meets (d := d + 1) hpR hs hsp hwQ hstw hrd w4 hB)
        using sr2gcLCL, m_lo, m_hi with r2 μ2 ⟨hr2, hB2, hfr2⟩
      light_set ((kk + 1 : ℕ) : ℤ) using sr2gcLCL
      refine ⟨μ2, r2, (cc : ℤ), kk + 1, by omega, by simp [sr2gcLCL], ?_,
        fun a ha => by rw [hfr2 a ha, hfr a ha]⟩
      refine sr2gc_buf_congr hB2 fun y hy => ?_
      beta_reduce
      rw [sr2gc_grpL_succ (by omega), hcc]
    · rintro σ ⟨μ', x, c, kk, hkk, rfl, rest⟩
      exact ⟨by light_side [sr2gcLCL], by simp [sr2gcLCL]; omega, ⟨μ', x, c, kk, hkk, rfl, rest⟩⟩
  refine sr_next _ hloop (by light_time) ?_
  rintro σ ⟨μ', x, c, kk, hkk, rfl, hB, hfr⟩
  have hkk' : kk = go (g + 1) := by omega
  have hLR : sr2gcLR lo lv rw xv go numJ Q nG (g * numJ + j) =
      (List.range Q).filter fun y => decide (μ' (BUF + y) = (st : ℤ)) :=
    sr2gc_LR_eq hg hj _ fun y hy => by rw [← hkk']; exact (hB y hy).2.2
  have hLl := sr2gc_filter_len_le (fun y => μ' (BUF + y) = (st : ℤ)) Q
  rw [hLR]
  light_call (sr2gc_lscan_meets (d := d + 1) (S := fun y => μ' (BUF + y) = (st : ℤ)) hpS hs hsp hwQ
    (fun y hy => Iff.rfl) hO2) using sr2gcLCL with r3 μ3 ⟨rfl, hW3, hfr3⟩
  generalize hFL : (List.range Q).filter (fun y => decide (μ' (BUF + y) = (st : ℤ))) = FL at *
  have hstO : OLO + st < OLV := by omega
  light_store (OLO + st) ((pos + FL.length : ℕ) : ℤ) using sr2gcLCL
  refine Ends.setTo ((pos + FL.length : ℕ) : ℤ) ?_ (by light_side [sr2gcLCL]) (by light_time)
  refine ⟨by simp, fun t ht => ?_, ?_, fun y hy => ?_, fun a ha1 ha2 ha3 => ?_⟩
  · simp only
    rw [Function.update_of_ne (by omega)]; exact hW3 t ht
  · simp only [frame_setLocal]
    rw [← hst, Function.update_self]
    simp
  · simp only
    rw [Function.update_of_ne (by omega), hfr3 _ (by omega)]
    obtain ⟨b1, b2, -⟩ := hB y hy
    exact ⟨b1, by rw [hst] at b2; push_cast at b2 ⊢; omega⟩
  · simp only
    rw [Function.update_of_ne (by rw [← hst] at ha2; exact ha2), hfr3 _ ha3, hfr a ha1]

end ram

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
# Shared-rows 2.8532298: S1b-2b, all cells of the `L` part (`ModSr2BandRound2GcsrLP`)

Prefix `sr2gc`. `sr2gcLPartBody` writes `OLO[0] = 0` and runs the cell body (`sr2gcLCellBody`)
for every group `g` and column `j`, in the order of the flat index `g·numJ + j`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2gc_LR_len (lo lv rw xv go : ℕ → ℕ) (numJ Q nG idx : ℕ) :
    (sr2gcLR lo lv rw xv go numJ Q nG idx).length ≤ Q := by
  classical
  unfold sr2gcLR
  split_ifs
  · exact sr2gc_filter_len_le _ Q
  · simp

/-- The invariant of the `L` part after the cells below `idx`. -/
def Sr2gcLInv (μ' μ : ℕ → ℤ) (OLO OLV BUF Q : ℕ) (F : ℕ → List ℕ) (idx : ℕ) : Prop :=
  (∀ c ≤ idx, μ' (OLO + c) = (sr2bOff (fun c => (F c).length) c : ℤ)) ∧
  (∀ c < idx, Sr2gcLW μ' OLV (sr2bOff (fun c => (F c).length) c) (F c)) ∧
  (∀ y < Q, 0 ≤ μ' (BUF + y) ∧ μ' (BUF + y) ≤ idx) ∧
  ∀ a, (a < OLO ∨ BUF + Q ≤ a) → μ' a = μ a

theorem sr2gc_linv_step {μ μ' μ2 : ℕ → ℤ} {OLO OLV BUF Q idx : ℕ} {F : ℕ → List ℕ}
    (hI : Sr2gcLInv μ' μ OLO OLV BUF Q F idx) (hFl : (F idx).length ≤ Q)
    (hlay : OLO + idx + 1 < OLV) (hO2 : OLV + sr2bOff (fun c => (F c).length) idx + Q ≤ BUF)
    (hW : Sr2gcLW μ2 OLV (sr2bOff (fun c => (F c).length) idx) (F idx))
    (hO : μ2 (OLO + (idx + 1)) = ((sr2bOff (fun c => (F c).length) idx + (F idx).length : ℕ) : ℤ))
    (hB : ∀ y < Q, 0 ≤ μ2 (BUF + y) ∧ μ2 (BUF + y) ≤ idx + 1)
    (hfr : ∀ a, (a < BUF ∨ BUF + Q ≤ a) → a ≠ OLO + (idx + 1) →
      (a < OLV + sr2bOff (fun c => (F c).length) idx ∨
        OLV + sr2bOff (fun c => (F c).length) idx + (F idx).length ≤ a) → μ2 a = μ' a) :
    Sr2gcLInv μ2 μ OLO OLV BUF Q F (idx + 1) := by
  obtain ⟨hI1, hI2, -, hI4⟩ := hI
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun y hy => ?_, fun a ha => ?_⟩
  · rcases Nat.lt_or_ge c (idx + 1) with h | h
    · rw [hfr _ (Or.inl (by omega)) (by omega) (Or.inl (by omega)), hI1 c (by omega)]
    · obtain rfl : c = idx + 1 := by omega
      rw [hO, sr2bOff_succ]
  · rcases Nat.lt_or_ge c idx with h | h
    · have hm := sr2bOff_mono (fun c => (F c).length) (show c + 1 ≤ idx by omega)
      rw [sr2bOff_succ] at hm
      intro t ht
      rw [hfr _ (Or.inl (by omega)) (by omega) (Or.inl (by omega))]
      exact hI2 c h t ht
    · obtain rfl : c = idx := by omega
      exact hW
  · obtain ⟨b1, b2⟩ := hB y hy
    exact ⟨b1, by push_cast; exact b2⟩
  · rw [hfr a (by omega) (by omega) (by omega), hI4 a ha]

theorem Sr2gcLIn.congr {μ μ' : ℕ → ℤ} {LO LV ROWS GOFF XI nB nG numR numJ Q A0 : ℕ}
    {lo lv rw xv go : ℕ → ℕ} (H : Sr2gcLIn μ LO LV ROWS GOFF XI nB nG numR numJ Q A0 lo lv rw xv go)
    (h : ∀ a < A0, μ' a = μ a) :
    Sr2gcLIn μ' LO LV ROWS GOFF XI nB nG numR numJ Q A0 lo lv rw xv go where
  goE := H.goE
  gom := H.gom
  goM g hg := by have := H.goA; rw [h _ (by omega)]; exact H.goM g hg
  goA := H.goA
  rwM k hk := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H.rwM k hk
    exact ⟨by rw [h _ a5]; exact a1, by rw [h _ a6]; exact a2, a3, a4, a5, a6⟩
  loM c hc := by have := H.loA; rw [h _ (by omega)]; exact H.loM c hc
  loA := H.loA
  lom := H.lom
  lvM q hq := by
    have := H.lvA q hq
    obtain ⟨a1, a2⟩ := H.lvM q hq
    exact ⟨by rw [h _ (by omega)]; exact a1, a2⟩
  lvA := H.lvA
  hlen := H.hlen

/-- **The `L` part.** Args `[LO, LV, numJ, Q, ROWS, GOFF, XI, nG, OLO, OLV, BUF]`; returns `0`.
Locals `11 g, 12 j, 13 pos`. -/
def sr2gcLPartBody (iC : ℕ) : Stmt :=
  .store (v 8) (k 0) ;;
  .set 13 (k 0) ;;
  Stmt.for 11 (v 7)
    (Stmt.for 12 (v 2)
      (.call iC [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13] 13)) ;;
  .set 0 (k 0)

abbrev sr2gcLPL (LO LV numJ Q ROWS GOFF XI nG OLO OLV BUF g : ℕ) (jz : ℤ) (pos : ℕ) : List ℤ :=
  [(LO : ℤ), (LV : ℤ), (numJ : ℤ), (Q : ℤ), (ROWS : ℤ), (GOFF : ℤ), (XI : ℤ), (nG : ℤ), (OLO : ℤ),
    (OLV : ℤ), (BUF : ℤ), (g : ℤ), jz, (pos : ℤ)]

/-- Time of the `L` part. -/
def sr2gcLPartT (go : ℕ → ℕ) (numJ Q nG : ℕ) : ℕ :=
  ∑ g ∈ Finset.range nG, (numJ * (sr2gcCellT Q (go g) (go (g + 1)) + 48) + 20) + 20

theorem sr2gc_frame_pad3 (l : List ℤ) : frame l = frame (l ++ [0, 0, 0]) := by
  have := frame_append_zeros l 3
  simpa using this.symm

section ram

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The `L` part.** -/
theorem sr2gc_lpart_meets {iP iC iR iS : ℕ} (hpP : P[iP]? = some (sr2gcLPartBody iC))
    (hpC : P[iC]? = some (sr2gcLCellBody iR iS))
    (hpR : P[iR]? = some sr2gcLRowBody) (hpS : P[iS]? = some sr2gcLScanBody)
    (hdp : d + 1 < lim.depth)
    {μ : ℕ → ℤ} {LO LV ROWS GOFF XI nB nG numR numJ Q OLO OLV BUF LMb : ℕ}
    {lo lv rw xv go : ℕ → ℕ}
    (hs : Std lim) (H : Sr2gcLIn μ LO LV ROWS GOFF XI nB nG numR numJ Q OLO lo lv rw xv go)
    (hnG : nG ≤ OLO) (hO1 : OLO + nG * numJ + 1 ≤ OLV) (hO2 : OLV + LMb + Q ≤ BUF) (hsp : BUF + Q ≤ lim.space)
    (hwQ : ((2 * Q : ℕ) : ℤ) ≤ lim.word)
    (htot : sr2bOff (fun c => (sr2gcLR lo lv rw xv go numJ Q nG c).length) (nG * numJ) ≤ LMb)
    (hbuf : ∀ y < Q, μ (BUF + y) = 0) :
    Meets lim P iP d [(LO : ℤ), (LV : ℤ), (numJ : ℤ), (Q : ℤ), (ROWS : ℤ), (GOFF : ℤ), (XI : ℤ),
        (nG : ℤ), (OLO : ℤ), (OLV : ℤ), (BUF : ℤ)] μ
      (sr2gcLPartT go numJ Q nG)
      (fun _ μ' => Sr2gcLInv μ' μ OLO OLV BUF Q (sr2gcLR lo lv rw xv go numJ Q nG) (nG * numJ)) := by
  have h1 := hs.space_le
  have h2 := hs.const_le
  obtain ⟨F, hF⟩ : ∃ F : ℕ → List ℕ, F = sr2gcLR lo lv rw xv go numJ Q nG := ⟨_, rfl⟩
  rw [← hF]
  rw [← hF] at htot
  obtain ⟨C, hC⟩ : ∃ C : ℕ → ℕ, C = fun g => sr2gcCellT Q (go g) (go (g + 1)) := ⟨_, rfl⟩
  have hCg : ∀ g, sr2gcCellT Q (go g) (go (g + 1)) = C g := fun g => by rw [hC]
  have hc8 : (v 7).cost = 1 := rfl
  have hc2 : (v 2).cost = 1 := rfl
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ g ∈ Finset.range nG, (numJ * (C g + 48) + 20) := ⟨_, rfl⟩
  have hsum : ∑ g ∈ Finset.range nG, ((v 7).cost + (numJ * (C g + 48) + 6) + 7) ≤ S := by
    rw [hS]; exact Finset.sum_le_sum fun j _ => by rw [hc8]; omega
  let I : ℕ → State → Prop := fun g σ => ∃ (μ' : ℕ → ℤ) (jz : ℤ) (pos : ℕ),
    pos = sr2bOff (fun c => (F c).length) (g * numJ) ∧
    σ = ⟨frame (sr2gcLPL LO LV numJ Q ROWS GOFF XI nG OLO OLV BUF g jz pos), μ'⟩ ∧
    Sr2gcLInv μ' μ OLO OLV BUF Q F (g * numJ)
  refine Meets.of_body hpP ?_
  unfold sr2gcLPartBody sr2gcLPartT
  simp only [hCg]
  rw [← hS, sr2gc_frame_pad3]
  light_store OLO (0 : ℤ)
  light_set (0 : ℤ)
  rw [show setLocal ([(LO : ℤ), (LV : ℤ), (numJ : ℤ), (Q : ℤ), (ROWS : ℤ), (GOFF : ℤ), (XI : ℤ),
      (nG : ℤ), (OLO : ℤ), (OLV : ℤ), (BUF : ℤ)] ++ [0, 0, 0]) 13 0 =
      sr2gcLPL LO LV numJ Q ROWS GOFF XI nG OLO OLV BUF 0 0 0 by simp [sr2gcLPL]]
  have hloop := sr2gc_for_var (lim := lim) (P := P) (d := d) (i := 11) (hi := v 7)
    (body := Stmt.for 12 (v 2)
      (.call iC [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13] 13))
    (σ := ⟨frame (sr2gcLPL LO LV numJ Q ROWS GOFF XI nG OLO OLV BUF 0 0 0),
      Function.update μ OLO 0⟩)
    (Q := I nG) I nG (fun g => numJ * (C g + 48) + 6) ?_ ?_ (fun σ _ h => h) ?_ (by omega)
  · refine sr_next _ (hloop.mono (T' := S + 6) (by omega) fun _ h => h) (by light_time) ?_
    rintro σ ⟨μ', jz, pos, hpos, rfl, hI⟩
    refine Ends.setTo 0 ?_ (by light_side [sr2gcLPL]) (by light_time)
    exact hI
  · refine ⟨Function.update μ OLO 0, 0, 0, by simp, by simp [update_frame_setLocal, sr2gcLPL],
      fun c hc => ?_, fun c hc => absurd hc (by omega), fun y hy => ?_, fun a ha => ?_⟩
    · obtain rfl : c = 0 := by simpa using hc
      simp
    · rw [Function.update_of_ne (by omega), hbuf y hy]; simp
    · rw [Function.update_of_ne (by omega)]
  · rintro g σ hg hc ⟨μ', jz, pos, hpos, rfl, hI⟩
    have hnJ : numJ ≤ nG * numJ := Nat.le_mul_of_pos_left numJ (by omega)
    have hCgg := hCg g
    let Iin : ℕ → State → Prop := fun j σ => ∃ (μ2 : ℕ → ℤ) (pos : ℕ),
      pos = sr2bOff (fun c => (F c).length) (g * numJ + j) ∧
      σ = ⟨frame (sr2gcLPL LO LV numJ Q ROWS GOFF XI nG OLO OLV BUF g (j : ℤ) pos), μ2⟩ ∧
      Sr2gcLInv μ2 μ OLO OLV BUF Q F (g * numJ + j)
    refine Ends.for Iin numJ (C g + 40) ?_ ?_ ?_ ?_ (by omega) (by rw [hc2]; ring_nf; omega)
    · exact ⟨μ', pos, by simpa using hpos, by simp [update_frame_setLocal, sr2gcLPL], by simpa using hI⟩
    · rintro j σ hj hc' ⟨μ2, pos2, hpos2, rfl, hI2⟩
      have hidx : g * numJ + j < nG * numJ := sr2cr_lt_mul hg hj
      have hpl : pos2 ≤ LMb :=
        (hpos2 ▸ sr2bOff_mono (fun c => (F c).length) hidx.le).trans htot
      have H' := H.congr fun a ha => hI2.2.2.2 a (Or.inl ha)
      have hbuf' : ∀ y < Q, 0 ≤ μ2 (BUF + y) ∧ μ2 (BUF + y) ≤ (g : ℤ) * (numJ : ℤ) + (j : ℤ) :=
        fun y hy => by
          obtain ⟨b1, b2⟩ := hI2.2.2.1 y hy
          exact ⟨b1, by push_cast at b2; exact b2⟩
      light_call (sr2gc_lcell_meets (d := d + 1) (pos := pos2) hpC hpR hpS (by omega) hs H' hg hj
        hO1 (by omega) hsp hwQ hbuf') using sr2gcLPL with r μ3 ⟨rfl, hW3, hO3, hB3, hfr3⟩
      rw [← hF] at hW3 hO3 hfr3
      refine ⟨by simp [sr2gcLPL], μ3, pos2 + (F (g * numJ + j)).length, ?_, ?_, ?_⟩
      · rw [show g * numJ + (j + 1) = g * numJ + j + 1 by omega, sr2bOff_succ, hpos2]
      · simp [update_frame_setLocal, sr2gcLPL, ← hF]
      · rw [show g * numJ + (j + 1) = g * numJ + j + 1 by omega]
        have hFl : (F (g * numJ + j)).length ≤ Q := hF ▸ sr2gc_LR_len _ _ _ _ _ _ _ _ _
        refine sr2gc_linv_step hI2 hFl (by omega) (by rw [← hpos2]; omega) (hpos2 ▸ hW3)
          (by rw [hO3, hpos2]) (fun y hy => ?_) (fun a ha1 ha2 ha3 => ?_)
        · obtain ⟨b1, b2⟩ := hB3 y hy
          exact ⟨b1, by push_cast; exact b2⟩
        · rw [← hpos2] at ha3
          exact hfr3 a ha1 ha2 ha3
    · rintro σ hc' ⟨μ2, pos2, hpos2, rfl, hI2⟩
      refine ⟨by simp [sr2gcLPL], μ2, (numJ : ℤ), pos2, ?_, by simp [update_frame_setLocal, sr2gcLPL],
        ?_⟩
      · rw [hpos2, show (g + 1) * numJ = g * numJ + numJ by ring]
      · rw [show (g + 1) * numJ = g * numJ + numJ by ring]; exact hI2
    · rintro j σ hj hc' ⟨μ2, pos2, hpos2, rfl, -⟩
      exact ⟨trivial, by simp [sr2gcLPL]⟩
  · rintro j σ hj hc ⟨μ', jz, pos, hpos, rfl, -⟩
    exact ⟨trivial, by simp [sr2gcLPL]⟩

end ram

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
# Shared-rows 2.8532298: S1b-2b, the main body of the group CSR (`ModSr2BandRound2GcsrTop`)

Prefix `sr2gc`. `sr2gcFillBody` zeroes a range; `sr2gcTopBody` computes the layout, zeroes the
mark table `MARK = SCRATCH` (`numI · 2^w`) and the buffer `BUF = MARK + numI · 2^w` (`2^w`), and
runs the `E` part (`sr2gcEPartBody`) and the `L` part (`sr2gcLPartBody`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Fill.** Args `[A, n]`; zeroes `[A, A + n)`; returns `0`. Local `2`. -/
def sr2gcFillBody : Stmt :=
  Stmt.for 2 (v 1) (.store (v 0 +' v 2) (k 0)) ;;
  .set 0 (k 0)

abbrev sr2gcFL (A n j : ℕ) : List ℤ := [(A : ℤ), (n : ℤ), (j : ℤ)]

theorem Sr2gcLIn.mono {μ : ℕ → ℤ} {LO LV ROWS GOFF XI nB nG numR numJ Q A0 A1 : ℕ}
    {lo lv rw xv go : ℕ → ℕ} (H : Sr2gcLIn μ LO LV ROWS GOFF XI nB nG numR numJ Q A0 lo lv rw xv go)
    (h : A0 ≤ A1) : Sr2gcLIn μ LO LV ROWS GOFF XI nB nG numR numJ Q A1 lo lv rw xv go where
  goE := H.goE
  gom := H.gom
  goM := H.goM
  goA := by have := H.goA; omega
  rwM k hk := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H.rwM k hk
    exact ⟨a1, a2, a3, a4, by omega, by omega⟩
  loM := H.loM
  loA := by have := H.loA; omega
  lom := H.lom
  lvM := H.lvM
  lvA q hq := by have := H.lvA q hq; omega
  hlen := H.hlen

section ram

variable {lim : Limits} {P : Program} {d : ℕ}

theorem sr2gc_fill_meets {ip : ℕ} (hp : P[ip]? = some sr2gcFillBody) {μ : ℕ → ℤ} {A n : ℕ}
    (hs : Std lim) (hsp : A + n ≤ lim.space) :
    Meets lim P ip d [(A : ℤ), (n : ℤ)] μ (20 * n + 20)
      (fun _ μ' => (∀ t < n, μ' (A + t) = 0) ∧ ∀ a, (a < A ∨ A + n ≤ a) → μ' a = μ a) := by
  have h1 := hs.space_le
  have h2 := hs.const_le
  refine Meets.of_body hp ?_
  unfold sr2gcFillBody
  rw [sr2gc_frame_pad1]
  let I : ℕ → State → Prop := fun j σ => ∃ μ' : ℕ → ℤ, σ = ⟨frame (sr2gcFL A n j), μ'⟩ ∧
    (∀ t < j, μ' (A + t) = 0) ∧ ∀ a, (a < A + j → a < A) ∨ A + n ≤ a → μ' a = μ a
  refine sr_next (n * (1 + 8 + 7) + 1 + 5) (Ends.for I n 8 ?_ ?_ (Q := I n) (fun σ _ h => h) ?_
    (by omega) le_rfl) (by omega) ?_
  · exact ⟨μ, by simp [update_frame_setLocal, sr2gcFL], fun t ht => absurd ht (by omega),
      fun _ _ => rfl⟩
  · rintro j σ hj hc ⟨μ', rfl, hW, hfr⟩
    light_store (A + j) (0 : ℤ) using sr2gcFL
    refine ⟨by simp [sr2gcFL], Function.update μ' (A + j) 0, by simp [update_frame_setLocal, sr2gcFL],
      fun t ht => ?_, fun a ha => ?_⟩
    · rcases Nat.lt_or_ge t j with h | h
      · rw [Function.update_of_ne (by omega)]; exact hW t h
      · obtain rfl : t = j := by omega
        simp
    · rw [Function.update_of_ne (by omega)]
      exact hfr a (by omega)
  · rintro j σ hj hc ⟨μ', rfl, -⟩
    exact ⟨by light_side [sr2gcFL], by simp [sr2gcFL]⟩
  · rintro σ ⟨μ', rfl, hW, hfr⟩
    refine Ends.setTo 0 ?_ (by light_side [sr2gcFL]) (by light_time)
    exact ⟨hW, fun a ha => hfr a (by omega)⟩

/-- **Main body.** Args `[numR, numI, numJ, Q, TT, EO, EI, ED, LO, LV, nB, nG, ROWS, GOFF, XI,
REG, G0, SCRATCH]`. Locals `18 nRd, 19 OEI, 20 OED, 21 OLO, 22 OLV, 23 BUF, 24 tmp`. -/
def sr2gcTopBody (iF iE iL : ℕ) : Stmt :=
  .set 18 (M (v 5 +' v 0)) ;;
  .set 19 (v 16 +' v 11 +' k 1) ;;
  .set 20 (v 19 +' v 18) ;;
  .set 21 (v 20 +' v 18) ;;
  .set 22 (v 21 +' v 11 *' v 2 +' k 1) ;;
  .set 23 (v 17 +' v 1 *' v 3) ;;
  .call iF [v 17, v 1 *' v 3] 24 ;;
  .call iF [v 23, v 3] 24 ;;
  .call iE [v 5, v 6, v 7, v 3, v 12, v 13, v 14, v 15, v 11, v 16, v 19, v 20, v 17] 24 ;;
  .call iL [v 8, v 9, v 2, v 3, v 12, v 13, v 14, v 11, v 21, v 22, v 23] 24 ;;
  .set 0 (k 0)

abbrev sr2gcTL (numR numI numJ Q TT EO EI ED LO LV nB nG ROWS GOFF XI REG G0 SCRATCH nRd OEI OED
    OLO OLV BUF : ℕ) (tmp : ℤ) : List ℤ :=
  [(numR : ℤ), (numI : ℤ), (numJ : ℤ), (Q : ℤ), (TT : ℤ), (EO : ℤ), (EI : ℤ), (ED : ℤ), (LO : ℤ),
    (LV : ℤ), (nB : ℤ), (nG : ℤ), (ROWS : ℤ), (GOFF : ℤ), (XI : ℤ), (REG : ℤ), (G0 : ℤ),
    (SCRATCH : ℤ), (nRd : ℤ), (OEI : ℤ), (OED : ℤ), (OLO : ℤ), (OLV : ℤ), (BUF : ℤ), tmp]

/-- Time of the main body. -/
def sr2gcTopT (eo rw go : ℕ → ℕ) (numI numJ Q nG : ℕ) : ℕ :=
  20 * (numI * Q) + 20 * Q + sr2gcEPartT eo rw go nG + sr2gcLPartT go numJ Q nG + 200

theorem sr2gc_frame_pad7 (l : List ℤ) : frame l = frame (l ++ [0, 0, 0, 0, 0, 0, 0]) := by
  have := frame_append_zeros l 7
  simpa using this.symm

set_option maxHeartbeats 8000000 in
/-- **Main body.** -/
theorem sr2gc_top_meets {iT iF iE iG iR iL iC iLR iS : ℕ}
    (hpT : P[iT]? = some (sr2gcTopBody iF iE iL)) (hpF : P[iF]? = some sr2gcFillBody)
    (hpE : P[iE]? = some (sr2gcEPartBody iG)) (hpG : P[iG]? = some (sr2gcEGrpBody iR))
    (hpR : P[iR]? = some sr2gcERowBody) (hpL : P[iL]? = some (sr2gcLPartBody iC))
    (hpC : P[iC]? = some (sr2gcLCellBody iLR iS)) (hpLR : P[iLR]? = some sr2gcLRowBody)
    (hpS : P[iS]? = some sr2gcLScanBody) (hdp : d + 2 < lim.depth)
    {μ : ℕ → ℤ} {numR numI numJ Q TT EO EI ED LO LV nB nG ROWS GOFF XI REG G0 SCRATCH nRd LMb : ℕ}
    {eo eIv eDv rw xv go lo lv : ℕ → ℕ} {reg : Finset ℕ}
    (hs : Std lim)
    (HE : Sr2gcEIn μ EO EI ED ROWS GOFF XI REG nB nG numR numI Q G0 eo eIv eDv rw xv go reg)
    (HL : Sr2gcLIn μ LO LV ROWS GOFF XI nB nG numR numJ Q G0 lo lv rw xv go)
    (hnRd : μ (EO + numR) = nRd)
    (hcnt : ∑ k ∈ Finset.range nB, sr2gcRL eo rw k ≤ nRd)
    (htot : sr2bOff (fun c => (sr2gcLR lo lv rw xv go numJ Q nG c).length) (nG * numJ) ≤ LMb)
    (hlay : G0 + (nG + 1 + 2 * nRd + (nG * numJ + 1) + LMb + 2 * Q) ≤ SCRATCH)
    (hsp : SCRATCH + numI * Q + Q ≤ lim.space) (hwQ : ((2 * Q : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P iT d [(numR : ℤ), (numI : ℤ), (numJ : ℤ), (Q : ℤ), (TT : ℤ), (EO : ℤ), (EI : ℤ),
        (ED : ℤ), (LO : ℤ), (LV : ℤ), (nB : ℤ), (nG : ℤ), (ROWS : ℤ), (GOFF : ℤ), (XI : ℤ),
        (REG : ℤ), (G0 : ℤ), (SCRATCH : ℤ)] μ
      (sr2gcTopT eo rw go numI numJ Q nG)
      (fun _ μ' => ∃ eR : ℕ → List (ℕ × ℕ),
        (∀ g < nG, (eR g).Nodup ∧ Sr2gcBd numI Q (eR g) ∧
          ∀ e, e ∈ eR g ↔ Sr2gcGrpE eo eIv eDv rw xv reg Q (go g) (go (g + 1)) e) ∧
        (∀ g ≤ nG, μ' (G0 + g) = (sr2bOff (fun g => (eR g).length) g : ℤ)) ∧
        (∀ g < nG, Sr2gcWr μ' (G0 + nG + 1) (G0 + nG + 1 + nRd)
          (sr2bOff (fun g => (eR g).length) g) (eR g)) ∧
        sr2bOff (fun g => (eR g).length) nG ≤ ∑ k ∈ Finset.range nB, sr2gcRL eo rw k ∧
        (∀ c ≤ nG * numJ, μ' (G0 + nG + 1 + 2 * nRd + c) =
          (sr2bOff (fun c => (sr2gcLR lo lv rw xv go numJ Q nG c).length) c : ℤ)) ∧
        (∀ c < nG * numJ, Sr2gcLW μ' (G0 + nG + 1 + 2 * nRd + (nG * numJ + 1))
          (sr2bOff (fun c => (sr2gcLR lo lv rw xv go numJ Q nG c).length) c)
          (sr2gcLR lo lv rw xv go numJ Q nG c)) ∧
        ∀ a < G0, μ' a = μ a) := by
  have h1 := hs.space_le
  have h2 := hs.const_le
  have eoA := HE.eoA
  obtain ⟨OEI, hOEI⟩ : ∃ x, x = G0 + nG + 1 := ⟨_, rfl⟩
  obtain ⟨OED, hOED⟩ : ∃ x, x = OEI + nRd := ⟨_, rfl⟩
  obtain ⟨OLO, hOLO⟩ : ∃ x, x = OED + nRd := ⟨_, rfl⟩
  obtain ⟨OLV, hOLV⟩ : ∃ x, x = OLO + nG * numJ + 1 := ⟨_, rfl⟩
  obtain ⟨NQ, hNQ⟩ : ∃ x, x = numI * Q := ⟨_, rfl⟩
  obtain ⟨BUF, hBUF⟩ : ∃ x, x = SCRATCH + NQ := ⟨_, rfl⟩
  have zOEI : (OEI : ℤ) = (G0 : ℤ) + (nG : ℤ) + 1 := by rw [hOEI]; push_cast; ring
  have zOED : (OED : ℤ) = (OEI : ℤ) + (nRd : ℤ) := by rw [hOED]; push_cast; ring
  have zOLO : (OLO : ℤ) = (OED : ℤ) + (nRd : ℤ) := by rw [hOLO]; push_cast; ring
  have zOLV : (OLV : ℤ) = (OLO : ℤ) + (nG : ℤ) * (numJ : ℤ) + 1 := by rw [hOLV]; push_cast; ring
  have zNQ : (NQ : ℤ) = (numI : ℤ) * (Q : ℤ) := by rw [hNQ]; push_cast; ring
  have zBUF : (BUF : ℤ) = (SCRATCH : ℤ) + (numI : ℤ) * (Q : ℤ) := by rw [hBUF, ← zNQ]; push_cast; ring
  have hm0 : 0 ≤ (nG : ℤ) * (numJ : ℤ) := by positivity
  have hm1 : 0 ≤ (numI : ℤ) * (Q : ℤ) := by positivity
  have hm2 : (nG : ℤ) * (numJ : ℤ) = ((nG * numJ : ℕ) : ℤ) := by push_cast; ring
  have hsW : (SCRATCH : ℤ) + NQ + Q ≤ lim.word := by
    have : ((SCRATCH + NQ + Q : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (hNQ ▸ hsp)
    push_cast at this; omega
  have hm3 : (nG : ℤ) * (numJ : ℤ) + 1 ≤ lim.word := by
    have : ((nG * numJ + 1 : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (show nG * numJ + 1 ≤ lim.space by omega)
    push_cast at this; omega
  have hnRdA : (nRd : ℤ) ≤ lim.word := by
    have : ((nRd : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (show nRd ≤ lim.space by omega)
    omega
  have hAd : ((EO : ℤ) + (numR : ℤ)).toNat = EO + numR := by omega
  unfold sr2gcTopT
  generalize hTE : sr2gcEPartT eo rw go nG = TE
  generalize hTL : sr2gcLPartT go numJ Q nG = TL
  refine Meets.of_body hpT ?_
  unfold sr2gcTopBody
  rw [sr2gc_frame_pad7]
  light_set (nRd : ℤ) using hnRd, hAd
  light_set (OEI : ℤ) using zOEI
  light_set (OED : ℤ) using zOED
  light_set (OLO : ℤ) using zOLO
  light_set (OLV : ℤ) using zOLV
  light_set (BUF : ℤ) using zBUF
  rw [show setLocal (setLocal (setLocal (setLocal (setLocal (setLocal ([(numR : ℤ), (numI : ℤ),
      (numJ : ℤ), (Q : ℤ), (TT : ℤ), (EO : ℤ), (EI : ℤ), (ED : ℤ), (LO : ℤ), (LV : ℤ), (nB : ℤ),
      (nG : ℤ), (ROWS : ℤ), (GOFF : ℤ), (XI : ℤ), (REG : ℤ), (G0 : ℤ), (SCRATCH : ℤ)] ++
      [0, 0, 0, 0, 0, 0, 0]) 18 (nRd : ℤ)) 19 (OEI : ℤ)) 20 (OED : ℤ)) 21 (OLO : ℤ)) 22 (OLV : ℤ))
      23 (BUF : ℤ) = sr2gcTL numR numI numJ Q TT EO EI ED LO LV nB nG ROWS GOFF XI REG G0 SCRATCH
        nRd OEI OED OLO OLV BUF 0 by simp [sr2gcTL]]
  light_call (sr2gc_fill_meets (d := d + 1) (A := SCRATCH) (n := NQ) hpF hs (by omega))
    using sr2gcTL, ← zNQ with r1 μ1 ⟨hz1, hf1⟩
  light_call (sr2gc_fill_meets (d := d + 1) (A := BUF) (n := Q) hpF hs (by omega))
    using sr2gcTL with r2 μ2 ⟨hz2, hf2⟩
  have hb2 : ∀ a < G0, μ2 a = μ a := fun a ha => by
    rw [hf2 a (Or.inl (by omega)), hf1 a (Or.inl (by omega))]
  have HE2 := HE.congr hb2
  have hmk : ∀ key < numI * Q, μ2 (SCRATCH + key) = 0 := fun key hk => by
    rw [hf2 _ (Or.inl (by omega))]; exact hz1 key (by omega)
  have L : Sr2gcELay lim OEI OED SCRATCH nRd numI Q := ⟨hs, by omega, by omega, by omega, hwQ⟩
  light_call (sr2gc_epart_meets (d := d + 1) (OEO := G0) hpE hpG hpR (by omega) L HE2 (by omega)
    hmk hcnt) using sr2gcTL with r3 μ3 ⟨eR, hE, hO, hW, hlen, hfr3⟩
  have hb3 : ∀ a < G0, μ3 a = μ a := fun a ha => by
    rw [hfr3 a (by omega) (fun h => by unfold Sr2gcEW at h; omega), hb2 a ha]
  have HL3 := (HL.congr hb3).mono (show G0 ≤ OLO by omega)
  have hbuf : ∀ y < Q, μ3 (BUF + y) = 0 := fun y hy => by
    rw [hfr3 _ (by omega) (fun h => by unfold Sr2gcEW at h; omega), hz2 y hy]
  light_call (sr2gc_lpart_meets (d := d + 1) hpL hpC hpLR hpS (by omega) hs HL3 (by omega)
    (by omega) (show OLV + LMb + Q ≤ BUF by omega) (by omega) hwQ htot hbuf)
    using sr2gcTL with r4 μ4 ⟨hc1, hc2, -, hfr4⟩
  refine Ends.setTo 0 ?_ (by light_side [sr2gcTL]) (by light_time)
  have hoff : sr2bOff (fun g => (eR g).length) nG ≤ nRd := hlen.trans hcnt
  rw [show G0 + nG + 1 + 2 * nRd = OLO by omega, show G0 + nG + 1 + nRd = OED by omega,
    show G0 + nG + 1 = OEI by omega, show OLO + (nG * numJ + 1) = OLV by omega]
  dsimp only
  refine ⟨eR, hE, fun g hg => ?_, fun g hg t ht => ?_, hlen, fun c hc => ?_, hc2, fun a ha => ?_⟩
  · rw [hfr4 _ (Or.inl (by omega))]; exact hO g hg
  · have hm := sr2bOff_mono (fun g => (eR g).length) (show g + 1 ≤ nG by omega)
    rw [sr2bOff_succ] at hm
    rw [hfr4 _ (Or.inl (by omega)), hfr4 _ (Or.inl (by omega))]
    exact hW g hg t ht
  · exact hc1 c hc
  · rw [hfr4 _ (Or.inl (by omega))]; exact hb3 a ha

end ram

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
# Shared-rows 2.8532298: S1b-2b, counting for the group CSR (`ModSr2BandRound2GcsrCnt`)

Prefix `sr2gc`. Total lengths of the group lists (`E`: at most the batch reads, `L`: at most the
`L` total of the batch rows) and the time of the main body.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- One group list is at most the sum of the row lists of its group. -/
theorem sr2gc_LR_len_le {lo lv rw xv go : ℕ → ℕ} {numJ Q nG g j : ℕ} (hg : g < nG) (hj : j < numJ) :
    (sr2gcLR lo lv rw xv go numJ Q nG (g * numJ + j)).length ≤
      ∑ k ∈ Finset.Ico (go g) (go (g + 1)), (lo (rw k * numJ + j + 1) - lo (rw k * numJ + j)) := by
  classical
  have hnd : (sr2gcLR lo lv rw xv go numJ Q nG (g * numJ + j)).Nodup :=
    (sr2gc_LR_sorted lo lv rw xv go numJ Q nG _).imp fun h => ne_of_lt h
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : (sr2gcLR lo lv rw xv go numJ Q nG (g * numJ + j)).toFinset ⊆
      (Finset.Ico (go g) (go (g + 1))).biUnion fun k =>
        (Finset.Ico (lo (rw k * numJ + j)) (lo (rw k * numJ + j + 1))).image
          fun q => sr2gcAdd (lv q) (xv k) Q := by
    intro y hy
    rw [List.mem_toFinset, sr2gc_LR_mem hg hj] at hy
    obtain ⟨-, k, hk1, hk2, q, hq1, hq2, rfl⟩ := hy
    rw [Finset.mem_biUnion]
    exact ⟨k, Finset.mem_Ico.2 ⟨hk1, hk2⟩, Finset.mem_image.2 ⟨q, Finset.mem_Ico.2 ⟨hq1, hq2⟩, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine Finset.sum_le_sum fun k _ => Finset.card_image_le.trans ?_
  rw [Nat.card_Ico]

/-- **L total.** -/
theorem sr2gc_LR_total {lo lv rw xv go : ℕ → ℕ} {numR numJ Q nG nB : ℕ}
    (h0 : go 0 = 0) (hE : go nG = nB) (hm : ∀ g < nG, go g ≤ go (g + 1))
    (hr : ∀ k < nB, rw k < numR) (hinj : ∀ k < nB, ∀ k' < nB, rw k = rw k' → k = k')
    (hlo : ∀ c < numR * numJ, lo c ≤ lo (c + 1)) :
    sr2bOff (fun c => (sr2gcLR lo lv rw xv go numJ Q nG c).length) (nG * numJ) ≤
      lo (numR * numJ) := by
  rw [sr2bOff_blocks]
  set D : ℕ → ℕ := fun c => lo (c + 1) - lo c with hD
  calc ∑ g ∈ Finset.range nG, sr2bOff (fun j =>
          (sr2gcLR lo lv rw xv go numJ Q nG (g * numJ + j)).length) numJ
      ≤ ∑ g ∈ Finset.range nG, ∑ j ∈ Finset.range numJ,
          ∑ k ∈ Finset.Ico (go g) (go (g + 1)), D (rw k * numJ + j) := by
        refine Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun j hj => ?_
        exact sr2gc_LR_len_le (Finset.mem_range.1 hg) (Finset.mem_range.1 hj)
    _ = ∑ g ∈ Finset.range nG, ∑ k ∈ Finset.Ico (go g) (go (g + 1)),
          ∑ j ∈ Finset.range numJ, D (rw k * numJ + j) :=
        Finset.sum_congr rfl fun g _ => Finset.sum_comm
    _ = ∑ k ∈ Finset.range nB, ∑ j ∈ Finset.range numJ, D (rw k * numJ + j) :=
        sr2gc_sum_groups go nG nB h0 hE hm _
    _ ≤ ∑ r ∈ Finset.range numR, ∑ j ∈ Finset.range numJ, D (r * numJ + j) :=
        sr2gc_sum_rows_le rw nB numR hr hinj (fun r => ∑ j ∈ Finset.range numJ, D (r * numJ + j))
    _ = sr2bOff D (numR * numJ) := (sr2bOff_blocks D numJ numR).symm
    _ = lo (numR * numJ) - lo 0 := sr2gc_tele lo _ hlo
    _ ≤ lo (numR * numJ) := Nat.sub_le _ _

/-- **E total.** -/
theorem sr2gc_RL_total {eo rw : ℕ → ℕ} {numR nB : ℕ} (hr : ∀ k < nB, rw k < numR)
    (hinj : ∀ k < nB, ∀ k' < nB, rw k = rw k' → k = k') (heo : ∀ r < numR, eo r ≤ eo (r + 1)) :
    ∑ k ∈ Finset.range nB, sr2gcRL eo rw k ≤ eo numR := by
  calc ∑ k ∈ Finset.range nB, sr2gcRL eo rw k
      ≤ ∑ r ∈ Finset.range numR, (eo (r + 1) - eo r) :=
        sr2gc_sum_rows_le rw nB numR hr hinj (fun r => eo (r + 1) - eo r)
    _ = eo numR - eo 0 := sr2gc_tele eo _ heo
    _ ≤ eo numR := Nat.sub_le _ _

theorem sr2gc_epartT_le {eo rw go : ℕ → ℕ} {nG nB E : ℕ}
    (h0 : go 0 = 0) (hE : go nG = nB) (hm : ∀ g < nG, go g ≤ go (g + 1))
    (hRL : ∑ k ∈ Finset.range nB, sr2gcRL eo rw k ≤ E) :
    sr2gcEPartT eo rw go nG ≤ 100 * E + 100 * nB + 70 * nG + 20 := by
  unfold sr2gcEPartT sr2gcEGrpT
  have h1 : ∑ g ∈ Finset.range nG, (∑ k ∈ Finset.Ico (go g) (go (g + 1)),
      (100 * sr2gcRL eo rw k + 100) + 30 + 40) =
      ∑ k ∈ Finset.range nB, (100 * sr2gcRL eo rw k + 100) + 70 * nG := by
    rw [← sr2gc_sum_groups go nG nB h0 hE hm, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  have h2 : ∑ k ∈ Finset.range nB, (100 * sr2gcRL eo rw k + 100) =
      100 * ∑ k ∈ Finset.range nB, sr2gcRL eo rw k + 100 * nB := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
  omega

theorem sr2gc_lpartT_le {go : ℕ → ℕ} {numJ Q nG nB : ℕ}
    (h0 : go 0 = 0) (hE : go nG = nB) (hm : ∀ g < nG, go g ≤ go (g + 1)) :
    sr2gcLPartT go numJ Q nG ≤ numJ * ((30 * Q + 60) * nB + nG * (30 * Q + 108)) + 20 * nG + 20 := by
  unfold sr2gcLPartT sr2gcCellT
  have ht := sr2gc_tele go nG hm
  rw [h0, hE, Nat.sub_zero] at ht
  have h1 : ∑ g ∈ Finset.range nG, (numJ * ((go (g + 1) - go g) * (30 * Q + 60) + 30 * Q + 60 + 48)
      + 20) = numJ * ((30 * Q + 60) * ∑ g ∈ Finset.range nG, (go (g + 1) - go g) +
        nG * (30 * Q + 108)) + 20 * nG := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    ring
  rw [h1, ht]

theorem sr2gc_topT_le {eo rw go : ℕ → ℕ} {numI numJ Q nG nB E : ℕ}
    (h0 : go 0 = 0) (hE : go nG = nB) (hm : ∀ g < nG, go g ≤ go (g + 1))
    (hRL : ∑ k ∈ Finset.range nB, sr2gcRL eo rw k ≤ E) (hQ : 1 ≤ Q) (hI : 1 ≤ numI) :
    sr2gcTopT eo rw go numI numJ Q nG ≤
      400 * (1 + nB + nG + E + numI * Q + (nB + nG) * numJ * Q) := by
  unfold sr2gcTopT
  have hE' := sr2gc_epartT_le h0 hE hm hRL
  have hL := sr2gc_lpartT_le (numJ := numJ) (Q := Q) h0 hE hm
  have a1 : Q ≤ numI * Q := Nat.le_mul_of_pos_left Q hI
  have a2 : numJ * ((30 * Q + 60) * nB + nG * (30 * Q + 108)) ≤ 138 * ((nB + nG) * numJ * Q) := by
    have b1 : nB ≤ nB * Q := Nat.le_mul_of_pos_right nB hQ
    have b2 : nG ≤ nG * Q := Nat.le_mul_of_pos_right nG hQ
    have : (30 * Q + 60) * nB + nG * (30 * Q + 108) ≤ 138 * ((nB + nG) * Q) := by nlinarith
    calc _ ≤ numJ * (138 * ((nB + nG) * Q)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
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
# Shared-rows 2.8532298: S1b-2b, bridges of the group CSR (`ModSr2BandRound2GcsrBr`)

Prefix `sr2gc`. The plain lists of the group CSR program (`Sr2gcGrpE`, `Sr2gcGrpL`, `sr2gcLR`) on
the data of a round (`csr`, `G`, `ξ`, `reg`) are exactly the requests and lists of
`sr2bd2GInst`, and their total lengths are at most `csr.eOff numR`, `csr.lOff (numR · numJ)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Br

variable {numR numI numJ w nB nG eb : ℕ}

/-- Batch rows as plain function. -/
def sr2gcRw (G : Sr2bd2Grp numR nB nG eb) (k : ℕ) : ℕ :=
  if h : k < nB then (G.rows ⟨k, h⟩).val else 0

/-- Batch rotations as plain function. -/
def sr2gcXv (ξ : Fin nB → ZMod (2 ^ w)) (k : ℕ) : ℕ :=
  if h : k < nB then (ξ ⟨k, h⟩).val else 0

theorem sr2gc_rw_fin (G : Sr2bd2Grp numR nB nG eb) (k : Fin nB) :
    sr2gcRw G k.val = (G.rows k).val := by
  unfold sr2gcRw; simp [k.2]

theorem sr2gc_xv_fin (ξ : Fin nB → ZMod (2 ^ w)) (k : Fin nB) :
    sr2gcXv ξ k.val = (ξ k).val := by
  unfold sr2gcXv; simp [k.2]

theorem sr2gc_nat_eq {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : (a : ZMod (2 ^ w)) = b) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem sr2gc_k_lt (G : Sr2bd2Grp numR nB nG eb) {g k : ℕ} (hg : g < nG)
    (hk : k < G.goff (g + 1)) : k < nB := by
  have := G.goff_mono' (a := g + 1) (b := nG) (by omega) le_rfl
  rw [G.goff_end] at this; omega

variable {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

/-- **E bridge.** -/
theorem sr2gc_bridge_E (csr : SrListCsr inst μ) (G : Sr2bd2Grp numR nB nG eb) (hG : 0 < nG)
    (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) (g : Fin nG) (i : Fin numI) (d : ZMod (2 ^ w)) :
    Sr2gcGrpE csr.eOff (fun p => (csr.eI p).val) (fun p => (csr.eD p).val) (sr2gcRw G)
      (sr2gcXv ξ) reg (2 ^ w) (G.goff g.val) (G.goff (g.val + 1)) (i.val, d.val) ↔
      d ∈ (sr2bd2GInst inst csr G hG ξ reg).E g i := by
  change _ ↔ d ∈ sr2bdGE G.inB (G.gof hG) (G.xi ξ) (sr2bd2RegF csr reg) g i
  rw [sr2bd_mem_GE]
  constructor
  · rintro ⟨k, hk1, hk2, p, hp1, hp2, hpr, he⟩
    have hkB := sr2gc_k_lt G g.2 hk2
    set kk : Fin nB := ⟨k, hkB⟩
    have hrw : sr2gcRw G k = (G.rows kk).val := sr2gc_rw_fin G kk
    have hxv : sr2gcXv ξ k = (ξ kk).val := sr2gc_xv_fin ξ kk
    rw [hrw] at hp1 hp2
    rw [hxv] at he
    simp only [sr2gcPair, Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    refine ⟨G.rows kk, ⟨G.inB_rows kk, Fin.ext ?_⟩, ?_⟩
    · rw [G.gof_rows hG kk]; exact G.gidx_eq g.2 hk1 hk2
    · rw [sr2bd2_mem_regF, G.xi_rows]
      refine ⟨p, hpr, ⟨hp1, hp2⟩, Fin.ext he1.symm, ?_⟩
      have hd : d = (((csr.eD p).val : ℕ) : ZMod (2 ^ w)) - (((ξ kk).val : ℕ) : ZMod (2 ^ w)) := by
        rw [(sr2gc_val_eq (sr2gc_sub_lt (ZMod.val_lt _) (ZMod.val_lt _)) d).1 he2,
          sr2gc_sub_cast (ZMod.val_lt _)]
      rw [hd, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  · rintro ⟨r, ⟨h1, h2⟩, h3⟩
    obtain ⟨kk, rfl⟩ := (G.inB_iff r).1 h1
    rw [sr2bd2_mem_regF, G.xi_rows] at h3
    obtain ⟨p, hpr, ⟨hp1, hp2⟩, he1, he2⟩ := h3
    have hgk : G.gidx kk.val = g.val := by rw [← G.gof_rows hG kk, h2]
    obtain ⟨-, hk1, hk2⟩ := G.gidx_spec kk.2
    rw [hgk] at hk1 hk2
    refine ⟨kk.val, hk1, hk2, p, ?_, ?_, hpr, ?_⟩
    · rw [sr2gc_rw_fin]; exact hp1
    · rw [sr2gc_rw_fin]; exact hp2
    · simp only [sr2gcPair, Prod.mk.injEq]
      refine ⟨by rw [he1], ?_⟩
      rw [sr2gc_xv_fin, sr2gc_val_eq (sr2gc_sub_lt (ZMod.val_lt _) (ZMod.val_lt _)),
        sr2gc_sub_cast (ZMod.val_lt _), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, he2]
      ring

/-- **L bridge.** -/
theorem sr2gc_bridge_L (csr : SrListCsr inst μ) (G : Sr2bd2Grp numR nB nG eb) (hG : 0 < nG)
    (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ)
    (hLV : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w)
    (g : Fin nG) (j : Fin numJ) {y : ℕ} (hy : y < 2 ^ w) :
    Sr2gcGrpL csr.lOff (fun q => (μ (csr.L_VAL + q)).toNat) (sr2gcRw G) (sr2gcXv ξ) numJ (2 ^ w)
      (G.goff g.val) (G.goff (g.val + 1)) j.val y ↔
      (y : ZMod (2 ^ w)) ∈ (sr2bd2GInst inst csr G hG ξ reg).L g j := by
  change _ ↔ (y : ZMod (2 ^ w)) ∈ sr2bdGL inst G.inB (G.gof hG) (G.xi ξ) g j
  rw [sr2bd_mem_GL]
  constructor
  · rintro ⟨k, hk1, hk2, q, hq1, hq2, hyq⟩
    have hkB := sr2gc_k_lt G g.2 hk2
    set kk : Fin nB := ⟨k, hkB⟩
    have hrw : sr2gcRw G k = (G.rows kk).val := sr2gc_rw_fin G kk
    have hxv : sr2gcXv ξ k = (ξ kk).val := sr2gc_xv_fin ξ kk
    rw [hrw] at hq1 hq2
    rw [hxv] at hyq
    have hc : (G.rows kk).val * numJ + j.val < numR * numJ := sr2cr_lt_mul (G.rows kk).2 j.2
    have hqL : q < csr.lOff (numR * numJ) :=
      lt_of_lt_of_le hq2 (sr2cr_lOff_mono csr (by omega) le_rfl)
    obtain ⟨b1, b2⟩ := hLV q hqL
    refine ⟨G.rows kk, ⟨G.inB_rows kk, Fin.ext ?_⟩, ?_⟩
    · rw [G.gof_rows hG kk]; exact G.gidx_eq g.2 hk1 hk2
    · rw [csr.hl_mem_iff, G.xi_rows]
      refine ⟨q, hq1, hq2, ?_⟩
      have hyz : (y : ZMod (2 ^ w)) - ξ kk = (((μ (csr.L_VAL + q)).toNat : ℕ) : ZMod (2 ^ w)) := by
        rw [hyq, sr2gc_add_cast, ZMod.natCast_zmod_val]; ring
      have b3 : μ (csr.L_VAL + q) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast b2
      rw [hyz, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
  · rintro ⟨r, ⟨h1, h2⟩, h3⟩
    obtain ⟨kk, rfl⟩ := (G.inB_iff r).1 h1
    rw [csr.hl_mem_iff, G.xi_rows] at h3
    obtain ⟨q, hq1, hq2, hq⟩ := h3
    have hgk : G.gidx kk.val = g.val := by rw [← G.gof_rows hG kk, h2]
    obtain ⟨-, hk1, hk2⟩ := G.gidx_spec kk.2
    rw [hgk] at hk1 hk2
    refine ⟨kk.val, hk1, hk2, q, by rw [sr2gc_rw_fin]; exact hq1, by rw [sr2gc_rw_fin]; exact hq2, ?_⟩
    have hlv : (μ (csr.L_VAL + q)).toNat = ((y : ZMod (2 ^ w)) - ξ kk).val := by
      rw [hq, Int.toNat_natCast]
    rw [sr2gc_xv_fin]
    have hlt : (μ (csr.L_VAL + q)).toNat < 2 ^ w := by rw [hlv]; exact ZMod.val_lt _
    refine sr2gc_nat_eq hy (sr2gc_add_lt hlt (ZMod.val_lt _)) ?_
    show _ = ((sr2gcAdd (μ (csr.L_VAL + q)).toNat (ξ kk).val (2 ^ w) : ℕ) : ZMod (2 ^ w))
    rw [sr2gc_add_cast, hlv, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring

end Br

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
# Shared-rows 2.8532298: S1b-2b, the group CSR (`ModSr2BandRound2GcsrDone`)

Prefix `sr2gc`. **`sr2bd2_gcsr_done : type_of% @sr2bd2_gcsr`**: the program `sr2gcProg` (main body
`sr2gcTopBody` at index `0`) builds the CSR of `sr2bd2GInst` at the layout `sr2bd2G*` from `G0`
(`sr2bCsrOfLists` on the lists of `sr2gc_top_meets`, bridged by `sr2gc_bridge_E/L`).
Constants: `cT = 400`, `cS = 1`, `cW = 100`, `cD = 3`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The program: main body, fill, `E` part, `E` group, `E` row, `L` part, `L` cell, `L` row,
`L` scan. -/
def sr2gcProg : Program :=
  [sr2gcTopBody 1 2 5, sr2gcFillBody, sr2gcEPartBody 3, sr2gcEGrpBody 4, sr2gcERowBody,
    sr2gcLPartBody 6, sr2gcLCellBody 7 8, sr2gcLRowBody, sr2gcLScanBody]

set_option maxHeartbeats 8000000 in
theorem sr2bd2_gcsr_done : stub_pi% @sr2bd2_gcsr.stmt := by
  refine ⟨sr2gcProg, 0, 400, 1, 100, 3, ?_⟩
  intro R lim dp numR numI numJ w inst μ csr eb nB nG ROWS GOFF XI REG G0 SCRATCH G hG ξ reg
    hMem hXI hREG hreg hLV hIn hLay hSp hSW hW hD
  have hnI : 0 < numI := Fin.pos (csr.eI 0)
  have hQ : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hprod : 1 ≤ (1 + numI) * (1 + numJ) * 2 ^ w :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hwQ : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word := by
    have : 2 * 2 ^ w ≤ 100 * ((1 + numI) * (1 + numJ) * 2 ^ w) := by
      have : 2 ^ w ≤ (1 + numI) * (1 + numJ) * 2 ^ w := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    exact le_trans (by exact_mod_cast this) hW
  have hs : Std lim := ⟨hSW, le_trans (by exact_mod_cast (show 100 ≤ 100 * ((1 + numI) * (1 + numJ) *
    2 ^ w) by omega)) hW⟩
  -- input facts
  have hInS : ∀ a, sr2stIn csr a → a < G0 := fun a h => hIn a (Or.inl h)
  have heoM : ∀ p, p < csr.eOff numR → csr.E_I + p < G0 ∧ csr.E_D + p < G0 ∧ REG + p < G0 :=
    fun p hp => ⟨hInS _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))),
      hInS _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))),
      hIn _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))⟩
  have HE : Sr2gcEIn μ csr.E_OFF csr.E_I csr.E_D ROWS GOFF XI REG nB nG numR numI (2 ^ w) G0
      csr.eOff (fun p => (csr.eI p).val) (fun p => (csr.eD p).val) (sr2gcRw G) (sr2gcXv ξ)
      G.goff reg := {
    goE := G.goff_end
    gom := G.goff_mono
    goM := fun g hg => hMem.2 g hg
    goA := hIn _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    rwM := fun k hk => by
      have e1 : sr2gcRw G k = (G.rows ⟨k, hk⟩).val := sr2gc_rw_fin G ⟨k, hk⟩
      have e2 : sr2gcXv ξ k = (ξ ⟨k, hk⟩).val := sr2gc_xv_fin ξ ⟨k, hk⟩
      rw [e1, e2]
      exact ⟨hMem.1 ⟨k, hk⟩, hXI ⟨k, hk⟩, (G.rows _).2, ZMod.val_lt _,
        hIn _ (Or.inr (Or.inl ⟨by omega, by omega⟩)),
        hIn _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))⟩
    eoM := fun r hr => csr.heOff_mem r hr
    eoA := hInS _ (Or.inr (Or.inl ⟨by omega, by omega⟩))
    eom := csr.heOff_mono
    rd := fun k hk p h1 h2 => by
      have hr : sr2gcRw G k < numR := by rw [sr2gc_rw_fin G ⟨k, hk⟩]; exact (G.rows _).2
      have hp : p < csr.eOff numR :=
        lt_of_lt_of_le h2 (sr2gc_mono_le csr.heOff_mono (by omega) le_rfl)
      obtain ⟨m1, m2⟩ := csr.he_mem p hp
      obtain ⟨a1, a2, a3⟩ := heoM p hp
      exact ⟨m1, m2, hREG p hp, (csr.eI p).2, ZMod.val_lt _, a1, a2, a3⟩ }
  have HL : Sr2gcLIn μ csr.L_OFF csr.L_VAL ROWS GOFF XI nB nG numR numJ (2 ^ w) G0
      csr.lOff (fun q => (μ (csr.L_VAL + q)).toNat) (sr2gcRw G) (sr2gcXv ξ) G.goff := {
    goE := HE.goE
    gom := HE.gom
    goM := HE.goM
    goA := HE.goA
    rwM := HE.rwM
    loM := fun c hc => csr.hlOff_mem c hc
    loA := hInS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
    lom := csr.hlOff_mono
    lvM := fun q hq => by
      obtain ⟨b1, b2⟩ := hLV q hq
      have b3 : μ (csr.L_VAL + q) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast b2
      exact ⟨by omega, by omega⟩
    lvA := fun q hq => hInS _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))
    hlen := fun r hr j hj => csr.hl_len ⟨r, hr⟩ ⟨j, hj⟩ }
  have hinj : ∀ k < nB, ∀ k' < nB, sr2gcRw G k = sr2gcRw G k' → k = k' := fun k hk k' hk' h => by
    rw [sr2gc_rw_fin G ⟨k, hk⟩, sr2gc_rw_fin G ⟨k', hk'⟩] at h
    have := G.rows_inj (Fin.ext h)
    simpa using this
  have hcnt := sr2gc_RL_total (eo := csr.eOff) (numR := numR) (fun k hk => HE.rwM k hk |>.2.2.1)
    hinj csr.heOff_mono
  have htot := sr2gc_LR_total (lo := csr.lOff) (lv := fun q => (μ (csr.L_VAL + q)).toNat)
    (xv := sr2gcXv ξ) (Q := 2 ^ w) (numJ := numJ) G.goff_zero G.goff_end G.goff_mono
    (fun k hk => HE.rwM k hk |>.2.2.1) hinj csr.hlOff_mono
  have hlay : G0 + (nG + 1 + 2 * csr.eOff numR + (nG * numJ + 1) + csr.lOff (numR * numJ) +
      2 * 2 ^ w) ≤ SCRATCH := by unfold sr2bd2GSize at hLay; omega
  have hsp : SCRATCH + numI * 2 ^ w + 2 ^ w ≤ lim.space := by omega
  have hT := sr2gc_topT_le (eo := csr.eOff) (rw := sr2gcRw G) (numJ := numJ) G.goff_zero
    G.goff_end G.goff_mono hcnt hQ hnI
  refine (sr2gc_top_meets (P := sr2gcProg ++ R) (d := dp) (iT := 0) (iF := 1) (iE := 2) (iG := 3)
    (iR := 4) (iL := 5) (iC := 6) (iLR := 7) (iS := 8) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by omega) hs HE HL (csr.heOff_mem numR le_rfl) hcnt htot hlay hsp hwQ).mono hT ?_
  rintro - μ' ⟨eR, hE, hO, hWr, hlen, hLO, hLW, hfr⟩
  refine ⟨sr2bCsrOfLists (sr2bd2GInst inst csr G hG ξ reg) μ' csr.T_TAB G0 (G0 + nG + 1)
    (G0 + nG + 1 + csr.eOff numR) (G0 + nG + 1 + 2 * csr.eOff numR)
    (G0 + nG + 1 + 2 * csr.eOff numR + (nG * numJ + 1)) eR
    (sr2gcLR csr.lOff (fun q => (μ (csr.L_VAL + q)).toNat) (sr2gcRw G) (sr2gcXv ξ) G.goff numJ
      (2 ^ w) nG) hnI
    (fun i j => ?_) hO hWr (fun r hr x hx => (hE r hr).2.1 x hx) (fun v => (hE v.val v.2).1)
    (fun v i d => ?_) hLO hLW (fun idx _ x hx => sr2gc_LR_lt hx)
    (fun idx _ => sr2gc_LR_sorted _ _ _ _ _ _ _ _ _) (fun v j l => ?_),
    rfl, rfl, rfl, rfl, rfl, rfl, hlen.trans hcnt, htot, fun p hp => ?_, hfr⟩
  · have := sr2cr_lt_mul i.2 j.2
    rw [hfr _ (hInS _ (Or.inl ⟨by omega, by omega⟩))]
    exact csr.hT i j
  · rw [(hE v.val v.2).2.2]
    exact sr2gc_bridge_E csr G hG ξ reg v i d
  · rw [sr2gc_LR_mem v.2 j.2]
    have hb := sr2gc_bridge_L csr G hG ξ reg hLV v j (ZMod.val_lt l)
    rw [ZMod.natCast_zmod_val] at hb
    exact ⟨fun h => hb.1 h.2, fun h => ⟨ZMod.val_lt l, hb.2 h⟩⟩
  · obtain ⟨c, hc, h1, h2⟩ := sr2bOff_row _ (nG * numJ) p hp
    rw [sr2bOff_succ] at h2
    have ht : p - sr2bOff (fun c => (sr2gcLR csr.lOff (fun q => (μ (csr.L_VAL + q)).toNat)
      (sr2gcRw G) (sr2gcXv ξ) G.goff numJ (2 ^ w) nG c).length) c <
        (sr2gcLR csr.lOff (fun q => (μ (csr.L_VAL + q)).toNat) (sr2gcRw G) (sr2gcXv ξ) G.goff numJ
          (2 ^ w) nG c).length := by omega
    have hv := hLW c hc _ ht
    rw [Nat.add_sub_cancel' h1] at hv
    have hx := sr2gc_LR_lt (List.getElem_mem ht)
    show 0 ≤ μ' (G0 + nG + 1 + 2 * csr.eOff numR + (nG * numJ + 1) + p) ∧
      μ' (G0 + nG + 1 + 2 * csr.eOff numR + (nG * numJ + 1) + p) < 2 ^ w
    rw [hv]
    exact ⟨by positivity, by exact_mod_cast hx⟩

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
# Hub planner stage E: the histogram folds at every order (`ModSr2Hub2PlanQCoreERFold`)

Prefix `sr2h2qer`. `sr2h2qerFABody iF`, args `[0 nRows, 1 Q, 2 w, 3 H_FULL, 4 HB]`
(`nRows = numR·numJ`, `Q = 2^w`): for `r = 0, …, w` it calls the folder `srFoldHistModBody`
(at `iF`) with `R_DIV = 2^r` into the block `HB + r·(nRows·Q)`. Afterwards
`HB[r·nRows·Q + (v·numJ + j)·2^r + δ] = srDemHist … r v j δ`.
Registers: `5 R = 2^r, 6 dest, 7 r, 8 call result`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The all-orders fold. -/
def sr2h2qerFABody (iF : ℕ) : Stmt :=
  .set 5 (k 1) ;; .set 6 (v 4) ;;
  Stmt.for 7 (v 2 +' k 1)
    (.call iF [v 0, v 1, v 5, v 3, v 6] 8 ;;
     .set 6 (v 6 +' v 0 *' v 1) ;; .set 5 (v 5 +' v 5))

/-- Time of the all-orders fold. -/
def sr2h2qerFATime (nRows Q w : ℕ) : ℕ := (w + 1) * (srFoldHistModSteps nRows Q + 60) + 30

/-- The folded block of order `r`. -/
def Sr2h2qerFolded {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) (HB : ℕ) (μ : ℕ → ℤ) (r : ℕ) : Prop :=
  ∀ (v : Fin numR) (j : Fin numJ) (δ : ZMod (2 ^ r)),
    μ (HB + r * (numR * numJ * 2 ^ w) + (v.val * numJ + j.val) * 2 ^ r + δ.val) =
      (srDemHist inst eyMask r v j δ : ℤ)

set_option maxHeartbeats 1000000 in
theorem sr2h2qerFA_ends {lim : Limits} {P : Program} {d iF : ℕ} {numR numI numJ w : ℕ}
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    {H_FULL HB : ℕ} {μ : ℕ → ℤ} (hP : P[iF]? = some srFoldHistModBody)
    (hFull : ∀ (v : Fin numR) (j : Fin numJ) (δ : ZMod (2 ^ w)),
      μ (H_FULL + (v.val * numJ + j.val) * 2 ^ w + δ.val) = (srDemHist inst eyMask w v j δ : ℤ))
    (hsp_full : H_FULL + (numR * numJ) * 2 ^ w ≤ lim.space)
    (hsp : HB + (w + 1) * (numR * numJ * 2 ^ w) ≤ lim.space)
    (hspw : (lim.space : ℤ) ≤ lim.word) (hcap_w : (inst.capA : ℤ) ≤ lim.word)
    (hQw : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word) (hww : ((w + 1 : ℕ) : ℤ) ≤ lim.word)
    (hdisj : H_FULL + (numR * numJ) * 2 ^ w ≤ HB ∨
      HB + (w + 1) * (numR * numJ * 2 ^ w) ≤ H_FULL)
    (hd : d + 1 < lim.depth) :
    Ends lim P d (sr2h2qerFABody iF)
      ⟨frame [((numR * numJ : ℕ) : ℤ), ((2 ^ w : ℕ) : ℤ), (w : ℤ), (H_FULL : ℤ), (HB : ℤ)], μ⟩
      (sr2h2qerFATime (numR * numJ) (2 ^ w) w) fun σ =>
        (∀ r ≤ w, Sr2h2qerFolded inst eyMask HB σ.mem r) ∧
        ∀ a, (a < HB ∨ HB + (w + 1) * (numR * numJ * 2 ^ w) ≤ a) → σ.mem a = μ a := by
  unfold sr2h2qerFABody sr2h2qerFATime
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hspw
  have hQpos : 0 < 2 ^ w := Nat.two_pow_pos w
  refine sr_setThen (1 : ℤ) ?_ (sr_gv_const (c := 1) (by omega)) (by light_time)
  refine sr_setThen (HB : ℤ) ?_ (sr_gv_var (by simp [frame])) (by light_time)
  let I (j : ℕ) (σ : State) : Prop :=
    (∀ r, r < 5 → σ.loc r = ([((numR * numJ : ℕ) : ℤ), ((2 ^ w : ℕ) : ℤ), (w : ℤ), (H_FULL : ℤ),
      (HB : ℤ)] : List ℤ).getD r 0) ∧ σ.loc 5 = ((2 ^ j : ℕ) : ℤ) ∧
    σ.loc 6 = ((HB + j * (numR * numJ * 2 ^ w) : ℕ) : ℤ) ∧
    (∀ r < j, Sr2h2qerFolded inst eyMask HB σ.mem r) ∧
    ∀ a, (a < HB ∨ HB + j * (numR * numJ * 2 ^ w) ≤ a) → σ.mem a = μ a
  have hBle : ∀ j ≤ w + 1, j * (numR * numJ * 2 ^ w) ≤ (w + 1) * (numR * numJ * 2 ^ w) :=
    fun j hj => Nat.mul_le_mul_right _ hj
  refine Ends.for I (w + 1) (srFoldHistModSteps (numR * numJ) (2 ^ w) + 40) ?_ ?_ ?_ ?_ hww
    (by light_time)
  · refine ⟨fun r hr => ?_, by simp, by simp, fun r hr => absurd hr (by omega), fun a _ => rfl⟩
    dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    rfl
  · rintro j ⟨lj, μj⟩ hj h7 ⟨hl, h5, h6, hdone, hout⟩
    dsimp only at hl h5 h6 hdone hout h7
    have hjw : j ≤ w := by omega
    have e0 : lj 0 = ((numR * numJ : ℕ) : ℤ) := by simpa using hl 0 (by omega)
    have e1 : lj 1 = ((2 ^ w : ℕ) : ℤ) := by simpa using hl 1 (by omega)
    have e3 : lj 3 = (H_FULL : ℤ) := by simpa using hl 3 (by omega)
    have hRle : 2 ^ j ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hjw
    have hA : numR * numJ * 2 ^ j ≤ numR * numJ * 2 ^ w := Nat.mul_le_mul_left _ hRle
    have hS1 : (j + 1) * (numR * numJ * 2 ^ w) = j * (numR * numJ * 2 ^ w) +
        numR * numJ * 2 ^ w := Nat.succ_mul _ _
    have hj1 := hBle (j + 1) (by omega)
    have hB1 : numR * numJ * 2 ^ w ≤ (w + 1) * (numR * numJ * 2 ^ w) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hFullj : ∀ (v : Fin numR) (jn : Fin numJ) (δ : ZMod (2 ^ w)),
        μj (H_FULL + (v.val * numJ + jn.val) * 2 ^ w + δ.val) =
          (srDemHist inst eyMask w v jn δ : ℤ) := by
      intro v jn δ
      have hlt : (v.val * numJ + jn.val) * 2 ^ w + δ.val < numR * numJ * 2 ^ w := by
        have h1 : v.val * numJ + jn.val + 1 ≤ numR * numJ := by
          have := v.isLt; have := jn.isLt; nlinarith
        have h2 := ZMod.val_lt δ
        have := Nat.mul_le_mul_right (2 ^ w) h1
        rw [Nat.succ_mul] at this
        omega
      rw [hout _ (by omega)]
      exact hFull v jn δ
    have HF := srFoldHistMod_demHist (lim := lim) (P := P) (d := d + 1) (H_FULL := H_FULL)
      (H_RED := HB + j * (numR * numJ * 2 ^ w)) hjw inst eyMask hFullj hsp_full
      (by omega) hspw hcap_w
      (by omega)
    have HM : Meets lim P iF (d + 1) [((numR * numJ : ℕ) : ℤ), ((2 ^ w : ℕ) : ℤ),
        ((2 ^ j : ℕ) : ℤ), (H_FULL : ℤ), ((HB + j * (numR * numJ * 2 ^ w) : ℕ) : ℤ)] μj
        (srFoldHistModSteps (numR * numJ) (2 ^ w)) fun _ m =>
        (∀ (v : Fin numR) (jn : Fin numJ) (δ : ZMod (2 ^ j)),
          m (HB + j * (numR * numJ * 2 ^ w) + (v.val * numJ + jn.val) * 2 ^ j + δ.val) =
            (srDemHist inst eyMask j v jn δ : ℤ)) ∧
        ∀ a, (a < HB + j * (numR * numJ * 2 ^ w) ∨
          HB + j * (numR * numJ * 2 ^ w) + numR * numJ * 2 ^ j ≤ a) → m a = μj a :=
      Meets.of_body hP HF
    refine Ends.callThen HM (fun r μ' hF => ?_) ?_ (by omega)
      (by light_time)
    · obtain ⟨hF1, hF2⟩ := hF
      have g6 : SrGives lim ⟨Function.update lj 8 r, μ'⟩ (v 6 +' v 0 *' v 1)
          ((HB + j * (numR * numJ * 2 ^ w) + numR * numJ * 2 ^ w : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (by simp [h6])) (sr_gv_mulN (sr_gv_var (by simp [e0]))
          (sr_gv_var (by simp [e1])) (hle _ (by omega)))
          (hle _ (by omega))
      refine sr_setThen _ ?_ g6 (by light_time)
      have g5 : SrGives lim ⟨Function.update (Function.update lj 8 r) 6
          ((HB + j * (numR * numJ * 2 ^ w) + numR * numJ * 2 ^ w : ℕ) : ℤ), μ'⟩ (v 5 +' v 5)
          ((2 ^ j + 2 ^ j : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (by simp [h5])) (sr_gv_var (by simp [h5]))
          (le_trans (by exact_mod_cast (show 2 ^ j + 2 ^ j ≤ 2 * 2 ^ w by omega)) hQw)
      refine sr_set _ ?_ g5 (by light_time)
      refine ⟨by simp [h7], fun r' hr' => ?_, ?_, ?_, fun r' hr' => ?_, fun a ha => ?_⟩
      · simp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hl r' hr'
      · simp [pow_succ, mul_two]
      · simp only [Function.update_of_ne (show (6 : ℕ) ≠ 7 by omega),
          Function.update_of_ne (show (6 : ℕ) ≠ 5 by omega), Function.update_self]
        rw [hS1]; push_cast; ring
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hr' | rfl
        · intro v jn δ
          have hblk : HB + r' * (numR * numJ * 2 ^ w) + (v.val * numJ + jn.val) * 2 ^ r' +
              δ.val < HB + j * (numR * numJ * 2 ^ w) := by
            have h1 : v.val * numJ + jn.val + 1 ≤ numR * numJ := by
              have := v.isLt; have := jn.isLt; nlinarith
            have h2 := ZMod.val_lt δ
            have h3 : 2 ^ r' ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h4 := Nat.mul_le_mul_right (2 ^ r') h1
            rw [Nat.succ_mul] at h4
            have h5' : numR * numJ * 2 ^ r' ≤ numR * numJ * 2 ^ w := Nat.mul_le_mul_left _ h3
            have h6' : (r' + 1) * (numR * numJ * 2 ^ w) ≤ j * (numR * numJ * 2 ^ w) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul] at h6'
            omega
          show μ' _ = _
          rw [hF2 _ (Or.inl hblk)]
          exact hdone r' hr' v jn δ
        · intro v jn δ
          exact hF1 v jn δ
      · show μ' a = μ a
        rw [hF2 a (by omega)]
        exact hout a (by omega)
    · refine ⟨?_, ?_⟩
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
      · simp [Expr.val, e0, e1, e3, h5, h6]
  · rintro σ _ ⟨_, _, _, hdone, hout⟩
    exact ⟨fun r hr => hdone r (by omega), hout⟩
  · rintro j σ hj _ ⟨hl, _⟩
    have e2 : σ.loc 2 = (w : ℤ) := by simpa using hl 2 (by omega)
    refine ⟨⟨trivial, ?_⟩, ?_⟩
    · have := hww; push_cast at this
      simp [Expr.Safe, Op.eval, Expr.val, e2, abs_le]; omega
    · simp [Expr.val, Op.eval, e2]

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
# W16(a) affine kind RAM, wEdges: the cost combinator (`ModSr2LayAffineKindRamEdDoneB`)

Prefix `sr2lake7`. From `Cnt + 1 ≤ sr2lcPow C K N r` and `Q ≤ B (log N + 1)^m` the core time
`Kc (Cnt + 1) Q^2` is at most `sr2lcPow (Kc C B^2) (K + 2m) N r`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lake7_pow_comb {Kc Cnt Q : ℕ} {C B : ℝ} {K m N : ℕ} {r : ℚ}
    (hCnt : ((Cnt + 1 : ℕ) : ℝ) ≤ sr2lcPow C K N r)
    (hQ : (Q : ℝ) ≤ B * (Real.log (N : ℝ) + 1) ^ m) (hN : 1 ≤ N) :
    ((Kc * (Cnt + 1) * Q ^ 2 : ℕ) : ℝ) ≤ sr2lcPow ((Kc : ℝ) * C * B ^ 2) (K + 2 * m) N r := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ2 : (Q : ℝ) ^ 2 ≤ (B * (Real.log (N : ℝ) + 1) ^ m) ^ 2 := pow_le_pow_left₀ hQ0 hQ 2
  have hKc : (0 : ℝ) ≤ Kc := Nat.cast_nonneg _
  push_cast at hCnt ⊢
  unfold sr2lcPow at hCnt ⊢
  have hP0 : 0 ≤ C * (Real.log N + 1) ^ K * (N : ℝ) ^ ((r : ℚ) : ℝ) :=
    le_trans (by positivity) hCnt
  have hF : (Kc : ℝ) * (Cnt + 1) * Q ^ 2 ≤ (Kc : ℝ) * (C * (Real.log N + 1) ^ K * (N : ℝ) ^ ((r : ℚ) : ℝ)) *
        (B * (Real.log N + 1) ^ m) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hCnt hKc) hQ2 (by positivity) (mul_nonneg hKc hP0)
  refine le_trans hF (le_of_eq ?_)
  generalize Real.log N + 1 = l
  rw [mul_pow, ← pow_mul, pow_add, mul_comm m 2]
  ring


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, wEdges: the edge-count bound F1(d) (`ModSr2LayAffineKindRamEdDoneC`)

Prefix `sr2lake8`. `sr2lake8_EL_le`: at a digit vector whose frame hypotheses hold
(`Sr2lakogHyp`, true at good `φ`), the writer's edge list has at most `numR·numJ·G` entries with
`G = labS·labT·17^dX·17^dZ`; and so does the edge set of the geometry frame.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- A group of the sorted points is inside a bin-and-row class, so it has at most `G` points. -/
theorem sr2lake8_grp_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR nP : ℕ}
    (bin row : Fin numR × Fin nP → ℕ)
    (hkey : ∀ P Q : Fin numR × Fin nP, bin P = bin Q → row P = row Q →
      sr2lagUS lay P.2.val = sr2lagUS lay Q.2.val ∧
      sr2lagOvS lay P.2.val = sr2lagOvS lay Q.2.val ∧
      sr2lagUT lay P.1.val = sr2lagUT lay Q.1.val ∧ sr2lagOvT lay P.1.val = sr2lagOvT lay Q.1.val ∧
      sr2lagCA φ (sr2lagU φ P.1.val P.2.val) = sr2lagCA φ (sr2lagU φ Q.1.val Q.2.val) ∧
      sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val) =
        sr2lagCB φ (sr2lagU φ Q.1.val Q.2.val) (sr2lagV φ Q.1.val Q.2.val))
    (D : Fin numR × Fin nP) :
    (sr2lkrgGrp bin row D).length ≤ lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ := by
  have hsub : (sr2lkrgGrp bin row D).toFinset ⊆
      univ.filter fun P => bin P = bin D ∧ row P = row D := by
    intro P hP
    simp only [List.mem_toFinset, sr2lkrgGrp, List.mem_filter, decide_eq_true_eq] at hP
    simp only [mem_filter, mem_univ, true_and]
    have := hP.2
    simp only [sr2lkrgKey, toLex_inj, Prod.mk.injEq] at this
    exact this
  have hnd : (sr2lkrgGrp bin row D).Nodup := (sr2lkrg_srt_nodup bin row).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine le_trans (card_le_card hsub) ?_
  exact sr2lakok_class_card φ _ fun P hP Q hQ => by
    simp only [mem_filter, mem_univ, true_and] at hP hQ
    exact hkey P Q (hP.1.trans hQ.1.symm) (hP.2.trans hQ.2.symm)

/-- **F1(d)**: the writer's edge list has at most `numR · numJ · G` entries. -/
theorem sr2lake8_EL_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (bin row : Fin numR × Fin nP → ℕ)
    (hkey : ∀ P Q : Fin numR × Fin nP, bin P = bin Q → row P = row Q →
      sr2lagUS lay P.2.val = sr2lagUS lay Q.2.val ∧
      sr2lagOvS lay P.2.val = sr2lagOvS lay Q.2.val ∧
      sr2lagUT lay P.1.val = sr2lagUT lay Q.1.val ∧ sr2lagOvT lay P.1.val = sr2lagOvT lay Q.1.val ∧
      sr2lagCA φ (sr2lagU φ P.1.val P.2.val) = sr2lagCA φ (sr2lagU φ Q.1.val Q.2.val) ∧
      sr2lagCB φ (sr2lagU φ P.1.val P.2.val) (sr2lagV φ P.1.val P.2.val) =
        sr2lagCB φ (sr2lagU φ Q.1.val Q.2.val) (sr2lagV φ Q.1.val Q.2.val)) :
    (sr2lkrgEL inst π bin row).length ≤
      numR * numJ * (lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ) :=
  sr2lkrg_EL_length_le inst π bin row _ (sr2lake8_grp_le φ bin row hkey)

/-- The same for the geometry frame, from the frame hypotheses. -/
theorem sr2lake8_EL_geo {lay : Sr2lakLay} {M : ℕ} (φ : Sr2lakDig lay) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (h : Sr2lakogHyp lay M φ numR π) :
    (sr2lkrgEL inst π
      (fun P => ((sr2lakfFrame (sr2lagEnt lay M φ) lay.t (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π).bin P).val)
      (fun P => ((sr2lakfFrame (sr2lagEnt lay M φ) lay.t (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π).row P).val)).length ≤
      numR * numJ * (lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ) := by
  refine sr2lake8_EL_le φ inst π _ _ fun P Q hb hr => ?_
  exact sr2lakok_geo_key M φ π h.loc h.y_lt h.cov h.rk P Q (Fin.ext hb) (Fin.ext hr)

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
# W16(a) affine kind RAM, wEdges: the two-table copy (`ModSr2LayAffineKindRamEdDoneD`)

Prefix `sr2lake8`. `sr2lake8_copy2`: if `μ` holds the edge table at `S` and the class table at `C`
(`Sr2lcEdgesAt μ S C`), and `μ'` holds copies of both at `D` and `D2`, then `Sr2lcEdgesAt μ' D D2`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lake8_copy2 {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} {etup : Sr2lcEdge numR numJ nP → ℕ}
    {cls : List (ℕ × List ℕ)} {μ μ' : ℕ → ℤ} {S C D D2 nb nE : ℕ}
    (h : Sr2lcEdgesAt μ S C nb inst π F etup cls) (hnE : μ S = (nE : ℤ))
    (hcp : ∀ i < 1 + 5 * nE, μ' (D + i) = μ (S + i))
    (hcl : ∀ i < 1 + (1 + nb) * cls.length, μ' (D2 + i) = μ (C + i)) :
    Sr2lcEdgesAt μ' D D2 nb inst π F etup cls := by
  obtain ⟨lst, hnd, hfs, h0, hq, hc0, hcτ⟩ := h
  have hlen : lst.length = nE := by rw [h0] at hnE; exact_mod_cast hnE
  refine ⟨lst, hnd, hfs, ?_, fun q hq' => ?_, ?_, fun τ hτ => ?_⟩
  · have := hcp 0 (by omega); simp only [Nat.add_zero] at this; rw [this, h0]
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hq q hq'
    have e : ∀ r < 5, μ' (D + 1 + 5 * q + r) = μ (S + 1 + 5 * q + r) := fun r hr => by
      have := hcp (1 + 5 * q + r) (by omega)
      simpa only [Nat.add_assoc] using this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := e 0 (by norm_num); simp only [Nat.add_zero] at this; rw [this, a1]
    · rw [e 1 (by norm_num), a2]
    · rw [e 2 (by norm_num), a3]
    · rw [e 3 (by norm_num), a4]
    · rw [e 4 (by norm_num), a5]
  · have := hcl 0 (by omega); simp only [Nat.add_zero] at this; rw [this, hc0]
  · obtain ⟨b1, b2, b3⟩ := hcτ τ hτ
    have hm : (1 + nb) * τ + (1 + nb) ≤ (1 + nb) * cls.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hτ
    refine ⟨?_, b2, fun r hr => ?_⟩
    · have := hcl (1 + (1 + nb) * τ) (by omega)
      simp only [← Nat.add_assoc] at this ⊢; rw [this, b1]
    · have := hcl (1 + (1 + nb) * τ + 1 + r) (by rw [b2] at hr; omega)
      simp only [← Nat.add_assoc] at this ⊢; rw [this, b3 r hr]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, wEdges: the top body (`ModSr2LayAffineKindRamEdDoneE`)

Prefix `sr2lake8`. Body of the affine wEdges package. Args (locals):
`0 N, 1 numR, 2 numI, 3 numJ, 4 2^w, 5..10 csr, 11 nP, 12 POOL, 13 SLOTS, 14 FR, 15 OUTC, 16 EDG,
17..16+m es, 17+m PB` (`PB = EDG + bnd`). With `b = 18 + m` the scratch locals are

```
b   PA := PB + np                       (wFrame output, above the original param block)
b+1 bndF := cF·S^dF                     (sr2lkrwPolyE, the frame package's bound)
b+2 PAR2 := PA + bndF                   (copy of the param block, as wFrame wants it at OUT + bnd)
b+3 junk;  b+4 ENDf := wFrame(.., FR, PA, es, PAR2)
LAY := PAR2 (b+2);  b+5 SC := LAY + cL·S^dL   (bound of the record length 28 + 18 nB)
layw(PB + 4, LAY, SC)                   (the original param block is below PA, so intact)
b+6 nB, b+7 dX, b+8 dZ, b+9 labS, b+10 labT   read from the record at LAY
b+11 PT := LAY + 28 + 18 nB;  b+12 RL := pts(numR, nP, numJ, POOL, FR, LAY, PT);  b+13 O' := rel(FR, LAY, RL)
b+14 BIN := M[PA+5];  b+15 ROW := M[PA+6]
b+16 17^dX, b+17 17^dZ (procedure `iP17`, scratch at O');  b+18 EB := numR·numJ·labS·labT·17^dX·17^dZ
b+19 CXP, b+20 CKP;  b+21 END := core(..., OUTC, O', EB)
b+22 nE := M[O'];  b+23 CLS0 := M[OUTC];  b+24 nC := M[CLS0];  b+25 CLS1 := EDG + 1 + 5 nE
copy(O', EDG, 1 + 5 nE);  copy(CLS0, CLS1, 1 + (1 + nTy) nC);  M[OUTC] := CLS1;  return CLS1 + 1 + (1+nTy) nC
```
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Procedure indices and constants of the body. -/
structure Sr2lake8Ix where
  m : ℕ
  np : ℕ
  nTy : ℕ
  cF : ℕ
  dF : ℕ
  cL : ℕ
  dL : ℕ
  iFr : ℕ
  iLay : ℕ
  iPts : ℕ
  iRel : ℕ
  iP17 : ℕ
  iCore : ℕ
  iCp : ℕ

/-- **The body.** -/
def sr2lake8Body (x : Sr2lake8Ix) : Stmt :=
  let b := 18 + x.m
  let PB := 17 + x.m
  .set b (v PB +' k x.np) ;;
  .set (b + 1) (sr2lkrwPolyE x.cF x.dF) ;;
  .set (b + 2) (v b +' v (b + 1)) ;;
  .call x.iCp [v PB, v (b + 2), k x.np] (b + 3) ;;
  .call x.iFr ([v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14, v b] ++
    (List.range x.m).map (fun i => v (17 + i)) ++ [v (b + 2)]) (b + 4) ;;
  .set (b + 5) (v (b + 2) +' sr2lkrwPolyE x.cL x.dL) ;;
  .call x.iLay [v PB +' k 4, v (b + 2), v (b + 5)] (b + 3) ;;
  .set (b + 6) (M (v (b + 2))) ;; .set (b + 7) (M (v (b + 2) +' k 1)) ;;
  .set (b + 8) (M (v (b + 2) +' k 2)) ;; .set (b + 9) (M (v (b + 2) +' k 18)) ;;
  .set (b + 10) (M (v (b + 2) +' k 19)) ;;
  .set (b + 11) (v (b + 2) +' k 28 +' k 18 *' v (b + 6)) ;;
  .call x.iPts [v 1, v 11, v 3, v 12, v 14, v (b + 2), v (b + 11)] (b + 12) ;;
  .call x.iRel [v 14, v (b + 2), v (b + 12)] (b + 13) ;;
  .set (b + 14) (M (v b +' k 5)) ;; .set (b + 15) (M (v b +' k 6)) ;;
  .call x.iP17 [v (b + 7), v (b + 13)] (b + 16) ;;
  .call x.iP17 [v (b + 8), v (b + 13)] (b + 17) ;;
  .set (b + 18) (v 1 *' v 3 *' v (b + 9) *' v (b + 10) *' v (b + 16) *' v (b + 17)) ;;
  .set (b + 19) (v (b + 11) +' k 3 +' k 2 *' (v 1 *' v 11) +' v 1 *' v 3 +'
    k 2 *' (v 1 *' v 11 *' v (b + 6))) ;;
  .set (b + 20) (v (b + 19) +' v 1 *' v 11 *' v (b + 7)) ;;
  .call x.iCore [v 1, v 3, v 11, v (b + 14), v (b + 15), v 9, v 12, v (b + 2), k x.nTy,
    v (b + 19), v (b + 20), v (b + 12), v 15, v (b + 13), v (b + 18)] (b + 21) ;;
  .set (b + 22) (M (v (b + 13))) ;; .set (b + 23) (M (v 15)) ;; .set (b + 24) (M (v (b + 23))) ;;
  .set (b + 25) (v 16 +' k 1 +' k 5 *' v (b + 22)) ;;
  .call x.iCp [v (b + 13), v 16, k 1 +' k 5 *' v (b + 22)] (b + 3) ;;
  .call x.iCp [v (b + 23), v (b + 25), k 1 +' (k 1 +' k x.nTy) *' v (b + 24)] (b + 3) ;;
  .store (v 15) (v (b + 25)) ;;
  .set 0 (v (b + 25) +' k 1 +' (k 1 +' k x.nTy) *' v (b + 24))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine wEdges: the degenerate output (`ModSr2LayAffineKindRamEdDoneG6`)

Prefix `sr2lake8`. With `numR = 0` or `numJ = 0` there are no edges and the family has no tuples
(`sr2lakDegFam`: `tups = []`, `etup = 0`). `sr2lake8_deg_post`: two zero words at `EDG` and `CLS`
(inside `[EDG, END)`) store the empty edge table and the empty class table.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lake8_deg_edges {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (hdeg : numR = 0 ∨ numJ = 0) :
    sr2lcEdges inst π F = ∅ := by
  unfold sr2lcEdges
  rw [Finset.filter_eq_empty_iff]
  intro x _
  rcases hdeg with h | h
  · have := x.1.2; omega
  · have := x.2.1.2; omega

theorem sr2lake8_deg_post {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (hdeg : numR = 0 ∨ numJ = 0)
    (μ : ℕ → ℤ) {EDG CLS nb END : ℕ} (h0 : μ EDG = 0) (h1 : μ CLS = 0)
    (hE : EDG < END) (hC : CLS < END) (hED : EDG ≤ CLS) :
    Sr2lcEdgesLoc μ EDG CLS nb END inst π F (fun _ => 0) [] := by
  intro μ'' hag
  refine ⟨[], List.nodup_nil, ?_, ?_, fun q hq => absurd hq (by simp), ?_, fun τ hτ => absurd hτ (by simp)⟩
  · simp [sr2lake8_deg_edges inst π F hdeg]
  · simp [hag EDG le_rfl hE, h0]
  · simp [hag CLS hED hC, h1]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section



/-!
# W16(a) affine wEdges: explicit-form core (`ModSr2LayAffineKindRamEdDoneG1`)

Prefix `sr2lake8k`. `sr2lake8k_core`: the proof of `sr2lake6_core` (ModSr2LayAffineKindRamEdCoreW),
restated with the explicit code `sr2lake6CoreCode`, time `sr2lake6T`, bound `sr2lake6Sr`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The explicit need of the core. -/
def sr2lake8kNeed (lay : Sr2lakLay) (numR nP EB : ℕ) : Need :=
  ⟨sr2lake6Sr lay numR nP EB + sr2lake6Xs lay numR nP EB,
    sr2lake6Sr lay numR nP EB + sr2lake6Xs lay numR nP EB, 10⟩

/-- **The core in explicit form.** -/
theorem sr2lake8k_core {codeE : ℕ → ℕ → List Stmt} {CEt : ℕ} (hEt : Sr2lkrgEtSpec codeE CEt)
    {codeW : ℕ → List Stmt} {CW : ℕ} (hW : Sr2lkrgSpecE codeW CW) :
    Sr2lake6CoreSpecE (sr2lake6CoreCode codeE codeW)
      (fun lay numR _ nP EB => sr2lake8kNeed lay numR nP EB)
      (fun lay numR numJ nP EB => sr2lake6T CW CEt lay numR numJ nP EB)
      (fun lay numR _ nP EB => sr2lake6Sr lay numR nP EB) := by
  intro P b hcode lim dp numR numI numJ w nP inst π F lay φ v₀ j₀ μ BIN ROW LOFF POOL LAY CXP CKP
    REL OUTC O EB hbin hrow hL hpool hEB hSeg hcx hck hRel hBIN hROW hLOFF hPOOL hLAYO hCXO hCKO
    hRELO hOU hOk
  obtain ⟨hOw, hOc, hOs, hOd⟩ := hOk
  simp only [sr2lake8kNeed] at hOw hOc hOd
  have hsp : O + sr2lake6Sr lay numR nP EB ≤ lim.space := by omega
  have hXz : ((O + sr2lake6Sr lay numR nP EB : ℕ) : ℤ) + sr2lake6Xs lay numR nP EB ≤ lim.word := by
    have : ((O + (sr2lake6Sr lay numR nP EB + sr2lake6Xs lay numR nP EB) : ℕ) : ℤ) ≤
        lim.space := by exact_mod_cast hOc
    push_cast at this ⊢; linarith
  have hS' : Std { lim with space := O + sr2lake6Sr lay numR nP EB } := by
    have h1 : ((100 : ℕ) : ℤ) ≤ sr2lake6Xs lay numR nP EB := by
      exact_mod_cast sr2lake6_b_100 lay numR nP EB
    have h2 : (0 : ℤ) ≤ ((O + sr2lake6Sr lay numR nP EB : ℕ) : ℤ) := Nat.cast_nonneg _
    have h3 : (0 : ℤ) ≤ sr2lake6Xs lay numR nP EB := Nat.cast_nonneg _
    exact ⟨by show ((O + sr2lake6Sr lay numR nP EB : ℕ) : ℤ) ≤ lim.word; linarith,
      by push_cast at h1; linarith⟩
  have hch := sr2lake6_chain (lim := { lim with space := O + sr2lake6Sr lay numR nP EB })
    hEt hW (sr2lake6_code_E hcode) (sr2lake6_code_W hcode) (sr2lake6_code_fix hcode) inst π F lay
    φ v₀ j₀ hbin hrow hL hpool hEB hSeg hcx hck hRel hBIN hROW hLOFF hPOOL hLAYO hCXO hCKO hRELO
    hOU hS' le_rfl hXz (by show dp + 6 < lim.depth; omega)
    (Q := Sr2lake6PostQ inst π F lay φ v₀ j₀ μ OUTC O (sr2lake6Sr lay numR nP EB))
    (sr2lake6_hq inst π F lay φ v₀ j₀ μ OUTC O EB hEB)
  obtain ⟨σ', c, he, hc, hq⟩ := hch
  have hT := sr2lake6_T_le (CW := CW) (CEt := CEt) φ (numJ := numJ) (nP := nP) (numR := numR) hEB
  obtain ⟨body, hb, σ'', c', he', hc', hq', -⟩ := APSPResearch.Frontier.Meets.space_frame (S := O + sr2lake6Sr lay numR nP EB)
    (lim := lim) (P := P) (p := b) (d := dp) (vals := sr2lake6CoreArgs numR numJ nP BIN ROW LOFF POOL LAY lay.nTy CXP CKP REL OUTC O EB)
    (μ := μ) (T := sr2lake6T CW CEt lay numR numJ nP EB) (R := fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ O < CLS ∧
        O + 1 + 5 * (sr2lcEdges inst π F).card ≤ CLS ∧ CLS ≤ END ∧
        END ≤ O + sr2lake6Sr lay numR nP EB ∧
        Sr2lcEdgesLoc μ' O CLS lay.nTy END inst π F (sr2lagLab φ π v₀ j₀).etup
          (sr2lake4Cls φ) ∧ ∀ a < O, a ≠ OUTC → μ' a = μ a) hsp
    ⟨_, sr2lake6_code_body hcode, σ', c, he, le_trans hc hT, hq⟩
  exact ⟨body, hb, σ'', c', he', hc', hq'⟩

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
# W16(a) affine kind RAM, wEdges: edge-count cost check F1(d) (`ModSr2LayAffineKindRamEdCostC2`)

Prefix `sr2lakecc`. `numR * numJ * KEY ≤ sr2lcPow Ckey 0 N (F − d + kη η)` where
`KEY = labS labT 17^dX 17^dZ` (so with `sr2lakecc_EL_le`, `|EL| ≤ sr2lcPow Ckey 0 N (F − d + kη η)`).
-/

namespace APSPResearch.Modular.SharedRows

section K

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **F1(d), cost.** -/
theorem sr2lakecc_cost (hset : Sr2StepSetup S L) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {numR numJ : ℕ}
    (hR : numR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η))
    (hJ : numJ ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      (S.st (es.map (srExchRate N))).G + η)) :
    ((numR * numJ * ((sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT *
        17 ^ (sr2lakLay L n η N es).dX * 17 ^ (sr2lakLay L n η N es).dZ) : ℕ) : ℝ) ≤
      sr2lcPow (4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))) 0 N
        (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          sr2lakKη L n * η) := by
  set xs := es.map (srExchRate N) with hxs
  set lay := sr2lakLay L n η N es with hlay
  have hKey := sr2lakec_key hk hL n hbig hη hηm hN hdom
  obtain ⟨parent, t, ht0, hinv⟩ := hset xs hdom
  have hσ := sr2LSlack_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hδ := sr2laksg_del_pos hk hL
  have hq0 : 0 ≤ η / sr2lnksDel L := by positivity
  have hKη := sr2lakrk_Kη hk hL n hη.le
  have hsA : 0 ≤ (∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hq0
  have h1 := hinv.dk; have h2 := hinv.w_lt; have h3 := hinv.A_gt; have h8 := hinv.G_nonneg
  have hσ1 : sr2LSlack ≤ 1 / 1000 := by sr2_slack
  have hG := hinv.G_nonneg
  have hr1 : (numR : ℝ) ≤ (N : ℝ) ^ (((S.st xs).R + η : ℚ) : ℝ) :=
    (Nat.cast_le.2 hR).trans (srExpSizeExact_le_rpow hN (by linarith [hinv.RXG, hinv.X_le, hinv.G_lt, hinv.w_lt, hinv.G_nonneg]))
  have hr2 : (numJ : ℝ) ≤ (N : ℝ) ^ (((S.st xs).B - (S.st xs).G + η : ℚ) : ℝ) :=
    (Nat.cast_le.2 hJ).trans (srExpSizeExact_le_rpow hN (by linarith [hinv.G_lt, hinv.B_gt, hinv.w_lt]))
  set Ck : ℝ := 4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ)) with hCk
  have hCk0 : 0 ≤ Ck := by positivity
  set K : ℕ := lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ with hK
  have hKey' : (K : ℝ) ≤ Ck * (N : ℝ) ^ ((L.k xs + η / sr2lnksDel L : ℚ) : ℝ) := by
    have := hKey
    unfold sr2lcPow at this
    simpa using this
  have hn1 : (0 : ℝ) ≤ numR := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ numJ := Nat.cast_nonneg _
  have hprod : ((numR * numJ * K : ℕ) : ℝ) ≤
      ((N : ℝ) ^ (((S.st xs).R + η : ℚ) : ℝ) * (N : ℝ) ^ (((S.st xs).B - (S.st xs).G + η : ℚ) : ℝ)) *
        (Ck * (N : ℝ) ^ ((L.k xs + η / sr2lnksDel L : ℚ) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul (mul_le_mul hr1 hr2 hn2 (by positivity)) hKey' (Nat.cast_nonneg _)
      (by positivity)
  refine hprod.trans ?_
  have e : ((N : ℝ) ^ (((S.st xs).R + η : ℚ) : ℝ) *
      (N : ℝ) ^ (((S.st xs).B - (S.st xs).G + η : ℚ) : ℝ)) *
        (Ck * (N : ℝ) ^ ((L.k xs + η / sr2lnksDel L : ℚ) : ℝ)) =
      Ck * (N : ℝ) ^ ((((S.st xs).R + η) + ((S.st xs).B - (S.st xs).G + η) +
        (L.k xs + η / sr2lnksDel L) : ℚ) : ℝ) := by
    rw [show (((((S.st xs).R + η) + ((S.st xs).B - (S.st xs).G + η) +
        (L.k xs + η / sr2lnksDel L) : ℚ)) : ℝ) = (((S.st xs).R + η : ℚ) : ℝ) +
          (((S.st xs).B - (S.st xs).G + η : ℚ) : ℝ) + ((L.k xs + η / sr2lnksDel L : ℚ) : ℝ) by
      push_cast; ring]
    rw [Real.rpow_add hN0, Real.rpow_add hN0]
    ring
  rw [e]
  have := sr2lcPow_mono hCk0 0 hN (r := (((S.st xs).R + η) + ((S.st xs).B - (S.st xs).G + η) +
        (L.k xs + η / sr2lnksDel L)))
    (r' := sr2fsF (S.st xs) - S.d xs + sr2lakKη L n * η) ?_
  · unfold sr2lcPow at this ⊢
    simp only [pow_zero, mul_one] at this ⊢
    exact this
  unfold sr2fsF
  rw [show (16 + ∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) =
    16 * (η / sr2lnksDel L) + (∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) by ring] at hKη
  nlinarith [hinv.dk, hinv.w_lt, hinv.A_gt, hinv.G_nonneg, hq0, hη, hsA, hKη, hinv.B_gt]

end K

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
# W16(a) affine wEdges: the count parameter within the budget (`ModSr2LayAffineKindRamEdDoneG2`)

Prefix `sr2lake8`. At the caps `XR = srExpSizeExact N (R + η)`, `XJ`, `XP` (the bounds that
`Sr2lcPre.size` and `Sr2PoolIn` give for `numR`, `numJ`, `nP`), the count parameter
`sr2lake7Cnt lay XR XJ XP (XR XJ Key) + 1` is at most `sr2lcPow C 1 N (F − d + kη η)`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lake8_pow_add (a b : ℝ) (K N : ℕ) (r : ℚ) :
    sr2lcPow (a + b) K N r = sr2lcPow a K N r + sr2lcPow b K N r := by
  unfold sr2lcPow; ring

theorem sr2lake8_pow01 {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hN : 1 ≤ N) (r : ℚ) :
    sr2lcPow C 0 N r ≤ sr2lcPow C 1 N r := by
  unfold sr2lcPow
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl := Real.log_nonneg hN1
  have h0 : (0 : ℝ) ≤ C * (N : ℝ) ^ ((r : ℚ) : ℝ) := by positivity
  simp only [pow_zero, pow_one, mul_one]
  nlinarith [mul_nonneg h0 hl]

/-- The key product of a layout. -/
def sr2lake8Key (lay : Sr2lakLay) : ℕ := lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ

/-- The cap on `numR`. -/
def sr2lake8XR (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η)

/-- The cap on `numJ`. -/
def sr2lake8XJ (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  srExpSizeExact N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η)

/-- The cap on `nP`. -/
def sr2lake8XP (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  srExpSizeExact N ((S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) + η)

/-- The edge-count cap. -/
noncomputable def sr2lake8EBc (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lake8XR S η N es * sr2lake8XJ S η N es * sr2lake8Key (sr2lakLay L n η N es)

section Cnt

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
theorem sr2lake8_cnt_pow (hset : Sr2StepSetup S L) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hbw : 1 ≤ sr2lakBw L n) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) :
    ∃ (N0 : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ), 1 ≤ N → N0 ≤ N →
      S.dom (es.map (srExchRate N)) →
      ((sr2lake7Cnt (sr2lakLay L n η N es) (sr2lake8XR S η N es) (sr2lake8XJ S η N es)
          (sr2lake8XP S η N es) (sr2lake8EBc S L n η N es) + 1 : ℕ) : ℝ) ≤
        sr2lcPow C 1 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          sr2lakKη L n * η) := by
  obtain ⟨N0, B, hN0, hW⟩ := sr2lakec_widths hk hL n hbw hη hηm
  refine ⟨N0, 4 + 4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ)) +
    8 * B + sr2lakecC L n + (3 + L.nb) * sr2lakecC L n, ?_, ?_⟩
  · have := sr2lakecC_nonneg L n
    have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    positivity
  intro N es hN hN0' hdom
  unfold sr2lake8EBc sr2lake8Key
  have hc := sr2lakec_counts hk hL hset hη hηm hN hdom (numR := sr2lake8XR S η N es)
    (numJ := sr2lake8XJ S η N es) (nP := sr2lake8XP S η N es) le_rfl le_rfl le_rfl
  have hE := sr2lakecc_cost hk hL n hset hbig hη hηm hN hdom (numR := sr2lake8XR S η N es)
    (numJ := sr2lake8XJ S η N es) le_rfl le_rfl
  have hNT := sr2lakec_ntbwt hk hL n hset hbig hη hηm hN hdom (numR := sr2lake8XR S η N es) le_rfl
  have hCl := sr2lakec_clnb_le (L := L) n η N es
  have hWd := hW N es hN0' hdom
  have hlog := sr2lakec_log_le hN
  generalize sr2lakLay L n η N es = lay at hE hNT hCl hWd ⊢
  generalize sr2lake8XR S η N es = XR at *
  generalize sr2lake8XJ S η N es = XJ at *
  generalize sr2lake8XP S η N es = XP at *
  generalize sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) = F' at *
  have hF0 : (0 : ℚ) ≤ sr2lakKη L n * η := by positivity
  have hFr : F' ≤ F' + sr2lakKη L n * η := by linarith
  set r : ℚ := F' + sr2lakKη L n * η with hr
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hXR : (XR : ℝ) ≤ sr2lcPow 4 0 N F' := by
    refine le_trans ?_ hc
    exact_mod_cast (by omega : XR ≤ XR * XP + XR * XJ + XP + XR)
  have hWT : (sr2lake4WT lay : ℝ) ≤ B * (2 * (Real.log N + 1)) := by
    have h1 : sr2lake4WT lay ≤ B * (Nat.log2 N + 1) := by unfold sr2lake4WT; omega
    have h2 : (sr2lake4WT lay : ℝ) ≤ B * ((Nat.log2 N : ℝ) + 1) := by exact_mod_cast h1
    exact h2.trans (mul_le_mul_of_nonneg_left hlog hB0)
  have hRW : (XR : ℝ) * sr2lake4WT lay ≤ sr2lcPow (8 * B) 1 N F' := by
    have h1 : (XR : ℝ) * sr2lake4WT lay ≤ sr2lcPow 4 0 N F' * (B * (2 * (Real.log N + 1))) :=
      mul_le_mul hXR hWT (Nat.cast_nonneg _) (by unfold sr2lcPow; positivity)
    refine h1.trans (le_of_eq ?_)
    unfold sr2lcPow; ring
  have hNTb : (sr2lagNTb lay : ℝ) ≤ sr2lcPow (sr2lakecC L n) 0 N r := by
    refine le_trans ?_ hNT
    exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity)
  have hCl' : ((sr2lake6ClNB lay + 1 : ℕ) : ℝ) ≤ (3 + L.nb) * sr2lcPow (sr2lakecC L n) 0 N r := by
    have : ((sr2lake6ClNB lay + 1 : ℕ) : ℝ) ≤ (3 + L.nb) * ((sr2lagNTb lay * 2 ^ sr2lake4WT lay : ℕ) : ℝ) := by
      exact_mod_cast hCl
    exact this.trans (mul_le_mul_of_nonneg_left hNT (by positivity))
  have hCnn := sr2lakecC_nonneg L n
  have h1 : sr2lcPow 4 0 N F' ≤ sr2lcPow 4 1 N r :=
    (sr2lcPow_mono (by norm_num) 0 hN hFr).trans (sr2lake8_pow01 (by norm_num) hN r)
  have h2 := sr2lake8_pow01 (C := 4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))) (by positivity) hN r
  have h3 : sr2lcPow (8 * B) 1 N F' ≤ sr2lcPow (8 * B) 1 N r := sr2lcPow_mono (by positivity) 1 hN hFr
  have h4 := sr2lake8_pow01 hCnn hN r
  have h5 : (3 + L.nb) * sr2lcPow (sr2lakecC L n) 0 N r ≤ sr2lcPow ((3 + L.nb) * sr2lakecC L n) 1 N r := by
    have : (3 + L.nb) * sr2lcPow (sr2lakecC L n) 0 N r = sr2lcPow ((3 + L.nb) * sr2lakecC L n) 0 N r := by
      unfold sr2lcPow; ring
    rw [this]; exact sr2lake8_pow01 (by positivity) hN r
  have hsum : sr2lcPow (4 + 4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ)) +
      8 * B + sr2lakecC L n + (3 + L.nb) * sr2lakecC L n) 1 N r =
      sr2lcPow 4 1 N r + sr2lcPow (4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))) 1 N r +
      sr2lcPow (8 * B) 1 N r + sr2lcPow (sr2lakecC L n) 1 N r +
      sr2lcPow ((3 + L.nb) * sr2lakecC L n) 1 N r := by
    unfold sr2lcPow; ring
  rw [hsum]
  unfold sr2lake7Cnt
  push_cast at hc hE hCl' h2 ⊢
  linarith

end Cnt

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
# W16(a) affine wEdges: the core time at the caps (`ModSr2LayAffineKindRamEdDoneG3`)

Prefix `sr2lake8`. `sr2lake8Tc`: a function of `(N, es)` only (caps `XR XJ XP` of the sizes)
that bounds the core time `sr2lake6T` at every actual size within the caps
(`sr2lake8_T_cap`), and is within `sr2lcPow C 3 N (F - d + kη η)` (`sr2lake8_Tc_pow`).
-/

namespace APSPResearch.Modular.SharedRows

/-- **The core time at the caps** (explicit, independent of the actual sizes). -/
noncomputable def sr2lake8Tc (CW CEt : ℕ) (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ)
    (N : ℕ) (es : List ℕ) : ℕ :=
  (CW + 10000 * CEt + 200000) *
    (sr2lake7Cnt (sr2lakLay L n η N es) (sr2lake8XR S η N es) (sr2lake8XJ S η N es)
      (sr2lake8XP S η N es) (sr2lake8EBc S L n η N es) + 1) *
    sr2lake7Q (sr2lakLay L n η N es) (sr2lakeccB L n * (Nat.log2 N + 1)) ^ 2

theorem sr2lake8_T_cap (CW CEt : ℕ) (lay : Sr2lakLay) {numR numJ nP EB XR XJ XP XE Λ : ℕ}
    (hR : numR ≤ XR) (hJ : numJ ≤ XJ) (hP : nP ≤ XP) (hE : EB ≤ XE)
    (hP' : Nat.log2 (sr2lake6PX lay numR nP + 1) ≤ Λ) (hN : Nat.log2 (sr2lagNTb lay) ≤ Λ)
    (hL : sr2lake7L lay ≤ Λ) (hE' : Nat.log 2 (numR * nP) ≤ Λ) :
    sr2lake6T CW CEt lay numR numJ nP EB ≤
      (CW + 10000 * CEt + 200000) * (sr2lake7Cnt lay XR XJ XP XE + 1) * sr2lake7Q lay Λ ^ 2 := by
  refine (sr2lake7_T_le CW CEt lay numR numJ nP EB Λ hP' hN hL hE').trans ?_
  have hc : sr2lake7Cnt lay numR numJ nP EB ≤ sr2lake7Cnt lay XR XJ XP XE := by
    unfold sr2lake7Cnt; gcongr
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hc))

section Pow

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
theorem sr2lake8_Tc_pow (CW CEt : ℕ) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (hbw : 1 ≤ sr2lakBw L n) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) :
    ∃ (N0 : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ), 1 ≤ N → N0 ≤ N →
      S.dom (es.map (srExchRate N)) →
      ((sr2lake8Tc CW CEt S L n η N es : ℕ) : ℝ) ≤
        sr2lcPow C 3 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          sr2lakKη L n * η) := by
  obtain ⟨N1, C1, hC1, h1⟩ := sr2lake8_cnt_pow hk hL n hset hbig hbw hη hηm
  obtain ⟨N2, B, hN2, hW⟩ := sr2lakec_widths hk hL n hbw hη hηm
  refine ⟨max N1 N2, (CW + 10000 * CEt + 200000 : ℕ) * C1 *
    (2 * ((sr2lakeccB L n : ℝ) + B + 1)) ^ 2, by positivity, ?_⟩
  intro N es hN hN0 hdom
  have hCnt := h1 N es hN (le_trans (le_max_left _ _) hN0) hdom
  have hWd := hW N es (le_trans (le_max_right _ _) hN0) hdom
  have hlog := sr2lakec_log_le hN
  have hQn : sr2lake7Q (sr2lakLay L n η N es) (sr2lakeccB L n * (Nat.log2 N + 1)) ≤
      (sr2lakeccB L n + B + 1) * (Nat.log2 N + 1) := by
    unfold sr2lake7Q sr2lake4WT
    have : 1 ≤ Nat.log2 N + 1 := by omega
    nlinarith
  have hQ : (sr2lake7Q (sr2lakLay L n η N es) (sr2lakeccB L n * (Nat.log2 N + 1)) : ℝ) ≤
      (2 * ((sr2lakeccB L n : ℝ) + B + 1)) * (Real.log N + 1) ^ 1 := by
    have h2 : (sr2lake7Q (sr2lakLay L n η N es) (sr2lakeccB L n * (Nat.log2 N + 1)) : ℝ) ≤
        ((sr2lakeccB L n : ℝ) + B + 1) * ((Nat.log2 N : ℝ) + 1) := by exact_mod_cast hQn
    have hB : (0 : ℝ) ≤ (sr2lakeccB L n : ℝ) + B + 1 := by positivity
    calc _ ≤ _ := h2
      _ ≤ ((sr2lakeccB L n : ℝ) + B + 1) * (2 * (Real.log N + 1)) :=
          mul_le_mul_of_nonneg_left hlog hB
      _ = _ := by ring
  have := sr2lake7_pow_comb (Kc := CW + 10000 * CEt + 200000) hCnt hQ hN
  unfold sr2lake8Tc
  convert this using 2

end Pow

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine wEdges: the core time at the actual sizes (`ModSr2LayAffineKindRamEdDoneG5`)

Prefix `sr2lake8`. `sr2lake8_core_le`: for sizes within the caps (`Sr2lcPre.size`, `Sr2PoolIn`)
and an edge bound within `sr2lake8EBc`, the core time `sr2lake6T` is at most `sr2lake8Tc`
(a function of `(N, es)` only).
-/

namespace APSPResearch.Modular.SharedRows

section Le

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
theorem sr2lake8_core_le (CW CEt : ℕ) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {numR numJ nP EB : ℕ}
    (hR : numR ≤ sr2lake8XR S η N es) (hJ : numJ ≤ sr2lake8XJ S η N es)
    (hP : nP ≤ sr2lake8XP S η N es) (hE : EB ≤ sr2lake8EBc S L n η N es) :
    sr2lake6T CW CEt (sr2lakLay L n η N es) numR numJ nP EB ≤ sr2lake8Tc CW CEt S L n η N es := by
  obtain ⟨h1, h2, h3, h4⟩ := sr2lakecc_lambda hk hL n hset hF hbw hbig hη hηm hN hdom hR hJ hP
  exact sr2lake8_T_cap CW CEt _ hR hJ hP hE h1 h2 h3 h4

end Le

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
# W16(a) affine wEdges: the output bound `c0, d0` (`ModSr2LayAffineKindRamEdDoneG4`)

Prefix `sr2lake8`. `sr2lake8_bnd`: there are `N0, c0, d0` with
`1 + 5 EBc + 1 + (1 + nb) ClNB ≤ sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)` for `N0 ≤ N`,
`c0 ≤ c`, `d0 ≤ d`. Here `EBc` is the edge-count cap (`sr2lake8EBc`), `ClNB` the class table cap.
-/

namespace APSPResearch.Modular.SharedRows

section Bnd

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
theorem sr2lake8_EBc_le (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)
    {N : ℕ} (hN : 1 ≤ N) {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    sr2lake8EBc S L n η N es ≤
      ⌈4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))⌉₊ *
        N ^ (3 + sr2lakKη L n) := by
  have h := sr2lakecc_cost hk hL n hset hbig hη hηm hN hdom (numR := sr2lake8XR S η N es)
    (numJ := sr2lake8XJ S η N es) le_rfl le_rfl
  refine sr2lakecc_nat_pow (Nat.le_ceil _) (by positivity) hN ?_ h
  obtain ⟨parent, t, -, hinv⟩ := hset _ hdom
  have h3 := hF _ hdom
  have hd := hinv.d_pos
  have hσ := sr2LSlack_pos
  have hη1 := sr2lakec_emax_le hk hL
  have hσ1 : sr2LSlack ≤ 1 / 1000 := by sr2_slack
  have hK : (0 : ℚ) ≤ sr2lakKη L n := Nat.cast_nonneg _
  push_cast
  nlinarith

include hk hL in
theorem sr2lake8_bnd (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) :
    ∃ N0 c0 d0 : ℕ, ∀ (N : ℕ) (es : List ℕ), 1 ≤ N → N0 ≤ N → S.dom (es.map (srExchRate N)) →
      ∀ (c d numR numI numJ w : ℕ), c0 ≤ c → d0 ≤ d →
        1 + 5 * sr2lake8EBc S L n η N es + 1 +
          (1 + L.nb) * sr2lake6ClNB (sr2lakLay L n η N es) ≤
          sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := by
  refine ⟨1, 2 + 5 * ⌈4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))⌉₊ +
    (1 + L.nb) * ((3 + L.nb) * ⌈sr2lakecC L n⌉₊), 3 + sr2lakKη L n, ?_⟩
  intro N es hN _ hdom c d numR numI numJ w hc hd
  have hE := sr2lake8_EBc_le hk hL n hset hF hbig hη hηm hN hdom
  have hT := sr2lakecc_T_le hk hL n hset hF hbig hη hηm hN hdom (numR := sr2lake8XR S η N es) le_rfl
  have hCl := sr2lakec_clnb_le (L := L) n η N es
  generalize sr2lake8EBc S L n η N es = EB at *
  generalize sr2lake6ClNB (sr2lakLay L n η N es) = CB at *
  generalize sr2lagNTb (sr2lakLay L n η N es) * 2 ^ sr2lake4WT (sr2lakLay L n η N es) = T at *
  generalize ⌈4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))⌉₊ = a at *
  generalize ⌈sr2lakecC L n⌉₊ = b at *
  have hP : N ^ (3 + sr2lakKη L n) ≤ sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ d := by
    refine (Nat.pow_le_pow_right hN hd).trans (Nat.pow_le_pow_left ?_ _)
    have h2w := Nat.two_pow_pos w
    simp [sr2lkrwSum, sr2lkrwPs]; omega
  set P := N ^ (3 + sr2lakKη L n)
  set Sd := sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ d
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ hN
  unfold sr2lkrwBnd
  have h1 : (2 + 5 * a + (1 + L.nb) * ((3 + L.nb) * b)) * P ≤ c * Sd :=
    Nat.mul_le_mul hc hP
  have e1 : CB ≤ (3 + L.nb) * (b * P) := by
    have := Nat.mul_le_mul_left (3 + L.nb) hT
    omega
  have e2 : (1 + L.nb) * CB ≤ (1 + L.nb) * ((3 + L.nb) * (b * P)) := Nat.mul_le_mul_left _ e1
  have e3 : 5 * EB ≤ 5 * (a * P) := Nat.mul_le_mul_left _ hE
  calc 1 + 5 * EB + 1 + (1 + L.nb) * CB ≤ 2 * P + 5 * (a * P) + (1 + L.nb) * ((3 + L.nb) * (b * P)) := by
        omega
    _ = (2 + 5 * a + (1 + L.nb) * ((3 + L.nb) * b)) * P := by ring
    _ ≤ c * Sd := h1

end Bnd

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
# W16(a) affine wEdges: the layout scalars are polynomial in `N` (`ModSr2LayAffineKindRamEdDoneG8`)

Prefix `sr2lake8`. `sr2lake8_base`: there is `A` (depending on `L`, `n` only) with
`Sr2lake8Base lay numR numJ nP EB (A * N^E)`, `E = sr2lakeccE L n`: every scalar of the layout
that the end addresses and needs of the wEdges body are built from is at most `A N^E`, for sizes
within the caps and an edge bound within `sr2lake8EBc`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The scalars of the layout and the sizes, all bounded by `B`. -/
def Sr2lake8Base (lay : Sr2lakLay) (numR numJ nP EB B : ℕ) : Prop :=
  sr2lagNTb lay ≤ B ∧ sr2lake4WT lay ≤ B ∧ 2 ^ sr2lake4WT lay ≤ B ∧ lay.labS ≤ B ∧ lay.labT ≤ B ∧
  17 ^ lay.dX ≤ B ∧ 17 ^ lay.dZ ≤ B ∧ lay.dX ≤ B ∧ lay.dZ ≤ B ∧ lay.nB ≤ B ∧
  lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT ≤ B ∧ numR ≤ B ∧ nP ≤ B ∧
  numR * nP ≤ B ∧ numR * numJ ≤ B ∧ numR * sr2lake4WT lay ≤ B ∧ sr2lake6ClNB lay ≤ B ∧ EB ≤ B

section Base

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

/-- The constant. -/
noncomputable def sr2lake8A (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  4 + 4 * ⌈sr2lakecC L n⌉₊ + (L.nb + 2) * (sr2lakeccCU L n + 1) + (3 + L.nb) * ⌈sr2lakecC L n⌉₊ +
    ⌈4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))⌉₊

theorem sr2lake8A_facts (L : Sr2LaySpec) (n : ℕ) :
    ⌈sr2lakecC L n⌉₊ ≤ sr2lake8A L n ∧ 4 ≤ sr2lake8A L n ∧ L.nb + 2 ≤ sr2lake8A L n ∧
    sr2lakeccCU L n * (L.nb + 2) ≤ sr2lake8A L n ∧ 4 * ⌈sr2lakecC L n⌉₊ ≤ sr2lake8A L n ∧
    (3 + L.nb) * ⌈sr2lakecC L n⌉₊ ≤ sr2lake8A L n ∧
    ⌈4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))⌉₊ ≤
      sr2lake8A L n := by
  unfold sr2lake8A
  generalize ⌈sr2lakecC L n⌉₊ = a
  generalize sr2lakeccCU L n = c
  generalize ⌈4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))⌉₊ = e
  generalize L.nb = b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (c * b), Nat.zero_le (b * a), Nat.zero_le (c * 2), Nat.zero_le a]

include hk hL in
theorem sr2lake8_base (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hbw : 1 ≤ sr2lakBw L n)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)
    {N : ℕ} (hN : 1 ≤ N) {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    {numR numJ nP EB : ℕ} (hR : numR ≤ sr2lake8XR S η N es) (hJ : numJ ≤ sr2lake8XJ S η N es)
    (hP : nP ≤ sr2lake8XP S η N es) (hE : EB ≤ sr2lake8EBc S L n η N es) :
    Sr2lake8Base (sr2lakLay L n η N es) numR numJ nP EB (sr2lake8A L n * N ^ sr2lakeccE L n) := by
  have hT := sr2lakecc_T_le hk hL n hset hF hbig hη hηm hN hdom hR
  have hcnt := sr2lakec_counts hk hL hset hη hηm hN hdom hR hJ hP
  have hEB := le_trans hE (sr2lake8_EBc_le hk hL n hset hF hbig hη hηm hN hdom)
  have hc : numR * nP + numR * numJ + nP + numR ≤ 4 * N ^ 3 := by
    refine sr2lakecc_nat_pow (by norm_num) (by norm_num) hN ?_ hcnt
    obtain ⟨parent, t, -, hinv⟩ := hset _ hdom
    have h3 := hF _ hdom
    have hd := hinv.d_pos
    have hσ := sr2LSlack_pos
    push_cast
    linarith
  have hnB := sr2lakzw_nB_log hk hL n η N es hbw hη hηm hdom
  have hU := sr2lakecc_U_le L n η N es
  have hCl := sr2lakec_clnb_le (L := L) n η N es
  have hlN : Nat.log2 N + 1 ≤ N := by
    rcases sr2lakecc_log_le_self N with h | h <;> omega
  generalize sr2lakLay L n η N es = lay at *
  generalize sr2lake8EBc S L n η N es = EBc at *
  set aT := ⌈sr2lakecC L n⌉₊ with haT
  set aE := ⌈4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))⌉₊ with haE
  set T := sr2lagNTb lay * 2 ^ sr2lake4WT lay with hTdef
  have hNTpos : 1 ≤ sr2lagNTb lay := by
    unfold sr2lagNTb Sr2lakLay.labS Sr2lakLay.labT
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hNT : sr2lagNTb lay ≤ T := Nat.le_mul_of_pos_right _ (by positivity)
  have hT1 : 1 ≤ T := le_trans hNTpos hNT
  have h2W : 2 ^ sr2lake4WT lay ≤ T := Nat.le_mul_of_pos_left _ hNTpos
  have hWT : sr2lake4WT lay ≤ T := by
    have h1 : sr2lake4WT lay < 2 ^ sr2lake4WT lay := Nat.lt_two_pow_self
    omega
  have hdv : ∀ d : ℕ, (∃ c, sr2lagNTb lay = d * c) → d ≤ sr2lagNTb lay := fun d ⟨c, hc⟩ =>
    Nat.le_of_dvd hNTpos ⟨c, hc⟩
  have hS : lay.labS ≤ T := (hdv _ ⟨lay.labT * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ,
    by unfold sr2lagNTb; ring⟩).trans hNT
  have hTT : lay.labT ≤ T := (hdv _ ⟨lay.labS * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ,
    by unfold sr2lagNTb; ring⟩).trans hNT
  have hX : 17 ^ lay.dX ≤ T := (hdv _ ⟨lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dZ,
    by unfold sr2lagNTb; ring⟩).trans hNT
  have hZ : 17 ^ lay.dZ ≤ T := (hdv _ ⟨lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX,
    by unfold sr2lagNTb; ring⟩).trans hNT
  have hdX : lay.dX ≤ T := (Nat.lt_pow_self (by norm_num : 1 < 17)).le.trans hX
  have hdZ : lay.dZ ≤ T := (Nat.lt_pow_self (by norm_num : 1 < 17)).le.trans hZ
  set E := sr2lakeccE L n with hE'
  set P := N ^ E with hPdef
  have hN3 : N ^ 3 ≤ P := Nat.pow_le_pow_right hN (by unfold sr2lakeccE at hE'; omega)
  have hNP : N ≤ P := le_trans (by simpa using Nat.pow_le_pow_right hN (show 1 ≤ 3 by omega)) hN3
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ hN
  have hTP : T * N ^ 3 ≤ aT * P := by
    have : aT * N ^ (3 + sr2lakKη L n) * N ^ 3 = aT * P := by
      rw [hPdef, hE']; unfold sr2lakeccE; rw [mul_assoc, ← pow_add]
    calc T * N ^ 3 ≤ aT * N ^ (3 + sr2lakKη L n) * N ^ 3 := Nat.mul_le_mul_right _ hT
      _ = _ := this
  have hTP' : T ≤ aT * P :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans hTP
  have hEP : EB ≤ aE * P := by
    refine hEB.trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.pow_le_pow_right hN (by unfold sr2lakeccE at hE'; omega)
  have hnBP : lay.nB ≤ (L.nb + 2) * P := by
    have h1 : lay.nB ≤ (L.nb + 2) * (Nat.log2 N + 1) := sr2lakecc_arith_nB _ _ _ hnB
    exact h1.trans (Nat.mul_le_mul_left _ (hlN.trans hNP))
  have hUP : lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT ≤
      sr2lakeccCU L n * ((L.nb + 2) * P) := hU.trans (Nat.mul_le_mul_left _ hnBP)
  have hR4 : numR ≤ 4 * P := by
    have : numR ≤ numR * nP + numR * numJ + nP + numR := by omega
    linarith only [this, hc, hN3]
  have hP4 : nP ≤ 4 * P := by
    have : nP ≤ numR * nP + numR * numJ + nP + numR := by omega
    linarith only [this, hc, hN3]
  have hXY : numR * nP ≤ 4 * P := by
    have : numR * nP ≤ numR * nP + numR * numJ + nP + numR := by omega
    linarith only [this, hc, hN3]
  have hXJ : numR * numJ ≤ 4 * P := by
    have : numR * numJ ≤ numR * nP + numR * numJ + nP + numR := by omega
    linarith only [this, hc, hN3]
  have hXW : numR * sr2lake4WT lay ≤ 4 * (aT * P) := by
    calc numR * sr2lake4WT lay ≤ (4 * N ^ 3) * T := Nat.mul_le_mul (by
      have : numR ≤ numR * nP + numR * numJ + nP + numR := by omega
      linarith only [this, hc]) hWT
      _ = 4 * (T * N ^ 3) := by ring
      _ ≤ 4 * (aT * P) := Nat.mul_le_mul_left _ hTP
  have hClP : sr2lake6ClNB lay ≤ (3 + L.nb) * (aT * P) := by
    have := Nat.mul_le_mul_left (3 + L.nb) hTP'
    omega
  have key : ∀ c x, x ≤ c * P → c ≤ sr2lake8A L n → x ≤ sr2lake8A L n * P :=
    fun c x h hc => h.trans (Nat.mul_le_mul_right _ hc)
  have hAdef := sr2lake8A.eq_1 L n
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩ := sr2lake8A_facts L n
  have hNTa : sr2lagNTb lay ≤ aT * P := hNT.trans hTP'
  refine ⟨key _ _ hNTa hA1, key _ _ (hWT.trans hTP') hA1, key _ _ (h2W.trans hTP') hA1,
    key _ _ (hS.trans hTP') hA1, key _ _ (hTT.trans hTP') hA1, key _ _ (hX.trans hTP') hA1,
    key _ _ (hZ.trans hTP') hA1, key _ _ (hdX.trans hTP') hA1, key _ _ (hdZ.trans hTP') hA1,
    key _ _ hnBP hA3, key (sr2lakeccCU L n * (L.nb + 2)) _ (by linarith only [hUP]) hA4,
    key _ _ hR4 hA2, key _ _ hP4 hA2, key _ _ hXY hA2, key _ _ hXJ hA2,
    key (4 * aT) _ (by linarith only [hXW]) hA5, key ((3 + L.nb) * aT) _ (by linarith only [hClP]) hA6,
    key _ _ hEP hA7⟩

end Base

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
# W16(a) affine wEdges: the needs and end addresses (`ModSr2LayAffineKindRamEdDoneG9`)

Prefix `sr2lake8`. From `Sr2lake8Base lay numR numJ nP EB B` (every scalar at most `B`, `1 ≤ B`):
* `sr2lake8_core_need_le`: the core's need `sr2lake6Sr + sr2lake6Xs` is at most `C B²`
  (`C` depends only on the code constants);
* `sr2lake8_end_le`: `sr2lake4RelEnd lay (sr2lakptEnd2 O numR nP numJ nB dX dZ) ≤ O + 16 B²`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lake8_end_le {lay : Sr2lakLay} {numR numJ nP EB B : ℕ}
    (hb : Sr2lake8Base lay numR numJ nP EB B) (hB : 1 ≤ B) (O : ℕ) :
    sr2lake4RelEnd lay (sr2lakptEnd2 O numR nP numJ lay.nB lay.dX lay.dZ) ≤ O + 16 * (B * B) := by
  obtain ⟨hNT, hWT, -, -, -, -, -, hdX, hdZ, hnB, -, hR, hP, hXY, hXJ, -, -, -⟩ := hb
  unfold sr2lake4RelEnd sr2lakptEnd2 sr2lakptEnd
  have h1 : numR * nP * lay.nB ≤ B * B := Nat.mul_le_mul hXY hnB
  have h2 : numR * nP * lay.dX ≤ B * B := Nat.mul_le_mul hXY hdX
  have h3 : numR * nP * lay.dZ ≤ B * B := Nat.mul_le_mul hXY hdZ
  have h4 : sr2lagNTb lay * sr2lake4WT lay ≤ B * B := Nat.mul_le_mul hNT hWT
  have h5 : B ≤ B * B := Nat.le_mul_of_pos_left _ hB
  have h6 : 1 ≤ B * B := hB.trans h5
  have h7 : numR * nP ≤ B * B := hXY.trans h5
  have h8 : numR * numJ ≤ B * B := hXJ.trans h5
  have h9 : sr2lake4WT lay ≤ B * B := hWT.trans h5
  linarith only [h1, h2, h3, h4, h6, h7, h8, h9]

theorem sr2lake8_core_need_le {lay : Sr2lakLay} {numR numJ nP EB B : ℕ}
    (hb : Sr2lake8Base lay numR numJ nP EB B) (hB : 1 ≤ B)
    (hGT : ∀ k, sr2lake4GT lay k ≤ lay.nTy) (hnTy : lay.nTy ≤ B) :
    sr2lake6Sr lay numR nP EB + sr2lake6Xs lay numR nP EB ≤
      (12000 + 65 * sr2lake6Dsum) * (B * B) := by
  obtain ⟨hNT, hWT, h2W, hS, hT, hX, hZ, hdX, hdZ, hnB, hU, hR, hP, hXY, hXJ, hXW, hCl, hE⟩ := hb
  have hGTs : sr2lake6GTs lay ≤ B * B := by
    unfold sr2lake6GTs
    refine (Finset.sum_le_card_nsmul _ _ lay.nTy fun k _ => hGT k).trans ?_
    simp only [Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul hWT hnTy
  have hTB : sr2lake6TB lay ≤ B * B := by unfold sr2lake6TB; exact Nat.mul_le_mul hNT h2W
  have h5 : B ≤ B * B := Nat.le_mul_of_pos_left _ hB
  have h6 : 1 ≤ B * B := hB.trans h5
  have hD : sr2lake6Dsum ≤ sr2lake6Dsum * (B * B) := Nat.le_mul_of_pos_right _ h6
  have hW : sr2lake4W lay ≤ 2 * B := by unfold sr2lake4W; omega
  have hU1 : lay.UT + lay.OT + lay.FT ≤ B := by omega
  have hU2 : lay.US + lay.OS + lay.FS ≤ B := by omega
  simp only [sr2lake6Xs, sr2lake6Z, sr2lake6Sr]
  have h7 : numR * nP ≤ B * B := hXY.trans h5
  linarith only [hGTs, hTB, h5, h6, hD, hW, hU1, hU2, h7, hNT, hWT, h2W, hS, hT, hX, hZ, hdX, hdZ,
    hR, hP, hXW, hCl, hE, hnTy]

end APSPResearch.Modular.SharedRows

end
end

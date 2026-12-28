module

public import Submission.M205
public meta import Submission.M3
public import Submission.M57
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
# W21 interval soundness, part A: `edgeIter`, `cornerEdges` and the minus corners
(ModSr2CapIvAEdges)

* `sr2IvA_g`, `sr2IvA_edgeIter`: the interval iteration encloses the real iterates of
  `V ↦ e + C(H₀/(1−V) − d_*)`, all below `1`.
* `sr2IvA_iter_fix`: an iteration of a monotone map that ends above its start is increasing,
  hence `V₆ ≤ g(V₆)` (the `hfix` field of `Sr2EdHyp`).
* `Sr2IvAEdPart`, `sr2IvA_cornerEdges`: the `Sr2EdHyp` fields produced by `cornerEdges`.
* `sr2IvA_corners_minus`: `corners … false … = some W` gives `W < 1`, the two cut tests and
  the core of (7) (`Sr2IvACore … false`), by `sr2Corner_basic` or by `Sr2EdHyp.main`.
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvAEdges

noncomputable def sr2IvA_g (e C H0 sh V : ℝ) : ℝ := e + C * (H0 / (1 - V) - sh)

theorem sr2IvA_edgeIter {eI CI HI shI : SrIval} {e C H0 sh : ℝ} (he : eI.mem e)
    (hC : CI.mem C) (hH : HI.mem H0) (hsh : shI.mem sh) :
    ∀ (n : ℕ) {VI R : SrIval} {v : ℝ}, edgeIter eI CI HI shI n VI = some R → VI.mem v →
      R.mem ((sr2IvA_g e C H0 sh)^[n] v) ∧ ∀ k < n, (sr2IvA_g e C H0 sh)^[k] v < 1
  | 0, VI, R, v, h, hv => by
    simp only [edgeIter, Option.some.injEq] at h; subst h
    exact ⟨hv, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | n + 1, VI, R, v, h, hv => by
    simp only [edgeIter, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, h⟩ := h
    have h1 := sr2IvA_mem_isub 1 hv
    push_cast at h1
    obtain ⟨hpos, hqm⟩ := mem_div hH h1 hq
    have hg : (add eI (mul CI (sub q shI))).mem (sr2IvA_g e C H0 sh v) :=
      mem_add he (mem_mul hC (mem_sub hqm hsh))
    obtain ⟨hR, hlt⟩ := sr2IvA_edgeIter he hC hH hsh n h hg
    refine ⟨by rwa [Function.iterate_succ_apply], fun k hk => ?_⟩
    rcases k with _ | k
    · simp; linarith
    · rw [Function.iterate_succ_apply]; exact hlt k (by omega)

theorem sr2IvA_g_mono {e C H0 sh : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H0) {x y : ℝ} (hxy : x ≤ y)
    (hy : y < 1) : sr2IvA_g e C H0 sh x ≤ sr2IvA_g e C H0 sh y := by
  unfold sr2IvA_g
  have h1 : H0 / (1 - x) ≤ H0 / (1 - y) :=
    div_le_div_of_nonneg_left hH (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hC]

/-- An iteration of a monotone map (on `(−∞, 1)`) that ends above its start satisfies
`gⁿ(a) ≤ g(gⁿ(a))`. -/
theorem sr2IvA_iter_fix (g : ℝ → ℝ) (hmono : ∀ x y, x ≤ y → y < 1 → g x ≤ g y) (a : ℝ)
    (n : ℕ) (hlt : ∀ k ≤ n, g^[k] a < 1) (hgt : a < g^[n] a) : g^[n] a ≤ g (g^[n] a) := by
  rcases le_total a (g a) with h | h
  · have key : ∀ k ≤ n, g^[k] a ≤ g^[k + 1] a := by
      intro k hk
      induction k with
      | zero => simpa using h
      | succ k ih =>
        rw [Function.iterate_succ_apply' g (k + 1), Function.iterate_succ_apply' g k]
        exact hmono _ _ (by simpa [Function.iterate_succ_apply'] using ih (by omega))
          (by simpa [Function.iterate_succ_apply'] using hlt (k + 1) hk)
    simpa [Function.iterate_succ_apply'] using key n le_rfl
  · exfalso
    have key : ∀ k ≤ n, g^[k + 1] a ≤ g^[k] a := by
      intro k hk
      induction k with
      | zero => simpa using h
      | succ k ih =>
        rw [Function.iterate_succ_apply' g (k + 1), Function.iterate_succ_apply' g k]
        exact hmono _ _ (by simpa [Function.iterate_succ_apply'] using ih (by omega))
          (hlt k (by omega))
    have key2 : ∀ k ≤ n, g^[k] a ≤ a := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih => exact (key k (by omega)).trans (ih (by omega))
    linarith [key2 n le_rfl]

theorem sr2IvA_mlo_a (a : SrIval) (l : List SrIval) : ((minLo a l).lo : ℝ) ≤ a.lo := by
  exact_mod_cast sr2IvA_minLo_le_a a l

theorem sr2IvA_mlo_mem (a : SrIval) (l : List SrIval) {J : SrIval} (hJ : J ∈ l) :
    ((minLo a l).lo : ℝ) ≤ J.lo := by
  exact_mod_cast sr2IvA_minLo_le_mem a l hJ

theorem sr2IvA_mem_lo' {I : SrIval} {x : ℝ} (h : I.mem x) : I.mem ((I.lo : ℝ) / srTick) := by
  have hT := sr2IvA_T
  refine ⟨by rw [div_mul_cancel₀ _ hT.ne'], ?_⟩
  rw [div_mul_cancel₀ _ hT.ne']; exact h.1.trans h.2

/-- The `Sr2EdHyp` fields produced by `cornerEdges` (edges route), for every `W₁` below the
returned coefficient `R`. -/
structure Sr2IvAEdPart (s t : Fin 3 → ℝ) (e c C D U d H0 p dst b0 V v0 : ℝ) (R : SrIval) :
    Prop where
  hsplit : (d < 0 ∧ C = c ∧ 1 ≤ U ∧ D = d / U ∧ dst = d ∧ b0 = H0 ∧
      v0 ≤ (e - H0 - c * d) / (1 - c * d)) ∨ (dst = D ∧ b0 = p ∧ 0 ≤ D)
  hV : e < V
  hqC : C < 1 - V
  hqH : C * H0 < (1 - V) ^ 2
  hguard : C + H0 ≤ 1 - e + C * dst
  hfix : V ≤ e + C * (H0 / (1 - V) - dst)
  hv0 : v0 ≤ V - b0 * (1 + C / (1 - V)) / (1 - C * H0 / (1 - V) ^ 2)
  hv00 : 0 < v0
  tV : ∀ W1 : ℝ, W1 * srTick ≤ R.lo → 1 ≤ (1 - W1) * srF (s 1) e (t 1) V
  tv0 : ∀ W1 : ℝ, W1 * srTick ≤ R.lo → W1 ≤ 1 →
    1 ≤ (1 - 0) * srF (s 0) e (t 0) b0 + (1 - W1) * srF (s 1) e (t 1) v0

set_option maxHeartbeats 800000 in
/-- The common core of both edges branches of `cornerEdges`. -/
theorem sr2IvA_edCore {box : Box} {CI HI shI b0I tfI VI rI Wz a3 a4 F0 F1 aI W1a : SrIval}
    {s t : Fin 3 → ℝ} {e C H0 dst b0 v0 : ℝ}
    (hs : sr2DSmem box.s s) (ht : sr2DSmem box.t t) (he : box.e.mem e)
    (hte : ∀ i, t i = 2 * s i - e) (he0 : 0 < e)
    (hCm : CI.mem C) (hC0 : 0 < C) (hHm : HI.mem H0) (hH0 : 0 < H0) (hshm : shI.mem dst)
    (hb0m : b0I.mem b0) (htfm : tfI.mem v0)
    (hV : edgeIter box.e CI HI shI 6 box.e = some VI)
    (hr : div (mul CI HI) (sq (isub 1 VI)) = some rI)
    (ck1 : 0 < (sub (isub 1 VI) CI).lo) (ck2 : 0 < (isub 1 rI).lo) (ck3 : 0 < (sub VI box.e).lo)
    (ck4 : 0 ≤ (sub (sub (add (isub 1 box.e) (mul CI shI)) CI) HI).lo)
    (hWz : cornerAxis box 1 (sub VI box.e) = some Wz)
    (ha3 : div CI (isub 1 VI) = some a3)
    (ha4 : div (mul b0I (addI a3 1)) (isub 1 rI) = some a4)
    (htf : v0 * srTick ≤ (sub VI a4).lo) (htf0 : 0 < tfI.lo)
    (hF0 : cornerF box 0 b0I = some F0) (hF1 : cornerF box 1 tfI = some F1)
    (hda : div (isub 1 F0) F1 = some aI) :
    let V := (sr2IvA_g e C H0 dst)^[6] e
    e < V ∧ C < 1 - V ∧ C * H0 < (1 - V) ^ 2 ∧ C + H0 ≤ 1 - e + C * dst ∧
      V ≤ e + C * (H0 / (1 - V) - dst) ∧
      v0 ≤ V - b0 * (1 + C / (1 - V)) / (1 - C * H0 / (1 - V) ^ 2) ∧ 0 < v0 ∧
      (∀ W1 : ℝ, W1 * srTick ≤ (minLo (minLo W1a [Wz]) [isub 1 aI]).lo →
        1 ≤ (1 - W1) * srF (s 1) e (t 1) V) ∧
      (∀ W1 : ℝ, W1 * srTick ≤ (minLo (minLo W1a [Wz]) [isub 1 aI]).lo → W1 ≤ 1 →
        1 ≤ (1 - 0) * srF (s 0) e (t 0) b0 + (1 - W1) * srF (s 1) e (t 1) v0) := by
  intro V
  have hT := sr2IvA_T
  obtain ⟨hVm, hlt⟩ := sr2IvA_edgeIter he hCm hHm hshm 6 hV he
  have hq1 : (isub 1 VI).mem (1 - V) := by
    have := sr2IvA_mem_isub 1 hVm; push_cast at this; exact this
  have hqC : C < 1 - V := by have := sr2IvA_pos (mem_sub hq1 hCm) ck1; linarith
  have hVe : e < V := by have := sr2IvA_pos (mem_sub hVm he) ck3; linarith
  obtain ⟨hq2, hrm⟩ := mem_div (mem_mul hCm hHm) (mem_sq hq1) hr
  have hqH : C * H0 < (1 - V) ^ 2 := by
    have h1 := sr2IvA_pos (sr2IvA_mem_isub 1 hrm) ck2
    push_cast at h1
    have : C * H0 / (1 - V) ^ 2 < 1 := by linarith
    rwa [div_lt_one hq2] at this
  have hguard : C + H0 ≤ 1 - e + C * dst := by
    have h1 := sr2IvA_nonneg (mem_sub (mem_sub (mem_add (sr2IvA_mem_isub 1 he)
      (mem_mul hCm hshm)) hCm) hHm) ck4
    push_cast at h1; linarith
  have hfix : V ≤ e + C * (H0 / (1 - V) - dst) := by
    have := sr2IvA_iter_fix (sr2IvA_g e C H0 dst)
      (fun x y hxy hy => sr2IvA_g_mono hC0.le hH0.le hxy hy) e 6
      (fun k hk => by
        rcases Nat.lt_or_ge k 6 with h | h
        · exact hlt k h
        · have : k = 6 := by omega
          subst this; show V < 1; linarith)
      hVe
    exact this
  obtain ⟨-, ha3m⟩ := mem_div hCm hq1 ha3
  obtain ⟨-, ha4m⟩ := mem_div (mem_mul hb0m (sr2IvA_mem_addI 1 ha3m))
    (sr2IvA_mem_isub 1 hrm) ha4
  have htm := mem_sub hVm ha4m
  push_cast at htm
  have hv0 : v0 ≤ V - b0 * (1 + C / (1 - V)) / (1 - C * H0 / (1 - V) ^ 2) := by
    have := sr2IvA_le_hi htm htf
    rwa [add_comm (C / (1 - V)) 1] at this
  have hv00 : 0 < v0 := sr2IvA_pos htfm htf0
  set Rm := minLo (minLo W1a [Wz]) [isub 1 aI] with hRm
  have hRz : (Rm.lo : ℝ) ≤ Wz.lo :=
    (sr2IvA_mlo_a _ _).trans (sr2IvA_mlo_mem _ _ (by simp))
  refine ⟨hVe, hqC, hqH, hguard, hfix, hv0, hv00, fun W1 hW1 => ?_, fun W1 hW1 hW11 => ?_⟩
  · have := sr2IvA_cornerAxis hWz hs.2.1 he ht.2.1 (mem_sub hVm he) (hte 1) he0 (hW1.trans hRz)
    rwa [add_sub_cancel] at this
  · obtain ⟨-, -, hP0, hF0m⟩ := sr2IvA_cornerF hF0 hs.1 he ht.1 hb0m
    obtain ⟨-, -, hP1, hF1m⟩ := sr2IvA_cornerF hF1 hs.2.1 he ht.2.1 htfm
    obtain ⟨hP1pos, ham⟩ := mem_div (sr2IvA_mem_isub 1 hF0m) hF1m hda
    have hW := sr2IvA_le_hi (sr2IvA_mem_isub 1 ham)
      (hW1.trans (sr2IvA_mlo_mem _ _ (by simp)))
    push_cast at hW
    have g0 := sr2F_ge_poly (s 0) e (t 0) b0 hP0
    have g1 := sr2F_ge_poly (s 1) e (t 1) v0 hP1
    set Q0 := b0 * (2 * s 0 - b0) / (e * t 0)
    set Q1 := v0 * (2 * s 1 - v0) / (e * t 1)
    have h1 : 1 - Q0 ≤ (1 - W1) * Q1 := by
      have : (1 - Q0) / Q1 ≤ 1 - W1 := by linarith
      rwa [div_le_iff₀ hP1pos] at this
    nlinarith [mul_le_mul_of_nonneg_left g1 (by linarith : (0:ℝ) ≤ 1 - W1)]

set_option maxHeartbeats 1600000 in
theorem sr2IvA_cornerEdges {box : Box} {cI UI dI CI DI TI XI pI R : SrIval}
    (h : cornerEdges box cI UI dI CI DI TI XI pI = some R)
    {s t : Fin 3 → ℝ} {e c U d0 C D Xb p : ℝ}
    (hs : sr2DSmem box.s s) (ht : sr2DSmem box.t t) (he : box.e.mem e)
    (hte : ∀ i, t i = 2 * s i - e) (he0 : 0 < e)
    (hc : cI.mem c) (hcpt : cI.lo = cI.hi) (hU : UI.mem U) (hd : dI.mem d0)
    (hCm : CI.mem C) (hCl : C * srTick = CI.lo) (hC0 : 0 < C) (hDm : DI.mem D)
    (hTm : TI.mem (-Xb + D)) (hXm : XI.mem (-Xb)) (hpm : pI.mem p)
    (hDs : 0 < dI.lo → D = -d0 / U) (hDn : ¬ 0 < dI.lo → 0 ≤ D) :
    R.lo = R.hi ∧
    (∀ W1 : ℝ, W1 * srTick ≤ R.lo → W1 ≤ 1 →
      1 ≤ (1 - 0) * srF (s 0) e (t 0) p + (1 - W1) * srF (s 1) e (t 1) (e - p)) ∧
    (0 ≤ XI.hi → ∀ W1 : ℝ, W1 * srTick ≤ R.lo →
      1 ≤ (1 - W1) * srF (s 1) e (t 1) (e + C * (D * e - (-Xb + D)) / (1 - C * D))) ∧
    (XI.hi < 0 → ∃ dst b0 V v0, Sr2IvAEdPart s t e c C D U (-d0) Xb p dst b0 V v0 R) := by
  have hT := sr2IvA_T
  have h0m : (ofI 0).mem 0 := by simpa using sr2IvA_mem_ofI 0
  unfold cornerEdges at h
  obtain ⟨W1a, hW1a, h⟩ := Option.bind_eq_some_iff.mp h
  have tP : ∀ W1 : ℝ, W1 * srTick ≤ W1a.lo → W1 ≤ 1 →
      1 ≤ (1 - 0) * srF (s 0) e (t 0) p + (1 - W1) * srF (s 1) e (t 1) (e - p) :=
    fun W1 h1 h2 => sr2IvA_cornerEdge (si := s 0) (sj := s 1) hW1a he ht.1 ht.2.1 h0m hpm
      (hte 0) (hte 1) he0 (by norm_num) h1 h2
  by_cases hX : 0 ≤ XI.hi
  · rw [if_pos hX] at h
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨Wz, hWz, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := (Option.some.inj h).symm
    refine ⟨rfl, fun W1 h1 h2 => tP W1 (h1.trans (sr2IvA_mlo_a _ _)) h2,
      fun _ W1 h1 => ?_, fun h' => absurd hX (not_le.mpr h')⟩
    have hzm := (mem_div (mem_mul hCm (mem_sub (mem_mul hDm he) hTm))
      (sr2IvA_mem_isub 1 (mem_mul hCm hDm)) hz).2
    push_cast at hzm
    exact sr2IvA_cornerAxis hWz hs.2.1 he ht.2.1 hzm (hte 1) he0
      (h1.trans (sr2IvA_mlo_mem _ _ (by simp)))
  rw [if_neg hX] at h
  have hX' : XI.hi < 0 := not_le.mp hX
  have hHm : (neg XI).mem Xb := by simpa using mem_neg hXm
  have hH0 : 0 < Xb := by have := neg_of_hi_neg hXm hX'; linarith
  by_cases hsp : 0 < dI.lo
  · simp only [hsp, decide_true, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, ↓reduceIte,
      Option.ite_none_left_eq_some, not_or, not_lt, not_le, ne_eq, Decidable.not_not,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Option.bind_some] at h
    obtain ⟨⟨⟨hCc, -⟩, hU1⟩, VI, hV, rI, hr, ⟨⟨ck1, ck2⟩, ck3⟩, ck4, Wz, hWz, a3, ha3, a4, ha4,
      a5, ha5, ⟨tf0, -⟩, F0, hF0, F1, hF1, aI, hda, rfl⟩ := h
    have hshm : (neg dI).mem (-d0) := mem_neg hd
    set v0 := ((minLo (sub VI a4) [a5]).lo : ℝ) / srTick with hv0d
    have htfm : (minLo (sub VI a4) [a5]).mem v0 := sr2IvA_mem_lo rfl
    have htf : v0 * srTick ≤ (sub VI a4).lo := by
      rw [hv0d, div_mul_cancel₀ _ hT.ne']; exact sr2IvA_mlo_a _ _
    obtain ⟨hVe, hqC, hqH, hguard, hfix, hv0, hv00, tV, tv0⟩ :=
      sr2IvA_edCore (W1a := W1a) hs ht he hte he0 hCm hC0 hHm hH0 hshm hHm htfm hV hr ck1 ck2 ck3
        ck4 hWz ha3 ha4 htf tf0 hF0 hF1 hda
    refine ⟨rfl, fun W1 h1 h2 => tP W1 (h1.trans ((sr2IvA_mlo_a _ _).trans
      (sr2IvA_mlo_a _ _))) h2, fun h' => absurd h' hX, fun _ => ⟨-d0, Xb, (sr2IvA_g e C Xb (-d0))^[6] e, v0, ?_⟩⟩
    have hd0 : 0 < d0 := sr2IvA_pos hd hsp
    have hcc : C = c := by
      have h1 : c * srTick = cI.lo := le_antisymm (by rw [hcpt]; exact hc.2) hc.1
      have h2 : C * srTick = c * srTick := by rw [hCl, h1]; exact_mod_cast hCc
      exact mul_right_cancel₀ hT.ne' h2
    have ha5m := (mem_div (mem_sub (mem_sub he hHm) (mem_mul hc hshm))
      (sr2IvA_mem_isub 1 (mem_mul hc hshm)) ha5).2
    push_cast at ha5m
    have hv5 : v0 ≤ (e - Xb - c * -d0) / (1 - c * -d0) := by
      refine sr2IvA_le_hi ha5m ?_
      rw [hv0d, div_mul_cancel₀ _ hT.ne']; exact sr2IvA_mlo_mem _ _ (by simp)
    exact ⟨Or.inl ⟨by linarith, hcc, sr2IvA_one_le hU hU1, hDs hsp, rfl, rfl, hv5⟩, hVe, hqC,
      hqH, hguard, hfix, hv0, hv00, tV, tv0⟩
  · simp only [hsp, decide_false, Bool.false_and, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.false_eq_true, ↓reduceIte,
      Option.ite_none_left_eq_some, not_or, not_lt, not_le, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.bind_some] at h
    obtain ⟨VI, hV, rI, hr, ⟨⟨ck1, ck2⟩, ck3⟩, ck4, Wz, hWz, a3, ha3, a4, ha4,
      ⟨tf0, -⟩, F0, hF0, F1, hF1, aI, hda, rfl⟩ := h
    set v0 := ((sub VI a4).lo : ℝ) / srTick with hv0d
    have hgood : ∃ x, (sub VI a4).mem x := by
      obtain ⟨VIm, -⟩ := sr2IvA_edgeIter he hCm hHm hDm 6 hV he
      have hq1 := sr2IvA_mem_isub 1 VIm
      obtain ⟨-, hrm⟩ := mem_div (mem_mul hCm hHm) (mem_sq hq1) hr
      obtain ⟨-, ha3m⟩ := mem_div hCm hq1 ha3
      obtain ⟨-, ha4m⟩ := mem_div (mem_mul hpm (sr2IvA_mem_addI 1 ha3m))
        (sr2IvA_mem_isub 1 hrm) ha4
      exact ⟨_, mem_sub VIm ha4m⟩
    obtain ⟨x, hx⟩ := hgood
    have htfm : (sub VI a4).mem v0 := sr2IvA_mem_lo' hx
    have htf : v0 * srTick ≤ (sub VI a4).lo := by rw [hv0d, div_mul_cancel₀ _ hT.ne']
    obtain ⟨hVe, hqC, hqH, hguard, hfix, hv0, hv00, tV, tv0⟩ :=
      sr2IvA_edCore (W1a := W1a) hs ht he hte he0 hCm hC0 hHm hH0 hDm hpm htfm hV hr ck1 ck2 ck3
        ck4 hWz ha3 ha4 htf tf0 hF0 hF1 hda
    refine ⟨rfl, fun W1 h1 h2 => tP W1 (h1.trans ((sr2IvA_mlo_a _ _).trans
      (sr2IvA_mlo_a _ _))) h2, fun h' => absurd h' hX, fun _ => ⟨D, p, (sr2IvA_g e C Xb D)^[6] e, v0, ?_⟩⟩
    exact ⟨Or.inr ⟨rfl, rfl, hDn hsp⟩, hVe, hqC, hqH, hguard, hfix, hv0, hv00, tV, tv0⟩

set_option maxHeartbeats 3200000 in
/-- **`corners`, minus case** (`a = 2`, `b = 0`, `X' = −Xb`, threshold `−d₀`): coefficients
`W` enclosed by the result with `W < 1`, the two cut tests and the core of (7), through
`sr2Corner_basic` (basic route) or `Sr2EdHyp.main` (edges route). -/
theorem sr2IvA_corners_minus {box : Box} {cI UI dI alphaI : SrIval} {WI : V3}
    (h : corners box cI UI dI false alphaI = some WI)
    {s t : Fin 3 → ℝ} {e Xb c U α d0 : ℝ}
    (hs : sr2DSmem box.s s) (ht : sr2DSmem box.t t) (he : box.e.mem e) (hX : box.X.mem Xb)
    (hte : ∀ i, t i = 2 * s i - e) (hes : ∀ i, e < s i) (hs1 : s 1 = 1)
    (hc : cI.mem c) (hcpt : cI.lo = cI.hi) (hc0 : 0 < c) (hU : UI.mem U) (hU1 : 1 ≤ U)
    (hα : alphaI.mem α) (hα0 : 0 ≤ α) (hd : dI.mem d0) :
    ∃ W : Fin 3 → ℝ, sr2DSmem WI W ∧ (∀ i, W i < 1) ∧
      1 ≤ (1 - W 0) * srF (s 0) e (t 0) (724 / 1000) ∧
      1 ≤ (1 - W 2) * srF (s 2) e (t 2) (724 / 1000) ∧
      Sr2IvACore s t W e Xb c U α d0 false := by
  have hT := sr2IvA_T
  have h0m : (ofI 0).mem 0 := by simpa using sr2IvA_mem_ofI 0
  simp only [corners, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Bool.false_eq_true, ↓reduceIte,
    Option.ite_none_left_eq_some, Option.some.injEq, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le, not_or] at h
  obtain ⟨⟨CI, DI⟩, htl, hck, za, hza, Wa, hWa, W2e, hW2e, h⟩ := h
  simp only at hck h hza hW2e
  obtain ⟨⟨⟨⟨⟨⟨ck1, ck2⟩, ck3⟩, ck4⟩, ck5⟩, ck6⟩, ck7⟩ := hck
  have hX1 : (mulInt (-1) box.X).mem (-Xb) := by simpa using mem_mulInt (n := -1) hX
  have hd1 : (mulInt (-1) dI).mem (-d0) := by simpa using mem_mulInt (n := -1) hd
  obtain ⟨hCpt, D, hDm, hpl, hDs', hDn'⟩ :=
    sr2IvA_tangentLine htl hc hc0 hU hU1 hα hα0 hd1 ck2
  have hmhi : (mulInt (-1) dI).hi = -dI.lo := by simp [mulInt]
  have hDs : 0 < dI.lo → D = -d0 / U := fun h' => hDs' (by rw [hmhi]; omega) rfl
  have hDn : ¬ 0 < dI.lo → 0 ≤ D := fun h' => hDn' (by rw [hmhi]; omega)
  set C := (CI.lo : ℝ) / srTick with hCdef
  have hCm : CI.mem C := sr2IvA_mem_lo hCpt
  have hCl : C * srTick = CI.lo := by rw [hCdef, div_mul_cancel₀ _ hT.ne']
  have he0 : 0 < e := sr2IvA_pos he ck1
  have hC0 : 0 < C := sr2IvA_pos hCm ck2
  have hC1 : C < 1 := by
    have := sr2IvA_pos (sr2IvA_mem_isub 1 hCm) ck3; push_cast at this; linarith
  have hD1 : D < 1 := by
    have := sr2IvA_pos (sr2IvA_mem_isub 1 hDm) ck4; push_cast at this; linarith
  have hD0 : -1 < D := by
    have := sr2IvA_pos (sr2IvA_mem_addI 1 hDm) ck5; push_cast at this; linarith
  have hTm : (add (mulInt (-1) box.X) DI).mem (-Xb + D) := mem_add hX1 hDm
  have hT1 : -Xb + D < e := by have := sr2IvA_pos (mem_sub he hTm) ck6; linarith
  have hT0 : -e < -Xb + D := by have := sr2IvA_pos (mem_add he hTm) ck7; linarith
  have hzam := (mem_div (mem_mul hCm (mem_sub he hTm)) (sr2IvA_mem_isub 1 hCm) hza).2
  push_cast at hzam
  have haxA : ∀ W2 : ℝ, W2 * srTick ≤ Wa.lo →
      1 ≤ (1 - W2) * srF (s 2) e (t 2) (e + C * (e - (-Xb + D)) / (1 - C)) :=
    fun W2 h' => sr2IvA_cornerAxis hWa hs.2.2 he ht.2.2 hzam (hte 2) he0 h'
  have hxm : (divN (add box.e (mulInt (-1) (add (mulInt (-1) box.X) DI))) 2).mem
      ((e - (-Xb + D)) / 2) := by
    have := sr2IvA_mem_divN (b := 2) (by norm_num) (mem_add he (mem_mulInt (n := -1) hTm))
    push_cast at this; convert this using 1; ring
  have hmix : ∀ W2 : ℝ, W2 * srTick ≤ W2e.lo → W2 ≤ 1 →
      1 ≤ (1 - W2) * srF (s 2) e (t 2) ((e + (-Xb + D)) / 2) +
        (1 - 0) * srF (s 0) e (t 0) ((e - (-Xb + D)) / 2) := by
    intro W2 h1 h2
    have := sr2IvA_cornerEdge (si := s 0) (sj := s 2) hW2e he ht.1 ht.2.2 h0m hxm (hte 0) (hte 2)
      he0 (by norm_num) h1 h2
    have e1 : e - (e - (-Xb + D)) / 2 = (e + (-Xb + D)) / 2 := by ring
    rw [e1] at this; linarith
  have hBm := mem_sub hTm (mem_mul hDm he)
  by_cases hBT : 0 < (sub (add (mulInt (-1) box.X) DI) (mul DI box.e)).lo
  · rw [if_pos hBT] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨W1e, hW1e, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Option.bind_some] at h
    obtain ⟨rfl, -, -, hw2, Fc0, Fc2, hF0, hF2, hc0', hc2'⟩ := sr2IvA_tail h
    set W2 := ((minLo (minLo Wa [W2e]) [W1e]).lo : ℝ) / srTick with hW2d
    have hW2m : (minLo (minLo Wa [W2e]) [W1e]).mem W2 := sr2IvA_mem_lo rfl
    have l2 := sr2IvA_W_one hW2m hw2
    have hW2a : W2 * srTick ≤ Wa.lo := hW2m.2.trans ((sr2IvA_mlo_a _ _).trans (sr2IvA_mlo_a _ _))
    have hW2b : W2 * srTick ≤ W2e.lo :=
      hW2m.2.trans ((sr2IvA_mlo_a _ _).trans (sr2IvA_mlo_mem _ _ (by simp)))
    refine ⟨![0, 0, W2], ⟨h0m, h0m, hW2m⟩, fun i => by fin_cases i <;> simp <;> linarith,
      by simpa using sr2IvA_cut hF0 hc0' hs.1 he ht.1 h0m (by norm_num),
      sr2IvA_cut hF2 hc2' hs.2.2 he ht.2.2 hW2m l2, ?_⟩
    have hB0 : 0 < -Xb + D - D * e := sr2IvA_pos hBm hBT
    have hpm := (mem_div hBm (sr2IvA_mem_isub 1 hDm) hp).2
    push_cast at hpm
    have hOK : Sr2IvACornerOK s t ![0, 0, W2] e (-Xb) C D 2 0 := by
      intro x hx0 hY hpl'
      refine sr2Corner_basic s t ![0, 0, W2] e (-Xb) C D (a := 2) (b := 0) (by decide)
        (by decide) (by decide) he0 hes hte (fun i => by fin_cases i <;> simp <;> linarith)
        hC0 hC1 hD0 hD1 hT0 hT1 (haxA W2 hW2a) (by simp) (fun _ => by simp)
        (fun h => absurd h (not_le.mpr hB0)) (by simpa using hmix W2 hW2b l2.le) (fun _ => ?_)
        (fun h => absurd h (not_le.mpr hB0)) x hx0 hY hpl'
      have := sr2IvA_cornerEdge (si := s 1) (sj := s 2) hW1e he ht.2.1 ht.2.2 h0m
        (mem_sub he hpm) (hte 1) (hte 2) he0 (by norm_num) (hW2m.2.trans (sr2IvA_mlo_mem _ _
          (by simp))) l2.le
      have e1 : e - (e - (-Xb + D - D * e) / (1 - D)) = (-Xb + D - D * e) / (1 - D) := by ring
      rw [e1] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linarith
    intro x hx0 hx1 hY hang
    exact sr2IvA_core_of_basic hOK hpl hC0 x hx0 hx1 hY (by simpa [sub_neg_eq_add] using hang)
  · rw [if_neg hBT] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    by_cases hp0 : p.lo ≤ 0
    · rw [if_pos hp0] at h; simp at h
    rw [if_neg hp0] at h
    obtain ⟨W1I, hW1, h⟩ := Option.bind_eq_some_iff.mp h
    rw [Option.bind_some] at h
    obtain ⟨rfl, -, hw1, hw2, Fc0, Fc2, hF0, hF2, hc0', hc2'⟩ := sr2IvA_tail h
    have hpm := (mem_div (mem_sub (mem_mul hDm he) hTm) (sr2IvA_mem_addI 1 hDm) hp).2
    push_cast at hpm
    set pr := (D * e - (-Xb + D)) / (D + 1) with hprd
    have hp0' : 0 < pr := sr2IvA_pos hpm (by omega)
    have hB0 : -Xb + D - D * e < 0 := by
      have := (div_pos_iff_of_pos_right (by linarith : (0:ℝ) < D + 1)).mp hp0'; linarith
    obtain ⟨hRpt, tP, tAx, tEd⟩ := sr2IvA_cornerEdges hW1 hs ht he hte he0 hc hcpt hU hd hCm hCl
      hC0 hDm hTm hX1 hpm hDs hDn
    set W1 := (W1I.lo : ℝ) / srTick with hW1d
    set W2 := ((minLo Wa [W2e]).lo : ℝ) / srTick with hW2d
    have hW1m : W1I.mem W1 := sr2IvA_mem_lo hRpt
    have hW1R : W1 * srTick ≤ W1I.lo := by rw [hW1d, div_mul_cancel₀ _ hT.ne']
    have hW2m : (minLo Wa [W2e]).mem W2 := sr2IvA_mem_lo rfl
    have l1 := sr2IvA_W_one hW1m hw1
    have l2 := sr2IvA_W_one hW2m hw2
    have hW2a : W2 * srTick ≤ Wa.lo := hW2m.2.trans (sr2IvA_mlo_a _ _)
    have hW2b : W2 * srTick ≤ W2e.lo := hW2m.2.trans (sr2IvA_mlo_mem _ _ (by simp))
    refine ⟨![0, W1, W2], ⟨h0m, hW1m, hW2m⟩, fun i => by fin_cases i <;> simp <;> linarith,
      by simpa using sr2IvA_cut hF0 hc0' hs.1 he ht.1 h0m (by norm_num),
      sr2IvA_cut hF2 hc2' hs.2.2 he ht.2.2 hW2m l2, ?_⟩
    have tP' := tP W1 hW1R l1.le
    have epr : pr = (Xb - D * (1 - e)) / (1 + D) := by rw [hprd]; ring
    by_cases hXh : 0 ≤ (mulInt (-1) box.X).hi
    · have hax1n := tAx hXh W1 hW1R
      have hOK : Sr2IvACornerOK s t ![0, W1, W2] e (-Xb) C D 2 0 := by
        intro x hx0 hY hpl'
        refine sr2Corner_basic s t ![0, W1, W2] e (-Xb) C D (a := 2) (b := 0) (by decide)
          (by decide) (by decide) he0 hes hte (fun i => by fin_cases i <;> simp <;> linarith)
          hC0 hC1 hD0 hD1 hT0 hT1 (haxA W2 hW2a) (by simp)
          (fun h => absurd h (not_lt.mpr hB0.le)) (fun _ => hax1n)
          (by simpa using hmix W2 hW2b l2.le) (fun h => absurd h (not_lt.mpr hB0.le))
          (fun _ => ?_) x hx0 hY hpl'
        rw [add_comm 1 D]
        simpa using tP'
      intro x hx0 hx1 hY hang
      exact sr2IvA_core_of_basic hOK hpl hC0 x hx0 hx1 hY (by simpa [sub_neg_eq_add] using hang)
    · have hXh' : (mulInt (-1) box.X).hi < 0 := not_le.mp hXh
      obtain ⟨dst, b0, V, v0, part⟩ := tEd hXh'
      have hH0 : 0 < Xb := by have := neg_of_hi_neg hX1 hXh'; linarith
      have hEd : Sr2EdHyp s t ![0, W1, W2] e c C D U α (-d0) Xb dst b0 V v0 := by
        refine
          { he := he0, hs := hes, hs1 := hs1, ht := hte,
            hW := fun i => by fin_cases i <;> simp <;> linarith,
            hc := hc0, hC0 := hC0, hC1 := hC1, hD0 := hD0, hD1 := hD1, hU := by linarith,
            hα := hα0, hH0 := hH0, hT0 := hT0, hT1 := hT1, hB0 := hB0,
            hsplit := ?_, hV := part.hV, hqC := part.hqC, hqH := part.hqH,
            hguard := part.hguard, hfix := part.hfix, hv0 := part.hv0, hv00 := part.hv00,
            tA := by simpa using haxA W2 hW2a, tB := by simp,
            tM := by simpa using hmix W2 hW2b l2.le,
            tP := ?_, tV := by simpa using part.tV W1 hW1R,
            tv0 := by simpa using part.tv0 W1 hW1R l1.le }
        · rcases part.hsplit with hh | ⟨h1, h2, h3⟩
          · exact Or.inl hh
          · exact Or.inr ⟨h1, by rw [h2, ← epr], h3⟩
        · rw [← epr]; simpa using tP'
      intro x hx0 hx1 hY hang
      have hYx : x 2 + x 0 + x 1 - e = x 0 + x 1 + x 2 - e := by ring
      have hfe : Sr2EdFeas e c C D U α (-d0) Xb (x 0) (x 1) (x 2) := by
        refine ⟨hx0 0, hx0 1, hx0 2, hx1, by linarith, ?_, ?_⟩
        · rw [hYx]; simpa using hang
        · rw [hYx]
          exact hpl _ _ (by linarith) (by simpa using hang)
      rw [sr2Phi3_eq]
      exact hEd.main hfe

end Sr2IvAEdges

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
# W21 interval soundness, part A: `corners` in the shape of `Sr2CornerReal` (ModSr2CapIvAReal)

`sr2IvA_corners`: a passing `corners box c ratio d plus alpha` call yields real coefficients
`W` enclosed by the result with `W < 1` and `Sr2CornerReal s t W e X c U α d₀ plus`
(ModSr2CapSound2Seven), from `sr2IvA_corners_plus` (ModSr2CapIvACorner) and
`sr2IvA_corners_minus` (ModSr2CapIvAEdges) plus the two cut tests at `.724`.
-/


set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvAReal

/-- `corners` checks `e > 0`. -/
theorem sr2IvA_corners_e_pos {box : Box} {cI UI dI alphaI : SrIval} {plus : Bool} {WI : V3}
    (h : corners box cI UI dI plus alphaI = some WI) : 0 < box.e.lo := by
  simp only [corners, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.ite_none_left_eq_some, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le, not_or] at h
  obtain ⟨_, -, hck, -⟩ := h
  exact hck.1.1.1.1.1.1

/-- The cut tests and the core of (7) give `Sr2CornerReal`. -/
theorem sr2IvA_real_of_core {s t W : Fin 3 → ℝ} {e X c U α d0 : ℝ} {plus : Bool}
    (he0 : 0 < e) (hes : ∀ i, e < s i) (hte : ∀ i, t i = 2 * s i - e) (hW : ∀ i, W i < 1)
    (hc0 : 1 ≤ (1 - W 0) * srF (s 0) e (t 0) (724 / 1000))
    (hc2 : 1 ≤ (1 - W 2) * srF (s 2) e (t 2) (724 / 1000))
    (hcore : Sr2IvACore s t W e X c U α d0 plus) : Sr2CornerReal s t W e X c U α d0 plus := by
  intro x hx0 _ hx1 hY hang
  have ht0 : ∀ i, 0 < t i := fun i => by rw [hte i]; linarith [hes i]
  have hnn : ∀ i, 0 ≤ (1 - W i) * srF (s i) e (t i) (x i) := fun i => by
    apply mul_nonneg (by linarith [hW i])
    rw [← sr2F_zero (s i) e (t i) (he0.trans (hes i)).le]
    exact srF_monoOn he0 (ht0 i) (Set.mem_Ici.mpr le_rfl) (hx0 i) (hx0 i)
  have hPhi : sr2Phi s t W e x = (1 - W 0) * srF (s 0) e (t 0) (x 0) +
      (1 - W 1) * srF (s 1) e (t 1) (x 1) + (1 - W 2) * srF (s 2) e (t 2) (x 2) := by
    simp [sr2Phi, Fin.sum_univ_three]
  have hcut : ∀ i, 724 / 1000 ≤ x i → 1 ≤ (1 - W i) * srF (s i) e (t i) (724 / 1000) →
      1 ≤ (1 - W i) * srF (s i) e (t i) (x i) := fun i hi h1 =>
    h1.trans (mul_le_mul_of_nonneg_left (srF_monoOn he0 (ht0 i)
      (show (724 / 1000 : ℝ) ∈ Set.Ici (0:ℝ) by norm_num) ((by norm_num : (0:ℝ) ≤ 724 / 1000).trans hi)
      hi) (by linarith [hW i]))
  by_cases h0 : x 0 < 724 / 1000
  · by_cases h2 : x 2 < 724 / 1000
    · exact hcore x hx0 hx1 hY (hang h0 h2)
    · rw [hPhi]; linarith [hcut 2 (not_lt.mp h2) hc2, hnn 0, hnn 1]
  · rw [hPhi]; linarith [hcut 0 (not_lt.mp h0) hc0, hnn 1, hnn 2]

/-- `F` is concave with `F(0) = 0`: `x F(c) ≤ c F(x)` on `0 ≤ x ≤ c`. -/
theorem sr2IvA_srF_frac {s e t c x : ℝ} (hs : 0 < s) (het : 0 < e * t) (hx0 : 0 ≤ x)
    (hxc : x ≤ c) : x * srF s e t c ≤ c * srF s e t x := by
  unfold srF
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ het.le
  rcases le_total x s with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total c s with h2 | h2
    · rw [min_eq_left h2]; nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hxc)]
    · rw [min_eq_right h2]; nlinarith [mul_nonneg hx0 (sub_nonneg.mpr h1),
        mul_nonneg hx0 (sub_nonneg.mpr h2), mul_nonneg (mul_nonneg hx0 (sub_nonneg.mpr h1)) (sub_nonneg.mpr h2)]
  · rw [min_eq_right h1, min_eq_right (h1.trans hxc)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxc) (mul_nonneg hs.le hs.le)]

theorem sr2IvA_realS_of_core {s t W : Fin 3 → ℝ} {e X c U α d0 : ℝ} {plus : Bool}
    (he0 : 0 < e) (hes : ∀ i, e < s i) (hte : ∀ i, t i = 2 * s i - e) (hW : ∀ i, W i < 1)
    (hc0 : 1 ≤ (1 - W 0) * srF (s 0) e (t 0) (724 / 1000))
    (hc2 : 1 ≤ (1 - W 2) * srF (s 2) e (t 2) (724 / 1000))
    (hcore : Sr2IvACore s t W e X c U α d0 plus) : Sr2CornerRealS s t W e X c U α d0 plus := by
  intro x hx0 _ hx1 hY hang
  have ht0 : ∀ i, 0 < t i := fun i => by rw [hte i]; linarith [hes i]
  have hnn : ∀ i, 0 ≤ (1 - W i) * srF (s i) e (t i) (x i) := fun i => by
    apply mul_nonneg (by linarith [hW i])
    rw [← sr2F_zero (s i) e (t i) (he0.trans (hes i)).le]
    exact srF_monoOn he0 (ht0 i) (Set.mem_Ici.mpr le_rfl) (hx0 i) (hx0 i)
  have hPhi : sr2Phi s t W e x = (1 - W 0) * srF (s 0) e (t 0) (x 0) +
      (1 - W 1) * srF (s 1) e (t 1) (x 1) + (1 - W 2) * srF (s 2) e (t 2) (x 2) := by
    simp [sr2Phi, Fin.sum_univ_three]
  have hcut : ∀ i, 724 / 1000 ≤ x i → 1 ≤ (1 - W i) * srF (s i) e (t i) (724 / 1000) →
      1 ≤ (1 - W i) * srF (s i) e (t i) (x i) := fun i hi h1 =>
    h1.trans (mul_le_mul_of_nonneg_left (srF_monoOn he0 (ht0 i)
      (show (724 / 1000 : ℝ) ∈ Set.Ici (0:ℝ) by norm_num) ((by norm_num : (0:ℝ) ≤ 724 / 1000).trans hi)
      hi) (by linarith [hW i]))
  -- below the cut: `.724 · (1 − W_i) F_i(x_i) ≥ x_i`
  have hfrac : ∀ i, x i ≤ 724 / 1000 → 1 ≤ (1 - W i) * srF (s i) e (t i) (724 / 1000) →
      x i ≤ 724 / 1000 * ((1 - W i) * srF (s i) e (t i) (x i)) := fun i hi h1 => by
    have hW0 : 0 ≤ 1 - W i := by linarith [hW i]
    have h2 := sr2IvA_srF_frac (s := s i) (e := e) (t := t i) (he0.trans (hes i))
      (mul_pos he0 (ht0 i)) (hx0 i) hi
    have h3 : x i * 1 ≤ x i * ((1 - W i) * srF (s i) e (t i) (724 / 1000)) :=
      mul_le_mul_of_nonneg_left h1 (hx0 i)
    have h4 := mul_le_mul_of_nonneg_left h2 hW0
    nlinarith
  by_cases h0 : x 0 < 724 / 1000
  · by_cases h2 : x 2 < 724 / 1000
    · by_cases hs : x 0 + x 2 < 724 / 1000
      · exact hcore x hx0 hx1 hY (hang hs)
      · have f0 := hfrac 0 h0.le hc0
        have f2 := hfrac 2 h2.le hc2
        rw [hPhi]; linarith [hnn 1, not_lt.mp hs]
    · rw [hPhi]; linarith [hcut 2 (not_lt.mp h2) hc2, hnn 0, hnn 1]
  · rw [hPhi]; linarith [hcut 0 (not_lt.mp h0) hc0, hnn 1, hnn 2]

theorem sr2IvA_corners {box : Box} {cI UI dI alphaI : SrIval} {plus : Bool} {WI : V3}
    (h : corners box cI UI dI plus alphaI = some WI)
    {s t : Fin 3 → ℝ} {e Xb c U α d0 : ℝ}
    (hs : sr2DSmem box.s s) (ht : sr2DSmem box.t t) (he : box.e.mem e) (hX : box.X.mem Xb)
    (hte : ∀ i, t i = 2 * s i - e) (hes : ∀ i, e < s i) (hs1 : s 1 = 1)
    (hc : cI.mem c) (hcpt : cI.lo = cI.hi) (hc0 : 0 < c)
    (hU : UI.mem U) (hU1 : 1 ≤ U) (hα : alphaI.mem α) (hα0 : 0 ≤ α) (hd : dI.mem d0) :
    ∃ W : Fin 3 → ℝ, sr2DSmem WI W ∧ (∀ i, W i < 1) ∧
      Sr2CornerReal s t W e Xb c U α d0 plus := by
  have he0 : 0 < e := sr2IvA_pos he (sr2IvA_corners_e_pos h)
  cases plus with
  | true =>
    obtain ⟨W, hWm, hW1, hc0', hc2', hcore⟩ :=
      sr2IvA_corners_plus h hs ht he hX hte hes hc hc0 hU hU1 hα hα0 hd
    exact ⟨W, hWm, hW1, sr2IvA_real_of_core he0 hes hte hW1 hc0' hc2' hcore⟩
  | false =>
    obtain ⟨W, hWm, hW1, hc0', hc2', hcore⟩ :=
      sr2IvA_corners_minus h hs ht he hX hte hes hs1 hc hcpt hc0 hU hU1 hα hα0 hd
    exact ⟨W, hWm, hW1, sr2IvA_real_of_core he0 hes hte hW1 hc0' hc2' hcore⟩

/-- `corners` for a group with `sum_clip = k`: the corner predicate `Sr2CornerRealK k`. -/
theorem sr2IvA_cornersK (k : Bool) {box : Box} {cI UI dI alphaI : SrIval} {plus : Bool} {WI : V3}
    (h : corners box cI UI dI plus alphaI = some WI)
    {s t : Fin 3 → ℝ} {e Xb c U α d0 : ℝ}
    (hs : sr2DSmem box.s s) (ht : sr2DSmem box.t t) (he : box.e.mem e) (hX : box.X.mem Xb)
    (hte : ∀ i, t i = 2 * s i - e) (hes : ∀ i, e < s i) (hs1 : s 1 = 1)
    (hc : cI.mem c) (hcpt : cI.lo = cI.hi) (hc0 : 0 < c)
    (hU : UI.mem U) (hU1 : 1 ≤ U) (hα : alphaI.mem α) (hα0 : 0 ≤ α) (hd : dI.mem d0) :
    ∃ W : Fin 3 → ℝ, sr2DSmem WI W ∧ (∀ i, W i < 1) ∧
      Sr2CornerRealK k s t W e Xb c U α d0 plus := by
  cases k with
  | false => exact sr2IvA_corners h hs ht he hX hte hes hs1 hc hcpt hc0 hU hU1 hα hα0 hd
  | true =>
    have he0 : 0 < e := sr2IvA_pos he (sr2IvA_corners_e_pos h)
    cases plus with
    | true =>
      obtain ⟨W, hWm, hW1, hc0', hc2', hcore⟩ :=
        sr2IvA_corners_plus h hs ht he hX hte hes hc hc0 hU hU1 hα hα0 hd
      exact ⟨W, hWm, hW1, sr2IvA_realS_of_core he0 hes hte hW1 hc0' hc2' hcore⟩
    | false =>
      obtain ⟨W, hWm, hW1, hc0', hc2', hcore⟩ :=
        sr2IvA_corners_minus h hs ht he hX hte hes hs1 hc hcpt hc0 hU hU1 hα hα0 hd
      exact ⟨W, hWm, hW1, sr2IvA_realS_of_core he0 hes hte hW1 hc0' hc2' hcore⟩

end Sr2IvAReal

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
# W21 — The radial comparison at the root (ModSr2Radial)

Applies only to the
primary (root) product of the main witness; adds no RAM instructions.

## Contents
* `sr2Rad_support_scaled`: the same inequality in the normalised scalars of §3 at the main zero
  (`P_H = 0`): `u₀ z - D t / r ≤ r₀`, the left half of (10).
* `sr2Rad_eq9`: (9) from radial stationarity, `P_H = 0` and first variation `P_m ≤ 0`.
* `sr2Rad_r0_le`: `r₀ ≤ u₀ Z` from the angular exclusion at the auxiliary zero (also if `P₀ = 0`).
* `sr2Rad_improve` (scalar core of "Two scalar improvements"): from (9), (10) and the basic bound
  `a ≥ u f / D + b₂ t`, derive `√f ≤ z`, `z_* ≤ z` (hence `z_* ≤ 1`), and the bound (11) on `t`.
-/

namespace APSPResearch
namespace Modular

open OAI OAI.HyperbolicObstruction

section Sr2Radial

/-- Quadratic expansion of the weighted energy along a ray of a Euclidean cone. -/
theorem sr2Rad_ray_energy {Y : Type*} [MetricSpace Y] (T : ConeData Y)
    {k : ℕ} (v : Fin k → Y) (n : Fin k → ℝ) (hn : ∑ i, n i = 1) (x : Y) {s : ℝ} (hs : 0 ≤ s) :
    ∑ i, n i * dist (T.scale s x) (v i) ^ 2 =
      s ^ 2 * T.normSq x - 2 * s * (∑ i, n i * T.pairing (v i) x) +
        ∑ i, n i * T.normSq (v i) := by
  have h1 : ∀ i, dist (T.scale s x) (v i) ^ 2 =
      s ^ 2 * T.normSq x - 2 * s * T.pairing (v i) x + T.normSq (v i) := by
    intro i
    have hr := T.radial_metric s 1 hs zero_le_one x (v i)
    rw [T.scale_one] at hr
    rw [hr]
    unfold ConeData.pairing ConeData.normSq
    rw [dist_comm (v i) x]
    ring
  simp_rw [h1, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e1 : ∑ i, n i * (s ^ 2 * T.normSq x) = s ^ 2 * T.normSq x := by
    rw [← Finset.sum_mul, hn, one_mul]
  have e2 : ∑ i, n i * (2 * s * T.pairing (v i) x) = 2 * s * ∑ i, n i * T.pairing (v i) x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]

theorem sr2Rad_support {Y : Type*} [MetricSpace Y] (T : ConeData Y)
    {k : ℕ} (v : Fin k → Y) (n : Fin k → ℝ) (hn : ∑ i, n i = 1) (p0 : Y)
    (hmin : ∀ y : Y, ∑ i, n i * dist p0 (v i) ^ 2 ≤ ∑ i, n i * dist y (v i) ^ 2)
    (Q : Y) (hQ : T.normSq Q = 1) :
    ∑ i, n i * T.pairing (v i) Q ≤ dist T.vertex p0 := by
  set S := ∑ i, n i * T.pairing (v i) Q
  rcases le_or_gt S 0 with hS | hS
  · exact hS.trans dist_nonneg
  have hst := sr_radial_stationarity T v n hn p0 hmin
  have h0 := sr2Rad_ray_energy T v n hn p0 (s := 1) zero_le_one
  have hQe := sr2Rad_ray_energy T v n hn Q (s := S) hS.le
  rw [T.scale_one] at h0
  have h1 := hmin (T.scale S Q)
  rw [h0, hQe, hst, hQ] at h1
  have hsq : S ^ 2 ≤ dist T.vertex p0 ^ 2 := by unfold ConeData.normSq at h1; nlinarith
  exact (sq_le_sq₀ hS.le dist_nonneg).mp hsq

/-- **Left half of (10)** in normalised scalars. Here `Pabs = |P| > 0`, `Pm = P_m`,
`PPs = ε P_{P*}`, `PH = P_H = 0` at the main zero, `P0abs = |P₀|`, and the auxiliary masses are
`n⁰ = m + b(ε u₀ P* + v₀ H*)`, so that `P_{n⁰} = Pm + b u₀ PPs + b v₀ PH`. The hypothesis
`hsupp` is `sr2Rad_support` with `Q = P/|P|` (multiplied through by `|P|`). -/
theorem sr2Rad_support_scaled (G b s1 Pabs Pm PPs PH v0 u0 P0abs : ℝ)
    (hG : 0 < G) (hb : 0 < b) (hs1 : 0 < s1) (hP : 0 < Pabs) (hPH : PH = 0)
    (hsupp : Pm + b * u0 * PPs + b * v0 * PH ≤ Pabs * P0abs) :
    let t := -Pm / (G * b ^ 2)
    let r := Pabs / (s1 * b)
    let D := G / s1 ^ 2
    let z := PPs / (s1 * Pabs)
    let r0 := P0abs / (s1 * b)
    u0 * z - D * t / r ≤ r0 := by
  intro t r D z r0
  subst hPH
  have e : u0 * z - D * t / r = (Pm + b * u0 * PPs) / (Pabs * s1 * b) := by
    simp only [t, r, D, z]; field_simp; ring
  rw [e, show r0 = Pabs * P0abs / (Pabs * s1 * b) by simp only [r0]; field_simp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith


/-- **(9)** in normalised scalars: with `a = ε P_{P*}/(G b)` (the perpendicular equality of §3),
`D = G/s₁²`, `r = |P|/(s₁ b)`, `t = -P_m/(G b²)`, `z = ε P_{P*}/(s₁ |P|)`, radial stationarity
`|P|² = P_n = P_m + b u ε P_{P*} + b v P_H` with `P_H = 0`, and first variation `P_m ≤ 0`:
`D a = z r`, `D t = (u z - r) r`, `0 ≤ t` and `r ≤ u z`. -/
theorem sr2Rad_eq9 (G b s1 Pabs Pm PPs PH u v : ℝ)
    (hG : 0 < G) (hb : 0 < b) (hs1 : 0 < s1) (hP : 0 < Pabs) (hPH : PH = 0)
    (hPn : Pabs ^ 2 = Pm + b * u * PPs + b * v * PH) (hPm : Pm ≤ 0) :
    let a := PPs / (G * b)
    let t := -Pm / (G * b ^ 2)
    let r := Pabs / (s1 * b)
    let D := G / s1 ^ 2
    let z := PPs / (s1 * Pabs)
    D * a = z * r ∧ D * t = (u * z - r) * r ∧ 0 ≤ t ∧ r ≤ u * z := by
  intro a t r D z
  subst hPH
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have hDt : D * t = (u * z - r) * r := by
    simp only [D, t, z, r]; field_simp
    have : -Pm = b * u * PPs - Pabs ^ 2 := by linarith
    rw [this]
  refine ⟨by simp only [D, a, z, r]; field_simp, hDt, ht0, ?_⟩
  have hr0 : 0 < r := by positivity
  have : 0 ≤ (u * z - r) * r := by rw [← hDt]; positivity
  nlinarith

set_option maxHeartbeats 800000 in
/-- Inputs: (9) `D a = z r`,
`D t = (u z - r) r`, `0 < r ≤ u z`, `0 < z ≤ 1`; (10) `u₀ z - D t / r ≤ r₀ ≤ u₀ Z`; the basic bound
`a ≥ u f / D + b₂ t` from (4) retaining `t`; `Z < √f`; `ρ = u₀ / u_max`, `B₂ = b₂ u₀`,
`b ≤ (ρ + B₂)/2`, `b < 1` (`b ≥ 0`, `u_min ≥ 0` not needed). Outputs: `√f ≤ z`; `z_* := Z + (√f - Z)/(1 - b) ≤ z` (so
`z_* ≤ 1`, and `z_*²` may replace `f` in the angular estimate); and (11): for
`T = 1 - Z/z_*` and `0 ≤ b' ≤ B₂` with `b' T < 1`, `t ≥ u₀ T u_min f / (D (1 - b' T))`. -/
theorem sr2Rad_improve (D u umin umax u0 Z f z r a t r0 b2 b : ℝ)
    (hD : 0 < D) (hu : 0 < u) (humin : umin ≤ u) (humax : u ≤ umax)
    (hu0 : 0 < u0) (hZ0 : 0 < Z) (hf : 0 < f) (hZf : Z < Real.sqrt f)
    (hz0 : 0 < z) (hz1 : z ≤ 1) (hr0 : 0 < r) (hruz : r ≤ u * z)
    (h9a : D * a = z * r) (h9t : D * t = (u * z - r) * r)
    (h10l : u0 * z - D * t / r ≤ r0) (h10r : r0 ≤ u0 * Z)
    (hbasic : u * f / D + b2 * t ≤ a) (hb2 : 0 ≤ b2)
    (hbρ : b ≤ (u0 / umax + b2 * u0) / 2) (hb1 : b < 1) :
    Real.sqrt f ≤ z ∧ Z + (Real.sqrt f - Z) / (1 - b) ≤ z ∧
      Z + (Real.sqrt f - Z) / (1 - b) ≤ 1 ∧
      ∀ b' : ℝ, 0 ≤ b' → b' ≤ b2 * u0 →
        b' * (1 - Z / (Z + (Real.sqrt f - Z) / (1 - b))) < 1 →
        u0 * (1 - Z / (Z + (Real.sqrt f - Z) / (1 - b))) * umin * f /
          (D * (1 - b' * (1 - Z / (Z + (Real.sqrt f - Z) / (1 - b))))) ≤ t := by
  have humax0 : 0 < umax := lt_of_lt_of_le hu humax
  have hsf := Real.sq_sqrt hf.le
  have hsf0 := Real.sqrt_nonneg f
  set sf := Real.sqrt f
  -- t ≥ 0 and the basic bound in multiplied form
  have ht0 : 0 ≤ t := by
    have : 0 ≤ D * t := by rw [h9t]; exact mul_nonneg (by linarith) hr0.le
    exact (mul_nonneg_iff_of_pos_left hD).mp this
  have hDa : u * f + D * b2 * t ≤ D * a := by
    have := mul_le_mul_of_nonneg_left hbasic hD.le
    rw [mul_add, mul_div_cancel₀ _ hD.ne'] at this; linarith
  have ha0 : 0 < D * a := by nlinarith [mul_nonneg (mul_nonneg hD.le hb2) ht0, mul_pos hu hf]
  -- √f ≤ z
  have hzf : f ≤ z ^ 2 := by
    have h1 : D * a ≤ u * z ^ 2 := by rw [h9a]; nlinarith
    nlinarith [mul_nonneg (mul_nonneg hD.le hb2) ht0]
  have hsz : sf ≤ z := by
    rw [show sf = Real.sqrt f from rfl]
    calc Real.sqrt f ≤ Real.sqrt (z ^ 2) := Real.sqrt_le_sqrt hzf
      _ = z := Real.sqrt_sq hz0.le
  have hzZ : 0 < z - Z := by linarith
  -- r ≤ u z - u₀ (z - Z)
  have hDtr : D * t / r = u * z - r := by rw [h9t]; field_simp
  have hr_le : r ≤ u * z - u0 * (z - Z) := by rw [hDtr] at h10l; linarith
  -- ρ u ≤ u₀
  have hρ : u0 / umax * u ≤ u0 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ humax0]; nlinarith
  set ρ := u0 / umax
  have hρ0 : 0 ≤ ρ := div_nonneg hu0.le humax0.le
  set X1 := z - ρ * (z - Z)
  set X2 := z - b2 * u0 * (z - Z)
  have hX1 : D * a ≤ u * z * X1 := by
    rw [h9a]
    have : r ≤ u * X1 := by simp only [X1]; nlinarith
    nlinarith
  have htz : u0 * (z - Z) * (D * a) ≤ z * (D * t) := by
    rw [h9a, h9t]
    have : u0 * (z - Z) ≤ u * z - r := by linarith
    nlinarith
  have hX2 : u * f * z ≤ D * a * X2 := by
    simp only [X2]
    have : b2 * u0 * (z - Z) * (D * a) ≤ b2 * (z * (D * t)) := by
      have := mul_le_mul_of_nonneg_left htz hb2; nlinarith
    nlinarith
  have hX2pos : 0 < X2 := by
    by_contra hc; rw [not_lt] at hc
    nlinarith [mul_pos (mul_pos hu hf) hz0, mul_nonpos_of_nonneg_of_nonpos ha0.le hc]
  have hX1pos : 0 < X1 := by
    by_contra hc; rw [not_lt] at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hu hz0).le hc]
  have hprod : f ≤ X1 * X2 := by
    have h1 : u * f * z ≤ u * z * X1 * X2 := by nlinarith [mul_le_mul_of_nonneg_right hX1 hX2pos.le]
    have huz : 0 < u * z := mul_pos hu hz0
    nlinarith
  have hamgm : sf ≤ z - (ρ + b2 * u0) / 2 * (z - Z) := by
    have h1 : sf ^ 2 ≤ ((X1 + X2) / 2) ^ 2 := by nlinarith [sq_nonneg (X1 - X2)]
    have h2 : sf ≤ (X1 + X2) / 2 := (sq_le_sq₀ hsf0 (by linarith)).mp h1
    simp only [X1, X2] at h2; linarith
  have hzb : sf ≤ z - b * (z - Z) := by nlinarith
  have hb1' : 0 < 1 - b := by linarith
  have hzstar : Z + (sf - Z) / (1 - b) ≤ z := by
    have : (sf - Z) / (1 - b) ≤ z - Z := by
      rw [div_le_iff₀ hb1']; nlinarith
    linarith
  refine ⟨hsz, hzstar, hzstar.trans hz1, fun b' hb'0 hb'B hb'T => ?_⟩
  set zs := Z + (sf - Z) / (1 - b)
  have hzs : Z < zs := by
    have : 0 < (sf - Z) / (1 - b) := div_pos (by linarith) hb1'
    simp only [zs]; linarith
  have hzs0 : 0 < zs := by linarith
  set T := 1 - Z / zs
  have hT0 : 0 ≤ T := by
    simp only [T]; rw [sub_nonneg, div_le_one hzs0]; linarith
  have hTz : T * z ≤ z - Z := by
    have hZz : Z ≤ Z / zs * z := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hzs0]
      exact mul_le_mul_of_nonneg_left hzstar hZ0.le
    simp only [T]; rw [sub_mul, one_mul]; linarith
  -- D t ≥ u₀ T (D a)
  have hDtT : u0 * T * (D * a) ≤ D * t := by
    have h1 : z * (u0 * T * (D * a)) ≤ z * (D * t) := by
      calc z * (u0 * T * (D * a)) = (T * z) * (u0 * (D * a)) := by ring
        _ ≤ (z - Z) * (u0 * (D * a)) :=
            mul_le_mul_of_nonneg_right hTz (mul_nonneg hu0.le ha0.le)
        _ = u0 * (z - Z) * (D * a) := by ring
        _ ≤ z * (D * t) := htz
    exact le_of_mul_le_mul_left h1 hz0
  have hkey : u0 * T * umin * f ≤ D * t * (1 - b' * T) := by
    have h1 : u0 * T * (u * f + D * b2 * t) ≤ u0 * T * (D * a) :=
      mul_le_mul_of_nonneg_left hDa (mul_nonneg hu0.le hT0)
    have h2 : D * t * (b' * T) ≤ D * t * (b2 * u0 * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb'B hT0) (mul_nonneg hD.le ht0)
    have h3 : (u0 * T * f) * umin ≤ (u0 * T * f) * u :=
      mul_le_mul_of_nonneg_left humin (mul_nonneg (mul_nonneg hu0.le hT0) hf.le)
    linarith
  have hden : 0 < D * (1 - b' * T) := mul_pos hD (by linarith)
  rw [div_le_iff₀ hden]; linarith

end Sr2Radial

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
# W21 interval soundness, part B: `boosted` (radial credit, ModSr2CapIvBRad)
-/

namespace APSPResearch
namespace Modular

open SrIval Sr2Cap

section Sr2IvBRad

/-- Common scalar consequences of (9), (10) and the basic bound. -/
theorem sr2IvB_rad_core {D u U0 Z f z r a t r0 b2 : ℝ} (hD : 0 < D) (hu : 0 < u) (_hU0 : 0 < U0)
    (hf : 0 < f) (hz0 : 0 < z) (hr0 : 0 < r) (hruz : r ≤ u * z)
    (h9a : D * a = z * r) (h9t : D * t = (u * z - r) * r) (h10l : U0 * z - D * t / r ≤ r0)
    (h10r : r0 ≤ U0 * Z) (hbasic : u * f / D + b2 * t ≤ a) (hb2 : 0 ≤ b2) :
    0 ≤ t ∧ f ≤ z ^ 2 ∧ U0 * (z - Z) * (D * a) ≤ z * (D * t) ∧
    u * f + D * b2 * t ≤ D * a ∧ 0 < z - b2 * U0 * (z - Z) := by
  have ht0 : 0 ≤ t := by
    have : 0 ≤ D * t := by rw [h9t]; exact mul_nonneg (by linarith) hr0.le
    exact (mul_nonneg_iff_of_pos_left hD).mp this
  have hDa : u * f + D * b2 * t ≤ D * a := by
    have := mul_le_mul_of_nonneg_left hbasic hD.le
    rw [mul_add, mul_div_cancel₀ _ hD.ne'] at this; linarith
  have ha0 : 0 < D * a := by nlinarith [mul_nonneg (mul_nonneg hD.le hb2) ht0, mul_pos hu hf]
  have hzf : f ≤ z ^ 2 := by
    have h1 : D * a ≤ u * z ^ 2 := by rw [h9a]; nlinarith
    nlinarith [mul_nonneg (mul_nonneg hD.le hb2) ht0]
  have hDtr : D * t / r = u * z - r := by rw [h9t]; field_simp
  have htz : U0 * (z - Z) * (D * a) ≤ z * (D * t) := by
    rw [h9a, h9t]
    have : U0 * (z - Z) ≤ u * z - r := by rw [hDtr] at h10l; linarith
    nlinarith
  have hX2 : u * f * z ≤ D * a * (z - b2 * U0 * (z - Z)) := by
    have : b2 * U0 * (z - Z) * (D * a) ≤ b2 * (z * (D * t)) := by
      have := mul_le_mul_of_nonneg_left htz hb2; nlinarith
    nlinarith
  have hX2pos : 0 < z - b2 * U0 * (z - Z) := by
    by_contra hc; rw [not_lt] at hc
    nlinarith [mul_pos (mul_pos hu hf) hz0, mul_nonpos_of_nonneg_of_nonpos ha0.le hc]
  exact ⟨ht0, hzf, htz, hDa, hX2pos⟩

/-- The credit bound (11) for any `0 ≤ T' ≤ 1 − Z/z`, `b' ≤ b₂U₀` (multiplied form). -/
theorem sr2IvB_rad_credit {D u umin U0 Z f z r a t r0 b2 T' b' : ℝ} (hD : 0 < D) (hu : 0 < u)
    (hU0 : 0 < U0) (hf : 0 < f) (hz0 : 0 < z) (hr0 : 0 < r) (hruz : r ≤ u * z)
    (h9a : D * a = z * r) (h9t : D * t = (u * z - r) * r) (h10l : U0 * z - D * t / r ≤ r0)
    (h10r : r0 ≤ U0 * Z) (hbasic : u * f / D + b2 * t ≤ a) (hb2 : 0 ≤ b2) (humin : umin ≤ u)
    (hT0 : 0 ≤ T') (hTz : T' * z ≤ z - Z) (hb' : b' ≤ b2 * U0) :
    U0 * T' * umin * f ≤ D * t * (1 - b' * T') := by
  obtain ⟨ht0, -, htz, hDa, -⟩ :=
    sr2IvB_rad_core hD hu hU0 hf hz0 hr0 hruz h9a h9t h10l h10r hbasic hb2
  have ha0 : 0 ≤ D * a := by nlinarith [mul_nonneg (mul_nonneg hD.le hb2) ht0, mul_pos hu hf]
  have hDtT : U0 * T' * (D * a) ≤ D * t := by
    have h1 : z * (U0 * T' * (D * a)) ≤ z * (D * t) := by
      calc z * (U0 * T' * (D * a)) = (T' * z) * (U0 * (D * a)) := by ring
        _ ≤ (z - Z) * (U0 * (D * a)) := mul_le_mul_of_nonneg_right hTz (mul_nonneg hU0.le ha0)
        _ = U0 * (z - Z) * (D * a) := by ring
        _ ≤ z * (D * t) := htz
    exact le_of_mul_le_mul_left h1 hz0
  have h1 : U0 * T' * (u * f + D * b2 * t) ≤ U0 * T' * (D * a) :=
    mul_le_mul_of_nonneg_left hDa (mul_nonneg hU0.le hT0)
  have h2 : D * t * (b' * T') ≤ D * t * (b2 * U0 * T') :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' hT0) (mul_nonneg hD.le ht0)
  have h3 : (U0 * T' * f) * umin ≤ (U0 * T' * f) * u :=
    mul_le_mul_of_nonneg_left humin (mul_nonneg (mul_nonneg hU0.le hT0) hf.le)
  nlinarith

theorem sr2IvB_hb_eq (p : Path) (gamma : SrIval) :
    posMaxL [sub (mul gamma p.H.i0) p.P.i0, sub (mul gamma p.H.i1) p.P.i1,
      sub (mul gamma p.H.i2) p.P.i2] = sr2IvB_hb p gamma := by
  simp only [sr2IvB_hb, posMaxL, sub, neg, List.foldl_cons, List.foldl_nil, neg_sub]

/-- The rates at the two ends of a passing main `horizontal`. -/
theorem sr2IvB_horizontal_rates {p : Path} {lo hi gamma f : SrIval} (haux : p.aux = none)
    (h : p.horizontal [lo, hi] gamma = some f) :
    0 < (p.rate lo).lo ∧ 0 < (p.rate hi).lo ∧ f.lo = f.hi := by
  rw [sr2IvB_horizontal_eq _ _ _ haux] at h
  obtain ⟨ls, hls, hf⟩ := Option.bind_eq_some_iff.mp h
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at hls
  obtain ⟨l1, hl1, _, ⟨l2, hl2, _, rfl, rfl⟩, rfl⟩ := hls
  have pos : ∀ {V l : SrIval}, sr2IvB_loss p (sr2IvB_hb p gamma) gamma V = some l →
      0 < (p.rate V).lo := by
    intro V l hl
    unfold sr2IvB_loss at hl
    by_contra hc
    simp [SrIval.div, hc] at hl
  refine ⟨pos hl1, pos hl2, ?_⟩
  rw [← Option.some.inj hf]; rfl

theorem sr2IvB_affine_min {a b v w c m : ℝ} (ha : m ≤ a + b * v) (hb : m ≤ a + b * w)
    (hc0 : v ≤ c) (hc1 : c ≤ w) : m ≤ a + b * c := by
  rcases le_total 0 b with h | h
  · nlinarith
  · nlinarith

theorem sr2IvB_boosted {p g : Path} {lI hI gamma limit f f' cr : SrIval} (haux : p.aux = none)
    (hlim : g.aux = some limit) (hf : p.horizontal [lI, hI] gamma = some f)
    (h : p.boosted g [lI, hI] gamma = some (f', cr))
    (u0 lam : ℝ) (hu0 : p.step.mem u0) (hlam : p.slope.mem lam)
    (U0 Z D : ℝ) (hU0 : g.step.mem U0) (hU0lo : 0 ≤ g.step.lo) (hU0p : 0 < U0)
    (hZ : limit.mem Z) (hZ0 : 0 < Z) (hL : p.box.L.mem D) (hD : 0 < D)
    (w1 w2 v : ℝ) (hw1 : lI.mem w1) (hw2 : hI.mem w2) (hv1 : w1 ≤ v) (hv2 : v ≤ w2)
    (z r a t r0 : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) (hr0 : 0 < r) (hruz : r ≤ (u0 + lam * v) * z)
    (h9a : D * a = z * r) (h9t : D * t = ((u0 + lam * v) * z - r) * r)
    (h10l : U0 * z - D * t / r ≤ r0) (h10r : r0 ≤ U0 * Z)
    (hbasic : (u0 + lam * v) * f.loVal / D + (sr2IvB_hb p gamma).loVal * t ≤ a) :
    f'.loVal ≤ z ^ 2 ∧ cr.loVal ≤ t := by
  have hT := sr2IvB_T
  obtain ⟨hr1, hr2, hfpt⟩ := sr2IvB_horizontal_rates haux hf
  set b2 := (sr2IvB_hb p gamma).loVal with hb2d
  have hb2 : 0 ≤ b2 := sr2IvB_posMaxL_nonneg _
  set u := u0 + lam * v with hud
  -- rates and `u`
  have hR1 := mem_add hu0 (mem_mul hw1 hlam)
  have hR2 := mem_add hu0 (mem_mul hw2 hlam)
  have e1 : u0 + w1 * lam = u0 + lam * w1 := by ring
  have e2 : u0 + w2 * lam = u0 + lam * w2 := by ring
  rw [e1] at hR1; rw [e2] at hR2
  have hu1 := pos_of_lo_pos hR1 hr1
  have hu2 := pos_of_lo_pos hR2 hr2
  have hu : 0 < u := sr2IvB_affine_pos hu1 hu2 hv1 hv2
  have ht0 : 0 ≤ t := by
    have : 0 ≤ D * t := by rw [h9t]; exact mul_nonneg (by linarith) hr0.le
    exact (mul_nonneg_iff_of_pos_left hD).mp this
  have hfm : f.mem f.loVal := sr2IvB_mem_loVal hfpt
  set fv := f.loVal with hfv
  -- unfold `boosted`
  simp only [Path.boosted, hlim, hf, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
  rw [sr2IvB_hb_eq] at h
  simp only [List.map_cons, List.map_nil, List.headD_cons, List.foldl_cons, List.foldl_nil,
    min_self, max_self] at h
  split at h
  · -- no boost
    rename_i c1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨?_, by simp [loVal, ofI]; exact ht0⟩
    rcases le_or_gt fv 0 with hf0 | hf0
    · exact hf0.trans (sq_nonneg z)
    · exact (sr2IvB_rad_core hD hu hU0p hf0 hz0 hr0 hruz h9a h9t h10l h10r hbasic hb2).2.1
  rename_i c1
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at c1
  -- `Z < √f`
  have hZ2 : Z ^ 2 < fv := by
    have h1 := (mem_sq hZ).2
    have h2 : ((sq limit).hi : ℝ) < f.lo := by exact_mod_cast c1.1
    have h3 := sr2IvB_loVal_mul f
    rw [← hfv] at h3
    have h4 : (Z ^ 2) * (srTick : ℝ) < fv * srTick := by
      rw [h3]; exact lt_of_le_of_lt h1 h2
    exact lt_of_mul_lt_mul_right h4 hT.le
  have hf0 : 0 < fv := lt_of_le_of_lt (sq_nonneg Z) hZ2
  have hZf : Z < Real.sqrt fv := by
    rw [Real.lt_sqrt hZ0.le]; exact hZ2
  obtain ⟨rt, hrt, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  have hrt' := (mem_sqrt hfm hrt).2
  have hroot : (lower rt).loVal ≤ Real.sqrt fv := sr2IvB_lower_le hrt'
  -- `u_max`
  set hi := max (p.rate lI).hi (p.rate hI).hi with hhi
  set umax := (pt hi).loVal with humaxd
  have humax : u ≤ umax := by
    have a1 : u0 + lam * w1 ≤ umax := sr2IvB_le_of_tick hR1.2
      (by rw [sr2IvB_loVal_mul]; exact_mod_cast le_max_left _ _)
    have a2 : u0 + lam * w2 ≤ umax := sr2IvB_le_of_tick hR2.2
      (by rw [sr2IvB_loVal_mul]; exact_mod_cast le_max_right _ _)
    have := sr2IvB_affine_min (m := -umax) (a := -u0) (b := -lam) (by linarith) (by linarith)
      hv1 hv2
    rw [hud]; linarith
  obtain ⟨humax0, hq'⟩ := mem_div hU0 (sr2IvB_mem_loVal rfl) hq
  -- `B ∋ U₀ b₂`
  set BI := mul g.step (sr2IvB_hb p gamma) with hBI
  have hBm : BI.mem (U0 * b2) := mem_mul hU0 (sr2IvB_mem_loVal rfl)
  set bI := lower (divN (add BI q) 2) with hbI
  set bv := bI.loVal with hbv
  have hbvle : bv ≤ (U0 / umax + b2 * U0) / 2 := by
    have := sr2IvB_lower_le (sr2IvB_mem_divN (b := 2) (by norm_num) (mem_add hBm hq'))
    push_cast at this
    rw [← hbv] at this
    linarith
  have impr := fun (b : ℝ) (hbρ : b ≤ (U0 / umax + b2 * U0) / 2) (hb1 : b < 1) =>
    sr2Rad_improve D u u umax U0 Z fv z r a t r0 b2 b hD hu le_rfl humax hU0p hZ0 hf0 hZf hz0 hz1
      hr0 hruz h9a h9t h10l h10r hbasic hb2 hbρ hb1
  split at h
  · -- `b ≥ 1`: excluded
    rename_i c2
    exfalso
    have hb1 : 1 ≤ bv := by
      have h1 : ((srTick : ℤ) : ℝ) ≤ (bI.lo : ℝ) := Int.cast_le.mpr c2
      have h2 := sr2IvB_loVal_mul bI
      rw [← hbv] at h2
      have h3 : 1 * (srTick : ℝ) ≤ bv * srTick := by rw [one_mul, h2]; exact h1
      exact le_of_mul_le_mul_right h3 hT
    have hs : 0 < Real.sqrt fv - Z := by linarith
    have := (impr (1 - (Real.sqrt fv - Z) / 2) (by linarith) (by linarith)).2.1
    have e : (Real.sqrt fv - Z) / (1 - (1 - (Real.sqrt fv - Z) / 2)) = 2 := by
      rw [show 1 - (1 - (Real.sqrt fv - Z) / 2) = (Real.sqrt fv - Z) / 2 by ring]
      field_simp [hs.ne']
    rw [e] at this
    linarith
  rename_i c2
  obtain ⟨zq, hzq, h⟩ := Option.bind_eq_some_iff.mp h
  have hbm : bI.mem bv := sr2IvB_mem_loVal rfl
  obtain ⟨hden1, hzq'⟩ := mem_div (mem_sub (sr2IvB_lower_mem rt) hZ) (sr2IvB_mem_isub 1 hbm) hzq
  push_cast at hden1 hzq'
  set zI := lower (add limit zq) with hzI
  set zc := zI.loVal with hzc
  have hzc_le : zc ≤ z := by
    have h1 : zc ≤ Z + ((lower rt).loVal - Z) / (1 - bv) := sr2IvB_lower_le (mem_add hZ hzq')
    have h2 : ((lower rt).loVal - Z) / (1 - bv) ≤ (Real.sqrt fv - Z) / (1 - bv) :=
      div_le_div_of_nonneg_right (by linarith) hden1.le
    have h3 := (impr bv hbvle (by linarith)).2.1
    linarith
  split at h
  · rename_i c3
    exfalso
    have : 1 < zc := by
      have h1 : ((srTick : ℤ) : ℝ) < (zI.lo : ℝ) := Int.cast_lt.mpr c3
      have h2 := sr2IvB_loVal_mul zI
      rw [← hzc] at h2
      have h3 : 1 * (srTick : ℝ) < zc * srTick := by rw [one_mul, h2]; exact h1
      exact lt_of_mul_lt_mul_right h3 hT.le
    linarith
  obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
  have hzm : zI.mem zc := sr2IvB_mem_loVal rfl
  obtain ⟨hzc0, hw'⟩ := mem_div hZ hzm hw
  set rI := lower (isub 1 w) with hrI
  set Tv := rI.loVal with hTv
  have hTv : Tv ≤ 1 - Z / zc := by
    have := sr2IvB_lower_le (sr2IvB_mem_isub 1 hw'); push_cast at this; exact this
  have hTz : Tv * z ≤ z - Z := by
    have h1 : Z / zc * z ≥ Z := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hzc0]
      exact mul_le_mul_of_nonneg_left hzc_le hZ0.le
    have := mul_le_mul_of_nonneg_right hTv hz0.le
    have e : (1 - Z / zc) * z = z - Z / zc * z := by ring
    linarith
  have hrm : rI.mem Tv := sr2IvB_mem_loVal rfl
  -- `b' = B.lo`
  set Bv := (lower BI).loVal with hBv
  have hBvle : Bv ≤ b2 * U0 := by have := sr2IvB_lower_le hBm; linarith
  have hBv0 : 0 ≤ Bv := by
    have hlo1 : 0 ≤ (sr2IvB_hb p gamma).lo := by
      have := sr2IvB_posMaxL_nonneg [neg (sub p.P.i0 (mul gamma p.H.i0)),
        neg (sub p.P.i1 (mul gamma p.H.i1)), neg (sub p.P.i2 (mul gamma p.H.i2))]
      have h3 := sr2IvB_loVal_mul (sr2IvB_hb p gamma)
      have : (0 : ℝ) ≤ (sr2IvB_hb p gamma).lo := by
        rw [← h3]; exact mul_nonneg this hT.le
      exact_mod_cast this
    have : 0 ≤ BI.lo := by
      rw [hBI]; unfold SrIval.mul
      rw [if_pos ⟨hU0lo, hlo1⟩]
      exact Int.ediv_nonneg (mul_nonneg hU0lo hlo1) srTick_pos.le
    exact div_nonneg (by exact_mod_cast this) hT.le
  have hBm' : (lower BI).mem Bv := sr2IvB_lower_mem _
  have hcore := sr2IvB_rad_core hD hu hU0p hf0 hz0 hr0 hruz h9a h9t h10l h10r hbasic hb2
  have hprod : Bv * Tv < 1 := by
    rcases le_or_gt Tv 0 with h0 | h0
    · have := mul_nonpos_of_nonneg_of_nonpos hBv0 h0
      linarith
    · have h1 : Bv * Tv ≤ b2 * U0 * Tv := mul_le_mul_of_nonneg_right hBvle h0.le
      have h2 : b2 * U0 * (Tv * z) ≤ b2 * U0 * (z - Z) :=
        mul_le_mul_of_nonneg_left hTz (mul_nonneg hb2 hU0p.le)
      have h3 := hcore.2.2.2.2
      have h4 : (b2 * U0 * Tv) * z < 1 * z := by
        have e : (b2 * U0 * Tv) * z = b2 * U0 * (Tv * z) := by ring
        rw [e]; linarith
      have h5 : b2 * U0 * Tv < 1 := lt_of_mul_lt_mul_right h4 hz0.le
      linarith
  have hpm := sr2IvB_mem_isub 1 (mem_mul hBm' hrm)
  push_cast at hpm
  split at h
  · rename_i c4
    exfalso
    have h1 : ((isub 1 (mul (lower BI) rI)).hi : ℝ) ≤ ((0:ℤ):ℝ) := Int.cast_le.mpr c4
    have h2 := hpm.2
    have h3 := mul_pos (by linarith : (0 : ℝ) < 1 - Bv * Tv) hT
    push_cast at h1
    linarith
  obtain ⟨cq, hcq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  -- `u_min`
  set lo := min (p.rate lI).lo (p.rate hI).lo with hlo
  set umin := (pt lo).loVal with humind
  have humin : umin ≤ u := by
    have a1 : umin ≤ u0 + lam * w1 := sr2IvB_le_of_tick
      (by rw [sr2IvB_loVal_mul]; exact_mod_cast min_le_left _ _) hR1.1
    have a2 : umin ≤ u0 + lam * w2 := sr2IvB_le_of_tick
      (by rw [sr2IvB_loVal_mul]; exact_mod_cast min_le_right _ _) hR2.1
    exact sr2IvB_affine_min a1 a2 hv1 hv2
  have humin0 : 0 < umin := div_pos (by exact_mod_cast lt_min hr1 hr2) hT
  refine ⟨?_, ?_⟩
  · have h1 := sr2IvB_lower_le (mem_sq hzm)
    have h2 : zc ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hzc0.le hzc_le 2
    linarith
  · -- the credit
    have hnum := mem_mul (mem_mul (mem_mul hU0 hrm) (sr2IvB_mem_loVal (rfl : (pt lo).lo = (pt lo).hi)))
      hfm
    split at hcq
    · rename_i c5
      obtain ⟨hDd, hcq'⟩ := mem_div hnum (mem_mul hL (sr2IvB_mem_ofI 1)) hcq
      push_cast at hDd hcq'
      have hc := sr2IvB_lower_le hcq'
      rcases le_or_gt Tv 0 with h0 | h0
      · have : U0 * Tv * umin * fv ≤ 0 := by
          have := mul_nonneg (mul_nonneg hU0p.le humin0.le) hf0.le
          have e : U0 * Tv * umin * fv = (U0 * umin * fv) * Tv := by ring
          rw [e]; exact mul_nonpos_of_nonneg_of_nonpos this h0
        have : U0 * Tv * umin * fv / (D * 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hDd.le
        linarith
      · have hk := sr2IvB_rad_credit (b' := 0) hD hu hU0p hf0 hz0 hr0 hruz h9a h9t h10l h10r
          hbasic hb2 humin h0.le hTz (by positivity)
        have : U0 * Tv * umin * fv / (D * 1) ≤ t := by
          rw [div_le_iff₀ hDd]; linarith
        linarith
    · rename_i c5
      obtain ⟨hDd, hcq'⟩ := mem_div hnum (mem_mul hL hpm) hcq
      have hc := sr2IvB_lower_le hcq'
      rcases le_or_gt Tv 0 with h0 | h0
      · have : U0 * Tv * umin * fv ≤ 0 := by
          have := mul_nonneg (mul_nonneg hU0p.le humin0.le) hf0.le
          have e : U0 * Tv * umin * fv = (U0 * umin * fv) * Tv := by ring
          rw [e]; exact mul_nonpos_of_nonneg_of_nonpos this h0
        have : U0 * Tv * umin * fv / (D * (1 - Bv * Tv)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg this hDd.le
        linarith
      · have hk := sr2IvB_rad_credit (b' := Bv) hD hu hU0p hf0 hz0 hr0 hruz h9a h9t h10l h10r
          hbasic hb2 humin h0.le hTz hBvle
        have : U0 * Tv * umin * fv / (D * (1 - Bv * Tv)) ≤ t := by
          rw [div_le_iff₀ hDd]; linarith
        linarith

end Sr2IvBRad

end Modular
end APSPResearch

end
end

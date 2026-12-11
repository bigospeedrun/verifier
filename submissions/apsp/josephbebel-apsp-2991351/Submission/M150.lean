import Submission.M100
import Submission.M129
import Submission.M131
import Submission.M133
import Submission.M137
import Submission.M145
import Submission.M147
import Submission.M149
import Submission.M4
import Submission.M89
import Submission.M90
import Submission.M92
import Submission.M93
import Submission.M94
import Submission.M98
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_SamplesP3Cap` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3 (`num`): `capHat`

Frame `[K, b, X, u, t, i, m, e, 2^(b+1), 2^b, N, m', s, D]`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3sCapPre : Stmt :=
  .set 9 (k 1) ;; Stmt.for 5 (v 1) (.set 9 (v 9 *' k 2)) ;;
  .set 8 (v 9 *' k 2) ;; .set 6 (v 9) ;; .set 7 (k 0)

def h2q3sCapRound (pDiv : ℕ) : Stmt :=
  .set 10 (v 6 *' (v 0 +' k 1) +' (v 0 -' k 1)) ;;
  .call pDiv [v 10, v 0, v 1 +' k 2] 11 ;;
  .ite (v 11 <' v 8) (.set 6 (v 11))
    (.call pDiv [v 11 +' k 1, k 2, v 1 +' k 2] 6 ;; .set 7 (v 7 +' k 1))

def h2q3sCapTail (pDiv : ℕ) : Stmt :=
  .ite (v 4 -' v 2 <' v 7 +' k 1) (.set 0 (v 9))
    (.set 12 (v 4 -' v 2 -' v 7) ;;
     .ite (v 1 +' k 2 <' v 12) (.set 12 (v 1 +' k 2)) .skip ;;
     .set 13 (k 1) ;; Stmt.for 5 (v 12) (.set 13 (v 13 *' k 2)) ;;
     .call pDiv [v 6 +' v 13 -' k 1, v 13, v 1 +' k 3 -' v 12] 0)

def h2q3sCapBody (pDiv : ℕ) : Stmt :=
  h2q3sCapPre ;; Stmt.for 5 (v 3) (h2q3sCapRound pDiv) ;; h2q3sCapTail pDiv

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A call of `div` as an `IMeets`. -/
theorem h2q3sDiv_imeets {pDiv N D m : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim) (hD : 1 ≤ D)
    (hP : P[pDiv]? = some h2q3sDivBody) (hN : N < D*2^m)
    (hw : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word) :
    IMeets lim P pDiv (d+1) [(N : ℤ), (D : ℤ), (m : ℤ)] μ r (40*(m+1))
      (fun ret μ' r' => ret = ((N / D : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  refine ⟨_, hP, ?_⟩
  refine (h2q3sDiv_iends (P := P) (d := d+1) (σ := ⟨frame [(N : ℤ), (D : ℤ), (m : ℤ)], μ⟩)
    (r := r) (N := N) (D := D) (m := m) hS hD hN hw hm (by simp [frame]) (by simp [frame])
    (by simp [frame])).mono le_rfl ?_
  rintro σ1 r1 ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

theorem h2q3sCapPow_iends {σ : State} {r : Set ℤ} {b : ℕ} (hS : Std lim)
    (hw : (((2^b : ℕ)) : ℤ) ≤ lim.word) (hb : (b : ℤ) ≤ lim.word)
    (l1 : σ.loc 1 = b) (l9 : σ.loc 9 = 1) :
    IEnds lim P d (Stmt.for 5 (v 1) (.set 9 (v 9 *' k 2))) σ r (12*b+6) fun σ' r' =>
      σ'.loc 9 = ((2^b : ℕ) : ℤ) ∧ (∀ y, y ≠ 5 → y ≠ 9 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  refine IEnds.for (i := 5) (hi := v 1)
    (fun j σ' r' => σ'.loc 1 = b ∧ σ'.loc 9 = ((2^j : ℕ) : ℤ) ∧
      (∀ y, y ≠ 5 → y ≠ 9 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) b 4
    ⟨by simpa using l1, by simpa using l9, fun y h5 h9 => by simp [Function.update_apply, h5],
      rfl, rfl⟩ ?_ ?_ ?_ hb (by simp [Expr.cost] <;> omega)
  · rintro j σ' r' hj hc ⟨a1, a9, af, am, rfl⟩
    have h5 : 2^(j+1) ≤ 2^b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5w : ((2^(j+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hw
    have hsafe : (v 9 *' k 2).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, a9]
      refine ⟨trivial, by omega, ?_⟩
      have : ((2^j : ℕ) : ℤ) * ((2 : ℕ) : ℤ) = ((2^(j+1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact h5w
    refine IEnds.set hsafe (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [hc], by simp [a1], ?_, fun y h5 h9 => ?_, by simpa using am, rfl⟩
    · simp [Expr.val, Op.eval, a9, pow_succ]
    · simp [Function.update_apply, h5, h9, af y h5 h9]
  · rintro σ' r' hc ⟨a1, a9, af, am, rfl⟩
    exact ⟨a9, af, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a1, -, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a1, reads_reg rfl⟩

theorem h2q3sCapPre_iends {σ : State} {r : Set ℤ} {b : ℕ} (hS : Std lim)
    (hw : (((2^(b+1) : ℕ)) : ℤ) ≤ lim.word) (hb : (b : ℤ) ≤ lim.word) (l1 : σ.loc 1 = b) :
    IEnds lim P d h2q3sCapPre σ r (12*b+20) fun σ' r' =>
      σ'.loc 9 = ((2^b : ℕ) : ℤ) ∧ σ'.loc 8 = ((2^(b+1) : ℕ) : ℤ) ∧ σ'.loc 6 = ((2^b : ℕ) : ℤ) ∧
      σ'.loc 7 = 0 ∧ (∀ y, y < 5 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have h5 : 2^b ≤ 2^(b+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw0 : (((2^b : ℕ)) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hw
  unfold h2q3sCapPre
  refine IEnds.setAtThen' 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.seq (12*b+6) (h2q3sCapPow_iends (σ := ⟨Function.update σ.loc 9 1, σ.mem⟩) (r := r)
    hS hw0 hb (by simp [l1]) (by simp)) ?_ (by simp only [Expr.cost]; omega)
  rintro σ1 r1 ⟨c9, cf, cm, rfl⟩
  have h2w : ((2^(b+1) : ℕ) : ℤ) = ((2^b : ℕ) : ℤ) * 2 := by push_cast; ring
  have h2w' : ((2^b : ℕ) : ℤ) * ((2 : ℕ) : ℤ) = ((2^(b+1) : ℕ) : ℤ) := by push_cast; ring
  refine IEnds.setAtThen' ((2^(b+1) : ℕ) : ℤ) ?_ (by simp [Expr.val, c9, h2w]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, c9]
    refine ⟨trivial, by omega, ?_⟩
    rw [h2w', abs_of_nonneg (Int.natCast_nonneg _)]; exact hw
  refine IEnds.setAtThen' ((2^b : ℕ) : ℤ) (by simp [Expr.Safe])
    (by simp [Expr.val, c9]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.set (by simp [Expr.Safe] <;> omega) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨by simp [c9], by simp, by simp, by simp, fun y hy => ?_, by simp [cm], rfl⟩
  simp [Function.update_apply, show y ≠ 7 by omega, show y ≠ 6 by omega, show y ≠ 8 by omega,
    show y ≠ 9 by omega, cf y (by omega) (by omega)]

set_option maxHeartbeats 3200000 in
theorem h2q3sCapRound_iends {σ : State} {r : Set ℤ} {K b j X u t pDiv : ℕ} (hS : Std lim)
    (hK : 1 ≤ K) (hj : j < u) (hP : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hw : (((2^(b+3)*(K+2)+u : ℕ)) : ℤ) ≤ lim.word)
    (a0 : σ.loc 0 = K) (a1 : σ.loc 1 = b) (a6 : σ.loc 6 = ((Greedy.powF K b j).1 : ℕ))
    (a7 : σ.loc 7 = ((Greedy.powF K b j).2 : ℕ)) (a8 : σ.loc 8 = ((2^(b+1) : ℕ) : ℤ)) :
    IEnds lim P d (h2q3sCapRound pDiv) σ r (80*b+280) fun σ' r' =>
      σ'.loc 6 = (((Greedy.powF K b (j+1)).1 : ℕ) : ℤ) ∧
      σ'.loc 7 = (((Greedy.powF K b (j+1)).2 : ℕ) : ℤ) ∧
      (∀ y, y ≠ 6 → y ≠ 7 → y ≠ 10 → y ≠ 11 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧
      r' = r := by
  have h100 := hS.const_le
  obtain ⟨hM1, hM2⟩ := h2q3s_powF_bd K b hK j
  set M := (Greedy.powF K b j).1 with hMdef
  set E := (Greedy.powF K b j).2 with hEdef
  have hb2 : 2^(b+2) ≥ 1 := Nat.one_le_two_pow
  have hKw : K*2^(b+2)*2 ≤ 2^(b+3)*(K+2) := by
    have : 2^(b+3) = 2^(b+2)*2 := by ring
    rw [this]; nlinarith
  have hWw : ((2*(K*2^(b+2)) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by nlinarith [hKw] : 2*(K*2^(b+2)) ≤ 2^(b+3)*(K+2)+u)) hw
  have hbw : ((b+2 : ℕ) : ℤ) ≤ lim.word := by
    have h1 : b+2 < 2^(b+2) := Nat.lt_two_pow_self
    have h2 : 2^(b+2) ≤ 2^(b+3)*(K+2) := by
      have : 2^(b+3) = 2^(b+2)*2 := by ring
      rw [this]; nlinarith
    exact le_trans (by exact_mod_cast (by omega : b+2 ≤ 2^(b+3)*(K+2)+u)) hw
  have h4w : ((2*(2*2^(b+2)) : ℕ) : ℤ) ≤ lim.word := by
    have h3 : 2^(b+3) = 2^(b+2)*2 := by ring
    have h : 2*(2*2^(b+2)) ≤ 2^(b+3)*(K+2)+u := by nlinarith
    exact le_trans (by exact_mod_cast h) hw
  have hN : M*(K+1)+(K-1) < K*2^(b+2) := by
    obtain ⟨k0, rfl⟩ : ∃ k0, K = k0+1 := ⟨K-1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h4 : 2^(b+2) = 2^(b+1)*2 := by ring
    rw [h4]
    nlinarith
  have hNw : ((M*(K+1)+(K-1) : ℕ) : ℤ) ≤ lim.word := by
    have h1 : ((M*(K+1)+(K-1) : ℕ) : ℤ) ≤ ((K*2^(b+2) : ℕ) : ℤ) := by exact_mod_cast hN.le
    have h2 : ((K*2^(b+2) : ℕ) : ℤ) ≤ ((2*(K*2^(b+2)) : ℕ) : ℤ) := by
      exact_mod_cast (by omega : K*2^(b+2) ≤ 2*(K*2^(b+2)))
    exact h1.trans (h2.trans hWw)
  have hKw0 : (K : ℤ) ≤ lim.word := by
    have h2 : ((K : ℕ) : ℤ) ≤ ((2*(K*2^(b+2)) : ℕ) : ℤ) := by
      exact_mod_cast (by nlinarith [Nat.one_le_two_pow (n := b+2)] : K ≤ 2*(K*2^(b+2)))
    exact h2.trans hWw
  have hbw2 : (b : ℤ) + 2 ≤ lim.word := by push_cast at hbw; exact hbw
  have hq2 : σ.loc 0 + 1 = ((K+1 : ℕ) : ℤ) := by rw [a0]; push_cast; ring
  have hq3 : σ.loc 0 - 1 = ((K-1 : ℕ) : ℤ) := by rw [a0]; push_cast [Nat.cast_sub hK]; ring
  have hq1 : σ.loc 6 * ((K+1 : ℕ) : ℤ) = ((M*(K+1) : ℕ) : ℤ) := by rw [a6]; push_cast; ring
  have hle1 : ((M*(K+1) : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hNw; exact_mod_cast Nat.le_add_right _ _
  have hle2 : ((K-1 : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hNw; exact_mod_cast Nat.le_add_left _ _
  have hle3 : ((K+1 : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hWw
    exact_mod_cast (by nlinarith [Nat.one_le_two_pow (n := b+2)] : K+1 ≤ 2*(K*2^(b+2)))
  unfold h2q3sCapRound
  refine IEnds.setAtThen' ((M*(K+1)+(K-1) : ℕ) : ℤ) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_one, hq2, hq3, hq1]
    refine ⟨⟨trivial, ⟨trivial, by omega, ?_⟩, ?_⟩, ⟨trivial, by omega, ?_⟩, ?_⟩
    all_goals first
      | (rw [abs_of_nonneg (by positivity)]; assumption)
      | (rw [← Nat.cast_add, abs_of_nonneg (by positivity)]; exact hNw)
  · simp only [Expr.val, Op.eval, Nat.cast_one, hq2, hq3, hq1]; push_cast; ring
  obtain ⟨σ1, h1⟩ : ∃ σ1 : State, σ1 = ⟨Function.update σ.loc 10 ((M*(K+1)+(K-1) : ℕ) : ℤ), σ.mem⟩ :=
    ⟨_, rfl⟩
  rw [← h1]
  have c0 : σ1.loc 0 = K := by simp [h1, a0]
  have c1 : σ1.loc 1 = b := by simp [h1, a1]
  have c6 : σ1.loc 6 = M := by simp [h1, a6]
  have c7 : σ1.loc 7 = E := by simp [h1, a7]
  have c8 : σ1.loc 8 = ((2^(b+1) : ℕ) : ℤ) := by simp [h1, a8]
  have c10 : σ1.loc 10 = ((M*(K+1)+(K-1) : ℕ) : ℤ) := by simp [h1]
  have hdiv := h2q3sDiv_imeets (P := P) (d := d) (pDiv := pDiv) (μ := σ1.mem) (r := r)
    (N := M*(K+1)+(K-1)) (D := K) (m := b+2) hS hK hP hN hWw hbw
  have hstep := h2q3s_powF_step K b j hK
  rw [← hMdef, ← hEdef] at hstep
  refine IEnds.seq (40*b+127) (Q₁ := fun σ2 r2 =>
    σ2.loc 11 = (((M*(K+1)+(K-1))/K : ℕ) : ℤ) ∧ (∀ y, y ≠ 11 → σ2.loc y = σ1.loc y) ∧
      σ2.mem = σ1.mem ∧ r2 = r) ?_ ?_ (by simp only [Expr.cost]; omega)
  · refine IEnds.call (x := 11) hdiv ?_ ?_ ?_ hd (by simp [Expr.cost]; omega) ?_
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · trivial
      · trivial
      · simp only [Expr.Safe, Expr.val, Op.eval, c1]
        refine ⟨trivial, by omega, ?_⟩
        have : ((b : ℤ)) + ((2 : ℕ) : ℤ) = ((b+2 : ℕ) : ℤ) := by push_cast; ring
        rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact hbw
    · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, c0, c1, c10]
      push_cast; rfl
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
    · intro ret μ' r'' ⟨h1', h2', h3'⟩
      refine ⟨by simp [h1'], fun y hy => by simp [Function.update_apply, hy], by simpa using h2', h3'⟩
  · rintro σ2 r2 ⟨q2, k2, m2, rfl⟩
    have hfr : ∀ y, y ≠ 10 → y ≠ 11 → σ2.loc y = σ.loc y := by
      intro y h10 h11; rw [k2 y h11]; simp [h1, Function.update_apply, h10]
    have d6 : σ2.loc 6 = M := by rw [k2 6 (by omega), c6]
    have d7 : σ2.loc 7 = E := by rw [k2 7 (by omega), c7]
    have d8 : σ2.loc 8 = ((2^(b+1) : ℕ) : ℤ) := by rw [k2 8 (by omega), c8]
    have d0 : σ2.loc 0 = K := by rw [k2 0 (by omega), c0]
    have d1 : σ2.loc 1 = b := by rw [k2 1 (by omega), c1]
    have hpos : 1 ≤ M := le_trans Nat.one_le_two_pow hM1
    have hmp := h2q3s_mp_le M K hpos hK
    have hp2 : 2^(b+2) = 2^(b+1)*2 := by ring
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost] <;> omega)
    · intro hc
      have hlt : (M*(K+1)+(K-1))/K < 2^(b+1) := by
        have := hc
        simp only [Cond.Holds, Expr.val, q2, d8] at this
        exact_mod_cast this
      refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
      rw [hstep, if_neg (by omega)]
      refine ⟨by simp [Expr.val, q2], by simp [d7], fun y h6 h7 h10 h11 => ?_, by simp [m2, h1], rfl⟩
      simp [Function.update_apply, h6, hfr y h10 h11]
    · intro hc
      have hge : 2^(b+1) ≤ (M*(K+1)+(K-1))/K := by
        by_contra hn; apply hc
        simp only [Cond.Holds, Expr.val, q2, d8]
        exact_mod_cast (by omega : (M*(K+1)+(K-1))/K < 2^(b+1))
      have hN2 : (M*(K+1)+(K-1))/K + 1 < 2*2^(b+2) := by omega
      have hdiv2 := h2q3sDiv_imeets (P := P) (d := d) (pDiv := pDiv) (μ := σ2.mem) (r := r2)
        (N := (M*(K+1)+(K-1))/K + 1) (D := 2) (m := b+2) hS (by omega) hP hN2 h4w hbw
      have hm' : (M*(K+1)+(K-1))/K ≤ 2*M := hmp
      refine IEnds.seq (40*b+129) (Q₁ := fun σ3 r3 =>
        σ3.loc 6 = ((((M*(K+1)+(K-1))/K+1)/2 : ℕ) : ℤ) ∧ (∀ y, y ≠ 6 → σ3.loc y = σ2.loc y) ∧
          σ3.mem = σ2.mem ∧ r3 = r2) ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
      · refine IEnds.call (x := 6) hdiv2 ?_ ?_ ?_ hd (by simp [Expr.cost]; omega) ?_
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · simp only [Expr.Safe, Expr.val, Op.eval, q2, Nat.cast_one]
            refine ⟨trivial, by omega, ?_⟩
            have : (((M*(K+1)+(K-1))/K : ℕ) : ℤ) + 1 = ((((M*(K+1)+(K-1))/K + 1 : ℕ)) : ℤ) := by
              push_cast; ring
            rw [this, abs_of_nonneg (Int.natCast_nonneg _)]
            refine le_trans (by exact_mod_cast (by omega : (M*(K+1)+(K-1))/K + 1 ≤ 2*(2*2^(b+2)))) h4w
          · simp only [Expr.Safe]; omega
          · simp only [Expr.Safe, Expr.val, Op.eval, d1]
            refine ⟨trivial, by omega, ?_⟩
            have : ((b : ℤ)) + ((2 : ℕ) : ℤ) = ((b+2 : ℕ) : ℤ) := by push_cast; ring
            rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact hbw
        · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, q2, d1, Nat.cast_one]
          push_cast; rfl
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
        · intro ret μ' r'' ⟨h1', h2', h3'⟩
          refine ⟨by simp [h1'], fun y hy => by simp [Function.update_apply, hy], by simpa using h2', h3'⟩
      · rintro σ3 r3 ⟨e6, k3, m3, rfl⟩
        have f7 : σ3.loc 7 = E := by rw [k3 7 (by omega), d7]
        refine IEnds.set (by
          have hEj := h2q3s_powF_e_le K b hK j
          have huw : (u : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : u ≤ 2^(b+3)*(K+2)+u)) hw
          simp only [Expr.Safe, Expr.val, Op.eval, f7, Nat.cast_one]
          refine ⟨trivial, by omega, ?_⟩
          rw [abs_le]; constructor <;> omega) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
        rw [hstep, if_pos hge]
        refine ⟨by simp [e6], by simp [Expr.val, f7], fun y h6 h7 h10 h11 => ?_, by simp [m3, m2, h1], rfl⟩
        simp [Function.update_apply, h6, h7, k3 y h6, hfr y h10 h11]

theorem h2q3sCapLoop_iends {σ : State} {r : Set ℤ} {K b X u t pDiv : ℕ} (hS : Std lim)
    (hK : 1 ≤ K) (hP : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hw : (((2^(b+3)*(K+2)+u : ℕ)) : ℤ) ≤ lim.word)
    (a0 : σ.loc 0 = K) (a1 : σ.loc 1 = b) (a3 : σ.loc 3 = u)
    (a6 : σ.loc 6 = ((2^b : ℕ) : ℤ)) (a7 : σ.loc 7 = 0) (a8 : σ.loc 8 = ((2^(b+1) : ℕ) : ℤ)) :
    IEnds lim P d (Stmt.for 5 (v 3) (h2q3sCapRound pDiv)) σ r (u*(80*b+288)+6) fun σ' r' =>
      σ'.loc 6 = (((Greedy.powF K b u).1 : ℕ) : ℤ) ∧ σ'.loc 7 = (((Greedy.powF K b u).2 : ℕ) : ℤ) ∧
      (∀ y, y ≠ 5 → y ≠ 6 → y ≠ 7 → y ≠ 10 → y ≠ 11 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have huw : (u : ℤ) ≤ lim.word := by
    have : ((u : ℕ) : ℤ) ≤ ((2^(b+3)*(K+2)+u : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left _ _
    exact le_trans this hw
  refine IEnds.for (i := 5) (hi := v 3)
    (fun j σ' r' => σ'.loc 0 = K ∧ σ'.loc 1 = b ∧ σ'.loc 3 = u ∧ σ'.loc 8 = ((2^(b+1) : ℕ) : ℤ) ∧
      σ'.loc 6 = (((Greedy.powF K b j).1 : ℕ) : ℤ) ∧ σ'.loc 7 = (((Greedy.powF K b j).2 : ℕ) : ℤ) ∧
      (∀ y, y ≠ 5 → y ≠ 6 → y ≠ 7 → y ≠ 10 → y ≠ 11 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r) u (80*b+280)
    ⟨by simpa using a0, by simpa using a1, by simpa using a3, by simpa using a8,
      by simpa [Greedy.powF] using a6, by simpa [Greedy.powF] using a7,
      fun y h5 h6 h7 h10 h11 => by simp [Function.update_apply, h5], rfl, rfl⟩ ?_ ?_ ?_ huw
    (le_of_eq (by simp only [Expr.cost]; ring))
  · rintro j σ' r' hj hc ⟨c0, c1, c3, c8, c6, c7, cf, cm, rfl⟩
    have key := h2q3sCapRound_iends (P := P) (d := d) (σ := σ') (r := r') (K := K) (b := b)
      (j := j) (X := X) (u := u) (t := t) (pDiv := pDiv) hS hK hj hP hd hw c0 c1 c6 c7 c8
    refine key.mono le_rfl ?_
    rintro σ'' r'' ⟨d6, d7, df, dm, rfl⟩
    refine ⟨by rw [df 5 (by omega) (by omega) (by omega) (by omega)]; simpa using hc,
      by simp [df 0 (by omega) (by omega) (by omega) (by omega), c0],
      by simp [df 1 (by omega) (by omega) (by omega) (by omega), c1],
      by simp [df 3 (by omega) (by omega) (by omega) (by omega), c3],
      by simp [df 8 (by omega) (by omega) (by omega) (by omega), c8],
      by simpa using d6, by simpa using d7, fun y h5 h6 h7 h10 h11 => ?_, by simp [dm, cm], rfl⟩
    simp [Function.update_apply, h5, df y h6 h7 h10 h11, cf y h5 h6 h7 h10 h11]
  · rintro σ' r' hc ⟨c0, c1, c3, c8, c6, c7, cf, cm, rfl⟩
    exact ⟨c6, c7, cf, cm, rfl⟩
  · rintro j σ' r' hj hc ⟨c0, c1, c3, -, -, -, -, cm, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using c3, reads_reg rfl⟩

theorem h2q3sCapD_iends {σ : State} {r : Set ℤ} {s : ℕ} (hS : Std lim)
    (hw : (((2^s : ℕ)) : ℤ) ≤ lim.word) (hs : (s : ℤ) ≤ lim.word)
    (l12 : σ.loc 12 = s) (l13 : σ.loc 13 = 1) :
    IEnds lim P d (Stmt.for 5 (v 12) (.set 13 (v 13 *' k 2))) σ r (12*s+6) fun σ' r' =>
      σ'.loc 13 = ((2^s : ℕ) : ℤ) ∧ (∀ y, y ≠ 5 → y ≠ 13 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  refine IEnds.for (i := 5) (hi := v 12)
    (fun j σ' r' => σ'.loc 12 = s ∧ σ'.loc 13 = ((2^j : ℕ) : ℤ) ∧
      (∀ y, y ≠ 5 → y ≠ 13 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) s 4
    ⟨by simpa using l12, by simpa using l13, fun y h5 h9 => by simp [Function.update_apply, h5],
      rfl, rfl⟩ ?_ ?_ ?_ hs (by simp [Expr.cost] <;> omega)
  · rintro j σ' r' hj hc ⟨a1, a9, af, am, rfl⟩
    have h5 : 2^(j+1) ≤ 2^s := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5w : ((2^(j+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hw
    have hsafe : (v 13 *' k 2).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, a9]
      refine ⟨trivial, by omega, ?_⟩
      have : ((2^j : ℕ) : ℤ) * ((2 : ℕ) : ℤ) = ((2^(j+1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact h5w
    refine IEnds.set hsafe (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [hc], by simp [a1], ?_, fun y h5 h9 => ?_, by simpa using am, rfl⟩
    · simp [Expr.val, Op.eval, a9, pow_succ]
    · simp [Function.update_apply, h5, h9, af y h5 h9]
  · rintro σ' r' hc ⟨a1, a9, af, am, rfl⟩
    exact ⟨a9, af, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a1, -, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a1, reads_reg rfl⟩

theorem h2q3sClamp_iends {σ : State} {r : Set ℤ} {b s : ℕ} (hS : Std lim)
    (hbw : (b : ℤ) + 3 ≤ lim.word) (l1 : σ.loc 1 = b) (l12 : σ.loc 12 = s) :
    IEnds lim P d (.ite (v 1 +' k 2 <' v 12) (.set 12 (v 1 +' k 2)) .skip) σ r 10 fun σ' r' =>
      σ'.loc 12 = ((min s (b+2) : ℕ) : ℤ) ∧ (∀ y, y ≠ 12 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hsafe : (v 1 +' k 2 <' v 12).Safe lim σ := by
    simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, l1]
    refine ⟨⟨trivial, by omega, ?_⟩, trivial⟩
    rw [abs_le]; constructor <;> omega
  refine IEnds.ite hsafe ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
  · intro hc
    have : b + 2 < s := by
      have := hc; simp [Cond.Holds, Expr.val, Op.eval, l1, l12] at this; exact_mod_cast this
    refine IEnds.set (by
      simp only [Expr.Safe, Expr.val, Op.eval, l1]
      refine ⟨trivial, by omega, ?_⟩
      rw [abs_le]; constructor <;> omega) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [Expr.val, Op.eval, l1, min_eq_right this.le], fun y hy => ?_, rfl, rfl⟩
    simp [Function.update_apply, hy]
  · intro hc
    have : s ≤ b + 2 := by
      by_contra hn; apply hc
      simp only [Cond.Holds, Expr.val, Op.eval, l1, l12]
      exact_mod_cast (by omega : b + 2 < s)
    exact IEnds.skip ⟨by simp [l12, min_eq_left this], fun _ _ => rfl, rfl, rfl⟩

set_option maxHeartbeats 3200000 in
theorem h2q3sCapTail_iends {σ : State} {r : Set ℤ} {K b X u t pDiv : ℕ} (hS : Std lim)
    (hK : 1 ≤ K) (hP : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hw : (((2^(b+3)*(K+2)+u : ℕ)) : ℤ) ≤ lim.word) (hXt : ((X+t : ℕ) : ℤ) ≤ lim.word)
    (a0 : σ.loc 0 = K) (a1 : σ.loc 1 = b) (a2 : σ.loc 2 = X) (a4 : σ.loc 4 = t)
    (a6 : σ.loc 6 = (((Greedy.powF K b u).1 : ℕ) : ℤ))
    (a7 : σ.loc 7 = (((Greedy.powF K b u).2 : ℕ) : ℤ)) (a9 : σ.loc 9 = ((2^b : ℕ) : ℤ)) :
    IEnds lim P d (h2q3sCapTail pDiv) σ r (60*b+200) fun σ' r' =>
      σ'.loc 0 = ((Greedy.capHat K b X u t : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  obtain ⟨hM1, hM2⟩ := h2q3s_powF_bd K b hK u
  have hEu := h2q3s_powF_e_le K b hK u
  set M := (Greedy.powF K b u).1 with hMdef
  set E := (Greedy.powF K b u).2 with hEdef
  have hXw : (X : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_right X t) hXt
  have htw : (t : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_left t X) hXt
  have hb3 : 2^(b+3) = 2^(b+2)*2 := by ring
  have hb2 : 2^(b+2) = 2^(b+1)*2 := by ring
  have hb1 : 2^(b+1) = 2^b*2 := by ring
  have hp1 : 1 ≤ 2^b := Nat.one_le_two_pow
  have h4w : ((2*2^(b+3) : ℕ) : ℤ) ≤ lim.word := by
    have h : 2*2^(b+3) ≤ 2^(b+3)*(K+2)+u := by nlinarith
    exact le_trans (by exact_mod_cast h) hw
  have h3w : ((2^(b+3) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega :
    2^(b+3) ≤ 2*2^(b+3))) h4w
  have hbw : (b : ℤ) + 3 ≤ lim.word := by
    have h1 : b+3 < 2^(b+3) := Nat.lt_two_pow_self
    have := le_trans (by exact_mod_cast h1.le : ((b+3 : ℕ) : ℤ) ≤ ((2^(b+3) : ℕ) : ℤ)) h3w
    push_cast at this; exact this
  unfold h2q3sCapTail
  have huw : (u : ℤ) + 1 ≤ lim.word := by
    have h : u + 1 ≤ 2^(b+3)*(K+2)+u := by nlinarith
    have := le_trans (by exact_mod_cast h : ((u+1 : ℕ) : ℤ) ≤ ((2^(b+3)*(K+2)+u : ℕ) : ℤ)) hw
    push_cast at this; exact this
  have hEw : (E : ℤ) + 1 ≤ lim.word := by
    have : (E : ℤ) ≤ u := by exact_mod_cast hEu
    omega
  have hcase : ((t : ℤ) - X < E + 1) ↔ t ≤ X + E := by omega
  refine IEnds.ite ?_ ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost] <;> omega)
  · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, a4, a2, a7, Nat.cast_one]
    refine ⟨⟨trivial, trivial, ?_⟩, trivial, by omega, ?_⟩
    · rw [abs_le]; constructor <;> omega
    · rw [abs_le]; constructor <;> omega
  · intro hc
    have hle : t ≤ X + E := by
      apply hcase.mp
      simpa [Cond.Holds, Expr.val, Op.eval, a4, a2, a7] using hc
    refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
    have hcap : Greedy.capHat K b X u t = 2^b := by unfold Greedy.capHat; rw [if_pos hle]
    exact ⟨by simp [Expr.val, a9, hcap], by simp, rfl⟩
  · intro hc
    have hnle : ¬ t ≤ X + E := by
      intro h; apply hc
      simpa [Cond.Holds, Expr.val, Op.eval, a4, a2, a7] using hcase.mpr h
    have hss : ((t - (X+E) : ℕ) : ℤ) = ((t : ℤ) - X) - E := by omega
    have hsw : (((t - (X+E) : ℕ)) : ℤ) ≤ lim.word := by rw [hss]; omega
    refine IEnds.setAtThen' (((t - (X+E) : ℕ)) : ℤ) ?_ ?_ (reads_reg rfl)
      (by simp [Expr.cost] <;> omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, a4, a2, a7]
      refine ⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩
      · rw [abs_le]; constructor <;> omega
      · rw [abs_le]; constructor <;> omega
    · simp only [Expr.val, Op.eval, a4, a2, a7]; omega
    obtain ⟨σ1, h1⟩ : ∃ σ1 : State, σ1 = ⟨Function.update σ.loc 12 (((t - (X+E) : ℕ)) : ℤ),
      σ.mem⟩ := ⟨_, rfl⟩
    rw [← h1]
    have c1 : σ1.loc 1 = b := by simp [h1, a1]
    have c12 : σ1.loc 12 = ((t - (X+E) : ℕ) : ℤ) := by simp [h1]
    refine IEnds.seq 10 (h2q3sClamp_iends (σ := σ1) (r := r) (b := b) (s := t - (X+E)) hS hbw c1 c12)
      ?_ (by simp only [Cond.cost, Expr.cost]; omega)
    rintro σ2 r2 ⟨e12, k2, m2, rfl⟩
    refine IEnds.setAtThen' 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
      (by simp [Expr.cost] <;> omega) ?_
    obtain ⟨σ3, h3⟩ : ∃ σ3 : State, σ3 = ⟨Function.update σ2.loc 13 1, σ2.mem⟩ := ⟨_, rfl⟩
    rw [← h3]
    set s' := min (t - (X+E)) (b+2) with hs'
    have hs'le : s' ≤ b+2 := min_le_right _ _
    have hs'1 : 1 ≤ s' := by omega
    have f12 : σ3.loc 12 = s' := by simp [h3, e12]
    have f13 : σ3.loc 13 = 1 := by simp [h3]
    have g0 : σ3.loc 0 = K := by simp [h3, k2 0 (by omega), h1, a0]
    have g1 : σ3.loc 1 = b := by simp [h3, k2 1 (by omega), c1]
    have g6 : σ3.loc 6 = M := by simp [h3, k2 6 (by omega), h1, a6]
    have h2s' : 2^s' ≤ 2^(b+2) := Nat.pow_le_pow_right (by norm_num) hs'le
    have hDw : ((2^s' : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by omega : 2^s' ≤ 2^(b+3))) h3w
    have hs'w : (s' : ℤ) ≤ lim.word := by omega
    refine IEnds.seq (12*s'+6) (h2q3sCapD_iends (σ := σ3) (r := r2) hS hDw hs'w f12 f13) ?_
      (by simp only [Cond.cost, Expr.cost]; omega)
    rintro σ4 r4 ⟨i13, k4, m4, rfl⟩
    have i12 : σ4.loc 12 = s' := by rw [k4 12 (by omega) (by omega), f12]
    have i1 : σ4.loc 1 = b := by rw [k4 1 (by omega) (by omega), g1]
    have i6 : σ4.loc 6 = M := by rw [k4 6 (by omega) (by omega), g6]
    have hp2s : 1 ≤ 2^s' := Nat.one_le_two_pow
    have hDm : 2^s' * 2^(b+3-s') = 2^(b+3) := by rw [← pow_add]; congr 1; omega
    have hN : M + 2^s' - 1 < 2^s' * 2^(b+3-s') := by omega
    have hW2 : ((2*(2^s' * 2^(b+3-s')) : ℕ) : ℤ) ≤ lim.word := by rw [hDm]; exact h4w
    have hmw : ((b+3-s' : ℕ) : ℤ) ≤ lim.word := by
      have h1 : ((b+3-s' : ℕ) : ℤ) ≤ ((b+3 : ℕ) : ℤ) := by exact_mod_cast Nat.sub_le _ _
      push_cast at h1; omega
    have hdiv := h2q3sDiv_imeets (P := P) (d := d) (pDiv := pDiv) (μ := σ4.mem) (r := r4)
      (N := M + 2^s' - 1) (D := 2^s') (m := b+3-s') hS (Nat.one_le_two_pow) hP hN hW2 hmw
    have hMD : ((M + 2^s' - 1 : ℕ) : ℤ) = σ4.loc 6 + σ4.loc 13 - 1 := by
      rw [i6, i13]; push_cast [Nat.cast_sub (by omega : 1 ≤ M + 2^s')]; ring
    have hMDw : ((M + 2^s' : ℕ) : ℤ) ≤ lim.word := by
      refine le_trans (by exact_mod_cast (by omega : M + 2^s' ≤ 2*2^(b+3))) h4w
    have hcap := h2q3s_cap_eq K b X u t hK hnle
    rw [← hMdef, ← hEdef, ← hs'] at hcap
    refine IEnds.call (x := 0) hdiv ?_ ?_ ?_ hd (by simp only [Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simp only [Expr.Safe, Expr.val, Op.eval, i6, i13, Nat.cast_one]
        refine ⟨⟨trivial, trivial, ?_⟩, by omega, ?_⟩
        · push_cast at hMDw; rw [abs_of_nonneg (by positivity)]; exact hMDw
        · have := hMD; rw [i6, i13] at this
          rw [← this, abs_of_nonneg (Int.natCast_nonneg _)]
          exact le_trans (by exact_mod_cast Nat.sub_le _ _) hMDw
      · trivial
      · simp only [Expr.Safe, Expr.val, Op.eval, i1, i12, Nat.cast_one]
        refine ⟨⟨trivial, by omega, ?_⟩, trivial, ?_⟩
        · rw [abs_le]; constructor <;> omega
        · rw [abs_le]; constructor <;> omega
    · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, i6, i13, i1, i12, Nat.cast_one]
      push_cast [Nat.cast_sub (by omega : 1 ≤ M + 2^s'), Nat.cast_sub (by omega : s' ≤ b+3)]
      rfl
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
    · intro ret μ' r'' ⟨h1', h2', h3'⟩
      refine ⟨?_, ?_, h3'⟩
      · show Function.update σ4.loc 0 ret 0 = _
        rw [Function.update_self, h1', hcap]
      · simp [h2', m4, m2, h3, h1]


theorem h2q3sCapBody_iends {σ : State} {r : Set ℤ} {K b X u t pDiv : ℕ} (hS : Std lim)
    (hK : 1 ≤ K) (hP : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hw : (((2^(b+3)*(K+2)+u : ℕ)) : ℤ) ≤ lim.word) (hXt : ((X+t : ℕ) : ℤ) ≤ lim.word)
    (a0 : σ.loc 0 = K) (a1 : σ.loc 1 = b) (a2 : σ.loc 2 = X) (a3 : σ.loc 3 = u)
    (a4 : σ.loc 4 = t) :
    IEnds lim P d (h2q3sCapBody pDiv) σ r (400*((u+1)*(b+1))) fun σ' r' =>
      σ'.loc 0 = ((Greedy.capHat K b X u t : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hb3 : 2^(b+3) = 2^(b+1)*4 := by ring
  have hp1 : 1 ≤ 2^b := Nat.one_le_two_pow
  have hb1 : 2^(b+1) = 2^b*2 := by ring
  have hw1 : (((2^(b+1) : ℕ)) : ℤ) ≤ lim.word := by
    have h : 2^(b+1) ≤ 2^(b+3)*(K+2)+u := by nlinarith
    exact le_trans (by exact_mod_cast h) hw
  have hbw : (b : ℤ) ≤ lim.word := by
    have h1 : b < 2^(b+1) := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact le_trans (by exact_mod_cast h1.le) hw1
  have e1 : 400*((u+1)*(b+1)) = 400*(u*b)+400*u+400*b+400 := by ring
  have e2 : u*(80*b+288)+6 = 80*(u*b)+288*u+6 := by ring
  unfold h2q3sCapBody
  refine IEnds.seq (12*b+20) (h2q3sCapPre_iends (σ := σ) (r := r) hS hw1 hbw a1) ?_ (by omega)
  rintro σ1 r1 ⟨b9, b8, b6, b7, bf, bm, rfl⟩
  refine IEnds.seq (u*(80*b+288)+6) (h2q3sCapLoop_iends (σ := σ1) (r := r1) (K := K) (b := b)
    (X := X) (u := u) (t := t) hS hK hP hd hw (by rw [bf 0 (by omega), a0]) (by rw [bf 1 (by omega), a1])
    (by rw [bf 3 (by omega), a3]) b6 b7 b8) ?_ (by omega)
  rintro σ2 r2 ⟨c6, c7, cf, cm, rfl⟩
  refine (h2q3sCapTail_iends (σ := σ2) (r := r2) (K := K) (b := b) (X := X) (u := u) (t := t)
    hS hK hP hd hw hXt (by rw [cf 0 (by omega) (by omega) (by omega) (by omega) (by omega), bf 0 (by omega), a0])
    (by rw [cf 1 (by omega) (by omega) (by omega) (by omega) (by omega), bf 1 (by omega), a1])
    (by rw [cf 2 (by omega) (by omega) (by omega) (by omega) (by omega), bf 2 (by omega), a2])
    (by rw [cf 4 (by omega) (by omega) (by omega) (by omega) (by omega), bf 4 (by omega), a4])
    c6 c7 (by rw [cf 9 (by omega) (by omega) (by omega) (by omega) (by omega), b9])).mono (by omega) ?_
  rintro σ3 r3 ⟨d0, dm, rfl⟩
  exact ⟨d0, by rw [dm, cm, bm], rfl⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3 (`num`): the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The part: `[covHat, capHat, div]`. -/
def h2q3sNumPart : H2Q3SPart 2 (fun A => ![A.covHat, A.capHat]) (fun _ _ => True)
    (H2Q3SNumSpec 400) where
  lib := fun A => [h2q3sCovBody (A.covHat+2), h2q3sCapBody (A.covHat+2), h2q3sDivBody]
  len := 3
  hlen := fun _ => rfl
  ent := fun i => i.val
  spec := by
    intro A P base hown hinst _ lim d K b u μ r hS hd hK hw
    have hcov : A.covHat = base := by simpa using hown 0
    have hcap : A.capHat = base + 1 := by simpa using hown 1
    have hP0 : P[base]? = some (h2q3sCovBody (base+2)) := by
      have := hinst 0 (by simp); rw [hcov] at this; simpa using this
    have hP1 : P[base+1]? = some (h2q3sCapBody (base+2)) := by
      have := hinst 1 (by simp); rw [hcov] at this; simpa using this
    have hP2 : P[base+2]? = some h2q3sDivBody := by
      have := hinst 2 (by simp); simpa using this
    have hd' : d < lim.depth := by omega
    simp only [hcov, hcap]
    refine ⟨?_, ?_⟩
    · refine ⟨_, hP0, ?_⟩
      refine (h2q3sCovBody_iends (P := P) (d := d) (σ := ⟨frame [(K : ℤ), (b : ℤ), (u : ℤ)], μ⟩)
        (r := r) (K := K) (b := b) (u := u) (pDiv := base+2) hS hK hP2 hd' hw (by simp [frame])
        (by simp [frame]) (by simp [frame])).mono (by nlinarith) ?_
      rintro σ' r' ⟨h0, hm, rfl⟩
      exact ⟨h0, hm, subset_rfl⟩
    · intro X t hXt
      refine ⟨_, hP1, ?_⟩
      refine (h2q3sCapBody_iends (P := P) (d := d) (σ := ⟨frame [(K : ℤ), (b : ℤ), (X : ℤ),
        (u : ℤ), (t : ℤ)], μ⟩) (r := r) (K := K) (b := b) (X := X) (u := u) (t := t)
        (pDiv := base+2) hS hK hP2 hd' hw hXt (by simp [frame]) (by simp [frame])
        (by simp [frame]) (by simp [frame]) (by simp [frame])).mono le_rfl ?_
      rintro σ' r' ⟨h0, hm, rfl⟩
      exact ⟨h0, hm, subset_rfl⟩

/-- (P3, M) The fixed-point terms. -/
theorem h2Q3S_p3_num_done : type_of% @h2Q3S_p3_num :=
  ⟨400, ⟨h2q3sNumPart⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3S_p3_num_done

end

/-! ### merged from `FrontierH2_Q3_SamplesP3bAgg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): the shell aggregates

`agg(u)`: one loop over the shells `i ≤ L` of the context, with the per-shell loads and a mode
specific update of the accumulator (register 5).
Frame `[u, -, n, L, j, acc, i, ρ, w, s, a, t, h, sz]`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The cells of the context that the aggregates read. -/
structure H2q3bData (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) (u n h L j : ℕ)
    (Rf Wf Sz : ℕ → ℕ) : Prop where
  mn : μ u = n
  mh : μ (u+1) = h
  mL : μ (u+2) = L
  mj : μ (u+3) = j
  rn : ((u : ℕ) : ℤ) ∈ r
  rh : ((u+1 : ℕ) : ℤ) ∈ r
  rL : ((u+2 : ℕ) : ℤ) ∈ r
  rj : ((u+3 : ℕ) : ℤ) ∈ r
  cR : ∀ i ≤ L, μ (u+11+i) = Rf i ∧ ((u+11+i : ℕ) : ℤ) ∈ r
  cW : ∀ i ≤ L, μ (u+(L+12)+i) = Wf i ∧ ((u+(L+12)+i : ℕ) : ℤ) ∈ r
  cS : ∀ i ≤ L, μ (u+(L+(L+13))+i) = Sz i ∧ ((u+(L+(L+13))+i : ℕ) : ℤ) ∈ r
  sp : u+3*L+14 < lim.space
  bR : ∀ i ≤ L, Rf i ≤ n
  bW : ∀ i ≤ L, Wf i ≤ n
  s0 : Sz 0 = 0
  sm : Monotone Sz
  sL : Sz L ≤ h
  hn : h ≤ n
  nw : (n : ℤ) ≤ lim.word

theorem H2q3bData.mono {lim : Limits} {μ : ℕ → ℤ} {r r' : Set ℤ} {u n h L j : ℕ}
    {Rf Wf Sz : ℕ → ℕ} (hD : H2q3bData lim μ r u n h L j Rf Wf Sz) (hr : r ⊆ r') :
    H2q3bData lim μ r' u n h L j Rf Wf Sz :=
  { hD with
    rn := hr hD.rn, rh := hr hD.rh, rL := hr hD.rL, rj := hr hD.rj,
    cR := fun i hi => ⟨(hD.cR i hi).1, hr (hD.cR i hi).2⟩,
    cW := fun i hi => ⟨(hD.cW i hi).1, hr (hD.cW i hi).2⟩,
    cS := fun i hi => ⟨(hD.cS i hi).1, hr (hD.cS i hi).2⟩ }

def h2q3bAggLoad : Stmt :=
  .set 7 (M ((v 0 +' k 11) +' v 6)) ;;
  .set 8 (M ((v 0 +' (v 3 +' k 12)) +' v 6)) ;;
  .set 13 (M ((v 0 +' (v 3 +' (v 3 +' k 13))) +' v 6)) ;;
  .ite (v 6 <' v 3) (.set 9 (M ((v 0 +' (v 3 +' (v 3 +' k 14))) +' v 6))) (.set 9 (v 12)) ;;
  .set 9 (v 9 -' v 13)

def h2q3bAggBody (init : ℕ) (Upd : Stmt) : Stmt :=
  .set 2 (M (v 0)) ;; .set 12 (M (v 0 +' k 1)) ;; .set 3 (M (v 0 +' k 2)) ;;
  .set 4 (M (v 0 +' k 3)) ;; .set 5 (k init) ;;
  Stmt.for 6 (v 3 +' k 1) (h2q3bAggLoad ;; Upd) ;;
  .set 0 (v 5)

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := mem[a] ; s`. -/
theorem h2q3b_ldThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T x : ℕ} {a : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (A : ℕ) (hreg : oracleNativeRegisterExpr a = true)
    (ha : a.Gives lim ⟨frame l, μ⟩ A) (hA : A < lim.space) (hr : (A : ℤ) ∈ r)
    (hT : a.cost + 2 ≤ T)
    (h : IEnds lim P d s ⟨frame (setLocal l x (μ A)), μ⟩ r (T-(a.cost+2)) Q) :
    IEnds lim P d (.set x (M a) ;; s) ⟨frame l, μ⟩ r T Q := by
  refine IEnds.setToThen (μ A) (lp_load_gives ha hA rfl) (lp_load_reads (reads_reg hreg) ha.2 hr)
    (by simp [Expr.cost]; omega) ?_
  have e : T - ((M a).cost + 1) = T - (a.cost + 2) := by simp [Expr.cost]
  rw [e]; exact h

theorem h2q3b_ldTo {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T x : ℕ} {a : Expr}
    {Q : State → Set ℤ → Prop} (A : ℕ) (hreg : oracleNativeRegisterExpr a = true)
    (ha : a.Gives lim ⟨frame l, μ⟩ A) (hA : A < lim.space) (hr : (A : ℤ) ∈ r)
    (hT : a.cost + 2 ≤ T)
    (h : Q ⟨frame (setLocal l x (μ A)), μ⟩ r) :
    IEnds lim P d (.set x (M a)) ⟨frame l, μ⟩ r T Q :=
  IEnds.setTo (μ A) (lp_load_gives ha hA rfl) (lp_load_reads (reads_reg hreg) ha.2 hr)
    (by simp [Expr.cost] <;> omega) h

theorem h2q3bAggLoad_iends {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {u n h L j i : ℕ}
    {Rf Wf Sz : ℕ → ℕ} (hS : Std lim) (hD : H2q3bData lim μ r u n h L j Rf Wf Sz) (hi : i ≤ L)
    (l0 : frame l 0 = u) (l3 : frame l 3 = L) (l6 : frame l 6 = i) (l12 : frame l 12 = h) :
    IEnds lim P d h2q3bAggLoad ⟨frame l, μ⟩ r 200 fun σ' r' =>
      ∃ l', σ' = ⟨frame l', μ⟩ ∧ frame l' 7 = Rf i ∧ frame l' 8 = Wf i ∧
        frame l' 9 = ((h2q3bSh h L Sz i : ℕ) : ℤ) ∧
        (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 13 → frame l' x = frame l x) ∧ r' = r := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hsp := hD.sp
  obtain ⟨mR, rR⟩ := hD.cR i hi
  obtain ⟨mW, rW⟩ := hD.cW i hi
  obtain ⟨mS, rS⟩ := hD.cS i hi
  unfold h2q3bAggLoad
  refine h2q3b_ldThen (l := l) (u+11+i) (by rfl) ⟨by lq_side [l0, l6], by lq_side [l0, l6]⟩
    (by omega) rR (by simp [Expr.cost]) ?_
  refine h2q3b_ldThen (u+(L+12)+i) (by rfl) ⟨by lq_side [l0, l3, l6], by lq_side [l0, l3, l6]⟩
    (by omega) rW (by simp [Expr.cost]) ?_
  refine h2q3b_ldThen (u+(L+(L+13))+i) (by rfl) ⟨by lq_side [l0, l3, l6], by lq_side [l0, l3, l6]⟩
    (by omega) rS (by simp [Expr.cost]) ?_
  rw [mR, mW, mS]
  obtain ⟨l1, hl1⟩ : ∃ l1, l1 = setLocal (setLocal (setLocal l 7 ((Rf i : ℕ) : ℤ)) 8 ((Wf i : ℕ) : ℤ))
    13 ((Sz i : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hl1]
  have f0 : frame l1 0 = u := by simpa [hl1, frame_setLocal_get, frame] using l0
  have f3 : frame l1 3 = L := by simpa [hl1, frame_setLocal_get, frame] using l3
  have f6 : frame l1 6 = i := by simpa [hl1, frame_setLocal_get, frame] using l6
  have f12 : frame l1 12 = h := by simpa [hl1, frame_setLocal_get, frame] using l12
  have f7 : frame l1 7 = Rf i := by simp [hl1, frame_setLocal_get, frame]
  have f8 : frame l1 8 = Wf i := by simp [hl1, frame_setLocal_get, frame]
  have f13 : frame l1 13 = Sz i := by simp [hl1, frame_setLocal_get, frame]
  have fo : ∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 13 → frame l1 x = frame l x := by
    intro x h7 h8 h9 h13; simp [hl1, frame_setLocal_get, frame, h7, h8, h13]
  have hSh : ((h2q3bSh h L Sz i : ℕ) : ℤ) = (if i < L then (Sz (i+1) : ℤ) else (h : ℤ)) - Sz i := by
    unfold h2q3bSh
    have := hD.sm (show i ≤ i+1 by omega)
    have hl := hD.sL
    have hm2 : Sz i ≤ Sz L := hD.sm hi
    split_ifs with hlt
    · rw [Nat.cast_sub this]
    · have : i = L := by omega
      subst this; rw [Nat.cast_sub hl]
  have g3 : l1.getD 3 0 = L := f3
  have g6 : l1.getD 6 0 = i := f6
  refine IEnds.seq 70 (Q₁ := fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧
      frame l' 9 = (if i < L then (Sz (i+1) : ℤ) else (h : ℤ)) ∧ frame l' 13 = Sz i ∧
      frame l' 7 = Rf i ∧ frame l' 8 = Wf i ∧ frame l' 0 = u ∧
      (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 13 → frame l' x = frame l x)) ?_ ?_ ?_
  · refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame, f6, f3]) ⟨reads_reg rfl, reads_reg rfl⟩
      (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost])
    · have hlt : i < L := by
        have : (i : ℤ) < L := by simpa only [Cond.Holds, Expr.val, frame, g6, g3] using hc
        exact_mod_cast this
      obtain ⟨mS1, rS1⟩ := hD.cS (i+1) (by omega)
      have ea : u+(L+(L+14))+i = u+(L+(L+13))+(i+1) := by omega
      refine h2q3b_ldTo (l := l1) (u+(L+(L+14))+i) (by rfl) ⟨by lq_side [f0, f3, f6], by lq_side [f0, f3, f6]⟩
        (by omega) (by rw [ea]; exact rS1) (by simp [Expr.cost]) ?_
      refine ⟨setLocal l1 9 (μ (u+(L+(L+14))+i)), rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ea, mS1]; simp [frame_setLocal_get, frame, hlt]
      · simp [frame_setLocal_get, frame]; simpa [frame] using f13
      · simp [frame_setLocal_get, frame]; simpa [frame] using f7
      · simp [frame_setLocal_get, frame]; simpa [frame] using f8
      · simp [frame_setLocal_get, frame]; simpa [frame] using f0
      · intro x h7 h8 h9 h13; simp [frame_setLocal_get, frame, h9]; simpa [frame] using fo x h7 h8 h9 h13
    · have hge : ¬ i < L := by
        intro hlt; apply hc
        have : (i : ℤ) < L := by exact_mod_cast hlt
        simpa only [Cond.Holds, Expr.val, frame, g6, g3] using this
      refine IEnds.setTo (l := l1) (x := 9) (h : ℤ) ⟨by simp [Expr.Safe], by simpa [Expr.val, frame] using f12⟩ trivial (by simp [Expr.cost]) ?_
      refine ⟨setLocal l1 9 (h : ℤ), rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [frame_setLocal_get, frame, hge]
      · simp [frame_setLocal_get, frame]; simpa [frame] using f13
      · simp [frame_setLocal_get, frame]; simpa [frame] using f7
      · simp [frame_setLocal_get, frame]; simpa [frame] using f8
      · simp [frame_setLocal_get, frame]; simpa [frame] using f0
      · intro x h7 h8 h9 h13; simp [frame_setLocal_get, frame, h9]; simpa [frame] using fo x h7 h8 h9 h13
  · rintro σ' r' ⟨l', rfl, rfl, g9, g13, g7, g8, g0, go⟩
    have hnx : (if i < L then (Sz (i+1) : ℤ) else (h : ℤ)) ≤ n := by
      split_ifs with hlt
      · have := hD.sm (show i+1 ≤ L by omega)
        have : ((Sz (i+1) : ℕ) : ℤ) ≤ n := by exact_mod_cast (by have := hD.sL; have := hD.hn; omega)
        exact this
      · exact_mod_cast hD.hn
    have hsz : ((Sz i : ℕ) : ℤ) ≤ n := by
      have := hD.sm hi
      exact_mod_cast (by have := hD.sL; have := hD.hn; omega)
    have h9' : l'.getD 9 0 = (if i < L then (Sz (i+1) : ℤ) else (h : ℤ)) := g9
    have h13' : l'.getD 13 0 = (Sz i : ℤ) := g13
    have hnn : (0:ℤ) ≤ (if i < L then (Sz (i+1) : ℤ) else (h : ℤ)) := by split_ifs <;> positivity
    refine IEnds.setTo (l := l') (x := 9) ((h2q3bSh h L Sz i : ℕ) : ℤ)
      ⟨by simp only [Expr.Safe, Expr.val, Op.eval, frame, h9', h13']
          refine ⟨trivial, trivial, ?_⟩
          rw [abs_le]; have := hD.nw; constructor <;> omega,
       by simp only [Expr.val, Op.eval, frame, h9', h13', hSh]⟩ ⟨trivial, trivial⟩
      (by simp [Expr.cost]) ?_
    refine ⟨setLocal l' 9 ((h2q3bSh h L Sz i : ℕ) : ℤ), rfl, ?_, ?_, ?_, ?_, rfl⟩
    · simpa [frame_setLocal_get, frame] using g7
    · simpa [frame_setLocal_get, frame] using g8
    · simp [frame_setLocal_get, frame]
    · intro x h7 h8 h9 h13
      simp [frame_setLocal_get, frame, h9]
      simpa [frame] using go x h7 h8 h9 h13
  · simp [Expr.cost] <;> omega

/-- The per-shell update of the accumulator (register 5). -/
def H2q3bUpdSpec (lim : Limits) (P : Program) (d : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (u n h L j : ℕ)
    (Rf Wf Sz : ℕ → ℕ) (Upd : Stmt) (TU : ℕ) (accs : ℕ → ℕ) : Prop :=
  ∀ i ≤ L, ∀ (l : List ℤ) (r' : Set ℤ), r ⊆ r' → frame l 0 = u → frame l 2 = n →
    frame l 3 = L → frame l 4 = j → frame l 5 = accs i → frame l 6 = i → frame l 7 = Rf i →
    frame l 8 = Wf i → frame l 9 = ((h2q3bSh h L Sz i : ℕ) : ℤ) → frame l 12 = h →
    IEnds lim P d Upd ⟨frame l, μ⟩ r' TU fun σ' r'' => ∃ l', σ' = ⟨frame l', μ⟩ ∧
      frame l' 5 = accs (i+1) ∧ (∀ x, x ≠ 5 → x ≠ 10 → x ≠ 11 → frame l' x = frame l x) ∧
      r' ⊆ r''

theorem h2q3bAgg_imeets {addr init TU u n h L j : ℕ} {Upd : Stmt} {accs : ℕ → ℕ}
    {Rf Wf Sz : ℕ → ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim)
    (hP : P[addr]? = some (h2q3bAggBody init Upd))
    (hD : H2q3bData lim μ r u n h L j Rf Wf Sz) (hacc0 : accs 0 = init) (hinit : init ≤ 1)
    (hUpd : H2q3bUpdSpec lim P d μ r u n h L j Rf Wf Sz Upd TU accs) :
    IMeets lim P addr d [(u : ℤ)] μ r ((L+1)*(TU+250)+300)
      (fun ret μ' r' => ret = ((accs (L+1) : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hsp := hD.sp
  refine IMeets.of_body hP ?_
  unfold h2q3bAggBody
  have e0 : ([(u : ℤ)] : List ℤ).getD 0 0 = u := rfl
  refine h2q3b_ldThen (l := [(u : ℤ)]) (x := 2) u (by rfl) ⟨by lq_side [], by lq_side []⟩
    (by omega) hD.rn (by simp [Expr.cost]) ?_
  rw [hD.mn]
  refine h2q3b_ldThen (x := 12) (u+1) (by rfl) ⟨by lq_side [], by lq_side []⟩
    (by omega) hD.rh (by simp [Expr.cost]) ?_
  rw [hD.mh]
  refine h2q3b_ldThen (x := 3) (u+2) (by rfl) ⟨by lq_side [], by lq_side []⟩
    (by omega) hD.rL (by simp [Expr.cost]) ?_
  rw [hD.mL]
  refine h2q3b_ldThen (x := 4) (u+3) (by rfl) ⟨by lq_side [], by lq_side []⟩
    (by omega) hD.rj (by simp [Expr.cost]) ?_
  rw [hD.mj]
  obtain ⟨l1, hl1⟩ : ∃ l1, l1 = setLocal (setLocal (setLocal (setLocal [(u : ℤ)] 2 (n : ℤ)) 12 (h : ℤ))
    3 (L : ℤ)) 4 (j : ℤ) := ⟨_, rfl⟩
  rw [← hl1]
  have f0 : frame l1 0 = u := by simp [hl1, frame_setLocal_get, frame]
  have f2 : frame l1 2 = n := by simp [hl1, frame_setLocal_get, frame]
  have f3 : frame l1 3 = L := by simp [hl1, frame_setLocal_get, frame]
  have f4 : frame l1 4 = j := by simp [hl1, frame_setLocal_get, frame]
  have f12 : frame l1 12 = h := by simp [hl1, frame_setLocal_get, frame]
  refine IEnds.setToThen (l := l1) (x := 5) (init : ℤ) ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩ trivial
    (by simp [Expr.cost]) ?_
  have hLw : ((L : ℤ) + 1) ≤ lim.word := by omega
  refine IEnds.seq ((L+1)*(TU+250)+100) (Q₁ := fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧
    frame l' 5 = accs (L+1) ∧ r ⊆ r') ?_ ?_ ?_
  · refine IEnds.forFrame (l0 := setLocal l1 5 (init : ℤ)) (μ0 := μ) (r0 := r) (i := 6)
      (hi := v 3 +' k 1) (body := h2q3bAggLoad ;; Upd)
      (fun i l μ' r' => frame l 0 = u ∧ frame l 2 = n ∧ frame l 3 = L ∧ frame l 4 = j ∧
        frame l 12 = h ∧ frame l 5 = accs i ∧ μ' = μ ∧ r ⊆ r') (L+1) (TU+220)
      ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, subset_rfl⟩ ?_ ?_ ?_ ?_ ?_
    · simp [frame_setLocal_get, frame]; simpa [frame] using f0
    · simp [frame_setLocal_get, frame]; simpa [frame] using f2
    · simp [frame_setLocal_get, frame]; simpa [frame] using f3
    · simp [frame_setLocal_get, frame]; simpa [frame] using f4
    · simp [frame_setLocal_get, frame]; simpa [frame] using f12
    · simp [frame_setLocal_get, frame, hacc0]
    · rintro i l μ' r' hi hc ⟨a0, a2, a3, a4, a12, a5, hμ, hr⟩
      rw [hμ]
      have hiL : i ≤ L := by omega
      refine IEnds.seq 200 (Q₁ := fun σ' r'' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ frame l' 7 = Rf i ∧
        frame l' 8 = Wf i ∧ frame l' 9 = ((h2q3bSh h L Sz i : ℕ) : ℤ) ∧
        (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 13 → frame l' x = frame l x) ∧ r'' = r') ?_ ?_ ?_
      · exact (h2q3bAggLoad_iends (P := P) (d := d) hS (hD.mono hr) hiL a0 a3 hc a12) |>.mono le_rfl (fun _ _ h => h)
      · rintro σ' r'' ⟨l', rfl, g7, g8, g9, go, rfl⟩
        have key := hUpd i hiL l' r'' hr (by rw [go 0 (by omega) (by omega) (by omega) (by omega)]; exact a0)
          (by rw [go 2 (by omega) (by omega) (by omega) (by omega)]; exact a2)
          (by rw [go 3 (by omega) (by omega) (by omega) (by omega)]; exact a3)
          (by rw [go 4 (by omega) (by omega) (by omega) (by omega)]; exact a4)
          (by rw [go 5 (by omega) (by omega) (by omega) (by omega)]; exact a5)
          (by rw [go 6 (by omega) (by omega) (by omega) (by omega)]; exact hc)
          g7 g8 g9
          (by rw [go 12 (by omega) (by omega) (by omega) (by omega)]; exact a12)
        refine key.mono (by omega) ?_
        rintro σ' r3 ⟨l'', rfl, b5, bo, hr'⟩
        have hch : ∀ x, x ≠ 5 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 13 →
            frame l'' x = frame l x := fun x h5 h7 h8 h9 h10 h11 h13 =>
          (bo x h5 h10 h11).trans (go x h7 h8 h9 h13)
        have c6 : frame l'' 6 = i := by rw [hch 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hc
        refine ⟨l'', μ, rfl, c6, ?_, ?_, ?_, ?_, ?_, ?_, rfl, hr.trans hr'⟩
        · simp [frame_setLocal_get, frame] <;> simpa [frame] using (hch 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a0
        · simp [frame_setLocal_get, frame] <;> simpa [frame] using (hch 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a2
        · simp [frame_setLocal_get, frame] <;> simpa [frame] using (hch 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a3
        · simp [frame_setLocal_get, frame] <;> simpa [frame] using (hch 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a4
        · simp [frame_setLocal_get, frame] <;> simpa [frame] using (hch 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a12
        · simp [frame_setLocal_get, frame] <;> simpa [frame] using b5
      · simp [Cond.cost, Expr.cost] <;> omega
    · rintro l μ' r' ⟨a0, a2, a3, a4, a12, a5, hμ, hr⟩
      exact ⟨l, by rw [hμ], a5, hr⟩
    · rintro j' l μ' r' hj ⟨a0, a2, a3, a4, a12, a5, hμ, hr⟩
      have e3 : l.getD 3 0 = L := a3
      refine ⟨?_, ?_, reads_reg rfl⟩
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, e3]
        refine ⟨trivial, by simp; omega, ?_⟩
        rw [abs_le]; push_cast; constructor <;> omega
      · simp only [Expr.val, Op.eval, frame, e3]; push_cast; ring
    · exact_mod_cast hLw
    · simp only [Expr.cost]; nlinarith
  · rintro σ' r' ⟨l', rfl, a5, hr⟩
    have e5 : l'.getD 5 0 = accs (L+1) := a5
    refine IEnds.set (by simp [Expr.Safe]) trivial (by simp [Expr.cost]) ?_
    refine ⟨?_, rfl, hr⟩
    simpa [Expr.val, frame] using a5
  · simp [Expr.cost] <;> omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP3bMode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): the accumulator updates of the aggregates
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- `a := (s - ρ)` truncated at `0`. -/
def h2q3bAComp : Stmt :=
  .set 10 (k 0) ;; .ite (v 7 <' v 9) (.set 10 (v 9 -' v 7)) .skip

def h2q3bUpd0 : Stmt := .set 5 (v 5 +' v 8)
def h2q3bUpd1 : Stmt :=
  .ite (v 6 <' v 4) .skip (h2q3bAComp ;; .set 5 (v 5 +' v 10))
def h2q3bUpd2 (pb : ℕ) : Stmt :=
  .ite (v 6 <' v 4) .skip (h2q3bAComp ;; .call pb [v 10, v 8] 11 ;; .set 5 (v 5 *' v 11))
def h2q3bUpd3 (pb : ℕ) : Stmt :=
  .ite (v 6 <' v 4) .skip (.call pb [v 9, v 7 +' v 8] 11 ;; .set 5 (v 5 *' v 11))
def h2q3bUpd4 : Stmt :=
  .ite (v 6 <' v 4) .skip (.set 5 (v 5 +' (v 7 +' v 8)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The guard `i < j`: skip, or run the body. -/
theorem h2q3bGuard_iends {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {i j T : ℕ} {Body : Stmt}
    {Q : State → Set ℤ → Prop} (l4 : frame l 4 = j) (l6 : frame l 6 = i)
    (h1 : i < j → Q ⟨frame l, μ⟩ r)
    (h2 : j ≤ i → IEnds lim P d Body ⟨frame l, μ⟩ r (T-4) Q) (hT : 4 ≤ T) :
    IEnds lim P d (.ite (v 6 <' v 4) .skip Body) ⟨frame l, μ⟩ r T Q := by
  have e4 : l.getD 4 0 = j := l4
  have e6 : l.getD 6 0 = i := l6
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame, e4, e6]) ⟨reads_reg rfl, reads_reg rfl⟩
    (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost]; omega)
  · have : i < j := by
      have : (i : ℤ) < j := by simpa only [Cond.Holds, Expr.val, frame, e4, e6] using hc
      exact_mod_cast this
    exact IEnds.skip (h1 this)
  · have : j ≤ i := by
      by_contra hn; apply hc
      have : (i : ℤ) < j := by exact_mod_cast (by omega : i < j)
      simpa only [Cond.Holds, Expr.val, frame, e4, e6] using this
    refine (h2 this).mono ?_ (fun _ _ h => h)
    simp [Cond.cost]

/-- `h2q3bAComp` computes `s - ρ` (truncated) into register 10. -/
theorem h2q3bAComp_iends {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {s ρ : ℕ} (hS : Std lim) (hs : (s : ℤ) ≤ lim.word)
    (l7 : frame l 7 = ρ) (l9 : frame l 9 = s) :
    IEnds lim P d h2q3bAComp ⟨frame l, μ⟩ r 40 fun σ' r' =>
      ∃ l', σ' = ⟨frame l', μ⟩ ∧ frame l' 10 = ((s - ρ : ℕ) : ℤ) ∧
        (∀ x, x ≠ 10 → frame l' x = frame l x) ∧ r' = r := by
  have h100 := hS.const_le
  have e7 : l[7]?.getD 0 = (ρ : ℤ) := by simpa [frame] using l7
  have e9 : l[9]?.getD 0 = (s : ℤ) := by simpa [frame] using l9
  have g7 : l.getD 7 0 = (ρ : ℤ) := l7
  have g9 : l.getD 9 0 = (s : ℤ) := l9
  unfold h2q3bAComp
  refine IEnds.setToThen (l := l) (x := 10) 0 ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩ trivial
    (by simp [Expr.cost]) ?_
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame, frame_setLocal_get, e7, e9])
    ⟨reads_reg rfl, reads_reg rfl⟩ (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost])
  · have hlt : ρ < s := by
      have : (ρ : ℤ) < s := by simpa [Cond.Holds, Expr.val, frame, frame_setLocal_get, e7, e9] using hc
      exact_mod_cast this
    refine IEnds.setTo (l := setLocal l 10 0) (x := 10) ((s - ρ : ℕ) : ℤ)
      ⟨?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ?_
    · simp [Expr.Safe, frame, frame_setLocal_get, e7, e9, abs_le]
      constructor <;> omega
    · simp [Expr.val, frame, frame_setLocal_get, e7, e9]; omega
    · refine ⟨setLocal (setLocal l 10 0) 10 ((s - ρ : ℕ) : ℤ), rfl, ?_, ?_, rfl⟩
      · simp [frame_setLocal_get, frame]
      · intro x hx; simp [frame_setLocal_get, frame, hx]
  · have hge : s ≤ ρ := by
      by_contra hn; apply hc
      have : (ρ : ℤ) < s := by exact_mod_cast (by omega : ρ < s)
      simpa [Cond.Holds, Expr.val, frame, frame_setLocal_get, e7, e9] using this
    refine IEnds.skip ⟨setLocal l 10 0, rfl, ?_, ?_, rfl⟩
    · simp [frame_setLocal_get, frame]; omega
    · intro x hx; simp [frame_setLocal_get, frame, hx]

theorem h2q3bSum_le_mul (f : ℕ → ℕ) (n : ℕ) : ∀ m, (∀ k < m, f k ≤ n) →
    ∑ k ∈ Finset.range m, f k ≤ m*n := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    rw [Finset.sum_range_succ, Nat.succ_mul]
    have := ih (fun k hk => h k (by omega))
    have := h m (by omega)
    omega

theorem h2q3bUpd0_spec {μ : ℕ → ℤ} {r : Set ℤ} {u n h L j : ℕ} {Rf Wf Sz : ℕ → ℕ} (hS : Std lim)
    (hD : H2q3bData lim μ r u n h L j Rf Wf Sz)
    (hLn : ((2*n*(L+1)+3 : ℕ) : ℤ) ≤ lim.word) :
    H2q3bUpdSpec lim P d μ r u n h L j Rf Wf Sz h2q3bUpd0 30
      (fun i => ∑ k ∈ Finset.range i, Wf k) := by
  have h100 := hS.const_le
  intro i hi l r' hr a0 a2 a3 a4 a5 a6 a7 a8 a9 a12
  have hb : ∑ k ∈ Finset.range (i+1), Wf k ≤ 2*n*(L+1) := by
    have := h2q3bSum_le_mul Wf n (i+1) (fun k hk => hD.bW k (by omega))
    nlinarith [Nat.zero_le n]
  have hbw : ((∑ k ∈ Finset.range (i+1), Wf k : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : ∑ k ∈ Finset.range (i+1), Wf k ≤ 2*n*(L+1)+3)) hLn
  have e5 : l.getD 5 0 = ((∑ k ∈ Finset.range i, Wf k : ℕ) : ℤ) := a5
  have e8 : l.getD 8 0 = (Wf i : ℤ) := a8
  have hv : ((∑ k ∈ Finset.range i, Wf k : ℕ) : ℤ) + (Wf i : ℤ) =
      ((∑ k ∈ Finset.range (i+1), Wf k : ℕ) : ℤ) := by
    rw [Finset.sum_range_succ]; push_cast; ring
  unfold h2q3bUpd0
  refine IEnds.setTo (l := l) (x := 5) ((∑ k ∈ Finset.range (i+1), Wf k : ℕ) : ℤ) ⟨?_, ?_⟩
    ⟨trivial, trivial⟩ (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, frame, e5, e8, hv]
    refine ⟨trivial, trivial, ?_⟩
    rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hbw
  · simp only [Expr.val, Op.eval, frame, e5, e8, hv]
  · refine ⟨setLocal l 5 ((∑ k ∈ Finset.range (i+1), Wf k : ℕ) : ℤ), rfl, ?_, ?_, subset_rfl⟩
    · simp [frame_setLocal_get, frame]
    · intro x hx _ _; simp [frame_setLocal_get, frame, hx]

theorem h2q3bUpd4_spec {μ : ℕ → ℤ} {r : Set ℤ} {u n h L j : ℕ} {Rf Wf Sz : ℕ → ℕ} (hS : Std lim)
    (hD : H2q3bData lim μ r u n h L j Rf Wf Sz)
    (hLn : ((2*n*(L+1)+3 : ℕ) : ℤ) ≤ lim.word) :
    H2q3bUpdSpec lim P d μ r u n h L j Rf Wf Sz h2q3bUpd4 40
      (fun i => ∑ k ∈ Finset.range i, h2q3bTS j Rf Wf k) := by
  have h100 := hS.const_le
  intro i hi l r' hr a0 a2 a3 a4 a5 a6 a7 a8 a9 a12
  have hterm : ∀ k < L+1, h2q3bTS j Rf Wf k ≤ 2*n := fun k hk => by
    unfold h2q3bTS; split_ifs
    · have := hD.bR k (by omega); have := hD.bW k (by omega); omega
    · omega
  have hb : ∑ k ∈ Finset.range (i+1), h2q3bTS j Rf Wf k ≤ 2*n*(L+1) := by
    have := h2q3bSum_le_mul (fun k => h2q3bTS j Rf Wf k) (2*n) (i+1) (fun k hk => hterm k (by omega))
    nlinarith [Nat.zero_le n]
  have hbw : ((∑ k ∈ Finset.range (i+1), h2q3bTS j Rf Wf k : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : ∑ k ∈ Finset.range (i+1), h2q3bTS j Rf Wf k ≤ 2*n*(L+1)+3)) hLn
  have e5 : l.getD 5 0 = ((∑ k ∈ Finset.range i, h2q3bTS j Rf Wf k : ℕ) : ℤ) := a5
  have e7 : l.getD 7 0 = (Rf i : ℤ) := a7
  have e8 : l.getD 8 0 = (Wf i : ℤ) := a8
  unfold h2q3bUpd4
  refine h2q3bGuard_iends a4 a6 (fun hlt => ?_) (fun hge => ?_) (by omega)
  · refine ⟨l, rfl, ?_, fun _ _ _ _ => rfl, subset_rfl⟩
    have : h2q3bTS j Rf Wf i = 0 := by unfold h2q3bTS; rw [if_neg (by omega)]
    simp only [Finset.sum_range_succ, this, Nat.add_zero]; exact a5
  · have hT : h2q3bTS j Rf Wf i = Rf i + Wf i := by unfold h2q3bTS; rw [if_pos hge]
    have hv : ((∑ k ∈ Finset.range i, h2q3bTS j Rf Wf k : ℕ) : ℤ) + ((Rf i : ℤ) + (Wf i : ℤ)) =
        ((∑ k ∈ Finset.range (i+1), h2q3bTS j Rf Wf k : ℕ) : ℤ) := by
      rw [Finset.sum_range_succ, hT]; push_cast; ring
    have hv2 : (Rf i : ℤ) + (Wf i : ℤ) ≤ lim.word := by
      have : Rf i + Wf i ≤ 2*n*(L+1)+3 := by
        have := hD.bR i hi; have := hD.bW i hi
        nlinarith [Nat.zero_le n, Nat.zero_le L]
      have h5 : ((Rf i + Wf i : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast this) hLn
      push_cast at h5; exact h5
    refine IEnds.setTo (l := l) (x := 5) ((∑ k ∈ Finset.range (i+1), h2q3bTS j Rf Wf k : ℕ) : ℤ)
      ⟨?_, ?_⟩ (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, e5, e7, e8, hv]
      refine ⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩
      · rw [abs_le]; constructor <;> omega
      · rw [← hv] at hbw ⊢
        rw [abs_of_nonneg (by positivity)]; exact hbw
    · simp only [Expr.val, Op.eval, frame, e5, e7, e8, hv]
    · refine ⟨setLocal l 5 ((∑ k ∈ Finset.range (i+1), h2q3bTS j Rf Wf k : ℕ) : ℤ), rfl, ?_, ?_, subset_rfl⟩
      · simp [frame_setLocal_get, frame]
      · intro x hx _ _; simp [frame_setLocal_get, frame, hx]

theorem h2q3bUpd1_spec {μ : ℕ → ℤ} {r : Set ℤ} {u n h L j : ℕ} {Rf Wf Sz : ℕ → ℕ} (hS : Std lim)
    (hD : H2q3bData lim μ r u n h L j Rf Wf Sz) :
    H2q3bUpdSpec lim P d μ r u n h L j Rf Wf Sz h2q3bUpd1 150
      (fun i => ∑ k ∈ Finset.range i, h2q3bTP j (h2q3bSh h L Sz) Rf k) := by
  have h100 := hS.const_le
  have hsum := h2q3bSh_sum h L Sz hD.s0 hD.sm hD.sL
  intro i hi l r' hr a0 a2 a3 a4 a5 a6 a7 a8 a9 a12
  have hb : ∑ k ∈ Finset.range (i+1), h2q3bTP j (h2q3bSh h L Sz) Rf k ≤ h :=
    h2q3bSumP_le L h (h2q3bSh h L Sz) _ (h2q3bTP_le j _ _) hsum (i+1) (by omega)
  have hbw : ((∑ k ∈ Finset.range (i+1), h2q3bTP j (h2q3bSh h L Sz) Rf k : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by have := hD.hn; omega : _ ≤ n)) hD.nw
  have hshn : h2q3bSh h L Sz i ≤ n := by
    have := h2q3bSh_le h L Sz hD.s0 hD.sm hD.sL i (by omega); have := hD.hn; omega
  have hsw : ((h2q3bSh h L Sz i : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hshn) hD.nw
  unfold h2q3bUpd1
  refine h2q3bGuard_iends a4 a6 (fun hlt => ?_) (fun hge => ?_) (by omega)
  · refine ⟨l, rfl, ?_, fun _ _ _ _ => rfl, subset_rfl⟩
    have : h2q3bTP j (h2q3bSh h L Sz) Rf i = 0 := by unfold h2q3bTP; rw [if_neg (by omega)]
    simp only [Finset.sum_range_succ, this, Nat.add_zero]; exact a5
  · have hT : h2q3bTP j (h2q3bSh h L Sz) Rf i = h2q3bSh h L Sz i - Rf i := by
      unfold h2q3bTP; rw [if_pos hge]
    refine IEnds.seq 40 (Q₁ := fun σ' r'' => ∃ l', σ' = ⟨frame l', μ⟩ ∧
      frame l' 10 = ((h2q3bSh h L Sz i - Rf i : ℕ) : ℤ) ∧
      (∀ x, x ≠ 10 → frame l' x = frame l x) ∧ r'' = r') ?_ ?_ (by omega)
    · exact h2q3bAComp_iends (P := P) (d := d) hS hsw a7 a9
    · rintro σ' r'' ⟨l', rfl, g10, go, rfl⟩
      have e5 : l'.getD 5 0 = ((∑ k ∈ Finset.range i, h2q3bTP j (h2q3bSh h L Sz) Rf k : ℕ) : ℤ) := by
        exact (go 5 (by omega)).trans a5
      have e10 : l'.getD 10 0 = ((h2q3bSh h L Sz i - Rf i : ℕ) : ℤ) := g10
      have hv : ((∑ k ∈ Finset.range i, h2q3bTP j (h2q3bSh h L Sz) Rf k : ℕ) : ℤ) +
          ((h2q3bSh h L Sz i - Rf i : ℕ) : ℤ) =
          ((∑ k ∈ Finset.range (i+1), h2q3bTP j (h2q3bSh h L Sz) Rf k : ℕ) : ℤ) := by
        rw [Finset.sum_range_succ, hT]; push_cast; ring
      refine IEnds.setTo (l := l') (x := 5)
        ((∑ k ∈ Finset.range (i+1), h2q3bTP j (h2q3bSh h L Sz) Rf k : ℕ) : ℤ) ⟨?_, ?_⟩
        ⟨trivial, trivial⟩ (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, e5, e10, hv]
        refine ⟨trivial, trivial, ?_⟩
        rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hbw
      · simp only [Expr.val, Op.eval, frame, e5, e10, hv]
      · refine ⟨setLocal l' 5 ((∑ k ∈ Finset.range (i+1), h2q3bTP j (h2q3bSh h L Sz) Rf k : ℕ) : ℤ),
          rfl, ?_, ?_, subset_rfl⟩
        · simp [frame_setLocal_get, frame]
        · intro x hx h10 h11
          simp [frame_setLocal_get, frame, hx]
          have := go x h10; simpa [frame] using this

theorem h2q3bUpd2_spec {μ : ℕ → ℤ} {r : Set ℤ} {u n h L j pb pDiv : ℕ} {Rf Wf Sz : ℕ → ℕ}
    (hS : Std lim) (hD : H2q3bData lim μ r u n h L j Rf Wf Sz)
    (hw : ((2*((n+1)*4^n) : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) (hd1 : d+1 < lim.depth)
    (hPb : P[pb]? = some (h2q3bBinomBody pDiv)) (hPd : P[pDiv]? = some h2q3sDivBody) :
    H2q3bUpdSpec lim P d μ r u n h L j Rf Wf Sz (h2q3bUpd2 pb) (200*(n+1)^2+200)
      (fun i => ∏ k ∈ Finset.range i, h2q3bTE j (h2q3bSh h L Sz) Rf Wf k) := by
  have h100 := hS.const_le
  have hsum := h2q3bSh_sum h L Sz hD.s0 hD.sm hD.sL
  intro i hi l r' hr a0 a2 a3 a4 a5 a6 a7 a8 a9 a12
  have hprod : ∀ m ≤ L+1, ((∏ k ∈ Finset.range m, h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) ≤ lim.word := by
    intro m hm
    have h1 := h2q3bProd_le L h (h2q3bSh h L Sz) (h2q3bTE j (h2q3bSh h L Sz) Rf Wf)
      (h2q3bTE_le j (h2q3bSh h L Sz) Rf Wf) hsum m hm
    have h2 : 2^h ≤ 2*((n+1)*4^n) := by
      have : 2^h ≤ 4^n := by
        calc 2^h ≤ 2^(2*n) := Nat.pow_le_pow_right (by norm_num) (by have := hD.hn; omega)
          _ = 4^n := by rw [pow_mul]; norm_num
      have : 4^n ≤ (n+1)*4^n := Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact le_trans (by exact_mod_cast h1.trans h2) hw
  have hshn : h2q3bSh h L Sz i ≤ n := by
    have := h2q3bSh_le h L Sz hD.s0 hD.sm hD.sL i (by omega); have := hD.hn; omega
  have hsw : ((h2q3bSh h L Sz i : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hshn) hD.nw
  unfold h2q3bUpd2
  refine h2q3bGuard_iends a4 a6 (fun hlt => ?_) (fun hge => ?_) (by omega)
  · refine ⟨l, rfl, ?_, fun _ _ _ _ => rfl, subset_rfl⟩
    have : h2q3bTE j (h2q3bSh h L Sz) Rf Wf i = 1 := by unfold h2q3bTE; rw [if_neg (by omega)]
    simp only [Finset.prod_range_succ, this, Nat.mul_one]; exact a5
  · have hT : h2q3bTE j (h2q3bSh h L Sz) Rf Wf i = (h2q3bSh h L Sz i - Rf i).choose (Wf i) := by
      unfold h2q3bTE; rw [if_pos hge]
    refine IEnds.seq 40 (Q₁ := fun σ' r'' => ∃ l', σ' = ⟨frame l', μ⟩ ∧
      frame l' 10 = ((h2q3bSh h L Sz i - Rf i : ℕ) : ℤ) ∧
      (∀ x, x ≠ 10 → frame l' x = frame l x) ∧ r'' = r') ?_ ?_ (by omega)
    · exact h2q3bAComp_iends (P := P) (d := d) hS hsw a7 a9
    · rintro σ' r'' ⟨l', rfl, g10, go, rfl⟩
      have e5 : l'.getD 5 0 = ((∏ k ∈ Finset.range i, h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) :=
        (go 5 (by omega)).trans a5
      have e8 : l'.getD 8 0 = (Wf i : ℤ) := (go 8 (by omega)).trans a8
      have e10 : l'.getD 10 0 = ((h2q3bSh h L Sz i - Rf i : ℕ) : ℤ) := g10
      have hab : h2q3bSh h L Sz i - Rf i ≤ n := by omega
      have hbin := h2q3bBinom_imeets (lim := lim) (P := P) (d := d+1) (μ := μ) (r := r'')
        (addr := pb) (pDiv := pDiv) (a := h2q3bSh h L Sz i - Rf i) (b := Wf i) (n := n) hS hPb hPd hd1
        hab hw
      refine IEnds.callToThen (l := l') (x := 11) hbin ⟨?_, ?_⟩ ?_ hd ?_ ?_
      · intro e he
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl <;> simp [Expr.Safe]
      · simp only [List.map_cons, List.map_nil, Expr.val, frame, e8, e10]
      · intro e he
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl <;> exact reads_reg rfl
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
        generalize 200*(n+1)^2 = B
        omega
      · rintro ret μ' r3 ⟨h1, h2, h3⟩
        subst h2 h3
        have f5 : frame (setLocal l' 11 ret) 5 = ((∏ k ∈ Finset.range i, h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) := by
          simpa [frame_setLocal_get, frame] using e5
        have f11 : frame (setLocal l' 11 ret) 11 = ret := by simp [frame_setLocal_get, frame]
        have g5 : (setLocal l' 11 ret).getD 5 0 = ((∏ k ∈ Finset.range i, h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) := f5
        have g11 : (setLocal l' 11 ret).getD 11 0 = ret := f11
        have hv : ((∏ k ∈ Finset.range i, h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) * ret =
            ((∏ k ∈ Finset.range (i+1), h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) := by
          rw [h1, Finset.prod_range_succ, hT]; push_cast; ring
        refine IEnds.setTo (l := setLocal l' 11 ret) (x := 5)
          ((∏ k ∈ Finset.range (i+1), h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) ⟨?_, ?_⟩
          ⟨trivial, trivial⟩ (by simp [Expr.cost]; generalize 200*(n+1)^2 = B; omega) ?_
        · simp only [Expr.Safe, Expr.val, Op.eval, frame, g5, g11, hv]
          refine ⟨trivial, trivial, ?_⟩
          rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hprod (i+1) (by omega)
        · simp only [Expr.val, Op.eval, frame, g5, g11, hv]
        · refine ⟨setLocal (setLocal l' 11 ret) 5 ((∏ k ∈ Finset.range (i+1), h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ),
            rfl, ?_, ?_, subset_rfl⟩
          · simp [frame_setLocal_get, frame]
          · intro x hx h10 h11
            simp [frame_setLocal_get, frame, hx, h11]
            have := go x h10; simpa [frame] using this

theorem h2q3bUpd3_spec {μ : ℕ → ℤ} {r : Set ℤ} {u n h L j pb pDiv : ℕ} {Rf Wf Sz : ℕ → ℕ}
    (hS : Std lim) (hD : H2q3bData lim μ r u n h L j Rf Wf Sz)
    (hw : ((2*((n+1)*4^n) : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) (hd1 : d+1 < lim.depth)
    (hPb : P[pb]? = some (h2q3bBinomBody pDiv)) (hPd : P[pDiv]? = some h2q3sDivBody) :
    H2q3bUpdSpec lim P d μ r u n h L j Rf Wf Sz (h2q3bUpd3 pb) (200*(n+1)^2+200)
      (fun i => ∏ k ∈ Finset.range i, h2q3bTC j (h2q3bSh h L Sz) Rf Wf k) := by
  have h100 := hS.const_le
  have hsum := h2q3bSh_sum h L Sz hD.s0 hD.sm hD.sL
  intro i hi l r' hr a0 a2 a3 a4 a5 a6 a7 a8 a9 a12
  have hprod : ∀ m ≤ L+1, ((∏ k ∈ Finset.range m, h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) ≤ lim.word := by
    intro m hm
    have h1 := h2q3bProd_le L h (h2q3bSh h L Sz) (h2q3bTC j (h2q3bSh h L Sz) Rf Wf)
      (h2q3bTC_le j (h2q3bSh h L Sz) Rf Wf) hsum m hm
    have h2 : 2^h ≤ 2*((n+1)*4^n) := by
      have : 2^h ≤ 4^n := by
        calc 2^h ≤ 2^(2*n) := Nat.pow_le_pow_right (by norm_num) (by have := hD.hn; omega)
          _ = 4^n := by rw [pow_mul]; norm_num
      have : 4^n ≤ (n+1)*4^n := Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact le_trans (by exact_mod_cast h1.trans h2) hw
  have hshn : h2q3bSh h L Sz i ≤ n := by
    have := h2q3bSh_le h L Sz hD.s0 hD.sm hD.sL i (by omega); have := hD.hn; omega
  have h2n : ((2*n : ℕ) : ℤ) ≤ lim.word := by
    have : 2*n ≤ 2*((n+1)*4^n) := by
      have : n ≤ (n+1)*4^n := by nlinarith [Nat.one_le_pow n 4 (by norm_num)]
      omega
    exact le_trans (by exact_mod_cast this) hw
  unfold h2q3bUpd3
  refine h2q3bGuard_iends a4 a6 (fun hlt => ?_) (fun hge => ?_) (by omega)
  · refine ⟨l, rfl, ?_, fun _ _ _ _ => rfl, subset_rfl⟩
    have : h2q3bTC j (h2q3bSh h L Sz) Rf Wf i = 1 := by unfold h2q3bTC; rw [if_neg (by omega)]
    simp only [Finset.prod_range_succ, this, Nat.mul_one]; exact a5
  · have hT : h2q3bTC j (h2q3bSh h L Sz) Rf Wf i = (h2q3bSh h L Sz i).choose (Rf i + Wf i) := by
      unfold h2q3bTC; rw [if_pos hge]
    have e5 : l.getD 5 0 = ((∏ k ∈ Finset.range i, h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) := a5
    have e7 : l.getD 7 0 = (Rf i : ℤ) := a7
    have e8 : l.getD 8 0 = (Wf i : ℤ) := a8
    have e9 : l.getD 9 0 = ((h2q3bSh h L Sz i : ℕ) : ℤ) := a9
    have hbin := h2q3bBinom_imeets (lim := lim) (P := P) (d := d+1) (μ := μ) (r := r')
      (addr := pb) (pDiv := pDiv) (a := h2q3bSh h L Sz i) (b := Rf i + Wf i) (n := n) hS hPb hPd hd1
      hshn hw
    have hRW := hD.bR i hi
    have hWW := hD.bW i hi
    refine IEnds.callToThen (l := l) (x := 11) hbin ⟨?_, ?_⟩ ?_ hd ?_ ?_
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · simp [Expr.Safe]
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, e7, e8]
        refine ⟨trivial, trivial, ?_⟩
        rw [abs_le]; push_cast at h2n; constructor <;> omega
    · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, frame, e7, e8, e9]
      push_cast; rfl
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> exact reads_reg rfl
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
      generalize 200*(n+1)^2 = B
      omega
    · rintro ret μ' r3 ⟨h1, h2, h3⟩
      subst h2 h3
      have f5 : frame (setLocal l 11 ret) 5 = ((∏ k ∈ Finset.range i, h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) := by
        simpa [frame_setLocal_get, frame] using e5
      have f11 : frame (setLocal l 11 ret) 11 = ret := by simp [frame_setLocal_get, frame]
      have g5 : (setLocal l 11 ret).getD 5 0 = ((∏ k ∈ Finset.range i, h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) := f5
      have g11 : (setLocal l 11 ret).getD 11 0 = ret := f11
      have hv : ((∏ k ∈ Finset.range i, h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) * ret =
          ((∏ k ∈ Finset.range (i+1), h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) := by
        rw [h1, Finset.prod_range_succ, hT]; push_cast; ring
      refine IEnds.setTo (l := setLocal l 11 ret) (x := 5)
        ((∏ k ∈ Finset.range (i+1), h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) ⟨?_, ?_⟩
        ⟨trivial, trivial⟩ (by simp [Expr.cost]; generalize 200*(n+1)^2 = B; omega) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, g5, g11, hv]
        refine ⟨trivial, trivial, ?_⟩
        rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hprod (i+1) (by omega)
      · simp only [Expr.val, Op.eval, frame, g5, g11, hv]
      · refine ⟨setLocal (setLocal l 11 ret) 5 ((∏ k ∈ Finset.range (i+1), h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ),
          rfl, ?_, ?_, subset_rfl⟩
        · simp [frame_setLocal_get, frame]
        · intro x hx h10 h11
          simp [frame_setLocal_get, frame, hx, h11]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP3bFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): size facts of the aggregates
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3bFacts {n h L j : ℕ} {Rf Wf Sz : ℕ → ℕ} (hs0 : Sz 0 = 0) (hsm : Monotone Sz)
    (hsL : Sz L ≤ h) (hhn : h ≤ n) (hbR : ∀ i ≤ L, Rf i ≤ n) (hbW : ∀ i ≤ L, Wf i ≤ n)
    (hW0 : ∀ i < j, Wf i = 0) :
    let Sh := h2q3bSh h L Sz
    let ws := ∑ k ∈ Finset.range (L+1), Wf k
    let po := ∑ k ∈ Finset.range (L+1), h2q3bTP j Sh Rf k
    let pe := ∏ k ∈ Finset.range (L+1), h2q3bTE j Sh Rf Wf k
    let pc := ∏ k ∈ Finset.range (L+1), h2q3bTC j Sh Rf Wf k
    let sr := ∑ k ∈ Finset.range (L+1), h2q3bTS j Rf Wf k
    ws ≤ 2*n*(L+1) ∧ sr ≤ 2*n*(L+1) ∧ po ≤ n ∧
    (pe = 0 ∨ ws ≤ n) ∧ (pc = 0 ∨ sr ≤ n) ∧
    pe*4^ws ≤ 8^n ∧ pc*4^sr ≤ 8^n ∧ (po.choose ws)*4^ws ≤ 8^n ∧
    (pe = 0 ∨ pe*4^ws ≤ 8^n) ∧ (pc = 0 ∨ pc*4^sr ≤ 8^n) ∧
    (po.choose ws = 0 ∨ (po.choose ws)*4^ws ≤ 8^n) := by
  intro Sh ws po pe pc sr
  have hsum := h2q3bSh_sum h L Sz hs0 hsm hsL
  have hws : ws ≤ 2*n*(L+1) := by
    have := h2q3bSum_le_mul Wf n (L+1) (fun k hk => hbW k (by omega))
    exact le_trans this (by nlinarith [Nat.zero_le n])
  have hterm : ∀ k < L+1, h2q3bTS j Rf Wf k ≤ 2*n := fun k hk => by
    unfold h2q3bTS; split_ifs
    · have := hbR k (by omega); have := hbW k (by omega); omega
    · omega
  have hsr : sr ≤ 2*n*(L+1) := by
    have := h2q3bSum_le_mul (fun k => h2q3bTS j Rf Wf k) (2*n) (L+1) (fun k hk => hterm k (by omega))
    exact le_trans this (by nlinarith [Nat.zero_le n])
  have hpo : po ≤ h := h2q3bSumP_le L h Sh _ (h2q3bTP_le j Sh Rf) hsum (L+1) le_rfl
  have hpe2 : pe ≤ 2^h := h2q3bProd_le L h Sh _ (h2q3bTE_le j Sh Rf Wf) hsum (L+1) le_rfl
  have hpc2 : pc ≤ 2^h := h2q3bProd_le L h Sh _ (h2q3bTC_le j Sh Rf Wf) hsum (L+1) le_rfl
  have hpeW : pe = 0 ∨ ws ≤ h := by
    by_cases h0 : pe = 0
    · exact Or.inl h0
    · exact Or.inr (h2q3bWsum_le_of_E j L h Sh Rf Wf hW0 hsum h0)
  have hpcS : pc = 0 ∨ sr ≤ h := by
    by_cases h0 : pc = 0
    · exact Or.inl h0
    · exact Or.inr (h2q3bSrw_le_of_C j L h Sh Rf Wf hsum h0)
  have h8 : 8^h ≤ 8^n := h2q3bNum_eight_le h n hhn
  have hE : pe*4^ws ≤ 8^n := by
    rcases hpeW with h0 | h0
    · simp [h0]
    · exact (h2q3bNum_mul4 hpe2 h0).trans h8
  have hC : pc*4^sr ≤ 8^n := by
    rcases hpcS with h0 | h0
    · simp [h0]
    · exact (h2q3bNum_mul4 hpc2 h0).trans h8
  have hA : (po.choose ws)*4^ws ≤ 8^n := by
    by_cases hlt : po < ws
    · rw [Nat.choose_eq_zero_of_lt hlt]; simp
    · have h1 : po.choose ws ≤ 2^h := (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hpo)
      exact (h2q3bNum_mul4 h1 (by omega)).trans h8
  refine ⟨hws, hsr, hpo.trans hhn, ?_, ?_, hE, hC, hA, ?_, ?_, ?_⟩
  · rcases hpeW with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (h0.trans hhn)
  · rcases hpcS with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (h0.trans hhn)
  · exact Or.inr hE
  · exact Or.inr hC
  · exact Or.inr hA

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP3bTail` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): the tail of the main body

Stores `K`, `tK`, `tR` once `elig`, `above`, `compat`, `Λ` and `⌊elig/(4n+2)⌋` are in registers.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3bTail (b : ℕ) : Stmt :=
  .ite (v 11 <' k 1) (.set 11 (k 1)) .skip ;;
  .store (v 0 +' k 8) (v 11) ;;
  .set 12 (k 1) ;;
  .ite (v 6 <' k 1) .skip (.call (b+2) [v 10 *' (v 9 +' v 6), v 6] 12 ;; .set 12 (v 12 +' k 1)) ;;
  .store (v 0 +' k 9) (v 12) ;;
  .set 13 (k 1) ;;
  .ite (v 6 <' k 1) .skip (.call (b+2) [v 10 *' (v 7 +' v 6), v 6] 13 ;; .set 13 (v 13 +' k 1)) ;;
  .store (v 0 +' k 10) (v 13)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3b_readsList {σ : State} {r : Set ℤ} {args : List Expr}
    (h : ∀ e ∈ args, oracleNativeRegisterExpr e = true) :
    ∀ e ∈ args, OracleNativeExpressionReads σ r e := fun e he => reads_reg (h e he)

theorem h2q3b_iteLt1 {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T i : ℕ} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} (hs : |frame l i| ≤ lim.word) (hw : 1 ≤ lim.word)
    (h₁ : frame l i < 1 → IEnds lim P d s₁ ⟨frame l, μ⟩ r (T-4) Q)
    (h₂ : ¬ frame l i < 1 → IEnds lim P d s₂ ⟨frame l, μ⟩ r (T-4) Q) (hT : 4 ≤ T) :
    IEnds lim P d (.ite (v i <' k 1) s₁ s₂) ⟨frame l, μ⟩ r T Q := by
  refine IEnds.ite ?_ ?_ (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost]; omega)
  · simp [Cond.Safe, Expr.Safe, frame, abs_le] at hs ⊢
    exact hw
  · exact (condReads_reg (a := v i) (b := k 1) rfl rfl).1
  · simp [Cond.Holds, Expr.val, frame] at hc
    have := h₁ (by simpa [frame] using hc)
    simpa [Cond.cost, Expr.cost] using this
  · simp [Cond.Holds, Expr.val, frame] at hc
    have := h₂ (by simpa [frame] using hc)
    simpa [Cond.cost, Expr.cost] using this

theorem h2q3bTail_iends {b u n L el cp ab lam T : ℕ} {x1 x3 x4 x5 x8 : ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hS : Std lim) (hd : d + 1 < lim.depth)
    (hP2 : P[b+2]? = some (h2q3bBdivBody (b+9))) (hP9 : P[b+9]? = some h2q3sDivBody)
    (hsp : u + 10 < lim.space)
    (hWn : (n : ℤ) ≤ lim.word) 
    (hWel : (el : ℤ) ≤ lim.word) (hWcp : (cp : ℤ) ≤ lim.word) (hWab : (ab : ℤ) ≤ lim.word)
    (hWlam : (lam : ℤ) ≤ lim.word)
    (hWK : ((max 1 (el/(4*n+2)) : ℕ) : ℤ) ≤ lim.word)
    (hWq : ((el/(4*n+2) : ℕ) : ℤ) ≤ lim.word)
    (hN4 : ((4*(lam*(ab+el)) : ℕ) : ℤ) ≤ lim.word) (hN4' : ((4*(lam*(cp+el)) : ℕ) : ℤ) ≤ lim.word)
    (hWab' : ((ab+el : ℕ) : ℤ) ≤ lim.word) (hWcp' : ((cp+el : ℕ) : ℤ) ≤ lim.word)
    (hD2 : ((2*el : ℕ) : ℤ) ≤ lim.word) (M : ℕ)
    (hNM : lam*(ab+el) < 2^M) (hNM' : lam*(cp+el) < 2^M)
    (hT : 2*(100*(M+1)+100) + 400 ≤ T) :
    IEnds lim P d (h2q3bTail b)
      ⟨frame [(u : ℤ), x1, (n : ℤ), x3, x4, x5, (el : ℤ), (cp : ℤ), x8, (ab : ℤ), (lam : ℤ),
        ((el/(4*n+2) : ℕ) : ℤ)], μ⟩ r T
      (fun σ' r' => σ'.mem = Function.update (Function.update (Function.update μ (u+8)
        ((max 1 (el/(4*n+2)) : ℕ) : ℤ)) (u+9) ((lam*(ab+el)/el + 1 : ℕ) : ℤ))
        (u+10) ((lam*(cp+el)/el + 1 : ℕ) : ℤ) ∧ r ⊆ r') := by
  have h100 := hS.const_le
  have hspW := hS.space_le
  unfold h2q3bTail
  generalize el/(4*n+2) = q at *
  refine IEnds.seq (T₁ := 8) (Q₁ := fun σ' r' => σ' = ⟨frame [(u : ℤ), x1, (n : ℤ), x3, x4, x5, (el : ℤ),
    (cp : ℤ), x8, (ab : ℤ), (lam : ℤ), ((max 1 q : ℕ) : ℤ)], μ⟩ ∧ r' = r) ?_ ?_ (by omega)
  · refine h2q3b_iteLt1 (by simp [frame, abs_le]; omega) (by omega) (fun hlt => ?_) (fun hlt => ?_)
      (by omega)
    · have hq0 : q = 0 := by simp [frame] at hlt; omega
      refine IEnds.setTo 1 ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩ (reads_reg rfl)
        (by simp [Expr.cost]) ?_
      refine ⟨?_, rfl⟩
      simp [setLocal, hq0]
    · have hq0 : 1 ≤ q := by simp [frame] at hlt; omega
      have hm : max 1 q = q := by omega
      refine IEnds.skip ⟨?_, rfl⟩
      simp [hm]
  rintro σ' r' ⟨rfl, h2⟩
  rw [h2]
  generalize hK : max 1 q = K at *
  have e1 := hWab'; have e2 := hWcp'; push_cast at e1 e2
  have hspW' : (u:ℤ) + 10 < lim.word := by omega
  have hNab4 : 4*((lam:ℤ)*((ab:ℤ)+el)) ≤ lim.word := by have := hN4; push_cast at this; exact this
  have hNcp4 : 4*((lam:ℤ)*((cp:ℤ)+el)) ≤ lim.word := by have := hN4'; push_cast at this; exact this
  have hNab : (lam:ℤ)*((ab:ℤ)+el) ≤ lim.word := by
    have := hN4; push_cast at this
    have : 0 ≤ (lam:ℤ)*((ab:ℤ)+el) := by positivity
    omega
  have hNcp : (lam:ℤ)*((cp:ℤ)+el) ≤ lim.word := by
    have := hN4'; push_cast at this
    have : 0 ≤ (lam:ℤ)*((cp:ℤ)+el) := by positivity
    omega
  have hc12 : (K : ℤ) ≤ lim.word := by exact_mod_cast hWK
  -- store K
  refine IEnds.storeToThen (u+8) (K : ℤ) ⟨⟨by simp [Expr.Safe, frame, abs_le] <;> omega,
    by simp [Expr.val, frame]⟩, ⟨by simp [Expr.Safe, frame, abs_le] <;> omega, by simp [Expr.val, frame]⟩,
    by omega⟩ (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.setToThen (l := [(u : ℤ), x1, (n : ℤ), x3, x4, x5, (el : ℤ), (cp : ℤ), x8, (ab : ℤ),
    (lam : ℤ), (K : ℤ)]) 1 ⟨by simp [Expr.Safe] <;> omega, by simp [Expr.val]⟩ (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  simp only [setLocal, Expr.cost]
  refine IEnds.seq (T₁ := (100*(M+1)+100)+30) (Q₁ := fun σ' r' => σ' = ⟨frame [(u : ℤ), x1, (n : ℤ), x3, x4, x5, (el : ℤ), (cp : ℤ), x8, (ab : ℤ), (lam : ℤ), (K : ℤ), (((lam*(ab+el))/el+1 : ℕ):ℤ)], (Function.update μ (u+8) (K:ℤ))⟩ ∧ r' = (insert ((u+8:ℕ):ℤ) r)) ?_ ?_ (by omega)
  · refine h2q3b_iteLt1 (by simp [frame, abs_le] <;> omega) (by omega) (fun hlt => ?_) (fun hlt => ?_) (by omega)
    · have hel : el = 0 := by simp [frame] at hlt; omega
      subst hel
      refine IEnds.skip ⟨?_, rfl⟩
      simp
    · have hel : 1 ≤ el := by simp [frame] at hlt; omega
      refine IEnds.callToThen (x := 12) (h2q3bBdiv_imeets (d := d+1) (μ := _) (r := _) (addr := b+2)
        (pDiv := b+9) (N := (lam*(ab+el))) (D := el) (M := M) hS hP2 hP9 hd hel hNM hN4 hD2 |>.mono
        (T' := 100*(M+1)+100) (by omega) (fun _ _ _ h => h)) ⟨?_, ?_⟩ (h2q3b_readsList (by decide))
        (by omega) ?_ ?_
      · simp [Expr.Safe, frame, abs_le]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [abs_of_nonneg (by positivity)]
        exact hNab
      · simp [Expr.val, frame]
      · simp [Expr.cost] <;> omega
      rintro ret μ' r'' ⟨h1, h2, h3⟩
      subst h1 h2 h3
      simp only [setLocal]
      have hdv : (lam:ℤ)*((ab:ℤ)+el)/el ≤ (lam:ℤ)*((ab:ℤ)+el) := Int.ediv_le_self _ (by positivity)
      have hdv0 : 0 ≤ (lam:ℤ)*((ab:ℤ)+el)/el := Int.ediv_nonneg (by positivity) (by positivity)
      refine IEnds.setTo ((((lam*(ab+el))/el+1 : ℕ)) : ℤ) ⟨by simp [Expr.Safe, frame, abs_le] <;> omega,
        by simp [Expr.val, frame]⟩ (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
      refine ⟨?_, rfl⟩
      simp only [setLocal]
  rintro σ' r' ⟨rfl, h2⟩
  rw [h2]
  have hTKW : ((lam*(ab+el)/el+1 : ℕ) : ℤ) ≤ lim.word := by
    have h1 := Nat.div_le_self (lam*(ab+el)) el
    have h4 := hN4
    generalize lam*(ab+el) = N at h1 h4 ⊢
    have h6 : N/el+1 ≤ N+1 := by omega
    have h7 : ((N+1:ℕ):ℤ) ≤ lim.word := by push_cast at h4 ⊢; omega
    exact le_trans (by exact_mod_cast h6) h7
  generalize hTK : lam*(ab+el)/el+1 = TK at *
  refine IEnds.storeToThen (u+9) (TK : ℤ) ⟨⟨by simp [Expr.Safe, frame, abs_le] <;> omega,
    by simp [Expr.val, frame]⟩, ⟨by simp [Expr.Safe, frame, abs_le] <;> omega, by simp [Expr.val, frame]⟩,
    by omega⟩ (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.setToThen (l := [(u : ℤ), x1, (n : ℤ), x3, x4, x5, (el : ℤ), (cp : ℤ), x8, (ab : ℤ),
    (lam : ℤ), (K : ℤ), (TK : ℤ)]) 1 ⟨by simp [Expr.Safe] <;> omega, by simp [Expr.val]⟩ (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  simp only [setLocal, Expr.cost]
  refine IEnds.seq (T₁ := (100*(M+1)+100)+30) (Q₁ := fun σ' r' => σ' = ⟨frame [(u : ℤ), x1, (n : ℤ), x3, x4, x5, (el : ℤ), (cp : ℤ), x8, (ab : ℤ), (lam : ℤ), (K : ℤ), (TK : ℤ), (((lam*(cp+el))/el+1 : ℕ):ℤ)], (Function.update (Function.update μ (u+8) (K:ℤ)) (u+9) (TK:ℤ))⟩ ∧ r' = (insert ((u+9:ℕ):ℤ) (insert ((u+8:ℕ):ℤ) r))) ?_ ?_ (by omega)
  · refine h2q3b_iteLt1 (by simp [frame, abs_le] <;> omega) (by omega) (fun hlt => ?_) (fun hlt => ?_) (by omega)
    · have hel : el = 0 := by simp [frame] at hlt; omega
      subst hel
      refine IEnds.skip ⟨?_, rfl⟩
      simp
    · have hel : 1 ≤ el := by simp [frame] at hlt; omega
      refine IEnds.callToThen (x := 13) (h2q3bBdiv_imeets (d := d+1) (μ := _) (r := _) (addr := b+2)
        (pDiv := b+9) (N := (lam*(cp+el))) (D := el) (M := M) hS hP2 hP9 hd hel hNM' hN4' hD2 |>.mono
        (T' := 100*(M+1)+100) (by omega) (fun _ _ _ h => h)) ⟨?_, ?_⟩ (h2q3b_readsList (by decide))
        (by omega) ?_ ?_
      · simp [Expr.Safe, frame, abs_le]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [abs_of_nonneg (by positivity)]
        exact hNcp
      · simp [Expr.val, frame]
      · simp [Expr.cost] <;> omega
      rintro ret μ' r'' ⟨h1, h2, h3⟩
      subst h1 h2 h3
      simp only [setLocal]
      have hdv : (lam:ℤ)*((cp:ℤ)+el)/el ≤ (lam:ℤ)*((cp:ℤ)+el) := Int.ediv_le_self _ (by positivity)
      have hdv0 : 0 ≤ (lam:ℤ)*((cp:ℤ)+el)/el := Int.ediv_nonneg (by positivity) (by positivity)
      refine IEnds.setTo ((((lam*(cp+el))/el+1 : ℕ)) : ℤ) ⟨by simp [Expr.Safe, frame, abs_le] <;> omega,
        by simp [Expr.val, frame]⟩ (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
      refine ⟨?_, rfl⟩
      simp only [setLocal]
  rintro σ' r' ⟨rfl, h2⟩
  rw [h2]
  have hTRW : ((lam*(cp+el)/el+1 : ℕ) : ℤ) ≤ lim.word := by
    have h1 := Nat.div_le_self (lam*(cp+el)) el
    have h4 := hN4'
    generalize lam*(cp+el) = N at h1 h4 ⊢
    have h6 : N/el+1 ≤ N+1 := by omega
    have h7 : ((N+1:ℕ):ℤ) ≤ lim.word := by push_cast at h4 ⊢; omega
    exact le_trans (by exact_mod_cast h6) h7
  generalize hTR : lam*(cp+el)/el+1 = TR at *
  refine IEnds.storeTo (u+10) (TR : ℤ) ⟨⟨by simp [Expr.Safe, frame, abs_le] <;> omega,
    by simp [Expr.val, frame]⟩, ⟨by simp [Expr.Safe, frame, abs_le] <;> omega, by simp [Expr.val, frame]⟩,
    by omega⟩ (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨rfl, ?_⟩
  intro z hz
  simp [hz]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP3bMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): the main body

Frame `[u, sc, n, L, Σw, pout, ∏E, ∏C, Σ(ρ+w), C(pout,Σw), Λ, K, tK, tR]`.
Library layout from `b`: `main, binom, bdiv, pwm, aggW, aggP, aggE, aggC, aggS, div`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3bMainBody (b : ℕ) : Stmt :=
  .set 2 (M (v 0)) ;; .set 3 (M (v 0 +' k 2)) ;;
  .call (b+4) [v 0] 4 ;; .call (b+5) [v 0] 5 ;; .call (b+6) [v 0] 6 ;;
  .call (b+7) [v 0] 7 ;; .call (b+8) [v 0] 8 ;;
  .call (b+3) [v 6, k 4, v 4] 6 ;; .call (b+3) [v 7, k 4, v 8] 7 ;;
  .call (b+1) [v 5, v 4] 9 ;; .call (b+3) [v 9, k 4, v 4] 9 ;;
  .call (b+3) [k 1, v 2 +' k 2, v 3 +' k 8] 10 ;;
  .call (b+9) [v 6, v 2 *' k 4 +' k 2, v 2 *' k 3] 11 ;;
  h2q3bTail b

/-- The five aggregates. -/
def h2q3bAggW : Stmt := h2q3bAggBody 0 h2q3bUpd0
def h2q3bAggP : Stmt := h2q3bAggBody 0 h2q3bUpd1
def h2q3bAggE (b : ℕ) : Stmt := h2q3bAggBody 1 (h2q3bUpd2 (b+1))
def h2q3bAggC (b : ℕ) : Stmt := h2q3bAggBody 1 (h2q3bUpd3 (b+1))
def h2q3bAggS : Stmt := h2q3bAggBody 0 h2q3bUpd4

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The five aggregates as `IMeets`, for every larger live set. -/
theorem h2q3bAggs {b u n h L j : ℕ} {Rf Wf Sz : ℕ → ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim)
    (hD : H2q3bData lim μ r u n h L j Rf Wf Sz)
    (hLn : ((2*n*(L+1)+3 : ℕ) : ℤ) ≤ lim.word)
    (hw : ((2*((n+1)*4^n) : ℕ) : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (hd1 : d+2 < lim.depth)
    (hP1 : P[b+1]? = some (h2q3bBinomBody (b+9))) (hP9 : P[b+9]? = some h2q3sDivBody)
    (hP4 : P[b+4]? = some h2q3bAggW) (hP5 : P[b+5]? = some h2q3bAggP)
    (hP6 : P[b+6]? = some (h2q3bAggE b)) (hP7 : P[b+7]? = some (h2q3bAggC b))
    (hP8 : P[b+8]? = some h2q3bAggS) (r' : Set ℤ) (hr : r ⊆ r') :
    IMeets lim P (b+4) (d+1) [(u : ℤ)] μ r' ((L+1)*(200*(n+1)^2+450)+300)
      (fun ret μ' r'' => ret = ((∑ k ∈ Finset.range (L+1), Wf k : ℕ) : ℤ) ∧ μ' = μ ∧ r' ⊆ r'') ∧
    IMeets lim P (b+5) (d+1) [(u : ℤ)] μ r' ((L+1)*(200*(n+1)^2+450)+300)
      (fun ret μ' r'' => ret = ((∑ k ∈ Finset.range (L+1), h2q3bTP j (h2q3bSh h L Sz) Rf k : ℕ) : ℤ) ∧
        μ' = μ ∧ r' ⊆ r'') ∧
    IMeets lim P (b+6) (d+1) [(u : ℤ)] μ r' ((L+1)*(200*(n+1)^2+450)+300)
      (fun ret μ' r'' => ret = ((∏ k ∈ Finset.range (L+1), h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) ∧
        μ' = μ ∧ r' ⊆ r'') ∧
    IMeets lim P (b+7) (d+1) [(u : ℤ)] μ r' ((L+1)*(200*(n+1)^2+450)+300)
      (fun ret μ' r'' => ret = ((∏ k ∈ Finset.range (L+1), h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) ∧
        μ' = μ ∧ r' ⊆ r'') ∧
    IMeets lim P (b+8) (d+1) [(u : ℤ)] μ r' ((L+1)*(200*(n+1)^2+450)+300)
      (fun ret μ' r'' => ret = ((∑ k ∈ Finset.range (L+1), h2q3bTS j Rf Wf k : ℕ) : ℤ) ∧
        μ' = μ ∧ r' ⊆ r'') := by
  have hD' := hD.mono hr
  have hc : (1:ℕ) ≤ 1 := le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (h2q3bAgg_imeets (d := d+1) hS hP4 hD' (by simp) (by omega)
      (h2q3bUpd0_spec hS hD' hLn)).mono ?_ (fun _ _ _ h => h)
    nlinarith [Nat.zero_le L, Nat.zero_le n]
  · refine (h2q3bAgg_imeets (d := d+1) hS hP5 hD' (by simp) (by omega)
      (h2q3bUpd1_spec hS hD')).mono ?_ (fun _ _ _ h => h)
    nlinarith [Nat.zero_le L, Nat.zero_le n]
  · refine (h2q3bAgg_imeets (d := d+1) hS hP6 hD' (by simp) (by omega)
      (h2q3bUpd2_spec (pb := b+1) (pDiv := b+9) hS hD' hw hd hd1 hP1 hP9)).mono ?_ (fun _ _ _ h => h)
    nlinarith [Nat.zero_le L, Nat.zero_le n]
  · refine (h2q3bAgg_imeets (d := d+1) hS hP7 hD' (by simp) (by omega)
      (h2q3bUpd3_spec (pb := b+1) (pDiv := b+9) hS hD' hw hd hd1 hP1 hP9)).mono ?_ (fun _ _ _ h => h)
    nlinarith [Nat.zero_le L, Nat.zero_le n]
  · refine (h2q3bAgg_imeets (d := d+1) hS hP8 hD' (by simp) (by omega)
      (h2q3bUpd4_spec hS hD' hLn)).mono ?_ (fun _ _ _ h => h)
    nlinarith [Nat.zero_le L, Nat.zero_le n]

/-- The eligible count as machine arithmetic. -/
def h2q3bEl (j L h : ℕ) (Sz Rf Wf : ℕ → ℕ) : ℕ :=
  (∏ k ∈ Finset.range (L+1), h2q3bTE j (h2q3bSh h L Sz) Rf Wf k) * 4^(∑ k ∈ Finset.range (L+1), Wf k)

def h2q3bAb (j L h : ℕ) (Sz Rf Wf : ℕ → ℕ) : ℕ :=
  (∑ k ∈ Finset.range (L+1), h2q3bTP j (h2q3bSh h L Sz) Rf k).choose
    (∑ k ∈ Finset.range (L+1), Wf k) * 4^(∑ k ∈ Finset.range (L+1), Wf k)

def h2q3bCp (j L h : ℕ) (Sz Rf Wf : ℕ → ℕ) : ℕ :=
  (∏ k ∈ Finset.range (L+1), h2q3bTC j (h2q3bSh h L Sz) Rf Wf k) *
    4^(∑ k ∈ Finset.range (L+1), h2q3bTS j Rf Wf k)

/-- The three results. -/
def h2q3bKv (n j L h : ℕ) (Sz Rf Wf : ℕ → ℕ) : ℕ :=
  max 1 (h2q3bEl j L h Sz Rf Wf / (4*n+2))
def h2q3bTK (n j L h : ℕ) (Sz Rf Wf : ℕ → ℕ) : ℕ :=
  (n+2)^(L+8) * (h2q3bAb j L h Sz Rf Wf + h2q3bEl j L h Sz Rf Wf) / h2q3bEl j L h Sz Rf Wf + 1
def h2q3bTR (n j L h : ℕ) (Sz Rf Wf : ℕ → ℕ) : ℕ :=
  (n+2)^(L+8) * (h2q3bCp j L h Sz Rf Wf + h2q3bEl j L h Sz Rf Wf) / h2q3bEl j L h Sz Rf Wf + 1

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3b_hx {x y N : ℕ} {W : ℤ} (h : x = 0 ∨ y ≤ N) (hN : (N : ℤ) ≤ W) :
    x = 0 ∨ (y : ℤ) ≤ W := h.imp id fun h => le_trans (by exact_mod_cast h) hN

theorem h2q3b_divN {el n : ℕ} (h : el ≤ 8^n) : el < (4*n+2)*2^(3*n) := by
  have h8 : (8:ℕ)^n = 2^(3*n) := by rw [pow_mul]; norm_num
  have := Nat.one_le_two_pow (n := 3*n)
  rw [h8] at h
  have h2 : 2^(3*n) < (4*n+2)*2^(3*n) := by
    have : 1*2^(3*n) < (4*n+2)*2^(3*n) := Nat.mul_lt_mul_of_pos_right (by omega) this
    simpa using this
  omega

theorem h2q3b_n3_le (n : ℕ) : 3*n ≤ 2*((4*n+2)*2^(3*n)) := by
  have h1 : 3*n ≤ 2^(3*n) := (Nat.lt_two_pow_self (n := 3*n)).le
  have h2 : 2^(3*n) ≤ (4*n+2)*2^(3*n) := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem h2q3b_Tarith {n L T Tg Tp Tb Td Tq : ℕ}
    (hTq : Tq = 100*((n+1)*(L+8)+3*n+2+1)+100)
    (hT : 5*Tg + 4*Tp + Tb + Td + 2*Tq + 1000 ≤ T) :
    2*(100*(((n+1)*(L+8)+3*n+2)+1)+100) + 400 ≤ T - (5*Tg + 4*Tp + Tb + Td + 400) := by
  apply Nat.le_sub_of_add_le
  have : 2*(100*(((n+1)*(L+8)+3*n+2)+1)+100) = 2*Tq := by rw [hTq]
  rw [this]; clear this hTq
  linarith

theorem h2q3b_two8 (n : ℕ) : 2*8^n ≤ 2*((4*n+2)*2^(3*n)) := by
  have h8 : (8:ℕ)^n = 2^(3*n) := by rw [pow_mul]; norm_num
  rw [h8]
  have := Nat.le_mul_of_pos_left (2^(3*n)) (show 0 < 4*n+2 by omega)
  omega

theorem h2q3b_n4_le (n : ℕ) : 4*n+2 ≤ 2*((4*n+2)*2^(3*n)) := by
  have h2 : 1 ≤ 2^(3*n) := Nat.one_le_two_pow
  nlinarith

theorem h2q3bMain_iends {b u sc n h L j T : ℕ} {Rf Wf Sz : ℕ → ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hS : Std lim) (hD : H2q3bData lim μ r u n h L j Rf Wf Sz)
    (hW0 : ∀ i < j, Wf i = 0)
    (hword : (((n+2)^(L+8)*2^(14*n+10) : ℕ) : ℤ) ≤ lim.word) (hdep : d+3 ≤ lim.depth)
    (hP1 : P[b+1]? = some (h2q3bBinomBody (b+9))) (hP2 : P[b+2]? = some (h2q3bBdivBody (b+9)))
    (hP3 : P[b+3]? = some h2q3bPwmBody) (hP9 : P[b+9]? = some h2q3sDivBody)
    (hP4 : P[b+4]? = some h2q3bAggW) (hP5 : P[b+5]? = some h2q3bAggP)
    (hP6 : P[b+6]? = some (h2q3bAggE b)) (hP7 : P[b+7]? = some (h2q3bAggC b))
    (hP8 : P[b+8]? = some h2q3bAggS)
    (hT : 5*((L+1)*(200*(n+1)^2+450)+300) + 4*(14*(2*n*(L+1)+L+11)+14) + (200*(n+1)^2+40) +
      40*(3*n+1) + 2*(100*((n+1)*(L+8)+3*n+2+1)+100) + 1000 ≤ T) :
    IEnds lim P d (h2q3bMainBody b) ⟨frame [(u : ℤ), (sc : ℤ)], μ⟩ r T fun σ' r' =>
      σ'.mem = Function.update (Function.update (Function.update μ (u+8)
        ((h2q3bKv n j L h Sz Rf Wf : ℕ) : ℤ)) (u+9) ((h2q3bTK n j L h Sz Rf Wf : ℕ) : ℤ))
        (u+10) ((h2q3bTR n j L h Sz Rf Wf : ℕ) : ℤ) ∧ r ⊆ r' := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hsp := hD.sp
  have hLn' := h2q3bNum_lln n L
  have hbin' := h2q3bNum_binom n L
  have hLn : ((2*n*(L+1)+3 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hLn') hword
  have hw : ((2*((n+1)*4^n) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hbin') hword
  have hag := fun r' (hr' : r ⊆ r') => h2q3bAggs (d := d) (b := b) hS hD hLn hw (by omega) (by omega)
    hP1 hP9 hP4 hP5 hP6 hP7 hP8 r' hr'
  have hf := h2q3bFacts (n := n) (h := h) (L := L) (j := j) (Rf := Rf) (Wf := Wf) (Sz := Sz)
    hD.s0 hD.sm hD.sL hD.hn (fun i hi => hD.bR i hi) (fun i hi => hD.bW i hi) hW0
  simp only at hf
  obtain ⟨hws, hsr, hpo, hpeW, hpcS, hE, hC, hA, hE', hC', hA'⟩ := hf
  simp only [h2q3bKv, h2q3bTK, h2q3bTR, h2q3bEl, h2q3bAb, h2q3bCp]
  generalize hwsd : ∑ k ∈ Finset.range (L+1), Wf k = ws at *
  generalize hpod : ∑ k ∈ Finset.range (L+1), h2q3bTP j (h2q3bSh h L Sz) Rf k = po at *
  generalize hped : ∏ k ∈ Finset.range (L+1), h2q3bTE j (h2q3bSh h L Sz) Rf Wf k = pe at *
  generalize hpcd : ∏ k ∈ Finset.range (L+1), h2q3bTC j (h2q3bSh h L Sz) Rf Wf k = pc at *
  generalize hsrd : ∑ k ∈ Finset.range (L+1), h2q3bTS j Rf Wf k = sr at *
  obtain ⟨Tg, hTg⟩ : ∃ Tg, Tg = (L+1)*(200*(n+1)^2+450)+300 := ⟨_, rfl⟩
  obtain ⟨Tp, hTp⟩ : ∃ Tp, Tp = 14*(2*n*(L+1)+L+11)+14 := ⟨_, rfl⟩
  obtain ⟨Tb, hTb⟩ : ∃ Tb, Tb = 200*(n+1)^2+40 := ⟨_, rfl⟩
  obtain ⟨Td, hTd⟩ : ∃ Td, Td = 40*(3*n+1) := ⟨_, rfl⟩
  obtain ⟨Tq, hTq⟩ : ∃ Tq, Tq = 100*((n+1)*(L+8)+3*n+2+1)+100 := ⟨_, rfl⟩
  rw [← hTg, ← hTp, ← hTb, ← hTd, ← hTq] at hT
  have hnW : (n : ℤ) ≤ lim.word := hD.nw
  have hd0 : d < lim.depth := by omega
  unfold h2q3bMainBody
  refine h2q3b_ldThen (l := [(u : ℤ), (sc : ℤ)]) (x := 2) u (by rfl) ⟨by lq_side [], by lq_side []⟩
    (by omega) hD.rn (by simp [Expr.cost] <;> omega) ?_
  rw [hD.mn]
  refine h2q3b_ldThen (x := 3) (u+2) (by rfl) ⟨by lq_side [], by lq_side []⟩
    (by omega) hD.rL (by simp [Expr.cost] <;> omega) ?_
  rw [hD.mL]
  -- the five aggregates
  refine IEnds.callToThen (x := 4) ((hag r le_rfl).1.mono (T' := Tg) hTg.ge (fun _ _ _ h => h)) ⟨?_, ?_⟩ ?_ hd0 ?_ ?_
  · simp [Expr.Safe]
  · simp [Expr.val, frame]
  · intro e he; simp at he; subst he; exact reads_reg rfl
  · simp [Expr.cost]; omega
  rintro ret μ' r1 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr1 := h3
  refine IEnds.callToThen (x := 5) ((hag r1 hr1).2.1.mono (T' := Tg) hTg.ge (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp [Expr.Safe]
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r2 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr2 : r ⊆ r2 := hr1.trans h3
  refine IEnds.callToThen (x := 6) ((hag r2 hr2).2.2.1.mono (T' := Tg) hTg.ge (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp [Expr.Safe]
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r3 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr3 : r ⊆ r3 := hr2.trans h3
  refine IEnds.callToThen (x := 7) ((hag r3 hr3).2.2.2.1.mono (T' := Tg) hTg.ge (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp [Expr.Safe]
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r4 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr4 : r ⊆ r4 := hr3.trans h3
  refine IEnds.callToThen (x := 8) ((hag r4 hr4).2.2.2.2.mono (T' := Tg) hTg.ge (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp [Expr.Safe]
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r5 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr5 : r ⊆ r5 := hr4.trans h3
  have h8W : ((8^n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2q3bNum_word8 n L) hword
  have hwsW : (ws : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : ws ≤ 2*n*(L+1)+3)) hLn
  have hsrW : (sr : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : sr ≤ 2*n*(L+1)+3)) hLn
  -- elig
  refine IEnds.callToThen (x := 6) (h2q3bPwm_imeets (d := d+1) (μ := _) (r := r5) (addr := b+3)
    (x := pe) (b := 4) (e := ws) hS hP3 (by norm_num)
    (h2q3b_hx hE' h8W) hwsW |>.mono (T' := Tp) (by omega) (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    simp [Expr.Safe, frame]; omega
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r6 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr6 : r ⊆ r6 := by rw [h3]; exact hr5
  generalize hel : pe*4^ws = el at *
  -- compat
  refine IEnds.callToThen (x := 7) (h2q3bPwm_imeets (d := d+1) (μ := _) (r := r6) (addr := b+3)
    (x := pc) (b := 4) (e := sr) hS hP3 (by norm_num)
    (h2q3b_hx hC' h8W) hsrW |>.mono (T' := Tp) (by omega) (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    simp [Expr.Safe, frame]; omega
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r7 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr7 : r ⊆ r7 := by rw [h3]; exact hr6
  generalize hcp : pc*4^sr = cp at *
  -- binom
  have hpoW : po ≤ n := hpo
  refine IEnds.callToThen (x := 9) (h2q3bBinom_imeets (d := d+1) (μ := _) (r := r7) (addr := b+1)
    (pDiv := b+9) (a := po) (b := ws) (n := n) hS hP1 hP9 (by omega) hpoW hw |>.mono (T' := Tb)
    (by omega) (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    simp [Expr.Safe]
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r8 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr8 : r ⊆ r8 := by rw [h3]; exact hr7
  -- above
  refine IEnds.callToThen (x := 9) (h2q3bPwm_imeets (d := d+1) (μ := _) (r := r8) (addr := b+3)
    (x := po.choose ws) (b := 4) (e := ws) hS hP3 (by norm_num)
    (h2q3b_hx hA' h8W) hwsW |>.mono (T' := Tp) (by omega) (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    simp [Expr.Safe, frame]; omega
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r9 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr9 : r ⊆ r9 := by rw [h3]; exact hr8
  generalize hab : po.choose ws * 4^ws = ab at *
  -- lambda
  have hlamW : ((1*(n+2)^(L+8) : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by
      have : (n+2)^(L+8) ≤ (n+2)^(L+8)*2^(14*n+10) := Nat.le_mul_of_pos_right _ (by positivity)
      omega)) hword
  have hn2W : ((n+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by
      have h1 : n+2 ≤ (n+2)^(L+8) := Nat.le_self_pow (by omega) _
      have : (n+2)^(L+8) ≤ (n+2)^(L+8)*2^(14*n+10) := Nat.le_mul_of_pos_right _ (by positivity)
      omega)) hword
  have hL8W : ((L+8 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : L+8 ≤ lim.space)) hsw
  refine IEnds.callToThen (x := 10) (h2q3bPwm_imeets (d := d+1) (μ := _) (r := r9) (addr := b+3)
    (x := 1) (b := n+2) (e := L+8) hS hP3 (by omega)
    (Or.inr hlamW) hL8W |>.mono (T' := Tp) (by omega) (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    simp [Expr.Safe, frame]
    have a1 := hn2W; have a2 := hL8W; push_cast at a1 a2
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    omega
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r10 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr10 : r ⊆ r10 := by rw [h3]; exact hr9
  have hdivN : el < (4*n+2)*2^(3*n) := h2q3b_divN hE
  have hdivW : ((2*((4*n+2)*2^(3*n)) : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast h2q3bNum_div3 n L) hword
  have h3nW : ((3*n : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (h2q3b_n3_le n |>.trans (h2q3bNum_div3 n L))) hword
  have h4nW : ((4*n+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (h2q3b_n4_le n |>.trans (h2q3bNum_div3 n L))) hword
  refine IEnds.callToThen (x := 11) (h2q3bDiv_imeets (d := d) (μ := _) (r := r10) (pDiv := b+9)
    (N := el) (D := 4*n+2) (m := 3*n) hS (by omega) hP9 hdivN hdivW h3nW |>.mono (T' := Td) (by omega)
    (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    simp [Expr.Safe, frame]
    have a1 := h3nW; have a2 := h4nW; push_cast at a1 a2
    rw [abs_of_nonneg (by positivity)]
    refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩ <;> omega
  · simp [Expr.val, frame]; constructor <;> ring
  · simp [Expr.cost]; omega
  rintro ret μ' r11 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr11 : r ⊆ r11 := by rw [h3]; exact hr10
  have hn3 := h2q3b_n3_le n
  have hn4 := h2q3b_n4_le n
  have h2e8 : 2*8^n ≤ 2*((4*n+2)*2^(3*n)) := h2q3b_two8 n
  have h8le : (8^n : ℕ) ≥ 1 := Nat.one_le_pow _ _ (by norm_num)
  have hW2 : ∀ x : ℕ, x ≤ 2*8^n → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx.trans (h2e8.trans (h2q3bNum_div3 n L))) hword
  have hlamN : ∀ X : ℕ, X ≤ 2*8^n → ((4*((1*(n+2)^(L+8))*X) : ℕ) : ℤ) ≤ lim.word := fun X hX =>
    le_trans (by exact_mod_cast (by simpa using h2q3bNum_num4 n L X hX)) hword
  have hel8 := hE
  have hab8 := hA
  have hcp8 := hC
  have hdq := Nat.div_le_self el (4*n+2)
  have hTt : 2*(100*(((n+1)*(L+8)+3*n+2)+1)+100) + 400 ≤ T - (5*Tg + 4*Tp + Tb + Td + 400) :=
    h2q3b_Tarith hTq hT
  have hNM1 : (1*(n+2)^(L+8))*(ab+el) < 2^((n+1)*(L+8)+3*n+2) := by
    rw [one_mul]; exact h2q3bNum_num_lt n L (ab+el) (by omega)
  have hNM2 : (1*(n+2)^(L+8))*(cp+el) < 2^((n+1)*(L+8)+3*n+2) := by
    rw [one_mul]; exact h2q3bNum_num_lt n L (cp+el) (by omega)
  refine IEnds.mono (h2q3bTail_iends (d := d) (b := b) (u := u) (n := n) (L := L) (el := el) (cp := cp)
    (ab := ab) (lam := 1*(n+2)^(L+8)) (T := T - (5*Tg + 4*Tp + Tb + Td + 400)) (x1 := (sc : ℤ))
    (x3 := (L : ℤ)) (x4 := (ws : ℤ)) (x5 := (po : ℤ)) (x8 := (sr : ℤ)) (μ := _) (r := r11) hS
    (by omega) hP2 hP9 (by omega)
    hnW (hW2 el (by omega)) (hW2 cp (by omega)) (hW2 ab (by omega)) hlamW
    (hW2 (max 1 (el/(4*n+2))) (by omega)) (hW2 (el/(4*n+2)) (by omega))
    (hlamN (ab+el) (by omega)) (hlamN (cp+el) (by omega))
    (hW2 (ab+el) (by omega)) (hW2 (cp+el) (by omega)) (by
      have := hW2 el (by omega)
      have h2 := hW2 (2*el) (by omega)
      exact_mod_cast h2)
    ((n+1)*(L+8)+3*n+2) hNM1 hNM2 hTt) ?hTle ?_
  case hTle => simp [Expr.cost]; clear * - hT; omega
  rintro σ' r' ⟨h1, h2⟩
  refine ⟨?_, hr11.trans h2⟩
  simpa only [one_mul] using h1

end

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP3bCtx` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): reading and rewriting the context words
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3bCtx_len (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (c1 c2 K tK tR : ℕ) :
    (h2Q3SCtxWords U A ρ c1 c2 K tK tR).length = 11+3*(U.L+1) := by
  simp [h2Q3SCtxWords]; ring

theorem h2q3bCtx_ofFn1 (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (c1 c2 K tK tR i : ℕ)
    (hi : i < U.L+1) :
    (h2Q3SCtxWords U A ρ c1 c2 K tK tR)[11+i]? = some ((ρ ⟨i, hi⟩ : ℕ) : ℤ) := by
  unfold h2Q3SCtxWords
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp)]
  simp [-List.ofFn_succ, List.getElem?_ofFn, hi]

theorem h2q3bCtx_ofFn2 (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (c1 c2 K tK tR i : ℕ)
    (hi : i < U.L+1) :
    (h2Q3SCtxWords U A ρ c1 c2 K tK tR)[11+(U.L+1)+i]? = some ((A.w ⟨i, hi⟩ : ℕ) : ℤ) := by
  unfold h2Q3SCtxWords
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
  simp [-List.ofFn_succ, List.getElem?_ofFn, hi]
  refine ⟨by omega, ?_⟩
  congr 2
  omega

theorem h2q3bCtx_ofFn3 (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (c1 c2 K tK tR i : ℕ)
    (hi : i < U.L+1) :
    (h2Q3SCtxWords U A ρ c1 c2 K tK tR)[11+(U.L+1)+(U.L+1)+i]? = some ((U.sizes i : ℕ) : ℤ) := by
  unfold h2Q3SCtxWords
  rw [List.getElem?_append_right (by simp; omega)]
  simp [-List.ofFn_succ, List.getElem?_ofFn, hi]
  refine ⟨by omega, ?_⟩
  congr 1
  omega

theorem h2q3bCtx_get {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {c1 c2 K tK tR : ℕ}
    {μ : ℕ → ℤ} {u : ℕ} (h : Seg μ u (h2Q3SCtxWords U A ρ c1 c2 K tK tR)) :
    μ u = U.n ∧ μ (u+1) = U.h ∧ μ (u+2) = U.L ∧ μ (u+3) = A.j ∧
    (∀ i ≤ U.L, μ (u+11+i) = h2q3bRf ρ i) ∧ (∀ i ≤ U.L, μ (u+(U.L+12)+i) = h2q3bWf A i) ∧
    (∀ i ≤ U.L, μ (u+(U.L+(U.L+13))+i) = U.sizes i) := by
  have gs : ∀ i z, (h2Q3SCtxWords U A ρ c1 c2 K tK tR)[i]? = some z → μ (u+i) = z := by
    intro i z hz
    obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp hz
    rw [h i hlt, e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact gs 0 _ (by simp [h2Q3SCtxWords])
  · exact gs 1 _ (by simp [h2Q3SCtxWords])
  · exact gs 2 _ (by simp [h2Q3SCtxWords])
  · exact gs 3 _ (by simp [h2Q3SCtxWords])
  · intro i hi
    have := gs _ _ (h2q3bCtx_ofFn1 U A ρ c1 c2 K tK tR i (by omega))
    simp only [h2q3bRf, show i < U.L+1 by omega, dif_pos]
    rw [← this]; ring_nf
  · intro i hi
    have := gs _ _ (h2q3bCtx_ofFn2 U A ρ c1 c2 K tK tR i (by omega))
    simp only [h2q3bWf, show i < U.L+1 by omega, dif_pos]
    rw [← this]; ring_nf
  · intro i hi
    have := gs _ _ (h2q3bCtx_ofFn3 U A ρ c1 c2 K tK tR i (by omega))
    rw [← this]; ring_nf

theorem h2q3bCtx_cat_length {n : ℕ} (L : ℕ) (l : List (Hist n)) :
    (l.flatMap (h2Q3HistWords L)).length = (L+2)*l.length := by
  induction l with
  | nil => simp
  | cons h t ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [h2Q3HistWords, Nat.mul_succ]; ring

theorem h2q3bCtx_words_ne (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (c1 c2 K tK tR K' tK' tR' i : ℕ)
    (hi : i < 8 ∨ 11 ≤ i) :
    (h2Q3SCtxWords U A ρ c1 c2 K' tK' tR')[i]? = (h2Q3SCtxWords U A ρ c1 c2 K tK tR)[i]? := by
  rcases hi with hi | hi
  · unfold h2Q3SCtxWords
    simp only [List.append_assoc]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    interval_cases i <;> simp
  · have e : ∀ K tK tR, h2Q3SCtxWords U A ρ c1 c2 K tK tR =
        [(U.n : ℤ),(U.h : ℤ),(U.L : ℤ),(A.j : ℤ),(c1 : ℤ),((U.catalog A.j).length : ℤ),(c2 : ℤ),
          ((U.catalog U.L).length : ℤ),(K : ℤ),(tK : ℤ),(tR : ℤ)] ++
        (List.ofFn (fun d : Fin (U.L+1) => (ρ d : ℤ)) ++ List.ofFn (fun d : Fin (U.L+1) => (A.w d : ℤ)) ++
          List.ofFn (fun d : Fin (U.L+1) => (U.sizes d.val : ℤ))) := by
      intro K tK tR; unfold h2Q3SCtxWords; simp only [List.append_assoc]
    rw [e K', e K]
    generalize (List.ofFn (fun d : Fin (U.L+1) => (ρ d : ℤ)) ++
      List.ofFn (fun d : Fin (U.L+1) => (A.w d : ℤ)) ++
      List.ofFn (fun d : Fin (U.L+1) => (U.sizes d.val : ℤ))) = T
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
    rfl

theorem h2q3b_seg_transport {mem mem' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg mem a l)
    (hm : ∀ z, a ≤ z → z < a+l.length → mem' z = mem z) : Seg mem' a l := by
  intro i hi
  rw [hm (a+i) (by omega) (by omega)]
  exact h i hi

theorem h2q3b_post {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ μ' : ℕ → ℤ}
    {r r' : Set ℤ} {u top sc K tK tR K' tK' tR' : ℕ}
    (hctx : H2Q3SCtxRaw U Ac ρ K tK tR μ r u top) (hr : r ⊆ r')
    (hμ : μ' = Function.update (Function.update (Function.update μ (u+8) (K' : ℤ)) (u+9) (tK' : ℤ))
      (u+10) (tR' : ℤ)) :
    SameOn (fun z => (z < u+8 ∨ u+11 ≤ z) ∧ (z < sc ∨ sc+(U.n+U.L+8) ≤ z)) μ μ' ∧
    H2Q3SCtxRaw U Ac ρ K' tK' tR' μ' r' u top := by
  obtain ⟨cJ, cL, hseg, hin, hsegJ, hinJ, hJ, hsegL, hinL, hL⟩ := hctx
  have hsame : ∀ z, (z < u+8 ∨ u+11 ≤ z) → μ' z = μ z := by
    intro z hz
    rw [hμ]
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega
  have hdense : ∀ {a l : ℕ}, oracleLightDenseSpan r a l → oracleLightDenseSpan r' a l :=
    fun h i h1 h2 => hr (h i h1 h2)
  refine ⟨fun z hz => hsame z hz.1, cJ, cL, ?_, ⟨hin.1, hin.2.1, hdense hin.2.2⟩, ?_,
    ⟨hinJ.1, hinJ.2.1, hdense hinJ.2.2⟩, hJ, ?_, ⟨hinL.1, hinL.2.1, hdense hinL.2.2⟩, hL⟩
  · intro i hi
    by_cases h8 : i < 8 ∨ 11 ≤ i
    · rw [hsame (u+i) (by omega)]
      have := hseg i (by rw [h2q3bCtx_len] at hi ⊢; simpa using hi)
      rw [this]
      have e := h2q3bCtx_words_ne U Ac ρ cJ cL K tK tR K' tK' tR' i h8
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by rwa [h2q3bCtx_len] at hi ⊢)] at e
      simpa using e.symm
    · have h8' : 8 ≤ i ∧ i < 11 := by omega
      obtain ⟨h1, h2⟩ := h8'
      rw [hμ]
      simp only [Function.update_apply]
      interval_cases i <;> simp [h2Q3SCtxWords]
  · exact h2q3b_seg_transport hsegJ (fun z hz1 hz2 => by
      apply hsame; rw [h2q3bCtx_cat_length] at hz2; omega)
  · exact h2q3b_seg_transport hsegL (fun z hz1 hz2 => by
      apply hsame; rw [h2q3bCtx_cat_length] at hz2; omega)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP3b` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): the part

Library `[main, binom, bdiv, pwm, aggW, aggP, aggE, aggC, aggS, div]`, entry `main` at offset `0`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3bConstsLib (b : ℕ) : Program :=
  [h2q3bMainBody b, h2q3bBinomBody (b+9), h2q3bBdivBody (b+9), h2q3bPwmBody, h2q3bAggW, h2q3bAggP,
    h2q3bAggE b, h2q3bAggC b, h2q3bAggS, h2q3sDivBody]

theorem h2q3b_Tbound (n L : ℕ) : 5*((L+1)*(200*(n+1)^2+450)+300) + 4*(14*(2*n*(L+1)+L+11)+14) +
    (200*(n+1)^2+40) + 40*(3*n+1) + 2*(100*((n+1)*(L+8)+3*n+2+1)+100) + 1000 ≤
      10000*(n+L+2)^3 := by
  nlinarith [Nat.zero_le (n*L), Nat.zero_le (n*n), Nat.zero_le (L*L), Nat.zero_le (n*n*n),
    Nat.zero_le (n*n*L), Nat.zero_le (n*L*L), Nat.zero_le (L*L*L)]

theorem h2q3b_nword (n L : ℕ) : n ≤ (n+2)^(L+8)*2^(14*n+10) := by
  have h1 : n < 2^n := Nat.lt_two_pow_self
  have h2 : 2^n ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2^(14*n+10) ≤ (n+2)^(L+8)*2^(14*n+10) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-- The count bridges. -/
theorem h2q3b_bridge {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) :
    A.rateK ρ = h2q3bKv U.n A.j U.L U.h U.sizes (h2q3bRf ρ) (h2q3bWf A) ∧
    A.tK ρ = h2q3bTK U.n A.j U.L U.h U.sizes (h2q3bRf ρ) (h2q3bWf A) ∧
    A.tR ρ = h2q3bTR U.n A.j U.L U.h U.sizes (h2q3bRf ρ) (h2q3bWf A) := by
  have e := h2q3b_elig A ρ
  have a := h2q3b_above A ρ
  have c := h2q3b_compat A ρ
  have w := h2q3b_wsum A
  refine ⟨?_, ?_, ?_⟩
  · simp only [UnitAct.rateK, h2q3bKv, h2q3bEl, e]
  · simp only [UnitAct.tK, h2q3bTK, h2q3bEl, h2q3bAb, e, a, UnitAct.listFactor]
  · simp only [UnitAct.tR, h2q3bTR, h2q3bEl, h2q3bCp, e, c, UnitAct.listFactor]

def h2q3bPart : H2Q3SPart 1 (fun A _ => A.consts) (fun _ _ => True) (H2Q3SConstSpec 10000) where
  lib := fun A => h2q3bConstsLib A.consts
  len := 10
  hlen := fun _ => rfl
  ent := fun _ => 0
  spec := by
    intro A P base hown hinst _ lim d U Ac ρ μ r u top sc K tK tR hlimU hctx hB htop hsc
    have hb : A.consts = base := by simpa using hown 0
    rw [hb]
    have hinst' : Installed P base (h2q3bConstsLib base) := by simpa [hb] using hinst
    obtain ⟨hS, hdep, hword⟩ := hlimU
    have hP : ∀ i (hi : i < 10), P[base+i]? = (h2q3bConstsLib base)[i]? := fun i hi => hinst' i hi
    have hP0 : P[base]? = some (h2q3bMainBody base) := by simpa [h2q3bConstsLib] using hP 0 (by norm_num)
    have hP1 : P[base+1]? = some (h2q3bBinomBody (base+9)) := by
      simpa [h2q3bConstsLib] using hP 1 (by norm_num)
    have hP2 : P[base+2]? = some (h2q3bBdivBody (base+9)) := by
      simpa [h2q3bConstsLib] using hP 2 (by norm_num)
    have hP3 : P[base+3]? = some h2q3bPwmBody := by simpa [h2q3bConstsLib] using hP 3 (by norm_num)
    have hP4 : P[base+4]? = some h2q3bAggW := by simpa [h2q3bConstsLib] using hP 4 (by norm_num)
    have hP5 : P[base+5]? = some h2q3bAggP := by simpa [h2q3bConstsLib] using hP 5 (by norm_num)
    have hP6 : P[base+6]? = some (h2q3bAggE base) := by simpa [h2q3bConstsLib] using hP 6 (by norm_num)
    have hP7 : P[base+7]? = some (h2q3bAggC base) := by simpa [h2q3bConstsLib] using hP 7 (by norm_num)
    have hP8 : P[base+8]? = some h2q3bAggS := by simpa [h2q3bConstsLib] using hP 8 (by norm_num)
    have hP9 : P[base+9]? = some h2q3sDivBody := by simpa [h2q3bConstsLib] using hP 9 (by norm_num)
    obtain ⟨cJ, cL, hseg, hin, hrest⟩ := hctx
    obtain ⟨gn, gh, gL, gj, gR, gW, gS⟩ := h2q3bCtx_get hseg
    have hmem : ∀ m, m < 11+3*(U.L+1) → ((u+m : ℕ) : ℤ) ∈ r := fun m hm => by
      have := hin.2.2 (m : ℤ) (by positivity) (by exact_mod_cast hm)
      simpa using this
    have hD : H2q3bData lim μ r u U.n U.h U.L Ac.j (h2q3bRf ρ) (h2q3bWf Ac) U.sizes :=
      { mn := gn, mh := gh, mL := gL, mj := gj
        rn := by simpa using hmem 0 (by omega)
        rh := hmem 1 (by omega)
        rL := hmem 2 (by omega)
        rj := hmem 3 (by omega)
        cR := fun i hi => ⟨gR i hi, by
          have := hmem (11+i) (by omega); rwa [← add_assoc] at this⟩
        cW := fun i hi => ⟨gW i hi, by
          have := hmem (11+(U.L+1)+i) (by omega)
          rwa [show u+(U.L+12)+i = u+(11+(U.L+1)+i) by omega]⟩
        cS := fun i hi => ⟨gS i hi, by
          have := hmem (11+(U.L+1)+(U.L+1)+i) (by omega)
          rwa [show u+(U.L+(U.L+13))+i = u+(11+(U.L+1)+(U.L+1)+i) by omega]⟩
        sp := by
          have := hin.2.1; simp only [h2Q3SCtxW] at this; omega
        bR := fun i hi => by
          simp only [h2q3bRf, show i < U.L+1 by omega, dif_pos]; exact (hB ⟨i, by omega⟩).1
        bW := fun i hi => by
          simp only [h2q3bWf, show i < U.L+1 by omega, dif_pos]; exact (hB ⟨i, by omega⟩).2
        s0 := U.hzero, sm := U.hmono, sL := U.hsize, hn := U.hh
        nw := le_trans (by exact_mod_cast h2q3b_nword U.n U.L) hword }
    have hW0 : ∀ i < Ac.j, h2q3bWf Ac i = 0 := fun i hi => by
      have hjL := Ac.hj
      simp only [h2q3bWf, show i < U.L+1 by omega, dif_pos]
      exact Ac.hw ⟨i, by omega⟩ hi
    refine IMeets.of_body hP0 ?_
    refine (h2q3bMain_iends (d := d) (b := base) (sc := sc) (T := 10000*(U.n+U.L+2)^3) hS hD hW0
      hword hdep hP1 hP2 hP3 hP9 hP4 hP5 hP6 hP7 hP8 (h2q3b_Tbound U.n U.L)).mono le_rfl ?_
    rintro σ' r' ⟨hm, hr⟩
    obtain ⟨hr1, hr2, hr3⟩ := h2q3b_bridge Ac ρ
    rw [← hr1, ← hr2, ← hr3] at hm
    have := h2q3b_post (sc := sc) ⟨cJ, cL, hseg, hin, hrest⟩ hr hm
    exact ⟨this.1, hr, this.2⟩

/-- (P3b, M) The unit constants `rateK`, `tK`, `tR`. -/
theorem h2Q3S_p3b_consts_done : type_of% @h2Q3S_p3b_consts :=
  ⟨10000, ⟨h2q3bPart⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3S_p3b_consts_done

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Ph1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): phase 1 (the candidates)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The block appended by round `j` of the candidate loop. -/
def h2q4F1 (E : H2q4SP) (j : ℕ) : List ℤ :=
  if E.Ac.ShapedW E.ρ E.p (h2q3s4Wd E.U.n j) then [h2Q3SC (h2q3s4Wd E.U.n j)] else []

theorem h2q4AppF_F1 (E : H2q4SP) :
    h2q4AppF (h2q4F1 E) (5^E.U.n) = (E.Ac.cands E.ρ E.p).map h2Q3SC := by
  unfold h2q4AppF h2q4F1 UnitAct.cands
  rw [h2q3s4_allWords_eq, h2q4_filter_map_ite]

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

theorem h2q4Body1_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r)
    (j ad : ℕ) (hj : j < 5^E.U.n) (hc : σ.loc 8 = j) (had : σ.loc 11 = ad)
    (hsad : E.s ≤ ad) (hcap : ad + (h2q4F1 E j).length ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (h2q4Body1 A) σ r ((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 12)
      fun σ' r' => σ'.loc 8 = j ∧ H2q4SEnv E σ' r' ∧ σ'.loc 11 = ((ad + (h2q4F1 E j).length : ℕ) : ℤ) ∧
        h2q4Wrote σ σ' r r' ad (h2q4F1 E j) ∧
        (∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  unfold h2q4Body1
  refine IEnds.seq _ (h2q4_call_rank hR hF hS 8 9 j hc hj) ?_ (by omega)
  rintro σ1 r1 ⟨hl1, hm1, hr1⟩
  have hS1 := hS.upd hF 9 _ (by omega) hl1 hm1 hr1
  have hc1 : σ1.loc 9 = h2Q3SC (h2q3s4Wd E.U.n j) := by rw [hl1]; simp [h2q3s4_rank_eq]
  refine IEnds.seq _ (h2q4_call_shaped hQ hF hS1 9 10 (h2q3s4Wd E.U.n j) hc1) ?_ (by omega)
  rintro σ2 r2 ⟨hl2, hm2, hr2⟩
  have hS2 := hS1.upd hF 10 _ (by omega) hl2 hm2 hr2
  have h10 : σ2.loc 10 = if E.Ac.ShapedW E.ρ E.p (h2q3s4Wd E.U.n j) then 1 else 0 := by
    rw [hl2]; simp
  have h9 : σ2.loc 9 = h2Q3SC (h2q3s4Wd E.U.n j) := by rw [hl2]; simp [hc1]
  have h11 : σ2.loc 11 = ad := by rw [hl2]; simp [hl1, had]
  have h8 : σ2.loc 8 = j := by rw [hl2]; simp [hl1, hc]
  have hmm : σ2.mem = σ.mem := by rw [hm2, hm1]
  have hWr : ∀ σ' r', σ'.mem = σ.mem → r ⊆ r' → h2q4Wrote σ σ' r r' ad [] :=
    fun σ' r' hm hr => ⟨fun i hi => by simp at hi, fun z _ => hm ▸ rfl, hr,
      fun i h1 h2 => by simp at h2; omega⟩
  by_cases hsh : E.Ac.ShapedW E.ρ E.p (h2q3s4Wd E.U.n j)
  · have hf : h2q4F1 E j = [h2Q3SC (h2q3s4Wd E.U.n j)] := by simp [h2q4F1, hsh]
    rw [hf] at hcap ⊢
    simp at hcap
    refine IEnds.ite ?_ ?_ ?_ ?_ (by simp [Cond.cost]; omega)
    · simp [Cond.Safe, Expr.Safe]; omega
    · exact (condReads_reg rfl rfl).2
    · intro hh; exfalso; simp [Cond.Holds, Expr.val, h10, hsh] at hh
    · intro _
      refine IEnds.storeThenP4 trivial trivial ?_ (reads_reg rfl) (reads_reg rfl)
        (by simp [Expr.cost]; omega) ?_
      · simp [Limits.Addr, Expr.val, h11]; omega
      · refine IEnds.set (by simp [Expr.Safe, Expr.val, Op.eval, h11, abs_le]; omega) (reads_reg rfl)
          (by simp [Expr.cost]; omega) ?_
        have hv : (v 11 : Expr).val σ2 = ad := by simp [Expr.val, h11]
        have hv9 : (v 9 : Expr).val σ2 = h2Q3SC (h2q3s4Wd E.U.n j) := by simp [Expr.val, h9]
        have hn : ((ad : ℤ)).toNat = ad := by simp
        simp only [hv, hv9, hn]
        have hw1 : h2q4Wrote σ2 ⟨σ2.loc, Function.update σ2.mem ad (h2Q3SC (h2q3s4Wd E.U.n j))⟩
            r2 (insert (ad : ℤ) r2) ad [h2Q3SC (h2q3s4Wd E.U.n j)] :=
          h2q4Wrote.single rfl rfl
        have hw2 := (hw1.of_mem hmm.symm).mono_r (hr1.trans hr2)
        refine ⟨by simp [h8], ?_, by simp [Expr.val, Op.eval, h11], hw2, ?_⟩
        swap
        · intro y h9' h10' h11'
          simp [Function.update_apply, h11', hl2, hl1, h9', h10']
        refine hS2.step hF.htop hF.wi (fun y hy => ?_) (fun z hz => ?_) (Set.subset_insert _ _)
        · simp [Expr.val, Function.update_of_ne (show y ≠ 11 by omega)]
        · simp only [Function.update_apply]
          rw [if_neg]; omega
  · have hf : h2q4F1 E j = [] := by simp [h2q4F1, hsh]
    rw [hf]
    refine IEnds.ite ?_ ?_ ?_ ?_ (by simp [Cond.cost]; omega)
    · simp [Cond.Safe, Expr.Safe]; omega
    · exact (condReads_reg rfl rfl).2
    · intro _
      exact IEnds.skip ⟨h8, hS2, by simp [h11], hWr σ2 r2 hmm (hr1.trans hr2), fun y h9' h10' _ => by
        rw [hl2, hl1]; simp [Function.update_apply, h9', h10']⟩
    · intro hn
      exfalso; apply hn
      simp [Cond.Holds, Expr.val, h10, hsh]

/-- The state after phase 1. -/
def H2q4P1 (E : H2q4SP) (σ : State) (r : Set ℤ) : Prop :=
  H2q4SEnv E σ r ∧ σ.loc 11 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
    σ.loc 12 = ((E.s + 14 : ℕ) : ℤ) ∧ σ.loc 13 = (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
    σ.loc 14 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
    h2q4Filled σ r (E.s+14) ((E.Ac.cands E.ρ E.p).map h2Q3SC)

theorem h2q4_cells_C {E : H2q4SP} : 14 + (E.Ac.cands E.ρ E.p).length ≤ h2Q3SWsCells E.U.n := by
  have := h2q4_cells E.U.n _ _ _ (h2q4_cands_len E.Ac E.ρ E.p) (h2q4_routes_len E.Ac E.p)
    (h2q4_pairs_len E.Ac E.ρ E.p)
  generalize 5^E.U.n = N at this
  omega

theorem h2q4Phase1_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r) :
    IEnds lim P d (h2q4Phase1 A) σ r
      (5^E.U.n*(((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 12)+8)+6+40) (H2q4P1 E) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hword := hF.ulim.2.2
  have hpw := h2q4_pow_word E.U.n E.U.L
  have h5 : 5^E.U.n ≤ 5^(E.U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcC := h2q4_cells_C (E := E)
  have hK : ((5^E.U.n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast h5) (le_trans hpw hword)
  unfold h2q4Phase1
  refine IEnds.setAtThen' ((E.s + 14 : ℕ) : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, hS.l3, abs_le]; omega
  · simp [Expr.val, Op.eval, hS.l3]
  · exact reads_reg rfl
  refine IEnds.setAtThen' ((E.s + 14 : ℕ) : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · simp [Expr.Safe]
  · simp [Expr.val]
  · exact reads_reg rfl
  have hS2 : H2q4SEnv E ⟨Function.update (Function.update σ.loc 11 ((E.s + 14 : ℕ) : ℤ)) 12
      ((E.s + 14 : ℕ) : ℤ), σ.mem⟩ r :=
    (hS.upd hF 11 ((E.s + 14 : ℕ) : ℤ) (by omega) (σ' := ⟨Function.update σ.loc 11
      ((E.s + 14 : ℕ) : ℤ), σ.mem⟩) rfl rfl subset_rfl).upd hF 12 ((E.s + 14 : ℕ) : ℤ) (by omega)
      rfl rfl subset_rfl
  have hB : E.s + 14 + (h2q4AppF (h2q4F1 E) (5^E.U.n)).length ≤ E.s + h2Q3SWsCells E.U.n := by
    rw [h2q4AppF_F1]; simp; omega
  have hloop := h2q4AppendLoop (lim := lim) (P := P) (d := d) (E := E) (i := 8) (hr := 6) (ar := 11)
    (body := h2q4Body1 A) hS2 (5^E.U.n) (h2q4F1 E) (E.s+14) (E.s + h2Q3SWsCells E.U.n) hB
    (fun _ σ' _ => σ'.loc 12 = ((E.s+14 : ℕ) : ℤ))
    (((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 12)) hK (by omega) (by omega)
    (by omega) hF.htop hF.wi
    (fun j σ' r' v h => by simpa [Function.update_apply] using h) (by simp)
    (by simp [Function.update_of_ne, hS.l6]) (by simp) ?_
  · refine IEnds.seq _ hloop ?_ (by simp [Expr.cost])
    rintro σ3 r3 ⟨e1, e2, e3, e4, e5⟩
    rw [h2q4AppF_F1] at e4 e5
    simp only [List.length_map] at e4
    have hnc : (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ≤ lim.word := by
      have := h2q4_cands_len E.Ac E.ρ E.p
      exact le_trans (by exact_mod_cast this) hK
    have hv : (v 11 -' v 12 : Expr).val σ3 = (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, e4, e2]
    refine IEnds.setAtThen' (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ?_ hv (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    · simp [Expr.Safe, Expr.val, Op.eval, e4, e2, abs_le]; omega
    refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
    simp only [Expr.val]
    have hS3 : H2q4SEnv E ⟨Function.update σ3.loc 13 (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ),
        σ3.mem⟩ r3 := e1.upd hF 13 _ (by omega) rfl rfl subset_rfl
    refine ⟨hS3.upd hF 14 (σ3.loc 11) (by omega) rfl rfl subset_rfl, ?_, ?_, ?_, ?_, e5.filled⟩
    · simp [e4]
    · simp [e2]
    · simp
    · simp [e4]
  · intro j σ' r' hj hS' hP hc h6 h11 hcap
    have hmono := h2q4AppF_len_le (h2q4F1 E) (show j+1 ≤ 5^E.U.n from hj)
    refine (h2q4Body1_iends hR hQ hF hS' j (E.s + 14 + (h2q4AppF (h2q4F1 E) j).length) hj hc
      h11 (by omega) (by omega)).mono le_rfl ?_
    rintro σ'' r'' ⟨c1', c2', c3, c4, c5⟩
    exact ⟨c1', c2', by simpa using (c5 12 (by omega) (by omega) (by omega)).trans hP,
      c2'.l6, c3, c4⟩


end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Ph2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): phase 2 (the routes)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The prefix word of a table entry. -/
def h2q4Pfx {E : H2q4SP} (q : Word E.U.n) : ℤ := (h2Q3SWiWords E.U E.Ac q).headD 0

theorem h2q4Pfx_eq {E : H2q4SP} (q : Word E.U.n) (p : E.Ac.Pre) :
    h2q4Pfx q = (p.val : ℤ) ↔ E.Ac.prefixIdx q = some p := by
  unfold h2q4Pfx h2Q3SWiWords
  rcases h : E.Ac.prefixIdx q with _ | p'
  · simp
  · simp [Fin.ext_iff]

theorem h2q4_wi_head {E : H2q4SP} {σ : State} {r : Set ℤ} (hS : H2q4SEnv E σ r) (q : Word E.U.n) :
    σ.mem (E.wi + h2Q3WordCode q * (E.U.L+3)) = h2q4Pfx q ∧
      ((E.wi + h2Q3WordCode q * (E.U.L+3) : ℕ) : ℤ) ∈ r := by
  obtain ⟨h1, h2⟩ := hS.wit q
  refine ⟨?_, ?_⟩
  · have := h1 0 (by simp [h2Q3SWiWords])
    simpa [h2q4Pfx, h2Q3SWiWords] using this
  · have := h2 0 le_rfl (by push_cast; omega)
    simpa using this

/-- The block appended by round `j` of the route loop. -/
def h2q4F2 (E : H2q4SP) (j : ℕ) : List ℤ :=
  if E.Ac.prefixIdx (h2q3s4Wd E.U.n j) = some E.p then [h2Q3SC (h2q3s4Wd E.U.n j)] else []

theorem h2q4AppF_F2 (E : H2q4SP) :
    h2q4AppF (h2q4F2 E) (5^E.U.n) = (h2Q3SRoutes E.Ac E.p).map h2Q3SC := by
  unfold h2q4AppF h2q4F2 h2Q3SRoutes
  rw [h2q3s4_allWords_eq, h2q4_filter_map_ite]

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

theorem h2q4Body2_iends {c1 : ℕ} (hR : H2Q3SRankSpec c1 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r)
    (j ad : ℕ) (hj : j < 5^E.U.n) (hc : σ.loc 8 = j) (had : σ.loc 11 = ad)
    (hsad : E.s ≤ ad) (hcap : ad + (h2q4F2 E j).length ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (h2q4Body2 A) σ r ((4 + c1*(E.U.n+1)) + 30)
      fun σ' r' => σ'.loc 8 = j ∧ H2q4SEnv E σ' r' ∧ σ'.loc 11 = ((ad + (h2q4F2 E j).length : ℕ) : ℤ) ∧
        h2q4Wrote σ σ' r r' ad (h2q4F2 E j) ∧
        (∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hwi := hF.wi
  unfold h2q4Body2
  refine IEnds.seq _ (h2q4_call_rank hR hF hS 8 9 j hc hj) ?_ (by omega)
  rintro σ1 r1 ⟨hl1, hm1, hr1⟩
  have hS1 := hS.upd hF 9 _ (by omega) hl1 hm1 hr1
  have hc1 : σ1.loc 9 = h2Q3SC (h2q3s4Wd E.U.n j) := by rw [hl1]; simp [h2q3s4_rank_eq]
  obtain ⟨hmem, hlive⟩ := h2q4_wi_head hS1 (h2q3s4Wd E.U.n j)
  have hcode := h2q3s4_code_lt (h2q3s4Wd E.U.n j)
  have hcL : h2Q3WordCode (h2q3s4Wd E.U.n j) * (E.U.L+3) + E.wi < E.s := by
    have : (h2Q3WordCode (h2q3s4Wd E.U.n j) + 1) * (E.U.L+3) ≤ 5^E.U.n * (E.U.L+3) :=
      Nat.mul_le_mul_right _ hcode
    nlinarith
  obtain ⟨t, ht⟩ : ∃ t, t = h2Q3WordCode (h2q3s4Wd E.U.n j) * (E.U.L+3) := ⟨_, rfl⟩
  rw [← ht] at hcL hmem hlive
  have hprod : h2Q3SC (h2q3s4Wd E.U.n j) * ((E.U.L : ℤ) + 3) = (t : ℤ) := by
    rw [ht]; push_cast; ring
  refine IEnds.setAtThen' (h2q4Pfx (h2q3s4Wd E.U.n j) : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, hS1.l1, hS1.l5, hc1, Limits.Addr, hprod]
    refine ⟨⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩, ?_, ?_⟩ <;> first | omega | (rw [abs_le]; constructor <;> omega)
  · simp only [Expr.val, Op.eval, hS1.l1, hS1.l5, hc1, hprod]
    have e : ((E.wi : ℤ) + (t : ℤ)).toNat = E.wi + t := by omega
    rw [e]; exact hmem
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, hS1.l1, hS1.l5, hc1, hprod]
    refine ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ?_⟩
    simpa using hlive
  set pfx := h2q4Pfx (h2q3s4Wd E.U.n j) with hpfx
  generalize hσ2 : (⟨Function.update σ1.loc 10 pfx, σ1.mem⟩ : State) = σ2
  have hl2 : σ2.loc = Function.update σ1.loc 10 pfx := by rw [← hσ2]
  have hm2 : σ2.mem = σ1.mem := by rw [← hσ2]
  have hS2 := hS1.upd hF 10 pfx (by omega) hl2 hm2 subset_rfl
  have h10 : σ2.loc 10 = pfx := by rw [hl2]; simp
  have h2' : σ2.loc 2 = (E.p.val : ℤ) := by rw [hl2]; simp [Function.update_of_ne, hS1.l2]
  have h9 : σ2.loc 9 = h2Q3SC (h2q3s4Wd E.U.n j) := by rw [hl2]; simp [hc1]
  have h11 : σ2.loc 11 = ad := by rw [hl2]; simp [hl1, had]
  have h8 : σ2.loc 8 = j := by rw [hl2]; simp [hl1, hc]
  have hmm : σ1.mem = σ.mem := hm1
  have hWr : ∀ σ' r', σ'.mem = σ.mem → r ⊆ r' → h2q4Wrote σ σ' r r' ad [] :=
    fun σ' r' hm hr => ⟨fun i hi => by simp at hi, fun z _ => hm ▸ rfl, hr,
      fun i h1 h2 => by simp at h2; omega⟩
  by_cases hpf : E.Ac.prefixIdx (h2q3s4Wd E.U.n j) = some E.p
  · have hf : h2q4F2 E j = [h2Q3SC (h2q3s4Wd E.U.n j)] := by simp [h2q4F2, hpf]
    rw [hf] at hcap ⊢
    simp at hcap
    have hpe : pfx = (E.p.val : ℤ) := (h2q4Pfx_eq _ _).2 hpf
    refine IEnds.ite ?_ ?_ ?_ ?_ (by simp [Cond.cost])
    · simp [Cond.Safe, Expr.Safe]
    · exact (condReads_reg rfl rfl).2
    · intro _
      refine IEnds.storeThenP4 trivial trivial ?_ (reads_reg rfl) (reads_reg rfl)
        (by simp [Expr.cost]) ?_
      · simp [Limits.Addr, Expr.val, h11]; omega
      · refine IEnds.set (by simp [Expr.Safe, Expr.val, Op.eval, h11, abs_le]; omega) (reads_reg rfl)
          (by simp [Expr.cost]) ?_
        have hv : (v 11 : Expr).val σ2 = ad := by simp [Expr.val, h11]
        have hv9 : (v 9 : Expr).val σ2 = h2Q3SC (h2q3s4Wd E.U.n j) := by simp [Expr.val, h9]
        have hn : ((ad : ℤ)).toNat = ad := by simp
        simp only [hv, hv9, hn]
        have hw1 : h2q4Wrote σ2 ⟨σ2.loc, Function.update σ2.mem ad (h2Q3SC (h2q3s4Wd E.U.n j))⟩
            r1 (insert (ad : ℤ) r1) ad [h2Q3SC (h2q3s4Wd E.U.n j)] :=
          h2q4Wrote.single rfl rfl
        have hw2 := (hw1.of_mem (hm2.trans hmm).symm).mono_r hr1
        refine ⟨by simp [h8], ?_, by simp [Expr.val, Op.eval, h11], hw2, ?_⟩
        · refine hS2.step hF.htop hF.wi (fun y hy => ?_) (fun z hz => ?_) (Set.subset_insert _ _)
          · simp [Expr.val, Function.update_of_ne (show y ≠ 11 by omega)]
          · simp only [Function.update_apply]
            rw [if_neg]; omega
        · intro y h9' h10' h11'
          simp [Function.update_apply, h11', hl2, hl1, h9', h10']
    · intro hn
      exfalso; apply hn
      simp [Cond.Holds, Expr.val, h10, h2', hpe]
  · have hf : h2q4F2 E j = [] := by simp [h2q4F2, hpf]
    rw [hf]
    refine IEnds.ite ?_ ?_ ?_ ?_ (by simp [Cond.cost])
    · simp [Cond.Safe, Expr.Safe]
    · exact (condReads_reg rfl rfl).2
    · intro hh
      exfalso; apply hpf
      have : pfx = (E.p.val : ℤ) := by simpa [Cond.Holds, Expr.val, h10, h2'] using hh
      exact (h2q4Pfx_eq _ _).1 this
    · intro _
      exact IEnds.skip ⟨h8, hS2, by simp [h11], hWr _ r1 (hm2.trans hmm) hr1, fun y h9' h10' _ => by
        rw [hl2, hl1]; simp [Function.update_apply, h9', h10']⟩

/-- The state after phase 2. -/
def H2q4P2 (E : H2q4SP) (σ : State) (r : Set ℤ) : Prop :=
  H2q4SEnv E σ r ∧
    σ.loc 11 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ∧
    σ.loc 12 = ((E.s + 14 : ℕ) : ℤ) ∧ σ.loc 13 = (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
    σ.loc 14 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
    σ.loc 15 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ∧
    σ.loc 16 = (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ∧
    h2q4Filled σ r (E.s+14) ((E.Ac.cands E.ρ E.p).map h2Q3SC) ∧
    h2q4Filled σ r (E.s+14+(E.Ac.cands E.ρ E.p).length) ((h2Q3SRoutes E.Ac E.p).map h2Q3SC)

theorem h2q4_cells_CR {E : H2q4SP} :
    14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length ≤ h2Q3SWsCells E.U.n := by
  have := h2q4_cells E.U.n _ _ _ (h2q4_cands_len E.Ac E.ρ E.p) (h2q4_routes_len E.Ac E.p)
    (h2q4_pairs_len E.Ac E.ρ E.p)
  generalize 5^E.U.n = N at this
  omega

theorem h2q4Phase2_iends {c1 : ℕ} (hR : H2Q3SRankSpec c1 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hP1 : H2q4P1 E σ r) :
    IEnds lim P d (h2q4Phase2 A) σ r
      (5^E.U.n*(((4 + c1*(E.U.n+1)) + 30)+8)+6+40) (H2q4P2 E) := by
  obtain ⟨hS, e11, e12, e13, e14, eF⟩ := hP1
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hword := hF.ulim.2.2
  have hpw := h2q4_pow_word E.U.n E.U.L
  have h5 : 5^E.U.n ≤ 5^(E.U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcC := h2q4_cells_CR (E := E)
  have hK : ((5^E.U.n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast h5) (le_trans hpw hword)
  have hB : E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2q4AppF (h2q4F2 E) (5^E.U.n)).length ≤
      E.s + h2Q3SWsCells E.U.n := by
    rw [h2q4AppF_F2]; simp; omega
  have hloop := h2q4AppendLoop (lim := lim) (P := P) (d := d) (E := E) (i := 8) (hr := 6) (ar := 11)
    (body := h2q4Body2 A) hS (5^E.U.n) (h2q4F2 E) (E.s+14+(E.Ac.cands E.ρ E.p).length)
    (E.s + h2Q3SWsCells E.U.n) hB
    (fun _ σ' r' => σ'.loc 12 = ((E.s+14 : ℕ) : ℤ) ∧
      σ'.loc 13 = (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
      σ'.loc 14 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
      h2q4Filled σ' r' (E.s+14) ((E.Ac.cands E.ρ E.p).map h2Q3SC))
    (((4 + c1*(E.U.n+1)) + 30)) hK (by omega) (by omega)
    (by omega) hF.htop hF.wi
    (fun j σ' r' v h => ⟨by simpa [Function.update_apply] using h.1,
      by simpa [Function.update_apply] using h.2.1, by simpa [Function.update_apply] using h.2.2.1,
      h.2.2.2⟩) ⟨e12, e13, e14, eF⟩
    hS.l6 e11 ?_
  · unfold h2q4Phase2
    refine IEnds.seq _ hloop ?_ (by simp [Expr.cost])
    rintro σ3 r3 ⟨f1, ⟨f2, f3, f4, f5⟩, f6, f7, f8⟩
    rw [h2q4AppF_F2] at f7 f8
    simp only [List.length_map] at f7
    have hnr : (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ≤ lim.word := by
      have := h2q4_routes_len E.Ac E.p
      exact le_trans (by exact_mod_cast this) hK
    have hv : (v 11 -' v 14 : Expr).val σ3 = (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, f7, f4]
    refine IEnds.setAtThen' (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ?_ hv (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    · simp [Expr.Safe, Expr.val, Op.eval, f7, f4, abs_le]; omega
    refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
    simp only [Expr.val]
    have hS3 : H2q4SEnv E ⟨Function.update σ3.loc 16 (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ),
        σ3.mem⟩ r3 := f1.upd hF 16 _ (by omega) rfl rfl subset_rfl
    refine ⟨hS3.upd hF 15 (σ3.loc 11) (by omega) rfl rfl subset_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [f7]
    · simp [f2]
    · simp [f3]
    · simp [f4]
    · simp [f7]
    · simp
    · exact f5
    · exact f8.filled
  · intro j σ' r' hj hS' hP hc h6 h11 hcap
    have hmono := h2q4AppF_len_le (h2q4F2 E) (show j+1 ≤ 5^E.U.n from hj)
    refine (h2q4Body2_iends hR hF hS' j (E.s + 14 + (E.Ac.cands E.ρ E.p).length +
      (h2q4AppF (h2q4F2 E) j).length) hj hc h11 (by omega) (by omega)).mono (by omega) ?_
    rintro σ'' r'' ⟨c1', c2', c3, c4, c5⟩
    obtain ⟨p12, p13, p14, pF⟩ := hP
    refine ⟨c1', c2', ⟨?_, ?_, ?_, ?_⟩, c2'.l6, c3, c4⟩
    · rw [c5 12 (by omega) (by omega) (by omega)]; exact p12
    · rw [c5 13 (by omega) (by omega) (by omega)]; exact p13
    · rw [c5 14 (by omega) (by omega) (by omega)]; exact p14
    · exact pF.frame (fun z _ hz => c4.2.1 z (Or.inl (by simp at hz; omega))) c4.2.2.1

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Ph3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): phase 3 (the cover pairs), inner round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The block appended by round `j` of the inner pair loop of the route `q`. -/
def h2q4F3 (E : H2q4SP) (q : Word E.U.n) (j : ℕ) : List ℤ :=
  if E.U.Inc E.ρ q (h2q3s4Wd E.U.n j) then [h2Q3SC q, h2Q3SC (h2q3s4Wd E.U.n j)] else []

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

theorem h2q4Body3i_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r)
    (q : Word E.U.n) (j ad cnt : ℕ) (hj : j < 5^E.U.n) (hc : σ.loc 8 = j) (had : σ.loc 11 = ad)
    (hq : σ.loc 17 = h2Q3SC q) (hcnt : σ.loc 19 = cnt)
    (hsad : E.s ≤ ad) (hcap : ad + (h2q4F3 E q j).length ≤ E.s + h2Q3SWsCells E.U.n)
    (hcnw : ((cnt + 1 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q4Body3i A) σ r
      ((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 30)
      fun σ' r' => σ'.loc 8 = j ∧ H2q4SEnv E σ' r' ∧
        σ'.loc 11 = ((ad + (h2q4F3 E q j).length : ℕ) : ℤ) ∧
        2 * σ'.loc 19 = 2 * (cnt : ℤ) + (h2q4F3 E q j).length ∧ σ'.loc 17 = h2Q3SC q ∧
        h2q4Wrote σ σ' r r' ad (h2q4F3 E q j) ∧
        (∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 19 → σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  unfold h2q4Body3i
  refine IEnds.seq _ (h2q4_call_rank hR hF hS 8 9 j hc hj) ?_ (by omega)
  rintro σ1 r1 ⟨hl1, hm1, hr1⟩
  have hS1 := hS.upd hF 9 _ (by omega) hl1 hm1 hr1
  have hc1 : σ1.loc 9 = h2Q3SC (h2q3s4Wd E.U.n j) := by rw [hl1]; simp [h2q3s4_rank_eq]
  have hq1 : σ1.loc 17 = h2Q3SC q := by rw [hl1]; simp [hq]
  refine IEnds.seq _ (h2q4_call_inc hQ hF hS1 17 9 10 q (h2q3s4Wd E.U.n j) hq1 hc1) ?_ (by omega)
  rintro σ2 r2 ⟨hl2, hm2, hr2⟩
  have hS2 := hS1.upd hF 10 _ (by omega) hl2 hm2 hr2
  have h10 : σ2.loc 10 = if E.U.Inc E.ρ q (h2q3s4Wd E.U.n j) then 1 else 0 := by
    rw [hl2]; simp
  have h9 : σ2.loc 9 = h2Q3SC (h2q3s4Wd E.U.n j) := by rw [hl2]; simp [hc1]
  have h17 : σ2.loc 17 = h2Q3SC q := by rw [hl2]; simp [hq1]
  have h11 : σ2.loc 11 = ad := by rw [hl2]; simp [hl1, had]
  have h19 : σ2.loc 19 = cnt := by rw [hl2]; simp [hl1, hcnt]
  have h8 : σ2.loc 8 = j := by rw [hl2]; simp [hl1, hc]
  have hmm : σ2.mem = σ.mem := by rw [hm2, hm1]
  have hWr : ∀ σ' r', σ'.mem = σ.mem → r ⊆ r' → h2q4Wrote σ σ' r r' ad [] :=
    fun σ' r' hm hr => ⟨fun i hi => by simp at hi, fun z _ => hm ▸ rfl, hr,
      fun i h1 h2 => by simp at h2; omega⟩
  have hfr : ∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 19 → σ2.loc y = σ.loc y := fun y h9' h10' _ _ => by
    rw [hl2, hl1]; simp [Function.update_apply, h9', h10']
  by_cases hin : E.U.Inc E.ρ q (h2q3s4Wd E.U.n j)
  · have hf : h2q4F3 E q j = [h2Q3SC q, h2Q3SC (h2q3s4Wd E.U.n j)] := by simp [h2q4F3, hin]
    rw [hf] at hcap ⊢
    simp at hcap
    refine IEnds.ite ?_ ?_ ?_ ?_ (by simp [Cond.cost] <;> omega)
    · simp [Cond.Safe, Expr.Safe]; omega
    · exact (condReads_reg rfl rfl).2
    · intro hh; exfalso; simp [Cond.Holds, Expr.val, h10, hin] at hh
    · intro _
      have hn : ((ad : ℤ)).toNat = ad := by simp
      refine IEnds.storeThenP4 trivial trivial ?_ (reads_reg rfl) (reads_reg rfl)
        (by simp [Expr.cost] <;> omega) ?_
      · simp [Limits.Addr, Expr.val, h11]; omega
      have e11 : (v 11 : Expr).val σ2 = ad := by simp [Expr.val, h11]
      have e17 : (v 17 : Expr).val σ2 = h2Q3SC q := by simp [Expr.val, h17]
      simp only [e11, e17, hn]
      generalize hσ3 : (⟨σ2.loc, Function.update σ2.mem ad (h2Q3SC q)⟩ : State) = σ3
      have hl3 : σ3.loc = σ2.loc := by rw [← hσ3]
      have hl3' : ∀ y, σ3.loc y = σ2.loc y := fun y => by rw [hl3]
      have hm3 : σ3.mem = Function.update σ2.mem ad (h2Q3SC q) := by rw [← hσ3]
      have hw1 : h2q4Wrote σ2 σ3 r2 (insert (ad : ℤ) r2) ad [h2Q3SC q] := h2q4Wrote.single hm3 rfl
      have hS3 : H2q4SEnv E σ3 (insert (ad : ℤ) r2) := by
        refine hS2.step hF.htop hF.wi (fun y hy => by rw [hl3]) (fun z hz => ?_) (Set.subset_insert _ _)
        rw [hm3, Function.update_of_ne (by omega)]
      have e11' : (v 11 +' k 1 : Expr).val σ3 = ((ad+1 : ℕ) : ℤ) := by
        simp [Expr.val, Op.eval, hl3', h11]
      have e9 : (v 9 : Expr).val σ3 = h2Q3SC (h2q3s4Wd E.U.n j) := by simp [Expr.val, hl3', h9]
      refine IEnds.storeThenP4 ?_ trivial ?_ (reads_reg rfl) (reads_reg rfl)
        (by simp [Expr.cost] <;> omega) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, hl3', h11, abs_le]; omega
      · simp [Limits.Addr, Expr.val, Op.eval, hl3', h11]; omega
      have hn' : (((ad+1 : ℕ) : ℤ)).toNat = ad+1 := by simp
      simp only [e11', e9, hn']
      generalize hσ4 : (⟨σ3.loc, Function.update σ3.mem (ad+1) (h2Q3SC (h2q3s4Wd E.U.n j))⟩ : State) = σ4
      have hl4 : σ4.loc = σ3.loc := by rw [← hσ4]
      have hl4' : ∀ y, σ4.loc y = σ3.loc y := fun y => by rw [hl4]
      have hm4 : σ4.mem = Function.update σ3.mem (ad+1) (h2Q3SC (h2q3s4Wd E.U.n j)) := by rw [← hσ4]
      have hw2 : h2q4Wrote σ3 σ4 (insert (ad : ℤ) r2) (insert ((ad+1 : ℕ) : ℤ) (insert (ad : ℤ) r2))
          (ad + ([h2Q3SC q]).length) [h2Q3SC (h2q3s4Wd E.U.n j)] :=
        h2q4Wrote.single (a := ad+1) hm4 rfl
      have hS4 : H2q4SEnv E σ4 (insert ((ad+1 : ℕ) : ℤ) (insert (ad : ℤ) r2)) := by
        refine hS3.step hF.htop hF.wi (fun y hy => by rw [hl4]) (fun z hz => ?_)
          (Set.subset_insert _ _)
        rw [hm4, Function.update_of_ne (by omega)]
      have hww := (hw1.snoc hw2).mono_r (hr1.trans hr2) |>.of_mem hmm.symm
      refine IEnds.setAtThen' ((ad + 2 : ℕ) : ℤ) ?_ ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, hl4', hl3', h11, abs_le]; omega
      · simp [Expr.val, Op.eval, hl4', hl3', h11]
      · exact reads_reg rfl
      refine IEnds.set ?_ (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, hl4', hl3', h19, abs_le]; omega
      · have hS5 := hS4.upd hF 11 ((ad + 2 : ℕ) : ℤ) (by omega) (σ' := ⟨Function.update σ4.loc 11
          ((ad + 2 : ℕ) : ℤ), σ4.mem⟩) rfl rfl subset_rfl
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [Function.update_apply, hl4', hl3', h8]
        · exact hS5.upd hF 19 (σ2.loc 19 + 1) (by omega)
            (by simp [Expr.val, Op.eval, hl4', hl3', h19, Function.update_apply]) rfl subset_rfl
        · simp
        · simp [Expr.val, Op.eval, hl4', hl3', h19, Function.update_apply]; omega
        · simp [Function.update_apply, hl4', hl3', h17]
        · exact h2q4Wrote.congr (σ2 := ⟨_, σ4.mem⟩) hww rfl rfl
        · intro y h9' h10' h11' h19'
          simp [Function.update_apply, h11', h19', hl4', hl3', hfr y h9' h10' h11' h19']
  · have hf : h2q4F3 E q j = [] := by simp [h2q4F3, hin]
    rw [hf]
    refine IEnds.ite ?_ ?_ ?_ ?_ (by simp [Cond.cost] <;> omega)
    · simp [Cond.Safe, Expr.Safe]; omega
    · exact (condReads_reg rfl rfl).2
    · intro _
      exact IEnds.skip ⟨h8, hS2, by simp [h11], by simp [h19], h17,
        hWr σ2 r2 hmm (hr1.trans hr2), hfr⟩
    · intro hn
      exfalso; apply hn
      simp [Cond.Holds, Expr.val, h10, hin]

/-- Context of the pair loops: the registers `12..16`, the candidates, the routes, and the pair
words `covF` written so far. -/
def H2q4C3 (E : H2q4SP) (σ : State) (r : Set ℤ) (covF : List ℤ) : Prop :=
  σ.loc 12 = ((E.s + 14 : ℕ) : ℤ) ∧ σ.loc 13 = (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
  σ.loc 14 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
  σ.loc 15 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ∧
  σ.loc 16 = (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ∧
  h2q4Filled σ r (E.s+14) ((E.Ac.cands E.ρ E.p).map h2Q3SC) ∧
  h2q4Filled σ r (E.s+14+(E.Ac.cands E.ρ E.p).length) ((h2Q3SRoutes E.Ac E.p).map h2Q3SC) ∧
  h2q4Filled σ r (E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length) covF

theorem H2q4C3.frame {E : H2q4SP} {σ σ' : State} {r r' : Set ℤ} {covF l : List ℤ} {w : ℕ}
    (h : H2q4C3 E σ r covF) (hl : ∀ y, 12 ≤ y → y ≤ 16 → σ'.loc y = σ.loc y)
    (hw : h2q4Wrote σ σ' r r' w l)
    (hb : E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length + covF.length ≤ w) :
    H2q4C3 E σ' r' covF := by
  obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := h
  refine ⟨by rw [hl 12 le_rfl (by omega)]; exact a12, by rw [hl 13 (by omega) (by omega)]; exact a13,
    by rw [hl 14 (by omega) (by omega)]; exact a14, by rw [hl 15 (by omega) (by omega)]; exact a15,
    by rw [hl 16 (by omega) le_rfl]; exact a16, ?_, ?_, ?_⟩
  · exact aC.frame (fun z _ hz => hw.2.1 z (Or.inl (by simp at hz; omega))) hw.2.2.1
  · exact aR.frame (fun z _ hz => hw.2.1 z (Or.inl (by simp at hz; omega))) hw.2.2.1
  · exact aV.frame (fun z _ hz => hw.2.1 z (Or.inl (by omega))) hw.2.2.1

theorem H2q4C3.extend {E : H2q4SP} {σ σ' : State} {r r' : Set ℤ} {covF l : List ℤ}
    (h : H2q4C3 E σ r covF) (hl : ∀ y, 12 ≤ y → y ≤ 16 → σ'.loc y = σ.loc y)
    (hw : h2q4Wrote σ σ' r r' (E.s + 14 + (E.Ac.cands E.ρ E.p).length +
      (h2Q3SRoutes E.Ac E.p).length + covF.length) l) : H2q4C3 E σ' r' (covF ++ l) := by
  have hf := h.frame hl hw le_rfl
  obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := hf
  exact ⟨a12, a13, a14, a15, a16, aC, aR, by
    have := (h.2.2.2.2.2.2.2).step (σ' := σ') (r' := r') hw
    exact this⟩

theorem H2q4C3.loc_eq {E : H2q4SP} {σ σ' : State} {r r' : Set ℤ} {F F' : List ℤ}
    (h : H2q4C3 E σ r F) (h' : H2q4C3 E σ' r' F') : ∀ y, 12 ≤ y → y ≤ 16 → σ'.loc y = σ.loc y := by
  obtain ⟨a12, a13, a14, a15, a16, -⟩ := h
  obtain ⟨b12, b13, b14, b15, b16, -⟩ := h'
  intro y h1 h2
  have : y = 12 ∨ y = 13 ∨ y = 14 ∨ y = 15 ∨ y = 16 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [*]

/-- The pair words of a route. -/
def h2q4Full3 (E : H2q4SP) (q : Word E.U.n) : List ℤ := h2q4AppF (h2q4F3 E q) (5^E.U.n)

theorem h2q4Inner3_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r)
    (q : Word E.U.n) (i : ℕ) (covF : List ℤ) (nPt : ℕ)
    (hC : H2q4C3 E σ r covF) (h7 : σ.loc 7 = i)
    (h11 : σ.loc 11 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
      covF.length : ℕ) : ℤ))
    (h17 : σ.loc 17 = h2Q3SC q) (h19 : ∃ c : ℕ, σ.loc 19 = c ∧ 2*c = covF.length)
    (hbnd : covF.length + (h2q4Full3 E q).length ≤ 2*nPt)
    (hnP : E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length + 2*nPt ≤
      E.s + h2Q3SWsCells E.U.n)
    (hnw : ((nPt + 1 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 8 (v 6) (h2q4Body3i A)) σ r
      (5^E.U.n*((((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 30))+8)+6)
      fun σ' r' => H2q4SEnv E σ' r' ∧ σ'.loc 7 = i ∧ σ'.loc 17 = h2Q3SC q ∧
        σ'.loc 11 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
          covF.length + (h2q4Full3 E q).length : ℕ) : ℤ) ∧
        (∃ c : ℕ, σ'.loc 19 = c ∧ 2*c = covF.length + (h2q4Full3 E q).length) ∧
        h2q4Wrote σ σ' r r' (E.s + 14 + (E.Ac.cands E.ρ E.p).length +
          (h2Q3SRoutes E.Ac E.p).length + covF.length) (h2q4Full3 E q) ∧
        H2q4C3 E σ' r' (covF ++ h2q4Full3 E q) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hword := hF.ulim.2.2
  have hpw := h2q4_pow_word E.U.n E.U.L
  have h5 : 5^E.U.n ≤ 5^(E.U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hK : ((5^E.U.n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast h5) (le_trans hpw hword)
  obtain ⟨c0, hc0, hc0'⟩ := h19
  have hloop := h2q4AppendLoop (lim := lim) (P := P) (d := d) (E := E) (i := 8) (hr := 6) (ar := 11)
    (body := h2q4Body3i A) hS (5^E.U.n) (h2q4F3 E q)
    (E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length + covF.length)
    (E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length + 2*nPt)
    (by unfold h2q4Full3 at hbnd; omega)
    (fun j σ' r' => σ'.loc 7 = i ∧ σ'.loc 17 = h2Q3SC q ∧
      (∃ c : ℕ, σ'.loc 19 = c ∧ 2*c = covF.length + (h2q4AppF (h2q4F3 E q) j).length) ∧
      H2q4C3 E σ' r' covF)
    (((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 30)) hK (by omega) (by omega)
    (by omega) hF.htop hF.wi
    (fun j σ' r' v h => ⟨by simpa [Function.update_apply] using h.1,
      by simpa [Function.update_apply] using h.2.1,
      by obtain ⟨c, hc1, hc2⟩ := h.2.2.1; exact ⟨c, by simpa [Function.update_apply] using hc1, hc2⟩,
      h.2.2.2⟩)
    ⟨h7, h17, ⟨c0, hc0, by simpa [h2q4AppF_zero] using hc0'⟩, hC⟩ hS.l6 h11 ?_
  · refine (hloop.mono le_rfl ?_)
    rintro σ' r' ⟨f1, ⟨f2, f3, ⟨c, f4, f5⟩, f6⟩, -, f7, f8⟩
    refine ⟨f1, f2, f3, by simpa [h2q4Full3] using f7, ⟨c, f4, by simpa [h2q4Full3] using f5⟩,
      by simpa [h2q4Full3] using f8, ?_⟩
    exact hC.extend (hC.loc_eq f6) (by simpa [h2q4Full3] using f8)
  · intro j σ' r' hj hS' hP hc h6 h11' hcap
    obtain ⟨p7, p17, ⟨c, p19, p19'⟩, pC⟩ := hP
    have hmono := h2q4AppF_len_le (h2q4F3 E q) (show j ≤ 5^E.U.n from hj.le)
    have hcn : c + 1 ≤ nPt + 1 := by
      have := h2q4AppF_len_le (h2q4F3 E q) (show j ≤ 5^E.U.n from hj.le)
      unfold h2q4Full3 at hbnd; omega
    have hcnw : ((c + 1 : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast hcn) hnw
    refine (h2q4Body3i_iends hR hQ hF hS' q j _ c hj hc h11' (by rw [p17]) p19
      (by omega) (by omega) hcnw).mono le_rfl ?_
    rintro σ'' r'' ⟨c1', c2', c3, c4, c5, c6, c7⟩
    refine ⟨c1', c2', ⟨?_, c5, ⟨(σ''.loc 19).toNat, ?_, ?_⟩, ?_⟩, c2'.l6, c3, c6⟩
    · rw [c7 7 (by omega) (by omega) (by omega) (by omega)]; exact p7
    · have : 0 ≤ σ''.loc 19 := by omega
      exact (Int.toNat_of_nonneg this).symm
    · have : 0 ≤ σ''.loc 19 := by omega
      rw [h2q4AppF_succ]; simp; omega
    · refine pC.frame (fun y h1 h2 => ?_) c6 (by omega)
      exact c7 y (by omega) (by omega) (by omega) (by omega)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Ph3b` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): phase 3, the pair words
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q4_range_getD {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem h2q4_fm_flat {α β : Type} (l : List ℕ) (w : ℕ → α) (P : α → Prop) [DecidablePred P]
    (q : α) (g : α × α → List β) :
    (((l.map w).filterMap fun b => if P b then some (q, b) else none).flatMap g) =
      l.flatMap (fun k => if P (w k) then g (q, w k) else []) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : P (w a)
    · rw [List.map_cons, List.filterMap_cons, if_pos h, List.flatMap_cons, List.flatMap_cons, ih,
        if_pos h]
    · rw [List.map_cons, List.filterMap_cons, if_neg h, List.flatMap_cons, ih, if_neg h,
        List.nil_append]

/-- The pair words of the route `q` as the flattened pair list. -/
theorem h2q4Full3_eq (E : H2q4SP) (q : Word E.U.n) :
    h2q4Full3 E q = (h2q4PairF E.ρ q).flatMap fun qb => [h2Q3SC qb.1, h2Q3SC qb.2] := by
  unfold h2q4Full3 h2q4AppF h2q4F3 h2q4PairF
  rw [h2q3s4_allWords_eq, h2q4_fm_flat (P := fun b => E.U.Inc E.ρ q b)]

/-- The block of the outer round `i`. -/
def h2q4F3o (E : H2q4SP) (i : ℕ) : List ℤ :=
  h2q4Full3 E ((h2Q3SRoutes E.Ac E.p).getD i (fun _ => none))

theorem h2q4AppF_F3o (E : H2q4SP) :
    h2q4AppF (h2q4F3o E) (h2Q3SRoutes E.Ac E.p).length =
      (h2Q3SCovPairs E.Ac E.ρ E.p).flatMap fun qb => [h2Q3SC qb.1, h2Q3SC qb.2] := by
  rw [h2q4_covPairs_eq, List.flatMap_assoc]
  unfold h2q4AppF h2q4F3o
  conv_rhs => rw [← h2q4_range_getD (h2Q3SRoutes E.Ac E.p) (fun _ => none)]
  rw [List.flatMap_map]
  simp [h2q4Full3_eq]

theorem h2q4_len_pairWords {U : UnitSpec} (l : List (Word U.n × Word U.n)) :
    (l.flatMap fun qb => [h2Q3SC qb.1, h2Q3SC qb.2]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]; ring

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

theorem H2q4C3.same {E : H2q4SP} {σ σ' : State} {r r' : Set ℤ} {covF : List ℤ}
    (h : H2q4C3 E σ r covF) (hl : ∀ y, 12 ≤ y → y ≤ 16 → σ'.loc y = σ.loc y)
    (hm : σ'.mem = σ.mem) (hr : r ⊆ r') : H2q4C3 E σ' r' covF := by
  obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := h
  refine ⟨by rw [hl 12 le_rfl (by omega)]; exact a12, by rw [hl 13 (by omega) (by omega)]; exact a13,
    by rw [hl 14 (by omega) (by omega)]; exact a14, by rw [hl 15 (by omega) (by omega)]; exact a15,
    by rw [hl 16 (by omega) le_rfl]; exact a16, ?_, ?_, ?_⟩
  · exact aC.frame (fun z _ _ => by rw [hm]) hr
  · exact aR.frame (fun z _ _ => by rw [hm]) hr
  · exact aV.frame (fun z _ _ => by rw [hm]) hr

theorem h2q4Body3o_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r)
    (i : ℕ) (hi : i < (h2Q3SRoutes E.Ac E.p).length) (covF : List ℤ) (nPt : ℕ)
    (hC : H2q4C3 E σ r covF) (h7 : σ.loc 7 = i)
    (h11 : σ.loc 11 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
      covF.length : ℕ) : ℤ))
    (h19 : ∃ c : ℕ, σ.loc 19 = c ∧ 2*c = covF.length)
    (hbnd : covF.length + (h2q4F3o E i).length ≤ 2*nPt)
    (hnP : E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length + 2*nPt ≤
      E.s + h2Q3SWsCells E.U.n)
    (hnw : ((nPt + 1 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q4Body3o A) σ r
      (10 + (5^E.U.n*((((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 30))+8)+6))
      fun σ' r' => H2q4SEnv E σ' r' ∧ σ'.loc 7 = i ∧
        σ'.loc 11 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
          covF.length + (h2q4F3o E i).length : ℕ) : ℤ) ∧
        (∃ c : ℕ, σ'.loc 19 = c ∧ 2*c = covF.length + (h2q4F3o E i).length) ∧
        h2q4Wrote σ σ' r r' (E.s + 14 + (E.Ac.cands E.ρ E.p).length +
          (h2Q3SRoutes E.Ac E.p).length + covF.length) (h2q4F3o E i) ∧
        H2q4C3 E σ' r' (covF ++ h2q4F3o E i) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hC' := hC
  obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := hC'
  set q := (h2Q3SRoutes E.Ac E.p).getD i (fun _ => none) with hq
  have hqi : q = (h2Q3SRoutes E.Ac E.p)[i] := by
    rw [hq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hcode : σ.mem (E.s + 14 + (E.Ac.cands E.ρ E.p).length + i) = h2Q3SC q := by
    have := aR.1 i (by simpa using hi)
    rw [this]; simp [hqi]
  have hlive : ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + i : ℕ) : ℤ) ∈ r := by
    have := aR.2 i (by omega) (by simpa using hi)
    simpa using this
  have hnr := h2q4_routes_len E.Ac E.p
  have hcC := h2q4_cands_len E.Ac E.ρ E.p
  have hpl := h2q4_pairs_len E.Ac E.ρ E.p
  have hcells := h2q4_cells E.U.n _ _ _ hcC hnr hpl
  unfold h2q4Body3o
  have hn : (((E.s + 14 + (E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) + (i : ℤ)).toNat =
      E.s + 14 + (E.Ac.cands E.ρ E.p).length + i := by omega
  refine IEnds.setAtThen' (h2Q3SC q) ?_ ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, a14, h7, Limits.Addr, abs_le]
    omega
  · simp only [Expr.val, Op.eval, a14, h7, hn]; exact hcode
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, a14, h7, hn]
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    simpa using hlive
  have hfo : h2q4F3o E i = h2q4Full3 E q := rfl
  rw [hfo] at hbnd ⊢
  have hS1 : H2q4SEnv E ⟨Function.update σ.loc 17 (h2Q3SC q), σ.mem⟩ r :=
    hS.upd hF 17 _ (by omega) rfl rfl subset_rfl
  have hl1 : ∀ y, 12 ≤ y → y ≤ 16 → (Function.update σ.loc 17 (h2Q3SC q)) y = σ.loc y :=
    fun y h1 h2 => by simp [Function.update_of_ne (show y ≠ 17 by omega)]
  have hC1 : H2q4C3 E ⟨Function.update σ.loc 17 (h2Q3SC q), σ.mem⟩ r covF :=
    hC.same hl1 rfl subset_rfl
  have hin := h2q4Inner3_iends (lim := lim) (P := P) (d := d) hR hQ hF hS1 q i covF nPt hC1
    (by simp [Function.update_of_ne, h7]) (by simp [Function.update_of_ne, h11]) (by simp)
    (by obtain ⟨c, hc, hc'⟩ := h19; exact ⟨c, by simp [Function.update_of_ne, hc], hc'⟩)
    hbnd hnP hnw
  refine hin.mono (by simp [Expr.cost] <;> omega) ?_
  rintro σ' r' ⟨f1, f2, f3, f4, f5, f6, f7⟩
  exact ⟨f1, f2, f4, f5, h2q4Wrote.congr (σ2 := σ') f6 rfl rfl, f7⟩


/-- The state after phase 3. -/
def H2q4P3 (E : H2q4SP) (σ : State) (r : Set ℤ) : Prop :=
  H2q4SEnv E σ r ∧
    σ.loc 11 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
      2*(h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) ∧
    σ.loc 19 = (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) ∧
    H2q4C3 E σ r ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap fun qb => [h2Q3SC qb.1, h2Q3SC qb.2])

theorem h2q4_cells_CRP {E : H2q4SP} :
    14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
      2*(h2Q3SCovPairs E.Ac E.ρ E.p).length ≤ h2Q3SWsCells E.U.n := by
  have := h2q4_cells E.U.n _ _ _ (h2q4_cands_len E.Ac E.ρ E.p) (h2q4_routes_len E.Ac E.p)
    (h2q4_pairs_len E.Ac E.ρ E.p)
  generalize 5^E.U.n = N at this
  omega

theorem h2q4Phase3_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hP2 : H2q4P2 E σ r) :
    IEnds lim P d (h2q4Phase3 A) σ r
      (5^E.U.n*((10 + (5^E.U.n*((((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 30))+8)+6))+8)+6+40)
      (H2q4P3 E) := by
  obtain ⟨hS, e11, e12, e13, e14, e15, e16, eC, eR⟩ := hP2
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hword := hF.ulim.2.2
  have hpw := h2q4_pow_word E.U.n E.U.L
  have h5 : 5^E.U.n ≤ 5^(E.U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcRP := h2q4_cells_CRP (E := E)
  have hnr := h2q4_routes_len E.Ac E.p
  have hK : (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (le_trans hnr h5)) (le_trans hpw hword)
  have hnw' : (h2Q3SCovPairs E.Ac E.ρ E.p).length + 1 ≤ lim.space := by omega
  have hnw : ((((h2Q3SCovPairs E.Ac E.ρ E.p).length) + 1 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hnw') hsw
  unfold h2q4Phase3
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  have hS1 : H2q4SEnv E ⟨Function.update σ.loc 19 0, σ.mem⟩ r :=
    hS.upd hF 19 _ (by omega) rfl rfl subset_rfl
  have hB : E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
      (h2q4AppF (h2q4F3o E) (h2Q3SRoutes E.Ac E.p).length).length ≤
      E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
      2*(h2Q3SCovPairs E.Ac E.ρ E.p).length := by
    rw [h2q4AppF_F3o, h2q4_len_pairWords]
  have hloop := h2q4AppendLoop (lim := lim) (P := P) (d := d) (E := E) (i := 7) (hr := 16) (ar := 11)
    (body := h2q4Body3o A) hS1 (h2Q3SRoutes E.Ac E.p).length (h2q4F3o E)
    (E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length)
    (E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
      2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) hB
    (fun j σ' r' => (∃ c : ℕ, σ'.loc 19 = c ∧ 2*c = (h2q4AppF (h2q4F3o E) j).length) ∧
      H2q4C3 E σ' r' (h2q4AppF (h2q4F3o E) j))
    (10 + (5^E.U.n*((((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 30))+8)+6)) hK
    (by omega) (by omega) (by omega) hF.htop hF.wi
    (fun j σ' r' v h => ⟨by obtain ⟨c, hc1, hc2⟩ := h.1; exact ⟨c, by simpa [Function.update_apply] using hc1, hc2⟩,
      h.2.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ 7 by omega]) rfl subset_rfl⟩)
    ⟨⟨0, by simp, by simp [h2q4AppF_zero]⟩,
      ⟨by simpa using e12, by simpa using e13, by simpa using e14, by simpa using e15,
        by simpa using e16, eC, eR, by simpa [h2q4AppF_zero] using h2q4Filled.nil _ r _⟩⟩
    (by simpa using e16) (by simpa using e11) ?_
  · have hT := Nat.mul_le_mul_right ((10 + (5^E.U.n*((((4 + c1*(E.U.n+1)) +
      (6 + c2*((E.U.n+1)*(E.U.L+2))) + 30))+8)+6))+8) hnr
    refine hloop.mono (by simp [Expr.cost] <;> omega) ?_
    rintro σ' r' ⟨f1, ⟨⟨c, f2, f2'⟩, fC⟩, f4, f5, f6⟩
    rw [h2q4AppF_F3o] at f2' fC f5
    rw [h2q4_len_pairWords] at f2' f5
    refine ⟨f1, by simpa using f5, ?_, fC⟩
    have : c = (h2Q3SCovPairs E.Ac E.ρ E.p).length := by omega
    rw [f2, this]
  · intro j σ' r' hj hS' hP hc h6 h11' hcap
    obtain ⟨⟨c, hc19, hc2⟩, hC⟩ := hP
    have hmono := h2q4AppF_len_le (h2q4F3o E) (show j+1 ≤ (h2Q3SRoutes E.Ac E.p).length from hj)
    have hbnd : (h2q4AppF (h2q4F3o E) j).length + (h2q4F3o E j).length ≤
        2*(h2Q3SCovPairs E.Ac E.ρ E.p).length := by omega
    refine (h2q4Body3o_iends hR hQ hF hS' j hj _ _ hC hc h11' ⟨c, hc19, hc2⟩ hbnd (by omega)
      hnw).mono le_rfl ?_
    rintro σ'' r'' ⟨c1', c2', c3, ⟨c', c4, c5⟩, c6, c7⟩
    refine ⟨c2', c1', ⟨⟨c', c4, ?_⟩, ?_⟩, c7.2.2.2.2.1, c3, c6⟩
    · rw [h2q4AppF_succ]; simp; omega
    · rw [h2q4AppF_succ]; exact c7

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Ph4` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): phase 4 (the zero counters)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q4AppF_zeros (K : ℕ) : h2q4AppF (fun _ => [0]) K = List.replicate K 0 := by
  induction K with
  | zero => simp [h2q4AppF_zero]
  | succ K ih => rw [h2q4AppF_succ, ih]; simp [List.replicate_succ']

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

theorem h2q4ZeroBody_iends {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hS : H2q4SEnv E σ r) (ad : ℕ) (had : σ.loc 11 = ad) (hsad : E.s ≤ ad)
    (hcap : ad + 1 ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (.store (v 11) (k 0) ;; .set 11 (v 11 +' k 1)) σ r 12
      fun σ' r' => H2q4SEnv E σ' r' ∧ σ'.loc 11 = ((ad + 1 : ℕ) : ℤ) ∧
        h2q4Wrote σ σ' r r' ad [0] ∧ (∀ y, y ≠ 11 → σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hn : ((ad : ℤ)).toNat = ad := by simp
  refine IEnds.storeThenP4 trivial (by simp [Expr.Safe]; omega) ?_ (reads_reg rfl) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp [Limits.Addr, Expr.val, had]; omega
  have e11 : (v 11 : Expr).val σ = ad := by simp [Expr.val, had]
  simp only [e11, hn]
  refine IEnds.set (by simp [Expr.Safe, Expr.val, Op.eval, had, abs_le]; omega) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  have hw1 : h2q4Wrote σ ⟨σ.loc, Function.update σ.mem ad ((k 0 : Expr).val σ)⟩ r
      (insert (ad : ℤ) r) ad [0] := by
    have := h2q4Wrote.single (σ := σ) (σ' := ⟨σ.loc, Function.update σ.mem ad ((k 0 : Expr).val σ)⟩)
      (r := r) (a := ad) (x := (k 0 : Expr).val σ) rfl rfl
    simpa [Expr.val] using this
  refine ⟨?_, by simp [Expr.val, Op.eval, had], hw1.congr rfl rfl, fun y hy => by simp [Function.update_of_ne hy]⟩
  refine hS.step hF.htop hF.wi (fun y hy => ?_) (fun z hz => ?_) (Set.subset_insert _ _)
  · simp [Function.update_of_ne (show y ≠ 11 by omega)]
  · simp only [Function.update_apply]
    rw [if_neg]; omega

/-- The base address of the pair words. -/
def h2q4Base (E : H2q4SP) : ℕ :=
  E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length

/-- The appended-words state: the environment, the append pointer, the written block. -/
def H2q4D (E : H2q4SP) (σ : State) (r : Set ℤ) (covF : List ℤ) : Prop :=
  H2q4SEnv E σ r ∧ σ.loc 11 = ((h2q4Base E + covF.length : ℕ) : ℤ) ∧ H2q4C3 E σ r covF

theorem h2q4Zero_iends {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hr : ℕ) (h7 : hr ≠ 7) (h11 : hr ≠ 11) (K : ℕ) (covF : List ℤ)
    (hD : H2q4D E σ r covF) (hK : σ.loc hr = K)
    (hcap : h2q4Base E + covF.length + K ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (h2q4Zero hr) σ r (K*(12+8)+6) fun σ' r' =>
      H2q4D E σ' r' (covF ++ List.replicate K 0) ∧
      (∀ y, y ≠ 7 → y ≠ 11 → σ'.loc y = σ.loc y) := by
  obtain ⟨hS, e11, hC⟩ := hD
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hKw : (K : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by unfold h2q4Base at hcap; omega : K ≤ lim.space)) hsw
  unfold h2q4Zero
  have hlenZ : ∀ j, (h2q4AppF (fun _ => [(0:ℤ)]) j).length = j := by
    intro j; rw [h2q4AppF_zeros]; simp
  have hloop := h2q4AppendLoop (lim := lim) (P := P) (d := d) (E := E) (i := 7) (hr := hr) (ar := 11)
    (body := .store (v 11) (k 0) ;; .set 11 (v 11 +' k 1)) hS K (fun _ => [(0:ℤ)])
    (h2q4Base E + covF.length) (h2q4Base E + covF.length + K) (by rw [hlenZ])
    (fun j σ' r' => H2q4C3 E σ' r' (covF ++ List.replicate j 0) ∧
      ∀ y, y ≠ 7 → y ≠ 11 → σ'.loc y = σ.loc y)
    12 hKw (by omega) h7 (by omega) hF.htop hF.wi
    (fun j σ' r' v h => ⟨h.1.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ 7 by omega]) rfl subset_rfl,
      fun y h7' h11' => by simp [Function.update_apply, h7', h.2 y h7' h11']⟩)
    ⟨by simpa using hC, fun y _ _ => rfl⟩ hK (by simpa using e11) ?_
  · refine hloop.mono (by omega) ?_
    rintro σ' r' ⟨f1, ⟨f2, f3⟩, f4, f5, f6⟩
    refine ⟨⟨f1, ?_, f2⟩, f3⟩
    rw [f5, hlenZ]; simp; omega
  · intro j σ' r' hj hS' hP hc h6 h11' hcap'
    obtain ⟨pC, pF⟩ := hP
    rw [hlenZ] at h11' hcap'
    refine (h2q4ZeroBody_iends (lim := lim) (P := P) (d := d) hF hS' (h2q4Base E + covF.length + j)
      h11' (by unfold h2q4Base; omega) (by omega)).mono le_rfl ?_
    rintro σ'' r'' ⟨q1, q2, q3, q4⟩
    have hlc : ∀ y, 12 ≤ y → y ≤ 16 → σ''.loc y = σ'.loc y := fun y h1 h2 => q4 y (by omega)
    have e : E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
        (covF ++ List.replicate j 0).length = h2q4Base E + covF.length + j := by
      simp [h2q4Base]; omega
    refine ⟨by rw [q4 7 (by omega)]; simpa using hc, q1, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · have h1 := pC.extend (σ' := σ'') (r' := r'') (l := [0]) hlc (by rw [e]; exact q3)
      simpa [List.replicate_succ', List.append_assoc] using h1
    · intro y h7' h11'
      rw [q4 y h11', pF y h7' h11']
    · rw [q4 hr (by omega)]; exact h6
    · rw [q2, hlenZ]; simp [hlenZ]
    · simpa [hlenZ] using q3

/-- The pair words, then a second copy of the routes. -/
def h2q4PW (E : H2q4SP) : List ℤ :=
  (h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2]) ++
    (h2Q3SRoutes E.Ac E.p).map h2Q3SC

/-- Its length. -/
def h2q4PL (E : H2q4SP) : ℕ := 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length

theorem h2q4PW_len (E : H2q4SP) : (h2q4PW E).length = h2q4PL E := by
  unfold h2q4PW h2q4PL; rw [List.length_append, h2q4_len_pairWords]; simp

theorem h2q4_cells_u {E : H2q4SP} :
    14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length + h2q4PL E +
      (h2Q3SCovPairs E.Ac E.ρ E.p).length +
      (h2Q3SCovPairs E.Ac E.ρ E.p).length + 5^E.U.n + 5^E.U.n + (h2Q3SRoutes E.Ac E.p).length +
      (h2Q3SRoutes E.Ac E.p).length + ((E.Ac.cands E.ρ E.p).length +
      (h2Q3SCovPairs E.Ac E.ρ E.p).length) ≤ h2Q3SWsCells E.U.n := by
  have hC := h2q4_cands_len E.Ac E.ρ E.p
  have hR := h2q4_routes_len E.Ac E.p
  have hP := h2q4_pairs_len E.Ac E.ρ E.p
  unfold h2q4PL h2Q3SWsCells
  have h25 : (25:ℕ)^E.U.n = 5^E.U.n*5^E.U.n := by rw [← mul_pow]; norm_num
  have h1 : 1 ≤ 5^E.U.n := Nat.one_le_pow _ _ (by norm_num)
  rw [h25]
  generalize 5^E.U.n = N at *
  nlinarith

theorem h2q4Phase4_iends {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hD : H2q4D E σ r (h2q4PW E)) (e19 : σ.loc 19 = (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ)) :
    IEnds lim P d h2q4Phase4 σ r
      ((h2Q3SCovPairs E.Ac E.ρ E.p).length*(12+8)+6+30)
      fun σ' r' => H2q4D E σ' r' (h2q4PW E ++ List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length 0) ∧
        σ'.loc 19 = (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) ∧
        σ'.loc 21 = ((h2q4Base E + h2q4PL E : ℕ) : ℤ) ∧
        σ'.loc 22 = ((h2q4Base E + (h2q4PL E + (h2Q3SCovPairs E.Ac E.ρ E.p).length) : ℕ) : ℤ) ∧
        σ'.loc 20 = σ.loc 20 := by
  obtain ⟨hS, e11, hC⟩ := hD
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hp5 : (0:ℤ) ≤ (5:ℤ)^E.U.n := by positivity
  have hp5' : (0:ℤ) ≤ ((5:ℕ):ℤ)^E.U.n := by positivity
  unfold h2q4Phase4
  refine IEnds.setAtThen' ((h2q4Base E + h2q4PL E : ℕ) : ℤ) (by simp [Expr.Safe])
    (by simp [Expr.val, e11, h2q4PW_len]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  have hS1 : H2q4SEnv E ⟨Function.update σ.loc 21 ((h2q4Base E + h2q4PL E : ℕ) : ℤ), σ.mem⟩ r :=
    hS.upd hF 21 _ (by omega) rfl rfl subset_rfl
  have hD1 : H2q4D E ⟨Function.update σ.loc 21 ((h2q4Base E + h2q4PL E : ℕ) : ℤ), σ.mem⟩ r (h2q4PW E) :=
    ⟨hS1, by simp [h2q4PW_len, h2q4Base] at e11 ⊢; simpa using e11,
      hC.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ 21 by omega]) rfl subset_rfl⟩
  have hcap : h2q4Base E + (h2q4PW E).length + (h2Q3SCovPairs E.Ac E.ρ E.p).length ≤
      E.s + h2Q3SWsCells E.U.n := by
    rw [h2q4PW_len]; unfold h2q4Base; omega
  refine IEnds.seq _ (h2q4Zero_iends (lim := lim) (P := P) (d := d) hF 19 (by omega) (by omega)
    (h2Q3SCovPairs E.Ac E.ρ E.p).length (h2q4PW E) hD1 (by simpa using e19) hcap) ?_ (by simp only [Expr.cost]; omega)
  rintro σ1 r1 ⟨⟨g1, g2, g3⟩, g4⟩
  refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  have hS2 : H2q4SEnv E ⟨Function.update σ1.loc 22 (σ1.loc 11), σ1.mem⟩ r1 :=
    g1.upd hF 22 _ (by omega) rfl rfl subset_rfl
  refine ⟨⟨hS2, ?_, g3.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ 22 by omega]) rfl subset_rfl⟩, ?_, ?_, ?_, ?_⟩
  · simpa using g2
  · simp [g4 19 (by omega) (by omega), e19]
  · simp [g4 21 (by omega) (by omega)]
  · simp [g2, h2q4PW_len]
  · simp [g4 20 (by omega) (by omega)]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Ph5` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): phase 5 helpers (the rows)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q4_rd {σ : State} {r : Set ℤ} {a : ℕ} {F : List ℤ} (h : h2q4Filled σ r a F) (j : ℕ)
    (hj : j < F.length) : σ.mem (a + j) = F[j] ∧ ((a + j : ℕ) : ℤ) ∈ r :=
  ⟨by simpa using h.1 j (by simpa using hj), by simpa using h.2 j (by omega) (by simpa using hj)⟩

theorem h2q4_pw_get {α : Type} (f g : α → ℤ) (l : List α) (i : ℕ) (hi : i < l.length) :
    (∃ h : 2*i < (l.flatMap fun x => [f x, g x]).length,
      (l.flatMap fun x => [f x, g x])[2*i] = f l[i]) ∧
    (∃ h : 2*i+1 < (l.flatMap fun x => [f x, g x]).length,
      (l.flatMap fun x => [f x, g x])[2*i+1] = g l[i]) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < t.length := by simpa using hi
      obtain ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩ := ih i hi'
      refine ⟨⟨by simp; omega, ?_⟩, ⟨by simp; omega, ?_⟩⟩
      · have : 2*(i+1) = 2*i + 2 := by ring
        simp only [this, List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
        simpa using e1
      · have : 2*(i+1)+1 = (2*i+1) + 2 := by ring
        simp only [this, List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
        simpa using e2

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

theorem h2q4Push_iends {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hS : H2q4SEnv E σ r) (vr : ℕ) (hvr : 11 < vr) (ad : ℕ) (had : σ.loc 11 = ad) (hsad : E.s ≤ ad)
    (hcap : ad + 1 ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (.store (v 11) (v vr) ;; .set 11 (v 11 +' k 1)) σ r 12
      fun σ' r' => H2q4SEnv E σ' r' ∧ σ'.loc 11 = ((ad + 1 : ℕ) : ℤ) ∧
        h2q4Wrote σ σ' r r' ad [σ.loc vr] ∧ (∀ y, y ≠ 11 → σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hn : ((ad : ℤ)).toNat = ad := by simp
  refine IEnds.storeThenP4 trivial (by simp [Expr.Safe]) ?_ (reads_reg rfl) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp [Limits.Addr, Expr.val, had]; omega
  have e11 : (v 11 : Expr).val σ = ad := by simp [Expr.val, had]
  simp only [e11, hn]
  refine IEnds.set (by simp [Expr.Safe, Expr.val, Op.eval, had, abs_le]; omega) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  have hw1 : h2q4Wrote σ ⟨σ.loc, Function.update σ.mem ad ((v vr : Expr).val σ)⟩ r
      (insert (ad : ℤ) r) ad [σ.loc vr] := by
    have := h2q4Wrote.single (σ := σ) (σ' := ⟨σ.loc, Function.update σ.mem ad ((v vr : Expr).val σ)⟩)
      (r := r) (a := ad) (x := (v vr : Expr).val σ) rfl rfl
    simpa [Expr.val] using this
  refine ⟨?_, by simp [Expr.val, Op.eval, had], hw1.congr rfl rfl, fun y hy => by simp [Function.update_of_ne hy]⟩
  refine hS.step hF.htop hF.wi (fun y hy => ?_) (fun z hz => ?_) (Set.subset_insert _ _)
  · simp [Function.update_of_ne (show y ≠ 11 by omega)]
  · simp only [Function.update_apply]
    rw [if_neg]; omega

/-- The row cost of phase 5. -/
def h2q4RowT (c2 n L N : ℕ) : ℕ := N*((8 + c2*((n+1)*(L+2)))+28)+6+60

theorem h2q4Row5a_iends {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hS : H2q4SEnv E σ r) (i : ℕ) (hi : i < (h2Q3SCovPairs E.Ac E.ρ E.p).length) (covF : List ℤ)
    (hC : H2q4C3 E σ r covF) (hpre : ∃ T, covF = h2q4PW E ++ T) (h7 : σ.loc 7 = i)
    (h11 : σ.loc 11 = ((h2q4Base E + covF.length : ℕ) : ℤ))
    (hcap : h2q4Base E + covF.length + 1 ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (h2q4Row5a A) σ r (h2q4RowT c2 E.U.n E.U.L (5^E.U.n))
      fun σ' r' => H2q4SEnv E σ' r' ∧ σ'.loc 7 = i ∧
        σ'.loc 11 = ((h2q4Base E + (covF.length + 1) : ℕ) : ℤ) ∧
        h2q4Wrote σ σ' r r' (h2q4Base E + covF.length)
          [(((E.Ac.cands E.ρ E.p).countP (h2Q3SCovSet E.Ac E.p
            ((h2Q3SCovPairs E.Ac E.ρ E.p)[i])) : ℕ) : ℤ)] ∧
        (∀ y, y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 17 → y ≠ 28 → y ≠ 29 →
          σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hnC := h2q4_cands_len E.Ac E.ρ E.p
  have hC' := hC
  obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := hC'
  obtain ⟨T, hT⟩ := hpre
  set pr := (h2Q3SCovPairs E.Ac E.ρ E.p)[i] with hpr
  have hlenpw := h2q4PW_len E
  have hrd := fun j (hj : j < 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) =>
    h2q4_rd aV j (by rw [hT]; simp [hlenpw, h2q4PL]; omega)
  have hq : σ.mem (h2q4Base E + 2*i) = h2Q3SC pr.1 ∧ ((h2q4Base E + 2*i : ℕ) : ℤ) ∈ r := by
    have h1 := hrd (2*i) (by omega)
    obtain ⟨⟨hh, e⟩, -⟩ := h2q4_pw_get (fun qb : Word E.U.n × Word E.U.n => h2Q3SC qb.1)
      (fun qb => h2Q3SC qb.2) (h2Q3SCovPairs E.Ac E.ρ E.p) i hi
    refine ⟨?_, h1.2⟩
    have h1' : σ.mem (h2q4Base E + 2*i) = _ := h1.1
    rw [h1']
    simp only [hT]
    have hh2 : 2*i < ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2]) ++
        (h2Q3SRoutes E.Ac E.p).map h2Q3SC).length := by
      have := hlenpw; simp only [h2q4PW, h2q4PL] at this ⊢; omega
    have hA : 2*i < (h2q4PW E).length := by rw [hlenpw]; unfold h2q4PL; omega
    rw [List.getElem_append_left hA]
    simp only [h2q4PW]
    rw [List.getElem_append_left hh]
    exact e
  have hb : σ.mem (h2q4Base E + 2*i + 1) = h2Q3SC pr.2 ∧ ((h2q4Base E + 2*i + 1 : ℕ) : ℤ) ∈ r := by
    have h1 := hrd (2*i+1) (by omega)
    obtain ⟨-, ⟨hh, e⟩⟩ := h2q4_pw_get (fun qb : Word E.U.n × Word E.U.n => h2Q3SC qb.1)
      (fun qb => h2Q3SC qb.2) (h2Q3SCovPairs E.Ac E.ρ E.p) i hi
    have hlive : ((h2q4Base E + 2*i + 1 : ℕ) : ℤ) ∈ r := by
      have h := h1.2
      have e : (h2q4Base E + 2*i + 1 : ℕ) = h2q4Base E + (2*i+1) := by omega
      rw [e]; exact h
    refine ⟨?_, hlive⟩
    have h1' : σ.mem (h2q4Base E + (2*i+1)) = _ := h1.1
    rw [← add_assoc] at h1'
    rw [h1']
    simp only [hT]
    have hh2 : 2*i+1 < ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2]) ++
        (h2Q3SRoutes E.Ac E.p).map h2Q3SC).length := by
      have := hlenpw; simp only [h2q4PW, h2q4PL] at this ⊢; omega
    have hA : 2*i+1 < (h2q4PW E).length := by rw [hlenpw]; unfold h2q4PL; omega
    rw [List.getElem_append_left hA]
    simp only [h2q4PW]
    rw [List.getElem_append_left hh]
    exact e
  have hn1 : ((h2q4Base E : ℤ) + i + i).toNat = h2q4Base E + 2*i := by omega
  have hn2 : ((h2q4Base E : ℤ) + i + i + 1).toNat = h2q4Base E + 2*i + 1 := by omega
  have e15 : σ.loc 15 = (h2q4Base E : ℤ) := by rw [a15]; rfl
  have hbs : h2q4Base E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length ≤ lim.space := by
    unfold h2q4Base; omega
  have hp5 : (0:ℤ) ≤ ((5:ℕ):ℤ)^E.U.n := by positivity
  unfold h2q4Row5a
  refine IEnds.setAtThen' (h2Q3SC pr.1) ?_ ?_ ?_ (by simp [Expr.cost, h2q4RowT] <;> omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, e15, h7, Limits.Addr, abs_le]
    have hw : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> omega
  · simp only [Expr.val, Op.eval, e15, h7, hn1]; exact hq.1
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, e15, h7, hn1]
    refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, ?_⟩
    have e : ((h2q4Base E : ℤ) + i + i) = ((h2q4Base E + 2*i : ℕ) : ℤ) := by push_cast; ring
    rw [e]; exact hq.2
  have hS1 : H2q4SEnv E ⟨Function.update σ.loc 17 (h2Q3SC pr.1), σ.mem⟩ r :=
    hS.upd hF 17 _ (by omega) rfl rfl subset_rfl
  have hC1 : H2q4C3 E ⟨Function.update σ.loc 17 (h2Q3SC pr.1), σ.mem⟩ r covF :=
    hC.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ 17 by omega]) rfl subset_rfl
  have e15a : (Function.update σ.loc 17 (h2Q3SC pr.1)) 15 = (h2q4Base E : ℤ) := by
    simp [Function.update_apply, e15]
  have e7a : (Function.update σ.loc 17 (h2Q3SC pr.1)) 7 = (i : ℤ) := by
    simp [Function.update_apply, h7]
  refine IEnds.setAtThen' (h2Q3SC pr.2) ?_ ?_ ?_ (by simp [Expr.cost, h2q4RowT] <;> omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, e15a, e7a, Limits.Addr, abs_le]
    have hw : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> omega
  · simp only [Expr.val, Op.eval, e15a, e7a, Nat.cast_one, hn2]
    exact hb.1
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, e15a, e7a, Nat.cast_one]
    refine ⟨by simp, ?_⟩
    have e : ((h2q4Base E : ℤ) + i + i + 1) = ((h2q4Base E + 2*i + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]; exact hb.2
  have hS2 : H2q4SEnv E ⟨Function.update (Function.update σ.loc 17 (h2Q3SC pr.1)) 28 (h2Q3SC pr.2), σ.mem⟩ r :=
    hS1.upd hF 28 _ (by omega) rfl rfl subset_rfl
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost, h2q4RowT] <;> omega) ?_
  have hS3 : H2q4SEnv E ⟨Function.update (Function.update (Function.update σ.loc 17 (h2Q3SC pr.1)) 28
      (h2Q3SC pr.2)) 29 0, σ.mem⟩ r := hS2.upd hF 29 _ (by omega) rfl rfl subset_rfl
  have hl3 : ∀ y, y ≠ 17 → y ≠ 28 → y ≠ 29 → (Function.update (Function.update (Function.update σ.loc 17
      (h2Q3SC pr.1)) 28 (h2Q3SC pr.2)) 29 0) y = σ.loc y := fun y h1 h2 h3 => by
    simp [Function.update_apply, h1, h2, h3]
  have hws : h2q4Filled (⟨Function.update (Function.update (Function.update σ.loc 17 (h2Q3SC pr.1)) 28
      (h2Q3SC pr.2)) 29 0, σ.mem⟩ : State) r (E.s + 14) ((E.Ac.cands E.ρ E.p).map h2Q3SC) := aC
  have hloop := h2q4CntLoop_iends (lim := lim) (P := P) (d := d) hS3 hF (E.Ac.cands E.ρ E.p) (E.s + 14)
    (h2Q3SCovSet E.Ac E.p pr)
    (fun l => l 17 = h2Q3SC pr.1 ∧ l 28 = h2Q3SC pr.2) (8 + c2*((E.U.n+1)*(E.U.L+2))) 0 hws
    (by omega) (by simpa [hl3 12 (by omega) (by omega) (by omega)] using a12)
    (by simpa [hl3 13 (by omega) (by omega) (by omega)] using a13) (by simp)
    ⟨by simp [Function.update_apply], by simp [Function.update_apply]⟩
    (fun l hl y hy z => ⟨by rcases hy with rfl | rfl | rfl | rfl <;> simpa [Function.update_apply] using hl.1,
      by rcases hy with rfl | rfl | rfl | rfl <;> simpa [Function.update_apply] using hl.2⟩)
    (by have h1 : (E.Ac.cands E.ρ E.p).length ≤ lim.space := by omega
        have h2 : ((E.Ac.cands E.ρ E.p).length : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h1) hsw
        simpa using h2)
    (fun ω hω σ' r' hS' hX h9 => by
      refine (h2q4_call_elig hQ hF hS' 17 28 9 10 pr.1 pr.2 ω hX.1 hX.2 h9).mono le_rfl ?_
      rintro σ'' r'' ⟨c1, c2', c3⟩
      refine ⟨by rw [c1]; simp [h2Q3SCovSet], c2', c3⟩)
  have hmul : (E.Ac.cands E.ρ E.p).length*((8 + c2*((E.U.n+1)*(E.U.L+2)))+28) ≤
      5^E.U.n*((8 + c2*((E.U.n+1)*(E.U.L+2)))+28) := Nat.mul_le_mul_right _ hnC
  refine IEnds.seq _ hloop ?_ (by simp [Expr.cost, h2q4RowT]; omega)
  rintro σ' r' ⟨g1, g2, g3, g4, g5⟩
  have g11 : σ'.loc 11 = ((h2q4Base E + covF.length : ℕ) : ℤ) := by
    rw [g3 11 (by omega) (by omega) (by omega) (by omega)]
    exact (hl3 11 (by omega) (by omega) (by omega)).trans h11
  refine (h2q4Push_iends (lim := lim) (P := P) (d := d) hF g1 29 (by omega) (h2q4Base E + covF.length)
    g11 (by unfold h2q4Base; omega) hcap).mono (by simp [Expr.cost, h2q4RowT]; omega) ?_
  rintro σ'' r'' ⟨q1, q2, q3, q4⟩
  have hfr : ∀ y, y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 17 → y ≠ 28 → y ≠ 29 →
      σ''.loc y = σ.loc y := fun y h8 h9 h10 h11' h17 h28 h29 => by
    rw [q4 y h11', g3 y h8 h9 h10 h29]
    exact hl3 y h17 h28 h29
  refine ⟨q1, ?_, q2, ?_, hfr⟩
  · rw [hfr 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h7
  · have := (q3.of_mem (σ0 := σ) (by rw [g4])).mono_r g5
    rw [g2] at this
    simpa using this

theorem H2q4SEnv.sameMem {E : H2q4SP} {σ σ' : State} {r r' : Set ℤ} (h : H2q4SEnv E σ r)
    (hF : H2q4SFix E lim d) (hl : ∀ y < 7, σ'.loc y = σ.loc y) (hm : σ'.mem = σ.mem) (hr : r ⊆ r') :
    H2q4SEnv E σ' r' :=
  h.step hF.htop hF.wi hl (fun z _ => by rw [hm]) hr

/-- The row cost of phase 5 with the rank call. -/
def h2q4RowTb (c1 c2 n L N : ℕ) : ℕ := h2q4RowT c2 n L N + (4 + c1*(n+1))

theorem h2q4Row5b_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hS : H2q4SEnv E σ r) (i : ℕ) (hi : i < 5^E.U.n) (covF : List ℤ)
    (hC : H2q4C3 E σ r covF) (h7 : σ.loc 7 = i)
    (h11 : σ.loc 11 = ((h2q4Base E + covF.length : ℕ) : ℤ))
    (hcap : h2q4Base E + covF.length + 1 ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (h2q4Row5b A) σ r (h2q4RowTb c1 c2 E.U.n E.U.L (5^E.U.n))
      fun σ' r' => H2q4SEnv E σ' r' ∧ σ'.loc 7 = i ∧
        σ'.loc 11 = ((h2q4Base E + (covF.length + 1) : ℕ) : ℤ) ∧
        h2q4Wrote σ σ' r r' (h2q4Base E + covF.length)
          [(((E.Ac.cands E.ρ E.p).countP (h2Q3SKeySet E.Ac E.ρ E.p
            ((allWords E.U.n).getD i fun _ => none)) : ℕ) : ℤ)] ∧
        (∀ y, y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 17 → y ≠ 28 → y ≠ 29 →
          σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hnC := h2q4_cands_len E.Ac E.ρ E.p
  have hC' := hC
  obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := hC'
  set kw : Word E.U.n := (allWords E.U.n).getD i (fun _ => none) with hkw
  have hp5 : (0:ℤ) ≤ ((5:ℕ):ℤ)^E.U.n := by positivity
  unfold h2q4Row5b
  refine IEnds.seq _ (h2q4_call_rank hR hF hS 7 28 i h7 hi) ?_ (by simp [Expr.cost, h2q4RowTb, h2q4RowT] <;> omega)
  rintro σ1 r1 ⟨hl1, hm1, hr1⟩
  have hl1' : ∀ y, y ≠ 28 → σ1.loc y = σ.loc y := fun y hy => by rw [hl1]; simp [Function.update_of_ne hy]
  have hk28 : σ1.loc 28 = h2Q3SC kw := by rw [hl1]; simp [h2Q3SC, h2Q3RankCode, hkw]
  have hS1 : H2q4SEnv E σ1 r1 := hS.sameMem hF (fun y hy => hl1' y (by omega)) hm1 hr1
  have hC1 : H2q4C3 E σ1 r1 covF := hC.same (fun y h1 h2 => hl1' y (by omega)) hm1 hr1
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost, h2q4RowTb, h2q4RowT] <;> omega) ?_
  have hS3 : H2q4SEnv E ⟨Function.update σ1.loc 29 0, σ1.mem⟩ r1 :=
    hS1.upd hF 29 _ (by omega) rfl rfl subset_rfl
  have hws : h2q4Filled (⟨Function.update σ1.loc 29 0, σ1.mem⟩ : State) r1 (E.s + 14)
      ((E.Ac.cands E.ρ E.p).map h2Q3SC) := by
    have := aC.frame (σ' := σ1) (r' := r1) (fun z _ _ => by rw [hm1]) hr1
    exact this
  have hl3 : ∀ y, y ≠ 28 → y ≠ 29 → (Function.update σ1.loc 29 0) y = σ.loc y := fun y h1 h2 => by
    simp [Function.update_apply, h2, hl1' y h1]
  have hloop := h2q4CntLoop_iends (lim := lim) (P := P) (d := d) hS3 hF (E.Ac.cands E.ρ E.p) (E.s + 14)
    (h2Q3SKeySet E.Ac E.ρ E.p kw)
    (fun l => l 28 = h2Q3SC kw) (7 + c2*((E.U.n+1)*(E.U.L+2))) 0 hws
    (by omega) (by show (Function.update σ1.loc 29 0) 12 = _; rw [hl3 12 (by omega) (by omega)]; simpa using a12)
    (by show (Function.update σ1.loc 29 0) 13 = _; rw [hl3 13 (by omega) (by omega)]; simpa using a13) (by simp)
    (by simp [Function.update_apply, hk28])
    (fun l hl y hy z => by rcases hy with rfl | rfl | rfl | rfl <;> simpa [Function.update_apply] using hl)
    (by have h1 : (E.Ac.cands E.ρ E.p).length ≤ lim.space := by omega
        have h2 : ((E.Ac.cands E.ρ E.p).length : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h1) hsw
        simpa using h2)
    (fun ω hω σ' r' hS' hX h9 => by
      refine (h2q4_call_keyFits hQ hF hS' 9 28 10 ω kw h9 hX).mono le_rfl ?_
      rintro σ'' r'' ⟨c1, c2', c3⟩
      refine ⟨by rw [c1]; simp [h2Q3SKeySet], c2', c3⟩)
  have hmul : (E.Ac.cands E.ρ E.p).length*((7 + c2*((E.U.n+1)*(E.U.L+2)))+28) ≤
      5^E.U.n*((8 + c2*((E.U.n+1)*(E.U.L+2)))+28) :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ hnC)
  refine IEnds.seq _ hloop ?_ (by simp [Expr.cost, h2q4RowTb, h2q4RowT]; omega)
  rintro σ' r' ⟨g1, g2, g3, g4, g5⟩
  have g11 : σ'.loc 11 = ((h2q4Base E + covF.length : ℕ) : ℤ) := by
    rw [g3 11 (by omega) (by omega) (by omega) (by omega)]
    exact (hl3 11 (by omega) (by omega)).trans h11
  refine (h2q4Push_iends (lim := lim) (P := P) (d := d) hF g1 29 (by omega) (h2q4Base E + covF.length)
    g11 (by unfold h2q4Base; omega) hcap).mono (by simp [Expr.cost, h2q4RowTb, h2q4RowT]; omega) ?_
  rintro σ'' r'' ⟨q1, q2, q3, q4⟩
  have hfr : ∀ y, y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 17 → y ≠ 28 → y ≠ 29 →
      σ''.loc y = σ.loc y := fun y h8 h9 h10 h11' h17 h28 h29 => by
    rw [q4 y h11', g3 y h8 h9 h10 h29]
    exact hl3 y h28 h29
  refine ⟨q1, ?_, q2, ?_, hfr⟩
  · rw [hfr 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h7
  · have := (q3.of_mem (σ0 := σ) (by rw [g4, ← hm1])).mono_r (hr1.trans g5)
    rw [g2] at this
    simpa using this

theorem h2q4Row5c_iends {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hS : H2q4SEnv E σ r) (i : ℕ) (hi : i < (h2Q3SRoutes E.Ac E.p).length) (covF : List ℤ)
    (hC : H2q4C3 E σ r covF) (h7 : σ.loc 7 = i)
    (h11 : σ.loc 11 = ((h2q4Base E + covF.length : ℕ) : ℤ))
    (hcap : h2q4Base E + covF.length + 1 ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (h2q4Row5c A) σ r (h2q4RowT c2 E.U.n E.U.L (5^E.U.n))
      fun σ' r' => H2q4SEnv E σ' r' ∧ σ'.loc 7 = i ∧
        σ'.loc 11 = ((h2q4Base E + (covF.length + 1) : ℕ) : ℤ) ∧
        h2q4Wrote σ σ' r r' (h2q4Base E + covF.length)
          [(((E.Ac.cands E.ρ E.p).countP (h2Q3SRteSet E.Ac E.ρ E.p
            ((h2Q3SRoutes E.Ac E.p)[i])) : ℕ) : ℤ)] ∧
        (∀ y, y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 17 → y ≠ 28 → y ≠ 29 →
          σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hnC := h2q4_cands_len E.Ac E.ρ E.p
  have hnR := h2q4_routes_len E.Ac E.p
  have hC' := hC
  obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := hC'
  set q := (h2Q3SRoutes E.Ac E.p)[i] with hqd
  have hrd := h2q4_rd aR i (by simpa using hi)
  have hq : σ.mem (E.s + 14 + (E.Ac.cands E.ρ E.p).length + i) = h2Q3SC q := by
    rw [hrd.1]; simp [hqd]
  have hn1 : (((E.s + 14 + (E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) + (i : ℤ)).toNat =
      E.s + 14 + (E.Ac.cands E.ρ E.p).length + i := by omega
  have hp5 : (0:ℤ) ≤ ((5:ℕ):ℤ)^E.U.n := by positivity
  unfold h2q4Row5c
  refine IEnds.setAtThen' (h2Q3SC q) ?_ ?_ ?_ (by simp [Expr.cost, h2q4RowT] <;> omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, a14, h7, Limits.Addr, abs_le]
    have hw : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · simp only [Expr.val, Op.eval, a14, h7, hn1]; exact hq
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, a14, h7, hn1]
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    simpa using hrd.2
  have hS1 : H2q4SEnv E ⟨Function.update σ.loc 17 (h2Q3SC q), σ.mem⟩ r :=
    hS.upd hF 17 _ (by omega) rfl rfl subset_rfl
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost, h2q4RowT] <;> omega) ?_
  have hS3 : H2q4SEnv E ⟨Function.update (Function.update σ.loc 17 (h2Q3SC q)) 29 0, σ.mem⟩ r :=
    hS1.upd hF 29 _ (by omega) rfl rfl subset_rfl
  have hl3 : ∀ y, y ≠ 17 → y ≠ 29 → (Function.update (Function.update σ.loc 17 (h2Q3SC q)) 29 0) y
      = σ.loc y := fun y h1 h2 => by simp [Function.update_apply, h1, h2]
  have hws : h2q4Filled (⟨Function.update (Function.update σ.loc 17 (h2Q3SC q)) 29 0, σ.mem⟩ : State) r
      (E.s + 14) ((E.Ac.cands E.ρ E.p).map h2Q3SC) := aC
  have hloop := h2q4CntLoop_iends (lim := lim) (P := P) (d := d) hS3 hF (E.Ac.cands E.ρ E.p) (E.s + 14)
    (h2Q3SRteSet E.Ac E.ρ E.p q)
    (fun l => l 17 = h2Q3SC q) (7 + c2*((E.U.n+1)*(E.U.L+2))) 0 hws
    (by omega) (by show (Function.update (Function.update σ.loc 17 (h2Q3SC q)) 29 0) 12 = _
                   rw [hl3 12 (by omega) (by omega)]; simpa using a12)
    (by show (Function.update (Function.update σ.loc 17 (h2Q3SC q)) 29 0) 13 = _
        rw [hl3 13 (by omega) (by omega)]; simpa using a13) (by simp)
    (by simp [Function.update_apply])
    (fun l hl y hy z => by rcases hy with rfl | rfl | rfl | rfl <;> simpa [Function.update_apply] using hl)
    (by have h1 : (E.Ac.cands E.ρ E.p).length ≤ lim.space := by omega
        have h2 : ((E.Ac.cands E.ρ E.p).length : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h1) hsw
        simpa using h2)
    (fun ω hω σ' r' hS' hX h9 => by
      refine (h2q4_call_route hQ hF hS' 17 9 10 q ω hX h9).mono le_rfl ?_
      rintro σ'' r'' ⟨c1, c2', c3⟩
      refine ⟨by rw [c1]; simp [h2Q3SRteSet], c2', c3⟩)
  have hmul : (E.Ac.cands E.ρ E.p).length*((7 + c2*((E.U.n+1)*(E.U.L+2)))+28) ≤
      5^E.U.n*((8 + c2*((E.U.n+1)*(E.U.L+2)))+28) :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ hnC)
  refine IEnds.seq _ hloop ?_ (by simp [Expr.cost, h2q4RowT]; omega)
  rintro σ' r' ⟨g1, g2, g3, g4, g5⟩
  have g11 : σ'.loc 11 = ((h2q4Base E + covF.length : ℕ) : ℤ) := by
    rw [g3 11 (by omega) (by omega) (by omega) (by omega)]
    exact (hl3 11 (by omega) (by omega)).trans h11
  refine (h2q4Push_iends (lim := lim) (P := P) (d := d) hF g1 29 (by omega) (h2q4Base E + covF.length)
    g11 (by unfold h2q4Base; omega) hcap).mono (by simp [Expr.cost, h2q4RowT]; omega) ?_
  rintro σ'' r'' ⟨q1, q2, q3, q4⟩
  have hfr : ∀ y, y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 17 → y ≠ 28 → y ≠ 29 →
      σ''.loc y = σ.loc y := fun y h8 h9 h10 h11' h17 h28 h29 => by
    rw [q4 y h11', g3 y h8 h9 h10 h29]
    exact hl3 y h17 h29
  refine ⟨q1, ?_, q2, ?_, hfr⟩
  · rw [hfr 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h7
  · have := (q3.of_mem (σ0 := σ) (by rw [g4])).mono_r g5
    rw [g2] at this
    simpa using this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Ph6` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): a generic row loop of phase 5
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q4AppF_sing (G : ℕ → ℤ) (j : ℕ) :
    h2q4AppF (fun j => [G j]) j = (List.range j).map G := by
  induction j with
  | zero => simp [h2q4AppF_zero]
  | succ j ih => rw [h2q4AppF_succ, ih, List.range_succ]; simp

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The registers a row may change. -/
def h2q4Scratch (y : ℕ) : Prop := y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 17 ∨ y = 28 ∨ y = 29

theorem h2q4RowLoop {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (body : Stmt) (hr : ℕ) (hr7 : ¬ h2q4Scratch hr) (K : ℕ) (G : ℕ → ℤ) (covF0 : List ℤ)
    (Trow : ℕ) (hD : H2q4D E σ r covF0) (hK : σ.loc hr = K)
    (hcap : h2q4Base E + covF0.length + K ≤ E.s + h2Q3SWsCells E.U.n)
    (hKw : (K : ℤ) ≤ lim.word)
    (hrow : ∀ j (σ' : State) (r' : Set ℤ), j < K → H2q4SEnv E σ' r' →
      H2q4C3 E σ' r' (covF0 ++ (List.range j).map G) → σ'.loc 7 = j →
      σ'.loc 11 = ((h2q4Base E + (covF0.length + j) : ℕ) : ℤ) →
      h2q4Base E + (covF0.length + j) + 1 ≤ E.s + h2Q3SWsCells E.U.n →
      IEnds lim P d body σ' r' Trow fun σ'' r'' => H2q4SEnv E σ'' r'' ∧ σ''.loc 7 = j ∧
        σ''.loc 11 = ((h2q4Base E + (covF0.length + j + 1) : ℕ) : ℤ) ∧
        h2q4Wrote σ' σ'' r' r'' (h2q4Base E + (covF0.length + j)) [G j] ∧
        (∀ y, ¬ h2q4Scratch y → σ''.loc y = σ'.loc y)) :
    IEnds lim P d (Stmt.for 7 (v hr) body) σ r (K*(Trow+8)+6) fun σ' r' =>
      H2q4D E σ' r' (covF0 ++ (List.range K).map G) ∧
      (∀ y, ¬ h2q4Scratch y → σ'.loc y = σ.loc y) := by
  obtain ⟨hS, e11, hC⟩ := hD
  have hlen : ∀ j, (h2q4AppF (fun j => [G j]) j).length = j := by
    intro j; rw [h2q4AppF_sing]; simp
  have hloop := h2q4AppendLoop (lim := lim) (P := P) (d := d) (E := E) (i := 7) (hr := hr) (ar := 11)
    (body := body) hS K (fun j => [G j]) (h2q4Base E + covF0.length) (h2q4Base E + covF0.length + K)
    (by rw [hlen])
    (fun j σ' r' => H2q4C3 E σ' r' (covF0 ++ h2q4AppF (fun j => [G j]) j) ∧
      ∀ y, ¬ h2q4Scratch y → σ'.loc y = σ.loc y)
    Trow hKw (by omega) (by intro h; apply hr7; simp [h2q4Scratch, h]) (by omega) hF.htop hF.wi
    (fun j σ' r' v h => ⟨h.1.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ 7 by omega]) rfl subset_rfl,
      fun y hy => by
        show (Function.update σ'.loc 7 v) y = σ.loc y
        rw [show (Function.update σ'.loc 7 v) y = σ'.loc y by
          simp [Function.update_apply, show y ≠ 7 by intro h; apply hy; simp [h2q4Scratch, h]]]
        exact h.2 y hy⟩)
    ⟨by simpa [h2q4AppF_zero] using hC, fun y _ => rfl⟩ hK (by simpa using e11) ?_
  · refine hloop.mono (by omega) ?_
    rintro σ' r' ⟨f1, ⟨f2, f3⟩, f4, f5, f6⟩
    refine ⟨⟨f1, ?_, by rw [h2q4AppF_sing] at f2; exact f2⟩, f3⟩
    rw [hlen] at f5; rw [f5]; simp; ring
  · intro j σ' r' hj hS' hP hc h6 h11' hcap'
    obtain ⟨pC, pF⟩ := hP
    rw [hlen] at h11' hcap'
    have hc' : covF0 ++ h2q4AppF (fun j => [G j]) j = covF0 ++ (List.range j).map G := by
      rw [h2q4AppF_sing]
    rw [hc'] at pC
    have hbase : h2q4Base E + covF0.length + j = h2q4Base E + (covF0.length + j) := by omega
    refine (hrow j σ' r' hj hS' pC hc (by rw [h11', hbase]) (by omega)).mono le_rfl ?_
    rintro σ'' r'' ⟨q1, q2, q3, q4, q5⟩
    have hlc : ∀ y, 12 ≤ y → y ≤ 16 → σ''.loc y = σ'.loc y := fun y h1 h2 => q5 y (by
      intro h; simp [h2q4Scratch] at h; omega)
    have hw : h2q4Wrote σ' σ'' r' r'' (E.s + 14 + (E.Ac.cands E.ρ E.p).length +
        (h2Q3SRoutes E.Ac E.p).length + (covF0 ++ (List.range j).map G).length) [G j] := by
      have : E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
          (covF0 ++ (List.range j).map G).length = h2q4Base E + (covF0.length + j) := by
        simp [h2q4Base]
      rw [this]; exact q4
    refine ⟨q2, q1, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · have h1 := pC.extend hlc hw
      rw [h2q4AppF_succ, h2q4AppF_sing]
      simpa using h1
    · intro y hy
      rw [q5 y hy]; exact pF y hy
    · rw [q5 hr hr7]; exact h6
    · rw [q3, hlen]; simp; ring
    · simpa [hlen, hbase] using q4

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Ph7` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): the zero tails and the three count loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

/-- Record the pointer, append `K` zeros, record the next pointer. -/
theorem h2q4Tail_iends {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (pa pb hr : ℕ) (hpa : 17 ≤ pa) (hpb : 17 ≤ pb) (hpa7 : ¬ h2q4Scratch pa) (hpb7 : ¬ h2q4Scratch pb)
    (hr7 : ¬ h2q4Scratch hr) (hapb : pa ≠ pb) (hra : hr ≠ pa) (hrb : hr ≠ pb)
    (K : ℕ) (covF : List ℤ)
    (hD : H2q4D E σ r covF) (hK : σ.loc hr = K)
    (hcap : h2q4Base E + covF.length + K ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (.set pa (v 11) ;; h2q4Zero hr ;; .set pb (v 11)) σ r (K*(12+8)+6+30)
      fun σ' r' => H2q4D E σ' r' (covF ++ List.replicate K 0) ∧
        σ'.loc pa = ((h2q4Base E + covF.length : ℕ) : ℤ) ∧
        σ'.loc pb = ((h2q4Base E + (covF.length + K) : ℕ) : ℤ) ∧
        (∀ y, y ≠ 7 → y ≠ 11 → y ≠ pa → y ≠ pb → σ'.loc y = σ.loc y) := by
  obtain ⟨hS, e11, hC⟩ := hD
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  refine IEnds.setAtThen' ((h2q4Base E + covF.length : ℕ) : ℤ) (by simp [Expr.Safe])
    (by simp [Expr.val, e11]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  have hS1 : H2q4SEnv E ⟨Function.update σ.loc pa ((h2q4Base E + covF.length : ℕ) : ℤ), σ.mem⟩ r :=
    hS.upd hF pa _ (by omega) rfl rfl subset_rfl
  have hD1 : H2q4D E ⟨Function.update σ.loc pa ((h2q4Base E + covF.length : ℕ) : ℤ), σ.mem⟩ r covF :=
    ⟨hS1, by simp [Function.update_apply, e11, show (11:ℕ) ≠ pa by intro h; apply hpa7; simp [h2q4Scratch, ← h]],
      hC.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ pa by omega]) rfl subset_rfl⟩
  refine IEnds.seq _ (h2q4Zero_iends (lim := lim) (P := P) (d := d) hF hr (by intro h; apply hr7; simp [h2q4Scratch, h])
    (by intro h; apply hr7; simp [h2q4Scratch, h]) K covF hD1
    (by show (Function.update σ.loc pa _) hr = _; rw [Function.update_of_ne hra]; exact hK) hcap) ?_
    (by simp only [Expr.cost]; omega)
  rintro σ1 r1 ⟨⟨g1, g2, g3⟩, g4⟩
  refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  have hS2 : H2q4SEnv E ⟨Function.update σ1.loc pb (σ1.loc 11), σ1.mem⟩ r1 :=
    g1.upd hF pb _ (by omega) rfl rfl subset_rfl
  refine ⟨⟨hS2, by simpa [Function.update_apply, show (11:ℕ) ≠ pb by intro h; apply hpb7; simp [h2q4Scratch, ← h]] using g2,
    g3.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ pb by omega]) rfl subset_rfl⟩, ?_, ?_, ?_⟩
  · simp [Function.update_apply, g4 pa (by intro h; apply hpa7; simp [h2q4Scratch, h]) (by intro h; apply hpa7; simp [h2q4Scratch, h]), hapb]
  · simp [g2]
  · intro y h7 h11 hya hyb
    simp [Function.update_apply, hyb, g4 y h7 h11, hya]

/-- The count of the `j`-th cover set. -/
def h2q4G5a (E : H2q4SP) (j : ℕ) : ℤ :=
  (((E.Ac.cands E.ρ E.p).countP (h2Q3SCovSet E.Ac E.p
    ((h2Q3SCovPairs E.Ac E.ρ E.p).getD j (fun _ => none, fun _ => none))) : ℕ) : ℤ)

/-- The count of the `j`-th key cap. -/
def h2q4G5b (E : H2q4SP) (j : ℕ) : ℤ :=
  (((E.Ac.cands E.ρ E.p).countP (h2Q3SKeySet E.Ac E.ρ E.p
    ((allWords E.U.n).getD j fun _ => none)) : ℕ) : ℤ)

/-- The count of the `j`-th route cap. -/
def h2q4G5c (E : H2q4SP) (j : ℕ) : ℤ :=
  (((E.Ac.cands E.ρ E.p).countP (h2Q3SRteSet E.Ac E.ρ E.p
    ((h2Q3SRoutes E.Ac E.p).getD j fun _ => none)) : ℕ) : ℤ)

theorem h2q4Phase5a_iends {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P) {E : H2q4SP} {σ : State} {r : Set ℤ}
    (hF : H2q4SFix E lim d)
    (hD : H2q4D E σ r (h2q4PW E ++ List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length 0))
    (h19 : σ.loc 19 = (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ)) :
    IEnds lim P d (h2q4Phase5a A) σ r
      ((h2Q3SCovPairs E.Ac E.ρ E.p).length*(h2q4RowT c2 E.U.n E.U.L (5^E.U.n)+8)+6 +
        (5^E.U.n*(12+8)+6+30))
      fun σ' r' => H2q4D E σ' r' (h2q4PW E ++ List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length 0 ++
          (List.range (h2Q3SCovPairs E.Ac E.ρ E.p).length).map (h2q4G5a E) ++ List.replicate (5^E.U.n) 0) ∧
        σ'.loc 19 = (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) ∧
        σ'.loc 23 = ((h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) : ℕ) : ℤ) ∧
        σ'.loc 24 = ((h2q4Base E + ((h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) + 5^E.U.n) : ℕ) : ℤ) ∧
        (∀ y, y ≠ 7 → y ≠ 11 → y ≠ 23 → y ≠ 24 → ¬ h2q4Scratch y → σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hPL : h2q4PL E = 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length := rfl
  have hp5 : (0:ℤ) ≤ ((5:ℕ):ℤ)^E.U.n := by positivity
  have hp5' : (0:ℤ) ≤ (5:ℤ)^E.U.n := by positivity
  have hlpw := h2q4PW_len E
  have hD0 := hD
  obtain ⟨hS, e11, hC⟩ := hD0
  unfold h2q4Phase5a
  have hnP : (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : (h2Q3SCovPairs E.Ac E.ρ E.p).length ≤ lim.space)) hsw
  refine IEnds.seq _ (h2q4RowLoop (lim := lim) (P := P) (d := d) hF (h2q4Row5a A) 19
    (by simp [h2q4Scratch]) (h2Q3SCovPairs E.Ac E.ρ E.p).length (h2q4G5a E)
    (h2q4PW E ++ List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length 0)
    (h2q4RowT c2 E.U.n E.U.L (5^E.U.n)) hD h19
    (by simp [hlpw]; unfold h2q4Base; omega) hnP ?_) ?_ (by omega)
  · intro j σ' r' hj hS' hC' h7 h11 hcap
    refine (h2q4Row5a_iends hQ hF hS' j hj _ hC' ⟨List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length 0 ++
      (List.range j).map (h2q4G5a E), by simp⟩ h7 (by simpa [add_assoc] using h11) (by simpa [add_assoc] using hcap)).mono le_rfl ?_
    rintro σ'' r'' ⟨q1, q2, q3, q4, q5⟩
    refine ⟨q1, q2, by simpa [add_assoc] using q3, ?_, fun y hy => q5 y ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · have hjj := List.getD_eq_getElem (h2Q3SCovPairs E.Ac E.ρ E.p) (fun _ => none, fun _ => none) hj
      simpa [h2q4G5a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, add_assoc] using q4
    all_goals (intro h; apply hy; simp [h2q4Scratch, h])
  · rintro σ1 r1 ⟨⟨g1, g2, g3⟩, g4⟩
    have hlen4 : (h2q4PW E ++ List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length 0 ++
        (List.range (h2Q3SCovPairs E.Ac E.ρ E.p).length).map (h2q4G5a E)).length =
        (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) := by simp [hlpw]; omega
    refine (h2q4Tail_iends (lim := lim) (P := P) (d := d) hF 23 24 6 (by omega) (by omega)
      (by simp [h2q4Scratch]) (by simp [h2q4Scratch]) (by simp [h2q4Scratch]) (by omega) (by omega)
      (by omega) (5^E.U.n) _ ⟨g1, g2, g3⟩ (by rw [g1.l6]) (by rw [hlen4]; unfold h2q4Base; omega)).mono
      (by omega) ?_
    rintro σ2 r2 ⟨q1, q2, q3, q4⟩
    refine ⟨q1, ?_, ?_, ?_, ?_⟩
    · rw [q4 19 (by omega) (by omega) (by omega) (by omega)]
      exact (g4 19 (by simp [h2q4Scratch])).trans h19
    · rw [q2, hlen4]
    · rw [q3, hlen4]
    · intro y h7 h11 h23 h24 hy
      rw [q4 y h7 h11 h23 h24]
      exact g4 y hy

/-- The list after phase 5a. -/
def h2q4Y1 (E : H2q4SP) : List ℤ :=
  h2q4PW E ++ List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length 0 ++
    (List.range (h2Q3SCovPairs E.Ac E.ρ E.p).length).map (h2q4G5a E) ++ List.replicate (5^E.U.n) 0

theorem h2q4Y1_len (E : H2q4SP) :
    (h2q4Y1 E).length = (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) + 5^E.U.n := by
  unfold h2q4Y1; simp [h2q4PW_len]; omega

/-- The list after phase 5b. -/
def h2q4Y2 (E : H2q4SP) : List ℤ :=
  h2q4Y1 E ++ (List.range (5^E.U.n)).map (h2q4G5b E) ++ List.replicate (h2Q3SRoutes E.Ac E.p).length 0

theorem h2q4Y2_len (E : H2q4SP) :
    (h2q4Y2 E).length = (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) + 5^E.U.n + 5^E.U.n +
      (h2Q3SRoutes E.Ac E.p).length := by
  unfold h2q4Y2; simp [h2q4Y1_len]; omega

theorem h2q4Phase5b_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hD : H2q4D E σ r (h2q4Y1 E)) :
    IEnds lim P d (h2q4Phase5b A) σ r
      (5^E.U.n*(h2q4RowTb c1 c2 E.U.n E.U.L (5^E.U.n)+8)+6 +
        ((h2Q3SRoutes E.Ac E.p).length*(12+8)+6+30) + 10)
      fun σ' r' => H2q4D E σ' r' (h2q4Y2 E) ∧
        σ'.loc 25 = ((h2q4Base E + (h2q4Y1 E).length + 5^E.U.n : ℕ) : ℤ) ∧
        σ'.loc 26 = ((h2q4Base E + (h2q4Y2 E).length : ℕ) : ℤ) ∧
        (∀ y, y ≠ 7 → y ≠ 11 → y ≠ 25 → y ≠ 26 → ¬ h2q4Scratch y → σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hPL : h2q4PL E = 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length := rfl
  have hp5 : (0:ℤ) ≤ ((5:ℕ):ℤ)^E.U.n := by positivity
  have hp5' : (0:ℤ) ≤ (5:ℤ)^E.U.n := by positivity
  have hD0 := hD
  obtain ⟨hS, e11, hC⟩ := hD0
  have hy1 := h2q4Y1_len E
  have hnR := h2q4_routes_len E.Ac E.p
  unfold h2q4Phase5b
  have hNw : (((5^E.U.n : ℕ)) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : 5^E.U.n ≤ lim.space)) hsw
  refine IEnds.seq _ (h2q4RowLoop (lim := lim) (P := P) (d := d) hF (h2q4Row5b A) 6
    (by simp [h2q4Scratch]) (5^E.U.n) (h2q4G5b E)
    (h2q4Y1 E) (h2q4RowTb c1 c2 E.U.n E.U.L (5^E.U.n)) hD hS.l6
    (by rw [hy1]; unfold h2q4Base; omega) hNw ?_) ?_ (by omega)
  · intro j σ' r' hj hS' hC' h7 h11 hcap
    refine (h2q4Row5b_iends hR hQ hF hS' j hj _ hC' h7 (by simpa using h11) (by simpa using hcap)).mono le_rfl ?_
    rintro σ'' r'' ⟨q1, q2, q3, q4, q5⟩
    refine ⟨q1, q2, by simpa [add_assoc] using q3, ?_, fun y hy => q5 y ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simpa [h2q4G5b, add_assoc] using q4
    all_goals (intro h; apply hy; simp [h2q4Scratch, h])
  · rintro σ1 r1 ⟨⟨g1, g2, g3⟩, g4⟩
    have hlen4 : (h2q4Y1 E ++ (List.range (5^E.U.n)).map (h2q4G5b E)).length =
        (h2q4Y1 E).length + 5^E.U.n := by simp
    refine (h2q4Tail_iends (lim := lim) (P := P) (d := d) hF 25 26 16 (by omega) (by omega)
      (by simp [h2q4Scratch]) (by simp [h2q4Scratch]) (by simp [h2q4Scratch]) (by omega) (by omega)
      (by omega) (h2Q3SRoutes E.Ac E.p).length _ ⟨g1, g2, g3⟩ ?_ ?_).mono (by omega) ?_
    · rw [g4 16 (by simp [h2q4Scratch])]
      have := hC.2.2.2.2.1
      simpa using this
    · rw [hlen4, hy1]; unfold h2q4Base; omega
    · rintro σ2 r2 ⟨q1, q2, q3, q4⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : h2q4Y2 E = h2q4Y1 E ++ (List.range (5^E.U.n)).map (h2q4G5b E) ++
            List.replicate (h2Q3SRoutes E.Ac E.p).length 0 := rfl
        rw [this]; exact q1
      · rw [q2, hlen4]; ring_nf
      · rw [q3, hlen4]; simp [h2q4Y2_len, hy1]
      · intro y h7 h11 h25 h26 hy
        rw [q4 y h7 h11 h25 h26]
        exact g4 y hy

/-- The final list of the stored words after the pair words. -/
def h2q4Y3 (E : H2q4SP) : List ℤ :=
  h2q4Y2 E ++ (List.range (h2Q3SRoutes E.Ac E.p).length).map (h2q4G5c E)

theorem h2q4Y3_len (E : H2q4SP) :
    (h2q4Y3 E).length = (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) + 5^E.U.n + 5^E.U.n +
      (h2Q3SRoutes E.Ac E.p).length + (h2Q3SRoutes E.Ac E.p).length := by
  unfold h2q4Y3; simp [h2q4Y2_len]

theorem h2q4Phase5c_iends {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hD : H2q4D E σ r (h2q4Y2 E)) :
    IEnds lim P d (h2q4Phase5c A) σ r
      ((h2Q3SRoutes E.Ac E.p).length*(h2q4RowT c2 E.U.n E.U.L (5^E.U.n)+8)+6 + 10)
      fun σ' r' => H2q4D E σ' r' (h2q4Y3 E) ∧
        σ'.loc 27 = ((h2q4Base E + (h2q4Y3 E).length : ℕ) : ℤ) ∧
        (∀ y, y ≠ 7 → y ≠ 11 → y ≠ 27 → ¬ h2q4Scratch y → σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hPL : h2q4PL E = 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length := rfl
  have hp5 : (0:ℤ) ≤ ((5:ℕ):ℤ)^E.U.n := by positivity
  have hp5' : (0:ℤ) ≤ (5:ℤ)^E.U.n := by positivity
  have hD0 := hD
  obtain ⟨hS, e11, hC⟩ := hD0
  have hy2 := h2q4Y2_len E
  have hnR := h2q4_routes_len E.Ac E.p
  unfold h2q4Phase5c
  have hRw : (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : (h2Q3SRoutes E.Ac E.p).length ≤ lim.space)) hsw
  refine IEnds.seq _ (h2q4RowLoop (lim := lim) (P := P) (d := d) hF (h2q4Row5c A) 16
    (by simp [h2q4Scratch]) (h2Q3SRoutes E.Ac E.p).length (h2q4G5c E)
    (h2q4Y2 E) (h2q4RowT c2 E.U.n E.U.L (5^E.U.n)) hD hC.2.2.2.2.1
    (by rw [hy2]; unfold h2q4Base; omega) hRw ?_) ?_ (by omega)
  · intro j σ' r' hj hS' hC' h7 h11 hcap
    refine (h2q4Row5c_iends hQ hF hS' j hj _ hC' h7 (by simpa using h11) (by simpa using hcap)).mono le_rfl ?_
    rintro σ'' r'' ⟨q1, q2, q3, q4, q5⟩
    refine ⟨q1, q2, by simpa [add_assoc] using q3, ?_, fun y hy => q5 y ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simpa [h2q4G5c, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, add_assoc] using q4
    all_goals (intro h; apply hy; simp [h2q4Scratch, h])
  · rintro σ1 r1 ⟨⟨g1, g2, g3⟩, g4⟩
    refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
    have hS2 : H2q4SEnv E ⟨Function.update σ1.loc 27 (σ1.loc 11), σ1.mem⟩ r1 :=
      g1.upd hF 27 ((v 11 : Expr).val σ1) (by omega) (by simp [Expr.val]) rfl subset_rfl
    refine ⟨⟨hS2, by simpa [Function.update_apply, Expr.val, h2q4Y3, add_assoc] using g2,
      g3.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ 27 by omega]) rfl subset_rfl⟩, ?_, ?_⟩
    · simp [g2, h2q4Y3]
    · intro y h7 h11 h27 hy
      simp [Function.update_apply, h27, g4 y hy]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Ph8` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): the header
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q4Hdr_iends {E : H2q4SP} (hF : H2q4SFix E lim d) :
    ∀ (ys : List ℕ) (j : ℕ) (σ : State) (r : Set ℤ), H2q4SEnv E σ r → j + ys.length ≤ 14 →
      IEnds lim P d (h2q4Hdr ys j) σ r (ys.length*14+4) fun σ' r' =>
        H2q4SEnv E σ' r' ∧ σ'.loc = σ.loc ∧
          h2q4Wrote σ σ' r r' (E.s + j) (ys.map σ.loc) := by
  intro ys
  induction ys with
  | nil =>
    intro j σ r hS _
    exact IEnds.skip ⟨hS, rfl, by simpa using h2q4Wrote.refl σ r (E.s + j)⟩
  | cons y ys ih =>
    intro j σ r hS hj
    have h100 := hF.ulim.1.const_le
    have hsw := hF.ulim.1.space_le
    have hsp := hF.sp
    have hcells : 16 ≤ h2Q3SWsCells E.U.n := by unfold h2Q3SWsCells; omega
    have ha : ((v 3 +' k j : Expr).val σ) = ((E.s + j : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, hS.l3]
    have hn : ((E.s + j : ℕ) : ℤ).toNat = E.s + j := by simp
    unfold h2q4Hdr
    simp only [List.length_cons] at hj ⊢
    refine IEnds.storeThenP4 (by simp [Expr.Safe, Expr.val, hS.l3, Limits.Addr, abs_le]; omega)
      trivial ?_ ?_ (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
    · rw [ha]; simp [Limits.Addr]; omega
    · simp [OracleNativeExpressionReads]
    have hS1 : H2q4SEnv E ⟨σ.loc, Function.update σ.mem (E.s + j) (σ.loc y)⟩ (insert ((E.s + j : ℕ) : ℤ) r) := by
      refine hS.step hF.htop hF.wi (fun _ _ => rfl) (fun z hz => ?_) (Set.subset_insert _ _)
      simp only [Function.update_apply]
      rw [if_neg]; omega
    have hw1 : h2q4Wrote σ ⟨σ.loc, Function.update σ.mem (E.s + j) (σ.loc y)⟩ r
        (insert ((E.s + j : ℕ) : ℤ) r) (E.s + j) [σ.loc y] :=
      h2q4Wrote.single (σ := σ) rfl rfl
    simp only [ha, hn]
    refine (ih (j+1) _ _ hS1 (by omega)).mono (by simp [Expr.cost]; omega) ?_
    rintro σ' r' ⟨q1, q2, q3⟩
    refine ⟨q1, q2, ?_⟩
    have := hw1.append (σ'' := σ') (m := ys.map σ.loc) (by simpa [q2, add_assoc] using q3)
    simpa using this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Ph9` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): phases 4 and 5 together
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

theorem IEnds.withSub {σ : State} {r : Set ℤ} {T : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (h : IEnds lim P d s σ r T Q) : IEnds lim P d s σ r T fun σ' r' => Q σ' r' ∧ r ⊆ r' := by
  obtain ⟨σ', c, r', he, hc, hq⟩ := h
  exact ⟨σ', c, r', he, hc, hq, he.keeps⟩

set_option maxHeartbeats 2000000 in
/-- Phase 3c. -/
theorem h2q4Phase3c_iends {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hP3 : H2q4P3 E σ r) :
    IEnds lim P d h2q4Phase3c σ r
      ((h2Q3SRoutes E.Ac E.p).length*(30+8)+6+10)
      fun σ' r' => H2q4D E σ' r' (h2q4PW E) ∧
        σ'.loc 19 = (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) ∧
        σ'.loc 20 = ((h2q4Base E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) := by
  obtain ⟨hS, e11, e19, hC⟩ := hP3
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hPL : h2q4PL E = 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length := rfl
  have hp5 : (0:ℤ) ≤ ((5:ℕ):ℤ)^E.U.n := by positivity
  have hp5' : (0:ℤ) ≤ (5:ℤ)^E.U.n := by positivity
  have hnR := h2q4_routes_len E.Ac E.p
  have hnC := h2q4_cands_len E.Ac E.ρ E.p
  have hlpw : (h2q4PW E) = (h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2]) ++
      (List.range (h2Q3SRoutes E.Ac E.p).length).map
        (fun j => h2Q3SC ((h2Q3SRoutes E.Ac E.p).getD j fun _ => none)) := by
    unfold h2q4PW
    congr 1
    conv_lhs => rw [← h2q4_range_getD (h2Q3SRoutes E.Ac E.p) (fun _ => none)]
    rw [List.map_map]
    rfl
  have hD : H2q4D E σ r ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2])) :=
    ⟨hS, by rw [e11, h2q4_len_pairWords]; rfl, hC⟩
  have hlen0 : ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2])).length =
      2*(h2Q3SCovPairs E.Ac E.ρ E.p).length := h2q4_len_pairWords _
  have hRw : (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : (h2Q3SRoutes E.Ac E.p).length ≤ lim.space)) hsw
  unfold h2q4Phase3c
  have hpl : ((h2q4Base E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) = σ.loc 11 := by
    rw [e11]; rfl
  refine IEnds.setAtThen' (σ.loc 11) (by simp [Expr.Safe]) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  have hS0 : H2q4SEnv E ⟨Function.update σ.loc 20 (σ.loc 11), σ.mem⟩ r :=
    hS.upd hF 20 _ (by omega) rfl rfl subset_rfl
  have hD : H2q4D E ⟨Function.update σ.loc 20 (σ.loc 11), σ.mem⟩ r
      ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2])) :=
    ⟨hS0, by simpa [Function.update_apply] using hD.2.1,
      hC.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ 20 by omega]) rfl subset_rfl⟩
  refine (h2q4RowLoop (lim := lim) (P := P) (d := d) hF
    (.set 17 (M (v 14 +' v 7)) ;; .store (v 11) (v 17) ;; .set 11 (v 11 +' k 1)) 16
    (by simp [h2q4Scratch]) (h2Q3SRoutes E.Ac E.p).length
    (fun j => h2Q3SC ((h2Q3SRoutes E.Ac E.p).getD j fun _ => none))
    ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2])) 30 hD
    (by simpa using hC.2.2.2.2.1) (by rw [hlen0]; unfold h2q4Base; omega) hRw ?_).mono (by simp [Expr.cost] <;> omega) ?_
  · intro j σ' r' hj hS' hC' h7 h11 hcap
    have hC'' := hC'
    obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := hC''
    have hrd := h2q4_rd aR j (by simpa using hj)
    have hq : σ'.mem (E.s + 14 + (E.Ac.cands E.ρ E.p).length + j) =
        h2Q3SC ((h2Q3SRoutes E.Ac E.p).getD j fun _ => none) := by
      rw [hrd.1]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have hn1 : (((E.s + 14 + (E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) + (j : ℤ)).toNat =
        E.s + 14 + (E.Ac.cands E.ρ E.p).length + j := by omega
    refine IEnds.setAtThen' (h2Q3SC ((h2Q3SRoutes E.Ac E.p).getD j fun _ => none)) ?_ ?_ ?_
      (by simp [Expr.cost] <;> omega) ?_
    · simp [Expr.Safe, Expr.val, Op.eval, a14, h7, Limits.Addr, abs_le]
      have hw : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
    · simp only [Expr.val, Op.eval, a14, h7, hn1]; exact hq
    · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, a14, h7, hn1]
      refine ⟨⟨trivial, trivial⟩, ?_⟩
      simpa using hrd.2
    have hS1 : H2q4SEnv E ⟨Function.update σ'.loc 17 (h2Q3SC ((h2Q3SRoutes E.Ac E.p).getD j fun _ => none)), σ'.mem⟩ r' :=
      hS'.upd hF 17 _ (by omega) rfl rfl subset_rfl
    refine (h2q4Push_iends (lim := lim) (P := P) (d := d) hF hS1 17 (by omega)
      (h2q4Base E + (((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2])).length + j))
      (by simpa [Function.update_apply] using h11) (by unfold h2q4Base; omega) hcap).mono
      (by simp [Expr.cost] <;> omega) ?_
    rintro σ'' r'' ⟨q1, q2, q3, q4⟩
    refine ⟨q1, ?_, q2, ?_, ?_⟩
    · rw [q4 7 (by omega)]; simpa [Function.update_apply] using h7
    · have := q3.of_mem (σ0 := σ') rfl
      simpa [Function.update_apply] using this
    · intro y hy
      rw [q4 y (by intro h; apply hy; simp [h2q4Scratch, h])]
      simp [Function.update_apply, show y ≠ 17 by intro h; apply hy; simp [h2q4Scratch, h]]
  · rintro σ' r' ⟨f1, f2⟩
    rw [← hlpw] at f1
    refine ⟨f1, ?_, ?_⟩
    · rw [f2 19 (by simp [h2q4Scratch])]; simpa [Function.update_apply] using e19
    · rw [f2 20 (by simp [h2q4Scratch])]; simpa [Function.update_apply] using hpl.symm

/-- The registers after phases 4 and 5. -/
def H2q4P5 (E : H2q4SP) (σ : State) (r : Set ℤ) : Prop :=
  H2q4D E σ r (h2q4Y3 E) ∧
    σ.loc 19 = (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) ∧
    σ.loc 20 = ((h2q4Base E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) ∧
    σ.loc 21 = ((h2q4Base E + h2q4PL E : ℕ) : ℤ) ∧
    σ.loc 22 = ((h2q4Base E + (h2q4PL E + (h2Q3SCovPairs E.Ac E.ρ E.p).length) : ℕ) : ℤ) ∧
    σ.loc 23 = ((h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) : ℕ) : ℤ) ∧
    σ.loc 24 = ((h2q4Base E + ((h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) + 5^E.U.n) : ℕ) : ℤ) ∧
    σ.loc 25 = ((h2q4Base E + (h2q4Y1 E).length + 5^E.U.n : ℕ) : ℤ) ∧
    σ.loc 26 = ((h2q4Base E + (h2q4Y2 E).length : ℕ) : ℤ) ∧
    σ.loc 27 = ((h2q4Base E + (h2q4Y3 E).length : ℕ) : ℤ)

/-- The time of phases 4 and 5. -/
def h2q4T45 (c1 c2 n L nP nR : ℕ) : ℕ :=
  (nP*(12+8)+6+30) +
  (nP*(h2q4RowT c2 n L (5^n)+8)+6 + (5^n*(12+8)+6+30)) +
  (5^n*(h2q4RowTb c1 c2 n L (5^n)+8)+6 + (nR*(12+8)+6+30) + 10) +
  (nR*(h2q4RowT c2 n L (5^n)+8)+6 + 10)

theorem h2q4Phase45_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hD : H2q4D E σ r (h2q4PW E))
    (h19 : σ.loc 19 = (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ))
    (h20 : σ.loc 20 = ((h2q4Base E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ)) :
    IEnds lim P d (h2q4Phase4 ;; h2q4Phase5 A) σ r
      (h2q4T45 c1 c2 E.U.n E.U.L (h2Q3SCovPairs E.Ac E.ρ E.p).length (h2Q3SRoutes E.Ac E.p).length)
      (H2q4P5 E) := by
  unfold h2q4Phase5 h2q4T45
  refine IEnds.seq _ (h2q4Phase4_iends hF hD h19) ?_ (by omega)
  rintro σ1 r1 ⟨g1, g2, g3, g4, g5⟩
  refine IEnds.seq _ (h2q4Phase5a_iends hQ hF g1 g2) ?_ (by omega)
  rintro σ2 r2 ⟨h1, h2, h3, h4, h5⟩
  have hl : ∀ y, y ≠ 7 → y ≠ 11 → y ≠ 23 → y ≠ 24 → ¬ h2q4Scratch y → σ2.loc y = σ1.loc y := h5
  refine IEnds.seq _ (h2q4Phase5b_iends hR hQ hF h1) ?_ (by omega)
  rintro σ3 r3 ⟨k1, k2, k3, k4⟩
  refine (h2q4Phase5c_iends hQ hF k1).mono (by omega) ?_
  rintro σ4 r4 ⟨m1, m2, m3⟩
  have nS : ∀ y, y = 19 ∨ y = 20 ∨ y = 21 ∨ y = 22 ∨ y = 23 ∨ y = 24 ∨ y = 25 ∨ y = 26 → ¬ h2q4Scratch y := by
    intro y hy; rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h2q4Scratch]
  have f3 : ∀ y, y ≠ 7 → y ≠ 11 → y ≠ 25 → y ≠ 26 → ¬ h2q4Scratch y → σ3.loc y = σ2.loc y := k4
  have f4 : ∀ y, y ≠ 7 → y ≠ 11 → y ≠ 27 → ¬ h2q4Scratch y → σ4.loc y = σ3.loc y := m3
  have e : ∀ y, (y = 19 ∨ y = 21 ∨ y = 22 ∨ y = 23 ∨ y = 24) → σ4.loc y = σ1.loc y ∨ True := fun _ _ => Or.inr trivial
  refine ⟨m1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, m2⟩
  · rw [f4 19 (by omega) (by omega) (by omega) (nS 19 (by simp)), f3 19 (by omega) (by omega) (by omega) (by omega) (nS 19 (by simp)), h2]
  · rw [f4 20 (by omega) (by omega) (by omega) (nS 20 (by simp)), f3 20 (by omega) (by omega) (by omega) (by omega) (nS 20 (by simp)),
      hl 20 (by omega) (by omega) (by omega) (by omega) (nS 20 (by simp)), g5, h20]
  · rw [f4 21 (by omega) (by omega) (by omega) (nS 21 (by simp)), f3 21 (by omega) (by omega) (by omega) (by omega) (nS 21 (by simp)),
      hl 21 (by omega) (by omega) (by omega) (by omega) (nS 21 (by simp))]; exact g3
  · rw [f4 22 (by omega) (by omega) (by omega) (nS 22 (by simp)), f3 22 (by omega) (by omega) (by omega) (by omega) (nS 22 (by simp)),
      hl 22 (by omega) (by omega) (by omega) (by omega) (nS 22 (by simp))]; exact g4
  · rw [f4 23 (by omega) (by omega) (by omega) (nS 23 (by simp)), f3 23 (by omega) (by omega) (by omega) (by omega) (nS 23 (by simp))]; exact h3
  · rw [f4 24 (by omega) (by omega) (by omega) (nS 24 (by simp)), f3 24 (by omega) (by omega) (by omega) (by omega) (nS 24 (by simp))]; exact h4
  · rw [f4 25 (by omega) (by omega) (by omega) (nS 25 (by simp))]; exact k2
  · rw [f4 26 (by omega) (by omega) (by omega) (nS 26 (by simp))]; exact k3

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Ph10` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): the regions of the workspace
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q4Filled.split {σ : State} {r : Set ℤ} {a : ℕ} {F G : List ℤ}
    (h : h2q4Filled σ r a (F ++ G)) : h2q4Filled σ r a F ∧ h2q4Filled σ r (a + F.length) G := by
  obtain ⟨s1, p1⟩ := h
  refine ⟨⟨fun i hi => ?_, fun i h1 h2 => p1 i h1 (by simp at *; omega)⟩,
    ⟨fun i hi => ?_, fun i h1 h2 => ?_⟩⟩
  · have := s1 i (by simp at *; omega)
    rw [this, List.getElem_append_left]
  · have := s1 (F.length + i) (by simp at *; omega)
    rw [← add_assoc] at this
    rw [this]; simp
  · have := p1 (F.length + i) (by omega) (by simp at *; omega)
    rw [← add_assoc] at this
    exact_mod_cast this

theorem h2q4Filled.addr {σ : State} {r : Set ℤ} {a a' : ℕ} {F : List ℤ} (e : a = a')
    (h : h2q4Filled σ r a F) : h2q4Filled σ r a' F := e ▸ h

/-- The regions of the final list, with their addresses. -/
theorem h2q4_regions {E : H2q4SP} {σ : State} {r : Set ℤ} (h : h2q4Filled σ r (h2q4Base E) (h2q4Y3 E)) :
    h2q4Filled σ r (h2q4Base E) ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap
      (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2])) ∧
    h2q4Filled σ r (h2q4Base E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length)
      ((h2Q3SRoutes E.Ac E.p).map h2Q3SC) ∧
    h2q4Filled σ r (h2q4Base E + h2q4PL E)
      (List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length 0) ∧
    h2q4Filled σ r (h2q4Base E + (h2q4PL E + (h2Q3SCovPairs E.Ac E.ρ E.p).length))
      ((List.range (h2Q3SCovPairs E.Ac E.ρ E.p).length).map (h2q4G5a E)) ∧
    h2q4Filled σ r (h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length))
      (List.replicate (5^E.U.n) 0) ∧
    h2q4Filled σ r (h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + 5^E.U.n))
      ((List.range (5^E.U.n)).map (h2q4G5b E)) ∧
    h2q4Filled σ r (h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + 5^E.U.n + 5^E.U.n))
      (List.replicate (h2Q3SRoutes E.Ac E.p).length 0) ∧
    h2q4Filled σ r (h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + 5^E.U.n + 5^E.U.n +
      (h2Q3SRoutes E.Ac E.p).length)) ((List.range (h2Q3SRoutes E.Ac E.p).length).map (h2q4G5c E)) := by
  have hPL : h2q4PL E = 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length := rfl
  unfold h2q4Y3 h2q4Y2 h2q4Y1 at h
  obtain ⟨h1, h2⟩ := h.split
  obtain ⟨h3, h4⟩ := h1.split
  obtain ⟨h5, h6⟩ := h3.split
  obtain ⟨h7, h8⟩ := h5.split
  obtain ⟨h9, h10⟩ := h7.split
  obtain ⟨h11, h12⟩ := h9.split
  unfold h2q4PW at h11
  obtain ⟨h13, h14⟩ := h11.split
  simp only [List.length_append, List.length_replicate, List.length_map, List.length_range,
    h2q4_len_pairWords, h2q4PW_len] at *
  exact ⟨h13, h14, h12, h2q4Filled.addr (by omega) h10, h2q4Filled.addr (by omega) h8,
    h2q4Filled.addr (by omega) h6, h2q4Filled.addr (by omega) h4, h2q4Filled.addr (by omega) h2⟩

theorem h2q4_map_range {α β : Type} (l : List α) (d : α) (F : α → β) :
    (List.range l.length).map (fun j => F (l.getD j d)) = l.map F := by
  conv_rhs => rw [← h2q4_range_getD l d]
  rw [List.map_map]; rfl

theorem h2q4_lists (E : H2q4SP) :
    ((List.range (h2Q3SCovPairs E.Ac E.ρ E.p).length).map (h2q4G5a E) =
      (h2Q3SCovPairs E.Ac E.ρ E.p).map fun qb =>
        (((E.Ac.cands E.ρ E.p).countP (h2Q3SCovSet E.Ac E.p qb) : ℕ) : ℤ)) ∧
    ((List.range (5^E.U.n)).map (h2q4G5b E) =
      (allWords E.U.n).map fun k =>
        (((E.Ac.cands E.ρ E.p).countP (h2Q3SKeySet E.Ac E.ρ E.p k) : ℕ) : ℤ)) ∧
    ((List.range (h2Q3SRoutes E.Ac E.p).length).map (h2q4G5c E) =
      (h2Q3SRoutes E.Ac E.p).map fun q =>
        (((E.Ac.cands E.ρ E.p).countP (h2Q3SRteSet E.Ac E.ρ E.p q) : ℕ) : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact h2q4_map_range (h2Q3SCovPairs E.Ac E.ρ E.p) (fun _ => none, fun _ => none)
      (fun qb => (((E.Ac.cands E.ρ E.p).countP (h2Q3SCovSet E.Ac E.p qb) : ℕ) : ℤ))
  · have := h2q4_map_range (allWords E.U.n) (fun _ => none)
      (fun k => (((E.Ac.cands E.ρ E.p).countP (h2Q3SKeySet E.Ac E.ρ E.p k) : ℕ) : ℤ))
    rw [length_allWords] at this
    exact this
  · exact h2q4_map_range (h2Q3SRoutes E.Ac E.p) (fun _ => none)
      (fun q => (((E.Ac.cands E.ρ E.p).countP (h2Q3SRteSet E.Ac E.ρ E.p q) : ℕ) : ℤ))

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option hygiene false in
local macro "p4Omega" : tactic =>
  `(tactic| first
    | (clear * - hbase hPL hy1 hy2 hy3 hy1' hy2' hy3' hnn hcu hsp hbd hsw h100; omega)
    | omega)

set_option maxHeartbeats 0 in
theorem h2q4Final_iends {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hP5 : H2q4P5 E σ r) :
    IEnds lim P d h2q4Header σ r 300 fun σ' r' =>
      SameOutside E.μ0 σ'.mem E.s (h2Q3SWsCells E.U.n) ∧
        H2Q3SWsAt E.Ac E.ρ E.p [] (E.Ac.cands E.ρ E.p) [] σ'.mem r' E.s := by
  obtain ⟨hD, e19, e20, e21, e22, e23, e24, e25, e26, e27⟩ := hP5
  obtain ⟨hS, e11, hC⟩ := hD
  obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := hC
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hPL : h2q4PL E = 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length := rfl
  have hy1 := h2q4Y1_len E
  have hy2 := h2q4Y2_len E
  have hy3 := h2q4Y3_len E
  have hbase : h2q4Base E = E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length := rfl
  unfold h2q4Header
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; p4Omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  have hS1 : H2q4SEnv E ⟨Function.update σ.loc 18 0, σ.mem⟩ r :=
    hS.upd hF 18 _ (by p4Omega) rfl rfl subset_rfl
  refine (h2q4Hdr_iends (lim := lim) (P := P) (d := d) hF
    [12, 13, 15, 19, 20, 16, 21, 22, 23, 24, 25, 26, 27, 18] 0 _ r hS1 (by simp)).mono
    (by simp) ?_
  rintro σ' r' ⟨q1, q2, q3⟩
  have hrr : r ⊆ r' := q3.2.2.1
  have hmem : ∀ z, E.s + 14 ≤ z → σ'.mem z = σ.mem z := fun z hz =>
    q3.2.1 z (Or.inr (by simp; p4Omega))
  have hfr : ∀ (a : ℕ) (F : List ℤ), E.s + 14 ≤ a → h2q4Filled σ r a F → h2q4Filled σ' r' a F :=
    fun a F ha h => h.frame (fun z h1 _ => hmem z (by p4Omega)) hrr
  have hbd : E.s + 14 ≤ h2q4Base E := by rw [hbase]; p4Omega
  obtain ⟨R1, R2, R3, R4, R5, R6, R7, R8⟩ := h2q4_regions (hfr _ _ hbd aV)
  have aC' := hfr _ _ le_rfl aC
  obtain ⟨hL1, hL2, hL3⟩ := h2q4_lists E
  have hl : ([12, 13, 15, 19, 20, 16, 21, 22, 23, 24, 25, 26, 27, 18] : List ℕ).map
      (⟨Function.update σ.loc 18 0, σ.mem⟩ : State).loc =
      [((E.s + 14 : ℕ) : ℤ), (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ),
        ((h2q4Base E : ℕ) : ℤ),
        (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ),
        ((h2q4Base E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ),
        (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ),
        ((h2q4Base E + h2q4PL E : ℕ) : ℤ),
        ((h2q4Base E + (h2q4PL E + (h2Q3SCovPairs E.Ac E.ρ E.p).length) : ℕ) : ℤ),
        ((h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) : ℕ) : ℤ),
        ((h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + 5^E.U.n) : ℕ) : ℤ),
        ((h2q4Base E + (h2q4Y1 E).length + 5^E.U.n : ℕ) : ℤ),
        ((h2q4Base E + (h2q4Y2 E).length : ℕ) : ℤ),
        ((h2q4Base E + (h2q4Y3 E).length : ℕ) : ℤ), 0] := by
    simp [Function.update_apply, a12, a13, a15, a16, e19, e20, e21, e22, e23, e24, e25, e26, e27]
    unfold h2q4Base; p4Omega
  have hseg := q3.1
  rw [hl] at hseg
  have hdn : oracleLightDenseSpan r' E.s 14 := by simpa using q3.2.2.2
  have hcnt : ∀ (F : List ℤ) (a : ℕ), h2q4Filled σ' r' a F → oracleLightDenseSpan r' a F.length := fun F a h => h.2
  have hy3' := h2q4Y3_len E
  have hy1' := h2q4Y1_len E
  have hy2' := h2q4Y2_len E
  refine ⟨fun b hb => ?_, ?_⟩
  · rw [q3.2.1 b (by simp only [List.length_map, List.length_cons, List.length_nil, Nat.add_zero]; unfold Outside at hb; omega)]
    exact hS.out b hb
  refine ⟨E.s + 14, h2q4Base E, h2q4Base E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length,
    h2q4Base E + h2q4PL E, h2q4Base E + (h2q4PL E + (h2Q3SCovPairs E.Ac E.ρ E.p).length),
    h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length),
    h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + 5^E.U.n),
    h2q4Base E + (h2q4Y1 E).length + 5^E.U.n, h2q4Base E + (h2q4Y2 E).length,
    h2q4Base E + (h2q4Y3 E).length, ?_⟩
  have hsum : (List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length (0:ℤ)) =
      (h2Q3SCovPairs E.Ac E.ρ E.p).map fun qb =>
        if ([] : List (Word E.U.n)).any (h2Q3SCovSet E.Ac E.p qb) then (1:ℤ) else 0 := by simp
  have hnn : List.length (allWords E.U.n) = 5^E.U.n := length_allWords E.U.n
  have hkx : List.replicate (5^E.U.n) (0:ℤ) = (allWords E.U.n).map fun k =>
      ((([] : List (Word E.U.n)).countP (h2Q3SKeySet E.Ac E.ρ E.p k) : ℕ) : ℤ) := by
    rw [← hnn]; simp
  have hrx : List.replicate (h2Q3SRoutes E.Ac E.p).length (0:ℤ) = (h2Q3SRoutes E.Ac E.p).map fun q =>
      ((([] : List (Word E.U.n)).countP (h2Q3SRteSet E.Ac E.ρ E.p q) : ℕ) : ℤ) := by simp
  rw [hsum] at R3
  rw [hkx] at R5
  rw [hrx] at R7
  rw [hL1] at R4
  rw [hL2] at R6
  rw [hL3] at R8
  replace R7 := R7.addr (a' := h2q4Base E + (h2q4Y1 E).length + 5^E.U.n) (by p4Omega)
  replace R8 := R8.addr (a' := h2q4Base E + (h2q4Y2 E).length) (by p4Omega)
  have hregI : ∀ (a : ℕ) (F : List ℤ) (n : ℕ), h2q4Filled σ' r' a F → F.length = n → E.s + 14 ≤ a →
      a + n ≤ E.s + h2Q3SWsCells E.U.n →
      H2Q3SIn r' (E.s+14) (E.s + h2Q3SWsCells E.U.n) a n :=
    fun a F n h hn h1 h2 => ⟨h1, h2, hn ▸ h.2⟩
  have hnC := h2q4_cands_len E.Ac E.ρ E.p
  have hacc : Seg σ'.mem (h2q4Base E + (h2q4Y3 E).length) (([] : List (Word E.U.n)).map h2Q3SC) := by
    intro i hi; simp at hi
  refine ⟨by simpa using hseg, ⟨le_rfl, by p4Omega, hdn⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 10
  · refine ⟨aC'.1, hregI _ _ _ aC' (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) (by p4Omega) (by p4Omega),
      R1.1, hregI _ _ _ R1 (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) hbd (by p4Omega),
      R2.1, hregI _ _ _ R2 (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) (by p4Omega) (by p4Omega),
      R3.1, hregI _ _ _ R3 (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) (by p4Omega) (by p4Omega),
      R4.1, hregI _ _ _ R4 (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) (by p4Omega) (by p4Omega),
      R5.1, hregI _ _ _ R5 (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) (by p4Omega) (by p4Omega),
      R6.1, hregI _ _ _ R6 (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) (by p4Omega) (by p4Omega),
      R7.1, hregI _ _ _ R7 (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) (by p4Omega) (by p4Omega),
      R8.1, hregI _ _ _ R8 (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) (by p4Omega) (by p4Omega),
      hacc, ⟨le_trans hbd (Nat.le_add_right _ _), by simp; p4Omega, by simp [oracleLightDenseSpan]; intro i h1 h2; p4Omega⟩, by p4Omega⟩
  all_goals p4Omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP4Body` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

/-- The time of the whole body. -/
def h2q4Ttot (c1 c2 n L nP nR : ℕ) : ℕ :=
  (12*n+100) +
  ((5^n*(((4 + c1*(n+1)) + (6 + c2*((n+1)*(L+2))) + 12)+8)+6+40) +
  ((5^n*(((4 + c1*(n+1)) + 30)+8)+6+40) +
  ((5^n*((10 + (5^n*((((4 + c1*(n+1)) + (6 + c2*((n+1)*(L+2))) + 30))+8)+6))+8)+6+40) +
  ((nR*(30+8)+6+10) + (h2q4T45 c1 c2 n L nP nR + 300)))))

set_option maxHeartbeats 4000000 in
theorem h2q4Body_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (h0 : σ.loc 0 = E.u) (h1 : σ.loc 1 = E.wi) (h2 : σ.loc 2 = E.p.val) (h3 : σ.loc 3 = E.s)
    (hctx : H2Q3SCtxAt E.U E.Ac E.ρ σ.mem r E.u E.top) (hwit : H2Q3SWiAt E.U E.Ac σ.mem r E.wi)
    (hout : ∀ z, (z < E.s ∨ E.s + h2Q3SWsCells E.U.n ≤ z) → σ.mem z = E.μ0 z) :
    IEnds lim P d (h2q4Body A) σ r
      (h2q4Ttot c1 c2 E.U.n E.U.L (h2Q3SCovPairs E.Ac E.ρ E.p).length (h2Q3SRoutes E.Ac E.p).length)
      fun σ' r' => (SameOutside E.μ0 σ'.mem E.s (h2Q3SWsCells E.U.n) ∧
        H2Q3SWsAt E.Ac E.ρ E.p [] (E.Ac.cands E.ρ E.p) [] σ'.mem r' E.s) ∧ r ⊆ r' := by
  refine IEnds.withSub ?_
  unfold h2q4Body h2q4Ttot
  refine IEnds.seq _ (h2q4Setup_iends hF h0 h1 h2 h3 hctx hwit hout) ?_ (by omega)
  intro σ1 r1 hS1
  refine IEnds.seq _ (h2q4Phase1_iends hR hQ hF hS1) ?_ (by omega)
  intro σ2 r2 hP1
  refine IEnds.seq _ (h2q4Phase2_iends hR hF hP1) ?_ (by omega)
  intro σ3 r3 hP2
  refine IEnds.seq _ (h2q4Phase3_iends hR hQ hF hP2) ?_ (by omega)
  intro σ4 r4 hP3
  refine IEnds.seq _ (h2q4Phase3c_iends hF hP3) ?_ (by omega)
  rintro σ5 r5 ⟨hD, e19, e20⟩
  refine IEnds.seq _ (h2q4Phase45_iends hR hQ hF hD e19 e20) ?_ (by omega)
  intro σ6 r6 hP5
  exact (h2q4Final_iends hF hP5).mono (by omega) (fun _ _ h => h)


theorem h2q4Ttot_le (c1 c2 n L nP nR : ℕ) (hP : nP ≤ 16+16*25^n) (hR : nR ≤ 16+16*25^n) :
    h2q4Ttot c1 c2 n L nP nR ≤ 1000000*(c1+c2+1)*((n+1)*(L+2)*125^n) := by
  have h5 : 1 ≤ 5^n := Nat.one_le_pow _ _ (by norm_num)
  have h25 : 25^n = (5^n)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h125 : 125^n = (5^n)^3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  obtain ⟨a, ha⟩ : ∃ a, 5^n = a+1 := ⟨5^n - 1, by omega⟩
  rw [h25, ha] at hP hR
  rw [h125, ha]
  have hP' : nP ≤ 32*(a+1)^2 := by nlinarith [Nat.one_le_pow 2 (a+1) (by omega)]
  have hR' : nR ≤ 32*(a+1)^2 := by nlinarith [Nat.one_le_pow 2 (a+1) (by omega)]
  have hmono : h2q4Ttot c1 c2 n L nP nR ≤ h2q4Ttot c1 c2 n L (32*(a+1)^2) (32*(a+1)^2) := by
    unfold h2q4Ttot h2q4T45
    gcongr
  refine hmono.trans ?_
  simp only [h2q4Ttot, h2q4T45, h2q4RowT, h2q4RowTb]
  rw [ha]
  zify
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem h2q4Ttot_le' (c1 c2 : ℕ) (E : H2q4SP) :
    h2q4Ttot c1 c2 E.U.n E.U.L (h2Q3SCovPairs E.Ac E.ρ E.p).length (h2Q3SRoutes E.Ac E.p).length ≤
      1000000*(c1+c2+1)*((E.U.n+1)*(E.U.L+2)*125^E.U.n) := by
  have hcu := h2q4_cells_u (E := E)
  have hc : h2Q3SWsCells E.U.n = 16+16*25^E.U.n := rfl
  have h5 : 0 < 5^E.U.n := by positivity
  exact h2q4Ttot_le c1 c2 E.U.n E.U.L _ _ (by omega) (by omega)

/-- (P4) The `sets` procedure. -/
def h2q4SetsPart (c1 c2 : ℕ) :
    H2Q3SPart 1 (fun A _ => A.sets) (fun A P => H2Q3SRankSpec c1 A P ∧ H2Q3SPredSpec c2 A P)
      (H2Q3SSetsSpec (1000000*(c1+c2+1))) where
  lib := fun A => [h2q4Body A]
  len := 1
  hlen := fun _ => rfl
  ent := fun _ => 0
  spec := by
    intro A P base hown hinst ⟨hR, hQ⟩ lim d U Ac ρ μ r u top wi s p hlim hctx hbnd hwit htop hwi hsp
    have hA : A.sets = base := by simpa using hown 0
    have hP : P[A.sets]? = some (h2q4Body A) := by
      rw [hA]
      have := hinst 0 (by simp)
      simpa using this
    refine ⟨_, hP, ?_⟩
    let E : H2q4SP := ⟨U, Ac, ρ, μ, u, top, wi, s, p⟩
    have hF : H2q4SFix E lim d := ⟨hlim, hbnd, htop, hwi, hsp⟩
    refine (h2q4Body_iends (P := P) (d := d) (σ := ⟨frame [(u : ℤ), (wi : ℤ), (p.val : ℤ), (s : ℤ)], μ⟩)
      (r := r) hR hQ (E := E) hF (by simp [frame, E]) (by simp [frame, E]) (by simp [frame, E])
      (by simp [frame, E]) hctx hwit (fun _ _ => rfl)).mono (h2q4Ttot_le' c1 c2 E) ?_
    rintro σ' r' ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h3, h2⟩

theorem h2Q3S_p4_sets_done : type_of% @h2Q3S_p4_sets :=
  fun c1 c2 => ⟨1000000*(c1+c2+1), ⟨h2q4SetsPart c1 c2⟩⟩

end

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3S_p4_sets_done

end

/-! ### merged from `FrontierH2_Q3_SamplesP6Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P6 (`complete`): the pure layer

The accumulator form of `Greedy.complete` over the cover pairs: the accepted array `T` is the
reversed set, so a new owner is appended.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

theorem h2q3s6_letter_le (l : Ltr) : h2QLetter l ≤ 4 := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3s6_code_lt : ∀ {n : ℕ} (w : Word n), h2Q3WordCode w < 5^n
  | 0, w => by simp [h2Q3WordCode]
  | n+1, w => by
    have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [hw, h2Q3S_code_cons]
    have h1 := h2q3s6_letter_le (w 0)
    have h2 := h2q3s6_code_lt (Fin.tail w)
    rw [pow_succ]
    omega

/-- One completion step on the accumulator (new owners are appended). -/
def h2q3s6Step {α : Type} (xs : List α) (cv : α → Bool) (T : List α) : List α :=
  if T.any cv then T else
    match xs.find? cv with
    | some x => T ++ [x]
    | none => T

/-- The same step on the set (new owners are prepended). -/
def h2q3s6StepS {α : Type} (xs : List α) (S : List α) (c : α → Bool) : List α :=
  if S.any c then S else
    match xs.find? c with
    | some x => x :: S
    | none => S

theorem h2q3s6_step_rev {α : Type} (xs : List α) (cv : α → Bool) (S : List α) :
    h2q3s6Step xs cv S.reverse = (h2q3s6StepS xs S cv).reverse := by
  unfold h2q3s6Step h2q3s6StepS
  have : S.reverse.any cv = S.any cv := by
    simp [List.any_eq_true]
  rw [this]
  split_ifs
  · rfl
  · cases xs.find? cv <;> simp

theorem h2q3s6_foldl_rev {α β : Type} (xs : List α) (cv : β → α → Bool) (ps : List β)
    (S : List α) :
    ps.foldl (fun T qb => h2q3s6Step xs (cv qb) T) S.reverse =
      (ps.foldl (fun S qb => h2q3s6StepS xs S (cv qb)) S).reverse := by
  induction ps generalizing S with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [h2q3s6_step_rev, ← ih]

/-- `Greedy.complete` over the cover pairs, in accumulator form. -/
theorem h2q3s6_complete_eq {α β : Type} (xs : List α) (cv : β → α → Bool) (ps : List β)
    (S : List α) :
    (Greedy.complete (ps.map cv) xs S).reverse =
      ps.foldl (fun T qb => h2q3s6Step xs (cv qb) T) S.reverse := by
  rw [h2q3s6_foldl_rev, Greedy.complete, List.foldl_map]
  rfl

theorem h2q3s6_step_len {α : Type} (xs : List α) (cv : α → Bool) (T : List α) :
    (h2q3s6Step xs cv T).length ≤ T.length+1 := by
  unfold h2q3s6Step
  split_ifs
  · omega
  · cases xs.find? cv <;> simp

theorem h2q3s6_fold_len_pairs {α β : Type} (xs : List α) (cv : β → α → Bool) (ps : List β)
    (T : List α) :
    (ps.foldl (fun T qb => h2q3s6Step xs (cv qb) T) T).length ≤ T.length+ps.length := by
  induction ps generalizing T with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (h2q3s6Step xs (cv a) T)
    have := h2q3s6_step_len xs (cv a) T
    omega

/-- The accumulator is the start plus distinct candidates. -/
theorem h2q3s6_fold_nodup {α β : Type} (xs : List α) (cv : β → α → Bool) (ps : List β)
    (S : List α) :
    ∃ A : List α, ps.foldl (fun T qb => h2q3s6Step xs (cv qb) T) S = S ++ A ∧ A.Nodup ∧
      ∀ a ∈ A, a ∈ xs := by
  have key : ∀ (ps : List β) (A : List α), A.Nodup → (∀ a ∈ A, a ∈ xs) →
      ∃ A' : List α, ps.foldl (fun T qb => h2q3s6Step xs (cv qb) T) (S ++ A) = S ++ A' ∧
        A'.Nodup ∧ ∀ a ∈ A', a ∈ xs := by
    intro ps
    induction ps with
    | nil => intro A h1 h2; exact ⟨A, rfl, h1, h2⟩
    | cons b l ih =>
      intro A h1 h2
      simp only [List.foldl_cons]
      by_cases hany : (S ++ A).any (cv b) = true
      · have : h2q3s6Step xs (cv b) (S ++ A) = S ++ A := by unfold h2q3s6Step; simp [hany]
        rw [this]; exact ih A h1 h2
      · have hany' : (S ++ A).any (cv b) = false := by simpa using hany
        unfold h2q3s6Step
        rw [if_neg (by simp [hany'])]
        cases hf : xs.find? (cv b) with
        | none => simp only []; exact ih A h1 h2
        | some x =>
          simp only []
          have hxm : x ∈ xs := List.mem_of_find?_eq_some hf
          have hxc : cv b x = true := List.find?_some hf
          have hxn : x ∉ S ++ A := by
            intro hx
            have : (S ++ A).any (cv b) = true := by
              simp only [List.any_eq_true]; exact ⟨x, hx, hxc⟩
            simp [this] at hany'
          have := ih (A ++ [x]) (by
            rw [List.nodup_append]
            refine ⟨h1, by simp, ?_⟩
            intro a ha y hy
            simp at hy; subst hy
            intro h; exact hxn (List.mem_append_right _ (h ▸ ha)))
            (by intro a ha; simp at ha; rcases ha with ha | ha
                · exact h2 a ha
                · exact ha ▸ hxm)
          have e : (S ++ A) ++ [x] = S ++ (A ++ [x]) := List.append_assoc _ _ _
          rw [e]
          exact this
  simpa using key ps [] (by simp) (by simp)

theorem h2q3s6_fold_len_xs {α β : Type} (xs : List α) (cv : β → α → Bool) (ps : List β)
    (S : List α) :
    (ps.foldl (fun T qb => h2q3s6Step xs (cv qb) T) S).length ≤ S.length+xs.length := by
  obtain ⟨A, hA, hn, hs⟩ := h2q3s6_fold_nodup xs cv ps S
  rw [hA, List.length_append]
  have := (hn.subperm hs).length_le
  omega

theorem h2q3s6_covPairs_len {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    (h2Q3SCovPairs A ρ p).length ≤ 25^U.n := by
  unfold h2Q3SCovPairs
  rw [List.length_flatMap]
  have h1 : ∀ q : Word U.n, (((allWords U.n).filterMap fun b =>
      if U.Inc ρ q b ∧ A.prefixIdx q = some p then some (q, b) else none)).length ≤ 5^U.n :=
    fun q => (List.length_filterMap_le _ _).trans (length_allWords _).le
  calc ((allWords U.n).map fun q => ((allWords U.n).filterMap fun b =>
      if U.Inc ρ q b ∧ A.prefixIdx q = some p then some (q, b) else none).length).sum
      ≤ ((allWords U.n).map fun _ => 5^U.n).sum := by
        apply List.sum_le_sum; intro q _; exact h1 q
    _ = 25^U.n := by
        simp only [List.map_const', List.sum_replicate, length_allWords, smul_eq_mul]
        rw [← mul_pow]; norm_num

theorem h2q3s6_cands_len {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    (A.cands ρ p).length ≤ 5^U.n :=
  (List.length_filter_le _ _).trans (length_allWords _).le

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP6Code` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P6 (`complete`): the program

Frame `[u, wi, p, s, candP, ncand, covP, npairs, accP, alen, i, q, b, hit, t, w, e, found]`.
For every cover pair `(q,b)`: `hit` := some accepted word is eligible; if not, the first eligible
candidate is appended.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3s6Call (el : ℕ) (wexp : Expr) : Stmt :=
  .call el [v 0, v 1, v 2, v 11, v 12, wexp] 16

/-- The hit scan round. -/
def h2q3s6Scan (el : ℕ) : Stmt :=
  h2q3s6Call el (M (v 8 +' v 14)) ;; .ite (v 16 =' k 1) (.set 13 (k 1)) .skip

/-- The search round. -/
def h2q3s6Find (el : ℕ) : Stmt :=
  .ite (v 17 =' k 0)
    (.set 15 (M (v 4 +' v 14)) ;; h2q3s6Call el (v 15) ;;
      .ite (v 16 =' k 1)
        (.set 17 (k 1) ;; .store (v 8 +' v 9) (v 15) ;; .set 9 (v 9 +' k 1)) .skip)
    .skip

/-- One cover pair. -/
def h2q3s6Pair (el : ℕ) : Stmt :=
  .set 11 (M (v 6 +' (k 2 *' v 10))) ;; .set 12 (M ((v 6 +' (k 2 *' v 10)) +' k 1)) ;;
  .set 13 (k 0) ;;
  Stmt.for 14 (v 9) (h2q3s6Scan el) ;;
  .ite (v 13 =' k 0) (.set 17 (k 0) ;; Stmt.for 14 (v 5) (h2q3s6Find el)) .skip

def h2q3s6Body (el : ℕ) : Stmt :=
  .set 4 (M (v 3)) ;; .set 5 (M (v 3 +' k 1)) ;; .set 6 (M (v 3 +' k 2)) ;;
  .set 7 (M (v 3 +' k 3)) ;; .set 8 (M (v 3 +' k 12)) ;; .set 9 (M (v 3 +' k 13)) ;;
  Stmt.for 10 (v 7) (h2q3s6Pair el) ;;
  .store (v 3 +' k 13) (v 9)

end

end Frontier
end APSPResearch


end

/-! ### merged from `FrontierH2_Q3_SamplesP6Scan` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P6 (`complete`): the hit scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem s6ScanRound {el Tc u wi p qa ba ωa : ℕ} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    {accP t : ℕ} (hS : Std lim) (hd : d < lim.depth)
    (l0 : frame l 0 = u) (l1 : frame l 1 = wi) (l2 : frame l 2 = p) (l8 : frame l 8 = accP)
    (l11 : frame l 11 = qa) (l12 : frame l 12 = ba) (l14 : frame l 14 = t)
    (hsp : accP + t < lim.space) (hmem : μ (accP+t) = ωa) (hlive : ((accP+t : ℕ) : ℤ) ∈ r)
    {ev : Bool}
    (hcall : IMeets lim P el (d+1) [(u : ℤ),(wi : ℤ),(p : ℤ),(qa : ℤ),(ba : ℤ),(ωa : ℤ)] μ r Tc
      (fun ret μ' r' => ret = (if ev then 1 else 0) ∧ μ' = μ ∧ r ⊆ r')) :
    IEnds lim P d (h2q3s6Scan el) ⟨frame l, μ⟩ r (Tc+30) fun σ' r' =>
      ∃ l', σ' = ⟨frame l', μ⟩ ∧ (∀ x, x ≠ 13 → x ≠ 16 → frame l' x = frame l x) ∧
        frame l' 13 = (if ev then 1 else frame l 13) ∧ r ⊆ r' := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  unfold h2q3s6Scan h2q3s6Call
  have ha : (v 8 +' v 14).Gives lim ⟨frame l, μ⟩ ((accP+t : ℕ) : ℤ) := by
    refine ⟨?_, ?_⟩
    · have e8 : l.getD 8 0 = accP := l8
      have e14 : l.getD 14 0 = t := l14
      simp only [Expr.Safe, Expr.val, Op.eval, frame, e8, e14]
      refine ⟨trivial, trivial, ?_⟩
      rw [← Nat.cast_add, abs_of_nonneg (by positivity)]; omega
    · have e8 : l.getD 8 0 = accP := l8
      have e14 : l.getD 14 0 = t := l14
      simp only [Expr.val, Op.eval, frame, e8, e14]; push_cast; ring
  have hg : (M (v 8 +' v 14)).Gives lim ⟨frame l, μ⟩ (ωa : ℤ) :=
    lp_load_gives ha hsp (by simpa using hmem)
  have e0 : l.getD 0 0 = u := l0
  have e1 : l.getD 1 0 = wi := l1
  have e2 : l.getD 2 0 = p := l2
  have e11 : l.getD 11 0 = qa := l11
  have e12 : l.getD 12 0 = ba := l12
  refine IEnds.callToThen (l := l) hcall ⟨?_, ?_⟩ ?_ hd ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · exact hg.1
  · have hgv := hg.2
    simp only [List.map_cons, List.map_nil, show Expr.val ⟨frame l, μ⟩ (v 0) = (u : ℤ) from l0,
      show Expr.val ⟨frame l, μ⟩ (v 1) = (wi : ℤ) from l1,
      show Expr.val ⟨frame l, μ⟩ (v 2) = (p : ℤ) from l2,
      show Expr.val ⟨frame l, μ⟩ (v 11) = (qa : ℤ) from l11,
      show Expr.val ⟨frame l, μ⟩ (v 12) = (ba : ℤ) from l12, hgv]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact reads_reg rfl
    · exact reads_reg rfl
    · exact reads_reg rfl
    · exact reads_reg rfl
    · exact reads_reg rfl
    · exact lp_load_reads (reads_reg rfl) ha.2 hlive
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega
  · rintro ret μ' r' ⟨hret, rfl, hr⟩
    have hr16 : frame (setLocal l 16 ret) 16 = ret := by simp [frame_setLocal_get, frame]
    refine IEnds.ite (c := v 16 =' k 1) ⟨trivial, by simp [Expr.Safe]; omega⟩
      ⟨reads_reg rfl, reads_reg rfl⟩ (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost]; omega)
    · have : ev = true := by
        simp only [Cond.Holds, Expr.val, hr16, frame] at hc
        cases ev <;> simp_all
      subst this
      refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
      refine ⟨setLocal (setLocal l 16 ret) 13 1, ?_, ?_, ?_, hr⟩
      · simp only [Expr.val, update_frame_setLocal]; norm_num
      · intro x hx hx'
        simp [frame_setLocal_get, frame, hx, hx']
      · simp [frame_setLocal_get, frame]
    · have : ev = false := by
        simp only [Cond.Holds, Expr.val, hr16, frame] at hc
        cases ev <;> simp_all
      subst this
      refine IEnds.skip ⟨setLocal l 16 ret, rfl, ?_, ?_, hr⟩
      · intro x hx hx'
        simp [frame_setLocal_get, frame, hx, hx']
      · simp [frame_setLocal_get, frame]

theorem s6_frame_set (l : List ℤ) (x y : ℕ) (z : ℤ) :
    frame (setLocal l x z) y = if y = x then z else frame l y := by
  have := frame_setLocal_get l x y z
  simpa [frame, List.getD_eq_getElem?_getD] using this

theorem s6_any_take_succ {α : Type} (T : List α) (f : α → Bool) (j : ℕ) (hj : j < T.length) :
    (T.take (j+1)).any f = ((T.take j).any f || f T[j]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp only [Option.toList_some, List.any_append, List.any_cons, List.any_nil, Bool.or_false]

theorem s6ScanLoop {n el Tc u wi p accP : ℕ} {l0 : List ℤ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hS : Std lim) (hd : d < lim.depth) (T : List (Word n)) (qw bw : Word n)
    (cv : Word n → Word n → Word n → Bool)
    (l0_0 : frame l0 0 = u) (l0_1 : frame l0 1 = wi) (l0_2 : frame l0 2 = p)
    (l0_8 : frame l0 8 = accP) (l0_9 : frame l0 9 = T.length)
    (l0_11 : frame l0 11 = h2Q3SC qw) (l0_12 : frame l0 12 = h2Q3SC bw) (l0_13 : frame l0 13 = 0)
    (hsp : accP + T.length ≤ lim.space)
    (hmem : ∀ t (ht : t < T.length), μ (accP+t) = h2Q3SC T[t])
    (hlive : ∀ t < T.length, ((accP+t : ℕ) : ℤ) ∈ r0)
    (hcall : ∀ r', r0 ⊆ r' → ∀ ω : Word n,
      IMeets lim P el (d+1) [(u : ℤ),(wi : ℤ),(p : ℤ),h2Q3SC qw,h2Q3SC bw,h2Q3SC ω] μ r' Tc
        (fun ret μ' r'' => ret = (if cv qw bw ω then 1 else 0) ∧ μ' = μ ∧ r' ⊆ r'')) :
    IEnds lim P d (Stmt.for 14 (v 9) (h2q3s6Scan el)) ⟨frame l0, μ⟩ r0
      (T.length*(Tc+40)+10) fun σ' r' =>
      ∃ l', σ' = ⟨frame l', μ⟩ ∧ (∀ x, x ≠ 13 → x ≠ 14 → x ≠ 16 → frame l' x = frame l0 x) ∧
        frame l' 13 = (if T.any (cv qw bw) then 1 else 0) ∧ r0 ⊆ r' := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hTw : ((T.length : ℕ) : ℤ) ≤ lim.word := by
    have : T.length ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsw
  refine IEnds.forFrame (fun j l μ' r' => (∀ x, x ≠ 13 → x ≠ 14 → x ≠ 16 → frame l x = frame l0 x) ∧
      μ' = μ ∧ r0 ⊆ r' ∧ frame l 13 = (if (T.take j).any (cv qw bw) then 1 else 0))
    T.length (Tc+30) ⟨?_, rfl, subset_rfl, ?_⟩ ?_ ?_ ?_ hTw (by simp [Expr.cost]; nlinarith)
  · intro x hx hx' hx''
    simp [frame_setLocal_get, frame, hx, hx', hx'']
  · simpa [frame_setLocal_get, frame] using l0_13
  · rintro j l μ' r' hj hlj ⟨gf, rfl, gr, g13⟩
    have f0 := gf 0 (by omega) (by omega) (by omega)
    have f1 := gf 1 (by omega) (by omega) (by omega)
    have f2 := gf 2 (by omega) (by omega) (by omega)
    have f8 := gf 8 (by omega) (by omega) (by omega)
    have f11 := gf 11 (by omega) (by omega) (by omega)
    have f12 := gf 12 (by omega) (by omega) (by omega)
    have key := s6ScanRound (lim := lim) (P := P) (d := d) (el := el) (Tc := Tc) (u := u) (wi := wi)
      (p := p) (qa := h2Q3WordCode qw) (ba := h2Q3WordCode bw) (ωa := h2Q3WordCode T[j])
      (l := l) (μ := μ') (r := r') (accP := accP) (t := j) hS hd (by rw [f0, l0_0])
      (by rw [f1, l0_1]) (by rw [f2, l0_2]) (by rw [f8, l0_8]) (by rw [f11, l0_11])
      (by rw [f12, l0_12]) hlj (by omega) (hmem j hj) (gr (hlive j hj))
      (ev := cv qw bw T[j]) (hcall r' gr T[j])
    refine key.mono (by omega) ?_
    rintro σ' r'' ⟨l', rfl, hf, h13, hr⟩
    have hl14 : frame l' 14 = j := by rw [hf 14 (by omega) (by omega)]; exact hlj
    refine ⟨l', μ', rfl, hl14, ?_, rfl, gr.trans hr, ?_⟩
    · intro x hx hx' hx''
      rw [s6_frame_set]
      simp only [hx', if_false]
      rw [hf x hx hx'', gf x hx hx' hx'']
    · rw [s6_frame_set]
      simp only [show (13 : ℕ) ≠ 14 by omega, if_false]
      rw [h13, s6_any_take_succ T _ j hj, g13]
      cases (List.take j T).any (cv qw bw) <;> cases cv qw bw T[j] <;> simp
  · rintro l μ' r' ⟨gf, rfl, gr, g13⟩
    refine ⟨l, rfl, gf, ?_, gr⟩
    rw [g13, List.take_length]
  · rintro j l μ' r' hj ⟨gf, rfl, gr, g13⟩
    refine ⟨trivial, ?_, reads_reg rfl⟩
    simp only [Expr.val]
    have := gf 9 (by omega) (by omega) (by omega)
    show frame l 9 = _
    rw [this, l0_9]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP6Find` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P6 (`complete`): the candidate search
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem s6FindStore {accP alen wc : ℕ} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim)
    (l8 : frame l 8 = accP) (l9 : frame l 9 = alen) (l15 : frame l 15 = wc)
    (hsp : accP + alen < lim.space) :
    IEnds lim P d (.set 17 (k 1) ;; .store (v 8 +' v 9) (v 15) ;; .set 9 (v 9 +' k 1))
      ⟨frame l, μ⟩ r 40 fun σ' r' =>
      ∃ l', σ' = ⟨frame l', Function.update μ (accP+alen) (wc : ℤ)⟩ ∧
        (∀ x, x ≠ 9 → x ≠ 17 → frame l' x = frame l x) ∧ frame l' 17 = 1 ∧
        frame l' 9 = ((alen+1 : ℕ) : ℤ) ∧ r' = insert ((accP+alen : ℕ) : ℤ) r := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have e8 : l.getD 8 0 = accP := l8
  have e9 : l.getD 9 0 = alen := l9
  have e15 : l.getD 15 0 = wc := l15
  refine IEnds.setToThen (l := l) 1 ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  have ha : (v 8 +' v 9).Gives lim ⟨frame (setLocal l 17 1), μ⟩ ((accP+alen : ℕ) : ℤ) := by
    refine ⟨?_, ?_⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, s6_frame_set, if_neg (show (8:ℕ) ≠ 17 by omega),
        if_neg (show (9:ℕ) ≠ 17 by omega), l8, l9]
      refine ⟨trivial, trivial, ?_⟩
      rw [← Nat.cast_add, abs_of_nonneg (by positivity)]
      have : accP + alen ≤ lim.space := by omega
      exact le_trans (by exact_mod_cast this) hsw
    · simp only [Expr.val, Op.eval, s6_frame_set, if_neg (show (8:ℕ) ≠ 17 by omega),
        if_neg (show (9:ℕ) ≠ 17 by omega), l8, l9]
      push_cast; ring
  have hv : (v 15).Gives lim ⟨frame (setLocal l 17 1), μ⟩ (wc : ℤ) :=
    ⟨trivial, by
      show frame (setLocal l 17 1) 15 = _
      rw [s6_frame_set, if_neg (by omega), l15]⟩
  refine IEnds.storeToThen (l := setLocal l 17 1) (accP+alen) (wc : ℤ) ⟨ha, hv, hsp⟩
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]) ?_
  refine IEnds.setTo (l := setLocal l 17 1) ((alen+1 : ℕ) : ℤ) ⟨?_, ?_⟩ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, s6_frame_set, if_neg (show (9:ℕ) ≠ 17 by omega), l9]
    refine ⟨trivial, by simp; omega, ?_⟩
    rw [show (alen:ℤ) + ((1:ℕ):ℤ) = ((alen+1:ℕ):ℤ) by push_cast; ring, abs_of_nonneg (by positivity)]
    have : alen + 1 ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsw
  · simp only [Expr.val, Op.eval, s6_frame_set, if_neg (show (9:ℕ) ≠ 17 by omega), l9]
    push_cast; ring
  refine ⟨setLocal (setLocal l 17 1) 9 ((alen+1 : ℕ) : ℤ), rfl, ?_, ?_, ?_, rfl⟩
  · intro x hx hx'
    show frame (setLocal (setLocal l 17 1) 9 _) x = frame l x
    rw [s6_frame_set, s6_frame_set]; simp [hx, hx']
  · show frame (setLocal (setLocal l 17 1) 9 _) 17 = 1
    rw [s6_frame_set, s6_frame_set]; simp
  · show frame (setLocal (setLocal l 17 1) 9 _) 9 = _
    rw [s6_frame_set]; simp

theorem s6FindRound {el Tc u wi p accP candP j alen ωa : ℕ} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hS : Std lim) (hd : d < lim.depth)
    (l0 : frame l 0 = u) (l1 : frame l 1 = wi) (l2 : frame l 2 = p) (l4 : frame l 4 = candP)
    (l8 : frame l 8 = accP) (l9 : frame l 9 = alen)
    {qa ba : ℕ} (l11 : frame l 11 = qa) (l12 : frame l 12 = ba) (l14 : frame l 14 = j)
    {fnd ev : Bool} (l17 : frame l 17 = if fnd then 1 else 0)
    (hcand : μ (candP+j) = ωa) (hlc : ((candP+j : ℕ) : ℤ) ∈ r) (hspc : candP + j < lim.space)
    (hsp : fnd = false → accP + alen < lim.space)
    (hcall : IMeets lim P el (d+1) [(u : ℤ),(wi : ℤ),(p : ℤ),(qa : ℤ),(ba : ℤ),(ωa : ℤ)] μ r Tc
      (fun ret μ' r' => ret = (if ev then 1 else 0) ∧ μ' = μ ∧ r ⊆ r')) :
    IEnds lim P d (h2q3s6Find el) ⟨frame l, μ⟩ r (Tc+120) fun σ' r' =>
      ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧
        (∀ x, x ≠ 9 → x ≠ 15 → x ≠ 16 → x ≠ 17 → frame l' x = frame l x) ∧
        frame l' 17 = (if (fnd || ev) then 1 else 0) ∧
        frame l' 9 = ((alen + (if (!fnd && ev) then 1 else 0) : ℕ) : ℤ) ∧
        μ' = (if (!fnd && ev) then Function.update μ (accP+alen) (ωa : ℤ) else μ) ∧
        r ⊆ r' ∧ ((!fnd && ev) = true → ((accP+alen : ℕ) : ℤ) ∈ r') := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  unfold h2q3s6Find
  refine IEnds.ite (c := v 17 =' k 0) ⟨trivial, by simp [Expr.Safe]; omega⟩
    ⟨reads_reg rfl, reads_reg rfl⟩ (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
  · have hf : fnd = false := by
      have : frame l 17 = 0 := by simpa [Cond.Holds, Expr.val, frame] using hc
      rw [l17] at this
      cases fnd <;> simp_all
    subst hf
    have ha : (v 4 +' v 14).Gives lim ⟨frame l, μ⟩ ((candP+j : ℕ) : ℤ) := by
      refine ⟨?_, ?_⟩
      · have e4 : l.getD 4 0 = candP := l4
        have e14 : l.getD 14 0 = j := l14
        simp only [Expr.Safe, Expr.val, Op.eval, frame, e4, e14]
        refine ⟨trivial, trivial, ?_⟩
        rw [← Nat.cast_add, abs_of_nonneg (by positivity)]
        have : candP + j ≤ lim.space := by omega
        exact le_trans (by exact_mod_cast this) hsw
      · have e4 : l.getD 4 0 = candP := l4
        have e14 : l.getD 14 0 = j := l14
        simp only [Expr.val, Op.eval, frame, e4, e14]; push_cast; ring
    have hg : (M (v 4 +' v 14)).Gives lim ⟨frame l, μ⟩ (ωa : ℤ) :=
      lp_load_gives ha hspc (by simpa using hcand)
    refine IEnds.setToThen (l := l) (ωa : ℤ) hg (lp_load_reads (reads_reg rfl) ha.2 hlc)
      (by simp [Expr.cost]) ?_
    have g : ∀ x, x ≠ 15 → frame (setLocal l 15 (ωa : ℤ)) x = frame l x := fun x hx => by
      rw [s6_frame_set]; simp [hx]
    have g15 : frame (setLocal l 15 (ωa : ℤ)) 15 = ωa := by rw [s6_frame_set]; simp
    have e0 : (setLocal l 15 (ωa : ℤ)).getD 0 0 = u := by have := g 0 (by omega); rw [l0] at this; exact this
    have e1 : (setLocal l 15 (ωa : ℤ)).getD 1 0 = wi := by have := g 1 (by omega); rw [l1] at this; exact this
    have e2 : (setLocal l 15 (ωa : ℤ)).getD 2 0 = p := by have := g 2 (by omega); rw [l2] at this; exact this
    have e11 : (setLocal l 15 (ωa : ℤ)).getD 11 0 = qa := by have := g 11 (by omega); rw [l11] at this; exact this
    have e12 : (setLocal l 15 (ωa : ℤ)).getD 12 0 = ba := by have := g 12 (by omega); rw [l12] at this; exact this
    have e15 : (setLocal l 15 (ωa : ℤ)).getD 15 0 = ωa := g15
    refine IEnds.callToThen (l := setLocal l 15 (ωa : ℤ)) hcall ⟨?_, ?_⟩ ?_ hd ?_ ?_
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp only [List.map_cons, List.map_nil, Expr.val, frame, e0, e1, e2, e11, e12, e15]
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]; omega
    · rintro ret μ' r' ⟨hret, rfl, hr⟩
      have g2 : ∀ x, x ≠ 15 → x ≠ 16 → frame (setLocal (setLocal l 15 (ωa : ℤ)) 16 ret) x =
          frame l x := fun x hx hx' => by
        rw [s6_frame_set, if_neg hx', g x hx]
      have g16 : frame (setLocal (setLocal l 15 (ωa : ℤ)) 16 ret) 16 = ret := by
        rw [s6_frame_set]; simp
      have g15' : frame (setLocal (setLocal l 15 (ωa : ℤ)) 16 ret) 15 = ωa := by
        rw [s6_frame_set, if_neg (by omega), g15]
      refine IEnds.ite (c := v 16 =' k 1) ⟨trivial, by simp [Expr.Safe]; omega⟩
        ⟨reads_reg rfl, reads_reg rfl⟩ (fun hc2 => ?_) (fun hc2 => ?_)
        (by simp [Cond.cost, Expr.cost] <;> omega)
      · have hev : ev = true := by
          have : ret = 1 := by
            have h1 := hc2
            simp only [Cond.Holds, Expr.val] at h1
            have g16' := g16
            simp only [frame] at g16'
            simp only [frame] at h1
            rw [g16'] at h1
            simpa using h1
          rw [hret] at this
          cases ev <;> simp_all
        subst hev
        refine (s6FindStore (l := setLocal (setLocal l 15 (ωa : ℤ)) 16 ret) (μ := μ') (r := r')
          (accP := accP) (alen := alen) (wc := ωa) hS (by rw [g2 8 (by omega) (by omega), l8])
          (by rw [g2 9 (by omega) (by omega), l9]) g15' (hsp rfl)).mono (by simp [Cond.cost, Expr.cost] <;> omega) ?_
        rintro σ' r'' ⟨l', rfl, hf, h17, h9, rfl⟩
        refine ⟨l', _, rfl, ?_, by simpa using h17, by simpa using h9, by simp, hr.trans ?_, ?_⟩
        · intro x hx hx' hx'' hx4
          rw [hf x hx hx4, g2 x hx' hx'']
        · exact Set.subset_insert _ _
        · intro _; exact Set.mem_insert _ _
      · have hev : ev = false := by
          have : ret ≠ 1 := by
            intro h1
            apply hc2
            simp only [Cond.Holds, Expr.val]
            have g16' := g16
            simp only [frame] at g16' ⊢
            rw [g16', h1]; simp
          rw [hret] at this
          cases ev <;> simp_all
        subst hev
        refine IEnds.skip ⟨setLocal (setLocal l 15 (ωa : ℤ)) 16 ret, μ', rfl, ?_, ?_, ?_, by simp, hr, by simp⟩
        · intro x hx hx' hx'' hx4
          exact g2 x hx' hx''
        · rw [s6_frame_set, if_neg (by omega), s6_frame_set, if_neg (by omega), l17]; simp
        · rw [s6_frame_set, if_neg (by omega), s6_frame_set, if_neg (by omega), l9]; simp
  · have hf : fnd = true := by
      have : frame l 17 ≠ 0 := by simpa [Cond.Holds, Expr.val, frame] using hc
      rw [l17] at this
      cases fnd <;> simp_all
    subst hf
    refine IEnds.skip ⟨l, μ, rfl, fun _ _ _ _ _ => rfl, by simpa using l17, by simpa using l9, by simp,
      subset_rfl, by simp⟩

/-- The memory after a found candidate was stored. -/
def s6Upd {n : ℕ} (μ : ℕ → ℤ) (pos : ℕ) : Option (Word n) → (ℕ → ℤ)
  | none => μ
  | some x => Function.update μ pos (h2Q3SC x)

theorem s6_find_succ {α : Type} (xs : List α) (f : α → Bool) (j : ℕ) (hj : j < xs.length) :
    (xs.take (j+1)).find? f = match (xs.take j).find? f with
      | some y => some y
      | none => if f xs[j] then some xs[j] else none := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.find?_append]
  cases h : (xs.take j).find? f <;> simp

theorem s6FindLoop {el Tc u wi p accP candP : ℕ} {l0 : List ℤ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    {n : ℕ} (hS : Std lim) (hd : d < lim.depth) (T xs : List (Word n)) (qw bw : Word n)
    (cv : Word n → Word n → Word n → Bool)
    (l0_0 : frame l0 0 = u) (l0_1 : frame l0 1 = wi) (l0_2 : frame l0 2 = p)
    (l0_4 : frame l0 4 = candP) (l0_5 : frame l0 5 = xs.length)
    (l0_8 : frame l0 8 = accP) (l0_9 : frame l0 9 = T.length)
    (l0_11 : frame l0 11 = h2Q3SC qw) (l0_12 : frame l0 12 = h2Q3SC bw) (l0_17 : frame l0 17 = 0)
    (hsp : accP + T.length < lim.space) (hcsp : candP + xs.length ≤ lim.space)
    (hdisj : candP + xs.length ≤ accP + T.length)
    (hcm : ∀ j (hj : j < xs.length), μ (candP+j) = h2Q3SC xs[j])
    (hcl : ∀ j < xs.length, ((candP+j : ℕ) : ℤ) ∈ r0)
    (hcall : ∀ μ' r', (∀ z, z ≠ accP + T.length → μ' z = μ z) → r0 ⊆ r' → ∀ ω : Word n,
      IMeets lim P el (d+1) [(u : ℤ),(wi : ℤ),(p : ℤ),h2Q3SC qw,h2Q3SC bw,h2Q3SC ω] μ' r' Tc
        (fun ret μ'' r'' => ret = (if cv qw bw ω then 1 else 0) ∧ μ'' = μ' ∧ r' ⊆ r'')) :
    IEnds lim P d (Stmt.for 14 (v 5) (h2q3s6Find el)) ⟨frame l0, μ⟩ r0
      (xs.length*(Tc+130)+10) fun σ' r' =>
      ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧
        (∀ x, x ≠ 9 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 → frame l' x = frame l0 x) ∧
        frame l' 17 = (if ((xs.find? (cv qw bw)).isSome) then 1 else 0) ∧
        frame l' 9 = ((T.length + (if ((xs.find? (cv qw bw)).isSome) then 1 else 0) : ℕ) : ℤ) ∧
        μ' = s6Upd μ (accP + T.length) (xs.find? (cv qw bw)) ∧ r0 ⊆ r' ∧
        ((xs.find? (cv qw bw)).isSome = true → ((accP+T.length : ℕ) : ℤ) ∈ r') := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hnw : ((xs.length : ℕ) : ℤ) ≤ lim.word := by
    have : xs.length ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsw
  refine IEnds.forFrame (fun j l μ' r' =>
      (∀ x, x ≠ 9 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 → frame l x = frame l0 x) ∧
      frame l 17 = (if (((xs.take j).find? (cv qw bw)).isSome) then 1 else 0) ∧
      frame l 9 = ((T.length + (if (((xs.take j).find? (cv qw bw)).isSome) then 1 else 0) : ℕ) : ℤ) ∧
      μ' = s6Upd μ (accP + T.length) ((xs.take j).find? (cv qw bw)) ∧ r0 ⊆ r' ∧
      (((xs.take j).find? (cv qw bw)).isSome = true → ((accP+T.length : ℕ) : ℤ) ∈ r'))
    xs.length (Tc+120) ⟨?_, ?_, ?_, rfl, subset_rfl, by simp⟩ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; nlinarith)
  · intro x hx hx' hx'' hx''' hx4
    rw [s6_frame_set, if_neg hx']
  · rw [s6_frame_set, if_neg (by omega)]; simpa using l0_17
  · rw [s6_frame_set, if_neg (by omega)]; simpa using l0_9
  · rintro j l μ' r' hj hlj ⟨gf, g17, g9, gm, gr, glive⟩
    have f0 := gf 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    have f1 := gf 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have f2 := gf 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    have f4 := gf 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have f8 := gf 8 (by omega) (by omega) (by omega) (by omega) (by omega)
    have f11 := gf 11 (by omega) (by omega) (by omega) (by omega) (by omega)
    have f12 := gf 12 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hagree : ∀ z, z ≠ accP + T.length → μ' z = μ z := by
      intro z hz
      rw [gm]
      cases (xs.take j).find? (cv qw bw) <;> simp [s6Upd, Function.update_of_ne hz]
    have hcj : μ' (candP + j) = h2Q3SC xs[j] := by
      rw [hagree _ (by omega)]; exact hcm j hj
    have key := s6FindRound (lim := lim) (P := P) (d := d) (el := el) (Tc := Tc) (u := u) (wi := wi)
      (p := p) (accP := accP) (candP := candP) (j := j)
      (alen := T.length + (if (((xs.take j).find? (cv qw bw)).isSome) then 1 else 0))
      (ωa := h2Q3WordCode xs[j]) (l := l) (μ := μ') (r := r') hS hd (by rw [f0, l0_0])
      (by rw [f1, l0_1]) (by rw [f2, l0_2]) (by rw [f4, l0_4]) (by rw [f8, l0_8]) g9
      (qa := h2Q3WordCode qw) (ba := h2Q3WordCode bw) (by rw [f11, l0_11]) (by rw [f12, l0_12])
      hlj (fnd := ((xs.take j).find? (cv qw bw)).isSome) (ev := cv qw bw xs[j]) g17 hcj
      (gr (hcl j hj)) (by omega)
      (fun hf => by
        have : ((xs.take j).find? (cv qw bw)).isSome = false := hf
        simp [this]; omega)
      (hcall μ' r' hagree gr xs[j])
    refine key.mono (by omega) ?_
    rintro σ' r'' ⟨l', μ'', rfl, hf, h17, h9, hm, hr, hlv⟩
    have hl14 : frame l' 14 = j := by rw [hf 14 (by omega) (by omega) (by omega) (by omega)]; exact hlj
    refine ⟨l', μ'', rfl, hl14, ?_, ?_, ?_, ?_, gr.trans hr, ?_⟩
    · intro x hx hx' hx'' hx''' hx4
      rw [s6_frame_set, if_neg hx', hf x hx hx'' hx''' hx4, gf x hx hx' hx'' hx''' hx4]
    · rw [s6_frame_set, if_neg (by omega), h17, s6_find_succ xs _ j hj]
      cases h : (xs.take j).find? (cv qw bw) <;> cases hc : cv qw bw xs[j] <;> simp [h, hc]
    · rw [s6_frame_set, if_neg (by omega), h9, s6_find_succ xs _ j hj]
      cases h : (xs.take j).find? (cv qw bw) <;> cases hc : cv qw bw xs[j] <;> simp [h, hc]
    · rw [hm, gm, s6_find_succ xs _ j hj]
      cases h : (xs.take j).find? (cv qw bw) <;> cases hc : cv qw bw xs[j] <;>
        simp [h, hc, s6Upd]
    · intro hs
      rw [s6_find_succ xs _ j hj] at hs
      cases h : (xs.take j).find? (cv qw bw) <;> cases hc : cv qw bw xs[j]
      · simp [h, hc] at hs
      · have := hlv (by simp [h, hc])
        simpa [h] using this
      · have := hr (glive (by simp [h]))
        simpa using this
      · have := hr (glive (by simp [h]))
        simpa using this
  · rintro l μ' r' ⟨gf, g17, g9, gm, gr, glive⟩
    rw [List.take_length] at g17 g9 gm glive
    exact ⟨l, μ', rfl, gf, g17, g9, gm, gr, glive⟩
  · rintro j l μ' r' hj ⟨gf, -⟩
    refine ⟨trivial, ?_, reads_reg rfl⟩
    show frame l 5 = _
    rw [gf 5 (by omega) (by omega) (by omega) (by omega) (by omega), l0_5]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP6Pair` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P6 (`complete`): one cover pair
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem s6_gives_v {l : List ℤ} {μ : ℕ → ℤ} (x : ℕ) :
    (v x).Gives lim ⟨frame l, μ⟩ (frame l x) := ⟨trivial, rfl⟩

theorem s6_gives_k {σ : State} (c : ℕ) (h : (c : ℤ) ≤ lim.word) :
    (k c).Gives lim σ (c : ℤ) := ⟨h, rfl⟩

theorem s6_gives_add {σ : State} {a b : Expr} {A B : ℤ} (ha : a.Gives lim σ A)
    (hb : b.Gives lim σ B) (h : |A+B| ≤ lim.word) : (a +' b).Gives lim σ (A+B) := by
  refine ⟨?_, ?_⟩
  · simp only [Expr.Safe, Expr.val, Op.eval]
    refine ⟨ha.1, hb.1, ?_⟩
    rw [ha.2, hb.2]; exact h
  · simp only [Expr.val, Op.eval]; rw [ha.2, hb.2]

theorem s6_gives_mul {σ : State} {a b : Expr} {A B : ℤ} (ha : a.Gives lim σ A)
    (hb : b.Gives lim σ B) (h : |A*B| ≤ lim.word) : (a *' b).Gives lim σ (A*B) := by
  refine ⟨?_, ?_⟩
  · simp only [Expr.Safe, Expr.val, Op.eval]
    refine ⟨ha.1, hb.1, ?_⟩
    rw [ha.2, hb.2]; exact h
  · simp only [Expr.val, Op.eval]; rw [ha.2, hb.2]

/-- The result of one pair, as a statement on the memory. -/
def S6PairPost {n : ℕ} (T : List (Word n)) (accP : ℕ) (μ μ' : ℕ → ℤ) (r r' : Set ℤ)
    (T' : List (Word n)) : Prop :=
  (∀ z, z ≠ accP + T.length → μ' z = μ z) ∧
  (∀ t (ht : t < T'.length), μ' (accP+t) = h2Q3SC T'[t]) ∧
  r ⊆ r' ∧ (∀ t < T'.length, ((accP+t : ℕ) : ℤ) ∈ r')

/-- The accumulator after a search. -/
def s6Nxt {n : ℕ} (T : List (Word n)) : Option (Word n) → List (Word n)
  | some x => T ++ [x]
  | none => T

theorem s6PairPost_hit {n : ℕ} {T : List (Word n)} {accP : ℕ} {μ : ℕ → ℤ} {r r' : Set ℤ}
    (hacm : ∀ t (ht : t < T.length), μ (accP+t) = h2Q3SC T[t])
    (hacl : ∀ t < T.length, ((accP+t : ℕ) : ℤ) ∈ r) (hr : r ⊆ r') :
    S6PairPost T accP μ μ r r' T :=
  ⟨fun _ _ => rfl, hacm, hr, fun t ht => hr (hacl t ht)⟩

theorem s6PairPost_find {n : ℕ} {T : List (Word n)} {accP : ℕ} {μ : ℕ → ℤ} {r r' : Set ℤ}
    (fx : Option (Word n))
    (hacm : ∀ t (ht : t < T.length), μ (accP+t) = h2Q3SC T[t])
    (hacl : ∀ t < T.length, ((accP+t : ℕ) : ℤ) ∈ r) (hr : r ⊆ r')
    (hl : fx.isSome = true → ((accP+T.length : ℕ) : ℤ) ∈ r') :
    S6PairPost T accP μ (s6Upd μ (accP+T.length) fx) r r'
      (s6Nxt T fx) := by
  cases fx with
  | none => exact (s6PairPost_hit hacm hacl hr : _)
  | some x =>
    simp only [s6Nxt]
    refine ⟨fun z hz => ?_, fun t ht => ?_, hr, fun t ht => ?_⟩
    · simp [s6Upd, Function.update_of_ne hz]
    · simp only [List.length_append, List.length_singleton] at ht
      by_cases ht' : t < T.length
      · simp only [s6Upd]
        rw [Function.update_of_ne (by omega), hacm t ht']
        simp [List.getElem_append_left ht']
      · obtain rfl : t = T.length := by omega
        simp [s6Upd]
    · simp only [List.length_append, List.length_singleton] at ht
      by_cases ht' : t < T.length
      · exact hr (hacl t ht')
      · obtain rfl : t = T.length := by omega
        exact hl rfl

theorem s6PairRound {el Tc u wi p accP candP covP i : ℕ} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    {n : ℕ} (hS : Std lim) (hd : d < lim.depth) (T xs : List (Word n)) (qw bw : Word n)
    (cv : Word n → Word n → Word n → Bool)
    (l0 : frame l 0 = u) (l1 : frame l 1 = wi) (l2 : frame l 2 = p) (l4 : frame l 4 = candP)
    (l5 : frame l 5 = xs.length) (l6 : frame l 6 = covP) (l8 : frame l 8 = accP)
    (l9 : frame l 9 = T.length) (l10 : frame l 10 = i)
    (hq : μ (covP+2*i) = h2Q3SC qw) (hb : μ (covP+2*i+1) = h2Q3SC bw)
    (hlq : ((covP+2*i : ℕ) : ℤ) ∈ r) (hlb : ((covP+2*i+1 : ℕ) : ℤ) ∈ r)
    (hcov : covP + 2*i + 1 < lim.space)
    (hsp : accP + T.length < lim.space) (hcsp : candP + xs.length ≤ lim.space)
    (hdisj : candP + xs.length ≤ accP)
    (hcm : ∀ j (hj : j < xs.length), μ (candP+j) = h2Q3SC xs[j])
    (hcl : ∀ j < xs.length, ((candP+j : ℕ) : ℤ) ∈ r)
    (hacm : ∀ t (ht : t < T.length), μ (accP+t) = h2Q3SC T[t])
    (hacl : ∀ t < T.length, ((accP+t : ℕ) : ℤ) ∈ r)
    (hcall : ∀ μ' r', (∀ z, z ≠ accP + T.length → μ' z = μ z) → r ⊆ r' → ∀ ω : Word n,
      IMeets lim P el (d+1) [(u : ℤ),(wi : ℤ),(p : ℤ),h2Q3SC qw,h2Q3SC bw,h2Q3SC ω] μ' r' Tc
        (fun ret μ'' r'' => ret = (if cv qw bw ω then 1 else 0) ∧ μ'' = μ' ∧ r' ⊆ r''))
    {TA TB : ℕ} (hTA : T.length*(Tc+40)+10 ≤ TA) (hTB : xs.length*(Tc+130)+10 ≤ TB) :
    IEnds lim P d (h2q3s6Pair el) ⟨frame l, μ⟩ r (TA+TB+120) fun σ' r' =>
      ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧
        (∀ x, x ≠ 9 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 →
          frame l' x = frame l x) ∧
        frame l' 9 = ((h2q3s6Step xs (cv qw bw) T).length : ℕ) ∧
        S6PairPost T accP μ μ' r r' (h2q3s6Step xs (cv qw bw) T) := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hw : ∀ m : ℕ, m ≤ lim.space → ((m : ℕ) : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast hm) hsw
  have hk2 : ((2 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  have hk1 : ((1 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  unfold h2q3s6Pair
  -- the address of the pair
  have hv6 : (v 6).Gives lim ⟨frame l, μ⟩ (covP : ℤ) := ⟨trivial, l6⟩
  have hv10 : (v 10).Gives lim ⟨frame l, μ⟩ (i : ℤ) := ⟨trivial, l10⟩
  have hm2 : (k 2 *' v 10).Gives lim ⟨frame l, μ⟩ (((2 : ℕ) : ℤ) * (i : ℤ)) :=
    s6_gives_mul (s6_gives_k 2 hk2) hv10 (by
      rw [← Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg _)]; exact hw _ (by omega))
  have ha1 : (v 6 +' (k 2 *' v 10)).Gives lim ⟨frame l, μ⟩ ((covP+2*i : ℕ) : ℤ) := by
    have h := s6_gives_add hv6 hm2 (by
      rw [show (covP : ℤ) + ((2 : ℕ) : ℤ) * (i : ℤ) = ((covP+2*i : ℕ) : ℤ) by push_cast; ring,
        abs_of_nonneg (Int.natCast_nonneg _)]; exact hw _ (by omega))
    rwa [show (covP : ℤ) + ((2 : ℕ) : ℤ) * (i : ℤ) = ((covP+2*i : ℕ) : ℤ) by push_cast; ring] at h
  have ha2 : ((v 6 +' (k 2 *' v 10)) +' k 1).Gives lim ⟨frame l, μ⟩ ((covP+2*i+1 : ℕ) : ℤ) := by
    have h := s6_gives_add ha1 (s6_gives_k 1 hk1) (by
      rw [show ((covP+2*i : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = ((covP+2*i+1 : ℕ) : ℤ) by push_cast; ring,
        abs_of_nonneg (Int.natCast_nonneg _)]; exact hw _ (by omega))
    rwa [show ((covP+2*i : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = ((covP+2*i+1 : ℕ) : ℤ) by push_cast; ring] at h
  have hg1 : (M (v 6 +' (k 2 *' v 10))).Gives lim ⟨frame l, μ⟩ (h2Q3SC qw) :=
    lp_load_gives ha1 (by omega) hq
  have hg2 : (M ((v 6 +' (k 2 *' v 10)) +' k 1)).Gives lim ⟨frame l, μ⟩ (h2Q3SC bw) :=
    lp_load_gives ha2 (by omega) hb
  refine IEnds.setToThen (l := l) (h2Q3SC qw) hg1 (lp_load_reads (reads_reg rfl) ha1.2 hlq)
    (by simp [Expr.cost]) ?_
  have g1 : ∀ x, x ≠ 11 → frame (setLocal l 11 (h2Q3SC qw)) x = frame l x := fun x hx => by
    rw [s6_frame_set, if_neg hx]
  -- second load: the address expression in the new frame
  have ha2' : ((v 6 +' (k 2 *' v 10)) +' k 1).Gives lim ⟨frame (setLocal l 11 (h2Q3SC qw)), μ⟩
      ((covP+2*i+1 : ℕ) : ℤ) := by
    have hv6' : (v 6).Gives lim ⟨frame (setLocal l 11 (h2Q3SC qw)), μ⟩ (covP : ℤ) :=
      ⟨trivial, by show frame (setLocal l 11 (h2Q3SC qw)) 6 = _; rw [g1 6 (by omega), l6]⟩
    have hv10' : (v 10).Gives lim ⟨frame (setLocal l 11 (h2Q3SC qw)), μ⟩ (i : ℤ) :=
      ⟨trivial, by show frame (setLocal l 11 (h2Q3SC qw)) 10 = _; rw [g1 10 (by omega), l10]⟩
    have hm2' : (k 2 *' v 10).Gives lim ⟨frame (setLocal l 11 (h2Q3SC qw)), μ⟩
        (((2 : ℕ) : ℤ) * (i : ℤ)) :=
      s6_gives_mul (s6_gives_k 2 hk2) hv10' (by
        rw [← Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg _)]; exact hw _ (by omega))
    have h1 := s6_gives_add hv6' hm2' (by
      rw [show (covP : ℤ) + ((2 : ℕ) : ℤ) * (i : ℤ) = ((covP+2*i : ℕ) : ℤ) by push_cast; ring,
        abs_of_nonneg (Int.natCast_nonneg _)]; exact hw _ (by omega))
    have h := s6_gives_add h1 (s6_gives_k 1 hk1) (by
      rw [show (covP : ℤ) + ((2 : ℕ) : ℤ) * (i : ℤ) + ((1 : ℕ) : ℤ) = ((covP+2*i+1 : ℕ) : ℤ) by
        push_cast; ring, abs_of_nonneg (Int.natCast_nonneg _)]; exact hw _ (by omega))
    rwa [show (covP : ℤ) + ((2 : ℕ) : ℤ) * (i : ℤ) + ((1 : ℕ) : ℤ) = ((covP+2*i+1 : ℕ) : ℤ) by
        push_cast; ring] at h
  have hg2' : (M ((v 6 +' (k 2 *' v 10)) +' k 1)).Gives lim
      ⟨frame (setLocal l 11 (h2Q3SC qw)), μ⟩ (h2Q3SC bw) :=
    lp_load_gives ha2' (by omega) hb
  refine IEnds.setToThen (l := setLocal l 11 (h2Q3SC qw)) (h2Q3SC bw) hg2'
    (lp_load_reads (reads_reg rfl) ha2'.2 hlb) (by simp [Expr.cost]) ?_
  refine IEnds.setToThen (l := setLocal (setLocal l 11 (h2Q3SC qw)) 12 (h2Q3SC bw)) 0
    ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩ (reads_reg rfl) (by simp [Expr.cost]) ?_
  obtain ⟨l3, hl3⟩ : ∃ l3, l3 = setLocal (setLocal (setLocal l 11 (h2Q3SC qw)) 12 (h2Q3SC bw)) 13 0 :=
    ⟨_, rfl⟩
  rw [← hl3]
  have f3 : ∀ x, x ≠ 11 → x ≠ 12 → x ≠ 13 → frame l3 x = frame l x := by
    intro x h1 h2 h3
    rw [hl3, s6_frame_set, if_neg h3, s6_frame_set, if_neg h2, s6_frame_set, if_neg h1]
  have f3_11 : frame l3 11 = h2Q3SC qw := by
    rw [hl3, s6_frame_set, if_neg (by omega), s6_frame_set, if_neg (by omega), s6_frame_set, if_pos rfl]
  have f3_12 : frame l3 12 = h2Q3SC bw := by
    rw [hl3, s6_frame_set, if_neg (by omega), s6_frame_set, if_pos rfl]
  have f3_13 : frame l3 13 = 0 := by
    rw [hl3, s6_frame_set, if_pos rfl]
  refine IEnds.seq TA ((s6ScanLoop (P := P) (d := d) (el := el) (Tc := Tc) (u := u) (wi := wi)
    (p := p) (accP := accP) (l0 := l3) (μ := μ) (r0 := r) hS hd T qw bw cv
    (by rw [f3 0 (by omega) (by omega) (by omega), l0]) (by rw [f3 1 (by omega) (by omega) (by omega), l1])
    (by rw [f3 2 (by omega) (by omega) (by omega), l2]) (by rw [f3 8 (by omega) (by omega) (by omega), l8])
    (by rw [f3 9 (by omega) (by omega) (by omega), l9]) f3_11 f3_12 f3_13 (by omega) hacm hacl
    (fun r' hr ω => hcall μ r' (fun _ _ => rfl) hr ω)).mono hTA (fun _ _ h => h)) ?_ (by simp only [Expr.cost, Cond.cost]; omega)
  rintro σ1 r1 ⟨lm, rfl, hf4, h13, hr1⟩
  have f4 : ∀ x, x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 16 → frame lm x = frame l x := by
    intro x h1 h2 h3 h4 h5
    rw [hf4 x h3 h4 h5, f3 x h1 h2 h3]
  refine IEnds.ite (c := v 13 =' k 0) ⟨trivial, by simp [Expr.Safe]; omega⟩
    ⟨reads_reg rfl, reads_reg rfl⟩ (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
  · -- no hit
    have hany : T.any (cv qw bw) = false := by
      have : frame lm 13 = 0 := by simpa [Cond.Holds, Expr.val, frame] using hc
      rw [h13] at this
      cases h : T.any (cv qw bw) <;> simp_all
    refine IEnds.setToThen (l := lm) 0 ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩
      (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
    have g5 : ∀ x, x ≠ 17 → frame (setLocal lm 17 0) x = frame lm x := fun x hx => by
      rw [s6_frame_set, if_neg hx]
    have key := s6FindLoop (P := P) (d := d) (el := el) (Tc := Tc) (u := u) (wi := wi) (p := p)
      (accP := accP) (candP := candP) (l0 := setLocal lm 17 0) (μ := μ) (r0 := r1) hS hd T xs qw bw cv
      (by rw [g5 0 (by omega), f4 0 (by omega) (by omega) (by omega) (by omega) (by omega), l0])
      (by rw [g5 1 (by omega), f4 1 (by omega) (by omega) (by omega) (by omega) (by omega), l1])
      (by rw [g5 2 (by omega), f4 2 (by omega) (by omega) (by omega) (by omega) (by omega), l2])
      (by rw [g5 4 (by omega), f4 4 (by omega) (by omega) (by omega) (by omega) (by omega), l4])
      (by rw [g5 5 (by omega), f4 5 (by omega) (by omega) (by omega) (by omega) (by omega), l5])
      (by rw [g5 8 (by omega), f4 8 (by omega) (by omega) (by omega) (by omega) (by omega), l8])
      (by rw [g5 9 (by omega), f4 9 (by omega) (by omega) (by omega) (by omega) (by omega), l9])
      (by rw [g5 11 (by omega), hf4 11 (by omega) (by omega) (by omega), f3_11])
      (by rw [g5 12 (by omega), hf4 12 (by omega) (by omega) (by omega), f3_12])
      (by rw [s6_frame_set, if_pos rfl]) hsp hcsp (by omega) hcm
      (fun j hj => hr1 (hcl j hj))
      (fun μ' r' hag hr => hcall μ' r' hag (hr1.trans hr))
    refine key.mono (by simp only [Cond.cost, Expr.cost]; omega) ?_
    rintro σ' r' ⟨l', μ', rfl, hf, h17, h9, hm, hr, hlv⟩
    have hstep : h2q3s6Step xs (cv qw bw) T = s6Nxt T (xs.find? (cv qw bw)) := by
      unfold h2q3s6Step; rw [if_neg (by simp [hany])]; cases xs.find? (cv qw bw) <;> rfl
    refine ⟨l', μ', rfl, ?_, ?_, ?_⟩
    · intro x h9' h11 h12 h13' h14 h15 h16 h17'
      rw [hf x h9' h14 h15 h16 h17', g5 x h17', f4 x h11 h12 h13' h14 h16]
    · rw [hstep, h9]
      cases xs.find? (cv qw bw) <;> simp [s6Nxt]
    · rw [hstep, hm]
      exact s6PairPost_find _ hacm hacl (hr1.trans hr) hlv
  · -- hit
    have hany : T.any (cv qw bw) = true := by
      have : frame lm 13 ≠ 0 := by simpa [Cond.Holds, Expr.val, frame] using hc
      rw [h13] at this
      cases h : T.any (cv qw bw) <;> simp_all
    have hstep : h2q3s6Step xs (cv qw bw) T = T := by unfold h2q3s6Step; simp [hany]
    refine IEnds.skip ⟨lm, μ, rfl, ?_, ?_, ?_⟩
    · intro x h9' h11 h12 h13' h14 h15 h16 h17'
      exact f4 x h11 h12 h13' h14 h16
    · rw [hstep, f4 9 (by omega) (by omega) (by omega) (by omega) (by omega), l9]
    · rw [hstep]; exact s6PairPost_hit hacm hacl (hr1)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP6Loop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P6 (`complete`): the loop over the cover pairs
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The accumulator after the first `i` pairs. -/
def s6Acc {n : ℕ} (xs : List (Word n)) (cv : Word n → Word n → Word n → Bool)
    (pairs : List (Word n × Word n)) (T0 : List (Word n)) (i : ℕ) : List (Word n) :=
  (pairs.take i).foldl (fun T qb => h2q3s6Step xs (cv qb.1 qb.2) T) T0

theorem s6Acc_succ {n : ℕ} (xs : List (Word n)) (cv : Word n → Word n → Word n → Bool)
    (pairs : List (Word n × Word n)) (T0 : List (Word n)) (i : ℕ) (hi : i < pairs.length) :
    s6Acc xs cv pairs T0 (i+1) = h2q3s6Step xs (cv pairs[i].1 pairs[i].2) (s6Acc xs cv pairs T0 i) := by
  unfold s6Acc
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [List.foldl_append, Option.toList_some, List.foldl_cons, List.foldl_nil]

theorem s6Acc_len_pairs {n : ℕ} (xs : List (Word n)) (cv : Word n → Word n → Word n → Bool)
    (pairs : List (Word n × Word n)) (T0 : List (Word n)) (i : ℕ) :
    (s6Acc xs cv pairs T0 i).length ≤ T0.length + i := by
  unfold s6Acc
  have := h2q3s6_fold_len_pairs xs (fun (qb : Word n × Word n) => cv qb.1 qb.2) (pairs.take i) T0
  have h2 : (pairs.take i).length ≤ i := List.length_take_le _ _
  omega

theorem s6Acc_len_xs {n : ℕ} (xs : List (Word n)) (cv : Word n → Word n → Word n → Bool)
    (pairs : List (Word n × Word n)) (T0 : List (Word n)) (i : ℕ) :
    (s6Acc xs cv pairs T0 i).length ≤ T0.length + xs.length :=
  h2q3s6_fold_len_xs xs (fun (qb : Word n × Word n) => cv qb.1 qb.2) (pairs.take i) T0

theorem s6PairLoop {el Tc u wi p accP candP covP : ℕ} {l0 : List ℤ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    {n : ℕ} (hS : Std lim) (hd : d < lim.depth) (T0 xs : List (Word n))
    (pairs : List (Word n × Word n)) (cv : Word n → Word n → Word n → Bool)
    (l0_0 : frame l0 0 = u) (l0_1 : frame l0 1 = wi) (l0_2 : frame l0 2 = p)
    (l0_4 : frame l0 4 = candP) (l0_5 : frame l0 5 = xs.length) (l0_6 : frame l0 6 = covP)
    (l0_7 : frame l0 7 = pairs.length) (l0_8 : frame l0 8 = accP) (l0_9 : frame l0 9 = T0.length)
    (hT0 : T0.length ≤ xs.length) (hcap : accP + xs.length + pairs.length ≤ lim.space)
    (hd1 : candP + xs.length ≤ accP) (hd2 : covP + 2*pairs.length ≤ accP)
    (hcm : ∀ j (hj : j < xs.length), μ (candP+j) = h2Q3SC xs[j])
    (hcl : ∀ j < xs.length, ((candP+j : ℕ) : ℤ) ∈ r0)
    (hpq : ∀ i (hi : i < pairs.length), μ (covP+2*i) = h2Q3SC pairs[i].1)
    (hpb : ∀ i (hi : i < pairs.length), μ (covP+2*i+1) = h2Q3SC pairs[i].2)
    (hpl : ∀ i < pairs.length, ((covP+2*i : ℕ) : ℤ) ∈ r0 ∧ ((covP+2*i+1 : ℕ) : ℤ) ∈ r0)
    (hT0m : ∀ t (ht : t < T0.length), μ (accP+t) = h2Q3SC T0[t])
    (hT0l : ∀ t < T0.length, ((accP+t : ℕ) : ℤ) ∈ r0)
    (hel : ∀ μ' r', (∀ z, z < accP → μ' z = μ z) → r0 ⊆ r' → ∀ q b ω : Word n,
      IMeets lim P el (d+1) [(u : ℤ),(wi : ℤ),(p : ℤ),h2Q3SC q,h2Q3SC b,h2Q3SC ω] μ' r' Tc
        (fun ret μ'' r'' => ret = (if cv q b ω then 1 else 0) ∧ μ'' = μ' ∧ r' ⊆ r''))
    {TA TB : ℕ} (hTA : (T0.length+xs.length)*(Tc+40)+10 ≤ TA) (hTB : xs.length*(Tc+130)+10 ≤ TB) :
    IEnds lim P d (Stmt.for 10 (v 7) (h2q3s6Pair el)) ⟨frame l0, μ⟩ r0
      (pairs.length*(TA+TB+130)+10) fun σ' r' =>
      ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧
        (∀ x, x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 →
          frame l' x = frame l0 x) ∧
        frame l' 9 = (s6Acc xs cv pairs T0 pairs.length).length ∧
        (∀ z, (z < accP ∨ accP + xs.length + pairs.length ≤ z) → μ' z = μ z) ∧
        (∀ t (ht : t < (s6Acc xs cv pairs T0 pairs.length).length),
          μ' (accP+t) = h2Q3SC (s6Acc xs cv pairs T0 pairs.length)[t]) ∧
        r0 ⊆ r' ∧ (∀ t < (s6Acc xs cv pairs T0 pairs.length).length, ((accP+t : ℕ) : ℤ) ∈ r') := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hnw : ((pairs.length : ℕ) : ℤ) ≤ lim.word := by
    have : pairs.length ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsw
  refine IEnds.forFrame (fun i l μ' r' =>
      (∀ x, x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 →
        frame l x = frame l0 x) ∧
      frame l 9 = (s6Acc xs cv pairs T0 i).length ∧
      (∀ z, (z < accP ∨ accP + xs.length + pairs.length ≤ z) → μ' z = μ z) ∧
      (∀ t (ht : t < (s6Acc xs cv pairs T0 i).length),
        μ' (accP+t) = h2Q3SC (s6Acc xs cv pairs T0 i)[t]) ∧
      r0 ⊆ r' ∧ (∀ t < (s6Acc xs cv pairs T0 i).length, ((accP+t : ℕ) : ℤ) ∈ r'))
    pairs.length (TA+TB+120) ⟨?_, ?_, fun _ _ => rfl, ?_, subset_rfl, ?_⟩ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; nlinarith)
  · intro x h9 h10 h11 h12 h13 h14 h15 h16 h17
    rw [s6_frame_set, if_neg h10]
  · rw [s6_frame_set, if_neg (by omega)]; simpa [s6Acc] using l0_9
  · intro t ht; exact hT0m t (by simpa [s6Acc] using ht)
  · intro t ht; exact hT0l t (by simpa [s6Acc] using ht)
  · rintro i l μ' r' hi hli ⟨gf, g9, gz, gm, gr, gl⟩
    have f0 := gf 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have f1 := gf 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have f2 := gf 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have f4 := gf 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have f5 := gf 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have f6 := gf 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have f8 := gf 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hlenA := s6Acc_len_pairs xs cv pairs T0 i
    have hlenB := s6Acc_len_xs xs cv pairs T0 i
    have hz : ∀ z, z < accP → μ' z = μ z := fun z hz => gz z (Or.inl hz)
    have key := s6PairRound (lim := lim) (P := P) (d := d) (el := el) (Tc := Tc) (u := u) (wi := wi)
      (p := p) (accP := accP) (candP := candP) (covP := covP) (i := i) (l := l) (μ := μ') (r := r')
      (TA := TA) (TB := TB) hS hd (s6Acc xs cv pairs T0 i) xs pairs[i].1 pairs[i].2 cv
      (by rw [f0, l0_0]) (by rw [f1, l0_1]) (by rw [f2, l0_2]) (by rw [f4, l0_4])
      (by rw [f5, l0_5]) (by rw [f6, l0_6]) (by rw [f8, l0_8]) g9 hli
      (by rw [hz (covP+2*i) (by omega)]; exact hpq i hi) (by rw [hz (covP+2*i+1) (by omega)]; exact hpb i hi)
      (gr (hpl i hi).1) (gr (hpl i hi).2) (by omega) (by omega) (by omega) hd1
      (fun j hj => by rw [hz (candP+j) (by omega)]; exact hcm j hj) (fun j hj => gr (hcl j hj)) gm gl
      (fun μ'' r'' hag hr => hel μ'' r'' (fun z hzz => by
        rw [hag z (by omega)]; exact hz z hzz) (gr.trans hr) _ _)
      (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlenB) _) hTA) hTB
    refine key.mono (by omega) ?_
    rintro σ' r'' ⟨l', μ'', rfl, hf, h9', hpost⟩
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hpost
    have hl10 : frame l' 10 = i := by
      rw [hf 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hli
    refine ⟨l', μ'', rfl, hl10, ?_, ?_, ?_, ?_, gr.trans hp3, ?_⟩
    · intro x h9 h10 h11 h12 h13 h14 h15 h16 h17
      rw [s6_frame_set, if_neg h10, hf x h9 h11 h12 h13 h14 h15 h16 h17, gf x h9 h10 h11 h12 h13 h14 h15 h16 h17]
    · rw [s6_frame_set, if_neg (by omega), h9', s6Acc_succ xs cv pairs T0 i hi]
    · intro z hzz
      rw [hp1 z (by omega)]; exact gz z hzz
    · rw [s6Acc_succ xs cv pairs T0 i hi]; exact hp2
    · rw [s6Acc_succ xs cv pairs T0 i hi]; exact hp4
  · rintro l μ' r' ⟨gf, g9, gz, gm, gr, gl⟩
    exact ⟨l, μ', rfl, gf, g9, gz, gm, gr, gl⟩
  · rintro j l μ' r' hj ⟨gf, -⟩
    refine ⟨trivial, ?_, reads_reg rfl⟩
    show frame l 7 = _
    rw [gf 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l0_7]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP6Body` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P6 (`complete`): the body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem s6LoadK {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {s val T x : ℕ} {st : Stmt}
    {Q : State → Set ℤ → Prop} (c : ℕ) (hS : Std lim) (l3 : frame l 3 = s) (hv : μ (s+c) = val)
    (hl : ((s+c : ℕ) : ℤ) ∈ r) (hsp : s + c < lim.space)
    (hT : (M (v 3 +' k c)).cost + 1 ≤ T)
    (h : IEnds lim P d st ⟨frame (setLocal l x (val : ℤ)), μ⟩ r (T-((M (v 3 +' k c)).cost+1)) Q) :
    IEnds lim P d (.set x (M (v 3 +' k c)) ;; st) ⟨frame l, μ⟩ r T Q := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hc : (c : ℤ) ≤ lim.word := by
    have : c ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsw
  have ha : (v 3 +' k c).Gives lim ⟨frame l, μ⟩ ((s+c : ℕ) : ℤ) := by
    have h := s6_gives_add (σ := ⟨frame l, μ⟩) (a := v 3) (b := k c) (A := (s : ℤ)) (B := (c : ℤ))
      ⟨trivial, l3⟩ (s6_gives_k c hc) (by
        rw [← Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg _)]
        exact le_trans (by exact_mod_cast (by omega : s + c ≤ lim.space)) hsw)
    rwa [← Nat.cast_add] at h
  exact IEnds.setToThen (l := l) (val : ℤ) (lp_load_gives ha hsp hv)
    (lp_load_reads (reads_reg rfl) ha.2 hl) hT h

theorem s6Load0 {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {s val T x : ℕ} {st : Stmt}
    {Q : State → Set ℤ → Prop} (hS : Std lim) (l3 : frame l 3 = s) (hv : μ s = val)
    (hl : ((s : ℕ) : ℤ) ∈ r) (hsp : s < lim.space)
    (hT : (M (v 3)).cost + 1 ≤ T)
    (h : IEnds lim P d st ⟨frame (setLocal l x (val : ℤ)), μ⟩ r (T-((M (v 3)).cost+1)) Q) :
    IEnds lim P d (.set x (M (v 3)) ;; st) ⟨frame l, μ⟩ r T Q := by
  have ha : (v 3).Gives lim ⟨frame l, μ⟩ (s : ℤ) := ⟨trivial, l3⟩
  exact IEnds.setToThen (l := l) (val : ℤ) (lp_load_gives (addr := s) ha hsp hv)
    (lp_load_reads (reads_reg rfl) ha.2 hl) hT h

theorem s6BodyIEnds {el Tc u wi p s accP candP covP : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {n : ℕ} (hS : Std lim) (hd : d < lim.depth) (T0 xs : List (Word n))
    (pairs : List (Word n × Word n)) (cv : Word n → Word n → Word n → Bool)
    (hh0 : μ s = candP) (hh1 : μ (s+1) = xs.length) (hh2 : μ (s+2) = covP)
    (hh3 : μ (s+3) = pairs.length) (hh12 : μ (s+12) = accP) (hh13 : μ (s+13) = T0.length)
    (hhl : ∀ c, c ≤ 13 → ((s+c : ℕ) : ℤ) ∈ r) (hs14 : s + 14 ≤ candP)
    (hT0 : T0.length ≤ xs.length) (hcap : accP + xs.length + pairs.length ≤ lim.space)
    (hd1 : candP + xs.length ≤ accP) (hd2 : covP + 2*pairs.length ≤ accP)
    (hcm : ∀ j (hj : j < xs.length), μ (candP+j) = h2Q3SC xs[j])
    (hcl : ∀ j < xs.length, ((candP+j : ℕ) : ℤ) ∈ r)
    (hpq : ∀ i (hi : i < pairs.length), μ (covP+2*i) = h2Q3SC pairs[i].1)
    (hpb : ∀ i (hi : i < pairs.length), μ (covP+2*i+1) = h2Q3SC pairs[i].2)
    (hpl : ∀ i < pairs.length, ((covP+2*i : ℕ) : ℤ) ∈ r ∧ ((covP+2*i+1 : ℕ) : ℤ) ∈ r)
    (hT0m : ∀ t (ht : t < T0.length), μ (accP+t) = h2Q3SC T0[t])
    (hT0l : ∀ t < T0.length, ((accP+t : ℕ) : ℤ) ∈ r)
    (hel : ∀ μ' r', (∀ z, z < accP → μ' z = μ z) → r ⊆ r' → ∀ q b ω : Word n,
      IMeets lim P el (d+1) [(u : ℤ),(wi : ℤ),(p : ℤ),h2Q3SC q,h2Q3SC b,h2Q3SC ω] μ' r' Tc
        (fun ret μ'' r'' => ret = (if cv q b ω then 1 else 0) ∧ μ'' = μ' ∧ r' ⊆ r''))
    {TA TB : ℕ} (hTA : (T0.length+xs.length)*(Tc+40)+10 ≤ TA) (hTB : xs.length*(Tc+130)+10 ≤ TB) :
    IEnds lim P d (h2q3s6Body el) ⟨frame [(u : ℤ),(wi : ℤ),(p : ℤ),(s : ℤ)], μ⟩ r
      (pairs.length*(TA+TB+130)+100) fun σ' r' =>
      (∀ z, ((z < accP ∧ z ≠ s+13) ∨ accP + xs.length + pairs.length ≤ z) → σ'.mem z = μ z) ∧
      σ'.mem (s+13) = ((s6Acc xs cv pairs T0 pairs.length).length : ℤ) ∧
      (∀ t (ht : t < (s6Acc xs cv pairs T0 pairs.length).length),
        σ'.mem (accP+t) = h2Q3SC (s6Acc xs cv pairs T0 pairs.length)[t]) ∧
      r ⊆ r' ∧ ((s+13 : ℕ) : ℤ) ∈ r' ∧
      (∀ t < (s6Acc xs cv pairs T0 pairs.length).length, ((accP+t : ℕ) : ℤ) ∈ r') := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  unfold h2q3s6Body
  have hsp : ∀ c, c ≤ 13 → s + c < lim.space := fun c hc => by omega
  have s0 : frame [(u : ℤ),(wi : ℤ),(p : ℤ),(s : ℤ)] 3 = s := by simp [frame]
  have fs : ∀ (l : List ℤ) (x y : ℕ) (z : ℤ), y ≠ x → frame (setLocal l x z) y = frame l y :=
    fun l x y z h => by rw [s6_frame_set, if_neg h]
  refine s6Load0 hS s0 hh0 (by simpa using hhl 0 (by omega)) (hsp 0 (by omega))
    (by simp [Expr.cost] <;> omega) ?_
  have a1 : frame (setLocal [(u : ℤ),(wi : ℤ),(p : ℤ),(s : ℤ)] 4 (candP : ℤ)) 3 = s := by
    rw [fs _ _ _ _ (by omega)]; exact s0
  refine s6LoadK 1 hS a1 hh1 (hhl 1 (by omega)) (hsp 1 (by omega)) (by simp [Expr.cost] <;> omega) ?_
  have a2 : frame (setLocal (setLocal [(u : ℤ),(wi : ℤ),(p : ℤ),(s : ℤ)] 4 (candP : ℤ)) 5
      (xs.length : ℤ)) 3 = s := by rw [fs _ _ _ _ (by omega)]; exact a1
  refine s6LoadK 2 hS a2 hh2 (hhl 2 (by omega)) (hsp 2 (by omega)) (by simp [Expr.cost] <;> omega) ?_
  have a3 : frame (setLocal (setLocal (setLocal [(u : ℤ),(wi : ℤ),(p : ℤ),(s : ℤ)] 4 (candP : ℤ)) 5
      (xs.length : ℤ)) 6 (covP : ℤ)) 3 = s := by rw [fs _ _ _ _ (by omega)]; exact a2
  refine s6LoadK 3 hS a3 hh3 (hhl 3 (by omega)) (hsp 3 (by omega)) (by simp [Expr.cost] <;> omega) ?_
  have a4 : frame (setLocal (setLocal (setLocal (setLocal [(u : ℤ),(wi : ℤ),(p : ℤ),(s : ℤ)] 4
      (candP : ℤ)) 5 (xs.length : ℤ)) 6 (covP : ℤ)) 7 (pairs.length : ℤ)) 3 = s := by
    rw [fs _ _ _ _ (by omega)]; exact a3
  refine s6LoadK 12 hS a4 hh12 (hhl 12 (by omega)) (hsp 12 (by omega)) (by simp [Expr.cost] <;> omega) ?_
  have a5 : frame (setLocal (setLocal (setLocal (setLocal (setLocal [(u : ℤ),(wi : ℤ),(p : ℤ),(s : ℤ)]
      4 (candP : ℤ)) 5 (xs.length : ℤ)) 6 (covP : ℤ)) 7 (pairs.length : ℤ)) 8 (accP : ℤ)) 3 = s := by
    rw [fs _ _ _ _ (by omega)]; exact a4
  refine s6LoadK 13 hS a5 hh13 (hhl 13 (by omega)) (hsp 13 (by omega)) (by simp [Expr.cost] <;> omega) ?_
  obtain ⟨L6, hL6⟩ : ∃ L6, L6 = setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
      [(u : ℤ),(wi : ℤ),(p : ℤ),(s : ℤ)] 4 (candP : ℤ)) 5 (xs.length : ℤ)) 6 (covP : ℤ)) 7
      (pairs.length : ℤ)) 8 (accP : ℤ)) 9 (T0.length : ℤ) := ⟨_, rfl⟩
  rw [← hL6]
  have q0 : frame L6 0 = u := by rw [hL6]; simp [s6_frame_set, frame]
  have q1 : frame L6 1 = wi := by rw [hL6]; simp [s6_frame_set, frame]
  have q2 : frame L6 2 = p := by rw [hL6]; simp [s6_frame_set, frame]
  have q3 : frame L6 3 = s := by rw [hL6]; simp [s6_frame_set, frame]
  have q4 : frame L6 4 = candP := by rw [hL6]; simp [s6_frame_set, frame]
  have q5 : frame L6 5 = xs.length := by rw [hL6]; simp [s6_frame_set, frame]
  have q6 : frame L6 6 = covP := by rw [hL6]; simp [s6_frame_set, frame]
  have q7 : frame L6 7 = pairs.length := by rw [hL6]; simp [s6_frame_set, frame]
  have q8 : frame L6 8 = accP := by rw [hL6]; simp [s6_frame_set, frame]
  have q9 : frame L6 9 = T0.length := by rw [hL6]; simp [s6_frame_set, frame]
  have hloop := s6PairLoop (lim := lim) (P := P) (d := d) (el := el) (Tc := Tc) (u := u) (wi := wi)
    (p := p) (accP := accP) (candP := candP) (covP := covP) (l0 := L6) (μ := μ) (r0 := r)
    (TA := TA) (TB := TB) hS hd T0 xs pairs cv q0 q1 q2 q4 q5 q6 q7 q8 q9 hT0 hcap hd1 hd2 hcm hcl
    hpq hpb hpl hT0m hT0l hel hTA hTB
  refine IEnds.seq (pairs.length*(TA+TB+130)+10) hloop ?_ (by simp only [Expr.cost]; omega)
  rintro σ' r' ⟨l', μ', rfl, hf, h9, hz, hm, hr, hl⟩
  have l3' : frame l' 3 = s := by
    rw [hf 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), q3]
  have hs13 : s + 13 < lim.space := hsp 13 (by omega)
  have hsw13 : ((s+13 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hs13.le) hsw
  have hk13 : ((13 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  have hgA : (v 3 +' k 13).Gives lim ⟨frame l', μ'⟩ ((s+13 : ℕ) : ℤ) := by
    have h := s6_gives_add (σ := ⟨frame l', μ'⟩) (a := v 3) (b := k 13) (A := (s : ℤ)) (B := ((13 : ℕ) : ℤ))
      ⟨trivial, l3'⟩ (s6_gives_k 13 hk13) (by
        rw [← Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg _)]; exact hsw13)
    rwa [← Nat.cast_add] at h
  have hgV : (v 9).Gives lim ⟨frame l', μ'⟩ (((s6Acc xs cv pairs T0 pairs.length).length : ℕ) : ℤ) :=
    ⟨trivial, h9⟩
  refine IEnds.storeTo (l := l') (μ := μ') (s+13) (((s6Acc xs cv pairs T0 pairs.length).length : ℕ) : ℤ)
    ⟨hgA, hgV, hs13⟩ (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨fun z hzz => ?_, ?_, fun t ht => ?_, hr.trans (Set.subset_insert _ _),
    Set.mem_insert _ _, fun t ht => Set.mem_insert_of_mem _ (hl t ht)⟩
  · have hne : z ≠ s+13 := by rcases hzz with h | h <;> omega
    show Function.update μ' (s+13) _ z = μ z
    rw [Function.update_of_ne hne]
    exact hz z (by rcases hzz with h | h
                   · exact Or.inl h.1
                   · exact Or.inr h)
  · show Function.update μ' (s+13) _ (s+13) = _
    rw [Function.update_self]
  · show Function.update μ' (s+13) _ (accP+t) = _
    rw [Function.update_of_ne (by omega)]
    exact hm t ht

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP6` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P6 (`complete`): the part

`complete(u,wi,p,s)` appends to the accepted array, for every cover pair whose cover set is
missed, the first eligible candidate. The proof: pure layer `P6Math`, program `P6Code`, rounds
`P6Scan`/`P6Find`/`P6Pair`, pair loop `P6Loop`, body `P6Body`, and this file (clock, unpacking of
the workspace, the part).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-! ## Transport of the context and the word table (the memory below the workspace is kept) -/

theorem h2q3s6t_seg_trans {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l)
    (hμ : ∀ i < l.length, μ' (a+i) = μ (a+i)) : Seg μ' a l := fun i hi => by
  rw [hμ i hi]; exact h i hi

theorem h2q3s6t_span_mono {r r' : Set ℤ} {a l : ℤ} (h : oracleLightDenseSpan r a l) (hr : r ⊆ r') :
    oracleLightDenseSpan r' a l := fun i h1 h2 => hr (h i h1 h2)

theorem h2q3s6t_in_mono {r r' : Set ℤ} {lo hi a l : ℕ} (h : H2Q3SIn r lo hi a l) (hr : r ⊆ r') :
    H2Q3SIn r' lo hi a l := ⟨h.1, h.2.1, h2q3s6t_span_mono h.2.2 hr⟩

theorem h2q3s6t_ctxWords_length (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
    (a b c d e : ℕ) : (h2Q3SCtxWords U A ρ a b c d e).length = h2Q3SCtxW U.L := by
  simp [h2Q3SCtxWords, h2Q3SCtxW]; ring

theorem h2q3s6t_hist_length {n : ℕ} (L : ℕ) (h : Hist n) : (h2Q3HistWords L h).length = L+2 := by
  simp [h2Q3HistWords]

theorem h2q3s6t_cat_length {n : ℕ} (L : ℕ) (l : List (Hist n)) :
    (l.flatMap (h2Q3HistWords L)).length = (L+2)*l.length := by
  induction l with
  | nil => simp
  | cons h t ih =>
    rw [List.flatMap_cons, List.length_append, ih, h2q3s6t_hist_length]
    simp [Nat.mul_succ]; ring

theorem h2q3s6t_ctx_trans {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ μ' : ℕ → ℤ}
    {r r' : Set ℤ} {u top : ℕ} (h : H2Q3SCtxAt U Ac ρ μ r u top) (hμ : ∀ z < top, μ' z = μ z)
    (hr : r ⊆ r') : H2Q3SCtxAt U Ac ρ μ' r' u top := by
  obtain ⟨catJ, catL, s1, i1, s2, i2, dj, s3, i3, dl⟩ := h
  refine ⟨catJ, catL, ?_, h2q3s6t_in_mono i1 hr, ?_, h2q3s6t_in_mono i2 hr, dj, ?_,
    h2q3s6t_in_mono i3 hr, dl⟩
  · refine h2q3s6t_seg_trans s1 fun i hi => hμ _ ?_
    rw [h2q3s6t_ctxWords_length] at hi; have := i1.2.1; omega
  · refine h2q3s6t_seg_trans s2 fun i hi => hμ _ ?_
    rw [h2q3s6t_cat_length] at hi; have := i2.2.1; omega
  · refine h2q3s6t_seg_trans s3 fun i hi => hμ _ ?_
    rw [h2q3s6t_cat_length] at hi; have := i3.2.1; omega

theorem h2q3s6t_wi_trans {U : UnitSpec} {Ac : UnitAct U} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {wi : ℕ}
    (h : H2Q3SWiAt U Ac μ r wi) (hμ : ∀ z < wi+5^U.n*(U.L+3), μ' z = μ z) (hr : r ⊆ r') :
    H2Q3SWiAt U Ac μ' r' wi := by
  intro q
  obtain ⟨h1, h2⟩ := h q
  have hq := h2q3s6_code_lt q
  have hlen : (h2Q3SWiWords U Ac q).length = U.L+3 := by simp [h2Q3SWiWords]
  refine ⟨h2q3s6t_seg_trans h1 fun i hi => hμ _ ?_, h2q3s6t_span_mono h2 hr⟩
  rw [hlen] at hi
  have : (h2Q3WordCode q+1)*(U.L+3) ≤ 5^U.n*(U.L+3) := Nat.mul_le_mul_right _ hq
  nlinarith

/-! ## The clock -/

theorem s6_clock (E np Tc Z c2 : ℕ) (hE : 1 ≤ E) (hnp : np ≤ E*E) (hZ : 2 ≤ Z) (hTc : Tc = c2*Z) :
    np*((2*E*(Tc+40)+10)+(E*(Tc+130)+10)+130)+100 ≤ (3*c2+300)*(Z*(E*E*E)) := by
  subst hTc
  obtain ⟨W, hW⟩ : ∃ W, W = c2*Z := ⟨_, rfl⟩
  rw [← hW]
  have hB : (2*E*(W+40)+10)+(E*(W+130)+10)+130 ≤ E*(3*W+360) := by
    have e : (2*E*(W+40)+10)+(E*(W+130)+10)+130 = 3*(E*W)+210*E+150 := by ring
    have e' : E*(3*W+360) = 3*(E*W)+360*E := by ring
    omega
  have h1 : np*((2*E*(W+40)+10)+(E*(W+130)+10)+130) ≤ (E*E)*(E*(3*W+360)) :=
    Nat.mul_le_mul hnp hB
  obtain ⟨G, hG⟩ : ∃ G, G = E*E*E := ⟨_, rfl⟩
  have hG1 : 1 ≤ G := by rw [hG]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hZG : 2*G ≤ Z*G := Nat.mul_le_mul_right G hZ
  have e1 : (E*E)*(E*(3*W+360)) = 3*(W*G) + 360*G := by rw [hG]; ring
  have e2 : (3*c2+300)*(Z*G) = 3*(W*G) + 300*(Z*G) := by rw [hW]; ring
  rw [← hG, e2]
  rw [e1] at h1
  generalize np * ((2*E*(W+40)+10)+(E*(W+130)+10)+130) = X at h1 ⊢
  generalize W*G = Y at h1 ⊢
  generalize Z*G = Y2 at hZG ⊢
  omega

/-! ## Reading the pair array -/

theorem s6_flat_get {α : Type} (l : List α) (f g : α → ℤ) (i : ℕ) (hi : i < l.length) :
    (l.flatMap fun x => [f x, g x])[2*i]? = some (f l[i]) ∧
    (l.flatMap fun x => [f x, g x])[2*i+1]? = some (g l[i]) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero => simp
    | succ k =>
      obtain ⟨h1, h2⟩ := ih k (by simpa using hi)
      have e : 2*(k+1) = 2 + 2*k := by ring
      have e' : 2*(k+1)+1 = 2 + (2*k+1) := by ring
      refine ⟨?_, ?_⟩
      · rw [e, List.getElem?_append_right (by simp)]
        simpa using h1
      · rw [e', List.getElem?_append_right (by simp)]
        simpa using h2

theorem s6_seg_get {μ : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l) {j : ℕ} {v : ℤ}
    (hj : l[j]? = some v) : μ (a+j) = v := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact h j hlt

/-! ## The specification -/

theorem h2q3s6_spec (c2 : ℕ) (A : H2Q3SAddr) (P : Program) (hneed : H2Q3SPredSpec c2 A P)
    (hP : P[A.complete]? = some (h2q3s6Body A.elig)) : H2Q3SCompleteSpec (3*c2+300) A P := by
  intro lim d U Ac ρ μ r u top wi s p S hlim hctx hbnd hwi htop hws hcells hSlen hW
  refine ⟨_, hP, ?_⟩
  obtain ⟨candP, covP, rteP, hitP, crP, kxP, krP, rxP, rrP, accP, hH, hHi, c3, c4, c5, c6, c7, c8,
    c9, c10, c11, c12, sC, iC, sP, iP, sR, iR, sHt, iHt, sCr, iCr, sKx, iKx, sKr, iKr, sRx, iRx,
    sRr, iRr, sA, iA, hend⟩ := hW
  have hS : Std lim := hlim.1
  have hdep : d + 3 ≤ lim.depth := hlim.2.1
  set xs := Ac.cands ρ p with hxs
  set pairs := h2Q3SCovPairs Ac ρ p with hpairs
  set cv : Word U.n → Word U.n → Word U.n → Bool :=
    fun q b ω => decide (Ac.Eligible p q (Ac.rawKey p b).1 ω) with hcv
  have hn5 : 1 ≤ 5^U.n := Nat.one_le_pow _ _ (by norm_num)
  -- the header
  have hh0 : μ s = candP := by simpa using hH 0 (by simp)
  have hh1 : μ (s+1) = xs.length := by simpa using hH 1 (by simp)
  have hh2 : μ (s+2) = covP := by simpa using hH 2 (by simp)
  have hh3 : μ (s+3) = pairs.length := by simpa using hH 3 (by simp)
  have hh12 : μ (s+12) = accP := by simpa using hH 12 (by simp)
  have hh13 : μ (s+13) = S.reverse.length := by simpa using hH 13 (by simp)
  have hhl : ∀ c, c ≤ 13 → ((s+c : ℕ) : ℤ) ∈ r := fun c hc => by
    have := hHi.2.2 (c : ℤ) (by positivity) (by push_cast; omega)
    exact_mod_cast this
  -- candidates, pairs, accepted words
  have hcm : ∀ j (hj : j < xs.length), μ (candP+j) = h2Q3SC xs[j] := fun j hj => by
    have := sC j (by simpa using hj)
    rw [List.getElem_map] at this
    exact this
  have hcl : ∀ j < xs.length, ((candP+j : ℕ) : ℤ) ∈ r := fun j hj => by
    have := iC.2.2 (j : ℤ) (by positivity) (by exact_mod_cast hj)
    exact_mod_cast this
  have hpq : ∀ i (hi : i < pairs.length), μ (covP+2*i) = h2Q3SC pairs[i].1 := fun i hi =>
    s6_seg_get sP (s6_flat_get pairs (fun qb => h2Q3SC qb.1) (fun qb => h2Q3SC qb.2) i hi).1
  have hpb : ∀ i (hi : i < pairs.length), μ (covP+2*i+1) = h2Q3SC pairs[i].2 := fun i hi =>
    s6_seg_get sP (s6_flat_get pairs (fun qb => h2Q3SC qb.1) (fun qb => h2Q3SC qb.2) i hi).2
  have hpl : ∀ i < pairs.length, ((covP+2*i : ℕ) : ℤ) ∈ r ∧ ((covP+2*i+1 : ℕ) : ℤ) ∈ r := fun i hi => by
    have h1 := iP.2.2 ((2*i : ℕ) : ℤ) (by positivity) (by push_cast; omega)
    have h2 := iP.2.2 ((2*i+1 : ℕ) : ℤ) (by positivity) (by push_cast; omega)
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hT0m : ∀ t (ht : t < S.reverse.length), μ (accP+t) = h2Q3SC S.reverse[t] := fun t ht => by
    have := sA t (by simpa using ht)
    rw [List.getElem_map] at this
    exact this
  have hT0l : ∀ t < S.reverse.length, ((accP+t : ℕ) : ℤ) ∈ r := fun t ht => by
    have := iA.2.2 (t : ℤ) (by positivity) (by simpa using ht)
    exact_mod_cast this
  -- the predicates
  have hel : ∀ μ' r', (∀ z, z < accP → μ' z = μ z) → r ⊆ r' → ∀ q b ω : Word U.n,
      IMeets lim P A.elig (d+1) [(u : ℤ),(wi : ℤ),(p.val : ℤ),h2Q3SC q,h2Q3SC b,h2Q3SC ω] μ' r'
        (c2*((U.n+1)*(U.L+2)))
        (fun ret μ'' r'' => ret = (if cv q b ω then 1 else 0) ∧ μ'' = μ' ∧ r' ⊆ r'') := by
    intro μ' r' hz hr q b ω
    have hlim' : H2Q3SUnitLim U lim (d+1) 2 := ⟨hlim.1, by omega, hlim.2.2⟩
    have hctx' := h2q3s6t_ctx_trans hctx (fun z hz' => hz z (by omega)) hr
    have hwi' := h2q3s6t_wi_trans hwi (fun z hz' => hz z (by omega)) hr
    have := ((hneed lim (d+1) U Ac ρ μ' r' u top wi hlim' hctx' hbnd hwi' htop
      (by omega)).2.2.1 p q b ω)
    refine this.mono le_rfl ?_
    rintro ret μ'' r'' ⟨h1, h2, h3⟩
    exact ⟨by rw [h1]; simp [hcv], h2, h3⟩
  -- sizes
  have hxsE : xs.length ≤ 5^U.n := h2q3s6_cands_len Ac ρ p
  have hpairsE : pairs.length ≤ 5^U.n * 5^U.n := by
    have := h2q3s6_covPairs_len Ac ρ p
    calc pairs.length ≤ 25^U.n := this
      _ = 5^U.n * 5^U.n := by rw [← mul_pow]; norm_num
  have hT0len : S.reverse.length ≤ xs.length := by simpa using hSlen
  have hZ : 2 ≤ (U.n+1)*(U.L+2) := by
    have := Nat.mul_le_mul (show 1 ≤ U.n+1 by omega) (show 2 ≤ U.L+2 by omega)
    simpa using this
  obtain ⟨E, hE⟩ : ∃ E, E = 5^U.n := ⟨_, rfl⟩
  rw [← hE] at hxsE hpairsE hn5
  have hbody := s6BodyIEnds (lim := lim) (P := P) (d := d) (el := A.elig)
    (Tc := c2*((U.n+1)*(U.L+2))) (u := u) (wi := wi) (p := p.val) (s := s) (accP := accP)
    (candP := candP) (covP := covP) (μ := μ) (r := r) hS (by omega) S.reverse xs pairs cv
    hh0 hh1 hh2 hh3 hh12 hh13 hhl c3 hT0len (by omega) (by omega) (by omega) hcm hcl hpq hpb hpl
    hT0m hT0l hel (TA := 2*E*(c2*((U.n+1)*(U.L+2))+40)+10)
    (TB := E*(c2*((U.n+1)*(U.L+2))+130)+10)
    (by
      have : (S.reverse.length + xs.length) ≤ 2*E := by omega
      have := Nat.mul_le_mul_right (c2*((U.n+1)*(U.L+2))+40) this
      omega)
    (by
      have := Nat.mul_le_mul_right (c2*((U.n+1)*(U.L+2))+130) hxsE
      omega)
  refine hbody.mono ?_ ?_
  · have hc := s6_clock E pairs.length (c2*((U.n+1)*(U.L+2))) ((U.n+1)*(U.L+2)) c2 hn5 hpairsE hZ rfl
    have h125 : 125^U.n = E*E*E := by
      rw [hE, ← mul_pow, ← mul_pow]; norm_num
    rw [h125]
    exact hc
  · rintro σ' r' ⟨hz, h13, harr, hr, h13l, harl⟩
    have hTfin : s6Acc xs cv pairs S.reverse pairs.length =
        (Greedy.complete (Ac.coverList ρ p) xs S).reverse := by
      unfold s6Acc
      rw [List.take_length, h2Q3S_coverList_eq]
      exact (h2q3s6_complete_eq xs (fun qb => h2Q3SCovSet Ac p qb) pairs S).symm
    have hlenF := s6Acc_len_pairs xs cv pairs S.reverse pairs.length
    rw [hTfin] at h13 harr harl hlenF
    refine ⟨?_, hr, accP, ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases hb with hb | hb
      · exact hz b (Or.inl ⟨by omega, by omega⟩)
      · exact hz b (Or.inr (by omega))
    · rw [hz (s+12) (Or.inl ⟨by omega, by omega⟩), hh12]
    · exact h13
    · exact h2q3s6t_span_mono hHi.2.2 hr
    · intro i hi
      rw [List.getElem_map]
      exact harr i (by simpa using hi)
    · refine ⟨by omega, by omega, fun i h1 h2 => ?_⟩
      obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le h1
      have := harl t (by exact_mod_cast h2)
      exact_mod_cast this

/-! ## The part -/

/-- The part: a one-procedure library, calling the eligibility predicate. -/
def h2q3s6Part (c2 : ℕ) : H2Q3SPart 1 (fun A _ => A.complete)
    (fun A P => H2Q3SPredSpec c2 A P) (H2Q3SCompleteSpec (3*c2+300)) where
  lib := fun A => [h2q3s6Body A.elig]
  len := 1
  hlen := fun _ => rfl
  ent := fun _ => 0
  spec := by
    intro A P base hown hinst hneed
    have hA : A.complete = base := by simpa using hown 0
    have hP : P[A.complete]? = some (h2q3s6Body A.elig) := by
      rw [hA]
      have := hinst 0 (by simp)
      simpa using this
    exact h2q3s6_spec c2 A P hneed hP

/-- (P6, S) Cover completion. -/
theorem h2Q3S_p6_complete_done : type_of% @h2Q3S_p6_complete :=
  fun c2 => ⟨3*c2+300, ⟨h2q3s6Part c2⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3S_p6_complete_done

end

/-! ### merged from `FrontierH2_Q3_SamplesFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `samples`: the final wiring

`frontierH2Q3O_samples_final` is `frontierH2Q3O_samples_done` with every part stub replaced by its
proved `_done` version.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The kit from the proved parts. -/
theorem h2Q3SF_kit (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) :
    Nonempty (H2Q3SKit C Q ps) := by
  obtain ⟨c1, ⟨X1⟩⟩ := h2Q3S_p1_rank_done
  obtain ⟨c2a, ⟨X2a⟩⟩ := h2Q3S_p2a_wi_done
  obtain ⟨c2b, ⟨X2b⟩⟩ := h2Q3S_p2b_pred_done
  obtain ⟨c3, ⟨X3⟩⟩ := h2Q3S_p3_num_done
  obtain ⟨c3b, ⟨X3b⟩⟩ := h2Q3S_p3b_consts_done
  obtain ⟨c4, ⟨X4⟩⟩ := h2Q3S_p4_sets_done c1 c2b
  obtain ⟨c5, ⟨X5⟩⟩ := h2Q3S_p5_greedy_done c2b c3
  obtain ⟨c6, ⟨X6⟩⟩ := h2Q3S_p6_complete_done c2b
  obtain ⟨c7a, ⟨X7a⟩⟩ := h2Q3S_p7a_class_done C c3b
  obtain ⟨c7b, ⟨X7b⟩⟩ := h2Q3S_p7b_unitRun_done c2a c4 c5 c6
  obtain ⟨c7c, ⟨X7c⟩⟩ := h2Q3S_p7c_driver_done C Q ps c7a c7b
  exact ⟨⟨c1,c2a,c2b,c3,c3b,c4,c5,c6,c7a,c7b,c7c,X1,X2a,X2b,X3,X3b,X4,X5,X6,X7a,X7b,X7c⟩⟩

/-- **The samples stage**, with no stubs. -/
theorem frontierH2Q3O_samples_final : type_of% @frontierH2Q3O_samples :=
  fun C ps M ε F hε hε1 hFε => by
  obtain ⟨KS, N₀, hcost⟩ := h2Q3S_cost_done C ε F hε hε1 hFε
  obtain ⟨s, k, hcap⟩ := h2Q3S_caps_done C
  refine ⟨0, fun Q Nb hQF _ => ?_⟩
  obtain ⟨K⟩ := h2Q3SF_kit C Q ps
  exact ⟨h2Q3SStage C Q Nb M ε ps F hQF K KS N₀ (s+h2Q3SOwnW C) k hcost
    (h2Q3S_caps_own C s k hcap)⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3O_samples_final

end

/-! ### merged from `FrontierL2_Build_BKVecMathMass` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec cells, math: the mass bound
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- A job's `B` panel pays for its columns times `inner+1`. -/
theorem l2bkv_job_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} [NeZero (outer x hp)]
    {hW : l2Win x hp ≤ outer x hp} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} (hG : L2WPlanGood x hp hn source plan hW D)
    (j : Fin D.length) :
    D[j].cols.length*(l2wInner x hp hW D[j].grp+1) ≤ l2wPanelWork D[j] := by
  obtain ⟨hd,-,-,-,hc⟩ := hG.2.2.1 j
  have hI : l2wInner x hp hW D[j].grp ≤ l2wAction.inner^D[j].depth := by
    rw [hd]
    refine (Nat.le_pow_clog (b := l2wAction.inner) l2wp_inner_two _).trans ?_
    unfold l2wDepth
    exact Nat.pow_le_pow_right (by have := l2wp_inner_two; omega) (le_max_right _ _)
  have h1 : D[j].cols.length*l2wInner x hp hW D[j].grp ≤ (l2wAction.inner*l2wAction.cols)^D[j].depth := by
    rw [mul_pow]
    calc _ ≤ l2wAction.cols^D[j].depth*l2wAction.inner^D[j].depth :=
          Nat.mul_le_mul hc hI
      _ = _ := Nat.mul_comm _ _
  unfold l2wPanelWork
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem l2bkv_mass {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {mem : ℕ → ℤ} {live : Set ℤ}
    {e₀ d₁ f₁ m dk rk : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    (hOut : L2WPlanOut x hp hn source plan D) (hDir : L2WBDirAt D mem live d₁ e₀ f₁)
    (hSeg : Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)]) :
    ∑ i ∈ Finset.range m, (l2wbvInnerAt x hp mem dk i+1) ≤ (D.map l2wPanelWork).sum := by
  obtain ⟨hex,hinj⟩ := l2bkv_dir hDir hSeg
  rcases hOut with ⟨-,hD⟩ | ⟨hne,hW,hG⟩
  · subst hD
    have : m = 0 := by
      by_contra h
      obtain ⟨jw,-⟩ := hex 0 (by omega)
      exact jw.elim0
    subst this
    simp
  · classical
    have hex' : ∀ i : Fin m, ∃ (jw : Fin D.length) (vw : ℕ), vw < D[jw].cols.length ∧
        Seg mem (dk+15*i.val) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) :=
      fun i => hex i.val i.isLt
    choose J V hV hS using hex'
    have hin : ∀ i : Fin m, l2wbvInnerAt x hp mem dk i.val = l2wInner x hp hW D[J i].grp := by
      intro i
      obtain ⟨-,-,-,-,-,-,h7,-⟩ := l2bkv_words (hS i)
      unfold l2wbvInnerAt
      rw [h7, Int.toNat_natCast, l2wInner_eq_bv hW]
    let φ : Fin m → (Σ j : Fin D.length, ℕ) := fun i => ⟨J i, V i⟩
    have hφ : Function.Injective φ := by
      intro i i' h
      have h1 : J i = J i' := congrArg Sigma.fst h
      have h2 : V i = V i' := by
        have := h
        simp only [φ, Sigma.mk.injEq] at this
        obtain ⟨-,h3⟩ := this
        exact eq_of_heq h3
      have := hinj i.val i.isLt i'.val i'.isLt (J i) (J i') (V i) (V i') (hS i) (hS i')
        (by rw [h1, h2])
      exact Fin.ext this
    set S : Finset (Σ j : Fin D.length, ℕ) :=
      Finset.univ.sigma (fun j : Fin D.length => Finset.range D[j].cols.length) with hSdef
    have hsub : Finset.univ.image φ ⊆ S := by
      intro σ hσ
      obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hσ
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (hV i)⟩
    rw [Finset.sum_range]
    calc ∑ i : Fin m, (l2wbvInnerAt x hp mem dk i.val+1)
        = ∑ i : Fin m, (l2wInner x hp hW D[(φ i).1].grp+1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hin i]
      _ = ∑ σ ∈ Finset.univ.image φ, (l2wInner x hp hW D[σ.1].grp+1) := by
          rw [Finset.sum_image (fun a _ b _ h => hφ h)]
      _ ≤ ∑ σ ∈ S, (l2wInner x hp hW D[σ.1].grp+1) :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ j : Fin D.length, D[j].cols.length*(l2wInner x hp hW D[j].grp+1) := by
          rw [hSdef, Finset.sum_sigma]
          refine Finset.sum_congr rfl fun j _ => ?_
          change ∑ _s ∈ Finset.range D[j].cols.length, (l2wInner x hp hW D[j].grp+1) = _
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ j : Fin D.length, l2wPanelWork D[j] :=
          Finset.sum_le_sum fun j _ => l2bkv_job_le hG j
      _ = (D.map l2wPanelWork).sum := (l2wp_sum_map D _).symm

theorem frontierL2WBV_mass_done : type_of% @frontierL2WBV_mass := by
  intro x _ hp hn source plan mem live e₀ d₁ f₁ m dk rk D hOut hDir hSeg
  have := l2bkv_mass hOut hDir hSeg
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecMathSpace` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec cells, math: the space bound
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem frontierL2WBV_space_done : type_of% @frontierL2WBV_space := by
  intro pairC
  obtain ⟨s,k,hsk⟩ := l2wb_sizePoly_done pairC
  refine ⟨2*s+2,2*k,fun x _ hp hn source plan mem live e₀ d₁ f₁ m dk rk D hGood hOut hDir hSeg => ?_⟩
  have hmass := l2bkv_mass hOut hDir hSeg
  have hsum : ∑ i ∈ Finset.range m, (l2wbvInnerAt x hp mem dk i+1) =
      m+∑ i ∈ Finset.range m, l2wbvInnerAt x hp mem dk i := by
    rw [Finset.sum_add_distrib]; simp [add_comm]
  rw [← hsum]
  refine hmass.trans ?_
  rcases hOut with ⟨-,hD⟩ | ⟨hne,hW,hG⟩
  · subst hD; simp
  · obtain ⟨h1,h2⟩ := hsk x hp plan hGood
    set B := polyBound s k (foldedScratchOracleTask.pars x) with hB
    have hE : l2wEntries D ≤ B := (l2wp_entries_le hG).trans h1
    have hcr := l2wp_panel_crude hG
    have e : polyBound (2*s+2) (2*k) (foldedScratchOracleTask.pars x) = 4*(B*B) := by
      rw [hB]; unfold polyBound; ring
    rw [e]
    calc (D.map l2wPanelWork).sum
        ≤ l2wEntries D*(2*(l2wAction.rows*l2wAction.inner*l2wAction.cols)^(l2Win x hp+1)+
            2*l2wEntries D) := hcr
      _ ≤ B*(2*B+2*B) := Nat.mul_le_mul hE (by omega)
      _ = 4*(B*B) := by ring

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_WPanelInv` -/

section

/-!
# L2 writer, panel fit (4/4 b): the group inventory (`l2w_inventory`)

A pair `(g, c)` with `c` a column of the group `g` comes from a request `ρ` at a start. So
* `(bandL, bandR, blockL, blockR, run, side, start, slab, degree, copy rank)` ranges over a
  product of size `bands²·good²·runs·2·k·slabs·cut·copies`;
* the opposite axis and `rem` are functions of `(side, copy rank)`, and the key is an anchor of
  the window sites, of which there are at most `2^W·4^{2k-W} = 4^{2k}/2^W`;
* the channel axis is the more used one, so `2·rem ≤ M-|channel|` and
  `inner(g) ≤ ball(W, (M-a)/2·W/k)`;
* the copy ranks biject with `channels × shifts`, and the channels of size `a` number `C(2M,a)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open Classical

noncomputable section

set_option linter.unusedSectionVars false

/-! ## Pure lemmas -/

theorem l2wp_used_sum {M : ℕ} (right : Bool) (ch : Finset (LowRunSite M)) :
    selectorLowChannelAxisUsed right false ch+selectorLowChannelAxisUsed right true ch = ch.card := by
  have hL : (Finset.univ.filter fun i : Fin M => Sum.inl i ∈ ch) = ch.toLeft := by
    ext i; simp [Finset.mem_toLeft]
  have hR : (Finset.univ.filter fun i : Fin M => Sum.inr i ∈ ch) = ch.toRight := by
    ext i; simp [Finset.mem_toRight]
  unfold selectorLowChannelAxisUsed
  cases right
  · simp only [selectorLowCyclicAxis,bne_self_eq_false,Bool.bne_true,Bool.not_false,
      Bool.false_eq_true,if_false,if_true]
    rw [hL,hR,Finset.card_toLeft_add_card_toRight]
  · simp only [selectorLowCyclicAxis,bne_self_eq_false,Bool.bne_false,Bool.false_eq_true,
      if_false,if_true]
    rw [hL,hR,add_comm,Finset.card_toLeft_add_card_toRight]

/-- The more used axis leaves `2·rem ≤ M-a`. -/
theorem l2wp_rem_le {M : ℕ} (right : Bool) (ch : Finset (LowRunSite M)) :
    M/2-selectorLowChannelAxisUsed right (selectorLowCyclicChannelAxis right ch) ch ≤ (M-ch.card)/2 := by
  rw [selectorLowCyclicChannelAxis_used]
  have := l2wp_used_sum right ch
  omega

theorem l2wp_ball_mono {W c c' : ℕ} (h : c ≤ c') : binaryBallVolume W c ≤ binaryBallVolume W c' := by
  rw [binaryBallVolume_eq_sum_choose,binaryBallVolume_eq_sum_choose]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))

theorem l2wp_group_ext {M k : ℕ} {g g' : L2WGroup M k} (h1 : g.bandL = g'.bandL) (h2 : g.bandR = g'.bandR)
    (h3 : g.blockL = g'.blockL) (h4 : g.blockR = g'.blockR) (h5 : g.run = g'.run) (h6 : g.side = g'.side)
    (h7 : g.opp = g'.opp) (h8 : g.rem = g'.rem) (h9 : g.start = g'.start) (h10 : g.key = g'.key) :
    g = g' := by
  cases g; cases g'; simp only at *; subst_vars; rfl

/-! ## Anchors -/

section Anchors

variable {k W : ℕ} [NeZero k] (hW : W ≤ k)

/-- The anchors of the window sites of `(opp, start)`. -/
def l2wpAnch (o : Bool) (st : Fin k) : Finset (Fin k ⊕ Fin k → Bool × Bool) :=
  Finset.univ.image (lowWindowMixedGroupAnchor (fun i => i ∈ selectorLowMixedCyclicSites hW o st))

theorem l2wp_sites_card (o : Bool) (st : Fin k) : (selectorLowMixedCyclicSites hW o st).card = W := by
  unfold selectorLowMixedCyclicSites
  simp

theorem l2wp_anch_card (o : Bool) (st : Fin k) : (l2wpAnch hW o st).card ≤ 4^(2*k)/2^W := by
  unfold l2wpAnch
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ,lowWindowMixedGroup_card,Fintype.card_subtype_compl,Fintype.card_coe,
    l2wp_sites_card,Fintype.card_sum,Fintype.card_fin]
  have hWk : W ≤ k+k := by omega
  have e : 4^(2*k) = 2^W*(2^W*4^(k+k-W)) := by
    rw [← mul_assoc,← mul_pow,show (2*2 : ℕ) = 4 by norm_num,← pow_add,
      show W+(k+k-W) = 2*k by omega]
  rw [e,Nat.mul_div_cancel_left _ (by positivity)]

end Anchors

/-! ## The inventory -/

section Inv

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))}

variable (x hp plan) in
/-- The channel of a copy rank. -/
def l2wpCh (y : ℕ) : Finset (LowRunSite (mid x hp)) :=
  if h : y < l2Copies x hp plan then ((l2Rank x hp plan).symm ⟨y,h⟩).1.val else ∅

theorem l2wp_ch_eq (ρ : L2Req x hp plan) : l2wpCh x hp plan (ρ.1.1%l2Copies x hp plan) = ρ.copy.1.val := by
  unfold l2wpCh
  rw [dif_pos ρ.mod_lt]
  rfl

/-- The geometry of a request lies in the band/block ranges. -/
theorem l2wp_geom_bounds (ρ : L2Req x hp plan) :
    (l2wGeom x hp hn source plan ρ).1 < x.n*oracleUnitSide x.p/
        selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))+1 ∧
    (l2wGeom x hp hn source plan ρ).2.1 < x.n*oracleUnitSide x.p/
        selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))+1 ∧
    (l2wGeom x hp hn source plan ρ).2.2.1 ∈
      (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).image Subtype.val ∧
    (l2wGeom x hp hn source plan ρ).2.2.2 ∈
      (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).image Subtype.val := by
  refine ⟨?_,?_,?_,?_⟩ <;> dsimp only [l2wGeom]
  · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Fin.is_lt _).le)
  · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Fin.is_lt _).le)
  · exact Finset.mem_image.mpr ⟨_,Subtype.property _,rfl⟩
  · exact Finset.mem_image.mpr ⟨_,Subtype.property _,rfl⟩

/-- The facts of a (group, column) pair. -/
theorem l2wp_elem (h : L2WPlanGood x hp hn source plan hW D) {g : L2WGroup (mid x hp) (outer x hp)}
    {c : ℕ × ℕ × ℕ} (hc : c ∈ l2wGroupCols D g) :
    g.bandL < x.n*oracleUnitSide x.p/
        selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))+1 ∧
    g.bandR < x.n*oracleUnitSide x.p/
        selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))+1 ∧
    g.blockL ∈ (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).image Subtype.val ∧
    g.blockR ∈ (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).image Subtype.val ∧
    g.run < runs x hp ∧ c.1 < (x.n+x.s-1)/x.s ∧ c.2.1 < l2Copies x hp plan ∧
    c.2.2 < selectorLowFullFoldCutoff (mid x hp) ∧
    g.opp = selectorLowCyclicChannelAxis g.side (l2wpCh x hp plan c.2.1) ∧
    g.rem = mid x hp/2-selectorLowChannelAxisUsed g.side g.opp (l2wpCh x hp plan c.2.1) ∧
    ∃ hst : g.start < outer x hp, g.key ∈ l2wpAnch hW g.opp ⟨g.start,hst⟩ := by
  obtain ⟨j,hgj,hcj⟩ := l2wp_mem_cols.mp hc
  obtain ⟨b,hb,rfl⟩ := List.mem_iff_getElem.mp hcj
  obtain ⟨ρ,s,-,g1,-,c1⟩ := h.2.1 ⟨j,⟨0,(h.2.2.1 j).2.1⟩,⟨b,hb⟩⟩
  have hg : g = l2wGroupOf x hp hn source plan hW ρ s := hgj.symm.trans g1
  change D[j].cols[b] = ρ.col at c1
  rw [c1,hg]
  have hN := l2wp_N2_pos hn
  obtain ⟨b1,b2,b3,b4⟩ := l2wp_geom_bounds (hn := hn) (source := source) ρ
  have hch := l2wp_ch_eq ρ
  refine ⟨b1,b2,b3,b4,l2wp_run_lt ρ,(Nat.div_lt_iff_lt_mul hN).2 (l2wp_q_lt ρ),ρ.mod_lt,?_,?_,?_,
    s.isLt,?_⟩
  · have h1 := ρ.2.2
    change ρ.1.2.2 < selectorLowFullFoldCutoff (mid x hp)
    unfold l2Active at h1
    omega
  · change l2Opp x hp plan ρ = selectorLowCyclicChannelAxis ρ.1.2.1 (l2wpCh x hp plan (ρ.1.1%l2Copies x hp plan))
    rw [hch]; rfl
  · change l2Rem x hp plan ρ = mid x hp/2-selectorLowChannelAxisUsed ρ.1.2.1 (l2Opp x hp plan ρ)
      (l2wpCh x hp plan (ρ.1.1%l2Copies x hp plan))
    rw [hch]; rfl
  · exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩

theorem l2wp_inner_le_ball (h : L2WPlanGood x hp hn source plan hW D) {g : L2WGroup (mid x hp) (outer x hp)}
    {c : ℕ × ℕ × ℕ} (hc : c ∈ l2wGroupCols D g) :
    l2wInner x hp hW g ≤ binaryBallVolume (l2Win x hp)
      ((mid x hp-(l2wpCh x hp plan c.2.1).card)/2*l2Win x hp/outer x hp) := by
  obtain ⟨-,-,-,-,-,-,-,-,ho,hr,-⟩ := l2wp_elem h hc
  rw [l2wp_inner_eq,← binaryBallVolume_eq_sum_choose]
  apply l2wp_ball_mono
  unfold l2wCapOf
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_right
  rw [hr,ho]
  exact l2wp_rem_le _ _

variable (x hp plan) in
/-- The copy ranks: `channels × shifts`, the channels of size `a` number `C(2M,a)`. -/
theorem l2wp_copy_sum (f : ℕ → ℝ) :
    ∑ y ∈ Finset.range (l2Copies x hp plan), f (l2wpCh x hp plan y).card =
      ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℝ)*
        ∑ a ∈ Finset.range (selectorLowFullFoldCutoff (mid x hp)), ((2*mid x hp).choose a : ℝ)*f a := by
  set M := mid x hp
  set cut := selectorLowFullFoldCutoff M
  have h1 : ∑ y ∈ Finset.range (l2Copies x hp plan), f (l2wpCh x hp plan y).card =
      ∑ z : ↥(lowRunChannels M cut) × Fin plan.shiftsL.length × Fin plan.shiftsR.length,
        f z.1.val.card := by
    rw [Finset.sum_range]
    apply Fintype.sum_equiv (l2Rank x hp plan).symm
    intro y
    unfold l2wpCh
    split_ifs with hy
    · rfl
    · exact absurd y.isLt hy
  have h2 : ∑ ch : ↥(lowRunChannels M cut), f ch.val.card =
      ∑ a ∈ Finset.range cut, ((2*M).choose a : ℝ)*f a := by
    rw [Fintype.sum_equiv (selectorLowGradedChannel M cut).symm _
      (fun t : (Σ j : Fin cut, Fin ((Fintype.card (LowRunSite M)).choose j.val)) => f t.1.val)
      (fun ch => by
        conv_lhs => rw [← (selectorLowGradedChannel M cut).apply_symm_apply ch]
        rw [selectorLowGradedChannel_card])]
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun a => ((Fintype.card (LowRunSite M)).choose a : ℝ)*f a)]
    simp only [LowRunSite,Fintype.card_sum,Fintype.card_fin,two_mul]
  rw [h1,Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  rw [← Finset.mul_sum,h2]

theorem l2wp_inventory (h : L2WPlanGood x hp hn source plan hW D) (e : ℝ) (he : 0 ≤ e) :
    ∑ g ∈ l2wGroupsOf D, ((l2wGroupCols D g).card : ℝ)*(l2wInner x hp hW g : ℝ)^e ≤
      l2wStartupCount x hp plan e := by
  set good := selectorPhysicalGoodCatalog (mid x hp) (outer x hp)
  set bands := x.n*oracleUnitSide x.p/selectorPhysicalBandWidth good+1
  set G := good.image Subtype.val
  set slabs := (x.n+x.s-1)/x.s
  set cut := selectorLowFullFoldCutoff (mid x hp)
  set cp := l2Copies x hp plan
  set Kd := 4^(2*(outer x hp))/2^(l2Win x hp)
  set F : ℕ → ℝ := fun y => (binaryBallVolume (l2Win x hp) ((mid x hp-(l2wpCh x hp plan y).card)/2*(l2Win x hp)/(outer x hp)) : ℝ)^e with hF
  set S := (l2wGroupsOf D).sigma fun g => l2wGroupCols D g
  set X := Finset.range bands ×ˢ Finset.range bands ×ˢ G ×ˢ G ×ˢ Finset.range (runs x hp) ×ˢ
    (Finset.univ : Finset Bool) ×ˢ Finset.range (outer x hp) ×ˢ Finset.range slabs ×ˢ Finset.range cut
  set U := X ×ˢ Finset.range cp
  let π : (Σ _ : L2WGroup (mid x hp) (outer x hp), ℕ × ℕ × ℕ) → _ := fun s =>
    ((s.1.bandL,s.1.bandR,s.1.blockL,s.1.blockR,s.1.run,s.1.side,s.1.start,s.2.1,s.2.2.2),s.2.2.1)
  have hS : ∀ s ∈ S, s.2 ∈ l2wGroupCols D s.1 := fun s hs => (Finset.mem_sigma.mp hs).2
  have hLHS : ∑ g ∈ l2wGroupsOf D, ((l2wGroupCols D g).card : ℝ)*(l2wInner x hp hW g : ℝ)^e =
      ∑ s ∈ S, (l2wInner x hp hW s.1 : ℝ)^e := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Finset.sum_const,nsmul_eq_mul]
  have hmaps : ∀ s ∈ S, π s ∈ U := by
    intro s hs
    obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,-,-,hst,-⟩ := l2wp_elem h (hS s hs)
    simp only [π,U,X,Finset.mem_product,Finset.mem_range,Finset.mem_univ,true_and]
    exact ⟨⟨b1,b2,b3,b4,b5,hst,b6,b8⟩,b7⟩
  have hw : ∀ s ∈ S, (l2wInner x hp hW s.1 : ℝ)^e ≤ F s.2.2.1 := by
    intro s hs
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast l2wp_inner_le_ball h (hS s hs)) he
  have hfib : ∀ t ∈ U, ∑ s ∈ S.filter (fun s => π s = t), (l2wInner x hp hW s.1 : ℝ)^e ≤
      (Kd : ℝ)*F t.2 := by
    intro t _
    set fib := S.filter (fun s => π s = t)
    have hcard : fib.card ≤ Kd := by
      rcases fib.eq_empty_or_nonempty with he0|⟨s0,hs0⟩
      · rw [he0]; exact Nat.zero_le _
      obtain ⟨hs0S,hs0t⟩ := Finset.mem_filter.mp hs0
      obtain ⟨-,-,-,-,-,-,-,-,ho0,-,hst0,-⟩ := l2wp_elem h (hS s0 hs0S)
      have hsame : ∀ s ∈ fib, π s = π s0 ∧ s.1.opp = s0.1.opp ∧ s.1.rem = s0.1.rem := by
        intro s hs
        obtain ⟨hsS,hst⟩ := Finset.mem_filter.mp hs
        have hπ : π s = π s0 := hst.trans hs0t.symm
        obtain ⟨-,-,-,-,-,-,-,-,ho,hr,-⟩ := l2wp_elem h (hS s hsS)
        obtain ⟨-,-,-,-,-,-,-,-,-,hr0,-⟩ := l2wp_elem h (hS s0 hs0S)
        simp only [π,Prod.mk.injEq] at hπ
        obtain ⟨⟨-,-,-,-,-,h6,-,-,-⟩,h10⟩ := hπ
        have hopp : s.1.opp = s0.1.opp := by rw [ho,ho0,h6,h10]
        refine ⟨hst.trans hs0t.symm,hopp,?_⟩
        rw [hr,hr0,hopp,h6,h10]
      have hsub : fib.image (fun s => s.1.key) ⊆ l2wpAnch hW s0.1.opp ⟨s0.1.start,hst0⟩ := by
        intro key hkey
        obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hkey
        obtain ⟨hsS,-⟩ := Finset.mem_filter.mp hs
        obtain ⟨-,-,-,-,-,-,-,-,-,-,hst,hkey'⟩ := l2wp_elem h (hS s hsS)
        obtain ⟨hπ,hopp,-⟩ := hsame s hs
        simp only [π,Prod.mk.injEq] at hπ
        have hstart : s.1.start = s0.1.start := hπ.1.2.2.2.2.2.2.1
        have e1 : (⟨s.1.start,hst⟩ : Fin (outer x hp)) = ⟨s0.1.start,hst0⟩ := Fin.ext hstart
        rw [← e1,← hopp]
        exact hkey'
      have hinj : Set.InjOn (fun s : (Σ _ : L2WGroup (mid x hp) (outer x hp), ℕ × ℕ × ℕ) => s.1.key) fib := by
        intro s hs s' hs' hkk
        obtain ⟨hπ,hopp,hrem⟩ := hsame s hs
        obtain ⟨hπ',hopp',hrem'⟩ := hsame s' hs'
        have hπ2 := hπ.trans hπ'.symm
        simp only [π,Prod.mk.injEq] at hπ2
        obtain ⟨⟨h1,h2,h3,h4,h5,h6,h9,c1,c3⟩,c2⟩ := hπ2
        obtain ⟨g,c⟩ := s
        obtain ⟨g',c'⟩ := s'
        have hg : g = g' := l2wp_group_ext h1 h2 h3 h4 h5 h6 (hopp.trans hopp'.symm)
          (hrem.trans hrem'.symm) h9 hkk
        have hc : c = c' := Prod.ext c1 (Prod.ext c2 c3)
        subst hg; subst hc; rfl
      calc fib.card = (fib.image (fun s => s.1.key)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (l2wpAnch hW s0.1.opp ⟨s0.1.start,hst0⟩).card := Finset.card_le_card hsub
        _ ≤ Kd := l2wp_anch_card hW _ _
    have hF0 : 0 ≤ F t.2 := by simp only [hF]; positivity
    calc ∑ s ∈ fib, (l2wInner x hp hW s.1 : ℝ)^e ≤ ∑ s ∈ fib, F t.2 := by
          apply Finset.sum_le_sum
          intro s hs
          obtain ⟨hsS,hst⟩ := Finset.mem_filter.mp hs
          have : s.2.2.1 = t.2 := by rw [← hst]
          rw [← this]
          exact hw s hsS
      _ = (fib.card : ℝ)*F t.2 := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (Kd : ℝ)*F t.2 := by gcongr
  -- the count
  have hXcard : X.card ≤ bands*bands*good.card*good.card*runs x hp*2*(outer x hp)*slabs*cut := by
    have hG : G.card ≤ good.card := Finset.card_image_le
    simp only [X,Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_bool]
    have := Nat.mul_le_mul hG hG
    calc bands*(bands*(G.card*(G.card*(runs x hp*(2*(outer x hp*(slabs*cut))))))) =
          bands*bands*(G.card*G.card)*runs x hp*2*(outer x hp)*slabs*cut := by ring
      _ ≤ bands*bands*(good.card*good.card)*runs x hp*2*(outer x hp)*slabs*cut := by gcongr
      _ = _ := by ring
  set Sa := ∑ a ∈ Finset.range cut, ((2*(mid x hp)).choose a : ℝ)*
    (binaryBallVolume (l2Win x hp) ((mid x hp-a)/2*(l2Win x hp)/(outer x hp)) : ℝ)^e with hSa
  have hS0 : 0 ≤ Sa := by positivity
  have hcopy : ∑ y ∈ Finset.range cp, F y =
      ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℝ)*Sa :=
    l2wp_copy_sum x hp plan (fun a => (binaryBallVolume (l2Win x hp) ((mid x hp-a)/2*(l2Win x hp)/(outer x hp)) : ℝ)^e)
  have hstart : l2wStartupCount x hp plan e = ((bands*good.card : ℕ) : ℝ)^2*((Kd : ℝ)+1)*
      (slabs : ℝ)*(runs x hp : ℝ)*((4*(outer x hp) : ℕ) : ℝ)*
      ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℝ)*(cut : ℝ)*Sa := rfl
  rw [hLHS,← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ t ∈ U, ∑ s ∈ S.filter (fun s => π s = t), (l2wInner x hp hW s.1 : ℝ)^e
      ≤ ∑ t ∈ U, (Kd : ℝ)*F t.2 := Finset.sum_le_sum hfib
    _ = (X.card : ℝ)*((Kd : ℝ)*(((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℝ)*Sa)) := by
        have hin : ∀ x1 ∈ X, ∑ y ∈ Finset.range cp, (Kd : ℝ)*F (x1,y).2 =
            (Kd : ℝ)*(((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℝ)*Sa) := fun _ _ => by
          rw [← Finset.mul_sum]; exact congrArg _ hcopy
        rw [Finset.sum_product,Finset.sum_congr rfl hin,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((bands*bands*good.card*good.card*runs x hp*2*(outer x hp)*slabs*cut : ℕ) : ℝ)*
          ((Kd : ℝ)*(((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℝ)*Sa)) := by
        gcongr
    _ ≤ l2wStartupCount x hp plan e := by
        rw [hstart]
        generalize runs x hp = R
        push_cast
        have hK : (Kd : ℝ) ≤ (Kd : ℝ)+1 := by linarith
        have hk : (2 : ℝ)*(outer x hp) ≤ 4*(outer x hp) := by
          have : (0 : ℝ) ≤ (outer x hp) := Nat.cast_nonneg _; linarith
        calc (bands : ℝ)*bands*good.card*good.card*R*2*(outer x hp)*slabs*cut*
              (Kd*(((plan.shiftsL.length : ℝ)*plan.shiftsR.length)*Sa)) =
            ((bands : ℝ)*good.card)^2*Kd*slabs*R*(2*(outer x hp))*
              ((plan.shiftsL.length : ℝ)*plan.shiftsR.length)*cut*Sa := by ring
          _ ≤ ((bands : ℝ)*good.card)^2*(Kd+1)*slabs*R*(4*(outer x hp))*
              ((plan.shiftsL.length : ℝ)*plan.shiftsR.length)*cut*Sa := by gcongr

theorem l2w_inventory_done : type_of% @l2w_inventory := by
  intro x _ hp hn source plan _ hW D h e he
  exact l2wp_inventory h e he

end Inv

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2w_inventory_done

end

/-! ### merged from `FrontierL2_Build_BKVecMathCount` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec cells, math: the bucket count
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The cell of a tuple. -/
def l2bkvCl (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : List ℤ :=
  [(t.1 : ℤ),(t.2.1 : ℤ),(t.2.2.1 : ℤ),(t.2.2.2.1 : ℤ),(t.2.2.2.2.1 : ℤ),(t.2.2.2.2.2.1 : ℤ),
    (t.2.2.2.2.2.2.1 : ℤ),(t.2.2.2.2.2.2.2 : ℤ)]

theorem l2bkvCl_inj : Function.Injective l2bkvCl := by
  rintro ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩ h
  simp only [l2bkvCl, List.cons.injEq, Nat.cast_inj, and_true] at h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  subst h0 h1 h2 h3 h4 h5 h6 h7
  rfl

/-- The box of cells. -/
def l2bkvBox (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) :
    Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (l2bkBands x hp) ×ˢ Finset.range (l2bkBands x hp) ×ˢ
    (((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).image Subtype.val).image siteMask) ×ˢ
    (((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).image Subtype.val).image siteMask) ×ˢ
    Finset.range ((x.n+x.s-1)/x.s) ×ˢ Finset.range (runs x hp) ×ˢ
    Finset.range (plan.shiftsL.length*plan.shiftsR.length) ×ˢ Finset.range 2

theorem l2bkvBox_card_le (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) :
    (l2bkvBox x hp plan).card ≤ l2wbvCellCount x hp plan := by
  have h1 : (((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).image Subtype.val).image
      siteMask).card ≤ (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card :=
    Finset.card_image_le.trans Finset.card_image_le
  unfold l2bkvBox
  simp only [Finset.card_product, Finset.card_range]
  calc _ ≤ l2bkBands x hp*(l2bkBands x hp*((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card*
        ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card*(((x.n+x.s-1)/x.s)*
        (runs x hp*((plan.shiftsL.length*plan.shiftsR.length)*2)))))) := by gcongr
    _ = l2wbvCellCount x hp plan := by unfold l2wbvCellCount l2bkBands; ring

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

/-- Every key of a good plan has its cell in the box. -/
theorem l2bkv_cell_box {mem : ℕ → ℤ} {dk : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    (hG : ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp), L2WPlanGood x hp hn source plan hW D)
    {i : ℕ} {jw : Fin D.length} {vw : ℕ} (hv : vw < D[jw].cols.length)
    (hS : Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)])) :
    ∃ t ∈ l2bkvBox x hp plan,
      l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk i = l2bkvCl t := by
  obtain ⟨hne,hW,hG⟩ := hG
  have hr0 : 0 < D[jw].rows.length := (hG.2.2.1 jw).2.1
  obtain ⟨ρ,s,-,e2,-,e4⟩ := hG.2.1 ⟨jw,(⟨0,hr0⟩,⟨vw,hv⟩)⟩
  dsimp only at e2 e4
  simp only [Fin.getElem_fin] at e2 e4
  obtain ⟨w0,w1,w2,w3,w4,w5,-,w10,w11⟩ := l2bkv_words hS
  rw [List.getD_eq_getElem _ _ hv] at w10 w11
  simp only [Fin.getElem_fin] at w0 w1 w2 w3 w4 w5 w10 w11
  rw [e4] at w10 w11
  simp only [e2] at w0 w1 w2 w3 w4 w5
  simp only [l2wGroupOf] at w0 w1 w2 w3 w4 w5
  have hcp := ρ.copies_pos
  rw [l2bk_copies_eq] at hcp
  have hsh : 0 < plan.shiftsL.length*plan.shiftsR.length :=
    Nat.pos_of_mul_pos_left hcp |> fun h => by
      rcases Nat.eq_zero_or_pos (plan.shiftsL.length*plan.shiftsR.length) with h0|h0
      · rw [h0] at hcp; simp at hcp
      · exact h0
  obtain ⟨b1,b2,b3,b4⟩ := l2wp_geom_bounds (hn := hn) (source := source) ρ
  obtain ⟨c1,c2,c3⟩ := l2bk_col_lt ρ
  have hrun := l2wp_run_lt ρ
  refine ⟨((l2wGeom x hp hn source plan ρ).1,(l2wGeom x hp hn source plan ρ).2.1,
    siteMask (l2wGeom x hp hn source plan ρ).2.2.1,siteMask (l2wGeom x hp hn source plan ρ).2.2.2,
    ρ.col.1,ρ.run,ρ.col.2.1%(plan.shiftsL.length*plan.shiftsR.length),
    if ρ.1.2.1 then 1 else 0),?_,?_⟩
  · unfold l2bkvBox
    simp only [Finset.mem_product, Finset.mem_range]
    refine ⟨b1,b2,Finset.mem_image_of_mem siteMask b3,Finset.mem_image_of_mem siteMask b4,c1,hrun,Nat.mod_lt _ hsh,?_⟩
    split_ifs <;> omega
  · unfold l2wbvCellAt l2bkvCl
    simp only [w0,w1,w2,w3,w4,w5,w10,w11]
    have hrun : ρ.run = ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).2.val := rfl
    rw [← hrun]
    push_cast
    rfl

theorem l2bkv_count {mem : ℕ → ℤ} {live : Set ℤ}
    {e₀ d₁ f₁ m dk rk so e₁ e ns ord sb : ℕ} {π bd : ℕ → ℕ}
    {D : List (L2WJob (mid x hp) (outer x hp))}
    (hOut : L2WPlanOut x hp hn source plan D) (hDir : L2WBDirAt D mem live d₁ e₀ f₁)
    (hSeg : Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)])
    (hB : L2WBVBuckets (plan.shiftsL.length*plan.shiftsR.length) mem live dk m so e₁ e ns ord sb π bd) :
    ns ≤ l2wbvCellCount x hp plan := by
  classical
  obtain ⟨hex,-⟩ := l2bkv_dir hDir hSeg
  obtain ⟨-,-,-,-,-,-,-,-,-,-,hπ,-,-,hbd0,hbdm,hlt,-,hdist⟩ := hB
  -- the bucket starts are below `m`
  have hmono : ∀ d s, s+d ≤ ns → bd s ≤ bd (s+d) := by
    intro d
    induction d with
    | zero => intro s _; exact le_rfl
    | succ d ih =>
      intro s hs
      exact (ih s (by omega)).trans (hlt (s+d) (by omega)).le
  have hbdm' : ∀ s < ns, bd s < m := by
    intro s hs
    have h1 := hmono (ns-(s+1)) (s+1) (by omega)
    have h2 := hlt s hs
    rw [show s+1+(ns-(s+1)) = ns by omega, hbdm] at h1
    omega
  have hG : ∀ s : Fin ns, ∃ t ∈ l2bkvBox x hp plan,
      l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk (π (bd s.val)) = l2bkvCl t := by
    intro s
    have hs := hbdm' s.val s.isLt
    obtain ⟨-,hlt'⟩ := hπ _ hs
    obtain ⟨jw,vw,hv,hS⟩ := hex _ hlt'
    rcases hOut with ⟨-,hD⟩ | hG
    · subst hD; exact jw.elim0
    · exact l2bkv_cell_box hG hv hS
  choose G hGm hGe using hG
  have hinj : Set.InjOn G (Finset.univ : Finset (Fin ns)) := by
    intro s _ s' _ h
    have := hdist s.val s.isLt s'.val s'.isLt (by rw [hGe s, hGe s', h])
    exact Fin.ext this
  have := Finset.card_le_card_of_injOn G (fun s _ => hGm s) hinj
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.trans (l2bkvBox_card_le x hp plan)

theorem frontierL2WBV_count_done : type_of% @frontierL2WBV_count := by
  intro ps x _ hp hn source plan lim gh mem live e₀ d₁ f₁ m dk rk so e₁ e ns ord sb π bd D hLaid hOut hDir hSeg hB
  exact l2bkv_count hOut hDir hSeg hB

#print axioms APSPResearch.Frontier.frontierL2WBV_count_done
#print axioms APSPResearch.Frontier.frontierL2WBV_mass_done
#print axioms APSPResearch.Frontier.frontierL2WBV_space_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterLink` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 writer, B2 outer: a directory key decodes to its cell's raw table (entry part) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

/-- The stored entry of a job column is `l2wbvoVal` of the request's raw table. -/
theorem l2wbvo_entry_eq [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (ρ : L2Req x hp plan) (s : Fin (outer x hp)) (J : L2WJob (mid x hp) (outer x hp)) (vw : ℕ)
    (hvw : vw < J.cols.length) (hr0 : 0 < J.rows.length)
    (e1 : ρ.1 = l2wReqOf x hp plan J.grp J.rows[0] J.cols[vw])
    (e2 : J.grp = l2wGroupOf x hp hn source plan hW ρ s) (e4 : J.cols[vw] = ρ.col)
    (raw : AlignedRawHalf (mid x hp) (outer x hp) → ℤ) (hraw : raw = l2Raw x hp hn source plan ρ) (c : ℕ) :
    l2wBEntry x hp hn source plan hW J c vw =
      l2wbvoVal x hp plan hW J.grp.side raw (J.cols[vw]).2.1 J.grp (J.cols[vw]).2.2 c := by
  have hh0 := l2bk_headD J.rows hr0
  have hcomp := l2bk_compOf_of (hn := hn) (source := source) hW J.grp (J.rows.headD 0) J.cols[vw] ρ
    (by rw [hh0]; exact e1)
  subst hraw
  obtain ⟨g,d,rs,cs⟩ := J
  dsimp only at *
  subst e2
  unfold l2wBEntry l2wbvoVal
  dsimp only
  have hch : l2wbvoChan x hp plan cs[vw].2.1 = ρ.copy.1.val := by
    rw [e4]; unfold l2wbvoChan
    have h1 : ρ.col.2.1 = ρ.1.1%l2Copies x hp plan := rfl
    rw [h1, dif_pos ρ.mod_lt]; rfl
  by_cases hc : c < l2wInner x hp hW (l2wGroupOf x hp hn source plan hW ρ s)
  · rw [dif_pos ⟨hc, hvw⟩, dif_pos hc]
    simp only [selectorLowGroupedDegreeStored, Fin.getElem_fin]
    rw [hcomp, hch]
    rfl
  · rw [dif_neg (fun h => hc h.1), dif_neg hc]

theorem l2wbvo_rank_pair (r : ℕ) (h : r < l2Copies x hp plan)
    (hT : r % (plan.shiftsL.length*plan.shiftsR.length) < plan.shiftsL.length*plan.shiftsR.length) :
    finProdFinEquiv.symm ⟨r % (plan.shiftsL.length*plan.shiftsR.length), hT⟩ =
      (((l2Rank x hp plan).symm ⟨r,h⟩).2.1, ((l2Rank x hp plan).symm ⟨r,h⟩).2.2) := by
  have hr : (l2Rank x hp plan ((l2Rank x hp plan).symm ⟨r,h⟩)).val = r := by
    rw [Equiv.apply_symm_apply]
  generalize (l2Rank x hp plan).symm ⟨r,h⟩ = e at hr ⊢
  obtain ⟨c,l,rr⟩ := e
  obtain ⟨g, hg⟩ : ∃ g : ℕ, (l2Rank x hp plan (c, l, rr)).val =
      (finProdFinEquiv (m := plan.shiftsL.length) (n := plan.shiftsR.length) (l,rr)).val +
        plan.shiftsL.length*plan.shiftsR.length*g := ⟨_, rfl⟩
  have hv := (finProdFinEquiv (m := plan.shiftsL.length) (n := plan.shiftsR.length) (l,rr)).isLt
  have hmod : r % (plan.shiftsL.length*plan.shiftsR.length) =
      (finProdFinEquiv (m := plan.shiftsL.length) (n := plan.shiftsR.length) (l,rr)).val := by
    rw [← hr, hg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  have : finProdFinEquiv.symm ⟨r % (plan.shiftsL.length*plan.shiftsR.length), hT⟩ = (l, rr) := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext hmod
  exact this

theorem l2wbvo_keyWords2 {M k : ℕ} {J : L2WJob M k} {vw jw : ℕ} {mem : ℕ → ℤ} {a : ℕ}
    (hvw : vw < J.cols.length) (hs : Seg mem a (l2wbColKey J vw ++ [(jw : ℤ),(vw : ℤ)])) :
    mem a = (J.grp.bandL : ℤ) ∧ mem (a+1) = (J.grp.bandR : ℤ) ∧
    mem (a+2) = (siteMask J.grp.blockL : ℤ) ∧ mem (a+3) = (siteMask J.grp.blockR : ℤ) ∧
    mem (a+4) = (J.grp.run : ℤ) ∧ mem (a+10) = ((J.cols[vw]).1 : ℤ) := by
  have h0 := hs 0 (by simp [l2wbColKey,l2wGroupWords])
  have h1 := hs 1 (by simp [l2wbColKey,l2wGroupWords])
  have h2 := hs 2 (by simp [l2wbColKey,l2wGroupWords])
  have h3 := hs 3 (by simp [l2wbColKey,l2wGroupWords])
  have h4 := hs 4 (by simp [l2wbColKey,l2wGroupWords])
  have h10 := hs 10 (by simp [l2wbColKey,l2wGroupWords])
  simp only [l2wbColKey,l2wGroupWords,List.getD_eq_getElem _ _ hvw,List.cons_append,List.nil_append,
    List.getElem_cons_succ,List.getElem_cons_zero] at h0 h1 h2 h3 h4 h10
  exact ⟨h0,h1,h2,h3,h4,h10⟩

/-- The cell words of a key decode to the request's raw table. -/
theorem l2wbvo_cell_of (ρ : L2Req x hp plan) (mem : ℕ → ℤ) (dk i : ℕ)
    (k0 : mem (dk+15*i) = ((l2wGeom x hp hn source plan ρ).1 : ℤ))
    (k1 : mem (dk+15*i+1) = ((l2wGeom x hp hn source plan ρ).2.1 : ℤ))
    (k2 : mem (dk+15*i+2) = (siteMask (l2wGeom x hp hn source plan ρ).2.2.1 : ℤ))
    (k3 : mem (dk+15*i+3) = (siteMask (l2wGeom x hp hn source plan ρ).2.2.2 : ℤ))
    (k4 : mem (dk+15*i+4) = (ρ.run : ℤ)) (k5 : mem (dk+15*i+5) = if ρ.1.2.1 then 1 else 0)
    (k10 : mem (dk+15*i+10) = ((ρ.q/(x.n*x.n) : ℕ) : ℤ))
    (k11 : mem (dk+15*i+11) = ((ρ.1.1%l2Copies x hp plan : ℕ) : ℤ)) :
    ∃ hsh : l2wbvShift (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk i) <
        plan.shiftsL.length*plan.shiftsR.length,
      L2WBVBlocks x hp (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk i)
        (l2Ops x hp hn source plan ρ).2.1.1 (l2Ops x hp hn source plan ρ).2.1.2 ∧
      l2wbvCellRaw x hp source plan (l2wbvCellAt (plan.shiftsL.length*plan.shiftsR.length) mem dk i)
        (l2Ops x hp hn source plan ρ).2.1.1 (l2Ops x hp hn source plan ρ).2.1.2 hsh =
        l2Raw x hp hn source plan ρ := by
  set sh := plan.shiftsL.length*plan.shiftsR.length with hsh_def
  have hsh0 : 0 < sh := Nat.mul_pos ρ.copy.2.1.pos ρ.copy.2.2.pos
  have hcw : l2wbvCellAt sh mem dk i = [mem (dk+15*i), mem (dk+15*i+1), mem (dk+15*i+2),
      mem (dk+15*i+3), mem (dk+15*i+10), mem (dk+15*i+4), mem (dk+15*i+11)%(sh : ℤ),
      mem (dk+15*i+5)] := rfl
  have hw6 : (l2wbvCellAt sh mem dk i).getD 6 0 = (((ρ.1.1%l2Copies x hp plan)%sh : ℕ) : ℤ) := by
    rw [hcw]; simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [k11]; push_cast; rfl
  have hshift : l2wbvShift (l2wbvCellAt sh mem dk i) = (ρ.1.1%l2Copies x hp plan)%sh := by
    unfold l2wbvShift; rw [hw6, Int.toNat_natCast]
  have hsh : l2wbvShift (l2wbvCellAt sh mem dk i) < sh := by rw [hshift]; exact Nat.mod_lt _ hsh0
  have hpair : finProdFinEquiv.symm ⟨l2wbvShift (l2wbvCellAt sh mem dk i), hsh⟩ =
      (ρ.copy.2.1, ρ.copy.2.2) := by
    have hT : (ρ.1.1%l2Copies x hp plan)%sh < sh := Nat.mod_lt _ hsh0
    have := l2wbvo_rank_pair (hp := hp) (plan := plan) (ρ.1.1%l2Copies x hp plan) ρ.mod_lt hT
    have key : ∀ n (hn : n < sh), n = (ρ.1.1%l2Copies x hp plan)%sh →
        finProdFinEquiv.symm ⟨n, hn⟩ = (ρ.copy.2.1, ρ.copy.2.2) := by
      intro n hn h; subst h; exact this
    exact key _ _ hshift
  have hw0 : (l2wbvCellAt sh mem dk i).getD 0 0 = ((l2wGeom x hp hn source plan ρ).1 : ℤ) := by
    rw [hcw]; simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [k0]
  have hw1 : (l2wbvCellAt sh mem dk i).getD 1 0 = ((l2wGeom x hp hn source plan ρ).2.1 : ℤ) := by
    rw [hcw]; simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [k1]
  have hw2 : (l2wbvCellAt sh mem dk i).getD 2 0 =
      (siteMask (l2wGeom x hp hn source plan ρ).2.2.1 : ℤ) := by
    rw [hcw]; simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [k2]
  have hw3 : (l2wbvCellAt sh mem dk i).getD 3 0 =
      (siteMask (l2wGeom x hp hn source plan ρ).2.2.2 : ℤ) := by
    rw [hcw]; simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [k3]
  have hw4 : (l2wbvCellAt sh mem dk i).getD 4 0 = ((ρ.q/(x.n*x.n) : ℕ) : ℤ) := by
    rw [hcw]; simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [k10]
  have hw5 : (l2wbvCellAt sh mem dk i).getD 5 0 = (ρ.run : ℤ) := by
    rw [hcw]; simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [k4]
  have hw7 : (l2wbvCellAt sh mem dk i).getD 7 0 = (if ρ.1.2.1 then 1 else 0) := by
    rw [hcw]; simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [k5]
  refine ⟨hsh, ⟨?_, ?_⟩, ?_⟩
  · rw [hw2]; rfl
  · rw [hw3]; rfl
  · unfold l2wbvCellRaw
    have t0 : ((l2wbvCellAt sh mem dk i).getD 0 0).toNat = (l2wGeom x hp hn source plan ρ).1 := by
      rw [hw0, Int.toNat_natCast]
    have t1 : ((l2wbvCellAt sh mem dk i).getD 1 0).toNat = (l2wGeom x hp hn source plan ρ).2.1 := by
      rw [hw1, Int.toNat_natCast]
    have t4 : ((l2wbvCellAt sh mem dk i).getD 4 0).toNat = ρ.q/(x.n*x.n) := by
      rw [hw4, Int.toNat_natCast]
    have t5 : ((l2wbvCellAt sh mem dk i).getD 5 0).toNat = ρ.run := by
      rw [hw5, Int.toNat_natCast]
    rw [l2bk_raw_eq ρ, hpair, hw7, t5, t0, t1, t4, l2wbvo_decide_side]
    exact l2bkRawAt_congr _ (Nat.mul_div_cancel _ (Nat.mul_pos hn hn)) _ _ _ _ _ _ _

/-- The key of a group is its own anchor. -/
theorem l2wbvo_anchor_of [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (ρ : L2Req x hp plan) (s : Fin (outer x hp)) :
    (l2wGroupOf x hp hn source plan hW ρ s).key =
      lowWindowMixedGroupAnchor (l2wInside x hp hW (l2wGroupOf x hp hn source plan hW ρ s))
        (lowWindowMixedGroupKey (l2wInside x hp hW (l2wGroupOf x hp hn source plan hW ρ s))
          (l2wGroupOf x hp hn source plan hW ρ s).key) := by
  have hst : l2wStart x hp (l2wGroupOf x hp hn source plan hW ρ s) = s :=
    Fin.ext (Nat.mod_eq_of_lt s.isLt)
  have key : ∀ t : Fin (outer x hp), t = s →
      lowWindowMixedGroupAnchor (fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) s)
        (lowWindowMixedGroupKey (fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) s)
          (l2Labels x hp hn source plan ρ)) =
      lowWindowMixedGroupAnchor (fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) t)
        (lowWindowMixedGroupKey (fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) t)
          (lowWindowMixedGroupAnchor (fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) s)
            (lowWindowMixedGroupKey (fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) s)
              (l2Labels x hp hn source plan ρ)))) := by
    intro t ht; subst ht
    rw [lowWindowMixedGroupAnchor_key]
  exact key _ hst

/-- The bounds and shape facts of a decoded key. -/
theorem l2wbvo_link_bounds [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (ρ : L2Req x hp plan) (s : Fin (outer x hp)) (J : L2WJob (mid x hp) (outer x hp)) (vw : ℕ)
    (hvw : vw < J.cols.length) (e2 : J.grp = l2wGroupOf x hp hn source plan hW ρ s)
    (e4 : J.cols[vw] = ρ.col) :
    (J.cols[vw]).2.1 < l2Copies x hp plan ∧ J.grp.start < outer x hp ∧
      (J.cols[vw]).2.2 < selectorLowFullFoldCutoff (mid x hp) ∧ J.grp.rem ≤ mid x hp/2 ∧
      l2wKeyCode J.grp.key < 4^(2*outer x hp) ∧ l2wInner x hp hW J.grp ≤ 2^l2Win x hp ∧
      J.grp.opp = l2wbvoOpp x hp plan J.grp.side (J.cols[vw]).2.1 ∧
      J.grp.rem = l2wbvoRem x hp plan J.grp.side (J.cols[vw]).2.1 ∧
      J.grp.key = lowWindowMixedGroupAnchor (l2wInside x hp hW J.grp)
        (lowWindowMixedGroupKey (l2wInside x hp hW J.grp) J.grp.key) := by
  have hc2 : (J.cols[vw]).2.1 = ρ.1.1%l2Copies x hp plan := by rw [e4]; rfl
  have hc3 : (J.cols[vw]).2.2 = ρ.1.2.2 := by rw [e4]; rfl
  have gside : J.grp.side = ρ.1.2.1 := by rw [e2]; rfl
  have gopp : J.grp.opp = l2Opp x hp plan ρ := by rw [e2]; rfl
  have grem : J.grp.rem = l2Rem x hp plan ρ := by rw [e2]; rfl
  have gstart : J.grp.start = s.val := by rw [e2]; rfl
  have hch : l2wbvoChan x hp plan (J.cols[vw]).2.1 = ρ.copy.1.val := by
    rw [hc2]; unfold l2wbvoChan
    rw [dif_pos ρ.mod_lt]; rfl
  have hopp : l2wbvoOpp x hp plan J.grp.side (J.cols[vw]).2.1 = l2Opp x hp plan ρ := by
    unfold l2wbvoOpp l2Opp; rw [hch, gside]
  have hrem : l2wbvoRem x hp plan J.grp.side (J.cols[vw]).2.1 = l2Rem x hp plan ρ := by
    unfold l2wbvoRem l2Rem; rw [hopp, hch, gside]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc2]; exact ρ.mod_lt
  · rw [gstart]; exact s.isLt
  · rw [hc3]; exact lt_of_lt_of_le ρ.2.2 (Nat.sub_le _ _)
  · rw [grem]; exact Nat.sub_le _ _
  · rw [two_mul]; exact l2wKeyCode_lt' _
  · exact l2wp_inner_le (hW := hW) J.grp
  · rw [hopp, gopp]
  · rw [hrem, grem]
  · rw [e2]; exact l2wbvo_anchor_of hW ρ s

theorem frontierL2WBVO_link_done : type_of% @frontierL2WBVO_link := by
  intro x _ hp hn source plan _ hW D hG mem dk i jw vw hvw hs
  have hvw0 := hvw
  have hs0 := hs
  simp only [Fin.getElem_fin] at hvw hs ⊢
  have hr0 : 0 < D[jw.1].rows.length := by
    have := (hG.2.2.1 jw).2.1; simpa only [Fin.getElem_fin] using this
  obtain ⟨ρ,s,e1,e2,e3,e4⟩ := hG.2.1 ⟨jw,(⟨0,hr0⟩,⟨vw,hvw⟩)⟩
  dsimp only at e1 e2 e3 e4
  simp only [Fin.getElem_fin] at e1 e2 e3 e4
  obtain ⟨k5,-,-,-,-,-,-,-⟩ := l2wbvo_keyWords (J := D[jw.1]) hvw hs
  obtain ⟨k0,k1,k2,k3,k4,k10⟩ := l2wbvo_keyWords2 (J := D[jw.1]) hvw hs
  have k11 := (l2wbvo_keyWords (J := D[jw.1]) hvw hs).2.2.2.2.1
  have hc1 : (D[jw.1].cols[vw]).1 = ρ.q/(x.n*x.n) := by rw [e4]; rfl
  have hc2 : (D[jw.1].cols[vw]).2.1 = ρ.1.1%l2Copies x hp plan := by rw [e4]; rfl
  have gbL : D[jw.1].grp.bandL = (l2wGeom x hp hn source plan ρ).1 := by rw [e2]; rfl
  have gbR : D[jw.1].grp.bandR = (l2wGeom x hp hn source plan ρ).2.1 := by rw [e2]; rfl
  have gkL : D[jw.1].grp.blockL = (l2wGeom x hp hn source plan ρ).2.2.1 := by rw [e2]; rfl
  have gkR : D[jw.1].grp.blockR = (l2wGeom x hp hn source plan ρ).2.2.2 := by rw [e2]; rfl
  have grun : D[jw.1].grp.run = ρ.run := by rw [e2]; rfl
  have gside : D[jw.1].grp.side = ρ.1.2.1 := by rw [e2]; rfl
  obtain ⟨hsh, hbl, hraw⟩ := l2wbvo_cell_of (hn := hn) (source := source) ρ mem dk i
    (by rw [k0, gbL]) (by rw [k1, gbR]) (by rw [k2, gkL]) (by rw [k3, gkR]) (by rw [k4, grun])
    (by rw [k5, gside]) (by rw [k10, hc1]) (by rw [k11, hc2])
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := l2wbvo_link_bounds hW ρ s D[jw.1] vw hvw e2 e4
  refine ⟨_, _, hsh, hbl, b1, b2, b3, b4, b5, b6, b7, b8, b9, fun c => ?_⟩
  rw [hraw]
  exact l2wbvo_entry_eq hW ρ s D[jw.1] vw hvw hr0 e1 e2 e4 _ rfl c

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBVO_link_done

end

/-! ### merged from `FrontierL2_Build_BKVecOuterRoot` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 writer, B2 outer: the channel-root coefficients of a raw table are polynomially bounded -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wbvo_raw_abs_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (plan : Plan x hp) (side : Bool) (q run : ℕ) (i : Fin plan.shiftsL.length)
    (j : Fin plan.shiftsR.length) (bandL bandR : ℕ) (blockL blockR : WalshBandBlock (mid x hp) (outer x hp))
    (a : AlignedRawHalf (mid x hp) (outer x hp)) :
    |l2bkRawAt x hp source plan side q run i j bandL bandR blockL blockR a| ≤ evRawB x hp := by
  have key : ∀ w, |(walshRegionalSourceGatedOperands (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
      (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1
      (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).2
      (l2bkBand x hp source q false bandL) (l2bkBand x hp source q true bandR)
      plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j
      ((run : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ))).1 w| ≤ evRawB x hp ∧
    |(walshRegionalSourceGatedOperands (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
      (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1
      (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).2
      (l2bkBand x hp source q false bandL) (l2bkBand x hp source q true bandR)
      plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j
      ((run : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ))).2 w| ≤ evRawB x hp := by
    intro w
    exact ev_gated_layout (oracleUnitPackedLayout x q hp) source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w
  unfold l2bkRawAt
  cases side
  · exact (key _).1
  · exact (key _).2

theorem frontierL2WBVO_rootBound_done : type_of% @frontierL2WBVO_rootBound := by
  intro ps
  obtain ⟨s, k, hpoly⟩ := frontierL2WBV_rawPoly_done
  refine ⟨s+s, k+k, ?_⟩
  intro lim x _ hp source plan gh mem live _ side q run i j bandL bandR blockL blockR ch o deg
  have h1 := ev_root_abs_le side (l2bkRawAt x hp source plan side q run i j bandL bandR blockL blockR)
    ch o deg (evRawB x hp) (l2wbvo_raw_abs_le x hp source plan side q run i j bandL bandR blockL blockR)
  refine h1.trans ?_
  have h2 := hpoly x hp
  rw [← l2wbv_polyBound_mul]
  push_cast
  set W := mid x hp+outer x hp with hW
  have hk : outer x hp ≤ W := by omega
  have hm : mid x hp ≤ W := by omega
  have e1 : (12 : ℤ)^W*evRawB x hp*2^(2*mid x hp) ≤ ((16^W : ℕ) : ℤ)*((16^W : ℕ) : ℤ) := by
    unfold evRawB
    rw [← hW]
    have a1 : (2 : ℤ)^(outer x hp) ≤ 2^W := pow_le_pow_right₀ (by norm_num) hk
    have a2 : (2 : ℤ)^(2*mid x hp) ≤ 2^(2*W) := pow_le_pow_right₀ (by norm_num) (by omega)
    have a3 : (12 : ℤ)^W*(2^W*2^(outer x hp))*2^(2*mid x hp) ≤ 12^W*(2^W*2^W)*2^(2*W) := by
      gcongr
    refine a3.trans ?_
    have a4 : (12 : ℤ)^W*(2^W*2^W)*2^(2*W) = (192 : ℤ)^W := by
      rw [pow_mul, show (192 : ℤ) = 12*(2*2*(2^2)) by norm_num]
      simp only [mul_pow]
      ring
    have a5 : ((16^W : ℕ) : ℤ)*((16^W : ℕ) : ℤ) = (256 : ℤ)^W := by
      push_cast; rw [← mul_pow]; norm_num
    rw [a4, a5]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) W
  refine e1.trans ?_
  have h3 : ((16^W : ℕ) : ℤ) ≤ (polyBound s k (foldedScratchOracleTask.pars x) : ℤ) := by
    exact_mod_cast h2
  have h4 : (0 : ℤ) ≤ ((16^W : ℕ) : ℤ) := by positivity
  calc ((16^W : ℕ) : ℤ)*((16^W : ℕ) : ℤ) ≤ (polyBound s k (foldedScratchOracleTask.pars x) : ℤ)*
      (polyBound s k (foldedScratchOracleTask.pars x) : ℤ) := mul_le_mul h3 h3 h4 (h4.trans h3)
    _ = _ := rfl

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBVO_rootBound_done

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabYatesC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D2: the code and the inner product loop

Frame `[st, n, inB]`. Registers: `v4 = L = pre s m`, `v5 = m`, `v6 = r_m`, `v7 = s_m`, `v8` the
matrix of site `m`, `v9 = H = Π_{m<p<n} r p`, `v10 = p`, `v11` the input of stage `m`, `v13 = b`,
`v14 = o`, `v15 = a`, `v16` the sum, `v17 = c`, `v18` scratch, `v19 = L·r_m`, `v21, v23` the
factors, `v22` the matrix pointer, `v24` the input pointer, `v25` the output pointer, `v26` the
input row, `v27` the matrix row, `v28 = st+16m`, `v29 = st+16p`, `v30` the stage input size.
```
v4 := 1 ; v11 := inB ; v28 := st
for v5 < n:
  v6 := M(v28) ; v7 := M(v28+1) ; v8 := M(v28+8)
  v9 := 1 ; v29 := st ; for v10 < n: (if v5 < v10 then v18 := M(v29) ; v9 := v9·v18) ; v29 += 16
  v19 := v4·v6 ; v30 := v19·v9 ; v26 := v11 ; v25 := v11+v30
  for v13 < v9: v27 := v8
    for v14 < v7:
      for v15 < v4: v16 := 0 ; v22 := v27 ; v24 := v26+v15
        for v17 < v6: v21 := M(v22) ; v23 := M(v24) ; v16 += v21·v23 ; v22 += 1 ; v24 += v4
        M(v25) := v16 ; v25 += 1
      v27 += 4
    v26 += v19
  v11 += v30 ; v4 := v4·v7 ; v28 += 16
v0 := v11
```
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-! ## The code -/

def wbYcBody : Stmt :=
  .set 21 (M (v 22)) ;; .set 23 (M (v 24)) ;; .set 16 (v 16 +' v 21 *' v 23) ;;
  .set 22 (v 22 +' k 1) ;; .set 24 (v 24 +' v 4)

def wbYcLoop : Stmt := Stmt.for 17 (v 6) wbYcBody

def wbYaBody : Stmt :=
  .set 16 (k 0) ;; .set 22 (v 27) ;; .set 24 (v 26 +' v 15) ;; wbYcLoop ;;
  .store (v 25) (v 16) ;; .set 25 (v 25 +' k 1)

def wbYaLoop : Stmt := Stmt.for 15 (v 4) wbYaBody

def wbYoBody : Stmt := wbYaLoop ;; .set 27 (v 27 +' k 4)

def wbYoLoop : Stmt := Stmt.for 14 (v 7) wbYoBody

def wbYbBody : Stmt := .set 27 (v 8) ;; wbYoLoop ;; .set 26 (v 26 +' v 19)

def wbYbLoop : Stmt := Stmt.for 13 (v 9) wbYbBody

def wbYhBody : Stmt :=
  .ite (v 5 <' v 10) (.set 18 (M (v 29)) ;; .set 9 (v 9 *' v 18)) .skip ;; .set 29 (v 29 +' k 16)

def wbYhLoop : Stmt := Stmt.for 10 (v 1) wbYhBody

def wbYmBody : Stmt :=
  .set 6 (M (v 28)) ;; .set 7 (M (v 28 +' k 1)) ;; .set 8 (M (v 28 +' k 8)) ;;
  .set 9 (k 1) ;; .set 29 (v 0) ;; wbYhLoop ;;
  .set 19 (v 4 *' v 6) ;; .set 30 (v 19 *' v 9) ;; .set 26 (v 11) ;; .set 25 (v 11 +' v 30) ;;
  wbYbLoop ;;
  .set 11 (v 11 +' v 30) ;; .set 4 (v 4 *' v 7) ;; .set 28 (v 28 +' k 16)

def wbYBody : Stmt :=
  .set 4 (k 1) ;; .set 11 (v 2) ;; .set 28 (v 0) ;; Stmt.for 5 (v 1) wbYmBody ;; .set 0 (v 11)

def wbYLib (_ : ℕ) : Program := [wbYBody]

/-! ## Step tools -/

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A last `x := e`. -/
theorem IEnds.setLast {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop}
    (z : ℤ) (he : e.Safe lim σ) (hev : e.val σ = z) (hre : OracleNativeExpressionReads σ r e)
    (hT : e.cost+1 ≤ T) (h : Q ⟨Function.update σ.loc x z, σ.mem⟩ r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.set he hre hT (by rw [hev]; exact h)

/-- `x := v a + v b ; s` with a value that fits. -/
theorem IEnds.addRegThen {σ : State} {r : Set ℤ} {T x a b : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (z : ℤ) (hv : σ.loc a+σ.loc b = z) (hz : |z| ≤ lim.word) (hT : 4 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x z, σ.mem⟩ r (T-4) Q) :
    IEnds lim P d (.set x (v a +' v b) ;; s) σ r T Q :=
  IEnds.setAtThen' z ⟨trivial, trivial, by simpa [Expr.val, Op.eval, hv] using hz⟩
    (by simp [Expr.val, Op.eval, hv]) ⟨trivial, trivial⟩ (by simp [Expr.cost]; omega)
    (h.mono (by simp [Expr.cost]) fun _ _ h => h)

/-- `x := v a + k c ; s` with a value that fits. -/
theorem IEnds.addKThen {σ : State} {r : Set ℤ} {T x a c : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (z : ℤ) (hv : σ.loc a+c = z) (hz : |z| ≤ lim.word) (hc : (c : ℤ) ≤ lim.word) (hT : 4 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x z, σ.mem⟩ r (T-4) Q) :
    IEnds lim P d (.set x (v a +' k c) ;; s) σ r T Q :=
  IEnds.setAtThen' z ⟨trivial, hc, by simpa [Expr.val, Op.eval, hv] using hz⟩
    (by simp [Expr.val, Op.eval, hv]) ⟨trivial, trivial⟩ (by simp [Expr.cost]; omega)
    (h.mono (by simp [Expr.cost]) fun _ _ h => h)

/-- `x := v a · v b ; s` with a value that fits. -/
theorem IEnds.mulRegThen {σ : State} {r : Set ℤ} {T x a b : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (z : ℤ) (hv : σ.loc a*σ.loc b = z) (hz : |z| ≤ lim.word) (hT : 4 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x z, σ.mem⟩ r (T-4) Q) :
    IEnds lim P d (.set x (v a *' v b) ;; s) σ r T Q :=
  IEnds.setAtThen' z ⟨trivial, trivial, by simpa [Expr.val, Op.eval, hv] using hz⟩
    (by simp [Expr.val, Op.eval, hv]) ⟨trivial, trivial⟩ (by simp [Expr.cost]; omega)
    (h.mono (by simp [Expr.cost]) fun _ _ h => h)

/-- `x := v a ; s`. -/
theorem IEnds.movThen {σ : State} {r : Set ℤ} {T x a : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hT : 2 ≤ T) (h : IEnds lim P d s ⟨Function.update σ.loc x (σ.loc a), σ.mem⟩ r (T-2) Q) :
    IEnds lim P d (.set x (v a) ;; s) σ r T Q :=
  IEnds.setAtThen' (σ.loc a) trivial (by simp [Expr.val]) trivial (by simp [Expr.cost]; omega)
    (h.mono (by simp [Expr.cost]) fun _ _ h => h)

/-- `x := k c ; s`. -/
theorem IEnds.constThen {σ : State} {r : Set ℤ} {T x c : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hc : (c : ℤ) ≤ lim.word) (hT : 2 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x c, σ.mem⟩ r (T-2) Q) :
    IEnds lim P d (.set x (k c) ;; s) σ r T Q :=
  IEnds.setAtThen' (c : ℤ) hc (by simp [Expr.val]) trivial (by simp [Expr.cost]; omega)
    (h.mono (by simp [Expr.cost]) fun _ _ h => h)

/-- `x := M(v a) ; s`. -/
theorem IEnds.loadRegThen {σ : State} {r : Set ℤ} {T x a : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (A : ℕ) (hav : σ.loc a = A) (hA : A < lim.space) (hl : (A : ℤ) ∈ r) (hT : 3 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x (σ.mem A), σ.mem⟩ r (T-3) Q) :
    IEnds lim P d (.set x (M (v a)) ;; s) σ r T Q :=
  IEnds.loadThen A (by simp [Expr.val, hav]) trivial hA trivial hl (by simp [Expr.cost]; omega)
    (h.mono (by simp [Expr.cost]) fun _ _ h => h)

/-- `x := M(v a + k c) ; s`. -/
theorem IEnds.loadRegKThen {σ : State} {r : Set ℤ} {T x a c : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (A : ℕ) (hav : σ.loc a+c = A) (hA : A < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hc : (c : ℤ) ≤ lim.word) (hl : (A : ℤ) ∈ r) (hT : 5 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x (σ.mem A), σ.mem⟩ r (T-5) Q) :
    IEnds lim P d (.set x (M (v a +' k c)) ;; s) σ r T Q := by
  have hA' : (A : ℤ) < lim.space := by exact_mod_cast hA
  refine IEnds.loadThen A (by simp [Expr.val, Op.eval, hav]) ⟨trivial, hc, ?_⟩ hA
    ⟨trivial, trivial⟩ hl (by simp [Expr.cost]; omega) (h.mono (by simp [Expr.cost]) fun _ _ h => h)
  simp only [Expr.val, Op.eval, hav, abs_le]
  constructor <;> omega

end

/-! ## The inner product loop -/

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The registers the inner product loop writes. -/
def wbYcW (y : ℕ) : Prop := y = 16 ∨ y = 17 ∨ y = 21 ∨ y = 22 ∨ y = 23 ∨ y = 24

theorem wbYc_bound {rm YB j : ℕ} {Am Ym : ℕ → ℤ} (hj : j ≤ rm)
    (hA : ∀ c < rm, |Am c| ≤ 1) (hY : ∀ c < rm, |Ym c| ≤ YB) :
    |∑ c ∈ range j, Am c*Ym c| ≤ ((j*YB : ℕ) : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (by omega)
    have h2 : |Am j*Ym j| ≤ YB := by
      rw [abs_mul]
      have a1 := hA j (by omega)
      have a2 := hY j (by omega)
      have a3 := abs_nonneg (Ym j)
      nlinarith
    calc |∑ c ∈ range j, Am c*Ym c+Am j*Ym j| ≤ |∑ c ∈ range j, Am c*Ym c|+|Am j*Ym j| := abs_add_le _ _
      _ ≤ ((j*YB : ℕ) : ℤ)+YB := by linarith
      _ = (((j+1)*YB : ℕ) : ℤ) := by push_cast; ring

set_option maxHeartbeats 4000000 in
/-- The inner product `Σ_{c<r_m} A(mo+c)·Y(ip+L·c)` into `v16`. -/
theorem wbYc_iends {σ : State} {r : Set ℤ} {rm L mo ip YB : ℕ} {Am Ym : ℕ → ℤ}
    (l4 : σ.loc 4 = L) (l6 : σ.loc 6 = rm) (l16 : σ.loc 16 = 0) (l22 : σ.loc 22 = mo)
    (l24 : σ.loc 24 = ip)
    (hA : ∀ c < rm, σ.mem (mo+c) = Am c ∧ ((mo+c : ℕ) : ℤ) ∈ r ∧ |Am c| ≤ 1)
    (hY : ∀ c < rm, σ.mem (ip+L*c) = Ym c ∧ ((ip+L*c : ℕ) : ℤ) ∈ r ∧ |Ym c| ≤ YB)
    (hL : 1 ≤ L) (hmo : mo+rm ≤ lim.space) (hip : ip+L*rm ≤ lim.space)
    (hw : ((rm*YB : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d wbYcLoop σ r (28*rm+6) fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 16 = ∑ c ∈ range rm, Am c*Ym c ∧ ∀ y, ¬ wbYcW y → σ'.loc y = σ.loc y := by
  have hrmw : (rm : ℤ) ≤ lim.word := by
    have : (rm : ℤ) ≤ lim.space := by exact_mod_cast (show rm ≤ lim.space by omega)
    omega
  refine IEnds.for (fun j σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 16 = ∑ c ∈ range j, Am c*Ym c ∧ σ'.loc 22 = ((mo+j : ℕ) : ℤ) ∧
      σ'.loc 24 = ((ip+L*j : ℕ) : ℤ) ∧ ∀ y, ¬ wbYcW y → y ≠ 17 → σ'.loc y = σ.loc y) rm 20
    ⟨rfl, rfl, by simp [Function.update_apply, l16], by simp [Function.update_apply, l22],
      by simp [Function.update_apply, l24], fun y hy _ => by simp [Function.update_apply, *]⟩
    ?_ ?_ ?_ hrmw (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨hm, rfl, h16, h22, h24, hk⟩
    obtain ⟨hA1, hA2, hA3⟩ := hA j hj
    obtain ⟨hY1, hY2, hY3⟩ := hY j hj
    have hLj : L*j+L ≤ L*rm := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    unfold wbYcBody
    refine IEnds.loadRegThen (mo+j) (by rw [h22]) (by omega) hA2 (by norm_num) ?_
    refine IEnds.loadRegThen (ip+L*j) (by simp [Function.update_apply, h24]) (by omega)
      hY2 (by norm_num) ?_
    have hprod : |Am j*Ym j| ≤ YB := by
      rw [abs_mul]; have := abs_nonneg (Ym j); nlinarith
    have hsum := wbYc_bound (j := j+1) (by omega) (fun c hc => (hA c hc).2.2) (fun c hc => (hY c hc).2.2)
    rw [Finset.sum_range_succ] at hsum
    have hjYB : (((j+1)*YB : ℕ) : ℤ) ≤ ((rm*YB : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right _ (show j+1 ≤ rm by omega)
    have hYBw : (YB : ℤ) ≤ ((rm*YB : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_left YB (show 0 < rm by omega)
    refine IEnds.setAtThen' (∑ c ∈ range j, Am c*Ym c+Am j*Ym j) ?_ ?_ ⟨trivial, trivial, trivial⟩
      (by simp [Expr.cost]) ?_
    · refine ⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩
      · simp only [Expr.val, Function.update_apply, hm, hA1, hY1]
        have := hprod; rw [abs_mul] at this
        simp; linarith
      · simp only [Expr.val, Op.eval, Function.update_apply, hm, hA1, hY1, h16]
        simp; linarith
    · simp only [Expr.val, Op.eval, Function.update_apply, hm, hA1, hY1, h16]
      simp
    refine IEnds.addKThen ((mo+(j+1) : ℕ) : ℤ) (by simp [Function.update_apply, h22]; ring) ?_
      (by norm_num; omega) (by norm_num) ?_
    · rw [abs_of_nonneg (by positivity)]
      have : ((mo+(j+1) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show mo+(j+1) ≤ lim.space by omega)
      omega
    refine IEnds.setLast ((ip+L*(j+1) : ℕ) : ℤ) ⟨trivial, trivial, ?_⟩ ?_ ⟨trivial, trivial⟩
      (by simp [Expr.cost]) ?_
    · simp only [Expr.val, Op.eval, Function.update_apply]
      simp [h24, l4, hk 4 (by simp [wbYcW]) (by norm_num)]
      rw [abs_le]
      have : ((ip+L*(j+1) : ℕ) : ℤ) ≤ lim.space := by
        exact_mod_cast (show ip+L*(j+1) ≤ lim.space by rw [Nat.mul_succ]; omega)
      push_cast at this
      constructor <;> nlinarith
    · simp only [Expr.val, Op.eval, Function.update_apply]
      simp [h24, l4, hk 4 (by simp [wbYcW]) (by norm_num)]
      ring
    refine ⟨by simp [Function.update_apply, hc], hm, rfl, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply]; rw [Finset.sum_range_succ]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · intro y hy hy17
      simp only [wbYcW, not_or] at hy
      simp [Function.update_apply, hy.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2, hy17,
        hk y (by simp [wbYcW]; omega) hy17]
  · rintro σ' r' hc ⟨hm, rfl, h16, -, -, hk⟩
    refine ⟨hm, rfl, h16, fun y hy => ?_⟩
    by_cases h17 : y = 17
    · exact absurd (Or.inr (Or.inl h17)) hy
    · exact hk y hy h17
  · rintro j σ' r' hj hc ⟨-, -, -, -, -, hk⟩
    exact ⟨trivial, by simp [Expr.val, hk 6 (by simp [wbYcW]) (by norm_num), l6], trivial⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabYatesA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D2: one row of outputs (`v15 < L`) and one block (`v14 < s_m`)

`wbYa_iends`: the `a` loop writes `F (ob+a) = Σ_c M(mrow+c)·M(row+a+L·c)` at `outB+ob+a`.
`wbYo_iends`: the `o` loop writes `F (ob+o·L+a) = Σ_c M(mp+4o+c)·M(row+a+L·c)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The registers the `a` loop writes. -/
def wbYaW (y : ℕ) : Prop := wbYcW y ∨ y = 15 ∨ y = 25

set_option maxHeartbeats 4000000 in
theorem wbYa_iends {σ : State} {r : Set ℤ} {L rm mrow row outB ob YB : ℕ} {F : ℕ → ℤ}
    (l4 : σ.loc 4 = L) (l6 : σ.loc 6 = rm) (l25 : σ.loc 25 = ((outB+ob : ℕ) : ℤ))
    (l26 : σ.loc 26 = row) (l27 : σ.loc 27 = mrow)
    (hA : ∀ c < rm, ((mrow+c : ℕ) : ℤ) ∈ r ∧ |σ.mem (mrow+c)| ≤ 1)
    (hY : ∀ a < L, ∀ c < rm, ((row+a+L*c : ℕ) : ℤ) ∈ r ∧ |σ.mem (row+a+L*c)| ≤ YB)
    (hF : ∀ a < L, F (ob+a) = ∑ c ∈ range rm, σ.mem (mrow+c)*σ.mem (row+a+L*c))
    (hmo : mrow+rm ≤ outB+ob) (hrow : row+L*rm ≤ outB+ob) (hout : outB+ob+L ≤ lim.space)
    (hL : 1 ≤ L) (hw : ((rm*YB : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d wbYaLoop σ r (L*(28*rm+30)+6) fun σ' r' =>
      WrR outB F ob L σ.mem σ'.mem r r' ∧ σ'.loc 25 = ((outB+ob+L : ℕ) : ℤ) ∧
      ∀ y, ¬ wbYaW y → σ'.loc y = σ.loc y := by
  have hLw : (L : ℤ) ≤ lim.word := by
    have : (L : ℤ) ≤ lim.space := by exact_mod_cast (show L ≤ lim.space by omega)
    omega
  refine IEnds.for (fun j σ' r' => WrR outB F ob j σ.mem σ'.mem r r' ∧
      σ'.loc 25 = ((outB+ob+j : ℕ) : ℤ) ∧ ∀ y, ¬ wbYaW y → σ'.loc y = σ.loc y) L (28*rm+21)
    ⟨WrR.zero, by simp [Function.update_apply, l25], fun y hy => ?_⟩ ?_ ?_ ?_ hLw
    (by simp [Expr.cost]; nlinarith)
  · have : y ≠ 15 := fun h => hy (Or.inr (Or.inl h))
    simp [Function.update_apply, this]
  · rintro j σ' r' hj hc ⟨hW, h25, hk⟩
    obtain ⟨hW1, hW2, hW3, hW4⟩ := hW
    have k4 : σ'.loc 4 = L := by rw [hk 4 (by simp [wbYaW, wbYcW]), l4]
    have k6 : σ'.loc 6 = rm := by rw [hk 6 (by simp [wbYaW, wbYcW]), l6]
    have k26 : σ'.loc 26 = row := by rw [hk 26 (by simp [wbYaW, wbYcW]), l26]
    have k27 : σ'.loc 27 = mrow := by rw [hk 27 (by simp [wbYaW, wbYcW]), l27]
    have hrowj : row+j+L*rm ≤ outB+ob+j := by omega
    unfold wbYaBody
    refine IEnds.constThen (c := 0) (by omega) (by omega) ?_
    refine IEnds.movThen (by omega) ?_
    refine IEnds.addRegThen ((row+j : ℕ) : ℤ) (by simp [Function.update_apply, k26, hc]) ?_
      (by omega) ?_
    · rw [abs_of_nonneg (by positivity)]
      have : ((row+j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show row+j ≤ lim.space by
        have : L*1 ≤ L*rm ∨ rm = 0 := by
          rcases Nat.eq_zero_or_pos rm with h|h
          · exact Or.inr h
          · exact Or.inl (Nat.mul_le_mul_left _ h)
        omega)
      omega
    have hC := wbYc_iends (lim := lim) (P := P) (d := d)
      (σ := ⟨Function.update (Function.update (Function.update σ'.loc 16 ((0 : ℕ) : ℤ)) 22
        (Function.update σ'.loc 16 ((0 : ℕ) : ℤ) 27)) 24 ((row+j : ℕ) : ℤ), σ'.mem⟩) (r := r')
      (rm := rm) (L := L) (mo := mrow) (ip := row+j) (YB := YB)
      (Am := fun c => σ.mem (mrow+c)) (Ym := fun c => σ.mem (row+j+L*c))
      (by simp [Function.update_apply, k4]) (by simp [Function.update_apply, k6])
      (by simp [Function.update_apply]) (by simp [Function.update_apply, k27])
      (by simp [Function.update_apply])
      (fun c hc' => ⟨hW1 _ (Or.inl (by omega)), hW3 (hA c hc').1, (hA c hc').2⟩)
      (fun c hc' => by
        have hlt : L*c+L ≤ L*rm := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc'
        refine ⟨hW1 _ (Or.inl (by omega)), ?_, (hY j hj c hc').2⟩
        exact hW3 (hY j hj c hc').1)
      hL (by omega) (by omega) hw hsw
    refine IEnds.seq (28*rm+6) hC ?_ (by omega)
    rintro σc rc ⟨hcm, rfl, hc16, hck⟩
    have kc25 : σc.loc 25 = ((outB+ob+j : ℕ) : ℤ) := by
      rw [hck 25 (by simp [wbYcW])]; simp [Function.update_apply, h25]
    have hFj : F (ob+j) = ∑ c ∈ range rm, σ.mem (mrow+c)*σ.mem (row+j+L*c) := hF j hj
    refine IEnds.storeThen (outB+ob+j) (F (ob+j)) trivial (by simp [Expr.val, kc25]) trivial
      (by simp [Expr.val, hc16, hFj]) (by omega) trivial trivial (by simp [Expr.cost]) ?_
    have hwo : ((outB+ob+j+1 : ℕ) : ℤ) ≤ lim.word := by
      have : ((outB+ob+j+1 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show outB+ob+j+1 ≤ lim.space by omega)
      omega
    refine IEnds.setLast ((outB+ob+j+1 : ℕ) : ℤ) ⟨trivial, by simp; omega, ?_⟩ ?_ ⟨trivial, trivial⟩
      (by simp [Expr.cost]) ?_
    · simp only [Expr.val, Op.eval, kc25]
      rw [abs_le]; push_cast at hwo ⊢; constructor <;> omega
    · simp only [Expr.val, Op.eval, kc25]; push_cast; ring
    refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
    · simp [Function.update_apply, hck 15 (by simp [wbYcW]), hc]
    · rw [hcm]
      exact WrR.snoc ⟨hW1, hW2, hW3, hW4⟩ rfl
    · simp [Function.update_apply]; ring
    · intro y hy
      simp only [wbYaW, not_or] at hy
      obtain ⟨hy1, hy2, hy3⟩ := hy
      simp only [Function.update_apply, hy2, hy3, ite_false]
      rw [hck y hy1]
      have h16 : y ≠ 16 := fun h => hy1 (Or.inl h)
      have h22 : y ≠ 22 := fun h => hy1 (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have h24 : y ≠ 24 := fun h => hy1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      simp only [Function.update_apply, h16, h22, h24, ite_false]
      exact hk y (by simp only [wbYaW, not_or]; exact ⟨hy1, hy2, hy3⟩)
  · rintro σ' r' hc ⟨hW, h25, hk⟩
    exact ⟨hW, h25, hk⟩
  · rintro j σ' r' hj hc ⟨-, -, hk⟩
    exact ⟨trivial, by simp [Expr.val, hk 4 (by simp [wbYaW, wbYcW]), l4], trivial⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabYatesB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D2: one block (`v14 < s_m`) and one stage's writes (`v13 < H`)

`wbYo_iends`: the `o` loop writes `F (ob+o·L+a) = Σ_c M(mp+4o+c)·M(row+a+L·c)`.
`wbYb_iends`: the `b` loop writes `F (b·(s_m·L)+o·L+a) = Σ_c M(mp+4o+c)·M(ib+L·r_m·b+a+L·c)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The registers the `o` loop writes. -/
def wbYoW (y : ℕ) : Prop := wbYaW y ∨ y = 14 ∨ y = 27

/-- The registers the `b` loop writes. -/
def wbYbW (y : ℕ) : Prop := wbYoW y ∨ y = 13 ∨ y = 26

theorem wbYoW_of {y : ℕ} (h : ¬ wbYoW y) : ¬ wbYaW y := fun h' => h (Or.inl h')
theorem wbYbW_of {y : ℕ} (h : ¬ wbYbW y) : ¬ wbYoW y := fun h' => h (Or.inl h')

set_option maxHeartbeats 4000000 in
theorem wbYo_iends {σ : State} {r : Set ℤ} {L rm sm mp row outB ob YB : ℕ} {F : ℕ → ℤ}
    (l4 : σ.loc 4 = L) (l6 : σ.loc 6 = rm) (l7 : σ.loc 7 = sm)
    (l25 : σ.loc 25 = ((outB+ob : ℕ) : ℤ)) (l26 : σ.loc 26 = row) (l27 : σ.loc 27 = mp)
    (hA : ∀ o < sm, ∀ c < rm, ((mp+4*o+c : ℕ) : ℤ) ∈ r ∧ |σ.mem (mp+4*o+c)| ≤ 1)
    (hY : ∀ a < L, ∀ c < rm, ((row+a+L*c : ℕ) : ℤ) ∈ r ∧ |σ.mem (row+a+L*c)| ≤ YB)
    (hF : ∀ o < sm, ∀ a < L, F (ob+o*L+a) = ∑ c ∈ range rm, σ.mem (mp+4*o+c)*σ.mem (row+a+L*c))
    (hmo : mp+4*sm ≤ outB+ob) (hrow : row+L*rm ≤ outB+ob) (hout : outB+ob+sm*L ≤ lim.space)
    (hL : 1 ≤ L) (hrm4 : rm ≤ 4) (hw : ((rm*YB : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d wbYoLoop σ r (sm*(L*(28*rm+30)+20)+6) fun σ' r' =>
      WrR outB F ob (sm*L) σ.mem σ'.mem r r' ∧ σ'.loc 25 = ((outB+ob+sm*L : ℕ) : ℤ) ∧
      ∀ y, ¬ wbYoW y → σ'.loc y = σ.loc y := by
  have hsmw : (sm : ℤ) ≤ lim.word := by
    have : sm ≤ sm*L := Nat.le_mul_of_pos_right _ hL
    have : (sm : ℤ) ≤ lim.space := by exact_mod_cast (show sm ≤ lim.space by omega)
    omega
  refine IEnds.for (fun j σ' r' => WrR outB F ob (j*L) σ.mem σ'.mem r r' ∧
      σ'.loc 25 = ((outB+ob+j*L : ℕ) : ℤ) ∧ σ'.loc 27 = ((mp+4*j : ℕ) : ℤ) ∧
      ∀ y, ¬ wbYoW y → σ'.loc y = σ.loc y) sm (L*(28*rm+30)+6+4)
    ⟨by simpa using WrR.zero, by simp [Function.update_apply, l25], by simp [Function.update_apply, l27],
      fun y hy => ?_⟩ ?_ ?_ ?_ hsmw (by simp [Expr.cost]; nlinarith)
  · have : y ≠ 14 := fun h => hy (Or.inr (Or.inl h))
    simp [Function.update_apply, this]
  · rintro j σ' r' hj hc ⟨hW, h25, h27, hk⟩
    have hW' := hW
    obtain ⟨hW1, hW2, hW3, hW4⟩ := hW'
    have hjL : j*L+L ≤ sm*L := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    unfold wbYoBody
    have hAj : ∀ c < rm, ((mp+4*j+c : ℕ) : ℤ) ∈ r' ∧ |σ'.mem (mp+4*j+c)| ≤ 1 := by
      intro c hc'
      obtain ⟨a1, a2⟩ := hA j hj c hc'
      refine ⟨hW3 a1, ?_⟩
      rw [hW1 _ (Or.inl (by omega))]; exact a2
    have hYj : ∀ a < L, ∀ c < rm, ((row+a+L*c : ℕ) : ℤ) ∈ r' ∧ |σ'.mem (row+a+L*c)| ≤ YB := by
      intro a ha c hc'
      obtain ⟨a1, a2⟩ := hY a ha c hc'
      have hlt : L*c+L ≤ L*rm := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc'
      refine ⟨hW3 a1, ?_⟩
      rw [hW1 _ (Or.inl (by omega))]; exact a2
    have hFj : ∀ a < L, F (ob+j*L+a) =
        ∑ c ∈ range rm, σ'.mem (mp+4*j+c)*σ'.mem (row+a+L*c) := by
      intro a ha
      rw [hF j hj a ha]
      refine Finset.sum_congr rfl fun c hc' => ?_
      rw [Finset.mem_range] at hc'
      have hlt : L*c+L ≤ L*rm := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc'
      rw [hW1 (mp+4*j+c) (Or.inl (by omega)), hW1 (row+a+L*c) (Or.inl (by omega))]
    have hA' := wbYa_iends (lim := lim) (P := P) (d := d) (σ := σ') (r := r') (F := F)
      (L := L) (rm := rm) (mrow := mp+4*j) (row := row) (outB := outB) (ob := ob+j*L) (YB := YB)
      (by rw [hk 4 (by simp [wbYoW, wbYaW, wbYcW]), l4]) (by rw [hk 6 (by simp [wbYoW, wbYaW, wbYcW]), l6])
      (by rw [h25]; push_cast; ring) (by rw [hk 26 (by simp [wbYoW, wbYaW, wbYcW]), l26]) h27
      hAj hYj hFj (by omega) (by omega) (by omega) hL hw hsw
    refine IEnds.seq (L*(28*rm+30)+6) hA' ?_ (by omega)
    rintro σa ra ⟨hWa, ha25, hka⟩
    have ka27 : σa.loc 27 = ((mp+4*j : ℕ) : ℤ) := by rw [hka 27 (by simp [wbYaW, wbYcW]), h27]
    have hwo : ((mp+4*(j+1) : ℕ) : ℤ) ≤ lim.word := by
      have : ((mp+4*(j+1) : ℕ) : ℤ) ≤ lim.space := by
        exact_mod_cast (show mp+4*(j+1) ≤ lim.space by
          have : 4*(j+1) ≤ 4*sm := Nat.mul_le_mul_left _ hj
          omega)
      omega
    refine IEnds.setLast ((mp+4*(j+1) : ℕ) : ℤ) ⟨trivial, by simp; omega, ?_⟩ ?_ ⟨trivial, trivial⟩
      (by simp [Expr.cost]) ?_
    · simp only [Expr.val, Op.eval, ka27]
      rw [abs_le]; push_cast at hwo ⊢; constructor <;> omega
    · simp only [Expr.val, Op.eval, ka27]; push_cast; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, hka 14 (by simp [wbYaW, wbYcW]), hc]
    · simp only []
      rw [Nat.succ_mul]
      exact hW.trans hWa
    · simp [Function.update_apply, ha25]; ring
    · simp [Function.update_apply]
    · intro y hy
      have hy' := hy
      simp only [wbYoW, not_or] at hy'
      obtain ⟨hy1, hy2, hy3⟩ := hy'
      simp only [Function.update_apply, hy2, hy3, ite_false]
      rw [hka y hy1]
      exact hk y hy
  · rintro σ' r' hc ⟨hW, h25, -, hk⟩
    exact ⟨hW, h25, hk⟩
  · rintro j σ' r' hj hc ⟨-, -, -, hk⟩
    exact ⟨trivial, by simp [Expr.val, hk 7 (by simp [wbYoW, wbYaW, wbYcW]), l7], trivial⟩

set_option maxHeartbeats 4000000 in
theorem wbYb_iends {σ : State} {r : Set ℤ} {L rm sm H mp ib outB YB : ℕ} {F : ℕ → ℤ}
    (l4 : σ.loc 4 = L) (l6 : σ.loc 6 = rm) (l7 : σ.loc 7 = sm) (l8 : σ.loc 8 = mp)
    (l9 : σ.loc 9 = H) (l19 : σ.loc 19 = ((L*rm : ℕ) : ℤ))
    (l25 : σ.loc 25 = outB) (l26 : σ.loc 26 = ib)
    (hA : ∀ o < sm, ∀ c < rm, ((mp+4*o+c : ℕ) : ℤ) ∈ r ∧ |σ.mem (mp+4*o+c)| ≤ 1)
    (hY : ∀ i < L*rm*H, ((ib+i : ℕ) : ℤ) ∈ r ∧ |σ.mem (ib+i)| ≤ YB)
    (hF : ∀ b < H, ∀ o < sm, ∀ a < L, F (b*(sm*L)+o*L+a) =
      ∑ c ∈ range rm, σ.mem (mp+4*o+c)*σ.mem (ib+L*rm*b+a+L*c))
    (hmo : mp+4*sm ≤ outB) (hin : ib+L*rm*H ≤ outB) (hout : outB+H*(sm*L) ≤ lim.space)
    (hL : 1 ≤ L) (hrm4 : rm ≤ 4) (hw : ((rm*YB : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hHw : (H : ℤ) ≤ lim.word) :
    IEnds lim P d wbYbLoop σ r (H*(sm*(L*(28*rm+30)+20)+20)+6) fun σ' r' =>
      WrR outB F 0 (H*(sm*L)) σ.mem σ'.mem r r' ∧ σ'.loc 25 = ((outB+H*(sm*L) : ℕ) : ℤ) ∧
      ∀ y, ¬ wbYbW y → σ'.loc y = σ.loc y := by
  refine IEnds.for (fun j σ' r' => WrR outB F 0 (j*(sm*L)) σ.mem σ'.mem r r' ∧
      σ'.loc 25 = ((outB+j*(sm*L) : ℕ) : ℤ) ∧ σ'.loc 26 = ((ib+L*rm*j : ℕ) : ℤ) ∧
      ∀ y, ¬ wbYbW y → σ'.loc y = σ.loc y) H (sm*(L*(28*rm+30)+20)+6+6)
    ⟨by simpa using WrR.zero, by simp [Function.update_apply, l25], by simp [Function.update_apply, l26],
      fun y hy => ?_⟩ ?_ ?_ ?_ hHw (by simp [Expr.cost]; nlinarith)
  · have : y ≠ 13 := fun h => hy (Or.inr (Or.inl h))
    simp [Function.update_apply, this]
  · rintro j σ' r' hj hc ⟨hW, h25, h26, hk⟩
    have hW' := hW
    obtain ⟨hW1, hW2, hW3, hW4⟩ := hW'
    have hjS : j*(sm*L)+sm*L ≤ H*(sm*L) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have hjR : L*rm*j+L*rm ≤ L*rm*H := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    have k8 : σ'.loc 8 = mp := by rw [hk 8 (by simp [wbYbW, wbYoW, wbYaW, wbYcW]), l8]
    unfold wbYbBody
    refine IEnds.movThen (by omega) ?_
    have hAj : ∀ o < sm, ∀ c < rm, ((mp+4*o+c : ℕ) : ℤ) ∈ r' ∧ |σ'.mem (mp+4*o+c)| ≤ 1 := by
      intro o ho c hc'
      obtain ⟨a1, a2⟩ := hA o ho c hc'
      have : 4*o+4 ≤ 4*sm := by omega
      refine ⟨hW3 a1, ?_⟩
      rw [hW1 _ (Or.inl (by omega))]; exact a2
    have hidx : ∀ a < L, ∀ c < rm, L*rm*j+a+L*c < L*rm*H := by
      intro a ha c hc'
      have := wbYst_idx_lt (L := L) (rm := rm) (H := H) (a := a) (b := j) (c := c) ha hc' hj
      omega
    have hYj : ∀ a < L, ∀ c < rm, ((ib+L*rm*j+a+L*c : ℕ) : ℤ) ∈ r' ∧
        |σ'.mem (ib+L*rm*j+a+L*c)| ≤ YB := by
      intro a ha c hc'
      have hi := hidx a ha c hc'
      obtain ⟨a1, a2⟩ := hY _ hi
      rw [show ib+(L*rm*j+a+L*c) = ib+L*rm*j+a+L*c by omega] at a1 a2
      refine ⟨hW3 a1, ?_⟩
      rw [hW1 _ (Or.inl (by omega))]; exact a2
    have hFj : ∀ o < sm, ∀ a < L, F (j*(sm*L)+o*L+a) =
        ∑ c ∈ range rm, σ'.mem (mp+4*o+c)*σ'.mem (ib+L*rm*j+a+L*c) := by
      intro o ho a ha
      rw [hF j hj o ho a ha]
      refine Finset.sum_congr rfl fun c hc' => ?_
      rw [Finset.mem_range] at hc'
      have hi := hidx a ha c hc'
      have : 4*o+4 ≤ 4*sm := by omega
      rw [hW1 (mp+4*o+c) (Or.inl (by omega)), hW1 (ib+L*rm*j+a+L*c) (Or.inl (by omega))]
    have hO := wbYo_iends (lim := lim) (P := P) (d := d)
      (σ := ⟨Function.update σ'.loc 27 (σ'.loc 8), σ'.mem⟩) (r := r') (F := F)
      (L := L) (rm := rm) (sm := sm) (mp := mp) (row := ib+L*rm*j) (outB := outB) (ob := j*(sm*L))
      (YB := YB)
      (by simp [Function.update_apply, hk 4 (by simp [wbYbW, wbYoW, wbYaW, wbYcW]), l4])
      (by simp [Function.update_apply, hk 6 (by simp [wbYbW, wbYoW, wbYaW, wbYcW]), l6])
      (by simp [Function.update_apply, hk 7 (by simp [wbYbW, wbYoW, wbYaW, wbYcW]), l7])
      (by simp [Function.update_apply, h25]) (by simp [Function.update_apply, h26])
      (by simp [Function.update_apply, k8]) hAj hYj hFj (by omega) (by omega) (by omega) hL hrm4 hw hsw
    refine IEnds.seq (sm*(L*(28*rm+30)+20)+6) hO ?_ (by omega)
    rintro σo ro ⟨hWo, ho25, hko⟩
    have ko26 : σo.loc 26 = ((ib+L*rm*j : ℕ) : ℤ) := by
      rw [hko 26 (by simp [wbYoW, wbYaW, wbYcW])]; simp [Function.update_apply, h26]
    have ko19 : σo.loc 19 = ((L*rm : ℕ) : ℤ) := by
      rw [hko 19 (by simp [wbYoW, wbYaW, wbYcW])]
      simp [Function.update_apply, hk 19 (by simp [wbYbW, wbYoW, wbYaW, wbYcW]), l19]
    have hwo : ((ib+L*rm*(j+1) : ℕ) : ℤ) ≤ lim.word := by
      have : ((ib+L*rm*(j+1) : ℕ) : ℤ) ≤ lim.space := by
        exact_mod_cast (show ib+L*rm*(j+1) ≤ lim.space by rw [Nat.mul_succ]; omega)
      omega
    refine IEnds.setLast ((ib+L*rm*(j+1) : ℕ) : ℤ) ⟨trivial, trivial, ?_⟩ ?_ ⟨trivial, trivial⟩
      (by simp [Expr.cost]) ?_
    · simp only [Expr.val, Op.eval, ko26, ko19]
      have p1 : (0:ℤ) ≤ (L:ℤ)*rm*j := by positivity
      have p2 : (0:ℤ) ≤ (L:ℤ)*rm := by positivity
      have p3 : (0:ℤ) ≤ ib := by positivity
      rw [abs_le]; push_cast at hwo ⊢; constructor <;> nlinarith
    · simp only [Expr.val, Op.eval, ko26, ko19]; push_cast; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, hko 13 (by simp [wbYoW, wbYaW, wbYcW]), hc]
    · simp only []
      rw [Nat.succ_mul]
      exact hW.trans (by rw [Nat.zero_add]; exact hWo)
    · simp [Function.update_apply, ho25]; ring
    · simp [Function.update_apply]
    · intro y hy
      have hy' := hy
      simp only [wbYbW, not_or] at hy'
      obtain ⟨hy1, hy2, hy3⟩ := hy'
      have hy27 : y ≠ 27 := fun h => hy1 (Or.inr (Or.inr h))
      simp only [Function.update_apply, hy2, hy3, ite_false]
      rw [hko y hy1]
      simp only [Function.update_apply, hy27, ite_false]
      exact hk y hy
  · rintro σ' r' hc ⟨hW, h25, -, hk⟩
    exact ⟨hW, h25, hk⟩
  · rintro j σ' r' hj hc ⟨-, -, -, hk⟩
    exact ⟨trivial, by simp [Expr.val, hk 9 (by simp [wbYbW, wbYoW, wbYaW, wbYcW]), l9], trivial⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawPoly` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wrp_poly : ∃ s k : ℕ, ∀ (x : OracleInst) (hp : 0 < x.p),
    16^(mid x hp+outer x hp) ≤ polyBound s k (foldedScratchOracleTask.pars x) := by
  refine ⟨48, 22, fun x hp => ?_⟩
  have h := l2wbvf_pow_W_le x hp _ rfl
  have e : 16^(mid x hp+outer x hp) = (4^(mid x hp+outer x hp))^2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e]
  calc (4^(mid x hp+outer x hp))^2 ≤ (polyBound 24 11 (foldedScratchOracleTask.pars x))^2 :=
        Nat.pow_le_pow_left h 2
    _ = polyBound 48 22 (foldedScratchOracleTask.pars x) := by
        unfold polyBound; rw [mul_pow, ← pow_mul, ← pow_mul]

theorem frontierL2WBV_rawPoly_viaW : type_of% @frontierL2WBV_rawPoly := l2wrp_poly

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

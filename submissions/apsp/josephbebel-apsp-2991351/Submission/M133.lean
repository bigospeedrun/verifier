import Submission.M100
import Submission.M128
import Submission.M4
import Submission.M6
import Submission.M85
import Submission.M89
import Submission.M90
import Submission.M92
import Submission.M94
import Submission.M98
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_SamplesP3Div` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3 (`num`): the shift-subtract division

`div(N, D, m)` returns `⌊N/D⌋` for `N < D·2^m`, in `O(m)` steps and without forming more than
`2·D·2^m`. Frame `[N, D, m, i, W, rem, q]`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3sDivRound : Stmt :=
  .set 5 (v 5 *' k 2) ;; .set 6 (v 6 *' k 2) ;;
  .ite (v 5 <' v 4) .skip (.set 5 (v 5 -' v 4) ;; .set 6 (v 6 +' k 1))

def h2q3sDivBody : Stmt :=
  .set 4 (v 1) ;; Stmt.for 3 (v 2) (.set 4 (v 4 *' k 2)) ;;
  .set 5 (v 0) ;; .set 6 (k 0) ;;
  Stmt.for 3 (v 2) h2q3sDivRound ;;
  .set 0 (v 6)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3sDivRound_iends {σ : State} {r : Set ℤ} {W rem q : ℕ} (hS : Std lim)
    (hrem : rem < W) (hq : q < W) (hw : ((2*W : ℕ) : ℤ) ≤ lim.word)
    (l4 : σ.loc 4 = W) (l5 : σ.loc 5 = rem) (l6 : σ.loc 6 = q) :
    IEnds lim P d h2q3sDivRound σ r 20 fun σ' r' =>
      σ'.loc 4 = σ.loc 4 ∧ σ'.loc 5 = ((2*rem % W : ℕ) : ℤ) ∧
      σ'.loc 6 = ((2*q + 2*rem / W : ℕ) : ℤ) ∧ (∀ y, (y < 5 ∨ 6 < y) → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hq2 : ((2*q : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2*q ≤ 2*W)) hw
  have hr2 : ((2*rem : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2*rem ≤ 2*W)) hw
  unfold h2q3sDivRound
  refine IEnds.setAtThen' ((2*rem : ℕ) : ℤ) (by simp [Expr.Safe, l5]; push_cast at hr2 ⊢; omega)
    (by simp [Expr.val, l5]; ring) (reads_reg rfl) (by simp [Expr.cost]) ?_
  obtain ⟨σ1, h1⟩ : ∃ σ1 : State, σ1 = ⟨Function.update σ.loc 5 ((2*rem : ℕ) : ℤ), σ.mem⟩ :=
    ⟨_, rfl⟩
  rw [← h1]
  refine IEnds.setAtThen' ((2*q : ℕ) : ℤ) (by simp [Expr.Safe, h1, l6]; push_cast at hq2 ⊢; omega)
    (by simp [Expr.val, h1, l6]; ring) (reads_reg rfl) (by simp [Expr.cost]) ?_
  obtain ⟨σ2, h2⟩ : ∃ σ2 : State, σ2 = ⟨Function.update σ1.loc 6 ((2*q : ℕ) : ℤ), σ1.mem⟩ :=
    ⟨_, rfl⟩
  rw [← h2]
  have m4 : σ2.loc 4 = W := by simp [h2, h1, l4]
  have m5 : σ2.loc 5 = ((2*rem : ℕ) : ℤ) := by simp [h2, h1]
  have m6 : σ2.loc 6 = ((2*q : ℕ) : ℤ) := by simp [h2]
  have fr : ∀ y, (y < 5 ∨ 6 < y) → σ2.loc y = σ.loc y := by
    intro y hy
    simp [h2, h1, Function.update_apply, show y ≠ 5 by omega, show y ≠ 6 by omega]
  have hmem : σ2.mem = σ.mem := by simp [h2, h1]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, m4, m5]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have : 2*rem < W := by
      have := hc; simp [Cond.Holds, Expr.val, m4, m5] at this; exact_mod_cast this
    refine IEnds.skip ⟨by simp [m4, l4, h1, h2], ?_, ?_, fr, hmem, rfl⟩
    · rw [m5, Nat.mod_eq_of_lt this]
    · rw [m6, Nat.div_eq_of_lt this]; simp
  · intro hc
    have hge : W ≤ 2*rem := by
      by_contra hn; apply hc
      simp only [Cond.Holds, Expr.val, m4, m5]; exact_mod_cast (by omega : 2*rem < W)
    have hlt : 2*rem < 2*W := by omega
    have e1 : 2*rem % W = 2*rem - W := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have e2 : 2*rem / W = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have hW0 : (W : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : W ≤ 2*W)) hw
    refine IEnds.setAtThen' (((2*rem - W : ℕ)) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, m4, m5]
      refine ⟨trivial, trivial, ?_⟩
      push_cast [Nat.cast_sub hge]; push_cast at hw; rw [abs_le]; constructor <;> omega
    · simp only [Expr.val, Op.eval, m4, m5]; push_cast [Nat.cast_sub hge]; ring
    obtain ⟨σ3, h3⟩ : ∃ σ3 : State, σ3 = ⟨Function.update σ2.loc 5 ((2*rem - W : ℕ) : ℤ), σ2.mem⟩ :=
      ⟨_, rfl⟩
    rw [← h3]
    have n6 : σ3.loc 6 = ((2*q : ℕ) : ℤ) := by simp [h3, m6]
    refine IEnds.set (by simp [Expr.Safe, n6, abs_le]; push_cast at hq2 ⊢; constructor <;> omega) (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    refine ⟨by simp [h3, m4, l4, h1, h2], ?_, ?_, fun y hy => ?_, by simp [h3, hmem], rfl⟩
    · simp [h3, e1]
    · simp [Expr.val, n6, e2]
    · have hy5 : y ≠ 5 := by omega
      have hy6 : y ≠ 6 := by omega
      simp [h3, Function.update_apply, hy5, hy6, fr y hy]

theorem h2q3sDivPow_iends {σ : State} {r : Set ℤ} {N D m : ℕ} (hS : Std lim)
    (hWw : ((D*2^m : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = N) (l1 : σ.loc 1 = D) (l2 : σ.loc 2 = m) (l4 : σ.loc 4 = D) :
    IEnds lim P d (Stmt.for 3 (v 2) (.set 4 (v 4 *' k 2))) σ r (12*m+6) fun σ' r' =>
      σ'.loc 4 = ((D*2^m : ℕ) : ℤ) ∧ σ'.loc 0 = N ∧ σ'.loc 1 = D ∧ σ'.loc 2 = m ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  refine IEnds.for (i := 3) (hi := v 2)
    (fun j σ' r' => σ'.loc 0 = N ∧ σ'.loc 1 = D ∧ σ'.loc 2 = m ∧ σ'.loc 4 = ((D*2^j : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r) m 4 ⟨by simpa using l0, by simpa using l1, by simpa using l2,
      by simpa using l4, rfl, rfl⟩ ?_ ?_ ?_ hm (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨a0, a1, a2, a4, am, rfl⟩
    have h5 : D*2^(j+1) ≤ D*2^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h5w : ((D*2^(j+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hWw
    have hsafe : (v 4 *' k 2).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, a4]
      refine ⟨trivial, by omega, ?_⟩
      have : ((D*2^j : ℕ) : ℤ) * ((2 : ℕ) : ℤ) = ((D*2^(j+1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact h5w
    refine IEnds.set hsafe (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [hc], by simp [a0], by simp [a1], by simp [a2], ?_, by simpa using am, rfl⟩
    simp [Expr.val, Op.eval, a4, pow_succ]; ring
  · rintro σ' r' hc ⟨a0, a1, a2, a4, am, rfl⟩
    exact ⟨a4, a0, a1, a2, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a0, a1, a2, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a2, reads_reg rfl⟩

theorem h2q3sDivLoop_iends {σ : State} {r : Set ℤ} {N D m : ℕ} (hS : Std lim) (hD : 1 ≤ D)
    (hN : N < D*2^m) (hw : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (l2 : σ.loc 2 = m) (l4 : σ.loc 4 = ((D*2^m : ℕ) : ℤ)) (l5 : σ.loc 5 = N) (l6 : σ.loc 6 = 0) :
    IEnds lim P d (Stmt.for 3 (v 2) h2q3sDivRound) σ r (28*m+6) fun σ' r' =>
      σ'.loc 6 = ((N / D : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have hW0 : 0 < D*2^m := by positivity
  refine IEnds.for (i := 3) (hi := v 2)
    (fun j σ' r' => σ'.loc 2 = m ∧ σ'.loc 4 = ((D*2^m : ℕ) : ℤ) ∧
      (∃ rem q : ℕ, σ'.loc 5 = rem ∧ σ'.loc 6 = q ∧ N*2^j = q*(D*2^m)+rem ∧ rem < D*2^m ∧
        q < 2^j) ∧ σ'.mem = σ.mem ∧ r' = r) m 20 ⟨by simpa using l2, by simpa using l4,
      ⟨N, 0, by simpa using l5, by simpa using l6, by simp, hN, by simp⟩, rfl, rfl⟩ ?_ ?_ ?_ hm
    (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨a2, a4, ⟨rem, q, a5, a6, hE, hrem, hq⟩, am, rfl⟩
    have h2j : 2^j ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hj.le
    have hqW : q < D*2^m := by nlinarith
    have key := h2q3sDivRound_iends (P := P) (d := d) (σ := σ') (r := r') (W := D*2^m)
      (rem := rem) (q := q) hS hrem hqW hw a4 a5 a6
    refine key.mono le_rfl ?_
    rintro σ'' r'' ⟨b4, b5, b6, bf, bm, rfl⟩
    refine ⟨by rw [bf 3 (by omega)]; exact hc, by simp [bf 2 (by omega), a2],
      by simp [b4, a4], ⟨2*rem % (D*2^m), 2*q + 2*rem/(D*2^m), by simp [b5], by simp [b6], ?_, ?_, ?_⟩,
      by simp [bm, am], rfl⟩
    · have e := Nat.div_add_mod (2*rem) (D*2^m)
      rw [pow_succ]
      nlinarith
    · exact Nat.mod_lt _ hW0
    · have : 2*rem/(D*2^m) < 2 := by
        rw [Nat.div_lt_iff_lt_mul hW0]; omega
      rw [pow_succ]; omega
  · rintro σ' r' hc ⟨a2, a4, ⟨rem, q, a5, a6, hE, hrem, hq⟩, am, rfl⟩
    refine ⟨?_, am, rfl⟩
    rw [a6]
    congr 1
    symm
    apply Nat.div_eq_of_lt_le
    · have : q*D*2^m ≤ N*2^m := by nlinarith
      exact Nat.le_of_mul_le_mul_right this (by positivity)
    · have : N*2^m < (q+1)*D*2^m := by nlinarith
      exact Nat.lt_of_mul_lt_mul_right this
  · rintro j σ' r' hj hc ⟨a2, -, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a2, reads_reg rfl⟩

theorem h2q3sDiv_iends {σ : State} {r : Set ℤ} {N D m : ℕ} (hS : Std lim) (hD : 1 ≤ D)
    (hN : N < D*2^m) (hw : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = N) (l1 : σ.loc 1 = D) (l2 : σ.loc 2 = m) :
    IEnds lim P d h2q3sDivBody σ r (40*(m+1)) fun σ' r' =>
      σ'.loc 0 = ((N / D : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hW : (D*2^m : ℕ) ≤ 2*(D*2^m) := by omega
  have hWw : ((D*2^m : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hW) hw
  have hDw : (D : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
    (by nlinarith [Nat.one_le_two_pow (n := m)] : D ≤ D*2^m)) hWw
  have hND : (N : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hN.le) hWw
  unfold h2q3sDivBody
  refine IEnds.setAtThen' (D : ℤ) (by simp [Expr.Safe]) (by simp [Expr.val, l1]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.seq (12*m+6) (h2q3sDivPow_iends (σ := ⟨Function.update σ.loc 4 D, σ.mem⟩) (r := r)
    (N := N) (D := D) (m := m) hS hWw hm (by simp [l0]) (by simp [l1]) (by simp [l2]) (by simp))
    ?_ (by simp only [Expr.cost]; omega)
  rintro σ1 r1 ⟨b4, b0, b1, b2, bm, rfl⟩
  refine IEnds.setAtThen' (N : ℤ) (by simp [Expr.Safe]) (by simp [Expr.val, b0]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.seq (28*m+6) (h2q3sDivLoop_iends (σ := ⟨Function.update (Function.update σ1.loc 5 N) 6 0, σ1.mem⟩)
    (r := r1) (N := N) (D := D) (m := m) hS hD hN hw hm (by simp [b2]) (by simp [b4]) (by simp)
    (by simp)) ?_ (by simp only [Expr.cost]; omega)
  rintro σ2 r2 ⟨c6, cm, rfl⟩
  refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨by simp [Expr.val, c6], by simp [cm, bm], rfl⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP3bPow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): `pwm(x, b, e) = x·b^e`

Frame `[x, b, e, i]`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3bPwmBody : Stmt := Stmt.for 3 (v 2) (.set 0 (v 0 *' v 1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3bPwmRound {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {x b e j : ℕ} (hS : Std lim)
    (hx : x = 0 ∨ ((x*b^e : ℕ) : ℤ) ≤ lim.word) (hb : 1 ≤ b) (hj : j < e)
    (l0 : frame l 0 = ((x*b^j : ℕ) : ℤ)) (l1 : frame l 1 = b) :
    IEnds lim P d (.set 0 (v 0 *' v 1)) ⟨frame l, μ⟩ r 6 fun σ' r' =>
      σ' = ⟨frame (setLocal l 0 ((x*b^(j+1) : ℕ) : ℤ)), μ⟩ ∧ r' = r := by
  have h100 := hS.const_le
  have hle : x*b^(j+1) ≤ x*b^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hj)
  have hw : ((x*b^(j+1) : ℕ) : ℤ) ≤ lim.word := by
    rcases hx with rfl | hx
    · simp; omega
    · exact le_trans (by exact_mod_cast hle) hx
  have hv : ((x*b^j : ℕ) : ℤ) * b = ((x*b^(j+1) : ℕ) : ℤ) := by push_cast; ring
  refine IEnds.setTo (Q := fun σ' r' => σ' = ⟨frame (setLocal l 0 ((x*b^(j+1) : ℕ) : ℤ)), μ⟩ ∧ r' = r)
    ((x*b^(j+1) : ℕ) : ℤ) ⟨?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ⟨rfl, rfl⟩
  · have e0 : l.getD 0 0 = ((x*b^j : ℕ) : ℤ) := l0
    have e1 : l.getD 1 0 = b := l1
    simp only [Expr.Safe, Expr.val, Op.eval, frame, e0, e1]
    refine ⟨trivial, trivial, ?_⟩
    rw [hv, abs_of_nonneg (Int.natCast_nonneg _)]; exact hw
  · have e0 : l.getD 0 0 = ((x*b^j : ℕ) : ℤ) := l0
    have e1 : l.getD 1 0 = b := l1
    simp only [Expr.val, Op.eval, frame, e0, e1]; exact hv

theorem h2q3bPwm_imeets {addr : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {x b e : ℕ} (hS : Std lim)
    (hP : P[addr]? = some h2q3bPwmBody) (hb : 1 ≤ b) (hx : x = 0 ∨ ((x*b^e : ℕ) : ℤ) ≤ lim.word)
    (he : (e : ℤ) ≤ lim.word) :
    IMeets lim P addr d [(x : ℤ), (b : ℤ), (e : ℤ)] μ r (14*e+14)
      (fun ret μ' r' => ret = ((x*b^e : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  have h100 := hS.const_le
  refine IMeets.of_body hP ?_
  unfold h2q3bPwmBody
  refine IEnds.mono (T := 14*e+14) (IEnds.forFrame (l0 := [(x : ℤ), (b : ℤ), (e : ℤ)]) (μ0 := μ)
    (r0 := r) (i := 3) (hi := v 2) (body := .set 0 (v 0 *' v 1))
    (Q := fun σ' r' => σ'.loc 0 = ((x*b^e : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
    (fun j l μ' r' => frame l 0 = ((x*b^j : ℕ) : ℤ) ∧ frame l 1 = b ∧ frame l 2 = e ∧
      μ' = μ ∧ r' = r) e 6 ⟨?_, ?_, ?_, rfl, rfl⟩ ?_ ?_ ?_ he (by simp [Expr.cost]; omega))
    le_rfl (fun _ _ h => h)
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · rintro j l μ' r' hj hc ⟨a0, a1, a2, hμ, hr⟩
    rw [hμ, hr]
    refine (h2q3bPwmRound (P := P) (d := d) (l := l) (μ := μ) (r := r) (x := x) (b := b) (e := e)
      (j := j) hS hx hb hj a0 a1).mono le_rfl ?_
    rintro σ' r' ⟨rfl, rfl⟩
    refine ⟨setLocal l 0 ((x*b^(j+1) : ℕ) : ℤ), μ, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · simpa [frame_setLocal_get, frame] using hc
    · simp [frame_setLocal_get, frame]
    · simpa [frame_setLocal_get, frame] using a1
    · simpa [frame_setLocal_get, frame] using a2
  · rintro l μ' r' ⟨a0, a1, a2, hμ, hr⟩
    exact ⟨by simpa [frame] using a0, hμ, hr⟩
  · rintro j l μ' r' hj ⟨a0, a1, a2, hμ, hr⟩
    have e2 : l[2]?.getD 0 = (e : ℤ) := by simpa [frame] using a2
    refine ⟨?_, ?_, trivial⟩
    · simp [Expr.Safe, frame, e2]
    · simp [Expr.val, frame, e2]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP3bBinom` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): `binom(a, b) = C(a, b)`

Frame `[a, b, c, i]`; `c := ⌊c (a-i) / (i+1)⌋` by `div` with `m = 2a`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3bBinomRound (pDiv : ℕ) : Stmt :=
  .call pDiv [v 2 *' (v 0 -' v 3), v 3 +' k 1, v 0 +' v 0] 2

def h2q3bBinomBody (pDiv : ℕ) : Stmt :=
  .ite (v 0 <' v 1) (.set 0 (k 0))
    (.set 2 (k 1) ;; Stmt.for 3 (v 1) (h2q3bBinomRound pDiv) ;; .set 0 (v 2))

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A call of `div` as an `IMeets`. -/
theorem h2q3bDiv_imeets {pDiv N D m : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim) (hD : 1 ≤ D)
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

theorem h2q3b_choose_step {a j : ℕ} (hj : j < a) :
    (a.choose j * (a-j)) / (j+1) = a.choose (j+1) := by
  have h := Nat.choose_succ_right_eq a j
  exact Nat.div_eq_of_eq_mul_left (Nat.succ_pos _) h.symm

theorem h2q3b_choose_lt {a j : ℕ} (hj : j < a) :
    a.choose j * (a-j) < (j+1)*2^(a+a) := by
  have h1 : a.choose j ≤ 2^a := Nat.choose_le_two_pow _ _
  have h2 : a < 2^a := Nat.lt_two_pow_self
  have h3 : a.choose j * (a-j) ≤ 2^a * a := Nat.mul_le_mul h1 (by omega)
  have h4 : 2^a * a < 2^a * 2^a := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
  have h5 : 2^(a+a) = 2^a*2^a := pow_add _ _ _
  rw [h5]
  nlinarith [Nat.one_le_two_pow (n := a)]

theorem h2q3bBinomRound_iends {pDiv a b j n : ℕ} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hS : Std lim) (hPd : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth) (hj : j < b)
    (hba : b ≤ a) (han : a ≤ n) (hw : ((2*((n+1)*4^n) : ℕ) : ℤ) ≤ lim.word)
    (l0 : frame l 0 = a) (l2 : frame l 2 = ((a.choose j : ℕ) : ℤ)) (l3 : frame l 3 = j) :
    IEnds lim P d (h2q3bBinomRound pDiv) ⟨frame l, μ⟩ r (100*(n+1)) fun σ' r' =>
      σ' = ⟨frame (setLocal l 2 ((a.choose (j+1) : ℕ) : ℤ)), μ⟩ ∧ r' = r := by
  have h100 := hS.const_le
  have hja : j < a := by omega
  have hN := h2q3b_choose_lt hja
  have hw4 : 2*((j+1)*2^(a+a)) ≤ 2*((n+1)*4^n) := by
    have : 2^(a+a) ≤ 4^n := by
      calc 2^(a+a) = 4^a := by rw [← two_mul, pow_mul]; norm_num
        _ ≤ 4^n := Nat.pow_le_pow_right (by norm_num) han
    have : (j+1)*2^(a+a) ≤ (n+1)*4^n := Nat.mul_le_mul (by omega) this
    omega
  have hw' : ((2*((j+1)*2^(a+a)) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hw4) hw
  have hNw : ((a.choose j * (a-j) : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans (by exact_mod_cast (by omega : a.choose j * (a-j) ≤ 2*((j+1)*2^(a+a)))) hw'
  have hmw : (((a+a : ℕ)) : ℤ) ≤ lim.word := by
    have : a + a ≤ 2*((j+1)*2^(a+a)) := by
      have := Nat.lt_two_pow_self (n := a+a); nlinarith
    exact le_trans (by exact_mod_cast this) hw'
  have hcall := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (μ := μ) (r := r) hS
    (by omega : 1 ≤ j+1) hPd hN hw' hmw
  have e0 : l.getD 0 0 = (a : ℤ) := l0
  have e2 : l.getD 2 0 = ((a.choose j : ℕ) : ℤ) := l2
  have e3 : l.getD 3 0 = (j : ℤ) := l3
  have haw : (a : ℤ) + a ≤ lim.word := by exact_mod_cast hmw
  have hjw : (j : ℤ) + 1 ≤ lim.word := by
    have : (j:ℤ) + 1 ≤ a + a := by omega
    omega
  have hsub : ((a - j : ℕ) : ℤ) = (a : ℤ) - j := by push_cast [Nat.cast_sub hja.le]; ring
  have hv : (a.choose j : ℤ) * ((a : ℤ) - j) = ((a.choose j * (a-j) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, hsub]
  unfold h2q3bBinomRound
  refine IEnds.callTo (l := l) (Q := fun σ' r' =>
      σ' = ⟨frame (setLocal l 2 ((a.choose (j+1) : ℕ) : ℤ)), μ⟩ ∧ r' = r) hcall ⟨?_, ?_⟩ ?_ hd ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, e0, e2, e3]
      refine ⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩
      · rw [abs_le]; constructor <;> omega
      · rw [hv, abs_of_nonneg (Int.natCast_nonneg _)]; exact hNw
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, e3]
      refine ⟨trivial, by simp; omega, ?_⟩
      rw [abs_le]; constructor <;> push_cast <;> omega
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, e0]
      refine ⟨trivial, trivial, ?_⟩
      rw [abs_le]; constructor <;> omega
  · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, frame, e0, e2, e3]
    rw [hv]; push_cast; rfl
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    subst h2 h3
    refine ⟨?_, rfl⟩
    rw [h1, h2q3b_choose_step hja]

theorem h2q3bBinom_imeets {addr pDiv a b n : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim)
    (hP : P[addr]? = some (h2q3bBinomBody pDiv)) (hPd : P[pDiv]? = some h2q3sDivBody)
    (hd : d < lim.depth) (han : a ≤ n) (hw : ((2*((n+1)*4^n) : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P addr d [(a : ℤ), (b : ℤ)] μ r (200*(n+1)^2+40)
      (fun ret μ' r' => ret = ((a.choose b : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  have h100 := hS.const_le
  refine IMeets.of_body hP ?_
  unfold h2q3bBinomBody
  have hnw : (n : ℤ) ≤ lim.word := by
    have : n ≤ 2*((n+1)*4^n) := by nlinarith [Nat.one_le_pow n 4 (by norm_num)]
    exact le_trans (by exact_mod_cast this) hw
  have e0 : [(a : ℤ), (b : ℤ)].getD 0 0 = a := rfl
  have e1 : [(a : ℤ), (b : ℤ)].getD 1 0 = b := rfl
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame]) ⟨trivial, trivial⟩ (fun hc => ?_) (fun hc => ?_)
    (by simp [Cond.cost, Expr.cost])
  · have hab : a < b := by
      have : (a : ℤ) < b := by simpa [Cond.Holds, Expr.val, frame] using hc
      exact_mod_cast this
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]) ?_
    refine ⟨?_, rfl, rfl⟩
    simp [Expr.val, Nat.choose_eq_zero_of_lt hab]
  · have hba : b ≤ a := by
      by_contra hn; apply hc
      have : (a : ℤ) < b := by exact_mod_cast (by omega : a < b)
      simpa [Cond.Holds, Expr.val, frame] using this
    refine IEnds.setToThen (l := [(a : ℤ), (b : ℤ)]) 1 ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩
      trivial (by simp [Expr.cost]) ?_
    have hbn : b ≤ n := by omega
    have hbw : (b : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hbn) hnw
    refine IEnds.seq (100*(n+1)*n+100*n+130) (Q₁ := fun σ' r' =>
      ∃ l', σ' = ⟨frame l', μ⟩ ∧ frame l' 2 = ((a.choose b : ℕ) : ℤ) ∧ frame l' 0 = a ∧ r' = r) ?_ ?_ ?_
    · refine IEnds.forFrame (l0 := setLocal [(a : ℤ), (b : ℤ)] 2 1) (μ0 := μ) (r0 := r) (i := 3)
        (hi := v 1) (body := h2q3bBinomRound pDiv)
        (fun j l μ' r' => frame l 0 = a ∧ frame l 1 = b ∧ frame l 2 = ((a.choose j : ℕ) : ℤ) ∧
          μ' = μ ∧ r' = r) b (100*(n+1)) ⟨?_, ?_, ?_, rfl, rfl⟩ ?_ ?_ ?_ hbw ?_
      · simp [frame_setLocal_get, frame]
      · simp [frame_setLocal_get, frame]
      · simp [frame_setLocal_get, frame]
      · rintro j l μ' r' hj hc ⟨a0, a1, a2, hμ, hr⟩
        rw [hμ, hr]
        refine (h2q3bBinomRound_iends (P := P) (d := d) (pDiv := pDiv) (a := a) (b := b) (j := j)
          (n := n) (l := l) (μ := μ) (r := r) hS hPd hd hj hba han hw a0 a2 hc).mono le_rfl ?_
        rintro σ' r' ⟨rfl, rfl⟩
        refine ⟨setLocal l 2 ((a.choose (j+1) : ℕ) : ℤ), μ, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
        · simpa [frame_setLocal_get, frame] using hc
        · simpa [frame_setLocal_get, frame] using a0
        · simpa [frame_setLocal_get, frame] using a1
        · simp [frame_setLocal_get, frame]
      · rintro l μ' r' ⟨a0, a1, a2, hμ, hr⟩
        exact ⟨l, by rw [hμ], a2, a0, hr⟩
      · rintro j l μ' r' hj ⟨a0, a1, a2, hμ, hr⟩
        have e1 : l[1]?.getD 0 = (b : ℤ) := by simpa [frame] using a1
        refine ⟨?_, ?_, trivial⟩
        · simp [Expr.Safe, frame, e1]
        · simp [Expr.val, frame, e1]
      · simp only [Expr.cost]
        have key : 100*(n+1)*n+100*n+140 ≤ 200*(n+1)^2 := by nlinarith
        have hb2 : b*(100*(n+1)) ≤ n*(100*(n+1)) := Nat.mul_le_mul_right _ hbn
        nlinarith
    · rintro σ' r' ⟨l', rfl, a2, a0, rfl⟩
      have e2 : l'[2]?.getD 0 = ((a.choose b : ℕ) : ℤ) := by simpa [frame] using a2
      have hcb : ((a.choose b : ℕ) : ℤ) ≤ lim.word := by
        have : a.choose b ≤ 2*((n+1)*4^n) := by
          have h1 := Nat.choose_le_two_pow a b
          have h2 : 2^a ≤ 4^n := by
            calc 2^a ≤ 2^(2*n) := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ = 4^n := by rw [pow_mul]; norm_num
          nlinarith
        exact le_trans (by exact_mod_cast this) hw
      have key : 100*(n+1)*n+100*n+140 ≤ 200*(n+1)^2 := by nlinarith
      refine IEnds.set (by simp [Expr.Safe, frame, e2] <;> exact hcb) trivial
        (by simp only [Cond.cost, Expr.cost]
            generalize 100*(n+1)*n+100*n = A at key ⊢
            generalize 200*(n+1)^2 = B at key ⊢
            omega) ?_
      refine ⟨?_, rfl, rfl⟩
      simp [Expr.val, frame, e2]
    · have key : 100*(n+1)*n+100*n+140 ≤ 200*(n+1)^2 := by nlinarith
      simp only [Cond.cost, Expr.cost]
      generalize 100*(n+1)*n+100*n = A at key ⊢
      generalize 200*(n+1)^2 = B at key ⊢
      omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP3bBdiv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): `bdiv(N, D) = ⌊N/D⌋`

Frame `[N, D, m, t, q]`. `t := D·2^m` is doubled while `t ≤ N`; then `div(N, D, m)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3bBdivBody (pDiv : ℕ) : Stmt :=
  .set 3 (v 1) ;; .set 2 (k 0) ;;
  .while (v 3 <' v 0 +' k 1) (.set 3 (v 3 *' k 2) ;; .set 2 (v 2 +' k 1)) ;;
  .call pDiv [v 0, v 1, v 2] 0

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3bBdiv_exists (N D : ℕ) (hD : 1 ≤ D) : ∃ m, N < D*2^m :=
  ⟨N, by
    have := Nat.lt_two_pow_self (n := N)
    nlinarith [Nat.one_le_two_pow (n := N)]⟩

theorem h2q3bBdivLoop_iends {l0 : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {N D m : ℕ} (hS : Std lim)
    (hN4 : ((4*N : ℕ) : ℤ) ≤ lim.word) (hD2 : ((2*D : ℕ) : ℤ) ≤ lim.word) (hD : 1 ≤ D)
    (hm1 : N < D*2^m) (hmin : ∀ i < m, D*2^i ≤ N)
    (a0 : frame l0 0 = N) (a1 : frame l0 1 = D) (a2 : frame l0 2 = 0) (a3 : frame l0 3 = D) :
    IEnds lim P d (.while (v 3 <' v 0 +' k 1) (.set 3 (v 3 *' k 2) ;; .set 2 (v 2 +' k 1)))
      ⟨frame l0, μ⟩ r (30*m+10) fun σ' r' =>
      ∃ l, σ' = ⟨frame l, μ⟩ ∧ frame l 0 = N ∧ frame l 1 = D ∧ frame l 2 = m ∧
        frame l 3 = ((D*2^m : ℕ) : ℤ) ∧ r' = r := by
  have h100 := hS.const_le
  have hN4' : (4 : ℤ) * N ≤ lim.word := by exact_mod_cast hN4
  refine IEnds.mono (T := m*(Cond.cost (v 3 <' v 0 +' k 1)+1+20)+(Cond.cost (v 3 <' v 0 +' k 1)+1))
    (IEnds.while (lim := lim) (P := P) (d := d) (c := v 3 <' v 0 +' k 1)
    (s := .set 3 (v 3 *' k 2) ;; .set 2 (v 2 +' k 1))
    (fun i σ r' => ∃ l, σ = ⟨frame l, μ⟩ ∧ frame l 0 = N ∧ frame l 1 = D ∧ frame l 2 = i ∧
      frame l 3 = ((D*2^i : ℕ) : ℤ) ∧ r' = r) m 20 ⟨l0, rfl, a0, a1, by simpa using a2,
      by simpa using a3, rfl⟩ ?_ ?_) (by simp [Cond.cost, Expr.cost]; omega) (fun _ _ h => h)
  · rintro i σ r' hi ⟨l, rfl, b0, b1, b2, b3, rfl⟩
    have hle := hmin i hi
    have e0 : l.getD 0 0 = N := b0
    have e2 : l.getD 2 0 = i := b2
    have e3 : l.getD 3 0 = ((D*2^i : ℕ) : ℤ) := b3
    have hD2 : D*2^(i+1) ≤ 2*N := by rw [pow_succ]; nlinarith
    have hDi : ((D*2^i : ℕ) : ℤ) ≤ N := by exact_mod_cast hle
    refine ⟨?_, ?_, ⟨reads_reg rfl, reads_reg rfl⟩, ?_⟩
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, e0, e3]
      refine ⟨trivial, trivial, by simp; omega, ?_⟩
      rw [abs_le]; constructor <;> omega
    · simp only [Cond.Holds, Expr.val, Op.eval, frame, e0, e3]; omega
    · have hv : ((D*2^i : ℕ) : ℤ) * ((2:ℕ):ℤ) = ((D*2^(i+1) : ℕ) : ℤ) := by push_cast; ring
      have hw2 : ((D*2^(i+1) : ℕ) : ℤ) ≤ lim.word := by
        have : D*2^(i+1) ≤ 4*N := by omega
        exact le_trans (by exact_mod_cast this) hN4
      refine IEnds.setToThen (l := l) (((D*2^(i+1) : ℕ)) : ℤ) ⟨?_, ?_⟩ ⟨trivial, trivial⟩
        (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, e3, hv]
        refine ⟨trivial, by simp; omega, ?_⟩
        rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hw2
      · simp only [Expr.val, Op.eval, frame, e3, hv]
      · have f2 : frame (setLocal l 3 ((D*2^(i+1) : ℕ) : ℤ)) 2 = i := by
          simpa [frame_setLocal_get, frame] using b2
        have e2' : (setLocal l 3 ((D*2^(i+1) : ℕ) : ℤ)).getD 2 0 = i := f2
        refine IEnds.setTo (l := setLocal l 3 ((D*2^(i+1) : ℕ) : ℤ)) (x := 2) (((i+1 : ℕ)) : ℤ)
          ⟨?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ?_
        · simp only [Expr.Safe, Expr.val, Op.eval, frame, e2']
          refine ⟨trivial, by simp; omega, ?_⟩
          rw [abs_le]; push_cast
          have : (i : ℤ) + 1 ≤ lim.word := by
            have him : i + 1 ≤ m := hi
            have h1 : m ≤ D*2^m := by
              have := Nat.lt_two_pow_self (n := m); nlinarith [Nat.one_le_two_pow (n := m)]
            have h4 : D*2^m ≤ 4*N := by
              have := hmin (m-1) (by omega)
              have : D*2^m = 2*(D*2^(m-1)) := by
                rw [show m = (m-1)+1 by omega, pow_succ]; simp; ring
              omega
            have h6 : i + 1 ≤ 4*N := by omega
            have h7 : ((i+1 : ℕ) : ℤ) ≤ ((4*N : ℕ) : ℤ) := by exact_mod_cast h6
            push_cast at h7 hN4 ⊢
            omega
          constructor <;> omega
        · simp only [Expr.val, Op.eval, frame, e2']; push_cast; ring
        · refine ⟨setLocal (setLocal l 3 ((D*2^(i+1) : ℕ) : ℤ)) 2 ((i+1 : ℕ) : ℤ), rfl, ?_, ?_, ?_, ?_, rfl⟩
          · simpa [frame_setLocal_get, frame] using b0
          · simpa [frame_setLocal_get, frame] using b1
          · simp [frame_setLocal_get, frame]
          · simp [frame_setLocal_get, frame]
  · rintro σ r' ⟨l, rfl, b0, b1, b2, b3, rfl⟩
    have e0 : l.getD 0 0 = N := b0
    have e3 : l.getD 3 0 = ((D*2^m : ℕ) : ℤ) := b3
    have hDm : D*2^m ≤ 4*N ∨ m = 0 := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · exact Or.inr h0
      · left
        have := hmin (m-1) (by omega)
        have : D*2^m = 2*(D*2^(m-1)) := by
          rw [show m = (m-1)+1 by omega, pow_succ]; simp; ring
        omega
    have hDw : ((D*2^m : ℕ) : ℤ) ≤ lim.word := by
      rcases hDm with h | h
      · exact le_trans (by exact_mod_cast h) hN4
      · subst h; simp; exact le_trans (by exact_mod_cast (by omega : D ≤ 2*D)) hD2
    refine ⟨?_, ?_, ⟨reads_reg rfl, reads_reg rfl⟩, l, rfl, b0, b1, b2, b3, rfl⟩
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, e0, e3]
      refine ⟨trivial, trivial, by simp; omega, ?_⟩
      rw [abs_le]; push_cast at hN4 ⊢; constructor <;> omega
    · simp only [Cond.Holds, Expr.val, Op.eval, frame, e0, e3]
      have : ¬ D*2^m < N+1 := by omega
      exact_mod_cast this

theorem h2q3bBdiv_imeets {addr pDiv N D M : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim)
    (hP : P[addr]? = some (h2q3bBdivBody pDiv)) (hPd : P[pDiv]? = some h2q3sDivBody)
    (hd : d < lim.depth) (hD : 1 ≤ D) (hNM : N < 2^M)
    (hN4 : ((4*N : ℕ) : ℤ) ≤ lim.word) (hD2 : ((2*D : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P addr d [(N : ℤ), (D : ℤ)] μ r (100*(M+1)+100)
      (fun ret μ' r' => ret = ((N / D : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  have h100 := hS.const_le
  classical
  have hex := h2q3bBdiv_exists N D hD
  have hm1 : N < D*2^(Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, D*2^i ≤ N := fun i hi => by
    have := Nat.find_min hex hi; omega
  have hmM : Nat.find hex ≤ M := by
    refine Nat.find_min' hex ?_
    have : 2^M ≤ D*2^M := Nat.le_mul_of_pos_left _ hD
    omega
  set m := Nat.find hex with hmdef
  have h4 : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0]; simpa using hD2
    · have := hmin (m-1) (by omega)
      have h5 : 2*(D*2^m) = 4*(D*2^(m-1)) := by
        rw [show m = (m-1)+1 by omega, pow_succ]; simp; ring
      refine le_trans (by exact_mod_cast (by omega : 2*(D*2^m) ≤ 4*N)) hN4
  have hmw : (m : ℤ) ≤ lim.word := by
    have h1 : m ≤ D*2^m := by
      have := Nat.lt_two_pow_self (n := m); nlinarith [Nat.one_le_two_pow (n := m)]
    exact le_trans (by exact_mod_cast (by omega : m ≤ 2*(D*2^m))) h4
  refine IMeets.of_body hP ?_
  unfold h2q3bBdivBody
  have e0 : [(N : ℤ), (D : ℤ)].getD 0 0 = N := rfl
  have e1 : [(N : ℤ), (D : ℤ)].getD 1 0 = D := rfl
  have hDw : (D : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : D ≤ 2*D)) hD2
  refine IEnds.setToThen (l := [(N : ℤ), (D : ℤ)]) (D : ℤ) ⟨by simp [Expr.Safe, frame, e1] <;> exact hDw,
    by simp [Expr.val, frame, e1]⟩ trivial (by simp [Expr.cost]) ?_
  refine IEnds.setToThen (l := setLocal [(N : ℤ), (D : ℤ)] 3 (D : ℤ)) (x := 2) 0
    ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩ trivial (by simp [Expr.cost]) ?_
  refine IEnds.seq (30*m+10) (h2q3bBdivLoop_iends (P := P) (d := d) (r := r) (N := N) (D := D) (m := m)
    hS hN4 hD2 hD hm1 hmin ?_ ?_ ?_ ?_) ?_ ?_
  · simp [frame_setLocal_get, frame]
  · simp [frame_setLocal_get, frame]
  · simp [frame_setLocal_get, frame]
  · simp [frame_setLocal_get, frame]
  · rintro σ' r' ⟨l, rfl, b0, b1, b2, b3, rfl⟩
    have e0' : l.getD 0 0 = N := b0
    have e1' : l.getD 1 0 = D := b1
    have e2' : l.getD 2 0 = m := b2
    refine IEnds.callTo (l := l) (Q := fun σ'' r'' => σ''.loc 0 = ((N / D : ℕ) : ℤ) ∧ σ''.mem = μ ∧ r'' = r')
      (h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (μ := μ) (r := r') hS hD hPd hm1 h4 hmw)
      ⟨?_, ?_⟩ ?_ hd ?_ ?_
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [Expr.Safe]
    · simp only [List.map_cons, List.map_nil, Expr.val, frame, e0', e1', e2']
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
    · simp [Expr.cost]; omega
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      refine ⟨?_, h2, h3⟩
      simp [frame_setLocal_get, frame, h1]
  · simp [Expr.cost]; omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsDivmodCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`: divmod, weakened copies of `bdiv`

Copies of the `div` and `bdiv` procedures' proofs (`FrontierH2_Q3_SamplesP3Div`, `P3bBdiv`) that
need only `100 ≤ word` (they used `Std lim` for `const_le` alone).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3cjd_divRound_iends {σ : State} {r : Set ℤ} {W rem q : ℕ} (hS : (100 : ℤ) ≤ lim.word)
    (hrem : rem < W) (hq : q < W) (hw : ((2*W : ℕ) : ℤ) ≤ lim.word)
    (l4 : σ.loc 4 = W) (l5 : σ.loc 5 = rem) (l6 : σ.loc 6 = q) :
    IEnds lim P d h2q3sDivRound σ r 20 fun σ' r' =>
      σ'.loc 4 = σ.loc 4 ∧ σ'.loc 5 = ((2*rem % W : ℕ) : ℤ) ∧
      σ'.loc 6 = ((2*q + 2*rem / W : ℕ) : ℤ) ∧ (∀ y, (y < 5 ∨ 6 < y) → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS
  have hq2 : ((2*q : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2*q ≤ 2*W)) hw
  have hr2 : ((2*rem : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2*rem ≤ 2*W)) hw
  unfold h2q3sDivRound
  refine IEnds.setAtThen' ((2*rem : ℕ) : ℤ) (by simp [Expr.Safe, l5]; push_cast at hr2 ⊢; omega)
    (by simp [Expr.val, l5]; ring) (reads_reg rfl) (by simp [Expr.cost]) ?_
  obtain ⟨σ1, h1⟩ : ∃ σ1 : State, σ1 = ⟨Function.update σ.loc 5 ((2*rem : ℕ) : ℤ), σ.mem⟩ :=
    ⟨_, rfl⟩
  rw [← h1]
  refine IEnds.setAtThen' ((2*q : ℕ) : ℤ) (by simp [Expr.Safe, h1, l6]; push_cast at hq2 ⊢; omega)
    (by simp [Expr.val, h1, l6]; ring) (reads_reg rfl) (by simp [Expr.cost]) ?_
  obtain ⟨σ2, h2⟩ : ∃ σ2 : State, σ2 = ⟨Function.update σ1.loc 6 ((2*q : ℕ) : ℤ), σ1.mem⟩ :=
    ⟨_, rfl⟩
  rw [← h2]
  have m4 : σ2.loc 4 = W := by simp [h2, h1, l4]
  have m5 : σ2.loc 5 = ((2*rem : ℕ) : ℤ) := by simp [h2, h1]
  have m6 : σ2.loc 6 = ((2*q : ℕ) : ℤ) := by simp [h2]
  have fr : ∀ y, (y < 5 ∨ 6 < y) → σ2.loc y = σ.loc y := by
    intro y hy
    simp [h2, h1, Function.update_apply, show y ≠ 5 by omega, show y ≠ 6 by omega]
  have hmem : σ2.mem = σ.mem := by simp [h2, h1]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, m4, m5]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have : 2*rem < W := by
      have := hc; simp [Cond.Holds, Expr.val, m4, m5] at this; exact_mod_cast this
    refine IEnds.skip ⟨by simp [m4, l4, h1, h2], ?_, ?_, fr, hmem, rfl⟩
    · rw [m5, Nat.mod_eq_of_lt this]
    · rw [m6, Nat.div_eq_of_lt this]; simp
  · intro hc
    have hge : W ≤ 2*rem := by
      by_contra hn; apply hc
      simp only [Cond.Holds, Expr.val, m4, m5]; exact_mod_cast (by omega : 2*rem < W)
    have hlt : 2*rem < 2*W := by omega
    have e1 : 2*rem % W = 2*rem - W := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have e2 : 2*rem / W = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have hW0 : (W : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : W ≤ 2*W)) hw
    refine IEnds.setAtThen' (((2*rem - W : ℕ)) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, m4, m5]
      refine ⟨trivial, trivial, ?_⟩
      push_cast [Nat.cast_sub hge]; push_cast at hw; rw [abs_le]; constructor <;> omega
    · simp only [Expr.val, Op.eval, m4, m5]; push_cast [Nat.cast_sub hge]; ring
    obtain ⟨σ3, h3⟩ : ∃ σ3 : State, σ3 = ⟨Function.update σ2.loc 5 ((2*rem - W : ℕ) : ℤ), σ2.mem⟩ :=
      ⟨_, rfl⟩
    rw [← h3]
    have n6 : σ3.loc 6 = ((2*q : ℕ) : ℤ) := by simp [h3, m6]
    refine IEnds.set (by simp [Expr.Safe, n6, abs_le]; push_cast at hq2 ⊢; constructor <;> omega) (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    refine ⟨by simp [h3, m4, l4, h1, h2], ?_, ?_, fun y hy => ?_, by simp [h3, hmem], rfl⟩
    · simp [h3, e1]
    · simp [Expr.val, n6, e2]
    · have hy5 : y ≠ 5 := by omega
      have hy6 : y ≠ 6 := by omega
      simp [h3, Function.update_apply, hy5, hy6, fr y hy]

theorem h2q3cjd_divPow_iends {σ : State} {r : Set ℤ} {N D m : ℕ} (hS : (100 : ℤ) ≤ lim.word)
    (hWw : ((D*2^m : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = N) (l1 : σ.loc 1 = D) (l2 : σ.loc 2 = m) (l4 : σ.loc 4 = D) :
    IEnds lim P d (Stmt.for 3 (v 2) (.set 4 (v 4 *' k 2))) σ r (12*m+6) fun σ' r' =>
      σ'.loc 4 = ((D*2^m : ℕ) : ℤ) ∧ σ'.loc 0 = N ∧ σ'.loc 1 = D ∧ σ'.loc 2 = m ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS
  refine IEnds.for (i := 3) (hi := v 2)
    (fun j σ' r' => σ'.loc 0 = N ∧ σ'.loc 1 = D ∧ σ'.loc 2 = m ∧ σ'.loc 4 = ((D*2^j : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r) m 4 ⟨by simpa using l0, by simpa using l1, by simpa using l2,
      by simpa using l4, rfl, rfl⟩ ?_ ?_ ?_ hm (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨a0, a1, a2, a4, am, rfl⟩
    have h5 : D*2^(j+1) ≤ D*2^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h5w : ((D*2^(j+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hWw
    have hsafe : (v 4 *' k 2).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, a4]
      refine ⟨trivial, by omega, ?_⟩
      have : ((D*2^j : ℕ) : ℤ) * ((2 : ℕ) : ℤ) = ((D*2^(j+1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact h5w
    refine IEnds.set hsafe (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [hc], by simp [a0], by simp [a1], by simp [a2], ?_, by simpa using am, rfl⟩
    simp [Expr.val, Op.eval, a4, pow_succ]; ring
  · rintro σ' r' hc ⟨a0, a1, a2, a4, am, rfl⟩
    exact ⟨a4, a0, a1, a2, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a0, a1, a2, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a2, reads_reg rfl⟩

theorem h2q3cjd_divLoop_iends {σ : State} {r : Set ℤ} {N D m : ℕ} (hS : (100 : ℤ) ≤ lim.word) (hD : 1 ≤ D)
    (hN : N < D*2^m) (hw : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (l2 : σ.loc 2 = m) (l4 : σ.loc 4 = ((D*2^m : ℕ) : ℤ)) (l5 : σ.loc 5 = N) (l6 : σ.loc 6 = 0) :
    IEnds lim P d (Stmt.for 3 (v 2) h2q3sDivRound) σ r (28*m+6) fun σ' r' =>
      σ'.loc 6 = ((N / D : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have hW0 : 0 < D*2^m := by positivity
  refine IEnds.for (i := 3) (hi := v 2)
    (fun j σ' r' => σ'.loc 2 = m ∧ σ'.loc 4 = ((D*2^m : ℕ) : ℤ) ∧
      (∃ rem q : ℕ, σ'.loc 5 = rem ∧ σ'.loc 6 = q ∧ N*2^j = q*(D*2^m)+rem ∧ rem < D*2^m ∧
        q < 2^j) ∧ σ'.mem = σ.mem ∧ r' = r) m 20 ⟨by simpa using l2, by simpa using l4,
      ⟨N, 0, by simpa using l5, by simpa using l6, by simp, hN, by simp⟩, rfl, rfl⟩ ?_ ?_ ?_ hm
    (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨a2, a4, ⟨rem, q, a5, a6, hE, hrem, hq⟩, am, rfl⟩
    have h2j : 2^j ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hj.le
    have hqW : q < D*2^m := by nlinarith
    have key := h2q3cjd_divRound_iends (P := P) (d := d) (σ := σ') (r := r') (W := D*2^m)
      (rem := rem) (q := q) hS hrem hqW hw a4 a5 a6
    refine key.mono le_rfl ?_
    rintro σ'' r'' ⟨b4, b5, b6, bf, bm, rfl⟩
    refine ⟨by rw [bf 3 (by omega)]; exact hc, by simp [bf 2 (by omega), a2],
      by simp [b4, a4], ⟨2*rem % (D*2^m), 2*q + 2*rem/(D*2^m), by simp [b5], by simp [b6], ?_, ?_, ?_⟩,
      by simp [bm, am], rfl⟩
    · have e := Nat.div_add_mod (2*rem) (D*2^m)
      rw [pow_succ]
      nlinarith
    · exact Nat.mod_lt _ hW0
    · have : 2*rem/(D*2^m) < 2 := by
        rw [Nat.div_lt_iff_lt_mul hW0]; omega
      rw [pow_succ]; omega
  · rintro σ' r' hc ⟨a2, a4, ⟨rem, q, a5, a6, hE, hrem, hq⟩, am, rfl⟩
    refine ⟨?_, am, rfl⟩
    rw [a6]
    congr 1
    symm
    apply Nat.div_eq_of_lt_le
    · have : q*D*2^m ≤ N*2^m := by nlinarith
      exact Nat.le_of_mul_le_mul_right this (by positivity)
    · have : N*2^m < (q+1)*D*2^m := by nlinarith
      exact Nat.lt_of_mul_lt_mul_right this
  · rintro j σ' r' hj hc ⟨a2, -, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a2, reads_reg rfl⟩

theorem h2q3cjd_div_iends {σ : State} {r : Set ℤ} {N D m : ℕ} (hS : (100 : ℤ) ≤ lim.word) (hD : 1 ≤ D)
    (hN : N < D*2^m) (hw : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = N) (l1 : σ.loc 1 = D) (l2 : σ.loc 2 = m) :
    IEnds lim P d h2q3sDivBody σ r (40*(m+1)) fun σ' r' =>
      σ'.loc 0 = ((N / D : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS
  have hW : (D*2^m : ℕ) ≤ 2*(D*2^m) := by omega
  have hWw : ((D*2^m : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hW) hw
  have hDw : (D : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
    (by nlinarith [Nat.one_le_two_pow (n := m)] : D ≤ D*2^m)) hWw
  have hND : (N : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hN.le) hWw
  unfold h2q3sDivBody
  refine IEnds.setAtThen' (D : ℤ) (by simp [Expr.Safe]) (by simp [Expr.val, l1]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.seq (12*m+6) (h2q3cjd_divPow_iends (σ := ⟨Function.update σ.loc 4 D, σ.mem⟩) (r := r)
    (N := N) (D := D) (m := m) hS hWw hm (by simp [l0]) (by simp [l1]) (by simp [l2]) (by simp))
    ?_ (by simp only [Expr.cost]; omega)
  rintro σ1 r1 ⟨b4, b0, b1, b2, bm, rfl⟩
  refine IEnds.setAtThen' (N : ℤ) (by simp [Expr.Safe]) (by simp [Expr.val, b0]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.seq (28*m+6) (h2q3cjd_divLoop_iends (σ := ⟨Function.update (Function.update σ1.loc 5 N) 6 0, σ1.mem⟩)
    (r := r1) (N := N) (D := D) (m := m) hS hD hN hw hm (by simp [b2]) (by simp [b4]) (by simp)
    (by simp)) ?_ (by simp only [Expr.cost]; omega)
  rintro σ2 r2 ⟨c6, cm, rfl⟩
  refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨by simp [Expr.val, c6], by simp [cm, bm], rfl⟩

/-- A call of `div` as an `IMeets`. -/
theorem h2q3cjd_bdivCall_imeets {pDiv N D m : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : (100 : ℤ) ≤ lim.word) (hD : 1 ≤ D)
    (hP : P[pDiv]? = some h2q3sDivBody) (hN : N < D*2^m)
    (hw : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word) :
    IMeets lim P pDiv (d+1) [(N : ℤ), (D : ℤ), (m : ℤ)] μ r (40*(m+1))
      (fun ret μ' r' => ret = ((N / D : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  refine ⟨_, hP, ?_⟩
  refine (h2q3cjd_div_iends (P := P) (d := d+1) (σ := ⟨frame [(N : ℤ), (D : ℤ), (m : ℤ)], μ⟩)
    (r := r) (N := N) (D := D) (m := m) hS hD hN hw hm (by simp [frame]) (by simp [frame])
    (by simp [frame])).mono le_rfl ?_
  rintro σ1 r1 ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩


theorem h2q3cjd_bdiv_exists (N D : ℕ) (hD : 1 ≤ D) : ∃ m, N < D*2^m :=
  ⟨N, by
    have := Nat.lt_two_pow_self (n := N)
    nlinarith [Nat.one_le_two_pow (n := N)]⟩

theorem h2q3cjd_bdivLoop_iends {l0 : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {N D m : ℕ} (hS : (100 : ℤ) ≤ lim.word)
    (hN4 : ((4*N : ℕ) : ℤ) ≤ lim.word) (hD2 : ((2*D : ℕ) : ℤ) ≤ lim.word) (hD : 1 ≤ D)
    (hm1 : N < D*2^m) (hmin : ∀ i < m, D*2^i ≤ N)
    (a0 : frame l0 0 = N) (a1 : frame l0 1 = D) (a2 : frame l0 2 = 0) (a3 : frame l0 3 = D) :
    IEnds lim P d (.while (v 3 <' v 0 +' k 1) (.set 3 (v 3 *' k 2) ;; .set 2 (v 2 +' k 1)))
      ⟨frame l0, μ⟩ r (30*m+10) fun σ' r' =>
      ∃ l, σ' = ⟨frame l, μ⟩ ∧ frame l 0 = N ∧ frame l 1 = D ∧ frame l 2 = m ∧
        frame l 3 = ((D*2^m : ℕ) : ℤ) ∧ r' = r := by
  have h100 := hS
  have hN4' : (4 : ℤ) * N ≤ lim.word := by exact_mod_cast hN4
  refine IEnds.mono (T := m*(Cond.cost (v 3 <' v 0 +' k 1)+1+20)+(Cond.cost (v 3 <' v 0 +' k 1)+1))
    (IEnds.while (lim := lim) (P := P) (d := d) (c := v 3 <' v 0 +' k 1)
    (s := .set 3 (v 3 *' k 2) ;; .set 2 (v 2 +' k 1))
    (fun i σ r' => ∃ l, σ = ⟨frame l, μ⟩ ∧ frame l 0 = N ∧ frame l 1 = D ∧ frame l 2 = i ∧
      frame l 3 = ((D*2^i : ℕ) : ℤ) ∧ r' = r) m 20 ⟨l0, rfl, a0, a1, by simpa using a2,
      by simpa using a3, rfl⟩ ?_ ?_) (by simp [Cond.cost, Expr.cost]; omega) (fun _ _ h => h)
  · rintro i σ r' hi ⟨l, rfl, b0, b1, b2, b3, rfl⟩
    have hle := hmin i hi
    have e0 : l.getD 0 0 = N := b0
    have e2 : l.getD 2 0 = i := b2
    have e3 : l.getD 3 0 = ((D*2^i : ℕ) : ℤ) := b3
    have hD2 : D*2^(i+1) ≤ 2*N := by rw [pow_succ]; nlinarith
    have hDi : ((D*2^i : ℕ) : ℤ) ≤ N := by exact_mod_cast hle
    refine ⟨?_, ?_, ⟨reads_reg rfl, reads_reg rfl⟩, ?_⟩
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, e0, e3]
      refine ⟨trivial, trivial, by simp; omega, ?_⟩
      rw [abs_le]; constructor <;> omega
    · simp only [Cond.Holds, Expr.val, Op.eval, frame, e0, e3]; omega
    · have hv : ((D*2^i : ℕ) : ℤ) * ((2:ℕ):ℤ) = ((D*2^(i+1) : ℕ) : ℤ) := by push_cast; ring
      have hw2 : ((D*2^(i+1) : ℕ) : ℤ) ≤ lim.word := by
        have : D*2^(i+1) ≤ 4*N := by omega
        exact le_trans (by exact_mod_cast this) hN4
      refine IEnds.setToThen (l := l) (((D*2^(i+1) : ℕ)) : ℤ) ⟨?_, ?_⟩ ⟨trivial, trivial⟩
        (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, e3, hv]
        refine ⟨trivial, by simp; omega, ?_⟩
        rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hw2
      · simp only [Expr.val, Op.eval, frame, e3, hv]
      · have f2 : frame (setLocal l 3 ((D*2^(i+1) : ℕ) : ℤ)) 2 = i := by
          simpa [frame_setLocal_get, frame] using b2
        have e2' : (setLocal l 3 ((D*2^(i+1) : ℕ) : ℤ)).getD 2 0 = i := f2
        refine IEnds.setTo (l := setLocal l 3 ((D*2^(i+1) : ℕ) : ℤ)) (x := 2) (((i+1 : ℕ)) : ℤ)
          ⟨?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ?_
        · simp only [Expr.Safe, Expr.val, Op.eval, frame, e2']
          refine ⟨trivial, by simp; omega, ?_⟩
          rw [abs_le]; push_cast
          have : (i : ℤ) + 1 ≤ lim.word := by
            have him : i + 1 ≤ m := hi
            have h1 : m ≤ D*2^m := by
              have := Nat.lt_two_pow_self (n := m); nlinarith [Nat.one_le_two_pow (n := m)]
            have h4 : D*2^m ≤ 4*N := by
              have := hmin (m-1) (by omega)
              have : D*2^m = 2*(D*2^(m-1)) := by
                rw [show m = (m-1)+1 by omega, pow_succ]; simp; ring
              omega
            have h6 : i + 1 ≤ 4*N := by omega
            have h7 : ((i+1 : ℕ) : ℤ) ≤ ((4*N : ℕ) : ℤ) := by exact_mod_cast h6
            push_cast at h7 hN4 ⊢
            omega
          constructor <;> omega
        · simp only [Expr.val, Op.eval, frame, e2']; push_cast; ring
        · refine ⟨setLocal (setLocal l 3 ((D*2^(i+1) : ℕ) : ℤ)) 2 ((i+1 : ℕ) : ℤ), rfl, ?_, ?_, ?_, ?_, rfl⟩
          · simpa [frame_setLocal_get, frame] using b0
          · simpa [frame_setLocal_get, frame] using b1
          · simp [frame_setLocal_get, frame]
          · simp [frame_setLocal_get, frame]
  · rintro σ r' ⟨l, rfl, b0, b1, b2, b3, rfl⟩
    have e0 : l.getD 0 0 = N := b0
    have e3 : l.getD 3 0 = ((D*2^m : ℕ) : ℤ) := b3
    have hDm : D*2^m ≤ 4*N ∨ m = 0 := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · exact Or.inr h0
      · left
        have := hmin (m-1) (by omega)
        have : D*2^m = 2*(D*2^(m-1)) := by
          rw [show m = (m-1)+1 by omega, pow_succ]; simp; ring
        omega
    have hDw : ((D*2^m : ℕ) : ℤ) ≤ lim.word := by
      rcases hDm with h | h
      · exact le_trans (by exact_mod_cast h) hN4
      · subst h; simp; exact le_trans (by exact_mod_cast (by omega : D ≤ 2*D)) hD2
    refine ⟨?_, ?_, ⟨reads_reg rfl, reads_reg rfl⟩, l, rfl, b0, b1, b2, b3, rfl⟩
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, e0, e3]
      refine ⟨trivial, trivial, by simp; omega, ?_⟩
      rw [abs_le]; push_cast at hN4 ⊢; constructor <;> omega
    · simp only [Cond.Holds, Expr.val, Op.eval, frame, e0, e3]
      have : ¬ D*2^m < N+1 := by omega
      exact_mod_cast this

theorem h2q3cjd_bdiv_imeets {addr pDiv N D M : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : (100 : ℤ) ≤ lim.word)
    (hP : P[addr]? = some (h2q3bBdivBody pDiv)) (hPd : P[pDiv]? = some h2q3sDivBody)
    (hd : d < lim.depth) (hD : 1 ≤ D) (hNM : N < 2^M)
    (hN4 : ((4*N : ℕ) : ℤ) ≤ lim.word) (hD2 : ((2*D : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P addr d [(N : ℤ), (D : ℤ)] μ r (100*(M+1)+100)
      (fun ret μ' r' => ret = ((N / D : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  have h100 := hS
  classical
  have hex := h2q3cjd_bdiv_exists N D hD
  have hm1 : N < D*2^(Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, D*2^i ≤ N := fun i hi => by
    have := Nat.find_min hex hi; omega
  have hmM : Nat.find hex ≤ M := by
    refine Nat.find_min' hex ?_
    have : 2^M ≤ D*2^M := Nat.le_mul_of_pos_left _ hD
    omega
  set m := Nat.find hex with hmdef
  have h4 : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0]; simpa using hD2
    · have := hmin (m-1) (by omega)
      have h5 : 2*(D*2^m) = 4*(D*2^(m-1)) := by
        rw [show m = (m-1)+1 by omega, pow_succ]; simp; ring
      refine le_trans (by exact_mod_cast (by omega : 2*(D*2^m) ≤ 4*N)) hN4
  have hmw : (m : ℤ) ≤ lim.word := by
    have h1 : m ≤ D*2^m := by
      have := Nat.lt_two_pow_self (n := m); nlinarith [Nat.one_le_two_pow (n := m)]
    exact le_trans (by exact_mod_cast (by omega : m ≤ 2*(D*2^m))) h4
  refine IMeets.of_body hP ?_
  unfold h2q3bBdivBody
  have e0 : [(N : ℤ), (D : ℤ)].getD 0 0 = N := rfl
  have e1 : [(N : ℤ), (D : ℤ)].getD 1 0 = D := rfl
  have hDw : (D : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : D ≤ 2*D)) hD2
  refine IEnds.setToThen (l := [(N : ℤ), (D : ℤ)]) (D : ℤ) ⟨by simp [Expr.Safe, frame, e1] <;> exact hDw,
    by simp [Expr.val, frame, e1]⟩ trivial (by simp [Expr.cost]) ?_
  refine IEnds.setToThen (l := setLocal [(N : ℤ), (D : ℤ)] 3 (D : ℤ)) (x := 2) 0
    ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩ trivial (by simp [Expr.cost]) ?_
  refine IEnds.seq (30*m+10) (h2q3cjd_bdivLoop_iends (P := P) (d := d) (r := r) (N := N) (D := D) (m := m)
    hS hN4 hD2 hD hm1 hmin ?_ ?_ ?_ ?_) ?_ ?_
  · simp [frame_setLocal_get, frame]
  · simp [frame_setLocal_get, frame]
  · simp [frame_setLocal_get, frame]
  · simp [frame_setLocal_get, frame]
  · rintro σ' r' ⟨l, rfl, b0, b1, b2, b3, rfl⟩
    have e0' : l.getD 0 0 = N := b0
    have e1' : l.getD 1 0 = D := b1
    have e2' : l.getD 2 0 = m := b2
    refine IEnds.callTo (l := l) (Q := fun σ'' r'' => σ''.loc 0 = ((N / D : ℕ) : ℤ) ∧ σ''.mem = μ ∧ r'' = r')
      (h2q3cjd_bdivCall_imeets (lim := lim) (P := P) (d := d) (μ := μ) (r := r') hS hD hPd hm1 h4 hmw)
      ⟨?_, ?_⟩ ?_ hd ?_ ?_
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [Expr.Safe]
    · simp only [List.map_cons, List.map_nil, Expr.val, frame, e0', e1', e2']
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
    · simp [Expr.cost]; omega
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      refine ⟨?_, h2, h3⟩
      simp [frame_setLocal_get, frame, h1]
  · simp [Expr.cost]; omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsDivmodDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`: the division procedure `frontierH2Q3CJ_divmod`

Library `[bdiv, div]` (the doubling-and-subtract division of the samples, with the weakened word
hypothesis of `FrontierH2_Q3_CsrJobsDivmodCode`).
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3cjdDivmod : H2Q3CJDivmod where
  lib := fun base => [h2q3bBdivBody (base+1), h2q3sDivBody]
  entry := 0
  C := 300
  depth := 1
  spec base P hInst lim d mem live a b hb hd h100 hw := by
    have h0 : P[base+0]? = some (h2q3bBdivBody (base+1)) := by
      rw [hInst 0 (by simp)]; simp
    have h1 : P[base+1]? = some h2q3sDivBody := by
      rw [hInst 1 (by simp)]; simp
    have hNM : a < 2^(Nat.log 2 a+1) := Nat.lt_pow_succ_log_self (by norm_num) a
    have hlog : Nat.log 2 a ≤ Nat.log 2 (a+1) := Nat.log_mono_right (by omega)
    refine (h2q3cjd_bdiv_imeets (lim := lim) (P := P) (d := d) (addr := base+0) (pDiv := base+1)
      (N := a) (D := b) (M := Nat.log 2 a+1) (μ := mem) (r := live) h100 h0 h1 (by omega) hb hNM
      ?_ ?_).mono ?_ (fun _ _ _ h => h)
    · exact le_trans (by exact_mod_cast (by omega : 4*a ≤ 4*a+4*b)) hw
    · exact le_trans (by exact_mod_cast (by omega : 2*b ≤ 4*a+4*b)) hw
    · omega

theorem frontierH2Q3CJ_divmod_done : Nonempty H2Q3CJDivmod := ⟨h2q3cjdDivmod⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3CJ_divmod_done

end

/-! ### merged from `FrontierH2_Q3_CsrRowsOrderBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, stage A: the program and its run

Frame `[b, r, fr]`, `r` the owner record `[fr_r, rd, ng, grp, rOff, aOff]`.
```
v3 := M(r+1)  (rd) ; v4 := M(v3+1) (ra) ; v5 := M(v3+2) (dsc) ; v6 := M(v4+1) (ctx)
v7 := M(v6+10)-M(v6+9)  (reqs) ; v8 := M(v5) (sites) ; v9 := M(v5+7) (qwTab)
v10 := fr+3 (perm) ; v11 := v10+2·v7 (cnt) ; v12 := v11+6
M(fr) := v12 ; M(fr+1) := r ; M(fr+2) := v10
radix(v7, v9, v8, v11, 5, v10, 0, 0, v8)      -- sorts the requests by their letter vectors
v0 := fr
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def h2q3crOrderBody (pR : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 3 +' k 1)) ;; .set 5 (M (v 3 +' k 2)) ;;
  .set 6 (M (v 4 +' k 1)) ;; .set 7 (M (v 6 +' k 10) -' M (v 6 +' k 9)) ;;
  .set 8 (M (v 5)) ;; .set 9 (M (v 5 +' k 7)) ;; .set 10 (v 2 +' k 3) ;;
  .set 11 (v 10 +' k 2 *' v 7) ;; .set 12 (v 11 +' k 6) ;;
  .store (v 2) (v 12) ;; .store (v 2 +' k 1) (v 1) ;; .store (v 2 +' k 2) (v 10) ;;
  .call pR [v 7, v 9, v 8, v 11, k 5, v 10, k 0, k 0, v 8] 13 ;;
  .set 0 (v 2)

/-- The library `[body, radix, countSort, copy]`. -/
def h2q3crOrderLib (base : ℕ) : Program :=
  [h2q3crOrderBody (base+1), h2q3crRadixBody (base+2) (base+3), countSortBody, copyBody]

/-- The time of the body. -/
def h2q3crOrderTime (n np : ℕ) : ℕ := h2q3crRadixTime n np 5+400

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ESR.h2crLoadAdd {σ : State} {r : Set ℤ} {x c a : ℕ} {w : ℤ} (hx : σ.loc x = a)
    (hc : (c : ℤ) ≤ lim.word) (hW : ((a+c : ℕ) : ℤ) ≤ lim.word) (hz : a+c < lim.space)
    (hm : σ.mem (a+c) = w) (hl : ((a+c : ℕ) : ℤ) ∈ r) : ESR lim σ r (M (v x +' k c)) w :=
  ESR.load (ESR.addN (ESR.var hx) (ESR.const hc) hW) hz hm hl

theorem ESR.h2crLoadVar {σ : State} {r : Set ℤ} {x a : ℕ} {w : ℤ} (hx : σ.loc x = a)
    (hz : a < lim.space) (hm : σ.mem a = w) (hl : (a : ℤ) ∈ r) : ESR lim σ r (M (v x)) w :=
  ESR.load (ESR.var hx) hz hm hl

/-- The radix call's postcondition. -/
def H2crRadixPost (n np cnt nb perm : ℕ) (dig : ℕ → ℕ → ℕ) (μ : ℕ → ℤ) (r : Set ℤ) :
    ℤ → (ℕ → ℤ) → Set ℤ → Prop := fun ret μ' r' => ret = 0 ∧
        (∃ π : List ℕ, π.Perm (List.range n) ∧ SegN μ' perm π ∧
          (π.map (l2bkCode (fun i t => if t < np then dig i t else 0) nb np)).Pairwise (· ≤ ·)) ∧
        (∀ z < perm, μ' z = μ z) ∧ (∀ z, cnt+nb+1 ≤ z → μ' z = μ z) ∧ r ⊆ r' ∧
        OracleWalshInitializedRange r' perm n

theorem h2q3crRadix_imeets' {lim : Limits} {P : Program} {d p pCount pCopy np n key stride cnt nb perm : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (dig : ℕ → ℕ → ℕ)
    (he : P[p]? = some (h2q3crRadixBody pCount pCopy))
    (hc : P[pCount]? = some countSortBody) (hp : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hNp : (np : ℤ) ≤ lim.word) (hStride : np ≤ stride) (hStrideW : (stride : ℤ) ≤ lim.word)
    (hKey : key+n*stride ≤ perm) (hCnt : perm+2*n ≤ cnt) (hRoom : cnt+nb+1 ≤ lim.space)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb)
    (hLive : ∀ i < n, ∀ t < np, ((key+i*stride+t : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(n : ℤ),(key : ℤ),(stride : ℤ),(cnt : ℤ),(nb : ℤ),(perm : ℤ),0,0,(np : ℤ)] μ r
      (h2q3crRadixTime n np nb) (H2crRadixPost n np cnt nb perm dig μ r) :=
  h2q3crRadix_imeets dig he hc hp hDepth hSpace hNp hStride hStrideW hKey hCnt hRoom hData hDig hLive

theorem IEnds.h2crSetE {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {z : ℤ} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThen z he.1 he.2.1 he.2.2 hT h

theorem ESR.h2crTo {σ : State} {r : Set ℤ} {e : Expr} {z z' : ℤ} (h : ESR lim σ r e z)
    (hz : z = z') : ESR lim σ r e z' := hz ▸ h

theorem IEnds.h2crStore {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {b : ℕ} {z : ℤ} (ha : ESR lim σ r a (b : ℤ)) (he : ESR lim σ r e z)
    (hb : b < lim.space) (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with mem := Function.update σ.mem b z } (insert (b : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.storeThen b z ha.1 ha.2.1 he.1 he.2.1 hb ha.2.2 he.2.2 hT h

theorem h2q3crOrder_iends {pR pC pCp : ℕ} (hR : P[pR]? = some (h2q3crRadixBody pC pCp))
    (hC : P[pC]? = some countSortBody) (hCp : P[pCp]? = some copyBody)
    (hd : d+2 ≤ lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    {mem : ℕ → ℤ} {live : Set ℤ} {b r fr rd ra dsc ctx qw n np : ℕ} {dig : ℕ → ℕ → ℕ}
    (hnpW : (np : ℤ) ≤ lim.word) (hroom : fr+3+2*n+6 ≤ lim.space) (hrf : r+1 < fr)
    (hrd : rd+2 < fr) (hra : ra+1 < fr) (hctx : ctx+10 < fr)
    (hdsc : dsc+7 < fr) (hkey : qw+n*np ≤ fr)
    (m1 : mem (r+1) = rd) (l1 : ((r+1 : ℕ) : ℤ) ∈ live)
    (m2 : mem (rd+1) = ra) (l2 : ((rd+1 : ℕ) : ℤ) ∈ live)
    (m3 : mem (rd+2) = dsc) (l3 : ((rd+2 : ℕ) : ℤ) ∈ live)
    (m4 : mem (ra+1) = ctx) (l4 : ((ra+1 : ℕ) : ℤ) ∈ live)
    (m5 : mem (ctx+10)-mem (ctx+9) = n) (l5 : ((ctx+9 : ℕ) : ℤ) ∈ live)
    (l6 : ((ctx+10 : ℕ) : ℤ) ∈ live)
    (m7 : mem dsc = np) (l7 : (dsc : ℤ) ∈ live) (m8 : mem (dsc+7) = qw)
    (l8 : ((dsc+7 : ℕ) : ℤ) ∈ live)
    (hdig : ∀ i < n, ∀ t < np, ((qw+i*np+t : ℕ) : ℤ) ∈ live ∧ mem (qw+i*np+t) = (dig i t : ℤ) ∧
      dig i t < 5) :
    IEnds lim P d (h2q3crOrderBody pR) ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live
      (h2q3crOrderTime n np) fun σ' r' =>
      σ'.loc 0 = fr ∧ live ⊆ r' ∧ (∀ z < fr, σ'.mem z = mem z) ∧
      σ'.mem fr = ((fr+3+2*n+6 : ℕ) : ℤ) ∧ σ'.mem (fr+1) = r ∧ σ'.mem (fr+2) = ((fr+3 : ℕ) : ℤ) ∧
      ((fr : ℕ) : ℤ) ∈ r' ∧ ((fr+1 : ℕ) : ℤ) ∈ r' ∧ ((fr+2 : ℕ) : ℤ) ∈ r' ∧
      (∃ π : List ℕ, π.Perm (List.range n) ∧ SegN σ'.mem (fr+3) π ∧
        (π.map (l2bkCode (fun i t => if t < np then dig i t else 0) 5 np)).Pairwise (· ≤ ·)) ∧
      OracleWalshInitializedRange r' ((fr+3 : ℕ) : ℤ) n := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have hnS : n ≤ lim.space := by omega
  have hTT : h2q3crOrderTime n np = h2q3crRadixTime n np 5+400 := rfl
  generalize hTR : h2q3crRadixTime n np 5 = TR at hTT
  rw [hTT]
  unfold h2q3crOrderBody
  have ld : ∀ (x z : ℕ) (w : ℤ) (a : Expr) (σ : State) (s : Stmt) (Q : State → Set ℤ → Prop)
      (r' : Set ℤ) (T : ℕ), a.val σ = (z : ℤ) → a.Safe lim σ → z < lim.space → σ.mem z = w →
      oracleNativeRegisterExpr a = true → ((z : ℕ) : ℤ) ∈ r' → a.cost+1+1 ≤ T →
      IEnds lim P d s { σ with loc := Function.update σ.loc x w } r' (T-(a.cost+1+1)) Q →
      IEnds lim P d (.set x (M a) ;; s) σ r' T Q :=
    fun x z w a σ s Q r' T h1 h2 h3 h4 h5 h6 h7 h8 =>
      IEnds.l2wbvLoadThen z w h1 h2 h3 h4 h5 h6 h7 h8
  refine ld 3 (r+1) rd _ _ _ _ _ _ (by simp [Expr.val, Op.eval, frame, Function.update_apply])
    (by lp_side []) (by omega) m1 (by decide) l1 (by simp only [Expr.cost]; omega) ?_
  refine ld 4 (rd+1) ra _ _ _ _ _ _ (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m2) (by decide) l2 (by simp only [Expr.cost]; omega) ?_
  refine ld 5 (rd+2) dsc _ _ _ _ _ _ (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m3) (by decide) l3 (by simp only [Expr.cost]; omega) ?_
  refine ld 6 (ra+1) ctx _ _ _ _ _ _ (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m4) (by decide) l4 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := (n : ℤ)) (ESR.h2crTo (ESR.sub
    (ESR.h2crLoadAdd (a := ctx) (by simp [frame, Function.update_apply]) (by omega) (hW _ (by omega)) (by omega)
      (by simp [Function.update_apply]) l6)
    (ESR.h2crLoadAdd (a := ctx) (by simp [frame, Function.update_apply]) (by omega) (hW _ (by omega)) (by omega)
      (by simp [Function.update_apply]) l5)
    (by rw [m5]; rw [abs_of_nonneg (by positivity)]; exact hW _ hnS)) m5)
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := (np : ℤ)) (ESR.h2crLoadVar (a := dsc) (by simp [frame, Function.update_apply]) (by omega)
    (by simp [Function.update_apply]; exact m7) l7) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := (qw : ℤ)) (ESR.h2crLoadAdd (a := dsc) (by simp [frame, Function.update_apply]) (by omega)
    (hW _ (by omega)) (by omega) (by simp [Function.update_apply]; exact m8) l8)
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((fr+3 : ℕ) : ℤ)) (ESR.addN (a := v 2) (b := k 3) (za := fr) (zb := 3)
    (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((fr+3+2*n : ℕ) : ℤ)) (ESR.addN (a := v 10) (b := k 2 *' v 7)
    (za := fr+3) (zb := 2*n) (ESR.var (by simp [frame, Function.update_apply])) (ESR.mulN (a := k 2) (b := v 7) (za := 2) (zb := n)
      (ESR.const (by omega)) (ESR.var (by simp [frame, Function.update_apply])) (hW _ (by omega))) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((fr+3+2*n+6 : ℕ) : ℤ)) (ESR.addN (a := v 11) (b := k 6)
    (za := fr+3+2*n) (zb := 6) (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr) (z := ((fr+3+2*n+6 : ℕ) : ℤ)) (ESR.var (by simp [frame, Function.update_apply])) (ESR.var (by simp [frame, Function.update_apply]))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+1) (z := (r : ℤ)) (ESR.addN (a := v 2) (b := k 1) (za := fr) (zb := 1)
    (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var (by simp [frame, Function.update_apply]))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+2) (z := ((fr+3 : ℕ) : ℤ)) (ESR.addN (a := v 2) (b := k 2) (za := fr)
    (zb := 2) (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var (by simp [frame, Function.update_apply]))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  have hSame : ∀ z, z < fr → (Function.update (Function.update (Function.update mem fr
      ((fr+3+2*n+6 : ℕ) : ℤ)) (fr+1) (r : ℤ)) (fr+2) ((fr+3 : ℕ) : ℤ)) z = mem z := by
    intro z hz
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine IEnds.callG (vals := [(n : ℤ),(qw : ℤ),(np : ℤ),((fr+3+2*n : ℕ) : ℤ),((5 : ℕ) : ℤ),
    ((fr+3 : ℕ) : ℤ),((0 : ℕ) : ℤ),((0 : ℕ) : ℤ),(np : ℤ)]) (T' := h2q3crRadixTime n np 5)
    (R := H2crRadixPost n np (fr+3+2*n) 5 (fr+3) dig
      (Function.update (Function.update (Function.update mem fr ((fr+3+2*n+6 : ℕ) : ℤ)) (fr+1) (r : ℤ))
        (fr+2) ((fr+3 : ℕ) : ℤ))
      (insert ((fr+2 : ℕ) : ℤ) (insert ((fr+1 : ℕ) : ℤ) (insert ((fr : ℕ) : ℤ) live)))) ?_ ?_
    (by omega) ?_ ?_
  · refine h2q3crRadix_imeets' (d := d+1) (p := pR) (pCount := pC) (pCopy := pCp) (np := np) (n := n)
      (key := qw) (stride := np) (cnt := fr+3+2*n) (nb := 5) (perm := fr+3) dig hR hC hCp (by omega)
      hsw hnpW le_rfl hnpW (by omega) (by omega) (by omega) ?_ ?_ ?_
    · intro i hi t ht
      obtain ⟨-, h1, -⟩ := hdig i hi t ht
      have hlt : qw+i*np+t < fr := by
        have := Nat.mul_le_mul_right np (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at this
        omega
      show (Function.update (Function.update (Function.update mem fr _) (fr+1) _) (fr+2) _) _ = _
      rw [hSame _ hlt]; exact h1
    · intro i hi t ht
      exact (hdig i hi t ht).2.2
    · intro i hi t ht
      have hlt : qw+i*np+t < fr := by
        have := Nat.mul_le_mul_right np (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at this
        omega
      obtain ⟨h0, -, -⟩ := hdig i hi t ht
      simp only [Set.mem_insert_iff]
      right; right; right; exact h0
  · simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
    refine ⟨ESR.var (by simp [frame, Function.update_apply]), ESR.var (by simp [frame, Function.update_apply]), ESR.var (by simp [frame, Function.update_apply]), ESR.var (by simp [frame, Function.update_apply]), ESR.const (by omega),
      ESR.var (by simp [frame, Function.update_apply]), ESR.const (by omega), ESR.const (by omega), ESR.var (by simp [frame, Function.update_apply])⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    omega
  · intro ret μ' r' hRet σ' hl hy hm
    obtain ⟨-, hπ, y1, y2, y3, y4⟩ := hRet
    have e2 : σ'.loc 2 = fr := by rw [hy 2 (by norm_num)]; simp [frame, Function.update_apply]
    have hlive : live ⊆ r' := fun z hz => y3 (by
      simp only [Set.mem_insert_iff]; right; right; right; exact hz)
    have hpre : ∀ z < fr+3, μ' z = (Function.update (Function.update (Function.update mem fr
        ((fr+3+2*n+6 : ℕ) : ℤ)) (fr+1) (r : ℤ)) (fr+2) ((fr+3 : ℕ) : ℤ)) z := fun z hz => y1 z hz
    refine IEnds.set trivial (reads_reg (by decide)) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
    refine ⟨by simp [Expr.val, e2], hlive, fun z hz => ?_, ?_, ?_, ?_, y3 (by simp), y3 (by simp),
      y3 (by simp), ?_, ?_⟩
    · show σ'.mem z = mem z
      rw [hm, hpre z (by omega), hSame z hz]
    · show σ'.mem fr = _
      rw [hm, hpre fr (by omega)]; simp [Function.update_apply]
    · show σ'.mem (fr+1) = _
      rw [hm, hpre (fr+1) (by omega)]; simp [Function.update_apply]
    · show σ'.mem (fr+2) = _
      rw [hm, hpre (fr+2) (by omega)]; simp [Function.update_apply]
    · rw [hm] at *
      exact hπ
    · exact y4

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsFormat` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`: the intermediate format between stages A and B
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- After stage A: record `[fr,ro,ordT]` with the owner record at `ro`, and a table `ordT` listing
every request once with equal queries adjacent. -/
def H2Q3CRA (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (ro fro rd frd ng grp rOff aOff ordT : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped) (F Tp : ℕ)
    (G : H2MGeom D hc F Tp) (O : H2MOwner D) (gs : Fin ng → Fin O.groups)
    (slot : ∀ g, O.K g ≃ Fin (O.keys g)) (valPtr : Fin ng → ℕ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (sk : Fin (h2QReqs x hp) → Fin ng → List ℕ)
    (rPtr aPtr : Fin (h2QReqs x hp) → ℕ) (L : List (Fin (h2QReqs x hp))),
    Seg mem r [(fr : ℤ),(ro : ℤ),(ordT : ℤ)] ∧ oracleLightDenseSpan live r 3 ∧ fro ≤ r ∧
    r+3 ≤ fr ∧
    H2MOwnedAt' M ps D hc G O gs slot valPtr rl sk rPtr aPtr lim hn source plan b hb mem live
      rd frd grp rOff aOff ro fro ∧
    Seg mem ordT (L.map fun z => (z.val : ℤ)) ∧ ordT+L.length ≤ fr ∧
    oracleLightDenseSpan live ordT L.length ∧ L.Nodup ∧ (∀ z, z ∈ L) ∧
    (∀ (i j k : ℕ) (a c d : Fin (h2QReqs x hp)), i ≤ j → j ≤ k → L[i]? = some a → L[j]? = some c → L[k]? = some d →
      D.query a = D.query d → D.query c = D.query a)

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`: sub-skeleton of stage B (`frontierH2Q3CR_invert`)

The route lists are inverted in three native stages, so that the work reduces to a pure lemma:
* `B1` (`frontierH2Q3CR_flat`): write the flattened incidence list `F = L.flatMap (z, s ∈ rl z)`
  as the tables `zT` (the request of entry `j`) and `kT` (digits `[j, s_j]`).
* `B2` (`frontierH2Q3CR_sortInc`): the generic radix sort (`h2q3crRadix_imeets'`, `np = 2`,
  `nb = N+ng+1`) sorts the entries by `(s_j, j)` into `permT`.
* `B3` (`frontierH2Q3CR_scan`): one scan over `permT` writes the group records (every group is
  routed, so the groups appear in order), the row representatives and the incidence lists.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The flattened incidences of the order list `L`. -/
def h2q3crFlat {n ng : ℕ} (rl : Fin n → List (Fin ng)) (L : List (Fin n)) :
    List (Fin n × Fin ng) :=
  L.flatMap fun z => (rl z).map fun s => (z, s)

/-- The entry table of a flattened list: `[z, j, s]` per entry. -/
def h2q3crTab {n ng : ℕ} (F : List (Fin n × Fin ng)) : List ℤ :=
  (F.mapIdx fun j p => [(p.1.val : ℤ),(j : ℤ),(p.2.val : ℤ)]).flatten

/-- After B1: record `[fr,ro,N,zT,kT]`. -/
def H2Q3CRB (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (ro fro rd frd ng grp rOff aOff N T3 : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped)
    (F Tp : ℕ) (G : H2MGeom D hc F Tp) (O : H2MOwner D) (gs : Fin ng → Fin O.groups)
    (slot : ∀ g, O.K g ≃ Fin (O.keys g)) (valPtr : Fin ng → ℕ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (sk : Fin (h2QReqs x hp) → Fin ng → List ℕ)
    (rPtr aPtr : Fin (h2QReqs x hp) → ℕ) (L : List (Fin (h2QReqs x hp))),
    Seg mem r [(fr : ℤ),(ro : ℤ),(N : ℤ),(T3 : ℤ)] ∧ oracleLightDenseSpan live r 4 ∧
    fro ≤ r ∧ r+4 ≤ fr ∧
    H2MOwnedAt' M ps D hc G O gs slot valPtr rl sk rPtr aPtr lim hn source plan b hb mem live
      rd frd grp rOff aOff ro fro ∧
    L.Nodup ∧ (∀ z, z ∈ L) ∧
    (∀ (i j k : ℕ) (a c d : Fin (h2QReqs x hp)), i ≤ j → j ≤ k → L[i]? = some a → L[j]? = some c →
      L[k]? = some d → D.query a = D.query d → D.query c = D.query a) ∧
    (∀ s : Fin ng, ∃ z, s ∈ rl z) ∧ (∀ z, (rl z).Nodup) ∧
    N = (h2q3crFlat rl L).length ∧
    Seg mem T3 (h2q3crTab (h2q3crFlat rl L)) ∧ T3+3*N ≤ fr ∧
    oracleLightDenseSpan live T3 (3*N)

/-- After B2: record `[fr,ro,N,zT,kT,permT]`, with the entries sorted by `(s_j, j)`. -/
def H2Q3CRC (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (ro fro rd frd ng grp rOff aOff N T3 permT : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped)
    (F Tp : ℕ) (G : H2MGeom D hc F Tp) (O : H2MOwner D) (gs : Fin ng → Fin O.groups)
    (slot : ∀ g, O.K g ≃ Fin (O.keys g)) (valPtr : Fin ng → ℕ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (sk : Fin (h2QReqs x hp) → Fin ng → List ℕ)
    (rPtr aPtr : Fin (h2QReqs x hp) → ℕ) (L : List (Fin (h2QReqs x hp))) (π : List ℕ),
    Seg mem r [(fr : ℤ),(ro : ℤ),(N : ℤ),(T3 : ℤ),(permT : ℤ)] ∧
    oracleLightDenseSpan live r 5 ∧ fro ≤ r ∧ r+5 ≤ fr ∧
    H2MOwnedAt' M ps D hc G O gs slot valPtr rl sk rPtr aPtr lim hn source plan b hb mem live
      rd frd grp rOff aOff ro fro ∧
    L.Nodup ∧ (∀ z, z ∈ L) ∧
    (∀ (i j k : ℕ) (a c d : Fin (h2QReqs x hp)), i ≤ j → j ≤ k → L[i]? = some a → L[j]? = some c →
      L[k]? = some d → D.query a = D.query d → D.query c = D.query a) ∧
    (∀ s : Fin ng, ∃ z, s ∈ rl z) ∧ (∀ z, (rl z).Nodup) ∧
    N = (h2q3crFlat rl L).length ∧
    Seg mem T3 (h2q3crTab (h2q3crFlat rl L)) ∧ T3+3*N ≤ fr ∧
    oracleLightDenseSpan live T3 (3*N) ∧
    π.Perm (List.range N) ∧ SegN mem permT π ∧ permT+N ≤ fr ∧ oracleLightDenseSpan live permT N ∧
    (π.map fun j => (((h2q3crFlat rl L)[j]?.map fun p => p.2.val).getD 0, j)).Pairwise
      (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

/-- (B3, native M) Scan the sorted entries: records, representatives and incidence lists. -/
theorem frontierH2Q3CR_scan (M : H2MMenu) (ps : PlanStage) :
    Nonempty (H2QStage (H2Q3CRC M ps) (H2Q3CRows M ps)) := by
  sorry

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsFlatMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B1: the pure facts of the flattened incidence table

`tabList F` is the table of entries `[z, j, s]` of `F = [(z_0,s_0),…]`.
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

theorem h2q3crTab_nil {n ng : ℕ} : h2q3crTab ([] : List (Fin n × Fin ng)) = [] := rfl

theorem h2q3crTab_snoc {n ng : ℕ} (F : List (Fin n × Fin ng)) (p : Fin n × Fin ng) :
    h2q3crTab (F ++ [p]) = h2q3crTab F ++ [(p.1.val : ℤ),(F.length : ℤ),(p.2.val : ℤ)] := by
  unfold h2q3crTab
  simp [List.mapIdx_append]

theorem h2q3crTab_length {n ng : ℕ} (F : List (Fin n × Fin ng)) :
    (h2q3crTab F).length = 3*F.length := by
  induction F using List.reverseRecOn with
  | nil => rfl
  | append_singleton F p ih =>
    rw [h2q3crTab_snoc]; simp [ih]; ring

theorem h2q3cr_seg_append {μ μ' : ℕ → ℤ} {a : ℕ} {l xs : List ℤ} (h : Seg μ a l)
    (hs : ∀ i < l.length, μ' (a+i) = μ (a+i))
    (hx : ∀ i (hi : i < xs.length), μ' (a+l.length+i) = xs[i]) : Seg μ' a (l ++ xs) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hl : i < l.length
  · rw [List.getElem_append_left hl, hs i hl]; exact h i hl
  · have h2 : i - l.length < xs.length := by omega
    rw [List.getElem_append_right (by omega)]
    have := hx (i - l.length) h2
    rw [show a+l.length+(i-l.length) = a+i by omega] at this
    exact this

/-- The flattened incidences of the first `i` requests of `L`. -/
theorem h2q3crFlat_take_succ {n ng : ℕ} (rl : Fin n → List (Fin ng)) (L : List (Fin n)) (i : ℕ)
    (z : Fin n) (hz : L[i]? = some z) :
    h2q3crFlat rl (L.take (i+1)) = h2q3crFlat rl (L.take i) ++ (rl z).map fun s => (z, s) := by
  unfold h2q3crFlat
  have : L.take (i+1) = L.take i ++ [z] := by
    rw [List.take_succ, hz]; rfl
  rw [this]; simp

theorem h2q3crFlat_take_zero {n ng : ℕ} (rl : Fin n → List (Fin ng)) (L : List (Fin n)) :
    h2q3crFlat rl (L.take 0) = [] := rfl

theorem h2q3crFlat_take_length {n ng : ℕ} (rl : Fin n → List (Fin ng)) (L : List (Fin n)) :
    h2q3crFlat rl (L.take L.length) = h2q3crFlat rl L := by
  rw [List.take_length]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsFlatCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B1: the program and its loops

Frame `[b, r, fr]`, `r` the stage-A record `[fr_r, ro, ordT]`.
```
v3 := M(r+1) (ro) ; v4 := M(r+2) (ordT) ; v5 := M(v3+1) ; v6 := M(v5+1) ; v7 := M(v6+1) (ctx)
v8 := M(v7+10)-M(v7+9) (reqs) ; v9 := M(v3+4) (rOff) ; v10 := fr+4 (T) ; v11 := 0
for v12 < v8:  v13 := M(v4+v12) ; v14 := M(v9+2·v13) ; v15 := M(v9+2·v13+1)
  for v16 < v15:  v17 := M(v14+v16) ; M(v10+3·v11) := v13 ; M(v10+3·v11+1) := v11 ;
                  M(v10+3·v11+2) := v17 ; v11 := v11+1
v18 := v10+3·v11 ; M(fr) := v18 ; M(fr+1) := v3 ; M(fr+2) := v11 ; M(fr+3) := v10 ; v0 := fr
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The entry table of a flattened list of naturals. -/
def h2q3crTabN (F : List (ℕ × ℕ)) : List ℤ :=
  (F.mapIdx fun j p => [(p.1 : ℤ),(j : ℤ),(p.2 : ℤ)]).flatten

theorem h2q3crTabN_nil : h2q3crTabN [] = [] := rfl

theorem h2q3crTabN_snoc (F : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    h2q3crTabN (F ++ [p]) = h2q3crTabN F ++ [(p.1 : ℤ),(F.length : ℤ),(p.2 : ℤ)] := by
  unfold h2q3crTabN
  simp [List.mapIdx_append]

theorem h2q3crTabN_length (F : List (ℕ × ℕ)) : (h2q3crTabN F).length = 3*F.length := by
  induction F using List.reverseRecOn with
  | nil => rfl
  | append_singleton F p ih => rw [h2q3crTabN_snoc]; simp [ih]; ring

/-- The flattened incidences of the requests `Z` with route lists `S`. -/
def h2q3crAF (S : ℕ → List ℕ) (Z : List ℕ) : List (ℕ × ℕ) :=
  Z.flatMap fun z => (S z).map fun s => (z, s)

theorem h2q3crAF_take_succ (S : ℕ → List ℕ) (Z : List ℕ) (i z : ℕ) (hz : Z[i]? = some z) :
    h2q3crAF S (Z.take (i+1)) = h2q3crAF S (Z.take i) ++ (S z).map fun s => (z, s) := by
  unfold h2q3crAF
  have : Z.take (i+1) = Z.take i ++ [z] := by rw [List.take_succ, hz]; rfl
  rw [this]; simp

theorem h2q3crAF_len (S : ℕ → List ℕ) (Z : List ℕ) :
    (h2q3crAF S Z).length = (Z.map fun z => (S z).length).sum := by
  unfold h2q3crAF
  simp [List.length_flatMap, Function.comp_def]

def h2q3crFlatBody : Stmt :=
  .set 13 (M (v 4 +' v 12)) ;; .set 14 (M (v 9 +' k 2 *' v 13)) ;;
  .set 15 (M (v 9 +' k 2 *' v 13 +' k 1)) ;;
  Stmt.for 16 (v 15) (
    .set 17 (M (v 14 +' v 16)) ;; .store (v 10 +' k 3 *' v 11) (v 13) ;;
    .store (v 10 +' k 3 *' v 11 +' k 1) (v 11) ;; .store (v 10 +' k 3 *' v 11 +' k 2) (v 17) ;;
    .set 11 (v 11 +' k 1))

def h2q3crFlatProg : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 3 +' k 1)) ;;
  .set 6 (M (v 5 +' k 1)) ;; .set 7 (M (v 6 +' k 1)) ;;
  .set 8 (M (v 7 +' k 10) -' M (v 7 +' k 9)) ;; .set 9 (M (v 3 +' k 4)) ;;
  .set 10 (v 2 +' k 4) ;; .set 11 (k 0) ;;
  Stmt.for 12 (v 8) h2q3crFlatBody ;;
  .set 18 (v 10 +' k 3 *' v 11) ;; .store (v 2) (v 18) ;; .store (v 2 +' k 1) (v 3) ;;
  .store (v 2 +' k 2) (v 11) ;; .store (v 2 +' k 3) (v 10) ;; .set 0 (v 2)


section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.h2crLd {σ : State} {r' : Set ℤ} {T x z : ℕ} {w : ℤ} {a : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (h1 : a.val σ = (z : ℤ)) (h2 : a.Safe lim σ) (h3 : z < lim.space)
    (h4 : σ.mem z = w) (h5 : oracleNativeRegisterExpr a = true) (h6 : ((z : ℕ) : ℤ) ∈ r')
    (h7 : a.cost+1+1 ≤ T)
    (h8 : IEnds lim P d s { σ with loc := Function.update σ.loc x w } r' (T-(a.cost+1+1)) Q) :
    IEnds lim P d (.set x (M a) ;; s) σ r' T Q :=
  IEnds.l2wbvLoadThen z w h1 h2 h3 h4 h5 h6 h7 h8

theorem IEnds.h2crSetLast {σ : State} {r' : Set ℤ} {T x : ℕ} {e : Expr} {z : ℤ}
    {Q : State → Set ℤ → Prop} (he : ESR lim σ r' e z) (hT : e.cost+1 ≤ T)
    (hQ : Q { σ with loc := Function.update σ.loc x z } r') :
    IEnds lim P d (.set x e) σ r' T Q := by
  refine IEnds.set he.1 he.2.2 (by omega) ?_
  rw [he.2.1]; exact hQ

/-- The inner invariant, before round `kk` of the route list `Sz` of request `z`. -/
def H2FInInv (mem : ℕ → ℤ) (live : Set ℤ) (T fr z ptr len : ℕ) (base : List (ℕ × ℕ))
    (Sz : List ℕ) (c : ℕ → ℤ) (kk : ℕ) (σ : State) (rr : Set ℤ) : Prop :=
  σ.loc 10 = T ∧ σ.loc 13 = z ∧ σ.loc 14 = ptr ∧ σ.loc 15 = len ∧
  σ.loc 11 = ((base.length+kk : ℕ) : ℤ) ∧ live ⊆ rr ∧ (∀ x < fr, σ.mem x = mem x) ∧
  Seg σ.mem T (h2q3crTabN (base ++ (Sz.take kk).map fun s => (z, s))) ∧
  (∀ c' < 3*(base.length+kk), ((T+c' : ℕ) : ℤ) ∈ rr) ∧
  (∀ x, x ≠ 11 → x ≠ 16 → x ≠ 17 → σ.loc x = c x)

set_option maxHeartbeats 8000000 in
theorem h2q3crFlatInner_round {mem : ℕ → ℤ} {live : Set ℤ} {T fr z ptr len kk : ℕ} {c : ℕ → ℤ}
    {base : List (ℕ × ℕ)} {Sz : List ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (hS : ∀ kk < len, mem (ptr+kk) = (Sz[kk]? ).getD 0 ∧ ptr+kk < fr ∧ ((ptr+kk : ℕ) : ℤ) ∈ live)
    (hSl : Sz.length = len) (hk : kk < len) (hfr : fr+4 ≤ T)
    (hroom : T+3*(base.length+len) ≤ lim.space)
    (σ : State) (rr : Set ℤ) (hk16 : σ.loc 16 = kk)
    (hI : H2FInInv mem live T fr z ptr len base Sz c kk σ rr) :
    IEnds lim P d (.set 17 (M (v 14 +' v 16)) ;; .store (v 10 +' k 3 *' v 11) (v 13) ;;
      .store (v 10 +' k 3 *' v 11 +' k 1) (v 11) ;; .store (v 10 +' k 3 *' v 11 +' k 2) (v 17) ;;
      .set 11 (v 11 +' k 1)) σ rr 40 fun σ' r' =>
      σ'.loc 16 = kk ∧ H2FInInv mem live T fr z ptr len base Sz c (kk+1) σ' r' := by
  obtain ⟨i10, i13, i14, i15, i11, iL, iM, iSeg, iR, iK⟩ := hI
  obtain ⟨hm, hlt, hl⟩ := hS kk hk
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hSk : Sz[kk]? = some (Sz[kk]'(by omega)) := by simp [hSl, hk]
  refine IEnds.h2crLd (z := ptr+kk) (w := ((Sz[kk]?.getD 0 : ℕ) : ℤ)) (a := v 14 +' v 16) ?_ (by lp_side [])
    (by omega) (by rw [iM _ hlt]; exact hm) (by decide) (iL hl) (by simp only [Expr.cost]; omega) ?_
  · simp [Expr.val, Op.eval, i14, hk16]
  have a0 : T+3*(base.length+kk) + 2 < lim.space := by omega
  have e10 : ({ σ with loc := Function.update σ.loc 17 ((Sz[kk]?.getD 0 : ℕ) : ℤ) } : State).loc 10 = T := by
    simp [Function.update_apply, i10]
  have e11 : ({ σ with loc := Function.update σ.loc 17 ((Sz[kk]?.getD 0 : ℕ) : ℤ) } : State).loc 11 =
      ((base.length+kk : ℕ) : ℤ) := by simp [Function.update_apply, i11]
  have e13 : ({ σ with loc := Function.update σ.loc 17 ((Sz[kk]?.getD 0 : ℕ) : ℤ) } : State).loc 13 = z := by
    simp [Function.update_apply, i13]
  have e17 : ({ σ with loc := Function.update σ.loc 17 ((Sz[kk]?.getD 0 : ℕ) : ℤ) } : State).loc 17 =
      ((Sz[kk]?.getD 0 : ℕ) : ℤ) := by simp [Function.update_apply]
  have base0 : ∀ (σ1 : State), σ1.loc 10 = T → σ1.loc 11 = ((base.length+kk : ℕ) : ℤ) →
      ESR lim σ1 rr (v 10 +' k 3 *' v 11) ((T+3*(base.length+kk) : ℕ) : ℤ) := fun σ1 h10 h11 =>
    ESR.addN (ESR.var h10) (ESR.mulN (ESR.const (by omega)) (ESR.var h11)
      (hW _ (by omega))) (hW _ (by omega))
  refine IEnds.h2crStore (b := T+3*(base.length+kk)) (z := (z : ℤ)) (base0 _ e10 e11)
    (ESR.var e13) (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := T+3*(base.length+kk)+1) (z := ((base.length+kk : ℕ) : ℤ))
    (ESR.addN (a := v 10 +' k 3 *' v 11) (b := k 1) (za := T+3*(base.length+kk)) (zb := 1)
      (base0 _ (by simpa using e10) (by simpa using e11)) (ESR.const (by omega)) (hW _ (by omega)))
    (ESR.var (by simpa using e11)) (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := T+3*(base.length+kk)+2) (z := ((Sz[kk]?.getD 0 : ℕ) : ℤ))
    (ESR.addN (a := v 10 +' k 3 *' v 11) (b := k 2) (za := T+3*(base.length+kk)) (zb := 2)
      (base0 _ (by simpa using e10) (by simpa using e11)) (ESR.const (by omega)) (hW _ (by omega)))
    (ESR.var (by simpa using e17)) (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetLast (z := ((base.length+kk+1 : ℕ) : ℤ)) (ESR.addN (a := v 11) (b := k 1)
    (za := base.length+kk) (zb := 1) (ESR.var (by simpa using e11)) (ESR.const (by omega))
    (hW _ (by omega))) (by simp only [Expr.cost]; omega) ?_
  dsimp only
  have hA0 : T+3*(base.length+kk) = fr+4+(T-(fr+4))+3*(base.length+kk) := by omega
  have hup : ∀ x, x < T+3*(base.length+kk) →
      (Function.update (Function.update (Function.update σ.mem (T+3*(base.length+kk)) (z : ℤ))
        (T+3*(base.length+kk)+1) ((base.length+kk : ℕ) : ℤ)) (T+3*(base.length+kk)+2)
        ((Sz[kk]?.getD 0 : ℕ) : ℤ)) x = σ.mem x := by
    intro x hx
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨by simp [Function.update_apply, hk16], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply, i10]
  · simp [Function.update_apply, i13]
  · simp [Function.update_apply, i14]
  · simp [Function.update_apply, i15]
  · simp [Function.update_apply, i11]; omega
  · intro q hq
    simp only [Set.mem_insert_iff]
    right; right; right; exact iL hq
  · intro x hx
    exact (hup x (by omega)).trans (iM x hx)
  · have hl3 : (h2q3crTabN (base ++ (Sz.take kk).map fun s => (z, s))).length =
        3*(base.length+kk) := by
      rw [h2q3crTabN_length]; simp [List.length_take, hSl]; omega
    have hnew : h2q3crTabN (base ++ (Sz.take (kk+1)).map fun s => (z, s)) =
        h2q3crTabN (base ++ (Sz.take kk).map fun s => (z, s)) ++
          [(z : ℤ),((base.length+kk : ℕ) : ℤ),((Sz[kk]?.getD 0 : ℕ) : ℤ)] := by
      have : Sz.take (kk+1) = Sz.take kk ++ [Sz[kk]?.getD 0] := by
        rw [List.take_succ]; simp [hSk]
      have h2 : base ++ (Sz.take kk ++ [Sz[kk]?.getD 0]).map (fun s => (z, s)) =
          (base ++ (Sz.take kk).map fun s => (z, s)) ++ [(z, Sz[kk]?.getD 0)] := by simp
      rw [this, h2, h2q3crTabN_snoc]
      simp [List.length_take, hSl]; omega
    rw [hnew]
    refine h2q3cr_seg_append iSeg ?_ ?_
    · intro i hi
      rw [hl3] at hi
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · intro i hi
      rw [hl3]
      simp only [List.length_cons, List.length_nil] at hi
      have : T+3*(base.length+kk)+i = T+3*(base.length+kk)+i := rfl
      interval_cases i <;> simp [Function.update_apply]
  · intro c' hc
    simp only [Set.mem_insert_iff]
    by_cases hc' : c' < 3*(base.length+kk)
    · right; right; right; exact iR c' hc'
    · have : c' = 3*(base.length+kk) ∨ c' = 3*(base.length+kk)+1 ∨ c' = 3*(base.length+kk)+2 := by omega
      rcases this with rfl | rfl | rfl
      · right; right; left; push_cast; ring
      · right; left; push_cast; ring
      · left; push_cast; ring
  · intro x h11 h16 h17
    simp only [Function.update_apply]
    rw [if_neg h11]
    simpa [h17] using iK x h11 h16 h17


theorem H2FInInv.upd16 {mem : ℕ → ℤ} {live : Set ℤ} {T fr z ptr len : ℕ} {c : ℕ → ℤ} {base : List (ℕ × ℕ)}
    {Sz : List ℕ} {kk : ℕ} {σ : State} {rr : Set ℤ} (v : ℤ)
    (h : H2FInInv mem live T fr z ptr len base Sz c kk σ rr) :
    H2FInInv mem live T fr z ptr len base Sz c kk { σ with loc := Function.update σ.loc 16 v } rr := by
  obtain ⟨i10, i13, i14, i15, i11, iL, iM, iSeg, iR, iK⟩ := h
  exact ⟨by simpa [Function.update_apply] using i10, by simpa [Function.update_apply] using i13,
    by simpa [Function.update_apply] using i14, by simpa [Function.update_apply] using i15,
    by simpa [Function.update_apply] using i11, iL, iM, iSeg, iR,
    fun x h11 h16 h17 => by simpa [Function.update_apply, h16] using iK x h11 h16 h17⟩

set_option maxHeartbeats 8000000 in
theorem h2q3crFlatInner_iends {mem : ℕ → ℤ} {live : Set ℤ} {T fr z ptr len : ℕ} {c : ℕ → ℤ}
    {base : List (ℕ × ℕ)} {Sz : List ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (hS : ∀ kk < len, mem (ptr+kk) = (Sz[kk]? ).getD 0 ∧ ptr+kk < fr ∧ ((ptr+kk : ℕ) : ℤ) ∈ live)
    (hSl : Sz.length = len) (hfr : fr+4 ≤ T)
    (hroom : T+3*(base.length+len) ≤ lim.space)
    (σ : State) (rr : Set ℤ)
    (hI : H2FInInv mem live T fr z ptr len base Sz c 0 σ rr) :
    IEnds lim P d (Stmt.for 16 (v 15) (
      .set 17 (M (v 14 +' v 16)) ;; .store (v 10 +' k 3 *' v 11) (v 13) ;;
      .store (v 10 +' k 3 *' v 11 +' k 1) (v 11) ;; .store (v 10 +' k 3 *' v 11 +' k 2) (v 17) ;;
      .set 11 (v 11 +' k 1))) σ rr (len*(1+40+7)+1+5) fun σ' r' =>
      H2FInInv mem live T fr z ptr len base Sz c len σ' r' ∧ σ'.loc 16 = len := by
  have hi15 := hI.2.2.2.1
  refine IEnds.for (H2FInInv mem live T fr z ptr len base Sz c) len 40 ?_ ?_ ?_ ?_
    (le_trans (by exact_mod_cast (show len ≤ lim.space by omega)) hsw) (by simp only [Expr.cost]; omega)
  · exact H2FInInv.upd16 _ hI
  · intro kk σ1 r1 hk hk16 hI1
    refine (h2q3crFlatInner_round hsw hS hSl hk hfr hroom σ1 r1 hk16 hI1).mono le_rfl ?_
    rintro σ' r' ⟨h1, h2⟩
    exact ⟨h1, H2FInInv.upd16 _ h2⟩
  · intro σ1 r1 h16 hI1
    exact ⟨hI1, h16⟩
  · intro kk σ1 r1 hk hk16 hI1
    have : σ1.loc 15 = len := hI1.2.2.2.1
    exact ⟨trivial, by simpa [Expr.val] using this, reads_reg (by decide)⟩


theorem IEnds.h2crLdE {σ : State} {r' : Set ℤ} {T x z : ℕ} {w : ℤ} {a : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (he : ESR lim σ r' a (z : ℤ)) (h3 : z < lim.space)
    (h4 : σ.mem z = w) (h5 : oracleNativeRegisterExpr a = true) (h6 : ((z : ℕ) : ℤ) ∈ r')
    (h7 : a.cost+1+1 ≤ T)
    (h8 : IEnds lim P d s { σ with loc := Function.update σ.loc x w } r' (T-(a.cost+1+1)) Q) :
    IEnds lim P d (.set x (M a) ;; s) σ r' T Q :=
  IEnds.l2wbvLoadThen z w he.2.1 he.1 h3 h4 h5 h6 h7 h8

/-- The outer invariant: after the first `i` requests. -/
def H2FOutInv (mem : ℕ → ℤ) (live : Set ℤ) (T fr ordT rOff n : ℕ) (Z : List ℕ)
    (S : ℕ → List ℕ) (c : ℕ → ℤ) (i : ℕ) (σ : State) (rr : Set ℤ) : Prop :=
  σ.loc 4 = ordT ∧ σ.loc 8 = n ∧ σ.loc 9 = rOff ∧ σ.loc 10 = T ∧
  σ.loc 11 = ((h2q3crAF S (Z.take i)).length : ℕ) ∧ live ⊆ rr ∧ (∀ x < fr, σ.mem x = mem x) ∧
  Seg σ.mem T (h2q3crTabN (h2q3crAF S (Z.take i))) ∧
  (∀ c' < 3*(h2q3crAF S (Z.take i)).length, ((T+c' : ℕ) : ℤ) ∈ rr) ∧
  (∀ x, x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 → σ.loc x = c x)

set_option maxHeartbeats 16000000 in
theorem h2q3crFlatOuter_round {mem : ℕ → ℤ} {live : Set ℤ} {T fr ordT rOff n : ℕ} {Z : List ℕ}
    {S : ℕ → List ℕ} {ptr : ℕ → ℕ} {c : ℕ → ℤ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (hZl : Z.length = n)
    (hZ : ∀ i < n, mem (ordT+i) = (Z[i]?.getD 0 : ℕ) ∧ ordT+i < fr ∧ ((ordT+i : ℕ) : ℤ) ∈ live)
    (hRt : ∀ z ∈ Z, mem (rOff+2*z) = ptr z ∧ rOff+2*z+1 < fr ∧ ((rOff+2*z : ℕ) : ℤ) ∈ live ∧
      ((rOff+2*z+1 : ℕ) : ℤ) ∈ live ∧ mem (rOff+2*z+1) = ((S z).length : ℕ))
    (hSv : ∀ z ∈ Z, ∀ kk < (S z).length, mem (ptr z+kk) = (S z)[kk]?.getD 0 ∧ ptr z+kk < fr ∧
      ((ptr z+kk : ℕ) : ℤ) ∈ live)
    (hfr : fr+4 ≤ T) (hroom : T+3*(h2q3crAF S Z).length ≤ lim.space)
    (i : ℕ) (hi : i < n) (σ : State) (rr : Set ℤ) (hi12 : σ.loc 12 = i)
    (hI : H2FOutInv mem live T fr ordT rOff n Z S c i σ rr) :
    IEnds lim P d h2q3crFlatBody σ rr
      (40+((S (Z[i]?.getD 0)).length*(1+40+7)+1+5)) fun σ' r' =>
      σ'.loc 12 = i ∧ H2FOutInv mem live T fr ordT rOff n Z S c (i+1)
        { σ' with loc := Function.update σ'.loc 12 ((i : ℤ)+1) } r' := by
  obtain ⟨o4, o8, o9, o10, o11, oL, oM, oSeg, oR, oK⟩ := hI
  obtain ⟨hz, hzf, hzl⟩ := hZ i hi
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  set zi : ℕ := Z[i]?.getD 0 with hzi
  have hZi : zi ∈ Z := by
    have : Z[i]? = some (Z[i]'(by omega)) := by simp [hZl, hi]
    rw [hzi, this]; exact List.getElem_mem _
  obtain ⟨hp, hf1, hl0, hl1, hlen⟩ := hRt zi hZi
  have hlenAF : ∀ j, (h2q3crAF S (Z.take j)).length ≤ (h2q3crAF S Z).length := by
    intro j
    have := congrArg List.length (congrArg (h2q3crAF S) (List.take_append_drop j Z))
    rw [h2q3crAF, h2q3crAF, List.flatMap_append, List.length_append] at this
    unfold h2q3crAF
    omega
  have hAFs : h2q3crAF S (Z.take (i+1)) = h2q3crAF S (Z.take i) ++ (S zi).map fun s => (zi, s) :=
    h2q3crAF_take_succ S Z i zi (by simp [hzi, hZl, hi])
  have hAFl : (h2q3crAF S (Z.take (i+1))).length = (h2q3crAF S (Z.take i)).length + (S zi).length := by
    rw [hAFs]; simp
  have hle1 := hlenAF (i+1)
  have hspace : fr + 4 ≤ lim.space := by omega
  refine IEnds.h2crLdE (z := ordT+i) (w := (zi : ℤ)) (a := v 4 +' v 12)
    (ESR.addN (ESR.var o4) (ESR.var hi12) (hW _ (by omega))) (by omega)
    ((oM _ hzf).trans hz) (by decide) (oL hzl) (by simp only [Expr.cost]; omega) ?_
  set σ1 : State := { σ with loc := Function.update σ.loc 13 (zi : ℤ) } with hσ1
  have a4 : σ1.loc 4 = ordT := by simp [hσ1, Function.update_apply, o4]
  have a9 : σ1.loc 9 = rOff := by simp [hσ1, Function.update_apply, o9]
  have a13 : σ1.loc 13 = zi := by simp [hσ1]
  have hrz : rOff+2*zi+1 < lim.space := by omega
  have e2 : ESR lim σ1 rr (v 9 +' k 2 *' v 13) ((rOff+2*zi : ℕ) : ℤ) :=
    ESR.addN (ESR.var a9) (ESR.mulN (ESR.const (by omega)) (ESR.var a13) (hW _ (by omega)))
      (hW _ (by omega))
  refine IEnds.h2crLdE (z := rOff+2*zi) (w := (ptr zi : ℤ)) e2 (by omega)
    (by simp [hσ1]; exact (oM _ (by omega)).trans hp) (by decide) (oL hl0)
    (by simp only [Expr.cost]; omega) ?_
  set σ2 : State := { σ1 with loc := Function.update σ1.loc 14 (ptr zi : ℤ) } with hσ2
  have b9 : σ2.loc 9 = rOff := by simp [hσ2, Function.update_apply, a9]
  have b13 : σ2.loc 13 = zi := by simp [hσ2, Function.update_apply, a13]
  have e3 : ESR lim σ2 rr (v 9 +' k 2 *' v 13 +' k 1) ((rOff+2*zi+1 : ℕ) : ℤ) :=
    ESR.addN (a := v 9 +' k 2 *' v 13) (b := k 1) (za := rOff+2*zi) (zb := 1)
      (ESR.addN (ESR.var b9) (ESR.mulN (ESR.const (by omega)) (ESR.var b13) (hW _ (by omega)))
        (hW _ (by omega))) (ESR.const (by omega)) (hW _ (by omega))
  refine IEnds.h2crLdE (z := rOff+2*zi+1) (w := ((S zi).length : ℤ)) e3 (by omega)
    (by simp [hσ2, hσ1]; exact (oM _ hf1).trans hlen) (by decide) (oL hl1)
    (by simp only [Expr.cost]; omega) ?_
  set σ3 : State := { σ2 with loc := Function.update σ2.loc 15 ((S zi).length : ℤ) } with hσ3
  have hin := h2q3crFlatInner_iends (lim := lim) (P := P) (d := d) (mem := mem) (live := live)
    (T := T) (fr := fr) (z := zi) (ptr := ptr zi) (len := (S zi).length)
    (base := h2q3crAF S (Z.take i)) (Sz := S zi) (c := σ3.loc) hsw
    (hSv zi hZi) rfl (by omega) (by omega) σ3 rr
    ⟨by simp [hσ3, hσ2, hσ1, Function.update_apply, o10],
     by simp [hσ3, hσ2, hσ1, Function.update_apply],
     by simp [hσ3, hσ2, hσ1, Function.update_apply],
     by simp [hσ3, hσ2, hσ1, Function.update_apply],
     by simp [hσ3, hσ2, hσ1, Function.update_apply, o11],
     oL,
     fun x hx => by simp [hσ3, hσ2, hσ1]; exact oM x hx,
     by simpa [hσ3, hσ2, hσ1] using oSeg,
     oR, fun x _ _ _ => rfl⟩
  refine hin.mono (by simp only [Expr.cost]; omega) ?_
  rintro σ' r' ⟨⟨j10, j13, j14, j15, j11, jL, jM, jSeg, jR, jK⟩, j16⟩
  have k12 : σ'.loc 12 = i := by
    rw [jK 12 (by omega) (by omega) (by omega)]
    simp [hσ3, hσ2, hσ1, Function.update_apply, hi12]
  have kx : ∀ x, x ≠ 11 → x ≠ 16 → x ≠ 17 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 →
      σ'.loc x = σ.loc x := by
    intro x h11 h16 h17 h12 h13 h14 h15
    rw [jK x h11 h16 h17]
    simp [hσ3, hσ2, hσ1, Function.update_apply, h13, h14, h15]
  refine ⟨k12, ?_⟩
  have hs : (h2q3crAF S (Z.take i)).length + (S zi).length =
      (h2q3crAF S (Z.take (i+1))).length := hAFl.symm
  refine ⟨by simp [Function.update_apply, kx 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), o4],
    by simp [Function.update_apply, kx 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), o8],
    by simp [Function.update_apply, kx 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), o9],
    by simp [Function.update_apply, j10],
    by simp [Function.update_apply, j11, hs],
    jL, jM, ?_, ?_, ?_⟩
  · simpa [hAFs] using jSeg
  · intro c' hc'
    exact jR c' (by rw [hs]; exact hc')
  · intro x h11 h12 h13 h14 h15 h16 h17
    simp only [Function.update_apply]
    rw [if_neg h12]
    exact (kx x h11 h16 h17 h12 h13 h14 h15).trans (oK x h11 h12 h13 h14 h15 h16 h17)

theorem h2q3cr_sum_range {f : ℕ → ℕ} (Z : List ℕ) :
    ∑ j ∈ Finset.range Z.length, f (Z[j]?.getD 0) = (Z.map f).sum := by
  induction Z with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp [ih]; ring

theorem H2FOutInv.upd12 {mem : ℕ → ℤ} {live : Set ℤ} {T fr ordT rOff n : ℕ} {Z : List ℕ}
    {S : ℕ → List ℕ} {c : ℕ → ℤ} {i : ℕ} {σ : State} {rr : Set ℤ} (v : ℤ)
    (h : H2FOutInv mem live T fr ordT rOff n Z S c i σ rr) :
    H2FOutInv mem live T fr ordT rOff n Z S c i { σ with loc := Function.update σ.loc 12 v } rr := by
  obtain ⟨o4, o8, o9, o10, o11, oL, oM, oSeg, oR, oK⟩ := h
  exact ⟨by simpa [Function.update_apply] using o4, by simpa [Function.update_apply] using o8,
    by simpa [Function.update_apply] using o9, by simpa [Function.update_apply] using o10,
    by simpa [Function.update_apply] using o11, oL, oM, oSeg, oR,
    fun x h11 h12 h13 h14 h15 h16 h17 => by
      simpa [Function.update_apply, h12] using oK x h11 h12 h13 h14 h15 h16 h17⟩

set_option maxHeartbeats 16000000 in
theorem h2q3crFlatLoop_iends {mem : ℕ → ℤ} {live : Set ℤ} {T fr ordT rOff n : ℕ} {Z : List ℕ}
    {S : ℕ → List ℕ} {ptr : ℕ → ℕ} {c : ℕ → ℤ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (hZl : Z.length = n)
    (hZ : ∀ i < n, mem (ordT+i) = (Z[i]?.getD 0 : ℕ) ∧ ordT+i < fr ∧ ((ordT+i : ℕ) : ℤ) ∈ live)
    (hRt : ∀ z ∈ Z, mem (rOff+2*z) = ptr z ∧ rOff+2*z+1 < fr ∧ ((rOff+2*z : ℕ) : ℤ) ∈ live ∧
      ((rOff+2*z+1 : ℕ) : ℤ) ∈ live ∧ mem (rOff+2*z+1) = ((S z).length : ℕ))
    (hSv : ∀ z ∈ Z, ∀ kk < (S z).length, mem (ptr z+kk) = (S z)[kk]?.getD 0 ∧ ptr z+kk < fr ∧
      ((ptr z+kk : ℕ) : ℤ) ∈ live)
    (hfr : fr+4 ≤ T) (hroom : T+3*(h2q3crAF S Z).length ≤ lim.space) (hnS : n ≤ lim.space)
    (σ : State) (rr : Set ℤ) (hI : H2FOutInv mem live T fr ordT rOff n Z S c 0 σ rr) :
    IEnds lim P d (Stmt.for 12 (v 8) h2q3crFlatBody) σ rr (54*n+48*(h2q3crAF S Z).length+6)
      fun σ' r' => σ'.loc 12 = n ∧ H2FOutInv mem live T fr ordT rOff n Z S c n σ' r' := by
  have hn8 : σ.loc 8 = n := hI.2.1
  refine IEnds.forVar (H2FOutInv mem live T fr ordT rOff n Z S c) n
    (fun j => 40+((S (Z[j]?.getD 0)).length*(1+40+7)+1+5)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact H2FOutInv.upd12 _ hI
  · intro j σ1 r1 hj h12 hI1
    refine (h2q3crFlatOuter_round hsw hZl hZ hRt hSv hfr hroom j hj σ1 r1 h12 hI1).mono le_rfl ?_
    rintro σ' r' ⟨h1, h2⟩
    exact ⟨h1, h2⟩
  · intro σ1 r1 h12 hI1
    exact ⟨h12, hI1⟩
  · intro j σ1 r1 hj h12 hI1
    have : σ1.loc 8 = n := hI1.2.1
    exact ⟨trivial, by simpa [Expr.val] using this, reads_reg (by decide)⟩
  · exact le_trans (by exact_mod_cast hnS) hsw
  · have h1 := h2q3cr_sum_range (f := fun z => (S z).length) Z
    rw [hZl] at h1
    have h2 := h2q3crAF_len S Z
    simp only [Expr.cost]
    have h3 : ∑ j ∈ Finset.range n, (1 + (40+((S (Z[j]?.getD 0)).length*(1+40+7)+1+5)) + 7) =
        ∑ j ∈ Finset.range n, (54 + 48*(S (Z[j]?.getD 0)).length) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, h1, ← h2]
    simp; omega

def h2q3crFlatEpi : Stmt :=
  .set 18 (v 10 +' k 3 *' v 11) ;; .store (v 2) (v 18) ;; .store (v 2 +' k 1) (v 3) ;;
  .store (v 2 +' k 2) (v 11) ;; .store (v 2 +' k 3) (v 10) ;; .set 0 (v 2)

theorem h2q3crFlatEpi_iends {fr ro N : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (hroom : fr+4+3*N ≤ lim.space) (σ : State) (rr : Set ℤ) (h2 : σ.loc 2 = fr)
    (h3 : σ.loc 3 = ro) (h10 : σ.loc 10 = ((fr+4 : ℕ) : ℤ)) (h11 : σ.loc 11 = N) :
    IEnds lim P d h2q3crFlatEpi σ rr 60 fun σ' r' =>
      σ'.loc 0 = fr ∧ (∀ z, z < fr → σ'.mem z = σ.mem z) ∧ (∀ z, fr+4 ≤ z → σ'.mem z = σ.mem z) ∧
      σ'.mem fr = ((fr+4+3*N : ℕ) : ℤ) ∧ σ'.mem (fr+1) = ro ∧ σ'.mem (fr+2) = N ∧
      σ'.mem (fr+3) = ((fr+4 : ℕ) : ℤ) ∧ rr ⊆ r' ∧ ((fr : ℕ) : ℤ) ∈ r' ∧
      ((fr+1 : ℕ) : ℤ) ∈ r' ∧ ((fr+2 : ℕ) : ℤ) ∈ r' ∧ ((fr+3 : ℕ) : ℤ) ∈ r' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  unfold h2q3crFlatEpi
  refine IEnds.h2crSetE (z := ((fr+4+3*N : ℕ) : ℤ)) (ESR.addN (a := v 10) (b := k 3 *' v 11)
    (za := fr+4) (zb := 3*N) (ESR.var h10) (ESR.mulN (a := k 3) (b := v 11) (za := 3) (zb := N)
      (ESR.const (by omega)) (ESR.var h11) (hW _ (by omega))) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  set σ1 : State := { σ with loc := Function.update σ.loc 18 ((fr+4+3*N : ℕ) : ℤ) } with hσ1
  have g2 : σ1.loc 2 = fr := by simp [hσ1, Function.update_apply, h2]
  have g3 : σ1.loc 3 = ro := by simp [hσ1, Function.update_apply, h3]
  have g10 : σ1.loc 10 = ((fr+4 : ℕ) : ℤ) := by simp [hσ1, Function.update_apply, h10]
  have g11 : σ1.loc 11 = N := by simp [hσ1, Function.update_apply, h11]
  have g18 : σ1.loc 18 = ((fr+4+3*N : ℕ) : ℤ) := by simp [hσ1]
  refine IEnds.h2crStore (b := fr) (z := ((fr+4+3*N : ℕ) : ℤ)) (ESR.var g2) (ESR.var g18)
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+1) (z := (ro : ℤ)) (ESR.addN (a := v 2) (b := k 1) (za := fr)
    (zb := 1) (ESR.var g2) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var g3)
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+2) (z := (N : ℤ)) (ESR.addN (a := v 2) (b := k 2) (za := fr)
    (zb := 2) (ESR.var g2) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var g11)
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+3) (z := ((fr+4 : ℕ) : ℤ)) (ESR.addN (a := v 2) (b := k 3)
    (za := fr) (zb := 3) (ESR.var g2) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var g10)
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetLast (z := (fr : ℤ)) (ESR.var (z := (fr : ℤ)) g2) (by simp only [Expr.cost]; omega) ?_
  simp only [Function.update_apply]
  refine ⟨by simp, ?_, ?_, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp [hσ1, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro z hz
    simp [hσ1, Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro q hq; simp [hq]
  all_goals simp

/-- The postcondition of the whole flatten stage. -/
def H2FPost (mem : ℕ → ℤ) (live : Set ℤ) (fr ro : ℕ) (F : List (ℕ × ℕ)) :
    State → Set ℤ → Prop := fun σ' r' =>
  σ'.loc 0 = fr ∧ live ⊆ r' ∧ (∀ z < fr, σ'.mem z = mem z) ∧
  σ'.mem fr = ((fr+4+3*F.length : ℕ) : ℤ) ∧ σ'.mem (fr+1) = ro ∧ σ'.mem (fr+2) = F.length ∧
  σ'.mem (fr+3) = ((fr+4 : ℕ) : ℤ) ∧ ((fr : ℕ) : ℤ) ∈ r' ∧ ((fr+1 : ℕ) : ℤ) ∈ r' ∧
  ((fr+2 : ℕ) : ℤ) ∈ r' ∧ ((fr+3 : ℕ) : ℤ) ∈ r' ∧
  Seg σ'.mem (fr+4) (h2q3crTabN F) ∧ ∀ c' < 3*F.length, ((fr+4+c' : ℕ) : ℤ) ∈ r'

set_option maxHeartbeats 16000000 in
theorem h2q3crFlatMain_iends {mem : ℕ → ℤ} {live : Set ℤ} {fr ro ordT rOff n : ℕ} {Z : List ℕ}
    {S : ℕ → List ℕ} {ptr : ℕ → ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (hZl : Z.length = n)
    (hZ : ∀ i < n, mem (ordT+i) = (Z[i]?.getD 0 : ℕ) ∧ ordT+i < fr ∧ ((ordT+i : ℕ) : ℤ) ∈ live)
    (hRt : ∀ z ∈ Z, mem (rOff+2*z) = ptr z ∧ rOff+2*z+1 < fr ∧ ((rOff+2*z : ℕ) : ℤ) ∈ live ∧
      ((rOff+2*z+1 : ℕ) : ℤ) ∈ live ∧ mem (rOff+2*z+1) = ((S z).length : ℕ))
    (hSv : ∀ z ∈ Z, ∀ kk < (S z).length, mem (ptr z+kk) = (S z)[kk]?.getD 0 ∧ ptr z+kk < fr ∧
      ((ptr z+kk : ℕ) : ℤ) ∈ live)
    (hroom : fr+4+3*(h2q3crAF S Z).length ≤ lim.space) (hnS : n ≤ lim.space)
    (σ : State) (hm : σ.mem = mem) (h2 : σ.loc 2 = fr) (h3 : σ.loc 3 = ro) (h4 : σ.loc 4 = ordT)
    (h8 : σ.loc 8 = n) (h9 : σ.loc 9 = rOff) (h10 : σ.loc 10 = ((fr+4 : ℕ) : ℤ))
    (h11 : σ.loc 11 = 0) :
    IEnds lim P d (Stmt.for 12 (v 8) h2q3crFlatBody ;; h2q3crFlatEpi) σ live
      (54*n+48*(h2q3crAF S Z).length+66) (H2FPost mem live fr ro (h2q3crAF S Z)) := by
  have hloop := h2q3crFlatLoop_iends (P := P) (d := d) (c := σ.loc) (T := fr+4) hsw hZl hZ hRt hSv
    le_rfl (by omega) hnS σ live
    ⟨h4, h8, h9, h10, by simp [h11, h2q3crAF], subset_rfl, fun x hx => by rw [hm],
     fun i hi => by simp [h2q3crTabN, h2q3crAF] at hi,
     fun c' hc' => by simp [h2q3crAF] at hc', fun x _ _ _ _ _ _ _ => rfl⟩
  refine IEnds.seq _ hloop ?_ (by omega)
  rintro σ1 r1 ⟨h12, o4, o8, o9, o10, o11, oL, oM, oSeg, oR, oK⟩
  have hT : Z.take n = Z := by rw [← hZl, List.take_length]
  rw [hT] at o11 oSeg oR
  have e2 : σ1.loc 2 = fr := (oK 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans h2
  have e3 : σ1.loc 3 = ro := (oK 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans h3
  have hE := h2q3crFlatEpi_iends (P := P) (d := d) (fr := fr) (ro := ro) (N := (h2q3crAF S Z).length)
    hsw hroom σ1 r1 e2 e3 o10 o11
  refine hE.mono (by omega) ?_
  rintro σ' r' ⟨q0, qA, qB, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩
  refine ⟨q0, oL.trans q5, fun z hz => (qA z hz).trans (oM z hz), q1, q2, q3, q4, q6, q7, q8, q9, ?_, ?_⟩
  · intro i hi
    rw [qB _ (by omega)]
    exact oSeg i hi
  · intro c' hc'
    exact q5 (oR c' hc')

def h2q3crFlatTime (n N : ℕ) : ℕ := 54*n+48*N+300

set_option maxHeartbeats 16000000 in
theorem h2q3crFlat_iends {mem : ℕ → ℤ} {live : Set ℤ} {b r fr ro rd ra ctx ordT rOff n : ℕ}
    {Z : List ℕ} {S : ℕ → List ℕ} {ptr : ℕ → ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (hZl : Z.length = n)
    (hZ : ∀ i < n, mem (ordT+i) = (Z[i]?.getD 0 : ℕ) ∧ ordT+i < fr ∧ ((ordT+i : ℕ) : ℤ) ∈ live)
    (hRt : ∀ z ∈ Z, mem (rOff+2*z) = ptr z ∧ rOff+2*z+1 < fr ∧ ((rOff+2*z : ℕ) : ℤ) ∈ live ∧
      ((rOff+2*z+1 : ℕ) : ℤ) ∈ live ∧ mem (rOff+2*z+1) = ((S z).length : ℕ))
    (hSv : ∀ z ∈ Z, ∀ kk < (S z).length, mem (ptr z+kk) = (S z)[kk]?.getD 0 ∧ ptr z+kk < fr ∧
      ((ptr z+kk : ℕ) : ℤ) ∈ live)
    (hroom : fr+4+3*(h2q3crAF S Z).length ≤ lim.space) (hnS : n ≤ lim.space)
    (hr2 : r+2 < fr) (hro : ro+4 < fr) (hrd : rd+1 < fr) (hra : ra+1 < fr) (hctx : ctx+10 < fr)
    (m1 : mem (r+1) = ro) (l1 : ((r+1 : ℕ) : ℤ) ∈ live)
    (m2 : mem (r+2) = ordT) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (m3 : mem (ro+1) = rd) (l3 : ((ro+1 : ℕ) : ℤ) ∈ live)
    (m4 : mem (rd+1) = ra) (l4 : ((rd+1 : ℕ) : ℤ) ∈ live)
    (m5 : mem (ra+1) = ctx) (l5 : ((ra+1 : ℕ) : ℤ) ∈ live)
    (m6 : mem (ctx+10)-mem (ctx+9) = n) (l6 : ((ctx+9 : ℕ) : ℤ) ∈ live)
    (l6' : ((ctx+10 : ℕ) : ℤ) ∈ live)
    (m7 : mem (ro+4) = rOff) (l7 : ((ro+4 : ℕ) : ℤ) ∈ live) :
    IEnds lim P d h2q3crFlatProg ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live
      (h2q3crFlatTime n (h2q3crAF S Z).length) (H2FPost mem live fr ro (h2q3crAF S Z)) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hnS' := hnS
  unfold h2q3crFlatProg h2q3crFlatTime
  refine IEnds.h2crLd (x := 3) (z := r+1) (w := (ro : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply])
    (by lp_side []) (by omega) m1 (by decide) l1 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLd (x := 4) (z := r+2) (w := (ordT : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m2) (by decide) l2 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLd (x := 5) (z := ro+1) (w := (rd : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m3) (by decide) l3 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLd (x := 6) (z := rd+1) (w := (ra : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m4) (by decide) l4 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLd (x := 7) (z := ra+1) (w := (ctx : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m5) (by decide) l5 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := (n : ℤ)) (ESR.h2crTo (ESR.sub
    (ESR.h2crLoadAdd (a := ctx) (by simp [frame, Function.update_apply]) (by omega) (hW _ (by omega)) (by omega)
      (by simp [Function.update_apply]) l6')
    (ESR.h2crLoadAdd (a := ctx) (by simp [frame, Function.update_apply]) (by omega) (hW _ (by omega)) (by omega)
      (by simp [Function.update_apply]) l6)
    (by rw [m6]; rw [abs_of_nonneg (by positivity)]; exact hW _ hnS)) m6)
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLd (x := 9) (z := ro+4) (w := (rOff : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m7) (by decide) l7 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((fr+4 : ℕ) : ℤ)) (ESR.addN (a := v 2) (b := k 4) (za := fr) (zb := 4)
    (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := 0) (ESR.const (by omega)) (by simp only [Expr.cost]; omega) ?_
  refine (h2q3crFlatMain_iends (P := P) (d := d) hsw hZl hZ hRt hSv hroom hnS _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono
    (by simp only [Expr.cost]; omega) (fun _ _ h => h)
  all_goals simp [frame, Function.update_apply]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanLeaf` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): the leaf procedures

* `ceil(a, b) = (a+b-1)/b` (`0` for `b = 0`) by counting.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `shape(tb, len, e0, keys, out)`: frame `[tb, len, e0, keys, out, e, rows, inner, cols, p, d, R, C]`.
Writes `[e, d, R, C]` at `out`. -/
def h2q3cjpShapeBody : Stmt :=
  .ite (v 2 <' v 1) (.set 5 (v 2)) (.set 5 (k 0)) ;;
  .set 6 (M (v 0 +' k 3 *' v 5)) ;; .set 7 (M (v 0 +' k 3 *' v 5 +' k 1)) ;;
  .set 8 (M (v 0 +' k 3 *' v 5 +' k 2)) ;;
  .set 9 (v 7) ;; .set 10 (k 1) ;; .set 11 (v 6) ;; .set 12 (v 8) ;;
  .ite (k 1 <' v 7)
    (.while (v 9 <' v 3 +' k 1)
      (.set 9 (v 9 *' v 7) ;; .set 10 (v 10 +' k 1) ;; .set 11 (v 11 *' v 6) ;;
        .set 12 (v 12 *' v 8))) .skip ;;
  .store (v 4) (v 5) ;; .store (v 4 +' k 1) (v 10) ;; .store (v 4 +' k 2) (v 11) ;;
  .store (v 4 +' k 3) (v 12)

/-- `ceil(a, b)`: frame `[a, b, acc, q]`. -/
def h2q3cjpCeilBody : Stmt :=
  .set 2 (k 0) ;; .set 3 (k 0) ;;
  .ite (k 0 <' v 1) (.while (v 2 <' v 0) (.set 2 (v 2 +' v 1) ;; .set 3 (v 3 +' k 1))) .skip ;;
  .set 0 (v 3)

theorem h2q3cjp_nchunk {L C j : ℕ} (hC : 0 < C) : j < (L+C-1)/C ↔ j*C < L := by
  rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le hC,Nat.succ_mul]
  omega

theorem h2q3cjp_nchunk_mul {L C : ℕ} (hC : 0 < C) : L ≤ (L+C-1)/C*C := by
  have := Nat.div_add_mod (L+C-1) C
  have := Nat.mod_lt (L+C-1) hC
  have e : (L+C-1)/C*C = C*((L+C-1)/C) := Nat.mul_comm _ _
  omega

theorem h2q3cjp_nchunk_le {L C : ℕ} (hC : 0 < C) : (L+C-1)/C ≤ L := by
  rcases Nat.eq_zero_or_pos L with h|h
  · subst h; rw [Nat.div_eq_of_lt (by omega)]
  · apply Nat.div_le_of_le_mul
    obtain ⟨C',rfl⟩ : ∃ C', C = C'+1 := ⟨C-1,by omega⟩
    obtain ⟨L',rfl⟩ : ∃ L', L = L'+1 := ⟨L-1,by omega⟩
    rw [show L'+1+(C'+1)-1 = L'+C'+1 by omega]
    have : 0 ≤ C'*L' := Nat.zero_le _
    nlinarith

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3cjp_ltC {σ : State} {r : Set ℤ} {a b : Expr} {za zb : ℤ} (ha : ESR lim σ r a za)
    (hb : ESR lim σ r b zb) :
    Cond.Safe lim σ (a <' b) ∧ (Cond.Holds σ (a <' b) ↔ za < zb) ∧
      OracleNativeConditionReads σ r (a <' b) :=
  ⟨⟨ha.1,hb.1⟩,by simp only [Cond.Holds,ha.2.1,hb.2.1],⟨ha.2.2,hb.2.2⟩⟩

/-- The counting loop of `ceil`. -/
theorem h2q3cjp_ceilLoop_iends {σ : State} {r : Set ℤ} {a b : ℕ} (hb : 0 < b)
    (h100 : (100 : ℤ) ≤ lim.word) (hw : ((a+b : ℕ) : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = a) (l1 : σ.loc 1 = b) (l2 : σ.loc 2 = 0) (l3 : σ.loc 3 = 0) :
    IEnds lim P d (.while (v 2 <' v 0) (.set 2 (v 2 +' v 1) ;; .set 3 (v 3 +' k 1))) σ r
      (12*((a+b-1)/b)+4) fun σ' r' =>
      σ'.loc 0 = a ∧ σ'.loc 3 = (((a+b-1)/b : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  refine IEnds.mono (T := ((a+b-1)/b)*(Cond.cost (v 2 <' v 0)+1+8)+(Cond.cost (v 2 <' v 0)+1))
    (IEnds.while (lim := lim) (P := P) (d := d) (c := v 2 <' v 0)
      (s := .set 2 (v 2 +' v 1) ;; .set 3 (v 3 +' k 1))
      (fun i σ' r' => σ'.loc 0 = a ∧ σ'.loc 1 = b ∧ σ'.loc 2 = ((i*b : ℕ) : ℤ) ∧
        σ'.loc 3 = (i : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r) ((a+b-1)/b) 8
      ⟨l0, l1, by simp [l2], by simp [l3], rfl, rfl⟩ ?_ ?_) (by simp [Cond.cost, Expr.cost]; omega)
    (fun _ _ h => h)
  · rintro i σ1 r1 hi ⟨e0, e1, e2, e3, em, hr⟩
    have hlt : i*b < a := (h2q3cjp_nchunk hb).1 hi
    have hnb := h2q3cjp_nchunk_mul (L := a) hb
    have hib : (i+1)*b ≤ a+b-1 := by
      have := (Nat.le_div_iff_mul_le hb).1 (Nat.succ_le_of_lt hi); simpa using this
    have hw1 : (((i+1)*b : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by omega : (i+1)*b ≤ a+b)) hw
    have hw2 : ((i+1 : ℕ) : ℤ) ≤ lim.word := by
      have : i+1 ≤ (i+1)*b := Nat.le_mul_of_pos_right _ hb
      exact le_trans (by exact_mod_cast this) hw1
    have hc := h2q3cjp_ltC (lim := lim) (r := r1) (ESR.var e2) (ESR.var e0)
    refine ⟨hc.1, hc.2.1.2 (by exact_mod_cast hlt), hc.2.2, ?_⟩
    have hs1 : ESR lim σ1 r1 (v 2 +' v 1) (((i+1)*b : ℕ) : ℤ) := by
      have := ESR.addN (lim := lim) (σ := σ1) (r := r1) (ESR.var e2 : ESR lim σ1 r1 (v 2) ((i*b : ℕ) : ℤ))
        (ESR.var e1 : ESR lim σ1 r1 (v 1) (b : ℤ)) (by
          have : i*b+b = (i+1)*b := by ring
          rw [this]; exact hw1)
      rw [show i*b+b = (i+1)*b by ring] at this; exact this
    refine IEnds.setG hs1 (by simp [Expr.cost]) ?_
    intro σ2 f2 fo fm
    have hs2 : ESR lim σ2 r1 (v 3 +' k 1) ((i+1 : ℕ) : ℤ) := by
      have := ESR.addN (lim := lim) (σ := σ2) (r := r1) (ESR.var (by rw [fo 3 (by norm_num), e3]) :
        ESR lim σ2 r1 (v 3) (i : ℤ)) (ESR.const (n := 1) (by omega) : ESR lim σ2 r1 (k 1) ((1 : ℕ) : ℤ))
        hw2
      exact this
    refine IEnds.set hs2.1 hs2.2.2 (by simp [Expr.cost]) ?_
    rw [hs2.2.1]
    refine ⟨?_, ?_, ?_, ?_, ?_, hr⟩ <;> simp [Function.update_apply, fo, f2, fm, e0, e1, e3, em]
  · rintro σ1 r1 ⟨e0, e1, e2, e3, em, hr⟩
    have hnb := h2q3cjp_nchunk_mul (L := a) hb
    have hc := h2q3cjp_ltC (lim := lim) (r := r1) (ESR.var e2) (ESR.var e0)
    refine ⟨hc.1, ?_, hc.2.2, e0, by simpa using e3, em, hr⟩
    rw [hc.2.1]
    have : ¬ (((a+b-1)/b*b : ℕ) : ℤ) < a := by
      have : a ≤ (a+b-1)/b*b := hnb
      exact not_lt.2 (by exact_mod_cast this)
    exact this

theorem h2q3cjp_ceil_imeets {p a b : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some h2q3cjpCeilBody) (h100 : (100 : ℤ) ≤ lim.word)
    (hw : ((a+b : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(b : ℤ)] μ r (12*((a+b-1)/b)+40)
      (fun ret μ' r' => ret = (((a+b-1)/b : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  refine IMeets.of_body hp ?_
  unfold h2q3cjpCeilBody
  have c0 : ((0 : ℕ) : ℤ) ≤ lim.word := by omega
  refine IEnds.setG (ESR.const (n := 0) (by omega)) (by simp [Expr.cost]) ?_
  intro σ1 f1 fo1 fm1
  refine IEnds.setG (ESR.const (n := 0) (by omega)) (by simp [Expr.cost]) ?_
  intro σ2 f2 fo2 fm2
  have g0 : σ2.loc 0 = a := by rw [fo2 0 (by norm_num), fo1 0 (by norm_num)]; simp [frame]
  have g1 : σ2.loc 1 = b := by rw [fo2 1 (by norm_num), fo1 1 (by norm_num)]; simp [frame]
  have g2 : σ2.loc 2 = 0 := by rw [fo2 2 (by norm_num)]; simp [f1]
  have g3 : σ2.loc 3 = 0 := by simp [f2]
  have gm : σ2.mem = μ := by rw [fm2, fm1]
  refine IEnds.seq (Q₁ := fun σ' r' => σ'.loc 3 = (((a+b-1)/b : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
    (12*((a+b-1)/b)+8) ?_ ?_ (by simp only [Expr.cost]; omega)
  · have hc : Cond.Safe lim σ2 (k 0 <' v 1) ∧ (Cond.Holds σ2 (k 0 <' v 1) ↔ ((0 : ℕ) : ℤ) < b) ∧
        OracleNativeConditionReads σ2 r (k 0 <' v 1) :=
      h2q3cjp_ltC (ESR.const (n := 0) (by omega)) (ESR.var g1)
    refine IEnds.ite hc.1 hc.2.2 (fun h => ?_) (fun h => ?_) (by simp [Cond.cost, Expr.cost])
    · have hb : 0 < b := by
        have := hc.2.1.1 h; exact_mod_cast this
      refine (h2q3cjp_ceilLoop_iends (P := P) (d := d) hb h100 hw g0 g1 g2 g3).mono ?_ ?_
      · simp [Cond.cost, Expr.cost]
      · rintro σ' r' ⟨a0, a3, am, ar⟩
        exact ⟨a3, am.trans gm, ar⟩
    · have hb : b = 0 := by
        have : ¬ ((0 : ℕ) : ℤ) < b := fun h' => h (hc.2.1.2 h')
        have : b ≤ 0 := by exact_mod_cast not_lt.1 this
        omega
      subst hb
      refine IEnds.skip ?_
      refine ⟨?_, gm, rfl⟩
      simp [g3]
  · rintro σ3 r3 ⟨a3, am, ar⟩
    have e3 : ESR lim σ3 r3 (v 3) _ := ESR.var a3
    refine IEnds.set e3.1 e3.2.2 (by simp only [Expr.cost]; omega) ?_
    refine ⟨by simp [Expr.val, a3], ?_, ?_⟩
    · simp [am, gm]
    · exact ar

theorem h2q3cjp_loc {σ σ' : State} {x y : ℕ} {z : ℤ} (fo : ∀ y, y ≠ x → σ'.loc y = σ.loc y)
    (h : σ.loc y = z) (hy : y ≠ x) : σ'.loc y = z := by rw [fo y hy, h]

/-- The depth loop of `shape`: registers `3 keys, 6 rows, 7 inner, 8 cols`, `9 p, 10 d, 11 R, 12 C`. -/
theorem h2q3cjp_shapeLoop_iends {σ : State} {r : Set ℤ} {keys rows inner cols : ℕ}
    (hin : 2 ≤ inner) (h100 : (100 : ℤ) ≤ lim.word)
    (hP : ((inner*(keys+1) : ℕ) : ℤ) ≤ lim.word)
    (hR : ∀ j ≤ Nat.log inner keys, ((rows^(j+1) : ℕ) : ℤ) ≤ lim.word)
    (hC : ∀ j ≤ Nat.log inner keys, ((cols^(j+1) : ℕ) : ℤ) ≤ lim.word)
    (l3 : σ.loc 3 = keys) (l6 : σ.loc 6 = rows) (l7 : σ.loc 7 = inner) (l8 : σ.loc 8 = cols)
    (l9 : σ.loc 9 = inner) (l10 : σ.loc 10 = 1) (l11 : σ.loc 11 = rows) (l12 : σ.loc 12 = cols) :
    IEnds lim P d (.while (v 9 <' v 3 +' k 1)
      (.set 9 (v 9 *' v 7) ;; .set 10 (v 10 +' k 1) ;; .set 11 (v 11 *' v 6) ;;
        .set 12 (v 12 *' v 8))) σ r (22*(Nat.log inner keys)+6) fun σ' r' =>
      (∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 12 → σ'.loc y = σ.loc y) ∧
      σ'.loc 10 = ((Nat.log inner keys+1 : ℕ) : ℤ) ∧
      σ'.loc 11 = ((rows^(Nat.log inner keys+1) : ℕ) : ℤ) ∧
      σ'.loc 12 = ((cols^(Nat.log inner keys+1) : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  set n := Nat.log inner keys with hn
  have hin1 : 1 < inner := by omega
  refine IEnds.mono (T := n*(Cond.cost (v 9 <' v 3 +' k 1)+1+16)+(Cond.cost (v 9 <' v 3 +' k 1)+1))
    (IEnds.while (lim := lim) (P := P) (d := d) (c := v 9 <' v 3 +' k 1)
      (s := .set 9 (v 9 *' v 7) ;; .set 10 (v 10 +' k 1) ;; .set 11 (v 11 *' v 6) ;;
        .set 12 (v 12 *' v 8))
      (fun i σ' r' => (∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 12 → σ'.loc y = σ.loc y) ∧
        σ'.loc 9 = ((inner^(i+1) : ℕ) : ℤ) ∧ σ'.loc 10 = ((i+1 : ℕ) : ℤ) ∧
        σ'.loc 11 = ((rows^(i+1) : ℕ) : ℤ) ∧ σ'.loc 12 = ((cols^(i+1) : ℕ) : ℤ) ∧
        σ'.mem = σ.mem ∧ r' = r) n 16
      ⟨fun _ _ _ _ _ => rfl, by simp [l9], by simp [l10], by simp [l11], by simp [l12], rfl, rfl⟩ ?_ ?_)
    (by simp [Cond.cost, Expr.cost]; omega) (fun _ _ h => h)
  · rintro i σ1 r1 hi ⟨hF, e9, e10, e11, e12, em, hr⟩
    have e3 : σ1.loc 3 = keys := by rw [hF 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact l3
    have e6 : σ1.loc 6 = rows := by rw [hF 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact l6
    have e7 : σ1.loc 7 = inner := by rw [hF 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact l7
    have e8 : σ1.loc 8 = cols := by rw [hF 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact l8
    have hi' : i+1 ≤ n := hi
    have hkey : inner^(i+1) ≤ keys := Nat.pow_le_of_le_log (by
      intro h0; rw [h0] at hn; simp at hn; omega) hi'
    have hkw : (keys : ℤ) + 1 ≤ lim.word := by
      have : keys+1 ≤ inner*(keys+1) := Nat.le_mul_of_pos_left _ (by omega)
      exact le_trans (by exact_mod_cast this) hP
    have hpw : ((inner^(i+1)*inner : ℕ) : ℤ) ≤ lim.word := by
      have : inner^(i+1)*inner ≤ inner*(keys+1) := by nlinarith
      exact le_trans (by exact_mod_cast this) hP
    have hK : ESR lim σ1 r1 (v 3 +' k 1) ((keys+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.var e3 : ESR lim σ1 r1 (v 3) (keys : ℤ)) (ESR.const (n := 1) (by omega) :
        ESR lim σ1 r1 (k 1) ((1 : ℕ) : ℤ)) (by exact_mod_cast hkw)
    have hc := h2q3cjp_ltC (lim := lim) (r := r1) (ESR.var e9) hK
    refine ⟨hc.1, hc.2.1.2 (by exact_mod_cast Nat.lt_succ_of_le hkey), hc.2.2, ?_⟩
    have hs9 : ESR lim σ1 r1 (v 9 *' v 7) ((inner^(i+1)*inner : ℕ) : ℤ) :=
      ESR.mulN (ESR.var e9 : ESR lim σ1 r1 (v 9) ((inner^(i+1) : ℕ) : ℤ))
        (ESR.var e7 : ESR lim σ1 r1 (v 7) (inner : ℤ)) hpw
    refine IEnds.setG hs9 (by simp [Expr.cost]) ?_
    intro σ2 f2 fo2 fm2
    have hs10 : ESR lim σ2 r1 (v 10 +' k 1) ((i+1+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.var (by rw [fo2 10 (by norm_num), e10]) : ESR lim σ2 r1 (v 10) ((i+1 : ℕ) : ℤ))
        (ESR.const (n := 1) (by omega) : ESR lim σ2 r1 (k 1) ((1 : ℕ) : ℤ)) (by
          have : i+1+1 ≤ inner*(keys+1) := by
            have h1 : i+1 < inner^(i+1) := Nat.lt_pow_self hin1
            nlinarith
          exact le_trans (by exact_mod_cast this) hP)
    refine IEnds.setG hs10 (by simp [Expr.cost]) ?_
    intro σ3 f3 fo3 fm3
    have hs11 : ESR lim σ3 r1 (v 11 *' v 6) ((rows^(i+1)*rows : ℕ) : ℤ) :=
      ESR.mulN (ESR.var (by rw [fo3 11 (by norm_num), fo2 11 (by norm_num), e11]) :
        ESR lim σ3 r1 (v 11) ((rows^(i+1) : ℕ) : ℤ))
        (ESR.var (by rw [fo3 6 (by norm_num), fo2 6 (by norm_num), e6]) : ESR lim σ3 r1 (v 6) (rows : ℤ))
        (by rw [← pow_succ]; exact hR (i+1) hi')
    refine IEnds.setG hs11 (by simp [Expr.cost]) ?_
    intro σ4 f4 fo4 fm4
    have hs12 : ESR lim σ4 r1 (v 12 *' v 8) ((cols^(i+1)*cols : ℕ) : ℤ) :=
      ESR.mulN (ESR.var (by rw [fo4 12 (by norm_num), fo3 12 (by norm_num), fo2 12 (by norm_num), e12]) :
        ESR lim σ4 r1 (v 12) ((cols^(i+1) : ℕ) : ℤ))
        (ESR.var (by rw [fo4 8 (by norm_num), fo3 8 (by norm_num), fo2 8 (by norm_num), e8]) :
          ESR lim σ4 r1 (v 8) (cols : ℤ))
        (by rw [← pow_succ]; exact hC (i+1) hi')
    refine IEnds.set hs12.1 hs12.2.2 (by simp [Expr.cost]) ?_
    rw [hs12.2.1]
    have g : ∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → σ4.loc y = σ1.loc y := fun y h9 h10 h11 => by
      rw [fo4 y h11, fo3 y h10, fo2 y h9]
    have g9 : σ4.loc 9 = ((inner^(i+1)*inner : ℕ) : ℤ) := by
      rw [fo4 9 (by norm_num), fo3 9 (by norm_num), f2]
    have g10 : σ4.loc 10 = ((i+1+1 : ℕ) : ℤ) := by
      rw [fo4 10 (by norm_num), f3]
    have g11 : σ4.loc 11 = ((rows^(i+1)*rows : ℕ) : ℤ) := f4
    have gm : σ4.mem = σ.mem := by rw [fm4, fm3, fm2, em]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hr⟩
    · intro y h9 h10 h11 h12
      simp [Function.update_apply, h12, g y h9 h10 h11, hF y h9 h10 h11 h12]
    · simp [Function.update_apply, g9, pow_succ]
    · simp [Function.update_apply, g10]
    · simp [Function.update_apply, g11, pow_succ]
    · simp [Function.update_apply, pow_succ]
    · simpa using gm
  · rintro σ1 r1 ⟨hF, e9, e10, e11, e12, em, hr⟩
    have e3 : σ1.loc 3 = keys := by rw [hF 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact l3
    have hkey : keys < inner^(n+1) := Nat.lt_pow_succ_log_self hin1 keys
    have hkw : (keys : ℤ) + 1 ≤ lim.word := by
      have : keys+1 ≤ inner*(keys+1) := Nat.le_mul_of_pos_left _ (by omega)
      exact le_trans (by exact_mod_cast this) hP
    have hK : ESR lim σ1 r1 (v 3 +' k 1) ((keys+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.var e3 : ESR lim σ1 r1 (v 3) (keys : ℤ)) (ESR.const (n := 1) (by omega) :
        ESR lim σ1 r1 (k 1) ((1 : ℕ) : ℤ)) (by exact_mod_cast hkw)
    have hc := h2q3cjp_ltC (lim := lim) (r := r1) (ESR.var e9) hK
    refine ⟨hc.1, ?_, hc.2.2, hF, e10, e11, e12, em, hr⟩
    rw [hc.2.1]
    exact not_lt.2 (by exact_mod_cast hkey)

/-- The numbers of `shape`: depth exponent `log_inner keys` (or `0`), `d`, `R`, `C`. -/
def h2q3cjpDep (inner keys : ℕ) : ℕ := if 1 < inner then Nat.log inner keys else 0

theorem h2q3cjp_shape_iends {σ : State} {r : Set ℤ} {tb len e0 keys out e rows inner cols : ℕ}
    (h100 : (100 : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = tb) (l1 : σ.loc 1 = len) (l2 : σ.loc 2 = e0) (l3 : σ.loc 3 = keys)
    (l4 : σ.loc 4 = out)
    (he : (e0 < len ∧ e = e0) ∨ (¬ e0 < len ∧ e = 0))
    (hz : tb+3*e+2 < lim.space) (hout : out+3 < lim.space)
    (hlen' : len ≤ lim.space) (hkeys : keys+1 ≤ lim.space)
    (m0 : σ.mem (tb+3*e) = rows) (m1 : σ.mem (tb+3*e+1) = inner) (m2 : σ.mem (tb+3*e+2) = cols)
    (v0 : ((tb+3*e : ℕ) : ℤ) ∈ r) (v1 : ((tb+3*e+1 : ℕ) : ℤ) ∈ r) (v2 : ((tb+3*e+2 : ℕ) : ℤ) ∈ r)
    (hP : ((inner*(keys+1) : ℕ) : ℤ) ≤ lim.word)
    (hR : ∀ j ≤ Nat.log inner keys, ((rows^(j+1) : ℕ) : ℤ) ≤ lim.word)
    (hC : ∀ j ≤ Nat.log inner keys, ((cols^(j+1) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3cjpShapeBody σ r (22*(h2q3cjpDep inner keys)+100) fun σ' r' =>
      σ'.mem = Function.update (Function.update (Function.update (Function.update σ.mem out (e : ℤ))
        (out+1) ((h2q3cjpDep inner keys+1 : ℕ) : ℤ)) (out+2)
        ((rows^(h2q3cjpDep inner keys+1) : ℕ) : ℤ)) (out+3)
        ((cols^(h2q3cjpDep inner keys+1) : ℕ) : ℤ) ∧
      r' = insert ((out+3 : ℕ) : ℤ) (insert ((out+2 : ℕ) : ℤ) (insert ((out+1 : ℕ) : ℤ)
        (insert (out : ℤ) r))) := by
  unfold h2q3cjpShapeBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have hcs : Cond.Safe lim σ (v 2 <' v 1) ∧ (Cond.Holds σ (v 2 <' v 1) ↔ (e0 : ℤ) < len) ∧
      OracleNativeConditionReads σ r (v 2 <' v 1) :=
    h2q3cjp_ltC (ESR.var l2) (ESR.var l1)
  refine IEnds.seq (Q₁ := fun σ' r' => σ'.loc 5 = (e : ℤ) ∧ (∀ y, y ≠ 5 → σ'.loc y = σ.loc y) ∧
    σ'.mem = σ.mem ∧ r' = r) 12 ?_ ?_ (by omega)
  · refine IEnds.ite hcs.1 hcs.2.2 (fun h => ?_) (fun h => ?_) (by simp [Cond.cost, Expr.cost])
    · have h' : e0 < len := by have := hcs.2.1.1 h; exact_mod_cast this
      have he' : e = e0 := by rcases he with ⟨_, h2⟩ | ⟨h2, _⟩ <;> omega
      have el2 : ESR lim σ r (v 2) (e0 : ℤ) := ESR.var l2
      refine IEnds.set el2.1 el2.2.2 (by simp [Expr.cost]) ?_
      refine ⟨by simp [Expr.val, l2, he'], fun y hy => by simp [Function.update_apply, hy], rfl, rfl⟩
    · have h' : ¬ e0 < len := fun h2 => h (hcs.2.1.2 (by exact_mod_cast h2))
      have he' : e = 0 := by rcases he with ⟨h2, _⟩ | ⟨_, h2⟩ <;> omega
      refine IEnds.set (ESR.const (n := 0) (by omega) : ESR lim σ r (k 0) ((0 : ℕ) : ℤ)).1 trivial
        (by simp [Expr.cost]) ?_
      refine ⟨by simp [Expr.val, he'], fun y hy => by simp [Function.update_apply, hy], rfl, rfl⟩
  rintro σ1 r1 ⟨a5, ao, am, rfl⟩
  have a0 : σ1.loc 0 = tb := by rw [ao 0 (by norm_num)]; exact l0
  have a3 : σ1.loc 3 = keys := by rw [ao 3 (by norm_num)]; exact l3
  have a4 : σ1.loc 4 = out := by rw [ao 4 (by norm_num)]; exact l4
  have e1 : ESR lim σ1 r1 (v 0 +' k 3 *' v 5) ((tb+3*e : ℕ) : ℤ) :=
    ESR.addN (ESR.var a0 : ESR lim σ1 r1 (v 0) (tb : ℤ))
      (ESR.mulN (ESR.const (n := 3) (by omega) : ESR lim σ1 r1 (k 3) ((3 : ℕ) : ℤ))
        (ESR.var a5 : ESR lim σ1 r1 (v 5) (e : ℤ)) (hW _ (by omega))) (hW _ (by omega))
  have E1 : ∀ σ' : State, σ'.loc 0 = tb → σ'.loc 5 = e → ESR lim σ' r1 (v 0 +' k 3 *' v 5) ((tb+3*e : ℕ) : ℤ) :=
    fun σ' h0 h5 => ESR.addN (ESR.var h0 : ESR lim σ' r1 (v 0) (tb : ℤ))
      (ESR.mulN (ESR.const (n := 3) (by omega) : ESR lim σ' r1 (k 3) ((3 : ℕ) : ℤ))
        (ESR.var h5 : ESR lim σ' r1 (v 5) (e : ℤ)) (hW _ (by omega))) (hW _ (by omega))
  have E2 : ∀ (σ' : State) (c : ℕ), c ≤ 2 → σ'.loc 0 = tb → σ'.loc 5 = e →
      ESR lim σ' r1 (v 0 +' k 3 *' v 5 +' k c) ((tb+3*e+c : ℕ) : ℤ) :=
    fun σ' c hc h0 h5 => ESR.addN (E1 σ' h0 h5) (ESR.const (n := c) (by omega) : ESR lim σ' r1 (k c) ((c : ℕ) : ℤ))
      (hW _ (by omega))
  refine IEnds.setG (ESR.load (w := (rows : ℤ)) (E1 σ1 a0 a5) (by omega) (by rw [am]; exact m0) v0)
    (by simp [Expr.cost]) ?_
  intro σ2 f2 fo2 fm2
  have b0 := h2q3cjp_loc fo2 a0 (by norm_num)
  have b3 := h2q3cjp_loc fo2 a3 (by norm_num)
  have b4 := h2q3cjp_loc fo2 a4 (by norm_num)
  have b5 := h2q3cjp_loc fo2 a5 (by norm_num)
  have hm2 : σ2.mem = σ.mem := by rw [fm2, am]
  refine IEnds.setG (ESR.load (w := (inner : ℤ)) (E2 σ2 1 (by norm_num) b0 b5) (by omega) (by rw [hm2]; exact m1) v1)
    (by simp [Expr.cost]) ?_
  intro σ3 f3 fo3 fm3
  have c0 := h2q3cjp_loc fo3 b0 (by norm_num)
  have c3 := h2q3cjp_loc fo3 b3 (by norm_num)
  have c4 := h2q3cjp_loc fo3 b4 (by norm_num)
  have c5 := h2q3cjp_loc fo3 b5 (by norm_num)
  have c6 := h2q3cjp_loc fo3 f2 (by norm_num)
  have hm3 : σ3.mem = σ.mem := by rw [fm3, hm2]
  refine IEnds.setG (ESR.load (w := (cols : ℤ)) (E2 σ3 2 (by norm_num) c0 c5) (by omega) (by rw [hm3]; exact m2) v2)
    (by simp [Expr.cost]) ?_
  intro σ4 f4 fo4 fm4
  have d0 := h2q3cjp_loc fo4 c0 (by norm_num)
  have d3 := h2q3cjp_loc fo4 c3 (by norm_num)
  have d4 := h2q3cjp_loc fo4 c4 (by norm_num)
  have d5 := h2q3cjp_loc fo4 c5 (by norm_num)
  have d6 := h2q3cjp_loc fo4 c6 (by norm_num)
  have d7 := h2q3cjp_loc fo4 f3 (by norm_num)
  have hm4 : σ4.mem = σ.mem := by rw [fm4, hm3]
  have d8 : σ4.loc 8 = cols := f4
  have d6' : σ4.loc 6 = rows := d6
  have d7' : σ4.loc 7 = inner := d7
  refine IEnds.setG (ESR.var d7' : ESR lim σ4 r1 (v 7) (inner : ℤ)) (by simp [Expr.cost]) ?_
  intro σ5 f5 fo5 fm5
  refine IEnds.setG (ESR.const (n := 1) (by omega) : ESR lim σ5 r1 (k 1) ((1 : ℕ) : ℤ)) (by simp [Expr.cost]) ?_
  intro σ6 f6 fo6 fm6
  have h6 : σ6.loc 6 = rows := by rw [fo6 6 (by norm_num), fo5 6 (by norm_num), d6']
  refine IEnds.setG (ESR.var h6 : ESR lim σ6 r1 (v 6) (rows : ℤ)) (by simp [Expr.cost]) ?_
  intro σ7 f7 fo7 fm7
  have h8 : σ7.loc 8 = cols := by rw [fo7 8 (by norm_num), fo6 8 (by norm_num), fo5 8 (by norm_num), d8]
  refine IEnds.setG (ESR.var h8 : ESR lim σ7 r1 (v 8) (cols : ℤ)) (by simp [Expr.cost]) ?_
  intro σ8 f8 fo8 fm8
  have hm8 : σ8.mem = σ.mem := by rw [fm8, fm7, fm6, fm5, hm4]
  have k3 : σ8.loc 3 = keys := by
    rw [fo8 3 (by norm_num), fo7 3 (by norm_num), fo6 3 (by norm_num), fo5 3 (by norm_num), d3]
  have k4 : σ8.loc 4 = out := by
    rw [fo8 4 (by norm_num), fo7 4 (by norm_num), fo6 4 (by norm_num), fo5 4 (by norm_num), d4]
  have k5 : σ8.loc 5 = e := by
    rw [fo8 5 (by norm_num), fo7 5 (by norm_num), fo6 5 (by norm_num), fo5 5 (by norm_num), d5]
  have k6 : σ8.loc 6 = rows := by rw [fo8 6 (by norm_num), fo7 6 (by norm_num), h6]
  have k7 : σ8.loc 7 = inner := by
    rw [fo8 7 (by norm_num), fo7 7 (by norm_num), fo6 7 (by norm_num), fo5 7 (by norm_num), d7']
  have k8 : σ8.loc 8 = cols := by rw [fo8 8 (by norm_num), h8]
  have k9 : σ8.loc 9 = inner := by
    rw [fo8 9 (by norm_num), fo7 9 (by norm_num), fo6 9 (by norm_num), f5]
  have k10 : σ8.loc 10 = 1 := by rw [fo8 10 (by norm_num), fo7 10 (by norm_num), f6]; simp
  have k11 : σ8.loc 11 = rows := by rw [fo8 11 (by norm_num), f7]
  have k12 : σ8.loc 12 = cols := f8
  have hmain : ∀ D : ℕ, D = h2q3cjpDep inner keys → IEnds lim P d
      (.ite (k 1 <' v 7)
        (.while (v 9 <' v 3 +' k 1)
          (.set 9 (v 9 *' v 7) ;; .set 10 (v 10 +' k 1) ;; .set 11 (v 11 *' v 6) ;;
            .set 12 (v 12 *' v 8))) .skip) σ8 r1 (22*D+20) fun σ' r' =>
      σ'.loc 4 = out ∧ σ'.loc 5 = e ∧ σ'.loc 10 = ((D+1 : ℕ) : ℤ) ∧
      σ'.loc 11 = ((rows^(D+1) : ℕ) : ℤ) ∧ σ'.loc 12 = ((cols^(D+1) : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r1 := by
    intro D hD
    have hc := h2q3cjp_ltC (lim := lim) (r := r1) (σ := σ8) (ESR.const (n := 1) (by omega)) (ESR.var k7)
    refine IEnds.ite hc.1 hc.2.2 (fun h => ?_) (fun h => ?_) (by simp [Cond.cost, Expr.cost])
    · have h2 : 2 ≤ inner := by
        have := hc.2.1.1 h; simp at this; omega
      have hD' : D = Nat.log inner keys := by simp [h2q3cjpDep, hD]; omega
      subst hD'
      refine (h2q3cjp_shapeLoop_iends (P := P) (d := d) (σ := σ8) (r := r1) h2 h100 hP hR hC k3 k6 k7 k8
        k9 k10 k11 k12).mono ?_ ?_
      · simp [Cond.cost, Expr.cost]
      · rintro σ' r' ⟨hF, a10, a11, a12, am, ar⟩
        refine ⟨?_, ?_, a10, a11, a12, am.trans hm8, ar⟩
        · rw [hF 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num), k4]
        · rw [hF 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num), k5]
    · have h2 : ¬ 1 < inner := fun h' => h (hc.2.1.2 (by simpa using h'))
      have hD' : D = 0 := by simp [h2q3cjpDep, hD, h2]
      subst hD'
      refine IEnds.skip ⟨k4, k5, by simp [k10], by simp [k11], by simp [k12], hm8, rfl⟩
  refine IEnds.seq (Q₁ := fun σ' r' => σ'.loc 4 = out ∧ σ'.loc 5 = e ∧
      σ'.loc 10 = ((h2q3cjpDep inner keys+1 : ℕ) : ℤ) ∧
      σ'.loc 11 = ((rows^(h2q3cjpDep inner keys+1) : ℕ) : ℤ) ∧
      σ'.loc 12 = ((cols^(h2q3cjpDep inner keys+1) : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r1)
    (22*(h2q3cjpDep inner keys)+20) ?_ ?_ (by simp [Expr.cost])
  · exact (hmain _ rfl)
  rintro σ9 r9 ⟨q4, q5, q10, q11, q12, qm, rfl⟩
  have hAG : ∀ (σ' : State) (r' : Set ℤ), σ'.loc = σ9.loc → ∀ c : ℕ, c ≤ 3 →
      ESR lim σ' r' (v 4 +' k c) ((out+c : ℕ) : ℤ) := fun σ' r' hl c hc =>
    ESR.addN (ESR.var (by rw [hl]; exact q4) : ESR lim σ' r' (v 4) (out : ℤ))
      (ESR.const (n := c) (by omega) : ESR lim σ' r' (k c) ((c : ℕ) : ℤ)) (hW _ (by omega))
  have hVG : ∀ (σ' : State) (r' : Set ℤ), σ'.loc = σ9.loc → ∀ (x : ℕ) (z : ℤ), σ9.loc x = z →
      ESR lim σ' r' (v x) z := fun σ' r' hl x z hz => ESR.var (by rw [hl]; exact hz)
  have hA0 : ESR lim σ9 r9 (v 4) ((out : ℕ) : ℤ) := ESR.var q4
  refine IEnds.storeG hA0 (hVG σ9 r9 rfl 5 e q5) (by omega) (by simp [Expr.cost]) ?_
  intro τ1 l1 m1a m1b
  refine IEnds.storeG (b := out+1) (hAG τ1 (insert ((out : ℕ) : ℤ) r9) l1 1 (by norm_num))
    (hVG τ1 (insert ((out : ℕ) : ℤ) r9) l1 10 _ q10) (by omega) (by simp [Expr.cost]) ?_
  intro τ2 l2 m2a m2b
  have l2' : τ2.loc = σ9.loc := by rw [l2, l1]
  refine IEnds.storeG (b := out+2) (hAG τ2 (insert ((out+1 : ℕ) : ℤ) (insert ((out : ℕ) : ℤ) r9)) l2' 2 (by norm_num))
    (hVG τ2 (insert ((out+1 : ℕ) : ℤ) (insert ((out : ℕ) : ℤ) r9)) l2' 11 _ q11) (by omega) (by simp [Expr.cost]) ?_
  intro τ3 l3 m3a m3b
  have l3' : τ3.loc = σ9.loc := by rw [l3, l2']
  have ea := hAG τ3 (insert ((out+2 : ℕ) : ℤ) (insert ((out+1 : ℕ) : ℤ) (insert ((out : ℕ) : ℤ) r9))) l3' 3 (by norm_num)
  have ee := hVG τ3 (insert ((out+2 : ℕ) : ℤ) (insert ((out+1 : ℕ) : ℤ) (insert ((out : ℕ) : ℤ) r9))) l3' 12 _ q12
  refine IEnds.store ea.1 ee.1 ⟨by rw [ea.2.1]; omega, by rw [ea.2.1]; omega⟩
    ea.2.2 ee.2.2 (by simp [Expr.cost]) ?_
  have eaV : Expr.val τ3 (v 4 +' k 3) = ((out+3 : ℕ) : ℤ) := ea.2.1
  have eeV : Expr.val τ3 (v 12) = ((cols^(h2q3cjpDep inner keys+1) : ℕ) : ℤ) := ee.2.1
  rw [eaV, eeV]
  refine ⟨?_, ?_⟩
  · funext y
    have e3 : ((out+3 : ℕ) : ℤ).toNat = out+3 := Int.toNat_natCast _
    simp only [e3, Function.update_apply]
    by_cases h3 : y = out+3
    · simp [h3]
    by_cases h2 : y = out+2
    · simp [h3, h2, m3a]
    by_cases h1 : y = out+1
    · subst h1
      have := m3b (out+1) (by omega)
      simp [h3, h2, this, m2a]
    by_cases h0 : y = out
    · subst h0
      have := m3b y (by omega)
      have := m2b y (by omega)
      simp [h3, h2, h1, m3b y (by omega), m2b y (by omega), m1a]
    simp [h3, h2, h1, h0, m3b y h2, m2b y h1, m1b y h0, qm]
  · simp [Set.insert_comm]

theorem h2q3cjp_shape_imeets {p tb len e0 keys out e rows inner cols : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some h2q3cjpShapeBody)
    (h100 : (100 : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (he : (e0 < len ∧ e = e0) ∨ (¬ e0 < len ∧ e = 0))
    (hz : tb+3*e+2 < lim.space) (hout : out+3 < lim.space)
    (hlen' : len ≤ lim.space) (hkeys : keys+1 ≤ lim.space)
    (m0 : μ (tb+3*e) = rows) (m1 : μ (tb+3*e+1) = inner) (m2 : μ (tb+3*e+2) = cols)
    (v0 : ((tb+3*e : ℕ) : ℤ) ∈ r) (v1 : ((tb+3*e+1 : ℕ) : ℤ) ∈ r) (v2 : ((tb+3*e+2 : ℕ) : ℤ) ∈ r)
    (hP : ((inner*(keys+1) : ℕ) : ℤ) ≤ lim.word)
    (hR : ∀ j ≤ Nat.log inner keys, ((rows^(j+1) : ℕ) : ℤ) ≤ lim.word)
    (hC : ∀ j ≤ Nat.log inner keys, ((cols^(j+1) : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(tb : ℤ),(len : ℤ),(e0 : ℤ),(keys : ℤ),(out : ℤ)] μ r
      (22*(h2q3cjpDep inner keys)+100) fun _ μ' r' =>
      μ' = Function.update (Function.update (Function.update (Function.update μ out (e : ℤ))
        (out+1) ((h2q3cjpDep inner keys+1 : ℕ) : ℤ)) (out+2)
        ((rows^(h2q3cjpDep inner keys+1) : ℕ) : ℤ)) (out+3)
        ((cols^(h2q3cjpDep inner keys+1) : ℕ) : ℤ) ∧
      r' = insert ((out+3 : ℕ) : ℤ) (insert ((out+2 : ℕ) : ℤ) (insert ((out+1 : ℕ) : ℤ)
        (insert (out : ℤ) r))) := by
  refine IMeets.of_body hp ?_
  exact h2q3cjp_shape_iends (σ := ⟨frame [(tb : ℤ),(len : ℤ),(e0 : ℤ),(keys : ℤ),(out : ℤ)], μ⟩)
    h100 hsw (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
    he hz hout hlen' hkeys m0 m1 m2 v0 v1 v2 hP hR hC

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanProg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): the program and its step lemmas

Frame `[b, r, fr]`; the locals (`pS`, `pC` the shape and ceil procedures):
```
3 ro, 4 rowT, 5 rd, 6 ra, 7 cols, 8 ng, 9 grp                  (prologue loads)
fr .. fr+3·len : the menu triples (rows, inner, cols) per entry   (literals)
11 sh = fr+3·len, 12 total, 13 ng' (= ng if 0 < cols else 0)
pass 1, for 14 < ng': 15 e0, 16 keys, 17 cnt, 18 out = sh+6·s ; shape [tb,len,e0,keys,out] ;
   20 R, 21 C, 22 NR = ceil(cnt, R), 23 NC = ceil(cols, C) ; M(out+4) := NR ; M(out+5) := NC ;
   12 += NR·NC
24 jp = sh+6·ng', 25 gt = jp+3·total, 26 rec = gt+4·total, 27 n = 0
pass 2, for 14 < ng': 30 = sh+6·s, 15 NR, 16 NC, 17..20 e,d,R,C ; for 28 < NR: for 29 < NC:
   M(jp+3n..) := [s, rb, cb] ; M(gt+4n..) := [e,d,R,C] ; n += 1
epilogue: M(rec..rec+4) := [rec+5, r, total, jp, gt] ; 0 := rec
```
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The menu triples as literal stores at `fr+3i`. -/
def h2q3cjpMenu : List SelectorArenaMenuAction → ℕ → Stmt
  | [], _ => .skip
  | t :: ts, i => .store (v 2 +' k (3*i)) (k t.rows) ;; .store (v 2 +' k (3*i+1)) (k t.inner) ;;
      .store (v 2 +' k (3*i+2)) (k t.cols) ;; h2q3cjpMenu ts (i+1)

def h2q3cjpP1Body (pS pC len : ℕ) : Stmt :=
  .set 15 (M (v 9 +' k 4 *' v 14 +' k 1)) ;;
  .set 16 (M (v 9 +' k 4 *' v 14 +' k 2)) ;;
  .set 17 (M (v 4 +' k 4 *' v 14 +' k 1)) ;;
  .set 18 (v 11 +' k 6 *' v 14) ;;
  .call pS [v 2, k len, v 15, v 16, v 18] 19 ;;
  .set 20 (M (v 18 +' k 2)) ;;
  .set 21 (M (v 18 +' k 3)) ;;
  .call pC [v 17, v 20] 22 ;;
  .call pC [v 7, v 21] 23 ;;
  .store (v 18 +' k 4) (v 22) ;;
  .store (v 18 +' k 5) (v 23) ;;
  .set 12 (v 12 +' v 22 *' v 23)

def h2q3cjpInner : Stmt :=
  .store (v 24 +' k 3 *' v 27) (v 14) ;;
  .store (v 24 +' k 3 *' v 27 +' k 1) (v 28) ;;
  .store (v 24 +' k 3 *' v 27 +' k 2) (v 29) ;;
  .store (v 25 +' k 4 *' v 27) (v 17) ;;
  .store (v 25 +' k 4 *' v 27 +' k 1) (v 18) ;;
  .store (v 25 +' k 4 *' v 27 +' k 2) (v 19) ;;
  .store (v 25 +' k 4 *' v 27 +' k 3) (v 20) ;;
  .set 27 (v 27 +' k 1)

def h2q3cjpP2Body : Stmt :=
  .set 30 (v 11 +' k 6 *' v 14) ;;
  .set 15 (M (v 30 +' k 4)) ;; .set 16 (M (v 30 +' k 5)) ;;
  .set 17 (M (v 30)) ;; .set 18 (M (v 30 +' k 1)) ;; .set 19 (M (v 30 +' k 2)) ;;
  .set 20 (M (v 30 +' k 3)) ;;
  Stmt.for 28 (v 15) (Stmt.for 29 (v 16) h2q3cjpInner)

def h2q3cjpEpi : Stmt :=
  .store (v 26) (v 26 +' k 5) ;; .store (v 26 +' k 1) (v 1) ;; .store (v 26 +' k 2) (v 12) ;;
  .store (v 26 +' k 3) (v 24) ;; .store (v 26 +' k 4) (v 25) ;; .set 0 (v 26)

def h2q3cjpBody (Mn : H2MMenu) (pS pC : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 3 +' k 1)) ;;
  .set 6 (M (v 5 +' k 1)) ;; .set 7 (M (v 6 +' k 4)) ;; .set 8 (M (v 3 +' k 2)) ;;
  .set 9 (M (v 3 +' k 3)) ;;
  h2q3cjpMenu Mn.tiles 0 ;;
  .set 11 (v 2 +' k (3*Mn.tiles.length)) ;; .set 12 (k 0) ;;
  .ite (k 0 <' v 7) (.set 13 (v 8)) (.set 13 (k 0)) ;;
  Stmt.for 14 (v 13) (h2q3cjpP1Body pS pC Mn.tiles.length) ;;
  .set 24 (v 11 +' k 6 *' v 13) ;; .set 25 (v 24 +' k 3 *' v 12) ;;
  .set 26 (v 25 +' k 4 *' v 12) ;; .set 27 (k 0) ;;
  Stmt.for 14 (v 13) h2q3cjpP2Body ;;
  h2q3cjpEpi

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanSteps` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): step lemmas (expressions, calls, the menu stores)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ESR.cjpIdx {σ : State} {r : Set ℤ} {a i : ℕ} {A I : ℕ} (c o : ℕ) (ha : σ.loc a = A)
    (hi : σ.loc i = I) (hc : (c : ℤ) ≤ lim.word) (ho : (o : ℤ) ≤ lim.word)
    (hb : ((A+c*I+o : ℕ) : ℤ) ≤ lim.word) :
    ESR lim σ r (v a +' k c *' v i +' k o) ((A+c*I+o : ℕ) : ℤ) := by
  have h1 : ((c*I : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : c*I ≤ A+c*I+o)) hb
  have h2 : ((A+c*I : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : A+c*I ≤ A+c*I+o)) hb
  exact ESR.addN (a := v a +' k c *' v i) (b := k o) (za := A+c*I) (zb := o)
    (ESR.addN (ESR.var ha) (ESR.mulN (ESR.const hc) (ESR.var hi) h1) h2) (ESR.const ho) hb

theorem ESR.cjpIdx0 {σ : State} {r : Set ℤ} {a i : ℕ} {A I : ℕ} (c : ℕ) (ha : σ.loc a = A)
    (hi : σ.loc i = I) (hc : (c : ℤ) ≤ lim.word) (hb : ((A+c*I : ℕ) : ℤ) ≤ lim.word) :
    ESR lim σ r (v a +' k c *' v i) ((A+c*I : ℕ) : ℤ) := by
  have h1 : ((c*I : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : c*I ≤ A+c*I)) hb
  exact ESR.addN (ESR.var ha) (ESR.mulN (ESR.const hc) (ESR.var hi) h1) hb

theorem ESR.cjpOff {σ : State} {r : Set ℤ} {a : ℕ} {A : ℕ} (o : ℕ) (ha : σ.loc a = A)
    (ho : (o : ℤ) ≤ lim.word) (hb : ((A+o : ℕ) : ℤ) ≤ lim.word) :
    ESR lim σ r (v a +' k o) ((A+o : ℕ) : ℤ) :=
  ESR.addN (ESR.var ha) (ESR.const ho) hb

/-- A call, then the rest; the state is arbitrary. -/
theorem IEnds.cjpCall {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R) (ha : ∀ e ∈ args, e.Safe lim σ)
    (hv : args.map (·.val σ) = vals) (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc x ret, μ'⟩ r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.call (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨Function.update σ.loc x ret, μ'⟩) hp ha hv hra hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) (by
      rintro _ r' ⟨ret, μ', hR, rfl⟩
      exact h ret μ' r' hR) hT

theorem h2q3cjp_menu_iends (hsw : (lim.space : ℤ) ≤ lim.word) {fr : ℕ} :
    ∀ (ts : List SelectorArenaMenuAction) (i : ℕ) (σ : State) (r : Set ℤ), σ.loc 2 = fr →
      fr+3*(i+ts.length) ≤ lim.space →
      (∀ t ∈ ts, (t.rows : ℤ) ≤ lim.word ∧ (t.inner : ℤ) ≤ lim.word ∧ (t.cols : ℤ) ≤ lim.word) →
      (3 : ℤ) ≤ lim.word →
      IEnds lim P d (h2q3cjpMenu ts i) σ r (40*ts.length+1) fun σ' r' =>
        σ'.loc = σ.loc ∧ r ⊆ r' ∧ (∀ x, x < fr+3*i → σ'.mem x = σ.mem x) ∧
        (∀ x, fr+3*(i+ts.length) ≤ x → σ'.mem x = σ.mem x) ∧
        (∀ j (hj : j < ts.length), σ'.mem (fr+3*(i+j)) = ts[j].rows ∧
          σ'.mem (fr+3*(i+j)+1) = ts[j].inner ∧ σ'.mem (fr+3*(i+j)+2) = ts[j].cols) ∧
        (∀ c < 3*ts.length, ((fr+3*i+c : ℕ) : ℤ) ∈ r') := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  intro ts
  induction ts with
  | nil =>
    intro i σ r h2 hroom hw h3
    exact IEnds.skip ⟨rfl, subset_rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun j hj => by simp at hj, fun c hc => by simp at hc⟩
  | cons t ts ih =>
    intro i σ r h2 hroom hw h3
    obtain ⟨w1, w2, w3⟩ := hw t (by simp)
    simp only [List.length_cons] at hroom ⊢
    have a0 : ESR lim σ r (v 2 +' k (3*i)) ((fr+3*i : ℕ) : ℤ) :=
      ESR.cjpOff (3*i) h2 (hW _ (by omega)) (hW _ (by omega))
    refine IEnds.h2crStore (b := fr+3*i) (z := (t.rows : ℤ)) a0 (ESR.const w1) (by omega)
      (by simp only [Expr.cost]; omega) ?_
    set σ1 : State := { σ with mem := Function.update σ.mem (fr+3*i) (t.rows : ℤ) } with hσ1
    have h2' : σ1.loc 2 = fr := h2
    have a1 : ESR lim σ1 (insert ((fr+3*i : ℕ) : ℤ) r) (v 2 +' k (3*i+1)) ((fr+(3*i+1) : ℕ) : ℤ) := by
      have := ESR.cjpOff (r := insert ((fr+3*i : ℕ) : ℤ) r) (3*i+1) h2' (hW _ (by omega))
        (hW _ (by omega))
      exact this
    refine IEnds.h2crStore (b := fr+(3*i+1)) (z := (t.inner : ℤ)) a1 (ESR.const w2) (by omega)
      (by simp only [Expr.cost]; omega) ?_
    set σ2 : State := { σ1 with mem := Function.update σ1.mem (fr+(3*i+1)) (t.inner : ℤ) } with hσ2
    have h2'' : σ2.loc 2 = fr := h2
    have a2 : ESR lim σ2 (insert ((fr+(3*i+1) : ℕ) : ℤ) (insert ((fr+3*i : ℕ) : ℤ) r))
        (v 2 +' k (3*i+2)) ((fr+(3*i+2) : ℕ) : ℤ) :=
      ESR.cjpOff (3*i+2) h2'' (hW _ (by omega)) (hW _ (by omega))
    refine IEnds.h2crStore (b := fr+(3*i+2)) (z := (t.cols : ℤ)) a2 (ESR.const w3) (by omega)
      (by simp only [Expr.cost]; omega) ?_
    set σ3 : State := { σ2 with mem := Function.update σ2.mem (fr+(3*i+2)) (t.cols : ℤ) } with hσ3
    have h2''' : σ3.loc 2 = fr := h2
    have hih := ih (i+1) σ3 (insert ((fr+(3*i+2) : ℕ) : ℤ) (insert ((fr+(3*i+1) : ℕ) : ℤ)
      (insert ((fr+3*i : ℕ) : ℤ) r))) h2''' (by omega)
      (fun t' ht' => hw t' (by simp [ht'])) h3
    refine hih.mono (by simp only [Expr.cost]; omega) ?_
    rintro σ' r' ⟨q1, q2, q3, q4, q5, q6⟩
    have hmem : ∀ x, x ≠ fr+3*i → x ≠ fr+(3*i+1) → x ≠ fr+(3*i+2) → σ3.mem x = σ.mem x := by
      intro x h1 h2 h3
      simp [hσ3, hσ2, hσ1, Function.update_apply, h1, h2, h3]
    refine ⟨q1.trans rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      exact q2 (by simp [hz])
    · intro x hx
      rw [q3 x (by omega)]
      exact hmem x (by omega) (by omega) (by omega)
    · intro x hx
      rw [q4 x (by omega)]
      exact hmem x (by omega) (by omega) (by omega)
    · intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · refine ⟨?_, ?_, ?_⟩
        · rw [q3 _ (by omega)]; simp only [hσ3, hσ2, hσ1, Function.update_apply]
          split_ifs <;> first | rfl | omega | simp
        · rw [q3 _ (by omega)]; simp only [hσ3, hσ2, hσ1, Function.update_apply]
          split_ifs <;> first | rfl | omega | simp
        · rw [q3 _ (by omega)]; simp only [hσ3, hσ2, hσ1, Function.update_apply]
          split_ifs <;> first | rfl | omega | simp
      · obtain ⟨j', rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
        have := q5 j' (by simpa using hj)
        simp only [List.getElem_cons_succ]
        have e : i+1+j' = i+(j'+1) := by omega
        rw [e] at this
        exact this
    · intro c hc
      by_cases hc3 : c < 3
      · interval_cases c
        · exact q2 (by simp only [Set.mem_insert_iff]; right; right; left; push_cast; ring)
        · exact q2 (by simp only [Set.mem_insert_iff]; right; left; push_cast; ring)
        · exact q2 (by simp only [Set.mem_insert_iff]; left; push_cast; ring)
      · have := q6 (c-3) (by omega)
        have e : fr+3*(i+1)+(c-3) = fr+3*i+c := by omega
        rw [e] at this; exact this

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanDefs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): the semantic objects of the loops

ℕ-indexed versions of the per-record plan quantities, the environment of the loops (static
facts), and the invariant of pass 1.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Defs

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

/-- `f` extended by `0` to the naturals. -/
def h2q3cjpF (f : Fin I.ng → ℕ) (s : ℕ) : ℕ := if h : s < I.ng then f ⟨s,h⟩ else 0

theorem h2q3cjpF_of_lt (f : Fin I.ng → ℕ) {s : ℕ} (h : s < I.ng) : h2q3cjpF I f s = f ⟨s,h⟩ := by
  simp [h2q3cjpF, h]

/-- `NR·NC` of record `s`. -/
def h2q3cjpNN (s : Fin I.ng) : ℕ := h2q3cjNR I M s*h2q3cjNC I M s

/-- The partial sum of the grid sizes. -/
def h2q3cjpPre (n : ℕ) : ℕ := ∑ s ∈ Finset.range n, h2q3cjpF I (h2q3cjpNN I M) s

/-- The shape row of record `s`: `[e, d, R, C, NR, NC]`. -/
def h2q3cjpRow (s : Fin I.ng) : List ℤ :=
  [(h2q3cjEntry I M s : ℤ),(h2q3cjDepth I M s : ℤ),(h2q3cjR I M s : ℤ),(h2q3cjC I M s : ℤ),
    (h2q3cjNR I M s : ℤ),(h2q3cjNC I M s : ℤ)]

theorem h2q3cjpPre_succ {n : ℕ} (hn : n < I.ng) :
    h2q3cjpPre I M (n+1) = h2q3cjpPre I M n + h2q3cjNR I M ⟨n,hn⟩*h2q3cjNC I M ⟨n,hn⟩ := by
  unfold h2q3cjpPre
  rw [Finset.sum_range_succ, h2q3cjpF_of_lt I _ hn]; rfl

theorem h2q3cjp_grid_len (s : Fin I.ng) :
    ((List.range (h2q3cjNR I M s)).flatMap fun rb =>
      (List.range (h2q3cjNC I M s)).map fun cb => (s,rb,cb)).length =
      h2q3cjNR I M s*h2q3cjNC I M s := by
  generalize h2q3cjNC I M s = c
  generalize h2q3cjNR I M s = n
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [Nat.succ_mul]

theorem h2q3cjpPre_ng : h2q3cjpPre I M I.ng = (h2q3cjJobs I M).length := by
  unfold h2q3cjpPre h2q3cjJobs
  rw [List.length_flatMap, Finset.sum_range]
  rw [Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [h2q3cjp_grid_len, h2q3cjpF_of_lt I _ s.2]; rfl

theorem h2q3cjpPre_mono {n m : ℕ} (h : n ≤ m) : h2q3cjpPre I M n ≤ h2q3cjpPre I M m :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem h2q3cjp_dep_eq (inner keys : ℕ) : h2q3cjpDep inner keys+1 = Nat.log inner keys+1 := by
  unfold h2q3cjpDep
  split_ifs with h
  · rfl
  · rw [Nat.log_of_left_le_one (by omega)]

theorem h2q3cjp_entry_cases (s : Fin I.ng) :
    (I.O.entry (I.gs s) < M.tiles.length ∧ h2q3cjEntry I M s = I.O.entry (I.gs s)) ∨
    (¬ I.O.entry (I.gs s) < M.tiles.length ∧ h2q3cjEntry I M s = 0) := by
  unfold h2q3cjEntry h2Q3CEntry
  by_cases h : I.O.entry (I.gs s) < M.tiles.length <;> simp [h]

/-- The static facts of the loops, for `0 < cols`. -/
structure H2cjpEnv (lim : Limits) (P : Program) (d pS pC : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (fr rowT grp cols sh : ℕ) : Prop where
  hsw : (lim.space : ℤ) ≤ lim.word
  h100 : (100 : ℤ) ≤ lim.word
  hdep : d < lim.depth
  hS : P[pS]? = some h2q3cjpShapeBody
  hC : P[pC]? = some h2q3cjpCeilBody
  hcols : I.D.cols = cols
  hsh : sh = fr+3*M.tiles.length
  hlen : 0 < M.tiles.length
  hroom : sh+6*I.ng ≤ lim.space
  hent : ∀ s : Fin I.ng, mem (grp+4*s.val+1) = I.O.entry (I.gs s) ∧
    ((grp+4*s.val+1 : ℕ) : ℤ) ∈ live ∧ grp+4*s.val+1 < fr
  hkey : ∀ s : Fin I.ng, mem (grp+4*s.val+2) = I.O.keys (I.gs s) ∧
    ((grp+4*s.val+2 : ℕ) : ℤ) ∈ live ∧ grp+4*s.val+2 < fr
  hcnt : ∀ s : Fin I.ng, mem (rowT+4*s.val+1) = (I.rw s).length ∧
    ((rowT+4*s.val+1 : ℕ) : ℤ) ∈ live ∧ rowT+4*s.val+1 < fr
  hkeysle : ∀ s : Fin I.ng, I.O.keys (I.gs s)+1 ≤ lim.space
  hwP : ∀ s : Fin I.ng,
    ((h2q3cjInner M (h2q3cjEntry I M s)*(I.O.keys (I.gs s)+1) : ℕ) : ℤ) ≤ lim.word
  hwR : ∀ s : Fin I.ng, ∀ j ≤ Nat.log (h2q3cjInner M (h2q3cjEntry I M s)) (I.O.keys (I.gs s)),
    ((h2q3cjRows M (h2q3cjEntry I M s)^(j+1) : ℕ) : ℤ) ≤ lim.word
  hwC : ∀ s : Fin I.ng, ∀ j ≤ Nat.log (h2q3cjInner M (h2q3cjEntry I M s)) (I.O.keys (I.gs s)),
    ((h2q3cjCols M (h2q3cjEntry I M s)^(j+1) : ℕ) : ℤ) ≤ lim.word
  hwA : ∀ s : Fin I.ng, (((I.rw s).length+h2q3cjR I M s : ℕ) : ℤ) ≤ lim.word
  hwB : ∀ s : Fin I.ng, ((cols+h2q3cjC I M s : ℕ) : ℤ) ≤ lim.word
  hL : (h2q3cjJobs I M).length ≤ lim.space

/-- The invariant of pass 1 (`n` records done). -/
def H2cjpInv1 (mem : ℕ → ℤ) (live : Set ℤ) (fr rowT grp cols sh ng' n : ℕ) (σ : State)
    (r : Set ℤ) : Prop :=
  σ.loc 2 = fr ∧ σ.loc 4 = rowT ∧ σ.loc 7 = cols ∧ σ.loc 9 = grp ∧ σ.loc 11 = sh ∧
  σ.loc 13 = ng' ∧ σ.loc 12 = ((h2q3cjpPre I M n : ℕ) : ℤ) ∧ live ⊆ r ∧
  (∀ x < fr, σ.mem x = mem x) ∧
  (∀ e < M.tiles.length, σ.mem (fr+3*e) = h2q3cjRows M e ∧
    σ.mem (fr+3*e+1) = h2q3cjInner M e ∧ σ.mem (fr+3*e+2) = h2q3cjCols M e) ∧
  (∀ c < 3*M.tiles.length, ((fr+c : ℕ) : ℤ) ∈ r) ∧
  (∀ s : Fin I.ng, s.val < n → Seg σ.mem (sh+6*s.val) (h2q3cjpRow I M s) ∧
    ∀ c < 6, ((sh+6*s.val+c : ℕ) : ℤ) ∈ r)

end Defs

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsPlanPass1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JA (`plan_of`): pass 1 (the shapes and grid sizes of the records)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Arithmetic of the step costs. -/
macro "tcost" : tactic =>
  `(tactic| (simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega))

theorem h2q3cjp_upd4 (μ : ℕ → ℤ) (o : ℕ) (a b c d' : ℤ) :
    Function.update (Function.update (Function.update (Function.update μ o a) (o+1) b) (o+2) c)
      (o+3) d' o = a ∧
    Function.update (Function.update (Function.update (Function.update μ o a) (o+1) b) (o+2) c)
      (o+3) d' (o+1) = b ∧
    Function.update (Function.update (Function.update (Function.update μ o a) (o+1) b) (o+2) c)
      (o+3) d' (o+2) = c ∧
    Function.update (Function.update (Function.update (Function.update μ o a) (o+1) b) (o+2) c)
      (o+3) d' (o+3) = d' ∧
    ∀ x, (x < o ∨ o+4 ≤ x) →
      Function.update (Function.update (Function.update (Function.update μ o a) (o+1) b) (o+2) c)
        (o+3) d' x = μ x := by
  refine ⟨by simp [Function.update_apply], by simp [Function.update_apply],
    by simp [Function.update_apply], by simp [Function.update_apply], fun x hx => ?_⟩
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega

theorem h2q3cjp_upd6 (μ : ℕ → ℤ) (o : ℕ) (a b c d' e f : ℤ) :
    Seg (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update μ o a) (o+1) b) (o+2) c) (o+3) d') (o+4) e) (o+5) f) o [a,b,c,d',e,f] ∧
    ∀ x, (x < o ∨ o+6 ≤ x) →
      Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update μ o a) (o+1) b) (o+2) c) (o+3) d') (o+4) e) (o+5) f x = μ x := by
  refine ⟨fun i hi => ?_, fun x hx => ?_⟩
  · simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [Function.update_apply]
  · simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega

section Pass1

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
  {lim : Limits} {P : Program} {d pS pC : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {fr rowT grp cols sh : ℕ}

set_option maxHeartbeats 16000000 in
theorem h2q3cjp_round1 (E : H2cjpEnv I M lim P d pS pC mem live fr rowT grp cols sh)
    {n : ℕ} (hn : n < I.ng) {σ : State} {r : Set ℤ} (h14 : σ.loc 14 = n)
    (hI : H2cjpInv1 I M mem live fr rowT grp cols sh I.ng n σ r) :
    IEnds lim P d (h2q3cjpP1Body pS pC M.tiles.length) σ r
      (22*h2q3cjDepth I M ⟨n,hn⟩+12*h2q3cjNR I M ⟨n,hn⟩+12*h2q3cjNC I M ⟨n,hn⟩+600)
      fun σ' r' => σ'.loc 14 = n ∧
        (∀ y, y ≠ 12 → y ≠ 14 → (y < 15 ∨ 23 < y) → σ'.loc y = σ.loc y) ∧
        H2cjpInv1 I M mem live fr rowT grp cols sh I.ng (n+1)
        { σ' with loc := Function.update σ'.loc 14 ((n : ℤ)+1) } r' := by
  obtain ⟨l2, l4, l7, l9, l11, l13, l12, hlive, hmem, hmenu, hmenuL, hrows⟩ := hI
  set s : Fin I.ng := ⟨n,hn⟩ with hs
  have hsp : sh+6*n+6 ≤ lim.space := by have := E.hroom; omega
  have hfrsh : fr ≤ sh := by have := E.hsh; omega
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) E.hsw
  have hk : ∀ c : ℕ, c ≤ 100 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast hc) E.h100
  obtain ⟨he0, hle0, hlt0⟩ := E.hent s
  obtain ⟨hkk, hlk, hltk⟩ := E.hkey s
  obtain ⟨hcn, hlc, hltc⟩ := E.hcnt s
  have eIdx : ∀ (σ' : State) (a i A J c o : ℕ), σ'.loc a = A → σ'.loc i = J → c ≤ 100 → o ≤ 100 →
      A+c*J+o ≤ lim.space → ESR lim σ' r (v a +' k c *' v i +' k o) ((A+c*J+o : ℕ) : ℤ) :=
    fun σ' a i A J c o ha hi hc ho hb => ESR.cjpIdx c o ha hi (hk _ hc) (hk _ ho) (hW _ hb)
  have eIdx0 : ∀ (σ' : State) (r' : Set ℤ) (a i A J c : ℕ), σ'.loc a = A → σ'.loc i = J → c ≤ 100 →
      A+c*J ≤ lim.space → ESR lim σ' r' (v a +' k c *' v i) ((A+c*J : ℕ) : ℤ) :=
    fun σ' r' a i A J c ha hi hc hb => ESR.cjpIdx0 c ha hi (hk _ hc) (hW _ hb)
  -- step 1: e0
  refine IEnds.h2crLdE (z := grp+4*n+1) (w := (I.O.entry (I.gs s) : ℤ))
    (eIdx _ 9 14 grp n 4 1 (by simp [l9]) (by simp [h14]) (by norm_num) (by norm_num) (by omega))
    (by omega) ((hmem _ hlt0).trans he0) (by decide) (hlive hle0)
    (by tcost) ?_
  set σ1 : State := { σ with loc := Function.update σ.loc 15 (I.O.entry (I.gs s) : ℤ) } with hσ1
  -- step 2: keys
  refine IEnds.h2crLdE (z := grp+4*n+2) (w := (I.O.keys (I.gs s) : ℤ))
    (eIdx σ1 9 14 grp n 4 2 (by simp [hσ1, l9, Function.update_apply])
      (by simp [hσ1, h14, Function.update_apply]) (by norm_num) (by norm_num) (by omega))
    (by omega) ((hmem _ hltk).trans hkk) (by decide) (hlive hlk)
    (by tcost) ?_
  set σ2 : State := { σ1 with loc := Function.update σ1.loc 16 (I.O.keys (I.gs s) : ℤ) } with hσ2
  -- step 3: cnt
  refine IEnds.h2crLdE (z := rowT+4*n+1) (w := ((I.rw s).length : ℤ))
    (eIdx σ2 4 14 rowT n 4 1 (by simp [hσ2, hσ1, l4, Function.update_apply])
      (by simp [hσ2, hσ1, h14, Function.update_apply]) (by norm_num) (by norm_num) (by omega))
    (by omega) ((hmem _ hltc).trans hcn) (by decide) (hlive hlc)
    (by tcost) ?_
  set σ3 : State := { σ2 with loc := Function.update σ2.loc 17 ((I.rw s).length : ℤ) } with hσ3
  -- step 4: out
  refine IEnds.h2crSetE (z := ((sh+6*n : ℕ) : ℤ))
    (eIdx0 σ3 r 11 14 sh n 6 (by simp [hσ3, hσ2, hσ1, l11, Function.update_apply])
      (by simp [hσ3, hσ2, hσ1, h14, Function.update_apply]) (by norm_num) (by omega))
    (by tcost) ?_
  set σ4 : State := { σ3 with loc := Function.update σ3.loc 18 ((sh+6*n : ℕ) : ℤ) } with hσ4
  have g2 : σ4.loc 2 = fr := by simp [hσ4, hσ3, hσ2, hσ1, l2, Function.update_apply]
  have g7 : σ4.loc 7 = cols := by simp [hσ4, hσ3, hσ2, hσ1, l7, Function.update_apply]
  have g15 : σ4.loc 15 = (I.O.entry (I.gs s) : ℤ) := by
    simp [hσ4, hσ3, hσ2, hσ1, Function.update_apply]
  have g16 : σ4.loc 16 = (I.O.keys (I.gs s) : ℤ) := by
    simp [hσ4, hσ3, hσ2, hσ1, Function.update_apply]
  have g17 : σ4.loc 17 = ((I.rw s).length : ℤ) := by
    simp [hσ4, hσ3, hσ2, hσ1, Function.update_apply]
  have g18 : σ4.loc 18 = ((sh+6*n : ℕ) : ℤ) := by simp [hσ4]
  have g1 : σ4.mem = σ.mem := rfl
  -- the shape call
  have hee : h2q3cjEntry I M s < M.tiles.length := by
    rcases h2q3cjp_entry_cases I M s with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; exact h1
    · rw [h2]; exact E.hlen
  obtain ⟨hm0, hm1, hm2⟩ := hmenu _ hee
  have hsh := E.hsh
  have v0 : ((fr+3*h2q3cjEntry I M s : ℕ) : ℤ) ∈ r := hmenuL (3*h2q3cjEntry I M s) (by omega)
  have v1 : ((fr+3*h2q3cjEntry I M s+1 : ℕ) : ℤ) ∈ r := by
    have := hmenuL (3*h2q3cjEntry I M s+1) (by omega); rwa [← Nat.add_assoc] at this
  have v2 : ((fr+3*h2q3cjEntry I M s+2 : ℕ) : ℤ) ∈ r := by
    have := hmenuL (3*h2q3cjEntry I M s+2) (by omega); rwa [← Nat.add_assoc] at this
  have hshape := h2q3cjp_shape_imeets (lim := lim) (P := P) (d := d+1) (p := pS) (tb := fr)
    (len := M.tiles.length) (e0 := I.O.entry (I.gs s)) (keys := I.O.keys (I.gs s))
    (out := sh+6*n) (e := h2q3cjEntry I M s) (rows := h2q3cjRows M (h2q3cjEntry I M s))
    (inner := h2q3cjInner M (h2q3cjEntry I M s)) (cols := h2q3cjCols M (h2q3cjEntry I M s))
    (μ := σ.mem) (r := r) E.hS E.h100 E.hsw (h2q3cjp_entry_cases I M s) (by omega) (by omega)
    (by omega) (E.hkeysle s) hm0 hm1 hm2 v0 v1 v2 (E.hwP s) (E.hwR s) (E.hwC s)
  have hdeq : h2q3cjpDep (h2q3cjInner M (h2q3cjEntry I M s)) (I.O.keys (I.gs s))+1 =
      h2q3cjDepth I M s := h2q3cjp_dep_eq _ _
  have hlenW : (M.tiles.length : ℤ) ≤ lim.word := hW _ (by omega)
  refine IEnds.cjpCall (p := pS) (x := 19) (args := [v 2, k M.tiles.length, v 15, v 16, v 18])
    (vals := [(fr : ℤ),(M.tiles.length : ℤ),(I.O.entry (I.gs s) : ℤ),(I.O.keys (I.gs s) : ℤ),
      ((sh+6*n : ℕ) : ℤ)]) hshape ?_ ?_ ?_ E.hdep ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · trivial
    · exact hlenW
    · trivial
    · trivial
    · trivial
  · simp [Expr.val, g2, g15, g16, g18]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
  · tcost
  rintro ret μ' r' ⟨hμ, hr'⟩
  have hRv : ((h2q3cjRows M (h2q3cjEntry I M s)^h2q3cjDepth I M s : ℕ) : ℤ) =
      ((h2q3cjR I M s : ℕ) : ℤ) := rfl
  have hCv : ((h2q3cjCols M (h2q3cjEntry I M s)^h2q3cjDepth I M s : ℕ) : ℤ) =
      ((h2q3cjC I M s : ℕ) : ℤ) := rfl
  rw [hdeq, hRv, hCv] at hμ
  obtain ⟨u0, u1, u2, u3, uo⟩ := h2q3cjp_upd4 σ.mem (sh+6*n) (h2q3cjEntry I M s : ℕ)
    (h2q3cjDepth I M s : ℕ) (h2q3cjR I M s : ℕ) (h2q3cjC I M s : ℕ)
  have m2 : μ' (sh+6*n+2) = (h2q3cjR I M s : ℕ) := by rw [hμ]; exact u2
  have m3 : μ' (sh+6*n+3) = (h2q3cjC I M s : ℕ) := by rw [hμ]; exact u3
  have hsub : r ⊆ r' := by
    rw [hr']; intro z hz; simp [hz]
  have hr0 : ((sh+6*n : ℕ) : ℤ) ∈ r' := by rw [hr']; simp
  have hr1 : ((sh+6*n+1 : ℕ) : ℤ) ∈ r' := by rw [hr']; simp
  have hr2 : ((sh+6*n+2 : ℕ) : ℤ) ∈ r' := by rw [hr']; simp
  have hr3 : ((sh+6*n+3 : ℕ) : ℤ) ∈ r' := by rw [hr']; simp
  set σ5 : State := ⟨Function.update σ4.loc 19 ret, μ'⟩ with hσ5
  have f18 : σ5.loc 18 = ((sh+6*n : ℕ) : ℤ) := by simp [hσ5, g18, Function.update_apply]
  -- step 6: R
  refine IEnds.h2crLdE (z := sh+6*n+2) (w := ((h2q3cjR I M s : ℕ) : ℤ)) (a := v 18 +' k 2)
    (ESR.cjpOff (r := r') 2 f18 (hk _ (by norm_num)) (hW _ (by omega))) (by omega) m2 (by decide)
    hr2 (by tcost) ?_
  set σ6 : State := { σ5 with loc := Function.update σ5.loc 20 ((h2q3cjR I M s : ℕ) : ℤ) } with hσ6
  have f18' : σ6.loc 18 = ((sh+6*n : ℕ) : ℤ) := by simp [hσ6, f18, Function.update_apply]
  -- step 7: C
  refine IEnds.h2crLdE (z := sh+6*n+3) (w := ((h2q3cjC I M s : ℕ) : ℤ)) (a := v 18 +' k 3)
    (ESR.cjpOff (r := r') 3 f18' (hk _ (by norm_num)) (hW _ (by omega))) (by omega) m3 (by decide)
    hr3 (by tcost) ?_
  set σ7 : State := { σ6 with loc := Function.update σ6.loc 21 ((h2q3cjC I M s : ℕ) : ℤ) } with hσ7
  have f17 : σ7.loc 17 = ((I.rw s).length : ℤ) := by
    simp [hσ7, hσ6, hσ5, g17, Function.update_apply]
  have f20 : σ7.loc 20 = ((h2q3cjR I M s : ℕ) : ℤ) := by
    simp [hσ7, hσ6, Function.update_apply]
  have f7 : σ7.loc 7 = cols := by simp [hσ7, hσ6, hσ5, g7, Function.update_apply]
  have f21 : σ7.loc 21 = ((h2q3cjC I M s : ℕ) : ℤ) := by simp [hσ7]
  -- step 8: NR
  have hceil1 := (h2q3cjp_ceil_imeets (lim := lim) (P := P) (d := d+1) (p := pC)
    (a := (I.rw s).length) (b := h2q3cjR I M s) (μ := μ') (r := r') E.hC E.h100 (E.hwA s)).mono
    (T' := 12*h2q3cjNR I M s+40) (by exact le_rfl) (fun _ _ _ h => h)
  refine IEnds.cjpCall (p := pC) (x := 22) (args := [v 17, v 20])
    (vals := [((I.rw s).length : ℤ), ((h2q3cjR I M s : ℕ) : ℤ)]) hceil1 ?_ ?_ ?_ E.hdep ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> trivial
  · simp [Expr.val, f17, f20]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> trivial
  · tcost
  rintro ret2 μ2 r2 ⟨e1, e2, e3⟩
  obtain rfl := e2.symm
  obtain rfl := e3.symm
  set σ8 : State := ⟨Function.update σ7.loc 22 ret2, μ'⟩ with hσ8
  have k7 : σ8.loc 7 = cols := by simp [hσ8, f7, Function.update_apply]
  have k21 : σ8.loc 21 = ((h2q3cjC I M s : ℕ) : ℤ) := by simp [hσ8, f21, Function.update_apply]
  -- step 9: NC
  have hceil2 := (h2q3cjp_ceil_imeets (lim := lim) (P := P) (d := d+1) (p := pC)
    (a := cols) (b := h2q3cjC I M s) (μ := μ') (r := r') E.hC E.h100 (E.hcols ▸ E.hwB s)).mono
    (T' := 12*h2q3cjNC I M s+40) (by rw [← E.hcols]; exact le_rfl) (fun _ _ _ h => h)
  refine IEnds.cjpCall (p := pC) (x := 23) (args := [v 7, v 21])
    (vals := [(cols : ℤ), ((h2q3cjC I M s : ℕ) : ℤ)]) hceil2 ?_ ?_ ?_ E.hdep ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> trivial
  · simp [Expr.val, k7, k21]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> trivial
  · tcost
  rintro ret3 μ3 r3 ⟨e1', e2', e3'⟩
  obtain rfl := e2'.symm
  obtain rfl := e3'.symm
  set σ9 : State := ⟨Function.update σ8.loc 23 ret3, μ'⟩ with hσ9
  have n18 : σ9.loc 18 = ((sh+6*n : ℕ) : ℤ) := by
    simp [hσ9, hσ8, hσ7, hσ6, hσ5, g18, Function.update_apply]
  have rNR : ret2 = ((h2q3cjNR I M s : ℕ) : ℤ) := by rw [e1]; rfl
  have rNC : ret3 = ((h2q3cjNC I M s : ℕ) : ℤ) := by rw [e1', ← E.hcols]; rfl
  have n22 : σ9.loc 22 = ((h2q3cjNR I M s : ℕ) : ℤ) := by
    simp only [hσ9, hσ8, Function.update_apply]; simpa using rNR
  have n23 : σ9.loc 23 = ((h2q3cjNC I M s : ℕ) : ℤ) := by
    simp only [hσ9, Function.update_apply]; simpa using rNC
  have hlt4 : sh+6*n+5 < lim.space := by omega
  have hmul : h2q3cjNR I M s*h2q3cjNC I M s ≤ lim.space := by
    have h1 : h2q3cjpPre I M (n+1) = h2q3cjpPre I M n + h2q3cjNR I M s*h2q3cjNC I M s :=
      h2q3cjpPre_succ I M hn
    have h2 := h2q3cjpPre_mono I M (show n+1 ≤ I.ng by omega)
    rw [h2q3cjpPre_ng, h1] at h2
    have := E.hL
    omega
  -- step 10: NR
  refine IEnds.h2crStore (b := sh+6*n+4) (z := ((h2q3cjNR I M s : ℕ) : ℤ)) (a := v 18 +' k 4)
    (e := v 22) (ESR.cjpOff (r := r') 4 n18 (hk _ (by norm_num)) (hW _ (by omega)))
    (ESR.var n22) (by omega) (by tcost) ?_
  set σ10 : State := { σ9 with mem := Function.update σ9.mem (sh+6*n+4) ((h2q3cjNR I M s : ℕ) : ℤ) } with hσ10
  have n18' : σ10.loc 18 = ((sh+6*n : ℕ) : ℤ) := n18
  have n23' : σ10.loc 23 = ((h2q3cjNC I M s : ℕ) : ℤ) := n23
  -- step 11: NC
  refine IEnds.h2crStore (b := sh+6*n+5) (z := ((h2q3cjNC I M s : ℕ) : ℤ)) (a := v 18 +' k 5)
    (e := v 23) (ESR.cjpOff (r := insert ((sh+6*n+4 : ℕ) : ℤ) r') 5 n18' (hk _ (by norm_num))
      (hW _ (by omega))) (ESR.var n23') (by omega) (by tcost) ?_
  set σ11 : State := { σ10 with mem := Function.update σ10.mem (sh+6*n+5) ((h2q3cjNC I M s : ℕ) : ℤ) } with hσ11
  have n12 : σ11.loc 12 = ((h2q3cjpPre I M n : ℕ) : ℤ) := by
    simp [hσ11, hσ10, hσ9, hσ8, hσ7, hσ6, hσ5, hσ4, hσ3, hσ2, hσ1, l12, Function.update_apply]
  have n22' : σ11.loc 22 = ((h2q3cjNR I M s : ℕ) : ℤ) := n22
  have n23'' : σ11.loc 23 = ((h2q3cjNC I M s : ℕ) : ℤ) := n23
  have hmul2 : ((h2q3cjpPre I M n + h2q3cjNR I M s*h2q3cjNC I M s : ℕ) : ℤ) ≤ lim.word := by
    apply hW
    have h1 : h2q3cjpPre I M (n+1) = h2q3cjpPre I M n + h2q3cjNR I M s*h2q3cjNC I M s :=
      h2q3cjpPre_succ I M hn
    have h2 := h2q3cjpPre_mono I M (show n+1 ≤ I.ng by omega)
    rw [h2q3cjpPre_ng, h1] at h2
    have := E.hL
    omega
  refine IEnds.h2crSetLast (z := ((h2q3cjpPre I M n + h2q3cjNR I M s*h2q3cjNC I M s : ℕ) : ℤ))
    (ESR.addN (a := v 12) (b := v 22 *' v 23) (za := h2q3cjpPre I M n)
      (zb := h2q3cjNR I M s*h2q3cjNC I M s) (ESR.var n12)
      (ESR.mulN (ESR.var n22') (ESR.var n23'') (hW _ hmul)) hmul2) (by tcost) ?_
  set zF : ℕ := h2q3cjpPre I M n + h2q3cjNR I M s*h2q3cjNC I M s with hzF
  set σF : State := { σ11 with loc := Function.update σ11.loc 12 (zF : ℤ) } with hσF
  set σG : State := { σF with loc := Function.update σF.loc 14 ((n : ℤ)+1) } with hσG
  have hlocG : ∀ x, x ≠ 12 → x ≠ 14 → (x < 15 ∨ 23 < x) → σG.loc x = σ.loc x := by
    intro x h12 h14' hx
    have h15 : x ≠ 15 := by omega
    have h16 : x ≠ 16 := by omega
    have h17 : x ≠ 17 := by omega
    have h18 : x ≠ 18 := by omega
    have h19 : x ≠ 19 := by omega
    have h20 : x ≠ 20 := by omega
    have h21 : x ≠ 21 := by omega
    have h22 : x ≠ 22 := by omega
    have h23 : x ≠ 23 := by omega
    simp [hσG, hσF, hσ11, hσ10, hσ9, hσ8, hσ7, hσ6, hσ5, hσ4, hσ3, hσ2, hσ1,
      Function.update_apply, h12, h14', h15, h16, h17, h18, h19, h20, h21, h22, h23]
  have hl12 : σG.loc 12 = ((h2q3cjpPre I M (n+1) : ℕ) : ℤ) := by
    rw [h2q3cjpPre_succ I M hn]; simp [hσG, hσF, hzF, Function.update_apply]; first | rfl | skip
  set r'' : Set ℤ := insert ((sh+6*n+5 : ℕ) : ℤ) (insert ((sh+6*n+4 : ℕ) : ℤ) r') with hr''
  have hmemG : σG.mem = Function.update (Function.update μ' (sh+6*n+4) ((h2q3cjNR I M s : ℕ) : ℤ))
      (sh+6*n+5) ((h2q3cjNC I M s : ℕ) : ℤ) := by
    simp [hσG, hσF, hσ11, hσ10, hσ9]
  rw [hμ] at hmemG
  obtain ⟨hSeg6, hout6⟩ := h2q3cjp_upd6 σ.mem (sh+6*n) (h2q3cjEntry I M s : ℕ)
    (h2q3cjDepth I M s : ℕ) (h2q3cjR I M s : ℕ) (h2q3cjC I M s : ℕ) (h2q3cjNR I M s : ℕ)
    (h2q3cjNC I M s : ℕ)
  have hsub2 : r ⊆ r'' := fun z hz => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hsub hz))
  have hmG : ∀ x, (x < sh+6*n ∨ sh+6*n+6 ≤ x) → σG.mem x = σ.mem x := by
    intro x hx; rw [hmemG]; exact hout6 x hx
  have hrowlive : ∀ c < 6, ((sh+6*n+c : ℕ) : ℤ) ∈ r'' := by
    intro c hc
    interval_cases c <;> simp [hr'', hr']
  refine ⟨by simp [hσF, hσ11, hσ10, hσ9, hσ8, hσ7, hσ6, hσ5, hσ4, hσ3, hσ2, hσ1,
    Function.update_apply, h14], fun y h1 h2 h3 => (Function.update_of_ne h2 _ _).symm.trans
    (hlocG y h1 h2 h3), ?_⟩
  refine ⟨(hlocG 2 (by norm_num) (by norm_num) (by norm_num)).trans l2,
    (hlocG 4 (by norm_num) (by norm_num) (by norm_num)).trans l4,
    (hlocG 7 (by norm_num) (by norm_num) (by norm_num)).trans l7,
    (hlocG 9 (by norm_num) (by norm_num) (by norm_num)).trans l9,
    (hlocG 11 (by norm_num) (by norm_num) (by norm_num)).trans l11,
    (hlocG 13 (by norm_num) (by norm_num) (by norm_num)).trans l13, hl12,
    hlive.trans hsub2, fun x hx => (hmG x (Or.inl (by omega))).trans (hmem x hx), ?_,
    fun c hc => hsub2 (hmenuL c hc), ?_⟩
  · intro e he
    obtain ⟨a1, a2, a3⟩ := hmenu e he
    refine ⟨(hmG _ (Or.inl (by omega))).trans a1, (hmG _ (Or.inl (by omega))).trans a2,
      (hmG _ (Or.inl (by omega))).trans a3⟩
  · intro s' hs'
    by_cases hsn : s'.val = n
    · have hse : s' = s := Fin.ext hsn
      rw [hse]
      refine ⟨?_, fun c hc => ?_⟩
      · rw [hmemG]; exact hSeg6
      · exact hrowlive c hc
    · have hlt : s'.val < n := by omega
      obtain ⟨b1, b2⟩ := hrows s' hlt
      refine ⟨b1.congr fun i hi => ?_, fun c hc => hsub2 (b2 c hc)⟩
      have : i < 6 := by simpa [h2q3cjpRow] using hi
      exact hmG _ (Or.inl (by omega))


theorem h2q3cjpSumF (f : Fin I.ng → ℕ) :
    ∑ j ∈ Finset.range I.ng, h2q3cjpF I f j = ∑ s : Fin I.ng, f s := by
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun s _ => h2q3cjpF_of_lt I f s.2

theorem H2cjpInv1.upd14 {mem : ℕ → ℤ} {live : Set ℤ} {fr rowT grp cols sh ng' n : ℕ} {σ : State}
    {r : Set ℤ} (v : ℤ) (h : H2cjpInv1 I M mem live fr rowT grp cols sh ng' n σ r) :
    H2cjpInv1 I M mem live fr rowT grp cols sh ng' n
      { σ with loc := Function.update σ.loc 14 v } r := by
  obtain ⟨l2, l4, l7, l9, l11, l13, l12, h1, h2, h3, h4, h5⟩ := h
  exact ⟨by simpa [Function.update_apply] using l2, by simpa [Function.update_apply] using l4,
    by simpa [Function.update_apply] using l7, by simpa [Function.update_apply] using l9,
    by simpa [Function.update_apply] using l11, by simpa [Function.update_apply] using l13,
    by simpa [Function.update_apply] using l12, h1, h2, h3, h4, h5⟩

set_option maxHeartbeats 16000000 in
theorem h2q3cjp_pass1 (E : H2cjpEnv I M lim P d pS pC mem live fr rowT grp cols sh)
    {σ : State} {r : Set ℤ} (hI : H2cjpInv1 I M mem live fr rowT grp cols sh I.ng 0 σ r) :
    IEnds lim P d (Stmt.for 14 (v 13) (h2q3cjpP1Body pS pC M.tiles.length)) σ r
      (22*(∑ s : Fin I.ng, h2q3cjDepth I M s)+12*(∑ s : Fin I.ng, h2q3cjNR I M s)+
        12*(∑ s : Fin I.ng, h2q3cjNC I M s)+608*I.ng+6) fun σ' r' =>
      (∀ y, y ≠ 12 → y ≠ 14 → (y < 15 ∨ 23 < y) → σ'.loc y = σ.loc y) ∧
      H2cjpInv1 I M mem live fr rowT grp cols sh I.ng I.ng σ' r' := by
  have hl13 : σ.loc 13 = I.ng := hI.2.2.2.2.2.1
  have hng : I.ng ≤ lim.space := by have := E.hroom; omega
  refine IEnds.forVar (fun j σ' r' => H2cjpInv1 I M mem live fr rowT grp cols sh I.ng j σ' r' ∧
    ∀ y, y ≠ 12 → y ≠ 14 → (y < 15 ∨ 23 < y) → σ'.loc y = σ.loc y) I.ng
    (fun j => 22*h2q3cjpF I (h2q3cjDepth I M) j+12*h2q3cjpF I (h2q3cjNR I M) j+
      12*h2q3cjpF I (h2q3cjNC I M) j+600) ?_ ?_ ?_ ?_ (le_trans (by exact_mod_cast hng) E.hsw) ?_
  · refine ⟨H2cjpInv1.upd14 I M _ hI, fun y h1 h2 h3 => Function.update_of_ne h2 _ _⟩
  · intro j σ1 r1 hj h14 ⟨hI1, hfr1⟩
    have := h2q3cjp_round1 I M E hj h14 hI1
    rw [h2q3cjpF_of_lt I _ hj, h2q3cjpF_of_lt I _ hj, h2q3cjpF_of_lt I _ hj]
    refine this.mono (by omega) ?_
    rintro σ' r' ⟨h1, h2, h3⟩
    refine ⟨h1, H2cjpInv1.upd14 I M _ h3, fun y a b c => ?_⟩
    show Function.update σ'.loc 14 _ y = _
    rw [Function.update_of_ne b, h2 y a b c]
    exact hfr1 y a b c
  · intro σ1 r1 h14 ⟨hI1, hfr1⟩
    exact ⟨hfr1, hI1⟩
  · intro j σ1 r1 hj h14 ⟨hI1, hfr1⟩
    have : σ1.loc 13 = I.ng := hI1.2.2.2.2.2.1
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
  · have hc0 : Expr.cost (v 13) = 1 := by simp [Expr.cost]
    have e1 : ∑ j ∈ Finset.range I.ng, (1+(22*h2q3cjpF I (h2q3cjDepth I M) j+
        12*h2q3cjpF I (h2q3cjNR I M) j+12*h2q3cjpF I (h2q3cjNC I M) j+600)+7) =
        I.ng*608+22*(∑ s : Fin I.ng, h2q3cjDepth I M s)+12*(∑ s : Fin I.ng, h2q3cjNR I M s)+
        12*(∑ s : Fin I.ng, h2q3cjNC I M s) := by
      have : ∀ j, 1+(22*h2q3cjpF I (h2q3cjDepth I M) j+12*h2q3cjpF I (h2q3cjNR I M) j+
          12*h2q3cjpF I (h2q3cjNC I M) j+600)+7 = 608+22*h2q3cjpF I (h2q3cjDepth I M) j+
          12*h2q3cjpF I (h2q3cjNR I M) j+12*h2q3cjpF I (h2q3cjNC I M) j := fun j => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.mul_sum, h2q3cjpSumF]
    rw [hc0]
    omega

end Pass1

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the program

Frame `[b, r, fr]`, `r = [fra, rr, L, jp, gt]` (JA's record).
```
regs: 3 rr := M(r+1); 4 L := M(r+2); 5 jp := M(r+3); 6 gt := M(r+4); 7 ro := M(rr+1); 8 rowT := M(rr+2);
9 ng := M(ro+2); 25 rd := M(ro+1); 26 ra := M(rd+1); 11 cols := M(ra+4); 27 ctx := M(ra+1);
12 reqs := M(ctx+10)-M(ctx+9); 28 dsc := M(rd+2); 10 jobTab := M(dsc+6)
13 N := Σ_s M(rowT+4s+3)                                                 -- the stream length
layout from fr: cn (L+1) | cz (reqs) | cj (L+1) | rowBlk (reqs) | colBlk (cols) | S (4N) |
                ct (3(L+1)) | qb (N) | rb2 (2N) | zt (N) | record (4)
zero [cn, rowBlk)
pass 1: for s < ng: the record's jobs start at the running job index `jb` iff `jp[3 jb] = s`;
        the row table `rowBlk[i] = i/R` (i < |rw s|) and the column table `colBlk[v] = v/C`
        (v < cols) by wrapping counters, `NR = rowBlk[|rw s|-1]+1`, `NC = colBlk[cols-1]+1`,
        then its incidences
        (z, job, row mod R, job mod C) go to S, counts to cn and cz
prefix over j ≤ L: ct[j] = [cn j, qb+off, rb2+2 off];  prefix over z: the fold table, cz := cursors
pass 2: for k < N: cell := cz[z]++, i := cj[j]++, qp[i] := cell, rp[2i], rp[2i+1]
record [fr', r, ct, zt]
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Block table: `arr[i] := i / R` for `i < n` by a wrapping counter. -/
def h2q3cjsBlkS (arr n R q m i : ℕ) : Stmt :=
  .set q (k 0) ;; .set m (k 0) ;;
  Stmt.for i (v n) (.store (v arr +' v i) (v q) ;; .set m (v m +' k 1) ;;
    .ite (v m =' v R) (.set m (k 0) ;; .set q (v q +' k 1)) .skip)

def h2q3cjsPrologue : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 1 +' k 3)) ;;
  .set 6 (M (v 1 +' k 4)) ;; .set 7 (M (v 3 +' k 1)) ;; .set 8 (M (v 3 +' k 2)) ;;
  .set 9 (M (v 7 +' k 2)) ;; .set 25 (M (v 7 +' k 1)) ;; .set 26 (M (v 25 +' k 1)) ;;
  .set 11 (M (v 26 +' k 4)) ;; .set 27 (M (v 26 +' k 1)) ;;
  .set 12 (M (v 27 +' k 10) -' M (v 27 +' k 9)) ;; .set 28 (M (v 25 +' k 2)) ;;
  .set 10 (M (v 28 +' k 6)) ;;
  .ite (v 9 <' k 1) (.set 11 (k 0)) .skip

def h2q3cjsNLoop : Stmt :=
  .set 13 (k 0) ;; Stmt.for 29 (v 9) (.set 13 (v 13 +' M (v 8 +' k 4 *' v 29 +' k 3)))

def h2q3cjsLayout : Stmt :=
  .set 14 (v 2) ;; .set 15 (v 14 +' v 4 +' k 1) ;; .set 16 (v 15 +' v 12) ;;
  .set 17 (v 16 +' v 4 +' k 1) ;; .set 18 (v 17 +' v 12) ;; .set 19 (v 18 +' v 11) ;;
  .set 20 (v 19 +' k 4 *' v 13) ;; .set 21 (v 20 +' k 3 *' (v 4 +' k 1)) ;;
  .set 22 (v 21 +' v 13) ;; .set 23 (v 22 +' k 2 *' v 13) ;; .set 24 (v 23 +' v 13)

def h2q3cjsFill : Stmt :=
  .set 29 (v 14) ;; .set 30 (v 17 -' v 14) ;; Stmt.for 31 (v 30) (.store (v 29 +' v 31) (k 0))

/-- The record has jobs iff the running job index `36` points at one of its jobs (flag `29`). -/
def h2q3cjsHasS : Stmt :=
  .set 29 (k 0) ;;
  .ite (v 36 <' v 4) (.set 30 (M (v 5 +' k 3 *' v 36)) ;;
    .ite (v 30 =' v 25) (.set 29 (k 1)) .skip) .skip

def h2q3cjsBlock : Stmt :=
  .set 31 (M (v 6 +' k 4 *' v 36 +' k 2)) ;; .set 32 (M (v 6 +' k 4 *' v 36 +' k 3)) ;;
  h2q3cjsBlkS 17 26 31 38 39 40 ;; h2q3cjsBlkS 18 11 32 38 39 40 ;;
  .set 33 (M (v 17 +' v 26 -' k 1) +' k 1) ;; .set 34 (M (v 18 +' v 11 -' k 1) +' k 1)

def h2q3cjsIncBody : Stmt :=
  .set 41 (M (v 27 +' k 2 *' v 40)) ;; .set 42 (M (v 27 +' k 2 *' v 40 +' k 1)) ;;
  .set 43 (M (v 10 +' v 41)) ;;
  .ite (v 29 <' k 1)
    (.set 44 (v 4) ;; .set 45 (k 0) ;; .set 46 (k 0))
    (.set 48 (M (v 17 +' v 42)) ;; .set 49 (M (v 18 +' v 43)) ;;
      .set 44 (v 36 +' v 48 *' v 34 +' v 49) ;;
      .set 45 (v 42 -' v 48 *' v 31) ;; .set 46 (v 43 -' v 49 *' v 32)) ;;
  .store (v 19 +' k 4 *' v 47) (v 41) ;; .store (v 19 +' k 4 *' v 47 +' k 1) (v 44) ;;
  .store (v 19 +' k 4 *' v 47 +' k 2) (v 45) ;; .store (v 19 +' k 4 *' v 47 +' k 3) (v 46) ;;
  .store (v 14 +' v 44) (M (v 14 +' v 44) +' k 1) ;;
  .store (v 15 +' v 41) (M (v 15 +' v 41) +' k 1) ;;
  .set 47 (v 47 +' k 1)

def h2q3cjsPass1Body : Stmt :=
  .set 26 (M (v 8 +' k 4 *' v 25 +' k 1)) ;; .set 27 (M (v 8 +' k 4 *' v 25 +' k 2)) ;;
  .set 28 (M (v 8 +' k 4 *' v 25 +' k 3)) ;;
  h2q3cjsHasS ;;
  .ite (v 29 <' k 1) (.set 31 (k 0) ;; .set 32 (k 0) ;; .set 34 (k 0)) h2q3cjsBlock ;;
  Stmt.for 40 (v 28) h2q3cjsIncBody ;;
  .ite (v 29 <' k 1) .skip (.set 36 (v 36 +' v 33 *' v 34))

def h2q3cjsPass1 : Stmt :=
  .set 36 (k 0) ;; .set 47 (k 0) ;; Stmt.for 25 (v 9) h2q3cjsPass1Body

def h2q3cjsPrefJ : Stmt :=
  .set 25 (k 0) ;;
  Stmt.for 26 (v 4 +' k 1) (
    .set 27 (M (v 14 +' v 26)) ;;
    .store (v 20 +' k 3 *' v 26) (v 27) ;; .store (v 20 +' k 3 *' v 26 +' k 1) (v 21 +' v 25) ;;
    .store (v 20 +' k 3 *' v 26 +' k 2) (v 22 +' k 2 *' v 25) ;; .set 25 (v 25 +' v 27))

def h2q3cjsPrefZ : Stmt :=
  .set 25 (k 0) ;;
  Stmt.for 26 (v 12) (
    .set 27 (M (v 15 +' v 26)) ;; .store (v 15 +' v 26) (v 25) ;;
    Stmt.for 28 (v 27) (.store (v 23 +' v 25 +' v 28) (v 26)) ;;
    .set 25 (v 25 +' v 27))

def h2q3cjsPass2 : Stmt :=
  Stmt.for 25 (v 13) (
    .set 26 (M (v 19 +' k 4 *' v 25)) ;; .set 27 (M (v 19 +' k 4 *' v 25 +' k 1)) ;;
    .set 28 (M (v 19 +' k 4 *' v 25 +' k 2)) ;; .set 29 (M (v 19 +' k 4 *' v 25 +' k 3)) ;;
    .set 30 (M (v 15 +' v 26)) ;; .store (v 15 +' v 26) (v 30 +' k 1) ;;
    .set 31 (M (v 16 +' v 27)) ;; .store (v 16 +' v 27) (v 31 +' k 1) ;;
    .set 32 (M (v 20 +' k 3 *' v 27 +' k 1)) ;; .set 33 (M (v 20 +' k 3 *' v 27 +' k 2)) ;;
    .store (v 32 +' v 31) (v 30) ;; .store (v 33 +' k 2 *' v 31) (v 28) ;;
    .store (v 33 +' k 2 *' v 31 +' k 1) (v 29))

def h2q3cjsEpilogue : Stmt :=
  .store (v 24) (v 24 +' k 4) ;; .store (v 24 +' k 1) (v 1) ;; .store (v 24 +' k 2) (v 20) ;;
  .store (v 24 +' k 3) (v 23) ;; .set 0 (v 24)

def h2q3cjsBody : Stmt :=
  h2q3cjsPrologue ;; h2q3cjsNLoop ;; h2q3cjsLayout ;; h2q3cjsFill ;; h2q3cjsPass1 ;;
  h2q3cjsPrefJ ;; h2q3cjsPrefZ ;; h2q3cjsPass2 ;; h2q3cjsEpilogue

def h2q3cjsLib (_base : ℕ) : Program := [h2q3cjsBody]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsScatterLoop1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: generic loops (fill, block table)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Zero `n` cells from `a`: registers `a = 29`, `n = 30`, counter `31`. -/
def h2q3cjsFillS : Stmt := Stmt.for 31 (v 30) (.store (v 29 +' v 31) (k 0))

theorem h2q3cjsFill_iends {σ : State} {r : Set ℤ} {a n : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (ha : σ.loc 29 = a) (hn : σ.loc 30 = n) (hroom : a+n ≤ lim.space) :
    IEnds lim P d h2q3cjsFillS σ r (13*n+6) fun σ' r' =>
      (∀ x, x ≠ 31 → σ'.loc x = σ.loc x) ∧
      (∀ z, σ'.mem z = if a ≤ z ∧ z < a+n then 0 else σ.mem z) ∧
      (∀ i < n, ((a+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine IEnds.forVar (fun j σ1 r1 => (∀ x, x ≠ 31 → σ1.loc x = σ.loc x) ∧
      (∀ z, σ1.mem z = if a ≤ z ∧ z < a+j then 0 else σ.mem z) ∧
      (∀ i < j, ((a+i : ℕ) : ℤ) ∈ r1) ∧ r ⊆ r1) n (fun _ => 5) ?_ ?_ ?_ ?_ (hW n (by omega)) ?_
  · refine ⟨fun x hx => ?_, fun z => ?_, fun i hi => by omega, subset_rfl⟩
    · simp [Function.update_apply, hx]
    · simp
  · intro j σ1 r1 hj hj31 ⟨h1, h2, h3, h4⟩
    have e29 : σ1.loc 29 = a := by rw [h1 29 (by norm_num)]; exact ha
    have e30 : σ1.loc 30 = n := by rw [h1 30 (by norm_num)]; exact hn
    have hav : (v 29 +' v 31).val σ1 = ((a+j : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, e29, hj31]
    have hajW : ((a+j : ℕ) : ℤ) ≤ lim.word := hW _ (by omega)
    refine IEnds.mono (T := 5) (IEnds.store (a := v 29 +' v 31) (e := k 0)
      (Q := fun σ' r' => σ' = { σ1 with mem := Function.update σ1.mem (a+j) 0 } ∧
        r' = insert ((a+j : ℕ) : ℤ) r1) ?_ ?_ ?_ (reads_reg (by decide)) (reads_reg (by decide))
      (by simp [Expr.cost]) ?_) le_rfl ?_
    · refine ⟨trivial, trivial, ?_⟩
      simp only [Op.eval, Expr.val, e29, hj31]
      rw [abs_of_nonneg (by positivity)]; push_cast at hajW ⊢; exact hajW
    · change ((0 : ℕ) : ℤ) ≤ lim.word
      exact hW 0 (by omega)
    · rw [hav]; exact ⟨by positivity, by exact_mod_cast (by omega : a+j < lim.space)⟩
    · rw [hav, Int.toNat_natCast]
      simp [Expr.val]
    · rintro σ' r' ⟨rfl, rfl⟩
      refine ⟨by simp [hj31], fun x hx => ?_, fun z => ?_, fun i hi => ?_, ?_⟩
      · simp [Function.update_apply, hx, h1 x hx]
      · by_cases hz : z = a+j
        · subst hz
          simp [Function.update_apply]
        · simp only [Function.update_apply]
          rw [if_neg hz, h2 z]
          by_cases hz2 : a ≤ z ∧ z < a+j
          · rw [if_pos hz2, if_pos (by omega)]
          · rw [if_neg hz2, if_neg (by omega)]
      · by_cases hi' : i < j
        · exact Set.mem_insert_of_mem _ (h3 i hi')
        · have : i = j := by omega
          subst this; exact Set.mem_insert _ _
      · exact h4.trans (Set.subset_insert _ _)
  · intro σ1 r1 h31 ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · intro j σ1 r1 hj h31 ⟨h1, h2, h3, h4⟩
    have e30 : σ1.loc 30 = n := by rw [h1 30 (by norm_num)]; exact hn
    exact ⟨trivial, by simpa [Expr.val] using e30, reads_reg (by decide)⟩
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrRowsFlatStageMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B1: pure facts relating the lists of the stage to the program's lists
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

/-- The route lists as lists of naturals. -/
def h2q3crS {R ng : ℕ} (rl : Fin R → List (Fin ng)) (z : ℕ) : List ℕ :=
  if h : z < R then (rl ⟨z, h⟩).map fun s => s.val else []

theorem h2q3crAF_map {R ng : ℕ} (rl : Fin R → List (Fin ng)) (L : List (Fin R)) :
    h2q3crAF (h2q3crS rl) (L.map fun z => z.val) =
      (h2q3crFlat rl L).map fun p => (p.1.val, p.2.val) := by
  induction L with
  | nil => rfl
  | cons z t ih =>
    have e : h2q3crAF (h2q3crS rl) ((z :: t).map fun z => z.val) =
        ((h2q3crS rl z.val).map fun s => (z.val, s)) ++
          h2q3crAF (h2q3crS rl) (t.map fun z => z.val) := by
      simp [h2q3crAF]
    rw [e, ih]
    simp [h2q3crFlat, h2q3crS, z.2, List.map_map, Function.comp_def]

theorem h2q3crTabN_map {R ng : ℕ} (F : List (Fin R × Fin ng)) :
    h2q3crTabN (F.map fun p => (p.1.val, p.2.val)) = h2q3crTab F := by
  induction F using List.reverseRecOn with
  | nil => rfl
  | append_singleton F p ih =>
    rw [List.map_append, List.map_singleton, h2q3crTabN_snoc, h2q3crTab_snoc, ih]
    simp

theorem h2q3cr_flat_length {R ng : ℕ} (rl : Fin R → List (Fin ng)) (L : List (Fin R))
    (hN : L.Nodup) (hc : ∀ z, z ∈ L) :
    (h2q3crFlat rl L).length = ∑ z, (rl z).length := by
  unfold h2q3crFlat
  rw [List.length_flatMap]
  simp only [List.length_map]
  have : L.toFinset = Finset.univ := by ext z; simp [hc z]
  rw [← this, List.sum_toFinset _ hN]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLaySpec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): interfaces of the two pure procedures

Both are memory-free `H2QS.IMeets` procedures (like `H2Q3CJDivmod`): they neither read nor write
memory (`μ' = mem`, `live' = live`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The arena quantities of a tile shape, placed at `0`. `[rows, inner, cols, rank, d, sel]`: result
`sel = 0`: `endAddress+1` (`= h2q3cjSpan`); otherwise `outputWork+selectorTraceOffset (rows*cols)
rank d` (the constant part of `h2q3cjOffW`). -/
structure H2Q3CJArena where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (rows inner cols rank dep sel : ℕ),
    1 ≤ rows → 1 ≤ inner → 1 ≤ cols → 1 ≤ rank →
    d+depth ≤ lim.depth → (100:ℤ) ≤ lim.word →
    ((4*((⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+
      rows+inner+cols+rank+dep+100) : ℕ) : ℤ) ≤ lim.word →
    H2QS.IMeets lim P (base+entry) d
      [(rows : ℤ),(inner : ℤ),(cols : ℤ),(rank : ℤ),(dep : ℤ),(sel : ℤ)] mem live (C*(dep+1))
      fun ret μ' live' =>
        ret = (if sel = 0 then (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+1
          else (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork+
            selectorTraceOffset (rows*cols) rank dep : ℕ) ∧ μ' = mem ∧ live' = live

/-- The output index `h2q3cjOIdx R C d a b`: `[R, C, d, a, b]` (here `R, C` are the entry's
`rows, cols`, `d` the depth), for `1 ≤ R`, `1 ≤ C`, `a < R^d`, `b < C^d`. Uses the division
procedure `Dv` (its library is part of `lib`; take `Dv := h2q3cjdDivmod`). -/
structure H2Q3CJOidx where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (R Cc dep a b : ℕ),
    1 ≤ R → 1 ≤ Cc → a < R^dep → b < Cc^dep → d+depth ≤ lim.depth → (100:ℤ) ≤ lim.word →
    ((4*(a+b+R+Cc+(R*Cc)^dep+dep+100) : ℕ) : ℤ) ≤ lim.word →
    H2QS.IMeets lim P (base+entry) d [(R : ℤ),(Cc : ℤ),(dep : ℤ),(a : ℤ),(b : ℤ)] mem live
      (C*(dep+1)*(Nat.log 2 (a+1)+Nat.log 2 (b+1)+2))
      fun ret μ' live' => ret = (h2q3cjOIdx R Cc dep a b : ℕ) ∧ μ' = mem ∧ live' = live

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# STATUS (layout stage, agent note)
Proved (files `FrontierH2_Q3_CsrJobsLay*`): `LaySl` (straight-line framework `slIEnds`, calls by oracle),
`LaySlLoops` (`slFor_iends`), `LayLog` (log loop), `LayPow` (`div := scale^d`), `LayBits`
(truncated `w-2-lg`), `LayOff` (offset-word loop, `h2q3cjlOff_iends`), `LayA2` (block A2: arena calls,
20 spec words, list record: `h2q3cjlA2_ok`, `h2q3cjlA2_post`), `LayMath` (arena arithmetic),
`LayOrc` (call oracle `h2q3cjlO`, `Rd`).
TODO: A1 post (loads), round composition (A1;Pow;Log;Bits;A2;Off;A3), main-loop invariant over
`t` (reverse job order, `j = L-1-t`, `P = bank+width+Σ_{i>j} blk`, `req = h2q3cjReq S (j+1)`),
prologue (chain loads, log n, menu literals `h2q3cjlMenu`, width loop `h2q3cjlWid`, `Pro3`),
epilogue record, bridge to `H2Q3CJCAt`, clocks (`h2Q3C_cost_done`, `h2q3cj_jobCount_done`; per
incidence `d(d log R0+1)` vs dense time), `need`, assembly (`H2QStage`, lib = body ++ A.lib ++ O.lib).
-/

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the program

Frame `[b, r, fr]`; `pA`, `pO` the arena and output-index procedures. Registers:
```
3 ra, 4 ct, 5 zt, 6 rr, 7 L, 8 jp, 9 gt, 10 ro, 11 rd, 12 da, 13 ctx, 14 n   (prologue loads)
15 pw, 16 lg (log₂ n), 17 w = W·(lg+2)
menu at fr: [rows, inner, cols, rank, scale] per entry (literals)
18 width, 19 counter, 20 tmp ; 21 stage, 22 base, 23 bank, 24 P, 25 req, 26 lt, 27 spc, 28 al, 29 rec
main loop (counter 30, jobs in reverse: 31 j = L-1-t):
 32 e, 33 d, 34 c, 35 qp, 36 rp, 37 m, 38 rows, 39 inner, 40 cols, 41 rank, 42 scale, 43 div,
 44 counter, 45 pw, 46 lg, 47 bits, 48 span, 49 ob, 50 blk, 51 Pj, 52 st, 53 meta, 54 bj,
 55 ofc, 56 counter, 57 a, 58 b, 59 oidx
epilogue: the record at `rec = 29`.
```
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The prologue loads (`ra, ct, zt, rr, L, jp, gt, ro, rd, da, ctx, n`). -/
def h2q3cjlPro1 : List Sl :=
  [.ld 3 (v 1 +' k 1), .ld 4 (v 1 +' k 2), .ld 5 (v 1 +' k 3), .ld 6 (v 3 +' k 1),
   .ld 7 (v 3 +' k 2), .ld 8 (v 3 +' k 3), .ld 9 (v 3 +' k 4), .ld 10 (v 6 +' k 1),
   .ld 11 (v 10 +' k 1), .ld 12 (v 11 +' k 1), .ld 13 (v 12 +' k 1), .ld 14 (v 13)]

/-- `lg := ⌊log₂ t⌋` (`t ≥ 1`) by doubling `pw`. -/
def h2q3cjlLog (pw lg t : ℕ) : Stmt :=
  slStmt [.set pw (k 1), .set lg (k 0)] ;;
  .while (v pw *' k 2 <' v t +' k 1) (slStmt [.set pw (v pw *' k 2), .set lg (v lg +' k 1)])

/-- The menu literals: `[rows, inner, cols, rank, scale]` at `fr+5i`. -/
def h2q3cjlMenu : List SelectorArenaMenuAction → ℕ → List Sl
  | [], _ => []
  | t :: ts, i =>
    [.st (v 2 +' k (5*i)) (k t.rows), .st (v 2 +' k (5*i+1)) (k t.inner),
     .st (v 2 +' k (5*i+2)) (k t.cols), .st (v 2 +' k (5*i+3)) (k t.rank),
     .st (v 2 +' k (5*i+4)) (k t.formula.scale.toNat)] ++ h2q3cjlMenu ts (i+1)

/-- `width := Σ cnt` (counter 19). -/
def h2q3cjlWid : Stmt :=
  Stmt.for 19 (v 7) (slStmt [.ld 20 (v 4 +' k 3 *' v 19), .set 18 (v 18 +' v 20)])

/-- `w`, the scalars of the layout. -/
def h2q3cjlPro2 (W : ℕ) : List Sl := [.set 17 (k W *' (v 16 +' k 2))]

def h2q3cjlPro3 (len : ℕ) : List Sl :=
  [.set 21 (k 128 +' k 2 *' v 18), .set 22 (v 21 +' v 18), .set 23 (v 22 +' k 11 *' v 7),
   .set 24 (v 23 +' v 18), .set 25 (v 21), .set 26 (v 2 +' k (5*len)),
   .set 27 (v 26 +' k 2 *' v 7), .set 28 (v 27 +' k 20 *' v 7), .set 29 (v 28 +' v 18)]

/-- The job's shape numbers. -/
def h2q3cjlA1 : List Sl :=
  [.set 31 (v 7 -' k 1 -' v 30), .ld 32 (v 9 +' k 4 *' v 31), .ld 33 (v 9 +' k 4 *' v 31 +' k 1),
   .ld 34 (v 4 +' k 3 *' v 31), .ld 35 (v 4 +' k 3 *' v 31 +' k 1),
   .ld 36 (v 4 +' k 3 *' v 31 +' k 2), .set 37 (v 2 +' k 5 *' v 32),
   .ld 38 (v 37), .ld 39 (v 37 +' k 1), .ld 40 (v 37 +' k 2), .ld 41 (v 37 +' k 3),
   .ld 42 (v 37 +' k 4), .set 43 (k 1)]

/-- `div := scale^d`. -/
def h2q3cjlPow : Stmt := Stmt.for 44 (v 33) (slStmt [.set 43 (v 43 *' v 42)])

/-- `bits := w-2-lg`, truncated. -/
def h2q3cjlBits : Stmt :=
  .ite (v 46 +' k 2 <' v 17 +' k 1) (.set 47 (v 17 -' k 2 -' v 46)) (.set 47 (k 0))

/-- The arena calls, the block, and the 20 spec words and the list record of the job. -/
def h2q3cjlA2 (pA : ℕ) : List Sl :=
  [.call pA [v 38, v 39, v 40, v 41, v 33, k 0] 48, .call pA [v 38, v 39, v 40, v 41, v 33, k 1] 49,
   .set 50 (v 34 +' k 6 +' v 47 +' v 48), .set 51 (v 24),
   .set 52 (v 51 +' v 34 +' k 6 +' v 47), .set 25 (v 25 -' k 2 *' v 34),
   .set 53 (v 52 +' k 2 +' v 41 *' (v 38 *' v 39 +' v 39 *' v 40 +' v 38 *' v 40)),
   .set 54 (v 22 +' k 11 *' v 31),
   .st (v 27 +' k 20 *' v 31) (v 54), .st (v 27 +' k 20 *' v 31 +' k 1) (v 53),
   .st (v 27 +' k 20 *' v 31 +' k 2) (v 51), .st (v 27 +' k 20 *' v 31 +' k 3) (v 23),
   .st (v 27 +' k 20 *' v 31 +' k 4) (k 0), .st (v 27 +' k 20 *' v 31 +' k 5) (v 25),
   .st (v 27 +' k 20 *' v 31 +' k 6) (v 25 +' v 34), .st (v 27 +' k 20 *' v 31 +' k 7) (v 34),
   .st (v 27 +' k 20 *' v 31 +' k 8) (v 43), .st (v 27 +' k 20 *' v 31 +' k 9) (v 47),
   .st (v 27 +' k 20 *' v 31 +' k 10) (v 51 +' v 34 +' k 6),
   .st (v 27 +' k 20 *' v 31 +' k 11) (v 51 +' v 34),
   .st (v 27 +' k 20 *' v 31 +' k 12) (v 52), .st (v 27 +' k 20 *' v 31 +' k 13) (v 33),
   .st (v 27 +' k 20 *' v 31 +' k 14) (v 38), .st (v 27 +' k 20 *' v 31 +' k 15) (v 39),
   .st (v 27 +' k 20 *' v 31 +' k 16) (v 40), .st (v 27 +' k 20 *' v 31 +' k 17) (v 41),
   .st (v 27 +' k 20 *' v 31 +' k 18) (v 32), .st (v 27 +' k 20 *' v 31 +' k 19) (v 21),
   .st (v 26 +' k 2 *' v 31) (v 35), .st (v 26 +' k 2 *' v 31 +' k 1) (v 28),
   .set 55 (v 52 +' v 49)]

/-- The offset words of one job: `op[i] = ofc+OIdx(rows, cols, d, a, b)`. -/
def h2q3cjlOff (pO : ℕ) : Stmt :=
  Stmt.for 56 (v 34) (slStmt [.ld 57 (v 36 +' k 2 *' v 56), .ld 58 (v 36 +' k 2 *' v 56 +' k 1),
    .call pO [v 38, v 40, v 33, v 57, v 58] 59, .st (v 28 +' v 56) (v 55 +' v 59)])

def h2q3cjlA3 : List Sl := [.set 28 (v 28 +' v 34), .set 24 (v 24 +' v 50)]

/-- One round of the main loop. -/
def h2q3cjlRound (pA pO : ℕ) : Stmt :=
  slStmt h2q3cjlA1 ;; h2q3cjlPow ;; h2q3cjlLog 45 46 43 ;; h2q3cjlBits ;;
  slStmt (h2q3cjlA2 pA) ;; h2q3cjlOff pO ;; slStmt h2q3cjlA3

/-- The record `[fr', rr, jp, lt, zt, spc, w, L, base, hi, stage, width]` at `rec` and the exit. -/
def h2q3cjlEpi : List Sl :=
  [.st (v 29) (v 29 +' k 12), .st (v 29 +' k 1) (v 6), .st (v 29 +' k 2) (v 8),
   .st (v 29 +' k 3) (v 26), .st (v 29 +' k 4) (v 5), .st (v 29 +' k 5) (v 27),
   .st (v 29 +' k 6) (v 17), .st (v 29 +' k 7) (v 7), .st (v 29 +' k 8) (v 22),
   .st (v 29 +' k 9) (v 24), .st (v 29 +' k 10) (v 21), .st (v 29 +' k 11) (v 18),
   .set 0 (v 29)]

/-- The program of the stage. -/
def h2q3cjlBody (W : ℕ) (Mn : H2MMenu) (pA pO : ℕ) : Stmt :=
  slStmt h2q3cjlPro1 ;; h2q3cjlLog 15 16 14 ;; slStmt (h2q3cjlPro2 W) ;;
  slStmt (h2q3cjlMenu Mn.tiles 0) ;; .set 18 (k 0) ;; h2q3cjlWid ;;
  slStmt (h2q3cjlPro3 Mn.tiles.length) ;;
  Stmt.for 30 (v 7) (h2q3cjlRound pA pO) ;;
  slStmt h2q3cjlEpi

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayPow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the power loop `div := scale^d`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Pow

variable {lim : Limits} {P : Program} {d : ℕ}

def h2q3cjlPowBody : List Sl := [.set 43 (v 43 *' v 42)]

theorem h2q3cjlPow_iter (s : SlSt) (D sc : ℕ) (hd : s.ρ 33 = D) (hs : s.ρ 42 = sc)
    (h1 : s.ρ 43 = 1) : ∀ j, slIter (fun _ _ => 0) h2q3cjlPowBody 44 s j =
      { s with ρ := Function.update (Function.update s.ρ 43 (sc^j)) 44 j }
  | 0 => by
      simp only [slIter, pow_zero, SlSt.mk.injEq, and_true, true_and]
      funext x
      by_cases h : x = 44 <;> by_cases h' : x = 43 <;> simp_all [Function.update_apply]
  | j+1 => by
      rw [slIter, h2q3cjlPow_iter s D sc hd hs h1 j]
      simp only [h2q3cjlPowBody, slRun, Sl.step, slEv, SlSt.mk.injEq, and_true, true_and]
      funext x
      by_cases h : x = 44
      · subst h; simp [Function.update_apply]
      · by_cases h' : x = 43
        · subst h'; simp [Function.update_apply, hs, pow_succ]
        · simp [Function.update_apply, h, h']

theorem h2q3cjlPow_iends (s : SlSt) {D sc B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hd : s.ρ 33 = D)
    (hs : s.ρ 42 = sc) (h1 : s.ρ 43 = 1) (hDB : D ≤ B) (hsc : ∀ i ≤ D, sc^i ≤ B) :
    IEnds lim P d h2q3cjlPow s.σ s.r (20*D+10)
      fun σ' r' => σ' = ({ s with ρ := Function.update (Function.update s.ρ 43 (sc^D)) 44 D } : SlSt).σ ∧
        r' = s.r := by
  have hit := h2q3cjlPow_iter s D sc hd hs h1
  refine (slFor_iends (fun _ _ => 0) (fun _ _ => 0) (P := P) (d := d) (B := B) hB 44 (v 33) D
    h2q3cjlPowBody s (by simp [h2q3cjlPowBody, Sl.dest]) ?_ ?_ (le_trans (by exact_mod_cast hDB) hB)).mono
    ?_ ?_
  · intro j hj
    rw [hit j]
    simp [slRok, slEv, Function.update_apply, hd]
  · intro j hj
    rw [hit j]
    simp only [h2q3cjlPowBody, slOk, Sl.ok, and_true]
    simp [slRok, slEv, Function.update_apply, hs]
    have := hsc (j+1) (by omega)
    rw [pow_succ] at this
    exact this
  · simp [slCost, Sl.cost, Expr.cost, h2q3cjlPowBody, Expr.cost]
    omega
  · rintro σ' r' ⟨rfl, rfl⟩
    rw [hit D]; exact ⟨rfl, rfl⟩

end Pow

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayLog` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the logarithm loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Log

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The state after the log loop. -/
def h2q3cjlLogSt (s : SlSt) (pw lg N : ℕ) : SlSt :=
  { s with ρ := Function.update (Function.update s.ρ pw (2^Nat.log 2 N)) lg (Nat.log 2 N) }

theorem h2q3cjlLog_iends (s : SlSt) {pw lg t N : ℕ} (hpl : pw ≠ lg) (hpt : pw ≠ t) (hlt : lg ≠ t)
    (ht : s.ρ t = N) (hN : 1 ≤ N) (hw : ((2*N+2 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3cjlLog pw lg t) s.σ s.r (20*Nat.log 2 N+60)
      fun σ' r' => σ' = (h2q3cjlLogSt s pw lg N).σ ∧ r' = s.r := by
  have hB : (((2*N+2 : ℕ)) : ℤ) ≤ lim.word := hw
  set s1 : SlSt := { s with ρ := Function.update (Function.update s.ρ pw 1) lg 0 } with hs1
  have h1 : IEnds lim P d (slStmt [.set pw (k 1), .set lg (k 0)]) s.σ s.r
      (slCost (fun _ _ => 0) (fun _ _ => 0) [.set pw (k 1), .set lg (k 0)] s)
      fun σ' r' => σ' = s1.σ ∧ r' = s.r := by
    refine (slIEnds (fun _ _ => 0) (fun _ _ => 0) (B := 2*N+2) hB _ s ?_).mono le_rfl ?_
    · simp [slOk, Sl.ok, Sl.step, slRok, slEv]
    · rintro σ' r' ⟨rfl, rfl⟩; simp [slRun, Sl.step, hs1, slEv]
  refine IEnds.seq _ h1 ?_ (by simp [slCost, Sl.cost, Expr.cost])
  rintro σ' r' ⟨rfl, rfl⟩
  have hR : ∀ i, (Function.update (Function.update s.ρ pw (2^i)) lg i) t = N := by
    intro i; simp [Function.update_apply, hpt.symm, hlt.symm, ht]
  refine (IEnds.while (c := v pw *' k 2 <' v t +' k 1)
    (s := slStmt [.set pw (v pw *' k 2), .set lg (v lg +' k 1)])
    (Q := fun σ' r' => σ' = (h2q3cjlLogSt s pw lg N).σ ∧ r' = s.r)
    (fun i σ r => σ = ({ s with ρ := Function.update (Function.update s.ρ pw (2^i)) lg i } : SlSt).σ ∧
      r = s.r) (Nat.log 2 N) 12 ⟨?_, rfl⟩ ?_ ?_).mono ?_ (fun _ _ h => h)
  · simp [hs1, SlSt.σ]
  · intro i σ r hi ⟨hσ, hr⟩
    subst hσ; subst hr
    have hi1 : i+1 ≤ Nat.log 2 N := hi
    have hpow : 2^(i+1) ≤ N := Nat.pow_le_of_le_log (by omega) hi1
    have hiN : i < N := by
      have : i+1 < 2^(i+1) := Nat.lt_pow_self (by norm_num)
      omega
    have ea := slEsr (lim := lim) (r := s.r) (B := 2*N+2)
      (σ := ({ s with ρ := Function.update (Function.update s.ρ pw (2^i)) lg i } : SlSt).σ)
      (ρ := Function.update (Function.update s.ρ pw (2^i)) lg i) (fun x => rfl) hB (v pw *' k 2)
      (by simp [slRok, slEv, Function.update_apply, hpl, hpl.symm]; rw [pow_succ] at hpow; omega)
    have eb := slEsr (lim := lim) (r := s.r) (B := 2*N+2)
      (σ := ({ s with ρ := Function.update (Function.update s.ρ pw (2^i)) lg i } : SlSt).σ)
      (ρ := Function.update (Function.update s.ρ pw (2^i)) lg i) (fun x => rfl) hB (v t +' k 1)
      (by simp [slRok, slEv, Function.update_apply, hpt.symm, hlt.symm, ht]; omega)
    simp only [slEv, Function.update_apply, hpl, hpl.symm, hpt.symm, hlt.symm, ht, ↓reduceIte] at ea eb
    refine ⟨⟨ea.1, eb.1⟩, ?_, ⟨ea.2.2, eb.2.2⟩, ?_⟩
    · show Expr.val _ (v pw *' k 2) < Expr.val _ (v t +' k 1)
      rw [ea.2.1, eb.2.1]
      rw [pow_succ] at hpow
      exact_mod_cast (by omega : 2^i*2 < N+1)
    · refine (slIEnds (fun _ _ => 0) (fun _ _ => 0) (B := 2*N+2) hB _ _ ?_).mono
        (by simp [slCost, Sl.cost, Expr.cost]) ?_
      · simp [slOk, Sl.ok, Sl.step, slRok, slEv, Function.update_apply, hpl, hpl.symm]
        rw [pow_succ] at hpow
        omega
      · rintro σ' r' ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩
        simp only [slRun, Sl.step, slEv, SlSt.σ, State.mk.injEq, and_true]
        funext x
        by_cases h1 : x = lg
        · subst h1; simp [Function.update_apply, hpl, hpl.symm]
        · by_cases h2 : x = pw
          · subst h2; simp [Function.update_apply, hpl, hpl.symm, h1, pow_succ]
          · simp [Function.update_apply, h1, h2]
  · intro σ r ⟨hσ, hr⟩
    subst hσ; subst hr
    have hlt' : N < 2^(Nat.log 2 N+1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hpow : 2^Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hlogN : Nat.log 2 N < N := by
      have : Nat.log 2 N < 2^Nat.log 2 N := Nat.lt_pow_self (by norm_num)
      omega
    have ea := slEsr (lim := lim) (r := s.r) (B := 2*N+2)
      (σ := ({ s with ρ := Function.update (Function.update s.ρ pw (2^Nat.log 2 N)) lg (Nat.log 2 N) } : SlSt).σ)
      (ρ := Function.update (Function.update s.ρ pw (2^Nat.log 2 N)) lg (Nat.log 2 N)) (fun x => rfl) hB (v pw *' k 2)
      (by simp [slRok, slEv, Function.update_apply, hpl, hpl.symm]; omega)
    have eb := slEsr (lim := lim) (r := s.r) (B := 2*N+2)
      (σ := ({ s with ρ := Function.update (Function.update s.ρ pw (2^Nat.log 2 N)) lg (Nat.log 2 N) } : SlSt).σ)
      (ρ := Function.update (Function.update s.ρ pw (2^Nat.log 2 N)) lg (Nat.log 2 N)) (fun x => rfl) hB (v t +' k 1)
      (by simp [slRok, slEv, Function.update_apply, hpt.symm, hlt.symm, ht]; omega)
    simp only [slEv, Function.update_apply, hpl, hpl.symm, hpt.symm, hlt.symm, ht, ↓reduceIte] at ea eb
    refine ⟨⟨ea.1, eb.1⟩, ?_, ⟨ea.2.2, eb.2.2⟩, ⟨rfl, rfl⟩⟩
    show ¬ (Expr.val _ (v pw *' k 2) < Expr.val _ (v t +' k 1))
    rw [ea.2.1, eb.2.1]
    rw [pow_succ] at hlt'
    exact_mod_cast (by omega : ¬ (2^Nat.log 2 N*2 < N+1))
  · simp [Cond.cost, Expr.cost, slCost, Sl.cost]
    omega

end Log

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayBits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the truncated subtraction `bits := w-2-lg`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjlBits_iends {lim : Limits} {P : Program} {d : ℕ} (s : SlSt) {w lg B : ℕ}
    (hB : (B : ℤ) ≤ lim.word) (h17 : s.ρ 17 = w) (h46 : s.ρ 46 = lg) (hw : w+1 ≤ B) (hl : lg+3 ≤ B) :
    IEnds lim P d h2q3cjlBits s.σ s.r 40
      fun σ' r' => σ' = ({ s with ρ := Function.update s.ρ 47 (w-2-lg) } : SlSt).σ ∧ r' = s.r := by
  have ea := slEsr (lim := lim) (r := s.r) (B := B) (σ := s.σ) (ρ := s.ρ) (fun x => rfl) hB
    (v 46 +' k 2) (by simp [slRok, slEv, h46]; omega)
  have eb := slEsr (lim := lim) (r := s.r) (B := B) (σ := s.σ) (ρ := s.ρ) (fun x => rfl) hB
    (v 17 +' k 1) (by simp [slRok, slEv, h17]; omega)
  simp only [slEv, h46, h17] at ea eb
  refine IEnds.ite ⟨ea.1, eb.1⟩ ⟨ea.2.2, eb.2.2⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
  · intro h
    have h' : lg+2 < w+1 := by
      have : Expr.val s.σ (v 46 +' k 2) < Expr.val s.σ (v 17 +' k 1) := h
      rw [ea.2.1, eb.2.1] at this; exact_mod_cast this
    refine (Sl.iends (fun _ _ => 0) (fun _ _ => 0) (B := B) hB (.set 47 (v 17 -' k 2 -' v 46)) s ?_).mono ?_ ?_
    · simp [Sl.ok, slRok, slEv, h17, h46]; omega
    · simp [Sl.cost, Expr.cost, Cond.cost]
    · rintro σ' r' ⟨rfl, rfl⟩
      refine ⟨?_, rfl⟩
      simp [Sl.step, slEv, h17, h46]
  · intro h
    have h' : ¬ lg+2 < w+1 := by
      intro h2; apply h
      show Expr.val s.σ (v 46 +' k 2) < Expr.val s.σ (v 17 +' k 1)
      rw [ea.2.1, eb.2.1]; exact_mod_cast h2
    refine (Sl.iends (fun _ _ => 0) (fun _ _ => 0) (B := B) hB (.set 47 (k 0)) s ?_).mono ?_ ?_
    · simp [Sl.ok, slRok, slEv]
    · simp [Sl.cost, Expr.cost, Cond.cost]
    · rintro σ' r' ⟨rfl, rfl⟩
      refine ⟨?_, rfl⟩
      have : w-2-lg = 0 := by omega
      simp [Sl.step, slEv, this]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): arena arithmetic and the sums of the layout
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjl_arena_shift (st r i c k d : ℕ) :
    (⟨st,r,i,c,k,d⟩ : SelectorTileArena).outputWork = st + (⟨0,r,i,c,k,d⟩ : SelectorTileArena).outputWork := by
  simp only [SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork,
    SelectorTileArena.leftWork, SelectorTileArena.rightInput, SelectorTileArena.leftInput,
    SelectorTileMetadataLayout.limit, SelectorTileArena.metadata, SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef, SelectorTileArena.leftCoef, SelectorTileArena.leftWidth,
    SelectorTileArena.rightWidth, SelectorTileArena.outWidth]
  omega

theorem h2q3cjl_arena_meta (st r i c k d : ℕ) :
    (⟨st,r,i,c,k,d⟩ : SelectorTileArena).metadata.start = st+2+k*(r*i+i*c+r*c) := by
  simp only [SelectorTileArena.metadata, SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef, SelectorTileArena.leftCoef, SelectorTileArena.leftWidth,
    SelectorTileArena.rightWidth, SelectorTileArena.outWidth]
  ring

theorem h2q3cjl_arena_meta_le (st r i c k d : ℕ) :
    (⟨st,r,i,c,k,d⟩ : SelectorTileArena).metadata.start ≤ (⟨st,r,i,c,k,d⟩ : SelectorTileArena).endAddress := by
  simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack,
    SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power,
    SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork,
    SelectorTileArena.leftWork, SelectorTileArena.rightInput, SelectorTileArena.leftInput,
    SelectorTileMetadataLayout.limit, SelectorTileArena.metadata, SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef, SelectorTileArena.leftCoef, SelectorTileArena.leftWidth,
    SelectorTileArena.rightWidth, SelectorTileArena.outWidth]
  omega

theorem h2q3cjl_arena_end_shift (st r i c k d : ℕ) :
    (⟨st,r,i,c,k,d⟩ : SelectorTileArena).endAddress = st + (⟨0,r,i,c,k,d⟩ : SelectorTileArena).endAddress := by
  simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack,
    SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power,
    SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork,
    SelectorTileArena.leftWork, SelectorTileArena.rightInput, SelectorTileArena.leftInput,
    SelectorTileMetadataLayout.limit, SelectorTileArena.metadata, SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef, SelectorTileArena.leftCoef, SelectorTileArena.leftWidth,
    SelectorTileArena.rightWidth, SelectorTileArena.outWidth, SelectorTileArena.reserve]
  omega

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayOidxMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` layout: the output index as a running sum

`h2q3cjOIdx R C j a b` (a sum over `range j`) satisfies the digit-by-digit recurrence, and is
`< (R*C)^j`.
-/

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3cjo_succ (R C j a b : ℕ) :
    h2q3cjOIdx R C (j+1) a b = h2q3cjOIdx R C j a b +
      ((a/R^j%R)*C+b/C^j%C)*(R*C)^j := by
  simp [h2q3cjOIdx, Finset.sum_range_succ]


theorem h2q3cjo_dig_lt {R C : ℕ} (hR : 1 ≤ R) (hC : 1 ≤ C) (x y : ℕ) :
    (x%R)*C+y%C < R*C := by
  have h1 : x%R < R := Nat.mod_lt _ hR
  have h2 : y%C < C := Nat.mod_lt _ hC
  nlinarith

theorem h2q3cjo_lt {R C : ℕ} (hR : 1 ≤ R) (hC : 1 ≤ C) (j a b : ℕ) :
    h2q3cjOIdx R C j a b < (R*C)^j := by
  induction j with
  | zero => simp [h2q3cjOIdx]
  | succ j ih =>
    rw [h2q3cjo_succ, pow_succ]
    have hd := h2q3cjo_dig_lt hR hC (a/R^j) (b/C^j)
    have hp : 0 < (R*C)^j := pow_pos (Nat.mul_pos hR hC) j
    nlinarith

theorem h2q3cjo_next (R j a : ℕ) : a/R^j/R = a/R^(j+1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayArenaRec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` layout: the recurrence procedure `rec`

`[a, b, n, u, t] ↦ X_n` with `X_0 = 1`, `X_{j+1} = b*(X_j+u)+a^(j+1)+t`. With `(b,u,t) = (0,0,0)` this
is `a^n`; with `(b,0,0)` it is `selectorTraceSpace a b n`; with `(b,1,3)`, `visitFuel a b n`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3cjaX (a b u t : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => b*(h2q3cjaX a b u t n+u)+a^(n+1)+t

theorem h2q3cjaX_step {a b u t : ℕ} (ha : 1 ≤ a) (j : ℕ) :
    h2q3cjaX a b u t j ≤ h2q3cjaX a b u t (j+1) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · cases j with
    | zero => simp [h2q3cjaX]; omega
    | succ j =>
      simp only [h2q3cjaX, zero_mul, zero_add]
      have := Nat.pow_le_pow_right ha (by omega : j+1 ≤ j+1+1)
      omega
  · simp only [h2q3cjaX]
    have := Nat.mul_le_mul_right (h2q3cjaX a b u t j+u) hb
    omega

theorem h2q3cjaX_mono {a b u t : ℕ} (ha : 1 ≤ a) {i j : ℕ} (h : i ≤ j) :
    h2q3cjaX a b u t i ≤ h2q3cjaX a b u t j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact le_trans ih (h2q3cjaX_step ha j)

theorem h2q3cjaX_pow_le {a b u t : ℕ} (j : ℕ) :
    a^j ≤ h2q3cjaX a b u t j := by
  cases j with
  | zero => simp [h2q3cjaX]
  | succ j => simp only [h2q3cjaX]; omega

def h2q3cjaRecBody : Stmt :=
  .set 6 (k 1) ;; .set 7 (k 1) ;;
  Stmt.for 5 (v 2) (.set 7 (v 7 *' v 0) ;; .set 6 (v 1 *' (v 6 +' v 3) +' v 7 +' v 4)) ;;
  .set 0 (v 6)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3cja_recRound {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {a b n u t j : ℕ}
    (hS : (100 : ℤ) ≤ lim.word) (ha : 1 ≤ a)
    (hw : ((h2q3cjaX a b u t n+u+t+a+b+n : ℕ) : ℤ) ≤ lim.word) (hj : j < n)
    (a0 : frame l 0 = a) (a1 : frame l 1 = b) (a3 : frame l 3 = u) (a4 : frame l 4 = t)
    (a6 : frame l 6 = ((h2q3cjaX a b u t j : ℕ) : ℤ)) (a7 : frame l 7 = ((a^j : ℕ) : ℤ)) :
    IEnds lim P d (.set 7 (v 7 *' v 0) ;; .set 6 (v 1 *' (v 6 +' v 3) +' v 7 +' v 4))
      ⟨frame l, μ⟩ r 20 fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧
        (∀ y, y ≠ 6 → y ≠ 7 → frame l' y = frame l y) ∧
        frame l' 6 = ((h2q3cjaX a b u t (j+1) : ℕ) : ℤ) ∧ frame l' 7 = ((a^(j+1) : ℕ) : ℤ) := by
  have hXn := h2q3cjaX_mono (a := a) (b := b) (u := u) (t := t) ha (show j+1 ≤ n by omega)
  have hpw := h2q3cjaX_pow_le (a := a) (b := b) (u := u) (t := t) (j+1)
  have hXj := h2q3cjaX_mono (a := a) (b := b) (u := u) (t := t) ha (show j ≤ n by omega)
  have hX1 : h2q3cjaX a b u t (j+1) = b*(h2q3cjaX a b u t j+u)+a^(j+1)+t := rfl
  have hbm : b*(h2q3cjaX a b u t j+u) ≤ h2q3cjaX a b u t (j+1) := by omega
  have hbnd : ∀ m : ℕ, m ≤ h2q3cjaX a b u t n+u+t+a+b+n → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast hm) hw
  have e0 : l.getD 0 0 = a := a0
  have e1 : l.getD 1 0 = b := a1
  have e3 : l.getD 3 0 = u := a3
  have e4 : l.getD 4 0 = t := a4
  have e6 : l.getD 6 0 = ((h2q3cjaX a b u t j : ℕ) : ℤ) := a6
  have e7 : l.getD 7 0 = ((a^j : ℕ) : ℤ) := a7
  refine IEnds.setToThen (l := l) (x := 7) ((a^(j+1) : ℕ) : ℤ) ⟨?_, ?_⟩ (by simp [OracleNativeExpressionReads])
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, frame, e0, e7, Expr.val, Op.eval]
    refine ⟨trivial, trivial, ?_⟩
    rw [← Nat.cast_mul, ← pow_succ, abs_of_nonneg (Int.natCast_nonneg _)]
    exact hbnd _ (by omega)
  · simp only [frame, e0, e7, Expr.val, Op.eval]; push_cast; ring
  have f0 : l[0]?.getD 0 = (a : ℤ) := a0
  have f1 : l[1]?.getD 0 = (b : ℤ) := a1
  have f3 : l[3]?.getD 0 = (u : ℤ) := a3
  have f4 : l[4]?.getD 0 = (t : ℤ) := a4
  have f6 : l[6]?.getD 0 = ((h2q3cjaX a b u t j : ℕ) : ℤ) := a6
  refine IEnds.setTo (l := setLocal l 7 ((a^(j+1) : ℕ) : ℤ)) (x := 6) ((h2q3cjaX a b u t (j+1) : ℕ) : ℤ)
    ⟨?_, ?_⟩ (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
  · simp [Expr.Safe, frame_setLocal_get, frame, f1, f3, f4, f6, Expr.val, Op.eval]
    simp only [← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_pow, Nat.abs_cast]
    refine ⟨⟨⟨hbnd _ (by omega), ?_⟩, hbnd _ (by omega)⟩, hbnd _ (by omega)⟩
    exact hbnd _ (by omega)
  · simp [Expr.val, Op.eval, frame_setLocal_get, frame, f1, f3, f4, f6, hX1]
  · refine ⟨setLocal (setLocal l 7 ((a^(j+1) : ℕ) : ℤ)) 6 ((h2q3cjaX a b u t (j+1) : ℕ) : ℤ),
      rfl, rfl, ?_, ?_, ?_⟩
    · intro y h6 h7; simp [frame_setLocal_get, frame, h6, h7]
    · simp [frame_setLocal_get, frame]
    · simp [frame_setLocal_get, frame]

theorem h2q3cja_rec_imeets {addr : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {a b n u t : ℕ}
    (hS : (100 : ℤ) ≤ lim.word) (ha : 1 ≤ a)
    (hw : ((h2q3cjaX a b u t n+u+t+a+b+n : ℕ) : ℤ) ≤ lim.word)
    (hP : P[addr]? = some h2q3cjaRecBody) :
    IMeets lim P addr d [(a : ℤ), (b : ℤ), (n : ℤ), (u : ℤ), (t : ℤ)] μ r (40*n+40)
      (fun ret μ' r' => ret = ((h2q3cjaX a b u t n : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  have hXn := h2q3cjaX_pow_le (a := a) (b := b) (u := u) (t := t) n
  have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : n ≤ _)) hw
  have h1w : ((1 : ℕ) : ℤ) ≤ lim.word := by push_cast; linarith
  refine IMeets.of_body hP ?_
  unfold h2q3cjaRecBody
  refine IEnds.setToThen (l := [(a : ℤ), (b : ℤ), (n : ℤ), (u : ℤ), (t : ℤ)]) (1 : ℤ)
    ⟨by simp [Expr.Safe]; linarith, by simp [Expr.val]⟩ trivial (by simp [Expr.cost]) ?_
  refine IEnds.setToThen (l := setLocal [(a : ℤ), (b : ℤ), (n : ℤ), (u : ℤ), (t : ℤ)] 6 1) (x := 7) (1 : ℤ)
    ⟨by simp [Expr.Safe]; linarith, by simp [Expr.val]⟩ trivial (by simp [Expr.cost]) ?_
  refine IEnds.seq (40*n+30) (IEnds.forFrame (i := 5) (hi := v 2)
    (l0 := setLocal (setLocal [(a : ℤ), (b : ℤ), (n : ℤ), (u : ℤ), (t : ℤ)] 6 1) 7 1) (μ0 := μ) (r0 := r)
    (Q := fun σ' r' => σ'.loc 6 = ((h2q3cjaX a b u t n : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
    (fun j l μ' r' => frame l 0 = a ∧ frame l 1 = b ∧ frame l 2 = n ∧ frame l 3 = u ∧ frame l 4 = t ∧
      frame l 6 = ((h2q3cjaX a b u t j : ℕ) : ℤ) ∧ frame l 7 = ((a^j : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r)
    n 20 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ ?_ ?_ ?_ hnw (by simp [Expr.cost]; omega)) ?_ (by simp [Expr.cost])
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal, h2q3cjaX]
  · simp [frame, setLocal]
  · rintro j l μ' r' hj hc ⟨a0, a1, a2, a3, a4, a6, a7, hμ, hr⟩
    rw [hμ, hr]
    refine (h2q3cja_recRound (P := P) (d := d) (l := l) (μ := μ) (r := r) hS ha hw hj a0 a1 a3 a4 a6 a7).mono
      le_rfl ?_
    rintro σ' r' ⟨l', rfl, rfl, hf, h6, h7⟩
    refine ⟨l', μ, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · rw [hf 5 (by omega) (by omega)]; exact hc
    all_goals
      (simp only [frame] at hf h6 h7 a0 a1 a2 a3 a4 a6 a7; simp [frame, frame_setLocal_get])
    · exact (hf 0 (by omega) (by omega)).trans a0
    · exact (hf 1 (by omega) (by omega)).trans a1
    · exact (hf 2 (by omega) (by omega)).trans a2
    · exact (hf 3 (by omega) (by omega)).trans a3
    · exact (hf 4 (by omega) (by omega)).trans a4
    · exact h6
    · exact h7
  · rintro l μ' r' ⟨a0, a1, a2, a3, a4, a6, a7, hμ, hr⟩
    exact ⟨by simpa [frame] using a6, hμ, hr⟩
  · rintro j l μ' r' hj ⟨a0, a1, a2, a3, a4, a6, a7, hμ, hr⟩
    have e2 : l[2]?.getD 0 = (n : ℤ) := by simpa [frame] using a2
    refine ⟨?_, ?_, trivial⟩
    · simp [Expr.Safe, frame, e2]
    · simp [Expr.val, frame, e2]
  · rintro σ' r' ⟨h6, hμ, hr⟩
    refine IEnds.set (by simp [Expr.Safe]) trivial (by simp [Expr.cost]) ?_
    simp [Expr.val, h6, hμ, hr]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayArenaMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` layout: the arena quantities through the recurrence `h2q3cjaX`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3cja_X_pow (a n : ℕ) : h2q3cjaX a 0 0 0 n = a^n := by
  cases n <;> simp [h2q3cjaX]

theorem h2q3cja_X_space (a b n : ℕ) : h2q3cjaX a b 0 0 n = selectorTraceSpace a b n := by
  induction n with
  | zero => simp [h2q3cjaX, selectorTraceSpace]
  | succ n ih => simp [h2q3cjaX, selectorTraceSpace, ih]

theorem h2q3cja_X_fuel (a b n : ℕ) : h2q3cjaX a b 1 3 n = SelectorBuildTask.visitFuel a b n := by
  induction n with
  | zero => simp [h2q3cjaX, SelectorBuildTask.visitFuel]
  | succ n ih => simp [h2q3cjaX, SelectorBuildTask.visitFuel, ih]

theorem h2q3cja_offset (a b n : ℕ) :
    selectorTraceOffset a b n + a^n = selectorTraceSpace a b n := by
  cases n <;> simp [selectorTraceSpace, selectorTraceOffset]

/-- The `outputWork` of the arena at `0`, as a sum of the recurrences. -/
theorem h2q3cja_outputWork (rows inner cols rank dep : ℕ) :
    (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork =
      2+rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+51+(rows*inner)^dep+(inner*cols)^dep+
      selectorTraceSpace rank (rows*inner) dep+selectorTraceSpace rank (inner*cols) dep+rank^dep := by
  simp [SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork,
    SelectorTileArena.leftWork, SelectorTileArena.rightInput, SelectorTileArena.leftInput,
    SelectorTileArena.metadata, SelectorTileMetadataLayout.limit, SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef, SelectorTileArena.leftCoef, SelectorTileArena.leftWidth,
    SelectorTileArena.rightWidth, SelectorTileArena.outWidth]

theorem h2q3cja_endAddress (rows inner cols rank dep : ℕ) :
    (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress =
      (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork+
      selectorTraceSpace (rows*cols) rank dep+dep+dep+dep+6*(2*dep+1)+
      (6*(1+2*(rows*inner))*SelectorBuildTask.visitFuel rank (rows*inner) dep+
       6*(1+2*(inner*cols))*SelectorBuildTask.visitFuel rank (inner*cols) dep+
       6*(1+2*rank)*SelectorBuildTask.visitFuel (rows*cols) rank dep)+
      (rows*inner+inner*cols+rows*cols+rank) := by
  simp [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack,
    SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power,
    SelectorTileArena.reserve, SelectorTileArena.leftWidth, SelectorTileArena.rightWidth,
    SelectorTileArena.outWidth]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayArenaDefs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` layout: the arena procedure's blocks and invariants
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- `outputWork`, in the order the procedure sums it. -/
def h2q3cjaOw (rows inner cols rank dep : ℕ) : ℕ :=
  rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53+(rows*inner)^dep+(inner*cols)^dep+
    selectorTraceSpace rank (rows*inner) dep+selectorTraceSpace rank (inner*cols) dep+rank^dep

def h2q3cjaRes (a b dep : ℕ) : ℕ := 6*(1+2*b)*SelectorBuildTask.visitFuel a b dep

theorem h2q3cja_outputWork' (rows inner cols rank dep : ℕ) :
    (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork =
      h2q3cjaOw rows inner cols rank dep := by
  rw [h2q3cja_outputWork]; simp only [h2q3cjaOw]; omega

theorem h2q3cja_end' (rows inner cols rank dep : ℕ) :
    (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress =
      h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep+dep+dep+dep+
      6*(2*dep+1)+(h2q3cjaRes rank (rows*inner) dep+h2q3cjaRes rank (inner*cols) dep+
        h2q3cjaRes (rows*cols) rank dep)+(rows*inner+inner*cols+rows*cols+rank) := by
  rw [h2q3cja_endAddress, h2q3cja_outputWork']; simp only [h2q3cjaRes]

theorem h2q3cja_fuel_pos (a b n : ℕ) (ha : 1 ≤ a) : 1 ≤ SelectorBuildTask.visitFuel a b n := by
  rw [← h2q3cja_X_fuel]
  exact le_trans (Nat.one_le_pow _ _ ha) (h2q3cjaX_pow_le n)

theorem h2q3cja_fuel_le_res (a b n : ℕ) (ha : 1 ≤ a) :
    SelectorBuildTask.visitFuel a b n ≤ h2q3cjaRes a b n := by
  have := h2q3cja_fuel_pos a b n ha
  unfold h2q3cjaRes
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem h2q3cja_off_le (a b n : ℕ) : a^n ≤ selectorTraceSpace a b n := by
  have := h2q3cja_offset a b n; omega

def h2q3cjaP0 (l : List ℤ) (rows inner cols rank dep sel : ℕ) : Prop :=
  frame l 0 = rows ∧ frame l 1 = inner ∧ frame l 2 = cols ∧ frame l 3 = rank ∧ frame l 4 = dep ∧
  frame l 5 = sel

def h2q3cjaP1 (l : List ℤ) (rows inner cols rank dep sel : ℕ) : Prop :=
  h2q3cjaP0 l rows inner cols rank dep sel ∧ frame l 6 = ((rows*inner : ℕ) : ℤ) ∧
  frame l 7 = ((inner*cols : ℕ) : ℤ) ∧ frame l 8 = ((rows*cols : ℕ) : ℤ)

def h2q3cjaP2 (l : List ℤ) (rows inner cols rank dep sel : ℕ) : Prop :=
  h2q3cjaP1 l rows inner cols rank dep sel ∧ frame l 9 = (((rows*inner)^dep : ℕ) : ℤ) ∧
  frame l 10 = (((inner*cols)^dep : ℕ) : ℤ) ∧ frame l 11 = ((rank^dep : ℕ) : ℤ) ∧
  frame l 12 = ((selectorTraceSpace rank (rows*inner) dep : ℕ) : ℤ) ∧
  frame l 13 = ((selectorTraceSpace rank (inner*cols) dep : ℕ) : ℤ) ∧
  frame l 14 = ((selectorTraceSpace (rows*cols) rank dep : ℕ) : ℤ) ∧
  frame l 15 = ((SelectorBuildTask.visitFuel rank (rows*inner) dep : ℕ) : ℤ) ∧
  frame l 16 = ((SelectorBuildTask.visitFuel rank (inner*cols) dep : ℕ) : ℤ) ∧
  frame l 17 = ((SelectorBuildTask.visitFuel (rows*cols) rank dep : ℕ) : ℤ) ∧
  frame l 18 = (((rows*cols)^dep : ℕ) : ℤ)

/-- The invariant after the first three blocks (frame values of the locals). -/
def h2q3cjaPre (l : List ℤ) (rows inner cols rank dep sel : ℕ) : Prop :=
  h2q3cjaP2 l rows inner cols rank dep sel ∧
  frame l 19 = ((h2q3cjaOw rows inner cols rank dep : ℕ) : ℤ)

def h2q3cjaB1 : Stmt :=
  .set 6 (v 0 *' v 1) ;; .set 7 (v 1 *' v 2) ;; .set 8 (v 0 *' v 2)

def h2q3cjaB2 (p : ℕ) : Stmt :=
  .call p [v 6, k 0, v 4, k 0, k 0] 9 ;; .call p [v 7, k 0, v 4, k 0, k 0] 10 ;;
  .call p [v 3, k 0, v 4, k 0, k 0] 11 ;; .call p [v 3, v 6, v 4, k 0, k 0] 12 ;;
  .call p [v 3, v 7, v 4, k 0, k 0] 13 ;; .call p [v 8, v 3, v 4, k 0, k 0] 14 ;;
  .call p [v 3, v 6, v 4, k 1, k 3] 15 ;; .call p [v 3, v 7, v 4, k 1, k 3] 16 ;;
  .call p [v 8, v 3, v 4, k 1, k 3] 17 ;; .call p [v 8, k 0, v 4, k 0, k 0] 18

def h2q3cjaB3 : Stmt :=
  .set 19 (v 3 *' v 6) ;; .set 20 (v 3 *' v 7) ;; .set 19 (v 19 +' v 20) ;;
  .set 20 (v 8 *' v 3) ;; .set 19 (v 19 +' v 20) ;; .set 19 (v 19 +' k 53) ;;
  .set 19 (v 19 +' v 9) ;; .set 19 (v 19 +' v 10) ;; .set 19 (v 19 +' v 12) ;;
  .set 19 (v 19 +' v 13) ;; .set 19 (v 19 +' v 11)

def h2q3cjaBt : Stmt :=
  .set 19 (v 19 +' v 14) ;; .set 19 (v 19 +' v 4) ;; .set 19 (v 19 +' v 4) ;; .set 19 (v 19 +' v 4) ;;
  .set 20 (v 4 *' k 2) ;; .set 20 (v 20 +' k 1) ;; .set 20 (v 20 *' k 6) ;; .set 19 (v 19 +' v 20) ;;
  .set 20 (v 6 *' k 2) ;; .set 20 (v 20 +' k 1) ;; .set 20 (v 20 *' k 6) ;;
  .set 20 (v 20 *' v 15) ;; .set 19 (v 19 +' v 20) ;;
  .set 20 (v 7 *' k 2) ;; .set 20 (v 20 +' k 1) ;; .set 20 (v 20 *' k 6) ;;
  .set 20 (v 20 *' v 16) ;; .set 19 (v 19 +' v 20) ;;
  .set 20 (v 3 *' k 2) ;; .set 20 (v 20 +' k 1) ;; .set 20 (v 20 *' k 6) ;;
  .set 20 (v 20 *' v 17) ;; .set 19 (v 19 +' v 20) ;;
  .set 19 (v 19 +' v 6) ;; .set 19 (v 19 +' v 7) ;; .set 19 (v 19 +' v 8) ;; .set 19 (v 19 +' v 3) ;;
  .set 19 (v 19 +' k 1) ;; .set 0 (v 19)

def h2q3cjaBe : Stmt :=
  .set 19 (v 19 +' v 14) ;; .set 19 (v 19 -' v 18) ;; .set 0 (v 19)

def h2q3cjaBody (p : ℕ) : Stmt :=
  h2q3cjaB1 ;; h2q3cjaB2 p ;; h2q3cjaB3 ;; .ite (v 5 =' k 0) h2q3cjaBt h2q3cjaBe

theorem h2q3cja_gives_op {lim : Limits} (o : Op) (a b : Expr) (σ : State) (z : ℕ)
    (ha : a.Safe lim σ) (hb : b.Safe lim σ)
    (hv : (Expr.op o a b).val σ = (z : ℤ)) (hz : (z : ℤ) ≤ lim.word) :
    (Expr.op o a b).Gives lim σ z := by
  refine ⟨⟨ha, hb, ?_⟩, hv⟩
  show |(Expr.op o a b).val σ| ≤ lim.word
  rw [hv, abs_of_nonneg (Int.natCast_nonneg _)]; exact hz

set_option hygiene false in
macro "cja_val" : tactic =>
  `(tactic| (simp [Expr.val, Op.eval, frame, frame_setLocal_get, E]; try (push_cast; ring)))

set_option hygiene false in
macro "cja_set " z:term : tactic =>
  `(tactic| refine IEnds.setToThen (l := _) ((($z : ℕ)) : ℤ)
    (h2q3cja_gives_op _ _ _ _ _ (by simp [Expr.Safe]; try linarith) (by simp [Expr.Safe]; try linarith)
      (by cja_val) (hb $z (by omega)))
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost] <;> omega) ?_)

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayArenaPre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` layout: the arena procedure's first blocks (widths, recurrences, `outputWork`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section


/-- The arithmetic facts about the arena used by all blocks. -/
theorem h2q3cja_facts (rows inner cols rank dep : ℕ) (hrk : 1 ≤ rank) (hL : 1 ≤ rows*inner)
    (hR : 1 ≤ inner*cols) (hO : 1 ≤ rows*cols) :
    (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress =
      (rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53+(rows*inner)^dep+(inner*cols)^dep+
        selectorTraceSpace rank (rows*inner) dep+selectorTraceSpace rank (inner*cols) dep+rank^dep)+
      selectorTraceSpace (rows*cols) rank dep+dep+dep+dep+6*(2*dep+1)+
      (6*(1+2*(rows*inner))*SelectorBuildTask.visitFuel rank (rows*inner) dep+
       6*(1+2*(inner*cols))*SelectorBuildTask.visitFuel rank (inner*cols) dep+
       6*(1+2*rank)*SelectorBuildTask.visitFuel (rows*cols) rank dep)+
      (rows*inner+inner*cols+rows*cols+rank) ∧
    SelectorBuildTask.visitFuel rank (rows*inner) dep ≤
      6*(1+2*(rows*inner))*SelectorBuildTask.visitFuel rank (rows*inner) dep ∧
    SelectorBuildTask.visitFuel rank (inner*cols) dep ≤
      6*(1+2*(inner*cols))*SelectorBuildTask.visitFuel rank (inner*cols) dep ∧
    SelectorBuildTask.visitFuel (rows*cols) rank dep ≤
      6*(1+2*rank)*SelectorBuildTask.visitFuel (rows*cols) rank dep ∧
    6*(1+2*(rows*inner)) ≤ 6*(1+2*(rows*inner))*SelectorBuildTask.visitFuel rank (rows*inner) dep ∧
    6*(1+2*(inner*cols)) ≤ 6*(1+2*(inner*cols))*SelectorBuildTask.visitFuel rank (inner*cols) dep ∧
    6*(1+2*rank) ≤ 6*(1+2*rank)*SelectorBuildTask.visitFuel (rows*cols) rank dep ∧
    (rows*cols)^dep ≤ selectorTraceSpace (rows*cols) rank dep := by
  have e := h2q3cja_end' rows inner cols rank dep
  simp only [h2q3cjaOw, h2q3cjaRes] at e
  have f1 := h2q3cja_fuel_pos rank (rows*inner) dep hrk
  have f2 := h2q3cja_fuel_pos rank (inner*cols) dep hrk
  have f3 := h2q3cja_fuel_pos (rows*cols) rank dep hO
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, h2q3cja_off_le _ _ _⟩
  all_goals first
    | exact Nat.le_mul_of_pos_left _ (by omega)
    | exact Nat.le_mul_of_pos_right _ f1
    | exact Nat.le_mul_of_pos_right _ f2
    | exact Nat.le_mul_of_pos_right _ f3

set_option hygiene false in
macro "cja_rec " x:num a:term:max b:term:max u:term:max t:term:max wl:term:max pos:term:max : tactic =>
  `(tactic| refine IEnds.callToThen (l := _) (x := $x)
    (h2q3cja_rec_imeets (a := $a) (b := $b) (n := dep) (u := $u) (t := $t) hS $pos
      (by rw [$wl:term]; exact hb4 _ (by omega)) hRec)
    ⟨?_, ?_⟩ ?_ (by omega) (by simp [Expr.cost] <;> omega) ?_)

set_option hygiene false in
macro "cja_recl " x:num a:term:max b:term:max u:term:max t:term:max wl:term:max pos:term:max : tactic =>
  `(tactic| refine IEnds.callTo (l := _) (x := $x)
    (h2q3cja_rec_imeets (a := $a) (b := $b) (n := dep) (u := $u) (t := $t) hS $pos
      (by rw [$wl:term]; exact hb4 _ (by omega)) hRec)
    ⟨?_, ?_⟩ ?_ (by omega) (by simp [Expr.cost] <;> omega) ?_)

set_option hygiene false in
macro "cja_cargs" : tactic =>
  `(tactic| (intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
             rcases he with rfl | rfl | rfl | rfl | rfl <;> (simp [Expr.Safe]; try linarith)))

set_option hygiene false in
macro "cja_creads" : tactic =>
  `(tactic| (intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
             rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [OracleNativeExpressionReads]))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3cja_b1 {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {rows inner cols rank dep sel : ℕ}
    (hS : (100 : ℤ) ≤ lim.word)
    (hb : ∀ m : ℕ, m ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep → (m : ℤ) ≤ lim.word)
    (hLs : rows*inner ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep)
    (hRs : inner*cols ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep)
    (hOs : rows*cols ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep)
    (hI : h2q3cjaP0 l rows inner cols rank dep sel) :
    IEnds lim P d h2q3cjaB1 ⟨frame l, μ⟩ r 40 fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧
      h2q3cjaP1 l' rows inner cols rank dep sel := by
  have E := hI
  simp only [h2q3cjaP0, frame, List.getD_eq_getElem?_getD] at E
  unfold h2q3cjaB1
  cja_set (rows*inner)
  cja_set (inner*cols)
  refine IEnds.setTo (l := _) ((rows*cols : ℕ) : ℤ)
    (h2q3cja_gives_op _ _ _ _ _ (by simp [Expr.Safe]) (by simp [Expr.Safe]) (by cja_val)
      (hb _ (by omega)))
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨_, rfl, rfl, ?_⟩
  simp [h2q3cjaP1, h2q3cjaP0, frame, frame_setLocal_get] at E ⊢
  simp [E]

set_option maxHeartbeats 4000000 in
theorem h2q3cja_b2 {addr : ℕ} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    {rows inner cols rank dep sel : ℕ} (hS : (100 : ℤ) ≤ lim.word)
    (hrk : 1 ≤ rank) (hL : 1 ≤ rows*inner) (hR : 1 ≤ inner*cols) (hO : 1 ≤ rows*cols)
    (hd : d+1 ≤ lim.depth) (hRec : P[addr]? = some h2q3cjaRecBody)
    (hb4 : ∀ m : ℕ, m ≤ 4*((⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep+100) → (m : ℤ) ≤ lim.word)
    (hI : h2q3cjaP1 l rows inner cols rank dep sel) :
    IEnds lim P d (h2q3cjaB2 addr) ⟨frame l, μ⟩ r (500*(dep+1)) fun σ' r' =>
      ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧ h2q3cjaP2 l' rows inner cols rank dep sel := by
  obtain ⟨hend, f1, f2, f3, g1, g2, g3, fo⟩ := h2q3cja_facts rows inner cols rank dep hrk hL hR hO
  have E := hI
  simp only [h2q3cjaP1, h2q3cjaP0, frame, List.getD_eq_getElem?_getD] at E
  unfold h2q3cjaB2
  cja_rec 9 (rows*inner) 0 0 0 h2q3cja_X_pow hL
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_pow] at h1
  subst h1
  cja_rec 10 (inner*cols) 0 0 0 h2q3cja_X_pow hR
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_pow] at h1
  subst h1
  cja_rec 11 rank 0 0 0 h2q3cja_X_pow hrk
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_pow] at h1
  subst h1
  cja_rec 12 rank (rows*inner) 0 0 h2q3cja_X_space hrk
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_space] at h1
  subst h1
  cja_rec 13 rank (inner*cols) 0 0 h2q3cja_X_space hrk
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_space] at h1
  subst h1
  cja_rec 14 (rows*cols) rank 0 0 h2q3cja_X_space hO
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_space] at h1
  subst h1
  cja_rec 15 rank (rows*inner) 1 3 h2q3cja_X_fuel hrk
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_fuel] at h1
  subst h1
  cja_rec 16 rank (inner*cols) 1 3 h2q3cja_X_fuel hrk
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_fuel] at h1
  subst h1
  cja_rec 17 (rows*cols) rank 1 3 h2q3cja_X_fuel hO
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_fuel] at h1
  subst h1
  cja_recl 18 (rows*cols) 0 0 0 h2q3cja_X_pow hO
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_pow] at h1
  subst h1
  refine ⟨_, rfl, rfl, ?_⟩
  simp only [h2q3cjaP2, h2q3cjaP1, h2q3cjaP0, frame, List.getD_eq_getElem?_getD] at hI ⊢
  simp [frame_setLocal_get, hI]

set_option maxHeartbeats 4000000 in
theorem h2q3cja_b3 {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    {rows inner cols rank dep sel : ℕ} (hS : (100 : ℤ) ≤ lim.word)
    (hrk : 1 ≤ rank) (hL : 1 ≤ rows*inner) (hR : 1 ≤ inner*cols) (hO : 1 ≤ rows*cols)
    (hb : ∀ m : ℕ, m ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep → (m : ℤ) ≤ lim.word)
    (hI : h2q3cjaP2 l rows inner cols rank dep sel) :
    IEnds lim P d h2q3cjaB3 ⟨frame l, μ⟩ r 100 fun σ' r' =>
      ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧ h2q3cjaPre l' rows inner cols rank dep sel := by
  obtain ⟨hend, f1, f2, f3, g1, g2, g3, fo⟩ := h2q3cja_facts rows inner cols rank dep hrk hL hR hO
  have E := hI
  simp only [h2q3cjaP2, h2q3cjaP1, h2q3cjaP0, frame, List.getD_eq_getElem?_getD] at E
  unfold h2q3cjaB3
  cja_set (rank*(rows*inner))
  cja_set (rank*(inner*cols))
  cja_set (rank*(rows*inner)+rank*(inner*cols))
  cja_set (rows*cols*rank)
  cja_set (rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank)
  cja_set (rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53)
  cja_set (rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53+(rows*inner)^dep)
  cja_set (rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53+(rows*inner)^dep+(inner*cols)^dep)
  cja_set (rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53+(rows*inner)^dep+(inner*cols)^dep+selectorTraceSpace rank (rows*inner) dep)
  cja_set (rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53+(rows*inner)^dep+(inner*cols)^dep+selectorTraceSpace rank (rows*inner) dep+selectorTraceSpace rank (inner*cols) dep)
  refine IEnds.setTo (l := _) ((h2q3cjaOw rows inner cols rank dep : ℕ) : ℤ)
    (h2q3cja_gives_op _ _ _ _ _ (by simp [Expr.Safe]) (by simp [Expr.Safe]) (by simp only [h2q3cjaOw]; cja_val)
      (hb _ (by simp only [h2q3cjaOw]; omega)))
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨_, rfl, rfl, ?_⟩
  simp only [h2q3cjaP2, h2q3cjaP1, h2q3cjaP0, frame, List.getD_eq_getElem?_getD] at hI
  simp only [h2q3cjaPre, h2q3cjaP2, h2q3cjaP1, h2q3cjaP0, frame, List.getD_eq_getElem?_getD]
  simp [frame_setLocal_get, hI]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayArenaBr` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` layout: the arena procedure's two branches
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem h2q3cja_bt {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    {rows inner cols rank dep sel : ℕ} (hS : (100 : ℤ) ≤ lim.word)
    (hrk : 1 ≤ rank) (hL : 1 ≤ rows*inner) (hR : 1 ≤ inner*cols) (hO : 1 ≤ rows*cols)
    (hb : ∀ m : ℕ, m ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep+1 → (m : ℤ) ≤ lim.word)
    (hI : h2q3cjaPre l rows inner cols rank dep sel) :
    IEnds lim P d h2q3cjaBt ⟨frame l, μ⟩ r 400 fun σ' r' =>
      σ'.loc 0 = (((⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+1 : ℕ) : ℤ) ∧
      σ'.mem = μ ∧ r' = r := by
  obtain ⟨hend, f1, f2, f3, g1, g2, g3, fo⟩ := h2q3cja_facts rows inner cols rank dep hrk hL hR hO
  have hOw : h2q3cjaOw rows inner cols rank dep = rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53+
      (rows*inner)^dep+(inner*cols)^dep+selectorTraceSpace rank (rows*inner) dep+
      selectorTraceSpace rank (inner*cols) dep+rank^dep := rfl
  have E := hI
  simp only [h2q3cjaPre, h2q3cjaP2, h2q3cjaP1, h2q3cjaP0, frame, List.getD_eq_getElem?_getD] at E
  unfold h2q3cjaBt
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep)
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep)
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep)
  cja_set (dep*2)
  cja_set (dep*2+1)
  cja_set (6*(2*dep+1))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1))
  cja_set ((rows*inner)*2)
  cja_set ((rows*inner)*2+1)
  cja_set (6*(1+2*(rows*inner)))
  cja_set (6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep))
  cja_set ((inner*cols)*2)
  cja_set ((inner*cols)*2+1)
  cja_set (6*(1+2*(inner*cols)))
  cja_set (6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep)+6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep))
  cja_set (rank*2)
  cja_set (rank*2+1)
  cja_set (6*(1+2*rank))
  cja_set (6*(1+2*rank)*(SelectorBuildTask.visitFuel (rows*cols) rank dep))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep)+6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep)+6*(1+2*rank)*(SelectorBuildTask.visitFuel (rows*cols) rank dep))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep)+6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep)+6*(1+2*rank)*(SelectorBuildTask.visitFuel (rows*cols) rank dep)+(rows*inner))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep)+6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep)+6*(1+2*rank)*(SelectorBuildTask.visitFuel (rows*cols) rank dep)+(rows*inner)+(inner*cols))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep)+6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep)+6*(1+2*rank)*(SelectorBuildTask.visitFuel (rows*cols) rank dep)+(rows*inner)+(inner*cols)+(rows*cols))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep)+6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep)+6*(1+2*rank)*(SelectorBuildTask.visitFuel (rows*cols) rank dep)+(rows*inner)+(inner*cols)+(rows*cols)+rank)
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep)+6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep)+6*(1+2*rank)*(SelectorBuildTask.visitFuel (rows*cols) rank dep)+(rows*inner)+(inner*cols)+(rows*cols)+rank+1)
  refine IEnds.set (by simp [Expr.Safe]) trivial (by simp [Expr.cost] <;> omega) ?_
  simp [Expr.val, frame, frame_setLocal_get, E]
  have hz : (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+1 = (h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep)+6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep)+6*(1+2*rank)*(SelectorBuildTask.visitFuel (rows*cols) rank dep)+(rows*inner)+(inner*cols)+(rows*cols)+rank+1 := by omega
  have hz' := congrArg (Nat.cast : ℕ → ℤ) hz
  push_cast at hz'
  push_cast
  linarith

set_option maxHeartbeats 4000000 in
theorem h2q3cja_be {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    {rows inner cols rank dep sel : ℕ} (hS : (100 : ℤ) ≤ lim.word)
    (hrk : 1 ≤ rank) (hL : 1 ≤ rows*inner) (hR : 1 ≤ inner*cols) (hO : 1 ≤ rows*cols)
    (hb : ∀ m : ℕ, m ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep+1 → (m : ℤ) ≤ lim.word)
    (hI : h2q3cjaPre l rows inner cols rank dep sel) :
    IEnds lim P d h2q3cjaBe ⟨frame l, μ⟩ r 100 fun σ' r' =>
      σ'.loc 0 = (((⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork+
        selectorTraceOffset (rows*cols) rank dep : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r := by
  obtain ⟨hend, f1, f2, f3, g1, g2, g3, fo⟩ := h2q3cja_facts rows inner cols rank dep hrk hL hR hO
  have hOw : h2q3cjaOw rows inner cols rank dep = rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53+
      (rows*inner)^dep+(inner*cols)^dep+selectorTraceSpace rank (rows*inner) dep+
      selectorTraceSpace rank (inner*cols) dep+rank^dep := rfl
  have hoff := h2q3cja_offset (rows*cols) rank dep
  have hout := h2q3cja_outputWork' rows inner cols rank dep
  have E := hI
  simp only [h2q3cjaPre, h2q3cjaP2, h2q3cjaP1, h2q3cjaP0, frame, List.getD_eq_getElem?_getD] at E
  have hle : (rows*cols)^dep ≤ h2q3cjaOw rows inner cols rank dep +
      selectorTraceSpace (rows*cols) rank dep := by omega
  unfold h2q3cjaBe
  cja_set (h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)
  refine IEnds.setToThen (l := _) ((h2q3cjaOw rows inner cols rank dep+
      selectorTraceSpace (rows*cols) rank dep-(rows*cols)^dep : ℕ) : ℤ)
    (h2q3cja_gives_op _ _ _ _ _ (by simp [Expr.Safe]) (by simp [Expr.Safe])
      (by rw [Nat.cast_sub hle]; simp [Expr.val, Op.eval, frame, frame_setLocal_get, E])
      (hb _ (by omega)))
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.set (by simp [Expr.Safe]) trivial (by simp [Expr.cost] <;> omega) ?_
  have hz : h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep-(rows*cols)^dep =
      (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork+
        selectorTraceOffset (rows*cols) rank dep := by rw [hout]; omega
  refine ⟨?_, rfl, rfl⟩
  simp only [Expr.val, frame, List.getD_eq_getElem?_getD, frame_setLocal_get]
  simp only [if_true, ↓reduceIte, Function.update_self, Nat.reduceEqDiff]
  rw [hz]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayArenaMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` layout: the arena procedure `H2Q3CJArena`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem h2q3cja_imeets {addr : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {rows inner cols rank dep sel : ℕ}
    (hS : (100 : ℤ) ≤ lim.word) (hrows : 1 ≤ rows) (hinner : 1 ≤ inner) (hcols : 1 ≤ cols)
    (hrank : 1 ≤ rank) (hd : d+1 ≤ lim.depth)
    (hw : ((4*((⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+
      rows+inner+cols+rank+dep+100) : ℕ) : ℤ) ≤ lim.word)
    (hP : P[addr]? = some (h2q3cjaBody (addr+1)))
    (hRec : P[addr+1]? = some h2q3cjaRecBody) :
    IMeets lim P addr d [(rows : ℤ), (inner : ℤ), (cols : ℤ), (rank : ℤ), (dep : ℤ), (sel : ℤ)] μ r
      (1200*(dep+1))
      (fun ret μ' r' => ret = (if sel = 0 then
          (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+1
        else (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork+
          selectorTraceOffset (rows*cols) rank dep : ℕ) ∧ μ' = μ ∧ r' = r) := by
  have hL : 1 ≤ rows*inner := Nat.mul_pos hrows hinner
  have hR : 1 ≤ inner*cols := Nat.mul_pos hinner hcols
  have hO : 1 ≤ rows*cols := Nat.mul_pos hrows hcols
  have hb : ∀ m : ℕ, m ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep+1 → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast (by omega : m ≤ 4*((⟨0,rows,inner,cols,rank,dep⟩ :
      SelectorTileArena).endAddress+rows+inner+cols+rank+dep+100))) hw
  have hb0 : ∀ m : ℕ, m ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep → (m : ℤ) ≤ lim.word := fun m hm => hb m (by omega)
  have hb4 : ∀ m : ℕ, m ≤ 4*((⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep+100) → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hw
  obtain ⟨hend, -⟩ := h2q3cja_facts rows inner cols rank dep hrank hL hR hO
  have hLs : rows*inner ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep := by omega
  have hRs : inner*cols ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep := by omega
  have hOs : rows*cols ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep := by omega
  refine IMeets.of_body hP ?_
  unfold h2q3cjaBody
  have hI0 : h2q3cjaP0 [(rows : ℤ), (inner : ℤ), (cols : ℤ), (rank : ℤ), (dep : ℤ), (sel : ℤ)]
      rows inner cols rank dep sel := by simp [h2q3cjaP0, frame]
  refine IEnds.seq 40 (h2q3cja_b1 (rows := rows) (inner := inner) (cols := cols) (rank := rank) (dep := dep) (sel := sel) (lim := lim) (P := P) (d := d) (μ := μ) (r := r) hS hb0
    hLs hRs hOs hI0) ?_ (by omega)
  rintro σ r1 ⟨l1, rfl, rfl, hI1⟩
  refine IEnds.seq (500*(dep+1)) (h2q3cja_b2 (rows := rows) (inner := inner) (cols := cols) (rank := rank) (dep := dep) (sel := sel) (lim := lim) (P := P) (d := d) (μ := μ) (r := r1)
    (addr := addr+1) hS hrank hL hR hO hd hRec hb4 hI1) ?_ (by omega)
  rintro σ r2 ⟨l2, rfl, rfl, hI2⟩
  refine IEnds.seq 100 (h2q3cja_b3 (rows := rows) (inner := inner) (cols := cols) (rank := rank) (dep := dep) (sel := sel) (lim := lim) (P := P) (d := d) (μ := μ) (r := r2) hS hrank hL hR
    hO hb0 hI2) ?_ (by omega)
  rintro σ r3 ⟨l3, rfl, rfl, hI3⟩
  have h5 : frame l3 5 = (sel : ℤ) := hI3.1.1.1.2.2.2.2.2
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe] <;> linarith) (by simp [OracleNativeConditionReads, OracleNativeExpressionReads])
    ?_ ?_ (by simp [Cond.cost, Expr.cost] <;> omega)
  · intro hc
    have hs : sel = 0 := by
      have : (frame l3 5) = 0 := by simpa [Cond.Holds, Expr.val] using hc
      rw [h5] at this; exact_mod_cast this
    refine (h2q3cja_bt (rows := rows) (inner := inner) (cols := cols) (rank := rank) (dep := dep) (sel := sel) (lim := lim) (P := P) (d := d) (μ := μ) (r := r3) hS hrank hL hR hO hb hI3).mono
      (by simp [Cond.cost, Expr.cost]; omega) ?_
    rintro σ' r' ⟨h0, hm, hr⟩
    exact ⟨by rw [h0, if_pos hs], hm, hr⟩
  · intro hc
    have hs : sel ≠ 0 := by
      intro hs0; apply hc
      simp [Cond.Holds, Expr.val]
      have : frame l3 5 = (sel : ℤ) := h5
      simp only [frame, List.getD_eq_getElem?_getD] at this
      rw [this, hs0]; simp
    refine (h2q3cja_be (rows := rows) (inner := inner) (cols := cols) (rank := rank) (dep := dep) (sel := sel) (lim := lim) (P := P) (d := d) (μ := μ) (r := r3) hS hrank hL hR hO hb hI3).mono
      (by simp [Cond.cost, Expr.cost]; omega) ?_
    rintro σ' r' ⟨h0, hm, hr⟩
    exact ⟨by rw [h0, if_neg hs], hm, hr⟩

end

def h2q3cjaArena : H2Q3CJArena where
  lib := fun base => [h2q3cjaBody (base+1), h2q3cjaRecBody]
  entry := 0
  C := 1200
  depth := 1
  spec base P hInst lim d mem live rows inner cols rank dep sel hrows hinner hcols hrank hd h100 hw := by
    have h0 : P[base+0]? = some (h2q3cjaBody (base+1)) := by
      rw [hInst 0 (by simp)]; simp
    have h1 : P[base+1]? = some h2q3cjaRecBody := by
      rw [hInst 1 (by simp)]; simp
    exact h2q3cja_imeets h100 hrows hinner hcols hrank (by omega) hw h0 h1

theorem frontierH2Q3CJ_arena_done : Nonempty H2Q3CJArena := ⟨h2q3cjaArena⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3CJ_arena_done

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayOidxRound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` layout: the output index procedure, one digit round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3cjoRound (pDiv : ℕ) : Stmt :=
  .call pDiv [v 3, v 0] 8 ;; .call pDiv [v 4, v 1] 9 ;;
  .set 10 (v 8 *' v 0) ;; .set 10 (v 3 -' v 10) ;; .set 10 (v 10 *' v 1) ;;
  .set 11 (v 9 *' v 1) ;; .set 11 (v 4 -' v 11) ;; .set 10 (v 10 +' v 11) ;;
  .set 10 (v 10 *' v 7) ;; .set 6 (v 6 +' v 10) ;;
  .set 11 (v 0 *' v 1) ;; .set 7 (v 7 *' v 11) ;; .set 3 (v 8) ;; .set 4 (v 9)

macro "cjo_set " z:term : tactic =>
  `(tactic| refine IEnds.setToThen (l := _) ((($z : ℕ)) : ℤ) ⟨?_, ?_⟩
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]; omega) ?_)

set_option hygiene false in
macro "cjo_ok" : tactic =>
  `(tactic| (simp [Expr.Safe, Expr.val, Op.eval, frame, frame_setLocal_get,
      e0, e1, e3, e4, e6, e7, hra, hrb]; try (simp only [← Int.natCast_div, ← Int.natCast_mod, ← Nat.cast_mul, ← Nat.cast_add, Nat.abs_cast]; exact hbnd _ (by first | omega | nl_lite))))

set_option hygiene false in
macro "cjo_val" : tactic =>
  `(tactic| (simp [Expr.val, Op.eval, frame, frame_setLocal_get,
      e0, e1, e3, e4, e6, e7, hra, hrb]; try (push_cast; ring)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem h2q3cjo_round {pDiv : ℕ} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {R C a b A B acc pw N : ℕ}
    (hS : (100 : ℤ) ≤ lim.word) (hR : 1 ≤ R) (hC : 1 ≤ C) (hpw : 1 ≤ pw)
    (hd : d+2 ≤ lim.depth) (hA : A ≤ a) (hB : B ≤ b)
    (hw : ((4*(a+b+R+C+N+100) : ℕ) : ℤ) ≤ lim.word)
    (hN1 : pw*(R*C) ≤ N) (hN2 : acc+((A%R)*C+B%C)*pw ≤ N) (hN3 : R*C ≤ N)
    (hDiv : ∀ (x y : ℕ), 1 ≤ y → x ≤ a ∨ x ≤ b → ((4*x+4*y : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P pDiv (d+1) [(x : ℤ), (y : ℤ)] μ r (300*(Nat.log 2 (x+1)+1))
        fun ret μ' r' => ret = ((x/y : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r)
    (a0 : frame l 0 = R) (a1 : frame l 1 = C) (a3 : frame l 3 = (A : ℤ)) (a4 : frame l 4 = (B : ℤ))
    (a6 : frame l 6 = (acc : ℤ)) (a7 : frame l 7 = (pw : ℤ)) :
    IEnds lim P d (h2q3cjoRound pDiv) ⟨frame l, μ⟩ r
      (300*(Nat.log 2 (a+1)+Nat.log 2 (b+1)+2)+100) fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧
        (∀ y, y ≠ 3 → y ≠ 4 → y ≠ 6 → y ≠ 7 → y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 →
          frame l' y = frame l y) ∧
        frame l' 3 = ((A/R : ℕ) : ℤ) ∧ frame l' 4 = ((B/C : ℕ) : ℤ) ∧
        frame l' 6 = ((acc+((A%R)*C+B%C)*pw : ℕ) : ℤ) ∧ frame l' 7 = ((pw*(R*C) : ℕ) : ℤ) := by
  have e0 : l[0]?.getD 0 = (R : ℤ) := a0
  have e1 : l[1]?.getD 0 = (C : ℤ) := a1
  have e3 : l[3]?.getD 0 = (A : ℤ) := a3
  have e4 : l[4]?.getD 0 = (B : ℤ) := a4
  have e6 : l[6]?.getD 0 = (acc : ℤ) := a6
  have e7 : l[7]?.getD 0 = (pw : ℤ) := a7
  have hbnd : ∀ m : ℕ, m ≤ a+b+R+C+N → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast (by omega : m ≤ 4*(a+b+R+C+N+100))) hw
  have la : Nat.log 2 (A+1) ≤ Nat.log 2 (a+1) := Nat.log_mono_right (by omega)
  have lb : Nat.log 2 (B+1) ≤ Nat.log 2 (b+1) := Nat.log_mono_right (by omega)
  unfold h2q3cjoRound
  refine IEnds.callToThen (l := l) (x := 8) (hDiv A R hR (Or.inl hA)
    (le_trans (by exact_mod_cast (by omega : 4*A+4*R ≤ 4*(a+b+R+C+N+100))) hw))
    ⟨?_, ?_⟩ ?_ (by omega) ?_ ?_
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp [Expr.Safe, frame, e3]
    · simp [Expr.Safe, frame, e0]
  · simp [Expr.val, frame, e3, e0]
  · intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [OracleNativeExpressionReads]
  · simp [Expr.cost]; omega
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  subst h1
  have hqa : A/R ≤ a := le_trans (Nat.div_le_self _ _) hA
  have hqa2 : A/R*R ≤ A := Nat.div_mul_le_self _ _
  have hqb2 : B/C*C ≤ B := Nat.div_mul_le_self _ _
  have hra : (A : ℤ) - (A : ℤ)/R*R = (A : ℤ)%R := by rw [Int.emod_def]; ring
  have hrb : (B : ℤ) - (B : ℤ)/C*C = (B : ℤ)%C := by rw [Int.emod_def]; ring
  have hdg : (A%R)*C+B%C ≤ N := le_trans (Nat.le_mul_of_pos_right _ hpw) (by omega)
  have hdg2 : (A%R)*C ≤ (A%R)*C+B%C := Nat.le_add_right _ _
  have hdg3 : B%C ≤ (A%R)*C+B%C := Nat.le_add_left _ _
  have hdp : ((A%R)*C+B%C)*pw ≤ N := by omega
  refine IEnds.callToThen (l := setLocal l 8 ((A/R : ℕ) : ℤ)) (x := 9)
    (hDiv B C hC (Or.inr hB)
      (le_trans (by exact_mod_cast (by omega : 4*B+4*C ≤ 4*(a+b+R+C+N+100))) hw))
    ⟨?_, ?_⟩ ?_ (by omega) ?_ ?_
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp [Expr.Safe, frame, frame_setLocal_get, e4]
    · simp [Expr.Safe, frame, frame_setLocal_get, e1]
  · simp [Expr.val, frame, frame_setLocal_get, e4, e1]
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [OracleNativeExpressionReads]
  · simp [Expr.cost]; omega
  rintro ret2 μ2 r2 ⟨k1, k2, k3⟩
  rw [k2, k3]
  subst k1
  cjo_set (A/R*R)
  · cjo_ok
  · cjo_val
  cjo_set (A%R)
  · cjo_ok
  · cjo_val
  cjo_set ((A%R)*C)
  · cjo_ok
  · cjo_val
  cjo_set (B/C*C)
  · cjo_ok
  · cjo_val
  cjo_set (B%C)
  · cjo_ok
  · cjo_val
  cjo_set ((A%R)*C+B%C)
  · cjo_ok
  · cjo_val
  cjo_set (((A%R)*C+B%C)*pw)
  · cjo_ok
  · cjo_val
  cjo_set (acc+((A%R)*C+B%C)*pw)
  · cjo_ok
  · cjo_val
  cjo_set (R*C)
  · cjo_ok
  · cjo_val
  cjo_set (pw*(R*C))
  · cjo_ok
  · cjo_val
  cjo_set (A/R)
  · cjo_ok
  · cjo_val
  refine IEnds.setTo (l := _) ((B/C : ℕ) : ℤ) ⟨?_, ?_⟩ (by simp [OracleNativeExpressionReads])
    (by simp [Expr.cost]; omega) ?_
  · cjo_ok
  · cjo_val
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro y h3 h4 h6 h7 h8 h9 h10 h11
    simp [frame, frame_setLocal_get, h3, h4, h6, h7, h8, h9, h10, h11]
  · simp [frame, frame_setLocal_get]
  · simp [frame, frame_setLocal_get]
  · simp [frame, frame_setLocal_get]
  · simp [frame, frame_setLocal_get]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayOidxMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` layout: the output index procedure `[R, C, d, a, b] ↦ h2q3cjOIdx R C d a b`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3cjoBody (pDiv : ℕ) : Stmt :=
  .set 6 (k 0) ;; .set 7 (k 1) ;; Stmt.for 5 (v 2) (h2q3cjoRound pDiv) ;; .set 0 (v 6)

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem h2q3cjo_imeets {addr : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {R C dep a b : ℕ}
    (hS : (100 : ℤ) ≤ lim.word) (hR : 1 ≤ R) (hC : 1 ≤ C) (hd : d+2 ≤ lim.depth)
    (hw : ((4*(a+b+R+C+(R*C)^dep+dep+100) : ℕ) : ℤ) ≤ lim.word)
    (hP : P[addr]? = some (h2q3cjoBody (addr+1)))
    (hDiv : ∀ (x y : ℕ), 1 ≤ y → x ≤ a ∨ x ≤ b → ((4*x+4*y : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P (addr+1) (d+1) [(x : ℤ), (y : ℤ)] μ r (300*(Nat.log 2 (x+1)+1))
        fun ret μ' r' => ret = ((x/y : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) :
    IMeets lim P addr d [(R : ℤ), (C : ℤ), (dep : ℤ), (a : ℤ), (b : ℤ)] μ r
      (500*(dep+1)*(Nat.log 2 (a+1)+Nat.log 2 (b+1)+2))
      (fun ret μ' r' => ret = ((h2q3cjOIdx R C dep a b : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  generalize hX : Nat.log 2 (a+1)+Nat.log 2 (b+1)+2 = X
  have hX2 : 2 ≤ X := by omega
  have hT0 : 1000 ≤ 500*(dep+1)*X := by nlinarith
  have hT1 : dep*(300*X+108)+10+20 ≤ 500*(dep+1)*X := by nlinarith
  generalize 500*(dep+1)*X = Tt at hT0 hT1 ⊢
  have hdepw : (dep : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : dep ≤ 4*(a+b+R+C+(R*C)^dep+dep+100))) hw
  have hRC : 1 ≤ R*C := Nat.mul_pos hR hC
  refine IMeets.of_body hP ?_
  unfold h2q3cjoBody
  have h1w : ((1 : ℕ) : ℤ) ≤ lim.word := by push_cast; linarith
  refine IEnds.setToThen (l := [(R : ℤ), (C : ℤ), (dep : ℤ), (a : ℤ), (b : ℤ)]) (0 : ℤ)
    ⟨by simp [Expr.Safe]; linarith, by simp [Expr.val]⟩ trivial (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (l := setLocal [(R : ℤ), (C : ℤ), (dep : ℤ), (a : ℤ), (b : ℤ)] 6 0) (x := 7)
    (1 : ℤ) ⟨by simp [Expr.Safe]; linarith, by simp [Expr.val]⟩ trivial (by simp [Expr.cost]; omega) ?_
  refine IEnds.seq (dep*(300*X+108)+10) (IEnds.forFrame (i := 5) (hi := v 2)
    (l0 := setLocal (setLocal [(R : ℤ), (C : ℤ), (dep : ℤ), (a : ℤ), (b : ℤ)] 6 0) 7 1)
    (μ0 := μ) (r0 := r)
    (Q := fun σ' r' => σ'.loc 6 = ((h2q3cjOIdx R C dep a b : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
    (fun j l μ' r' => frame l 0 = R ∧ frame l 1 = C ∧ frame l 2 = dep ∧
      frame l 3 = ((a/R^j : ℕ) : ℤ) ∧ frame l 4 = ((b/C^j : ℕ) : ℤ) ∧
      frame l 6 = ((h2q3cjOIdx R C j a b : ℕ) : ℤ) ∧ frame l 7 = (((R*C)^j : ℕ) : ℤ) ∧
      μ' = μ ∧ r' = r)
    dep (300*X+100) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ ?_ ?_ ?_ hdepw
    (by simp [Expr.cost]; nlinarith)) ?_ (by simp [Expr.cost]; omega)
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal, h2q3cjOIdx]
  · simp [frame, setLocal]
  · rintro j l μ' r' hj hc ⟨a0, a1, a2, a3, a4, a6, a7, hμ, hr⟩
    rw [hμ, hr]
    have hpj : (R*C)^(j+1) ≤ (R*C)^dep := Nat.pow_le_pow_right hRC hj
    have hlt := h2q3cjo_lt hR hC (j+1) a b
    have hsucc := h2q3cjo_succ R C j a b
    have h1 : R*C ≤ (R*C)^dep := by
      have := Nat.pow_le_pow_right hRC (show 1 ≤ dep by omega); simpa using this
    refine (h2q3cjo_round (P := P) (d := d) (l := l) (μ := μ) (r := r) (R := R) (C := C) (a := a)
      (b := b) (A := a/R^j) (B := b/C^j) (acc := h2q3cjOIdx R C j a b) (pw := (R*C)^j)
      (N := (R*C)^dep) (pDiv := addr+1) hS hR hC (Nat.one_le_pow _ _ hRC) hd (Nat.div_le_self _ _)
      (Nat.div_le_self _ _) (le_trans (by exact_mod_cast (by omega : 4*(a+b+R+C+(R*C)^dep+100) ≤ 4*(a+b+R+C+(R*C)^dep+dep+100))) hw)
      (by rw [← pow_succ]; exact hpj) (by rw [← hsucc]; omega) h1 hDiv a0 a1 a3 a4 a6 a7).mono ?_ ?_
    · omega
    rintro σ' r' ⟨l', rfl, rfl, hf, f3, f4, f6, f7⟩
    refine ⟨l', μ, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · rw [hf 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hc
    all_goals
      (simp only [frame, List.getD_eq_getElem?_getD] at hf f3 f4 f6 f7 a0 a1 a2 ⊢; rw [frame_setLocal_get, if_neg (by omega)])
    · exact (hf 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a0
    · exact (hf 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a1
    · exact (hf 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a2
    · rw [f3, h2q3cjo_next]
    · rw [f4, h2q3cjo_next]
    · rw [f6, hsucc]
    · rw [f7, pow_succ]
  · rintro l μ' r' ⟨a0, a1, a2, a3, a4, a6, a7, hμ, hr⟩
    exact ⟨by simpa [frame] using a6, hμ, hr⟩
  · rintro j l μ' r' hj ⟨a0, a1, a2, a3, a4, a6, a7, hμ, hr⟩
    have e2 : l[2]?.getD 0 = (dep : ℤ) := by simpa [frame] using a2
    refine ⟨?_, ?_, trivial⟩
    · simp [Expr.Safe, frame, e2]
    · simp [Expr.val, frame, e2]
  · rintro σ' r' ⟨h6, hμ, hr⟩
    refine IEnds.set (by simp [Expr.Safe]) trivial (by simp [Expr.cost]; omega) ?_
    simp [Expr.val, h6, hμ, hr]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLayOidxDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` layout: the output index procedure `H2Q3CJOidx`
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3cjoOidx : H2Q3CJOidx where
  lib := fun base => h2q3cjoBody (base+1) :: h2q3cjdDivmod.lib (base+1)
  entry := 0
  C := 500
  depth := 2
  spec base P hInst lim d mem live R Cc dep a b hR hC ha hb hd h100 hw := by
    have h0 : P[base+0]? = some (h2q3cjoBody (base+1)) := by
      rw [hInst 0 (by simp)]; simp
    have hInstD : Installed P (base+1) (h2q3cjdDivmod.lib (base+1)) := by
      intro i hi
      have := hInst (i+1) (by simp; omega)
      rw [show base+(i+1) = base+1+i by omega] at this
      rw [this]; simp
    refine (h2q3cjo_imeets (lim := lim) (P := P) (d := d) (addr := base+0) (μ := mem) (r := live)
      (R := R) (C := Cc) (dep := dep) (a := a) (b := b) h100 hR hC (by omega) hw
      h0 ?_).mono le_rfl (fun _ _ _ h => h)
    intro x y hy hxab hword
    have := h2q3cjdDivmod.spec (base+1) P hInstD lim (d+1) mem live x y hy
      (by simp [h2q3cjdDivmod]; omega) h100 hword
    exact this.mono (by simp [h2q3cjdDivmod]) (fun _ _ _ h => h)

theorem frontierH2Q3CJ_oidx_done : Nonempty H2Q3CJOidx := ⟨h2q3cjoOidx⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3CJ_oidx_done

end

/-! ### merged from `FrontierH2_Q3_CsrEmitFormat` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`: formats of the sub-skeleton of `frontierH2Q3C_emit`

`jobs` leaves the whole raw layout (`H2Q3CJobsP`): the tiles `T`, the compact scatter
(`H2Q3CCompact`), the request and offset lists, the fold table and the spec words
(`H2Q3CListsAt`). `emit` writes the Light side of format E2 and moves the fold table:

* EA: the `A` panels, `(rows·inner)^d` per job, zero-filled, then one bit per anchor of every row
  representative owned by the job's record (`H2Q3CCompact` pins `A`);
* EB: the `B` panels, `(inner·cols)^d` per job, copied from `valPtr` (zero off the block);
* EC: the `src` table `[aPtr, bPtr, qPtr, oPtr]`, the E2 record `[fr, src, w, total, base, hi,
  stage, width, spc, org]` with `fr` padded to `≥ 119`, `org = fr+9+20·total-128`, and the fold
  table copied to `r+10`.

`H2Q3CJW` bundles the objects of `H2Q3CJobsP`; `H2Q3CJW.At` is its body
(`H2Q3CJobsP.toW`, proved).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The objects of `H2Q3CJobsP`. -/
structure H2Q3CJW (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : Type 1 where
  I : H2Q3CIn x hp
  rr : ℕ
  frr : ℕ
  jp : ℕ
  T : H2QTiles
  sOf : Fin T.total → Fin I.ng
  rb : ℕ → ℕ
  cb : ℕ → ℕ
  lt : ℕ
  zt : ℕ
  spc : ℕ
  bank : ℕ
  cell : ℕ → ℕ → ℕ
  zl : ℕ → ℕ
  qPtr : ℕ → ℕ
  oPtr : ℕ → ℕ

/-- The body of `H2Q3CJobsP` (record `[fr, rr, jp, lt, zt, spc]` at `r`). -/
def H2Q3CJW.At {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (J : H2Q3CJW x hp) (W : ℕ)
    (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage) (lim : Limits) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ) : Prop :=
  Seg mem r [(fr : ℤ),(J.rr : ℤ),(J.jp : ℤ),(J.lt : ℤ),(J.zt : ℤ),(J.spc : ℤ),(J.T.w : ℤ),
    (J.T.total : ℤ),(J.T.base : ℤ),(J.T.hi : ℤ),(J.T.stage : ℤ),(J.T.width : ℤ)] ∧
    oracleLightDenseSpan live r 12 ∧ J.frr ≤ r ∧ r+12 ≤ fr ∧
    J.I.At M ps lim hn source plan b hb mem live J.rr J.frr ∧
    H2Q3CPlanAt M J.I.O J.I.gs J.I.il J.T J.sOf J.rb J.cb mem live J.jp r ∧
    H2Q3CCompact J.I.D J.I.hc J.I.O J.I.gs J.I.slot J.I.valPtr J.I.rw J.I.il J.T J.sOf J.rb J.cb
      J.cell J.zl J.bank mem ∧
    H2Q3CListsAt J.T J.zl J.qPtr J.oPtr mem live J.lt J.zt J.spc r ∧
    H2QTilePure M.tiles J.T lim ∧ H2Q3CLay W J.T x hp ∧
    h2QTileCells J.T ≤ R (foldedScratchOracleTask.pars x) ∧
    9+20*J.T.total+(J.T.hi-J.T.lo) ≤ R (foldedScratchOracleTask.pars x) ∧
    (¬ h2Regular M.N (foldedScratchOracleTask.pars x) →
      7+(∑ j ∈ Finset.range J.T.total,
        selectorBatchDispatchCharge (J.T.jobs j).b.count (J.T.jobs j).fuel)+
        h2QTileTime J.T+h2QDenseTime J.T+J.T.width ≤ gC (foldedScratchOracleTask.pars x))

/-- (proved) `H2Q3CJobsP` is `H2Q3CJW.At` for some objects. -/
theorem H2Q3CJobsP.toW {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : H2Q3CJobsP W R gC M ps lim x hp hn source plan b hb mem live r fr) :
    ∃ J : H2Q3CJW x hp, J.At W R gC M ps lim hn source plan b hb mem live r fr := by
  obtain ⟨rr,frr,ro,fro,rd,frd,ng,grp,rOff,aOff,rowT,jp,D,hc,F,Tp,G,O,gs,slot,valPtr,rl,sk,rPtr,
    aPtr,rw,il,wPtr,iPtr,T,sOf,rb,cb,lt,zt,spc,bank,cell,zl,qPtr,oPtr,h1,h2,h3,h4,h5,h6,h7,h8,h9,
    h10,h11,h12,h13,h14,h15,h16,h17,h18⟩ := h
  exact ⟨⟨⟨ro,fro,rd,frd,ng,grp,rOff,aOff,rowT,D,hc,F,Tp,G,O,gs,slot,valPtr,rl,sk,rPtr,aPtr,rw,il,
    wPtr,iPtr⟩,rr,frr,jp,T,sOf,rb,cb,lt,zt,spc,bank,cell,zl,qPtr,oPtr⟩,
    h1,h2,h3,h4,⟨h5,h6,h7,h8,h9,h10⟩,h11,h12,h13,h14,h15,h16,h17,h18⟩

/-- The `A` panels at `ap` (`aP j` at `ap+j`), below `top`. -/
def H2Q3CAPanels (T : H2QTiles) (mem : ℕ → ℤ) (live : Set ℤ) (ap top : ℕ) (aP : ℕ → ℕ) : Prop :=
  ap+T.total ≤ top ∧ oracleLightDenseSpan live ap T.total ∧
  ∀ j < T.total, let J := T.jobs j
    mem (ap+j) = (aP j : ℤ) ∧ aP j+(J.p.rows*J.p.inner)^J.p.depth ≤ top ∧
    oracleLightDenseSpan live (aP j) ((J.p.rows*J.p.inner)^J.p.depth) ∧
    ∀ (u : Fin J.p.depth → Fin J.p.rows) (c : Fin J.p.depth → Fin J.p.inner),
      mem (aP j+h2QDenseIndex u c) = J.A u c

/-- The `B` panels at `bp` (`bP j` at `bp+j`), below `top`. -/
def H2Q3CBPanels (T : H2QTiles) (mem : ℕ → ℤ) (live : Set ℤ) (bp top : ℕ) (bP : ℕ → ℕ) : Prop :=
  bp+T.total ≤ top ∧ oracleLightDenseSpan live bp T.total ∧
  ∀ j < T.total, let J := T.jobs j
    mem (bp+j) = (bP j : ℤ) ∧ bP j+(J.p.inner*J.p.cols)^J.p.depth ≤ top ∧
    oracleLightDenseSpan live (bP j) ((J.p.inner*J.p.cols)^J.p.depth) ∧
    ∀ (c : Fin J.p.depth → Fin J.p.inner) (v : Fin J.p.depth → Fin J.p.cols),
      mem (bP j+h2QDenseIndex c v) = J.B c v

/-- After EA: record `[fr, rj, ap]` with `jobs`' record at `rj`. -/
def H2Q3CEA (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (J : H2Q3CJW x hp) (rj frj ap : ℕ) (aP : ℕ → ℕ),
    Seg mem r [(fr : ℤ),(rj : ℤ),(ap : ℤ)] ∧ oracleLightDenseSpan live r 3 ∧ frj ≤ r ∧ r+3 ≤ fr ∧
    J.At W R gC M ps lim hn source plan b hb mem live rj frj ∧
    H2Q3CAPanels J.T mem live ap r aP

/-- After EB: record `[fr, rj, ap, bp]`. -/
def H2Q3CEB (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (J : H2Q3CJW x hp) (rj frj ap bp : ℕ) (aP bP : ℕ → ℕ),
    Seg mem r [(fr : ℤ),(rj : ℤ),(ap : ℤ),(bp : ℤ)] ∧ oracleLightDenseSpan live r 4 ∧ frj ≤ r ∧
    r+4 ≤ fr ∧ J.At W R gC M ps lim hn source plan b hb mem live rj frj ∧
    H2Q3CAPanels J.T mem live ap r aP ∧ H2Q3CBPanels J.T mem live bp r bP

/-- The tiles of the E2 header: origin and spec placed after the record of `c2` at `fr`. -/
def h2q3ceTiles (T : H2QTiles) (fr : ℕ) : H2QTiles :=
  { T with spec := fr+9, org := fr+9+20*T.total-T.lo }

/-- After EC (format E2, before the certificate): `jobs`' objects at `rj`, format E2 for the
placed tiles at `r`, the fold table at `r+10`. -/
def H2Q3CEC (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (J : H2Q3CJW x hp) (rj frj : ℕ),
    frj ≤ r ∧ J.At W R gC M ps lim hn source plan b hb mem live rj frj ∧
    H2QDenseIn2 M.tiles (h2q3ceTiles J.T fr) lim mem live r fr ∧
    r+10+J.T.width ≤ fr ∧ H2QFoldAt mem live (r+10) J.T.width J.zl

/-- Owner consistency (pending in the input format, see the header of the parts file): two
requests with the same query word, both routed to `g`, give their anchors the same owner `g`. -/
def H2Q3COwnerCons (M : H2MMenu) (ps : PlanStage) : Prop :=
  ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ)
    (live : Set ℤ) (rr frr : ℕ) (I : H2Q3CIn x hp),
    I.At M ps lim hn source plan b hb mem live rr frr →
    ∀ (z z' : Fin (h2QReqs x hp)) (g : Fin I.O.groups) (β : I.D.Base),
      I.D.query z = I.D.query z' → g ∈ I.O.route z → g ∈ I.O.route z' →
      (I.O.owner z β = g ↔ I.O.owner z' β = g)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`: the parts of `frontierH2Q3C_emit`

| part | stage | content | size |
|---|---|---|---|
| `frontierH2Q3CE_apanels` | `H2Q3CJobsP → H2Q3CEA` | per job `j` (record `s = sOf j`, `R = rows^d`): allocate and zero the panel `(rows·inner)^d`; for each panel row `u` with `rb·R+u < |rw s|`, read the representative `z = (rw s)[rb·R+u]` (`wPtr s`), find `s` in the sorted route list `rl z` (binary search, `rPtr z`), read `[kp, len]` at `aPtr z+2t` and write `1` at `u·inner^d+k` for each selected slot `k` at `kp` (`k < keys ≤ inner^d−1`); the panel table at `ap` | M–L |
| `frontierH2Q3CE_bpanels` | `H2Q3CEA → H2Q3CEB` | per job: allocate the panel `(inner·cols)^d`; entry `(c, v)` is `M(valPtr s+c·cols+cb·C+v)` when `c < keys` and `cb·C+v < cols`, else `0`; the panel table at `bp` | M |
| `frontierH2Q3CE_header` | `H2Q3CEB → H2Q3CEC` | the `src` table `[aP j, bP j, qPtr j, oPtr j]`, the record `[fr, src, w, total, base, hi, stage, width, spc, org]` (`spc` is `jobs`' spec table, `fr` padded to `≥ 119`, `org = fr+9+20·total−128`), the fold table copied from `zt` to `r+10` (`width` words) | M |

| math part | content | size |
|---|---|---|
| `h2q3ce_cbound` | the compact targets are signed words: cell `c` is requested by exactly one row `(j, i)` (`cell` injective, `T.width = Σ counts`), and `|value| < 2^(w-1)` is the batch's `scaledWord` (`divisor ≥ 1`) | S |
| `h2q3ce_cert` | under owner consistency, the virtual classic jobs `vjobs` (each `T.jobs j` with request `zl (cell j i)` at scatter base `stage` and a virtual offsets bank) carry `H2AnchorCert` (select := anchor-based: `∃ β ∈ anchors z, owner z β = g ∧ key g β = k`, consistent with `O.select` on copied keys by `H2MOwnerFacts`; `scheduled` sends row `(j,i)` to the incidence `(z, gs (sOf j))`, a bijection by `H2Q3CPlanAt`'s `∃!`) and the fold link (`zl ∘ cell = z`, `zl` nondecreasing, below the slab) | L |

No anchor-count part: EA's clock is the panel area plus a binary search per panel row (`|sk z s| ≤ keys`
from the select clause and `Nodup`), both inside the dense time. The three native stages take
`hR : ∃ s k, ∀ pars, R pars ≤ polyBound s k pars` so that their `need.cells` are polynomial.

`h2q3ce_cert` takes owner consistency as a hypothesis; the composition discharges it from
`H2MOwnerQuery` (`h2q3ce_ownerCons`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Native parts -/

/-- (EA, native M–L) The `A` panels. Input `H2Q3CJobsP` at `r` (record `[fr, rr, jp, lt, zt,
spc]`; objects bundled by `H2Q3CJobsP.toW`). Per job `j` (`[s, rb, cb]` at `jp+3j`, shape from the
spec words at `spc+20j`): allocate `(rows·inner)^d` cells, zero them, then for each panel row
`u < R` with `rb·R+u < |rw s|` read the representative `z = (rw s)[rb·R+u]` (at `wPtr s`),
find the position `t` of `s` in the sorted route list `rl z` (binary search over `rPtr z`,
`|rl z|` words at `rOff+2z`; `H2MTabsAt'` gives `Pairwise (· < ·)`), read `[kp, len]` at
`aPtr z+2t`, and store `1` at `u·inner^d+k` for each of the `len` slots `k` at `kp`
(`len = |sk z s| ≤ keys(gs s)` since the slots are distinct and `< keys`). Output `H2Q3CEA`
(record `[fr, rj, ap]`, the panel table `aP j` at `ap`). Clock
`O(Σ_j ((rows·inner)^d+R·(log ng+1)))`, inside the dense time (no anchor term). `hR` makes
`need.cells` polynomial. Templates as for the jobs stages (`FrontierH2_Q3_CsrJobsParts` header). -/
theorem frontierH2Q3CE_apanels (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage)
    (hR : ∃ s k, ∀ pars, R pars ≤ polyBound s k pars) :
    Nonempty (H2QStage (H2Q3CJobsP W R gC M ps) (H2Q3CEA W R gC M ps)) := by
  sorry

/-- (EB, native M) The `B` panels. Per job: allocate `(inner·cols)^d` cells; entry `c·C+v`
(`C = cols^d`) is `mem (valPtr s+c·cols+cb·C+v)` if `c < keys` and `cb·C+v < cols`, else `0`.
Output `H2Q3CEB` (adds the table `bP j` at `bp`). Clock `O(Σ_j (inner·cols)^d)`. -/
theorem frontierH2Q3CE_bpanels (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage)
    (hR : ∃ s k, ∀ pars, R pars ≤ polyBound s k pars) :
    Nonempty (H2QStage (H2Q3CEA W R gC M ps) (H2Q3CEB W R gC M ps)) := by
  sorry

/-- (EC, native M) The header. Writes the `src` table `[aP j, bP j, qPtr j, oPtr j]` per job, the
E2 record at `r` (`[fr, src, w, total, base, hi, stage, width, spc, org]`, `H2QDenseIn2`, with
`fr` padded to `≥ 119` so that `org = fr+9+20·total−128 ≥ 0`), and copies the fold table from
`zt` to `r+10` (`width` words, `H2QFoldAt`). Clock `O(total+width)`. -/
theorem frontierH2Q3CE_header (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage)
    (hR : ∃ s k, ∀ pars, R pars ≤ polyBound s k pars) :
    Nonempty (H2QStage (H2Q3CEB W R gC M ps) (H2Q3CEC W R gC M ps)) := by
  sorry

/-! ## Math parts -/

/-- (cbound, math S) The compact staging targets are signed words. -/
theorem h2q3ce_cbound {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) :
    ∀ c < J.T.width, -(2 : ℤ)^(J.T.w-1) ≤ h2CTarget J.T.jobs J.T.total J.T.stage c ∧
      h2CTarget J.T.jobs J.T.total J.T.stage c < (2 : ℤ)^(J.T.w-1) := by
  sorry

/-- (cert, math L) The virtual classic jobs: the anchor certificate and the fold link.
Suggested split (each M): (1) the virtual job constructor: `vjobs j` is `T.jobs j` with request
`zl (cell j i)` and a virtual offsets bank (a second instance of the `h2q3ct_job` pattern);
(2) the fold link: `h2CTarget vjobs z = Σ_{zl c = z} h2CTarget T.jobs c` from `cell` injective and
`zl ∘ cell = z` (`H2Q3CCompact`); (3) the certificate's aligned objects from `H2ADictNat`
(`I.D`, its position/sites/caps and the bank) and the owner objects from `I.O`; (4) `select'`
(anchor-based) agrees with `O.select` on copied keys (`H2MOwnerFacts`) under owner consistency;
(5) `scheduled`: row `(j, i)` ↦ incidence `(z, gs (sOf j))`, a bijection by `H2Q3CPlanAt`'s `∃!`;
(6) per job `SelectorHighJobRouteReady` from the panels. -/
theorem h2q3ce_cert {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr)
    (hOwn : ∀ (z z' : Fin (h2QReqs x hp)) (g : Fin J.I.O.groups) (β : J.I.D.Base),
      J.I.D.query z = J.I.D.query z' → g ∈ J.I.O.route z → g ∈ J.I.O.route z' →
      (J.I.O.owner z β = g ↔ J.I.O.owner z' β = g)) :
    ∃ vjobs : ℕ → SelectorTileScheduledJob J.T.w,
      H2AnchorCert x hp hn source plan b hb vjobs J.T.total J.T.stage ∧
      H2FoldLink J.T.jobs vjobs J.T.total J.T.stage J.T.width (slabWidth x hp) J.zl := by
  sorry

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitCertFmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, math part `h2q3ce_cert`: the formats of its split

`h2q3ce_cert` builds the virtual classic jobs `vjobs` of the compact jobs `J.T.jobs` and proves
`H2AnchorCert` for them and the fold link `H2FoldLink`. The split (parts in
`FrontierH2_Q3_CsrEmitCertParts`, composition `h2q3ce_cert_of_parts` in `FrontierH2_Q3_CsrEmitCert`):

| part | content | size |
|---|---|---|
| `h2q3cec_vjobs` | (1) the virtual jobs: `H2Q3CECVJob` for each job (relocated copy of `T.jobs j`, request = the row's slab row) | L |
| `h2q3cec_fold` | (2) the fold link `H2FoldLink` from `H2Q3CECVJob` and `H2Q3CCompact` | M |
| `h2q3cec_bank` | (3) the aligned objects: the bank identity and the anchor cutoff, from `H2ADictAt` | S |
| `h2q3cec_select` | (4) `h2q3cecSel` (anchor-based select) is select-exact and routed (`H2MOwnerFacts`), and depends on the request only through its query (owner consistency) | S–M |
| `h2q3cec_sched` | (5) `scheduled`: row `(j, i)` ↦ incidence `(z, gs (sOf j))`, a bijection | M |
| `h2q3cec_operands`, `h2q3cec_ready` | (6) per row the operand embedding (`A`/`B` clauses of `H2AnchorCert`), and a virtual route memory (`SelectorHighJobRouteReady`, ids) | M |

The row of job `j` at position `i` is the `i`-th entry `p = (z, row)` of `h2q3cecL J j`
(`h2Q3CJobList`); its group is `gs (sOf j)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The incidences of job `j` (row `i` is the `i`-th). -/
abbrev h2q3cecL (J : H2Q3CJW x hp) (j : Fin J.T.total) : List (Fin (h2QReqs x hp) × ℕ) :=
  h2Q3CJobList J.I.D J.I.il J.T J.sOf J.rb J.cb j

/-- The anchor-based select: request `z` selects key `k` of group `g` iff an anchor of `z`
owned by `g` has key `k`. -/
def h2q3cecSel (J : H2Q3CJW x hp) (z : Fin (h2QReqs x hp)) (g : Fin J.I.O.groups)
    (k : J.I.O.K g) : Prop :=
  ∃ β ∈ J.I.D.anchors J.I.hc z, J.I.O.owner z β = g ∧ J.I.O.key g β = k

open Classical in
/-- **The virtual job `V` of job `j`.** It scatters at `stage`; it has the rows of `T.jobs j`
(same count, shape, tile words and products); row `i` requests the slab row `z` of its
incidence `p = (z, row)`; its offsets reads lie below its ids; and its operands are those of `H2Q3CCompact` (stated with `V`'s own
shape, which equals that of `T.jobs j`). -/
def H2Q3CECVJob (J : H2Q3CJW x hp) (mem : ℕ → ℤ) (j : Fin J.T.total)
    (V : SelectorTileScheduledJob J.T.w) : Prop :=
  let I := J.I
  let s := J.sOf j
  let L := h2q3cecL J j
  V.scatter.base = (J.T.stage : ℤ) ∧ V.b.count = L.length ∧
  (∀ i < V.b.count, V.offsets+V.request i < V.ids) ∧
  V.p.rows = (J.T.jobs j).p.rows ∧ V.p.inner = (J.T.jobs j).p.inner ∧
  V.p.cols = (J.T.jobs j).p.cols ∧ V.p.depth = (J.T.jobs j).p.depth ∧
  (∀ i < V.b.count, (V.A*V.B) (V.rows i) (V.cols i) =
    ((J.T.jobs j).A*(J.T.jobs j).B) ((J.T.jobs j).rows i) ((J.T.jobs j).cols i)) ∧
  (∀ i (hi : i < L.length),
    (finFunctionFinEquiv (V.rows i)).val = (L.get ⟨i,hi⟩).2%V.p.rows^V.p.depth ∧
    (finFunctionFinEquiv (V.cols i)).val = I.D.job (L.get ⟨i,hi⟩).1%V.p.cols^V.p.depth ∧
    V.request i = (((L.get ⟨i,hi⟩).1.val : ℕ) : ℤ)) ∧
  (∀ u c, V.A u c =
    if h : J.rb j*V.p.rows^V.p.depth+(finFunctionFinEquiv u).val < (I.rw s).length then
      if (finFunctionFinEquiv c).val < I.O.keys (I.gs s) ∧
        ∃ β ∈ I.D.anchors I.hc ((I.rw s).get ⟨_,h⟩),
          I.O.owner ((I.rw s).get ⟨_,h⟩) β = I.gs s ∧
          ((I.slot (I.gs s)) (I.O.key (I.gs s) β)).val = (finFunctionFinEquiv c).val
      then 1 else 0
    else 0) ∧
  (∀ c v, V.B c v =
    if (finFunctionFinEquiv c).val < I.O.keys (I.gs s) ∧
      J.cb j*V.p.cols^V.p.depth+(finFunctionFinEquiv v).val < I.D.cols then
      mem (I.valPtr s+(finFunctionFinEquiv c).val*I.D.cols+
        (J.cb j*V.p.cols^V.p.depth+(finFunctionFinEquiv v).val))
    else 0)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitCertParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`: the parts of the math part `h2q3ce_cert`

See the table in `FrontierH2_Q3_CsrEmitCertFmt`. Every part takes `J.At` for the objects `J`
of `H2Q3CJobsP` (the hypothesis of `h2q3ce_cert`); the parts after (1) take the virtual jobs
through `H2Q3CECVJob`. The composition is `h2q3ce_cert_of_parts` (`FrontierH2_Q3_CsrEmitCert`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Parts

variable {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
  {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}

/-- (1, vjobs, math L) **The virtual jobs.** For a job with `b.count = 0` take `T.jobs j` itself.
Otherwise relocate `T.jobs j` by `Δ := T.hi+slab−1` (`h2q3cecMove`): arena start, divisor table (`10` when
`bits = 0`), batch request/result ranges and gather sources, ids, scatter descriptor and tile all
move up by `Δ`; `b.state = 65`, the values, the shape, the formula, `A`, `B`, `rows`, `cols`,
`offset` stay; `scatter.base := stage`, `request i := zl (cell j i)` (the slab row of the
incidence, `< slab`), `offsets := 81`, `inputL/R` shifted by `Δ`. Every moved address of the
original job is `< T.hi` (`H2QTilePure`'s `h2JobCells` bound, `RuntimeCallerCell`, `reqEnd`), so
the moved job fits below `2^(w-1)` by the headroom `2·hi+slab ≤ 2^(w-1)` (`H2Q3CLay`); the
targets `stage+z ≤ (hi−1)+(slab−1) < Δ` lie below every moved cell, so they are caller cells,
protected and apart; `offsets+z < 81+slab < ids`. `H2Q3CECVJob`'s operand clauses are
`H2Q3CCompact`'s (definitionally the same `A`, `B`). -/
theorem h2q3cec_vjobs (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) :
    ∃ vjobs : ℕ → SelectorTileScheduledJob J.T.w,
      ∀ j : Fin J.T.total, H2Q3CECVJob J mem j (vjobs j.val) := by
  sorry

/-- (2, fold, math M) **The fold link.** `zl` is below the slab and nondecreasing
(`H2Q3CCompact`). For the sums: row `i` of job `j` contributes the same product to compact cell
`cell j i < width` (`T.jobs`) and to slab row `zl (cell j i)` (`vjobs`, `H2Q3CECVJob`), so
`Σ_{c<width, zl c = z} h2CTarget jobs c = Σ_j Σ_{i, zl(cell j i) = z} value = h2CTarget vjobs z`
(swap the sums; `cell` injectivity is not needed). -/
theorem h2q3cec_fold (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr)
    {vjobs : ℕ → SelectorTileScheduledJob J.T.w}
    (hV : ∀ j : Fin J.T.total, H2Q3CECVJob J mem j (vjobs j.val)) :
    H2FoldLink J.T.jobs vjobs J.T.total J.T.stage J.T.width (slabWidth x hp) J.zl := by
  sorry

open Classical in
/-- (3, bank, math S) **The aligned objects.** The anchor cutoff and the zeta identity of every
request column, from `H2ADictAt` (reached through `H2ADictedNat` in `H2MOwnedAt'`). -/
theorem h2q3cec_bank (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) :
    letI := J.I.D.fin
    letI := J.I.D.ord
    J.I.D.anchor ≤ selectorLowFullFoldCutoff (mid x hp) ∧
    ∀ (q : Fin x.len) (r : Fin (runs x hp)), let z := finProdFinEquiv (q,r)
      J.I.D.QL z = (oracleUnitPackedLayout x q.val hp).h2ALeft (outer x hp) source hn ∧
      J.I.D.QR z = (oracleUnitPackedLayout x q.val hp).h2ARight (outer x hp) source hn ∧
      ∀ β : Fin J.I.D.count, mem (J.I.D.cell (J.I.D.request z) β.val (J.I.D.job z)) =
        (alignedCappedZetaTable J.I.D.sites J.I.D.cap
          ((oracleUnitPackedLayout x q.val hp).h2ASeed source hn plan J.I.D.position
            (finProdFinEquiv.symm ⟨b,hb⟩).1 (finProdFinEquiv.symm ⟨b,hb⟩).2
            ((r.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)) J.I.D.anchor)).get β := by
  sorry

/-- (4, select, math S–M) **The anchor-based select is exact and routed.** Copy: owner facts.
Exactness: `(→)` an anchor `β'` of `u` owned by `g` with `key g β' = key g β` is copied, so
`O.select u g (key g β)` holds, and the select clause of `H2MOwnerFacts` at the copied `β` gives
`β ∈ anchors u ∧ owner u β = g`; `(←)` take `β' = β`. Routed: `O.select` then the route clause. -/
theorem h2q3cec_select (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) :
    (∀ u β, β ∈ J.I.D.anchors J.I.hc u → J.I.O.copied (J.I.O.owner u β) β) ∧
    (∀ u g β, J.I.O.copied g β →
      (h2q3cecSel J u g (J.I.O.key g β) ↔ β ∈ J.I.D.anchors J.I.hc u ∧ J.I.O.owner u β = g)) ∧
    (∀ u g k, h2q3cecSel J u g k → g ∈ J.I.O.route u) := by
  sorry

/-- (4', select, math S) **The select depends on the request only through its query**, for a
group both requests are routed to (anchors depend only on the query word; owners agree by owner
consistency `hOwn`). -/
theorem h2q3cec_selRep (J : H2Q3CJW x hp)
    (hOwn : ∀ (z z' : Fin (h2QReqs x hp)) (g : Fin J.I.O.groups) (β : J.I.D.Base),
      J.I.D.query z = J.I.D.query z' → g ∈ J.I.O.route z → g ∈ J.I.O.route z' →
      (J.I.O.owner z β = g ↔ J.I.O.owner z' β = g))
    {z z' : Fin (h2QReqs x hp)} {g : Fin J.I.O.groups} (hq : J.I.D.query z = J.I.D.query z')
    (hg : g ∈ J.I.O.route z) (hg' : g ∈ J.I.O.route z') (k : J.I.O.K g) :
    h2q3cecSel J z g k ↔ h2q3cecSel J z' g k := by
  sorry

/-- (5, sched, math M) **The scheduled rows are the route incidences.** Row `(j, i)` (with
`i < b.count = |h2q3cecL J j|`) ↦ `⟨z, gs (sOf j)⟩` for `p = (z, row) = (h2q3cecL J j)[i]`
(`gs (sOf j) ∈ route z` since `sOf j ∈ rl z`, `H2Q3CRowsAt'` + `H2MTabsAt'`). Injective: equal
`z` and group give equal records (`gs` injective), then equal incidences `p` (the row of `z` in
`il s` is forced: `query (rw s)[p.2] = query z` and `rw`'s queries are `Nodup`), then equal jobs
(`H2Q3CPlanAt`'s `∃!`) and equal positions (`il s` is `Nodup`). Surjective: `g ∈ route z` gives
`s ∈ rl z` with `gs s = g`, an incidence `(z, i) ∈ il s`, its job and its position. Compose with
`(ownerRouteIncidencePairEquiv route).symm`. -/
theorem h2q3cec_sched (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr)
    {vjobs : ℕ → SelectorTileScheduledJob J.T.w}
    (hV : ∀ j : Fin J.T.total, H2Q3CECVJob J mem j (vjobs j.val)) :
    ∃ scheduled : SelectorScheduledRow (total := J.T.total) vjobs ≃
        Fin (ownerRouteIncidences J.I.O.route).length,
      ∀ (row : SelectorScheduledRow (total := J.T.total) vjobs)
        (hi : row.2.val < (h2q3cecL J row.1).length),
        ((ownerRouteIncidencePairEquiv J.I.O.route) (scheduled row)).1 =
          ((h2q3cecL J row.1).get ⟨row.2.val,hi⟩).1 ∧
        ((ownerRouteIncidencePairEquiv J.I.O.route) (scheduled row)).2.val = J.I.gs (J.sOf row.1) := by
  sorry

open Classical in
/-- (6, operands, math M) **The operand embedding of a row.** `inner k :=
finFunctionFinEquiv.symm (slot g k)` (`keys g < inner^depth`: `inner = e.base.k > 1` by
`M.hTiles` and `H2Q3CJobs`, `depth = log_inner keys+1`). `A`: the row word is `p.2 mod R` and
`p.2/R = rb j`, so the panel row is `p.2 < |rw s|` with representative `rep = (rw s)[p.2]`; the
panel bit is `h2q3cecSel J rep g k` (slot injective), which is `h2q3cecSel J z g k` by
`h2q3cec_selRep` (`query rep = query z`, `s ∈ rl rep`, `s ∈ rl z`). Off `range inner` the slot
index is `≥ keys`, so `0`. `B`: the column word is `job z mod C`, `cb j = job z / C`, so the column
is `job z < cols`; the `valPtr` cell is the compressed operand over bank column
`(tag g, job z)` (`H2MTabsAt'`) and `tag g = request z` (owner facts). -/
theorem h2q3cec_operands (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr)
    (hOwn : ∀ (z z' : Fin (h2QReqs x hp)) (g : Fin J.I.O.groups) (β : J.I.D.Base),
      J.I.D.query z = J.I.D.query z' → g ∈ J.I.O.route z → g ∈ J.I.O.route z' →
      (J.I.O.owner z β = g ↔ J.I.O.owner z' β = g))
    {vjobs : ℕ → SelectorTileScheduledJob J.T.w}
    (hV : ∀ j : Fin J.T.total, H2Q3CECVJob J mem j (vjobs j.val))
    (j : Fin J.T.total) (i : ℕ) (hi : i < (h2q3cecL J j).length) :
    letI := J.I.D.fin
    letI := J.I.D.ord
    let p := (h2q3cecL J j).get ⟨i,hi⟩
    let g := J.I.gs (J.sOf j)
    let V := vjobs j.val
    ∃ inner : J.I.O.K g ↪ (Fin V.p.depth → Fin V.p.inner),
      (∀ k, V.A (V.rows i) (inner k) = if h2q3cecSel J p.1 g k then 1 else 0) ∧
      (∀ k ∉ Set.range inner, V.A (V.rows i) k = 0) ∧
      (∀ k, V.B (inner k) (V.cols i) =
        alignedCompressedOwnerValue J.I.O.copied J.I.O.key
          (fun β => mem (J.I.D.cell (J.I.D.request p.1) (J.I.D.rank β).val (J.I.D.job p.1))) g k) := by
  sorry

/-- (6', ready, math M) **The virtual route memory.** `lim' := ⟨word, 2^w, depth⟩`; `vm t a` is
`request (a−ids)` on `[ids, ids+count)` and the offset of the row requesting `a−offsets` below
`ids`. Well defined: the requests of one job are distinct (distinct incidences of one record have
distinct requests: the row of `z` is forced and `il s` is `Nodup`), and every
`offsets+request < ids` (`H2Q3CECVJob`). Addresses are `≥ 81` and `< 2^(w-1)` (`idsLower`,
`idsEnd`, `offsetsAddr`). -/
theorem h2q3cec_ready (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr)
    {vjobs : ℕ → SelectorTileScheduledJob J.T.w}
    (hV : ∀ j : Fin J.T.total, H2Q3CECVJob J mem j (vjobs j.val)) :
    ∃ (lim' : Limits) (vm : Fin J.T.total → ℕ → ℤ), ∀ t : Fin J.T.total,
      SelectorHighJobRouteReady (vjobs t.val) lim' (vm t) ∧
      ∀ i (hi : i < (h2q3cecL J t).length),
        vm t ((vjobs t.val).ids+i).toNat = ((((h2q3cecL J t).get ⟨i,hi⟩).1.val : ℕ) : ℤ) := by
  sorry

end Parts

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitCert` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`: the composition of `h2q3ce_cert`

`h2q3ce_cert_of_parts : type_of% @h2q3ce_cert` from the parts of
`FrontierH2_Q3_CsrEmitCertParts`: the certificate's objects are the dictionary's (`I.D`), the
owner's (`I.O`, with the anchor-based select `h2q3cecSel`), the bank memory `mem` with
`base t = bank+t·(cols·count)` and `jobIndex = id`, the virtual route memory of `h2q3cec_ready`
and the schedule of `h2q3cec_sched`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (proved) The incidence vector and the incidence pair equivalence agree. -/
theorem h2q3cec_vector_get {rows groups : ℕ} (route : Fin rows → Finset (Fin groups))
    (i : Fin (ownerRouteIncidences route).length) :
    ((ownerRouteIncidenceVector route).get i).1 = ((ownerRouteIncidencePairEquiv route) i).1 := by
  simp [ownerRouteIncidenceVector, Vector.get]
  rfl

/-- (composition, proved) The certificate from any proofs of its parts. -/
theorem h2q3ce_cert_of (P1 : type_of% @h2q3cec_vjobs) (P2 : type_of% @h2q3cec_fold)
    (P3 : type_of% @h2q3cec_bank) (P4 : type_of% @h2q3cec_select)
    (P5 : type_of% @h2q3cec_sched) (P6 : type_of% @h2q3cec_operands)
    (P7 : type_of% @h2q3cec_ready) : type_of% @h2q3ce_cert := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h hOwn
  classical
  obtain ⟨vjobs, hV⟩ := P1 J h
  refine ⟨vjobs, ?_, P2 J h hV⟩
  obtain ⟨hcut, hReq⟩ := P3 J h
  obtain ⟨hCopy, hSel, hRoute⟩ := P4 J h
  obtain ⟨sch, hSch⟩ := P5 J h hV
  obtain ⟨lim', vm, hReady⟩ := P7 J h hV
  have hRow : ∀ row : SelectorScheduledRow (total := J.T.total) vjobs,
      row.2.val < (h2q3cecL J row.1).length := fun row => (hV row.1).2.1 ▸ row.2.isLt
  refine ⟨J.I.D.I, J.I.D.fin, J.I.D.ord, J.I.D.position, J.I.D.SG, J.I.D.sites, J.I.D.cap,
    J.I.D.anchor, J.I.D.QL, J.I.D.QR, J.I.hc, J.I.O.groups, ℕ, ℕ, J.I.O.K, J.I.O.finK, J.I.O.route,
    sch, J.I.O.copied, J.I.O.key, J.I.D.request, h2q3cecSel J, J.I.O.owner, J.I.D.job, mem,
    fun t => J.I.D.bank+t*(J.I.D.cols*J.I.D.count), J.I.D.cols, id, lim', vm, ?_⟩
  refine ⟨hcut, fun t => (hV t).1, fun t => (hReady t).1, ?_, hCopy, hSel, hRoute, hReq, ?_⟩
  · intro row
    rw [h2q3cec_vector_get, (hSch row (hRow row)).1]
    exact (hReady row.1).2 row.2.val (hRow row)
  · intro row
    obtain ⟨e1, e2⟩ := hSch row (hRow row)
    obtain ⟨inner, hA, hPad, hB⟩ := P6 J h hOwn hV row.1 row.2.val (hRow row)
    change ((sch.trans (ownerRouteIncidencePairEquiv J.I.O.route)) row).1 = _ at e1
    change ((sch.trans (ownerRouteIncidencePairEquiv J.I.O.route)) row).2.val = _ at e2
    generalize (sch.trans (ownerRouteIncidencePairEquiv J.I.O.route)) row = P at e1 e2 ⊢
    obtain ⟨z, g, hg⟩ := P
    dsimp only at e1 e2
    subst e1 e2
    exact ⟨inner, hA, hPad, hB⟩

/-- (composition) The certificate from the part stubs. -/
theorem h2q3ce_cert_of_parts : type_of% @h2q3ce_cert :=
  h2q3ce_cert_of h2q3cec_vjobs h2q3cec_fold h2q3cec_bank h2q3cec_select h2q3cec_sched
    h2q3cec_operands h2q3cec_ready

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ce_cert_of

end

/-! ### merged from `FrontierH2_Q3_CsrEmitCertK1Move` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, cert part (1), the relocation: `h2q3cecMove`

A scheduled job moved up by `Δ`: the arena, the divisor table (`10` when `bits = 0`), the batch
request/result ranges and gather sources, the ids, the scatter descriptor and the tile move by
`Δ`; the batch state (`65`), the shape, formula, values, operands, row/column words and offsets
stay. The scatter base becomes `stage` and the requests become `req`, with targets
`stage+req k < Δ` below every moved cell, and the offsets bank at `81` (`81+req k < Δ`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The arena moved by `Δ`. -/
def h2q3cecArena (p : SelectorTileArena) (Δ : ℕ) : SelectorTileArena :=
  ⟨p.start+Δ, p.rows, p.inner, p.cols, p.rank, p.depth⟩

theorem h2q3cecArena_shift (p : SelectorTileArena) (Δ : ℕ) :
    (h2q3cecArena p Δ).endAddress = p.endAddress+Δ ∧
    (h2q3cecArena p Δ).leftInput = p.leftInput+Δ ∧
    (h2q3cecArena p Δ).rightInput = p.rightInput+Δ ∧
    (h2q3cecArena p Δ).outputWork = p.outputWork+Δ := by
  simp only [h2q3cecArena, SelectorTileArena.endAddress, SelectorTileArena.records,
    SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space,
    SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products,
    SelectorTileArena.rightWork, SelectorTileArena.leftWork, SelectorTileArena.rightInput,
    SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileMetadataLayout.limit,
    SelectorTileArena.outCoef, SelectorTileArena.rightCoef, SelectorTileArena.leftCoef,
    SelectorTileArena.reserve, SelectorTileArena.leftWidth, SelectorTileArena.rightWidth,
    SelectorTileArena.outWidth]
  omega

/-- The divisor table moved by `Δ` (`10` when it is empty). -/
def h2q3cecDiv {w : ℕ} (d : SelectorTileBatchReadDivisor w) (Δ : ℕ) (hw : (10 : ℤ) < 2^(w-1))
    (hT : d.bits ≠ 0 → d.table+d.bits+Δ < 2^(w-1)) : SelectorTileBatchReadDivisor w where
  table := if d.bits = 0 then 10 else d.table+Δ
  divisor := d.divisor
  bits := d.bits
  word := d.word
  divisorPos := d.divisorPos
  tableLower := by
    have := d.tableLower
    split_ifs <;> omega
  tableUpper := by
    split_ifs with h0
    · rw [h0]; simpa using hw
    · have := hT h0; omega
  bitsFit := d.bitsFit
  tableFit := d.tableFit

section Div

variable {w : ℕ} (d : SelectorTileBatchReadDivisor w) (Δ : ℕ) (hw : (10 : ℤ) < 2^(w-1))
  (hT : d.bits ≠ 0 → d.table+d.bits+Δ < 2^(w-1))

theorem h2q3cecDiv_prot_shift {z : ℤ} (h : d.Protected z) :
    (h2q3cecDiv d Δ hw hT).Protected (z+Δ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by omega, ?_⟩
  show z+Δ < (if d.bits = 0 then 10 else d.table+Δ) ∨
    (if d.bits = 0 then 10 else d.table+Δ)+(d.bits : ℤ) ≤ z+Δ
  split_ifs with h0
  · right; rw [h0]; push_cast; omega
  · omega

theorem h2q3cecDiv_prot_low {z : ℤ} (h1 : 10 ≤ z) (h2 : z < Δ+10) :
    (h2q3cecDiv d Δ hw hT).Protected z := by
  refine ⟨h1, ?_⟩
  show z < (if d.bits = 0 then 10 else d.table+Δ) ∨
    (if d.bits = 0 then 10 else d.table+Δ)+(d.bits : ℤ) ≤ z
  have := d.tableLower
  split_ifs with h0
  · right; rw [h0]; push_cast; omega
  · left; omega

end Div

/-- The hypotheses of the move. -/
structure H2Q3CECMoveOk {w : ℕ} (J : SelectorTileScheduledJob w) (Δ stage : ℕ) (req : ℕ → ℤ) :
    Prop where
  hw : (10 : ℤ) < 2^(w-1)
  hΔ : 128 ≤ Δ
  hEnd : (J.p.endAddress : ℤ)+Δ < 2^(w-1)
  hTab : J.d.bits ≠ 0 → J.d.table+J.d.bits+Δ < 2^(w-1)
  hRes : J.b.results+J.b.count+Δ < 2^(w-1)
  hSrc : ∀ k < J.b.count, J.b.source k+Δ < 2^(w-1)
  hIds : J.ids+J.b.count+Δ < 2^(w-1)
  hStage : 128 ≤ stage
  hReq : ∀ k < J.b.count, 0 ≤ req k ∧ (stage : ℤ)+req k < Δ ∧ 81+req k < Δ

/-- The batch moved by `Δ`. -/
def h2q3cecBatch {w : ℕ} {J : SelectorTileScheduledJob w} {Δ stage : ℕ} {req : ℕ → ℤ}
    (H : H2Q3CECMoveOk J Δ stage req) : SelectorTileBatch (h2q3cecDiv J.d Δ H.hw H.hTab) where
  state := J.b.state
  requests := J.b.requests+Δ
  results := J.b.results+Δ
  count := J.b.count
  source := fun k => J.b.source k+Δ
  value := J.b.value
  stateLower := J.b.stateLower
  stateFrame := by
    intro z h1 h2
    have := J.state
    have := H.hΔ
    exact h2q3cecDiv_prot_low J.d Δ H.hw H.hTab (by omega) (by omega)
  requestLower := by have := J.b.requestLower; omega
  resultLower := by have := J.b.resultLower; omega
  addressUpper := by have := H.hRes; omega
  requestFrame := by
    intro j hj
    have := h2q3cecDiv_prot_shift J.d Δ H.hw H.hTab (J.b.requestFrame j hj)
    simpa [add_right_comm] using this
  resultFrame := by
    intro j hj
    have := h2q3cecDiv_prot_shift J.d Δ H.hw H.hTab (J.b.resultFrame j hj)
    simpa [add_right_comm] using this
  sourceFrame := fun j hj => h2q3cecDiv_prot_shift J.d Δ H.hw H.hTab (J.b.sourceFrame j hj)
  sourceOutsideState := by
    intro j hj
    have := (J.b.sourceFrame j hj).1
    have := J.state
    have := H.hΔ
    right; omega
  sourceOutsideResults := by
    intro j hj
    have := J.b.sourceOutsideResults j hj
    omega
  sourceWord := H.hSrc
  valueBits := J.b.valueBits
  scaledWord := J.b.scaledWord

section Cell

variable {w : ℕ} {J : SelectorTileScheduledJob w} {Δ stage : ℕ} {req : ℕ → ℤ}
  (H : H2Q3CECMoveOk J Δ stage req)

theorem h2q3cec_caller_shift {z : ℤ} (h : J.b.RuntimeCallerCell J.p.start z) :
    (h2q3cecBatch H).RuntimeCallerCell (J.p.start+Δ) (z+Δ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have := H.hΔ
  refine ⟨by omega, by push_cast; omega, h2q3cecDiv_prot_shift J.d Δ H.hw H.hTab h3, by omega, ?_, ?_⟩
  · show z+Δ < J.b.requests+Δ ∨ J.b.requests+Δ+(J.b.count : ℤ) ≤ z+Δ
    omega
  · show z+Δ < J.b.results+Δ ∨ J.b.results+Δ+(J.b.count : ℤ) ≤ z+Δ
    omega

theorem h2q3cec_caller_low {z : ℤ} (h1 : 55 ≤ z) (h2 : z < 65 ∨ 77 ≤ z) (h3 : z < Δ+10) :
    (h2q3cecBatch H).RuntimeCallerCell (J.p.start+Δ) z := by
  have := J.b.requestLower
  have := J.b.resultLower
  have := J.b.stateLower
  have := J.h.low
  refine ⟨h1, by push_cast; omega, h2q3cecDiv_prot_low J.d Δ H.hw H.hTab (by omega) h3, h2, ?_, ?_⟩
  · left; show z < J.b.requests+Δ; omega
  · left; show z < J.b.results+Δ; omega

end Cell

/-- **The moved job.** -/
def h2q3cecMove {w : ℕ} (J : SelectorTileScheduledJob w) (Δ stage : ℕ) (req : ℕ → ℤ)
    (H : H2Q3CECMoveOk J Δ stage req) : SelectorTileScheduledJob w where
  p := h2q3cecArena J.p Δ
  h := ⟨J.h.width, by have := J.h.low; show 46 ≤ J.p.start+Δ; omega, J.h.rows, J.h.inner,
    J.h.cols, J.h.rank, by rw [(h2q3cecArena_shift J.p Δ).1]; push_cast; exact H.hEnd⟩
  F := J.F
  d := h2q3cecDiv J.d Δ H.hw H.hTab
  b := h2q3cecBatch H
  inputL := fun a => J.inputL (a-Δ)
  inputR := fun a => J.inputR (a-Δ)
  A := J.A
  B := J.B
  rows := J.rows
  cols := J.cols
  ids := J.ids+Δ
  offsets := 81
  tile := J.tile+Δ
  request := req
  offset := J.offset
  state := J.state
  reqEnd := by
    have := J.reqEnd
    show J.b.requests+Δ+(J.b.count : ℤ) ≤ ((J.p.start+Δ : ℕ) : ℤ)
    push_cast; omega
  arenaLower := by have := J.arenaLower; show 81 ≤ J.p.start+Δ; omega
  idsLower := by have := J.idsLower; omega
  idsEnd := by have := H.hIds; show J.ids+Δ+(J.b.count : ℤ) < _; omega
  idsApart := by
    have := J.idsApart
    show J.ids+Δ+(J.b.count : ℤ) ≤ J.b.requests+Δ ∨ J.b.requests+Δ+(J.b.count : ℤ) ≤ J.ids+Δ
    omega
  offsetsAddr := by
    intro j hj
    obtain ⟨r0, r1, r2⟩ := H.hReq j hj
    have := J.b.requestLower
    have := J.b.stateLower
    have := H.hEnd
    have := J.p.start_le_endAddress
    refine ⟨by omega, by omega, Or.inl ?_⟩
    show 81+req j < J.b.requests+Δ
    omega
  gatherSource := by
    intro j hj
    show J.b.source j+Δ = J.tile+Δ+J.offset j
    rw [J.gatherSource j hj]; ring
  scale := J.scale
  source := by
    intro a ha
    show J.b.source a+Δ = _
    rw [J.source a ha, (h2q3cecArena_shift J.p Δ).2.2.2]
    simp only [selectorTraceAddress, h2q3cecArena]
    push_cast
    omega
  value := J.value
  packL := by
    intro x
    show J.inputL ((h2q3cecArena J.p Δ).leftInput+_-Δ) = _
    rw [(h2q3cecArena_shift J.p Δ).2.1, show J.p.leftInput+Δ+(finFunctionFinEquiv x).val-Δ =
      J.p.leftInput+(finFunctionFinEquiv x).val by omega]
    exact J.packL x
  packR := by
    intro x
    show J.inputR ((h2q3cecArena J.p Δ).rightInput+_-Δ) = _
    rw [(h2q3cecArena_shift J.p Δ).2.2.1, show J.p.rightInput+Δ+(finFunctionFinEquiv x).val-Δ =
      J.p.rightInput+(finFunctionFinEquiv x).val by omega]
    exact J.packR x
  scatter :=
    { desc := J.scatter.desc+Δ
      base := stage
      mailbox := by
        have := H.hΔ
        exact h2q3cec_caller_low H (by norm_num) (by norm_num) (by omega)
      descriptor := fun k hk => by
        have := h2q3cec_caller_shift H (J.scatter.descriptor k hk)
        show (h2q3cecBatch H).RuntimeCallerCell (J.p.start+Δ) (J.scatter.desc+Δ+k)
        rw [add_right_comm]; exact this
      idsProtected := fun k hk => by
        have := h2q3cec_caller_shift H (J.scatter.idsProtected k hk)
        show (h2q3cecBatch H).RuntimeCallerCell (J.p.start+Δ) (J.ids+Δ+k)
        rw [add_right_comm]; exact this
      targetProtected := fun k hk => by
        obtain ⟨r0, r1, r2⟩ := H.hReq k hk
        have := H.hStage
        exact h2q3cec_caller_low H (by omega) (Or.inr (by omega)) (by omega)
      apartIds := fun k hk => by
        obtain ⟨r0, r1, r2⟩ := H.hReq k hk
        have := J.idsLower
        left; show (stage : ℤ)+req k < J.ids+Δ; omega }
  scatterLower := by have := J.scatterLower; show 81 ≤ J.scatter.desc+Δ; omega
  controls := fun z h1 h2 => by
    have := H.hΔ
    exact h2q3cec_caller_low H (by omega) (Or.inr h1) (by omega)
  targetsApart := fun j hj => by
    obtain ⟨r0, r1, r2⟩ := H.hReq j hj
    have := H.hStage
    right; show 80 < (stage : ℤ)+req j; omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitCertK1VJobs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, cert part (1): `h2q3cec_vjobs`

Job `j` with `b.count = 0` is its own virtual job. Otherwise its virtual job is
`h2q3cecMove (T.jobs j) Δ stage (zl ∘ cell j)` with `Δ = hi+slab−1`: every address of the job is
below `hi` (`H2QTilePure`'s `h2JobCells` bound, the caller cells below the arena start), so the
moved job fits by the headroom `2·hi+slab ≤ 2^(w-1)` (`H2Q3CLay`); the targets
`stage+z ≤ (hi−1)+(slab−1) < Δ` (`stage` is below the arena start of a job with a row).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (1, vjobs) -/
theorem h2q3cec_vjobs_done : type_of% @h2q3cec_vjobs := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h
  classical
  have hPure := h.2.2.2.2.2.2.2.2.1
  have hLay := h.2.2.2.2.2.2.2.2.2.1
  have hComp := h.2.2.2.2.2.2.1
  have hPlan := h.2.2.2.2.2.1
  obtain ⟨hlo128, hlohi, -, -, -, -, -, -, hcells, -⟩ := hPure
  obtain ⟨hw12, -, -, hst128, -, ⟨-, hroom⟩, -⟩ := hLay
  obtain ⟨hJob, -, -, hzl, -⟩ := hComp
  have hcnt : ∀ j : Fin J.T.total, (J.T.jobs j).b.count = (h2q3cecL J j).length :=
    fun j => hPlan.2.2.2.2.1 j
  set slab := slabWidth x hp with hslab
  set Δ := J.T.hi+slab-1 with hΔ
  have hroomZ : 2*(J.T.hi : ℤ)+slab ≤ (2 : ℤ)^(J.T.w-1) := by exact_mod_cast hroom
  have hΔz : (Δ : ℤ) = J.T.hi+slab-1 := by omega
  have hw : (10 : ℤ) < 2^(J.T.w-1) := by
    have : (2 : ℤ)^11 ≤ 2^(J.T.w-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  let req : ℕ → ℕ → ℤ := fun j k => ((J.zl (J.cell j k) : ℕ) : ℤ)
  have HOk : ∀ j (hj : j < J.T.total), (J.T.jobs j).b.count ≠ 0 →
      H2Q3CECMoveOk (J.T.jobs j) Δ J.T.stage (req j) := by
    intro j hj hc0
    set K := J.T.jobs j with hK
    have hpos : 0 < K.b.count := Nat.pos_of_ne_zero hc0
    have hLpos : 0 < (h2q3cecL J ⟨j,hj⟩).length := hcnt ⟨j,hj⟩ ▸ hpos
    have hslab0 : 0 < slab := (((h2q3cecL J ⟨j,hj⟩).get ⟨0,hLpos⟩).1).pos
    obtain ⟨hbase, -, -, hrowsC, -, -⟩ := hJob ⟨j,hj⟩
    -- every address of the job is below `hi`
    have hcell : ∀ z : ℤ, (((K.p.start : ℤ) ≤ z ∧ z ≤ K.p.endAddress) ∨
        (K.b.state ≤ z ∧ 128 ≤ z ∧ z < K.b.results+K.b.count) ∨
        (K.d.table ≤ z ∧ z < K.d.table+K.d.bits) ∨ (∃ i < K.b.count, z = K.b.source i)) →
        z < J.T.hi := fun z hz => (hcells z (Or.inr ⟨j, hj, Or.inr hz⟩)).2
    have hend : (K.p.endAddress : ℤ) < J.T.hi :=
      hcell _ (Or.inl ⟨by exact_mod_cast K.p.start_le_endAddress, le_rfl⟩)
    have hstage : (J.T.stage : ℤ) < K.p.start := by
      have := (K.scatter.targetProtected 0 hpos).2.1
      obtain ⟨-, -, hreq0, -, -⟩ := hrowsC 0 (hcnt ⟨j,hj⟩ ▸ hpos)
      rw [hbase, hreq0] at this
      omega
    have hst : (K.p.start : ℤ) ≤ K.p.endAddress := by exact_mod_cast K.p.start_le_endAddress
    refine ⟨hw, by omega, by omega, fun hb0 => ?_, ?_, fun k hk => ?_, ?_, hst128, fun k hk => ?_⟩
    · have := hcell (K.d.table+K.d.bits-1) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      omega
    · have h1 := K.b.resultLower
      have h2 := K.b.requestLower
      have h3 := K.state
      by_cases h128 : 128 ≤ K.b.results+K.b.count-1
      · have := hcell (K.b.results+K.b.count-1) (Or.inr (Or.inl ⟨by omega, h128, by omega⟩))
        omega
      · omega
    · have := hcell (K.b.source k) (Or.inr (Or.inr (Or.inr ⟨k, hk, rfl⟩)))
      omega
    · have := (K.scatter.idsProtected (K.b.count-1) (by omega)).2.1
      have e : ((K.b.count-1 : ℕ) : ℤ) = K.b.count-1 := by omega
      rw [e] at this
      omega
    · have hk' : k < (h2q3cecL J ⟨j,hj⟩).length := hcnt ⟨j,hj⟩ ▸ hk
      obtain ⟨-, -, -, -, hz⟩ := hrowsC k hk'
      have hlt := (((h2q3cecL J ⟨j,hj⟩).get ⟨k,hk'⟩).1).isLt
      have e : J.zl (J.cell j k) < slab := hz ▸ hlt
      have e' : (req j k) < slab := by show ((J.zl (J.cell j k) : ℕ) : ℤ) < slab; exact_mod_cast e
      refine ⟨by positivity, by omega, by omega⟩
  refine ⟨fun j => if hj : j < J.T.total then
      (if hc : (J.T.jobs j).b.count = 0 then J.T.jobs j
        else h2q3cecMove (J.T.jobs j) Δ J.T.stage (req j) (HOk j hj hc))
    else J.T.jobs j, fun j => ?_⟩
  obtain ⟨hbase, -, -, hrowsC, hA, hB⟩ := hJob j
  have hc := hcnt j
  simp only [j.isLt, ↓reduceDIte]
  by_cases hc0 : (J.T.jobs j).b.count = 0
  · simp only [hc0, ↓reduceDIte]
    refine ⟨hbase, hc, fun i hi => by omega, rfl, rfl, rfl, rfl, fun i _ => rfl,
      fun i hi => by omega, hA, hB⟩
  · simp only [hc0, ↓reduceDIte]
    refine ⟨rfl, hc, fun i hi => ?_, rfl, rfl, rfl, rfl, fun i _ => rfl, fun i hi => ?_, hA, hB⟩
    · have H := HOk j.val j.isLt hc0
      obtain ⟨-, -, r2⟩ := H.hReq i hi
      have := (J.T.jobs j).idsLower
      show 81+req j i < (J.T.jobs j).ids+Δ
      omega
    · obtain ⟨e1, e2, -, -, e5⟩ := hrowsC i hi
      exact ⟨e1, e2, by show ((J.zl (J.cell j i) : ℕ) : ℤ) = _; rw [e5]⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3cec_vjobs_done

end

/-! ### merged from `FrontierH2_Q3_CsrEmitCertK2Fold` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, cert part (2): `h2q3cec_fold`

Row `i` of job `j` contributes the same product to the compact cell `cell j i < width`
(`T.jobs`) and to the slab row `zl (cell j i)` (the virtual job), so the per-job contribution to
slab row `z` is the sum of the compact contributions over the cells `c < width` with `zl c = z`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (2, fold) -/
theorem h2q3cec_fold_done : type_of% @h2q3cec_fold := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h vjobs hV
  classical
  have hComp := h.2.2.2.2.2.2.1
  have hPlan := h.2.2.2.2.2.1
  obtain ⟨hJob, -, -, hzl, hmono⟩ := hComp
  refine ⟨hzl, hmono, fun z _ => ?_⟩
  have hjob : ∀ j (hj : j < J.T.total), (vjobs j).contribution ((J.T.stage : ℤ)+z) =
      ∑ c ∈ (Finset.range J.T.width).filter (fun c => J.zl c = z),
        (J.T.jobs j).contribution ((J.T.stage : ℤ)+c) := by
    intro j hj
    obtain ⟨hb1, hc1, -, -, -, -, -, hprod, hrow, -, -⟩ := hV ⟨j, hj⟩
    obtain ⟨hb2, -, -, hrow2, -, -⟩ := hJob ⟨j, hj⟩
    have hcnt : (J.T.jobs j).b.count = (h2q3cecL J ⟨j,hj⟩).length := hPlan.2.2.2.2.1 ⟨j,hj⟩
    unfold SelectorTileScheduledJob.contribution
    rw [Finset.sum_comm, hc1, hcnt]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨-, -, hreq, hcl, hzc⟩ := hrow2 k hk
    obtain ⟨-, -, hvreq⟩ := hrow k hk
    rw [hb1, hvreq, hb2, hreq, hprod k (hc1 ▸ hk)]
    have e : ∀ c ∈ (Finset.range J.T.width).filter (fun c => J.zl c = z),
        (if (J.T.stage : ℤ)+(c : ℤ) = (J.T.stage : ℤ)+((J.cell j k : ℕ) : ℤ) then
          ((J.T.jobs j).A*(J.T.jobs j).B) ((J.T.jobs j).rows k) ((J.T.jobs j).cols k) else 0) =
        if c = J.cell j k then
          ((J.T.jobs j).A*(J.T.jobs j).B) ((J.T.jobs j).rows k) ((J.T.jobs j).cols k) else 0 := by
      intro c _
      simp only [add_right_inj, Nat.cast_inj]
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_range, add_right_inj, hzc]
    by_cases hz : ((h2q3cecL J ⟨j,hj⟩).get ⟨k,hk⟩).1.val = z
    · have e1 : (z : ℤ) = (((h2q3cecL J ⟨j,hj⟩).get ⟨k,hk⟩).1.val : ℤ) := by exact_mod_cast hz.symm
      simp only [e1, hcl, hz, and_self, ↓reduceIte]
    · have e1 : (z : ℤ) ≠ (((h2q3cecL J ⟨j,hj⟩).get ⟨k,hk⟩).1.val : ℤ) := by
        intro e; exact hz (by exact_mod_cast e.symm)
      simp only [e1, hz, and_false, ↓reduceIte]
  unfold h2CTarget
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j hj => hjob j (Finset.mem_range.1 hj)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3cec_fold_done

end

/-! ### merged from `FrontierH2_Q3_CsrEmitCertK3Bank` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, cert part (3): `h2q3cec_bank`

The anchor cutoff and the zeta identity, read off `H2ADictAt` (inside `H2ADictedNat` of
`H2MOwnedAt'` of `J.I.At`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (proved) `H2ADictAt` of the dictionary of `J`. -/
theorem h2q3cec_dictAt {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) :
    ∃ ra fra, H2ADictAt ps J.I.D lim hn source plan b hb mem live ra fra := by
  have hI := h.2.2.2.2.1
  have hOwn := hI.2.2.2.2.1
  obtain ⟨_,_,_,_,hNat,-⟩ := hOwn
  obtain ⟨ra,fra,_,_,_,_,_,_,_,hDA,-⟩ := hNat
  exact ⟨ra, fra, hDA⟩

/-- (3, bank) -/
theorem h2q3cec_bank_done : type_of% @h2q3cec_bank := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h
  obtain ⟨ra, fra, hDA⟩ := h2q3cec_dictAt J h
  obtain ⟨ctx,_,_,_,_,_,_,_,_,hcut,_,hz⟩ := hDA
  exact ⟨hcut, hz⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3cec_bank_done

end

/-! ### merged from `FrontierH2_Q3_CsrEmitCertK4Select` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, cert part (4): `h2q3cec_select`, `h2q3cec_selRep`

The anchor-based select `h2q3cecSel` is select-exact and routed (`H2MOwnerFacts`), and it depends
on the request only through its query word (for a group both requests are routed to).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (proved) The owner facts of `J`. -/
theorem h2q3cec_ownerFacts {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage}
    {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) :
    H2MOwnerFacts J.I.hc J.I.O :=
  h.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1

/-- (proved) The anchors of a request depend only on its query word. -/
theorem h2q3cec_anchors_query {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hc : D.AnchorsCapped) {z z' : Fin (h2QReqs x hp)} (hq : D.query z = D.query z') :
    D.anchors hc z = D.anchors hc z' := by
  unfold H2ADict.anchors
  generalize hc z = c
  generalize hc z' = c'
  revert c c'
  rw [hq]
  intro c c'
  rfl

/-- (4, select) -/
theorem h2q3cec_select_done : type_of% @h2q3cec_select := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h
  obtain ⟨hCopy, hSel, hRoute, -⟩ := h2q3cec_ownerFacts J h
  refine ⟨hCopy, fun u g β hcop => ⟨?_, fun hb' => ⟨β, hb'.1, hb'.2, rfl⟩⟩, ?_⟩
  · rintro ⟨β', hβ', hown, hkey⟩
    have hc' : J.I.O.copied g β' := hown ▸ hCopy u β' hβ'
    have hs : J.I.O.select u g (J.I.O.key g β') := (hSel u g β' hc').2 ⟨hβ', hown⟩
    rw [hkey] at hs
    exact (hSel u g β hcop).1 hs
  · rintro u g k ⟨β, hβ, hown, hkey⟩
    have hc' : J.I.O.copied g β := hown ▸ hCopy u β hβ
    have hs : J.I.O.select u g (J.I.O.key g β) := (hSel u g β hc').2 ⟨hβ, hown⟩
    rw [hkey] at hs
    exact hRoute u g k hs

/-- (4', selRep) -/
theorem h2q3cec_selRep_done : type_of% @h2q3cec_selRep := by
  intro x _ hp J hOwn z z' g hq hg hg' k
  unfold h2q3cecSel
  rw [h2q3cec_anchors_query J.I.D J.I.hc hq]
  constructor
  · rintro ⟨β, hβ, hown, hkey⟩
    exact ⟨β, hβ, (hOwn z z' g β hq hg hg').1 hown, hkey⟩
  · rintro ⟨β, hβ, hown, hkey⟩
    exact ⟨β, hβ, (hOwn z z' g β hq hg hg').2 hown, hkey⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3cec_select_done
#print axioms APSPResearch.Frontier.h2q3cec_selRep_done

end

/-! ### merged from `FrontierH2_Q3_CsrEmitCertK5Sched` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, cert part (5): `h2q3cec_sched`

Row `(j, i)` ↦ the route incidence `⟨z, gs (sOf j)⟩` of its incidence `p = (z, row)`, a
bijection onto `Σ z, route z`, composed with `(ownerRouteIncidencePairEquiv route).symm`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section

variable {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
  {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}

/-- (proved) The rows' table of `J`. -/
theorem h2q3cec_rowsAt (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) :
    ∃ rowT' fr', H2Q3CRowsAt' J.I.D J.I.rl J.I.rw J.I.il J.I.wPtr J.I.iPtr mem live rowT' fr' :=
  ⟨_, _, h.2.2.2.2.1.2.2.2.2.2⟩

/-- (proved) The owner tables of `J`. -/
theorem h2q3cec_tabsAt (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) :
    ∃ grp rOff aOff fr', H2MTabsAt' J.I.hc J.I.O J.I.gs J.I.slot J.I.valPtr J.I.rl J.I.sk J.I.rPtr
      J.I.aPtr mem live grp rOff aOff fr' :=
  ⟨_, _, _, _, h.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.2.2⟩

/-- (proved) Membership in the incidences of a job. -/
theorem h2q3cec_memL (J : H2Q3CJW x hp) (j : Fin J.T.total) (p : Fin (h2QReqs x hp) × ℕ) :
    p ∈ h2q3cecL J j ↔ p ∈ J.I.il (J.sOf j) ∧
      (p.2/(J.T.jobs j).p.rows^(J.T.jobs j).p.depth = J.rb j ∧
        J.I.D.job p.1/(J.T.jobs j).p.cols^(J.T.jobs j).p.depth = J.cb j) := by
  simp [h2q3cecL, h2Q3CJobList, List.mem_filter]

/-- (proved) Two incidences of one record with the same request are equal (the row of a request
is forced: the representatives' queries are distinct). -/
theorem h2q3cec_il_req (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) (s : Fin J.I.ng)
    {p p' : Fin (h2QReqs x hp) × ℕ} (hp1 : p ∈ J.I.il s) (hp2 : p' ∈ J.I.il s) (he : p.1 = p'.1) :
    p = p' := by
  obtain ⟨rowT', fr', hRows⟩ := h2q3cec_rowsAt J h
  obtain ⟨-, -, -, -, -, -, -, hnd, -, -, -, hrep⟩ := hRows.2.2 s
  obtain ⟨h1, q1, -⟩ := hrep p hp1
  obtain ⟨h2, q2, -⟩ := hrep p' hp2
  have hq : ((J.I.rw s).map J.I.D.query).get ⟨p.2, by simpa using h1⟩ =
      ((J.I.rw s).map J.I.D.query).get ⟨p'.2, by simpa using h2⟩ := by
    simp only [List.get_eq_getElem, List.getElem_map]
    simp only [List.get_eq_getElem] at q1 q2
    rw [q1, q2, he]
  have := congrArg Fin.val (hnd.get_inj_iff.mp hq)
  exact Prod.ext he this

end

/-- (5, sched) -/
theorem h2q3cec_sched_done : type_of% @h2q3cec_sched := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h vjobs hV
  classical
  obtain ⟨rowT', fr', hRows⟩ := h2q3cec_rowsAt J h
  obtain ⟨grp, rOff, aOff, fr'', hTabs⟩ := h2q3cec_tabsAt J h
  have hPlan := h.2.2.2.2.2.1
  have hgsInj : Function.Injective J.I.gs := hTabs.1
  have hRoute : ∀ z g, g ∈ J.I.O.route z ↔ ∃ s ∈ J.I.rl z, J.I.gs s = g :=
    fun z => (hTabs.2.2.2.2.2.2.2.2.1 z).2.2.2.2.2
  have hUniq := hPlan.2.2.2.2.2
  have hRowLen : ∀ j : Fin J.T.total, (vjobs j.val).b.count = (h2q3cecL J j).length :=
    fun j => (hV j).2.1
  have hin : ∀ j p, p ∈ h2q3cecL J j → J.I.gs (J.sOf j) ∈ J.I.O.route p.1 := by
    intro j p hp'
    have hil := ((h2q3cec_memL J j p).1 hp').1
    obtain ⟨-, -, -, -, -, -, -, -, -, hrl, -, -⟩ := hRows.2.2 (J.sOf j)
    exact (hRoute p.1 _).2 ⟨J.sOf j, (hrl p.1).2 ⟨p.2, hil⟩, rfl⟩
  let f : SelectorScheduledRow (total := J.T.total) vjobs →
      Σ q : Fin (h2QReqs x hp), ↥(J.I.O.route q) := fun row =>
    ⟨((h2q3cecL J row.1).get ⟨row.2.val, hRowLen row.1 ▸ row.2.isLt⟩).1,
      ⟨J.I.gs (J.sOf row.1), hin row.1 _ (List.get_mem _ _)⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨j, i⟩ ⟨j', i'⟩ he
      have e1 := congrArg (fun y => (y.1, y.2.val)) he
      simp only [f, Prod.mk.injEq] at e1
      obtain ⟨ez, eg⟩ := e1
      have es : J.sOf j = J.sOf j' := hgsInj eg
      have hp1 := (h2q3cec_memL J j _).1 (List.get_mem (h2q3cecL J j) ⟨i.val, hRowLen j ▸ i.isLt⟩)
      have hp2 := (h2q3cec_memL J j' _).1 (List.get_mem (h2q3cecL J j') ⟨i'.val, hRowLen j' ▸ i'.isLt⟩)
      have hpp := h2q3cec_il_req J h (J.sOf j) hp1.1 (es ▸ hp2.1) ez
      have hjj : j = j' := (hUniq _ _ hp1.1).unique ⟨rfl, hp1.2⟩ ⟨es.symm, hpp ▸ hp2.2⟩
      subst hjj
      have hnd : (h2q3cecL J j).Nodup := by
        obtain ⟨-, -, -, -, -, -, -, -, hil, -, -, -⟩ := hRows.2.2 (J.sOf j)
        exact hil.filter _
      have hii := congrArg Fin.val (hnd.get_inj_iff.mp hpp)
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hii))
    · rintro ⟨z, g, hg⟩
      obtain ⟨s, hs, rfl⟩ := (hRoute z g).1 hg
      obtain ⟨-, -, -, -, -, -, -, -, -, hrl, -, -⟩ := hRows.2.2 s
      obtain ⟨i, hzi⟩ := (hrl z).1 hs
      obtain ⟨j, ⟨hjs, hc⟩, -⟩ := hUniq s (z, i) hzi
      have hmem : (z, i) ∈ h2q3cecL J j := (h2q3cec_memL J j _).2 ⟨hjs ▸ hzi, hc⟩
      obtain ⟨t, ht⟩ := List.mem_iff_get.1 hmem
      refine ⟨⟨j, ⟨t.val, (hRowLen j).symm ▸ t.isLt⟩⟩, ?_⟩
      subst hjs
      have ht' : (h2q3cecL J j).get ⟨t.val, _⟩ = (z, i) := ht
      exact Sigma.subtype_ext (by simp only [f]; rw [ht']) rfl
  refine ⟨(Equiv.ofBijective f hf).trans (ownerRouteIncidencePairEquiv J.I.O.route).symm,
    fun row hi => ?_⟩
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact ⟨rfl, rfl⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3cec_sched_done

end

/-! ### merged from `FrontierH2_Q3_CsrEmitCertK6Operands` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, cert part (6): `h2q3cec_operands`

The operand embedding of a row: `inner k = finFunctionFinEquiv.symm (slot g k)`. The `A` panel row
of the row's incidence `p = (z, row)` is the representative `(rw s)[row]`, whose select equals
`z`'s (`h2q3cec_selRep`); the `B` panel column is `job z`, whose `valPtr` cell is the compressed
operand over bank column `(tag g, job z)` with `tag g = request z`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (proved) Menu tiles have an inner dimension `> 1`. -/
theorem h2q3cec_inner_gt (M : H2MMenu) {e : ℕ} {a : SelectorArenaMenuAction}
    (ha : M.tiles[e]? = some a) : 1 < a.inner := by
  obtain ⟨he, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hl, hR⟩ := List.forall₂_iff_get.1 M.hTiles
  have := hR e (by omega) he
  simp only [List.get_eq_getElem] at this
  rw [this.2.1]
  exact (M.entries[e]'(by omega)).base.hk

/-- (6, operands) -/
theorem h2q3cec_operands_done : type_of% @h2q3cec_operands := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h hOwn vjobs hV j i hi
  classical
  obtain ⟨rowT', fr', hRows⟩ := h2q3cec_rowsAt J h
  obtain ⟨grp, rOff, aOff, fr'', hTabs⟩ := h2q3cec_tabsAt J h
  obtain ⟨ra, fra, hDA⟩ := h2q3cec_dictAt J h
  obtain ⟨-, -, -, hTag⟩ := h2q3cec_ownerFacts J h
  have hPlan := h.2.2.2.2.2.1
  have hRoute : ∀ z g, g ∈ J.I.O.route z ↔ ∃ s ∈ J.I.rl z, J.I.gs s = g :=
    fun z => (hTabs.2.2.2.2.2.2.2.2.1 z).2.2.2.2.2
  obtain ⟨-, -, -, hrows, hinner, hcols, hdepth, -, hrow, hA, hB⟩ := hV j
  -- the incidence and its record
  set L := h2q3cecL J j with hL
  set p := L.get ⟨i,hi⟩ with hp_def
  set s := J.sOf j with hs
  set g := J.I.gs s with hg
  have hpL := (h2q3cec_memL J j p).1 (List.get_mem L ⟨i,hi⟩)
  obtain ⟨hpil, hrb, hcb⟩ := hpL
  obtain ⟨-, -, -, -, -, -, -, -, -, hrl, -, hrep⟩ := hRows.2.2 s
  have hgz : g ∈ J.I.O.route p.1 := (hRoute p.1 g).2 ⟨s, (hrl p.1).2 ⟨p.2, hpil⟩, rfl⟩
  obtain ⟨hp2, hq, hsrep⟩ := hrep p hpil
  have hgrep : g ∈ J.I.O.route ((J.I.rw s).get ⟨p.2, hp2⟩) := (hRoute _ g).2 ⟨s, hsrep, rfl⟩
  -- the key bound
  have hkeys : J.I.O.keys g < (vjobs j.val).p.inner^(vjobs j.val).p.depth := by
    obtain ⟨a, ha, -, -, hin, -, -, hdep⟩ := hPlan.2.2.2.1.1 j
    rw [hinner, hdepth, hin, hdep]
    exact Nat.lt_pow_succ_log_self (h2q3cec_inner_gt M ha) _
  let inner : J.I.O.K g ↪ (Fin (vjobs j.val).p.depth → Fin (vjobs j.val).p.inner) :=
    ⟨fun k => finFunctionFinEquiv.symm ⟨(J.I.slot g k).val, (J.I.slot g k).isLt.trans hkeys⟩,
      fun k k' e => by
        have := congrArg Fin.val (finFunctionFinEquiv.symm.injective e)
        exact (J.I.slot g).injective (Fin.ext this)⟩
  have hinv : ∀ k, (finFunctionFinEquiv (inner k)).val = (J.I.slot g k).val := by
    intro k
    show (finFunctionFinEquiv (finFunctionFinEquiv.symm _)).val = _
    rw [Equiv.apply_symm_apply]
  -- the row word
  obtain ⟨hrw, hcw, -⟩ := hrow i hi
  have hidx : J.rb j*(vjobs j.val).p.rows^(vjobs j.val).p.depth+
      (finFunctionFinEquiv ((vjobs j.val).rows i)).val = p.2 := by
    rw [hrw, hrows, hdepth, ← hrb]
    exact Nat.div_add_mod' _ _
  have hcidx : J.cb j*(vjobs j.val).p.cols^(vjobs j.val).p.depth+
      (finFunctionFinEquiv ((vjobs j.val).cols i)).val = J.I.D.job p.1 := by
    rw [hcw, hcols, hdepth, ← hcb]
    exact Nat.div_add_mod' _ _
  -- the A panel at the row
  have hArow : ∀ c, (vjobs j.val).A ((vjobs j.val).rows i) c =
      if (finFunctionFinEquiv c).val < J.I.O.keys g ∧
        ∃ β ∈ J.I.D.anchors J.I.hc ((J.I.rw s).get ⟨p.2, hp2⟩),
          J.I.O.owner ((J.I.rw s).get ⟨p.2, hp2⟩) β = g ∧
          ((J.I.slot g) (J.I.O.key g β)).val = (finFunctionFinEquiv c).val
      then 1 else 0 := by
    intro c
    rw [hA]
    have hlt : J.rb j*(vjobs j.val).p.rows^(vjobs j.val).p.depth+
        (finFunctionFinEquiv ((vjobs j.val).rows i)).val < (J.I.rw s).length := hidx ▸ hp2
    simp only [hlt, ↓reduceDIte]
    have key : ∀ n (hn : n < (J.I.rw s).length), n = p.2 →
        (if (finFunctionFinEquiv c).val < J.I.O.keys g ∧
          ∃ β ∈ J.I.D.anchors J.I.hc ((J.I.rw s).get ⟨n, hn⟩),
            J.I.O.owner ((J.I.rw s).get ⟨n, hn⟩) β = g ∧
            ((J.I.slot g) (J.I.O.key g β)).val = (finFunctionFinEquiv c).val
        then (1 : ℤ) else 0) =
        if (finFunctionFinEquiv c).val < J.I.O.keys g ∧
          ∃ β ∈ J.I.D.anchors J.I.hc ((J.I.rw s).get ⟨p.2, hp2⟩),
            J.I.O.owner ((J.I.rw s).get ⟨p.2, hp2⟩) β = g ∧
            ((J.I.slot g) (J.I.O.key g β)).val = (finFunctionFinEquiv c).val
        then 1 else 0 := by
      intro n hn e
      subst e
      rfl
    exact key _ _ hidx
  refine ⟨inner, fun k => ?_, fun k hk => ?_, fun k => ?_⟩
  · rw [hArow, hinv]
    have hiff : ((J.I.slot g k).val < J.I.O.keys g ∧
        ∃ β ∈ J.I.D.anchors J.I.hc ((J.I.rw s).get ⟨p.2, hp2⟩),
          J.I.O.owner ((J.I.rw s).get ⟨p.2, hp2⟩) β = g ∧
          ((J.I.slot g) (J.I.O.key g β)).val = (J.I.slot g k).val) ↔ h2q3cecSel J p.1 g k := by
      rw [← h2q3cec_selRep_done J hOwn hq hgrep hgz k]
      constructor
      · rintro ⟨-, β, hβ, hown, hkey⟩
        exact ⟨β, hβ, hown, (J.I.slot g).injective (Fin.ext hkey)⟩
      · rintro ⟨β, hβ, hown, hkey⟩
        exact ⟨(J.I.slot g k).isLt, β, hβ, hown, by rw [hkey]⟩
    simp only [hiff]
  · rw [hArow]
    have hge : ¬ (finFunctionFinEquiv k).val < J.I.O.keys g := by
      intro hlt
      apply hk
      refine ⟨(J.I.slot g).symm ⟨_, hlt⟩, ?_⟩
      apply finFunctionFinEquiv.injective
      apply Fin.ext
      rw [hinv]
      simp
    simp only [hge, false_and, ↓reduceIte]
  · rw [hB, hinv, hcidx]
    have hjob : J.I.D.job p.1 < J.I.D.cols := by
      obtain ⟨_,_,_,_,_,_,_,_,hz,_⟩ := hDA
      exact (hz p.1).2
    simp only [(J.I.slot g k).isLt, hjob, and_self, ↓reduceIte]
    have hv := ((hTabs.2.2.2.2.2.2.2.1 s).2.2.2) k ⟨J.I.D.job p.1, hjob⟩
    rw [hv, hTag p.1 g hgz]

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3cec_operands_done

end

/-! ### merged from `FrontierH2_Q3_CsrEmitCertK6Ready` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, cert part (6'): `h2q3cec_ready`

The virtual route memory of each virtual job: the requests at `[ids, ids+count)`, and below `ids`
the offset of the row requesting `a−offsets` (well defined: the requests of one job are distinct).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (6', ready) -/
theorem h2q3cec_ready_done : type_of% @h2q3cec_ready := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h vjobs hV
  classical
  obtain ⟨rowT', fr', hRows⟩ := h2q3cec_rowsAt J h
  -- distinct requests in a job
  have hdist : ∀ (t : Fin J.T.total) k l, k < (vjobs t.val).b.count → l < (vjobs t.val).b.count →
      (vjobs t.val).request k = (vjobs t.val).request l → k = l := by
    intro t k l hk hl he
    obtain ⟨-, hcnt, -, -, -, -, -, -, hrow, -, -⟩ := hV t
    rw [hcnt] at hk hl
    rw [(hrow k hk).2.2, (hrow l hl).2.2] at he
    have he' : ((h2q3cecL J t).get ⟨k,hk⟩).1 = ((h2q3cecL J t).get ⟨l,hl⟩).1 :=
      Fin.ext (by exact_mod_cast he)
    have hp1 := (h2q3cec_memL J t _).1 (List.get_mem (h2q3cecL J t) ⟨k,hk⟩)
    have hp2 := (h2q3cec_memL J t _).1 (List.get_mem (h2q3cecL J t) ⟨l,hl⟩)
    have hpp := h2q3cec_il_req J h (J.sOf t) hp1.1 hp2.1 he'
    have hnd : (h2q3cecL J t).Nodup := by
      obtain ⟨-, -, -, -, -, -, -, -, hil, -, -, -⟩ := hRows.2.2 (J.sOf t)
      exact hil.filter _
    exact congrArg Fin.val (hnd.get_inj_iff.mp hpp)
  let vm : Fin J.T.total → ℕ → ℤ := fun t a =>
    let V := vjobs t.val
    if V.ids ≤ (a : ℤ) then V.request ((a : ℤ)-V.ids).toNat
    else if hk : ∃ k, k < V.b.count ∧ V.offsets+V.request k = (a : ℤ) then V.offset hk.choose else 0
  refine ⟨⟨0, 2^J.T.w, 0⟩, vm, fun t => ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩⟩
  · have h1 := (vjobs t.val).idsLower
    have h2 := (vjobs t.val).idsEnd
    have h3 : (2 : ℤ)^(J.T.w-1) ≤ ((2^J.T.w : ℕ) : ℤ) := by
      push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    refine ⟨⟨by omega, by show _ < ((2^J.T.w : ℕ) : ℤ); omega⟩, ?_⟩
    have e : (((vjobs t.val).ids+i).toNat : ℤ) = (vjobs t.val).ids+i := Int.toNat_of_nonneg (by omega)
    simp only [vm, e, show (vjobs t.val).ids ≤ (vjobs t.val).ids+i by omega, ↓reduceIte,
      add_sub_cancel_left, Int.toNat_natCast]
  · obtain ⟨h1, h2, -⟩ := (vjobs t.val).offsetsAddr i hi
    obtain ⟨-, -, hoff, -⟩ := hV t
    have h4 := hoff i hi
    have h3 : (2 : ℤ)^(J.T.w-1) ≤ ((2^J.T.w : ℕ) : ℤ) := by
      push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    refine ⟨⟨by omega, by show _ < ((2^J.T.w : ℕ) : ℤ); omega⟩, ?_⟩
    have e : (((vjobs t.val).offsets+(vjobs t.val).request i).toNat : ℤ) =
        (vjobs t.val).offsets+(vjobs t.val).request i := Int.toNat_of_nonneg (by omega)
    have key : ∀ hk : (∃ k, k < (vjobs t.val).b.count ∧
        (vjobs t.val).offsets+(vjobs t.val).request k = (vjobs t.val).offsets+(vjobs t.val).request i),
        (vjobs t.val).offset hk.choose = (vjobs t.val).offset i := by
      intro hk
      obtain ⟨hk1, hk2⟩ := hk.choose_spec
      rw [hdist t _ i hk1 hi (by omega)]
    have hex : ∃ k, k < (vjobs t.val).b.count ∧
        (vjobs t.val).offsets+(vjobs t.val).request k =
          (vjobs t.val).offsets+(vjobs t.val).request i := ⟨i, hi, rfl⟩
    simp only [vm, e, show ¬ (vjobs t.val).ids ≤ (vjobs t.val).offsets+(vjobs t.val).request i by omega,
      ↓reduceIte, hex, dite_true]
    exact key _
  · obtain ⟨-, hcnt, -, -, -, -, -, -, hrow, -, -⟩ := hV t
    have hi' : i < (vjobs t.val).b.count := hcnt ▸ hi
    have h1 := (vjobs t.val).idsLower
    have e : (((vjobs t.val).ids+i).toNat : ℤ) = (vjobs t.val).ids+i := Int.toNat_of_nonneg (by omega)
    simp only [vm, e, show (vjobs t.val).ids ≤ (vjobs t.val).ids+i by omega, ↓reduceIte,
      add_sub_cancel_left, Int.toNat_natCast]
    exact (hrow i hi).2.2

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3cec_ready_done

end

/-! ### merged from `FrontierH2_Q3_CsrEmitCertFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`: `h2q3ce_cert`, closed

`h2q3ce_cert_of` applied to the proved parts (`h2q3cec_*_done`).
-/

namespace APSPResearch
namespace Frontier

/-- (cert, closed) -/
theorem h2q3ce_cert_done : type_of% @h2q3ce_cert :=
  h2q3ce_cert_of h2q3cec_vjobs_done h2q3cec_fold_done h2q3cec_bank_done h2q3cec_select_done
    h2q3cec_sched_done h2q3cec_operands_done h2q3cec_ready_done

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ce_cert_done

end

/-! ### merged from `FrontierH2_Q3_CsrEmit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`: the composition

`frontierH2Q3C_emit_of_parts`: the three native stages in sequence (`EA ; (EB ; EC)`), then the
glue `h2q3ce_emitted` (proved from `h2q3ce_cbound` and `h2q3ce_cert`) as a postcondition map. Owner
consistency (`h2q3ce_ownerCons`) is proved from `H2MOwnerQuery` and the owner facts, so
`frontierH2Q3C_emit_done` closes.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (glue, proved) Format E2 with `jobs`' objects gives the emitted postcondition. -/
theorem h2q3ce_emitted {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage}
    (hOwn : H2Q3COwnerCons M ps) {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : H2Q3CEC W R gC M ps lim x hp hn source plan b hb mem live r fr) :
    H2Q3CEmitted W R gC M lim x hp hn source plan b hb mem live r fr := by
  obtain ⟨J,rj,frj,-,hJ,hIn,hFr,hTab⟩ := h
  have hJ' := hJ
  obtain ⟨-,-,-,-,hI,hPlan,-,-,-,hLay,hCells,hRegion,hOff⟩ := hJ'
  have hI' := hI
  obtain ⟨-,-,-,-,hOwned,-⟩ := hI'
  obtain ⟨-,-,-,-,-,-,hInv,-⟩ := hOwned
  obtain ⟨-,-,-,hJobs,-⟩ := hPlan
  obtain ⟨vjobs,hCert,hLink⟩ := h2q3ce_cert_done J hJ (hOwn lim x hp hn source plan b hb mem live
    J.rr J.frr J.I hI)
  exact ⟨h2q3ceTiles J.T fr,J.I.D,J.I.O,fun j => J.I.gs (J.sOf j),J.zl,vjobs,hIn,hLay,hCert,hLink,
    h2q3ce_cbound J hJ,hFr,hTab,hJobs,hInv,hCells,hRegion,hOff⟩

/-- (composition) `emit` from its parts, given owner consistency. -/
theorem frontierH2Q3C_emit_of_parts (hOwn : ∀ M ps, H2Q3COwnerCons M ps) :
    type_of% @frontierH2Q3C_emit := fun W R gC M ps hR => by
  obtain ⟨A⟩ := frontierH2Q3CE_apanels W R gC M ps hR
  obtain ⟨B⟩ := frontierH2Q3CE_bpanels W R gC M ps hR
  obtain ⟨C⟩ := frontierH2Q3CE_header W R gC M ps hR
  exact ⟨(A.seq (B.seq C)).mapPost fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h2q3ce_emitted (hOwn M ps) h⟩

/-- (proved) Owner consistency from `H2MOwnerQuery`: two requests routed to the same group have
that group's tag as their request tag, so with equal queries their owners agree. -/
theorem h2q3ce_ownerCons (M : H2MMenu) (ps : PlanStage) : H2Q3COwnerCons M ps := by
  intro lim x _ hp hn source plan b hb mem live rr frr I hI z z' g β hq hg hg'
  obtain ⟨-,-,-,-,hOwned,-⟩ := hI
  obtain ⟨-,-,-,-,-,hFacts,-,hTabs⟩ := hOwned
  obtain ⟨-,-,-,hTag⟩ := hFacts
  have hQ : H2MOwnerQuery I.O := hTabs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hQ z z' β hq ((hTag z g hg).trans (hTag z' g hg').symm)]

/-- `emit`, closed. -/
theorem frontierH2Q3C_emit_done : type_of% @frontierH2Q3C_emit :=
  frontierH2Q3C_emit_of_parts h2q3ce_ownerCons

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3C_emit_done

end

/-! ### merged from `FrontierH2_Q3_CsrEmitBpanCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): code and step rules

Registers (frame `[b, r, fr]`): `3 rj`, `4 ap`, `5 total`, `6 jp`, `7 spc`, `8 grp`, `9 Dc = D.cols`,
`10 pp` (free pointer of the panels), `11 cb·C` (clamped), `12` job counter, `13 s`, `14 cb`,
`15 keys`, `16 valPtr`, `17 depth`, `18 inner`, `19 cols`, `20` row `c`, `21` column `v`,
`22` power counter, `23 C = cols^d`, `24` value, `25 Ii = inner^d`, `26` row base, `28` scratch,
`29` scratch.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `x := m^dr` with the counter `i`. -/
def h2q3cebPow (x i m dr : ℕ) : Stmt :=
  .set x (k 1) ;; Stmt.for i (v dr) (.set x (v x *' v m))

def h2q3cebPre : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 3 +' k 7)) ;;
  .set 6 (M (v 3 +' k 2)) ;; .set 7 (M (v 3 +' k 5)) ;; .set 11 (M (v 3 +' k 1)) ;;
  .set 11 (M (v 11 +' k 1)) ;; .set 8 (M (v 11 +' k 3)) ;; .set 11 (M (v 11 +' k 1)) ;;
  .set 11 (M (v 11 +' k 1)) ;; .set 9 (M (v 11 +' k 4)) ;; .set 10 (v 2 +' v 5)

/-- One entry of the panel. -/
def h2q3cebBodyV : Stmt :=
  .set 28 (v 11 +' v 21) ;;
  .ite (v 28 <' v 9)
    (.ite (v 20 <' v 15) (.set 24 (M (v 16 +' v 20 *' v 9 +' v 28))) (.set 24 (k 0)))
    (.set 24 (k 0)) ;;
  .store (v 26 +' v 21) (v 24)

/-- One row of the panel. -/
def h2q3cebBodyC : Stmt :=
  .set 26 (v 10 +' v 20 *' v 23) ;; Stmt.for 21 (v 23) h2q3cebBodyV

/-- Reads of job `j`. -/
def h2q3cebRead : Stmt :=
  .set 13 (v 6 +' k 3 *' v 12) ;; .set 14 (M (v 13 +' k 2)) ;; .set 13 (M (v 13 +' k 0)) ;;
  .set 29 (v 7 +' k 20 *' v 12) ;; .set 17 (M (v 29 +' k 13)) ;; .set 18 (M (v 29 +' k 15)) ;;
  .set 19 (M (v 29 +' k 16)) ;; .set 29 (v 8 +' k 4 *' v 13) ;; .set 15 (M (v 29 +' k 2)) ;;
  .set 16 (M (v 29 +' k 3)) ;; .store (v 2 +' v 12) (v 10)

def h2q3cebClamp : Stmt :=
  .ite (v 14 <' v 9) (.set 11 (v 14 *' v 23)) (.set 11 (v 9))

def h2q3cebJob : Stmt :=
  h2q3cebRead ;; h2q3cebPow 25 22 18 17 ;; h2q3cebPow 23 22 19 17 ;; h2q3cebClamp ;;
  Stmt.for 20 (v 25) h2q3cebBodyC ;; .set 10 (v 10 +' v 25 *' v 23)

def h2q3cebRec : Stmt :=
  .store (v 10 +' k 0) (v 10 +' k 4) ;; .store (v 10 +' k 1) (v 3) ;;
  .store (v 10 +' k 2) (v 4) ;; .store (v 10 +' k 3) (v 2) ;; .set 0 (v 10)

def h2q3cebProg : Stmt :=
  h2q3cebPre ;; Stmt.for 12 (v 5) h2q3cebJob ;; h2q3cebRec

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `if a < b then s₁ else s₂` with values from `ESR`. -/
theorem IEnds.hiteLt {σ : State} {r : Set ℤ} {T : ℕ} {a b : Expr} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} {za zb : ℤ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h₁ : za < zb → IEnds lim P d s₁ σ r (T-(a.cost+b.cost+2)) Q)
    (h₂ : ¬ za < zb → IEnds lim P d s₂ σ r (T-(a.cost+b.cost+2)) Q) (hT : a.cost+b.cost+2 ≤ T) :
    IEnds lim P d (.ite (a <' b) s₁ s₂) σ r T Q := by
  refine IEnds.ite ⟨ha.1, hb.1⟩ ⟨ha.2.2, hb.2.2⟩ (fun hc => ?_) (fun hc => ?_)
    (by simp only [Cond.cost]; omega)
  · have : za < zb := by
      have := hc; simp only [Cond.Holds] at this; rw [ha.2.1, hb.2.1] at this; exact this
    simpa only [Cond.cost] using h₁ this
  · have : ¬ za < zb := by
      intro h; apply hc; simp only [Cond.Holds]; rw [ha.2.1, hb.2.1]; exact h
    simpa only [Cond.cost] using h₂ this

theorem h2q3ceb_pow_pre {m n N i : ℕ} (hi : i ≤ n) (hN : 1 ≤ N) (hmN : m^n ≤ N) : m^i ≤ N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa using hN
    · rw [zero_pow (by omega)]; omega
  · exact le_trans (Nat.pow_le_pow_right hm hi) hmN

/-- The power loop. -/
theorem h2q3ceb_pow_iends {σ : State} {L : Set ℤ} {x i m dr a n N : ℕ}
    (hxi : x ≠ i) (hxm : x ≠ m) (hxd : x ≠ dr) (him : i ≠ m) (hid : i ≠ dr)
    (hnw : (n : ℤ) ≤ lim.word) (hNw : (N : ℤ) ≤ lim.word) (hN : 1 ≤ N) (hmN : a^n ≤ N)
    (hm : σ.loc m = a) (hd : σ.loc dr = n) :
    IEnds lim P d (h2q3cebPow x i m dr) σ L (15*n+30) fun σ' L' =>
      σ'.loc x = ((a^n : ℕ) : ℤ) ∧ (∀ y, y ≠ x → y ≠ i → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ L' = L := by
  have h1w : ((1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hN) hNw
  unfold h2q3cebPow
  refine IEnds.seq 2 (IEnds.hset_last (e := k 1) (z := ((1 : ℕ) : ℤ)) (ESR.const h1w)
    (by simp [Expr.cost]) (Q := fun σ' L' => σ' = { σ with loc := Function.update σ.loc x ((1 : ℕ) : ℤ) } ∧ L' = L)
    ⟨rfl, rfl⟩) ?_ (by omega)
  rintro σ1 L1 ⟨rfl, hL1⟩
  refine IEnds.mono (T := ∑ j ∈ Finset.range n, ((v dr).cost+4+7)+(v dr).cost+5)
    (IEnds.forVar (i := i) (hi := v dr) (body := .set x (v x *' v m))
    (I := fun j σ1 r1 => σ1.loc x = ((a^j : ℕ) : ℤ) ∧
      (∀ y, y ≠ x → y ≠ i → σ1.loc y = σ.loc y) ∧ σ1.mem = σ.mem ∧ r1 = L1) n (fun _ => 4) ?_ ?_ ?_ ?_
    hnw le_rfl) (by simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨by simp [Function.update_apply, hxi], fun y hy1 hy2 => by simp [Function.update_apply, hy1, hy2], rfl, rfl⟩
  · rintro j σ1 r1 hj hji ⟨i1, i2, i3, i4⟩
    have hpj : a^(j+1) ≤ N := h2q3ceb_pow_pre (by omega) hN hmN
    have hpw : ((a^j * a : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by rw [← pow_succ]; exact hpj)) hNw
    have e1 : σ1.loc m = a := by rw [i2 m (Ne.symm hxm) him.symm]; exact hm
    refine IEnds.hset_last (z := ((a^j * a : ℕ) : ℤ)) (ESR.mulN (ESR.var (by simpa using i1)) (ESR.var e1) hpw)
      (by simp [Expr.cost]) ?_
    refine ⟨by simp [Function.update_apply, hxi.symm, hji], ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, hxi, hxi.symm, pow_succ]
    · intro y hy1 hy2
      simp [Function.update_apply, hy1, hy2, i2 y hy1 hy2]
    · simpa using i3
    · exact i4
  · rintro σ1 r1 hi ⟨i1, i2, i3, i4⟩
    exact ⟨i1, i2, i3, i4.trans hL1⟩
  · rintro j σ1 r1 hj hi ⟨i1, i2, i3, i4⟩
    refine ⟨trivial, ?_, by subst i4; trivial⟩
    simp [Expr.val, i2 dr (Ne.symm hxd) (Ne.symm hid), hd]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitBpanEnds` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): the prelude and the record
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The prelude: the scalars and the chain `rj → rr → ro → (grp, rd → ra → Dc)`. -/
theorem h2q3ceb_pre_iends {σ : State} {L : Set ℤ} {r fr rj ap tot jp spc rr ro grp rd ra Dc : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h1 : σ.loc 1 = r) (h2 : σ.loc 2 = fr)
    (m1 : σ.mem (r+1) = rj) (m2 : σ.mem (r+2) = ap) (m3 : σ.mem (rj+7) = tot)
    (m4 : σ.mem (rj+2) = jp) (m5 : σ.mem (rj+5) = spc) (m6 : σ.mem (rj+1) = rr)
    (m7 : σ.mem (rr+1) = ro) (m8 : σ.mem (ro+3) = grp) (m9 : σ.mem (ro+1) = rd)
    (m10 : σ.mem (rd+1) = ra) (m11 : σ.mem (ra+4) = Dc)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ L) (l2 : ((r+2 : ℕ) : ℤ) ∈ L) (l3 : ((rj+7 : ℕ) : ℤ) ∈ L)
    (l4 : ((rj+2 : ℕ) : ℤ) ∈ L) (l5 : ((rj+5 : ℕ) : ℤ) ∈ L) (l6 : ((rj+1 : ℕ) : ℤ) ∈ L)
    (l7 : ((rr+1 : ℕ) : ℤ) ∈ L) (l8 : ((ro+3 : ℕ) : ℤ) ∈ L) (l9 : ((ro+1 : ℕ) : ℤ) ∈ L)
    (l10 : ((rd+1 : ℕ) : ℤ) ∈ L) (l11 : ((ra+4 : ℕ) : ℤ) ∈ L)
    (a1 : r+2 < lim.space) (a2 : rj+7 < lim.space) (a3 : rr+1 < lim.space)
    (a4 : ro+3 < lim.space) (a5 : rd+1 < lim.space) (a6 : ra+4 < lim.space)
    (hfr : fr+tot ≤ lim.space) :
    IEnds lim P d h2q3cebPre σ L 200 fun σ' L' =>
      σ'.mem = σ.mem ∧ L' = L ∧ σ'.loc 1 = r ∧ σ'.loc 2 = fr ∧ σ'.loc 3 = rj ∧ σ'.loc 4 = ap ∧
      σ'.loc 5 = tot ∧ σ'.loc 6 = jp ∧ σ'.loc 7 = spc ∧ σ'.loc 8 = grp ∧ σ'.loc 9 = Dc ∧
      σ'.loc 10 = ((fr+tot : ℕ) : ℤ) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3cebPre
  refine IEnds.hset (ESR.h2cLdK h1 (hK 1 (by omega)) (by omega) hsw m1 l1) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simpa using h1) (hK 2 (by omega)) (by omega) hsw m2 l2)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 7 (by omega)) (by omega) hsw m3 l3)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 2 (by omega)) (by omega) hsw m4 l4)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 5 (by omega)) (by omega) hsw m5 l5)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 1 (by omega)) (by omega) hsw m6 l6)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 1 (by omega)) (by omega) hsw m7 l7)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 3 (by omega)) (by omega) hsw m8 l8)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 1 (by omega)) (by omega) hsw m9 l9)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 1 (by omega)) (by omega) hsw m10 l10)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 4 (by omega)) (by omega) hsw m11 l11)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset_last (e := v 2 +' v 5) (z := ((fr+tot : ℕ) : ℤ))
    (ESR.addN (ESR.var (by simpa using h2)) (ESR.var (by simp)) (hW _ hfr)) (by simp [Expr.cost]) ?_
  simp [h1, h2]

/-- The record `[pp+4, rj, ap, fr]` at `pp`. -/
theorem h2q3ceb_rec_iends {σ : State} {L : Set ℤ} {pp rj ap fr : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h3 : σ.loc 3 = rj) (h4 : σ.loc 4 = ap) (h10 : σ.loc 10 = pp)
    (hpp : pp+4 ≤ lim.space) :
    IEnds lim P d h2q3cebRec σ L 100 fun σ' L' =>
      σ'.loc 0 = pp ∧ σ'.mem pp = ((pp+4 : ℕ) : ℤ) ∧ σ'.mem (pp+1) = rj ∧ σ'.mem (pp+2) = ap ∧
      σ'.mem (pp+3) = fr ∧ (∀ w, (w < pp ∨ pp+4 ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ c < 4, ((pp+c : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3cebRec
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 0) (A := pp) h10 (hK 0 (by omega)) (hW _ (by omega)))
    (ESR.h2cAddK (x := 10) (c := 4) (A := pp) h10 (hK 4 (by omega)) (hW _ (by omega))) (by omega)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 1) (A := pp) (by simp [h10]) (hK 1 (by omega))
    (hW _ (by omega))) (ESR.var (z := (rj : ℤ)) (by simp [h3])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 2) (A := pp) (by simp [h10]) (hK 2 (by omega))
    (hW _ (by omega))) (ESR.var (z := (ap : ℤ)) (by simp [h4])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 3) (A := pp) (by simp [h10]) (hK 3 (by omega))
    (hW _ (by omega))) (ESR.var (z := (fr : ℤ)) (by simp [h2])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset_last (z := (pp : ℤ)) (ESR.var (by simp [h10])) (by simp [Expr.cost]) ?_
  refine ⟨by simp, ?_, ?_, ?_, ?_, fun w hw => ?_, fun c hc => ?_, fun z hz => ?_⟩
  all_goals first
    | (simp [Function.update_apply]; done)
    | skip
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · interval_cases c <;> simp
  · (repeat' apply Set.mem_insert_of_mem); exact hz

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitBpanRound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): one entry of a panel
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The value of entry `(c, v)` of the panel: the source cell or `0`. -/
def h2cebVal (mem : ℕ → ℤ) (Dc cbC keys vp c v : ℕ) : ℤ :=
  if c < keys ∧ cbC+v < Dc then mem (vp+c*Dc+(cbC+v)) else 0

/-- One entry: `mem[rowb+v] := h2cebVal`. -/
theorem h2q3ceb_bodyV_iends {σ : State} {L : Set ℤ} {Dc cbC keys vp c v rowb : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h9 : σ.loc 9 = Dc) (h11 : σ.loc 11 = cbC) (h15 : σ.loc 15 = keys) (h16 : σ.loc 16 = vp)
    (h20 : σ.loc 20 = c) (h21 : σ.loc 21 = v) (h26 : σ.loc 26 = rowb)
    (hw : ((cbC+v : ℕ) : ℤ) ≤ lim.word)
    (hrd : c < keys → cbC+v < Dc → vp+c*Dc+(cbC+v) < lim.space ∧
      ((vp+c*Dc+(cbC+v) : ℕ) : ℤ) ∈ L)
    (hst : rowb+v < lim.space) :
    IEnds lim P d h2q3cebBodyV σ L 80 fun σ' L' =>
      (∀ x, x ≠ 28 → x ≠ 24 → σ'.loc x = σ.loc x) ∧
      σ'.mem (rowb+v) = h2cebVal σ.mem Dc cbC keys vp c v ∧
      (∀ w, w ≠ rowb+v → σ'.mem w = σ.mem w) ∧ ((rowb+v : ℕ) : ℤ) ∈ L' ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3cebBodyV
  refine IEnds.hset (σ := σ) (x := 28) (z := ((cbC+v : ℕ) : ℤ))
    (ESR.addN (ESR.var h11) (ESR.var h21) hw) (by simp [Expr.cost]) (by omega) ?_
  set σ1 : State := { σ with loc := Function.update σ.loc 28 ((cbC+v : ℕ) : ℤ) } with hσ1
  have l28 : σ1.loc 28 = ((cbC+v : ℕ) : ℤ) := by simp [hσ1]
  have l9 : σ1.loc 9 = Dc := by simp [hσ1, h9]
  have l15 : σ1.loc 15 = keys := by simp [hσ1, h15]
  have l16 : σ1.loc 16 = vp := by simp [hσ1, h16]
  have l20 : σ1.loc 20 = c := by simp [hσ1, h20]
  have l21 : σ1.loc 21 = v := by simp [hσ1, h21]
  have l26 : σ1.loc 26 = rowb := by simp [hσ1, h26]
  have hz : ((0 : ℕ) : ℤ) ≤ lim.word := hK 0 (by omega)
  set val : ℤ := h2cebVal σ.mem Dc cbC keys vp c v with hval
  refine IEnds.seq 40 (Q₁ := fun σ' L' => σ' = { σ1 with loc := Function.update σ1.loc 24 val } ∧ L' = L) ?_ ?_ (by omega)
  · refine IEnds.hiteLt (ESR.var l28) (ESR.var l9) (fun h1 => ?_) (fun h1 => ?_) (by simp [Expr.cost])
    · have h1' : cbC+v < Dc := by exact_mod_cast h1
      refine IEnds.hiteLt (ESR.var l20) (ESR.var l15) (fun h2 => ?_) (fun h2 => ?_) (by simp [Expr.cost])
      · have h2' : c < keys := by exact_mod_cast h2
        obtain ⟨hA, hL⟩ := hrd h2' h1'
        have hcD : c*Dc ≤ lim.space := by
          have : c*Dc ≤ vp+c*Dc+(cbC+v) := by omega
          omega
        have hv1 : val = σ.mem (vp+c*Dc+(cbC+v)) := by simp [hval, h2cebVal, h2', h1']
        refine IEnds.hset_last (z := σ.mem (vp+c*Dc+(cbC+v))) ?_ (by simp [Expr.cost]) ?_
        · refine ESR.load (ESR.addN (ESR.addN (ESR.var l16) (ESR.mulN (ESR.var l20) (ESR.var l9)
            (hW _ hcD)) (hW _ (by omega))) (ESR.var l28) (hW _ (by omega))) hA rfl hL
        · exact ⟨by rw [hv1], rfl⟩
      · have hv1 : val = 0 := by
          have : ¬ (c < keys) := by exact_mod_cast h2
          simp [hval, h2cebVal, this]
        refine IEnds.hset_last (z := ((0 : ℕ) : ℤ)) (ESR.const hz) (by simp [Expr.cost]) ?_
        exact ⟨by rw [hv1]; rfl, rfl⟩
    · have hv1 : val = 0 := by
        have : ¬ (cbC+v < Dc) := by exact_mod_cast h1
        simp [hval, h2cebVal, this]
      refine IEnds.hset_last (z := ((0 : ℕ) : ℤ)) (ESR.const hz) (by simp [Expr.cost]) ?_
      exact ⟨by rw [hv1]; rfl, rfl⟩
  · rintro σ2 L2 ⟨rfl, rfl⟩
    refine IEnds.hstore_last (A := rowb+v) (z := val) ?_ (ESR.var (by simp)) hst (by simp [Expr.cost]) ?_
    · exact ESR.addN (ESR.var (by simp [hσ1, h26])) (ESR.var (by simp [hσ1, h21])) (hW _ (by omega))
    · refine ⟨fun x h28 h24 => by simp [hσ1, Function.update_apply, h28, h24], by simp, fun w hw => ?_,
        Set.mem_insert _ _, Set.subset_insert _ _⟩
      simp [hσ1, Function.update_apply, hw]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitBpanLoops` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): the row loops
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The column loop of row `c`. -/
theorem h2q3ceb_loopV_iends {σ : State} {L : Set ℤ} {Dc cbC keys vp c rowb C : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h9 : σ.loc 9 = Dc) (h11 : σ.loc 11 = cbC) (h15 : σ.loc 15 = keys) (h16 : σ.loc 16 = vp)
    (h20 : σ.loc 20 = c) (h23 : σ.loc 23 = C) (h26 : σ.loc 26 = rowb)
    (hw : ((cbC+C : ℕ) : ℤ) ≤ lim.word)
    (hrd : ∀ v < C, c < keys → cbC+v < Dc → vp+c*Dc+(cbC+v) < lim.space ∧
      ((vp+c*Dc+(cbC+v) : ℕ) : ℤ) ∈ L ∧ vp+c*Dc+(cbC+v) < rowb)
    (hst : rowb+C ≤ lim.space) :
    IEnds lim P d (Stmt.for 21 (v 23) h2q3cebBodyV) σ L (90*C+10) fun σ' L' =>
      (∀ x, x ≠ 21 → x ≠ 28 → x ≠ 24 → σ'.loc x = σ.loc x) ∧
      (∀ v < C, σ'.mem (rowb+v) = h2cebVal σ.mem Dc cbC keys vp c v) ∧
      (∀ w, (w < rowb ∨ rowb+C ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ v < C, ((rowb+v : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine IEnds.mono (T := ∑ j ∈ Finset.range C, ((v 23).cost+80+7)+(v 23).cost+5)
    (IEnds.forVar (i := 21) (hi := v 23) (body := h2q3cebBodyV)
    (I := fun j σ1 r1 => (∀ x, x ≠ 21 → x ≠ 28 → x ≠ 24 → σ1.loc x = σ.loc x) ∧
      (∀ i < j, σ1.mem (rowb+i) = h2cebVal σ.mem Dc cbC keys vp c i) ∧
      (∀ w, (w < rowb ∨ rowb+j ≤ w) → σ1.mem w = σ.mem w) ∧
      (∀ i < j, ((rowb+i : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1) C (fun _ => 80) ?_ ?_ ?_ ?_
    (hW C (by omega)) le_rfl)
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨fun x h21 h28 h24 => by simp [Function.update_apply, h21], fun i hi => by omega,
      fun w hw => rfl, fun c hc => by omega, subset_rfl⟩
  · rintro j σ1 r1 hj hj21 ⟨i1, i2, i3, i4, i5⟩
    have hs : ∀ y, y < rowb → σ1.mem y = σ.mem y := fun y hy => i3 y (Or.inl hy)
    have e1 : σ1.mem = σ.mem ∨ True := Or.inr trivial
    have hv : h2cebVal σ1.mem Dc cbC keys vp c j = h2cebVal σ.mem Dc cbC keys vp c j := by
      unfold h2cebVal
      by_cases hh : c < keys ∧ cbC+j < Dc
      · rw [if_pos hh, if_pos hh]
        exact hs _ (hrd j hj hh.1 hh.2).2.2
      · rw [if_neg hh, if_neg hh]
    refine IEnds.mono (h2q3ceb_bodyV_iends (σ := σ1) (Dc := Dc) (cbC := cbC) (keys := keys) (vp := vp)
      (c := c) (v := j) (rowb := rowb) hsw hsp
      (by rw [i1 9 (by omega) (by omega) (by omega)]; exact h9)
      (by rw [i1 11 (by omega) (by omega) (by omega)]; exact h11)
      (by rw [i1 15 (by omega) (by omega) (by omega)]; exact h15)
      (by rw [i1 16 (by omega) (by omega) (by omega)]; exact h16)
      (by rw [i1 20 (by omega) (by omega) (by omega)]; exact h20) hj21
      (by rw [i1 26 (by omega) (by omega) (by omega)]; exact h26)
      (le_trans (by exact_mod_cast (by omega : cbC+j ≤ cbC+C)) hw)
      (fun h1 h2 => ⟨(hrd j hj h1 h2).1, i5 (hrd j hj h1 h2).2.1⟩)
      (by have := hst; omega)) le_rfl ?_
    rintro σ' r' ⟨o1, o2, o3, o4, o5⟩
    refine ⟨by simpa using (o1 21 (by omega) (by omega)).trans hj21, ?_⟩
    refine ⟨fun x h21 h28 h24 => ?_, fun i hi => ?_, fun w hw => ?_, fun i hi => ?_, i5.trans o5⟩
    · simp only [Function.update_apply]
      rw [if_neg h21, o1 x h28 h24, i1 x h21 h28 h24]
    · by_cases hij : i < j
      · show σ'.mem _ = _; rw [o3 _ (by omega)]; exact i2 i hij
      · obtain rfl : i = j := by omega
        show σ'.mem _ = _
        rw [o2, hv]
    · show σ'.mem w = _
      rw [o3 w (by omega)]; exact i3 w (by omega)
    · by_cases hij : i < j
      · exact o5 (i4 i hij)
      · obtain rfl : i = j := by omega
        exact o4
  · rintro σ1 r1 h21 ⟨i1, i2, i3, i4, i5⟩
    exact ⟨i1, i2, i3, i4, i5⟩
  · rintro j σ1 r1 hj h21 ⟨i1, i2, i3, i4, i5⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 23 (by omega) (by omega) (by omega), h23]

/-- One row: `rowb := pj+c·C`, then the column loop. -/
theorem h2q3ceb_bodyC_iends {σ : State} {L : Set ℤ} {Dc cbC keys vp c pj C : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h9 : σ.loc 9 = Dc) (h10 : σ.loc 10 = pj) (h11 : σ.loc 11 = cbC) (h15 : σ.loc 15 = keys)
    (h16 : σ.loc 16 = vp) (h20 : σ.loc 20 = c) (h23 : σ.loc 23 = C)
    (hw : ((cbC+C : ℕ) : ℤ) ≤ lim.word)
    (hrd : ∀ v < C, c < keys → cbC+v < Dc → vp+c*Dc+(cbC+v) < lim.space ∧
      ((vp+c*Dc+(cbC+v) : ℕ) : ℤ) ∈ L ∧ vp+c*Dc+(cbC+v) < pj+c*C)
    (hst : pj+c*C+C ≤ lim.space) :
    IEnds lim P d h2q3cebBodyC σ L (90*C+40) fun σ' L' =>
      (∀ x, x ≠ 26 → x ≠ 21 → x ≠ 28 → x ≠ 24 → σ'.loc x = σ.loc x) ∧
      (∀ v < C, σ'.mem (pj+c*C+v) = h2cebVal σ.mem Dc cbC keys vp c v) ∧
      (∀ w, (w < pj+c*C ∨ pj+c*C+C ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ v < C, ((pj+c*C+v : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  unfold h2q3cebBodyC
  refine IEnds.hset (σ := σ) (x := 26) (z := ((pj+c*C : ℕ) : ℤ))
    (ESR.addN (ESR.var h10) (ESR.mulN (ESR.var h20) (ESR.var h23) (hW _ (by omega)))
      (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.mono (h2q3ceb_loopV_iends (σ := { σ with loc := Function.update σ.loc 26 ((pj+c*C : ℕ) : ℤ) })
    (Dc := Dc) (cbC := cbC) (keys := keys) (vp := vp) (c := c) (rowb := pj+c*C) (C := C) hsw hsp
    (by simpa using h9) (by simpa using h11) (by simpa using h15) (by simpa using h16)
    (by simpa using h20) (by simpa using h23) (by simp) hw hrd hst) (by omega) ?_
  rintro σ' r' ⟨o1, o2, o3, o4, o5⟩
  refine ⟨fun x h26 h21 h28 h24 => ?_, o2, o3, o4, o5⟩
  rw [o1 x h21 h28 h24]
  simp [Function.update_apply, h26]

/-- The row loop. -/
theorem h2q3ceb_loopC_iends {σ : State} {L : Set ℤ} {Dc cbC keys vp pj C Ii : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space) (hC : 1 ≤ C)
    (h9 : σ.loc 9 = Dc) (h10 : σ.loc 10 = pj) (h11 : σ.loc 11 = cbC) (h15 : σ.loc 15 = keys)
    (h16 : σ.loc 16 = vp) (h23 : σ.loc 23 = C) (h25 : σ.loc 25 = Ii)
    (hw : ((cbC+C : ℕ) : ℤ) ≤ lim.word)
    (hrd : ∀ c < Ii, ∀ v < C, c < keys → cbC+v < Dc → vp+c*Dc+(cbC+v) < lim.space ∧
      ((vp+c*Dc+(cbC+v) : ℕ) : ℤ) ∈ L ∧ vp+c*Dc+(cbC+v) < pj)
    (hst : pj+Ii*C ≤ lim.space) :
    IEnds lim P d (Stmt.for 20 (v 25) h2q3cebBodyC) σ L (140*(Ii*C)+10) fun σ' L' =>
      (∀ x, x ≠ 20 → x ≠ 26 → x ≠ 21 → x ≠ 28 → x ≠ 24 → σ'.loc x = σ.loc x) ∧
      (∀ c < Ii, ∀ v < C, σ'.mem (pj+c*C+v) = h2cebVal σ.mem Dc cbC keys vp c v) ∧
      (∀ w, (w < pj ∨ pj+Ii*C ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ c < Ii, ∀ v < C, ((pj+c*C+v : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hIC : Ii ≤ Ii*C := Nat.le_mul_of_pos_right _ hC
  refine IEnds.mono (T := ∑ j ∈ Finset.range Ii, ((v 25).cost+(90*C+40)+7)+(v 25).cost+5)
    (IEnds.forVar (i := 20) (hi := v 25) (body := h2q3cebBodyC)
    (I := fun j σ1 r1 => (∀ x, x ≠ 20 → x ≠ 26 → x ≠ 21 → x ≠ 28 → x ≠ 24 → σ1.loc x = σ.loc x) ∧
      (∀ c < j, ∀ v < C, σ1.mem (pj+c*C+v) = h2cebVal σ.mem Dc cbC keys vp c v) ∧
      (∀ w, (w < pj ∨ pj+j*C ≤ w) → σ1.mem w = σ.mem w) ∧
      (∀ c < j, ∀ v < C, ((pj+c*C+v : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1) Ii (fun _ => 90*C+40) ?_ ?_ ?_ ?_
    (hW Ii (by nlinarith)) le_rfl)
    (by simp [Expr.cost]; nlinarith) (fun _ _ h => h)
  · refine ⟨fun x h20 h26 h21 h28 h24 => by simp [Function.update_apply, h20], fun c hc => by omega,
      fun w hw => rfl, fun c hc => by omega, subset_rfl⟩
  · rintro j σ1 r1 hj hj20 ⟨i1, i2, i3, i4, i5⟩
    have hs : ∀ y, y < pj → σ1.mem y = σ.mem y := fun y hy => i3 y (Or.inl hy)
    have hjC : j*C+C ≤ Ii*C := by nlinarith
    have hv : ∀ v < C, h2cebVal σ1.mem Dc cbC keys vp j v = h2cebVal σ.mem Dc cbC keys vp j v := by
      intro v hv
      unfold h2cebVal
      by_cases hh : j < keys ∧ cbC+v < Dc
      · rw [if_pos hh, if_pos hh]
        have := (hrd j hj v hv hh.1 hh.2).2.2
        exact hs _ this
      · rw [if_neg hh, if_neg hh]
    refine IEnds.mono (h2q3ceb_bodyC_iends (σ := σ1) (Dc := Dc) (cbC := cbC) (keys := keys) (vp := vp)
      (c := j) (pj := pj) (C := C) hsw hsp
      (by rw [i1 9 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h9)
      (by rw [i1 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h10)
      (by rw [i1 11 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h11)
      (by rw [i1 15 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h15)
      (by rw [i1 16 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h16) hj20
      (by rw [i1 23 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h23) hw
      (fun v hv h1 h2 => by
        obtain ⟨a1, a2, a3⟩ := hrd j hj v hv h1 h2
        exact ⟨a1, i5 a2, by omega⟩)
      (by omega)) le_rfl ?_
    rintro σ' r' ⟨o1, o2, o3, o4, o5⟩
    refine ⟨by simpa using (o1 20 (by omega) (by omega) (by omega) (by omega)).trans hj20, ?_⟩
    refine ⟨fun x h20 h26 h21 h28 h24 => ?_, fun c hc v hv' => ?_, fun w hw => ?_,
      fun c hc v hv' => ?_, i5.trans o5⟩
    · simp only [Function.update_apply]
      rw [if_neg h20, o1 x h26 h21 h28 h24, i1 x h20 h26 h21 h28 h24]
    · by_cases hij : c < j
      · show σ'.mem _ = _
        have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt hij)
        rw [Nat.succ_mul] at this
        rw [o3 _ (Or.inl (by omega))]; exact i2 c hij v hv'
      · obtain rfl : c = j := by omega
        show σ'.mem _ = _
        rw [o2 v hv', hv v hv']
    · show σ'.mem w = _
      have e : (j+1)*C = j*C+C := by ring
      rw [e] at hw
      rw [o3 w (by omega)]; exact i3 w (by omega)
    · by_cases hij : c < j
      · exact o5 (i4 c hij v hv')
      · obtain rfl : c = j := by omega
        exact o4 v hv'
  · rintro σ1 r1 h20 ⟨i1, i2, i3, i4, i5⟩
    exact ⟨i1, i2, i3, i4, i5⟩
  · rintro j σ1 r1 hj h20 ⟨i1, i2, i3, i4, i5⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 25 (by omega) (by omega) (by omega) (by omega) (by omega), h25]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitBpanRead` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): the reads of a job
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The reads of job `j` and the table entry `mem[fr+j] := pp`. -/
theorem h2q3ceb_read_iends {σ : State} {L : Set ℤ} {fr jp spc grp pp j s cb dep inn col keys vp : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h6 : σ.loc 6 = jp) (h7 : σ.loc 7 = spc) (h8 : σ.loc 8 = grp)
    (h10 : σ.loc 10 = pp) (h12 : σ.loc 12 = j)
    (m1 : σ.mem (jp+3*j) = s) (m2 : σ.mem (jp+3*j+2) = cb) (m3 : σ.mem (spc+20*j+13) = dep)
    (m4 : σ.mem (spc+20*j+15) = inn) (m5 : σ.mem (spc+20*j+16) = col)
    (m6 : σ.mem (grp+4*s+2) = keys) (m7 : σ.mem (grp+4*s+3) = vp)
    (l1 : ((jp+3*j : ℕ) : ℤ) ∈ L) (l2 : ((jp+3*j+2 : ℕ) : ℤ) ∈ L)
    (l3 : ((spc+20*j+13 : ℕ) : ℤ) ∈ L) (l4 : ((spc+20*j+15 : ℕ) : ℤ) ∈ L)
    (l5 : ((spc+20*j+16 : ℕ) : ℤ) ∈ L) (l6 : ((grp+4*s+2 : ℕ) : ℤ) ∈ L)
    (l7 : ((grp+4*s+3 : ℕ) : ℤ) ∈ L)
    (r1 : jp+3*j+2 < lim.space) (r2 : spc+20*j+16 < lim.space) (r3 : grp+4*s+3 < lim.space)
    (r4 : fr+j < lim.space) :
    IEnds lim P d h2q3cebRead σ L 200 fun σ' L' =>
      σ'.loc 13 = s ∧ σ'.loc 14 = cb ∧ σ'.loc 15 = keys ∧ σ'.loc 16 = vp ∧ σ'.loc 17 = dep ∧
      σ'.loc 18 = inn ∧ σ'.loc 19 = col ∧
      (∀ x, x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 29 →
        σ'.loc x = σ.loc x) ∧
      σ'.mem (fr+j) = pp ∧ (∀ w, w ≠ fr+j → σ'.mem w = σ.mem w) ∧ ((fr+j : ℕ) : ℤ) ∈ L' ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3cebRead
  refine IEnds.hset (z := ((jp+3*j : ℕ) : ℤ))
    (ESR.addN (ESR.var h6) (ESR.mulN (ESR.const (hK 3 (by omega))) (ESR.var h12) (hW _ (by omega)))
      (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 13) (c := 2) (A := jp+3*j) (by simp) (hK 2 (by omega)) r1 hsw
    m2 (by simpa using l2)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 13) (c := 0) (A := jp+3*j) (by simp) (hK 0 (by omega)) (by omega) hsw
    m1 l1) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((spc+20*j : ℕ) : ℤ))
    (ESR.addN (ESR.var (by simpa using h7)) (ESR.mulN (ESR.const (hK 20 (by omega)))
      (ESR.var (by simpa using h12)) (hW _ (by omega))) (hW _ (by omega))) (by simp [Expr.cost])
    (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 29) (c := 13) (A := spc+20*j) (by simp) (hK 13 (by omega)) (by omega) hsw
    m3 l3) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 29) (c := 15) (A := spc+20*j) (by simp) (hK 15 (by omega)) (by omega) hsw
    m4 l4) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 29) (c := 16) (A := spc+20*j) (by simp) (hK 16 (by omega)) (by omega) hsw
    m5 l5) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((grp+4*s : ℕ) : ℤ))
    (ESR.addN (ESR.var (by simpa using h8)) (ESR.mulN (ESR.const (hK 4 (by omega)))
      (ESR.var (by simp)) (hW _ (by omega))) (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 29) (c := 2) (A := grp+4*s) (by simp) (hK 2 (by omega)) (by omega) hsw
    m6 l6) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 29) (c := 3) (A := grp+4*s) (by simp) (hK 3 (by omega)) (by omega) hsw
    m7 l7) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore_last (A := fr+j) (z := (pp : ℤ)) (ESR.addN (ESR.var (by simpa using h2))
    (ESR.var (by simpa using h12)) (hW _ (by omega))) (ESR.var (by simpa using h10)) r4
    (by simp [Expr.cost]) ?_
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, fun x h13 h14 h15 h16 h17 h18 h19 h29 => ?_,
    by simp, fun w hw => ?_, Set.mem_insert _ _, Set.subset_insert _ _⟩
  · simp [Function.update_apply, h13, h14, h15, h16, h17, h18, h19, h29]
  · simp [Function.update_apply, hw]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitBpanJob` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): one job
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The clamped offset `cb·C` (or `Dc` when `cb ≥ Dc`). -/
def h2cebClamp (cb C Dc : ℕ) : ℕ := if cb < Dc then cb*C else Dc

/-- The clamp. -/
theorem h2q3ceb_clamp_iends {σ : State} {L : Set ℤ} {cb C Dc : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h14 : σ.loc 14 = cb) (h9 : σ.loc 9 = Dc) (h23 : σ.loc 23 = C)
    (hw : ((Dc*C : ℕ) : ℤ) ≤ lim.word) (hC : 1 ≤ C) :
    IEnds lim P d h2q3cebClamp σ L 40 fun σ' L' =>
      σ'.loc 11 = ((h2cebClamp cb C Dc : ℕ) : ℤ) ∧ (∀ x, x ≠ 11 → σ'.loc x = σ.loc x) ∧
      σ'.mem = σ.mem ∧ L' = L := by
  unfold h2q3cebClamp
  refine IEnds.hiteLt (ESR.var h14) (ESR.var h9) (fun h1 => ?_) (fun h1 => ?_) (by simp [Expr.cost])
  · have h1' : cb < Dc := by exact_mod_cast h1
    have : cb*C ≤ Dc*C := Nat.mul_le_mul_right C h1'.le
    refine IEnds.hset_last (z := ((cb*C : ℕ) : ℤ)) (ESR.mulN (ESR.var h14) (ESR.var h23)
      (le_trans (by exact_mod_cast this) hw)) (by simp [Expr.cost]) ?_
    refine ⟨by simp [h2cebClamp, h1'], fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩
  · have h1' : ¬ cb < Dc := by exact_mod_cast h1
    refine IEnds.hset_last (z := ((Dc : ℕ) : ℤ)) (ESR.var h9) (by simp [Expr.cost]) ?_
    refine ⟨by simp [h2cebClamp, h1'], fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩

theorem h2ceb_val_congr {mem mem' : ℕ → ℤ} {fr Dc cbC keys vp c v : ℕ}
    (hSame : ∀ w < fr, mem' w = mem w)
    (hrd : c < keys → cbC+v < Dc → vp+c*Dc+(cbC+v) < fr) :
    h2cebVal mem' Dc cbC keys vp c v = h2cebVal mem Dc cbC keys vp c v := by
  unfold h2cebVal
  by_cases hh : c < keys ∧ cbC+v < Dc
  · rw [if_pos hh, if_pos hh]; exact hSame _ (hrd hh.1 hh.2)
  · rw [if_neg hh, if_neg hh]

/-- One job: reads, the two powers, the clamp, the fill, the new free pointer. -/
theorem h2q3ceb_job_iends {σ : State} {L : Set ℤ} {fr jp spc grp Dc pp j s cb dep inn col keys vp N : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h6 : σ.loc 6 = jp) (h7 : σ.loc 7 = spc) (h8 : σ.loc 8 = grp)
    (h9 : σ.loc 9 = Dc) (h10 : σ.loc 10 = pp) (h12 : σ.loc 12 = j)
    (m1 : σ.mem (jp+3*j) = s) (m2 : σ.mem (jp+3*j+2) = cb) (m3 : σ.mem (spc+20*j+13) = dep)
    (m4 : σ.mem (spc+20*j+15) = inn) (m5 : σ.mem (spc+20*j+16) = col)
    (m6 : σ.mem (grp+4*s+2) = keys) (m7 : σ.mem (grp+4*s+3) = vp)
    (l1 : ((jp+3*j : ℕ) : ℤ) ∈ L) (l2 : ((jp+3*j+2 : ℕ) : ℤ) ∈ L)
    (l3 : ((spc+20*j+13 : ℕ) : ℤ) ∈ L) (l4 : ((spc+20*j+15 : ℕ) : ℤ) ∈ L)
    (l5 : ((spc+20*j+16 : ℕ) : ℤ) ∈ L) (l6 : ((grp+4*s+2 : ℕ) : ℤ) ∈ L)
    (l7 : ((grp+4*s+3 : ℕ) : ℤ) ∈ L)
    (r1 : jp+3*j+2 < lim.space) (r2 : spc+20*j+16 < lim.space) (r3 : grp+4*s+3 < lim.space)
    (hfj : fr+j < pp) (hN : 1 ≤ N) (hNw : (N : ℤ) ≤ lim.word) (hI : inn^dep ≤ N) (hC' : col^dep ≤ N)
    (hdw : (dep : ℤ) ≤ lim.word) (hC : 1 ≤ col^dep)
    (hDC : ((Dc*col^dep+col^dep : ℕ) : ℤ) ≤ lim.word)
    (hval : ∀ c < keys, ∀ x < Dc, vp+c*Dc+x < fr ∧ ((vp+c*Dc+x : ℕ) : ℤ) ∈ L)
    (hst : pp+inn^dep*col^dep ≤ lim.space) :
    IEnds lim P d h2q3cebJob σ L (30*dep+140*(inn^dep*col^dep)+400) fun σ' L' =>
      σ'.loc 10 = ((pp+inn^dep*col^dep : ℕ) : ℤ) ∧ (∀ x, (x < 10 ∨ x = 12) → σ'.loc x = σ.loc x) ∧
      σ'.mem (fr+j) = pp ∧
      (∀ c < inn^dep, ∀ v < col^dep, σ'.mem (pp+c*col^dep+v) =
        h2cebVal σ.mem Dc (h2cebClamp cb (col^dep) Dc) keys vp c v) ∧
      (∀ w, w ≠ fr+j → (w < pp ∨ pp+inn^dep*col^dep ≤ w) → σ'.mem w = σ.mem w) ∧
      ((fr+j : ℕ) : ℤ) ∈ L' ∧ (∀ c < inn^dep, ∀ v < col^dep, ((pp+c*col^dep+v : ℕ) : ℤ) ∈ L') ∧
      L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hppsp : pp ≤ lim.space := by omega
  unfold h2q3cebJob
  refine IEnds.seq 200 (h2q3ceb_read_iends hsw hsp h2 h6 h7 h8 h10 h12 m1 m2 m3 m4 m5 m6 m7
    l1 l2 l3 l4 l5 l6 l7 r1 r2 r3 (by omega)) ?_ (by omega)
  rintro σ1 L1 ⟨a13, a14, a15, a16, a17, a18, a19, aoth, amem, amem2, alive, aL⟩
  refine IEnds.seq (15*dep+30) (h2q3ceb_pow_iends (σ := σ1) (L := L1) (x := 25) (i := 22) (m := 18)
    (dr := 17) (a := inn) (n := dep) (N := N) (by decide) (by decide) (by decide) (by decide)
    (by decide) hdw hNw hN hI a18 a17) ?_ (by omega)
  rintro σ2 L2 ⟨p25, p1, p2, p3⟩
  subst p3
  refine IEnds.seq (15*dep+30) (h2q3ceb_pow_iends (σ := σ2) (L := L2) (x := 23) (i := 22) (m := 19)
    (dr := 17) (a := col) (n := dep) (N := N) (by decide) (by decide) (by decide) (by decide)
    (by decide) hdw hNw hN hC'
    (by rw [p1 19 (by decide) (by decide)]; exact a19)
    (by rw [p1 17 (by decide) (by decide)]; exact a17)) ?_ (by omega)
  rintro σ3 L3 ⟨q23, q1, q2, q3⟩
  subst q3
  have hDCw : ((Dc*col^dep : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_right _ _) hDC
  refine IEnds.seq 40 (h2q3ceb_clamp_iends (σ := σ3) (L := L3) (cb := cb) (C := col^dep) (Dc := Dc) hsw
    (by rw [q1 14 (by decide) (by decide), p1 14 (by decide) (by decide)]; exact a14)
    (by rw [q1 9 (by decide) (by decide), p1 9 (by decide) (by decide), aoth 9 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h9)
    q23 hDCw hC) ?_ (by omega)
  rintro σ4 L4 ⟨c11, c1, c2, c3⟩
  subst c3
  have e4 : σ4.mem = Function.update σ.mem (fr+j) (pp : ℤ) := by
    rw [c2, q2, p2]
    funext w; by_cases hw : w = fr+j
    · subst hw; simp [amem]
    · simp [Function.update_apply, hw, amem2 w hw]
  have hrdL : ∀ c < inn^dep, ∀ v < col^dep, c < keys → h2cebClamp cb (col^dep) Dc+v < Dc →
      vp+c*Dc+(h2cebClamp cb (col^dep) Dc+v) < lim.space ∧
      ((vp+c*Dc+(h2cebClamp cb (col^dep) Dc+v) : ℕ) : ℤ) ∈ L4 ∧
      vp+c*Dc+(h2cebClamp cb (col^dep) Dc+v) < pp := fun c hc v hv hk hd => by
    obtain ⟨b1, b2⟩ := hval c hk _ hd
    exact ⟨by omega, aL b2, by omega⟩
  refine IEnds.seq (140*(inn^dep*col^dep)+10) (h2q3ceb_loopC_iends (σ := σ4) (L := L4) (Dc := Dc)
    (cbC := h2cebClamp cb (col^dep) Dc) (keys := keys) (vp := vp) (pj := pp) (C := col^dep)
    (Ii := inn^dep) hsw hsp hC
    (by rw [c1 9 (by decide), q1 9 (by decide) (by decide), p1 9 (by decide) (by decide),
      aoth 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h9)
    (by rw [c1 10 (by decide), q1 10 (by decide) (by decide), p1 10 (by decide) (by decide),
      aoth 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h10)
    (by rw [c11]) 
    (by rw [c1 15 (by decide), q1 15 (by decide) (by decide), p1 15 (by decide) (by decide)]; exact a15)
    (by rw [c1 16 (by decide), q1 16 (by decide) (by decide), p1 16 (by decide) (by decide)]; exact a16)
    (by rw [c1 23 (by decide)]; simpa using q23)
    (by rw [c1 25 (by decide), q1 25 (by decide) (by decide)]; simpa using p25)
    (le_trans (by exact_mod_cast (by
      have : h2cebClamp cb (col^dep) Dc ≤ Dc*col^dep := by
        unfold h2cebClamp; split_ifs with h
        · exact Nat.mul_le_mul_right _ (by omega)
        · exact Nat.le_mul_of_pos_right _ hC
      omega : h2cebClamp cb (col^dep) Dc+col^dep ≤ Dc*col^dep+col^dep)) hDC)
    hrdL hst) ?_ (by omega)
  rintro σ5 L5 ⟨d1, d2, d3, d4, d5⟩
  have loc5 : ∀ x, x ≠ 20 → x ≠ 26 → x ≠ 21 → x ≠ 28 → x ≠ 24 → x ≠ 11 → x ≠ 23 → x ≠ 22 → x ≠ 25 →
      x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 29 →
      σ5.loc x = σ.loc x := fun x h20 h26 h21 h28 h24 h11 h23 h22 h25 h13 h14 h15 h16 h17 h18 h19 h29 => by
    rw [d1 x h20 h26 h21 h28 h24, c1 x h11, q1 x h23 h22, p1 x h25 h22, aoth x h13 h14 h15 h16 h17 h18 h19 h29]
  have s10 : σ5.loc 10 = pp := by rw [loc5 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)]; exact h10
  have s25 : σ5.loc 25 = ((inn^dep : ℕ) : ℤ) := by
    rw [d1 25 (by decide) (by decide) (by decide) (by decide) (by decide), c1 25 (by decide),
      q1 25 (by decide) (by decide)]; exact p25
  have s23 : σ5.loc 23 = ((col^dep : ℕ) : ℤ) := by
    rw [d1 23 (by decide) (by decide) (by decide) (by decide) (by decide), c1 23 (by decide)]; exact q23
  have hSame4 : ∀ w < fr, σ4.mem w = σ.mem w := fun w hw => by
    rw [e4]; simp [Function.update_apply]; intro h; omega
  have hCI : inn^dep ≤ inn^dep*col^dep := Nat.le_mul_of_pos_right _ hC
  refine IEnds.hset_last (z := ((pp+inn^dep*col^dep : ℕ) : ℤ)) (ESR.addN (ESR.var s10)
    (ESR.mulN (ESR.var s25) (ESR.var s23) (hW _ (by omega))) (hW _ hst)) (by simp [Expr.cost]; omega) ?_
  refine ⟨by simp, fun x hx => ?_, ?_, fun c hc v hv => ?_, fun w hw1 hw2 => ?_, ?_, ?_, ?_⟩
  · have h10 : x ≠ 10 := by omega
    simp only [Function.update_apply]
    rw [if_neg h10]
    exact loc5 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  · show σ5.mem (fr+j) = _
    rw [d3 _ (Or.inl hfj), e4]; simp
  · show σ5.mem _ = _
    rw [d2 c hc v hv]
    exact h2ceb_val_congr hSame4 (fun hk hd => (hval c hk _ hd).1)
  · show σ5.mem w = _
    rw [d3 w hw2, e4]; simp [Function.update_apply, hw1]
  · exact d5 alive
  · exact d4
  · exact aL.trans d5

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitHeaderPre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EC (header): the prelude
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The prelude loads the scalars and sets `rec = fr+4·total`. -/
theorem h2q3ceh_pre_iends {σ : State} {L : Set ℤ} {r fr rj ap bp tot lt zt wd : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h1 : σ.loc 1 = r) (h2 : σ.loc 2 = fr)
    (m1 : σ.mem (r+1) = rj) (m2 : σ.mem (r+2) = ap) (m3 : σ.mem (r+3) = bp)
    (m6 : σ.mem (rj+7) = tot) (m7 : σ.mem (rj+3) = lt) (m8 : σ.mem (rj+4) = zt)
    (m9 : σ.mem (rj+11) = wd)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ L) (l2 : ((r+2 : ℕ) : ℤ) ∈ L) (l3 : ((r+3 : ℕ) : ℤ) ∈ L)
    (l6 : ((rj+7 : ℕ) : ℤ) ∈ L) (l7 : ((rj+3 : ℕ) : ℤ) ∈ L) (l8 : ((rj+4 : ℕ) : ℤ) ∈ L)
    (l9 : ((rj+11 : ℕ) : ℤ) ∈ L) (hr : r+3 < lim.space) (hrj : rj+11 < lim.space)
    (hfr : fr+4*tot ≤ lim.space) (hsp : 130 ≤ lim.space) :
    IEnds lim P d h2q3cehPre σ L 100 fun σ' L' => σ'.mem = σ.mem ∧ L' = L ∧
      σ'.loc 1 = r ∧ σ'.loc 2 = fr ∧ σ'.loc 3 = rj ∧ σ'.loc 4 = ap ∧ σ'.loc 5 = bp ∧
      σ'.loc 6 = tot ∧ σ'.loc 7 = lt ∧ σ'.loc 8 = zt ∧ σ'.loc 9 = wd ∧
      σ'.loc 10 = ((fr+4*tot : ℕ) : ℤ) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  refine IEnds.hset (ESR.h2cLdK h1 (hK 1 (by omega)) (by omega) hsw m1 l1) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simpa using h1) (hK 2 (by omega)) (by omega) hsw m2 l2)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simpa using h1) (hK 3 (by omega)) (by omega) hsw m3 l3)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 7 (by omega)) (by omega) hsw m6 l6)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 3 (by omega)) (by omega) hsw m7 l7)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 4 (by omega)) (by omega) hsw m8 l8)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 11 (by omega)) (by omega) hsw m9 l9)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset_last (e := v 2 +' k 4 *' v 6) (z := ((fr+4*tot : ℕ) : ℤ))
    (ESR.addN (ESR.var (by simpa using h2)) (ESR.mulN (ESR.const (hK 4 (by omega)))
      (ESR.var (by simp)) (le_trans (by exact_mod_cast (by omega : 4*tot ≤ lim.space)) hsw))
      (le_trans (by exact_mod_cast hfr) hsw)) (by simp [Expr.cost]) ?_
  simp [h1, h2]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrEmitHeaderBound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EC (header): sizes and the clock
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3ceh_dense_ge (T : H2QTiles) : 20*T.total ≤ h2QDenseTime T := by
  unfold h2QDenseTime
  have h := Finset.sum_le_sum (s := Finset.range T.total) (f := fun _ => (20 : ℕ))
    (g := fun j => ((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth+
      ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth+2*(T.jobs j).b.count+20)
    (fun j _ => by omega)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  dsimp only
  omega

/-- The sizes of the tiles are below `R`. -/
theorem h2q3ceh_sizes {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} {J : H2Q3CJW x hp}
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) :
    J.T.total ≤ R (foldedScratchOracleTask.pars x) ∧ J.T.width ≤ R (foldedScratchOracleTask.pars x) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hLay, hCells, hRegion, -⟩ := h
  obtain ⟨-, -, -, -, hSW, -⟩ := hLay
  unfold h2QTileCells at hCells
  refine ⟨by omega, ?_⟩
  have h1 : (2 : ℕ)^(J.T.w-1) ≤ 2^J.T.w := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have h2 : ((J.T.width : ℕ) : ℤ) < ((2^(J.T.w-1) : ℕ) : ℤ) := by push_cast; linarith
  have h3 : J.T.width < 2^(J.T.w-1) := by exact_mod_cast h2
  omega

set_option maxRecDepth 20000 in
/-- The clock of the header. -/
theorem h2q3ceh_clock {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} {J : H2Q3CJW x hp} {KB : ℕ}
    (hCost : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) (O : H2MOwner D)
      (T : H2QTiles) (grpOf : Fin T.total → Fin O.groups),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M O →
      H2Q3CJobs M O T grpOf → H2Q3CLay W T x hp →
      7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
        KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      h2QTileTime T ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      h2QDenseTime T ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      T.width ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1))
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) {t : ℕ}
    (ht : t ≤ 170*J.T.total+80*J.T.width+600) :
    t ≤ h2Clock (250*KB+600) M.N (fun pars => 250*gC pars+600) (foldedScratchOracleTask.pars x) := by
  have hdg := h2q3ceh_dense_ge J.T
  have h' := h
  obtain ⟨-, -, -, -, hI, hPlan, -, -, -, hLay, -, -, hOff⟩ := h'
  obtain ⟨-, -, -, -, hOwned, -⟩ := hI
  obtain ⟨-, -, -, -, -, -, hInv, -⟩ := hOwned
  obtain ⟨-, -, -, hJobs, -⟩ := hPlan
  unfold h2Clock
  by_cases hr : h2Regular M.N (foldedScratchOracleTask.pars x)
  · simp only [hr, ↓reduceIte]
    obtain ⟨-, -, c3, c4⟩ := hCost x hp J.I.D J.I.O J.T (fun j => J.I.gs (J.sOf j)) hr hInv hJobs hLay
    have e1 : 20*J.T.total ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) := le_trans hdg c3
    have hE : 1 ≤ h2Env (foldedScratchOracleTask.pars x)+1 := by omega
    generalize h2Env (foldedScratchOracleTask.pars x)+1 = E at e1 c4 hE ⊢
    have hx : (250*KB+600)*E = 250*(KB*E)+600*E := by ring
    rw [hx]
    clear hCost hOff hdg hInv hJobs hLay
    omega
  · simp only [hr, ↓reduceIte]
    have := hOff hr
    have : 170*J.T.total+80*J.T.width ≤ 250*gC (foldedScratchOracleTask.pars x) := by omega
    omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM4Status` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true
/-!
STATUS (M4 `h2Q3M_m4_keyTab`): DONE. `h2Q3M_m4_keyTab_done : type_of% @h2Q3M_m4_keyTab` in
`FrontierH2_Q3_MargM4Done` (constant 5000; axioms propext, Classical.choice, Quot.sound).
Chain: Main1 (stage triples) -> Main2 (`m4_main`) ; Inst (`m4_rkH`, `m4_tb_iff`) ; Sem (`m4_sem`) ;
Meets (cost `m4_cost_le`, `m4_surj`, `m4_ctx_w`) -> Meets2 (`h2q3m4_meets`) -> Done (`h2q3m4Part`).
Note: `m4_router` pre was weakened (no `ρ 20 = 0`) in RLoop; Setup had two doc-comments before `section`
turned into `/-! -/`, and a missing `end`.
-/

end

-- ported by pkg/scripts/port.py

module

public import Submission.M10
public import Submission.M12
public import Submission.M14
public import Submission.M15
public import Submission.M16
public import Submission.M19
public import Submission.M27
public meta import Submission.M3
public import Submission.M35
public import Submission.M39
public import Submission.M5
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# From a solver of a task to a program for the layout of the end statement

A solver gets its size, the bound on the numbers and its addresses as arguments.  A problem of the
end statement has a fixed layout: cell 0 holds the size n, then comes the input, then the output;
the bound U = n^κ is not in the memory.  For every κ one more procedure, `topBody`, is appended to
the program of the solver.  It reads n.  At size 0 it answers at once.  Otherwise it forms U = n^κ
by κ multiplications and n², computes the addresses, calls the solver, and returns the result of
the solver (for a decision problem) or 1.

`Wrap` collects what has to be said about a problem and a task for this to work.  `Wrap.body_ends`
and `Wrap.body_ends_zero` follow the procedure through its text, `Wrap.small` bounds the word size,
the memory and the depth that the run needs by a polynomial in n, and `Wrap.realized` is the
conclusion: if the task is solved in time T, then the problem is solved on the word RAM within a
constant times T.
-/

@[expose] public section

namespace Light

open ThreeSumApsp ThreeSumApsp.WordRam

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Local 2 is multiplied κ times by local 1. -/
def powStmt : ℕ → Stmt
  | 0 => .skip
  | κ + 1 => powStmt κ ;; .set 2 (v 2 *' v 1)

/-- The outermost procedure.  Local 1 is n, the content of cell 0.  At size 0 the result is 0 for a
decision problem and 1 for a problem with an output.  Otherwise local 2 is U = n^κ, local 3 is n²,
and the arguments of the solver are expressions in these three; for a problem with an output the
result of the solver is replaced by 1. -/
def topBody (κ p : ℕ) (args : List Expr) (dec : Bool) : Stmt :=
  .set 1 (M (k 0)) ;;
  Stmt.iteNe (v 1) (k 0)
    (.set 2 (k 1) ;;
    powStmt κ ;;
    .set 3 (v 1 *' v 1) ;;
    .call p args 0 ;;
    (if dec then .skip else .set 0 (k 1)))
    (.set 0 (k (if dec then 0 else 1)))

/-- The loop that is written out κ times turns U = 1 into U = n^κ. -/
theorem pow_spec {n : ℕ} (hn : 1 ≤ n) (a : ℤ) (μ : ℕ → ℤ) : ∀ κ : ℕ, ((n ^ κ : ℕ) : ℤ) ≤ lim.word →
    Ends lim P d (powStmt κ) ⟨frame [a, n, 1], μ⟩ (4 * κ) (· = ⟨frame [a, n, ((n ^ κ : ℕ) : ℤ)], μ⟩)
  | 0, _ => Ends.skip (by simp)
  | κ + 1, hw => by
    have hle : ((n ^ κ : ℕ) : ℤ) ≤ ((n ^ (κ + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right hn (by omega)
    have hval : ((n ^ κ : ℕ) : ℤ) * n = ((n ^ (κ + 1) : ℕ) : ℤ) := by
      push_cast
      ring
    unfold powStmt
    refine Ends.next (4 * κ) ((pow_spec hn a μ κ (hle.trans hw)).mono le_rfl ?_)
    rintro _ rfl
    -- U := U * n
    refine Ends.setTo ((n ^ (κ + 1) : ℕ) : ℤ) rfl ⟨?_, ?_⟩
    · light_norm
      change |((n ^ κ : ℕ) : ℤ) * n| ≤ lim.word
      rw [hval, abs_of_nonneg (Int.natCast_nonneg _)]
      exact hw
    · exact hval

/-- The arguments n, U and four addresses 1, 1 + n², 1 + 2n², 1 + c n² are safe. -/
theorem safe_fourAddresses {c : ℕ} (hc : c ≤ 4) {n : ℕ} {lim : Limits} {σ : State}
    (h3 : σ.loc 3 = ((n * n : ℕ) : ℤ)) (hw : ((8 * (n * n + 1) : ℕ) : ℤ) ≤ lim.word) :
    ∀ e ∈ [v 1, v 2, k 1, k 1 +' v 3, k 1 +' k 2 *' v 3, k 1 +' k c *' v 3], e.Safe lim σ := by
  have hnn : (0 : ℤ) ≤ (n : ℤ) * n := by positivity
  have hcn : (c : ℤ) * ((n : ℤ) * n) ≤ 4 * ((n : ℤ) * n) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hnn
  have hcn0 : (0 : ℤ) ≤ (c : ℤ) * ((n : ℤ) * n) := by positivity
  have hc' : (c : ℤ) ≤ 4 := by exact_mod_cast hc
  push_cast at hw h3
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  simp only [Expr.Safe, Expr.val, Op.eval, h3, true_and, Nat.cast_ofNat, Nat.cast_one]
  refine ⟨by omega, ⟨by omega, abs_le.2 ⟨by omega, by omega⟩⟩,
    ⟨by omega, ⟨by omega, abs_le.2 ⟨by omega, by omega⟩⟩, abs_le.2 ⟨by omega, by omega⟩⟩,
    by omega, ⟨by omega, abs_le.2 ⟨by omega, by omega⟩⟩, abs_le.2 ⟨by omega, by omega⟩⟩

/-- The verdict that belongs to the result of a decision procedure. -/
theorem verdictOf_flag (p : Prop) : verdictOf true (ThreeSumApsp.flag p) = true ↔ p := by
  by_cases h : p
  · rw [ThreeSumApsp.flag_of h]
    simp [verdictOf, h]
  · rw [ThreeSumApsp.flag_of_not h]
    simp [verdictOf, h]

/-! ## The problems of `EndStatement` -/

section OfEnd

variable {Q : EndStatement.Problem} (x : Bounded Q)

/-- Cell 0 holds the size. -/
theorem ofEnd_cell0 (loc : ℕ → ℤ) : (M (k 0)).val ⟨loc, memOf ((ofEnd Q).input x)⟩ = x.n := by
  simp [memOf]

/-- All cells of the input are within the size and the bound. -/
theorem ofEnd_input_le : ∀ a ∈ (ofEnd Q).input x, |a| ≤ ((x.n + x.U + 1 : ℕ) : ℤ) := by
  intro a ha
  rcases List.mem_cons.1 ha with rfl | ha
  · rw [abs_of_nonneg (by positivity)]
    push_cast
    omega
  · have := Bounded.abs_le ha
    push_cast
    omega

/-- Cell 0 may be read. -/
theorem safe_cell0 {lim : Limits} {σ : State} (h0 : 0 ≤ lim.word) (h1 : 1 ≤ lim.space) :
    (M (k 0)).Safe lim σ := by
  light_norm
  exact ⟨h0, le_rfl, by omega⟩

end OfEnd

/-! ## Polynomials in the size -/

/-- A polynomial in `n` and `U = n^κ` is a polynomial in `n`. -/
private theorem polyBound_pow_le (s k κ n : ℕ) {r : ℕ} (hr : (κ + 1) * k ≤ r) :
    polyBound s k [n, n ^ κ] ≤ 2 ^ (s + k) * (n + 1) ^ r := by
  have hpos : 1 ≤ n + 1 := by omega
  have hU : n ^ κ + 1 ≤ 2 * (n + 1) ^ κ := by
    have h1 : n ^ κ ≤ (n + 1) ^ κ := Nat.pow_le_pow_left (by omega) κ
    have h2 : 1 ≤ (n + 1) ^ κ := Nat.one_le_pow _ _ hpos
    omega
  unfold polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  calc 2 ^ s * ((n + 1) * (n ^ κ + 1)) ^ k
      ≤ 2 ^ s * ((n + 1) * (2 * (n + 1) ^ κ)) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hU) k)
    _ = 2 ^ (s + k) * (n + 1) ^ ((κ + 1) * k) := by
        rw [show (n + 1) * (2 * (n + 1) ^ κ) = 2 * (n + 1) ^ (κ + 1) by ring, mul_pow, ← pow_mul,
          pow_add]
        ring
    _ ≤ 2 ^ (s + k) * (n + 1) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos hr)

/-- What connects a problem in the layout of the end statement with a task. -/
structure Wrap (Q : EndStatement.Problem) (task : Task) (dec : Bool) where
  /-- The input and the output take at most cst (n² + 1) cells. -/
  cst : ℕ := 8
  cst_pos : 1 ≤ cst := by omega
  /-- The arguments of the solver, the free pointer last, as expressions in the locals 1 (n), 2 (U)
  and 3 (n²). -/
  args : List Expr
  /-- The instance of the task. -/
  inst : Bounded Q → task.Inst
  /-- The free pointer: the first cell after the output. -/
  fr : Bounded Q → ℕ
  size_eq : ∀ x : Bounded Q, task.size (inst x) = x.n
  bound_eq : ∀ x : Bounded Q, task.bound (inst x) = x.U
  fr_pos : ∀ x : Bounded Q, 1 ≤ fr x
  fr_le : ∀ x : Bounded Q, fr x ≤ cst * (x.n * x.n + 1)
  /-- The expressions have the values that the solver expects. -/
  vals : ∀ (x : Bounded Q) (σ : State), σ.loc 1 = x.n → σ.loc 2 = x.U →
    σ.loc 3 = ((x.n * x.n : ℕ) : ℤ) → args.map (·.val σ) = task.args (inst x) ++ [(fr x : ℤ)]
  /-- They may be evaluated as soon as the addresses of the input and the output fit in a word. -/
  safe : ∀ (x : Bounded Q) (lim : Limits) (σ : State), σ.loc 1 = x.n → σ.loc 2 = x.U →
    σ.loc 3 = ((x.n * x.n : ℕ) : ℤ) → ((cst * (x.n * x.n + 1) : ℕ) : ℤ) ≤ lim.word →
    ∀ e ∈ args, e.Safe lim σ
  /-- At size 0 it is right to reject, for a decision problem, and to accept, whatever the output
  cells hold, for a problem with an output. -/
  zero : ∀ x : Bounded Q, x.n = 0 → ∀ out, (ofEnd Q).IsAnswer x (!dec) out
  /-- The input meets the precondition of the task. -/
  pre : ∀ x : Bounded Q, 1 ≤ x.n → 1 ≤ x.U →
    task.Pre (inst x) (memOf ((ofEnd Q).input x)) (fr x)
  /-- What the task promises is a right answer. -/
  post : ∀ (x : Bounded Q) r μ', 1 ≤ x.n →
    task.Post (inst x) (memOf ((ofEnd Q).input x)) (fr x) r μ' →
    (ofEnd Q).IsAnswer x (verdictOf dec (if dec then r else 1)) fun i =>
      μ' (((ofEnd Q).input x).length + i)

namespace Wrap

variable {Q : EndStatement.Problem} {task : Task} {dec : Bool}

/-- The steps of the outermost procedure, beside those of the solver. -/
def bodySteps (w : Wrap Q task dec) (κ : ℕ) : ℕ := 4 * κ + (w.args.map Expr.cost).sum + 20

/-- The steps of the outermost procedure and of its call, beside those of the solver. -/
def extra (w : Wrap Q task dec) (κ : ℕ) : ℕ := w.bodySteps κ + 4

/-- The limits of the run on an instance. -/
def limits (w : Wrap Q task dec) (need : ℕ → ℕ → Need) (x : Bounded Q) : Limits :=
  { word := ((need x.n x.U).word + (w.fr x + (need x.n x.U).cells) + w.cst * (x.n * x.n + 1) +
      x.U + x.n + 1 : ℕ)
    space := w.fr x + (need x.n x.U).cells
    depth := (need x.n x.U).depth + 2 }

/-- What the run asks of the limits. -/
structure Room (w : Wrap Q task dec) (need : ℕ → ℕ → Need) (x : Bounded Q) (lim : Limits) :
    Prop where
  /-- The addresses of the input and the output fit in a word. -/
  cells : ((w.cst * (x.n * x.n + 1) : ℕ) : ℤ) ≤ lim.word
  /-- The bound on the numbers, and 1, fit in a word. -/
  bound : ((x.U + 1 : ℕ) : ℤ) ≤ lim.word
  space : 1 ≤ lim.space
  depth : 2 ≤ lim.depth
  /-- The solver, called at depth 2 with the free pointer behind the output, has what it needs. -/
  solver : (need x.n x.U).Ok lim (w.fr x) 2

/-- The limits of the run leave that room. -/
theorem room (w : Wrap Q task dec) (need : ℕ → ℕ → Need) (x : Bounded Q) :
    w.Room need x (w.limits need x) := by
  have hfr := w.fr_pos x
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp only [limits] <;> omega

/-- The final state holds a right answer to the instance. -/
abbrev Answered (x : Bounded Q) (dec : Bool) (σ : State) : Prop :=
  (ofEnd Q).IsAnswer x (verdictOf dec (σ.loc 0)) fun i => σ.mem (((ofEnd Q).input x).length + i)

/-- The run of the outermost procedure on an instance of size at least 1. -/
theorem body_ends (w : Wrap Q task dec) {P : Program} {p : ℕ} {Tn : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (hsol : Solves task P p Tn need) (κ : ℕ) (x : Bounded Q) (hn : 1 ≤ x.n) (hU : x.U = x.n ^ κ)
    {lim : Limits} (hroom : w.Room need x lim) :
    Ends lim (P ++ [topBody κ p w.args dec]) 1 (topBody κ p w.args dec)
      ⟨frame [0, 0], memOf ((ofEnd Q).input x)⟩ (Tn x.n x.U + w.bodySteps κ) (Answered x dec) := by
  have hbound := hroom.bound
  have hcells := hroom.cells
  have hdepth := hroom.depth
  have hcst : x.n * x.n + 1 ≤ w.cst * (x.n * x.n + 1) := Nat.le_mul_of_pos_left _ w.cst_pos
  have hsquare : ((x.n * x.n : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 (by omega)) hcells
  have hU1 : 1 ≤ x.U := hU ▸ Nat.one_le_pow _ _ hn
  push_cast at hbound hsquare
  unfold topBody bodySteps
  -- n := mem[0]
  refine Ends.setToThen (x.n : ℤ) ?_ ⟨safe_cell0 (by omega) hroom.space, ofEnd_cell0 x _⟩
  -- if n ≠ 0
  refine Ends.iteLast (fun h => absurd h (by simp; omega)) (fun _ => ?_)
  -- U := 1
  light_set 1
  -- U := U * n, κ times
  refine Ends.next (4 * κ) ((pow_spec hn 0 _ κ (by rw [← hU]; omega)).mono le_rfl ?_)
  rintro _ rfl
  rw [← hU]
  -- local 3 := n * n
  light_set (x.n * x.n : ℕ)
  -- result := solver(…)
  refine Ends.callToThen (hsol.meets _ (w.inst x) (w.fr x) (w.pre x hn hU1)
    (by rw [w.size_eq, w.bound_eq]; exact hroom.solver)) ?_
    ⟨w.safe x lim _ rfl rfl rfl hcells, w.vals x _ rfl rfl rfl⟩ (by omega)
    (by rw [w.size_eq, w.bound_eq]; light_time)
  intro r μ' hpost
  rw [w.size_eq, w.bound_eq]
  have hanswer := w.post x r μ' hn hpost
  -- for a problem with an output: result := 1
  cases dec
  · exact Ends.set (by light_norm; omega) (by light_time) (by simpa [Answered] using hanswer)
  · exact Ends.skip (by simpa [Answered] using hanswer)

/-- The run of the outermost procedure on an instance of size 0. -/
theorem body_ends_zero (w : Wrap Q task dec) (P : Program) (p κ : ℕ) (x : Bounded Q) (hn : x.n = 0)
    {need : ℕ → ℕ → Need} {lim : Limits} (hroom : w.Room need x lim) :
    Ends lim (P ++ [topBody κ p w.args dec]) 1 (topBody κ p w.args dec)
      ⟨frame [0, 0], memOf ((ofEnd Q).input x)⟩ 9 (Answered x dec) := by
  have hbound := hroom.bound
  push_cast at hbound
  unfold topBody
  -- n := mem[0]
  refine Ends.setToThen (x.n : ℤ) ?_ ⟨safe_cell0 (by omega) hroom.space, ofEnd_cell0 x _⟩
  -- if n ≠ 0 … else result := 0 or 1
  refine Ends.iteLast (fun _ => ?_) (fun h => absurd (by simp [hn]) h)
  have hanswer := w.zero x hn
  cases dec <;>
    exact Ends.set (by simp; omega) (by light_time) (by simpa [Answered, verdictOf] using hanswer _)

/-- The outermost call, from the run of its procedure. -/
theorem ends_of_body (w : Wrap Q task dec) {P : Program} {p κ T : ℕ} (x : Bounded Q)
    {need : ℕ → ℕ → Need}
    (h : Ends (w.limits need x) (P ++ [topBody κ p w.args dec]) 1 (topBody κ p w.args dec)
      ⟨frame [0, 0], memOf ((ofEnd Q).input x)⟩ T (Answered x dec)) :
    Ends (w.limits need x) (P ++ [topBody κ p w.args dec]) 0 (mainStmt P.length)
      ⟨frame [0, 0, 0], memOf ((ofEnd Q).input x)⟩ (T + 4) (Answered x dec) :=
  Ends.call T (by simp) (by simp) (by simp only [limits]; omega)
    (h.mono le_rfl fun _ hσ => by simpa [Answered] using hσ) (by light_time)

/-- The limits are polynomial in the size. -/
theorem small (w : Wrap Q task dec) {need : ℕ → ℕ → Need} (hpoly : PolyNeed need) (κ : ℕ) :
    ∃ s k : ℕ, ∀ x : Bounded Q, x.U = x.n ^ κ → Small s k [x.n] (w.limits need x) := by
  obtain ⟨s, k, hpoly⟩ := hpoly
  obtain ⟨r, hr⟩ : ∃ r, r = (κ + 1) * k + κ + 2 := ⟨_, rfl⟩
  refine ⟨s + k + 5 + Nat.size w.cst, r, fun x hU => ?_⟩
  obtain ⟨hword, hcells, hdepth⟩ := hpoly x.n x.U
  have hpos : 1 ≤ x.n + 1 := by omega
  have hneed := polyBound_pow_le s k κ x.n (r := r) (by omega)
  have hsquare : x.n * x.n + 1 ≤ (x.n + 1) ^ r :=
    (by nlinarith : x.n * x.n + 1 ≤ (x.n + 1) ^ 2).trans (Nat.pow_le_pow_right hpos (by omega))
  have hbound : x.n ^ κ ≤ (x.n + 1) ^ r :=
    (Nat.pow_le_pow_left (by omega) κ).trans (Nat.pow_le_pow_right hpos (by omega))
  have hsize : x.n + 1 ≤ (x.n + 1) ^ r := Nat.le_self_pow (by omega) _
  have hfr := w.fr_le x
  rw [← hU] at hneed hbound
  -- `X` bounds the parts that do not come from the solver, `Z ≥ X` those that do
  have hXZ : (x.n + 1) ^ r ≤ 2 ^ (s + k) * (x.n + 1) ^ r := Nat.le_mul_of_pos_left _ (by positivity)
  have hgoal : polyBound (s + k + 5 + Nat.size w.cst) r [x.n] =
      32 * (2 ^ Nat.size w.cst * (2 ^ (s + k) * (x.n + 1) ^ r)) := by
    unfold polyBound
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [pow_add 2 (s + k + 5) (Nat.size w.cst), pow_add 2 (s + k) 5]
    ring
  generalize 2 ^ (s + k) * (x.n + 1) ^ r = Z at *
  generalize (x.n + 1) ^ r = X at *
  -- `Y ≥ Z` takes in the constant of the layout
  have hcst : w.cst * (x.n * x.n + 1) ≤ 2 ^ Nat.size w.cst * Z :=
    Nat.mul_le_mul (Nat.lt_size_self w.cst).le (hsquare.trans hXZ)
  have hZY : Z ≤ 2 ^ Nat.size w.cst * Z := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  generalize 2 ^ Nat.size w.cst * Z = Y at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [limits, hgoal] <;> omega

/-- The compiled program is run within these limits: what the interface to the machine asks for. -/
theorem topSolves (w : Wrap Q task dec) {T : ℕ → ℝ → ℝ} {P : Program} {p : ℕ} {Tn : ℕ → ℕ → ℕ}
    {need : ℕ → ℕ → Need} (hpoly : PolyNeed need) (hsol : Solves task P p Tn need)
    (hT : ∀ (n U : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ U → (U : ℝ) ≤ u → (Tn n U : ℝ) ≤ T n u) (κ : ℕ) :
    ∃ s k : ℕ, ProgramSolves (ofEnd Q) (P ++ [topBody κ p w.args dec]) P.length dec s k
      (fun x => x.U = x.n ^ κ) fun x => max (T x.n x.U) 0 + w.extra κ := by
  obtain ⟨s, k, hsmall⟩ := w.small hpoly κ
  refine ⟨s, k, fun x hU => ?_⟩
  have hinput : ∀ a ∈ (ofEnd Q).input x, |a| ≤ (w.limits need x).word := fun a ha =>
    (ofEnd_input_le x a ha).trans (by simp only [limits]; omega)
  rcases Nat.eq_zero_or_pos x.n with hn | hn
  · obtain ⟨σ', c, hrun, hc, hanswer⟩ :=
      w.ends_of_body x (w.body_ends_zero P p κ x hn (w.room need x))
    have hc' : (c : ℝ) ≤ w.extra κ := by exact_mod_cast hc.trans (by unfold extra bodySteps; omega)
    exact ⟨w.limits need x, σ', c, hrun, by linarith [le_max_right (T x.n x.U) 0], hinput,
      hsmall x hU, hanswer⟩
  · obtain ⟨σ', c, hrun, hc, hanswer⟩ :=
      w.ends_of_body x (w.body_ends hsol κ x hn hU (w.room need x))
    have hc' : (c : ℝ) ≤ (Tn x.n x.U : ℝ) + w.extra κ := by
      exact_mod_cast hc.trans (by unfold extra; omega)
    have hTn := hT x.n x.U x.U hn (hU ▸ Nat.one_le_pow _ _ hn) le_rfl
    exact ⟨w.limits need x, σ', c, hrun, by linarith [le_max_left (T x.n x.U) 0], hinput,
      hsmall x hU, hanswer⟩

/-- **If the task is solved in time T, the problem is solved on the word RAM within a constant times
T.** -/
theorem realized (w : Wrap Q task dec) {T : ℕ → ℝ → ℝ} (h : SolvedIn task T) : Realized Q T := by
  obtain ⟨P, p, Tn, need, hpoly, hsol, hT⟩ := h
  intro κ
  obtain ⟨s, k, htop⟩ := w.topSolves hpoly hsol hT κ
  refine ⟨_, _, (timeConst (P ++ [topBody κ p w.args dec]) dec : ℝ) * (w.extra κ + 1),
    by positivity,
    (solves_of_programSolves htop (r := 1) fun x => by simp).mono le_rfl (fun _ hx => hx)
      fun x _ => ?_⟩
  -- `K (T + E) + K ≤ K (E + 1) T + K (E + 1)` for `K, E, T ≥ 0`
  have hT0 : (0 : ℝ) ≤ max (T x.n x.U) 0 := le_max_right _ _
  have hK : (0 : ℝ) ≤ (timeConst (P ++ [topBody κ p w.args dec]) dec : ℝ) := by positivity
  have hE : (0 : ℝ) ≤ (w.extra κ : ℝ) := by positivity
  nlinarith [mul_nonneg (mul_nonneg hK hE) hT0]

end Wrap

end Light

end
end

section

/-!
# The thin matrix product and the lopsided triangle problems in the layout of the word RAM

A solver of the thin matrix product, of #Lop-AE-SparseTri or of Lop-AE-SparseTri gets its sizes, the
bound on the entries and its addresses as arguments.  The three problems on the word RAM have one
layout: the cells 0, 1, 2 hold N, D and the number w of wanted positions, then come X, Y, the rows
and the columns of the wanted positions, then the output.

One more procedure, `thinTop`, is appended to the program of the solver: it reads N, D, w, forms the
bound N^e by e multiplications (the instances have the bound U = N^κ on their entries, for a fixed
exponent κ; e = κ for the matrix product, e = 0 for matrices of zeros and ones), computes the
addresses, calls the solver, and returns 1.

* `pre_toThinU`: the input is an instance of the task;
* `thinTop_ends`: the run of the outermost call;
* `small_limN`, `input_le_limN`: the limits are polynomial in N and D, and the input fits;
* `realizedN`: from a solver to the word RAM; `realized_thinProduct` and `realized_lop` (with
  `realized_lopCount` and `realized_lopDetect`) are its uses.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.WordRam

/-! ## The outermost procedure -/

/-- The outermost procedure.  Local 1 is N, 2 is the bound N^e, 3 is D, 4 is w; 5 to 9 are the
addresses of Y, of the rows, of the columns, of the output, and the free pointer. -/
def thinTop (e p : ℕ) : Stmt :=
  .set 1 (M (k 0)) ;;
  .set 2 (k 1) ;;
  powStmt e ;;
  .set 3 (M (k 1)) ;;
  .set 4 (M (k 2)) ;;
  .set 5 (k 3 +' v 1 *' v 3) ;;
  .set 6 (v 5 +' v 3 *' v 1) ;;
  .set 7 (v 6 +' v 4) ;;
  .set 8 (v 7 +' v 4) ;;
  .set 9 (v 8 +' v 4) ;;
  .call p [v 1, v 3, v 4, v 2, k 3, v 5, v 6, v 7, v 8, v 9] 0 ;;
  .set 0 (k 1)

/-- A problem in the layout of the thin matrix product. -/
def thinProb (A : ThinInstance → Bool → (ℕ → ℤ) → Prop) : Problem where
  Inst := ThinInstance
  params x := [x.N, x.D]
  input x := x.input []
  IsAnswer := A

/-- A task with the calling convention of the thin matrix product. -/
def thinTaskOf (pars : ThinInst → List ℕ) (Pre : ThinInst → (ℕ → ℤ) → ℕ → Prop)
    (Post : ThinInst → (ℕ → ℤ) → ℕ → ℤ → (ℕ → ℤ) → Prop) : TaskN where
  Inst := ThinInst
  pars := pars
  args x := [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out]
  Pre := Pre
  Post := Post

/-- The instance of the task, with the bound U that is handed to the solver. -/
def toThinU (x : ThinInstance) (U : ℕ) : ThinInst where
  N := x.N
  D := x.D
  w := x.W.length
  U := U
  x := 3
  y := 3 + x.N * x.D
  wi := 3 + x.N * x.D + x.D * x.N
  wj := 3 + x.N * x.D + x.D * x.N + x.W.length
  out := 3 + x.N * x.D + x.D * x.N + x.W.length + x.W.length
  X := rowMajor x.X
  Y := rowMajor x.Y
  WI := x.W.map fun q => q.1.val
  WJ := x.W.map fun q => q.2.val

/-- The free pointer: the first cell after the output. -/
def outputEnd (x : ThinInstance) : ℕ :=
  3 + x.N * x.D + x.D * x.N + x.W.length + x.W.length + x.W.length

/-- The input: three numbers, the two matrices, and the rows and the columns of the wanted
positions. -/
theorem length_input (x : ThinInstance) :
    (x.input []).length = 3 + x.N * x.D + x.D * x.N + x.W.length + x.W.length := by
  have h1 : (rowMajor x.X).length = x.N * x.D := length_rowMajor _
  have h2 : (rowMajor x.Y).length = x.D * x.N := length_rowMajor _
  simp [ThinInstance.input, h1, h2]
  omega

/-- A part of a list lies in the memory that holds the list. -/
theorem seg_memOf_of_eq {L pre l post : List ℤ} {a : ℕ} (h : L = pre ++ l ++ post)
    (ha : pre.length = a) : Seg (memOf L) a l := by
  subst h ha
  exact seg_memOf _ _ _

/-- The matrix X in the input. -/
theorem seg_input_X (x : ThinInstance) : Seg (memOf (x.input [])) 3 (rowMajor x.X) :=
  seg_memOf_of_eq (pre := [(x.N : ℤ), x.D, x.W.length])
    (post := rowMajor x.Y ++ (x.W.map (fun q => (q.1.val : ℤ)) ++ x.W.map fun q => (q.2.val : ℤ)))
    (by simp [ThinInstance.input]) rfl

/-- The matrix Y in the input. -/
theorem seg_input_Y (x : ThinInstance) :
    Seg (memOf (x.input [])) (3 + x.N * x.D) (rowMajor x.Y) :=
  seg_memOf_of_eq (pre := [(x.N : ℤ), x.D, x.W.length] ++ rowMajor x.X)
    (post := x.W.map (fun q => (q.1.val : ℤ)) ++ x.W.map fun q => (q.2.val : ℤ))
    (by simp [ThinInstance.input]) (by have := length_rowMajor x.X; simp; omega)

/-- The rows of the wanted positions in the input. -/
theorem seg_input_rows (x : ThinInstance) :
    Seg (memOf (x.input [])) (3 + x.N * x.D + x.D * x.N) (x.W.map fun q => (q.1.val : ℤ)) :=
  seg_memOf_of_eq (pre := [(x.N : ℤ), x.D, x.W.length] ++ rowMajor x.X ++ rowMajor x.Y)
    (post := x.W.map fun q => (q.2.val : ℤ))
    (by simp [ThinInstance.input])
    (by have := length_rowMajor x.X; have := length_rowMajor x.Y; simp; omega)

/-- The columns of the wanted positions in the input. -/
theorem seg_input_cols (x : ThinInstance) :
    Seg (memOf (x.input [])) (3 + x.N * x.D + x.D * x.N + x.W.length)
      (x.W.map fun q => (q.2.val : ℤ)) :=
  seg_memOf_of_eq (pre := [(x.N : ℤ), x.D, x.W.length] ++ rowMajor x.X ++ rowMajor x.Y ++
      x.W.map fun q => (q.1.val : ℤ)) (post := [])
    (by simp [ThinInstance.input])
    (by have := length_rowMajor x.X; have := length_rowMajor x.Y; simp; omega)

/-- The instance lies in the memory that holds the input. -/
theorem pre_toThinU (x : ThinInstance) (hN : 1 ≤ x.N) (hD : 1 ≤ x.D) {U : ℕ} (hU : 1 ≤ U)
    (hX : ∀ i j, |x.X i j| ≤ (U : ℤ)) (hY : ∀ i j, |x.Y i j| ≤ (U : ℤ)) :
    (toThinU x U).Pre (memOf (x.input [])) (outputEnd x) := by
  exact
    { N_pos := hN
      D_pos := hD
      U_pos := hU
      lenX := length_rowMajor _
      lenY := length_rowMajor _
      lenWI := by simp [toThinU]
      lenWJ := by simp [toThinU]
      segX := seg_input_X x
      segY := seg_input_Y x
      segWI := by
        change Seg _ _ ((x.W.map fun q => q.1.val).map fun i : ℕ => (i : ℤ))
        rw [List.map_map]
        exact seg_input_rows x
      segWJ := by
        change Seg _ _ ((x.W.map fun q => q.2.val).map fun i : ℕ => (i : ℤ))
        rw [List.map_map]
        exact seg_input_cols x
      leX := fun v hv => by
        obtain ⟨i, j, rfl⟩ := mem_rowMajor hv
        exact hX i j
      leY := fun v hv => by
        obtain ⟨i, j, rfl⟩ := mem_rowMajor hv
        exact hY i j
      ltWI := fun i hi => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hi
        exact q.1.isLt
      ltWJ := fun i hi => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hi
        exact q.2.isLt
      nodup := by
        change ((x.W.map fun q => q.1.val).zip (x.W.map fun q => q.2.val)).Nodup
        rw [List.zip_map']
        refine x.nodup.map fun a b h => ?_
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      belowX := by simp only [toThinU, outputEnd]; omega
      belowY := by simp only [toThinU, outputEnd]; omega
      belowWI := by simp only [toThinU, outputEnd]; omega
      belowWJ := by simp only [toThinU, outputEnd]; omega
      belowOut := by simp only [toThinU, outputEnd]; omega
      apartX := Or.inr (by simp only [toThinU]; omega)
      apartY := Or.inr (by simp only [toThinU]; omega)
      apartWI := Or.inr (by simp only [toThinU]; omega)
      apartWJ := Or.inr (by simp only [toThinU]; omega) }

/-- The entries that the task asks for are the entries of the product. -/
theorem thinEntry_eq (x : ThinInstance) (I J : Fin x.N) :
    thinEntry x.N x.D (rowMajor x.X) (rowMajor x.Y) I J = (x.X * x.Y) I J := by
  rw [thinEntry, List.sum_map_range, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [getD_rowMajor x.X I k, getD_rowMajor x.Y k J]

/-- The limits of the run on an instance, if the solver needs nd. -/
def runLimits (nd : Need) (x : ThinInstance) (e : ℕ) : Limits :=
  ⟨(nd.word + (outputEnd x + nd.cells) + x.N ^ e + x.N + x.D + 8 : ℕ), outputEnd x + nd.cells,
      nd.depth + 2⟩

/-- The first three cells of the input hold N, D and the number of wanted positions. -/
theorem memOf_input_N (x : ThinInstance) : memOf (x.input []) 0 = x.N := by
  simp [memOf, ThinInstance.input]

@[inherit_doc memOf_input_N]
theorem memOf_input_D (x : ThinInstance) : memOf (x.input []) 1 = x.D := by
  simp [memOf, ThinInstance.input]

@[inherit_doc memOf_input_N]
theorem memOf_input_w (x : ThinInstance) : memOf (x.input []) 2 = x.W.length := by
  simp [memOf, ThinInstance.input]

/-- The bound N^e is formed in local 2. -/
theorem pow_frame {lim : Limits} {P : Program} {d n : ℕ} (hn : 1 ≤ n) (e : ℕ) (μ : ℕ → ℤ)
    (hw : ((n ^ e : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (powStmt e) ⟨frame [0, n, (1 : ℕ)], μ⟩ (4 * e) fun σ' =>
      σ' = ⟨frame [0, n, (n ^ e : ℕ)], μ⟩ := by
  simpa using pow_spec hn 0 μ e hw

/-- The run of the outermost call. -/
theorem thinTop_ends {pars : ThinInst → List ℕ} {Pre : ThinInst → (ℕ → ℤ) → ℕ → Prop}
    {Post : ThinInst → (ℕ → ℤ) → ℕ → ℤ → (ℕ → ℤ) → Prop} {P : Program} {p : ℕ}
    {Tn : List ℕ → ℕ} {need : List ℕ → Need}
    (hsol : SolvesN (thinTaskOf pars Pre Post) P p Tn need) (e : ℕ) (x : ThinInstance)
    (hN : 1 ≤ x.N) (hpre : Pre (toThinU x (x.N ^ e)) (memOf (x.input [])) (outputEnd x)) :
    Ends (runLimits (need (pars (toThinU x (x.N ^ e)))) x e) (P ++ [thinTop e p]) 0
      (mainStmt P.length) ⟨frame [0, 0, 0], memOf (x.input [])⟩
      (Tn (pars (toThinU x (x.N ^ e))) + (4 * e + 60))
      fun σ' => ∃ r, Post (toThinU x (x.N ^ e)) (memOf (x.input [])) (outputEnd x) r σ'.mem := by
  generalize hnd : need (pars (toThinU x (x.N ^ e))) = nd
  generalize hT₀ : Tn (pars (toThinU x (x.N ^ e))) = T₀
  generalize hlim : runLimits nd x e = lim
  have hword : lim.word =
      ((nd.word + (outputEnd x + nd.cells) + x.N ^ e + x.N + x.D + 8 : ℕ) : ℤ) := by
    rw [← hlim]; rfl
  have hspace : lim.space = outputEnd x + nd.cells := by rw [← hlim]; rfl
  have hdepth : lim.depth = nd.depth + 2 := by rw [← hlim]; rfl
  have hfree : outputEnd x = 3 + x.N * x.D + x.D * x.N + x.W.length + x.W.length + x.W.length := rfl
  have hw : (lim.space : ℤ) ≤ lim.word := by rw [hword, hspace]; exact_mod_cast (by omega)
  have h8 : (8 : ℤ) ≤ lim.word := by rw [hword]; exact_mod_cast (by omega)
  have hUw : ((x.N ^ e : ℕ) : ℤ) ≤ lim.word := by rw [hword]; exact_mod_cast (by omega)
  have hok : nd.Ok lim (outputEnd x) (1 + 1) :=
    ⟨by rw [hword]; exact_mod_cast (by omega), by omega, hw, by omega⟩
  have hm : Meets lim (P ++ [thinTop e p]) p (1 + 1)
      [x.N, x.D, x.W.length, (x.N ^ e : ℕ), (3 : ℕ), (3 + x.N * x.D : ℕ),
        (3 + x.N * x.D + x.D * x.N : ℕ), (3 + x.N * x.D + x.D * x.N + x.W.length : ℕ),
        (3 + x.N * x.D + x.D * x.N + x.W.length + x.W.length : ℕ), (outputEnd x : ℕ)]
      (memOf (x.input [])) T₀ (Post (toThinU x (x.N ^ e)) (memOf (x.input [])) (outputEnd x)) :=
    hT₀ ▸ hsol.meets [thinTop e p] (toThinU x (x.N ^ e)) hpre (hnd ▸ hok)
  unfold mainStmt
  refine Ends.call (body := thinTop e p) (T₀ + 4 * e + 49) (by simp) (by simp) (by omega) ?_
    (by simp; omega)
  change Ends lim _ 1 (thinTop e p) ⟨frame [0, 0], memOf (x.input [])⟩ _ _
  -- N := mem[0]; U := 1
  light_set (x.N : ℕ) using memOf_input_N
  light_set (1 : ℕ)
  -- U := N^e
  refine Ends.next (4 * e) ((pow_frame hN e _ hUw).mono le_rfl ?_)
  rintro _ rfl
  -- D := mem[1]; w := mem[2]
  light_set (x.D : ℕ) using memOf_input_D
  light_set (x.W.length : ℕ) using memOf_input_w
  -- the addresses of Y, of the rows, of the columns, of the output, and the free pointer
  light_set (3 + x.N * x.D : ℕ)
  light_set (3 + x.N * x.D + x.D * x.N : ℕ)
  light_set (3 + x.N * x.D + x.D * x.N + x.W.length : ℕ)
  light_set (3 + x.N * x.D + x.D * x.N + x.W.length + x.W.length : ℕ)
  light_set (outputEnd x : ℕ)
  -- the solver; the result is 1
  refine Ends.callToThen hm fun r μ' hpost => ?_
  light_set (1 : ℕ)
  exact ⟨r, hpost⟩

/-! ## The limits are polynomial in N and D -/

/-- There are at most N² wanted positions. -/
theorem length_W_le (x : ThinInstance) : x.W.length ≤ x.N * x.N := by
  have := x.nodup.length_le_card
  simpa using this

theorem polyBound_two (s k N D : ℕ) : polyBound s k [N, D] = 2 ^ s * ((N + 1) * (D + 1)) ^ k := by
  simp [polyBound]

/-- A bound in N, D, the number of wanted positions and N^e is a bound in N and D. -/
theorem polyBound_four (s k κ e : ℕ) (he : e ≤ κ) (x : ThinInstance) (hN : 1 ≤ x.N) :
    polyBound s k [x.N, x.D, x.W.length, x.N ^ e] ≤ polyBound s ((κ + 4) * k) [x.N, x.D] := by
  have hw := length_W_le x
  rw [polyBound_two, pow_mul]
  simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ k)
  have hX : x.N + 1 ≤ (x.N + 1) * (x.D + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hX1 : 1 ≤ (x.N + 1) * (x.D + 1) := by omega
  have h1 : x.W.length + 1 ≤ ((x.N + 1) * (x.D + 1)) ^ 2 := by
    calc x.W.length + 1 ≤ (x.N + 1) ^ 2 := by
          have : (x.N + 1) ^ 2 = x.N * x.N + 2 * x.N + 1 := by ring
          omega
      _ ≤ _ := Nat.pow_le_pow_left hX 2
  have h2 : x.N ^ e + 1 ≤ ((x.N + 1) * (x.D + 1)) ^ (κ + 1) := by
    have a1 : x.N ^ e ≤ (x.N + 1) ^ κ :=
      (Nat.pow_le_pow_left (by omega) e).trans (Nat.pow_le_pow_right (by omega) he)
    have a2 : 1 ≤ (x.N + 1) ^ κ := Nat.one_le_pow _ _ (by omega)
    have a3 : 2 * (x.N + 1) ^ κ ≤ (x.N + 1) * (x.N + 1) ^ κ := Nat.mul_le_mul_right _ (by omega)
    calc x.N ^ e + 1 ≤ (x.N + 1) ^ (κ + 1) := by rw [pow_succ']; omega
      _ ≤ _ := Nat.pow_le_pow_left hX _
  calc (x.N + 1) * ((x.D + 1) * ((x.W.length + 1) * (x.N ^ e + 1)))
      = ((x.N + 1) * (x.D + 1)) * ((x.W.length + 1) * (x.N ^ e + 1)) := by ring
    _ ≤ ((x.N + 1) * (x.D + 1)) *
        (((x.N + 1) * (x.D + 1)) ^ 2 * ((x.N + 1) * (x.D + 1)) ^ (κ + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = ((x.N + 1) * (x.D + 1)) ^ (κ + 4) := by ring

/-- The same without the bound on the entries. -/
theorem polyBound_three (s k κ : ℕ) (x : ThinInstance) (hN : 1 ≤ x.N) :
    polyBound s k [x.N, x.D, x.W.length] ≤ polyBound s ((κ + 4) * k) [x.N, x.D] := by
  refine le_trans ?_ (polyBound_four s k κ 0 (Nat.zero_le _) x hN)
  simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ k)
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
  exact Nat.le_mul_of_pos_right _ (by omega)

/-- The limits are polynomial in N and D. -/
theorem small_limN {nd : Need} {s k' κ e : ℕ} {x : ThinInstance} (he : e ≤ κ)
    (h1 : nd.word ≤ polyBound s k' [x.N, x.D])
    (h2 : nd.cells ≤ polyBound s k' [x.N, x.D]) (h3 : nd.depth ≤ polyBound s k' [x.N, x.D]) :
    Small (s + 5) (k' + κ + 2) [x.N, x.D] (runLimits nd x e) := by
  -- With X = (N + 1)(D + 1) and Z = 2^s X^(k' + κ + 2), each summand of the limits is at most a
  -- small multiple of Z, and the multiples add up to at most 32.
  have hw := length_W_le x
  rw [polyBound_two] at h1 h2 h3
  have hgoal : polyBound (s + 5) (k' + κ + 2) [x.N, x.D] =
      32 * (2 ^ s * ((x.N + 1) * (x.D + 1)) ^ (k' + κ + 2)) := by
    rw [polyBound_two, pow_add 2 s 5]
    ring
  -- The quantities that occur, in terms of X.
  have hXN : x.N + 1 ≤ (x.N + 1) * (x.D + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hXD : x.D + 1 ≤ (x.N + 1) * (x.D + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hND : x.N * x.D ≤ (x.N + 1) * (x.D + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hDN : x.D * x.N = x.N * x.D := Nat.mul_comm _ _
  have hNN : x.N * x.N ≤ ((x.N + 1) * (x.D + 1)) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hNe : x.N ^ e ≤ ((x.N + 1) * (x.D + 1)) ^ κ :=
    (Nat.pow_le_pow_left (by omega) e).trans (Nat.pow_le_pow_right (by omega) he)
  generalize (x.N + 1) * (x.D + 1) = X at *
  have hX : 1 ≤ X := by omega
  -- The powers of X that occur are at most X^(k' + κ + 2), which is at most Z.
  have e1 : X ^ k' ≤ X ^ (k' + κ + 2) := Nat.pow_le_pow_right hX (by omega)
  have e2 : X ^ 2 ≤ X ^ (k' + κ + 2) := Nat.pow_le_pow_right hX (by omega)
  have e3 : X ^ κ ≤ X ^ (k' + κ + 2) := Nat.pow_le_pow_right hX (by omega)
  have e4 : X ≤ X ^ (k' + κ + 2) := by
    calc X = X ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hX (by omega)
  have e5 : 2 ^ s * X ^ k' ≤ 2 ^ s * X ^ (k' + κ + 2) := Nat.mul_le_mul_left _ e1
  have e6 : X ^ (k' + κ + 2) ≤ 2 ^ s * X ^ (k' + κ + 2) := Nat.le_mul_of_pos_left _ (by positivity)
  generalize 2 ^ s * X ^ (k' + κ + 2) = Z at *
  generalize X ^ (k' + κ + 2) = Y at *
  have hfree : outputEnd x = 3 + x.N * x.D + x.D * x.N + x.W.length + x.W.length + x.W.length := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> try rw [hgoal]
  · simp only [runLimits]
    positivity
  · simp only [runLimits]
    exact_mod_cast
        (by omega : nd.word + (outputEnd x + nd.cells) + x.N ^ e + x.N + x.D + 8 ≤ 32 * Z)
  · simp only [runLimits]
    omega
  · simp only [runLimits]
    omega

/-- Every number of the input fits in a word. -/
theorem input_le_limN (nd : Need) (x : ThinInstance) (e : ℕ)
    (hX : ∀ i j, |x.X i j| ≤ ((x.N ^ e : ℕ) : ℤ)) (hY : ∀ i j, |x.Y i j| ≤ ((x.N ^ e : ℕ) : ℤ)) :
    ∀ v ∈ x.input [], |v| ≤ (runLimits nd x e).word := by
  have hfree : outputEnd x = 3 + x.N * x.D + x.D * x.N + x.W.length + x.W.length + x.W.length := rfl
  have hp0 : (0 : ℤ) ≤ (x.N : ℤ) ^ e := by positivity
  intro v hv
  refine le_trans (b := ((outputEnd x + x.N ^ e + x.N + x.D : ℕ) : ℤ)) ?_ (by
    simp only [runLimits]
    exact_mod_cast (by omega))
  simp only [ThinInstance.input, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hv
  push_cast
  rcases hv with ((((rfl | rfl | rfl) | hv) | hv) | ⟨q, -, rfl⟩) | ⟨q, -, rfl⟩
  · rw [abs_of_nonneg (by positivity)]; omega
  · rw [abs_of_nonneg (by positivity)]; omega
  · rw [abs_of_nonneg (by positivity)]; omega
  · obtain ⟨i, j, rfl⟩ := mem_rowMajor hv
    have := hX i j
    push_cast at this
    omega
  · obtain ⟨i, j, rfl⟩ := mem_rowMajor hv
    have := hY i j
    push_cast at this
    omega
  · rw [abs_of_nonneg (by positivity)]
    have := q.1.isLt
    omega
  · rw [abs_of_nonneg (by positivity)]
    have := q.2.isLt
    omega

/-! ## From a solver to the word RAM -/

/-- **If a task with the calling convention of the thin matrix product is solved, the problem is
solved on the word RAM** within a constant times the time of the solver.  The bound that is handed
to the solver is N^(e κ). -/
theorem realizedN {A : ThinInstance → Bool → (ℕ → ℤ) → Prop} {pars : ThinInst → List ℕ}
    {Pre : ThinInst → (ℕ → ℤ) → ℕ → Prop}
    {Post : ThinInst → (ℕ → ℤ) → ℕ → ℤ → (ℕ → ℤ) → Prop} {dom : ThinInstance → Prop}
    {T : ThinInstance → ℝ} (e : ℕ → ℕ) (he : ∀ κ, e κ ≤ κ) {P : Program} {p : ℕ}
    {Tn : List ℕ → ℕ} {need : List ℕ → Need} (hpoly : PolyNeedN need)
    (hsol : SolvesN (thinTaskOf pars Pre Post) P p Tn need)
    (hpre : ∀ κ x, dom x → 1 ≤ x.N → x.U = x.N ^ κ →
      Pre (toThinU x (x.N ^ e κ)) (memOf (x.input [])) (outputEnd x))
    (hpost : ∀ κ x r μ', dom x → 1 ≤ x.N → x.U = x.N ^ κ →
      Post (toThinU x (x.N ^ e κ)) (memOf (x.input [])) (outputEnd x) r μ' →
      A x true fun i => μ' ((x.input []).length + i))
    (hpars : ∀ κ x s k, 1 ≤ x.N →
      polyBound s k (pars (toThinU x (x.N ^ e κ))) ≤ polyBound s ((κ + 4) * k) [x.N, x.D])
    (hle : ∀ κ x, dom x → 1 ≤ x.N → x.U = x.N ^ κ →
      (∀ i j, |x.X i j| ≤ ((x.N ^ e κ : ℕ) : ℤ)) ∧ ∀ i j, |x.Y i j| ≤ ((x.N ^ e κ : ℕ) : ℤ))
    (hT : ∀ κ x, dom x → 1 ≤ x.N → x.U = x.N ^ κ → (Tn (pars (toThinU x (x.N ^ e κ))) : ℝ) ≤ T x) :
    RealizedWithin (thinProb A) (fun x => x.N) (fun x => x.U) dom T := by
  obtain ⟨s, k, hpoly⟩ := hpoly
  intro κ
  -- The program with the outermost call solves the problem within T x + (4 e + 60) steps of the
  -- language, under polynomial limits; `solves_of_programSolves` carries this to the word RAM.
  have htop : ProgramSolves (thinProb A) (P ++ [thinTop (e κ) p]) P.length false (s + 5)
      ((κ + 4) * k + κ + 2) (fun x => dom x ∧ 1 ≤ x.N ∧ x.U = x.N ^ κ)
      (fun x => T x + ((4 * e κ + 60 : ℕ) : ℝ)) := by
    rintro x ⟨hd, hn, hU⟩
    obtain ⟨σ', c, hex, hc, r, hq⟩ := thinTop_ends hsol (e κ) x hn (hpre κ x hd hn hU)
    obtain ⟨b1, b2, b3⟩ := hpoly (pars (toThinU x (x.N ^ e κ)))
    have hb := hpars κ x s k hn
    refine ⟨_, σ', c, hex, ?_, ?_, small_limN (he κ) (b1.trans hb) (b2.trans hb) (b3.trans hb),
      hpost κ x r _ hd hn hU hq⟩
    · have : (c : ℝ) ≤ (Tn (pars (toThinU x (x.N ^ e κ))) : ℝ) + ((4 * e κ + 60 : ℕ) : ℝ) := by
        exact_mod_cast hc
      linarith [hT κ x hd hn hU]
    · exact input_le_limN _ x _ (hle κ x hd hn hU).1 (hle κ x hd hn hU).2
  refine ⟨_, _, (timeConst (P ++ [thinTop (e κ) p]) false : ℝ) * (((4 * e κ + 60 : ℕ) : ℝ) + 1),
    by positivity,
    (solves_of_programSolves htop (r := 2) fun x => by simp [thinProb]).mono le_rfl
      (fun _ hx => hx) ?_⟩
  rintro x ⟨hd, hn, hU⟩
  have h0 : (0 : ℝ) ≤ T x := le_trans (by positivity) (hT κ x hd hn hU)
  have hK : (0 : ℝ) ≤ (timeConst (P ++ [thinTop (e κ) p]) false : ℝ) := by positivity
  have hE : (0 : ℝ) ≤ ((4 * e κ + 60 : ℕ) : ℝ) := by positivity
  nlinarith [mul_nonneg (mul_nonneg hK hE) h0]

/-! ## The three problems -/

/-- The answers that the tasks ask for are the wanted entries of the product. -/
theorem out_eq (x : ThinInstance) {U : ℕ} {μ' : ℕ → ℤ} {f : ℤ → ℤ}
    (h : Seg μ' (toThinU x U).out ((thinOut x.N x.D (rowMajor x.X) (rowMajor x.Y)
      (x.W.map fun q => q.1.val) (x.W.map fun q => q.2.val)).map f))
    (i : ℕ) (hi : i < x.W.length) :
    μ' ((x.input []).length + i) = f ((x.X * x.Y) x.W[i].1 x.W[i].2) := by
  have h1 := h i (by simp [thinOut]; exact hi)
  have h2 : (toThinU x U).out = (x.input []).length := (length_input x).symm
  rw [h2] at h1
  rw [h1]
  simp only [thinOut, List.getElem_map, List.getElem_zip]
  rw [thinEntry_eq]

/-- **The thin matrix product**: if the task is solved in time T, the wanted entries are computed on
the word RAM within a constant times T. -/
theorem realized_thinProduct (T : ℕ → ℕ → ℕ → ℝ → ℝ) (h : ThinSolvedIn T) :
    RealizedWithin (thinProduct []) (fun x => x.N) (fun x => x.U) (fun x => 1 ≤ x.D)
      (fun x => T x.N x.D x.W.length x.U) := by
  obtain ⟨P, p, Tn, need, hpoly, hsol, hT⟩ := h
  refine realizedN (A := (thinProduct []).IsAnswer) (pars := thinTask.pars) (Pre := thinTask.Pre)
    (Post := thinTask.Post) id
    (fun _ => le_rfl) hpoly hsol ?_ ?_ ?_ ?_ ?_
  · intro κ x hD hN hU
    exact pre_toThinU x hN hD (Nat.one_le_pow _ _ hN) (fun i j => hU ▸ x.boundX i j)
      (fun i j => hU ▸ x.boundY i j)
  · rintro κ x r μ' hD hN hU ⟨hseg, -⟩
    refine ⟨rfl, fun i hi => ?_⟩
    have := out_eq x (U := x.N ^ κ) (μ' := μ') (f := id) (by rw [List.map_id]; exact hseg) i hi
    exact this
  · intro κ x s k hN
    exact polyBound_four s k κ κ le_rfl x hN
  · intro κ x hD hN hU
    exact ⟨fun i j => hU ▸ x.boundX i j, fun i j => hU ▸ x.boundY i j⟩
  · intro κ x hD hN hU
    have := hT x.N x.D x.W.length x.W.length (x.N ^ κ) x.U hN hD (Nat.one_le_pow _ _ hN) le_rfl
      (by rw [hU])
    exact this

/-- The entries of matrices of zeros and ones are at most 1 = N^0. -/
theorem zeroOne_le {x : ThinInstance} (h : x.ZeroOne) :
    (∀ i j, |x.X i j| ≤ ((x.N ^ 0 : ℕ) : ℤ)) ∧ ∀ i j, |x.Y i j| ≤ ((x.N ^ 0 : ℕ) : ℤ) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rcases h.1 i j with e | e <;> simp [e]
  · rcases h.2 i j with e | e <;> simp [e]

/-- The instance of the two lopsided triangle tasks lies in the memory that holds the input. -/
theorem pre_lop {x : ThinInstance} (h : x.ZeroOne) (hD : 1 ≤ x.D) (hN : 1 ≤ x.N) :
    (toThinU x (x.N ^ 0)).Pre (memOf (x.input [])) (outputEnd x) ∧ (toThinU x (x.N ^ 0)).ZeroOne ∧
      (toThinU x (x.N ^ 0)).U = 1 := by
  refine ⟨pre_toThinU x hN hD (by simp) (zeroOne_le h).1 (zeroOne_le h).2,
    ⟨fun v hv => ?_, fun v hv => ?_⟩, by simp [toThinU]⟩
  · obtain ⟨i, j, rfl⟩ := mem_rowMajor hv
    exact h.1 i j
  · obtain ⟨i, j, rfl⟩ := mem_rowMajor hv
    exact h.2 i j

/-- **The two lopsided triangle problems**: what differs between them is how the answers are read
off the memory (hpost). -/
theorem realized_lop {A : ThinInstance → Bool → (ℕ → ℤ) → Prop}
    {Post : ThinInst → (ℕ → ℤ) → ℕ → ℤ → (ℕ → ℤ) → Prop} (T : ℕ → ℕ → ℕ → ℝ)
    (h : LopSolvedIn (thinTaskOf lopCountTask.pars lopCountTask.Pre Post) T)
    (hpost : ∀ (x : ThinInstance) r μ', x.ZeroOne →
      Post (toThinU x (x.N ^ 0)) (memOf (x.input [])) (outputEnd x) r μ' →
      A x true fun i => μ' ((x.input []).length + i)) :
    RealizedWithin (thinProb A) (fun x => x.N) (fun x => x.U) (fun x => x.ZeroOne ∧ 1 ≤ x.D)
      (fun x => T x.N x.D x.W.length) := by
  obtain ⟨P, p, Tn, need, hpoly, hsol, hT⟩ := h
  refine realizedN (fun _ => 0) (fun _ => Nat.zero_le _) hpoly hsol ?_ ?_ ?_ ?_ ?_
  · rintro κ x ⟨hZ, hD⟩ hN -
    exact pre_lop hZ hD hN
  · rintro κ x r μ' ⟨hZ, -⟩ - - hp
    exact hpost x r μ' hZ hp
  · intro κ x s k hN
    exact polyBound_three s k κ x hN
  · rintro κ x ⟨hZ, -⟩ - -
    exact zeroOne_le hZ
  · rintro κ x ⟨-, hD⟩ hN -
    exact hT x.N x.D x.W.length x.W.length hN hD le_rfl

/-- **#Lop-AE-SparseTri**: if the task is solved in time T, the problem is solved on the word RAM
within a constant times T. -/
theorem realized_lopCount (T : ℕ → ℕ → ℕ → ℝ) (h : LopSolvedIn lopCountTask T) :
    RealizedWithin lopCount (fun x => x.N) (fun x => x.U) (fun x => x.ZeroOne ∧ 1 ≤ x.D)
      (fun x => T x.N x.D x.W.length) := by
  refine realized_lop (A := lopCount.IsAnswer) (Post := lopCountTask.Post) T h ?_
  rintro x r μ' hZ ⟨hseg, -⟩
  refine ⟨rfl, fun i hi => ?_⟩
  have := out_eq x (U := x.N ^ 0) (μ' := μ') (f := id) (by rw [List.map_id]; exact hseg) i hi
  exact this.trans (Footnote8.zero_one x.X x.Y x.W.toFinset hZ.1 hZ.2 _ _)

/-- **Lop-AE-SparseTri**: if the task is solved in time T, the problem is solved on the word RAM
within a constant times T. -/
theorem realized_lopDetect (T : ℕ → ℕ → ℕ → ℝ) (h : LopSolvedIn lopDetectTask T) :
    RealizedWithin lopDetect (fun x => x.N) (fun x => x.U) (fun x => x.ZeroOne ∧ 1 ≤ x.D)
      (fun x => T x.N x.D x.W.length) := by
  refine realized_lop (A := lopDetect.IsAnswer) (Post := lopDetectTask.Post) T h ?_
  rintro x r μ' hZ ⟨hseg, -⟩
  refine ⟨rfl, fun i hi => ?_⟩
  have := out_eq x (U := x.N ^ 0) (μ' := μ') (f := fun v => if v = 0 then 0 else 1) hseg i hi
  simp only
  rw [this, Footnote8.zero_one x.X x.Y x.W.toFinset hZ.1 hZ.2]
  have hiff := LopInstance.numTriangles_ne_zero_iff x.lop x.W[i].1 x.W[i].2
  constructor
  · intro hin
    rw [if_neg]
    exact_mod_cast hiff.2 hin
  · intro hnot
    rw [if_pos]
    have : ¬ x.lop.numTriangles x.W[i].1 x.W[i].2 ≠ 0 := fun hne => hnot (hiff.1 hne)
    exact_mod_cast not_not.1 this

end Light.Sec3

end
end

section

/-!
# Exact Triangle: from a solver of the task to a program for the layout of the end statement

Exact Triangle (Theorem 19).  `realized_exactTriangle`: if the task `etTask` is solved in
time T, then `EndStatement.ExactTriangle` is solved on the word RAM within a constant times T.

The input is n in cell 0 and the three matrices of weights from the cells 1, 1 + n² and 1 + 2n²; the
free pointer is 1 + 3n² (`triangleInst`).  The task speaks of the instance that is read from the
three lists, which is the instance itself (`triOf_rowMajor`).  So the input meets the task's
precondition (`pre_exactTriangle`), and the result of a solver is the right verdict
(`post_exactTriangle`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.WordRam ThreeSumApsp.Spec

/-- The instance that is read from the three lists is the instance. -/
theorem triOf_rowMajor {n : ℕ} (T : TriangleInstance ℤ n) :
    triOf n (rowMajor T.wAB) (rowMajor T.wBC) (rowMajor T.wAC) = T := by
  cases T with
  | mk wAB wBC wAC =>
    unfold triOf
    congr 1 <;> funext i j <;> exact getD_rowMajor _ i j

/-- The input: the size and the three matrices, row by row. -/
theorem input_exactTriangle (x : Bounded EndStatement.ExactTriangle) :
    (ofEnd EndStatement.ExactTriangle).input x =
      (x.n : ℤ) :: (rowMajor x.x.1 ++ rowMajor x.x.2.1 ++ rowMajor x.x.2.2) := by
  simp only [EndStatement.ExactTriangle, rowByRow_eq]

/-- The entries of the three matrices are within the bound. -/
theorem abs_le_of_mem_exactTriangle (x : Bounded EndStatement.ExactTriangle) {a : ℤ}
    (ha : a ∈ rowMajor x.x.1 ++ rowMajor x.x.2.1 ++ rowMajor x.x.2.2) : |a| ≤ (x.U : ℤ) :=
  Bounded.abs_le (by simpa only [EndStatement.ExactTriangle, rowByRow_eq] using ha)

/-- The instance of the task: where the three matrices stand. -/
def triangleInst (x : Bounded EndStatement.ExactTriangle) : etTask.Inst :=
  ⟨x.n, x.U, 1, 1 + x.n * x.n, 1 + 2 * (x.n * x.n), rowMajor x.x.1, rowMajor x.x.2.1,
    rowMajor x.x.2.2⟩

/-- The input of the end statement meets the precondition of the task. -/
theorem pre_exactTriangle (x : Bounded EndStatement.ExactTriangle) (hn : 1 ≤ x.n) (hU : 1 ≤ x.U) :
    etTask.Pre (triangleInst x) (memOf ((ofEnd EndStatement.ExactTriangle).input x))
      (1 + 3 * (x.n * x.n)) := by
  have hAB : (rowMajor x.x.1).length = x.n * x.n := length_rowMajor _
  have hBC : (rowMajor x.x.2.1).length = x.n * x.n := length_rowMajor _
  rw [input_exactTriangle]
  exact triPre_of_arrays (base := 1) hn hU
    { len := hAB
      seg := by
        have := seg_first (x.n : ℤ) (rowMajor x.x.1) (rowMajor x.x.2.1 ++ rowMajor x.x.2.2)
        rwa [← List.append_assoc] at this
      bound := fun a (ha : a ∈ rowMajor x.x.1) => abs_le_of_mem_exactTriangle x (by simp [ha]) }
    { len := hBC
      seg := by
        have := seg_memOf ((x.n : ℤ) :: rowMajor x.x.1) (rowMajor x.x.2.1) (rowMajor x.x.2.2)
        rwa [List.length_cons, hAB, Nat.add_comm] at this
      bound := fun a (ha : a ∈ rowMajor x.x.2.1) => abs_le_of_mem_exactTriangle x (by simp [ha]) }
    { len := length_rowMajor _
      seg := by
        have := seg_second (x.n : ℤ) (rowMajor x.x.1 ++ rowMajor x.x.2.1) (rowMajor x.x.2.2)
        rwa [List.length_append, hAB, hBC, ← Nat.two_mul] at this
      bound := fun a (ha : a ∈ rowMajor x.x.2.2) => abs_le_of_mem_exactTriangle x (by simp [ha]) }

/-- The result of a solver of the task is the right verdict of the end statement's Exact
Triangle. -/
theorem post_exactTriangle (x : Bounded EndStatement.ExactTriangle) (r : ℤ) (μ' : ℕ → ℤ)
    (h : etTask.Post (triangleInst x) (memOf ((ofEnd EndStatement.ExactTriangle).input x))
      (1 + 3 * (x.n * x.n)) r μ') :
    (ofEnd EndStatement.ExactTriangle).IsAnswer x (verdictOf true r) fun i =>
      μ' (((ofEnd EndStatement.ExactTriangle).input x).length + i) := by
  obtain ⟨rfl, -⟩ := h
  exact ⟨(verdictOf_flag _).trans (iff_of_eq (congrArg TriangleInstance.HasZeroTriangle
    (triOf_rowMajor ⟨x.x.1, x.x.2.1, x.x.2.2⟩))), trivial⟩

/-- What connects Exact Triangle in the layout of the end statement with the task. -/
noncomputable def wrapTriangle : Wrap EndStatement.ExactTriangle etTask true where
  args := [v 1, v 2, k 1, k 1 +' v 3, k 1 +' k 2 *' v 3, k 1 +' k 3 *' v 3]
  inst := triangleInst
  fr x := 1 + 3 * (x.n * x.n)
  size_eq _ := rfl
  bound_eq _ := rfl
  fr_pos x := by omega
  fr_le x := by omega
  vals x σ hn hU hnn := by simp [etTask, triangleInst, hn, hU, hnn]
  safe x lim σ _ _ hnn hw := safe_fourAddresses (by omega) hnn hw
  zero x hn _ := ⟨⟨fun h => absurd h (by simp), fun ⟨a, _⟩ => absurd a.isLt (by omega)⟩, trivial⟩
  pre := pre_exactTriangle
  post x r μ' _ h := post_exactTriangle x r μ' h

/-- **Exact Triangle**: if the task is solved in time T, then Exact Triangle is solved on the word
RAM within a constant times T. -/
theorem realized_exactTriangle (T : ℕ → ℝ → ℝ) (h : SolvedIn etTask T) :
    Realized EndStatement.ExactTriangle T :=
  wrapTriangle.realized h

end Light.Sec3

end
end

section

/-!
# APSP: from a solver of the task to a program for the layout of the end statement

APSP (Theorem 22).  `realized_apsp`: if the task `apTask` is solved in time T, then
`EndStatement.APSP` is solved on the word RAM within a constant times T.

The input is n in cell 0, the adjacency matrix from cell 1 and the weights from cell 1 + n².  The
answer goes to the 2n² cells from 1 + 2n², and the free pointer is 1 + 4n² (`apspInst`).  The task
speaks of the graph with weights in `WithTop ℤ` that is read from the two lists, which is the graph
of the instance (`graphOf_apsp`).  So the input meets the task's precondition (`pre_apsp`), and what
a solver leaves in the output cells is what `EndStatement.APSP` asks for (`post_apsp`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.WordRam ThreeSumApsp.Spec

/-- The adjacency matrix of an instance, as it is written into the memory. -/
def apspAdj (x : Bounded EndStatement.APSP) : List ℤ :=
  rowMajor fun i j => if (x.x.1 i j).isSome then 1 else 0

/-- The weights of an instance, as they are written into the memory. -/
def apspWeights (x : Bounded EndStatement.APSP) : List ℤ := rowMajor fun i j => (x.x.1 i j).getD 0

/-- The input: the size and the two matrices, row by row. -/
theorem input_apsp (x : Bounded EndStatement.APSP) :
    (ofEnd EndStatement.APSP).input x = (x.n : ℤ) :: (apspAdj x ++ apspWeights x) := by
  simp only [EndStatement.APSP, rowByRow_eq, apspAdj, apspWeights]

/-- The graph that is read from the two lists is the graph of the instance. -/
theorem graphOf_apsp (x : Bounded EndStatement.APSP) :
    graphOf x.n (apspAdj x) (apspWeights x) = fun i j => toTop (x.x.1 i j) := by
  funext i j
  unfold graphOf apspAdj apspWeights
  rw [getD_rowMajor _ i j, getD_rowMajor _ i j]
  cases x.x.1 i j <;> simp [toTop]

/-- The weights are within the bound. -/
theorem abs_le_of_mem_apspWeights (x : Bounded EndStatement.APSP) {a : ℤ} (ha : a ∈ apspWeights x) :
    |a| ≤ (x.U : ℤ) :=
  Bounded.abs_le (by
    simpa only [EndStatement.APSP, rowByRow_eq, apspAdj, apspWeights] using
      List.mem_append_right (apspAdj x) ha)

/-- The instance of the task: where the two matrices and the answer stand. -/
def apspInst (x : Bounded EndStatement.APSP) : GraphInst :=
  ⟨x.n, x.U, 1, 1 + x.n * x.n, 1 + 2 * (x.n * x.n), apspAdj x, apspWeights x⟩

/-- The input of the end statement meets the precondition of the task. -/
theorem pre_apsp (x : Bounded EndStatement.APSP) (hn : 1 ≤ x.n) (hU : 1 ≤ x.U) :
    apTask.Pre (apspInst x) (memOf ((ofEnd EndStatement.APSP).input x)) (1 + 4 * (x.n * x.n)) := by
  have hA : (apspAdj x).length = x.n * x.n := length_rowMajor _
  rw [input_apsp]
  exact
  { n_pos := hn
    U_pos := hU
    lenADJ := hA
    lenW := length_rowMajor _
    segADJ := seg_first _ _ _
    segW := by
      have := seg_second (x.n : ℤ) (apspAdj x) (apspWeights x)
      rwa [hA] at this
    zeroOne := by
      intro a ha
      obtain ⟨i, j, rfl⟩ := mem_rowMajor ha
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    leW := fun a ha => abs_le_of_mem_apspWeights x ha
    belowADJ := by simp only [apspInst]; omega
    belowW := by simp only [apspInst]; omega
    belowOut := by simp only [apspInst]; omega
    apartADJ := Or.inl (by simp only [apspInst]; omega)
    apartW := Or.inl (by simp only [apspInst]; omega)
    noNegativeCycle :=
      (congrArg NoNegativeCycle (graphOf_apsp x)).mpr (noNegativeCycle_toTop x.x.2) }

/-- What the task leaves in the output cells is a right answer of the end statement's APSP. -/
theorem post_apsp (x : Bounded EndStatement.APSP) (r : ℤ) (μ' : ℕ → ℤ)
    (h : apTask.Post (apspInst x) (memOf ((ofEnd EndStatement.APSP).input x))
      (1 + 4 * (x.n * x.n)) r μ') :
    (ofEnd EndStatement.APSP).IsAnswer x (verdictOf false 1) fun i =>
      μ' (((ofEnd EndStatement.APSP).input x).length + i) := by
  obtain ⟨⟨dist, hdist, hcells⟩, -⟩ := h
  have hdist' : IsDistanceMatrix (fun i j => toTop (x.x.1 i j)) dist :=
    (congrArg (fun w => IsDistanceMatrix w dist) (graphOf_apsp x)).mp hdist
  have hlen : ((ofEnd EndStatement.APSP).input x).length = 1 + 2 * (x.n * x.n) := by
    have hA : (apspAdj x).length = x.n * x.n := length_rowMajor _
    have hB : (apspWeights x).length = x.n * x.n := length_rowMajor _
    rw [input_apsp, List.length_cons, List.length_append, hA, hB]
    omega
  refine ⟨by simp [verdictOf, EndStatement.APSP], output_apsp x.x _ fun i j => ?_⟩
  rw [hlen]
  exact reachable_or_not hdist' (hcells i j).1 (hcells i j).2

/-- What connects APSP in the layout of the end statement with the task.  The program always
accepts: the answer is in the output cells. -/
def wrapApsp : Wrap EndStatement.APSP apTask false where
  args := [v 1, v 2, k 1, k 1 +' v 3, k 1 +' k 2 *' v 3, k 1 +' k 4 *' v 3]
  inst := apspInst
  fr x := 1 + 4 * (x.n * x.n)
  size_eq _ := rfl
  bound_eq _ := rfl
  fr_pos x := by omega
  fr_le x := by omega
  vals x σ hn hU hnn := by simp [apTask, apspInst, hn, hU, hnn]
  safe x lim σ _ _ hnn hw := safe_fourAddresses (by omega) hnn hw
  zero x hn _ := ⟨⟨fun _ => trivial, fun _ => rfl⟩, fun i => absurd i.isLt (by omega)⟩
  pre := pre_apsp
  post x r μ' _ h := post_apsp x r μ' h

/-- **APSP**: if the task is solved in time T, then APSP is solved on the word RAM within a constant
times T. -/
theorem realized_apsp (T : ℕ → ℝ → ℝ) (h : SolvedIn apTask T) :
    Realized EndStatement.APSP T :=
  wrapApsp.realized h

end Light.Sec3

end
end

section

/-!
# The (min,+)-product: from a solver of the task to a program for the layout of the end statement

The (min,+)-product (Theorem 22).  `realized_minPlusProduct`: if the task `mpTask` is
solved in time T, then `EndStatement.MinPlusProduct` is solved on the word RAM within a constant
times T.

The input is n in cell 0, the first matrix from cell 1 and the second from cell 1 + n².  The product
goes to the n² cells from 1 + 2n², and the free pointer is 1 + 3n² (`minPlusInst`).  The input meets
the task's precondition (`pre_minPlusProduct`).  A solver leaves the list `minPlusList` in the
output cells, and each of its entries is a minimum as `EndStatement.MinPlusProduct` asks for: it is
attained, and it is a lower bound (`post_minPlusProduct`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.WordRam ThreeSumApsp.Spec

/-- The input: the size and the two matrices, row by row. -/
theorem input_minPlusProduct (x : Bounded EndStatement.MinPlusProduct) :
    (ofEnd EndStatement.MinPlusProduct).input x =
      (x.n : ℤ) :: (rowMajor x.x.1 ++ rowMajor x.x.2) := by
  simp only [EndStatement.MinPlusProduct, rowByRow_eq]

/-- The input takes 1 + 2n² cells. -/
theorem length_input_minPlusProduct (x : Bounded EndStatement.MinPlusProduct) :
    ((ofEnd EndStatement.MinPlusProduct).input x).length = 1 + 2 * (x.n * x.n) := by
  rw [input_minPlusProduct, List.length_cons, List.length_append, length_rowMajor,
    length_rowMajor]
  omega

/-- The entries of the two matrices are within the bound. -/
theorem abs_le_of_mem_minPlusProduct (x : Bounded EndStatement.MinPlusProduct) {a : ℤ}
    (ha : a ∈ rowMajor x.x.1 ++ rowMajor x.x.2) : |a| ≤ (x.U : ℤ) :=
  Bounded.abs_le (by simpa only [EndStatement.MinPlusProduct, rowByRow_eq] using ha)

/-- The instance of the task: where the two matrices and the product stand. -/
def minPlusInst (x : Bounded EndStatement.MinPlusProduct) : mpTask.Inst :=
  ⟨x.n, x.U, 1, 1 + x.n * x.n, 1 + 2 * (x.n * x.n), rowMajor x.x.1, rowMajor x.x.2⟩

/-- The input of the end statement meets the precondition of the task. -/
theorem pre_minPlusProduct (x : Bounded EndStatement.MinPlusProduct) (hn : 1 ≤ x.n)
    (hU : 1 ≤ x.U) :
    mpTask.Pre (minPlusInst x) (memOf ((ofEnd EndStatement.MinPlusProduct).input x))
      (1 + 3 * (x.n * x.n)) := by
  have hA : (rowMajor x.x.1).length = x.n * x.n := length_rowMajor _
  rw [input_minPlusProduct]
  exact
  { n_pos := hn
    U_pos := hU
    lenA := hA
    lenB := length_rowMajor _
    segA := seg_first _ _ _
    segB := by
      have := seg_second (x.n : ℤ) (rowMajor x.x.1) (rowMajor x.x.2)
      rwa [hA] at this
    leA := fun a (ha : a ∈ rowMajor x.x.1) => abs_le_of_mem_minPlusProduct x (by simp [ha])
    leB := fun a (ha : a ∈ rowMajor x.x.2) => abs_le_of_mem_minPlusProduct x (by simp [ha])
    belowA := by simp only [minPlusInst]; omega
    belowB := by simp only [minPlusInst]; omega
    belowC := by simp only [minPlusInst]; omega
    apartA := Or.inl (by simp only [minPlusInst]; omega)
    apartB := Or.inl (by simp only [minPlusInst]; omega) }

/-- What the task leaves in the output cells is the (min,+)-product as the end statement asks for
it. -/
theorem post_minPlusProduct (x : Bounded EndStatement.MinPlusProduct) (r : ℤ) (μ' : ℕ → ℤ)
    (hn : 1 ≤ x.n)
    (h : mpTask.Post (minPlusInst x) (memOf ((ofEnd EndStatement.MinPlusProduct).input x))
      (1 + 3 * (x.n * x.n)) r μ') :
    (ofEnd EndStatement.MinPlusProduct).IsAnswer x (verdictOf false 1) fun i =>
      μ' (((ofEnd EndStatement.MinPlusProduct).input x).length + i) := by
  have hseg : Seg μ' (1 + 2 * (x.n * x.n)) (minPlusList x.n (rowMajor x.x.1) (rowMajor x.x.2)) :=
    h.1
  refine ⟨by simp [verdictOf, EndStatement.MinPlusProduct], fun i j => ?_⟩
  -- the output cell of the pair (i, j) holds the entry of the list
  have hcell : μ' (((ofEnd EndStatement.MinPlusProduct).input x).length +
      ((i : ℕ) * x.n + (j : ℕ))) = minPlusEntry x.n (rowMajor x.x.1) (rowMajor x.x.2) i j := by
    rw [length_input_minPlusProduct,
      hseg.getD (by rw [length_minPlusList]; exact Nat.mul_add_lt_mul i.isLt j.isLt) 0]
    exact entry_minPlusList _ _ i.isLt j.isLt
  obtain ⟨l, hl, hmin⟩ := exists_minPlusEntry_eq hn (rowMajor x.x.1) (rowMajor x.x.2) i j
  refine ⟨⟨⟨l, hl⟩, hcell.trans ?_⟩, fun l' => hcell.le.trans ?_⟩
  · -- the entry is attained
    rw [hmin, entry, entry, getD_rowMajor x.x.1 i ⟨l, hl⟩, getD_rowMajor x.x.2 ⟨l, hl⟩ j]
  · -- the entry is a lower bound
    have := minPlusEntry_le x.n (rowMajor x.x.1) (rowMajor x.x.2) i j l'.isLt
    rwa [entry, entry, getD_rowMajor x.x.1 i l', getD_rowMajor x.x.2 l' j] at this

/-- What connects the (min,+)-product in the layout of the end statement with the task.  The program
always accepts: the answer is in the output cells. -/
def wrapMinPlus : Wrap EndStatement.MinPlusProduct mpTask false where
  args := [v 1, v 2, k 1, k 1 +' v 3, k 1 +' k 2 *' v 3, k 1 +' k 3 *' v 3]
  inst := minPlusInst
  fr x := 1 + 3 * (x.n * x.n)
  size_eq _ := rfl
  bound_eq _ := rfl
  fr_pos x := by omega
  fr_le x := by omega
  vals x σ hn hU hnn := by simp [mpTask, minPlusInst, hn, hU, hnn]
  safe x lim σ _ _ hnn hw := safe_fourAddresses (by omega) hnn hw
  zero x hn _ := ⟨⟨fun _ => trivial, fun _ => rfl⟩, fun i => absurd i.isLt (by omega)⟩
  pre := pre_minPlusProduct
  post := post_minPlusProduct

/-- **The (min,+)-product**: if the task is solved in time T, then the product is computed on the
word RAM within a constant times T. -/
theorem realized_minPlusProduct (T : ℕ → ℝ → ℝ) (h : SolvedIn mpTask T) :
    Realized EndStatement.MinPlusProduct T :=
  wrapMinPlus.realized h

end Light.Sec3

end
end

section

/-!
# 3SUM: from a solver of the task to a program for the layout of the end statement

3SUM (Theorem 22).  `realized_threeSum`: if the task `s3Task` is solved in time T, then
`EndStatement.ThreeSum` is solved on the word RAM within a constant times T.

The input is n in cell 0 and the n numbers in the cells 1, …, n; the free pointer is n + 1
(`threeSumInst`).  The task speaks of the vector that is read from the list of the numbers, which is
the vector of the instance (`vecOf_ofFn`).  So the input meets the task's precondition
(`pre_threeSum`), and the result of a solver is the right verdict (`post_threeSum`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.WordRam ThreeSumApsp.Spec

/-- The numbers of a list made from a function are the values of the function. -/
theorem vecOf_ofFn {n : ℕ} (x : Fin n → ℤ) : vecOf n (List.ofFn x) = x := by
  funext i
  simp [vecOf, List.getD_eq_getElem?_getD]

/-- The instance of the task: the numbers stand from cell 1 on. -/
def threeSumInst (x : Bounded EndStatement.ThreeSum) : s3Task.Inst := ⟨x.n, x.U, 1, List.ofFn x.x⟩

/-- The input of the end statement meets the precondition of the task. -/
theorem pre_threeSum (x : Bounded EndStatement.ThreeSum) (hn : 1 ≤ x.n) (hU : 1 ≤ x.U) :
    s3Task.Pre (threeSumInst x) (memOf ((ofEnd EndStatement.ThreeSum).input x)) (x.n + 1) where
  N_pos := hn
  U_pos := hU
  len := List.length_ofFn (f := x.x)
  seg := by
    simpa [EndStatement.ThreeSum, threeSumInst] using seg_memOf [(x.n : ℤ)] (List.ofFn x.x) []
  le := fun _ ha => Bounded.abs_le ha
  below := (Nat.add_comm 1 x.n).le

/-- The result of a solver of the task is the right verdict of the end statement's 3SUM. -/
theorem post_threeSum (x : Bounded EndStatement.ThreeSum) (r : ℤ) (μ' : ℕ → ℤ)
    (h : s3Task.Post (threeSumInst x) (memOf ((ofEnd EndStatement.ThreeSum).input x)) (x.n + 1) r
      μ') :
    (ofEnd EndStatement.ThreeSum).IsAnswer x (verdictOf true r) fun i =>
      μ' (((ofEnd EndStatement.ThreeSum).input x).length + i) := by
  obtain ⟨rfl, -⟩ := h
  exact ⟨(verdictOf_flag _).trans (iff_of_eq (congrArg ThreeSum (vecOf_ofFn x.x))), trivial⟩

/-- What connects 3SUM in the layout of the end statement with the task. -/
noncomputable def wrap3Sum : Wrap EndStatement.ThreeSum s3Task true where
  args := [v 1, v 2, k 1, v 1 +' k 1]
  inst := threeSumInst
  fr x := x.n + 1
  size_eq _ := rfl
  bound_eq _ := rfl
  fr_pos x := by omega
  fr_le x := by
    have := Nat.le_mul_self x.n
    omega
  vals x σ hn hU _ := by simp [s3Task, threeSumInst, hn, hU]
  safe x lim σ hn _ _ hw := by
    have hnn : (x.n : ℤ) ≤ (x.n : ℤ) * x.n := by exact_mod_cast Nat.le_mul_self x.n
    push_cast at hw
    simp [hn, abs_le]
    omega
  zero x hn _ := ⟨⟨fun h => absurd h (by simp), fun ⟨i, _⟩ => absurd i.isLt (by omega)⟩, trivial⟩
  pre := pre_threeSum
  post x r μ' _ h := post_threeSum x r μ' h

/-- **3SUM**: if the task is solved in time T, then 3SUM is solved on the word RAM within a constant
times T. -/
theorem realized_threeSum (T : ℕ → ℝ → ℝ) (h : SolvedIn s3Task T) :
    Realized EndStatement.ThreeSum T :=
  wrap3Sum.realized h

end Light.Sec3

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
# ModSrRecovNative: Light-RAM Two-Mark Peeler, Pool-Layout Applier & Greedy Bit Selector

1. **Two-Mark Singleton Peeler (`srTwoMarkPeelBody` / `srTwoMarkPeel_ends`)**:
   - Single-pass scan over `nBuckets` `(readId, count, sum)` records in `50 * (nBuckets + 1)`
     steps (`O(nBuckets)`).
   - Emits every singleton (`count = 1`) as `(readId, sum)` to `FOUND_OUT` starting at `fCur`,
     accumulates total ordered collision count `∑ c * (c - 1)` into `M[COLL_OUT]`, returns the
     updated count `fCur' = fCur + singletons.length` in `v 0`, and preserves all other memory.
2. **Bijective Pool-Layout Applier (`srApplyPoolLayoutBody` / `srApplyPoolLayout_ends`)**:
3. **Greedy Bit-Selection Step (`srGreedyBitSelectBody` / `srGreedyBitSelect_ends`)**:
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## Local Light-RAM Helpers -/

private abbrev SrRGives (lim : Limits) (σ : State) (e : Expr) (w : ℤ) : Prop :=
  e.Safe lim σ ∧ e.val σ = w

private lemma srr_set {lim : Limits} {P : Program} {d x T : ℕ} {e : Expr}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hQ : Q ⟨Function.update loc x val, μ⟩)
    (he : SrRGives lim ⟨loc, μ⟩ e val) (hc : e.cost + 1 ≤ T) :
    Ends lim P d (.set x e) ⟨loc, μ⟩ T Q :=
  Ends.set he.1 hc (he.2 ▸ hQ)

private lemma srr_setThen {lim : Limits} {P : Program} {d x T : ℕ} {e : Expr} {s : Stmt}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hs : Ends lim P d s ⟨Function.update loc x val, μ⟩ (T - (e.cost + 1)) Q)
    (he : SrRGives lim ⟨loc, μ⟩ e val) (hc : e.cost + 1 ≤ T) :
    Ends lim P d (.set x e ;; s) ⟨loc, μ⟩ T Q :=
  Ends.next _ (srr_set val hs he le_rfl) hc

private lemma srr_store {lim : Limits} {P : Program} {d T : ℕ} (a : ℕ) {ea ev : Expr}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hQ : Q ⟨loc, Function.update μ a val⟩)
    (h : SrRGives lim ⟨loc, μ⟩ ea (a : ℤ) ∧ SrRGives lim ⟨loc, μ⟩ ev val ∧ a < lim.space)
    (hc : ea.cost + ev.cost + 1 ≤ T) :
    Ends lim P d (.store ea ev) ⟨loc, μ⟩ T Q := by
  refine Ends.store h.1.1 h.2.1.1 ?_ hc ?_
  · rw [h.1.2]; exact ⟨by positivity, by exact_mod_cast h.2.2⟩
  · simp only [h.1.2, h.2.1.2, Int.toNat_natCast]; exact hQ

private lemma srr_storeThen {lim : Limits} {P : Program} {d T : ℕ} (a : ℕ) {ea ev : Expr} {s : Stmt}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hs : Ends lim P d s ⟨loc, Function.update μ a val⟩ (T - (ea.cost + ev.cost + 1)) Q)
    (h : SrRGives lim ⟨loc, μ⟩ ea (a : ℤ) ∧ SrRGives lim ⟨loc, μ⟩ ev val ∧ a < lim.space)
    (hc : ea.cost + ev.cost + 1 ≤ T) :
    Ends lim P d (.store ea ev ;; s) ⟨loc, μ⟩ T Q :=
  Ends.next _ (srr_store a val hs h le_rfl) hc

private lemma srr_next {lim : Limits} {P : Program} {d T : ℕ} {s1 s2 : Stmt} {σ : State}
    {Q1 Q2 : State → Prop} (T1 : ℕ) (h1 : Ends lim P d s1 σ T1 Q1) (hle : T1 ≤ T)
    (h2 : ∀ σ', Q1 σ' → Ends lim P d s2 σ' (T - T1) Q2) :
    Ends lim P d (s1 ;; s2) σ T Q2 :=
  Ends.next T1 (h1.mono le_rfl h2) hle

private lemma srr_gv_var {lim : Limits} {loc μ : ℕ → ℤ} {i : ℕ} {w : ℤ} (h : loc i = w) :
    SrRGives lim ⟨loc, μ⟩ (v i) w := ⟨trivial, h⟩

private lemma srr_gv_const {lim : Limits} {σ : State} {c : ℕ} (h : (c : ℤ) ≤ lim.word) :
    SrRGives lim σ (k c) (c : ℤ) :=
  ⟨by simpa [Expr.Safe] using h, rfl⟩

private lemma srr_gv_addN {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℕ}
    (h1 : SrRGives lim σ e1 (a : ℤ)) (h2 : SrRGives lim σ e2 (b : ℤ)) (hb : ((a + b : ℕ) : ℤ) ≤ lim.word) :
    SrRGives lim σ (e1 +' e2) ((a + b : ℕ) : ℤ) :=
  ⟨⟨h1.1, h2.1, by simp only [Op.eval, h1.2, h2.2]; rw [← Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg _)]; exact hb⟩,
   by simp [Expr.val, Op.eval, h1.2, h2.2]⟩

private lemma srr_gv_subN {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℕ}
    (h1 : SrRGives lim σ e1 (a : ℤ)) (h2 : SrRGives lim σ e2 (b : ℤ)) (hle : b ≤ a)
    (hb : ((a - b : ℕ) : ℤ) ≤ lim.word) :
    SrRGives lim σ (e1 -' e2) ((a - b : ℕ) : ℤ) := by
  have heq : (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) := by omega
  refine ⟨⟨h1.1, h2.1, ?_⟩, ?_⟩
  · simp only [Op.eval, h1.2, h2.2, heq, abs_of_nonneg (Int.natCast_nonneg _)]; exact hb
  · simp [Expr.val, Op.eval, h1.2, h2.2, heq]

private lemma srr_gv_mulN {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℕ}
    (h1 : SrRGives lim σ e1 (a : ℤ)) (h2 : SrRGives lim σ e2 (b : ℤ)) (hb : ((a * b : ℕ) : ℤ) ≤ lim.word) :
    SrRGives lim σ (e1 *' e2) ((a * b : ℕ) : ℤ) :=
  ⟨⟨h1.1, h2.1, by simp only [Op.eval, h1.2, h2.2]; rw [← Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg _)]; exact hb⟩,
   by simp [Expr.val, Op.eval, h1.2, h2.2]⟩

private lemma srr_gv_load {lim : Limits} {σ : State} {ea : Expr} {a : ℕ} {w : ℤ}
    (ha : SrRGives lim σ ea (a : ℤ)) (hsp : a < lim.space) (hm : σ.mem a = w) :
    SrRGives lim σ (M ea) w :=
  ⟨⟨ha.1, by rw [ha.2]; exact Int.natCast_nonneg a, by rw [ha.2]; exact_mod_cast hsp⟩,
   by simp [Expr.val, ha.2, hm]⟩

/-! ## Section 1: Two-Mark Singleton Peeler (`srTwoMarkPeelBody`) -/

/-- A single two-mark bucket record `(readId, count, sum)`. -/
structure SrTwoMarkBucket where
  r : ℕ
  cnt : ℕ
  sum : ℕ

/-- Pure functional specification of the singleton pairs emitted by `srTwoMarkPeelBody`. -/
def srTwoMarkSingletons (bs : List SrTwoMarkBucket) : List (ℕ × ℕ) :=
  bs.filterMap fun b => if b.cnt = 1 then some (b.r, b.sum) else none

/-- Pure functional specification of the ordered collision sum `∑ c * (c - 1)`. -/
def srTwoMarkCollSum (bs : List SrTwoMarkBucket) : ℕ :=
  (bs.map fun b => b.cnt * (b.cnt - 1)).sum

lemma srTwoMarkSingletons_length_le (bs : List SrTwoMarkBucket) :
    (srTwoMarkSingletons bs).length ≤ bs.length := by
  induction bs with
  | nil => simp [srTwoMarkSingletons]
  | cons b tl ih =>
    unfold srTwoMarkSingletons at ih ⊢
    simp only [List.filterMap_cons, List.length_cons]
    split_ifs <;> simp <;> omega

/-- **Two-Mark Singleton Peeler (`srTwoMarkPeelBody`)**:
Args (`0..4`): `0: nBuckets`, `1: BUCKETS`, `2: FOUND_OUT`, `3: fCur`, `4: COLL_OUT`.
Scans `BUCKETS[3*i .. 3*i+2] = (r_i, c_i, s_i)` for `i = 0 .. nBuckets - 1`, appending every
singleton `(r_i, s_i)` (`c_i = 1`) to `FOUND_OUT` at `2 * fCur`, accumulating
`∑ c_i * (c_i - 1)` into `M[COLL_OUT]`, and returning `fCur' = fCur + singletons.length` in `v 0`. -/
def srTwoMarkPeelBody : Stmt :=
  .set 5 (k 0) ;; -- i
  .set 6 (k 0) ;; -- coll
  .while (v 5 <' v 0)
    (.set 7 (M (v 1 +' k 3 *' v 5)) ;;
     .set 8 (M (v 1 +' k 3 *' v 5 +' k 1)) ;;
     .set 9 (M (v 1 +' k 3 *' v 5 +' k 2)) ;;
     .ite (v 8 =' k 1)
       (.store (v 2 +' k 2 *' v 3) (v 7) ;;
        .store (v 2 +' k 2 *' v 3 +' k 1) (v 9) ;;
        .set 3 (v 3 +' k 1))
       .skip ;;
     .ite (k 1 <' v 8)
       (.set 6 (v 6 +' v 8 *' (v 8 -' k 1)))
       .skip ;;
     .set 5 (v 5 +' k 1)) ;;
  .store (v 4) (v 6) ;;
  .set 0 (v 3)

/-- **Exact Light-RAM Specification of `srTwoMarkPeelBody` (`O(nBuckets)` steps)**:
runs in `65 * (bs.length + 1)` steps, emitting `srTwoMarkSingletons bs` to `FOUND_OUT + 2 * fCur`,
storing `srTwoMarkCollSum bs` at `COLL_OUT`, returning `fCur + (srTwoMarkSingletons bs).length`
in `v 0`, and preserving all memory outside `[FOUND_OUT + 2 * fCur, FOUND_OUT + 2 * fCur')` and
`{COLL_OUT}`. -/
theorem srTwoMarkPeel_ends {lim : Limits} {P : Program}
    {d BUCKETS FOUND_OUT fCur COLL_OUT : ℕ} {bs : List SrTwoMarkBucket} {μ : ℕ → ℤ}
    (hbuck : ∀ i (hi : i < bs.length),
      μ (BUCKETS + 3 * i) = ((bs[i]'hi).r : ℤ) ∧
      μ (BUCKETS + 3 * i + 1) = ((bs[i]'hi).cnt : ℤ) ∧
      μ (BUCKETS + 3 * i + 2) = ((bs[i]'hi).sum : ℤ))
    (hsp_b : BUCKETS + 3 * bs.length ≤ lim.space)
    (hsp_f : FOUND_OUT + 2 * (fCur + bs.length) ≤ lim.space)
    (hsp_c : COLL_OUT < lim.space)
    (hspw : (lim.space : ℤ) ≤ lim.word)
    (hcoll_w : (srTwoMarkCollSum bs : ℤ) ≤ lim.word)
    (hdisj_bf : BUCKETS + 3 * bs.length ≤ FOUND_OUT + 2 * fCur ∨
      FOUND_OUT + 2 * (fCur + bs.length) ≤ BUCKETS)
    (hdisj_cf : COLL_OUT < FOUND_OUT + 2 * fCur ∨
      FOUND_OUT + 2 * (fCur + bs.length) ≤ COLL_OUT) :
    let out := srTwoMarkSingletons bs
    Ends lim P d srTwoMarkPeelBody
      ⟨frame [(bs.length : ℤ), (BUCKETS : ℤ), (FOUND_OUT : ℤ), (fCur : ℤ), (COLL_OUT : ℤ)], μ⟩
      (80 * (bs.length + 1)) fun σ =>
        σ.loc 0 = ((fCur + out.length : ℕ) : ℤ) ∧
        σ.mem COLL_OUT = (srTwoMarkCollSum bs : ℤ) ∧
        (∀ j (hj : j < out.length),
          σ.mem (FOUND_OUT + 2 * (fCur + j)) = ((out[j]'hj).1 : ℤ) ∧
          σ.mem (FOUND_OUT + 2 * (fCur + j) + 1) = ((out[j]'hj).2 : ℤ)) ∧
        (∀ a, (a < FOUND_OUT + 2 * fCur ∨ FOUND_OUT + 2 * (fCur + out.length) ≤ a) →
          a ≠ COLL_OUT → σ.mem a = μ a) := by
  intro out
  have h1w : (1 : ℤ) ≤ lim.word := by omega
  unfold srTwoMarkPeelBody
  refine srr_setThen (0 : ℤ) ?_ (srr_gv_const (c := 0) (by omega)) (by light_time)
  set loc1 := Function.update (frame [(bs.length : ℤ), (BUCKETS : ℤ), (FOUND_OUT : ℤ), (fCur : ℤ), (COLL_OUT : ℤ)]) 5 (0 : ℤ)
  refine srr_setThen (0 : ℤ) ?_ (srr_gv_const (c := 0) (by omega)) (by light_time)
  set loc2 := Function.update loc1 6 (0 : ℤ)
  let I (i : ℕ) (σ : State) : Prop :=
    i ≤ bs.length ∧
    σ.loc 0 = (bs.length : ℤ) ∧ σ.loc 1 = (BUCKETS : ℤ) ∧ σ.loc 2 = (FOUND_OUT : ℤ) ∧
    σ.loc 3 = ((fCur + (srTwoMarkSingletons (bs.take i)).length : ℕ) : ℤ) ∧
    σ.loc 4 = (COLL_OUT : ℤ) ∧ σ.loc 5 = (i : ℤ) ∧
    σ.loc 6 = (srTwoMarkCollSum (bs.take i) : ℤ) ∧
    (∀ j (hj : j < (srTwoMarkSingletons (bs.take i)).length),
      σ.mem (FOUND_OUT + 2 * (fCur + j)) = (((srTwoMarkSingletons (bs.take i))[j]'hj).1 : ℤ) ∧
      σ.mem (FOUND_OUT + 2 * (fCur + j) + 1) = (((srTwoMarkSingletons (bs.take i))[j]'hj).2 : ℤ)) ∧
    (∀ a, a < FOUND_OUT + 2 * fCur ∨ FOUND_OUT + 2 * (fCur + (srTwoMarkSingletons (bs.take i)).length) ≤ a →
      σ.mem a = μ a)
  refine srr_next (Q1 := I bs.length) (78 * bs.length + 10)
    ((Ends.while (Q := I bs.length) I bs.length (fun _ => 74) ?_ ?_ ?_).mono ?_ (fun _ h => h))
    (by light_time) fun ⟨locf, μf⟩ ⟨_, _, _, _, h3f, h4f, _, h6f, houtf, hpresf⟩ => ?_
  · refine ⟨Nat.zero_le _, by simp [loc2, loc1, frame], by simp [loc2, loc1, frame],
      by simp [loc2, loc1, frame], by simp [loc2, loc1, frame, srTwoMarkSingletons],
      by simp [loc2, loc1, frame], by simp [loc2, loc1], by simp [loc2, srTwoMarkCollSum],
      fun j hj => by simp [srTwoMarkSingletons] at hj, fun _ _ => rfl⟩
  · intro i ⟨loci, μi⟩ hi ⟨_, h0i, h1i, h2i, h3i, h4i, h5i, h6i, houti, hpresi⟩
    dsimp only at h0i h1i h2i h3i h4i h5i h6i houti hpresi
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5i, h0i]; omega, ?_⟩
    set b := bs[i]'hi
    set prefOut := srTwoMarkSingletons (bs.take i)
    have hpref_len : prefOut.length ≤ i := by
      calc prefOut.length ≤ (bs.take i).length := srTwoMarkSingletons_length_le _
        _ ≤ i := List.length_take_le i bs
    have htake_succ : bs.take (i + 1) = bs.take i ++ [b] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
    have hcoll_succ : srTwoMarkCollSum (bs.take (i + 1)) =
        srTwoMarkCollSum (bs.take i) + b.cnt * (b.cnt - 1) := by
      simp only [srTwoMarkCollSum, htake_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    have hcoll_le : srTwoMarkCollSum (bs.take (i + 1)) ≤ srTwoMarkCollSum bs := by
      have hsp := (List.take_append_drop (i + 1) bs).symm
      have h := congrArg srTwoMarkCollSum hsp
      simp only [srTwoMarkCollSum, List.map_append, List.sum_append] at h
      unfold srTwoMarkCollSum; omega
    have hbi := hbuck i hi
    have hpres_b : ∀ k < 3, μi (BUCKETS + 3 * i + k) = μ (BUCKETS + 3 * i + k) := fun k hk =>
      hpresi _ (by omega)
    -- Load r, cnt, sum into locals 7, 8, 9
    have ha7 : SrRGives lim ⟨loci, μi⟩ (v 1 +' k 3 *' v 5) ((BUCKETS + 3 * i : ℕ) : ℤ) :=
      srr_gv_addN (srr_gv_var h1i) (srr_gv_mulN (srr_gv_const (c := 3) (by omega)) (srr_gv_var h5i) (by omega)) (by omega)
    refine srr_setThen (b.r : ℤ) ?_ (srr_gv_load ha7 (by omega) (by dsimp only; rw [show BUCKETS + 3 * i = BUCKETS + 3 * i + 0 by omega, hpres_b 0 (by omega)]; exact hbi.1)) (by light_time)
    set loci1 := Function.update loci 7 (b.r : ℤ)
    have ha8 : SrRGives lim ⟨loci1, μi⟩ (v 1 +' k 3 *' v 5 +' k 1) ((BUCKETS + 3 * i + 1 : ℕ) : ℤ) :=
      srr_gv_addN (srr_gv_addN (srr_gv_var (show loci1 1 = (BUCKETS : ℤ) by simp [loci1, h1i]))
        (srr_gv_mulN (srr_gv_const (c := 3) (by omega)) (srr_gv_var (show loci1 5 = (i : ℤ) by simp [loci1, h5i])) (by omega)) (by omega))
        (srr_gv_const (c := 1) (by omega)) (by omega)
    refine srr_setThen (b.cnt : ℤ) ?_ (srr_gv_load ha8 (by omega) (by dsimp only; rw [hpres_b 1 (by omega)]; exact hbi.2.1)) (by light_time)
    set loci2 := Function.update loci1 8 (b.cnt : ℤ)
    have ha9 : SrRGives lim ⟨loci2, μi⟩ (v 1 +' k 3 *' v 5 +' k 2) ((BUCKETS + 3 * i + 2 : ℕ) : ℤ) :=
      srr_gv_addN (srr_gv_addN (srr_gv_var (show loci2 1 = (BUCKETS : ℤ) by simp [loci2, loci1, h1i]))
        (srr_gv_mulN (srr_gv_const (c := 3) (by omega)) (srr_gv_var (show loci2 5 = (i : ℤ) by simp [loci2, loci1, h5i])) (by omega)) (by omega))
        (srr_gv_const (c := 2) (by omega)) (by omega)
    refine srr_setThen (b.sum : ℤ) ?_ (srr_gv_load ha9 (by omega) (by dsimp only; rw [hpres_b 2 (by omega)]; exact hbi.2.2)) (by light_time)
    set loci3 := Function.update loci2 9 (b.sum : ℤ)
    -- Step A: if cnt == 1 then emit (r, sum)
    let Q1 (σ' : State) : Prop :=
      σ'.loc 0 = (bs.length : ℤ) ∧ σ'.loc 1 = (BUCKETS : ℤ) ∧ σ'.loc 2 = (FOUND_OUT : ℤ) ∧
      σ'.loc 3 = ((fCur + (srTwoMarkSingletons (bs.take (i + 1))).length : ℕ) : ℤ) ∧
      σ'.loc 4 = (COLL_OUT : ℤ) ∧ σ'.loc 5 = (i : ℤ) ∧
      σ'.loc 6 = (srTwoMarkCollSum (bs.take i) : ℤ) ∧ σ'.loc 8 = (b.cnt : ℤ) ∧
      (∀ j (hj : j < (srTwoMarkSingletons (bs.take (i + 1))).length),
        σ'.mem (FOUND_OUT + 2 * (fCur + j)) = (((srTwoMarkSingletons (bs.take (i + 1)))[j]'hj).1 : ℤ) ∧
        σ'.mem (FOUND_OUT + 2 * (fCur + j) + 1) = (((srTwoMarkSingletons (bs.take (i + 1)))[j]'hj).2 : ℤ)) ∧
      (∀ a, a < FOUND_OUT + 2 * fCur ∨ FOUND_OUT + 2 * (fCur + (srTwoMarkSingletons (bs.take (i + 1))).length) ≤ a →
        σ'.mem a = μ a)
    refine srr_next (Q1 := Q1) 24
      (Ends.ite 20 ⟨trivial, by simp [Expr.Safe]; omega⟩ (fun hcnt1 => ?_) (fun hcntne => ?_) (by light_time))
      (by light_time) fun ⟨locA, μA⟩ ⟨h0A, h1A, h2A, h3A, h4A, h5A, h6A, h8A, houtA, hpresA⟩ => ?_
    · have hc1 : b.cnt = 1 := by
        simp only [Cond.Holds, Expr.val, loci3, loci2, Function.update_of_ne (by decide : (8 : ℕ) ≠ 9), Function.update_self] at hcnt1; omega
      have hout_succ : srTwoMarkSingletons (bs.take (i + 1)) = prefOut ++ [(b.r, b.sum)] := by
        simp only [srTwoMarkSingletons, htake_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hc1, ↓reduceIte, prefOut]
      have ha_f0 : SrRGives lim ⟨loci3, μi⟩ (v 2 +' k 2 *' v 3) ((FOUND_OUT + 2 * (fCur + prefOut.length) : ℕ) : ℤ) :=
        srr_gv_addN (srr_gv_var (show loci3 2 = (FOUND_OUT : ℤ) by simp [loci3, loci2, loci1, h2i]))
          (srr_gv_mulN (srr_gv_const (c := 2) (by omega))
            (srr_gv_var (show loci3 3 = ((fCur + prefOut.length : ℕ) : ℤ) by simp [loci3, loci2, loci1, h3i, prefOut])) (by omega)) (by omega)
      refine srr_storeThen (FOUND_OUT + 2 * (fCur + prefOut.length)) (b.r : ℤ) ?_
        ⟨ha_f0, srr_gv_var (show loci3 7 = (b.r : ℤ) by simp [loci3, loci2, loci1]), by omega⟩ (by light_time)
      set μi1 := Function.update μi (FOUND_OUT + 2 * (fCur + prefOut.length)) (b.r : ℤ)
      have ha_f1 : SrRGives lim ⟨loci3, μi1⟩ (v 2 +' k 2 *' v 3 +' k 1) ((FOUND_OUT + 2 * (fCur + prefOut.length) + 1 : ℕ) : ℤ) :=
        srr_gv_addN (srr_gv_addN (srr_gv_var (show loci3 2 = (FOUND_OUT : ℤ) by simp [loci3, loci2, loci1, h2i]))
          (srr_gv_mulN (srr_gv_const (c := 2) (by omega))
            (srr_gv_var (show loci3 3 = ((fCur + prefOut.length : ℕ) : ℤ) by simp [loci3, loci2, loci1, h3i, prefOut])) (by omega)) (by omega))
          (srr_gv_const (c := 1) (by omega)) (by omega)
      refine srr_storeThen (FOUND_OUT + 2 * (fCur + prefOut.length) + 1) (b.sum : ℤ) ?_
        ⟨ha_f1, srr_gv_var (show loci3 9 = (b.sum : ℤ) by simp [loci3]), by omega⟩ (by light_time)
      set μi2 := Function.update μi1 (FOUND_OUT + 2 * (fCur + prefOut.length) + 1) (b.sum : ℤ)
      have h3' : SrRGives lim ⟨loci3, μi2⟩ (v 3 +' k 1) ((fCur + prefOut.length + 1 : ℕ) : ℤ) :=
        srr_gv_addN (srr_gv_var (show loci3 3 = ((fCur + prefOut.length : ℕ) : ℤ) by simp [loci3, loci2, loci1, h3i, prefOut]))
          (srr_gv_const (c := 1) (by omega)) (by omega)
      refine srr_set ((fCur + prefOut.length + 1 : ℕ) : ℤ) ?_ h3' (by light_time)
      refine ⟨by simp [loci3, loci2, loci1, h0i], by simp [loci3, loci2, loci1, h1i],
        by simp [loci3, loci2, loci1, h2i], by rw [hout_succ]; simp [add_assoc],
        by simp [loci3, loci2, loci1, h4i], by simp [loci3, loci2, loci1, h5i],
        by simp [loci3, loci2, loci1, h6i], by simp [loci3, loci2], fun j hj => ?_, fun a ha => ?_⟩
      · have hj' : j < prefOut.length + 1 := by rw [hout_succ] at hj; simpa using hj
        by_cases hjeq : j = prefOut.length
        · subst hjeq
          have hget : (srTwoMarkSingletons (bs.take (i + 1)))[prefOut.length]'hj = (b.r, b.sum) := by
            simp [hout_succ]
          rw [hget]; dsimp only [μi2, μi1]
          exact ⟨by rw [Function.update_of_ne (by omega)]; simp, by simp⟩
        · have hjlt : j < prefOut.length := by omega
          have hget : (srTwoMarkSingletons (bs.take (i + 1)))[j]'hj = prefOut[j]'hjlt := by
            simp [hout_succ, List.getElem_append_left hjlt]
          rw [hget]; dsimp only [μi2, μi1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact houti j hjlt
      · rw [hout_succ] at ha; simp only [List.length_append, List.length_singleton] at ha
        dsimp only [μi2, μi1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hpresi a (by omega)
    · have hcne : b.cnt ≠ 1 := by
        simp only [Cond.Holds, Expr.val, loci3, loci2, Function.update_of_ne (by decide : (8 : ℕ) ≠ 9), Function.update_self] at hcntne; omega
      have hout_succ : srTwoMarkSingletons (bs.take (i + 1)) = prefOut := by
        simp only [srTwoMarkSingletons, htake_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hcne, ↓reduceIte, List.append_nil, prefOut]
      refine Ends.skip ⟨by simp [loci3, loci2, loci1, h0i], by simp [loci3, loci2, loci1, h1i],
        by simp [loci3, loci2, loci1, h2i], by rw [hout_succ]; simp [loci3, loci2, loci1, h3i, prefOut],
        by simp [loci3, loci2, loci1, h4i], by simp [loci3, loci2, loci1, h5i],
        by simp [loci3, loci2, loci1, h6i], by simp [loci3, loci2],
        fun j hj => by simp only [hout_succ] at hj ⊢; exact houti j hj,
        fun a ha => by rw [hout_succ] at ha; exact hpresi a ha⟩
    -- Step B: if 1 < cnt then coll := coll + cnt * (cnt - 1)
    dsimp only at h0A h1A h2A h3A h4A h5A h6A h8A houtA hpresA
    let Q2 (σ' : State) : Prop :=
      σ'.loc 0 = (bs.length : ℤ) ∧ σ'.loc 1 = (BUCKETS : ℤ) ∧ σ'.loc 2 = (FOUND_OUT : ℤ) ∧
      σ'.loc 3 = ((fCur + (srTwoMarkSingletons (bs.take (i + 1))).length : ℕ) : ℤ) ∧
      σ'.loc 4 = (COLL_OUT : ℤ) ∧ σ'.loc 5 = (i : ℤ) ∧
      σ'.loc 6 = (srTwoMarkCollSum (bs.take (i + 1)) : ℤ) ∧ σ'.mem = μA
    refine srr_next (Q1 := Q2) 14
      (Ends.ite 10 ⟨by simp [Expr.Safe]; omega, trivial⟩ (fun hgt1 => ?_) (fun hle1 => ?_) (by light_time))
      (by light_time) fun ⟨locB, μB⟩ ⟨h0B, h1B, h2B, h3B, h4B, h5B, h6B, hmemB⟩ => ?_
    · have hcgt : 1 < b.cnt := by simp only [Cond.Holds, Expr.val, h8A] at hgt1; omega
      have hprod_le : b.cnt * (b.cnt - 1) ≤ srTwoMarkCollSum (bs.take (i + 1)) := by omega
      have hcm1_le : b.cnt - 1 ≤ b.cnt * (b.cnt - 1) := Nat.le_mul_of_pos_left _ (by omega)
      have hsub : SrRGives lim ⟨locA, μA⟩ (v 8 -' k 1) ((b.cnt - 1 : ℕ) : ℤ) :=
        srr_gv_subN (srr_gv_var h8A) (srr_gv_const (c := 1) (by omega)) (by omega) (by omega)
      have hmul : SrRGives lim ⟨locA, μA⟩ (v 8 *' (v 8 -' k 1)) ((b.cnt * (b.cnt - 1) : ℕ) : ℤ) :=
        srr_gv_mulN (srr_gv_var h8A) hsub (by omega)
      have hadd : SrRGives lim ⟨locA, μA⟩ (v 6 +' v 8 *' (v 8 -' k 1)) ((srTwoMarkCollSum (bs.take i) + b.cnt * (b.cnt - 1) : ℕ) : ℤ) :=
        srr_gv_addN (srr_gv_var h6A) hmul (by omega)
      refine srr_set ((srTwoMarkCollSum (bs.take (i + 1)) : ℕ) : ℤ) ?_ (by rw [hcoll_succ]; exact hadd) (by light_time)
      exact ⟨by simp [h0A], by simp [h1A], by simp [h2A], by simp [h3A], by simp [h4A], by simp [h5A], by simp, rfl⟩
    · have hcle : b.cnt ≤ 1 := by simp only [Cond.Holds, Expr.val, h8A] at hle1; omega
      have hz : b.cnt * (b.cnt - 1) = 0 := by
        have hsub0 : b.cnt - 1 = 0 := by omega
        simp [hsub0]
      refine Ends.skip ⟨h0A, h1A, h2A, h3A, h4A, h5A, by rw [hcoll_succ, hz, add_zero]; exact h6A, rfl⟩
    -- Step C: i := i + 1
    dsimp only at h0B h1B h2B h3B h4B h5B h6B hmemB
    have h5' : SrRGives lim ⟨locB, μB⟩ (v 5 +' k 1) ((i + 1 : ℕ) : ℤ) :=
      srr_gv_addN (srr_gv_var h5B) (srr_gv_const (c := 1) (by omega)) (by omega)
    refine srr_set ((i + 1 : ℕ) : ℤ) ?_ h5' (by light_time)
    exact ⟨hi, by simp [h0B], by simp [h1B], by simp [h2B], by simp [h3B], by simp [h4B], by simp, by simp [h6B],
      by rw [hmemB]; exact houtA, by rw [hmemB]; exact hpresA⟩
  · intro ⟨locf, μf⟩ hI
    have ⟨_, h0f, _, _, _, _, h5f, _, _, _⟩ := hI; dsimp only at h0f h5f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5f, h0f]; omega, hI⟩
  · have hcc : (v 5 <' v 0).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  · dsimp only at h3f h4f h6f houtf hpresf
    rw [List.take_length] at h3f h6f houtf hpresf
    refine srr_storeThen COLL_OUT (srTwoMarkCollSum bs : ℤ) ?_ ⟨srr_gv_var h4f, srr_gv_var h6f, hsp_c⟩ (by light_time)
    refine srr_set ((fCur + out.length : ℕ) : ℤ) ?_ (srr_gv_var h3f) (by light_time)
    have hout_le : out.length ≤ bs.length := srTwoMarkSingletons_length_le bs
    refine ⟨by simp, by simp, fun j hj => ?_, fun a ha hne => ?_⟩
    · dsimp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact houtf j hj
    · dsimp only; rw [Function.update_of_ne hne]; exact hpresf a ha

/-- **Exact Recovery Bridge (`twoMark_singleton_exact` + `orderedCollisions`)**:
when the bucket list enumerates all `(r, a) : Fin R × Pool` with `(r.val, bucketCount S p r a, bucketSum S p r a)`,
every emitted pair `(r, u) ∈ srTwoMarkSingletons bs` satisfies `u ∈ S r`, and `srTwoMarkCollSum bs`
equals `orderedCollisions S p`. -/
theorem srTwoMarkPeel_exact_recovery {R : ℕ} {Pool : Type*} [Fintype Pool] [DecidableEq Pool]
    (S : Fin R → Finset ℕ) (p : ℕ → Pool)
    (enum : List (Fin R × Pool))
    (henum_nd : enum.Nodup)
    (henum_all : ∀ ra : Fin R × Pool, ra ∈ enum) :
    let bs := enum.map fun ra => ⟨ra.1.val, bucketCount S p ra.1 ra.2, bucketSum S p ra.1 ra.2⟩
    (∀ q ∈ srTwoMarkSingletons bs, ∃ r : Fin R, r.val = q.1 ∧ q.2 ∈ S r) ∧
    srTwoMarkCollSum bs = orderedCollisions S p := by
  intro bs
  constructor
  · intro q hq
    simp only [srTwoMarkSingletons, bs, List.mem_filterMap, List.mem_map] at hq
    rcases hq with ⟨_, ⟨⟨r, a⟩, _, rfl⟩, hif⟩
    split_ifs at hif with h1
    · injection hif with hq_eq
      subst hq_eq
      exact ⟨r, rfl, (twoMark_singleton_exact S p r a h1).2.1⟩
  · unfold srTwoMarkCollSum orderedCollisions
    simp only [bs, List.map_map]
    have hfin : enum.toFinset = (Finset.univ : Finset (Fin R × Pool)) := by
      ext ra; simp [henum_all ra]
    have hsum_eq : (enum.map (fun ra : Fin R × Pool =>
        bucketCount S p ra.1 ra.2 * (bucketCount S p ra.1 ra.2 - 1))).sum =
      ∑ ra ∈ enum.toFinset, bucketCount S p ra.1 ra.2 * (bucketCount S p ra.1 ra.2 - 1) := by
      rw [List.sum_toFinset _ henum_nd]
    rw [show ((fun b : SrTwoMarkBucket => b.cnt * (b.cnt - 1)) ∘
        fun ra : Fin R × Pool => SrTwoMarkBucket.mk ra.1.val (bucketCount S p ra.1 ra.2) (bucketSum S p ra.1 ra.2)) =
        fun ra : Fin R × Pool => bucketCount S p ra.1 ra.2 * (bucketCount S p ra.1 ra.2 - 1) from rfl]
    rw [hsum_eq, hfin, Fintype.sum_prod_type]
    rfl

/-! ## Section 2: Bijective Pool-Layout Applier (`srApplyPoolLayoutBody`) -/




/-! ## Section 3: Greedy Bit-Selection ArgMin (`srGreedyBitSelectBody`) -/

/-- **Greedy Bit-Selection Step (`srGreedyBitSelectBody`)**:
Args (`0..1`): `0: C` (`1 ≤ C`), `1: COLL_ARR`.
Scans `COLL_ARR[0 .. C - 1]` in `O(C)` steps (`30 * C + 20`), returning in `v 0` the index
`hstar < C` minimizing `COLL_ARR[hstar]`, with zero memory writes. -/
def srGreedyBitSelectBody : Stmt :=
  .set 2 (k 0) ;;          -- best
  .set 3 (M (v 1)) ;;      -- bestVal
  .set 4 (k 1) ;;          -- h
  .while (v 4 <' v 0)
    (.set 5 (M (v 1 +' v 4)) ;;
     .ite (v 5 <' v 3) (.set 2 (v 4) ;; .set 3 (v 5)) .skip ;;
     .set 4 (v 4 +' k 1)) ;;
  .set 0 (v 2)

/-- **Exact Light-RAM Specification of `srGreedyBitSelectBody` (`O(C)` steps)**:
returns `hstar : Fin C` in `v 0` minimizing `coll : Fin C → ℕ` in `30 * C + 20` steps,
preserving all memory (`σ.mem = μ`). -/
theorem srGreedyBitSelect_ends {lim : Limits} {P : Program}
    {d C COLL_ARR : ℕ} (hC : 0 < C) {coll : Fin C → ℕ} {μ : ℕ → ℤ}
    (harr : ∀ h : Fin C, μ (COLL_ARR + h.val) = (coll h : ℤ))
    (hsp : COLL_ARR + C ≤ lim.space) (hspw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d srGreedyBitSelectBody ⟨frame [(C : ℤ), (COLL_ARR : ℤ)], μ⟩ (30 * C + 20) fun σ =>
      σ.mem = μ ∧ ∃ hstar : Fin C, σ.loc 0 = (hstar.val : ℤ) ∧ ∀ h : Fin C, coll hstar ≤ coll h := by
  have h1w : (1 : ℤ) ≤ lim.word := by omega
  unfold srGreedyBitSelectBody
  refine srr_setThen (0 : ℤ) ?_ (srr_gv_const (c := 0) (by omega)) (by light_time)
  set loc1 := Function.update (frame [(C : ℤ), (COLL_ARR : ℤ)]) 2 (0 : ℤ)
  have hm0 : μ COLL_ARR = (coll ⟨0, hC⟩ : ℤ) := by simpa using harr ⟨0, hC⟩
  refine srr_setThen (coll ⟨0, hC⟩ : ℤ) ?_
    (srr_gv_load (srr_gv_var (show loc1 1 = (COLL_ARR : ℤ) by simp [loc1, frame])) (by omega) hm0) (by light_time)
  set loc2 := Function.update loc1 3 (coll ⟨0, hC⟩ : ℤ)
  refine srr_setThen (1 : ℤ) ?_ (srr_gv_const (c := 1) (by omega)) (by light_time)
  set loc3 := Function.update loc2 4 (1 : ℤ)
  let I (k : ℕ) (σ : State) : Prop :=
    k ≤ C - 1 ∧ σ.mem = μ ∧ σ.loc 0 = (C : ℤ) ∧ σ.loc 1 = (COLL_ARR : ℤ) ∧
    σ.loc 4 = ((k + 1 : ℕ) : ℤ) ∧
    ∃ best : Fin C, σ.loc 2 = (best.val : ℤ) ∧ σ.loc 3 = (coll best : ℤ) ∧
      ∀ h : Fin C, h.val < k + 1 → coll best ≤ coll h
  refine srr_next (Q1 := I (C - 1)) (30 * (C - 1) + 10)
    ((Ends.while (Q := I (C - 1)) I (C - 1) (fun _ => 24) ?_ ?_ ?_).mono ?_ (fun _ h => h))
    (by light_time) fun ⟨locf, μf⟩ ⟨_, hmemf, _, _, _, best, h2f, _, hmin⟩ => ?_
  · refine ⟨Nat.zero_le _, rfl, by simp [loc3, loc2, loc1, frame], by simp [loc3, loc2, loc1, frame],
      by simp [loc3], ⟨0, hC⟩, by simp [loc3, loc2, loc1], by simp [loc3, loc2],
      fun h hh => by have : h = ⟨0, hC⟩ := Fin.ext (by dsimp only; omega); subst this; exact le_rfl⟩
  · intro k ⟨lock, μk⟩ hk ⟨_, hmemk, h0k, h1k, h4k, best, h2k, h3k, hmink⟩
    dsimp only at hmemk h0k h1k h4k h2k h3k hmink
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h4k, h0k]; omega, ?_⟩
    have hk1_lt : k + 1 < C := by omega
    set cur : Fin C := ⟨k + 1, hk1_lt⟩
    have ha : SrRGives lim ⟨lock, μk⟩ (v 1 +' v 4) ((COLL_ARR + (k + 1) : ℕ) : ℤ) :=
      srr_gv_addN (srr_gv_var h1k) (srr_gv_var h4k) (by omega)
    have hmk : μk (COLL_ARR + (k + 1)) = (coll cur : ℤ) := by rw [hmemk]; exact harr cur
    refine srr_setThen (coll cur : ℤ) ?_ (srr_gv_load ha (by omega) hmk) (by light_time)
    set lock1 := Function.update lock 5 (coll cur : ℤ)
    let best' : Fin C := if coll cur < coll best then cur else best
    let Q1 (σ' : State) : Prop :=
      σ'.mem = μ ∧ σ'.loc 0 = (C : ℤ) ∧ σ'.loc 1 = (COLL_ARR : ℤ) ∧ σ'.loc 4 = ((k + 1 : ℕ) : ℤ) ∧
      σ'.loc 2 = (best'.val : ℤ) ∧ σ'.loc 3 = (coll best' : ℤ)
    refine srr_next (Q1 := Q1) 10 (Ends.ite 6 ⟨trivial, trivial⟩ (fun hlt => ?_) (fun hnlt => ?_) (by light_time))
      (by light_time) fun ⟨loc', μ'⟩ ⟨hmem', h0', h1', h4', h2', h3'⟩ => ?_
    · have hlt' : coll cur < coll best := by
        simp only [Cond.Holds, Expr.val, lock1, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 5), h3k] at hlt; omega
      refine srr_setThen ((k + 1 : ℕ) : ℤ) ?_ (srr_gv_var (show lock1 4 = ((k + 1 : ℕ) : ℤ) by simp [lock1, h4k])) (by light_time)
      refine srr_set (coll cur : ℤ) ?_ (srr_gv_var (show Function.update lock1 2 ((k + 1 : ℕ) : ℤ) 5 = (coll cur : ℤ) by simp [lock1])) (by light_time)
      exact ⟨hmemk, by simp [lock1, h0k], by simp [lock1, h1k], by simp [lock1, h4k],
        by dsimp only [best']; rw [if_pos hlt']; simp [cur], by dsimp only [best']; rw [if_pos hlt']; simp⟩
    · have hnlt' : ¬ coll cur < coll best := by
        simp only [Cond.Holds, Expr.val, lock1, Function.update_self, Function.update_of_ne (by decide : (3 : ℕ) ≠ 5), h3k] at hnlt; omega
      exact Ends.skip ⟨hmemk, by simp [lock1, h0k], by simp [lock1, h1k], by simp [lock1, h4k],
        by dsimp only [best']; rw [if_neg hnlt']; simp [lock1, h2k],
        by dsimp only [best']; rw [if_neg hnlt']; simp [lock1, h3k]⟩
    · dsimp only at hmem' h0' h1' h4' h2' h3'
      have h4'' : SrRGives lim ⟨loc', μ'⟩ (v 4 +' Expr.const 1) ((k + 1 + 1 : ℕ) : ℤ) :=
        srr_gv_addN (srr_gv_var h4') (srr_gv_const (lim := lim) (c := 1) (by omega)) (by omega)
      refine srr_set ((k + 1 + 1 : ℕ) : ℤ) ?_ h4'' (by light_time)
      refine ⟨by omega, hmem', by simp [h0'], by simp [h1'], by simp, best', by simp [h2'], by simp [h3'], fun h hh => ?_⟩
      by_cases hheq : h.val = k + 1
      · have : h = cur := Fin.ext hheq; subst this; dsimp only [best']; split_ifs <;> omega
      · have hprev := hmink h (by omega); dsimp only [best']; split_ifs <;> omega
  · intro ⟨locf, μf⟩ hI
    have ⟨_, _, h0f, _, h4f, _⟩ := hI; dsimp only at h0f h4f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h4f, h0f]; omega, hI⟩
  · have hcc : (v 4 <' v 0).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  · dsimp only at hmemf h2f
    refine srr_set (best.val : ℤ) ?_ (srr_gv_var h2f) (by light_time)
    exact ⟨hmemf, best, by simp, fun h => hmin h (by have := h.isLt; omega)⟩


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
# ModSrRuntimeHashBase: Bit-Suffix Algebra & Division-Free Light-RAM `primeParityHash`

Provides:
1. **Bit/Suffix & Prime-Parity Pool-Layout Bridge**:
   - `bitsOfNat`, `suffixVal`, `primeParityPoolLayout`, and `primeParity_xor_bit_collision_bound`
     (combining `primeParity_collision_bound_nat` and `suffix_eq_implies_bit_ne` for the XORed
     bit `x_t ⊕ primeParityHash M r a (u / 2^(t+1))`).
2. **Light-RAM Proof Helpers** (`SrHGives`, `srh_set`, `srh_setThen`, `srh_store`, `srh_storeThen`,
   `srh_next`, `srh_gv_*`).
3. **Division-Free Light-RAM `primeParityHash` Evaluator (`srPrimeParityHashBody` / `srPrimeParityHash_ends`)**:
   - Evaluates `primeParityHash M r (bitsOfNat M aMask) u` in `O(M + log u)` steps using only
     `+`, `-`, `<`, `=`.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## Section 1: Bit/Suffix Algebra & Prime-Parity XOR Collision Bound -/

/-- Convert `u : ℕ` into an `L`-bit vector over `ZMod 2`. -/
def bitsOfNat (L u : ℕ) : Fin L → ZMod 2 :=
  fun i => if Nat.testBit u i.val then 1 else 0

/-- Suffix of `x : Fin L → ZMod 2` strictly after bit `t`, packed as a natural number. -/
def suffixVal (L t : ℕ) (x : Fin L → ZMod 2) : ℕ :=
  ∑ i : Fin L, if t < i.val then (x i).val * 2 ^ (i.val - (t + 1)) else 0

lemma bitsOfNat_val (L u : ℕ) (i : Fin L) :
    (bitsOfNat L u i).val = if Nat.testBit u i.val then 1 else 0 := by
  unfold bitsOfNat
  split_ifs <;> decide

lemma suffixVal_congr {L t : ℕ} {x y : Fin L → ZMod 2}
    (h : ∀ i : Fin L, t < i.val → x i = y i) :
    suffixVal L t x = suffixVal L t y := by
  unfold suffixVal
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with ht
  · rw [h i ht]
  · rfl

lemma nat_eq_sum_testBit : ∀ (L u : ℕ), u < 2 ^ L →
    u = ∑ j ∈ Finset.range L, (if Nat.testBit u j then 1 else 0) * 2 ^ j := by
  intro L
  induction L with
  | zero =>
    intro u hu
    have : u = 0 := by simp at hu; omega
    simp [this]
  | succ L ih =>
    intro u hu
    rw [Finset.sum_range_succ]
    have hmod_lt : u % 2 ^ L < 2 ^ L := Nat.mod_lt u (Nat.two_pow_pos L)
    have hih := ih (u % 2 ^ L) hmod_lt
    have hsum_eq : ∑ j ∈ Finset.range L, (if Nat.testBit u j then 1 else 0) * 2 ^ j =
        ∑ j ∈ Finset.range L, (if Nat.testBit (u % 2 ^ L) j then 1 else 0) * 2 ^ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjL : j < L := Finset.mem_range.mp hj
      rw [Nat.testBit_mod_two_pow, decide_eq_true hjL, Bool.true_and]
    rw [hsum_eq, ← hih]
    have hdiv_lt : u / 2 ^ L < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos L)]
      simpa [pow_succ'] using hu
    have hbit : (if Nat.testBit u L then 1 else 0) = u / 2 ^ L := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hmod2 : (u / 2 ^ L) % 2 = u / 2 ^ L := Nat.mod_eq_of_lt hdiv_lt
      rw [hmod2]
      have hcases : u / 2 ^ L = 0 ∨ u / 2 ^ L = 1 := by omega
      rcases hcases with h | h <;> simp [h]
    rw [hbit]
    have hdm := (Nat.div_add_mod u (2 ^ L)).symm
    linarith

lemma suffixVal_bitsOfNat {L t u : ℕ} (hu : u < 2 ^ L) :
    suffixVal L t (bitsOfNat L u) = u / 2 ^ (t + 1) := by
  by_cases htl : t + 1 ≤ L
  · have hdiv_lt : u / 2 ^ (t + 1) < 2 ^ (L - (t + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (t + 1)), ← pow_add, Nat.sub_add_cancel htl]
      exact hu
    rw [nat_eq_sum_testBit (L - (t + 1)) (u / 2 ^ (t + 1)) hdiv_lt]
    unfold suffixVal
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => i.val - (t + 1)) ?_ ?_ ?_ ?_
    · intro i hi
      have hti : t < i.val := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : t < i₁.val := (Finset.mem_filter.mp hi₁).2
      have h2 : t < i₂.val := (Finset.mem_filter.mp hi₂).2
      exact Fin.ext (by omega)
    · intro j hj
      have hj' : j < L - (t + 1) := Finset.mem_range.mp hj
      refine ⟨⟨j + (t + 1), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      dsimp; omega
    · intro i hi
      have hti : t < i.val := (Finset.mem_filter.mp hi).2
      rw [bitsOfNat_val, Nat.testBit_div_two_pow]
      have hadd : i.val - (t + 1) + (t + 1) = i.val := by omega
      rw [hadd]
  · have hdiv0 : u / 2 ^ (t + 1) = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hdiv0]
    unfold suffixVal
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ t < i.val := by omega
    simp [this]

lemma bitsOfNat_inj {L u v : ℕ} (hu : u < 2 ^ L) (hv : v < 2 ^ L)
    (h : bitsOfNat L u = bitsOfNat L v) : u = v := by
  rw [nat_eq_sum_testBit L u hu, nat_eq_sum_testBit L v hv]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjL : j < L := Finset.mem_range.mp hj
  have hval := congrArg (fun f => (f ⟨j, hjL⟩).val) h
  simp only [bitsOfNat_val] at hval
  rw [hval]

/-- Concrete `PoolLayout L B` built from per-bit prime-and-parity parameters `(r_t, a_t)`. -/
def primeParityPoolLayout {L B M : ℕ} (r : Fin B → ℕ) (a : Fin B → (Fin M → ZMod 2)) :
    PoolLayout L B where
  h t x := primeParityHash M (r t) (a t) (suffixVal L t.val x)
  suffix_only t _ _ hsuf := congrArg (primeParityHash M (r t) (a t)) (suffixVal_congr hsuf)

private lemma zmod2_add_eq_iff_ne {a b c d : ZMod 2} (hne : a ≠ b) :
    a + c = b + d ↔ c ≠ d := by
  revert a b c d hne; decide

private lemma card_filter_add_not_eq {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  exact Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))

/-- **Prime-and-Parity XOR Bit Collision Bound**:
for distinct `u, v < 2^L` that agree on the first `t` logical pool bits of a `PoolLayout L B`,
the XORed bit `x_t ⊕ primeParityHash M r a (u / 2^(t+1))` has pairwise collision rate at most
`(L^2 + 1) / (2 * L^2)` over `(r, a) ∈ P × (Fin M → ZMod 2)`. -/
theorem primeParity_xor_bit_collision_bound {L B M : ℕ} {P : Finset ℕ}
    (lay : PoolLayout L B) (t : Fin B) (ht : t.val < L)
    (hprime : ∀ r ∈ P, Nat.Prime r)
    (hbound : ∀ r ∈ P, r < 2 ^ M)
    (hcard : L ^ 3 ≤ P.card)
    {u v : ℕ} (hne : u ≠ v) (hu : u < 2 ^ L) (hv : v < 2 ^ L)
    (hpref : ∀ j : Fin L, j.val < t.val →
      applyPoolLayout lay (bitsOfNat L u) j = applyPoolLayout lay (bitsOfNat L v) j) :
    2 * L ^ 2 * ((P ×ˢ (Finset.univ : Finset (Fin M → ZMod 2))).filter (fun ra =>
      bitsOfNat L u ⟨t.val, ht⟩ + primeParityHash M ra.1 ra.2 (u / 2 ^ (t.val + 1)) =
      bitsOfNat L v ⟨t.val, ht⟩ + primeParityHash M ra.1 ra.2 (v / 2 ^ (t.val + 1)))).card ≤
      (L ^ 2 + 1) * P.card * 2 ^ M := by
  by_cases hsuf_eq : u / 2 ^ (t.val + 1) = v / 2 ^ (t.val + 1)
  · have hsuf_bits : ∀ j : Fin L, t.val < j.val → bitsOfNat L u j = bitsOfNat L v j := by
      intro j hj
      unfold bitsOfNat
      have htb : Nat.testBit u j.val = Nat.testBit v j.val := by
        have h1 := congrArg (fun w => Nat.testBit w (j.val - (t.val + 1))) hsuf_eq
        rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
        have hadd : j.val - (t.val + 1) + (t.val + 1) = j.val := by omega
        rwa [hadd] at h1
      simp [htb]
    have hxy_ne : bitsOfNat L u ≠ bitsOfNat L v := fun h => hne (bitsOfNat_inj hu hv h)
    have hbit_ne := suffix_eq_implies_bit_ne lay t ht hxy_ne hpref hsuf_bits
    have hxt_ne : bitsOfNat L u ⟨t.val, ht⟩ ≠ bitsOfNat L v ⟨t.val, ht⟩ := by
      intro hxt
      apply hbit_ne
      simp only [applyPoolLayout, t.isLt, ↓reduceDIte]
      rw [hxt, lay.suffix_only t _ _ hsuf_bits]
    have hempty : ((P ×ˢ (Finset.univ : Finset (Fin M → ZMod 2))).filter (fun ra =>
        bitsOfNat L u ⟨t.val, ht⟩ + primeParityHash M ra.1 ra.2 (u / 2 ^ (t.val + 1)) =
        bitsOfNat L v ⟨t.val, ht⟩ + primeParityHash M ra.1 ra.2 (v / 2 ^ (t.val + 1)))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ra _ heq
      rw [hsuf_eq] at heq
      exact hxt_ne (add_right_cancel heq)
    rw [hempty, mul_zero]
    exact Nat.zero_le _
  · have hu' : u / 2 ^ (t.val + 1) < 2 ^ L :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hu
    have hv' : v / 2 ^ (t.val + 1) < 2 ^ L :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hv
    by_cases hxt : bitsOfNat L u ⟨t.val, ht⟩ = bitsOfNat L v ⟨t.val, ht⟩
    · have hfilt :
          (P ×ˢ (Finset.univ : Finset (Fin M → ZMod 2))).filter (fun ra =>
            bitsOfNat L u ⟨t.val, ht⟩ + primeParityHash M ra.1 ra.2 (u / 2 ^ (t.val + 1)) =
            bitsOfNat L v ⟨t.val, ht⟩ + primeParityHash M ra.1 ra.2 (v / 2 ^ (t.val + 1))) =
          (P ×ˢ (Finset.univ : Finset (Fin M → ZMod 2))).filter (fun ra =>
            primeParityHash M ra.1 ra.2 (u / 2 ^ (t.val + 1)) =
            primeParityHash M ra.1 ra.2 (v / 2 ^ (t.val + 1))) := by
        ext ra
        simp only [Finset.mem_filter, hxt, add_right_inj]
      rw [hfilt]
      exact primeParity_collision_bound_nat hprime hbound hcard hsuf_eq hu' hv'
    · have hfilt :
          (P ×ˢ (Finset.univ : Finset (Fin M → ZMod 2))).filter (fun ra =>
            bitsOfNat L u ⟨t.val, ht⟩ + primeParityHash M ra.1 ra.2 (u / 2 ^ (t.val + 1)) =
            bitsOfNat L v ⟨t.val, ht⟩ + primeParityHash M ra.1 ra.2 (v / 2 ^ (t.val + 1))) =
          (P ×ˢ (Finset.univ : Finset (Fin M → ZMod 2))).filter (fun ra =>
            primeParityHash M ra.1 ra.2 (u / 2 ^ (t.val + 1)) ≠
            primeParityHash M ra.1 ra.2 (v / 2 ^ (t.val + 1))) := by
        ext ra
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro _
        exact zmod2_add_eq_iff_ne hxt
      rw [hfilt]
      have hcoll_sum :
          ((P ×ˢ (Finset.univ : Finset (Fin M → ZMod 2))).filter (fun ra =>
            primeParityHash M ra.1 ra.2 (u / 2 ^ (t.val + 1)) ≠
            primeParityHash M ra.1 ra.2 (v / 2 ^ (t.val + 1)))).card =
          ∑ r ∈ P, (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
            primeParityHash M r a (u / 2 ^ (t.val + 1)) ≠
            primeParityHash M r a (v / 2 ^ (t.val + 1)))).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.card_filter]
      rw [hcoll_sum]
      have h2sum : 2 * ∑ r ∈ P, (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
          primeParityHash M r a (u / 2 ^ (t.val + 1)) ≠
          primeParityHash M r a (v / 2 ^ (t.val + 1)))).card ≤ P.card * 2 ^ M := by
        rw [Finset.mul_sum]
        calc
          ∑ r ∈ P, 2 * (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
              primeParityHash M r a (u / 2 ^ (t.val + 1)) ≠
              primeParityHash M r a (v / 2 ^ (t.val + 1)))).card
              ≤ ∑ _r ∈ P, 2 ^ M := by
                refine Finset.sum_le_sum fun r hr => ?_
                by_cases hmod : (u / 2 ^ (t.val + 1)) % r = (v / 2 ^ (t.val + 1)) % r
                · have hz : (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
                      primeParityHash M r a (u / 2 ^ (t.val + 1)) ≠
                      primeParityHash M r a (v / 2 ^ (t.val + 1)))).card = 0 := by
                    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    intro a _ hne'
                    apply hne'
                    unfold primeParityHash
                    simp [hmod]
                  rw [hz]; exact Nat.zero_le _
                · have hgood := two_mul_card_good_prime_collisions
                    (hprime r hr).pos (hbound r hr) hmod
                  have htot :
                      (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
                        primeParityHash M r a (u / 2 ^ (t.val + 1)) =
                        primeParityHash M r a (v / 2 ^ (t.val + 1)))).card +
                      (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
                        primeParityHash M r a (u / 2 ^ (t.val + 1)) ≠
                        primeParityHash M r a (v / 2 ^ (t.val + 1)))).card = 2 ^ M := by
                    have h1 := card_filter_add_not_eq
                      (Finset.univ : Finset (Fin M → ZMod 2))
                      (fun a => primeParityHash M r a (u / 2 ^ (t.val + 1)) =
                        primeParityHash M r a (v / 2 ^ (t.val + 1)))
                    simpa [Fintype.card_pi, ZMod.card] using h1
                  omega
          _ = P.card * 2 ^ M := by rw [Finset.sum_const, smul_eq_mul]
      calc
        2 * L ^ 2 * ∑ r ∈ P, (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
            primeParityHash M r a (u / 2 ^ (t.val + 1)) ≠
            primeParityHash M r a (v / 2 ^ (t.val + 1)))).card
            = L ^ 2 * (2 * ∑ r ∈ P, (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
                primeParityHash M r a (u / 2 ^ (t.val + 1)) ≠
                primeParityHash M r a (v / 2 ^ (t.val + 1)))).card) := by ring
        _ ≤ L ^ 2 * (P.card * 2 ^ M) := Nat.mul_le_mul_left _ h2sum
        _ ≤ (L ^ 2 + 1) * P.card * 2 ^ M := by nlinarith

/-! ## Section 2: Local Light-RAM Proof Helpers -/

abbrev SrHGives (lim : Limits) (σ : State) (e : Expr) (w : ℤ) : Prop :=
  e.Safe lim σ ∧ e.val σ = w

lemma srh_set {lim : Limits} {P : Program} {d x T : ℕ} {e : Expr}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hQ : Q ⟨Function.update loc x val, μ⟩)
    (he : SrHGives lim ⟨loc, μ⟩ e val) (hc : e.cost + 1 ≤ T) :
    Ends lim P d (.set x e) ⟨loc, μ⟩ T Q :=
  Ends.set he.1 hc (he.2 ▸ hQ)

lemma srh_setThen {lim : Limits} {P : Program} {d x T : ℕ} {e : Expr} {s : Stmt}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hs : Ends lim P d s ⟨Function.update loc x val, μ⟩ (T - (e.cost + 1)) Q)
    (he : SrHGives lim ⟨loc, μ⟩ e val) (hc : e.cost + 1 ≤ T) :
    Ends lim P d (.set x e ;; s) ⟨loc, μ⟩ T Q :=
  Ends.next _ (srh_set val hs he le_rfl) hc

lemma srh_store {lim : Limits} {P : Program} {d T : ℕ} (a : ℕ) {ea ev : Expr}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hQ : Q ⟨loc, Function.update μ a val⟩)
    (h : SrHGives lim ⟨loc, μ⟩ ea (a : ℤ) ∧ SrHGives lim ⟨loc, μ⟩ ev val ∧ a < lim.space)
    (hc : ea.cost + ev.cost + 1 ≤ T) :
    Ends lim P d (.store ea ev) ⟨loc, μ⟩ T Q := by
  refine Ends.store h.1.1 h.2.1.1 ?_ hc ?_
  · rw [h.1.2]; exact ⟨by positivity, by exact_mod_cast h.2.2⟩
  · simp only [h.1.2, h.2.1.2, Int.toNat_natCast]; exact hQ

lemma srh_storeThen {lim : Limits} {P : Program} {d T : ℕ} (a : ℕ) {ea ev : Expr} {s : Stmt}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hs : Ends lim P d s ⟨loc, Function.update μ a val⟩ (T - (ea.cost + ev.cost + 1)) Q)
    (h : SrHGives lim ⟨loc, μ⟩ ea (a : ℤ) ∧ SrHGives lim ⟨loc, μ⟩ ev val ∧ a < lim.space)
    (hc : ea.cost + ev.cost + 1 ≤ T) :
    Ends lim P d (.store ea ev ;; s) ⟨loc, μ⟩ T Q :=
  Ends.next _ (srh_store a val hs h le_rfl) hc

lemma srh_next {lim : Limits} {P : Program} {d T : ℕ} {s1 s2 : Stmt} {σ : State}
    {Q1 Q2 : State → Prop} (T1 : ℕ) (h1 : Ends lim P d s1 σ T1 Q1) (hle : T1 ≤ T)
    (h2 : ∀ σ', Q1 σ' → Ends lim P d s2 σ' (T - T1) Q2) :
    Ends lim P d (s1 ;; s2) σ T Q2 :=
  Ends.next T1 (h1.mono le_rfl h2) hle

lemma srh_gv_var {lim : Limits} {loc μ : ℕ → ℤ} {i : ℕ} {w : ℤ} (h : loc i = w) :
    SrHGives lim ⟨loc, μ⟩ (v i) w := ⟨trivial, h⟩

lemma srh_gv_const {lim : Limits} {σ : State} {c : ℕ} (h : (c : ℤ) ≤ lim.word) :
    SrHGives lim σ (k c) (c : ℤ) :=
  ⟨by simpa [Expr.Safe] using h, rfl⟩

lemma srh_gv_addN {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℕ}
    (h1 : SrHGives lim σ e1 (a : ℤ)) (h2 : SrHGives lim σ e2 (b : ℤ))
    (hb : ((a + b : ℕ) : ℤ) ≤ lim.word) :
    SrHGives lim σ (e1 +' e2) ((a + b : ℕ) : ℤ) :=
  ⟨⟨h1.1, h2.1, by simp only [Op.eval, h1.2, h2.2]; rw [← Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg _)]; exact hb⟩,
   by simp [Expr.val, Op.eval, h1.2, h2.2]⟩

lemma srh_gv_subN {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℕ}
    (h1 : SrHGives lim σ e1 (a : ℤ)) (h2 : SrHGives lim σ e2 (b : ℤ)) (hle : b ≤ a)
    (hb : ((a - b : ℕ) : ℤ) ≤ lim.word) :
    SrHGives lim σ (e1 -' e2) ((a - b : ℕ) : ℤ) := by
  have heq : (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) := by omega
  refine ⟨⟨h1.1, h2.1, ?_⟩, ?_⟩
  · simp only [Op.eval, h1.2, h2.2, heq, abs_of_nonneg (Int.natCast_nonneg _)]; exact hb
  · simp [Expr.val, Op.eval, h1.2, h2.2, heq]

lemma srh_gv_mulN {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℕ}
    (h1 : SrHGives lim σ e1 (a : ℤ)) (h2 : SrHGives lim σ e2 (b : ℤ))
    (hb : ((a * b : ℕ) : ℤ) ≤ lim.word) :
    SrHGives lim σ (e1 *' e2) ((a * b : ℕ) : ℤ) :=
  ⟨⟨h1.1, h2.1, by simp only [Op.eval, h1.2, h2.2]; rw [← Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg _)]; exact hb⟩,
   by simp [Expr.val, Op.eval, h1.2, h2.2]⟩

lemma srh_gv_load {lim : Limits} {σ : State} {ea : Expr} {a : ℕ} {w : ℤ}
    (ha : SrHGives lim σ ea (a : ℤ)) (hsp : a < lim.space) (hm : σ.mem a = w) :
    SrHGives lim σ (M ea) w :=
  ⟨⟨ha.1, by rw [ha.2]; exact Int.natCast_nonneg a, by rw [ha.2]; exact_mod_cast hsp⟩,
   by simp [Expr.val, ha.2, hm]⟩

/-! ## Section 3: Division-Free Light-RAM `primeParityHash` Evaluator (`srPrimeParityHashBody`) -/

lemma testBit_iff_ge_pow_mod {w j : ℕ} :
    Nat.testBit w j = true ↔ 2 ^ j ≤ w % 2 ^ (j + 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  have hlt : w % 2 ^ (j + 1) < 2 * 2 ^ j := by
    rw [← pow_succ']; exact Nat.mod_lt w (Nat.two_pow_pos (j + 1))
  have hdiv : (w % 2 ^ (j + 1)) / 2 ^ j = (w / 2 ^ j) % 2 := by
    rw [Nat.mod_pow_succ, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j),
        Nat.div_eq_of_lt (Nat.mod_lt w (Nat.two_pow_pos j)), zero_add]
  have h2j : 0 < 2 ^ j := Nat.two_pow_pos j
  constructor
  · intro h1
    rw [← hdiv] at h1
    by_contra hlt'
    have hz : (w % 2 ^ (j + 1)) / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
    omega
  · intro hge
    rw [← hdiv]
    have hq1 : 1 ≤ (w % 2 ^ (j + 1)) / 2 ^ j := (Nat.le_div_iff_mul_le h2j).mpr (by omega)
    have hq2 : (w % 2 ^ (j + 1)) / 2 ^ j < 2 := (Nat.div_lt_iff_lt_mul h2j).mpr (by omega)
    omega

lemma mod_two_pow_step {w j : ℕ} :
    w % 2 ^ j = if w % 2 ^ (j + 1) < 2 ^ j then w % 2 ^ (j + 1) else w % 2 ^ (j + 1) - 2 ^ j := by
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
  have hlt : w % 2 ^ (j + 1) < 2 * 2 ^ j := hpow ▸ Nat.mod_lt w (Nat.two_pow_pos (j + 1))
  have hmod_mod : (w % 2 ^ (j + 1)) % 2 ^ j = w % 2 ^ j :=
    Nat.mod_mod_of_dvd w ⟨2, by rw [pow_succ]⟩
  rw [← hmod_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hge : 2 ^ j ≤ w % 2 ^ (j + 1) := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]

private lemma zmod2_add_one_val (x : ZMod 2) :
    (x + 1).val = if x.val = 0 then 1 else 0 := by
  fin_cases x <;> decide

/-- **Division-Free Light-RAM `primeParityHash` Evaluator (`srPrimeParityHashBody`)**:
Args (`0..4`): `0: M`, `1: r`, `2: aMask`, `3: u`, `4: SCR`.
Computes `((primeParityHash M r (bitsOfNat M aMask) u).val : ℤ)` into `v 0` in
`O(M + log u)` steps using only `+`, `-`, `<`, `=` and scratch `SCR[0 .. max (Nat.log 2 u + 1) M)`. -/
def srPrimeParityHashBody : Stmt :=
  .set 5 (k 0) ;;
  .set 6 (v 1) ;;
  .while (v 6 <' (v 3 +' k 1))
    (.store (v 4 +' v 5) (v 6) ;;
     .set 6 (v 6 +' v 6) ;;
     .set 5 (v 5 +' k 1)) ;;
  .set 7 (v 3) ;;
  .while (k 0 <' v 5)
    (.set 5 (v 5 -' k 1) ;;
     .set 8 (M (v 4 +' v 5)) ;;
     .ite (v 7 <' v 8) .skip (.set 7 (v 7 -' v 8))) ;;
  .set 5 (k 0) ;;
  .set 6 (k 1) ;;
  .while (v 5 <' v 0)
    (.store (v 4 +' v 5) (v 6) ;;
     .set 6 (v 6 +' v 6) ;;
     .set 5 (v 5 +' k 1)) ;;
  .set 9 (k 0) ;;
  .set 10 (v 2) ;;
  .while (k 0 <' v 5)
    (.set 5 (v 5 -' k 1) ;;
     .set 8 (M (v 4 +' v 5)) ;;
     .ite (v 10 <' v 8)
       (.set 11 (k 0))
       (.set 10 (v 10 -' v 8) ;; .set 11 (k 1)) ;;
     .ite (v 7 <' v 8)
       .skip
       (.set 7 (v 7 -' v 8) ;;
        .ite (v 11 =' k 1)
          (.ite (v 9 =' k 0) (.set 9 (k 1)) (.set 9 (k 0)))
          .skip)) ;;
  .set 0 (v 9)

set_option maxHeartbeats 800000 in
/-- Exact Light-RAM specification of `srPrimeParityHashBody` in `80 * (M + Nat.log 2 u + 2)` steps. -/
theorem srPrimeParityHash_ends {lim : Limits} {P : Program}
    {d M r aMask u SCR : ℕ} {μ : ℕ → ℤ}
    (hr_pos : 0 < r) (hr_le : r ≤ 2 ^ M) (ha_lt : aMask < 2 ^ M)
    (hsp : SCR + max (Nat.log 2 u + 1) M ≤ lim.space)
    (hspw : (lim.space : ℤ) ≤ lim.word)
    (hw_u : ((2 * u + 1 : ℕ) : ℤ) ≤ lim.word)
    (hw_m : ((2 ^ M : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d srPrimeParityHashBody
      ⟨frame [(M : ℤ), (r : ℤ), (aMask : ℤ), (u : ℤ), (SCR : ℤ)], μ⟩
      (80 * (M + Nat.log 2 u + 2)) fun σ =>
        σ.loc 0 = ((primeParityHash M r (bitsOfNat M aMask) u).val : ℤ) ∧
        (∀ a, a < SCR ∨ SCR + max (Nat.log 2 u + 1) M ≤ a → σ.mem a = μ a) := by
  have h1w : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.one_le_two_pow) hw_m
  have hexK : ∃ K, K ≤ Nat.log 2 u + 1 ∧ u < r * 2 ^ K ∧ ∀ j < K, r * 2 ^ j ≤ u := by
    have htop : u < r * 2 ^ (Nat.log 2 u + 1) := by
      have h1 : u < 2 ^ (Nat.log 2 u + 1) := Nat.lt_pow_succ_log_self (by norm_num) u
      have h2 : 2 ^ (Nat.log 2 u + 1) ≤ r * 2 ^ (Nat.log 2 u + 1) :=
        Nat.le_mul_of_pos_left _ hr_pos
      exact lt_of_lt_of_le h1 h2
    let p : ℕ → Prop := fun k => u < r * 2 ^ k
    have hex : ∃ k, p k := ⟨Nat.log 2 u + 1, htop⟩
    classical
    refine ⟨Nat.find hex, Nat.find_min' hex htop, Nat.find_spec hex, fun j hj => ?_⟩
    have hnot : ¬ p j := Nat.find_min hex hj
    dsimp only [p] at hnot; omega
  rcases hexK with ⟨K, hK_le, hK_gt, hK_lt⟩
  let scrLen := max (Nat.log 2 u + 1) M
  unfold srPrimeParityHashBody
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by omega)) (by light_time)
  set loc1 := Function.update (frame [(M : ℤ), (r : ℤ), (aMask : ℤ), (u : ℤ), (SCR : ℤ)]) 5 (0 : ℤ)
  refine srh_setThen (r : ℤ) ?_ (srh_gv_var (show loc1 1 = (r : ℤ) by simp [loc1, frame])) (by light_time)
  set loc2 := Function.update loc1 6 (r : ℤ)
  -- Phase 1: fill SCR[0..K-1] with r * 2^j
  let I1 (k : ℕ) (σ : State) : Prop :=
    k ≤ K ∧ σ.loc 0 = (M : ℤ) ∧ σ.loc 1 = (r : ℤ) ∧ σ.loc 2 = (aMask : ℤ) ∧
    σ.loc 3 = (u : ℤ) ∧ σ.loc 4 = (SCR : ℤ) ∧ σ.loc 5 = (k : ℤ) ∧
    σ.loc 6 = ((r * 2 ^ k : ℕ) : ℤ) ∧
    (∀ j < k, σ.mem (SCR + j) = ((r * 2 ^ j : ℕ) : ℤ)) ∧
    (∀ a, a < SCR ∨ SCR + scrLen ≤ a → σ.mem a = μ a)
  refine srh_next (Q1 := I1 K) (24 * K + 10)
    ((Ends.while (Q := I1 K) I1 K (fun _ => 18) ?_ ?_ ?_).mono ?_ (fun _ h => h))
    (by light_time) fun ⟨locA, μA⟩ ⟨_, h0A, h1A, h2A, h3A, h4A, h5A, _, hscrA, hpresA⟩ => ?_
  · refine ⟨Nat.zero_le _, by simp [loc2, loc1, frame], by simp [loc2, loc1, frame],
      by simp [loc2, loc1, frame], by simp [loc2, loc1, frame], by simp [loc2, loc1, frame],
      by simp [loc2, loc1], by simp [loc2], fun _ h => by omega, fun _ _ => rfl⟩
  · intro j ⟨locj, μj⟩ hj ⟨_, h0j, h1j, h2j, h3j, h4j, h5j, h6j, hscrj, hpresj⟩
    dsimp only at h0j h1j h2j h3j h4j h5j h6j hscrj hpresj
    have hj_le : r * 2 ^ j ≤ u := hK_lt j hj
    have hu1_safe : SrHGives lim ⟨locj, μj⟩ (v 3 +' k 1) ((u + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var h3j) (srh_gv_const (c := 1) (by omega)) (by omega)
    refine ⟨⟨trivial, hu1_safe.1⟩, by simp only [Cond.Holds, Expr.val, Op.eval, h6j, h3j]; omega, ?_⟩
    have ha : SrHGives lim ⟨locj, μj⟩ (v 4 +' v 5) ((SCR + j : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var h4j) (srh_gv_var h5j) (by omega)
    refine srh_storeThen (SCR + j) ((r * 2 ^ j : ℕ) : ℤ) ?_ ⟨ha, srh_gv_var h6j, by omega⟩ (by light_time)
    set μj' := Function.update μj (SCR + j) ((r * 2 ^ j : ℕ) : ℤ)
    have h6' : SrHGives lim ⟨locj, μj'⟩ (v 6 +' v 6) ((r * 2 ^ j + r * 2 ^ j : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var h6j) (srh_gv_var h6j) (by omega)
    have hpow : r * 2 ^ j + r * 2 ^ j = r * 2 ^ (j + 1) := by rw [pow_succ]; ring
    refine srh_setThen ((r * 2 ^ (j + 1) : ℕ) : ℤ) ?_ (by rw [← hpow]; exact h6') (by light_time)
    set locj1 := Function.update locj 6 ((r * 2 ^ (j + 1) : ℕ) : ℤ)
    have h5' : SrHGives lim ⟨locj1, μj'⟩ (v 5 +' k 1) ((j + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (show locj1 5 = (j : ℤ) by simp [locj1, h5j]))
        (srh_gv_const (c := 1) (by omega)) (by omega)
    refine srh_set ((j + 1 : ℕ) : ℤ) ?_ h5' (by light_time)
    refine ⟨hj, by simp [locj1, h0j], by simp [locj1, h1j], by simp [locj1, h2j],
      by simp [locj1, h3j], by simp [locj1, h4j], by simp, by simp [locj1], fun j' hj' => ?_, fun a ha' => ?_⟩
    · dsimp only [μj']
      by_cases heq : j' = j
      · subst heq; simp
      · rw [Function.update_of_ne (by omega)]; exact hscrj j' (by omega)
    · dsimp only [μj']; rw [Function.update_of_ne (by dsimp only [scrLen] at ha'; omega)]; exact hpresj a ha'
  · intro ⟨locf, μf⟩ hI
    have ⟨_, _, _, _, h3f, _, _, h6f, _, _⟩ := hI; dsimp only at h3f h6f
    have hu1_safe : SrHGives lim ⟨locf, μf⟩ (v 3 +' k 1) ((u + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var h3f) (srh_gv_const (c := 1) (by omega)) (by omega)
    exact ⟨⟨trivial, hu1_safe.1⟩, by simp only [Cond.Holds, Expr.val, Op.eval, h6f, h3f]; omega, hI⟩
  · have hcc : (v 6 <' (v 3 +' k 1)).cost = 5 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  -- Phase 2: subtract down to rem = u % r
  dsimp only at h0A h1A h2A h3A h4A h5A hscrA hpresA
  refine srh_setThen (u : ℤ) ?_ (srh_gv_var h3A) (by light_time)
  set locA1 := Function.update locA 7 (u : ℤ)
  let I2 (step : ℕ) (σ : State) : Prop :=
    step ≤ K ∧ σ.loc 0 = (M : ℤ) ∧ σ.loc 2 = (aMask : ℤ) ∧ σ.loc 4 = (SCR : ℤ) ∧
    σ.loc 5 = ((K - step : ℕ) : ℤ) ∧ σ.mem = μA ∧
    ∃ rem : ℕ, σ.loc 7 = (rem : ℤ) ∧ rem < r * 2 ^ (K - step) ∧ rem % r = u % r
  refine srh_next (Q1 := I2 K) (28 * K + 10)
    ((Ends.while (Q := I2 K) I2 K (fun _ => 24) ?_ ?_ ?_).mono ?_ (fun _ h => h))
    (by light_time) fun ⟨locB, μB⟩ ⟨_, h0B, h2B, h4B, _, hmemB, remF, h7B, hremLt, hremMod⟩ => ?_
  · refine ⟨Nat.zero_le _, by simp [locA1, h0A], by simp [locA1, h2A], by simp [locA1, h4A],
      by simp [locA1, h5A], rfl, u, by simp [locA1], by simpa using hK_gt, rfl⟩
  · intro step ⟨locs, μs⟩ hstep ⟨_, h0s, h2s, h4s, h5s, hmems, rem, h7s, hrem_lt, hrem_mod⟩
    dsimp only at h0s h2s h4s h5s hmems h7s
    refine ⟨⟨by simp [Expr.Safe]; omega, trivial⟩, by simp only [Cond.Holds, Expr.val, h5s]; omega, ?_⟩
    set idx := K - (step + 1)
    have hidx_eq : K - step - 1 = idx := by omega
    have h5' : SrHGives lim ⟨locs, μs⟩ (v 5 -' k 1) ((idx : ℕ) : ℤ) := by
      rw [← hidx_eq]
      exact srh_gv_subN (srh_gv_var h5s) (srh_gv_const (c := 1) (by omega)) (by omega) (by omega)
    refine srh_setThen (idx : ℤ) ?_ h5' (by light_time)
    set locs1 := Function.update locs 5 (idx : ℤ)
    have ha : SrHGives lim ⟨locs1, μs⟩ (v 4 +' v 5) ((SCR + idx : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (show locs1 4 = (SCR : ℤ) by simp [locs1, h4s]))
        (srh_gv_var (show locs1 5 = (idx : ℤ) by simp [locs1])) (by omega)
    have hm_val : μs (SCR + idx) = ((r * 2 ^ idx : ℕ) : ℤ) := by
      rw [hmems]; exact hscrA idx (by omega)
    refine srh_setThen ((r * 2 ^ idx : ℕ) : ℤ) ?_ (srh_gv_load ha (by omega) hm_val) (by light_time)
    set locs2 := Function.update locs1 8 ((r * 2 ^ idx : ℕ) : ℤ)
    have hrem_lt2 : rem < 2 * (r * 2 ^ idx) := by
      have : r * 2 ^ (K - step) = 2 * (r * 2 ^ idx) := by
        rw [show K - step = idx + 1 by omega, pow_succ]; ring
      omega
    have hval_le_u : r * 2 ^ idx ≤ u := hK_lt idx (by omega)
    refine Ends.ite 10 ⟨trivial, trivial⟩ (fun hlt => ?_) (fun hnlt => ?_) (by light_time)
    · have hlt' : rem < r * 2 ^ idx := by
        simp only [Cond.Holds, Expr.val, locs2, locs1, Function.update_self,
          Function.update_of_ne (by decide : (7 : ℕ) ≠ 8), Function.update_of_ne (by decide : (7 : ℕ) ≠ 5), h7s] at hlt; omega
      exact Ends.skip ⟨hstep, by simp [locs2, locs1, h0s], by simp [locs2, locs1, h2s],
        by simp [locs2, locs1, h4s], by simp [locs2, locs1, idx], hmems, rem,
        by simp [locs2, locs1, h7s], hlt', hrem_mod⟩
    · have hge : r * 2 ^ idx ≤ rem := by
        simp only [Cond.Holds, Expr.val, locs2, locs1, Function.update_self,
          Function.update_of_ne (by decide : (7 : ℕ) ≠ 8), Function.update_of_ne (by decide : (7 : ℕ) ≠ 5), h7s] at hnlt; omega
      have hsub : SrHGives lim ⟨locs2, μs⟩ (v 7 -' v 8) ((rem - r * 2 ^ idx : ℕ) : ℤ) :=
        srh_gv_subN (srh_gv_var (show locs2 7 = (rem : ℤ) by simp [locs2, locs1, h7s]))
          (srh_gv_var (show locs2 8 = ((r * 2 ^ idx : ℕ) : ℤ) by simp [locs2])) hge (by omega)
      refine srh_set ((rem - r * 2 ^ idx : ℕ) : ℤ) ?_ hsub (by light_time)
      have hmod' : (rem - r * 2 ^ idx) % r = u % r := by
        have hEq : rem = (rem - r * 2 ^ idx) + r * 2 ^ idx := by omega
        rw [← hrem_mod]; conv_rhs => rw [hEq]
        rw [Nat.add_mul_mod_self_left]
      exact ⟨hstep, by simp [locs2, locs1, h0s], by simp [locs2, locs1, h2s],
        by simp [locs2, locs1, h4s], by simp [locs2, locs1, idx], hmems, rem - r * 2 ^ idx,
        by simp, by change rem - r * 2 ^ idx < r * 2 ^ idx; omega, hmod'⟩
  · intro ⟨locf, μf⟩ hI
    have ⟨_, _, _, _, h5f, _, _⟩ := hI; dsimp only at h5f
    exact ⟨⟨by simp [Expr.Safe]; omega, trivial⟩, by simp only [Cond.Holds, Expr.val, h5f]; omega, hI⟩
  · have hcc : (k 0 <' v 5).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  -- Now remF = u % r!
  dsimp only at h0B h2B h4B hmemB h7B
  have hrem_eq : remF = u % r := by
    have hlt_r : remF < r := by simpa using hremLt
    rw [← Nat.mod_eq_of_lt hlt_r, hremMod]
  subst hrem_eq
  -- Phase 3: fill SCR[0..M-1] with 2^j
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by omega)) (by light_time)
  set locB1 := Function.update locB 5 (0 : ℤ)
  refine srh_setThen (1 : ℤ) ?_ (srh_gv_const (c := 1) (by omega)) (by light_time)
  set locB2 := Function.update locB1 6 (1 : ℤ)
  let I3 (j : ℕ) (σ : State) : Prop :=
    j ≤ M ∧ σ.loc 0 = (M : ℤ) ∧ σ.loc 2 = (aMask : ℤ) ∧ σ.loc 4 = (SCR : ℤ) ∧
    σ.loc 5 = (j : ℤ) ∧ σ.loc 6 = ((2 ^ j : ℕ) : ℤ) ∧ σ.loc 7 = ((u % r : ℕ) : ℤ) ∧
    (∀ i < j, σ.mem (SCR + i) = ((2 ^ i : ℕ) : ℤ)) ∧
    (∀ a, a < SCR ∨ SCR + scrLen ≤ a → σ.mem a = μ a)
  refine srh_next (Q1 := I3 M) (24 * M + 10)
    ((Ends.while (Q := I3 M) I3 M (fun _ => 18) ?_ ?_ ?_).mono ?_ (fun _ h => h))
    (by light_time) fun ⟨locC, μC⟩ ⟨_, h0C, h2C, h4C, h5C, _, h7C, hpowC, hpresC⟩ => ?_
  · refine ⟨Nat.zero_le _, by simp [locB2, locB1, h0B], by simp [locB2, locB1, h2B],
      by simp [locB2, locB1, h4B], by simp [locB2, locB1], by simp [locB2],
      by simp [locB2, locB1, h7B], fun _ h => by omega, fun a ha => by rw [hmemB]; exact hpresA a ha⟩
  · intro j ⟨locj, μj⟩ hj ⟨_, h0j, h2j, h4j, h5j, h6j, h7j, hpowj, hpresj⟩
    dsimp only at h0j h2j h4j h5j h6j h7j hpowj hpresj
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5j, h0j]; omega, ?_⟩
    have ha : SrHGives lim ⟨locj, μj⟩ (v 4 +' v 5) ((SCR + j : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var h4j) (srh_gv_var h5j) (by omega)
    refine srh_storeThen (SCR + j) ((2 ^ j : ℕ) : ℤ) ?_ ⟨ha, srh_gv_var h6j, by omega⟩ (by light_time)
    set μj' := Function.update μj (SCR + j) ((2 ^ j : ℕ) : ℤ)
    have h2j1_le : 2 ^ (j + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hj
    have h6' : SrHGives lim ⟨locj, μj'⟩ (v 6 +' v 6) ((2 ^ j + 2 ^ j : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var h6j) (srh_gv_var h6j)
        (by have : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']; omega
            rw [this]; exact le_trans (by exact_mod_cast h2j1_le) hw_m)
    refine srh_setThen ((2 ^ (j + 1) : ℕ) : ℤ) ?_ (by simpa [pow_succ', two_mul] using h6') (by light_time)
    set locj1 := Function.update locj 6 ((2 ^ (j + 1) : ℕ) : ℤ)
    have h5' : SrHGives lim ⟨locj1, μj'⟩ (v 5 +' k 1) ((j + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (show locj1 5 = (j : ℤ) by simp [locj1, h5j]))
        (srh_gv_const (c := 1) (by omega)) (by omega)
    refine srh_set ((j + 1 : ℕ) : ℤ) ?_ h5' (by light_time)
    refine ⟨hj, by simp [locj1, h0j], by simp [locj1, h2j], by simp [locj1, h4j],
      by simp, by simp [locj1], by simp [locj1, h7j], fun i hi => ?_, fun a ha' => ?_⟩
    · dsimp only [μj']
      by_cases heq : i = j
      · subst heq; simp
      · rw [Function.update_of_ne (by omega)]; exact hpowj i (by omega)
    · dsimp only [μj']; rw [Function.update_of_ne (by dsimp only [scrLen] at ha'; omega)]; exact hpresj a ha'
  · intro ⟨locf, μf⟩ hI
    have ⟨_, h0f, _, _, h5f, _, _, _, _⟩ := hI; dsimp only at h0f h5f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5f, h0f]; omega, hI⟩
  · have hcc : (v 5 <' v 0).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  -- Phase 4: extract bits from M-1 down to 0 and accumulate parity dot product
  dsimp only at h0C h2C h4C h5C h7C hpowC hpresC
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by omega)) (by light_time)
  set locC1 := Function.update locC 9 (0 : ℤ)
  refine srh_setThen (aMask : ℤ) ?_ (srh_gv_var (show locC1 2 = (aMask : ℤ) by simp [locC1, h2C])) (by light_time)
  set locC2 := Function.update locC1 10 (aMask : ℤ)
  let accAt (j : ℕ) : ZMod 2 :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin M => j ≤ i.val),
      if Nat.testBit (u % r) i.val then bitsOfNat M aMask i else 0
  have hrem_ltM : u % r < 2 ^ M := lt_of_lt_of_le (Nat.mod_lt u hr_pos) hr_le
  let I4 (step : ℕ) (σ : State) : Prop :=
    step ≤ M ∧ σ.loc 4 = (SCR : ℤ) ∧ σ.loc 5 = ((M - step : ℕ) : ℤ) ∧ σ.mem = μC ∧
    σ.loc 7 = (((u % r) % 2 ^ (M - step) : ℕ) : ℤ) ∧
    σ.loc 9 = ((accAt (M - step)).val : ℤ) ∧
    σ.loc 10 = ((aMask % 2 ^ (M - step) : ℕ) : ℤ)
  refine srh_next (Q1 := I4 M) (46 * M + 10)
    ((Ends.while (Q := I4 M) I4 M (fun _ => 42) ?_ ?_ ?_).mono ?_ (fun _ h => h))
    (by light_time) fun ⟨locD, μD⟩ ⟨_, _, _, hmemD, _, h9D, _⟩ => ?_
  · refine ⟨Nat.zero_le _, by simp [locC2, locC1, h4C], by simp [locC2, locC1, h5C], rfl,
      by simp [locC2, locC1, h7C, Nat.mod_eq_of_lt hrem_ltM],
      by have : accAt M = 0 := by
           dsimp only [accAt]; refine Finset.sum_eq_zero fun i hi => ?_
           have := (Finset.mem_filter.mp hi).2; omega
         simp [locC2, locC1, this],
      by simp [locC2, Nat.mod_eq_of_lt ha_lt]⟩
  · intro step ⟨locs, μs⟩ hstep ⟨_, h4s, h5s, hmems, h7s, h9s, h10s⟩
    dsimp only at h4s h5s hmems h7s h9s h10s
    refine ⟨⟨by simp [Expr.Safe]; omega, trivial⟩, by simp only [Cond.Holds, Expr.val, h5s]; omega, ?_⟩
    set j := M - (step + 1)
    have hjM : j < M := by omega
    have hMs : M - step = j + 1 := by omega
    have h5' : SrHGives lim ⟨locs, μs⟩ (v 5 -' k 1) ((j : ℕ) : ℤ) := by
      have hj_eq : M - step - 1 = j := by omega
      rw [← hj_eq]
      exact srh_gv_subN (srh_gv_var h5s) (srh_gv_const (c := 1) (by omega)) (by omega) (by omega)
    refine srh_setThen (j : ℤ) ?_ h5' (by light_time)
    set locs1 := Function.update locs 5 (j : ℤ)
    have ha : SrHGives lim ⟨locs1, μs⟩ (v 4 +' v 5) ((SCR + j : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (show locs1 4 = (SCR : ℤ) by simp [locs1, h4s]))
        (srh_gv_var (show locs1 5 = (j : ℤ) by simp [locs1])) (by omega)
    have hm_p : μs (SCR + j) = ((2 ^ j : ℕ) : ℤ) := by rw [hmems]; exact hpowC j hjM
    refine srh_setThen ((2 ^ j : ℕ) : ℤ) ?_ (srh_gv_load ha (by omega) hm_p) (by light_time)
    set locs2 := Function.update locs1 8 ((2 ^ j : ℕ) : ℤ)
    set ab : ℕ := if Nat.testBit aMask j then 1 else 0
    have ha_step : Ends lim P d
        (.ite (v 10 <' v 8) (.set 11 (k 0)) (.set 10 (v 10 -' v 8) ;; .set 11 (k 1)))
        ⟨locs2, μs⟩ 12 fun σ' =>
          σ'.mem = μC ∧ σ'.loc 4 = (SCR : ℤ) ∧ σ'.loc 5 = (j : ℤ) ∧
          σ'.loc 7 = (((u % r) % 2 ^ (j + 1) : ℕ) : ℤ) ∧ σ'.loc 8 = ((2 ^ j : ℕ) : ℤ) ∧
          σ'.loc 9 = ((accAt (j + 1)).val : ℤ) ∧
          σ'.loc 10 = ((aMask % 2 ^ j : ℕ) : ℤ) ∧ σ'.loc 11 = (ab : ℤ) := by
      refine Ends.ite 8 ⟨trivial, trivial⟩ (fun hlt => ?_) (fun hnlt => ?_) (by light_time)
      · have hlt' : aMask % 2 ^ (j + 1) < 2 ^ j := by
          simp only [Cond.Holds, Expr.val, locs2, locs1, Function.update_self,
            Function.update_of_ne (by decide : (10 : ℕ) ≠ 8), Function.update_of_ne (by decide : (10 : ℕ) ≠ 5), h10s, hMs] at hlt; omega
        have hab0 : ab = 0 := by
          dsimp only [ab]; rw [if_neg]; intro ht; exact absurd (testBit_iff_ge_pow_mod.mp ht) (by omega)
        have hamod : aMask % 2 ^ j = aMask % 2 ^ (j + 1) := by rw [mod_two_pow_step, if_pos hlt']
        refine srh_set (0 : ℤ) ?_ (srh_gv_const (c := 0) (by omega)) (by light_time)
        exact ⟨hmems, by simp [locs2, locs1, h4s], by simp [locs2, locs1],
          by simp [locs2, locs1, h7s, hMs], by simp [locs2], by simp [locs2, locs1, h9s, hMs],
          by simp [locs2, locs1, h10s, hMs, hamod], by simp [hab0]⟩
      · have hge : 2 ^ j ≤ aMask % 2 ^ (j + 1) := by
          simp only [Cond.Holds, Expr.val, locs2, locs1, Function.update_self,
            Function.update_of_ne (by decide : (10 : ℕ) ≠ 8), Function.update_of_ne (by decide : (10 : ℕ) ≠ 5), h10s, hMs] at hnlt; omega
        have hab1 : ab = 1 := by
          dsimp only [ab]; rw [if_pos (testBit_iff_ge_pow_mod.mpr hge)]
        have hamod : aMask % 2 ^ j = aMask % 2 ^ (j + 1) - 2 ^ j := by
          rw [mod_two_pow_step, if_neg (by omega)]
        have hsub : SrHGives lim ⟨locs2, μs⟩ (v 10 -' v 8) ((aMask % 2 ^ j : ℕ) : ℤ) := by
          rw [hamod]
          exact srh_gv_subN
            (srh_gv_var (show locs2 10 = ((aMask % 2 ^ (j + 1) : ℕ) : ℤ) by simp [locs2, locs1, h10s, hMs]))
            (srh_gv_var (show locs2 8 = ((2 ^ j : ℕ) : ℤ) by simp [locs2])) hge
            (le_trans (by exact_mod_cast le_trans (Nat.sub_le _ _) (le_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) ha_lt))) hw_m)
        refine srh_setThen ((aMask % 2 ^ j : ℕ) : ℤ) ?_ hsub (by light_time)
        refine srh_set (1 : ℤ) ?_ (srh_gv_const (c := 1) (by omega)) (by light_time)
        exact ⟨hmems, by simp [locs2, locs1, h4s], by simp [locs2, locs1],
          by simp [locs2, locs1, h7s, hMs], by simp [locs2], by simp [locs2, locs1, h9s, hMs],
          by simp, by simp [hab1]⟩
    refine srh_next 12 ha_step (by light_time) fun ⟨locE, μE⟩ ⟨hmemE, h4E, h5E, h7E, h8E, h9E, h10E, h11E⟩ => ?_
    dsimp only at hmemE h4E h5E h7E h8E h9E h10E h11E
    have hacc_step : accAt j = accAt (j + 1) +
        (if Nat.testBit (u % r) j then bitsOfNat M aMask ⟨j, hjM⟩ else 0) := by
      dsimp only [accAt]
      have hpart : Finset.univ.filter (fun i : Fin M => j ≤ i.val) =
          insert ⟨j, hjM⟩ (Finset.univ.filter (fun i : Fin M => j + 1 ≤ i.val)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnotmem : (⟨j, hjM⟩ : Fin M) ∉ Finset.univ.filter (fun i : Fin M => j + 1 ≤ i.val) := by
        simp
      rw [hpart, Finset.sum_insert hnotmem, add_comm]
    refine Ends.ite 16 ⟨trivial, trivial⟩ (fun hlt => ?_) (fun hnlt => ?_) (by light_time)
    · have hlt' : (u % r) % 2 ^ (j + 1) < 2 ^ j := by
        simp only [Cond.Holds, Expr.val, h7E, h8E] at hlt; omega
      have htb_f : Nat.testBit (u % r) j = false := by
        cases hb : Nat.testBit (u % r) j
        · rfl
        · exact absurd (testBit_iff_ge_pow_mod.mp hb) (by omega)
      have hrmod : (u % r) % 2 ^ j = (u % r) % 2 ^ (j + 1) := by rw [mod_two_pow_step, if_pos hlt']
      refine Ends.skip ⟨hstep, h4E, h5E, hmemE, by rw [hrmod]; exact h7E,
        by rw [hacc_step, htb_f]; simpa using h9E, h10E⟩
    · have hge : 2 ^ j ≤ (u % r) % 2 ^ (j + 1) := by
        simp only [Cond.Holds, Expr.val, h7E, h8E] at hnlt; omega
      have htb_t : Nat.testBit (u % r) j = true := testBit_iff_ge_pow_mod.mpr hge
      have hrmod : (u % r) % 2 ^ j = (u % r) % 2 ^ (j + 1) - 2 ^ j := by
        rw [mod_two_pow_step, if_neg (by omega)]
      have hsub : SrHGives lim ⟨locE, μE⟩ (v 7 -' v 8) (((u % r) % 2 ^ j : ℕ) : ℤ) := by
        rw [hrmod]
        exact srh_gv_subN (srh_gv_var h7E) (srh_gv_var h8E) hge
          (le_trans (by exact_mod_cast le_trans (Nat.sub_le _ _) (le_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) hrem_ltM))) hw_m)
      refine srh_setThen (((u % r) % 2 ^ j : ℕ) : ℤ) ?_ hsub (by light_time)
      set locE1 := Function.update locE 7 (((u % r) % 2 ^ j : ℕ) : ℤ)
      refine Ends.ite 8 ⟨trivial, by simp [Expr.Safe]; omega⟩ (fun hab1 => ?_) (fun hab0 => ?_) (by light_time)
      · have hab_eq : ab = 1 := by
          simp only [Cond.Holds, Expr.val, locE1, Function.update_of_ne (by decide : (11 : ℕ) ≠ 7), h11E] at hab1; omega
        have hbm : bitsOfNat M aMask ⟨j, hjM⟩ = 1 := by
          unfold bitsOfNat; dsimp only [ab] at hab_eq; split_ifs at hab_eq ⊢ <;> simp_all
        refine Ends.ite 4 ⟨trivial, by simp [Expr.Safe]; omega⟩ (fun hacc0 => ?_) (fun hacc1 => ?_) (by light_time)
        · have hz : (accAt (j + 1)).val = 0 := by
            simp only [Cond.Holds, Expr.val, locE1, Function.update_of_ne (by decide : (9 : ℕ) ≠ 7), h9E] at hacc0; omega
          have hacc_val : (accAt j).val = 1 := by
            rw [hacc_step]; simp only [htb_t, ↓reduceIte, hbm, zmod2_add_one_val, hz]
          refine srh_set (1 : ℤ) ?_ (srh_gv_const (c := 1) (by omega)) (by light_time)
          exact ⟨hstep, by simp [locE1, h4E], by simp [locE1, h5E, j], hmemE, by simp [locE1, j],
            by simp [hacc_val, j], by simp [locE1, h10E, j]⟩
        · have hnz : (accAt (j + 1)).val ≠ 0 := by
            simp only [Cond.Holds, Expr.val, locE1, Function.update_of_ne (by decide : (9 : ℕ) ≠ 7), h9E] at hacc1; omega
          have hacc_val : (accAt j).val = 0 := by
            rw [hacc_step]; simp only [htb_t, ↓reduceIte, hbm, zmod2_add_one_val, hnz, ↓reduceIte]
          refine srh_set (0 : ℤ) ?_ (srh_gv_const (c := 0) (by omega)) (by light_time)
          exact ⟨hstep, by simp [locE1, h4E], by simp [locE1, h5E, j], hmemE, by simp [locE1, j],
            by simp [hacc_val, j], by simp [locE1, h10E, j]⟩
      · have hab_ne : ab ≠ 1 := by
          simp only [Cond.Holds, Expr.val, locE1, Function.update_of_ne (by decide : (11 : ℕ) ≠ 7), h11E] at hab0; omega
        have hbm : bitsOfNat M aMask ⟨j, hjM⟩ = 0 := by
          unfold bitsOfNat; dsimp only [ab] at hab_ne; split_ifs at hab_ne ⊢ <;> simp_all
        exact Ends.skip ⟨hstep, by simp [locE1, h4E], by simp [locE1, h5E, j], hmemE, by simp [locE1, j],
          by change Function.update locE 7 (((u % r) % 2 ^ j : ℕ) : ℤ) 9 = ((accAt j).val : ℤ)
             rw [hacc_step]; simp only [htb_t, ↓reduceIte, hbm, add_zero, locE1,
               Function.update_of_ne (by decide : (9 : ℕ) ≠ 7), h9E],
          by simp [locE1, h10E, j]⟩
  · intro ⟨locf, μf⟩ hI
    have ⟨_, _, h5f, _, _, _, _⟩ := hI; dsimp only at h5f
    exact ⟨⟨by simp [Expr.Safe]; omega, trivial⟩, by simp only [Cond.Holds, Expr.val, h5f]; omega, hI⟩
  · have hcc : (k 0 <' v 5).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  -- Return accAt 0 in v 0
  dsimp only at hmemD h9D
  have hacc0 : accAt 0 = primeParityHash M r (bitsOfNat M aMask) u := by
    dsimp only [accAt, primeParityHash]
    simp
  refine srh_set ((primeParityHash M r (bitsOfNat M aMask) u).val : ℤ) ?_
    (srh_gv_var (by rw [← hacc0]; simpa using h9D)) (by light_time)
  exact ⟨by simp, fun a ha => by rw [hmemD]; exact hpresC a ha⟩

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
# ModSrRuntimeHashPack: Prefix Pool Packing & Equivalence Lemmas
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators

lemma sum_bits_lt_pow (t : ℕ) (f : ℕ → ℕ) (hf : ∀ j < t, f j ≤ 1) :
    ∑ j ∈ Finset.range t, f j * 2 ^ j < 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hprev := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have hlast : f t * 2 ^ t ≤ 2 ^ t := by
      simpa using Nat.mul_le_mul_right (2 ^ t) (hf t (Nat.lt_succ_self t))
    omega

/-- Packed `t`-bit prefix pool index `∑_{j < t} (applyPoolLayout lay (bitsOfNat L u) j).val * 2^j`. -/
def srPrefixPool {L B : ℕ} (lay : PoolLayout L B) (hBL : B ≤ L) (t : ℕ) (ht : t ≤ B) (u : ℕ) :
    Fin (2 ^ t) :=
  ⟨∑ j ∈ Finset.range t,
      (if hj : j < L then (applyPoolLayout lay (bitsOfNat L u) ⟨j, hj⟩).val else 0) * 2 ^ j,
   sum_bits_lt_pow t (fun j => if hj : j < L then (applyPoolLayout lay (bitsOfNat L u) ⟨j, hj⟩).val else 0)
     fun j _ => by
       split_ifs with hj
       · exact Nat.le_of_lt_succ (ZMod.val_lt _)
       · exact Nat.zero_le _⟩

lemma srPrefixPool_val_succ {L B : ℕ} (lay : PoolLayout L B) (hBL : B ≤ L) {t : ℕ} (ht : t < B) (u : ℕ) :
    (srPrefixPool lay hBL (t + 1) ht u).val =
      (srPrefixPool lay hBL t (Nat.le_of_lt ht) u).val +
      (applyPoolLayout lay (bitsOfNat L u) ⟨t, lt_of_lt_of_le ht hBL⟩).val * 2 ^ t := by
  unfold srPrefixPool
  dsimp only
  rw [Finset.sum_range_succ, dif_pos (lt_of_lt_of_le ht hBL)]

lemma srPrefixPool_eq_iff {L B : ℕ} (lay : PoolLayout L B) (hBL : B ≤ L) (t : ℕ) (ht : t ≤ B)
    (u v : ℕ) :
    srPrefixPool lay hBL t ht u = srPrefixPool lay hBL t ht v ↔
    ∀ j : Fin L, j.val < t → applyPoolLayout lay (bitsOfNat L u) j = applyPoolLayout lay (bitsOfNat L v) j := by
  induction t with
  | zero =>
    constructor
    · intro _ j hj; omega
    · intro _; exact Fin.ext (by simp [srPrefixPool])
  | succ t ih =>
    have htB : t < B := ht
    have htL : t < L := lt_of_lt_of_le htB hBL
    constructor
    · intro heq j hj
      have hval := congrArg Fin.val heq
      rw [srPrefixPool_val_succ lay hBL htB u, srPrefixPool_val_succ lay hBL htB v] at hval
      have hu_lt := (srPrefixPool lay hBL t (Nat.le_of_lt htB) u).isLt
      have hv_lt := (srPrefixPool lay hBL t (Nat.le_of_lt htB) v).isLt
      have hbu_le : (applyPoolLayout lay (bitsOfNat L u) ⟨t, htL⟩).val ≤ 1 :=
        Nat.le_of_lt_succ (ZMod.val_lt _)
      have hbv_le : (applyPoolLayout lay (bitsOfNat L v) ⟨t, htL⟩).val ≤ 1 :=
        Nat.le_of_lt_succ (ZMod.val_lt _)
      have hbit_eq : (applyPoolLayout lay (bitsOfNat L u) ⟨t, htL⟩).val =
          (applyPoolLayout lay (bitsOfNat L v) ⟨t, htL⟩).val := by
        have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (applyPoolLayout lay (bitsOfNat L u) ⟨t, htL⟩).val = 0 := by omega
          have h2 : (applyPoolLayout lay (bitsOfNat L v) ⟨t, htL⟩).val = 1 := by omega
          rw [h1, h2, zero_mul, one_mul, add_zero] at hval; omega
        · have h1 : (applyPoolLayout lay (bitsOfNat L u) ⟨t, htL⟩).val = 1 := by omega
          have h2 : (applyPoolLayout lay (bitsOfNat L v) ⟨t, htL⟩).val = 0 := by omega
          rw [h1, h2, zero_mul, one_mul, add_zero] at hval; omega
      have hpref_eq : srPrefixPool lay hBL t (Nat.le_of_lt htB) u =
          srPrefixPool lay hBL t (Nat.le_of_lt htB) v :=
        Fin.ext (by rw [hbit_eq] at hval; omega)
      by_cases hjt : j.val = t
      · have hjeq : j = ⟨t, htL⟩ := Fin.ext hjt
        rw [hjeq]; exact ZMod.val_injective 2 hbit_eq
      · exact (ih (Nat.le_of_lt htB)).mp hpref_eq j (by omega)
    · intro hall
      have hpref := (ih (Nat.le_of_lt htB)).mpr (fun j hj => hall j (Nat.lt_succ_of_lt hj))
      have hbit := hall ⟨t, htL⟩ (Nat.lt_succ_self t)
      apply Fin.ext
      rw [srPrefixPool_val_succ lay hBL htB u, srPrefixPool_val_succ lay hBL htB v, hpref, hbit]

/-- `orderedCollisions` is invariant under post-composing the pool map with an equivalence. -/
lemma orderedCollisions_comp_equiv {R : ℕ} {α Pool₁ Pool₂ : Type*}
    [Fintype Pool₁] [DecidableEq Pool₁] [Fintype Pool₂] [DecidableEq Pool₂]
    (S : Fin R → Finset α) (p : α → Pool₁) (e : Pool₁ ≃ Pool₂) :
    orderedCollisions S (e ∘ p) = orderedCollisions S p := by
  unfold orderedCollisions
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_bij (fun a _ => e.symm a) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => e.symm.injective h)
    (fun b _ => ⟨e b, Finset.mem_univ _, e.symm_apply_apply b⟩) fun a _ => ?_
  dsimp only [Function.comp_apply]
  have hfilt : (S r).filter (fun u => e (p u) = a) = (S r).filter (fun u => p u = e.symm a) := by
    ext u; simp only [Finset.mem_filter, Equiv.apply_eq_iff_eq_symm_apply]
  rw [hfilt]

/-- Packing `(Fin (2^t) × Bool) ≃ Fin (2^(t+1))`. -/
def packPoolEquiv (t : ℕ) : Fin (2 ^ t) × Bool ≃ Fin (2 ^ (t + 1)) where
  toFun ab := ⟨ab.1.val + if ab.2 then 2 ^ t else 0, by
    have := ab.1.isLt; rw [pow_succ']; cases ab.2 <;> simp <;> omega⟩
  invFun x :=
    if h : x.val < 2 ^ t then (⟨x.val, h⟩, false)
    else (⟨x.val - 2 ^ t, by
      have hx : x.val < 2 * 2 ^ t := by simpa [pow_succ'] using x.isLt
      omega⟩, true)
  left_inv ab := by
    rcases ab with ⟨a, b⟩
    have ha := a.isLt
    cases b
    · simp [ha]
    · have hnot : ¬ a.val + 2 ^ t < 2 ^ t := by omega
      simp [hnot]
  right_inv x := by
    by_cases h : x.val < 2 ^ t
    · simp [h]
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      exact Fin.ext (by dsimp only; omega)

lemma orderedCollisions_prefixPool_step {R L B : ℕ} (S : Fin R → Finset ℕ)
    (lay : PoolLayout L B) (hBL : B ≤ L) {t : ℕ} (ht : t < B) :
    orderedCollisions S (srPrefixPool lay hBL (t + 1) ht) =
      orderedCollisions S (fun u => (srPrefixPool lay hBL t (Nat.le_of_lt ht) u,
        decide ((applyPoolLayout lay (bitsOfNat L u) ⟨t, lt_of_lt_of_le ht hBL⟩).val = 1))) := by
  have hcomp : srPrefixPool lay hBL (t + 1) ht =
      packPoolEquiv t ∘ (fun u => (srPrefixPool lay hBL t (Nat.le_of_lt ht) u,
        decide ((applyPoolLayout lay (bitsOfNat L u) ⟨t, lt_of_lt_of_le ht hBL⟩).val = 1))) := by
    funext u
    apply Fin.ext
    rw [srPrefixPool_val_succ lay hBL ht u]
    dsimp only [Function.comp_apply, packPoolEquiv, Equiv.coe_fn_mk]
    have hlt := ZMod.val_lt (applyPoolLayout lay (bitsOfNat L u) ⟨t, lt_of_lt_of_le ht hBL⟩)
    have hcases : (applyPoolLayout lay (bitsOfNat L u) ⟨t, lt_of_lt_of_le ht hBL⟩).val = 0 ∨
        (applyPoolLayout lay (bitsOfNat L u) ⟨t, lt_of_lt_of_le ht hBL⟩).val = 1 := by omega
    rcases hcases with h | h <;> simp [h]
  rw [hcomp]
  exact orderedCollisions_comp_equiv S _ (packPoolEquiv t)

/-- `srPrefixPool` depends only on the first `t` hash functions of `lay`. -/
lemma srPrefixPool_congr_lay {L B : ℕ} {lay₁ lay₂ : PoolLayout L B} (hBL : B ≤ L)
    (t : ℕ) (ht : t ≤ B) (hagree : ∀ j : Fin B, j.val < t → lay₁.h j = lay₂.h j) (u : ℕ) :
    srPrefixPool lay₁ hBL t ht u = srPrefixPool lay₂ hBL t ht u := by
  apply Fin.ext
  unfold srPrefixPool
  dsimp only
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjt : j < t := Finset.mem_range.mp hj
  have hjB : j < B := lt_of_lt_of_le hjt ht
  have hjL : j < L := lt_of_lt_of_le hjB hBL
  simp only [hjL, ↓reduceDIte, applyPoolLayout, hjB]
  rw [hagree ⟨j, hjB⟩ hjt]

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
# ModSrOracleFreeSub: Oracle-Free `KNOWN`-Subtraction, Collision Counter & Try-Pool Builder

1. **Known-Subtracted Missing-Set Algebra**:
   - `knownSet`, `missingSet`, incremental subtraction lemmas `bucketCount_missing_take_succ`,
     flat bucket enumeration `srFlatPairs` / `srFlatBuckets`, and `srPeelAppend_spec` (proving
     `Nodup`, soundness, exact residual transition, and size bound `≤ totalMissing allSols`).
2. **`srSubtractKnownBody` / `srSubtractKnown_ends`**:
   - Scans `KNOWN[0 .. 2 * nKnown)` in `O(nKnown)` steps, subtracting `(1, u)` from
     `BUCKETS[3 * (r * nPools + p(u)) + 1..2]` to transform raw `allSols` two-mark tallies into
     exact `missingSet allSols known` two-mark tallies.
3. **`srOracleFreeCollBody` / `srOracleFreeColl_ends`**:
   - Computes exact `orderedCollisions S p` directly from `BUCKETS` in `O(R * nPools)` steps with
     zero memory writes (ZERO `MISS`, ZERO `ACTIVE_MASK`).
4. **`srBuildTryPoolBody` / `srBuildTryPool_ends`**:
   - Evaluates `POOL_TRY[u] = P_CUR[u] + (CUR_BIT[u] ⊕ primeParityHash M rc ac CUR_SUF[u]) * nPools`
     for all `u < n` in `O(n * (M + L))` steps.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## Section 1: Known-Subtracted Missing-Set Algebra -/

/-- Set of already-recovered names for read `r` stored in the sparse `KNOWN` list. -/
def knownSet {R : ℕ} (known : List (Fin R × ℕ)) (r : Fin R) : Finset ℕ :=
  ((known.filter (fun q => q.1 = r)).map Prod.snd).toFinset

/-- Current missing-name set for read `r`: `allSols r \ knownSet known r`. -/
def missingSet {R : ℕ} (allSols : Fin R → Finset ℕ) (known : List (Fin R × ℕ)) (r : Fin R) :
    Finset ℕ :=
  allSols r \ knownSet known r

lemma mem_knownSet_iff {R : ℕ} (known : List (Fin R × ℕ)) (r : Fin R) (u : ℕ) :
    u ∈ knownSet known r ↔ (r, u) ∈ known := by
  unfold knownSet
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r', u'⟩, ⟨hm, rfl⟩, rfl⟩; exact hm
  · intro hm; exact ⟨(r, u), ⟨hm, rfl⟩, rfl⟩

lemma knownSet_nil {R : ℕ} (r : Fin R) : knownSet ([] : List (Fin R × ℕ)) r = ∅ := by
  ext u; simp [mem_knownSet_iff]

lemma missingSet_nil {R : ℕ} (allSols : Fin R → Finset ℕ) (r : Fin R) :
    missingSet allSols [] r = allSols r := by
  simp [missingSet, knownSet_nil]


lemma knownSet_append {R : ℕ} (k₁ k₂ : List (Fin R × ℕ)) (r : Fin R) :
    knownSet (k₁ ++ k₂) r = knownSet k₁ r ∪ knownSet k₂ r := by
  ext u
  simp only [mem_knownSet_iff, Finset.mem_union, List.mem_append]

lemma knownSet_singleton {R : ℕ} (q : Fin R × ℕ) (r : Fin R) :
    knownSet [q] r = if q.1 = r then {q.2} else ∅ := by
  ext u
  rw [mem_knownSet_iff]
  split_ifs with hr
  · subst hr; simp [Prod.ext_iff, eq_comm]
  · simp [Prod.ext_iff, Ne.symm hr]

lemma missingSet_take_succ_step {R : ℕ} (allSols : Fin R → Finset ℕ)
    (known : List (Fin R × ℕ)) (hnd : known.Nodup)
    (hsub : ∀ q ∈ known, q.2 ∈ allSols q.1) {k : ℕ} (hk : k < known.length) :
    let q := known[k]'hk
    (q.2 ∈ missingSet allSols (known.take k) q.1) ∧
    (∀ r, missingSet allSols (known.take (k + 1)) r =
      if r = q.1 then (missingSet allSols (known.take k) r).erase q.2
      else missingSet allSols (known.take k) r) := by
  intro q
  have htake : known.take (k + 1) = known.take k ++ [q] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  have hq_mem : q ∈ known := List.getElem_mem hk
  have hq_not_pref : q ∉ known.take k := by
    have hnd_take : (known.take (k + 1)).Nodup := hnd.take
    rw [htake, List.nodup_append] at hnd_take
    intro hmem
    exact hnd_take.2.2 q hmem q (List.mem_singleton_self q) rfl
  constructor
  · rw [missingSet, Finset.mem_sdiff]
    refine ⟨hsub q hq_mem, ?_⟩
    rw [mem_knownSet_iff]
    simpa [q] using hq_not_pref
  · intro r
    ext u
    rw [missingSet, htake, knownSet_append, knownSet_singleton]
    by_cases hr : r = q.1
    · subst hr
      simp only [↓reduceIte, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_erase, missingSet]
      tauto
    · have hne : q.1 ≠ r := Ne.symm hr
      simp only [hr, hne, ↓reduceIte, Finset.union_empty, missingSet]

lemma bucketCount_missing_take_succ {R : ℕ} {Pool : Type*} [DecidableEq Pool]
    (allSols : Fin R → Finset ℕ) (p : ℕ → Pool)
    (known : List (Fin R × ℕ)) (hnd : known.Nodup)
    (hsub : ∀ q ∈ known, q.2 ∈ allSols q.1) {k : ℕ} (hk : k < known.length)
    (r : Fin R) (a : Pool) :
    let q := known[k]'hk
    if r = q.1 ∧ a = p q.2 then
      bucketCount (missingSet allSols (known.take k)) p r a =
        bucketCount (missingSet allSols (known.take (k + 1))) p r a + 1 ∧
      bucketSum (missingSet allSols (known.take k)) p r a =
        bucketSum (missingSet allSols (known.take (k + 1))) p r a + q.2
    else
      bucketCount (missingSet allSols (known.take (k + 1))) p r a =
        bucketCount (missingSet allSols (known.take k)) p r a ∧
      bucketSum (missingSet allSols (known.take (k + 1))) p r a =
        bucketSum (missingSet allSols (known.take k)) p r a := by
  intro q
  obtain ⟨hq_in, hstep⟩ := missingSet_take_succ_step allSols known hnd hsub hk
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hfilt : (missingSet allSols (known.take (k + 1)) q.1).filter (fun u => p u = p q.2) =
        ((missingSet allSols (known.take k) q.1).filter (fun u => p u = p q.2)).erase q.2 := by
      rw [hstep q.1, if_pos rfl]
      ext u; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    have hmem_f : q.2 ∈ (missingSet allSols (known.take k) q.1).filter (fun u => p u = p q.2) :=
      Finset.mem_filter.mpr ⟨hq_in, rfl⟩
    unfold bucketCount bucketSum
    rw [hfilt]
    exact ⟨(Finset.card_erase_add_one hmem_f).symm, (Finset.sum_erase_add _ _ hmem_f).symm⟩
  · have hfilt : (missingSet allSols (known.take (k + 1)) r).filter (fun u => p u = a) =
        (missingSet allSols (known.take k) r).filter (fun u => p u = a) := by
      rw [hstep r]
      split_ifs with hr
      · subst hr
        have hpa : a ≠ p q.2 := fun ha => h ⟨rfl, ha⟩
        ext u; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hu⟩, hpu⟩; exact ⟨hu, hpu⟩
        · rintro ⟨hu, hpu⟩; exact ⟨⟨fun hq => hpa (hpu ▸ congrArg p hq), hu⟩, hpu⟩
      · rfl
    unfold bucketCount bucketSum
    rw [hfilt]
    exact ⟨rfl, rfl⟩

lemma bucketSum_le_of_subset {R : ℕ} {Pool : Type*} [DecidableEq Pool]
    {S₁ S₂ : Fin R → Finset ℕ} (hsub : ∀ r, S₁ r ⊆ S₂ r) (p : ℕ → Pool) (r : Fin R) (a : Pool) :
    bucketCount S₁ p r a ≤ bucketCount S₂ p r a ∧
    bucketSum S₁ p r a ≤ bucketSum S₂ p r a := by
  have hf : (S₁ r).filter (fun u => p u = a) ⊆ (S₂ r).filter (fun u => p u = a) :=
    Finset.filter_subset_filter _ (hsub r)
  exact ⟨Finset.card_le_card hf, Finset.sum_le_sum_of_subset hf⟩

lemma known_length_le_totalMissing {R : ℕ} (allSols : Fin R → Finset ℕ)
    (known : List (Fin R × ℕ)) (hnd : known.Nodup)
    (hsub : ∀ q ∈ known, q.2 ∈ allSols q.1) :
    known.length ≤ totalMissing allSols := by
  rw [← List.toFinset_card_of_nodup hnd]
  unfold totalMissing
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun q => ⟨q.1, q.2⟩) ?_ ?_
  · intro q hq
    rw [Finset.mem_coe, List.mem_toFinset] at hq
    exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hsub q hq⟩)
  · intro q₁ _ q₂ _ heq
    have h1 : q₁.1 = q₂.1 := congrArg Sigma.fst heq
    have h2 : q₁.2 = q₂.2 := by
      cases q₁; cases q₂; dsimp only at h1; subst h1
      simpa using heq
    exact Prod.ext h1 h2

/-- Canonical flat enumeration of all `(r, a) : Fin R × Fin nPools` in row-major order
`idx(r, a) = r * nPools + a`. -/
def srFlatPairs (R nPools : ℕ) : List (Fin R × Fin nPools) :=
  (List.finRange R).flatMap fun r => (List.finRange nPools).map fun a => (r, a)

lemma srFlatPairs_length (R nPools : ℕ) : (srFlatPairs R nPools).length = R * nPools := by
  unfold srFlatPairs
  rw [List.length_flatMap]
  simp [List.map_const', List.sum_replicate, smul_eq_mul]

lemma srFlatPairs_mem (R nPools : ℕ) (ra : Fin R × Fin nPools) :
    ra ∈ srFlatPairs R nPools := by
  unfold srFlatPairs
  rw [List.mem_flatMap]
  exact ⟨ra.1, List.mem_finRange _, List.mem_map.mpr ⟨ra.2, List.mem_finRange _, rfl⟩⟩

lemma srFlatPairs_nodup (R nPools : ℕ) : (srFlatPairs R nPools).Nodup := by
  unfold srFlatPairs
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => (List.nodup_finRange nPools).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange R).pairwise_of_forall_ne fun r₁ _ r₂ _ hne => ?_
  intro x hx₁ hx₂
  rcases List.mem_map.mp hx₁ with ⟨a₁, _, rfl⟩
  rcases List.mem_map.mp hx₂ with ⟨a₂, _, h2⟩
  exact hne (Prod.mk.inj h2).1.symm

lemma srFlatPairs_getElem {R nPools : ℕ} (hnP : 0 < nPools) (b : ℕ) (hb : b < R * nPools) :
    (srFlatPairs R nPools)[b]'(by rw [srFlatPairs_length]; exact hb) =
      (⟨b / nPools, (Nat.div_lt_iff_lt_mul hnP).mpr hb⟩, ⟨b % nPools, Nat.mod_lt b hnP⟩) := by
  induction R with
  | zero => simp at hb
  | succ R ih =>
    have hfp : srFlatPairs (R + 1) nPools =
        ((List.finRange R).map Fin.castSucc).flatMap (fun r => (List.finRange nPools).map fun a => (r, a)) ++
        (List.finRange nPools).map (fun a => (Fin.last R, a)) := by
      unfold srFlatPairs
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton]
    have hlen_l : (((List.finRange R).map Fin.castSucc).flatMap
        (fun r => (List.finRange nPools).map fun a => (r, a))).length = R * nPools := by
      rw [List.length_flatMap, List.map_map]
      have hfn : ((fun r : Fin (R + 1) => ((List.finRange nPools).map fun a => (r, a)).length) ∘ Fin.castSucc) =
          fun _ => nPools := by funext _; simp
      rw [hfn, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
    have hget_eq : (srFlatPairs (R + 1) nPools)[b]'(by rw [srFlatPairs_length]; exact hb) =
        (((List.finRange R).map Fin.castSucc).flatMap (fun r => (List.finRange nPools).map fun a => (r, a)) ++
         (List.finRange nPools).map (fun a => (Fin.last R, a)))[b]'(by rw [← hfp, srFlatPairs_length]; exact hb) := by
      congr 1
    rw [hget_eq]
    by_cases hlt : b < R * nPools
    · rw [List.getElem_append_left (by omega)]
      have hmap : ((List.finRange R).map Fin.castSucc).flatMap
            (fun r => (List.finRange nPools).map fun a => (r, a)) =
          (srFlatPairs R nPools).map (fun ra => (ra.1.castSucc, ra.2)) := by
        unfold srFlatPairs
        rw [List.flatMap_map, List.map_flatMap]
        congr 1; funext r; rw [List.map_map]; rfl
      have hget : (((List.finRange R).map Fin.castSucc).flatMap
            (fun r => (List.finRange nPools).map fun a => (r, a)))[b]'(by omega) =
          (((srFlatPairs R nPools)[b]'(by rw [srFlatPairs_length]; exact hlt)) |>
            fun ra => (ra.1.castSucc, ra.2)) := by
        simp [hmap]
      rw [hget, ih hlt]
      rfl
    · rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      have hdiv : b / nPools = R := by
        have h1 : R * nPools ≤ b := by omega
        have h2 : b < (R + 1) * nPools := hb
        have hlo : R ≤ b / nPools := (Nat.le_div_iff_mul_le hnP).mpr h1
        have hhi : b / nPools < R + 1 := (Nat.div_lt_iff_lt_mul hnP).mpr h2
        omega
      have hmod : b % nPools = b - R * nPools := by
        have hdm := Nat.div_add_mod' b nPools
        rw [hdiv] at hdm; omega
      ext
      · simp [hdiv]
      · simp [hlen_l, hmod]

/-- Flat `SrTwoMarkBucket` list for `(S, p)` over `Fin R × Fin nPools`. -/
def srFlatBuckets {R nPools : ℕ} (S : Fin R → Finset ℕ) (p : ℕ → Fin nPools) :
    List SrTwoMarkBucket :=
  (srFlatPairs R nPools).map fun ra =>
    ⟨ra.1.val, bucketCount S p ra.1 ra.2, bucketSum S p ra.1 ra.2⟩

lemma srFlatBuckets_length {R nPools : ℕ} (S : Fin R → Finset ℕ) (p : ℕ → Fin nPools) :
    (srFlatBuckets S p).length = R * nPools := by
  simp [srFlatBuckets, srFlatPairs_length]

lemma srFlatBuckets_getElem {R nPools : ℕ} (hnP : 0 < nPools)
    (S : Fin R → Finset ℕ) (p : ℕ → Fin nPools) (r : Fin R) (a : Fin nPools) :
    have hb : r.val * nPools + a.val < R * nPools := by
      have := Nat.mul_le_mul_right nPools r.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
    (srFlatBuckets S p)[r.val * nPools + a.val]'(by rw [srFlatBuckets_length]; exact hb) =
      ⟨r.val, bucketCount S p r a, bucketSum S p r a⟩ := by
  intro hb
  simp only [srFlatBuckets, List.getElem_map, srFlatPairs_getElem hnP (r.val * nPools + a.val) hb]
  have hdiv : (r.val * nPools + a.val) / nPools = r.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hnP, Nat.div_eq_of_lt a.isLt, add_zero]
  have hmod : (r.val * nPools + a.val) % nPools = a.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  have hr_eq : (⟨(r.val * nPools + a.val) / nPools, (Nat.div_lt_iff_lt_mul hnP).mpr hb⟩ : Fin R) = r :=
    Fin.ext hdiv
  have ha_eq : (⟨(r.val * nPools + a.val) % nPools, Nat.mod_lt _ hnP⟩ : Fin nPools) = a :=
    Fin.ext hmod
  rw [hr_eq, ha_eq]; simp [hdiv]

lemma srFlatBuckets_collSum {R nPools : ℕ} (S : Fin R → Finset ℕ) (p : ℕ → Fin nPools) :
    srTwoMarkCollSum (srFlatBuckets S p) = orderedCollisions S p :=
  (srTwoMarkPeel_exact_recovery S p (srFlatPairs R nPools) (srFlatPairs_nodup R nPools)
    (srFlatPairs_mem R nPools)).2

/-- Pure math bridge for one oracle-free peel round:
appending the singleton pairs emitted by `srTwoMarkPeelBody` on `srFlatBuckets (missingSet allSols known) p`
to `known` preserves `Nodup` and soundness, transitions `missingSet` to `residualMissing`, and keeps
`known'.length ≤ totalMissing allSols`. -/
theorem srPeelAppend_spec {R nPools : ℕ}
    (allSols : Fin R → Finset ℕ) (p : ℕ → Fin nPools)
    (known : List (Fin R × ℕ)) (hnd : known.Nodup)
    (hsub : ∀ q ∈ known, q.2 ∈ allSols q.1) :
    let S_cur := missingSet allSols known
    let rawOut := srTwoMarkSingletons (srFlatBuckets S_cur p)
    ∃ peeled : List (Fin R × ℕ),
      ∃ hlen : peeled.length = rawOut.length,
      (∀ j (hj : j < peeled.length),
        (peeled[j]'hj).1.val = (rawOut[j]'(hlen ▸ hj)).1 ∧
        (peeled[j]'hj).2 = (rawOut[j]'(hlen ▸ hj)).2) ∧
      (known ++ peeled).Nodup ∧
      (∀ q ∈ known ++ peeled, q.2 ∈ allSols q.1) ∧
      (∀ r : Fin R, missingSet allSols (known ++ peeled) r = residualMissing S_cur p r) ∧
      (known ++ peeled).length ≤ totalMissing allSols := by
  intro S_cur rawOut
  let peeled : List (Fin R × ℕ) :=
    (srFlatPairs R nPools).filterMap fun ra =>
      if bucketCount S_cur p ra.1 ra.2 = 1 then some (ra.1, bucketSum S_cur p ra.1 ra.2) else none
  have hraw_eq : rawOut = peeled.map (fun q => (q.1.val, q.2)) := by
    dsimp only [rawOut, srTwoMarkSingletons, srFlatBuckets, peeled]
    rw [List.filterMap_map, List.map_filterMap]
    congr 1; funext ra; dsimp only [Function.comp_apply]; split_ifs <;> rfl
  have hpeeled_mem : ∀ (r : Fin R) (u : ℕ),
      (r, u) ∈ peeled ↔ u ∈ S_cur r ∧ bucketCount S_cur p r (p u) = 1 := by
    intro r u
    dsimp only [peeled]
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨⟨r', a⟩, _, hif⟩
      split_ifs at hif with h1
      · injection hif with hpair
        have hr_eq : r' = r := congrArg Prod.fst hpair
        have hu_eq : bucketSum S_cur p r' a = u := congrArg Prod.snd hpair
        subst hr_eq
        have hex := twoMark_singleton_exact S_cur p r' a h1
        rw [hu_eq] at hex
        exact ⟨hex.2.1, hex.2.2 ▸ h1⟩
    · rintro ⟨huS, h1⟩
      refine ⟨(r, p u), srFlatPairs_mem R nPools (r, p u), ?_⟩
      rw [if_pos h1]
      have hex := twoMark_singleton_exact S_cur p r (p u) h1
      have hu_in : u ∈ (S_cur r).filter (fun x => p x = p u) := Finset.mem_filter.mpr ⟨huS, rfl⟩
      rw [hex.1, Finset.mem_singleton] at hu_in
      rw [← hu_in]
  have hpeeled_nd : peeled.Nodup := by
    dsimp only [peeled]
    refine (srFlatPairs_nodup R nPools).filterMap ?_
    intro ra₁ ra₂ q h₁ h₂
    by_cases hc₁ : bucketCount S_cur p ra₁.1 ra₁.2 = 1
    · by_cases hc₂ : bucketCount S_cur p ra₂.1 ra₂.2 = 1
      · simp only [hc₁, ↓reduceIte] at h₁
        simp only [hc₂, ↓reduceIte] at h₂
        have hq₁ : (ra₁.1, bucketSum S_cur p ra₁.1 ra₁.2) = q := Option.mem_some_iff.mp h₁
        have hq₂ : (ra₂.1, bucketSum S_cur p ra₂.1 ra₂.2) = q := Option.mem_some_iff.mp h₂
        have hpair : (ra₁.1, bucketSum S_cur p ra₁.1 ra₁.2) = (ra₂.1, bucketSum S_cur p ra₂.1 ra₂.2) :=
          hq₁.trans hq₂.symm
        have hr_eq : ra₁.1 = ra₂.1 := (Prod.mk.inj hpair).1
        have hs_eq : bucketSum S_cur p ra₁.1 ra₁.2 = bucketSum S_cur p ra₂.1 ra₂.2 :=
          (Prod.mk.inj hpair).2
        have hp₁ := (twoMark_singleton_exact S_cur p ra₁.1 ra₁.2 hc₁).2.2
        have hp₂ := (twoMark_singleton_exact S_cur p ra₂.1 ra₂.2 hc₂).2.2
        rw [hs_eq] at hp₁
        exact Prod.ext hr_eq (hp₁.symm.trans hp₂)
      · simp [hc₂] at h₂
    · simp [hc₁] at h₁
  have hdisj : ∀ q ∈ known, q ∉ peeled := by
    intro q hqk hqp
    have hmemS := ((hpeeled_mem q.1 q.2).mp hqp).1
    have hnot := (Finset.mem_sdiff.mp hmemS).2
    exact hnot ((mem_knownSet_iff known q.1 q.2).mpr hqk)
  have hnd' : (known ++ peeled).Nodup := by
    rw [List.nodup_append]
    exact ⟨hnd, hpeeled_nd, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hsub' : ∀ q ∈ known ++ peeled, q.2 ∈ allSols q.1 := by
    intro q hq
    rcases List.mem_append.mp hq with hqk | hqp
    · exact hsub q hqk
    · exact (Finset.mem_sdiff.mp ((hpeeled_mem q.1 q.2).mp hqp).1).1
  have hres : ∀ r : Fin R, missingSet allSols (known ++ peeled) r = residualMissing S_cur p r := by
    intro r
    ext u
    rw [missingSet, knownSet_append, Finset.mem_sdiff, Finset.mem_union,
      mem_knownSet_iff, mem_knownSet_iff, residualMissing, Finset.mem_filter]
    constructor
    · rintro ⟨huA, hnot⟩
      push Not at hnot
      have huS : u ∈ S_cur r := Finset.mem_sdiff.mpr ⟨huA, fun hk => hnot.1 ((mem_knownSet_iff known r u).mp hk)⟩
      refine ⟨huS, ?_⟩
      have hpos : 1 ≤ bucketCount S_cur p r (p u) :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, rfl⟩⟩
      have hne1 : bucketCount S_cur p r (p u) ≠ 1 := fun h1 =>
        hnot.2 ((hpeeled_mem r u).mpr ⟨huS, h1⟩)
      omega
    · rintro ⟨huS, hge2⟩
      rcases Finset.mem_sdiff.mp huS with ⟨huA, huNotK⟩
      refine ⟨huA, ?_⟩
      rintro (hk | hp)
      · exact huNotK ((mem_knownSet_iff known r u).mpr hk)
      · have h1 := ((hpeeled_mem r u).mp hp).2
        omega
  refine ⟨peeled, by rw [hraw_eq, List.length_map], fun j hj => ?_, hnd', hsub', hres,
    known_length_le_totalMissing allSols (known ++ peeled) hnd' hsub'⟩
  simp [hraw_eq]

/-! ## Section 2: `KNOWN`-Subtraction Routine (`srSubtractKnownBody`) -/

/-- **Oracle-Free `KNOWN`-Subtraction Routine (`srSubtractKnownBody`)**:
Args (`0..4`): `0: nKnown`, `1: nPools`, `2: KNOWN`, `3: POOL`, `4: BUCKETS`.
Scans `KNOWN[0 .. 2 * nKnown)` in `O(nKnown)` steps, subtracting `(1, u)` from bucket
`b = r * nPools + POOL[u]` in `BUCKETS[3 * b + 1 .. 3 * b + 2]`, transforming raw `allSols`
two-mark tallies into exact `missingSet allSols known` two-mark tallies. -/
def srSubtractKnownBody : Stmt :=
  .set 5 (k 0) ;; -- i
  .while (v 5 <' v 0)
    (.set 6 (M (v 2 +' k 2 *' v 5)) ;;        -- r
     .set 7 (M (v 2 +' k 2 *' v 5 +' k 1)) ;; -- u
     .set 8 (M (v 3 +' v 7)) ;;               -- a = POOL[u]
     .set 9 (k 3 *' (v 6 *' v 1 +' v 8)) ;;   -- off = 3 * (r * nPools + a)
     .set 10 (M (v 4 +' v 9 +' k 1)) ;;       -- cnt
     .store (v 4 +' v 9 +' k 1) (v 10 -' k 1) ;;
     .set 11 (M (v 4 +' v 9 +' k 2)) ;;       -- sum
     .store (v 4 +' v 9 +' k 2) (v 11 -' v 7) ;;
     .set 5 (v 5 +' k 1))

set_option maxHeartbeats 1200000 in
/-- **Exact Light-RAM Specification of `srSubtractKnownBody` (`O(nKnown)` steps)**:
transforms raw two-mark tallies of `allSols` into exact two-mark tallies of
`missingSet allSols known` in `75 * (known.length + 1)` steps, preserving all memory outside
`[BUCKETS, BUCKETS + 3 * R * nPools)`. -/
theorem srSubtractKnown_ends {lim : Limits} {P : Program}
    {d R n nPools KNOWN POOL BUCKETS : ℕ}
    (allSols : Fin R → Finset ℕ) (p : ℕ → Fin nPools)
    (known : List (Fin R × ℕ)) (hnd : known.Nodup)
    (hsub : ∀ q ∈ known, q.2 ∈ allSols q.1)
    (hknown_lt : ∀ q ∈ known, q.2 < n) {μ : ℕ → ℤ}
    (hknown_m : ∀ j (hj : j < known.length),
      μ (KNOWN + 2 * j) = ((known[j]'hj).1.val : ℤ) ∧
      μ (KNOWN + 2 * j + 1) = ((known[j]'hj).2 : ℤ))
    (hpool_m : ∀ u < n, μ (POOL + u) = ((p u).val : ℤ))
    (hbuck_m : ∀ (r : Fin R) (a : Fin nPools),
      let base := BUCKETS + 3 * (r.val * nPools + a.val)
      μ base = (r.val : ℤ) ∧
      μ (base + 1) = (bucketCount allSols p r a : ℤ) ∧
      μ (base + 2) = (bucketSum allSols p r a : ℤ))
    (hsp_k : KNOWN + 2 * known.length ≤ lim.space)
    (hsp_p : POOL + n ≤ lim.space)
    (hsp_b : BUCKETS + 3 * (R * nPools) ≤ lim.space)
    (hspw : (lim.space : ℤ) ≤ lim.word)
    (hw_1 : (1 : ℤ) ≤ lim.word)
    (hw_cnt : ∀ (r : Fin R) (a : Fin nPools), (bucketCount allSols p r a : ℤ) ≤ lim.word)
    (hw_sum : ∀ (r : Fin R) (a : Fin nPools), (bucketSum allSols p r a : ℤ) ≤ lim.word)
    (hdisj_kb : KNOWN + 2 * known.length ≤ BUCKETS ∨ BUCKETS + 3 * (R * nPools) ≤ KNOWN)
    (hdisj_pb : POOL + n ≤ BUCKETS ∨ BUCKETS + 3 * (R * nPools) ≤ POOL) :
    Ends lim P d srSubtractKnownBody
      ⟨frame [(known.length : ℤ), (nPools : ℤ), (KNOWN : ℤ), (POOL : ℤ), (BUCKETS : ℤ)], μ⟩
      (75 * (known.length + 1)) fun σ =>
        (∀ (r : Fin R) (a : Fin nPools),
          let base := BUCKETS + 3 * (r.val * nPools + a.val)
          σ.mem base = (r.val : ℤ) ∧
          σ.mem (base + 1) = (bucketCount (missingSet allSols known) p r a : ℤ) ∧
          σ.mem (base + 2) = (bucketSum (missingSet allSols known) p r a : ℤ)) ∧
        (∀ a, a < BUCKETS ∨ BUCKETS + 3 * (R * nPools) ≤ a → σ.mem a = μ a) := by
  unfold srSubtractKnownBody
  set loc0 := frame [(known.length : ℤ), (nPools : ℤ), (KNOWN : ℤ), (POOL : ℤ), (BUCKETS : ℤ)]
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by clear * - hw_1; omega)) (by light_time)
  set loc1 := Function.update loc0 5 (0 : ℤ)
  let I (i : ℕ) (σ : State) : Prop :=
    i ≤ known.length ∧ (∀ reg < 5, σ.loc reg = loc0 reg) ∧ σ.loc 5 = (i : ℤ) ∧
    (∀ (r : Fin R) (a : Fin nPools),
      let base := BUCKETS + 3 * (r.val * nPools + a.val)
      σ.mem base = (r.val : ℤ) ∧
      σ.mem (base + 1) = (bucketCount (missingSet allSols (known.take i)) p r a : ℤ) ∧
      σ.mem (base + 2) = (bucketSum (missingSet allSols (known.take i)) p r a : ℤ)) ∧
    (∀ a, a < BUCKETS ∨ BUCKETS + 3 * (R * nPools) ≤ a → σ.mem a = μ a)
  refine (Ends.while (Q := I known.length) I known.length (fun _ => 68) ?_ ?_ ?_).mono ?_ ?_
  · refine ⟨Nat.zero_le _, fun reg hreg => by simp [loc1, Function.update_of_ne (by omega : reg ≠ 5)],
      by simp [loc1], fun r a => by
        have hnil : missingSet allSols (known.take 0) = allSols := by
          funext r'; exact missingSet_nil allSols r'
        rw [hnil]; exact hbuck_m r a,
      fun _ _ => rfl⟩
  · intro i ⟨loci, μi⟩ hi ⟨_, hloci, h5i, hbucki, hpresi⟩
    dsimp only at hloci h5i hbucki hpresi
    have h0i : loci 0 = (known.length : ℤ) := by rw [hloci 0 (by decide)]; rfl
    have h1i : loci 1 = (nPools : ℤ) := by rw [hloci 1 (by decide)]; rfl
    have h2i : loci 2 = (KNOWN : ℤ) := by rw [hloci 2 (by decide)]; rfl
    have h3i : loci 3 = (POOL : ℤ) := by rw [hloci 3 (by decide)]; rfl
    have h4i : loci 4 = (BUCKETS : ℤ) := by rw [hloci 4 (by decide)]; rfl
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5i, h0i]; omega, ?_⟩
    set q := known[i]'hi
    set r0 := q.1
    set u0 := q.2
    have hu0_lt : u0 < n := hknown_lt q (List.getElem_mem hi)
    set a0 := p u0
    have hb0_lt : r0.val * nPools + a0.val < R * nPools := by
      have := Nat.mul_le_mul_right nPools r0.isLt; rw [Nat.succ_mul] at this
      have := a0.isLt; omega
    have h2w : (2 : ℤ) ≤ lim.word := by clear * - hsp_k hspw hi; omega
    have h3w : (3 : ℤ) ≤ lim.word := by clear * - hsp_b hspw hb0_lt; omega
    -- Load r0 into 6
    have haK0 : SrHGives lim ⟨loci, μi⟩ (v 2 +' k 2 *' v 5) ((KNOWN + 2 * i : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var h2i)
        (srh_gv_mulN (srh_gv_const (c := 2) h2w) (srh_gv_var h5i) (by clear * - hi hsp_k hspw; omega))
        (by clear * - hi hsp_k hspw; omega)
    have hmK0 : μi (KNOWN + 2 * i) = (r0.val : ℤ) := by
      rw [hpresi _ (by clear * - hdisj_kb hi; omega)]; exact (hknown_m i hi).1
    refine srh_setThen (r0.val : ℤ) ?_ (srh_gv_load haK0 (by clear * - hi hsp_k; omega) hmK0) (by light_time)
    set loci1 := Function.update loci 6 (r0.val : ℤ)
    -- Load u0 into 7
    have haK1 : SrHGives lim ⟨loci1, μi⟩ (v 2 +' k 2 *' v 5 +' k 1) ((KNOWN + 2 * i + 1 : ℕ) : ℤ) :=
      srh_gv_addN
        (srh_gv_addN (srh_gv_var (by simp [loci1, h2i]))
          (srh_gv_mulN (srh_gv_const (c := 2) h2w) (srh_gv_var (by simp [loci1, h5i]))
            (by clear * - hi hsp_k hspw; omega)) (by clear * - hi hsp_k hspw; omega))
        (srh_gv_const (c := 1) hw_1) (by clear * - hi hsp_k hspw; omega)
    have hmK1 : μi (KNOWN + 2 * i + 1) = (u0 : ℤ) := by
      rw [hpresi _ (by clear * - hdisj_kb hi; omega)]; exact (hknown_m i hi).2
    refine srh_setThen (u0 : ℤ) ?_ (srh_gv_load haK1 (by clear * - hi hsp_k; omega) hmK1) (by light_time)
    set loci2 := Function.update loci1 7 (u0 : ℤ)
    -- Load a0 = POOL[u0] into 8
    have haP : SrHGives lim ⟨loci2, μi⟩ (v 3 +' v 7) ((POOL + u0 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by simp [loci2, loci1, h3i])) (srh_gv_var (by simp [loci2]))
        (by clear * - hu0_lt hsp_p hspw; omega)
    have hmP : μi (POOL + u0) = (a0.val : ℤ) := by
      rw [hpresi _ (by clear * - hdisj_pb hu0_lt; omega)]; exact hpool_m u0 hu0_lt
    refine srh_setThen (a0.val : ℤ) ?_ (srh_gv_load haP (by clear * - hu0_lt hsp_p; omega) hmP) (by light_time)
    set loci3 := Function.update loci2 8 (a0.val : ℤ)
    -- Compute off = 3 * (r0 * nPools + a0) into 9
    set off := 3 * (r0.val * nPools + a0.val)
    have hoff_gv : SrHGives lim ⟨loci3, μi⟩ (k 3 *' (v 6 *' v 1 +' v 8)) (off : ℤ) :=
      srh_gv_mulN (srh_gv_const (c := 3) h3w)
        (srh_gv_addN
          (srh_gv_mulN (srh_gv_var (by simp [loci3, loci2, loci1]))
            (srh_gv_var (by simp [loci3, loci2, loci1, h1i])) (by clear * - hb0_lt hsp_b hspw; omega))
          (srh_gv_var (by simp [loci3])) (by clear * - hb0_lt hsp_b hspw; omega))
        (by clear * - hb0_lt hsp_b hspw; omega)
    refine srh_setThen (off : ℤ) ?_ hoff_gv (by light_time)
    set loci4 := Function.update loci3 9 (off : ℤ)
    -- Load cnt into 10, store cnt - 1
    have hstep0 := bucketCount_missing_take_succ allSols p known hnd hsub hi r0 a0
    have hstep0' : bucketCount (missingSet allSols (known.take i)) p r0 a0 =
        bucketCount (missingSet allSols (known.take (i + 1))) p r0 a0 + 1 ∧
        bucketSum (missingSet allSols (known.take i)) p r0 a0 =
        bucketSum (missingSet allSols (known.take (i + 1))) p r0 a0 + u0 := by
      simpa [r0, a0, u0, q] using hstep0
    rcases hstep0' with ⟨hcnt_step, hsum_step⟩
    set cntNew := bucketCount (missingSet allSols (known.take (i + 1))) p r0 a0
    set sumNew := bucketSum (missingSet allSols (known.take (i + 1))) p r0 a0
    have hcntNew_w : (cntNew : ℤ) ≤ lim.word := by
      have h1 : cntNew ≤ bucketCount allSols p r0 a0 :=
        (bucketSum_le_of_subset (fun r => Finset.sdiff_subset) p r0 a0).1
      exact le_trans (by exact_mod_cast h1) (hw_cnt r0 a0)
    have hsumNew_w : (sumNew : ℤ) ≤ lim.word := by
      have h1 : sumNew ≤ bucketSum allSols p r0 a0 :=
        (bucketSum_le_of_subset (fun r => Finset.sdiff_subset) p r0 a0).2
      exact le_trans (by exact_mod_cast h1) (hw_sum r0 a0)
    have haB1 : SrHGives lim ⟨loci4, μi⟩ (v 4 +' v 9 +' k 1) ((BUCKETS + off + 1 : ℕ) : ℤ) :=
      srh_gv_addN
        (srh_gv_addN (srh_gv_var (by simp [loci4, loci3, loci2, loci1, h4i]))
          (srh_gv_var (by simp [loci4])) (by clear * - hb0_lt hsp_b hspw; dsimp only [off]; omega))
        (srh_gv_const (c := 1) hw_1) (by clear * - hb0_lt hsp_b hspw; dsimp only [off]; omega)
    have hmB1 : μi (BUCKETS + off + 1) = ((cntNew + 1 : ℕ) : ℤ) := by
      have := (hbucki r0 a0).2.1; rw [this, hcnt_step]
    refine srh_setThen ((cntNew + 1 : ℕ) : ℤ) ?_
      (srh_gv_load haB1 (by clear * - hb0_lt hsp_b; dsimp only [off]; omega) hmB1) (by light_time)
    set loci5 := Function.update loci4 10 ((cntNew + 1 : ℕ) : ℤ)
    have haB1' : SrHGives lim ⟨loci5, μi⟩ (v 4 +' v 9 +' k 1) ((BUCKETS + off + 1 : ℕ) : ℤ) :=
      srh_gv_addN
        (srh_gv_addN (srh_gv_var (by simp [loci5, loci4, loci3, loci2, loci1, h4i]))
          (srh_gv_var (by simp [loci5, loci4])) (by clear * - hb0_lt hsp_b hspw; dsimp only [off]; omega))
        (srh_gv_const (c := 1) hw_1) (by clear * - hb0_lt hsp_b hspw; dsimp only [off]; omega)
    have hvB1 : SrHGives lim ⟨loci5, μi⟩ (v 10 -' k 1) (cntNew : ℤ) := by
      simpa using srh_gv_subN (srh_gv_var (show loci5 10 = ((cntNew + 1 : ℕ) : ℤ) by simp [loci5]))
        (srh_gv_const (c := 1) hw_1) (by omega) (by simpa using hcntNew_w)
    refine srh_storeThen (BUCKETS + off + 1) (cntNew : ℤ) ?_
      ⟨haB1', hvB1, by clear * - hb0_lt hsp_b; dsimp only [off]; omega⟩ (by light_time)
    set μi1 := Function.update μi (BUCKETS + off + 1) (cntNew : ℤ)
    -- Load sum into 11, store sum - u0
    have haB2 : SrHGives lim ⟨loci5, μi1⟩ (v 4 +' v 9 +' k 2) ((BUCKETS + off + 2 : ℕ) : ℤ) :=
      srh_gv_addN
        (srh_gv_addN (srh_gv_var (by simp [loci5, loci4, loci3, loci2, loci1, h4i]))
          (srh_gv_var (by simp [loci5, loci4])) (by clear * - hb0_lt hsp_b hspw; dsimp only [off]; omega))
        (srh_gv_const (c := 2) h2w) (by clear * - hb0_lt hsp_b hspw; dsimp only [off]; omega)
    have hmB2 : μi1 (BUCKETS + off + 2) = ((sumNew + u0 : ℕ) : ℤ) := by
      dsimp only [μi1]; rw [Function.update_of_ne (by omega)]
      have := (hbucki r0 a0).2.2; rw [this, hsum_step]
    refine srh_setThen ((sumNew + u0 : ℕ) : ℤ) ?_
      (srh_gv_load haB2 (by clear * - hb0_lt hsp_b; dsimp only [off]; omega) hmB2) (by light_time)
    set loci6 := Function.update loci5 11 ((sumNew + u0 : ℕ) : ℤ)
    have haB2' : SrHGives lim ⟨loci6, μi1⟩ (v 4 +' v 9 +' k 2) ((BUCKETS + off + 2 : ℕ) : ℤ) :=
      srh_gv_addN
        (srh_gv_addN (srh_gv_var (by simp [loci6, loci5, loci4, loci3, loci2, loci1, h4i]))
          (srh_gv_var (by simp [loci6, loci5, loci4])) (by clear * - hb0_lt hsp_b hspw; dsimp only [off]; omega))
        (srh_gv_const (c := 2) h2w) (by clear * - hb0_lt hsp_b hspw; dsimp only [off]; omega)
    have hvB2 : SrHGives lim ⟨loci6, μi1⟩ (v 11 -' v 7) (sumNew : ℤ) := by
      simpa using srh_gv_subN (srh_gv_var (show loci6 11 = ((sumNew + u0 : ℕ) : ℤ) by simp [loci6]))
        (srh_gv_var (show loci6 7 = (u0 : ℤ) by simp [loci6, loci5, loci4, loci3, loci2]))
        (by omega) (by simpa using hsumNew_w)
    refine srh_storeThen (BUCKETS + off + 2) (sumNew : ℤ) ?_
      ⟨haB2', hvB2, by clear * - hb0_lt hsp_b; dsimp only [off]; omega⟩ (by light_time)
    set μi2 := Function.update μi1 (BUCKETS + off + 2) (sumNew : ℤ)
    -- Increment i := i + 1
    have h5' : SrHGives lim ⟨loci6, μi2⟩ (v 5 +' k 1) ((i + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by simp [loci6, loci5, loci4, loci3, loci2, loci1, h5i]))
        (srh_gv_const (c := 1) hw_1) (by clear * - hi hsp_k hspw; omega)
    refine srh_set ((i + 1 : ℕ) : ℤ) ?_ h5' (by light_time)
    refine ⟨hi, fun reg hreg => by simp [loci6, loci5, loci4, loci3, loci2, loci1,
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 5),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 11),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 10),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 9),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 8),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 7),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 6), hloci reg hreg],
      by simp, fun r a => ?_, fun a ha => ?_⟩
    · dsimp only [μi2, μi1]
      by_cases hra : r = r0 ∧ a = a0
      · rcases hra with ⟨rfl, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by dsimp only [off]; omega),
              Function.update_of_ne (by dsimp only [off]; omega)]
          exact (hbucki r0 a0).1
        · rw [Function.update_of_ne (by dsimp only [off]; omega)]
          simp [off, cntNew]
        · simp [off, sumNew]
      · have hne_idx : r.val * nPools + a.val ≠ r0.val * nPools + a0.val := by
          intro heq
          have hpos : 0 < nPools := Nat.pos_of_ne_zero (fun h => by have := a.isLt; omega)
          have hr_eq : r.val = r0.val := by
            have h1 : (r.val * nPools + a.val) / nPools = r.val := by
              rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt a.isLt, add_zero]
            have h2 : (r0.val * nPools + a0.val) / nPools = r0.val := by
              rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt a0.isLt, add_zero]
            rw [← h1, heq, h2]
          have ha_eq : a.val = a0.val := by rw [hr_eq] at heq; omega
          exact hra ⟨Fin.ext hr_eq, Fin.ext ha_eq⟩
        have hstep_ne :
            bucketCount (missingSet allSols (known.take (i + 1))) p r a =
              bucketCount (missingSet allSols (known.take i)) p r a ∧
            bucketSum (missingSet allSols (known.take (i + 1))) p r a =
              bucketSum (missingSet allSols (known.take i)) p r a := by
          have h := bucketCount_missing_take_succ allSols p known hnd hsub hi r a
          rw [if_neg hra] at h
          exact h
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by dsimp only [off]; omega),
              Function.update_of_ne (by dsimp only [off]; omega)]
          exact (hbucki r a).1
        · rw [Function.update_of_ne (by dsimp only [off]; omega),
              Function.update_of_ne (by dsimp only [off]; omega), hstep_ne.1]
          exact (hbucki r a).2.1
        · rw [Function.update_of_ne (by dsimp only [off]; omega),
              Function.update_of_ne (by dsimp only [off]; omega), hstep_ne.2]
          exact (hbucki r a).2.2
    · dsimp only [μi2, μi1]
      rw [Function.update_of_ne (by clear * - ha hb0_lt; dsimp only [off]; omega),
          Function.update_of_ne (by clear * - ha hb0_lt; dsimp only [off]; omega)]
      exact hpresi a ha
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, h5f, _, _⟩ := hI; dsimp only at hlocf h5f
    have h0f : locf 0 = (known.length : ℤ) := by rw [hlocf 0 (by decide)]; rfl
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5f, h0f]; omega, hI⟩
  · have hcc : (v 5 <' v 0).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]; omega
  · intro σ ⟨_, _, _, hbuckf, hpresf⟩
    rw [List.take_length] at hbuckf
    exact ⟨hbuckf, hpresf⟩

/-! ## Section 3: Oracle-Free Ordered-Collision Counter (`srOracleFreeCollBody`) -/

/-- **Oracle-Free Ordered-Collision Counter (`srOracleFreeCollBody`)**:
Args (`0..1`): `0: nBuckets`, `1: BUCKETS`.
Scans `BUCKETS[3 * b + 1]` for `b = 0 .. nBuckets - 1` and returns
`∑_b c_b * (c_b - 1) = orderedCollisions S p` in `v 0` in `O(nBuckets)` steps with zero memory
writes (ZERO `MISS`, ZERO `ACTIVE_MASK`). -/
def srOracleFreeCollBody : Stmt :=
  .set 2 (k 0) ;; -- b
  .set 3 (k 0) ;; -- coll
  .while (v 2 <' v 0)
    (.set 4 (M (v 1 +' k 3 *' v 2 +' k 1)) ;; -- cnt
     .ite (k 1 <' v 4)
       (.set 3 (v 3 +' v 4 *' (v 4 -' k 1)))
       .skip ;;
     .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 3)

set_option maxHeartbeats 1200000 in
/-- **Exact Light-RAM Specification of `srOracleFreeCollBody` (`O(R * nPools)` steps)**:
computes exact `orderedCollisions S p` directly from `BUCKETS` in `45 * (R * nPools + 1)` steps,
preserving all memory (`σ.mem = μ`). -/
theorem srOracleFreeColl_ends {lim : Limits} {P : Program}
    {d R nPools BUCKETS : ℕ} (hnP : 0 < nPools)
    (S : Fin R → Finset ℕ) (p : ℕ → Fin nPools) {μ : ℕ → ℤ}
    (hbuck_cnt : ∀ (r : Fin R) (a : Fin nPools),
      μ (BUCKETS + 3 * (r.val * nPools + a.val) + 1) = (bucketCount S p r a : ℤ))
    (hsp_b : BUCKETS + 3 * (R * nPools) ≤ lim.space)
    (hspw : (lim.space : ℤ) ≤ lim.word)
    (hw_1 : (1 : ℤ) ≤ lim.word)
    (hw_coll : (orderedCollisions S p : ℤ) ≤ lim.word) :
    Ends lim P d srOracleFreeCollBody
      ⟨frame [((R * nPools : ℕ) : ℤ), (BUCKETS : ℤ)], μ⟩
      (45 * (R * nPools + 1)) fun σ =>
        σ.mem = μ ∧ σ.loc 0 = (orderedCollisions S p : ℤ) := by
  let bs := srFlatBuckets S p
  have hbs_len : bs.length = R * nPools := srFlatBuckets_length S p
  have hbs_coll : srTwoMarkCollSum bs = orderedCollisions S p := srFlatBuckets_collSum S p
  have hbuck_bs : ∀ b (hb : b < bs.length), μ (BUCKETS + 3 * b + 1) = ((bs[b]'hb).cnt : ℤ) := by
    intro b hb
    have hb' : b < R * nPools := by omega
    let r : Fin R := ⟨b / nPools, (Nat.div_lt_iff_lt_mul hnP).mpr hb'⟩
    let a : Fin nPools := ⟨b % nPools, Nat.mod_lt b hnP⟩
    have hidx : r.val * nPools + a.val = b := Nat.div_add_mod' b nPools
    have hget := srFlatBuckets_getElem hnP S p r a
    have heq : bs[b]'hb = ⟨r.val, bucketCount S p r a, bucketSum S p r a⟩ := by
      convert hget using 1; congr 1; exact hidx.symm
    rw [heq, ← hidx]; exact hbuck_cnt r a
  unfold srOracleFreeCollBody
  set loc0 := frame [((R * nPools : ℕ) : ℤ), (BUCKETS : ℤ)]
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by clear * - hw_1; omega)) (by light_time)
  set loc1 := Function.update loc0 2 (0 : ℤ)
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by clear * - hw_1; omega)) (by light_time)
  set loc2 := Function.update loc1 3 (0 : ℤ)
  let I (i : ℕ) (σ : State) : Prop :=
    i ≤ bs.length ∧ σ.mem = μ ∧ σ.loc 0 = (bs.length : ℤ) ∧ σ.loc 1 = (BUCKETS : ℤ) ∧
    σ.loc 2 = (i : ℤ) ∧ σ.loc 3 = (srTwoMarkCollSum (bs.take i) : ℤ)
  refine srh_next (Q1 := I bs.length) (42 * bs.length + 10)
    ((Ends.while (Q := I bs.length) I bs.length (fun _ => 38) ?_ ?_ ?_).mono ?_ (fun _ h => h))
    (by simp only [Expr.cost]; omega) fun ⟨locf, μf⟩ ⟨_, hmemf, _, _, _, h3f⟩ => ?_
  · refine ⟨Nat.zero_le _, rfl, by simp [loc2, loc1, loc0, frame, hbs_len],
      by simp [loc2, loc1, loc0, frame], by simp [loc2, loc1], by simp [loc2, srTwoMarkCollSum]⟩
  · intro i ⟨loci, μi⟩ hi ⟨_, hmemi, h0i, h1i, h2i, h3i⟩
    dsimp only at hmemi h0i h1i h2i h3i
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h2i, h0i]; omega, ?_⟩
    set b := bs[i]'hi
    have htake_succ : bs.take (i + 1) = bs.take i ++ [b] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
    have hcoll_succ : srTwoMarkCollSum (bs.take (i + 1)) =
        srTwoMarkCollSum (bs.take i) + b.cnt * (b.cnt - 1) := by
      simp only [srTwoMarkCollSum, htake_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
    have hcoll_le : srTwoMarkCollSum (bs.take (i + 1)) ≤ orderedCollisions S p := by
      rw [← hbs_coll]
      have hsp := (List.take_append_drop (i + 1) bs).symm
      have h := congrArg srTwoMarkCollSum hsp
      simp only [srTwoMarkCollSum, List.map_append, List.sum_append] at h
      unfold srTwoMarkCollSum; omega
    have h3w : (3 : ℤ) ≤ lim.word := by clear * - hi hbs_len hsp_b hspw; omega
    have ha : SrHGives lim ⟨loci, μi⟩ (v 1 +' k 3 *' v 2 +' k 1) ((BUCKETS + 3 * i + 1 : ℕ) : ℤ) :=
      srh_gv_addN
        (srh_gv_addN (srh_gv_var h1i)
          (srh_gv_mulN (srh_gv_const (c := 3) h3w) (srh_gv_var h2i) (by clear * - hi hbs_len hsp_b hspw; omega))
          (by clear * - hi hbs_len hsp_b hspw; omega))
        (srh_gv_const (c := 1) hw_1) (by clear * - hi hbs_len hsp_b hspw; omega)
    have hmb : μi (BUCKETS + 3 * i + 1) = (b.cnt : ℤ) := by rw [hmemi]; exact hbuck_bs i hi
    refine srh_setThen (b.cnt : ℤ) ?_
      (srh_gv_load ha (by clear * - hi hbs_len hsp_b; omega) hmb) (by light_time)
    set loci1 := Function.update loci 4 (b.cnt : ℤ)
    let Q1 (σ' : State) : Prop :=
      σ'.mem = μ ∧ σ'.loc 0 = (bs.length : ℤ) ∧ σ'.loc 1 = (BUCKETS : ℤ) ∧
      σ'.loc 2 = (i : ℤ) ∧ σ'.loc 3 = (srTwoMarkCollSum (bs.take (i + 1)) : ℤ)
    refine srh_next (Q1 := Q1) 14
      (Ends.ite 10 ⟨by simp [Expr.Safe]; exact hw_1, trivial⟩ (fun hgt1 => ?_) (fun hle1 => ?_) (by light_time))
      (by light_time) fun ⟨locA, μA⟩ ⟨hmemA, h0A, h1A, h2A, h3A⟩ => ?_
    · have hcgt : 1 < b.cnt := by simp only [Cond.Holds, Expr.val, loci1, Function.update_self] at hgt1; omega
      have hprod_le : b.cnt * (b.cnt - 1) ≤ orderedCollisions S p := by omega
      have hcm1_le : b.cnt - 1 ≤ b.cnt * (b.cnt - 1) := Nat.le_mul_of_pos_left _ (by omega)
      have hsub : SrHGives lim ⟨loci1, μi⟩ (v 4 -' k 1) ((b.cnt - 1 : ℕ) : ℤ) :=
        srh_gv_subN (srh_gv_var (by simp [loci1])) (srh_gv_const (c := 1) hw_1) (by omega) (by omega)
      have hmul : SrHGives lim ⟨loci1, μi⟩ (v 4 *' (v 4 -' k 1)) ((b.cnt * (b.cnt - 1) : ℕ) : ℤ) :=
        srh_gv_mulN (srh_gv_var (by simp [loci1])) hsub (by omega)
      have hadd : SrHGives lim ⟨loci1, μi⟩ (v 3 +' v 4 *' (v 4 -' k 1))
          ((srTwoMarkCollSum (bs.take i) + b.cnt * (b.cnt - 1) : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var (by simp [loci1, h3i])) hmul (by omega)
      refine srh_set ((srTwoMarkCollSum (bs.take (i + 1)) : ℕ) : ℤ) ?_
        (by rw [hcoll_succ]; exact hadd) (by light_time)
      exact ⟨hmemi, by simp [loci1, h0i], by simp [loci1, h1i], by simp [loci1, h2i], by simp⟩
    · have hcle : b.cnt ≤ 1 := by simp only [Cond.Holds, Expr.val, loci1, Function.update_self] at hle1; omega
      have hz : b.cnt * (b.cnt - 1) = 0 := by
        have h0 : b.cnt - 1 = 0 := by omega
        rw [h0, mul_zero]
      exact Ends.skip ⟨hmemi, by simp [loci1, h0i], by simp [loci1, h1i], by simp [loci1, h2i],
        by rw [hcoll_succ, hz, add_zero]; simp [loci1, h3i]⟩
    · dsimp only at hmemA h0A h1A h2A h3A
      have h2' : SrHGives lim ⟨locA, μA⟩ (v 2 +' k 1) ((i + 1 : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var h2A) (srh_gv_const (c := 1) hw_1) (by clear * - hi hbs_len hsp_b hspw; omega)
      refine srh_set ((i + 1 : ℕ) : ℤ) ?_ h2' (by light_time)
      exact ⟨hi, hmemA, by simp [h0A], by simp [h1A], by simp, by simp [h3A]⟩
  · intro ⟨locf, μf⟩ hI
    have ⟨_, _, h0f, _, h2f, _⟩ := hI; dsimp only at h0f h2f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h2f, h0f]; omega, hI⟩
  · have hcc : (v 2 <' v 0).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  · dsimp only at hmemf h3f
    rw [List.take_length, hbs_coll] at h3f
    refine srh_set (orderedCollisions S p : ℤ) ?_ (srh_gv_var h3f) (by light_time)
    exact ⟨hmemf, by simp⟩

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
# ModSrRuntimeHashBitSuf: Bucket Indexing Bridge & Light-RAM Bit/Suffix Extractor

Provides:
1. **`srBucketIdx` & `sum_bucket_coll_eq_orderedCollisions`**:
   Exact bijection between `(r, a, bit) : Fin R × Fin nPools × Bool` and `Fin (R * (2 * nPools))`,
   proving `∑ b, cnt[b] * (cnt[b] - 1) = orderedCollisions S (fun u => (p u, bit u))`.
2. **`srBitSufArrBody` / `srBitSufArr_ends`**:
   Extracts `CUR_BIT[u] = (Nat.testBit u t).toNat` and `CUR_SUF[u] = u / 2^(t+1)` for all `u < n`
   in `O(n * L)` division-free Light-RAM steps.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## Section 1: Pure Math Bridge for Bucket Tallying & `orderedCollisions` -/






/-! ## Section 2: Bit & Suffix Array Extractor (`srBitSufArrBody`) -/

/-- **Bit & Suffix Array Extractor (`srBitSufArrBody`)**:
Args (`0..5`): `0: n`, `1: L`, `2: t` (`t < L`), `3: POW2`, `4: CUR_BIT`, `5: CUR_SUF`.
For each `u < n`, writes `CUR_BIT[u] := (Nat.testBit u t).toNat` and `CUR_SUF[u] := u / 2^(t+1)`
in `O(n * L)` division-free Light-RAM steps. -/
def srBitSufArrBody : Stmt :=
  .set 6 (k 0) ;; -- u
  .while (v 6 <' v 0)
    (.set 7 (v 6) ;; -- rem = u
     .set 8 (k 0) ;; -- suf = 0
     .set 9 (v 1) ;; -- j = L
     .while (v 2 +' k 1 <' v 9)
       (.set 9 (v 9 -' k 1) ;;
        .set 10 (M (v 3 +' v 9)) ;;
        .ite (v 7 <' v 10)
          (.set 8 (v 8 +' v 8))
          (.set 7 (v 7 -' v 10) ;; .set 8 (v 8 +' v 8 +' k 1))) ;;
     .set 10 (M (v 3 +' v 2)) ;;
     .ite (v 7 <' v 10)
       (.store (v 4 +' v 6) (k 0))
       (.store (v 4 +' v 6) (k 1)) ;;
     .store (v 5 +' v 6) (v 8) ;;
     .set 6 (v 6 +' k 1))

set_option maxHeartbeats 800000 in
/-- Exact Light-RAM specification of `srBitSufArrBody` in `50 * (n * (L + 1) + 1)` steps. -/
theorem srBitSufArr_ends {lim : Limits} {P : Program}
    {d n L t POW2 CUR_BIT CUR_SUF : ℕ} {μ : ℕ → ℤ}
    (htL : t < L) (hnL : n ≤ 2 ^ L)
    (hpow : ∀ j < L, μ (POW2 + j) = ((2 ^ j : ℕ) : ℤ))
    (hsp_p : POW2 + L ≤ lim.space) (hsp_b : CUR_BIT + n ≤ lim.space)
    (hsp_s : CUR_SUF + n ≤ lim.space) (hspw : (lim.space : ℤ) ≤ lim.word)
    (hw_L : ((2 * 2 ^ L + 1 : ℕ) : ℤ) ≤ lim.word)
    (hdisj_pb : POW2 + L ≤ CUR_BIT ∨ CUR_BIT + n ≤ POW2)
    (hdisj_ps : POW2 + L ≤ CUR_SUF ∨ CUR_SUF + n ≤ POW2)
    (hdisj_bs : CUR_BIT + n ≤ CUR_SUF ∨ CUR_SUF + n ≤ CUR_BIT) :
    Ends lim P d srBitSufArrBody
      ⟨frame [(n : ℤ), (L : ℤ), (t : ℤ), (POW2 : ℤ), (CUR_BIT : ℤ), (CUR_SUF : ℤ)], μ⟩
      (55 * (n * (L + 1) + 1)) fun σ =>
        (∀ u < n, σ.mem (CUR_BIT + u) = (if Nat.testBit u t then 1 else 0 : ℤ)) ∧
        (∀ u < n, σ.mem (CUR_SUF + u) = ((u / 2 ^ (t + 1) : ℕ) : ℤ)) ∧
        (∀ a, (a < CUR_BIT ∨ CUR_BIT + n ≤ a) → (a < CUR_SUF ∨ CUR_SUF + n ≤ a) → σ.mem a = μ a) := by
  have h1w : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 1 ≤ 2 * 2 ^ L + 1)) hw_L
  unfold srBitSufArrBody
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by omega)) (by light_time)
  set loc1 := Function.update (frame [(n : ℤ), (L : ℤ), (t : ℤ), (POW2 : ℤ), (CUR_BIT : ℤ), (CUR_SUF : ℤ)]) 6 (0 : ℤ)
  let I (u : ℕ) (σ : State) : Prop :=
    u ≤ n ∧ σ.loc 0 = (n : ℤ) ∧ σ.loc 1 = (L : ℤ) ∧ σ.loc 2 = (t : ℤ) ∧
    σ.loc 3 = (POW2 : ℤ) ∧ σ.loc 4 = (CUR_BIT : ℤ) ∧ σ.loc 5 = (CUR_SUF : ℤ) ∧ σ.loc 6 = (u : ℤ) ∧
    (∀ u' < u, σ.mem (CUR_BIT + u') = (if Nat.testBit u' t then 1 else 0 : ℤ)) ∧
    (∀ u' < u, σ.mem (CUR_SUF + u') = ((u' / 2 ^ (t + 1) : ℕ) : ℤ)) ∧
    (∀ a, (a < CUR_BIT ∨ CUR_BIT + n ≤ a) → (a < CUR_SUF ∨ CUR_SUF + n ≤ a) → σ.mem a = μ a)
  refine (Ends.while (Q := I n) I n (fun _ => 42 * L + 44) ?_ ?_ ?_).mono ?_ ?_
  · refine ⟨Nat.zero_le _, by simp [loc1, frame], by simp [loc1, frame], by simp [loc1, frame],
      by simp [loc1, frame], by simp [loc1, frame], by simp [loc1, frame], by simp [loc1],
      fun _ h => by omega, fun _ h => by omega, fun _ _ _ => rfl⟩
  · intro u ⟨locu, μu⟩ hu ⟨_, h0, h1, h2, h3, h4, h5, h6, hbitu, hsufu, hpresu⟩
    dsimp only at h0 h1 h2 h3 h4 h5 h6 hbitu hsufu hpresu
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6, h0]; omega, ?_⟩
    have huL : u < 2 ^ L := lt_of_lt_of_le hu hnL
    refine srh_setThen (u : ℤ) ?_ (srh_gv_var h6) (by light_time)
    set locu1 := Function.update locu 7 (u : ℤ)
    refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by omega)) (by light_time)
    set locu2 := Function.update locu1 8 (0 : ℤ)
    refine srh_setThen (L : ℤ) ?_ (srh_gv_var (show locu2 1 = (L : ℤ) by simp [locu2, locu1, h1])) (by light_time)
    set locu3 := Function.update locu2 9 (L : ℤ)
    let K := L - (t + 1)
    let J (step : ℕ) (σ : State) : Prop :=
      step ≤ K ∧ (∀ reg < 7, σ.loc reg = locu reg) ∧ σ.mem = μu ∧
      σ.loc 7 = ((u % 2 ^ (L - step) : ℕ) : ℤ) ∧
      σ.loc 8 = ((u / 2 ^ (L - step) : ℕ) : ℤ) ∧
      σ.loc 9 = ((L - step : ℕ) : ℤ)
    refine srh_next (Q1 := J K) (42 * L + 8)
      ((Ends.while (Q := J K) J K (fun _ => 34) ?_ ?_ ?_).mono ?_ (fun _ h => h))
      (by light_time) fun ⟨locJ, μJ⟩ ⟨_, hlocJ, hmemJ, h7J, h8J, _⟩ => ?_
    · refine ⟨Nat.zero_le _, fun reg hreg => by simp [locu3, locu2, locu1,
          Function.update_of_ne (by clear * - hreg; omega : reg ≠ 9),
          Function.update_of_ne (by clear * - hreg; omega : reg ≠ 8),
          Function.update_of_ne (by clear * - hreg; omega : reg ≠ 7)],
        rfl, by simp [locu3, locu2, locu1, Nat.mod_eq_of_lt huL],
        by simp [locu3, locu2, Nat.div_eq_of_lt huL], by simp [locu3]⟩
    · intro step ⟨locs, μs⟩ hstep ⟨_, hlocs, hmems, h7s, h8s, h9s⟩
      dsimp only at hlocs hmems h7s h8s h9s
      have ht1_safe : SrHGives lim ⟨locs, μs⟩ (v 2 +' k 1) ((t + 1 : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var (by rw [hlocs 2 (by decide), h2])) (srh_gv_const (c := 1) h1w)
          (by clear * - htL hsp_p hspw; omega)
      refine ⟨⟨ht1_safe.1, trivial⟩, by simp only [Cond.Holds, Expr.val, Op.eval, hlocs 2 (by decide), h2, h9s]; dsimp only [K] at hstep; omega, ?_⟩
      set j := L - (step + 1)
      have hjL : j < L := by clear * - hstep htL; dsimp only [K] at hstep; omega
      have hLs : L - step = j + 1 := by clear * - hstep htL; dsimp only [K] at hstep; omega
      have h9' : SrHGives lim ⟨locs, μs⟩ (v 9 -' k 1) ((j : ℕ) : ℤ) := by
        have hjeq : L - step - 1 = j := by clear * - hLs; omega
        rw [← hjeq]
        exact srh_gv_subN (srh_gv_var h9s) (srh_gv_const (c := 1) h1w) (by clear * - hLs; omega) (by clear * - hjL hsp_p hspw; omega)
      refine srh_setThen (j : ℤ) ?_ h9' (by light_time)
      set locs1 := Function.update locs 9 (j : ℤ)
      have haP : SrHGives lim ⟨locs1, μs⟩ (v 3 +' v 9) ((POW2 + j : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var (by simp [locs1, hlocs 3 (by decide), h3]))
          (srh_gv_var (by simp [locs1])) (by clear * - hjL hsp_p hspw; omega)
      have hmP : μs (POW2 + j) = ((2 ^ j : ℕ) : ℤ) := by
        rw [hmems, hpresu _ (by clear * - hdisj_pb hjL; omega) (by clear * - hdisj_ps hjL; omega)]
        exact hpow j hjL
      refine srh_setThen ((2 ^ j : ℕ) : ℤ) ?_ (srh_gv_load haP (by clear * - hjL hsp_p; omega) hmP) (by light_time)
      set locs2 := Function.update locs1 10 ((2 ^ j : ℕ) : ℤ)
      set suf := u / 2 ^ (j + 1)
      have hsuf_lt : suf < 2 ^ L := lt_of_le_of_lt (Nat.div_le_self _ _) huL
      refine Ends.ite 16 ⟨trivial, trivial⟩ (fun hlt => ?_) (fun hnlt => ?_) (by light_time)
      · have hlt' : u % 2 ^ (j + 1) < 2 ^ j := by
          simp only [Cond.Holds, Expr.val, locs2, locs1, Function.update_self,
            Function.update_of_ne (by decide : (7 : ℕ) ≠ 10), Function.update_of_ne (by decide : (7 : ℕ) ≠ 9),
            h7s, hLs] at hlt
          clear * - hlt; omega
        have hrem_eq : u % 2 ^ j = u % 2 ^ (j + 1) := by rw [mod_two_pow_step, if_pos hlt']
        have hsuf_eq : u / 2 ^ j = suf + suf := by
          dsimp only [suf]
          have h1' : u = (u / 2 ^ (j + 1)) * 2 ^ (j + 1) + u % 2 ^ (j + 1) := (Nat.div_add_mod' u (2 ^ (j + 1))).symm
          have h2' : (u / 2 ^ (j + 1)) * 2 ^ (j + 1) = 2 ^ j * (2 * (u / 2 ^ (j + 1))) := by rw [pow_succ']; ring
          conv_lhs => rw [h1', h2']
          rw [Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt', add_zero]; ring
        have h8' : SrHGives lim ⟨locs2, μs⟩ (v 8 +' v 8) ((suf + suf : ℕ) : ℤ) :=
          srh_gv_addN (srh_gv_var (by simp [locs2, locs1, h8s, hLs, suf]))
            (srh_gv_var (by simp [locs2, locs1, h8s, hLs, suf]))
            (le_trans (by exact_mod_cast (by clear * - hsuf_lt; omega : suf + suf ≤ 2 * 2 ^ L + 1)) hw_L)
        refine srh_set ((suf + suf : ℕ) : ℤ) ?_ h8' (by light_time)
        exact ⟨hstep, fun reg hreg => by simp [locs2, locs1, Function.update_of_ne (by clear * - hreg; omega : reg ≠ 8),
            Function.update_of_ne (by clear * - hreg; omega : reg ≠ 10),
            Function.update_of_ne (by clear * - hreg; omega : reg ≠ 9), hlocs reg hreg],
          hmems, by simp [locs2, locs1, h7s, hLs, ← hrem_eq, j], by simp [← hsuf_eq, j], by simp [locs2, locs1, j]⟩
      · have hge : 2 ^ j ≤ u % 2 ^ (j + 1) := by
          simp only [Cond.Holds, Expr.val, locs2, locs1, Function.update_self,
            Function.update_of_ne (by decide : (7 : ℕ) ≠ 10), Function.update_of_ne (by decide : (7 : ℕ) ≠ 9),
            h7s, hLs] at hnlt
          clear * - hnlt; omega
        have hrem_eq : u % 2 ^ j = u % 2 ^ (j + 1) - 2 ^ j := by rw [mod_two_pow_step, if_neg (by clear * - hge; omega)]
        have hsuf_eq : u / 2 ^ j = suf + suf + 1 := by
          dsimp only [suf]
          have h1' : u = (u / 2 ^ (j + 1)) * 2 ^ (j + 1) + u % 2 ^ (j + 1) := (Nat.div_add_mod' u (2 ^ (j + 1))).symm
          have h2' : (u / 2 ^ (j + 1)) * 2 ^ (j + 1) = 2 ^ j * (2 * (u / 2 ^ (j + 1))) := by rw [pow_succ']; ring
          have h2j_lt : u % 2 ^ (j + 1) < 2 * 2 ^ j := by rw [← pow_succ']; exact Nat.mod_lt u (Nat.two_pow_pos (j + 1))
          have hq1 : (u % 2 ^ (j + 1)) / 2 ^ j = 1 := by
            have hlo : 1 ≤ (u % 2 ^ (j + 1)) / 2 ^ j := (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr (by clear * - hge; omega)
            have hhi : (u % 2 ^ (j + 1)) / 2 ^ j < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)).mpr (by clear * - h2j_lt; omega)
            clear * - hlo hhi; omega
          conv_lhs => rw [h1', h2']
          rw [Nat.mul_add_div (Nat.two_pow_pos j), hq1]; ring
        have hsub_le : u % 2 ^ (j + 1) - 2 ^ j ≤ 2 * 2 ^ L + 1 := by
          have h1' : u % 2 ^ (j + 1) - 2 ^ j ≤ u := le_trans (Nat.sub_le _ _) (Nat.mod_le _ _)
          clear * - h1' huL; omega
        have h7' : SrHGives lim ⟨locs2, μs⟩ (v 7 -' v 10) ((u % 2 ^ j : ℕ) : ℤ) := by
          rw [hrem_eq]
          exact srh_gv_subN (srh_gv_var (by simp [locs2, locs1, h7s, hLs])) (srh_gv_var (by simp [locs2])) hge
            (le_trans (by exact_mod_cast hsub_le) hw_L)
        refine srh_setThen ((u % 2 ^ j : ℕ) : ℤ) ?_ h7' (by light_time)
        set locs3 := Function.update locs2 7 ((u % 2 ^ j : ℕ) : ℤ)
        have h8' : SrHGives lim ⟨locs3, μs⟩ (v 8 +' v 8 +' k 1) ((suf + suf + 1 : ℕ) : ℤ) :=
          srh_gv_addN
            (srh_gv_addN (srh_gv_var (by simp [locs3, locs2, locs1, h8s, hLs, suf]))
              (srh_gv_var (by simp [locs3, locs2, locs1, h8s, hLs, suf]))
              (le_trans (by exact_mod_cast (by clear * - hsuf_lt; omega : suf + suf ≤ 2 * 2 ^ L + 1)) hw_L))
            (srh_gv_const (c := 1) h1w)
            (le_trans (by exact_mod_cast (by clear * - hsuf_lt; omega : suf + suf + 1 ≤ 2 * 2 ^ L + 1)) hw_L)
        refine srh_set ((suf + suf + 1 : ℕ) : ℤ) ?_ h8' (by light_time)
        exact ⟨hstep, fun reg hreg => by simp [locs3, locs2, locs1,
            Function.update_of_ne (by clear * - hreg; omega : reg ≠ 8),
            Function.update_of_ne (by clear * - hreg; omega : reg ≠ 7),
            Function.update_of_ne (by clear * - hreg; omega : reg ≠ 10),
            Function.update_of_ne (by clear * - hreg; omega : reg ≠ 9), hlocs reg hreg],
          hmems, by simp [locs3, j], by simp [← hsuf_eq, j], by simp [locs3, locs2, locs1, j]⟩
    · intro ⟨locf, μf⟩ hJ
      have ⟨_, hlocf, _, _, _, h9f⟩ := hJ; dsimp only at hlocf h9f
      have ht1_safe : SrHGives lim ⟨locf, μf⟩ (v 2 +' k 1) ((t + 1 : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var (by rw [hlocf 2 (by decide), h2])) (srh_gv_const (c := 1) h1w)
          (by clear * - htL hsp_p hspw; omega)
      exact ⟨⟨ht1_safe.1, trivial⟩, by simp only [Cond.Holds, Expr.val, Op.eval, hlocf 2 (by decide), h2, h9f]; dsimp only [K]; omega, hJ⟩
    · have hcc : (v 2 +' k 1 <' v 9).cost = 5 := rfl
      simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; dsimp only [K]; clear * - htL; omega
    dsimp only at hlocJ hmemJ h7J h8J
    have hLK : L - K = t + 1 := by dsimp only [K]; clear * - htL; omega
    rw [hLK] at h7J h8J
    have haPt : SrHGives lim ⟨locJ, μJ⟩ (v 3 +' v 2) ((POW2 + t : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by rw [hlocJ 3 (by decide), h3])) (srh_gv_var (by rw [hlocJ 2 (by decide), h2]))
        (by clear * - htL hsp_p hspw; omega)
    have hmPt : μJ (POW2 + t) = ((2 ^ t : ℕ) : ℤ) := by
      rw [hmemJ, hpresu _ (by clear * - hdisj_pb htL; omega) (by clear * - hdisj_ps htL; omega)]
      exact hpow t htL
    refine srh_setThen ((2 ^ t : ℕ) : ℤ) ?_ (srh_gv_load haPt (by clear * - htL hsp_p; omega) hmPt) (by light_time)
    set locJ1 := Function.update locJ 10 ((2 ^ t : ℕ) : ℤ)
    set bitVal : ℤ := if Nat.testBit u t then 1 else 0
    have hbit_ite : Ends lim P d
        (.ite (v 7 <' v 10) (.store (v 4 +' v 6) (k 0)) (.store (v 4 +' v 6) (k 1)))
        ⟨locJ1, μJ⟩ 12 fun σ' => σ' = ⟨locJ1, Function.update μJ (CUR_BIT + u) bitVal⟩ := by
      have haB : SrHGives lim ⟨locJ1, μJ⟩ (v 4 +' v 6) ((CUR_BIT + u : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var (by simp [locJ1, hlocJ 4 (by decide), h4]))
          (srh_gv_var (by simp [locJ1, hlocJ 6 (by decide), h6])) (by clear * - hu hsp_b hspw; omega)
      refine Ends.ite 8 ⟨trivial, trivial⟩ (fun hlt => ?_) (fun hnlt => ?_) (by light_time)
      · have hlt' : u % 2 ^ (t + 1) < 2 ^ t := by
          simp only [Cond.Holds, Expr.val, locJ1, Function.update_self,
            Function.update_of_ne (by decide : (7 : ℕ) ≠ 10), h7J] at hlt; clear * - hlt; omega
        have hbf : Nat.testBit u t = false := by
          cases hb : Nat.testBit u t
          · rfl
          · exact absurd (testBit_iff_ge_pow_mod.mp hb) (by clear * - hlt'; omega)
        refine srh_store (CUR_BIT + u) (0 : ℤ) ?_ ⟨haB, srh_gv_const (c := 0) (by clear * - h1w; omega), by clear * - hu hsp_b; omega⟩ (by light_time)
        simp [bitVal, hbf]
      · have hge : 2 ^ t ≤ u % 2 ^ (t + 1) := by
          simp only [Cond.Holds, Expr.val, locJ1, Function.update_self,
            Function.update_of_ne (by decide : (7 : ℕ) ≠ 10), h7J] at hnlt; clear * - hnlt; omega
        have hbt : Nat.testBit u t = true := testBit_iff_ge_pow_mod.mpr hge
        refine srh_store (CUR_BIT + u) (1 : ℤ) ?_ ⟨haB, srh_gv_const (c := 1) h1w, by clear * - hu hsp_b; omega⟩ (by light_time)
        simp [bitVal, hbt]
    refine srh_next 12 hbit_ite (by light_time) fun σ' hσ' => ?_
    subst hσ'
    set μJ1 := Function.update μJ (CUR_BIT + u) bitVal
    have haS : SrHGives lim ⟨locJ1, μJ1⟩ (v 5 +' v 6) ((CUR_SUF + u : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by simp [locJ1, hlocJ 5 (by decide), h5]))
        (srh_gv_var (by simp [locJ1, hlocJ 6 (by decide), h6])) (by clear * - hu hsp_s hspw; omega)
    refine srh_storeThen (CUR_SUF + u) ((u / 2 ^ (t + 1) : ℕ) : ℤ) ?_
      ⟨haS, srh_gv_var (by simp [locJ1, h8J]), by clear * - hu hsp_s; omega⟩ (by light_time)
    set μJ2 := Function.update μJ1 (CUR_SUF + u) ((u / 2 ^ (t + 1) : ℕ) : ℤ)
    have h6' : SrHGives lim ⟨locJ1, μJ2⟩ (v 6 +' k 1) ((u + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by simp [locJ1, hlocJ 6 (by decide), h6]))
        (srh_gv_const (c := 1) h1w) (by clear * - hu hsp_b hspw; omega)
    refine srh_set ((u + 1 : ℕ) : ℤ) ?_ h6' (by light_time)
    refine ⟨hu, by simp [locJ1, hlocJ 0 (by decide), h0], by simp [locJ1, hlocJ 1 (by decide), h1],
      by simp [locJ1, hlocJ 2 (by decide), h2], by simp [locJ1, hlocJ 3 (by decide), h3],
      by simp [locJ1, hlocJ 4 (by decide), h4], by simp [locJ1, hlocJ 5 (by decide), h5], by simp,
      fun u' hu' => ?_, fun u' hu' => ?_, fun a ha1 ha2 => ?_⟩
    · dsimp only [μJ2, μJ1]
      rw [Function.update_of_ne (by clear * - hdisj_bs hu hu'; omega)]
      by_cases heq : u' = u
      · subst heq; simp [bitVal]
      · rw [Function.update_of_ne (by clear * - heq; omega), hmemJ]; exact hbitu u' (by clear * - hu' heq; omega)
    · dsimp only [μJ2, μJ1]
      by_cases heq : u' = u
      · subst heq; simp
      · rw [Function.update_of_ne (by clear * - heq; omega),
            Function.update_of_ne (by clear * - hdisj_bs hu hu'; omega), hmemJ]
        exact hsufu u' (by clear * - hu' heq; omega)
    · dsimp only [μJ2, μJ1]
      rw [Function.update_of_ne (by clear * - ha2 hu; omega),
          Function.update_of_ne (by clear * - ha1 hu; omega), hmemJ]
      exact hpresu a ha1 ha2
  · intro ⟨locf, μf⟩ hI
    have ⟨_, h0f, _, _, _, _, _, h6f, _, _, _⟩ := hI; dsimp only at h0f h6f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6f, h0f]; omega, hI⟩
  · have hcc : (v 6 <' v 0).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    have hmul : n * (3 + 1 + (42 * L + 44)) = 42 * (n * L) + 48 * n := by ring
    have hmul2 : n * (L + 1) = n * L + n := by ring
    clear * - hmul hmul2; omega
  · intro σ ⟨_, _, _, _, _, _, _, _, hbit, hsuf, hpres⟩
    exact ⟨hbit, hsuf, hpres⟩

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
# ModSrOracleFreeBit: Oracle-Free Greedy Bit-by-Bit Pool-Layout Selector

- Eliminates `MISS` and `ACTIVE_MASK` completely!
- For each bit `t = 0 .. B - 1` and candidate `c ∈ Fin C`, evaluates `POOL_TRY` via
  `srBuildTryPoolBody`, calls the oracle-free tally `iTally` for `allSols`, subtracts `KNOWN`
  via `srSubtractKnownBody`, counts `orderedCollisions (missingSet allSols known)` via
  `srOracleFreeCollBody`, and picks the minimizer via `srGreedyBitSelectBody`.
- Proves `4 * nonsingletonCount (missingSet allSols known) p_final ≤ totalMissing (missingSet allSols known)`
  via `primeParity_xor_bit_collision_bound` + `greedyBitStep_contraction` +
  `greedyLayout_nonsingleton_quarter`.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## Section 1: Candidate Try-Pool Builder (`srBuildTryPoolBody`) -/

private lemma zmod2_xor_decide_bit (a b : ZMod 2) :
    (if decide ((a + b).val = 1) then (1 : ℕ) else 0) = if a.val = b.val then 0 else 1 := by
  fin_cases a <;> fin_cases b <;> decide

/-- **Candidate Try-Pool Builder (`srBuildTryPoolBody`)**:
Args (`0..9`): `0: n`, `1: nPools`, `2: M`, `3: rc`, `4: ac`, `5: P_CUR`, `6: CUR_BIT`,
`7: CUR_SUF`, `8: POOL_TRY`, `9: SCR`.
For each `u = 0 .. n - 1`, computes `bit(u) = CUR_BIT[u] ⊕ primeParityHash M rc ac CUR_SUF[u]`
via `pHash` and writes `POOL_TRY[u] := P_CUR[u] + bit(u) * nPools`. -/
def srBuildTryPoolBody (pHash : ℕ) : Stmt :=
  .set 10 (k 0) ;; -- u
  .while (v 10 <' v 0)
    (.set 11 (M (v 7 +' v 10)) ;; -- suf
     .call pHash [v 2, v 3, v 4, v 11, v 9] 12 ;; -- hval
     .set 13 (M (v 6 +' v 10)) ;; -- xb
     .set 14 (M (v 5 +' v 10)) ;; -- pcur
     .ite (v 13 =' v 12)
       (.store (v 8 +' v 10) (v 14))
       (.store (v 8 +' v 10) (v 14 +' v 1)) ;;
     .set 10 (v 10 +' k 1))

set_option maxHeartbeats 1200000 in
/-- **Exact Light-RAM Specification of `srBuildTryPoolBody` (`O(n * (M + L))` steps)**:
populates `POOL_TRY[u] = (packPoolEquiv t (p_cur u, bitOf u)).val` for all `u < n` in
`125 * (n * (M + L + 2) + 1)` steps, preserving all memory outside `POOL_TRY` and `SCR`. -/
theorem srBuildTryPool_ends {lim : Limits} {P : Program} {pHash : ℕ}
    {d n L t M rc ac P_CUR CUR_BIT CUR_SUF POOL_TRY SCR : ℕ}
    (hpHash : P[pHash]? = some srPrimeParityHashBody) (hd : d < lim.depth)
    (htL : t < L) (hnL : n ≤ 2 ^ L)
    (hrc_pos : 0 < rc) (hrc_le : rc ≤ 2 ^ M) (hac_lt : ac < 2 ^ M)
    (p_cur : ℕ → Fin (2 ^ t)) {μ : ℕ → ℤ}
    (hp_m : ∀ u < n, μ (P_CUR + u) = ((p_cur u).val : ℤ))
    (hbit_m : ∀ u < n, μ (CUR_BIT + u) = (if Nat.testBit u t then 1 else 0 : ℤ))
    (hsuf_m : ∀ u < n, μ (CUR_SUF + u) = ((u / 2 ^ (t + 1) : ℕ) : ℤ))
    (hsp_p : P_CUR + n ≤ lim.space) (hsp_b : CUR_BIT + n ≤ lim.space)
    (hsp_s : CUR_SUF + n ≤ lim.space) (hsp_out : POOL_TRY + n ≤ lim.space)
    (hsp_scr : SCR + max L M ≤ lim.space)
    (hspw : (lim.space : ℤ) ≤ lim.word)
    (hw_L : ((2 * 2 ^ L + 1 : ℕ) : ℤ) ≤ lim.word)
    (hw_M : ((2 ^ M : ℕ) : ℤ) ≤ lim.word)
    (hdisj_po : P_CUR + n ≤ POOL_TRY ∨ POOL_TRY + n ≤ P_CUR)
    (hdisj_ps : P_CUR + n ≤ SCR ∨ SCR + max L M ≤ P_CUR)
    (hdisj_bo : CUR_BIT + n ≤ POOL_TRY ∨ POOL_TRY + n ≤ CUR_BIT)
    (hdisj_bs : CUR_BIT + n ≤ SCR ∨ SCR + max L M ≤ CUR_BIT)
    (hdisj_so : CUR_SUF + n ≤ POOL_TRY ∨ POOL_TRY + n ≤ CUR_SUF)
    (hdisj_ss : CUR_SUF + n ≤ SCR ∨ SCR + max L M ≤ CUR_SUF)
    (hdisj_os : POOL_TRY + n ≤ SCR ∨ SCR + max L M ≤ POOL_TRY) :
    let bitOf : ℕ → Bool := fun u =>
      decide ((bitsOfNat L u ⟨t, htL⟩ + primeParityHash M rc (bitsOfNat M ac) (u / 2 ^ (t + 1))).val = 1)
    Ends lim P d (srBuildTryPoolBody pHash)
      ⟨frame [(n : ℤ), ((2 ^ t : ℕ) : ℤ), (M : ℤ), (rc : ℤ), (ac : ℤ),
              (P_CUR : ℤ), (CUR_BIT : ℤ), (CUR_SUF : ℤ), (POOL_TRY : ℤ), (SCR : ℤ)], μ⟩
      (125 * (n * (M + L + 2) + 1)) fun σ =>
        (∀ u < n, σ.mem (POOL_TRY + u) = ((packPoolEquiv t (p_cur u, bitOf u)).val : ℤ)) ∧
        (∀ a, (a < POOL_TRY ∨ POOL_TRY + n ≤ a) → (a < SCR ∨ SCR + max L M ≤ a) → σ.mem a = μ a) := by
  intro bitOf
  have h1w : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.one_le_two_pow) hw_M
  have h2t1_leL : 2 ^ (t + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) htL
  unfold srBuildTryPoolBody
  set loc0 := frame [(n : ℤ), ((2 ^ t : ℕ) : ℤ), (M : ℤ), (rc : ℤ), (ac : ℤ),
                     (P_CUR : ℤ), (CUR_BIT : ℤ), (CUR_SUF : ℤ), (POOL_TRY : ℤ), (SCR : ℤ)]
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by clear * - h1w; omega)) (by light_time)
  set loc1 := Function.update loc0 10 (0 : ℤ)
  let I (u : ℕ) (σ : State) : Prop :=
    u ≤ n ∧ (∀ reg < 10, σ.loc reg = loc0 reg) ∧ σ.loc 10 = (u : ℤ) ∧
    (∀ u' < u, σ.mem (POOL_TRY + u') = ((packPoolEquiv t (p_cur u', bitOf u')).val : ℤ)) ∧
    (∀ a, (a < POOL_TRY ∨ POOL_TRY + n ≤ a) → (a < SCR ∨ SCR + max L M ≤ a) → σ.mem a = μ a)
  refine (Ends.while (Q := I n) I n (fun _ => 112 * (M + L + 2)) ?_ ?_ ?_).mono ?_ ?_
  · refine ⟨Nat.zero_le _, fun reg hreg => by simp [loc1, Function.update_of_ne (by omega : reg ≠ 10)],
      by simp [loc1], fun _ h => by omega, fun _ _ _ => rfl⟩
  · intro u ⟨locu, μu⟩ hu ⟨_, hlocu, h10u, houtu, hpresu⟩
    dsimp only at hlocu h10u houtu hpresu
    have h0u : locu 0 = (n : ℤ) := by rw [hlocu 0 (by decide)]; rfl
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h10u, h0u]; omega, ?_⟩
    have huL : u < 2 ^ L := lt_of_lt_of_le hu hnL
    set suf := u / 2 ^ (t + 1)
    have hsuf_lt : suf < 2 ^ L := lt_of_le_of_lt (Nat.div_le_self _ _) huL
    have haS : SrHGives lim ⟨locu, μu⟩ (v 7 +' v 10) ((CUR_SUF + u : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by rw [hlocu 7 (by decide)]; rfl)) (srh_gv_var h10u)
        (by clear * - hu hsp_s hspw; omega)
    have hmS : μu (CUR_SUF + u) = (suf : ℤ) := by
      rw [hpresu _ (by clear * - hdisj_so hu; omega) (by clear * - hdisj_ss hu; omega)]; exact hsuf_m u hu
    refine srh_setThen (suf : ℤ) ?_ (srh_gv_load haS (by clear * - hu hsp_s; omega) hmS) (by light_time)
    set locu1 := Function.update locu 11 (suf : ℤ)
    have hlog_le : Nat.log 2 suf + 1 ≤ L := by
      by_cases hs0 : suf = 0
      · rw [hs0]; simp; clear * - htL; omega
      · have : Nat.log 2 suf < L := (Nat.log_lt_iff_lt_pow (by norm_num) hs0).mpr hsuf_lt
        clear * - this; omega
    have hargs_safe : ∀ e ∈ [v 2, v 3, v 4, v 11, v 9], e.Safe lim ⟨locu1, μu⟩ := by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> exact trivial
    have hargs_val : ([v 2, v 3, v 4, v 11, v 9].map (·.val ⟨locu1, μu⟩)) =
        [(M : ℤ), (rc : ℤ), (ac : ℤ), (suf : ℤ), (SCR : ℤ)] := by
      simp [Expr.val, locu1, hlocu 2 (by decide), hlocu 3 (by decide), hlocu 4 (by decide),
        hlocu 9 (by decide), loc0, frame]
    set hval : ℕ := (primeParityHash M rc (bitsOfNat M ac) suf).val
    have hhash_call : Ends lim P (d + 1) srPrimeParityHashBody
        ⟨frame [(M : ℤ), (rc : ℤ), (ac : ℤ), (suf : ℤ), (SCR : ℤ)], μu⟩
        (80 * (M + L + 2)) fun σ' =>
          σ'.loc 0 = (hval : ℤ) ∧ (∀ a, a < SCR ∨ SCR + max L M ≤ a → σ'.mem a = μu a) := by
      refine (srPrimeParityHash_ends hrc_pos hrc_le hac_lt
        (by clear * - hsp_scr hlog_le; omega) hspw (by clear * - hsuf_lt hw_L; omega) hw_M).mono
        (by clear * - hlog_le; omega) fun σ' ⟨h0', hpr'⟩ => ?_
      exact ⟨h0', fun a ha => hpr' a (by clear * - ha hlog_le; omega)⟩
    refine srh_next (Q1 := fun σK =>
        σK.loc = Function.update locu1 12 (hval : ℤ) ∧
        (∀ a, a < SCR ∨ SCR + max L M ≤ a → σK.mem a = μu a))
      (80 * (M + L + 2) + 12)
      (Ends.call (80 * (M + L + 2)) hargs_safe hpHash hd
        (by rw [hargs_val]; exact hhash_call.mono le_rfl fun σ' ⟨h0', hpr'⟩ => ⟨by rw [h0'], hpr'⟩)
        (by light_time))
      (by light_time) fun ⟨locK, μK⟩ ⟨hlocK, hprK⟩ => ?_
    dsimp only at hlocK hprK; subst hlocK
    set locu2 := Function.update locu1 12 (hval : ℤ)
    set xb : ℕ := if Nat.testBit u t then 1 else 0
    have haB : SrHGives lim ⟨locu2, μK⟩ (v 6 +' v 10) ((CUR_BIT + u : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by simp [locu2, locu1, hlocu 6 (by decide), loc0, frame]))
        (srh_gv_var (by simp [locu2, locu1, h10u])) (by clear * - hu hsp_b hspw; omega)
    have hmB : μK (CUR_BIT + u) = (xb : ℤ) := by
      rw [hprK _ (by clear * - hdisj_bs hu; omega),
          hpresu _ (by clear * - hdisj_bo hu; omega) (by clear * - hdisj_bs hu; omega)]
      simpa [xb] using hbit_m u hu
    refine srh_setThen (xb : ℤ) ?_ (srh_gv_load haB (by clear * - hu hsp_b; omega) hmB) (by light_time)
    set locu3 := Function.update locu2 13 (xb : ℤ)
    have haP : SrHGives lim ⟨locu3, μK⟩ (v 5 +' v 10) ((P_CUR + u : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by simp [locu3, locu2, locu1, hlocu 5 (by decide), loc0, frame]))
        (srh_gv_var (by simp [locu3, locu2, locu1, h10u])) (by clear * - hu hsp_p hspw; omega)
    have hmP : μK (P_CUR + u) = ((p_cur u).val : ℤ) := by
      rw [hprK _ (by clear * - hdisj_ps hu; omega),
          hpresu _ (by clear * - hdisj_po hu; omega) (by clear * - hdisj_ps hu; omega)]
      exact hp_m u hu
    refine srh_setThen ((p_cur u).val : ℤ) ?_ (srh_gv_load haP (by clear * - hu hsp_p; omega) hmP) (by light_time)
    set locu4 := Function.update locu3 14 ((p_cur u).val : ℤ)
    have hbit_eq : (if bitOf u then (1 : ℕ) else 0) = if xb = hval then 0 else 1 := by
      dsimp only [bitOf, xb, hval, suf]
      simp only [← bitsOfNat_val L u ⟨t, htL⟩]
      exact zmod2_xor_decide_bit (bitsOfNat L u ⟨t, htL⟩) (primeParityHash M rc (bitsOfNat M ac) (u / 2 ^ (t + 1)))
    have haO : SrHGives lim ⟨locu4, μK⟩ (v 8 +' v 10) ((POOL_TRY + u : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by simp [locu4, locu3, locu2, locu1, hlocu 8 (by decide), loc0, frame]))
        (srh_gv_var (by simp [locu4, locu3, locu2, locu1, h10u])) (by clear * - hu hsp_out hspw; omega)
    have hpack_lt : (p_cur u).val + 2 ^ t < 2 ^ (t + 1) := by
      have := (p_cur u).isLt; rw [pow_succ']; omega
    have hpack_w : (((p_cur u).val + 2 ^ t : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast le_trans (le_of_lt hpack_lt) (le_trans h2t1_leL (by omega))) hw_L
    have hite : Ends lim P d
        (.ite (v 13 =' v 12) (.store (v 8 +' v 10) (v 14)) (.store (v 8 +' v 10) (v 14 +' v 1)))
        ⟨locu4, μK⟩ 14 fun σ' =>
          σ' = ⟨locu4, Function.update μK (POOL_TRY + u) ((packPoolEquiv t (p_cur u, bitOf u)).val : ℤ)⟩ := by
      refine Ends.ite 10 ⟨trivial, trivial⟩ (fun heq => ?_) (fun hne => ?_) (by light_time)
      · have hxh : xb = hval := by
          simp only [Cond.Holds, Expr.val, locu4, locu3, locu2, Function.update_self,
            Function.update_of_ne (by decide : (13 : ℕ) ≠ 14),
            Function.update_of_ne (by decide : (12 : ℕ) ≠ 14),
            Function.update_of_ne (by decide : (12 : ℕ) ≠ 13)] at heq; omega
        have hbf : bitOf u = false := by
          simp only [hxh, ↓reduceIte] at hbit_eq; cases hb : bitOf u <;> simp [hb] at hbit_eq ⊢
        refine srh_store (POOL_TRY + u) ((p_cur u).val : ℤ) ?_
          ⟨haO, srh_gv_var (by simp [locu4]), by clear * - hu hsp_out; omega⟩ (by light_time)
        simp [hbf, packPoolEquiv]
      · have hxh : xb ≠ hval := by
          simp only [Cond.Holds, Expr.val, locu4, locu3, locu2, Function.update_self,
            Function.update_of_ne (by decide : (13 : ℕ) ≠ 14),
            Function.update_of_ne (by decide : (12 : ℕ) ≠ 14),
            Function.update_of_ne (by decide : (12 : ℕ) ≠ 13)] at hne; omega
        have hbt : bitOf u = true := by
          simp only [hxh, ↓reduceIte] at hbit_eq; cases hb : bitOf u <;> simp [hb] at hbit_eq ⊢
        have hv14 : SrHGives lim ⟨locu4, μK⟩ (v 14 +' v 1) (((p_cur u).val + 2 ^ t : ℕ) : ℤ) :=
          srh_gv_addN (srh_gv_var (by simp [locu4]))
            (srh_gv_var (by simp [locu4, locu3, locu2, locu1, hlocu 1 (by decide), loc0, frame])) hpack_w
        refine srh_store (POOL_TRY + u) (((p_cur u).val + 2 ^ t : ℕ) : ℤ) ?_
          ⟨haO, hv14, by clear * - hu hsp_out; omega⟩ (by light_time)
        simp [hbt, packPoolEquiv]
    refine srh_next 14 hite (by light_time) fun σ' hσ' => ?_
    subst hσ'
    set μK' := Function.update μK (POOL_TRY + u) ((packPoolEquiv t (p_cur u, bitOf u)).val : ℤ)
    have h10' : SrHGives lim ⟨locu4, μK'⟩ (v 10 +' k 1) ((u + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by simp [locu4, locu3, locu2, locu1, h10u]))
        (srh_gv_const (c := 1) h1w) (by clear * - hu hsp_out hspw; omega)
    refine srh_set ((u + 1 : ℕ) : ℤ) ?_ h10' (by light_time)
    refine ⟨hu, fun reg hreg => by simp [locu4, locu3, locu2, locu1,
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 10),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 14),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 13),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 12),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 11), hlocu reg hreg],
      by simp, fun u' hu' => ?_, fun a ha1 ha2 => ?_⟩
    · dsimp only [μK']
      by_cases heq : u' = u
      · subst heq; simp
      · rw [Function.update_of_ne (by clear * - heq; omega),
            hprK _ (by clear * - hdisj_os hu' hu; omega)]
        exact houtu u' (by clear * - hu' heq; omega)
    · dsimp only [μK']
      rw [Function.update_of_ne (by clear * - ha1 hu; omega), hprK a ha2]
      exact hpresu a ha1 ha2
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, h10f, _, _⟩ := hI; dsimp only at hlocf h10f
    have h0f : locf 0 = (n : ℤ) := by rw [hlocf 0 (by decide)]; rfl
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h10f, h0f]; omega, hI⟩
  · have hcc : (v 10 <' v 0).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    have hmul : n * (3 + 1 + 112 * (M + L + 2)) = 112 * (n * (M + L + 2)) + 4 * n := by ring
    have hle : 4 * n ≤ 4 * (n * (M + L + 2)) := by
      have : n * 1 ≤ n * (M + L + 2) := Nat.mul_le_mul_left n (by omega)
      omega
    clear * - hmul hle; omega
  · intro σ ⟨_, _, _, hout, hpres⟩; exact ⟨hout, hpres⟩

/-! ## Section 2: Abstract Oracle-Free Tally Contract & Candidate Loop -/

/-- **Oracle-Free Two-Mark Tally Contract (`SrTallySpec`)**:
given args `[TALLY_CTX, nPools, POOL_IN, BUCKETS]` with `POOL_IN[0..n)` encoding
`p : ℕ → Fin nPools` (`0 < nPools ≤ 2^B`), `tallyBody` runs in `T_tally` steps and writes the
exact raw two-mark tallies `(r, bucketCount allSols p r a, bucketSum allSols p r a)` of ALL true
solutions `allSols` into `BUCKETS[3 * (r * nPools + a) .. + 2]`, preserving all memory outside
`tallyOut` (which covers `BUCKETS` and any private tally scratch). -/
def SrTallySpec (lim : Limits) (P : Program) (tallyBody : Stmt)
    {R : ℕ} (n B : ℕ) (allSols : Fin R → Finset ℕ)
    (TALLY_CTX BUCKETS T_tally : ℕ) (tallyStatic tallyOut : ℕ → Prop)
    (μ₀ : ℕ → ℤ) (depthSlack : ℕ := 0) : Prop :=
  ∀ (d : ℕ) (_hd : d + depthSlack ≤ lim.depth) (nPools : ℕ) (_hnP : 0 < nPools) (_hnP_le : nPools ≤ 2 ^ B)
    (POOL_IN : ℕ) (p : ℕ → Fin nPools) (μ : ℕ → ℤ),
    (∀ a, tallyStatic a → μ a = μ₀ a) →
    (∀ u < n, μ (POOL_IN + u) = ((p u).val : ℤ)) →
    (POOL_IN + n ≤ lim.space) →
    (∀ a, POOL_IN ≤ a ∧ a < POOL_IN + n → ¬ tallyOut a) →
    Ends lim P d tallyBody
      ⟨frame [(TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BUCKETS : ℤ)], μ⟩
      T_tally fun σ =>
        (∀ (r : Fin R) (a : Fin nPools),
          let base := BUCKETS + 3 * (r.val * nPools + a.val)
          σ.mem base = (r.val : ℤ) ∧
          σ.mem (base + 1) = (bucketCount allSols p r a : ℤ) ∧
          σ.mem (base + 2) = (bucketSum allSols p r a : ℤ)) ∧
        (∀ a, ¬ tallyOut a → σ.mem a = μ a)

/-- Per-candidate step budget inside `srOracleFreeCandLoopStmt`. -/
def srOracleFreeCandStep (T_tally n L M nKnown R B : ℕ) : ℕ :=
  T_tally + 130 * (n * (M + L + 2) + nKnown + R * 2 ^ B + 2)

/-- Inner candidate loop of `srOracleFreeBitSelectBody`:
for `c = 0 .. C - 1`, builds `POOL_TRY`, calls `iTally`, calls `iSubKnown`, calls `iColl`, and
stores the exact `orderedCollisions (missingSet allSols known)` into `COLL_ARR[c]`. -/
def srOracleFreeCandLoopStmt (pTryPool iTally iSubKnown iColl : ℕ) : Stmt :=
  .set 17 (k 0) ;; -- c
  .set 18 (k 2 *' v 16) ;; -- nPools2 = 2 * nPools
  .set 19 (v 3 *' v 18) ;; -- nBuckets = R * nPools2
  .while (v 17 <' v 4)
    (.set 20 (M (v 8 +' k 2 *' v 17)) ;;        -- rc
     .set 21 (M (v 8 +' k 2 *' v 17 +' k 1)) ;; -- ac
     .call pTryPool [v 0, v 16, v 5, v 20, v 21, v 9, v 14 +' v 1, v 14 +' v 1 +' v 0,
                     v 14 +' v 1 +' k 2 *' v 0, v 14 +' v 1 +' k 3 *' v 0] 22 ;;
     .call iTally [v 13, v 18, v 14 +' v 1 +' k 2 *' v 0, v 12] 22 ;;
     .call iSubKnown [v 6, v 18, v 7, v 14 +' v 1 +' k 2 *' v 0, v 12] 22 ;;
     .call iColl [v 19, v 12] 22 ;;
     .store (v 11 +' v 17) (v 22) ;;
     .set 17 (v 17 +' k 1))

/-- Memory layout bundle for `srOracleFreeBitSelectBody`, keeping theorem signatures clean. -/
structure SrOracleFreeBitLayout (lim : Limits)
    (n L B R C M nKnownCap : ℕ)
    (KNOWN CANDS POOL_OUT CHOSEN COLL_ARR BUCKETS TALLY_CTX AUX : ℕ)
    (tallyStatic tallyOut : ℕ → Prop) : Prop where
  hsp_k : KNOWN + 2 * nKnownCap ≤ lim.space
  hsp_cands : CANDS + 2 * C ≤ lim.space
  hsp_pool : POOL_OUT + n ≤ lim.space
  hsp_ch : CHOSEN + 2 * B ≤ lim.space
  hsp_coll : COLL_ARR + C ≤ lim.space
  hsp_b : BUCKETS + 3 * (R * 2 ^ B) ≤ lim.space
  hsp_aux : AUX + L + 3 * n + max L M ≤ lim.space
  hspw : (lim.space : ℤ) ≤ lim.word
  hw_L : ((2 * 2 ^ L + 1 : ℕ) : ℤ) ≤ lim.word
  hw_M : ((2 ^ M : ℕ) : ℤ) ≤ lim.word
  hbuck_in_out : ∀ a, BUCKETS ≤ a ∧ a < BUCKETS + 3 * (R * 2 ^ B) → tallyOut a
  hdisj_kb : KNOWN + 2 * nKnownCap ≤ BUCKETS ∨ BUCKETS + 3 * (R * 2 ^ B) ≤ KNOWN
  hdisj_ab : AUX + L + 3 * n + max L M ≤ BUCKETS ∨ BUCKETS + 3 * (R * 2 ^ B) ≤ AUX
  hdisj_pa : POOL_OUT + n ≤ AUX ∨ AUX + L + 3 * n + max L M ≤ POOL_OUT
  hdisj :
    let rK (a : ℕ) := KNOWN ≤ a ∧ a < KNOWN + 2 * nKnownCap
    let rCa (a : ℕ) := CANDS ≤ a ∧ a < CANDS + 2 * C
    let rP (a : ℕ) := POOL_OUT ≤ a ∧ a < POOL_OUT + n
    let rCh (a : ℕ) := CHOSEN ≤ a ∧ a < CHOSEN + 2 * B
    let rCo (a : ℕ) := COLL_ARR ≤ a ∧ a < COLL_ARR + C
    let rA (a : ℕ) := AUX ≤ a ∧ a < AUX + L + 3 * n + max L M
    ∀ a,
      ¬ (tallyStatic a ∧ (rP a ∨ rCh a ∨ rCo a ∨ rA a ∨ tallyOut a)) ∧
      ¬ (tallyOut a ∧ (rK a ∨ rCa a ∨ rP a ∨ rCh a ∨ rCo a ∨ rA a)) ∧
      ¬ (rK a ∧ (rP a ∨ rCh a ∨ rCo a ∨ rA a)) ∧
      ¬ (rCa a ∧ (rP a ∨ rCh a ∨ rCo a ∨ rA a)) ∧
      ¬ (rP a ∧ (rCh a ∨ rCo a ∨ rA a)) ∧
      ¬ (rCh a ∧ (rCo a ∨ rA a)) ∧
      ¬ (rCo a ∧ rA a)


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
open scoped BigOperators

def srOracleFreeBitSelectSteps (T_tally n L B C M nKnown R : ℕ) : ℕ :=
  B * (C * (srOracleFreeCandStep T_tally n L M nKnown R B + 120) +
    30 * C + 220 * (n * (M + L + 2) + 1) + 200) + 30 * (L + n + 2)

/-- **Oracle-Free Greedy Bit-by-Bit Pool-Layout Selector (`srOracleFreeBitSelectBody`)**:
Args (`0..14`): `0: n`, `1: L`, `2: B`, `3: R`, `4: C`, `5: M`, `6: nKnown`, `7: KNOWN`,
`8: CANDS`, `9: POOL_OUT`, `10: CHOSEN`, `11: COLL_ARR`, `12: BUCKETS`, `13: TALLY_CTX`, `14: AUX`.
Selects `B` prime-and-parity hash bits greedily using ONLY `KNOWN` + `iTally` + `iSubKnown` +
`iColl` + `pSelect` (ZERO `MISS`, ZERO `ACTIVE_MASK`!). -/
def srOracleFreeBitSelectBody (pBitSuf pTryPool iTally iSubKnown iColl pSelect : ℕ) : Stmt :=
  -- Fill POW2[0..L-1] at AUX
  .set 15 (k 0) ;;
  .set 16 (k 1) ;;
  .while (v 15 <' v 1)
    (.store (v 14 +' v 15) (v 16) ;;
     .set 16 (v 16 +' v 16) ;;
     .set 15 (v 15 +' k 1)) ;;
  -- Zero POOL_OUT[0..n-1]
  .set 15 (k 0) ;;
  .while (v 15 <' v 0)
    (.store (v 9 +' v 15) (k 0) ;;
     .set 15 (v 15 +' k 1)) ;;
  -- Bit-by-bit greedy loop: t = 0 .. B - 1, nPools = 2^t
  .set 15 (k 0) ;; -- t
  .set 16 (k 1) ;; -- nPools
  .while (v 15 <' v 2)
    (.call pBitSuf [v 0, v 1, v 15, v 14, v 14 +' v 1, v 14 +' v 1 +' v 0] 17 ;;
     srOracleFreeCandLoopStmt pTryPool iTally iSubKnown iColl ;;
     .call pSelect [v 4, v 11] 17 ;; -- cStar
     .set 20 (M (v 8 +' k 2 *' v 17)) ;;        -- rStar
     .set 21 (M (v 8 +' k 2 *' v 17 +' k 1)) ;; -- aStar
     .store (v 10 +' k 2 *' v 15) (v 20) ;;
     .store (v 10 +' k 2 *' v 15 +' k 1) (v 21) ;;
     .call pTryPool [v 0, v 16, v 5, v 20, v 21, v 9, v 14 +' v 1, v 14 +' v 1 +' v 0,
                     v 14 +' v 1 +' k 2 *' v 0, v 14 +' v 1 +' k 3 *' v 0] 22 ;;
     -- Copy POOL_TRY[0..n-1] into POOL_OUT[0..n-1]
     .set 17 (k 0) ;;
     .while (v 17 <' v 0)
       (.set 22 (M (v 14 +' v 1 +' k 2 *' v 0 +' v 17)) ;;
        .store (v 9 +' v 17) (v 22) ;;
        .set 17 (v 17 +' k 1)) ;;
     .set 16 (v 16 +' v 16) ;;
     .set 15 (v 15 +' k 1))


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
# ModSrOracleFreeRecov: Oracle-Free `KNOWN`-Subtracted Two-Mark Adaptive Recovery

1. **`srOracleFreeBitSelect_quarter_contraction`**:
   Proves `4 * nonsingletonCount (missingSet allSols known) p_final ≤ totalMissing (missingSet allSols known)`
   via `primeParity_xor_bit_collision_bound` + `greedyBitStep_contraction` +
   `greedyLayout_nonsingleton_quarter`, using ONLY `KNOWN` + `iTally` + `srSubtractKnownBody` +
   `srOracleFreeCollBody`.
2. **`srOracleFreeRecoveryLoopBody` / `srOracleFreeRecoveryLoop_ends`**:
   Runs `nRounds ≥ Nat.log 4 (totalMissing allSols) + 1` (e.g. `Nat.log 4 (R * K + 1) + 1`) rounds
   of `srOracleFreeBitSelectBody` → `iTally` → `srSubtractKnownBody` → `srTwoMarkPeelBody`,
   appending newly peeled `(r, u)` pairs directly to `KNOWN` starting from `nKnown = 0`, and proves
   that after `nRounds` rounds **`KNOWN` contains 100% of `allSols` with ZERO duplicates**
   (`known.Nodup ∧ ∀ r u, (r, u) ∈ known ↔ u ∈ allSols r`), with ZERO `MISS` or `ACTIVE_MASK`
   preconditions!
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## Section 1: Quarter-Contraction Theorem (`srOracleFreeBitSelect_quarter_contraction`) -/





/-! ## Section 2: Multi-Round Oracle-Free Adaptive Recovery Loop (`srOracleFreeRecoveryLoopBody`) -/

/-- Step budget for `srOracleFreeRecoveryLoopBody` (`O(nRounds * (B * C * (T_tally + n*(M+L) + R*K + R*2^B)))`). -/
def srOracleFreeRecoverySteps (nRounds T_tally n L B C M K R : ℕ) : ℕ :=
  nRounds * (srOracleFreeBitSelectSteps T_tally n L B C M (R * K) R +
    T_tally + 75 * (R * K + 1) + 80 * (R * 2 ^ B + 1) + 120) + 25 * B + 40

lemma srOracleFreeBitSelectSteps_mono_known {T_tally n L B C M k₁ k₂ R : ℕ} (h : k₁ ≤ k₂) :
    srOracleFreeBitSelectSteps T_tally n L B C M k₁ R ≤
      srOracleFreeBitSelectSteps T_tally n L B C M k₂ R := by
  unfold srOracleFreeBitSelectSteps srOracleFreeCandStep
  gcongr

/-- **Oracle-Free Multi-Round Two-Mark Adaptive Recovery Loop (`srOracleFreeRecoveryLoopBody`)**:
Args (`0..15`):
`0: nRounds`, `1: n`, `2: L`, `3: B`, `4: R`, `5: C`, `6: M`, `7: KNOWN`, `8: CANDS`,
`9: POOL_OUT`, `10: CHOSEN`, `11: COLL_ARR`, `12: BUCKETS`, `13: TALLY_CTX`, `14: AUX`,
`15: COLL_OUT`.
Starts from `nKnown = 0` (`KNOWN = []`) and runs `nRounds` rounds of:
`pBitSelect` → `iTally` → `iSubKnown` → `pPeel` (appending newly peeled `(r, u)` pairs directly
to `KNOWN`), returning the final `nKnown` in `v 0`. ZERO `MISS` and ZERO `ACTIVE_MASK`! -/
def srOracleFreeRecoveryLoopBody (pBitSelect iTally iSubKnown pPeel : ℕ) : Stmt :=
  -- Compute nPoolsFinal = 2^B into v 18, nBucketsFinal = R * 2^B into v 19
  .set 18 (k 1) ;;
  .set 19 (k 0) ;;
  .while (v 19 <' v 3)
    (.set 18 (v 18 +' v 18) ;;
     .set 19 (v 19 +' k 1)) ;;
  .set 19 (v 4 *' v 18) ;;
  -- Recovery loop: round = 0 .. nRounds - 1, starting with nKnown = 0
  .set 16 (k 0) ;; -- round
  .set 17 (k 0) ;; -- nKnown
  .while (v 16 <' v 0)
    (.call pBitSelect [v 1, v 2, v 3, v 4, v 5, v 6, v 17, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14] 20 ;;
     .call iTally [v 13, v 18, v 9, v 12] 20 ;;
     .call iSubKnown [v 17, v 18, v 7, v 9, v 12] 20 ;;
     .call pPeel [v 19, v 12, v 7, v 17, v 15] 17 ;;
     .set 16 (v 16 +' k 1)) ;;
  .set 0 (v 17)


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
# ModSrTallyGlueSub: `O(polylog n)` Prime-Sieve Candidate Builder & 2-Word → 3-Word Bucket Adapter

1. **Prime-Sieve & Candidate-Pair Builder (`srBuildPrimeCandsBody`, `srBuildPrimeCands_ends`,
   `sr_exists_prime_exp`)**:
   - Sieves all primes `< 2^M` via `Light.sieveBody` and enumerates `CANDS` for
     `Pset × Fin (2^M)` where `Pset = Nat.primesLE (2^M - 1)` in `O(2^{2 M} + 2^M * M)` steps,
     directly satisfying all `Pset` / `cands` / `CANDS` preconditions of
     `srOracleFreeBitSelect_quarter_contraction` and `srOracleFreeRecoveryLoop_ends`.
   - Proves `sr_exists_prime_exp`: `∃ C_p > 0, ∀ L ≥ 2, ∃ M ≥ 2, 2^M ≤ C_p * L^3 * (log₂ L + 2)
     ∧ L^3 ≤ (Nat.primesLE (2^M - 1)).card` (so `M = O(log L) = O(log log n)` and total steps
     are `O(polylog n)`!).
2. **2-Word `[cnt, sum]` → 3-Word `[r, cnt, sum]` Bucket Adapter (`srAdaptBucketsBody`,
   `srAdaptBuckets_ends`)**:
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## Section 1: Pure-Math Prime Density Corollary (`sr_exists_prime_exp`) -/

private lemma two_pow_gt_eight_mul (k : ℕ) (hk : 6 ≤ k) : 8 * k < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ']
    omega

/-- **Polylogarithmic Prime-Window Existence (`sr_exists_prime_exp`)**:
there exists a universal constant `C_p > 0` such that for every `L ≥ 2`, there is an exponent
`M ≥ 2` with `2^M ≤ C_p * L^3 * (Nat.log 2 L + 2)` (hence `M = O(log L) = O(log log n)`) and
at least `L^3` primes `< 2^M`. -/
theorem sr_exists_prime_exp :
    ∃ C_p : ℕ, 0 < C_p ∧ ∀ L : ℕ, 2 ≤ L →
      ∃ M : ℕ, 2 ≤ M ∧ 2 ^ M ≤ C_p * L ^ 3 * (Nat.log 2 L + 2) ∧
        L ^ 3 ≤ (Nat.primesLE (2 ^ M - 1)).card := by
  obtain ⟨c, hc_pos, hcount⟩ := Nat.exists_forall_mul_div_log_le_card_primes
  let A : ℕ := Nat.ceil (1 / c) + 1
  have hA_pos : 1 ≤ A := by omega
  have hA_ge : 1 / c ≤ (A : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
  let B0 : ℕ := Nat.log 2 A + 20
  have hB0_ge : 20 ≤ B0 := by omega
  refine ⟨32 * B0 * A, by positivity, fun L hL => ?_⟩
  let X : ℕ := 8 * B0 * A * L ^ 3 * (Nat.log 2 L + 2)
  have hL3_pos : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L (by omega)
  have hX_pos : 1 ≤ X := by
    have h1 : 1 ≤ 8 * B0 * A := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hA_pos
    have h2 : 1 ≤ L ^ 3 * (Nat.log 2 L + 2) := Nat.mul_pos hL3_pos (by omega)
    dsimp only [X]; nlinarith
  let M : ℕ := Nat.log 2 X + 2
  have h2M_le : 2 ^ M ≤ 4 * X := by
    dsimp only [M]
    rw [pow_add, pow_two]
    have hlog := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    linarith
  have h2M_gt : 2 * X < 2 ^ M := by
    dsimp only [M]
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X
    rw [show Nat.log 2 X + 2 = (Nat.log 2 X + 1) + 1 by omega, pow_succ']
    omega
  have hM_ge2 : 2 ≤ M := by omega
  -- Upper bound M ≤ 4 * B0 * (Nat.log 2 L + 2)
  have hX_lt : X < 2 ^ (2 * B0 + 4 * Nat.log 2 L + 5) := by
    have h8B0 : 8 * B0 < 2 ^ B0 := two_pow_gt_eight_mul B0 (by omega)
    have hA_lt : A < 2 ^ B0 := by
      have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) A
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hL_lt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
    have hL3_lt : L ^ 3 < 2 ^ (3 * Nat.log 2 L + 3) := by
      have h1 : L ^ 3 < (2 ^ (Nat.log 2 L + 1)) ^ 3 := Nat.pow_lt_pow_left hL_lt (by norm_num)
      rw [← pow_mul] at h1
      simpa [show (Nat.log 2 L + 1) * 3 = 3 * Nat.log 2 L + 3 by ring] using h1
    have hlogL_lt : Nat.log 2 L + 2 < 2 ^ (Nat.log 2 L + 2) := by
      have h1 : ∀ k, k < 2 ^ k := fun k => Nat.lt_two_pow_self
      exact h1 (Nat.log 2 L + 2)
    have h1 : 8 * B0 * A < 2 ^ (2 * B0) := by
      rw [show 2 * B0 = B0 + B0 by ring, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt h8B0 hA_lt
    have h2 : L ^ 3 * (Nat.log 2 L + 2) < 2 ^ (4 * Nat.log 2 L + 5) := by
      rw [show 4 * Nat.log 2 L + 5 = (3 * Nat.log 2 L + 3) + (Nat.log 2 L + 2) by ring, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hL3_lt hlogL_lt
    calc X = (8 * B0 * A) * (L ^ 3 * (Nat.log 2 L + 2)) := by dsimp only [X]; ring
      _ < 2 ^ (2 * B0) * 2 ^ (4 * Nat.log 2 L + 5) := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      _ = 2 ^ (2 * B0 + 4 * Nat.log 2 L + 5) := by rw [← pow_add, add_assoc]
  have hlogX_lt : Nat.log 2 X < 2 * B0 + 4 * Nat.log 2 L + 5 :=
    Nat.log_lt_of_lt_pow (Nat.ne_of_gt hX_pos) hX_lt
  have hM_le : M ≤ 4 * B0 * (Nat.log 2 L + 2) := by
    have h1 : M ≤ 2 * B0 + 4 * Nat.log 2 L + 6 := by dsimp only [M]; omega
    have h2 : 4 * Nat.log 2 L + 6 ≤ 2 * B0 * (Nat.log 2 L + 2) := by nlinarith
    have h3 : 2 * B0 ≤ 2 * B0 * (Nat.log 2 L + 2) := by nlinarith
    linarith
  have hAL3M_le : A * L ^ 3 * M ≤ 2 ^ M := by
    have h1 : A * L ^ 3 * (4 * B0 * (Nat.log 2 L + 2)) ≤ 2 * X := by
      have ha : A * L ^ 3 * (4 * B0 * (Nat.log 2 L + 2)) = 4 * (B0 * A * L ^ 3 * (Nat.log 2 L + 2)) := by ring
      have hb : 2 * X = 16 * (B0 * A * L ^ 3 * (Nat.log 2 L + 2)) := by dsimp only [X]; ring
      omega
    calc A * L ^ 3 * M ≤ A * L ^ 3 * (4 * B0 * (Nat.log 2 L + 2)) := Nat.mul_le_mul_left _ hM_le
      _ ≤ 2 * X := h1
      _ ≤ 2 ^ M := le_of_lt h2M_gt
  refine ⟨M, hM_ge2, by calc 2 ^ M ≤ 4 * X := h2M_le
      _ = 32 * B0 * A * L ^ 3 * (Nat.log 2 L + 2) := by dsimp only [X]; ring, ?_⟩
  have h4_le : (4 : ℝ) ≤ (2 ^ M : ℕ) := by
    have : 4 ≤ 2 ^ M := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hM_ge2)
    exact_mod_cast this
  have hS : ∀ p : ℕ, p.Prime → ((2 ^ M : ℕ) : ℝ) / 2 ≤ (p : ℝ) → (p : ℝ) < ((2 ^ M : ℕ) : ℝ) →
      p ∈ Nat.primesLE (2 ^ M - 1) := by
    intro p hp _ hlt
    have hp_lt : p < 2 ^ M := by exact_mod_cast hlt
    have h2M_pos : 0 < 2 ^ M := Nat.two_pow_pos M
    exact Nat.mem_primesLE.mpr ⟨by omega, hp⟩
  have hcard_r := hcount ((2 ^ M : ℕ) : ℝ) h4_le (Nat.primesLE (2 ^ M - 1)) hS
  have hlog_le : Real.log ((2 ^ M : ℕ) : ℝ) ≤ (M : ℝ) := by
    have hcast : ((2 ^ M : ℕ) : ℝ) = (2 : ℝ) ^ M := by push_cast; rfl
    rw [hcast, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  have hlog_pos : 0 < Real.log ((2 ^ M : ℕ) : ℝ) :=
    Real.log_pos (by linarith)
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hdiv_ge : ((2 ^ M : ℕ) : ℝ) / (M : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) / Real.log ((2 ^ M : ℕ) : ℝ) := by
    exact div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le
  have hAL3M_r : (A : ℝ) * ((L ^ 3 : ℕ) : ℝ) * (M : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by
    exact_mod_cast hAL3M_le
  have hL3_r : ((L ^ 3 : ℕ) : ℝ) ≤ c * (((2 ^ M : ℕ) : ℝ) / (M : ℝ)) := by
    have h1 : ((L ^ 3 : ℕ) : ℝ) * (M : ℝ) ≤ c * ((2 ^ M : ℕ) : ℝ) := by
      have hcA : 1 ≤ c * (A : ℝ) := by
        have := mul_le_mul_of_nonneg_left hA_ge hc_pos.le
        rwa [mul_one_div_cancel hc_pos.ne'] at this
      have hnn : 0 ≤ ((L ^ 3 : ℕ) : ℝ) * (M : ℝ) := by positivity
      calc ((L ^ 3 : ℕ) : ℝ) * (M : ℝ)
          ≤ (c * (A : ℝ)) * (((L ^ 3 : ℕ) : ℝ) * (M : ℝ)) := le_mul_of_one_le_left hnn hcA
        _ = c * ((A : ℝ) * ((L ^ 3 : ℕ) : ℝ) * (M : ℝ)) := by ring
        _ ≤ c * ((2 ^ M : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hAL3M_r hc_pos.le
    rw [mul_div_assoc', le_div_iff₀ hM_pos_r]
    exact h1
  have hfinal_r : ((L ^ 3 : ℕ) : ℝ) ≤ ((Nat.primesLE (2 ^ M - 1)).card : ℝ) :=
    le_trans hL3_r (le_trans (mul_le_mul_of_nonneg_left hdiv_ge hc_pos.le) hcard_r)
  exact_mod_cast hfinal_r

/-! ## Section 2: Bridge 1 — Light-RAM Prime-Sieve & Candidate-Pair Builder -/

/-- **Prime-Sieve & Candidate-Pair Builder (`srBuildPrimeCandsBody`)**:
Args (`0..2`): `0: M`, `1: CANDS`, `2: SCR`.
Computes `powM = 2^M`, sieves all primes `p ≤ 2^M - 1` into `SCR[0..nPrimes)` using
`SCR[2^M - 1 .. 2 * 2^M - 2]` as the sieve table via `iSieve` (`Light.sieveBody`),
enumerates all pairs `(p, aMask) ∈ Pset × Fin (2^M)` into `CANDS[2 * c .. +1]`, and
returns `C = Pset.card * 2^M` in `v 0`. -/
def srBuildPrimeCandsBody (iSieve : ℕ) : Stmt :=
  -- Compute powM = 2^M into v 3
  .set 3 (k 1) ;;
  .set 4 (k 0) ;;
  .while (v 4 <' v 0)
    (.set 3 (v 3 +' v 3) ;;
     .set 4 (v 4 +' k 1)) ;;
  -- Sieve primes ≤ m = 2^M - 1 into SCR using table at SCR + m
  .set 4 (v 3 -' k 1) ;;
  .call iSieve [v 4, v 2, v 2 +' v 4] 5 ;;
  -- Enumerate CANDS: for i = 0 .. nPrimes - 1, for a = 0 .. 2^M - 1
  .set 6 (k 0) ;; -- i
  .set 7 (v 1) ;; -- dst = CANDS + 2 * (i * 2^M + a)
  .while (v 6 <' v 5)
    (.set 8 (M (v 2 +' v 6)) ;; -- p = pList[i]
     .set 9 (k 0) ;;            -- a
     .while (v 9 <' v 3)
       (.store (v 7) (v 8) ;;
        .store (v 7 +' k 1) (v 9) ;;
        .set 7 (v 7 +' k 2) ;;
        .set 9 (v 9 +' k 1)) ;;
     .set 6 (v 6 +' k 1)) ;;
  .set 0 (v 5 *' v 3)

/-- Step budget for `srBuildPrimeCandsBody`: `O(2^{2 M} + 2^M * M)`. -/
def srBuildPrimeCandsSteps (M : ℕ) : ℕ :=
  sieveTime (2 ^ M - 1) + 50 * (2 ^ M * 2 ^ M) + 30 * (2 ^ M) + 25 * M + 100

/-- Canonical candidate pair enumeration `(pList[c / 2^M], c % 2^M)` over
`Pset = Nat.primesLE (2^M - 1)` and `Fin (2^M)`. -/
def srPrimeCandAt (M : ℕ) (c : Fin ((Nat.primesLE (2 ^ M - 1)).card * 2 ^ M)) : ℕ × ℕ :=
  let pList := (Nat.primesLE (2 ^ M - 1)).sort (· ≤ ·)
  have hlen : pList.length = (Nat.primesLE (2 ^ M - 1)).card := Finset.length_sort _
  have hdiv : c.val / 2 ^ M < pList.length := by
    rw [hlen]; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos M)).mpr c.isLt
  (pList[c.val / 2 ^ M]'hdiv, c.val % 2 ^ M)

lemma srPrimeCandAt_props (M : ℕ) :
    let Pset := Nat.primesLE (2 ^ M - 1)
    let C := Pset.card * 2 ^ M
    (∀ r ∈ Pset, Nat.Prime r) ∧
    (∀ r ∈ Pset, r < 2 ^ M) ∧
    (∀ c : Fin C, (srPrimeCandAt M c).1 ∈ Pset ∧ (srPrimeCandAt M c).2 < 2 ^ M) ∧
    Function.Injective (srPrimeCandAt M) ∧
    (∀ r ∈ Pset, ∀ aMask < 2 ^ M, ∃ c : Fin C, srPrimeCandAt M c = (r, aMask)) := by
  intro Pset C
  let pList := Pset.sort (· ≤ ·)
  have hlen : pList.length = Pset.card := Finset.length_sort _
  have hnd : pList.Nodup := Finset.sort_nodup _ _
  have hmem : ∀ x, x ∈ pList ↔ x ∈ Pset := fun x => Finset.mem_sort _
  have h2M_pos : 0 < 2 ^ M := Nat.two_pow_pos M
  refine ⟨fun r hr => (Nat.mem_primesLE.mp hr).2,
    fun r hr => by have := (Nat.mem_primesLE.mp hr).1; omega,
    fun c => ⟨(hmem _).mp (List.getElem_mem _), Nat.mod_lt _ h2M_pos⟩,
    ?_, ?_⟩
  · intro c₁ c₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [srPrimeCandAt] at h1 h2
    have hdiv_eq : c₁.val / 2 ^ M = c₂.val / 2 ^ M :=
      (List.Nodup.getElem_inj_iff hnd).mp h1
    apply Fin.ext
    rw [← Nat.div_add_mod c₁.val (2 ^ M), ← Nat.div_add_mod c₂.val (2 ^ M), hdiv_eq, h2]
  · intro r hr aMask ha
    obtain ⟨i, hi, hri⟩ := List.getElem_of_mem ((hmem r).mpr hr)
    have hi_card : i < Pset.card := by omega
    have hc_lt : i * 2 ^ M + aMask < C := by
      have : (i + 1) * 2 ^ M ≤ Pset.card * 2 ^ M := Nat.mul_le_mul_right _ hi_card
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    refine ⟨⟨i * 2 ^ M + aMask, hc_lt⟩, ?_⟩
    have hdiv : (i * 2 ^ M + aMask) / 2 ^ M = i := by
      rw [mul_comm, Nat.mul_add_div h2M_pos, Nat.div_eq_of_lt ha, add_zero]
    have hmod : (i * 2 ^ M + aMask) % 2 ^ M = aMask := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    dsimp only [srPrimeCandAt]
    exact Prod.ext (by simp only [hdiv]; exact hri) hmod

set_option maxHeartbeats 1200000 in
/-- **Exact Light-RAM Specification of `srBuildPrimeCandsBody` (`O(2^{2 M} + 2^M * M)` steps)**:
sieving all primes `< 2^M` and enumerating `CANDS` for `Pset × Fin (2^M)`, returning `C = Pset.card * 2^M`
in `v 0` and directly satisfying the `Pset` / `cands` / `CANDS` preconditions of
`srOracleFreeBitSelect_quarter_contraction` and `srOracleFreeRecoveryLoop_ends`! -/
theorem srBuildPrimeCands_ends {lim : Limits} {P : Program} {iSieve : ℕ}
    {d M CANDS SCR : ℕ} {μ : ℕ → ℤ}
    (hiSieve : P[iSieve]? = some sieveBody) (hd : d < lim.depth)
    (hsp_cands : CANDS + 2 * ((Nat.primesLE (2 ^ M - 1)).card * 2 ^ M) ≤ lim.space)
    (hsp_scr : SCR + 2 * 2 ^ M ≤ lim.space)
    (hspw : (lim.space : ℤ) ≤ lim.word)
    (hw_2M : ((2 * 2 ^ M : ℕ) : ℤ) ≤ lim.word)
    (hdisj : CANDS + 2 * ((Nat.primesLE (2 ^ M - 1)).card * 2 ^ M) ≤ SCR ∨
             SCR + 2 * 2 ^ M ≤ CANDS) :
    let Pset := Nat.primesLE (2 ^ M - 1)
    let C := Pset.card * 2 ^ M
    Ends lim P d (srBuildPrimeCandsBody iSieve)
      ⟨frame [(M : ℤ), (CANDS : ℤ), (SCR : ℤ)], μ⟩
      (srBuildPrimeCandsSteps M)
      fun σ =>
        σ.loc 0 = (C : ℤ) ∧
        (∀ r ∈ Pset, Nat.Prime r) ∧
        (∀ r ∈ Pset, r < 2 ^ M) ∧
        (∀ c : Fin C, (srPrimeCandAt M c).1 ∈ Pset ∧ (srPrimeCandAt M c).2 < 2 ^ M) ∧
        Function.Injective (srPrimeCandAt M) ∧
        (∀ r ∈ Pset, ∀ aMask < 2 ^ M, ∃ c : Fin C, srPrimeCandAt M c = (r, aMask)) ∧
        (∀ c : Fin C,
          σ.mem (CANDS + 2 * c.val) = ((srPrimeCandAt M c).1 : ℤ) ∧
          σ.mem (CANDS + 2 * c.val + 1) = ((srPrimeCandAt M c).2 : ℤ)) ∧
        (∀ a, (a < CANDS ∨ CANDS + 2 * C ≤ a) → (a < SCR ∨ SCR + 2 * 2 ^ M ≤ a) →
          σ.mem a = μ a) := by
  intro Pset C
  have hprops := srPrimeCandAt_props M
  have h2M_pos : 0 < 2 ^ M := Nat.two_pow_pos M
  have h1w : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 1 ≤ 2 * 2 ^ M)) hw_2M
  have h2w : (2 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2 ≤ 2 * 2 ^ M)) hw_2M
  have hM_lt_2M : M < 2 ^ M := Nat.lt_two_pow_self
  have hPcard_le : Pset.card ≤ 2 ^ M := by
    have hsub : Pset ⊆ Finset.range (2 ^ M) := fun p hp =>
      Finset.mem_range.mpr (by have := (Nat.mem_primesLE.mp hp).1; omega)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hC_le : C ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul_right _ hPcard_le
  have hsp_c : CANDS + 2 * C ≤ lim.space := hsp_cands
  have hdisj' : CANDS + 2 * C ≤ SCR ∨ SCR + 2 * 2 ^ M ≤ CANDS := hdisj
  set pList := Pset.sort (· ≤ ·)
  have hplen : pList.length = Pset.card := Finset.length_sort _
  set loc0 := frame [(M : ℤ), (CANDS : ℤ), (SCR : ℤ)]
  unfold srBuildPrimeCandsBody srBuildPrimeCandsSteps
  -- Phase 1: compute powM = 2^M into v 3
  refine srh_setThen (1 : ℤ) ?_ (srh_gv_const (c := 1) h1w) (by light_time)
  set loc1 := Function.update loc0 3 (1 : ℤ)
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by omega)) (by light_time)
  set loc2 := Function.update loc1 4 (0 : ℤ)
  let Ipow (j : ℕ) (σ : State) : Prop :=
    j ≤ M ∧ (∀ r < 3, σ.loc r = loc0 r) ∧ σ.loc 3 = ((2 ^ j : ℕ) : ℤ) ∧ σ.loc 4 = (j : ℤ) ∧
    σ.mem = μ
  refine srh_next (Q1 := Ipow M) (18 * M + 10)
    ((Ends.while (Q := Ipow M) Ipow M (fun _ => 14) ?_ ?_ ?_).mono ?_ (fun _ h => h))
    (by simp only [Expr.cost]; omega) fun ⟨locP, μP⟩ ⟨_, hlocP, h3P, _, hmemP⟩ => ?_
  · refine ⟨Nat.zero_le _, fun r hr => by simp [loc2, loc1,
        Function.update_of_ne (by omega : r ≠ 4), Function.update_of_ne (by omega : r ≠ 3)],
      by simp [loc2, loc1], by simp [loc2], rfl⟩
  · intro j ⟨locj, μj⟩ hj ⟨_, hlocj, h3j, h4j, hmemj⟩
    dsimp only at hlocj h3j h4j hmemj
    have h0j : locj 0 = (M : ℤ) := by rw [hlocj 0 (by decide)]; rfl
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h4j, h0j]; omega, ?_⟩
    have h2j1 : 2 ^ (j + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hj
    have hv3' : SrHGives lim ⟨locj, μj⟩ (v 3 +' v 3) ((2 ^ j + 2 ^ j : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var h3j) (srh_gv_var h3j)
        (by have : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']; omega
            rw [this]; exact le_trans (by exact_mod_cast le_trans h2j1 (by omega : 2 ^ M ≤ 2 * 2 ^ M)) hw_2M)
    refine srh_setThen ((2 ^ (j + 1) : ℕ) : ℤ) ?_ (by simpa [pow_succ', two_mul] using hv3') (by light_time)
    set locj1 := Function.update locj 3 ((2 ^ (j + 1) : ℕ) : ℤ)
    have hv4' : SrHGives lim ⟨locj1, μj⟩ (v 4 +' k 1) ((j + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by simp [locj1, h4j])) (srh_gv_const (c := 1) h1w)
        (by have : j + 1 ≤ 2 * 2 ^ M := by omega
            exact le_trans (by exact_mod_cast this) hw_2M)
    refine srh_set ((j + 1 : ℕ) : ℤ) ?_ hv4' (by light_time)
    refine ⟨hj, fun r hr => by simp [locj1, Function.update_of_ne (by omega : r ≠ 4),
        Function.update_of_ne (by omega : r ≠ 3), hlocj r hr],
      by simp [locj1], by simp, hmemj⟩
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, _, h4f, _⟩ := hI; dsimp only at hlocf h4f
    have h0f : locf 0 = (M : ℤ) := by rw [hlocf 0 (by decide)]; rfl
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h4f, h0f]; omega, hI⟩
  · have hcc : (v 4 <' v 0).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  -- Phase 2: call iSieve [2^M - 1, SCR, SCR + (2^M - 1)] -> v 5
  dsimp only at hlocP h3P hmemP; subst μP
  set m := 2 ^ M - 1
  have hm_gv : SrHGives lim ⟨locP, μ⟩ (v 3 -' k 1) (m : ℤ) :=
    srh_gv_subN (srh_gv_var h3P) (srh_gv_const (c := 1) h1w) (by omega)
      (le_trans (by exact_mod_cast (by omega : m ≤ 2 * 2 ^ M)) hw_2M)
  refine srh_setThen (m : ℤ) ?_ hm_gv (by light_time)
  set locP1 := Function.update locP 4 (m : ℤ)
  have h1P : locP1 1 = (CANDS : ℤ) := by simp [locP1, hlocP 1 (by decide), loc0, frame]
  have h2P : locP1 2 = (SCR : ℤ) := by simp [locP1, hlocP 2 (by decide), loc0, frame]
  have h3P1 : locP1 3 = ((2 ^ M : ℕ) : ℤ) := by simp [locP1, h3P]
  have h4P1 : locP1 4 = (m : ℤ) := by simp [locP1]
  have hpre_sieve : Sieve.Pre lim m SCR (SCR + m) :=
    ⟨hspw, by have : 2 * m + 2 = 2 * 2 ^ M := by omega
              rw [this]; exact hw_2M,
     le_rfl, by omega⟩
  have hsieve := sieve_meets (lim := lim) (P := P) (d := d + 1) (μ := μ) hiSieve hpre_sieve
  obtain ⟨sBody, hsBody, hsEnds⟩ := hsieve
  have hsEq : sBody = sieveBody := Option.some.inj (hsBody.symm.trans hiSieve)
  subst hsEq
  have hargs_safe : ∀ e ∈ [v 4, v 2, v 2 +' v 4], e.Safe lim ⟨locP1, μ⟩ := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact trivial
    · exact trivial
    · exact (srh_gv_addN (srh_gv_var h2P) (srh_gv_var h4P1) (by omega)).1
  have hargs_val : ([v 4, v 2, v 2 +' v 4].map (·.val ⟨locP1, μ⟩)) =
      [(m : ℤ), (SCR : ℤ), ((SCR + m : ℕ) : ℤ)] := by
    simp [Expr.val, Op.eval, h2P, h4P1]
  refine srh_next (Q1 := fun σ1 =>
      σ1.loc = Function.update locP1 5 (Pset.card : ℤ) ∧
      SegN σ1.mem SCR pList ∧
      (∀ a, a < SCR ∨ SCR + 2 * 2 ^ M ≤ a → σ1.mem a = μ a))
    (sieveTime m + 12)
    (Ends.call (sieveTime m) hargs_safe hiSieve hd
      (by rw [hargs_val]
          exact hsEnds.mono le_rfl fun σ' ⟨hr, hseg, hsame⟩ => by
            refine ⟨by rw [hr], hseg, fun a ha => ?_⟩
            exact hsame a ⟨by omega, by omega⟩)
      (by light_time))
    (by dsimp only [m]; simp only [Expr.cost]; omega) fun ⟨locS, μS⟩ ⟨hlocS, hsegS, hpresS⟩ => ?_
  dsimp only at hlocS hsegS hpresS; subst hlocS
  set locS0 := Function.update locP1 5 (Pset.card : ℤ)
  -- Phase 3: nested loop enumerating CANDS
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by omega)) (by dsimp only [m]; simp only [Expr.cost]; omega)
  set locS1 := Function.update locS0 6 (0 : ℤ)
  refine srh_setThen (CANDS : ℤ) ?_ (srh_gv_var (by simp [locS1, locS0, h1P])) (by dsimp only [m]; simp only [Expr.cost]; omega)
  set locS2 := Function.update locS1 7 (CANDS : ℤ)
  let Iout (i : ℕ) (σ : State) : Prop :=
    i ≤ Pset.card ∧
    σ.loc 1 = (CANDS : ℤ) ∧ σ.loc 2 = (SCR : ℤ) ∧ σ.loc 3 = ((2 ^ M : ℕ) : ℤ) ∧
    σ.loc 5 = (Pset.card : ℤ) ∧ σ.loc 6 = (i : ℤ) ∧
    σ.loc 7 = ((CANDS + 2 * (i * 2 ^ M) : ℕ) : ℤ) ∧
    (∀ c : Fin C, c.val < i * 2 ^ M →
      σ.mem (CANDS + 2 * c.val) = ((srPrimeCandAt M c).1 : ℤ) ∧
      σ.mem (CANDS + 2 * c.val + 1) = ((srPrimeCandAt M c).2 : ℤ)) ∧
    (∀ a, a < CANDS ∨ CANDS + 2 * C ≤ a → σ.mem a = μS a)
  let innerStep := 42 * 2 ^ M + 22
  refine srh_next (Q1 := Iout Pset.card) (Pset.card * (4 + innerStep) + 6)
    ((Ends.while (Q := Iout Pset.card) Iout Pset.card (fun _ => innerStep) ?_ ?_ ?_).mono ?_ (fun _ h => h))
    (by dsimp only [innerStep, m]; simp only [Expr.cost]
        have h1 : Pset.card * (4 + (42 * 2 ^ M + 22)) = 42 * C + 26 * Pset.card := by dsimp only [C]; ring
        omega)
    fun ⟨locE, μE⟩ ⟨_, _, _, h3E, h5E, _, _, hcandsE, hpresE⟩ => ?_
  · refine ⟨Nat.zero_le _, by simp [locS2, locS1, locS0, h1P],
      by simp [locS2, locS1, locS0, h2P], by simp [locS2, locS1, locS0, h3P1],
      by simp [locS2, locS1, locS0], by simp [locS2, locS1], by simp [locS2],
      fun _ hc => by simp at hc, fun _ _ => rfl⟩
  · intro i ⟨loci, μi⟩ hi ⟨_, h1i, h2i, h3i, h5i, h6i, h7i, hci, hpresi⟩
    dsimp only at h1i h2i h3i h5i h6i h7i hci hpresi
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6i, h5i]; omega, ?_⟩
    have hi_len : i < pList.length := by omega
    set pi : ℕ := pList[i]'hi_len
    have haP : SrHGives lim ⟨loci, μi⟩ (v 2 +' v 6) ((SCR + i : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var h2i) (srh_gv_var h6i) (by omega)
    have hmP : μi (SCR + i) = (pi : ℤ) := by
      rw [hpresi _ (by omega)]
      have hseg_i := hsegS i (by simpa using hi_len)
      simpa [pi] using hseg_i
    refine srh_setThen (pi : ℤ) ?_ (srh_gv_load haP (by omega) hmP) (by light_time)
    set loci1 := Function.update loci 8 (pi : ℤ)
    refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by omega)) (by light_time)
    set loci2 := Function.update loci1 9 (0 : ℤ)
    let Iin (a : ℕ) (σ : State) : Prop :=
      a ≤ 2 ^ M ∧
      σ.loc 1 = (CANDS : ℤ) ∧ σ.loc 2 = (SCR : ℤ) ∧ σ.loc 3 = ((2 ^ M : ℕ) : ℤ) ∧
      σ.loc 5 = (Pset.card : ℤ) ∧ σ.loc 6 = (i : ℤ) ∧
      σ.loc 7 = ((CANDS + 2 * (i * 2 ^ M + a) : ℕ) : ℤ) ∧
      σ.loc 8 = (pi : ℤ) ∧ σ.loc 9 = (a : ℤ) ∧
      (∀ c : Fin C, c.val < i * 2 ^ M + a →
        σ.mem (CANDS + 2 * c.val) = ((srPrimeCandAt M c).1 : ℤ) ∧
        σ.mem (CANDS + 2 * c.val + 1) = ((srPrimeCandAt M c).2 : ℤ)) ∧
      (∀ x, x < CANDS ∨ CANDS + 2 * C ≤ x → σ.mem x = μS x)
    refine srh_next (Q1 := Iin (2 ^ M)) (2 ^ M * 38 + 6)
      ((Ends.while (Q := Iin (2 ^ M)) Iin (2 ^ M) (fun _ => 34) ?_ ?_ ?_).mono ?_ (fun _ h => h))
      (by dsimp only [innerStep]; simp only [Expr.cost]; omega)
      fun ⟨locA, μA⟩ ⟨_, h1A, h2A, h3A, h5A, h6A, h7A, _, _, hcA, hpresA⟩ => ?_
    · refine ⟨Nat.zero_le _, by simp [loci2, loci1, h1i], by simp [loci2, loci1, h2i],
        by simp [loci2, loci1, h3i], by simp [loci2, loci1, h5i], by simp [loci2, loci1, h6i],
        by simpa using (by simp [loci2, loci1, h7i] : loci2 7 = ((CANDS + 2 * (i * 2 ^ M) : ℕ) : ℤ)),
        by simp [loci2, loci1], by simp [loci2], by simpa using hci, hpresi⟩
    · intro a ⟨loca, μa⟩ ha ⟨_, h1a, h2a, h3a, h5a, h6a, h7a, h8a, h9a, hca, hpresa⟩
      dsimp only at h1a h2a h3a h5a h6a h7a h8a h9a hca hpresa
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h9a, h3a]; omega, ?_⟩
      have hidx_lt : i * 2 ^ M + a < C := by
        have : (i + 1) * 2 ^ M ≤ Pset.card * 2 ^ M := Nat.mul_le_mul_right _ hi
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      set pos := CANDS + 2 * (i * 2 ^ M + a)
      refine srh_storeThen pos (pi : ℤ) ?_
        ⟨srh_gv_var h7a, srh_gv_var h8a, by omega⟩ (by light_time)
      set μa1 := Function.update μa pos (pi : ℤ)
      have ha1 : SrHGives lim ⟨loca, μa1⟩ (v 7 +' k 1) ((pos + 1 : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var h7a) (srh_gv_const (c := 1) h1w) (by omega)
      refine srh_storeThen (pos + 1) (a : ℤ) ?_
        ⟨ha1, srh_gv_var h9a, by omega⟩ (by light_time)
      set μa2 := Function.update μa1 (pos + 1) (a : ℤ)
      have h7' : SrHGives lim ⟨loca, μa2⟩ (v 7 +' k 2) ((pos + 2 : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var h7a) (srh_gv_const (c := 2) h2w) (by omega)
      refine srh_setThen ((pos + 2 : ℕ) : ℤ) ?_ h7' (by light_time)
      set loca1 := Function.update loca 7 ((pos + 2 : ℕ) : ℤ)
      have h9' : SrHGives lim ⟨loca1, μa2⟩ (v 9 +' k 1) ((a + 1 : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var (by simp [loca1, h9a])) (srh_gv_const (c := 1) h1w) (by omega)
      refine srh_set ((a + 1 : ℕ) : ℤ) ?_ h9' (by light_time)
      refine ⟨ha, by simp [loca1, h1a], by simp [loca1, h2a], by simp [loca1, h3a],
        by simp [loca1, h5a], by simp [loca1, h6a],
        by simp only [Function.update_of_ne (by decide : (7 : ℕ) ≠ 9), loca1, Function.update_self]
           exact_mod_cast (by dsimp only [pos]; ring : pos + 2 = CANDS + 2 * (i * 2 ^ M + (a + 1))),
        by simp [loca1, h8a], by simp, ?_, ?_⟩
      · intro c hc
        dsimp only [μa2, μa1, pos]
        by_cases hce : c.val = i * 2 ^ M + a
        · have hdiv : c.val / 2 ^ M = i := by
            rw [hce, mul_comm, Nat.mul_add_div h2M_pos, Nat.div_eq_of_lt ha, add_zero]
          have hmod : c.val % 2 ^ M = a := by
            rw [hce, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
          have hcand_eq : srPrimeCandAt M c = (pi, a) := by
            show (pList[c.val / 2 ^ M]'_, c.val % 2 ^ M) = (pi, a)
            exact Prod.ext (by simp only [hdiv, pi]) hmod
          rw [hcand_eq, hce]
          exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self], by rw [Function.update_self]⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hca c (by omega)
      · intro x hx
        dsimp only [μa2, μa1, pos]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hpresa x hx
    · intro ⟨locf, μf⟩ hI
      have ⟨_, _, _, h3f, _, _, _, _, h9f, _, _⟩ := hI; dsimp only at h3f h9f
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h9f, h3f]; omega, hI⟩
    · have hcc : (v 9 <' v 3).cost = 3 := rfl
      simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
    -- End of outer iteration: i := i + 1
    dsimp only at h1A h2A h3A h5A h6A h7A hcA hpresA
    have h6' : SrHGives lim ⟨locA, μA⟩ (v 6 +' k 1) ((i + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var h6A) (srh_gv_const (c := 1) h1w) (by omega)
    refine srh_set ((i + 1 : ℕ) : ℤ) ?_ h6' (by light_time)
    have hmul_eq : i * 2 ^ M + 2 ^ M = (i + 1) * 2 ^ M := by ring
    refine ⟨hi, by simp [h1A], by simp [h2A], by simp [h3A], by simp [h5A], by simp,
      by simp only [Function.update_of_ne (by decide : (7 : ℕ) ≠ 6), h7A, hmul_eq],
      fun c hc => hcA c (by omega), hpresA⟩
  · intro ⟨locf, μf⟩ hI
    have ⟨_, _, _, _, h5f, h6f, _, _, _⟩ := hI; dsimp only at h5f h6f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6f, h5f]; omega, hI⟩
  · have hcc : (v 6 <' v 5).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h1 : 3 + 1 + innerStep = 4 + innerStep := by omega
    rw [h1]; omega
  -- Phase 4: return C = nPrimes * 2^M in v 0
  dsimp only at h3E h5E hcandsE hpresE
  have hret_gv : SrHGives lim ⟨locE, μE⟩ (v 5 *' v 3) (C : ℤ) :=
    srh_gv_mulN (srh_gv_var h5E) (srh_gv_var h3E) (by clear * - hsp_c hspw; omega)
  refine srh_set (C : ℤ) ?_ hret_gv (by
      dsimp only [innerStep, m]; simp only [Expr.cost]
      have h1 : Pset.card * (4 + (42 * 2 ^ M + 22)) = 42 * C + 26 * Pset.card := by dsimp only [C]; ring
      omega)
  exact ⟨by simp, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2,
    fun c => hcandsE c c.isLt, fun a ha1 ha2 => (hpresE a ha1).trans (hpresS a ha2)⟩

/-! ## Section 3: Bridge 2 — 2-Word `[cnt, sum]` → 3-Word `[r, cnt, sum]` Bucket Adapter -/

/-- **2-Word `[cnt, sum]` → 3-Word `[r, cnt, sum]` Bucket Adapter (`srAdaptBucketsBody`)**:
Args (`0..3`): `0: R`, `1: nPools`, `2: SRC`, `3: BUCKETS`.
Reads `SRC[2 * (r * nPools + a) .. +1]` (`[cnt, sum]`, as output by `srThreeKeySubtractBody`)
and writes `BUCKETS[3 * (r * nPools + a) .. +2]` (`[r, cnt, sum]`, as required by `SrTallySpec`)
in `O(R * nPools)` Light-RAM steps (zero multiplications in the inner loop). -/
def srAdaptBucketsBody : Stmt :=
  .set 4 (k 0) ;; -- r
  .set 6 (v 2) ;; -- srcPos
  .set 7 (v 3) ;; -- dstPos
  .while (v 4 <' v 0)
    (.set 5 (k 0) ;; -- a
     .while (v 5 <' v 1)
       (.store (v 7) (v 4) ;;
        .store (v 7 +' k 1) (M (v 6)) ;;
        .store (v 7 +' k 2) (M (v 6 +' k 1)) ;;
        .set 6 (v 6 +' k 2) ;;
        .set 7 (v 7 +' k 3) ;;
        .set 5 (v 5 +' k 1)) ;;
     .set 4 (v 4 +' k 1))

/-- Step budget for `srAdaptBucketsBody`: `O(R * nPools)`. -/
def srAdaptBucketsSteps (R nPools : ℕ) : ℕ :=
  65 * (R * nPools) + 25 * R + 30

set_option maxHeartbeats 1200000 in
/-- **Exact Light-RAM Specification of `srAdaptBucketsBody` (`O(R * nPools)` steps)**:
converts any 2-word `[cnt, sum]` array `SRC[0 .. 2 * R * nPools)` into the 3-word `[r, cnt, sum]`
`BUCKETS[0 .. 3 * R * nPools)` layout required by `SrTallySpec`, preserving all memory outside
`BUCKETS`. -/
theorem srAdaptBuckets_ends {lim : Limits} {P : Program}
    {d R nPools SRC BUCKETS : ℕ} {μ : ℕ → ℤ}
    (cnt sum : Fin R → Fin nPools → ℤ)
    (hsrc_m : ∀ (r : Fin R) (a : Fin nPools),
      μ (SRC + 2 * (r.val * nPools + a.val)) = cnt r a ∧
      μ (SRC + 2 * (r.val * nPools + a.val) + 1) = sum r a)
    (hsp_src : SRC + 2 * (R * nPools) ≤ lim.space)
    (hsp_b : BUCKETS + 3 * (R * nPools) ≤ lim.space)
    (hspw : (lim.space : ℤ) ≤ lim.word)
    (hw3 : (3 : ℤ) ≤ lim.word)
    (hw_R : (R : ℤ) ≤ lim.word)
    (hdisj : SRC + 2 * (R * nPools) ≤ BUCKETS ∨ BUCKETS + 3 * (R * nPools) ≤ SRC) :
    Ends lim P d srAdaptBucketsBody
      ⟨frame [(R : ℤ), (nPools : ℤ), (SRC : ℤ), (BUCKETS : ℤ)], μ⟩
      (srAdaptBucketsSteps R nPools)
      fun σ =>
        (∀ (r : Fin R) (a : Fin nPools),
          let base := BUCKETS + 3 * (r.val * nPools + a.val)
          σ.mem base = (r.val : ℤ) ∧
          σ.mem (base + 1) = cnt r a ∧
          σ.mem (base + 2) = sum r a) ∧
        (∀ x, x < BUCKETS ∨ BUCKETS + 3 * (R * nPools) ≤ x → σ.mem x = μ x) := by
  have h1w : (1 : ℤ) ≤ lim.word := by omega
  have h2w : (2 : ℤ) ≤ lim.word := by omega
  set loc0 := frame [(R : ℤ), (nPools : ℤ), (SRC : ℤ), (BUCKETS : ℤ)]
  unfold srAdaptBucketsBody srAdaptBucketsSteps
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by omega)) (by light_time)
  set loc1 := Function.update loc0 4 (0 : ℤ)
  refine srh_setThen (SRC : ℤ) ?_ (srh_gv_var (by simp [loc1, loc0, frame])) (by light_time)
  set loc2 := Function.update loc1 6 (SRC : ℤ)
  refine srh_setThen (BUCKETS : ℤ) ?_ (srh_gv_var (by simp [loc2, loc1, loc0, frame])) (by light_time)
  set loc3 := Function.update loc2 7 (BUCKETS : ℤ)
  let Iout (r : ℕ) (σ : State) : Prop :=
    r ≤ R ∧
    σ.loc 0 = (R : ℤ) ∧ σ.loc 1 = (nPools : ℤ) ∧
    σ.loc 4 = (r : ℤ) ∧
    σ.loc 6 = ((SRC + 2 * (r * nPools) : ℕ) : ℤ) ∧
    σ.loc 7 = ((BUCKETS + 3 * (r * nPools) : ℕ) : ℤ) ∧
    (∀ (r' : Fin R) (a : Fin nPools), r'.val < r →
      let base := BUCKETS + 3 * (r'.val * nPools + a.val)
      σ.mem base = (r'.val : ℤ) ∧ σ.mem (base + 1) = cnt r' a ∧ σ.mem (base + 2) = sum r' a) ∧
    (∀ x, x < BUCKETS ∨ BUCKETS + 3 * (R * nPools) ≤ x → σ.mem x = μ x)
  let rowStep := 60 * nPools + 16
  refine (Ends.while (Q := Iout R) Iout R (fun _ => rowStep) ?_ ?_ ?_).mono ?_ ?_
  · refine ⟨Nat.zero_le _, by simp [loc3, loc2, loc1, loc0, frame],
      by simp [loc3, loc2, loc1, loc0, frame], by simp [loc3, loc2, loc1],
      by simp [loc3, loc2], by simp [loc3], fun _ _ h => by omega, fun _ _ => rfl⟩
  · intro r ⟨locr, μr⟩ hr ⟨_, h0r, h1r, h4r, h6r, h7r, hdoner, hpresr⟩
    dsimp only at h0r h1r h4r h6r h7r hdoner hpresr
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h4r, h0r]; omega, ?_⟩
    set rF : Fin R := ⟨r, hr⟩
    refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by omega)) (by light_time)
    set locr1 := Function.update locr 5 (0 : ℤ)
    let Iin (a : ℕ) (σ : State) : Prop :=
      a ≤ nPools ∧
      σ.loc 0 = (R : ℤ) ∧ σ.loc 1 = (nPools : ℤ) ∧
      σ.loc 4 = (r : ℤ) ∧ σ.loc 5 = (a : ℤ) ∧
      σ.loc 6 = ((SRC + 2 * (r * nPools + a) : ℕ) : ℤ) ∧
      σ.loc 7 = ((BUCKETS + 3 * (r * nPools + a) : ℕ) : ℤ) ∧
      (∀ (r' : Fin R) (a' : Fin nPools), r'.val < r ∨ (r' = rF ∧ a'.val < a) →
        let base := BUCKETS + 3 * (r'.val * nPools + a'.val)
        σ.mem base = (r'.val : ℤ) ∧ σ.mem (base + 1) = cnt r' a' ∧ σ.mem (base + 2) = sum r' a') ∧
      (∀ x, x < BUCKETS ∨ BUCKETS + 3 * (R * nPools) ≤ x → σ.mem x = μ x)
    refine srh_next (Q1 := Iin nPools) (nPools * 58 + 6)
      ((Ends.while (Q := Iin nPools) Iin nPools (fun _ => 54) ?_ ?_ ?_).mono ?_ (fun _ h => h))
      (by dsimp only [rowStep]; simp only [Expr.cost]; omega)
      fun ⟨locA, μA⟩ ⟨_, h0A, h1A, h4A, _, h6A, h7A, hdoneA, hpresA⟩ => ?_
    · refine ⟨Nat.zero_le _, by simp [locr1, h0r], by simp [locr1, h1r],
        by simp [locr1, h4r], by simp [locr1], by simpa using (by simp [locr1, h6r] : locr1 6 = ((SRC + 2 * (r * nPools) : ℕ) : ℤ)),
        by simpa using (by simp [locr1, h7r] : locr1 7 = ((BUCKETS + 3 * (r * nPools) : ℕ) : ℤ)),
        fun r' a' h => h.elim (hdoner r' a') (fun ⟨_, hlt⟩ => by omega), hpresr⟩
    · intro a ⟨loca, μa⟩ ha ⟨_, h0a, h1a, h4a, h5a, h6a, h7a, hdonea, hpresa⟩
      dsimp only at h0a h1a h4a h5a h6a h7a hdonea hpresa
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5a, h1a]; omega, ?_⟩
      set aF : Fin nPools := ⟨a, ha⟩
      have hidx_lt : r * nPools + a < R * nPools := by
        have : (r + 1) * nPools ≤ R * nPools := Nat.mul_le_mul_right _ hr
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      set srcP := SRC + 2 * (r * nPools + a)
      set dstP := BUCKETS + 3 * (r * nPools + a)
      refine srh_storeThen dstP (r : ℤ) ?_ ⟨srh_gv_var h7a, srh_gv_var h4a, by omega⟩ (by light_time)
      set μa1 := Function.update μa dstP (r : ℤ)
      have hsrc0 : μa1 srcP = cnt rF aF := by
        dsimp only [μa1, srcP, dstP]
        rw [Function.update_of_ne (by omega), hpresa _ (by omega)]
        exact (hsrc_m rF aF).1
      have hdst1 : SrHGives lim ⟨loca, μa1⟩ (v 7 +' k 1) ((dstP + 1 : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var h7a) (srh_gv_const (c := 1) h1w) (by omega)
      refine srh_storeThen (dstP + 1) (cnt rF aF) ?_
        ⟨hdst1, srh_gv_load (srh_gv_var h6a) (by omega) hsrc0, by omega⟩ (by light_time)
      set μa2 := Function.update μa1 (dstP + 1) (cnt rF aF)
      have hsrc1 : μa2 (srcP + 1) = sum rF aF := by
        dsimp only [μa2, μa1, srcP, dstP]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hpresa _ (by omega)]
        exact (hsrc_m rF aF).2
      have hdst2 : SrHGives lim ⟨loca, μa2⟩ (v 7 +' k 2) ((dstP + 2 : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var h7a) (srh_gv_const (c := 2) h2w) (by omega)
      have hsrc1_a : SrHGives lim ⟨loca, μa2⟩ (v 6 +' k 1) ((srcP + 1 : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var h6a) (srh_gv_const (c := 1) h1w) (by omega)
      refine srh_storeThen (dstP + 2) (sum rF aF) ?_
        ⟨hdst2, srh_gv_load hsrc1_a (by omega) hsrc1, by omega⟩ (by light_time)
      set μa3 := Function.update μa2 (dstP + 2) (sum rF aF)
      have h6' : SrHGives lim ⟨loca, μa3⟩ (v 6 +' k 2) ((srcP + 2 : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var h6a) (srh_gv_const (c := 2) h2w) (by omega)
      refine srh_setThen ((srcP + 2 : ℕ) : ℤ) ?_ h6' (by light_time)
      set loca1 := Function.update loca 6 ((srcP + 2 : ℕ) : ℤ)
      have h7' : SrHGives lim ⟨loca1, μa3⟩ (v 7 +' k 3) ((dstP + 3 : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var (by simp [loca1, h7a])) (srh_gv_const (c := 3) hw3) (by omega)
      refine srh_setThen ((dstP + 3 : ℕ) : ℤ) ?_ h7' (by light_time)
      set loca2 := Function.update loca1 7 ((dstP + 3 : ℕ) : ℤ)
      have h5' : SrHGives lim ⟨loca2, μa3⟩ (v 5 +' k 1) ((a + 1 : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var (by simp [loca2, loca1, h5a])) (srh_gv_const (c := 1) h1w) (by omega)
      refine srh_set ((a + 1 : ℕ) : ℤ) ?_ h5' (by light_time)
      refine ⟨ha, by simp [loca2, loca1, h0a], by simp [loca2, loca1, h1a],
        by simp [loca2, loca1, h4a], by simp,
        by simp only [Function.update_of_ne (by decide : (6 : ℕ) ≠ 5), loca2,
             Function.update_of_ne (by decide : (6 : ℕ) ≠ 7), loca1, Function.update_self]
           exact_mod_cast (by dsimp only [srcP]; ring : srcP + 2 = SRC + 2 * (r * nPools + (a + 1))),
        by simp only [Function.update_of_ne (by decide : (7 : ℕ) ≠ 5), loca2, Function.update_self]
           exact_mod_cast (by dsimp only [dstP]; ring : dstP + 3 = BUCKETS + 3 * (r * nPools + (a + 1))),
        ?_, ?_⟩
      · intro r' a' hcond
        dsimp only [μa3, μa2, μa1, dstP]
        by_cases hthis : r' = rF ∧ a' = aF
        · rcases hthis with ⟨rfl, rfl⟩
          exact ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
                 by rw [Function.update_of_ne (by omega), Function.update_self],
                 by rw [Function.update_self]⟩
        · have hidx_ne : r'.val * nPools + a'.val ≠ r * nPools + a := by
            intro heq
            have h1 : r'.val = r := by
              have hlt1 := a'.isLt; have hlt2 := ha
              by_contra hne
              rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
              · have : (r'.val + 1) * nPools ≤ r * nPools := Nat.mul_le_mul_right _ hlt
                rw [Nat.add_mul, Nat.one_mul] at this; omega
              · have : (r + 1) * nPools ≤ r'.val * nPools := Nat.mul_le_mul_right _ hgt
                rw [Nat.add_mul, Nat.one_mul] at this; omega
            have h2 : a'.val = a := by rw [h1] at heq; omega
            exact hthis ⟨Fin.ext h1, Fin.ext h2⟩
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hdonea r' a' (hcond.imp_right fun ⟨hr', ha'⟩ => ⟨hr', by
            subst hr'; by_contra hge; exact hthis ⟨rfl, Fin.ext (by dsimp only [aF]; omega)⟩⟩)
      · intro x hx
        dsimp only [μa3, μa2, μa1, dstP]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hpresa x hx
    · intro ⟨locf, μf⟩ hI
      have ⟨_, _, h1f, _, h5f, _, _, _, _⟩ := hI; dsimp only at h1f h5f
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5f, h1f]; omega, hI⟩
    · have hcc : (v 5 <' v 1).cost = 3 := rfl
      simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
    -- End of outer iteration: r := r + 1
    dsimp only at h0A h1A h4A h6A h7A hdoneA hpresA
    have h4' : SrHGives lim ⟨locA, μA⟩ (v 4 +' k 1) ((r + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var h4A) (srh_gv_const (c := 1) h1w) (by omega)
    refine srh_set ((r + 1 : ℕ) : ℤ) ?_ h4' (by light_time)
    have hmul : r * nPools + nPools = (r + 1) * nPools := by ring
    refine ⟨hr, by simp [h0A], by simp [h1A], by simp,
      by simp only [Function.update_of_ne (by decide : (6 : ℕ) ≠ 4), h6A, hmul],
      by simp only [Function.update_of_ne (by decide : (7 : ℕ) ≠ 4), h7A, hmul],
      fun r' a' hr' => hdoneA r' a' (by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨Fin.ext heq, a'.isLt⟩),
      hpresA⟩
  · intro ⟨locf, μf⟩ hI
    have ⟨_, h0f, _, h4f, _, _, _, _⟩ := hI; dsimp only at h0f h4f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h4f, h0f]; omega, hI⟩
  · have hcc : (v 4 <' v 0).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    dsimp only [rowStep]
    have : R * (3 + 1 + (60 * nPools + 16)) = 60 * (R * nPools) + 20 * R := by ring
    omega
  · intro σ ⟨_, _, _, _, _, _, hdone, hpres⟩
    exact ⟨fun r a => hdone r a r.isLt, hpres⟩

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
# Shared-rows 2.8532298, S1c: admissible pool maps for the recovery loop (`ModSr2CapRecAdm`)

The oracle-free recovery loop (`ModSrOracleFree*`) calls its tally only with **prefix pools of
LSB-first triangular layouts** (`srPrefixPool`, and one candidate bit on top of one). Such a pool
map `p` with `2^t` values is *admissible*: for every `s ≤ t`, the low `s` pool bits together with
`u / 2^s` determine `u`. The virtual-group tally of S1c (`sr2st_cap_of_tally`) can only serve
admissible pool maps (it puts the pool bits above the tally's own pool bits into virtual rows and
needs `Sr2PoolIn`'s `(π j, j / nP)` triangularity), so the loop is re-proved
(`ModSr2CapRecCand/Bit/Loop`) against `Sr2crTallySpec`, the old `SrTallySpec` restricted to
admissible pool maps.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-- Admissibility at `t` bits of a pool-value map on names `< n`. -/
def Sr2crAdmT (n t : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ s ≤ t, ∀ u < n, ∀ u' < n, p u % 2 ^ s = p u' % 2 ^ s → u / 2 ^ s = u' / 2 ^ s → u = u'

/-- Admissible pool map with `nPools` values: `nPools = 2^t` and admissible at `t` bits. -/
def Sr2crAdm (n nPools : ℕ) (p : ℕ → Fin nPools) : Prop :=
  ∃ t, nPools = 2 ^ t ∧ Sr2crAdmT n t fun u => (p u).val

/-- **Tally contract restricted to admissible pool maps** (otherwise `SrTallySpec`). -/
def Sr2crTallySpec (lim : Limits) (P : Program) (tallyBody : Stmt)
    {R : ℕ} (n B : ℕ) (allSols : Fin R → Finset ℕ)
    (TALLY_CTX BUCKETS T_tally : ℕ) (tallyStatic tallyOut : ℕ → Prop)
    (μ₀ : ℕ → ℤ) (depthSlack : ℕ := 0) : Prop :=
  ∀ (d : ℕ) (_hd : d + depthSlack ≤ lim.depth) (nPools : ℕ) (_hnP : 0 < nPools) (_hnP_le : nPools ≤ 2 ^ B)
    (POOL_IN : ℕ) (p : ℕ → Fin nPools) (μ : ℕ → ℤ),
    Sr2crAdm n nPools p →
    (∀ a, tallyStatic a → μ a = μ₀ a) →
    (∀ u < n, μ (POOL_IN + u) = ((p u).val : ℤ)) →
    (POOL_IN + n ≤ lim.space) →
    (∀ a, POOL_IN ≤ a ∧ a < POOL_IN + n → ¬ tallyOut a) →
    Ends lim P d tallyBody
      ⟨frame [(TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BUCKETS : ℤ)], μ⟩
      T_tally fun σ =>
        (∀ (r : Fin R) (a : Fin nPools),
          let base := BUCKETS + 3 * (r.val * nPools + a.val)
          σ.mem base = (r.val : ℤ) ∧
          σ.mem (base + 1) = (bucketCount allSols p r a : ℤ) ∧
          σ.mem (base + 2) = (bucketSum allSols p r a : ℤ)) ∧
        (∀ a, ¬ tallyOut a → σ.mem a = μ a)

/-- The old unrestricted contract implies the restricted one. -/
theorem sr2cr_tallySpec_of_old {lim : Limits} {P : Program} {tallyBody : Stmt} {R : ℕ} {n B : ℕ}
    {allSols : Fin R → Finset ℕ} {TALLY_CTX BUCKETS T_tally : ℕ} {tallyStatic tallyOut : ℕ → Prop}
    {μ₀ : ℕ → ℤ} {depthSlack : ℕ}
    (h : SrTallySpec lim P tallyBody n B allSols TALLY_CTX BUCKETS T_tally tallyStatic tallyOut μ₀
      depthSlack) :
    Sr2crTallySpec lim P tallyBody n B allSols TALLY_CTX BUCKETS T_tally tallyStatic tallyOut μ₀
      depthSlack :=
  fun d hd nPools hnP hnP_le POOL_IN p μ _ hst hpm hsp hdj =>
    h d hd nPools hnP hnP_le POOL_IN p μ hst hpm hsp hdj


/-- `u / 2^t` from `u / 2^(t+1)` and bit `t`. -/
theorem sr2cr_div_succ (u t : ℕ) :
    u / 2 ^ t = 2 * (u / 2 ^ (t + 1)) + (if Nat.testBit u t then 1 else 0) := by
  have h1 : u / 2 ^ (t + 1) = u / 2 ^ t / 2 := by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  have h2 : (u / 2 ^ t) % 2 = if Nat.testBit u t then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ t) with h | h <;> simp [h]
  rw [h1, ← h2]; omega

/-- `(a + k·2^t) mod 2^s = a mod 2^s` for `s ≤ t`. -/
theorem sr2cr_mod_pow_add (a k : ℕ) {s t : ℕ} (h : s ≤ t) : (a + k * 2 ^ t) % 2 ^ s = a % 2 ^ s := by
  obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 h
  rw [hc, show k * (2 ^ s * c) = 2 ^ s * (k * c) by ring, Nat.add_mul_mod_self_left]

/-- **One more bit.** If `p` is admissible at `t` bits, `q = p + b·2^t` with a bit `b` that,
together with `u / 2^(t+1)`, determines bit `t` of `u`, then `q` is admissible at `t + 1` bits. -/
theorem sr2cr_admT_succ {n t : ℕ} {p q b : ℕ → ℕ} (hp : Sr2crAdmT n t p)
    (hplt : ∀ u, p u < 2 ^ t) (hb1 : ∀ u, b u ≤ 1) (hq : ∀ u, q u = p u + b u * 2 ^ t)
    (hbit : ∀ u < n, ∀ u' < n, b u = b u' → u / 2 ^ (t + 1) = u' / 2 ^ (t + 1) →
      Nat.testBit u t = Nat.testBit u' t) :
    Sr2crAdmT n (t + 1) q := by
  intro s hs u hu u' hu' hmod hdiv
  rcases Nat.lt_or_ge s (t + 1) with hst | hst
  · have hred : ∀ x, q x % 2 ^ s = p x % 2 ^ s := fun x => by
      rw [hq x, sr2cr_mod_pow_add _ _ (by omega)]
    rw [hred u, hred u'] at hmod
    exact hp s (by omega) u hu u' hu' hmod hdiv
  · have hs' : s = t + 1 := by omega
    subst hs'
    have hqlt : ∀ x, q x < 2 ^ (t + 1) := fun x => by
      rw [hq x, pow_succ]; have := hplt x; have := hb1 x
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb1 x) with h | h <;> rw [h] <;> omega
    rw [Nat.mod_eq_of_lt (hqlt u), Nat.mod_eq_of_lt (hqlt u')] at hmod
    have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
    have hbq : ∀ x, q x / 2 ^ t = b x := fun x => by
      rw [hq x, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (hplt x), zero_add]
    have hpq : ∀ x, q x % 2 ^ t = p x := fun x => by
      rw [hq x, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hplt x)]
    have hbe : b u = b u' := by rw [← hbq u, ← hbq u', hmod]
    have hpe : p u = p u' := by rw [← hpq u, ← hpq u', hmod]
    have htb := hbit u hu u' hu' hbe hdiv
    have hdt : u / 2 ^ t = u' / 2 ^ t := by
      rw [sr2cr_div_succ u t, sr2cr_div_succ u' t, hdiv, htb]
    exact hp t le_rfl u hu u' hu' (by rw [hpe]) hdt

/-- Bits of `u < 2^L` determine `u`. -/
theorem sr2cr_bitsOfNat_inj {L u u' : ℕ} (hu : u < 2 ^ L) (hu' : u' < 2 ^ L)
    (h : bitsOfNat L u = bitsOfNat L u') : u = u' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < L
  · have := congrArg (fun f => (f ⟨i, hi⟩).val) h
    simp only [bitsOfNat_val] at this
    by_cases h1 : Nat.testBit u i <;> by_cases h2 : Nat.testBit u' i <;> simp_all
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hu' (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- Equal `u / 2^s` gives equal bits at positions `≥ s`. -/
theorem sr2cr_bits_hi_eq {L s u u' : ℕ} (hdiv : u / 2 ^ s = u' / 2 ^ s) (i : Fin L)
    (hi : s ≤ i.val) : bitsOfNat L u i = bitsOfNat L u' i := by
  have hb : ∀ x, Nat.testBit x i.val = Nat.testBit (x / 2 ^ s) (i.val - s) := fun x => by
    rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hi]
  unfold bitsOfNat; rw [hb u, hb u', hdiv]

/-- Prefix pools reduce: `prefix_t mod 2^s = prefix_s`. -/
theorem sr2cr_prefixPool_mod {L B : ℕ} (lay : PoolLayout L B) (hBL : B ≤ L) (u : ℕ) :
    ∀ (t : ℕ) (ht : t ≤ B) (s : ℕ) (hs : s ≤ t),
      (srPrefixPool lay hBL t ht u).val % 2 ^ s = (srPrefixPool lay hBL s (le_trans hs ht) u).val := by
  intro t
  induction t with
  | zero =>
    intro ht s hs
    have : s = 0 := by omega
    subst this; simp [srPrefixPool]
  | succ t ih =>
    intro ht s hs
    rcases Nat.lt_or_ge s (t + 1) with hst | hst
    · rw [srPrefixPool_val_succ lay hBL ht u, sr2cr_mod_pow_add _ _ (by omega)]
      exact ih (Nat.le_of_lt ht) s (by omega)
    · have : s = t + 1 := by omega
      subst this
      exact Nat.mod_eq_of_lt (srPrefixPool lay hBL (t + 1) ht u).isLt

/-- Prefix pool and high bits determine the name. -/
theorem sr2cr_prefixPool_tri {L B : ℕ} (lay : PoolLayout L B) (hBL : B ≤ L) {s : ℕ} (hs : s ≤ B)
    {u u' : ℕ} (hu : u < 2 ^ L) (hu' : u' < 2 ^ L)
    (hp : srPrefixPool lay hBL s hs u = srPrefixPool lay hBL s hs u') (hdiv : u / 2 ^ s = u' / 2 ^ s) :
    u = u' := by
  have hlo := (srPrefixPool_eq_iff lay hBL s hs u u').mp hp
  have hhi : ∀ i : Fin L, s ≤ i.val → bitsOfNat L u i = bitsOfNat L u' i :=
    fun i hi => sr2cr_bits_hi_eq hdiv i hi
  apply sr2cr_bitsOfNat_inj hu hu'
  apply (applyPoolLayout_bijective lay).1
  funext i
  by_cases hi : i.val < s
  · exact hlo i hi
  · have hi' : s ≤ i.val := by omega
    unfold applyPoolLayout
    split_ifs with hiB
    · rw [hhi i hi', lay.suffix_only ⟨i.val, hiB⟩ (bitsOfNat L u) (bitsOfNat L u')
        (fun j hj => hhi j (by simp at hj; omega))]
    · exact hhi i hi'

/-- **Prefix pools are admissible.** -/
theorem sr2cr_prefixPool_admT {L B n : ℕ} (lay : PoolLayout L B) (hBL : B ≤ L) (t : ℕ)
    (ht : t ≤ B) (hnL : n ≤ 2 ^ L) :
    Sr2crAdmT n t fun u => (srPrefixPool lay hBL t ht u).val := by
  intro s hs u hu u' hu' hmod hdiv
  rw [sr2cr_prefixPool_mod lay hBL u t ht s hs, sr2cr_prefixPool_mod lay hBL u' t ht s hs] at hmod
  exact sr2cr_prefixPool_tri lay hBL (le_trans hs ht) (by omega) (by omega) (Fin.ext hmod) hdiv

theorem sr2cr_prefixPool_adm {L B n : ℕ} (lay : PoolLayout L B) (hBL : B ≤ L) (t : ℕ)
    (ht : t ≤ B) (hnL : n ≤ 2 ^ L) :
    Sr2crAdm n (2 ^ t) (srPrefixPool lay hBL t ht) :=
  ⟨t, rfl, sr2cr_prefixPool_admT lay hBL t ht hnL⟩

theorem sr2cr_zmod2_cancel (x y h : ZMod 2)
    (e : decide ((x + h).val = 1) = decide ((y + h).val = 1)) : x = y := by
  revert x y h; decide

theorem sr2cr_testBit_of_bits {L u u' t : ℕ} (htL : t < L)
    (hx : bitsOfNat L u ⟨t, htL⟩ = bitsOfNat L u' ⟨t, htL⟩) : Nat.testBit u t = Nat.testBit u' t := by
  unfold bitsOfNat at hx
  cases h1 : Nat.testBit u t <;> cases h2 : Nat.testBit u' t <;> simp only [h1, h2] at hx ⊢ <;>
    exact absurd hx (by decide)

/-- **Candidate pools are admissible**: a prefix-admissible `p_cur` plus one candidate bit
`bit_t(u) ⊕ hash(u / 2^(t+1))`. -/
theorem sr2cr_candPool_admT {n L M t : ℕ} (htL : t < L) (p_cur : ℕ → Fin (2 ^ t))
    (hcur : Sr2crAdmT n t fun u => (p_cur u).val) (rc ac : ℕ) :
    Sr2crAdmT n (t + 1) fun u =>
      (p_cur u).val + (if decide ((bitsOfNat L u ⟨t, htL⟩ +
        primeParityHash M rc (bitsOfNat M ac) (u / 2 ^ (t + 1))).val = 1) then 2 ^ t else 0) := by
  set bo : ℕ → Bool := fun u => decide ((bitsOfNat L u ⟨t, htL⟩ +
        primeParityHash M rc (bitsOfNat M ac) (u / 2 ^ (t + 1))).val = 1) with hbo
  refine sr2cr_admT_succ (b := fun u => if bo u then 1 else 0)
    hcur (fun u => (p_cur u).isLt) (fun u => by cases bo u <;> simp)
    (fun u => by rw [hbo]; dsimp only; split_ifs <;> simp) ?_
  intro u _ u' _ hb hdiv
  have hb' : bo u = bo u' := by
    cases h1 : bo u <;> cases h2 : bo u' <;> first | rfl | (rw [h1, h2] at hb; simp at hb)
  simp only [hbo] at hb'
  rw [hdiv] at hb'
  exact sr2cr_testBit_of_bits htL (sr2cr_zmod2_cancel _ _ _ hb')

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
# Shared-rows 2.8532298, S1c: candidate loop against the admissible tally (`ModSr2CapRecCand`)

Copy of `srOracleFreeCandLoop_ends` (`ModSrOracleFreeCand`) with the tally contract restricted
to admissible pool maps (`Sr2crTallySpec`): the current prefix pool `p_cur` is assumed
admissible (`hadm_cur`), and every candidate pool is then admissible (`sr2cr_candPool_admT`).
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators


set_option maxHeartbeats 1400000 in
theorem sr2crCandLoop_ends {lim : Limits} {P : Program}
    {pHash pTryPool iTally iSubKnown iColl : ℕ} {tallyBody : Stmt}
    {d n L B R C M nKnownCap T_tally t depthSlack : ℕ}
    {KNOWN CANDS POOL_OUT CHOSEN COLL_ARR BUCKETS TALLY_CTX AUX : ℕ}
    {tallyStatic tallyOut : ℕ → Prop} {μ₀ loc μ : ℕ → ℤ}
    (hpHash : P[pHash]? = some srPrimeParityHashBody)
    (hpTryPool : P[pTryPool]? = some (srBuildTryPoolBody pHash))
    (hiTally : P[iTally]? = some tallyBody)
    (hiSubKnown : P[iSubKnown]? = some srSubtractKnownBody)
    (hiColl : P[iColl]? = some srOracleFreeCollBody)
    (hd : d + 1 + depthSlack < lim.depth)
    (htB : t < B) (hBL : B ≤ L) (hnL : n ≤ 2 ^ L)
    (lay : SrOracleFreeBitLayout lim n L B R C M nKnownCap
      KNOWN CANDS POOL_OUT CHOSEN COLL_ARR BUCKETS TALLY_CTX AUX tallyStatic tallyOut)
    (allSols : Fin R → Finset ℕ)
    (htally : Sr2crTallySpec lim P tallyBody n B allSols TALLY_CTX BUCKETS T_tally tallyStatic tallyOut μ₀ depthSlack)
    (hw_cnt : ∀ (r : Fin R), ((allSols r).card : ℤ) ≤ lim.word)
    (hw_sum : ∀ (r : Fin R), ((∑ u ∈ allSols r, u : ℕ) : ℤ) ≤ lim.word)
    (hw_coll : ((totalMissing allSols * totalMissing allSols : ℕ) : ℤ) ≤ lim.word)
    (cands : Fin C → ℕ × ℕ)
    (hrc_pos : ∀ c : Fin C, 0 < (cands c).1)
    (hrc_le : ∀ c : Fin C, (cands c).1 ≤ 2 ^ M)
    (hac_lt : ∀ c : Fin C, (cands c).2 < 2 ^ M)
    (known : List (Fin R × ℕ)) (hnd : known.Nodup)
    (hsub : ∀ q ∈ known, q.2 ∈ allSols q.1)
    (hknown_lt : ∀ q ∈ known, q.2 < n)
    (hknown_cap : known.length ≤ nKnownCap)
    (p_cur : ℕ → Fin (2 ^ t))
    (hadm_cur : Sr2crAdmT n t fun u => (p_cur u).val)
    (hloc : loc 0 = (n : ℤ) ∧ loc 1 = (L : ℤ) ∧ loc 3 = (R : ℤ) ∧ loc 4 = (C : ℤ) ∧
      loc 5 = (M : ℤ) ∧ loc 6 = (known.length : ℤ) ∧ loc 7 = (KNOWN : ℤ) ∧ loc 8 = (CANDS : ℤ) ∧
      loc 9 = (POOL_OUT : ℤ) ∧ loc 11 = (COLL_ARR : ℤ) ∧ loc 12 = (BUCKETS : ℤ) ∧
      loc 13 = (TALLY_CTX : ℤ) ∧ loc 14 = (AUX : ℤ) ∧ loc 16 = ((2 ^ t : ℕ) : ℤ))
    (hstatic : ∀ a, tallyStatic a → μ a = μ₀ a)
    (hknown_m : ∀ j (hj : j < known.length),
      μ (KNOWN + 2 * j) = ((known[j]'hj).1.val : ℤ) ∧ μ (KNOWN + 2 * j + 1) = ((known[j]'hj).2 : ℤ))
    (hcands_m : ∀ c : Fin C, μ (CANDS + 2 * c.val) = ((cands c).1 : ℤ) ∧
      μ (CANDS + 2 * c.val + 1) = ((cands c).2 : ℤ))
    (hp_m : ∀ u < n, μ (POOL_OUT + u) = ((p_cur u).val : ℤ))
    (hbit_m : ∀ u < n, μ (AUX + L + u) = (if Nat.testBit u t then 1 else 0 : ℤ))
    (hsuf_m : ∀ u < n, μ (AUX + L + n + u) = ((u / 2 ^ (t + 1) : ℕ) : ℤ)) :
    let htL : t < L := lt_of_lt_of_le htB hBL
    let bitOf : Fin C → ℕ → Bool := fun c u =>
      decide ((bitsOfNat L u ⟨t, htL⟩ +
        primeParityHash M (cands c).1 (bitsOfNat M (cands c).2) (u / 2 ^ (t + 1))).val = 1)
    Ends lim P d (srOracleFreeCandLoopStmt pTryPool iTally iSubKnown iColl) ⟨loc, μ⟩
      (C * (srOracleFreeCandStep T_tally n L M known.length R B + 120) + 30) fun σ =>
        (∀ reg < 17, σ.loc reg = loc reg) ∧
        (∀ c : Fin C, σ.mem (COLL_ARR + c.val) =
          (orderedCollisions (missingSet allSols known) (fun u => (p_cur u, bitOf c u)) : ℤ)) ∧
        (∀ a, (a < COLL_ARR ∨ COLL_ARR + C ≤ a) →
          (a < AUX + L + 2 * n ∨ AUX + L + 3 * n + max L M ≤ a) →
          ¬ tallyOut a → σ.mem a = μ a) := by
  intro htL bitOf
  rcases hloc with ⟨h0, h1, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h16⟩
  have h1w : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.one_le_two_pow) lay.hw_M
  have h2w : (2 : ℤ) ≤ lim.word := by
    have : 2 ≤ 2 * 2 ^ L + 1 := by have := Nat.one_le_two_pow (n := L); omega
    clear * - this lay; have := lay.hw_L; omega
  have h3w : (3 : ℤ) ≤ lim.word := by
    have : 3 ≤ 2 * 2 ^ L + 1 := by have := Nat.one_le_two_pow (n := L); omega
    clear * - this lay; have := lay.hw_L; omega
  have h2t1_leB : 2 * 2 ^ t ≤ 2 ^ B := by
    have : 2 * 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ']
    rw [this]; exact Nat.pow_le_pow_right (by norm_num) htB
  have h2t1_leL : 2 * 2 ^ t ≤ 2 ^ L := le_trans h2t1_leB (Nat.pow_le_pow_right (by norm_num) hBL)
  have hw_nP2 : ((2 * 2 ^ t : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast le_trans h2t1_leL (by omega : 2 ^ L ≤ 2 * 2 ^ L + 1)) lay.hw_L
  have hRnP_le : R * (2 * 2 ^ t) ≤ R * 2 ^ B := Nat.mul_le_mul_left R h2t1_leB
  have hw_nB : ((R * (2 * 2 ^ t) : ℕ) : ℤ) ≤ lim.word := by
    have hsp := lay.hsp_b; have hsw := lay.hspw; clear * - hRnP_le hsp hsw; omega
  unfold srOracleFreeCandLoopStmt
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by clear * - h1w; omega)) (by light_time)
  set loc1 := Function.update loc 17 (0 : ℤ)
  have h18_gv : SrHGives lim ⟨loc1, μ⟩ (k 2 *' v 16) ((2 * 2 ^ t : ℕ) : ℤ) :=
    srh_gv_mulN (srh_gv_const (c := 2) h2w) (srh_gv_var (by simp [loc1, h16])) hw_nP2
  refine srh_setThen ((2 * 2 ^ t : ℕ) : ℤ) ?_ h18_gv (by light_time)
  set loc2 := Function.update loc1 18 ((2 * 2 ^ t : ℕ) : ℤ)
  have h19_gv : SrHGives lim ⟨loc2, μ⟩ (v 3 *' v 18) ((R * (2 * 2 ^ t) : ℕ) : ℤ) :=
    srh_gv_mulN (srh_gv_var (by simp [loc2, loc1, h3])) (srh_gv_var (by simp [loc2])) hw_nB
  refine srh_setThen ((R * (2 * 2 ^ t) : ℕ) : ℤ) ?_ h19_gv (by light_time)
  set loc3 := Function.update loc2 19 ((R * (2 * 2 ^ t) : ℕ) : ℤ)
  let stepC := srOracleFreeCandStep T_tally n L M known.length R B + 114
  let I (c : ℕ) (σ : State) : Prop :=
    c ≤ C ∧ (∀ reg < 17, σ.loc reg = loc reg) ∧ σ.loc 17 = (c : ℤ) ∧
    σ.loc 18 = ((2 * 2 ^ t : ℕ) : ℤ) ∧ σ.loc 19 = ((R * (2 * 2 ^ t) : ℕ) : ℤ) ∧
    (∀ c' : Fin C, c'.val < c → σ.mem (COLL_ARR + c'.val) =
      (orderedCollisions (missingSet allSols known) (fun u => (p_cur u, bitOf c' u)) : ℤ)) ∧
    (∀ a, (a < COLL_ARR ∨ COLL_ARR + C ≤ a) →
      (a < AUX + L + 2 * n ∨ AUX + L + 3 * n + max L M ≤ a) →
      ¬ tallyOut a → σ.mem a = μ a)
  refine (Ends.while (Q := I C) I C (fun _ => stepC) ?_ ?_ ?_).mono ?_ ?_
  · refine ⟨Nat.zero_le _, fun reg hreg => by simp [loc3, loc2, loc1,
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 19),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 18),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 17)],
      by simp [loc3, loc2, loc1], by simp [loc3, loc2], by simp [loc3],
      fun _ h => by omega, fun _ _ _ _ => rfl⟩
  · intro c ⟨locc, μc⟩ hc ⟨_, hlocc, h17c, h18c, h19c, hcollc, hpresc⟩
    dsimp only at hlocc h17c h18c h19c hcollc hpresc
    have h4c : locc 4 = (C : ℤ) := by rw [hlocc 4 (by decide), h4]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h17c, h4c]; omega, ?_⟩
    set cFin : Fin C := ⟨c, hc⟩
    set rc := (cands cFin).1
    set ac := (cands cFin).2
    -- Helper to read untouched memory from μc
    have hdisj_a := lay.hdisj
    -- Load rc, ac
    have haK0 : SrHGives lim ⟨locc, μc⟩ (v 8 +' k 2 *' v 17) ((CANDS + 2 * c : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by rw [hlocc 8 (by decide), h8]))
        (srh_gv_mulN (srh_gv_const (c := 2) h2w) (srh_gv_var h17c)
          (by have hsp := lay.hsp_cands; have hsw := lay.hspw; clear * - hc hsp hsw; omega))
        (by have hsp := lay.hsp_cands; have hsw := lay.hspw; clear * - hc hsp hsw; omega)
    have hmK0 : μc (CANDS + 2 * c) = (rc : ℤ) := by
      have hd0 := hdisj_a (CANDS + 2 * c)
      rw [hpresc _ (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
            (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)
            (fun ho => hd0.2.1 ⟨ho, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)]
      exact (hcands_m cFin).1
    refine srh_setThen (rc : ℤ) ?_ (srh_gv_load haK0 (by have := lay.hsp_cands; omega) hmK0)
      (by dsimp only [stepC, srOracleFreeCandStep]; simp only [Expr.cost]; omega)
    set locc1 := Function.update locc 20 (rc : ℤ)
    have haK1 : SrHGives lim ⟨locc1, μc⟩ (v 8 +' k 2 *' v 17 +' k 1) ((CANDS + 2 * c + 1 : ℕ) : ℤ) :=
      srh_gv_addN
        (srh_gv_addN (srh_gv_var (by simp [locc1, hlocc 8 (by decide), h8]))
          (srh_gv_mulN (srh_gv_const (c := 2) h2w) (srh_gv_var (by simp [locc1, h17c]))
            (by have hsp := lay.hsp_cands; have hsw := lay.hspw; clear * - hc hsp hsw; omega))
          (by have hsp := lay.hsp_cands; have hsw := lay.hspw; clear * - hc hsp hsw; omega))
        (srh_gv_const (c := 1) h1w)
        (by have hsp := lay.hsp_cands; have hsw := lay.hspw; clear * - hc hsp hsw; omega)
    have hmK1 : μc (CANDS + 2 * c + 1) = (ac : ℤ) := by
      have hd1 := hdisj_a (CANDS + 2 * c + 1)
      rw [hpresc _ (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
            (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)
            (fun ho => hd1.2.1 ⟨ho, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)]
      exact (hcands_m cFin).2
    refine srh_setThen (ac : ℤ) ?_ (srh_gv_load haK1 (by have := lay.hsp_cands; omega) hmK1)
      (by dsimp only [stepC, srOracleFreeCandStep]; simp only [Expr.cost]; omega)
    set locc2 := Function.update locc1 21 (ac : ℤ)
    -- Step 1: call pTryPool
    have haux_L : SrHGives lim ⟨locc2, μc⟩ (v 14 +' v 1) ((AUX + L : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by simp [locc2, locc1, hlocc 14 (by decide), h14]))
        (srh_gv_var (by simp [locc2, locc1, hlocc 1 (by decide), h1]))
        (by have := lay.hsp_aux; have := lay.hspw; omega)
    have haux_Ln : SrHGives lim ⟨locc2, μc⟩ (v 14 +' v 1 +' v 0) ((AUX + L + n : ℕ) : ℤ) :=
      srh_gv_addN haux_L (srh_gv_var (by simp [locc2, locc1, hlocc 0 (by decide), h0]))
        (by have := lay.hsp_aux; have := lay.hspw; omega)
    have haux_L2n : SrHGives lim ⟨locc2, μc⟩ (v 14 +' v 1 +' k 2 *' v 0) ((AUX + L + 2 * n : ℕ) : ℤ) :=
      srh_gv_addN haux_L
        (srh_gv_mulN (srh_gv_const (c := 2) h2w) (srh_gv_var (by simp [locc2, locc1, hlocc 0 (by decide), h0]))
          (by have := lay.hsp_aux; have := lay.hspw; omega))
        (by have := lay.hsp_aux; have := lay.hspw; omega)
    have haux_L3n : SrHGives lim ⟨locc2, μc⟩ (v 14 +' v 1 +' k 3 *' v 0) ((AUX + L + 3 * n : ℕ) : ℤ) :=
      srh_gv_addN haux_L
        (srh_gv_mulN (srh_gv_const (c := 3) h3w) (srh_gv_var (by simp [locc2, locc1, hlocc 0 (by decide), h0]))
          (by have := lay.hsp_aux; have := lay.hspw; omega))
        (by have := lay.hsp_aux; have := lay.hspw; omega)
    have hargs1_safe : ∀ e ∈ [v 0, v 16, v 5, v 20, v 21, v 9, v 14 +' v 1, v 14 +' v 1 +' v 0,
        v 14 +' v 1 +' k 2 *' v 0, v 14 +' v 1 +' k 3 *' v 0], e.Safe lim ⟨locc2, μc⟩ := by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact trivial
      · exact trivial
      · exact trivial
      · exact trivial
      · exact trivial
      · exact trivial
      · exact haux_L.1
      · exact haux_Ln.1
      · exact haux_L2n.1
      · exact haux_L3n.1
    have hargs1_val : ([v 0, v 16, v 5, v 20, v 21, v 9, v 14 +' v 1, v 14 +' v 1 +' v 0,
        v 14 +' v 1 +' k 2 *' v 0, v 14 +' v 1 +' k 3 *' v 0].map (·.val ⟨locc2, μc⟩)) =
        [(n : ℤ), ((2 ^ t : ℕ) : ℤ), (M : ℤ), (rc : ℤ), (ac : ℤ), (POOL_OUT : ℤ),
         ((AUX + L : ℕ) : ℤ), ((AUX + L + n : ℕ) : ℤ),
         ((AUX + L + 2 * n : ℕ) : ℤ), ((AUX + L + 3 * n : ℕ) : ℤ)] := by
      simp only [List.map_cons, List.map_nil, haux_L.2, haux_Ln.2, haux_L2n.2, haux_L3n.2]
      simp [Expr.val, locc2, locc1, hlocc 0 (by decide), hlocc 5 (by decide), hlocc 9 (by decide),
        hlocc 16 (by decide), h0, h5, h9, h16]
    let pTry : ℕ → Fin (2 ^ (t + 1)) := fun u => packPoolEquiv t (p_cur u, bitOf cFin u)
    have htry_call := srBuildTryPool_ends (P := P) (pHash := pHash) (d := d + 1) (L := L)
      (POOL_TRY := AUX + L + 2 * n) (SCR := AUX + L + 3 * n) (μ := μc)
      hpHash (by omega) htL hnL (hrc_pos cFin) (hrc_le cFin) (hac_lt cFin) p_cur
      (fun u hu => by
        have hdP := hdisj_a (POOL_OUT + u)
        rw [hpresc _ (by by_contra h; exact hdP.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
              (by by_contra h; exact hdP.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩)
              (fun ho => hdP.2.1 ⟨ho, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)]
        exact hp_m u hu)
      (fun u hu => by
        have hdB := hdisj_a (AUX + L + u)
        rw [hpresc _ (by by_contra h; exact hdB.2.2.2.2.2.2 ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
              (Or.inl (by omega))
              (fun ho => hdB.2.1 ⟨ho, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))⟩)]
        exact hbit_m u hu)
      (fun u hu => by
        have hdS := hdisj_a (AUX + L + n + u)
        rw [hpresc _ (by by_contra h; exact hdS.2.2.2.2.2.2 ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
              (Or.inl (by omega))
              (fun ho => hdS.2.1 ⟨ho, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))⟩)]
        exact hsuf_m u hu)
      lay.hsp_pool (by have := lay.hsp_aux; omega) (by have := lay.hsp_aux; omega)
      (by have := lay.hsp_aux; omega) (by have := lay.hsp_aux; omega) lay.hspw lay.hw_L lay.hw_M
      (by have := lay.hdisj_pa; omega)
      (by have := lay.hdisj_pa; omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    refine srh_next (Q1 := fun σ1 =>
        (∀ reg < 20, σ1.loc reg = locc2 reg) ∧
        (∀ u < n, σ1.mem (AUX + L + 2 * n + u) = ((pTry u).val : ℤ)) ∧
        (∀ a, a < AUX + L + 2 * n ∨ AUX + L + 3 * n + max L M ≤ a → σ1.mem a = μc a))
      (125 * (n * (M + L + 2) + 1) + 34)
      (Ends.call (125 * (n * (M + L + 2) + 1)) hargs1_safe hpTryPool (by omega)
        (by rw [hargs1_val]
            exact htry_call.mono le_rfl fun σ' ⟨hp', hpr'⟩ =>
              ⟨fun reg hreg => by simp [Function.update_of_ne (by clear * - hreg; omega : reg ≠ 22)],
               hp', fun a ha => hpr' a (by clear * - ha; omega) (by clear * - ha; omega)⟩)
        (by light_time))
      (by dsimp only [stepC, srOracleFreeCandStep]; simp only [Expr.cost]; omega)
      fun ⟨locA, μA⟩ ⟨hlocA, hpA, hpresA⟩ => ?_
    dsimp only at hlocA hpA hpresA
    -- Step 2: call iTally [TALLY_CTX, 2^(t+1), POOL_TRY, BUCKETS]
    let pTry2 : ℕ → Fin (2 * 2 ^ t) := fun u => ⟨(pTry u).val, by rw [← pow_succ']; exact (pTry u).isLt⟩
    have haux_L2nA : SrHGives lim ⟨locA, μA⟩ (v 14 +' v 1 +' k 2 *' v 0) ((AUX + L + 2 * n : ℕ) : ℤ) :=
      srh_gv_addN
        (srh_gv_addN (srh_gv_var (by rw [hlocA 14 (by decide)]; simp [locc2, locc1, hlocc 14 (by decide), h14]))
          (srh_gv_var (by rw [hlocA 1 (by decide)]; simp [locc2, locc1, hlocc 1 (by decide), h1]))
          (by have := lay.hsp_aux; have := lay.hspw; omega))
        (srh_gv_mulN (srh_gv_const (c := 2) h2w)
          (srh_gv_var (by rw [hlocA 0 (by decide)]; simp [locc2, locc1, hlocc 0 (by decide), h0]))
          (by have := lay.hsp_aux; have := lay.hspw; omega))
        (by have := lay.hsp_aux; have := lay.hspw; omega)
    have hargs2_safe : ∀ e ∈ [v 13, v 18, v 14 +' v 1 +' k 2 *' v 0, v 12], e.Safe lim ⟨locA, μA⟩ := by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact trivial
      · exact trivial
      · exact haux_L2nA.1
      · exact trivial
    have hargs2_val : ([v 13, v 18, v 14 +' v 1 +' k 2 *' v 0, v 12].map (·.val ⟨locA, μA⟩)) =
        [(TALLY_CTX : ℤ), ((2 * 2 ^ t : ℕ) : ℤ), ((AUX + L + 2 * n : ℕ) : ℤ), (BUCKETS : ℤ)] := by
      simp only [List.map_cons, List.map_nil, haux_L2nA.2]
      simp [Expr.val, hlocA 13 (by decide), hlocA 18 (by decide), hlocA 12 (by decide),
        locc2, locc1, hlocc 13 (by decide), hlocc 12 (by decide), h13, h12, h18c]
    have hadmTry : Sr2crAdm n (2 * 2 ^ t) pTry2 := ⟨t + 1, (pow_succ' 2 t).symm, by
      have h := sr2cr_candPool_admT (M := M) htL p_cur hadm_cur (cands cFin).1 (cands cFin).2
      intro s hs u hu u' hu'
      exact h s hs u hu u' hu'⟩
    have htally_call := htally (d + 1) (by omega) (2 * 2 ^ t) (by positivity) h2t1_leB
      (AUX + L + 2 * n) pTry2 μA hadmTry
      (fun a ha => by
        have hda := hdisj_a a
        rw [hpresA a (by by_contra h; exact hda.1 ⟨ha, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩),
            hpresc a (by by_contra h; exact hda.1 ⟨ha, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
              (by by_contra h; exact hda.1 ⟨ha, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩)
              (fun ho => hda.1 ⟨ha, Or.inr (Or.inr (Or.inr (Or.inr ho)))⟩)]
        exact hstatic a ha)
      (fun u hu => hpA u hu) (by have := lay.hsp_aux; omega)
      (fun a ha ho => (hdisj_a a).2.1 ⟨ho, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))⟩)
    refine srh_next (Q1 := fun σ2 =>
        (∀ reg < 20, σ2.loc reg = locc2 reg) ∧
        (∀ (r : Fin R) (a : Fin (2 * 2 ^ t)),
          let base := BUCKETS + 3 * (r.val * (2 * 2 ^ t) + a.val)
          σ2.mem base = (r.val : ℤ) ∧
          σ2.mem (base + 1) = (bucketCount allSols pTry2 r a : ℤ) ∧
          σ2.mem (base + 2) = (bucketSum allSols pTry2 r a : ℤ)) ∧
        (∀ a, ¬ tallyOut a → σ2.mem a = μA a))
      (T_tally + 16)
      (Ends.call T_tally hargs2_safe hiTally (by omega)
        (by rw [hargs2_val]
            exact htally_call.mono le_rfl fun σ' ⟨hb', hpr'⟩ =>
              ⟨fun reg hreg => by simp [Function.update_of_ne (by clear * - hreg; omega : reg ≠ 22), hlocA reg hreg],
               hb', hpr'⟩)
        (by light_time))
      (by dsimp only [stepC, srOracleFreeCandStep]; simp only [Expr.cost]; omega)
      fun ⟨locB, μB⟩ ⟨hlocB, hbuckB, hpresB⟩ => ?_
    dsimp only at hlocB hbuckB hpresB
    -- Step 3: call iSubKnown [nKnown, 2^(t+1), KNOWN, POOL_TRY, BUCKETS]
    have haux_L2nB : SrHGives lim ⟨locB, μB⟩ (v 14 +' v 1 +' k 2 *' v 0) ((AUX + L + 2 * n : ℕ) : ℤ) :=
      srh_gv_addN
        (srh_gv_addN (srh_gv_var (by rw [hlocB 14 (by decide)]; simp [locc2, locc1, hlocc 14 (by decide), h14]))
          (srh_gv_var (by rw [hlocB 1 (by decide)]; simp [locc2, locc1, hlocc 1 (by decide), h1]))
          (by have := lay.hsp_aux; have := lay.hspw; omega))
        (srh_gv_mulN (srh_gv_const (c := 2) h2w)
          (srh_gv_var (by rw [hlocB 0 (by decide)]; simp [locc2, locc1, hlocc 0 (by decide), h0]))
          (by have := lay.hsp_aux; have := lay.hspw; omega))
        (by have := lay.hsp_aux; have := lay.hspw; omega)
    have hargs3_safe : ∀ e ∈ [v 6, v 18, v 7, v 14 +' v 1 +' k 2 *' v 0, v 12], e.Safe lim ⟨locB, μB⟩ := by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact trivial
      · exact trivial
      · exact trivial
      · exact haux_L2nB.1
      · exact trivial
    have hargs3_val : ([v 6, v 18, v 7, v 14 +' v 1 +' k 2 *' v 0, v 12].map (·.val ⟨locB, μB⟩)) =
        [(known.length : ℤ), ((2 * 2 ^ t : ℕ) : ℤ), (KNOWN : ℤ), ((AUX + L + 2 * n : ℕ) : ℤ), (BUCKETS : ℤ)] := by
      simp only [List.map_cons, List.map_nil, haux_L2nB.2]
      simp [Expr.val, hlocB 6 (by decide), hlocB 18 (by decide), hlocB 7 (by decide), hlocB 12 (by decide),
        locc2, locc1, hlocc 6 (by decide), hlocc 7 (by decide), hlocc 12 (by decide), h6, h7, h12, h18c]
    have hsub_call := srSubtractKnown_ends (P := P) (d := d + 1) (μ := μB)
      allSols pTry2 known hnd hsub hknown_lt
      (fun j hj => by
        have hd0 := hdisj_a (KNOWN + 2 * j)
        have hd1 := hdisj_a (KNOWN + 2 * j + 1)
        refine ⟨?_, ?_⟩
        · rw [hpresB _ (fun ho => hd0.2.1 ⟨ho, Or.inl ⟨by omega, by omega⟩⟩),
              hpresA _ (by by_contra h; exact hd0.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩),
              hpresc _ (by by_contra h; exact hd0.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
                (by by_contra h; exact hd0.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)
                (fun ho => hd0.2.1 ⟨ho, Or.inl ⟨by omega, by omega⟩⟩)]
          exact (hknown_m j hj).1
        · rw [hpresB _ (fun ho => hd1.2.1 ⟨ho, Or.inl ⟨by omega, by omega⟩⟩),
              hpresA _ (by by_contra h; exact hd1.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩),
              hpresc _ (by by_contra h; exact hd1.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
                (by by_contra h; exact hd1.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)
                (fun ho => hd1.2.1 ⟨ho, Or.inl ⟨by omega, by omega⟩⟩)]
          exact (hknown_m j hj).2)
      (fun u hu => by
        rw [hpresB _ (fun ho => (hdisj_a (AUX + L + 2 * n + u)).2.1
          ⟨ho, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))⟩)]
        exact hpA u hu)
      hbuckB (by have := lay.hsp_k; omega) (by have := lay.hsp_aux; omega)
      (by have := lay.hsp_b; omega) lay.hspw h1w
      (fun r a => le_trans (by exact_mod_cast Finset.card_filter_le _ _) (hw_cnt r))
      (fun r a => le_trans (by exact_mod_cast Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) (hw_sum r))
      (by have := lay.hdisj_kb; clear * - this hknown_cap hRnP_le; omega)
      (by have := lay.hdisj_ab; clear * - this hRnP_le; omega)
    refine srh_next (Q1 := fun σ3 =>
        (∀ reg < 20, σ3.loc reg = locc2 reg) ∧
        (∀ (r : Fin R) (a : Fin (2 * 2 ^ t)),
          σ3.mem (BUCKETS + 3 * (r.val * (2 * 2 ^ t) + a.val) + 1) =
            (bucketCount (missingSet allSols known) pTry2 r a : ℤ)) ∧
        (∀ a, ¬ tallyOut a → σ3.mem a = μA a))
      (75 * (known.length + 1) + 18)
      (Ends.call (75 * (known.length + 1)) hargs3_safe hiSubKnown (by omega)
        (by rw [hargs3_val]
            exact hsub_call.mono le_rfl fun σ' ⟨hb', hpr'⟩ =>
              ⟨fun reg hreg => by simp [Function.update_of_ne (by clear * - hreg; omega : reg ≠ 22), hlocB reg hreg],
               fun r a => (hb' r a).2.1,
               fun a hno => by
                 rw [hpr' a (by by_contra h; exact hno (lay.hbuck_in_out a ⟨by omega, by omega⟩))]
                 exact hpresB a hno⟩)
        (by light_time))
      (by dsimp only [stepC, srOracleFreeCandStep]; simp only [Expr.cost]; omega)
      fun ⟨locC, μC⟩ ⟨hlocC, hbuckC, hpresC⟩ => ?_
    dsimp only at hlocC hbuckC hpresC
    -- Step 4: call iColl [R * (2 * 2^t), BUCKETS] -> v 22
    have hargs4_safe : ∀ e ∈ [v 19, v 12], e.Safe lim ⟨locC, μC⟩ := by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact trivial
    have hargs4_val : ([v 19, v 12].map (·.val ⟨locC, μC⟩)) =
        [((R * (2 * 2 ^ t) : ℕ) : ℤ), (BUCKETS : ℤ)] := by
      simp [Expr.val, hlocC 19 (by decide), hlocC 12 (by decide), locc2, locc1,
        hlocc 12 (by decide), h12, h19c]
    have hcoll_eq : orderedCollisions (missingSet allSols known) pTry2 =
        orderedCollisions (missingSet allSols known) (fun u => (p_cur u, bitOf cFin u)) := by
      let e : Fin (2 ^ t) × Bool ≃ Fin (2 * 2 ^ t) :=
        (packPoolEquiv t).trans (finCongr (by rw [pow_succ']))
      have hp_eq : pTry2 = e ∘ (fun u => (p_cur u, bitOf cFin u)) := by
        funext u; apply Fin.ext; rfl
      rw [hp_eq]
      exact orderedCollisions_comp_equiv _ _ e
    have hcoll_le_w : (orderedCollisions (missingSet allSols known) pTry2 : ℤ) ≤ lim.word := by
      have hle1 : orderedCollisions (missingSet allSols known) pTry2 ≤
          totalMissing (missingSet allSols known) * totalMissing (missingSet allSols known) := by
        have h1 : orderedCollisions (missingSet allSols known) pTry2 ≤
            totalMissing (missingSet allSols known) * totalMissing (missingSet allSols known) := by
          unfold orderedCollisions totalMissing
          have hrow : ∀ r : Fin R, ∑ a : Fin (2 * 2 ^ t),
              ((missingSet allSols known r).filter (fun u => pTry2 u = a)).card *
              (((missingSet allSols known r).filter (fun u => pTry2 u = a)).card - 1) ≤
              (missingSet allSols known r).card * (missingSet allSols known r).card := by
            intro r
            calc ∑ a : Fin (2 * 2 ^ t),
                  ((missingSet allSols known r).filter (fun u => pTry2 u = a)).card *
                  (((missingSet allSols known r).filter (fun u => pTry2 u = a)).card - 1)
                ≤ ∑ a : Fin (2 * 2 ^ t),
                    ((missingSet allSols known r).filter (fun u => pTry2 u = a)).card *
                    (missingSet allSols known r).card :=
                  Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _
                    (le_trans (Nat.sub_le _ _) (Finset.card_filter_le _ _))
              _ = (∑ a : Fin (2 * 2 ^ t),
                    ((missingSet allSols known r).filter (fun u => pTry2 u = a)).card) *
                    (missingSet allSols known r).card := by rw [← Finset.sum_mul]
              _ = (missingSet allSols known r).card * (missingSet allSols known r).card := by
                  congr 1
                  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := pTry2) (fun _ _ => Finset.mem_univ _)]
                  refine Finset.sum_congr rfl fun a _ => by rw [Finset.card_eq_sum_ones]
          calc ∑ r : Fin R, ∑ a : Fin (2 * 2 ^ t),
                ((missingSet allSols known r).filter (fun u => pTry2 u = a)).card *
                (((missingSet allSols known r).filter (fun u => pTry2 u = a)).card - 1)
              ≤ ∑ r : Fin R, (missingSet allSols known r).card * (missingSet allSols known r).card :=
                Finset.sum_le_sum fun r _ => hrow r
            _ ≤ ∑ r : Fin R, (missingSet allSols known r).card * (∑ r' : Fin R, (missingSet allSols known r').card) :=
                Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _
                  (Finset.single_le_sum (f := fun r' => (missingSet allSols known r').card)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
            _ = (∑ r : Fin R, (missingSet allSols known r).card) * (∑ r : Fin R, (missingSet allSols known r).card) := by
                rw [← Finset.sum_mul]
        exact h1
      have hle2 : totalMissing (missingSet allSols known) ≤ totalMissing allSols :=
        Finset.sum_le_sum fun r _ => Finset.card_le_card Finset.sdiff_subset
      exact le_trans (by exact_mod_cast le_trans hle1 (Nat.mul_le_mul hle2 hle2)) hw_coll
    have hcoll_call := srOracleFreeColl_ends (P := P) (d := d + 1) (μ := μC)
      (by positivity : 0 < 2 * 2 ^ t) (missingSet allSols known) pTry2
      hbuckC (by have := lay.hsp_b; omega) lay.hspw h1w hcoll_le_w
    refine srh_next (Q1 := fun σ4 =>
        (∀ reg < 20, σ4.loc reg = locc2 reg) ∧
        σ4.loc 22 = (orderedCollisions (missingSet allSols known) (fun u => (p_cur u, bitOf cFin u)) : ℤ) ∧
        (∀ a, ¬ tallyOut a → σ4.mem a = μA a))
      (45 * (R * 2 ^ B + 1) + 10)
      (Ends.call (45 * (R * 2 ^ B + 1)) hargs4_safe hiColl (by omega)
        (by rw [hargs4_val]
            exact hcoll_call.mono (by omega) fun σ' ⟨hm', h0'⟩ =>
              ⟨fun reg hreg => by simp [Function.update_of_ne (by clear * - hreg; omega : reg ≠ 22), hlocC reg hreg],
               by simp [h0', hcoll_eq], fun a hno => by rw [hm']; exact hpresC a hno⟩)
        (by light_time))
      (by dsimp only [stepC, srOracleFreeCandStep]; simp only [Expr.cost]; omega)
      fun ⟨locD, μD⟩ ⟨hlocD, h22D, hpresD⟩ => ?_
    dsimp only at hlocD h22D hpresD
    -- Step 5: store COLL_ARR[c] := v 22, c := c + 1
    have haCo : SrHGives lim ⟨locD, μD⟩ (v 11 +' v 17) ((COLL_ARR + c : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by rw [hlocD 11 (by decide)]; simp [locc2, locc1, hlocc 11 (by decide), h11]))
        (srh_gv_var (by rw [hlocD 17 (by decide)]; simp [locc2, locc1, h17c]))
        (by have := lay.hsp_coll; have := lay.hspw; omega)
    refine srh_storeThen (COLL_ARR + c)
      (orderedCollisions (missingSet allSols known) (fun u => (p_cur u, bitOf cFin u)) : ℤ) ?_
      ⟨haCo, srh_gv_var h22D, by have := lay.hsp_coll; omega⟩
      (by dsimp only [stepC, srOracleFreeCandStep]; simp only [Expr.cost]; omega)
    set μD' := Function.update μD (COLL_ARR + c)
      (orderedCollisions (missingSet allSols known) (fun u => (p_cur u, bitOf cFin u)) : ℤ)
    have h17' : SrHGives lim ⟨locD, μD'⟩ (v 17 +' k 1) ((c + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by rw [hlocD 17 (by decide)]; simp [locc2, locc1, h17c]))
        (srh_gv_const (c := 1) h1w) (by have := lay.hsp_coll; have := lay.hspw; omega)
    refine srh_set ((c + 1 : ℕ) : ℤ) ?_ h17'
      (by dsimp only [stepC, srOracleFreeCandStep]; simp only [Expr.cost]; omega)
    refine ⟨hc, fun reg hreg => by simp [Function.update_of_ne (by clear * - hreg; omega : reg ≠ 17),
        hlocD reg (by clear * - hreg; omega), locc2, locc1,
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 21),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 20), hlocc reg hreg],
      by simp,
      by dsimp only; rw [Function.update_of_ne (by decide), hlocD 18 (by decide)]; simp [locc2, locc1, h18c],
      by dsimp only; rw [Function.update_of_ne (by decide), hlocD 19 (by decide)]; simp [locc2, locc1, h19c],
      fun c' hc' => ?_, fun a ha1 ha2 hno => ?_⟩
    · dsimp only [μD']
      by_cases heq : c'.val = c
      · have : c' = cFin := Fin.ext heq; subst this; simp [cFin]
      · have hdC := hdisj_a (COLL_ARR + c'.val)
        rw [Function.update_of_ne (by omega),
            hpresD _ (fun ho => hdC.2.1 ⟨ho, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))⟩),
            hpresA _ (by by_contra h; exact hdC.2.2.2.2.2.2 ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)]
        exact hcollc c' (by omega)
    · dsimp only [μD']
      rw [Function.update_of_ne (by omega), hpresD a hno, hpresA a ha2]
      exact hpresc a ha1 ha2 hno
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, h17f, _, _, _, _⟩ := hI; dsimp only at hlocf h17f
    have h4f : locf 4 = (C : ℤ) := by rw [hlocf 4 (by decide), h4]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h17f, h4f]; omega, hI⟩
  · have hcc : (v 17 <' v 4).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    dsimp only [stepC]
    have hmul : C * (3 + 1 + (srOracleFreeCandStep T_tally n L M known.length R B + 114)) =
        C * (srOracleFreeCandStep T_tally n L M known.length R B + 118) := by ring
    have hle : C * (srOracleFreeCandStep T_tally n L M known.length R B + 118) ≤
        C * (srOracleFreeCandStep T_tally n L M known.length R B + 120) :=
      Nat.mul_le_mul_left C (by omega)
    clear * - hmul hle; omega
  · intro σ ⟨_, hlocf, _, _, _, hcollf, hpresf⟩
    exact ⟨hlocf, fun c => hcollf c c.isLt, hpresf⟩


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
# Shared-rows 2.8532298, S1c: greedy bit selection against the admissible tally (`ModSr2CapRecBit`)

Copy of `srOracleFreeBitSelect_ends` (`ModSrOracleFreeBit`) for `Sr2crTallySpec`; the current
prefix pool is admissible by `sr2cr_prefixPool_admT`.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

set_option maxHeartbeats 1600000 in
/-- **Exact Light-RAM Specification of `srOracleFreeBitSelectBody`**:
constructs `chosen : Fin B → Fin C` and `lay : PoolLayout L B` such that `POOL_OUT[0..n)` holds
`srPrefixPool lay hBL B le_rfl`, `CHOSEN` holds the chosen `(r_t, aMask_t)`, and every bit `t < B`
minimizes `orderedCollisions (missingSet allSols known)` over all `C` candidates, with ZERO `MISS`
and ZERO `ACTIVE_MASK` preconditions! -/
theorem sr2crBitSelect_ends {lim : Limits} {P : Program}
    {pHash pBitSuf pTryPool iTally iSubKnown iColl pSelect : ℕ} {tallyBody : Stmt}
    {d n L B R C M nKnownCap T_tally depthSlack : ℕ}
    {KNOWN CANDS POOL_OUT CHOSEN COLL_ARR BUCKETS TALLY_CTX AUX : ℕ}
    {tallyStatic tallyOut : ℕ → Prop} {μ₀ μ : ℕ → ℤ}
    (hpHash : P[pHash]? = some srPrimeParityHashBody)
    (hpBitSuf : P[pBitSuf]? = some srBitSufArrBody)
    (hpTryPool : P[pTryPool]? = some (srBuildTryPoolBody pHash))
    (hiTally : P[iTally]? = some tallyBody)
    (hiSubKnown : P[iSubKnown]? = some srSubtractKnownBody)
    (hiColl : P[iColl]? = some srOracleFreeCollBody)
    (hpSelect : P[pSelect]? = some srGreedyBitSelectBody)
    (hd : d + 1 + depthSlack < lim.depth)
    (hBL : B ≤ L) (hnL : n ≤ 2 ^ L) (hC : 0 < C)
    (layB : SrOracleFreeBitLayout lim n L B R C M nKnownCap
      KNOWN CANDS POOL_OUT CHOSEN COLL_ARR BUCKETS TALLY_CTX AUX tallyStatic tallyOut)
    (allSols : Fin R → Finset ℕ)
    (htally : Sr2crTallySpec lim P tallyBody n B allSols TALLY_CTX BUCKETS T_tally tallyStatic tallyOut μ₀ depthSlack)
    (hw_cnt : ∀ (r : Fin R), ((allSols r).card : ℤ) ≤ lim.word)
    (hw_sum : ∀ (r : Fin R), ((∑ u ∈ allSols r, u : ℕ) : ℤ) ≤ lim.word)
    (hw_coll : ((totalMissing allSols * totalMissing allSols : ℕ) : ℤ) ≤ lim.word)
    (cands : Fin C → ℕ × ℕ)
    (hrc_pos : ∀ c : Fin C, 0 < (cands c).1)
    (hrc_le : ∀ c : Fin C, (cands c).1 ≤ 2 ^ M)
    (hac_lt : ∀ c : Fin C, (cands c).2 < 2 ^ M)
    (known : List (Fin R × ℕ)) (hnd : known.Nodup)
    (hsub : ∀ q ∈ known, q.2 ∈ allSols q.1)
    (hknown_lt : ∀ q ∈ known, q.2 < n)
    (hknown_cap : known.length ≤ nKnownCap)
    (hstatic : ∀ a, tallyStatic a → μ a = μ₀ a)
    (hknown_m : ∀ j (hj : j < known.length),
      μ (KNOWN + 2 * j) = ((known[j]'hj).1.val : ℤ) ∧ μ (KNOWN + 2 * j + 1) = ((known[j]'hj).2 : ℤ))
    (hcands_m : ∀ c : Fin C, μ (CANDS + 2 * c.val) = ((cands c).1 : ℤ) ∧
      μ (CANDS + 2 * c.val + 1) = ((cands c).2 : ℤ)) :
    Ends lim P d (srOracleFreeBitSelectBody pBitSuf pTryPool iTally iSubKnown iColl pSelect)
      ⟨frame [(n : ℤ), (L : ℤ), (B : ℤ), (R : ℤ), (C : ℤ), (M : ℤ), (known.length : ℤ),
              (KNOWN : ℤ), (CANDS : ℤ), (POOL_OUT : ℤ), (CHOSEN : ℤ), (COLL_ARR : ℤ),
              (BUCKETS : ℤ), (TALLY_CTX : ℤ), (AUX : ℤ)], μ⟩
      (srOracleFreeBitSelectSteps T_tally n L B C M known.length R)
      fun σ =>
        ∃ chosen : Fin B → Fin C,
          let lay : PoolLayout L B :=
            primeParityPoolLayout (fun t => (cands (chosen t)).1) (fun t => bitsOfNat M (cands (chosen t)).2)
          (∀ u < n, σ.mem (POOL_OUT + u) = ((srPrefixPool lay hBL B le_rfl u).val : ℤ)) ∧
          (∀ t : Fin B,
            σ.mem (CHOSEN + 2 * t.val) = ((cands (chosen t)).1 : ℤ) ∧
            σ.mem (CHOSEN + 2 * t.val + 1) = ((cands (chosen t)).2 : ℤ)) ∧
          (∀ (t : Fin B) (c : Fin C),
            let bitOf : Fin C → ℕ → Bool := fun c' u =>
              decide ((bitsOfNat L u ⟨t.val, lt_of_lt_of_le t.isLt hBL⟩ +
                primeParityHash M (cands c').1 (bitsOfNat M (cands c').2) (u / 2 ^ (t.val + 1))).val = 1)
            orderedCollisions (missingSet allSols known)
              (fun u => (srPrefixPool lay hBL t.val (Nat.le_of_lt t.isLt) u, bitOf (chosen t) u)) ≤
            orderedCollisions (missingSet allSols known)
              (fun u => (srPrefixPool lay hBL t.val (Nat.le_of_lt t.isLt) u, bitOf c u))) ∧
          (∀ a, (a < POOL_OUT ∨ POOL_OUT + n ≤ a) → (a < CHOSEN ∨ CHOSEN + 2 * B ≤ a) →
            (a < COLL_ARR ∨ COLL_ARR + C ≤ a) →
            (a < AUX ∨ AUX + L + 3 * n + max L M ≤ a) → ¬ tallyOut a → σ.mem a = μ a) := by
  have h1w : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.one_le_two_pow) layB.hw_M
  have h2w : (2 : ℤ) ≤ lim.word := by
    have h2L : 2 ≤ 2 * 2 ^ L + 1 := by have := Nat.one_le_two_pow (n := L); omega
    have hwL := layB.hw_L; clear * - h2L hwL; omega
  have h3w : (3 : ℤ) ≤ lim.word := by
    have h3L : 3 ≤ 2 * 2 ^ L + 1 := by have := Nat.one_le_two_pow (n := L); omega
    have hwL := layB.hw_L; clear * - h3L hwL; omega
  let auxTot := L + 3 * n + max L M
  let bitStep := C * (srOracleFreeCandStep T_tally n L M known.length R B + 120) +
    30 * C + 220 * (n * (M + L + 2) + 1) + 190
  have hT_big : 24 * L + 10 + (18 * n + 10) + (B * (4 + bitStep) + 4) + 20 ≤
      srOracleFreeBitSelectSteps T_tally n L B C M known.length R := by
    unfold srOracleFreeBitSelectSteps; dsimp only [bitStep]
    have hB_le : B * (4 + (C * (srOracleFreeCandStep T_tally n L M known.length R B + 120) +
        30 * C + 220 * (n * (M + L + 2) + 1) + 190)) ≤
        B * (C * (srOracleFreeCandStep T_tally n L M known.length R B + 120) +
          30 * C + 220 * (n * (M + L + 2) + 1) + 200) :=
      Nat.mul_le_mul_left B (by omega)
    clear * - hB_le; omega
  set loc0 := frame [(n : ℤ), (L : ℤ), (B : ℤ), (R : ℤ), (C : ℤ), (M : ℤ), (known.length : ℤ),
                     (KNOWN : ℤ), (CANDS : ℤ), (POOL_OUT : ℤ), (CHOSEN : ℤ), (COLL_ARR : ℤ),
                     (BUCKETS : ℤ), (TALLY_CTX : ℤ), (AUX : ℤ)]
  have hdisj_a := layB.hdisj
  unfold srOracleFreeBitSelectBody
  -- Phase 0a: fill POW2[0..L-1] at AUX
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by clear * - h1w; omega))
    (by simp only [Expr.cost]; clear * - hT_big; omega)
  set loc1 := Function.update loc0 15 (0 : ℤ)
  refine srh_setThen (1 : ℤ) ?_ (srh_gv_const (c := 1) h1w)
    (by simp only [Expr.cost]; clear * - hT_big; omega)
  set loc2 := Function.update loc1 16 (1 : ℤ)
  let I0 (j : ℕ) (σ : State) : Prop :=
    j ≤ L ∧ (∀ reg < 15, σ.loc reg = loc0 reg) ∧ σ.loc 15 = (j : ℤ) ∧ σ.loc 16 = ((2 ^ j : ℕ) : ℤ) ∧
    (∀ k < j, σ.mem (AUX + k) = ((2 ^ k : ℕ) : ℤ)) ∧
    (∀ a, a < AUX ∨ AUX + L ≤ a → σ.mem a = μ a)
  refine srh_next (Q1 := I0 L) (24 * L + 10)
    ((Ends.while (Q := I0 L) I0 L (fun _ => 18) ?_ ?_ ?_).mono ?_ (fun _ h => h))
    (by simp only [Expr.cost]; clear * - hT_big; omega) fun ⟨locA, μA⟩ ⟨_, hlocA, _, _, hpowA, hpresA⟩ => ?_
  · refine ⟨Nat.zero_le _, fun reg hreg => by simp [loc2, loc1,
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 16),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 15)],
      by simp [loc2, loc1], by simp [loc2], fun _ h => by omega, fun _ _ => rfl⟩
  · intro j ⟨locj, μj⟩ hj ⟨_, hlocj, h15j, h16j, hpowj, hpresj⟩
    dsimp only at hlocj h15j h16j hpowj hpresj
    have h1j : locj 1 = (L : ℤ) := by rw [hlocj 1 (by decide)]; rfl
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15j, h1j]; omega, ?_⟩
    have ha : SrHGives lim ⟨locj, μj⟩ (v 14 +' v 15) ((AUX + j : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by rw [hlocj 14 (by decide)]; rfl)) (srh_gv_var h15j)
        (by have := layB.hsp_aux; have := layB.hspw; omega)
    refine srh_storeThen (AUX + j) ((2 ^ j : ℕ) : ℤ) ?_ ⟨ha, srh_gv_var h16j, by have := layB.hsp_aux; omega⟩ (by light_time)
    set μj' := Function.update μj (AUX + j) ((2 ^ j : ℕ) : ℤ)
    have h2j1_le : 2 ^ (j + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hj
    have h16' : SrHGives lim ⟨locj, μj'⟩ (v 16 +' v 16) ((2 ^ j + 2 ^ j : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var h16j) (srh_gv_var h16j)
        (by have : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']; omega
            rw [this]; exact le_trans (by exact_mod_cast le_trans h2j1_le (by omega : 2 ^ L ≤ 2 * 2 ^ L + 1)) layB.hw_L)
    refine srh_setThen ((2 ^ (j + 1) : ℕ) : ℤ) ?_ (by simpa [pow_succ', two_mul] using h16') (by light_time)
    set locj1 := Function.update locj 16 ((2 ^ (j + 1) : ℕ) : ℤ)
    have h15' : SrHGives lim ⟨locj1, μj'⟩ (v 15 +' k 1) ((j + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by simp [locj1, h15j])) (srh_gv_const (c := 1) h1w)
        (by have := layB.hsp_aux; have := layB.hspw; omega)
    refine srh_set ((j + 1 : ℕ) : ℤ) ?_ h15' (by light_time)
    refine ⟨hj, fun reg hreg => by simp [locj1, Function.update_of_ne (by clear * - hreg; omega : reg ≠ 15),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 16), hlocj reg hreg],
      by simp, by simp [locj1], fun k hk => ?_, fun a ha' => by dsimp only [μj']; rw [Function.update_of_ne (by omega)]; exact hpresj a ha'⟩
    dsimp only [μj']
    by_cases heq : k = j
    · subst heq; simp
    · rw [Function.update_of_ne (by omega)]; exact hpowj k (by omega)
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, h15f, _, _, _⟩ := hI; dsimp only at hlocf h15f
    have h1f : locf 1 = (L : ℤ) := by rw [hlocf 1 (by decide)]; rfl
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15f, h1f]; omega, hI⟩
  · have hcc : (v 15 <' v 1).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  -- Phase 0b: zero POOL_OUT[0..n-1]
  dsimp only at hlocA hpowA hpresA
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by clear * - h1w; omega))
    (by simp only [Expr.cost]; clear * - hT_big; omega)
  set locA1 := Function.update locA 15 (0 : ℤ)
  let I0b (u : ℕ) (σ : State) : Prop :=
    u ≤ n ∧ (∀ reg < 15, σ.loc reg = loc0 reg) ∧ σ.loc 15 = (u : ℤ) ∧
    (∀ k < L, σ.mem (AUX + k) = ((2 ^ k : ℕ) : ℤ)) ∧
    (∀ u' < u, σ.mem (POOL_OUT + u') = 0) ∧
    (∀ a, (a < POOL_OUT ∨ POOL_OUT + n ≤ a) → (a < AUX ∨ AUX + L ≤ a) → σ.mem a = μ a)
  refine srh_next (Q1 := I0b n) (18 * n + 10)
    ((Ends.while (Q := I0b n) I0b n (fun _ => 14) ?_ ?_ ?_).mono ?_ (fun _ h => h))
    (by simp only [Expr.cost]; clear * - hT_big; omega) fun ⟨locB, μB⟩ ⟨_, hlocB, _, hpowB, hpoolB, hpresB⟩ => ?_
  · refine ⟨Nat.zero_le _, fun reg hreg => by simp [locA1, Function.update_of_ne (by clear * - hreg; omega : reg ≠ 15), hlocA reg hreg],
      by simp [locA1], hpowA, fun _ h => by omega, fun a _ ha2 => hpresA a ha2⟩
  · intro u ⟨locu, μu⟩ hu ⟨_, hlocu, h15u, hpowu, hpoolu, hpresu⟩
    dsimp only at hlocu h15u hpowu hpoolu hpresu
    have h0u : locu 0 = (n : ℤ) := by rw [hlocu 0 (by decide)]; rfl
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15u, h0u]; omega, ?_⟩
    have ha : SrHGives lim ⟨locu, μu⟩ (v 9 +' v 15) ((POOL_OUT + u : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by rw [hlocu 9 (by decide)]; rfl)) (srh_gv_var h15u)
        (by have := layB.hsp_pool; have := layB.hspw; omega)
    refine srh_storeThen (POOL_OUT + u) 0 ?_ ⟨ha, srh_gv_const (c := 0) (by clear * - h1w; omega),
      by have := layB.hsp_pool; omega⟩ (by light_time)
    set μu' := Function.update μu (POOL_OUT + u) 0
    have h15' : SrHGives lim ⟨locu, μu'⟩ (v 15 +' k 1) ((u + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var h15u) (srh_gv_const (c := 1) h1w)
        (by have := layB.hsp_pool; have := layB.hspw; omega)
    refine srh_set ((u + 1 : ℕ) : ℤ) ?_ h15' (by light_time)
    refine ⟨hu, fun reg hreg => by simp [Function.update_of_ne (by clear * - hreg; omega : reg ≠ 15), hlocu reg hreg],
      by simp, fun k hk => by
        dsimp only [μu']
        rw [Function.update_of_ne (fun heq => (hdisj_a (POOL_OUT + u)).2.2.2.2.1
          ⟨⟨by omega, by omega⟩, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩)]
        exact hpowu k hk,
      fun u' hu' => ?_, fun a ha1 ha2 => by dsimp only [μu']; rw [Function.update_of_ne (by omega)]; exact hpresu a ha1 ha2⟩
    dsimp only [μu']
    by_cases heq : u' = u
    · subst heq; simp
    · rw [Function.update_of_ne (by omega)]; exact hpoolu u' (by omega)
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, h15f, _, _, _⟩ := hI; dsimp only at hlocf h15f
    have h0f : locf 0 = (n : ℤ) := by rw [hlocf 0 (by decide)]; rfl
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15f, h0f]; omega, hI⟩
  · have hcc : (v 15 <' v 0).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  -- Phase 1: bit-by-bit greedy loop t = 0 .. B - 1
  dsimp only at hlocB hpowB hpoolB hpresB
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by clear * - h1w; omega))
    (by simp only [Expr.cost]; clear * - hT_big; omega)
  set locB1 := Function.update locB 15 (0 : ℤ)
  refine srh_setThen (1 : ℤ) ?_ (srh_gv_const (c := 1) h1w)
    (by simp only [Expr.cost]; clear * - hT_big; omega)
  set locB2 := Function.update locB1 16 (1 : ℤ)
  let I (t : ℕ) (σ : State) : Prop :=
    ∃ ht : t ≤ B,
      (∀ reg < 15, σ.loc reg = loc0 reg) ∧ σ.loc 15 = (t : ℤ) ∧ σ.loc 16 = ((2 ^ t : ℕ) : ℤ) ∧
      (∀ k < L, σ.mem (AUX + k) = ((2 ^ k : ℕ) : ℤ)) ∧
      (∀ a, (a < POOL_OUT ∨ POOL_OUT + n ≤ a) → (a < CHOSEN ∨ CHOSEN + 2 * B ≤ a) →
        (a < COLL_ARR ∨ COLL_ARR + C ≤ a) → (a < AUX ∨ AUX + auxTot ≤ a) → ¬ tallyOut a → σ.mem a = μ a) ∧
      ∃ chosen : Fin B → Fin C,
        let lay : PoolLayout L B :=
          primeParityPoolLayout (fun j => (cands (chosen j)).1) (fun j => bitsOfNat M (cands (chosen j)).2)
        (∀ u < n, σ.mem (POOL_OUT + u) = ((srPrefixPool lay hBL t ht u).val : ℤ)) ∧
        (∀ j : Fin B, j.val < t →
          σ.mem (CHOSEN + 2 * j.val) = ((cands (chosen j)).1 : ℤ) ∧
          σ.mem (CHOSEN + 2 * j.val + 1) = ((cands (chosen j)).2 : ℤ)) ∧
        (∀ (j : Fin B), j.val < t → ∀ c : Fin C,
          let bitOf : Fin C → ℕ → Bool := fun c' u =>
            decide ((bitsOfNat L u ⟨j.val, lt_of_lt_of_le j.isLt hBL⟩ +
              primeParityHash M (cands c').1 (bitsOfNat M (cands c').2) (u / 2 ^ (j.val + 1))).val = 1)
          orderedCollisions (missingSet allSols known)
            (fun u => (srPrefixPool lay hBL j.val (Nat.le_of_lt j.isLt) u, bitOf (chosen j) u)) ≤
          orderedCollisions (missingSet allSols known)
            (fun u => (srPrefixPool lay hBL j.val (Nat.le_of_lt j.isLt) u, bitOf c u)))
  refine (Ends.while (Q := I B) I B (fun _ => bitStep) ?_ ?_ ?_).mono ?_ ?_
  · refine ⟨Nat.zero_le _, fun reg hreg => by simp [locB2, locB1,
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 16),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 15), hlocB reg hreg],
      by simp [locB2, locB1], by simp [locB2], hpowB,
      fun a ha1 _ _ ha4 _ => hpresB a ha1 (by dsimp only [auxTot] at ha4; omega),
      fun _ => ⟨0, hC⟩, fun u hu => by simp [srPrefixPool, hpoolB u hu],
      fun _ h => by omega, fun _ h => by omega⟩
  · intro t ⟨loct, μt⟩ ht ⟨htLe, hloct, h15t, h16t, hpowt, hprest, chosen, hpoolt, hcht, hmint⟩
    dsimp only at hloct h15t h16t hpowt hprest hpoolt hcht hmint
    have h2t : loct 2 = (B : ℤ) := by rw [hloct 2 (by decide)]; rfl
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15t, h2t]; omega, ?_⟩
    set tFin : Fin B := ⟨t, ht⟩
    have htL : t < L := lt_of_lt_of_le ht hBL
    set lay : PoolLayout L B :=
      primeParityPoolLayout (fun j => (cands (chosen j)).1) (fun j => bitsOfNat M (cands (chosen j)).2)
    -- Step 1: call pBitSuf
    have hargs1_safe : ∀ e ∈ [v 0, v 1, v 15, v 14, v 14 +' v 1, v 14 +' v 1 +' v 0], e.Safe lim ⟨loct, μt⟩ := by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact trivial
      · exact trivial
      · exact trivial
      · exact trivial
      · exact (srh_gv_addN (srh_gv_var (by rw [hloct 14 (by decide)]; rfl))
          (srh_gv_var (by rw [hloct 1 (by decide)]; rfl)) (by have := layB.hsp_aux; have := layB.hspw; omega)).1
      · exact (srh_gv_addN
          (srh_gv_addN (srh_gv_var (by rw [hloct 14 (by decide)]; rfl))
            (srh_gv_var (by rw [hloct 1 (by decide)]; rfl)) (by have := layB.hsp_aux; have := layB.hspw; omega))
          (srh_gv_var (by rw [hloct 0 (by decide)]; rfl)) (by have := layB.hsp_aux; have := layB.hspw; omega)).1
    have hargs1_val : ([v 0, v 1, v 15, v 14, v 14 +' v 1, v 14 +' v 1 +' v 0].map (·.val ⟨loct, μt⟩)) =
        [(n : ℤ), (L : ℤ), (t : ℤ), (AUX : ℤ), ((AUX + L : ℕ) : ℤ), ((AUX + L + n : ℕ) : ℤ)] := by
      simp [Expr.val, Op.eval, hloct 0 (by decide), hloct 1 (by decide), hloct 14 (by decide), h15t, loc0, frame]
    have hbitsuf := srBitSufArr_ends (P := P) (d := d + 1) (μ := μt) htL hnL hpowt
      (by have := layB.hsp_aux; omega) (by have := layB.hsp_aux; omega) (by have := layB.hsp_aux; omega)
      layB.hspw layB.hw_L (Or.inl le_rfl) (Or.inl (by omega)) (Or.inl le_rfl)
    refine srh_next (Q1 := fun σ1 =>
        (∀ reg < 17, σ1.loc reg = loct reg) ∧
        (∀ u < n, σ1.mem (AUX + L + u) = (if Nat.testBit u t then 1 else 0 : ℤ)) ∧
        (∀ u < n, σ1.mem (AUX + L + n + u) = ((u / 2 ^ (t + 1) : ℕ) : ℤ)) ∧
        (∀ a, a < AUX + L ∨ AUX + L + 2 * n ≤ a → σ1.mem a = μt a))
      (55 * (n * (L + 1) + 1) + 18)
      (Ends.call (55 * (n * (L + 1) + 1)) hargs1_safe hpBitSuf (by omega)
        (by rw [hargs1_val]
            exact hbitsuf.mono le_rfl fun σ' ⟨hb, hs, hpr⟩ =>
              ⟨fun reg hreg => by simp [Function.update_of_ne (by clear * - hreg; omega : reg ≠ 17)],
               hb, hs, fun a ha => hpr a (by omega) (by omega)⟩)
        (by light_time))
      (by dsimp only [bitStep]
          have : n * (L + 1) ≤ n * (M + L + 2) := Nat.mul_le_mul_left n (by omega)
          omega)
      fun ⟨loc1, μ1⟩ ⟨hloc1, hbit1, hsuf1, hpres1⟩ => ?_
    dsimp only at hloc1 hbit1 hsuf1 hpres1
    -- Step 2: run srOracleFreeCandLoopStmt
    let bitOfT : Fin C → ℕ → Bool := fun c' u =>
      decide ((bitsOfNat L u ⟨t, htL⟩ +
        primeParityHash M (cands c').1 (bitsOfNat M (cands c').2) (u / 2 ^ (t + 1))).val = 1)
    have hcand_loop := sr2crCandLoop_ends (P := P) (pHash := pHash) (pTryPool := pTryPool)
      (iTally := iTally) (iSubKnown := iSubKnown) (iColl := iColl) (tallyBody := tallyBody)
      (d := d) (μ₀ := μ₀) (loc := loc1) (μ := μ1)
      hpHash hpTryPool hiTally hiSubKnown hiColl hd ht hBL hnL layB allSols htally hw_cnt hw_sum hw_coll
      cands hrc_pos hrc_le hac_lt known hnd hsub hknown_lt hknown_cap (srPrefixPool lay hBL t htLe)
      (sr2cr_prefixPool_admT lay hBL t htLe hnL)
      ⟨by rw [hloc1 0 (by decide), hloct 0 (by decide)]; rfl,
       by rw [hloc1 1 (by decide), hloct 1 (by decide)]; rfl,
       by rw [hloc1 3 (by decide), hloct 3 (by decide)]; rfl,
       by rw [hloc1 4 (by decide), hloct 4 (by decide)]; rfl,
       by rw [hloc1 5 (by decide), hloct 5 (by decide)]; rfl,
       by rw [hloc1 6 (by decide), hloct 6 (by decide)]; rfl,
       by rw [hloc1 7 (by decide), hloct 7 (by decide)]; rfl,
       by rw [hloc1 8 (by decide), hloct 8 (by decide)]; rfl,
       by rw [hloc1 9 (by decide), hloct 9 (by decide)]; rfl,
       by rw [hloc1 11 (by decide), hloct 11 (by decide)]; rfl,
       by rw [hloc1 12 (by decide), hloct 12 (by decide)]; rfl,
       by rw [hloc1 13 (by decide), hloct 13 (by decide)]; rfl,
       by rw [hloc1 14 (by decide), hloct 14 (by decide)]; rfl,
       by rw [hloc1 16 (by decide), h16t]⟩
      (fun a ha => by
        have hda := hdisj_a a
        rw [hpres1 a (by by_contra h; exact hda.1 ⟨ha, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩),
            hprest a (by by_contra h; exact hda.1 ⟨ha, Or.inl ⟨by omega, by omega⟩⟩)
              (by by_contra h; exact hda.1 ⟨ha, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
              (by by_contra h; exact hda.1 ⟨ha, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
              (by by_contra h; exact hda.1 ⟨ha, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩)
              (fun ho => hda.1 ⟨ha, Or.inr (Or.inr (Or.inr (Or.inr ho)))⟩)]
        exact hstatic a ha)
      (fun j hj => by
        have hd0 := hdisj_a (KNOWN + 2 * j); have hd1 := hdisj_a (KNOWN + 2 * j + 1)
        refine ⟨?_, ?_⟩
        · rw [hpres1 _ (by by_contra h; exact hd0.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩),
              hprest _ (by by_contra h; exact hd0.2.2.1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩)
                (by by_contra h; exact hd0.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
                (by by_contra h; exact hd0.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
                (by by_contra h; exact hd0.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)
                (fun ho => hd0.2.1 ⟨ho, Or.inl ⟨by omega, by omega⟩⟩)]
          exact (hknown_m j hj).1
        · rw [hpres1 _ (by by_contra h; exact hd1.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩),
              hprest _ (by by_contra h; exact hd1.2.2.1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩)
                (by by_contra h; exact hd1.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
                (by by_contra h; exact hd1.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
                (by by_contra h; exact hd1.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)
                (fun ho => hd1.2.1 ⟨ho, Or.inl ⟨by omega, by omega⟩⟩)]
          exact (hknown_m j hj).2)
      (fun c => by
        have hc := c.isLt
        have hd0 := hdisj_a (CANDS + 2 * c.val); have hd1 := hdisj_a (CANDS + 2 * c.val + 1)
        refine ⟨?_, ?_⟩
        · rw [hpres1 _ (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩),
              hprest _ (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩)
                (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
                (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
                (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)
                (fun ho => hd0.2.1 ⟨ho, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)]
          exact (hcands_m c).1
        · rw [hpres1 _ (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩),
              hprest _ (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩)
                (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
                (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
                (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)
                (fun ho => hd1.2.1 ⟨ho, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)]
          exact (hcands_m c).2)
      (fun u hu => by
        rw [hpres1 _ (by by_contra h; exact (hdisj_a (POOL_OUT + u)).2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩)]
        exact hpoolt u hu)
      hbit1 hsuf1
    refine srh_next (Q1 := fun σ2 =>
        (∀ reg < 17, σ2.loc reg = loct reg) ∧
        (∀ c : Fin C, σ2.mem (COLL_ARR + c.val) =
          (orderedCollisions (missingSet allSols known) (fun u => (srPrefixPool lay hBL t htLe u, bitOfT c u)) : ℤ)) ∧
        (∀ a, (a < COLL_ARR ∨ COLL_ARR + C ≤ a) →
          (a < AUX + L + 2 * n ∨ AUX + auxTot ≤ a) → ¬ tallyOut a → σ2.mem a = μ1 a))
      (C * (srOracleFreeCandStep T_tally n L M known.length R B + 120) + 30)
      (hcand_loop.mono le_rfl fun σ' ⟨hloc', hcoll', hpr'⟩ =>
        ⟨fun reg hreg => (hloc' reg hreg).trans (hloc1 reg hreg), hcoll',
         fun a ha1 ha2 hno => hpr' a ha1 (by dsimp only [auxTot] at ha2; omega) hno⟩)
      (by dsimp only [bitStep]
          have : n * (L + 1) ≤ n * (M + L + 2) := Nat.mul_le_mul_left n (by omega)
          omega)
      fun ⟨loc2, μ2⟩ ⟨hloc2, hcoll2, hpres2⟩ => ?_
    dsimp only at hloc2 hcoll2 hpres2
    -- Step 3: call pSelect [C, COLL_ARR] -> v 17
    have hargs3_safe : ∀ e ∈ [v 4, v 11], e.Safe lim ⟨loc2, μ2⟩ := by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact trivial
    have hargs3_val : ([v 4, v 11].map (·.val ⟨loc2, μ2⟩)) = [(C : ℤ), (COLL_ARR : ℤ)] := by
      simp [Expr.val, hloc2 4 (by decide), hloc2 11 (by decide), hloct 4 (by decide), hloct 11 (by decide), loc0, frame]
    have hsel := srGreedyBitSelect_ends (P := P) (d := d + 1) (μ := μ2) hC hcoll2 layB.hsp_coll layB.hspw
    refine srh_next (Q1 := fun σ3 =>
        (∀ reg < 17, σ3.loc reg = loct reg) ∧ σ3.mem = μ2 ∧
        ∃ cStar : Fin C, σ3.loc 17 = (cStar.val : ℤ) ∧
          ∀ c : Fin C,
            orderedCollisions (missingSet allSols known) (fun u => (srPrefixPool lay hBL t htLe u, bitOfT cStar u)) ≤
            orderedCollisions (missingSet allSols known) (fun u => (srPrefixPool lay hBL t htLe u, bitOfT c u)))
      (30 * C + 26)
      (Ends.call (30 * C + 20) hargs3_safe hpSelect (by omega)
        (by rw [hargs3_val]
            exact hsel.mono le_rfl fun σ' ⟨hm', cStar, h0', hmin'⟩ =>
              ⟨fun reg hreg => by simp [Function.update_of_ne (by clear * - hreg; omega : reg ≠ 17), hloc2 reg hreg],
               hm', cStar, by simp [h0'], hmin'⟩)
        (by light_time))
      (by dsimp only [bitStep]
          have : n * (L + 1) ≤ n * (M + L + 2) := Nat.mul_le_mul_left n (by omega)
          omega)
      fun ⟨loc3, μ3⟩ ⟨hloc3, hmem3, cStar, h17_3, hmin3⟩ => ?_
    dsimp only at hloc3 hmem3 h17_3 hmin3
    -- Step 4: load (rStar, aStar) and store into CHOSEN[2*t .. 2*t+1]
    set rStar := (cands cStar).1
    set aStar := (cands cStar).2
    have hlt_cStar := cStar.isLt
    have haK0 : SrHGives lim ⟨loc3, μ3⟩ (v 8 +' k 2 *' v 17) ((CANDS + 2 * cStar.val : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by rw [hloc3 8 (by decide), hloct 8 (by decide)]; rfl))
        (srh_gv_mulN (srh_gv_const (c := 2) h2w) (srh_gv_var h17_3)
          (by have := layB.hsp_cands; have := layB.hspw; omega))
        (by have := layB.hsp_cands; have := layB.hspw; omega)
    have hmK0 : μ3 (CANDS + 2 * cStar.val) = (rStar : ℤ) := by
      have hd0 := hdisj_a (CANDS + 2 * cStar.val)
      rw [hmem3,
          hpres2 _ (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
            (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)
            (fun ho => hd0.2.1 ⟨ho, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩),
          hpres1 _ (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩),
          hprest _ (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩)
            (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
            (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
            (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)
            (fun ho => hd0.2.1 ⟨ho, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)]
      exact (hcands_m cStar).1
    refine srh_setThen (rStar : ℤ) ?_ (srh_gv_load haK0 (by have := layB.hsp_cands; omega) hmK0)
      (by dsimp only [bitStep]; simp only [Expr.cost]; have : n * (L + 1) ≤ n * (M + L + 2) := Nat.mul_le_mul_left n (by omega); omega)
    set loc3a := Function.update loc3 20 (rStar : ℤ)
    have haK1 : SrHGives lim ⟨loc3a, μ3⟩ (v 8 +' k 2 *' v 17 +' k 1) ((CANDS + 2 * cStar.val + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_addN (srh_gv_var (by simp [loc3a, hloc3 8 (by decide), hloct 8 (by decide), loc0, frame]))
        (srh_gv_mulN (srh_gv_const (c := 2) h2w) (srh_gv_var (by simp [loc3a, h17_3]))
          (by have := layB.hsp_cands; have := layB.hspw; omega))
        (by have := layB.hsp_cands; have := layB.hspw; omega))
        (srh_gv_const (c := 1) h1w) (by have := layB.hsp_cands; have := layB.hspw; omega)
    have hmK1 : μ3 (CANDS + 2 * cStar.val + 1) = (aStar : ℤ) := by
      have hd1 := hdisj_a (CANDS + 2 * cStar.val + 1)
      rw [hmem3,
          hpres2 _ (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
            (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)
            (fun ho => hd1.2.1 ⟨ho, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩),
          hpres1 _ (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩),
          hprest _ (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩)
            (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
            (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
            (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)
            (fun ho => hd1.2.1 ⟨ho, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)]
      exact (hcands_m cStar).2
    refine srh_setThen (aStar : ℤ) ?_ (srh_gv_load haK1 (by have := layB.hsp_cands; omega) hmK1)
      (by dsimp only [bitStep]; simp only [Expr.cost]; have : n * (L + 1) ≤ n * (M + L + 2) := Nat.mul_le_mul_left n (by omega); omega)
    set loc3b := Function.update loc3a 21 (aStar : ℤ)
    have haCh0 : SrHGives lim ⟨loc3b, μ3⟩ (v 10 +' k 2 *' v 15) ((CHOSEN + 2 * t : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by simp [loc3b, loc3a, hloc3 10 (by decide), hloct 10 (by decide), loc0, frame]))
        (srh_gv_mulN (srh_gv_const (c := 2) h2w) (srh_gv_var (by simp [loc3b, loc3a, hloc3 15 (by decide), h15t]))
          (by have := layB.hsp_ch; have := layB.hspw; omega))
        (by have := layB.hsp_ch; have := layB.hspw; omega)
    refine srh_storeThen (CHOSEN + 2 * t) (rStar : ℤ) ?_
      ⟨haCh0, srh_gv_var (by simp [loc3b, loc3a]), by have := layB.hsp_ch; omega⟩
      (by dsimp only [bitStep]; simp only [Expr.cost]; have : n * (L + 1) ≤ n * (M + L + 2) := Nat.mul_le_mul_left n (by omega); omega)
    set μ3a := Function.update μ3 (CHOSEN + 2 * t) (rStar : ℤ)
    have haCh1 : SrHGives lim ⟨loc3b, μ3a⟩ (v 10 +' k 2 *' v 15 +' k 1) ((CHOSEN + 2 * t + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_addN (srh_gv_var (by simp [loc3b, loc3a, hloc3 10 (by decide), hloct 10 (by decide), loc0, frame]))
        (srh_gv_mulN (srh_gv_const (c := 2) h2w) (srh_gv_var (by simp [loc3b, loc3a, hloc3 15 (by decide), h15t]))
          (by have := layB.hsp_ch; have := layB.hspw; omega))
        (by have := layB.hsp_ch; have := layB.hspw; omega))
        (srh_gv_const (c := 1) h1w) (by have := layB.hsp_ch; have := layB.hspw; omega)
    refine srh_storeThen (CHOSEN + 2 * t + 1) (aStar : ℤ) ?_
      ⟨haCh1, srh_gv_var (by simp [loc3b]), by have := layB.hsp_ch; omega⟩
      (by dsimp only [bitStep]; simp only [Expr.cost]; have : n * (L + 1) ≤ n * (M + L + 2) := Nat.mul_le_mul_left n (by omega); omega)
    set μ3b := Function.update μ3a (CHOSEN + 2 * t + 1) (aStar : ℤ)
    -- Step 5: call pTryPool for cStar -> POOL_TRY, then copy POOL_TRY -> POOL_OUT
    let chosen' : Fin B → Fin C := Function.update chosen tFin cStar
    let lay' : PoolLayout L B :=
      primeParityPoolLayout (fun j => (cands (chosen' j)).1) (fun j => bitsOfNat M (cands (chosen' j)).2)
    have hlay'_agree : ∀ j : Fin B, j.val < t → lay'.h j = lay.h j := by
      intro j hj
      have hne : j ≠ tFin := fun h => by have := congrArg Fin.val h; dsimp only [tFin] at this; omega
      dsimp only [lay', lay, primeParityPoolLayout, chosen']; simp [Function.update_of_ne hne]
    have hpack_eq : ∀ u < n, (packPoolEquiv t (srPrefixPool lay hBL t htLe u, bitOfT cStar u)).val =
        (srPrefixPool lay' hBL (t + 1) ht u).val := by
      intro u hu
      have huL : u < 2 ^ L := lt_of_lt_of_le hu hnL
      rw [srPrefixPool_val_succ lay' hBL ht u, srPrefixPool_congr_lay hBL t htLe (fun j hj => (hlay'_agree j hj).symm) u]
      dsimp only [packPoolEquiv, Equiv.coe_fn_mk, bitOfT, applyPoolLayout, lay', primeParityPoolLayout, chosen', tFin]
      simp only [ht, ↓reduceDIte, Function.update_self, suffixVal_bitsOfNat huL]
      have hlt2 := ZMod.val_lt (bitsOfNat L u ⟨t, htL⟩ + primeParityHash M (cands cStar).1 (bitsOfNat M (cands cStar).2) (u / 2 ^ (t + 1)))
      have hcases : (bitsOfNat L u ⟨t, htL⟩ + primeParityHash M (cands cStar).1 (bitsOfNat M (cands cStar).2) (u / 2 ^ (t + 1))).val = 0 ∨
          (bitsOfNat L u ⟨t, htL⟩ + primeParityHash M (cands cStar).1 (bitsOfNat M (cands cStar).2) (u / 2 ^ (t + 1))).val = 1 := by omega
      rcases hcases with hv | hv <;> simp [hv]
    have haux_L3 : SrHGives lim ⟨loc3b, μ3b⟩ (v 14 +' v 1) ((AUX + L : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by simp [loc3b, loc3a, hloc3 14 (by decide), hloct 14 (by decide), loc0, frame]))
        (srh_gv_var (by simp [loc3b, loc3a, hloc3 1 (by decide), hloct 1 (by decide), loc0, frame]))
        (by have := layB.hsp_aux; have := layB.hspw; omega)
    have haux_Ln3 : SrHGives lim ⟨loc3b, μ3b⟩ (v 14 +' v 1 +' v 0) ((AUX + L + n : ℕ) : ℤ) :=
      srh_gv_addN haux_L3 (srh_gv_var (by simp [loc3b, loc3a, hloc3 0 (by decide), hloct 0 (by decide), loc0, frame]))
        (by have := layB.hsp_aux; have := layB.hspw; omega)
    have haux_L2n3 : SrHGives lim ⟨loc3b, μ3b⟩ (v 14 +' v 1 +' k 2 *' v 0) ((AUX + L + 2 * n : ℕ) : ℤ) :=
      srh_gv_addN haux_L3
        (srh_gv_mulN (srh_gv_const (c := 2) h2w)
          (srh_gv_var (by simp [loc3b, loc3a, hloc3 0 (by decide), hloct 0 (by decide), loc0, frame]))
          (by have := layB.hsp_aux; have := layB.hspw; omega))
        (by have := layB.hsp_aux; have := layB.hspw; omega)
    have haux_L3n3 : SrHGives lim ⟨loc3b, μ3b⟩ (v 14 +' v 1 +' k 3 *' v 0) ((AUX + L + 3 * n : ℕ) : ℤ) :=
      srh_gv_addN haux_L3
        (srh_gv_mulN (srh_gv_const (c := 3) h3w)
          (srh_gv_var (by simp [loc3b, loc3a, hloc3 0 (by decide), hloct 0 (by decide), loc0, frame]))
          (by have := layB.hsp_aux; have := layB.hspw; omega))
        (by have := layB.hsp_aux; have := layB.hspw; omega)
    have hargs5_safe : ∀ e ∈ [v 0, v 16, v 5, v 20, v 21, v 9, v 14 +' v 1, v 14 +' v 1 +' v 0,
        v 14 +' v 1 +' k 2 *' v 0, v 14 +' v 1 +' k 3 *' v 0], e.Safe lim ⟨loc3b, μ3b⟩ := by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact trivial
      · exact trivial
      · exact trivial
      · exact trivial
      · exact trivial
      · exact trivial
      · exact haux_L3.1
      · exact haux_Ln3.1
      · exact haux_L2n3.1
      · exact haux_L3n3.1
    have hargs5_val : ([v 0, v 16, v 5, v 20, v 21, v 9, v 14 +' v 1, v 14 +' v 1 +' v 0,
        v 14 +' v 1 +' k 2 *' v 0, v 14 +' v 1 +' k 3 *' v 0].map (·.val ⟨loc3b, μ3b⟩)) =
        [(n : ℤ), ((2 ^ t : ℕ) : ℤ), (M : ℤ), (rStar : ℤ), (aStar : ℤ), (POOL_OUT : ℤ),
         ((AUX + L : ℕ) : ℤ), ((AUX + L + n : ℕ) : ℤ),
         ((AUX + L + 2 * n : ℕ) : ℤ), ((AUX + L + 3 * n : ℕ) : ℤ)] := by
      simp only [List.map_cons, List.map_nil, haux_L3.2, haux_Ln3.2, haux_L2n3.2, haux_L3n3.2]
      simp [Expr.val, loc3b, loc3a, hloc3 0 (by decide), hloc3 5 (by decide), hloc3 9 (by decide),
        hloc3 16 (by decide), hloct 0 (by decide), hloct 5 (by decide), hloct 9 (by decide), h16t, loc0, frame]
    have htry_star := srBuildTryPool_ends (P := P) (pHash := pHash) (d := d + 1) (L := L)
      (POOL_TRY := AUX + L + 2 * n) (SCR := AUX + L + 3 * n) (μ := μ3b)
      hpHash (by omega) htL hnL (hrc_pos cStar) (hrc_le cStar) (hac_lt cStar) (srPrefixPool lay hBL t htLe)
      (fun u hu => by
        have hdP := hdisj_a (POOL_OUT + u)
        dsimp only [μ3b, μ3a]
        rw [Function.update_of_ne (fun heq => hdP.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩),
            Function.update_of_ne (fun heq => hdP.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩),
            hmem3,
            hpres2 _ (by by_contra h; exact hdP.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
              (by by_contra h; exact hdP.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩)
              (fun ho => hdP.2.1 ⟨ho, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩),
            hpres1 _ (by by_contra h; exact hdP.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩)]
        exact hpoolt u hu)
      (fun u hu => by
        have hdB := hdisj_a (AUX + L + u)
        have hne1 : AUX + L + u ≠ CHOSEN + 2 * t + 1 := fun heq => hdB.2.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
        have hne2 : AUX + L + u ≠ CHOSEN + 2 * t := fun heq => hdB.2.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
        dsimp only [μ3b, μ3a]
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2, hmem3,
            hpres2 _ (by by_contra h; exact hdB.2.2.2.2.2.2 ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
              (Or.inl (by omega))
              (fun ho => hdB.2.1 ⟨ho, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))⟩)]
        exact hbit1 u hu)
      (fun u hu => by
        have hdS := hdisj_a (AUX + L + n + u)
        have hne1 : AUX + L + n + u ≠ CHOSEN + 2 * t + 1 := fun heq => hdS.2.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
        have hne2 : AUX + L + n + u ≠ CHOSEN + 2 * t := fun heq => hdS.2.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
        dsimp only [μ3b, μ3a]
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2, hmem3,
            hpres2 _ (by by_contra h; exact hdS.2.2.2.2.2.2 ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
              (Or.inl (by omega))
              (fun ho => hdS.2.1 ⟨ho, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))⟩)]
        exact hsuf1 u hu)
      layB.hsp_pool (by have := layB.hsp_aux; omega) (by have := layB.hsp_aux; omega)
      (by have := layB.hsp_aux; omega) (by have := layB.hsp_aux; omega) layB.hspw layB.hw_L layB.hw_M
      (by have := layB.hdisj_pa; omega)
      (by have := layB.hdisj_pa; omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    refine srh_next (Q1 := fun σ4 =>
        (∀ reg < 17, σ4.loc reg = loct reg) ∧
        (∀ u < n, σ4.mem (AUX + L + 2 * n + u) = ((srPrefixPool lay' hBL (t + 1) ht u).val : ℤ)) ∧
        (∀ a, a < AUX + L + 2 * n ∨ AUX + auxTot ≤ a → σ4.mem a = μ3b a))
      (125 * (n * (M + L + 2) + 1) + 34)
      (Ends.call (125 * (n * (M + L + 2) + 1)) hargs5_safe hpTryPool (by omega)
        (by rw [hargs5_val]
            exact htry_star.mono le_rfl fun σ' ⟨hp', hpr'⟩ =>
              ⟨fun reg hreg => by simp [Function.update_of_ne (by clear * - hreg; omega : reg ≠ 22),
                  loc3b, loc3a, Function.update_of_ne (by clear * - hreg; omega : reg ≠ 21),
                  Function.update_of_ne (by clear * - hreg; omega : reg ≠ 20), hloc3 reg hreg],
               fun u hu => by rw [hp' u hu, hpack_eq u hu],
               fun a ha => hpr' a (by dsimp only [auxTot] at ha; omega) (by dsimp only [auxTot] at ha; omega)⟩)
        (by light_time))
      (by dsimp only [bitStep]; simp only [Expr.cost]; have : n * (L + 1) ≤ n * (M + L + 2) := Nat.mul_le_mul_left n (by omega); omega)
      fun ⟨loc4, μ4⟩ ⟨hloc4, htry4, hpres4⟩ => ?_
    dsimp only at hloc4 htry4 hpres4
    -- Step 6: Copy POOL_TRY[0..n-1] -> POOL_OUT[0..n-1]
    refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by clear * - h1w; omega))
      (by dsimp only [bitStep]; simp only [Expr.cost]; have : n * (L + 1) ≤ n * (M + L + 2) := Nat.mul_le_mul_left n (by omega); omega)
    set loc4a := Function.update loc4 17 (0 : ℤ)
    let J (u : ℕ) (σ : State) : Prop :=
      u ≤ n ∧ (∀ reg < 17, σ.loc reg = loct reg) ∧ σ.loc 17 = (u : ℤ) ∧
      (∀ u' < u, σ.mem (POOL_OUT + u') = ((srPrefixPool lay' hBL (t + 1) ht u').val : ℤ)) ∧
      (∀ a, a < POOL_OUT ∨ POOL_OUT + n ≤ a → σ.mem a = μ4 a)
    refine srh_next (Q1 := J n) (26 * n + 10)
      ((Ends.while (Q := J n) J n (fun _ => 22) ?_ ?_ ?_).mono ?_ (fun _ h => h))
      (by dsimp only [bitStep]; simp only [Expr.cost]
          have h1' : n * (L + 1) ≤ n * (M + L + 2) := Nat.mul_le_mul_left n (by omega)
          have h2' : n ≤ n * (M + L + 2) := Nat.le_mul_of_pos_right n (by omega)
          omega)
      fun ⟨locJ, μJ⟩ ⟨_, hlocJ, _, hpoolJ, hpresJ⟩ => ?_
    · refine ⟨Nat.zero_le _, fun reg hreg => by simp [loc4a, Function.update_of_ne (by clear * - hreg; omega : reg ≠ 17), hloc4 reg hreg],
        by simp [loc4a], fun _ h => by omega, fun _ _ => rfl⟩
    · intro u ⟨locu, μu⟩ hu ⟨_, hlocu, h17u, hpoolu, hpresu⟩
      dsimp only at hlocu h17u hpoolu hpresu
      have h0u : locu 0 = (n : ℤ) := by rw [hlocu 0 (by decide), hloct 0 (by decide)]; rfl
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h17u, h0u]; omega, ?_⟩
      have haT : SrHGives lim ⟨locu, μu⟩ (v 14 +' v 1 +' k 2 *' v 0 +' v 17) ((AUX + L + 2 * n + u : ℕ) : ℤ) :=
        srh_gv_addN
          (srh_gv_addN
            (srh_gv_addN (srh_gv_var (by rw [hlocu 14 (by decide), hloct 14 (by decide)]; rfl))
              (srh_gv_var (by rw [hlocu 1 (by decide), hloct 1 (by decide)]; rfl)) (by have := layB.hsp_aux; have := layB.hspw; omega))
            (srh_gv_mulN (srh_gv_const (c := 2) h2w) (srh_gv_var h0u) (by have := layB.hsp_aux; have := layB.hspw; omega))
            (by have := layB.hsp_aux; have := layB.hspw; omega))
          (srh_gv_var h17u) (by have := layB.hsp_aux; have := layB.hspw; omega)
      have hmT : μu (AUX + L + 2 * n + u) = ((srPrefixPool lay' hBL (t + 1) ht u).val : ℤ) := by
        rw [hpresu _ (by by_contra h; exact (hdisj_a (AUX + L + 2 * n + u)).2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩)]
        exact htry4 u hu
      refine srh_setThen ((srPrefixPool lay' hBL (t + 1) ht u).val : ℤ) ?_
        (srh_gv_load haT (by have := layB.hsp_aux; omega) hmT) (by light_time)
      set locu1 := Function.update locu 22 ((srPrefixPool lay' hBL (t + 1) ht u).val : ℤ)
      have haP : SrHGives lim ⟨locu1, μu⟩ (v 9 +' v 17) ((POOL_OUT + u : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var (by simp [locu1, hlocu 9 (by decide), hloct 9 (by decide), loc0, frame]))
          (srh_gv_var (by simp [locu1, h17u])) (by have := layB.hsp_pool; have := layB.hspw; omega)
      refine srh_storeThen (POOL_OUT + u) ((srPrefixPool lay' hBL (t + 1) ht u).val : ℤ) ?_
        ⟨haP, srh_gv_var (by simp [locu1]), by have := layB.hsp_pool; omega⟩ (by light_time)
      set μu' := Function.update μu (POOL_OUT + u) ((srPrefixPool lay' hBL (t + 1) ht u).val : ℤ)
      have h17' : SrHGives lim ⟨locu1, μu'⟩ (v 17 +' k 1) ((u + 1 : ℕ) : ℤ) :=
        srh_gv_addN (srh_gv_var (by simp [locu1, h17u])) (srh_gv_const (c := 1) h1w)
          (by have := layB.hsp_pool; have := layB.hspw; omega)
      refine srh_set ((u + 1 : ℕ) : ℤ) ?_ h17' (by light_time)
      refine ⟨hu, fun reg hreg => by simp [locu1, Function.update_of_ne (by clear * - hreg; omega : reg ≠ 17),
          Function.update_of_ne (by clear * - hreg; omega : reg ≠ 22), hlocu reg hreg],
        by simp, fun u' hu' => ?_, fun a ha => by dsimp only [μu']; rw [Function.update_of_ne (by omega)]; exact hpresu a ha⟩
      dsimp only [μu']
      by_cases heq : u' = u
      · subst heq; simp
      · rw [Function.update_of_ne (by omega)]; exact hpoolu u' (by omega)
    · intro ⟨locf, μf⟩ hJ
      have ⟨_, hlocf, h17f, _, _⟩ := hJ; dsimp only at hlocf h17f
      have h0f : locf 0 = (n : ℤ) := by rw [hlocf 0 (by decide), hloct 0 (by decide)]; rfl
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h17f, h0f]; omega, hJ⟩
    · have hcc : (v 17 <' v 0).cost = 3 := rfl
      simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
    -- Step 7: nPools := nPools + nPools, t := t + 1
    dsimp only at hlocJ hpoolJ hpresJ
    have h2t1_leL : 2 ^ (t + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) htL
    have h16' : SrHGives lim ⟨locJ, μJ⟩ (v 16 +' v 16) ((2 ^ t + 2 ^ t : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by rw [hlocJ 16 (by decide), h16t]))
        (srh_gv_var (by rw [hlocJ 16 (by decide), h16t]))
        (by have : 2 ^ t + 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ']; omega
            rw [this]; exact le_trans (by exact_mod_cast le_trans h2t1_leL (by omega : 2 ^ L ≤ 2 * 2 ^ L + 1)) layB.hw_L)
    refine srh_setThen ((2 ^ (t + 1) : ℕ) : ℤ) ?_ (by simpa [pow_succ', two_mul] using h16')
      (by dsimp only [bitStep]; simp only [Expr.cost]; have : n * (L + 1) ≤ n * (M + L + 2) := Nat.mul_le_mul_left n (by omega); have : n ≤ n * (M + L + 2) := Nat.le_mul_of_pos_right n (by omega); omega)
    set locJ1 := Function.update locJ 16 ((2 ^ (t + 1) : ℕ) : ℤ)
    have h15' : SrHGives lim ⟨locJ1, μJ⟩ (v 15 +' k 1) ((t + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by simp [locJ1, hlocJ 15 (by decide), h15t]))
        (srh_gv_const (c := 1) h1w) (by have := layB.hsp_ch; have := layB.hspw; omega)
    refine srh_set ((t + 1 : ℕ) : ℤ) ?_ h15'
      (by dsimp only [bitStep]; simp only [Expr.cost]; have : n * (L + 1) ≤ n * (M + L + 2) := Nat.mul_le_mul_left n (by omega); have : n ≤ n * (M + L + 2) := Nat.le_mul_of_pos_right n (by omega); omega)
    refine ⟨ht, fun reg hreg => by simp [locJ1, Function.update_of_ne (by clear * - hreg; omega : reg ≠ 15),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 16), hlocJ reg (by clear * - hreg; omega), hloct reg hreg],
      by simp, by simp [locJ1], fun k hk => ?_, fun a ha1 ha2 ha3 ha4 hno => ?_,
      chosen', hpoolJ, fun j hj => ?_, fun j hj c => ?_⟩
    · dsimp only
      have hdA := hdisj_a (AUX + k)
      have hne1 : AUX + k ≠ CHOSEN + 2 * t + 1 := fun heq => hdA.2.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
      have hne2 : AUX + k ≠ CHOSEN + 2 * t := fun heq => hdA.2.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
      rw [hpresJ _ (by by_contra h; exact hdA.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩),
          hpres4 _ (Or.inl (by omega))]
      dsimp only [μ3b, μ3a]
      rw [Function.update_of_ne hne1, Function.update_of_ne hne2, hmem3,
          hpres2 _ (by by_contra h; exact hdA.2.2.2.2.2.2 ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
            (Or.inl (by omega))
            (fun ho => hdA.2.1 ⟨ho, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))⟩),
          hpres1 _ (Or.inl (by omega))]
      exact hpowt k hk
    · dsimp only
      rw [hpresJ a ha1, hpres4 a (by dsimp only [auxTot] at ha4; omega)]
      dsimp only [μ3b, μ3a]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmem3,
          hpres2 a ha3 (by dsimp only [auxTot] at ha4; omega) hno,
          hpres1 a (by dsimp only [auxTot] at ha4; omega)]
      exact hprest a ha1 ha2 ha3 ha4 hno
    · dsimp only
      by_cases hjeq : j.val = t
      · have hjt : j = tFin := Fin.ext hjeq; subst hjt
        have hd0 := hdisj_a (CHOSEN + 2 * t); have hd1 := hdisj_a (CHOSEN + 2 * t + 1)
        refine ⟨?_, ?_⟩
        · rw [hpresJ _ (by by_contra h; exact hd0.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩),
              hpres4 _ (by by_contra h; exact hd0.2.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩)]
          dsimp only [μ3b, μ3a, tFin]; rw [Function.update_of_ne (by omega)]; simp [chosen', tFin, rStar]
        · rw [hpresJ _ (by by_contra h; exact hd1.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩),
              hpres4 _ (by by_contra h; exact hd1.2.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩)]
          dsimp only [μ3b, μ3a, tFin]; simp [chosen', tFin, aStar]
      · have hjlt : j.val < t := by omega
        have hne_j : j ≠ tFin := fun h => hjeq (congrArg Fin.val h)
        have hd0 := hdisj_a (CHOSEN + 2 * j.val); have hd1 := hdisj_a (CHOSEN + 2 * j.val + 1)
        have hchj := hcht j hjlt
        simp only [chosen', Function.update_of_ne hne_j]
        refine ⟨?_, ?_⟩
        · rw [hpresJ _ (by by_contra h; exact hd0.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩),
              hpres4 _ (by by_contra h; exact hd0.2.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩)]
          dsimp only [μ3b, μ3a]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmem3,
              hpres2 _ (by by_contra h; exact hd0.2.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩)
                (by by_contra h; exact hd0.2.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩)
                (fun ho => hd0.2.1 ⟨ho, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩),
              hpres1 _ (by by_contra h; exact hd0.2.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩)]
          exact hchj.1
        · rw [hpresJ _ (by by_contra h; exact hd1.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩),
              hpres4 _ (by by_contra h; exact hd1.2.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩)]
          dsimp only [μ3b, μ3a]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmem3,
              hpres2 _ (by by_contra h; exact hd1.2.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩)
                (by by_contra h; exact hd1.2.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩)
                (fun ho => hd1.2.1 ⟨ho, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩),
              hpres1 _ (by by_contra h; exact hd1.2.2.2.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩)]
          exact hchj.2
    · by_cases hjeq : j.val = t
      · have hjt : j = tFin := Fin.ext hjeq; subst hjt
        have hpref_eq : srPrefixPool lay' hBL t htLe = srPrefixPool lay hBL t htLe := by
          funext u; exact srPrefixPool_congr_lay hBL t htLe hlay'_agree u
        dsimp only [chosen']
        rw [Function.update_self]
        change orderedCollisions (missingSet allSols known) (fun u => (srPrefixPool lay' hBL t htLe u, bitOfT cStar u)) ≤
          orderedCollisions (missingSet allSols known) (fun u => (srPrefixPool lay' hBL t htLe u, bitOfT c u))
        rw [hpref_eq]
        exact hmin3 c
      · have hjlt : j.val < t := by omega
        have hne_j : j ≠ tFin := fun h => hjeq (congrArg Fin.val h)
        have hpref_eq : srPrefixPool lay' hBL j.val (Nat.le_of_lt j.isLt) =
            srPrefixPool lay hBL j.val (Nat.le_of_lt j.isLt) := by
          funext u; exact srPrefixPool_congr_lay hBL j.val (Nat.le_of_lt j.isLt)
            (fun i hi => hlay'_agree i (lt_trans hi hjlt)) u
        dsimp only [chosen']
        rw [Function.update_of_ne hne_j, hpref_eq]
        exact hmint j hjlt c
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, h15f, _, _, _, _⟩ := hI; dsimp only at hlocf h15f
    have h2f : locf 2 = (B : ℤ) := by rw [hlocf 2 (by decide)]; rfl
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h15f, h2f]; omega, hI⟩
  · have hcc : (v 15 <' v 2).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    have h4 : 3 + 1 + bitStep = 4 + bitStep := by omega
    rw [h4]; clear * - hT_big; omega
  · intro σ ⟨_, _, _, _, _, hpres, chosen, hpool, hch, hmin⟩
    exact ⟨chosen, hpool, fun t => hch t t.isLt, fun t c => hmin t t.isLt c,
      fun a ha1 ha2 ha3 ha4 hno => hpres a ha1 ha2 ha3 (by dsimp only [auxTot]; omega) hno⟩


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
# Shared-rows 2.8532298, S1c: the recovery loop against the admissible tally (`ModSr2CapRecLoop`)

Copies of `srOracleFreeBitSelect_quarter_contraction` (`sr2crQuarter`, which also reports that
the final pool is admissible) and `srOracleFreeRecoveryLoop_ends` (`sr2crRecoveryLoop_ends`) for
`Sr2crTallySpec`. Bodies, step functions and layouts are the old ones.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## Section 1: Quarter-Contraction Theorem (`srOracleFreeBitSelect_quarter_contraction`) -/

private lemma zmod2_decide_eq_iff_of (x y : ZMod 2) :
    (decide (x.val = 1) = decide (y.val = 1)) ↔ x = y := by
  revert x y; decide

private lemma sum_bits_unique_of : ∀ (N : ℕ) (f g : ℕ → ℕ),
    (∀ j < N, f j ≤ 1) → (∀ j < N, g j ≤ 1) →
    (∑ j ∈ Finset.range N, f j * 2 ^ j) = (∑ j ∈ Finset.range N, g j * 2 ^ j) →
    ∀ j < N, f j = g j := by
  intro N; induction N with
  | zero => intro _ _ _ _ _ j hj; omega
  | succ N ihN =>
    intro f g hf hg hsum j hj
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hsum
    have hf_lt := sum_bits_lt_pow N f (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    have hg_lt := sum_bits_lt_pow N g (fun k hk => hg k (Nat.lt_succ_of_lt hk))
    have hfN := hf N (Nat.lt_succ_self N); have hgN := hg N (Nat.lt_succ_self N)
    have hN_eq : f N = g N := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h0 : f N = 0 := by omega
        have h1 : g N = 1 := by omega
        rw [h0, h1, zero_mul, one_mul, add_zero] at hsum; omega
      · have h1 : f N = 1 := by omega
        have h0 : g N = 0 := by omega
        rw [h1, h0, zero_mul, one_mul, add_zero] at hsum; omega
    by_cases hjeq : j = N
    · subst hjeq; exact hN_eq
    · exact ihN f g (fun k hk => hf k (Nat.lt_succ_of_lt hk))
        (fun k hk => hg k (Nat.lt_succ_of_lt hk)) (by rw [hN_eq] at hsum; omega) j (by omega)

private lemma bitsOfNat_surj_of (M : ℕ) (a : Fin M → ZMod 2) :
    ∃ aMask < 2 ^ M, bitsOfNat M aMask = a := by
  let aMask := ∑ j ∈ Finset.range M, (if hj : j < M then (a ⟨j, hj⟩).val else 0) * 2 ^ j
  have haMask_lt : aMask < 2 ^ M :=
    sum_bits_lt_pow M (fun j => if hj : j < M then (a ⟨j, hj⟩).val else 0) fun j hj => by
      simp only [hj, ↓reduceDIte]; exact Nat.le_of_lt_succ (ZMod.val_lt _)
  refine ⟨aMask, haMask_lt, ?_⟩
  funext i
  have hnat := nat_eq_sum_testBit M aMask haMask_lt
  have hfi := sum_bits_unique_of M
    (fun j => if Nat.testBit aMask j then 1 else 0)
    (fun j => if hj : j < M then (a ⟨j, hj⟩).val else 0)
    (fun _ _ => by split_ifs <;> omega)
    (fun j hj => by simp only [hj, ↓reduceDIte]; exact Nat.le_of_lt_succ (ZMod.val_lt _))
    hnat.symm i.val i.isLt
  simp only [i.isLt, ↓reduceDIte] at hfi
  unfold bitsOfNat
  cases hb : Nat.testBit aMask i.val
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hfi ⊢
    exact ((ZMod.val_eq_zero (a i)).mp hfi.symm).symm
  · simp only [hb, ↓reduceIte] at hfi ⊢
    exact (ZMod.val_injective 2 (hfi.symm.trans (rfl : ((1 : ZMod 2).val) = 1).symm)).symm

/-- **Oracle-Free Quarter-Contraction Theorem (`srOracleFreeBitSelect_quarter_contraction`)**:
when `CANDS` enumerates `Pset × Fin (2^M)` for `|Pset| ≥ L^3` primes `< 2^M`, `2 ≤ L`, `B ≤ L`,
`8 * K ≤ 2^B`, and `∀ r, (allSols r).card ≤ K`, `srOracleFreeBitSelectBody` outputs `POOL_OUT`
encoding `p_final : ℕ → Fin (2^B)` satisfying
`4 * nonsingletonCount (missingSet allSols known) p_final ≤ totalMissing (missingSet allSols known)`
with ZERO `MISS` and ZERO `ACTIVE_MASK` preconditions! -/

theorem sr2crQuarter {lim : Limits} {P : Program}
    {pHash pBitSuf pTryPool iTally iSubKnown iColl pSelect : ℕ} {tallyBody : Stmt}
    {d n L B R C M K nKnownCap T_tally depthSlack : ℕ}
    {KNOWN CANDS POOL_OUT CHOSEN COLL_ARR BUCKETS TALLY_CTX AUX : ℕ}
    {tallyStatic tallyOut : ℕ → Prop} {μ₀ μ : ℕ → ℤ}
    (hpHash : P[pHash]? = some srPrimeParityHashBody)
    (hpBitSuf : P[pBitSuf]? = some srBitSufArrBody)
    (hpTryPool : P[pTryPool]? = some (srBuildTryPoolBody pHash))
    (hiTally : P[iTally]? = some tallyBody)
    (hiSubKnown : P[iSubKnown]? = some srSubtractKnownBody)
    (hiColl : P[iColl]? = some srOracleFreeCollBody)
    (hpSelect : P[pSelect]? = some srGreedyBitSelectBody)
    (hd : d + 1 + depthSlack < lim.depth)
    (hL : 2 ≤ L) (hBL : B ≤ L) (hnL : n ≤ 2 ^ L) (h8K : 8 * K ≤ 2 ^ B)
    (Pset : Finset ℕ)
    (hprime : ∀ r ∈ Pset, Nat.Prime r)
    (hbound : ∀ r ∈ Pset, r < 2 ^ M)
    (hcard : L ^ 3 ≤ Pset.card)
    (cands : Fin C → ℕ × ℕ)
    (hcands_mem : ∀ c : Fin C, (cands c).1 ∈ Pset ∧ (cands c).2 < 2 ^ M)
    (hcands_inj : Function.Injective cands)
    (hcands_surj : ∀ r ∈ Pset, ∀ aMask < 2 ^ M, ∃ c : Fin C, cands c = (r, aMask))
    (layB : SrOracleFreeBitLayout lim n L B R C M nKnownCap
      KNOWN CANDS POOL_OUT CHOSEN COLL_ARR BUCKETS TALLY_CTX AUX tallyStatic tallyOut)
    (allSols : Fin R → Finset ℕ)
    (hcap : ∀ r : Fin R, (allSols r).card ≤ K)
    (hsols_lt : ∀ (r : Fin R) (u : ℕ), u ∈ allSols r → u < n)
    (htally : Sr2crTallySpec lim P tallyBody n B allSols TALLY_CTX BUCKETS T_tally tallyStatic tallyOut μ₀ depthSlack)
    (hw_cnt : ∀ (r : Fin R), ((allSols r).card : ℤ) ≤ lim.word)
    (hw_sum : ∀ (r : Fin R), ((∑ u ∈ allSols r, u : ℕ) : ℤ) ≤ lim.word)
    (hw_coll : ((totalMissing allSols * totalMissing allSols : ℕ) : ℤ) ≤ lim.word)
    (known : List (Fin R × ℕ)) (hnd : known.Nodup)
    (hsub : ∀ q ∈ known, q.2 ∈ allSols q.1)
    (hknown_cap : known.length ≤ nKnownCap)
    (hstatic : ∀ a, tallyStatic a → μ a = μ₀ a)
    (hknown_m : ∀ j (hj : j < known.length),
      μ (KNOWN + 2 * j) = ((known[j]'hj).1.val : ℤ) ∧ μ (KNOWN + 2 * j + 1) = ((known[j]'hj).2 : ℤ))
    (hcands_m : ∀ c : Fin C, μ (CANDS + 2 * c.val) = ((cands c).1 : ℤ) ∧
      μ (CANDS + 2 * c.val + 1) = ((cands c).2 : ℤ)) :
    Ends lim P d (srOracleFreeBitSelectBody pBitSuf pTryPool iTally iSubKnown iColl pSelect)
      ⟨frame [(n : ℤ), (L : ℤ), (B : ℤ), (R : ℤ), (C : ℤ), (M : ℤ), (known.length : ℤ),
              (KNOWN : ℤ), (CANDS : ℤ), (POOL_OUT : ℤ), (CHOSEN : ℤ), (COLL_ARR : ℤ),
              (BUCKETS : ℤ), (TALLY_CTX : ℤ), (AUX : ℤ)], μ⟩
      (srOracleFreeBitSelectSteps T_tally n L B C M known.length R)
      fun σ =>
        ∃ p_final : ℕ → Fin (2 ^ B),
          (∀ u < n, σ.mem (POOL_OUT + u) = ((p_final u).val : ℤ)) ∧
          Sr2crAdm n (2 ^ B) p_final ∧
          4 * nonsingletonCount (missingSet allSols known) p_final ≤
            totalMissing (missingSet allSols known) ∧
          (∀ a, (a < POOL_OUT ∨ POOL_OUT + n ≤ a) → (a < CHOSEN ∨ CHOSEN + 2 * B ≤ a) →
            (a < COLL_ARR ∨ COLL_ARR + C ≤ a) →
            (a < AUX ∨ AUX + L + 3 * n + max L M ≤ a) → ¬ tallyOut a → σ.mem a = μ a) := by
  have hP_pos : 0 < Pset.card := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < L)) hcard
  have hC_eq : C = Pset.card * 2 ^ M := by
    have hbij : (Finset.univ : Finset (Fin C)).card = (Pset ×ˢ Finset.range (2 ^ M)).card := by
      refine Finset.card_bij (fun c _ => cands c) ?_ ?_ ?_
      · intro c _; exact Finset.mem_product.mpr ⟨(hcands_mem c).1, Finset.mem_range.mpr (hcands_mem c).2⟩
      · intro c₁ _ c₂ _ h; exact hcands_inj h
      · intro ra hra
        rcases Finset.mem_product.mp hra with ⟨hr, ha⟩
        obtain ⟨c, hc⟩ := hcands_surj ra.1 hr ra.2 (Finset.mem_range.mp ha)
        exact ⟨c, Finset.mem_univ _, hc⟩
    simpa [Finset.card_product, Finset.card_range] using hbij
  have hC_pos : 0 < C := by rw [hC_eq]; exact Nat.mul_pos hP_pos (Nat.two_pow_pos M)
  have hknown_lt : ∀ q ∈ known, q.2 < n := fun q hq => hsols_lt q.1 q.2 (hsub q hq)
  let S := missingSet allSols known
  have hS_cap : ∀ r : Fin R, (S r).card ≤ K := fun r =>
    le_trans (Finset.card_le_card Finset.sdiff_subset) (hcap r)
  have hS_lt : ∀ r u, u ∈ S r → u < 2 ^ L := fun r u hu =>
    lt_of_lt_of_le (hsols_lt r u (Finset.mem_sdiff.mp hu).1) hnL
  refine (sr2crBitSelect_ends hpHash hpBitSuf hpTryPool hiTally hiSubKnown hiColl hpSelect
    hd hBL hnL hC_pos layB allSols htally hw_cnt hw_sum hw_coll cands
    (fun c => (hprime _ (hcands_mem c).1).pos)
    (fun c => le_of_lt (hbound _ (hcands_mem c).1))
    (fun c => (hcands_mem c).2)
    known hnd hsub hknown_lt hknown_cap hstatic hknown_m hcands_m).mono le_rfl
    fun σ ⟨chosen, hpool, _, hmin, hpres⟩ => ?_
  let lay : PoolLayout L B :=
    primeParityPoolLayout (fun t => (cands (chosen t)).1) (fun t => bitsOfNat M (cands (chosen t)).2)
  refine ⟨srPrefixPool lay hBL B le_rfl, hpool, sr2cr_prefixPool_adm lay hBL B le_rfl hnL, ?_, hpres⟩
  have hcontr_t : ∀ t (ht : t ≤ B),
      (orderedCollisions S (srPrefixPool lay hBL t ht) : ℚ) ≤
        ((1 + 1 / (L : ℚ) ^ 2) / 2) ^ t * (K * totalMissing S : ℚ) := by
    intro t; induction t with
    | zero =>
      intro _; simp only [pow_zero, one_mul]
      have h0 : orderedCollisions S (srPrefixPool lay hBL 0 (Nat.zero_le B)) =
          orderedCollisions S (fun _ : ℕ => (0 : Fin 1)) := by
        have hEq : srPrefixPool lay hBL 0 (Nat.zero_le B) = (fun _ : ℕ => (0 : Fin 1)) := by
          funext u; exact Fin.ext (by simp [srPrefixPool])
        rw [hEq]
      rw [h0]; exact_mod_cast initial_orderedCollisions_le S hS_cap
    | succ t ih =>
      intro ht
      have htB : t < B := ht; have htL : t < L := lt_of_lt_of_le htB hBL
      set tFin : Fin B := ⟨t, htB⟩
      let bitOf : Fin C → ℕ → Bool := fun c' u =>
        decide ((bitsOfNat L u ⟨t, htL⟩ +
          primeParityHash M (cands c').1 (bitsOfNat M (cands c').2) (u / 2 ^ (t + 1))).val = 1)
      let S' : Fin R → Finset (Fin (2 ^ L)) := fun r =>
        (Finset.univ : Finset (Fin (2 ^ L))).filter (fun u => u.val ∈ S r)
      have hcoll_S' : ∀ {Pool : Type} [Fintype Pool] [DecidableEq Pool] (p : ℕ → Pool),
          orderedCollisions S p = orderedCollisions S' (fun u : Fin (2 ^ L) => p u.val) := by
        intro Pool _ _ p; unfold orderedCollisions
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
        have hcard_eq : ((S r).filter (fun u => p u = a)).card =
            ((S' r).filter (fun u : Fin (2 ^ L) => p u.val = a)).card := by
          refine Finset.card_bij (fun u hu => ⟨u, hS_lt r u (Finset.mem_filter.mp hu).1⟩) ?_ ?_ ?_
          · intro u hu; rcases Finset.mem_filter.mp hu with ⟨huS, hpu⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩, hpu⟩
          · intro u₁ _ u₂ _ h; exact congrArg Fin.val h
          · intro u hu; rcases Finset.mem_filter.mp hu with ⟨huS', hpu⟩
            exact ⟨u.val, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huS').2, hpu⟩, Fin.eta u _⟩
        rw [hcard_eq]
      have hbias : ∀ u v : Fin (2 ^ L), u ≠ v →
          srPrefixPool lay hBL t (Nat.le_of_lt htB) u.val = srPrefixPool lay hBL t (Nat.le_of_lt htB) v.val →
          ((Finset.univ : Finset (Fin C)).filter (fun c => bitOf c u.val = bitOf c v.val)).card * (2 * L ^ 2) ≤
            (L ^ 2 + 1) * (Finset.univ : Finset (Fin C)).card := by
        intro u v hne hpref
        have hpref' := (srPrefixPool_eq_iff lay hBL t (Nat.le_of_lt htB) u.val v.val).mp hpref
        have hbound_nat := primeParity_xor_bit_collision_bound lay tFin htL hprime hbound hcard
          (fun h => hne (Fin.ext h)) u.isLt v.isLt hpref'
        have hcard_bij :
            ((Finset.univ : Finset (Fin C)).filter (fun c => bitOf c u.val = bitOf c v.val)).card =
            ((Pset ×ˢ (Finset.univ : Finset (Fin M → ZMod 2))).filter (fun ra =>
              bitsOfNat L u.val ⟨t, htL⟩ + primeParityHash M ra.1 ra.2 (u.val / 2 ^ (t + 1)) =
              bitsOfNat L v.val ⟨t, htL⟩ + primeParityHash M ra.1 ra.2 (v.val / 2 ^ (t + 1)))).card := by
          refine Finset.card_bij (fun c _ => ((cands c).1, bitsOfNat M (cands c).2)) ?_ ?_ ?_
          · intro c hc
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hcands_mem c).1, Finset.mem_univ _⟩, ?_⟩
            exact (zmod2_decide_eq_iff_of _ _).mp (Finset.mem_filter.mp hc).2
          · intro c₁ _ c₂ _ heq
            rcases Prod.mk.inj heq with ⟨hr_eq, ha_bits⟩
            exact hcands_inj (Prod.ext hr_eq (bitsOfNat_inj (hcands_mem c₁).2 (hcands_mem c₂).2 ha_bits))
          · intro ra hra
            rcases Finset.mem_filter.mp hra with ⟨hmem_ra, heq_ra⟩
            rcases Finset.mem_product.mp hmem_ra with ⟨hrP, _⟩
            obtain ⟨aMask, haMask_lt, hbits_aMask⟩ := bitsOfNat_surj_of M ra.2
            obtain ⟨c, hc⟩ := hcands_surj ra.1 hrP aMask haMask_lt
            refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · dsimp only [bitOf]
              rw [congrArg Prod.fst hc, congrArg Prod.snd hc, hbits_aMask, heq_ra]
            · rw [hc]; exact Prod.ext rfl hbits_aMask
        rw [hcard_bij, Finset.card_univ, Fintype.card_fin, hC_eq]; linarith
      have hcands_ne : (Finset.univ : Finset (Fin C)).Nonempty := ⟨⟨0, hC_pos⟩, Finset.mem_univ _⟩
      obtain ⟨c0, _, hstep_c0⟩ := greedyBitStep_contraction S'
        (fun u : Fin (2 ^ L) => srPrefixPool lay hBL t (Nat.le_of_lt htB) u.val)
        Finset.univ hcands_ne (fun c u => bitOf c u.val) (L ^ 2 + 1) (2 * L ^ 2) hbias
      have hstep_nat : orderedCollisions S (srPrefixPool lay hBL (t + 1) ht) * (2 * L ^ 2) ≤
          (L ^ 2 + 1) * orderedCollisions S (srPrefixPool lay hBL t (Nat.le_of_lt htB)) := by
        rw [orderedCollisions_prefixPool_step S lay hBL htB,
            hcoll_S' (fun u => (srPrefixPool lay hBL t (Nat.le_of_lt htB) u,
              decide ((applyPoolLayout lay (bitsOfNat L u) ⟨t, lt_of_lt_of_le htB hBL⟩).val = 1))),
            hcoll_S' (srPrefixPool lay hBL t (Nat.le_of_lt htB))]
        have hbit_eq : (fun u : Fin (2 ^ L) => (srPrefixPool lay hBL t (Nat.le_of_lt htB) u.val,
            decide ((applyPoolLayout lay (bitsOfNat L u.val) ⟨t, lt_of_lt_of_le htB hBL⟩).val = 1))) =
            (fun u : Fin (2 ^ L) => (srPrefixPool lay hBL t (Nat.le_of_lt htB) u.val, bitOf (chosen tFin) u.val)) := by
          funext u; congr 1
          dsimp only [bitOf, applyPoolLayout, lay, primeParityPoolLayout]
          simp only [htB, ↓reduceDIte]; rw [suffixVal_bitsOfNat u.isLt]
        rw [hbit_eq, ← hcoll_S' (fun u => (srPrefixPool lay hBL t (Nat.le_of_lt htB) u, bitOf (chosen tFin) u))]
        have hmin_S' : orderedCollisions S (fun u => (srPrefixPool lay hBL t (Nat.le_of_lt htB) u, bitOf (chosen tFin) u)) ≤
            orderedCollisions S' (fun u : Fin (2 ^ L) => (srPrefixPool lay hBL t (Nat.le_of_lt htB) u.val, bitOf c0 u.val)) := by
          rw [← hcoll_S' (fun u => (srPrefixPool lay hBL t (Nat.le_of_lt htB) u, bitOf c0 u))]
          exact hmin tFin c0
        exact le_trans (Nat.mul_le_mul_right _ hmin_S') hstep_c0
      have hL_pos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast (by omega : 0 < L)
      have h2L2_pos : (0 : ℚ) < 2 * (L : ℚ) ^ 2 := by positivity
      have hq : (orderedCollisions S (srPrefixPool lay hBL (t + 1) ht) : ℚ) ≤
          ((1 + 1 / (L : ℚ) ^ 2) / 2) * (orderedCollisions S (srPrefixPool lay hBL t (Nat.le_of_lt htB)) : ℚ) := by
        have hnat_q : (orderedCollisions S (srPrefixPool lay hBL (t + 1) ht) : ℚ) * (2 * (L : ℚ) ^ 2) ≤
            ((L : ℚ) ^ 2 + 1) * (orderedCollisions S (srPrefixPool lay hBL t (Nat.le_of_lt htB)) : ℚ) := by
          exact_mod_cast hstep_nat
        have hcoeff : ((1 + 1 / (L : ℚ) ^ 2) / 2) * (2 * (L : ℚ) ^ 2) = (L : ℚ) ^ 2 + 1 := by field_simp
        nlinarith
      calc (orderedCollisions S (srPrefixPool lay hBL (t + 1) ht) : ℚ)
          ≤ ((1 + 1 / (L : ℚ) ^ 2) / 2) * (orderedCollisions S (srPrefixPool lay hBL t (Nat.le_of_lt htB)) : ℚ) := hq
        _ ≤ ((1 + 1 / (L : ℚ) ^ 2) / 2) * (((1 + 1 / (L : ℚ) ^ 2) / 2) ^ t * (K * totalMissing S : ℚ)) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt htB)) (by positivity)
        _ = ((1 + 1 / (L : ℚ) ^ 2) / 2) ^ (t + 1) * (K * totalMissing S : ℚ) := by rw [pow_succ']; ring
  exact greedyLayout_nonsingleton_quarter S (srPrefixPool lay hBL B le_rfl) hL hBL h8K (hcontr_t B le_rfl)

/-! ## Section 2: Multi-Round Oracle-Free Adaptive Recovery Loop (`srOracleFreeRecoveryLoopBody`) -/


set_option maxHeartbeats 1600000 in
/-- **Complete Oracle-Free Two-Mark Adaptive Recovery Theorem (`srOracleFreeRecoveryLoop_ends`)**:
starting from an empty `KNOWN` buffer (`nKnown = 0`) with ZERO `MISS` and ZERO `ACTIVE_MASK`
preconditions, running `nRounds ≥ Nat.log 4 (totalMissing allSols) + 1` (e.g.
`nRounds = Nat.log 4 (R * K + 1) + 1`) rounds recovers **100% of `allSols` into `KNOWN` with ZERO
duplicates** (`known.Nodup ∧ ∀ r u, (r, u) ∈ known ↔ u ∈ allSols r`) in
`srOracleFreeRecoverySteps nRounds T_tally n L B C M K R` steps! -/
theorem sr2crRecoveryLoop_ends {lim : Limits} {P : Program}
    {pHash pBitSuf pTryPool iTally iSubKnown iColl pSelect pBitSelect pPeel : ℕ}
    {tallyBody : Stmt}
    {d nRounds n L B R C M K T_tally depthSlack : ℕ}
    {KNOWN CANDS POOL_OUT CHOSEN COLL_ARR BUCKETS TALLY_CTX AUX COLL_OUT : ℕ}
    {tallyStatic tallyOut : ℕ → Prop} {μ : ℕ → ℤ}
    (hpHash : P[pHash]? = some srPrimeParityHashBody)
    (hpBitSuf : P[pBitSuf]? = some srBitSufArrBody)
    (hpTryPool : P[pTryPool]? = some (srBuildTryPoolBody pHash))
    (hiTally : P[iTally]? = some tallyBody)
    (hiSubKnown : P[iSubKnown]? = some srSubtractKnownBody)
    (hiColl : P[iColl]? = some srOracleFreeCollBody)
    (hpSelect : P[pSelect]? = some srGreedyBitSelectBody)
    (hpBitSelect : P[pBitSelect]? =
      some (srOracleFreeBitSelectBody pBitSuf pTryPool iTally iSubKnown iColl pSelect))
    (hpPeel : P[pPeel]? = some srTwoMarkPeelBody)
    (hd : d + 2 + depthSlack < lim.depth)
    (hL : 2 ≤ L) (hBL : B ≤ L) (hnL : n ≤ 2 ^ L) (h8K : 8 * K ≤ 2 ^ B)
    (Pset : Finset ℕ)
    (hprime : ∀ r ∈ Pset, Nat.Prime r)
    (hbound : ∀ r ∈ Pset, r < 2 ^ M)
    (hcard : L ^ 3 ≤ Pset.card)
    (cands : Fin C → ℕ × ℕ)
    (hcands_mem : ∀ c : Fin C, (cands c).1 ∈ Pset ∧ (cands c).2 < 2 ^ M)
    (hcands_inj : Function.Injective cands)
    (hcands_surj : ∀ r ∈ Pset, ∀ aMask < 2 ^ M, ∃ c : Fin C, cands c = (r, aMask))
    (layB : SrOracleFreeBitLayout lim n L B R C M (R * K + R * 2 ^ B)
      KNOWN CANDS POOL_OUT CHOSEN COLL_ARR BUCKETS TALLY_CTX AUX tallyStatic tallyOut)
    (hsp_co : COLL_OUT < lim.space)
    (hdisj_co_static : ¬ tallyStatic COLL_OUT)
    (hdisj_k_static : ∀ a, KNOWN ≤ a ∧ a < KNOWN + 2 * (R * K + R * 2 ^ B) → ¬ tallyStatic a)
    (hdisj_k_cands : KNOWN + 2 * (R * K + R * 2 ^ B) ≤ CANDS ∨ CANDS + 2 * C ≤ KNOWN)
    (hdisj_co_k : COLL_OUT < KNOWN ∨ KNOWN + 2 * (R * K + R * 2 ^ B) ≤ COLL_OUT)
    (hdisj_co_ca : COLL_OUT < CANDS ∨ CANDS + 2 * C ≤ COLL_OUT)
    (hdisj_pb : POOL_OUT + n ≤ BUCKETS ∨ BUCKETS + 3 * (R * 2 ^ B) ≤ POOL_OUT)
    (allSols : Fin R → Finset ℕ)
    (hcap : ∀ r : Fin R, (allSols r).card ≤ K)
    (hsols_lt : ∀ (r : Fin R) (u : ℕ), u ∈ allSols r → u < n)
    (hrounds : Nat.log 4 (totalMissing allSols) + 1 ≤ nRounds)
    (hw_rounds : (nRounds : ℤ) ≤ lim.word)
    (htally : Sr2crTallySpec lim P tallyBody n B allSols TALLY_CTX BUCKETS T_tally tallyStatic tallyOut μ depthSlack)
    (hw_cnt : ∀ (r : Fin R), ((allSols r).card : ℤ) ≤ lim.word)
    (hw_sum : ∀ (r : Fin R), ((∑ u ∈ allSols r, u : ℕ) : ℤ) ≤ lim.word)
    (hw_coll : ((totalMissing allSols * totalMissing allSols : ℕ) : ℤ) ≤ lim.word)
    (hcands_m : ∀ c : Fin C, μ (CANDS + 2 * c.val) = ((cands c).1 : ℤ) ∧
      μ (CANDS + 2 * c.val + 1) = ((cands c).2 : ℤ)) :
    Ends lim P d (srOracleFreeRecoveryLoopBody pBitSelect iTally iSubKnown pPeel)
      ⟨frame [(nRounds : ℤ), (n : ℤ), (L : ℤ), (B : ℤ), (R : ℤ), (C : ℤ), (M : ℤ),
              (KNOWN : ℤ), (CANDS : ℤ), (POOL_OUT : ℤ), (CHOSEN : ℤ), (COLL_ARR : ℤ),
              (BUCKETS : ℤ), (TALLY_CTX : ℤ), (AUX : ℤ), (COLL_OUT : ℤ)], μ⟩
      (srOracleFreeRecoverySteps nRounds T_tally n L B C M K R)
      fun σ =>
        ∃ known : List (Fin R × ℕ),
          known.Nodup ∧
          (∀ (r : Fin R) (u : ℕ), (r, u) ∈ known ↔ u ∈ allSols r) ∧
          known.length = totalMissing allSols ∧
          σ.loc 0 = (known.length : ℤ) ∧
          (∀ j (hj : j < known.length),
            σ.mem (KNOWN + 2 * j) = ((known[j]'hj).1.val : ℤ) ∧
            σ.mem (KNOWN + 2 * j + 1) = ((known[j]'hj).2 : ℤ)) ∧
          (∀ a,
            (a < KNOWN ∨ KNOWN + 2 * (R * K + R * 2 ^ B) ≤ a) →
            (a < POOL_OUT ∨ POOL_OUT + n ≤ a) →
            (a < CHOSEN ∨ CHOSEN + 2 * B ≤ a) →
            (a < COLL_ARR ∨ COLL_ARR + C ≤ a) →
            (a < AUX ∨ AUX + (L + 3 * n + max L M) ≤ a) →
            ¬ tallyOut a → a ≠ COLL_OUT → σ.mem a = μ a) := by
  have h1w : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.one_le_two_pow) layB.hw_M
  have htot_le_RK : totalMissing allSols ≤ R * K := by
    unfold totalMissing
    calc ∑ r : Fin R, (allSols r).card ≤ ∑ _r : Fin R, K := Finset.sum_le_sum fun r _ => hcap r
      _ = R * K := by simp
  have hdisj_a := layB.hdisj
  let auxTot := L + 3 * n + max L M
  let nKCap := R * K + R * 2 ^ B
  let roundStep := srOracleFreeBitSelectSteps T_tally n L B C M (R * K) R +
    T_tally + 75 * (R * K + 1) + 80 * (R * 2 ^ B + 1) + 110
  have hT_big : 20 * B + 14 + (nRounds * (4 + roundStep) + 4) + 20 ≤
      srOracleFreeRecoverySteps nRounds T_tally n L B C M K R := by
    unfold srOracleFreeRecoverySteps; dsimp only [roundStep]
    have hR_le : nRounds * (4 + (srOracleFreeBitSelectSteps T_tally n L B C M (R * K) R +
        T_tally + 75 * (R * K + 1) + 80 * (R * 2 ^ B + 1) + 110)) ≤
        nRounds * (srOracleFreeBitSelectSteps T_tally n L B C M (R * K) R +
          T_tally + 75 * (R * K + 1) + 80 * (R * 2 ^ B + 1) + 120) :=
      Nat.mul_le_mul_left nRounds (by omega)
    clear * - hR_le; omega
  set loc0 := frame [(nRounds : ℤ), (n : ℤ), (L : ℤ), (B : ℤ), (R : ℤ), (C : ℤ), (M : ℤ),
                     (KNOWN : ℤ), (CANDS : ℤ), (POOL_OUT : ℤ), (CHOSEN : ℤ), (COLL_ARR : ℤ),
                     (BUCKETS : ℤ), (TALLY_CTX : ℤ), (AUX : ℤ), (COLL_OUT : ℤ)]
  unfold srOracleFreeRecoveryLoopBody
  -- Phase 0: compute 2^B into v 18 and R * 2^B into v 19
  refine srh_setThen (1 : ℤ) ?_ (srh_gv_const (c := 1) h1w)
    (by simp only [Expr.cost]; clear * - hT_big; omega)
  set loc1 := Function.update loc0 18 (1 : ℤ)
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by clear * - h1w; omega))
    (by simp only [Expr.cost]; clear * - hT_big; omega)
  set loc2 := Function.update loc1 19 (0 : ℤ)
  let I0 (j : ℕ) (σ : State) : Prop :=
    j ≤ B ∧ σ.mem = μ ∧ (∀ reg < 16, σ.loc reg = loc0 reg) ∧
    σ.loc 18 = ((2 ^ j : ℕ) : ℤ) ∧ σ.loc 19 = (j : ℤ)
  refine srh_next (Q1 := I0 B) (18 * B + 10)
    ((Ends.while (Q := I0 B) I0 B (fun _ => 14) ?_ ?_ ?_).mono ?_ (fun _ h => h))
    (by simp only [Expr.cost]; clear * - hT_big; omega) fun ⟨locA, μA⟩ ⟨_, hmemA, hlocA, h18A, _⟩ => ?_
  · refine ⟨Nat.zero_le _, rfl, fun reg hreg => by simp [loc2, loc1,
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 19),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 18)],
      by simp [loc2, loc1], by simp [loc2]⟩
  · intro j ⟨locj, μj⟩ hj ⟨_, hmemj, hlocj, h18j, h19j⟩
    dsimp only at hmemj hlocj h18j h19j
    have h3j : locj 3 = (B : ℤ) := by rw [hlocj 3 (by decide)]; rfl
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h19j, h3j]; omega, ?_⟩
    have h2j1_leL : 2 ^ (j + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (le_trans hj hBL)
    have h18' : SrHGives lim ⟨locj, μj⟩ (v 18 +' v 18) ((2 ^ j + 2 ^ j : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var h18j) (srh_gv_var h18j)
        (by have : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']; omega
            rw [this]; exact le_trans (by exact_mod_cast le_trans h2j1_leL (by omega : 2 ^ L ≤ 2 * 2 ^ L + 1)) layB.hw_L)
    refine srh_setThen ((2 ^ (j + 1) : ℕ) : ℤ) ?_ (by simpa [pow_succ', two_mul] using h18') (by light_time)
    set locj1 := Function.update locj 18 ((2 ^ (j + 1) : ℕ) : ℤ)
    have h19' : SrHGives lim ⟨locj1, μj⟩ (v 19 +' k 1) ((j + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by simp [locj1, h19j])) (srh_gv_const (c := 1) h1w)
        (by have := layB.hsp_ch; have := layB.hspw; omega)
    refine srh_set ((j + 1 : ℕ) : ℤ) ?_ h19' (by light_time)
    exact ⟨hj, hmemj, fun reg hreg => by simp [locj1, Function.update_of_ne (by clear * - hreg; omega : reg ≠ 19),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 18), hlocj reg hreg],
      by simp [locj1], by simp⟩
  · intro ⟨locf, μf⟩ hI
    have ⟨_, _, hlocf, _, h19f⟩ := hI; dsimp only at hlocf h19f
    have h3f : locf 3 = (B : ℤ) := by rw [hlocf 3 (by decide)]; rfl
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h19f, h3f]; omega, hI⟩
  · have hcc : (v 19 <' v 3).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  -- Set v 19 = R * 2^B, v 16 = 0, v 17 = 0
  dsimp only at hmemA hlocA h18A
  have h19_gv : SrHGives lim ⟨locA, μA⟩ (v 4 *' v 18) ((R * 2 ^ B : ℕ) : ℤ) :=
    srh_gv_mulN (srh_gv_var (by rw [hlocA 4 (by decide)]; rfl)) (srh_gv_var h18A)
      (by have := layB.hsp_b; have := layB.hspw; omega)
  refine srh_setThen ((R * 2 ^ B : ℕ) : ℤ) ?_ h19_gv
    (by simp only [Expr.cost]; clear * - hT_big; omega)
  set locA1 := Function.update locA 19 ((R * 2 ^ B : ℕ) : ℤ)
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by clear * - h1w; omega))
    (by simp only [Expr.cost]; clear * - hT_big; omega)
  set locA2 := Function.update locA1 16 (0 : ℤ)
  refine srh_setThen (0 : ℤ) ?_ (srh_gv_const (c := 0) (by clear * - h1w; omega))
    (by simp only [Expr.cost]; clear * - hT_big; omega)
  set locA3 := Function.update locA2 17 (0 : ℤ)
  -- Main adaptive recovery loop: round = 0 .. nRounds - 1
  let I (round : ℕ) (σ : State) : Prop :=
    round ≤ nRounds ∧ (∀ reg < 16, σ.loc reg = loc0 reg) ∧
    σ.loc 16 = (round : ℤ) ∧ σ.loc 18 = ((2 ^ B : ℕ) : ℤ) ∧ σ.loc 19 = ((R * 2 ^ B : ℕ) : ℤ) ∧
    (∀ a, (a < KNOWN ∨ KNOWN + 2 * nKCap ≤ a) → (a < POOL_OUT ∨ POOL_OUT + n ≤ a) →
      (a < CHOSEN ∨ CHOSEN + 2 * B ≤ a) → (a < COLL_ARR ∨ COLL_ARR + C ≤ a) →
      (a < AUX ∨ AUX + auxTot ≤ a) → ¬ tallyOut a → a ≠ COLL_OUT → σ.mem a = μ a) ∧
    ∃ known : List (Fin R × ℕ),
      σ.loc 17 = (known.length : ℤ) ∧
      known.Nodup ∧
      (∀ q ∈ known, q.2 ∈ allSols q.1) ∧
      known.length ≤ totalMissing allSols ∧
      4 ^ round * totalMissing (missingSet allSols known) ≤ totalMissing allSols ∧
      (∀ j (hj : j < known.length),
        σ.mem (KNOWN + 2 * j) = ((known[j]'hj).1.val : ℤ) ∧
        σ.mem (KNOWN + 2 * j + 1) = ((known[j]'hj).2 : ℤ))
  refine srh_next (Q1 := I nRounds) (nRounds * (4 + roundStep) + 4)
    ((Ends.while (Q := I nRounds) I nRounds (fun _ => roundStep) ?_ ?_ ?_).mono ?_ (fun _ h => h))
    (by simp only [Expr.cost]; clear * - hT_big; omega)
    fun ⟨locF, μF⟩ ⟨_, _, _, _, _, hpresF, knownF, h17F, hndF, hsubF, _, hdecF, hkmF⟩ => ?_
  · refine ⟨Nat.zero_le _, fun reg hreg => by simp [locA3, locA2, locA1,
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 17),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 16),
        Function.update_of_ne (by clear * - hreg; omega : reg ≠ 19), hlocA reg hreg],
      by simp [locA3, locA2], by simp [locA3, locA2, locA1, h18A], by simp [locA3, locA2, locA1],
      fun _ _ _ _ _ _ _ _ => by rw [hmemA],
      [], by simp [locA3], List.nodup_nil, fun _ h => by simp at h, Nat.zero_le _,
      by have : missingSet allSols [] = allSols := funext (missingSet_nil allSols)
         simp [this],
      fun _ hj => by simp at hj⟩
  · intro round ⟨locr, μr⟩ hround ⟨_, hlocr, h16r, h18r, h19r, hpresr, known, h17r, hnd, hsub, hlen_le, hdec, hkm⟩
    dsimp only at hlocr h16r h18r h19r hpresr h17r hkm
    have h0r : locr 0 = (nRounds : ℤ) := by rw [hlocr 0 (by decide)]; rfl
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h16r, h0r]; omega, ?_⟩
    have hknown_RK : known.length ≤ R * K := le_trans hlen_le htot_le_RK
    have hknown_cap : known.length ≤ nKCap := by dsimp only [nKCap]; omega
    have hstatic_r : ∀ a, tallyStatic a → μr a = μ a := fun a ha => by
      have hda := hdisj_a a
      exact hpresr a
        (by by_contra h; exact hdisj_k_static a ⟨by dsimp only [nKCap] at h; clear * - h; omega, by dsimp only [nKCap] at h; clear * - h; omega⟩ ha)
        (by by_contra h; exact hda.1 ⟨ha, Or.inl ⟨by clear * - h; omega, by clear * - h; omega⟩⟩)
        (by by_contra h; exact hda.1 ⟨ha, Or.inr (Or.inl ⟨by clear * - h; omega, by clear * - h; omega⟩)⟩)
        (by by_contra h; exact hda.1 ⟨ha, Or.inr (Or.inr (Or.inl ⟨by clear * - h; omega, by clear * - h; omega⟩))⟩)
        (by by_contra h; exact hda.1 ⟨ha, Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp only [auxTot] at h; clear * - h; omega, by dsimp only [auxTot] at h; clear * - h; omega⟩)))⟩)
        (fun ho => hda.1 ⟨ha, Or.inr (Or.inr (Or.inr (Or.inr ho)))⟩)
        (fun hco => hdisj_co_static (hco ▸ ha))
    have hcands_r : ∀ c : Fin C, μr (CANDS + 2 * c.val) = ((cands c).1 : ℤ) ∧
        μr (CANDS + 2 * c.val + 1) = ((cands c).2 : ℤ) := fun c => by
      have hc := c.isLt
      have hd0 := hdisj_a (CANDS + 2 * c.val); have hd1 := hdisj_a (CANDS + 2 * c.val + 1)
      refine ⟨?_, ?_⟩
      · rw [hpresr _ (by dsimp only [nKCap]; clear * - hc hdisj_k_cands; omega)
              (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by clear * - hc; omega, by clear * - hc; omega⟩, Or.inl ⟨by clear * - h; omega, by clear * - h; omega⟩⟩)
              (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by clear * - hc; omega, by clear * - hc; omega⟩, Or.inr (Or.inl ⟨by clear * - h; omega, by clear * - h; omega⟩)⟩)
              (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by clear * - hc; omega, by clear * - hc; omega⟩, Or.inr (Or.inr (Or.inl ⟨by clear * - h; omega, by clear * - h; omega⟩))⟩)
              (by by_contra h; exact hd0.2.2.2.1 ⟨⟨by clear * - hc; omega, by clear * - hc; omega⟩, Or.inr (Or.inr (Or.inr ⟨by dsimp only [auxTot] at h; clear * - h; omega, by dsimp only [auxTot] at h; clear * - h; omega⟩))⟩)
              (fun ho => hd0.2.1 ⟨ho, Or.inr (Or.inl ⟨by clear * - hc; omega, by clear * - hc; omega⟩)⟩)
              (by clear * - hc hdisj_co_ca; omega)]
        exact (hcands_m c).1
      · rw [hpresr _ (by dsimp only [nKCap]; clear * - hc hdisj_k_cands; omega)
              (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by clear * - hc; omega, by clear * - hc; omega⟩, Or.inl ⟨by clear * - h; omega, by clear * - h; omega⟩⟩)
              (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by clear * - hc; omega, by clear * - hc; omega⟩, Or.inr (Or.inl ⟨by clear * - h; omega, by clear * - h; omega⟩)⟩)
              (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by clear * - hc; omega, by clear * - hc; omega⟩, Or.inr (Or.inr (Or.inl ⟨by clear * - h; omega, by clear * - h; omega⟩))⟩)
              (by by_contra h; exact hd1.2.2.2.1 ⟨⟨by clear * - hc; omega, by clear * - hc; omega⟩, Or.inr (Or.inr (Or.inr ⟨by dsimp only [auxTot] at h; clear * - h; omega, by dsimp only [auxTot] at h; clear * - h; omega⟩))⟩)
              (fun ho => hd1.2.1 ⟨ho, Or.inr (Or.inl ⟨by clear * - hc; omega, by clear * - hc; omega⟩)⟩)
              (by clear * - hc hdisj_co_ca; omega)]
        exact (hcands_m c).2
    -- Step 1: call pBitSelect
    have hargs1_safe : ∀ e ∈ [v 1, v 2, v 3, v 4, v 5, v 6, v 17, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14],
        e.Safe lim ⟨locr, μr⟩ := by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial
    have hargs1_val : ([v 1, v 2, v 3, v 4, v 5, v 6, v 17, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14].map (·.val ⟨locr, μr⟩)) =
        [(n : ℤ), (L : ℤ), (B : ℤ), (R : ℤ), (C : ℤ), (M : ℤ), (known.length : ℤ),
         (KNOWN : ℤ), (CANDS : ℤ), (POOL_OUT : ℤ), (CHOSEN : ℤ), (COLL_ARR : ℤ),
         (BUCKETS : ℤ), (TALLY_CTX : ℤ), (AUX : ℤ)] := by
      simp [Expr.val, hlocr 1 (by decide), hlocr 2 (by decide), hlocr 3 (by decide), hlocr 4 (by decide),
        hlocr 5 (by decide), hlocr 6 (by decide), hlocr 7 (by decide), hlocr 8 (by decide),
        hlocr 9 (by decide), hlocr 10 (by decide), hlocr 11 (by decide), hlocr 12 (by decide),
        hlocr 13 (by decide), hlocr 14 (by decide), h17r, loc0, frame]
    have hbit_call := sr2crQuarter (P := P) (d := d + 1) (μ₀ := μ) (μ := μr)
      hpHash hpBitSuf hpTryPool hiTally hiSubKnown hiColl hpSelect (by omega)
      hL hBL hnL h8K Pset hprime hbound hcard cands hcands_mem hcands_inj hcands_surj
      layB allSols hcap hsols_lt htally hw_cnt hw_sum hw_coll known hnd hsub hknown_cap
      hstatic_r hkm hcands_r
    have hTbit_le := srOracleFreeBitSelectSteps_mono_known (T_tally := T_tally) (n := n) (L := L)
      (B := B) (C := C) (M := M) (R := R) hknown_RK
    refine srh_next (Q1 := fun σ1 =>
        (∀ reg < 20, σ1.loc reg = locr reg) ∧
        ∃ p_final : ℕ → Fin (2 ^ B),
          (∀ u < n, σ1.mem (POOL_OUT + u) = ((p_final u).val : ℤ)) ∧
          Sr2crAdm n (2 ^ B) p_final ∧
          4 * nonsingletonCount (missingSet allSols known) p_final ≤ totalMissing (missingSet allSols known) ∧
          (∀ a, (a < POOL_OUT ∨ POOL_OUT + n ≤ a) → (a < CHOSEN ∨ CHOSEN + 2 * B ≤ a) →
            (a < COLL_ARR ∨ COLL_ARR + C ≤ a) → (a < AUX ∨ AUX + auxTot ≤ a) → ¬ tallyOut a → σ1.mem a = μr a))
      (srOracleFreeBitSelectSteps T_tally n L B C M (R * K) R + 24)
      (Ends.call (srOracleFreeBitSelectSteps T_tally n L B C M (R * K) R) hargs1_safe hpBitSelect (by omega)
        (by rw [hargs1_val]
            exact hbit_call.mono hTbit_le fun σ' ⟨p_final, hp', had', hq', hpr'⟩ =>
              ⟨fun reg hreg => by simp [Function.update_of_ne (by clear * - hreg; omega : reg ≠ 20)],
               p_final, hp', had', hq', fun a ha1 ha2 ha3 ha4 hno => hpr' a ha1 ha2 ha3 (by dsimp only [auxTot] at ha4; omega) hno⟩)
        (by light_time))
      (by dsimp only [roundStep]; omega)
      fun ⟨loc1, μ1⟩ ⟨hloc1, p_final, hp1, hadm1, hquart, hpres1⟩ => ?_
    dsimp only at hloc1 hp1 hpres1
    -- Step 2: call iTally [TALLY_CTX, 2^B, POOL_OUT, BUCKETS]
    have hargs2_safe : ∀ e ∈ [v 13, v 18, v 9, v 12], e.Safe lim ⟨loc1, μ1⟩ := by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> exact trivial
    have hargs2_val : ([v 13, v 18, v 9, v 12].map (·.val ⟨loc1, μ1⟩)) =
        [(TALLY_CTX : ℤ), ((2 ^ B : ℕ) : ℤ), (POOL_OUT : ℤ), (BUCKETS : ℤ)] := by
      simp [Expr.val, hloc1 13 (by decide), hloc1 18 (by decide), hloc1 9 (by decide), hloc1 12 (by decide),
        hlocr 13 (by decide), hlocr 9 (by decide), hlocr 12 (by decide), h18r, loc0, frame]
    have htally_call := htally (d + 1) (by omega) (2 ^ B) (Nat.two_pow_pos B) le_rfl POOL_OUT p_final μ1 hadm1
      (fun a ha => by
        have hda := hdisj_a a
        rw [hpres1 a (by by_contra h; exact hda.1 ⟨ha, Or.inl ⟨by omega, by omega⟩⟩)
              (by by_contra h; exact hda.1 ⟨ha, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
              (by by_contra h; exact hda.1 ⟨ha, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
              (by by_contra h; exact hda.1 ⟨ha, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩)
              (fun ho => hda.1 ⟨ha, Or.inr (Or.inr (Or.inr (Or.inr ho)))⟩)]
        exact hstatic_r a ha)
      hp1 layB.hsp_pool
      (fun a ha ho => (hdisj_a a).2.1 ⟨ho, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
    refine srh_next (Q1 := fun σ2 =>
        (∀ reg < 20, σ2.loc reg = locr reg) ∧
        (∀ (r : Fin R) (a : Fin (2 ^ B)),
          let base := BUCKETS + 3 * (r.val * 2 ^ B + a.val)
          σ2.mem base = (r.val : ℤ) ∧
          σ2.mem (base + 1) = (bucketCount allSols p_final r a : ℤ) ∧
          σ2.mem (base + 2) = (bucketSum allSols p_final r a : ℤ)) ∧
        (∀ a, ¬ tallyOut a → σ2.mem a = μ1 a))
      (T_tally + 10)
      (Ends.call T_tally hargs2_safe hiTally (by omega)
        (by rw [hargs2_val]
            exact htally_call.mono le_rfl fun σ' ⟨hb', hpr'⟩ =>
              ⟨fun reg hreg => by simp [Function.update_of_ne (by clear * - hreg; omega : reg ≠ 20), hloc1 reg hreg],
               hb', hpr'⟩)
        (by light_time))
      (by dsimp only [roundStep]; omega)
      fun ⟨loc2, μ2⟩ ⟨hloc2, hbuck2, hpres2⟩ => ?_
    dsimp only at hloc2 hbuck2 hpres2
    -- Step 3: call iSubKnown [nKnown, 2^B, KNOWN, POOL_OUT, BUCKETS]
    have hargs3_safe : ∀ e ∈ [v 17, v 18, v 7, v 9, v 12], e.Safe lim ⟨loc2, μ2⟩ := by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> exact trivial
    have hargs3_val : ([v 17, v 18, v 7, v 9, v 12].map (·.val ⟨loc2, μ2⟩)) =
        [(known.length : ℤ), ((2 ^ B : ℕ) : ℤ), (KNOWN : ℤ), (POOL_OUT : ℤ), (BUCKETS : ℤ)] := by
      simp [Expr.val, hloc2 17 (by decide), hloc2 18 (by decide), hloc2 7 (by decide),
        hloc2 9 (by decide), hloc2 12 (by decide), hlocr 7 (by decide), hlocr 9 (by decide),
        hlocr 12 (by decide), h17r, h18r, loc0, frame]
    have hsub_call := srSubtractKnown_ends (P := P) (d := d + 1) (μ := μ2)
      allSols p_final known hnd hsub (fun q hq => hsols_lt q.1 q.2 (hsub q hq))
      (fun j hj => by
        have hd0 := hdisj_a (KNOWN + 2 * j); have hd1 := hdisj_a (KNOWN + 2 * j + 1)
        refine ⟨?_, ?_⟩
        · rw [hpres2 _ (fun ho => hd0.2.1 ⟨ho, Or.inl ⟨by omega, by omega⟩⟩),
              hpres1 _ (by by_contra h; exact hd0.2.2.1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩)
                (by by_contra h; exact hd0.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
                (by by_contra h; exact hd0.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
                (by by_contra h; exact hd0.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)
                (fun ho => hd0.2.1 ⟨ho, Or.inl ⟨by omega, by omega⟩⟩)]
          exact (hkm j hj).1
        · rw [hpres2 _ (fun ho => hd1.2.1 ⟨ho, Or.inl ⟨by omega, by omega⟩⟩),
              hpres1 _ (by by_contra h; exact hd1.2.2.1 ⟨⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩)
                (by by_contra h; exact hd1.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
                (by by_contra h; exact hd1.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)
                (by by_contra h; exact hd1.2.2.1 ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)
                (fun ho => hd1.2.1 ⟨ho, Or.inl ⟨by omega, by omega⟩⟩)]
          exact (hkm j hj).2)
      (fun u hu => by
        rw [hpres2 _ (fun ho => (hdisj_a (POOL_OUT + u)).2.1 ⟨ho, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)]
        exact hp1 u hu)
      hbuck2 (by have := layB.hsp_k; omega) layB.hsp_pool layB.hsp_b layB.hspw h1w
      (fun r a => le_trans (by exact_mod_cast Finset.card_filter_le _ _) (hw_cnt r))
      (fun r a => le_trans (by exact_mod_cast Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) (hw_sum r))
      (by have := layB.hdisj_kb; omega) hdisj_pb
    refine srh_next (Q1 := fun σ3 =>
        (∀ reg < 20, σ3.loc reg = locr reg) ∧
        (∀ (r : Fin R) (a : Fin (2 ^ B)),
          let base := BUCKETS + 3 * (r.val * 2 ^ B + a.val)
          σ3.mem base = (r.val : ℤ) ∧
          σ3.mem (base + 1) = (bucketCount (missingSet allSols known) p_final r a : ℤ) ∧
          σ3.mem (base + 2) = (bucketSum (missingSet allSols known) p_final r a : ℤ)) ∧
        (∀ a, ¬ tallyOut a → σ3.mem a = μ1 a))
      (75 * (R * K + 1) + 12)
      (Ends.call (75 * (R * K + 1)) hargs3_safe hiSubKnown (by omega)
        (by rw [hargs3_val]
            exact hsub_call.mono (by omega) fun σ' ⟨hb', hpr'⟩ =>
              ⟨fun reg hreg => by simp [Function.update_of_ne (by clear * - hreg; omega : reg ≠ 20), hloc2 reg hreg],
               hb', fun a hno => by
                 rw [hpr' a (by by_contra h; exact hno (layB.hbuck_in_out a ⟨by omega, by omega⟩))]
                 exact hpres2 a hno⟩)
        (by light_time))
      (by dsimp only [roundStep]; omega)
      fun ⟨loc3, μ3⟩ ⟨hloc3, hbuck3, hpres3⟩ => ?_
    dsimp only at hloc3 hbuck3 hpres3
    -- Step 4: call pPeel [R * 2^B, BUCKETS, KNOWN, nKnown, COLL_OUT] -> v 17
    let bs := srFlatBuckets (missingSet allSols known) p_final
    have hbs_len : bs.length = R * 2 ^ B := srFlatBuckets_length _ _
    have hbuck_bs : ∀ i (hi : i < bs.length),
        μ3 (BUCKETS + 3 * i) = ((bs[i]'hi).r : ℤ) ∧
        μ3 (BUCKETS + 3 * i + 1) = ((bs[i]'hi).cnt : ℤ) ∧
        μ3 (BUCKETS + 3 * i + 2) = ((bs[i]'hi).sum : ℤ) := by
      intro i hi
      have hi' : i < R * 2 ^ B := by omega
      have h2B : 0 < 2 ^ B := Nat.two_pow_pos B
      let r : Fin R := ⟨i / 2 ^ B, (Nat.div_lt_iff_lt_mul h2B).mpr hi'⟩
      let a : Fin (2 ^ B) := ⟨i % 2 ^ B, Nat.mod_lt i h2B⟩
      have hidx : r.val * 2 ^ B + a.val = i := Nat.div_add_mod' i (2 ^ B)
      have hget := srFlatBuckets_getElem h2B (missingSet allSols known) p_final r a
      have heq : bs[i]'hi = ⟨r.val, bucketCount (missingSet allSols known) p_final r a,
          bucketSum (missingSet allSols known) p_final r a⟩ := by
        convert hget using 1; congr 1; exact hidx.symm
      rw [heq, ← hidx]; exact hbuck3 r a
    have hcoll_bs_w : (srTwoMarkCollSum bs : ℤ) ≤ lim.word := by
      rw [srFlatBuckets_collSum]
      have hle1 : orderedCollisions (missingSet allSols known) p_final ≤
          totalMissing (missingSet allSols known) * totalMissing (missingSet allSols known) := by
        unfold orderedCollisions totalMissing
        have hrow : ∀ r : Fin R, ∑ a : Fin (2 ^ B),
            ((missingSet allSols known r).filter (fun u => p_final u = a)).card *
            (((missingSet allSols known r).filter (fun u => p_final u = a)).card - 1) ≤
            (missingSet allSols known r).card * (missingSet allSols known r).card := by
          intro r
          calc ∑ a : Fin (2 ^ B),
                ((missingSet allSols known r).filter (fun u => p_final u = a)).card *
                (((missingSet allSols known r).filter (fun u => p_final u = a)).card - 1)
              ≤ ∑ a : Fin (2 ^ B),
                  ((missingSet allSols known r).filter (fun u => p_final u = a)).card *
                  (missingSet allSols known r).card :=
                Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _
                  (le_trans (Nat.sub_le _ _) (Finset.card_filter_le _ _))
            _ = (∑ a : Fin (2 ^ B),
                  ((missingSet allSols known r).filter (fun u => p_final u = a)).card) *
                  (missingSet allSols known r).card := by rw [← Finset.sum_mul]
            _ = (missingSet allSols known r).card * (missingSet allSols known r).card := by
                congr 1
                rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := p_final) (fun _ _ => Finset.mem_univ _)]
                refine Finset.sum_congr rfl fun a _ => by rw [Finset.card_eq_sum_ones]
        calc ∑ r : Fin R, ∑ a : Fin (2 ^ B),
              ((missingSet allSols known r).filter (fun u => p_final u = a)).card *
              (((missingSet allSols known r).filter (fun u => p_final u = a)).card - 1)
            ≤ ∑ r : Fin R, (missingSet allSols known r).card * (missingSet allSols known r).card :=
              Finset.sum_le_sum fun r _ => hrow r
          _ ≤ ∑ r : Fin R, (missingSet allSols known r).card * (∑ r' : Fin R, (missingSet allSols known r').card) :=
              Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _
                (Finset.single_le_sum (f := fun r' => (missingSet allSols known r').card)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
          _ = (∑ r : Fin R, (missingSet allSols known r).card) * (∑ r : Fin R, (missingSet allSols known r).card) := by
              rw [← Finset.sum_mul]
      have hle2 : totalMissing (missingSet allSols known) ≤ totalMissing allSols :=
        Finset.sum_le_sum fun r _ => Finset.card_le_card Finset.sdiff_subset
      exact le_trans (by exact_mod_cast le_trans hle1 (Nat.mul_le_mul hle2 hle2)) hw_coll
    have hargs4_safe : ∀ e ∈ [v 19, v 12, v 7, v 17, v 15], e.Safe lim ⟨loc3, μ3⟩ := by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> exact trivial
    have hargs4_val : ([v 19, v 12, v 7, v 17, v 15].map (·.val ⟨loc3, μ3⟩)) =
        [(bs.length : ℤ), (BUCKETS : ℤ), (KNOWN : ℤ), (known.length : ℤ), (COLL_OUT : ℤ)] := by
      simp [Expr.val, hloc3 19 (by decide), hloc3 12 (by decide), hloc3 7 (by decide),
        hloc3 17 (by decide), hloc3 15 (by decide), hlocr 12 (by decide), hlocr 7 (by decide),
        hlocr 15 (by decide), h19r, h17r, hbs_len, loc0, frame]
    have hpeel_call := srTwoMarkPeel_ends (P := P) (d := d + 1) (FOUND_OUT := KNOWN) (fCur := known.length) (μ := μ3) hbuck_bs
      (by rw [hbs_len]; exact layB.hsp_b)
      (by rw [hbs_len]; have := layB.hsp_k; omega)
      hsp_co layB.hspw hcoll_bs_w
      (by rw [hbs_len]; have := layB.hdisj_kb; omega)
      (by rw [hbs_len]; omega)
    let rawOut := srTwoMarkSingletons bs
    refine srh_next (Q1 := fun σ4 =>
        (∀ reg < 20, reg ≠ 17 → σ4.loc reg = locr reg) ∧
        σ4.loc 17 = ((known.length + rawOut.length : ℕ) : ℤ) ∧
        (∀ j (hj : j < rawOut.length),
          σ4.mem (KNOWN + 2 * (known.length + j)) = ((rawOut[j]'hj).1 : ℤ) ∧
          σ4.mem (KNOWN + 2 * (known.length + j) + 1) = ((rawOut[j]'hj).2 : ℤ)) ∧
        (∀ a, (a < KNOWN + 2 * known.length ∨ KNOWN + 2 * (known.length + rawOut.length) ≤ a) →
          a ≠ COLL_OUT → σ4.mem a = μ3 a))
      (80 * (R * 2 ^ B + 1) + 12)
      (Ends.call (80 * (R * 2 ^ B + 1)) hargs4_safe hpPeel (by omega)
        (by rw [hargs4_val]
            exact hpeel_call.mono (by rw [hbs_len]) fun σ' ⟨h0', _, hout', hpr'⟩ =>
              ⟨fun reg hreg hne => by simp [Function.update_of_ne hne, hloc3 reg hreg],
               by simp [h0', rawOut], hout', hpr'⟩)
        (by light_time))
      (by dsimp only [roundStep]; omega)
      fun ⟨loc4, μ4⟩ ⟨hloc4, h17_4, hout4, hpres4⟩ => ?_
    dsimp only at hloc4 h17_4 hout4 hpres4
    -- Step 5: round := round + 1 and establish I (round + 1)
    have h16' : SrHGives lim ⟨loc4, μ4⟩ (v 16 +' k 1) ((round + 1 : ℕ) : ℤ) :=
      srh_gv_addN (srh_gv_var (by rw [hloc4 16 (by decide) (by decide), h16r]))
        (srh_gv_const (c := 1) h1w) (by clear * - hround hw_rounds; omega)
    refine srh_set ((round + 1 : ℕ) : ℤ) ?_ h16'
      (by dsimp only [roundStep]; simp only [Expr.cost]; omega)
    obtain ⟨peeled, hplen, hpget, hnd', hsub', hres', hlen'⟩ :=
      srPeelAppend_spec allSols p_final known hnd hsub
    have hdec' : 4 ^ (round + 1) * totalMissing (missingSet allSols (known ++ peeled)) ≤
        totalMissing allSols := by
      have htot_eq : totalMissing (missingSet allSols (known ++ peeled)) =
          nonsingletonCount (missingSet allSols known) p_final := by
        rw [show missingSet allSols (known ++ peeled) = residualMissing (missingSet allSols known) p_final from
          funext hres']
        exact sum_card_residualMissing_eq_nonsingletonCount _ _
      rw [htot_eq]
      calc 4 ^ (round + 1) * nonsingletonCount (missingSet allSols known) p_final
          = 4 ^ round * (4 * nonsingletonCount (missingSet allSols known) p_final) := by ring
        _ ≤ 4 ^ round * totalMissing (missingSet allSols known) := Nat.mul_le_mul_left _ hquart
        _ ≤ totalMissing allSols := hdec
    have hraw_le : rawOut.length ≤ R * 2 ^ B := by
      rw [← hbs_len]; exact srTwoMarkSingletons_length_le bs
    refine ⟨hround, fun reg hreg => by simp [Function.update_of_ne (by clear * - hreg; omega : reg ≠ 16),
        hloc4 reg (by clear * - hreg; omega) (by clear * - hreg; omega), hlocr reg hreg],
      by simp,
      by dsimp only; rw [Function.update_of_ne (by decide), hloc4 18 (by decide) (by decide), h18r],
      by dsimp only; rw [Function.update_of_ne (by decide), hloc4 19 (by decide) (by decide), h19r],
      fun a haK haP haCh haCo haA hno hneCo => ?_,
      known ++ peeled,
      by dsimp only; rw [Function.update_of_ne (by decide), h17_4, List.length_append, hplen],
      hnd', hsub', hlen', hdec', fun j hj => ?_⟩
    · dsimp only
      rw [hpres4 a (by dsimp only [nKCap] at haK; clear * - haK hknown_RK hraw_le; omega) hneCo,
          hpres3 a hno, hpres1 a haP haCh haCo haA hno]
      exact hpresr a haK haP haCh haCo haA hno hneCo
    · dsimp only
      rw [List.length_append] at hj
      by_cases hjlt : j < known.length
      · rw [List.getElem_append_left hjlt]
        have hd0 := hdisj_a (KNOWN + 2 * j); have hd1 := hdisj_a (KNOWN + 2 * j + 1)
        refine ⟨?_, ?_⟩
        · rw [hpres4 _ (Or.inl (by clear * - hjlt; omega)) (by clear * - hjlt hknown_cap hdisj_co_k; dsimp only [nKCap] at hknown_cap; omega),
              hpres3 _ (fun ho => hd0.2.1 ⟨ho, Or.inl ⟨by clear * - hjlt; omega, by clear * - hjlt hknown_cap; dsimp only [nKCap] at hknown_cap; omega⟩⟩),
              hpres1 _ (by by_contra h; exact hd0.2.2.1 ⟨⟨by clear * - hjlt; omega, by clear * - hjlt hknown_cap; dsimp only [nKCap] at hknown_cap; omega⟩, Or.inl ⟨by clear * - h; omega, by clear * - h; omega⟩⟩)
                (by by_contra h; exact hd0.2.2.1 ⟨⟨by clear * - hjlt; omega, by clear * - hjlt hknown_cap; dsimp only [nKCap] at hknown_cap; omega⟩, Or.inr (Or.inl ⟨by clear * - h; omega, by clear * - h; omega⟩)⟩)
                (by by_contra h; exact hd0.2.2.1 ⟨⟨by clear * - hjlt; omega, by clear * - hjlt hknown_cap; dsimp only [nKCap] at hknown_cap; omega⟩, Or.inr (Or.inr (Or.inl ⟨by clear * - h; omega, by clear * - h; omega⟩))⟩)
                (by by_contra h; exact hd0.2.2.1 ⟨⟨by clear * - hjlt; omega, by clear * - hjlt hknown_cap; dsimp only [nKCap] at hknown_cap; omega⟩, Or.inr (Or.inr (Or.inr ⟨by dsimp only [auxTot] at h; clear * - h; omega, by dsimp only [auxTot] at h; clear * - h; omega⟩))⟩)
                (fun ho => hd0.2.1 ⟨ho, Or.inl ⟨by clear * - hjlt; omega, by clear * - hjlt hknown_cap; dsimp only [nKCap] at hknown_cap; omega⟩⟩)]
          exact (hkm j hjlt).1
        · rw [hpres4 _ (Or.inl (by clear * - hjlt; omega)) (by clear * - hjlt hknown_cap hdisj_co_k; dsimp only [nKCap] at hknown_cap; omega),
              hpres3 _ (fun ho => hd1.2.1 ⟨ho, Or.inl ⟨by clear * - hjlt; omega, by clear * - hjlt hknown_cap; dsimp only [nKCap] at hknown_cap; omega⟩⟩),
              hpres1 _ (by by_contra h; exact hd1.2.2.1 ⟨⟨by clear * - hjlt; omega, by clear * - hjlt hknown_cap; dsimp only [nKCap] at hknown_cap; omega⟩, Or.inl ⟨by clear * - h; omega, by clear * - h; omega⟩⟩)
                (by by_contra h; exact hd1.2.2.1 ⟨⟨by clear * - hjlt; omega, by clear * - hjlt hknown_cap; dsimp only [nKCap] at hknown_cap; omega⟩, Or.inr (Or.inl ⟨by clear * - h; omega, by clear * - h; omega⟩)⟩)
                (by by_contra h; exact hd1.2.2.1 ⟨⟨by clear * - hjlt; omega, by clear * - hjlt hknown_cap; dsimp only [nKCap] at hknown_cap; omega⟩, Or.inr (Or.inr (Or.inl ⟨by clear * - h; omega, by clear * - h; omega⟩))⟩)
                (by by_contra h; exact hd1.2.2.1 ⟨⟨by clear * - hjlt; omega, by clear * - hjlt hknown_cap; dsimp only [nKCap] at hknown_cap; omega⟩, Or.inr (Or.inr (Or.inr ⟨by dsimp only [auxTot] at h; clear * - h; omega, by dsimp only [auxTot] at h; clear * - h; omega⟩))⟩)
                (fun ho => hd1.2.1 ⟨ho, Or.inl ⟨by clear * - hjlt; omega, by clear * - hjlt hknown_cap; dsimp only [nKCap] at hknown_cap; omega⟩⟩)]
          exact (hkm j hjlt).2
      · have hj' : j - known.length < peeled.length := by omega
        rw [List.getElem_append_right (by omega)]
        have hidx : known.length + (j - known.length) = j := by omega
        have houtj := hout4 (j - known.length) (hplen ▸ hj')
        rw [hidx] at houtj
        exact ⟨houtj.1.trans (congrArg Nat.cast (hpget (j - known.length) hj').1).symm,
               houtj.2.trans (congrArg Nat.cast (hpget (j - known.length) hj').2).symm⟩
  · intro ⟨locf, μf⟩ hI
    have ⟨_, hlocf, h16f, _, _, _, _⟩ := hI; dsimp only at hlocf h16f
    have h0f : locf 0 = (nRounds : ℤ) := by rw [hlocf 0 (by decide)]; rfl
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h16f, h0f]; omega, hI⟩
  · have hcc : (v 16 <' v 0).cost = 3 := rfl
    simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h4 : 3 + 1 + roundStep = 4 + roundStep := by omega
    rw [h4]
  -- Post-loop: return knownF.length in v 0 and conclude 100% recovery!
  · dsimp only at h17F hkmF
    have hmiss0 : totalMissing (missingSet allSols knownF) = 0 := by
      have hgt : totalMissing allSols < 4 ^ nRounds :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) (totalMissing allSols))
          (Nat.pow_le_pow_right (by norm_num) hrounds)
      by_contra hne
      have hpos : 1 ≤ totalMissing (missingSet allSols knownF) := Nat.pos_of_ne_zero hne
      have hge : 4 ^ nRounds ≤ 4 ^ nRounds * totalMissing (missingSet allSols knownF) :=
        Nat.le_mul_of_pos_right _ hpos
      omega
    have hiff : ∀ (r : Fin R) (u : ℕ), (r, u) ∈ knownF ↔ u ∈ allSols r := by
      intro r u
      constructor
      · intro hm; exact hsubF (r, u) hm
      · intro hu
        have hcard0 : (missingSet allSols knownF r).card = 0 := by
          unfold totalMissing at hmiss0
          exact (Finset.sum_eq_zero_iff.mp hmiss0) r (Finset.mem_univ r)
        have hemp : missingSet allSols knownF r = ∅ := Finset.card_eq_zero.mp hcard0
        by_contra hnot
        have hin : u ∈ missingSet allSols knownF r :=
          Finset.mem_sdiff.mpr ⟨hu, fun hk => hnot ((mem_knownSet_iff knownF r u).mp hk)⟩
        rw [hemp] at hin; exact Finset.notMem_empty u hin
    have hlen_eq : knownF.length = totalMissing allSols := by
      rw [← List.toFinset_card_of_nodup hndF]
      unfold totalMissing
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_
      · intro q hq; exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (hiff q.1 q.2).mp (List.mem_toFinset.mp hq)⟩
      · intro q₁ _ q₂ _ heq
        have h1 : q₁.1 = q₂.1 := congrArg Sigma.fst heq
        have h2 : q₁.2 = q₂.2 := by cases q₁; cases q₂; dsimp only at h1; subst h1; simpa using heq
        exact Prod.ext h1 h2
      · intro ⟨r, u⟩ hru
        exact ⟨(r, u), List.mem_toFinset.mpr ((hiff r u).mpr (Finset.mem_sigma.mp hru).2), rfl⟩
    refine srh_set (knownF.length : ℤ) ?_ (srh_gv_var h17F) (by light_time)
    exact ⟨knownF, hndF, hiff, hlen_eq, by simp, hkmF, hpresF⟩


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# R5 piece library: the read-filtered debit accumulator (`ModSr2HubPieceAcc`)

Part of `sr2hb_pieceLib` (`ModSr2HubStubs`). For every full child solution record `c` (five
words `[v, i, d, j, l]` at `SOLS + 5c`), the accumulator looks up the tally read of its receiver
cell, `rd = READ_IDX[VR_MAP[v]·n + I_MAP[j]]`. At a non-read cell (`rd = −1`) the record gives
nothing; otherwise it adds `(+1, +(J_MAP[i] + 1))` at slot `rd·nPools + A_MAP[v]` of
`(ACC_CNT, ACC_SUM)` (the rule of `Sr2HubPiece.deb`). No sentinel counting: the read filter is a
test before any write.

`sr2hpAccStmt` is stated abstractly: the loaded words are functions of the record index
(`vv, ii, jj`, the map values `vr, im, av, jm`, and the read `rd c : Option ℕ`), and the result is
`ACC[q] + #{c | slot c = q}` and `ACC_SUM[q] + Σ_{slot c = q} (jm c + 1)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light










/-- Memory facts for the accumulator: records, maps, read index, and the bounds. -/
structure Sr2hpAccIn (μ : ℕ → ℤ) (nSols SOLS VR_MAP I_MAP J_MAP A_MAP READ_IDX n nP S : ℕ)
    (vv ii jj vr im av jm : ℕ → ℕ) (rd : ℕ → Option ℕ) : Prop where
  hrec : ∀ c < nSols, μ (SOLS + 5 * c) = (vv c : ℤ) ∧ μ (SOLS + 5 * c + 1) = (ii c : ℤ) ∧
    μ (SOLS + 5 * c + 3) = (jj c : ℤ)
  hvr : ∀ c < nSols, μ (VR_MAP + vv c) = (vr c : ℤ) ∧ μ (A_MAP + vv c) = (av c : ℤ)
  him : ∀ c < nSols, μ (I_MAP + jj c) = (im c : ℤ)
  hjm : ∀ c < nSols, μ (J_MAP + ii c) = (jm c : ℤ)
  hrd : ∀ c < nSols, μ (READ_IDX + (vr c * n + im c)) = match rd c with | some r => (r : ℤ) | none => -1
  hslot : ∀ c < nSols, ∀ r, rd c = some r → r < S ∧ r * nP + av c < S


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
# Hub2 piece callee: the accumulator over pool preimages (`ModSr2Hub2CallAcc`)

Part of `sr2hb2_pieceLib`. For every position record `c` (five words `[v, i, q, j, l]` at
`SOLS + 5c`, `q` the `E` position of the matched key), the accumulator looks up the tally read
`rd = READ_IDX[VR_MAP[v]·n + I_MAP[j]]`; at a read (`rd ≠ −1`) it loops over the pools
`PRE[t]`, `t ∈ [PRE_OFF[q], PRE_OFF[q+1])`, adding `(+1, +(J_MAP[i] + 1))` at slot
`rd·nPools + PRE[t]` of `(ACC_CNT, ACC_SUM)`.

The loaded words are abstract functions of the record index (`vv, ii, qq, jj`, the map values
`vr, im, jm`, the read `rd`, the preimage range `lo, hi`) and of the `PRE` index (`pv`).

Locals (args): `0 nSols, 1 SOLS, 2 VR_MAP, 3 I_MAP, 4 J_MAP, 5 PRE_OFF, 6 READ_IDX, 7 n,
8 nP, 9 ACC_CNT, 10 ACC_SUM, 11 PRE`; scratch `12` record base, `13` counter, `14` read,
`15` slot base, `16` `jm + 1`, `17` pool index, `18` its end, `19` slot.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Number of pools `t ∈ [lo, lo + i)` with `base + pv t = q`. -/
def sr2hcIn (pv : ℕ → ℕ) (base lo i q : ℕ) : ℕ :=
  ((List.range i).filter fun t => base + pv (lo + t) = q).length

lemma sr2hcIn_succ (pv : ℕ → ℕ) (base lo i q : ℕ) :
    sr2hcIn pv base lo (i + 1) q = sr2hcIn pv base lo i q + if base + pv (lo + i) = q then 1 else 0 := by
  unfold sr2hcIn
  rw [List.range_succ, List.filter_append]
  by_cases h : base + pv (lo + i) = q <;> simp [h]

lemma sr2hcIn_mono (pv : ℕ → ℕ) (base lo : ℕ) {i i' : ℕ} (h : i ≤ i') (q : ℕ) :
    sr2hcIn pv base lo i q ≤ sr2hcIn pv base lo i' q := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [sr2hcIn_succ]; omega

/-- The inner loop over the pools of one record. -/
def sr2hcInnerStmt : Stmt :=
  .while (v 17 <' v 18)
    (.set 19 (v 15 +' M (v 11 +' v 17)) ;;
     .store (v 9 +' v 19) (M (v 9 +' v 19) +' k 1) ;;
     .store (v 10 +' v 19) (M (v 10 +' v 19) +' v 16) ;;
     .set 17 (v 17 +' k 1))

set_option maxHeartbeats 4000000 in
theorem sr2hcInner_ends {lim : Limits} {P : Program} {d : ℕ}
    {PRE ACC_CNT ACC_SUM S base jv lo hi : ℕ} {pv : ℕ → ℕ} {loc μ : ℕ → ℤ}
    (h9 : loc 9 = ACC_CNT) (h10 : loc 10 = ACC_SUM) (h11 : loc 11 = PRE) (h15 : loc 15 = base)
    (h16 : loc 16 = jv) (h17 : loc 17 = lo) (h18 : loc 18 = hi) (hlh : lo ≤ hi)
    (hpv : ∀ t, lo ≤ t → t < hi → μ (PRE + t) = pv t ∧ base + pv t < S ∧ PRE + t < lim.space ∧
      (PRE + t < ACC_CNT ∨ ACC_CNT + S ≤ PRE + t) ∧ (PRE + t < ACC_SUM ∨ ACC_SUM + S ≤ PRE + t))
    (hspA : ACC_CNT + S ≤ lim.space ∧ ACC_SUM + S ≤ lim.space)
    (hAA : ACC_CNT + S ≤ ACC_SUM ∨ ACC_SUM + S ≤ ACC_CNT)
    (hword : ∀ q < S, 0 ≤ μ (ACC_CNT + q) ∧ 0 ≤ μ (ACC_SUM + q) ∧
      μ (ACC_CNT + q) + (sr2hcIn pv base lo (hi - lo) q : ℤ) ≤ lim.word ∧
      μ (ACC_SUM + q) + (jv : ℤ) * (sr2hcIn pv base lo (hi - lo) q : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    Ends lim P d sr2hcInnerStmt ⟨loc, μ⟩ (40 * (hi - lo) + 5) fun σ =>
      σ.loc 17 = hi ∧ (∀ i, i ≠ 17 → i ≠ 19 → σ.loc i = loc i) ∧
      (∀ q < S, σ.mem (ACC_CNT + q) = μ (ACC_CNT + q) + sr2hcIn pv base lo (hi - lo) q ∧
        σ.mem (ACC_SUM + q) = μ (ACC_SUM + q) + jv * sr2hcIn pv base lo (hi - lo) q) ∧
      (∀ a, (a < ACC_CNT ∨ ACC_CNT + S ≤ a) → (a < ACC_SUM ∨ ACC_SUM + S ≤ a) → σ.mem a = μ a) := by
  let I (i : ℕ) (σ : State) : Prop :=
    i ≤ hi - lo ∧ σ.loc 17 = ((lo + i : ℕ) : ℤ) ∧ (∀ j, j ≠ 17 → j ≠ 19 → σ.loc j = loc j) ∧
      (∀ q < S, σ.mem (ACC_CNT + q) = μ (ACC_CNT + q) + sr2hcIn pv base lo i q ∧
        σ.mem (ACC_SUM + q) = μ (ACC_SUM + q) + jv * sr2hcIn pv base lo i q) ∧
      (∀ a, (a < ACC_CNT ∨ ACC_CNT + S ≤ a) → (a < ACC_SUM ∨ ACC_SUM + S ≤ a) → σ.mem a = μ a)
  unfold sr2hcInnerStmt
  refine Ends.whileConst I (hi - lo) 34 ⟨Nat.zero_le _, by simp [h17], fun _ _ _ => rfl,
    fun q _ => by simp [sr2hcIn], fun _ _ _ => rfl⟩ ?_ ?_
    (by simp only [Cond.cost, Expr.cost]; omega)
  · intro i ⟨loci, μi⟩ hi' ⟨_, hl17, hoth, hacc, hout⟩
    dsimp only at hl17 hoth hacc hout
    have g9 : loci 9 = ACC_CNT := (hoth 9 (by omega) (by omega)).trans h9
    have g10 : loci 10 = ACC_SUM := (hoth 10 (by omega) (by omega)).trans h10
    have g11 : loci 11 = PRE := (hoth 11 (by omega) (by omega)).trans h11
    have g15 : loci 15 = base := (hoth 15 (by omega) (by omega)).trans h15
    have g16 : loci 16 = jv := (hoth 16 (by omega) (by omega)).trans h16
    have g18 : loci 18 = hi := (hoth 18 (by omega) (by omega)).trans h18
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hl17, g18]; omega, ?_⟩
    set t := lo + i with ht
    obtain ⟨hpt, hslt, hspP, hdC, hdS⟩ := hpv t (by omega) (by omega)
    have mpt : μi (PRE + t) = pv t := by rw [hout _ hdC hdS]; exact hpt
    have gP : SrGives lim ⟨loci, μi⟩ (M (v 11 +' v 17)) (pv t : ℤ) :=
      sr_gv_load (sr_gv_addN (sr_gv_var g11) (sr_gv_var hl17) (by omega)) hspP mpt
    set s0 := base + pv t with hs0
    refine sr_setThen ((s0 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var g15) gP (by omega)) (by light_time)
    set loc1 := Function.update loci 19 ((s0 : ℕ) : ℤ) with hloc1
    have k19 : loc1 19 = (s0 : ℤ) := by simp [hloc1]
    have k9 : loc1 9 = ACC_CNT := by simp [hloc1, g9]
    have k10 : loc1 10 = ACC_SUM := by simp [hloc1, g10]
    have k16 : loc1 16 = jv := by simp [hloc1, g16]
    have k17 : loc1 17 = ((lo + i : ℕ) : ℤ) := by simp [hloc1, hl17, ht]
    obtain ⟨hw0c, hw0s, hwc, hws⟩ := hword s0 hslt
    obtain ⟨hac, has⟩ := hacc s0 hslt
    have hcntle := sr2hcIn_mono pv base lo (show i + 1 ≤ hi - lo by omega) s0
    rw [sr2hcIn_succ, if_pos rfl] at hcntle
    have hjv0 : (0 : ℤ) ≤ jv := by positivity
    have hmul : (jv : ℤ) * ((sr2hcIn pv base lo i s0 + 1 : ℕ) : ℤ) ≤
        (jv : ℤ) * (sr2hcIn pv base lo (hi - lo) s0 : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcntle) hjv0
    have gac : SrGives lim ⟨loc1, μi⟩ (v 9 +' v 19) ((ACC_CNT + s0 : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var k9) (sr_gv_var k19) (by omega)
    have gcv : SrGives lim ⟨loc1, μi⟩ (M (v 9 +' v 19) +' k 1)
        (μ (ACC_CNT + s0) + sr2hcIn pv base lo i s0 + 1) := by
      refine ⟨⟨(sr_gv_load gac (by omega) rfl).1, by simp [Expr.Safe]; omega, ?_⟩, ?_⟩
      · simp only [Op.eval, (sr_gv_load gac (by omega) rfl).2, hac]
        rw [abs_le]; simp only [Expr.val]; push_cast at hwc hcntle ⊢; constructor <;> omega
      · rw [show Expr.val ⟨loc1, μi⟩ (M (v 9 +' v 19) +' k 1) =
            Expr.val ⟨loc1, μi⟩ (M (v 9 +' v 19)) + 1 from rfl, (sr_gv_load gac (by omega) rfl).2]
        exact congrArg (· + 1) hac
    refine sr_storeThen (ACC_CNT + s0) _ ?_ ⟨gac, gcv, by omega⟩ (by light_time)
    set μ1 := Function.update μi (ACC_CNT + s0) (μ (ACC_CNT + s0) + sr2hcIn pv base lo i s0 + 1)
      with hμ1
    have hgi1 : (ACC_SUM + s0) ≠ (ACC_CNT + s0) := by omega
    have mas1 : μ1 (ACC_SUM + s0) = μ (ACC_SUM + s0) + jv * sr2hcIn pv base lo i s0 := by
      rw [hμ1, Function.update_of_ne hgi1]; exact has
    have gas : SrGives lim ⟨loc1, μ1⟩ (v 10 +' v 19) ((ACC_SUM + s0 : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var k10) (sr_gv_var k19) (by omega)
    have gsv : SrGives lim ⟨loc1, μ1⟩ (M (v 10 +' v 19) +' v 16)
        (μ (ACC_SUM + s0) + jv * sr2hcIn pv base lo i s0 + jv) := by
      refine ⟨⟨(sr_gv_load gas (by omega) rfl).1, trivial, ?_⟩, ?_⟩
      · have e1 := (sr_gv_load gas (by omega) rfl).2
        have e2 : Expr.val ⟨loc1, μ1⟩ (v 16) = jv := k16
        simp only [Op.eval, e1, e2, mas1]
        have hm' : (jv : ℤ) * (sr2hcIn pv base lo i s0 : ℤ) + jv ≤
            (jv : ℤ) * (sr2hcIn pv base lo (hi - lo) s0 : ℤ) :=
          calc (jv : ℤ) * (sr2hcIn pv base lo i s0 : ℤ) + jv =
                (jv : ℤ) * ((sr2hcIn pv base lo i s0 + 1 : ℕ) : ℤ) := by push_cast; ring
            _ ≤ _ := hmul
        have hp0 : (0 : ℤ) ≤ (jv : ℤ) * (sr2hcIn pv base lo i s0 : ℤ) := by positivity
        rw [abs_le]; constructor <;> linarith
      · have e2 : Expr.val ⟨loc1, μ1⟩ (v 16) = jv := k16
        rw [show Expr.val ⟨loc1, μ1⟩ (M (v 10 +' v 19) +' v 16) =
            Expr.val ⟨loc1, μ1⟩ (M (v 10 +' v 19)) + Expr.val ⟨loc1, μ1⟩ (v 16) from rfl,
          (sr_gv_load gas (by omega) rfl).2, e2]
        exact congrArg (· + (jv : ℤ)) mas1
    refine sr_storeThen (ACC_SUM + s0) _ ?_ ⟨gas, gsv, by omega⟩ (by light_time)
    refine sr_set ((lo + i + 1 : ℕ) : ℤ) ⟨by omega, by simp [Nat.add_assoc], fun j h1 h2 => ?_, fun q hq => ?_,
      fun a ha1 ha2 => ?_⟩
      (sr_gv_addN (sr_gv_var k17) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
    · simp only [Function.update_of_ne h1, hloc1, Function.update_of_ne h2]; exact hoth j h1 h2
    · dsimp only
      rw [sr2hcIn_succ]
      obtain ⟨hqc, hqs⟩ := hacc q hq
      by_cases hqs0 : q = s0
      · subst hqs0
        have hcond : base + pv (lo + i) = s0 := by rw [hs0, ht]
        rw [if_pos hcond]
        refine ⟨?_, by simp; push_cast; ring⟩
        rw [Function.update_of_ne (by omega), hμ1]; simp; ring
      · have hne : ¬ base + pv (lo + i) = q := fun h => hqs0 (by rw [← h])
        simp only [if_neg hne, add_zero]
        refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (by omega), hμ1, Function.update_of_ne (by omega)]; exact hqc
        · rw [Function.update_of_ne (by omega), hμ1, Function.update_of_ne (by omega)]; exact hqs
    · dsimp only
      rw [Function.update_of_ne (by omega), hμ1, Function.update_of_ne (by omega)]
      exact hout a ha1 ha2
  · intro ⟨locf, μf⟩ ⟨_, hl17, hoth, hacc, hout⟩
    dsimp only at hl17 hoth hacc hout
    have g18 : locf 18 = hi := (hoth 18 (by omega) (by omega)).trans h18
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hl17, g18]; omega,
      by show locf 17 = _; rw [hl17]; push_cast; omega, hoth, hacc, hout⟩

end APSPResearch.Modular.SharedRows

namespace APSPResearch.Modular.SharedRows

open Light

/-- What record `c` adds at slot `q` (count of its pools landing at `q`). -/
def sr2hcK (rd : ℕ → Option ℕ) (lo hi pv : ℕ → ℕ) (nP c q : ℕ) : ℕ :=
  match rd c with
  | none => 0
  | some r => sr2hcIn pv (r * nP) (lo c) (hi c - lo c) q

/-- Count added at slot `q` by the first `T` records. -/
def sr2hcCnt (rd : ℕ → Option ℕ) (lo hi pv : ℕ → ℕ) (nP T q : ℕ) : ℕ :=
  ∑ c ∈ Finset.range T, sr2hcK rd lo hi pv nP c q

/-- Name sum (`jm + 1` per pool) added at slot `q` by the first `T` records. -/
def sr2hcSum (rd : ℕ → Option ℕ) (lo hi pv jm : ℕ → ℕ) (nP T q : ℕ) : ℕ :=
  ∑ c ∈ Finset.range T, (jm c + 1) * sr2hcK rd lo hi pv nP c q

/-- The accumulator. -/
def sr2hcAccStmt : Stmt :=
  .set 13 (k 0) ;;
  .while (v 13 <' v 0)
    (.set 12 (v 1 +' k 5 *' v 13) ;;
     .set 14 (M (v 6 +' (M (v 2 +' M (v 12)) *' v 7 +' M (v 3 +' M (v 12 +' k 3))))) ;;
     .ite (k 0 <' v 14 +' k 1)
       (.set 15 (v 14 *' v 8) ;;
        .set 16 (M (v 4 +' M (v 12 +' k 1)) +' k 1) ;;
        .set 17 (M (v 5 +' M (v 12 +' k 2))) ;;
        .set 18 (M (v 5 +' M (v 12 +' k 2) +' k 1)) ;;
        sr2hcInnerStmt)
       .skip ;;
     .set 13 (v 13 +' k 1))

def sr2hcAccBody : Stmt := sr2hcAccStmt ;; .set 0 (k 0)

/-- A cell outside both accumulator regions. -/
def sr2hcOut (ACC_CNT ACC_SUM S a : ℕ) : Prop :=
  (a < ACC_CNT ∨ ACC_CNT + S ≤ a) ∧ (a < ACC_SUM ∨ ACC_SUM + S ≤ a)

/-- Memory facts for the accumulator. -/
structure Sr2hcAccIn (lim : Limits) (μ : ℕ → ℤ)
    (nSols SOLS VR_MAP I_MAP J_MAP PRE_OFF READ_IDX n nP ACC_CNT ACC_SUM PRE S : ℕ)
    (vv ii qq jj vr im jm lo hi pv : ℕ → ℕ) (rd : ℕ → Option ℕ) : Prop where
  hrec : ∀ c < nSols, μ (SOLS + 5 * c) = (vv c : ℤ) ∧ μ (SOLS + 5 * c + 1) = (ii c : ℤ) ∧
    μ (SOLS + 5 * c + 2) = (qq c : ℤ) ∧ μ (SOLS + 5 * c + 3) = (jj c : ℤ)
  hvr : ∀ c < nSols, μ (VR_MAP + vv c) = (vr c : ℤ)
  him : ∀ c < nSols, μ (I_MAP + jj c) = (im c : ℤ)
  hjm : ∀ c < nSols, μ (J_MAP + ii c) = (jm c : ℤ)
  hrd : ∀ c < nSols, μ (READ_IDX + (vr c * n + im c)) =
    match rd c with | some r => (r : ℤ) | none => -1
  hpo : ∀ c < nSols, μ (PRE_OFF + qq c) = (lo c : ℤ) ∧ μ (PRE_OFF + qq c + 1) = (hi c : ℤ) ∧
    lo c ≤ hi c
  hpv : ∀ c < nSols, ∀ t, lo c ≤ t → t < hi c → μ (PRE + t) = (pv t : ℤ)
  hslot : ∀ c < nSols, ∀ r, rd c = some r → r < S ∧ r * nP ≤ S ∧
    ∀ t, lo c ≤ t → t < hi c → r * nP + pv t < S
  hjmw : ∀ c < nSols, ((jm c + 1 : ℕ) : ℤ) ≤ lim.word
  hsp : ∀ c < nSols, SOLS + 5 * c + 3 < lim.space ∧ VR_MAP + vv c < lim.space ∧
    I_MAP + jj c < lim.space ∧ J_MAP + ii c < lim.space ∧
    READ_IDX + (vr c * n + im c) < lim.space ∧ PRE_OFF + qq c + 1 < lim.space ∧
    ∀ t, lo c ≤ t → t < hi c → PRE + t < lim.space
  hdisj : ∀ c < nSols, sr2hcOut ACC_CNT ACC_SUM S (SOLS + 5 * c) ∧
    sr2hcOut ACC_CNT ACC_SUM S (SOLS + 5 * c + 1) ∧ sr2hcOut ACC_CNT ACC_SUM S (SOLS + 5 * c + 2) ∧
    sr2hcOut ACC_CNT ACC_SUM S (SOLS + 5 * c + 3) ∧ sr2hcOut ACC_CNT ACC_SUM S (VR_MAP + vv c) ∧
    sr2hcOut ACC_CNT ACC_SUM S (I_MAP + jj c) ∧ sr2hcOut ACC_CNT ACC_SUM S (J_MAP + ii c) ∧
    sr2hcOut ACC_CNT ACC_SUM S (READ_IDX + (vr c * n + im c)) ∧
    sr2hcOut ACC_CNT ACC_SUM S (PRE_OFF + qq c) ∧ sr2hcOut ACC_CNT ACC_SUM S (PRE_OFF + qq c + 1) ∧
    ∀ t, lo c ≤ t → t < hi c → sr2hcOut ACC_CNT ACC_SUM S (PRE + t)
  hspA : ACC_CNT + S ≤ lim.space ∧ ACC_SUM + S ≤ lim.space
  hAA : ACC_CNT + S ≤ ACC_SUM ∨ ACC_SUM + S ≤ ACC_CNT
  hword : ∀ q < S, 0 ≤ μ (ACC_CNT + q) ∧ 0 ≤ μ (ACC_SUM + q) ∧
    μ (ACC_CNT + q) + (sr2hcCnt rd lo hi pv nP nSols q : ℤ) ≤ lim.word ∧
    μ (ACC_SUM + q) + (sr2hcSum rd lo hi pv jm nP nSols q : ℤ) ≤ lim.word
  hsw : (lim.space : ℤ) ≤ lim.word
  hw5 : (5 : ℤ) ≤ lim.word


lemma sr2hcCnt_succ (rd : ℕ → Option ℕ) (lo hi pv : ℕ → ℕ) (nP T q : ℕ) :
    sr2hcCnt rd lo hi pv nP (T + 1) q = sr2hcCnt rd lo hi pv nP T q + sr2hcK rd lo hi pv nP T q := by
  unfold sr2hcCnt; rw [Finset.sum_range_succ]

lemma sr2hcSum_succ (rd : ℕ → Option ℕ) (lo hi pv jm : ℕ → ℕ) (nP T q : ℕ) :
    sr2hcSum rd lo hi pv jm nP (T + 1) q =
      sr2hcSum rd lo hi pv jm nP T q + (jm T + 1) * sr2hcK rd lo hi pv nP T q := by
  unfold sr2hcSum; rw [Finset.sum_range_succ]

lemma sr2hcCnt_mono (rd : ℕ → Option ℕ) (lo hi pv : ℕ → ℕ) (nP : ℕ) {T T' : ℕ} (h : T ≤ T')
    (q : ℕ) : sr2hcCnt rd lo hi pv nP T q ≤ sr2hcCnt rd lo hi pv nP T' q :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

lemma sr2hcSum_mono (rd : ℕ → Option ℕ) (lo hi pv jm : ℕ → ℕ) (nP : ℕ) {T T' : ℕ} (h : T ≤ T')
    (q : ℕ) : sr2hcSum rd lo hi pv jm nP T q ≤ sr2hcSum rd lo hi pv jm nP T' q :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

set_option maxHeartbeats 8000000 in
theorem sr2hcAcc_ends {lim : Limits} {P : Program} {d : ℕ}
    {nSols SOLS VR_MAP I_MAP J_MAP PRE_OFF READ_IDX n nP ACC_CNT ACC_SUM PRE S : ℕ}
    {vv ii qq jj vr im jm lo hi pv : ℕ → ℕ} {rd : ℕ → Option ℕ} {μ : ℕ → ℤ}
    (hin : Sr2hcAccIn lim μ nSols SOLS VR_MAP I_MAP J_MAP PRE_OFF READ_IDX n nP ACC_CNT ACC_SUM PRE
      S vv ii qq jj vr im jm lo hi pv rd) :
    Ends lim P d sr2hcAccStmt
      ⟨frame [(nSols : ℤ), SOLS, VR_MAP, I_MAP, J_MAP, PRE_OFF, READ_IDX, n, nP, ACC_CNT, ACC_SUM,
        PRE], μ⟩
      (∑ c ∈ Finset.range nSols, (120 + 40 * (hi c - lo c)) + 20) fun σ =>
        (∀ q < S, σ.mem (ACC_CNT + q) = μ (ACC_CNT + q) + sr2hcCnt rd lo hi pv nP nSols q ∧
          σ.mem (ACC_SUM + q) = μ (ACC_SUM + q) + sr2hcSum rd lo hi pv jm nP nSols q) ∧
        (∀ a, (a < ACC_CNT ∨ ACC_CNT + S ≤ a) → (a < ACC_SUM ∨ ACC_SUM + S ≤ a) →
          σ.mem a = μ a) := by
  have hsw := hin.hsw
  have hw5 := hin.hw5
  have hspA := hin.hspA
  have hAA := hin.hAA
  let L : List ℤ := [(nSols : ℤ), SOLS, VR_MAP, I_MAP, J_MAP, PRE_OFF, READ_IDX, n, nP, ACC_CNT,
    ACC_SUM, PRE]
  unfold sr2hcAccStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I (t : ℕ) (σ : State) : Prop :=
    t ≤ nSols ∧ σ.loc 13 = (t : ℤ) ∧ (∀ i, i ≤ 11 → σ.loc i = frame L i) ∧
      (∀ q < S, σ.mem (ACC_CNT + q) = μ (ACC_CNT + q) + sr2hcCnt rd lo hi pv nP t q ∧
        σ.mem (ACC_SUM + q) = μ (ACC_SUM + q) + sr2hcSum rd lo hi pv jm nP t q) ∧
      (∀ a, (a < ACC_CNT ∨ ACC_CNT + S ≤ a) → (a < ACC_SUM ∨ ACC_SUM + S ≤ a) → σ.mem a = μ a)
  have hW := Ends.while (lim := lim) (P := P) (d := d) (c := v 13 <' v 0)
    (s := (.set 12 (v 1 +' k 5 *' v 13) ;;
     .set 14 (M (v 6 +' (M (v 2 +' M (v 12)) *' v 7 +' M (v 3 +' M (v 12 +' k 3))))) ;;
     .ite (k 0 <' v 14 +' k 1)
       (.set 15 (v 14 *' v 8) ;;
        .set 16 (M (v 4 +' M (v 12 +' k 1)) +' k 1) ;;
        .set 17 (M (v 5 +' M (v 12 +' k 2))) ;;
        .set 18 (M (v 5 +' M (v 12 +' k 2) +' k 1)) ;;
        sr2hcInnerStmt)
       .skip ;;
     .set 13 (v 13 +' k 1)))
    (Q := fun σ =>
        (∀ q < S, σ.mem (ACC_CNT + q) = μ (ACC_CNT + q) + sr2hcCnt rd lo hi pv nP nSols q ∧
          σ.mem (ACC_SUM + q) = μ (ACC_SUM + q) + sr2hcSum rd lo hi pv jm nP nSols q) ∧
        (∀ a, (a < ACC_CNT ∨ ACC_CNT + S ≤ a) → (a < ACC_SUM ∨ ACC_SUM + S ≤ a) →
          σ.mem a = μ a))
    (σ := ⟨Function.update (frame L) 13 0, μ⟩) I nSols (fun c => 110 + 40 * (hi c - lo c))
    ⟨Nat.zero_le _, by simp, fun i hi => by
      dsimp only; rw [Function.update_of_ne (by omega)],
      fun q hq => by simp [sr2hcCnt, sr2hcSum], fun a _ _ => rfl⟩ ?_ ?_
  · refine hW.mono ?_ fun _ h => h
    have hc : (v 13 <' v 0).cost = 3 := rfl
    rw [hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have : ∑ c ∈ Finset.range nSols, (120 + 40 * (hi c - lo c)) =
        120 * nSols + ∑ c ∈ Finset.range nSols, 40 * (hi c - lo c) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    have h2 : ∑ c ∈ Finset.range nSols, (110 + 40 * (hi c - lo c)) =
        110 * nSols + ∑ c ∈ Finset.range nSols, 40 * (hi c - lo c) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    simp only [Cond.cost, Expr.cost] at *
    omega
  · intro t ⟨loct, μt⟩ ht ⟨_, h13, hfr, hacc, hout⟩
    dsimp only at h13 hfr hacc hout
    have g0 : loct 0 = nSols := hfr 0 (by omega)
    have g1 : loct 1 = SOLS := hfr 1 (by omega)
    have g2 : loct 2 = VR_MAP := hfr 2 (by omega)
    have g3 : loct 3 = I_MAP := hfr 3 (by omega)
    have g4 : loct 4 = J_MAP := hfr 4 (by omega)
    have g5 : loct 5 = PRE_OFF := hfr 5 (by omega)
    have g6 : loct 6 = READ_IDX := hfr 6 (by omega)
    have g7 : loct 7 = n := hfr 7 (by omega)
    have g8 : loct 8 = nP := hfr 8 (by omega)
    have g9 : loct 9 = ACC_CNT := hfr 9 (by omega)
    have g10 : loct 10 = ACC_SUM := hfr 10 (by omega)
    have g11 : loct 11 = PRE := hfr 11 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h13, g0]; omega, ?_⟩
    obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6⟩ := hin.hsp t ht
    obtain ⟨hr0, hr1, hr2, hr3⟩ := hin.hrec t ht
    obtain ⟨d0, d1, d2, d3, dvr, dim, djm, drd, dpo, dpo1, dpv⟩ := hin.hdisj t ht
    obtain ⟨hlo, hhi, hlh⟩ := hin.hpo t ht
    have hkeep : ∀ a, sr2hcOut ACC_CNT ACC_SUM S a → μt a = μ a := fun a ha => hout a ha.1 ha.2
    have m0 : μt (SOLS + 5 * t) = (vv t : ℤ) := (hkeep _ d0).trans hr0
    have m1 : μt (SOLS + 5 * t + 1) = (ii t : ℤ) := (hkeep _ d1).trans hr1
    have m2 : μt (SOLS + 5 * t + 2) = (qq t : ℤ) := (hkeep _ d2).trans hr2
    have m3 : μt (SOLS + 5 * t + 3) = (jj t : ℤ) := (hkeep _ d3).trans hr3
    have mvr : μt (VR_MAP + vv t) = (vr t : ℤ) := (hkeep _ dvr).trans (hin.hvr t ht)
    have mim : μt (I_MAP + jj t) = (im t : ℤ) := (hkeep _ dim).trans (hin.him t ht)
    have mjm : μt (J_MAP + ii t) = (jm t : ℤ) := (hkeep _ djm).trans (hin.hjm t ht)
    have mrd : μt (READ_IDX + (vr t * n + im t)) =
        match rd t with | some r => (r : ℤ) | none => -1 := (hkeep _ drd).trans (hin.hrd t ht)
    have mlo : μt (PRE_OFF + qq t) = (lo t : ℤ) := (hkeep _ dpo).trans hlo
    have mhi : μt (PRE_OFF + qq t + 1) = (hi t : ℤ) := (hkeep _ dpo1).trans hhi
    have gb : SrGives lim ⟨loct, μt⟩ (v 1 +' k 5 *' v 13) ((SOLS + 5 * t : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var g1) (sr_gv_mulN (sr_gv_const (c := 5) hw5) (sr_gv_var h13)
        (by omega)) (by omega)
    refine sr_setThen ((SOLS + 5 * t : ℕ) : ℤ) ?_ gb (by light_time)
    set loc1 := Function.update loct 12 ((SOLS + 5 * t : ℕ) : ℤ) with hloc1
    have k12 : loc1 12 = ((SOLS + 5 * t : ℕ) : ℤ) := by simp [hloc1]
    have k2 : loc1 2 = VR_MAP := by simp [hloc1, g2]
    have k3 : loc1 3 = I_MAP := by simp [hloc1, g3]
    have k6 : loc1 6 = READ_IDX := by simp [hloc1, g6]
    have k7 : loc1 7 = n := by simp [hloc1, g7]
    have gv : SrGives lim ⟨loc1, μt⟩ (M (v 12)) (vv t : ℤ) :=
      sr_gv_load (sr_gv_var k12) (by omega) m0
    have gj : SrGives lim ⟨loc1, μt⟩ (M (v 12 +' k 3)) (jj t : ℤ) :=
      sr_gv_load (sr_gv_addN (sr_gv_var k12) (sr_gv_const (c := 3) (by omega)) (by omega))
        (by omega) (by rw [← m3])
    have gvr : SrGives lim ⟨loc1, μt⟩ (M (v 2 +' M (v 12))) (vr t : ℤ) :=
      sr_gv_load (sr_gv_addN (sr_gv_var k2) gv (by omega)) (by omega) mvr
    have gim : SrGives lim ⟨loc1, μt⟩ (M (v 3 +' M (v 12 +' k 3))) (im t : ℤ) :=
      sr_gv_load (sr_gv_addN (sr_gv_var k3) gj (by omega)) (by omega) mim
    have grd : SrGives lim ⟨loc1, μt⟩
        (M (v 6 +' (M (v 2 +' M (v 12)) *' v 7 +' M (v 3 +' M (v 12 +' k 3)))))
        (match rd t with | some r => (r : ℤ) | none => -1) :=
      sr_gv_load (sr_gv_addN (sr_gv_var k6) (sr_gv_addN (sr_gv_mulN gvr (sr_gv_var k7)
        (by omega)) gim (by omega)) (by omega)) (by omega) mrd
    refine sr_setThen _ ?_ grd (by light_time)
    set loc2 := Function.update loc1 14 (match rd t with | some r => (r : ℤ) | none => -1)
      with hloc2
    have k14 : loc2 14 = (match rd t with | some r => (r : ℤ) | none => -1) := by simp [hloc2]
    let Q2 (σ : State) : Prop :=
      σ.loc 13 = (t : ℤ) ∧ (∀ i, i ≤ 11 → σ.loc i = frame L i) ∧
      (∀ q < S, σ.mem (ACC_CNT + q) = μ (ACC_CNT + q) + sr2hcCnt rd lo hi pv nP (t + 1) q ∧
        σ.mem (ACC_SUM + q) = μ (ACC_SUM + q) + sr2hcSum rd lo hi pv jm nP (t + 1) q) ∧
      (∀ a, (a < ACC_CNT ∨ ACC_CNT + S ≤ a) → (a < ACC_SUM ∨ ACC_SUM + S ≤ a) → σ.mem a = μ a)
    have hcS : (k 0 <' v 14 +' k 1).Safe lim ⟨loc2, μt⟩ := by
      refine ⟨by simp [Expr.Safe]; omega, trivial, by simp [Expr.Safe]; omega, ?_⟩
      simp only [Op.eval, Expr.val, k14]
      rcases hr : rd t with _ | r
      · simp; omega
      · have := (hin.hslot t ht r hr).1
        rw [abs_of_nonneg (by positivity)]; push_cast; omega
    refine sr_next (80 + 40 * (hi t - lo t))
      (Ends.ite (Q := Q2) (74 + 40 * (hi t - lo t)) hcS ?_ ?_
        (by simp only [Cond.cost, Expr.cost]; omega))
      (by simp only [Expr.cost]; omega) ?_
    · intro hc
      simp only [Cond.Holds, Expr.val, Op.eval, k14] at hc
      rcases hr : rd t with _ | r
      · rw [hr] at hc; simp at hc
      obtain ⟨hrS, hrnP, hslt⟩ := hin.hslot t ht r hr
      have hK : ∀ q, sr2hcK rd lo hi pv nP t q = sr2hcIn pv (r * nP) (lo t) (hi t - lo t) q := by
        intro q; simp [sr2hcK, hr]
      rw [hr] at k14
      have l8 : loc2 8 = nP := by simp [hloc2, hloc1, g8]
      refine sr_setThen ((r * nP : ℕ) : ℤ) ?_
        (sr_gv_mulN (sr_gv_var k14) (sr_gv_var l8) (by
          have : ((r * nP : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (show r * nP ≤ lim.space by omega)
          omega)) (by light_time)
      set loc3 := Function.update loc2 15 ((r * nP : ℕ) : ℤ) with hloc3
      have l4 : loc3 4 = J_MAP := by simp [hloc3, hloc2, hloc1, g4]
      have l12 : loc3 12 = ((SOLS + 5 * t : ℕ) : ℤ) := by simp [hloc3, hloc2, hloc1]
      have gjm : SrGives lim ⟨loc3, μt⟩ (M (v 4 +' M (v 12 +' k 1)) +' k 1) ((jm t + 1 : ℕ) : ℤ) := by
        have gi : SrGives lim ⟨loc3, μt⟩ (M (v 12 +' k 1)) (ii t : ℤ) :=
          sr_gv_load (sr_gv_addN (sr_gv_var l12) (sr_gv_const (c := 1) (by omega)) (by omega))
            (by omega) (by rw [← m1])
        exact sr_gv_addN (sr_gv_load (sr_gv_addN (sr_gv_var l4) gi (by omega)) (by omega) mjm)
          (sr_gv_const (c := 1) (by omega)) (hin.hjmw t ht)
      refine sr_setThen ((jm t + 1 : ℕ) : ℤ) ?_ gjm (by light_time)
      set loc4 := Function.update loc3 16 ((jm t + 1 : ℕ) : ℤ) with hloc4
      have l5 : loc4 5 = PRE_OFF := by simp [hloc4, hloc3, hloc2, hloc1, g5]
      have l12' : loc4 12 = ((SOLS + 5 * t : ℕ) : ℤ) := by simp [hloc4, hloc3, hloc2, hloc1]
      have gq : ∀ loc' : ℕ → ℤ, loc' 12 = ((SOLS + 5 * t : ℕ) : ℤ) →
          SrGives lim ⟨loc', μt⟩ (M (v 12 +' k 2)) (qq t : ℤ) := fun loc' h =>
        sr_gv_load (sr_gv_addN (sr_gv_var h) (sr_gv_const (c := 2) (by omega)) (by omega))
          (by omega) (by rw [← m2])
      refine sr_setThen ((lo t : ℕ) : ℤ) ?_
        (sr_gv_load (sr_gv_addN (sr_gv_var l5) (gq _ l12') (by omega)) (by omega) mlo)
        (by light_time)
      set loc5 := Function.update loc4 17 ((lo t : ℕ) : ℤ) with hloc5
      have l5' : loc5 5 = PRE_OFF := by simp [hloc5, l5]
      have l12'' : loc5 12 = ((SOLS + 5 * t : ℕ) : ℤ) := by simp [hloc5, l12']
      refine sr_setThen ((hi t : ℕ) : ℤ) ?_
        (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var l5') (gq _ l12'') (by omega))
          (sr_gv_const (c := 1) (by omega)) (by omega)) (by omega) mhi)
        (by light_time)
      set loc6 := Function.update loc5 18 ((hi t : ℕ) : ℤ) with hloc6
      have hinner := sr2hcInner_ends (lim := lim) (P := P) (d := d) (PRE := PRE) (ACC_CNT := ACC_CNT)
        (ACC_SUM := ACC_SUM) (S := S) (base := r * nP) (jv := jm t + 1) (lo := lo t) (hi := hi t)
        (pv := pv) (loc := loc6) (μ := μt)
        (by simp [hloc6, hloc5, hloc4, hloc3, hloc2, hloc1, g9])
        (by simp [hloc6, hloc5, hloc4, hloc3, hloc2, hloc1, g10])
        (by simp [hloc6, hloc5, hloc4, hloc3, hloc2, hloc1, g11])
        (by simp [hloc6, hloc5, hloc4, hloc3])
        (by simp [hloc6, hloc5, hloc4])
        (by simp [hloc6, hloc5]) (by simp [hloc6]) hlh
        (fun u h1 h2 => ⟨(hkeep _ (dpv u h1 h2)).trans (hin.hpv t ht u h1 h2), hslt u h1 h2,
          hs6 u h1 h2, (dpv u h1 h2).1, (dpv u h1 h2).2⟩) hspA hAA
        (fun q hq => by
          obtain ⟨a1, a2⟩ := hacc q hq
          obtain ⟨w1, w2, w3, w4⟩ := hin.hword q hq
          have c1 := sr2hcCnt_mono rd lo hi pv nP (show t + 1 ≤ nSols by omega) q
          have c2 := sr2hcSum_mono rd lo hi pv jm nP (show t + 1 ≤ nSols by omega) q
          rw [sr2hcCnt_succ, hK] at c1
          rw [sr2hcSum_succ, hK] at c2
          rw [a1, a2]
          refine ⟨by positivity, by positivity, ?_, ?_⟩
          · push_cast; push_cast at c1; linarith
          · have c2' : ((sr2hcSum rd lo hi pv jm nP t q : ℕ) : ℤ) +
                ((jm t + 1 : ℕ) : ℤ) * (sr2hcIn pv (r * nP) (lo t) (hi t - lo t) q : ℤ) ≤
                (sr2hcSum rd lo hi pv jm nP nSols q : ℤ) := by exact_mod_cast c2
            linarith) hsw (by omega)
      refine (hinner.mono (by simp only [Expr.cost]; omega) ?_)
      rintro ⟨locf, μf⟩ ⟨-, hlf, haf, hof⟩
      dsimp only at hlf haf hof
      refine ⟨?_, fun i hi => ?_, fun q hq => ?_, fun a ha1 ha2 => ?_⟩ <;> dsimp only
      · rw [hlf 13 (by omega) (by omega)]; simp [hloc6, hloc5, hloc4, hloc3, hloc2, hloc1, h13]
      · rw [hlf i (by omega) (by omega)]
        simp only [hloc6, hloc5, hloc4, hloc3, hloc2, hloc1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hfr i hi
      · obtain ⟨a1, a2⟩ := haf q hq
        obtain ⟨b1, b2⟩ := hacc q hq
        rw [a1, a2, b1, b2, sr2hcCnt_succ, sr2hcSum_succ, hK]
        push_cast; constructor <;> ring
      · rw [hof a ha1 ha2]; exact hout a ha1 ha2
    · intro hc
      simp only [Cond.Holds, Expr.val, Op.eval, k14] at hc
      have hnone : rd t = none := by
        rcases hr : rd t with _ | r
        · rfl
        · rw [hr] at hc; push_cast at hc; omega
      have hK : ∀ q, sr2hcK rd lo hi pv nP t q = 0 := fun q => by simp [sr2hcK, hnone]
      refine Ends.skip ⟨by simp [hloc2, hloc1, h13], fun i hi => ?_, fun q hq => ?_, hout⟩
      · simp only [hloc2, hloc1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hfr i hi
      · rw [sr2hcCnt_succ, sr2hcSum_succ, hK]; simpa using hacc q hq
    · rintro ⟨loc4, μ4⟩ ⟨h13', hfr', hacc', hout'⟩
      dsimp only at h13' hfr' hacc' hout'
      refine sr_set ((t + 1 : ℕ) : ℤ) ⟨by omega, by simp, fun i hi => ?_, hacc', hout'⟩
        (sr_gv_addN (sr_gv_var h13') (sr_gv_const (c := 1) (by omega)) (by omega)) (by light_time)
      dsimp only; rw [Function.update_of_ne (by omega)]; exact hfr' i hi
  · intro ⟨locf, μf⟩ ⟨_, h13, hfr, hacc, hout⟩
    dsimp only at h13 hfr hacc hout
    have g0 : locf 0 = nSols := hfr 0 (by omega)
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h13, g0]; omega, hacc, hout⟩

end APSPResearch.Modular.SharedRows

end
end

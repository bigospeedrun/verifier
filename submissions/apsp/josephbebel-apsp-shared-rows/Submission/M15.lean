module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.Ring
public meta import Lean
public import Submission.M10
public import Submission.M12
public import Submission.M13
public import Submission.M9
set_option autoImplicit true
set_option maxHeartbeats 800000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Parameter and numerical refinements (c) 2026 Joshua Wharton, QFEX.
Author of modifications: Joshua Wharton <joshua@qfex.com>
-/

section

/-!
# Problems, solvers, and the interpretation of "is solved in time T" in the light language

A *task* is a problem together with a calling convention: which arguments a procedure gets, what the
memory holds when it is called, and what the result and the memory have to be when it returns.
`Solves task P p T need` says that procedure number `p` of the program `P` solves the task within
`T` steps, if the limits of the run allow for `need`.  A reduction of the paper is a *host*: a
procedure that calls an arbitrary solver of another task.

Conventions.

* A solver gets sizes, a bound `U` on the absolute values of the numbers, the addresses of its
  arrays, and as last argument the free pointer `fr`.  All inputs and outputs lie below `fr`.  The
  solver may write its output segments and any cell from `fr` on, and no other cell.  Nothing is
  assumed about the cells from `fr` on, so a solver can be called again and again.
* A solver has to be correct for every valid bound `U` that it is given.
* A solver is a pair of a program and a procedure number.  What is proved about it holds for every
  program that begins with this program, so a host appends its own procedures.

A `Task` is a problem whose time and need depend on a size and a bound.  `TaskN` and `SolvesN` are
the same notions with a list of parameters.
-/

@[expose] public section

namespace Light

open ThreeSumApsp

/-! ## Limits -/

/-- What a run needs: the largest absolute value it forms, the number of cells it uses from the free
pointer on, and the number of levels of calls below the procedure. -/
structure Need : Type where
  word : ℕ
  cells : ℕ
  depth : ℕ

/-- The limits allow for the need of a procedure that is called at depth `d` with the free pointer
`fr`.  An address always fits in a word. -/
structure Need.Ok (r : Need) (lim : Limits) (fr d : ℕ) : Prop where
  word : (r.word : ℤ) ≤ lim.word
  cells : fr + r.cells ≤ lim.space
  space : (lim.space : ℤ) ≤ lim.word
  depth : d + r.depth ≤ lim.depth

/-- A smaller need is allowed for if a larger one is, also with a larger free pointer and at a
larger depth if the sums are not larger. -/
theorem Need.Ok.mono {r r' : Need} {lim : Limits} {fr fr' d d' : ℕ} (h : r.Ok lim fr d)
    (hw : r'.word ≤ r.word) (hc : fr' + r'.cells ≤ fr + r.cells)
    (hd : d' + r'.depth ≤ d + r.depth) : r'.Ok lim fr' d' :=
  ⟨le_trans (by exact_mod_cast hw) h.word, hc.trans h.cells, h.space, hd.trans h.depth⟩

/-- A need that depends on a size and a bound is polynomially bounded in the two: by
`2^s ((n + 1) (U + 1))^k`. -/
def PolyNeed (need : ℕ → ℕ → Need) : Prop :=
  ∃ s k : ℕ, ∀ n U : ℕ, (need n U).word ≤ polyBound s k [n, U] ∧ (need n U).cells ≤
    polyBound s k [n, U] ∧
    (need n U).depth ≤ polyBound s k [n, U]

/-! ## Specifications of single routines -/

/-- A list below fr stays where it is if nothing below fr changes. -/
theorem Seg.of_kept {μ μ' : ℕ → ℤ} {a fr : ℕ} {l : List ℤ} (h : Seg μ a l) (hk : Kept μ μ' fr)
    (hle : a + l.length ≤ fr) : Seg μ' a l :=
  h.of_sameOn hk fun i hi => show a + i < fr by omega

/-! ## Tasks and solvers -/

/-- A problem with a calling convention. -/
structure Task : Type 1 where
  /-- The instances, as they lie in the memory: sizes, bound, addresses, contents. -/
  Inst : Type
  /-- The size of an instance. -/
  size : Inst → ℕ
  /-- The bound on the absolute values of its numbers that is handed to the solver. -/
  bound : Inst → ℕ
  /-- The arguments of the call, without the free pointer, which comes last. -/
  args : Inst → List ℤ
  /-- The instance is valid, and it lies in the memory below the free pointer. -/
  Pre : Inst → (ℕ → ℤ) → ℕ → Prop
  /-- The result and the final memory are right.  (That the cells below the free pointer are
  otherwise unchanged is part of this.) -/
  Post : Inst → (ℕ → ℤ) → ℕ → ℤ → (ℕ → ℤ) → Prop

/-- **Procedure `p` of the program `P` solves the task** within `T (size) (bound)` steps, whenever
the limits allow for `need (size) (bound)`; and so it does in every program that begins with `P`. -/
def Solves (task : Task) (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (need : ℕ → ℕ → Need) : Prop :=
  ∃ body, P[p]? = some body ∧
    ∀ (R : Program) (lim : Limits) (d : ℕ) (x : task.Inst) (μ : ℕ → ℤ) (fr : ℕ), task.Pre x μ fr →
      (need (task.size x) (task.bound x)).Ok lim fr d →
      Ends lim (P ++ R) d body ⟨frame (task.args x ++ [(fr : ℤ)]), μ⟩
        (T (task.size x) (task.bound x))
        fun σ' => task.Post x μ fr (σ'.loc 0) σ'.mem

/-- A solver stays a solver when procedures are appended to its program. -/
theorem Solves.append {task : Task} {P : Program} {p : ℕ} {T : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (h : Solves task P p T need) (R : Program) : Solves task (P ++ R) p T need := by
  obtain ⟨body, hp, hb⟩ := h
  refine ⟨body, getElem?_append_of_eq_some hp R, fun R' lim d x μ fr hpre hok => ?_⟩
  rw [List.append_assoc]
  exact hb (R ++ R') lim d x μ fr hpre hok

/-- **A solver meets the specification that its task prescribes**, in every program that begins with
its program. -/
theorem Solves.meets {task : Task} {P₀ : Program} {p : ℕ} {T₀ : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (h : Solves task P₀ p T₀ need) (R : Program) {lim : Limits} {d : ℕ} (x : task.Inst) {μ : ℕ → ℤ}
    (fr : ℕ) (hpre : task.Pre x μ fr) (hok : (need (task.size x) (task.bound x)).Ok lim fr d) :
    Meets lim (P₀ ++ R) p d (task.args x ++ [(fr : ℤ)]) μ (T₀ (task.size x) (task.bound x))
      (task.Post x μ fr) := by
  obtain ⟨body, hp, hb⟩ := h
  exact ⟨body, getElem?_append_of_eq_some hp R, hb R lim d x μ fr hpre hok⟩

/-- "The task is solved in time `T`", for a real-valued `T` whose second argument is an upper bound
on the numbers: some solver with a polynomially bounded need takes at most `T n u` steps on every
instance of size `n ≥ 1` with a bound `1 ≤ U ≤ u`. -/
def SolvedIn (task : Task) (T : ℕ → ℝ → ℝ) : Prop :=
  ∃ (P : Program) (p : ℕ) (Tn : ℕ → ℕ → ℕ) (need : ℕ → ℕ → Need), PolyNeed need ∧
    Solves task P p Tn need ∧
    ∀ (n U : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ U → (U : ℝ) ≤ u → (Tn n U : ℝ) ≤ T n u

/-- A larger bound on the running time is still a bound on the running time. -/
theorem SolvedIn.mono {task : Task} {T T' : ℕ → ℝ → ℝ} (h : SolvedIn task T)
    (hT : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ u → T n u ≤ T' n u) : SolvedIn task T' := by
  obtain ⟨P, p, Tn, need, h1, h2, h3⟩ := h
  refine ⟨P, p, Tn, need, h1, h2, fun n U u hn hU hu => (h3 n U u hn hU hu).trans (hT n u hn ?_)⟩
  exact le_trans (by exact_mod_cast hU) hu

/-- The largest time `Tn n U` for a bound `U ≤ u`.  A program has a natural number as the bound on
its numbers, and a claim on running times a real number. -/
noncomputable def timeUpTo (Tn : ℕ → ℕ → ℕ) (n : ℕ) (u : ℝ) : ℝ :=
  ((Finset.range (⌊u⌋₊ + 1)).sup (Tn n) : ℕ)

theorem le_timeUpTo (Tn : ℕ → ℕ → ℕ) (n : ℕ) {U : ℕ} {u : ℝ} (hu : (U : ℝ) ≤ u) :
    (Tn n U : ℝ) ≤ timeUpTo Tn n u :=
  Nat.cast_le.2 (Finset.le_sup (f := Tn n)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hu))))

/-- What bounds the time for every natural number `U ≤ u` bounds `timeUpTo`.  For a negative `u`
there is still `U = 0`. -/
theorem timeUpTo_le {Tn : ℕ → ℕ → ℕ} {n : ℕ} {u B : ℝ}
    (h : ∀ U : ℕ, (U : ℝ) ≤ max u 0 → (Tn n U : ℝ) ≤ B) : timeUpTo Tn n u ≤ B := by
  obtain ⟨U, hU, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range (⌊u⌋₊ + 1))
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ (Tn n)
  rw [timeUpTo, hsup]
  refine h U ((Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hU))).trans ?_)
  rcases le_total 0 u with hu | hu
  · exact (Nat.floor_le hu).trans (le_max_left u 0)
  · rw [Nat.floor_of_nonpos hu, Nat.cast_zero]
    exact le_max_right u 0

/-- A solver with a polynomially bounded need solves its task in its own time. -/
theorem Solves.solvedIn {task : Task} {P : Program} {p : ℕ} {Tn : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (hs : Solves task P p Tn need) (hp : PolyNeed need) : SolvedIn task (timeUpTo Tn) :=
  ⟨P, p, Tn, need, hp, hs, fun n _ _ _ _ hu => le_timeUpTo Tn n hu⟩

/-! ## Hosts -/

/-- A host from the task `lower` to the task `upper`: from every solver of `lower` it makes a solver
of `upper`, by appending procedures, whose time and need are given functions of those of the solver,
and whose need stays polynomially bounded. -/
def IsHost (lower upper : Task) (time : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ)
    (need : (ℕ → ℕ → Need) → ℕ → ℕ → Need) : Prop :=
  (∀ (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need), Solves lower P p T r →
    ∃ (R : Program) (p' : ℕ), Solves upper (P ++ R) p' (time T) (need r)) ∧
  ∀ r : ℕ → ℕ → Need, PolyNeed r → PolyNeed (need r)

/-- From a host to a transfer of running times.  What remains is arithmetic: a bound for the host's
time function, given a bound for the solver's. -/
theorem IsHost.solvedIn {lower upper : Task} {time : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ}
    {need : (ℕ → ℕ → Need) → ℕ → ℕ → Need} (h : IsHost lower upper time need) {T T' : ℕ → ℝ → ℝ}
    (hs : SolvedIn lower T)
    (hb : ∀ Tn : ℕ → ℕ → ℕ, (∀ (n U : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ U → (U : ℝ) ≤ u → (Tn n U : ℝ) ≤
    T n u) → ∀ (n U : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ U → (U : ℝ) ≤ u → (time Tn n U : ℝ) ≤ T' n u) :
    SolvedIn upper T' := by
  obtain ⟨P, p, Tn, r, hr, hsol, hT⟩ := hs
  obtain ⟨R, p', hsol'⟩ := h.1 P p Tn r hsol
  exact ⟨P ++ R, p', time Tn, need r, h.2 r hr, hsol', hb Tn hT⟩

/-! ## Tasks with a list of parameters -/

/-- A problem with a calling convention and a list of parameters. -/
structure TaskN : Type 1 where
  /-- The instances, as they lie in the memory. -/
  Inst : Type
  /-- The parameters on which time and need depend. -/
  pars : Inst → List ℕ
  /-- The arguments of the call, without the free pointer, which comes last. -/
  args : Inst → List ℤ
  /-- The instance is valid, and it lies in the memory below the free pointer. -/
  Pre : Inst → (ℕ → ℤ) → ℕ → Prop
  /-- The result and the final memory are right. -/
  Post : Inst → (ℕ → ℤ) → ℕ → ℤ → (ℕ → ℤ) → Prop

/-- Procedure `p` of the program `P` solves the task within `T pars` steps, whenever the limits
allow for `need pars`; and so it does in every program that begins with `P`. -/
def SolvesN (task : TaskN) (P : Program) (p : ℕ) (T : List ℕ → ℕ) (need : List ℕ → Need) : Prop :=
  ∃ body, P[p]? = some body ∧
    ∀ (R : Program) (lim : Limits) (d : ℕ) (x : task.Inst) (μ : ℕ → ℤ) (fr : ℕ), task.Pre x μ fr →
      (need (task.pars x)).Ok lim fr d →
      Ends lim (P ++ R) d body ⟨frame (task.args x ++ [(fr : ℤ)]), μ⟩ (T (task.pars x))
        fun σ' => task.Post x μ fr (σ'.loc 0) σ'.mem

/-- A solver stays a solver when procedures are appended to its program. -/
theorem SolvesN.append {task : TaskN} {P : Program} {p : ℕ} {T : List ℕ → ℕ} {need : List ℕ → Need}
    (h : SolvesN task P p T need) (R : Program) : SolvesN task (P ++ R) p T need := by
  obtain ⟨body, hp, hb⟩ := h
  refine ⟨body, getElem?_append_of_eq_some hp R, fun R' lim d x μ fr hpre hok => ?_⟩
  rw [List.append_assoc]
  exact hb (R ++ R') lim d x μ fr hpre hok

/-- A solver meets the specification of its task, at the depth d at which it runs. -/
theorem SolvesN.meets {task : TaskN} {P₀ : Program} {p : ℕ} {T₀ : List ℕ → ℕ}
    {need : List ℕ → Need} (h : SolvesN task P₀ p T₀ need) (R : Program) {lim : Limits} {d : ℕ}
    (x : task.Inst) {μ : ℕ → ℤ} {fr : ℕ} (hpre : task.Pre x μ fr)
    (hok : (need (task.pars x)).Ok lim fr d) :
    Meets lim (P₀ ++ R) p d (task.args x ++ [(fr : ℤ)]) μ (T₀ (task.pars x))
      (task.Post x μ fr) := by
  obtain ⟨body, hp, hb⟩ := h
  exact ⟨body, getElem?_append_of_eq_some hp R, hb R lim d x μ fr hpre hok⟩

/-- A need that is polynomially bounded in the parameters. -/
def PolyNeedN (need : List ℕ → Need) : Prop :=
  ∃ s k : ℕ, ∀ ps : List ℕ, (need ps).word ≤ polyBound s k ps ∧ (need ps).cells ≤ polyBound s k ps ∧
    (need ps).depth ≤ polyBound s k ps

end Light

end
end

section

/-!
# The problems of the paper as tasks

* The problems for Section 3.4 have a size and a bound (`Task`).
* The problems of Theorem 5 and of Section 3.1 have the parameters `N`, `D`, `w` and `U` (`TaskN`).
  The calling convention is the same: sizes, the bound, the addresses of the arrays, the address of
  the output, and the free pointer last.  The three tasks: the wanted entries of a thin matrix
  product (`thinTask`; Theorem 5 and Corollary 26), #Lop-AE-SparseTri (`lopCountTask`;
  Definition 14) and Lop-AE-SparseTri (`lopDetectTask`; Definition 13).  All three have the same
  instances (`ThinInst`).
* What "solved in time `T`" means for them: `ThinSolvedIn`, `LopSolvedIn`.
-/

@[expose] public section

open ThreeSumApsp

namespace Light

open ThreeSumApsp.Spec

/-! ## The problems for Section 3.4 -/

/-- Three `n × n` matrices of weights in the memory. -/
structure TriInst : Type where
  n : ℕ
  U : ℕ
  ab : ℕ
  bc : ℕ
  ac : ℕ
  AB : List ℤ
  BC : List ℤ
  AC : List ℤ

/-- The three matrices lie below the free pointer, and their entries are bounded by `U`. -/
structure TriInst.Pre (x : TriInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ x.n
  U_pos : 1 ≤ x.U
  lenAB : x.AB.length = x.n * x.n
  lenBC : x.BC.length = x.n * x.n
  lenAC : x.AC.length = x.n * x.n
  segAB : Seg μ x.ab x.AB
  segBC : Seg μ x.bc x.BC
  segAC : Seg μ x.ac x.AC
  leAB : AbsLe x.AB x.U
  leBC : AbsLe x.BC x.U
  leAC : AbsLe x.AC x.U
  belowAB : x.ab + x.n * x.n ≤ fr
  belowBC : x.bc + x.n * x.n ≤ fr
  belowAC : x.ac + x.n * x.n ≤ fr

/-- An instance stays where it is if no cell below the free pointer changes. -/
theorem TriInst.Pre.keep {x : TriInst} {μ μ' : ℕ → ℤ} {fr : ℕ} (h : x.Pre μ fr)
    (hs : Kept μ μ' fr := by light_keep) : x.Pre μ' fr := by
  light_facts h
  exact { h with segAB := h.segAB.keep, segBC := h.segBC.keep, segAC := h.segAC.keep }

/-- The free pointer may grow. -/
theorem TriInst.Pre.mono {x : TriInst} {μ : ℕ → ℤ} {fr fr' : ℕ} (h : x.Pre μ fr) (hfr : fr ≤ fr') :
    x.Pre μ fr' :=
  { h with
    belowAB := h.belowAB.trans hfr
    belowBC := h.belowBC.trans hfr
    belowAC := h.belowAC.trans hfr }

/-- Three matrices one after the other, with the free pointer behind them, are an instance. -/
theorem triPre_of_arrays {n U base : ℕ} {AB BC AC : List ℤ} {μ : ℕ → ℤ} (hn : 1 ≤ n) (hU : 1 ≤ U)
    (hAB : ArrayAt μ base AB (n * n) U (base + 3 * (n * n)))
    (hBC : ArrayAt μ (base + n * n) BC (n * n) U (base + 3 * (n * n)))
    (hAC : ArrayAt μ (base + 2 * (n * n)) AC (n * n) U (base + 3 * (n * n))) :
    (⟨n, U, base, base + n * n, base + 2 * (n * n), AB, BC, AC⟩ : TriInst).Pre μ
      (base + 3 * (n * n)) :=
  ⟨hn, hU, hAB.len, hBC.len, hAC.len, hAB.seg, hBC.seg, hAC.seg, hAB.bound, hBC.bound, hAC.bound,
    hAB.below, hBC.below, hAC.below⟩

/-- **Exact Triangle**: et(n, U, ab, bc, ac, fr) returns 1 if there is a zero triangle and 0 if not.
-/
noncomputable def etTask : Task where
  Inst := TriInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.ab, x.bc, x.ac]
  Pre := TriInst.Pre
  Post x μ fr r μ' := r = flag (triOf x.n x.AB x.BC x.AC).HasZeroTriangle ∧ Kept μ μ' fr

/-- **Negative Triangle**: nt(n, U, ab, bc, ac, fr) returns 1 if there is a negative triangle and 0
if not. -/
noncomputable def ntTask : Task where
  Inst := TriInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.ab, x.bc, x.ac]
  Pre := TriInst.Pre
  Post x μ fr r μ' := r = flag (triOf x.n x.AB x.BC x.AC).HasNegativeTriangle ∧ Kept μ μ' fr

/-- A list of `N` numbers in the memory. -/
structure VecInst : Type where
  N : ℕ
  U : ℕ
  a : ℕ
  X : List ℤ

/-- The list lies below the free pointer, and its entries are bounded by `U`. -/
structure VecInst.Pre (x : VecInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  N_pos : 1 ≤ x.N
  U_pos : 1 ≤ x.U
  len : x.X.length = x.N
  seg : Seg μ x.a x.X
  le : AbsLe x.X x.U
  below : x.a + x.N ≤ fr

/-- **Convolution-3SUM**: c3(N, U, x, fr) returns 1 if `x_i + x_j = x_{i+j}` for some `i`, `j`, and
0 if not. -/
noncomputable def c3Task : Task where
  Inst := VecInst
  size x := x.N
  bound x := x.U
  args x := [x.N, x.U, x.a]
  Pre := VecInst.Pre
  Post x μ fr r μ' := r = flag (Convolution3SUM (vecOf x.N x.X)) ∧ Kept μ μ' fr

/-- **3SUM**: s3(n, U, x, fr) returns 1 if three of the numbers, at different positions, sum to 0,
and 0 if not. -/
noncomputable def s3Task : Task where
  Inst := VecInst
  size x := x.N
  bound x := x.U
  args x := [x.N, x.U, x.a]
  Pre := VecInst.Pre
  Post x μ fr r μ' := r = flag (ThreeSum (vecOf x.N x.X)) ∧ Kept μ μ' fr

/-- Two `n × n` matrices in the memory, and the place for a third. -/
structure MatInst : Type where
  n : ℕ
  U : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  A : List ℤ
  B : List ℤ

/-- The two matrices and the place for the product lie below the free pointer; the place for the
product does not meet the two matrices. -/
structure MatInst.Pre (x : MatInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ x.n
  U_pos : 1 ≤ x.U
  lenA : x.A.length = x.n * x.n
  lenB : x.B.length = x.n * x.n
  segA : Seg μ x.a x.A
  segB : Seg μ x.b x.B
  leA : AbsLe x.A x.U
  leB : AbsLe x.B x.U
  belowA : x.a + x.n * x.n ≤ fr
  belowB : x.b + x.n * x.n ≤ fr
  belowC : x.c + x.n * x.n ≤ fr
  apartA : Apart x.a (x.n * x.n) x.c (x.n * x.n)
  apartB : Apart x.b (x.n * x.n) x.c (x.n * x.n)

/-- **The (min,+)-product**: mp(n, U, a, b, c, fr) writes the product of the matrices at `a` and `b`
to `c`. -/
def mpTask : Task where
  Inst := MatInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.a, x.b, x.c]
  Pre := MatInst.Pre
  Post x μ fr _ μ' := Seg μ' x.c (minPlusList x.n x.A x.B) ∧ KeptBut μ μ' fr x.c (x.n * x.n)

/-- A directed graph in the memory: adjacency matrix and weights, and the place for the `2n²` cells
of the answer. -/
structure GraphInst : Type where
  n : ℕ
  U : ℕ
  adj : ℕ
  w : ℕ
  out : ℕ
  ADJ : List ℤ
  W : List ℤ

/-- The graph and the place for the answer lie below the free pointer; the graph has no negative
cycle. -/
structure GraphInst.Pre (x : GraphInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ x.n
  U_pos : 1 ≤ x.U
  lenADJ : x.ADJ.length = x.n * x.n
  lenW : x.W.length = x.n * x.n
  segADJ : Seg μ x.adj x.ADJ
  segW : Seg μ x.w x.W
  zeroOne : ∀ e ∈ x.ADJ, e = 0 ∨ e = 1
  leW : AbsLe x.W x.U
  belowADJ : x.adj + x.n * x.n ≤ fr
  belowW : x.w + x.n * x.n ≤ fr
  belowOut : x.out + 2 * (x.n * x.n) ≤ fr
  apartADJ : Apart x.adj (x.n * x.n) x.out (2 * (x.n * x.n))
  apartW : Apart x.w (x.n * x.n) x.out (2 * (x.n * x.n))
  noNegativeCycle : NoNegativeCycle (graphOf x.n x.ADJ x.W)

/-- **APSP**: ap(n, U, adj, w, out, fr) writes two cells for each pair `(i, j)`, at
`out + 2 (i n + j)`: 1 and the distance from `i` to `j` if `j` can be reached from `i`, and 0 in the
first cell if not. -/
def apTask : Task where
  Inst := GraphInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.adj, x.w, x.out]
  Pre := GraphInst.Pre
  Post x μ fr _ μ' :=
    (∃ dist : Fin x.n → Fin x.n → WithTop ℤ, IsDistanceMatrix (graphOf x.n x.ADJ x.W) dist ∧
    ∀ i j : Fin x.n,
      (dist i j = ⊤ → μ' (x.out + 2 * (i.val * x.n + j.val)) = 0) ∧
      ∀ z : ℤ, dist i j = (z : WithTop ℤ) →
        μ' (x.out + 2 * (i.val * x.n + j.val)) = 1 ∧
          μ' (x.out + 2 * (i.val * x.n + j.val) + 1) = z) ∧
    KeptBut μ μ' fr x.out (2 * (x.n * x.n))

/-! ## The thin matrix product and the lopsided triangle problems -/

/-- Matrices `X` (`N × D`) and `Y` (`D × N`), row by row, `w` wanted positions (rows in `WI`,
columns in `WJ`), and the place for `w` answers. -/
structure ThinInst : Type where
  /-- The number of rows of `X` and of columns of `Y`. -/
  N : ℕ
  /-- The number of columns of `X` and of rows of `Y`. -/
  D : ℕ
  /-- The number of wanted positions. -/
  w : ℕ
  /-- The bound on the absolute values of the entries. -/
  U : ℕ
  /-- The address of `X`. -/
  x : ℕ
  /-- The address of `Y`. -/
  y : ℕ
  /-- The address of `WI`. -/
  wi : ℕ
  /-- The address of `WJ`. -/
  wj : ℕ
  /-- The address of the answers. -/
  out : ℕ
  /-- The first matrix, row by row. -/
  X : List ℤ
  /-- The second matrix, row by row. -/
  Y : List ℤ
  /-- The rows of the wanted positions. -/
  WI : List ℕ
  /-- The columns of the wanted positions. -/
  WJ : List ℕ

/-- Everything lies below the free pointer, the entries are bounded by `U`, the positions are
distinct positions of an `N × N` matrix, and the place for the answers meets none of the inputs. -/
structure ThinInst.Pre (x : ThinInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  N_pos : 1 ≤ x.N
  D_pos : 1 ≤ x.D
  U_pos : 1 ≤ x.U
  lenX : x.X.length = x.N * x.D
  lenY : x.Y.length = x.D * x.N
  lenWI : x.WI.length = x.w
  lenWJ : x.WJ.length = x.w
  segX : Seg μ x.x x.X
  segY : Seg μ x.y x.Y
  segWI : SegN μ x.wi x.WI
  segWJ : SegN μ x.wj x.WJ
  leX : AbsLe x.X x.U
  leY : AbsLe x.Y x.U
  ltWI : ∀ i ∈ x.WI, i < x.N
  ltWJ : ∀ j ∈ x.WJ, j < x.N
  nodup : (x.WI.zip x.WJ).Nodup
  belowX : x.x + x.N * x.D ≤ fr
  belowY : x.y + x.D * x.N ≤ fr
  belowWI : x.wi + x.w ≤ fr
  belowWJ : x.wj + x.w ≤ fr
  belowOut : x.out + x.w ≤ fr
  apartX : Apart x.out x.w x.x (x.N * x.D)
  apartY : Apart x.out x.w x.y (x.D * x.N)
  apartWI : Apart x.out x.w x.wi x.w
  apartWJ : Apart x.out x.w x.wj x.w

/-! The ten arguments of a procedure for one of these tasks, as local variables. -/

namespace ThinArg

/-- N. -/
abbrev Rows : ℕ := 0
/-- D. -/
abbrev Cols : ℕ := 1
/-- The number w of wanted positions. -/
abbrev Wanted : ℕ := 2
/-- The bound U on the entries. -/
abbrev Bound : ℕ := 3
/-- The address of X. -/
abbrev AdrX : ℕ := 4
/-- The address of Y. -/
abbrev AdrY : ℕ := 5
/-- The address of the rows of the wanted positions. -/
abbrev AdrWI : ℕ := 6
/-- The address of their columns. -/
abbrev AdrWJ : ℕ := 7
/-- The address of the output. -/
abbrev AdrOut : ℕ := 8
/-- The free pointer. -/
abbrev Free : ℕ := 9

end ThinArg

/-- The entries of both matrices are 0 or 1. -/
def ThinInst.ZeroOne (x : ThinInst) : Prop := (∀ v ∈ x.X, v = 0 ∨ v = 1) ∧ ∀ v ∈ x.Y, v = 0 ∨ v = 1

/-- The entry `(XY)[I, J]`. -/
def thinEntry (N D : ℕ) (X Y : List ℤ) (I J : ℕ) : ℤ :=
  ((List.range D).map fun k => X.getD (I * D + k) 0 * Y.getD (k * N + J) 0).sum

/-- The wanted entries, in the order of the positions. -/
def thinOut (N D : ℕ) (X Y : List ℤ) (WI WJ : List ℕ) : List ℤ :=
  (WI.zip WJ).map fun q => thinEntry N D X Y q.1 q.2

/-- **The wanted entries of a thin matrix product** (Theorem 5, Corollary 26):
`thin(N, D, w, U, x, y, wi, wj, out, fr)`. -/
def thinTask : TaskN where
  Inst := ThinInst
  pars x := [x.N, x.D, x.w, x.U]
  args x := [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out]
  Pre := ThinInst.Pre
  Post x μ fr _ μ' := Seg μ' x.out (thinOut x.N x.D x.X x.Y x.WI x.WJ) ∧ KeptBut μ μ' fr x.out x.w

/-- **#Lop-AE-SparseTri** (Definition 14), the graph given by its two biadjacency matrices: the same
call with `U = 1` on matrices of zeros and ones; the answers are the numbers of common
neighbours. -/
def lopCountTask : TaskN where
  Inst := ThinInst
  pars x := [x.N, x.D, x.w]
  args x := [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out]
  Pre x μ fr := x.Pre μ fr ∧ x.ZeroOne ∧ x.U = 1
  Post x μ fr _ μ' := Seg μ' x.out (thinOut x.N x.D x.X x.Y x.WI x.WJ) ∧ KeptBut μ μ' fr x.out x.w

/-- **Lop-AE-SparseTri** (Definition 13): the answer is 1 if the pair has a common neighbour and 0
if not. -/
def lopDetectTask : TaskN where
  Inst := ThinInst
  pars x := [x.N, x.D, x.w]
  args x := [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out]
  Pre x μ fr := x.Pre μ fr ∧ x.ZeroOne ∧ x.U = 1
  Post x μ fr _ μ' :=
    Seg μ' x.out ((thinOut x.N x.D x.X x.Y x.WI x.WJ).map fun v => if v = 0 then 0 else 1) ∧
      KeptBut μ μ' fr x.out x.w

/-- "The thin matrix product is solved in time `T N D w' u`", where `w'` is an upper bound on the
number `w` of wanted positions and `u` one on the bound `U`. -/
def ThinSolvedIn (T : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∃ (P : Program) (p : ℕ) (Tn : List ℕ → ℕ) (need : List ℕ → Need), PolyNeedN need ∧
    SolvesN thinTask P p Tn need ∧
    ∀ (N D w w' U : ℕ) (u : ℝ), 1 ≤ N → 1 ≤ D → 1 ≤ U → w ≤ w' → (U : ℝ) ≤ u →
      (Tn [N, D, w, U] : ℝ) ≤ T N D w' u

/-- "The task (one of the two lopsided triangle problems) is solved in time `T n D w'`", where `w'`
is an upper bound on the number `w` of query pairs. -/
def LopSolvedIn (task : TaskN) (T : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ (P : Program) (p : ℕ) (Tn : List ℕ → ℕ) (need : List ℕ → Need), PolyNeedN need ∧
    SolvesN task P p Tn need ∧
    ∀ (n D w w' : ℕ), 1 ≤ n → 1 ≤ D → w ≤ w' → (Tn [n, D, w] : ℝ) ≤ T n D w'

end Light

end
end

section

/-!
# "Is solved in time T", read as a statement about programs of the light language

The light language (`Light.Stmt`, `Light.Program`) is a small language with assignments to numbered
locals, loads and stores, `if`, `while` and calls of numbered procedures; a compiler turns its
programs into programs of the word RAM.

The deductions between running-time claims are made for an arbitrary reading `M : DetTimeModel` of
the sentence "is solved by a deterministic algorithm in time T".  Here the sentence is read as: some
procedure of some program of the light language solves the task within that many steps, and its need
(`Light.Need`: the largest number that it forms, the cells that it uses, the depth of its calls) is
polynomially bounded.
-/

@[expose] public section

namespace Light

open ThreeSumApsp ThreeSumApsp.WordRam

/-- The reading of "is solved in time T" by programs of the light language. -/
noncomputable def lightModel : DetTimeModel where
  thinProduct := ThinSolvedIn
  lopCount := LopSolvedIn lopCountTask
  lopDetect := LopSolvedIn lopDetectTask
  exactTriangle := SolvedIn etTask
  negativeTriangle := SolvedIn ntTask
  convolution3SUM := SolvedIn c3Task
  threeSum := SolvedIn s3Task
  minPlusProduct := SolvedIn mpTask
  apsp := SolvedIn apTask

end Light

end
end

section

/-!
# Scanning a piece (the proof of Theorem 17)

"For every query pair that the oracle accepts, scan the piece C_k of its instance for a c with
S(a,b,c) = 0".  The procedure scan (`scanBody`) goes through an interval of vertices `c` for a fixed
pair `(a, b)` (`scan_spec`, `scan_meets`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A truth value as a number: 1 for true, 0 for false. -/
def bit (b : Bool) : ℤ := if b then 1 else 0

theorem flag_eq_bit (b : Bool) : flag (b = true) = bit b := by
  cases b
  · simp [bit, flag_of_not]
  · simp [bit, flag_of]

/-! ## The three arrays of weights -/

/-- What `scan` assumes: the three arrays of `n²` weights of absolute value at most `U` lie in the
memory, an address fits in a word, and so does a sum of three weights. -/
structure Weights (lim : Limits) (μ : ℕ → ℤ) (ab bc ac n U : ℕ) (AB BC AC : List ℤ) : Prop where
  hw : (lim.space : ℤ) ≤ lim.word
  hU : 3 * (U : ℤ) + 1 ≤ lim.word
  arrAB : ArrayAt μ ab AB (n * n) U lim.space
  arrBC : ArrayAt μ bc BC (n * n) U lim.space
  arrAC : ArrayAt μ ac AC (n * n) U lim.space

/-! ## Scanning an interval of vertices -/

namespace Scan

/-- The locals of `scan`.  The arguments: the addresses of the three arrays, `n`, the pair `(a, b)`,
the first vertex `c0` and the number `len` of vertices of the interval.  Then the counter `c`, the
result so far, the weight `w(a,b)`, and the addresses of `w(b, c0)` and of `w(a, c0)`. -/
abbrev AdrAB : ℕ := 0
@[inherit_doc AdrAB] abbrev AdrBC : ℕ := 1
@[inherit_doc AdrAB] abbrev AdrAC : ℕ := 2
@[inherit_doc AdrAB] abbrev Size : ℕ := 3
@[inherit_doc AdrAB] abbrev VtxA : ℕ := 4
@[inherit_doc AdrAB] abbrev VtxB : ℕ := 5
@[inherit_doc AdrAB] abbrev First : ℕ := 6
@[inherit_doc AdrAB] abbrev Len : ℕ := 7
@[inherit_doc AdrAB] abbrev Cnt : ℕ := 8
@[inherit_doc AdrAB] abbrev Hit : ℕ := 9
@[inherit_doc AdrAB] abbrev Wab : ℕ := 10
@[inherit_doc AdrAB] abbrev RowB : ℕ := 11
@[inherit_doc AdrAB] abbrev RowA : ℕ := 12

end Scan

open Scan in
/-- One round of `scan`: if `w(a,b) + w(b, c0 + c) + w(a, c0 + c) = 0` then hit := 1; c := c + 1. -/
def scanRound : Stmt :=
  .ite (v Wab +' M (v RowB +' v Cnt) +' M (v RowA +' v Cnt) =' k 0) (.set Hit (k 1)) .skip ;;
  .set Cnt (v Cnt +' k 1)

open Scan in
/-- scan(ab, bc, ac, n, a, b, c0, len). -/
def scanBody : Stmt :=
  .set Hit (k 0) ;;
  .set Wab (M (v AdrAB +' v VtxA *' v Size +' v VtxB)) ;;
  .set RowB (v AdrBC +' v VtxB *' v Size +' v First) ;;
  .set RowA (v AdrAC +' v VtxA *' v Size +' v First) ;;
  .set Cnt (k 0) ;;
  .while (v Cnt <' v Len) scanRound ;;
  .set 0 (v Hit)

/-- The time of scan. -/
def tScan (len : ℕ) : ℕ := 24 * len + 35

/-- One more vertex in a scan. -/
theorem scanHit_succ (n : ℕ) (AB BC AC : List ℤ) (a b c0 c : ℕ) :
    scanHit n AB BC AC a b c0 (c + 1) = (scanHit n AB BC AC a b c0 c || decide
      (AB.getD (a * n + b) 0 + BC.getD (b * n + c0 + c) 0 + AC.getD (a * n + c0 + c) 0 = 0)) := by
  simp [scanHit, List.range_succ, List.any_append]

/-- One round of `scan`, for the weights `wbc` and `wac` that it reads. -/
theorem scanRound_runs {μ : ℕ → ℤ} {ab bc ac n a b c0 len c rowB rowA U : ℕ} {wab wbc wac : ℤ}
    {hit : Bool} (hw : (lim.space : ℤ) ≤ lim.word) (hU : 3 * (U : ℤ) + 1 ≤ lim.word)
    (hreadB : μ (rowB + c) = wbc) (hreadA : μ (rowA + c) = wac) (hB : rowB + c < lim.space)
    (hA : rowA + c < lim.space) (leAB : |wab| ≤ U) (leBC : |wbc| ≤ U) (leAC : |wac| ≤ U) :
    scanRound.Runs lim ⟨frame [ab, bc, ac, n, a, b, c0, len, c, bit hit, wab, rowB, rowA], μ⟩
      (· = ⟨frame [ab, bc, ac, n, a, b, c0, len, (c + 1 : ℕ),
        bit (hit || decide (wab + wbc + wac = 0)), wab, rowB, rowA], μ⟩) := by
  rw [abs_le] at leAB leBC leAC
  by_cases hz : wab + wbc + wac = 0 <;>
    exact ⟨by
      simp [scanRound, Limits.Addr, abs_le, update_frame_setLocal, hreadB, hreadA, hz]; omega,
      by simp [scanRound, update_frame_setLocal, hreadB, hreadA, hz, bit]⟩

/-- **scan** returns 1 if some `c` in the interval has `S(a,b,c) = 0`, and 0 if not; it changes no
cell. -/
theorem scan_spec {μ : ℕ → ℤ} {ab bc ac n a b c0 len U : ℕ} {AB BC AC : List ℤ}
    (C : Weights lim μ ab bc ac n U AB BC AC) (ha : a < n) (hb : b < n) (hc : c0 + len ≤ n) :
    Ends lim P d scanBody ⟨frame [ab, bc, ac, n, a, b, c0, len], μ⟩ (tScan len) fun σ' =>
      σ'.loc 0 = flag (scanHit n AB BC AC a b c0 len = true) ∧ σ'.mem = μ := by
  light_facts C C.arrAB C.arrBC C.arrAC
  have iab : a * n + b < n * n := Nat.mul_add_lt_mul ha hb
  have ibc : b * n + (c0 + len) ≤ n * n := Nat.mul_add_le_mul hb hc
  have iac : a * n + (c0 + len) ≤ n * n := Nat.mul_add_le_mul ha hc
  -- The weight `w(a,b)` and the addresses of `w(b,c0)` and `w(a,c0)`.
  obtain ⟨wab, hwab⟩ : ∃ z, z = AB.getD (a * n + b) 0 := ⟨_, rfl⟩
  obtain ⟨rowB, hrowB⟩ : ∃ r, r = bc + b * n + c0 := ⟨_, rfl⟩
  obtain ⟨rowA, hrowA⟩ : ∃ r, r = ac + a * n + c0 := ⟨_, rfl⟩
  have hreadAB : μ (ab + (a * n + b)) = wab := (C.arrAB.read iab).trans hwab.symm
  have haddrAB : ((ab : ℤ) + (a : ℤ) * (n : ℤ) + (b : ℤ)).toNat = ab + (a * n + b) := by
    rw [show (ab : ℤ) + (a : ℤ) * (n : ℤ) + (b : ℤ) = ((ab + (a * n + b) : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  have leAB : |wab| ≤ U := hwab ▸ AbsLe.abs_getD_le (Int.natCast_nonneg U) C.arrAB.bound _
  unfold scanBody tScan
  -- hit := 0; wab := ab[a n + b]; rowB := bc + b n + c0; rowA := ac + a n + c0; c := 0
  light_set (0 : ℕ)
  light_set wab using haddrAB, hreadAB
  light_set rowB
  light_set rowA
  light_set (0 : ℕ)
  -- while c < len
  refine Ends.next _ (Ends.whileBlock (fun c σ => σ = ⟨frame [ab, bc, ac, n, a, b, c0, len, c,
    bit (scanHit n AB BC AC a b c0 c), wab, rowB, rowA], μ⟩) len ?start ?round ?done le_rfl)
    (by simp [scanRound]; omega)
  case start => simp [scanHit, bit]
  case round =>
    rintro c _ hcl rfl
    have hreadBC : μ (rowB + c) = BC.getD (b * n + c0 + c) 0 := by
      rw [← C.arrBC.read (by omega), hrowB, Nat.add_assoc bc, Nat.add_assoc bc]
    have hreadAC : μ (rowA + c) = AC.getD (a * n + c0 + c) 0 := by
      rw [← C.arrAC.read (by omega), hrowA, Nat.add_assoc ac, Nat.add_assoc ac]
    refine ⟨by light_side, by light_side, ?_⟩
    rw [scanHit_succ, ← hwab]
    exact scanRound_runs C.hw C.hU hreadBC hreadAC (by omega) (by omega) leAB
      (AbsLe.abs_getD_le (Int.natCast_nonneg U) C.arrBC.bound _)
      (AbsLe.abs_getD_le (Int.natCast_nonneg U) C.arrAC.bound _)
  case done =>
    rintro _ rfl
    -- return hit
    exact ⟨by light_side, by light_side, Ends.setTo (bit (scanHit n AB BC AC a b c0 len))
      ⟨(flag_eq_bit _).symm, rfl⟩ (hT := by simp [scanRound]; omega)⟩

/-- The specification of `scan`, for its callers. -/
theorem scan_meets {p : ℕ} {μ : ℕ → ℤ} {ab bc ac n a b c0 len U : ℕ} {AB BC AC : List ℤ}
    (hP : P[p]? = some scanBody) (C : Weights lim μ ab bc ac n U AB BC AC) (ha : a < n) (hb : b < n)
    (hc : c0 + len ≤ n) :
    Meets lim P p d [ab, bc, ac, n, a, b, c0, len] μ (tScan len) fun r μ' =>
      r = flag (scanHit n AB BC AC a b c0 len = true) ∧ μ' = μ :=
  Meets.of_body hP (scan_spec C ha hb hc)

end Light.Sec3

end
end

section

/-!
# Brute force (the proof of Theorem 19)

In the proof of Theorem 19, "smaller instances are solved by brute force": the procedure brute
(`bruteBody`) scans all of `C` for every pair `(a, b)` (`brute_spec`, `brute_meets`).  It takes at
most `100 n³ + 100` steps (`brute_solves`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Brute force finds a zero triangle if and only if there is one. -/
theorem hasZero_iff (n : ℕ) (AB BC AC : List ℤ) :
    hasZero n AB BC AC = true ↔ (triOf n AB BC AC).HasZeroTriangle := by
  unfold hasZero TriangleInstance.HasZeroTriangle TriangleInstance.IsZeroTriangle TriangleInstance.S
  simp only [List.any_eq_true, List.mem_range, scanHit, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, h⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, by simpa [triOf] using h⟩
  · rintro ⟨a, b, c, h⟩
    exact ⟨a, a.2, b, b.2, c, c.2, by simpa [triOf] using h⟩

/-- Some `b` below `b'` gives a zero triangle with `a`. -/
def bruteRow (n : ℕ) (AB BC AC : List ℤ) (a b' : ℕ) : Bool :=
  (List.range b').any fun b => scanHit n AB BC AC a b 0 n

/-- Some `a` below `a'` is in a zero triangle. -/
def bruteAll (n : ℕ) (AB BC AC : List ℤ) (a' : ℕ) : Bool :=
  (List.range a').any fun a => bruteRow n AB BC AC a n

theorem bruteRow_succ (n : ℕ) (AB BC AC : List ℤ) (a b : ℕ) :
    bruteRow n AB BC AC a (b + 1) = (bruteRow n AB BC AC a b || scanHit n AB BC AC a b 0 n) := by
  simp [bruteRow, List.range_succ, List.any_append]

theorem bruteAll_succ (n : ℕ) (AB BC AC : List ℤ) (a : ℕ) :
    bruteAll n AB BC AC (a + 1) = (bruteAll n AB BC AC a || bruteRow n AB BC AC a n) := by
  simp [bruteAll, List.range_succ, List.any_append]

namespace Brute

/-- The locals of `brute`.  The arguments: `n`, `U`, the addresses of the three arrays, and the free
pointer.  Then the vertices `a` and `b`, the result so far, and the result of a scan. -/
abbrev Size : ℕ := 0
@[inherit_doc Size] abbrev Bound : ℕ := 1
@[inherit_doc Size] abbrev AdrAB : ℕ := 2
@[inherit_doc Size] abbrev AdrBC : ℕ := 3
@[inherit_doc Size] abbrev AdrAC : ℕ := 4
@[inherit_doc Size] abbrev Free : ℕ := 5
@[inherit_doc Size] abbrev VtxA : ℕ := 6
@[inherit_doc Size] abbrev VtxB : ℕ := 7
@[inherit_doc Size] abbrev Hit : ℕ := 8
@[inherit_doc Size] abbrev Res : ℕ := 9

end Brute

open Brute in
/-- One pair `(a, b)`: res := scan(ab, bc, ac, n, a, b, 0, n); if res = 1 then hit := 1. -/
def brutePair (pScan : ℕ) : Stmt :=
  .call pScan [v AdrAB, v AdrBC, v AdrAC, v Size, v VtxA, v VtxB, k 0, v Size] Res ;;
  .ite (v Res =' k 1) (.set Hit (k 1)) .skip

open Brute in
/-- The inner loop of brute: all `b` for one `a`. -/
def bruteInner (pScan : ℕ) : Stmt := Stmt.for VtxB (v Size) (brutePair pScan)

open Brute in
/-- brute(n, U, ab, bc, ac, fr); the parameter is the procedure number of `scan`. -/
def bruteBody (pScan : ℕ) : Stmt :=
  .set Hit (k 0) ;; Stmt.for VtxA (v Size) (bruteInner pScan) ;; .set 0 (v Hit)

/-- The time of brute. -/
def tBrute (n : ℕ) : ℕ := 100 * n ^ 3 + 100

/-- What brute needs: sums of three weights, no cells, one call. -/
def bruteNeed (_n U : ℕ) : Need := ⟨3 * U + 1, 0, 1⟩

/-- An instance of Exact Triangle gives `scan` what it assumes. -/
theorem _root_.Light.TriInst.Pre.weights {x : TriInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr)
    (hok : (bruteNeed x.n x.U).Ok lim fr d) :
    Weights lim μ x.ab x.bc x.ac x.n x.U x.AB x.BC x.AC where
  hw := hok.space
  hU := by exact_mod_cast hok.word
  arrAB := ⟨hpre.lenAB, hpre.segAB, hpre.leAB, hpre.belowAB.trans hok.cells⟩
  arrBC := ⟨hpre.lenBC, hpre.segBC, hpre.leBC, hpre.belowBC.trans hok.cells⟩
  arrAC := ⟨hpre.lenAC, hpre.segAC, hpre.leAC, hpre.belowAC.trans hok.cells⟩

section

variable {pScan : ℕ} {μ : ℕ → ℤ} {ab bc ac n a U fr : ℕ} {AB BC AC : List ℤ}

/-- One pair: the result so far takes the scan for `(a, b)` in. -/
theorem brutePair_spec {b : ℕ} {hit : Bool} {r : ℤ} (hP : P[pScan]? = some scanBody)
    (C : Weights lim μ ab bc ac n U AB BC AC) (hd : d < lim.depth) (ha : a < n) (hb : b < n) :
    Ends lim P d (brutePair pScan) ⟨frame [n, U, ab, bc, ac, fr, a, b, bit hit, r], μ⟩
      (tScan n + 16) fun σ' => ∃ r', σ' = ⟨frame [n, U, ab, bc, ac, fr, a, b,
        bit (hit || scanHit n AB BC AC a b 0 n), r'], μ⟩ := by
  light_facts C C.arrAB C.arrBC C.arrAC
  -- res := scan(ab, bc, ac, n, a, b, 0, n)
  light_call (scan_meets hP C ha hb (c0 := 0) (Nat.zero_add n).le) with _ _ ⟨rfl, rfl⟩
  rw [flag_eq_bit]
  -- if res = 1 then hit := 1
  cases hscan : scanHit n AB BC AC a b 0 n
  · exact Ends.iteLast (fun h => absurd h (by simp [bit])) fun _ => Ends.skip ⟨bit false, by simp⟩
  · exact Ends.iteLast (fun _ => Ends.setTo 1 ⟨bit true, by simp [bit]⟩)
      fun h => absurd h (by simp [bit])

/-- The inner loop: all `b` for one `a`. -/
theorem bruteInner_spec {b₀ r₀ : ℤ} (hP : P[pScan]? = some scanBody)
    (C : Weights lim μ ab bc ac n U AB BC AC) (hd : d < lim.depth) (hn : n ≤ lim.space)
    (ha : a < n) :
    Ends lim P d (bruteInner pScan)
      ⟨frame [n, U, ab, bc, ac, fr, a, b₀, bit (bruteAll n AB BC AC a), r₀], μ⟩
      (n * (24 * n + 59) + 6) fun σ' => ∃ r, σ' = ⟨frame [n, U, ab, bc, ac, fr, a, n,
        bit (bruteAll n AB BC AC (a + 1)), r], μ⟩ := by
  have hw := C.hw
  -- for b < n
  refine Ends.for (fun b σ => ∃ r, σ = ⟨frame [n, U, ab, bc, ac, fr, a, b,
    bit (bruteAll n AB BC AC a || bruteRow n AB BC AC a b), r], μ⟩) n (tScan n + 16)
    ?start ?round ?done ?bound (hT := by simp [tScan]; ring_nf; omega)
  case start => exact ⟨r₀, by simp [update_frame_setLocal, bruteRow]⟩
  case bound =>
    rintro b _ - - ⟨r, rfl⟩
    simp
  case round =>
    rintro b _ hb - ⟨r, rfl⟩
    refine (brutePair_spec hP C hd ha hb).mono le_rfl ?_
    rintro _ ⟨r', rfl⟩
    exact ⟨by simp, r', by simp [update_frame_setLocal, bruteRow_succ, Bool.or_assoc]⟩
  case done =>
    rintro _ - ⟨r, rfl⟩
    exact ⟨r, by rw [bruteAll_succ]⟩

end

/-- The steps of the two loops of brute are within its time. -/
theorem tBrute_ge (n : ℕ) : n * (1 + (n * (24 * n + 59) + 6) + 7) + 10 ≤ tBrute n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tBrute]
  · have hsq : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by omega)
    have hlin : n ≤ n ^ 3 := Nat.le_self_pow (by omega) n
    rw [show n * (1 + (n * (24 * n + 59) + 6) + 7) = 24 * n ^ 3 + 59 * n ^ 2 + 14 * n by ring,
      tBrute]
    omega

/-- **The brute force.**  In any program that holds `scanBody` as its procedure number `pScan`,
`bruteBody pScan` ends within `tBrute n` steps, decides whether the instance has a zero triangle,
and changes no cell. -/
theorem brute_spec {pScan : ℕ} (hP : P[pScan]? = some scanBody) (x : TriInst) (μ : ℕ → ℤ) (fr : ℕ)
    (hpre : x.Pre μ fr) (hok : (bruteNeed x.n x.U).Ok lim fr d) :
    Ends lim P d (bruteBody pScan) ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, fr], μ⟩ (tBrute x.n)
      fun σ' => σ'.loc 0 = flag (triOf x.n x.AB x.BC x.AC).HasZeroTriangle ∧ σ'.mem = μ := by
  have C := hpre.weights hok
  have hw := C.hw
  have hd : d < lim.depth := hok.depth
  have hn : x.n ≤ lim.space :=
    (Nat.le_mul_of_pos_left _ hpre.n_pos).trans ((Nat.le_add_left _ _).trans C.arrAB.below)
  have htime := tBrute_ge x.n
  -- hit := 0
  light_set (0 : ℕ)
  -- for a < n
  refine Ends.next _ (Ends.for (fun a σ => ∃ b r, σ = ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, fr, a, b,
    bit (bruteAll x.n x.AB x.BC x.AC a), r], μ⟩) x.n (x.n * (24 * x.n + 59) + 6)
    ?start ?round ?done ?bound (hT := le_rfl)) (by simp; omega)
  case start =>
    exact ⟨0, 0, by simpa [update_frame_setLocal, bruteAll, bit] using
      (frame_append_zeros [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr, 0, 0, 0] 1).symm⟩
  case bound =>
    rintro a _ - - ⟨b, r, rfl⟩
    simp
  case round =>
    rintro a _ ha - ⟨b, r, rfl⟩
    refine (bruteInner_spec hP C hd hn ha).mono le_rfl ?_
    rintro _ ⟨r', rfl⟩
    exact ⟨by simp, x.n, r', by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ - ⟨b, r, rfl⟩
    -- return hit
    refine Ends.setTo (bit (hasZero x.n x.AB x.BC x.AC)) ⟨?_, rfl⟩
      (by simp [bruteAll, hasZero, bruteRow]) (by simp; omega)
    exact (flag_eq_bit _).symm.trans (flag_congr (hasZero_iff x.n x.AB x.BC x.AC))

/-- The specification of `brute`, for its callers. -/
theorem brute_meets {p pScan : ℕ} (hB : P[p]? = some (bruteBody pScan))
    (hP : P[pScan]? = some scanBody) (x : TriInst) (μ : ℕ → ℤ) (fr : ℕ) (hpre : x.Pre μ fr)
    (hok : (bruteNeed x.n x.U).Ok lim fr d) :
    Meets lim P p d [x.n, x.U, x.ab, x.bc, x.ac, fr] μ (tBrute x.n) fun r μ' =>
      r = flag (triOf x.n x.AB x.BC x.AC).HasZeroTriangle ∧ μ' = μ :=
  Meets.of_body hB (brute_spec hP x μ fr hpre hok)

/-- **brute** solves Exact Triangle. -/
theorem brute_solves : Solves etTask [bruteBody 1, scanBody] 0 (fun n _ => tBrute n) bruteNeed :=
  ⟨bruteBody 1, rfl, fun _ _ _ x μ fr hpre hok =>
    (brute_spec rfl x μ fr hpre hok).mono le_rfl fun _ h => ⟨h.1, fun y _ => by rw [h.2]⟩⟩

end Light.Sec3

end
end

section

/-!
# All-edges Exact Triangle as a task

All-edges Exact Triangle: for every pair `(a, b)`, whether some `c` has
`w(a,b) + w(b,c) + w(a,c) = 0`.  The answers are `n²` flags, cell `a n + b` for the pair `(a, b)`.

`aeModel` is the reading of "solved in time T" of `lightModel` with Exact Triangle replaced by its
all-edges form, so that the deductions of the paper between running times (Theorems 17 and 19)
apply to it unchanged.

The brute force (`aeBruteBody`) scans all of `C` for every pair.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

/-! ## The task -/

/-- Three `n × n` matrices of weights, and the place for `n²` flags. -/
structure AEInst : Type extends TriInst where
  out : ℕ

/-- The matrices and the place for the flags lie below the free pointer; the flags do not meet the
matrices. -/
structure AEInst.Pre (x : AEInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop
    extends TriInst.Pre x.toTriInst μ fr where
  belowOut : x.out + x.n * x.n ≤ fr
  apartAB : Apart x.ab (x.n * x.n) x.out (x.n * x.n)
  apartBC : Apart x.bc (x.n * x.n) x.out (x.n * x.n)
  apartAC : Apart x.ac (x.n * x.n) x.out (x.n * x.n)

/-- The flags: cell `q = a n + b` holds 1 if some `c < n` has `w(a,b) + w(b,c) + w(a,c) = 0`, and 0
if not. -/
noncomputable def aeFlags (n : ℕ) (AB BC AC : List ℤ) : List ℤ :=
  (List.range (n * n)).map fun q =>
    flag (∃ c < n, AB.getD q 0 + BC.getD (q % n * n + c) 0 + AC.getD (q / n * n + c) 0 = 0)

/-- **All-edges Exact Triangle**: ae(n, U, ab, bc, ac, out, fr) writes the `n²` flags to out. -/
noncomputable def aeTask : Task where
  Inst := AEInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.ab, x.bc, x.ac, x.out]
  Pre := AEInst.Pre
  Post x μ fr _ μ' := Seg μ' x.out (aeFlags x.n x.AB x.BC x.AC) ∧
    KeptBut μ μ' fr x.out (x.n * x.n)

end Light.Sec3

namespace Light

/-- The reading of `lightModel`, with all-edges Exact Triangle in the place of Exact Triangle. -/
noncomputable def aeModel : DetTimeModel :=
  { lightModel with exactTriangle := SolvedIn Sec3.aeTask }

end Light

namespace Light.Sec3

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The flags as scans -/

/-- The flag of the place `q`, as a scan of all of `C`. -/
def aeHit (n : ℕ) (AB BC AC : List ℤ) (q : ℕ) : Bool := scanHit n AB BC AC (q / n) (q % n) 0 n

theorem aeHit_iff {n : ℕ} {AB BC AC : List ℤ} {q : ℕ} (hq : q < n * n) :
    aeHit n AB BC AC q = true ↔
      ∃ c < n, AB.getD q 0 + BC.getD (q % n * n + c) 0 + AC.getD (q / n * n + c) 0 = 0 := by
  have hq' : q / n * n + q % n = q := Nat.div_add_mod' q n
  simp [aeHit, scanHit, hq']

/-- The flags, from the scans. -/
theorem getElem_aeFlags {n : ℕ} {AB BC AC : List ℤ} {q : ℕ} (hq : q < (aeFlags n AB BC AC).length) :
    (aeFlags n AB BC AC)[q] = bit (aeHit n AB BC AC q) := by
  have hq' : q < n * n := by simpa [aeFlags] using hq
  rw [← flag_eq_bit]
  simp only [aeFlags, List.getElem_map, List.getElem_range]
  exact flag_congr (aeHit_iff hq').symm

theorem length_aeFlags (n : ℕ) (AB BC AC : List ℤ) : (aeFlags n AB BC AC).length = n * n := by
  simp [aeFlags]

/-! ## The brute force -/

namespace AEBrute

/-- The locals of `aeBrute`.  The arguments: `n`, `U`, the addresses of the three arrays and of the
flags, and the free pointer.  Then the vertices `a` and `b`, and the result of a scan. -/
abbrev Size : ℕ := 0
@[inherit_doc Size] abbrev Bound : ℕ := 1
@[inherit_doc Size] abbrev AdrAB : ℕ := 2
@[inherit_doc Size] abbrev AdrBC : ℕ := 3
@[inherit_doc Size] abbrev AdrAC : ℕ := 4
@[inherit_doc Size] abbrev Out : ℕ := 5
@[inherit_doc Size] abbrev Free : ℕ := 6
@[inherit_doc Size] abbrev VtxA : ℕ := 7
@[inherit_doc Size] abbrev VtxB : ℕ := 8
@[inherit_doc Size] abbrev Res : ℕ := 9

end AEBrute

open AEBrute in
/-- One pair `(a, b)`: out[a n + b] := scan(ab, bc, ac, n, a, b, 0, n). -/
def aeBrutePair (pScan : ℕ) : Stmt :=
  .call pScan [v AdrAB, v AdrBC, v AdrAC, v Size, v VtxA, v VtxB, k 0, v Size] Res ;;
  .store ((v Out +' (v VtxA *' v Size)) +' v VtxB) (v Res)

open AEBrute in
/-- The inner loop: all `b` for one `a`. -/
def aeBruteInner (pScan : ℕ) : Stmt := Stmt.for VtxB (v Size) (aeBrutePair pScan)

open AEBrute in
/-- aeBrute(n, U, ab, bc, ac, out, fr); the parameter is the procedure number of `scan`. -/
def aeBruteBody (pScan : ℕ) : Stmt :=
  Stmt.for VtxA (v Size) (aeBruteInner pScan) ;; .set 0 (k 0)

/-- The time of aeBrute. -/
def tAEBrute (n : ℕ) : ℕ := 200 * n ^ 3 + 200

/-- What aeBrute needs: sums of three weights and the places of the flags, no cells, one call. -/
def aeBruteNeed (_n U : ℕ) : Need := ⟨3 * U + 1, 0, 1⟩

/-- The flags of the first `j` places, written. -/
abbrev aeWrote (μ : ℕ → ℤ) (out n : ℕ) (AB BC AC : List ℤ) (j : ℕ) : ℕ → ℤ :=
  wrote μ out (fun q => bit (aeHit n AB BC AC q)) j

/-- The weights are where the scans read them, while flags are written. -/
theorem AEInst.Pre.weights {x : AEInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr)
    (hok : (aeBruteNeed x.n x.U).Ok lim fr d) {j : ℕ} (hj : j ≤ x.n * x.n) :
    Weights lim (aeWrote μ x.out x.n x.AB x.BC x.AC j) x.ab x.bc x.ac x.n x.U x.AB x.BC x.AC := by
  have hAB := hpre.apartAB
  have hBC := hpre.apartBC
  have hAC := hpre.apartAC
  have lAB := hpre.lenAB
  have lBC := hpre.lenBC
  have lAC := hpre.lenAC
  have sAB : Seg (aeWrote μ x.out x.n x.AB x.BC x.AC j) x.ab x.AB := fun i hi => by
    unfold aeWrote; rw [wrote_rest (by omega)]; exact hpre.segAB i hi
  have sBC : Seg (aeWrote μ x.out x.n x.AB x.BC x.AC j) x.bc x.BC := fun i hi => by
    unfold aeWrote; rw [wrote_rest (by omega)]; exact hpre.segBC i hi
  have sAC : Seg (aeWrote μ x.out x.n x.AB x.BC x.AC j) x.ac x.AC := fun i hi => by
    unfold aeWrote; rw [wrote_rest (by omega)]; exact hpre.segAC i hi
  exact
    { hw := hok.space
      hU := by exact_mod_cast hok.word
      arrAB := ⟨hpre.lenAB, sAB, hpre.leAB, hpre.belowAB.trans hok.cells⟩
      arrBC := ⟨hpre.lenBC, sBC, hpre.leBC, hpre.belowBC.trans hok.cells⟩
      arrAC := ⟨hpre.lenAC, sAC, hpre.leAC, hpre.belowAC.trans hok.cells⟩ }

section

variable {pScan : ℕ} {x : AEInst} {μ : ℕ → ℤ} {fr : ℕ}

/-- One pair: its flag is written. -/
theorem aeBrutePair_spec (hP : P[pScan]? = some scanBody) (hpre : x.Pre μ fr)
    (hok : (aeBruteNeed x.n x.U).Ok lim fr d) {a b : ℕ} (ha : a < x.n) (hb : b < x.n) (r : ℤ) :
    Ends lim P d (aeBrutePair pScan)
      ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr, a, b, r],
        aeWrote μ x.out x.n x.AB x.BC x.AC (a * x.n + b)⟩
      (tScan x.n + 30) fun σ' => ∃ r', σ' = ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr, a, b, r'],
        aeWrote μ x.out x.n x.AB x.BC x.AC (a * x.n + b + 1)⟩ := by
  have hab : a * x.n + b < x.n * x.n := by nlinarith
  have C := hpre.weights hok hab.le
  light_facts C C.arrAB C.arrBC C.arrAC
  have hbo := hpre.belowOut
  have hcells := hok.cells
  have hd : d < lim.depth := hok.depth
  have han : a * x.n ≤ x.n * x.n := by nlinarith
  unfold aeBrutePair
  -- res := scan(ab, bc, ac, n, a, b, 0, n)
  light_call (scan_meets hP C ha hb (c0 := 0) (Nat.zero_add x.n).le) with _ _ ⟨rfl, rfl⟩
  have hval : flag (scanHit x.n x.AB x.BC x.AC a b 0 x.n = true) =
      bit (aeHit x.n x.AB x.BC x.AC (a * x.n + b)) := by
    have hdiv : (a * x.n + b) / x.n = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
    have hmod : (a * x.n + b) % x.n = b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    rw [flag_eq_bit, aeHit, hdiv, hmod]
  rw [hval]
  -- out[a n + b] := res
  refine Ends.storeTo (x.out + (a * x.n + b)) (bit (aeHit x.n x.AB x.BC x.AC (a * x.n + b)))
    ⟨bit (aeHit x.n x.AB x.BC x.AC (a * x.n + b)), ?_⟩ (by light_side) (by light_time)
  have hw := wrote_succ (μ := μ) (dst := x.out) (f := fun q => bit (aeHit x.n x.AB x.BC x.AC q))
    (j := a * x.n + b)
  simp only [aeWrote] at hw ⊢
  rw [hw]
  simp [setLocal]


/-- The inner loop: the flags of all pairs `(a, b)` for one `a`. -/
theorem aeBruteInner_spec (hP : P[pScan]? = some scanBody) (hpre : x.Pre μ fr)
    (hok : (aeBruteNeed x.n x.U).Ok lim fr d) {a : ℕ} (ha : a < x.n) (b₀ r₀ : ℤ) :
    Ends lim P d (aeBruteInner pScan)
      ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr, a, b₀, r₀],
        aeWrote μ x.out x.n x.AB x.BC x.AC (a * x.n)⟩
      (x.n * (24 * x.n + 110) + 10) fun σ' => ∃ r, σ' =
        ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr, a, x.n, r],
          aeWrote μ x.out x.n x.AB x.BC x.AC ((a + 1) * x.n)⟩ := by
  have hw := hok.space
  have hbo := hpre.belowOut
  have hcells := hok.cells
  have hn1 := hpre.n_pos
  have hnn : x.n ≤ x.n * x.n := Nat.le_mul_of_pos_left _ hn1
  refine Ends.for (fun b σ => ∃ r, σ = ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr, a, b, r],
    aeWrote μ x.out x.n x.AB x.BC x.AC (a * x.n + b)⟩) x.n (tScan x.n + 30)
    ?start ?round ?done ?bound (hT := by simp [tScan]; ring_nf; omega)
  case start => exact ⟨r₀, by simp [update_frame_setLocal]⟩
  case bound =>
    rintro b _ - - ⟨r, rfl⟩
    simp
  case round =>
    rintro b _ hb - ⟨r, rfl⟩
    refine (aeBrutePair_spec hP hpre hok ha hb r).mono le_rfl ?_
    rintro _ ⟨r', rfl⟩
    exact ⟨by simp, r', by simp [update_frame_setLocal, Nat.add_assoc]⟩
  case done =>
    rintro _ - ⟨r, rfl⟩
    exact ⟨r, by rw [Nat.succ_mul]⟩

/-- The steps of the two loops of aeBrute are within its time. -/
theorem tAEBrute_ge (n : ℕ) : n * (1 + (n * (24 * n + 110) + 10) + 7) + 1 + 5 + 10 ≤ tAEBrute n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tAEBrute]
  · have hsq : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by omega)
    have hlin : n ≤ n ^ 3 := Nat.le_self_pow (by omega) n
    rw [show n * (1 + (n * (24 * n + 110) + 10) + 7) = 24 * n ^ 3 + 110 * n ^ 2 + 18 * n by ring,
      tAEBrute]
    omega

/-- **The all-edges brute force.**  In any program that holds `scanBody` as its procedure number
`pScan`, `aeBruteBody pScan` writes the flags of all pairs and changes no other cell. -/
theorem aeBrute_spec (hP : P[pScan]? = some scanBody) (x : AEInst) (μ : ℕ → ℤ) (fr : ℕ)
    (hpre : x.Pre μ fr) (hok : (aeBruteNeed x.n x.U).Ok lim fr d) :
    Ends lim P d (aeBruteBody pScan) ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr], μ⟩
      (tAEBrute x.n) fun σ' => aeTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hw := hok.space
  have hbo := hpre.belowOut
  have hcells := hok.cells
  have hn1 := hpre.n_pos
  have hnn : x.n ≤ x.n * x.n := Nat.le_mul_of_pos_left _ hn1
  have htime := tAEBrute_ge x.n
  unfold aeBruteBody
  -- for a < n
  refine Ends.next _ (Ends.for (fun a σ => ∃ b r, σ = ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr,
    a, b, r], aeWrote μ x.out x.n x.AB x.BC x.AC (a * x.n)⟩) x.n (x.n * (24 * x.n + 110) + 10)
    ?start ?round ?done ?bound (hT := le_rfl)) (by simp; omega)
  case start =>
    refine ⟨0, 0, ?_⟩
    simp only [Nat.zero_mul, aeWrote, wrote_zero]
    simpa [update_frame_setLocal] using
      (frame_append_zeros [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, x.out, fr, 0] 2).symm
  case bound =>
    rintro a _ - - ⟨b, r, rfl⟩
    simp
  case round =>
    rintro a _ ha - ⟨b, r, rfl⟩
    refine (aeBruteInner_spec hP hpre hok ha b r).mono le_rfl ?_
    rintro _ ⟨r', rfl⟩
    exact ⟨by simp, x.n, r', by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ - ⟨b, r, rfl⟩
    -- return 0
    refine Ends.setTo 0 ⟨?_, ?_⟩ (by simp; omega) (by simp; omega)
    · intro q hq
      rw [length_aeFlags] at hq
      simp only [aeWrote]
      rw [wrote_done hq, getElem_aeFlags]
    · exact SameOn.mono (sameOutside_wrote (μ := μ) (dst := x.out) (f := fun q => bit (aeHit x.n x.AB x.BC x.AC q)) le_rfl) fun _ h => h.2

/-- The specification of `aeBrute`, for its callers. -/
theorem aeBrute_meets {p : ℕ} (hB : P[p]? = some (aeBruteBody pScan))
    (hP : P[pScan]? = some scanBody) (x : AEInst) (μ : ℕ → ℤ) (fr : ℕ) (hpre : x.Pre μ fr)
    (hok : (aeBruteNeed x.n x.U).Ok lim fr d) :
    Meets lim P p d [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr] μ (tAEBrute x.n)
      (aeTask.Post x μ fr) :=
  Meets.of_body hB (aeBrute_spec hP x μ fr hpre hok)

end

/-- **aeBrute** solves all-edges Exact Triangle. -/
theorem aeBrute_solves :
    Solves aeTask [aeBruteBody 1, scanBody] 0 (fun n _ => tAEBrute n) aeBruteNeed :=
  ⟨aeBruteBody 1, rfl, fun _ _ _ x μ fr hpre hok => aeBrute_spec rfl x μ fr hpre hok⟩

/-- "Smaller instances are solved by brute force", all-edges form. -/
theorem claim_aeBruteForce : Claim.BruteForce aeModel := by
  refine ⟨400, [aeBruteBody 1, scanBody], 0, fun n _ => tAEBrute n, aeBruteNeed,
    ⟨2, 1, fun n U => ?_⟩, aeBrute_solves, fun n U u hn _ _ => ?_⟩
  · have hbound : polyBound 2 1 [n, U] = 4 * ((n + 1) * (U + 1)) := by simp [polyBound]
    have hU : U + 1 ≤ (n + 1) * (U + 1) := Nat.le_mul_of_pos_left _ (by omega)
    rw [hbound]
    simp only [aeBruteNeed]
    exact ⟨by omega, by omega, by omega⟩
  · have hlog : 0 ≤ logU u := Real.log_nonneg (le_trans (by norm_num) (le_max_right u 2))
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
    calc ((tAEBrute n : ℕ) : ℝ) = 200 * (n : ℝ) ^ 3 + 200 := by rw [tAEBrute]; push_cast; rfl
      _ ≤ 400 * ((n : ℝ) ^ 3 * 1) := by linarith
      _ ≤ 400 * ((n : ℝ) ^ 3 * (1 + logU u)) := by gcongr; linarith

end Light.Sec3

end
end

section

/-!
# The two tasks between Negative Triangle and the (min,+)-product

[VW18, Theorem 4.2], one of the reductions behind Theorem 21(b), goes from
deciding Negative Triangle to the (min,+)-product in three steps: finding a negative triangle
([VW18, Lemma 4.1]), finding for all pairs `(i, j)` at once whether some `k` has `X[i,k] + Y[k,j] <
V[i,j]`, and a search for all entries of the product at once.  Each step is a host over an arbitrary
solver of the task below it (isHost_find, isHost_pairs, isHost_mp).  This file fixes the two tasks
in the middle, findTask and pairsTask.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

/-- Three matrices of weights, and the place for the three vertices of a triangle. -/
structure FindInst : Type extends TriInst where
  res : ℕ

/-- The place for the answer lies below the free pointer and does not meet the three matrices. -/
structure FindInst.Pre (x : FindInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop
    extends TriInst.Pre x.toTriInst μ fr where
  belowRes : x.res + 3 ≤ fr
  apartAB : Apart x.ab (x.n * x.n) x.res 3
  apartBC : Apart x.bc (x.n * x.n) x.res 3
  apartAC : Apart x.ac (x.n * x.n) x.res 3

/-- Three matrices one after the other, with a place for an answer below them and the free pointer
behind them, are an instance. -/
theorem findPre_of_arrays {n U base res : ℕ} {AB BC AC : List ℤ} {μ : ℕ → ℤ} (hn : 1 ≤ n)
    (hU : 1 ≤ U) (hAB : ArrayAt μ base AB (n * n) U (base + 3 * (n * n)))
    (hBC : ArrayAt μ (base + n * n) BC (n * n) U (base + 3 * (n * n)))
    (hAC : ArrayAt μ (base + 2 * (n * n)) AC (n * n) U (base + 3 * (n * n)))
    (hres : res + 3 ≤ base) :
    (⟨⟨n, U, base, base + n * n, base + 2 * (n * n), AB, BC, AC⟩, res⟩ : FindInst).Pre μ
      (base + 3 * (n * n)) :=
  ⟨triPre_of_arrays hn hU hAB hBC hAC, by change res + 3 ≤ _; omega, .inr hres,
    .inr (by change res + 3 ≤ base + n * n; omega),
    .inr (by change res + 3 ≤ base + 2 * (n * n); omega)⟩

/-- **Finding a negative triangle**: find(n, U, ab, bc, ac, res, fr) returns 1 if there is a
negative triangle, and then the cells res, res + 1, res + 2 hold the vertices `a`, `b`, `c` of one;
it returns 0 if there is none. -/
noncomputable def findTask : Task where
  Inst := FindInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.ab, x.bc, x.ac, x.res]
  Pre := FindInst.Pre
  Post x μ fr r μ' :=
    r = flag (triOf x.n x.AB x.BC x.AC).HasNegativeTriangle ∧
    (r = 1 → ∃ a b c : Fin x.n, μ' x.res = a.val ∧ μ' (x.res + 1) = b.val ∧ μ' (x.res + 2) = c.val ∧
      (triOf x.n x.AB x.BC x.AC).S a b c < 0) ∧
    KeptBut μ μ' fr x.res 3

/-- Three `n × n` matrices, and the place for `n²` flags. -/
structure PairsInst : Type where
  n : ℕ
  U : ℕ
  x : ℕ
  y : ℕ
  v : ℕ
  out : ℕ
  X : List ℤ
  Y : List ℤ
  V : List ℤ

/-- The three matrices and the place for the flags lie below the free pointer; the place for the
flags does not meet the matrices. -/
structure PairsInst.Pre (q : PairsInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ q.n
  U_pos : 1 ≤ q.U
  lenX : q.X.length = q.n * q.n
  lenY : q.Y.length = q.n * q.n
  lenV : q.V.length = q.n * q.n
  segX : Seg μ q.x q.X
  segY : Seg μ q.y q.Y
  segV : Seg μ q.v q.V
  leX : AbsLe q.X q.U
  leY : AbsLe q.Y q.U
  leV : AbsLe q.V q.U
  belowX : q.x + q.n * q.n ≤ fr
  belowY : q.y + q.n * q.n ≤ fr
  belowV : q.v + q.n * q.n ≤ fr
  belowOut : q.out + q.n * q.n ≤ fr
  apartX : Apart q.x (q.n * q.n) q.out (q.n * q.n)
  apartY : Apart q.y (q.n * q.n) q.out (q.n * q.n)
  apartV : Apart q.v (q.n * q.n) q.out (q.n * q.n)

/-- An instance stays where it is if no cell below the free pointer changes, except the flags. -/
theorem PairsInst.Pre.keep {q : PairsInst} {μ μ' : ℕ → ℤ} {fr : ℕ} (h : q.Pre μ fr)
    (hs : KeptBut μ μ' fr q.out (q.n * q.n) := by light_keep) : q.Pre μ' fr := by
  light_facts h
  exact { h with segX := h.segX.keep, segY := h.segY.keep, segV := h.segV.keep }

/-- The flags: cell `i n + j` holds 1 if `X[i,k] + Y[k,j] < V[i,j]` for some `k < n`, and 0 if
not. -/
noncomputable def pairFlags (n : ℕ) (X Y V : List ℤ) : List ℤ :=
  (List.range (n * n)).map fun q =>
    flag (∃ k < n, X.getD (q / n * n + k) 0 + Y.getD (k * n + q % n) 0 < V.getD q 0)

/-- **All pairs**: allPairs(n, U, x, y, v, out, fr) writes the `n²` flags to out. -/
noncomputable def pairsTask : Task where
  Inst := PairsInst
  size q := q.n
  bound q := q.U
  args q := [q.n, q.U, q.x, q.y, q.v, q.out]
  Pre := PairsInst.Pre
  Post q μ fr _ μ' := Seg μ' q.out (pairFlags q.n q.X q.Y q.V) ∧ KeptBut μ μ' fr q.out (q.n * q.n)

end Light.Sec3

end
end

section

/-!
# Polynomially bounded needs

The need of a program is given by explicit expressions in the size n of the input and the bound U on
its numbers.  `PolyBounded F` says that F(n, U) is at most a polynomial in (n + 1)(U + 1).  It is
the calculus `ThreeSumApsp.Scale.SoftO` on the scale `polyScale`, and the tactic `growth_poly`
proves it by following the expression.

Three such functions make a polynomially bounded need (`PolyBounded.polyNeed`), and the need of a
solver that a host calls has three such parts (`PolyNeed.word`, `PolyNeed.cells`, `PolyNeed.depth`).
So the need of a host is polynomially bounded if the need of its solver is; the tactic `poly_need`
proves this from the definition of the need of the host.
-/

@[expose] public section

namespace Light

open ThreeSumApsp

/-! ## Upper bounds that are polynomial in (n + 1)(U + 1) -/

/-- The scale of the polynomial bounds in a size `n` and a bound `U`: powers of `(n + 1)(U + 1)` are
not counted, and there is no other quantity. -/
noncomputable def polyScale : Scale (ℕ × ℕ) (Fin 0) where
  dom _ := True
  hidden p := ((p.1 + 1) * (p.2 + 1) : ℕ)
  base i := i.elim0
  one_le_hidden p _ := Nat.one_le_cast.2 (Nat.mul_pos p.1.succ_pos p.2.succ_pos)
  one_le_base i := i.elim0

/-- `F(n, U) ≤ K ((n + 1)(U + 1))^e` for some `K` and `e`. -/
abbrev PolyBounded (F : ℕ → ℕ → ℕ) : Prop := polyScale.SoftO (fun p => F p.1 p.2) ![]

namespace PolyBounded

variable {F : ℕ → ℕ → ℕ}

/-- The size `n` is polynomially bounded. -/
theorem fst : PolyBounded (fun n _ => n) :=
  (Scale.SoftO.of_le_hidden fun p _ => Nat.cast_le.2 <|
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ p.2.succ_pos)).mono (by decide)

/-- The bound `U` is polynomially bounded. -/
theorem snd : PolyBounded (fun _ U => U) :=
  (Scale.SoftO.of_le_hidden fun p _ => Nat.cast_le.2 <|
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ p.1.succ_pos)).mono (by decide)

/-- A smaller function has the same bound. -/
theorem of_le {G : ℕ → ℕ → ℕ} (h : PolyBounded G) (hle : ∀ n U, F n U ≤ G n U) : PolyBounded F :=
  Scale.SoftO.of_le h fun _ _ => hle _ _

/-- The bound with natural numbers. -/
theorem exists_nat_le (h : PolyBounded F) :
    ∃ K e : ℕ, ∀ n U, F n U ≤ K * ((n + 1) * (U + 1)) ^ e := by
  obtain ⟨C, e, hC, hle⟩ := h.exists_le
  refine ⟨⌈C⌉₊, e, fun n U => ?_⟩
  have hceil : (F n U : ℝ) ≤ ⌈C⌉₊ * (((n + 1) * (U + 1) : ℕ) : ℝ) ^ e := by
    simpa [polyScale, Scale.mon] using (hle (n, U) trivial).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by simp [polyScale, Scale.mon]; positivity))
  exact_mod_cast hceil

end PolyBounded

/-- Proves `PolyBounded F` as `growth` does.  The given facts bound the quantities that occur, other
than `n` and `U`.  A logarithm or a square root is bounded by its argument. -/
macro "growth_poly" "[" hs:term,* "]" : tactic =>
  `(tactic| growth [PolyBounded.fst, PolyBounded.snd, Scale.SoftO.log, Scale.SoftO.sqrt, $hs,*])

namespace PolyBounded

/-- A polynomial bound at polynomially bounded parameters. -/
theorem polyBound {A B : ℕ → ℕ → ℕ} (hA : PolyBounded A) (hB : PolyBounded B) (s k : ℕ) :
    PolyBounded (fun n U => polyBound s k [A n U, B n U]) :=
  of_le (G := fun n U => 2 ^ s * ((A n U + 1) * (B n U + 1)) ^ k) (by growth_poly [hA, hB])
    fun n U => by simp [Light.polyBound]

/-- Three polynomially bounded functions make a polynomially bounded need. -/
theorem polyNeed {need : ℕ → ℕ → Need} (hw : PolyBounded fun n U => (need n U).word)
    (hc : PolyBounded fun n U => (need n U).cells) (hd : PolyBounded fun n U => (need n U).depth) :
    PolyNeed need := by
  obtain ⟨K, e, hK⟩ := exists_nat_le (F := fun n U => (need n U).word + (need n U).cells +
    (need n U).depth) (by growth_poly [hw, hc, hd])
  refine ⟨Nat.size K, e, fun n U => ?_⟩
  have hsum := hK n U
  have hpoly : K * ((n + 1) * (U + 1)) ^ e ≤ Light.polyBound (Nat.size K) e [n, U] := by
    simp only [Light.polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact Nat.mul_le_mul_right _ (Nat.lt_size_self K).le
  exact ⟨by omega, by omega, by omega⟩

end PolyBounded

/-! ## The need of a solver that a host calls

A polynomially bounded need, at a size `A(n, U)` and a bound `B(n, U)` that are polynomially
bounded, has polynomially bounded parts. -/

namespace PolyNeed

variable {need : ℕ → ℕ → Need} {A B : ℕ × ℕ → ℕ} {a b : Fin 0 → ℕ}

private theorem part (h : PolyNeed need) (hA : polyScale.SoftO A a) (hB : polyScale.SoftO B b) :
    ∃ R : ℕ → ℕ → ℕ, PolyBounded R ∧ ∀ n U, (need (A (n, U)) (B (n, U))).word ≤ R n U ∧
      (need (A (n, U)) (B (n, U))).cells ≤ R n U ∧ (need (A (n, U)) (B (n, U))).depth ≤ R n U :=
  let ⟨s, k, hle⟩ := h
  ⟨_, PolyBounded.polyBound (A := fun n U => A (n, U)) (B := fun n U => B (n, U))
    (hA.mono isEmptyElim) (hB.mono isEmptyElim) s k, fun _ _ => hle _ _⟩

/-- The numbers of the solver. -/
theorem word (h : PolyNeed need) (hA : polyScale.SoftO A a) (hB : polyScale.SoftO B b) :
    polyScale.SoftO (fun p => (need (A p) (B p)).word) ![] :=
  let ⟨_, hR, hle⟩ := h.part hA hB
  Scale.SoftO.of_le hR fun p _ => (hle p.1 p.2).1

/-- The cells of the solver. -/
theorem cells (h : PolyNeed need) (hA : polyScale.SoftO A a) (hB : polyScale.SoftO B b) :
    polyScale.SoftO (fun p => (need (A p) (B p)).cells) ![] :=
  let ⟨_, hR, hle⟩ := h.part hA hB
  Scale.SoftO.of_le hR fun p _ => (hle p.1 p.2).2.1

/-- The depth of the calls of the solver. -/
theorem depth (h : PolyNeed need) (hA : polyScale.SoftO A a) (hB : polyScale.SoftO B b) :
    polyScale.SoftO (fun p => (need (A p) (B p)).depth) ![] :=
  let ⟨_, hR, hle⟩ := h.part hA hB
  Scale.SoftO.of_le hR fun p _ => (hle p.1 p.2).2.2

end PolyNeed

/-- Proves `PolyNeed need`, where `need` is a record of three explicit expressions: takes the three
parts out of the record and treats each as `growth_poly` does.  The given facts bound the quantities
that occur, other than `n` and `U`; for a solver whose need `r` occurs, with `hr : PolyNeed r`, they
are `hr.word`, `hr.cells` and `hr.depth`. -/
macro "poly_need" "[" hs:term,* "]" : tactic =>
  `(tactic| (refine PolyBounded.polyNeed ?_ ?_ ?_ <;> dsimp only <;> growth_poly [$hs,*]))

end Light

end
end

section

/-!
# Reading the answers of one instance and scanning for witnesses

Proof of Theorem 17: "For every query pair that the oracle accepts, scan the piece C_k of its
instance for a c with S(a,b,c) = 0 [...].  We stop as soon as a zero triangle is found."

scanPairs(out, qa, qb, w, f, ab, bc, ac, n, c0, len): for every query pair number `i < w` whose
answer `out[i]` is not 0, scan the piece `{c0, …, c0 + len - 1}` for a zero triangle through the
pair `(qa[i], qb[i])`, as long as none has been found (`f = 0`).  The result is the new value of `f`
(`scanPairs_spec`).  No scan is made after the first successful one, so the number of scans is at
most the number of failed scans plus one (`execsUpto_le`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The pure side -/

/-- Whether a zero triangle has been found before the pair number i; acc j: the answer for the pair
j is not 0; hit j: its scan succeeds. -/
def foundAt (acc hit : ℕ → Bool) (f : Bool) (i : ℕ) : Bool :=
  f || (List.range i).any fun j => acc j && hit j

/-- Whether the pair number i is scanned. -/
def execAt (acc hit : ℕ → Bool) (f : Bool) (i : ℕ) : Bool := acc i && !foundAt acc hit f i

/-- The number of scans among the first w pairs. -/
def execsUpto (acc hit : ℕ → Bool) (f : Bool) (w : ℕ) : ℕ :=
  ((List.range w).filter (execAt acc hit f)).length

/-- The number of accepted pairs among the first w whose scan would fail. -/
def failsUpto (acc hit : ℕ → Bool) (w : ℕ) : ℕ :=
  ((List.range w).filter fun i => acc i && !hit i).length

theorem foundAt_zero (acc hit : ℕ → Bool) (f : Bool) : foundAt acc hit f 0 = f := by simp [foundAt]

theorem foundAt_succ (acc hit : ℕ → Bool) (f : Bool) (i : ℕ) :
    foundAt acc hit f (i + 1) = (foundAt acc hit f i || (acc i && hit i)) := by
  simp [foundAt, List.range_succ, Bool.or_assoc]

theorem execsUpto_succ (acc hit : ℕ → Bool) (f : Bool) (w : ℕ) :
    execsUpto acc hit f (w + 1) =
      execsUpto acc hit f w + (if execAt acc hit f w then 1 else 0) := by
  simp only [execsUpto, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil]
  split_ifs <;> rfl

theorem failsUpto_succ (acc hit : ℕ → Bool) (w : ℕ) :
    failsUpto acc hit (w + 1) = failsUpto acc hit w + (if acc w && !hit w then 1 else 0) := by
  simp only [failsUpto, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil]
  split_ifs <;> rfl

/-- **All scans but one fail.** -/
theorem execsUpto_le (acc hit : ℕ → Bool) (f : Bool) (w : ℕ) :
    execsUpto acc hit f w + f.toNat ≤ failsUpto acc hit w + (foundAt acc hit f w).toNat := by
  induction w with
  | zero => simp [execsUpto, failsUpto, foundAt_zero]
  | succ w ih =>
    rw [execsUpto_succ, failsUpto_succ, foundAt_succ, execAt]
    rcases ha : acc w <;> rcases hh : hit w <;> rcases hf : foundAt acc hit f w <;>
      simp [hf] at ih ⊢ <;> omega

/-! ## The routine -/

namespace ScanPairs

/-- The locals of `scanPairs`.  The arguments: the addresses of the answers and of the rows and the
columns of the query pairs, their number `w`, the flag `f`, the addresses of the three arrays of
weights, `n`, and the first vertex and the number of vertices of the piece.  Then the counter. -/
abbrev Out : ℕ := 0
@[inherit_doc Out] abbrev Rows : ℕ := 1
@[inherit_doc Out] abbrev Cols : ℕ := 2
@[inherit_doc Out] abbrev Num : ℕ := 3
@[inherit_doc Out] abbrev Found : ℕ := 4
@[inherit_doc Out] abbrev AdrAB : ℕ := 5
@[inherit_doc Out] abbrev AdrBC : ℕ := 6
@[inherit_doc Out] abbrev AdrAC : ℕ := 7
@[inherit_doc Out] abbrev Size : ℕ := 8
@[inherit_doc Out] abbrev First : ℕ := 9
@[inherit_doc Out] abbrev Len : ℕ := 10
@[inherit_doc Out] abbrev Cnt : ℕ := 11

end ScanPairs

open ScanPairs in
/-- One query pair: if out[i] ≠ 0 and f = 0 then f := scan(ab, bc, ac, n, qa[i], qb[i], c0, len). -/
def scanPairsStep (pScan : ℕ) : Stmt :=
  .ite (M (v Out +' v Cnt) =' k 0) .skip
    (.ite (v Found =' k 0)
      (.call pScan [v AdrAB, v AdrBC, v AdrAC, v Size, M (v Rows +' v Cnt), M (v Cols +' v Cnt),
        v First, v Len] Found) .skip)

open ScanPairs in
/-- scanPairs(out, qa, qb, w, f, ab, bc, ac, n, c0, len); the parameter is the procedure number of
`scan`. -/
def scanPairsBody (pScan : ℕ) : Stmt :=
  .set Cnt (k 0) ;;
  .while (v Cnt <' v Num) (scanPairsStep pScan ;; .set Cnt (v Cnt +' k 1)) ;;
  .set 0 (v Found)

/-- The time for reading w answers. -/
def tAnswers (w : ℕ) : ℕ := 19 * w + 8

/-- The time of one scan of a piece of len vertices, with its call. -/
def tScanCall (len : ℕ) : ℕ := tScan len + 16

/-- The time of scanPairs, given the number of scans. -/
def tScanPairs (w len execs : ℕ) : ℕ := tAnswers w + tScanCall len * execs

/-- What `scanPairs` assumes about the answers of the solver and the `w` query pairs of an instance:
three arrays in the memory, and the query pairs are pairs of vertices. -/
structure Answers (lim : Limits) (μ : ℕ → ℤ) (out qa qb w n : ℕ) (OUT : List ℤ) (QA QB : List ℕ) :
    Prop where
  arrOUT : ListAt μ out OUT w lim.space
  arrQA : IndexAt μ qa QA w n lim.space
  arrQB : IndexAt μ qb QB w n lim.space
  w_lt : w < lim.space

section

variable {pScan : ℕ} {μ : ℕ → ℤ} {out qa qb w ab bc ac n c0 len U : ℕ} {OUT AB BC AC : List ℤ}
  {QA QB : List ℕ} {f : Bool}

/-- The answer for the query pair number `i` is not 0. -/
abbrev accOf (OUT : List ℤ) (i : ℕ) : Bool := decide (OUT.getD i 0 ≠ 0)

/-- The scan for the query pair number `i` succeeds. -/
abbrev hitOf (n : ℕ) (AB BC AC : List ℤ) (QA QB : List ℕ) (c0 len i : ℕ) : Bool :=
  scanHit n AB BC AC (QA.getD i 0) (QB.getD i 0) c0 len

/-- The state of `scanPairs` when `i` query pairs have been treated and the counter is `j`. -/
def scanPairsState (μ : ℕ → ℤ) (out qa qb w ab bc ac n c0 len : ℕ) (OUT AB BC AC : List ℤ)
    (QA QB : List ℕ) (f : Bool) (i j : ℕ) : State :=
  ⟨frame [out, qa, qb, w, bit (foundAt (accOf OUT) (hitOf n AB BC AC QA QB c0 len) f i), ab, bc, ac,
    n, c0, len, j], μ⟩

/-- One query pair: a scan is made if the pair is accepted and nothing has been found yet. -/
theorem scanPairsStep_spec (hp : P[pScan]? = some scanBody)
    (C : Weights lim μ ab bc ac n U AB BC AC) (A : Answers lim μ out qa qb w n OUT QA QB)
    (hd : d < lim.depth) (hc : c0 + len ≤ n) {i : ℕ} (hi : i < w) :
    Ends lim P d (scanPairsStep pScan)
      (scanPairsState μ out qa qb w ab bc ac n c0 len OUT AB BC AC QA QB f i i)
      (11 + if execAt (accOf OUT) (hitOf n AB BC AC QA QB c0 len) f i then tScanCall len else 0)
      (· = scanPairsState μ out qa qb w ab bc ac n c0 len OUT AB BC AC QA QB f (i + 1) i) := by
  light_facts C C.arrAB C.arrBC C.arrAC
  light_facts A A.arrOUT A.arrQA A.arrQB
  have hreadOUT := A.arrOUT.read hi
  have hreadQA := A.arrQA.read hi
  have hreadQB := A.arrQB.read hi
  have ha := A.arrQA.getD_lt hi
  have hb := A.arrQB.getD_lt hi
  unfold scanPairsStep scanPairsState
  rw [foundAt_succ, execAt, accOf, hitOf]
  -- The answer, the pair, and whether a zero triangle has been found before.
  generalize foundAt (accOf OUT) (hitOf n AB BC AC QA QB c0 len) f i = found
  generalize OUT.getD i 0 = answer at hreadOUT ⊢
  generalize QA.getD i 0 = a at hreadQA ha ⊢
  generalize QB.getD i 0 = b at hreadQB hb ⊢
  -- if out[i] = 0
  by_cases hz : answer = 0
  · exact Ends.iteLast (fun _ => Ends.skip (by simp [hz]))
      (fun h => absurd (by simp [hreadOUT, hz]) h) (by light_side)
  refine Ends.iteLast (fun h => absurd h (by simp [hreadOUT, hz])) (fun _ => ?_)
    (by light_side)
  -- if f = 0
  cases found
  · refine Ends.iteLast (fun _ => ?_) fun h => absurd (by simp [bit]) h
    -- f := scan(ab, bc, ac, n, qa[i], qb[i], c0, len)
    refine Ends.callTo (scan_meets hp C ha hb hc) ?_
      (by light_side [hreadQA, hreadQB])
      (hT := by simp [hz, tScanCall]; omega)
    rintro _ _ ⟨rfl, rfl⟩
    simp [hz, flag_eq_bit]
  · exact Ends.iteLast (fun h => absurd h (by simp [bit])) fun _ => Ends.skip (by simp)

/-- The time of the rounds, added up: 19 steps for each query pair, and the scans. -/
theorem sum_scanPairs_rounds (acc hit : ℕ → Bool) (f : Bool) (len w : ℕ) :
    ∑ i ∈ Finset.range w, (4 + (15 + if execAt acc hit f i then tScanCall len else 0))
      = 19 * w + tScanCall len * execsUpto acc hit f w := by
  induction w with
  | zero => simp [execsUpto]
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, execsUpto_succ]
    split_ifs <;> ring

/-- **scanPairs** returns the new value of `f`; no cell changes; the time depends on the number of
scans that are made. -/
theorem scanPairs_spec (hp : P[pScan]? = some scanBody) (C : Weights lim μ ab bc ac n U AB BC AC)
    (A : Answers lim μ out qa qb w n OUT QA QB) (hd : d < lim.depth) (hc : c0 + len ≤ n) :
    Ends lim P d (scanPairsBody pScan) ⟨frame [out, qa, qb, w, bit f, ab, bc, ac, n, c0, len], μ⟩
      (tScanPairs w len (execsUpto (accOf OUT) (hitOf n AB BC AC QA QB c0 len) f w)) fun σ' =>
      σ'.loc 0 = bit (foundAt (accOf OUT) (hitOf n AB BC AC QA QB c0 len) f w) ∧ σ'.mem = μ := by
  light_facts C C.arrAB C.arrBC C.arrAC
  light_facts A A.arrOUT A.arrQA A.arrQB
  have hsum := sum_scanPairs_rounds (accOf OUT) (hitOf n AB BC AC QA QB c0 len) f len w
  unfold tScanPairs tAnswers
  -- i := 0
  light_set (0 : ℕ)
  -- while i < w
  refine Ends.next _ (Ends.while
    (fun i σ => σ = scanPairsState μ out qa qb w ab bc ac n c0 len OUT AB BC AC QA QB f i i) w
    (fun i => 15 + if execAt (accOf OUT) (hitOf n AB BC AC QA QB c0 len) f i then tScanCall len
      else 0) ?start ?round ?done) (by simp only [Cond.cost, Expr.cost, Nat.reduceAdd]; omega)
  case start => simp [scanPairsState, foundAt_zero]
  case round =>
    rintro i _ hi rfl
    refine ⟨by simp, by simp [scanPairsState]; omega, ?_⟩
    -- the query pair number i; then i := i + 1
    refine Ends.next _ ((scanPairsStep_spec hp C A hd hc hi).mono le_rfl ?_) (by omega)
    rintro _ rfl
    light_set (i + 1 : ℕ)
    exact by simp [scanPairsState]
  case done =>
    rintro _ rfl
    -- return f
    exact ⟨by simp, by simp [scanPairsState],
      Ends.setTo (bit (foundAt (accOf OUT) (hitOf n AB BC AC QA QB c0 len) f w)) ⟨rfl, rfl⟩
        (by simp) (by simp only [Cond.cost, Expr.cost, Nat.reduceAdd]; omega)⟩

end

end Light.Sec3

end
end

section

/-!
# All-edges Exact Triangle: reading the answers of one instance and marking pairs

The all-edges form of the scans of Theorem 17.  The host keeps an array of `n²` marks, one for each
pair `(a, b)`; the mark of `(a, b)` is set once a zero triangle through `(a, b)` has been found.

scanPairsAE(out, qa, qb, w, fl, ab, bc, ac, n, c0, len): for every query pair number `i < w` whose
answer `out[i]` is not 0 and whose pair `(qa[i], qb[i])` is not marked yet, scan the piece
`{c0, …, c0 + len - 1}` for a zero triangle through the pair, and store the result as its mark.

A scan that succeeds sets a mark that was not set before, so over the whole run there are at most
`n²` successful scans; a scan that fails is an accepted pair whose scan fails, as in Theorem 17.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The pure side -/

/-- The marks after the first `i` query pairs, starting from the marks `g`: the place `pl j` of an
accepted query pair whose scan succeeds is marked. -/
def marksUpto (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) (i : ℕ) : ℕ → Bool :=
  fun q => g q || (List.range i).any fun j => acc j && hit j && decide (pl j = q)

/-- Whether the query pair number `i` is scanned: it is accepted and its place is not marked. -/
def aeExecAt (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) (i : ℕ) : Bool :=
  acc i && !marksUpto acc hit pl g i (pl i)

/-- The number of scans among the first `w` query pairs. -/
def aeExecsUpto (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) (w : ℕ) : ℕ :=
  ((List.range w).filter (aeExecAt acc hit pl g)).length

theorem marksUpto_zero (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) :
    marksUpto acc hit pl g 0 = g := by
  funext q
  simp [marksUpto]

theorem marksUpto_succ (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) (i q : ℕ) :
    marksUpto acc hit pl g (i + 1) q =
      (marksUpto acc hit pl g i q || (acc i && hit i && decide (pl i = q))) := by
  simp [marksUpto, List.range_succ, Bool.or_assoc]

theorem aeExecsUpto_succ (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) (w : ℕ) :
    aeExecsUpto acc hit pl g (w + 1) =
      aeExecsUpto acc hit pl g w + (if aeExecAt acc hit pl g w then 1 else 0) := by
  simp only [aeExecsUpto, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil]
  split_ifs <;> rfl

/-- Marks are never removed. -/
theorem marksUpto_mono (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) (i q : ℕ)
    (h : g q = true) : marksUpto acc hit pl g i q = true := by
  simp [marksUpto, h]

/-- The number of marked places among the first `N`. -/
def markCount (N : ℕ) (g : ℕ → Bool) : ℕ := ((List.range N).filter g).length

theorem markCount_le (N : ℕ) (g : ℕ → Bool) : markCount N g ≤ N := by
  unfold markCount
  exact (List.length_filter_le _ _).trans (by simp)

/-- Setting a mark at a place `q < N` that was not marked adds one to the count. -/
theorem markCount_set {N q : ℕ} (hq : q < N) (g : ℕ → Bool) (hg : g q = false) :
    markCount N (fun r => g r || decide (q = r)) = markCount N g + 1 := by
  unfold markCount
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
      List.filter_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hlt | rfl
    · rw [ih hlt]
      have hne : ¬ q = N := by omega
      by_cases hgN : g N = true <;> simp [hgN, hne]
    · have hnot : ∀ r ∈ List.range q, (g r || decide (q = r)) = g r := by
        intro r hr
        have : ¬ q = r := by have := List.mem_range.1 hr; omega
        simp [this]
      rw [List.filter_congr hnot]
      simp [hg]

/-- **Scans are failures or new marks**: the number of scans among the first `w` query pairs, plus
the marks among the first `N` places before them, is at most the number of failed scans plus the
marks after them.  Places of the query pairs are below `N`. -/
theorem aeExecsUpto_le (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) (N w : ℕ)
    (hpl : ∀ i < w, pl i < N) :
    aeExecsUpto acc hit pl g w + markCount N g
      ≤ failsUpto acc hit w + markCount N (marksUpto acc hit pl g w) := by
  induction w with
  | zero => simp [aeExecsUpto, failsUpto, marksUpto_zero]
  | succ w ih =>
    have ih := ih fun i hi => hpl i (by omega)
    rw [aeExecsUpto_succ, failsUpto_succ]
    have hfun : marksUpto acc hit pl g (w + 1) =
        fun q => marksUpto acc hit pl g w q || (acc w && hit w && decide (pl w = q)) := by
      funext q
      exact marksUpto_succ acc hit pl g w q
    rw [hfun]
    unfold aeExecAt
    set G := marksUpto acc hit pl g w
    have hpw := hpl w (by omega)
    by_cases hb : (acc w && hit w) = true
    · have ha : acc w = true := by simp_all
      have hh : hit w = true := by simp_all
      by_cases hm : G (pl w) = true
      · have hsame : (fun q => G q || (acc w && hit w && decide (pl w = q))) = G := by
          funext q
          by_cases hq : pl w = q
          · subst hq; simp [hm]
          · simp [hq]
        rw [hsame]
        simp [ha, hh, hm]
        omega
      · have hm' : G (pl w) = false := by simpa using hm
        have hset := markCount_set hpw G hm'
        have hfun' : (fun q => G q || (acc w && hit w && decide (pl w = q))) =
            fun r => G r || decide (pl w = r) := by
          funext q; simp [ha, hh]
        rw [hfun', hset]
        simp [ha, hh, hm']
        omega
    · have hsame : (fun q => G q || (acc w && hit w && decide (pl w = q))) = G := by
        funext q
        simp only [Bool.not_eq_true] at hb
        simp [hb]
      rw [hsame]
      rcases ha : acc w <;> rcases hh : hit w <;> simp_all <;> split_ifs <;> omega

/-! ## The marks in the memory -/

/-- The memory `μ` with the `N` cells from `fl` holding the marks `g`. -/
def withMarks (μ : ℕ → ℤ) (fl N : ℕ) (g : ℕ → Bool) : ℕ → ℤ :=
  fun a => if fl ≤ a ∧ a < fl + N then bit (g (a - fl)) else μ a

theorem withMarks_out {μ : ℕ → ℤ} {fl N a : ℕ} (g : ℕ → Bool) (h : a < fl ∨ fl + N ≤ a) :
    withMarks μ fl N g a = μ a := by
  unfold withMarks
  rw [if_neg (by omega)]

theorem withMarks_in {μ : ℕ → ℤ} {fl N q : ℕ} (g : ℕ → Bool) (h : q < N) :
    withMarks μ fl N g (fl + q) = bit (g q) := by
  unfold withMarks
  rw [if_pos (by omega), Nat.add_sub_cancel_left]

/-- Writing the mark of a place. -/
theorem update_withMarks {μ : ℕ → ℤ} {fl N q : ℕ} (g : ℕ → Bool) (hq : q < N) (b : Bool) :
    Function.update (withMarks μ fl N g) (fl + q) (bit b) =
      withMarks μ fl N (fun r => if r = q then b else g r) := by
  funext a
  by_cases ha : a = fl + q
  · subst ha
    rw [Function.update_self, withMarks_in _ hq, if_pos rfl]
  · rw [Function.update_of_ne ha]
    unfold withMarks
    split_ifs with h
    · dsimp only; rw [if_neg (by omega)]
    · rfl

theorem bit_eq_zero_iff (b : Bool) : bit b = 0 ↔ b = false := by
  cases b <;> simp [bit]

/-! ## The routine -/

namespace ScanPairsAE

/-- The locals of `scanPairsAE`.  The arguments: the addresses of the answers and of the rows and
the columns of the query pairs, their number `w`, the address of the marks, the addresses of the
three arrays of weights, `n`, and the first vertex and the number of vertices of the piece.  Then
the counter, the place of the pair, and the result of a scan. -/
abbrev Out : ℕ := 0
@[inherit_doc Out] abbrev Rows : ℕ := 1
@[inherit_doc Out] abbrev Cols : ℕ := 2
@[inherit_doc Out] abbrev Num : ℕ := 3
@[inherit_doc Out] abbrev Fl : ℕ := 4
@[inherit_doc Out] abbrev AdrAB : ℕ := 5
@[inherit_doc Out] abbrev AdrBC : ℕ := 6
@[inherit_doc Out] abbrev AdrAC : ℕ := 7
@[inherit_doc Out] abbrev Size : ℕ := 8
@[inherit_doc Out] abbrev First : ℕ := 9
@[inherit_doc Out] abbrev Len : ℕ := 10
@[inherit_doc Out] abbrev Cnt : ℕ := 11
@[inherit_doc Out] abbrev Pl : ℕ := 12
@[inherit_doc Out] abbrev Res : ℕ := 13

end ScanPairsAE

open ScanPairsAE in
/-- One query pair: if out[i] ≠ 0 then pl := qa[i] n + qb[i]; if fl[pl] = 0 then
fl[pl] := scan(ab, bc, ac, n, qa[i], qb[i], c0, len). -/
def scanPairsAEStep (pScan : ℕ) : Stmt :=
  .ite (M (v Out +' v Cnt) =' k 0) .skip
    (.set Pl (M (v Rows +' v Cnt) *' v Size +' M (v Cols +' v Cnt)) ;;
      .ite (M (v Fl +' v Pl) =' k 0)
        (.call pScan [v AdrAB, v AdrBC, v AdrAC, v Size, M (v Rows +' v Cnt), M (v Cols +' v Cnt),
          v First, v Len] Res ;;
          .store (v Fl +' v Pl) (v Res))
        .skip)

open ScanPairsAE in
/-- scanPairsAE(out, qa, qb, w, fl, ab, bc, ac, n, c0, len); the parameter is the procedure number
of `scan`. -/
def scanPairsAEBody (pScan : ℕ) : Stmt :=
  .set Cnt (k 0) ;;
  .while (v Cnt <' v Num) (scanPairsAEStep pScan ;; .set Cnt (v Cnt +' k 1)) ;;
  .set 0 (k 0)

/-- The time of one round, given whether a scan is made. -/
def tAERound (len : ℕ) (exec : Bool) : ℕ := 60 + if exec then tScanCall len + 20 else 0

/-- The time for reading w answers and marks. -/
def tAEAnswers (w : ℕ) : ℕ := 70 * w + 8

/-- The time of scanPairsAE, given the number of scans. -/
def tScanPairsAE (w len execs : ℕ) : ℕ := tAEAnswers w + (tScanCall len + 20) * execs

section

variable {pScan : ℕ} {μ : ℕ → ℤ} {out qa qb w fl ab bc ac n c0 len U : ℕ} {OUT AB BC AC : List ℤ}
  {QA QB : List ℕ} {g : ℕ → Bool}

/-- The place of the query pair number `i`. -/
abbrev plOf (n : ℕ) (QA QB : List ℕ) (i : ℕ) : ℕ := QA.getD i 0 * n + QB.getD i 0

/-- What `scanPairsAE` assumes about where the arrays lie: everything it reads lies outside the
marks, and the marks lie in the memory. -/
structure MarksApart (lim : Limits) (fl out qa qb w ab bc ac n : ℕ) : Prop where
  out : Apart out w fl (n * n)
  qa : Apart qa w fl (n * n)
  qb : Apart qb w fl (n * n)
  ab : Apart ab (n * n) fl (n * n)
  bc : Apart bc (n * n) fl (n * n)
  ac : Apart ac (n * n) fl (n * n)
  space : fl + n * n ≤ lim.space

/-- The state of `scanPairsAE` when `i` query pairs have been treated and the counter is `j`. -/
def scanPairsAEState (μ : ℕ → ℤ) (out qa qb w fl ab bc ac n c0 len : ℕ) (OUT AB BC AC : List ℤ)
    (QA QB : List ℕ) (g : ℕ → Bool) (i j : ℕ) (pl r : ℤ) : State :=
  ⟨frame [out, qa, qb, w, fl, ab, bc, ac, n, c0, len, j, pl, r],
    withMarks μ fl (n * n)
      (marksUpto (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g i)⟩

/-- The weights stand in the memory with marks. -/
theorem Weights.marked (C : Weights lim μ ab bc ac n U AB BC AC)
    (H : MarksApart lim fl out qa qb w ab bc ac n) (h : ℕ → Bool) :
    Weights lim (withMarks μ fl (n * n) h) ab bc ac n U AB BC AC := by
  light_facts C C.arrAB C.arrBC C.arrAC H
  have sAB : Seg (withMarks μ fl (n * n) h) ab AB := fun i hi => by
    rw [withMarks_out _ (by omega)]; exact C.arrAB.seg i hi
  have sBC : Seg (withMarks μ fl (n * n) h) bc BC := fun i hi => by
    rw [withMarks_out _ (by omega)]; exact C.arrBC.seg i hi
  have sAC : Seg (withMarks μ fl (n * n) h) ac AC := fun i hi => by
    rw [withMarks_out _ (by omega)]; exact C.arrAC.seg i hi
  exact ⟨C.hw, C.hU, { C.arrAB with seg := sAB }, { C.arrBC with seg := sBC },
    { C.arrAC with seg := sAC }⟩

/-- One query pair: a scan is made if the pair is accepted and not marked; its result becomes the
mark. -/
theorem scanPairsAEStep_spec (hp : P[pScan]? = some scanBody)
    (C : Weights lim μ ab bc ac n U AB BC AC) (A : Answers lim μ out qa qb w n OUT QA QB)
    (H : MarksApart lim fl out qa qb w ab bc ac n) (hd : d < lim.depth) (hc : c0 + len ≤ n)
    {i : ℕ} (hi : i < w) (pl r : ℤ) :
    Ends lim P d (scanPairsAEStep pScan)
      (scanPairsAEState μ out qa qb w fl ab bc ac n c0 len OUT AB BC AC QA QB g i i pl r)
      (tAERound len (aeExecAt (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g i))
      (fun σ => ∃ pl' r' : ℤ,
        σ = scanPairsAEState μ out qa qb w fl ab bc ac n c0 len OUT AB BC AC QA QB g (i + 1) i
          pl' r') := by
  light_facts C C.arrAB C.arrBC C.arrAC
  light_facts A A.arrOUT A.arrQA A.arrQB
  light_facts H
  have hreadOUT := A.arrOUT.read hi
  have hreadQA := A.arrQA.read hi
  have hreadQB := A.arrQB.read hi
  have ha := A.arrQA.getD_lt hi
  have hb := A.arrQB.getD_lt hi
  have hlenOUT := A.arrOUT.len
  have hlenQA := A.arrQA.len
  have hlenQB := A.arrQB.len
  set G := marksUpto (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g i with hG
  have hsucc : ∀ q, marksUpto (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g (i + 1) q
      = (G q || (accOf OUT i && hitOf n AB BC AC QA QB c0 len i && decide (plOf n QA QB i = q))) :=
    marksUpto_succ _ _ _ _ i
  -- the memory with marks reads the same outside the marks
  have rOUT : withMarks μ fl (n * n) G (out + i) = OUT.getD i 0 := by
    rw [withMarks_out _ (by omega)]; exact hreadOUT
  have rQA : withMarks μ fl (n * n) G (qa + i) = (QA.getD i 0 : ℤ) := by
    rw [withMarks_out _ (by omega)]; exact hreadQA
  have rQB : withMarks μ fl (n * n) G (qb + i) = (QB.getD i 0 : ℤ) := by
    rw [withMarks_out _ (by omega)]; exact hreadQB
  have hpl : plOf n QA QB i < n * n := Nat.mul_add_lt_mul ha hb
  have rFL : withMarks μ fl (n * n) G (fl + plOf n QA QB i) = bit (G (plOf n QA QB i)) :=
    withMarks_in _ hpl
  unfold scanPairsAEStep scanPairsAEState tAERound aeExecAt
  rw [← hG]
  generalize hacc : accOf OUT i = acc at hsucc
  have haccv : acc = decide (OUT.getD i 0 ≠ 0) := hacc.symm
  generalize hans : OUT.getD i 0 = answer at rOUT haccv
  have hqv : ((QA.getD i 0 : ℕ) : ℤ) * (n : ℤ) + ((QB.getD i 0 : ℕ) : ℤ) = ((plOf n QA QB i : ℕ) : ℤ) := by
    push_cast; ring
  have hplspace : fl + plOf n QA QB i < lim.space := by omega
  generalize hpq : plOf n QA QB i = q at rFL hpl hsucc hqv hplspace ⊢
  -- if out[i] = 0
  by_cases hz : answer = 0
  · subst haccv
    have hsame : marksUpto (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g (i + 1)
        = G := by funext q'; rw [hsucc]; simp [hz]
    refine Ends.iteLast (fun _ => Ends.skip ⟨pl, r, ?_⟩) (fun h => absurd ?_ h) (by light_side [rOUT])
    · rw [hsame]
    · simp [rOUT, hz]
  refine Ends.iteLast (fun h => absurd h (by simp [rOUT, hz])) (fun _ => ?_) (by light_side [rOUT])
  have hacc1 : acc = true := by simp [haccv, hz]
  rw [hacc1]
  -- pl := qa[i] n + qb[i]
  have hqv2 : ((QA[i]?.getD 0 : ℕ) : ℤ) * (n : ℤ) + ((QB[i]?.getD 0 : ℕ) : ℤ) = q := by
    simpa [List.getD_eq_getElem?_getD] using hqv
  have hqn : (0 : ℤ) ≤ ((QA[i]?.getD 0 : ℕ) : ℤ) * (n : ℤ) := by positivity
  have hqn2 : ((QA[i]?.getD 0 : ℕ) : ℤ) * (n : ℤ) ≤ q := by omega
  refine Ends.setToThen (q : ℤ) ?_ (by light_side [rQA, rQB, hqv, hqv2, hqn, hqn2])
  -- if fl[pl] = 0
  by_cases hm : G q = true
  · have hsame : marksUpto (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g (i + 1)
        = G := by
      funext q'
      rw [hsucc]
      by_cases hq : q = q'
      · subst hq; simp [hm]
      · simp [hq]
    refine Ends.iteLast (fun h => absurd h ?_) (fun _ => Ends.skip ⟨q, r, ?_⟩) (by light_side)
    · simp [rFL, hm, bit]
    · simp [hsame, setLocal]
  · have hm' : G q = false := by simpa using hm
    refine Ends.iteLast (fun _ => ?_) (fun h => absurd (by simp [rFL, hm', bit]) h)
      (by light_side [rFL])
    -- res := scan(ab, bc, ac, n, qa[i], qb[i], c0, len)
    refine Ends.callToThen (scan_meets hp (C.marked H G) ha hb hc) ?_
      (by light_side [rQA, rQB]) (by omega)
      (by simp [hm', tScanCall]; omega)
    rintro _ _ ⟨rfl, rfl⟩
    -- fl[pl] := res
    refine Ends.storeTo (fl + q) (flag (scanHit n AB BC AC (QA.getD i 0) (QB.getD i 0) c0 len = true))
      ⟨q, flag (scanHit n AB BC AC (QA.getD i 0) (QB.getD i 0) c0 len = true), ?_⟩
      (by light_side) (by simp [hm', tScanCall]; omega)
    rw [flag_eq_bit, update_withMarks _ hpl]
    congr 2
    funext q'
    rw [hsucc]
    by_cases hq : q' = q
    · subst hq; simp [hm', hitOf, hacc1]
    · simp [hq, Ne.symm hq]


/-- The time of the rounds, added up. -/
theorem sum_scanPairsAE_rounds (acc hit : ℕ → Bool) (pl : ℕ → ℕ) (g : ℕ → Bool) (c a X w : ℕ) :
    ∑ i ∈ Finset.range w, (c + (a + if aeExecAt acc hit pl g i then X else 0))
      = (c + a) * w + X * aeExecsUpto acc hit pl g w := by
  induction w with
  | zero => simp [aeExecsUpto]
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, aeExecsUpto_succ]
    split_ifs <;> ring

/-- **scanPairsAE** sets the marks of the accepted query pairs whose scans succeed; no other cell
changes; the time depends on the number of scans that are made. -/
theorem scanPairsAE_spec (hp : P[pScan]? = some scanBody) (C : Weights lim μ ab bc ac n U AB BC AC)
    (A : Answers lim μ out qa qb w n OUT QA QB) (H : MarksApart lim fl out qa qb w ab bc ac n)
    (hd : d < lim.depth) (hc : c0 + len ≤ n) :
    Ends lim P d (scanPairsAEBody pScan)
      ⟨frame [out, qa, qb, w, fl, ab, bc, ac, n, c0, len], withMarks μ fl (n * n) g⟩
      (tScanPairsAE w len (aeExecsUpto (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g w))
      fun σ' => σ'.mem = withMarks μ fl (n * n)
        (marksUpto (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g w) := by
  light_facts C C.arrAB C.arrBC C.arrAC
  light_facts A A.arrOUT A.arrQA A.arrQB
  unfold tScanPairsAE tAEAnswers
  -- i := 0
  light_set (0 : ℕ)
  have hsum := sum_scanPairsAE_rounds (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g
    4 64 (tScanCall len + 20) w
  -- while i < w
  refine Ends.next _ (Ends.while
    (fun i σ => ∃ pl r : ℤ,
      σ = scanPairsAEState μ out qa qb w fl ab bc ac n c0 len OUT AB BC AC QA QB g i i pl r) w
    (fun i => 64 + if aeExecAt (accOf OUT) (hitOf n AB BC AC QA QB c0 len) (plOf n QA QB) g i
      then tScanCall len + 20 else 0) ?start ?round ?done)
    (by simp only [Cond.cost, Expr.cost, Nat.reduceAdd]; omega)
  case start =>
    refine ⟨0, 0, ?_⟩
    simp only [scanPairsAEState, marksUpto_zero]
    congr 1
    rw [← frame_append_zeros _ 2]
    simp [setLocal]
  case round =>
    rintro i _ hi ⟨pl, r, rfl⟩
    refine ⟨by simp, by simp [scanPairsAEState]; omega, ?_⟩
    -- the query pair number i; then i := i + 1
    refine Ends.next _ ((scanPairsAEStep_spec hp C A H hd hc hi pl r).mono le_rfl ?_)
      (by simp only [tAERound]; split_ifs <;> omega)
    rintro _ ⟨pl', r', rfl⟩
    light_set (i + 1 : ℕ) using tAERound
    exact ⟨pl', r', by simp [scanPairsAEState]⟩
  case done =>
    rintro _ ⟨pl, r, rfl⟩
    exact ⟨by simp, by simp [scanPairsAEState],
      Ends.setTo (0 : ℤ) rfl (by simp; omega) (by simp only [Cond.cost, Expr.cost, Nat.reduceAdd]; omega)⟩

end

end Light.Sec3

end
end

section

/-!
# The host of Theorem 17: the list of its instances, as pure data

Proof of Theorem 17, "For each chunk 𝒬 ⊆ W_ϱ and each piece C_k form the instance".  After the prime
has been chosen, the host runs one loop over all instances: instance number `t` belongs to the piece
number `t / chunkCount` of `C` and to the chunk number `t % chunkCount` of the table of chunks.
This file defines what the host writes (`matX`, `matY`, `WI`, `WJ`), what the solver answers
(`ans`), which query pairs are accepted and which scans succeed (`acc`, `hit`), and whether a zero
triangle has been found before instance `t` (`found`).  The class of a residue `ϱ < p` is the
paper's `W_ϱ`: the pairs `(a, b)` whose weight is congruent to `ϱ` modulo `p`.  The pairs are listed
class after class, in the order of the residues, and a chunk is a segment of a class.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-- The hypotheses of Theorem 17 on its parameters, in natural numbers: "Let 16 ≤ D ≤ n, and let
1 ≤ g ≤ √D be an integer." -/
structure BigCase (n D g : ℕ) : Prop where
  sixteen_le : 16 ≤ D
  le_n : D ≤ n
  one_le_g : 1 ≤ g
  g_le_sqrt : g ≤ Nat.sqrt D

/-- The data on which the loop over the instances depends. -/
structure HostData : Type where
  /-- The number of vertices of each part. -/
  n : ℕ
  /-- The bound on the number of middle vertices of an instance of Lop-AE-SparseTri, that is, the
  inner dimension of its matrices `X` and `Y`. -/
  D : ℕ
  /-- The prime. -/
  p : ℕ
  /-- The number of vertices of a piece of `C`. -/
  q : ℕ
  /-- The largest number of query pairs of an instance. -/
  cap : ℕ
  /-- The weights of the edges `(a, b)`, row by row. -/
  AB : List ℤ
  /-- The weights of the edges `(b, c)`, row by row. -/
  BC : List ℤ
  /-- The weights of the edges `(a, c)`, row by row. -/
  AC : List ℤ

namespace HostData

variable (X : HostData)

/-- The residues modulo `p` of the weights of the edges `(a, b)`. -/
def RAB : List ℕ := residList X.p X.AB
/-- The residues modulo `p` of the weights of the edges `(b, c)`. -/
def RBC : List ℕ := residList X.p X.BC
/-- The residues modulo `p` of the weights of the edges `(a, c)`. -/
def RAC : List ℕ := residList X.p X.AC
/-- The rows `a` of all pairs `(a, b)`, class after class. -/
def QI : List ℕ := queryRows X.n X.p X.RAB
/-- The columns `b` of all pairs `(a, b)`, class after class. -/
def QJ : List ℕ := queryCols X.n X.p X.RAB
/-- The table of the chunks. -/
def CT : List Chunk := chunkTab X.n X.p X.cap X.RAB
/-- The number of chunks. -/
def chunkCount : ℕ := X.CT.length
/-- The number of pieces. -/
def h : ℕ := X.n ⌈/⌉ X.q
/-- The number of instances. -/
def m : ℕ := X.h * X.chunkCount

/-- The first vertex of the piece of instance t. -/
def c0 (t : ℕ) : ℕ := t / X.chunkCount * X.q
/-- The number of vertices of the piece of instance t. -/
def len (t : ℕ) : ℕ := min X.q (X.n - X.c0 t)
/-- The chunk of instance t. -/
def chunk (t : ℕ) : Chunk := X.CT.getD (t % X.chunkCount) ⟨0, 0, 0⟩
/-- The residue `ϱ` of the chunk of instance t. -/
def rho (t : ℕ) : ℕ := (X.chunk t).residue
/-- The first place of the chunk of instance t in the list of all pairs. -/
def lo (t : ℕ) : ℕ := (X.chunk t).start
/-- The number of query pairs of instance t. -/
def w (t : ℕ) : ℕ := (X.chunk t).len

/-- The matrix `X` of instance t. -/
def matX (t : ℕ) : List ℤ := xList X.n X.D X.p (X.c0 t) (X.len t) (X.rho t) X.RAC
/-- The matrix `Y` of instance t. -/
def matY (t : ℕ) : List ℤ := yList X.n X.D X.p (X.c0 t) (X.len t) X.RBC
/-- The rows of the query pairs of instance t. -/
def WI (t : ℕ) : List ℕ := (X.QI.drop (X.lo t)).take (X.w t)
/-- The columns of the query pairs of instance t. -/
def WJ (t : ℕ) : List ℕ := (X.QJ.drop (X.lo t)).take (X.w t)

/-- The answers of a solver of Lop-AE-SparseTri to instance t. -/
def ans (t : ℕ) : List ℤ :=
  (thinOut X.n X.D (X.matX t) (X.matY t) (X.WI t) (X.WJ t)).map fun v => if v = 0 then 0 else 1

/-- The query pair number i of instance t is accepted. -/
def acc (t i : ℕ) : Bool := decide ((X.ans t).getD i 0 ≠ 0)
/-- The scan for the query pair number i of instance t succeeds. -/
def hit (t i : ℕ) : Bool :=
  scanHit X.n X.AB X.BC X.AC ((X.WI t).getD i 0) ((X.WJ t).getD i 0) (X.c0 t) (X.len t)

/-- A zero triangle has been found before instance t. -/
def found : ℕ → Bool
  | 0 => false
  | t + 1 => foundAt (X.acc t) (X.hit t) (found t) (X.w t)

/-- The number of scans made for instance t. -/
def execs (t : ℕ) : ℕ := execsUpto (X.acc t) (X.hit t) (X.found t) (X.w t)
/-- The number of accepted query pairs of instance t whose scan fails or would fail. -/
def fails (t : ℕ) : ℕ := failsUpto (X.acc t) (X.hit t) (X.w t)

end HostData

end Light.Sec3

end
end

section

/-!
# The host of Theorem 17: what is true of the list of its instances

Proof of Theorem 17.  A `HostData` describes the instances that the host forms after the prime has
been chosen, the answers of the solver, and the scans.  This file proves, without any program in
sight:

* the instances are well formed: pieces, chunks, query pairs and matrices have the sizes that the
  solver asks for (`Valid.piece_le`, `Valid.lo_add_le`, `Valid.length_WI`, `length_matX`, …);
* the query pair number `i` of instance `t` is `(rowOf t i, colOf t i)`, read off its place
  `a n + b` (`getD_WI`, `getD_WJ`), which is the entry at position `lo t + i` of the list of all
  pairs; every pair meets every vertex of `C` in some instance (`Valid.exists_query`);
* a query pair `(a, b)` is accepted if and only if the piece has a vertex `c` with `p ∣ S(a,b,c)`,
  where `S(a,b,c) = w(a,b) + w(b,c) + w(a,c)` is `sumAt` (`acc_iff`), and its scan succeeds if and
  only if the piece has a `c` with `S(a,b,c) = 0` (`hit_iff`);
* a zero triangle is found if and only if there is one (`found_m`; for the reduction on finite sets,
  of which `theorem_17` speaks, the same sentence is `TriangleInstance.exists_mem_acceptedPairs`,
  and neither proof uses the other);
* all scans but one fail (`sum_execs_le`);
* the parameters of Theorem 17 give valid data (`valid_of_params`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

namespace HostData

/-- What is assumed about the data: positive sizes, a piece with its labels fits into the middle
part, and three lists of `n²` weights. -/
structure Valid (X : HostData) : Prop where
  n_pos : 1 ≤ X.n
  p_pos : 1 ≤ X.p
  q_pos : 1 ≤ X.q
  cap_pos : 1 ≤ X.cap
  qp_le : X.q * X.p ≤ X.D
  lenAB : X.AB.length = X.n * X.n
  lenBC : X.BC.length = X.n * X.n
  lenAC : X.AC.length = X.n * X.n

variable {X : HostData}

/-! ## Residues, pieces and chunks -/

/-- The prime is not 0. -/
theorem Valid.p_ne (hv : X.Valid) : X.p ≠ 0 := Nat.ne_of_gt hv.p_pos

/-- All residues are below `p`. -/
theorem Valid.rab_lt (hv : X.Valid) (i : ℕ) : X.RAB.getD i 0 < X.p := by
  rw [RAB, getD_residList]
  exact resid_lt hv.p_ne _

/-- The list of all pairs has `n²` entries. -/
theorem Valid.length_sortedIdx (hv : X.Valid) : (sortedIdx X.n X.p X.RAB).length = X.n * X.n := by
  rw [length_sortedIdx_eq, classStart_eq_sq fun i _ => hv.rab_lt i]

/-- The number `t / chunkCount` of the piece of an instance `t < m` is below the number of pieces.
-/
theorem div_chunkCount_lt {t : ℕ} (ht : t < X.m) : t / X.chunkCount < X.h :=
  Nat.div_lt_of_lt_mul' ht

/-- The number `t % chunkCount` of the chunk of an instance `t < m` is below the number of chunks.
-/
theorem mod_chunkCount_lt {t : ℕ} (ht : t < X.m) : t % X.chunkCount < X.chunkCount :=
  Nat.mod_lt_of_lt_mul ht

/-- The chunk of an instance is an entry of the table of the chunks. -/
theorem chunk_mem {t : ℕ} (ht : t < X.m) : X.chunk t ∈ chunkTab X.n X.p X.cap X.RAB := by
  rw [chunk, List.getD_eq_getElem _ _ (mod_chunkCount_lt ht)]
  exact List.getElem_mem _

/-- The residue of a chunk is below `p`; a chunk has between 1 and `cap` pairs, and it ends within
the list of all pairs. -/
theorem Valid.chunk_entry (hv : X.Valid) {t : ℕ} (ht : t < X.m) :
    (X.chunk t).Fits X.n X.p X.cap :=
  chunkTab_entry hv.cap_pos (fun i _ => hv.rab_lt i) (chunk_mem ht)

/-- The residue of a chunk is below `p`. -/
theorem Valid.rho_lt (hv : X.Valid) {t : ℕ} (ht : t < X.m) : X.rho t < X.p :=
  (hv.chunk_entry ht).residue_lt

/-- A chunk has at most `cap` pairs. -/
theorem w_le_cap (X : HostData) {t : ℕ} (ht : t < X.m) : X.w t ≤ X.cap := by
  obtain ⟨rho, -, i, -, h⟩ := (mem_chunkTab _).1 (chunk_mem ht)
  rw [w, h]
  exact Nat.min_le_left _ _

/-- A chunk ends within the list of all pairs. -/
theorem Valid.lo_add_le (hv : X.Valid) {t : ℕ} (ht : t < X.m) : X.lo t + X.w t ≤ X.n * X.n :=
  (hv.chunk_entry ht).end_le

/-- A piece starts below `n`. -/
theorem Valid.c0_lt (hv : X.Valid) {t : ℕ} (ht : t < X.m) : X.c0 t < X.n :=
  (Nat.lt_ceilDiv_iff hv.q_pos).1 (div_chunkCount_lt ht)

/-- A piece has at most `q` vertices. -/
theorem len_le (X : HostData) (t : ℕ) : X.len t ≤ X.q := Nat.min_le_left _ _

/-- A piece ends within `C`. -/
theorem Valid.piece_le (hv : X.Valid) {t : ℕ} (ht : t < X.m) : X.c0 t + X.len t ≤ X.n := by
  have := hv.c0_lt ht
  rw [len]
  omega

/-- A piece with its labels fits into the middle part. -/
theorem Valid.len_mul_le (hv : X.Valid) (t : ℕ) : X.len t * X.p ≤ X.D :=
  (Nat.mul_le_mul_right _ (X.len_le t)).trans hv.qp_le

/-! ## The query pairs of an instance -/

/-- The place `a n + b` of the query pair `(a, b)` number `i` of instance `t`: the entry at position
`lo t + i` of the list of all pairs. -/
def place (X : HostData) (t i : ℕ) : ℕ := (sortedIdx X.n X.p X.RAB).getD (X.lo t + i) 0

/-- The vertex `a` of the query pair number `i` of instance `t`. -/
def rowOf (X : HostData) (t i : ℕ) : ℕ := X.place t i / X.n

/-- The vertex `b` of the query pair number `i` of instance `t`. -/
def colOf (X : HostData) (t i : ℕ) : ℕ := X.place t i % X.n

/-- The rows of the query pairs, as the host lists them. -/
theorem getD_WI {t i : ℕ} (hi : i < X.w t) : (X.WI t).getD i 0 = X.rowOf t i := by
  rw [WI, List.getD_take_of_lt _ hi, List.getD_drop, QI, queryRows, rowOf, place]
  simpa using List.getD_map (l := sortedIdx X.n X.p X.RAB) (d := 0) (n := X.lo t + i) (· / X.n)

/-- The columns of the query pairs, as the host lists them. -/
theorem getD_WJ {t i : ℕ} (hi : i < X.w t) : (X.WJ t).getD i 0 = X.colOf t i := by
  rw [WJ, List.getD_take_of_lt _ hi, List.getD_drop, QJ, queryCols, colOf, place]
  simpa using List.getD_map (l := sortedIdx X.n X.p X.RAB) (d := 0) (n := X.lo t + i) (· % X.n)

/-- A place is below `n²`. -/
theorem Valid.place_lt (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) :
    X.place t i < X.n * X.n := by
  have hend := hv.lo_add_le ht
  have hlen := hv.length_sortedIdx
  rw [place, List.getD_eq_getElem _ _ (by omega)]
  exact lt_of_mem_sortedIdx (List.getElem_mem _)

/-- The row of a query pair is a vertex of `A`. -/
theorem Valid.rowOf_lt (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) :
    X.rowOf t i < X.n := Nat.div_lt_of_lt_mul' (hv.place_lt ht hi)

/-- The column of a query pair is a vertex of `B`. -/
theorem Valid.colOf_lt (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) :
    X.colOf t i < X.n := Nat.mod_lt_of_lt_mul (hv.place_lt ht hi)

/-- The pair gives the place back. -/
theorem rowOf_mul_add_colOf (X : HostData) (t i : ℕ) :
    X.rowOf t i * X.n + X.colOf t i = X.place t i := Nat.div_add_mod' _ _

/-- The weight `w(a,b)` of a query pair has the residue of its chunk. -/
theorem Valid.rab_place (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) :
    X.RAB.getD (X.place t i) 0 = X.rho t := chunkTab_class hv.cap_pos (chunk_mem ht) hi

/-- The query pairs of an instance, from the places. -/
theorem zip_eq (X : HostData) (t : ℕ) :
    (X.WI t).zip (X.WJ t) =
      (((sortedIdx X.n X.p X.RAB).drop (X.lo t)).take (X.w t)).map fun s => (s / X.n, s % X.n) := by
  rw [WI, WJ, QI, QJ, queryRows, queryCols, ← List.map_drop, ← List.map_drop, ← List.map_take,
    ← List.map_take, List.zip_map']

/-- No query pair is listed twice. -/
theorem nodup_zip (X : HostData) (t : ℕ) : ((X.WI t).zip (X.WJ t)).Nodup := by
  rw [zip_eq]
  refine (((sortedIdx_nodup X.n X.p X.RAB).sublist (List.drop_sublist _ _)).sublist
    (List.take_sublist _ _)).map fun s s' h => ?_
  simp only [Prod.mk.injEq] at h
  rw [← Nat.div_add_mod s X.n, ← Nat.div_add_mod s' X.n, h.1, h.2]

/-- The rows of the query pairs are vertices of `A`. -/
theorem lt_of_mem_WI {t a : ℕ} (ha : a ∈ X.WI t) : a < X.n := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop (List.mem_of_mem_take ha))
  exact Nat.div_lt_of_lt_mul' (lt_of_mem_sortedIdx hs)

/-- The columns of the query pairs are vertices of `B`. -/
theorem lt_of_mem_WJ {t b : ℕ} (hb : b ∈ X.WJ t) : b < X.n := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop (List.mem_of_mem_take hb))
  exact Nat.mod_lt_of_lt_mul (lt_of_mem_sortedIdx hs)

/-- The list of the rows of all pairs has `n²` entries. -/
theorem Valid.length_QI (hv : X.Valid) : X.QI.length = X.n * X.n := by
  rw [QI, queryRows, List.length_map, hv.length_sortedIdx]

/-- The list of the columns of all pairs has `n²` entries. -/
theorem Valid.length_QJ (hv : X.Valid) : X.QJ.length = X.n * X.n := by
  rw [QJ, queryCols, List.length_map, hv.length_sortedIdx]

/-- An instance lists the row of each of its query pairs. -/
theorem Valid.length_WI (hv : X.Valid) {t : ℕ} (ht : t < X.m) : (X.WI t).length = X.w t := by
  have := hv.lo_add_le ht
  rw [WI, List.length_take, List.length_drop, hv.length_QI]
  omega

/-- An instance lists the column of each of its query pairs. -/
theorem Valid.length_WJ (hv : X.Valid) {t : ℕ} (ht : t < X.m) : (X.WJ t).length = X.w t := by
  have := hv.lo_add_le ht
  rw [WJ, List.length_take, List.length_drop, hv.length_QJ]
  omega

/-! ## The two matrices of an instance -/

/-- The matrix `X` has `n` rows and `D` columns. -/
theorem length_matX (X : HostData) (t : ℕ) : (X.matX t).length = X.n * X.D := by simp [matX, xList]

/-- The matrix `Y` has `D` rows and `n` columns. -/
theorem length_matY (X : HostData) (t : ℕ) : (X.matY t).length = X.D * X.n := by simp [matY, yList]

/-- The entries of `X` are 0 and 1. -/
theorem matX_zero_or_one (X : HostData) (t : ℕ) : ∀ e ∈ X.matX t, e = 0 ∨ e = 1 := by
  intro e he
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact (ite_eq_or_eq _ _ _).symm

/-- The entries of `Y` are 0 and 1. -/
theorem matY_zero_or_one (X : HostData) (t : ℕ) : ∀ e ∈ X.matY t, e = 0 ∨ e = 1 := by
  intro e he
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact (ite_eq_or_eq _ _ _).symm

/-- Every place stands at some position of the list of all pairs. -/
theorem Valid.exists_getD_sortedIdx (hv : X.Valid) {s : ℕ} (hs : s < X.n * X.n) :
    ∃ j < X.n * X.n, (sortedIdx X.n X.p X.RAB).getD j 0 = s := by
  have hmem : s ∈ sortedIdx X.n X.p X.RAB :=
    List.mem_flatMap.2 ⟨X.RAB.getD s 0, List.mem_range.2 (hv.rab_lt s), mem_classIdx.2 ⟨hs, rfl⟩⟩
  obtain ⟨j, hj, hjs⟩ := List.getElem_of_mem hmem
  exact ⟨j, hv.length_sortedIdx ▸ hj, (List.getD_eq_getElem _ _ hj).trans hjs⟩

/-- Proof of Theorem 17, "its c lies in some piece": every pair `(a, b)` is a query pair of an
instance whose piece contains a given vertex `c`. -/
theorem Valid.exists_query (hv : X.Valid) {a b c : ℕ} (ha : a < X.n) (hb : b < X.n)
    (hc : c < X.n) :
    ∃ t < X.m, ∃ i < X.w t,
      X.rowOf t i = a ∧ X.colOf t i = b ∧ ∃ c' < X.len t, X.c0 t + c' = c := by
  -- The position `j` of the pair in the list of all pairs, and the chunk `k` of that position.
  obtain ⟨j, hj, hplace⟩ := hv.exists_getD_sortedIdx (Nat.mul_add_lt_mul ha hb)
  obtain ⟨y, hy, hlo, hhi⟩ := chunkTab_cover hv.cap_pos (fun i _ => hv.rab_lt i) hj
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  -- The instance of that chunk and of the piece of `c`.
  have hpiece : c / X.q < X.h :=
    (Nat.lt_ceilDiv_iff hv.q_pos).2 (lt_of_le_of_lt (Nat.div_mul_le_self c X.q) hc)
  obtain ⟨t, ht, hdiv, hmod⟩ : ∃ t < X.m, t / X.chunkCount = c / X.q ∧ t % X.chunkCount = k :=
    ⟨_, Nat.mul_add_lt_mul hpiece hk, Nat.mul_add_div_of_lt hk, Nat.mul_add_mod_of_lt hk⟩
  have hentry : X.chunk t = (chunkTab X.n X.p X.cap X.RAB)[k] := by
    rw [chunk, hmod]
    exact List.getD_eq_getElem _ _ hk
  have hlo' : X.lo t ≤ j := by rw [lo, hentry]; exact hlo
  have hhi' : j < X.lo t + X.w t := by rw [lo, w, hentry]; exact hhi
  have hpair : X.place t (j - X.lo t) = a * X.n + b := by
    rw [place, Nat.add_sub_cancel' hlo', hplace]
  have hdivmod := Nat.div_add_mod' c X.q
  refine ⟨t, ht, j - X.lo t, by omega, ?_, ?_, c % X.q, ?_, ?_⟩
  · rw [rowOf, hpair, Nat.mul_add_div_of_lt hb]
  · rw [colOf, hpair, Nat.mul_add_mod_of_lt hb]
  · have := Nat.mod_lt c hv.q_pos
    rw [len, c0, hdiv]
    omega
  · rw [c0, hdiv, hdivmod]

/-! ## Acceptance -/

/-- The weight `S(a,b,c) = w(a,b) + w(b,c) + w(a,c)` of the triangle `(a, b, c)`, read from the
three lists. -/
def sumAt (X : HostData) (a b c : ℕ) : ℤ :=
  X.AB.getD (a * X.n + b) 0 + X.BC.getD (b * X.n + c) 0 + X.AC.getD (a * X.n + c) 0

/-- A sum of numbers that are 0 or 1 is not 0 if and only if one of them is 1. -/
private theorem sum_ne_zero_iff (f : ℕ → ℤ) (N : ℕ) (h01 : ∀ k < N, f k = 0 ∨ f k = 1) :
    ((List.range N).map f).sum ≠ 0 ↔ ∃ k < N, f k = 1 := by
  have hnonneg : ∀ k ∈ Finset.range N, 0 ≤ f k := fun k hk => by
    rcases h01 k (Finset.mem_range.1 hk) with h | h <;> omega
  rw [List.sum_map_range, Ne, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro hne
    by_contra hnone
    exact hne fun k hk => (h01 k (Finset.mem_range.1 hk)).resolve_right
      fun hone => hnone ⟨k, Finset.mem_range.1 hk, hone⟩
  · rintro ⟨k, hk, hone⟩ hall
    have := hall k (Finset.mem_range.2 hk)
    omega

/-- Proof of Theorem 17: "the condition S(a,b,c) ≡ 0 (mod p) has become the equality w(a,c) + ϱ ≡
−w(b,c) of a label of (a,c) and a label of (b,c)".  Here `wAC`, `wAB` and `wBC` are the three
weights, and `ϱ` is the residue of `wAB`. -/
private theorem labels_eq_iff {p : ℕ} (hp : p ≠ 0) (wAC wAB wBC : ℤ) :
    (resid p wAC + resid p wAB) % p = (p - resid p wBC) % p ↔ (p : ℤ) ∣ wAB + wBC + wAC := by
  have hleft : ((resid p wAC + resid p wAB : ℕ) : ℤ) ≡ wAC + wAB [ZMOD (p : ℤ)] := by
    push_cast
    rw [resid_cast hp, resid_cast hp]
    exact (Int.mod_modEq wAC p).add (Int.mod_modEq wAB p)
  have hright : ((p - resid p wBC : ℕ) : ℤ) ≡ -wBC [ZMOD (p : ℤ)] := by
    rw [Nat.cast_sub (resid_lt hp wBC).le, resid_cast hp]
    simpa using (Int.modEq_zero_iff_dvd.2 (dvd_refl (p : ℤ))).sub (Int.mod_modEq wBC p)
  have hiff : wAC + wAB ≡ -wBC [ZMOD (p : ℤ)] ↔ (p : ℤ) ∣ wAB + wBC + wAC := by
    rw [Int.modEq_iff_dvd, ← dvd_neg, show -(-wBC - (wAC + wAB)) = wAB + wBC + wAC by ring]
  rw [← hiff, ← Nat.ModEq, ← Int.natCast_modEq_iff]
  exact ⟨fun h => (hleft.symm.trans h).trans hright, fun h => (hleft.trans h).trans hright.symm⟩

/-- An entry of the matrix `X` of an instance. -/
private theorem getD_xList {n D p c0 len rho : ℕ} {RAC : List ℕ} {a k : ℕ} (ha : a < n)
    (hk : k < D) :
    (xList n D p c0 len rho RAC).getD (a * D + k) 0 =
      if k / p < len ∧ k % p = (RAC.getD (a * n + c0 + k / p) 0 + rho) % p then 1 else 0 := by
  rw [xList, List.getD_map_range _ (Nat.mul_add_lt_mul ha hk), Nat.mul_add_mod_of_lt hk,
    Nat.mul_add_div_of_lt hk]

/-- An entry of the matrix `Y` of an instance. -/
private theorem getD_yList {n D p c0 len : ℕ} {RBC : List ℕ} {b k : ℕ} (hb : b < n) (hk : k < D) :
    (yList n D p c0 len RBC).getD (k * n + b) 0 =
      if k / p < len ∧ k % p = (p - RBC.getD (b * n + c0 + k / p) 0) % p then 1 else 0 := by
  rw [yList, List.getD_map_range _ (Nat.mul_add_lt_mul hk hb), Nat.mul_add_mod_of_lt hb,
    Nat.mul_add_div_of_lt hb]

/-- The entry `(XY)[a, b]` of an instance is not 0 if and only if the labels of `a` and `b` agree at
some vertex of the piece. -/
private theorem thinEntry_ne_zero_iff {n D p c0 len rho : ℕ} {RAC RBC : List ℕ} {a b : ℕ}
    (hp : p ≠ 0) (hlen : len * p ≤ D) (ha : a < n) (hb : b < n) :
    thinEntry n D (xList n D p c0 len rho RAC) (yList n D p c0 len RBC) a b ≠ 0 ↔
      ∃ c < len,
        (RAC.getD (a * n + c0 + c) 0 + rho) % p = (p - RBC.getD (b * n + c0 + c) 0) % p := by
  rw [thinEntry, sum_ne_zero_iff]
  · constructor
    · -- The column `k` is the middle vertex `(c, σ)` with `c = k / p` and `σ = k % p`.
      rintro ⟨k, hk, hone⟩
      rw [getD_xList ha hk, getD_yList hb hk] at hone
      split_ifs at hone with hX hY
      · exact ⟨k / p, hX.1, hX.2.symm.trans hY.2⟩
      all_goals simp at hone
    · -- The middle vertex `(c, σ)` with the common label `σ` is the column `c p + σ`.
      rintro ⟨c, hc, hlabel⟩
      have hσ : (RAC.getD (a * n + c0 + c) 0 + rho) % p < p := Nat.mod_lt _ (Nat.pos_of_ne_zero hp)
      have hk := (Nat.mul_add_lt_mul hc hσ).trans_le hlen
      refine ⟨_, hk, ?_⟩
      rw [getD_xList ha hk, getD_yList hb hk, Nat.mul_add_div_of_lt hσ, Nat.mul_add_mod_of_lt hσ,
        if_pos ⟨hc, rfl⟩, if_pos ⟨hc, hlabel⟩, mul_one]
  · intro k hk
    rw [getD_xList ha hk, getD_yList hb hk]
    split_ifs <;> simp

/-- The answer of the solver for a query pair: 1 if `(XY)[a, b] ≠ 0`, and 0 otherwise. -/
theorem Valid.getD_ans (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) :
    (X.ans t).getD i 0 =
      if thinEntry X.n X.D (X.matX t) (X.matY t) (X.rowOf t i) (X.colOf t i) = 0 then 0 else 1 := by
  have hiI : i < (X.WI t).length := by rw [hv.length_WI ht]; exact hi
  have hiJ : i < (X.WJ t).length := by rw [hv.length_WJ ht]; exact hi
  have hzip : i < ((X.WI t).zip (X.WJ t)).length := by rw [List.length_zip]; omega
  rw [← getD_WI hi, ← getD_WJ hi, ans, thinOut, List.getD_eq_getElem _ _ (by simpa using hzip),
    List.getElem_map, List.getElem_map, List.getElem_zip, List.getD_eq_getElem _ _ hiI,
    List.getD_eq_getElem _ _ hiJ]

/-- Proof of Theorem 17: "a query pair (a,b) ∈ 𝒬 has a common neighbor if and only if some c ∈ C_k
has S(a,b,c) ≡ 0 (mod p)". -/
theorem acc_iff (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t) :
    X.acc t i = true ↔
      ∃ c < X.len t, (X.p : ℤ) ∣ X.sumAt (X.rowOf t i) (X.colOf t i) (X.c0 t + c) := by
  have hentry : X.acc t i = true ↔
      thinEntry X.n X.D (X.matX t) (X.matY t) (X.rowOf t i) (X.colOf t i) ≠ 0 := by
    rw [acc, decide_eq_true_eq, hv.getD_ans ht hi]
    split_ifs with h <;> simp [h]
  rw [hentry, matX, matY, thinEntry_ne_zero_iff hv.p_ne (hv.len_mul_le t) (hv.rowOf_lt ht hi)
    (hv.colOf_lt ht hi)]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [RAC, RBC, getD_residList, getD_residList, ← hv.rab_place ht hi, RAB, getD_residList,
    labels_eq_iff hv.p_ne, ← rowOf_mul_add_colOf, sumAt, Nat.add_assoc, Nat.add_assoc]

/-- Proof of Theorem 17, "scan the piece C_k of its instance for a c with S(a,b,c) = 0": when the
scan succeeds.
-/
theorem hit_iff {t i : ℕ} (hi : i < X.w t) :
    X.hit t i = true ↔ ∃ c < X.len t, X.sumAt (X.rowOf t i) (X.colOf t i) (X.c0 t + c) = 0 := by
  rw [hit, getD_WI hi, getD_WJ hi]
  simp [scanHit, sumAt, Nat.add_assoc]

/-! ## Correctness -/

/-- Brute force finds a zero triangle if and only if there is one. -/
private theorem hasZero_iff_sumAt (X : HostData) :
    hasZero X.n X.AB X.BC X.AC = true ↔ ∃ a < X.n, ∃ b < X.n, ∃ c < X.n, X.sumAt a b c = 0 := by
  simp [hasZero, scanHit, sumAt]

/-- A zero triangle has been found before instance `T` if and only if some accepted query pair of an
earlier instance has a successful scan. -/
theorem found_iff (X : HostData) (T : ℕ) :
    X.found T = true ↔ ∃ t < T, ∃ i < X.w t, X.acc t i = true ∧ X.hit t i = true := by
  induction T with
  | zero => simp [found]
  | succ T ih =>
    rw [found, foundAt, Bool.or_eq_true, ih, List.any_eq_true]
    constructor
    · rintro (⟨t, ht, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨t, by omega, h⟩
      · exact ⟨T, by omega, i, List.mem_range.1 hi, Bool.and_eq_true _ _ ▸ h⟩
    · rintro ⟨t, ht, i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt | rfl
      · exact Or.inl ⟨t, hlt, i, hi, h⟩
      · exact Or.inr ⟨i, List.mem_range.2 hi, by rw [Bool.and_eq_true]; exact h⟩

/-- Proof of Theorem 17: "A zero triangle is always found, since its c lies in some piece and makes
the oracle accept its pair."  After all instances a zero triangle has been found if and only if
there is one.
-/
theorem found_m (hv : X.Valid) : X.found X.m = hasZero X.n X.AB X.BC X.AC := by
  rw [Bool.eq_iff_iff, found_iff, hasZero_iff_sumAt]
  constructor
  · rintro ⟨t, ht, i, hi, -, hhit⟩
    obtain ⟨c, hc, hzero⟩ := (hit_iff hi).1 hhit
    have hpiece := hv.piece_le ht
    exact ⟨_, hv.rowOf_lt ht hi, _, hv.colOf_lt ht hi, _, by omega, hzero⟩
  · rintro ⟨a, ha, b, hb, c, hc, hzero⟩
    obtain ⟨t, ht, i, hi, rfl, rfl, c', hc', rfl⟩ := hv.exists_query ha hb hc
    exact ⟨t, ht, i, hi, (acc_iff hv ht hi).2 ⟨c', hc', hzero ▸ dvd_zero _⟩,
      (hit_iff hi).2 ⟨c', hc', hzero⟩⟩

/-- Proof of Theorem 17: "We stop as soon as a zero triangle is found", so all scans but one fail.
-/
theorem sum_execs_le (X : HostData) :
    ∑ t ∈ Finset.range X.m, X.execs t ≤ ∑ t ∈ Finset.range X.m, X.fails t + 1 := by
  have key : ∀ T, ∑ t ∈ Finset.range T, X.execs t
      ≤ ∑ t ∈ Finset.range T, X.fails t + (X.found T).toNat := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      have hstep : X.execs T + (X.found T).toNat ≤ X.fails T + (X.found (T + 1)).toNat :=
        execsUpto_le (X.acc T) (X.hit T) (X.found T) (X.w T)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      omega
  have hone : (X.found X.m).toNat ≤ 1 := Bool.toNat_le _
  have := key X.m
  omega

/-- The parameters of Theorem 17 give valid data. -/
theorem valid_of_params {n D g p : ℕ} {AB BC AC : List ℤ} (h : BigCase n D g)
    (hp : p ∈ primesInRange D) (lenAB : AB.length = n * n) (lenBC : BC.length = n * n)
    (lenAC : AC.length = n * n) :
    (⟨n, D, p, pieceSizeNat D g, queryCapNat n D, AB, BC, AC⟩ : HostData).Valid where
  n_pos := le_trans (by norm_num) (h.sixteen_le.trans h.le_n)
  p_pos := (mem_primesInRange.mp hp).1.one_le
  q_pos := by
    simp only
    rw [pieceSizeNat_eq D h.one_le_g]
    exact (pieceSize_mul_le h.sixteen_le h.one_le_g hp).1
  cap_pos := by
    have hD := h.sixteen_le
    have hDn := h.le_n
    simp only
    rw [queryCapNat, Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega)]
    have : n ≤ n ^ 4 := Nat.le_self_pow (by norm_num) n
    omega
  qp_le := by
    simp only
    rw [pieceSizeNat_eq D h.one_le_g]
    exact (pieceSize_mul_le h.sixteen_le h.one_le_g hp).2
  lenAB := lenAB
  lenBC := lenBC
  lenAC := lenAC

end HostData

end Light.Sec3

end
end

section

/-!
# The host of Theorem 17: failed scans and false positives

Proof of Theorem 17: "distinct scans contain distinct false positives, so there are at most F(p)
failed scans" (`HostData.sum_fails_le`).  An accepted query pair `(a, b)` of an instance whose scan
fails has a vertex `c` in the piece of the instance with `p ∣ S(a,b,c)` and `S(a,b,c) ≠ 0`
(`exists_false_positive`); such a triple is a false positive of `p`, and `F(p)` is their number.
Different pairs (instance, query pair) give different triples (`Valid.eq_of_place_eq`): `c`
determines the piece; `(a, b)` determines the place `a n + b`; the place determines the position in
the list of all pairs, which has no repetition; and the position determines the chunk.

The statement `theorem_17` is about the reduction on finite sets, and there the same sentences are
`TriangleInstance.exists_isFalsePositive_of_mem_failedScans`,
`TriangleInstance.eq_of_mem_acceptedPairs` and `TriangleInstance.card_failedScans_le`.  The two
proofs run in parallel.  They share `F(p)` and the counting step, which is stated for any family of
scans (`TriangleInstance.card_le_F_of_distinct_scans`).
-/

public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec Finset

namespace HostData

variable {X : HostData}

/-- Two query pairs at the same place, of instances with the same piece, are the same. -/
theorem Valid.eq_of_place_eq (hv : X.Valid) {t t' i i' : ℕ} (ht : t < X.m) (ht' : t' < X.m)
    (hi : i < X.w t) (hi' : i' < X.w t') (hplace : X.place t i = X.place t' i')
    (hpiece : t / X.chunkCount = t' / X.chunkCount) : t = t' ∧ i = i' := by
  have hlen := hv.length_sortedIdx
  have hend := hv.lo_add_le ht
  have hend' := hv.lo_add_le ht'
  -- The list of all pairs has no repetition, so the two pairs stand at the same position in it.
  have hpos : X.lo t + i = X.lo t' + i' := by
    rw [place, place, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      at hplace
    exact (List.Nodup.getElem_inj_iff (sortedIdx_nodup X.n X.p X.RAB)).1 hplace
  -- A position lies in one chunk only.
  have hchunk : ∀ s (hs : s % X.chunkCount < (chunkTab X.n X.p X.cap X.RAB).length),
      (chunkTab X.n X.p X.cap X.RAB)[s % X.chunkCount] = X.chunk s := fun s hs =>
    (List.getD_eq_getElem _ _ hs).symm
  have hmod : t % X.chunkCount = t' % X.chunkCount :=
    chunkTab_unique hv.cap_pos (j := X.lo t + i) (mod_chunkCount_lt ht) (mod_chunkCount_lt ht')
      (hchunk t _ ▸ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩)
      (hchunk t' _ ▸ hpos ▸ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi' _⟩)
  obtain rfl : t = t' := by
    rw [← Nat.div_add_mod t X.chunkCount, ← Nat.div_add_mod t' X.chunkCount, hpiece, hmod]
  exact ⟨rfl, by omega⟩

/-- Proof of Theorem 17: "A failed scan [...] contains a c ∈ C_k with S(a,b,c) ≡ 0 (mod p) but
S(a,b,c) ≠ 0". -/
theorem exists_false_positive (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t)
    (hacc : X.acc t i = true) (hhit : X.hit t i = false) :
    ∃ c < X.len t, (X.p : ℤ) ∣ X.sumAt (X.rowOf t i) (X.colOf t i) (X.c0 t + c) ∧
      X.sumAt (X.rowOf t i) (X.colOf t i) (X.c0 t + c) ≠ 0 := by
  obtain ⟨c, hc, hdvd⟩ := (acc_iff hv ht hi).1 hacc
  refine ⟨c, hc, hdvd, fun hzero => ?_⟩
  rw [(hit_iff hi).2 ⟨c, hc, hzero⟩] at hhit
  exact absurd hhit (by decide)

/-- A vertex of the piece of an instance determines the number of the piece. -/
theorem c0_add_div {t c : ℕ} (hc : c < X.len t) : (X.c0 t + c) / X.q = t / X.chunkCount := by
  rw [c0, Nat.mul_add_div_of_lt (hc.trans_le (X.len_le t))]

/-- The length of a filtered range, as the size of a set. -/
private theorem length_filter_range (k : ℕ) (f : ℕ → Bool) :
    ((List.range k).filter f).length = #{i ∈ range k | f i = true} := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range]

/-- Proof of Theorem 17: "distinct scans contain distinct false positives, so there are at most F(p)
failed scans". -/
theorem sum_fails_le (hv : X.Valid) :
    ∑ t ∈ range X.m, X.fails t ≤ (triOf X.n X.AB X.BC X.AC).F X.p := by
  -- The failed scans, as a set of pairs (instance, query pair).
  set failed : Finset (Σ _ : ℕ, ℕ) :=
    (range X.m).sigma fun t => {i ∈ range (X.w t) | (X.acc t i && !X.hit t i) = true} with hfailed
  have hcard : ∑ t ∈ range X.m, X.fails t = failed.card := by
    rw [hfailed, Finset.card_sigma]
    exact Finset.sum_congr rfl fun t _ => length_filter_range _ _
  have hmem : ∀ z ∈ failed,
      z.1 < X.m ∧ z.2 < X.w z.1 ∧ X.acc z.1 z.2 = true ∧ X.hit z.1 z.2 = false := by
    intro z hz
    simpa [hfailed, and_assoc] using hz
  rw [hcard]
  -- The scan `z` contains the triples of its query pair and a vertex of its piece.
  refine TriangleInstance.card_le_F_of_distinct_scans _ failed
    (fun z τ => τ.1.val = X.rowOf z.1 z.2 ∧ τ.2.1.val = X.colOf z.1 z.2 ∧
      ∃ c < X.len z.1, τ.2.2.val = X.c0 z.1 + c) (fun z hz => ?_) ?_
  · obtain ⟨ht, hi, hacc, hhit⟩ := hmem z hz
    obtain ⟨c, hc, hdvd, hne⟩ := exists_false_positive hv ht hi hacc hhit
    have hpiece := hv.piece_le ht
    exact ⟨(⟨_, hv.rowOf_lt ht hi⟩, ⟨_, hv.colOf_lt ht hi⟩, ⟨X.c0 z.1 + c, by omega⟩),
      ⟨rfl, rfl, c, hc, rfl⟩, hne, hdvd⟩
  · rintro τ z hz z' hz' ⟨hrow, hcol, c, hc, hvertex⟩ ⟨hrow', hcol', c', hc', hvertex'⟩
    obtain ⟨ht, hi, -, -⟩ := hmem z hz
    obtain ⟨ht', hi', -, -⟩ := hmem z' hz'
    have hplace : X.place z.1 z.2 = X.place z'.1 z'.2 := by
      rw [← rowOf_mul_add_colOf, ← rowOf_mul_add_colOf, ← hrow, ← hcol, hrow', hcol']
    have hpiece : z.1 / X.chunkCount = z'.1 / X.chunkCount := by
      rw [← c0_add_div hc, ← c0_add_div hc', ← hvertex, hvertex']
    obtain ⟨ht_eq, hi_eq⟩ := hv.eq_of_place_eq ht ht' hi hi' hplace hpiece
    exact Sigma.ext ht_eq (heq_of_eq hi_eq)

end HostData

end Light.Sec3

end
end

section

/-!
# All-edges host: the marks, as pure data

The all-edges host runs the instances of Theorem 17 and keeps a mark for every pair `(a, b)`.
`HostData.marks t` are the marks before instance `t`; `HostData.aeExecs t` is the number of scans
of instance `t`.  A scan is a failed scan or sets a new mark, so all instances together make at most
`F(p) + n²` scans (`HostData.sum_aeExecs_le`).  After all instances the mark of `(a, b)` is set if
and only if some `c` has `S(a,b,c) = 0` (`HostData.marks_m_iff`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

namespace HostData

variable (X : HostData)

/-- The place of the query pair number `i` of instance `t`, as scanPairsAE computes it. -/
abbrev aePl (t : ℕ) : ℕ → ℕ := plOf X.n (X.WI t) (X.WJ t)

/-- The marks before instance `t`. -/
def marks : ℕ → ℕ → Bool
  | 0 => fun _ => false
  | t + 1 => marksUpto (X.acc t) (X.hit t) (X.aePl t) (marks t) (X.w t)

/-- The number of scans of instance `t`. -/
def aeExecs (t : ℕ) : ℕ := aeExecsUpto (X.acc t) (X.hit t) (X.aePl t) (X.marks t) (X.w t)

variable {X}

theorem aePl_eq {t i : ℕ} (hi : i < X.w t) : X.aePl t i = X.place t i := by
  rw [aePl, plOf, getD_WI hi, getD_WJ hi, rowOf_mul_add_colOf]

/-- Scans are failures or new marks. -/
theorem sum_aeExecs_le (hv : X.Valid) :
    ∑ t ∈ Finset.range X.m, X.aeExecs t
      ≤ (triOf X.n X.AB X.BC X.AC).F X.p + X.n * X.n := by
  have key : ∀ T, T ≤ X.m → ∑ t ∈ Finset.range T, X.aeExecs t
      ≤ ∑ t ∈ Finset.range T, X.fails t + markCount (X.n * X.n) (X.marks T) := by
    intro T
    induction T with
    | zero => intro _; simp [markCount, marks]
    | succ T ih =>
      intro hT
      have hstep := aeExecsUpto_le (X.acc T) (X.hit T) (X.aePl T) (X.marks T) (X.n * X.n) (X.w T)
        fun i hi => (aePl_eq hi).trans_lt (hv.place_lt (by omega) hi)
      have := ih (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hstep' : X.aeExecs T + markCount (X.n * X.n) (X.marks T)
          ≤ X.fails T + markCount (X.n * X.n) (X.marks (T + 1)) := hstep
      omega
  have h1 := key X.m le_rfl
  have h2 := sum_fails_le hv
  have h3 := markCount_le (X.n * X.n) (X.marks X.m)
  omega

/-- The marks: a mark is set if and only if an accepted query pair at its place has a successful
scan. -/
theorem marks_iff (T q : ℕ) :
    X.marks T q = true ↔ ∃ t < T, ∃ i < X.w t,
      X.acc t i = true ∧ X.hit t i = true ∧ X.aePl t i = q := by
  induction T with
  | zero => simp [marks]
  | succ T ih =>
    rw [marks, marksUpto, Bool.or_eq_true, ih, List.any_eq_true]
    constructor
    · rintro (⟨t, ht, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨t, by omega, h⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨T, by omega, i, List.mem_range.1 hi, h.1.1, h.1.2, h.2⟩
    · rintro ⟨t, ht, i, hi, ha, hh, hq⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt | rfl
      · exact Or.inl ⟨t, hlt, i, hi, ha, hh, hq⟩
      · exact Or.inr ⟨i, List.mem_range.2 hi, by simp [ha, hh, hq]⟩

/-- **After all instances the mark of `(a, b)` is set if and only if some `c` has `S(a,b,c) = 0`.**
-/
theorem marks_m_iff (hv : X.Valid) {q : ℕ} (hq : q < X.n * X.n) :
    X.marks X.m q = true ↔ ∃ c < X.n, X.sumAt (q / X.n) (q % X.n) c = 0 := by
  have hn := hv.n_pos
  rw [marks_iff]
  constructor
  · rintro ⟨t, ht, i, hi, -, hhit, hpl⟩
    obtain ⟨c, hc, hzero⟩ := (hit_iff hi).1 hhit
    have hpiece := hv.piece_le ht
    have hcol := hv.colOf_lt ht hi
    rw [aePl_eq hi, ← rowOf_mul_add_colOf] at hpl
    have hdiv : q / X.n = X.rowOf t i := by
      rw [← hpl, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hcol,
        Nat.zero_add]
    have hmod : q % X.n = X.colOf t i := by
      rw [← hpl, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcol]
    exact ⟨X.c0 t + c, by omega, by rw [hdiv, hmod]; exact hzero⟩
  · rintro ⟨c, hc, hzero⟩
    obtain ⟨t, ht, i, hi, ha, hb, c', hc', rfl⟩ :=
      hv.exists_query (Nat.div_lt_of_lt_mul hq) (Nat.mod_lt _ (by omega)) hc
    refine ⟨t, ht, i, hi, (acc_iff hv ht hi).2 ⟨c', hc', ?_⟩, (hit_iff hi).2 ⟨c', hc', ?_⟩, ?_⟩
    · rw [ha, hb, hzero]; exact dvd_zero _
    · rw [ha, hb]; exact hzero
    · rw [aePl_eq hi, ← rowOf_mul_add_colOf, ha, hb, Nat.div_add_mod']

/-- The marks after all instances are the flags of all-edges Exact Triangle. -/
theorem bit_marks_m (hv : X.Valid) {q : ℕ} (hq : q < X.n * X.n) :
    bit (X.marks X.m q) = bit (aeHit X.n X.AB X.BC X.AC q) := by
  congr 1
  rw [Bool.eq_iff_iff, marks_m_iff hv hq, aeHit_iff hq]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [sumAt, Nat.div_add_mod']

end HostData

end Light.Sec3

end
end

section

/-!
# The number of instances of the host of Theorem 17

Proof of Theorem 17: "There are at most 2√D h ≤ 2√D(ng/s + 1) ≤ 4ng instances", where `s = ⌊√D⌋` and
`h` is the number of pieces.  The host's table of chunks has as many entries as the paper's count of
the chunks (`length_chunkTab_eq_totalChunks`), and its number of pieces is the paper's
(`numPiecesNat_eq`), so the bound of `TriangleInstance.card_instanceIndices_le` applies.
-/

public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-- Proof of Theorem 17: "There are at most 2√D h ≤ 2√D(ng/s + 1) ≤ 4ng instances".  Here `m` is the
number of instances of the host. -/
theorem HostData.m_le {n D g p : ℕ} {AB BC AC : List ℤ} (h : BigCase n D g)
    (hp : p ∈ primesInRange D) :
    (⟨n, D, p, pieceSizeNat D g, queryCapNat n D, AB, BC, AC⟩ : HostData).m ≤ 4 * n * g := by
  obtain ⟨hD, hDn, hg, -⟩ := h
  have hD1 : 1 ≤ D := by omega
  have hcap : 1 ≤ queryCapNat n D := by rw [queryCapNat_eq n hD1]; exact one_le_queryCap hD1 hDn
  -- The host's numbers of pieces and of chunks are the paper's.
  have hpieces :
      (⟨n, D, p, pieceSizeNat D g, queryCapNat n D, AB, BC, AC⟩ : HostData).h = numPieces n D g :=
    numPiecesNat_eq n D hg (pieceSize_pos hD hg)
  have hchunks : (⟨n, D, p, pieceSizeNat D g, queryCapNat n D, AB, BC, AC⟩ : HostData).chunkCount
      = (triOf n AB BC AC).totalChunks D p :=
    length_chunkTab_eq_totalChunks n AB BC AC (mem_primesInRange.mp hp).1.ne_zero hD1 hcap
  have hcard : (((triOf n AB BC AC).instanceIndices D g p).card : ℝ) ≤ ((4 * n * g : ℕ) : ℝ) := by
    push_cast
    exact (triOf n AB BC AC).card_instanceIndices_le hD hDn hg hp
  rw [HostData.m, hpieces, hchunks, Nat.mul_comm, ← TriangleInstance.card_instanceIndices]
  exact_mod_cast hcard

end Light.Sec3

end
end

section

/-!
# The count of the proof of Theorem 17, read off the product PQ

"then F(p) + Z₀ is the sum over the pairs (a,b) ∈ A × B of the coefficient of x^{-w(a,b) mod p} in
(PQ)[a,b]."  Here F(p) is the number of false positives of p, that is, of triples with S(a,b,c) =
w(a,b) + w(b,c) + w(a,c) ≠ 0 and p ∣ S(a,b,c), and Z₀ is the number of zero triangles.

This file proves that the routine countZero returns this sum, `countBy`.  It does not prove that the
sum is F(p) + Z₀: that is `countOf_eq`, a theorem about lists with no program in it.

countZero(rm, rab, mort, n, p): the cells from rm hold the product PQ, a matrix of 4^K vectors of p
coefficients each, in Z-order, where 2^K ≥ n; the cells from rab hold the residues of the weights
w(a,b) mod p, that of (a, b) at place a n + b; the cells from mort hold the table of `spread`, from
which the place of a pair in Z-order is formed.  The routine goes through the pairs (a, b) in the
order of their places a n + b, reads the residue ϱ of w(a,b), forms (p - ϱ) mod p by one test, and
adds the coefficient number (p - ϱ) mod p of the vector of (a, b) (`countTerm`,
`countZeroAdd_spec`); then it steps to the next pair.  The loop is `countZero_spec`.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

namespace CountZero

/-- The local variables of countZero.  The arguments: Mat = rm, Residues = rab, Places = mort,
Num = n, Prime = p.  Then Square = n²; Idx = t = a n + b, the number of the pair; Row = a; Col = b;
Total, the sum; Expo, the exponent (p - ϱ) mod p. -/
abbrev Mat : ℕ := 0
@[inherit_doc Mat] abbrev Residues : ℕ := 1
@[inherit_doc Mat] abbrev Places : ℕ := 2
@[inherit_doc Mat] abbrev Num : ℕ := 3
@[inherit_doc Mat] abbrev Prime : ℕ := 4
@[inherit_doc Mat] abbrev Square : ℕ := 5
@[inherit_doc Mat] abbrev Idx : ℕ := 6
@[inherit_doc Mat] abbrev Row : ℕ := 7
@[inherit_doc Mat] abbrev Col : ℕ := 8
@[inherit_doc Mat] abbrev Total : ℕ := 9
@[inherit_doc Mat] abbrev Expo : ℕ := 10

end CountZero

open CountZero in
/-- The term of the pair (a, b) is added to the sum. -/
def countZeroAdd : Stmt :=
  .set Expo (M (v Residues +' v Idx)) ;;
  .ite (v Expo =' k 0) .skip (.set Expo (v Prime -' v Expo)) ;;
  .set Total (v Total
    +' M (v Mat +' (k 2 *' M (v Places +' v Row) +' M (v Places +' v Col)) *' v Prime +' v Expo))

open CountZero in
/-- countZero(rm, rab, mort, n, p).  The sum is returned in local 0. -/
def countZeroBody : Stmt :=
  .set Square (v Num *' v Num) ;;
  .set Row (k 0) ;;
  .set Col (k 0) ;;
  .set Total (k 0) ;;
  .for Idx (v Square) (countZeroAdd ;; nextPair Row Col Num) ;;
  .set 0 (v Total)

/-- An upper bound on the number of steps of countZero. -/
def countZeroTime (n : ℕ) : ℕ := 60 * (n * n) + 30

/-- The term of the pair number i: the coefficient of x^{-w(a,b) mod p} in (PQ)[a,b]. -/
def countTerm (n p : ℕ) (RM : List ℤ) (RAB : List ℕ) (i : ℕ) : ℤ :=
  RM.getD (zIdx (i / n) (i % n) * p + (p - RAB.getD i 0) % p) 0

/-- What countZero needs: where the arrays lie, and what they hold.  RM is the list of the 4^K p
coefficients at rm, of absolute value at most V, and RAB is the list of the n² residues at rab. -/
structure CountZeroPre (lim : Limits) (μ : ℕ → ℤ) (rm rab mort n K p : ℕ) (RM : List ℤ)
    (RAB : List ℕ) (V : ℤ) : Prop where
  space_le : (lim.space : ℤ) ≤ lim.word
  mat : ArrayAt μ rm RM (4 ^ K * p) V lim.space
  res : IndexAt μ rab RAB (n * n) p lim.space
  table : ListAt μ mort (spreadList (2 ^ K)) (2 ^ K) lim.space
  n_le : n ≤ 2 ^ K
  rm_lt : rm + 4 ^ K * p < lim.space
  sum_le : ((n * n : ℕ) : ℤ) * V ≤ lim.word

namespace CountZeroPre

variable {μ : ℕ → ℤ} {rm rab mort n K p : ℕ} {RM : List ℤ} {RAB : List ℕ} {V : ℤ} {t : ℕ}

/-- The place of the term of the pair number t lies in the list RM of the 4^K p coefficients. -/
theorem index_lt (pre : CountZeroPre lim μ rm rab mort n K p RM RAB V) (ht : t < n * n) :
    zIdx (t / n) (t % n) * p + (p - RAB.getD t 0) % p < 4 ^ K * p := by
  have hn := pre.n_le
  have hp := pre.res.getD_lt ht
  have hrow : t / n < n := Nat.div_lt_of_lt_mul' ht
  have hcol : t % n < n := Nat.mod_lt_of_lt_mul ht
  exact Nat.mul_add_lt_mul (zIdx_lt (by omega) (by omega)) (Nat.mod_lt _ (by omega))

/-- The term of the pair number t. -/
theorem readTerm (pre : CountZeroPre lim μ rm rab mort n K p RM RAB V) (ht : t < n * n) :
    μ (rm + (zIdx (t / n) (t % n) * p + (p - RAB.getD t 0) % p)) = countTerm n p RM RAB t :=
  pre.mat.read (pre.index_lt ht)

theorem abs_countTerm_le (pre : CountZeroPre lim μ rm rab mort n K p RM RAB V) (ht : t < n * n) :
    |countTerm n p RM RAB t| ≤ V := by
  rw [← pre.readTerm ht]
  exact pre.mat.abs_read_le (pre.index_lt ht)

end CountZeroPre

variable {μ : ℕ → ℤ} {rm rab mort n K p : ℕ} {RM : List ℤ} {RAB : List ℕ} {V : ℤ}

open CountZero in
/-- **The term of the pair number t is added.** -/
theorem countZeroAdd_spec (pre : CountZeroPre lim μ rm rab mort n K p RM RAB V) {t : ℕ}
    (ht : t < n * n) (S ex : ℤ) (hfits : |S + countTerm n p RM RAB t| ≤ lim.word) :
    Ends lim P d countZeroAdd
      ⟨frame [rm, rab, mort, n, p, (n * n : ℕ), t, (t / n : ℕ), (t % n : ℕ), S, ex], μ⟩ 34
      fun σ' => ∃ ex' : ℤ, σ' = ⟨frame [rm, rab, mort, n, p, (n * n : ℕ), t, (t / n : ℕ),
        (t % n : ℕ), S + countTerm n p RM RAB t, ex'], μ⟩ := by
  light_facts pre pre.mat pre.res pre.table
  have hrow : t / n < n := Nat.div_lt_of_lt_mul' ht
  have hcol : t % n < n := Nat.mod_lt_of_lt_mul ht
  have hreadA : μ (mort + t / n) = (spread (t / n) : ℕ) :=
    seg_spreadList_get pre.table.seg (by omega)
  have hreadB : μ (mort + t % n) = (spread (t % n) : ℕ) :=
    seg_spreadList_get pre.table.seg (by omega)
  have hreadR := pre.res.read ht
  have hrho := pre.res.getD_lt ht
  have hidx := pre.index_lt ht
  have hterm := pre.readTerm ht
  have hp : p ≤ 4 ^ K * p := Nat.le_mul_of_pos_left p (by positivity)
  replace hfits := abs_le.1 hfits
  generalize countTerm n p RM RAB t = term at *
  generalize RAB.getD t 0 = rho at *
  unfold zIdx at hidx hterm
  generalize t / n = a at *
  generalize t % n = b at *
  generalize spread a = sa at *
  generalize spread b = sb at *
  -- ex := rab[t]
  light_set (rho : ℕ) using hreadR
  -- if ex ≠ 0 then ex := p - ex
  have label : Ends lim P d (.ite (v Expo =' k 0) .skip (.set Expo (v Prime -' v Expo)))
      ⟨frame [rm, rab, mort, n, p, (n * n : ℕ), t, a, b, S, (rho : ℕ)], μ⟩ 8 fun σ' =>
        σ' = ⟨frame [rm, rab, mort, n, p, (n * n : ℕ), t, a, b, S, ((p - rho) % p : ℕ)], μ⟩ := by
    refine Ends.iteLast (fun h0 => Ends.skip ?_) fun h0 => Ends.setTo (p - rho : ℕ) ?_
    · obtain rfl : rho = 0 := by simpa using h0
      rw [Nat.sub_zero, Nat.mod_self]
    · have h0 : rho ≠ 0 := by simpa using h0
      rw [Nat.mod_eq_of_lt (by omega)]
      rfl
  refine Ends.next 8 (label.mono le_rfl ?_)
  rintro _ rfl
  generalize (p - rho) % p = s at hidx hterm
  -- sum := sum + rm[(2 mort[a] + mort[b]) p + ex]
  have hidxZ : (2 * (sa : ℤ) + sb) * p + s < (4 ^ K * p : ℕ) := by exact_mod_cast hidx
  have hle : 2 * (sa : ℤ) + sb ≤ (2 * (sa : ℤ) + sb) * p :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast (by omega : 1 ≤ p))
  have haddr : ((rm : ℤ) + (2 * (sa : ℤ) + sb) * p + s).toNat = rm + ((2 * sa + sb) * p + s) := by
    rw [show (rm : ℤ) + (2 * (sa : ℤ) + sb) * p + s = ((rm + ((2 * sa + sb) * p + s) : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  light_set (S + term) using hreadA, hreadB, haddr, hterm
  exact ⟨_, rfl⟩

open CountZero in
/-- **countZero** returns the count and leaves the memory as it was. -/
theorem countZero_spec (pre : CountZeroPre lim μ rm rab mort n K p RM RAB V) :
    Ends lim P d countZeroBody ⟨frame [rm, rab, mort, n, p], μ⟩ (countZeroTime n) fun σ' =>
      σ'.loc 0 = countBy n p RM RAB ∧ σ'.mem = μ := by
  light_facts pre pre.mat pre.res pre.table
  unfold countZeroTime
  -- nn := n n; a := 0; b := 0; sum := 0
  light_set (n * n : ℕ)
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- for t < nn
  refine Ends.next _ (Ends.for (fun t σ => ∃ ex : ℤ,
      σ = ⟨frame [rm, rab, mort, n, p, (n * n : ℕ), t, (t / n : ℕ), (t % n : ℕ),
        ∑ i ∈ Finset.range t, countTerm n p RM RAB i, ex], μ⟩ ∧
      |∑ i ∈ Finset.range t, countTerm n p RM RAB i| ≤ t * V) (n * n) 48
    ?start ?round ?done ?bound (hT := le_rfl))
  case start =>
    refine ⟨0, ?_, by simp⟩
    rw [update_frame_setLocal, ← frame_append_zeros _ 1, Nat.zero_div, Nat.zero_mod]
    rfl
  case bound =>
    rintro t _ - - ⟨ex, rfl, -⟩
    simp
  case round =>
    rintro t _ ht - ⟨ex, rfl, hsum⟩
    have hV := pre.abs_countTerm_le ht
    -- The new sum fits in a word.
    have hnew : |∑ i ∈ Finset.range (t + 1), countTerm n p RM RAB i| ≤ ((t + 1 : ℕ) : ℤ) * V := by
      rw [Finset.sum_range_succ]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith
    have hfits := hnew.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast ht)
      ((abs_nonneg _).trans hV)).trans pre.sum_le)
    rw [Finset.sum_range_succ] at hfits
    refine Ends.next 34 ((countZeroAdd_spec pre ht _ ex hfits).mono le_rfl ?_)
    rintro _ ⟨ex', rfl⟩
    have hn : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at ht
    refine Ends.nextPair ?_ hn (by omega) (by omega) rfl rfl rfl
    exact ⟨by simp, ex', by rw [update_frame_setLocal, Finset.sum_range_succ]; rfl, hnew⟩
  case done =>
    rintro _ - ⟨ex, rfl, -⟩
    -- return sum
    light_set (∑ i ∈ Finset.range (n * n), countTerm n p RM RAB i)
    exact ⟨(List.sum_map_range _ _).symm, rfl⟩

/-- **countZero** as a procedure. -/
theorem countZero_meets {μ : ℕ → ℤ} {q rm rab mort n K p : ℕ} {RM : List ℤ} {RAB : List ℕ} {V : ℤ}
    (hP : P[q]? = some countZeroBody) (pre : CountZeroPre lim μ rm rab mort n K p RM RAB V) :
    Meets lim P q d [rm, rab, mort, n, p] μ (countZeroTime n) fun r μ' =>
      r = countBy n p RM RAB ∧ μ' = μ :=
  Meets.of_body hP (countZero_spec pre)

end Light.Sec3

end
end

section

/-!
# Matrices over ℤ[x]/(x^p - 1) in Z-order: the table of places, and P and Q of Theorem 17's proof

spreadTable(dst, N2) writes the table of `spread`: the number with the binary digits of i, read in
base 4.  There is no division: a pointer j = ⌊i/2⌋ and the parity of i are carried along, and
dst[i] = 4 dst[j] + parity (`spreadStep_spec`, `spreadTable_spec`).

buildZ(dst, r, mort, n, N2, p, mx, my), with N2 = 2^K, writes an N2 × N2 matrix of vectors of length
p in Z-order, 4^K p cells in all, whose entry for the pair (x, y), x, y < n, is the unit vector with
its 1 at place r[x n + y], and whose other entries are zero vectors.  Here mort is the address of
the table that spreadTable has written, so that mort[x] = spread x.  The place of the pair (x, y) is
mx · spread x + my · spread y.  With (mx, my) = (2, 1) the pair is (row, column), which gives
"P[a,c] := x^{w(a,c) mod p}"; with (1, 2) it is (column, row), which gives
"Q[c,b] := x^{w(b,c) mod p}" from the residues of w(b,c) stored at b n + c.  (Inside the two quoted
formulas x is the paper's indeterminate, and P and Q are the paper's matrices; in the code `P` is
the program.)  The routine clears the matrix (`buildZClear_spec`) and marks one cell for each pair
(`buildZMark_spec`); `markList_eq_zList` identifies the marked list with the matrix.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The table of places -/

namespace SpreadTable

/-- The local variables of spreadTable.  The arguments: Dst = dst, Rows = N2.  Then Idx = i;
Half = j = ⌊i/2⌋; Parity, the parity of i. -/
abbrev Dst : ℕ := 0
@[inherit_doc Dst] abbrev Rows : ℕ := 1
@[inherit_doc Dst] abbrev Idx : ℕ := 2
@[inherit_doc Dst] abbrev Half : ℕ := 3
@[inherit_doc Dst] abbrev Parity : ℕ := 4

end SpreadTable

open SpreadTable in
/-- dst[i] := 4 dst[j] + parity; then i, j and the parity go on to i + 1. -/
def spreadStep : Stmt :=
  .store (v Dst +' v Idx) (k 4 *' M (v Dst +' v Half) +' v Parity) ;;
  .ite (v Parity =' k 0) (.set Parity (k 1)) (.set Parity (k 0) ;; .set Half (v Half +' k 1)) ;;
  .set Idx (v Idx +' k 1)

open SpreadTable in
/-- spreadTable(dst, N2). -/
def spreadTableBody : Stmt :=
  .ite (k 0 <' v Rows) (
    .store (v Dst) (k 0) ;;
    .set Idx (k 1) ;;
    .set Half (k 0) ;;
    .set Parity (k 1) ;;
    .while (v Idx <' v Rows) spreadStep)
    .skip

section spreadTable

variable {μ μ' : ℕ → ℤ} {dst N₂ : ℕ}

open SpreadTable in
/-- **One entry of the table.** -/
theorem spreadStep_spec (hw : (lim.space : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word)
    (hsq : ((N₂ * N₂ : ℕ) : ℤ) ≤ lim.word) (hdst : dst + N₂ ≤ lim.space) {i : ℕ} (hi0 : 0 < i)
    (hi : i < N₂) (hseg : Seg μ' dst (spreadList i)) :
    Ends lim P d spreadStep ⟨frame [dst, N₂, i, (i / 2 : ℕ), (i % 2 : ℕ)], μ'⟩ 26 fun σ' =>
      σ' = ⟨frame [dst, N₂, (i + 1 : ℕ), ((i + 1) / 2 : ℕ), ((i + 1) % 2 : ℕ)],
        Function.update μ' (dst + i) (spread i : ℕ)⟩ := by
  have hcell : μ' (dst + i / 2) = (spread (i / 2) : ℕ) := seg_spreadList_get hseg (by omega)
  have hspread := spread_eq i
  have hle : spread i ≤ N₂ * N₂ := (spread_le_sq i).trans (Nat.mul_le_mul hi.le hi.le)
  have heven : i % 2 = 0 → (i + 1) / 2 = i / 2 ∧ (i + 1) % 2 = 1 := by omega
  have hodd : i % 2 ≠ 0 → (i + 1) / 2 = i / 2 + 1 ∧ (i + 1) % 2 = 0 := by omega
  have hj : i / 2 < i := by omega
  have hb : i % 2 < 2 := by omega
  generalize i / 2 = j at *
  generalize i % 2 = b at *
  -- dst[i] := 4 dst[j] + parity
  light_store (dst + i) (spread i : ℕ) using hcell
  -- if parity = 0 then parity := 1 else parity := 0; j := j + 1
  -- i := i + 1
  refine Ends.iteThen (fun h0 => ?_) (fun h0 => ?_)
  · have h0 : b = 0 := by simpa using h0
    rw [(heven h0).1, (heven h0).2]
    exact Ends.setToThen (1 : ℕ) (Ends.setTo (i + 1 : ℕ) rfl)
  · have h0 : b ≠ 0 := by simpa using h0
    rw [(hodd h0).1, (hodd h0).2]
    exact Ends.seqAssoc
      (Ends.setToThen (0 : ℕ) (Ends.setToThen (j + 1 : ℕ) (Ends.setTo (i + 1 : ℕ) rfl)))

open SpreadTable in
/-- **spreadTable**: at most 30 N2 + 17 steps. -/
theorem spreadTable_spec (hw : (lim.space : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word)
    (hsq : ((N₂ * N₂ : ℕ) : ℤ) ≤ lim.word) (hdst : dst + N₂ ≤ lim.space) :
    Ends lim P d spreadTableBody ⟨frame [dst, N₂], μ⟩ (30 * N₂ + 17) fun σ' =>
      Seg σ'.mem dst (spreadList N₂) ∧ SameOutside μ σ'.mem dst N₂ := by
  -- if 0 < N2
  refine Ends.iteLast (fun hpos => ?_) (fun hzero => ?_)
  swap
  · obtain rfl : N₂ = 0 := by simpa using hzero
    exact Ends.skip ⟨by simp [spreadList], .refl⟩
  have hN : 0 < N₂ := by simpa using hpos
  -- dst[0] := 0; i := 1; j := 0; parity := 1
  light_store dst 0
  light_set (1 : ℕ)
  light_set (0 : ℕ)
  light_set (1 : ℕ)
  -- while i < N2; before round r the counter is r + 1
  refine Ends.whileConst (fun r σ => ∃ μ' : ℕ → ℤ,
      σ = ⟨frame [dst, N₂, (r + 1 : ℕ), ((r + 1) / 2 : ℕ), ((r + 1) % 2 : ℕ)], μ'⟩ ∧
      Seg μ' dst (spreadList (r + 1)) ∧ SameOutside μ μ' dst N₂) (N₂ - 1) 26
    ?start ?round ?done (by light_time)
  case start =>
    refine ⟨_, rfl, fun i hi => ?_, SameOutside.refl.update ⟨le_rfl, by omega⟩ _⟩
    obtain rfl : i = 0 := by simpa [spreadList] using hi
    simp [spreadList, spread_zero]
  case done =>
    rintro _ ⟨μ', rfl, hseg, hrest⟩
    rw [show N₂ - 1 + 1 = N₂ by omega] at hseg ⊢
    exact ⟨by light_side, by light_side, hseg, hrest⟩
  case round =>
    rintro r _ hr ⟨μ', rfl, hseg, hrest⟩
    refine ⟨by light_side, by light_side,
      (spreadStep_spec hw h4 hsq hdst (Nat.succ_pos r) (by omega) hseg).mono le_rfl ?_⟩
    rintro _ rfl
    refine ⟨_, rfl, ?_, hrest.update ⟨by omega, by omega⟩ _⟩
    have hsnoc := hseg.snoc (spread (r + 1) : ℕ)
    rw [length_spreadList] at hsnoc
    rwa [spreadList_succ]

end spreadTable

/-- **spreadTable** as a procedure. -/
theorem spreadTable_meets {μ : ℕ → ℤ} {q dst N2 : ℕ} (hP : P[q]? = some spreadTableBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word)
    (hsq : ((N2 * N2 : ℕ) : ℤ) ≤ lim.word) (hdst : dst + N2 ≤ lim.space) :
    Meets lim P q d [dst, N2] μ (30 * N2 + 17) fun _ μ' =>
      Seg μ' dst (spreadList N2) ∧ SameOutside μ μ' dst N2 :=
  Meets.of_body hP (spreadTable_spec hw h4 hsq hdst)

/-! ## The matrices -/

namespace BuildZ

/-- The local variables of buildZ.  The arguments: Dst = dst, Residues = r, Places = mort, Num = n,
Rows = N2, Prime = p, MulX = mx, MulY = my.  Then Ptr, the first cell that is still to be cleared;
Stop, the end of the matrix; Square = n²; Idx = t = x n + y, the number of the pair; Row = x;
Col = y. -/
abbrev Dst : ℕ := 0
@[inherit_doc Dst] abbrev Residues : ℕ := 1
@[inherit_doc Dst] abbrev Places : ℕ := 2
@[inherit_doc Dst] abbrev Num : ℕ := 3
@[inherit_doc Dst] abbrev Rows : ℕ := 4
@[inherit_doc Dst] abbrev Prime : ℕ := 5
@[inherit_doc Dst] abbrev MulX : ℕ := 6
@[inherit_doc Dst] abbrev MulY : ℕ := 7
@[inherit_doc Dst] abbrev Ptr : ℕ := 8
@[inherit_doc Dst] abbrev Stop : ℕ := 9
@[inherit_doc Dst] abbrev Square : ℕ := 10
@[inherit_doc Dst] abbrev Idx : ℕ := 11
@[inherit_doc Dst] abbrev Row : ℕ := 12
@[inherit_doc Dst] abbrev Col : ℕ := 13

end BuildZ

open BuildZ in
/-- The N2 N2 p cells of the matrix are cleared. -/
def buildZClear : Stmt :=
  .set Ptr (v Dst) ;;
  .set Stop (v Dst +' v Rows *' v Rows *' v Prime) ;;
  .while (v Ptr <' v Stop) (.store (v Ptr) (k 0) ;; .set Ptr (v Ptr +' k 1))

open BuildZ in
/-- The pair (x, y) marks its cell: dst[(mx mort[x] + my mort[y]) p + r[t]] := 1. -/
def buildZMark : Stmt :=
  .store
    (v Dst +' (v MulX *' M (v Places +' v Row) +' v MulY *' M (v Places +' v Col)) *' v Prime
      +' M (v Residues +' v Idx))
    (k 1)

open BuildZ in
/-- buildZ(dst, r, mort, n, N2, p, mx, my). -/
def buildZBody : Stmt :=
  buildZClear ;;
  .set Square (v Num *' v Num) ;;
  .set Row (k 0) ;;
  .set Col (k 0) ;;
  .for Idx (v Square) (buildZMark ;; nextPair Row Col Num)

/-- An upper bound on the number of steps of buildZ. -/
def buildZTime (n N2 p : ℕ) : ℕ := 11 * (N2 * N2 * p) + 50 * (n * n) + 40

/-- What buildZ needs: where the arrays lie, and what they hold.  The matrix has N2 = 2^K rows and
columns, so 4^K entries of p cells each, and R is the list of the n² residues that stand at r. -/
structure BuildZPre (lim : Limits) (μ : ℕ → ℤ) (dst r mort n K p : ℕ) (R : List ℕ) : Prop where
  space_le : (lim.space : ℤ) ≤ lim.word
  res : IndexAt μ r R (n * n) p lim.space
  table : ListAt μ mort (spreadList (2 ^ K)) (2 ^ K) lim.space
  n_le : n ≤ 2 ^ K
  p_pos : 0 < p
  dst_le : dst + 4 ^ K * p < lim.space
  apartR : Apart dst (4 ^ K * p) r (n * n)
  apartM : Apart dst (4 ^ K * p) mort (2 ^ K)

/-! ### The pure side: a list of zeros in which places are marked one after the other -/

/-- The list of `len` zeros in which the places `idx 0, …, idx (t - 1)` have been set to 1. -/
def markList (len : ℕ) (idx : ℕ → ℕ) : ℕ → List ℤ
  | 0 => List.replicate len 0
  | t + 1 => (markList len idx t).set (idx t) 1

theorem length_markList (len : ℕ) (idx : ℕ → ℕ) (t : ℕ) : (markList len idx t).length = len := by
  induction t with
  | zero => simp [markList]
  | succ t ih => simp [markList, ih]

open Classical in
/-- An entry of the list is 1 if its place has been marked, and 0 if not. -/
theorem getD_markList {len : ℕ} (idx : ℕ → ℕ) (t : ℕ) {i : ℕ} (hi : i < len) :
    (markList len idx t).getD i 0 = if ∃ s < t, idx s = i then 1 else 0 := by
  induction t with
  | zero => simp [markList, List.getD_eq_getElem?_getD, hi]
  | succ t ih =>
    rw [markList, List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases h : idx t = i
    · rw [if_pos h, if_pos (by rw [length_markList, h]; exact hi), if_pos
        ⟨t, Nat.lt_succ_self t, h⟩]
      rfl
    · rw [if_neg h, ← List.getD_eq_getElem?_getD, ih]
      refine if_congr ⟨fun ⟨s, hs, e⟩ => ⟨s, by omega, e⟩, fun ⟨s, hs, e⟩ => ⟨s, ?_, e⟩⟩ rfl rfl
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h' | h'
      · exact h'
      · exact absurd (h' ▸ e) h

theorem getD_vunit {p k s : ℕ} (hs : s < p) : (vunit p k).getD s 0 = if s = k then 1 else 0 := by
  rw [vunit, List.getD_eq_getElem _ _ (by simpa using hs)]
  simp

theorem getD_zeros (p s : ℕ) : (zeros p).getD s 0 = 0 := by
  rw [zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

/-- A unit vector and the zero vector have p entries. -/
theorem length_unitOrZero (c : Prop) [Decidable c] (p k : ℕ) :
    (if c then vunit p k else zeros p).length = p := by
  split_ifs <;> simp [vunit, zeros]

/-- **A matrix of unit vectors, by marking.**  The pairs are numbered by `t < m`; pair number `t`
stands in row `ρ t` and column `κ t`, and `τ` gives the number of the pair in a row and a column. -/
theorem markList_eq_zList {n K p m : ℕ} (R : List ℕ) (ρ κ : ℕ → ℕ) (τ : ℕ → ℕ → ℕ)
    (hR : ∀ t < m, R.getD t 0 < p) (hcoords : ∀ t < m, ρ t < n ∧ κ t < n ∧ τ (ρ t) (κ t) = t)
    (hnumber : ∀ a < n, ∀ c < n, τ a c < m ∧ ρ (τ a c) = a ∧ κ (τ a c) = c) :
    markList (4 ^ K * p) (fun t => zIdx (ρ t) (κ t) * p + R.getD t 0) m
      = zList K fun a c => if a < n ∧ c < n then vunit p (R.getD (τ a c) 0) else zeros p := by
  have hlenM : ∀ a c,
      (if a < n ∧ c < n then vunit p (R.getD (τ a c) 0) else zeros p).length = p :=
    fun _ _ => length_unitOrZero _ _ _
  refine List.ext_getElem (by rw [length_markList, length_zList _ _ hlenM]) fun i hi₁ hi₂ => ?_
  have hi : i < 4 ^ K * p := by rwa [length_markList] at hi₁
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h] at hi; omega
    · exact h
  rw [← List.getD_eq_getElem _ 0 hi₁, ← List.getD_eq_getElem _ 0 hi₂, getD_markList _ _ hi]
  have hz : i / p < 4 ^ K := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
  have hs : i % p < p := Nat.mod_lt _ hp
  have hsplit : i = i / p * p + i % p := (Nat.div_add_mod' i p).symm
  have hget :
      (zList K fun a c => if a < n ∧ c < n then vunit p (R.getD (τ a c) 0) else zeros p).getD i 0 =
        (if zRow (i / p) < n ∧ zCol (i / p) < n then
          vunit p (R.getD (τ (zRow (i / p)) (zCol (i / p))) 0) else zeros p).getD (i % p) 0 := by
    conv_lhs => rw [hsplit]
    exact List.getD_flatMap_range _ (fun _ _ => hlenM _ _) hz hs 0
  rw [hget]
  have hplace : ∀ t < m, zIdx (ρ t) (κ t) * p + R.getD t 0 = i → zIdx (ρ t) (κ t) = i / p :=
    fun t ht e => by
      rw [← e, Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (hR t ht), Nat.add_zero]
  by_cases hac : zRow (i / p) < n ∧ zCol (i / p) < n
  · obtain ⟨g1, g2, g3⟩ := hnumber _ hac.1 _ hac.2
    rw [if_pos hac, getD_vunit hs]
    refine if_congr ⟨?_, fun e => ⟨_, g1, ?_⟩⟩ rfl rfl
    · rintro ⟨t, ht, e⟩
      have hRt := hR t ht
      have e1 := hplace t ht e
      have e2 : R.getD t 0 = i % p := by
        rw [← e, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hRt]
      rw [← e1, zRow_zIdx, zCol_zIdx, (hcoords t ht).2.2, e2]
    · rw [g2, g3, zIdx_zRow_zCol, ← e]
      exact hsplit.symm
  · rw [if_neg hac, getD_zeros, if_neg]
    rintro ⟨t, ht, e⟩
    have e1 := hplace t ht e
    exact hac ⟨by rw [← e1, zRow_zIdx]; exact (hcoords t ht).1,
      by rw [← e1, zCol_zIdx]; exact (hcoords t ht).2.1⟩

/-- The first matrix of the proof of Theorem 17, P, by marking. -/
theorem markList_eq_matPList {n K p : ℕ} (R : List ℕ) (hR : ∀ t < n * n, R.getD t 0 < p) :
    markList (4 ^ K * p) (fun t => (2 * spread (t / n) + 1 * spread (t % n)) * p + R.getD t 0)
      (n * n) = matPList n p K R := by
  have h := markList_eq_zList (K := K) (m := n * n) R (fun t => t / n) (fun t => t % n)
    (fun a c => a * n + c) hR
    (fun t ht => ⟨Nat.div_lt_of_lt_mul' ht, Nat.mod_lt_of_lt_mul ht, Nat.div_add_mod' _ _⟩)
      fun a ha c hc =>
      ⟨Nat.mul_add_lt_mul ha hc, Nat.mul_add_div_of_lt hc, Nat.mul_add_mod_of_lt hc⟩
  simpa only [zIdx, Nat.one_mul, matPList] using h

/-- The second matrix of the proof of Theorem 17, Q, by marking. -/
theorem markList_eq_matQList {n K p : ℕ} (R : List ℕ) (hR : ∀ t < n * n, R.getD t 0 < p) :
    markList (4 ^ K * p) (fun t => (1 * spread (t / n) + 2 * spread (t % n)) * p + R.getD t 0)
      (n * n) = matQList n p K R := by
  have h := markList_eq_zList (K := K) (m := n * n) R (fun t => t % n) (fun t => t / n)
    (fun c b => b * n + c) hR
    (fun t ht => ⟨Nat.mod_lt_of_lt_mul ht, Nat.div_lt_of_lt_mul' ht, Nat.div_add_mod' _ _⟩)
    fun c hc b hb => ⟨Nat.mul_add_lt_mul hb hc, Nat.mul_add_mod_of_lt hc, Nat.mul_add_div_of_lt hc⟩
  simpa only [zIdx, Nat.one_mul, Nat.add_comm (spread (_ / n)), matQList] using h

/-! ### The program -/

section buildZ

variable {μ μ' : ℕ → ℤ} {dst r mort n K p mx my : ℕ} {R : List ℕ}

namespace BuildZPre

/-- The residues lie outside the matrix, so they can be read at any time. -/
theorem readR (pre : BuildZPre lim μ dst r mort n K p R) (h : SameOutside μ μ' dst (4 ^ K * p))
    {t : ℕ} (ht : t < n * n) : μ' (r + t) = (R.getD t 0 : ℕ) := by
  light_facts pre
  exact pre.res.keep.read ht

/-- The table of places lies outside the matrix, so it can be read at any time. -/
theorem readM (pre : BuildZPre lim μ dst r mort n K p R) (h : SameOutside μ μ' dst (4 ^ K * p))
    {x : ℕ} (hx : x < n) : μ' (mort + x) = (spread x : ℕ) := by
  light_facts pre
  exact seg_spreadList_get pre.table.keep.seg (by omega)

end BuildZPre

open BuildZ in
/-- **The matrix is cleared.** -/
theorem buildZClear_spec (hw : (lim.space : ℤ) ≤ lim.word) {N₂ len : ℕ}
    (hlen : N₂ * N₂ * p = len) (hsq : N₂ * N₂ ≤ len) (hspace : dst + len < lim.space) :
    Ends lim P d buildZClear ⟨frame [dst, r, mort, n, N₂, p, mx, my], μ⟩ (11 * len + 14) fun σ' =>
      ∃ μ' : ℕ → ℤ,
        σ' = ⟨frame [dst, r, mort, n, N₂, p, mx, my, (dst + len : ℕ), (dst + len : ℕ)], μ'⟩ ∧
        Seg μ' dst (List.replicate len 0) ∧ SameOutside μ μ' dst len := by
  have hlenZ : (N₂ : ℤ) * N₂ * p = len := by exact_mod_cast hlen
  -- ptr := dst; end := dst + N2 N2 p
  light_set (dst : ℕ)
  light_set (dst + len : ℕ)
  -- while ptr < end
  refine Ends.whileConst (fun i σ => ∃ μ' : ℕ → ℤ,
      σ = ⟨frame [dst, r, mort, n, N₂, p, mx, my, (dst + i : ℕ), (dst + len : ℕ)], μ'⟩ ∧
      Seg μ' dst (List.replicate i 0) ∧ SameOutside μ μ' dst len) len 7
    ⟨μ, rfl, by simp, .refl⟩ ?round ?done (by light_time)
  case done =>
    rintro _ ⟨μ', rfl, hseg, hrest⟩
    exact ⟨by light_side, by light_side, μ', rfl, hseg, hrest⟩
  case round =>
    rintro i _ hi ⟨μ', rfl, hseg, hrest⟩
    refine ⟨by light_side, by light_side, ?_⟩
    -- mem[ptr] := 0; ptr := ptr + 1
    light_store (dst + i) 0
    light_set (dst + (i + 1) : ℕ)
    refine ⟨_, rfl, ?_, hrest.update ⟨by omega, by omega⟩ _⟩
    have hsnoc := hseg.snoc 0
    rw [List.length_replicate] at hsnoc
    rwa [List.replicate_succ']

open BuildZ in
/-- **The pair number t marks its cell.** -/
theorem buildZMark_spec (pre : BuildZPre lim μ dst r mort n K p R)
    (hplace : ∀ x < n, ∀ y < n, mx * spread x + my * spread y < 4 ^ K) {t : ℕ} (ht : t < n * n)
    (ptr e : ℤ) (hrest : SameOutside μ μ' dst (4 ^ K * p)) :
    Ends lim P d buildZMark
      ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, mx, my, ptr, e, (n * n : ℕ), t, (t / n : ℕ),
        (t % n : ℕ)], μ'⟩ 24 fun σ' =>
      σ' = ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, mx, my, ptr, e, (n * n : ℕ), t, (t / n : ℕ),
        (t % n : ℕ)], Function.update μ'
          (dst + ((mx * spread (t / n) + my * spread (t % n)) * p + R.getD t 0)) 1⟩ := by
  light_facts pre pre.res pre.table
  have hrow : t / n < n := Nat.div_lt_of_lt_mul' ht
  have hcol : t % n < n := Nat.mod_lt_of_lt_mul ht
  have hreadX := pre.readM hrest hrow
  have hreadY := pre.readM hrest hcol
  have hreadR := pre.readR hrest ht
  have hidx := Nat.mul_add_lt_mul (hplace _ hrow _ hcol) (pre.res.getD_lt ht)
  have hz := hplace _ hrow _ hcol
  have h4 : 4 ^ K ≤ 4 ^ K * p := Nat.le_mul_of_pos_right _ pre.p_pos
  generalize R.getD t 0 = rho at *
  generalize t / n = x at *
  generalize t % n = y at *
  generalize spread x = sx at *
  generalize spread y = sy at *
  have hidxZ : ((mx : ℤ) * sx + my * sy) * p + rho < (4 ^ K * p : ℕ) := by exact_mod_cast hidx
  have hzZ : (mx : ℤ) * sx + my * sy < (4 ^ K : ℕ) := by exact_mod_cast hz
  have hx0 : (0 : ℤ) ≤ (mx : ℤ) * sx := by positivity
  have hy0 : (0 : ℤ) ≤ (my : ℤ) * sy := by positivity
  have hp0 : (0 : ℤ) ≤ ((mx : ℤ) * sx + my * sy) * p := by positivity
  exact Ends.storeTo (dst + ((mx * sx + my * sy) * p + rho)) 1 rfl
    (by light_side [hreadX, hreadY, hreadR])

open BuildZ in
/-- **buildZ**, for any two multipliers that keep the places inside the matrix. -/
theorem buildZ_spec (pre : BuildZPre lim μ dst r mort n K p R)
    (hplace : ∀ x < n, ∀ y < n, mx * spread x + my * spread y < 4 ^ K) :
    Ends lim P d buildZBody ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, mx, my], μ⟩
      (buildZTime n (2 ^ K) p) fun σ' =>
      Seg σ'.mem dst (markList (4 ^ K * p)
        (fun t => (mx * spread (t / n) + my * spread (t % n)) * p + R.getD t 0) (n * n)) ∧
        SameOutside μ σ'.mem dst (4 ^ K * p) := by
  light_facts pre pre.res pre.table
  have h44 : 2 ^ K * 2 ^ K = 4 ^ K := by rw [← mul_pow]; norm_num
  have h4 : 4 ^ K ≤ 4 ^ K * p := Nat.le_mul_of_pos_right _ pre.p_pos
  have h44p : 2 ^ K * 2 ^ K * p = 4 ^ K * p := by rw [h44]
  unfold buildZTime
  rw [h44]
  -- the matrix is cleared
  light_piece (buildZClear_spec pre.space_le h44p (by omega) pre.dst_le)
    with _ ⟨μ₁, rfl, hzero, hrest⟩
  -- nn := n n; x := 0; y := 0
  light_set (n * n : ℕ)
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- for t < nn
  refine Ends.for (fun t σ => ∃ μ' : ℕ → ℤ,
      σ = ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, mx, my, (dst + 4 ^ K * p : ℕ),
        (dst + 4 ^ K * p : ℕ), (n * n : ℕ), t, (t / n : ℕ), (t % n : ℕ)], μ'⟩ ∧
      Seg μ' dst (markList (4 ^ K * p)
        (fun t => (mx * spread (t / n) + my * spread (t % n)) * p + R.getD t 0) t) ∧
      SameOutside μ μ' dst (4 ^ K * p)) (n * n) 38 ?start ?round ?done ?bound
  case start =>
    refine ⟨μ₁, ?_, hzero, hrest⟩
    rw [update_frame_setLocal, Nat.zero_div, Nat.zero_mod]
    rfl
  case bound =>
    rintro t _ - - ⟨μ', rfl, -⟩
    simp
  case done =>
    rintro _ - ⟨μ', rfl, hseg, hr⟩
    exact ⟨hseg, hr⟩
  case round =>
    rintro t _ ht - ⟨μ', rfl, hseg, hr⟩
    have hn : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at ht
    have hidx :=
      Nat.mul_add_lt_mul (hplace _ (Nat.div_lt_of_lt_mul' ht) _ (Nat.mod_lt_of_lt_mul ht))
      (pre.res.getD_lt ht)
    refine Ends.next 24 ((buildZMark_spec pre hplace ht _ _ hr).mono le_rfl ?_)
    rintro _ rfl
    refine Ends.nextPair ?_ hn (by omega) (by omega) rfl rfl rfl
    exact ⟨by simp, _, by rw [update_frame_setLocal]; rfl,
      hseg.update_in (by rw [length_markList]; exact hidx) 1,
      hr.update ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hidx _⟩ _⟩

/-- **buildZ with (mx, my) = (2, 1)**: the matrix P of the proof of Theorem 17 (not the program
`P`). -/
theorem buildZ_P_spec (pre : BuildZPre lim μ dst r mort n K p R) :
    Ends lim P d buildZBody ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, 2, 1], μ⟩
      (buildZTime n (2 ^ K) p) fun σ' =>
      Seg σ'.mem dst (matPList n p K R) ∧ SameOutside μ σ'.mem dst (4 ^ K * p) := by
  have h := buildZ_spec (P := P) (d := d) (mx := 2) (my := 1) pre fun x hx y hy => by
    have := zIdx_lt (K := K) (lt_of_lt_of_le hx pre.n_le) (lt_of_lt_of_le hy pre.n_le)
    simpa [zIdx] using this
  rwa [markList_eq_matPList R fun t ht => pre.res.getD_lt ht] at h

/-- **buildZ with (mx, my) = (1, 2)**: the matrix Q of the proof of Theorem 17. -/
theorem buildZ_Q_spec (pre : BuildZPre lim μ dst r mort n K p R) :
    Ends lim P d buildZBody ⟨frame [dst, r, mort, n, (2 ^ K : ℕ), p, 1, 2], μ⟩
      (buildZTime n (2 ^ K) p) fun σ' =>
      Seg σ'.mem dst (matQList n p K R) ∧ SameOutside μ σ'.mem dst (4 ^ K * p) := by
  have h := buildZ_spec (P := P) (d := d) (mx := 1) (my := 2) pre fun x hx y hy => by
    have := zIdx_lt (K := K) (lt_of_lt_of_le hy pre.n_le) (lt_of_lt_of_le hx pre.n_le)
    simp only [zIdx] at this
    omega
  rwa [markList_eq_matQList R fun t ht => pre.res.getD_lt ht] at h

end buildZ

/-- **buildZ** as a procedure, for the matrix P. -/
theorem buildZ_P_meets {μ : ℕ → ℤ} {q dst r mort n K p : ℕ} {R : List ℕ}
    (hP : P[q]? = some buildZBody) (pre : BuildZPre lim μ dst r mort n K p R) :
    Meets lim P q d [dst, r, mort, n, (2 ^ K : ℕ), p, 2, 1] μ (buildZTime n (2 ^ K) p) fun _ μ' =>
      Seg μ' dst (matPList n p K R) ∧ SameOutside μ μ' dst (4 ^ K * p) :=
  Meets.of_body hP (buildZ_P_spec pre)

/-- **buildZ** as a procedure, for the matrix Q. -/
theorem buildZ_Q_meets {μ : ℕ → ℤ} {q dst r mort n K p : ℕ} {R : List ℕ}
    (hP : P[q]? = some buildZBody) (pre : BuildZPre lim μ dst r mort n K p R) :
    Meets lim P q d [dst, r, mort, n, (2 ^ K : ℕ), p, 1, 2] μ (buildZTime n (2 ^ K) p) fun _ μ' =>
      Seg μ' dst (matQList n p K R) ∧ SameOutside μ μ' dst (4 ^ K * p) :=
  Meets.of_body hP (buildZ_Q_spec pre)

/-! ## The matrices P and Q as lists -/

/-- The matrix P has 4^K vectors of p numbers. -/
theorem length_matPList (n p K : ℕ) (R : List ℕ) : (matPList n p K R).length = 4 ^ K * p :=
  length_zList _ _ fun _ _ => length_unitOrZero _ _ _

/-- The matrix Q has 4^K vectors of p numbers. -/
theorem length_matQList (n p K : ℕ) (R : List ℕ) : (matQList n p K R).length = 4 ^ K * p :=
  length_zList _ _ fun _ _ => length_unitOrZero _ _ _

/-- The entries of a unit vector and of the zero vector are 0 or 1. -/
theorem absLe_unitOrZero (c : Prop) [Decidable c] (p k : ℕ) :
    AbsLe (if c then vunit p k else zeros p) 1 := by
  intro x hx
  split_ifs at hx
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    split_ifs <;> simp
  · rw [zeros, List.mem_replicate] at hx
    simp [hx.2]

/-- The entries of a matrix of unit vectors and zero vectors are 0 or 1. -/
theorem absLe_zList_unit (K : ℕ) (M : ℕ → ℕ → List ℤ) (hM : ∀ a c, AbsLe (M a c) 1) :
    AbsLe (zList K M) 1 := by
  intro x hx
  obtain ⟨z, -, hz⟩ := List.mem_flatMap.1 hx
  exact hM _ _ x hz

/-- The entries of P are 0 or 1. -/
theorem absLe_matPList (n p K : ℕ) (R : List ℕ) : AbsLe (matPList n p K R) 1 :=
  absLe_zList_unit _ _ fun _ _ => absLe_unitOrZero _ _ _

/-- The entries of Q are 0 or 1. -/
theorem absLe_matQList (n p K : ℕ) (R : List ℕ) : AbsLe (matQList n p K R) 1 :=
  absLe_zList_unit _ _ fun _ _ => absLe_unitOrZero _ _ _

end Light.Sec3

end
end

section

/-!
# Theorem 17 as a claim about programs of the light language

`Claim.Theorem_17 M MM D g` says: from every solver of Lop-AE-SparseTri with running time `T` there
is a solver of Exact Triangle whose running time is at most
`4ng (T + C n²/√D) + C (κ n³ log n/g + MM(n) D^{3/2} + n² D g)` (`bound17`, with the three terms
`termScans`, `termPrime`, `termBuild` of the additional time).  Here `κ` is the exponent in
`|w(e)| ≤ n^κ` (the paper's ν), `D` and `g` are the parameters of the reduction as functions of
`n`, `MM(n)` is the number of ring operations of the matrix multiplication, and `M` says what
"solved in time" means.
This file reduces the claim, for the interpretation by programs of the light language, to two facts
about a host: it turns solvers into solvers and keeps their need (word size, cells, depth of calls)
polynomial, and its time function obeys the bound (`ObeysBound17`, `claim17_of_host`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp

/-- The right-hand side of `Claim.Theorem_17`. -/
noncomputable def bound17 (MM : ℕ → ℝ) (D g : ℕ → ℕ) (C : ℝ) (T : ℕ → ℕ → ℕ → ℝ) (n : ℕ)
    (κ : ℝ) : ℝ :=
  4 * (n : ℝ) * (g n : ℝ) * (T n (D n) (queryCap n (D n)) + C * ((n : ℝ) ^ 2 / Real.sqrt (D n))) +
    C * (termScans n (g n) κ + termPrime MM n (D n) + termBuild n (D n) (g n))

/-- The time of a host, as a function `time` of the time of the solver, obeys the bound of
Theorem 17 with some constant: whenever `T` bounds the time `Tn` of the solver, `bound17` with `T`
bounds `time Tn`, under the hypotheses of the theorem. -/
def ObeysBound17 (MM : ℕ → ℝ) (D g : ℕ → ℕ) (time : (List ℕ → ℕ) → ℕ → ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (Tn : List ℕ → ℕ) (T : ℕ → ℕ → ℕ → ℝ),
    (∀ m d w w' : ℕ, 1 ≤ m → 1 ≤ d → w ≤ w' → (Tn [m, d, w] : ℝ) ≤ T m d w') →
    ∀ (n U : ℕ) (κ : ℝ), 16 ≤ D n → D n ≤ n → 1 ≤ g n → (g n : ℝ) ≤ Real.sqrt (D n) → 1 ≤ κ →
      (U : ℝ) ≤ (n : ℝ) ^ κ → (time Tn n U : ℝ) ≤ bound17 MM D g C T n κ

/-- **From a host to the claim.**  `time` and `need` are the host's time and need as functions of
those of the solver.  A program has a natural number `U` as the bound on the weights and the claim a
real number `u`; the time for `u` is the largest time for a `U ≤ u`. -/
theorem claim17_of_host (MM : ℕ → ℝ) (D g : ℕ → ℕ) (time : (List ℕ → ℕ) → ℕ → ℕ → ℕ)
    (need : (List ℕ → Need) → ℕ → ℕ → Need)
    (host : ∀ (Q : Program) (pS : ℕ) (Tn : List ℕ → ℕ) (r : List ℕ → Need), PolyNeedN r →
      SolvesN lopDetectTask Q pS Tn r →
      ∃ (R : Program) (p' : ℕ), Solves etTask (Q ++ R) p' (time Tn) (need r) ∧ PolyNeed (need r))
    (bound : ObeysBound17 MM D g time) :
    Claim.Theorem_17 lightModel MM D g := by
  obtain ⟨C, hC, bound⟩ := bound
  refine ⟨C, hC, fun T hT => ?_⟩
  obtain ⟨Q, pS, Tn, r, hpoly, hsolves, hle⟩ := hT
  obtain ⟨R, p', hs, hp⟩ := host Q pS Tn r hpoly hsolves
  exact ⟨timeUpTo (time Tn), hs.solvedIn hp, fun n κ u h16 hDn hg1 hg hκ hu =>
    timeUpTo_le fun U hU =>
      bound Tn T hle n U κ h16 hDn hg1 hg hκ (hU.trans (max_le hu (by positivity)))⟩

end Light.Sec3

end
end

section

/-!
# Two algorithms for Exact Triangle and a threshold on the number of vertices

For every threshold n₀ there is a constant C₀ such that, if Exact Triangle is solved in time T₁ and
in time T₂, then it is solved in time T₁ + C₀ for n < n₀ and T₂ + C₀ for n ≥ n₀.  This is
`Closure.ChooseBySize`, with "Exact Triangle is solved in time T" read as `SolvedIn etTask T`
(`closure_chooseBySize`).  It is used in the proof of Theorem 19, where the bounds hold
for large n only.

Two solvers are put into one program, the second behind the first (`solves_behind`), and one more
procedure looks at the number of vertices and calls the first solver below a fixed threshold n₀ and
the second one from the threshold on (`bySize_spec`).  The need stays polynomial
(`polyNeed_bySize`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {d : ℕ}

/-- choose(n, U, ab, bc, ac, fr): calls procedure p₁ if n < n₀, and procedure p₂ if not, on the same
arguments: the number n of vertices in a part, the bound U on the weights, the addresses ab, bc, ac
of the three matrices of weights, and the free pointer fr. -/
def bySizeBody (n₀ p₁ p₂ : ℕ) : Stmt :=
  .ite (v 0 <' k n₀) (.call p₁ [v 0, v 1, v 2, v 3, v 4, v 5] 0)
    (.call p₂ [v 0, v 1, v 2, v 3, v 4, v 5] 0)

/-- The number of steps of choose. -/
def bySizeTime (n₀ : ℕ) (T₁ T₂ : ℕ → ℕ → ℕ) (n U : ℕ) : ℕ := (if n < n₀ then T₁ n U else T₂ n U) +
    12

/-- What choose needs: a word for the threshold, one more level of calls, and what the two solvers
need. -/
def bySizeNeed (n₀ : ℕ) (r₁ r₂ : ℕ → ℕ → Need) (n U : ℕ) : Need :=
  ⟨n₀ + (r₁ n U).word + (r₂ n U).word, (r₁ n U).cells + (r₂ n U).cells, 1 + (r₁ n U).depth +
    (r₂ n U).depth⟩

namespace ChooseHost

/-- A solver stays a solver, with its number shifted, when its program is placed behind another
program. -/
theorem solves_behind {task : Task} {P : Program} {p : ℕ} {T : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (h : Solves task P p T need)
    (Q : Program) : Solves task (Program.behind Q P) (p + Q.length) T need := by
  obtain ⟨body, hp, hb⟩ := h
  refine ⟨body.shift Q.length, Program.getElem?_behind_right Q hp, fun R lim d x μ fr hpre hok =>
    ?_⟩
  have := hb [] lim d x μ fr hpre hok
  rw [List.append_nil] at this
  exact this.shift_append Q R

/-- **choose** solves Exact Triangle. -/
theorem bySize_spec {P₀ R : Program} {n₀ p₁ p₂ : ℕ} {T₁ T₂ : ℕ → ℕ → ℕ} {r₁ r₂ : ℕ → ℕ → Need}
    (h₁ : Solves etTask P₀ p₁ T₁ r₁) (h₂ : Solves etTask P₀ p₂ T₂ r₂) {x : TriInst} {μ : ℕ → ℤ}
    {fr : ℕ} (hpre : x.Pre μ fr) (hok : (bySizeNeed n₀ r₁ r₂ x.n x.U).Ok lim fr d) :
    Ends lim (P₀ ++ R) d (bySizeBody n₀ p₁ p₂) ⟨frame (etTask.args x ++ [(fr : ℤ)]), μ⟩
      (bySizeTime n₀ T₁ T₂ x.n x.U) fun σ' => etTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hword : ((n₀ + (r₁ x.n x.U).word + (r₂ x.n x.U).word : ℕ) : ℤ) ≤ lim.word := hok.word
  have hdep : d + (1 + (r₁ x.n x.U).depth + (r₂ x.n x.U).depth) ≤ lim.depth := hok.depth
  have hok₁ : (r₁ x.n x.U).Ok lim fr (d + 1) := hok.mono (by simp only [bySizeNeed]; omega)
    (by simp only [bySizeNeed]; omega) (by simp only [bySizeNeed]; omega)
  have hok₂ : (r₂ x.n x.U).Ok lim fr (d + 1) := hok.mono (by simp only [bySizeNeed]; omega)
    (by simp only [bySizeNeed]; omega) (by simp only [bySizeNeed]; omega)
  have hm₁ : Meets lim (P₀ ++ R) p₁ (d + 1) [x.n, x.U, x.ab, x.bc, x.ac, fr] μ (T₁ x.n x.U)
      (etTask.Post x μ fr) := h₁.meets R x fr hpre hok₁
  have hm₂ : Meets lim (P₀ ++ R) p₂ (d + 1) [x.n, x.U, x.ab, x.bc, x.ac, fr] μ (T₂ x.n x.U)
      (etTask.Post x μ fr) := h₂.meets R x fr hpre hok₂
  change Ends lim (P₀ ++ R) d (bySizeBody n₀ p₁ p₂) ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, fr], μ⟩ _ _
  unfold bySizeTime
  -- if n < n₀ then the first solver else the second
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_)
  · rw [if_pos (show x.n < n₀ by simp at hc; omega)]
    exact Ends.callTo hm₁ fun _ _ h => h
  · rw [if_neg (show ¬ x.n < n₀ by simp at hc; omega)]
    exact Ends.callTo hm₂ fun _ _ h => h

/-- The need of choose is polynomially bounded if the needs of the two solvers are. -/
theorem polyNeed_bySize (n₀ : ℕ) {r₁ r₂ : ℕ → ℕ → Need} (h₁ : PolyNeed r₁) (h₂ : PolyNeed r₂) :
    PolyNeed (bySizeNeed n₀ r₁ r₂) := by
  unfold bySizeNeed
  poly_need [h₁.word, h₁.cells, h₁.depth, h₂.word, h₂.cells, h₂.depth]

end ChooseHost

open ChooseHost

/-- **Two algorithms, chosen by the size of the instance.** -/
theorem closure_chooseBySize : Closure.ChooseBySize lightModel := by
  refine fun n₀ => ⟨12, fun T₁ T₂ hT₁ hT₂ => ?_⟩
  obtain ⟨Q₁, p₁, Tn₁, r₁, hr₁, hs₁, ht₁⟩ := hT₁
  obtain ⟨Q₂, p₂, Tn₂, r₂, hr₂, hs₂, ht₂⟩ := hT₂
  have g₁ : Solves etTask (Program.behind Q₁ Q₂) p₁ Tn₁ r₁ := hs₁.append _
  have g₂ : Solves etTask (Program.behind Q₁ Q₂) (p₂ + Q₁.length) Tn₂ r₂ := solves_behind hs₂ Q₁
  refine ⟨Program.behind Q₁ Q₂ ++ [bySizeBody n₀ p₁ (p₂ + Q₁.length)],
    (Program.behind Q₁ Q₂).length, bySizeTime n₀ Tn₁ Tn₂,
    bySizeNeed n₀ r₁ r₂, polyNeed_bySize n₀ hr₁ hr₂, ?_, fun n U u hn hU hu => ?_⟩
  · refine ⟨bySizeBody n₀ p₁ (p₂ + Q₁.length), by simp, fun R lim d x μ fr hpre hok => ?_⟩
    rw [List.append_assoc]
    exact bySize_spec g₁ g₂ hpre hok
  · simp only [bySizeTime]
    push_cast
    split_ifs
    · linarith [ht₁ n U u hn hU hu]
    · linarith [ht₂ n U u hn hU hu]

end Light.Sec3

end
end

section

/-!
# The running time of brute force (the proof of Theorem 19)

The `100 n³ + 100` steps of brute are within the form `C n³ (1 + log u)` in which the running times
for Exact Triangle with weights of absolute value at most `u` are stated (`claim_bruteForce`).
-/

public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-- "Smaller instances are solved by brute force" (proof of Theorem 19): Exact Triangle is
solved in time `C n³ (1 + log u)`, where `u` bounds the absolute values of the weights.  The factor
`1 + log u` is not needed here; it belongs to the form of the running times for this problem. -/
theorem claim_bruteForce : Claim.BruteForce lightModel := by
  refine ⟨200, [bruteBody 1, scanBody], 0, fun n _ => tBrute n, bruteNeed, ⟨2, 1, fun n U => ?_⟩,
    brute_solves, fun n U u hn _ _ => ?_⟩
  · have hbound : polyBound 2 1 [n, U] = 4 * ((n + 1) * (U + 1)) := by simp [polyBound]
    have hU : U + 1 ≤ (n + 1) * (U + 1) := Nat.le_mul_of_pos_left _ (by omega)
    rw [hbound]
    simp only [bruteNeed]
    exact ⟨by omega, by omega, by omega⟩
  · have hlog : 0 ≤ logU u := Real.log_nonneg (le_trans (by norm_num) (le_max_right u 2))
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
    calc ((tBrute n : ℕ) : ℝ) = 100 * (n : ℝ) ^ 3 + 100 := by rw [tBrute]; push_cast; rfl
      _ ≤ 200 * ((n : ℝ) ^ 3 * 1) := by linarith
      _ ≤ 200 * ((n : ℝ) ^ 3 * (1 + logU u)) := by gcongr; linarith

end Light.Sec3

end
end

section

/-!
# Theorem 21(a), the reduction of Chan and He: the problems on three sets and on arrays

The problems between which the reduction of [CH20] passes on its way from 3SUM to Convolution-3SUM:
3SUM on three sets (`HasSol`), Convolution-3SUM on three arrays (`ConvSol`, and `Node.Conv` for the
arrays of a node of the recursion tree) and on one array (`ConvOne`).  An array is a function on
`ℕ`, of which only the cells below a given length are read.  `Bdd U S` says that the elements of `S`
have absolute value at most `U`.
-/

@[expose] public section

namespace ThreeSumApsp

namespace ChanHe

open Finset

/-- 3SUM on three sets (Definition 2.1 of [CH20], without the requirement that the sets have the
same size). -/
def HasSol (S₁ S₂ S₃ : Finset ℤ) : Prop := ∃ a ∈ S₁, ∃ b ∈ S₂, ∃ c ∈ S₃, a + b + c = 0

/-- Convolution-3SUM on three arrays of length `N` (Definition 2.2 of [CH20]).  [CH20] does not say
where the indices start or what happens when `i + j` leaves the array: we number the cells from 0
and ask for `i + j < N`. -/
def ConvSol (N : ℕ) (X Y Z : ℕ → ℤ) : Prop := ∃ i j : ℕ, i + j < N ∧ X i + Y j = Z (i + j)

/-- Convolution-3SUM on one array of length `N`: the three arrays are the same.  This is the
`Convolution3SUM` of Section 1.2 for the first `N` cells (`convolution3SUM_iff_convOne`). -/
def ConvOne (N : ℕ) (y : ℕ → ℤ) : Prop := ConvSol N y y y

/-- The Convolution-3SUM instance of the node has a solution, at length `N`. -/
def Node.Conv (ν : Node) (U N : ℕ) : Prop :=
  ConvSol N (arrXY ν.S₁ ν.M U) (arrXY ν.S₂ ν.M U) (arrZ ν.S₃ ν.M U)

/-- All elements of `S` have absolute value at most `U`. -/
def Bdd (U : ℕ) (S : Finset ℤ) : Prop := ∀ x ∈ S, |x| ≤ (U : ℤ)

end ChanHe

end ThreeSumApsp

end
end

section

/-!
# The reduction from 3SUM to Convolution-3SUM after Chan and He, as a program.  Specifications

Theorem 21(a), after [CH20, Theorem 5.1].  This file contains no program
and no proof.  It states the specifications of the routines of the reduction: the general library,
the routines below the recursion tree, the tree, and the routines that prepare the splittings.  The
proof of a routine uses only the specifications of the routines that it calls.

* The pure models are the definitions of the reduction themselves (`ChanHe.coll`, `heavy`,
  `modulus`, `Node.oneArray`, `nodes`, …), applied to finite sets.  A set lies in the memory as a
  list without repetitions, in any order, with its length passed beside its address (`SetAt`).
* The specification of a routine is a proposition `XSpec lim P p …`: "procedure number `p` of the
  program `P`, run on these arguments in a memory that satisfies this, ends within `tX` steps with
  this result in a memory that satisfies that" (`Meets`).  It is proved for every program that holds
  the body of X at the number `p` and meets the specifications of the routines that X calls.
* The last argument of most routines is the free pointer `fr`; such a routine writes only its output
  segments, the count table (which it leaves as it found it), and cells from `fr` on.
* The count table: `cap` cells from `cnt`, below every free pointer, all zeros between calls
  (`ZeroAt`).  A routine that uses it clears what it wrote.
* Time functions are definitions.  The time function of a caller is written in terms of those of its
  callees.
* Limits: one hypothesis `(xNeed …).Ok lim fr d`, or a field of the structure that collects the
  hypotheses of the routine.
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

/-! ## Vocabulary -/

/-- The `len` cells from `a` hold the elements of the set `S`, each once, in some order. -/
def SetAt (μ : ℕ → ℤ) (a len : ℕ) (S : Finset ℤ) : Prop :=
  ∃ L : List ℤ, L.length = len ∧ Seg μ a L ∧ L.Nodup ∧ L.toFinset = S

/-- The `cap` cells from `cnt` hold zeros. -/
def ZeroAt (μ : ℕ → ℤ) (cnt cap : ℕ) : Prop := ∀ r < cap, μ (cnt + r) = 0

/-! ## Time functions and needs -/

/-- The time of a remainder of a number of absolute value at most `V`. -/
def tEmod (V : ℕ) : ℕ := 60 * (Nat.log 2 (V + 1) + 1) + 40
/-- What a remainder needs: words for doubled multiples of the modulus, and a cell for each of
them. -/
def emodNeed (V M : ℕ) : Need := ⟨4 * V + 4 * M + 16, Nat.log 2 (V + 1) + 2, 0⟩

/-- The remainders of `len` numbers. -/
def tResid (len V : ℕ) : ℕ := len * (tEmod V + 30) + 20
/-- One pass over `len` remainders that changes their counts. -/
def tTally (len : ℕ) : ℕ := 30 * len + 20
/-- The colliding pairs of a set of `len` numbers: remainders, counting, a pass that adds up, and
removing the counts. -/
def tColl (len V : ℕ) : ℕ := tResid len V + 2 * tTally len + 30 * len + 60
/-- The heavy elements of a set of `len` numbers: remainders, counting, a pass that copies, and
removing the counts. -/
def tHeavy (len V : ℕ) : ℕ := tResid len V + 2 * tTally len + 40 * len + 60
/-- One search: every candidate prime costs three collision counts. -/
def tSearch (np l₁ l₂ l₃ V : ℕ) : ℕ := np * (tColl l₁ V + tColl l₂ V + tColl l₃ V + 120) + 40
/-- The modulus of a node: two searches, and the collision counts modulo the first prime. -/
def tModulus (np l₁ l₂ l₃ V : ℕ) : ℕ := 2 * tSearch np l₁ l₂ l₃ V + tColl l₁ V + tColl l₂ V +
  tColl l₃ V + 160
/-- The array of a node: the padding pattern, and for each of the three sets remainders, counting, a
pass that writes, and removing the counts. -/
def tNodeArray (m l₁ l₂ l₃ V : ℕ) : ℕ :=
  80 * (2 * m ^ 2) + (tResid l₁ V + tResid l₂ V + tResid l₃ V) +
    2 * (tTally l₁ + tTally l₂ + tTally l₃) + 60 * (l₁ + l₂ + l₃) + 200

/-- The words that the routines below the tree need, for sets of at most `n` numbers of absolute
value at most `V` and moduli up to `M`: products of a collision count and a number of primes,
thresholds of the searches, entries and indices of the arrays. -/
def wordNeed (n V M : ℕ) : ℕ := 64 * (n + 1) ^ 2 * (M + 1) * (V + 1)

/-- The needs.  A caller's need covers its callees': the remainders of a set take `len` cells, a
long division `log₂ (V + 1) + 2`; the depth is the number of levels of calls below the routine. -/
def residNeed (len V M : ℕ) : Need := ⟨wordNeed len V M, Nat.log 2 (V + 1) + 2, 1⟩
/-- The need of coll and of heavy. -/
def collNeed (len V M : ℕ) : Need := ⟨wordNeed len V M, len + Nat.log 2 (V + 1) + 2, 2⟩
/-- The need of modulus; the moduli are at most `m²`. -/
def modulusNeed (n V m : ℕ) : Need := ⟨wordNeed n V (m * m), n + Nat.log 2 (V + 1) + 2, 4⟩
/-- The need of nodeArray. -/
def nodeArrayNeed (n V m : ℕ) : Need := ⟨wordNeed n V (m * m), n + Nat.log 2 (V + 1) + 2, 2⟩

/-! ## The generic library

The logarithms, the remainder, the sieve and sorting of the general library meet these
specifications (`EmodSpec` is below). -/

/-- The time of log2. -/
def tLog2 (x : ℕ) : ℕ := 30 * (Nat.log 2 x + 1) + 20

/-- log2(x) returns `⌊log₂ x⌋` (0 for `x = 0`); it touches no cell. -/
def Log2Spec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d x : ℕ) (μ : ℕ → ℤ), (4 * x + 4 : ℤ) ≤ lim.word →
    Meets lim P p d [x] μ (tLog2 x) fun r μ' => r = (Nat.log 2 x : ℤ) ∧ μ' = μ

/-- clog2(x) returns `⌈log₂ x⌉` (0 for `x ≤ 1`); it touches no cell. -/
def Clog2Spec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d x : ℕ) (μ : ℕ → ℤ), (4 * x + 4 : ℤ) ≤ lim.word →
    Meets lim P p d [x] μ (tLog2 x + 30) fun r μ' => r = (Nat.clog 2 x : ℤ) ∧ μ' = μ

/-- The time of the sieve. -/
def tPrimes (m : ℕ) : ℕ := 60 * m * (Nat.log 2 m + 2) + 60
/-- The need of the sieve: a table of `m + 1` cells. -/
def primesNeed (m : ℕ) : Need := ⟨4 * m + 16, m + 1, 0⟩

/-- primes(m, out, fr) writes the primes up to `m` in ascending order to `out` (room for `m` cells)
and returns their number. -/
def PrimesSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d fr m out : ℕ) (μ : ℕ → ℤ), out + m ≤ fr → (primesNeed m).Ok lim fr d →
    Meets lim P p d [m, out, fr] μ (tPrimes m) fun r μ' =>
      r = (#(Nat.primesLE m) : ℤ) ∧
        Seg μ' out (((Nat.primesLE m).sort (· ≤ ·)).map fun q : ℕ => (q : ℤ)) ∧
        KeptBut μ μ' fr out m

/-- The time of sorting. -/
def tSort (n : ℕ) : ℕ := 80 * n * (Nat.log 2 n + 2) + 60
/-- The need of sorting: `n` cells, and a level of calls for each halving. -/
def sortNeed (n V : ℕ) : Need := ⟨2 * V + 4 * n + 16, n, Nat.log 2 n + 2⟩

/-- sort(n, a, fr) sorts the `n` cells from `a` in place, in ascending order. -/
def SortSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d fr a V : ℕ) (L : List ℤ) (μ : ℕ → ℤ), Seg μ a L → AbsLe L V → a + L.length ≤ fr →
    (sortNeed L.length V).Ok lim fr d →
    Meets lim P p d [L.length, a, fr] μ (tSort L.length) fun _ μ' =>
      (∃ L' : List ℤ, Seg μ' a L' ∧ L'.Perm L ∧ L'.Pairwise (· ≤ ·)) ∧ KeptBut μ μ' fr a L.length

/-! ## Remainders, counts, collisions, heavy elements -/

/-- emod(x, M, fr) returns `x % M`, for `M ≥ 1`. -/
def EmodSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d fr V M : ℕ) (x : ℤ) (μ : ℕ → ℤ), 1 ≤ M → |x| ≤ (V : ℤ) → (emodNeed V M).Ok lim fr d →
    Meets lim P p d [x, M, fr] μ (tEmod V) fun r μ' => r = x % (M : ℤ) ∧ Kept μ μ' fr

/-- resid(len, s, sg, M, key, fr) writes the remainders of `sg · x` modulo `M`, for the `len`
numbers `x` from `s`, to `key`.  `sg` is 1 or -1. -/
def ResidSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d fr V M s key : ℕ) (sg : ℤ) (L : List ℤ) (μ : ℕ → ℤ), 1 ≤ M → (sg = 1 ∨ sg = -1) → AbsLe L V →
    Seg μ s L →
    s + L.length ≤ fr → key + L.length ≤ fr → Apart s L.length key L.length →
    (residNeed L.length V M).Ok lim fr d →
    Meets lim P p d [L.length, s, sg, M, key, fr] μ (tResid L.length V) fun _ μ' =>
      Seg μ' key (L.map fun x => (sg * x) % (M : ℤ)) ∧ KeptBut μ μ' fr key L.length

/-- tally(len, key, cnt, δ) adds `δ` to the cell `cnt + k` for each of the `len` numbers `k` from
`key`. -/
def TallySpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d key cnt cap : ℕ) (δ : ℤ) (K : List ℕ) (μ : ℕ → ℤ), (∀ k ∈ K, k < cap) → (δ = 1 ∨ δ = -1) →
    Seg μ key (K.map fun k : ℕ => (k : ℤ)) → Apart key K.length cnt cap →
    (∀ r < cap, |μ (cnt + r)| ≤ (K.length : ℤ)) →
    key + K.length ≤ lim.space → cnt + cap ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
    (2 * K.length + 2 : ℤ) ≤ lim.word →
    Meets lim P p d [K.length, key, cnt, δ] μ (tTally K.length) fun _ μ' =>
      (∀ r < cap, μ' (cnt + r) = μ (cnt + r) + δ * (K.count r : ℤ)) ∧ SameOutside μ μ' cnt cap

/-- A set of `len` numbers of absolute value at most `V` at `s`, and a table of zeros at `cnt` with
a cell for each remainder modulo `M`; both below the free pointer, and apart. -/
structure BucketMem (μ : ℕ → ℤ) (fr V M s len cnt cap : ℕ) (S : Finset ℤ) : Prop where
  modulus_pos : 1 ≤ M
  modulus_le : M ≤ cap
  bdd : Bdd V S
  set : SetAt μ s len S
  zero : ZeroAt μ cnt cap
  belowSet : s + len ≤ fr
  belowTable : cnt + cap ≤ fr
  apart : Apart s len cnt cap

/-- coll(len, s, M, cnt, fr) returns the number of colliding ordered pairs of the set at `s` modulo
`M`. -/
def CollSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d fr V M s len cnt cap : ℕ) (S : Finset ℤ) (μ : ℕ → ℤ), BucketMem μ fr V M s len cnt cap S →
    (collNeed len V M).Ok lim fr d →
    Meets lim P p d [len, s, M, cnt, fr] μ (tColl len V) fun r μ' =>
      r = (coll S M : ℤ) ∧ Kept μ μ' fr

/-- Where the output of heavy stands: below the free pointer, apart from the set and the table. -/
structure HeavyOut (fr s cnt cap out len : ℕ) : Prop where
  below : out + len ≤ fr
  apartSet : Apart s len out len
  apartTable : Apart out len cnt cap

/-- heavy(len, s, M, out, cnt, fr) writes the heavy elements of the set at `s` modulo `M` to `out`
(room for `len` cells) and returns their number. -/
def HeavySpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d fr V M s len out cnt cap : ℕ) (S : Finset ℤ) (μ : ℕ → ℤ),
    BucketMem μ fr V M s len cnt cap S → HeavyOut fr s cnt cap out len →
    (collNeed len V M).Ok lim fr d →
    Meets lim P p d [len, s, M, out, cnt, fr] μ (tHeavy len V) fun r μ' =>
      r = (#(heavy S M) : ℤ) ∧ SetAt μ' out #(heavy S M) (heavy S M) ∧ KeptBut μ μ' fr out len

/-! ## The modulus of a node -/

/-- The primes up to `m`, in ascending order, lie in the `np` cells from `pr`. -/
def PrimesAt (μ : ℕ → ℤ) (pr np m : ℕ) : Prop :=
  np = #(Nat.primesLE m) ∧ Seg μ pr (((Nat.primesLE m).sort (· ≤ ·)).map fun q : ℕ => (q : ℤ))

/-- A set in the memory: the address and the length of its list, and the set. -/
structure Slot : Type where
  (addr len : ℕ)
  set : Finset ℤ

/-- What the routines below the recursion tree share: the free pointer `fr`; the bounds `n` on the
sizes of the sets and `V` on their elements; the bound `m` on the primes, their number `np` and the
address `pr` of their list; the address `cnt` of the count table of `m²` cells. -/
structure Env : Type where
  (fr n V m np pr cnt : ℕ)

/-- The primes up to `m` and the count table are in the memory, below the free pointer and apart. -/
structure Env.Ok (μ : ℕ → ℤ) (e : Env) : Prop where
  primes : PrimesAt μ e.pr e.np e.m
  zero : ZeroAt μ e.cnt (e.m * e.m)
  belowPr : e.pr + e.np ≤ e.fr
  belowCnt : e.cnt + e.m * e.m ≤ e.fr
  apartPr : Apart e.pr e.np e.cnt (e.m * e.m)

/-- A set of at most `n` numbers of absolute value at most `V` is in the memory, below the free
pointer and apart from the count table. -/
structure Slot.Ok (μ : ℕ → ℤ) (e : Env) (X : Slot) : Prop where
  set : SetAt μ X.addr X.len X.set
  le : X.len ≤ e.n
  bdd : Bdd e.V X.set
  below : X.addr + X.len ≤ e.fr
  apart : Apart X.addr X.len e.cnt (e.m * e.m)

/-- A node of the recursion tree in the memory: its three sets, and what the routines share. -/
structure NodeArgs : Type extends Env where
  (X₁ X₂ X₃ : Slot)

/-- The addresses and lengths of the three sets, as the routines are given them. -/
@[simp] abbrev NodeArgs.sets (a : NodeArgs) : List ℤ :=
  [a.X₁.addr, a.X₁.len, a.X₂.addr, a.X₂.len, a.X₃.addr, a.X₃.len]

/-- The three sets of a node, the primes and the count table are in the memory. -/
structure NodeMem (μ : ℕ → ℤ) (a : NodeArgs) : Prop where
  envOk : a.toEnv.Ok μ
  set₁ : a.X₁.Ok μ a.toEnv
  set₂ : a.X₂.Ok μ a.toEnv
  set₃ : a.X₃.Ok μ a.toEnv

/-- The arguments of search: a node, the factor `mult` of the moduli, and a bound for each set. -/
structure SearchArgs : Type extends NodeArgs where
  (mult b₁ b₂ b₃ : ℕ)

/-- The values of the arguments of search. -/
@[simp] abbrev SearchArgs.vals (x : SearchArgs) : List ℤ :=
  (x.mult : ℤ) :: x.sets ++ [(x.b₁ : ℤ), x.b₂, x.b₃, x.np, x.pr, x.cnt, x.fr]

/-- A candidate `q` is good: each of the three sets has at most `bᵢ / np` colliding pairs modulo
`mult · q`. -/
def SearchArgs.Good (x : SearchArgs) (q : ℕ) : Prop :=
  coll x.X₁.set (x.mult * q) * x.np ≤ x.b₁ ∧ coll x.X₂.set (x.mult * q) * x.np ≤ x.b₂ ∧
    coll x.X₃.set (x.mult * q) * x.np ≤ x.b₃

instance (x : SearchArgs) : DecidablePred x.Good := fun q => by
  unfold SearchArgs.Good
  infer_instance

/-- The need of search. -/
def searchNeed (n V m : ℕ) : Need := ⟨wordNeed n V (m * m), n + Nat.log 2 (V + 1) + 2, 3⟩

/-- search(mult, s₁, l₁, s₂, l₂, s₃, l₃, b₁, b₂, b₃, np, pr, cnt, fr) returns the least good prime
up to `m`, and 1 if there is none. -/
def SearchSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (x : SearchArgs) (μ : ℕ → ℤ), NodeMem μ x.toNodeArgs → 1 ≤ x.mult → x.mult ≤ x.m →
    ∀ d, (searchNeed x.n x.V x.m).Ok lim x.fr d →
    Meets lim P p d x.vals μ (tSearch x.np x.X₁.len x.X₂.len x.X₃.len x.V) fun r μ' =>
      r = (pick {q ∈ Nat.primesLE x.m | x.Good q} : ℤ) ∧ Kept μ μ' x.fr

/-- The values of the arguments of modulus. -/
@[simp] abbrev NodeArgs.modulusVals (a : NodeArgs) (Λ : ℕ) : List ℤ :=
  a.sets ++ [(Λ : ℤ), a.np, a.pr, a.cnt, a.fr]

/-- modulus(s₁, l₁, s₂, l₂, s₃, l₃, Λ, np, pr, cnt, fr) returns the modulus of the node. -/
def ModulusSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (a : NodeArgs) (Λ : ℕ) (μ : ℕ → ℤ), NodeMem μ a → Λ ≤ a.V + 2 →
    ∀ d, (modulusNeed a.n a.V a.m).Ok lim a.fr d →
    Meets lim P p d (a.modulusVals Λ) μ
      (tModulus a.np a.X₁.len a.X₂.len a.X₃.len a.V) fun r μ' =>
      r = (modulus (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set : ℤ) ∧ Kept μ μ' a.fr

/-! ## The array of a node -/

/-- Where the array of a node is written: `8 m²` cells from `y`, below the free pointer and apart
from the three sets and the count table. -/
structure NodeArrayOut (a : NodeArgs) (y : ℕ) : Prop where
  below : y + 8 * a.m ^ 2 ≤ a.fr
  apart₁ : Apart y (8 * a.m ^ 2) a.X₁.addr a.X₁.len
  apart₂ : Apart y (8 * a.m ^ 2) a.X₂.addr a.X₂.len
  apart₃ : Apart y (8 * a.m ^ 2) a.X₃.addr a.X₃.len
  apartCnt : Apart y (8 * a.m ^ 2) a.cnt (a.m * a.m)

/-- nodeArray(M, s₁, l₁, s₂, l₂, s₃, l₃, V, m, y, cnt, fr) writes the first `8 m²` cells of the
one-array instance of the node to `y`. -/
def NodeArraySpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (a : NodeArgs) (M y : ℕ) (μ : ℕ → ℤ), NodeMem μ a → 1 ≤ M → M ≤ a.m * a.m →
    NodeArrayOut a y →
    ∀ d, (nodeArrayNeed a.n a.V a.m).Ok lim a.fr d →
    Meets lim P p d ((M : ℤ) :: a.sets ++ [(a.V : ℤ), a.m, y, a.cnt, a.fr]) μ
      (tNodeArray a.m a.X₁.len a.X₂.len a.X₃.len a.V) fun _ μ' =>
      (∀ u < 8 * a.m ^ 2,
        μ' (y + u) = Node.oneArray ⟨a.X₁.set, a.X₂.set, a.X₃.set, M⟩ a.V u) ∧
        KeptBut μ μ' a.fr y (8 * a.m ^ 2)

/-! ## The recursion tree -/

/-- The number of calls of the recursive procedure: one for the triple, and those of the three
children if the triple is a node. -/
def treeCalls (Q : Finset ℕ) (Λ : ℕ) : ℕ → Finset ℤ → Finset ℤ → Finset ℤ → ℕ
  | 0, _, _, _ => 1
  | f + 1, S₁, S₂, S₃ =>
    if S₁ = ∅ ∨ S₂ = ∅ ∨ S₃ = ∅ then 1 else
      1 + (treeCalls Q Λ f (heavy S₁ (modulus Q Λ S₁ S₂ S₃)) S₂ S₃ +
        treeCalls Q Λ f S₁ (heavy S₂ (modulus Q Λ S₁ S₂ S₃)) S₃ +
        treeCalls Q Λ f S₁ S₂ (heavy S₃ (modulus Q Λ S₁ S₂ S₃)))

/-- The cost of one node, when a Convolution-3SUM solver takes `T N B` steps: the modulus, the
array, the call, and the three sets of heavy elements. -/
def tNode (T : ℕ → ℕ → ℕ) (n V m np : ℕ) : ℕ :=
  tModulus np n n n V + tNodeArray m n n n V + T (8 * m ^ 2) (60 * V + 40) + 3 * tHeavy n V + 300

/-- The time of the recursive procedure. -/
def tNodes (T : ℕ → ℕ → ℕ) (n V m np calls : ℕ) : ℕ := calls * (tNode T n V m np + 60)

/-- What the recursive procedure needs with `f` levels to go: a set of heavy elements for each
level, one array, and what the solver needs. -/
def nodesNeed (r : ℕ → ℕ → Need) (n V m f : ℕ) : Need :=
  ⟨max (modulusNeed n V m).word (r (8 * m ^ 2) (60 * V + 40)).word,
    f * n + 8 * m ^ 2 + max (modulusNeed n V m).cells (r (8 * m ^ 2) (60 * V + 40)).cells,
    f + 1 + max (modulusNeed n V m).depth (r (8 * m ^ 2) (60 * V + 40)).depth⟩

/-- The block of parameters that the recursive procedure gets by its address `cx`: `V`, `m`, `Λ`,
`np`, `pr`, `cnt`. -/
def CtxAt (μ : ℕ → ℤ) (cx V m Λ np pr cnt : ℕ) : Prop := Seg μ cx [(V : ℤ), m, Λ, np, pr, cnt]

/-- What the recursive procedure assumes with `f` levels to go: the memory of a node, the block of
parameters at `cx`, below the free pointer and apart from the count table, and the limits. -/
structure NodesPre (lim : Limits) (r : ℕ → ℕ → Need) (μ : ℕ → ℤ) (a : NodeArgs) (Λ cx f d : ℕ) :
    Prop where
  mem : NodeMem μ a
  ctx : CtxAt μ cx a.V a.m Λ a.np a.pr a.cnt
  belowCtx : cx + 6 ≤ a.fr
  apartCtx : Apart cx 6 a.cnt (a.m * a.m)
  V_pos : 1 ≤ a.V
  m_pos : 1 ≤ a.m
  lam : Λ = Lam a.V
  primes : (Nat.primesLE a.m).Nonempty
  ok : (nodesNeed r a.n a.V a.m f).Ok lim a.fr d

/-- The number of calls of the procedure for the tree with `f` levels below a node. -/
abbrev NodeArgs.calls (a : NodeArgs) (Λ f : ℕ) : ℕ :=
  treeCalls (Nat.primesLE a.m) Λ f a.X₁.set a.X₂.set a.X₃.set

/-- Some node of the tree of a three-set input gives a yes-instance. -/
def TreeYes (m Λ f V : ℕ) (S₁ S₂ S₃ : Finset ℤ) : Prop :=
  ∃ ν ∈ nodes (Nat.primesLE m) Λ f S₁ S₂ S₃, ConvOne (8 * m ^ 2) (ν.oneArray V)

/-- The one-array instance of some node of the tree with `f` levels below a node in the memory is a
yes-instance. -/
abbrev NodeArgs.Yes (a : NodeArgs) (Λ f : ℕ) : Prop :=
  TreeYes a.m Λ f a.V a.X₁.set a.X₂.set a.X₃.set

/-- The specification of nodes for trees with `f` levels: see `NodesSpec`. -/
def NodesSpecAt (lim : Limits) (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need) (f : ℕ) :
    Prop :=
  ∀ (a : NodeArgs) (Λ cx : ℕ) (μ : ℕ → ℤ) (d : ℕ), NodesPre lim r μ a Λ cx f d →
    Meets lim P p d ((f : ℤ) :: a.sets ++ [(cx : ℤ), a.fr]) μ
      (tNodes T a.n a.V a.m a.np (a.calls Λ f)) fun res μ' =>
        res = ThreeSumApsp.flag (a.Yes Λ f) ∧ Kept μ μ' a.fr

/-- nodes(f, s₁, l₁, s₂, l₂, s₃, l₃, cx, fr) returns 1 if the one-array instance of some node of the
tree with `f` levels is a yes-instance at length `8 m²`, and 0 if not.  `T` and `r` are the time and
the need of the Convolution-3SUM solver that it calls. -/
def NodesSpec (lim : Limits) (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need) : Prop :=
  ∀ f, NodesSpecAt lim P p T r f

/-! ## The front: distinct values, multiplicities, binary digits, the splittings -/

/-- The time of distinct. -/
def tDistinct (n : ℕ) : ℕ := 60 * n + 40
/-- The time of twice. -/
def tTwice (n : ℕ) : ℕ := 60 * n + 40
/-- The time of zeroThree. -/
def tZeroThree (n : ℕ) : ℕ := 40 * n + 40
/-- The time of bits. -/
def tBits (len Λ : ℕ) : ℕ := len * (60 * Λ + 40) + 40 * Λ + 60
/-- The time of pick. -/
def tPick (len : ℕ) : ℕ := 90 * len + 40

/-- What distinct assumes: the sorted list stands at `a`; the three regions lie in the memory and do
not meet; addresses and counts fit in a word. -/
structure Distinct.Ctx (lim : Limits) (μ : ℕ → ℤ) (a val mul : ℕ) (L : List ℤ) : Prop where
  sorted : L.Pairwise (· ≤ ·)
  seg : Seg μ a L
  apartVal : Apart a L.length val L.length
  apartMul : Apart a L.length mul L.length
  apart : Apart val L.length mul L.length
  spaceSrc : a + L.length ≤ lim.space
  spaceVal : val + L.length ≤ lim.space
  spaceMul : mul + L.length ≤ lim.space
  space_le : (lim.space : ℤ) ≤ lim.word
  word : (2 * L.length + 8 : ℤ) ≤ lim.word

/-- distinct(n, a, val, mul): the `n` cells from `a` hold a sorted list.  Writes its distinct values
to `val` and how often each occurs to `mul` (room for `n` cells each), and returns the number of
distinct values. -/
def DistinctSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d a val mul : ℕ) (L : List ℤ) (μ : ℕ → ℤ), Distinct.Ctx lim μ a val mul L →
    Meets lim P p d [L.length, a, val, mul] μ (tDistinct L.length) fun r μ' =>
      (∃ D : List ℤ, r = (D.length : ℤ) ∧ D.Nodup ∧ D.toFinset = L.toFinset ∧ Seg μ' val D ∧
        Seg μ' mul (D.map fun x => (L.count x : ℤ))) ∧
      SameOutside2 μ μ' val L.length mul L.length

/-- The doubles of the values that are not 0 and occur at least twice. -/
def twiceList (D C : List ℤ) : List ℤ :=
  ((D.zip C).filter fun q => decide (q.1 ≠ 0 ∧ 2 ≤ q.2)).map fun q => 2 * q.1

/-- What twice assumes: the values, of absolute value at most `V`, stand at `val` and as many
multiplicities at `mul`; the three regions lie in the memory, and the output meets neither of the
others; addresses and doubled values fit in a word. -/
structure Twice.Ctx (lim : Limits) (μ : ℕ → ℤ) (val mul out V : ℕ) (D C : List ℤ) : Prop where
  len : C.length = D.length
  bounded : AbsLe D V
  segVal : Seg μ val D
  segMul : Seg μ mul C
  apartVal : Apart val D.length out D.length
  apartMul : Apart mul D.length out D.length
  spaceVal : val + D.length ≤ lim.space
  spaceMul : mul + D.length ≤ lim.space
  spaceOut : out + D.length ≤ lim.space
  space_le : (lim.space : ℤ) ≤ lim.word
  word : (2 * V + 2 * D.length + 8 : ℤ) ≤ lim.word

/-- twice(nd, val, mul, out) writes the doubles of the values that are not 0 and occur at least
twice to `out` (room for `nd` cells), and returns their number. -/
def TwiceSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d val mul out V : ℕ) (D C : List ℤ) (μ : ℕ → ℤ), Twice.Ctx lim μ val mul out V D C →
    Meets lim P p d [D.length, val, mul, out] μ (tTwice D.length) fun r μ' =>
      r = ((twiceList D C).length : ℤ) ∧ Seg μ' out (twiceList D C) ∧ SameOutside μ μ' out D.length

/-- zeroThree(nd, val, mul) returns 1 if the value 0 occurs at least three times, and 0 if not; it
writes no cell. -/
def ZeroThreeSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d val mul : ℕ) (D C : List ℤ) (μ : ℕ → ℤ), C.length = D.length → Seg μ val D → Seg μ mul C →
    val + D.length ≤ lim.space → mul + D.length ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
    (2 * D.length + 8 : ℤ) ≤ lim.word →
    Meets lim P p d [D.length, val, mul] μ (tZeroThree D.length) fun r μ' =>
      r = ThreeSumApsp.flag (∃ q ∈ D.zip C, q.1 = 0 ∧ 3 ≤ q.2) ∧ μ' = μ

/-- The table of the binary digits of the labels: digit `β` of the label of the `i`-th element in
cell `i Λ + β`. -/
def bitTable (V Λ : ℕ) (L : List ℤ) : List ℤ :=
  L.flatMap fun x => (List.range Λ).map fun β => if (lab V x).testBit β then 1 else 0

/-- What bits assumes: the list of numbers of absolute value at most `V` stands at `s`; the labels
have `Λ` binary digits, and `2^Λ` is not much larger than they are; the list and the table lie in
the memory and do not meet; addresses and doubled labels fit in a word. -/
structure Bits.Ctx (lim : Limits) (μ : ℕ → ℤ) (s V Λ bt : ℕ) (L : List ℤ) : Prop where
  bounded : AbsLe L V
  lt_pow : 2 * V < 2 ^ Λ
  pow_le : 2 ^ Λ ≤ 4 * V + 4
  seg : Seg μ s L
  apart : Apart s L.length bt (L.length * Λ)
  spaceSrc : s + L.length ≤ lim.space
  spaceTable : bt + L.length * Λ ≤ lim.space
  space_le : (lim.space : ℤ) ≤ lim.word
  word : (8 * V + 16 : ℤ) ≤ lim.word

/-- bits(len, s, V, Λ, bt, fr) writes the table of the binary digits of the labels `x + V` of the
`len` numbers from `s` to `bt` (`len Λ` cells).  It does not use the free pointer. -/
def BitsSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d fr s bt V Λ : ℕ) (L : List ℤ) (μ : ℕ → ℤ), Bits.Ctx lim μ s V Λ bt L →
    Meets lim P p d [L.length, s, V, Λ, bt, fr] μ (tBits L.length Λ) fun _ μ' =>
      Seg μ' bt (bitTable V Λ L) ∧ SameOutside μ μ' bt (L.length * Λ)

/-- The elements whose digit `β` is `x` and, unless `two = 0`, whose digit `β'` is `x'`. -/
def pickList (Λ β β' : ℕ) (x x' two : ℤ) (L BT : List ℤ) : List ℤ :=
  ((List.range L.length).filter fun i =>
    decide (BT.getD (i * Λ + β) 0 = x ∧ (two = 0 ∨ BT.getD (i * Λ + β') 0 = x'))).map
    fun i => L.getD i 0

/-- What pick assumes: the list stands at `s` and the table of its digits at `bt`, `Λ` cells for
each element; the two positions are below `Λ`; the three regions lie in the memory, and the output
meets neither of the others; addresses fit in a word. -/
structure Pick.Ctx (lim : Limits) (μ : ℕ → ℤ) (s bt out Λ β β' : ℕ) (L BT : List ℤ) : Prop where
  lenTable : BT.length = L.length * Λ
  posA : β < Λ
  posB : β' < Λ
  segSrc : Seg μ s L
  segTable : Seg μ bt BT
  apartSrc : Apart s L.length out L.length
  apartTable : Apart bt (L.length * Λ) out L.length
  spaceSrc : s + L.length ≤ lim.space
  spaceTable : bt + L.length * Λ ≤ lim.space
  spaceOut : out + L.length ≤ lim.space
  space_le : (lim.space : ℤ) ≤ lim.word
  word : (8 : ℤ) ≤ lim.word

/-- pick(len, s, bt, Λ, β, x, β', x', two, out) writes the elements selected by one binary digit
(`two = 0`) or by two to `out` (room for `len` cells) and returns their number. -/
def PickSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d s bt out Λ β β' : ℕ) (x x' two : ℤ) (L BT : List ℤ) (μ : ℕ → ℤ),
    Pick.Ctx lim μ s bt out Λ β β' L BT →
    Meets lim P p d [L.length, s, bt, Λ, β, x, β', x', two, out] μ (tPick L.length) fun r μ' =>
      r = ((pickList Λ β β' x x' two L BT).length : ℤ) ∧
        Seg μ' out (pickList Λ β β' x x' two L BT) ∧ SameOutside μ μ' out L.length

end Light.Sec3.ChanHe

end
end

section

/-!
# Few indices are far above the average

Let `f` be a function with natural numbers as values on a nonempty finite set `Q`.  Division is
avoided: "`f p` is at most `k` times the average of `f`" is written
`f p * |Q| ≤ k * ∑ p' ∈ Q, f p'`.

* Fewer than `|Q|/k` indices are more than `k` times as bad as the average
  (`Finset.mul_card_above_average_lt`, Markov's inequality).
* So for `k` functions there is one index at which each of them is at most `k` times its average
  (`Finset.exists_forall_mul_card_le_mul_sum`, the union bound).
-/

public section

namespace Finset

/-- Markov's inequality: fewer than `|Q|/k` indices are more than `k` times as bad as the
average. -/
theorem mul_card_above_average_lt {ι : Type*} {Q : Finset ι} (hQ : Q.Nonempty) (k : ℕ)
    (f : ι → ℕ) : k * #{p ∈ Q | k * ∑ p' ∈ Q, f p' < f p * #Q} < #Q := by
  set B := {p ∈ Q | k * ∑ p' ∈ Q, f p' < f p * #Q}
  rcases B.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, mul_zero]
    exact hQ.card_pos
  refine lt_of_mul_lt_mul_right (a := ∑ p ∈ Q, f p) ?_ (Nat.zero_le _)
  calc k * #B * ∑ p ∈ Q, f p = ∑ _p ∈ B, k * ∑ p' ∈ Q, f p' := by
        rw [sum_const, smul_eq_mul]; ring
    _ < ∑ p ∈ B, f p * #Q := sum_lt_sum_of_nonempty hne fun p hp => (mem_filter.mp hp).2
    _ ≤ ∑ p ∈ Q, f p * #Q := sum_le_sum_of_subset (filter_subset _ _)
    _ = #Q * ∑ p ∈ Q, f p := by rw [← sum_mul, mul_comm]

/-- The union bound: one index is good for `k` functions at once, in that each function is at most
`k` times its average there. -/
theorem exists_forall_mul_card_le_mul_sum {ι : Type*} {Q : Finset ι} (hQ : Q.Nonempty) (k : ℕ)
    (f : Fin k → ι → ℕ) : ∃ p ∈ Q, ∀ i, f i p * #Q ≤ k * ∑ p' ∈ Q, f i p' := by
  classical
  by_contra hcon
  push Not at hcon
  set B : Fin k → Finset ι := fun i => {p ∈ Q | k * ∑ p' ∈ Q, f i p' < f i p * #Q}
  have hcover : Q ⊆ univ.biUnion B := fun p hp =>
    let ⟨i, hi⟩ := hcon p hp
    mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hp, hi⟩⟩
  -- there is at least one function, which the strict inequality below needs
  obtain ⟨i₀, -⟩ := hcon _ hQ.choose_spec
  refine lt_irrefl (k * #Q) ?_
  calc k * #Q ≤ k * ∑ i, #(B i) :=
        Nat.mul_le_mul_left _ ((card_le_card hcover).trans card_biUnion_le)
    _ = ∑ i, k * #(B i) := mul_sum ..
    _ < ∑ _i : Fin k, #Q :=
        sum_lt_sum_of_nonempty ⟨i₀, mem_univ i₀⟩ fun i _ => mul_card_above_average_lt hQ k (f i)
    _ = k * #Q := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end Finset

end
end

section

/-!
# Counting the primes up to m, in natural numbers

Three elementary bounds on the number `π(m)` of primes up to `m`, the cardinality of
`Nat.primesLE m`.

* `π(m) ≤ m` (`Nat.card_primesLE_le`).
* `m ≤ (⌊log₂ m⌋ + 1)(π(m) + 1)` (`Nat.le_log_mul_card_primesLE`), from the bound
  `2^m ≤ (m + 1) lcm(1, …, m)` of Mathlib: each prime power in the least common multiple is at most
  `m`.
* So there are at least `w` primes up to `(w + 1)(2⌊log₂(w + 1)⌋ + 4)`
  (`Nat.le_card_primesLE_mul_log`).
-/

public section

namespace Nat

open Finset

/-- There are at most `m` primes up to `m`. -/
theorem card_primesLE_le (m : ℕ) : #(Nat.primesLE m) ≤ m := by
  rw [Nat.primesLE_eq_filter_Icc_one]
  exact (card_filter_le _ _).trans_eq (by simp)

/-- A lower bound of Chebyshev's type in natural numbers: `m ≤ (⌊log₂ m⌋ + 1)(π(m) + 1)`. -/
theorem le_log_mul_card_primesLE (m : ℕ) : m ≤ (Nat.log 2 m + 1) * (#(Nat.primesLE m) + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  set l := Nat.log 2 m
  have hlt : m < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  refine (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp ?_
  calc 2 ^ m ≤ (m + 1) * Nat.lcmUpto m := Chebyshev.two_pow_le_mul_lcmUpto m
    _ = (m + 1) * ∏ p ∈ Nat.primesLE m, p ^ p.log m := by rw [Nat.lcmUpto_eq_prod_pow_log]
    _ ≤ 2 ^ (l + 1) * (2 ^ (l + 1)) ^ #(Nat.primesLE m) := Nat.mul_le_mul hlt
        (prod_le_pow_card _ _ _ fun p _ => (Nat.pow_log_le_self p hm.ne').trans hlt.le)
    _ = 2 ^ ((l + 1) * (#(Nat.primesLE m) + 1)) := by rw [← pow_succ', ← pow_mul]

/-- There are at least `w` primes up to `(w + 1)(2⌊log₂(w + 1)⌋ + 4)`. -/
theorem le_card_primesLE_mul_log (w : ℕ) :
    w ≤ #(Nat.primesLE ((w + 1) * (2 * Nat.log 2 (w + 1) + 4))) := by
  set a := Nat.log 2 (w + 1)
  set m := (w + 1) * (2 * a + 4) with hm
  have hw : w + 1 < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have ha : 2 * a + 4 ≤ 2 ^ (a + 2) := by
    have := Nat.lt_two_pow_self (n := a + 1)
    rw [pow_succ]
    omega
  have hlog : Nat.log 2 m < 2 * a + 3 := Nat.log_lt_of_lt_pow (by positivity) <|
    calc m < 2 ^ (a + 1) * 2 ^ (a + 2) := Nat.mul_lt_mul_of_lt_of_le hw ha (by positivity)
      _ = 2 ^ (2 * a + 3) := by rw [← pow_add]; congr 1; omega
  have hlt : (2 * a + 3) * (w + 1) < (2 * a + 3) * (#(Nat.primesLE m) + 1) :=
    calc (2 * a + 3) * (w + 1) < (2 * a + 4) * (w + 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = m := mul_comm _ _
      _ ≤ (Nat.log 2 m + 1) * (#(Nat.primesLE m) + 1) := le_log_mul_card_primesLE m
      _ ≤ (2 * a + 3) * (#(Nat.primesLE m) + 1) := Nat.mul_le_mul_right _ hlog
  have := Nat.lt_of_mul_lt_mul_left hlt
  omega

end Nat

end
end

section

/-!
# Theorem 21(a), the reduction of Chan and He: the choice of the modulus

For Theorem 21(a): the deterministic reduction from 3SUM to
Convolution-3SUM after [CH20, Theorem 5.1] hashes the numbers by `x ↦ x mod pq`, for two primes
`p` and `q` that it finds by exhaustive search among the primes up to `m = mPar n U`.  This file
shows that both searches succeed and that few elements are badly hashed.

* An ordered pair of distinct elements of a set `S` collides modulo `M` if `M` divides their
  difference; `coll S M` counts these ordered pairs.  An element that collides with another one is
  heavy.  There are at most as many heavy elements as colliding pairs (`card_heavy_le_coll`).  The
  count is determined by the sizes of the residue classes (`coll_eq_sum`); the proofs below do not
  need this, a program that computes the count does.
* A nonzero difference has at most `Λ = Lam U` prime divisors.  So, summed over the candidates `q`
  in the set `Q` of primes that a search goes through, the pairs that collide modulo `M₀ q` number
  at most `Λ` times those that collide modulo `M₀` (`sum_coll_mul_le`).
* By counting (the finite form of Markov's inequality and of the union bound, which [CH20] uses),
  some candidate is, for each of the three sets, at most three times as bad as the average
  (`Finset.exists_forall_mul_card_le_mul_sum`, `exists_prime_coll_le`). So both searches succeed
  (`firstP_spec`, `secondP_spec`), and the modulus `pq` leaves at most `9Λ²|S|²/|Q|²` colliding
  pairs in each set `S` (`modulus_spec`).
* There are at least `wPar n U` primes up to `mPar n U` (`wPar_le_card_primesLE`, from the bound
  `2^m ≤ (m + 1) lcm(1, …, m)` of Mathlib).  With that many candidates a set `S` has at most
  `|S|²/(2n)` heavy elements (`card_heavy_modulus_le`, `le_card_primesLE_mPar_sq`).
-/

public section

namespace ThreeSumApsp

namespace ChanHe

open Finset

/-! ## Colliding pairs and heavy elements -/

/-- Two integers are congruent modulo `M` iff they have the same remainder. -/
theorem natCast_dvd_sub_iff_emod_eq (M : ℕ) (x y : ℤ) :
    (M : ℤ) ∣ x - y ↔ x % (M : ℤ) = y % (M : ℤ) :=
  Int.modEq_iff_dvd.symm.trans eq_comm

/-- Each heavy element is the first component of a colliding pair. -/
theorem card_heavy_le_coll (S : Finset ℤ) (M : ℕ) : #(heavy S M) ≤ coll S M := by
  refine (card_le_card fun x hx => ?_).trans (card_image_le (f := Prod.fst))
  obtain ⟨hxS, y, hyS, hne, hd⟩ := mem_filter.mp hx
  exact mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hxS, hyS, hne.symm⟩, hd⟩, rfl⟩

/-- There are at most `|S|²` colliding ordered pairs. -/
theorem coll_le_sq (S : Finset ℤ) (M : ℕ) : coll S M ≤ #S ^ 2 :=
  calc coll S M ≤ #S.offDiag := card_filter_le _ _
    _ = #S * #S - #S := offDiag_card S
    _ ≤ #S ^ 2 := by rw [sq]; omega

/-- The collision count is determined by the sizes of the buckets: an element collides with the
other members of its bucket. -/
theorem coll_eq_sum (S : Finset ℤ) (M : ℕ) :
    coll S M = ∑ x ∈ S, (#(bucket S M (x % (M : ℤ))) - 1) := by
  have hfiber : ∀ x ∈ S,
      #(bucket S M (x % (M : ℤ))) - 1 = #{y ∈ S | x ≠ y ∧ (M : ℤ) ∣ x - y} := by
    intro x hx
    rw [← card_erase_of_mem (show x ∈ bucket S M (x % (M : ℤ)) from mem_filter.mpr ⟨hx, rfl⟩)]
    congr 1
    ext y
    simp only [bucket, mem_filter, mem_erase, natCast_dvd_sub_iff_emod_eq, ne_comm (a := x),
      eq_comm (a := x % _)]
    tauto
  have hpairs : {p ∈ S.offDiag | (M : ℤ) ∣ p.1 - p.2} =
      {p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ (M : ℤ) ∣ p.1 - p.2} := by
    ext p
    simp only [mem_filter, mem_offDiag, mem_product, and_assoc]
  rw [sum_congr rfl hfiber, coll, hpairs, card_filter, sum_product]
  simp only [card_filter]

/-- `Lam U` is at least 1. -/
private theorem Lam_pos (U : ℕ) : 1 ≤ Lam U := Nat.succ_pos _

/-- A nonzero integer of absolute value at most `2U` is divisible by at most `Lam U` primes,
because their product divides it. -/
private theorem card_prime_divisors_le {Q : Finset ℕ} (hP : ∀ p ∈ Q, p.Prime) {U : ℕ} {d : ℤ}
    (hd : d ≠ 0) (hb : |d| ≤ 2 * (U : ℤ)) : #{p ∈ Q | ((p : ℕ) : ℤ) ∣ d} ≤ Lam U := by
  set T := {p ∈ Q | ((p : ℕ) : ℤ) ∣ d}
  have hprime : ∀ p ∈ T, p.Prime := fun p hp => hP p (mem_filter.mp hp).1
  have hsub : T ⊆ d.natAbs.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
    ⟨hprime p hp, Int.natCast_dvd.mp (mem_filter.mp hp).2, Int.natAbs_ne_zero.mpr hd⟩
  have hpow : 2 ^ #T ≤ 2 * U :=
    calc 2 ^ #T ≤ ∏ p ∈ T, p := pow_card_le_prod _ _ _ fun p hp => (hprime p hp).two_le
      _ ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd)
          ((prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _))
      _ ≤ 2 * U := by have := abs_le.mp hb; omega
  exact (Nat.le_log_of_pow_le (by norm_num) hpow).trans (Nat.le_succ _)

/-- Double counting.  Summed over the candidates `q ∈ Q`, the pairs that collide modulo `M₀ q`
number at most `Lam U` times those that collide modulo `M₀`: such a pair collides modulo `M₀`, and
`q` divides its difference.  Coprimality of `q` and `M₀` is not used, so the two primes of a modulus
are allowed to coincide. -/
theorem sum_coll_mul_le {Q : Finset ℕ} (hP : ∀ p ∈ Q, p.Prime) {U : ℕ} {S : Finset ℤ}
    (hS : Bdd U S) (M₀ : ℕ) : ∑ q ∈ Q, coll S (M₀ * q) ≤ Lam U * coll S M₀ := by
  set C := {xy ∈ S.offDiag | (M₀ : ℤ) ∣ xy.1 - xy.2}
  calc ∑ q ∈ Q, coll S (M₀ * q)
      ≤ ∑ q ∈ Q, #{xy ∈ C | (q : ℤ) ∣ xy.1 - xy.2} := by
        refine sum_le_sum fun q _ => card_le_card fun xy h => ?_
        obtain ⟨hxy, hd⟩ := mem_filter.mp h
        rw [Nat.cast_mul] at hd
        exact mem_filter.mpr
          ⟨mem_filter.mpr ⟨hxy, dvd_of_mul_right_dvd hd⟩, dvd_of_mul_left_dvd hd⟩
    _ = ∑ xy ∈ C, #{q ∈ Q | ((q : ℕ) : ℤ) ∣ xy.1 - xy.2} :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _xy ∈ C, Lam U := by
        refine sum_le_sum fun xy h => ?_
        obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp (mem_filter.mp h).1
        exact card_prime_divisors_le hP (sub_ne_zero.mpr hne)
          ((abs_sub _ _).trans (by linarith [hS _ hx, hS _ hy]))
    _ = Lam U * coll S M₀ := by rw [sum_const, smul_eq_mul, mul_comm, coll]

/-! ## The two searches succeed -/

section searches

variable {Q : Finset ℕ} {U : ℕ} {S₁ S₂ S₃ : Finset ℤ}

/-- On a nonempty set, `pick` returns a member. -/
private theorem pick_mem {T : Finset ℕ} (h : T.Nonempty) : pick T ∈ T := by
  rw [pick, dif_pos h]
  exact T.min'_mem h

/-- Some candidate `q` is good for the three sets at once: in each of them at most the fraction
`3Λ/|Q|` of the pairs that collide modulo `M₀` still collide modulo `M₀ q`. -/
private theorem exists_prime_coll_le (hQ : Q.Nonempty) (hP : ∀ p ∈ Q, p.Prime) (h₁ : Bdd U S₁)
    (h₂ : Bdd U S₂) (h₃ : Bdd U S₃) (M₀ : ℕ) :
    ∃ q ∈ Q, coll S₁ (M₀ * q) * #Q ≤ 3 * Lam U * coll S₁ M₀ ∧
      coll S₂ (M₀ * q) * #Q ≤ 3 * Lam U * coll S₂ M₀ ∧
      coll S₃ (M₀ * q) * #Q ≤ 3 * Lam U * coll S₃ M₀ := by
  obtain ⟨q, hq, hgood⟩ :=
    Finset.exists_forall_mul_card_le_mul_sum hQ 3 fun i q => coll (![S₁, S₂, S₃] i) (M₀ * q)
  have havg : ∀ {S : Finset ℤ}, Bdd U S →
      3 * ∑ q' ∈ Q, coll S (M₀ * q') ≤ 3 * Lam U * coll S M₀ := fun hS => by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (sum_coll_mul_le hP hS M₀)
  exact ⟨q, hq, (hgood 0).trans (havg h₁), (hgood 1).trans (havg h₂), (hgood 2).trans (havg h₃)⟩

/-- The first search succeeds: `firstP` lies in `Q` and passes its three tests. -/
theorem firstP_spec (hQ : Q.Nonempty) (hP : ∀ p ∈ Q, p.Prime) (h₁ : Bdd U S₁) (h₂ : Bdd U S₂)
    (h₃ : Bdd U S₃) :
    firstP Q (Lam U) S₁ S₂ S₃ ∈ {p ∈ Q | coll S₁ p * #Q ≤ 3 * Lam U * #S₁ ^ 2 ∧
      coll S₂ p * #Q ≤ 3 * Lam U * #S₂ ^ 2 ∧ coll S₃ p * #Q ≤ 3 * Lam U * #S₃ ^ 2} := by
  obtain ⟨p, hp, c₁, c₂, c₃⟩ := exists_prime_coll_le hQ hP h₁ h₂ h₃ 1
  rw [one_mul] at c₁ c₂ c₃
  have hall : ∀ S : Finset ℤ, 3 * Lam U * coll S 1 ≤ 3 * Lam U * #S ^ 2 :=
    fun S => Nat.mul_le_mul_left _ (coll_le_sq S 1)
  exact pick_mem
    ⟨p, mem_filter.mpr ⟨hp, c₁.trans (hall S₁), c₂.trans (hall S₂), c₃.trans (hall S₃)⟩⟩

/-- The second search succeeds, for any first factor `p`. -/
theorem secondP_spec (hQ : Q.Nonempty) (hP : ∀ p ∈ Q, p.Prime) (h₁ : Bdd U S₁) (h₂ : Bdd U S₂)
    (h₃ : Bdd U S₃) (p : ℕ) :
    secondP Q (Lam U) S₁ S₂ S₃ p ∈ {q ∈ Q | coll S₁ (p * q) * #Q ≤ 3 * Lam U * coll S₁ p ∧
      coll S₂ (p * q) * #Q ≤ 3 * Lam U * coll S₂ p ∧
      coll S₃ (p * q) * #Q ≤ 3 * Lam U * coll S₃ p} := by
  obtain ⟨q, hq, hc⟩ := exists_prime_coll_le hQ hP h₁ h₂ h₃ p
  exact pick_mem ⟨q, mem_filter.mpr ⟨hq, hc⟩⟩

/-- Both searches succeed, and the modulus leaves at most `9Λ²|S|²/|Q|²` colliding pairs in each of
the three sets.  (A search that fails returns 1, which is not in `Q`.) -/
theorem modulus_spec (hQ : Q.Nonempty) (hP : ∀ p ∈ Q, p.Prime) (h₁ : Bdd U S₁) (h₂ : Bdd U S₂)
    (h₃ : Bdd U S₃) :
    firstP Q (Lam U) S₁ S₂ S₃ ∈ Q ∧ secondP Q (Lam U) S₁ S₂ S₃ (firstP Q (Lam U) S₁ S₂ S₃) ∈ Q ∧
    ∀ S ∈ [S₁, S₂, S₃], coll S (modulus Q (Lam U) S₁ S₂ S₃) * #Q ^ 2 ≤ 9 * Lam U ^ 2 * #S ^ 2 := by
  obtain ⟨hp, p₁, p₂, p₃⟩ := mem_filter.mp (firstP_spec hQ hP h₁ h₂ h₃)
  obtain ⟨hq, q₁, q₂, q₃⟩ :=
    mem_filter.mp (secondP_spec hQ hP h₁ h₂ h₃ (firstP Q (Lam U) S₁ S₂ S₃))
  -- the two tests multiply: `c` counts collisions modulo `pq`, `c'` modulo `p`, and `s = |S|`
  have hmul : ∀ {c c' s : ℕ}, c' * #Q ≤ 3 * Lam U * s ^ 2 → c * #Q ≤ 3 * Lam U * c' →
      c * #Q ^ 2 ≤ 9 * Lam U ^ 2 * s ^ 2 := fun {c c' s} hfirst hsecond =>
    calc c * #Q ^ 2 = c * #Q * #Q := by ring
      _ ≤ 3 * Lam U * c' * #Q := Nat.mul_le_mul_right _ hsecond
      _ = 3 * Lam U * (c' * #Q) := by ring
      _ ≤ 3 * Lam U * (3 * Lam U * s ^ 2) := Nat.mul_le_mul_left _ hfirst
      _ = 9 * Lam U ^ 2 * s ^ 2 := by ring
  refine ⟨hp, hq, fun S hS => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl
  · exact hmul p₁ q₁
  · exact hmul p₂ q₂
  · exact hmul p₃ q₃

/-- The modulus lies between 1 and `m²` when all primes in `Q` are at most `m`. -/
theorem modulus_bounds (hQ : Q.Nonempty) (hP : ∀ p ∈ Q, p.Prime) {m : ℕ} (hm : ∀ p ∈ Q, p ≤ m)
    (h₁ : Bdd U S₁) (h₂ : Bdd U S₂) (h₃ : Bdd U S₃) :
    1 ≤ modulus Q (Lam U) S₁ S₂ S₃ ∧ modulus Q (Lam U) S₁ S₂ S₃ ≤ m ^ 2 := by
  obtain ⟨hp, hq, -⟩ := modulus_spec hQ hP h₁ h₂ h₃
  exact ⟨Nat.mul_pos (hP _ hp).pos (hP _ hq).pos, sq m ▸ Nat.mul_le_mul (hm _ hp) (hm _ hq)⟩

/-- The hypothesis of `card_heavy_modulus_le` on the number of candidates implies that there is
one. -/
theorem nonempty_of_le_card_sq {n : ℕ} (hbig : 18 * Lam U ^ 2 * n ≤ #Q ^ 2) (hn : 1 ≤ n) :
    Q.Nonempty := by
  have hpos : 0 < 18 * Lam U ^ 2 * n := by have := Lam_pos U; positivity
  exact card_pos.mp ((pow_pos_iff two_ne_zero).mp (hpos.trans_le hbig))

/-- With at least `√(18n) Λ` primes to choose from, each of the three sets `S` has at most
`|S|²/(2n)` heavy elements.  This is why the sizes of the sets fall doubly exponentially along the
recursion. -/
theorem card_heavy_modulus_le (hP : ∀ p ∈ Q, p.Prime) {n : ℕ}
    (hbig : 18 * Lam U ^ 2 * n ≤ #Q ^ 2) (hn : 1 ≤ n) (h₁ : Bdd U S₁) (h₂ : Bdd U S₂)
    (h₃ : Bdd U S₃) :
    ∀ S ∈ [S₁, S₂, S₃], 2 * n * #(heavy S (modulus Q (Lam U) S₁ S₂ S₃)) ≤ #S ^ 2 := by
  intro S hS
  obtain ⟨-, -, hcoll⟩ := modulus_spec (nonempty_of_le_card_sq hbig hn) hP h₁ h₂ h₃
  set M := modulus Q (Lam U) S₁ S₂ S₃
  have hΛ : 0 < 9 * Lam U ^ 2 := by have := Lam_pos U; positivity
  refine Nat.le_of_mul_le_mul_left ?_ hΛ
  calc 9 * Lam U ^ 2 * (2 * n * #(heavy S M))
      ≤ 9 * Lam U ^ 2 * (2 * n * coll S M) := by gcongr; exact card_heavy_le_coll S M
    _ = coll S M * (18 * Lam U ^ 2 * n) := by ring
    _ ≤ coll S M * #Q ^ 2 := Nat.mul_le_mul_left _ hbig
    _ ≤ 9 * Lam U ^ 2 * #S ^ 2 := hcoll S hS

end searches

/-! ## Enough primes -/

/-- There are at least `wPar n U` primes up to `mPar n U`. -/
theorem wPar_le_card_primesLE (n U : ℕ) : wPar n U ≤ #(Nat.primesLE (mPar n U)) :=
  Nat.le_card_primesLE_mul_log _

/-- The primes up to `mPar n U` are enough for `card_heavy_modulus_le`. -/
theorem le_card_primesLE_mPar_sq (n U : ℕ) : 18 * Lam U ^ 2 * n ≤ #(Nat.primesLE (mPar n U)) ^ 2 :=
  calc 18 * Lam U ^ 2 * n ≤ 25 * Lam U ^ 2 * ((Nat.sqrt n + 1) * (Nat.sqrt n + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.lt_succ_sqrt n).le
    _ = wPar n U ^ 2 := by unfold wPar; ring
    _ ≤ #(Nat.primesLE (mPar n U)) ^ 2 := Nat.pow_le_pow_left (wPar_le_card_primesLE n U) 2

end ChanHe

end ThreeSumApsp

end
end

section

/-!
# Theorem 21(a), the reduction of Chan and He: one node, and the recursion for three sets

This file proves that the reduction for three sets, `reduction n U`, is correct and makes
polylogarithmically many instances.  It follows the proof of [CH20, Theorem 5.1], one of the
reductions behind Theorem 21(a).  A node of the recursion tree consists of three sets and a
modulus `M`.

* One node.  The elements that are alone in their residue class modulo `M` are called light.  The
  first two arrays hold each light element of the first two sets at the index of its remainder.  The
  third array holds `-c`, for each light element `c` of the third set, at the remainder of `-c` and
  once more `M` cells further on.  All other cells hold padding.  Padding is too large to take part
  in a solution, and `a + b + c = 0` makes the remainders of `a` and `b` add up to that of `-c`, or
  to that plus `M`.  So the Convolution-3SUM instance of the node has a solution iff the light
  elements of the three sets have a 3SUM solution (`node_correct`).
* The recursion.  A 3SUM solution consists of three light elements, or one of its elements is heavy
  (`hasSol_split`).  The three children of a node replace one set each by its heavy elements.
* The depth.  A set that has been replaced `j` times has at most `n / d_j` elements, where `d₀ = 1`
  and `d_{j+1} = 2 d_j²` (`Replaced.heavy`).  Since `d_j > n` for `j = height n` (`lt_dSeq_height`),
  it is then empty (`Replaced.eq_empty`), so no node lies below the `fuel n` levels of the tree that
  are built.  This gives `nodes_correct`, by induction on the number of levels, and
  `reduction_correct`, whose hypotheses on the three sets are collected in `Admissible`.
* The size.  A ternary tree with `fuel n` levels has at most `3 ^ fuel n ≤ (2⌊log₂ n⌋ + 2)⁵` nodes
  (`length_reduction_le`).  The entries of the arrays are bounded in `abs_arrXY_le` and
  `abs_arrZ_le`, and the count for the searches of one node in `scan_node_le`.
-/

@[expose] public section

namespace ThreeSumApsp

namespace ChanHe

open Finset

/-! ## Light elements and the cells of the arrays -/

section cells

variable {S : Finset ℤ} {M U : ℕ}

/-- The elements of `S` that are alone in their residue class modulo `M`.  They play the role of
the good elements of [CH20]. -/
def light (S : Finset ℤ) (M : ℕ) : Finset ℤ := S \ heavy S M

/-- An element is light iff it collides with no other element. -/
private theorem mem_light {x : ℤ} : x ∈ light S M ↔ x ∈ S ∧ ∀ y ∈ S, y ≠ x → ¬ (M : ℤ) ∣ x - y := by
  simp only [light, heavy, mem_sdiff, mem_filter, not_and, not_exists]
  exact and_congr_right fun h => ⟨fun g => g h, fun g _ => g⟩

/-- Light elements are elements. -/
theorem light_subset (S : Finset ℤ) (M : ℕ) : light S M ⊆ S := sdiff_subset

/-- Heavy elements are elements. -/
theorem heavy_subset (S : Finset ℤ) (M : ℕ) : heavy S M ⊆ S := filter_subset _ _

/-- A subset of a bounded set is bounded. -/
theorem Bdd.mono {S T : Finset ℤ} (h : Bdd U S) (hT : T ⊆ S) : Bdd U T := fun x hx => h x (hT hx)

/-- The bucket of a light element contains nothing else. -/
private theorem bucket_of_light {x : ℤ} (hx : x ∈ light S M) : bucket S M (x % (M : ℤ)) = {x} := by
  obtain ⟨hxS, halone⟩ := mem_light.mp hx
  refine eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hxS, rfl⟩, fun y hy => ?_⟩
  obtain ⟨hyS, hmod⟩ := mem_filter.mp hy
  by_contra hne
  exact halone y hyS hne ((natCast_dvd_sub_iff_emod_eq M x y).mpr hmod.symm)

/-- A light element sits in the cell of its remainder. -/
private theorem arr_of_light {x : ℤ} (hx : x ∈ light S M) (pd : ℤ) {i : ℕ}
    (hi : (i : ℤ) = x % (M : ℤ)) : arr S M pd i = x := by
  rw [arr, hi, bucket_of_light hx, card_singleton, if_pos rfl, sum_singleton]

/-- A cell of the array holds a light element or padding. -/
private theorem arr_mem_light_or_eq (S : Finset ℤ) (M : ℕ) (pd : ℤ) (i : ℕ) :
    arr S M pd i ∈ light S M ∨ arr S M pd i = pd := by
  unfold arr
  split_ifs with h
  · left
    obtain ⟨x, hx⟩ := card_eq_one.mp h
    have hmem : ∀ y, y ∈ bucket S M i ↔ y = x := fun y => by rw [hx, mem_singleton]
    obtain ⟨hxS, hxi⟩ := mem_filter.mp ((hmem x).mpr rfl)
    rw [hx, sum_singleton]
    refine mem_light.mpr ⟨hxS, fun y hy hne hd => hne ((hmem y).mp (mem_filter.mpr ⟨hy, ?_⟩))⟩
    rw [← hxi]
    exact ((natCast_dvd_sub_iff_emod_eq M x y).mp hd).symm
  · exact .inr rfl

/-- Negation preserves lightness. -/
private theorem neg_mem_light_neg (S : Finset ℤ) (M : ℕ) (c : ℤ) :
    -c ∈ light (S.image fun c => -c) M ↔ c ∈ light S M := by
  simp only [mem_light, mem_image, neg_inj, exists_eq_right, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ne_eq, ← neg_sub', dvd_neg]

/-- A cell of the first or second array holds a light element or `pad U`. -/
private theorem arrXY_cases (M : ℕ) (h : Bdd U S) (i : ℕ) :
    (arrXY S M U i ∈ light S M ∧ |arrXY S M U i| ≤ U) ∨ arrXY S M U i = pad U :=
  (arr_mem_light_or_eq S M (pad U) i).imp_left fun hx => ⟨hx, h _ (light_subset S M hx)⟩

/-- A cell of the third array holds `-c` for a light element `c`, or `-pad U`. -/
private theorem arrZ_cases (M : ℕ) (h : Bdd U S) (k : ℕ) :
    (∃ c ∈ light S M, |c| ≤ U ∧ arrZ S M U k = -c) ∨ arrZ S M U k = -pad U := by
  unfold arrZ
  split_ifs with hk
  · refine (arr_mem_light_or_eq (S.image fun c => -c) M (-pad U) (k % M)).imp_left fun hx => ?_
    rw [← neg_neg (arr _ _ _ _), neg_mem_light_neg] at hx
    exact ⟨_, hx, h _ (light_subset S M hx), (neg_neg _).symm⟩
  · exact .inr rfl

/-- For a light element `c`, the third array holds `-c` in the two cells below `2M` whose index is
congruent to `-c`. -/
private theorem arrZ_of_light {c : ℤ} (hc : c ∈ light S M) (U : ℕ) {k : ℕ} (hk : k < 2 * M)
    (hkc : ((k % M : ℕ) : ℤ) = -c % (M : ℤ)) : arrZ S M U k = -c := by
  rw [arrZ, if_pos hk]
  exact arr_of_light ((neg_mem_light_neg S M c).mpr hc) _ hkc

/-- The padding value has absolute value `2U + 1`. -/
private theorem abs_pad (U : ℕ) : |pad U| = 2 * (U : ℤ) + 1 :=
  abs_of_nonneg (by unfold pad; positivity)

/-- The entries of the array made from the first or the second set of a node have absolute value at
most `2U + 1`. -/
theorem abs_arrXY_le (M : ℕ) (h : Bdd U S) (i : ℕ) : |arrXY S M U i| ≤ 2 * (U : ℤ) + 1 := by
  rcases arrXY_cases M h i with ⟨-, hb⟩ | he
  · exact hb.trans (by omega)
  · rw [he, abs_pad]

/-- The entries of the third array of a node have absolute value at most `2U + 1`. -/
theorem abs_arrZ_le (M : ℕ) (h : Bdd U S) (k : ℕ) : |arrZ S M U k| ≤ 2 * (U : ℤ) + 1 := by
  rcases arrZ_cases M h k with ⟨c, -, hb, he⟩ | he
  · rw [he, abs_neg]
    exact hb.trans (by omega)
  · rw [he, abs_neg, abs_pad]

end cells

/-! ## One node -/

/-- **Correctness of one node.**  Its Convolution-3SUM instance, read at any length `N ≥ 2M`, has a
solution iff the light elements of the three sets have a 3SUM solution. -/
theorem node_correct {U M N : ℕ} (hM : 1 ≤ M) (hN : 2 * M ≤ N) {S₁ S₂ S₃ : Finset ℤ}
    (h₁ : Bdd U S₁) (h₂ : Bdd U S₂) (h₃ : Bdd U S₃) :
    ConvSol N (arrXY S₁ M U) (arrXY S₂ M U) (arrZ S₃ M U) ↔
      HasSol (light S₁ M) (light S₂ M) (light S₃ M) := by
  constructor
  · rintro ⟨i, j, -, heq⟩
    rcases arrXY_cases M h₁ i with ⟨ha, ha'⟩ | ha <;>
      rcases arrXY_cases M h₂ j with ⟨hb, hb'⟩ | hb <;>
      rcases arrZ_cases M h₃ (i + j) with ⟨c, hc, hc', hz⟩ | hz
    · exact ⟨_, ha, _, hb, c, hc, by rw [heq, hz]; ring⟩
    -- in all other cases a cell holds `±(2U + 1)`, which the other two cells cannot balance
    all_goals
      simp only [pad, abs_le] at *
      omega
  · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    have hM0 : (M : ℤ) ≠ 0 := by omega
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg a hM0)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg b hM0)
    have hiM := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < M)
    have hjM := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < M)
    have hij : (((i + j) % M : ℕ) : ℤ) = -c % (M : ℤ) := by
      push_cast
      rw [← hi, ← hj, ← Int.add_emod]
      congr 1
      omega
    refine ⟨i, j, by omega, ?_⟩
    rw [arrXY, arr_of_light ha _ hi.symm, arrXY, arr_of_light hb _ hj.symm,
      arrZ_of_light hc U (by omega) hij]
    omega

/-! ## The sizes of the sets along the recursion -/

/-- The sequence `d₀ = 1`, `d_{j+1} = 2 d_j²` of [CH20], in closed form. -/
def dSeq (j : ℕ) : ℕ := 2 ^ (2 ^ j - 1)

/-- The recurrence `d_{j+1} = 2 d_j²`. -/
private theorem dSeq_succ (j : ℕ) : dSeq (j + 1) = 2 * dSeq j ^ 2 := by
  have hexp : 2 ^ (j + 1) - 1 = 1 + (2 ^ j - 1) * 2 := by
    have := Nat.one_le_two_pow (n := j)
    rw [pow_succ]
    omega
  rw [dSeq, dSeq, hexp, pow_add, pow_mul, pow_one]

/-- The sequence `dSeq` is nondecreasing. -/
private theorem dSeq_mono {i j : ℕ} (h : i ≤ j) : dSeq i ≤ dSeq j :=
  Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) h) 1)

/-- `d_h > n` at `h = height n`. -/
private theorem lt_dSeq_height (n : ℕ) : n < dSeq (height n) := by
  have hclog : Nat.log 2 n + 2 ≤ 2 ^ height n := Nat.le_pow_clog (by norm_num) _
  calc n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    _ ≤ dSeq (height n) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `height n` is at least 1, so the subtraction in `fuel` does not truncate. -/
theorem height_pos (n : ℕ) : 1 ≤ height n :=
  Nat.clog_pos (b := 2) (n := Nat.log 2 n + 2) (by norm_num) (by omega)

/-- `2^(height n) ≤ 2⌊log₂ n⌋ + 2`. -/
private theorem two_pow_height_le (n : ℕ) : 2 ^ height n ≤ 2 * Nat.log 2 n + 2 := by
  have hlt : 2 ^ (height n - 1) < Nat.log 2 n + 2 :=
    Nat.pow_pred_clog_lt_self (b := 2) (x := Nat.log 2 n + 2) (by norm_num) (by omega)
  rw [← Nat.sub_add_cancel (height_pos n), pow_succ]
  omega

/-- What is known about a set `T` that has been replaced `j` times by its heavy elements: its
elements have absolute value at most `U`, and there are at most `n / d_j` of them. -/
structure Replaced (n U j : ℕ) (T : Finset ℤ) : Prop where
  /-- The elements have absolute value at most `U`. -/
  bdd : Bdd U T
  /-- There are at most `n / d_j` elements. -/
  card : #T * dSeq j ≤ n

namespace Replaced

variable {n U j : ℕ} {T : Finset ℤ}

/-- At the root no set has been replaced. -/
theorem zero (hb : Bdd U T) (hc : #T ≤ n) : Replaced n U 0 T :=
  ⟨hb, by rwa [dSeq, pow_zero, Nat.sub_self, pow_zero, mul_one]⟩

/-- One more replacement: if at most `|T|²/(2n)` elements of `T` are heavy, then these are at most
`n / d_{j+1}`. -/
theorem heavy (h : Replaced n U j T) (hn : 1 ≤ n) {M : ℕ}
    (hM : 2 * n * #(ChanHe.heavy T M) ≤ #T ^ 2) : Replaced n U (j + 1) (ChanHe.heavy T M) := by
  refine ⟨h.bdd.mono (heavy_subset T M), Nat.le_of_mul_le_mul_left ?_ hn⟩
  calc n * (#(ChanHe.heavy T M) * dSeq (j + 1))
      = 2 * n * #(ChanHe.heavy T M) * dSeq j ^ 2 := by rw [dSeq_succ]; ring
    _ ≤ #T ^ 2 * dSeq j ^ 2 := Nat.mul_le_mul_right _ hM
    _ = #T * dSeq j * (#T * dSeq j) := by ring
    _ ≤ n * n := Nat.mul_le_mul h.card h.card

/-- After `height n` replacements a set is empty. -/
theorem eq_empty (h : Replaced n U j T) (hj : height n ≤ j) : T = ∅ := by
  by_contra hne
  have hcard : 1 ≤ #T := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  -- `n < d_{height n} ≤ d_j ≤ |T| d_j ≤ n`
  have := lt_dSeq_height n
  have := dSeq_mono hj
  have := Nat.mul_le_mul_right (dSeq j) hcard
  have := h.card
  omega

end Replaced

/-- After `3 (height n) - 2` replacements in all, one of the three sets is empty. -/
private theorem exists_eq_empty {n U j₁ j₂ j₃ : ℕ} {T₁ T₂ T₃ : Finset ℤ} (r₁ : Replaced n U j₁ T₁)
    (r₂ : Replaced n U j₂ T₂) (r₃ : Replaced n U j₃ T₃) (hj : 3 * height n - 2 ≤ j₁ + j₂ + j₃) :
    T₁ = ∅ ∨ T₂ = ∅ ∨ T₃ = ∅ := by
  have := height_pos n
  rcases (by omega : height n ≤ j₁ ∨ height n ≤ j₂ ∨ height n ≤ j₃) with h | h | h
  · exact .inl (r₁.eq_empty h)
  · exact .inr (.inl (r₂.eq_empty h))
  · exact .inr (.inr (r₃.eq_empty h))

/-! ## The recursion tree -/

/-- A solution stays a solution when the sets grow. -/
theorem HasSol.mono {S₁ S₂ S₃ T₁ T₂ T₃ : Finset ℤ} (h : HasSol S₁ S₂ S₃) (h₁ : S₁ ⊆ T₁)
    (h₂ : S₂ ⊆ T₂) (h₃ : S₃ ⊆ T₃) : HasSol T₁ T₂ T₃ :=
  let ⟨a, ha, b, hb, c, hc, hs⟩ := h
  ⟨a, h₁ ha, b, h₂ hb, c, h₃ hc, hs⟩

/-- If one of the three sets is empty there is no solution. -/
private theorem not_hasSol_of_empty {S₁ S₂ S₃ : Finset ℤ} (h : S₁ = ∅ ∨ S₂ = ∅ ∨ S₃ = ∅) :
    ¬ HasSol S₁ S₂ S₃ := by
  rintro ⟨a, ha, b, hb, c, hc, -⟩
  rcases h with rfl | rfl | rfl <;> simp_all

/-- A solution consists of three light elements, or it contains a heavy one.  The brackets are those
of the list of the children in `nodes`. -/
theorem hasSol_split (S₁ S₂ S₃ : Finset ℤ) (M : ℕ) :
    HasSol S₁ S₂ S₃ ↔ HasSol (light S₁ M) (light S₂ M) (light S₃ M) ∨
      (HasSol (heavy S₁ M) S₂ S₃ ∨ HasSol S₁ (heavy S₂ M) S₃) ∨ HasSol S₁ S₂ (heavy S₃ M) := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hs⟩
    by_contra hno
    simp only [not_or] at hno
    obtain ⟨hlight, ⟨hheavy₁, hheavy₂⟩, hheavy₃⟩ := hno
    exact hlight ⟨a, mem_sdiff.mpr ⟨ha, fun h => hheavy₁ ⟨a, h, b, hb, c, hc, hs⟩⟩,
      b, mem_sdiff.mpr ⟨hb, fun h => hheavy₂ ⟨a, ha, b, h, c, hc, hs⟩⟩,
      c, mem_sdiff.mpr ⟨hc, fun h => hheavy₃ ⟨a, ha, b, hb, c, h, hs⟩⟩, hs⟩
  · rintro (h | (h | h) | h)
    · exact h.mono (light_subset _ _) (light_subset _ _) (light_subset _ _)
    · exact h.mono (heavy_subset _ _) Subset.rfl Subset.rfl
    · exact h.mono Subset.rfl (heavy_subset _ _) Subset.rfl
    · exact h.mono Subset.rfl Subset.rfl (heavy_subset _ _)

/-- The first `f` levels of the tree have at most `(3^f - 1)/2` nodes. -/
theorem length_nodes_le (Q : Finset ℕ) (Λ f : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    2 * (nodes Q Λ f S₁ S₂ S₃).length + 1 ≤ 3 ^ f := by
  induction f generalizing S₁ S₂ S₃ with
  | zero => simp [nodes]
  | succ f ih =>
    unfold nodes
    split_ifs with h
    · exact Nat.one_le_pow _ _ (by norm_num)
    · simp only [List.length_cons, List.length_append]
      have := ih (heavy S₁ (modulus Q Λ S₁ S₂ S₃)) S₂ S₃
      have := ih S₁ (heavy S₂ (modulus Q Λ S₁ S₂ S₃)) S₃
      have := ih S₁ S₂ (heavy S₃ (modulus Q Λ S₁ S₂ S₃))
      rw [pow_succ]
      omega

/-- The sets of a node are subsets of the sets at the root. -/
theorem nodes_subset (Q : Finset ℕ) (Λ f : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    ∀ ν ∈ nodes Q Λ f S₁ S₂ S₃, ν.S₁ ⊆ S₁ ∧ ν.S₂ ⊆ S₂ ∧ ν.S₃ ⊆ S₃ := by
  induction f generalizing S₁ S₂ S₃ with
  | zero => simp [nodes]
  | succ f ih =>
    intro ν hν
    unfold nodes at hν
    split_ifs at hν with he
    · simp at hν
    · simp only [List.mem_cons, List.mem_append] at hν
      rcases hν with rfl | (hν | hν) | hν
      · exact ⟨Subset.rfl, Subset.rfl, Subset.rfl⟩
      · obtain ⟨s₁, s₂, s₃⟩ := ih _ _ _ ν hν
        exact ⟨s₁.trans (heavy_subset _ _), s₂, s₃⟩
      · obtain ⟨s₁, s₂, s₃⟩ := ih _ _ _ ν hν
        exact ⟨s₁, s₂.trans (heavy_subset _ _), s₃⟩
      · obtain ⟨s₁, s₂, s₃⟩ := ih _ _ _ ν hν
        exact ⟨s₁, s₂, s₃.trans (heavy_subset _ _)⟩

/-- The hypotheses on the set `Q` of candidates for the two searches: primes, all at most `m`, and
enough of them for `card_heavy_modulus_le`. -/
structure Candidates (n U m : ℕ) (Q : Finset ℕ) : Prop where
  /-- The candidates are primes. -/
  prime : ∀ p ∈ Q, p.Prime
  /-- The candidates are at most `m`. -/
  le : ∀ p ∈ Q, p ≤ m
  /-- There are at least `√(18n) Λ` candidates. -/
  card : 18 * Lam U ^ 2 * n ≤ #Q ^ 2

/-- The primes up to `mPar n U`, among which `reduction n U` searches, meet the hypotheses. -/
private theorem candidates_primesLE (n U : ℕ) :
    Candidates n U (mPar n U) (Nat.primesLE (mPar n U)) :=
  ⟨fun _ => Nat.prime_of_mem_primesLE, fun _ => Nat.le_of_mem_primesLE,
    le_card_primesLE_mPar_sq n U⟩

/-- The induction behind `reduction_correct`.  If the `i`-th set has been replaced `j_i` times, then
`f` levels of the tree are enough as soon as `f + j₁ + j₂ + j₃ ≥ 3 (height n) - 2`. -/
theorem nodes_correct {n U N m : ℕ} (hn : 1 ≤ n) {Q : Finset ℕ} (hQ : Candidates n U m Q)
    (hN : 2 * m ^ 2 ≤ N) (f : ℕ) {T₁ T₂ T₃ : Finset ℤ} {j₁ j₂ j₃ : ℕ} (r₁ : Replaced n U j₁ T₁)
    (r₂ : Replaced n U j₂ T₂) (r₃ : Replaced n U j₃ T₃)
    (hf : 3 * height n - 2 ≤ f + j₁ + j₂ + j₃) :
    HasSol T₁ T₂ T₃ ↔ ∃ ν ∈ nodes Q (Lam U) f T₁ T₂ T₃, ν.Conv U N := by
  induction f generalizing T₁ T₂ T₃ j₁ j₂ j₃ with
  | zero => simp [nodes, not_hasSol_of_empty (exists_eq_empty r₁ r₂ r₃ (by omega))]
  | succ f ih =>
    unfold nodes
    split_ifs with he
    · simp [not_hasSol_of_empty he]
    obtain ⟨hM1, hMm⟩ := modulus_bounds (nonempty_of_le_card_sq hQ.card hn) hQ.prime hQ.le
      r₁.bdd r₂.bdd r₃.bdd
    have hheavy := card_heavy_modulus_le hQ.prime hQ.card hn r₁.bdd r₂.bdd r₃.bdd
    generalize modulus Q (Lam U) T₁ T₂ T₃ = M at hM1 hMm hheavy ⊢
    -- the node itself treats the light elements, and its three children the heavy ones
    have hnode := node_correct (N := N) hM1 (by omega) r₁.bdd r₂.bdd r₃.bdd
    have hchild₁ := ih (r₁.heavy hn (hheavy T₁ (by simp))) r₂ r₃ (by omega)
    have hchild₂ := ih r₁ (r₂.heavy hn (hheavy T₂ (by simp))) r₃ (by omega)
    have hchild₃ := ih r₁ r₂ (r₃.heavy hn (hheavy T₃ (by simp))) (by omega)
    rw [hasSol_split T₁ T₂ T₃ M, ← hnode, hchild₁, hchild₂, hchild₃]
    simp only [List.mem_cons, List.mem_append, or_and_right, exists_or, exists_eq_left]
    -- `Node.Conv` of the new node is by definition the instance of `node_correct`
    rfl

/-! ## The reduction for three sets -/

/-- The hypotheses on an input of `reduction n U`: each of the three sets has at most `n` elements,
all of absolute value at most `U`. -/
structure Admissible (n U : ℕ) (S₁ S₂ S₃ : Finset ℤ) : Prop where
  /-- The first set has at most `n` elements. -/
  card₁ : #S₁ ≤ n
  /-- The second set has at most `n` elements. -/
  card₂ : #S₂ ≤ n
  /-- The third set has at most `n` elements. -/
  card₃ : #S₃ ≤ n
  /-- The elements of the first set have absolute value at most `U`. -/
  bdd₁ : Bdd U S₁
  /-- The elements of the second set have absolute value at most `U`. -/
  bdd₂ : Bdd U S₂
  /-- The elements of the third set have absolute value at most `U`. -/
  bdd₃ : Bdd U S₃

/-- The sets of a node satisfy the hypotheses that the sets at the root satisfy. -/
theorem Admissible.of_mem {n U : ℕ} {S₁ S₂ S₃ : Finset ℤ} (h : Admissible n U S₁ S₂ S₃) {ν : Node}
    (hν : ν ∈ reduction n U S₁ S₂ S₃) : Admissible n U ν.S₁ ν.S₂ ν.S₃ :=
  let ⟨s₁, s₂, s₃⟩ := nodes_subset _ _ _ _ _ _ ν hν
  ⟨(card_le_card s₁).trans h.card₁, (card_le_card s₂).trans h.card₂,
    (card_le_card s₃).trans h.card₃, h.bdd₁.mono s₁, h.bdd₂.mono s₂, h.bdd₃.mono s₃⟩

/-- **Correctness of the reduction for three sets.**  Let the three sets have at most `n ≥ 1`
elements each, all of absolute value at most `U`, and let `N ≥ 2 * mPar n U ^ 2`.  Then 3SUM has a
solution iff the Convolution-3SUM instance of some node has one at length `N`. -/
theorem reduction_correct {n U N : ℕ} (hn : 1 ≤ n) (hN : 2 * mPar n U ^ 2 ≤ N)
    {S₁ S₂ S₃ : Finset ℤ} (h : Admissible n U S₁ S₂ S₃) :
    HasSol S₁ S₂ S₃ ↔ ∃ ν ∈ reduction n U S₁ S₂ S₃, ν.Conv U N :=
  nodes_correct hn (candidates_primesLE n U) hN (fuel n) (.zero h.bdd₁ h.card₁)
    (.zero h.bdd₂ h.card₂) (.zero h.bdd₃ h.card₃) le_rfl

/-- A ternary tree with `fuel n` levels has polylogarithmically many nodes. -/
theorem three_pow_fuel_le (n : ℕ) : 3 ^ fuel n ≤ (2 * Nat.log 2 n + 2) ^ 5 :=
  calc 3 ^ fuel n ≤ 3 ^ (3 * height n) := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    _ = 27 ^ height n := by rw [pow_mul]; norm_num
    _ ≤ 32 ^ height n := Nat.pow_le_pow_left (by norm_num) _
    _ = (2 ^ height n) ^ 5 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ (2 * Nat.log 2 n + 2) ^ 5 := Nat.pow_le_pow_left (two_pow_height_le n) 5

/-- **The reduction makes at most `(2⌊log₂ n⌋ + 2)⁵` nodes**, and each node is one instance. -/
theorem length_reduction_le (n U : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    (reduction n U S₁ S₂ S₃).length ≤ (2 * Nat.log 2 n + 2) ^ 5 := by
  have := length_nodes_le (Nat.primesLE (mPar n U)) (Lam U) (fuel n) S₁ S₂ S₃
  have := three_pow_fuel_le n
  unfold reduction
  omega

/-- The two searches of a node go through at most `m = mPar n U` primes each, and its three sets
have at most `3n` elements in all.  This bounds a number of pairs (candidate prime, element), not a
running time. -/
theorem scan_node_le {n U : ℕ} {ν : Node} (h : Admissible n U ν.S₁ ν.S₂ ν.S₃) :
    2 * #(Nat.primesLE (mPar n U)) * (#ν.S₁ + #ν.S₂ + #ν.S₃) ≤ 2 * mPar n U * (3 * n) := by
  have := h.card₁
  have := h.card₂
  have := h.card₃
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.card_primesLE_le _)) (by omega)

end ChanHe

end ThreeSumApsp

end
end

section

/-!
# Theorem 21(a), the reduction of Chan and He: from n numbers to one-array Convolution-3SUM

We read the 3SUM of the paper as: three of `n` numbers, at different positions, sum to 0.  Its
Convolution-3SUM has one array (Section 1.2).  The proof of [CH20, Theorem 5.1] is
about three sets and three arrays.  This file passes from the one to the other by elementary
devices, which are not from that proof, and shows that the whole reduction, `instances`, is correct.

* Three distinct values.  The label of a number `x` in `[-U, U]` is `x + U`.  The labels of two
  distinct numbers differ in a binary digit, so splitting the set of values by two binary digits of
  the labels, in all possible ways, separates any three distinct values into three sets
  (`distinct_iff_split`).
* A repeated value.  A solution that repeats a value is `a, a, -2a` or `0, 0, 0`
  (`threeSum_iff_distinct_or_degenerate`), and two further three-set inputs detect these
  (`degenerate_iff`).
* Three arrays in one.  `oneArray` interleaves the three arrays and adds multiples of a large number
  `G`, which cancel only in equations `X i + Y j = Z (i + j)` (`oneArray_correct`).
* The whole reduction.  `IsInput` lists the three-set inputs.  There is a solution iff one of them
  has one (`threeSum_iff_exists_input`), each of them meets the hypotheses of `reduction_correct`
  (`IsInput.admissible`), and the nodes of the reduction are the nodes of their trees
  (`mem_allNodes_iff`).  With `reduction_correct` this gives `instances_correct`.  The number of
  instances, their entries and the count for the searches are bounded in `length_instances_le`,
  `abs_instances_le` and `scanPairs_le`.
-/

@[expose] public section

namespace ThreeSumApsp

namespace ChanHe

open Finset

/-! ## One set instead of three: three distinct values -/

section distinct

variable {U : ℕ} {S : Finset ℤ}

/-- On `[-U, U]` the label of `x` is `x + U`. -/
private theorem lab_cast {x : ℤ} (hx : |x| ≤ (U : ℤ)) : ((lab U x : ℕ) : ℤ) = x + U :=
  Int.toNat_of_nonneg (by have := (abs_le.mp hx).1; omega)

/-- The label of an element of `[-U, U]` has at most `Lam U` binary digits. -/
private theorem lab_lt {x : ℤ} (hx : |x| ≤ (U : ℤ)) : lab U x < 2 ^ Lam U := by
  have := lab_cast hx
  have := (abs_le.mp hx).2
  exact (by omega : lab U x ≤ 2 * U).trans_lt (Nat.lt_pow_succ_log_self (by norm_num) _)

/-- The labels of two different elements of `[-U, U]` differ in one of their `Lam U` lowest binary
digits. -/
private theorem exists_testBit_lab_ne {x y : ℤ} (hx : |x| ≤ (U : ℤ)) (hy : |y| ≤ (U : ℤ))
    (hne : x ≠ y) : ∃ β < Lam U, (lab U x).testBit β ≠ (lab U y).testBit β := by
  have hlab : lab U x ≠ lab U y := fun h => hne (by have := lab_cast hx; have := lab_cast hy; omega)
  obtain ⟨β, hβ⟩ := Nat.exists_testBit_ne_of_ne hlab
  -- from digit `Lam U` on, all digits of both labels are 0
  refine ⟨β, lt_of_not_ge fun hΛ => hβ ?_, hβ⟩
  have hpow := Nat.pow_le_pow_right (n := 2) (by norm_num) hΛ
  rw [Nat.testBit_eq_false_of_lt ((lab_lt hx).trans_le hpow),
    Nat.testBit_eq_false_of_lt ((lab_lt hy).trans_le hpow)]

/-- Let `x + y + z = 0` in `S`.  If the label of `x` differs from those of `y` and `z` in digit `β`,
and `y ≠ z`, then one of the three-set inputs obtained by splitting `S` has a solution. -/
private theorem exists_split_of_testBit (h : Bdd U S) {x y z : ℤ} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) {β : ℕ} (hβ : β < Lam U) (hxy : (lab U y).testBit β = !(lab U x).testBit β)
    (hxz : (lab U z).testBit β = !(lab U x).testBit β) (hyz : y ≠ z) (hs : x + y + z = 0) :
    ∃ β < Lam U, ∃ β' < Lam U, ∃ v : Bool,
      HasSol (splitA U β v S) (splitB U β β' v false S) (splitB U β β' v true S) := by
  obtain ⟨β', hβ', hne⟩ := exists_testBit_lab_ne (h y hy) (h z hz) hyz
  refine ⟨β, hβ, β', hβ', (lab U x).testBit β, x, mem_filter.mpr ⟨hx, rfl⟩, ?_⟩
  cases hyβ' : (lab U y).testBit β'
  · exact ⟨y, mem_filter.mpr ⟨hy, hxy, hyβ'⟩,
      z, mem_filter.mpr ⟨hz, hxz, by simpa [hyβ'] using hne.symm⟩, hs⟩
  · exact ⟨z, mem_filter.mpr ⟨hz, hxz, by simpa [hyβ'] using hne.symm⟩,
      y, mem_filter.mpr ⟨hy, hxy, hyβ'⟩, by omega⟩

/-- A set has three distinct elements with sum 0 iff one of the `2 (Lam U)²` three-set inputs,
obtained by splitting it by two binary digits, has a solution.  This step is not from [CH20]. -/
theorem distinct_iff_split (h : Bdd U S) :
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a + b + c = 0) ↔
      ∃ β < Lam U, ∃ β' < Lam U, ∃ v : Bool,
        HasSol (splitA U β v S) (splitB U β β' v false S) (splitB U β β' v true S) := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hab, hbc, hac, hs⟩
    obtain ⟨β, hβ, hbit⟩ := exists_testBit_lab_ne (h a ha) (h b hb) hab
    -- in digit `β` the third element agrees with `b` or with `a`
    by_cases hcb : (lab U c).testBit β = (lab U b).testBit β
    · exact exists_split_of_testBit h ha hb hc hβ (Bool.eq_not_of_ne hbit.symm)
        (hcb.trans (Bool.eq_not_of_ne hbit.symm)) hbc hs
    · exact exists_split_of_testBit h hb ha hc hβ (Bool.eq_not_of_ne hbit)
        (Bool.eq_not_of_ne hcb) hac (by omega)
  · rintro ⟨β, -, β', -, v, a, ha, b, hb, c, hc, hs⟩
    obtain ⟨haS, haβ⟩ := mem_filter.mp ha
    obtain ⟨hbS, hbβ, hbβ'⟩ := mem_filter.mp hb
    obtain ⟨hcS, hcβ, hcβ'⟩ := mem_filter.mp hc
    refine ⟨a, haS, b, hbS, c, hcS, ?_, ?_, ?_, hs⟩
    · rintro rfl
      simp [haβ] at hbβ
    · rintro rfl
      simp [hbβ'] at hcβ'
    · rintro rfl
      simp [haβ] at hcβ

end distinct

/-! ## Positions instead of values: solutions that repeat a value -/

section positions

variable {n : ℕ} {x : Fin n → ℤ}

/-- There is a solution that repeats a value: `a, a, -2a` with `a ≠ 0`, or `0, 0, 0`, at different
positions. -/
def Degenerate (x : Fin n → ℤ) : Prop :=
  (∃ a : ℤ, a ≠ 0 ∧ 2 ≤ #{i : Fin n | x i = a} ∧ ∃ k, x k = -2 * a) ∨ 3 ≤ #{i : Fin n | x i = 0}

/-- A solution at three different positions, two of which hold the same value, repeats a value. -/
private theorem degenerate_of_eq {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : x i = x j) (hs : x i + x j + x k = 0) : Degenerate x := by
  by_cases h0 : x i = 0
  · exact .inr (two_lt_card.mpr ⟨i, by simpa using h0, j, by simpa using he ▸ h0,
      k, by simp only [mem_filter, mem_univ, true_and]; omega, hij, hik, hjk⟩)
  · exact .inl ⟨x i, h0, one_lt_card.mpr ⟨i, by simp, j, by simp [he], hij⟩, k, by omega⟩

/-- Three different positions with sum 0: either the three values are distinct, or the solution
repeats a value. -/
theorem threeSum_iff_distinct_or_degenerate (x : Fin n → ℤ) :
    ThreeSum x ↔
      (∃ a ∈ univ.image x, ∃ b ∈ univ.image x, ∃ c ∈ univ.image x,
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a + b + c = 0) ∨ Degenerate x := by
  constructor
  · rintro ⟨i, j, k, hij, hjk, hik, hs⟩
    by_cases hxij : x i = x j
    · exact .inr (degenerate_of_eq hij hik hjk hxij hs)
    by_cases hxjk : x j = x k
    · exact .inr (degenerate_of_eq hjk hij.symm hik.symm hxjk (by omega))
    by_cases hxik : x i = x k
    · exact .inr (degenerate_of_eq hik hij hjk.symm hxik (by omega))
    · exact .inl ⟨x i, by simp, x j, by simp, x k, by simp, hxij, hxjk, hxik, hs⟩
  · rintro (⟨a, ha, b, hb, c, hc, hab, hbc, hac, hs⟩ | ⟨a, ha0, h2, k, hk⟩ | h3)
    · obtain ⟨i, -, rfl⟩ := mem_image.mp ha
      obtain ⟨j, -, rfl⟩ := mem_image.mp hb
      obtain ⟨k, -, rfl⟩ := mem_image.mp hc
      exact ⟨i, j, k, fun e => hab (e ▸ rfl), fun e => hbc (e ▸ rfl), fun e => hac (e ▸ rfl), hs⟩
    · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp h2
      simp only [mem_filter, mem_univ, true_and] at hi hj
      have hne : ∀ t : Fin n, x t = a → t ≠ k := by
        rintro t ht rfl
        omega
      exact ⟨i, j, k, hij, hne j hj, hne i hi, by omega⟩
    · obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := two_lt_card.mp h3
      simp only [mem_filter, mem_univ, true_and] at hi hj hk
      exact ⟨i, j, k, hij, hjk, hik, by omega⟩

/-- There is a solution that repeats a value iff one of two three-set inputs has a solution.  The
first input leaves the search for `-2a` to the reduction.  The second already contains the answer
for `0, 0, 0`; see `zeroSet`. -/
theorem degenerate_iff (x : Fin n → ℤ) :
    Degenerate x ↔ HasSol (twiceSet x) {0} (univ.image x) ∨ HasSol (zeroSet x) {0} {0} := by
  refine or_congr ⟨?_, ?_⟩ ⟨fun h3 => ?_, ?_⟩
  · rintro ⟨a, ha0, h2, k, hk⟩
    obtain ⟨i, hi, -⟩ := one_lt_card.mp h2
    have ha : a ∈ univ.image x := mem_image.mpr ⟨i, mem_univ i, (mem_filter.mp hi).2⟩
    exact ⟨2 * a, mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, ha0, h2⟩, rfl⟩, 0, mem_singleton_self 0,
      x k, mem_image_of_mem x (mem_univ k), by omega⟩
  · rintro ⟨_, ha', b, hb, _, hc, hs⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
    obtain ⟨-, ha0, h2⟩ := mem_filter.mp ha
    obtain ⟨k, -, rfl⟩ := mem_image.mp hc
    rw [mem_singleton.mp hb] at hs
    exact ⟨a, ha0, h2, k, by omega⟩
  · rw [zeroSet, if_pos h3]
    exact ⟨0, mem_singleton_self 0, 0, mem_singleton_self 0, 0, mem_singleton_self 0, rfl⟩
  · rintro ⟨a, ha, -⟩
    by_contra h3
    rw [zeroSet, if_neg h3] at ha
    exact notMem_empty a ha

end positions

/-! ## Three arrays in one -/

section oneArray

variable {N W : ℕ} {X Y Z : ℕ → ℤ}

/-- The definition of `oneArray` with `G` written out. -/
private theorem oneArray_val (W : ℕ) (X Y Z : ℕ → ℤ) (u : ℕ) :
    oneArray W X Y Z u = if u % 4 = 1 then X (u / 4) + (3 * W + 1)
      else if u % 4 = 2 then Y (u / 4) + 3 * (3 * W + 1)
      else if u % 4 = 3 then Z (u / 4) + 4 * (3 * W + 1) else 10 * (3 * W + 1) := rfl

/-- A solution `(i, j)` of the three arrays gives the solution `(4i + 1, 4j + 2)` of the one
array. -/
private theorem oneArray_sol (W : ℕ) {i j : ℕ} (h : X i + Y j = Z (i + j)) :
    oneArray W X Y Z (4 * i + 1) + oneArray W X Y Z (4 * j + 2) =
      oneArray W X Y Z (4 * i + 1 + (4 * j + 2)) := by
  simp only [oneArray_val, show (4 * i + 1) % 4 = 1 by omega, show (4 * j + 2) % 4 = 2 by omega,
    show (4 * i + 1 + (4 * j + 2)) % 4 = 3 by omega, ↓reduceIte, Nat.reduceEqDiff]
  rw [show (4 * i + 1) / 4 = i by omega, show (4 * j + 2) / 4 = j by omega,
    show (4 * i + 1 + (4 * j + 2)) / 4 = i + j by omega]
  omega

/-- A solution of the one array is a solution of the three arrays: the multiples of `G = 3W + 1`
cancel only if the two indices have the remainders 1 and 2 modulo 4. -/
private theorem convSol_of_oneArray (hX : ∀ i < N, |X i| ≤ (W : ℤ)) (hY : ∀ i < N, |Y i| ≤ (W : ℤ))
    (hZ : ∀ i < N, |Z i| ≤ (W : ℤ)) {u v : ℕ} (huv : u + v < 4 * N)
    (h : oneArray W X Y Z u + oneArray W X Y Z v = oneArray W X Y Z (u + v)) :
    ConvSol N X Y Z := by
  have hW : ∀ i < N, (-(W : ℤ) ≤ X i ∧ X i ≤ W) ∧ (-(W : ℤ) ≤ Y i ∧ Y i ≤ W) ∧
      (-(W : ℤ) ≤ Z i ∧ Z i ≤ W) :=
    fun i hi => ⟨abs_le.mp (hX i hi), abs_le.mp (hY i hi), abs_le.mp (hZ i hi)⟩
  have hWu := hW (u / 4) (by omega)
  have hWv := hW (v / 4) (by omega)
  have hWuv := hW ((u + v) / 4) (by omega)
  simp only [oneArray_val] at h
  by_cases h12 : u % 4 = 1 ∧ v % 4 = 2
  · refine ⟨u / 4, v / 4, by omega, ?_⟩
    rw [show u / 4 + v / 4 = (u + v) / 4 by omega]
    simp only [h12.1, h12.2, show (u + v) % 4 = 3 by omega, ↓reduceIte, Nat.reduceEqDiff] at h
    omega
  by_cases h21 : u % 4 = 2 ∧ v % 4 = 1
  · refine ⟨v / 4, u / 4, by omega, ?_⟩
    rw [show v / 4 + u / 4 = (u + v) / 4 by omega]
    simp only [h21.1, h21.2, show (u + v) % 4 = 3 by omega, ↓reduceIte, Nat.reduceEqDiff] at h
    omega
  · split_ifs at h <;> omega

/-- **Three arrays to one**, of four times the length.  Here `W` bounds the entries of the three
arrays below `N`.  This step is not from [CH20]. -/
theorem oneArray_correct (hX : ∀ i < N, |X i| ≤ (W : ℤ)) (hY : ∀ i < N, |Y i| ≤ (W : ℤ))
    (hZ : ∀ i < N, |Z i| ≤ (W : ℤ)) : ConvSol N X Y Z ↔ ConvOne (4 * N) (oneArray W X Y Z) :=
  ⟨fun ⟨i, j, _, h⟩ => ⟨4 * i + 1, 4 * j + 2, by omega, oneArray_sol W h⟩,
    fun ⟨_, _, huv, h⟩ => convSol_of_oneArray hX hY hZ huv h⟩

/-- The entries of the one array have absolute value at most `30W + 10`. -/
theorem abs_oneArray_le (hX : ∀ i < N, |X i| ≤ (W : ℤ)) (hY : ∀ i < N, |Y i| ≤ (W : ℤ))
    (hZ : ∀ i < N, |Z i| ≤ (W : ℤ)) {u : ℕ} (hu : u < 4 * N) :
    |oneArray W X Y Z u| ≤ 30 * (W : ℤ) + 10 := by
  have := abs_le.mp (hX (u / 4) (by omega))
  have := abs_le.mp (hY (u / 4) (by omega))
  have := abs_le.mp (hZ (u / 4) (by omega))
  rw [oneArray_val, abs_le]
  split_ifs <;> constructor <;> omega

end oneArray

/-! ## The one-array instance of a node -/

section node

variable {n U : ℕ} {ν : Node}

/-- The entries of the three arrays of a node are bounded by the number `2U + 1` with which its
one-array instance is built. -/
private theorem Node.abs_arr_le (b₁ : Bdd U ν.S₁) (b₂ : Bdd U ν.S₂) (b₃ : Bdd U ν.S₃) :
    (∀ i, |arrXY ν.S₁ ν.M U i| ≤ ((2 * U + 1 : ℕ) : ℤ)) ∧
      (∀ i, |arrXY ν.S₂ ν.M U i| ≤ ((2 * U + 1 : ℕ) : ℤ)) ∧
      ∀ i, |arrZ ν.S₃ ν.M U i| ≤ ((2 * U + 1 : ℕ) : ℤ) := by
  push_cast
  exact ⟨abs_arrXY_le ν.M b₁, abs_arrXY_le ν.M b₂, abs_arrZ_le ν.M b₃⟩

/-- The three-array instance of a node and its one-array instance have the same answer. -/
theorem Node.conv_iff_convOne (b₁ : Bdd U ν.S₁) (b₂ : Bdd U ν.S₂) (b₃ : Bdd U ν.S₃) (N : ℕ) :
    ν.Conv U N ↔ ConvOne (4 * N) (ν.oneArray U) :=
  let ⟨hX, hY, hZ⟩ := Node.abs_arr_le b₁ b₂ b₃
  oneArray_correct (fun i _ => hX i) (fun i _ => hY i) (fun i _ => hZ i)

/-- The entries of the one-array instance of a node have absolute value at most `60U + 40`. -/
theorem Node.abs_oneArray_le (b₁ : Bdd U ν.S₁) (b₂ : Bdd U ν.S₂) (b₃ : Bdd U ν.S₃) (u : ℕ) :
    |ν.oneArray U u| ≤ 60 * (U : ℤ) + 40 := by
  obtain ⟨hX, hY, hZ⟩ := Node.abs_arr_le b₁ b₂ b₃
  refine (ChanHe.abs_oneArray_le (N := u + 1) (fun i _ => hX i) (fun i _ => hY i)
    (fun i _ => hZ i) (by omega)).trans_eq ?_
  push_cast
  ring

/-- `reduction_correct` with one-array instances, read at length `8 * mPar n U ^ 2`. -/
theorem reduction_correct_oneArray (hn : 1 ≤ n) {T₁ T₂ T₃ : Finset ℤ}
    (h : Admissible n U T₁ T₂ T₃) :
    HasSol T₁ T₂ T₃ ↔
      ∃ ν ∈ reduction n U T₁ T₂ T₃, ConvOne (8 * mPar n U ^ 2) (ν.oneArray U) := by
  rw [reduction_correct hn le_rfl h, show 8 * mPar n U ^ 2 = 4 * (2 * mPar n U ^ 2) by ring]
  refine exists_congr fun ν => and_congr_right fun hν => ?_
  have hν' := h.of_mem hν
  exact Node.conv_iff_convOne hν'.bdd₁ hν'.bdd₂ hν'.bdd₃ _

end node

/-! ## The three-set inputs of the whole reduction -/

section inputs

variable {n U : ℕ} {x : Fin n → ℤ}

/-- The values of `x` are bounded by `2U`. -/
private theorem bdd_image (hx : ∀ i, |x i| ≤ (U : ℤ)) : Bdd (2 * U) (univ.image x) := by
  intro a ha
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  exact (hx i).trans (by omega)

/-- The elements of `twiceSet x` are bounded by `2U`. -/
theorem bdd_twiceSet (hx : ∀ i, |x i| ≤ (U : ℤ)) : Bdd (2 * U) (twiceSet x) := by
  intro a' ha'
  obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
  obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  rw [abs_mul, abs_two, Nat.cast_mul, Nat.cast_two]
  exact mul_le_mul_of_nonneg_left (hx i) (by norm_num)

/-- The set `{0}` is bounded by anything. -/
theorem bdd_zero (U : ℕ) : Bdd U {0} := by
  intro a ha
  rw [mem_singleton.mp ha, abs_zero]
  exact Nat.cast_nonneg U

/-- The set `zeroSet x` is bounded by anything. -/
theorem bdd_zeroSet (U : ℕ) (x : Fin n → ℤ) : Bdd U (zeroSet x) := by
  unfold zeroSet
  split_ifs
  · exact bdd_zero U
  · exact fun a ha => absurd ha (notMem_empty a)

/-- `n` numbers have at most `n` values. -/
theorem card_image_univ_le (x : Fin n → ℤ) : #(univ.image x) ≤ n :=
  card_image_le.trans_eq (card_fin n)

/-- `twiceSet x` has at most `n` elements. -/
private theorem card_twiceSet_le (x : Fin n → ℤ) : #(twiceSet x) ≤ n :=
  card_image_le.trans ((card_filter_le _ _).trans (card_image_univ_le x))

/-- `zeroSet x` has at most one element. -/
private theorem card_zeroSet_le (x : Fin n → ℤ) : #(zeroSet x) ≤ 1 := by
  unfold zeroSet
  split_ifs <;> simp

/-- The three-set inputs on which the whole reduction runs `reduction n (2 * U)`. -/
inductive IsInput (U : ℕ) (x : Fin n → ℤ) : Finset ℤ → Finset ℤ → Finset ℤ → Prop
  /-- The set of values, split by two binary digits: for the solutions with three distinct
  values. -/
  | split {β β' : ℕ} (hβ : β < Lam (2 * U)) (hβ' : β' < Lam (2 * U)) (v : Bool) :
    IsInput U x (splitA (2 * U) β v (univ.image x)) (splitB (2 * U) β β' v false (univ.image x))
      (splitB (2 * U) β β' v true (univ.image x))
  /-- For the solutions `a, a, -2a`. -/
  | twice : IsInput U x (twiceSet x) {0} (univ.image x)
  /-- For the solution `0, 0, 0`. -/
  | zero : IsInput U x (zeroSet x) {0} {0}

/-- A property holds for one of the three-set inputs iff it holds for one of the splittings or for
one of the two further inputs. -/
private theorem exists_isInput_iff (P : Finset ℤ → Finset ℤ → Finset ℤ → Prop) :
    (∃ T₁ T₂ T₃, IsInput U x T₁ T₂ T₃ ∧ P T₁ T₂ T₃) ↔
      (∃ β < Lam (2 * U), ∃ β' < Lam (2 * U), ∃ v : Bool,
        P (splitA (2 * U) β v (univ.image x)) (splitB (2 * U) β β' v false (univ.image x))
          (splitB (2 * U) β β' v true (univ.image x))) ∨
      P (twiceSet x) {0} (univ.image x) ∨ P (zeroSet x) {0} {0} := by
  constructor
  · rintro ⟨_, _, _, ⟨hβ, hβ', v⟩ | _ | _, h⟩
    · exact .inl ⟨_, hβ, _, hβ', v, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (⟨β, hβ, β', hβ', v, h⟩ | h | h)
    · exact ⟨_, _, _, .split hβ hβ' v, h⟩
    · exact ⟨_, _, _, .twice, h⟩
    · exact ⟨_, _, _, .zero, h⟩

/-- Three entries of `x` at different positions sum to 0 iff one of the three-set inputs has a
solution. -/
theorem threeSum_iff_exists_input (hx : ∀ i, |x i| ≤ (U : ℤ)) :
    ThreeSum x ↔ ∃ T₁ T₂ T₃, IsInput U x T₁ T₂ T₃ ∧ HasSol T₁ T₂ T₃ := by
  rw [threeSum_iff_distinct_or_degenerate, distinct_iff_split (bdd_image hx), degenerate_iff,
    exists_isInput_iff]

/-- The nodes of the whole reduction are the nodes of the trees of the three-set inputs. -/
theorem mem_allNodes_iff {ν : Node} :
    ν ∈ allNodes n U x ↔ ∃ T₁ T₂ T₃, IsInput U x T₁ T₂ T₃ ∧ ν ∈ reduction n (2 * U) T₁ T₂ T₃ := by
  rw [exists_isInput_iff fun T₁ T₂ T₃ => ν ∈ reduction n (2 * U) T₁ T₂ T₃]
  simp [allNodes]

/-- Each three-set input has at most `n` elements in each set, of absolute value at most `2U`. -/
theorem IsInput.admissible (hn : 1 ≤ n) (hx : ∀ i, |x i| ≤ (U : ℤ)) {T₁ T₂ T₃ : Finset ℤ}
    (h : IsInput U x T₁ T₂ T₃) : Admissible n (2 * U) T₁ T₂ T₃ := by
  have hb := bdd_image hx
  have hc := card_image_univ_le x
  have hc0 : #({0} : Finset ℤ) ≤ n := hn
  cases h with
  | split hβ hβ' v =>
    exact ⟨(card_filter_le _ _).trans hc, (card_filter_le _ _).trans hc,
      (card_filter_le _ _).trans hc, hb.mono (filter_subset _ _), hb.mono (filter_subset _ _),
      hb.mono (filter_subset _ _)⟩
  | twice => exact ⟨card_twiceSet_le x, hc0, hc, bdd_twiceSet hx, bdd_zero _, hb⟩
  | zero => exact ⟨(card_zeroSet_le x).trans hn, hc0, hc0, bdd_zeroSet _ x, bdd_zero _, bdd_zero _⟩

/-- Each node of the whole reduction has at most `n` elements in each set, of absolute value at
most `2U`. -/
private theorem admissible_of_mem_allNodes (hn : 1 ≤ n) (hx : ∀ i, |x i| ≤ (U : ℤ)) {ν : Node}
    (hν : ν ∈ allNodes n U x) : Admissible n (2 * U) ν.S₁ ν.S₂ ν.S₃ :=
  let ⟨_, _, _, hT, hν'⟩ := mem_allNodes_iff.mp hν
  (hT.admissible hn hx).of_mem hν'

end inputs

/-! ## The whole reduction -/

/-- **Correctness of the whole reduction.**  Let `x` consist of `n ≥ 1` integers of absolute value
at most `U`.  Then three entries of `x` at different positions sum to 0 iff one of the instances,
read at length `8 * mPar n (2 * U) ^ 2`, has a solution. -/
theorem instances_correct (n U : ℕ) (hn : 1 ≤ n) (x : Fin n → ℤ) (hx : ∀ i, |x i| ≤ (U : ℤ)) :
    ThreeSum x ↔ ∃ y ∈ instances n U x, ConvOne (8 * mPar n (2 * U) ^ 2) y :=
  calc ThreeSum x
      ↔ ∃ T₁ T₂ T₃, IsInput U x T₁ T₂ T₃ ∧ HasSol T₁ T₂ T₃ := threeSum_iff_exists_input hx
    _ ↔ ∃ T₁ T₂ T₃, IsInput U x T₁ T₂ T₃ ∧ ∃ ν ∈ reduction n (2 * U) T₁ T₂ T₃,
          ConvOne (8 * mPar n (2 * U) ^ 2) (ν.oneArray (2 * U)) :=
        exists₃_congr fun _ _ _ => and_congr_right fun hT =>
          reduction_correct_oneArray hn (hT.admissible hn hx)
    _ ↔ ∃ ν ∈ allNodes n U x, ConvOne (8 * mPar n (2 * U) ^ 2) (ν.oneArray (2 * U)) :=
        ⟨fun ⟨T₁, T₂, T₃, hT, ν, hν, h⟩ => ⟨ν, mem_allNodes_iff.mpr ⟨T₁, T₂, T₃, hT, hν⟩, h⟩,
          fun ⟨ν, hν, h⟩ =>
            let ⟨T₁, T₂, T₃, hT, hν'⟩ := mem_allNodes_iff.mp hν
            ⟨T₁, T₂, T₃, hT, ν, hν', h⟩⟩
    _ ↔ ∃ y ∈ instances n U x, ConvOne (8 * mPar n (2 * U) ^ 2) y := by
        simp only [instances, List.mem_map, exists_exists_and_eq_and]

/-- **Number of instances**: at most `(2 (Lam (2U))² + 2) (2⌊log₂ n⌋ + 2)⁵`. -/
theorem length_instances_le (n U : ℕ) (x : Fin n → ℤ) :
    (instances n U x).length ≤ (2 * Lam (2 * U) ^ 2 + 2) * (2 * Nat.log 2 n + 2) ^ 5 := by
  set B := (2 * Nat.log 2 n + 2) ^ 5
  set Λ := Lam (2 * U)
  calc (instances n U x).length = (allNodes n U x).length := List.length_map _
    _ ≤ Λ * (Λ * (2 * B)) + (B + B) := by
        unfold allNodes
        rw [List.length_append, List.length_append]
        refine Nat.add_le_add ?_ (Nat.add_le_add (length_reduction_le ..) (length_reduction_le ..))
        refine (List.length_flatMap_le _ _ (Λ * (2 * B)) fun β _ => ?_).trans_eq
          (by rw [List.length_range])
        refine (List.length_flatMap_le _ _ (2 * B) fun β' _ => ?_).trans_eq
          (by rw [List.length_range])
        exact List.length_flatMap_le _ _ B fun v _ => length_reduction_le ..
    _ = (2 * Λ ^ 2 + 2) * B := by ring

/-- **Entries of the instances**: they have absolute value at most `120U + 40`. -/
theorem abs_instances_le {n U : ℕ} (hn : 1 ≤ n) {x : Fin n → ℤ} (hx : ∀ i, |x i| ≤ (U : ℤ))
    {y : ℕ → ℤ} (hy : y ∈ instances n U x) (u : ℕ) : |y u| ≤ 120 * (U : ℤ) + 40 := by
  obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp hy
  have hν' := admissible_of_mem_allNodes hn hx hν
  refine (Node.abs_oneArray_le hν'.bdd₁ hν'.bdd₂ hν'.bdd₃ u).trans_eq ?_
  push_cast
  ring

/-- **The searches look at no more than (number of nodes) · 2m · 3n pairs.**  This bounds the count
`scanPairs`, which we define; it is not a running time. -/
theorem scanPairs_le {n U : ℕ} (hn : 1 ≤ n) {x : Fin n → ℤ} (hx : ∀ i, |x i| ≤ (U : ℤ)) :
    scanPairs n U x ≤ (instances n U x).length * (2 * mPar n (2 * U) * (3 * n)) := by
  unfold scanPairs instances
  refine (List.sum_le_card_nsmul _ _ fun t ht => ?_).trans_eq
    (by rw [List.length_map, List.length_map, smul_eq_mul])
  obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp ht
  exact scan_node_le (admissible_of_mem_allNodes hn hx hν)

end ChanHe

end ThreeSumApsp

end
end

section

/-!
# 3SUM from Convolution-3SUM: distinct values, doubles of repeated values, a triple zero

Theorem 21(a), after [CH20, Theorem 5.1].  The three-set inputs of the
reduction for n numbers are made from the set of the values, from the doubles of the values that are
not 0 and occur at least twice (`ChanHe.twiceSet`), and from the set that is {0} if 0 occurs at
least three times and empty if not (`ChanHe.zeroSet`).  Three passes prepare these sets.

* zeroThree passes over the values and their multiplicities and answers whether 0 occurs at least
  three times (`zeroThree_spec`).
* twice passes over the same two lists and writes the doubles of the values that are not 0 and occur
  at least twice (`twice_spec`, with `twiceRound_runs` for one round).
* distinct passes over the sorted input and writes these two lists: the distinct values, and how
  often each occurs (`distinct_spec`, with `distinctRound_runs` for one round).

Each section first says what the pass has written or found after the first i elements, and how one
more element changes it.  The invariant of the loop is this, and the proof of a round compares the
tests of the program with the cases of that step.  The body of each loop is a block: a goal
`s.Runs lim σ R` is a pair, which says that the block s, started in σ, stays within the limits, and
that R holds of the state after it.  A procedure returns what its local 0 holds at the end.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## zeroThree -/

/-- The answer of zeroThree for the first i values: 1 if one of them is 0 and occurs at least three
times, and 0 if not. -/
noncomputable def tripleZeroUpTo (D C : List ℤ) (i : ℕ) : ℤ :=
  flag (∃ j < i, D.getD j 0 = 0 ∧ 3 ≤ C.getD j 0)

theorem tripleZeroUpTo_zero (D C : List ℤ) : tripleZeroUpTo D C 0 = 0 := flag_of_not (by simp)

/-- One more value. -/
theorem tripleZeroUpTo_succ (D C : List ℤ) (i : ℕ) :
    tripleZeroUpTo D C (i + 1) =
      if D.getD i 0 = 0 ∧ 2 < C.getD i 0 then 1 else tripleZeroUpTo D C i := by
  split_ifs with h
  · exact flag_of ⟨i, Nat.lt_succ_self i, h⟩
  · exact flag_congr (Nat.exists_lt_succ_right.trans (or_iff_left h))

/-- At the end the answer is the one that the specification asks for. -/
theorem tripleZeroUpTo_length {D C : List ℤ} (hlen : C.length = D.length) :
    tripleZeroUpTo D C D.length = flag (∃ q ∈ D.zip C, q.1 = 0 ∧ 3 ≤ q.2) := by
  refine flag_congr ⟨?_, ?_⟩
  · rintro ⟨j, hj, hp⟩
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hlen ▸ hj)] at hp
    exact ⟨(D[j], C[j]), List.mem_iff_getElem.2 ⟨j, by simp [hlen, hj], by simp⟩, hp⟩
  · rintro ⟨q, hq, hp⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
    have hj' : j < D.length := by simp at hj; omega
    refine ⟨j, hj', ?_⟩
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ (hlen ▸ hj')]
    simpa using hp

namespace ZeroThree

/-- The locals of zeroThree: the arguments nd, val and mul, the counter, and the answer so far. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Val : ℕ := 1
@[inherit_doc Len] abbrev Mul : ℕ := 2
@[inherit_doc Len] abbrev Idx : ℕ := 3
@[inherit_doc Len] abbrev Found : ℕ := 4

end ZeroThree

open ZeroThree in
/-- zeroThree(nd, val, mul): the nd values stand at val and their multiplicities at mul.  Returns 1
if the value 0 occurs at least three times, and 0 if not. -/
def zeroThreeBody : Stmt :=
  .set Idx (k 0) ;;
  .set Found (k 0) ;;
  .while (v Idx <' v Len) (
    .ite (M (v Val +' v Idx) =' k 0)
      (.ite (k 2 <' M (v Mul +' v Idx)) (.set Found (k 1)) .skip)
      .skip ;;
    .set Idx (v Idx +' k 1)) ;;
  .set Len (v Found)

/-- The invariant of the loop of zeroThree before round number i: the answer so far is the answer
for the first i values, and the memory has not changed. -/
def ZeroThreeInv (μ : ℕ → ℤ) (val mul : ℕ) (D C : List ℤ) (i : ℕ) (σ : State) : Prop :=
  σ = ⟨frame [D.length, val, mul, i, tripleZeroUpTo D C i], μ⟩

/-- **zeroThree** meets its specification. -/
theorem zeroThree_spec {p : ℕ} (hP : P[p]? = some zeroThreeBody) : ZeroThreeSpec lim P p := by
  intro d val mul D C μ hlen hD hC hval hmul hw hword
  refine Meets.of_body hP ?_
  unfold tZeroThree zeroThreeBody
  -- Idx := 0 ; Found := 0
  light_set (0 : ℕ)
  light_set 0
  -- while Idx < Len
  refine Ends.next _ (Ends.whileBlock (ZeroThreeInv μ val mul D C) D.length ?start ?round ?done
    (hT := le_rfl)) (by simp; omega)
  case start => simp [ZeroThreeInv, tripleZeroUpTo_zero]
  case round =>
    -- if mem[Val + Idx] = 0 then if 2 < mem[Mul + Idx] then Found := 1 ; Idx := Idx + 1
    rintro i _ hi rfl
    have hstep := tripleZeroUpTo_succ D C i
    rw [← hD.getD hi 0, ← hC.getD (hlen ▸ hi) 0] at hstep
    refine ⟨by light_side, by light_side, ?_⟩
    by_cases h0 : μ (val + i) = 0 <;> by_cases h2 : 2 < μ (mul + i) <;>
      simp [Stmt.Runs, ZeroThreeInv, update_frame_setLocal, hstep, h0, h2, Limits.Addr, abs_le] <;>
      omega
  case done =>
    -- Len := Found
    rintro _ rfl
    exact ⟨by light_side, by light_side, Ends.setTo (tripleZeroUpTo D C D.length)
      ⟨tripleZeroUpTo_length hlen, rfl⟩ (hT := by simp; omega)⟩

/-! ## twice -/

/-- What twice has written after it has seen the first i values. -/
def twicePart (D C : List ℤ) (i : ℕ) : List ℤ :=
  passList (fun q : ℤ × ℤ => decide (q.1 ≠ 0 ∧ 2 ≤ q.2)) (fun q => 2 * q.1) (D.zip C) i

/-- One more value: its double is written if it is not 0 and occurs at least twice. -/
theorem twicePart_succ {D C : List ℤ} (hlen : C.length = D.length) {i : ℕ} (hi : i < D.length) :
    twicePart D C (i + 1) =
      if D.getD i 0 ≠ 0 ∧ 1 < C.getD i 0 then twicePart D C i ++ [2 * D.getD i 0]
      else twicePart D C i := by
  have hi' : i < (D.zip C).length := by simp [hlen, hi]
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hlen ▸ hi)]
  split_ifs with h
  · exact (passList_succ_of _ hi' (by simpa using ⟨h.1, h.2⟩)).trans (by simp [twicePart])
  · exact passList_succ_of_not _ hi' (by simpa [Int.add_one_le_iff] using h)

/-- At the end all the doubles are written. -/
theorem twicePart_length {D C : List ℤ} (hlen : C.length = D.length) :
    twicePart D C D.length = twiceList D C := by
  have hzip : (D.zip C).length = D.length := by simp [hlen]
  rw [twicePart, ← hzip, passList_length]
  rfl

namespace Twice

/-- The locals of twice: the arguments nd, val, mul and out, the counter, and the number of cells
written. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Val : ℕ := 1
@[inherit_doc Len] abbrev Mul : ℕ := 2
@[inherit_doc Len] abbrev Out : ℕ := 3
@[inherit_doc Len] abbrev Idx : ℕ := 4
@[inherit_doc Len] abbrev Written : ℕ := 5

end Twice

open Twice in
/-- One round of twice: the double of the next value is written if the value is not 0 and occurs at
least twice. -/
def twiceRound : Stmt :=
  .iteNe (M (v Val +' v Idx)) (k 0)
    (.ite (k 1 <' M (v Mul +' v Idx))
      (.store (v Out +' v Written) (k 2 *' M (v Val +' v Idx)) ;;
        .set Written (v Written +' k 1))
      .skip)
    .skip ;;
  .set Idx (v Idx +' k 1)

open Twice in
/-- twice(nd, val, mul, out): the nd values stand at val and their multiplicities at mul.  Writes
the doubles of the values that are not 0 and occur at least twice to out, and returns their number.
-/
def twiceBody : Stmt :=
  .set Idx (k 0) ;;
  .set Written (k 0) ;;
  .while (v Idx <' v Len) twiceRound ;;
  .set Len (v Written)

/-- The invariant of the loop of twice before round number i: the doubles for the first i values
stand at out, and no other cell has changed. -/
def TwiceInv (μ : ℕ → ℤ) (val mul out : ℕ) (D C : List ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ μ' : ℕ → ℤ, σ = ⟨frame [D.length, val, mul, out, i, (twicePart D C i).length], μ'⟩ ∧
    Seg μ' out (twicePart D C i) ∧ SameOutside μ μ' out D.length

/-- One round of twice keeps the invariant. -/
theorem twiceRound_runs {μ : ℕ → ℤ} {val mul out V i : ℕ} {D C : List ℤ}
    (K : Twice.Ctx lim μ val mul out V D C) (hi : i < D.length) {σ : State}
    (hI : TwiceInv μ val mul out D C i σ) :
    twiceRound.Runs lim σ (TwiceInv μ val mul out D C (i + 1)) := by
  obtain ⟨μ', rfl, hseg, hsame⟩ := hI
  -- where the regions lie
  light_facts K
  have hle : (twicePart D C i).length ≤ i := length_passList_le _ _ _ _
  -- what the program reads
  have hreadVal : μ' (val + i) = D.getD i 0 := (hsame _ (by omega)).trans (K.segVal.getD hi 0)
  have hreadMul : μ' (mul + i) = C.getD i 0 :=
    (hsame _ (by omega)).trans (K.segMul.getD (K.len ▸ hi) 0)
  have hfits := abs_le.1 (K.bounded.getElem hi)
  rw [← List.getD_eq_getElem _ 0 hi, ← hreadVal] at hfits
  have hstep := twicePart_succ K.len hi
  rw [← hreadVal, ← hreadMul] at hstep
  by_cases h0 : μ' (val + i) = 0
  · -- the value is 0: Idx := Idx + 1
    rw [if_neg (by simp [h0])] at hstep
    exact ⟨by simp [twiceRound, h0, Limits.Addr, abs_le]; omega, μ',
      by simp [twiceRound, update_frame_setLocal, h0, hstep], hstep ▸ hseg, hsame⟩
  by_cases h1 : 1 < μ' (mul + i)
  · -- mem[Out + Written] := 2 * mem[Val + Idx] ; Written := Written + 1 ; Idx := Idx + 1
    rw [if_pos ⟨h0, h1⟩] at hstep
    exact ⟨by light_side [twiceRound, h0, h1],
      Function.update μ' (out + (twicePart D C i).length) (2 * μ' (val + i)),
      by simp [twiceRound, update_frame_setLocal, h0, h1, hstep], hstep ▸ hseg.snoc _,
      hsame.write (by omega) _⟩
  · -- the value occurs once: Idx := Idx + 1
    rw [if_neg (by simp [h1])] at hstep
    exact ⟨by simp [twiceRound, h0, h1, Limits.Addr, abs_le]; omega, μ',
      by simp [twiceRound, update_frame_setLocal, h0, h1, hstep], hstep ▸ hseg, hsame⟩

/-- **twice** meets its specification. -/
theorem twice_spec {p : ℕ} (hP : P[p]? = some twiceBody) : TwiceSpec lim P p := by
  intro d val mul out V D C μ K
  light_facts K
  refine Meets.of_body hP ?_
  unfold tTwice twiceBody
  -- Idx := 0 ; Written := 0
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- while Idx < Len
  refine Ends.next _ (Ends.whileBlock (TwiceInv μ val mul out D C) D.length ?start ?round ?done
    (hT := le_rfl)) (by simp [twiceRound]; omega)
  case start => exact ⟨μ, by simp [twicePart], by simp [twicePart], .refl⟩
  case round =>
    intro i σ hi hI
    obtain ⟨μ', rfl, -⟩ := id hI
    exact ⟨by light_side, by light_side, twiceRound_runs K hi hI⟩
  case done =>
    -- Len := Written
    rintro _ ⟨μ', rfl, hseg, hsame⟩
    rw [twicePart_length K.len] at hseg
    exact ⟨by light_side, by light_side, Ends.setTo ((twiceList D C).length : ℕ)
      ⟨rfl, hseg, hsame⟩ (by simp [twicePart_length K.len]) (by simp [twiceRound]; omega)⟩

/-! ## distinct -/

/-- What distinct has written after it has seen the first i elements of the sorted list L: their
distinct values D stand at val, how often each has occurred stands at mul, and no other cell has
changed. -/
structure DistinctMem (μ μ' : ℕ → ℤ) (val mul : ℕ) (L D : List ℤ) (i : ℕ) : Prop where
  /-- D lists the distinct values among the first i elements. -/
  values : DistSt L D i
  /-- The values stand at val. -/
  segVal : Seg μ' val D
  /-- Their numbers of occurrences so far stand at mul. -/
  segMul : Seg μ' mul (D.map (countTo L i))
  /-- No other cell has changed. -/
  same : SameOutside2 μ μ' val L.length mul L.length

namespace DistinctMem

variable {μ μ' : ℕ → ℤ} {val mul i : ℕ} {L D : List ℤ}

/-- An element that differs from the last value opens a new cell of val and a new cell of mul. -/
theorem opens (h : DistinctMem μ μ' val mul L D i) (hs : L.Pairwise (· ≤ ·)) (hi : i < L.length)
    (hap : Apart val L.length mul L.length)
    (hne : D.length = 0 ∨ L.getD i 0 ≠ D.getD (D.length - 1) 0) :
    DistinctMem μ
      (Function.update (Function.update μ' (val + D.length) (L.getD i 0)) (mul + D.length) 1)
      val mul L (D ++ [L.getD i 0]) (i + 1) := by
  obtain ⟨hvalues, hnew⟩ := h.values.opens hs hi hne
  have hle := h.values.le
  refine ⟨hvalues, (h.segVal.snoc _).update_out (by simp; omega) _, ?_,
    (h.same.write (by omega) _).write (by omega) _⟩
  rw [map_countTo_opens h.values hi hnew]
  simpa using (h.segMul.update_out (b := val + D.length) (by simp; omega) (L.getD i 0)).snoc 1

/-- An element that equals the last value raises the last cell of mul by one. -/
theorem bumps (h : DistinctMem μ μ' val mul L D i) (hi : i < L.length)
    (hap : Apart val L.length mul L.length) (hpos : 0 < D.length)
    (he : L.getD i 0 = D.getD (D.length - 1) 0) :
    DistinctMem μ
      (Function.update μ' (mul + (D.length - 1)) (countTo L i (D.getD (D.length - 1) 0) + 1))
      val mul L D (i + 1) := by
  have hle := h.values.le
  refine ⟨h.values.bumps hi hpos he, h.segVal.update_out (by omega) _, ?_,
    h.same.write (by omega) _⟩
  rw [map_countTo_bumps h.values hi hpos he]
  exact h.segMul.update_in (by simp; omega) _

end DistinctMem

namespace Distinct

/-- The locals of distinct: the arguments n, a, val and mul, the counter, and the number of distinct
values so far. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Src : ℕ := 1
@[inherit_doc Len] abbrev Val : ℕ := 2
@[inherit_doc Len] abbrev Mul : ℕ := 3
@[inherit_doc Len] abbrev Idx : ℕ := 4
@[inherit_doc Len] abbrev Values : ℕ := 5

end Distinct

open Distinct in
/-- A new value opens a new cell of val and of mul. -/
def distinctOpen : Stmt :=
  .store (v Val +' v Values) (M (v Src +' v Idx)) ;;
  .store (v Mul +' v Values) (k 1) ;;
  .set Values (v Values +' k 1)

open Distinct in
/-- One round of distinct: the next element opens a cell if there is no value yet or if it differs
from the last value, and raises the last cell of mul if not. -/
def distinctRound : Stmt :=
  .ite (v Values =' k 0) distinctOpen
    (.iteNe (M (v Src +' v Idx)) (M (v Val +' v Values -' k 1)) distinctOpen
      (.store (v Mul +' v Values -' k 1) (M (v Mul +' v Values -' k 1) +' k 1))) ;;
  .set Idx (v Idx +' k 1)

open Distinct in
/-- distinct(n, a, val, mul): a sorted list of n numbers stands at a.  Writes its distinct values to
val and how often each occurs to mul, and returns the number of distinct values. -/
def distinctBody : Stmt :=
  .set Idx (k 0) ;;
  .set Values (k 0) ;;
  .while (v Idx <' v Len) distinctRound ;;
  .set Len (v Values)

/-- The invariant of the loop of distinct before round number i: the memory is as `DistinctMem`
says for the first i elements, and Values holds the number of distinct values among them. -/
def DistinctInv (μ : ℕ → ℤ) (a val mul : ℕ) (L : List ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ (μ' : ℕ → ℤ) (D : List ℤ), σ = ⟨frame [L.length, a, val, mul, i, D.length], μ'⟩ ∧
    DistinctMem μ μ' val mul L D i

/-- One round of distinct keeps the invariant. -/
theorem distinctRound_runs {μ : ℕ → ℤ} {a val mul i : ℕ} {L : List ℤ}
    (C : Distinct.Ctx lim μ a val mul L) (hi : i < L.length) {σ : State}
    (hI : DistinctInv μ a val mul L i σ) :
    distinctRound.Runs lim σ (DistinctInv μ a val mul L (i + 1)) := by
  obtain ⟨μ', D, rfl, hmem⟩ := hI
  -- where the regions lie
  have hle := hmem.values.le
  light_facts C
  have hread : μ' (a + i) = L.getD i 0 :=
    (hmem.same _ ⟨by omega, by omega⟩).trans (C.seg.getD hi 0)
  have hopen := hmem.opens C.sorted hi C.apart
  rw [← hread] at hopen
  by_cases h0 : D.length = 0
  · -- no value yet: open a cell ; Idx := Idx + 1
    exact ⟨by light_side [distinctRound, distinctOpen, h0], _, _,
      by simp [distinctRound, distinctOpen, update_frame_setLocal, h0], hopen (.inl h0)⟩
  have haddrVal : ((val : ℤ) + D.length - 1).toNat = val + (D.length - 1) := by omega
  have haddrMul : ((mul : ℤ) + D.length - 1).toNat = mul + (D.length - 1) := by omega
  have hlast : μ' (val + (D.length - 1)) = D.getD (D.length - 1) 0 := hmem.segVal.getD (by omega) 0
  by_cases he : μ' (a + i) = μ' (val + (D.length - 1))
  · -- the last value again: mem[Mul + Values - 1] := mem[Mul + Values - 1] + 1 ; Idx := Idx + 1
    have hcount : μ' (mul + (D.length - 1)) = countTo L i (D.getD (D.length - 1) 0) := by
      rw [hmem.segMul (D.length - 1) (by simp; omega), List.getElem_map,
        List.getD_eq_getElem _ _ (by omega)]
    have := countTo_nonneg L i (D.getD (D.length - 1) 0)
    have := countTo_le L i (D.getD (D.length - 1) 0)
    have hbump := hmem.bumps hi C.apart (by omega) (by rw [← hread, he, hlast])
    rw [← hcount] at hbump
    exact ⟨by light_side [distinctRound, h0, he, haddrVal, haddrMul], _, _,
      by simp [distinctRound, update_frame_setLocal, h0, he, haddrVal, haddrMul], hbump⟩
  · -- another value: open a cell ; Idx := Idx + 1
    exact ⟨by light_side [distinctRound, distinctOpen, h0, he, haddrVal],
      _, _, by simp [distinctRound, distinctOpen, update_frame_setLocal, h0, he, haddrVal],
      hopen (.inr (by rwa [← hlast]))⟩

/-- **distinct** meets its specification. -/
theorem distinct_spec {p : ℕ} (hP : P[p]? = some distinctBody) : DistinctSpec lim P p := by
  intro d a val mul L μ C
  light_facts C
  refine Meets.of_body hP ?_
  unfold tDistinct distinctBody
  -- Idx := 0 ; Values := 0
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- while Idx < Len
  refine Ends.next _ (Ends.whileBlock (DistinctInv μ a val mul L) L.length ?start ?round ?done
    (hT := le_rfl)) (by simp [distinctRound, distinctOpen]; omega)
  case start => exact ⟨μ, [], rfl, DistSt.zero L, Seg.nil, Seg.nil, .refl⟩
  case round =>
    intro i σ hi hI
    obtain ⟨μ', D, rfl, -⟩ := id hI
    exact ⟨by light_side, by light_side, distinctRound_runs C hi hI⟩
  case done =>
    -- Len := Values
    rintro _ ⟨μ', D, rfl, hmem⟩
    refine ⟨by light_side, by light_side, Ends.setTo (D.length : ℕ)
      ⟨⟨D, rfl, hmem.values.nodup, ?_, hmem.segVal, ?_⟩, hmem.same⟩
      (hT := by simp [distinctRound, distinctOpen]; omega)⟩
    · ext x
      rw [List.mem_toFinset, List.mem_toFinset, hmem.values.mem, List.take_length]
    · have hcount : countTo L L.length = fun x => (L.count x : ℤ) := by
        funext x
        rw [countTo, List.take_length]
      exact hcount ▸ hmem.segMul

end Light.Sec3.ChanHe

end
end

section

/-!
# 3SUM from Convolution-3SUM: the loop over the splittings.  Specifications

round handles one splitting `(β, β', v)`: three selections and one call of the recursive procedure.
row runs through `β'` and `v` for a fixed `β`, and grid runs through `β`.  This file fixes their
specifications.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.ChanHe Finset

/-- What the routines that run through the splittings are given, besides what the routines below
the recursion tree share: the number `Λ` of binary digits, the number `nd` of the distinct values
`D`, their address `val`, the addresses `bt` of the table of digits, `A` of the cells for the three
sets and `cx` of the block of parameters. -/
structure FrontArgs : Type extends Env where
  (Λ nd val bt A cx : ℕ)
  D : List ℤ

/-- The values of the arguments of grid; row and round get them after their own. -/
@[simp] abbrev FrontArgs.vals (a : FrontArgs) (f : ℕ) : List ℤ :=
  [a.nd, a.val, a.bt, a.Λ, a.A, a.n, f, a.cx, a.fr]

/-- What the memory holds while the splittings are run through: the `nd` distinct values `D` at
`val`, the table of their binary digits at `bt`, the block of parameters at `cx`, the primes, the
count table, and `3n` cells from `A` for the three sets of a splitting.  Everything lies below the
free pointer, and the cells from `A` and the count table meet nothing else. -/
structure FrontMem (μ : ℕ → ℤ) (a : FrontArgs) : Prop where
  lenD : a.D.length = a.nd
  nd_le : a.nd ≤ a.n
  nodup : a.D.Nodup
  bdd : Bdd a.V a.D.toFinset
  segVal : Seg μ a.val a.D
  segBt : Seg μ a.bt (bitTable a.V a.Λ a.D)
  ctx : CtxAt μ a.cx a.V a.m a.Λ a.np a.pr a.cnt
  primes : PrimesAt μ a.pr a.np a.m
  zero : ZeroAt μ a.cnt (a.m * a.m)
  belowVal : a.val + a.nd ≤ a.fr
  belowBt : a.bt + a.nd * a.Λ ≤ a.fr
  belowCx : a.cx + 6 ≤ a.fr
  belowPr : a.pr + a.np ≤ a.fr
  belowCnt : a.cnt + a.m * a.m ≤ a.fr
  belowA : a.A + 3 * a.n ≤ a.fr
  apartVal : Apart a.A (3 * a.n) a.val a.nd
  apartBt : Apart a.A (3 * a.n) a.bt (a.nd * a.Λ)
  apartCx : Apart a.A (3 * a.n) a.cx 6
  apartPr : Apart a.A (3 * a.n) a.pr a.np
  apartCnt : Apart a.A (3 * a.n) a.cnt (a.m * a.m)
  cntVal : Apart a.val a.nd a.cnt (a.m * a.m)
  cntCx : Apart a.cx 6 a.cnt (a.m * a.m)
  cntPr : Apart a.pr a.np a.cnt (a.m * a.m)

/-- Some node of the tree of the splitting `(β, β', v)` of the set `S` gives a yes-instance. -/
def SplitYes (m Λ f V : ℕ) (S : Finset ℤ) (β β' : ℕ) (v : Bool) : Prop :=
  TreeYes m Λ f V (splitA V β v S) (splitB V β β' v false S) (splitB V β β' v true S)

/-- Some node of the tree of the splitting `(β, β', v)` of the distinct values gives a
yes-instance. -/
abbrev FrontArgs.Yes (a : FrontArgs) (f β β' : ℕ) (v : Bool) : Prop :=
  SplitYes a.m a.Λ f a.V a.D.toFinset β β' v

/-- The time of the recursive procedure for one three-set input, with `f` levels. -/
def tTree (T : ℕ → ℕ → ℕ) (n V m np f : ℕ) : ℕ := tNodes T n V m np (2 * 3 ^ f)

/-- The time of round. -/
def tRound (T : ℕ → ℕ → ℕ) (n V m np f : ℕ) : ℕ := 3 * tPick n + tTree T n V m np f + 120
/-- The time of row. -/
def tRow (T : ℕ → ℕ → ℕ) (n V m np f Λ : ℕ) : ℕ := Λ * (2 * tRound T n V m np f + 80) + 40
/-- The time of grid. -/
def tGrid (T : ℕ → ℕ → ℕ) (n V m np f Λ : ℕ) : ℕ := Λ * (tRow T n V m np f Λ + 40) + 40

/-- The need of round, row (`extra = 1`) and grid (`extra = 2`): that of the recursive procedure,
and the levels of calls above it. -/
def gridNeed (r : ℕ → ℕ → Need) (n V m f extra : ℕ) : Need :=
  ⟨(nodesNeed r n V m f).word + 4 * V + 16, (nodesNeed r n V m f).cells,
    (nodesNeed r n V m f).depth + 1 + extra⟩

/-- What round (`extra = 0`), row (`extra = 1`) and grid (`extra = 2`) assume besides the memory. -/
structure GridPre (lim : Limits) (r : ℕ → ℕ → Need) (a : FrontArgs) (f extra d : ℕ) : Prop where
  V_pos : 1 ≤ a.V
  m_pos : 1 ≤ a.m
  lam : a.Λ = Lam a.V
  primes : (Nat.primesLE a.m).Nonempty
  ok : (gridNeed r a.n a.V a.m f extra).Ok lim a.fr d

/-- round(β, β', b, nd, val, bt, Λ, A, n, f, cx, fr), with `b` = 1 for `v = true` and 0 for
`v = false`, returns 1 if the splitting gives a yes-instance, and 0 if not.  The three sets are
written to `A`, `A + n`, `A + 2n`. -/
def RoundSpec (lim : Limits) (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need) : Prop :=
  ∀ (a : FrontArgs) (f β β' : ℕ) (v : Bool) (μ : ℕ → ℤ), FrontMem μ a → β < a.Λ → β' < a.Λ →
    ∀ d, GridPre lim r a f 0 d →
    Meets lim P p d ((β : ℤ) :: β' :: (if v then 1 else 0) :: a.vals f) μ
      (tRound T a.n a.V a.m a.np f) fun res μ' =>
      res = flag (a.Yes f β β' v) ∧ KeptBut μ μ' a.fr a.A (3 * a.n)

/-- row(β, nd, val, bt, Λ, A, n, f, cx, fr) returns a number between 0 and `2Λ` that is positive
exactly if some splitting `(β, β', v)` gives a yes-instance. -/
def RowSpec (lim : Limits) (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need) : Prop :=
  ∀ (a : FrontArgs) (f β : ℕ) (μ : ℕ → ℤ), FrontMem μ a → β < a.Λ →
    ∀ d, GridPre lim r a f 1 d →
    Meets lim P p d ((β : ℤ) :: a.vals f) μ (tRow T a.n a.V a.m a.np f a.Λ) fun res μ' =>
      0 ≤ res ∧ res ≤ 2 * (a.Λ : ℤ) ∧ (0 < res ↔ ∃ β' < a.Λ, ∃ v, a.Yes f β β' v) ∧
        KeptBut μ μ' a.fr a.A (3 * a.n)

/-- grid(nd, val, bt, Λ, A, n, f, cx, fr) returns 1 if some splitting gives a yes-instance, and 0 if
not. -/
def GridSpec (lim : Limits) (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need) : Prop :=
  ∀ (a : FrontArgs) (f : ℕ) (μ : ℕ → ℤ), FrontMem μ a → ∀ d, GridPre lim r a f 2 d →
    Meets lim P p d (a.vals f) μ (tGrid T a.n a.V a.m a.np f a.Λ) fun res μ' =>
      res = flag (∃ β < a.Λ, ∃ β' < a.Λ, ∃ v, a.Yes f β β' v) ∧
        KeptBut μ μ' a.fr a.A (3 * a.n)

end Light.Sec3.ChanHe

end
end

section

/-!
# The reduction from 3SUM to Convolution-3SUM: the memory of a node, and what fits in a word

What the routines below the recursion tree of [CH20, Theorem 5.1] share (for
Theorem 21(a)).

* A set in the memory (`SetAt`), the memory of a node (`NodeMem`) and the block of parameters
  (`CtxAt`) only depend on cells below the free pointer (`SetAt.kept`, `NodeMem.kept`,
  `CtxAt.kept`).
* Each of the three sets, with the count table, is what coll and heavy ask for (`Slot.Ok.bucket`).
* A child of a node has the heavy elements of one of the three sets in place of that set
  (`NodeArgs.child₁`, `child₂`, `child₃`; `NodeMem.child₁`, `child₂`, `child₃`).
* The bound `wordNeed` on the words is monotone in n and M (`wordNeed_mono`) and covers every
  product of a number up to (n + 1)², a number up to M + 1 and a number up to 64 (V + 1)
  (`mul_le_wordNeed`; `mul_le_word` and `le_word_of_le` are the forms that the routines use).
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

/-! ## The memory -/

section memory

variable {μ μ' : ℕ → ℤ} {fr V m np pr cnt s len : ℕ} {S : Finset ℤ} {e : Env} {X : Slot}
  {a : NodeArgs}

/-- A set below the free pointer is still there if no cell below the free pointer has changed. -/
theorem SetAt.kept (h : SetAt μ s len S) (hb : s + len ≤ fr) (hk : Kept μ μ' fr) :
    SetAt μ' s len S := by
  obtain ⟨L, hL, hs, hn, ht⟩ := h
  exact ⟨L, hL, hs.congr fun i hi => hk _ (by omega), hn, ht⟩

/-- The length of a set in the memory is its number of elements. -/
theorem SetAt.card (h : SetAt μ s len S) : #S = len := by
  obtain ⟨L, hL, -, hn, ht⟩ := h
  rw [← ht, List.toFinset_card_of_nodup hn, hL]

/-- A set of length 0 is empty. -/
theorem SetAt.eq_empty (h : SetAt μ s len S) (h0 : len = 0) : S = ∅ :=
  Finset.card_eq_zero.1 (h.card.trans h0)

/-- There are at most as many heavy elements as elements. -/
theorem card_heavy_le (h : SetAt μ s len S) (M : ℕ) : #(ChanHe.heavy S M) ≤ len :=
  h.card ▸ Finset.card_le_card (heavy_subset S M)

/-- The primes and the count table only depend on the cells below the free pointer. -/
theorem Env.Ok.kept (h : e.Ok μ) (hk : Kept μ μ' e.fr) : e.Ok μ' :=
  { h with
    primes := ⟨h.primes.1, h.primes.2.congr fun i hi => hk _ (by
      have hbelow := h.belowPr
      have hnp := h.primes.1
      simp only [List.length_map, Finset.length_sort] at hi
      omega)⟩
    zero := fun r hr => (hk _ (by have := h.belowCnt; omega)).trans (h.zero r hr) }

/-- A set of a node only depends on the cells below the free pointer. -/
theorem Slot.Ok.kept (h : X.Ok μ e) (hk : Kept μ μ' e.fr) : X.Ok μ' e :=
  { h with set := h.set.kept h.below hk }

/-- What a node needs in the memory only depends on the cells below the free pointer. -/
theorem NodeMem.kept (h : NodeMem μ a) (hk : Kept μ μ' a.fr) : NodeMem μ' a :=
  ⟨h.envOk.kept hk, h.set₁.kept hk, h.set₂.kept hk, h.set₃.kept hk⟩

/-- A set of a node with the count table, as coll and heavy want them. -/
theorem Slot.Ok.bucket (h : X.Ok μ e) (he : e.Ok μ) {M : ℕ} (hM : 1 ≤ M) (hMm : M ≤ e.m * e.m) :
    BucketMem μ e.fr e.V M X.addr X.len e.cnt (e.m * e.m) X.set :=
  ⟨hM, hMm, h.bdd, h.set, he.zero, h.below, he.belowCnt, h.apart⟩

/-! ### The children of a node

A child has the heavy elements of one of the three sets in place of that set.  They are written at
the free pointer, which moves on by the length of the set. -/

/-- What the routines share, after `len` cells from the free pointer have been taken. -/
@[simp] def Env.push (e : Env) (len : ℕ) : Env := { e with fr := e.fr + len }

/-- The heavy elements of a set modulo `M`, at the address `fr`. -/
@[simp] def Slot.heavy (X : Slot) (fr M : ℕ) : Slot :=
  ⟨fr, #(ChanHe.heavy X.set M), ChanHe.heavy X.set M⟩

/-- A node, after `len` cells from the free pointer have been taken. -/
@[simp] def NodeArgs.push (a : NodeArgs) (len : ℕ) : NodeArgs :=
  { a with toEnv := a.toEnv.push len }

/-- The three children of a node with the modulus `M`. -/
@[simp] def NodeArgs.child₁ (a : NodeArgs) (M : ℕ) : NodeArgs :=
  { a with toEnv := a.toEnv.push a.X₁.len, X₁ := a.X₁.heavy a.fr M }
@[inherit_doc NodeArgs.child₁, simp] def NodeArgs.child₂ (a : NodeArgs) (M : ℕ) : NodeArgs :=
  { a with toEnv := a.toEnv.push a.X₂.len, X₂ := a.X₂.heavy a.fr M }
@[inherit_doc NodeArgs.child₁, simp] def NodeArgs.child₃ (a : NodeArgs) (M : ℕ) : NodeArgs :=
  { a with toEnv := a.toEnv.push a.X₃.len, X₃ := a.X₃.heavy a.fr M }

/-- The primes and the count table are not touched when cells from the free pointer on are
written. -/
theorem Env.Ok.push (h : e.Ok μ) (hk : KeptBut μ μ' (e.fr + len) e.fr len) : (e.push len).Ok μ' :=
  { h.kept (hk.mono fun b hb => by omega) with
    belowPr := h.belowPr.trans (Nat.le_add_right _ _)
    belowCnt := h.belowCnt.trans (Nat.le_add_right _ _) }

/-- A set of a node is not touched when cells from the free pointer on are written. -/
theorem Slot.Ok.push (h : X.Ok μ e) (hk : KeptBut μ μ' (e.fr + len) e.fr len) :
    X.Ok μ' (e.push len) :=
  { h.kept (hk.mono fun b hb => by omega) with below := h.below.trans (Nat.le_add_right _ _) }

/-- A node is not touched when cells from the free pointer on are written. -/
theorem NodeMem.push (h : NodeMem μ a) (hk : KeptBut μ μ' (a.fr + len) a.fr len) :
    NodeMem μ' (a.push len) :=
  ⟨h.envOk.push hk, h.set₁.push hk, h.set₂.push hk, h.set₃.push hk⟩

/-- The heavy elements of a set of a node, written at the free pointer, are a set of the child. -/
theorem Slot.Ok.heavy (h : X.Ok μ e) (he : e.Ok μ) {M : ℕ}
    (hs : SetAt μ' e.fr #(ChanHe.heavy X.set M) (ChanHe.heavy X.set M)) :
    (X.heavy e.fr M).Ok μ' (e.push X.len) where
  set := hs
  le := (card_heavy_le h.set M).trans h.le
  bdd := h.bdd.mono (heavy_subset _ _)
  below := Nat.add_le_add_left (card_heavy_le h.set M) _
  apart := Or.inr he.belowCnt

/-- The first child: the heavy elements of the first set, written at the free pointer, in place of
the first set. -/
theorem NodeMem.child₁ (h : NodeMem μ a) {M : ℕ} (hk : KeptBut μ μ' (a.fr + a.X₁.len) a.fr a.X₁.len)
    (hs : SetAt μ' a.fr #(ChanHe.heavy a.X₁.set M) (ChanHe.heavy a.X₁.set M)) :
    NodeMem μ' (a.child₁ M) :=
  ⟨h.envOk.push hk, h.set₁.heavy h.envOk hs, h.set₂.push hk, h.set₃.push hk⟩

/-- The second child: the heavy elements of the second set in place of the second set. -/
theorem NodeMem.child₂ (h : NodeMem μ a) {M : ℕ} (hk : KeptBut μ μ' (a.fr + a.X₂.len) a.fr a.X₂.len)
    (hs : SetAt μ' a.fr #(ChanHe.heavy a.X₂.set M) (ChanHe.heavy a.X₂.set M)) :
    NodeMem μ' (a.child₂ M) :=
  ⟨h.envOk.push hk, h.set₁.push hk, h.set₂.heavy h.envOk hs, h.set₃.push hk⟩

/-- The third child: the heavy elements of the third set in place of the third set. -/
theorem NodeMem.child₃ (h : NodeMem μ a) {M : ℕ} (hk : KeptBut μ μ' (a.fr + a.X₃.len) a.fr a.X₃.len)
    (hs : SetAt μ' a.fr #(ChanHe.heavy a.X₃.set M) (ChanHe.heavy a.X₃.set M)) :
    NodeMem μ' (a.child₃ M) :=
  ⟨h.envOk.push hk, h.set₁.push hk, h.set₂.push hk, h.set₃.heavy h.envOk hs⟩

/-- The block of parameters, below the free pointer, is still there if no cell below the free
pointer has changed. -/
theorem CtxAt.kept {cx Λ : ℕ} (h : CtxAt μ cx V m Λ np pr cnt) (hb : cx + 6 ≤ fr)
    (hk : Kept μ μ' fr) : CtxAt μ' cx V m Λ np pr cnt :=
  Seg.congr h fun i hi => hk _ (by simp only [List.length_cons, List.length_nil] at hi; omega)

end memory


/-! ## Words -/

/-- A product of three factors that fits in the words of the routines below the tree. -/
theorem mul_le_wordNeed {x y z n V M : ℕ} (hx : x ≤ (n + 1) ^ 2) (hy : y ≤ M + 1)
    (hz : z ≤ 64 * (V + 1)) : x * y * z ≤ wordNeed n V M :=
  calc x * y * z ≤ (n + 1) ^ 2 * (M + 1) * (64 * (V + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz
    _ = wordNeed n V M := by unfold wordNeed; ring

/-- The same for the limits: the product fits in a word. -/
theorem mul_le_word {lim : Limits} {x y z n V M : ℕ} (h : ((wordNeed n V M : ℕ) : ℤ) ≤ lim.word)
    (hx : x ≤ (n + 1) ^ 2) (hy : y ≤ M + 1) (hz : z ≤ 64 * (V + 1)) :
    (x : ℤ) * y * z ≤ lim.word :=
  le_trans (by exact_mod_cast mul_le_wordNeed hx hy hz) h

/-- A number up to M + 1 fits in a word. -/
theorem le_word_of_le {lim : Limits} {y n V M : ℕ} (h : ((wordNeed n V M : ℕ) : ℤ) ≤ lim.word)
    (hy : y ≤ M + 1) : (y : ℤ) ≤ lim.word := by
  simpa using mul_le_word (x := 1) (z := 1) h (Nat.one_le_pow _ _ (by omega)) hy (by omega)

/-- Larger sets and larger moduli need larger words. -/
theorem wordNeed_mono {n n' V M M' : ℕ} (hn : n ≤ n') (hM : M ≤ M') :
    wordNeed n V M ≤ wordNeed n' V M' := by
  unfold wordNeed
  gcongr

end Light.Sec3.ChanHe

end
end

section

/-!
# Theorem 21(a), the reduction of Chan and He: inputs of absolute value at most n ^ κ

From n integers bounded by a power of n, the reduction after [CH20, Theorem 5.1] computes
polylogarithmically many arrays of length Õ(n), in Õ(n^{3/2}) time.  This file puts `n ^ κ` for the
bound `U` on the input and proves the three bounds, the last one for the count `scanPairs` in place
of a running time.

* The numbers have `Lam (2 n^κ) = O(log n)` binary digits (`Lam_pow_le`).  So the bound `mPar` on
  the primes is `√n` times a polylogarithm (`softO_mPar`).
* The reduction is correct (`threeSum_iff_exists_convolution3SUM`), there are at most `numBound κ n`
  instances (`length_instances_pow_le`) with entries of absolute value at most `120 n^κ + 40`
  (`abs_instances_pow_le`), and the searches look at no more than `workBound κ n` pairs
  (`scanPairs_pow_le`).
* `numBound κ n` is a polylogarithm, the length `lenOf κ n` of the instances is `n` times a
  polylogarithm, and `workBound κ n` is `n^{3/2}` times a polylogarithm (`isPowPolylog_numBound`,
  `isPowPolylog_lenOf`, `isPowPolylog_workBound`).  These three bounds and `softO_mPar` follow the
  definitions of the parameters through the calculus `SoftOSqrtPow`.
-/

public section

namespace ThreeSumApsp

namespace ChanHe

open Finset

/-! ## The parameters -/

/-- `Lam (2 n^κ) ≤ κ(⌊log₂ n⌋ + 1) + 3`. -/
theorem Lam_pow_le (n κ : ℕ) : Lam (2 * n ^ κ) ≤ κ * (Nat.log 2 n + 1) + 3 := by
  have hn : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
  refine Nat.succ_le_succ ((Nat.log_mono_right ?_).trans_eq
    (Nat.log_pow (by norm_num) (κ * (Nat.log 2 n + 1) + 2)))
  calc 2 * (2 * n ^ κ) ≤ 2 * (2 * (2 ^ (Nat.log 2 n + 1)) ^ κ) := by gcongr
    _ = 2 ^ (κ * (Nat.log 2 n + 1) + 2) := by rw [← pow_mul, mul_comm κ]; ring

/-- The number of binary digits is a polylogarithm. -/
theorem softO_Lam (κ : ℕ) : SoftOSqrtPow (fun n => Lam (2 * n ^ κ)) 0 := by
  unfold Lam
  growth_sqrt []

/-- The number of primes that we want to choose from is `√n` times a polylogarithm. -/
theorem softO_wPar (κ : ℕ) : SoftOSqrtPow (fun n => wPar n (2 * n ^ κ) + 1) 1 := by
  unfold wPar
  growth_sqrt [softO_Lam κ]

/-- **The bound on the primes is `√n` times a polylogarithm.** -/
theorem softO_mPar (κ : ℕ) : SoftOSqrtPow (fun n => mPar n (2 * n ^ κ)) 1 := by
  unfold mPar
  growth_sqrt [softO_wPar κ]

/-- The instances are not empty arrays. -/
theorem one_le_lenOf (κ n : ℕ) : 1 ≤ lenOf κ n :=
  Nat.succ_le_of_lt (by unfold lenOf mPar; positivity)

/-! ## Correctness, the number of instances, their entries, and the count for the searches -/

/-- **The number of instances is at most `numBound κ n`.** -/
theorem length_instances_pow_le (n κ : ℕ) (hn : 2 ≤ n) (x : Fin n → ℤ) :
    (instances n (n ^ κ) x).length ≤ numBound κ n := by
  have hlog : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
  have hΛ : Lam (2 * n ^ κ) ≤ (κ + 2) * (Nat.log 2 n + 1) :=
    (Lam_pow_le n κ).trans (by rw [add_mul]; omega)
  have hone : 1 ≤ ((κ + 2) * (Nat.log 2 n + 1)) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  calc (instances n (n ^ κ) x).length
      ≤ (2 * Lam (2 * n ^ κ) ^ 2 + 2) * (2 * Nat.log 2 n + 2) ^ 5 := length_instances_le ..
    _ ≤ (2 * ((κ + 2) * (Nat.log 2 n + 1)) ^ 2 + 2 * ((κ + 2) * (Nat.log 2 n + 1)) ^ 2) *
        (2 * Nat.log 2 n + 2) ^ 5 := by gcongr; omega
    _ = numBound κ n := by unfold numBound; ring

section input

variable {κ n : ℕ} {x : Fin n → ℤ}

/-- **The searches look at no more than `workBound κ n` pairs.**  This bounds the count
`scanPairs`, which we define; it is not a running time. -/
theorem scanPairs_pow_le (hn : 2 ≤ n) (hx : ∀ i, |x i| ≤ (n : ℤ) ^ κ) :
    scanPairs n (n ^ κ) x ≤ workBound κ n :=
  (scanPairs_le (by omega) (by exact_mod_cast hx)).trans
    (Nat.mul_le_mul_right _ (length_instances_pow_le n κ hn x))

/-- **The entries of the instances have absolute value at most `120 n^κ + 40`.** -/
theorem abs_instances_pow_le (hn : 2 ≤ n) (hx : ∀ i, |x i| ≤ (n : ℤ) ^ κ) {y : ℕ → ℤ}
    (hy : y ∈ instances n (n ^ κ) x) (u : ℕ) : |y u| ≤ 120 * (n : ℤ) ^ κ + 40 := by
  exact_mod_cast abs_instances_le (by omega) (by exact_mod_cast hx) hy u

/-- `Convolution3SUM` on the first `N` cells of an array `y : ℕ → ℤ` is the problem
`ConvOne N y`. -/
theorem convolution3SUM_iff_convOne (N : ℕ) (y : ℕ → ℤ) :
    Convolution3SUM (fun i : Fin N => y i) ↔ ConvOne N y :=
  ⟨fun ⟨i, j, h, e⟩ => ⟨i, j, h, e⟩, fun ⟨u, v, h, e⟩ => ⟨⟨u, by omega⟩, ⟨v, by omega⟩, h, e⟩⟩

/-- **The reduction is correct**: three of the numbers, at different positions, sum to 0 iff one of
the instances, read at the length `lenOf κ n`, is a yes-instance of Convolution-3SUM. -/
theorem threeSum_iff_exists_convolution3SUM (hn : 2 ≤ n) (hx : ∀ i, |x i| ≤ (n : ℤ) ^ κ) :
    ThreeSum x ↔
      ∃ y ∈ instances n (n ^ κ) x, Convolution3SUM fun i : Fin (lenOf κ n) => y i := by
  simp only [convolution3SUM_iff_convOne]
  -- `lenOf κ n` is `8 m²` by definition
  exact instances_correct n (n ^ κ) (by omega) x (by exact_mod_cast hx)

end input

/-! ## The three bounds in asymptotic form -/

/-- The bound on the number of instances, in the calculus. -/
private theorem softO_numBound (κ : ℕ) : SoftOSqrtPow (numBound κ) 0 := by
  unfold numBound
  growth_sqrt []

/-- The bound on the number of instances is a polylogarithm. -/
theorem isPowPolylog_numBound (κ : ℕ) : IsPowPolylog (fun n => (numBound κ n : ℝ)) 0 :=
  (softO_numBound κ).isPowPolylog (by norm_num)

/-- The length of the instances is `n` times a polylogarithm. -/
theorem isPowPolylog_lenOf (κ : ℕ) : IsPowPolylog (fun n => (lenOf κ n : ℝ)) 1 :=
  SoftOSqrtPow.isPowPolylog (i := 2) (by unfold lenOf; growth_sqrt [softO_mPar κ]) (by norm_num)

/-- The bound on the number of pairs that the searches look at is `n^{3/2}` times a polylogarithm.
It bounds a count of pairs, not a running time. -/
theorem isPowPolylog_workBound (κ : ℕ) : IsPowPolylog (fun n => (workBound κ n : ℝ)) (3 / 2) :=
  SoftOSqrtPow.isPowPolylog (i := 3)
    (by unfold workBound; growth_sqrt [softO_numBound κ, softO_mPar κ]) (by norm_num)

end ChanHe

end ThreeSumApsp

end
end

section

/-!
# The recursion tree of the reduction from 3SUM to Convolution-3SUM

Theorem 21(a), after [CH20, Theorem 5.1].
nodes(f, s₁, l₁, s₂, l₂, s₃, l₃, cx, fr) runs through the first f levels of the recursion tree whose
root is the triple of sets at s₁, s₂, s₃ (`ChanHe.nodes`), depth first, and asks a solver of
Convolution-3SUM for the one-array instance of each node.  It returns 1 if one of the answers is
yes, and 0 if not (`nodes_spec`, by induction on f).

The text of the procedure is cut into parts, with a lemma for each.
* The parameters are read from a block in the memory (`nodesParams_ends`).
* At a node the procedure computes the modulus, writes the array at the free pointer and calls the
  solver (`nodesOwn_ends`, `c3_meets`).
* For each of the three sets in turn it writes the heavy elements of the set at the free pointer,
  where the array is no longer needed, and calls itself with the heavy elements in place of the set
  (`nodesChild₁_ends`, `nodesChild₂_ends`, `nodesChild₃_ends`; the child meets what the procedure
  assumes by `NodesPre.child₁`, `child₂`, `child₃`).
* The answer is yes if one of the four answers is (`nodesAnswer_ends`, `NodeArgs.yes_succ`).
The parts are put together in `nodesMain_ends`; the time is `tNodes_succ_le`.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Pure facts -/

/-- Convolution-3SUM holds of the list of the first `N` cells of an array if and only if `ConvOne N`
holds of the array. -/
theorem conv_range_iff (N : ℕ) (y : ℕ → ℤ) :
    Convolution3SUM (vecOf N ((List.range N).map y)) ↔ ConvOne N y := by
  have : vecOf N ((List.range N).map y) = fun i : Fin N => y i := by
    funext i
    unfold vecOf
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [this]
  exact convolution3SUM_iff_convOne N y

/-- One of four answers is yes if and only if their sum is positive. -/
theorem flag_sum_pos (a b c e : Prop) : 0 < flag a + flag b + flag c + flag e ↔ a ∨ b ∨ c ∨ e := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases he : e <;>
    simp [flag_of, flag_of_not, ha, hb, hc, he]

/-- The number of binary digits of the labels is at most V + 2. -/
theorem lam_le (V : ℕ) : Lam V ≤ V + 2 := by
  unfold Lam
  rcases Nat.eq_zero_or_pos V with rfl | h
  · simp
  · have : Nat.log 2 (2 * V) = Nat.log 2 V + 1 := by
      rw [Nat.mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    have h2 : Nat.log 2 V < V := Nat.log_lt_self 2 (by omega)
    omega

/-! ## The procedure -/

namespace NodesLocals

/-- The local variables of nodes: the arguments f, s₁, l₁, s₂, l₂, s₃, l₃, cx, fr; the parameters V,
m, Λ, np, pr, cnt, read from the block at cx; the modulus M; the length 8m² of the array; the free
pointer behind the array; the result of nodeArray, which is not used; the answer of the solver; and
for each of the three children the number of heavy elements and the answer.  At the end local 0
receives the result, as in every procedure. -/
abbrev LEVELS : ℕ := 0
@[inherit_doc LEVELS] abbrev SET1 : ℕ := 1
@[inherit_doc LEVELS] abbrev LEN1 : ℕ := 2
@[inherit_doc LEVELS] abbrev SET2 : ℕ := 3
@[inherit_doc LEVELS] abbrev LEN2 : ℕ := 4
@[inherit_doc LEVELS] abbrev SET3 : ℕ := 5
@[inherit_doc LEVELS] abbrev LEN3 : ℕ := 6
@[inherit_doc LEVELS] abbrev CTX : ℕ := 7
@[inherit_doc LEVELS] abbrev FREE : ℕ := 8
@[inherit_doc LEVELS] abbrev VMAX : ℕ := 9
@[inherit_doc LEVELS] abbrev MMAX : ℕ := 10
@[inherit_doc LEVELS] abbrev LAM : ℕ := 11
@[inherit_doc LEVELS] abbrev NPRIMES : ℕ := 12
@[inherit_doc LEVELS] abbrev PRIMES : ℕ := 13
@[inherit_doc LEVELS] abbrev CNT : ℕ := 14
@[inherit_doc LEVELS] abbrev MOD : ℕ := 15
@[inherit_doc LEVELS] abbrev LEN : ℕ := 16
@[inherit_doc LEVELS] abbrev FR2 : ℕ := 17
@[inherit_doc LEVELS] abbrev RES : ℕ := 18
@[inherit_doc LEVELS] abbrev ANS0 : ℕ := 19
@[inherit_doc LEVELS] abbrev HEAVY1 : ℕ := 20
@[inherit_doc LEVELS] abbrev ANS1 : ℕ := 21
@[inherit_doc LEVELS] abbrev HEAVY2 : ℕ := 22
@[inherit_doc LEVELS] abbrev ANS2 : ℕ := 23
@[inherit_doc LEVELS] abbrev HEAVY3 : ℕ := 24
@[inherit_doc LEVELS] abbrev ANS3 : ℕ := 25

end NodesLocals

open NodesLocals in
/-- The parameters are read from the block at cx. -/
def nodesParams : Stmt :=
  .set VMAX (M (v CTX)) ;;
  .set MMAX (M (v CTX +' k 1)) ;;
  .set LAM (M (v CTX +' k 2)) ;;
  .set NPRIMES (M (v CTX +' k 3)) ;;
  .set PRIMES (M (v CTX +' k 4)) ;;
  .set CNT (M (v CTX +' k 5))

open NodesLocals in
/-- The node itself: its modulus, its array at the free pointer, and the answer of the solver. -/
def nodesOwn (pMod pArr pC3 : ℕ) : Stmt :=
  .call pMod
      [v SET1, v LEN1, v SET2, v LEN2, v SET3, v LEN3, v LAM, v NPRIMES, v PRIMES, v CNT, v FREE]
      MOD ;;
  .set LEN (k 8 *' (v MMAX *' v MMAX)) ;;
  .set FR2 (v FREE +' v LEN) ;;
  .call pArr
      [v MOD, v SET1, v LEN1, v SET2, v LEN2, v SET3, v LEN3, v VMAX, v MMAX, v FREE, v CNT, v FR2]
      RES ;;
  .call pC3 [v LEN, k 60 *' v VMAX +' k 40, v FREE, v FR2] ANS0

open NodesLocals in
/-- The first child: the heavy elements of the first set are written at the free pointer, and the
procedure calls itself with them in place of the first set. -/
def nodesChild₁ (pSelf pHeavy : ℕ) : Stmt :=
  .call pHeavy [v LEN1, v SET1, v MOD, v FREE, v CNT, v FREE +' v LEN1] HEAVY1 ;;
  .call pSelf
      [v LEVELS -' k 1, v FREE, v HEAVY1, v SET2, v LEN2, v SET3, v LEN3, v CTX, v FREE +' v LEN1]
      ANS1

open NodesLocals in
/-- The second child. -/
def nodesChild₂ (pSelf pHeavy : ℕ) : Stmt :=
  .call pHeavy [v LEN2, v SET2, v MOD, v FREE, v CNT, v FREE +' v LEN2] HEAVY2 ;;
  .call pSelf
      [v LEVELS -' k 1, v SET1, v LEN1, v FREE, v HEAVY2, v SET3, v LEN3, v CTX, v FREE +' v LEN2]
      ANS2

open NodesLocals in
/-- The third child. -/
def nodesChild₃ (pSelf pHeavy : ℕ) : Stmt :=
  .call pHeavy [v LEN3, v SET3, v MOD, v FREE, v CNT, v FREE +' v LEN3] HEAVY3 ;;
  .call pSelf
      [v LEVELS -' k 1, v SET1, v LEN1, v SET2, v LEN2, v FREE, v HEAVY3, v CTX, v FREE +' v LEN3]
      ANS3

open NodesLocals in
/-- The answer is yes if one of the four answers is. -/
def nodesAnswer : Stmt :=
  .ite (k 0 <' v ANS0 +' v ANS1 +' v ANS2 +' v ANS3) (.set 0 (k 1)) (.set 0 (k 0))

/-- A triple of nonempty sets with at least one level to go. -/
def nodesMain (pSelf pMod pArr pC3 pHeavy : ℕ) : Stmt :=
  nodesParams ;; nodesOwn pMod pArr pC3 ;; nodesChild₁ pSelf pHeavy ;; nodesChild₂ pSelf pHeavy ;;
  nodesChild₃ pSelf pHeavy ;; nodesAnswer

open NodesLocals in
/-- nodes(f, s₁, l₁, s₂, l₂, s₃, l₃, cx, fr), over the procedures pSelf (itself), pMod (modulus),
pArr (nodeArray), pC3 (a solver of Convolution-3SUM), pHeavy (heavy): the answer is 0 if no level is
left or one of the sets is empty. -/
def nodesBody (pSelf pMod pArr pC3 pHeavy : ℕ) : Stmt :=
  .ite (v LEVELS =' k 0) (.set 0 (k 0)) (
  .ite (v LEN1 =' k 0) (.set 0 (k 0)) (
  .ite (v LEN2 =' k 0) (.set 0 (k 0)) (
  .ite (v LEN3 =' k 0) (.set 0 (k 0)) (nodesMain pSelf pMod pArr pC3 pHeavy))))

/-- What the procedure assumes about the program: it begins with the program of a solver of
Convolution-3SUM, holds the procedure itself, and meets the specifications of the three routines
that the procedure calls. -/
structure NodesCtx (lim : Limits) (P₀ R : Program) (p pMod pArr pC3 pHeavy : ℕ) (T : ℕ → ℕ → ℕ)
    (r : ℕ → ℕ → Need) : Prop where
  solver : Solves c3Task P₀ pC3 T r
  self : (P₀ ++ R)[p]? = some (nodesBody p pMod pArr pC3 pHeavy)
  modulus : ModulusSpec lim (P₀ ++ R) pMod
  array : NodeArraySpec lim (P₀ ++ R) pArr
  heavy : HeavySpec lim (P₀ ++ R) pHeavy

/-- The number of calls of the procedure is at most three times the number of nodes, plus one. -/
theorem treeCalls_le (Q : Finset ℕ) (Λ f : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    treeCalls Q Λ f S₁ S₂ S₃ ≤ 3 * (nodes Q Λ f S₁ S₂ S₃).length + 1 := by
  induction f generalizing S₁ S₂ S₃ with
  | zero => simp [treeCalls]
  | succ f ih =>
    unfold treeCalls nodes
    split_ifs with h
    · simp
    · simp only [List.length_cons, List.length_append]
      have a := ih (ChanHe.heavy S₁ (ChanHe.modulus Q Λ S₁ S₂ S₃)) S₂ S₃
      have b := ih S₁ (ChanHe.heavy S₂ (ChanHe.modulus Q Λ S₁ S₂ S₃)) S₃
      have c := ih S₁ S₂ (ChanHe.heavy S₃ (ChanHe.modulus Q Λ S₁ S₂ S₃))
      omega

/-- The procedure is called at least once. -/
theorem one_le_treeCalls (Q : Finset ℕ) (Λ f : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    1 ≤ treeCalls Q Λ f S₁ S₂ S₃ := by
  cases f with
  | zero => simp [treeCalls]
  | succ f =>
    unfold treeCalls
    split_ifs <;> omega

/-! ## Needs and times -/

section needs

variable {r : ℕ → ℕ → Need} {fr n V m f l M : ℕ}

/-- What is allowed at a node covers what modulus needs. -/
theorem modulusNeed_ok (h : (nodesNeed r n V m (f + 1)).Ok lim fr d) :
    (modulusNeed n V m).Ok lim fr (d + 1) := by
  refine h.mono ?_ ?_ ?_ <;> simp only [nodesNeed] <;> omega

/-- What is allowed at a node covers what nodeArray needs behind the array. -/
theorem nodeArrayNeed_ok (h : (nodesNeed r n V m (f + 1)).Ok lim fr d) :
    (nodeArrayNeed n V m).Ok lim (fr + 8 * m ^ 2) (d + 1) := by
  refine h.mono ?_ ?_ ?_ <;> simp only [nodesNeed, nodeArrayNeed, modulusNeed] <;> omega

/-- What is allowed at a node covers what the solver needs behind the array. -/
theorem solverNeed_ok (h : (nodesNeed r n V m (f + 1)).Ok lim fr d) :
    (r (8 * m ^ 2) (60 * V + 40)).Ok lim (fr + 8 * m ^ 2) (d + 1) := by
  refine h.mono ?_ ?_ ?_ <;> simp only [nodesNeed] <;> omega

/-- What is allowed at a node covers what heavy needs behind its output. -/
theorem collNeed_ok (h : (nodesNeed r n V m (f + 1)).Ok lim fr d) (hl : l ≤ n) (hM : M ≤ m * m) :
    (collNeed l V M).Ok lim (fr + l) (d + 1) := by
  have hsucc : (f + 1) * n = f * n + n := by ring
  have hword := wordNeed_mono (V := V) hl hM
  refine h.mono ?_ ?_ ?_ <;> simp only [nodesNeed, collNeed, modulusNeed] <;> omega

/-- What is allowed at a node covers what a child needs behind its set of heavy elements. -/
theorem childNeed_ok (h : (nodesNeed r n V m (f + 1)).Ok lim fr d) (hl : l ≤ n) :
    (nodesNeed r n V m f).Ok lim (fr + l) (d + 1) := by
  have hsucc : (f + 1) * n = f * n + n := by ring
  refine h.mono ?_ ?_ ?_ <;> simp only [nodesNeed] <;> omega

/-- The time of resid grows with the lengths of the sets. -/
theorem tResid_mono {l n : ℕ} (h : l ≤ n) (V : ℕ) : tResid l V ≤ tResid n V := by
  unfold tResid
  gcongr

/-- The time of tally grows with the lengths of the sets. -/
theorem tTally_mono {l n : ℕ} (h : l ≤ n) : tTally l ≤ tTally n := by
  unfold tTally
  omega

/-- The time of coll grows with the lengths of the sets. -/
theorem tColl_mono {l n : ℕ} (h : l ≤ n) (V : ℕ) : tColl l V ≤ tColl n V := by
  have hresid := tResid_mono h V
  have htally := tTally_mono h
  unfold tColl
  omega

/-- The time of heavy grows with the lengths of the sets. -/
theorem tHeavy_mono {l n : ℕ} (h : l ≤ n) (V : ℕ) : tHeavy l V ≤ tHeavy n V := by
  have hresid := tResid_mono h V
  have htally := tTally_mono h
  unfold tHeavy
  omega

/-- The time of modulus grows with the lengths of the sets. -/
theorem tModulus_mono {l₁ l₂ l₃ n : ℕ} (h₁ : l₁ ≤ n) (h₂ : l₂ ≤ n) (h₃ : l₃ ≤ n) (np V : ℕ) :
    tModulus np l₁ l₂ l₃ V ≤ tModulus np n n n V := by
  have hcoll₁ := tColl_mono h₁ V
  have hcoll₂ := tColl_mono h₂ V
  have hcoll₃ := tColl_mono h₃ V
  have hsearch : tSearch np l₁ l₂ l₃ V ≤ tSearch np n n n V :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  unfold tModulus
  omega

/-- The time of nodeArray grows with the lengths of the sets. -/
theorem tNodeArray_mono {l₁ l₂ l₃ n : ℕ} (h₁ : l₁ ≤ n) (h₂ : l₂ ≤ n) (h₃ : l₃ ≤ n) (m V : ℕ) :
    tNodeArray m l₁ l₂ l₃ V ≤ tNodeArray m n n n V := by
  have hresid₁ := tResid_mono h₁ V
  have hresid₂ := tResid_mono h₂ V
  have hresid₃ := tResid_mono h₃ V
  have htally₁ := tTally_mono h₁
  have htally₂ := tTally_mono h₂
  have htally₃ := tTally_mono h₃
  unfold tNodeArray
  omega

end needs

/-! ## The parts of the procedure -/

section parts

variable {P₀ R : Program} {p pMod pArr pC3 pHeavy : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
  {a : NodeArgs} {Λ cx f Mo : ℕ} {μ μ₀ μ' : ℕ → ℤ}

/-- What the limits allow at a node: an address fits in a word; behind the free pointer there is
room for a set and the array; the number of levels is at most the number of cells, so that it fits
in a word; the numbers up to 64 (V + 1) and 64 (m² + 1) fit in a word; and one more level of calls
is allowed. -/
structure NodesFits (lim : Limits) (d fr n V m f : ℕ) : Prop where
  space_le : (lim.space : ℤ) ≤ lim.word
  room : fr + n + 8 * (m * m) ≤ lim.space
  levels : f ≤ lim.space
  wordV : 64 * ((V : ℤ) + 1) ≤ lim.word
  wordM : 64 * ((m : ℤ) * m + 1) ≤ lim.word
  depth : d < lim.depth

/-- What the procedure assumes provides what the limits have to allow at a node. -/
theorem NodesPre.fits (H : NodesPre lim r μ a Λ cx (f + 1) d) (hn : 1 ≤ a.n) :
    NodesFits lim d a.fr a.n a.V a.m f := by
  have hcells := H.ok.cells
  have hdepth := H.ok.depth
  have hword : ((wordNeed a.n a.V (a.m * a.m) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast le_max_left _ _) H.ok.word
  simp only [nodesNeed] at hcells hdepth
  have hlevels : f ≤ f * a.n := Nat.le_mul_of_pos_right f hn
  have hsucc : (f + 1) * a.n = f * a.n + a.n := by ring
  have hsq : a.m ^ 2 = a.m * a.m := pow_two a.m
  have hone : 1 ≤ (a.n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨H.ok.space, by omega, by omega, ?_, ?_, by omega⟩
  · simpa using mul_le_word (x := 1) (y := 1) (z := 64 * (a.V + 1)) hword hone (by omega) le_rfl
  · have h := mul_le_word (x := 1) (y := a.m * a.m + 1) (z := 64) hword hone le_rfl (by omega)
    push_cast at h
    linarith

/-- The first child of a node meets what the procedure assumes, with one level less.  μ₀, μ and μ'
are the memories when the procedure is called, before heavy, and after heavy. -/
theorem NodesPre.child₁ (H : NodesPre lim r μ₀ a Λ cx (f + 1) d) (kept : Kept μ₀ μ a.fr)
    (hk : KeptBut μ μ' (a.fr + a.X₁.len) a.fr a.X₁.len)
    (hs : SetAt μ' a.fr #(ChanHe.heavy a.X₁.set Mo) (ChanHe.heavy a.X₁.set Mo)) :
    NodesPre lim r μ' (a.child₁ Mo) Λ cx f (d + 1) :=
  { H with
    mem := (H.mem.kept kept).child₁ hk hs
    ctx := H.ctx.kept H.belowCtx (kept.then hk fun b hb => by omega)
    belowCtx := H.belowCtx.trans (Nat.le_add_right _ _)
    ok := childNeed_ok H.ok H.mem.set₁.le }

/-- The second child of a node meets what the procedure assumes, with one level less. -/
theorem NodesPre.child₂ (H : NodesPre lim r μ₀ a Λ cx (f + 1) d) (kept : Kept μ₀ μ a.fr)
    (hk : KeptBut μ μ' (a.fr + a.X₂.len) a.fr a.X₂.len)
    (hs : SetAt μ' a.fr #(ChanHe.heavy a.X₂.set Mo) (ChanHe.heavy a.X₂.set Mo)) :
    NodesPre lim r μ' (a.child₂ Mo) Λ cx f (d + 1) :=
  { H with
    mem := (H.mem.kept kept).child₂ hk hs
    ctx := H.ctx.kept H.belowCtx (kept.then hk fun b hb => by omega)
    belowCtx := H.belowCtx.trans (Nat.le_add_right _ _)
    ok := childNeed_ok H.ok H.mem.set₂.le }

/-- The third child of a node meets what the procedure assumes, with one level less. -/
theorem NodesPre.child₃ (H : NodesPre lim r μ₀ a Λ cx (f + 1) d) (kept : Kept μ₀ μ a.fr)
    (hk : KeptBut μ μ' (a.fr + a.X₃.len) a.fr a.X₃.len)
    (hs : SetAt μ' a.fr #(ChanHe.heavy a.X₃.set Mo) (ChanHe.heavy a.X₃.set Mo)) :
    NodesPre lim r μ' (a.child₃ Mo) Λ cx f (d + 1) :=
  { H with
    mem := (H.mem.kept kept).child₃ hk hs
    ctx := H.ctx.kept H.belowCtx (kept.then hk fun b hb => by omega)
    belowCtx := H.belowCtx.trans (Nat.le_add_right _ _)
    ok := childNeed_ok H.ok H.mem.set₃.le }

/-- The node with the modulus `Mo`. -/
abbrev NodeArgs.node (a : NodeArgs) (Mo : ℕ) : Node := ⟨a.X₁.set, a.X₂.set, a.X₃.set, Mo⟩

/-- The list of the local variables of nodes: the arguments, with x for the number of levels; the
parameters that are read from the block at cx; and the list t of what has been computed since. -/
@[simp] abbrev nodesLocals (x : ℤ) (a : NodeArgs) (Λ cx : ℕ) (t : List ℤ) : List ℤ :=
  x :: a.sets ++ [(cx : ℤ), a.fr, a.V, a.m, Λ, a.np, a.pr, a.cnt] ++ t

/-- **The parameters** are read from the block at cx. -/
theorem nodesParams_ends (hctx : CtxAt μ cx a.V a.m Λ a.np a.pr a.cnt) (hcx : cx + 6 ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) {x : ℤ} :
    Ends lim P d nodesParams ⟨frame (x :: a.sets ++ [(cx : ℤ), a.fr]), μ⟩ 28 fun σ' =>
      σ' = ⟨frame (nodesLocals x a Λ cx []), μ⟩ := by
  have hV : μ cx = a.V := by simpa using hctx 0 (by simp)
  have hm : μ (cx + 1) = a.m := by simpa using hctx 1 (by simp)
  have hΛ : μ (cx + 2) = Λ := by simpa using hctx 2 (by simp)
  have hnp : μ (cx + 3) = a.np := by simpa using hctx 3 (by simp)
  have hpr : μ (cx + 4) = a.pr := by simpa using hctx 4 (by simp)
  have hcnt : μ (cx + 5) = a.cnt := by simpa using hctx 5 (by simp)
  -- the address cx + j as a natural number
  have haddr : ∀ j : ℤ, 0 ≤ j → ((cx : ℤ) + j).toNat = cx + j.toNat := fun j hj => by omega
  -- V := mem[cx]; m := mem[cx + 1]; Λ := mem[cx + 2]
  light_set a.V using hV
  light_set a.m using hm
  light_set Λ using haddr, hΛ
  -- np := mem[cx + 3]; pr := mem[cx + 4]; cnt := mem[cx + 5]
  light_set a.np using haddr, hnp
  light_set a.pr using haddr, hpr
  light_set a.cnt using haddr, hcnt
  rfl

/-- The solver of Convolution-3SUM, called for the array of a node at the free pointer. -/
theorem c3_meets (hsol : Solves c3Task P₀ pC3 T r) (hV : 1 ≤ a.V) (hm : 1 ≤ a.m)
    (hN : NodeMem μ₀ a) (harr : ∀ u < 8 * a.m ^ 2, μ (a.fr + u) = (a.node Mo).oneArray a.V u)
    (hok : (r (8 * a.m ^ 2) (60 * a.V + 40)).Ok lim (a.fr + 8 * a.m ^ 2) d) :
    Meets lim (P₀ ++ R) pC3 d
      [(8 * a.m ^ 2 : ℕ), (60 * a.V + 40 : ℕ), a.fr, (a.fr + 8 * a.m ^ 2 : ℕ)] μ
      (T (8 * a.m ^ 2) (60 * a.V + 40)) fun res μ' =>
        res = flag (ConvOne (8 * a.m ^ 2) ((a.node Mo).oneArray a.V)) ∧
          Kept μ μ' (a.fr + 8 * a.m ^ 2) := by
  have hpos : 1 ≤ a.m ^ 2 := Nat.one_le_pow _ _ hm
  refine (hsol.meets R (⟨8 * a.m ^ 2, 60 * a.V + 40, a.fr,
    (List.range (8 * a.m ^ 2)).map fun u => (a.node Mo).oneArray a.V u⟩ : VecInst)
    (a.fr + 8 * a.m ^ 2) ⟨?_, ?_, by simp, ?_, ?_, le_rfl⟩ hok).mono le_rfl ?_
  · -- the length is positive
    change 1 ≤ 8 * a.m ^ 2
    omega
  · -- the bound is positive
    change 1 ≤ 60 * a.V + 40
    omega
  · -- the list stands at fr
    intro u hu
    simp [harr u (by simpa using hu)]
  · -- its entries are bounded
    intro e he
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 he
    have := Node.abs_oneArray_le (ν := a.node Mo) hN.set₁.bdd hN.set₂.bdd hN.set₃.bdd u
    push_cast
    exact this
  · rintro _ μ' ⟨rfl, kept⟩
    exact ⟨flag_congr (conv_range_iff _ _), kept⟩

/-- **The node itself**: the modulus is computed, the array is written at the free pointer, and the
solver answers for it. -/
theorem nodesOwn_ends (C : NodesCtx lim P₀ R p pMod pArr pC3 pHeavy T r)
    (H : NodesPre lim r μ a Λ cx (f + 1) d) (hn : 1 ≤ a.n)
    (hMo : Mo = ChanHe.modulus (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set) (hM1 : 1 ≤ Mo)
    (hM : Mo ≤ a.m * a.m) {x : ℤ} :
    Ends lim (P₀ ++ R) d (nodesOwn pMod pArr pC3) ⟨frame (nodesLocals x a Λ cx []), μ⟩
      (47 + tModulus a.np a.X₁.len a.X₂.len a.X₃.len a.V +
        tNodeArray a.m a.X₁.len a.X₂.len a.X₃.len a.V + T (8 * a.m ^ 2) (60 * a.V + 40))
      fun σ' => ∃ (y : ℤ) (μ' : ℕ → ℤ), Kept μ μ' a.fr ∧
        σ' = ⟨frame (nodesLocals x a Λ cx [Mo, (8 * a.m ^ 2 : ℕ), (a.fr + 8 * a.m ^ 2 : ℕ), y,
          flag (ConvOne (8 * a.m ^ 2) ((a.node Mo).oneArray a.V))]), μ'⟩ := by
  have hfits := H.fits hn
  have hroom := hfits.room
  light_facts hfits
  have hsq : a.m ^ 2 = a.m * a.m := pow_two a.m
  have hnonneg : (0 : ℤ) ≤ (a.m : ℤ) * a.m := by positivity
  -- M := modulus(s₁, l₁, s₂, l₂, s₃, l₃, Λ, np, pr, cnt, fr)
  light_call (C.modulus a Λ μ H.mem (H.lam ▸ lam_le a.V) (d + 1) (modulusNeed_ok H.ok))
    with _ μ₁ ⟨rfl, kept₁⟩
  rw [← hMo]
  -- len := 8 * (m * m); fr' := fr + len
  light_set (8 * a.m ^ 2 : ℕ) using hsq
  light_set (a.fr + 8 * a.m ^ 2 : ℕ) using hsq
  -- nodeArray(M, s₁, l₁, s₂, l₂, s₃, l₃, V, m, fr, cnt, fr')
  light_call (C.array (a.push (8 * a.m ^ 2)) Mo a.fr μ₁ ((H.mem.kept kept₁).push .refl) hM1 hM
    ⟨le_rfl, Or.inr H.mem.set₁.below, Or.inr H.mem.set₂.below, Or.inr H.mem.set₃.below,
      Or.inr H.mem.envOk.belowCnt⟩ (d + 1) (nodeArrayNeed_ok H.ok))
    with y μ₂ ⟨harr, (kept₂ : KeptBut μ₁ μ₂ (a.fr + 8 * a.m ^ 2) a.fr (8 * a.m ^ 2))⟩
  -- a₀ := c3(len, 60 V + 40, fr, fr')
  light_call (c3_meets C.solver H.V_pos H.m_pos H.mem harr (solverNeed_ok H.ok))
    with _ μ₃ ⟨rfl, kept₃⟩
  exact ⟨y, μ₃, (kept₁.then kept₂ fun b hb => by omega).then kept₃ fun b hb => by omega, rfl⟩

/-- **The first child.**  Started in a memory μ that agrees below fr with the memory μ₀ in which the
procedure was called, the part leaves the number of heavy elements of the first set and the answer
for the child in HEAVY1 and ANS1, and changes no cell below fr.  x, y, z are the values of LEN, FR2,
RES, which are no longer used. -/
theorem nodesChild₁_ends (C : NodesCtx lim P₀ R p pMod pArr pC3 pHeavy T r)
    (ih : NodesSpecAt lim (P₀ ++ R) p T r f) (H : NodesPre lim r μ₀ a Λ cx (f + 1) d)
    (hn : 1 ≤ a.n) (kept : Kept μ₀ μ a.fr) (hM1 : 1 ≤ Mo) (hM : Mo ≤ a.m * a.m)
    {x y z a₀ : ℤ} :
    Ends lim (P₀ ++ R) d (nodesChild₁ p pHeavy)
      ⟨frame (nodesLocals (f + 1 : ℕ) a Λ cx [Mo, x, y, z, a₀]), μ⟩
      (25 + tHeavy a.X₁.len a.V + tNodes T a.n a.V a.m a.np ((a.child₁ Mo).calls Λ f))
      fun σ' => ∃ μ' : ℕ → ℤ, Kept μ₀ μ' a.fr ∧
        σ' = ⟨frame (nodesLocals (f + 1 : ℕ) a Λ cx [Mo, x, y, z, a₀,
          #(ChanHe.heavy a.X₁.set Mo), flag ((a.child₁ Mo).Yes Λ f)]), μ'⟩ := by
  have hfits := H.fits hn
  have hroom := hfits.room
  have hX := (H.mem.kept kept).set₁
  have hle := hX.le
  light_facts hfits
  -- h₁ := heavy(l₁, s₁, M, fr, cnt, fr + l₁)
  light_call (C.heavy (d + 1) (a.fr + a.X₁.len) _ _ _ _ a.fr _ _ _ μ
    ((hX.push .refl).bucket ((H.mem.kept kept).envOk.push .refl) hM1 hM)
    ⟨le_rfl, Or.inl hX.below, Or.inr H.mem.envOk.belowCnt⟩ (collNeed_ok H.ok hle hM))
    with _ μ₁ ⟨rfl, hset, kept₁⟩
  -- a₁ := nodes(F - 1, fr, h₁, s₂, l₂, s₃, l₃, cx, fr + l₁), where the local LEVELS holds f + 1
  light_call (ih (a.child₁ Mo) Λ cx μ₁ (d + 1) (H.child₁ kept kept₁ hset))
    with _ μ₂ ⟨rfl, (kept₂ : Kept μ₁ μ₂ (a.fr + a.X₁.len))⟩
  exact ⟨μ₂, (kept.then kept₁ fun b hb => by omega).then kept₂ fun b hb => by omega, rfl⟩

/-- **The second child**: as for the first, with HEAVY2 and ANS2. -/
theorem nodesChild₂_ends (C : NodesCtx lim P₀ R p pMod pArr pC3 pHeavy T r)
    (ih : NodesSpecAt lim (P₀ ++ R) p T r f) (H : NodesPre lim r μ₀ a Λ cx (f + 1) d)
    (hn : 1 ≤ a.n) (kept : Kept μ₀ μ a.fr) (hM1 : 1 ≤ Mo) (hM : Mo ≤ a.m * a.m)
    {x y z a₀ h₁ a₁ : ℤ} :
    Ends lim (P₀ ++ R) d (nodesChild₂ p pHeavy)
      ⟨frame (nodesLocals (f + 1 : ℕ) a Λ cx [Mo, x, y, z, a₀, h₁, a₁]), μ⟩
      (25 + tHeavy a.X₂.len a.V + tNodes T a.n a.V a.m a.np ((a.child₂ Mo).calls Λ f))
      fun σ' => ∃ μ' : ℕ → ℤ, Kept μ₀ μ' a.fr ∧
        σ' = ⟨frame (nodesLocals (f + 1 : ℕ) a Λ cx [Mo, x, y, z, a₀, h₁, a₁,
          #(ChanHe.heavy a.X₂.set Mo), flag ((a.child₂ Mo).Yes Λ f)]), μ'⟩ := by
  have hfits := H.fits hn
  have hroom := hfits.room
  have hX := (H.mem.kept kept).set₂
  have hle := hX.le
  light_facts hfits
  -- h₂ := heavy(l₂, s₂, M, fr, cnt, fr + l₂)
  light_call (C.heavy (d + 1) (a.fr + a.X₂.len) _ _ _ _ a.fr _ _ _ μ
    ((hX.push .refl).bucket ((H.mem.kept kept).envOk.push .refl) hM1 hM)
    ⟨le_rfl, Or.inl hX.below, Or.inr H.mem.envOk.belowCnt⟩ (collNeed_ok H.ok hle hM))
    with _ μ₁ ⟨rfl, hset, kept₁⟩
  -- a₂ := nodes(F - 1, s₁, l₁, fr, h₂, s₃, l₃, cx, fr + l₂), where the local LEVELS holds f + 1
  light_call (ih (a.child₂ Mo) Λ cx μ₁ (d + 1) (H.child₂ kept kept₁ hset))
    with _ μ₂ ⟨rfl, (kept₂ : Kept μ₁ μ₂ (a.fr + a.X₂.len))⟩
  exact ⟨μ₂, (kept.then kept₁ fun b hb => by omega).then kept₂ fun b hb => by omega, rfl⟩

/-- **The third child**: as for the first, with HEAVY3 and ANS3. -/
theorem nodesChild₃_ends (C : NodesCtx lim P₀ R p pMod pArr pC3 pHeavy T r)
    (ih : NodesSpecAt lim (P₀ ++ R) p T r f) (H : NodesPre lim r μ₀ a Λ cx (f + 1) d)
    (hn : 1 ≤ a.n) (kept : Kept μ₀ μ a.fr) (hM1 : 1 ≤ Mo) (hM : Mo ≤ a.m * a.m)
    {x y z a₀ h₁ a₁ h₂ a₂ : ℤ} :
    Ends lim (P₀ ++ R) d (nodesChild₃ p pHeavy)
      ⟨frame (nodesLocals (f + 1 : ℕ) a Λ cx [Mo, x, y, z, a₀, h₁, a₁, h₂, a₂]), μ⟩
      (25 + tHeavy a.X₃.len a.V + tNodes T a.n a.V a.m a.np ((a.child₃ Mo).calls Λ f))
      fun σ' => ∃ μ' : ℕ → ℤ, Kept μ₀ μ' a.fr ∧
        σ' = ⟨frame (nodesLocals (f + 1 : ℕ) a Λ cx [Mo, x, y, z, a₀, h₁, a₁, h₂, a₂,
          #(ChanHe.heavy a.X₃.set Mo), flag ((a.child₃ Mo).Yes Λ f)]), μ'⟩ := by
  have hfits := H.fits hn
  have hroom := hfits.room
  have hX := (H.mem.kept kept).set₃
  have hle := hX.le
  light_facts hfits
  -- h₃ := heavy(l₃, s₃, M, fr, cnt, fr + l₃)
  light_call (C.heavy (d + 1) (a.fr + a.X₃.len) _ _ _ _ a.fr _ _ _ μ
    ((hX.push .refl).bucket ((H.mem.kept kept).envOk.push .refl) hM1 hM)
    ⟨le_rfl, Or.inl hX.below, Or.inr H.mem.envOk.belowCnt⟩ (collNeed_ok H.ok hle hM))
    with _ μ₁ ⟨rfl, hset, kept₁⟩
  -- a₃ := nodes(F - 1, s₁, l₁, s₂, l₂, fr, h₃, cx, fr + l₃), where the local LEVELS holds f + 1
  light_call (ih (a.child₃ Mo) Λ cx μ₁ (d + 1) (H.child₃ kept kept₁ hset))
    with _ μ₂ ⟨rfl, (kept₂ : Kept μ₁ μ₂ (a.fr + a.X₃.len))⟩
  exact ⟨μ₂, (kept.then kept₁ fun b hb => by omega).then kept₂ fun b hb => by omega, rfl⟩

/-- **The answer** is yes if one of the four answers is.  The lemma is stated for arbitrary locals,
so that the 26 values need not be listed; for a state that is written as a list, hloc holds by
definition and determines the four statements. -/
theorem nodesAnswer_ends {loc : ℕ → ℤ} {R₀ R₁ R₂ R₃ : Prop} (hword : (4 : ℤ) ≤ lim.word)
    (hloc : loc NodesLocals.ANS0 = flag R₀ ∧ loc NodesLocals.ANS1 = flag R₁ ∧
      loc NodesLocals.ANS2 = flag R₂ ∧ loc NodesLocals.ANS3 = flag R₃ := by
      exact ⟨rfl, rfl, rfl, rfl⟩) :
    Ends lim P d nodesAnswer ⟨loc, μ⟩ 12 fun σ' =>
      σ'.loc 0 = flag (R₀ ∨ R₁ ∨ R₂ ∨ R₃) ∧ σ'.mem = μ := by
  obtain ⟨e₀, e₁, e₂, e₃⟩ := hloc
  have f₀ := flag_mem R₀
  have f₁ := flag_mem R₁
  have f₂ := flag_mem R₂
  have f₃ := flag_mem R₃
  unfold nodesAnswer
  -- if 0 < a₀ + a₁ + a₂ + a₃ then return 1 else return 0
  refine Ends.iteLast (fun hyes => ?_) (fun hno => ?_) (by light_side [e₀, e₁, e₂, e₃])
  · have hpos : 0 < flag R₀ + flag R₁ + flag R₂ + flag R₃ := by simpa [e₀, e₁, e₂, e₃] using hyes
    exact Ends.setLast ⟨by simp [flag_of ((flag_sum_pos _ _ _ _).1 hpos)], rfl⟩ (by simp; omega)
  · have hzero : ¬ 0 < flag R₀ + flag R₁ + flag R₂ + flag R₃ := by
      simpa [e₀, e₁, e₂, e₃] using hno
    exact Ends.setLast ⟨by simp [flag_of_not fun h => hzero ((flag_sum_pos _ _ _ _).2 h)], rfl⟩
      (by simp; omega)

/-- The time of a node: its own work and the three subtrees.  The 178 steps are
28 + 47 + 3 · 25 + 12 for the parts of nodesMain and 16 for the four tests of nodesBody. -/
theorem tNodes_succ_le (hN : NodeMem μ a) (hS : ¬ (a.X₁.set = ∅ ∨ a.X₂.set = ∅ ∨ a.X₃.set = ∅))
    (hMo : Mo = ChanHe.modulus (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set) :
    178 + tModulus a.np a.X₁.len a.X₂.len a.X₃.len a.V +
      tNodeArray a.m a.X₁.len a.X₂.len a.X₃.len a.V + T (8 * a.m ^ 2) (60 * a.V + 40) +
      tHeavy a.X₁.len a.V + tHeavy a.X₂.len a.V + tHeavy a.X₃.len a.V +
      tNodes T a.n a.V a.m a.np ((a.child₁ Mo).calls Λ f) +
      tNodes T a.n a.V a.m a.np ((a.child₂ Mo).calls Λ f) +
      tNodes T a.n a.V a.m a.np ((a.child₃ Mo).calls Λ f)
    ≤ tNodes T a.n a.V a.m a.np (a.calls Λ (f + 1)) := by
  have hmod := tModulus_mono hN.set₁.le hN.set₂.le hN.set₃.le a.np a.V
  have harr := tNodeArray_mono hN.set₁.le hN.set₂.le hN.set₃.le a.m a.V
  have hheavy₁ := tHeavy_mono hN.set₁.le a.V
  have hheavy₂ := tHeavy_mono hN.set₂.le a.V
  have hheavy₃ := tHeavy_mono hN.set₃.le a.V
  have hcalls : a.calls Λ (f + 1) =
      1 + ((a.child₁ Mo).calls Λ f + (a.child₂ Mo).calls Λ f + (a.child₃ Mo).calls Λ f) := by
    simp [NodeArgs.calls, treeCalls, if_neg hS, ← hMo]
  rw [hcalls]
  generalize (a.child₁ Mo).calls Λ f = c₁
  generalize (a.child₂ Mo).calls Λ f = c₂
  generalize (a.child₃ Mo).calls Λ f = c₃
  simp only [tNodes]
  have hnode : tNode T a.n a.V a.m a.np = tModulus a.np a.n a.n a.n a.V +
      tNodeArray a.m a.n a.n a.n a.V + T (8 * a.m ^ 2) (60 * a.V + 40) + 3 * tHeavy a.n a.V +
      300 := rfl
  rw [show (1 + (c₁ + c₂ + c₃)) * (tNode T a.n a.V a.m a.np + 60) =
    (tNode T a.n a.V a.m a.np + 60) + c₁ * (tNode T a.n a.V a.m a.np + 60) +
    c₂ * (tNode T a.n a.V a.m a.np + 60) + c₃ * (tNode T a.n a.V a.m a.np + 60) by ring]
  omega

/-- The nodes of a tree with a nonempty root: the root and the nodes of the three subtrees. -/
theorem NodeArgs.yes_succ (hS : ¬ (a.X₁.set = ∅ ∨ a.X₂.set = ∅ ∨ a.X₃.set = ∅))
    (hMo : Mo = ChanHe.modulus (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set) :
    a.Yes Λ (f + 1) ↔ ConvOne (8 * a.m ^ 2) ((a.node Mo).oneArray a.V) ∨
      (a.child₁ Mo).Yes Λ f ∨ (a.child₂ Mo).Yes Λ f ∨ (a.child₃ Mo).Yes Λ f := by
  simp only [NodeArgs.Yes, TreeYes, NodeArgs.child₁, NodeArgs.child₂, NodeArgs.child₃, Slot.heavy,
    Env.push, nodes, if_neg hS, ← hMo, List.mem_cons, List.mem_append, or_and_right, exists_or,
    exists_eq_left, or_assoc]

/-- **A triple of nonempty sets with at least one level to go**: the parts, one after the other.
The four tests of nodesBody have taken 16 steps. -/
theorem nodesMain_ends (C : NodesCtx lim P₀ R p pMod pArr pC3 pHeavy T r)
    (ih : NodesSpecAt lim (P₀ ++ R) p T r f) (H : NodesPre lim r μ a Λ cx (f + 1) d)
    (hS : ¬ (a.X₁.set = ∅ ∨ a.X₂.set = ∅ ∨ a.X₃.set = ∅)) (hn : 1 ≤ a.n) :
    Ends lim (P₀ ++ R) d (nodesMain p pMod pArr pC3 pHeavy)
      ⟨frame (((f + 1 : ℕ) : ℤ) :: a.sets ++ [(cx : ℤ), a.fr]), μ⟩
      (tNodes T a.n a.V a.m a.np (a.calls Λ (f + 1)) - 16) fun σ' =>
      σ'.loc 0 = flag (a.Yes Λ (f + 1)) ∧ Kept μ σ'.mem a.fr := by
  obtain ⟨Mo, hMo⟩ :
      ∃ Mo, Mo = ChanHe.modulus (Nat.primesLE a.m) Λ a.X₁.set a.X₂.set a.X₃.set := ⟨_, rfl⟩
  obtain ⟨hM1, hM⟩ : 1 ≤ Mo ∧ Mo ≤ a.m * a.m := by
    have := modulus_bounds H.primes (fun q hq => Nat.prime_of_mem_primesLE hq)
      (fun q hq => Nat.le_of_mem_primesLE hq) H.mem.set₁.bdd H.mem.set₂.bdd H.mem.set₃.bdd
    rwa [← H.lam, ← hMo, pow_two] at this
  have htime := tNodes_succ_le (T := T) (f := f) H.mem hS hMo
  have hfits := H.fits hn
  have hroom := hfits.room
  light_facts H hfits
  rw [flag_congr (NodeArgs.yes_succ hS hMo)]
  -- the parameters
  light_piece (nodesParams_ends H.ctx (by omega) hfits.space_le) with _ rfl
  -- the node itself
  light_piece (nodesOwn_ends C H hn hMo hM1 hM) with _ ⟨x, μ₁, kept₁, rfl⟩
  -- the three children
  light_piece (nodesChild₁_ends C ih H hn kept₁ hM1 hM) with _ ⟨μ₂, kept₂, rfl⟩
  light_piece (nodesChild₂_ends C ih H hn kept₂ hM1 hM) with _ ⟨μ₃, kept₃, rfl⟩
  light_piece (nodesChild₃_ends C ih H hn kept₃ hM1 hM) with _ ⟨μ₄, kept₄, rfl⟩
  -- the answer
  light_piece (nodesAnswer_ends (by omega)) with _ ⟨hres, hmem⟩
  exact ⟨hres, hmem ▸ kept₄⟩

end parts

/-- **The recursion tree**: the procedure meets its specification. -/
theorem nodes_spec {P₀ R : Program} {p pMod pArr pC3 pHeavy : ℕ} {T : ℕ → ℕ → ℕ}
    {r : ℕ → ℕ → Need} (C : NodesCtx lim P₀ R p pMod pArr pC3 pHeavy T r) :
    NodesSpec lim (P₀ ++ R) p T r := by
  intro f
  induction f with
  | zero =>
    intro a Λ cx μ d H
    have hzero : (0 : ℤ) ≤ lim.word := le_trans (by positivity) H.ok.space
    -- if f = 0 then return 0
    refine .of_body C.self (Ends.iteLast (fun _ => ?_) (fun h => absurd h (by simp))
      (hT := by simp [tNodes, treeCalls]))
    exact Ends.setTo 0 ⟨by simp [flag_of_not, TreeYes, nodes], .refl⟩
      (hT := by simp [tNodes, treeCalls])
  | succ f ih =>
    intro a Λ cx μ d H
    have hzero : (0 : ℤ) ≤ lim.word := le_trans (by positivity) H.ok.space
    have htime : 60 ≤ tNodes T a.n a.V a.m a.np (a.calls Λ (f + 1)) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (one_le_treeCalls _ _ _ _ _ _))
    -- A triple with an empty set has no node.
    have hempty : (a.X₁.set = ∅ ∨ a.X₂.set = ∅ ∨ a.X₃.set = ∅) → ∀ T', 2 ≤ T' →
        Ends lim (P₀ ++ R) d (.set 0 (k 0))
          ⟨frame (((f + 1 : ℕ) : ℤ) :: a.sets ++ [(cx : ℤ), a.fr]), μ⟩ T' fun σ' =>
          σ'.loc 0 = flag (a.Yes Λ (f + 1)) ∧ Kept μ σ'.mem a.fr := fun h T' hT' =>
      Ends.setTo 0 ⟨by simp [flag_of_not, TreeYes, nodes, h], .refl⟩
    -- if f = 0, l₁ = 0, l₂ = 0 or l₃ = 0 then return 0
    refine .of_body C.self (Ends.iteLast (fun h => absurd h (by simp; omega)) fun _ => ?_)
    refine Ends.iteLast (fun h => ?_) fun h₁ => ?_
    · exact hempty (Or.inl (H.mem.set₁.set.eq_empty (by simpa using h))) _ (by light_time)
    refine Ends.iteLast (fun h => ?_) fun h₂ => ?_
    · exact hempty (Or.inr (Or.inl (H.mem.set₂.set.eq_empty (by simpa using h)))) _
        (by light_time)
    refine Ends.iteLast (fun h => ?_) fun h₃ => ?_
    · exact hempty (Or.inr (Or.inr (H.mem.set₃.set.eq_empty (by simpa using h)))) _
        (by light_time)
    have hl₁ : a.X₁.len ≠ 0 := by simpa using h₁
    have hS : ¬ (a.X₁.set = ∅ ∨ a.X₂.set = ∅ ∨ a.X₃.set = ∅) := by
      rintro (h | h | h)
      · exact hl₁ (by rw [← H.mem.set₁.set.card, h, Finset.card_empty])
      · exact h₂ (by simp [← H.mem.set₂.set.card, h])
      · exact h₃ (by simp [← H.mem.set₃.set.card, h])
    light_piece (nodesMain_ends C ih H hS (by have := H.mem.set₁.le; omega))

end Light.Sec3.ChanHe

end
end

section

/-!
# 3SUM from Convolution-3SUM: the time and the need of the host

The host s3(n, U, x, fr) has a parameter `κ` (a natural number, fixed with the program): it first
replaces the bound `U` by `max U (n^κ)`. So on all inputs with `U ≤ n^κ` it asks the
Convolution-3SUM solver for instances of one and the same length and bound, `8 m²` and
`120 n^κ + 40` with `m = mPar n (2 n^κ)`. (A running time `T N B` of an arbitrary solver need not be
monotone in `N`.)

The time is split into the host's own work and the number of calls of the solver. This file has the
definitions and one identity (`tNodes_eq`); the arithmetic (`claim_CH20_Theorem_5_1_of_host`) starts
from them.
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

/-- An upper bound on the number of calls of the recursive procedure for one three-set input. -/
def callsB (n : ℕ) : ℕ := 2 * 3 ^ fuel n

/-- The cost of one call of the recursive procedure without the call of the solver. -/
def nodeOwn (n V m np : ℕ) : ℕ := tModulus np n n n V + tNodeArray m n n n V + 3 * tHeavy n V + 360

/-- The time of the recursive procedure, split into its own work and the calls of the solver. -/
theorem tNodes_eq (T : ℕ → ℕ → ℕ) (n V m np calls : ℕ) :
    tNodes T n V m np calls = calls * (nodeOwn n V m np + T (8 * m ^ 2) (60 * V + 40)) := by
  unfold tNodes tNode nodeOwn
  ring

/-- The time of params: four logarithms and a square root. -/
def tParams (n V : ℕ) : ℕ :=
  tLog2 (2 * V) + (18 * Nat.sqrt n + 12) + tLog2 (wPar n V + 1) + tLog2 n +
    (tLog2 (Nat.log 2 n + 2) + 30) + 160

/-- The time of prep: primes, count table, a copy, sorting, distinct values, binary digits. -/
def tPrep (n Λ m : ℕ) : ℕ :=
  tPrimes m + (13 * (m * m) + 6) + (16 * n + 6) + tSort n + tDistinct n + tBits n Λ + 240

/-- The time of params and prep. -/
def tSetup (n V : ℕ) : ℕ := tParams n V + tPrep n (Lam V) (mPar n V)

/-- The number of three-set inputs. -/
def inputsB (V : ℕ) : ℕ := 2 * Lam V ^ 2 + 2

/-- The number of calls of the solver, for the bound `V = 2U`. -/
def coreCalls (n V : ℕ) : ℕ := inputsB V * callsB n

/-- The host's own work, for the bound `V = 2U`. -/
def coreOwn (n V : ℕ) : ℕ :=
  tSetup n V + inputsB V * (callsB n * nodeOwn n V (mPar n V) #(Nat.primesLE (mPar n V)) + 3 *
    tPick n + 300) + tTwice n + tZeroThree n + 400

/-- The time of the host after the bound has been fixed. -/
def coreTime (T : ℕ → ℕ → ℕ) (n V : ℕ) : ℕ :=
  coreOwn n V + coreCalls n V * T (8 * mPar n V ^ 2) (60 * V + 40)

/-- **The time of the host.** -/
def chTime (κ : ℕ) (T : ℕ → ℕ → ℕ) (n U : ℕ) : ℕ := 20 * κ + 40 + coreTime T n (2 * max U (n ^ κ))

/-- The cells of the host's own arrays: the block of parameters, the primes, the count table, the
sorted copy, values and multiplicities, the binary digits, three sets for a splitting, the doubles,
and one cell for the set {0}. -/
def coreCells (n V : ℕ) : ℕ := 6 + mPar n V + mPar n V * mPar n V + 7 * n + n * Lam V + 1

/-- The need of the host after the bound has been fixed. -/
def coreNeed (r : ℕ → ℕ → Need) (n V : ℕ) : Need :=
  ⟨(nodesNeed r n V (mPar n V) (fuel n)).word + 8 * (mPar n V + 1) ^ 2 + 8 * V + 4 * n + 64,
    coreCells n V + (nodesNeed r n V (mPar n V) (fuel n)).cells + mPar n V + n + Lam V + 8,
    (nodesNeed r n V (mPar n V) (fuel n)).depth + Nat.log 2 n + 6⟩

/-- **The need of the host.** -/
def chNeed (κ : ℕ) (r : ℕ → ℕ → Need) (n U : ℕ) : Need :=
  ⟨(coreNeed r n (2 * max U (n ^ κ))).word + 2 * n ^ κ + 2 * U,
    (coreNeed r n (2 * max U (n ^ κ))).cells,
    (coreNeed r n (2 * max U (n ^ κ))).depth + 1⟩

end Light.Sec3.ChanHe

end
end

section

/-!
# The arithmetic of the reduction from 3SUM to Convolution-3SUM

Theorem 21(a), after [CH20, Theorem 5.1]. Two statements about the time and
the need of the host (`chTime`, `chNeed`), which are explicit expressions in the number n of
integers and the bound on their absolute values.

* The need is polynomially bounded if the need of the solver of Convolution-3SUM is
  (`polyNeed_chNeed`).
* For inputs of absolute value at most n^κ, the host's own work is n^{3/2} times a polylogarithm, it
  calls the solver polylogarithmically often, and all calls are at the same length, which is n times
  a polylogarithm, and with the same bound on the numbers, which is polynomial in n. This gives the
  transfer of running times (`claim_CH20_Theorem_5_1_of_host`).

Both are proved by following the expressions, in the calculus `Scale.SoftO` of orders of growth:
`SoftOSqrtPow F i` says that F(n) is at most a polylogarithm times (⌊√n⌋ + 1)^i, and `PolyBounded F`
that F(n, U) is at most a polynomial in (n + 1)(U + 1).
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

/-! ## The host on inputs of absolute value at most `n^k` -/

/-- The bound `V = 2 n^k` with which the host works. -/
abbrev boundAt (k n : ℕ) : ℕ := 2 * n ^ k

/-- The host's own work. -/
def ownAt (k n : ℕ) : ℕ := 20 * k + 40 + coreOwn n (boundAt k n)

/-- The number of calls of the solver. -/
def callsAt (k n : ℕ) : ℕ := coreCalls n (boundAt k n)

/-- The bound on the numbers of the instances that the solver is asked. -/
def magAt (k n : ℕ) : ℕ := 60 * boundAt k n + 40

/-- The time of the host is its own work plus the calls of the solver, which are all at one length
and with one bound. -/
theorem chTime_eq {k n U : ℕ} (hU : U ≤ n ^ k) (Tn : ℕ → ℕ → ℕ) :
    chTime k Tn n U = ownAt k n + callsAt k n * Tn (lenOf k n) (magAt k n) := by
  simp only [chTime, coreTime, lenOf, ownAt, callsAt, magAt, boundAt, max_eq_right hU]
  omega

namespace ClaimF

/-! ## The time functions at the bound `V = 2 n^k`

In `SoftOSqrtPow F i` the index 0 stands for a polylogarithm, 1 for `Õ(√n)`, 2 for `Õ(n)` and 3 for
`Õ(n^{3/2})`.  The bound `m` on the primes has the index 1 (`softO_mPar`). -/

section own

variable (k : ℕ)

/-- The number of candidate primes, which is at most the bound `m` on the primes. -/
abbrev numPrimes (n : ℕ) : ℕ := #(Nat.primesLE (mPar n (boundAt k n)))

/-- The number of candidate primes is `Õ(√n)`. -/
theorem softO_numPrimes : SoftOSqrtPow (numPrimes k) 1 :=
  (softO_mPar k).of_le fun _ _ => Nat.card_primesLE_le _

/-- One remainder takes a step for each binary digit. -/
theorem softO_tEmod : SoftOSqrtPow (fun n => tEmod (boundAt k n)) 0 := by
  unfold tEmod
  growth_sqrt []

/-- The remainders of `n` numbers. -/
theorem softO_tResid : SoftOSqrtPow (fun n => tResid n (boundAt k n)) 2 := by
  unfold tResid
  growth_sqrt [softO_tEmod k]

/-- One pass over `n` remainders. -/
theorem softO_tTally : SoftOSqrtPow (fun n => tTally n) 2 := by
  unfold tTally
  growth_sqrt []

/-- The colliding pairs of a set of `n` numbers modulo one prime. -/
theorem softO_tColl : SoftOSqrtPow (fun n => tColl n (boundAt k n)) 2 := by
  unfold tColl
  growth_sqrt [softO_tResid k, softO_tTally]

/-- The heavy elements of a set of `n` numbers. -/
theorem softO_tHeavy : SoftOSqrtPow (fun n => tHeavy n (boundAt k n)) 2 := by
  unfold tHeavy
  growth_sqrt [softO_tResid k, softO_tTally]

/-- One search goes through the `Õ(√n)` candidate primes, at `Õ(n)` steps each. -/
theorem softO_tSearch : SoftOSqrtPow (fun n => tSearch (numPrimes k n) n n n (boundAt k n)) 3 := by
  unfold tSearch
  growth_sqrt [softO_numPrimes k, softO_tColl k]

/-- The modulus of a node: two searches. -/
theorem softO_tModulus :
    SoftOSqrtPow (fun n => tModulus (numPrimes k n) n n n (boundAt k n)) 3 := by
  unfold tModulus
  growth_sqrt [softO_tSearch k, softO_tColl k]

/-- The array of a node has `O(m²) = Õ(n)` cells. -/
theorem softO_tNodeArray :
    SoftOSqrtPow (fun n => tNodeArray (mPar n (boundAt k n)) n n n (boundAt k n)) 2 := by
  unfold tNodeArray
  growth_sqrt [softO_mPar k, softO_tResid k, softO_tTally]

/-- One call of the recursive procedure, without the call of the solver. -/
theorem softO_nodeOwn :
    SoftOSqrtPow (fun n => nodeOwn n (boundAt k n) (mPar n (boundAt k n)) (numPrimes k n)) 3 := by
  unfold nodeOwn
  growth_sqrt [softO_tModulus k, softO_tNodeArray k, softO_tHeavy k]

/-- The recursive procedure is called polylogarithmically often for one three-set input. -/
theorem softO_callsB : SoftOSqrtPow (fun n => callsB n) 0 := by
  unfold callsB
  growth_sqrt [Scale.SoftO.of_forall_le three_pow_fuel_le]

/-- The routines params and prep cost `Õ(n)`. -/
theorem softO_tSetup : SoftOSqrtPow (fun n => tSetup n (boundAt k n)) 2 := by
  unfold tSetup tParams tPrep tLog2 tPrimes tSort tDistinct tBits
  growth_sqrt [softO_wPar k, softO_mPar k, softO_Lam k]

/-- The host's own work is `Õ(n^{3/2})`. -/
theorem softO_ownAt : SoftOSqrtPow (ownAt k) 3 := by
  unfold ownAt coreOwn inputsB tPick tTwice tZeroThree
  growth_sqrt [softO_tSetup k, softO_nodeOwn k, softO_callsB, softO_Lam k]

/-- The host calls the solver polylogarithmically often. -/
theorem softO_callsAt : SoftOSqrtPow (callsAt k) 0 := by
  unfold callsAt coreCalls inputsB
  growth_sqrt [softO_callsB, softO_Lam k]

end own

end ClaimF

/-- **The need of the host is polynomially bounded** if the need of the solver is.  The number of
binary digits and the number of levels of the recursion are at most linear. -/
theorem polyNeed_chNeed (κ : ℕ) (r : ℕ → ℕ → Need) (hr : PolyNeed r) : PolyNeed (chNeed κ r) := by
  have hfuel : ∀ n, fuel n ≤ 3 * (n + 2) := fun n => by
    have h1 : height n ≤ Nat.log 2 n + 2 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have h2 : Nat.log 2 n ≤ n := Nat.log_le_self _ _
    unfold fuel
    omega
  have hm : PolyBounded fun n U => mPar n (2 * max U (n ^ κ)) := by
    unfold mPar wPar Lam
    growth_poly []
  unfold chNeed coreNeed coreCells nodesNeed modulusNeed wordNeed Lam
  poly_need [hr.word, hr.cells, hr.depth, hm, Scale.SoftO.of_forall_le hfuel]

/-- [CH20, Theorem 5.1] for programs of the light language, from the host: 3SUM from
Convolution-3SUM.  For inputs of absolute value at most `n^κ` the host is taken with the parameter
`k = ⌈κ⌉`. -/
theorem claim_CH20_Theorem_5_1_of_host (h : ∀ κ : ℕ, IsHost c3Task s3Task (chTime κ) (chNeed κ)) :
    Claim.CH20_Theorem_5_1 lightModel := by
  intro κ _
  have hκ : κ ≤ ⌈κ⌉₊ := Nat.le_ceil κ
  generalize ⌈κ⌉₊ = k at hκ
  refine ⟨fun n => ownAt k n, fun n => callsAt k n, fun n => magAt k n, lenOf k, 160, k,
    (ClaimF.softO_ownAt k).isPowPolylog (by norm_num),
    (ClaimF.softO_callsAt k).isPowPolylog (by norm_num), isPowPolylog_lenOf k,
    fun n hn => ⟨one_le_lenOf k n, ?_, ?_⟩, ?_⟩
  · exact Nat.one_le_cast.2 (by unfold magAt boundAt; omega)
  · have hpow : 1 ≤ n ^ k := Nat.one_le_pow _ _ hn
    have hmag : magAt k n ≤ 160 * n ^ k := by unfold magAt boundAt; omega
    rw [Real.rpow_natCast]
    change (magAt k n : ℝ) ≤ _
    exact_mod_cast hmag
  rintro T ⟨P, p, Tn, r, hr, hsol, hT⟩
  obtain ⟨R, p', hsol'⟩ := (h k).1 P p Tn r hsol
  refine ⟨timeUpTo (chTime k Tn), hsol'.solvedIn ((h k).2 r hr), fun n hn =>
    timeUpTo_le fun U hU => ?_⟩
  have hUk : U ≤ n ^ k := by
    have hle : (U : ℝ) ≤ (n : ℝ) ^ (k : ℝ) := (hU.trans_eq (max_eq_left (by positivity))).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hκ)
    rw [Real.rpow_natCast] at hle
    exact_mod_cast hle
  rw [chTime_eq hUk]
  push_cast
  gcongr
  exact hT _ _ _ (one_le_lenOf k n) (by unfold magAt boundAt; omega) le_rfl

end Light.Sec3.ChanHe

end
end

section

/-!
# Deterministic filtering: parameters and the counting oracle

The filtering reduction of the 2.996001 note (Lemma 3.1, Lemma 4.1).  A candidate is a triple
`(a, b, j)`: the pair `(a, b)` and the block `C_j = [j s, min((j+1) s, n))` of third vertices.  It
lies at index `i = j n² + a n + b`; its group is the pair, `i % (n n) = a n + b`.  For a modulus
`p ≥ 1` its count is the number of `c ∈ C_j` with `p ∣ w(a,b) + w(b,c) + w(a,c)`.

* The parameters, as functions of `n` and `U` (§3, (3.5)): `kOf`, `ellOf`, `RR`, `bOf`, `dOf`,
  `roundsOf`, `sOf`, `mOf`, `cKOf`, `rOf`, `BOf`, `hOf`, `pool`, `QOf`, `Guard`, `PmaxOf`.
* The counts (`cntList`) and the task of the counting oracle (`oracleTask`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Filter2

open ThreeSumApsp.Spec Light.Sec3

/-! ## Parameters -/

/-- `k`, the bit length of `n`: `n < 2^k`. -/
def kOf (n : ℕ) : ℕ := Nat.size n

/-- `ℓ = ⌊√k⌋ + 1`. -/
def ellOf (n : ℕ) : ℕ := Nat.sqrt (kOf n) + 1

/-- `R = 2^ℓ`; the pool is the primes in `[R, 2R)`. -/
def RR (n : ℕ) : ℕ := 2 ^ ellOf n

/-- `b = ℓ (⌊√ℓ⌋ + 1)`, about `k^{3/4}`. -/
def bOf (n : ℕ) : ℕ := ellOf n * (Nat.sqrt (ellOf n) + 1)

/-- `d = ⌊b/2⌋`: a round with the guard shrinks the active set by `2^d`. -/
def dOf (n : ℕ) : ℕ := bOf n / 2

/-- The number of rounds, `⌊3k/d⌋ + 1`, so that `d · rounds > 3k`. -/
def roundsOf (n : ℕ) : ℕ := 3 * kOf n / dOf n + 1

/-- The block size `s = 2^{⌊σ k⌋}`, `σ = 576969 / 17234159`. -/
def sOf (n : ℕ) : ℕ := 2 ^ (576969 * kOf n / 17234159)

/-- The number of blocks, `⌈n/s⌉`. -/
def mOf (n : ℕ) : ℕ := (n + sOf n - 1) / sOf n

/-- `c_K`, the bit length of the largest witness count `s`. -/
def cKOf (n : ℕ) : ℕ := Nat.size (sOf n)

/-- The number of prime factors per round, `⌊(c_K + b)/ℓ⌋ + 1`. -/
def rOf (n : ℕ) : ℕ := (cKOf n + bOf n) / ellOf n + 1

/-- `B`, the bit length of `3U`: every triangle sum has absolute value below `2^B`. -/
def BOf (U : ℕ) : ℕ := Nat.size (3 * U)

/-- `h = ⌊(B − 1)/ℓ⌋`: a nonzero integer below `2^B` in absolute value has at most `h` prime
divisors in the pool. -/
def hOf (n U : ℕ) : ℕ := (BOf U - 1) / ellOf n

/-- The pool: the primes in `[R, 2R)`. -/
def pool (n : ℕ) : Finset ℕ := (Finset.range (2 * RR n)).filter fun q => RR n ≤ q ∧ q.Prime

/-- `Q`, the size of the pool. -/
def QOf (n : ℕ) : ℕ := (pool n).card

/-- The guard (3.6), `K (2h)^r 2^d ≤ Q^r` with `K = s`.  Not tested by the program on the main
path; it holds for all large `n` along polynomially bounded `U`. -/
def Guard (n U : ℕ) : Prop := sOf n * (2 * hOf n U) ^ rOf n * 2 ^ dOf n ≤ QOf n ^ rOf n

instance (n U : ℕ) : Decidable (Guard n U) := by unfold Guard; infer_instance

/-- The largest modulus, `(2R)^r`. -/
def PmaxOf (n : ℕ) : ℕ := (2 * RR n) ^ rOf n

/-! ## The counts -/

/-- The block `j` of third vertices: `c` with `j s ≤ c < (j + 1) s` and `c < n`. -/
def InBlock (n s j c : ℕ) : Prop := j * s ≤ c ∧ c < (j + 1) * s ∧ c < n

instance (n s j c : ℕ) : Decidable (InBlock n s j c) := by unfold InBlock; infer_instance

/-- The triangle sum `w(a,b) + w(b,c) + w(a,c)` of the pair `q = a n + b` and the vertex `c`, as in
`aeFlags`. -/
def triSum (n : ℕ) (AB BC AC : List ℤ) (q c : ℕ) : ℤ :=
  AB.getD q 0 + BC.getD (q % n * n + c) 0 + AC.getD (q / n * n + c) 0

/-- The count of the candidate `i = j n² + q` at the modulus `p`: the `c` in block `j` with
`p ∣ triSum q c`. -/
def cntOf (n s p : ℕ) (AB BC AC : List ℤ) (i : ℕ) : ℕ :=
  ((Finset.range n).filter fun c =>
    InBlock n s (i / (n * n)) c ∧ (p : ℤ) ∣ triSum n AB BC AC (i % (n * n)) c).card

/-- All `m n²` counts at the modulus `p`, candidate `i` in cell `i`. -/
def cntList (n s p : ℕ) (AB BC AC : List ℤ) : List ℤ :=
  (List.range ((n + s - 1) / s * (n * n))).map fun i => (cntOf n s p AB BC AC i : ℤ)

/-! ## The counting oracle as a task -/

/-- An instance of the oracle: an all-edges instance (without the place of the flags), a block size
`s`, a modulus `p`, and the place `cnt` of the `m n²` counts. -/
structure OracleInst : Type extends TriInst where
  s : ℕ
  p : ℕ
  cnt : ℕ

/-- The number of counts, `⌈n/s⌉ n²`. -/
def OracleInst.len (x : OracleInst) : ℕ := (x.n + x.s - 1) / x.s * (x.n * x.n)

/-- The matrices and the place of the counts lie below the free pointer and do not meet;
`1 ≤ s ≤ n`, `1 ≤ p`. -/
structure OracleInst.Pre (x : OracleInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop
    extends TriInst.Pre x.toTriInst μ fr where
  s_pos : 1 ≤ x.s
  s_le : x.s ≤ x.n
  p_pos : 1 ≤ x.p
  belowCnt : x.cnt + x.len ≤ fr
  apartAB : Apart x.ab (x.n * x.n) x.cnt x.len
  apartBC : Apart x.bc (x.n * x.n) x.cnt x.len
  apartAC : Apart x.ac (x.n * x.n) x.cnt x.len

/-- **The counting oracle** (Lemma 4.1): `oracle(n, U, ab, bc, ac, s, p, cnt, fr)` writes the counts
of all candidates at the modulus `p` to `cnt`, and changes no other cell below `fr`. -/
def oracleTask : TaskN where
  Inst := OracleInst
  pars x := [x.n, x.U, x.s, x.p]
  args x := [x.n, x.U, x.ab, x.bc, x.ac, x.s, x.p, x.cnt]
  Pre := OracleInst.Pre
  Post x μ fr _ μ' := Seg μ' x.cnt (cntList x.n x.s x.p x.AB x.BC x.AC) ∧
    KeptBut μ μ' fr x.cnt x.len

end Light.Filter2

end
end

section

@[expose] public section


/-!
# ModLibAsympNat: `Nat.log2`, power, polylog and `srExpSizeExact` algebra (LIBMATH)

Generic natural-number facts that the sr2 micro-files re-prove under their own prefixes
(`*_log_mono`, `*_log2_le`, `*_log_pow`, `*_pow_log2_le`, `*_size_mono`, `*_size_le_pow`,
`*_size_nat`, `*_dy_eq`, `*_clog_le`, `*_polylog`, `*_sum_getD`, ...).  Names live in `ModLib`
and are chosen not to clash with `ModSr2Quant`/`ModSrRuntimePlanBase` (`srExpSizeExact_*`).

* `Nat.log2`: monotone, `≤ self`, `2^log2 ≤ ·`, `· < 2^(log2+1)`, of products/sums/powers, of
  `x · 2^k`, and `2^(c · log2 N) ≤ N^c`.
* powers: `x ≤ N^a → a ≤ b → x ≤ N^b`; dyadic floors `2^(log2 n · p / q) ≤ n` for `p ≤ q`.
* `Nat.clog`: `b ^ clog b x ≤ b · x`.
* polylog: `(log2 n + 1)^k ≤ n` eventually (`polylog_le_self`), with an explicit threshold form.
* (`srExpSizeExact` algebra is in `ModLibExpSize`, which needs `ModSrRuntimePlanBase`; this file
  imports only Mathlib so that it can sit at the bottom of the import DAG.)
* sums: `∑ i ∈ range l.length, f (l.getD i d) = (l.map f).sum` (`List.range` sums are LIBMEM's
  `RamLib.lsum_eq` = vendored `List.sum_map_range`).

Proofs are short explicit chains of `Nat` lemmas.
-/

namespace ModLib

open Finset

/-! ## `Nat.log2` -/

@[gcongr] theorem log2_mono {x y : ℕ} (h : x ≤ y) : Nat.log2 x ≤ Nat.log2 y := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h















theorem log2_mul_two_pow {x : ℕ} (hx : x ≠ 0) : ∀ k : ℕ, Nat.log2 (x * 2 ^ k) = Nat.log2 x + k
  | 0 => by rw [pow_zero, Nat.mul_one, Nat.add_zero]
  | k + 1 => by
    have h0 : x * 2 ^ k ≠ 0 := Nat.mul_ne_zero hx (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos k))
    rw [pow_succ, ← Nat.mul_assoc, Nat.log2_eq_log_two, Nat.log_mul_base (by decide) h0,
      ← Nat.log2_eq_log_two, log2_mul_two_pow hx k, Nat.add_assoc]










/-! ## Powers -/




/-! ## Polynomial dominates polylog -/



/-! ## `Nat.log2` against the natural logarithm -/







/-! ## Sums of `getD` over an index range -/


end ModLib

end
end

section

@[expose] public section


/-!
# `RamLib.litIte`: definitional evaluation of `if a = b then x else y` on literals (`ModLibLitIte`)

Lookup tables in the RAM layer are written as `if k = 1 then v₁ else if k = 5 then v₅ else …`.
`simp only [table]` evaluates a lookup at a literal `k` branch by branch: every condition costs a
`Nat.reduceEqDiff` proof and an `ite_cond_eq_false` step whose motive is the rest of the chain, so a
table of 80 entries leaves megabytes of proof terms (CONSOL, M2: `sr2lnkrtTuAsTDQT_ok` 25 MB).

`litIte` is a `dsimproc`: on `@ite α (a = b) inst x y` with `a b` natural-number (or integer) literals
it returns the chosen branch as a definitional step, so no proof term is produced. The kernel
re-checks the step by evaluating `inst` (GMP `Nat.decEq`). Use it in place of the table's
conditions: `simp only [table, RamLib.litIte]`.
-/

namespace RamLib
open Lean Meta Simp

/-- `if a = b then x else y` (also `dite`) with literal `a b : Nat`, decided definitionally. -/
dsimproc_decl litIte (@ite _ _ _ _ _) := fun e => do
  let_expr ite _ c _ t f := e | return .continue
  let_expr Eq ty a b := c | return .continue
  unless ty.isConstOf ``Nat do return .continue
  let some a ← Nat.fromExpr? a | return .continue
  let some b ← Nat.fromExpr? b | return .continue
  return .visit (if a = b then t else f)

/-- The `dite` form of `litIte`. -/
dsimproc_decl litDIte (@dite _ _ _ _ _) := fun e => do
  let_expr dite _ c _ t f := e | return .continue
  let_expr Eq ty a b := c | return .continue
  unless ty.isConstOf ``Nat do return .continue
  let some a' ← Nat.fromExpr? a | return .continue
  let some b' ← Nat.fromExpr? b | return .continue
  if a' = b' then
    return .visit (t.beta #[mkApp2 (mkConst ``Eq.refl [1]) ty a])
  else return .continue

end RamLib

end
end

section

@[expose] public section


/-!
# `RamLib.memAddLit`: membership of `c + a` in a literal list of `c + bᵢ` (`ModLibMemAdd`)

Frames in the RAM layer name locals `c + k` relative to a base `c`. Deciding `c + a ∈ [c + b₁, …, c + bₙ]`
with `simp [List.mem_cons, Nat.add_left_cancel_iff]` costs one rewrite per element and repeats the rest of
the list in every motive. `memAddLit` decides the membership on the literals `a, b₁, …, bₙ` and closes it with
one application of `mem_add_of_contains` / `not_mem_add_of_contains`; the kernel checks
`[c + b₁, …] ≡ [b₁, …].map (c + ·)` and `[b₁, …].contains a` by evaluation.
-/

namespace RamLib

theorem mem_add_of_contains (c a : Nat) (L0 : List Nat) (h : L0.contains a = true) :
    c + a ∈ L0.map (fun x => c + x) := by
  have : a ∈ L0 := by simpa using h
  exact List.mem_map_of_mem this

theorem not_mem_add_of_contains (c a : Nat) (L0 : List Nat) (h : L0.contains a = false) :
    ¬ (c + a ∈ L0.map (fun x => c + x)) := by
  intro hm
  rcases List.mem_map.mp hm with ⟨b, hb, he⟩
  have : b = a := Nat.add_left_cancel he
  subst this
  have : L0.contains b = true := by simpa using hb
  rw [h] at this; exact Bool.noConfusion this

open Lean Meta Simp

/-- `c + a` with `a` a literal: `(c, a-expr, a)`. -/
private meta def addLit? (e : Expr) : SimpM (Option (Expr × Expr × Nat)) := do
  let_expr HAdd.hAdd ty _ _ _ c a := e | return none
  unless ty.isConstOf ``Nat do return none
  let some n ← Nat.fromExpr? a | return none
  return some (c, a, n)

/-- Elements of a literal list `[c + b₁, …, c + bₙ]` (all with the same `c`). -/
private meta partial def addList? (c : Expr) (l : Expr) (acc : Array (Expr × Nat)) : SimpM (Option (Array (Expr × Nat))) := do
  match_expr l with
  | List.nil _ => return some acc
  | List.cons _ x t =>
    let some (c', b, n) ← addLit? x | return none
    unless c' == c do return none
    addList? c t (acc.push (b, n))
  | _ => return none

/-- Decide `c + a ∈ [c + b₁, …, c + bₙ]` on the literals. -/
simproc_decl memAddLit (Membership.mem _ _) := fun e => do
  let_expr Membership.mem _ _ _ l x := e | return .continue
  let some (c, a, n) ← addLit? x | return .continue
  let some bs ← addList? c l #[] | return .continue
  let nat := mkConst ``Nat
  let L0 ← mkListLit nat (bs.toList.map (·.1))
  let contains := bs.any (·.2 == n)
  if contains then
    let pf := mkApp4 (mkConst ``mem_add_of_contains) c a L0 (← mkEqRefl (mkConst ``Bool.true))
    return .done { expr := mkConst ``True, proof? := some (← mkEqTrue (← mkExpectedTypeHint pf e)) }
  else
    let pf := mkApp4 (mkConst ``not_mem_add_of_contains) c a L0 (← mkEqRefl (mkConst ``Bool.false))
    return .done { expr := mkConst ``False, proof? := some (← mkEqFalse (← mkExpectedTypeHint pf (mkNot e))) }

end RamLib

end
end

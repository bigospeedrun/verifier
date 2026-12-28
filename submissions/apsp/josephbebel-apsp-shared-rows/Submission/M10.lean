module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.SuccPred
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.SuccPred
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.ClearExcept
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public meta import Lean
public import Submission.M5
public meta import Submission.M8
public import Submission.M9
set_option autoImplicit true
set_option maxHeartbeats 800000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# Proof rules for the light language

Ends lim P d s σ T Q says: the statement s, started in σ, ends within T steps in a state that
satisfies Q.  There is one rule for each construct; a rule turns a goal about a statement into goals
about its parts, so a proof follows the text of the program from top to bottom.  Recursion needs no
rule: a statement about a recursive procedure is proved by induction (in Lean) on a measure, and the
rule for calls unfolds the body.

There are three rules for loops: with an invariant indexed by the number of the round and a cost for
each round (Ends.while), the same with one cost for all rounds (Ends.whileConst), and, for a loop
whose number of rounds depends on the data, with a quantity that every round decreases
(Ends.whileVariant).

The file also has the basic facts about runs (a run stays a run when procedures are appended to the
program), notation for writing programs, the simplification set
`light_norm`, and the standing assumptions `Std` about the limits.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Runs -/

/-- A procedure of a program is a procedure, with the same number, of the program with more
procedures appended. -/
theorem getElem?_append_of_eq_some {P : Program} {p : ℕ} {body : Stmt} (h : P[p]? = some body)
    (R : Program) : (P ++ R)[p]? = some body := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]
  exact h

/-- Procedure number i of a list that is appended to the program P₀ has the number |P₀| + i,
whatever is appended after the list. -/
theorem getElem?_append_append {P₀ B : Program} (R : Program) {i : ℕ} {body : Stmt}
    (h : B[i]? = some body) : (P₀ ++ (B ++ R))[P₀.length + i]? = some body := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact getElem?_append_of_eq_some h R

/-- Procedure number i of a list that is appended to the program P₀ has the number |P₀| + i. -/
theorem getElem?_append_length_add (P₀ : Program) {R : Program} {i : ℕ} {body : Stmt}
    (h : R[i]? = some body) : (P₀ ++ R)[P₀.length + i]? = some body := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact h

/-- A run stays a run when procedures are appended to the program. -/
theorem Exec.append {s : Stmt} {σ σ' : State} {c : ℕ} (h : Exec lim P d s σ σ' c) (R : Program) :
    Exec lim (P ++ R) d s σ σ' c := by
  induction h with
  | skip => exact .skip
  | set h => exact .set h
  | store h₁ h₂ h₃ => exact .store h₁ h₂ h₃
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteTrue h₁ h₂ _ ih => exact .iteTrue h₁ h₂ ih
  | iteFalse h₁ h₂ _ ih => exact .iteFalse h₁ h₂ ih
  | whileFalse h₁ h₂ => exact .whileFalse h₁ h₂
  | whileTrue h₁ h₂ _ _ ih₁ ih₂ => exact .whileTrue h₁ h₂ ih₁ ih₂
  | call h₁ h₂ h₃ _ ih => exact .call h₁ (getElem?_append_of_eq_some h₂ R) h₃ ih

/-! ## The rules -/

/-- The statement s, started in σ, ends within T steps in a state that satisfies Q. -/
def Ends (lim : Limits) (P : Program) (d : ℕ) (s : Stmt) (σ : State) (T : ℕ) (Q : State → Prop) :
    Prop :=
  ∃ σ' c, Exec lim P d s σ σ' c ∧ c ≤ T ∧ Q σ'

/-- More time and a weaker conclusion. -/
theorem Ends.mono {s σ T T' Q Q'} (h : Ends lim P d s σ T Q) (hT : T ≤ T')
    (hQ : ∀ σ', Q σ' → Q' σ') : Ends lim P d s σ T' Q' := by
  obtain ⟨σ', c, he, hc, hq⟩ := h
  exact ⟨σ', c, he, hc.trans hT, hQ _ hq⟩

/-- What is proved about a program holds for the program with more procedures appended. -/
theorem Ends.append {s σ T Q} (h : Ends lim P d s σ T Q) (R : Program) :
    Ends lim (P ++ R) d s σ T Q := by
  obtain ⟨σ', c, he, hc, hq⟩ := h
  exact ⟨σ', c, he.append R, hc, hq⟩

theorem Ends.skip {σ T} {Q : State → Prop} (h : Q σ) : Ends lim P d .skip σ T Q :=
  ⟨σ, 0, .skip, Nat.zero_le _, h⟩

theorem Ends.set {σ T x e} {Q : State → Prop} (hs : e.Safe lim σ) (hT : e.cost + 1 ≤ T)
    (h : Q { σ with loc := Function.update σ.loc x (e.val σ) }) : Ends lim P d (.set x e) σ T Q :=
  ⟨_, _, .set hs, hT, h⟩

theorem Ends.store {σ T a e} {Q : State → Prop} (ha : a.Safe lim σ) (he : e.Safe lim σ)
    (hA : lim.Addr (a.val σ)) (hT : a.cost + e.cost + 1 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }) :
    Ends lim P d (.store a e) σ T Q :=
  ⟨_, _, .store ha he hA, hT, h⟩

theorem Ends.seq {σ T s₁ s₂} {Q : State → Prop} (T₁ T₂ : ℕ)
    (h : Ends lim P d s₁ σ T₁ fun σ' => Ends lim P d s₂ σ' T₂ Q) (hT : T₁ + T₂ ≤ T) :
    Ends lim P d (.seq s₁ s₂) σ T Q := by
  obtain ⟨σ', c₁, he₁, hc₁, σ'', c₂, he₂, hc₂, hq⟩ := h
  exact ⟨σ'', _, .seq he₁ he₂, by omega, hq⟩

theorem Ends.ite {σ T c s₁ s₂} {Q : State → Prop} (T' : ℕ) (hs : c.Safe lim σ)
    (h₁ : c.Holds σ → Ends lim P d s₁ σ T' Q) (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ T' Q)
    (hT : c.cost + 1 + T' ≤ T) : Ends lim P d (.ite c s₁ s₂) σ T Q := by
  by_cases hv : c.Holds σ
  · obtain ⟨σ', k, he, hk, hq⟩ := h₁ hv
    exact ⟨σ', _, .iteTrue hs hv he, by omega, hq⟩
  · obtain ⟨σ', k, he, hk, hq⟩ := h₂ hv
    exact ⟨σ', _, .iteFalse hs hv he, by omega, hq⟩

/-- A loop whose test holds: one round, then the loop again. -/
theorem Ends.whileStep {σ c s T} {Q : State → Prop} (T₁ T₂ : ℕ) (hs : c.Safe lim σ) (hc : c.Holds σ)
    (h : Ends lim P d s σ T₁ fun σ' => Ends lim P d (.while c s) σ' T₂ Q)
    (hT : c.cost + 1 + T₁ + T₂ ≤ T) : Ends lim P d (.while c s) σ T Q := by
  obtain ⟨σ', c₁, he₁, hc₁, σ'', c₂, he₂, hc₂, hq⟩ := h
  exact ⟨σ'', _, .whileTrue hs hc he₁ he₂, by omega, hq⟩

/-- A loop whose test fails. -/
theorem Ends.whileDone {σ c s T} {Q : State → Prop} (hs : c.Safe lim σ) (hc : ¬ c.Holds σ)
    (hQ : Q σ) (hT : c.cost + 1 ≤ T) : Ends lim P d (.while c s) σ T Q :=
  ⟨σ, _, .whileFalse hs hc, hT, hQ⟩

/-- Loops.  I i is the invariant before round number i (counted from 0) of n rounds, and b i bounds
the cost of that round. -/
theorem Ends.while {σ c s} {Q : State → Prop} (I : ℕ → State → Prop) (n : ℕ) (b : ℕ → ℕ)
    (hI : I 0 σ)
    (hs : ∀ i σ, i < n → I i σ → c.Safe lim σ ∧ c.Holds σ ∧ Ends lim P d s σ (b i) (I (i + 1)))
    (hn : ∀ σ, I n σ → c.Safe lim σ ∧ ¬ c.Holds σ ∧ Q σ) :
    Ends lim P d (.while c s) σ (∑ i ∈ Finset.range n, (c.cost + 1 + b i) + (c.cost + 1)) Q := by
  have aux : ∀ j i σ, i + j = n → I i σ →
      Ends lim P d (.while c s) σ
        (∑ k ∈ Finset.range j, (c.cost + 1 + b (i + k)) + (c.cost + 1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1, h2, h3⟩ := hn σ hi
      exact ⟨σ, _, .whileFalse h1 h2, by simp, h3⟩
    | succ j ih =>
      intro i σ hij hi
      obtain ⟨h1, h2, σ', k₁, he₁, hk₁, hi'⟩ := hs i σ (by omega) hi
      obtain ⟨σ'', k₂, he₂, hk₂, hq⟩ := ih (i + 1) σ' (by omega) hi'
      refine ⟨σ'', _, .whileTrue h1 h2 he₁ he₂, ?_, hq⟩
      rw [Finset.sum_range_succ']
      have : ∀ k, i + 1 + k = i + (k + 1) := fun k => by omega
      simp only [this] at hk₂
      simp only [Nat.add_zero]
      omega
  simpa using aux n 0 σ (by omega) hI

/-- Loops in which every round costs at most b. -/
theorem Ends.whileConst {σ c s T} {Q : State → Prop} (I : ℕ → State → Prop) (n b : ℕ) (hI : I 0 σ)
    (hs : ∀ i σ, i < n → I i σ → c.Safe lim σ ∧ c.Holds σ ∧ Ends lim P d s σ b (I (i + 1)))
    (hn : ∀ σ, I n σ → c.Safe lim σ ∧ ¬ c.Holds σ ∧ Q σ)
    (hT : n * (c.cost + 1 + b) + (c.cost + 1) ≤ T) : Ends lim P d (.while c s) σ T Q :=
  (Ends.while I n (fun _ => b) hI hs hn).mono (by simpa using hT) fun _ h => h

/-- Loops whose number of rounds depends on the data.  I is the invariant, m a quantity that every
round decreases, and b bounds the cost of a round. -/
theorem Ends.whileVariant {σ c s T} {Q : State → Prop} (I : State → Prop) (m : State → ℕ) (b : ℕ)
    (hI : I σ) (hsafe : ∀ σ, I σ → c.Safe lim σ)
    (hs : ∀ σ, I σ → c.Holds σ → Ends lim P d s σ b fun σ' => I σ' ∧ m σ' < m σ)
    (hn : ∀ σ, I σ → ¬ c.Holds σ → Q σ) (hT : m σ * (c.cost + 1 + b) + (c.cost + 1) ≤ T) :
    Ends lim P d (.while c s) σ T Q := by
  have key : ∀ n σ, I σ → m σ ≤ n →
      Ends lim P d (.while c s) σ (m σ * (c.cost + 1 + b) + (c.cost + 1)) Q := by
    intro n
    induction n with
    | zero =>
      intro σ h hm
      by_cases hc : c.Holds σ
      · obtain ⟨σ₁, k₁, -, -, -, hlt⟩ := hs σ h hc
        omega
      · exact ⟨σ, _, .whileFalse (hsafe _ h) hc, by omega, hn σ h hc⟩
    | succ n ih =>
      intro σ h hm
      by_cases hc : c.Holds σ
      · obtain ⟨σ₁, k₁, he₁, hk₁, hI₁, hlt⟩ := hs σ h hc
        obtain ⟨σ₂, k₂, he₂, hk₂, hq⟩ := ih σ₁ hI₁ (by omega)
        refine ⟨σ₂, _, .whileTrue (hsafe _ h) hc he₁ he₂, ?_, hq⟩
        have h1 : (m σ₁ + 1) * (c.cost + 1 + b) ≤ m σ * (c.cost + 1 + b) :=
          Nat.mul_le_mul_right _ hlt
        have h2 : (m σ₁ + 1) * (c.cost + 1 + b) = m σ₁ * (c.cost + 1 + b) + (c.cost + 1 + b) := by
          ring
        omega
      · exact ⟨σ, _, .whileFalse (hsafe _ h) hc, by omega, hn σ h hc⟩
  exact (key _ σ hI le_rfl).mono hT fun _ h => h

/-- Calls: verify the body from the frame made of the arguments. -/
theorem Ends.call {σ T p args x body} {Q : State → Prop} (T' : ℕ) (ha : ∀ e ∈ args, e.Safe lim σ)
    (hp : P[p]? = some body) (hd : d < lim.depth)
    (h : Ends lim P (d + 1) body ⟨frame (args.map (·.val σ)), σ.mem⟩ T'
      fun σ' => Q ⟨Function.update σ.loc x (σ'.loc 0), σ'.mem⟩)
    (hT : (args.map Expr.cost).sum + 2 + T' ≤ T) : Ends lim P d (.call p args x) σ T Q := by
  obtain ⟨σ', k, he, hk, hq⟩ := h
  exact ⟨_, _, .call ha hp hd he, by omega, hq⟩

/-! ## Notation for writing programs

Not trusted: a theorem about a program does not depend on how the program was typed in. -/

/-- Local variable number x. -/
abbrev v (x : ℕ) : Expr := .var x
/-- The constant n. -/
abbrev k (n : ℕ) : Expr := .const n
/-- The memory cell at address a. -/
abbrev M (a : Expr) : Expr := .load a
/-- The sum of two expressions. -/
infixl:65 " +' " => Expr.op Op.add
/-- The difference of two expressions. -/
infixl:65 " -' " => Expr.op Op.sub
/-- The product of two expressions. -/
infixl:70 " *' " => Expr.op Op.mul
@[inherit_doc] infix:50 " <' " => Cond.lt
@[inherit_doc] infix:50 " =' " => Cond.eq
@[inherit_doc] infixr:30 " ;; " => Stmt.seq

/-- The test a ≤ b, written as a < b + 1. -/
abbrev Cond.le (a b : Expr) : Cond := a <' b +' k 1
@[inherit_doc] infix:50 " ≤' " => Cond.le

/-- Branching on a ≠ b: the branches of the test a = b, swapped. -/
abbrev Stmt.iteNe (a b : Expr) (s₁ s₂ : Stmt) : Stmt := .ite (a =' b) s₂ s₁

/-- The test a ≤ b holds if and only if a ≤ b. -/
theorem Cond.holds_le {σ : State} {a b : Expr} : (a ≤' b).Holds σ ↔ a.val σ ≤ b.val σ :=
  Int.lt_add_one_iff

/-! ## Simplification -/

attribute [simp] Expr.val Expr.cost Expr.Safe Op.eval Cond.Holds Cond.cost Cond.Safe frame

/-- `light_norm [h₁, h₂]` unfolds values, costs and safety conditions of expressions and tests, and
reads of updated variables and cells, and rewrites with the facts `h₁`, `h₂` about the variables. -/
macro "light_norm" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Expr.Safe, Expr.val, Expr.cost, Op.eval, Cond.Holds, Cond.cost, Cond.Safe,
    Function.update_apply, reduceIte, true_and, and_true, Nat.reduceEqDiff, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, $ts,*])

/-- Unfolds values, costs and safety conditions of expressions and tests, and reads of updated
variables and cells. -/
macro "light_norm" : tactic => `(tactic| light_norm [])

/-- The natural number behind an address that is a sum of two natural numbers. -/
@[simp] theorem toNat_natCast_add_natCast (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := by
  rw [← Nat.cast_add, Int.toNat_natCast]

/-! ## The limits -/

/-- The standing assumptions about the limits: an address fits in a word, and so do the constants
of the programs. -/
structure Std (lim : Limits) : Prop where
  space_le : (lim.space : ℤ) ≤ lim.word
  const_le : (100 : ℤ) ≤ lim.word

/-- An address fits in a word if the memory is not larger than the largest word. -/
theorem Limits.Addr.abs_le {a : ℤ} (h : lim.Addr a) (hw : (lim.space : ℤ) ≤ lim.word) :
    |a| ≤ lim.word := by
  rw [abs_of_nonneg h.1]; exact h.2.le.trans hw

/-- A natural number below the size of the memory is an address, and fits in a word. -/
theorem Limits.addr_of_lt (hw : (lim.space : ℤ) ≤ lim.word) {x : ℕ} (hx : x < lim.space) :
    lim.Addr (x : ℤ) ∧ |(x : ℤ)| ≤ lim.word := by
  have h : lim.Addr (x : ℤ) := ⟨Int.natCast_nonneg x, by exact_mod_cast hx⟩
  exact ⟨h, h.abs_le hw⟩

/-- A natural number at most the size of the memory fits in a word. -/
theorem Limits.abs_le_of_le (hw : (lim.space : ℤ) ≤ lim.word) {x : ℕ} (hx : x ≤ lim.space) :
    |(x : ℤ)| ≤ lim.word := by
  rw [abs_of_nonneg (Int.natCast_nonneg x)]
  exact le_trans (by exact_mod_cast hx) hw

end Light

end
end

section

/-!
# Segments of the memory

Seg μ a l says that the cells a, a + 1, …, a + l.length - 1 of the memory μ hold the list l.
SegN is Seg for a list of natural numbers, MatAt for a matrix written row by row, VecAt for a vector
of indices.  The file has the lemmas for reading a cell of a segment, writing into it, writing
elsewhere, and for cutting and joining segments.  Each of the four predicates has its lemma `keep`,
which carries it to a later memory.
-/

@[expose] public section

namespace Light

open ThreeSumApsp

/-- The cells a, a + 1, … of the memory μ hold the list l. -/
def Seg (μ : ℕ → ℤ) (a : ℕ) (l : List ℤ) : Prop := ∀ i (h : i < l.length), μ (a + i) = l[i]

/-- The list held by the n cells from address a. -/
def readSeg (μ : ℕ → ℤ) (a n : ℕ) : List ℤ := (List.range n).map fun i => μ (a + i)

variable {μ μ' μ'' : ℕ → ℤ} {a b n : ℕ} {l l₁ l₂ : List ℤ} {x : ℤ}

@[simp] theorem length_readSeg : (readSeg μ a n).length = n := by simp [readSeg]

@[simp] theorem getElem_readSeg {i : ℕ} (h : i < (readSeg μ a n).length) :
    (readSeg μ a n)[i] = μ (a + i) := by
  simp [readSeg]

theorem getD_readSeg {i : ℕ} (hi : i < n) : (readSeg μ a n).getD i 0 = μ (a + i) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), getElem_readSeg]

theorem seg_readSeg : Seg μ a (readSeg μ a n) := fun i h => by simp

@[simp] theorem Seg.nil : Seg μ a [] := fun i h => absurd h (by simp)

/-- Reading a cell of a segment. -/
theorem Seg.get (h : Seg μ a l) {i : ℕ} (hi : i < l.length) : μ (a + i) = l[i] := h i hi

/-- Reading a cell of a segment, with a default value for the list. -/
theorem Seg.getD (h : Seg μ a l) {i : ℕ} (hi : i < l.length) (d : ℤ) : μ (a + i) = l.getD i d := by
  rw [h i hi, List.getD_eq_getElem _ _ hi]

/-- A segment determines its list. -/
theorem Seg.eq_readSeg (h : Seg μ a l) : l = readSeg μ a l.length :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by rw [getElem_readSeg, h i h₁]

theorem seg_cons : Seg μ a (x :: l) ↔ μ a = x ∧ Seg μ (a + 1) l := by
  constructor
  · intro h
    refine ⟨by have h0 := h 0 (by simp); rwa [Nat.add_zero, List.getElem_cons_zero] at h0,
      fun i hi => ?_⟩
    have := h (i + 1) (by simpa using hi)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ i =>
      have := h i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem seg_append : Seg μ a (l₁ ++ l₂) ↔ Seg μ a l₁ ∧ Seg μ (a + l₁.length) l₂ := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [h i (by simp; omega), List.getElem_append_left hi]
    · have := h (l₁.length + i) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨h₁, h₂⟩ i hi
    by_cases hi₁ : i < l₁.length
    · rw [List.getElem_append_left hi₁, h₁ i hi₁]
    · have hi₂ : i - l₁.length < l₂.length := by simp at hi; omega
      rw [List.getElem_append_right (by omega), ← h₂ _ hi₂]
      congr 1
      omega

theorem Seg.take (h : Seg μ a l) (k : ℕ) : Seg μ a (l.take k) := fun i hi => by
  have hi' : i < l.length := by simp at hi; omega
  rw [List.getElem_take, h i hi']

theorem Seg.drop (h : Seg μ a l) (k : ℕ) : Seg μ (a + k) (l.drop k) := fun i hi => by
  have hi' : k + i < l.length := by simp at hi; omega
  rw [List.getElem_drop, ← h _ hi', Nat.add_assoc]

/-- A segment only depends on its own cells. -/
theorem Seg.congr (h : Seg μ a l) (he : ∀ i < l.length, μ' (a + i) = μ (a + i)) : Seg μ' a l :=
  fun i hi => by rw [he i hi, h i hi]

/-- A segment stays where it is if its cells do not change.  By the default proof of `hs`, the term
`h.keep` carries `h` to a later memory across the steps whose promises are in the context. -/
theorem Seg.keep (h : Seg μ a l) (hs : SameOn (Inside a l.length) μ μ' := by light_keep) :
    Seg μ' a l :=
  h.congr fun i hi => hs _ ⟨by omega, by omega⟩

/-- Writing into a segment. -/
theorem Seg.update_in (h : Seg μ a l) {i : ℕ} (hi : i < l.length) (x : ℤ) :
    Seg (Function.update μ (a + i) x) a (l.set i x) := by
  intro j hj
  have hj' : j < l.length := by simpa using hj
  by_cases hji : j = i
  · subst hji; simp
  · rw [Function.update_of_ne (by omega), List.getElem_set_of_ne (by omega), h j hj']

/-- Writing outside a segment. -/
theorem Seg.update_out (h : Seg μ a l) (hb : b < a ∨ a + l.length ≤ b) (x : ℤ) :
    Seg (Function.update μ b x) a l :=
  h.congr fun i hi => Function.update_of_ne (by omega) _ _

/-- Writing just after a segment makes it longer. -/
theorem Seg.snoc (h : Seg μ a l) (x : ℤ) : Seg (Function.update μ (a + l.length) x) a (l ++ [x]) :=
  seg_append.2 ⟨h.update_out (Or.inr le_rfl) x, by simp [seg_cons]⟩

/-- A segment all of whose cells are kept. -/
theorem Seg.of_sameOn {K : ℕ → Prop} (h : Seg μ b l) (hs : SameOn K μ μ')
    (hK : ∀ i < l.length, K (b + i)) : Seg μ' b l := h.congr fun i hi => hs _ (hK i hi)

theorem SameOutside.refl : SameOutside μ μ a n := SameOn.refl

/-- A larger region may change. -/
theorem SameOutside.mono {a' n' : ℕ} (h : SameOutside μ μ' a n) (ha : a' ≤ a)
    (hn : a + n ≤ a' + n') :
    SameOutside μ μ' a' n' := fun b hb => h b (by omega)

/-- Writing inside the region. -/
theorem SameOutside.update (h : SameOutside μ μ' a n) (hb : a ≤ b ∧ b < a + n) (x : ℤ) :
    SameOutside μ (Function.update μ' b x) a n := fun c hc => by
  rw [Function.update_of_ne (by omega)]; exact h c hc

theorem SameOutside2.refl {m : ℕ} : SameOutside2 μ μ a n b m := SameOn.refl

/-- Writing into one of the two regions. -/
theorem SameOutside2.update {m c : ℕ} (h : SameOutside2 μ μ' a n b m)
    (hc : (a ≤ c ∧ c < a + n) ∨ (b ≤ c ∧ c < b + m)) (x : ℤ) :
    SameOutside2 μ (Function.update μ' c x) a n b m :=
  h.write (by omega) x

/-- A segment that does not meet the region is kept. -/
theorem Seg.of_sameOutside (h : Seg μ b l) (hs : SameOutside μ μ' a n)
    (hd : b + l.length ≤ a ∨ a + n ≤ b) : Seg μ' b l :=
  h.congr fun i hi => hs _ (by omega)

/-- The cells a, a + 1, … hold a list of natural numbers. -/
abbrev SegN (μ : ℕ → ℤ) (a : ℕ) (l : List ℕ) : Prop := Seg μ a (l.map fun x : ℕ => (x : ℤ))

/-- Reading a cell of a segment of natural numbers. -/
theorem SegN.read {l : List ℕ} (h : SegN μ a l) {i : ℕ} (hi : i < l.length) :
    μ (a + i) = ((l.getD i 0 : ℕ) : ℤ) := by
  rw [h i (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]

/-- Reading a cell of a segment of natural numbers, with the proof that the index is in range. -/
theorem SegN.getElem {l : List ℕ} (h : SegN μ a l) {i : ℕ} (hi : i < l.length) :
    μ (a + i) = (l[i] : ℕ) := by
  rw [h i (by simpa using hi), List.getElem_map]

/-- Writing just after a segment of natural numbers makes it longer. -/
theorem SegN.snoc {l : List ℕ} (h : SegN μ a l) (x : ℕ) :
    SegN (Function.update μ (a + l.length) (x : ℤ)) a (l ++ [x]) := by
  simpa [SegN] using Seg.snoc h (x : ℤ)

/-- One more entry of a list of natural numbers is written behind its first k entries. -/
theorem SegN.take_succ {l : List ℕ} {k : ℕ} (h : SegN μ a (l.take k)) (hk : k < l.length) :
    SegN (Function.update μ (a + k) ((l.getD k 0 : ℕ) : ℤ)) a (l.take (k + 1)) := by
  have hsnoc := h.snoc (l.getD k 0)
  rwa [List.length_take, Nat.min_eq_left hk.le, ← List.take_succ_getD l hk 0] at hsnoc

/-- A piece of a segment of natural numbers: w cells from the place lo on. -/
theorem SegN.drop_take {l : List ℕ} (h : SegN μ a l) (lo w : ℕ) :
    SegN μ (a + lo) ((l.drop lo).take w) := by
  simpa only [SegN, List.map_take, List.map_drop] using (Seg.drop h lo).take w

/-- A segment of natural numbers stays where it is if its cells do not change. -/
theorem SegN.keep {l : List ℕ} (h : SegN μ a l)
    (hs : SameOn (Inside a l.length) μ μ' := by light_keep) : SegN μ' a l :=
  Seg.keep h (by simpa using hs)

/-- A segment of natural numbers that does not meet the region is kept. -/
theorem SegN.of_sameOutside {l : List ℕ} (h : SegN μ b l) (hs : SameOutside μ μ' a n)
    (hd : b + l.length ≤ a ∨ a + n ≤ b) : SegN μ' b l :=
  Seg.of_sameOutside h hs (by simpa using hd)

/-- The cells from a on hold the matrix A, row by row. -/
def MatAt {n k : ℕ} (μ : ℕ → ℤ) (a : ℕ) (A : Matrix (Fin n) (Fin k) ℤ) : Prop :=
  ∀ (i : Fin n) (j : Fin k), μ (a + i * k + j) = A i j

/-- A matrix stays where it is if its cells do not change. -/
theorem MatAt.congr {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℤ} (h : MatAt μ a A)
    (he : ∀ b, a ≤ b → b < a + n * k → μ' b = μ b) : MatAt μ' a A := fun i j => by
  have := Nat.mul_add_lt_mul i.isLt j.isLt
  rw [he _ (by omega) (by omega)]
  exact h i j

/-- A matrix stays where it is if its cells do not change. -/
theorem MatAt.keep {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℤ} (h : MatAt μ a A)
    (hs : SameOn (Inside a (n * k)) μ μ' := by light_keep) : MatAt μ' a A :=
  h.congr fun b h₁ h₂ => hs b ⟨h₁, h₂⟩

/-- A matrix that lies below e is still there in a memory that agrees below e. -/
theorem MatAt.congr_below {n k e : ℕ} {A : Matrix (Fin n) (Fin k) ℤ} (h : MatAt μ a A)
    (hlow : ∀ x < e, μ' x = μ x) (hle : a + n * k ≤ e) : MatAt μ' a A :=
  h.congr fun b _ hb => hlow b (by omega)

/-- The cells from a on hold the indices I 0, I 1, …. -/
def VecAt {t n : ℕ} (μ : ℕ → ℤ) (a : ℕ) (I : Fin t → Fin n) : Prop :=
  ∀ k : Fin t, μ (a + k.val) = ((I k).val : ℤ)

/-- A vector of indices that has been written as a list. -/
theorem vecAt_of_seg {t n : ℕ} {I : Fin t → Fin n}
    (h : Seg μ a (List.ofFn fun k => ((I k).val : ℤ))) : VecAt μ a I := fun k => by
  rw [h k.val (by simp)]
  simp

/-- A vector of indices stays where it is if its cells do not change. -/
theorem VecAt.keep {t n : ℕ} {I : Fin t → Fin n} (h : VecAt μ a I)
    (hs : SameOn (Inside a t) μ μ' := by light_keep) : VecAt μ' a I :=
  fun k => (hs _ ⟨by omega, by omega⟩).trans (h k)

end Light

end
end

section

/-!
# Derived rules: time that is not typed, blocks, counting loops

The rules of this file spare the typing of step counts.  Ends.next gives the first statement its
time and the rest of the program what is left; Ends.setThen, Ends.storeThen and Ends.iteThen do the
same for one assignment, store or branch, and Ends.setLast, Ends.storeLast and Ends.iteLast treat
the last statement of a program.  `Ends.pieceThen` and `Ends.pieceLast` are the two forms for a
piece of the program that has a lemma of its own.  In every rule the main premises come first, then
the side conditions, and last the comparison of times.  The comparison has the default proof
`light_time`, safety conditions have the default proof `light_side`.

A block is a statement without loops and calls.  s.Runs lim σ R says that the block s runs safely
from σ and ends in a state that satisfies R; Ends.block turns this into a fact about time, with the
cost computed. Ends.whileBlock is the rule for a loop whose body is a block.

Stmt.for i hi body is the loop "for i = 0, …, hi - 1 do body".  The rule Ends.for owns the counter:
the safety of the test and of the increment and the number of steps of the loop are settled here,
once. Ends.forMem is the common case in which the body changes no local variable, so that the
invariant speaks about the memory only.  The three parts of every loop rule are called start, round
and done.  A loop rule is told a bound b on the steps of a round; for a round that is a block with
a name, say xRound, this is xRound.blockCost.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Blocks -/

instance Cond.decidableHolds (σ : State) : (c : Cond) → Decidable (c.Holds σ)
  | .lt a b => inferInstanceAs (Decidable (a.val σ < b.val σ))
  | .eq a b => inferInstanceAs (Decidable (a.val σ = b.val σ))

/-- The state after a block (σ itself for a loop or a call, which are not blocks). -/
@[simp] def Stmt.after : Stmt → State → State
  | .set x e, σ => { σ with loc := Function.update σ.loc x (e.val σ) }
  | .store a e, σ => { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
  | .seq s t, σ => t.after (s.after σ)
  | .ite c s t, σ => if c.Holds σ then s.after σ else t.after σ
  | _, σ => σ

/-- A bound on the number of steps of a block: the longer side of each branch counts (0 for a loop
or a call). -/
@[simp] def Stmt.blockCost : Stmt → ℕ
  | .set _ e => e.cost + 1
  | .store a e => a.cost + e.cost + 1
  | .seq s t => s.blockCost + t.blockCost
  | .ite c s t => c.cost + 1 + max s.blockCost t.blockCost
  | _ => 0

/-- The statement is a block, and its run from σ stays within the limits. -/
@[simp] def Stmt.BlockSafe (lim : Limits) : Stmt → State → Prop
  | .skip, _ => True
  | .set _ e, σ => e.Safe lim σ
  | .store a e, σ => a.Safe lim σ ∧ e.Safe lim σ ∧ lim.Addr (a.val σ)
  | .seq s t, σ => s.BlockSafe lim σ ∧ t.BlockSafe lim (s.after σ)
  | .ite c s t, σ =>
    c.Safe lim σ ∧ (c.Holds σ → s.BlockSafe lim σ) ∧ (¬ c.Holds σ → t.BlockSafe lim σ)
  | _, _ => False

/-- The block s, started in σ, stays within the limits and ends in a state that satisfies R. -/
abbrev Stmt.Runs (lim : Limits) (s : Stmt) (σ : State) (R : State → Prop) : Prop :=
  s.BlockSafe lim σ ∧ R (s.after σ)

/-! ## The default proofs -/

/-- `light_time [t₁, t₂]` compares two numbers of steps, after computing the costs of the
expressions, tests, blocks and argument lists that occur and unfolding the running times `t₁`,
`t₂`. -/
macro "light_time" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first
    | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, $ts,*]
       first | omega | (ring_nf; omega))
    | omega
    | (simp [$ts,*] <;> first | omega | (ring_nf; omega)))

/-- Compares two numbers of steps, after computing the costs of the expressions, tests, blocks and
argument lists that occur. -/
macro "light_time" : tactic => `(tactic| light_time [])

/-- `light_side [h₁, h₂]` proves that an expression or a test stays within the limits, has a given
value, or holds, after putting in the values of the variables.  The facts `h₁`, `h₂` say what the
cells hold that are read, or are definitions to be unfolded; everything else is linear arithmetic
over the hypotheses in the context, to which the two fields of a hypothesis `Std lim` are added. -/
macro "light_side" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic|
    ((try have := Std.space_le (by assumption))
     (try have := Std.const_le (by assumption))
     simp [Limits.Addr, abs_le, -abs_mul, $ts,*] <;> omega))

/-- Proves that an expression or a test stays within the limits, has a given value, or holds, after
putting in the values of the variables, by linear arithmetic over the hypotheses in the context. -/
macro "light_side" : tactic => `(tactic| light_side [])

/-- Proves an inequality between addresses, sizes and bounds by linear arithmetic over the
hypotheses in the context.  A field of a record that is written out, such as
`{ dst := a, len := n }.len`, is computed first. -/
macro "light_arith" : tactic => `(tactic| first | omega | light_side)

/-! ## Rules for blocks -/

/-- A weaker conclusion. -/
theorem Stmt.Runs.mono {s : Stmt} {σ : State} {R R' : State → Prop} (h : s.Runs lim σ R)
    (hR : ∀ σ', R σ' → R' σ') : s.Runs lim σ R' :=
  ⟨h.1, hR _ h.2⟩

/-- Two blocks, one after the other. -/
theorem Stmt.Runs.seq {s t : Stmt} {σ : State} {R : State → Prop}
    (h : s.Runs lim σ fun σ' => t.Runs lim σ' R) : (s ;; t).Runs lim σ R :=
  ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- A branch whose test holds. -/
theorem Stmt.Runs.ite_pos {c : Cond} {s t : Stmt} {σ : State} {R : State → Prop}
    (h : s.Runs lim σ R) (hc : c.Holds σ := by light_side) (hs : c.Safe lim σ := by light_side) :
    (Stmt.ite c s t).Runs lim σ R :=
  ⟨⟨hs, fun _ => h.1, fun hn => absurd hc hn⟩, by simpa only [Stmt.after, if_pos hc] using h.2⟩

/-- A branch whose test fails. -/
theorem Stmt.Runs.ite_neg {c : Cond} {s t : Stmt} {σ : State} {R : State → Prop}
    (h : t.Runs lim σ R) (hc : ¬ c.Holds σ := by light_side) (hs : c.Safe lim σ := by light_side) :
    (Stmt.ite c s t).Runs lim σ R :=
  ⟨⟨hs, fun hp => absurd hp hc, fun _ => h.1⟩, by simpa only [Stmt.after, if_neg hc] using h.2⟩

theorem Ends.of_blockSafe : ∀ {s : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}, s.BlockSafe lim σ →
    s.blockCost ≤ T → Q (s.after σ) → Ends lim P d s σ T Q
  | .skip, _, _, _, _, _, h => Ends.skip h
  | .set _ _, _, _, _, hs, hT, h => Ends.set hs hT h
  | .store _ _, _, _, _, hs, hT, h => Ends.store hs.1 hs.2.1 hs.2.2 hT h
  | .seq s t, _, _, _, hs, hT, h =>
    Ends.seq s.blockCost t.blockCost
      (Ends.of_blockSafe hs.1 le_rfl (Ends.of_blockSafe hs.2 le_rfl h)) hT
  | .ite c s t, σ, _, _, hs, hT, h =>
    Ends.ite (max s.blockCost t.blockCost) hs.1
      (fun hc => Ends.of_blockSafe (hs.2.1 hc) (le_max_left _ _)
        (by simpa only [Stmt.after, if_pos hc] using h))
      (fun hc => Ends.of_blockSafe (hs.2.2 hc) (le_max_right _ _)
        (by simpa only [Stmt.after, if_neg hc] using h))
      hT
  | .while _ _, _, _, _, hs, _, _ => hs.elim
  | .call _ _ _, _, _, _, hs, _, _ => hs.elim

/-- **Blocks.**  A block that runs safely from σ ends within any T ≥ s.blockCost, in the state
s.after σ. -/
theorem Ends.block {s : Stmt} {σ : State} {T : ℕ} {Q : State → Prop} (h : s.Runs lim σ Q)
    (hT : s.blockCost ≤ T := by light_time) : Ends lim P d s σ T Q :=
  Ends.of_blockSafe h.1 hT h.2

/-! ## Sequencing: what is left of the time goes to the rest of the program -/

/-- The first statement gets T₁ steps, the rest of the program what is left of T. -/
theorem Ends.next {σ : State} {T : ℕ} {s₁ s₂ : Stmt} {Q : State → Prop} (T₁ : ℕ)
    (h : Ends lim P d s₁ σ T₁ fun σ' => Ends lim P d s₂ σ' (T - T₁) Q)
    (hT : T₁ ≤ T := by light_time) : Ends lim P d (s₁ ;; s₂) σ T Q :=
  Ends.seq T₁ (T - T₁) h (by omega)

/-- Brackets do not matter: a piece of several statements, followed by the rest of the program, is
run statement by statement. -/
theorem Ends.seqAssoc {σ : State} {T : ℕ} {s₁ s₂ s₃ : Stmt} {Q : State → Prop}
    (h : Ends lim P d (s₁ ;; (s₂ ;; s₃)) σ T Q) : Ends lim P d ((s₁ ;; s₂) ;; s₃) σ T Q := by
  obtain ⟨σ', _, he, hc, hq⟩ := h
  cases he with
  | seq he₁ he₂₃ =>
    cases he₂₃ with
    | seq he₂ he₃ => exact ⟨σ', _, .seq (.seq he₁ he₂) he₃, by omega, hq⟩

/-- A `skip` before the rest of the program takes no step. -/
theorem Ends.skipThen {σ : State} {T : ℕ} {s : Stmt} {Q : State → Prop} (h : Ends lim P d s σ T Q) :
    Ends lim P d (.skip ;; s) σ T Q :=
  Ends.seq 0 T (Ends.skip h) (by omega)

/-- A `skip` may be put behind a statement. -/
theorem Ends.skipLast {σ : State} {T : ℕ} {s : Stmt} {Q : State → Prop}
    (h : Ends lim P d (s ;; .skip) σ T Q) : Ends lim P d s σ T Q := by
  obtain ⟨σ', _, he, hc, hq⟩ := h
  cases he with
  | seq he₁ he₂ =>
    cases he₂
    exact ⟨σ', _, he₁, by omega, hq⟩

/-- A program that is defined as a sequence may be treated as the sequence. -/
theorem Ends.seqSelf {σ : State} {T : ℕ} {s₁ s₂ : Stmt} {Q : State → Prop}
    (h : Ends lim P d (s₁ ;; s₂) σ T Q) : Ends lim P d (s₁ ;; s₂) σ T Q :=
  h

/-- A piece of the program about which `h` is known, followed by the rest of the program, which gets
the steps that are left. -/
theorem Ends.pieceThen {σ : State} {T T₁ : ℕ} {s₁ s₂ : Stmt} {R Q : State → Prop}
    (h : Ends lim P d s₁ σ T₁ R) (rest : ∀ σ', R σ' → Ends lim P d s₂ σ' (T - T₁) Q)
    (hT : T₁ ≤ T := by light_time) : Ends lim P d (s₁ ;; s₂) σ T Q :=
  Ends.next T₁ (h.mono le_rfl rest) hT

/-- A piece of the program about which `h` is known, at the end of the program. -/
theorem Ends.pieceLast {σ : State} {T T₁ : ℕ} {s : Stmt} {R Q : State → Prop}
    (h : Ends lim P d s σ T₁ R) (rest : ∀ σ', R σ' → Q σ') (hT : T₁ ≤ T := by light_time) :
    Ends lim P d s σ T Q :=
  h.mono hT rest

/-- An assignment at the end of the program. -/
theorem Ends.setLast {loc μ : ℕ → ℤ} {T x : ℕ} {e : Expr} {Q : State → Prop}
    (h : Q ⟨Function.update loc x (e.val ⟨loc, μ⟩), μ⟩)
    (hs : e.Safe lim ⟨loc, μ⟩ := by light_side) (hT : e.cost + 1 ≤ T := by light_time) :
    Ends lim P d (.set x e) ⟨loc, μ⟩ T Q :=
  Ends.set hs hT h

/-- An assignment, followed by the rest of the program. -/
theorem Ends.setThen {loc μ : ℕ → ℤ} {T x : ℕ} {e : Expr} {s : Stmt} {Q : State → Prop}
    (h : Ends lim P d s ⟨Function.update loc x (e.val ⟨loc, μ⟩), μ⟩ (T - (e.cost + 1)) Q)
    (hs : e.Safe lim ⟨loc, μ⟩ := by light_side) (hT : e.cost + 1 ≤ T := by light_time) :
    Ends lim P d (.set x e ;; s) ⟨loc, μ⟩ T Q :=
  Ends.next _ (Ends.set hs le_rfl h) hT

/-- A store at the end of the program. -/
theorem Ends.storeLast {loc μ : ℕ → ℤ} {T : ℕ} {a e : Expr} {Q : State → Prop}
    (h : Q ⟨loc, Function.update μ (a.val ⟨loc, μ⟩).toNat (e.val ⟨loc, μ⟩)⟩)
    (hs : a.Safe lim ⟨loc, μ⟩ ∧ e.Safe lim ⟨loc, μ⟩ ∧ lim.Addr (a.val ⟨loc, μ⟩) := by light_side)
    (hT : a.cost + e.cost + 1 ≤ T := by light_time) : Ends lim P d (.store a e) ⟨loc, μ⟩ T Q :=
  Ends.store hs.1 hs.2.1 hs.2.2 hT h

/-- A store, followed by the rest of the program. -/
theorem Ends.storeThen {loc μ : ℕ → ℤ} {T : ℕ} {a e : Expr} {s : Stmt} {Q : State → Prop}
    (h : Ends lim P d s ⟨loc, Function.update μ (a.val ⟨loc, μ⟩).toNat (e.val ⟨loc, μ⟩)⟩
      (T - (a.cost + e.cost + 1)) Q)
    (hs : a.Safe lim ⟨loc, μ⟩ ∧ e.Safe lim ⟨loc, μ⟩ ∧ lim.Addr (a.val ⟨loc, μ⟩) := by light_side)
    (hT : a.cost + e.cost + 1 ≤ T := by light_time) :
    Ends lim P d (.store a e ;; s) ⟨loc, μ⟩ T Q :=
  Ends.next _ (Ends.storeLast h hs le_rfl) hT

/-- A branch at the end of the program: both sides get the steps that the test leaves. -/
theorem Ends.iteLast {σ : State} {T : ℕ} {c : Cond} {s₁ s₂ : Stmt} {Q : State → Prop}
    (h₁ : c.Holds σ → Ends lim P d s₁ σ (T - (c.cost + 1)) Q)
    (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ (T - (c.cost + 1)) Q)
    (hs : c.Safe lim σ := by light_side) (hT : c.cost + 1 ≤ T := by light_time) :
    Ends lim P d (.ite c s₁ s₂) σ T Q :=
  Ends.ite _ hs h₁ h₂ (by omega)

/-- A branch, followed by the rest of the program: each side, with the rest of the program behind
it, gets the steps that the test leaves. -/
theorem Ends.iteThen {σ : State} {T : ℕ} {c : Cond} {s₁ s₂ s : Stmt} {Q : State → Prop}
    (h₁ : c.Holds σ → Ends lim P d (s₁ ;; s) σ (T - (c.cost + 1)) Q)
    (h₂ : ¬ c.Holds σ → Ends lim P d (s₂ ;; s) σ (T - (c.cost + 1)) Q)
    (hs : c.Safe lim σ := by light_side) (hT : c.cost + 1 ≤ T := by light_time) :
    Ends lim P d (.ite c s₁ s₂ ;; s) σ T Q := by
  by_cases hc : c.Holds σ
  · obtain ⟨σ'', _, he, hk, hq⟩ := h₁ hc
    cases he with
    | seq he₁ he₂ => exact ⟨σ'', _, .seq (.iteTrue hs hc he₁) he₂, by omega, hq⟩
  · obtain ⟨σ'', _, he, hk, hq⟩ := h₂ hc
    cases he with
    | seq he₁ he₂ => exact ⟨σ'', _, .seq (.iteFalse hs hc he₁) he₂, by omega, hq⟩

/-- A branch, followed by the rest of the program, where the test says `p`: the first side is run
under the hypothesis `p`, the second under `¬ p`. -/
theorem Ends.iteIffThen {σ : State} {T : ℕ} {c : Cond} {s₁ s₂ s : Stmt} {Q : State → Prop}
    (p : Prop) (h₁ : p → Ends lim P d (s₁ ;; s) σ (T - (c.cost + 1)) Q)
    (h₂ : ¬ p → Ends lim P d (s₂ ;; s) σ (T - (c.cost + 1)) Q)
    (hs : c.Safe lim σ ∧ (c.Holds σ ↔ p) := by light_side)
    (hT : c.cost + 1 ≤ T := by light_time) : Ends lim P d (.ite c s₁ s₂ ;; s) σ T Q :=
  Ends.iteThen (fun hc => h₁ (hs.2.1 hc)) (fun hc => h₂ fun hp => hc (hs.2.2 hp)) hs.1 hT

/-! ## Loops whose body is a block -/

/-- **Loops whose body is a block.**  I j is the invariant before round j of n rounds.  The time is
computed from body.blockCost. -/
theorem Ends.whileBlock {σ : State} {c : Cond} {body : Stmt} {T : ℕ} {Q : State → Prop}
    (I : ℕ → State → Prop) (n : ℕ) (start : I 0 σ)
    (round : ∀ (j : ℕ) (σ : State), j < n → I j σ →
      c.Safe lim σ ∧ c.Holds σ ∧ body.Runs lim σ (I (j + 1)))
    (done : ∀ σ : State, I n σ → c.Safe lim σ ∧ ¬ c.Holds σ ∧ Q σ)
    (hT : n * (c.cost + 1 + body.blockCost) + (c.cost + 1) ≤ T := by light_time) :
    Ends lim P d (.while c body) σ T Q :=
  Ends.whileConst I n body.blockCost start
    (fun j σ hj hI => ⟨(round j σ hj hI).1, (round j σ hj hI).2.1,
      Ends.block (round j σ hj hI).2.2 le_rfl⟩) done hT

/-! ## Counting loops -/

/-- for i = 0, …, hi - 1 do body. -/
abbrev Stmt.for (i : ℕ) (hi : Expr) (body : Stmt) : Stmt :=
  .set i (k 0) ;; .while (v i <' hi) (body ;; .set i (v i +' k 1))

/-- **Counting loops.**  I j is the invariant before round j.  The bound hi has the value n
throughout, n fits in a word, and the body keeps the counter and takes at most b steps.  The rule
supplies σ.loc i = j; I 0 is asked of σ with 0 in the counter, and I (j + 1) of the state after the
increment. -/
theorem Ends.for {σ : State} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ} {Q : State → Prop}
    (I : ℕ → State → Prop) (n b : ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 })
    (round : ∀ (j : ℕ) (σ : State), j < n → σ.loc i = j → I j σ → Ends lim P d body σ b fun σ' =>
      σ'.loc i = j ∧ I (j + 1) { σ' with loc := Function.update σ'.loc i ((j : ℤ) + 1) })
    (done : ∀ σ : State, σ.loc i = n → I n σ → Q σ)
    (bound : ∀ (j : ℕ) (σ : State), j ≤ n → σ.loc i = j → I j σ → hi.Safe lim σ ∧ hi.val σ = n)
    (hn : (n : ℤ) ≤ lim.word := by omega)
    (hT : n * (hi.cost + b + 7) + hi.cost + 5 ≤ T := by light_time) :
    Ends lim P d (Stmt.for i hi body) σ T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine Ends.seq 2 (n * (hi.cost + b + 7) + hi.cost + 3)
    (Ends.set (by simpa using h0) (by simp) ?_) (by omega)
  refine Ends.whileConst (fun j σ => σ.loc i = j ∧ I j σ) n (b + 4) ⟨by simp, by simpa using start⟩
    ?_ ?_ (le_of_eq (by simp only [Cond.cost, Expr.cost]; ring))
  · rintro j σ hj ⟨hc, hI⟩
    obtain ⟨hs, hv⟩ := bound j σ hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, Ends.seq b 4 ((round j σ hj hc hI).mono le_rfl ?_) le_rfl⟩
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

/-- **Counting loops whose body changes no local variable.**  Before round j the local variables are
the given ones with j in the counter, and I j holds of the memory.  The bound hi has the value n
throughout, n fits in a word, and the body takes at most b steps. -/
theorem Ends.forMem {loc : ℕ → ℤ} {μ : ℕ → ℤ} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ}
    {Q : State → Prop} (I : ℕ → (ℕ → ℤ) → Prop) (n b : ℕ) (start : I 0 μ)
    (round : ∀ (j : ℕ) (μ' : ℕ → ℤ), j < n → I j μ' →
      Ends lim P d body ⟨Function.update loc i j, μ'⟩ b fun σ' =>
        σ'.loc = Function.update loc i j ∧ I (j + 1) σ'.mem)
    (done : ∀ μ' : ℕ → ℤ, I n μ' → Q ⟨Function.update loc i n, μ'⟩)
    (bound : ∀ (j : ℕ) (μ' : ℕ → ℤ), j ≤ n → I j μ' →
      hi.Safe lim ⟨Function.update loc i j, μ'⟩ ∧ hi.val ⟨Function.update loc i j, μ'⟩ = n)
    (hn : (n : ℤ) ≤ lim.word := by omega)
    (hT : n * (hi.cost + b + 7) + hi.cost + 5 ≤ T := by light_time) :
    Ends lim P d (Stmt.for i hi body) ⟨loc, μ⟩ T Q := by
  refine Ends.for (fun j σ => σ.loc = Function.update loc i j ∧ I j σ.mem) n b
    ⟨by simp, start⟩ ?_ ?_ ?_ hn hT
  · rintro j ⟨_, μ'⟩ hj - ⟨rfl, hI⟩
    refine (round j μ' hj hI).mono le_rfl ?_
    rintro ⟨_, μ''⟩ ⟨rfl, hI'⟩
    exact ⟨by simp, by simp, hI'⟩
  · rintro ⟨_, μ'⟩ - ⟨rfl, hI⟩
    exact done μ' hI
  · rintro j ⟨_, μ'⟩ hj - ⟨rfl, hI⟩
    exact bound j μ' hj hI

end Light

end
end

section

/-!
# A statement changes only the local variables that it assigns

`s.assigns` lists the local variables that the statement `s` assigns: the targets of its
assignments and the result variables of its calls.  A run of `s` leaves every other local variable
as it was (`Exec.loc_eq_of_notMem_assigns`), so every fact about `s` may be extended by "all other
locals are as before" (`Ends.keeping`).  A lemma about a piece of program text therefore speaks
about the memory and about the locals that the piece assigns, and about no other local.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The local variables that a statement assigns: the targets of its assignments and the result
variables of its calls. -/
@[simp] def Stmt.assigns : Stmt → List ℕ
  | .skip => []
  | .set x _ => [x]
  | .store _ _ => []
  | .seq s t => s.assigns ++ t.assigns
  | .ite _ s t => s.assigns ++ t.assigns
  | .while _ s => s.assigns
  | .call _ _ x => [x]

/-- A run leaves a local variable that the statement does not assign as it was. -/
theorem Exec.loc_eq_of_notMem_assigns {s : Stmt} {σ σ' : State} {c y : ℕ}
    (h : Exec lim P d s σ σ' c) (hy : y ∉ s.assigns) : σ'.loc y = σ.loc y := by
  induction h with
  | skip => rfl
  | set _ => exact Function.update_of_ne (by simpa using hy) _ _
  | store _ _ _ => rfl
  | seq _ _ ih₁ ih₂ =>
    exact (ih₂ fun h => hy (List.mem_append_right _ h)).trans
      (ih₁ fun h => hy (List.mem_append_left _ h))
  | iteTrue _ _ _ ih => exact ih fun h => hy (List.mem_append_left _ h)
  | iteFalse _ _ _ ih => exact ih fun h => hy (List.mem_append_right _ h)
  | whileFalse _ _ => rfl
  | whileTrue _ _ _ _ ih₁ ih₂ => exact (ih₂ hy).trans (ih₁ hy)
  | call _ _ _ _ _ => exact Function.update_of_ne (by simpa using hy) _ _

/-- **All other locals are as before.**  Whatever holds after a statement, it also holds that the
locals that the statement does not assign are unchanged. -/
theorem Ends.keeping {s : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d s σ T Q) :
    Ends lim P d s σ T fun σ' => Q σ' ∧ ∀ y ∉ s.assigns, σ'.loc y = σ.loc y := by
  obtain ⟨σ', c, he, hc, hq⟩ := h
  exact ⟨σ', c, he, hc, hq, fun _ hy => he.loc_eq_of_notMem_assigns hy⟩

/-- **All other locals are as before**, for a list `xs` that contains the locals that the statement
assigns. -/
theorem Ends.keepingBut {s : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d s σ T Q) (xs : List ℕ) (hxs : s.assigns ⊆ xs := by simp) :
    Ends lim P d s σ T fun σ' => Q σ' ∧ ∀ y ∉ xs, σ'.loc y = σ.loc y :=
  h.keeping.mono le_rfl fun _ hq => ⟨hq.1, fun y hy => hq.2 y fun hmem => hy (hxs hmem)⟩

end Light

end
end

section

/-!
# Local variables as a list

In the proof of a procedure body the state is written out as ⟨frame [a, b, …], μ⟩: the list
holds the local variables 0, 1, …, and all further ones are 0.  An assignment to local x replaces
entry x of the list (setLocal).  The rules of this file treat one statement each.  They are told the
value that is assigned or stored, and they ask for one fact about each expression: that its
evaluation stays within the limits and gives this value (Expr.Gives).  This fact and the comparison
of the costs are proved by default from the hypotheses in the context.  Ends.forFrame and
Ends.forShape are the rules for counting loops in this form.  In the names of the rules, To says
that the state is ⟨frame l, μ⟩.

Locals by name, and locals whose values do not matter:

* `setLocals l [(x, a), (y, b), …]` is the list `l` after the assignments `x := a`, `y := b`, ….
  With the names of the locals for `x`, `y`, … it describes the locals of a procedure by name:
  `setLocals [] [(Size, n), (Bound, U), …]`.
* `updateLocals loc [(x, a), (y, b), …]` is the same for locals that are not given as a list.  A
  lemma about a piece of text that several procedures share is stated for arbitrary locals `loc`.
* `refreshLocals l loc xs` is the list `l` with the entries `xs` read from `loc`.
* `LocalsBut xs l loc` says that `loc` agrees with `frame l` except perhaps at the locals `xs`.  In
  an invariant, `xs` are the scratch variables.  `Ends.asFrame` goes from such locals to a list, and
  `LocalsBut.of_eq` comes back.
* `Ends.pieceTo` and `Ends.pieceToThen` use a lemma about a piece of text that assigns only the
  locals `xs`: afterwards the locals are `refreshLocals l loc' xs`, where `loc'` are the locals of
  which the lemma speaks.  The lemma need not mention the locals that the piece does not assign.
* `Ends.forScratch` is the rule for a counting loop whose body may change the scratch variables
  `xs`: the round says nothing about the locals.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The list of the locals -/

/-- The list of the locals after an assignment of z to local x.  A list that is too short is filled
up with zeros. -/
@[simp] def setLocal : List ℤ → ℕ → ℤ → List ℤ
  | [], 0, z => [z]
  | [], x + 1, z => 0 :: setLocal [] x z
  | _ :: l, 0, z => z :: l
  | a :: l, x + 1, z => a :: setLocal l x z

/-- Reading a local after an assignment. -/
theorem frame_setLocal : ∀ (l : List ℤ) (x : ℕ) (z : ℤ) (y : ℕ),
    frame (setLocal l x z) y = if y = x then z else frame l y
  | [], 0, z, 0 => by simp
  | [], 0, z, y + 1 => by simp
  | [], x + 1, z, 0 => by simp
  | [], x + 1, z, y + 1 => by simpa using frame_setLocal [] x z y
  | a :: l, 0, z, 0 => by simp
  | a :: l, 0, z, y + 1 => by simp
  | a :: l, x + 1, z, 0 => by simp
  | a :: l, x + 1, z, y + 1 => by simpa using frame_setLocal l x z y

/-- An assignment to a local, in terms of the list. -/
theorem update_frame_setLocal (l : List ℤ) (x : ℕ) (z : ℤ) :
    Function.update (frame l) x z = frame (setLocal l x z) := by
  funext y
  rw [frame_setLocal, Function.update_apply]

/-- Zeros at the end of the list do not matter. -/
theorem frame_append_zeros (l : List ℤ) (n : ℕ) : frame (l ++ List.replicate n 0) = frame l := by
  funext y
  simp only [frame, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate]
  split_ifs with h1 h2
  · rfl
  · rw [List.getElem?_eq_none (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by omega)]

/-! ## The value of an expression -/

/-- The evaluation of e in σ stays within the limits and gives z. -/
@[simp] def Expr.Gives (lim : Limits) (σ : State) (e : Expr) (z : ℤ) : Prop :=
  e.Safe lim σ ∧ e.val σ = z

/-! ## One statement -/

section rules

variable {l : List ℤ} {μ : ℕ → ℤ} {T : ℕ} {Q : State → Prop}

/-- `x := e`, where e gives z, for locals that are not given as a list. -/
theorem Ends.setVal {loc : ℕ → ℤ} {x : ℕ} {e : Expr} (z : ℤ) (h : Q ⟨Function.update loc x z, μ⟩)
    (he : e.Gives lim ⟨loc, μ⟩ z := by light_side) (hT : e.cost + 1 ≤ T := by light_time) :
    Ends lim P d (.set x e) ⟨loc, μ⟩ T Q :=
  Ends.set he.1 hT (he.2 ▸ h)

/-- `x := e ; s`, where e gives z, for locals that are not given as a list. -/
theorem Ends.setValThen {loc : ℕ → ℤ} {x : ℕ} {e : Expr} {s : Stmt} (z : ℤ)
    (h : Ends lim P d s ⟨Function.update loc x z, μ⟩ (T - (e.cost + 1)) Q)
    (he : e.Gives lim ⟨loc, μ⟩ z := by light_side) (hT : e.cost + 1 ≤ T := by light_time) :
    Ends lim P d (.set x e ;; s) ⟨loc, μ⟩ T Q :=
  Ends.next _ (Ends.setVal z h he le_rfl) hT

/-- `x := e`, where e gives z. -/
theorem Ends.setTo {x : ℕ} {e : Expr} (z : ℤ) (h : Q ⟨frame (setLocal l x z), μ⟩)
    (he : e.Gives lim ⟨frame l, μ⟩ z := by light_side)
    (hT : e.cost + 1 ≤ T := by light_time) :
    Ends lim P d (.set x e) ⟨frame l, μ⟩ T Q := by
  refine Ends.set he.1 hT ?_
  rw [he.2]
  simp only [update_frame_setLocal]
  exact h

/-- `x := e ; s`, where e gives z.  The rest s of the text gets the steps that are left. -/
theorem Ends.setToThen {x : ℕ} {e : Expr} {s : Stmt} (z : ℤ)
    (h : Ends lim P d s ⟨frame (setLocal l x z), μ⟩ (T - (e.cost + 1)) Q)
    (he : e.Gives lim ⟨frame l, μ⟩ z := by light_side)
    (hT : e.cost + 1 ≤ T := by light_time) :
    Ends lim P d (.set x e ;; s) ⟨frame l, μ⟩ T Q :=
  Ends.next _ (Ends.setTo z h he le_rfl) hT

/-- `mem[a] := e`, where a gives the address b, which lies in the memory, and e gives z. -/
theorem Ends.storeTo {a e : Expr} (b : ℕ) (z : ℤ) (h : Q ⟨frame l, Function.update μ b z⟩)
    (he : a.Gives lim ⟨frame l, μ⟩ b ∧ e.Gives lim ⟨frame l, μ⟩ z ∧ b < lim.space := by
      light_side)
    (hT : a.cost + e.cost + 1 ≤ T := by light_time) :
    Ends lim P d (.store a e) ⟨frame l, μ⟩ T Q := by
  obtain ⟨⟨ha, hav⟩, ⟨he, hev⟩, hb⟩ := he
  refine Ends.store ha he ?_ hT ?_
  · rw [hav]
    exact ⟨Int.natCast_nonneg b, by exact_mod_cast hb⟩
  · rw [hav, hev, Int.toNat_natCast]
    exact h

/-- `mem[a] := e ; s`, where a gives the address b, which lies in the memory, and e gives z. -/
theorem Ends.storeToThen {a e : Expr} {s : Stmt} (b : ℕ) (z : ℤ)
    (h : Ends lim P d s ⟨frame l, Function.update μ b z⟩ (T - (a.cost + e.cost + 1)) Q)
    (he : a.Gives lim ⟨frame l, μ⟩ b ∧ e.Gives lim ⟨frame l, μ⟩ z ∧ b < lim.space := by
      light_side)
    (hT : a.cost + e.cost + 1 ≤ T := by light_time) :
    Ends lim P d (.store a e ;; s) ⟨frame l, μ⟩ T Q :=
  Ends.next _ (Ends.storeTo b z h he le_rfl) hT

/-- **Counting loops whose body is a block that changes no local variable**, with the locals as a
list.  Before round j the locals are the given ones with j in the counter, and I j holds of the
memory.  The bound hi gives n, and n fits in a word.  The round is a goal about the body, for the
rules of this file, and its time is body.blockCost, so that no number is typed.  A loop or a call
counts 0 steps in blockCost; for a body that contains one use Ends.forShape. -/
theorem Ends.forFrame {i : ℕ} {hi : Expr} {body : Stmt} (I : ℕ → (ℕ → ℤ) → Prop) (n : ℕ)
    (start : I 0 μ)
    (round : ∀ (j : ℕ) (μ' : ℕ → ℤ), j < n → I j μ' →
      Ends lim P d body ⟨frame (setLocal l i j), μ'⟩ body.blockCost fun σ' =>
        σ'.loc = frame (setLocal l i j) ∧ I (j + 1) σ'.mem)
    (done : ∀ μ' : ℕ → ℤ, I n μ' → Q ⟨frame (setLocal l i n), μ'⟩)
    (bound : ∀ (j : ℕ) (μ' : ℕ → ℤ), j ≤ n → I j μ' →
      hi.Gives lim ⟨frame (setLocal l i j), μ'⟩ n := by intros; light_side)
    (hn : (n : ℤ) ≤ lim.word := by omega)
    (hT : n * (hi.cost + body.blockCost + 7) + hi.cost + 5 ≤ T := by light_time) :
    Ends lim P d (Stmt.for i hi body) ⟨frame l, μ⟩ T Q := by
  refine Ends.forMem I n body.blockCost start ?_ ?_ ?_ hn hT
  · intro j μ' hj hI
    rw [update_frame_setLocal]
    exact round j μ' hj hI
  · intro μ' hI
    rw [update_frame_setLocal]
    exact done μ' hI
  · intro j μ' hj hI
    rw [update_frame_setLocal]
    exact bound j μ' hj hI

/-- **Counting loops whose body may change scratch variables.**  S j s μ' is the state before round
j, with the values s of the scratch variables and the memory μ'; I j holds of the memory.  The
counter of S j s μ' holds j, and S (j + 1) s μ' is S j s μ' with the counter increased; for a shape
fun j s μ' => ⟨frame [.., j, s], μ'⟩ both are proved by default.  The bound hi gives n, n fits in a
word, and the body keeps the shape and takes at most b steps. -/
theorem Ends.forShape {β : Type} {loc : ℕ → ℤ} {i : ℕ} {hi : Expr} {body : Stmt}
    (S : ℕ → β → (ℕ → ℤ) → State) (I : ℕ → (ℕ → ℤ) → Prop) (n b : ℕ) (s₀ : β) (start : I 0 μ)
    (round : ∀ (j : ℕ) (s : β) (μ' : ℕ → ℤ), j < n → I j μ' →
      Ends lim P d body (S j s μ') b fun σ' => ∃ s' μ'', σ' = S j s' μ'' ∧ I (j + 1) μ'')
    (done : ∀ (s : β) (μ' : ℕ → ℤ), I n μ' → Q (S n s μ'))
    (first : (⟨Function.update loc i 0, μ⟩ : State) = S 0 s₀ μ := by
      first | (simp only [update_frame_setLocal]; rfl) | simp [update_frame_setLocal])
    (bound : ∀ (j : ℕ) (s : β) (μ' : ℕ → ℤ), j ≤ n → I j μ' → hi.Gives lim (S j s μ') n := by
      intros; light_side)
    (counter : ∀ (j : ℕ) (s : β) (μ' : ℕ → ℤ), (S j s μ').loc i = j := by intros; simp)
    (next : ∀ (j : ℕ) (s : β) (μ' : ℕ → ℤ),
      (⟨Function.update (S j s μ').loc i ((j : ℤ) + 1), (S j s μ').mem⟩ : State) =
        S (j + 1) s μ' := by
      intros; first | (simp only [update_frame_setLocal]; rfl) | simp [update_frame_setLocal])
    (hn : (n : ℤ) ≤ lim.word := by omega)
    (hT : n * (hi.cost + b + 7) + hi.cost + 5 ≤ T := by light_time) :
    Ends lim P d (Stmt.for i hi body) ⟨loc, μ⟩ T Q := by
  refine Ends.for (fun j σ' => ∃ s μ', σ' = S j s μ' ∧ I j μ') n b ⟨s₀, μ, first, start⟩ ?_ ?_ ?_
    hn hT
  · rintro j _ hj - ⟨s, μ', rfl, hI⟩
    refine (round j s μ' hj hI).mono le_rfl ?_
    rintro _ ⟨s', μ'', rfl, hI'⟩
    exact ⟨counter j s' μ'', s', μ'', next j s' μ'', hI'⟩
  · rintro _ - ⟨s, μ', rfl, hI⟩
    exact done s μ' hI
  · rintro j _ hj - ⟨s, μ', rfl, hI⟩
    exact bound j s μ' hj hI

end rules

/-! ## Locals by name, and locals whose values do not matter -/

/-- The list of the locals after several assignments, each given as a local and its value. -/
@[simp] def setLocals (l : List ℤ) : List (ℕ × ℤ) → List ℤ
  | [] => l
  | p :: ps => setLocals (setLocal l p.1 p.2) ps

/-- The local variables after several assignments, each given as a local and its value. -/
@[simp] def updateLocals (loc : ℕ → ℤ) : List (ℕ × ℤ) → ℕ → ℤ
  | [] => loc
  | p :: ps => updateLocals (Function.update loc p.1 p.2) ps

/-- Several assignments, in terms of the list. -/
theorem updateLocals_frame : ∀ (ps : List (ℕ × ℤ)) (l : List ℤ),
    updateLocals (frame l) ps = frame (setLocals l ps)
  | [], _ => rfl
  | p :: ps, l => by
    rw [updateLocals, update_frame_setLocal, updateLocals_frame ps, setLocals]

/-- The list `l` of the locals, with the entries `xs` read from `loc`. -/
@[simp] def refreshLocals (l : List ℤ) (loc : ℕ → ℤ) : List ℕ → List ℤ
  | [] => l
  | x :: xs => refreshLocals (setLocal l x (loc x)) loc xs

/-- Reading a local of `refreshLocals l loc xs`. -/
theorem frame_refreshLocals (loc : ℕ → ℤ) (y : ℕ) : ∀ (xs : List ℕ) (l : List ℤ),
    frame (refreshLocals l loc xs) y = if y ∈ xs then loc y else frame l y
  | [], l => by simp
  | x :: xs, l => by
    rw [refreshLocals, frame_refreshLocals loc y xs, frame_setLocal]
    by_cases hx : y = x
    · subst hx
      simp
    · simp [hx]

/-- Two lists give the same local variables: they are equal up to zeros at the end. -/
def SameFrame (l m : List ℤ) : Prop := frame l = frame m

/-- The empty list gives the same locals as itself. -/
@[simp] theorem sameFrame_nil : SameFrame [] [] := rfl

/-- Two lists give the same locals if their heads are equal and their tails give the same locals. -/
@[simp] theorem sameFrame_cons_cons {a b : ℤ} {l m : List ℤ} :
    SameFrame (a :: l) (b :: m) ↔ a = b ∧ SameFrame l m :=
  ⟨fun h => ⟨congrFun h 0, funext fun i => congrFun h (i + 1)⟩, fun h => funext fun i => by
    cases i with
    | zero => exact h.1
    | succ i => exact congrFun h.2 i⟩

/-- A list gives the same locals as the empty list if all its entries are 0. -/
@[simp] theorem sameFrame_cons_nil {a : ℤ} {l : List ℤ} :
    SameFrame (a :: l) [] ↔ a = 0 ∧ SameFrame l [] :=
  ⟨fun h => ⟨congrFun h 0, funext fun i => congrFun h (i + 1)⟩, fun h => funext fun i => by
    cases i with
    | zero => exact h.1
    | succ i => exact congrFun h.2 i⟩

/-- The empty list gives the same locals as a list all of whose entries are 0. -/
@[simp] theorem sameFrame_nil_cons {b : ℤ} {m : List ℤ} :
    SameFrame [] (b :: m) ↔ b = 0 ∧ SameFrame [] m :=
  ⟨fun h => ⟨(congrFun h 0).symm, funext fun i => congrFun h (i + 1)⟩, fun h => funext fun i => by
    cases i with
    | zero => exact h.1.symm
    | succ i => exact congrFun h.2 i⟩

/-- The local variables `loc` are those of the list `l`, except perhaps the locals `xs`. -/
def LocalsBut (xs : List ℕ) (l : List ℤ) (loc : ℕ → ℤ) : Prop :=
  ∀ y ∉ xs, loc y = frame l y

section
variable {xs : List ℕ} {l l' : List ℤ} {loc μ : ℕ → ℤ}

/-- Locals that agree with a list except at `xs` are themselves given by a list. -/
theorem LocalsBut.eq_frame (h : LocalsBut xs l loc) : loc = frame (refreshLocals l loc xs) := by
  funext y
  rw [frame_refreshLocals]
  split_ifs with hy
  · rfl
  · exact h y hy

/-- An assignment, on both sides. -/
theorem LocalsBut.update (h : LocalsBut xs l loc) (x : ℕ) (z : ℤ) :
    LocalsBut xs (setLocal l x z) (Function.update loc x z) := by
  intro y hy
  rw [frame_setLocal, Function.update_apply, h y hy]

/-- Two lists agree except at `xs` if they give the same locals once these entries are copied.  For
two lists that are written out, the hypothesis amounts to the equations between their entries, where
an entry that is missing counts as 0. -/
theorem LocalsBut.of_eq (h : SameFrame (refreshLocals l (frame l') xs) l') :
    LocalsBut xs l (frame l') := by
  intro y hy
  have hread := frame_refreshLocals (frame l') y xs l
  rw [h, if_neg hy] at hread
  exact hread

/-! ## A piece of program text with a lemma of its own -/

variable {T T₁ : ℕ} {s s₁ s₂ : Stmt} {Q R : State → Prop}

/-- **From locals that are described by `LocalsBut` to a list.**  The entries `xs` of the list are
read from `loc`. -/
theorem Ends.asFrame (h : LocalsBut xs l loc)
    (hs : Ends lim P d s ⟨frame (refreshLocals l loc xs), μ⟩ T Q) :
    Ends lim P d s ⟨loc, μ⟩ T Q := by
  rw [h.eq_frame]
  exact hs

/-- **A piece of text that assigns only the locals `xs`**, at the end of the program.  `h` is the
lemma about the piece.  Afterwards the locals are the list `l` with the entries `xs` read from the
locals `loc'` of which the lemma speaks. -/
theorem Ends.pieceTo (xs : List ℕ) (h : Ends lim P d s ⟨frame l, μ⟩ T₁ R)
    (done : ∀ loc' μ', R ⟨loc', μ'⟩ → Q ⟨frame (refreshLocals l loc' xs), μ'⟩)
    (hxs : s.assigns ⊆ xs := by simp) (hT : T₁ ≤ T := by light_time) :
    Ends lim P d s ⟨frame l, μ⟩ T Q := by
  refine h.keeping.mono hT ?_
  rintro ⟨loc', μ'⟩ ⟨hR, hkeep⟩
  have hloc : LocalsBut xs l loc' := fun y hy => hkeep y fun hmem => hy (hxs hmem)
  rw [hloc.eq_frame]
  exact done loc' μ' hR

/-- **A piece of text that assigns only the locals `xs`**, followed by the rest of the program,
which gets the steps that are left. -/
theorem Ends.pieceToThen (xs : List ℕ) (h : Ends lim P d s₁ ⟨frame l, μ⟩ T₁ R)
    (rest : ∀ loc' μ', R ⟨loc', μ'⟩ →
      Ends lim P d s₂ ⟨frame (refreshLocals l loc' xs), μ'⟩ (T - T₁) Q)
    (hxs : s₁.assigns ⊆ xs := by simp) (hT : T₁ ≤ T := by light_time) :
    Ends lim P d (s₁ ;; s₂) ⟨frame l, μ⟩ T Q :=
  Ends.next T₁ (Ends.pieceTo xs h rest hxs le_rfl) hT

/-! ## Counting loops with scratch variables -/

/-- **Counting loops whose body may change the scratch variables `xs`.**  Before round j the locals
are the given ones with j in the counter and anything in the scratch variables, and I j holds of the
memory.  The round says nothing about the locals.  The counter is not among the scratch variables,
so the body does not assign it.  The bound hi gives n, n fits in a word, and the body takes at most
b steps. -/
theorem Ends.forScratch {i : ℕ} {hi : Expr} {body : Stmt} (xs : List ℕ)
    (I : ℕ → (ℕ → ℤ) → Prop) (n b : ℕ) (start : I 0 μ)
    (round : ∀ (j : ℕ) (loc' μ' : ℕ → ℤ), j < n → I j μ' →
      Ends lim P d body ⟨frame (setLocal (refreshLocals l loc' xs) i j), μ'⟩ b fun σ' =>
        I (j + 1) σ'.mem)
    (done : ∀ loc' μ' : ℕ → ℤ, I n μ' → Q ⟨frame (setLocal (refreshLocals l loc' xs) i n), μ'⟩)
    (bound : ∀ (j : ℕ) (loc' μ' : ℕ → ℤ), j ≤ n → I j μ' →
      hi.Gives lim ⟨frame (setLocal (refreshLocals l loc' xs) i j), μ'⟩ n := by intros; light_side)
    (hxs : body.assigns ⊆ xs := by simp) (hcounter : i ∉ xs := by simp)
    (hn : (n : ℤ) ≤ lim.word := by omega)
    (hT : n * (hi.cost + b + 7) + hi.cost + 5 ≤ T := by light_time) :
    Ends lim P d (Stmt.for i hi body) ⟨frame l, μ⟩ T Q := by
  have shape (j : ℕ) {σ : State} (hσ : LocalsBut (i :: xs) l σ.loc) (hj : σ.loc i = j) :
      σ = ⟨frame (setLocal (refreshLocals l σ.loc xs) i j), σ.mem⟩ := by
    refine congrArg (State.mk · σ.mem) (funext fun y => ?_)
    rw [frame_setLocal, frame_refreshLocals]
    split_ifs with hy hy'
    · rw [hy, hj]
    · rfl
    · exact hσ y (by simp [hy, hy'])
  refine Ends.for (fun j σ => LocalsBut (i :: xs) l σ.loc ∧ I j σ.mem) n b
    ⟨fun y hy => Function.update_of_ne (by simp at hy; exact hy.1) _ _, start⟩ ?_ ?_ ?_ hn hT
  · rintro j σ hj hc ⟨hσ, hI⟩
    rw [shape j hσ hc]
    refine (round j σ.loc σ.mem hj hI).keeping.mono le_rfl ?_
    rintro σ' ⟨hI', hkeep⟩
    have hsame (y : ℕ) (hy : y ∉ xs) : σ'.loc y = σ.loc y := by
      rw [hkeep y fun hmem => hy (hxs hmem), ← shape j hσ hc]
    refine ⟨(hsame i hcounter).trans hc, fun y hy => ?_, hI'⟩
    simp only [List.mem_cons, not_or] at hy
    exact ((Function.update_of_ne hy.1 _ _).trans (hsame y hy.2)).trans
      (hσ y (by simp [hy.1, hy.2]))
  · rintro σ hc ⟨hσ, hI⟩
    rw [shape n hσ hc]
    exact done σ.loc σ.mem hI
  · rintro j σ hj hc ⟨hσ, hI⟩
    rw [shape j hσ hc]
    exact bound j σ.loc σ.mem hj hI

end

end Light

end
end

section

/-!
# Calls

Meets lim P p d vals μ T R is the specification of a procedure: procedure number p of the program P,
run at depth d on the arguments vals in the memory μ, ends within T steps with a result and a memory
that satisfy R. A routine is proved to meet such a specification (Meets.of_body), and a caller uses
the specification only, so that the proof of a caller does not depend on the body of a callee.

The specification of a routine x, as its callers assume it, has the form
`∀ (data) μ, hypotheses → ∀ d, d + k ≤ lim.depth → Meets lim P p d vals μ T R`.  Here k is the
number of levels of calls that x needs below itself, and d, the depth at which the body of x runs,
comes last.

There is one rule for calls, in four forms.  It is told the fact about the callee, from which it
reads the values of the arguments, the time and what holds afterwards, and it asks for what follows
the call.  Three side goals have default proofs: the arguments are safe and have these values, one
more level of calls is allowed, and the time suffices.  Ends.callTo and Ends.callToThen are the rule
for a state ⟨frame l, μ⟩; Ends.callLast and Ends.callThen are the same for local variables that are
not given as a list.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Specifications of procedures -/

/-- Procedure number p of the program P, run at depth d on the arguments vals in the memory μ, ends
within T steps with a result r and a memory μ' that satisfy R r μ'. -/
def Meets (lim : Limits) (P : Program) (p d : ℕ) (vals : List ℤ) (μ : ℕ → ℤ) (T : ℕ)
    (R : ℤ → (ℕ → ℤ) → Prop) : Prop :=
  ∃ body, P[p]? = some body ∧ Ends lim P d body ⟨frame vals, μ⟩ T fun σ' => R (σ'.loc 0) σ'.mem

section
variable {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {T T' : ℕ} {R R' : ℤ → (ℕ → ℤ) → Prop}

/-- From a theorem about a body to the specification. -/
theorem Meets.of_body {args : List ℤ} {Q : ℤ → (ℕ → ℤ) → Prop} {body : Stmt}
    (hp : P[p]? = some body)
    (h : Ends lim P d body ⟨frame args, μ⟩ T fun σ' => Q (σ'.loc 0) σ'.mem) :
    Meets lim P p d args μ T Q :=
  ⟨body, hp, h⟩

/-- More time and a weaker conclusion. -/
theorem Meets.mono (h : Meets lim P p d vals μ T R) (hT : T ≤ T') (hR : ∀ r μ', R r μ' → R' r μ') :
    Meets lim P p d vals μ T' R' := by
  obtain ⟨body, hp, he⟩ := h
  exact ⟨body, hp, he.mono hT fun _ => hR _ _⟩

/-- A specification holds with every larger bound on the time. -/
theorem Meets.mono_time (h : Meets lim P p d vals μ T R) (hT : T ≤ T' := by omega) :
    Meets lim P p d vals μ T' R :=
  h.mono hT fun _ _ hR => hR

/-- A specification whose time is a constant times a shape holds for every larger constant. -/
theorem Meets.mono_const {c c' S : ℕ} (h : Meets lim P p d vals μ (c * S) R) (hc : c ≤ c') :
    Meets lim P p d vals μ (c' * S) R :=
  h.mono_time (Nat.mul_le_mul_right _ hc)

/-- A specification holds for the program with more procedures appended. -/
theorem Meets.append (h : Meets lim P p d vals μ T R) (P' : Program) :
    Meets lim (P ++ P') p d vals μ T R := by
  obtain ⟨body, hp, he⟩ := h
  exact ⟨body, getElem?_append_of_eq_some hp P', he.append P'⟩

end

/-! ## The rule for calls -/

section
variable {loc μ : ℕ → ℤ} {l : List ℤ} {T T' p x : ℕ} {args : List Expr} {vals : List ℤ}
  {R : ℤ → (ℕ → ℤ) → Prop} {Q : State → Prop} {s : Stmt}

/-- `x := p(args)`, where the arguments give vals.  The procedure runs at depth d + 1. -/
theorem Ends.callLast (hp : Meets lim P p (d + 1) vals μ T' R)
    (h : ∀ r μ', R r μ' → Q ⟨Function.update loc x r, μ'⟩)
    (ha : (∀ e ∈ args, e.Safe lim ⟨loc, μ⟩) ∧ args.map (·.val ⟨loc, μ⟩) = vals := by light_side)
    (hd : d < lim.depth := by omega)
    (hT : (args.map Expr.cost).sum + 2 + T' ≤ T := by light_time) :
    Ends lim P d (.call p args x) ⟨loc, μ⟩ T Q := by
  obtain ⟨body, hb, he⟩ := hp
  obtain ⟨hs, rfl⟩ := ha
  exact Ends.call T' hs hb hd (he.mono le_rfl fun _ hR => h _ _ hR) hT

/-- `x := p(args) ; s`.  The rest s of the text gets the steps that are left. -/
theorem Ends.callThen (hp : Meets lim P p (d + 1) vals μ T' R)
    (h : ∀ r μ', R r μ' → Ends lim P d s ⟨Function.update loc x r, μ'⟩
      (T - ((args.map Expr.cost).sum + 2 + T')) Q)
    (ha : (∀ e ∈ args, e.Safe lim ⟨loc, μ⟩) ∧ args.map (·.val ⟨loc, μ⟩) = vals := by light_side)
    (hd : d < lim.depth := by omega)
    (hT : (args.map Expr.cost).sum + 2 + T' ≤ T := by light_time) :
    Ends lim P d (.call p args x ;; s) ⟨loc, μ⟩ T Q :=
  Ends.next _ (Ends.callLast hp h ha hd le_rfl) hT

/-- `x := p(args)`, with the local variables as a list.  The procedure runs at depth d + 1. -/
theorem Ends.callTo (hp : Meets lim P p (d + 1) vals μ T' R)
    (h : ∀ r μ', R r μ' → Q ⟨frame (setLocal l x r), μ'⟩)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, μ⟩) ∧ args.map (·.val ⟨frame l, μ⟩) = vals := by
      light_side)
    (hd : d < lim.depth := by omega)
    (hT : (args.map Expr.cost).sum + 2 + T' ≤ T := by light_time) :
    Ends lim P d (.call p args x) ⟨frame l, μ⟩ T Q :=
  Ends.callLast hp (fun r μ' hR => update_frame_setLocal l x r ▸ h r μ' hR) ha hd hT

/-- `x := p(args) ; s`, with the local variables as a list.  The procedure runs at depth d + 1. -/
theorem Ends.callToThen (hp : Meets lim P p (d + 1) vals μ T' R)
    (h : ∀ r μ', R r μ' → Ends lim P d s ⟨frame (setLocal l x r), μ'⟩
      (T - ((args.map Expr.cost).sum + 2 + T')) Q)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, μ⟩) ∧ args.map (·.val ⟨frame l, μ⟩) = vals := by
      light_side)
    (hd : d < lim.depth := by omega)
    (hT : (args.map Expr.cost).sum + 2 + T' ≤ T := by light_time) :
    Ends lim P d (.call p args x ;; s) ⟨frame l, μ⟩ T Q :=
  Ends.next _ (Ends.callTo hp h ha hd le_rfl) hT

end

end Light

end
end

section

/-!
# Tactics for proofs about programs

A proof about a program follows the text of the program from top to bottom.  The goal is always
`Ends lim P d s ⟨frame l, μ⟩ T Q`, and the statement at the head of `s` decides what comes next:

| the head of the program | what to write                  | what it is told                       |
|-------------------------|--------------------------------|---------------------------------------|
| `x := e`                | `light_set z`                  | the value `z` of `e`                  |
| `mem[a] := e`           | `light_store b z`              | the address `b` and the value `z`     |
| `if c then … else …`    | `light_if h₁ h₂ : p`           | what the test says, and two names     |
| `x := p(args)`          | `light_call fact with …`       | what the procedure does (`Meets`)     |
| a piece with a lemma    | `light_piece fact with …`      | what the piece does (`Ends`)          |
| `skip`, nothing else    | `light_skip`                   |                                       |
| a loop, nothing else    | `refine Ends.forFrame …`       | invariant and number of rounds        |
| a loop, then more       | `refine Ends.next _ (…)`       | the loop's rule with `(hT := le_rfl)` |

Each tactic works whether or not more program follows, hands the steps that are left to the rest of
the program, and proves the side conditions (the expressions stay within the limits and have the
values that were given, the time suffices) by `light_side` and `light_time`.  What is left is the
goal about the rest of the program, or `Q` of the last state.  After `light_if` there are two goals,
first the one in which the test holds.  The patterns after `with` take apart, as those of `rintro`
do, what holds after the call or the piece.  Goals for holes `?_` in a `fact` come before the goal
about the rest of the program.

The side conditions are decided by linear arithmetic over the hypotheses in the context.
`light_facts H` puts the fields of a record `H` there.  What a side condition needs beyond that is
named after `using`: the content of a cell that is read, a definition to be unfolded, a running time
to be unfolded: `light_set K[j] using hkey`.

A program that is a definition is replaced by its text when a single statement is treated.  A
definition that stands at the head of a sequence stays closed: it is a piece, for `light_piece`.
-/

@[expose] public section

namespace Light

/-! ## Records -/

/-- `light_facts H₁ H₂ …` adds every field of the records `H₁`, `H₂`, … to the context, as
hypotheses without names.  A record inside a record is named like any other:
`light_facts H H.limits`.  The records themselves stay: what is taken apart is the copy `id H`. -/
macro "light_facts" hs:(ppSpace colGt term:max)+ : tactic =>
  `(tactic| ($[obtain ⟨⟩ := id $hs];*))

/-! ## One statement -/

/-- Brackets to the right, and a `skip` before the rest of the program is dropped.  No definition is
opened. -/
macro "light_assoc" : tactic =>
  `(tactic| repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)

/-- Brings the program into the form "first statement, then the rest": a program that is defined as
a sequence is written out, and a `skip` is put behind a single statement. -/
macro "light_head" : tactic =>
  `(tactic| ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); light_assoc))

/-- `light_skip` treats a program of which only `skip` is left: the goal becomes `Q` of the state.
-/
macro "light_skip" : tactic => `(tactic| with_unfolding_none refine Ends.skip ?_)

/-- `light_set z using h₁, h₂` treats the assignment `x := e` at the head of the program, where `e`
has the value `z`; `h₁`, `h₂` go to `light_side` and `light_time`. -/
macro "light_set " z:term:max " using " hs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic|
    focus
      light_head
      refine Ends.setToThen $z ?_ ?_ ?_
      on_goal -1 => light_time [$hs,*]
      on_goal -1 => light_side [$hs,*]
      try light_skip)

/-- `light_set z` treats the assignment `x := e` at the head of the program, where `e` has the value
`z`. -/
macro "light_set " z:term:max : tactic => `(tactic| light_set $z using)

/-- `light_store b z using h₁, h₂` treats the store `mem[a] := e` at the head of the program, where
`a` has the value `b`, a natural number, and `e` the value `z`; `h₁`, `h₂` go to `light_side` and
`light_time`. -/
macro "light_store " b:term:max ppSpace z:term:max " using "
    hs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic|
    focus
      light_head
      refine Ends.storeToThen $b $z ?_ ?_ ?_
      on_goal -1 => light_time [$hs,*]
      on_goal -1 => light_side [$hs,*]
      try light_skip)

/-- `light_store b z` treats the store `mem[a] := e` at the head of the program, where `a` has the
value `b`, a natural number, and `e` the value `z`. -/
macro "light_store " b:term:max ppSpace z:term:max : tactic => `(tactic| light_store $b $z using)

/-- `light_if h₁ h₂ : p using h₃, h₄` treats the branch at the head of the program, whose test says
`p`.  It leaves two goals: the first side of the branch with `h₁ : p`, and the second side with
`h₂ : ¬ p`.  One of the side conditions is the equivalence of the test and `p`; `h₃`, `h₄` go to
`light_side` and `light_time`. -/
macro "light_if " h₁:ident ppSpace h₂:ident " : " p:term " using "
    hs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic|
    focus
      light_head
      refine Ends.iteIffThen $p (fun $h₁ => ?_) (fun $h₂ => ?_) ?_ ?_
      on_goal -1 => light_time [$hs,*]
      on_goal -1 => light_side [$hs,*]
      all_goals light_assoc)

/-- `light_if h₁ h₂ : p` treats the branch at the head of the program, whose test says `p`.  It
leaves two goals: the first side of the branch with `h₁ : p`, and the second side with `h₂ : ¬ p`.
One of the side conditions is the equivalence of the test and `p`. -/
macro "light_if " h₁:ident ppSpace h₂:ident " : " p:term : tactic =>
  `(tactic| light_if $h₁ $h₂ : $p using)

/-- `light_call fact using h₁, h₂ with r μ' hR` treats the call `x := p(args)` at the head of the
program, where `fact : Meets lim P p (d + 1) vals μ T' R` says what the procedure does.  The
patterns after `with` name the result, the memory after the call, and what `R` says about them;
`h₁`, `h₂` go to `light_side`, which shows that the arguments have the values `vals`, and to
`light_time`.  A `fact` that still asks for a depth `d'` and a bound on it,
`∀ d', d' + k ≤ lim.depth → Meets lim P p d' vals μ T' R`, is accepted as well. -/
macro "light_call " fact:term:max " using " hs:Lean.Parser.Tactic.simpLemma,* " with"
    pats:(ppSpace colGt rintroPat)+ : tactic =>
  `(tactic|
    focus
      light_head
      first
        | refine Ends.callToThen ($fact _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen $fact ?_ ?_ ?_ ?_
      on_goal -1 => light_time [$hs,*]
      on_goal -1 => omega
      on_goal -1 => light_side [$hs,*]
      on_goal -1 => (rintro $pats*; try light_skip))

/-- `light_call fact with r μ' hR` treats the call `x := p(args)` at the head of the program, where
`fact : Meets lim P p (d + 1) vals μ T' R` says what the procedure does.  The patterns after `with`
name the result, the memory after the call, and what `R` says about them.  A `fact` that still asks
for a depth `d'` and a bound on it, `∀ d', d' + k ≤ lim.depth → Meets lim P p d' vals μ T' R`, is
accepted as well. -/
macro "light_call " fact:term:max " with" pats:(ppSpace colGt rintroPat)+ : tactic =>
  `(tactic| light_call $fact using with $pats*)

/-- `light_piece fact using t₁, t₂ with σ' hR` treats a piece `s₁` at the head of the program, where
`fact : Ends lim P d s₁ σ T₁ R` says what the piece does.  The patterns after `with` name the state
after the piece and what `R` says about it; `t₁`, `t₂` go to `light_time`. -/
macro "light_piece " fact:term:max " using " hs:Lean.Parser.Tactic.simpLemma,* " with"
    pats:(ppSpace colGt rintroPat)+ : tactic =>
  `(tactic|
    focus
      light_assoc
      first | refine Ends.pieceThen $fact ?_ ?_ | refine Ends.pieceLast $fact ?_ ?_
      on_goal -1 => light_time [$hs,*]
      on_goal -1 => rintro $pats*)

/-- `light_piece fact with σ' hR` treats a piece `s₁` at the head of the program, where
`fact : Ends lim P d s₁ σ T₁ R` says what the piece does.  The patterns after `with` name the state
after the piece and what `R` says about it. -/
macro "light_piece " fact:term:max " with" pats:(ppSpace colGt rintroPat)+ : tactic =>
  `(tactic| light_piece $fact using with $pats*)

/-- `light_piece fact` treats a piece at the end of the program, where
`fact : Ends lim P d s σ T₁ Q` says that the piece does what is to be shown. -/
macro "light_piece " fact:term:max : tactic =>
  `(tactic| focus (refine Ends.pieceLast $fact (fun _ h => h) ?_; on_goal -1 => light_time))

end Light

end
end

section

/-!
# Arrays in the memory

A routine assumes the same facts about each of its arrays: which list it holds, how long the list
is, and that it lies below some address `top`, from which on the routine writes: the free pointer,
the place of the result, the scratch space.  `ListAt μ a l N top` is the record of these three
facts, and `ArrayAt μ a l N U top` adds a bound `U` on the entries.  `IndexAt μ a l N p top` is the
record for a list of natural numbers below `p`.  What a routine assumes is then a record with one
field for each array.

* `ListAt.keep`, `ArrayAt.keep`: an array stays in place when its cells do not change.
* `ListAt.mono`, `ArrayAt.mono`: `top` and `U` may grow.
* `ListAt.read`, `ArrayAt.read`, `ArrayAt.abs_read_le`: what a cell holds, and how large it is.
* `ListAt.drop_take`, `ArrayAt.drop_take`: a piece of an array is an array.
* `IndexAt.keep`, `IndexAt.read`, `IndexAt.getD_lt`: the same for natural numbers.
-/

@[expose] public section

namespace Light

open ThreeSumApsp

variable {μ μ' : ℕ → ℤ} {a N top top' i k n : ℕ} {l : List ℤ} {U U' : ℤ}

/-- The list `l` stands at address `a`: it has `N` entries, and its cells lie below `top`. -/
structure ListAt (μ : ℕ → ℤ) (a : ℕ) (l : List ℤ) (N top : ℕ) : Prop where
  len : l.length = N
  seg : Seg μ a l
  below : a + N ≤ top := by light_arith

/-- The list `l` stands at address `a`: it has `N` entries, each of absolute value at most `U`, and
its cells lie below `top`. -/
structure ArrayAt (μ : ℕ → ℤ) (a : ℕ) (l : List ℤ) (N : ℕ) (U : ℤ) (top : ℕ) : Prop where
  len : l.length = N
  seg : Seg μ a l
  bound : AbsLe l U
  below : a + N ≤ top := by light_arith

namespace ListAt

/-- A list stays in place when its cells do not change.  That they lie below `top` is said again in
the description of the cells: so the promise `Kept μ μ' top` of a callee is enough as it stands. -/
theorem keep (h : ListAt μ a l N top)
    (hs : SameOn (fun b => Inside a N b ∧ b < top) μ μ' := by light_keep) : ListAt μ' a l N top :=
  { h with seg := h.seg.congr fun i hi => hs _ (by have := h.len; have := h.below; omega) }

/-- The address `top` may grow. -/
theorem mono (h : ListAt μ a l N top) (ht : top ≤ top' := by light_arith) : ListAt μ a l N top' :=
  { h with below := h.below.trans ht }

/-- Reading a cell. -/
theorem read (h : ListAt μ a l N top) (hi : i < N) : μ (a + i) = l.getD i 0 :=
  h.seg.getD (h.len ▸ hi) 0

/-- The `n` entries from place `k` on. -/
theorem drop_take (h : ListAt μ a l N top) (hk : k + n ≤ N) :
    ListAt μ (a + k) ((l.drop k).take n) n top where
  len := by rw [List.length_take, List.length_drop, h.len]; omega
  seg := (h.seg.drop k).take n
  below := by have := h.below; omega

end ListAt

namespace ArrayAt

/-- An array without the bound on its entries. -/
theorem listAt (h : ArrayAt μ a l N U top) : ListAt μ a l N top := { h with }

/-- An array stays in place when its cells do not change. -/
theorem keep (h : ArrayAt μ a l N U top)
    (hs : SameOn (fun b => Inside a N b ∧ b < top) μ μ' := by light_keep) :
    ArrayAt μ' a l N U top :=
  { h with seg := (h.listAt.keep hs).seg }

/-- The bound `U` on the entries and the address `top` may grow. -/
theorem mono (h : ArrayAt μ a l N U top) (hU : U ≤ U' := by light_arith)
    (ht : top ≤ top' := by light_arith) : ArrayAt μ a l N U' top' :=
  { h with bound := fun x hx => (h.bound x hx).trans hU, below := h.below.trans ht }

/-- Reading a cell. -/
theorem read (h : ArrayAt μ a l N U top) (hi : i < N) : μ (a + i) = l.getD i 0 := h.listAt.read hi

/-- A cell of an array holds a number of absolute value at most `U`. -/
theorem abs_read_le (h : ArrayAt μ a l N U top) (hi : i < N) : |μ (a + i)| ≤ U := by
  rw [h.seg i (h.len ▸ hi)]
  exact h.bound.getElem _

/-- The `n` entries from place `k` on. -/
theorem drop_take (h : ArrayAt μ a l N U top) (hk : k + n ≤ N) :
    ArrayAt μ (a + k) ((l.drop k).take n) n U top :=
  { h.listAt.drop_take hk with
    bound := fun x hx => h.bound x (List.mem_of_mem_drop (List.mem_of_mem_take hx)) }

end ArrayAt

/-- The list `l` of natural numbers stands at address `a`: it has `N` entries, each below `p`, and
its cells lie below `top`. -/
structure IndexAt (μ : ℕ → ℤ) (a : ℕ) (l : List ℕ) (N p top : ℕ) : Prop where
  len : l.length = N
  seg : SegN μ a l
  lt : ∀ x ∈ l, x < p
  below : a + N ≤ top := by light_arith

namespace IndexAt

variable {l : List ℕ} {p : ℕ}

/-- A list of natural numbers stays in place when its cells do not change. -/
theorem keep (h : IndexAt μ a l N p top)
    (hs : SameOn (fun b => Inside a N b ∧ b < top) μ μ' := by light_keep) :
    IndexAt μ' a l N p top :=
  { h with
    seg := Seg.congr h.seg fun i hi => hs _ (by
      have := h.len
      have := h.below
      rw [List.length_map] at hi
      omega) }

/-- Reading a cell. -/
theorem read (h : IndexAt μ a l N p top) (hi : i < N) : μ (a + i) = (l.getD i 0 : ℕ) :=
  h.seg.read (h.len ▸ hi)

/-- An entry is below `p`. -/
theorem getD_lt (h : IndexAt μ a l N p top) (hi : i < N) : l.getD i 0 < p := by
  have hl : i < l.length := h.len ▸ hi
  rw [List.getD_eq_getElem _ 0 hl]
  exact h.lt _ (List.getElem_mem hl)

end IndexAt

end Light

end
end

section

/-!
# From a pair to the next pair

A loop that runs through the pairs (a, b) with a, b < n in the order of their numbers t = a n + b
keeps a = t / n and b = t % n in two local variables, so that no division is needed.
`nextPair A B N` is the step from one pair to the next, and `Ends.nextPair` is its rule.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- b := b + 1; if b = n then b := 0; a := a + 1.  The locals A, B and N hold a, b and n. -/
def nextPair (A B N : ℕ) : Stmt :=
  .set B (v B +' k 1) ;; .ite (v B =' v N) (.set B (k 0) ;; .set A (v A +' k 1)) .skip

/-- **From the pair number t to the pair number t + 1.** -/
theorem Ends.nextPair {A B N n t T : ℕ} {l : List ℤ} {μ : ℕ → ℤ} {Q : State → Prop}
    (h : Q ⟨frame (setLocal (setLocal l B ((t + 1) % n : ℕ)) A ((t + 1) / n : ℕ)), μ⟩)
    (hn : 0 < n) (ht : ((t + 1 : ℕ) : ℤ) ≤ lim.word) (hnw : (n : ℤ) ≤ lim.word)
    (hA : frame l A = (t / n : ℕ)) (hB : frame l B = (t % n : ℕ)) (hN : frame l N = n)
    (hAB : A ≠ B := by decide) (hBN : N ≠ B := by decide) (hT : 14 ≤ T := by light_time) :
    Ends lim P d (nextPair A B N) ⟨frame l, μ⟩ T Q := by
  have hmod := Nat.mod_lt t hn
  have hdiv := Nat.div_le_self t n
  have hlast := Nat.succ_div_mod_of_eq (n := n) (i := t)
  have hinner := Nat.succ_div_mod_of_ne (i := t) hn
  generalize t / n = a at *
  generalize t % n = b at *
  -- b := b + 1
  refine Ends.setToThen (b + 1 : ℕ) ?_ (by light_norm [Expr.Gives, hB, abs_le]; omega)
    (by simp; omega)
  -- if b = n then b := 0; a := a + 1
  refine Ends.iteLast (fun he => ?_) (fun he => ?_) ⟨trivial, trivial⟩ (by simp; omega)
  · have he : b + 1 = n := by
      have : ((b + 1 : ℕ) : ℤ) = n := by
        simpa only [Cond.Holds, Expr.val, frame_setLocal, if_pos, if_neg hBN, hN] using he
      exact_mod_cast this
    rw [(hlast he).1, (hlast he).2] at h
    refine Ends.setToThen (0 : ℕ) (Ends.setTo (a + 1 : ℕ) ?_
      (by light_norm [Expr.Gives, frame_setLocal, if_neg hAB, hA, abs_le]; omega)
      (by simp; omega)) (by light_norm [Expr.Gives]; omega) (by simp; omega)
    convert h using 2
    funext y
    simp only [frame_setLocal]
    split_ifs <;> rfl
  · have he : b + 1 ≠ n := fun e => he (by
      simp only [Cond.Holds, Expr.val, frame_setLocal, if_pos, if_neg hBN, hN]
      exact_mod_cast e)
    rw [(hinner he).1, (hinner he).2] at h
    refine Ends.skip ?_
    convert h using 2
    funext y
    simp only [frame_setLocal]
    split_ifs with h1 h2 h2
    · exact absurd (h2.symm.trans h1) hAB
    · rfl
    · rw [h2, hA]
    · rfl

end Light

end
end

section

/-!
# The table of `spread`: small facts

`spread i` is the number whose digits in base 4 are the binary digits of i; the place of the entry
(a, c) of a matrix in Z-order is 2 spread a + spread c.  The routines that write matrices in Z-order
and the routine that reads the count off their product look `spread` up in a table,
`spreadList n`, the list of spread 0, …, spread (n - 1).  Here are the facts on the table that both
use: a bound on its entries, how it grows, and what a cell of it holds.
-/

public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-- The number whose digits in base 4 are the binary digits of i is at most i². -/
theorem spread_le_sq (i : ℕ) : spread i ≤ i * i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [spread_zero]
    · have h := ih (i / 2) (by omega)
      rw [spread_eq]
      obtain ⟨q, b, hb, rfl⟩ : ∃ q b, b < 2 ∧ i = 2 * q + b :=
        ⟨i / 2, i % 2, Nat.mod_lt _ (by norm_num), by omega⟩
      rw [show (2 * q + b) / 2 = q by omega] at h ⊢
      rw [show (2 * q + b) % 2 = b by omega]
      nlinarith

theorem spreadList_succ (i : ℕ) : spreadList (i + 1) = spreadList i ++ [((spread i : ℕ) : ℤ)] := by
  simp [spreadList, List.range_succ]

theorem length_spreadList (i : ℕ) : (spreadList i).length = i := by simp [spreadList]

/-- A cell of the table. -/
theorem seg_spreadList_get {μ : ℕ → ℤ} {a n i : ℕ} (h : Seg μ a (spreadList n)) (hi : i < n) :
    μ (a + i) = (spread i : ℕ) := by
  have := h i (by rw [length_spreadList]; exact hi)
  simpa [spreadList] using this

end Light.Sec3

end
end

section

/-!
# The table of the sizes of Strassen's recursion

szTable(dst, p, J) writes the sizes p, 4p, …, 4^J p of the matrices of Strassen's recursion, the
list `szList p J`, and changes nothing else (`szTable_spec`, `szTable_meets`).
-/

@[expose] public section

namespace Light.Sec3

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The table of the sizes: 4^i p for i ≤ J. -/
def szList (p J : ℕ) : List ℤ := (List.range (J + 1)).map fun i : ℕ => ((4 ^ i * p : ℕ) : ℤ)

/-- The table of the sizes has J + 1 entries. -/
@[simp] theorem length_szList (p J : ℕ) : (szList p J).length = J + 1 := by simp [szList]

namespace SzTable

/-- The local variables of szTable: the arguments dst, p, J; the exponent; the entry. -/
abbrev Dst : ℕ := 0
@[inherit_doc Dst] abbrev Prime : ℕ := 1
@[inherit_doc Dst] abbrev Top : ℕ := 2
@[inherit_doc Dst] abbrev Exp : ℕ := 3
@[inherit_doc Dst] abbrev Entry : ℕ := 4

end SzTable

open SzTable in
/-- szTable(dst, p, J). -/
def szTableBody : Stmt :=
  .set Exp (k 0) ;;
  .set Entry (v Prime) ;;
  .store (v Dst) (v Entry) ;;
  .while (v Exp <' v Top) (
    .set Entry (k 4 *' v Entry) ;;
    .set Exp (v Exp +' k 1) ;;
    .store (v Dst +' v Exp) (v Entry))

/-- An upper bound on the number of steps of szTable. -/
def tSzTable (J : ℕ) : ℕ := 17 * J + 11

/-- One more entry of the table. -/
theorem szList_succ (p J : ℕ) :
    szList p (J + 1) = szList p J ++ [((4 ^ (J + 1) * p : ℕ) : ℤ)] := by
  simp [szList, List.range_succ]

/-- The state of szTable before round j: the entries p, …, 4^j p are written, the last of them is in
a local, and no cell outside the table has changed. -/
def SzInv (μ : ℕ → ℤ) (dst p J j : ℕ) (σ : State) : Prop :=
  ∃ μ', σ = ⟨frame [dst, p, J, j, (4 ^ j * p : ℕ)], μ'⟩ ∧ Seg μ' dst (szList p j) ∧
    SameOutside μ μ' dst (J + 1)

/-- **szTable** writes p, 4p, …, 4^J p and changes nothing else. -/
theorem szTable_spec {μ : ℕ → ℤ} {dst p J : ℕ} (hw : (lim.space : ℤ) ≤ lim.word)
    (h4 : (4 : ℤ) ≤ lim.word) (hdst : dst + (J + 1) ≤ lim.space)
    (hp : ((4 ^ J * p : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d szTableBody ⟨frame [dst, p, J], μ⟩ (tSzTable J) fun σ' =>
      Seg σ'.mem dst (szList p J) ∧ SameOutside μ σ'.mem dst (J + 1) := by
  have hfits : ∀ j ≤ J, ((4 ^ j * p : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    le_trans (by exact_mod_cast Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by norm_num) hj)) hp
  unfold tSzTable
  -- exp := 0; entry := p; dst[0] := entry
  light_set (0 : ℕ)
  light_set p
  light_store dst p
  -- while exp < J
  refine Ends.whileBlock (SzInv μ dst p J) J ?start ?round ?done
  case start =>
    refine ⟨Function.update μ dst p, by simp, ?_, SameOutside.refl.update ⟨by omega, by omega⟩ _⟩
    simpa [szList] using (Seg.nil (μ := μ) (a := dst)).snoc p
  case round =>
    rintro j _ hj ⟨μ', rfl, seg, rest⟩
    have hnext := hfits (j + 1) hj
    have hfour : 4 ^ (j + 1) * p = 4 * (4 ^ j * p) := by ring
    have haddr : ((dst : ℤ) + ((j : ℤ) + 1)).toNat = dst + (szList p j).length := by
      rw [length_szList]
      omega
    -- entry := 4 entry; exp := exp + 1; dst[exp] := entry
    refine ⟨by light_side, by light_side, ?_, Function.update μ' (dst + (szList p j).length)
      ((4 ^ (j + 1) * p : ℕ) : ℤ), ?_, szList_succ p j ▸ seg.snoc _,
      rest.update ⟨by omega, by rw [length_szList]; omega⟩ _⟩
    · rw [hfour] at hnext
      generalize 4 ^ j * p = q at hnext
      light_side
    · rw [hfour]
      simp [update_frame_setLocal, haddr]
  case done =>
    rintro _ ⟨μ', rfl, seg, rest⟩
    exact ⟨by light_side, by light_side, seg, rest⟩

/-- **szTable** as a procedure. -/
theorem szTable_meets {μ : ℕ → ℤ} {q dst p J : ℕ} (hP : P[q]? = some szTableBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word) (hdst : dst + (J + 1) ≤ lim.space)
    (hp : ((4 ^ J * p : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P q d [dst, p, J] μ (tSzTable J) fun _ μ' =>
      Seg μ' dst (szList p J) ∧ SameOutside μ μ' dst (J + 1) :=
  Meets.of_body hP (szTable_spec hw h4 hdst hp)

end Light.Sec3

end
end

section

/-!
# The sieve of Eratosthenes

sieve(m, out, fr) writes the primes up to m in ascending order to the cells from out and returns
their number (`sieve_meets`).  It uses a table of m + 1 cells at the free pointer fr, about which
nothing is assumed.

* The table is cleared (`clear_ends`).
* The candidates i = 2, …, m are tried in turn (`round_ends`).  Before the round for i, cell fr + j
  holds 0 unless j is a proper multiple of a prime below i (`Sieved`, `Marked`); so i is a prime if
  and only if cell fr + i holds 0 (`prime_iff_not_marked`).
* A prime is appended to the list, and its proper multiples are marked (`take_ends`, `mark_ends`).

The number of steps, `sieveTime m`, is of the order m log m: a prime i costs m / i rounds of
marking, and the sum of m / i over all i ≤ m is at most m (⌊log₂ m⌋ + 1) (`sum_div_le`, `time_le`).

Everything but `sieveBody`, `sieveTime` and `sieve_meets` is in the namespace `Sieve`.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Sieve

/-! ## The pure side -/

/-- The primes below c in ascending order. -/
def primesBelow (c : ℕ) : List ℕ := (List.range c).filter fun q => q.Prime

theorem primesBelow_two : primesBelow 2 = [] := by decide

theorem primesBelow_one : primesBelow 1 = [] := by decide

theorem primesBelow_succ_of_prime {c : ℕ} (h : c.Prime) :
    primesBelow (c + 1) = primesBelow c ++ [c] := by
  simp [primesBelow, List.range_succ, List.filter_append, h]

theorem primesBelow_succ_of_not_prime {c : ℕ} (h : ¬ c.Prime) :
    primesBelow (c + 1) = primesBelow c := by
  simp [primesBelow, List.range_succ, List.filter_append, h]

/-- There are at most i - 2 primes below i. -/
theorem length_primesBelow_add_two_le {i : ℕ} (hi : 2 ≤ i) : (primesBelow i).length + 2 ≤ i := by
  induction i, hi using Nat.le_induction with
  | base => simp [primesBelow_two]
  | succ i _ ih =>
    by_cases h : i.Prime
    · rw [primesBelow_succ_of_prime h]
      simpa using ih
    · rw [primesBelow_succ_of_not_prime h]
      omega

/-- The list is the sorted list of the set of primes up to m. -/
theorem sort_primesLE (m : ℕ) : (Nat.primesLE m).sort (· ≤ ·) = primesBelow (m + 1) := by
  refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) ?_ ?_
  · exact (List.pairwise_le_range).filter _
  · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_range.filter _)).2
      fun q => ?_
    simp [Nat.mem_primesLE]

theorem length_primesBelow (m : ℕ) : (primesBelow (m + 1)).length = (Nat.primesLE m).card := by
  rw [← sort_primesLE, Finset.length_sort]

/-- The number j is a proper multiple of a prime below c. -/
def Marked (c j : ℕ) : Prop := ∃ p, p.Prime ∧ p < c ∧ p ∣ j ∧ p < j

theorem not_marked_two (j : ℕ) : ¬ Marked 2 j := by
  rintro ⟨p, hp, h2, -, -⟩
  exact absurd hp.two_le (by omega)

/-- A number from 2 on is prime if and only if it is not a proper multiple of a smaller prime. -/
theorem prime_iff_not_marked {i : ℕ} (hi : 2 ≤ i) : i.Prime ↔ ¬ Marked i i := by
  constructor
  · rintro h ⟨p, hp, hlt, hdvd, -⟩
    exact absurd ((Nat.prime_dvd_prime_iff_eq hp h).1 hdvd) (by omega)
  · intro h
    by_contra hn
    have hlt := (Nat.not_prime_iff_minFac_lt hi).1 hn
    exact h ⟨i.minFac, Nat.minFac_prime (by omega), hlt, Nat.minFac_dvd i, hlt⟩

theorem marked_succ_of_not_prime {i : ℕ} (h : ¬ i.Prime) (j : ℕ) :
    Marked (i + 1) j ↔ Marked i j := by
  constructor
  · rintro ⟨p, hp, hlt, h1, h2⟩
    have : p ≠ i := by
      rintro rfl
      exact h hp
    exact ⟨p, hp, by omega, h1, h2⟩
  · rintro ⟨p, hp, hlt, h1, h2⟩
    exact ⟨p, hp, by omega, h1, h2⟩

theorem marked_succ_of_prime {i : ℕ} (h : i.Prime) (j : ℕ) :
    Marked (i + 1) j ↔ Marked i j ∨ (i ∣ j ∧ i < j) := by
  constructor
  · rintro ⟨p, hp, hlt, h1, h2⟩
    by_cases hpi : p = i
    · subst hpi
      exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨p, hp, by omega, h1, h2⟩
  · rintro (⟨p, hp, hlt, h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨p, hp, by omega, h1, h2⟩
    · exact ⟨i, h, by omega, h1, h2⟩

/-- The sum of m / i over 1 ≤ i < 2^k is at most k m. -/
theorem sum_div_pow_le (m k : ℕ) : ∑ r ∈ Finset.range (2 ^ k - 1), m / (r + 1) ≤ k * m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
      have := Nat.one_le_two_pow (n := k)
      rw [pow_succ]
      omega
    rw [h2, Finset.sum_range_add]
    have hblock : ∑ x ∈ Finset.range (2 ^ k), m / (2 ^ k - 1 + x + 1) ≤ m := by
      calc ∑ x ∈ Finset.range (2 ^ k), m / (2 ^ k - 1 + x + 1)
          ≤ ∑ _x ∈ Finset.range (2 ^ k), m / 2 ^ k := by
            refine Finset.sum_le_sum fun x _ => Nat.div_le_div_left ?_ (by positivity)
            have := Nat.one_le_two_pow (n := k)
            omega
        _ = 2 ^ k * (m / 2 ^ k) := by simp
        _ ≤ m := Nat.mul_div_le m _
    have : (k + 1) * m = k * m + m := by ring
    omega

/-- The sum of m / i over 2 ≤ i ≤ m is at most m (⌊log₂ m⌋ + 1). -/
theorem sum_div_le (m : ℕ) : ∑ r ∈ Finset.range (m - 1), m / (r + 2) ≤ (Nat.log 2 m + 1) * m := by
  have h1 : ∑ r ∈ Finset.range (m - 1), m / (r + 2)
      ≤ ∑ r ∈ Finset.range (m - 1 + 1), m / (r + 1) := by
    rw [Finset.sum_range_succ']
    exact Nat.le_add_right _ _
  have h2 : ∑ r ∈ Finset.range (m - 1 + 1), m / (r + 1)
      ≤ ∑ r ∈ Finset.range (2 ^ (Nat.log 2 m + 1) - 1), m / (r + 1) := by
    refine Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 ?_)
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) m
    have h3 : 2 ≤ 2 ^ (Nat.log 2 m + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (Nat.log 2 m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [Nat.succ_eq_add_one] at this
    omega
  exact h1.trans (h2.trans (sum_div_pow_le m _))

/-! ## The program -/

/-- The local variables of sieve: the arguments m, out and fr, the candidate i, a multiple J of i,
and the number cnt of primes found. -/
abbrev Bound : ℕ := 0
@[inherit_doc Bound] abbrev Dest : ℕ := 1
@[inherit_doc Bound] abbrev Table : ℕ := 2
@[inherit_doc Bound] abbrev Cand : ℕ := 3
@[inherit_doc Bound] abbrev Mult : ℕ := 4
@[inherit_doc Bound] abbrev Count : ℕ := 5

/-- Clearing the table: the cells fr, …, fr + m become 0. -/
def clear : Stmt :=
  .set Cand (k 0) ;;
  .while (v Cand ≤' v Bound) (
    .store (v Table +' v Cand) (k 0) ;;
    .set Cand (v Cand +' k 1))

/-- Marking the proper multiples 2 i, 3 i, … of i. -/
def mark : Stmt :=
  .while (v Mult ≤' v Bound) (
    .store (v Table +' v Mult) (k 1) ;;
    .set Mult (v Mult +' v Cand))

/-- The candidate i is a prime: it is appended to the list, and its proper multiples are marked. -/
def take : Stmt :=
  .store (v Dest +' v Count) (v Cand) ;;
  .set Count (v Count +' k 1) ;;
  .set Mult (v Cand +' v Cand) ;;
  mark

/-- The round for the candidate i, which is a prime if its cell of the table holds 0. -/
def round : Stmt :=
  .ite (M (v Table +' v Cand) =' k 0) take .skip ;;
  .set Cand (v Cand +' k 1)

/-- sieve(m, out, fr). -/
def _root_.Light.sieveBody : Stmt :=
  clear ;;
  .set Cand (k 2) ;;
  .set Count (k 0) ;;
  .while (v Cand ≤' v Bound) round ;;
  .set Bound (v Count)

/-- The time of sieve. -/
def _root_.Light.sieveTime (m : ℕ) : ℕ := 15 * m * (Nat.log 2 m + 5) + 35

variable {μ : ℕ → ℤ} {m out fr : ℕ}

/-- What sieve asks of the limits and of its arguments: an address fits in a word, and so does
2 m + 2; the m cells from out lie before the table; the table lies within the memory. -/
structure Pre (lim : Limits) (m out fr : ℕ) : Prop where
  space : (lim.space : ℤ) ≤ lim.word
  word : ((2 * m + 2 : ℕ) : ℤ) ≤ lim.word
  out : out + m ≤ fr
  free : fr + (m + 1) ≤ lim.space

/-- The number of steps of the main loop: 6 for each test, 15 (m / i) + 30 for the candidate i. -/
def loopTime (m : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (m - 1), (5 + 1 + (15 * (m / (r + 2)) + 30)) + (5 + 1)

/-- Clearing the table, two assignments, the main loop and the last assignment. -/
theorem time_le (m : ℕ) : 15 * m + 23 + 4 + loopTime m + 2 ≤ sieveTime m := by
  have hsum := sum_div_le m
  have hmul : 15 * m * (Nat.log 2 m + 5) = 15 * ((Nat.log 2 m + 1) * m) + 60 * m := by ring
  simp only [loopTime, sieveTime, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, ← Finset.mul_sum]
  omega

/-- The first j cells of the table have been cleared, and no cell outside the table has changed. -/
def Cleared (μ : ℕ → ℤ) (m out fr j : ℕ) (σ : State) : Prop :=
  ∃ μ' : ℕ → ℤ, σ = ⟨frame [m, out, fr, j], μ'⟩ ∧ (∀ i < j, μ' (fr + i) = 0) ∧
    SameOutside μ μ' fr (m + 1)

/-- The table is cleared. -/
theorem clear_ends (pre : Pre lim m out fr) :
    Ends lim P d clear ⟨frame [m, out, fr], μ⟩ (15 * m + 23) (Cleared μ m out fr (m + 1)) := by
  light_facts pre
  -- i := 0
  light_set (0 : ℕ)
  -- while i ≤ m
  refine Ends.whileBlock (Cleared μ m out fr) (m + 1) ?start ?round ?done
  case start => exact ⟨μ, rfl, fun i hi => absurd hi (by omega), .refl⟩
  case done =>
    rintro _ ⟨μ', rfl, hzero, same⟩
    exact ⟨by light_side, by light_side, μ', rfl, hzero, same⟩
  case round =>
    rintro j _ hj ⟨μ', rfl, hzero, same⟩
    -- table[i] := 0; i := i + 1
    refine ⟨by light_side, by light_side, by light_side, Function.update μ' (fr + j) 0, ?_, ?_,
      same.update ⟨by omega, by omega⟩ _⟩
    · simp [update_frame_setLocal]
    · intro i hi
      by_cases h : i = j
      · simp [h]
      · rw [Function.update_of_ne (by omega)]
        exact hzero i (by omega)

/-- Among the multiples of i, those below J + i are those below J, and J itself. -/
theorem lt_add_iff_of_dvd {i j J : ℕ} (hJ : i ∣ J) (hj : i ∣ j) (hne : j ≠ J) : j < J + i ↔ j < J :=
  ⟨fun h => lt_of_le_of_ne (Nat.le_of_lt_add_of_dvd h hj hJ) hne, fun h => by omega⟩

/-- The proper multiples of i below J have been marked, J is the next one, and no other cell has
changed. -/
def Marking (μ : ℕ → ℤ) (m out fr i cnt J : ℕ) (σ : State) : Prop :=
  ∃ μ' : ℕ → ℤ, σ = ⟨frame [m, out, fr, i, J, cnt], μ'⟩ ∧
    (∀ j ≤ m, μ' (fr + j) = if i ∣ j ∧ i < j ∧ j < J then 1 else μ (fr + j)) ∧
    SameOutside μ μ' fr (m + 1)

/-- table[J] := 1; J := J + i. -/
theorem mark_round {i cnt J : ℕ} {σ : State} (pre : Pre lim m out fr) (hi : 1 ≤ i) (hJ : i ∣ J)
    (hiJ : i < J) (hJm : J ≤ m) (h : Marking μ m out fr i cnt J σ) :
    (Stmt.store (v Table +' v Mult) (k 1) ;; .set Mult (v Mult +' v Cand)).Runs lim σ
      (Marking μ m out fr i cnt (J + i)) := by
  light_facts pre
  obtain ⟨μ', rfl, htab, same⟩ := h
  refine ⟨by light_side, Function.update μ' (fr + J) 1, by simp [update_frame_setLocal], ?_,
    same.update ⟨by omega, by omega⟩ _⟩
  intro j hj
  by_cases hjJ : j = J
  · subst hjJ
    rw [Function.update_self, if_pos ⟨hJ, hiJ, by omega⟩]
  · rw [Function.update_of_ne (by omega), htab j hj]
    by_cases hdvd : i ∣ j
    · simp only [hdvd, true_and, lt_add_iff_of_dvd hJ hdvd hjJ]
    · simp only [hdvd, false_and]

/-- The proper multiples of i are marked, in m / i - 1 rounds. -/
theorem mark_ends {i cnt : ℕ} (pre : Pre lim m out fr) (hi : 1 ≤ i) (him : i ≤ m) :
    Ends lim P d mark ⟨frame [m, out, fr, i, (2 * i : ℕ), cnt], μ⟩ (15 * (m / i) + 6) fun σ' =>
      ∃ J, m < J ∧ Marking μ m out fr i cnt J σ' := by
  light_facts pre
  have hq : 1 ≤ m / i := (Nat.le_div_iff_mul_le hi).2 (by omega)
  -- while J ≤ m
  refine Ends.whileBlock (fun t => Marking μ m out fr i cnt ((t + 2) * i)) (m / i - 1) ?start ?round
    ?done (by light_time)
  case start =>
    refine ⟨μ, by simp, fun j _ => (if_neg ?_).symm, .refl⟩
    rintro ⟨hdvd, hlt, hlt2⟩
    exact absurd (Nat.le_of_lt_add_of_dvd (by omega : j < i + i) hdvd dvd_rfl) (by omega)
  case done =>
    rintro _ h
    have hgt : m < (m / i - 1 + 2) * i := by
      rw [show m / i - 1 + 2 = m / i + 1 by omega]
      exact (Nat.div_lt_iff_lt_mul hi).1 (Nat.lt_succ_self _)
    generalize (m / i - 1 + 2) * i = J at h hgt
    obtain ⟨μ', rfl, -⟩ := id h
    exact ⟨by light_side, by light_side, J, hgt, h⟩
  case round =>
    rintro t σ ht h
    have hle : (t + 2) * i ≤ m := (Nat.le_div_iff_mul_le hi).1 (by omega)
    have hlt : i < (t + 2) * i :=
      lt_of_lt_of_le (by omega : i < 2 * i) (Nat.mul_le_mul_right i (by omega))
    have hrun := mark_round pre hi (Dvd.intro_left _ rfl) hlt hle h
    rw [show (t + 2) * i + i = (t + 1 + 2) * i by ring] at hrun
    generalize (t + 2) * i = J at h hle
    obtain ⟨μ', rfl, -⟩ := h
    exact ⟨by light_side, by light_side, hrun⟩

/-- The candidate is i, and the numbers below c have been dealt with: the primes below c stand at
out, and their number is in the local Count; a cell of the table holds 0 unless its index is a
proper multiple of a prime below c; no cell outside the m cells from out and the table has
changed. -/
def Sieved (μ : ℕ → ℤ) (m out fr i c : ℕ) (σ : State) : Prop :=
  ∃ (μ' : ℕ → ℤ) (J : ℕ), σ = ⟨frame [m, out, fr, i, J, (primesBelow c).length], μ'⟩ ∧
    SegN μ' out (primesBelow c) ∧ (∀ j ≤ m, μ' (fr + j) = 0 ↔ ¬ Marked c j) ∧
    SameOutside2 μ μ' out m fr (m + 1)

/-- A prime candidate is written to the list, and its proper multiples are marked. -/
theorem take_ends {i : ℕ} {σ : State} (pre : Pre lim m out fr) (him : i ≤ m) (hprime : i.Prime)
    (h : Sieved μ m out fr i i σ) :
    Ends lim P d take σ (15 * (m / i) + 19) (Sieved μ m out fr i (i + 1)) := by
  light_facts pre
  obtain ⟨μ', J, rfl, seg, htab, kept⟩ := h
  have hcnt := length_primesBelow_add_two_le hprime.two_le
  -- out[cnt] := i
  light_store (out + (primesBelow i).length) i
  -- cnt := cnt + 1
  light_set ((primesBelow i).length + 1 : ℕ)
  -- J := i + i
  light_set (2 * i : ℕ)
  -- the proper multiples of i
  light_piece (mark_ends pre hprime.one_le him) with _ ⟨J', hJ', μ'', rfl, htab', same⟩
  rw [Sieved, primesBelow_succ_of_prime hprime]
  refine ⟨μ'', J', by simp,
    (seg.snoc i).keep (SameOn.mono same fun b hb => Or.inl (by simp at hb; omega)), fun j hj => ?_,
    (kept.write (by omega) _).then same fun b hb => ⟨hb, hb.2⟩⟩
  rw [htab' j hj, Function.update_of_ne (by omega), marked_succ_of_prime hprime]
  by_cases hmul : i ∣ j ∧ i < j
  · simp [hmul, show j < J' by omega]
  · have : ¬ (i ∣ j ∧ i < j ∧ j < J') := fun hc => hmul ⟨hc.1, hc.2.1⟩
    rw [if_neg this, htab j hj]
    tauto

/-- i := i + 1. -/
theorem next_ends {i T : ℕ} {σ : State} (pre : Pre lim m out fr) (him : i ≤ m)
    (h : Sieved μ m out fr i (i + 1) σ) (hT : 4 ≤ T) :
    Ends lim P d (.set Cand (v Cand +' k 1)) σ T (Sieved μ m out fr (i + 1) (i + 1)) := by
  light_facts pre
  obtain ⟨μ', J, rfl, hrest⟩ := h
  exact Ends.setTo (i + 1 : ℕ) ⟨μ', J, rfl, hrest⟩

/-- One round of the main loop: the candidate i is dealt with, and the next candidate is i + 1. -/
theorem round_ends {i : ℕ} {σ : State} (pre : Pre lim m out fr) (hi : 2 ≤ i) (him : i ≤ m)
    (h : Sieved μ m out fr i i σ) :
    Ends lim P d round σ (15 * (m / i) + 30) (Sieved μ m out fr (i + 1) (i + 1)) := by
  light_facts pre
  have htake := fun hprime => take_ends (P := P) (d := d) pre him hprime h
  obtain ⟨μ', J, rfl, seg, htab, kept⟩ := h
  -- if table[i] = 0
  refine Ends.iteThen (fun hc => ?_) fun hc => ?_
  · have hzero : μ' (fr + i) = 0 := by simpa using hc
    have hprime : i.Prime := (prime_iff_not_marked hi).2 ((htab i him).1 hzero)
    exact Ends.next _
      ((htake hprime).mono le_rfl fun _ h' => next_ends pre him h' (by light_time))
  · have hzero : μ' (fr + i) ≠ 0 := by simpa using hc
    have hprime : ¬ i.Prime := fun hp => hzero ((htab i him).2 ((prime_iff_not_marked hi).1 hp))
    refine Ends.next 0 (Ends.skip (next_ends pre him ?_ (by light_time)))
    rw [Sieved, primesBelow_succ_of_not_prime hprime]
    exact ⟨μ', J, rfl, seg,
      fun j hj => (htab j hj).trans (marked_succ_of_not_prime hprime j).not.symm, kept⟩

/-- **sieve(m, out, fr)** writes the primes up to m in ascending order to out and returns their
number.  Only the m cells from out and the m + 1 cells from fr may change. -/
theorem _root_.Light.sieve_meets {p : ℕ} (hp : P[p]? = some sieveBody) (pre : Pre lim m out fr) :
    Meets lim P p d [m, out, fr] μ (sieveTime m) fun r μ' =>
      r = ((Nat.primesLE m).card : ℤ) ∧ SegN μ' out ((Nat.primesLE m).sort (· ≤ ·)) ∧
        SameOutside2 μ μ' out m fr (m + 1) := by
  light_facts pre
  have htime := time_le m
  refine .of_body hp ?_
  -- the table is cleared
  light_piece (clear_ends pre) with _ ⟨μ₁, rfl, hzero, same⟩
  -- i := 2; cnt := 0
  light_set (2 : ℕ)
  light_set (0 : ℕ)
  -- while i ≤ m
  refine Ends.next (loopTime m) ((Ends.while (fun r => Sieved μ m out fr (r + 2) (r + 2)) (m - 1)
    (fun r => 15 * (m / (r + 2)) + 30) ?start ?round ?done).mono (le_of_eq (by simp [loopTime]))
    fun _ h => h)
  case start =>
    rw [Sieved, primesBelow_two]
    exact ⟨μ₁, 0, rfl, Seg.nil, fun j hj => by simp [hzero j (by omega), not_marked_two],
      SameOn.mono same fun b hb => hb.2⟩
  case round =>
    rintro r σ hr h
    have hrun := round_ends (P := P) (d := d) pre (by omega) (by omega : r + 2 ≤ m) h
    obtain ⟨μ', J, rfl, -⟩ := h
    exact ⟨by light_side, by light_side, hrun⟩
  case done =>
    rintro _ ⟨μ', J, rfl, seg, -, kept⟩
    have hlist : primesBelow (m - 1 + 2) = primesBelow (m + 1) := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · rw [primesBelow_two, primesBelow_one]
      · rw [show m - 1 + 2 = m + 1 by omega]
    rw [hlist] at seg
    refine ⟨by light_side, by light_side, ?_⟩
    -- the result is cnt
    light_set ((primesBelow (m + 1)).length : ℕ) using hlist
    refine ⟨?_, ?_, kept⟩
    · simp [length_primesBelow]
    · rw [sort_primesLE]
      exact seg

end Sieve

end Light

end
end

section

/-!
# The integer square root by counting up

sqrt(K) returns ⌊√K⌋ within `sqrtTime K` steps (`sqrt_meets`), by running through the squares 1, 4,
9, …: after (k + 1)² comes (k + 1)² + 2k + 3.  It does not touch the memory.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Sqrt

/-- The local variables of sqrt: the argument K, which the result replaces, the candidate k, and the
square (k + 1)². -/
abbrev Arg : ℕ := 0
@[inherit_doc Arg] abbrev Cand : ℕ := 1
@[inherit_doc Arg] abbrev Square : ℕ := 2

end Sqrt

open Sqrt in
/-- sqrt(K). -/
def sqrtBody : Stmt :=
  .set Cand (k 0) ;;
  .set Square (k 1) ;;
  .while (v Square ≤' v Arg) (
    .set Square (v Square +' k 2 *' v Cand +' k 3) ;;
    .set Cand (v Cand +' k 1)) ;;
  .set Arg (v Cand)

/-- The time of sqrt. -/
@[simp] def sqrtTime (K : ℕ) : ℕ := 18 * Nat.sqrt K + 12

/-- **sqrt(K)** returns ⌊√K⌋ and leaves the memory as it is. -/
theorem sqrt_meets {p K : ℕ} (hp : P[p]? = some sqrtBody) (μ : ℕ → ℤ)
    (hword : ((3 * K + 4 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [K] μ (sqrtTime K) fun r μ' => r = (Nat.sqrt K : ℤ) ∧ μ' = μ := by
  have hle : Nat.sqrt K * Nat.sqrt K ≤ K := Nat.sqrt_le K
  have hlt : K < (Nat.sqrt K + 1) * (Nat.sqrt K + 1) := Nat.lt_succ_sqrt K
  have hself : Nat.sqrt K ≤ K := Nat.sqrt_le_self K
  refine .of_body hp ?_
  unfold sqrtBody sqrtTime
  -- k := 0; sq := 1
  light_set 0
  light_set 1
  -- while sq ≤ K.  Before round i, k = i and sq = (i + 1)².
  refine Ends.next _ (Ends.whileBlock
    (fun i σ => σ = ⟨frame [K, i, ((i + 1) * (i + 1) : ℕ)], μ⟩) (Nat.sqrt K) (by simp) ?round ?done
    le_rfl)
  case round =>
    rintro i _ hi rfl
    have hsq : (i + 1) * (i + 1) ≤ Nat.sqrt K * Nat.sqrt K := Nat.mul_le_mul (by omega) (by omega)
    rw [show (i + 1 + 1) * (i + 1 + 1) = (i + 1) * (i + 1) + 2 * i + 3 by ring]
    generalize (i + 1) * (i + 1) = q at hsq
    -- The test is safe and holds.  sq := sq + 2 k + 3; k := k + 1 is safe and leads to the next
    -- state.
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    generalize (Nat.sqrt K + 1) * (Nat.sqrt K + 1) = q at hlt
    refine ⟨by light_side, by light_side, ?_⟩
    -- the result is k
    light_set (Nat.sqrt K)
    exact ⟨rfl, rfl⟩

end Light

end
end

section

/-!
# Two programs in one: relocation of procedures

A program grows by appending procedures.  To put two programs, each with its own numbering of
procedures, into one, the second is placed behind the first (`Program.behind`), and the numbers of
the procedures that it calls are shifted by the length of the first (`Stmt.shift`).

A run of a statement in P is then a run of the shifted statement, with the same states and the
same number of steps (`Exec.shift`, an induction on the run in which only the case of a call has
anything to do: `Program.getElem?_behind_right`).  So everything proved with `Ends` carries over
(`Ends.shift`, `Ends.shift_append`).
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The statement with n added to the number of every procedure that it calls. -/
def Stmt.shift (n : ℕ) : Stmt → Stmt
  | .skip => .skip
  | .set x e => .set x e
  | .store a e => .store a e
  | .seq s t => .seq (s.shift n) (t.shift n)
  | .ite c s t => .ite c (s.shift n) (t.shift n)
  | .while c s => .while c (s.shift n)
  | .call p args x => .call (p + n) args x

/-- The program P placed behind the program Q. -/
def Program.behind (Q P : Program) : Program := Q ++ P.map (Stmt.shift Q.length)

/-- Procedure p of P is procedure `p + Q.length` of P placed behind Q, with its calls
shifted. -/
theorem Program.getElem?_behind_right (Q : Program) {p : ℕ} {body : Stmt} (h : P[p]? = some body) :
    (Program.behind Q P)[p + Q.length]? = some (body.shift Q.length) := by
  rw [Program.behind, List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel,
    List.getElem?_map, h]
  rfl

/-- **Relocation.**  A run in P is a run, with the same states and the same number of steps, of
the shifted statement in P placed behind Q. -/
theorem Exec.shift {s : Stmt} {σ σ' : State} {c : ℕ} (h : Exec lim P d s σ σ' c) (Q : Program) :
    Exec lim (Program.behind Q P) d (s.shift Q.length) σ σ' c := by
  induction h with
  | skip => exact .skip
  | set h => exact .set h
  | store h₁ h₂ h₃ => exact .store h₁ h₂ h₃
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteTrue h₁ h₂ _ ih => exact .iteTrue h₁ h₂ ih
  | iteFalse h₁ h₂ _ ih => exact .iteFalse h₁ h₂ ih
  | whileFalse h₁ h₂ => exact .whileFalse h₁ h₂
  | whileTrue h₁ h₂ _ _ ih₁ ih₂ => exact .whileTrue h₁ h₂ ih₁ ih₂
  | call h₁ h₂ h₃ _ ih => exact .call h₁ (Program.getElem?_behind_right Q h₂) h₃ ih

/-- What is proved about a statement in P holds for the shifted statement in P placed behind
Q. -/
theorem Ends.shift {s σ T post} (h : Ends lim P d s σ T post) (Q : Program) :
    Ends lim (Program.behind Q P) d (s.shift Q.length) σ T post := by
  obtain ⟨σ', c, he, hc, hq⟩ := h
  exact ⟨σ', c, he.shift Q, hc, hq⟩

/-- The same with more procedures appended behind. -/
theorem Ends.shift_append {s σ T post} (h : Ends lim P d s σ T post) (Q R : Program) :
    Ends lim (Program.behind Q P ++ R) d (s.shift Q.length) σ T post :=
  (h.shift Q).append R

end Light

end
end

section

/-!
# Tables of powers

powTable(dst, L, b) writes 1, b, b², …, b^(L-1) into the L cells from dst and changes nothing else,
within `powTableTime L` steps (`powTable_meets`).  The list of these powers is `powList b L`.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The pure model: the powers 1, b, …, b^(L-1). -/
def powList (b L : ℕ) : List ℤ := (List.range L).map fun j => ((b ^ j : ℕ) : ℤ)

@[simp] theorem length_powList (b L : ℕ) : (powList b L).length = L := by simp [powList]

@[simp] theorem getElem_powList {b L j : ℕ} (h : j < (powList b L).length) :
    (powList b L)[j] = ((b ^ j : ℕ) : ℤ) := by
  simp [powList]

namespace PowTable

/-- The local variables of powTable: the arguments dst, L and b, the exponent j, and the power b^j.
-/
abbrev Dest : ℕ := 0
@[inherit_doc Dest] abbrev Len : ℕ := 1
@[inherit_doc Dest] abbrev Base : ℕ := 2
@[inherit_doc Dest] abbrev Expo : ℕ := 3
@[inherit_doc Dest] abbrev Power : ℕ := 4

end PowTable

open PowTable

/-- One round: dst[j] := p; p := p * b. -/
def powTableRound : Stmt :=
  .store (v Dest +' v Expo) (v Power) ;;
  .set Power (v Power *' v Base)

/-- powTable(dst, L, b): p := 1; for j < L: dst[j] := p; p := p * b. -/
def powTableBody : Stmt :=
  .set Power (k 1) ;;
  .for Expo (v Len) powTableRound

/-- The time of powTable. -/
def powTableTime (L : ℕ) : ℕ := 17 * L + 8

/-- The state before round j: p = b^j, the first j cells hold the powers up to b^(j-1), and no cell
outside the L cells from dst has changed.  The list t holds the local variables after the five of
powTable. -/
def PowTable.Filled (μ : ℕ → ℤ) (dst L b : ℕ) (t : List ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ μ' : ℕ → ℤ, σ = ⟨frame (dst :: L :: b :: j :: ((b ^ j : ℕ) : ℤ) :: t), μ'⟩ ∧
    (∀ i < j, μ' (dst + i) = ((b ^ i : ℕ) : ℤ)) ∧ SameOutside μ μ' dst L

/-- The body of powTable writes the powers of b and changes nothing else, whatever its local
variables hold apart from the three arguments. -/
theorem powTable_ends {μ : ℕ → ℤ} {dst L b : ℕ} (e p : ℤ) (t : List ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst + L ≤ lim.space)
    (hpow : ∀ j ≤ L, ((b ^ j : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d powTableBody ⟨frame (dst :: L :: b :: e :: p :: t), μ⟩ (powTableTime L) fun σ' =>
      Seg σ'.mem dst (powList b L) ∧ SameOutside μ σ'.mem dst L := by
  have h1 : (1 : ℤ) ≤ lim.word := by simpa using hpow 0 (Nat.zero_le _)
  unfold powTableBody powTableTime
  -- p := 1
  light_set 1
  -- for j < L
  refine Ends.for (Filled μ dst L b t) L powTableRound.blockCost ?start ?round ?done ?bound
    (hT := by light_time [powTableRound])
  case start => exact ⟨μ, by simp [update_frame_setLocal], fun i hi => absurd hi (by omega), .refl⟩
  case bound =>
    rintro j _ - - ⟨μ', rfl, -⟩
    light_side
  case done =>
    rintro _ - ⟨μ', rfl, powers, same⟩
    exact ⟨fun i hi => by rw [getElem_powList]; exact powers i (by simpa using hi), same⟩
  case round =>
    rintro j _ hj - ⟨μ', rfl, powers, same⟩
    have hfits : (b : ℤ) ^ (j + 1) ≤ lim.word := by exact_mod_cast hpow (j + 1) (by omega)
    have hnonneg : 0 ≤ (b : ℤ) ^ (j + 1) := by positivity
    unfold powTableRound
    -- dst[j] := p
    light_store (dst + j) (b ^ j : ℕ)
    -- p := p * b
    light_set (b ^ (j + 1) : ℕ) using ← pow_succ
    refine ⟨by simp, Function.update μ' (dst + j) (b ^ j : ℕ), by simp [update_frame_setLocal],
      fun i hi => ?_, by light_keep⟩
    obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
    · rw [Function.update_of_ne (by omega)]
      exact powers i hi
    · exact Function.update_self ..

/-- **powTable(dst, L, b)** writes the powers 1, b, …, b^(L-1) into the L cells from dst and changes
nothing else. -/
theorem powTable_meets {p : ℕ} (hp : P[p]? = some powTableBody) {μ : ℕ → ℤ} {dst L b : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst + L ≤ lim.space)
    (hpow : ∀ j ≤ L, ((b ^ j : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(dst : ℤ), L, b] μ (powTableTime L) fun _ μ' =>
      Seg μ' dst (powList b L) ∧ SameOutside μ μ' dst L :=
  -- the local variables that are no arguments hold 0
  .of_body hp (frame_append_zeros [(dst : ℤ), L, b] 2 ▸ powTable_ends 0 0 [] hw hdst hpow)

end Light

end
end

section

/-!
# Logarithms, the cube root and halves, without division

Four routines on local variables only; none of them touches the memory.

* log2(x) returns ⌊log₂ x⌋ (0 for x = 0) by doubling (`log2_meets`).
* clog2(x) returns ⌈log₂ x⌉ (0 for x ≤ 1) by doubling (`clog2_meets`).
* cbrtCeil(n) returns the least s with s³ ≥ n, which is ⌈n^{1/3}⌉, by counting up
  (`cbrtCeil_meets`).
* half(h) returns ⌈h/2⌉ by counting up (`half_meets`).

Each of them is one loop that tries the candidates 0, 1, 2, … in turn.  Local variable 0 holds the
argument and receives the result, local variable 1 holds the candidate (`Arg`, `Cand`), and the two
logarithms keep a power of two in local variable 2 (`Power`).
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Logs

/-- The local variables of the routines: the argument, which the result replaces, the candidate,
and a power of two. -/
abbrev Arg : ℕ := 0
@[inherit_doc Arg] abbrev Cand : ℕ := 1
@[inherit_doc Arg] abbrev Power : ℕ := 2

end Logs

open Logs

/-! ## The logarithm, rounded down -/

/-- log2(x): the candidate is L, and the power is 2^(L + 1). -/
def log2Body : Stmt :=
  .set Cand (k 0) ;;
  .set Power (k 2) ;;
  .while (v Power ≤' v Arg) (
    .set Power (v Power +' v Power) ;;
    .set Cand (v Cand +' k 1)) ;;
  .set Arg (v Cand)

/-- The time of log2. -/
@[simp] def log2Time (x : ℕ) : ℕ := 14 * Nat.log 2 x + 12

/-- **log2(x)** returns ⌊log₂ x⌋ and leaves the memory as it is. -/
theorem log2_meets {p x : ℕ} (hp : P[p]? = some log2Body) (μ : ℕ → ℤ)
    (hword : ((2 * x + 2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [x] μ (log2Time x) fun r μ' => r = (Nat.log 2 x : ℤ) ∧ μ' = μ := by
  have hlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  refine .of_body hp ?_
  unfold log2Body log2Time
  -- L := 0; p := 2
  light_set 0
  light_set 2
  -- while p ≤ x.  Before round i, L = i and p = 2^(i + 1).
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [x, i, (2 ^ (i + 1) : ℕ)], μ⟩)
    (Nat.log 2 x) (by simp) ?round ?done le_rfl)
  case round =>
    rintro i _ hi rfl
    have hx : x ≠ 0 := by
      rintro rfl
      simp at hi
    have hle : 2 ^ (i + 1) ≤ x :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 hx)
    have hix : i < x := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num))
      ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hle)
    rw [show 2 ^ (i + 1 + 1) = 2 ^ (i + 1) + 2 ^ (i + 1) by ring]
    generalize 2 ^ (i + 1) = q at hle
    -- The test is safe and holds.  p := p + p; L := L + 1 is safe and leads to the next state.
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    generalize 2 ^ (Nat.log 2 x + 1) = q at hlt
    refine ⟨by light_side, by light_side, ?_⟩
    -- the result is L
    light_set (Nat.log 2 x)
    exact ⟨rfl, rfl⟩

/-! ## The logarithm, rounded up -/

/-- clog2(x): the candidate is L, and the power is 2^L. -/
def clog2Body : Stmt :=
  .set Cand (k 0) ;;
  .set Power (k 1) ;;
  .while (v Power <' v Arg) (
    .set Power (v Power +' v Power) ;;
    .set Cand (v Cand +' k 1)) ;;
  .set Arg (v Cand)

/-- The time of clog2. -/
@[simp] def clog2Time (x : ℕ) : ℕ := 12 * Nat.clog 2 x + 10

/-- **clog2(x)** returns ⌈log₂ x⌉ and leaves the memory as it is. -/
theorem clog2_meets {p x : ℕ} (hp : P[p]? = some clog2Body) (μ : ℕ → ℤ)
    (hword : ((2 * x + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [x] μ (clog2Time x) fun r μ' => r = (Nat.clog 2 x : ℤ) ∧ μ' = μ := by
  have hle : x ≤ 2 ^ Nat.clog 2 x := Nat.le_pow_clog (by norm_num) x
  refine .of_body hp ?_
  unfold clog2Body clog2Time
  -- L := 0; p := 1
  light_set 0
  light_set 1
  -- while p < x.  Before round i, L = i and p = 2^i.
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [x, i, (2 ^ i : ℕ)], μ⟩)
    (Nat.clog 2 x) (by simp) ?round ?done le_rfl)
  case round =>
    rintro i _ hi rfl
    have hlt : 2 ^ i < x := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hi
    have hix : i < x := lt_trans (Nat.lt_pow_self (by norm_num)) hlt
    rw [show 2 ^ (i + 1) = 2 ^ i + 2 ^ i by ring]
    generalize 2 ^ i = q at hlt
    -- The test is safe and holds.  p := p + p; L := L + 1 is safe and leads to the next state.
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    generalize 2 ^ Nat.clog 2 x = q at hle
    refine ⟨by light_side, by light_side, ?_⟩
    -- the result is L
    light_set (Nat.clog 2 x)
    exact ⟨rfl, rfl⟩

/-! ## The cube root, rounded up -/

/-- Some cube is at least n. -/
theorem exists_le_cube (n : ℕ) : ∃ s, n ≤ s ^ 3 := ⟨n, Nat.le_self_pow (by norm_num) n⟩

/-- The least s with s³ ≥ n. -/
def cbrtLeast (n : ℕ) : ℕ := Nat.find (exists_le_cube n)

theorem le_cbrtLeast_pow (n : ℕ) : n ≤ cbrtLeast n ^ 3 := Nat.find_spec (exists_le_cube n)

theorem pow_lt_of_lt_cbrtLeast {n s : ℕ} (h : s < cbrtLeast n) : s ^ 3 < n :=
  not_le.1 (Nat.find_min (exists_le_cube n) h)

theorem cbrtLeast_le {n s : ℕ} (h : n ≤ s ^ 3) : cbrtLeast n ≤ s :=
  Nat.find_min' (exists_le_cube n) h

theorem cbrtLeast_le_self (n : ℕ) : cbrtLeast n ≤ n :=
  cbrtLeast_le (Nat.le_self_pow (by norm_num) n)

/-- The number ⌈n^{1/3}⌉ is at least 1 for n ≥ 1. -/
theorem one_le_cbrtLeast {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cbrtLeast n := by
  by_contra h
  have hpow := le_cbrtLeast_pow n
  rw [show cbrtLeast n = 0 by omega] at hpow
  omega

/-- The cube of the rounded cube root is at most 8 n. -/
theorem cbrtLeast_pow_le (n : ℕ) : cbrtLeast n ^ 3 ≤ 8 * n := by
  rcases Nat.eq_zero_or_pos (cbrtLeast n) with h | h
  · simp [h]
  obtain ⟨s, hs⟩ : ∃ s, cbrtLeast n = s + 1 := ⟨cbrtLeast n - 1, by omega⟩
  have h1 : s ^ 3 < n := pow_lt_of_lt_cbrtLeast (by omega)
  rw [hs]
  rcases Nat.eq_zero_or_pos s with h0 | h0
  · subst h0
    omega
  · calc (s + 1) ^ 3 ≤ (2 * s) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * s ^ 3 := by ring
      _ ≤ 8 * n := by omega

/-- The squares and cubes of the candidates fit in a word. -/
private theorem abs_cube_le {n i : ℕ} (hword : ((8 * n + 1 : ℕ) : ℤ) ≤ lim.word)
    (hi : i ≤ cbrtLeast n) : |(i : ℤ) * i| ≤ lim.word ∧ |(i : ℤ) * i * i| ≤ lim.word := by
  have hcube : i * i * i ≤ 8 * n :=
    calc i * i * i = i ^ 3 := by ring
      _ ≤ cbrtLeast n ^ 3 := Nat.pow_le_pow_left hi 3
      _ ≤ 8 * n := cbrtLeast_pow_le n
  have hsquare : i * i ≤ i * i * i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp
    · exact Nat.le_mul_of_pos_right _ h
  have hcube' : (i : ℤ) * i * i ≤ 8 * n := by exact_mod_cast hcube
  have hsquare' : (i : ℤ) * i ≤ 8 * n := by exact_mod_cast hsquare.trans hcube
  have h2 : (0 : ℤ) ≤ (i : ℤ) * i := by positivity
  have h3 : (0 : ℤ) ≤ (i : ℤ) * i * i := by positivity
  push_cast at hword
  exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩

/-- cbrtCeil(n): the candidate is s. -/
def cbrtCeilBody : Stmt :=
  .set Cand (k 0) ;;
  .while (v Cand *' v Cand *' v Cand <' v Arg) (
    .set Cand (v Cand +' k 1)) ;;
  .set Arg (v Cand)

/-- The time of cbrtCeil. -/
@[simp] def cbrtCeilTime (n : ℕ) : ℕ := 12 * cbrtLeast n + 12

/-- **cbrtCeil(n)** returns the least s with s³ ≥ n and leaves the memory as it is. -/
theorem cbrtCeil_meets {p n : ℕ} (hp : P[p]? = some cbrtCeilBody) (μ : ℕ → ℤ)
    (hword : ((8 * n + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [n] μ (cbrtCeilTime n) fun r μ' => r = (cbrtLeast n : ℤ) ∧ μ' = μ := by
  have hsn : cbrtLeast n ≤ n := cbrtLeast_le_self n
  refine .of_body hp ?_
  unfold cbrtCeilBody cbrtCeilTime
  -- s := 0
  light_set 0
  -- while s³ < n.  Before round i, s = i.
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [n, i], μ⟩) (cbrtLeast n) (by simp)
    ?round ?done le_rfl)
  case round =>
    rintro i _ hi rfl
    have hlt : (i : ℤ) * i * i < n := by
      have := pow_lt_of_lt_cbrtLeast hi
      rw [show i ^ 3 = i * i * i by ring] at this
      exact_mod_cast this
    -- The test is safe and holds.  s := s + 1 is safe and leads to the next state.
    exact ⟨by simpa using abs_cube_le hword hi.le, by simpa using hlt, by light_side,
      by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    have hle : (n : ℤ) ≤ (cbrtLeast n : ℤ) * cbrtLeast n * cbrtLeast n := by
      have := le_cbrtLeast_pow n
      rw [show cbrtLeast n ^ 3 = cbrtLeast n * cbrtLeast n * cbrtLeast n by ring] at this
      exact_mod_cast this
    refine ⟨by simpa using abs_cube_le hword le_rfl, by simpa using hle, ?_⟩
    -- the result is s
    light_set (cbrtLeast n)
    exact ⟨rfl, rfl⟩

/-! ## Halves, rounded up -/

/-- half(h): the candidate is r. -/
def halfBody : Stmt :=
  .set Cand (k 0) ;;
  .while (v Cand +' v Cand <' v Arg) (
    .set Cand (v Cand +' k 1)) ;;
  .set Arg (v Cand)

/-- The time of half. -/
@[simp] def halfTime (h : ℕ) : ℕ := 10 * ((h + 1) / 2) + 10

/-- **half(h)** returns ⌈h/2⌉ and leaves the memory as it is. -/
theorem half_meets {p h : ℕ} (hp : P[p]? = some halfBody) (μ : ℕ → ℤ)
    (hword : ((h + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [h] μ (halfTime h) fun r μ' => r = (((h + 1) / 2 : ℕ) : ℤ) ∧ μ' = μ := by
  refine .of_body hp ?_
  unfold halfBody halfTime
  -- r := 0
  light_set 0
  -- while r + r < h.  Before round i, r = i.
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [h, i], μ⟩) ((h + 1) / 2) (by simp)
    ?round ?done le_rfl)
  case round =>
    rintro i _ hi rfl
    -- The test is safe and holds.  r := r + 1 is safe and leads to the next state.
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    refine ⟨by light_side, by light_side, ?_⟩
    -- the result is r
    light_set ((h + 1) / 2 : ℕ)
    exact ⟨rfl, rfl⟩

end Light

end
end

section

/-!
# One pass over a list

The routines of the reduction after Chan and He ([CH20, Theorem 5.1], one of the reductions behind
Theorem 21(a)) run through arrays from left to right.  This file says what two kinds of
passes have written after the first `i` elements, and how one more element changes it.

* A filter pass selects elements and writes a function of them: `passList`, with one lemma for an
  element that is selected (`passList_succ_of`) and one for an element that is not
  (`passList_succ_of_not`).
* A pass over a sorted list writes the distinct values and their multiplicities.  `DistSt L D i`
  says that `D` is the list of the distinct values among the first `i` elements, and `countTo L i`
  counts occurrences among them.  An element either opens a new value (`DistSt.opens`,
  `map_countTo_opens`) or repeats the last one (`DistSt.bumps`, `map_countTo_bumps`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## A filter pass -/

section Filter

variable {α β : Type}

/-- What a filter pass has written after it has seen the first `i` elements. -/
def passList (p : α → Bool) (f : α → β) (Z : List α) (i : ℕ) : List β := ((Z.take i).filter p).map f

/-- At the start nothing is written. -/
@[simp] theorem passList_zero (p : α → Bool) (f : α → β) (Z : List α) : passList p f Z 0 = [] := by
  simp [passList]

/-- At the end all the selected elements are written. -/
theorem passList_length (p : α → Bool) (f : α → β) (Z : List α) :
    passList p f Z Z.length = (Z.filter p).map f := by
  simp [passList]

/-- An element that is selected is written. -/
theorem passList_succ_of {p : α → Bool} (f : α → β) {Z : List α} {i : ℕ} (hi : i < Z.length)
    (h : p Z[i] = true) : passList p f Z (i + 1) = passList p f Z i ++ [f Z[i]] := by
  unfold passList
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.filter_append, List.map_append]
  simp [h]

/-- An element that is not selected changes nothing. -/
theorem passList_succ_of_not {p : α → Bool} (f : α → β) {Z : List α} {i : ℕ} (hi : i < Z.length)
    (h : p Z[i] = false) : passList p f Z (i + 1) = passList p f Z i := by
  unfold passList
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.filter_append, List.map_append]
  simp [h]

/-- After `i` elements at most `i` are written. -/
theorem length_passList_le (p : α → Bool) (f : α → β) (Z : List α) (i : ℕ) :
    (passList p f Z i).length ≤ i := by
  rw [passList, List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_take_le i Z)

end Filter

/-! ## The distinct values of a sorted list -/

/-- How often `x` occurs among the first `i` elements. -/
def countTo (L : List ℤ) (i : ℕ) (x : ℤ) : ℤ := ((L.take i).count x : ℤ)

/-- One more element in the count. -/
theorem countTo_succ (L : List ℤ) {i : ℕ} (hi : i < L.length) (x : ℤ) :
    countTo L (i + 1) x = countTo L i x + if x = L.getD i 0 then 1 else 0 := by
  rw [countTo, countTo, List.count_take_succ_getD L x hi 0, Nat.cast_add, Nat.cast_ite,
    Nat.cast_one,
    Nat.cast_zero]
  exact congrArg _ (if_congr eq_comm rfl rfl)

/-- A count is not negative. -/
theorem countTo_nonneg (L : List ℤ) (i : ℕ) (x : ℤ) : 0 ≤ countTo L i x := Int.natCast_nonneg _

/-- Among `i` elements a value occurs at most `i` times. -/
theorem countTo_le (L : List ℤ) (i : ℕ) (x : ℤ) : countTo L i x ≤ i :=
  Int.ofNat_le.2 (List.count_le_length.trans (List.length_take_le i L))

/-- `D` is the list of the distinct values among the first `i` elements of `L`, and it ends with
the last of them. -/
structure DistSt (L D : List ℤ) (i : ℕ) : Prop where
  nodup : D.Nodup
  mem : ∀ x, x ∈ D ↔ x ∈ L.take i
  le : D.length ≤ i
  last : 0 < i → 0 < D.length ∧ D.getD (D.length - 1) 0 = L.getD (i - 1) 0

/-- At the start there are no values. -/
theorem DistSt.zero (L : List ℤ) : DistSt L [] 0 :=
  ⟨List.nodup_nil, by simp, le_rfl, fun h => absurd h (by omega)⟩

/-- If element `i` of a sorted list differs from the last value written, or nothing is written yet,
then it has not occurred before, and appending it gives the distinct values among the first `i + 1`
elements. -/
theorem DistSt.opens {L D : List ℤ} {i : ℕ} (h : DistSt L D i) (hs : L.Pairwise (· ≤ ·))
    (hi : i < L.length) (hne : D.length = 0 ∨ L.getD i 0 ≠ D.getD (D.length - 1) 0) :
    DistSt L (D ++ [L.getD i 0]) (i + 1) ∧ L.getD i 0 ∉ L.take i := by
  have hnot : L.getD i 0 ∉ L.take i := by
    refine List.getD_notMem_take_of_sorted hs hi 0 ?_
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact Or.inl h0
    · obtain ⟨hpos, hlast⟩ := h.last h0
      exact Or.inr (hlast ▸ hne.resolve_left (by omega))
  refine ⟨⟨?_, fun x => ?_, ?_, fun _ => by simp⟩, hnot⟩
  · -- no value twice
    exact List.nodup_append.2 ⟨h.nodup, List.nodup_singleton _, fun a ha b hb e =>
      hnot ((h.mem _).1 (List.mem_singleton.1 hb ▸ e ▸ ha))⟩
  · -- the values are the elements seen
    rw [List.take_succ_getD L hi 0, List.mem_append, List.mem_append, h.mem]
  · -- at most one value for each element
    rw [List.length_append, List.length_singleton]
    exact Nat.succ_le_succ h.le

/-- If element `i` equals the last value written, then the distinct values among the first `i + 1`
elements are those among the first `i`. -/
theorem DistSt.bumps {L D : List ℤ} {i : ℕ} (h : DistSt L D i) (hi : i < L.length)
    (hpos : 0 < D.length) (he : L.getD i 0 = D.getD (D.length - 1) 0) : DistSt L D (i + 1) := by
  refine ⟨h.nodup, fun x => ?_, h.le.trans (Nat.le_succ i), fun _ => ⟨hpos, by simpa using he.symm⟩⟩
  rw [List.take_succ_getD L hi 0, List.mem_append, ← h.mem, List.mem_singleton]
  refine ⟨Or.inl, ?_⟩
  rintro (hx | rfl)
  · exact hx
  · rw [he, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _

/-- The multiplicities after a new value: the old ones, and a 1 at the end. -/
theorem map_countTo_opens {L D : List ℤ} {i : ℕ} (h : DistSt L D i) (hi : i < L.length)
    (hnot : L.getD i 0 ∉ L.take i) :
    (D ++ [L.getD i 0]).map (countTo L (i + 1)) = D.map (countTo L i) ++ [1] := by
  rw [List.map_append, List.map_singleton]
  congr 1
  · refine List.map_congr_left fun x hx => ?_
    rw [countTo_succ L hi, if_neg, add_zero]
    rintro rfl
    exact hnot ((h.mem _).1 hx)
  · rw [countTo_succ L hi, if_pos rfl, countTo, List.count_eq_zero_of_not_mem hnot]
    rfl

/-- The multiplicities after a repeated value: the last one goes up by one. -/
theorem map_countTo_bumps {L D : List ℤ} {i : ℕ} (h : DistSt L D i) (hi : i < L.length)
    (hpos : 0 < D.length) (he : L.getD i 0 = D.getD (D.length - 1) 0) :
    D.map (countTo L (i + 1)) =
      (D.map (countTo L i)).set (D.length - 1) (countTo L i (D.getD (D.length - 1) 0) + 1) := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  rw [List.length_map] at hj
  have hlast : D.getD (D.length - 1) 0 = D[D.length - 1] := List.getD_eq_getElem _ _ _
  rw [List.getElem_map, countTo_succ L hi, he]
  by_cases hc : j = D.length - 1
  · subst hc
    rw [List.getElem_set_self, if_pos hlast.symm, hlast]
  · rw [List.getElem_set_of_ne (by omega), List.getElem_map, if_neg, add_zero]
    exact fun e => hc ((List.Nodup.getElem_inj_iff h.nodup).1 (e.trans hlast))

end ThreeSumApsp.Spec

end
end

section

/-!
# The remainder of a division

emod(x, M, fr) returns the remainder of the integer x modulo M ≥ 1, a number in 0, …, M - 1.  The
language has no division: the routine writes M, 2M, 4M, … into a table at the free pointer fr as
long as they are at most |x|, subtracts them from |x| from the largest down where possible, and
corrects the sign (`emod_meets`).  With k = `emodRounds |x| M` doublings it takes `emodTime |x| M`
steps, a constant times k + 1, and k cells.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}
namespace Emod

/-- The local variables of emod: the arguments x, M and fr (the result replaces x), what is left
of |x|, the number of entries of the table, and the next multiple of M. -/
abbrev Arg : ℕ := 0
@[inherit_doc Arg] abbrev Modulus : ℕ := 1
@[inherit_doc Arg] abbrev Free : ℕ := 2
@[inherit_doc Arg] abbrev Rest : ℕ := 3
@[inherit_doc Arg] abbrev Count : ℕ := 4
@[inherit_doc Arg] abbrev Mult : ℕ := 5

end Emod

open Emod in
/-- One entry of the table: the multiple is written to the table and doubled. -/
def emodTableRound : Stmt :=
  .store (v Free +' v Count) (v Mult) ;;
  .set Count (v Count +' k 1) ;;
  .set Mult (v Mult +' v Mult)

open Emod in
/-- The table: M, 2M, 4M, … are written to the free pointer as long as they are at most |x|. -/
def emodTable : Stmt := .while (v Mult ≤' v Rest) emodTableRound

open Emod in
/-- The last entry of the table that has not been tried is subtracted if possible. -/
def emodReduceRound : Stmt :=
  .set Count (v Count -' k 1) ;;
  .ite (M (v Free +' v Count) ≤' v Rest) (.set Rest (v Rest -' M (v Free +' v Count))) .skip

open Emod in
/-- The entries of the table are subtracted, from the largest down, where possible. -/
def emodReduce : Stmt := .while (k 0 <' v Count) emodReduceRound

open Emod in
/-- The sign: the remainder r of |x| gives the remainder of x. -/
def emodSign : Stmt :=
  .ite (v Arg <' k 0)
    (.ite (v Rest =' k 0) (.set Arg (k 0)) (.set Arg (v Modulus -' v Rest)))
    (.set Arg (v Rest))

open Emod in
/-- emod(x, M, fr). -/
def emodBody : Stmt :=
  .ite (v Arg <' k 0) (.set Rest (k 0 -' v Arg)) (.set Rest (v Arg)) ;;
  .set Count (k 0) ;;
  .set Mult (v Modulus) ;;
  emodTable ;;
  emodReduce ;;
  emodSign

/-- The number of doublings: the least k with a < M 2^k. -/
def emodRounds (a M : ℕ) : ℕ := Nat.size (a / M)

/-- The time of emod, for a = |x|. -/
@[simp] def emodTime (a M : ℕ) : ℕ := 43 * emodRounds a M + 34

/-- The multiple M 2^i is at most a exactly for i below the number of doublings. -/
theorem mul_two_pow_le_iff {a M i : ℕ} (hM : 1 ≤ M) : M * 2 ^ i ≤ a ↔ i < emodRounds a M := by
  rw [emodRounds, Nat.lt_size, Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]

/-- There are at most log₂ (V + 1) + 1 doublings for a number up to V. -/
theorem emodRounds_le {a M V : ℕ} (ha : a ≤ V) : emodRounds a M ≤ Nat.log 2 (V + 1) + 1 := by
  rw [emodRounds, Nat.size_le]
  calc a / M ≤ a := Nat.div_le_self _ _
    _ < V + 1 := by omega
    _ < 2 ^ (Nat.log 2 (V + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _

/-- The remainder of a negative number. -/
theorem neg_emod_nat (a M : ℕ) (hM : 1 ≤ M) :
    (-(a : ℤ)) % (M : ℤ) = if a % M = 0 then 0 else (M : ℤ) - ((a % M : ℕ) : ℤ) := by
  have h : (a : ℤ) = (M : ℤ) * ((a / M : ℕ) : ℤ) + ((a % M : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod a M).symm
  have hlt : a % M < M := Nat.mod_lt _ (by omega)
  split_ifs with h0
  · rw [h0] at h
    rw [h, Nat.cast_zero, add_zero, ← mul_neg]
    exact Int.mul_emod_right _ _
  · have e : -(a : ℤ) = ((M : ℤ) - ((a % M : ℕ) : ℤ)) + (M : ℤ) * (-((a / M : ℕ) : ℤ) - 1) := by
      rw [h]
      push_cast
      ring
    rw [e, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
namespace Emod

/-- What emod asks of the limits, for a modulus M ≥ 1, numbers up to V and the free pointer fr. -/
structure Pre (lim : Limits) (Mo V fr : ℕ) : Prop where
  mod_pos : 1 ≤ Mo
  space : (lim.space : ℤ) ≤ lim.word
  word : (4 * V + 4 * Mo + 16 : ℤ) ≤ lim.word
  free : fr + (Nat.log 2 (V + 1) + 2) ≤ lim.space

/-- The first i entries of the table are in place, and no cell below the free pointer has changed.
-/
def Table (μ μ' : ℕ → ℤ) (Mo fr i : ℕ) : Prop :=
  (∀ j < i, μ' (fr + j) = ((Mo * 2 ^ j : ℕ) : ℤ)) ∧ Kept μ μ' fr

variable {μ : ℕ → ℤ} {x : ℤ} {Mo V fr a : ℕ}

/-- **The table.**  With K doublings, the K multiples M 2^j ≤ a are written. -/
theorem table_ends (F : Pre lim Mo V fr) (haV : a ≤ V) :
    Ends lim P d emodTable ⟨frame [x, Mo, fr, a, 0, Mo], μ⟩ (19 * emodRounds a Mo + 6) fun σ' =>
      ∃ μ', σ' = ⟨frame [x, Mo, fr, a, emodRounds a Mo, ((Mo * 2 ^ emodRounds a Mo : ℕ) : ℤ)], μ'⟩ ∧
        Table μ μ' Mo fr (emodRounds a Mo) := by
  light_facts F
  have hK : emodRounds a Mo ≤ Nat.log 2 (V + 1) + 1 := emodRounds_le haV
  refine Ends.whileConst (fun i σ => ∃ μ',
    σ = ⟨frame [x, Mo, fr, a, i, ((Mo * 2 ^ i : ℕ) : ℤ)], μ'⟩ ∧ Table μ μ' Mo fr i)
    (emodRounds a Mo) emodTableRound.blockCost ?start ?round ?done
    (by simp [emodTableRound]; omega)
  case start => exact ⟨μ, by simp, fun j hj => absurd hj (by omega), fun _ _ => rfl⟩
  case done =>
    rintro _ ⟨μ', rfl, tab⟩
    have hgt : ¬ Mo * 2 ^ emodRounds a Mo ≤ a := fun h =>
      absurd ((mul_two_pow_le_iff F.mod_pos).1 h) (lt_irrefl _)
    generalize Mo * 2 ^ emodRounds a Mo = t at hgt
    exact ⟨by light_side, by simp; omega, μ', rfl, tab⟩
  case round =>
    rintro i _ hi ⟨μ', rfl, tab, below⟩
    have hle : Mo * 2 ^ i ≤ a := (mul_two_pow_le_iff F.mod_pos).2 hi
    have hnext : Mo * 2 ^ (i + 1) = Mo * 2 ^ i + Mo * 2 ^ i := by ring
    rw [hnext]
    generalize ht : Mo * 2 ^ i = t at hle
    refine ⟨by light_side, by simp; omega, ?_⟩
    unfold emodTableRound
    -- table[count] := mult; count := count + 1; mult := mult + mult
    light_store (fr + i) t
    light_set (i + 1 : ℕ)
    light_set (t + t : ℕ)
    refine ⟨_, rfl, fun j hj => ?_, fun b hb => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · rw [Function.update_of_ne (by omega)]
        exact tab j h
      · rw [Function.update_self, ht]
    · rw [Function.update_of_ne (by omega)]
      exact below b hb

/-- **The subtractions.**  What is left of a after the multiples M 2^j have been subtracted, from
the largest down, where possible, is the remainder of a. -/
theorem reduce_ends (F : Pre lim Mo V fr) (haV : a ≤ V) {μ' : ℕ → ℤ} {t : ℤ}
    (tab : Table μ μ' Mo fr (emodRounds a Mo)) :
    Ends lim P d emodReduce ⟨frame [x, Mo, fr, a, emodRounds a Mo, t], μ'⟩
      (24 * emodRounds a Mo + 4) fun σ' => σ' = ⟨frame [x, Mo, fr, (a % Mo : ℕ), 0, t], μ'⟩ := by
  light_facts F
  have hK : emodRounds a Mo ≤ Nat.log 2 (V + 1) + 1 := emodRounds_le haV
  have hgt : a < Mo * 2 ^ emodRounds a Mo := not_le.1 fun h =>
    absurd ((mul_two_pow_le_iff F.mod_pos).1 h) (lt_irrefl _)
  refine Ends.whileConst (fun i σ => ∃ r : ℕ,
    σ = ⟨frame [x, Mo, fr, r, (emodRounds a Mo - i : ℕ), t], μ'⟩ ∧
      r < Mo * 2 ^ (emodRounds a Mo - i) ∧ r % Mo = a % Mo) (emodRounds a Mo)
    emodReduceRound.blockCost ?start ?round ?done (by simp [emodReduceRound]; omega)
  case start => exact ⟨a, by simp, by simpa using hgt, rfl⟩
  case done =>
    rintro _ ⟨r, rfl, hr, hmod⟩
    rw [Nat.sub_self] at hr ⊢
    have hra : r = a % Mo := by rw [← hmod, Nat.mod_eq_of_lt (by simpa using hr)]
    exact ⟨by simp; omega, by simp, by rw [hra]; rfl⟩
  case round =>
    rintro i _ hi ⟨r, rfl, hr, hmod⟩
    obtain ⟨c, hc⟩ : ∃ c, emodRounds a Mo - i = c + 1 := ⟨emodRounds a Mo - i - 1, by omega⟩
    rw [show emodRounds a Mo - (i + 1) = c by omega]
    rw [hc] at hr ⊢
    have hcell : μ' (fr + c) = ((Mo * 2 ^ c : ℕ) : ℤ) := tab.1 c (by omega)
    have hle : Mo * 2 ^ c ≤ a := (mul_two_pow_le_iff F.mod_pos).2 (by omega)
    have hsub : ∀ r' : ℕ, Mo * 2 ^ c ≤ r' → (r' - Mo * 2 ^ c) % Mo = r' % Mo :=
      fun r' h => Nat.sub_mul_mod h
    rw [show Mo * 2 ^ (c + 1) = Mo * 2 ^ c + Mo * 2 ^ c by ring] at hr
    generalize Mo * 2 ^ c = m at hr hcell hle hsub ⊢
    refine ⟨by light_side, by light_side, ?_⟩
    unfold emodReduceRound
    -- count := count - 1; if table[count] ≤ rest then rest := rest - table[count]
    light_set (c : ℕ)
    refine Ends.iteLast (fun h => ?_) (fun h => ?_)
    · have hmr : m ≤ r := by
        simp [hcell] at h
        omega
      exact Ends.setTo (r - m : ℕ) ⟨r - m, rfl, by omega, by rw [hsub r hmr, hmod]⟩
        (by light_side [hcell])
    · have hrm : r < m := by
        simp [hcell] at h
        omega
      exact Ends.skip ⟨r, rfl, hrm, hmod⟩

/-- **The sign.** -/
theorem sign_ends (F : Pre lim Mo V fr) (hax : (a : ℤ) = |x|) {μ' : ℕ → ℤ} {t : ℤ} :
    Ends lim P d emodSign ⟨frame [x, Mo, fr, (a % Mo : ℕ), 0, t], μ'⟩ 12 fun σ' =>
      σ'.loc 0 = x % (Mo : ℤ) ∧ σ'.mem = μ' := by
  have hword := F.word
  have hr : a % Mo < Mo := Nat.mod_lt _ F.mod_pos
  generalize hrem : a % Mo = r at hr
  refine Ends.iteLast (fun hneg => ?_) (fun hpos => ?_)
  · have hneg : x < 0 := by simpa using hneg
    have hmod := neg_emod_nat a Mo F.mod_pos
    rw [hrem, show -(a : ℤ) = x by rw [hax, abs_of_neg hneg]; ring] at hmod
    refine Ends.iteLast (fun hz => ?_) (fun hz => ?_)
    · have hz : r = 0 := by simpa using hz
      exact Ends.setTo 0 ⟨by rw [hmod, if_pos hz]; rfl, rfl⟩
    · have hz : ¬ r = 0 := by simpa using hz
      exact Ends.setTo ((Mo : ℤ) - r) ⟨by rw [hmod, if_neg hz]; rfl, rfl⟩
  · have hpos : 0 ≤ x := by simpa using hpos
    refine Ends.setTo (r : ℤ) ⟨?_, rfl⟩
    rw [← abs_of_nonneg hpos, ← hax, ← hrem]
    exact (Int.natCast_mod a Mo)

/-- **emod(x, M, fr)** returns the remainder of x modulo M and changes no cell below the free
pointer. -/
theorem _root_.Light.emod_meets {p : ℕ} (hp : P[p]? = some emodBody) (F : Pre lim Mo V fr)
    (hx : |x| ≤ (V : ℤ)) :
    Meets lim P p d [x, Mo, fr] μ (emodTime x.natAbs Mo) fun r μ' =>
      r = x % (Mo : ℤ) ∧ Kept μ μ' fr := by
  have hword := F.word
  have hax : ((x.natAbs : ℕ) : ℤ) = |x| := Int.natCast_natAbs x
  have haV : x.natAbs ≤ V := by omega
  refine .of_body hp ?_
  unfold emodTime
  generalize x.natAbs = a at hax haV ⊢
  -- count := 0; mult := M; the table; the subtractions; the sign
  have tail : Ends lim P d (.set Count (k 0) ;; .set Mult (v Modulus) ;; emodTable ;;
      emodReduce ;; emodSign) ⟨frame [x, Mo, fr, a], μ⟩ (43 * emodRounds a Mo + 26) fun σ' =>
      σ'.loc 0 = x % (Mo : ℤ) ∧ Kept μ σ'.mem fr := by
    refine Ends.setToThen (0 : ℕ) (Ends.setToThen (Mo : ℕ) ?_)
    refine Ends.next _ ((table_ends F haV).mono le_rfl ?_)
    rintro _ ⟨μ', rfl, tab⟩
    refine Ends.next _ ((reduce_ends F haV tab).mono le_rfl ?_)
    rintro _ rfl
    exact (sign_ends F hax).mono (by light_time) fun σ' h =>
      ⟨h.1, fun b hb => by rw [h.2]; exact tab.2 b hb⟩
  -- rest := |x|
  refine Ends.iteThen (fun hneg => ?_) (fun hpos => ?_)
  · have hneg : x < 0 := by simpa using hneg
    rw [abs_of_neg hneg] at hax
    exact Ends.setToThen (a : ℕ) (tail.mono (by light_time) fun _ h => h)
  · have hpos : 0 ≤ x := by simpa using hpos
    rw [abs_of_nonneg hpos] at hax
    exact Ends.setToThen (a : ℕ) (tail.mono (by light_time) fun _ h => h)

end Emod

end Light

end
end

section

/-!
# Merging two segments

merge(a, na, b, nb, dst) writes the merge of the na cells from a and the nb cells from b to the na +
nb cells from dst, within `mergeTime (na + nb)` steps (`merge_meets`).  The model is `List.merge`:
the next output is the head of the first list unless the head of the second list is smaller.
Nothing is assumed about the order of the two lists.  Numbers are only compared and copied, so their
size does not matter.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Merge

/-! ## The pure side: one step of List.merge on the rests of two lists -/

variable {l r : List ℤ} {i j : ℕ}

theorem step_left (hi : i < l.length) (hj : j < r.length) (h : l[i] ≤ r[j]) :
    (l.drop i).merge (r.drop j) = l[i] :: (l.drop (i + 1)).merge (r.drop j) := by
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, List.cons_merge_cons]
  simp [h]

theorem step_right (hi : i < l.length) (hj : j < r.length) (h : r[j] < l[i]) :
    (l.drop i).merge (r.drop j) = r[j] :: (l.drop i).merge (r.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, List.cons_merge_cons]
  simp [not_le.2 h]

theorem step_left_end (hi : i < l.length) (hj : r.length ≤ j) :
    (l.drop i).merge (r.drop j) = l[i] :: (l.drop (i + 1)).merge (r.drop j) := by
  rw [List.drop_eq_nil_of_le hj, List.merge_right, List.merge_right, List.drop_eq_getElem_cons hi]

theorem step_right_end (hi : l.length ≤ i) (hj : j < r.length) :
    (l.drop i).merge (r.drop j) = r[j] :: (l.drop i).merge (r.drop (j + 1)) := by
  rw [List.drop_eq_nil_of_le hi, List.nil_merge, List.nil_merge, List.drop_eq_getElem_cons hj]

end Merge

/-! ## The program -/

namespace Merge

/-- The local variables of merge: the arguments a, na, b, nb, dst, and the numbers i and j of cells
already taken from the first and the second list. -/
abbrev ListA : ℕ := 0
@[inherit_doc ListA] abbrev LenA : ℕ := 1
@[inherit_doc ListA] abbrev ListB : ℕ := 2
@[inherit_doc ListA] abbrev LenB : ℕ := 3
@[inherit_doc ListA] abbrev Dest : ℕ := 4
@[inherit_doc ListA] abbrev DoneA : ℕ := 5
@[inherit_doc ListA] abbrev DoneB : ℕ := 6

end Merge

open Merge in
/-- The next output is the head of the first list: dst[i + j] := a[i]; i := i + 1. -/
def mergeTakeLeft : Stmt :=
  .store (v Dest +' v DoneA +' v DoneB) (M (v ListA +' v DoneA)) ;;
  .set DoneA (v DoneA +' k 1)

open Merge in
/-- The next output is the head of the second list: dst[i + j] := b[j]; j := j + 1. -/
def mergeTakeRight : Stmt :=
  .store (v Dest +' v DoneA +' v DoneB) (M (v ListB +' v DoneB)) ;;
  .set DoneB (v DoneB +' k 1)

open Merge in
/-- merge(a, na, b, nb, dst). -/
def mergeBody : Stmt :=
  .set DoneA (k 0) ;;
  .set DoneB (k 0) ;;
  .while (v DoneA +' v DoneB <' v LenA +' v LenB) (
    .ite (v DoneA <' v LenA)
      (.ite (v DoneB <' v LenB)
        (.ite (M (v ListB +' v DoneB) <' M (v ListA +' v DoneA)) mergeTakeRight mergeTakeLeft)
        mergeTakeLeft)
      mergeTakeRight)

namespace Merge

/-- What merge assumes: the two lists lie in the memory, and the output region is within the memory
and meets neither of them. -/
structure Pre (lim : Limits) (μ : ℕ → ℤ) (a b dst : ℕ) (l r : List ℤ) : Prop where
  hw : (lim.space : ℤ) ≤ lim.word
  segL : Seg μ a l
  segR : Seg μ b r
  spaceL : a + l.length ≤ lim.space
  spaceR : b + r.length ≤ lim.space
  spaceD : dst + (l.length + r.length) ≤ lim.space
  sepL : Apart a l.length dst (l.length + r.length)
  sepR : Apart b r.length dst (l.length + r.length)

/-- The state after i cells of the first list and j cells of the second have been taken: they stand,
merged, in the first i + j cells of dst, and no cell outside dst has changed. -/
def Inv (μ : ℕ → ℤ) (a b dst : ℕ) (l r : List ℤ) (i j : ℕ) (σ : State) : Prop :=
  ∃ (μ' : ℕ → ℤ) (out : List ℤ), σ = ⟨frame [a, l.length, b, r.length, dst, i, j], μ'⟩ ∧
    i ≤ l.length ∧ j ≤ r.length ∧ SameOutside μ μ' dst (l.length + r.length) ∧
    out.length = i + j ∧ Seg μ' dst out ∧ out ++ (l.drop i).merge (r.drop j) = l.merge r

/-- The invariant of the loop: t cells have been taken. -/
def Taken (μ : ℕ → ℤ) (a b dst : ℕ) (l r : List ℤ) (t : ℕ) (σ : State) : Prop :=
  ∃ i j, i + j = t ∧ Inv μ a b dst l r i j σ

variable {μ : ℕ → ℤ} {a b dst : ℕ} {l r : List ℤ} {i j : ℕ}

/-- dst[i + j] := a[i]; i := i + 1. -/
theorem takeLeft (C : Pre lim μ a b dst l r) {σ : State} (h : Inv μ a b dst l r i j σ)
    (hi : i < l.length)
    (hm : (l.drop i).merge (r.drop j) = l[i] :: (l.drop (i + 1)).merge (r.drop j)) :
    mergeTakeLeft.Runs lim σ (Taken μ a b dst l r (i + j + 1)) := by
  obtain ⟨μ', out, rfl, -, hj, same, hlen, seg, hout⟩ := h
  light_facts C
  have hread : μ' (a + i) = l[i] := (same _ (by omega)).trans (C.segL.get hi)
  have haddr : ((dst : ℤ) + i + j).toNat = dst + out.length := by omega
  refine ⟨by light_side [mergeTakeLeft], i + 1, j, by omega,
    Function.update μ' (dst + out.length) l[i], out ++ [l[i]], ?_, hi, hj,
    same.update ⟨by omega, by omega⟩ _,
    by simp only [List.length_append, List.length_singleton]; omega,
    seg.snoc _, by rw [← hout, hm]; simp⟩
  simp [mergeTakeLeft, update_frame_setLocal, haddr, hread]

/-- dst[i + j] := b[j]; j := j + 1. -/
theorem takeRight (C : Pre lim μ a b dst l r) {σ : State} (h : Inv μ a b dst l r i j σ)
    (hj : j < r.length)
    (hm : (l.drop i).merge (r.drop j) = r[j] :: (l.drop i).merge (r.drop (j + 1))) :
    mergeTakeRight.Runs lim σ (Taken μ a b dst l r (i + j + 1)) := by
  obtain ⟨μ', out, rfl, hi, -, same, hlen, seg, hout⟩ := h
  light_facts C
  have hread : μ' (b + j) = r[j] := (same _ (by omega)).trans (C.segR.get hj)
  have haddr : ((dst : ℤ) + i + j).toNat = dst + out.length := by omega
  refine ⟨by light_side [mergeTakeRight], i, j + 1, by omega,
    Function.update μ' (dst + out.length) r[j], out ++ [r[j]], ?_, hi, hj,
    same.update ⟨by omega, by omega⟩ _,
    by simp only [List.length_append, List.length_singleton]; omega,
    seg.snoc _, by rw [← hout, hm]; simp⟩
  simp [mergeTakeRight, update_frame_setLocal, haddr, hread]

/-- The time of merge, for n = na + nb numbers. -/
@[simp] def _root_.Light.mergeTime (n : ℕ) : ℕ := 40 * n + 12

/-- **merge(a, na, b, nb, dst)** writes `List.merge` of the two lists to dst and changes nothing
else. -/
theorem _root_.Light.merge_meets {p : ℕ} (hp : P[p]? = some mergeBody)
    (C : Pre lim μ a b dst l r) :
    Meets lim P p d [a, l.length, b, r.length, dst] μ (mergeTime (l.length + r.length)) fun _ μ' =>
      Seg μ' dst (l.merge r) ∧ SameOutside μ μ' dst (l.length + r.length) := by
  light_facts C
  refine .of_body hp ?_
  unfold mergeTime
  -- i := 0; j := 0
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- while i + j < na + nb
  refine Ends.whileBlock (Taken μ a b dst l r) (l.length + r.length) ?start ?round ?done
    (by simp [mergeTakeLeft, mergeTakeRight]; omega)
  case start =>
    exact ⟨0, 0, rfl, μ, [], rfl, Nat.zero_le _, Nat.zero_le _, .refl, rfl, Seg.nil, by simp⟩
  case done =>
    rintro _ ⟨i, j, hij, μ', out, rfl, hi, hj, same, hlen, seg, hout⟩
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)] at hout
    exact ⟨by light_side, by simp; omega, by simpa [← hout] using seg, same⟩
  case round =>
    rintro _ σ ht ⟨i, j, rfl, hI⟩
    have left := takeLeft C hI
    have right := takeRight C hI
    obtain ⟨μ', out, rfl, hi, hj, same, -⟩ := hI
    refine ⟨by light_side, by simp; omega, ?_⟩
    -- The next output is the head of the first list unless the head of the second list is smaller.
    by_cases c1 : i < l.length
    · refine .ite_pos ?_
      by_cases c2 : j < r.length
      · have hreadL : μ' (a + i) = l[i] := (same _ (by omega)).trans (C.segL.get c1)
        have hreadR : μ' (b + j) = r[j] := (same _ (by omega)).trans (C.segR.get c2)
        refine .ite_pos ?_
        by_cases c3 : r[j] < l[i]
        · exact .ite_pos (right c2 (step_right c1 c2 c3)) (by simpa [hreadL, hreadR] using c3)
        · exact .ite_neg (left c1 (step_left c1 c2 (not_lt.1 c3)))
            (by simpa [hreadL, hreadR] using c3)
      · exact .ite_neg (left c1 (step_left_end c1 (by omega)))
    · exact .ite_neg (right (by omega) (step_right_end (by omega) (by omega)))

end Merge

end Light

end
end

section

@[expose] public section


/-!
# RAM proof library, part 1: frames and cheap side conditions (`ModLibRamFrame`, tag RAMKIT)

Shared by the RAM-proof families (Light DSL).  Everything here is generic: no stage, layout or
knob value appears.

* **Cheap side lemmas** for the side goals that per-file macros used to send to `omega`:
  register disequalities `b + i ≠ b + j` on literal offsets (closed by `decide` on the literals),
  `((a : ℤ) + k).toNat = a + k`, word-bound chains `x ≤ WB → WB ≤ word`, region bounds via `Fits`.
* **`ram_disch`**: a discharger that tries those lemmas first and calls `omega` only as the last
  resort.
* **Offset-table locals** `updOff loc b ps`: the locals `loc`, overwritten at `b + i` by `z` for each
  entry `(i, z)` of `ps` (newest first).  `updOff loc b ((i, z) :: ps)` is *definitionally*
  `Function.update (updOff loc b ps) (b + i) z`, so the vendored rules (`Ends.setValThen`,
  `Ends.callThen`) apply unchanged.  A read `updOff loc b ps (b + j)` is rewritten once
  (`updOff_off`) to `offGet ps j (loc (b + j))`, and `offGet` on literal keys is evaluated by the
  dsimproc `reduceOffGet` (no proof term).  A read below the base, `y < b`, is `updOff_lt`.
  This replaces the O(k) `Function.update_of_ne` peel with one `omega` per peeled update.
* **Memory frames** `Below a μ μ'` (cells below `a` unchanged), with `refl`/`trans`/`mono`/`write`.
-/

namespace RamLib

open Light

/-! ## Cheap arithmetic side lemmas (ℕ, literal offsets) -/

theorem off_ne {b i j : ℕ} (h : i ≠ j) : b + i ≠ b + j := fun e => h (Nat.add_left_cancel e)
theorem base_ne_off {b j : ℕ} (h : j ≠ 0) : b ≠ b + j := fun e =>
  h (Nat.add_left_cancel (e.symm.trans (Nat.add_zero b).symm))
theorem off_ne_base {b j : ℕ} (h : j ≠ 0) : b + j ≠ b := fun e => base_ne_off h e.symm
/-- `16 < 18 + m`: a literal below a literal-plus-anything. -/
theorem lt_add_of_lt {y c : ℕ} (m : ℕ) (h : y < c) : y < c + m := Nat.lt_of_lt_of_le h (Nat.le_add_right c m)
/-- `16 < 18 + m + 5`. -/
theorem lt_add_add_of_lt {y c : ℕ} (m j : ℕ) (h : y < c) : y < c + m + j :=
  Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right c m) (Nat.le_add_right _ j))
/-- `17 + m < 18 + m`. -/
theorem add_lt_add_of_lt {i j : ℕ} (m : ℕ) (h : i < j) : i + m < j + m := Nat.add_lt_add_right h m
theorem ne_of_lt' {a b : ℕ} (h : a < b) : a ≠ b := Nat.ne_of_lt h
theorem ne_of_gt' {a b : ℕ} (h : b < a) : a ≠ b := Nat.ne_of_gt h
/-- `(17 + m) ≠ 18 + m + j`. -/
theorem add_ne_add_add {i c m j : ℕ} (h : i < c) : i + m ≠ c + m + j :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right h m) (Nat.le_add_right _ j))
/-- `y ≠ b + j` from `y < b` (a low local against an offset local). -/
theorem ne_off_of_lt {y b : ℕ} (j : ℕ) (h : y < b) : y ≠ b + j :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right b j))

/-- The address of `(a : ℤ) + k` for a literal `k`.  (The vendored simp lemma covers `↑a + ↑b`.) -/
theorem toNat_add_ofNat (a n : ℕ) [n.AtLeastTwo] :
    ((a : ℤ) + (no_index (OfNat.ofNat n : ℤ))).toNat = a + OfNat.ofNat n := by
  rw [show (OfNat.ofNat n : ℤ) = ((OfNat.ofNat n : ℕ) : ℤ) from rfl, ← Nat.cast_add, Int.toNat_natCast]
theorem toNat_add_one (a : ℕ) : ((a : ℤ) + 1).toNat = a + 1 := by
  rw [← Nat.cast_one, ← Nat.cast_add, Int.toNat_natCast]

/-! ## Word-bound chains -/


/-! ## Regions -/

/-- `n` cells from `base` fit below `space`. -/
structure Fits (base n space : ℕ) : Prop where
  le : base + n ≤ space




/-! ## Offset-table locals -/

/-- The locals `loc`, overwritten at `b + i` by `z` for each `(i, z)` in `ps`, newest first. -/
def updOff (loc : ℕ → ℤ) (b : ℕ) : List (ℕ × ℤ) → ℕ → ℤ
  | [] => loc
  | (i, z) :: ps => Function.update (updOff loc b ps) (b + i) z

/-- The newest entry for key `j`, or `d`. -/
def offGet : List (ℕ × ℤ) → ℕ → ℤ → ℤ
  | [], _, d => d
  | (i, z) :: ps, j, d => if j = i then z else offGet ps j d

@[simp] theorem updOff_nil (loc : ℕ → ℤ) (b : ℕ) : updOff loc b [] = loc := rfl

theorem updOff_cons (loc : ℕ → ℤ) (b i : ℕ) (z : ℤ) (ps : List (ℕ × ℤ)) :
    updOff loc b ((i, z) :: ps) = Function.update (updOff loc b ps) (b + i) z := rfl

/-- A read at a literal offset from the base: one rewrite, then `offGet` on literals. -/
theorem updOff_off (loc : ℕ → ℤ) (b : ℕ) : ∀ (ps : List (ℕ × ℤ)) (j : ℕ),
    updOff loc b ps (b + j) = offGet ps j (loc (b + j))
  | [], _ => rfl
  | (i, z) :: ps, j => by
    rw [updOff_cons, offGet]
    by_cases h : j = i
    · subst h; rw [Function.update_self, if_pos rfl]
    · rw [Function.update_of_ne (off_ne h), if_neg h, updOff_off loc b ps j]

/-- A read at the base itself (offset `0`). -/
theorem updOff_base (loc : ℕ → ℤ) (b : ℕ) (ps : List (ℕ × ℤ)) :
    updOff loc b ps b = offGet ps 0 (loc b) := updOff_off loc b ps 0

/-- A read below the base sees the original locals. -/
theorem updOff_lt {loc : ℕ → ℤ} {b y : ℕ} (h : y < b) : ∀ ps : List (ℕ × ℤ), updOff loc b ps y = loc y
  | [] => rfl
  | (_, _) :: ps => by
    rw [updOff_cons, Function.update_of_ne (ne_off_of_lt _ h), updOff_lt h ps]


open Lean Meta in
/-- Evaluates `offGet ps j d` when `j` and the keys of the literal list `ps` are numerals.  The
result is definitionally equal (the `if` on two numerals reduces), so no proof term is built. -/
dsimproc_decl reduceOffGet (offGet _ _ _) := fun e => do
  let_expr offGet ps j d := e | return .continue
  let some jn ← getNatValue? j | return .continue
  let mut ps ← instantiateMVars ps
  repeat
    match_expr ps with
    | List.cons _ hd tl =>
      let_expr Prod.mk _ _ i z := hd | return .continue
      let some iN ← getNatValue? i | return .continue
      if iN == jn then return .done z
      ps := tl
    | List.nil _ => return .done d
    | _ => return .continue
  return .continue

/-- Reads of offset-table locals: `simp only [ram_loc_simps]` style set. -/
macro "ram_loc" : tactic => `(tactic| simp only [RamLib.updOff_off, RamLib.updOff_base, RamLib.reduceOffGet])

/-! ## The discharger -/

/-- Tries the cheap side lemmas (literal offsets, low locals, toNat), then `assumption`, and only
then `omega`. -/
macro "ram_disch" : tactic => `(tactic| first
  | exact RamLib.off_ne (by decide)
  | exact RamLib.base_ne_off (by decide)
  | exact RamLib.off_ne_base (by decide)
  | exact RamLib.ne_of_lt' (RamLib.lt_add_of_lt _ (by decide))
  | exact RamLib.ne_of_gt' (RamLib.lt_add_of_lt _ (by decide))
  | exact RamLib.ne_of_lt' (RamLib.lt_add_add_of_lt _ _ (by decide))
  | exact RamLib.ne_of_gt' (RamLib.lt_add_add_of_lt _ _ (by decide))
  | exact RamLib.add_ne_add_add (by decide)
  | exact (RamLib.add_ne_add_add (by decide)).symm
  | exact RamLib.lt_add_of_lt _ (by decide)
  | exact RamLib.lt_add_add_of_lt _ _ (by decide)
  | exact RamLib.add_lt_add_of_lt _ (by decide)
  | decide
  | assumption
  | omega)

/-! ## Facts hidden from `omega`

`omega` collects every hypothesis that is a linear fact (`=`, `≤`, `<`, `∧`, `∨`, `¬`, `↔` over `ℕ`/`ℤ`),
and its proof term grows with each one.  Register equalities such as `loc0 3 = PA` are only ever
used by `simp`/`rw`; wrapping them in `Hidden` keeps them out of every `omega` call. -/

/-- A proposition `omega` does not look into. -/
structure Hidden (p : Prop) : Prop where
  get : p

/-- `ram_hide h₁ … hₙ`: replace each hypothesis `hᵢ : p` by `hᵢ : Hidden p` (use it as `hᵢ.get`). -/
macro "ram_hide" hs:(ppSpace colGt ident)+ : tactic => do
  let mut tac ← `(tactic| skip)
  for h in hs do
    tac ← `(tactic| ($tac; replace $h:ident := RamLib.Hidden.mk $h))
  return tac

/-- A disequality side goal (e.g. of `Function.update_of_ne`): literal `decide` first, then
`ram_disch` (offset lemmas, then `omega` as the last resort). -/
macro "ram_ne" : tactic => `(tactic| first | decide | ram_disch)

end RamLib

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
# RAM proof library: flat rows and CSR memory (`ModLibCsrMem`, tag LIBMEM)

Shared by every family that reads tables, flat lists of blocks or CSR arrays out of the memory
`μ : ℕ → ℤ` of the Light DSL.  Nothing here mentions a stage, a layout or a knob.

The vendored tree already has the basic list facts, and they are the canonical names:
`List.sum_map_range` (`((List.range n).map f).sum = ∑ i ∈ range n, f i`, by `rfl`),
`List.getD_map_range`, `List.getD_append_add`, `List.getD_flatMap_range_sum`,
`List.getD_flatMap_range` (blocks of one width), `Light.Seg`/`seg_append`/`Seg.keep`/`Seg.update_*`.
This file adds what the RAM families re-prove on top of them:

* **Sums.** Variants of `List.sum_map_range`: a guarded sum (`lsum_ite_lt`), `List.range'`, a
  filtered range.
* **Offsets.** `flatOff len i = Σ_{j<i} len j`, the start of block `i` of a flat list of blocks:
  `succ`, monotonicity, strict bounds, constant width.
* **Flat lists of blocks.** `getElem?`/`getD` of `(List.range n).flatMap g` at `flatOff _ β + r`
  (any widths), the general `l.flatMap f` at `((l.take i).map _).sum + m`, locating an index, and the
  `β * w + e` / `w * β + e` forms for one width.
* **`RowsAt μ base w rows A`.** A row-major table: cell `(i, j)` at `base + i * w + j`.  Read, write
  (in and out), slice (a row is a `Seg`, the table is a `Seg` of the flattened rows), frame
  preservation (`SameOn`, RAMKIT's `Below`), address bounds (`Fits`), and word bounds.
* **`CsrAt μ OFF VAL n off val`.** Offsets `off 0 ≤ … ≤ off n` at `OFF`, values at `VAL`: bucket
  reads, a bucket as a `Seg`, frames, and the construction from a list of buckets.
-/

namespace RamLib

open Light Finset

variable {α : Type*}

/-! ## Sums over `List.range` -/


/-- A sum over `t < m` of the terms with `t < τ`. -/
theorem lsum_ite_lt {M : Type*} [AddCommMonoid M] (c : ℕ → M) (τ : ℕ) : ∀ m : ℕ,
    ((List.range m).map fun t => if t < τ then c t else 0).sum = ∑ t ∈ range (min τ m), c t
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, lsum_ite_lt c τ m]
    by_cases h : m < τ
    · rw [show min τ (m + 1) = m + 1 by omega, Finset.sum_range_succ, show min τ m = m by omega]
      simp [h]
    · rw [show min τ (m + 1) = min τ m by omega]
      simp [h]



/-! ## Offsets of a flat list of blocks -/

/-- The start of block `i` when block `j` has length `len j`. -/
def flatOff (len : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, len j

@[simp] theorem flatOff_zero (len : ℕ → ℕ) : flatOff len 0 = 0 := rfl
theorem flatOff_succ (len : ℕ → ℕ) (i : ℕ) : flatOff len (i + 1) = flatOff len i + len i :=
  Finset.sum_range_succ _ _
theorem flatOff_const (w i : ℕ) : flatOff (fun _ => w) i = i * w := by simp [flatOff]
theorem flatOff_congr {len len' : ℕ → ℕ} {i : ℕ} (h : ∀ j < i, len j = len' j) :
    flatOff len i = flatOff len' i := Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.1 hj)

/-! ## Flat lists of blocks -/

section Flat
variable (g : ℕ → List α)

theorem length_flatMap_range_off (n : ℕ) :
    ((List.range n).flatMap g).length = flatOff (fun i => (g i).length) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, flatOff_succ]; simp

theorem getElem?_flatMap_range {n β r : ℕ} (hβ : β < n) (hr : r < (g β).length) :
    ((List.range n).flatMap g)[flatOff (fun i => (g i).length) β + r]? = (g β)[r]? := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hβ
  rw [show β + c + 1 = β + (c + 1) by omega, List.range_add, List.flatMap_append,
    List.getElem?_append_right (by rw [length_flatMap_range_off]; omega), length_flatMap_range_off,
    Nat.add_sub_cancel_left, List.range_succ_eq_map, List.map_cons, List.flatMap_cons]
  simp only [Nat.add_zero, List.getElem?_append_left hr]

theorem getD_flatMap_range_off {n β r : ℕ} (hβ : β < n) (hr : r < (g β).length) (d : α) :
    ((List.range n).flatMap g).getD (flatOff (fun i => (g i).length) β + r) d = (g β).getD r d := by
  simp only [List.getD_eq_getElem?_getD, getElem?_flatMap_range g hβ hr]

/-- Blocks of one width `w`, row index first. -/
theorem getElem?_flatMap_range_mul {n w β e : ℕ} (hw : ∀ i < n, (g i).length = w) (hβ : β < n)
    (he : e < w) : ((List.range n).flatMap g)[β * w + e]? = (g β)[e]? := by
  have := getElem?_flatMap_range g hβ (by rw [hw β hβ]; exact he)
  rwa [flatOff_congr (len' := fun _ => w) fun j hj => hw j (hj.trans hβ), flatOff_const] at this

/-- Blocks of one width `w`, width first. -/
theorem getElem?_flatMap_range_mul' {n w β e : ℕ} (hw : ∀ i < n, (g i).length = w) (hβ : β < n)
    (he : e < w) : ((List.range n).flatMap g)[w * β + e]? = (g β)[e]? := by
  rw [Nat.mul_comm]; exact getElem?_flatMap_range_mul g hw hβ he

/-- Every index of a flat list is `flatOff β + r` for one block `β` and `r` inside it. -/
theorem flatMap_range_locate {n k : ℕ} (hk : k < ((List.range n).flatMap g).length) :
    ∃ β < n, ∃ r < (g β).length, k = flatOff (fun i => (g i).length) β + r := by
  induction n with
  | zero => simp at hk
  | succ n ih =>
    by_cases h : k < flatOff (fun i => (g i).length) n
    · obtain ⟨β, hβ, r, hr, e⟩ := ih (by rw [length_flatMap_range_off]; exact h)
      exact ⟨β, by omega, r, hr, e⟩
    · rw [length_flatMap_range_off, flatOff_succ] at hk
      exact ⟨n, by omega, k - flatOff (fun i => (g i).length) n, by omega, by omega⟩

end Flat

/-- A general list of blocks: entry `m` of block `i` stands after the blocks before `i`. -/
theorem getElem?_flatMap_take {β : Type*} (l : List α) (f : α → List β) :
    ∀ (i : ℕ) (hi : i < l.length) (m : ℕ) (_ : m < (f l[i]).length),
      (l.flatMap f)[((l.take i).map fun a => (f a).length).sum + m]? = (f l[i])[m]? := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a t ih =>
    intro i hi m hm
    cases i with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatMap_cons,
        List.getElem_cons_zero] at hm ⊢
      rw [List.getElem?_append_left hm]
    | succ i =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
        List.getElem_cons_succ] at hm ⊢
      rw [Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact ih i (by simpa using hi) m hm

/-! ## Appended argument lists and locals -/



/-! ## Row-major tables in memory -/

/-- `rows` rows of width `w` from `base`: cell `(i, j)` is at `base + i * w + j` and holds `A i j`. -/
def RowsAt (μ : ℕ → ℤ) (base w rows : ℕ) (A : ℕ → ℕ → ℤ) : Prop :=
  ∀ i < rows, ∀ j < w, μ (base + i * w + j) = A i j

section Rows
variable {μ μ' : ℕ → ℤ} {base w rows i j : ℕ} {A : ℕ → ℕ → ℤ}












theorem RowsAt.abs_le {U : ℤ} (h : RowsAt μ base w rows A) (hA : ∀ i < rows, ∀ j < w, |A i j| ≤ U)
    (hi : i < rows) (hj : j < w) : |μ (base + i * w + j)| ≤ U := by
  rw [h i hi j hj]; exact hA i hi j hj


end Rows

/-! ## CSR arrays: offsets and buckets -/

/-- Offsets `off 0 ≤ … ≤ off n` at `OFF`, the values `val p`, `p < off n`, at `VAL`; bucket `v` is
`val (off v) … val (off (v + 1) - 1)`. -/
structure CsrAt (μ : ℕ → ℤ) (OFF VAL n : ℕ) (off : ℕ → ℕ) (val : ℕ → ℤ) : Prop where
  off_mem : ∀ v ≤ n, μ (OFF + v) = (off v : ℤ)
  off_mono : ∀ v < n, off v ≤ off (v + 1)
  val_mem : ∀ p < off n, μ (VAL + p) = val p

section Csr
variable {μ μ' : ℕ → ℤ} {OFF VAL n : ℕ} {off : ℕ → ℕ} {val : ℕ → ℤ} {v p : ℕ}








/-- The offsets of a list of buckets `B 0, …, B (n - 1)`. -/
abbrev csrOff (B : ℕ → List ℤ) : ℕ → ℕ := flatOff fun v => (B v).length




end Csr

end RamLib

end
end

section

@[expose] public section


/-!
# RAM proof library, part 3: layout records (`ModLibRamLay`, tag RAMKIT)

A stage's memory layout is a sequence of region boundaries
`TUP ≤ LAY ≤ O ≤ H ≤ EDG ≤ PARB ≤ … ≤ space`.  The RAM proofs re-derive individual comparisons
between them with `omega` over the whole context (5.3 MB of omega export in `sr2lakat4b_pro_core`,
"linear bound" class; 5.2 MB in `sr2lake8_body_meets`).

* `Chain l` — the list of boundaries `l` is ascending.  Proved **once** per proof (one `omega`
  per link, over only the link's facts).  Any comparison `l[i] ≤ l[j]` (`i ≤ j` literals) is then
  `Chain.le h i j` with `decide` side goals; strict versions and frame bounds
  (`a < l[i] → a < l[j]`) follow without arithmetic.
* `Chain.below` — a memory frame `Below l[j] μ μ'` weakens to `Below l[i] μ μ'`.

Adapter-first use (statement unchanged): inside an existing proof,
```
have hc : RamLib.Chain [TUP, LAY, O, H, EDG, PARB, A0, PBp, lim.space] := by ram_chain
have hLO : LAY ≤ PARB := hc.le 1 5
```
`ram_chain` splits the chain into its links and closes each with `ram_link` (`le_refl`,
`Nat.le_add_right`, the `Fits` facts in context, then `omega`).
-/

namespace RamLib

/-- The list is ascending (each element ≤ the next). -/
def Chain : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => a ≤ b ∧ Chain (b :: l)

theorem Chain.cons {a b : ℕ} {l : List ℕ} (h : a ≤ b) (hl : Chain (b :: l)) : Chain (a :: b :: l) :=
  ⟨h, hl⟩

theorem Chain.tail : ∀ {a : ℕ} {l : List ℕ}, Chain (a :: l) → Chain l
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

theorem Chain.head_le : ∀ {a : ℕ} {l : List ℕ} (_ : Chain (a :: l)) (j : ℕ) (hj : j < l.length),
    a ≤ l[j]
  | _, b :: _, h, 0, _ => h.1
  | _, b :: l, h, j + 1, hj => Nat.le_trans h.1 (Chain.head_le h.2 j (by simpa using hj))

/-- `l[i] ≤ l[j]` for `i ≤ j`. -/
theorem Chain.le_get : ∀ {l : List ℕ} (_ : Chain l) (i j : ℕ) (hij : i ≤ j) (hj : j < l.length),
    l[i]'(Nat.lt_of_le_of_lt hij hj) ≤ l[j]
  | _ :: _, _, 0, 0, _, _ => le_rfl
  | _ :: l, h, 0, j + 1, _, hj => Chain.head_le h j (by simpa using hj)
  | _ :: _, h, i + 1, j + 1, hij, hj =>
    Chain.le_get (Chain.tail h) i j (Nat.le_of_succ_le_succ hij) (by simpa using hj)

/-- `l[i] ≤ l[j]` with literal indices: the side conditions are `decide`d and the elements are
read off the literal list by definitional unfolding. -/
theorem Chain.le {l : List ℕ} (h : Chain l) (i j : ℕ) (hij : i ≤ j := by decide)
    (hj : j < l.length := by simp) :
    l.getD i 0 ≤ l.getD j 0 := by
  have hi : i < l.length := Nat.lt_of_le_of_lt hij hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj]
  exact h.le_get i j hij hj

/-- Frame bound through the chain: `a < l[i] → a < l[j]`. -/
theorem Chain.lt_of_lt {l : List ℕ} (h : Chain l) {a : ℕ} (i j : ℕ) (ha : a < l.getD i 0)
    (hij : i ≤ j := by decide) (hj : j < l.length := by simp) : a < l.getD j 0 :=
  Nat.lt_of_lt_of_le ha (h.le i j hij hj)


/-- One link `a ≤ b` of a layout chain: cheap closers first, `omega` last. -/
macro "ram_link" : tactic => `(tactic| first
  | exact le_rfl
  | exact Nat.le_add_right _ _
  | exact Nat.le_succ _
  | (rw [← ‹_ = _›]; exact Nat.le_add_right _ _)
  | assumption
  | omega)

/-- Proves `Chain [a₀, …, aₙ]` link by link. -/
macro "ram_chain" : tactic => `(tactic|
  (repeat' (first | exact trivial | refine RamLib.Chain.cons ?_ ?_)) <;> ram_link)

end RamLib

end
end

section

@[expose] public section


/-!
# RAM proof library, part 2: block stepping with an additive time (`ModLibRamStep`, tag RAMKIT)

The vendored rules give the rest of a program `T - (cost)` steps, so the `k`-th step of a
straight-line block must show `cost_k ≤ T - cost_1 - … - cost_{k-1}`: `k` nested truncated
subtractions, one `omega` each (51.6% of the omega export bytes of `sr2lakat4b_pro_core`).

Here the rules run the other way: the step lemmas *produce* the time, `cost + T`, where `T` is
the time of the rest of the block and is left as a metavariable for the next step to fill in.
After the last statement the accumulated time is a subtraction-free sum, and **one** inequality
`Σ cost ≤ T₀` is proved at the end (`ram_start` leaves it as the last goal).

Locals are the offset table `updOff loc b ps` of `ModLibRamFrame`: an assignment or call to
`b + i` pushes `(i, value)`.

Tactics:
* `ram_start b` — turns `Ends … ⟨loc, μ⟩ T₀ Q` into `Ends … ⟨updOff loc b [], μ⟩ ?T Q` plus the final
  goal `?T ≤ T₀`.
* `ram_set z using h₁, …` — `x := e ; rest` with `x = b + i` or `x = b`; the `Gives` side goal goes
  to `ram_side [h₁, …]`.
* `ram_set_by z (proof)` — the same with an explicit `Gives` proof.
* `ram_call fact hd using h₁, …` — `x := p(args) ; rest`; the argument side goal goes to `ram_side`;
  leaves `∀ r μ', R r μ' → …`.
* `ram_side [h₁, …]` — `simp` with offset-table reads, discharger `ram_disch_lite` (no omega), then
  `omega` on what is left.
All stepping tactics run `apply` under `approxDefEq`, so that the time metavariable created outside
an `intro` can be assigned from inside it.
-/

namespace RamLib

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

section steps

variable {loc μ : ℕ → ℤ} {b : ℕ} {ps : List (ℕ × ℤ)} {e : Expr} {s : Stmt} {T : ℕ}
  {Q : State → Prop}

/-- Start a block: the locals become an empty offset table at `b`, and the time an accumulator. -/
theorem Ends.ramStart (b : ℕ) {T T' : ℕ} (h : Ends lim P d s ⟨updOff loc b [], μ⟩ T Q)
    (hT : T ≤ T') : Ends lim P d s ⟨loc, μ⟩ T' Q :=
  h.mono hT (fun _ h => h)

/-- `b + i := e ; s`. -/
theorem Ends.offSet (i : ℕ) (z : ℤ) (he : e.Gives lim ⟨updOff loc b ps, μ⟩ z)
    (h : Ends lim P d s ⟨updOff loc b ((i, z) :: ps), μ⟩ T Q) :
    Ends lim P d (.set (b + i) e ;; s) ⟨updOff loc b ps, μ⟩ (e.cost + 1 + T) Q :=
  Ends.setValThen z (by rw [Nat.add_sub_cancel_left]; exact h) he (Nat.le_add_right _ _)

/-- `b := e ; s` (offset `0`). -/
theorem Ends.offSet0 (z : ℤ) (he : e.Gives lim ⟨updOff loc b ps, μ⟩ z)
    (h : Ends lim P d s ⟨updOff loc b ((0, z) :: ps), μ⟩ T Q) :
    Ends lim P d (.set b e ;; s) ⟨updOff loc b ps, μ⟩ (e.cost + 1 + T) Q :=
  Ends.offSet (b := b) 0 z he h

/-- `b + i := e` at the end of a block. -/
theorem Ends.offSetLast (i : ℕ) (z : ℤ) (he : e.Gives lim ⟨updOff loc b ps, μ⟩ z)
    (h : Q ⟨updOff loc b ((i, z) :: ps), μ⟩) :
    Ends lim P d (.set (b + i) e) ⟨updOff loc b ps, μ⟩ (e.cost + 1) Q :=
  Ends.setVal z h he le_rfl

/-- `x := e` at the end of a block, for any local `x` (e.g. the result local `0`). -/
theorem Ends.offSetAnyLast (x : ℕ) (z : ℤ) (he : e.Gives lim ⟨updOff loc b ps, μ⟩ z)
    (h : Q ⟨Function.update (updOff loc b ps) x z, μ⟩) :
    Ends lim P d (.set x e) ⟨updOff loc b ps, μ⟩ (e.cost + 1) Q :=
  Ends.setVal z h he le_rfl

/-- `b + i := p(args) ; s`. -/
theorem Ends.offCall {p : ℕ} {args : List Expr} {vals : List ℤ} {T' : ℕ}
    {R : ℤ → (ℕ → ℤ) → Prop} (i : ℕ) (hp : Meets lim P p (d + 1) vals μ T' R) (hd : d < lim.depth)
    (ha : (∀ e ∈ args, e.Safe lim ⟨updOff loc b ps, μ⟩) ∧
      args.map (·.val ⟨updOff loc b ps, μ⟩) = vals)
    (h : ∀ r μ', R r μ' → Ends lim P d s ⟨updOff loc b ((i, r) :: ps), μ'⟩ T Q) :
    Ends lim P d (.call p args (b + i) ;; s) ⟨updOff loc b ps, μ⟩
      ((args.map Expr.cost).sum + 2 + T' + T) Q :=
  Ends.callThen hp (fun r μ' hR => by rw [Nat.add_sub_cancel_left]; exact h r μ' hR) ha hd
    (Nat.le_add_right _ _)


/-- `mem[a] := e ; s`, where `a` gives the address `c < space` and `e` gives `z`. -/
theorem Ends.offStore {a : Expr} (c : ℕ) (z : ℤ) (ha : a.Gives lim ⟨updOff loc b ps, μ⟩ (c : ℤ))
    (he : e.Gives lim ⟨updOff loc b ps, μ⟩ z) (hc : c < lim.space)
    (h : Ends lim P d s ⟨updOff loc b ps, Function.update μ c z⟩ T Q) :
    Ends lim P d (.store a e ;; s) ⟨updOff loc b ps, μ⟩ (a.cost + e.cost + 1 + T) Q := by
  refine Ends.storeThen ?_ ⟨ha.1, he.1, ?_⟩ (Nat.le_add_right _ _)
  · rw [ha.2, he.2, Int.toNat_natCast, Nat.add_sub_cancel_left]; exact h
  · rw [ha.2]; exact ⟨Int.natCast_nonneg c, by exact_mod_cast hc⟩

/-- A piece with a known result, then the rest (`Ends.pieceThen` with an additive time). -/
theorem Ends.offPiece {σ : State} {s₁ : Stmt} {T₁ : ℕ} {R : State → Prop}
    (h₁ : Ends lim P d s₁ σ T₁ R) (h : ∀ σ', R σ' → Ends lim P d s σ' T Q) :
    Ends lim P d (s₁ ;; s) σ (T₁ + T) Q :=
  Ends.pieceThen h₁ (fun σ' hR => by rw [Nat.add_sub_cancel_left]; exact h σ' hR)
    (Nat.le_add_right _ _)

end steps

/-! ## List-frame locals (literal indices), additive time

The vendored `Ends.setToThen` / `Ends.callToThen` / `Ends.storeToThen` (used by `light_set`,
`light_call`, `light_store`) give the rest `T - cost` steps.  These variants produce `cost + T`
instead, so a block of list-frame statements ends with one `ram_time`. -/

section lists

variable {l : List ℤ} {μ : ℕ → ℤ} {e : Expr} {s : Stmt} {T : ℕ} {Q : State → Prop}

/-- Start a list-frame block: only the time becomes an accumulator. -/
theorem Ends.ramStartList {σ : State} {T T' : ℕ} (h : Ends lim P d s σ T Q) (hT : T ≤ T') :
    Ends lim P d s σ T' Q := h.mono hT (fun _ h => h)

theorem Ends.listSet {x : ℕ} (z : ℤ) (he : e.Gives lim ⟨frame l, μ⟩ z)
    (h : Ends lim P d s ⟨frame (setLocal l x z), μ⟩ T Q) :
    Ends lim P d (.set x e ;; s) ⟨frame l, μ⟩ (e.cost + 1 + T) Q :=
  Ends.setToThen z (by rw [Nat.add_sub_cancel_left]; exact h) he (Nat.le_add_right _ _)

theorem Ends.listSetLast {x : ℕ} (z : ℤ) (he : e.Gives lim ⟨frame l, μ⟩ z)
    (h : Q ⟨frame (setLocal l x z), μ⟩) :
    Ends lim P d (.set x e) ⟨frame l, μ⟩ (e.cost + 1) Q :=
  Ends.setTo z h he le_rfl

theorem Ends.listCall {p x : ℕ} {args : List Expr} {vals : List ℤ} {T' : ℕ}
    {R : ℤ → (ℕ → ℤ) → Prop} (hp : Meets lim P p (d + 1) vals μ T' R) (hd : d < lim.depth)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, μ⟩) ∧ args.map (·.val ⟨frame l, μ⟩) = vals)
    (h : ∀ r μ', R r μ' → Ends lim P d s ⟨frame (setLocal l x r), μ'⟩ T Q) :
    Ends lim P d (.call p args x ;; s) ⟨frame l, μ⟩ ((args.map Expr.cost).sum + 2 + T' + T) Q :=
  Ends.callToThen hp (fun r μ' hR => by rw [Nat.add_sub_cancel_left]; exact h r μ' hR) ha hd
    (Nat.le_add_right _ _)

theorem Ends.listStore {a : Expr} (c : ℕ) (z : ℤ)
    (he : a.Gives lim ⟨frame l, μ⟩ (c : ℤ) ∧ e.Gives lim ⟨frame l, μ⟩ z ∧ c < lim.space)
    (h : Ends lim P d s ⟨frame l, Function.update μ c z⟩ T Q) :
    Ends lim P d (.store a e ;; s) ⟨frame l, μ⟩ (a.cost + e.cost + 1 + T) Q :=
  Ends.storeToThen c z (by rw [Nat.add_sub_cancel_left]; exact h) he (Nat.le_add_right _ _)

/-- `x := p(args)` at the end of a list-frame block. -/
theorem Ends.listCallLast {p x : ℕ} {args : List Expr} {vals : List ℤ} {T' : ℕ}
    {R : ℤ → (ℕ → ℤ) → Prop} (hp : Meets lim P p (d + 1) vals μ T' R) (hd : d < lim.depth)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, μ⟩) ∧ args.map (·.val ⟨frame l, μ⟩) = vals)
    (h : ∀ r μ', R r μ' → Q ⟨frame (setLocal l x r), μ'⟩) :
    Ends lim P d (.call p args x) ⟨frame l, μ⟩ ((args.map Expr.cost).sum + 2 + T') Q :=
  Ends.callTo hp h ha hd le_rfl

/-- `mem[a] := e` at the end of a list-frame block. -/
theorem Ends.listStoreLast {a : Expr} (c : ℕ) (z : ℤ)
    (he : a.Gives lim ⟨frame l, μ⟩ (c : ℤ) ∧ e.Gives lim ⟨frame l, μ⟩ z ∧ c < lim.space)
    (h : Q ⟨frame l, Function.update μ c z⟩) :
    Ends lim P d (.store a e) ⟨frame l, μ⟩ (a.cost + e.cost + 1) Q :=
  Ends.storeTo c z h he le_rfl

end lists

/-! ## Plain `Function.update` locals, additive time

The same three rules as the vendored `setValThen` / `callThen` / `storeThen`, for arbitrary
locals `loc`, but the rest gets `T` and the statement costs `cost + T`. -/

section plain

variable {loc μ : ℕ → ℤ} {e : Expr} {s : Stmt} {T : ℕ} {Q : State → Prop}

theorem Ends.setAdd {x : ℕ} (z : ℤ) (he : e.Gives lim ⟨loc, μ⟩ z)
    (h : Ends lim P d s ⟨Function.update loc x z, μ⟩ T Q) :
    Ends lim P d (.set x e ;; s) ⟨loc, μ⟩ (e.cost + 1 + T) Q :=
  Ends.setValThen z (by rw [Nat.add_sub_cancel_left]; exact h) he (Nat.le_add_right _ _)

theorem Ends.callAdd {p x : ℕ} {args : List Expr} {vals : List ℤ} {T' : ℕ}
    {R : ℤ → (ℕ → ℤ) → Prop} (hp : Meets lim P p (d + 1) vals μ T' R) (hd : d < lim.depth)
    (ha : (∀ e ∈ args, e.Safe lim ⟨loc, μ⟩) ∧ args.map (·.val ⟨loc, μ⟩) = vals)
    (h : ∀ r μ', R r μ' → Ends lim P d s ⟨Function.update loc x r, μ'⟩ T Q) :
    Ends lim P d (.call p args x ;; s) ⟨loc, μ⟩ ((args.map Expr.cost).sum + 2 + T' + T) Q :=
  Ends.callThen hp (fun r μ' hR => by rw [Nat.add_sub_cancel_left]; exact h r μ' hR) ha hd
    (Nat.le_add_right _ _)


end plain

/-- `a ≠ b + i` for `a` outside the window `[b, b + n)` and a literal `i < n`. -/
theorem ne_off_of_out {a b n i : ℕ} (ha : a < b ∨ b + n ≤ a) (hi : i < n) : a ≠ b + i := by
  rcases ha with ha | ha
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _))
  · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) ha)



/-! ## `Gives` combinators (nat-valued expressions, for callers that prefer lemmas to `simp`) -/

section gives

variable {σ : State}

theorem gives_var {x : ℕ} {z : ℤ} (h : σ.loc x = z) : (Expr.var x).Gives lim σ z := ⟨trivial, h⟩

theorem gives_add {a c : Expr} {za zc z : ℤ} (ha : a.Gives lim σ za) (hc : c.Gives lim σ zc)
    (hz : za + zc = z) (hw : |z| ≤ lim.word) : (a +' c).Gives lim σ z := by
  obtain ⟨hsa, hva⟩ := ha
  obtain ⟨hsc, hvc⟩ := hc
  refine ⟨⟨hsa, hsc, ?_⟩, ?_⟩ <;> simp only [Expr.val, Op.eval, hva, hvc, hz]
  exact hw

theorem gives_load {a : Expr} {p : ℕ} {z : ℤ} (ha : a.Gives lim σ (p : ℤ)) (hp : p < lim.space)
    (hm : σ.mem p = z) : (M a).Gives lim σ z := by
  refine ⟨⟨ha.1, ?_⟩, ?_⟩
  · rw [Limits.Addr, ha.2]; exact ⟨Int.natCast_nonneg p, by exact_mod_cast hp⟩
  · show σ.mem (a.val σ).toNat = z; rw [ha.2, Int.toNat_natCast, hm]

end gives

/-! ## Tactics -/

open Lean Elab Tactic Meta in
/-- Moves the time accumulators to the end of the goal list: goals of type `ℕ`, or of a type
`∀ …, ℕ` (what an accumulator becomes when `subst` / `clear` / `revert` abstract it over the
locals it may mention). -/
meta def RamLib.timeGoalsLast : TacticM Unit := do
  let gs ← getGoals
  let mut props := #[]
  let mut nats := #[]
  for g in gs do
    if ← g.isAssigned then continue
    let ty ← instantiateMVars (← g.getType)
    let isNat ← forallTelescopeReducing ty fun _ b => pure (b.isConstOf ``Nat)
    if isNat then nats := nats.push g else props := props.push g
  setGoals (props ++ nats).toList

open Lean Elab Tactic Meta in
/-- `apply e` under approximate unification (`ctxApprox`): lets a step assign the time
metavariable of an enclosing goal from inside an `intro`.  Time accumulators (goals of type `ℕ`,
possibly abstracted) are kept at the end of the goal list, before and after. -/
elab "ram_apply " e:term : tactic => do
  RamLib.timeGoalsLast
  let t ← `(tactic| apply $e)
  approxDefEq (evalTactic t)
  RamLib.timeGoalsLast

/-- Discharger for reads of offset-table locals inside `simp`: cheap lemmas only, never `omega`
(a failed `omega` on a wrong guess costs more than the read). -/
macro "ram_disch_lite" : tactic => `(tactic| first
  | exact RamLib.lt_add_of_lt _ (by decide)
  | exact RamLib.lt_add_add_of_lt _ _ (by decide)
  | exact RamLib.add_lt_add_of_lt _ (by decide)
  | exact RamLib.off_ne (by decide)
  | assumption)

/-- Value and safety of an expression over offset-table locals: reads by `updOff_off` /
`updOff_base` / `updOff_lt` and the literal lookup, facts `hs`, then `omega` on what is left. -/
macro "ram_side" " [" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first
    | ((simp (disch := ram_disch_lite) only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, abs_le,
        Limits.Addr, RamLib.updOff_off, RamLib.updOff_base, RamLib.updOff_lt, RamLib.reduceOffGet,
        List.forall_mem_cons, List.forall_mem_nil, List.map_cons, List.map_nil, List.cons.injEq,
        Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, Nat.cast_add, Nat.cast_mul, Int.toNat_natCast,
        RamLib.toNat_add_ofNat, RamLib.toNat_add_one, true_and, and_true, and_self, $hs,*]) <;> omega)
    | (simp (disch := ram_disch_lite) [Expr.Gives, Expr.Safe, Expr.val, Op.eval, abs_le,
        -abs_mul, Limits.Addr, RamLib.updOff_off, RamLib.updOff_base, RamLib.updOff_lt,
        RamLib.reduceOffGet, RamLib.toNat_add_ofNat, RamLib.toNat_add_one, $hs,*] <;> omega))

open Lean Elab Tactic Meta in
/-- `refine'` under approximate defeq (outer time accumulators can be assigned from inside binders),
with time accumulators kept at the end of the goal list.  Use it for steps whose side proofs need
the program state (`by` blocks are elaborated after unification, as with `refine`). -/
elab "ram_refine " e:term : tactic => do
  RamLib.timeGoalsLast
  let t ← `(tactic| refine' $e)
  approxDefEq (evalTactic t)
  RamLib.timeGoalsLast

/-! ## Drop-in additive versions of the vendored list-frame tactics

`ram_light_set` / `ram_light_call` / `ram_light_store` have the syntax of `light_set` /
`light_call` / `light_store`, and the same side goals (`light_side`), but no per-statement
`light_time`: the time of each statement is added to an accumulator.  A block is opened by
`ram_light_begin` and its single budget goal (the last goal) is closed by `ram_time [defs]`.  The
end of the program (`skip`) gets time `0` (`ram_lskip`). -/

/-- `light_assoc` / `light_head` for a goal whose time is an accumulator (`refine` would refuse to
leave the time metavariable open). -/
macro "ram_lassoc" : tactic =>
  `(tactic| repeat with_unfolding_none first | ram_refine Ends.seqAssoc ?_ | ram_refine Ends.skipThen ?_)
macro "ram_lhead" : tactic =>
  `(tactic| ((first | ram_refine Ends.seqSelf ?_ | ram_refine Ends.skipLast ?_); ram_lassoc))

/-- Opens an additive block: the time of the goal becomes an accumulator, plus one budget goal. -/
macro "ram_light_begin" : tactic => `(tactic| ram_apply RamLib.Ends.ramStartList)

/-- The end of the program: `skip`, with time `0`. -/
macro "ram_lskip" : tactic => `(tactic| with_unfolding_none ram_refine Ends.skip (T := 0) ?_)

/-- Run after every `ram_light_*` step; `skip` by default.  A file switches it on with a header
command, e.g. `ram_light_flat_override` (ModLibRamList) makes it flatten the state. -/
macro "ram_lpost" : tactic => `(tactic| skip)

syntax "ram_light_set " term:max (" using " Lean.Parser.Tactic.simpLemma,*)? : tactic
macro_rules
  | `(tactic| ram_light_set $z) => `(tactic| ram_light_set $z using)
  | `(tactic| ram_light_set $z using $hs,*) => `(tactic|
    focus
      first
        | ram_refine RamLib.Ends.listSetLast $z ?_ ?_
        | (ram_lhead; ram_refine RamLib.Ends.listSet $z ?_ ?_)
      on_goal 1 => light_side [$hs,*]
      try ram_lskip
      ram_lpost)

syntax "ram_light_store " term:max ppSpace term:max (" using " Lean.Parser.Tactic.simpLemma,*)? :
  tactic
macro_rules
  | `(tactic| ram_light_store $b $z) => `(tactic| ram_light_store $b $z using)
  | `(tactic| ram_light_store $b $z using $hs,*) => `(tactic|
    focus
      first
        | ram_refine RamLib.Ends.listStoreLast $b $z ?_ ?_
        | (ram_lhead; ram_refine RamLib.Ends.listStore $b $z ?_ ?_)
      on_goal 1 => light_side [$hs,*]
      try ram_lskip
      ram_lpost)

syntax "ram_light_call " term:max (" using " Lean.Parser.Tactic.simpLemma,*)? " with"
  (ppSpace colGt rintroPat)+ : tactic
macro_rules
  | `(tactic| ram_light_call $f with $pats*) => `(tactic| ram_light_call $f using with $pats*)
  | `(tactic| ram_light_call $f using $hs,* with $pats*) => `(tactic|
    focus
      first
        | ram_refine RamLib.Ends.listCallLast ($f _ (by omega)) (by omega) ?_ ?_
        | ram_refine RamLib.Ends.listCallLast $f (by omega) ?_ ?_
        | (ram_lhead
           first
             | ram_refine RamLib.Ends.listCall ($f _ (by omega)) (by omega) ?_ ?_
             | ram_refine RamLib.Ends.listCall $f (by omega) ?_ ?_)
      on_goal 1 => light_side [$hs,*]
      on_goal 1 => (rintro $pats*; try ram_lskip; ram_lpost))

/-- The block budget: like `ram_time`, but falls back to `omega` on the full context when the
cleared goal is not enough (the budget may use layout facts). -/
macro "ram_time?" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, $ts,*]; first | ((clear * -); omega) | omega))

/-- The final budget goal of a block, `Σ cost ≤ T₀`: computes the costs, **clears the context**
(the goal is a subtraction-free sum of atoms that need no hypothesis), then one `omega`.  With the
context of a 45-binder RAM proof, `omega` on the same goal does not finish in 20 minutes. -/
macro "ram_time" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, $ts,*]; (clear * -); omega))

/-- A read of offset-table locals: `updOff_off`/`updOff_base`/`updOff_lt`, the literal lookup, and
the facts `hs` (no `omega`). -/
macro "ram_read" " [" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := ram_disch_lite) only [RamLib.updOff_off, RamLib.updOff_base,
    RamLib.updOff_lt, RamLib.reduceOffGet, $hs,*])

/-- `light_set` with an additive time (list-frame locals; side goal by the vendored `light_side`). -/
syntax "ram_lset " term:max (" using " Lean.Parser.Tactic.simpLemma,*)? : tactic
macro_rules
  | `(tactic| ram_lset $z) => `(tactic| ram_lset $z using)
  | `(tactic| ram_lset $z using $hs,*) => `(tactic|
      ((first | ram_apply RamLib.Ends.listSet $z | ram_apply RamLib.Ends.listSetLast $z);
       (on_goal 1 => light_side [$hs,*])))

/-- `light_call` with an additive time. -/
syntax "ram_lcall " term:max ppSpace term:max (" using " Lean.Parser.Tactic.simpLemma,*)? : tactic
macro_rules
  | `(tactic| ram_lcall $hp $hd) => `(tactic| ram_lcall $hp $hd using)
  | `(tactic| ram_lcall $hp $hd using $hs,*) => `(tactic|
      ((first | ram_apply RamLib.Ends.listCall $hp $hd | ram_apply RamLib.Ends.listCallLast $hp $hd);
       (on_goal 1 => light_side [$hs,*])))

macro "ram_start " b:term:max : tactic => `(tactic| ram_apply RamLib.Ends.ramStart $b)

syntax "ram_set " term:max (" using " Lean.Parser.Tactic.simpLemma,*)? : tactic
macro_rules
  | `(tactic| ram_set $z) => `(tactic| ram_set $z using)
  | `(tactic| ram_set $z using $hs,*) => `(tactic|
      ((first | ram_apply RamLib.Ends.offSet _ $z | ram_apply RamLib.Ends.offSet0 $z)
       on_goal 1 => ram_side [$hs,*]))

macro "ram_set_by " z:term:max ppSpace he:term:max : tactic => `(tactic|
  ((first | ram_apply RamLib.Ends.offSet _ $z | ram_apply RamLib.Ends.offSet0 $z)
   on_goal 1 => exact $he))

macro "ram_store " c:term:max ppSpace z:term:max " using " hs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| (ram_apply RamLib.Ends.offStore $c $z; (on_goal 1 => ram_side [$hs,*]); (on_goal 1 => ram_side [$hs,*])))

syntax "ram_call " term:max ppSpace term:max (" using " Lean.Parser.Tactic.simpLemma,*)? : tactic
macro_rules
  | `(tactic| ram_call $hp $hd) => `(tactic| ram_call $hp $hd using)
  | `(tactic| ram_call $hp $hd using $hs,*) => `(tactic|
      (ram_apply RamLib.Ends.offCall _ $hp $hd
       on_goal 1 => ram_side [$hs,*]))

end RamLib

end
end

section

@[expose] public section


/-!
# RAM proof library, part 4: list-frame extensions (`ModLibRamList`, tag RAMLIST)

For the list-frame family (`light_set`/`light_call`/`Ends.*ToThen` proofs over `⟨frame l, μ⟩`).
Builds on `ModLibRamStep` (additive time, `ram_light_*` drop-ins, `ram_time`).

* `reduceFrame` / `ram_lside`: list-frame reads with no proof term (the `light_side` replacement).
  `ram_light_side_override` (a command) makes every `light_side` in the file use it, including the
  auto-params of the vendored rules; this alone is a header-only change.
* Pieces and bounded times for additive blocks: `Ends.listPiece`, `Ends.listPieceLe`,
  `Ends.listCallLe` (a time that mentions a local introduced after `ram_light_begin` must first be
  bounded by an outer expression), `Ends.listSetAnyLast` (`Ends.listCallLast`/`listStoreLast` are in
  `ModLibRamStep`).
* `ram_time_keep [defs] [h₁, …]`: the block budget keeping a few named facts (they must be in scope
  at `ram_light_begin`: the budget goal lives in that context).
-/

namespace RamLib

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## List-frame reads without proof terms (tag RAMLIST)

`light_side` reads a local of a list frame with the full simp set: `setLocal` is `@[simp]`, so every
side goal re-normalises the whole nest `setLocal (… (setLocal [a₀, …] x₁ z₁) …) xₖ zₖ` into a literal
list (one congruence step per cons cell and layer) before `frame _ y` is read.  `reduceFrame` reads
`frame L y` for a numeral `y` directly: it walks the `setLocal` layers (numeral indices) down to a
list literal.  The value is definitionally equal, so no proof term is built.  Used as a *pre*
procedure (`↓`), it fires before simp descends into `L`. -/

open Lean Meta in
/-- `frame (setLocal (… [a₀, …, aₙ] …) x z) y` for numerals `x`, `y` over a **list literal**: the value,
by definition.  Only a nest that bottoms out in a list literal computes (`setLocal` recurses on the
list), so a nest over a list variable `l` is left alone: there `frame (setLocal l x z) x = z` is a
theorem (`frame_setLocal`), not a definitional equality, and the kernel would reject the step. -/
dsimproc_decl reduceFrame (frame _ _) := fun e => do
  let_expr frame L y := e | return .continue
  let some yn ← getNatValue? (← instantiateMVars y) | return .continue
  let mut L ← instantiateMVars L
  -- the setLocal layers, newest first
  let mut layers : Array (Nat × Lean.Expr) := #[]
  repeat
    match_expr L with
    | setLocal L' x z =>
      let some xn ← getNatValue? x | return .continue
      layers := layers.push (xn, z); L := L'
    | _ => break
  -- the base must be a list literal
  let mut xs : Array Lean.Expr := #[]
  repeat
    match_expr L with
    | List.cons _ a tl => xs := xs.push a; L := tl
    | List.nil _ => break
    | _ => return .continue
  for (xn, z) in layers do
    if xn == yn then return .done z
  return .done (xs.getD yn (mkIntLit 0))

open Lean Meta in
/-- `setLocal [a₀, …, aₙ] x z` for a numeral `x` and a list literal: the literal list, by
definition.  As a post-procedure it flattens a nest `setLocal (… (setLocal [a₀, …] x₁ z₁) …) xₖ zₖ`
layer by layer, so a block's state stays one list literal (`ram_lflat`). -/
dsimproc_decl reduceSetLocal (setLocal _ _ _) := fun e => do
  let_expr setLocal L x z := e | return .continue
  let some xn ← getNatValue? (← instantiateMVars x) | return .continue
  let mut L ← instantiateMVars L
  let mut xs : Array Lean.Expr := #[]
  repeat
    match_expr L with
    | List.cons _ a tl => xs := xs.push a; L := tl
    | List.nil _ => break
    | _ => return .continue
  if xn < xs.size then
    xs := xs.set! xn z
  else
    for _ in [xs.size:xn] do xs := xs.push (mkIntLit 0)
    xs := xs.push z
  return .done (← mkListLit (mkConst ``Int) xs.toList)

/-- Flatten the list-frame state of the goal (`reduceSetLocal`; a definitional change, no proof). -/
macro "ram_lflat" : tactic => `(tactic| try dsimp only [RamLib.reduceSetLocal])

/-- `light_side` with proof-free list-frame reads (`reduceFrame` as a pre-procedure). -/
macro "ram_lside" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic|
    ((try have := Std.space_le (by assumption))
     (try have := Std.const_le (by assumption))
     simp [↓RamLib.reduceFrame, Limits.Addr, abs_le, -abs_mul, $ts,*] <;> omega))
macro "ram_lside" : tactic => `(tactic| ram_lside [])

/-! ## List-frame extensions (tag RAMLIST)

Pieces, stores and bounded times for list-frame blocks, plus a final-time closer that keeps a few
named facts.  The time metavariable of `ram_start*` lives in the context where the block starts, so
every time handed to it must be expressible there: a piece or call whose time mentions a local
introduced later is first bounded by an outer expression (`ram_lpiece_le`, `ram_lcall_le`). -/

section listext

variable {σ : State} {s₁ s : Stmt} {T T₁ : ℕ} {Q R : State → Prop}

/-- A piece with a known time, then the rest (generic state, additive time). -/
theorem Ends.listPiece (h₁ : Ends lim P d s₁ σ T₁ R) (h : ∀ σ', R σ' → Ends lim P d s σ' T Q) :
    Ends lim P d (s₁ ;; s) σ (T₁ + T) Q :=
  Ends.offPiece h₁ h

/-- A piece whose time `T₁` is bounded by `T₁'` (an expression of the block's outer context). -/
theorem Ends.listPieceLe {T₁' : ℕ} (h₁ : Ends lim P d s₁ σ T₁ R) (hle : T₁ ≤ T₁')
    (h : ∀ σ', R σ' → Ends lim P d s σ' T Q) : Ends lim P d (s₁ ;; s) σ (T₁' + T) Q :=
  Ends.offPiece (h₁.mono hle (fun _ h => h)) h

/-- A piece at the end of the block. -/
theorem Ends.listPieceLast (h₁ : Ends lim P d s₁ σ T₁ R) (h : ∀ σ', R σ' → Q σ') :
    Ends lim P d s₁ σ T₁ Q :=
  h₁.mono le_rfl h

variable {l : List ℤ} {μ : ℕ → ℤ} {e : Expr}

/-- `x := p(args) ; s` with the callee's time `T'` bounded by `T''`. -/
theorem Ends.listCallLe {p x : ℕ} {args : List Expr} {vals : List ℤ} {T' T'' : ℕ}
    {R : ℤ → (ℕ → ℤ) → Prop} (hp : Meets lim P p (d + 1) vals μ T' R) (hle : T' ≤ T'')
    (hd : d < lim.depth)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, μ⟩) ∧ args.map (·.val ⟨frame l, μ⟩) = vals)
    (h : ∀ r μ', R r μ' → Ends lim P d s ⟨frame (setLocal l x r), μ'⟩ T Q) :
    Ends lim P d (.call p args x ;; s) ⟨frame l, μ⟩ ((args.map Expr.cost).sum + 2 + T'' + T) Q :=
  Ends.listCall (hp.mono hle (fun _ _ h => h)) hd ha h


end listext

/-- `light_store` with an additive time. -/
syntax "ram_lstore " term:max ppSpace term:max (" using " Lean.Parser.Tactic.simpLemma,*)? : tactic
macro_rules
  | `(tactic| ram_lstore $c $z) => `(tactic| ram_lstore $c $z using)
  | `(tactic| ram_lstore $c $z using $hs,*) => `(tactic|
      ((first | ram_apply RamLib.Ends.listStore $c $z | ram_apply RamLib.Ends.listStoreLast $c $z);
       (on_goal 1 => light_side [$hs,*])))

/-- `ram_lcall` with the callee's time bounded by `T''` (side goal `T' ≤ T''` left first). -/
syntax "ram_lcall_le " term:max ppSpace term:max ppSpace term:max
  (" using " Lean.Parser.Tactic.simpLemma,*)? : tactic
macro_rules
  | `(tactic| ram_lcall_le $hp $T $hd) => `(tactic| ram_lcall_le $hp $T $hd using)
  | `(tactic| ram_lcall_le $hp $T $hd using $hs,*) => `(tactic|
      (ram_apply RamLib.Ends.listCallLe (T'' := $T) $hp ?_ $hd; (on_goal 2 => light_side [$hs,*])))

/-- A piece with its exact time. -/
macro "ram_lpiece " h:term:max : tactic => `(tactic| ram_apply RamLib.Ends.listPiece $h)

/-- A piece whose time is bounded by `T` (side goal `T₁ ≤ T` left first). -/
macro "ram_lpiece_le " h:term:max ppSpace T:term:max : tactic =>
  `(tactic| ram_apply RamLib.Ends.listPieceLe (T₁' := $T) $h)


/-- The final time goal of a block, keeping the named facts: computes the costs, unfolds `ts`,
clears everything but `ks`, then one `omega`. -/
macro "ram_time_keep" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" " [" ks:ident,* "]" : tactic =>
  `(tactic| (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, $ts,*]; (clear * - $ks*); omega))


/-- Makes every `light_side` of the current file read list frames with `reduceFrame` (header-only
switch; `light_side` itself is tried if `ram_lside` fails). -/
macro "ram_light_side_override" : command =>
  `(local macro_rules | `(tactic| light_side [$$ts,*]) => `(tactic| ram_lside [$$ts,*]))

/-- Makes the `ram_light_set` / `ram_light_store` / `ram_light_call` drop-ins of the current file
flatten the state after each step (`ram_lflat`, through the `ram_lpost` hook): the state stays one
list literal instead of a growing `setLocal` nest that every later side goal and `simp` call
re-normalises. -/
macro "ram_light_flat_override" : command =>
  `(local macro_rules | `(tactic| ram_lpost) => `(tactic| ram_lflat))

end RamLib

end
end

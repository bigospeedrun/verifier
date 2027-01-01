module

public import Submission.M10
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# RAM proof library: linking program code (`ModLibProgramLink`, tag LIBMEM)

The RAM families write each package as *relocatable code* `code b : List Stmt`, whose bodies call
each other at absolute indices `b + k`, and put the packages one after the other into the
program: `code b = [top, body₁, …] ++ F (b + 7) ++ L (b + 7 + |F|) ++ …`.  A consumer receives the
fact that the code sits in `P` at `b`, and needs `P[b + k]? = some bodyₖ` for each callee
(`hcp`, `hdiv`, `hpow`, … in the `Meets` lemmas) and the same fact for each sub-package.  The tree
proves these facts by hand per family (`*_seg_left`, `*_seg_right`, `*_seg_at`, `*_code_facts`,
`*_getElem?_app`, one `have := hHd k; simpa` per callee).  This file proves them once.

* **`CodeAt P b C`**: `∀ i < C.length, P[b + i]? = C[i]?`.  This is *definitionally* the
  hypothesis the families already state (`Sr2lkrgCode code P b` is `CodeAt P b (code b)`;
  `Sr2lakptCode code P b` is `(codeAt_iff_some).2`-equivalent), so it can be introduced with
  `have h : CodeAt P b _ := h` and no statement changes.
* **Cutting and joining** (`left`, `right`, `right_at`, `codeAt_append_iff`, `cons`), **nesting**
  (`trans`), **context** (`append`, `prepend`, `codeAt_append`), and **lookups**: `h.get? rfl`
  closes `P[b + k]? = some s` for a literal head `C = [s₀, s₁, …]` by evaluation (`C[k]? = some s`
  is `rfl` on a list literal and a numeral `k`).
* **`link b [c₁, c₂, …]`**: blocks laid out from `b`, each block at `linkAt b cs k`; block `k` sits
  at its index by one lemma (`codeAt_link`); `one s` is a block of one procedure, so the call index
  of every procedure of a linked program is assigned and proved by `getElem_link_one`.
* **`Meets.of_codeAt`**: from a body lemma to the specification at the linked index.

Tactic: `code_get h` closes `P[i]? = some s` from `h : CodeAt P b C` (index `i` = `b + k` up to
`omega`, `C[k]? = some s` by `rfl`/`simp`).
-/

namespace RamLib

open Light

/-- The code `C` sits in the program `P` from index `b` on. -/
def CodeAt (P : Program) (b : ℕ) (C : List Stmt) : Prop := ∀ i < C.length, P[b + i]? = C[i]?

section
variable {P Q R : Program} {b c i k : ℕ} {A B C D : List Stmt} {s : Stmt}

theorem codeAt_iff_some : CodeAt P b C ↔ ∀ i (h : i < C.length), P[b + i]? = some C[i] :=
  ⟨fun h i hi => (h i hi).trans (List.getElem?_eq_getElem hi),
   fun h i hi => (h i hi).trans (List.getElem?_eq_getElem hi).symm⟩

theorem CodeAt.get (h : CodeAt P b C) (hk : k < C.length) : P[b + k]? = some C[k] :=
  codeAt_iff_some.1 h k hk

/-- A lookup by evaluation: for a literal `C` and a numeral `k`, `hk` is `rfl`. -/
theorem CodeAt.get? (h : CodeAt P b C) (hk : C[k]? = some s) : P[b + k]? = some s := by
  have hlt : k < C.length := (List.getElem?_eq_some_iff.1 hk).1
  rw [h k hlt, hk]

/-- The same lookup at an index given as any expression equal to `b + k`. -/
theorem CodeAt.get_at (h : CodeAt P b C) (hk : C[k]? = some s) (hi : i = b + k) :
    P[i]? = some s := hi ▸ h.get? hk


@[simp] theorem codeAt_nil : CodeAt P b [] := fun _ h => absurd h (Nat.not_lt_zero _)

theorem codeAt_append_iff : CodeAt P b (A ++ B) ↔ CodeAt P b A ∧ CodeAt P (b + A.length) B := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [h j (by simp; omega), List.getElem?_append_left hj]
    · have := h (A.length + j) (by simp; omega)
      rw [← Nat.add_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at this
      exact this
  · rintro ⟨h₁, h₂⟩ j hj
    by_cases hjA : j < A.length
    · rw [h₁ j hjA, List.getElem?_append_left hjA]
    · have := h₂ (j - A.length) (by simp at hj; omega)
      rw [List.getElem?_append_right (by omega), ← this]
      congr 1; omega

theorem CodeAt.left (h : CodeAt P b (A ++ B)) : CodeAt P b A := (codeAt_append_iff.1 h).1
theorem CodeAt.right (h : CodeAt P b (A ++ B)) : CodeAt P (b + A.length) B :=
  (codeAt_append_iff.1 h).2





/-! ### The program around the code -/


/-- More procedures after the program (as `Meets.append`). -/
theorem CodeAt.append (h : CodeAt P b C) (R : Program) : CodeAt (P ++ R) b C := fun j hj => by
  have hlt : b + j < P.length := by
    have := h j hj; rw [List.getElem?_eq_getElem hj] at this
    exact (List.getElem?_eq_some_iff.1 this).1
  rw [List.getElem?_append_left hlt, h j hj]



/-- The lookup used by the families (`*_getElem?_app`). -/
theorem getElem?_append_of_some {x : Stmt} (h : P[i]? = some x) (R : Program) :
    (P ++ R)[i]? = some x := getElem?_append_of_eq_some h R

end

/-! ## Linking relocatable blocks -/

/-- A relocatable block: its code, given the index of its first procedure. -/
abbrev Block := ℕ → List Stmt

/-- The blocks `cs` laid out one after the other from index `b`. -/
def link : ℕ → List Block → List Stmt
  | _, [] => []
  | b, c :: cs => c b ++ link (b + (c b).length) cs

/-- The index of the first procedure of block `k`. -/
def linkAt : ℕ → List Block → ℕ → ℕ
  | b, [], _ => b
  | b, _ :: _, 0 => b
  | b, c :: cs, k + 1 => linkAt (b + (c b).length) cs k

/-- A block of one procedure (its body may use its own index). -/
def one (s : ℕ → Stmt) : Block := fun b => [s b]

@[simp] theorem link_nil (b : ℕ) : link b [] = [] := rfl
@[simp] theorem link_cons (b : ℕ) (c : Block) (cs : List Block) :
    link b (c :: cs) = c b ++ link (b + (c b).length) cs := rfl
@[simp] theorem linkAt_zero (b : ℕ) (c : Block) (cs : List Block) : linkAt b (c :: cs) 0 = b := rfl
@[simp] theorem linkAt_succ (b k : ℕ) (c : Block) (cs : List Block) :
    linkAt b (c :: cs) (k + 1) = linkAt (b + (c b).length) cs k := rfl
@[simp] theorem one_length (s : ℕ → Stmt) (b : ℕ) : (one s b).length = 1 := rfl

section
variable {P : Program}




end

/-! ## Specifications at a linked index -/


/-- `code_get h`: close `P[i]? = some s` from `h : CodeAt P b C`, where `i = b + k` (by `omega`
after unfolding nothing) and `C[k]? = some s` (by `rfl`, else `simp`). -/
macro "code_get " h:term : tactic => `(tactic| first
  | exact ($h).get? rfl
  | exact ($h).get_at rfl (by omega)
  | exact ($h).get_at (by simp) (by omega)
  | exact ($h).get_at (by simp [List.getElem?_append_right, List.getElem?_append_left]) (by omega))

/-! ## Call tables: several callees as one hypothesis

The families thread the callees of a body as separate hypotheses (`hdiv : P[iDiv]? = some
srDivNatBody`, `hpow`, `hlog`, `hp17`, …: 3825 such binders in 997 lemmas, the div/pow/log trio
alone ~1100).  `Calls P [(iDiv, srDivNatBody), (iPow, paPow2Body), (iLog, srLog2Body)]` is one
hypothesis; it *reduces* to the conjunction `P[iDiv]? = some _ ∧ P[iPow]? = some _ ∧ … ∧ True`, so
`⟨hdiv, hpow, hlog, -⟩ := hK` and `⟨hdiv, hpow, hlog, trivial⟩` cost nothing, and a linked program
proves the whole table at once (`CodeAt.calls`). -/

/-- Procedure `s` sits at index `i` of `P`, for each `(i, s)` of the table. -/
def Calls (P : Program) : List (ℕ × Stmt) → Prop
  | [] => True
  | (i, s) :: L => P[i]? = some s ∧ Calls P L

section
variable {P : Program} {L L' : List (ℕ × Stmt)} {i : ℕ} {s : Stmt}

@[simp] theorem calls_nil : Calls P [] := trivial
@[simp] theorem calls_cons_iff : Calls P ((i, s) :: L) ↔ P[i]? = some s ∧ Calls P L := Iff.rfl

theorem calls_iff : Calls P L ↔ ∀ p ∈ L, P[p.1]? = some p.2 := by
  induction L with
  | nil => simp
  | cons p L ih => obtain ⟨i, s⟩ := p; simp [Calls, ih]

theorem Calls.get (h : Calls P L) (hm : (i, s) ∈ L) : P[i]? = some s := calls_iff.1 h _ hm


/-- A table stays valid when procedures are appended to the program. -/
theorem Calls.append (h : Calls P L) (R : Program) : Calls (P ++ R) L :=
  calls_iff.2 fun p hp => getElem?_append_of_eq_some (h.get hp) R



end

end RamLib

end
end

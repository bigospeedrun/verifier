module

public import Submission.M130
public meta import Submission.M3
public import Submission.M50
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# W16(d) nested kind RAM: logarithmic division in the loop machine (`ModSr2LayNestedKindRamPeDv`)

Prefix `sr2lnkredv`. `srDivNat` takes time linear in the quotient. The pe engine divides large
codes by powers of two, so it needs a division in time `O(L)` for `a < 2^{L+1}`: binary long
division, reading the bits of `a` from a table of powers of two `PW[i] = 2^i` (`i ≤ L`) in memory.

`sr2lnkredvP B o a b pw l l1` (temps at `B … B+5`): `g o := g a / g b`, given `g pw = PW`,
`g l = L`, `g l1 = L + 1`, `0 ≤ g a < 2^{L+1}`, `1 ≤ g b`. **`sr2lnkredv_spec`** gives the value,
the kept cells, safety and the time `30 + (L + 1) · 260 + 15`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Arithmetic of one round -/


/-! ## 2. The program -/




/-! ## Reading single steps -/








@[simp] theorem sr2lnkrei_run_nil (PB : ℕ) (μ : ℕ → ℤ) :
    sr2lnkreiRun PB (.seqL []) μ = μ := rfl

@[simp] theorem sr2lnkrei_ok_nil (W : ℤ) (S PB D : ℕ) (μ : ℕ → ℤ) :
    sr2lnkreiOk W S PB D (.seqL []) μ := trivial

@[simp] theorem sr2lnkrei_T_nil (PB : ℕ) (μ : ℕ → ℤ) : sr2lnkreiT PB (.seqL []) μ = 0 := rfl

/-! ## 3. Running a round -/

section Run

variable {PB B b pw l : ℕ}

/-- The state of a round. -/
structure Sr2lnkredvSt (PB B b pw l : ℕ) (A Bv Lv PWa : ℕ) (μ0 : ℕ → ℤ) (j : ℕ)
    (μ : ℕ → ℤ) : Prop where
  k : μ (PB + B) = j
  ra : μ (PB + (B + 3)) = (A % 2 ^ (Lv + 1 - j) : ℕ)
  r : μ (PB + (B + 4)) = ((A / 2 ^ (Lv + 1 - j)) % Bv : ℕ)
  q : μ (PB + (B + 5)) = ((A / 2 ^ (Lv + 1 - j)) / Bv : ℕ)
  keep : ∀ y, y ≠ PB + B → y ≠ PB + (B + 1) → y ≠ PB + (B + 2) → y ≠ PB + (B + 3) →
    y ≠ PB + (B + 4) → y ≠ PB + (B + 5) → μ y = μ0 y

end Run

/-- Hypotheses of a division. -/
structure Sr2lnkredvH (PB B b pw l : ℕ) (A Bv Lv PWa : ℕ) (μ0 : ℕ → ℤ) (W : ℤ) (S : ℕ) :
    Prop where
  hb : μ0 (PB + b) = Bv
  hB : 0 < Bv
  hpw : μ0 (PB + pw) = PWa
  hl : μ0 (PB + l) = Lv
  hA : A < 2 ^ (Lv + 1)
  tab : ∀ i ≤ Lv, μ0 (PWa + i) = (2 ^ i : ℕ)
  tabS : PWa + Lv < S
  tabD : PWa + Lv < PB + B ∨ PB + B + 6 ≤ PWa
  bB : b < B
  pwB : pw < B
  lB : l < B
  hW : ((2 ^ (Lv + 1) + 2 * Bv + PWa + Lv + 2 : ℕ) : ℤ) ≤ W


end APSPResearch.Modular.SharedRows

namespace APSPResearch.Modular.SharedRows

open Light Finset



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(d) nested kind RAM: view-level rules for the pe engine (`ModSr2LayNestedKindRamPeSq`)

Prefix `sr2lnkreq`. The pe engine is verified in the view calculus `Sr2lakqkSq`
(ModSr2LayAffineKindRamQKSp): block cells `g`, outside memory `ν`. This file adds
* `sr2lnkreq_cons`/`sr2lnkreq_nil`: sequences `seqL`;
* **`sr2lnkreq_dv`**: logarithmic division (`sr2lnkredvP`, ModSr2LayNestedKindRamPeDv) in the view;
* **`sr2lnkreq_dm`**: quotient and remainder (`sr2lnkreqDM`);
* the table-fill memory `sr2lnkreqFill` and its step lemma `sr2lnkreq_fill_succ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Read a cell of a chain of `Function.update`s at offsets `o + k`. -/
macro "sr2lnkreq_rd" : tactic => `(tactic| simp only [Function.update_apply, Sr2lkriIns.o, Sr2lkriIns.val,
  Nat.add_left_cancel_iff, Nat.reduceEqDiff, ↓reduceIte, left_eq_add, add_eq_left,
  OfNat.ofNat_ne_zero, one_ne_zero, zero_ne_one, OfNat.zero_ne_ofNat, add_zero])

section Seq

variable {W : ℤ} {S PB D : ℕ}

theorem sr2lnkreq_cons {p : Sr2lnkreiP} {ts : List Sr2lnkreiP} {g ν : ℕ → ℤ} {t₁ t₂ : ℕ}
    {P₁ P₂ : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (hp : Sr2lakqkSq W S PB D p g ν t₁ P₁)
    (hq : ∀ g' ν', P₁ g' ν' → Sr2lakqkSq W S PB D (.seqL ts) g' ν' t₂ P₂) :
    Sr2lakqkSq W S PB D (.seqL (p :: ts)) g ν (t₁ + t₂) P₂ :=
  sr2lakqk_sq_seq hp hq

theorem sr2lnkreq_nil {g ν : ℕ → ℤ} {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (h : P g ν) :
    Sr2lakqkSq W S PB D (.seqL []) g ν 0 P :=
  sr2lakqk_sq_skip h


end Seq

/-! ## Division in the view -/

section Dv

variable {W : ℤ} {S PB D : ℕ}




end Dv

/-! ## Table fills -/

/-- The memory `ν₀` with `f 0, …, f (n − 1)` at `base, …, base + n − 1`. -/
def sr2lnkreqFill (ν₀ : ℕ → ℤ) (base n : ℕ) (f : ℕ → ℤ) : ℕ → ℤ :=
  fun x => if base ≤ x ∧ x < base + n then f (x - base) else ν₀ x

theorem sr2lnkreq_fill_zero (ν₀ : ℕ → ℤ) (base : ℕ) (f : ℕ → ℤ) :
    sr2lnkreqFill ν₀ base 0 f = ν₀ := by
  funext x; simp only [sr2lnkreqFill]; rw [if_neg (by omega)]

theorem sr2lnkreq_fill_succ (ν₀ : ℕ → ℤ) (base n : ℕ) (f : ℕ → ℤ) :
    Function.update (sr2lnkreqFill ν₀ base n f) (base + n) (f n) =
      sr2lnkreqFill ν₀ base (n + 1) f := by
  funext x
  by_cases hx : x = base + n
  · subst hx; simp [sr2lnkreqFill]
  · rw [Function.update_of_ne hx]
    simp only [sr2lnkreqFill]
    by_cases h1 : base ≤ x ∧ x < base + n
    · rw [if_pos h1, if_pos ⟨h1.1, by omega⟩]
    · rw [if_neg h1, if_neg (by omega)]

theorem sr2lnkreq_fill_in {ν₀ : ℕ → ℤ} {base n : ℕ} {f : ℕ → ℤ} {i : ℕ} (hi : i < n) :
    sr2lnkreqFill ν₀ base n f (base + i) = f i := by
  simp only [sr2lnkreqFill]; rw [if_pos ⟨by omega, by omega⟩]; congr 1; omega

theorem sr2lnkreq_fill_out {ν₀ : ℕ → ℤ} {base n : ℕ} {f : ℕ → ℤ} {x : ℕ}
    (hx : x < base ∨ base + n ≤ x) : sr2lnkreqFill ν₀ base n f x = ν₀ x := by
  simp only [sr2lnkreqFill]; rw [if_neg (by omega)]


/-! ## Exact single steps -/

section Exact

variable {W : ℤ} {S PB D : ℕ}

theorem sr2lnkreq_insE {i : Sr2lkriIns} {g ν : ℕ → ℤ} (hD : ∀ x ∈ i.offs, x < D)
    (hok : i.Ok W g) :
    Sr2lakqkSq W S PB D (.ins i) g ν (i.T g)
      (fun g' ν' => g' = Function.update g i.o (i.val g) ∧ ν' = ν) :=
  sr2lakqk_sq_ins hD hok ⟨rfl, rfl⟩

theorem sr2lnkreq_subE {o a b : ℕ} {g ν : ℕ → ℤ} (ho : o < D) (ha : a < D) (hb : b < D)
    (hok : |g a - g b| ≤ W) :
    Sr2lakqkSq W S PB D (.sub o a b) g ν 15
      (fun g' ν' => g' = Function.update g o (g a - g b) ∧ ν' = ν) :=
  sr2lakqk_sq_sub ho ha hb hok ⟨rfl, rfl⟩

theorem sr2lnkreq_ldE {o a : ℕ} {g ν : ℕ → ℤ} {x : ℕ} (ho : o < D) (ha : a < D) (hx : g a = x)
    (hS : x < S) (hout : x < PB ∨ PB + D ≤ x) :
    Sr2lakqkSq W S PB D (.ld o a) g ν 15
      (fun g' ν' => g' = Function.update g o (ν x) ∧ ν' = ν) :=
  sr2lakqk_sq_ld ho ha hx hS hout ⟨rfl, rfl⟩


theorem sr2lnkreq_insT {i : Sr2lkriIns} {g ν : ℕ → ℤ} {t : ℕ} (hD : ∀ x ∈ i.offs, x < D)
    (hok : i.Ok W g) (ht : i.T g ≤ t) :
    Sr2lakqkSq W S PB D (.ins i) g ν t
      (fun g' ν' => g' = Function.update g i.o (i.val g) ∧ ν' = ν) :=
  sr2lakqk_sq_mono (sr2lnkreq_insE hD hok) ht fun _ _ h => h

end Exact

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
# W16(d) nested kind RAM: a verified expression compiler (`ModSr2LayNestedKindRamPeEx`)

Prefix `sr2lnkrex`. Family-agnostic. A small pure expression language `Sr2lnkrexE` over `ℕ`
(constants, variables, `+ · −̇ / 2^·`, constant tables, memory reads, two tests, `let`, and
counting loops `Σ`, `Π` and `fold`) with a denotational semantics `sr2lnkrexEv ν e env` (memory
`ν` is read only). Variables are **de Bruijn levels**: `v k` is entry `k` of the environment;
a loop body sees its index at level `env.length` (and, for `fold`, its accumulator at the next
level); `lett a b` binds `a` at level `env.length`.

`sr2lnkrexC e d ctx` compiles `e` to a block program (ModSr2LayNestedKindRamPeIr) that writes the
value to cell `d`, uses cells `d … d + dep e − 1` as scratch, and reads level `k` from cell
`ctx[k]`. **`sr2lnkrex_spec`** proves, once, in the view calculus `Sr2lakqkSq`, that the
compiled program is safe whenever the semantic safety `sr2lnkrexOk` holds, takes at most
`sr2lnkrexT` steps, writes `ev e env` to `d`, keeps every cell below `d`, and does not touch
the outside memory. **`sr2lnkrex_wf`** gives well-formedness. So every program written in the
language is verified by reasoning about `sr2lnkrexEv` alone.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Loop kinds: sum, product, general fold. -/
inductive Sr2lnkrexK
  | sum
  | prod
  | fold
  deriving DecidableEq

/-- **Expressions.** -/
inductive Sr2lnkrexE
  | c (n : ℕ)
  | v (k : ℕ)
  | add (a b : Sr2lnkrexE)
  | mul (a b : Sr2lnkrexE)
  | sub (a b : Sr2lnkrexE)
  | div (a b : Sr2lnkrexE)
  | pow2 (a : Sr2lnkrexE)
  | log2 (a : Sr2lnkrexE)
  | tab (l : List ℕ) (a : Sr2lnkrexE)
  | ld (a : Sr2lnkrexE)
  | lt (a b x y : Sr2lnkrexE)
  | eq (a b x y : Sr2lnkrexE)
  | red (k : Sr2lnkrexK) (n z b : Sr2lnkrexE)
  | lett (a b : Sr2lnkrexE)

/-! ## 1. Semantics -/

/-- One combination step of a loop. -/
def sr2lnkrexCmb : Sr2lnkrexK → ℕ → ℕ → ℕ
  | .sum, a, x => a + x
  | .prod, a, x => a * x
  | .fold, _, x => x

/-- The environment of a loop body at index `i` and accumulator `a`. -/
def sr2lnkrexBE : Sr2lnkrexK → List ℕ → ℕ → ℕ → List ℕ
  | .fold, env, i, a => env ++ [i, a]
  | _, env, i, _ => env ++ [i]

/-- The accumulator after `j` rounds. -/
def sr2lnkrexIt (k : Sr2lnkrexK) (f : List ℕ → ℕ) (env : List ℕ) (z : ℕ) : ℕ → ℕ
  | 0 => z
  | j + 1 => sr2lnkrexCmb k (sr2lnkrexIt k f env z j)
      (f (sr2lnkrexBE k env j (sr2lnkrexIt k f env z j)))

/-- **The value** of an expression (memory `ν`, environment `env`). -/
def sr2lnkrexEv (ν : ℕ → ℤ) : Sr2lnkrexE → List ℕ → ℕ
  | .c n, _ => n
  | .v k, env => env.getD k 0
  | .add a b, env => sr2lnkrexEv ν a env + sr2lnkrexEv ν b env
  | .mul a b, env => sr2lnkrexEv ν a env * sr2lnkrexEv ν b env
  | .sub a b, env => sr2lnkrexEv ν a env - sr2lnkrexEv ν b env
  | .div a b, env => sr2lnkrexEv ν a env / sr2lnkrexEv ν b env
  | .pow2 a, env => 2 ^ sr2lnkrexEv ν a env
  | .log2 a, env => Nat.log2 (sr2lnkrexEv ν a env)
  | .tab l a, env => l.getD (sr2lnkrexEv ν a env) 0
  | .ld a, env => (ν (sr2lnkrexEv ν a env)).toNat
  | .lt a b x y, env => if sr2lnkrexEv ν a env < sr2lnkrexEv ν b env then sr2lnkrexEv ν x env
      else sr2lnkrexEv ν y env
  | .eq a b x y, env => if sr2lnkrexEv ν a env = sr2lnkrexEv ν b env then sr2lnkrexEv ν x env
      else sr2lnkrexEv ν y env
  | .red k n z b, env => sr2lnkrexIt k (fun e => sr2lnkrexEv ν b e) env (sr2lnkrexEv ν z env)
      (sr2lnkrexEv ν n env)
  | .lett a b, env => sr2lnkrexEv ν b (env ++ [sr2lnkrexEv ν a env])

/-- Scratch depth. -/
def sr2lnkrexDep : Sr2lnkrexE → ℕ
  | .c _ | .v _ => 1
  | .add a b | .mul a b | .sub a b | .div a b => max (sr2lnkrexDep a) (sr2lnkrexDep b + 1)
  | .pow2 a | .tab _ a | .ld a | .log2 a => sr2lnkrexDep a
  | .lt a b x y | .eq a b x y =>
    max (max (sr2lnkrexDep a) (sr2lnkrexDep b + 1)) (max (sr2lnkrexDep x) (sr2lnkrexDep y))
  | .red _ n z b => max (sr2lnkrexDep z) (max (sr2lnkrexDep n + 1) (sr2lnkrexDep b + 3))
  | .lett a b => max (sr2lnkrexDep a) (sr2lnkrexDep b + 1)

theorem sr2lnkrex_dep_pos : ∀ e : Sr2lnkrexE, 1 ≤ sr2lnkrexDep e
  | .pow2 a | .tab _ a | .ld a | .log2 a => sr2lnkrex_dep_pos a
  | .c _ | .v _ | .add _ _ | .mul _ _ | .sub _ _ | .div _ _ | .lt _ _ _ _ | .eq _ _ _ _
  | .red _ _ _ _ | .lett _ _ => by simp [sr2lnkrexDep, le_max_iff]

/-- **Semantic safety**: word bound `W`, reads below `S` and outside the block `[PB, PB + D)`. -/
def sr2lnkrexOk (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) : Sr2lnkrexE → List ℕ → Prop
  | .c n, _ => (n : ℤ) ≤ W
  | .v k, env => k < env.length ∧ ((env.getD k 0 : ℕ) : ℤ) ≤ W
  | .add a b, env => sr2lnkrexOk W S PB D ν a env ∧ sr2lnkrexOk W S PB D ν b env ∧
      ((sr2lnkrexEv ν a env + sr2lnkrexEv ν b env : ℕ) : ℤ) ≤ W
  | .mul a b, env => sr2lnkrexOk W S PB D ν a env ∧ sr2lnkrexOk W S PB D ν b env ∧
      ((sr2lnkrexEv ν a env * sr2lnkrexEv ν b env : ℕ) : ℤ) ≤ W
  | .sub a b, env => sr2lnkrexOk W S PB D ν a env ∧ sr2lnkrexOk W S PB D ν b env
  | .div a b, env => sr2lnkrexOk W S PB D ν a env ∧ sr2lnkrexOk W S PB D ν b env ∧
      1 ≤ sr2lnkrexEv ν b env ∧
      ((sr2lnkrexEv ν a env + sr2lnkrexEv ν b env + 1 : ℕ) : ℤ) ≤ W
  | .pow2 a, env => sr2lnkrexOk W S PB D ν a env ∧
      ((2 ^ sr2lnkrexEv ν a env + sr2lnkrexEv ν a env + 1 : ℕ) : ℤ) ≤ W
  | .log2 a, env => sr2lnkrexOk W S PB D ν a env ∧
      2 * ((sr2lnkrexEv ν a env : ℕ) : ℤ) + 2 ≤ W
  | .tab l a, env => sr2lnkrexOk W S PB D ν a env ∧ (∀ x ∈ l, (x : ℤ) ≤ W) ∧
      (l.length : ℤ) ≤ W
  | .ld a, env => sr2lnkrexOk W S PB D ν a env ∧ sr2lnkrexEv ν a env < S ∧
      (sr2lnkrexEv ν a env < PB ∨ PB + D ≤ sr2lnkrexEv ν a env) ∧
      0 ≤ ν (sr2lnkrexEv ν a env) ∧ ν (sr2lnkrexEv ν a env) ≤ W
  | .lt a b x y, env => sr2lnkrexOk W S PB D ν a env ∧ sr2lnkrexOk W S PB D ν b env ∧
      (if sr2lnkrexEv ν a env < sr2lnkrexEv ν b env then sr2lnkrexOk W S PB D ν x env
        else sr2lnkrexOk W S PB D ν y env)
  | .eq a b x y, env => sr2lnkrexOk W S PB D ν a env ∧ sr2lnkrexOk W S PB D ν b env ∧
      (if sr2lnkrexEv ν a env = sr2lnkrexEv ν b env then sr2lnkrexOk W S PB D ν x env
        else sr2lnkrexOk W S PB D ν y env)
  | .red k n z b, env => sr2lnkrexOk W S PB D ν z env ∧ sr2lnkrexOk W S PB D ν n env ∧
      ((sr2lnkrexEv ν n env : ℕ) : ℤ) + 1 ≤ W ∧
      ∀ j < sr2lnkrexEv ν n env,
        sr2lnkrexOk W S PB D ν b (sr2lnkrexBE k env j
          (sr2lnkrexIt k (fun e => sr2lnkrexEv ν b e) env (sr2lnkrexEv ν z env) j)) ∧
        ((sr2lnkrexIt k (fun e => sr2lnkrexEv ν b e) env (sr2lnkrexEv ν z env) (j + 1) : ℕ) : ℤ)
          ≤ W
  | .lett a b, env => sr2lnkrexOk W S PB D ν a env ∧
      sr2lnkrexOk W S PB D ν b (env ++ [sr2lnkrexEv ν a env])

/-- **The time bound.** -/
def sr2lnkrexT (ν : ℕ → ℤ) : Sr2lnkrexE → List ℕ → ℕ
  | .c _, _ => 10
  | .v _, _ => 15
  | .add a b, env | .mul a b, env => sr2lnkrexT ν a env + sr2lnkrexT ν b env + 20
  | .sub a b, env => sr2lnkrexT ν a env + sr2lnkrexT ν b env + 27
  | .div a b, env => sr2lnkrexT ν a env + sr2lnkrexT ν b env + 25 +
      srDivNatSteps (sr2lnkrexEv ν a env) (sr2lnkrexEv ν b env)
  | .pow2 a, env => sr2lnkrexT ν a env + 50 + 30 * sr2lnkrexEv ν a env
  | .log2 a, env => sr2lnkrexT ν a env + 30 + srLog2Steps (sr2lnkrexEv ν a env)
  | .tab l a, env => sr2lnkrexT ν a env + 15 * (l.length + 1)
  | .ld a, env => sr2lnkrexT ν a env + 15
  | .lt a b x y, env => sr2lnkrexT ν a env + sr2lnkrexT ν b env + 12 +
      (if sr2lnkrexEv ν a env < sr2lnkrexEv ν b env then sr2lnkrexT ν x env else sr2lnkrexT ν y env)
  | .eq a b x y, env => sr2lnkrexT ν a env + sr2lnkrexT ν b env + 12 +
      (if sr2lnkrexEv ν a env = sr2lnkrexEv ν b env then sr2lnkrexT ν x env else sr2lnkrexT ν y env)
  | .red k n z b, env => sr2lnkrexT ν z env + sr2lnkrexT ν n env + 30 +
      sr2lnkrexEv ν n env * ((range (sr2lnkrexEv ν n env)).sup (fun j => sr2lnkrexT ν b
        (sr2lnkrexBE k env j (sr2lnkrexIt k (fun e => sr2lnkrexEv ν b e) env
          (sr2lnkrexEv ν z env) j))) + 50)
  | .lett a b, env => sr2lnkrexT ν a env + sr2lnkrexT ν b (env ++ [sr2lnkrexEv ν a env]) + 15

/-! ## 2. Compilation -/

/-- The cells of a loop body's bound variables. -/
def sr2lnkrexBC : Sr2lnkrexK → List ℕ → ℕ → List ℕ
  | .fold, ctx, d => ctx ++ [d + 2, d]
  | _, ctx, d => ctx ++ [d + 2]

/-- The combination instruction. -/
def sr2lnkrexCI : Sr2lnkrexK → ℕ → Sr2lkriIns
  | .sum, d => .add d d (d + 3)
  | .prod, d => .mul d d (d + 3)
  | .fold, d => .addc d (d + 3) 0

/-- **The compiler**: value to cell `d`, level `k` read from cell `ctx[k]`. -/
def sr2lnkrexC : Sr2lnkrexE → ℕ → List ℕ → Sr2lnkreiP
  | .c n, d, _ => .ins (.cst d n)
  | .v k, d, ctx => .ins (.addc d (ctx.getD k 0) 0)
  | .add a b, d, ctx => .seqL [sr2lnkrexC a d ctx, sr2lnkrexC b (d + 1) ctx, .ins (.add d d (d + 1))]
  | .mul a b, d, ctx => .seqL [sr2lnkrexC a d ctx, sr2lnkrexC b (d + 1) ctx, .ins (.mul d d (d + 1))]
  | .sub a b, d, ctx => .seqL [sr2lnkrexC a d ctx, sr2lnkrexC b (d + 1) ctx,
      .ite d (d + 1) (.ins (.cst d 0)) (.sub d d (d + 1))]
  | .div a b, d, ctx => .seqL [sr2lnkrexC a d ctx, sr2lnkrexC b (d + 1) ctx, .ins (.div d d (d + 1))]
  | .pow2 a, d, ctx => .seqL [sr2lnkrexC a d ctx, .ins (.pow2 d d)]
  | .log2 a, d, ctx => .seqL [sr2lnkrexC a d ctx, .ins (.log2 d d)]
  | .tab l a, d, ctx => .seqL [sr2lnkrexC a d ctx, .ins (.tab d d l)]
  | .ld a, d, ctx => .seqL [sr2lnkrexC a d ctx, .ld d d]
  | .lt a b x y, d, ctx => .seqL [sr2lnkrexC a d ctx, sr2lnkrexC b (d + 1) ctx,
      .ite d (d + 1) (sr2lnkrexC x d ctx) (sr2lnkrexC y d ctx)]
  | .eq a b x y, d, ctx => .seqL [sr2lnkrexC a d ctx, sr2lnkrexC b (d + 1) ctx,
      .ieq d (d + 1) (sr2lnkrexC x d ctx) (sr2lnkrexC y d ctx)]
  | .red k n z b, d, ctx => .seqL [sr2lnkrexC z d ctx, sr2lnkrexC n (d + 1) ctx,
      .loop (d + 2) (d + 1) (.seqL [sr2lnkrexC b (d + 3) (sr2lnkrexBC k ctx d),
        .ins (sr2lnkrexCI k d)])]
  | .lett a b, d, ctx => .seqL [sr2lnkrexC a d ctx, sr2lnkrexC b (d + 1) (ctx ++ [d]),
      .ins (.addc d (d + 1) 0)]

/-! ## 3. Well-formedness -/

theorem sr2lnkrex_wr_seqL (l : List Sr2lnkreiP) :
    ∀ x ∈ (Sr2lnkreiP.seqL l).wr, ∃ p ∈ l, x ∈ p.wr := by
  induction l with
  | nil => simp [Sr2lnkreiP.seqL, Sr2lnkreiP.wr]
  | cons p t ih =>
    intro x hx
    simp only [Sr2lnkreiP.seqL, Sr2lnkreiP.wr, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ⟨p, by simp, hx⟩
    · obtain ⟨q, hq, hxq⟩ := ih x hx
      exact ⟨q, by simp [hq], hxq⟩

/-- The compiled program writes only cells in `[d, d + dep e)`. -/
theorem sr2lnkrex_wr : ∀ (e : Sr2lnkrexE) (d : ℕ) (ctx : List ℕ),
    ∀ x ∈ (sr2lnkrexC e d ctx).wr, d ≤ x ∧ x < d + sr2lnkrexDep e
  | .c n, d, ctx => by simp [sr2lnkrexC, Sr2lnkreiP.wr, Sr2lkriIns.o, sr2lnkrexDep]
  | .v k, d, ctx => by simp [sr2lnkrexC, Sr2lnkreiP.wr, Sr2lkriIns.o, sr2lnkrexDep]
  | .add a b, d, ctx => by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := sr2lnkrex_wr_seqL _ x hx
    have ha := sr2lnkrex_wr a d ctx; have hb := sr2lnkrex_wr b (d + 1) ctx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [sr2lnkrexDep]
    rcases hp with rfl | rfl | rfl
    · have := ha x hxp; omega
    · have := hb x hxp; omega
    · simp [Sr2lnkreiP.wr, Sr2lkriIns.o] at hxp; omega
  | .mul a b, d, ctx => by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := sr2lnkrex_wr_seqL _ x hx
    have ha := sr2lnkrex_wr a d ctx; have hb := sr2lnkrex_wr b (d + 1) ctx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [sr2lnkrexDep]
    rcases hp with rfl | rfl | rfl
    · have := ha x hxp; omega
    · have := hb x hxp; omega
    · simp [Sr2lnkreiP.wr, Sr2lkriIns.o] at hxp; omega
  | .sub a b, d, ctx => by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := sr2lnkrex_wr_seqL _ x hx
    have ha := sr2lnkrex_wr a d ctx; have hb := sr2lnkrex_wr b (d + 1) ctx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [sr2lnkrexDep]
    rcases hp with rfl | rfl | rfl
    · have := ha x hxp; omega
    · have := hb x hxp; omega
    · simp [Sr2lnkreiP.wr, Sr2lkriIns.o] at hxp; have := sr2lnkrex_dep_pos a; omega
  | .div a b, d, ctx => by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := sr2lnkrex_wr_seqL _ x hx
    have ha := sr2lnkrex_wr a d ctx; have hb := sr2lnkrex_wr b (d + 1) ctx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [sr2lnkrexDep]
    rcases hp with rfl | rfl | rfl
    · have := ha x hxp; omega
    · have := hb x hxp; omega
    · simp [Sr2lnkreiP.wr, Sr2lkriIns.o] at hxp; omega
  | .pow2 a, d, ctx => by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := sr2lnkrex_wr_seqL _ x hx
    have ha := sr2lnkrex_wr a d ctx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [sr2lnkrexDep]
    rcases hp with rfl | rfl
    · exact ha x hxp
    · simp [Sr2lnkreiP.wr, Sr2lkriIns.o] at hxp; have := sr2lnkrex_dep_pos a; omega
  | .log2 a, d, ctx => by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := sr2lnkrex_wr_seqL _ x hx
    have ha := sr2lnkrex_wr a d ctx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [sr2lnkrexDep]
    rcases hp with rfl | rfl
    · exact ha x hxp
    · simp [Sr2lnkreiP.wr, Sr2lkriIns.o] at hxp; have := sr2lnkrex_dep_pos a; omega
  | .tab l a, d, ctx => by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := sr2lnkrex_wr_seqL _ x hx
    have ha := sr2lnkrex_wr a d ctx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [sr2lnkrexDep]
    rcases hp with rfl | rfl
    · exact ha x hxp
    · simp [Sr2lnkreiP.wr, Sr2lkriIns.o] at hxp; have := sr2lnkrex_dep_pos a; omega
  | .ld a, d, ctx => by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := sr2lnkrex_wr_seqL _ x hx
    have ha := sr2lnkrex_wr a d ctx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [sr2lnkrexDep]
    rcases hp with rfl | rfl
    · exact ha x hxp
    · simp [Sr2lnkreiP.wr] at hxp; have := sr2lnkrex_dep_pos a; omega
  | .lt a b x' y', d, ctx => by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := sr2lnkrex_wr_seqL _ x hx
    have ha := sr2lnkrex_wr a d ctx; have hb := sr2lnkrex_wr b (d + 1) ctx
    have hx' := sr2lnkrex_wr x' d ctx; have hy' := sr2lnkrex_wr y' d ctx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [sr2lnkrexDep]
    rcases hp with rfl | rfl | rfl
    · have := ha x hxp; omega
    · have := hb x hxp; omega
    · simp only [Sr2lnkreiP.wr, List.mem_append] at hxp
      rcases hxp with h | h
      · have := hx' x h; omega
      · have := hy' x h; omega
  | .eq a b x' y', d, ctx => by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := sr2lnkrex_wr_seqL _ x hx
    have ha := sr2lnkrex_wr a d ctx; have hb := sr2lnkrex_wr b (d + 1) ctx
    have hx' := sr2lnkrex_wr x' d ctx; have hy' := sr2lnkrex_wr y' d ctx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [sr2lnkrexDep]
    rcases hp with rfl | rfl | rfl
    · have := ha x hxp; omega
    · have := hb x hxp; omega
    · simp only [Sr2lnkreiP.wr, List.mem_append] at hxp
      rcases hxp with h | h
      · have := hx' x h; omega
      · have := hy' x h; omega
  | .red k n z b, d, ctx => by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := sr2lnkrex_wr_seqL _ x hx
    have hz := sr2lnkrex_wr z d ctx; have hn := sr2lnkrex_wr n (d + 1) ctx
    have hb := sr2lnkrex_wr b (d + 3) (sr2lnkrexBC k ctx d)
    have hb1 := sr2lnkrex_dep_pos b
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [sr2lnkrexDep]
    rcases hp with rfl | rfl | rfl
    · have := hz x hxp; omega
    · have := hn x hxp; omega
    · simp only [Sr2lnkreiP.wr, List.mem_cons] at hxp
      rcases hxp with h | h
      · omega
      · obtain ⟨q, hq, hxq⟩ := sr2lnkrex_wr_seqL _ x h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · have := hb x hxq; omega
        · cases k <;> simp [Sr2lnkreiP.wr, sr2lnkrexCI, Sr2lkriIns.o] at hxq <;> omega
  | .lett a b, d, ctx => by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := sr2lnkrex_wr_seqL _ x hx
    have ha := sr2lnkrex_wr a d ctx; have hb := sr2lnkrex_wr b (d + 1) (ctx ++ [d])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [sr2lnkrexDep]
    rcases hp with rfl | rfl | rfl
    · have := ha x hxp; omega
    · have := hb x hxp; omega
    · simp [Sr2lnkreiP.wr, Sr2lkriIns.o] at hxp; omega

theorem sr2lnkrex_getD_lt {ctx : List ℕ} {D : ℕ} (h : ∀ x ∈ ctx, x < D) (hD : 0 < D) (k : ℕ) :
    ctx.getD k 0 < D := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : ctx[k]? with
  | none => simpa using hD
  | some x => simpa using h x (List.mem_of_getElem? hk)

theorem sr2lnkrex_seqL_wf {D : ℕ} : ∀ l : List Sr2lnkreiP, (∀ p ∈ l, p.Wf D) →
    (Sr2lnkreiP.seqL l).Wf D
  | [], _ => trivial
  | p :: t, h => ⟨h p (by simp), sr2lnkrex_seqL_wf t fun q hq => h q (by simp [hq])⟩

/-- **Well-formedness** of compiled programs. -/
theorem sr2lnkrex_wf {D : ℕ} : ∀ (e : Sr2lnkrexE) (d : ℕ) (ctx : List ℕ),
    (∀ x ∈ ctx, x < D) → d + sr2lnkrexDep e ≤ D → (sr2lnkrexC e d ctx).Wf D
  | .c n, d, ctx, _, hD => by
    simp only [sr2lnkrexC, Sr2lnkreiP.Wf, Sr2lkriIns.offs, sr2lnkrexDep] at *
    simp; omega
  | .v k, d, ctx, hc, hD => by
    simp only [sr2lnkrexC, Sr2lnkreiP.Wf, Sr2lkriIns.offs, sr2lnkrexDep] at *
    have := sr2lnkrex_getD_lt hc (by omega) k
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  | .add a b, d, ctx, hc, hD => by
    simp only [sr2lnkrexDep] at hD
    refine sr2lnkrex_seqL_wf _ fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact sr2lnkrex_wf a d ctx hc (by omega)
    · exact sr2lnkrex_wf b (d + 1) ctx hc (by omega)
    · simp [Sr2lnkreiP.Wf, Sr2lkriIns.offs]; have := sr2lnkrex_dep_pos b; omega
  | .mul a b, d, ctx, hc, hD => by
    simp only [sr2lnkrexDep] at hD
    refine sr2lnkrex_seqL_wf _ fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact sr2lnkrex_wf a d ctx hc (by omega)
    · exact sr2lnkrex_wf b (d + 1) ctx hc (by omega)
    · simp [Sr2lnkreiP.Wf, Sr2lkriIns.offs]; have := sr2lnkrex_dep_pos b; omega
  | .sub a b, d, ctx, hc, hD => by
    simp only [sr2lnkrexDep] at hD
    refine sr2lnkrex_seqL_wf _ fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact sr2lnkrex_wf a d ctx hc (by omega)
    · exact sr2lnkrex_wf b (d + 1) ctx hc (by omega)
    · simp [Sr2lnkreiP.Wf, Sr2lkriIns.offs]; have := sr2lnkrex_dep_pos b; omega
  | .div a b, d, ctx, hc, hD => by
    simp only [sr2lnkrexDep] at hD
    refine sr2lnkrex_seqL_wf _ fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact sr2lnkrex_wf a d ctx hc (by omega)
    · exact sr2lnkrex_wf b (d + 1) ctx hc (by omega)
    · simp [Sr2lnkreiP.Wf, Sr2lkriIns.offs]; have := sr2lnkrex_dep_pos b; omega
  | .pow2 a, d, ctx, hc, hD => by
    simp only [sr2lnkrexDep] at hD
    refine sr2lnkrex_seqL_wf _ fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact sr2lnkrex_wf a d ctx hc (by omega)
    · simp [Sr2lnkreiP.Wf, Sr2lkriIns.offs]; have := sr2lnkrex_dep_pos a; omega
  | .log2 a, d, ctx, hc, hD => by
    simp only [sr2lnkrexDep] at hD
    refine sr2lnkrex_seqL_wf _ fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact sr2lnkrex_wf a d ctx hc (by omega)
    · simp [Sr2lnkreiP.Wf, Sr2lkriIns.offs]; have := sr2lnkrex_dep_pos a; omega
  | .tab l a, d, ctx, hc, hD => by
    simp only [sr2lnkrexDep] at hD
    refine sr2lnkrex_seqL_wf _ fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact sr2lnkrex_wf a d ctx hc (by omega)
    · simp [Sr2lnkreiP.Wf, Sr2lkriIns.offs]; have := sr2lnkrex_dep_pos a; omega
  | .ld a, d, ctx, hc, hD => by
    simp only [sr2lnkrexDep] at hD
    refine sr2lnkrex_seqL_wf _ fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact sr2lnkrex_wf a d ctx hc (by omega)
    · simp [Sr2lnkreiP.Wf]; have := sr2lnkrex_dep_pos a; omega
  | .lt a b x y, d, ctx, hc, hD => by
    simp only [sr2lnkrexDep] at hD
    refine sr2lnkrex_seqL_wf _ fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact sr2lnkrex_wf a d ctx hc (by omega)
    · exact sr2lnkrex_wf b (d + 1) ctx hc (by omega)
    · have := sr2lnkrex_dep_pos b
      exact ⟨by omega, by omega, sr2lnkrex_wf x d ctx hc (by omega),
        sr2lnkrex_wf y d ctx hc (by omega)⟩
  | .eq a b x y, d, ctx, hc, hD => by
    simp only [sr2lnkrexDep] at hD
    refine sr2lnkrex_seqL_wf _ fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact sr2lnkrex_wf a d ctx hc (by omega)
    · exact sr2lnkrex_wf b (d + 1) ctx hc (by omega)
    · have := sr2lnkrex_dep_pos b
      exact ⟨by omega, by omega, sr2lnkrex_wf x d ctx hc (by omega),
        sr2lnkrex_wf y d ctx hc (by omega)⟩
  | .red k n z b, d, ctx, hc, hD => by
    simp only [sr2lnkrexDep] at hD
    have hb1 := sr2lnkrex_dep_pos b
    have hbc : ∀ x ∈ sr2lnkrexBC k ctx d, x < D := by
      intro x hx
      have : x ∈ ctx ∨ x = d + 2 ∨ x = d := by
        cases k <;> simp only [sr2lnkrexBC, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hx <;> tauto
      rcases this with h | h | h
      · exact hc x h
      · omega
      · omega
    refine sr2lnkrex_seqL_wf _ fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact sr2lnkrex_wf z d ctx hc (by omega)
    · exact sr2lnkrex_wf n (d + 1) ctx hc (by omega)
    · have hw := sr2lnkrex_wr b (d + 3) (sr2lnkrexBC k ctx d)
      have nw : ∀ y, y = d + 1 ∨ y = d + 2 → y ∉ (Sr2lnkreiP.seqL
          [sr2lnkrexC b (d + 3) (sr2lnkrexBC k ctx d), .ins (sr2lnkrexCI k d)]).wr := by
        intro y hy hm
        obtain ⟨q, hq, hyq⟩ := sr2lnkrex_wr_seqL _ y hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · have := hw y hyq; omega
        · cases k <;> simp [Sr2lnkreiP.wr, sr2lnkrexCI, Sr2lkriIns.o] at hyq <;> omega
      refine ⟨by omega, by omega, by omega, nw _ (Or.inr rfl), nw _ (Or.inl rfl), ?_⟩
      refine sr2lnkrex_seqL_wf _ fun q hq => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact sr2lnkrex_wf b (d + 3) _ hbc (by omega)
      · cases k <;> simp [Sr2lnkreiP.Wf, sr2lnkrexCI, Sr2lkriIns.offs] <;> omega
  | .lett a b, d, ctx, hc, hD => by
    simp only [sr2lnkrexDep] at hD
    have hb1 := sr2lnkrex_dep_pos b
    refine sr2lnkrex_seqL_wf _ fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact sr2lnkrex_wf a d ctx hc (by omega)
    · refine sr2lnkrex_wf b (d + 1) _ (fun x hx => ?_) (by omega)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · exact hc x hx
      · omega
    · simp [Sr2lnkreiP.Wf, Sr2lkriIns.offs]; omega


/-! ## 4. Correctness -/

section Spec

variable {W : ℤ} {S PB D : ℕ}

/-- The context cells (all below `d`) hold the environment. -/
def Sr2lnkrexRel (ctx env : List ℕ) (g : ℕ → ℤ) (d : ℕ) : Prop :=
  ctx.length = env.length ∧ ∀ k < env.length, ctx.getD k 0 < d ∧ g (ctx.getD k 0) = env.getD k 0

theorem sr2lnkrex_rel_keep {ctx env : List ℕ} {g g' : ℕ → ℤ} {d d' : ℕ}
    (h : Sr2lnkrexRel ctx env g d) (hd : d ≤ d') (hg : ∀ y < d, g' y = g y) :
    Sr2lnkrexRel ctx env g' d' :=
  ⟨h.1, fun k hk => ⟨by have := (h.2 k hk).1; omega, by rw [hg _ (h.2 k hk).1, (h.2 k hk).2]⟩⟩

theorem sr2lnkrex_rel_snoc {ctx env : List ℕ} {g : ℕ → ℤ} {d c : ℕ} {x : ℕ}
    (h : Sr2lnkrexRel ctx env g d) (hc : c < d) (hx : g c = x) :
    Sr2lnkrexRel (ctx ++ [c]) (env ++ [x]) g d := by
  have hl := h.1
  refine ⟨by simp [h.1], fun k hk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_or_ge k env.length with hk' | hk'
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hk']
    exact h.2 k hk'
  · have e : k = env.length := by omega
    subst e
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ le_rfl]
    simp [h.1, hc, hx]

theorem sr2lnkrex_rel_bc {k : Sr2lnkrexK} {ctx env : List ℕ} {g : ℕ → ℤ} {d j a : ℕ}
    (h : Sr2lnkrexRel ctx env g d) (hj : g (d + 2) = j) (ha : g d = a) :
    Sr2lnkrexRel (sr2lnkrexBC k ctx d) (sr2lnkrexBE k env j a) g (d + 3) := by
  have h3 := sr2lnkrex_rel_keep h (by omega : d ≤ d + 3) fun _ _ => rfl
  cases k
  · exact sr2lnkrex_rel_snoc h3 (by omega) hj
  · exact sr2lnkrex_rel_snoc h3 (by omega) hj
  · have := sr2lnkrex_rel_snoc (sr2lnkrex_rel_snoc h3 (by omega : d + 2 < d + 3) hj)
      (by omega : d < d + 3) ha
    simpa [sr2lnkrexBC, sr2lnkrexBE] using this

/-- Safe values are at most `W`. -/
theorem sr2lnkrex_ok_le {ν : ℕ → ℤ} : ∀ (e : Sr2lnkrexE) (env : List ℕ),
    sr2lnkrexOk W S PB D ν e env → ((sr2lnkrexEv ν e env : ℕ) : ℤ) ≤ W
  | .c n, env, h => h
  | .v k, env, h => h.2
  | .add a b, env, h => h.2.2
  | .mul a b, env, h => h.2.2
  | .sub a b, env, h => by
    have := sr2lnkrex_ok_le a env h.1
    simp only [sr2lnkrexEv]
    exact le_trans (by exact_mod_cast Nat.sub_le _ _) this
  | .div a b, env, h => by
    have := sr2lnkrex_ok_le a env h.1
    simp only [sr2lnkrexEv]
    exact le_trans (by exact_mod_cast Nat.div_le_self _ _) this
  | .pow2 a, env, h => by
    simp only [sr2lnkrexEv]
    exact le_trans (by exact_mod_cast (by omega : 2 ^ sr2lnkrexEv ν a env ≤
      2 ^ sr2lnkrexEv ν a env + sr2lnkrexEv ν a env + 1)) h.2
  | .log2 a, env, h => by
    simp only [sr2lnkrexEv]
    have h1 : Nat.log2 (sr2lnkrexEv ν a env) ≤ sr2lnkrexEv ν a env := by
      rcases Nat.eq_zero_or_pos (sr2lnkrexEv ν a env) with h0 | h0
      · rw [h0]; simp
      · exact (Nat.log2_lt (by omega)).2 Nat.lt_two_pow_self |>.le
    have h2 := h.2
    have : ((Nat.log2 (sr2lnkrexEv ν a env) : ℕ) : ℤ) ≤ sr2lnkrexEv ν a env := by exact_mod_cast h1
    have : (0 : ℤ) ≤ sr2lnkrexEv ν a env := by positivity
    linarith
  | .tab l a, env, h => by
    simp only [sr2lnkrexEv]
    rw [List.getD_eq_getElem?_getD]
    cases hx : l[sr2lnkrexEv ν a env]? with
    | none => simpa using le_trans (by positivity) h.2.2
    | some x => simpa using h.2.1 x (List.mem_of_getElem? hx)
  | .ld a, env, h => by
    simp only [sr2lnkrexEv]
    rw [Int.toNat_of_nonneg h.2.2.2.1]; exact h.2.2.2.2
  | .lt a b x y, env, h => by
    simp only [sr2lnkrexEv]
    have h3 := h.2.2
    split_ifs at h3 ⊢
    · exact sr2lnkrex_ok_le x env h3
    · exact sr2lnkrex_ok_le y env h3
  | .eq a b x y, env, h => by
    simp only [sr2lnkrexEv]
    have h3 := h.2.2
    split_ifs at h3 ⊢
    · exact sr2lnkrex_ok_le x env h3
    · exact sr2lnkrex_ok_le y env h3
  | .red k n z b, env, h => by
    simp only [sr2lnkrexEv]
    obtain ⟨oz, -, -, hb⟩ := h
    rcases Nat.eq_zero_or_pos (sr2lnkrexEv ν n env) with h0 | h0
    · rw [h0]; exact sr2lnkrex_ok_le z env oz
    · have := (hb (sr2lnkrexEv ν n env - 1) (by omega)).2
      rwa [Nat.sub_add_cancel h0] at this
  | .lett a b, env, h => sr2lnkrex_ok_le b _ h.2

theorem sr2lnkrex_ok_W0 {ν : ℕ → ℤ} {e : Sr2lnkrexE} {env : List ℕ}
    (h : sr2lnkrexOk W S PB D ν e env) : 0 ≤ W :=
  le_trans (by positivity) (sr2lnkrex_ok_le e env h)

/-- The postcondition of a compiled expression. -/
def Sr2lnkrexPost (ν : ℕ → ℤ) (e : Sr2lnkrexE) (env : List ℕ) (g ν₀ : ℕ → ℤ) (d : ℕ) :
    (ℕ → ℤ) → (ℕ → ℤ) → Prop :=
  fun g' ν' => ν' = ν₀ ∧ g' d = (sr2lnkrexEv ν e env : ℤ) ∧ ∀ y < d, g' y = g y

set_option maxHeartbeats 4000000 in
/-- **Correctness of the compiler.** -/
theorem sr2lnkrex_spec : ∀ (e : Sr2lnkrexE) (d : ℕ) (ctx env : List ℕ) (g ν : ℕ → ℤ),
    Sr2lnkrexRel ctx env g d → d + sr2lnkrexDep e ≤ D → sr2lnkrexOk W S PB D ν e env →
    Sr2lakqkSq W S PB D (sr2lnkrexC e d ctx) g ν (sr2lnkrexT ν e env)
      (Sr2lnkrexPost ν e env g ν d)
  | .c n, d, ctx, env, g, ν, hR, hD, hok => by
    simp only [sr2lnkrexDep] at hD
    refine sr2lakqk_sq_mono (sr2lnkreq_insE (S := S) (PB := PB) (ν := ν) (i := .cst d n)
      (by simp [Sr2lkriIns.offs]; omega) hok) (by simp [Sr2lkriIns.T, sr2lnkrexT]) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨rfl, by simp [Sr2lkriIns.o, Sr2lkriIns.val, sr2lnkrexEv], fun y hy => ?_⟩
    simp only [Sr2lkriIns.o]; rw [Function.update_of_ne (by omega)]
  | .v k, d, ctx, env, g, ν, hR, hD, hok => by
    simp only [sr2lnkrexDep] at hD
    obtain ⟨hk, hw⟩ := hok
    obtain ⟨hc, hg⟩ := hR.2 k hk
    have hW0 : (0 : ℤ) ≤ W := le_trans (by positivity) hw
    refine sr2lakqk_sq_mono (sr2lnkreq_insE (S := S) (PB := PB) (ν := ν)
      (i := .addc d (ctx.getD k 0) 0) (fun x hx => ?_) ?_)
      (by simp [Sr2lkriIns.T, sr2lnkrexT]) ?_
    · simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · simp only [Sr2lkriIns.Ok, hg]
      refine ⟨by simpa using hW0, ?_⟩
      rw [Nat.cast_zero, add_zero, abs_of_nonneg (by positivity)]; exact hw
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨rfl, ?_, fun y hy => ?_⟩
    · simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_self, hg, sr2lnkrexEv]; simp
    · simp only [Sr2lkriIns.o]; rw [Function.update_of_ne (by omega)]
  | .add a b, d, ctx, env, g, ν, hR, hD, hok => by
    simp only [sr2lnkrexDep] at hD
    obtain ⟨oa, ob, hw⟩ := hok
    have hb1 := sr2lnkrex_dep_pos b
    refine sr2lakqk_sq_mono (t := sr2lnkrexT ν a env + (sr2lnkrexT ν b env + (20 + 0))) ?_
      (by simp only [sr2lnkrexT]; omega) fun _ _ h => h
    refine sr2lnkreq_cons (sr2lnkrex_spec a d ctx env g ν hR (by omega) oa)
      fun g1 ν ⟨e1, v1, k1⟩ => ?_
    have e1s := e1.symm; subst e1s
    refine sr2lnkreq_cons (sr2lnkrex_spec b (d + 1) ctx env g1 ν
      (sr2lnkrex_rel_keep hR (by omega) k1) (by omega) ob) fun g2 ν2 ⟨e2, v2, k2⟩ => ?_
    have e2s := e2.symm; subst e2s
    have v1' : g2 d = (sr2lnkrexEv ν a env : ℤ) := by rw [k2 d (by omega), v1]
    refine sr2lnkreq_cons (sr2lnkreq_insT (t := 20) (i := .add d d (d + 1))
      (by simp [Sr2lkriIns.offs]; omega) ?_ (by simp [Sr2lkriIns.T])) ?_
    · simp only [Sr2lkriIns.Ok, v1', v2]
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast hw
    rintro g3 _ ⟨rfl, rfl⟩
    refine sr2lnkreq_nil ⟨rfl, ?_, fun y hy => ?_⟩
    · simp [Sr2lkriIns.o, Sr2lkriIns.val, sr2lnkrexEv, v1', v2]
    · simp only [Sr2lkriIns.o]
      rw [Function.update_of_ne (by omega), k2 y (by omega), k1 y hy]
  | .mul a b, d, ctx, env, g, ν, hR, hD, hok => by
    simp only [sr2lnkrexDep] at hD
    obtain ⟨oa, ob, hw⟩ := hok
    have hb1 := sr2lnkrex_dep_pos b
    refine sr2lakqk_sq_mono (t := sr2lnkrexT ν a env + (sr2lnkrexT ν b env + (20 + 0))) ?_
      (by simp only [sr2lnkrexT]; omega) fun _ _ h => h
    refine sr2lnkreq_cons (sr2lnkrex_spec a d ctx env g ν hR (by omega) oa)
      fun g1 ν ⟨e1, v1, k1⟩ => ?_
    have e1s := e1.symm; subst e1s
    refine sr2lnkreq_cons (sr2lnkrex_spec b (d + 1) ctx env g1 ν
      (sr2lnkrex_rel_keep hR (by omega) k1) (by omega) ob) fun g2 ν2 ⟨e2, v2, k2⟩ => ?_
    have e2s := e2.symm; subst e2s
    have v1' : g2 d = (sr2lnkrexEv ν a env : ℤ) := by rw [k2 d (by omega), v1]
    refine sr2lnkreq_cons (sr2lnkreq_insT (t := 20) (i := .mul d d (d + 1))
      (by simp [Sr2lkriIns.offs]; omega) ?_ (by simp [Sr2lkriIns.T])) ?_
    · simp only [Sr2lkriIns.Ok, v1', v2]
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast hw
    rintro g3 _ ⟨rfl, rfl⟩
    refine sr2lnkreq_nil ⟨rfl, ?_, fun y hy => ?_⟩
    · simp [Sr2lkriIns.o, Sr2lkriIns.val, sr2lnkrexEv, v1', v2]
    · simp only [Sr2lkriIns.o]
      rw [Function.update_of_ne (by omega), k2 y (by omega), k1 y hy]
  | .sub a b, d, ctx, env, g, ν, hR, hD, hok => by
    simp only [sr2lnkrexDep] at hD
    obtain ⟨oa, ob⟩ := hok
    have hb1 := sr2lnkrex_dep_pos b
    have hwa := sr2lnkrex_ok_le a env oa
    refine sr2lakqk_sq_mono (t := sr2lnkrexT ν a env + (sr2lnkrexT ν b env + ((12 + 15) + 0)))
      ?_ (by simp only [sr2lnkrexT]; omega) fun _ _ h => h
    refine sr2lnkreq_cons (sr2lnkrex_spec a d ctx env g ν hR (by omega) oa)
      fun g1 ν ⟨e1, v1, k1⟩ => ?_
    have e1s := e1.symm; subst e1s
    refine sr2lnkreq_cons (sr2lnkrex_spec b (d + 1) ctx env g1 ν
      (sr2lnkrex_rel_keep hR (by omega) k1) (by omega) ob) fun g2 ν2 ⟨e2, v2, k2⟩ => ?_
    have e2s := e2.symm; subst e2s
    have v1' : g2 d = (sr2lnkrexEv ν a env : ℤ) := by rw [k2 d (by omega), v1]
    refine sr2lnkreq_cons (sr2lakqk_sq_ite (by omega) (by omega) (fun hlt => ?_) (fun hlt => ?_))
      (fun g3 ν3 h => sr2lnkreq_nil h)
    · rw [v1', v2] at hlt
      have hlt' : sr2lnkrexEv ν a env < sr2lnkrexEv ν b env := by exact_mod_cast hlt
      refine sr2lakqk_sq_mono (sr2lnkreq_insE (i := .cst d 0) (by simp [Sr2lkriIns.offs]; omega)
        (by simpa [Sr2lkriIns.Ok] using sr2lnkrex_ok_W0 oa)) (by simp [Sr2lkriIns.T]) ?_
      rintro _ _ ⟨rfl, rfl⟩
      refine ⟨rfl, ?_, fun y hy => ?_⟩
      · simp [Sr2lkriIns.o, Sr2lkriIns.val, sr2lnkrexEv, Nat.sub_eq_zero_of_le hlt'.le]
      · simp only [Sr2lkriIns.o]
        rw [Function.update_of_ne (by omega), k2 y (by omega), k1 y hy]
    · rw [v1', v2] at hlt
      have hlt' : sr2lnkrexEv ν b env ≤ sr2lnkrexEv ν a env := by
        have : ¬ sr2lnkrexEv ν a env < sr2lnkrexEv ν b env := fun h => hlt (by exact_mod_cast h)
        omega
      refine sr2lakqk_sq_mono (sr2lnkreq_subE (o := d) (a := d) (b := d + 1) (by omega) (by omega)
        (by omega) ?_) le_rfl ?_
      · rw [v1', v2, abs_of_nonneg (by push_cast [hlt']; omega)]
        have : ((sr2lnkrexEv ν b env : ℕ) : ℤ) ≥ 0 := by positivity
        linarith
      rintro _ _ ⟨rfl, rfl⟩
      refine ⟨rfl, ?_, fun y hy => ?_⟩
      · simp [sr2lnkrexEv, v1', v2, Nat.cast_sub hlt']
      · rw [Function.update_of_ne (by omega), k2 y (by omega), k1 y hy]
  | .div a b, d, ctx, env, g, ν, hR, hD, hok => by
    simp only [sr2lnkrexDep] at hD
    obtain ⟨oa, ob, h1, hw⟩ := hok
    have hb1 := sr2lnkrex_dep_pos b
    refine sr2lakqk_sq_mono (t := sr2lnkrexT ν a env + (sr2lnkrexT ν b env +
      ((25 + srDivNatSteps (sr2lnkrexEv ν a env) (sr2lnkrexEv ν b env)) + 0))) ?_
      (by simp only [sr2lnkrexT]; omega) fun _ _ h => h
    refine sr2lnkreq_cons (sr2lnkrex_spec a d ctx env g ν hR (by omega) oa)
      fun g1 ν ⟨e1, v1, k1⟩ => ?_
    have e1s := e1.symm; subst e1s
    refine sr2lnkreq_cons (sr2lnkrex_spec b (d + 1) ctx env g1 ν
      (sr2lnkrex_rel_keep hR (by omega) k1) (by omega) ob) fun g2 ν2 ⟨e2, v2, k2⟩ => ?_
    have e2s := e2.symm; subst e2s
    have v1' : g2 d = (sr2lnkrexEv ν a env : ℤ) := by rw [k2 d (by omega), v1]
    refine sr2lnkreq_cons (sr2lnkreq_insT (i := .div d d (d + 1))
      (by simp [Sr2lkriIns.offs]; omega) ?_ (by simp [Sr2lkriIns.T, v1', v2])) ?_
    · simp only [Sr2lkriIns.Ok, v1', v2]
      refine ⟨by positivity, by exact_mod_cast h1, by exact_mod_cast hw⟩
    rintro g3 _ ⟨rfl, rfl⟩
    refine sr2lnkreq_nil ⟨rfl, ?_, fun y hy => ?_⟩
    · simp [Sr2lkriIns.o, Sr2lkriIns.val, sr2lnkrexEv, v1', v2]
    · simp only [Sr2lkriIns.o]
      rw [Function.update_of_ne (by omega), k2 y (by omega), k1 y hy]
  | .pow2 a, d, ctx, env, g, ν, hR, hD, hok => by
    simp only [sr2lnkrexDep] at hD
    obtain ⟨oa, hw⟩ := hok
    have ha1 := sr2lnkrex_dep_pos a
    refine sr2lakqk_sq_mono (t := sr2lnkrexT ν a env + ((50 + 30 * sr2lnkrexEv ν a env) + 0)) ?_
      (by simp only [sr2lnkrexT]; omega) fun _ _ h => h
    refine sr2lnkreq_cons (sr2lnkrex_spec a d ctx env g ν hR (by omega) oa)
      fun g1 ν ⟨e1, v1, k1⟩ => ?_
    have e1s := e1.symm; subst e1s
    refine sr2lnkreq_cons (sr2lnkreq_insT (i := .pow2 d d)
      (by simp [Sr2lkriIns.offs]; omega) ?_ (by simp [Sr2lkriIns.T, v1])) ?_
    · simp only [Sr2lkriIns.Ok, v1]
      exact ⟨by positivity, by simpa using hw⟩
    rintro g3 _ ⟨rfl, rfl⟩
    refine sr2lnkreq_nil ⟨rfl, ?_, fun y hy => ?_⟩
    · simp [Sr2lkriIns.o, Sr2lkriIns.val, sr2lnkrexEv, v1]
    · simp only [Sr2lkriIns.o]
      rw [Function.update_of_ne (by omega), k1 y hy]
  | .log2 a, d, ctx, env, g, ν, hR, hD, hok => by
    simp only [sr2lnkrexDep] at hD
    obtain ⟨oa, hw⟩ := hok
    have ha1 := sr2lnkrex_dep_pos a
    refine sr2lakqk_sq_mono (t := sr2lnkrexT ν a env +
      ((30 + srLog2Steps (sr2lnkrexEv ν a env)) + 0)) ?_
      (by simp only [sr2lnkrexT]; omega) fun _ _ h => h
    refine sr2lnkreq_cons (sr2lnkrex_spec a d ctx env g ν hR (by omega) oa)
      fun g1 ν ⟨e1, v1, k1⟩ => ?_
    have e1s := e1.symm; subst e1s
    refine sr2lnkreq_cons (sr2lnkreq_insT (i := .log2 d d)
      (by simp [Sr2lkriIns.offs]; omega) ?_ (by simp [Sr2lkriIns.T, v1])) ?_
    · simp only [Sr2lkriIns.Ok, v1]
      exact ⟨by positivity, hw⟩
    rintro g3 _ ⟨rfl, rfl⟩
    refine sr2lnkreq_nil ⟨rfl, ?_, fun y hy => ?_⟩
    · simp [Sr2lkriIns.o, Sr2lkriIns.val, sr2lnkrexEv, v1]
    · simp only [Sr2lkriIns.o]
      rw [Function.update_of_ne (by omega), k1 y hy]
  | .tab l a, d, ctx, env, g, ν, hR, hD, hok => by
    simp only [sr2lnkrexDep] at hD
    obtain ⟨oa, hw1, hw2⟩ := hok
    have ha1 := sr2lnkrex_dep_pos a
    refine sr2lakqk_sq_mono (t := sr2lnkrexT ν a env + (15 * (l.length + 1) + 0)) ?_
      (by simp only [sr2lnkrexT]; omega) fun _ _ h => h
    refine sr2lnkreq_cons (sr2lnkrex_spec a d ctx env g ν hR (by omega) oa)
      fun g1 ν ⟨e1, v1, k1⟩ => ?_
    have e1s := e1.symm; subst e1s
    refine sr2lnkreq_cons (sr2lnkreq_insT (i := .tab d d l)
      (by simp [Sr2lkriIns.offs]; omega) ?_ (by simp [Sr2lkriIns.T])) ?_
    · simp only [Sr2lkriIns.Ok, v1]
      exact ⟨by positivity, hw1, hw2⟩
    rintro g3 _ ⟨rfl, rfl⟩
    refine sr2lnkreq_nil ⟨rfl, ?_, fun y hy => ?_⟩
    · simp [Sr2lkriIns.o, Sr2lkriIns.val, sr2lnkrexEv, v1]
    · simp only [Sr2lkriIns.o]
      rw [Function.update_of_ne (by omega), k1 y hy]
  | .ld a, d, ctx, env, g, ν, hR, hD, hok => by
    simp only [sr2lnkrexDep] at hD
    obtain ⟨oa, hS, hout, h0, hw⟩ := hok
    have ha1 := sr2lnkrex_dep_pos a
    refine sr2lakqk_sq_mono (t := sr2lnkrexT ν a env + (15 + 0)) ?_
      (by simp only [sr2lnkrexT]; omega) fun _ _ h => h
    refine sr2lnkreq_cons (sr2lnkrex_spec a d ctx env g ν hR (by omega) oa)
      fun g1 ν ⟨e1, v1, k1⟩ => ?_
    have e1s := e1.symm; subst e1s
    refine sr2lnkreq_cons (sr2lnkreq_ldE (o := d) (a := d) (by omega) (by omega) v1 hS
      (by rcases hout with h | h <;> [left; right] <;> omega)) ?_
    rintro g3 _ ⟨rfl, rfl⟩
    refine sr2lnkreq_nil ⟨rfl, ?_, fun y hy => ?_⟩
    · simp [sr2lnkrexEv, Int.toNat_of_nonneg h0]
    · rw [Function.update_of_ne (by omega), k1 y hy]
  | .lt a b x y, d, ctx, env, g, ν, hR, hD, hok => by
    simp only [sr2lnkrexDep] at hD
    obtain ⟨oa, ob, oxy⟩ := hok
    have hb1 := sr2lnkrex_dep_pos b
    refine sr2lakqk_sq_mono (t := sr2lnkrexT ν a env + (sr2lnkrexT ν b env + ((12 +
      (if sr2lnkrexEv ν a env < sr2lnkrexEv ν b env then sr2lnkrexT ν x env
        else sr2lnkrexT ν y env)) + 0))) ?_ (by simp only [sr2lnkrexT]; omega) fun _ _ h => h
    refine sr2lnkreq_cons (sr2lnkrex_spec a d ctx env g ν hR (by omega) oa)
      fun g1 ν ⟨e1, v1, k1⟩ => ?_
    have e1s := e1.symm; subst e1s
    refine sr2lnkreq_cons (sr2lnkrex_spec b (d + 1) ctx env g1 ν
      (sr2lnkrex_rel_keep hR (by omega) k1) (by omega) ob) fun g2 ν2 ⟨e2, v2, k2⟩ => ?_
    have e2s := e2.symm; subst e2s
    have v1' : g2 d = (sr2lnkrexEv ν a env : ℤ) := by rw [k2 d (by omega), v1]
    have hR2 : Sr2lnkrexRel ctx env g2 d :=
      sr2lnkrex_rel_keep hR le_rfl fun y hy => by rw [k2 y (by omega), k1 y hy]
    refine sr2lnkreq_cons (sr2lakqk_sq_ite (by omega) (by omega) (fun hlt => ?_) (fun hlt => ?_))
      (fun g3 ν3 h => sr2lnkreq_nil h)
    · rw [v1', v2] at hlt
      have hlt' : sr2lnkrexEv ν a env < sr2lnkrexEv ν b env := by exact_mod_cast hlt
      rw [if_pos hlt'] at oxy ⊢
      refine sr2lakqk_sq_mono (sr2lnkrex_spec x d ctx env g2 ν hR2 (by omega) oxy) le_rfl ?_
      rintro g' ν' ⟨h1, h2, h3⟩
      refine ⟨h1, by rw [h2]; simp [sr2lnkrexEv, hlt'], fun y hy => ?_⟩
      rw [h3 y hy, k2 y (by omega), k1 y hy]
    · rw [v1', v2] at hlt
      have hlt' : ¬ sr2lnkrexEv ν a env < sr2lnkrexEv ν b env := fun h => hlt (by exact_mod_cast h)
      rw [if_neg hlt'] at oxy ⊢
      refine sr2lakqk_sq_mono (sr2lnkrex_spec y d ctx env g2 ν hR2 (by omega) oxy) le_rfl ?_
      rintro g' ν' ⟨h1, h2, h3⟩
      refine ⟨h1, by rw [h2]; simp [sr2lnkrexEv, hlt'], fun y hy => ?_⟩
      rw [h3 y hy, k2 y (by omega), k1 y hy]
  | .eq a b x y, d, ctx, env, g, ν, hR, hD, hok => by
    simp only [sr2lnkrexDep] at hD
    obtain ⟨oa, ob, oxy⟩ := hok
    have hb1 := sr2lnkrex_dep_pos b
    refine sr2lakqk_sq_mono (t := sr2lnkrexT ν a env + (sr2lnkrexT ν b env + ((12 +
      (if sr2lnkrexEv ν a env = sr2lnkrexEv ν b env then sr2lnkrexT ν x env
        else sr2lnkrexT ν y env)) + 0))) ?_ (by simp only [sr2lnkrexT]; omega) fun _ _ h => h
    refine sr2lnkreq_cons (sr2lnkrex_spec a d ctx env g ν hR (by omega) oa)
      fun g1 ν ⟨e1, v1, k1⟩ => ?_
    have e1s := e1.symm; subst e1s
    refine sr2lnkreq_cons (sr2lnkrex_spec b (d + 1) ctx env g1 ν
      (sr2lnkrex_rel_keep hR (by omega) k1) (by omega) ob) fun g2 ν2 ⟨e2, v2, k2⟩ => ?_
    have e2s := e2.symm; subst e2s
    have v1' : g2 d = (sr2lnkrexEv ν a env : ℤ) := by rw [k2 d (by omega), v1]
    have hR2 : Sr2lnkrexRel ctx env g2 d :=
      sr2lnkrex_rel_keep hR le_rfl fun y hy => by rw [k2 y (by omega), k1 y hy]
    refine sr2lnkreq_cons (sr2lakqk_sq_ieq (by omega) (by omega) (fun hlt => ?_) (fun hlt => ?_))
      (fun g3 ν3 h => sr2lnkreq_nil h)
    · rw [v1', v2] at hlt
      have hlt' : sr2lnkrexEv ν a env = sr2lnkrexEv ν b env := by exact_mod_cast hlt
      rw [if_pos hlt'] at oxy ⊢
      refine sr2lakqk_sq_mono (sr2lnkrex_spec x d ctx env g2 ν hR2 (by omega) oxy) le_rfl ?_
      rintro g' ν' ⟨h1, h2, h3⟩
      refine ⟨h1, by rw [h2]; simp [sr2lnkrexEv, hlt'], fun y hy => ?_⟩
      rw [h3 y hy, k2 y (by omega), k1 y hy]
    · rw [v1', v2] at hlt
      have hlt' : ¬ sr2lnkrexEv ν a env = sr2lnkrexEv ν b env := fun h => hlt (by rw [h])
      rw [if_neg hlt'] at oxy ⊢
      refine sr2lakqk_sq_mono (sr2lnkrex_spec y d ctx env g2 ν hR2 (by omega) oxy) le_rfl ?_
      rintro g' ν' ⟨h1, h2, h3⟩
      refine ⟨h1, by rw [h2]; simp [sr2lnkrexEv, hlt'], fun y hy => ?_⟩
      rw [h3 y hy, k2 y (by omega), k1 y hy]
  | .lett a b, d, ctx, env, g, ν, hR, hD, hok => by
    simp only [sr2lnkrexDep] at hD
    obtain ⟨oa, ob⟩ := hok
    have hb1 := sr2lnkrex_dep_pos b
    refine sr2lakqk_sq_mono (t := sr2lnkrexT ν a env +
      (sr2lnkrexT ν b (env ++ [sr2lnkrexEv ν a env]) + (15 + 0))) ?_
      (by simp only [sr2lnkrexT]; omega) fun _ _ h => h
    refine sr2lnkreq_cons (sr2lnkrex_spec a d ctx env g ν hR (by omega) oa)
      fun g1 ν ⟨e1, v1, k1⟩ => ?_
    have e1s := e1.symm; subst e1s
    have hR1 : Sr2lnkrexRel (ctx ++ [d]) (env ++ [sr2lnkrexEv ν a env]) g1 (d + 1) :=
      sr2lnkrex_rel_snoc (sr2lnkrex_rel_keep hR (by omega) k1) (by omega) v1
    refine sr2lnkreq_cons (sr2lnkrex_spec b (d + 1) _ _ g1 ν hR1 (by omega) ob)
      fun g2 ν2 ⟨e2, v2, k2⟩ => ?_
    have e2s := e2.symm; subst e2s
    have hW0 := sr2lnkrex_ok_W0 oa
    have hwb := sr2lnkrex_ok_le b _ ob
    refine sr2lnkreq_cons (sr2lnkreq_insT (t := 15) (i := .addc d (d + 1) 0)
      (by simp [Sr2lkriIns.offs]; omega) ?_ (by simp [Sr2lkriIns.T])) ?_
    · simp only [Sr2lkriIns.Ok, v2]
      refine ⟨by simpa using hW0, ?_⟩
      rw [Nat.cast_zero, add_zero, abs_of_nonneg (by positivity)]; exact hwb
    rintro g3 _ ⟨rfl, rfl⟩
    refine sr2lnkreq_nil ⟨rfl, ?_, fun y hy => ?_⟩
    · simp [Sr2lkriIns.o, Sr2lkriIns.val, sr2lnkrexEv, v2]
    · simp only [Sr2lkriIns.o]
      rw [Function.update_of_ne (by omega), k2 y (by omega), k1 y hy]
  | .red k n z b, d, ctx, env, g, ν, hR, hD, hok => by
    simp only [sr2lnkrexDep] at hD
    obtain ⟨oz, on, hnW, hbod⟩ := hok
    have hb1 := sr2lnkrex_dep_pos b
    have hn1 := sr2lnkrex_dep_pos n
    have hW0 := sr2lnkrex_ok_W0 oz
    set F : List ℕ → ℕ := fun e => sr2lnkrexEv ν b e with hF
    set m := sr2lnkrexEv ν n env with hm
    set z0 := sr2lnkrexEv ν z env with hz0
    set It := sr2lnkrexIt k F env z0 with hIt
    set sup := (range m).sup (fun j => sr2lnkrexT ν b (sr2lnkrexBE k env j (It j))) with hsup
    refine sr2lakqk_sq_mono (t := sr2lnkrexT ν z env + (sr2lnkrexT ν n env +
      ((30 + m * ((sup + (20 + 0)) + 30)) + 0))) ?_
      (le_of_eq (by simp only [sr2lnkrexT]; rw [← hm, ← hF, ← hz0, ← hIt, ← hsup]; ring))
      fun _ _ h => h
    refine sr2lnkreq_cons (sr2lnkrex_spec z d ctx env g ν hR (by omega) oz)
      fun g1 ν ⟨e1, v1, k1⟩ => ?_
    have e1s := e1.symm; subst e1s
    refine sr2lnkreq_cons (sr2lnkrex_spec n (d + 1) ctx env g1 ν
      (sr2lnkrex_rel_keep hR (by omega) k1) (by omega) on) fun g2 ν2 ⟨e2, v2, k2⟩ => ?_
    have e2s := e2.symm; subst e2s
    have v1' : g2 d = (z0 : ℤ) := by rw [k2 d (by omega), v1]
    refine sr2lnkreq_cons (sr2lakqk_sq_loop (c := d + 2) (n := d + 1)
      (fun j g' ν' => ν' = ν ∧ g' d = (It j : ℤ) ∧ g' (d + 1) = (m : ℤ) ∧ ∀ y < d, g' y = g y)
      (sup + (20 + 0)) m (by omega) (by omega) v2 hnW ⟨rfl, ?_, ?_, fun y hy => ?_⟩ ?_)
      fun g3 ν3 h => sr2lnkreq_nil ⟨h.1, ?_, h.2.2.2⟩
    · rw [Function.update_of_ne (by omega), v1']; rfl
    · rw [Function.update_of_ne (by omega), v2]
    · rw [Function.update_of_ne (by omega), k2 y (by omega), k1 y hy]
    · rintro j hj g' ν' ⟨e', hd', hd1', hk'⟩ hc'
      subst e'
      have hRj : Sr2lnkrexRel (sr2lnkrexBC k ctx d) (sr2lnkrexBE k env j (It j)) g' (d + 3) := by
        refine sr2lnkrex_rel_bc (sr2lnkrex_rel_keep hR le_rfl hk') hc' ?_
        rw [hd']
      obtain ⟨ob, hbW⟩ := hbod j hj
      have hle : sr2lnkrexT ν' b (sr2lnkrexBE k env j (It j)) ≤ sup := by
        rw [hsup]
        exact Finset.le_sup (f := fun j => sr2lnkrexT ν' b (sr2lnkrexBE k env j (It j)))
          (mem_range.2 hj)
      refine sr2lnkreq_cons (sr2lakqk_sq_mono (sr2lnkrex_spec b (d + 3) _ _ g' _ hRj (by omega) ob)
        hle fun _ _ h => h) fun g4 ν4 ⟨e4, v4, k4⟩ => ?_
      have e4s := e4.symm; subst e4s
      have hd4 : g4 d = (It j : ℤ) := by rw [k4 d (by omega), hd']
      have hIt1 : It (j + 1) = sr2lnkrexCmb k (It j) (F (sr2lnkrexBE k env j (It j))) := rfl
      have hval : (sr2lnkrexCI k d).val g4 = (It (j + 1) : ℤ) ∧ (sr2lnkrexCI k d).o = d := by
        rw [hIt1]
        cases k <;> simp [sr2lnkrexCI, Sr2lkriIns.val, Sr2lkriIns.o, sr2lnkrexCmb, hd4, v4, hF]
      refine sr2lnkreq_cons (sr2lnkreq_insT (t := 20) (i := sr2lnkrexCI k d)
        (by cases k <;> simp [sr2lnkrexCI, Sr2lkriIns.offs] <;> omega) ?_
        (by cases k <;> simp [sr2lnkrexCI, Sr2lkriIns.T])) ?_
      · have hbW' : ((sr2lnkrexCmb k (It j) (F (sr2lnkrexBE k env j (It j))) : ℕ) : ℤ) ≤ W := hbW
        cases k <;> simp only [sr2lnkrexCI, Sr2lkriIns.Ok, hd4, v4] <;>
          simp only [sr2lnkrexCmb] at hbW'
        · rw [abs_of_nonneg (by positivity)]; exact_mod_cast hbW'
        · rw [abs_of_nonneg (by positivity)]; exact_mod_cast hbW'
        · refine ⟨by simpa using hW0, ?_⟩
          rw [Nat.cast_zero, add_zero, abs_of_nonneg (by positivity)]; exact hbW'
      rintro g5 _ ⟨rfl, rfl⟩
      refine sr2lnkreq_nil ⟨rfl, ?_, ?_, fun y hy => ?_⟩
      · rw [Function.update_of_ne (by omega), hval.2, Function.update_self, hval.1]
      · rw [Function.update_of_ne (by omega), hval.2, Function.update_of_ne (by omega),
          k4 _ (by omega), hd1']
      · rw [Function.update_of_ne (by omega), hval.2, Function.update_of_ne (by omega),
          k4 _ (by omega), hk' y hy]
    · rw [h.2.1]; rfl

end Spec

/-! ## 5. An expression as a procedure -/

/-- The procedure body of an expression with `na` arguments (block base in argument `pb`). -/
def sr2lnkrexBody (na pb iDiv iPow iLog : ℕ) (e : Sr2lnkrexE) : Stmt :=
  sr2lnkrtEdBw na pb na iDiv iPow iLog na (sr2lnkrexC e na (List.range na))

theorem sr2lnkrex_rel_args {PB : ℕ} {args : List ℤ} {μ : ℕ → ℤ} (hnn : ∀ a ∈ args, 0 ≤ a) :
    Sr2lnkrexRel (List.range args.length) (args.map Int.toNat)
      (fun o => sr2lnkrtEdIn PB args μ (PB + o)) args.length := by
  refine ⟨by simp, fun k hk => ?_⟩
  simp only [List.length_map] at hk
  have e1 : (List.range args.length).getD k 0 = k := by
    rw [List.getD_eq_getElem _ _ (by simpa using hk)]; simp
  rw [e1]
  refine ⟨hk, ?_⟩
  show sr2lnkrtEdIn PB args μ (PB + k) = _
  rw [sr2lnkrtEd_in_get hk]
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp only [List.getElem_map]
  rw [Int.toNat_of_nonneg (hnn _ (List.getElem_mem hk))]

set_option maxHeartbeats 1000000 in
/-- **An expression as a procedure**: it returns the value of `e` at the arguments and keeps
every cell below the block. -/
theorem sr2lnkrex_meets {lim : Limits} {P : Program} {dp p na pb iDiv iPow iLog PB D : ℕ}
    {e : Sr2lnkrexE} (hp : P[p]? = some (sr2lnkrexBody na pb iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {args : List ℤ} {μ : ℕ → ℤ}
    (hlen : args.length = na) (hpb : pb < na) (hPB : args.getD pb 0 = (PB : ℤ))
    (hD : na + sr2lnkrexDep e ≤ D) (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : dp < lim.depth) (hnn : ∀ a ∈ args, 0 ≤ a)
    (hok : sr2lnkrexOk lim.word lim.space PB D (sr2lnkrtEdIn PB args μ) e
      (args.map Int.toNat)) :
    Meets lim P p dp args μ
      (10 * na + sr2lnkrexT (sr2lnkrtEdIn PB args μ) e (args.map Int.toNat) + 10)
      fun res μ' => res = (sr2lnkrexEv (sr2lnkrtEdIn PB args μ) e (args.map Int.toNat) : ℤ) ∧
        ∀ a < PB, μ' a = μ a := by
  subst hlen
  set μ0 := sr2lnkrtEdIn PB args μ with hμ0
  have hR := sr2lnkrex_rel_args (PB := PB) (μ := μ) hnn
  have hsq := sr2lnkrex_spec (S := lim.space) (PB := PB) (D := D) e args.length _ _ _ μ0 hR
    (by omega) hok
  obtain ⟨hok', hT, ⟨g', ν', hrep, hv, hval, -⟩, hkeep⟩ := hsq μ0 ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hwf := sr2lnkrex_wf (D := D) e args.length (List.range args.length)
    (fun x hx => by have := List.mem_range.1 hx; omega) hD
  have hm := sr2lnkrtEdBw_meets (lim := lim) (dp := dp) (PB := PB) (D := D) hp hdiv hpow hlog
    rfl hpb hPB le_rfl (by have := sr2lnkrex_dep_pos e; omega)
    (by have := sr2lnkrex_dep_pos e; omega) hsp hsw hd hwf hok'
  rw [← hμ0] at hm
  refine hm.mono (by unfold sr2lnkrtEdBwT; omega) fun res μ' ⟨h1, h2⟩ => ⟨?_, fun a ha => ?_⟩
  · rw [h2, hrep.1 _ (by have := sr2lnkrex_dep_pos e; omega), hval]
  · rw [h1, hkeep a ha, hμ0, sr2lnkrtEd_in_out (Or.inl ha)]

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
# W16(d) nested kind RAM: a compositional calculus for expressions (`ModSr2LayNestedKindRamPeExG`)

Prefix `sr2lnkrexg`. `Sr2lnkrexG W S PB D ν e env v t` says that the expression `e`
(ModSr2LayNestedKindRamPeEx) has value `v`, is safe (`sr2lnkrexOk`) and runs in at most `t` steps
at the environment `env`. One rule per construct (`sr2lnkrexg_c`, `_v`, `_add`, …, `_sum`,
`_prod`, `_fold`, `_lett`), so a big expression is verified bottom-up without unfolding the
semantics again.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **Value `v`, safe, time at most `t`.** -/
def Sr2lnkrexG (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (e : Sr2lnkrexE) (env : List ℕ) (v t : ℕ) :
    Prop :=
  sr2lnkrexEv ν e env = v ∧ sr2lnkrexOk W S PB D ν e env ∧ sr2lnkrexT ν e env ≤ t

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem mono {e : Sr2lnkrexE} {v t t' : ℕ} (h : Sr2lnkrexG W S PB D ν e env v t) (ht : t ≤ t') :
    Sr2lnkrexG W S PB D ν e env v t' := ⟨h.1, h.2.1, h.2.2.trans ht⟩

theorem le {e : Sr2lnkrexE} {v t : ℕ} (h : Sr2lnkrexG W S PB D ν e env v t) : (v : ℤ) ≤ W := by
  rw [← h.1]; exact sr2lnkrex_ok_le e env h.2.1

theorem W0 {e : Sr2lnkrexE} {v t : ℕ} (h : Sr2lnkrexG W S PB D ν e env v t) : 0 ≤ W :=
  le_trans (by positivity) h.le

theorem c {n : ℕ} (h : (n : ℤ) ≤ W) : Sr2lnkrexG W S PB D ν (.c n) env n 10 :=
  ⟨rfl, h, le_rfl⟩

theorem v {k : ℕ} (hk : k < env.length) (h : ((env.getD k 0 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.v k) env (env.getD k 0) 15 :=
  ⟨rfl, ⟨hk, h⟩, le_rfl⟩

theorem add {a b : Sr2lnkrexE} {x y ta tb : ℕ} (ha : Sr2lnkrexG W S PB D ν a env x ta)
    (hb : Sr2lnkrexG W S PB D ν b env y tb) (h : ((x + y : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.add a b) env (x + y) (ta + tb + 20) := by
  refine ⟨by simp [sr2lnkrexEv, ha.1, hb.1], ⟨ha.2.1, hb.2.1, by rw [ha.1, hb.1]; exact h⟩, ?_⟩
  simp only [sr2lnkrexT]; have := ha.2.2; have := hb.2.2; omega

theorem mul {a b : Sr2lnkrexE} {x y ta tb : ℕ} (ha : Sr2lnkrexG W S PB D ν a env x ta)
    (hb : Sr2lnkrexG W S PB D ν b env y tb) (h : ((x * y : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.mul a b) env (x * y) (ta + tb + 20) := by
  refine ⟨by simp [sr2lnkrexEv, ha.1, hb.1], ⟨ha.2.1, hb.2.1, by rw [ha.1, hb.1]; exact h⟩, ?_⟩
  simp only [sr2lnkrexT]; have := ha.2.2; have := hb.2.2; omega

theorem sub {a b : Sr2lnkrexE} {x y ta tb : ℕ} (ha : Sr2lnkrexG W S PB D ν a env x ta)
    (hb : Sr2lnkrexG W S PB D ν b env y tb) :
    Sr2lnkrexG W S PB D ν (.sub a b) env (x - y) (ta + tb + 27) := by
  refine ⟨by simp [sr2lnkrexEv, ha.1, hb.1], ⟨ha.2.1, hb.2.1⟩, ?_⟩
  simp only [sr2lnkrexT]; have := ha.2.2; have := hb.2.2; omega

theorem div {a b : Sr2lnkrexE} {x y ta tb : ℕ} (ha : Sr2lnkrexG W S PB D ν a env x ta)
    (hb : Sr2lnkrexG W S PB D ν b env y tb) (hy : 1 ≤ y) (h : ((x + y + 1 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.div a b) env (x / y) (ta + tb + 25 + srDivNatSteps x y) := by
  refine ⟨by simp [sr2lnkrexEv, ha.1, hb.1],
    ⟨ha.2.1, hb.2.1, by rw [hb.1]; exact hy, by rw [ha.1, hb.1]; exact h⟩, ?_⟩
  simp only [sr2lnkrexT, ha.1, hb.1]; have := ha.2.2; have := hb.2.2; omega

theorem pow2 {a : Sr2lnkrexE} {x ta : ℕ} (ha : Sr2lnkrexG W S PB D ν a env x ta)
    (h : ((2 ^ x + x + 1 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.pow2 a) env (2 ^ x) (ta + 50 + 30 * x) := by
  refine ⟨by simp [sr2lnkrexEv, ha.1], ⟨ha.2.1, by rw [ha.1]; exact h⟩, ?_⟩
  simp only [sr2lnkrexT, ha.1]; have := ha.2.2; omega

theorem log2 {a : Sr2lnkrexE} {x ta : ℕ} (ha : Sr2lnkrexG W S PB D ν a env x ta)
    (h : 2 * (x : ℤ) + 2 ≤ W) :
    Sr2lnkrexG W S PB D ν (.log2 a) env (Nat.log2 x) (ta + 30 + srLog2Steps x) := by
  refine ⟨by simp [sr2lnkrexEv, ha.1], ⟨ha.2.1, by rw [ha.1]; exact h⟩, ?_⟩
  simp only [sr2lnkrexT, ha.1]; have := ha.2.2; omega

theorem tab {l : List ℕ} {a : Sr2lnkrexE} {x ta : ℕ} (ha : Sr2lnkrexG W S PB D ν a env x ta)
    (hl : ∀ y ∈ l, (y : ℤ) ≤ W) (hlen : (l.length : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.tab l a) env (l.getD x 0) (ta + 15 * (l.length + 1)) := by
  refine ⟨by simp [sr2lnkrexEv, ha.1], ⟨ha.2.1, hl, hlen⟩, ?_⟩
  simp only [sr2lnkrexT]; have := ha.2.2; omega

theorem ld {a : Sr2lnkrexE} {x ta : ℕ} (ha : Sr2lnkrexG W S PB D ν a env x ta) (hS : x < S)
    (hout : x < PB ∨ PB + D ≤ x) (h0 : 0 ≤ ν x) (hW : ν x ≤ W) :
    Sr2lnkrexG W S PB D ν (.ld a) env (ν x).toNat (ta + 15) := by
  refine ⟨by simp [sr2lnkrexEv, ha.1], ⟨ha.2.1, by rw [ha.1]; exact hS, by rw [ha.1]; exact hout,
    by rw [ha.1]; exact h0, by rw [ha.1]; exact hW⟩, ?_⟩
  simp only [sr2lnkrexT]; have := ha.2.2; omega

/-- A memory read of a known value. -/
theorem ldv {a : Sr2lnkrexE} {x ta y : ℕ} (ha : Sr2lnkrexG W S PB D ν a env x ta) (hS : x < S)
    (hout : x < PB ∨ PB + D ≤ x) (hy : ν x = y) (hW : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.ld a) env y (ta + 15) := by
  have := ld ha hS hout (by rw [hy]; positivity) (by rw [hy]; exact hW)
  rwa [hy, Int.toNat_natCast] at this

theorem lt {a b p q : Sr2lnkrexE} {x y ta tb vp vq tp tq : ℕ}
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hb : Sr2lnkrexG W S PB D ν b env y tb)
    (hp : x < y → Sr2lnkrexG W S PB D ν p env vp tp)
    (hq : ¬ x < y → Sr2lnkrexG W S PB D ν q env vq tq) :
    Sr2lnkrexG W S PB D ν (.lt a b p q) env (if x < y then vp else vq) (ta + tb + 12 + max tp tq) := by
  by_cases hxy : x < y
  · have h := hp hxy
    refine ⟨by simp [sr2lnkrexEv, ha.1, hb.1, hxy, h.1], ⟨ha.2.1, hb.2.1, ?_⟩, ?_⟩
    · rw [ha.1, hb.1, if_pos hxy]; exact h.2.1
    · simp only [sr2lnkrexT, ha.1, hb.1, if_pos hxy]
      have := ha.2.2; have := hb.2.2; have := h.2.2; have := le_max_left tp tq; omega
  · have h := hq hxy
    refine ⟨by simp [sr2lnkrexEv, ha.1, hb.1, hxy, h.1], ⟨ha.2.1, hb.2.1, ?_⟩, ?_⟩
    · rw [ha.1, hb.1, if_neg hxy]; exact h.2.1
    · simp only [sr2lnkrexT, ha.1, hb.1, if_neg hxy]
      have := ha.2.2; have := hb.2.2; have := h.2.2; have := le_max_right tp tq; omega

theorem eq {a b p q : Sr2lnkrexE} {x y ta tb vp vq tp tq : ℕ}
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hb : Sr2lnkrexG W S PB D ν b env y tb)
    (hp : x = y → Sr2lnkrexG W S PB D ν p env vp tp)
    (hq : ¬ x = y → Sr2lnkrexG W S PB D ν q env vq tq) :
    Sr2lnkrexG W S PB D ν (.eq a b p q) env (if x = y then vp else vq) (ta + tb + 12 + max tp tq) := by
  by_cases hxy : x = y
  · have h := hp hxy
    refine ⟨by simp [sr2lnkrexEv, ha.1, hb.1, hxy, h.1], ⟨ha.2.1, hb.2.1, ?_⟩, ?_⟩
    · rw [ha.1, hb.1, if_pos hxy]; exact h.2.1
    · simp only [sr2lnkrexT, ha.1, hb.1, if_pos hxy]
      have := ha.2.2; have := hb.2.2; have := h.2.2; have := le_max_left tp tq; omega
  · have h := hq hxy
    refine ⟨by simp [sr2lnkrexEv, ha.1, hb.1, hxy, h.1], ⟨ha.2.1, hb.2.1, ?_⟩, ?_⟩
    · rw [ha.1, hb.1, if_neg hxy]; exact h.2.1
    · simp only [sr2lnkrexT, ha.1, hb.1, if_neg hxy]
      have := ha.2.2; have := hb.2.2; have := h.2.2; have := le_max_right tp tq; omega

theorem lett {a b : Sr2lnkrexE} {x ta y tb : ℕ} (ha : Sr2lnkrexG W S PB D ν a env x ta)
    (hb : Sr2lnkrexG W S PB D ν b (env ++ [x]) y tb) :
    Sr2lnkrexG W S PB D ν (.lett a b) env y (ta + tb + 15) := by
  refine ⟨by simp [sr2lnkrexEv, ha.1, hb.1], ⟨ha.2.1, by rw [ha.1]; exact hb.2.1⟩, ?_⟩
  simp only [sr2lnkrexT, ha.1]; have := ha.2.2; have := hb.2.2; omega

/-- **Loops**, general form: the accumulators follow `It`. -/
theorem red {k : Sr2lnkrexK} {n z b : Sr2lnkrexE} {m z0 tn tz tb : ℕ} (It : ℕ → ℕ)
    (hz : Sr2lnkrexG W S PB D ν z env z0 tz) (hn : Sr2lnkrexG W S PB D ν n env m tn)
    (hm : (m : ℤ) + 1 ≤ W) (h0 : It 0 = z0)
    (hb : ∀ j < m, ∃ y, Sr2lnkrexG W S PB D ν b (sr2lnkrexBE k env j (It j)) y tb ∧
      It (j + 1) = sr2lnkrexCmb k (It j) y ∧ ((It (j + 1) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.red k n z b) env (It m) (tz + tn + 30 + m * (tb + 50)) := by
  have hIt : ∀ j ≤ m, sr2lnkrexIt k (fun e => sr2lnkrexEv ν b e) env z0 j = It j := by
    intro j hj
    induction j with
    | zero => simp [sr2lnkrexIt, h0]
    | succ j ih =>
      obtain ⟨y, hy, h1, -⟩ := hb j (by omega)
      simp only [sr2lnkrexIt]
      rw [ih (by omega), h1, hy.1]
  refine ⟨?_, ⟨?_, ?_, ?_, fun j hj => ?_⟩, ?_⟩
  · simp only [sr2lnkrexEv, hz.1, hn.1]; exact hIt m le_rfl
  · exact hz.2.1
  · exact hn.2.1
  · rw [hn.1]; exact hm
  · rw [hn.1] at hj
    obtain ⟨y, hy, h1, h2⟩ := hb j hj
    rw [hz.1, hIt j hj.le, hIt (j + 1) hj]
    exact ⟨hy.2.1, h2⟩
  · simp only [sr2lnkrexT, hz.1, hn.1]
    have hs : (range m).sup (fun j => sr2lnkrexT ν b (sr2lnkrexBE k env j
        (sr2lnkrexIt k (fun e => sr2lnkrexEv ν b e) env z0 j))) ≤ tb := by
      refine Finset.sup_le fun j hj => ?_
      have hj' := mem_range.1 hj
      obtain ⟨y, hy, -, -⟩ := hb j hj'
      rw [hIt j hj'.le]; exact hy.2.2
    have := hz.2.2; have := hn.2.2
    have : m * ((range m).sup (fun j => sr2lnkrexT ν b (sr2lnkrexBE k env j
        (sr2lnkrexIt k (fun e => sr2lnkrexEv ν b e) env z0 j))) + 50) ≤ m * (tb + 50) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- **Sums.** -/
theorem sum {n b : Sr2lnkrexE} {m tn tb : ℕ} (f : ℕ → ℕ)
    (hn : Sr2lnkrexG W S PB D ν n env m tn) (hm : (m : ℤ) + 1 ≤ W)
    (hb : ∀ j < m, Sr2lnkrexG W S PB D ν b (env ++ [j]) (f j) tb)
    (hW : ((∑ j ∈ range m, f j : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.red .sum n (.c 0) b) env (∑ j ∈ range m, f j)
      (10 + tn + 30 + m * (tb + 50)) := by
  have hW0 : (0 : ℤ) ≤ W := by have := hn.le; omega
  refine red (fun j => ∑ i ∈ range j, f i) (c (by simpa using hW0)) hn hm (by simp)
    fun j hj => ⟨f j, hb j hj, by simp [sr2lnkrexCmb, sum_range_succ], ?_⟩
  refine le_trans ?_ hW
  have hsub : range (j + 1) ⊆ range m := Finset.range_subset_range.2 (by omega)
  exact_mod_cast sum_le_sum_of_subset hsub

/-- **Products** (every partial product at most `W`). -/
theorem prod {n b : Sr2lnkrexE} {m tn tb : ℕ} (f : ℕ → ℕ)
    (hn : Sr2lnkrexG W S PB D ν n env m tn) (hm : (m : ℤ) + 1 ≤ W)
    (hb : ∀ j < m, Sr2lnkrexG W S PB D ν b (env ++ [j]) (f j) tb)
    (hW : ∀ j ≤ m, ((∏ i ∈ range j, f i : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.red .prod n (.c 1) b) env (∏ j ∈ range m, f j)
      (10 + tn + 30 + m * (tb + 50)) :=
  red (fun j => ∏ i ∈ range j, f i) (c (by simpa using hW 0 (Nat.zero_le _))) hn hm (by simp)
    fun j hj => ⟨f j, hb j hj, by simp [sr2lnkrexCmb, prod_range_succ], hW (j + 1) hj⟩


end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups front end: the expression fill (`ModSr2LayNestedKindRamTuXf`)

Prefix `sr2lnkrtTuXf`. Generic.

**`sr2lnkrtTuXf_meets`**: the call-fill loop `sr2lake3FillBody q` (args `[A, n, H, PB]`) whose
procedure `q` is the expression procedure `sr2lnkrexBody 3 1 iDiv iPow iLog e` (environment
`[H, PB, i]`). If at every round `i` and every memory `ν` that holds the earlier values at
`A + i'` and agrees with the start memory elsewhere below `PB`, the expression has value
`val i` within `tq` steps (`Sr2lnkrexG`), the loop writes `val i` at `A + i`.
So each front-end table is one expression plus its `Sr2lnkrexG` derivation.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Time of an expression fill. -/
def sr2lnkrtTuXfT (n tq : ℕ) : ℕ := sr2lake3FillT n (10 * 3 + tq + 10)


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
# Nested kind RAM, wTups front end: prefix sums as an expression fill (`ModSr2LayNestedKindRamTuXp`)

Prefix `sr2lnkrtTuXp`. Generic.

`sr2lnkrtTuXpE` at environment `[H, PB, i]`, header `μ H = A, μ (H+1) = X, μ (H+2) = Y`:
`i = 0 ? 0 : A[i−1] + X[i−1]·Y[i−1]`. Run as an expression fill over `A` (round `i` reads the
value written at round `i − 1`), it writes the prefix sums `Σ_{j<i} x j · y j`
(**`sr2lnkrtTuXp_meets`**). For `RB` use `Y` = an array of ones; for `SB` (`cR·cJ`) and `IB`
(`cR·nLab`) the two factor arrays.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The step `A[i−1] + X[i−1]·Y[i−1]`. -/
def sr2lnkrtTuXpB : Sr2lnkrexE :=
  .add (.ld (.add (.ld (.v 0)) (.sub (.v 2) (.c 1))))
    (.mul (.ld (.add (.ld (.add (.v 0) (.c 1))) (.sub (.v 2) (.c 1))))
      (.ld (.add (.ld (.add (.v 0) (.c 2))) (.sub (.v 2) (.c 1)))))

/-- The prefix-sum expression. -/
def sr2lnkrtTuXpE : Sr2lnkrexE := .eq (.v 2) (.c 0) (.c 0) sr2lnkrtTuXpB

/-- The prefix sums. -/
def sr2lnkrtTuXpV (x y : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ range i, x j * y j

theorem sr2lnkrtTuXp_mono (x y : ℕ → ℕ) {i i' : ℕ} (h : i ≤ i') :
    sr2lnkrtTuXpV x y i ≤ sr2lnkrtTuXpV x y i' :=
  sum_le_sum_of_subset (range_subset_range.2 h)

/-- **The rule** of the prefix-sum expression. -/
theorem sr2lnkrtTuXp_G {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {H A X Y i : ℕ} {x y : ℕ → ℕ}
    (hPS : PB ≤ S) (hPW : (PB : ℤ) ≤ W) (hH : H + 2 < PB) (hiW : (i : ℤ) ≤ W)
    (hν : ν H = A ∧ ν (H + 1) = X ∧ ν (H + 2) = Y)
    (hrd : 0 < i → A + (i - 1) < PB ∧ X + (i - 1) < PB ∧ Y + (i - 1) < PB)
    (hv : 0 < i → ν (A + (i - 1)) = sr2lnkrtTuXpV x y (i - 1) ∧ ν (X + (i - 1)) = x (i - 1) ∧
      ν (Y + (i - 1)) = y (i - 1))
    (hb : 0 < i → (x (i - 1) : ℤ) ≤ W ∧ (y (i - 1) : ℤ) ≤ W ∧ (sr2lnkrtTuXpV x y i : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lnkrtTuXpE [H, PB, i] (sr2lnkrtTuXpV x y i) 500 := by
  have h0W : (0 : ℤ) ≤ W := le_trans (by positivity) hPW
  have gv2 : Sr2lnkrexG W S PB D ν (.v 2) [H, PB, i] i 15 :=
    Sr2lnkrexG.v (by simp) (by simpa using hiW)
  have gc0 : Sr2lnkrexG W S PB D ν (.c 0) [H, PB, i] 0 10 := Sr2lnkrexG.c (by simpa using h0W)
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    have g := Sr2lnkrexG.eq (vp := 0) (tp := 10) (vq := 0) (tq := 0) (q := sr2lnkrtTuXpB) gv2 gc0
      (fun _ => gc0) (fun h => absurd rfl h)
    have e : sr2lnkrtTuXpV x y 0 = 0 := by simp [sr2lnkrtTuXpV]
    rw [e]
    simpa [sr2lnkrtTuXpE] using g.mono (by omega)
  obtain ⟨r1, r2, r3⟩ := hrd hi
  obtain ⟨v1, v2, v3⟩ := hv hi
  obtain ⟨b1, b2, b3⟩ := hb hi
  obtain ⟨n1, n2, n3⟩ := hν
  have hHW : ∀ k ≤ 2, ((H + k : ℕ) : ℤ) ≤ W := fun k hk => by
    have : ((H + k : ℕ) : ℤ) ≤ PB := by exact_mod_cast (show H + k ≤ PB by omega)
    exact le_trans this hPW
  have hPBW : ∀ a < PB, (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha.le) hPW
  have gv0 : Sr2lnkrexG W S PB D ν (.v 0) [H, PB, i] H 15 :=
    Sr2lnkrexG.v (by simp) (by simpa using hHW 0 (by omega))
  have gc1 : Sr2lnkrexG W S PB D ν (.c 1) [H, PB, i] 1 10 := Sr2lnkrexG.c (by
    have := hiW; push_cast; omega)
  have gc2 : Sr2lnkrexG W S PB D ν (.c 2) [H, PB, i] 2 10 := Sr2lnkrexG.c (by
    have : ((H + 2 : ℕ) : ℤ) ≤ W := hHW 2 le_rfl
    push_cast at this ⊢; omega)
  have gs : Sr2lnkrexG W S PB D ν (.sub (.v 2) (.c 1)) [H, PB, i] (i - 1) 52 :=
    (Sr2lnkrexG.sub gv2 gc1).mono (by omega)
  -- A[i − 1]
  have gA : Sr2lnkrexG W S PB D ν (.ld (.v 0)) [H, PB, i] A 30 :=
    (Sr2lnkrexG.ldv gv0 (by omega) (Or.inl (by omega)) n1 (hPBW A (by omega))).mono (by omega)
  have gAi := Sr2lnkrexG.add gA gs (hPBW _ r1)
  have gAv := Sr2lnkrexG.ldv gAi (by omega) (Or.inl r1) v1
    (le_trans (by exact_mod_cast sr2lnkrtTuXp_mono x y (Nat.sub_le i 1)) b3)
  -- X[i − 1], Y[i − 1]
  have gH1 := Sr2lnkrexG.add gv0 gc1 (hHW 1 (by omega))
  have gX := Sr2lnkrexG.ldv gH1 (by omega) (Or.inl (by omega)) n2 (hPBW X (by omega))
  have gXi := Sr2lnkrexG.add gX gs (hPBW _ r2)
  have gXv := Sr2lnkrexG.ldv gXi (by omega) (Or.inl r2) v2 b1
  have gH2 := Sr2lnkrexG.add gv0 gc2 (hHW 2 le_rfl)
  have gY := Sr2lnkrexG.ldv gH2 (by omega) (Or.inl (by omega)) n3 (hPBW Y (by omega))
  have gYi := Sr2lnkrexG.add gY gs (hPBW _ r3)
  have gYv := Sr2lnkrexG.ldv gYi (by omega) (Or.inl r3) v3 b2
  have hsum : sr2lnkrtTuXpV x y i = sr2lnkrtTuXpV x y (i - 1) + x (i - 1) * y (i - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp [sr2lnkrtTuXpV, sum_range_succ]
  have gm := Sr2lnkrexG.mul gXv gYv (le_trans (by
    exact_mod_cast (show x (i - 1) * y (i - 1) ≤ sr2lnkrtTuXpV x y i by rw [hsum]; omega)) b3)
  have ga := Sr2lnkrexG.add gAv gm (by rw [← hsum]; exact b3)
  have g := Sr2lnkrexG.eq (vp := 0) (tp := 10) (p := .c 0) gv2 gc0 (fun h => absurd h (by omega))
    (fun _ => ga)
  rw [if_neg (by omega), ← hsum] at g
  exact g.mono (by omega)


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: `vOf` / `rcl` combinators (`ModSr2LayNestedKindRamTuRc`)

Prefix `sr2lnkrtTuRc`. Generic. From a rule for the receiver-row expression `row` (the EdX
decode `sr2lnkrtEdX_R` at the WB address, value `lab.row`, bridge `sr2lnkrtEdX_R_eq`):

* `sr2lnkrtTuRcVofE row nR = (row < nR ? row + 1 : 0)`, value `(lab.vOf ..).elim 0 (v + 1)`
  shape (the item word `vOf + 1`); rule `Sr2lnkrexG.sr2lnkrtTuRc_vof`;
* `sr2lnkrtTuRcRclE rt pa row = rt + pa * row`, rule `Sr2lnkrexG.sr2lnkrtTuRc_rcl`.

`row` is evaluated twice (no `lett`, so no environment weakening): reuse one rule `hr`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- `row < nR ? row + 1 : 0`. -/
def sr2lnkrtTuRcVofE (row nR : Sr2lnkrexE) : Sr2lnkrexE := .lt row nR (.add row (.c 1)) (.c 0)

/-- `rt + pa * row`. -/
def sr2lnkrtTuRcRclE (rt pa row : Sr2lnkrexE) : Sr2lnkrexE := .add rt (.mul pa row)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem sr2lnkrtTuRc_vof {row nR : Sr2lnkrexE} {x n tr tn : ℕ}
    (hr : Sr2lnkrexG W S PB D ν row env x tr) (hn : Sr2lnkrexG W S PB D ν nR env n tn)
    (h1 : ((x + 1 : ℕ) : ℤ) ≤ W) (hc : ((1 : ℕ) : ℤ) ≤ W) (h0 : ((0 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuRcVofE row nR) env (if x < n then x + 1 else 0)
      (tr + tn + 12 + max (tr + 10 + 20) 10) :=
  Sr2lnkrexG.lt hr hn (vp := x + 1) (vq := 0) (tp := tr + 10 + 20) (tq := 10)
    (fun _ => Sr2lnkrexG.add hr (Sr2lnkrexG.c hc) h1)
    (fun _ => Sr2lnkrexG.c h0)

theorem sr2lnkrtTuRc_rcl {rt pa row : Sr2lnkrexE} {a b x tr tp tw : ℕ}
    (hrt : Sr2lnkrexG W S PB D ν rt env a tr) (hpa : Sr2lnkrexG W S PB D ν pa env b tp)
    (hw : Sr2lnkrexG W S PB D ν row env x tw) (hm : ((b * x : ℕ) : ℤ) ≤ W)
    (hs : ((a + b * x : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuRcRclE rt pa row) env (a + b * x)
      (tr + (tp + tw + 20) + 20) :=
  Sr2lnkrexG.add hrt (Sr2lnkrexG.mul hpa hw hm) hs

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the JOF cell expression (`ModSr2LayNestedKindRamTuDpJ`)

Prefix `sr2lnkrtTuDp`. Generic. The jOf word of name `j'` is `INV[slot * nPv + DP]`
(`ld (inv + (slot * nPv + dp))`); the three parts are rules for sub-expressions (the slot is
`j' % SL`, `DP` the EdX pool decode at the name-staged words).
**`Sr2lnkrexG.sr2lnkrtTuDp_jof`**: the rule (value is the memory cell at the address).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- `dp < nPv ? INV[slot * nPv + dp] : 0` (an out-of-range pool has no jOf; without the guard the
cell would alias the next slot's row). -/
def sr2lnkrtTuDpJofE (inv slot nPv dp : Sr2lnkrexE) : Sr2lnkrexE :=
  .lt dp nPv (.ld (.add inv (.add (.mul slot nPv) dp))) (.c 0)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem sr2lnkrtTuDp_jof {inv slot nPvE dp : Sr2lnkrexE} {a s n d y ti ts tn td : ℕ}
    (hi : Sr2lnkrexG W S PB D ν inv env a ti) (hs : Sr2lnkrexG W S PB D ν slot env s ts)
    (hn : Sr2lnkrexG W S PB D ν nPvE env n tn) (hd : Sr2lnkrexG W S PB D ν dp env d td)
    (h0 : ((0 : ℕ) : ℤ) ≤ W)
    (hm : d < n → ((s * n : ℕ) : ℤ) ≤ W) (hsd : d < n → ((s * n + d : ℕ) : ℤ) ≤ W)
    (hat : d < n → ((a + (s * n + d) : ℕ) : ℤ) ≤ W) (hS : d < n → a + (s * n + d) < S)
    (hP : d < n → a + (s * n + d) < PB)
    (hy : d < n → ν (a + (s * n + d)) = y) (hyW : d < n → (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuDpJofE inv slot nPvE dp) env (if d < n then y else 0)
      (td + tn + 12 + max (ti + ((ts + tn + 20) + td + 20) + 20 + 15) 10) :=
  Sr2lnkrexG.lt hd hn (vp := y) (vq := 0) (tp := ti + ((ts + tn + 20) + td + 20) + 20 + 15)
    (tq := 10)
    (fun h => Sr2lnkrexG.ldv (Sr2lnkrexG.add hi (Sr2lnkrexG.add (Sr2lnkrexG.mul hs hn (hm h)) hd
      (hsd h)) (hat h)) (hS h) (Or.inl (hP h)) (hy h) (hyW h))
    (fun _ => Sr2lnkrexG.c h0)

end Sr2lnkrexG


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups front end: the expression scatter (`ModSr2LayNestedKindRamTuXs`)

Prefix `sr2lnkrtTuXs`. Generic.

**`sr2lnkrtTuXs_meets`**: the scatter loop `sr2lnkrtTuSvBody q₁ q₂` (args `[A, n, H, PB]`)
with both procedures expression procedures (`sr2lnkrexBody 3 1 …`, environment `[H, PB, i]`).
If, on every memory agreeing with the start memory below `PB` outside `[A, A + K)`, the
expressions have values `adr i < K` and `val i`, the loop leaves
`A + x ↦ sr2lnkrtTuSvC adr val (μ (A + ·)) n x` (last write wins).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Time of an expression scatter. -/
def sr2lnkrtTuXsT (n tq : ℕ) : ℕ := sr2lnkrtTuSvT n (10 * 3 + tq + 10)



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
# `sr2lnkra_fr_done`: the index selector of the header expression (`ModSr2LayNestedKindRamFrDoneSl`)

Prefix `sr2lnkrfdSl`. `sr2lnkrfdSl lv k0 es` is the nested `eq` chain that evaluates `es[i]` when the
variable at level `lv` is `k0 + i`. **`Sr2lnkrexG.sr2lnkrfdSl_g`**: if `es[i]` has a `Sr2lnkrexG`
judgement then so does the chain (time `40 · |es| + T`); the other branches are never evaluated.
-/

namespace APSPResearch.Modular.SharedRows

/-- The selector chain. -/
def sr2lnkrfdSl (lv : ℕ) : ℕ → List Sr2lnkrexE → Sr2lnkrexE
  | _, [] => .c 0
  | k, e :: es => .eq (.v lv) (.c k) e (sr2lnkrfdSl lv (k + 1) es)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem sr2lnkrfdSl_g {lv : ℕ} (hl : lv < env.length) :
    ∀ (es : List Sr2lnkrexE) (k0 i : ℕ) {y T : ℕ}, i < es.length → env.getD lv 0 = k0 + i →
      ((k0 + es.length : ℕ) : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (es.getD i (.c 0)) env y T →
      Sr2lnkrexG W S PB D ν (sr2lnkrfdSl lv k0 es) env y (40 * es.length + T)
  | [], k0, i, y, T, hi, _, _, _ => by simp at hi
  | e :: es, k0, i, y, T, hi, hv, hk, hG => by
    have hk0 : ((k0 : ℕ) : ℤ) ≤ W := by
      have : (k0 : ℤ) ≤ ((k0 + (e :: es).length : ℕ) : ℤ) := by exact_mod_cast (by omega)
      omega
    have gv := v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (k := lv) hl
      (by
        have : env.getD lv 0 ≤ k0 + (e :: es).length := by
          rw [hv]; simp at hi ⊢; omega
        have h2 : ((env.getD lv 0 : ℕ) : ℤ) ≤ ((k0 + (e :: es).length : ℕ) : ℤ) := by
          exact_mod_cast this
        omega)
    have gc := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := k0) hk0
    cases i with
    | zero =>
      have hx : env.getD lv 0 = k0 := by simpa using hv
      have := eq (p := e) (q := sr2lnkrfdSl lv (k0 + 1) es) (vp := y) (vq := 0) (tp := T) (tq := 0)
        gv gc (fun _ => by simpa using hG) (fun h => absurd (by rw [hx]) h)
      simp only [hx, ite_true] at this
      refine this.mono ?_
      simp only [List.length_cons]; omega
    | succ i =>
      have hx : env.getD lv 0 = (k0 + 1) + i := by rw [hv]; omega
      have hne : ¬ env.getD lv 0 = k0 := by omega
      have hrest := sr2lnkrfdSl_g hl es (k0 + 1) i (by simpa using hi) hx
        (by simp only [List.length_cons] at hk; push_cast at hk ⊢; omega) (by simpa using hG)
      have := eq (p := e) (q := sr2lnkrfdSl lv (k0 + 1) es) (vp := 0) (vq := y) (tp := 0)
        (tq := 40 * es.length + T) gv gc (fun h => absurd h hne) (fun _ => hrest)
      simp only [hne, ite_false] at this
      refine this.mono ?_
      simp only [List.length_cons]; omega

end Sr2lnkrexG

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
# W16(a) affine kind RAM, E0 mass table: the label tables (`ModSr2LayAffineKindRamE0MFill`)

Prefix `sr2lake0m`. A block program `sr2lake0mFill` that writes `⌊a / 2^x⌋ mod lab` for
`a < n` at `base + a` without any division: a capped power `d = min(2^x, …)` by doubling
(`sr2lake0mCap`), then running counters `r = a mod d`, `q = ⌊a/d⌋ mod lab`.

Cells: inputs `lab = g 42`, `n = g 43`, `x = g 44`, `base = g 45`; scratch `22, 26, 28, 29, 30`.

**`sr2lake0m_fill`**: the outside memory becomes `sr2lnkreqFill ν base n (a ↦ a / 2^x % lab)`,
the other cells are kept, in `140 (x + n + 1)` steps.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP Sr2lkriIns

/-! ## 1. Arithmetic -/

theorem sr2lake0m_succ_dm {b m : ℕ} (hm : 0 < m) :
    (b % m + 1 = m → (b + 1) / m = b / m + 1 ∧ (b + 1) % m = 0) ∧
      (b % m + 1 ≠ m → (b + 1) / m = b / m ∧ (b + 1) % m = b % m + 1) := by
  have h := Nat.div_add_mod b m
  have hlt := Nat.mod_lt b hm
  refine ⟨fun h1 => (Nat.div_mod_unique hm).2 ⟨?_, hm⟩, fun h1 => (Nat.div_mod_unique hm).2 ⟨?_, ?_⟩⟩
  · rw [Nat.mul_add, Nat.mul_one]; omega
  · omega
  · omega

/-- The capped power: `d = 2^x`, or `d, 2^x ≥ n`. -/
def Sr2lake0mCapOK (n x d : ℕ) : Prop := (d = 2 ^ x ∨ (n ≤ d ∧ n ≤ 2 ^ x)) ∧ 1 ≤ d ∧ d ≤ 2 * n + 1

theorem sr2lake0m_cap_div {n x d a : ℕ} (h : Sr2lake0mCapOK n x d) (ha : a < n) :
    a / d = a / 2 ^ x := by
  rcases h.1 with h1 | ⟨h1, h2⟩
  · rw [h1]
  · rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

/-! ## 2. The programs -/

/-- The capped power: `d := 1`, then `x` times `if d < n then d := d + d`. -/
def sr2lake0mCap : Sr2lnkreiP :=
  .seq (.ins (cst 28 1)) (.loop 26 44 (.ite 28 43 (.ins (add 28 28 28)) .skip))

/-- One fill round at `a = g 26`: store `q`, then advance `(r, q)`. -/
def sr2lake0mFillB : Sr2lnkreiP :=
  seqL [.ins (add 22 45 26), .st 22 29, .ins (addc 30 30 1),
    .ieq 30 28 (seqL [.ins (cst 30 0), .ins (addc 29 29 1), .ieq 29 42 (.ins (cst 29 0)) .skip])
      .skip]

/-- **The fill program.** -/
def sr2lake0mFill : Sr2lnkreiP :=
  seqL [sr2lake0mCap, .ins (cst 29 0), .ins (cst 30 0), .loop 26 43 sr2lake0mFillB]


/-! ## 3. The specification -/

section Spec

variable {W : ℤ} {S PB D : ℕ}

/-- The cells the fill writes. -/
def Sr2lake0mFK (g g' : ℕ → ℤ) : Prop :=
  ∀ o, o ≠ 22 → o ≠ 26 → o ≠ 28 → o ≠ 29 → o ≠ 30 → g' o = g o

set_option maxHeartbeats 1000000 in
theorem sr2lake0m_cap_spec {g ν : ℕ → ℤ} {n x : ℕ} (hD : 46 ≤ D) (hn : g 43 = n)
    (hx : g 44 = x) (hW : ((2 * n + x + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lake0mSq W S PB D sr2lake0mCap g ν (10 + (30 + x * (32 + 30))) fun g' ν' =>
      ν' = ν ∧ Sr2lake0mCapOK n x (g' 28).toNat ∧ 0 ≤ g' 28 ∧
        ∀ o, o ≠ 26 → o ≠ 28 → g' o = g o := by
  unfold sr2lake0mCap
  have hW0 : (0 : ℤ) ≤ W := le_trans (by positivity) hW
  refine sr2lake0m_ins_then (by simp [Sr2lkriIns.offs]; omega)
    (by simp only [Sr2lkriIns.Ok]; push_cast at hW ⊢; omega) ?_
  simp only [Sr2lkriIns.o, Sr2lkriIns.val]
  refine sr2lake0m_mono (sr2lake0m_loop (fun k g' ν' => ν' = ν ∧
      Sr2lake0mCapOK n k (g' 28).toNat ∧ 0 ≤ g' 28 ∧ ∀ o, o ≠ 26 → o ≠ 28 → g' o = g o)
    32 x (by omega) (by omega) (by rw [Function.update_of_ne (by norm_num), hx])
    (by push_cast at hW ⊢; omega) ⟨rfl, ?_, ?_, ?_⟩ ?_) (by simp) fun _ _ h => h
  · simp only [Function.update_of_ne (show (28 : ℕ) ≠ 26 by norm_num), Function.update_self]
    refine ⟨Or.inl (by simp), by simp, ?_⟩
    simp
  · simp
  · intro o h1 h2
    rw [Function.update_of_ne h1, Function.update_of_ne h2]
  · rintro k hk g' ν' ⟨rfl, ⟨hc1, hc2, hc3⟩, hd0, hkeep⟩ _
    have hn' : g' 43 = n := by rw [hkeep 43 (by norm_num) (by norm_num), hn]
    set d := (g' 28).toNat with hd
    have hdz : g' 28 = (d : ℤ) := by rw [hd, Int.toNat_of_nonneg hd0]
    refine sr2lake0m_ite (t := 20) (by omega) (by omega) (fun hlt => ?_) (fun hlt => ?_)
    · rw [hdz, hn'] at hlt
      have hlt' : d < n := by exact_mod_cast hlt
      refine sr2lake0m_ins (by simp [Sr2lkriIns.offs]; omega) ?_ ⟨rfl, ?_, ?_, ?_⟩
      · simp only [Sr2lkriIns.Ok, hdz]
        rw [abs_of_nonneg (by positivity)]; push_cast at hW ⊢; omega
      · simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_of_ne (show (28 : ℕ) ≠ 26 by norm_num),
          Function.update_self, hdz]
        have e : ((d : ℤ) + d).toNat = d + d := by omega
        rw [e]
        refine ⟨?_, by omega, by omega⟩
        rcases hc1 with h | ⟨h1, _⟩
        · left; rw [h, pow_succ]; omega
        · omega
      · simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_of_ne (show (28 : ℕ) ≠ 26 by norm_num),
          Function.update_self, hdz]; omega
      · intro o h1 h2
        simp only [Sr2lkriIns.o]
        rw [Function.update_of_ne h1, Function.update_of_ne h2, hkeep o h1 h2]
    · rw [hdz, hn'] at hlt
      have hlt' : n ≤ d := by push_cast at hlt; omega
      refine sr2lake0m_tmono (by norm_num) (sr2lake0m_skip ⟨rfl, ?_, ?_, ?_⟩)
      · rw [Function.update_of_ne (show (28 : ℕ) ≠ 26 by norm_num)]
        refine ⟨Or.inr ⟨hlt', ?_⟩, hc2, hc3⟩
        rcases hc1 with h | ⟨_, h2⟩
        · rw [pow_succ]; omega
        · rw [pow_succ]; omega
      · rw [Function.update_of_ne (show (28 : ℕ) ≠ 26 by norm_num)]; exact hd0
      · intro o h1 h2
        rw [Function.update_of_ne h1, hkeep o h1 h2]

/-- The fill invariant before round `a`. -/
def Sr2lake0mFI (g0 : ℕ → ℤ) (ν0 : ℕ → ℤ) (base lab x d : ℕ) (a : ℕ) (g' ν' : ℕ → ℤ) : Prop :=
  ν' = sr2lnkreqFill ν0 base a (fun a => ((a / 2 ^ x % lab : ℕ) : ℤ)) ∧
    g' 28 = (d : ℤ) ∧ g' 29 = ((a / d % lab : ℕ) : ℤ) ∧ g' 30 = ((a % d : ℕ) : ℤ) ∧
    Sr2lake0mFK g0 g'

set_option maxHeartbeats 2000000 in
/-- **The fill program.** -/
theorem sr2lake0m_fill {g ν : ℕ → ℤ} {lab n x base : ℕ} (hD : 46 ≤ D) (hlab : g 42 = lab)
    (hn : g 43 = n) (hx : g 44 = x) (hb : g 45 = base) (hlab1 : 1 ≤ lab) (hPB : PB + D ≤ base)
    (hS : base + n ≤ S) (hSW : (S : ℤ) ≤ W) (hW : ((2 * n + x + lab + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lake0mSq W S PB D sr2lake0mFill g ν (140 * (x + n + 1)) fun g' ν' =>
      ν' = sr2lnkreqFill ν base n (fun a => ((a / 2 ^ x % lab : ℕ) : ℤ)) ∧ Sr2lake0mFK g g' := by
  unfold sr2lake0mFill
  simp only [seqL]
  have hW0 : (0 : ℤ) ≤ W := le_trans (by positivity) hW
  have hbW : ((base + n : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast hS) hSW
  push_cast at hbW
  refine sr2lake0m_tmono (t := (10 + (30 + x * (32 + 30))) + (10 + (10 + ((30 + n * (109 + 30)) + 0))))
    (by nlinarith) ?_
  refine sr2lake0m_seq (sr2lake0m_cap_spec hD hn hx (by push_cast at hW ⊢; omega))
    fun g1 ν1 ⟨e1, hcap, hd0, hk1⟩ => ?_
  subst ν1
  set d := (g1 28).toNat with hd
  have hdz : g1 28 = (d : ℤ) := by rw [hd, Int.toNat_of_nonneg hd0]
  obtain ⟨hc0, hd1, hd2⟩ := hcap
  refine sr2lake0m_ins_then (by simp [Sr2lkriIns.offs]; omega) (by simp [Sr2lkriIns.Ok]; omega) ?_
  refine sr2lake0m_ins_then (by simp [Sr2lkriIns.offs]; omega) (by simp [Sr2lkriIns.Ok]; omega) ?_
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, Sr2lkriIns.T]
  have hn1 : g1 43 = n := by rw [hk1 43 (by norm_num) (by norm_num), hn]
  refine sr2lake0m_seq (sr2lake0m_loop (Sr2lake0mFI g ν base lab x d) 109 n (by omega) (by omega)
    (by rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), hn1])
    (by push_cast at hW ⊢; omega) ⟨by rw [sr2lnkreq_fill_zero], ?_, ?_, ?_, ?_⟩ ?_)
    fun g' ν' h => sr2lake0m_skip ⟨h.1, h.2.2.2.2⟩
  · simp only [Function.update_apply]; simp [hdz]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · intro o h22 h26 h28 h29 h30
    simp only [Function.update_apply, h26, h29, h30, ite_false]
    exact hk1 o h26 h28
  · rintro a ha g' ν' ⟨rfl, h28, h29, h30, hk⟩ hca
    have hbase : g' 45 = base := by rw [hk 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), hb]
    have hlab' : g' 42 = lab := by rw [hk 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), hlab]
    have hdp : 0 < d := by omega
    have hamod := Nat.mod_lt a hdp
    have hqlt := Nat.mod_lt (a / d) (show 0 < lab by omega)
    obtain ⟨hs1, hs2⟩ := sr2lake0m_succ_dm (b := a) hdp
    obtain ⟨hq1, hq2⟩ := sr2lake0m_succ_dm (b := a / d) (show 0 < lab by omega)
    have hcd := sr2lake0m_cap_div ⟨hc0, hd1, hd2⟩ ha
    unfold sr2lake0mFillB
    simp only [seqL]
    refine sr2lake0m_tmono (t := 20 + (15 + (15 + ((12 + (10 + (15 + ((12 + 10) + 0)))) + 0))))
      (by norm_num) ?_
    refine sr2lake0m_ins_then (by simp [Sr2lkriIns.offs]; omega) (by
      simp only [Sr2lkriIns.Ok, hbase, hca]
      rw [abs_of_nonneg (by positivity)]; push_cast at hW ⊢; omega) ?_
    simp only [Sr2lkriIns.o, Sr2lkriIns.val]
    refine sr2lake0m_st_then (x := base + a) (by omega) (by omega)
      (by simp only [Function.update_self, hbase, hca]; push_cast; ring) (by omega)
      (Or.inr (by omega)) ?_
    rw [Function.update_of_ne (show (29 : ℕ) ≠ 22 by norm_num), h29, hcd,
      sr2lnkreq_fill_succ ν base a (fun a => ((a / 2 ^ x % lab : ℕ) : ℤ))]
    refine sr2lake0m_ins_then (by simp [Sr2lkriIns.offs]; omega) (by
      simp only [Sr2lkriIns.Ok, Function.update_of_ne (show (30 : ℕ) ≠ 22 by norm_num), h30]
      refine ⟨by push_cast at hW; omega, ?_⟩
      rw [abs_of_nonneg (by positivity)]; push_cast at hW ⊢; omega) ?_
    simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_of_ne (show (30 : ℕ) ≠ 22 by norm_num), h30]
    refine sr2lake0m_seq (P₁ := fun g'' ν'' => Sr2lake0mFI g ν base lab x d (a + 1)
      (Function.update g'' 26 ((a : ℤ) + 1)) ν'') (sr2lake0m_ieq (by omega) (by omega)
      (fun heq => ?_) (fun hne => ?_)) fun g'' ν'' h => sr2lake0m_skip h
    · -- wrap: r reaches d
      simp only [Function.update_self, Function.update_of_ne (show (28 : ℕ) ≠ 30 by norm_num),
        Function.update_of_ne (show (28 : ℕ) ≠ 22 by norm_num), h28] at heq
      have heq' : a % d + 1 = d := by exact_mod_cast heq
      obtain ⟨hdv, hmd⟩ := hs1 heq'
      refine sr2lake0m_ins_then (by simp [Sr2lkriIns.offs]; omega) (by simp [Sr2lkriIns.Ok]; omega) ?_
      simp only [Sr2lkriIns.o, Sr2lkriIns.val]
      refine sr2lake0m_ins_then (by simp [Sr2lkriIns.offs]; omega) (by
        simp only [Sr2lkriIns.Ok, Function.update_of_ne (show (29 : ℕ) ≠ 30 by norm_num),
          Function.update_of_ne (show (29 : ℕ) ≠ 22 by norm_num), h29]
        refine ⟨by push_cast at hW; omega, ?_⟩
        rw [abs_of_nonneg (by positivity)]
        exact le_trans (by exact_mod_cast (show a / d % lab + 1 ≤ 2 * n + x + lab + 2 by omega)) hW) ?_
      simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_of_ne (show (29 : ℕ) ≠ 30 by norm_num),
          Function.update_of_ne (show (29 : ℕ) ≠ 22 by norm_num), h29]
      refine sr2lake0m_seq (sr2lake0m_ieq (t := 10) (by omega) (by omega) (fun heq2 => ?_)
        (fun hne2 => ?_)) fun g'' ν'' h => sr2lake0m_skip h
      · simp only [Function.update_self, Function.update_of_ne (show (42 : ℕ) ≠ 29 by norm_num),
          Function.update_of_ne (show (42 : ℕ) ≠ 30 by norm_num),
          Function.update_of_ne (show (42 : ℕ) ≠ 22 by norm_num), hlab'] at heq2
        have heq2' : a / d % lab + 1 = lab := by exact_mod_cast heq2
        obtain ⟨_, hm2⟩ := hq1 heq2'
        refine sr2lake0m_ins (by simp [Sr2lkriIns.offs]; omega) (by simp [Sr2lkriIns.Ok]; omega)
          ⟨rfl, ?_, ?_, ?_, ?_⟩
        · simp [Sr2lkriIns.o, Function.update_apply, h28]
        · simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply]; simp [hdv, hm2]
        · simp only [Sr2lkriIns.o, Function.update_apply]; simp [hmd]
        · intro o h22 h26 h28' h29' h30'
          simp only [Sr2lkriIns.o, Function.update_apply, h22, h26, h29', h30', ite_false]
          exact hk o h22 h26 h28' h29' h30'
      · simp only [Function.update_self, Function.update_of_ne (show (42 : ℕ) ≠ 29 by norm_num),
          Function.update_of_ne (show (42 : ℕ) ≠ 30 by norm_num),
          Function.update_of_ne (show (42 : ℕ) ≠ 22 by norm_num), hlab'] at hne2
        have hne2' : a / d % lab + 1 ≠ lab := by intro h; apply hne2; exact_mod_cast h
        obtain ⟨_, hm2⟩ := hq2 hne2'
        refine sr2lake0m_tmono (by norm_num) (sr2lake0m_skip ⟨rfl, ?_, ?_, ?_, ?_⟩)
        · simp [Function.update_apply, h28]
        · simp only [Function.update_apply]; simp [hdv, hm2]
        · simp only [Function.update_apply]; simp [hmd]
        · intro o h22 h26 h28' h29' h30'
          simp only [Function.update_apply, h22, h26, h29', h30', ite_false]
          exact hk o h22 h26 h28' h29' h30'
    · simp only [Function.update_self, Function.update_of_ne (show (28 : ℕ) ≠ 30 by norm_num),
        Function.update_of_ne (show (28 : ℕ) ≠ 22 by norm_num), h28] at hne
      have hne' : a % d + 1 ≠ d := by intro h; apply hne; exact_mod_cast h
      obtain ⟨hdv, hmd⟩ := hs2 hne'
      refine sr2lake0m_tmono (by norm_num) (sr2lake0m_skip ⟨rfl, ?_, ?_, ?_, ?_⟩)
      · simp [Function.update_apply, h28]
      · simp only [Function.update_apply]; simp [hdv, h29]
      · simp only [Function.update_apply]; simp [hmd]
      · intro o h22 h26 h28' h29' h30'
        simp only [Function.update_apply, h22, h26, h30', ite_false]
        exact hk o h22 h26 h28' h29' h30'

end Spec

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
# W16(a) affine kind RAM, E0 mass table: the block program (`ModSr2LayAffineKindRamE0MProg`)

Prefix `sr2lake0m`. The block program `sr2lake0mProg` (block of `46` cells at `PB`, args at
cells `0 … 16`: `sr2lcArgs ++ [LAY, MT, PB]`):
1. prologue: `labS, labT, xS = US + OS + FS, xT = UT + OT + FT` from the layout record,
   `M = labS · labT`, `LSB = PB + 46`, `LTB = LSB + nP`;
2. zero the table `[MT, MT + M)`;
3. the label tables `LS[a] = ⌊a / 2^xS⌋ mod labS` (`a < nP`) at `LSB` and
   `LT[v] = ⌊v / 2^xT⌋ mod labT` (`v < numR`) at `LTB` (`sr2lake0mFill`);
4. one pass over the pairs `(v, j)`: `MT[LS[POOL[j]] · labT + LT[v]] += c`, `tot += c`,
   with `c = L_OFF[v·numJ + j + 1] − L_OFF[v·numJ + j]`;
5. `MT[M] := max 1 tot`.

All values are given by an abstract context `Sr2lake0mC` (pool map `pj`, offsets `lo`).
**`sr2lake0m_prog_spec`**: the table is `acc numR 0`, the last cell `max 1 (tot numR 0)`, and
every cell below `MT` is kept.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP Sr2lkriIns

/-! ## 1. Chaining forms with offset times -/

section Then

variable {W : ℤ} {S PB D : ℕ}

theorem sr2lake0m_insT {i : Sr2lkriIns} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (hD : ∀ x ∈ i.offs, x < D) (hok : i.Ok W g)
    (hT : i.T g ≤ 20)
    (h : Sr2lake0mSq W S PB D q (Function.update g i.o (i.val g)) ν t P) :
    Sr2lake0mSq W S PB D (.seq (.ins i) q) g ν (t + 20) P :=
  sr2lake0m_tmono (by omega) (sr2lake0m_ins_then hD hok h)

theorem sr2lake0m_subT {o a b : ℕ} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (ho : o < D) (ha : a < D) (hb : b < D)
    (hok : |g a - g b| ≤ W)
    (h : Sr2lake0mSq W S PB D q (Function.update g o (g a - g b)) ν t P) :
    Sr2lake0mSq W S PB D (.seq (.sub o a b) q) g ν (t + 20) P :=
  sr2lake0m_tmono (by omega) (sr2lake0m_sub_then ho ha hb hok h)

theorem sr2lake0m_ldT {o a : ℕ} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} {x : ℕ} (ho : o < D) (ha : a < D) (hx : g a = x)
    (hS : x < S) (hout : x < PB ∨ PB + D ≤ x)
    (h : Sr2lake0mSq W S PB D q (Function.update g o (ν x)) ν t P) :
    Sr2lake0mSq W S PB D (.seq (.ld o a) q) g ν (t + 20) P :=
  sr2lake0m_tmono (by omega) (sr2lake0m_ld_then ho ha hx hS hout h)

theorem sr2lake0m_stT {a b : ℕ} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} {x : ℕ} (ha : a < D) (hb : b < D) (hx : g a = x)
    (hS : x < S) (hout : x < PB ∨ PB + D ≤ x)
    (h : Sr2lake0mSq W S PB D q g (Function.update ν x (g b)) t P) :
    Sr2lake0mSq W S PB D (.seq (.st a b) q) g ν (t + 20) P :=
  sr2lake0m_tmono (by omega) (sr2lake0m_st_then ha hb hx hS hout h)

theorem sr2lake0m_skipT {g ν : ℕ → ℤ} {t : ℕ} {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (h : P g ν) :
    Sr2lake0mSq W S PB D .skip g ν t P :=
  sr2lake0m_tmono (Nat.zero_le _) (sr2lake0m_skip h)

theorem sr2lake0m_seqT {p q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t₁ t₂ t : ℕ}
    {P₁ P₂ : (ℕ → ℤ) → (ℕ → ℤ) → Prop}
    (hp : Sr2lake0mSq W S PB D p g ν t₁ P₁)
    (hq : ∀ g' ν', P₁ g' ν' → Sr2lake0mSq W S PB D q g' ν' t₂ P₂) (ht : t₁ + t₂ ≤ t) :
    Sr2lake0mSq W S PB D (.seq p q) g ν t P₂ :=
  sr2lake0m_tmono ht (sr2lake0m_seq hp hq)

end Then

/-- Evaluate instruction fields and update chains. -/
macro "e0mev" : tactic => `(tactic| simp only [Sr2lkriIns.Ok, Sr2lkriIns.o, Sr2lkriIns.val,
  Sr2lkriIns.T, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero,
  zero_ne_one, one_ne_zero, Int.toNat_natCast, Nat.cast_ofNat, Nat.cast_zero, add_zero] )

/-- Close a small side condition. -/
macro "e0mo" : tactic => `(tactic| first | (norm_num; done) | decide | (simp [Sr2lkriIns.o]; done))

/-- Close a cast equation. -/
macro "e0mcast" : tactic => `(tactic| first | (push_cast; ring) | (simp; ring) | simp | push_cast)

/-! ## 2. The context -/

/-- The values the program works with. -/
structure Sr2lake0mC where
  numR : ℕ
  numJ : ℕ
  nP : ℕ
  POOL : ℕ
  LOFF : ℕ
  LAY : ℕ
  MT : ℕ
  PB : ℕ
  labS : ℕ
  labT : ℕ
  US : ℕ
  OS : ℕ
  FS : ℕ
  UT : ℕ
  OT : ℕ
  FT : ℕ
  pj : ℕ → ℕ
  lo : ℕ → ℕ

namespace Sr2lake0mC

variable (c : Sr2lake0mC)

def M : ℕ := c.labS * c.labT
def xS : ℕ := c.US + c.OS + c.FS
protected def xT : ℕ := c.UT + c.OT + c.FT
def LSB : ℕ := c.PB + 46
def LTB : ℕ := c.PB + 46 + c.nP
/-- The source label of a pool value. -/
def lS (a : ℕ) : ℕ := a / 2 ^ c.xS % c.labS
/-- The target label of a row. -/
def lT (v : ℕ) : ℕ := v / 2 ^ c.xT % c.labT
/-- The count of pair `(v, j)`. -/
protected def cnt (v j : ℕ) : ℕ := c.lo (v * c.numJ + j + 1) - c.lo (v * c.numJ + j)
/-- The table index of pair `(v, j)`. -/
def ix (v j : ℕ) : ℕ := c.lS (c.pj j) * c.labT + c.lT v
/-- The contribution of pair `(v, j)` to cell `i`. -/
protected def w (v j i : ℕ) : ℕ := if c.ix v j = i then c.cnt v j else 0
/-- The table after the rows `< v` and the pairs `(v, j' < j)`. -/
def acc (v j i : ℕ) : ℕ :=
  ∑ v' ∈ range v, ∑ j' ∈ range c.numJ, c.w v' j' i + ∑ j' ∈ range j, c.w v j' i
/-- The total after the same pairs. -/
protected def tot (v j : ℕ) : ℕ :=
  ∑ v' ∈ range v, ∑ j' ∈ range c.numJ, c.cnt v' j' + ∑ j' ∈ range j, c.cnt v j'

end Sr2lake0mC

/-- The numeric hypotheses. -/
structure Sr2lake0mH (c : Sr2lake0mC) (W : ℤ) (S : ℕ) : Prop where
  labS1 : 1 ≤ c.labS
  labT1 : 1 ≤ c.labT
  lay : c.LAY + 27 ≤ c.MT
  pool : c.POOL + c.numJ ≤ c.MT
  loff : c.LOFF + c.numR * c.numJ < c.MT
  mt : c.MT + c.M + 1 ≤ c.PB
  sp : c.LTB + c.numR ≤ S
  sw : (S : ℤ) ≤ W
  pj : ∀ j < c.numJ, c.pj j < c.nP
  mono : ∀ k < c.numR * c.numJ, c.lo k ≤ c.lo (k + 1)
  lo_le : c.lo (c.numR * c.numJ) ≤ S
  wS : ((2 * c.nP + c.xS + c.labS + 2 : ℕ) : ℤ) ≤ W
  wT : ((2 * c.numR + c.xT + c.labT + 2 : ℕ) : ℤ) ≤ W
  wJ : ((c.numJ + 1 : ℕ) : ℤ) ≤ W

/-- The input memory. -/
structure Sr2lake0mM (c : Sr2lake0mC) (ν : ℕ → ℤ) : Prop where
  labS : ν (c.LAY + 18) = c.labS
  labT : ν (c.LAY + 19) = c.labT
  US : ν (c.LAY + 21) = c.US
  OS : ν (c.LAY + 22) = c.OS
  FS : ν (c.LAY + 23) = c.FS
  UT : ν (c.LAY + 24) = c.UT
  OT : ν (c.LAY + 25) = c.OT
  FT : ν (c.LAY + 26) = c.FT
  pool : ∀ j < c.numJ, ν (c.POOL + j) = c.pj j
  loff : ∀ k ≤ c.numR * c.numJ, ν (c.LOFF + k) = c.lo k

theorem sr2lake0m_M_of {W : ℤ} {S : ℕ} {c : Sr2lake0mC} {ν ν' : ℕ → ℤ} (h : Sr2lake0mM c ν)
    (hH : Sr2lake0mH c W S) (hk : ∀ x < c.MT, ν' x = ν x) : Sr2lake0mM c ν' := by
  have := hH.lay; have := hH.pool; have := hH.loff
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun k hk' => ?_⟩
  · rw [hk _ (by omega)]; exact h.labS
  · rw [hk _ (by omega)]; exact h.labT
  · rw [hk _ (by omega)]; exact h.US
  · rw [hk _ (by omega)]; exact h.OS
  · rw [hk _ (by omega)]; exact h.FS
  · rw [hk _ (by omega)]; exact h.UT
  · rw [hk _ (by omega)]; exact h.OT
  · rw [hk _ (by omega)]; exact h.FT
  · rw [hk _ (by omega)]; exact h.pool j hj
  · have : c.LOFF + k < c.MT := by omega
    rw [hk _ this]; exact h.loff k hk'

/-- The fixed cells after the prologue. -/
structure Sr2lake0mFx (c : Sr2lake0mC) (g : ℕ → ℤ) : Prop where
  numR : g 1 = c.numR
  numJ : g 3 = c.numJ
  loff : g 9 = c.LOFF
  nP : g 11 = c.nP
  pool : g 12 = c.POOL
  lay : g 14 = c.LAY
  mt : g 15 = c.MT
  pb : g 16 = c.PB
  labS : g 17 = c.labS
  labT : g 18 = c.labT
  xS : g 19 = c.xS
  xT : g 20 = c.xT
  M : g 21 = c.M
  zero : g 23 = 0
  lsb : g 24 = c.LSB
  ltb : g 25 = c.LTB
  one : g 31 = 1

theorem sr2lake0m_fx_upd {c : Sr2lake0mC} {g : ℕ → ℤ} (h : Sr2lake0mFx c g) {o : ℕ} (ho : 22 ≤ o)
    (h23 : o ≠ 23) (h24 : o ≠ 24) (h25 : o ≠ 25) (h31 : o ≠ 31) (x : ℤ) :
    Sr2lake0mFx c (Function.update g o x) := by
  obtain ⟨h1, h3, h9, h11, h12, h14, h15, h16, h17, h18, h19, h20, h21, h23', h24', h25', h31'⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [Function.update_of_ne (by omega)] <;> assumption

theorem sr2lake0m_fx_fk {c : Sr2lake0mC} {g g' : ℕ → ℤ} (h : Sr2lake0mFx c g)
    (hk : Sr2lake0mFK g g') : Sr2lake0mFx c g' := by
  obtain ⟨h1, h3, h9, h11, h12, h14, h15, h16, h17, h18, h19, h20, h21, h23', h24', h25', h31'⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [hk _ (by e0mo) (by e0mo) (by e0mo) (by e0mo) (by e0mo)] <;> assumption

theorem sr2lake0m_fx_fk4 {c : Sr2lake0mC} {g g' : ℕ → ℤ} {a b d e : ℕ} {x1 x2 x3 x4 : ℤ}
    (h : Sr2lake0mFx c g) (ha : 32 ≤ a) (hb : 32 ≤ b) (hd : 32 ≤ d) (he : 32 ≤ e)
    (hk : Sr2lake0mFK (Function.update (Function.update (Function.update
      (Function.update g a x1) b x2) d x3) e x4) g') : Sr2lake0mFx c g' :=
  sr2lake0m_fx_fk (sr2lake0m_fx_upd (sr2lake0m_fx_upd (sr2lake0m_fx_upd (sr2lake0m_fx_upd h
    (by omega) (by omega) (by omega) (by omega) (by omega) _) (by omega) (by omega) (by omega)
    (by omega) (by omega) _) (by omega) (by omega) (by omega) (by omega) (by omega) _)
    (by omega) (by omega) (by omega) (by omega) (by omega) _) hk

/-! ## 3. The prologue -/

/-- The prologue. -/
def sr2lake0mPro : Sr2lnkreiP :=
  seqL [.ins (addc 22 14 18), .ld 17 22, .ins (addc 22 14 19), .ld 18 22,
    .ins (addc 22 14 21), .ld 19 22, .ins (addc 22 14 22), .ld 41 22, .ins (add 19 19 41),
    .ins (addc 22 14 23), .ld 41 22, .ins (add 19 19 41),
    .ins (addc 22 14 24), .ld 20 22, .ins (addc 22 14 25), .ld 41 22, .ins (add 20 20 41),
    .ins (addc 22 14 26), .ld 41 22, .ins (add 20 20 41),
    .ins (mul 21 17 18), .ins (cst 23 0), .ins (cst 31 1), .ins (addc 24 16 46),
    .ins (add 25 24 11)]

section Pro

variable {W : ℤ} {S : ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2lake0m_pro_spec {c : Sr2lake0mC} {g ν : ℕ → ℤ} (hH : Sr2lake0mH c W S)
    (hM : Sr2lake0mM c ν) (h1 : g 1 = c.numR) (h3 : g 3 = c.numJ) (h9 : g 9 = c.LOFF)
    (h11 : g 11 = c.nP) (h12 : g 12 = c.POOL) (h14 : g 14 = c.LAY) (h15 : g 15 = c.MT)
    (h16 : g 16 = c.PB) :
    Sr2lake0mSq W S c.PB 46 sr2lake0mPro g ν 500 fun g' ν' => ν' = ν ∧ Sr2lake0mFx c g' := by
  have hmt := hH.mt; have hlay := hH.lay; have hsp := hH.sp; have hsw := hH.sw
  have hwS := hH.wS; have hwT := hH.wT
  unfold Sr2lake0mC.LTB at hsp
  unfold Sr2lake0mC.xS at hwS; unfold Sr2lake0mC.xT at hwT
  have hM0 : c.M ≤ c.labS * c.labT := le_rfl
  have hW0 : (0 : ℤ) ≤ W := le_trans (by positivity) hsw
  have hSW : ∀ n : ℕ, n ≤ S → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hsw
  have hL : ∀ i ≤ 26, ((c.LAY + i : ℕ) : ℤ) ≤ W := fun i hi => hSW _ (by omega)
  unfold sr2lake0mPro
  simp only [seqL]
  refine sr2lake0m_insT (by decide) (by e0mev; rw [h14]; exact ⟨hSW 18 (by omega), by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hL 18 (by e0mo)⟩) (by e0mev <;> omega) ?_
  refine sr2lake0m_ldT (x := c.LAY + 18) (by e0mo) (by e0mo) (by e0mev; rw [h14]; e0mcast)
    (by omega) (Or.inl (by omega)) ?_
  refine sr2lake0m_insT (by decide) (by e0mev; rw [h14]; exact ⟨hSW 19 (by omega), by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hL 19 (by e0mo)⟩) (by e0mev <;> omega) ?_
  refine sr2lake0m_ldT (x := c.LAY + 19) (by e0mo) (by e0mo) (by e0mev; rw [h14]; e0mcast)
    (by omega) (Or.inl (by omega)) ?_
  refine sr2lake0m_insT (by decide) (by e0mev; rw [h14]; exact ⟨hSW 21 (by omega), by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hL 21 (by e0mo)⟩) (by e0mev <;> omega) ?_
  refine sr2lake0m_ldT (x := c.LAY + 21) (by e0mo) (by e0mo) (by e0mev; rw [h14]; e0mcast)
    (by omega) (Or.inl (by omega)) ?_
  refine sr2lake0m_insT (by decide) (by e0mev; rw [h14]; exact ⟨hSW 22 (by omega), by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hL 22 (by e0mo)⟩) (by e0mev <;> omega) ?_
  refine sr2lake0m_ldT (x := c.LAY + 22) (by e0mo) (by e0mo) (by e0mev; rw [h14]; e0mcast)
    (by omega) (Or.inl (by omega)) ?_
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hM.US, hM.OS, abs_of_nonneg (by positivity)]; push_cast at hwS ⊢; omega)
    (by e0mev <;> omega) ?_
  refine sr2lake0m_insT (by decide) (by e0mev; rw [h14]; exact ⟨hSW 23 (by omega), by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hL 23 (by e0mo)⟩) (by e0mev <;> omega) ?_
  refine sr2lake0m_ldT (x := c.LAY + 23) (by e0mo) (by e0mo) (by e0mev; rw [h14]; e0mcast)
    (by omega) (Or.inl (by omega)) ?_
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hM.US, hM.OS, hM.FS, abs_of_nonneg (by positivity)]; push_cast at hwS ⊢; omega)
    (by e0mev <;> omega) ?_
  refine sr2lake0m_insT (by decide) (by e0mev; rw [h14]; exact ⟨hSW 24 (by omega), by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hL 24 (by e0mo)⟩) (by e0mev <;> omega) ?_
  refine sr2lake0m_ldT (x := c.LAY + 24) (by e0mo) (by e0mo) (by e0mev; rw [h14]; e0mcast)
    (by omega) (Or.inl (by omega)) ?_
  refine sr2lake0m_insT (by decide) (by e0mev; rw [h14]; exact ⟨hSW 25 (by omega), by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hL 25 (by e0mo)⟩) (by e0mev <;> omega) ?_
  refine sr2lake0m_ldT (x := c.LAY + 25) (by e0mo) (by e0mo) (by e0mev; rw [h14]; e0mcast)
    (by omega) (Or.inl (by omega)) ?_
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hM.UT, hM.OT, abs_of_nonneg (by positivity)]; push_cast at hwT ⊢; omega)
    (by e0mev <;> omega) ?_
  refine sr2lake0m_insT (by decide) (by e0mev; rw [h14]; exact ⟨hSW 26 (by omega), by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hL 26 (by e0mo)⟩) (by e0mev <;> omega) ?_
  refine sr2lake0m_ldT (x := c.LAY + 26) (by e0mo) (by e0mo) (by e0mev; rw [h14]; e0mcast)
    (by omega) (Or.inl (by omega)) ?_
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hM.UT, hM.OT, hM.FT, abs_of_nonneg (by positivity)]; push_cast at hwT ⊢; omega)
    (by e0mev <;> omega) ?_
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hM.labS, hM.labT, abs_of_nonneg (by positivity)]
    exact_mod_cast hSW (c.labS * c.labT) (by unfold Sr2lake0mC.M at hmt; omega)) (by e0mev <;> omega) ?_
  refine sr2lake0m_insT (by decide) (by e0mev; exact hW0) (by e0mev <;> omega) ?_
  refine sr2lake0m_insT (by decide) (by e0mev; exact hSW 1 (by omega)) (by e0mev <;> omega) ?_
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [h16]; refine ⟨hSW 46 (by omega), ?_⟩
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hSW (c.PB + 46) (by omega))
    (by e0mev <;> omega) ?_
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [h16, h11, abs_of_nonneg (by positivity)]
    exact_mod_cast hSW (c.PB + 46 + c.nP) (by omega)) (by e0mev <;> omega) ?_
  refine sr2lake0m_skipT ⟨rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals e0mev
  all_goals try assumption
  all_goals try simp only [hM.labS, hM.labT, hM.US, hM.OS, hM.FS, hM.UT, hM.OT, hM.FT, h16, h11,
        Sr2lake0mC.M, Sr2lake0mC.xS, Sr2lake0mC.xT, Sr2lake0mC.LSB, Sr2lake0mC.LTB]
  all_goals e0mcast

end Pro

/-! ## 4. Arithmetic of the pass -/

section Math

variable {c : Sr2lake0mC} {W : ℤ} {S : ℕ}

theorem sr2lake0m_acc_succ (c : Sr2lake0mC) (v j i : ℕ) :
    c.acc v (j + 1) i = c.acc v j i + c.w v j i := by
  unfold Sr2lake0mC.acc; rw [sum_range_succ]; ring

theorem sr2lake0m_acc_row (c : Sr2lake0mC) (v i : ℕ) : c.acc v c.numJ i = c.acc (v + 1) 0 i := by
  unfold Sr2lake0mC.acc; rw [sum_range_succ]; simp

theorem sr2lake0m_acc_zero (c : Sr2lake0mC) (i : ℕ) : c.acc 0 0 i = 0 := by
  simp [Sr2lake0mC.acc]

theorem sr2lake0m_tot_succ (c : Sr2lake0mC) (v j : ℕ) :
    c.tot v (j + 1) = c.tot v j + c.cnt v j := by
  unfold Sr2lake0mC.tot; rw [sum_range_succ]; ring

theorem sr2lake0m_tot_row (c : Sr2lake0mC) (v : ℕ) : c.tot v c.numJ = c.tot (v + 1) 0 := by
  unfold Sr2lake0mC.tot; rw [sum_range_succ]; simp

theorem sr2lake0m_tot_zero (c : Sr2lake0mC) : c.tot 0 0 = 0 := by
  simp [Sr2lake0mC.tot]

theorem sr2lake0m_acc_le_tot (c : Sr2lake0mC) (v j i : ℕ) : c.acc v j i ≤ c.tot v j := by
  unfold Sr2lake0mC.acc Sr2lake0mC.tot
  have hw : ∀ v' j', c.w v' j' i ≤ c.cnt v' j' := fun v' j' => by
    unfold Sr2lake0mC.w; split_ifs <;> omega
  exact Nat.add_le_add (sum_le_sum fun v' _ => sum_le_sum fun j' _ => hw v' j')
    (sum_le_sum fun j' _ => hw v j')

theorem sr2lake0m_lo_mono (hH : Sr2lake0mH c W S) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ c.numR * c.numJ) : c.lo a ≤ c.lo b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact (ih (by omega) (by omega)).trans (hH.mono b (by omega))

theorem sr2lake0m_row_le {c : Sr2lake0mC} {v j : ℕ} (hv : v < c.numR) (hj : j ≤ c.numJ) :
    v * c.numJ + j ≤ c.numR * c.numJ := by
  have : (v + 1) * c.numJ ≤ c.numR * c.numJ := Nat.mul_le_mul_right _ hv
  rw [Nat.add_mul, one_mul] at this; omega

/-- The pass sums telescope. -/
theorem sr2lake0m_tot_eq (hH : Sr2lake0mH c W S) :
    ∀ v j, (v < c.numR ∧ j ≤ c.numJ) ∨ (v = c.numR ∧ j = 0) →
      c.tot v j + c.lo 0 = c.lo (v * c.numJ + j) := by
  have hrow : ∀ v, v < c.numR → ∀ j ≤ c.numJ,
      ∑ j' ∈ range j, c.cnt v j' + c.lo (v * c.numJ) = c.lo (v * c.numJ + j) := by
    intro v hv j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [sum_range_succ]
      have h1 := ih (by omega)
      have h2 := hH.mono (v * c.numJ + j) (by have := sr2lake0m_row_le (c := c) hv hj; omega)
      have e : c.cnt v j = c.lo (v * c.numJ + j + 1) - c.lo (v * c.numJ + j) := rfl
      rw [e, show v * c.numJ + (j + 1) = v * c.numJ + j + 1 by omega]
      omega
  have hall : ∀ v ≤ c.numR,
      ∑ v' ∈ range v, ∑ j' ∈ range c.numJ, c.cnt v' j' + c.lo 0 = c.lo (v * c.numJ) := by
    intro v
    induction v with
    | zero => intro _; simp
    | succ v ih =>
      intro hv
      rw [sum_range_succ]
      have h1 := ih (by omega)
      have h2 := hrow v (by omega) c.numJ le_rfl
      rw [Nat.add_mul, one_mul]
      omega
  rintro v j (⟨hv, hj⟩ | ⟨rfl, rfl⟩)
  · unfold Sr2lake0mC.tot
    have h1 := hall v hv.le
    have h2 := hrow v hv j hj
    omega
  · unfold Sr2lake0mC.tot
    simpa using hall c.numR le_rfl

theorem sr2lake0m_tot_le (hH : Sr2lake0mH c W S) {v j : ℕ}
    (h : (v < c.numR ∧ j ≤ c.numJ) ∨ (v = c.numR ∧ j = 0)) : c.tot v j ≤ S := by
  have e := sr2lake0m_tot_eq hH v j h
  have hk : v * c.numJ + j ≤ c.numR * c.numJ := by
    rcases h with ⟨hv, hj⟩ | ⟨rfl, rfl⟩
    · exact sr2lake0m_row_le hv hj
    · simp
  have := sr2lake0m_lo_mono hH hk le_rfl
  have := hH.lo_le
  omega

theorem sr2lake0m_lab_lt (c : Sr2lake0mC) (hH : Sr2lake0mH c W S) (v j : ℕ) : c.ix v j < c.M := by
  unfold Sr2lake0mC.ix Sr2lake0mC.M
  have h1 : c.lS (c.pj j) < c.labS := Nat.mod_lt _ (by have := hH.labS1; omega)
  have h2 : c.lT v < c.labT := Nat.mod_lt _ (by have := hH.labT1; omega)
  calc c.lS (c.pj j) * c.labT + c.lT v < c.lS (c.pj j) * c.labT + c.labT := by omega
    _ = (c.lS (c.pj j) + 1) * c.labT := by ring
    _ ≤ c.labS * c.labT := Nat.mul_le_mul_right _ h1

theorem sr2lake0m_fill_eq {ν : ℕ → ℤ} {base n : ℕ} {f : ℕ → ℤ}
    (h : ∀ i < n, ν (base + i) = f i) : sr2lnkreqFill ν base n f = ν := by
  funext x
  simp only [sr2lnkreqFill]
  split_ifs with hx
  · rw [← h (x - base) (by omega)]; congr 1; omega
  · rfl

theorem sr2lake0m_fill_upd (ν : ℕ → ℤ) {base n i : ℕ} (hi : i < n) (f : ℕ → ℤ) (y : ℤ) :
    Function.update (sr2lnkreqFill ν base n f) (base + i) y =
      sr2lnkreqFill ν base n (Function.update f i y) := by
  funext x
  by_cases hx : x = base + i
  · subst hx; simp [sr2lnkreqFill, hi]
  · rw [Function.update_of_ne hx]
    simp only [sr2lnkreqFill]
    split_ifs with h1
    · rw [Function.update_of_ne (by omega)]
    · rfl

end Math

/-! ## 5. Zeroing and the label tables -/

/-- Zero the table `[MT, MT + M)`. -/
def sr2lake0mZero : Sr2lnkreiP := .loop 26 21 (seqL [.ins (add 22 15 26), .st 22 23])

/-- The source-label table. -/
def sr2lake0mFS : Sr2lnkreiP :=
  seqL [.ins (addc 42 17 0), .ins (addc 43 11 0), .ins (addc 44 19 0), .ins (addc 45 24 0),
    sr2lake0mFill]

/-- The target-label table. -/
def sr2lake0mFT : Sr2lnkreiP :=
  seqL [.ins (addc 42 18 0), .ins (addc 43 1 0), .ins (addc 44 20 0), .ins (addc 45 25 0),
    sr2lake0mFill]

section Seg

variable {W : ℤ} {S : ℕ} {c : Sr2lake0mC}

set_option maxHeartbeats 2000000 in
theorem sr2lake0m_zero_spec (hH : Sr2lake0mH c W S) {g ν : ℕ → ℤ} (hfx : Sr2lake0mFx c g) :
    Sr2lake0mSq W S c.PB 46 sr2lake0mZero g ν (30 + c.M * (40 + 30)) fun g' ν' =>
      ν' = sr2lnkreqFill ν c.MT c.M (fun _ => 0) ∧ Sr2lake0mFx c g' := by
  have hmt := hH.mt; have hsp := hH.sp; have hsw := hH.sw
  unfold Sr2lake0mC.LTB at hsp
  have hSW : ∀ n : ℕ, n ≤ S → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hsw
  unfold sr2lake0mZero
  refine sr2lake0m_loop (fun i g' ν' => ν' = sr2lnkreqFill ν c.MT i (fun _ => 0) ∧
    Sr2lake0mFx c g') 40 c.M (by e0mo) (by e0mo) hfx.M
    (by exact_mod_cast hSW (c.M + 1) (by omega))
    ⟨(sr2lnkreq_fill_zero _ _ _).symm, sr2lake0m_fx_upd hfx (by e0mo) (by e0mo)
      (by e0mo) (by e0mo) (by e0mo) _⟩ ?_
  rintro i hi g' ν' ⟨rfl, hf⟩ hci
  simp only [seqL]
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hf.mt, hci, abs_of_nonneg (by positivity)]
    exact_mod_cast hSW (c.MT + i) (by omega)) (by e0mev <;> omega) ?_
  refine sr2lake0m_stT (x := c.MT + i) (by e0mo) (by e0mo)
    (by e0mev; rw [hf.mt, hci]; e0mcast) (by omega) (Or.inl (by omega)) ?_
  refine sr2lake0m_skipT ⟨?_, ?_⟩
  · e0mev; rw [hf.zero, ← sr2lnkreq_fill_succ]
  · exact sr2lake0m_fx_upd (sr2lake0m_fx_upd hf (by e0mo) (by e0mo) (by e0mo)
      (by e0mo) (by e0mo) _) (by e0mo) (by e0mo) (by e0mo) (by e0mo)
      (by e0mo) _

set_option maxHeartbeats 2000000 in
theorem sr2lake0m_fs_spec (hH : Sr2lake0mH c W S) {g ν : ℕ → ℤ} (hfx : Sr2lake0mFx c g) :
    Sr2lake0mSq W S c.PB 46 sr2lake0mFS g ν (140 * (c.xS + c.nP + 1) + 80) fun g' ν' =>
      ν' = sr2lnkreqFill ν c.LSB c.nP (fun a => (c.lS a : ℤ)) ∧ Sr2lake0mFx c g' := by
  have hsp := hH.sp; have hsw := hH.sw; have hwS := hH.wS
  unfold Sr2lake0mC.LTB at hsp
  have hSW : ∀ n : ℕ, n ≤ S → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hsw
  have hW0 : (0 : ℤ) ≤ W := le_trans (by positivity) hsw
  unfold sr2lake0mFS
  simp only [seqL]
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hfx.labS, abs_of_nonneg (by positivity)]
    exact ⟨hW0, by push_cast at hwS; omega⟩) (by e0mev <;> omega) ?_
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hfx.nP, abs_of_nonneg (by positivity)]
    exact ⟨hW0, by push_cast at hwS; omega⟩) (by e0mev <;> omega) ?_
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hfx.xS, abs_of_nonneg (by positivity)]
    exact ⟨hW0, by push_cast at hwS; omega⟩) (by e0mev <;> omega) ?_
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hfx.lsb, abs_of_nonneg (by positivity)]
    exact ⟨hW0, hSW _ (by unfold Sr2lake0mC.LSB; omega)⟩) (by e0mev <;> omega) ?_
  refine sr2lake0m_seqT (sr2lake0m_fill (lab := c.labS) (n := c.nP) (x := c.xS) (base := c.LSB)
    (by e0mo) (by e0mev; rw [hfx.labS]) (by e0mev; rw [hfx.nP])
    (by e0mev; rw [hfx.xS]) (by e0mev; rw [hfx.lsb]) hH.labS1
    (by unfold Sr2lake0mC.LSB; omega) (by unfold Sr2lake0mC.LSB; omega) hsw hwS)
    (fun g' ν' ⟨h1, h2⟩ => sr2lake0m_skipT (t := 0) ⟨h1, ?_⟩) (by omega)
  exact sr2lake0m_fx_fk4 hfx (by e0mo) (by e0mo) (by e0mo) (by e0mo) h2

set_option maxHeartbeats 2000000 in
theorem sr2lake0m_ft_spec (hH : Sr2lake0mH c W S) {g ν : ℕ → ℤ} (hfx : Sr2lake0mFx c g) :
    Sr2lake0mSq W S c.PB 46 sr2lake0mFT g ν (140 * (c.xT + c.numR + 1) + 80) fun g' ν' =>
      ν' = sr2lnkreqFill ν c.LTB c.numR (fun v => (c.lT v : ℤ)) ∧ Sr2lake0mFx c g' := by
  have hsp := hH.sp; have hsw := hH.sw; have hwT := hH.wT
  unfold Sr2lake0mC.LTB at hsp
  have hSW : ∀ n : ℕ, n ≤ S → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hsw
  have hW0 : (0 : ℤ) ≤ W := le_trans (by positivity) hsw
  unfold sr2lake0mFT
  simp only [seqL]
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hfx.labT, abs_of_nonneg (by positivity)]
    exact ⟨hW0, by push_cast at hwT; omega⟩) (by e0mev <;> omega) ?_
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hfx.numR, abs_of_nonneg (by positivity)]
    exact ⟨hW0, by push_cast at hwT; omega⟩) (by e0mev <;> omega) ?_
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hfx.xT, abs_of_nonneg (by positivity)]
    exact ⟨hW0, by push_cast at hwT; omega⟩) (by e0mev <;> omega) ?_
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hfx.ltb, abs_of_nonneg (by positivity)]
    exact ⟨hW0, hSW _ (by unfold Sr2lake0mC.LTB; omega)⟩) (by e0mev <;> omega) ?_
  refine sr2lake0m_seqT (sr2lake0m_fill (lab := c.labT) (n := c.numR) (x := c.xT) (base := c.LTB)
    (by e0mo) (by e0mev; rw [hfx.labT]) (by e0mev; rw [hfx.numR])
    (by e0mev; rw [hfx.xT]) (by e0mev; rw [hfx.ltb]) hH.labT1
    (by unfold Sr2lake0mC.LTB; omega) (by unfold Sr2lake0mC.LTB; omega) hsw hwT)
    (fun g' ν' ⟨h1, h2⟩ => sr2lake0m_skipT (t := 0) ⟨h1, ?_⟩) (by omega)
  exact sr2lake0m_fx_fk4 hfx (by e0mo) (by e0mo) (by e0mo) (by e0mo) h2

end Seg

/-! ## 6. The pass -/

/-- One pair `(v, j) = (g 26, g 27)`. -/
def sr2lake0mIn : Sr2lnkreiP :=
  seqL [.ins (add 22 12 27), .ld 41 22, .ins (add 22 24 41), .ld 33 22,
    .ins (mul 34 33 18), .ins (add 34 34 32), .ins (add 34 34 15),
    .ins (mul 35 26 3), .ins (add 35 35 27), .ins (add 35 35 9),
    .ld 36 35, .ins (addc 35 35 1), .ld 37 35, .sub 38 37 36,
    .ld 39 34, .ins (add 39 39 38), .st 34 39, .ins (add 40 40 38)]

/-- The pass. -/
def sr2lake0mMain : Sr2lnkreiP :=
  .seq (.ins (cst 40 0)) (.loop 26 1 (.seq (seqL [.ins (add 22 25 26), .ld 32 22])
    (.loop 27 3 sr2lake0mIn)))

/-- The last cell. -/
def sr2lake0mFin : Sr2lnkreiP :=
  seqL [.ins (add 22 15 21), .ite 40 31 (.st 22 31) (.st 22 40)]

/-- The memory facts the pass reads. -/
structure Sr2lake0mRd (c : Sr2lake0mC) (ν : ℕ → ℤ) : Prop where
  inp : Sr2lake0mM c ν
  ls : ∀ a < c.nP, ν (c.LSB + a) = c.lS a
  lt : ∀ v < c.numR, ν (c.LTB + v) = c.lT v

/-- The pass invariant inside row `v`. -/
def Sr2lake0mIi (c : Sr2lake0mC) (ν : ℕ → ℤ) (v j : ℕ) (g' ν' : ℕ → ℤ) : Prop :=
  ν' = sr2lnkreqFill ν c.MT c.M (fun i => (c.acc v j i : ℤ)) ∧ g' 40 = c.tot v j ∧
    g' 32 = c.lT v ∧ g' 26 = v ∧ Sr2lake0mFx c g'

section Pass

variable {W : ℤ} {S : ℕ} {c : Sr2lake0mC}

set_option maxHeartbeats 8000000 in
theorem sr2lake0m_in_spec (hH : Sr2lake0mH c W S) {ν : ℕ → ℤ} (hR : Sr2lake0mRd c ν) {v j : ℕ}
    (hv : v < c.numR) (hj : j < c.numJ) {g' ν' : ℕ → ℤ} (hI : Sr2lake0mIi c ν v j g' ν')
    (hcj : g' 27 = j) :
    Sr2lake0mSq W S c.PB 46 sr2lake0mIn g' ν' 360 fun g'' ν'' =>
      Sr2lake0mIi c ν v (j + 1) (Function.update g'' 27 ((j : ℤ) + 1)) ν'' := by
  obtain ⟨rfl, h40, h32, h26, hf⟩ := hI
  have hmt := hH.mt; have hsp := hH.sp; have hsw := hH.sw; have hpool := hH.pool
  have hloff := hH.loff
  unfold Sr2lake0mC.LTB at hsp
  have hSW : ∀ n : ℕ, n ≤ S → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hsw
  have hW0 : (0 : ℤ) ≤ W := le_trans (by positivity) hsw
  set f : ℕ → ℤ := fun i => (c.acc v j i : ℤ) with hfdef
  have hpj := hH.pj j hj
  have hix := sr2lake0m_lab_lt c hH v j
  have hk := sr2lake0m_row_le (c := c) hv (show j + 1 ≤ c.numJ by omega)
  have hlo1 := sr2lake0m_lo_mono hH (show v * c.numJ + j + 1 ≤ c.numR * c.numJ by omega) le_rfl
  have hlo0 := sr2lake0m_lo_mono hH (show v * c.numJ + j ≤ c.numR * c.numJ by omega) le_rfl
  have hlom := hH.mono (v * c.numJ + j) (by omega)
  have hlS := hH.lo_le
  have htot := sr2lake0m_tot_le hH (v := v) (j := j + 1) (Or.inl ⟨hv, by omega⟩)
  rw [sr2lake0m_tot_succ] at htot
  have hacc := sr2lake0m_acc_le_tot c v j (c.ix v j)
  have hvJ : v * c.numJ ≤ c.numR * c.numJ := Nat.mul_le_mul_right _ hv.le
  -- reads
  have r41 : sr2lnkreqFill ν c.MT c.M f (c.POOL + j) = c.pj j := by
    rw [sr2lnkreq_fill_out (Or.inl (by omega)), hR.inp.pool j hj]
  have r33 : sr2lnkreqFill ν c.MT c.M f (c.LSB + c.pj j) = c.lS (c.pj j) := by
    rw [sr2lnkreq_fill_out (Or.inr (by unfold Sr2lake0mC.LSB; omega)), hR.ls _ hpj]
  have r36 : sr2lnkreqFill ν c.MT c.M f (c.LOFF + (v * c.numJ + j)) = c.lo (v * c.numJ + j) := by
    rw [sr2lnkreq_fill_out (Or.inl (by omega)), hR.inp.loff _ (by omega)]
  have r37 : sr2lnkreqFill ν c.MT c.M f (c.LOFF + (v * c.numJ + j + 1)) =
      c.lo (v * c.numJ + j + 1) := by
    rw [sr2lnkreq_fill_out (Or.inl (by omega)), hR.inp.loff _ (by omega)]
  have r39 : sr2lnkreqFill ν c.MT c.M f (c.MT + c.ix v j) = c.acc v j (c.ix v j) :=
    sr2lnkreq_fill_in hix
  have ecnt : ((c.lo (v * c.numJ + j + 1) : ℤ) - (c.lo (v * c.numJ + j) : ℤ)) = (c.cnt v j : ℤ) := by
    unfold Sr2lake0mC.cnt; rw [Nat.cast_sub hlom]
  unfold sr2lake0mIn
  simp only [seqL]
  -- 1. g22 := POOL + j
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hf.pool, hcj, abs_of_nonneg (by positivity)]
    exact_mod_cast hSW (c.POOL + j) (by omega)) (by e0mev <;> omega) ?_
  -- 2. g41 := pj j
  refine sr2lake0m_ldT (x := c.POOL + j) (by e0mo) (by e0mo)
    (by e0mev; rw [hf.pool, hcj]; e0mcast) (by omega) (Or.inl (by omega)) ?_
  rw [r41]
  -- 3. g22 := LSB + pj j
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hf.lsb, abs_of_nonneg (by positivity)]
    exact_mod_cast hSW (c.LSB + c.pj j) (by unfold Sr2lake0mC.LSB; omega)) (by e0mev <;> omega) ?_
  -- 4. g33 := lS (pj j)
  refine sr2lake0m_ldT (x := c.LSB + c.pj j) (by e0mo) (by e0mo)
    (by e0mev; rw [hf.lsb]; e0mcast) (by unfold Sr2lake0mC.LSB; omega)
    (Or.inr (by unfold Sr2lake0mC.LSB; omega)) ?_
  rw [r33]
  have hlSl : c.lS (c.pj j) * c.labT ≤ c.M := by unfold Sr2lake0mC.ix at hix; omega
  -- 5. g34 := lS * labT
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hf.labT, abs_of_nonneg (by positivity)]
    exact_mod_cast hSW (c.lS (c.pj j) * c.labT) (by omega)) (by e0mev <;> omega) ?_
  -- 6. g34 += lT v
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [h32, hf.labT, abs_of_nonneg (by positivity)]
    exact_mod_cast hSW (c.lS (c.pj j) * c.labT + c.lT v) (by unfold Sr2lake0mC.ix at hix; omega))
    (by e0mev <;> omega) ?_
  -- 7. g34 += MT
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [h32, hf.mt, hf.labT, abs_of_nonneg (by positivity)]
    exact_mod_cast hSW (c.lS (c.pj j) * c.labT + c.lT v + c.MT) (by unfold Sr2lake0mC.ix at hix; omega))
    (by e0mev <;> omega) ?_
  -- 8. g35 := v * numJ
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [h26, hf.numJ, abs_of_nonneg (by positivity)]
    exact_mod_cast hSW (v * c.numJ) (by omega)) (by e0mev <;> omega) ?_
  -- 9. g35 += j
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [h26, hf.numJ, hcj, abs_of_nonneg (by positivity)]
    exact_mod_cast hSW (v * c.numJ + j) (by omega)) (by e0mev <;> omega) ?_
  -- 10. g35 += LOFF
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [h26, hf.numJ, hcj, hf.loff, abs_of_nonneg (by positivity)]
    exact_mod_cast hSW (v * c.numJ + j + c.LOFF) (by omega)) (by e0mev <;> omega) ?_
  -- 11. g36 := lo k
  refine sr2lake0m_ldT (x := c.LOFF + (v * c.numJ + j)) (by e0mo) (by e0mo)
    (by e0mev; rw [h26, hf.numJ, hcj, hf.loff]; e0mcast) (by omega) (Or.inl (by omega)) ?_
  rw [r36]
  -- 12. g35 += 1
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [h26, hf.numJ, hcj, hf.loff, abs_of_nonneg (by positivity)]
    exact ⟨hSW 1 (by omega), by exact_mod_cast hSW (v * c.numJ + j + c.LOFF + 1) (by omega)⟩)
    (by e0mev <;> omega) ?_
  -- 13. g37 := lo (k + 1)
  refine sr2lake0m_ldT (x := c.LOFF + (v * c.numJ + j + 1)) (by e0mo) (by e0mo)
    (by e0mev; rw [h26, hf.numJ, hcj, hf.loff]; e0mcast) (by omega) (Or.inl (by omega)) ?_
  rw [r37]
  -- 14. g38 := cnt
  refine sr2lake0m_subT (by e0mo) (by e0mo) (by e0mo) (by
    e0mev; rw [ecnt, abs_of_nonneg (by positivity)]
    exact_mod_cast hSW (c.cnt v j) (by unfold Sr2lake0mC.cnt; omega)) ?_
  -- 15. g39 := acc ix
  refine sr2lake0m_ldT (x := c.MT + c.ix v j) (by e0mo) (by e0mo)
    (by e0mev; rw [h32, hf.mt, hf.labT]; unfold Sr2lake0mC.ix; e0mcast)
    (by omega) (Or.inl (by omega)) ?_
  rw [r39]
  -- 16. g39 += cnt
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [ecnt, abs_of_nonneg (by positivity)]
    exact_mod_cast hSW (c.acc v j (c.ix v j) + c.cnt v j) (by omega)) (by e0mev <;> omega) ?_
  -- 17. store
  refine sr2lake0m_stT (x := c.MT + c.ix v j) (by e0mo) (by e0mo)
    (by e0mev; rw [h32, hf.mt, hf.labT]; unfold Sr2lake0mC.ix; e0mcast)
    (by omega) (Or.inl (by omega)) ?_
  -- 18. tot += cnt
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [ecnt, h40, abs_of_nonneg (by positivity)]
    exact_mod_cast hSW (c.tot v j + c.cnt v j) (by omega)) (by e0mev <;> omega) ?_
  refine sr2lake0m_skipT ⟨?_, ?_, ?_, ?_, ?_⟩
  · e0mev
    rw [ecnt, sr2lake0m_fill_upd ν hix]
    congr 1
    funext i
    rw [sr2lake0m_acc_succ]
    unfold Sr2lake0mC.w
    by_cases hi : i = c.ix v j
    · subst hi; simp
    · rw [Function.update_of_ne hi, if_neg (Ne.symm hi)]; simp [hfdef]
  · e0mev; rw [ecnt, h40, sr2lake0m_tot_succ]; push_cast; ring
  · e0mev; exact h32
  · e0mev; exact h26
  · obtain ⟨f1, f3, f9, f11, f12, f14, f15, f16, f17, f18, f19, f20, f21, f23, f24, f25, f31⟩ := hf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> e0mev <;>
      assumption

set_option maxHeartbeats 4000000 in
theorem sr2lake0m_main_spec (hH : Sr2lake0mH c W S) {g ν : ℕ → ℤ} (hfx : Sr2lake0mFx c g)
    (hR : Sr2lake0mRd c ν) (hz : ∀ i < c.M, ν (c.MT + i) = 0) :
    Sr2lake0mSq W S c.PB 46 sr2lake0mMain g ν
      ((30 + c.numR * ((40 + (30 + c.numJ * (360 + 30))) + 30)) + 20) fun g' ν' =>
      ν' = sr2lnkreqFill ν c.MT c.M (fun i => (c.acc c.numR 0 i : ℤ)) ∧
        g' 40 = c.tot c.numR 0 ∧ Sr2lake0mFx c g' := by
  have hmt := hH.mt; have hsp := hH.sp; have hsw := hH.sw
  unfold Sr2lake0mC.LTB at hsp
  have hSW : ∀ n : ℕ, n ≤ S → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hsw
  have hW0 : (0 : ℤ) ≤ W := le_trans (by positivity) hsw
  unfold sr2lake0mMain
  refine sr2lake0m_insT (by decide) (by e0mev; exact hW0) (by e0mev <;> omega) ?_
  have hfx1 := sr2lake0m_fx_upd hfx (o := 40) (by e0mo) (by e0mo) (by e0mo)
    (by e0mo) (by e0mo) 0
  have hWR : ((c.numR : ℤ) + 1) ≤ W := by have := hH.wT; push_cast at this; omega
  refine sr2lake0m_loop (fun v g' ν' =>
      ν' = sr2lnkreqFill ν c.MT c.M (fun i => (c.acc v 0 i : ℤ)) ∧ g' 40 = c.tot v 0 ∧
        Sr2lake0mFx c g') _ c.numR (by e0mo) (by e0mo)
    (by e0mev; exact hfx.numR) hWR ⟨?_, ?_, ?_⟩ ?_
  · rw [sr2lake0m_fill_eq]
    intro i hi; simp [hz i hi, sr2lake0m_acc_zero]
  · e0mev; simp [sr2lake0m_tot_zero]
  · exact sr2lake0m_fx_upd hfx1 (by e0mo) (by e0mo) (by e0mo) (by e0mo)
      (by e0mo) _
  rintro v hv g' ν' ⟨rfl, h40, hf⟩ hcv
  refine sr2lake0m_seqT (t₁ := 40) (t₂ := 30 + c.numJ * (360 + 30))
    (P₁ := fun g'' ν'' => Sr2lake0mIi c ν v 0 g'' ν'') ?_ ?_ (by omega)
  · simp only [seqL]
    refine sr2lake0m_insT (by decide) (by
      e0mev; rw [hf.ltb, hcv, abs_of_nonneg (by positivity)]
      exact_mod_cast hSW (c.LTB + v) (by unfold Sr2lake0mC.LTB; omega)) (by e0mev <;> omega) ?_
    refine sr2lake0m_ldT (x := c.LTB + v) (by e0mo) (by e0mo)
      (by e0mev; rw [hf.ltb, hcv]; e0mcast) (by unfold Sr2lake0mC.LTB; omega)
      (Or.inr (by unfold Sr2lake0mC.LTB; omega)) ?_
    refine sr2lake0m_skipT (P := fun g'' ν'' => Sr2lake0mIi c ν v 0 g'' ν'') ⟨?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · e0mev; exact h40
    · e0mev
      rw [sr2lnkreq_fill_out (Or.inr (by unfold Sr2lake0mC.LTB; omega)), hR.lt v hv]
    · e0mev; exact hcv
    · exact sr2lake0m_fx_upd (sr2lake0m_fx_upd hf (by e0mo) (by e0mo) (by e0mo)
        (by e0mo) (by e0mo) _) (by e0mo) (by e0mo) (by e0mo) (by e0mo)
        (by e0mo) _
  · intro g1 ν1 hI1
    have hWJ : ((c.numJ : ℤ) + 1) ≤ W := by have := hH.wJ; push_cast at this; omega
    refine sr2lake0m_mono (sr2lake0m_loop (Sr2lake0mIi c ν v) 360 c.numJ (by e0mo)
      (by e0mo) hI1.2.2.2.2.numJ hWJ ?_ ?_) le_rfl ?_
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hI1
      refine ⟨h1, ?_, ?_, ?_, ?_⟩
      · e0mev; exact h2
      · e0mev; exact h3
      · e0mev; exact h4
      · exact sr2lake0m_fx_upd h5 (by e0mo) (by e0mo) (by e0mo) (by e0mo)
          (by e0mo) _
    · intro j hj g2 ν2 hI2 hcj
      exact sr2lake0m_in_spec hH hR hv hj hI2 hcj
    · rintro g2 ν2 ⟨h1, h2, -, -, h5⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [h1]; congr 1; funext i; rw [sr2lake0m_acc_row]
      · e0mev; rw [h2, sr2lake0m_tot_row]
      · exact sr2lake0m_fx_upd h5 (by e0mo) (by e0mo) (by e0mo) (by e0mo)
          (by e0mo) _

set_option maxHeartbeats 2000000 in
theorem sr2lake0m_fin_spec (hH : Sr2lake0mH c W S) {g ν : ℕ → ℤ} (hfx : Sr2lake0mFx c g)
    {T : ℕ} (hT : g 40 = T) (hTS : T ≤ S) :
    Sr2lake0mSq W S c.PB 46 sr2lake0mFin g ν 60 fun _ ν' =>
      ν' = Function.update ν (c.MT + c.M) (max 1 T : ℕ) := by
  have hmt := hH.mt; have hsp := hH.sp; have hsw := hH.sw
  unfold Sr2lake0mC.LTB at hsp
  have hSW : ∀ n : ℕ, n ≤ S → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hsw
  unfold sr2lake0mFin
  simp only [seqL]
  refine sr2lake0m_insT (by decide) (by
    e0mev; rw [hfx.mt, hfx.M, abs_of_nonneg (by positivity)]
    exact_mod_cast hSW (c.MT + c.M) (by omega)) (by e0mev <;> omega) ?_
  refine sr2lake0m_seqT (t₁ := 12 + 15) (t₂ := 0) (sr2lake0m_ite (by e0mo) (by e0mo)
    (fun hlt => ?_) (fun hlt => ?_)) (fun g' ν' h => sr2lake0m_skipT h) (by omega)
  · refine sr2lake0m_st (x := c.MT + c.M) (by e0mo) (by e0mo)
      (by e0mev; rw [hfx.mt, hfx.M]; e0mcast) (by omega) (Or.inl (by omega)) ?_
    simp only [Sr2lkriIns.o, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff] at hlt ⊢
    rw [hT, hfx.one] at hlt
    rw [hfx.one]
    congr 1
    have : T = 0 := by omega
    subst this; simp
  · refine sr2lake0m_st (x := c.MT + c.M) (by e0mo) (by e0mo)
      (by e0mev; rw [hfx.mt, hfx.M]; e0mcast) (by omega) (Or.inl (by omega)) ?_
    simp only [Sr2lkriIns.o, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff] at hlt ⊢
    rw [hT, hfx.one] at hlt
    rw [hT]
    congr 1
    have : 1 ≤ T := by omega
    rw [max_eq_right this]

end Pass

/-! ## 7. The whole program -/

/-- **The block program.** -/
def sr2lake0mProg : Sr2lnkreiP :=
  seqL [sr2lake0mPro, sr2lake0mZero, sr2lake0mFS, sr2lake0mFT, sr2lake0mMain, sr2lake0mFin]

theorem sr2lake0m_prog_wf : sr2lake0mProg.Wf 46 := by
  simp [sr2lake0mProg, sr2lake0mPro, sr2lake0mZero, sr2lake0mFS, sr2lake0mFT, sr2lake0mMain,
    sr2lake0mFin, sr2lake0mIn, sr2lake0mFill, sr2lake0mCap, sr2lake0mFillB, Sr2lnkreiP.Wf, seqL,
    Sr2lkriIns.offs, Sr2lnkreiP.wr, Sr2lkriIns.o]

/-- Its time. -/
def sr2lake0mT (c : Sr2lake0mC) : ℕ :=
  500 + ((30 + c.M * (40 + 30)) + ((140 * (c.xS + c.nP + 1) + 80) +
    ((140 * (c.xT + c.numR + 1) + 80) +
      (((30 + c.numR * ((40 + (30 + c.numJ * (360 + 30))) + 30)) + 20) + (60 + 0)))))

theorem sr2lake0m_T_le (c : Sr2lake0mC) :
    sr2lake0mT c ≤ 1000 * (c.M + c.xS + c.xT + c.nP + c.numR + c.numR * c.numJ + 2) := by
  unfold sr2lake0mT
  have : c.numR * ((40 + (30 + c.numJ * (360 + 30))) + 30) = 100 * c.numR + 390 * (c.numR * c.numJ) := by
    ring
  rw [this]; ring_nf; omega

section Whole

variable {W : ℤ} {S : ℕ} {c : Sr2lake0mC}

set_option maxHeartbeats 4000000 in
/-- **The program specification.** -/
theorem sr2lake0m_prog_spec (hH : Sr2lake0mH c W S) {g ν : ℕ → ℤ} (hM : Sr2lake0mM c ν)
    (h1 : g 1 = c.numR) (h3 : g 3 = c.numJ) (h9 : g 9 = c.LOFF)
    (h11 : g 11 = c.nP) (h12 : g 12 = c.POOL) (h14 : g 14 = c.LAY) (h15 : g 15 = c.MT)
    (h16 : g 16 = c.PB) :
    Sr2lake0mSq W S c.PB 46 sr2lake0mProg g ν (sr2lake0mT c) fun _ ν' =>
      (∀ i < c.M, ν' (c.MT + i) = c.acc c.numR 0 i) ∧
        ν' (c.MT + c.M) = (max 1 (c.tot c.numR 0) : ℕ) ∧ ∀ x < c.MT, ν' x = ν x := by
  have hmt := hH.mt; have hsp := hH.sp
  unfold Sr2lake0mC.LTB at hsp
  unfold sr2lake0mProg sr2lake0mT
  simp only [seqL]
  refine sr2lake0m_seq (sr2lake0m_pro_spec hH hM h1 h3 h9 h11 h12 h14 h15 h16)
    fun g1 ν1 ⟨e1, hf1⟩ => ?_
  subst ν1
  refine sr2lake0m_seq (sr2lake0m_zero_spec hH hf1) fun g2 ν2 ⟨e2, hf2⟩ => ?_
  subst ν2
  refine sr2lake0m_seq (sr2lake0m_fs_spec hH hf2) fun g3 ν3 ⟨e3, hf3⟩ => ?_
  subst ν3
  refine sr2lake0m_seq (sr2lake0m_ft_spec hH hf3) fun g4 ν4 ⟨e4, hf4⟩ => ?_
  subst ν4
  set ν4 := sr2lnkreqFill (sr2lnkreqFill (sr2lnkreqFill ν c.MT c.M fun _ => 0) c.LSB c.nP
    fun a => (c.lS a : ℤ)) c.LTB c.numR fun v => (c.lT v : ℤ) with hν4
  have hout : ∀ x < c.MT, ν4 x = ν x := fun x hx => by
    rw [hν4, sr2lnkreq_fill_out (Or.inl (by unfold Sr2lake0mC.LTB; omega)),
      sr2lnkreq_fill_out (Or.inl (by unfold Sr2lake0mC.LSB; omega)),
      sr2lnkreq_fill_out (Or.inl hx)]
  have hR : Sr2lake0mRd c ν4 :=
    { inp := sr2lake0m_M_of hM hH hout
      ls := fun a ha => by
        rw [hν4, sr2lnkreq_fill_out (Or.inl (by unfold Sr2lake0mC.LTB Sr2lake0mC.LSB; omega)),
          sr2lnkreq_fill_in ha]
      lt := fun v hv => by rw [hν4, sr2lnkreq_fill_in hv] }
  have hz : ∀ i < c.M, ν4 (c.MT + i) = 0 := fun i hi => by
    rw [hν4, sr2lnkreq_fill_out (Or.inl (by unfold Sr2lake0mC.LTB; omega)),
      sr2lnkreq_fill_out (Or.inl (by unfold Sr2lake0mC.LSB; omega)), sr2lnkreq_fill_in hi]
  refine sr2lake0m_seq (sr2lake0m_main_spec hH hf4 hR hz) fun g5 ν5 ⟨e5, h40, hf5⟩ => ?_
  subst ν5
  have htS := sr2lake0m_tot_le hH (v := c.numR) (j := 0) (Or.inr ⟨rfl, rfl⟩)
  refine sr2lake0m_seq (sr2lake0m_fin_spec hH hf5 h40 htS) fun g6 ν6 e6 => sr2lake0m_skip ?_
  subst ν6
  refine ⟨fun i hi => ?_, ?_, fun x hx => ?_⟩
  · rw [Function.update_of_ne (by omega), sr2lnkreq_fill_in hi]
  · rw [Function.update_self]
  · rw [Function.update_of_ne (by omega), sr2lnkreq_fill_out (Or.inl hx), hout x hx]

end Whole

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
# W16(a) affine kind RAM, REL: a calculus with syntactic time (`ModSr2LayAffineKindRamRelG`)

Prefix `sr2lake5`. A variant of the calculus `Sr2lnkrexG` (ModSr2LayNestedKindRamPeExG) in which
the time bound is **syntactic**: `sr2lake5TB L e`, where `L` bounds every loop count, every
`pow2` exponent, every `log2` of a `log2` argument and every quotient of a `div`.
`Sr2lake5G L … e env v` says: value `v`, safe, and time at most `sr2lake5TB L e`. So the rules
carry no time arguments, only the side conditions `m ≤ L`.

`sr2lake5_TB_le`: `TB L e ≤ Nd e · (100 + 30 L) · (L + 1)^(Dp e)`, with `Nd` (nodes plus table
lengths) and `Dp` (loop depth) syntactic.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 0. Long division (own copy, after ModSr2LayNestedKindRamPeExM) -/

theorem sr2lake5_vat {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {k y t : ℕ}
    (hk : k < env.length) (hy : env.getD k 0 = y) (h : (y : ℤ) ≤ W) (ht : 15 ≤ t := by omega) :
    Sr2lnkrexG W S PB D ν (.v k) env y t := by
  subst hy; exact (Sr2lnkrexG.v hk h).mono ht

theorem sr2lake5_getD_app (env xs : List ℕ) (k : ℕ) :
    (env ++ xs).getD (env.length + k) 0 = xs.getD k 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega

theorem sr2lake5_ldiv_step (x y k : ℕ) (hy : 0 < y) :
    2 * (x / (y * 2 ^ (k + 1))) +
      (if x < (2 * (x / (y * 2 ^ (k + 1))) + 1) * y * 2 ^ k then 0 else 1) = x / (y * 2 ^ k) := by
  set m := y * 2 ^ k with hm
  have hm0 : 0 < m := by positivity
  have e1 : y * 2 ^ (k + 1) = m * 2 := by rw [hm, pow_succ]; ring
  rw [e1, ← Nat.div_div_eq_div_mul]
  set u := x / m with hu
  have e2 : (2 * (u / 2) + 1) * y * 2 ^ k = (2 * (u / 2) + 1) * m := by rw [hm]; ring
  rw [e2]
  have hd := Nat.div_add_mod u 2
  have hlt : x < (2 * (u / 2) + 1) * m ↔ u < 2 * (u / 2) + 1 := by
    rw [hu, ← not_le, ← not_le, Nat.le_div_iff_mul_le hm0]
  by_cases h : x < (2 * (u / 2) + 1) * m
  · rw [if_pos h]; have := hlt.1 h; omega
  · rw [if_neg h]; have := mt hlt.2 h; omega

/-- The quotient after `j` rounds of long division with `L` bits. -/
def sr2lake5Q (x y L j : ℕ) : ℕ := x / (y * 2 ^ (L - j))

/-- **Long division** `a / b` (`b` written at length `ℓ + 1`). -/
def sr2lake5Ldiv (ℓ : ℕ) (a b : Sr2lnkrexE) : Sr2lnkrexE :=
  lett a (lett b (lett (sub (add (Sr2lnkrexE.log2 (v ℓ)) (c 2)) (Sr2lnkrexE.log2 (v (ℓ + 1))))
    (red .fold (v (ℓ + 2)) (c 0)
    (add (mul (c 2) (v (ℓ + 4)))
      (Sr2lnkrexE.lt (v ℓ) (mul (mul (add (mul (c 2) (v (ℓ + 4))) (c 1)) (v (ℓ + 1)))
          (pow2 (sub (sub (v (ℓ + 2)) (v (ℓ + 3))) (c 1))))
        (c 0) (c 1))))))

/-- The time bound of long division (after the arguments). -/
def sr2lake5LdT (x y : ℕ) : ℕ :=
  400 + srLog2Steps x + srLog2Steps y + (Nat.log2 x + 2) * (30 * Nat.log2 x + 700)

section LdivCore

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

open Sr2lnkrexG in

set_option maxHeartbeats 2000000 in
theorem sr2lake5_ldiv0 {a b : Sr2lnkrexE} {x y ta tb : ℕ} (hℓ : env.length = ℓ)
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hb : Sr2lnkrexG W S PB D ν b (env ++ [x]) y tb)
    (hy : 1 ≤ y) (hW : ((16 * (x + y + 2) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lake5Ldiv ℓ a b) env (x / y) (ta + tb + sr2lake5LdT x y) := by
  subst hℓ
  set ℓ := env.length with hℓ
  set L := Nat.log2 x + 2 - Nat.log2 y with hL
  have hWn : ∀ n : ℕ, n ≤ 16 * (x + y + 2) → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have hx1 : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
  have hy1 : y < 2 ^ (Nat.log2 y + 1) := Nat.lt_log2_self
  have hy0 : 2 ^ Nat.log2 y ≤ y := Nat.log2_self_le (by omega)
  have hx0 : 2 ^ Nat.log2 x ≤ x + 1 := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · rw [h0]; simp
    · have := Nat.log2_self_le (n := x) (by omega); omega
  have hxL : x < y * 2 ^ L := by
    by_cases hb : Nat.log2 y ≤ Nat.log2 x + 2
    · have e : 2 ^ Nat.log2 y * 2 ^ L = 2 ^ (Nat.log2 x + 2) := by
        rw [← pow_add, hL]; congr 1; omega
      have : 2 ^ (Nat.log2 x + 1) ≤ 2 ^ (Nat.log2 x + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ Nat.log2 y * 2 ^ L ≤ y * 2 ^ L := Nat.mul_le_mul_right _ hy0
      omega
    · have hL0 : L = 0 := by rw [hL]; omega
      have : 2 ^ (Nat.log2 x + 1) ≤ 2 ^ Nat.log2 y := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hL0]; simp; omega
  have hyL : y * 2 ^ L ≤ 8 * x + 8 + y := by
    by_cases hb : Nat.log2 y ≤ Nat.log2 x + 2
    · have e : 2 ^ (Nat.log2 y + 1) * 2 ^ L = 8 * 2 ^ Nat.log2 x := by
        rw [← pow_add, hL, show Nat.log2 y + 1 + (Nat.log2 x + 2 - Nat.log2 y) = Nat.log2 x + 3 by
          omega, pow_add]; ring
      have : y * 2 ^ L ≤ 2 ^ (Nat.log2 y + 1) * 2 ^ L := Nat.mul_le_mul_right _ hy1.le
      omega
    · have hL0 : L = 0 := by rw [hL]; omega
      rw [hL0]; simp
  have h2L : 2 ^ L ≤ y * 2 ^ L := Nat.le_mul_of_pos_left _ hy
  have hLx : L ≤ 8 * x + 8 + y := by
    have : L < 2 ^ L := Nat.lt_two_pow_self
    omega
  have hLl : L ≤ Nat.log2 x + 2 := by rw [hL]; omega
  set env3 := ((env ++ [x]) ++ [y]) ++ [L] with he3
  have e3 : env3 = env ++ [x, y, L] := by simp [he3]
  have hl3 : env3.length = ℓ + 3 := by simp [e3, hℓ]
  -- the log2 head
  have v0 : Sr2lnkrexG W S PB D ν (.v ℓ) ((env ++ [x]) ++ [y]) x 15 :=
    sr2lake5_vat (by simp [hℓ]) (by simp [hℓ]) (hWn x (by nlinarith))
  have v1 : Sr2lnkrexG W S PB D ν (.v (ℓ + 1)) ((env ++ [x]) ++ [y]) y 15 :=
    sr2lake5_vat (by simp [hℓ]) (by simp [hℓ]) (hWn y (by omega))
  have hLg : Sr2lnkrexG W S PB D ν (.sub (.add (.log2 (.v ℓ)) (.c 2)) (.log2 (.v (ℓ + 1))))
      ((env ++ [x]) ++ [y]) L
      (15 + 30 + srLog2Steps x + 10 + 20 + (15 + 30 + srLog2Steps y) + 27) := by
    refine sub (add (log2 v0 ?_) (c (by exact_mod_cast hWn 2 (by omega))) (hWn _ ?_)) (log2 v1 ?_)
    · have := hWn (2 * x + 2) (by omega)
      push_cast at this ⊢; linarith
    · have : Nat.log2 x < x + 1 := by
        have := Nat.lt_two_pow_self (n := Nat.log2 x); omega
      omega
    · have := hWn (2 * y + 2) (by omega)
      push_cast at this ⊢; linarith
  -- the fold
  set It : ℕ → ℕ := sr2lake5Q x y L with hIt
  have hIt0 : It 0 = 0 := by
    simp only [hIt, sr2lake5Q, Nat.sub_zero]
    exact Nat.div_eq_of_lt hxL
  have hItL : It L = x / y := by simp [hIt, sr2lake5Q]
  have hItle : ∀ j, It j ≤ x := fun j => Nat.div_le_self _ _
  have hItm : ∀ j, It j * (y * 2 ^ (L - j)) ≤ x := fun j => Nat.div_mul_le_self _ _
  have hfold : Sr2lnkrexG W S PB D ν (.red .fold (.v (ℓ + 2)) (.c 0)
      (.add (.mul (.c 2) (.v (ℓ + 4)))
        (.lt (.v ℓ) (.mul (.mul (.add (.mul (.c 2) (.v (ℓ + 4))) (.c 1)) (.v (ℓ + 1)))
            (.pow2 (.sub (.sub (.v (ℓ + 2)) (.v (ℓ + 3))) (.c 1))))
          (.c 0) (.c 1)))) env3 (It L)
      (10 + 15 + 30 + L * ((30 * L + 520) + 50)) := by
    have hz : Sr2lnkrexG W S PB D ν (.c 0) env3 0 10 := c (by exact_mod_cast hWn 0 (by omega))
    have hg2 : env3.getD (ℓ + 2) 0 = L := by
      rw [e3, hℓ, sr2lake5_getD_app]; simp
    have hn : Sr2lnkrexG W S PB D ν (.v (ℓ + 2)) env3 L 15 :=
      sr2lake5_vat (by rw [hl3]; omega) hg2 (hWn L (by nlinarith))
    refine red It hz hn (by exact_mod_cast hWn (L + 1) (by nlinarith)) hIt0 fun j hj => ?_
    set a := It j with ha
    have hstep := sr2lake5_ldiv_step x y (L - j - 1) hy
    rw [show L - j - 1 + 1 = L - j by omega] at hstep
    have hIt1 : It (j + 1) = 2 * a + (if x < (2 * a + 1) * y * 2 ^ (L - j - 1) then 0 else 1) := by
      rw [ha]; simp only [hIt, sr2lake5Q]; rw [hstep, show L - (j + 1) = L - j - 1 by omega]
    set envb := sr2lnkrexBE .fold env3 j a with hb'
    have eb : envb = env ++ [x, y, L, j, a] := by simp [hb', sr2lnkrexBE, e3]
    have hlb : envb.length = ℓ + 5 := by simp [eb, hℓ]
    have gv : ∀ k (val : ℕ), k < 5 → [x, y, L, j, a].getD k 0 = val → (val : ℤ) ≤ W →
        Sr2lnkrexG W S PB D ν (.v (ℓ + k)) envb val 15 := fun k val hk hv hW' =>
      sr2lake5_vat (by rw [hlb]; omega) (by rw [eb, hℓ, sr2lake5_getD_app]; exact hv) hW'
    have hm : (2 * a + 1) * y * 2 ^ (L - j - 1) ≤ x + y * 2 ^ L := by
      have h1 := hItm j
      have h2 : 2 ^ (L - j) = 2 * 2 ^ (L - j - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h3 : 2 ^ (L - j - 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [h2] at h1
      nlinarith
    have hpe : 2 ^ (L - j - 1) ≤ 8 * x + 8 + y :=
      ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans h2L).trans hyL
    have hpe1 : 1 ≤ 2 ^ (L - j - 1) := Nat.one_le_two_pow
    have hm1 : (2 * a + 1) * y ≤ (2 * a + 1) * y * 2 ^ (L - j - 1) := Nat.le_mul_of_pos_right _ hpe1
    have va := gv 4 a (by norm_num) rfl (hWn a (by nlinarith [hItle j]))
    have hxa : 2 * a ≤ 2 * x := by have := hItle j; omega
    have t2a := mul (c (by exact_mod_cast hWn 2 (by nlinarith))) va (hWn (2 * a) (by nlinarith))
    have t2a1 := add t2a (c (by exact_mod_cast hWn 1 (by nlinarith))) (hWn (2 * a + 1) (by nlinarith))
    have ty := gv 1 y (by norm_num) rfl (hWn y (by nlinarith))
    have tmy := mul t2a1 ty (hWn _ (by nlinarith))
    have tL := gv 2 L (by norm_num) rfl (hWn L (by nlinarith))
    have tj := gv 3 j (by norm_num) rfl (hWn j (by nlinarith))
    have te := sub (sub tL tj) (c (by exact_mod_cast hWn 1 (by nlinarith)))
    have tp := pow2 te (hWn _ (by
      have : L - j - 1 ≤ 8 * x + 8 + y := by omega
      nlinarith))
    have tprod := mul tmy tp (hWn _ (by nlinarith))
    have tx := gv 0 x (by norm_num) rfl (hWn x (by nlinarith))
    have tlt := lt tx tprod (fun _ => c (by exact_mod_cast hWn 0 (by omega)))
      (fun _ => c (by exact_mod_cast hWn 1 (by nlinarith)))
    have hbit : (if x < (2 * a + 1) * y * 2 ^ (L - j - 1) then 0 else 1) ≤ 1 := by split_ifs <;> omega
    refine ⟨_, (add t2a tlt (hWn _ (by nlinarith))).mono ?_, ?_, ?_⟩
    · have : 30 * (L - j - 1) ≤ 30 * L := by omega
      simp only [max_self]; omega
    · simp only [sr2lnkrexCmb]; rw [hIt1]
    · rw [hIt1]; exact hWn _ (by nlinarith)
  have hall := lett ha (lett hb (lett hLg hfold))
  rw [hItL] at hall
  refine hall.mono ?_
  have e : L * ((30 * L + 520) + 50) ≤ (Nat.log2 x + 2) * (30 * Nat.log2 x + 700) :=
    Nat.mul_le_mul hLl (by omega)
  unfold sr2lake5LdT
  omega

end LdivCore

/-! ## 1. Syntactic time, size and depth -/

/-- The syntactic time bound. -/
def sr2lake5TB (L : ℕ) : Sr2lnkrexE → ℕ
  | .c _ => 10
  | .v _ => 15
  | .add a b | .mul a b => sr2lake5TB L a + sr2lake5TB L b + 20
  | .sub a b => sr2lake5TB L a + sr2lake5TB L b + 27
  | .div a b => sr2lake5TB L a + sr2lake5TB L b + 25 + (30 * L + 35)
  | .pow2 a => sr2lake5TB L a + 50 + 30 * L
  | .log2 a => sr2lake5TB L a + 30 + (30 * L + 35)
  | .tab l a => sr2lake5TB L a + 15 * (l.length + 1)
  | .ld a => sr2lake5TB L a + 15
  | .lt a b x y | .eq a b x y => sr2lake5TB L a + sr2lake5TB L b + 12 +
      max (sr2lake5TB L x) (sr2lake5TB L y)
  | .red _ n z b => sr2lake5TB L z + sr2lake5TB L n + 30 + L * (sr2lake5TB L b + 50)
  | .lett a b => sr2lake5TB L a + sr2lake5TB L b + 15

/-- Nodes plus table lengths. -/
def sr2lake5Nd : Sr2lnkrexE → ℕ
  | .c _ | .v _ => 1
  | .add a b | .mul a b | .sub a b | .div a b | .lett a b => sr2lake5Nd a + sr2lake5Nd b + 1
  | .pow2 a | .log2 a | .ld a => sr2lake5Nd a + 1
  | .tab l a => sr2lake5Nd a + l.length + 1
  | .lt a b x y | .eq a b x y => sr2lake5Nd a + sr2lake5Nd b + sr2lake5Nd x + sr2lake5Nd y + 1
  | .red _ n z b => sr2lake5Nd z + sr2lake5Nd n + sr2lake5Nd b + 2

/-- Loop depth. -/
def sr2lake5Dp : Sr2lnkrexE → ℕ
  | .c _ | .v _ => 0
  | .add a b | .mul a b | .sub a b | .div a b | .lett a b => max (sr2lake5Dp a) (sr2lake5Dp b)
  | .pow2 a | .log2 a | .ld a | .tab _ a => sr2lake5Dp a
  | .lt a b x y | .eq a b x y =>
    max (max (sr2lake5Dp a) (sr2lake5Dp b)) (max (sr2lake5Dp x) (sr2lake5Dp y))
  | .red _ n z b => max (max (sr2lake5Dp z) (sr2lake5Dp n)) (sr2lake5Dp b + 1)

theorem sr2lake5_pw_mono (L : ℕ) {a b : ℕ} (h : a ≤ b) : (L + 1) ^ a ≤ (L + 1) ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem sr2lake5_pw_pos (L a : ℕ) : 1 ≤ (L + 1) ^ a := Nat.one_le_pow _ _ (by omega)

/-- Two parts under one power. -/
theorem sr2lake5_two {L Q A B na nb da db d c : ℕ} (hA : A ≤ na * Q * (L + 1) ^ da)
    (hB : B ≤ nb * Q * (L + 1) ^ db) (hda : da ≤ d) (hdb : db ≤ d) (hc : c ≤ Q) :
    A + B + c ≤ (na + nb + 1) * Q * (L + 1) ^ d := by
  have h1 := sr2lake5_pw_mono L hda
  have h2 := sr2lake5_pw_mono L hdb
  have h3 := sr2lake5_pw_pos L d
  have e1 : na * Q * (L + 1) ^ da ≤ na * Q * (L + 1) ^ d := Nat.mul_le_mul_left _ h1
  have e2 : nb * Q * (L + 1) ^ db ≤ nb * Q * (L + 1) ^ d := Nat.mul_le_mul_left _ h2
  have e3 : c ≤ Q * (L + 1) ^ d := le_trans hc (Nat.le_mul_of_pos_right _ (by omega))
  have : (na + nb + 1) * Q * (L + 1) ^ d =
      na * Q * (L + 1) ^ d + nb * Q * (L + 1) ^ d + Q * (L + 1) ^ d := by ring
  omega

theorem sr2lake5_TB_le (L : ℕ) : ∀ e : Sr2lnkrexE,
    sr2lake5TB L e ≤ sr2lake5Nd e * (100 + 30 * L) * (L + 1) ^ sr2lake5Dp e
  | .c _ => by simp [sr2lake5TB, sr2lake5Nd, sr2lake5Dp]; omega
  | .v _ => by simp [sr2lake5TB, sr2lake5Nd, sr2lake5Dp]; omega
  | .add a b | .mul a b => by
    simp only [sr2lake5TB, sr2lake5Nd, sr2lake5Dp]
    exact sr2lake5_two (sr2lake5_TB_le L a) (sr2lake5_TB_le L b) (le_max_left _ _)
      (le_max_right _ _) (by omega)
  | .sub a b => by
    simp only [sr2lake5TB, sr2lake5Nd, sr2lake5Dp]
    exact sr2lake5_two (sr2lake5_TB_le L a) (sr2lake5_TB_le L b) (le_max_left _ _)
      (le_max_right _ _) (by omega)
  | .div a b => by
    simp only [sr2lake5TB, sr2lake5Nd, sr2lake5Dp]
    have := sr2lake5_two (c := 25 + (30 * L + 35)) (sr2lake5_TB_le L a) (sr2lake5_TB_le L b)
      (le_max_left _ _) (le_max_right _ _) (by omega)
    omega
  | .lett a b => by
    simp only [sr2lake5TB, sr2lake5Nd, sr2lake5Dp]
    exact sr2lake5_two (sr2lake5_TB_le L a) (sr2lake5_TB_le L b) (le_max_left _ _)
      (le_max_right _ _) (by omega)
  | .pow2 a => by
    simp only [sr2lake5TB, sr2lake5Nd, sr2lake5Dp]
    have := sr2lake5_two (nb := 0) (B := 0) (db := 0) (c := 50 + 30 * L) (sr2lake5_TB_le L a)
      (by simp) le_rfl (Nat.zero_le _) (by omega)
    simp at this; omega
  | .log2 a => by
    simp only [sr2lake5TB, sr2lake5Nd, sr2lake5Dp]
    have := sr2lake5_two (nb := 0) (B := 0) (db := 0) (c := 30 + (30 * L + 35))
      (sr2lake5_TB_le L a) (by simp) le_rfl (Nat.zero_le _) (by omega)
    simp at this; omega
  | .ld a => by
    simp only [sr2lake5TB, sr2lake5Nd, sr2lake5Dp]
    have := sr2lake5_two (nb := 0) (B := 0) (db := 0) (c := 15) (sr2lake5_TB_le L a)
      (by simp) le_rfl (Nat.zero_le _) (by omega)
    simpa using this
  | .tab l a => by
    simp only [sr2lake5TB, sr2lake5Nd, sr2lake5Dp]
    have h := sr2lake5_TB_le L a
    have h3 := sr2lake5_pw_pos L (sr2lake5Dp a)
    have : 15 * (l.length + 1) ≤ (l.length + 1) * (100 + 30 * L) * (L + 1) ^ sr2lake5Dp a := by
      have : 15 * (l.length + 1) ≤ (l.length + 1) * (100 + 30 * L) := by nlinarith
      exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
    have e : (sr2lake5Nd a + l.length + 1) * (100 + 30 * L) * (L + 1) ^ sr2lake5Dp a =
      sr2lake5Nd a * (100 + 30 * L) * (L + 1) ^ sr2lake5Dp a +
        (l.length + 1) * (100 + 30 * L) * (L + 1) ^ sr2lake5Dp a := by ring
    omega
  | .lt a b x y | .eq a b x y => by
    simp only [sr2lake5TB, sr2lake5Nd, sr2lake5Dp]
    set d := max (max (sr2lake5Dp a) (sr2lake5Dp b)) (max (sr2lake5Dp x) (sr2lake5Dp y))
    have h1 := sr2lake5_two (c := 12) (sr2lake5_TB_le L a) (sr2lake5_TB_le L b)
      (d := d) (by omega) (by omega) (by omega)
    have hx := sr2lake5_TB_le L x
    have hy := sr2lake5_TB_le L y
    have ex : sr2lake5Nd x * (100 + 30 * L) * (L + 1) ^ sr2lake5Dp x ≤
        sr2lake5Nd x * (100 + 30 * L) * (L + 1) ^ d :=
      Nat.mul_le_mul_left _ (sr2lake5_pw_mono L (by omega))
    have ey : sr2lake5Nd y * (100 + 30 * L) * (L + 1) ^ sr2lake5Dp y ≤
        sr2lake5Nd y * (100 + 30 * L) * (L + 1) ^ d :=
      Nat.mul_le_mul_left _ (sr2lake5_pw_mono L (by omega))
    have e : (sr2lake5Nd a + sr2lake5Nd b + sr2lake5Nd x + sr2lake5Nd y + 1) * (100 + 30 * L) *
        (L + 1) ^ d = (sr2lake5Nd a + sr2lake5Nd b + 1) * (100 + 30 * L) * (L + 1) ^ d +
          sr2lake5Nd x * (100 + 30 * L) * (L + 1) ^ d +
            sr2lake5Nd y * (100 + 30 * L) * (L + 1) ^ d := by ring
    have := max_le_add_of_nonneg (a := sr2lake5TB L x) (b := sr2lake5TB L y) (Nat.zero_le _)
      (Nat.zero_le _)
    omega
  | .red _ n z b => by
    simp only [sr2lake5TB, sr2lake5Nd, sr2lake5Dp]
    set d := max (max (sr2lake5Dp z) (sr2lake5Dp n)) (sr2lake5Dp b + 1)
    have h1 := sr2lake5_two (c := 30) (sr2lake5_TB_le L z) (sr2lake5_TB_le L n)
      (d := d) (by omega) (by omega) (by omega)
    have hb := sr2lake5_TB_le L b
    set Q := 100 + 30 * L
    set Pb := (L + 1) ^ sr2lake5Dp b
    have hP : (L + 1) * Pb ≤ (L + 1) ^ d := by
      rw [show (L + 1) * Pb = (L + 1) ^ (sr2lake5Dp b + 1) by rw [pow_succ]; ring]
      exact sr2lake5_pw_mono L (by omega)
    have hPb := sr2lake5_pw_pos L (sr2lake5Dp b)
    have e2 : L * (sr2lake5TB L b + 50) ≤ (sr2lake5Nd b + 1) * Q * (L + 1) ^ d := by
      calc L * (sr2lake5TB L b + 50) ≤ (L + 1) * (sr2lake5Nd b * Q * Pb + Q * Pb) := by
            have : 50 ≤ Q * Pb := le_trans (by omega) (Nat.le_mul_of_pos_right _ hPb)
            exact Nat.mul_le_mul (by omega) (by omega)
        _ = (sr2lake5Nd b + 1) * Q * ((L + 1) * Pb) := by ring
        _ ≤ (sr2lake5Nd b + 1) * Q * (L + 1) ^ d := Nat.mul_le_mul_left _ hP
    have e : (sr2lake5Nd z + sr2lake5Nd n + sr2lake5Nd b + 2) * Q * (L + 1) ^ d =
        (sr2lake5Nd z + sr2lake5Nd n + 1) * Q * (L + 1) ^ d +
          (sr2lake5Nd b + 1) * Q * (L + 1) ^ d := by ring
    omega

/-! ## 2. The calculus -/

/-- **Value `v`, safe, time at most `TB L e`.** -/
def Sr2lake5G (L : ℕ) (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (e : Sr2lnkrexE) (env : List ℕ) (v : ℕ) :
    Prop :=
  Sr2lnkrexG W S PB D ν e env v (sr2lake5TB L e)

namespace Sr2lake5G

variable {L : ℕ} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}


theorem c {n : ℕ} (h : (n : ℤ) ≤ W) : Sr2lake5G L W S PB D ν (.c n) env n := Sr2lnkrexG.c h

theorem vat {k y : ℕ} (hk : k < env.length) (hy : env.getD k 0 = y) (h : (y : ℤ) ≤ W) :
    Sr2lake5G L W S PB D ν (.v k) env y := sr2lake5_vat hk hy h le_rfl

theorem add {a b : Sr2lnkrexE} {x y : ℕ} (ha : Sr2lake5G L W S PB D ν a env x)
    (hb : Sr2lake5G L W S PB D ν b env y) (h : ((x + y : ℕ) : ℤ) ≤ W) :
    Sr2lake5G L W S PB D ν (.add a b) env (x + y) := Sr2lnkrexG.add ha hb h

theorem mul {a b : Sr2lnkrexE} {x y : ℕ} (ha : Sr2lake5G L W S PB D ν a env x)
    (hb : Sr2lake5G L W S PB D ν b env y) (h : ((x * y : ℕ) : ℤ) ≤ W) :
    Sr2lake5G L W S PB D ν (.mul a b) env (x * y) := Sr2lnkrexG.mul ha hb h

theorem sub {a b : Sr2lnkrexE} {x y : ℕ} (ha : Sr2lake5G L W S PB D ν a env x)
    (hb : Sr2lake5G L W S PB D ν b env y) : Sr2lake5G L W S PB D ν (.sub a b) env (x - y) :=
  Sr2lnkrexG.sub ha hb

theorem pow2 {a : Sr2lnkrexE} {x : ℕ} (ha : Sr2lake5G L W S PB D ν a env x) (hx : x ≤ L)
    (h : ((2 ^ x + x + 1 : ℕ) : ℤ) ≤ W) : Sr2lake5G L W S PB D ν (.pow2 a) env (2 ^ x) :=
  (Sr2lnkrexG.pow2 ha h).mono (by simp only [sr2lake5TB]; omega)

theorem tab {l : List ℕ} {a : Sr2lnkrexE} {x : ℕ} (ha : Sr2lake5G L W S PB D ν a env x)
    (hl : ∀ y ∈ l, (y : ℤ) ≤ W) (hlen : (l.length : ℤ) ≤ W) :
    Sr2lake5G L W S PB D ν (.tab l a) env (l.getD x 0) := Sr2lnkrexG.tab ha hl hlen

theorem ldv {a : Sr2lnkrexE} {x y : ℕ} (ha : Sr2lake5G L W S PB D ν a env x) (hS : x < S)
    (hout : x < PB ∨ PB + D ≤ x) (hy : ν x = y) (hW : (y : ℤ) ≤ W) :
    Sr2lake5G L W S PB D ν (.ld a) env y := Sr2lnkrexG.ldv ha hS hout hy hW

theorem lt {a b p q : Sr2lnkrexE} {x y vp vq : ℕ}
    (ha : Sr2lake5G L W S PB D ν a env x) (hb : Sr2lake5G L W S PB D ν b env y)
    (hp : x < y → Sr2lake5G L W S PB D ν p env vp)
    (hq : ¬ x < y → Sr2lake5G L W S PB D ν q env vq) :
    Sr2lake5G L W S PB D ν (.lt a b p q) env (if x < y then vp else vq) :=
  Sr2lnkrexG.lt ha hb hp hq

theorem eq {a b p q : Sr2lnkrexE} {x y vp vq : ℕ}
    (ha : Sr2lake5G L W S PB D ν a env x) (hb : Sr2lake5G L W S PB D ν b env y)
    (hp : x = y → Sr2lake5G L W S PB D ν p env vp)
    (hq : ¬ x = y → Sr2lake5G L W S PB D ν q env vq) :
    Sr2lake5G L W S PB D ν (.eq a b p q) env (if x = y then vp else vq) :=
  Sr2lnkrexG.eq ha hb hp hq

theorem lett {a b : Sr2lnkrexE} {x y : ℕ} (ha : Sr2lake5G L W S PB D ν a env x)
    (hb : Sr2lake5G L W S PB D ν b (env ++ [x]) y) :
    Sr2lake5G L W S PB D ν (.lett a b) env y := Sr2lnkrexG.lett ha hb

theorem sum {n b : Sr2lnkrexE} {m : ℕ} (f : ℕ → ℕ)
    (hn : Sr2lake5G L W S PB D ν n env m) (hmL : m ≤ L) (hm : (m : ℤ) + 1 ≤ W)
    (hb : ∀ j < m, Sr2lake5G L W S PB D ν b (env ++ [j]) (f j))
    (hW : ((∑ j ∈ range m, f j : ℕ) : ℤ) ≤ W) :
    Sr2lake5G L W S PB D ν (.red .sum n (.c 0) b) env (∑ j ∈ range m, f j) :=
  (Sr2lnkrexG.sum f hn hm hb hW).mono (by
    simp only [sr2lake5TB]
    have := Nat.mul_le_mul_right (sr2lake5TB L b + 50) hmL
    omega)

theorem prod {n b : Sr2lnkrexE} {m : ℕ} (f : ℕ → ℕ)
    (hn : Sr2lake5G L W S PB D ν n env m) (hmL : m ≤ L) (hm : (m : ℤ) + 1 ≤ W)
    (hb : ∀ j < m, Sr2lake5G L W S PB D ν b (env ++ [j]) (f j))
    (hW : ∀ j ≤ m, ((∏ i ∈ range j, f i : ℕ) : ℤ) ≤ W) :
    Sr2lake5G L W S PB D ν (.red .prod n (.c 1) b) env (∏ j ∈ range m, f j) :=
  (Sr2lnkrexG.prod f hn hm hb hW).mono (by
    simp only [sr2lake5TB]
    have := Nat.mul_le_mul_right (sr2lake5TB L b + 50) hmL
    omega)


/-- A fold whose body is only needed at the actual accumulator values. -/
theorem foldI {n z b : Sr2lnkrexE} {m z0 : ℕ} (It : ℕ → ℕ)
    (hz : Sr2lake5G L W S PB D ν z env z0) (hn : Sr2lake5G L W S PB D ν n env m)
    (hmL : m ≤ L) (hm : (m : ℤ) + 1 ≤ W) (h0 : It 0 = z0)
    (hb : ∀ j < m, Sr2lake5G L W S PB D ν b (env ++ [j, It j]) (It (j + 1)))
    (hW : ∀ j < m, ((It (j + 1) : ℕ) : ℤ) ≤ W) :
    Sr2lake5G L W S PB D ν (.red .fold n z b) env (It m) :=
  (Sr2lnkrexG.red (k := .fold) It hz hn hm h0 fun j hj =>
    ⟨It (j + 1), hb j hj, by simp [sr2lnkrexCmb], hW j hj⟩).mono (by
    simp only [sr2lake5TB]
    have := Nat.mul_le_mul_right (sr2lake5TB L b + 50) hmL
    omega)

/-- **Long division** (`b` written at length `ℓ + 1`). -/
theorem ldiv {ℓ : ℕ} {a b : Sr2lnkrexE} {x y : ℕ} (hℓ : env.length = ℓ)
    (ha : Sr2lake5G L W S PB D ν a env x) (hb : Sr2lake5G L W S PB D ν b (env ++ [x]) y)
    (hy : 1 ≤ y) (hW : ((16 * (x + y + 2) : ℕ) : ℤ) ≤ W) (hLx : 2 * (Nat.log2 x + 2) ≤ L)
    (hLy : Nat.log2 y ≤ L) :
    Sr2lake5G L W S PB D ν (sr2lake5Ldiv ℓ a b) env (x / y) := by
  refine (sr2lake5_ldiv0 hℓ ha hb hy hW).mono ?_
  unfold sr2lake5Ldiv sr2lake5LdT
  simp only [sr2lake5TB, srLog2Steps, max_self]
  generalize sr2lake5TB L a = ta
  generalize sr2lake5TB L b = tb
  generalize Nat.log2 x = g at hLx ⊢
  generalize Nat.log2 y = h at hLy ⊢
  nlinarith

/-- `a % b` by long division (`a` at level `ℓ`, `b` at `ℓ + 1`). -/
theorem lmod {ℓ : ℕ} {a b : Sr2lnkrexE} {x y : ℕ} (hℓ : env.length = ℓ)
    (ha : Sr2lake5G L W S PB D ν a env x) (hb : Sr2lake5G L W S PB D ν b (env ++ [x]) y)
    (hy : 1 ≤ y) (hW : ((16 * (x + y + 2) : ℕ) : ℤ) ≤ W) (hLx : 2 * (Nat.log2 x + 2) ≤ L)
    (hLy : Nat.log2 y ≤ L) :
    Sr2lake5G L W S PB D ν (.lett a (.lett b (.sub (.v ℓ) (.mul (.v (ℓ + 1))
      (sr2lake5Ldiv (ℓ + 2) (.v ℓ) (.v (ℓ + 1))))))) env (x % y) := by
  subst hℓ
  have hWn : ∀ n : ℕ, n ≤ 16 * (x + y + 2) → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have e : ((env ++ [x]) ++ [y]) = env ++ [x, y] := by simp
  have v0 : Sr2lake5G L W S PB D ν (.v env.length) ((env ++ [x]) ++ [y]) x :=
    vat (by simp) (by rw [e, ← Nat.add_zero env.length, sr2lake5_getD_app]; simp)
      (hWn x (by omega))
  have v1 : Sr2lake5G L W S PB D ν (.v (env.length + 1)) ((env ++ [x]) ++ [y]) y :=
    vat (by simp) (by rw [e, sr2lake5_getD_app]; simp) (hWn y (by omega))
  have v1' : Sr2lake5G L W S PB D ν (.v (env.length + 1)) (((env ++ [x]) ++ [y]) ++ [x]) y :=
    vat (by simp) (by rw [List.getD_append _ _ _ _ (by simp), e, sr2lake5_getD_app]; simp)
      (hWn y (by omega))
  have hd := ldiv (ℓ := env.length + 2) (by simp) v0 v1' hy hW hLx hLy
  have hm := mul v1 hd (le_trans (by exact_mod_cast (show y * (x / y) ≤ x by
      rw [mul_comm]; exact Nat.div_mul_le_self x y)) (hWn x (by omega)))
  have hs := sub v0 hm
  rw [← Nat.mod_eq_sub_mul_div] at hs
  exact lett ha (lett hb hs)

end Sr2lake5G

end APSPResearch.Modular.SharedRows

end
end

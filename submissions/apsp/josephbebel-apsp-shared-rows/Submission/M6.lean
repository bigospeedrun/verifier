module

public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section

/-!
# `LinReal`: reflective commutative-ring normalisation over fields of characteristic zero

`ring1` (hence `ring`, `linarith`'s and `nlinarith`'s final certificate check, and
`linear_combination`) on an equation `a = b` in a field `α` with `CharZero α` (ℝ, ℚ, …) is proved by
one application of `LinReal.eq_of_check`:

* `a`, `b` are reified into `LinReal.E` (atoms are arbitrary terms, up to the same transparency as
  `ring1`); `E.eval ρ A` is definitionally `a`, with `ρ` the atom list;
* `check A B` normalises `A - B` into a sorted polynomial with `ℚ` coefficients (monomials are sorted
  multisets of atom indices; numerals, `⁻¹` and `/` of numerals give rational coefficients) and tests
  that it is zero; the kernel evaluates it (`Eq.refl true`).

The proof term is linear in the size of the reified sides, instead of `Mathlib.Tactic.Ring`'s
per-monomial normalisation chains (`Ring.Common.add_pf_add_lt`, `mul_add`, …).

Enabled per file with `set_option linreal true` (default off). On any failure (not an equation, no
`Field`/`CharZero` instance, a term that does not normalise, sides not equal) the stock `ring1` runs.
-/

namespace LinReal

/-- Reified `ℕ` expressions (casts into the field). -/
inductive NE where
  | atom (i : Nat)
  | lit (n : Nat)
  | add (a b : NE)
  | mul (a b : NE)
  | pow (a : NE) (k : Nat)
  deriving Inhabited, Repr

def NE.eval (ρN : List ℕ) : NE → ℕ
  | .atom i => ρN.getD i 0
  | .lit n => n
  | .add a b => a.eval ρN + b.eval ρN
  | .mul a b => a.eval ρN * b.eval ρN
  | .pow a k => a.eval ρN ^ k

/-- Reified field expressions. -/
inductive E where
  | ncast (n : NE)
  | atom (i : Nat)
  | zero
  | one
  | lit (n : Nat)
  | add (a b : E)
  | sub (a b : E)
  | neg (a : E)
  | mul (a b : E)
  | pow (a : E) (k : Nat)
  | inv (a : E)
  | div (a b : E)
  deriving Inhabited, Repr

section Eval
universe u
variable {α : Type u} [Field α]

def E.eval (ρ : List α) (ρN : List ℕ) : E → α
  | .atom i => ρ.getD i 0
  | .ncast n => ((n.eval ρN : ℕ) : α)
  | .zero => 0
  | .one => 1
  | .lit n => (n : α)
  | .add a b => a.eval ρ ρN + b.eval ρ ρN
  | .sub a b => a.eval ρ ρN - b.eval ρ ρN
  | .neg a => -a.eval ρ ρN
  | .mul a b => a.eval ρ ρN * b.eval ρ ρN
  | .pow a k => a.eval ρ ρN ^ k
  | .inv a => (a.eval ρ ρN)⁻¹
  | .div a b => a.eval ρ ρN / b.eval ρ ρN

end Eval

/-! ## Polynomials with rational coefficients -/

/-- a monomial: sorted multiset of atom codes (`4i` is atom `i`, `4i+2` the cast of the `ℕ`-atom
`i`, `+1` the inverse) -/
abbrev Mon := List Nat
/-- a polynomial: monomials (strictly increasing for `mcmp`) with nonzero coefficients -/
abbrev Poly := List (Mon × ℚ)

def minsert (i : Nat) : Mon → Mon
  | [] => [i]
  | j :: m => if Nat.ble i j then i :: j :: m else j :: minsert i m

def mmul : Mon → Mon → Mon
  | [], m => m
  | i :: m₁, m₂ => minsert i (mmul m₁ m₂)

def mcmp : Mon → Mon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if Nat.blt a b then .lt else if Nat.blt b a then .gt else mcmp as bs

def addTerm (m : Mon) (c : ℚ) : Poly → Poly
  | [] => if c = 0 then [] else [(m, c)]
  | (m', c') :: p =>
    match mcmp m m' with
    | .lt => if c = 0 then (m', c') :: p else (m, c) :: (m', c') :: p
    | .eq => if c + c' = 0 then p else (m', c + c') :: p
    | .gt => (m', c') :: addTerm m c p

def padd : Poly → Poly → Poly
  | [], q => q
  | (m, c) :: p, q => addTerm m c (padd p q)

def pneg : Poly → Poly
  | [] => []
  | (m, c) :: p => (m, -c) :: pneg p

/-- `c·m·q` -/
def pmulTerm (m : Mon) (c : ℚ) : Poly → Poly
  | [] => []
  | (m', c') :: q => addTerm (mmul m m') (c * c') (pmulTerm m c q)

def pmul : Poly → Poly → Poly
  | [], _ => []
  | (m, c) :: p, q => padd (pmulTerm m c q) (pmul p q)

def pone : Poly := [([], 1)]

def ppow (p : Poly) : Nat → Poly
  | 0 => pone
  | k + 1 => pmul (ppow p k) p

def flip (k : Nat) : Nat := if k % 2 = 0 then k + 1 else k - 1

def minv : Mon → Mon
  | [] => []
  | k :: m => minsert (flip k) (minv m)

def pinv : Poly → Option Poly
  | [] => some []
  | [(m, c)] => some [(minv m, c⁻¹)]
  | _ => none

def plit (n : Nat) : Poly := if n = 0 then [] else [([], (n : ℚ))]

def NE.norm : NE → Poly
  | .atom i => [([4 * i + 2], 1)]
  | .lit n => plit n
  | .add a b => padd a.norm b.norm
  | .mul a b => pmul a.norm b.norm
  | .pow a k => ppow a.norm k

def E.norm : E → Option Poly
  | .atom i => some [([4 * i], 1)]
  | .ncast n => some n.norm
  | .zero => some []
  | .one => some pone
  | .lit n => some (plit n)
  | .add a b => a.norm.bind fun p => b.norm.bind fun q => some (padd p q)
  | .sub a b => a.norm.bind fun p => b.norm.bind fun q => some (padd p (pneg q))
  | .neg a => a.norm.bind fun p => some (pneg p)
  | .mul a b => a.norm.bind fun p => b.norm.bind fun q => some (pmul p q)
  | .pow a k => a.norm.bind fun p => some (ppow p k)
  | .inv a => a.norm.bind pinv
  | .div a b => a.norm.bind fun p => b.norm.bind fun q => (pinv q).bind fun r => some (pmul p r)

/-- `a = b` as polynomials -/
def check (a b : E) : Bool :=
  match (E.sub a b).norm with
  | some [] => true
  | _ => false

/-! ## Soundness -/

section Sound
universe u
variable {α : Type u} [Field α] (ρ : List α) (ρN : List ℕ)

def atomb (k : Nat) : α := if k % 4 < 2 then ρ.getD (k / 4) 0 else ((ρN.getD (k / 4) 0 : ℕ) : α)

def atomv (k : Nat) : α := if k % 2 = 0 then atomb ρ ρN k else (atomb ρ ρN k)⁻¹

def Mon.eval : Mon → α
  | [] => 1
  | i :: m => atomv ρ ρN i * Mon.eval m

def Poly.eval : Poly → α
  | [] => 0
  | (m, c) :: p => (c : α) * Mon.eval ρ ρN m + Poly.eval p

theorem minsert_eval (i : Nat) : ∀ m, Mon.eval ρ ρN (minsert i m) = atomv ρ ρN i * Mon.eval ρ ρN m
  | [] => rfl
  | j :: m => by
    unfold minsert
    split
    · rfl
    · simp only [Mon.eval, minsert_eval i m]; ring

theorem mmul_eval : ∀ m₁ m₂, Mon.eval ρ ρN (mmul m₁ m₂) = Mon.eval ρ ρN m₁ * Mon.eval ρ ρN m₂
  | [], m => by simp [mmul, Mon.eval]
  | i :: m₁, m₂ => by simp only [mmul, minsert_eval, mmul_eval m₁ m₂, Mon.eval]; ring

theorem mcmp_eq : ∀ m m', mcmp m m' = .eq → m = m'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [mcmp] at h
  | _ :: _, [], h => by simp [mcmp] at h
  | a :: as, b :: bs, h => by
    unfold mcmp at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i h1 h2
        have hab : a = b := by
          simp only [Nat.blt_eq] at h1 h2
          omega
        rw [hab, mcmp_eq as bs h]

theorem addTerm_eval [CharZero α] (m : Mon) (c : ℚ) :
    ∀ p, Poly.eval ρ ρN (addTerm m c p) = (c : α) * Mon.eval ρ ρN m + Poly.eval ρ ρN p
  | [] => by
    unfold addTerm
    split
    · rename_i h; simp [h, Poly.eval]
    · rfl
  | (m', c') :: p => by
    unfold addTerm
    split
    · split
      · rename_i h; simp [h, Poly.eval]
      · rfl
    · rename_i h
      have := mcmp_eq m m' h; subst this
      split
      · rename_i h2
        have h3 : ((c : α) + (c' : α)) = 0 := by rw [← Rat.cast_add, h2, Rat.cast_zero]
        simp only [Poly.eval]
        rw [← add_assoc, ← add_mul, h3, zero_mul, zero_add]
      · simp only [Poly.eval, Rat.cast_add]; ring
    · simp only [Poly.eval, addTerm_eval m c p]; ring

theorem padd_eval [CharZero α] : ∀ p q, Poly.eval ρ ρN (padd p q) = Poly.eval ρ ρN p + Poly.eval ρ ρN q
  | [], q => by simp [padd, Poly.eval]
  | (m, c) :: p, q => by simp only [padd, addTerm_eval, padd_eval p q, Poly.eval]; ring

theorem pneg_eval : ∀ p, Poly.eval ρ ρN (pneg p) = -Poly.eval ρ ρN p
  | [] => by simp [pneg, Poly.eval]
  | (m, c) :: p => by simp only [pneg, Poly.eval, pneg_eval p, Rat.cast_neg]; ring

theorem pmulTerm_eval [CharZero α] (m : Mon) (c : ℚ) :
    ∀ q, Poly.eval ρ ρN (pmulTerm m c q) = (c : α) * Mon.eval ρ ρN m * Poly.eval ρ ρN q
  | [] => by simp [pmulTerm, Poly.eval]
  | (m', c') :: q => by
    simp only [pmulTerm, addTerm_eval, mmul_eval, pmulTerm_eval m c q, Poly.eval, Rat.cast_mul]; ring

theorem pmul_eval [CharZero α] : ∀ p q, Poly.eval ρ ρN (pmul p q) = Poly.eval ρ ρN p * Poly.eval ρ ρN q
  | [], q => by simp [pmul, Poly.eval]
  | (m, c) :: p, q => by simp only [pmul, padd_eval, pmulTerm_eval, pmul_eval p q, Poly.eval]; ring

theorem pone_eval : Poly.eval ρ ρN pone = 1 := by simp [pone, Poly.eval, Mon.eval]

theorem ppow_eval [CharZero α] (p : Poly) : ∀ k, Poly.eval ρ ρN (ppow p k) = Poly.eval ρ ρN p ^ k
  | 0 => by simp [ppow, pone_eval]
  | k + 1 => by simp only [ppow, pmul_eval, ppow_eval p k, pow_succ]

theorem atomv_flip (k : Nat) : atomv ρ ρN (flip k) = (atomv ρ ρN k)⁻¹ := by
  unfold atomv atomb flip
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    have h2 : (k + 1) / 4 = k / 4 := by omega
    have h3 : ((k + 1) % 4 < 2) = (k % 4 < 2) := by apply propext; omega
    simp [h, h1, h2, h3]
  · have h1 : (k - 1) % 2 = 0 := by omega
    have h2 : (k - 1) / 4 = k / 4 := by omega
    have h3 : ((k - 1) % 4 < 2) = (k % 4 < 2) := by apply propext; omega
    simp [h, h1, h2, h3]

theorem minv_eval : ∀ m, Mon.eval ρ ρN (minv m) = (Mon.eval ρ ρN m)⁻¹
  | [] => by simp [minv, Mon.eval]
  | k :: m => by simp only [minv, minsert_eval, atomv_flip, minv_eval m, Mon.eval, mul_inv]

theorem pinv_eval [CharZero α] : ∀ p r, pinv p = some r → Poly.eval ρ ρN r = (Poly.eval ρ ρN p)⁻¹
  | [], r, h => by simp only [pinv, Option.some.injEq] at h; subst h; simp [Poly.eval]
  | [(m, c)], r, h => by
    simp only [pinv, Option.some.injEq] at h; subst h
    simp [Poly.eval, minv_eval, Rat.cast_inv, mul_inv, mul_comm]
  | _ :: _ :: _, r, h => by simp [pinv] at h

theorem plit_eval [CharZero α] (n : Nat) : Poly.eval ρ ρN (plit n) = (n : α) := by
  unfold plit; split
  · rename_i h; simp [h, Poly.eval]
  · simp [Poly.eval, Mon.eval]

theorem ne_norm_sound [CharZero α] : ∀ n : NE, ((n.eval ρN : ℕ) : α) = Poly.eval ρ ρN n.norm
  | .atom i => by
    have h1 : (4 * i + 2) % 2 = 0 := by omega
    have h2 : (4 * i + 2) / 4 = i := by omega
    have h3 : ¬ (4 * i + 2) % 4 < 2 := by omega
    simp [NE.eval, NE.norm, Poly.eval, Mon.eval, atomv, atomb, h1, h2, h3]
  | .lit n => by simp [NE.eval, NE.norm, plit_eval]
  | .add a b => by simp [NE.eval, NE.norm, padd_eval, ne_norm_sound a, ne_norm_sound b]
  | .mul a b => by simp [NE.eval, NE.norm, pmul_eval, ne_norm_sound a, ne_norm_sound b]
  | .pow a k => by simp [NE.eval, NE.norm, ppow_eval, ne_norm_sound a]

theorem norm_sound [CharZero α] : ∀ (e : E) (p : Poly), e.norm = some p → e.eval ρ ρN = Poly.eval ρ ρN p
  | .atom i, p, h => by
    simp only [E.norm, Option.some.injEq] at h; subst h
    have h1 : (4 * i) % 2 = 0 := by omega
    have h2 : (4 * i) / 4 = i := by omega
    have h3 : (4 * i) % 4 < 2 := by omega
    simp [E.eval, Poly.eval, Mon.eval, atomv, atomb, h1, h2, h3]
  | .ncast n, p, h => by
    simp only [E.norm, Option.some.injEq] at h; subst h; exact ne_norm_sound ρ ρN n
  | .zero, p, h => by simp only [E.norm, Option.some.injEq] at h; subst h; simp [E.eval, Poly.eval]
  | .one, p, h => by simp only [E.norm, Option.some.injEq] at h; subst h; simp [E.eval, pone_eval]
  | .lit n, p, h => by simp only [E.norm, Option.some.injEq] at h; subst h; simp [E.eval, plit_eval]
  | .add a b, p, h => by
    simp only [E.norm, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pa, ha, pb, hb, rfl⟩ := h
    simp [E.eval, norm_sound a pa ha, norm_sound b pb hb, padd_eval]
  | .sub a b, p, h => by
    simp only [E.norm, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pa, ha, pb, hb, rfl⟩ := h
    simp [E.eval, norm_sound a pa ha, norm_sound b pb hb, padd_eval, pneg_eval, sub_eq_add_neg]
  | .neg a, p, h => by
    simp only [E.norm, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pa, ha, rfl⟩ := h
    simp [E.eval, norm_sound a pa ha, pneg_eval]
  | .mul a b, p, h => by
    simp only [E.norm, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pa, ha, pb, hb, rfl⟩ := h
    simp [E.eval, norm_sound a pa ha, norm_sound b pb hb, pmul_eval]
  | .pow a k, p, h => by
    simp only [E.norm, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pa, ha, rfl⟩ := h
    simp [E.eval, norm_sound a pa ha, ppow_eval]
  | .inv a, p, h => by
    simp only [E.norm, Option.bind_eq_some_iff] at h
    obtain ⟨pa, ha, hp⟩ := h
    simp [E.eval, norm_sound a pa ha, pinv_eval ρ ρN pa p hp]
  | .div a b, p, h => by
    simp only [E.norm, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨pa, ha, pb, hb, r, hr, rfl⟩ := h
    simp [E.eval, norm_sound a pa ha, norm_sound b pb hb, pmul_eval, pinv_eval ρ ρN pb r hr, div_eq_mul_inv]

theorem eq_of_check [CharZero α] (a b : E) (h : check a b = true) : a.eval ρ ρN = b.eval ρ ρN := by
  unfold check at h
  split at h
  · rename_i hn
    have := norm_sound ρ ρN (E.sub a b) [] hn
    simp only [E.eval, Poly.eval] at this
    exact sub_eq_zero.mp this
  · cases h

end Sound

/-- `ring1` on `ℕ`: both sides cast into `ℚ` -/
theorem nat_eq_of_check (ρN : List ℕ) (a b : NE) (h : check (.ncast a) (.ncast b) = true) :
    a.eval ρN = b.eval ρN := by
  have := eq_of_check (α := ℚ) [] ρN _ _ h
  simp only [E.eval] at this
  exact_mod_cast this


/-! ## Linear certificates over ordered fields (the `linarith` replacement) -/

inductive Rel where
  | lt | le | eq
  deriving Inhabited, Repr, DecidableEq

/-- a fact `a R b` -/
structure F where
  r : Rel
  a : E
  b : E
  deriving Inhabited, Repr

def pscale (c : ℚ) : Poly → Poly
  | [] => []
  | (m, c') :: p => (m, c * c') :: pscale c p

/-- `Σ cᵢ (aᵢ - bᵢ)`, and whether the sum is strict; `none` if a coefficient has the wrong sign or a
fact does not normalise -/
def lin : List F → List Int → Option (Poly × Bool)
  | [], _ => some ([], false)
  | _ :: _, [] => some ([], false)
  | f :: fs, c :: cs =>
    (lin fs cs).bind fun (acc, s) =>
      if c = 0 then some (acc, s) else
      (E.sub f.a f.b).norm.bind fun p =>
        match f.r with
        | .eq => some (padd (pscale (c : ℚ) p) acc, s)
        | .le => if 0 < c then some (padd (pscale (c : ℚ) p) acc, s) else none
        | .lt => if 0 < c then some (padd (pscale (c : ℚ) p) acc, true) else none

/-- the constant `k` of a constant polynomial -/
def pconst? : Poly → Option ℚ
  | [] => some 0
  | [([], k)] => some k
  | _ => none

/-- the facts with multipliers `cs` sum to a false constant comparison -/
def checkU (fs : List F) (cs : List Int) : Bool :=
  match lin fs cs with
  | some (p, s) =>
    match pconst? p with
    | some k => if s then decide (0 ≤ k) else decide (0 < k)
    | none => false
  | none => false

section OrdSound
universe u
variable {α : Type u} [Field α] [LinearOrder α] [IsStrictOrderedRing α] (ρ : List α) (ρN : List ℕ)

def F.holds (f : F) : Prop :=
  match f.r with
  | .lt => f.a.eval ρ ρN < f.b.eval ρ ρN
  | .le => f.a.eval ρ ρN ≤ f.b.eval ρ ρN
  | .eq => f.a.eval ρ ρN = f.b.eval ρ ρN

def All : List F → Prop
  | [] => True
  | f :: fs => F.holds ρ ρN f ∧ All fs

omit [LinearOrder α] [IsStrictOrderedRing α] in
theorem pscale_eval [CharZero α] (c : ℚ) : ∀ p, Poly.eval ρ ρN (pscale c p) = (c : α) * Poly.eval ρ ρN p
  | [] => by simp [pscale, Poly.eval]
  | (m, c') :: p => by simp only [pscale, Poly.eval, pscale_eval c p, Rat.cast_mul]; ring

theorem lin_sound : ∀ (fs : List F) (cs : List Int) (p : Poly) (s : Bool), lin fs cs = some (p, s) →
    All ρ ρN fs → (if s then Poly.eval ρ ρN p < 0 else Poly.eval ρ ρN p ≤ 0)
  | [], _, p, s, h, _ => by
    simp only [lin, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [Poly.eval]
  | _ :: _, [], p, s, h, _ => by
    simp only [lin, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [Poly.eval]
  | f :: fs, c :: cs, p, s, h, ⟨hf, hfs⟩ => by
    simp only [lin, Option.bind_eq_some_iff] at h
    obtain ⟨⟨acc, s'⟩, hl, h⟩ := h
    have ih := lin_sound fs cs acc s' hl hfs
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ih
    rename_i hc0
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    have hqe := norm_sound ρ ρN _ q hq
    simp only [E.eval] at hqe
    have key : ∀ (r : α), Poly.eval ρ ρN (padd (pscale (c : ℚ) q) acc) = ((c : ℚ) : α) * (f.a.eval ρ ρN - f.b.eval ρ ρN) + Poly.eval ρ ρN acc := by
      intro _; rw [padd_eval, pscale_eval, hqe]
    unfold F.holds at hf
    have hcα : (((c : ℚ) : α)) = (c : α) := by push_cast; rfl
    cases hr : f.r <;> rw [hr] at h hf <;> simp only at h hf
    · split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        simp only [if_true]; rw [key 0, hcα]
        have h1 : (0 : α) < (c : α) := by exact_mod_cast hc
        have h2 : (c : α) * (f.a.eval ρ ρN - f.b.eval ρ ρN) < 0 := mul_neg_of_pos_of_neg h1 (sub_neg.mpr hf)
        cases s' <;> simp only [if_true, if_false, Bool.false_eq_true] at ih <;> linarith
      · cases h
    · split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [key 0, hcα]
        have h1 : (0 : α) ≤ (c : α) := by exact_mod_cast hc.le
        have h2 : (c : α) * (f.a.eval ρ ρN - f.b.eval ρ ρN) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 (sub_nonpos.mpr hf)
        cases s' <;> simp only [if_true, if_false, Bool.false_eq_true] at ih ⊢ <;> linarith
      · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [key 0, hf, sub_self, mul_zero, zero_add]; exact ih

theorem unsat (fs : List F) (cs : List Int) (h : All ρ ρN fs) (hc : checkU fs cs = true) : False := by
  unfold checkU at hc
  split at hc
  · rename_i p s hl
    have hs := lin_sound ρ ρN fs cs p s hl h
    split at hc
    · rename_i k hk
      have hp : Poly.eval ρ ρN p = (k : α) := by
        unfold pconst? at hk; split at hk
        · simp only [Option.some.injEq] at hk; subst hk; simp [Poly.eval]
        · simp only [Option.some.injEq] at hk; subst hk; simp [Poly.eval, Mon.eval]
        · cases hk
      rw [hp] at hs
      cases s <;> simp only [if_true, if_false, Bool.false_eq_true, decide_eq_true_eq] at hs hc
      · have : (0 : α) < (k : α) := by exact_mod_cast hc
        linarith
      · have : (0 : α) ≤ (k : α) := by exact_mod_cast hc
        linarith
    · cases hc
  · cases hc

theorem natLe {a b : ℕ} (h : a ≤ b) : (a : α) ≤ b := Nat.cast_le.mpr h
theorem natLt {a b : ℕ} (h : a < b) : ((a + 1 : ℕ) : α) ≤ b := Nat.cast_le.mpr h
theorem natEq {a b : ℕ} (h : a = b) : (a : α) = b := congrArg _ h
theorem natNonneg (n : ℕ) : (0 : α) ≤ n := Nat.cast_nonneg n

end OrdSound

end LinReal

end
end

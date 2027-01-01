module

public import Mathlib.Tactic.GCongr
public import Submission.M15
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# ModLibPolyBound: general `polyBound` / `PolyNeedN` algebra (LIBMATH)

`Light.polyBound s k ps = 2 ^ s * U ps ^ k` with `U ps = (ps.map (· + 1)).prod`.  This file proves,
once and generically, the facts that the sr2 micro-files re-prove for one fixed parameter list at a
time:

* shape: `polyBound_nil`, `polyBound_cons`, `polyBound_add_left`, `polyBound_mul_polyBound`,
  `polyBound_pow`, `polyBound_add_self`, `two_pow_le_polyBound`;
* monotonicity (all `@[gcongr]`): in `s`, in `k`, and pointwise in the parameter list
  (`polyBound_le_of_forall₂`);
* lower bounds ("`x` is below some polyBound"): `le_polyBound_of_le_mul_prod_pow`,
  `le_polyBound_of_mem`, `le_polyBound_of_getD`;
* dominance by another parameter list: `polyBound_le_of_prod_le` (the general form of the
  `pb2`/`pb6`/`PC_le`/`up6` lemmas) with the product builders `prod_succ_le_of_forall₂_mul`,
  `succ_le_prod_succ_of_mem`;
* closure of "polynomially bounded" functions (`PolyBoundedL`, reducible, so it is the literal
  `∃ s k, ∀ ps, f ps ≤ polyBound s k ps` statement used everywhere) and `PolyNeedN` constructors.

Proofs are explicit term/`calc` proofs with `Nat` order lemmas; no `ring`/`nlinarith`/`omega`
certificates on polynomial goals (those are what made `sr2h2qcbd_pb6` a 44 MB export).
-/

namespace Light

/-! ## Shape -/

theorem prod_succ_pos (ps : List ℕ) : 0 < (ps.map (· + 1)).prod :=
  List.prod_pos (by simp)

theorem one_le_prod_succ (ps : List ℕ) : 1 ≤ (ps.map (· + 1)).prod := prod_succ_pos ps


@[simp] theorem polyBound_nil (s k : ℕ) : polyBound s k [] = 2 ^ s := by
  simp [polyBound]


theorem polyBound_add_left (s j k : ℕ) (ps : List ℕ) :
    polyBound (s + j) k ps = 2 ^ j * polyBound s k ps := by
  simp only [polyBound, pow_add, Nat.mul_assoc, Nat.mul_left_comm (2 ^ s)]

theorem polyBound_succ_left (s k : ℕ) (ps : List ℕ) :
    polyBound (s + 1) k ps = 2 * polyBound s k ps := by
  rw [polyBound_add_left, pow_one]

theorem polyBound_add_self (s k : ℕ) (ps : List ℕ) :
    polyBound s k ps + polyBound s k ps = polyBound (s + 1) k ps := by
  rw [polyBound_succ_left, Nat.two_mul]



theorem two_pow_le_polyBound (s k : ℕ) (ps : List ℕ) : 2 ^ s ≤ polyBound s k ps :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (prod_succ_pos ps))


/-! ## Monotonicity -/

@[gcongr] theorem polyBound_le_polyBound_left {s s' : ℕ} (k : ℕ) (ps : List ℕ) (hs : s ≤ s') :
    polyBound s k ps ≤ polyBound s' k ps :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs)

@[gcongr] theorem polyBound_le_polyBound_right (s : ℕ) {k k' : ℕ} (ps : List ℕ) (hk : k ≤ k') :
    polyBound s k ps ≤ polyBound s k' ps :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (prod_succ_pos ps) hk)

/-- Both exponents (argument order of most sr2 copies: `hs hk ps`). -/
theorem polyBound_le_polyBound {s s' k k' : ℕ} (hs : s ≤ s') (hk : k ≤ k') (ps : List ℕ) :
    polyBound s k ps ≤ polyBound s' k' ps := polyBound_mono hs hk ps

theorem prod_succ_le_of_forall₂ {ps qs : List ℕ} (h : List.Forall₂ (· ≤ ·) ps qs) :
    (ps.map (· + 1)).prod ≤ (qs.map (· + 1)).prod := by
  induction h with
  | nil => exact le_rfl
  | cons hab _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.succ_le_succ hab) ih

/-- Pointwise monotonicity in the parameter list. -/
@[gcongr] theorem polyBound_le_of_forall₂ (s k : ℕ) {ps qs : List ℕ}
    (h : List.Forall₂ (· ≤ ·) ps qs) : polyBound s k ps ≤ polyBound s k qs :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (prod_succ_le_of_forall₂ h) k)


/-! ## Lower bounds: a number below a polyBound -/

theorem succ_le_prod_succ_of_mem {p : ℕ} {ps : List ℕ} (h : p ∈ ps) :
    p + 1 ≤ (ps.map (· + 1)).prod := by
  induction ps with
  | nil => cases h
  | cons q qs ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · exact Nat.le_mul_of_pos_right _ (prod_succ_pos qs)
    · exact (ih h').trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos q))

theorem getD_succ_le_prod_succ (ps : List ℕ) (i : ℕ) :
    ps.getD i 0 + 1 ≤ (ps.map (· + 1)).prod := by
  rcases Nat.lt_or_ge i ps.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact succ_le_prod_succ_of_mem (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]
    exact one_le_prod_succ ps

/-- The general lower bound: `x ≤ c · U^e`, `c ≤ 2^s`, `e ≤ k` gives `x ≤ polyBound s k ps`. -/
theorem le_polyBound_of_le_mul_prod_pow {x c e s k : ℕ} {ps : List ℕ}
    (hx : x ≤ c * (ps.map (· + 1)).prod ^ e) (hc : c ≤ 2 ^ s) (he : e ≤ k) :
    x ≤ polyBound s k ps :=
  hx.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right (prod_succ_pos ps) he))

theorem le_polyBound_of_le_mul_pow {x c y e s k : ℕ} {ps : List ℕ}
    (hx : x ≤ c * y ^ e) (hy : y ≤ (ps.map (· + 1)).prod) (hc : c ≤ 2 ^ s) (he : e ≤ k) :
    x ≤ polyBound s k ps :=
  le_polyBound_of_le_mul_prod_pow (hx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy e)))
    hc he


theorem le_polyBound_of_getD {x c e s k : ℕ} {ps : List ℕ} (i : ℕ)
    (hx : x ≤ c * (ps.getD i 0 + 1) ^ e) (hc : c ≤ 2 ^ s) (he : e ≤ k) : x ≤ polyBound s k ps :=
  le_polyBound_of_le_mul_pow hx (getD_succ_le_prod_succ ps i) hc he

theorem const_le_polyBound {c s : ℕ} (k : ℕ) (ps : List ℕ) (hc : c ≤ 2 ^ s) :
    c ≤ polyBound s k ps := hc.trans (two_pow_le_polyBound s k ps)

theorem le_two_pow_self (c : ℕ) : c ≤ 2 ^ c := (Nat.lt_two_pow_self).le




/-- `a ≤ pb s₁ k₁`, `b ≤ pb s₂ k₂` give `a + b ≤ pb (s₁ + s₂ + 1) (k₁ + k₂)`. -/
theorem add_le_polyBound_of_le {a b s₁ k₁ s₂ k₂ : ℕ} {ps : List ℕ}
    (ha : a ≤ polyBound s₁ k₁ ps) (hb : b ≤ polyBound s₂ k₂ ps) :
    a + b ≤ polyBound (s₁ + s₂ + 1) (k₁ + k₂) ps := by
  rw [← polyBound_add_self]
  have h1 := polyBound_le_polyBound (Nat.le_add_right s₁ s₂) (Nat.le_add_right k₁ k₂) ps
  have h2 := polyBound_le_polyBound (Nat.le_add_left s₂ s₁) (Nat.le_add_left k₂ k₁) ps
  exact Nat.add_le_add (ha.trans h1) (hb.trans h2)


/-! ## Dominance by another parameter list -/






/-- Raising a factor bound to the `k`-th power under a `2^s` prefix (SHRSD `sr2pk_pow_le`). -/
theorem two_pow_mul_pow_le {P X s a b k : ℕ} (h : P ≤ 2 ^ a * X ^ b) :
    2 ^ s * P ^ k ≤ 2 ^ (s + a * k) * X ^ (b * k) :=
  calc 2 ^ s * P ^ k ≤ 2 ^ s * (2 ^ a * X ^ b) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)
    _ = 2 ^ (s + a * k) * X ^ (b * k) := by rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, Nat.mul_assoc]

/-- `S * (S * (S * (S * S))) = S ^ 5` without `ring`. -/
theorem mul5_eq_pow (S : ℕ) : S * (S * (S * (S * S))) = S ^ 5 := by
  simp only [pow_succ, pow_zero, Nat.one_mul, Nat.mul_assoc]


theorem mul5_comm_last (a b c d e k U : ℕ) :
    a * (b * (c * (d * (e * (k * U))))) = k * U * (a * (b * (c * (d * e)))) := by
  ac_rfl

/-- Five factors `xᵢ + 1`: product `≤ (Σ xᵢ + 1)^5` (the list form is `prod_succ_le_sum_succ_pow`). -/
theorem prod5_succ_le (a b c d e : ℕ) :
    (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * (e + 1)))) ≤ (a + b + c + d + e + 1) ^ 5 := by
  rw [← mul5_eq_pow]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
    (Nat.mul_le_mul (by omega) (by omega))))



/-! ## Polynomially bounded functions and `PolyNeedN` -/

/-- `f` is bounded by some `polyBound`.  Reducible: it *is* the statement
`∃ s k, ∀ ps, f ps ≤ polyBound s k ps`. -/
abbrev PolyBoundedL (f : List ℕ → ℕ) : Prop := ∃ s k : ℕ, ∀ ps, f ps ≤ polyBound s k ps

theorem PolyBoundedL.const (c : ℕ) : PolyBoundedL fun _ => c :=
  ⟨c, 0, fun ps => const_le_polyBound 0 ps (le_two_pow_self c)⟩

theorem PolyBoundedL.of_le {f g : List ℕ → ℕ} (hg : PolyBoundedL g) (h : ∀ ps, f ps ≤ g ps) :
    PolyBoundedL f :=
  let ⟨s, k, hb⟩ := hg; ⟨s, k, fun ps => (h ps).trans (hb ps)⟩

theorem PolyBoundedL.add {f g : List ℕ → ℕ} (hf : PolyBoundedL f) (hg : PolyBoundedL g) :
    PolyBoundedL fun ps => f ps + g ps :=
  let ⟨_, _, h1⟩ := hf; let ⟨_, _, h2⟩ := hg
  ⟨_, _, fun ps => add_le_polyBound_of_le (h1 ps) (h2 ps)⟩


theorem PolyBoundedL.max {f g : List ℕ → ℕ} (hf : PolyBoundedL f) (hg : PolyBoundedL g) :
    PolyBoundedL fun ps => Max.max (f ps) (g ps) :=
  (hf.add hg).of_le fun ps => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)



theorem PolyBoundedL.getD (i : ℕ) : PolyBoundedL fun ps => ps.getD i 0 :=
  ⟨0, 1, fun ps => (Nat.le_succ _).trans
    (le_polyBound_of_getD i (c := 1) (by rw [Nat.one_mul, pow_one]) (by decide) le_rfl)⟩










end Light

/-! ## SHRSD `ModSr2PolyKit` names (aliases; statements identical to SHRSD's) -/

namespace APSPResearch.Modular.SharedRows
open Light

theorem sr2pk_mul5_comm (a b c d e k U : ℕ) :
    a * (b * (c * (d * (e * (k * U))))) = k * U * (a * (b * (c * (d * e)))) :=
  mul5_comm_last a b c d e k U
theorem sr2pk_pow_le {P X s a b k : ℕ} (h : P ≤ 2 ^ a * X ^ b) :
    2 ^ s * P ^ k ≤ 2 ^ (s + a * k) * X ^ (b * k) := two_pow_mul_pow_le h
theorem sr2pk_prod5_le (a b c d e : ℕ) :
    (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * (e + 1)))) ≤ (a + b + c + d + e + 1) ^ 5 :=
  prod5_succ_le a b c d e

end APSPResearch.Modular.SharedRows

end
end

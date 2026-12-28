module

public import Submission.M133
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# Shared-rows 2.8532298: kind RAM library, expression macros for the tuple adapter
(`ModSr2LayKindRamLibTupsAdX`)

Prefix `sr2lkrta`. Macros over the expression language of ModSr2LayNestedKindRamPeEx, with rules
of the calculus `Sr2lnkrexG`:
* `sr2lkrtaFlE p e`: a class flag of a 0/1 word (`p = 0`: `1 − e`, `p = 1`: `e`, else `1`);
* `sr2lkrtaTb ℓ x i`: the bit `x.testBit i` as `0/1` (two long divisions);
* `sr2lkrtaLd2 k₁ k₂`: the word at the sum of two variables;
* `sr2lkrtaRkE …`: the count of a class below the slot variable (a rank);
* `sr2lkrtaSS …`: a **slot sum** `Σ_{s<n} cond s · bit s · 2^{wt s}` from abstract rules of the
  three pieces (`sr2lkrtaSS_G`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- Class flag: `0` → `¬b`, `1` → `b`, otherwise any. -/
def sr2lkrtaFl : ℕ → Bool → Bool
  | 0, b => !b
  | 1, b => b
  | _, _ => true

/-- The flag of a 0/1 word as an expression. -/
def sr2lkrtaFlE : ℕ → Sr2lnkrexE → Sr2lnkrexE
  | 0, e => sub (c 1) e
  | 1, e => e
  | _, _ => c 1

/-- `x.testBit i` as a `0/1` number (`x` at level `ℓ`, `i` at level `ℓ + 1`). -/
def sr2lkrtaTb (ℓ : ℕ) (x i : Sr2lnkrexE) : Sr2lnkrexE :=
  lett x (lett i (sub (sr2lnkrexmLdiv (ℓ + 2) (v ℓ) (pow2 (v (ℓ + 1))))
    (mul (c 2) (sr2lnkrexmLdiv (ℓ + 2) (v ℓ) (pow2 (add (v (ℓ + 1)) (c 1)))))))

/-- Time of `sr2lkrtaTb` after its arguments. -/
def sr2lkrtaTbT0 (x i : ℕ) : ℕ :=
  400 + 60 * i + sr2lnkrexmLdT x (2 ^ i) + sr2lnkrexmLdT x (2 ^ (i + 1))

/-- A uniform bound of `sr2lkrtaTbT0` for `x < 2^B`, `i < B`. -/
def sr2lkrtaTbT (B : ℕ) : ℕ := 3000 * (B + 2) ^ 2

/-- The word at `env[k₁] + env[k₂]`. -/
def sr2lkrtaLd2 (k₁ k₂ : ℕ) : Sr2lnkrexE := ld (add (v k₁) (v k₂))

/-- Rank of the slot at level `ℓ` in the class `(γ, δ)` of the rows at levels `k₁, k₂`; the
inner index is at level `L` (the current length). -/
def sr2lkrtaRkE (ℓ L k₁ k₂ γ δ : ℕ) : Sr2lnkrexE :=
  red .sum (v ℓ) (c 0) (mul (sr2lkrtaFlE γ (sr2lkrtaLd2 k₁ L)) (sr2lkrtaFlE δ (sr2lkrtaLd2 k₂ L)))

/-- The slot sum: `Σ_{s < env[kn]} cnd · bit · 2^wt` (the pieces see the slot at level `ℓ`). -/
def sr2lkrtaSS (kn : ℕ) (cnd bit wt : Sr2lnkrexE) : Sr2lnkrexE :=
  red .sum (v kn) (c 0) (mul (mul cnd bit) (pow2 wt))

/-- A row of words in memory: `ν (A + s) = f s`, readable, outside the block. -/
def Sr2lkrtaRow (S PB D : ℕ) (ν : ℕ → ℤ) (A n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ s < n, ν (A + s) = (f s : ℤ) ∧ A + s < S ∧ (A + s < PB ∨ PB + D ≤ A + s)

/-- The class count below `s`. -/
def sr2lkrtaRk (m₁ m₂ : ℕ → Bool) (γ δ s : ℕ) : ℕ :=
  ∑ s' ∈ range s, ((sr2lkrtaFl γ (m₁ s')) && (sr2lkrtaFl δ (m₂ s'))).toNat


theorem sr2lkrta_and_toNat (a b : Bool) : (a && b).toNat = a.toNat * b.toNat := by
  cases a <;> cases b <;> rfl

theorem sr2lkrta_rk_le (m₁ m₂ : ℕ → Bool) (γ δ s : ℕ) : sr2lkrtaRk m₁ m₂ γ δ s ≤ s := by
  unfold sr2lkrtaRk
  calc ∑ s' ∈ range s, ((sr2lkrtaFl γ (m₁ s')) && (sr2lkrtaFl δ (m₂ s'))).toNat
      ≤ ∑ _s' ∈ range s, 1 := sum_le_sum fun _ _ => by
        cases ((sr2lkrtaFl γ (m₁ _)) && (sr2lkrtaFl δ (m₂ _))) <;> simp
    _ = s := by simp

theorem sr2lkrta_tbT0_le {x i B : ℕ} (hx : x < 2 ^ B) (hi : i + 1 ≤ B) :
    sr2lkrtaTbT0 x i ≤ sr2lkrtaTbT B := by
  have hl : Nat.log2 x < B := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · subst h0; simp; omega
    · exact (Nat.log2_lt (by omega)).2 hx
  unfold sr2lkrtaTbT0 sr2lkrtaTbT sr2lnkrexmLdT srLog2Steps
  rw [Nat.log2_two_pow, Nat.log2_two_pow]
  have : (Nat.log2 x + 2) * (30 * Nat.log2 x + 700) ≤ (B + 2) * (30 * B + 700) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem flE {e : Sr2lnkrexE} {b : Bool} {t : ℕ} (p : ℕ) (hW : (1 : ℤ) ≤ W)
    (h : Sr2lnkrexG W S PB D ν e env b.toNat t) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaFlE p e) env (sr2lkrtaFl p b).toNat (t + 40) := by
  rcases p with _ | _ | p
  · have := sub (c (n := 1) (env := env) (S := S) (PB := PB) (D := D) (ν := ν) (by simpa using hW)) h
    refine (show sr2lkrtaFl 0 b = !b from rfl) ▸ ?_
    have e : 1 - b.toNat = (!b).toNat := by cases b <;> rfl
    rw [e] at this
    exact this.mono (by omega)
  · exact h.mono (by omega)
  · exact (c (by simpa using hW)).mono (by omega)

/-- `x.testBit i` as a 0/1 number. -/
theorem tb {a b : Sr2lnkrexE} {x i ta tb' ℓ : ℕ} (hℓ : env.length = ℓ)
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hb : Sr2lnkrexG W S PB D ν b (env ++ [x]) i tb')
    (hW : ((32 * (x + 2 ^ (i + 1) + i + 2) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaTb ℓ a b) env (x.testBit i).toNat
      (ta + tb' + sr2lkrtaTbT0 x i) := by
  have hWn : ∀ n : ℕ, n ≤ 32 * (x + 2 ^ (i + 1) + i + 2) → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have hp : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  set e2 := env ++ [x] ++ [i] with he2
  have hl2 : e2.length = ℓ + 2 := by simp [he2, hℓ]
  have g0 : e2.getD ℓ 0 = x := by
    rw [he2, List.append_assoc, ← hℓ, ← Nat.add_zero env.length, sr2lnkrexm_getD_app]; simp
  have g1 : e2.getD (ℓ + 1) 0 = i := by
    rw [he2, List.append_assoc, ← hℓ, sr2lnkrexm_getD_app]; simp
  have v0 : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v ℓ) e2 x 15 := vat (by omega) g0 (hWn x (by omega))
  have v0' : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.v (ℓ + 1)) (e2 ++ [x]) i 15 :=
    vat (by simp [hl2]) (by rw [sr2lnkrexm_getD_left _ (by omega), g1]) (hWn i (by omega))
  have p1 := pow2 v0' (hWn _ (by omega))
  have d1 := ldiv hl2 v0 p1 (Nat.one_le_two_pow) (hWn _ (by rw [hp]; omega))
  have c1 : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.c 1) (e2 ++ [x]) 1 10 := c (hWn 1 (by omega))
  have a1 := add v0' c1 (hWn _ (by omega))
  have p2 := pow2 a1 (hWn _ (by omega))
  have d2 := ldiv hl2 v0 p2 (Nat.one_le_two_pow) (hWn _ (by omega))
  have hdx : x / 2 ^ (i + 1) ≤ x := Nat.div_le_self _ _
  have m2 := mul (c (hWn 2 (by omega))) d2 (hWn _ (by omega))
  have s := sub d1 m2
  have hv : x / 2 ^ i - 2 * (x / 2 ^ (i + 1)) = (x.testBit i).toNat := by
    rw [Nat.toNat_testBit, pow_succ, ← Nat.div_div_eq_div_mul]; omega
  rw [hv] at s
  refine (lett ha (lett hb s)).mono ?_
  unfold sr2lkrtaTbT0; omega

/-- A word at the sum of two variables. -/
theorem ld2 {k₁ k₂ A s y : ℕ} (h1 : k₁ < env.length) (h2 : k₂ < env.length)
    (e1 : env.getD k₁ 0 = A) (e2 : env.getD k₂ 0 = s) (hS : A + s < S)
    (hout : A + s < PB ∨ PB + D ≤ A + s) (hy : ν (A + s) = y) (hSW : (S : ℤ) ≤ W)
    (hyW : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaLd2 k₁ k₂) env y 65 := by
  have hA : ((A + s : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast hS.le) hSW
  have hAs : (A : ℤ) ≤ W := le_trans (by exact_mod_cast (show A ≤ A + s by omega)) hA
  have hss : (s : ℤ) ≤ W := le_trans (by exact_mod_cast (show s ≤ A + s by omega)) hA
  have := ldv (add (vat h1 e1 hAs) (vat h2 e2 hss) hA) hS hout hy hyW
  exact this.mono (by omega)

/-- The rank of the slot at level `ℓ` in a class of two 0/1 rows. -/
theorem rkE {ℓ L k₁ k₂ γ δ A₁ A₂ s n : ℕ} {m₁ m₂ : ℕ → Bool} (hL : env.length = L)
    (hℓ : ℓ < L) (h1 : k₁ < L) (h2 : k₂ < L) (e1 : env.getD k₁ 0 = A₁)
    (e2 : env.getD k₂ 0 = A₂) (es : env.getD ℓ 0 = s) (hsn : s ≤ n)
    (r1 : Sr2lkrtaRow S PB D ν A₁ n fun s => (m₁ s).toNat)
    (r2 : Sr2lkrtaRow S PB D ν A₂ n fun s => (m₂ s).toNat) (hSW : (S : ℤ) ≤ W)
    (hnW : (n : ℤ) + 1 ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaRkE ℓ L k₁ k₂ γ δ) env (sr2lkrtaRk m₁ m₂ γ δ s)
      (55 + n * 300) := by
  have hW1 : (1 : ℤ) ≤ W := by have : (0 : ℤ) ≤ n := by positivity
                               omega
  have hv := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega) es
    (by have : (s : ℤ) ≤ n := by exact_mod_cast hsn
        omega)
  have := sum (fun s' => ((sr2lkrtaFl γ (m₁ s')) && (sr2lkrtaFl δ (m₂ s'))).toNat) hv
    (by have : (s : ℤ) ≤ n := by exact_mod_cast hsn
        omega) (b := Sr2lnkrexE.mul (sr2lkrtaFlE γ (sr2lkrtaLd2 k₁ L)) (sr2lkrtaFlE δ (sr2lkrtaLd2 k₂ L)))
      (tb := 250) ?_ ?_
  · refine this.mono ?_
    have : s * (250 + 50) ≤ n * 300 := Nat.mul_le_mul hsn (by norm_num)
    omega
  · intro j hj
    have hjn : j < n := by omega
    have gl : ∀ k < L, (env ++ [j]).getD k 0 = env.getD k 0 := fun k hk =>
      sr2lnkrexm_getD_left _ (by omega)
    have gj : (env ++ [j]).getD L 0 = j := by
      rw [← hL, ← Nat.add_zero env.length, sr2lnkrexm_getD_app]; simp
    obtain ⟨a1, b1, c1⟩ := r1 j hjn
    obtain ⟨a2, b2, c2⟩ := r2 j hjn
    have l1 := ld2 (env := env ++ [j]) (k₁ := k₁) (k₂ := L) (by simp; omega) (by simp; omega)
      (by rw [gl _ h1, e1]) gj b1 c1 a1 hSW
      (le_trans (by exact_mod_cast Bool.toNat_le (m₁ j)) hW1)
    have l2 := ld2 (env := env ++ [j]) (k₁ := k₂) (k₂ := L) (by simp; omega) (by simp; omega)
      (by rw [gl _ h2, e2]) gj b2 c2 a2 hSW
      (le_trans (by exact_mod_cast Bool.toNat_le (m₂ j)) hW1)
    have f1 := flE γ hW1 l1
    have f2 := flE δ hW1 l2
    have mm := mul f1 f2 (by
      rw [← sr2lkrta_and_toNat]
      exact le_trans (by exact_mod_cast Bool.toNat_le _) hW1)
    rw [← sr2lkrta_and_toNat] at mm
    exact mm.mono (by omega)
  · show ((sr2lkrtaRk m₁ m₂ γ δ s : ℕ) : ℤ) ≤ W
    exact le_trans (b := (n : ℤ)) (by exact_mod_cast (sr2lkrta_rk_le m₁ m₂ γ δ s).trans hsn) (by omega)

/-- **The slot sum** from rules for its three pieces. -/
theorem slotSum {kn n wB : ℕ} {cnd bit wt : Sr2lnkrexE} {cv bv wv : ℕ → ℕ} {tc tbt tw : ℕ}
    (hn : kn < env.length) (en : env.getD kn 0 = n) (hnW : (n : ℤ) + 1 ≤ W)
    (hc : ∀ s < n, Sr2lnkrexG W S PB D ν cnd (env ++ [s]) (cv s) tc)
    (hb : ∀ s < n, Sr2lnkrexG W S PB D ν bit (env ++ [s]) (bv s) tbt)
    (hw : ∀ s < n, Sr2lnkrexG W S PB D ν wt (env ++ [s]) (wv s) tw)
    (h01 : ∀ s < n, cv s ≤ 1 ∧ bv s ≤ 1) (hwB : ∀ s < n, wv s ≤ wB)
    (hpw : ∀ s < n, ((2 ^ wv s + wv s + 1 : ℕ) : ℤ) ≤ W)
    (hW : ((∑ s ∈ range n, cv s * bv s * 2 ^ wv s : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaSS kn cnd bit wt) env (∑ s ∈ range n, cv s * bv s * 2 ^ wv s)
      (55 + n * (tc + tbt + tw + 30 * wB + 200)) := by
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hv := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hn en (by omega)
  refine (sum (fun s => cv s * bv s * 2 ^ wv s) hv hnW (tb := tc + tbt + tw + 30 * wB + 140)
    (fun s hs => ?_) hW).mono (by
      have := Nat.mul_le_mul_left n (show tc + tbt + tw + 30 * wB + 140 + 50 ≤
        tc + tbt + tw + 30 * wB + 200 by omega)
      omega)
  obtain ⟨c1, b1⟩ := h01 s hs
  have hp := pow2 (hw s hs) (hpw s hs)
  have hpp : (((2 ^ wv s) : ℕ) : ℤ) ≤ W := le_trans (by push_cast; omega) (hpw s hs)
  have m1 := mul (hc s hs) (hb s hs) (le_trans (by
    exact_mod_cast (show cv s * bv s ≤ 2 ^ wv s from
      le_trans (by nlinarith) Nat.one_le_two_pow)) hpp)
  have m2 := mul m1 hp (by
    refine le_trans ?_ hpp
    exact_mod_cast (show cv s * bv s * 2 ^ wv s ≤ 2 ^ wv s by
      calc cv s * bv s * 2 ^ wv s ≤ 1 * 2 ^ wv s :=
            Nat.mul_le_mul_right _ (by nlinarith)
        _ = 2 ^ wv s := one_mul _))
  exact m2.mono (by have := hwB s hs; omega)

end Sr2lnkrexG

/-! ## The slot sum with rank-indexed bits -/

/-- The class of two 0/1 rows. -/
def sr2lkrtaCd (m₁ m₂ : ℕ → Bool) (p q s : ℕ) : Bool := sr2lkrtaFl p (m₁ s) && sr2lkrtaFl q (m₂ s)

/-- The class word of the slot at level `ℓ`. -/
def sr2lkrtaCdE (ℓ k₁ k₂ p q : ℕ) : Sr2lnkrexE :=
  mul (sr2lkrtaFlE p (sr2lkrtaLd2 k₁ ℓ)) (sr2lkrtaFlE q (sr2lkrtaLd2 k₂ ℓ))

/-- **The slot sum with rank-indexed bits**: over `s < n` in class `(p, q)`, at weight
`wo + rank_{(p,q)} s`, the bit `x₁.testBit (o₁ + rank_{(a₁,b₁)} s)` if `s` is in the selector
class `(sp, sq)`, else `x₂.testBit (o₂ + rank_{(a₂,b₂)} s)`. Every argument is a level. -/
def sr2lkrtaSSR (ℓ kn k₁ k₂ p q kwo sp sq kx₁ ko₁ a₁ b₁ kx₂ ko₂ a₂ b₂ : ℕ) : Sr2lnkrexE :=
  sr2lkrtaSS kn (sr2lkrtaCdE ℓ k₁ k₂ p q)
    (eq (sr2lkrtaCdE ℓ k₁ k₂ sp sq) (c 1)
      (sr2lkrtaTb (ℓ + 1) (v kx₁) (add (v ko₁) (sr2lkrtaRkE ℓ (ℓ + 2) k₁ k₂ a₁ b₁)))
      (sr2lkrtaTb (ℓ + 1) (v kx₂) (add (v ko₂) (sr2lkrtaRkE ℓ (ℓ + 2) k₁ k₂ a₂ b₂))))
    (add (v kwo) (sr2lkrtaRkE ℓ (ℓ + 1) k₁ k₂ p q))

/-- The value of `sr2lkrtaSSR`. -/
def sr2lkrtaSSRv (n : ℕ) (m₁ m₂ : ℕ → Bool) (p q wo sp sq x₁ o₁ a₁ b₁ x₂ o₂ a₂ b₂ : ℕ) : ℕ :=
  ∑ s ∈ range n, (sr2lkrtaCd m₁ m₂ p q s).toNat *
    (if sr2lkrtaCd m₁ m₂ sp sq s then x₁.testBit (o₁ + sr2lkrtaRk m₁ m₂ a₁ b₁ s)
      else x₂.testBit (o₂ + sr2lkrtaRk m₁ m₂ a₂ b₂ s)).toNat * 2 ^ (wo + sr2lkrtaRk m₁ m₂ p q s)

/-- Time bound of `sr2lkrtaSSR` (`n` slots, width `B`). -/
def sr2lkrtaSSRT (n B : ℕ) : ℕ := 100 + n * (2000 + 900 * n + 30 * B + sr2lkrtaTbT B)

theorem sr2lkrta_ssrv_le (n : ℕ) (m₁ m₂ : ℕ → Bool) (p q wo sp sq x₁ o₁ a₁ b₁ x₂ o₂ a₂ b₂ B : ℕ)
    (hw : wo + n ≤ B) :
    sr2lkrtaSSRv n m₁ m₂ p q wo sp sq x₁ o₁ a₁ b₁ x₂ o₂ a₂ b₂ ≤ n * 2 ^ B := by
  unfold sr2lkrtaSSRv
  calc _ ≤ ∑ _s ∈ range n, 2 ^ B := sum_le_sum fun s hs => by
        have h1 := Bool.toNat_le (sr2lkrtaCd m₁ m₂ p q s)
        have h2 := Bool.toNat_le (if sr2lkrtaCd m₁ m₂ sp sq s then
          x₁.testBit (o₁ + sr2lkrtaRk m₁ m₂ a₁ b₁ s)
          else x₂.testBit (o₂ + sr2lkrtaRk m₁ m₂ a₂ b₂ s))
        have h3 : 2 ^ (wo + sr2lkrtaRk m₁ m₂ p q s) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num)
          (by have := sr2lkrta_rk_le m₁ m₂ p q s; have := mem_range.1 hs; omega)
        calc _ ≤ 1 * 1 * 2 ^ B := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
          _ = 2 ^ B := by ring
    _ = n * 2 ^ B := by simp

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem cdE {ℓ k₁ k₂ p q A₁ A₂ s n : ℕ} {m₁ m₂ : ℕ → Bool} (hℓ : ℓ < env.length)
    (h1 : k₁ < env.length) (h2 : k₂ < env.length) (e1 : env.getD k₁ 0 = A₁)
    (e2 : env.getD k₂ 0 = A₂) (es : env.getD ℓ 0 = s) (hsn : s < n)
    (r1 : Sr2lkrtaRow S PB D ν A₁ n fun s => (m₁ s).toNat)
    (r2 : Sr2lkrtaRow S PB D ν A₂ n fun s => (m₂ s).toNat) (hSW : (S : ℤ) ≤ W) (hW1 : 1 ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaCdE ℓ k₁ k₂ p q) env (sr2lkrtaCd m₁ m₂ p q s).toNat 250 := by
  obtain ⟨a1, b1, c1⟩ := r1 s hsn
  obtain ⟨a2, b2, c2⟩ := r2 s hsn
  have l1 := ld2 (k₁ := k₁) (k₂ := ℓ) h1 hℓ e1 es b1 c1 a1 hSW
    (le_trans (by exact_mod_cast Bool.toNat_le (m₁ s)) hW1)
  have l2 := ld2 (k₁ := k₂) (k₂ := ℓ) h2 hℓ e2 es b2 c2 a2 hSW
    (le_trans (by exact_mod_cast Bool.toNat_le (m₂ s)) hW1)
  have mm := mul (flE p hW1 l1) (flE q hW1 l2) (by
    rw [← sr2lkrta_and_toNat]
    exact le_trans (by exact_mod_cast Bool.toNat_le _) hW1)
  rw [← sr2lkrta_and_toNat] at mm
  exact mm.mono (by omega)

set_option maxHeartbeats 4000000 in
/-- **The slot sum with rank-indexed bits.** -/
theorem ssR {ℓ kn k₁ k₂ p q kwo sp sq kx₁ ko₁ a₁ b₁ kx₂ ko₂ a₂ b₂ n A₁ A₂ wo x₁ o₁ x₂ o₂ B : ℕ}
    {m₁ m₂ : ℕ → Bool} (hL : env.length = ℓ)
    (hk : kn < ℓ ∧ k₁ < ℓ ∧ k₂ < ℓ ∧ kwo < ℓ ∧ kx₁ < ℓ ∧ ko₁ < ℓ ∧ kx₂ < ℓ ∧ ko₂ < ℓ)
    (en : env.getD kn 0 = n) (e1 : env.getD k₁ 0 = A₁) (e2 : env.getD k₂ 0 = A₂)
    (ew : env.getD kwo 0 = wo) (ex₁ : env.getD kx₁ 0 = x₁) (eo₁ : env.getD ko₁ 0 = o₁)
    (ex₂ : env.getD kx₂ 0 = x₂) (eo₂ : env.getD ko₂ 0 = o₂)
    (r1 : Sr2lkrtaRow S PB D ν A₁ n fun s => (m₁ s).toNat)
    (r2 : Sr2lkrtaRow S PB D ν A₂ n fun s => (m₂ s).toNat) (hSW : (S : ℤ) ≤ W)
    (hx₁ : x₁ < 2 ^ B) (hx₂ : x₂ < 2 ^ B) (ho₁ : o₁ + n < B) (ho₂ : o₂ + n < B)
    (hwo : wo + n ≤ B) (hW : ((2 ^ (2 * B + 8) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrtaSSR ℓ kn k₁ k₂ p q kwo sp sq kx₁ ko₁ a₁ b₁ kx₂ ko₂ a₂ b₂) env
      (sr2lkrtaSSRv n m₁ m₂ p q wo sp sq x₁ o₁ a₁ b₁ x₂ o₂ a₂ b₂) (sr2lkrtaSSRT n B) := by
  obtain ⟨hkn, hk1, hk2, hkw, hx1, ho1, hx2, ho2⟩ := hk
  have hB1 : 2 ^ B ≤ 2 ^ (2 * B + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hBB : B < 2 ^ B := Nat.lt_two_pow_self
  have hWn : ∀ m : ℕ, m ≤ 2 ^ (2 * B + 8) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have hW1 : (1 : ℤ) ≤ W := hWn 1 Nat.one_le_two_pow
  have hnB : n < B := by omega
  have hnW : (n : ℤ) + 1 ≤ W := by
    have := hWn (n + 1) (by omega); push_cast at this; exact this
  have hp8 : 2 ^ (2 * B + 8) = 2 ^ B * 2 ^ B * 256 := by
    rw [show 2 * B + 8 = B + B + 8 by ring, pow_add, pow_add, show (2 : ℕ) ^ 8 = 256 by norm_num]
  have gl : ∀ s k, k < ℓ → (env ++ [s]).getD k 0 = env.getD k 0 := fun s k hk =>
    sr2lnkrexm_getD_left _ (by omega)
  have gs : ∀ s, (env ++ [s]).getD ℓ 0 = s := fun s => by
    rw [← hL, ← Nat.add_zero env.length, sr2lnkrexm_getD_app]; simp
  have hlen : ∀ s, (env ++ [s]).length = ℓ + 1 := fun s => by simp [hL]
  refine (slotSum (cv := fun s => (sr2lkrtaCd m₁ m₂ p q s).toNat)
    (bv := fun s => (if sr2lkrtaCd m₁ m₂ sp sq s then x₁.testBit (o₁ + sr2lkrtaRk m₁ m₂ a₁ b₁ s)
      else x₂.testBit (o₂ + sr2lkrtaRk m₁ m₂ a₂ b₂ s)).toNat)
    (wv := fun s => wo + sr2lkrtaRk m₁ m₂ p q s) (wB := B)
    (tc := 250) (tbt := 700 + 300 * n + sr2lkrtaTbT B) (tw := 120 + n * 300)
    (by omega) en hnW (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
    (fun s hs => ⟨Bool.toNat_le _, Bool.toNat_le _⟩)
    (fun s hs => by have := sr2lkrta_rk_le m₁ m₂ p q s; omega) (fun s hs => ?_) ?_).mono ?_
  · exact cdE (ℓ := ℓ) (k₁ := k₁) (k₂ := k₂) (by rw [hlen]; omega) (by rw [hlen]; omega) (by rw [hlen]; omega)
      (by rw [gl _ _ hk1, e1]) (by rw [gl _ _ hk2, e2]) (gs s) hs r1 r2 hSW hW1
  · -- the bit
    have hc := cdE (p := sp) (q := sq) (env := env ++ [s]) (ℓ := ℓ) (k₁ := k₁) (k₂ := k₂) (by rw [hlen]; omega)
      (by rw [hlen]; omega) (by rw [hlen]; omega) (by rw [gl _ _ hk1, e1])
      (by rw [gl _ _ hk2, e2]) (gs s) hs r1 r2 hSW hW1
    have hb : ∀ (x o a b : ℕ) (kx ko : ℕ), kx < ℓ → ko < ℓ → env.getD kx 0 = x →
        env.getD ko 0 = o → x < 2 ^ B → o + n < B →
        Sr2lnkrexG W S PB D ν (sr2lkrtaTb (ℓ + 1) (Sr2lnkrexE.v kx)
          (Sr2lnkrexE.add (Sr2lnkrexE.v ko) (sr2lkrtaRkE ℓ (ℓ + 2) k₁ k₂ a b))) (env ++ [s])
          (x.testBit (o + sr2lkrtaRk m₁ m₂ a b s)).toNat (400 + 300 * n + sr2lkrtaTbT B) := by
      intro x o a b kx ko hkx hko hex heo hxB hoB
      have g2 : ∀ k, k < ℓ + 1 → (env ++ [s] ++ [x]).getD k 0 = (env ++ [s]).getD k 0 :=
        fun k hk => sr2lnkrexm_getD_left _ (by rw [hlen]; exact hk)
      have hvx := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [s]) (k := kx)
        (by rw [hlen]; omega) (by rw [gl _ _ hkx, hex]) (hWn x (by omega))
      have hvo := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [s] ++ [x])
        (k := ko) (by simp [hL]; omega) (by rw [g2 _ (by omega), gl _ _ hko, heo]) (hWn o (by omega))
      have hrk := rkE (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [s] ++ [x])
        (ℓ := ℓ) (L := ℓ + 2) (k₁ := k₁) (k₂ := k₂) (γ := a) (δ := b) (n := n) (by simp [hL])
        (by omega) (by omega) (by omega) (by rw [g2 _ (by omega), gl _ _ hk1, e1])
        (by rw [g2 _ (by omega), gl _ _ hk2, e2]) (by rw [g2 _ (by omega), gs]) hs.le r1 r2 hSW hnW
      have hrl := sr2lkrta_rk_le m₁ m₂ a b s
      have had := add hvo hrk (hWn _ (by omega))
      have ht := tb (hlen s) hvx had (hWn _ (by
        have : 2 ^ (o + sr2lkrtaRk m₁ m₂ a b s + 1) ≤ 2 ^ B :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        nlinarith))
      refine ht.mono ?_
      have := sr2lkrta_tbT0_le (x := x) (i := o + sr2lkrtaRk m₁ m₂ a b s) hxB (by omega)
      omega
    have hb1 := hb x₁ o₁ a₁ b₁ kx₁ ko₁ hx1 ho1 ex₁ eo₁ hx₁ ho₁
    have hb2 := hb x₂ o₂ a₂ b₂ kx₂ ko₂ hx2 ho2 ex₂ eo₂ hx₂ ho₂
    have he := eq hc (c (n := 1) hW1) (fun h => hb1) (fun h => hb2)
    have e : (if (sr2lkrtaCd m₁ m₂ sp sq s).toNat = 1 then
        (x₁.testBit (o₁ + sr2lkrtaRk m₁ m₂ a₁ b₁ s)).toNat
        else (x₂.testBit (o₂ + sr2lkrtaRk m₁ m₂ a₂ b₂ s)).toNat) =
        (if sr2lkrtaCd m₁ m₂ sp sq s then x₁.testBit (o₁ + sr2lkrtaRk m₁ m₂ a₁ b₁ s)
          else x₂.testBit (o₂ + sr2lkrtaRk m₁ m₂ a₂ b₂ s)).toNat := by
      cases sr2lkrtaCd m₁ m₂ sp sq s <;> simp
    rw [e] at he
    refine he.mono ?_
    simp only [max_self]
    omega
  · -- the weight
    have hvw := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [s]) (k := kwo)
      (by rw [hlen]; omega) (by rw [gl _ _ hkw, ew]) (hWn wo (by omega))
    have hrk := rkE (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [s])
      (ℓ := ℓ) (L := ℓ + 1) (k₁ := k₁) (k₂ := k₂) (γ := p) (δ := q) (n := n) (hlen s) (by omega) (by omega) (by omega)
      (by rw [gl _ _ hk1, e1]) (by rw [gl _ _ hk2, e2]) (gs s) hs.le r1 r2 hSW hnW
    have hrl := sr2lkrta_rk_le m₁ m₂ p q s
    exact (add hvw hrk (hWn _ (by omega))).mono (by omega)
  · have : 2 ^ (wo + sr2lkrtaRk m₁ m₂ p q s) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num)
      (by have := sr2lkrta_rk_le m₁ m₂ p q s; omega)
    have h1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    have h2 : 2 ^ B + B + 1 ≤ 2 ^ (2 * B + 8) := by rw [hp8]; nlinarith
    have := sr2lkrta_rk_le m₁ m₂ p q s
    exact hWn _ (by omega)
  · have := sr2lkrta_ssrv_le n m₁ m₂ p q wo sp sq x₁ o₁ a₁ b₁ x₂ o₂ a₂ b₂ B hwo
    unfold sr2lkrtaSSRv at this
    exact hWn _ (by
      have : n * 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul_right _ (by omega)
      rw [hp8]; omega)
  · unfold sr2lkrtaSSRT
    have : n * (250 + (700 + 300 * n + sr2lkrtaTbT B) + (120 + n * 300) + 30 * B + 200) ≤
        n * (2000 + 900 * n + 30 * B + sr2lkrtaTbT B) := Nat.mul_le_mul_left _ (by nlinarith)
    omega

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
# W16(a) affine kind RAM, wTups: binary search as an expression (`ModSr2LayAffineKindRamTuBs`)

Prefix `sr2lake3`. Generic. For a nondecreasing table `off` (in memory at `A`, entries `0 … m`)
with `off 0 ≤ g`, the expression `sr2lake3BsE ℓ kA km kg` computes
`Nat.findGreatest (off · ≤ g) m`, the last entry `≤ g` (binary lifting over `L = log₂ m + 1`
bits, `O(log² m)` steps).

* math: `sr2lake3BsIt` (the accumulator), **`sr2lake3_bs_eq`**;
* rule: **`Sr2lnkrexG.bs`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Math -/

/-- One step of the binary lifting: try to add `2^(L − 1 − j)`. -/
def sr2lake3BsStep (off : ℕ → ℕ) (m g L j a : ℕ) : ℕ :=
  if m < a + 2 ^ (L - 1 - j) then a else if g < off (a + 2 ^ (L - 1 - j)) then a
  else a + 2 ^ (L - 1 - j)

/-- The accumulator after `j` steps. -/
def sr2lake3BsIt (off : ℕ → ℕ) (m g L : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => sr2lake3BsStep off m g L j (sr2lake3BsIt off m g L j)

theorem sr2lake3_bs_inv (off : ℕ → ℕ) (hmono : Monotone off) {m g L : ℕ} (h0 : off 0 ≤ g)
    (hmL : m < 2 ^ L) :
    ∀ j ≤ L, sr2lake3BsIt off m g L j =
      Nat.findGreatest (fun c => off c ≤ g) m / 2 ^ (L - j) * 2 ^ (L - j) := by
  set cs := Nat.findGreatest (fun c => off c ≤ g) m with hcs
  have hcm : cs ≤ m := Nat.findGreatest_le m
  have hP : off cs ≤ g := Nat.findGreatest_spec (P := fun c => off c ≤ g) (Nat.zero_le m) h0
  have hmax : ∀ k, cs < k → k ≤ m → ¬ off k ≤ g := fun k h1 h2 =>
    Nat.findGreatest_is_greatest (P := fun c => off c ≤ g) h1 h2
  intro j hj
  induction j with
  | zero =>
    simp only [sr2lake3BsIt, Nat.sub_zero]
    rw [Nat.div_eq_of_lt (by omega)]; simp
  | succ j ih =>
    have ih := ih (by omega)
    simp only [sr2lake3BsIt]
    rw [ih]
    set s := 2 ^ (L - 1 - j) with hs
    have e2 : 2 ^ (L - j) = 2 * s := by
      rw [hs, ← pow_succ']; congr 1; omega
    have e1 : 2 ^ (L - (j + 1)) = s := by rw [hs]; congr 1; omega
    rw [e2, e1]
    have hs0 : 0 < s := by positivity
    set q := cs / s with hq
    have hq2 : cs / (2 * s) = q / 2 := by
      rw [hq, Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [hq2]
    have hd := Nat.div_add_mod cs s
    have hml := Nat.mod_lt cs hs0
    have hd2 := Nat.div_add_mod q 2
    have hm2 := Nat.mod_lt q (show 0 < 2 by norm_num)
    have ea : q / 2 * (2 * s) = (q / 2 * 2) * s := by ring
    have hqs : q * s ≤ cs := by rw [hq]; exact Nat.div_mul_le_self cs s
    have hqs2 : cs < (q + 1) * s := by
      have := Nat.lt_mul_div_succ cs hs0; rw [← hq] at this; linarith
    rw [ea]
    unfold sr2lake3BsStep
    rw [← hs]
    rcases Nat.lt_or_ge cs (q / 2 * 2 * s + s) with hlt | hge
    · -- the bit is 0
      have hq0 : q % 2 = 0 := by
        by_contra hne
        have : q % 2 = 1 := by omega
        have e : q * s = q / 2 * 2 * s + s := by
          conv_lhs => rw [show q = q / 2 * 2 + 1 by omega]
          ring
        omega
      have hqe : q / 2 * 2 = q := by omega
      have res : (if m < q / 2 * 2 * s + s then q / 2 * 2 * s
          else if g < off (q / 2 * 2 * s + s) then q / 2 * 2 * s else q / 2 * 2 * s + s) =
          q / 2 * 2 * s := by
        split_ifs with h1 h2
        · rfl
        · rfl
        · exact absurd (not_lt.1 h2) (hmax _ hlt (by omega))
      rw [res, hqe]
    · -- the bit is 1
      have hq1 : q % 2 = 1 := by
        by_contra hne
        have : q % 2 = 0 := by omega
        have e : (q + 1) * s = q / 2 * 2 * s + s := by
          conv_lhs => rw [show q = q / 2 * 2 by omega]
          ring
        omega
      have hqe : q / 2 * 2 * s + s = q * s := by
        have : q = q / 2 * 2 + 1 := by omega
        conv_rhs => rw [this]
        ring
      have hle : q / 2 * 2 * s + s ≤ m := by omega
      have hoff : off (q / 2 * 2 * s + s) ≤ g := le_trans (hmono hge) hP
      rw [if_neg (by omega), if_neg (by omega), hqe]

/-- **Binary search.** -/
theorem sr2lake3_bs_eq (off : ℕ → ℕ) (hmono : Monotone off) {m g L : ℕ} (h0 : off 0 ≤ g)
    (hmL : m < 2 ^ L) :
    sr2lake3BsIt off m g L L = Nat.findGreatest (fun c => off c ≤ g) m := by
  rw [sr2lake3_bs_inv off hmono h0 hmL L le_rfl]; simp

theorem sr2lake3_bsIt_le (off : ℕ → ℕ) (m g L : ℕ) : ∀ j, sr2lake3BsIt off m g L j ≤ m
  | 0 => Nat.zero_le _
  | j + 1 => by
    have := sr2lake3_bsIt_le off m g L j
    simp only [sr2lake3BsIt, sr2lake3BsStep]
    split_ifs with h1 <;> omega

/-! ## 2. The expression -/

/-- The step of the binary search (after `L`; `j`, the accumulator and `2^(L−1−j)` at
`ℓ + 1, ℓ + 2, ℓ + 3`). -/
def sr2lake3BsBody (ℓ kA km kg : ℕ) : Sr2lnkrexE :=
  lett (pow2 (sub (sub (v ℓ) (c 1)) (v (ℓ + 1))))
    (lt (v km) (add (v (ℓ + 2)) (v (ℓ + 3))) (v (ℓ + 2))
      (lt (v kg) (ld (add (v kA) (add (v (ℓ + 2)) (v (ℓ + 3))))) (v (ℓ + 2))
        (add (v (ℓ + 2)) (v (ℓ + 3)))))

/-- **Binary search**: `kA` table base, `km` last index `m`, `kg` target (levels of `env`,
length `ℓ`). -/
def sr2lake3BsE (ℓ kA km kg : ℕ) : Sr2lnkrexE :=
  lett (add (log2 (v km)) (c 1)) (red .fold (v ℓ) (c 0) (sr2lake3BsBody ℓ kA km kg))

/-- Time bound of the binary search. -/
def sr2lake3BsT (m : ℕ) : ℕ := 200 + srLog2Steps m + (Nat.log2 m + 1) * (600 + 30 * Nat.log2 m)

theorem sr2lake3_pow_log2_le (m : ℕ) : 2 ^ Nat.log2 m ≤ m + 1 := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0; simp
  · have := Nat.log2_self_le (n := m) (by omega); omega

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 2000000 in
/-- **The binary search rule.** -/
theorem bs {ℓ kA km kg A m g : ℕ} (off : ℕ → ℕ) (hℓ : env.length = ℓ) (hA : kA < ℓ)
    (hm : km < ℓ) (hg : kg < ℓ) (eA : env.getD kA 0 = A) (em : env.getD km 0 = m)
    (eg : env.getD kg 0 = g)
    (htab : ∀ c ≤ m, ν (A + c) = (off c : ℤ) ∧ A + c < S ∧ (A + c < PB ∨ PB + D ≤ A + c) ∧
      (off c : ℤ) ≤ W)
    (hSW : (S : ℤ) ≤ W) (hW : ((4 * (m + g) + 8 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lake3BsE ℓ kA km kg) env
      (sr2lake3BsIt off m g (Nat.log2 m + 1) (Nat.log2 m + 1)) (sr2lake3BsT m) := by
  subst hℓ
  set ℓ := env.length with hℓ
  set L := Nat.log2 m + 1 with hL
  have hWn : ∀ n : ℕ, n ≤ 4 * (m + g) + 8 → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have hpl := sr2lake3_pow_log2_le m
  -- `L`
  have vm := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hm em (hWn m (by omega))
  have lg := log2 vm (by have := hWn m (by omega); push_cast; omega)
  have aL := add lg (c (n := 1) (env := env) (hWn 1 (by omega)))
    (hWn _ (by have := Nat.log2_le_self m; omega))
  -- the loop
  set e1 := env ++ [L] with he1
  have hl1 : e1.length = ℓ + 1 := by simp [he1, hℓ]
  have g1 : ∀ k < ℓ, e1.getD k 0 = env.getD k 0 := fun k hk => sr2lnkrexm_getD_left _ hk
  have gL : e1.getD ℓ 0 = L := by
    rw [he1, ← Nat.add_zero ℓ, hℓ, sr2lnkrexm_getD_app]; simp
  have vL := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega : ℓ < e1.length) gL
    (hWn L (by have := Nat.log2_le_self m; omega))
  have hLW : (L : ℤ) + 1 ≤ W := by
    have := hWn (L + 1) (by have := Nat.log2_le_self m; omega); push_cast at this; exact this
  have hIt := sr2lake3_bsIt_le off m g L
  have hstep : ∀ j < L, Sr2lnkrexG W S PB D ν (sr2lake3BsBody ℓ kA km kg)
      (sr2lnkrexBE Sr2lnkrexK.fold e1 j (sr2lake3BsIt off m g L j))
      (sr2lake3BsIt off m g L (j + 1)) (550 + 30 * Nat.log2 m) := by
    intro j hj
    unfold sr2lake3BsBody
    set a := sr2lake3BsIt off m g L j with ha
    have hs : 2 ^ (L - 1 - j) ≤ m + 1 := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hpl
    have hsl : L - 1 - j ≤ Nat.log2 m := by omega
    have ham : a ≤ m := hIt j
    set e2 := sr2lnkrexBE Sr2lnkrexK.fold e1 j a with he2
    have e2eq : e2 = env ++ [L, j, a] := by simp [he2, he1, sr2lnkrexBE]
    have hl2 : e2.length = ℓ + 3 := by rw [e2eq]; simp [hℓ]
    have g2 : ∀ k < ℓ, e2.getD k 0 = env.getD k 0 := fun k hk => by
      rw [e2eq]; exact sr2lnkrexm_getD_left _ hk
    have g2L : ∀ t, e2.getD (ℓ + t) 0 = [L, j, a].getD t 0 := fun t => by
      rw [e2eq, hℓ, sr2lnkrexm_getD_app]
    have vl := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega : ℓ < e2.length)
      (by simpa using g2L 0) (hWn L (by have := Nat.log2_le_self m; omega))
    have vj := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega : ℓ + 1 < e2.length)
      (by simpa using g2L 1) (hWn j (by have := Nat.log2_le_self m; omega))
    have sb := sub (sub vl (c (hWn 1 (by omega)))) vj
    have pw := pow2 sb (hWn _ (by have := Nat.log2_le_self m; simp only [Nat.sub_sub] at hs hsl ⊢; omega))
    set e3 := e2 ++ [2 ^ (L - 1 - j)] with he3
    have hl3 : e3.length = ℓ + 4 := by simp [he3, hl2]
    have g3 : ∀ k < ℓ, e3.getD k 0 = env.getD k 0 := fun k hk => by
      rw [he3, sr2lnkrexm_getD_left _ (by omega)]; exact g2 k hk
    have g3a : e3.getD (ℓ + 2) 0 = a := by
      rw [he3, sr2lnkrexm_getD_left _ (by omega), g2L]; rfl
    have g3s : e3.getD (ℓ + 3) 0 = 2 ^ (L - 1 - j) := by
      rw [he3, show ℓ + 3 = e2.length + 0 by omega, sr2lnkrexm_getD_app]; rfl
    have va := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega : ℓ + 2 < e3.length) g3a
      (hWn a (by omega))
    have vs := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega : ℓ + 3 < e3.length) g3s
      (hWn _ (by omega))
    have vm3 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega : km < e3.length)
      (by rw [g3 km hm, em]) (hWn m (by omega))
    have vg3 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega : kg < e3.length)
      (by rw [g3 kg hg, eg]) (hWn g (by omega))
    have vA3 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega : kA < e3.length)
      (by rw [g3 kA hA, eA]) (le_trans (by
        have := (htab 0 (by omega)).2.1; exact_mod_cast (show A ≤ S by omega)) hSW)
    have as := add va vs (hWn _ (by omega))
    have body := lt vm3 as (p := Sr2lnkrexE.v (ℓ + 2)) (fun _ => va) (fun hle => by
      have hle' : a + 2 ^ (L - 1 - j) ≤ m := by omega
      obtain ⟨t1, t2, t3, t4⟩ := htab _ hle'
      have ad := add vA3 as (le_trans (by exact_mod_cast t2.le) hSW)
      have ldd := ldv ad t2 t3 t1 t4
      exact lt vg3 ldd (p := Sr2lnkrexE.v (ℓ + 2)) (fun _ => va) (fun _ => as))
    have st := lett pw body
    have hval : (if m < a + 2 ^ (L - 1 - j) then a else
        if g < off (a + 2 ^ (L - 1 - j)) then a else a + 2 ^ (L - 1 - j)) =
        sr2lake3BsIt off m g L (j + 1) := by
      simp only [sr2lake3BsIt, sr2lake3BsStep, ← ha]
    rw [hval] at st
    refine st.mono ?_
    have : 30 * (L - 1 - j) ≤ 30 * Nat.log2 m := by omega
    omega

  have lp := red (k := Sr2lnkrexK.fold) (sr2lake3BsIt off m g L) (c (hWn 0 (by omega))) vL hLW rfl
    (tb := 550 + 30 * Nat.log2 m) (fun j hj => ⟨_, hstep j hj, rfl, hWn _ (by have := hIt (j + 1); omega)⟩)
  refine (lett aL lp).mono ?_
  unfold sr2lake3BsT; nlinarith

end Sr2lnkrexG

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
# Nested kind RAM, wTups front end: decode an index by binary search (`ModSr2LayNestedKindRamTuDc`)

Prefix `sr2lnkrtTuDc`. Generic.

For a nondecreasing prefix table `off` with `off 0 = 0` (entries `0 … m` at `A`) and a target
`g < off m`, the combinator `sr2lnkrtTuDcE ℓ kA km kg b` pushes the block index
`τ = sr2lnkrtTuDcT off m g` (level `ℓ`, the last `c ≤ m` with `off c ≤ g`) and the remainder
`g − off τ` (level `ℓ + 1`), then runs `b`. **`Sr2lnkrexG.sr2lnkrtTuDc`**; the facts
`τ < m`, `off τ ≤ g < off (τ + 1)` are **`sr2lnkrtTuDc_spec`**.
Used for the items (`off` = IB), the JOF table (`off` = PJ) and the staged words (`off` = RB).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- Binary search, then the remainder. -/
def sr2lnkrtTuDcE (ℓ kA km kg : ℕ) (b : Sr2lnkrexE) : Sr2lnkrexE :=
  lett (sr2lake3BsE ℓ kA km kg) (lett (sub (v kg) (ld (add (v kA) (v ℓ)))) b)

/-- The block of `g`. -/
def sr2lnkrtTuDcT (off : ℕ → ℕ) (m g : ℕ) : ℕ := Nat.findGreatest (fun c => off c ≤ g) m

theorem sr2lnkrtTuDc_spec {off : ℕ → ℕ} (h0 : off 0 = 0) {m g : ℕ}
    (hg : g < off m) :
    sr2lnkrtTuDcT off m g < m ∧ off (sr2lnkrtTuDcT off m g) ≤ g ∧
      g < off (sr2lnkrtTuDcT off m g + 1) := by
  have hP0 : off 0 ≤ g := by omega
  have hs : off (sr2lnkrtTuDcT off m g) ≤ g :=
    Nat.findGreatest_spec (P := fun c => off c ≤ g) (Nat.zero_le m) hP0
  have hle : sr2lnkrtTuDcT off m g ≤ m := Nat.findGreatest_le (P := fun c => off c ≤ g) m
  have hlt : sr2lnkrtTuDcT off m g < m := by
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · rw [h] at hs; omega
  refine ⟨hlt, hs, ?_⟩
  by_contra hc
  exact Nat.findGreatest_is_greatest (P := fun c => off c ≤ g)
    (Nat.lt_succ_self _) (Nat.succ_le_of_lt hlt) (Nat.le_of_not_lt hc)

/-- The block is determined by the bracket. -/
theorem sr2lnkrtTuDc_eq {off : ℕ → ℕ} (hmono : Monotone off) {m g τ : ℕ} (hτ : τ < m)
    (h1 : off τ ≤ g) (h2 : g < off (τ + 1)) : sr2lnkrtTuDcT off m g = τ := by
  unfold sr2lnkrtTuDcT
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hτ.le, fun _ => h1, fun n' hn' _ hP => ?_⟩
  have := hmono (show τ + 1 ≤ n' by omega)
  omega

/-- The time of the decode prefix (without the body). -/
def sr2lnkrtTuDcTm (m : ℕ) : ℕ := sr2lake3BsT m + 150

theorem sr2lnkrtTuDc_tm_mono {m m' : ℕ} (h : m ≤ m') : sr2lnkrtTuDcTm m ≤ sr2lnkrtTuDcTm m' := by
  unfold sr2lnkrtTuDcTm sr2lake3BsT srLog2Steps
  have h1 : Nat.log2 m ≤ Nat.log2 m' := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp
    · exact (Nat.le_log2 (by omega)).2 (le_trans (Nat.log2_self_le (by omega)) h)
  have : (Nat.log2 m + 1) * (600 + 30 * Nat.log2 m) ≤ (Nat.log2 m' + 1) * (600 + 30 * Nat.log2 m') :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 2000000 in
/-- **The decode rule.** -/
theorem sr2lnkrtTuDc {ℓ kA km kg A m g : ℕ} (off : ℕ → ℕ) (hmono : Monotone off)
    (h0 : off 0 = 0) (hℓ : env.length = ℓ) (hA : kA < ℓ) (hm : km < ℓ) (hg : kg < ℓ)
    (eA : env.getD kA 0 = A) (em : env.getD km 0 = m) (eg : env.getD kg 0 = g)
    (htab : ∀ c ≤ m, ν (A + c) = (off c : ℤ) ∧ A + c < S ∧ (A + c < PB ∨ PB + D ≤ A + c) ∧
      (off c : ℤ) ≤ W)
    (hSW : (S : ℤ) ≤ W) (hW : ((4 * (m + g) + 8 : ℕ) : ℤ) ≤ W)
    {b : Sr2lnkrexE} {y tb : ℕ}
    (hb : Sr2lnkrexG W S PB D ν b
      (env ++ [sr2lnkrtTuDcT off m g, g - off (sr2lnkrtTuDcT off m g)]) y tb) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuDcE ℓ kA km kg b) env y (sr2lnkrtTuDcTm m + tb) := by
  have hbs := Sr2lnkrexG.bs (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) off hℓ hA
    hm hg eA em eg htab hSW hW
  rw [sr2lake3_bs_eq off hmono (by omega) Nat.lt_log2_self] at hbs
  set T := sr2lnkrtTuDcT off m g with hT
  have hTm : T ≤ m := Nat.findGreatest_le (P := fun c => off c ≤ g) m
  obtain ⟨t1, t2, -, t4⟩ := htab T hTm
  have hgW : (g : ℤ) ≤ W := le_trans (by exact_mod_cast (show g ≤ 4 * (m + g) + 8 by omega)) hW
  have hAT : ((A + T : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast t2.le) hSW
  set e1 := env ++ [T] with he1
  have hl1 : e1.length = ℓ + 1 := by simp [he1, hℓ]
  have vg := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega : kg < e1.length)
    (by rw [he1, sr2lnkrexm_getD_left _ (by omega), eg]) hgW
  have vA := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega : kA < e1.length)
    (by rw [he1, sr2lnkrexm_getD_left _ (by omega), eA])
    (le_trans (by exact_mod_cast (show A ≤ A + T by omega)) hAT)
  have vT := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega : ℓ < e1.length)
    (by rw [he1, ← hℓ, ← Nat.add_zero env.length, sr2lnkrexm_getD_app])
    (le_trans (by exact_mod_cast (show T ≤ A + T by omega)) hAT)
  have lo := ldv (add vA vT hAT) t2 (by have := (htab T hTm).2.2.1; exact this) t1 t4
  have sb := sub vg lo
  have he2 : e1 ++ [g - off T] = env ++ [T, g - off T] := by simp [he1]
  rw [← he2] at hb
  have r := lett hbs (lett sb hb)
  unfold sr2lnkrtTuDcE
  exact r.mono (by unfold sr2lnkrtTuDcTm; omega)

end Sr2lnkrexG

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
# Nested kind RAM, wTups front end: the edge-word prefix (`ModSr2LayNestedKindRamTuSrRw`)

Prefix `sr2lnkrtTuSrRw`. Generic.

`sr2lnkrtTuSrRwE kE kP kD kN kq b` (levels: `kE` = EDG, `kP` = POOL, `kD` = DWE, `kN` = nW,
`kq` = the edge index `q`) pushes the five words of edge `q` of the wEdges table
(`EDG + 1 + 5q + f`: `v', j, v, a, τ`), then `a₁ = POOL[j]`, then `DW = DWE + q·nW` (the staged
donor words of the edge), at levels `ℓ … ℓ + 6`, and runs `b`. **`Sr2lnkrexG.sr2lnkrtTuSrRw`**.
`sr2lnkrtTuSrRwQE kR kτ b` first pushes `q = REP[τ]` (the representative edge of tuple `τ`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- Word `f` of edge `q`. -/
def sr2lnkrtTuSrRwA (kE kq f : ℕ) : Sr2lnkrexE :=
  ld (add (add (add (v kE) (c 1)) (mul (c 5) (v kq))) (c f))

/-- **The edge-word prefix** (`ℓ` = length of the environment). -/
def sr2lnkrtTuSrRwE (ℓ kE kP kD kN kq : ℕ) (b : Sr2lnkrexE) : Sr2lnkrexE :=
  lett (sr2lnkrtTuSrRwA kE kq 0) (lett (sr2lnkrtTuSrRwA kE kq 1) (lett (sr2lnkrtTuSrRwA kE kq 2)
    (lett (sr2lnkrtTuSrRwA kE kq 3) (lett (sr2lnkrtTuSrRwA kE kq 4)
      (lett (ld (add (v kP) (v (ℓ + 1)))) (lett (add (v kD) (mul (v kq) (v kN))) b))))))


namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem sr2lnkrtTuSrRw_a {kE kq f EDG q y : ℕ} (xs : List ℕ) (hE : kE < env.length)
    (hq : kq < env.length) (eE : env.getD kE 0 = EDG) (eq : env.getD kq 0 = q)
    (hA : EDG + 1 + 5 * q + f < PB) (hPS : PB ≤ S) (hSW : (S : ℤ) ≤ W) (hW8 : (8 : ℤ) ≤ W)
    (hy : ν (EDG + 1 + 5 * q + f) = y) (hyW : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuSrRwA kE kq f) (env ++ xs) y 160 := by
  have hWn : ∀ x < PB, (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast (show x ≤ S by omega)) hSW
  have vE := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ xs) (k := kE)
    (by simp; omega) (by rw [sr2lnkrexm_getD_left _ hE, eE]) (hWn EDG (by omega))
  have vq := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ xs) (k := kq)
    (by simp; omega) (by rw [sr2lnkrexm_getD_left _ hq, eq]) (hWn q (by omega))
  have a1 := add vE (c (by omega : ((1 : ℕ) : ℤ) ≤ W)) (hWn _ (by omega))
  have a2 := add a1 (mul (c (by omega : ((5 : ℕ) : ℤ) ≤ W)) vq (hWn _ (by omega))) (hWn _ (by omega))
  have a3 := add a2 (c (hWn f (by omega))) (hWn _ hA)
  unfold sr2lnkrtTuSrRwA
  exact (ldv a3 (by omega) (Or.inl hA) hy hyW).mono (by omega)

set_option maxHeartbeats 4000000 in
/-- **The edge-word prefix rule.** -/
theorem sr2lnkrtTuSrRw {ℓ kE kP kD kN kq EDG POOL DWE nW q a1 : ℕ} (w : ℕ → ℕ)
    (hℓ : env.length = ℓ) (hE : kE < ℓ) (hP : kP < ℓ) (hD : kD < ℓ) (hN : kN < ℓ) (hq : kq < ℓ)
    (eE : env.getD kE 0 = EDG) (eP : env.getD kP 0 = POOL) (eD : env.getD kD 0 = DWE)
    (eN : env.getD kN 0 = nW) (eq : env.getD kq 0 = q)
    (hed : ∀ f < 5, ν (EDG + 1 + 5 * q + f) = (w f : ℤ) ∧ EDG + 1 + 5 * q + f < PB)
    (hpool : ν (POOL + w 1) = (a1 : ℤ) ∧ POOL + w 1 < PB) (hPS : PB ≤ S) (hSW : (S : ℤ) ≤ W)
    (hW8 : (8 : ℤ) ≤ W)
    (hwW : ∀ f < 5, (w f : ℤ) ≤ W) (ha1 : (a1 : ℤ) ≤ W) (hnW : (nW : ℤ) ≤ W) (hDW : ((DWE + q * nW : ℕ) : ℤ) ≤ W)
    {b : Sr2lnkrexE} {y tb : ℕ}
    (hb : Sr2lnkrexG W S PB D ν b (env ++ [w 0, w 1, w 2, w 3, w 4, a1, DWE + q * nW]) y tb) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuSrRwE ℓ kE kP kD kN kq b) env y (tb + 1100) := by
  subst hℓ
  have hWn : ∀ x < PB, (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast (show x ≤ S by omega)) hSW
  have R : ∀ f < 5, ∀ xs : List ℕ, Sr2lnkrexG W S PB D ν (sr2lnkrtTuSrRwA kE kq f) (env ++ xs) (w f) 160 :=
    fun f hf xs => sr2lnkrtTuSrRw_a xs hE hq eE eq (hed f hf).2 hPS hSW hW8 (hed f hf).1 (hwW f hf)
  -- DW
  set E6 := env ++ [w 0, w 1, w 2, w 3, w 4, a1] with hE6
  have gD := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E6) (k := kD)
    (by simp [hE6]; omega) (by rw [hE6, sr2lnkrexm_getD_left _ hD, eD])
    (le_trans (by exact_mod_cast (Nat.le_add_right DWE (q * nW))) hDW)
  have gq := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E6) (k := kq)
    (by simp [hE6]; omega) (by rw [hE6, sr2lnkrexm_getD_left _ hq, eq]) (hWn q (by
      have := (hed 0 (by omega)).2; omega))
  have gN := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E6) (k := kN)
    (by simp [hE6]; omega) (by rw [hE6, sr2lnkrexm_getD_left _ hN, eN]) hnW
  have gDW := add gD (mul gq gN (le_trans (by exact_mod_cast (Nat.le_add_left (q * nW) DWE)) hDW))
    hDW
  have s6 := lett gDW (show Sr2lnkrexG W S PB D ν b (E6 ++ [DWE + q * nW]) y tb by
    rw [hE6]; simpa using hb)
  -- a₁
  set E5 := env ++ [w 0, w 1, w 2, w 3, w 4] with hE5
  have gP := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E5) (k := kP)
    (by simp [hE5]; omega) (by rw [hE5, sr2lnkrexm_getD_left _ hP, eP]) (hWn POOL (by
      have := hpool.2; omega))
  have gj := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E5) (k := env.length + 1)
    (by simp [hE5]) (by rw [hE5, sr2lnkrexm_getD_app]; rfl) (hwW 1 (by omega))
  have ga := ldv (add gP gj (hWn _ hpool.2)) (by have := hpool.2; omega) (Or.inl hpool.2)
    hpool.1 ha1
  have s5 := lett ga (show Sr2lnkrexG W S PB D ν _ (E5 ++ [a1]) y _ by
    rw [hE5, show (env ++ [w 0, w 1, w 2, w 3, w 4]) ++ [a1] = E6 by rw [hE6]; simp]; exact s6)
  have s4 := lett (R 4 (by omega) [w 0, w 1, w 2, w 3]) (show Sr2lnkrexG W S PB D ν _
    ((env ++ [w 0, w 1, w 2, w 3]) ++ [w 4]) y _ by
      rw [show (env ++ [w 0, w 1, w 2, w 3]) ++ [w 4] = E5 by rw [hE5]; simp]; exact s5)
  have s3 := lett (R 3 (by omega) [w 0, w 1, w 2]) (show Sr2lnkrexG W S PB D ν _
    ((env ++ [w 0, w 1, w 2]) ++ [w 3]) y _ by simpa using s4)
  have s2 := lett (R 2 (by omega) [w 0, w 1]) (show Sr2lnkrexG W S PB D ν _
    ((env ++ [w 0, w 1]) ++ [w 2]) y _ by simpa using s3)
  have s1 := lett (R 1 (by omega) [w 0]) (show Sr2lnkrexG W S PB D ν _
    ((env ++ [w 0]) ++ [w 1]) y _ by simpa using s2)
  have s0 := lett (R 0 (by omega) []) (show Sr2lnkrexG W S PB D ν _
    ((env ++ []) ++ [w 0]) y _ by simpa using s1)
  rw [List.append_nil] at s0
  unfold sr2lnkrtTuSrRwE
  exact s0.mono (by omega)


end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

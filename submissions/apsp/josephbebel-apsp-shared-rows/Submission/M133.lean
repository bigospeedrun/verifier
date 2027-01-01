module

public import Submission.M132
public import Submission.M53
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
# W16(d) nested kind RAM: expression macros (`ModSr2LayNestedKindRamPeExM`)

Prefix `sr2lnkrexm`. Family-agnostic macros over the expression language of
ModSr2LayNestedKindRamPeEx, each with a rule of the calculus `Sr2lnkrexG`
(ModSr2LayNestedKindRamPeExG). A macro takes the current environment length `ℓ`; its expression
arguments are evaluated at the environment lengths stated in its rule.

* `sr2lnkrexmVat`: a variable with a known value.
* `sr2lnkrexmMd ℓ a b` = `a % b` (`b` written at length `ℓ + 1`).
* `sr2lnkrexmLdiv ℓ a b` = `a / b` by binary long division (`O(log² a)` steps, word
  `16 (a + b + 2)`), `b` written at length `ℓ + 1`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

/-- A variable with a known value. -/
theorem vat {k y : ℕ} (hk : k < env.length) (hy : env.getD k 0 = y) (h : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.v k) env y 15 := by
  subst hy; exact v hk h

end Sr2lnkrexG

theorem sr2lnkrexm_getD_app (env xs : List ℕ) (k : ℕ) :
    (env ++ xs).getD (env.length + k) 0 = xs.getD k 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega

theorem sr2lnkrexm_getD_left {env : List ℕ} (xs : List ℕ) {k : ℕ} (hk : k < env.length) :
    (env ++ xs).getD k 0 = env.getD k 0 := List.getD_append _ _ _ _ hk

/-! ## 1. Remainder -/

/-- `a % b`: `b` is written at length `ℓ + 1`. -/
def sr2lnkrexmMd (ℓ : ℕ) (a b : Sr2lnkrexE) : Sr2lnkrexE :=
  lett a (lett b (sub (v ℓ) (mul (v (ℓ + 1)) (Sr2lnkrexE.div (v ℓ) (v (ℓ + 1))))))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem md {a b : Sr2lnkrexE} {x y ta tb : ℕ} (hℓ : env.length = ℓ)
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hb : Sr2lnkrexG W S PB D ν b (env ++ [x]) y tb)
    (hy : 1 ≤ y) (hW : ((x + y + 1 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexmMd ℓ a b) env (x % y)
      (ta + tb + 200 + srDivNatSteps x y) := by
  subst hℓ
  have hx : (x : ℤ) ≤ W := by have := hW; push_cast at this; omega
  have hy' : (y : ℤ) ≤ W := by have := hW; push_cast at this; omega
  have e : ((env ++ [x]) ++ [y]) = env ++ [x, y] := by simp
  have v0 : Sr2lnkrexG W S PB D ν (.v env.length) ((env ++ [x]) ++ [y]) x 15 :=
    vat (by simp) (by rw [e, ← Nat.add_zero env.length, sr2lnkrexm_getD_app]; simp) hx
  have v1 : Sr2lnkrexG W S PB D ν (.v (env.length + 1)) ((env ++ [x]) ++ [y]) y 15 :=
    vat (by simp) (by rw [e, sr2lnkrexm_getD_app]; simp) hy'
  have hd := div v0 v1 hy hW
  have hm := mul v1 hd (by
    exact le_trans (by exact_mod_cast (show y * (x / y) ≤ x by
      rw [mul_comm]; exact Nat.div_mul_le_self x y)) hx)
  have hs := sub v0 hm
  rw [← Nat.mod_eq_sub_mul_div] at hs
  exact (lett ha (lett hb hs)).mono (by omega)

end Sr2lnkrexG

/-! ## 2. Long division -/

theorem sr2lnkrexm_ldiv_step (x y k : ℕ) (hy : 0 < y) :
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
def sr2lnkrexmQ (x y L j : ℕ) : ℕ := x / (y * 2 ^ (L - j))

/-- **Long division** `a / b` (`b` written at length `ℓ + 1`). -/
def sr2lnkrexmLdiv (ℓ : ℕ) (a b : Sr2lnkrexE) : Sr2lnkrexE :=
  lett a (lett b (lett (sub (add (Sr2lnkrexE.log2 (v ℓ)) (c 2)) (Sr2lnkrexE.log2 (v (ℓ + 1))))
    (red .fold (v (ℓ + 2)) (c 0)
    (add (mul (c 2) (v (ℓ + 4)))
      (Sr2lnkrexE.lt (v ℓ) (mul (mul (add (mul (c 2) (v (ℓ + 4))) (c 1)) (v (ℓ + 1)))
          (pow2 (sub (sub (v (ℓ + 2)) (v (ℓ + 3))) (c 1))))
        (c 0) (c 1))))))

/-- The time bound of long division (after the arguments). -/
def sr2lnkrexmLdT (x y : ℕ) : ℕ :=
  400 + srLog2Steps x + srLog2Steps y + (Nat.log2 x + 2) * (30 * Nat.log2 x + 700)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 2000000 in
theorem ldiv {a b : Sr2lnkrexE} {x y ta tb : ℕ} (hℓ : env.length = ℓ)
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hb : Sr2lnkrexG W S PB D ν b (env ++ [x]) y tb)
    (hy : 1 ≤ y) (hW : ((16 * (x + y + 2) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLdiv ℓ a b) env (x / y) (ta + tb + sr2lnkrexmLdT x y) := by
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
    vat (by simp [hℓ]) (by simp [hℓ]) (hWn x (by nlinarith))
  have v1 : Sr2lnkrexG W S PB D ν (.v (ℓ + 1)) ((env ++ [x]) ++ [y]) y 15 :=
    vat (by simp [hℓ]) (by simp [hℓ]) (hWn y (by omega))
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
  set It : ℕ → ℕ := sr2lnkrexmQ x y L with hIt
  have hIt0 : It 0 = 0 := by
    simp only [hIt, sr2lnkrexmQ, Nat.sub_zero]
    exact Nat.div_eq_of_lt hxL
  have hItL : It L = x / y := by simp [hIt, sr2lnkrexmQ]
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
      rw [e3, hℓ, sr2lnkrexm_getD_app]; simp
    have hn : Sr2lnkrexG W S PB D ν (.v (ℓ + 2)) env3 L 15 :=
      vat (by rw [hl3]; omega) hg2 (hWn L (by nlinarith))
    refine red It hz hn (by exact_mod_cast hWn (L + 1) (by nlinarith)) hIt0 fun j hj => ?_
    set a := It j with ha
    have hstep := sr2lnkrexm_ldiv_step x y (L - j - 1) hy
    rw [show L - j - 1 + 1 = L - j by omega] at hstep
    have hIt1 : It (j + 1) = 2 * a + (if x < (2 * a + 1) * y * 2 ^ (L - j - 1) then 0 else 1) := by
      rw [ha]; simp only [hIt, sr2lnkrexmQ]; rw [hstep, show L - (j + 1) = L - j - 1 by omega]
    set envb := sr2lnkrexBE .fold env3 j a with hb'
    have eb : envb = env ++ [x, y, L, j, a] := by simp [hb', sr2lnkrexBE, e3]
    have hlb : envb.length = ℓ + 5 := by simp [eb, hℓ]
    have gv : ∀ k (val : ℕ), k < 5 → [x, y, L, j, a].getD k 0 = val → (val : ℤ) ≤ W →
        Sr2lnkrexG W S PB D ν (.v (ℓ + k)) envb val 15 := fun k val hk hv hW' =>
      vat (by rw [hlb]; omega) (by rw [eb, hℓ, sr2lnkrexm_getD_app]; exact hv) hW'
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
  unfold sr2lnkrexmLdT
  omega

end Sr2lnkrexG

theorem sr2lnkrexm_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h

theorem sr2lnkrexm_ldT_mono {x y X Y : ℕ} (hx : x ≤ X) (hy : y ≤ Y) :
    sr2lnkrexmLdT x y ≤ sr2lnkrexmLdT X Y := by
  have h1 := sr2lnkrexm_log2_mono hx
  have h2 := sr2lnkrexm_log2_mono hy
  unfold sr2lnkrexmLdT srLog2Steps
  have : (Nat.log2 x + 2) * (30 * Nat.log2 x + 700) ≤ (Nat.log2 X + 2) * (30 * Nat.log2 X + 700) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- **Long remainder** `a % b` (`b` written at length `ℓ + 1`). -/
def sr2lnkrexmLmd (ℓ : ℕ) (a b : Sr2lnkrexE) : Sr2lnkrexE :=
  lett a (lett b (sub (v ℓ) (mul (v (ℓ + 1)) (sr2lnkrexmLdiv (ℓ + 2) (v ℓ) (v (ℓ + 1))))))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem lmd {a b : Sr2lnkrexE} {x y ta tb : ℕ} (hℓ : env.length = ℓ)
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hb : Sr2lnkrexG W S PB D ν b (env ++ [x]) y tb)
    (hy : 1 ≤ y) (hW : ((16 * (x + y + 2) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLmd ℓ a b) env (x % y)
      (ta + tb + sr2lnkrexmLdT x y + 150) := by
  subst hℓ
  have hWn : ∀ n : ℕ, n ≤ 16 * (x + y + 2) → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have e : ((env ++ [x]) ++ [y]) = env ++ [x, y] := by simp
  have v0 : Sr2lnkrexG W S PB D ν (.v env.length) ((env ++ [x]) ++ [y]) x 15 :=
    vat (by simp) (by rw [e, ← Nat.add_zero env.length, sr2lnkrexm_getD_app]; simp) (hWn x (by omega))
  have v1 : Sr2lnkrexG W S PB D ν (.v (env.length + 1)) ((env ++ [x]) ++ [y]) y 15 :=
    vat (by simp) (by rw [e, sr2lnkrexm_getD_app]; simp) (hWn y (by omega))
  have v1' : Sr2lnkrexG W S PB D ν (.v (env.length + 1)) (((env ++ [x]) ++ [y]) ++ [x]) y 15 :=
    vat (by simp) (by rw [e, List.append_assoc, sr2lnkrexm_getD_app]; simp) (hWn y (by omega))
  have hd := ldiv (ℓ := env.length + 2) (by simp) v0 v1' hy hW
  have hm := mul v1 hd (hWn _ (by
    have : y * (x / y) ≤ x := by rw [mul_comm]; exact Nat.div_mul_le_self x y
    omega))
  have hs := sub v0 hm
  rw [← Nat.mod_eq_sub_mul_div] at hs
  exact (lett ha (lett hb hs)).mono (by omega)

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
# Nested kind RAM, wTups: header push for a stage expression (`ModSr2LayNestedKindRamTuKPh`)

Prefix `sr2lnkrtTuKPh`. Generic. A stage round runs its expression at environment `[H, PB, i]`
(`sr2lnkrtTuK_meets`). The stage parameters are the header words at `H`. **`sr2lnkrtTuKPhE k n b`**
pushes `ld (H + k), …, ld (H + k + n - 1)` as environment levels `3, …, 3 + n - 1` and then runs
the body `b`; rule **`Sr2lnkrexG.sr2lnkrtTuKPh`** (time `+ 80 n`).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- Push `n` header words starting at header index `k`. -/
def sr2lnkrtTuKPhE : ℕ → ℕ → Sr2lnkrexE → Sr2lnkrexE
  | _, 0, b => b
  | k, n + 1, b => .lett (.ld (.add (.v 0) (.c k))) (sr2lnkrtTuKPhE (k + 1) n b)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lnkrtTuKPh {H : ℕ} (ws : List ℕ) :
    ∀ (k : ℕ) {env : List ℕ} {b : Sr2lnkrexE} {y tb : ℕ}, env.getD 0 0 = H → 0 < env.length →
    (∀ s < ws.length, ν (H + k + s) = (ws.getD s 0 : ℤ) ∧ H + k + s < S ∧ H + k + s < PB ∧
      ((H + k + s : ℕ) : ℤ) ≤ W ∧ ((ws.getD s 0 : ℕ) : ℤ) ≤ W) →
    Sr2lnkrexG W S PB D ν b (env ++ ws) y tb →
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuKPhE k ws.length b) env y (tb + 80 * ws.length) := by
  induction ws with
  | nil =>
    intro k env b y tb _ _ _ hb
    simpa [sr2lnkrtTuKPhE] using hb
  | cons w ws ih =>
    intro k env b y tb hH hl hws hb
    have h0 := hws 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at h0
    have a := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := env) (k := 0) (y := H) hl hH (by have := h0.2.2.2.1; push_cast at this ⊢; omega))
      (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := k)
        (by have := h0.2.2.2.1; push_cast at this ⊢; omega)) h0.2.2.2.1)
      h0.2.1 (Or.inl h0.2.2.1) h0.1 h0.2.2.2.2
    have hb' : Sr2lnkrexG W S PB D ν b ((env ++ [w]) ++ ws) y tb := by
      simpa [List.append_assoc] using hb
    have r := ih (k + 1) (env := env ++ [w]) (by rw [List.getD_append _ _ _ _ hl]; exact hH) (by simp) (fun s hs => by
        have := hws (s + 1) (by simp; omega)
        simpa [show H + (k + 1) + s = H + k + (s + 1) by ring] using this) hb'
    have := Sr2lnkrexG.lett a r
    simp only [List.length_cons]
    exact this.mono (by omega)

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
# Nested kind RAM, frame writer: the `Φ` expressions, powers and products (`ModSr2LayNestedKindRamFrPhiE`)

Prefix `sr2lnkrfPh`. Generic. Group data: radix tables `X = LA, LB, LC` (`X_j = X.getD j 0`),
copy counts `ks j` in memory at `KS + j` (`KS` at environment level 3), `nb` groups.

* `sr2lnkrfPhPwE X ℓ`: `X_i ^ ks i` (index `i` at level `ℓ`), **`sr2lnkrfPh_pw`**;
* `sr2lnkrfPhPrE nb X ℓ`: `Π_{m<nb} X_m ^ ks m`, **`sr2lnkrfPh_pr`**;
* `sr2lnkrfPhSfE nb X lj ℓ`: `Π_{m<nb-j-1} X_{j+1+m} ^ ks (j+1+m)` (`j` at level `lj`),
  **`sr2lnkrfPh_sf`**;
* `sr2lnkrfPhPoE lk lx`: `x ^ k` (levels `lk`, `lx`), **`sr2lnkrfPh_po`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- `X_i ^ ks i`, the index `i` at level `ℓ`, `KS` at level 3. -/
def sr2lnkrfPhPwE (X : List ℕ) (ℓ : ℕ) : Sr2lnkrexE :=
  red .prod (ld (add (v 3) (v ℓ))) (c 1) (tab X (v ℓ))

/-- `Π_{m<nb} X_m ^ ks m` (evaluated at length `ℓ`). -/
def sr2lnkrfPhPrE (nb : ℕ) (X : List ℕ) (ℓ : ℕ) : Sr2lnkrexE :=
  red .prod (c nb) (c 1) (sr2lnkrfPhPwE X ℓ)

/-- `Π_{m < nb - j - 1} X_{j+1+m} ^ ks (j+1+m)` (`j` at level `lj`, evaluated at length `ℓ`). -/
def sr2lnkrfPhSfE (nb : ℕ) (X : List ℕ) (lj ℓ : ℕ) : Sr2lnkrexE :=
  red .prod (sub (sub (c nb) (v lj)) (c 1)) (c 1)
    (lett (add (add (v lj) (c 1)) (v ℓ)) (sr2lnkrfPhPwE X (ℓ + 1)))

/-- `x ^ k` (levels `lk`, `lx`). -/
def sr2lnkrfPhPoE (lk lx : ℕ) : Sr2lnkrexE := red .prod (v lk) (c 1) (v lx)

/-- The product of the powers. -/
def sr2lnkrfPhPr (nb : ℕ) (X : List ℕ) (ks : ℕ → ℕ) : ℕ := ∏ m ∈ range nb, X.getD m 0 ^ ks m

/-- The suffix product after group `j`. -/
def sr2lnkrfPhSf (nb : ℕ) (X : List ℕ) (ks : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∏ m ∈ range (nb - j - 1), X.getD (j + 1 + m) 0 ^ ks (j + 1 + m)

/-- The time of a power. -/
def sr2lnkrfPhPwT (K Z : ℕ) : ℕ := 200 + K * (15 * Z + 80)

/-- The time of a product. -/
def sr2lnkrfPhPrT (nb K Z : ℕ) : ℕ := 100 + nb * (sr2lnkrfPhPwT K Z + 200)

/-! ## Bounds -/

theorem sr2lnkrfPh_pow_le {x a b : ℕ} (hx : 1 ≤ x) (h : a ≤ b) : x ^ a ≤ x ^ b :=
  Nat.pow_le_pow_right hx h

theorem sr2lnkrfPh_prod_one_le {s t : Finset ℕ} {f : ℕ → ℕ} (h : s ⊆ t)
    (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i :=
  Finset.prod_le_prod_of_subset_of_one_le' h fun i hi _ => hf i hi

/-- A power is at most the product. -/
theorem sr2lnkrfPh_pw_le_pr {nb : ℕ} {X : List ℕ} {ks : ℕ → ℕ}
    (hX : ∀ m < nb, 1 ≤ X.getD m 0) {i : ℕ} (hi : i < nb) :
    X.getD i 0 ^ ks i ≤ sr2lnkrfPhPr nb X ks := by
  unfold sr2lnkrfPhPr
  have : ∏ m ∈ ({i} : Finset ℕ), X.getD m 0 ^ ks m = X.getD i 0 ^ ks i := prod_singleton _ _
  rw [← this]
  exact sr2lnkrfPh_prod_one_le (by simpa using hi)
    fun m hm => Nat.one_le_pow _ _ (hX m (mem_range.mp hm))

theorem sr2lnkrfPh_pr_pos {nb : ℕ} {X : List ℕ} {ks : ℕ → ℕ}
    (hX : ∀ m < nb, 1 ≤ X.getD m 0) : 1 ≤ sr2lnkrfPhPr nb X ks := by
  unfold sr2lnkrfPhPr
  exact Finset.one_le_prod' fun m hm => Nat.one_le_pow _ _ (hX m (mem_range.mp hm))

/-- A partial product is at most the product. -/
theorem sr2lnkrfPh_part_le {nb : ℕ} {X : List ℕ} {ks : ℕ → ℕ}
    (hX : ∀ m < nb, 1 ≤ X.getD m 0) {j : ℕ} (hj : j ≤ nb) :
    ∏ m ∈ range j, X.getD m 0 ^ ks m ≤ sr2lnkrfPhPr nb X ks :=
  sr2lnkrfPh_prod_one_le (range_subset_range.2 hj)
    fun m hm => Nat.one_le_pow _ _ (hX m (mem_range.mp hm))

/-- A suffix partial product is at most the product. -/
theorem sr2lnkrfPh_sfpart_le {nb : ℕ} {X : List ℕ} {ks : ℕ → ℕ}
    (hX : ∀ m < nb, 1 ≤ X.getD m 0) {j e : ℕ} (he : e ≤ nb - j - 1) :
    ∏ m ∈ range e, X.getD (j + 1 + m) 0 ^ ks (j + 1 + m) ≤ sr2lnkrfPhPr nb X ks := by
  unfold sr2lnkrfPhPr
  rw [← prod_image (f := fun m => X.getD m 0 ^ ks m) (s := range e) (g := fun m => j + 1 + m)
    (fun a _ b _ h => by simpa using h)]
  refine sr2lnkrfPh_prod_one_le (fun x hx => ?_) fun m hm => Nat.one_le_pow _ _ (hX m (mem_range.mp hm))
  simp only [mem_image, mem_range] at hx ⊢
  obtain ⟨m, hm, rfl⟩ := hx
  omega

/-! ## The expressions -/

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lnkrfPh_pw {env : List ℕ} {X : List ℕ} {ℓ KS i k K Y Z : ℕ}
    (hℓ : ℓ < env.length) (h3 : 3 < env.length) (e3 : env.getD 3 0 = KS)
    (eℓ : env.getD ℓ 0 = i) (hk : ν (KS + i) = k) (hS : KS + i < S) (hP : KS + i < PB)
    (hkK : k ≤ K) (hXZ : ∀ y ∈ X, y ≤ Z) (hXl : X.length ≤ Z)
    (hpow : ∀ e ≤ k, X.getD i 0 ^ e ≤ Y) (hKS : KS + i + K ≤ Y + Z)
    (hW : ((Y + Z + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfPhPwE X ℓ) env (X.getD i 0 ^ k) (sr2lnkrfPhPwT K Z) := by
  have hWn : ∀ m : ℕ, m ≤ Y + Z + 2 → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have G3 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) h3 e3 (hWn _ (by omega))
  have Gℓ := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hℓ eℓ (hWn _ (by omega))
  have Ga := add G3 Gℓ (hWn _ (by omega))
  have Gn := ldv Ga hS (Or.inl hP) hk (hWn _ (by omega))
  have H := prod (fun _ => X.getD i 0) Gn (by have := hWn (k + 1) (by omega); push_cast at this; exact this)
    (fun j _ => tab (vat (env := env ++ [j]) (k := ℓ) (by simp; omega) (by rw [sr2lnkrexm_getD_left _ hℓ, eℓ]) (hWn i (by omega)))
      (fun y hy => hWn _ (by have := hXZ y hy; omega)) (hWn _ (by omega)))
    (fun j hj => by rw [prod_const, card_range]; exact hWn _ (by have := hpow j hj; omega))
  rw [prod_const, card_range] at H
  refine H.mono ?_
  unfold sr2lnkrfPhPwT
  have : k * (15 + 15 * (X.length + 1) + 50) ≤ K * (15 * Z + 80) :=
    Nat.mul_le_mul hkK (by omega)
  omega

theorem sr2lnkrfPh_pr {env : List ℕ} {nb : ℕ} {X : List ℕ} {ks : ℕ → ℕ} {ℓ KS K Y Z : ℕ}
    (hℓ : env.length = ℓ) (h3 : 3 < ℓ) (e3 : env.getD 3 0 = KS)
    (hks : ∀ m < nb, ν (KS + m) = ks m) (hS : KS + nb ≤ S) (hP : KS + nb ≤ PB)
    (hkK : ∀ m < nb, ks m ≤ K) (hX1 : ∀ m < nb, 1 ≤ X.getD m 0)
    (hXZ : ∀ y ∈ X, y ≤ Z) (hXl : X.length ≤ Z) (hPr : sr2lnkrfPhPr nb X ks ≤ Y)
    (hKS : KS + nb + K ≤ Y + Z) (hW : ((Y + Z + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfPhPrE nb X ℓ) env (sr2lnkrfPhPr nb X ks)
      (sr2lnkrfPhPrT nb K Z) := by
  have hWn : ∀ m : ℕ, m ≤ Y + Z + 2 → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have H := prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env)
    (fun m => X.getD m 0 ^ ks m) (c (hWn nb (by omega)))
    (by have := hWn (nb + 1) (by omega); push_cast at this; exact this)
    (fun m hm => sr2lnkrfPh_pw (env := env ++ [m]) (ℓ := ℓ) (i := m) (by simp; omega) (by simp; omega)
      (by rw [sr2lnkrexm_getD_left _ (by omega), e3])
      (by rw [← hℓ, ← Nat.add_zero env.length, sr2lnkrexm_getD_app]; rfl) (hks m hm) (by omega)
      (by omega) (hkK m hm) hXZ hXl
      (fun e he => (sr2lnkrfPh_pow_le (hX1 m hm) he).trans
        ((sr2lnkrfPh_pw_le_pr hX1 hm).trans hPr)) (by have := hkK m hm; omega) hW)
    (fun j hj => hWn _ (by have := (sr2lnkrfPh_part_le (ks := ks) hX1 hj).trans hPr; omega))
  refine H.mono ?_
  unfold sr2lnkrfPhPrT
  have : nb * (sr2lnkrfPhPwT K Z + 50) ≤ nb * (sr2lnkrfPhPwT K Z + 200) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem sr2lnkrfPh_sf {env : List ℕ} {nb : ℕ} {X : List ℕ} {ks : ℕ → ℕ} {ℓ lj j KS K Y Z : ℕ}
    (hℓ : env.length = ℓ) (h3 : 3 < ℓ) (e3 : env.getD 3 0 = KS) (hlj : lj < ℓ)
    (ej : env.getD lj 0 = j) (hj : j < nb)
    (hks : ∀ m < nb, ν (KS + m) = ks m) (hS : KS + nb ≤ S) (hP : KS + nb ≤ PB)
    (hkK : ∀ m < nb, ks m ≤ K) (hX1 : ∀ m < nb, 1 ≤ X.getD m 0)
    (hXZ : ∀ y ∈ X, y ≤ Z) (hXl : X.length ≤ Z) (hPr : sr2lnkrfPhPr nb X ks ≤ Y)
    (hKS : KS + nb + K ≤ Y + Z) (hW : ((Y + Z + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfPhSfE nb X lj ℓ) env (sr2lnkrfPhSf nb X ks j)
      (sr2lnkrfPhPrT nb K Z) := by
  have hWn : ∀ m : ℕ, m ≤ Y + Z + 2 → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have Gj := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (k := lj)
    (by omega) ej (hWn j (by omega))
  have Gn := sub (sub (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env)
    (hWn nb (by omega))) Gj) (c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env)
    (hWn 1 (by omega)))
  have H := prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env)
    (fun m => X.getD (j + 1 + m) 0 ^ ks (j + 1 + m)) Gn
    (by have := hWn (nb - j - 1 + 1) (by omega); push_cast at this; exact this)
    (fun m hm => by
      have Gj' := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [m])
        (k := lj) (by simp; omega) (by rw [sr2lnkrexm_getD_left _ (by omega), ej])
        (hWn j (by omega))
      have Gm := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [m])
        (k := ℓ) (by simp; omega)
        (by rw [← hℓ, ← Nat.add_zero env.length, sr2lnkrexm_getD_app]; rfl) (hWn m (by omega))
      have Gi := add (add Gj' (c (hWn 1 (by omega))) (hWn _ (by omega))) Gm (hWn _ (by omega))
      have hi : j + 1 + m < nb := by omega
      have Gp := sr2lnkrfPh_pw (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (env := env ++ [m] ++ [j + 1 + m]) (ℓ := ℓ + 1) (i := j + 1 + m) (by simp; omega)
        (by simp; omega)
        (by rw [List.append_assoc, sr2lnkrexm_getD_left _ (by omega), e3])
        (by rw [show ℓ + 1 = (env ++ [m]).length + 0 by simp; omega, sr2lnkrexm_getD_app]; rfl)
        (hks _ hi) (by omega) (by omega) (hkK _ hi) hXZ hXl
        (fun e he => (sr2lnkrfPh_pow_le (hX1 _ hi) he).trans
          ((sr2lnkrfPh_pw_le_pr hX1 hi).trans hPr)) (by have := hkK _ hi; omega) hW
      exact lett Gi Gp)
    (fun e he => hWn _ (by
      have := (sr2lnkrfPh_sfpart_le (ks := ks) (j := j) hX1 he).trans hPr; omega))
  refine H.mono ?_
  unfold sr2lnkrfPhPrT
  have h1 : (nb - j - 1) * (15 + 10 + 20 + 15 + 20 + sr2lnkrfPhPwT K Z + 15 + 50) ≤
      (nb - j - 1) * (sr2lnkrfPhPwT K Z + 200) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (nb - j - 1) * (sr2lnkrfPhPwT K Z + 200) + (sr2lnkrfPhPwT K Z + 200) ≤
      nb * (sr2lnkrfPhPwT K Z + 200) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem sr2lnkrfPh_po {env : List ℕ} {lk lx k x K Y Z : ℕ}
    (hk : lk < env.length) (hx : lx < env.length) (ek : env.getD lk 0 = k)
    (ex : env.getD lx 0 = x) (hkK : k ≤ K) (hpow : ∀ e ≤ k, x ^ e ≤ Y) (hKZ : K ≤ Z)
    (hW : ((Y + Z + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfPhPoE lk lx) env (x ^ k) (100 + K * 65) := by
  have hWn : ∀ m : ℕ, m ≤ Y + Z + 2 → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have H := prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (fun _ => x)
    (vat hk ek (hWn k (by have := hpow k le_rfl; omega)))
    (by have := hWn (k + 1) (by omega); push_cast at this; exact this)
    (fun e he => vat (env := env ++ [e]) (k := lx) (by simp; omega)
      (by rw [sr2lnkrexm_getD_left _ hx, ex])
      (hWn x (by have := hpow 1 (by omega); simp at this; omega)))
    (fun e he => by rw [prod_const, card_range]; exact hWn _ (by have := hpow e he; omega))
  rw [prod_const, card_range] at H
  refine H.mono ?_
  have : k * (15 + 50) ≤ K * 65 := Nat.mul_le_mul hkK le_rfl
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
# Nested kind RAM, frame writer: the `Φ` copy factor (`ModSr2LayNestedKindRamFrPhiB`)

Prefix `sr2lnkrfPh`. Generic.

* `sr2lnkrfPhDgE ℓ p q r`: `x / y % z` (levels `p, q, r`), long division, **`sr2lnkrfPh_dg`**;
* `sr2lnkrfPhBcE PSI`: the factor of copy `cc` of group `j`,
  `PSI[O + (dA·B + dB)·C + dC]` with `dA = a / A^cc % A` (and so on), at an environment of
  length 27 with `13 A, 14 B, 15 C, 16 O, 23 a, 24 b, 25 c, 26 cc`, **`sr2lnkrfPh_bc`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- `x / y % z` with `x, y, z` at levels `p, q, r` (evaluated at length `ℓ`). -/
def sr2lnkrfPhDgE (ℓ p q r : ℕ) : Sr2lnkrexE :=
  sr2lnkrexmLmd ℓ (sr2lnkrexmLdiv ℓ (v p) (v q)) (v r)

/-- Time of a digit. -/
def sr2lnkrfPhDgT (Y : ℕ) : ℕ := 2 * sr2lnkrexmLdT Y Y + 300

/-- The copy factor (environment of length 27). -/
def sr2lnkrfPhBcE (PSI : List ℕ) : Sr2lnkrexE :=
  lett (sr2lnkrfPhPoE 26 13) <| lett (sr2lnkrfPhPoE 26 14) <| lett (sr2lnkrfPhPoE 26 15) <|
  lett (sr2lnkrfPhDgE 30 23 27 13) <| lett (sr2lnkrfPhDgE 31 24 28 14) <|
  lett (sr2lnkrfPhDgE 32 25 29 15) <|
  tab PSI (add (v 16) (add (mul (add (mul (v 30) (v 14)) (v 31)) (v 15)) (v 32)))

/-- Time of the copy factor. -/
def sr2lnkrfPhBcT (K Z Y : ℕ) : ℕ := 3 * (100 + K * 65) + 3 * sr2lnkrfPhDgT Y + 15 * Z + 400

theorem sr2lnkrfPh_gL {E : List ℕ} (xs : List ℕ) {k y : ℕ} (hk : k < E.length)
    (h : E.getD k 0 = y) : (E ++ xs).getD k 0 = y := by
  rw [sr2lnkrexm_getD_left _ hk, h]

theorem sr2lnkrfPh_gT {E : List ℕ} {k : ℕ} (hk : E.length = k) (x : ℕ) :
    (E ++ [x]).getD k 0 = x := by
  rw [← hk, ← Nat.add_zero E.length, sr2lnkrexm_getD_app]; rfl

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lnkrfPh_dg {env : List ℕ} {ℓ p q r x y z Y : ℕ} (hℓ : env.length = ℓ)
    (hp : p < ℓ) (hq : q < ℓ) (hr : r < ℓ) (ep : env.getD p 0 = x) (eq : env.getD q 0 = y)
    (er : env.getD r 0 = z) (hy : 1 ≤ y) (hz : 1 ≤ z) (hx : x ≤ Y) (hyY : y ≤ Y) (hzY : z ≤ Y)
    (hW : ((32 * (Y + 2) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfPhDgE ℓ p q r) env (x / y % z) (sr2lnkrfPhDgT Y) := by
  have hWn : ∀ m : ℕ, m ≤ 32 * (Y + 2) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have Gx := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (k := p)
    (by omega) ep (hWn x (by omega))
  have Gy := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [x]) (k := q)
    (by simp; omega) (sr2lnkrfPh_gL _ (by omega) eq) (hWn y (by omega))
  have hxy : x / y ≤ Y := (Nat.div_le_self _ _).trans hx
  have Gd := ldiv (ℓ := ℓ) hℓ Gx Gy hy (hWn _ (by omega))
  have Gz := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [x / y]) (k := r)
    (by simp; omega) (sr2lnkrfPh_gL _ (by omega) er) (hWn z (by omega))
  have Gm := lmd (ℓ := ℓ) hℓ Gd Gz hz (hWn _ (by omega))
  refine Gm.mono ?_
  unfold sr2lnkrfPhDgT
  have h1 := sr2lnkrexm_ldT_mono (x := x) (y := y) (X := Y) (Y := Y) hx hyY
  have h2 := sr2lnkrexm_ldT_mono (x := x / y) (y := z) (X := Y) (Y := Y) hxy hzY
  omega

theorem sr2lnkrfPh_mal {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B :=
  calc a * B + b < a * B + B := by omega
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right _ ha

set_option maxHeartbeats 4000000 in
theorem sr2lnkrfPh_bc {E : List ℕ} {PSI : List ℕ} {A B C O a b c cc K Y Z : ℕ}
    (hE : E.length = 27) (e13 : E.getD 13 0 = A) (e14 : E.getD 14 0 = B)
    (e15 : E.getD 15 0 = C) (e16 : E.getD 16 0 = O) (e23 : E.getD 23 0 = a)
    (e24 : E.getD 24 0 = b) (e25 : E.getD 25 0 = c) (e26 : E.getD 26 0 = cc)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hcc : cc ≤ K)
    (hpA : ∀ e ≤ cc, A ^ e ≤ Y) (hpB : ∀ e ≤ cc, B ^ e ≤ Y) (hpC : ∀ e ≤ cc, C ^ e ≤ Y)
    (ha : a ≤ Y) (hb : b ≤ Y) (hc : c ≤ Y) (hAY : A ≤ Y) (hBY : B ≤ Y) (hCY : C ≤ Y)
    (hO : O + A * B * C ≤ PSI.length) (hPl : PSI.length ≤ Z) (hPZ : ∀ y ∈ PSI, y ≤ Z)
    (hKZ : K ≤ Z) (hW : ((32 * (Y + Z + 2) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfPhBcE PSI) E
      (PSI.getD (O + ((a / A ^ cc % A * B + b / B ^ cc % B) * C + c / C ^ cc % C)) 0)
      (sr2lnkrfPhBcT K Z Y) := by
  have hWn : ∀ m : ℕ, m ≤ 32 * (Y + Z + 2) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have hW' : ((Y + Z + 2 : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have hW2 : ((32 * (Y + 2) : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have G1 := sr2lnkrfPh_po (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E)
    (by omega) (by omega) e26 e13 hcc hpA hKZ hW'
  set E1 := E ++ [A ^ cc] with hE1
  have l1 : E1.length = 28 := by simp [hE1, hE]
  have G2 := sr2lnkrfPh_po (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1)
    (by omega) (by omega) (sr2lnkrfPh_gL _ (by omega) e26) (sr2lnkrfPh_gL _ (by omega) e14)
    hcc hpB hKZ hW'
  set E2 := E1 ++ [B ^ cc] with hE2
  have l2 : E2.length = 29 := by simp [hE2, l1]
  have G3 := sr2lnkrfPh_po (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E2)
    (by omega) (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) e26))
    (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) e15)) hcc hpC hKZ hW'
  set E3 := E2 ++ [C ^ cc] with hE3
  have l3 : E3.length = 30 := by simp [hE3, l2]
  have g3 : ∀ {k y}, k < 27 → E.getD k 0 = y → E3.getD k 0 = y := fun hk h =>
    sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) h))
  have G4 := sr2lnkrfPh_dg (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E3)
    (ℓ := 30) (p := 23) (q := 27) (r := 13) l3 (by omega) (by omega) (by omega) (g3 (by omega) e23)
    (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gT hE _)))
    (g3 (by omega) e13) (Nat.one_le_pow _ _ hA) hA ha (hpA cc le_rfl) hAY hW2
  set dA := a / A ^ cc % A with hdA
  set E4 := E3 ++ [dA] with hE4
  have l4 : E4.length = 31 := by simp [hE4, l3]
  have G5 := sr2lnkrfPh_dg (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E4)
    (ℓ := 31) (p := 24) (q := 28) (r := 14) l4 (by omega) (by omega) (by omega)
    (sr2lnkrfPh_gL _ (by omega) (g3 (by omega) e24))
    (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gT l1 _)))
    (sr2lnkrfPh_gL _ (by omega) (g3 (by omega) e14)) (Nat.one_le_pow _ _ hB) hB hb
    (hpB cc le_rfl) hBY hW2
  set dB := b / B ^ cc % B with hdB
  set E5 := E4 ++ [dB] with hE5
  have l5 : E5.length = 32 := by simp [hE5, l4]
  have G6 := sr2lnkrfPh_dg (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E5)
    (ℓ := 32) (p := 25) (q := 29) (r := 15) l5 (by omega) (by omega) (by omega)
    (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (g3 (by omega) e25)))
    (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gT l2 _)))
    (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (g3 (by omega) e15)))
    (Nat.one_le_pow _ _ hC) hC hc (hpC cc le_rfl) hCY hW2
  set dC := c / C ^ cc % C with hdC
  set E6 := E5 ++ [dC] with hE6
  have l6 : E6.length = 33 := by simp [hE6, l5]
  have g6 : ∀ {k y}, k < 30 → E3.getD k 0 = y → E6.getD k 0 = y := fun hk h =>
    sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) h))
  have hdA' : dA < A := Nat.mod_lt _ (by omega)
  have hdB' : dB < B := Nat.mod_lt _ (by omega)
  have hdC' : dC < C := Nat.mod_lt _ (by omega)
  have i1 : dA * B + dB < A * B := sr2lnkrfPh_mal hdA' hdB'
  have i2 : (dA * B + dB) * C + dC < A * B * C := sr2lnkrfPh_mal i1 hdC'
  have v16 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E6) (k := 16)
    (by omega) (g6 (by omega) (g3 (by omega) e16)) (hWn O (by omega))
  have v30 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E6) (k := 30)
    (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gT l3 _)))
    (hWn dA (by omega))
  have v31 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E6) (k := 31)
    (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gT l4 _)) (hWn dB (by omega))
  have v32 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E6) (k := 32)
    (by omega) (sr2lnkrfPh_gT l5 _) (hWn dC (by omega))
  have v14 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E6) (k := 14)
    (by omega) (g6 (by omega) (g3 (by omega) e14)) (hWn B (by omega))
  have v15 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E6) (k := 15)
    (by omega) (g6 (by omega) (g3 (by omega) e15)) (hWn C (by omega))
  have hAB : A * B ≤ A * B * C := Nat.le_mul_of_pos_right _ hC
  have m1 := mul v30 v14 (hWn _ (by omega))
  have a1 := add m1 v31 (hWn _ (by omega))
  have m2 := mul a1 v15 (hWn _ (by omega))
  have a2 := add m2 v32 (hWn _ (by omega))
  have a3 := add v16 a2 (hWn _ (by omega))
  have G7 := tab a3 (fun y hy => hWn y (by have := hPZ y hy; omega)) (hWn _ (by omega))
  have H := lett G1 (lett G2 (lett G3 (lett G4 (lett G5 (lett G6 G7)))))
  refine H.mono ?_
  unfold sr2lnkrfPhBcT
  omega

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
# Nested kind RAM, frame writer: the `Φ` group factor (`ModSr2LayNestedKindRamFrPhiJ`)

Prefix `sr2lnkrfPh`. Generic. `sr2lnkrfPhBjE nb LA LB LC LO PSI`: the factor of group `j`,
`Π_{cc < ks j} PSI[O_j + (dA·B_j + dB)·C_j + dC]` with `a = acu / SA_j % A_j^{ks j}`,
`dA = a / A_j^cc % A_j` (and so on), at an environment of length 12 with `3 KS, 8 acu, 9 abu,
10 cu, 11 j` (**`sr2lnkrfPh_bj`**).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The group factor (environment of length 12). -/
def sr2lnkrfPhBjE (nb : ℕ) (LA LB LC LO PSI : List ℕ) : Sr2lnkrexE :=
  lett (ld (add (v 3) (v 11))) <| lett (tab LA (v 11)) <| lett (tab LB (v 11)) <|
  lett (tab LC (v 11)) <| lett (tab LO (v 11)) <|
  lett (sr2lnkrfPhSfE nb LA 11 17) <| lett (sr2lnkrfPhSfE nb LB 11 18) <|
  lett (sr2lnkrfPhSfE nb LC 11 19) <|
  lett (sr2lnkrfPhPoE 12 13) <| lett (sr2lnkrfPhPoE 12 14) <| lett (sr2lnkrfPhPoE 12 15) <|
  lett (sr2lnkrfPhDgE 23 8 17 20) <| lett (sr2lnkrfPhDgE 24 9 18 21) <|
  lett (sr2lnkrfPhDgE 25 10 19 22) <|
  red .prod (v 12) (c 1) (sr2lnkrfPhBcE PSI)

/-- The digit of group `j` of a mixed-radix coordinate. -/
def sr2lnkrfPhGd (nb : ℕ) (X : List ℕ) (ks : ℕ → ℕ) (x j : ℕ) : ℕ :=
  x / sr2lnkrfPhSf nb X ks j % X.getD j 0 ^ ks j

/-- The value of the group factor. -/
def sr2lnkrfPhBj (nb : ℕ) (LA LB LC LO PSI : List ℕ) (ks : ℕ → ℕ) (acu abu cu j : ℕ) : ℕ :=
  ∏ cc ∈ range (ks j), PSI.getD (LO.getD j 0 +
    ((sr2lnkrfPhGd nb LA ks acu j / LA.getD j 0 ^ cc % LA.getD j 0 * LB.getD j 0 +
      sr2lnkrfPhGd nb LB ks abu j / LB.getD j 0 ^ cc % LB.getD j 0) * LC.getD j 0 +
      sr2lnkrfPhGd nb LC ks cu j / LC.getD j 0 ^ cc % LC.getD j 0)) 0

/-- Time of the group factor. -/
def sr2lnkrfPhBjT (nb K Z Y : ℕ) : ℕ :=
  3 * sr2lnkrfPhPrT nb K Z + 3 * (100 + K * 65) + 3 * sr2lnkrfPhDgT Y + 60 * Z + 1500 +
    K * (sr2lnkrfPhBcT K Z (Y + Z) + 50)

/-- The hypotheses on the group data. -/
structure Sr2lnkrfPhH (ν : ℕ → ℤ) (S PB : ℕ) (nb : ℕ) (LA LB LC LO PSI : List ℕ)
    (ks : ℕ → ℕ) (KS K Y V Z : ℕ) : Prop where
  mks : ∀ m < nb, ν (KS + m) = ks m
  kS : KS + nb ≤ S
  kP : KS + nb ≤ PB
  kK : ∀ m < nb, ks m ≤ K
  A1 : ∀ m < nb, 1 ≤ LA.getD m 0
  B1 : ∀ m < nb, 1 ≤ LB.getD m 0
  C1 : ∀ m < nb, 1 ≤ LC.getD m 0
  AZ : ∀ y ∈ LA, y ≤ Z
  BZ : ∀ y ∈ LB, y ≤ Z
  CZ : ∀ y ∈ LC, y ≤ Z
  OZ : ∀ y ∈ LO, y ≤ Z
  PZ : ∀ y ∈ PSI, y ≤ 1
  Al : LA.length ≤ Z
  Bl : LB.length ≤ Z
  Cl : LC.length ≤ Z
  Ol : LO.length ≤ Z
  Pl : PSI.length ≤ Z
  off : ∀ m < nb, LO.getD m 0 + LA.getD m 0 * LB.getD m 0 * LC.getD m 0 ≤ PSI.length
  pA : sr2lnkrfPhPr nb LA ks ≤ Y
  pB : sr2lnkrfPhPr nb LB ks ≤ Y
  pC : sr2lnkrfPhPr nb LC ks ≤ Y
  KSZ : KS + nb + K ≤ V
  KZ : K ≤ Z

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}


set_option maxHeartbeats 8000000 in
theorem sr2lnkrfPh_bj {E : List ℕ} {nb : ℕ} {LA LB LC LO PSI : List ℕ} {ks : ℕ → ℕ}
    {KS K Y V Z acu abu cu j : ℕ} (H : Sr2lnkrfPhH ν S PB nb LA LB LC LO PSI ks KS K Y V Z)
    (hE : E.length = 12) (e3 : E.getD 3 0 = KS) (e8 : E.getD 8 0 = acu)
    (e9 : E.getD 9 0 = abu) (e10 : E.getD 10 0 = cu) (e11 : E.getD 11 0 = j) (hj : j < nb)
    (hacu : acu ≤ Y) (habu : abu ≤ Y) (hcu : cu ≤ Y)
    (hW : ((64 * (Y + Z + 2) : ℕ) : ℤ) ≤ W) (hV : ((Y + V + Z + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfPhBjE nb LA LB LC LO PSI) E
      (sr2lnkrfPhBj nb LA LB LC LO PSI ks acu abu cu j) (sr2lnkrfPhBjT nb K Z Y) := by
  have hWn : ∀ m : ℕ, m ≤ 64 * (Y + Z + 2) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have hWv : ∀ m : ℕ, m ≤ Y + V + Z + 2 → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hV
  have hW1 : ((Y + V + Z + 2 : ℕ) : ℤ) ≤ W := hV
  have hW0 : ((Y + Z + 2 : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have hW2 : ((32 * (Y + 2) : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have hkj := H.kK j hj
  have hKZ : K ≤ Z := H.KZ
  set k := ks j with hk
  set A := LA.getD j 0 with hA
  set B := LB.getD j 0 with hB
  set C := LC.getD j 0 with hC
  set O := LO.getD j 0 with hO
  have hA1 := H.A1 j hj; have hB1 := H.B1 j hj; have hC1 := H.C1 j hj
  have gAZ : A ≤ Z := by
    rw [hA, List.getD_eq_getElem?_getD]
    rcases h : LA[j]? with _ | y
    · simp
    · simpa using H.AZ y (List.mem_of_getElem? h)
  have gBZ : B ≤ Z := by
    rw [hB, List.getD_eq_getElem?_getD]
    rcases h : LB[j]? with _ | y
    · simp
    · simpa using H.BZ y (List.mem_of_getElem? h)
  have gCZ : C ≤ Z := by
    rw [hC, List.getD_eq_getElem?_getD]
    rcases h : LC[j]? with _ | y
    · simp
    · simpa using H.CZ y (List.mem_of_getElem? h)
  have gOZ : O ≤ Z := by
    rw [hO, List.getD_eq_getElem?_getD]
    rcases h : LO[j]? with _ | y
    · simp
    · simpa using H.OZ y (List.mem_of_getElem? h)
  -- 12: k
  have v3 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 3)
    (by omega) e3 (hWv KS (by have := H.KSZ; omega))
  have v11 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 11)
    (by omega) e11 (hWv j (by have := H.KSZ; omega))
  have G12 := ldv (add v3 v11 (hWv _ (by have := H.KSZ; omega))) (by have := H.kS; omega)
    (Or.inl (by have := H.kP; omega)) (H.mks j hj) (hWn k (by omega))
  set E12 := E ++ [k] with hE12
  have l12 : E12.length = 13 := by simp [hE12, hE]
  have G13 := tab (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E12) (k := 11)
    (by omega) (sr2lnkrfPh_gL _ (by omega) e11) (hWv j (by have := H.KSZ; omega)))
    (fun y hy => hWn y (by have := H.AZ y hy; omega)) (hWn _ (by have := H.Al; omega))
  set E13 := E12 ++ [A] with hE13
  have l13 : E13.length = 14 := by simp [hE13, l12]
  have G14 := tab (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E13) (k := 11)
    (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) e11))
    (hWv j (by have := H.KSZ; omega)))
    (fun y hy => hWn y (by have := H.BZ y hy; omega)) (hWn _ (by have := H.Bl; omega))
  set E14 := E13 ++ [B] with hE14
  have l14 : E14.length = 15 := by simp [hE14, l13]
  have g14 : ∀ {k y}, k < 12 → E.getD k 0 = y → E14.getD k 0 = y := fun hk h =>
    sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) h))
  have G15 := tab (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E14) (k := 11)
    (by omega) (g14 (by omega) e11) (hWv j (by have := H.KSZ; omega)))
    (fun y hy => hWn y (by have := H.CZ y hy; omega)) (hWn _ (by have := H.Cl; omega))
  set E15 := E14 ++ [C] with hE15
  have l15 : E15.length = 16 := by simp [hE15, l14]
  have G16 := tab (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E15) (k := 11)
    (by omega) (sr2lnkrfPh_gL _ (by omega) (g14 (by omega) e11))
    (hWv j (by have := H.KSZ; omega)))
    (fun y hy => hWn y (by have := H.OZ y hy; omega)) (hWn _ (by have := H.Ol; omega))
  set E16 := E15 ++ [O] with hE16
  have l16 : E16.length = 17 := by simp [hE16, l15]
  have g16 : ∀ {k y}, k < 12 → E.getD k 0 = y → E16.getD k 0 = y := fun hk h =>
    sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (g14 hk h))
  -- 17–19: suffix products
  have G17 := sr2lnkrfPh_sf (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E16)
    (X := LA) (ks := ks) l16 (by omega) (g16 (by omega) e3) (by omega) (g16 (by omega) e11) hj
    H.mks H.kS H.kP H.kK H.A1 H.AZ H.Al (H.pA.trans (Nat.le_add_right _ _)) (by have := H.KSZ; omega) hW1
  set SA := sr2lnkrfPhSf nb LA ks j with hSA
  set E17 := E16 ++ [SA] with hE17
  have l17 : E17.length = 18 := by simp [hE17, l16]
  have G18 := sr2lnkrfPh_sf (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E17)
    (X := LB) (ks := ks) l17 (by omega) (sr2lnkrfPh_gL _ (by omega) (g16 (by omega) e3))
    (by omega) (sr2lnkrfPh_gL _ (by omega) (g16 (by omega) e11)) hj
    H.mks H.kS H.kP H.kK H.B1 H.BZ H.Bl (H.pB.trans (Nat.le_add_right _ _)) (by have := H.KSZ; omega) hW1
  set SB := sr2lnkrfPhSf nb LB ks j with hSB
  set E18 := E17 ++ [SB] with hE18
  have l18 : E18.length = 19 := by simp [hE18, l17]
  have g18 : ∀ {k y}, k < 17 → E16.getD k 0 = y → E18.getD k 0 = y := fun hk h =>
    sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) h)
  have G19 := sr2lnkrfPh_sf (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E18)
    (X := LC) (ks := ks) l18 (by omega) (g18 (by omega) (g16 (by omega) e3))
    (by omega) (g18 (by omega) (g16 (by omega) e11)) hj
    H.mks H.kS H.kP H.kK H.C1 H.CZ H.Cl (H.pC.trans (Nat.le_add_right _ _)) (by have := H.KSZ; omega) hW1
  set SC := sr2lnkrfPhSf nb LC ks j with hSC
  set E19 := E18 ++ [SC] with hE19
  have l19 : E19.length = 20 := by simp [hE19, l18]
  have g19 : ∀ {k y}, k < 17 → E16.getD k 0 = y → E19.getD k 0 = y := fun hk h =>
    sr2lnkrfPh_gL _ (by omega) (g18 hk h)
  have e12' : E16.getD 12 0 = k :=
    sr2lnkrfPh_gL (E := E15) _ (by omega) (sr2lnkrfPh_gL (E := E14) _ (by omega)
      (sr2lnkrfPh_gL (E := E13) _ (by omega) (sr2lnkrfPh_gL (E := E12) _ (by omega)
        (sr2lnkrfPh_gT hE _))))
  have e13' : E16.getD 13 0 = A :=
    sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega)
      (sr2lnkrfPh_gT l12 _)))
  have e14' : E16.getD 14 0 = B :=
    sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gT l13 _))
  have e15' : E16.getD 15 0 = C := sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gT l14 _)
  have e16' : E16.getD 16 0 = O := sr2lnkrfPh_gT l15 _
  have pwA : ∀ e ≤ k, A ^ e ≤ Y := fun e he =>
    (sr2lnkrfPh_pow_le hA1 he).trans ((sr2lnkrfPh_pw_le_pr H.A1 hj).trans H.pA)
  have pwB : ∀ e ≤ k, B ^ e ≤ Y := fun e he =>
    (sr2lnkrfPh_pow_le hB1 he).trans ((sr2lnkrfPh_pw_le_pr H.B1 hj).trans H.pB)
  have pwC : ∀ e ≤ k, C ^ e ≤ Y := fun e he =>
    (sr2lnkrfPh_pow_le hC1 he).trans ((sr2lnkrfPh_pw_le_pr H.C1 hj).trans H.pC)
  -- 20–22: powers
  have G20 := sr2lnkrfPh_po (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E19)
    (lk := 12) (lx := 13) (by omega) (by omega) (g19 (by omega) e12') (g19 (by omega) e13')
    hkj pwA hKZ hW0
  set E20 := E19 ++ [A ^ k] with hE20
  have l20 : E20.length = 21 := by simp [hE20, l19]
  have G21 := sr2lnkrfPh_po (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E20)
    (lk := 12) (lx := 14) (by omega) (by omega) (sr2lnkrfPh_gL _ (by omega) (g19 (by omega) e12'))
    (sr2lnkrfPh_gL _ (by omega) (g19 (by omega) e14')) hkj pwB hKZ hW0
  set E21 := E20 ++ [B ^ k] with hE21
  have l21 : E21.length = 22 := by simp [hE21, l20]
  have g21 : ∀ {k y}, k < 20 → E19.getD k 0 = y → E21.getD k 0 = y := fun hk h =>
    sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) h)
  have G22 := sr2lnkrfPh_po (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E21)
    (lk := 12) (lx := 15) (by omega) (by omega) (g21 (by omega) (g19 (by omega) e12'))
    (g21 (by omega) (g19 (by omega) e15')) hkj pwC hKZ hW0
  set E22 := E21 ++ [C ^ k] with hE22
  have l22 : E22.length = 23 := by simp [hE22, l21]
  have g22 : ∀ {k y}, k < 20 → E19.getD k 0 = y → E22.getD k 0 = y := fun hk h =>
    sr2lnkrfPh_gL _ (by omega) (g21 hk h)
  -- 23–25: group digits
  have sAl := sr2lnkrfPh_sfpart_le (ks := ks) (j := j) H.A1 (le_refl (nb - j - 1))
  have sBl := sr2lnkrfPh_sfpart_le (ks := ks) (j := j) H.B1 (le_refl (nb - j - 1))
  have sCl := sr2lnkrfPh_sfpart_le (ks := ks) (j := j) H.C1 (le_refl (nb - j - 1))
  have sA1 : 1 ≤ SA := Finset.one_le_prod' fun m hm =>
    Nat.one_le_pow _ _ (H.A1 _ (by simp at hm; omega))
  have sB1 : 1 ≤ SB := Finset.one_le_prod' fun m hm =>
    Nat.one_le_pow _ _ (H.B1 _ (by simp at hm; omega))
  have sC1 : 1 ≤ SC := Finset.one_le_prod' fun m hm =>
    Nat.one_le_pow _ _ (H.C1 _ (by simp at hm; omega))
  have G23 := sr2lnkrfPh_dg (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E22)
    (ℓ := 23) (p := 8) (q := 17) (r := 20) l22 (by omega) (by omega) (by omega)
    (g22 (by omega) (g19 (by omega) (g16 (by omega) e8)))
    (g22 (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega)
      (sr2lnkrfPh_gT l16 _))))
    (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gT l19 _)))
    sA1 (Nat.one_le_pow _ _ hA1) hacu (sAl.trans H.pA) (pwA k le_rfl) hW2
  set a := acu / SA % A ^ k with ha
  set E23 := E22 ++ [a] with hE23
  have l23 : E23.length = 24 := by simp [hE23, l22]
  have G24 := sr2lnkrfPh_dg (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E23)
    (ℓ := 24) (p := 9) (q := 18) (r := 21) l23 (by omega) (by omega) (by omega)
    (sr2lnkrfPh_gL _ (by omega) (g22 (by omega) (g19 (by omega) (g16 (by omega) e9))))
    (sr2lnkrfPh_gL _ (by omega) (g22 (by omega) (sr2lnkrfPh_gL _ (by omega)
      (sr2lnkrfPh_gT l17 _))))
    (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gT l20 _)))
    sB1 (Nat.one_le_pow _ _ hB1) habu (sBl.trans H.pB) (pwB k le_rfl) hW2
  set b := abu / SB % B ^ k with hb
  set E24 := E23 ++ [b] with hE24
  have l24 : E24.length = 25 := by simp [hE24, l23]
  have g24 : ∀ {k y}, k < 23 → E22.getD k 0 = y → E24.getD k 0 = y := fun hk h =>
    sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) h)
  have G25 := sr2lnkrfPh_dg (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E24)
    (ℓ := 25) (p := 10) (q := 19) (r := 22) l24 (by omega) (by omega) (by omega)
    (g24 (by omega) (g22 (by omega) (g19 (by omega) (g16 (by omega) e10))))
    (g24 (by omega) (g22 (by omega) (sr2lnkrfPh_gT l18 _)))
    (g24 (by omega) (sr2lnkrfPh_gT l21 _))
    sC1 (Nat.one_le_pow _ _ hC1) hcu (sCl.trans H.pC) (pwC k le_rfl) hW2
  set cc0 := cu / SC % C ^ k with hc
  set E25 := E24 ++ [cc0] with hE25
  have l25 : E25.length = 26 := by simp [hE25, l24]
  have g25 : ∀ {k y}, k < 23 → E22.getD k 0 = y → E25.getD k 0 = y := fun hk h =>
    sr2lnkrfPh_gL _ (by omega) (g24 hk h)
  have haY : a < A ^ k := Nat.mod_lt _ (Nat.one_le_pow _ _ hA1)
  have hbY : b < B ^ k := Nat.mod_lt _ (Nat.one_le_pow _ _ hB1)
  have hcY : cc0 < C ^ k := Nat.mod_lt _ (Nat.one_le_pow _ _ hC1)
  -- the copy product
  have hoff := H.off j hj
  have Gp := prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E25)
    (fun cc => PSI.getD (O + ((a / A ^ cc % A * B + b / B ^ cc % B) * C + cc0 / C ^ cc % C)) 0)
    (vat (k := 12) (by omega) (g25 (by omega) (g22 (by omega) (g19 (by omega) e12')))
      (hWn k (by omega)))
    (by have := hWn (k + 1) (by omega); push_cast at this; exact this)
    (fun cc hcc => sr2lnkrfPh_bc (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (E := E25 ++ [cc]) (K := K) (Y := Y + Z) (Z := Z) (by simp [l25])
      (sr2lnkrfPh_gL _ (by omega) (g25 (by omega) (g22 (by omega) (g19 (by omega) e13'))))
      (sr2lnkrfPh_gL _ (by omega) (g25 (by omega) (g22 (by omega) (g19 (by omega) e14'))))
      (sr2lnkrfPh_gL _ (by omega) (g25 (by omega) (g22 (by omega) (g19 (by omega) e15'))))
      (sr2lnkrfPh_gL _ (by omega) (g25 (by omega) (g22 (by omega) (g19 (by omega) e16'))))
      (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega)
        (sr2lnkrfPh_gT l22 _))))
      (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gT l23 _)))
      (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gT l24 _)) (sr2lnkrfPh_gT l25 _)
      hA1 hB1 hC1 (by omega)
      (fun e he => (pwA e (by omega)).trans (by omega))
      (fun e he => (pwB e (by omega)).trans (by omega))
      (fun e he => (pwC e (by omega)).trans (by omega))
      (by have := pwA k le_rfl; omega) (by have := pwB k le_rfl; omega)
      (by have := pwC k le_rfl; omega) (by omega) (by omega) (by omega) hoff H.Pl
      (fun y hy => (H.PZ y hy).trans (by omega)) hKZ (hWn _ (by omega)))
    (fun e he => hWn _ (by
      have : ∏ i ∈ range e, PSI.getD (O + ((a / A ^ i % A * B + b / B ^ i % B) * C +
          cc0 / C ^ i % C)) 0 ≤ 1 := by
        refine Finset.prod_le_one' fun i _ => ?_
        rw [List.getD_eq_getElem?_getD]
        rcases h : PSI[O + ((a / A ^ i % A * B + b / B ^ i % B) * C + cc0 / C ^ i % C)]? with
          _ | y
        · simp
        · simpa using H.PZ y (List.mem_of_getElem? h)
      omega))
  have Hh := lett G12 (lett G13 (lett G14 (lett G15 (lett G16 (lett G17 (lett G18 (lett G19
    (lett G20 (lett G21 (lett G22 (lett G23 (lett G24 (lett G25 Gp)))))))))))))
  refine Hh.mono ?_
  unfold sr2lnkrfPhBjT
  have : k * (sr2lnkrfPhBcT K Z (Y + Z) + 50) ≤ K * (sr2lnkrfPhBcT K Z (Y + Z) + 50) :=
    Nat.mul_le_mul_right _ hkj
  have := H.Al; have := H.Bl; have := H.Cl; have := H.Ol
  omega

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
# Nested kind RAM, frame writer: the `Φ` entry and size expressions (`ModSr2LayNestedKindRamFrPhiT`)

Prefix `sr2lnkrfPh`. Generic. At the fill environment `[n, OUT, PB, KS, i]`:

* `sr2lnkrfPhEE nb LA LB LC LO PSI`: entry `i`, `Π_{j<nb} sr2lnkrfPhBj … acu abu cu j` with
  `acu = i / PC / PB`, `abu = i / PC % PB`, `cu = i % PC` (**`sr2lnkrfPh_ee`**);
* `sr2lnkrfPhNE nb LA LB LC`: the size `PA · PB · PC` (**`sr2lnkrfPh_ne`**).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The `Φ` entry expression. -/
def sr2lnkrfPhEE (nb : ℕ) (LA LB LC LO PSI : List ℕ) : Sr2lnkrexE :=
  lett (sr2lnkrfPhPrE nb LC 5) <| lett (sr2lnkrfPhPrE nb LB 6) <|
  lett (sr2lnkrexmLdiv 7 (v 4) (v 5)) <| lett (sr2lnkrexmLdiv 8 (v 7) (v 6)) <|
  lett (sr2lnkrexmLmd 9 (v 7) (v 6)) <| lett (sr2lnkrexmLmd 10 (v 4) (v 5)) <|
  red .prod (c nb) (c 1) (sr2lnkrfPhBjE nb LA LB LC LO PSI)

/-- The size expression. -/
def sr2lnkrfPhNE (nb : ℕ) (LA LB LC : List ℕ) : Sr2lnkrexE :=
  mul (mul (sr2lnkrfPhPrE nb LA 5) (sr2lnkrfPhPrE nb LB 5)) (sr2lnkrfPhPrE nb LC 5)

/-- The value of an entry. -/
def sr2lnkrfPhEv (nb : ℕ) (LA LB LC LO PSI : List ℕ) (ks : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∏ j ∈ range nb, sr2lnkrfPhBj nb LA LB LC LO PSI ks
    (i / sr2lnkrfPhPr nb LC ks / sr2lnkrfPhPr nb LB ks)
    (i / sr2lnkrfPhPr nb LC ks % sr2lnkrfPhPr nb LB ks) (i % sr2lnkrfPhPr nb LC ks) j

/-- Time of an entry. -/
def sr2lnkrfPhET (nb K Z Y : ℕ) : ℕ :=
  2 * sr2lnkrfPhPrT nb K Z + 4 * sr2lnkrexmLdT Y Y + 1000 + nb * (sr2lnkrfPhBjT nb K Z Y + 50)

/-- Time of the size. -/
def sr2lnkrfPhNT (nb K Z : ℕ) : ℕ := 3 * sr2lnkrfPhPrT nb K Z + 40

theorem sr2lnkrfPh_getD_le {l : List ℕ} {B : ℕ} (hP : ∀ y ∈ l, y ≤ B) (k : ℕ) :
    l.getD k 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : l[k]? with _ | y
  · simp
  · simpa using hP y (List.mem_of_getElem? h)

theorem sr2lnkrfPh_bj_le1 {nb : ℕ} {LA LB LC LO PSI : List ℕ} {ks : ℕ → ℕ}
    (hP : ∀ y ∈ PSI, y ≤ 1) (acu abu cu j : ℕ) :
    sr2lnkrfPhBj nb LA LB LC LO PSI ks acu abu cu j ≤ 1 := by
  unfold sr2lnkrfPhBj
  exact Finset.prod_le_one' fun i _ => sr2lnkrfPh_getD_le hP _

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
theorem sr2lnkrfPh_ee {E : List ℕ} {nb : ℕ} {LA LB LC LO PSI : List ℕ} {ks : ℕ → ℕ}
    {KS K Y V Z i : ℕ} (H : Sr2lnkrfPhH ν S PB nb LA LB LC LO PSI ks KS K Y V Z)
    (hE : E.length = 5) (e3 : E.getD 3 0 = KS) (e4 : E.getD 4 0 = i) (hi : i ≤ Y)
    (hW : ((64 * (Y + Z + 2) : ℕ) : ℤ) ≤ W) (hV : ((Y + V + Z + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfPhEE nb LA LB LC LO PSI) E
      (sr2lnkrfPhEv nb LA LB LC LO PSI ks i) (sr2lnkrfPhET nb K Z Y) := by
  have hWn : ∀ m : ℕ, m ≤ 64 * (Y + Z + 2) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have hWv : ∀ m : ℕ, m ≤ Y + V + Z + 2 → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hV
  have hW1 : ((Y + V + Z + 2 : ℕ) : ℤ) ≤ W := hV
  set PC := sr2lnkrfPhPr nb LC ks with hPC
  set PB' := sr2lnkrfPhPr nb LB ks with hPB
  have pc1 : 1 ≤ PC := sr2lnkrfPh_pr_pos H.C1
  have pb1 : 1 ≤ PB' := sr2lnkrfPh_pr_pos H.B1
  have pcY := H.pC; have pbY := H.pB
  have G5 := sr2lnkrfPh_pr (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (X := LC)
    hE (by omega) e3 H.mks H.kS H.kP H.kK H.C1 H.CZ H.Cl (H.pC.trans (Nat.le_add_right _ _)) (by have := H.KSZ; omega) hW1
  set E5 := E ++ [PC] with hE5
  have l5 : E5.length = 6 := by simp [hE5, hE]
  have G6 := sr2lnkrfPh_pr (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E5) (X := LB)
    l5 (by omega) (sr2lnkrfPh_gL _ (by omega) e3) H.mks H.kS H.kP H.kK H.B1 H.BZ H.Bl (H.pB.trans (Nat.le_add_right _ _))
    (by have := H.KSZ; omega) hW1
  set E6 := E5 ++ [PB'] with hE6
  have l6 : E6.length = 7 := by simp [hE6, l5]
  have g6 : ∀ {k y}, k < 5 → E.getD k 0 = y → E6.getD k 0 = y := fun hk h =>
    sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) h)
  have vi := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E6) (k := 4)
    (by omega) (g6 (by omega) e4) (hWn i (by omega))
  have vc := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E6 ++ [i]) (k := 5)
    (by simp; omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega)
      (sr2lnkrfPh_gT hE _))) (hWn PC (by omega))
  have G7 := ldiv (ℓ := 7) l6 vi vc pc1 (hWn _ (by omega))
  set q := i / PC with hq
  have hqY : q ≤ Y := (Nat.div_le_self _ _).trans hi
  set E7 := E6 ++ [q] with hE7
  have l7 : E7.length = 8 := by simp [hE7, l6]
  have e75 : E7.getD 5 0 = PC := sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega)
    (sr2lnkrfPh_gT hE _))
  have e76 : E7.getD 6 0 = PB' := sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gT l5 _)
  have e77 : E7.getD 7 0 = q := sr2lnkrfPh_gT l6 _
  have vq := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E7) (k := 7)
    (by omega) e77 (hWn q (by omega))
  have vb := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E7 ++ [q]) (k := 6)
    (by simp; omega) (sr2lnkrfPh_gL _ (by omega) e76) (hWn PB' (by omega))
  have G8 := ldiv (ℓ := 8) l7 vq vb pb1 (hWn _ (by omega))
  set acu := q / PB' with hacu
  set E8 := E7 ++ [acu] with hE8
  have l8 : E8.length = 9 := by simp [hE8, l7]
  have vq' := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E8) (k := 7)
    (by omega) (sr2lnkrfPh_gL _ (by omega) e77) (hWn q (by omega))
  have vb' := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E8 ++ [q]) (k := 6)
    (by simp; omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) e76))
    (hWn PB' (by omega))
  have G9 := lmd (ℓ := 9) l8 vq' vb' pb1 (hWn _ (by omega))
  set abu := q % PB' with habu
  set E9 := E8 ++ [abu] with hE9
  have l9 : E9.length = 10 := by simp [hE9, l8]
  have g9 : ∀ {k y}, k < 8 → E7.getD k 0 = y → E9.getD k 0 = y := fun hk h =>
    sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) h)
  have vi' := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E9) (k := 4)
    (by omega) (g9 (by omega) (sr2lnkrfPh_gL _ (by omega) (g6 (by omega) e4))) (hWn i (by omega))
  have vc' := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E9 ++ [i]) (k := 5)
    (by simp; omega) (sr2lnkrfPh_gL _ (by omega) (g9 (by omega) e75)) (hWn PC (by omega))
  have G10 := lmd (ℓ := 10) l9 vi' vc' pc1 (hWn _ (by omega))
  set cu := i % PC with hcu
  set E10 := E9 ++ [cu] with hE10
  have l10 : E10.length = 11 := by simp [hE10, l9]
  have hacuY : acu ≤ Y := (Nat.div_le_self _ _).trans hqY
  have habuY : abu ≤ Y := (Nat.mod_le _ _).trans hqY
  have hcuY : cu ≤ Y := (Nat.mod_le _ _).trans hi
  have Gp := prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E10)
    (fun j => sr2lnkrfPhBj nb LA LB LC LO PSI ks acu abu cu j)
    (c (hWv nb (by have := H.KSZ; omega)))
    (by have := hWv (nb + 1) (by have := H.KSZ; omega); push_cast at this; exact this)
    (fun j hj => sr2lnkrfPh_bj (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (E := E10 ++ [j]) H (by simp [l10])
      (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (g9 (by omega)
        (sr2lnkrfPh_gL _ (by omega) (g6 (by omega) e3)))))
      (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega)
        (sr2lnkrfPh_gT l7 _))))
      (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gT l8 _)))
      (sr2lnkrfPh_gL _ (by omega) (sr2lnkrfPh_gT l9 _)) (sr2lnkrfPh_gT l10 _) hj
      hacuY habuY hcuY hW hV)
    (fun e _ => hWn _ (by
      have : ∏ j ∈ range e, sr2lnkrfPhBj nb LA LB LC LO PSI ks acu abu cu j ≤ 1 :=
        Finset.prod_le_one' fun j _ => sr2lnkrfPh_bj_le1 H.PZ _ _ _ _
      omega))
  have Hh := lett G5 (lett G6 (lett G7 (lett G8 (lett G9 (lett G10 Gp)))))
  refine Hh.mono ?_
  unfold sr2lnkrfPhET
  have h1 := sr2lnkrexm_ldT_mono (x := i) (y := PC) (X := Y) (Y := Y) hi pcY
  have h2 := sr2lnkrexm_ldT_mono (x := q) (y := PB') (X := Y) (Y := Y) hqY pbY
  have h3 := sr2lnkrexm_ldT_mono (x := q) (y := PB') (X := Y) (Y := Y) hqY pbY
  have h4 := sr2lnkrexm_ldT_mono (x := i) (y := PC) (X := Y) (Y := Y) hi pcY
  omega

theorem sr2lnkrfPh_ne {E : List ℕ} {nb : ℕ} {LA LB LC LO PSI : List ℕ} {ks : ℕ → ℕ}
    {KS K Y V Z : ℕ} (H : Sr2lnkrfPhH ν S PB nb LA LB LC LO PSI ks KS K Y V Z)
    (hE : E.length = 5) (e3 : E.getD 3 0 = KS)
    (hN : sr2lnkrfPhPr nb LA ks * sr2lnkrfPhPr nb LB ks * sr2lnkrfPhPr nb LC ks ≤ Y)
    (hW : ((64 * (Y + Z + 2) : ℕ) : ℤ) ≤ W) (hV : ((Y + V + Z + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfPhNE nb LA LB LC) E
      (sr2lnkrfPhPr nb LA ks * sr2lnkrfPhPr nb LB ks * sr2lnkrfPhPr nb LC ks)
      (sr2lnkrfPhNT nb K Z) := by
  have hWn : ∀ m : ℕ, m ≤ 64 * (Y + Z + 2) → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have hWv : ∀ m : ℕ, m ≤ Y + V + Z + 2 → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hV
  have hW1 : ((Y + V + Z + 2 : ℕ) : ℤ) ≤ W := hV
  have GA := sr2lnkrfPh_pr (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (X := LA)
    hE (by omega) e3 H.mks H.kS H.kP H.kK H.A1 H.AZ H.Al (H.pA.trans (Nat.le_add_right _ _)) (by have := H.KSZ; omega) hW1
  have GB := sr2lnkrfPh_pr (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (X := LB)
    hE (by omega) e3 H.mks H.kS H.kP H.kK H.B1 H.BZ H.Bl (H.pB.trans (Nat.le_add_right _ _)) (by have := H.KSZ; omega) hW1
  have GC := sr2lnkrfPh_pr (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (X := LC)
    hE (by omega) e3 H.mks H.kS H.kP H.kK H.C1 H.CZ H.Cl (H.pC.trans (Nat.le_add_right _ _)) (by have := H.KSZ; omega) hW1
  have hc1 := sr2lnkrfPh_pr_pos (ks := ks) H.C1
  have hAB : sr2lnkrfPhPr nb LA ks * sr2lnkrfPhPr nb LB ks ≤
      sr2lnkrfPhPr nb LA ks * sr2lnkrfPhPr nb LB ks * sr2lnkrfPhPr nb LC ks :=
    Nat.le_mul_of_pos_right _ hc1
  have H1 := mul (mul GA GB (hWn _ (by omega))) GC (hWn _ (by omega))
  refine H1.mono ?_
  unfold sr2lnkrfPhNT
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
# `sr2lnkra_fr_done`: the address words of the header (`ModSr2LayNestedKindRamFrDoneHw`)

Prefix `sr2lnkrfd`. The header words that are linear/bilinear in the sizes, read from the context
record `C` (cells `C + 10 = numJ`, `C + 11 = numR`, `C + 12 = nPv`, `C + 13 = OUT`):
`PCL = OUT + 12`, `BIN = PCL + numR·nPv`, `ROW = BIN + numR·nPv`, `MID = ROW + numR·nPv`,
`PHI = MID + numR·numJ` and `nCls = PA · numR` (`PA` an expression). All are read in an
environment with the context address `C` at level 5.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- Read the record cell `C + k` (`C` at level 5). -/
def sr2lnkrfdRd (k : ℕ) : Sr2lnkrexE := .ld (.add (.v 5) (.c k))

/-- The address words. -/
def sr2lnkrfdWPcl : Sr2lnkrexE := .add (sr2lnkrfdRd 13) (.c 12)
def sr2lnkrfdWBin : Sr2lnkrexE :=
  .add sr2lnkrfdWPcl (.mul (sr2lnkrfdRd 11) (sr2lnkrfdRd 12))
def sr2lnkrfdWRow : Sr2lnkrexE :=
  .add sr2lnkrfdWBin (.mul (sr2lnkrfdRd 11) (sr2lnkrfdRd 12))
def sr2lnkrfdWMid : Sr2lnkrexE :=
  .add sr2lnkrfdWRow (.mul (sr2lnkrfdRd 11) (sr2lnkrfdRd 12))
def sr2lnkrfdWPhi : Sr2lnkrexE :=
  .add sr2lnkrfdWMid (.mul (sr2lnkrfdRd 11) (sr2lnkrfdRd 10))
def sr2lnkrfdWCls (ePA : Sr2lnkrexE) : Sr2lnkrexE := .mul ePA (sr2lnkrfdRd 11)

/-- The context facts the address words read. -/
structure Sr2lnkrfdRc (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (C numJ numR nPv OUT : ℕ) : Prop where
  c10 : ν (C + 10) = numJ
  c11 : ν (C + 11) = numR
  c12 : ν (C + 12) = nPv
  c13 : ν (C + 13) = OUT
  cS : C + 13 < S
  cO : ∀ k, 10 ≤ k → k ≤ 13 → C + k < PB ∨ PB + D ≤ C + k
  SW : (S : ℤ) ≤ W
  bJ : (numJ : ℤ) ≤ W
  bR : (numR : ℤ) ≤ W
  bP : (nPv : ℤ) ≤ W
  bO : (OUT : ℤ) ≤ W

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- **A record cell.** -/
theorem sr2lnkrfd_rd {env : List ℕ} {C k y : ℕ} (hl : 5 < env.length) (hC : env.getD 5 0 = C)
    (hS : C + k < S) (hout : C + k < PB ∨ PB + D ≤ C + k) (hy : ν (C + k) = y)
    (hW : (y : ℤ) ≤ W) (hSW : (S : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfdRd k) env y 100 := by
  have hk : ((C + k : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast hS.le) hSW
  have h1 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hl hC
    (le_trans (by exact_mod_cast (show C ≤ C + k by omega)) hk)
  have h2 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := k)
    (le_trans (by exact_mod_cast (show k ≤ C + k by omega)) hk)
  have h12 := add h1 h2 hk
  exact (ldv h12 hS hout hy hW).mono (by omega)

variable {env : List ℕ} {C numJ numR nPv OUT : ℕ}

theorem sr2lnkrfd_rdc {k y : ℕ} (R : Sr2lnkrfdRc W S PB D ν C numJ numR nPv OUT)
    (hl : 5 < env.length) (hC : env.getD 5 0 = C) (hk0 : 10 ≤ k) (hk1 : k ≤ 13)
    (hy : ν (C + k) = y) (hW : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfdRd k) env y 100 :=
  sr2lnkrfd_rd hl hC (by have := R.cS; omega) (R.cO k hk0 hk1) hy hW R.SW

/-- **`PCL`, `BIN`, `ROW`, `MID`, `PHI`.** -/
theorem sr2lnkrfd_wadr (R : Sr2lnkrfdRc W S PB D ν C numJ numR nPv OUT)
    (hl : 5 < env.length) (hC : env.getD 5 0 = C)
    (hW : ((OUT + 12 + 3 * (numR * nPv) + numR * numJ : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lnkrfdWPcl env (OUT + 12) 300 ∧
    Sr2lnkrexG W S PB D ν sr2lnkrfdWBin env (OUT + 12 + numR * nPv) 600 ∧
    Sr2lnkrexG W S PB D ν sr2lnkrfdWRow env (OUT + 12 + numR * nPv + numR * nPv) 900 ∧
    Sr2lnkrexG W S PB D ν sr2lnkrfdWMid env
      (OUT + 12 + numR * nPv + numR * nPv + numR * nPv) 1200 ∧
    Sr2lnkrexG W S PB D ν sr2lnkrfdWPhi env
      (OUT + 12 + numR * nPv + numR * nPv + numR * nPv + numR * numJ) 1500 := by
  have hn : ∀ x : ℕ, x ≤ OUT + 12 + 3 * (numR * nPv) + numR * numJ → (x : ℤ) ≤ W :=
    fun x hx => le_trans (by exact_mod_cast hx) hW
  have rO := sr2lnkrfd_rdc R hl hC (k := 13) (by norm_num) le_rfl R.c13 R.bO
  have rR := sr2lnkrfd_rdc R hl hC (k := 11) (by norm_num) (by norm_num) R.c11 R.bR
  have rP := sr2lnkrfd_rdc R hl hC (k := 12) (by norm_num) (by norm_num) R.c12 R.bP
  have rJ := sr2lnkrfd_rdc R hl hC (k := 10) le_rfl (by norm_num) R.c10 R.bJ
  have c12 := c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 12)
    (hn _ (by omega))
  have pcl : Sr2lnkrexG W S PB D ν sr2lnkrfdWPcl env (OUT + 12) 300 :=
    (add rO c12 (hn _ (by omega))).mono (by omega)
  have mrp := mul rR rP (hn _ (by nlinarith [Nat.zero_le (numR * numJ)]))
  have mrj := mul rR rJ (hn _ (by nlinarith [Nat.zero_le (numR * nPv)]))
  have bin : Sr2lnkrexG W S PB D ν sr2lnkrfdWBin env (OUT + 12 + numR * nPv) 600 :=
    (add pcl mrp (hn _ (by omega))).mono (by omega)
  have row : Sr2lnkrexG W S PB D ν sr2lnkrfdWRow env (OUT + 12 + numR * nPv + numR * nPv) 900 :=
    (add bin mrp (hn _ (by nlinarith [Nat.zero_le (numR * numJ)]))).mono (by omega)
  have mid : Sr2lnkrexG W S PB D ν sr2lnkrfdWMid env
      (OUT + 12 + numR * nPv + numR * nPv + numR * nPv) 1200 :=
    (add row mrp (hn _ (by nlinarith [Nat.zero_le (numR * numJ)]))).mono (by omega)
  exact ⟨pcl, bin, row, mid, (add mid mrj (hn _ (by omega))).mono (by omega)⟩

/-- **`nCls = PA · numR`.** -/
theorem sr2lnkrfd_wcls {ePA : Sr2lnkrexE} {PA tPA : ℕ}
    (R : Sr2lnkrfdRc W S PB D ν C numJ numR nPv OUT)
    (hl : 5 < env.length) (hC : env.getD 5 0 = C)
    (hPA : Sr2lnkrexG W S PB D ν ePA env PA tPA) (hW : ((PA * numR : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrfdWCls ePA) env (PA * numR) (tPA + 120) := by
  have rR := sr2lnkrfd_rdc R hl hC (k := 11) (by norm_num) (by norm_num) R.c11 R.bR
  exact (mul hPA rR hW).mono (by omega)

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
# Nested kind RAM, wTups front end: the entry-table expression (`ModSr2LayNestedKindRamTuEt`)

Prefix `sr2lnkrtTuEt`. Generic.

The sorted edge rows at `REC` (8 words per row `q`: `[K, eg, rv, v, v', j, s1, cls]`, with
`s1 = slot + 1` if the child row/name are in range, else `0`) give the 9-word entry table
(ModSr2LayNestedKindRamTuFe/Fd) word by word: index `i`, row `q = i / 9`, word `f = i − 9q`.
Row `q` is *real* iff it starts its key group (`q = 0` or `K_{q−1} ≠ K_q`) and `s1 ≠ 0`.
* real: `[v', j, 0, R0 + nLm·q, s1 − 1, 0, 0, cls, cZ]`;
* dummy: `[0, DUMJ, 0, 0, 0, 0, 0, cZ, cZ]` (`LOFF + DUMJ` = two zero cells).
Header at `H`: `[REC, R0, nLm, cZ, DUMJ]`. **`sr2lnkrtTuEt_G`**: the rule of `sr2lnkrtTuEtE`
with value `sr2lnkrtTuEtV`; run it with `sr2lnkrtTuXf_meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section exprs

open Sr2lnkrexE

/-- `M[v k + m]`. -/
def sr2lnkrtTuEtL (k m : ℕ) : Sr2lnkrexE := .ld (.add (.v k) (.c m))

/-- The real flag (levels `3 q, 5 ra, 6 s1`). -/
def sr2lnkrtTuEtRe : Sr2lnkrexE :=
  .eq (.v 3) (.c 0) (.eq (.v 6) (.c 0) (.c 0) (.c 1))
    (.eq (.ld (.sub (.v 5) (.c 8))) (.ld (.v 5)) (.c 0) (.eq (.v 6) (.c 0) (.c 0) (.c 1)))

/-- The real word (levels `0 H, 3 q, 4 f, 5 ra, 6 s1`). -/
def sr2lnkrtTuEtRw : Sr2lnkrexE :=
  .eq (.v 4) (.c 0) (sr2lnkrtTuEtL 5 4) (.eq (.v 4) (.c 1) (sr2lnkrtTuEtL 5 5)
    (.eq (.v 4) (.c 3) (.add (sr2lnkrtTuEtL 0 1) (.mul (sr2lnkrtTuEtL 0 2) (.v 3)))
      (.eq (.v 4) (.c 4) (.sub (.v 6) (.c 1)) (.eq (.v 4) (.c 7) (sr2lnkrtTuEtL 5 7)
        (.eq (.v 4) (.c 8) (sr2lnkrtTuEtL 0 3) (.c 0))))))

/-- The dummy word. -/
def sr2lnkrtTuEtDw : Sr2lnkrexE :=
  .eq (.v 4) (.c 1) (sr2lnkrtTuEtL 0 4) (.lt (.v 4) (.c 7) (.c 0) (sr2lnkrtTuEtL 0 3))

/-- **The entry-table expression** at `[H, PB, i]`. -/
def sr2lnkrtTuEtE : Sr2lnkrexE :=
  .lett (sr2lnkrexmLdiv 3 (.v 2) (.c 9))
    (.lett (.sub (.v 2) (.mul (.c 9) (.v 3)))
      (.lett (.add (.ld (.v 0)) (.mul (.c 8) (.v 3)))
        (.lett (sr2lnkrtTuEtL 5 6)
          (.lett sr2lnkrtTuEtRe (.eq (.v 7) (.c 1) sr2lnkrtTuEtRw sr2lnkrtTuEtDw)))))

end exprs

/-- The real flag value. -/
def sr2lnkrtTuEtRv (q s1 kp kq : ℕ) : ℕ :=
  if q = 0 then (if s1 = 0 then 0 else 1) else if kp = kq then 0 else (if s1 = 0 then 0 else 1)

/-- The real word value. -/
def sr2lnkrtTuEtRwv (r : ℕ → ℕ) (R0 nLm cZ q f : ℕ) : ℕ :=
  if f = 0 then r 4 else if f = 1 then r 5 else if f = 3 then R0 + nLm * q else
  if f = 4 then r 6 - 1 else if f = 7 then r 7 else if f = 8 then cZ else 0

/-- The dummy word value. -/
def sr2lnkrtTuEtDwv (cZ DUMJ f : ℕ) : ℕ := if f = 1 then DUMJ else if f < 7 then 0 else cZ

/-- **The value** at index `i` from the rows `row q c`. -/
def sr2lnkrtTuEtV (row : ℕ → ℕ → ℕ) (R0 nLm cZ DUMJ i : ℕ) : ℕ :=
  if sr2lnkrtTuEtRv (i / 9) (row (i / 9) 6) (row (i / 9 - 1) 0) (row (i / 9) 0) = 1 then
    sr2lnkrtTuEtRwv (row (i / 9)) R0 nLm cZ (i / 9) (i - 9 * (i / 9))
  else sr2lnkrtTuEtDwv cZ DUMJ (i - 9 * (i / 9))

/-- The time bound. -/
def sr2lnkrtTuEtT (M : ℕ) : ℕ := 3000 + sr2lnkrexmLdT M 9

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem sr2lnkrtTuEt_ldo {k m a y : ℕ} (hk : k < env.length) (ha : env.getD k 0 = a)
    (hPS : PB ≤ S) (hPW : (PB : ℤ) ≤ W) (hr : a + m < PB) (hy : ν (a + m) = y)
    (hyW : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuEtL k m) env y 70 := by
  have hW : ∀ z < PB, (z : ℤ) ≤ W := fun z hz => le_trans (by exact_mod_cast hz.le) hPW
  unfold sr2lnkrtTuEtL
  exact Sr2lnkrexG.mono (ldv (add (vat hk ha (hW a (by omega))) (c (hW m (by omega))) (hW _ hr))
    (by omega) (Or.inl hr) hy hyW) (by omega)

end Sr2lnkrexG

/-- The hypotheses of the entry expression at row `q`. -/
structure Sr2lnkrtTuEtH (W : ℤ) (S PB : ℕ) (ν : ℕ → ℤ) (H REC R0 nLm cZ DUMJ : ℕ)
    (row : ℕ → ℕ → ℕ) (q : ℕ) : Prop where
  PS : PB ≤ S
  PW : (PB : ℤ) ≤ W
  hd : H + 4 < PB ∧ ν H = REC ∧ ν (H + 1) = R0 ∧ ν (H + 2) = nLm ∧ ν (H + 3) = cZ ∧
    ν (H + 4) = DUMJ
  rw : REC + 8 * q + 8 ≤ PB ∧ ∀ c < 8, ν (REC + 8 * q + c) = row q c
  rwp : 0 < q → ν (REC + 8 * (q - 1)) = row (q - 1) 0
  bnd : ((R0 + nLm * q : ℕ) : ℤ) ≤ W ∧ (cZ : ℤ) ≤ W ∧ (DUMJ : ℤ) ≤ W ∧
    (row (q - 1) 0 : ℤ) ≤ W ∧ (∀ c < 8, (row q c : ℤ) ≤ W) ∧ (R0 : ℤ) ≤ W ∧ (nLm : ℤ) ≤ W

set_option maxHeartbeats 4000000 in
/-- **The rule of the entry expression.** -/
theorem sr2lnkrtTuEt_G {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {H REC R0 nLm cZ DUMJ i M : ℕ}
    {row : ℕ → ℕ → ℕ} (h : Sr2lnkrtTuEtH W S PB ν H REC R0 nLm cZ DUMJ row (i / 9))
    (hiM : i ≤ M) (hMW : ((16 * (M + 11) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lnkrtTuEtE [H, PB, i] (sr2lnkrtTuEtV row R0 nLm cZ DUMJ i)
      (sr2lnkrtTuEtT M) := by
  obtain ⟨hPS, hPW, ⟨hH, n0, n1, n2, n3, n4⟩, ⟨hR, hrw⟩, hrp, ⟨b1, b2, b3, b4, b5, b6, b7⟩⟩ := h
  have hW : ∀ z < PB, (z : ℤ) ≤ W := fun z hz => le_trans (by exact_mod_cast hz.le) hPW
  have hWM : ∀ z ≤ 16 * (M + 11), (z : ℤ) ≤ W := fun z hz => le_trans (by exact_mod_cast hz) hMW
  set q := i / 9 with hq
  set f := i - 9 * q with hf
  have hf9 : f < 9 := by have := Nat.mod_add_div i 9; have := Nat.mod_lt i (by norm_num : 9 > 0); omega
  have hqM : q ≤ M := by have := Nat.div_le_self i 9; omega
  -- level 3: q
  have g3 : Sr2lnkrexG W S PB D ν (sr2lnkrexmLdiv 3 (.v 2) (.c 9)) [H, PB, i] q
      (15 + 10 + sr2lnkrexmLdT i 9) :=
    Sr2lnkrexG.ldiv (by simp) (Sr2lnkrexG.vat (y := i) (by simp) rfl (hWM i (by omega)))
      (Sr2lnkrexG.c (hWM 9 (by omega))) (by norm_num) (hWM _ (by omega))
  -- level 4: f
  have e3 : ∀ k, k < 3 → ([H, PB, i, q] : List ℕ).getD k 0 = ([H, PB, i] : List ℕ).getD k 0 :=
    fun k hk => by interval_cases k <;> rfl
  have g4 : Sr2lnkrexG W S PB D ν (.sub (.v 2) (.mul (.c 9) (.v 3))) [H, PB, i, q] f 92 := by
    have a := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := [H, PB, i, q]) (k := 2) (y := i)
        (by simp) rfl (by simpa using hWM i (by omega))
    have b := Sr2lnkrexG.mul (Sr2lnkrexG.c (env := [H, PB, i, q]) (hWM 9 (by omega)))
      (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := [H, PB, i, q]) (k := 3) (y := q)
        (by simp) rfl (by simpa using hWM q (by omega)))
      (hWM _ (by have := Nat.div_mul_le_self i 9; omega))
    exact (Sr2lnkrexG.sub a b).mono (by omega)
  -- level 5: ra
  have hra : REC + 8 * q < PB := by omega
  have g5 : Sr2lnkrexG W S PB D ν (.add (.ld (.v 0)) (.mul (.c 8) (.v 3))) [H, PB, i, q, f]
      (REC + 8 * q) 120 := by
    have a := Sr2lnkrexG.ldv (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := [H, PB, i, q, f]) (k := 0) (y := H)
        (by simp) rfl (by simpa using hW H (by omega)))
      (by omega) (Or.inl (by omega)) n0 (hW REC (by omega))
    have b := Sr2lnkrexG.mul (Sr2lnkrexG.c (env := [H, PB, i, q, f]) (W := W) (S := S) (PB := PB)
      (D := D) (ν := ν) (hWM 8 (by omega)))
      (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (env := [H, PB, i, q, f]) (k := 3) (y := q)
        (by simp) rfl (by simpa using hWM q (by omega)))
      (hW _ (by omega))
    exact (Sr2lnkrexG.add a b (hW _ hra)).mono (by omega)
  -- level 6: s1
  have g6 : Sr2lnkrexG W S PB D ν (sr2lnkrtTuEtL 5 6) [H, PB, i, q, f, REC + 8 * q]
      (row q 6) 70 :=
    Sr2lnkrexG.sr2lnkrtTuEt_ldo (a := REC + 8 * q) (by simp) rfl hPS hPW (by omega) (hrw 6 (by omega))
      (b5 6 (by omega))
  -- level 7: the real flag
  set E6 : List ℕ := [H, PB, i, q, f, REC + 8 * q, row q 6] with hE6
  have gs1 : Sr2lnkrexG W S PB D ν (.eq (.v 6) (.c 0) (.c 0) (.c 1)) E6
      (if row q 6 = 0 then 0 else 1) 50 := by
    have g := Sr2lnkrexG.eq (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := E6) (k := 6) (y := row q 6)
        (by simp [hE6]) rfl (by simpa [hE6] using b5 6 (by omega)))
      (Sr2lnkrexG.c (hWM 0 (by omega))) (fun _ => Sr2lnkrexG.c (hWM 0 (by omega)))
      (fun _ => Sr2lnkrexG.c (hWM 1 (by omega)))
    simpa [hE6] using g.mono (by omega)
  have g7 : Sr2lnkrexG W S PB D ν sr2lnkrtTuEtRe E6
      (sr2lnkrtTuEtRv q (row q 6) (row (q - 1) 0) (row q 0)) 300 := by
    have gq := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E6) (k := 3) (y := q)
        (by simp [hE6]) rfl (by simpa [hE6] using hWM q (by omega))
    have g := Sr2lnkrexG.eq (p := .eq (.v 6) (.c 0) (.c 0) (.c 1))
      (q := .eq (.ld (.sub (.v 5) (.c 8))) (.ld (.v 5)) (.c 0) (.eq (.v 6) (.c 0) (.c 0) (.c 1)))
      (vq := if row (q - 1) 0 = row q 0 then 0 else (if row q 6 = 0 then 0 else 1)) (tq := 230)
      gq (Sr2lnkrexG.c (hWM 0 (by omega))) (fun _ => gs1) (fun hq0 => by
        have gr := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E6)
          (k := 5) (y := REC + 8 * q) (by simp [hE6]) rfl (by simpa [hE6] using hW _ hra)
        have gp := Sr2lnkrexG.ldv (Sr2lnkrexG.sub gr (Sr2lnkrexG.c (hWM 8 (by omega))))
          (by omega) (Or.inl (by omega))
          (by rw [show REC + 8 * q - 8 = REC + 8 * (q - 1) by omega]; exact hrp (by omega)) b4
        have gk := Sr2lnkrexG.ldv gr (by omega) (Or.inl hra)
          (by have := hrw 0 (by omega); simpa using this) (b5 0 (by omega))
        have g' := Sr2lnkrexG.eq (p := .c 0) (vp := 0) (tp := 10) gp gk
          (fun _ => Sr2lnkrexG.c (hWM 0 (by omega))) (fun _ => gs1)
        exact g'.mono (by omega))
    simp only [sr2lnkrtTuEtRe, sr2lnkrtTuEtRv]
    exact g.mono (by omega)
  -- level 8: the words
  set E7 : List ℕ := E6 ++ [sr2lnkrtTuEtRv q (row q 6) (row (q - 1) 0) (row q 0)] with hE7
  have gf : ∀ m ≤ 8, Sr2lnkrexG W S PB D ν (.c m) E7 m 10 := fun m hm =>
    Sr2lnkrexG.c (hWM m (by omega))
  have gv4 : Sr2lnkrexG W S PB D ν (.v 4) E7 f 15 :=
    Sr2lnkrexG.v (by simp [hE7, hE6]) (by simpa [hE7, hE6] using hWM f (by omega))
  have gL5 : ∀ c < 8, Sr2lnkrexG W S PB D ν (sr2lnkrtTuEtL 5 c) E7 (row q c) 70 := fun c hc =>
    Sr2lnkrexG.sr2lnkrtTuEt_ldo (a := REC + 8 * q) (by simp [hE7, hE6]) (by simp [hE7, hE6]) hPS
      hPW (by omega) (hrw c hc) (b5 c hc)
  have gH : ∀ m ≤ 4, ∀ y : ℕ, ν (H + m) = (y : ℤ) → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuEtL 0 m) E7 y 70 := fun m hm y hy hyW =>
    Sr2lnkrexG.sr2lnkrtTuEt_ldo (a := H) (by simp [hE7, hE6]) (by simp [hE7, hE6]) hPS hPW
      (by omega) hy hyW
  have gR0 := gH 1 (by omega) R0 n1 b6
  have gnL := gH 2 (by omega) nLm n2 b7
  have gv3 : Sr2lnkrexG W S PB D ν (.v 3) E7 q 15 :=
    Sr2lnkrexG.v (by simp [hE7, hE6]) (by simpa [hE7, hE6] using hWM q (by omega))
  have gw3 := Sr2lnkrexG.add gR0 (Sr2lnkrexG.mul gnL gv3 (le_trans (by
    exact_mod_cast (Nat.le_add_left _ _)) b1)) b1
  have gv6 : Sr2lnkrexG W S PB D ν (.v 6) E7 (row q 6) 15 :=
    Sr2lnkrexG.v (by simp [hE7, hE6]) (by simpa [hE7, hE6] using b5 6 (by omega))
  have gs := Sr2lnkrexG.sub gv6 (gf 1 (by omega))
  have gZ := gH 3 (by omega) cZ n3 b2
  have r8 := Sr2lnkrexG.eq gv4 (gf 8 le_rfl) (fun _ => gZ) (fun _ => gf 0 (by omega))
  have r7 := Sr2lnkrexG.eq gv4 (gf 7 (by omega)) (fun _ => gL5 7 (by omega)) (fun _ => r8)
  have r4 := Sr2lnkrexG.eq gv4 (gf 4 (by omega)) (fun _ => gs) (fun _ => r7)
  have r3 := Sr2lnkrexG.eq gv4 (gf 3 (by omega)) (fun _ => gw3) (fun _ => r4)
  have r1 := Sr2lnkrexG.eq gv4 (gf 1 (by omega)) (fun _ => gL5 5 (by omega)) (fun _ => r3)
  have r0 := Sr2lnkrexG.eq gv4 (gf 0 (by omega)) (fun _ => gL5 4 (by omega)) (fun _ => r1)
  have gRw : Sr2lnkrexG W S PB D ν sr2lnkrtTuEtRw E7 (sr2lnkrtTuEtRwv (row q) R0 nLm cZ q f)
      700 := by
    simp only [sr2lnkrtTuEtRw, sr2lnkrtTuEtRwv]
    exact r0.mono (by simp only [max_def]; split_ifs <;> omega)
  have d7 := Sr2lnkrexG.lt gv4 (gf 7 (by omega)) (fun _ => gf 0 (by omega)) (fun _ => gZ)
  have d1 := Sr2lnkrexG.eq gv4 (gf 1 (by omega)) (fun _ => gH 4 (by omega) DUMJ n4 b3)
    (fun _ => d7)
  have gDw : Sr2lnkrexG W S PB D ν sr2lnkrtTuEtDw E7 (sr2lnkrtTuEtDwv cZ DUMJ f) 300 := by
    simp only [sr2lnkrtTuEtDw, sr2lnkrtTuEtDwv]
    exact d1.mono (by simp only [max_def]; split_ifs <;> omega)
  have gv7 : Sr2lnkrexG W S PB D ν (.v 7) E7
      (sr2lnkrtTuEtRv q (row q 6) (row (q - 1) 0) (row q 0)) 15 :=
    Sr2lnkrexG.v (by simp [hE7, hE6]) (by
      simp only [hE7, hE6]
      have : sr2lnkrtTuEtRv q (row q 6) (row (q - 1) 0) (row q 0) ≤ 1 := by
        unfold sr2lnkrtTuEtRv; split_ifs <;> omega
      simpa using hWM _ (by omega))
  have gtop := Sr2lnkrexG.eq gv7 (gf 1 (by omega)) (fun _ => gRw) (fun _ => gDw)
  have hT := sr2lnkrexm_ldT_mono (x := i) (y := 9) (X := M) (Y := 9) hiM le_rfl
  have g := Sr2lnkrexG.lett g3 (Sr2lnkrexG.lett g4 (Sr2lnkrexG.lett g5 (Sr2lnkrexG.lett g6
    (Sr2lnkrexG.lett g7 gtop))))
  unfold sr2lnkrtTuEtV
  exact g.mono (by unfold sr2lnkrtTuEtT; simp only [max_def]; split_ifs <;> omega)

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
# Nested kind RAM, wTups front end: group starts and the RPB blocks (`ModSr2LayNestedKindRamTuGs`)

Prefix `sr2lnkrtTuGs`. Generic (any sorted width-8 rows
`row q c` at `REC + 8q + c`, key `K q = row q 0` monotone, `eg = row q 1`, `rv = row q 2`).

Header at `H`: `[REC, STA, nLm, n]`.
* `ST[i] = sr2lnkrtTuGsSt K i` (the start of the key group of `i`): expression
  `sr2lnkrtTuGsStE`, rule **`sr2lnkrtTuGsSt_G`** (run with `sr2lnkrtTuXf_meets`, `A = STA`).
* RPB scatter: address `sr2lnkrtTuGsAdE` (value `sr2lnkrtTuGsAd`: `nLm·ST[i] + eg` if
  `eg < nLm`, else the dump `nLm·n`), word `sr2lnkrtTuGsRvE` (`= rv`), rules
  **`sr2lnkrtTuGsAd_G`**, **`sr2lnkrtTuGsRv_G`** (run with `sr2lnkrtTuXs_meets`, `K = nLm·n+1`).
* **`sr2lnkrtTuGs_final`**: after the scatter, block `q` (a start) holds at `nLm·q + eg q'` the
  word `rv q'` of every row `q'` of its group, provided rows with equal `(K, eg)` have equal `rv`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## Pure facts -/

/-- The start of the key group of `i`. -/
def sr2lnkrtTuGsSt (K : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if K i = K (i + 1) then sr2lnkrtTuGsSt K i else i + 1

/-- A group start. -/
def sr2lnkrtTuGsIs (K : ℕ → ℕ) (q : ℕ) : Prop := q = 0 ∨ K (q - 1) ≠ K q

theorem sr2lnkrtTuGs_st_le (K : ℕ → ℕ) : ∀ i, sr2lnkrtTuGsSt K i ≤ i
  | 0 => le_rfl
  | i + 1 => by
    simp only [sr2lnkrtTuGsSt]; split_ifs
    · exact le_trans (sr2lnkrtTuGs_st_le K i) (Nat.le_succ i)
    · exact le_rfl

theorem sr2lnkrtTuGs_st_key (K : ℕ → ℕ) : ∀ i, K (sr2lnkrtTuGsSt K i) = K i
  | 0 => rfl
  | i + 1 => by
    simp only [sr2lnkrtTuGsSt]; split_ifs with h
    · rw [sr2lnkrtTuGs_st_key K i, h]
    · rfl

theorem sr2lnkrtTuGs_st_is (K : ℕ → ℕ) : ∀ i, sr2lnkrtTuGsIs K (sr2lnkrtTuGsSt K i)
  | 0 => Or.inl rfl
  | i + 1 => by
    simp only [sr2lnkrtTuGsSt]; split_ifs with h
    · exact sr2lnkrtTuGs_st_is K i
    · exact Or.inr (by simpa using h)

/-- Two starts with one key are equal (keys monotone). -/
theorem sr2lnkrtTuGs_is_uniq {K : ℕ → ℕ} {n : ℕ} (hmono : ∀ a b, a ≤ b → b < n → K a ≤ K b)
    {a b : ℕ} (ha : a < n) (hb : b < n) (hia : sr2lnkrtTuGsIs K a) (hib : sr2lnkrtTuGsIs K b)
    (hk : K a = K b) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rcases hib with h0 | h1
    · omega
    · have := hmono a (b - 1) (by omega) (by omega)
      have := hmono (b - 1) b (by omega) hb
      omega
  · rcases hia with h0 | h1
    · omega
    · have := hmono b (a - 1) (by omega) (by omega)
      have := hmono (a - 1) a (by omega) ha
      omega

theorem sr2lnkrtTuGs_st_eq {K : ℕ → ℕ} {n : ℕ} (hmono : ∀ a b, a ≤ b → b < n → K a ≤ K b)
    {q q' : ℕ} (hq : q < n) (hq' : q' < n) (hs : sr2lnkrtTuGsIs K q) (hk : K q' = K q) :
    sr2lnkrtTuGsSt K q' = q :=
  sr2lnkrtTuGs_is_uniq hmono (lt_of_le_of_lt (sr2lnkrtTuGs_st_le K q') hq') hq
    (sr2lnkrtTuGs_st_is K q') hs ((sr2lnkrtTuGs_st_key K q').trans hk)

/-- The scatter address. -/
def sr2lnkrtTuGsAd (row : ℕ → ℕ → ℕ) (nLm n i : ℕ) : ℕ :=
  if row i 1 < nLm then nLm * sr2lnkrtTuGsSt (fun q => row q 0) i + row i 1 else nLm * n

theorem sr2lnkrtTuGs_ad_lt {row : ℕ → ℕ → ℕ} {nLm n i : ℕ} (hi : i < n) :
    sr2lnkrtTuGsAd row nLm n i < nLm * n + 1 := by
  unfold sr2lnkrtTuGsAd; split_ifs with h
  · have := sr2lnkrtTuGs_st_le (fun q => row q 0) i
    have : nLm * (sr2lnkrtTuGsSt (fun q => row q 0) i + 1) ≤ nLm * n :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  · omega

theorem sr2lnkrtTuGs_blk {nLm b₁ b₂ g₁ g₂ : ℕ} (h₁ : g₁ < nLm) (h₂ : g₂ < nLm)
    (h : nLm * b₁ + g₁ = nLm * b₂ + g₂) : b₁ = b₂ ∧ g₁ = g₂ := by
  have hp : 0 < nLm := by omega
  have e1 : (nLm * b₁ + g₁) / nLm = b₁ := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h₁, zero_add]
  have e2 : (nLm * b₂ + g₂) / nLm = b₂ := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h₂, zero_add]
  have hb : b₁ = b₂ := by rw [← e1, ← e2, h]
  subst hb; exact ⟨rfl, by omega⟩

/-- **The RPB blocks after the scatter.** -/
theorem sr2lnkrtTuGs_final {row : ℕ → ℕ → ℕ} {nLm n : ℕ} {c0 : ℕ → ℤ}
    (hmono : ∀ a b, a ≤ b → b < n → row a 0 ≤ row b 0)
    (hag : ∀ a < n, ∀ b < n, row a 0 = row b 0 → row a 1 = row b 1 → row a 2 = row b 2)
    {q q' : ℕ} (hq : q < n) (hs : sr2lnkrtTuGsIs (fun q => row q 0) q) (hq' : q' < n)
    (hk : row q' 0 = row q 0) (hg : row q' 1 < nLm) :
    sr2lnkrtTuSvC (sr2lnkrtTuGsAd row nLm n) (fun i => (row i 2 : ℤ)) c0 n
      (nLm * q + row q' 1) = row q' 2 := by
  have hst := sr2lnkrtTuGs_st_eq (K := fun q => row q 0) hmono hq hq' hs hk
  refine sr2lnkrtTuSv_final n ⟨q', hq', ?_⟩ ?_
  · simp only [sr2lnkrtTuGsAd, hg, ↓reduceIte, hst]
  · intro i hi hadr
    simp only [sr2lnkrtTuGsAd] at hadr
    split_ifs at hadr with h
    · obtain ⟨h1, h2⟩ := sr2lnkrtTuGs_blk h hg hadr
      have hki : row i 0 = row q' 0 := by
        have e : row (sr2lnkrtTuGsSt (fun q => row q 0) i) 0 = row i 0 :=
          sr2lnkrtTuGs_st_key (fun q => row q 0) i
        rw [← e, h1, hk]
      rw [hag i hi q' hq' hki h2]
    · exfalso
      have : nLm * (q + 1) ≤ nLm * n := Nat.mul_le_mul_left _ hq
      nlinarith

/-! ## Expressions -/

section exprs

open Sr2lnkrexE

/-- `REC + 8 i` at `[H, PB, i]`. -/
def sr2lnkrtTuGsRa : Sr2lnkrexE := .add (.ld (.v 0)) (.mul (.c 8) (.v 2))

/-- `M[REC + 8 i + c]`. -/
def sr2lnkrtTuGsRd (c : ℕ) : Sr2lnkrexE := .ld (.add sr2lnkrtTuGsRa (.c c))

/-- `M[H + m]`. -/
def sr2lnkrtTuGsHd (m : ℕ) : Sr2lnkrexE := .ld (.add (.v 0) (.c m))

/-- **The group-start expression.** -/
def sr2lnkrtTuGsStE : Sr2lnkrexE :=
  .eq (.v 2) (.c 0) (.c 0)
    (.eq (.ld (.sub sr2lnkrtTuGsRa (.c 8))) (sr2lnkrtTuGsRd 0)
      (.ld (.sub (.add (sr2lnkrtTuGsHd 1) (.v 2)) (.c 1))) (.v 2))

/-- **The scatter address expression.** -/
def sr2lnkrtTuGsAdE : Sr2lnkrexE :=
  .lt (sr2lnkrtTuGsRd 1) (sr2lnkrtTuGsHd 2)
    (.add (.mul (sr2lnkrtTuGsHd 2) (.ld (.add (sr2lnkrtTuGsHd 1) (.v 2)))) (sr2lnkrtTuGsRd 1))
    (.mul (sr2lnkrtTuGsHd 2) (sr2lnkrtTuGsHd 3))

/-- **The scatter word expression.** -/
def sr2lnkrtTuGsRvE : Sr2lnkrexE := sr2lnkrtTuGsRd 2

end exprs

/-! ## Rules -/

/-- The common hypotheses at round `i`. -/
structure Sr2lnkrtTuGsH (W : ℤ) (S PB : ℕ) (ν : ℕ → ℤ) (H REC STA nLm n : ℕ)
    (row : ℕ → ℕ → ℕ) (i : ℕ) : Prop where
  PS : PB ≤ S
  PW : (PB : ℤ) ≤ W
  hd : H + 3 < PB ∧ ν H = REC ∧ ν (H + 1) = STA ∧ ν (H + 2) = nLm ∧ ν (H + 3) = n
  rw : REC + 8 * i + 8 ≤ PB ∧ ∀ c < 3, ν (REC + 8 * i + c) = row i c
  rwp : 0 < i → ν (REC + 8 * (i - 1)) = row (i - 1) 0
  st : STA + i < PB
  bnd : (∀ c < 3, (row i c : ℤ) ≤ W) ∧ (row (i - 1) 0 : ℤ) ≤ W ∧ ((nLm * n : ℕ) : ℤ) ≤ W ∧
    (n : ℤ) ≤ W

namespace Sr2lnkrtTuGsH

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {H REC STA nLm n : ℕ} {row : ℕ → ℕ → ℕ} {i : ℕ}

theorem wle (h : Sr2lnkrtTuGsH W S PB ν H REC STA nLm n row i) {z : ℕ} (hz : z < PB) :
    (z : ℤ) ≤ W := le_trans (by exact_mod_cast hz.le) h.PW

theorem wle' (h : Sr2lnkrtTuGsH W S PB ν H REC STA nLm n row i) {z : ℕ} (hz : z ≤ PB) :
    (z : ℤ) ≤ W := le_trans (by exact_mod_cast hz) h.PW

theorem ra (h : Sr2lnkrtTuGsH W S PB ν H REC STA nLm n row i) :
    Sr2lnkrexG W S PB D ν sr2lnkrtTuGsRa [H, PB, i] (REC + 8 * i) 100 := by
  have hR := h.rw.1
  have hH := h.hd.1
  have a := Sr2lnkrexG.ldv (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [H, PB, i]) (k := 0) (y := H) (by simp) rfl (h.wle (by omega)))
    (by have := h.PS; omega) (Or.inl (by omega)) h.hd.2.1 (h.wle (by omega))
  have b := Sr2lnkrexG.mul (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [H, PB, i]) (h.wle' (z := 8) (by omega)))
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := [H, PB, i]) (k := 2) (y := i) (by simp) rfl (h.wle (by omega)))
    (h.wle (by omega))
  exact (Sr2lnkrexG.add a b (h.wle (by omega))).mono (by omega)

theorem rd (h : Sr2lnkrtTuGsH W S PB ν H REC STA nLm n row i) {c : ℕ} (hc : c < 3) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuGsRd c) [H, PB, i] (row i c) 150 := by
  have hR := h.rw.1
  have g := Sr2lnkrexG.ldv (Sr2lnkrexG.add (h.ra (D := D)) (Sr2lnkrexG.c (h.wle' (z := c) (by omega)))
    (h.wle (by omega))) (by have := h.PS; omega) (Or.inl (by omega)) (h.rw.2 c hc)
    (h.bnd.1 c hc)
  exact g.mono (by omega)

theorem hdr (h : Sr2lnkrtTuGsH W S PB ν H REC STA nLm n row i) {m y : ℕ} (hm : m ≤ 3)
    (hy : ν (H + m) = y) (hyW : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuGsHd m) [H, PB, i] y 70 := by
  have hH := h.hd.1
  have g := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (env := [H, PB, i]) (k := 0) (y := H) (by simp) rfl (h.wle (by omega)))
    (Sr2lnkrexG.c (h.wle' (z := m) (by omega))) (h.wle (by omega)))
    (by have := h.PS; omega) (Or.inl (by omega)) hy hyW
  exact g.mono (by omega)

end Sr2lnkrtTuGsH

set_option maxHeartbeats 2000000 in
/-- **The group-start rule** (`ν` holds the earlier values `ST[i'] = St i'`). -/
theorem sr2lnkrtTuGsSt_G {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {H REC STA nLm n : ℕ}
    {row : ℕ → ℕ → ℕ} {i : ℕ} (h : Sr2lnkrtTuGsH W S PB ν H REC STA nLm n row i)
    (hprev : 0 < i → ν (STA + (i - 1)) = sr2lnkrtTuGsSt (fun q => row q 0) (i - 1)) :
    Sr2lnkrexG W S PB D ν sr2lnkrtTuGsStE [H, PB, i] (sr2lnkrtTuGsSt (fun q => row q 0) i)
      600 := by
  have hst := h.st
  have hR := h.rw.1
  have gi := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := [H, PB, i]) (k := 2) (y := i) (by simp) rfl (h.wle (by omega))
  have g0 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := [H, PB, i]) (h.wle' (z := 0) (by omega))
  have g := Sr2lnkrexG.eq (vp := 0) (tp := 10)
    (vq := if row (i - 1) 0 = row i 0 then sr2lnkrtTuGsSt (fun q => row q 0) (i - 1) else i)
    (tq := 480) gi g0 (fun _ => g0) (fun hi0 => by
      have hi : 0 < i := Nat.pos_of_ne_zero hi0
      have gp := Sr2lnkrexG.ldv (Sr2lnkrexG.sub (h.ra (D := D)) (Sr2lnkrexG.c (h.wle' (z := 8) (by omega))))
        (by have := h.PS; omega) (Or.inl (by omega))
        (by rw [show REC + 8 * i - 8 = REC + 8 * (i - 1) by omega]; exact h.rwp hi) h.bnd.2.1
      have gk := h.rd (D := D) (c := 0) (by omega)
      have gS := h.hdr (D := D) (m := 1) (y := STA) (by omega) h.hd.2.2.1 (h.wle (by omega))
      have gs := Sr2lnkrexG.ldv (Sr2lnkrexG.sub (Sr2lnkrexG.add gS gi (h.wle (by omega)))
        (Sr2lnkrexG.c (h.wle' (z := 1) (by omega)))) (by have := h.PS; omega)
        (Or.inl (by omega)) (by rw [show STA + i - 1 = STA + (i - 1) by omega]; exact hprev hi)
        (h.wle (by have := sr2lnkrtTuGs_st_le (fun q => row q 0) (i - 1); omega))
      have g' := Sr2lnkrexG.eq gp gk (fun _ => gs) (fun _ => gi)
      exact g'.mono (by omega))
  have hv : (if i = 0 then 0 else if row (i - 1) 0 = row i 0 then
      sr2lnkrtTuGsSt (fun q => row q 0) (i - 1) else i) = sr2lnkrtTuGsSt (fun q => row q 0) i := by
    rcases i with _ | i
    · rfl
    · simp only [Nat.add_sub_cancel, sr2lnkrtTuGsSt, Nat.succ_ne_zero, if_false]
  rw [← hv]
  exact g.mono (by omega)

set_option maxHeartbeats 2000000 in
/-- **The scatter address rule** (`ν` holds `ST[i] = St i`). -/
theorem sr2lnkrtTuGsAd_G {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {H REC STA nLm n : ℕ}
    {row : ℕ → ℕ → ℕ} {i : ℕ} (h : Sr2lnkrtTuGsH W S PB ν H REC STA nLm n row i) (hi : i < n)
    (hS : ν (STA + i) = sr2lnkrtTuGsSt (fun q => row q 0) i) :
    Sr2lnkrexG W S PB D ν sr2lnkrtTuGsAdE [H, PB, i] (sr2lnkrtTuGsAd row nLm n i) 800 := by
  have hst := h.st
  have hlt := sr2lnkrtTuGs_ad_lt (row := row) (nLm := nLm) hi
  have hnn := h.bnd.2.2.1
  have hsl := sr2lnkrtTuGs_st_le (fun q => row q 0) i
  have hnW : ∀ z ≤ nLm * n, (z : ℤ) ≤ W := fun z hz => le_trans (by exact_mod_cast hz) hnn
  have hn1 : (nLm : ℤ) ≤ W := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · omega
    · exact hnW _ (Nat.le_mul_of_pos_right _ h0)
  have g1 := h.rd (D := D) (c := 1) (by omega)
  have gL := h.hdr (D := D) (m := 2) (y := nLm) (by omega) h.hd.2.2.2.1 hn1
  have g := Sr2lnkrexG.lt g1 gL (fun hg => by
      have gS := h.hdr (D := D) (m := 1) (y := STA) (by omega) h.hd.2.2.1 (h.wle (by omega))
      have gs := Sr2lnkrexG.ldv (Sr2lnkrexG.add gS (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB)
        (D := D) (ν := ν) (env := [H, PB, i]) (k := 2) (y := i) (by simp) rfl (h.wle (by omega)))
        (h.wle (by omega))) (by have := h.PS; omega) (Or.inl (by omega)) hS
        (h.wle (by omega))
      have hle : nLm * sr2lnkrtTuGsSt (fun q => row q 0) i + row i 1 ≤ nLm * n := by
        have := sr2lnkrtTuGs_ad_lt (row := row) (nLm := nLm) hi
        unfold sr2lnkrtTuGsAd at this; rw [if_pos hg] at this; omega
      exact Sr2lnkrexG.add (Sr2lnkrexG.mul gL gs (hnW _ (by omega))) g1 (hnW _ hle))
    (fun _ => Sr2lnkrexG.mul gL (h.hdr (D := D) (m := 3) (y := n) (by omega) h.hd.2.2.2.2
      h.bnd.2.2.2) hnn)
  unfold sr2lnkrtTuGsAd
  exact g.mono (by omega)

/-- **The scatter word rule.** -/
theorem sr2lnkrtTuGsRv_G {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {H REC STA nLm n : ℕ}
    {row : ℕ → ℕ → ℕ} {i : ℕ} (h : Sr2lnkrtTuGsH W S PB ν H REC STA nLm n row i) :
    Sr2lnkrexG W S PB D ν sr2lnkrtTuGsRvE [H, PB, i] (row i 2) 800 :=
  (h.rd (c := 2) (by omega)).mono (by omega)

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
# Nested kind RAM, wTups tail: the start table `STA` and the `RPB` scatter (`ModSr2LayNestedKindRamTuTlGs`)

Prefix `sr2lnkrtTuTlGs`. Header at `H`: `[REC, STA, nLm, n]`; sorted rows `row q c` at `REC + 8q + c` (`q < n`).
* **`sr2lnkrtTuTlGsSt_meets`**: `STA[i] = sr2lnkrtTuGsSt (fun q => row q 0) i` for `i < n` (`Xf` stage, table at `A = STA`).
* **`sr2lnkrtTuTlGsSc_meets`**: the scatter into `[A, A+K)`, `K = nLm * n + 1` (`Xs` stage): post `μ' (A+x) = SvC adr val (μ (A+x)) n x`;
  `sr2lnkrtTuTlGsSc_final` turns it into the block facts `μ' (A + nLm q + row q' 1) = row q' 2` (group-start `q`, `q'` in the group, `row q' 1 < nLm`).
Memory-form hypotheses `Sr2lnkrtTuTlGsM` (all read cells `< PB` and outside the written range `[A, A+K)`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuTlGsM (W : ℤ) (S PB : ℕ) (μ : ℕ → ℤ) (H REC STA nLm n : ℕ)
    (row : ℕ → ℕ → ℕ) (A K : ℕ) : Prop where
  PS : PB ≤ S
  PW : (PB : ℤ) ≤ W
  hd : H + 3 < PB ∧ μ H = REC ∧ μ (H + 1) = STA ∧ μ (H + 2) = nLm ∧ μ (H + 3) = n
  hdo : ∀ s < 4, H + s < A ∨ A + K ≤ H + s
  rw : ∀ i < n, REC + 8 * i + 8 ≤ PB ∧ ∀ c < 3, μ (REC + 8 * i + c) = row i c
  rwo : ∀ i < n, ∀ c < 8, REC + 8 * i + c < A ∨ A + K ≤ REC + 8 * i + c
  st : ∀ i < n, STA + i < PB
  bnd : ∀ i < n, (∀ c < 3, (row i c : ℤ) ≤ W) ∧ (row (i - 1) 0 : ℤ) ≤ W ∧ ((nLm * n : ℕ) : ℤ) ≤ W ∧
    (n : ℤ) ≤ W

/-- Transfer to a round memory `ν` that agrees with `μ` below `PB` outside `[A, A+K)`. -/
theorem Sr2lnkrtTuTlGsM.toH {W : ℤ} {S PB : ℕ} {μ ν : ℕ → ℤ} {H REC STA nLm n : ℕ} {row : ℕ → ℕ → ℕ}
    {A K : ℕ} (h : Sr2lnkrtTuTlGsM W S PB μ H REC STA nLm n row A K)
    (hν : ∀ x < PB, (x < A ∨ A + K ≤ x) → ν x = μ x) {i : ℕ} (hi : i < n) :
    Sr2lnkrtTuGsH W S PB ν H REC STA nLm n row i := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h.hd
  have hH : ∀ s < 4, ν (H + s) = μ (H + s) := fun s hs => hν _ (by omega) (h.hdo s hs)
  obtain ⟨r1, r2⟩ := h.rw i hi
  refine ⟨h.PS, h.PW, ⟨h0, ?_, ?_, ?_, ?_⟩, ⟨r1, fun c hc => ?_⟩, fun hp => ?_, h.st i hi, h.bnd i hi⟩
  · have := hH 0 (by omega); simp only [Nat.add_zero] at this; rw [this]; exact h1
  · rw [hH 1 (by omega)]; exact h2
  · rw [hH 2 (by omega)]; exact h3
  · rw [hH 3 (by omega)]; exact h4
  · rw [hν _ (by omega) (h.rwo i hi c (by omega))]; exact r2 c hc
  · obtain ⟨q1, q2⟩ := h.rw (i - 1) (by omega)
    have := q2 0 (by omega)
    simp only [Nat.add_zero] at this
    have hh := hν (REC + 8 * (i - 1)) (by omega) (by simpa using h.rwo (i - 1) (by omega) 0 (by omega))
    rw [hh]; exact this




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
# Hub planner core, stage C decoder: the expressions (`ModSr2Hub2PlanQCoreCDecEx`)

Prefix `sr2h2qccd`. Two expressions of the language of ModSr2LayNestedKindRamPeEx at the
environment `[H, PB, i]` (header `H`, block `PB`, round `i`). Header words:
`H+0 n, H+1 nSub, H+2 SUB, H+3 BIN, H+4 MID, H+5 ACU, H+6 t, H+7 nMid, H+8 NE, H+9 K0,
H+10 DEC, H+11 N = n²`.

* `sr2h2qccdSE` (the scatter address of round `i = v·n + j`): `K0` if `NE[i] = 0`, else
  `(BIN[v·nSub + SUB[j]] / ACU^t)·nMid + MID[i]` (long division for `i / n` and for the bin).
  Rule `sr2h2qccd_sE`.
* `sr2h2qccdDE` (the decoded cell `i`): `0` if `DEC[i] = 0`, else `(N − DEC[i]) % n` (long
  remainder). Rule `sr2h2qccd_dE`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Defs

open Sr2lnkrexE

/-- A header word `ld (H + k)`. -/
def sr2h2qccdHd (k : ℕ) : Sr2lnkrexE := ld (add (v 0) (c k))

/-- **The scatter address expression.** -/
def sr2h2qccdSE : Sr2lnkrexE :=
  lett (ld (v 0))
  (lett (sr2lnkrexmLdiv 4 (v 2) (v 3))
  (lett (sub (v 2) (mul (v 4) (v 3)))
  (eq (ld (add (sr2h2qccdHd 8) (v 2))) (c 0)
    (sr2h2qccdHd 9)
    (add (mul (sr2lnkrexmLdiv 6
                 (ld (add (sr2h2qccdHd 3)
                          (add (mul (v 4) (sr2h2qccdHd 1)) (ld (add (sr2h2qccdHd 2) (v 5))))))
                 (red .prod (sr2h2qccdHd 6) (c 1) (sr2h2qccdHd 5)))
              (sr2h2qccdHd 7))
         (ld (add (sr2h2qccdHd 4) (v 2)))))))

/-- **The decode expression.** -/
def sr2h2qccdDE : Sr2lnkrexE :=
  lett (ld (add (sr2h2qccdHd 10) (v 2)))
    (eq (v 3) (c 0) (c 0) (sr2lnkrexmLmd 4 (sub (sr2h2qccdHd 11) (v 3)) (ld (v 0))))

end Defs

section Rules

open Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- A header read. -/
theorem sr2h2qccd_hd {env : List ℕ} {H k y : ℕ} (h0 : 0 < env.length) (hH : env.getD 0 0 = H)
    (hy : ν (H + k) = y) (hP : H + k < PB) (hPS : PB ≤ S) (hSW : (S : ℤ) ≤ W) (hyW : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2h2qccdHd k) env y 60 := by
  have hv := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (y := H) h0 hH
    (by omega)
  have hc := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := k)
    (by omega)
  have ha := Sr2lnkrexG.add hv hc (by push_cast; omega)
  exact (Sr2lnkrexG.ldv ha (by omega) (Or.inl hP) hy hyW).mono (by omega)

/-- A table read at a known address `A + x`. -/
theorem sr2h2qccd_tb {env : List ℕ} {a b : Sr2lnkrexE} {A x y ta tb : ℕ}
    (ha : Sr2lnkrexG W S PB D ν a env A ta) (hb : Sr2lnkrexG W S PB D ν b env x tb)
    (hy : ν (A + x) = y) (hP : A + x < PB) (hPS : PB ≤ S) (hSW : (S : ℤ) ≤ W)
    (hyW : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (Sr2lnkrexE.ld (Sr2lnkrexE.add a b)) env y (ta + tb + 35) :=
  (Sr2lnkrexG.ldv (Sr2lnkrexG.add ha hb (by push_cast; omega)) (by omega) (Or.inl hP) hy hyW).mono (by omega)

/-- **The decode rule.** -/
theorem sr2h2qccd_dE {H i R1 N n T : ℕ} (hR : ν (H + 10) = R1) (hN : ν (H + 11) = N)
    (hn0 : ν H = n) (hT : ν (R1 + i) = T) (hHP : H + 11 < PB) (hRP : R1 + i < PB)
    (hPS : PB ≤ S) (hSW : (S : ℤ) ≤ W) (hn : 1 ≤ n) (hTN : T ≤ N)
    (hW : ((16 * (N + n + 2) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2h2qccdDE [H, PB, i] (if T = 0 then 0 else (N - T) % n)
      (sr2lnkrexmLdT N n + 500) := by
  have hW0 : (0 : ℤ) ≤ W := le_trans (by positivity) hW
  have hR' : Sr2lnkrexG W S PB D ν (sr2h2qccdHd 10) [H, PB, i] R1 60 :=
    sr2h2qccd_hd (H := H) (by simp) rfl hR (by omega) hPS hSW (by omega)
  have hi : Sr2lnkrexG W S PB D ν (.v 2) [H, PB, i] i 15 :=
    Sr2lnkrexG.vat (y := i) (by simp) rfl (by omega)
  have hT' := sr2h2qccd_tb hR' hi hT hRP hPS hSW (by push_cast at hW ⊢; omega)
  have e3 : Sr2lnkrexG W S PB D ν (.v 3) [H, PB, i, T] T 15 :=
    Sr2lnkrexG.vat (y := T) (by simp) rfl (by omega)
  have hNh : Sr2lnkrexG W S PB D ν (sr2h2qccdHd 11) [H, PB, i, T] N 60 :=
    sr2h2qccd_hd (H := H) (by simp) rfl hN hHP hPS hSW (by push_cast at hW; omega)
  have hs := Sr2lnkrexG.sub hNh e3
  have hn' : Sr2lnkrexG W S PB D ν (.ld (.v 0)) ([H, PB, i, T] ++ [N - T]) n 30 :=
    (Sr2lnkrexG.ldv (Sr2lnkrexG.vat (y := H) (by simp) rfl (by omega)) (by omega)
      (Or.inl (by omega)) hn0 (by push_cast at hW; omega)).mono (by omega)
  have hm := Sr2lnkrexG.lmd (ℓ := 4) (by simp) hs hn' hn (by push_cast at hW ⊢; omega)
  have hq := Sr2lnkrexG.eq e3 (Sr2lnkrexG.c (n := 0) (by omega))
    (fun _ => Sr2lnkrexG.c (n := 0) (by omega)) fun _ => hm
  have hL := Sr2lnkrexG.lett hT' hq
  have : sr2lnkrexmLdT (N - T) n ≤ sr2lnkrexmLdT N n := sr2lnkrexm_ldT_mono (by omega) le_rfl
  exact hL.mono (by omega)

/-- Time of the scatter address. -/
def sr2h2qccdSET (N n Bm P tt : ℕ) : ℕ :=
  sr2lnkrexmLdT N n + sr2lnkrexmLdT Bm P + 110 * tt + 2000

/-- **The scatter address rule.** Header `H` as in the module doc; `V` bounds every value. -/
theorem sr2h2qccd_sE {H i n nS SB BI MI P0 tt nM NE K0 N ne s b m Bm V : ℕ}
    (h0 : ν H = n) (h1 : ν (H + 1) = nS) (h2 : ν (H + 2) = SB) (h3 : ν (H + 3) = BI)
    (h4 : ν (H + 4) = MI) (h5 : ν (H + 5) = P0) (h6 : ν (H + 6) = tt) (h7 : ν (H + 7) = nM)
    (h8 : ν (H + 8) = NE) (h9 : ν (H + 9) = K0)
    (hne : ν (NE + i) = ne) (hs : ν (SB + i % n) = s) (hb : ν (BI + (i / n * nS + s)) = b)
    (hm : ν (MI + i) = m)
    (aH : H + 9 < PB) (aNE : NE + i < PB) (aS : SB + i % n < PB) (aB : BI + (i / n * nS + s) < PB)
    (aM : MI + i < PB) (hPS : PB ≤ S) (hSW : (S : ℤ) ≤ W)
    (hn : 1 ≤ n) (hP : 1 ≤ P0) (hiN : i < N) (hbB : b ≤ Bm)
    (hVW : (V : ℤ) ≤ W) (hW1 : ((16 * (N + n + 2) : ℕ) : ℤ) ≤ W)
    (hW2 : ((16 * (Bm + P0 ^ tt + 2) : ℕ) : ℤ) ≤ W)
    (hv : n ≤ V ∧ nS ≤ V ∧ SB ≤ V ∧ BI ≤ V ∧ MI ≤ V ∧ P0 ≤ V ∧ tt + 1 ≤ V ∧ nM ≤ V ∧ NE ≤ V ∧
      K0 ≤ V ∧ ne ≤ V ∧ s ≤ V ∧ b ≤ V ∧ m ≤ V ∧ i / n * nS + s ≤ V ∧ P0 ^ tt ≤ V ∧
      b / P0 ^ tt * nM + m ≤ V) :
    Sr2lnkrexG W S PB D ν sr2h2qccdSE [H, PB, i]
      (if ne = 0 then K0 else b / P0 ^ tt * nM + m) (sr2h2qccdSET N n Bm (P0 ^ tt) tt) := by
  obtain ⟨vn, vnS, vSB, vBI, vMI, vP0, vtt, vnM, vNE, vK0, vne, vs, vb, vm, vsum, vpow, vres⟩ := hv
  have hVn : ∀ x : ℕ, x ≤ V → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hVW
  have hpowle : ∀ j ≤ tt, P0 ^ j ≤ P0 ^ tt := fun j hj => Nat.pow_le_pow_right hP hj
  -- env 3 → 4: n
  have hn4 : Sr2lnkrexG W S PB D ν (.ld (.v 0)) [H, PB, i] n 30 :=
    (Sr2lnkrexG.ldv (Sr2lnkrexG.vat (y := H) (by simp) rfl (by omega)) (by omega)
      (Or.inl (by omega)) h0 (hVn n vn)).mono (by omega)
  -- env 4 → 5: i / n
  have hi4 : Sr2lnkrexG W S PB D ν (.v 2) [H, PB, i, n] i 15 :=
    Sr2lnkrexG.vat (y := i) (by simp) rfl (by push_cast at hW1; omega)
  have hn5 : Sr2lnkrexG W S PB D ν (.v 3) [H, PB, i, n, i] n 15 :=
    Sr2lnkrexG.vat (y := n) (by simp) rfl (hVn n vn)
  have hq5 := Sr2lnkrexG.ldiv (ℓ := 4) (by simp) hi4 hn5 hn (by push_cast at hW1 ⊢; omega)
  -- env 5 → 6: i − (i / n)·n = i % n
  have hi5 : Sr2lnkrexG W S PB D ν (.v 2) [H, PB, i, n, i / n] i 15 :=
    Sr2lnkrexG.vat (y := i) (by simp) rfl (by push_cast at hW1; omega)
  have hq5' : Sr2lnkrexG W S PB D ν (.v 4) [H, PB, i, n, i / n] (i / n) 15 :=
    Sr2lnkrexG.vat (y := i / n) (by simp) rfl
      (by have := Nat.div_le_self i n; push_cast at hW1; omega)
  have hn5' : Sr2lnkrexG W S PB D ν (.v 3) [H, PB, i, n, i / n] n 15 :=
    Sr2lnkrexG.vat (y := n) (by simp) rfl (hVn n vn)
  have hmul5 := Sr2lnkrexG.mul hq5' hn5'
    (le_trans (Nat.cast_le.2 ((Nat.div_mul_le_self i n).trans hiN.le))
      (by push_cast at hW1 ⊢; omega))
  have hj6 := Sr2lnkrexG.sub hi5 hmul5
  have hjmod : i - i / n * n = i % n := by
    have := Nat.div_add_mod i n; rw [Nat.mul_comm] at this; omega
  rw [hjmod] at hj6
  -- the body at env 6
  set e6 : List ℕ := [H, PB, i, n, i / n, i % n] with he6
  have hd6 : ∀ k, k ≤ 9 → ∀ y : ℕ, ν (H + k) = (y : ℤ) → y ≤ V →
      Sr2lnkrexG W S PB D ν (sr2h2qccdHd k) e6 y 60 := fun k hk y hy hyV =>
    sr2h2qccd_hd (H := H) (by simp [he6]) rfl hy (by omega) hPS hSW (hVn y hyV)
  have hv2 : Sr2lnkrexG W S PB D ν (.v 2) e6 i 15 :=
    Sr2lnkrexG.vat (y := i) (by simp [he6]) rfl (by push_cast at hW1; omega)
  have hNE := sr2h2qccd_tb (hd6 8 (by omega) NE h8 vNE) hv2 hne aNE hPS hSW (hVn ne vne)
  have hK := hd6 9 le_rfl K0 h9 vK0
  have hc0 : Sr2lnkrexG W S PB D ν (.c 0) e6 0 10 := Sr2lnkrexG.c (by omega)
  -- the bin
  have hv4 : Sr2lnkrexG W S PB D ν (.v 4) e6 (i / n) 15 :=
    Sr2lnkrexG.vat (y := i / n) (by simp [he6]) rfl
      (by have := Nat.div_le_self i n; push_cast at hW1; omega)
  have hv5 : Sr2lnkrexG W S PB D ν (.v 5) e6 (i % n) 15 :=
    Sr2lnkrexG.vat (y := i % n) (by simp [he6]) rfl
      (by have := Nat.mod_le i n; push_cast at hW1; omega)
  have hSUB := sr2h2qccd_tb (hd6 2 (by omega) SB h2 vSB) hv5 hs aS hPS hSW (hVn s vs)
  have hmulS := Sr2lnkrexG.mul hv4 (hd6 1 (by omega) nS h1 vnS)
    (hVn _ (le_trans (Nat.le_add_right _ _) vsum))
  have haddS := Sr2lnkrexG.add hmulS hSUB (hVn _ vsum)
  have hBIN := sr2h2qccd_tb (hd6 3 (by omega) BI h3 vBI) haddS hb aB hPS hSW (hVn b vb)
  -- the product `P0 ^ tt` at env 7
  have hprod : Sr2lnkrexG W S PB D ν (.red .prod (sr2h2qccdHd 6) (.c 1) (sr2h2qccdHd 5))
      (e6 ++ [b]) (P0 ^ tt) (10 + 60 + 30 + tt * (60 + 50)) := by
    have := Sr2lnkrexG.prod (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e6 ++ [b])
      (n := sr2h2qccdHd 6) (b := sr2h2qccdHd 5) (m := tt) (tn := 60) (tb := 60) (fun _ => P0)
      (sr2h2qccd_hd (H := H) (by simp) rfl h6 (by omega) hPS hSW (hVn tt (by omega)))
      (by have := hVn (tt + 1) vtt; push_cast at this; exact this)
      (fun j _ => sr2h2qccd_hd (H := H) (by simp) rfl h5 (by omega) hPS hSW (hVn P0 vP0))
      (fun j hj => by
        rw [Finset.prod_const, Finset.card_range]
        exact hVn _ (le_trans (hpowle j hj) vpow))
    rwa [Finset.prod_const, Finset.card_range] at this
  have hdiv := Sr2lnkrexG.ldiv (ℓ := 6) (by simp [he6]) hBIN hprod (Nat.one_le_pow _ _ hP)
    (by push_cast at hW2 ⊢; omega)
  have hmulM := Sr2lnkrexG.mul hdiv (hd6 7 (by omega) nM h7 vnM)
    (hVn _ (le_trans (Nat.le_add_right _ _) vres))
  have hMID := sr2h2qccd_tb (hd6 4 (by omega) MI h4 vMI) hv2 hm aM hPS hSW (hVn m vm)
  have hres := Sr2lnkrexG.add hmulM hMID (hVn _ vres)
  have hq := Sr2lnkrexG.eq hNE hc0 (fun _ => hK) (fun _ => hres)
  have hL6 := Sr2lnkrexG.lett hj6 hq
  have hL5 := Sr2lnkrexG.lett hq5 hL6
  have hL4 := Sr2lnkrexG.lett hn4 hL5
  have t1 : sr2lnkrexmLdT i n ≤ sr2lnkrexmLdT N n := sr2lnkrexm_ldT_mono hiN.le le_rfl
  have t2 : sr2lnkrexmLdT b (P0 ^ tt) ≤ sr2lnkrexmLdT Bm (P0 ^ tt) :=
    sr2lnkrexm_ldT_mono hbB le_rfl
  refine hL4.mono ?_
  unfold sr2h2qccdSET
  have := le_max_left 60 (60 + 15 + 20 + (60 + 15 + 20 + 60 + 20 + 35 + (10 + 60 + 30 +
    tt * (60 + 50)) + sr2lnkrexmLdT b (P0 ^ tt)) + 60 + 20 + (60 + 15 + 35) + 20)
  have := le_max_right 60 (60 + 15 + 20 + (60 + 15 + 20 + 60 + 20 + 35 + (10 + 60 + 30 +
    tt * (60 + 50)) + sr2lnkrexmLdT b (P0 ^ tt)) + 60 + 20 + (60 + 15 + 35) + 20)
  omega

end Rules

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
# Kind RAM library, frame digits: constant record tables (`ModSr2LayAffineKindRamFrR`)

Family-agnostic (prefix `sr2lkrfr`), shared by the affine and the projected wFrame. For a list
`Rs : List Sr2IncRec` of W12 records (index `r < |Rs|`), constant tables and expressions of the
calculus `Sr2lnkrexG` (ModSr2LayNestedKindRamPeExG). Inputs are env **levels**.

* Field tables `sr2lkrfrTA/TB/TE/TK/TJ` (`A`, `B`, `E`, `nKey`, `|adj|`), read by `tab l (v lr)`
  (`sr2lkrfr_fld`).
* `sr2lkrfrPreE Rs lr ly` = `(Rs[r]).preF y` for **every** `y` (no validity needed): flat `pre`
  with offset/length tables, guarded by `y < |pre|` (`sr2lkrfr_pre`).
* `sr2lkrfrOrdE Rs lr lk la ls` = `(Rs[r]).ordOf key a s` for `a < A`, `s < B` (any `key`):
  flat table indexed `(key·A + a)·B + s` over `key < |adj|`; a larger key has no names, so its
  ordinal is `0` (`sr2lkrfr_ord`).

Every table entry and length is at most `sr2lkrfrM Rs` (`sr2lkrfr_le_M`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Flat tables with offsets -/

section Flat

variable {α : Type*}

/-- Offset of entry `r` in a flattened table. -/
def sr2lkrfrOff (f : α → List ℕ) (Rs : List α) (r : ℕ) : ℕ :=
  ((Rs.take r).map fun R => (f R).length).sum

/-- The offset table. -/
def sr2lkrfrOffs (f : α → List ℕ) (Rs : List α) : List ℕ :=
  (List.range Rs.length).map (sr2lkrfrOff f Rs)

theorem sr2lkrfr_flat_get (f : α → List ℕ) :
    ∀ (Rs : List α) (r : ℕ) (hr : r < Rs.length) (y : ℕ), y < (f Rs[r]).length →
      (Rs.flatMap f).getD (sr2lkrfrOff f Rs r + y) 0 = (f Rs[r]).getD y 0
  | [], r, hr, _, _ => absurd hr (by simp)
  | R :: Rs, 0, _, y, hy => by
      simp only [sr2lkrfrOff, List.take_zero, List.map_nil, List.sum_nil, zero_add,
        List.flatMap_cons, List.getElem_cons_zero] at hy ⊢
      rw [List.getD_append _ _ _ _ hy]
  | R :: Rs, r + 1, hr, y, hy => by
      have hr' : r < Rs.length := by simpa using hr
      simp only [List.getElem_cons_succ] at hy ⊢
      have ih := sr2lkrfr_flat_get f Rs r hr' y hy
      simp only [sr2lkrfrOff, List.take_succ_cons, List.map_cons, List.sum_cons,
        List.flatMap_cons] at ih ⊢
      rw [Nat.add_assoc, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact ih

theorem sr2lkrfr_offs_get (f : α → List ℕ) (Rs : List α) {r : ℕ} (hr : r < Rs.length) :
    (sr2lkrfrOffs f Rs).getD r 0 = sr2lkrfrOff f Rs r := by
  unfold sr2lkrfrOffs
  rw [List.getD_eq_getElem _ _ (by simpa using hr)]
  simp

theorem sr2lkrfr_map_get (f : α → ℕ) (Rs : List α) {r : ℕ} (hr : r < Rs.length) :
    (Rs.map f).getD r 0 = f Rs[r] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hr)]
  simp


theorem sr2lkrfr_off_add_le (f : α → List ℕ) :
    ∀ (Rs : List α) (r : ℕ) (hr : r < Rs.length),
      sr2lkrfrOff f Rs r + (f Rs[r]).length ≤ (Rs.flatMap f).length
  | [], r, hr => absurd hr (by simp)
  | R :: Rs, 0, _ => by simp [sr2lkrfrOff]
  | R :: Rs, r + 1, hr => by
      have hr' : r < Rs.length := by simpa using hr
      have ih := sr2lkrfr_off_add_le f Rs r hr'
      simp only [sr2lkrfrOff, List.take_succ_cons, List.map_cons, List.sum_cons,
        List.flatMap_cons, List.length_append, List.getElem_cons_succ] at ih ⊢
      omega

end Flat

/-! ## 2. The record tables -/

section Tabs

variable (Rs : List Sr2IncRec)

def sr2lkrfrTA : List ℕ := Rs.map (·.A)
def sr2lkrfrTB : List ℕ := Rs.map (·.B)
def sr2lkrfrTE : List ℕ := Rs.map (·.E)
def sr2lkrfrTK : List ℕ := Rs.map (·.nKey)
def sr2lkrfrTJ : List ℕ := Rs.map (·.adj.length)
/-- Lengths of `pre`. -/
def sr2lkrfrTL : List ℕ := Rs.map (·.pre.length)

/-- The ordinal table of one record, index `(key·A + a)·B + s` over `key < |adj|`. -/
def sr2lkrfrOrdL (R : Sr2IncRec) : List ℕ :=
  (List.range (R.adj.length * R.A * R.B)).map fun i => R.ordOf (i / R.B / R.A) (i / R.B % R.A) (i % R.B)

/-- Flat `pre` and its offsets. -/
def sr2lkrfrFP : List ℕ := Rs.flatMap (·.pre)
def sr2lkrfrOP : List ℕ := sr2lkrfrOffs (·.pre) Rs
/-- Flat ordinals and their offsets. -/
def sr2lkrfrFO : List ℕ := Rs.flatMap sr2lkrfrOrdL
def sr2lkrfrOO : List ℕ := sr2lkrfrOffs sr2lkrfrOrdL Rs

/-- All tables. -/
def sr2lkrfrAll : List (List ℕ) :=
  [sr2lkrfrTA Rs, sr2lkrfrTB Rs, sr2lkrfrTE Rs, sr2lkrfrTK Rs, sr2lkrfrTJ Rs, sr2lkrfrTL Rs,
    sr2lkrfrFP Rs, sr2lkrfrOP Rs, sr2lkrfrFO Rs, sr2lkrfrOO Rs]

/-- **A bound on every entry and every length** of the tables. -/
def sr2lkrfrM : ℕ := ((sr2lkrfrAll Rs).map fun l => l.sum + l.length).sum

theorem sr2lkrfr_le_M {l : List ℕ} (hl : l ∈ sr2lkrfrAll Rs) :
    (∀ x ∈ l, x ≤ sr2lkrfrM Rs) ∧ l.length ≤ sr2lkrfrM Rs := by
  have h : l.sum + l.length ≤ sr2lkrfrM Rs :=
    List.le_sum_of_mem (List.mem_map.2 ⟨l, hl, rfl⟩)
  exact ⟨fun x hx => le_trans (List.le_sum_of_mem hx) (by omega), by omega⟩

theorem sr2lkrfr_tab_ok {W : ℤ} {l : List ℕ} (hl : l ∈ sr2lkrfrAll Rs)
    (hW : (sr2lkrfrM Rs : ℤ) ≤ W) : (∀ x ∈ l, (x : ℤ) ≤ W) ∧ (l.length : ℤ) ≤ W :=
  ⟨fun x hx => le_trans (by exact_mod_cast (sr2lkrfr_le_M Rs hl).1 x hx) hW,
    le_trans (by exact_mod_cast (sr2lkrfr_le_M Rs hl).2) hW⟩

theorem sr2lkrfr_len_le {l : List ℕ} (hl : l ∈ sr2lkrfrAll Rs) : l.length ≤ sr2lkrfrM Rs :=
  (sr2lkrfr_le_M Rs hl).2

theorem sr2lkrfr_ent_le {l : List ℕ} (hl : l ∈ sr2lkrfrAll Rs) (i : ℕ) :
    l.getD i 0 ≤ sr2lkrfrM Rs := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ h]; exact (sr2lkrfr_le_M Rs hl).1 _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

end Tabs

/-! ## 3. Value lemmas of the tables -/

section Val

variable (Rs : List Sr2IncRec) {r : ℕ}

theorem sr2lkrfr_pre_get (hr : r < Rs.length) (y : ℕ) :
    (if y < (sr2lkrfrTL Rs).getD r 0 then
      (sr2lkrfrFP Rs).getD ((sr2lkrfrOP Rs).getD r 0 + y) 0 else 0) = Rs[r].preF y := by
  unfold sr2lkrfrTL sr2lkrfrFP sr2lkrfrOP Sr2IncRec.preF
  rw [sr2lkrfr_map_get _ _ hr, sr2lkrfr_offs_get _ _ hr]
  split_ifs with hy
  · exact sr2lkrfr_flat_get (·.pre) Rs r hr y hy
  · rw [List.getD_eq_default _ _ (by omega)]

theorem sr2lkrfr_ordL_get (R : Sr2IncRec) {key a s : ℕ} (hk : key < R.adj.length) (ha : a < R.A)
    (hs : s < R.B) :
    (sr2lkrfrOrdL R).getD ((key * R.A + a) * R.B + s) 0 = R.ordOf key a s := by
  have hB : 0 < R.B := by omega
  have hA : 0 < R.A := by omega
  have hlt : (key * R.A + a) * R.B + s < R.adj.length * R.A * R.B := by
    have h1 : key * R.A + a < R.adj.length * R.A := by
      have := Nat.mul_le_mul_right R.A (show key + 1 ≤ R.adj.length by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have := Nat.mul_le_mul_right R.B (show key * R.A + a + 1 ≤ R.adj.length * R.A by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  unfold sr2lkrfrOrdL
  rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
  simp only [List.getElem_map, List.getElem_range]
  have e1 : ((key * R.A + a) * R.B + s) / R.B = key * R.A + a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hs, zero_add]
  have e2 : ((key * R.A + a) * R.B + s) % R.B = s := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have e3 : (key * R.A + a) / R.A = key := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt ha, zero_add]
  have e4 : (key * R.A + a) % R.A = a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  rw [e1, e2, e3, e4]

/-- A key without names has ordinal `0`. -/
theorem sr2lkrfr_ordOf_ge (R : Sr2IncRec) {key : ℕ} (hk : R.adj.length ≤ key) (a s : ℕ) :
    R.ordOf key a s = 0 := by
  unfold Sr2IncRec.ordOf Sr2IncRec.sufs Sr2IncRec.names
  rw [List.getD_eq_default _ _ hk]
  simp [sr2ifSufs]

theorem sr2lkrfr_ord_get (hr : r < Rs.length) {key a s : ℕ} (hk : key < Rs[r].adj.length)
    (ha : a < Rs[r].A) (hs : s < Rs[r].B) :
    (sr2lkrfrFO Rs).getD ((sr2lkrfrOO Rs).getD r 0 +
      ((key * (sr2lkrfrTA Rs).getD r 0 + a) * (sr2lkrfrTB Rs).getD r 0 + s)) 0 =
        Rs[r].ordOf key a s := by
  unfold sr2lkrfrFO sr2lkrfrOO sr2lkrfrTA sr2lkrfrTB
  rw [sr2lkrfr_offs_get _ _ hr, sr2lkrfr_map_get _ _ hr, sr2lkrfr_map_get _ _ hr]
  have hlt : (key * Rs[r].A + a) * Rs[r].B + s < (sr2lkrfrOrdL Rs[r]).length := by
    have := sr2lkrfr_ordL_get Rs[r] hk ha hs
    by_contra hc
    unfold sr2lkrfrOrdL at hc
    simp only [List.length_map, List.length_range, not_lt] at hc
    have h1 : key * Rs[r].A + a < Rs[r].adj.length * Rs[r].A := by
      have := Nat.mul_le_mul_right Rs[r].A (show key + 1 ≤ Rs[r].adj.length by omega)
      rw [Nat.add_mul, one_mul] at this; omega
    have := Nat.mul_le_mul_right Rs[r].B (show key * Rs[r].A + a + 1 ≤ Rs[r].adj.length * Rs[r].A by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  rw [sr2lkrfr_flat_get sr2lkrfrOrdL Rs r hr _ hlt]
  exact sr2lkrfr_ordL_get Rs[r] hk ha hs

/-- The ordinal index stays inside the flat table. -/
theorem sr2lkrfr_ord_idx_le (hr : r < Rs.length) {key a s : ℕ} (hk : key < Rs[r].adj.length)
    (ha : a < Rs[r].A) (hs : s < Rs[r].B) :
    sr2lkrfrOff sr2lkrfrOrdL Rs r + ((key * Rs[r].A + a) * Rs[r].B + s) < (sr2lkrfrFO Rs).length := by
  have h0 := sr2lkrfr_off_add_le sr2lkrfrOrdL Rs r hr
  have h1 : key * Rs[r].A + a < Rs[r].adj.length * Rs[r].A := by
    have := Nat.mul_le_mul_right Rs[r].A (show key + 1 ≤ Rs[r].adj.length by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have h2 := Nat.mul_le_mul_right Rs[r].B (show key * Rs[r].A + a + 1 ≤ Rs[r].adj.length * Rs[r].A by omega)
  rw [Nat.add_mul, one_mul] at h2
  have h3 : (sr2lkrfrOrdL Rs[r]).length = Rs[r].adj.length * Rs[r].A * Rs[r].B := by
    simp [sr2lkrfrOrdL]
  unfold sr2lkrfrFO; omega

end Val

/-! ## 4. Expressions -/

/-- `(Rs[r]).preF y` (levels `lr`, `ly`). -/
def sr2lkrfrPreE (Rs : List Sr2IncRec) (lr ly : ℕ) : Sr2lnkrexE :=
  .lt (v ly) (tab (sr2lkrfrTL Rs) (v lr))
    (tab (sr2lkrfrFP Rs) (add (tab (sr2lkrfrOP Rs) (v lr)) (v ly))) (c 0)

/-- `(Rs[r]).ordOf key a s` (levels `lr`, `lk`, `la`, `ls`). -/
def sr2lkrfrOrdE (Rs : List Sr2IncRec) (lr lk la ls : ℕ) : Sr2lnkrexE :=
  .lt (v lk) (tab (sr2lkrfrTJ Rs) (v lr))
    (tab (sr2lkrfrFO Rs) (add (tab (sr2lkrfrOO Rs) (v lr))
      (add (mul (add (mul (v lk) (tab (sr2lkrfrTA Rs) (v lr))) (v la)) (tab (sr2lkrfrTB Rs) (v lr)))
        (v ls))))
    (c 0)

/-- Time of one table read. -/
def sr2lkrfrTT (Rs : List Sr2IncRec) : ℕ := 15 + 15 * (sr2lkrfrM Rs + 1)

def sr2lkrfrPreT (Rs : List Sr2IncRec) : ℕ := 100 + 3 * sr2lkrfrTT Rs

def sr2lkrfrOrdT (Rs : List Sr2IncRec) : ℕ := 300 + 6 * sr2lkrfrTT Rs

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} (Rs : List Sr2IncRec)

theorem sr2lkrfr_mem_all : sr2lkrfrTA Rs ∈ sr2lkrfrAll Rs ∧ sr2lkrfrTB Rs ∈ sr2lkrfrAll Rs ∧
    sr2lkrfrTE Rs ∈ sr2lkrfrAll Rs ∧ sr2lkrfrTK Rs ∈ sr2lkrfrAll Rs ∧
    sr2lkrfrTJ Rs ∈ sr2lkrfrAll Rs ∧ sr2lkrfrTL Rs ∈ sr2lkrfrAll Rs ∧
    sr2lkrfrFP Rs ∈ sr2lkrfrAll Rs ∧ sr2lkrfrOP Rs ∈ sr2lkrfrAll Rs ∧
    sr2lkrfrFO Rs ∈ sr2lkrfrAll Rs ∧ sr2lkrfrOO Rs ∈ sr2lkrfrAll Rs := by
  simp [sr2lkrfrAll]

/-- A table read at a level. -/
theorem sr2lkrfr_tabv {l : List ℕ} (hl : l ∈ sr2lkrfrAll Rs) {lr r : ℕ} (hlr : lr < env.length)
    (hr : env.getD lr 0 = r) (hrW : (r : ℤ) ≤ W) (hW : (sr2lkrfrM Rs : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (tab l (v lr)) env (l.getD r 0) (sr2lkrfrTT Rs) := by
  have h := Sr2lnkrexG.tab (Sr2lnkrexG.vat (S := S) (PB := PB) (D := D) (ν := ν) hlr hr hrW)
    (sr2lkrfr_tab_ok Rs hl hW).1 (sr2lkrfr_tab_ok Rs hl hW).2
  refine h.mono ?_
  have := sr2lkrfr_len_le Rs hl
  unfold sr2lkrfrTT; omega

/-- A field read: `tab (Rs.map f) (v lr)` for `f ∈ {A, B, E, nKey, |adj|}`. -/
theorem sr2lkrfr_fld {f : Sr2IncRec → ℕ} (hl : Rs.map f ∈ sr2lkrfrAll Rs) {lr r : ℕ}
    (hlr : lr < env.length) (hr : env.getD lr 0 = r) (hrl : r < Rs.length) (hrW : (r : ℤ) ≤ W)
    (hW : (sr2lkrfrM Rs : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (tab (Rs.map f) (v lr)) env (f Rs[r]) (sr2lkrfrTT Rs) := by
  have h := sr2lkrfr_tabv (S := S) (PB := PB) (D := D) (ν := ν) Rs hl hlr hr hrW hW
  rwa [sr2lkrfr_map_get _ _ hrl] at h

set_option maxHeartbeats 1000000 in
/-- **`preF`** of record `r` at `y`. -/
theorem sr2lkrfr_pre {lr ly r y : ℕ} (hlr : lr < env.length) (hr : env.getD lr 0 = r)
    (hly : ly < env.length) (hy : env.getD ly 0 = y) (hrl : r < Rs.length)
    (hW : ((sr2lkrfrM Rs + r + y : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrfrPreE Rs lr ly) env (Rs[r].preF y) (sr2lkrfrPreT Rs) := by
  obtain ⟨hA, hB, hE, hK, hJ, hL, hFP, hOP, hFO, hOO⟩ := sr2lkrfr_mem_all Rs
  have hWn : ∀ x : ℕ, x ≤ sr2lkrfrM Rs + r + y → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hM := hWn _ (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  have hrW := hWn r (by omega)
  have hyW := hWn y (by omega)
  have Gy := Sr2lnkrexG.vat (S := S) (PB := PB) (D := D) (ν := ν) hly hy hyW
  have GTL := sr2lkrfr_tabv (S := S) (PB := PB) (D := D) (ν := ν) Rs hL hlr hr hrW (by exact_mod_cast hM)
  have h := Sr2lnkrexG.lt (p := tab (sr2lkrfrFP Rs) (add (tab (sr2lkrfrOP Rs) (v lr)) (v ly)))
    (q := c 0) (vp := (sr2lkrfrFP Rs).getD ((sr2lkrfrOP Rs).getD r 0 + y) 0) (vq := 0)
    (tp := sr2lkrfrTT Rs + 15 + 20 + 15 * ((sr2lkrfrFP Rs).length + 1)) (tq := 10) Gy GTL
    (fun _ => by
      have GO := sr2lkrfr_tabv (S := S) (PB := PB) (D := D) (ν := ν) Rs hOP hlr hr hrW
        (by exact_mod_cast hM)
      have hsum : (sr2lkrfrOP Rs).getD r 0 + y ≤ sr2lkrfrM Rs + r + y := by
        have := sr2lkrfr_ent_le Rs hOP r; omega
      exact Sr2lnkrexG.tab (Sr2lnkrexG.add GO Gy (hWn _ hsum)) (sr2lkrfr_tab_ok Rs hFP hM).1
        (sr2lkrfr_tab_ok Rs hFP hM).2)
    (fun _ => Sr2lnkrexG.c (by norm_num; exact le_trans (by positivity) hM))
  rw [sr2lkrfr_pre_get Rs hrl y] at h
  refine h.mono ?_
  have := sr2lkrfr_len_le Rs hFP
  unfold sr2lkrfrPreT
  have : max (sr2lkrfrTT Rs + 15 + 20 + 15 * ((sr2lkrfrFP Rs).length + 1)) 10 ≤
      2 * sr2lkrfrTT Rs + 35 := by
    unfold sr2lkrfrTT; omega
  omega

set_option maxHeartbeats 2000000 in
/-- **`ordOf`** of record `r` at `(key, a, s)` with `a < A`, `s < B`. -/
theorem sr2lkrfr_ord {lr lk la ls r key a s : ℕ} (hlr : lr < env.length) (hr : env.getD lr 0 = r)
    (hlk : lk < env.length) (hk : env.getD lk 0 = key) (hla : la < env.length)
    (ha : env.getD la 0 = a) (hls : ls < env.length) (hs : env.getD ls 0 = s)
    (hrl : r < Rs.length) (haA : a < Rs[r].A) (hsB : s < Rs[r].B)
    (hW : ((sr2lkrfrM Rs + r + key + a + s : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrfrOrdE Rs lr lk la ls) env (Rs[r].ordOf key a s)
      (sr2lkrfrOrdT Rs) := by
  obtain ⟨hA, hB, hE, hK, hJ, hL, hFP, hOP, hFO, hOO⟩ := sr2lkrfr_mem_all Rs
  have hWn : ∀ x : ℕ, x ≤ sr2lkrfrM Rs + r + key + a + s → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hM := hWn (sr2lkrfrM Rs) (by omega)
  have hrW := hWn r (by omega)
  have Gk := Sr2lnkrexG.vat (S := S) (PB := PB) (D := D) (ν := ν) hlk hk (hWn key (by omega))
  have GJ := sr2lkrfr_tabv (S := S) (PB := PB) (D := D) (ν := ν) Rs hJ hlr hr hrW hM
  have hJr : (sr2lkrfrTJ Rs).getD r 0 = Rs[r].adj.length := sr2lkrfr_map_get _ _ hrl
  have hAr : (sr2lkrfrTA Rs).getD r 0 = Rs[r].A := sr2lkrfr_map_get _ _ hrl
  have hBr : (sr2lkrfrTB Rs).getD r 0 = Rs[r].B := sr2lkrfr_map_get _ _ hrl
  have hOr : (sr2lkrfrOO Rs).getD r 0 = sr2lkrfrOff sr2lkrfrOrdL Rs r := sr2lkrfr_offs_get _ _ hrl
  rw [hJr] at GJ
  have h := Sr2lnkrexG.lt (q := c 0) (vq := 0) (tq := 10)
    (vp := Rs[r].ordOf key a s) (tp := 5 * sr2lkrfrTT Rs + 200) Gk GJ
    (fun hlt => by
      have hidx := sr2lkrfr_ord_idx_le Rs hrl hlt haA hsB
      have hFOl := sr2lkrfr_len_le Rs hFO
      have GA := sr2lkrfr_tabv (S := S) (PB := PB) (D := D) (ν := ν) Rs hA hlr hr hrW hM
      have GB := sr2lkrfr_tabv (S := S) (PB := PB) (D := D) (ν := ν) Rs hB hlr hr hrW hM
      have GO := sr2lkrfr_tabv (S := S) (PB := PB) (D := D) (ν := ν) Rs hOO hlr hr hrW hM
      rw [hAr] at GA; rw [hBr] at GB; rw [hOr] at GO
      have hB1 : 1 ≤ Rs[r].B := by omega
      have h1 : key * Rs[r].A ≤ key * Rs[r].A + a := Nat.le_add_right _ _
      have h2 : key * Rs[r].A + a ≤ (key * Rs[r].A + a) * Rs[r].B := Nat.le_mul_of_pos_right _ hB1
      have G1 := Sr2lnkrexG.mul Gk GA (hWn _ (by omega))
      have G2 := Sr2lnkrexG.add G1 (Sr2lnkrexG.vat (S := S) (PB := PB) (D := D) (ν := ν) hla ha
        (hWn a (by omega))) (hWn _ (by omega))
      have G3 := Sr2lnkrexG.mul G2 GB (hWn _ (by omega))
      have G4 := Sr2lnkrexG.add G3 (Sr2lnkrexG.vat (S := S) (PB := PB) (D := D) (ν := ν) hls hs
        (hWn s (by omega))) (hWn _ (by omega))
      have G5 := Sr2lnkrexG.add GO G4 (hWn _ (by omega))
      have G6 := Sr2lnkrexG.tab G5 (sr2lkrfr_tab_ok Rs hFO hM).1 (sr2lkrfr_tab_ok Rs hFO hM).2
      have hv := sr2lkrfr_ord_get Rs hrl hlt haA hsB
      rw [hAr, hBr, hOr] at hv
      rw [hv] at G6
      refine G6.mono ?_
      unfold sr2lkrfrTT at *; omega)
    (fun _ => Sr2lnkrexG.c (by norm_num; exact le_trans (by positivity) hM))
  have hval : (if key < Rs[r].adj.length then Rs[r].ordOf key a s else 0) = Rs[r].ordOf key a s := by
    split_ifs with h
    · rfl
    · exact (sr2lkrfr_ordOf_ge Rs[r] (by omega) a s).symm
  rw [hval] at h
  refine h.mono ?_
  unfold sr2lkrfrOrdT
  have : max (5 * sr2lkrfrTT Rs + 200) 10 = 5 * sr2lkrfrTT Rs + 200 := by omega
  omega

end G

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
# Kind RAM library, frame `Φ`: a flat `phi` table per record (`ModSr2LayAffineKindRamFrPhR`)

Family-agnostic (prefix `sr2lkrfph`), following FrR. For records `Rs` and enlarged middle radices
`Ab` (record `r` uses `ABU = Ab[r]`), the flat table `sr2lkrfphFP Rs Ab` holds
`(Rs[r].phiList Ab[r]).map toNat` at offset `sr2lkrfphOF Rs Ab [r]`, so
`FP[OF[r] + (a·Ab[r] + b)·B + c] = (Rs[r].phi a b c).toNat` for `a < A`, `b < Ab[r]`, `c < B`
(`sr2lkrfph_get`). `sr2lkrfph_e`: the read `sr2lkrfphE Rs Ab lr ix` in the calculus.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

section Tabs

variable (Rs : List Sr2IncRec) (Ab : List ℕ)

/-- The `phi` table of record `r` as naturals. -/
def sr2lkrfphL (r : ℕ) : List ℕ :=
  if h : r < Rs.length then ((Rs[r]).phiList (Ab.getD r 0)).map Int.toNat else []

/-- The flat table and its offsets. -/
def sr2lkrfphFP : List ℕ := (List.range Rs.length).flatMap (sr2lkrfphL Rs Ab)
def sr2lkrfphOF : List ℕ := sr2lkrfrOffs (sr2lkrfphL Rs Ab) (List.range Rs.length)

/-- A bound on every entry and length. -/
def sr2lkrfphM : ℕ :=
  (sr2lkrfphFP Rs Ab).length + 1 + (sr2lkrfphOF Rs Ab).sum + (sr2lkrfphOF Rs Ab).length

theorem sr2lkrfph_phi01 (R : Sr2IncRec) (a b c : ℕ) : R.phi a b c = 0 ∨ R.phi a b c = 1 := by
  unfold Sr2IncRec.phi; split_ifs <;> simp

theorem sr2lkrfph_FP_le : ∀ x ∈ sr2lkrfphFP Rs Ab, x ≤ 1 := by
  intro x hx
  simp only [sr2lkrfphFP, List.mem_flatMap, List.mem_range] at hx
  obtain ⟨r, hr, hx⟩ := hx
  rw [sr2lkrfphL, dif_pos hr, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  unfold Sr2IncRec.phiList at hy
  rw [List.mem_map] at hy
  obtain ⟨idx, -, rfl⟩ := hy
  rcases sr2lkrfph_phi01 Rs[r] (idx / Rs[r].B / Ab.getD r 0) (idx / Rs[r].B % Ab.getD r 0)
    (idx % Rs[r].B) with h | h <;> rw [h] <;> simp

theorem sr2lkrfph_bounds :
    (∀ x ∈ sr2lkrfphFP Rs Ab, x ≤ sr2lkrfphM Rs Ab) ∧
      (sr2lkrfphFP Rs Ab).length ≤ sr2lkrfphM Rs Ab ∧
      (∀ x ∈ sr2lkrfphOF Rs Ab, x ≤ sr2lkrfphM Rs Ab) ∧
      (sr2lkrfphOF Rs Ab).length ≤ sr2lkrfphM Rs Ab := by
  unfold sr2lkrfphM
  refine ⟨fun x hx => ?_, by omega, fun x hx => ?_, by omega⟩
  · have := sr2lkrfph_FP_le Rs Ab x hx; omega
  · have := List.le_sum_of_mem hx; omega

theorem sr2lkrfph_L_get {r : ℕ} (hr : r < Rs.length) {a b c : ℕ} (ha : a < Rs[r].A)
    (hb : b < Ab.getD r 0) (hc : c < Rs[r].B) :
    (a * Ab.getD r 0 + b) * Rs[r].B + c < (sr2lkrfphL Rs Ab r).length ∧
      (sr2lkrfphL Rs Ab r).getD ((a * Ab.getD r 0 + b) * Rs[r].B + c) 0 =
        (Rs[r].phi a b c).toNat := by
  have h1 : a * Ab.getD r 0 + b < Rs[r].A * Ab.getD r 0 := by
    have := Nat.mul_le_mul_right (Ab.getD r 0) (show a + 1 ≤ Rs[r].A by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hlt : (a * Ab.getD r 0 + b) * Rs[r].B + c < Rs[r].A * Ab.getD r 0 * Rs[r].B := by
    have := Nat.mul_le_mul_right Rs[r].B (show a * Ab.getD r 0 + b + 1 ≤ Rs[r].A * Ab.getD r 0 by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hB : 0 < Rs[r].B := by omega
  have hAb : 0 < Ab.getD r 0 := by omega
  have e1 : ((a * Ab.getD r 0 + b) * Rs[r].B + c) / Rs[r].B = a * Ab.getD r 0 + b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hc, zero_add]
  have e2 : ((a * Ab.getD r 0 + b) * Rs[r].B + c) % Rs[r].B = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  have e3 : (a * Ab.getD r 0 + b) / Ab.getD r 0 = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hAb, Nat.div_eq_of_lt hb, zero_add]
  have e4 : (a * Ab.getD r 0 + b) % Ab.getD r 0 = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have hlen : (sr2lkrfphL Rs Ab r).length = Rs[r].A * Ab.getD r 0 * Rs[r].B := by
    simp [sr2lkrfphL, hr, Sr2IncRec.phiList]
  refine ⟨by rw [hlen]; exact hlt, ?_⟩
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hlt)]
  simp only [sr2lkrfphL, dif_pos hr, List.getElem_map, Sr2IncRec.phiList, List.getElem_range]
  rw [e1, e2, e3, e4]

/-- **The flat `phi` table.** -/
theorem sr2lkrfph_get {r : ℕ} (hr : r < Rs.length) {a b c : ℕ} (ha : a < Rs[r].A)
    (hb : b < Ab.getD r 0) (hc : c < Rs[r].B) :
    (sr2lkrfphFP Rs Ab).getD ((sr2lkrfphOF Rs Ab).getD r 0 +
      ((a * Ab.getD r 0 + b) * Rs[r].B + c)) 0 = (Rs[r].phi a b c).toNat := by
  have hr' : r < (List.range Rs.length).length := by simpa using hr
  obtain ⟨hlt, hv⟩ := sr2lkrfph_L_get Rs Ab hr ha hb hc
  have hlt' : (a * Ab.getD r 0 + b) * Rs[r].B + c <
      (sr2lkrfphL Rs Ab (List.range Rs.length)[r]).length := by
    simpa only [List.getElem_range] using hlt
  unfold sr2lkrfphFP sr2lkrfphOF
  rw [sr2lkrfr_offs_get _ _ hr', sr2lkrfr_flat_get _ _ r hr' _ hlt']
  simpa only [List.getElem_range] using hv

end Tabs

/-! ## The read -/

/-- `FP[OF[r] + ix]` (`r` at level `lr`). -/
def sr2lkrfphE (Rs : List Sr2IncRec) (Ab : List ℕ) (lr : ℕ) (ix : Sr2lnkrexE) : Sr2lnkrexE :=
  tab (sr2lkrfphFP Rs Ab) (add (tab (sr2lkrfphOF Rs Ab) (v lr)) ix)

/-- Time of the read after the index. -/
def sr2lkrfphT (Rs : List Sr2IncRec) (Ab : List ℕ) : ℕ := 100 + 30 * (sr2lkrfphM Rs Ab + 1)

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

/-- **The `phi` read.** -/
theorem sr2lkrfph_e (Rs : List Sr2IncRec) (Ab : List ℕ) {lr r a b c : ℕ} {ix : Sr2lnkrexE}
    {tix : ℕ} (hlr : lr < env.length) (hr : env.getD lr 0 = r) (hrl : r < Rs.length)
    (ha : a < Rs[r].A) (hb : b < Ab.getD r 0) (hc : c < Rs[r].B)
    (hix : Sr2lnkrexG W S PB D ν ix env ((a * Ab.getD r 0 + b) * Rs[r].B + c) tix)
    (hW : ((sr2lkrfphM Rs Ab + r + (a * Ab.getD r 0 + b) * Rs[r].B + c : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrfphE Rs Ab lr ix) env (Rs[r].phi a b c).toNat
      (tix + sr2lkrfphT Rs Ab) := by
  obtain ⟨b1, b2, b3, b4⟩ := sr2lkrfph_bounds Rs Ab
  have hWn : ∀ x : ℕ, x ≤ sr2lkrfphM Rs Ab + r + (a * Ab.getD r 0 + b) * Rs[r].B + c →
      (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hW
  have Gr := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hlr hr (hWn r (by omega))
  have GO := Sr2lnkrexG.tab (l := sr2lkrfphOF Rs Ab) Gr (fun x hx => hWn x (by have := b3 x hx; omega))
    (hWn _ (by omega))
  have hOr : (sr2lkrfphOF Rs Ab).getD r 0 ≤ sr2lkrfphM Rs Ab := by
    by_cases h : r < (sr2lkrfphOF Rs Ab).length
    · rw [List.getD_eq_getElem _ _ h]; exact b3 _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  have GA := Sr2lnkrexG.add GO hix (hWn _ (by omega))
  have GF := Sr2lnkrexG.tab (l := sr2lkrfphFP Rs Ab) GA
    (fun x hx => hWn x (by have := b1 x hx; omega)) (hWn _ (by omega))
  rw [sr2lkrfph_get Rs Ab hrl ha hb hc] at GF
  refine GF.mono ?_
  unfold sr2lkrfphT
  omega

end G

end APSPResearch.Modular.SharedRows

end
end

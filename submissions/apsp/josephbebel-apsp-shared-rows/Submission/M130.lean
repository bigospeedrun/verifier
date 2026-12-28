module

public import Submission.M11
public import Submission.M110
public meta import Submission.M3
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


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
# Shared-rows 2.8532298: dense visible kind RAM, exact linear forms in `λ` (`ModSr2LayVisKindDenseRamLin`)

Prefix `sr2lvkdr`. The param procedure of the dense visible kind (ModSr2LayVisKindDenseRam) needs
floors and ceilings of rationals `(Σ_j c_j λ_j) · (p n + q)`, where `λ_j = num_j / den_j` are read
from the table written by `Sr2LamImpl` (`num_j` at `LAM + 2j`, `den_j` at `LAM + 2j + 1`), `n` is a
local, and `c_j`, `p, q ≥ 0` are rational program constants.

* `sr2lvkdrAccS`: accumulates `Z / D = Σ_j a_j λ_j` exactly (`Z ← Z·den + a·num·D`,
  `D ← D·den`), `sr2lvkdrAcc_ends`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The accumulation -/

/-- The accumulated fraction `(Z, D)` after the coefficients `as`, starting at table index `i`. -/
def sr2lvkdrAccF (lf : ℕ → ℤ × ℤ) : ℕ → List ℤ → ℤ × ℤ → ℤ × ℤ
  | _, [], s => s
  | i, a :: t, s =>
    sr2lvkdrAccF lf (i + 1) t (s.1 * (lf i).2 + a * (lf i).1 * s.2, s.2 * (lf i).2)

/-- The accumulation statements: `Z` in local `z`, `D` in local `z + 1`, `LAM` in local `lam`. -/
def sr2lvkdrAccS (z lam : ℕ) : ℕ → List ℤ → Stmt
  | _, [] => .skip
  | i, a :: t =>
    .set z (v z *' .load (v lam +' k (2 * i + 1)) +'
        k a.toNat *' .load (v lam +' k (2 * i)) *' v (z + 1) -'
        k (-a).toNat *' .load (v lam +' k (2 * i)) *' v (z + 1)) ;;
      (.set (z + 1) (v (z + 1) *' .load (v lam +' k (2 * i + 1))) ;; sr2lvkdrAccS z lam (i + 1) t)

/-- The sum of absolute values. -/
def sr2lvkdrAbs (as : List ℤ) : ℕ := (as.map Int.natAbs).sum

lemma sr2lvkdr_toNat_sub (a : ℤ) : (a.toNat : ℤ) - ((-a).toNat : ℤ) = a := by omega

/-! ## Values of expressions -/

lemma sr2lvkdr_gvar {lim : Limits} {loc μ : ℕ → ℤ} {i : ℕ} {w : ℤ} (h : loc i = w) :
    Expr.Gives lim ⟨loc, μ⟩ (v i) w := ⟨trivial, h⟩

lemma sr2lvkdr_gconst {lim : Limits} {σ : State} {c : ℕ} (h : (c : ℤ) ≤ lim.word) :
    Expr.Gives lim σ (k c) (c : ℤ) := ⟨h, rfl⟩

lemma sr2lvkdr_gadd {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℤ}
    (h1 : Expr.Gives lim σ e1 a) (h2 : Expr.Gives lim σ e2 b) (hw : |a + b| ≤ lim.word) :
    Expr.Gives lim σ (e1 +' e2) (a + b) :=
  ⟨⟨h1.1, h2.1, by simp only [Op.eval, h1.2, h2.2]; exact hw⟩, by simp [Expr.val, Op.eval, h1.2, h2.2]⟩

lemma sr2lvkdr_gsub {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℤ}
    (h1 : Expr.Gives lim σ e1 a) (h2 : Expr.Gives lim σ e2 b) (hw : |a - b| ≤ lim.word) :
    Expr.Gives lim σ (e1 -' e2) (a - b) :=
  ⟨⟨h1.1, h2.1, by simp only [Op.eval, h1.2, h2.2]; exact hw⟩, by simp [Expr.val, Op.eval, h1.2, h2.2]⟩

lemma sr2lvkdr_gmul {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℤ}
    (h1 : Expr.Gives lim σ e1 a) (h2 : Expr.Gives lim σ e2 b) (hw : |a * b| ≤ lim.word) :
    Expr.Gives lim σ (e1 *' e2) (a * b) :=
  ⟨⟨h1.1, h2.1, by simp only [Op.eval, h1.2, h2.2]; exact hw⟩, by simp [Expr.val, Op.eval, h1.2, h2.2]⟩

lemma sr2lvkdr_gload {lim : Limits} {σ : State} {ea : Expr} {a : ℕ} {w : ℤ}
    (ha : Expr.Gives lim σ ea (a : ℤ)) (hsp : a < lim.space) (hm : σ.mem a = w) :
    Expr.Gives lim σ (.load ea) w :=
  ⟨⟨ha.1, by rw [ha.2]; exact Int.natCast_nonneg a, by rw [ha.2]; exact_mod_cast hsp⟩,
   by simp [Expr.val, ha.2, hm]⟩

/-- An address `base + c` from a local. -/
lemma sr2lvkdr_gaddr {lim : Limits} {loc μ : ℕ → ℤ} {i c B : ℕ} (h : loc i = (B : ℤ))
    (hsp : B + c ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Expr.Gives lim ⟨loc, μ⟩ (v i +' k c) ((B + c : ℕ) : ℤ) := by
  have hcw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have := sr2lvkdr_gadd (sr2lvkdr_gvar (μ := μ) (lim := lim) h)
    (sr2lvkdr_gconst (σ := ⟨loc, μ⟩) (hcw c (by omega)))
    (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hcw (B + c) hsp)
  simpa using this

lemma sr2lvkdr_setThen {lim : Limits} {P : Program} {dp : ℕ} {loc μ : ℕ → ℤ} {T x : ℕ}
    {e : Expr} {s : Stmt} {Q : State → Prop} {z : ℤ} (hg : Expr.Gives lim ⟨loc, μ⟩ e z)
    (h : Ends lim P dp s ⟨Function.update loc x z, μ⟩ (T - (e.cost + 1)) Q)
    (hT : e.cost + 1 ≤ T) : Ends lim P dp (.set x e ;; s) ⟨loc, μ⟩ T Q :=
  Ends.setThen (by rw [hg.2]; exact h) hg.1 hT

set_option maxHeartbeats 1000000 in
theorem sr2lvkdrAcc_ends {lim : Limits} {P : Program} {dp : ℕ} (z lam : ℕ) (hzl : lam ≠ z)
    (hzl' : lam ≠ z + 1) (lf : ℕ → ℤ × ℤ) (LAM U : ℕ) (hU : 1 ≤ U) :
    ∀ (as : List ℤ) (i e Ac : ℕ) (loc μ : ℕ → ℤ) (Z D : ℤ),
      loc lam = (LAM : ℤ) → loc z = Z → loc (z + 1) = D →
      (∀ r < as.length, μ (LAM + 2 * (i + r)) = (lf (i + r)).1 ∧
        μ (LAM + 2 * (i + r) + 1) = (lf (i + r)).2 ∧ |(lf (i + r)).1| ≤ U ∧
        1 ≤ (lf (i + r)).2 ∧ (lf (i + r)).2 ≤ U) →
      |Z| ≤ Ac * U ^ e → 1 ≤ D → D ≤ U ^ e →
      (((Ac + sr2lvkdrAbs as + 1) * U ^ (e + as.length) : ℕ) : ℤ) ≤ lim.word →
      LAM + 2 * (i + as.length) ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
      Ends lim P dp (sr2lvkdrAccS z lam i as) ⟨loc, μ⟩ (40 * as.length) (fun σ =>
        σ.mem = μ ∧ σ.loc z = (sr2lvkdrAccF lf i as (Z, D)).1 ∧
        σ.loc (z + 1) = (sr2lvkdrAccF lf i as (Z, D)).2 ∧
        |(sr2lvkdrAccF lf i as (Z, D)).1| ≤ (Ac + sr2lvkdrAbs as) * U ^ (e + as.length) ∧
        1 ≤ (sr2lvkdrAccF lf i as (Z, D)).2 ∧
        (sr2lvkdrAccF lf i as (Z, D)).2 ≤ U ^ (e + as.length) ∧
        ∀ x, x ≠ z → x ≠ z + 1 → σ.loc x = loc x)
  | [], i, e, Ac, loc, μ, Z, D, hl, hz, hD, _, hZ, hD1, hDU, _, _, _ => by
    refine Ends.skip ⟨rfl, hz, hD, ?_, hD1, ?_, fun _ _ _ => rfl⟩
    · simpa [sr2lvkdrAccF, sr2lvkdrAbs] using hZ
    · simpa [sr2lvkdrAccF] using hDU
  | a :: t, i, e, Ac, loc, μ, Z, D, hl, hz, hD, hm, hZ, hD1, hDU, hW, hsp, hsw => by
    obtain ⟨hnu, hde, hnuU, hde1, hdeU⟩ := hm 0 (by simp)
    simp only [Nat.add_zero] at hnu hde hnuU hde1 hdeU
    set nu := (lf i).1 with hnuv
    set de := (lf i).2 with hdev
    have hUe : (1 : ℤ) ≤ (U : ℤ) ^ e := one_le_pow₀ (by exact_mod_cast hU)
    have hU0 : (0 : ℤ) ≤ U := by positivity
    have hUz : (1 : ℤ) ≤ U := by exact_mod_cast hU
    simp only [List.length_cons, sr2lvkdrAbs, List.map_cons, List.sum_cons] at hW hsp ⊢
    set At := (t.map Int.natAbs).sum with hAt
    -- the word bound at exponent e + 1
    have hpow : (U : ℤ) ^ (e + 1) ≤ (U : ℤ) ^ (e + (t.length + 1)) :=
      pow_le_pow_right₀ hUz (by omega)
    have hW' : ((Ac + (a.natAbs + At) + 1 : ℕ) : ℤ) * (U : ℤ) ^ (e + 1) ≤ lim.word := by
      refine le_trans ?_ hW
      push_cast
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have hAbsW : ((Ac + (a.natAbs + At) + 1 : ℕ) : ℤ) ≤ lim.word := by
      refine le_trans ?_ hW'
      have : (1 : ℤ) ≤ (U : ℤ) ^ (e + 1) := one_le_pow₀ hUz
      nlinarith
    have hUw : (U : ℤ) ^ (e + 1) ≤ lim.word := by
      refine le_trans ?_ hW'
      have : (1 : ℤ) ≤ ((Ac + (a.natAbs + At) + 1 : ℕ) : ℤ) := by
        push_cast; have := abs_nonneg a; omega
      nlinarith [one_le_pow₀ (M₀ := ℤ) hUz (n := e + 1)]
    have hpe : (U : ℤ) ^ (e + 1) = U ^ e * U := pow_succ _ _
    -- the bounds of the pieces
    have hab : |a| = (a.natAbs : ℤ) := Int.abs_eq_natAbs a
    have hZde : |Z * de| ≤ (Ac : ℤ) * U ^ (e + 1) := by
      rw [abs_mul, hpe, abs_of_pos (by omega : (0 : ℤ) < de)]
      calc |Z| * de ≤ (Ac * U ^ e) * U := mul_le_mul hZ hdeU (by omega) (by positivity)
        _ = _ := by ring
    have hnuD : |nu * D| ≤ (U : ℤ) ^ (e + 1) := by
      rw [abs_mul, hpe, abs_of_pos (by omega : (0 : ℤ) < D)]
      calc |nu| * D ≤ U * U ^ e := mul_le_mul hnuU hDU (by omega) hU0
        _ = _ := by ring
    have hDde : D * de ≤ (U : ℤ) ^ (e + 1) := by
      rw [hpe]; exact mul_le_mul hDU hdeU (by omega) (by positivity)
    have hap : (a.toNat : ℤ) ≤ a.natAbs := by omega
    have han : ((-a).toNat : ℤ) ≤ a.natAbs := by omega
    have hap0 : (0 : ℤ) ≤ a.toNat := by omega
    have han0 : (0 : ℤ) ≤ (-a).toNat := by omega
    have hapnu : |(a.toNat : ℤ) * nu| ≤ (a.natAbs : ℤ) * U := by
      rw [abs_mul, abs_of_nonneg hap0]; exact mul_le_mul hap hnuU (abs_nonneg _) (by omega)
    have hannu : |((-a).toNat : ℤ) * nu| ≤ (a.natAbs : ℤ) * U := by
      rw [abs_mul, abs_of_nonneg han0]; exact mul_le_mul han hnuU (abs_nonneg _) (by omega)
    have hapnuD : |(a.toNat : ℤ) * nu * D| ≤ (a.natAbs : ℤ) * U ^ (e + 1) := by
      rw [mul_assoc, abs_mul, abs_of_nonneg hap0]
      exact (mul_le_mul hap hnuD (abs_nonneg _) (by omega))
    have hannuD : |((-a).toNat : ℤ) * nu * D| ≤ (a.natAbs : ℤ) * U ^ (e + 1) := by
      rw [mul_assoc, abs_mul, abs_of_nonneg han0]
      exact (mul_le_mul han hnuD (abs_nonneg _) (by omega))
    have hone : (a.toNat : ℤ) = 0 ∨ ((-a).toNat : ℤ) = 0 := by omega
    have hZnew : Z * de + a * nu * D = Z * de + (a.toNat : ℤ) * nu * D - ((-a).toNat : ℤ) * nu * D := by
      have := sr2lvkdr_toNat_sub a
      linear_combination (-(nu * D)) * this
    have hanuD : |a * nu * D| ≤ (a.natAbs : ℤ) * U ^ (e + 1) := by
      rw [mul_assoc, abs_mul, hab]
      exact mul_le_mul_of_nonneg_left hnuD (by positivity)
    have hZnewB : |Z * de + a * nu * D| ≤ ((Ac + a.natAbs : ℕ) : ℤ) * U ^ (e + 1) := by
      refine (abs_add_le _ _).trans ?_
      push_cast; rw [← hab] at hanuD; linarith
    have hK : (a.natAbs : ℤ) * U ^ (e + 1) ≤ lim.word := by
      refine le_trans ?_ hW'; push_cast
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hKA : ((Ac + a.natAbs : ℕ) : ℤ) * U ^ (e + 1) ≤ lim.word := by
      refine le_trans ?_ hW'; push_cast
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hAc : (Ac : ℤ) * U ^ (e + 1) ≤ lim.word := by
      refine le_trans ?_ hKA; push_cast
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hadr1 : ((LAM + 2 * i + 1 : ℕ) : ℤ) < lim.space := by exact_mod_cast (by omega)
    have hadr0 : ((LAM + 2 * i : ℕ) : ℤ) < lim.space := by exact_mod_cast (by omega)
    have hcw : ∀ c : ℕ, c ≤ lim.space → (c : ℤ) ≤ lim.word := fun c hc =>
      le_trans (by exact_mod_cast hc) hsw
    have hm1 : μ (LAM + 2 * i + 1) = de := by simpa [Nat.mul_add, add_assoc] using hde
    have hm0 : μ (LAM + 2 * i) = nu := by simpa using hnu
    have gl1 : Expr.Gives lim ⟨loc, μ⟩ (.load (v lam +' k (2 * i + 1))) de :=
      sr2lvkdr_gload (sr2lvkdr_gaddr hl (by omega) hsw) (by omega) (by simpa [add_assoc] using hm1)
    have gl0 : Expr.Gives lim ⟨loc, μ⟩ (.load (v lam +' k (2 * i))) nu :=
      sr2lvkdr_gload (sr2lvkdr_gaddr hl (by omega) hsw) (by omega) hm0
    have hkap : ((a.toNat : ℕ) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hAbsW
    have hkan : (((-a).toNat : ℕ) : ℤ) ≤ lim.word := le_trans (by push_cast; omega) hAbsW
    have g1 := sr2lvkdr_gmul (sr2lvkdr_gvar (μ := μ) (lim := lim) hz) gl1 (hZde.trans hAc)
    have g2 := sr2lvkdr_gmul (sr2lvkdr_gmul (sr2lvkdr_gconst (σ := ⟨loc, μ⟩) hkap) gl0
      (by push_cast; exact hapnu.trans (le_trans (mul_le_mul_of_nonneg_left (by
        exact le_self_pow₀ hUz (by omega)) (by positivity)) hK)))
      (sr2lvkdr_gvar (μ := μ) (lim := lim) hD) (by push_cast; exact hapnuD.trans hK)
    have g3 := sr2lvkdr_gmul (sr2lvkdr_gmul (sr2lvkdr_gconst (σ := ⟨loc, μ⟩) hkan) gl0
      (by push_cast; exact hannu.trans (le_trans (mul_le_mul_of_nonneg_left (by
        exact le_self_pow₀ hUz (by omega)) (by positivity)) hK)))
      (sr2lvkdr_gvar (μ := μ) (lim := lim) hD) (by push_cast; exact hannuD.trans hK)
    have hsum : |Z * de + (a.toNat : ℤ) * nu * D| ≤ lim.word := by
      refine le_trans ?_ hKA
      refine (abs_add_le _ _).trans ?_
      push_cast; rw [← hab] at hapnuD; linarith
    have g4 := sr2lvkdr_gsub (sr2lvkdr_gadd g1 g2 (by push_cast; exact hsum)) g3
      (by push_cast; rw [← hZnew]; exact hZnewB.trans hKA)
    push_cast at g4
    rw [← hZnew] at g4
    unfold sr2lvkdrAccS
    refine sr2lvkdr_setThen g4 ?_ (by simp only [Expr.cost]; omega)
    have hl1 : Function.update loc z (Z * de + a * nu * D) lam = LAM := by
      rw [Function.update_of_ne hzl]; exact hl
    have hD1' : Function.update loc z (Z * de + a * nu * D) (z + 1) = D := by
      rw [Function.update_of_ne (by omega)]; exact hD
    have gl1' : Expr.Gives lim ⟨Function.update loc z (Z * de + a * nu * D), μ⟩
        (.load (v lam +' k (2 * i + 1))) de :=
      sr2lvkdr_gload (sr2lvkdr_gaddr hl1 (by omega) hsw) (by omega) (by simpa [add_assoc] using hm1)
    have g5 := sr2lvkdr_gmul (sr2lvkdr_gvar (μ := μ) (lim := lim) hD1') gl1'
      (by rw [abs_of_pos (mul_pos (by omega) (by omega))]; exact hDde.trans hUw)
    refine sr2lvkdr_setThen g5 ?_ (by simp only [Expr.cost]; omega)
    have ih := sr2lvkdrAcc_ends (lim := lim) (P := P) (dp := dp) z lam hzl hzl' lf LAM U hU t (i + 1) (e + 1) (Ac + a.natAbs)
      (Function.update (Function.update loc z (Z * de + a * nu * D)) (z + 1) (D * de)) μ
      (Z * de + a * nu * D) (D * de)
      (by rw [Function.update_of_ne hzl']; exact hl1)
      (by rw [Function.update_of_ne (by omega), Function.update_self])
      (by rw [Function.update_self])
      (fun r hr => by
        have := hm (r + 1) (by simp; omega)
        simpa [show i + (r + 1) = i + 1 + r by omega] using this)
      hZnewB (by nlinarith) hDde
      (by
        refine le_trans (le_of_eq ?_) hW
        simp only [sr2lvkdrAbs, hAt]
        rw [show e + 1 + t.length = e + (t.length + 1) by omega]
        push_cast; ring)
      (by omega) hsw
    refine ih.mono (by simp only [Expr.cost]; omega) fun σ ⟨hmem, hz', hD', hZb, hD1b, hDb, hrest⟩ => ?_
    simp only [sr2lvkdrAccF]
    refine ⟨hmem, hz', hD', ?_, hD1b, ?_, fun x hx hx' => ?_⟩
    · refine le_trans hZb (le_of_eq ?_)
      simp only [sr2lvkdrAbs, hAt]
      rw [show e + 1 + t.length = e + (t.length + 1) by omega]
      push_cast; ring
    · rw [show e + (t.length + 1) = e + 1 + t.length by omega]; exact hDb
    · rw [hrest x hx hx', Function.update_of_ne hx', Function.update_of_ne hx]

/-! ## 2. Exact values of the accumulation -/

/-- The rational sum `Σ_r a_r num_{i+r} / den_{i+r}`. -/
def sr2lvkdrLinSum (lf : ℕ → ℤ × ℤ) : ℕ → List ℤ → ℚ
  | _, [] => 0
  | i, a :: t => (a : ℚ) * (lf i).1 / (lf i).2 + sr2lvkdrLinSum lf (i + 1) t

theorem sr2lvkdrAccF_spec (lf : ℕ → ℤ × ℤ) : ∀ (as : List ℤ) (i : ℕ) (Z D : ℤ),
    (∀ r < as.length, 0 < (lf (i + r)).2) → 0 < D →
    0 < (sr2lvkdrAccF lf i as (Z, D)).2 ∧
      ((sr2lvkdrAccF lf i as (Z, D)).1 : ℚ) / (sr2lvkdrAccF lf i as (Z, D)).2 =
        (Z : ℚ) / D + sr2lvkdrLinSum lf i as
  | [], i, Z, D, _, hD => ⟨hD, by simp [sr2lvkdrAccF, sr2lvkdrLinSum]⟩
  | a :: t, i, Z, D, hde, hD => by
    have h0 := hde 0 (by simp)
    simp only [Nat.add_zero] at h0
    have ih := sr2lvkdrAccF_spec lf t (i + 1) (Z * (lf i).2 + a * (lf i).1 * D) (D * (lf i).2)
      (fun r hr => by simpa [show i + 1 + r = i + (r + 1) by omega] using hde (r + 1) (by simp; omega))
      (mul_pos hD h0)
    simp only [sr2lvkdrAccF, sr2lvkdrLinSum]
    refine ⟨ih.1, ?_⟩
    rw [ih.2]
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have hd' : ((lf i).2 : ℚ) ≠ 0 := by exact_mod_cast h0.ne'
    push_cast
    field_simp
    ring


/-- `⌈m / n⌉₊ = (m + n − 1) / n`. -/
theorem sr2lvkdr_ceil_div (m n : ℕ) (hn : 1 ≤ n) :
    ⌈(m : ℚ) / n⌉₊ = (m + n - 1) / n := by
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ (by exact_mod_cast hn)]
    have h1 := Nat.lt_div_mul_add (a := m + n - 1) (show 0 < n by omega)
    have : m ≤ (m + n - 1) / n * n := by
      have h2 : (m + n - 1) / n * n + n - 1 ≥ m + n - 1 := by omega
      omega
    exact_mod_cast this
  · set C := ⌈(m : ℚ) / n⌉₊
    have hC : (m : ℚ) / n ≤ C := Nat.le_ceil _
    rw [div_le_iff₀ (by exact_mod_cast hn)] at hC
    have hmC : m ≤ C * n := by exact_mod_cast hC
    calc (m + n - 1) / n ≤ (C * n + (n - 1)) / n := Nat.div_le_div_right (by omega)
      _ = C := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
        simp

/-- The floor read off a fraction `Z / D` (`D > 0`): `0` if `Z < 1`, else `Z / D`. -/
def sr2lvkdrFl (Z D : ℤ) : ℕ := if Z < 1 then 0 else Z.toNat / D.toNat

theorem sr2lvkdrFl_floor {Z D : ℤ} (hD : 0 < D) : sr2lvkdrFl Z D = ⌊(Z : ℚ) / D⌋₊ := by
  unfold sr2lvkdrFl
  split_ifs with h
  · symm; rw [Nat.floor_eq_zero]
    have : (Z : ℚ) / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : Z ≤ 0))
      (by exact_mod_cast hD.le)
    linarith
  · have hZ : (Z : ℚ) = (Z.toNat : ℕ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
    have hD' : (D : ℚ) = (D.toNat : ℕ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
    rw [hZ, hD', Nat.floor_div_eq_div]

theorem sr2lvkdrFl_ceil {Z D : ℤ} (hD : 0 < D) : sr2lvkdrFl (Z + D - 1) D = ⌈(Z : ℚ) / D⌉₊ := by
  unfold sr2lvkdrFl
  by_cases hZ : Z < 1
  · have hc : ⌈(Z : ℚ) / D⌉₊ = 0 := by
      rw [Nat.ceil_eq_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : Z ≤ 0))
        (by exact_mod_cast hD.le)
    rw [hc]
    split_ifs with h
    · rfl
    · exact Nat.div_eq_of_lt (by omega)
  · rw [if_neg (by omega)]
    have hZ' : (Z : ℚ) = (Z.toNat : ℕ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
    have hD' : (D : ℚ) = (D.toNat : ℕ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
    rw [hZ', hD', sr2lvkdr_ceil_div _ _ (by omega)]
    congr 1
    omega

/-! ## 3. One linear form -/

/-- **A linear form spec**: `⌊(Σ_j c_j λ_j)(p n + q)⌋₊` (or `⌈·⌉₊` if `ceil`), stored at `PB + o`.
`p, q ≥ 0` are assumed by the value lemma. -/
structure Sr2lvkdrLS where
  c : List ℚ
  p : ℚ
  q : ℚ
  ceil : Bool
  o : ℕ

namespace Sr2lvkdrLS

variable (s : Sr2lvkdrLS)

/-- Common denominator of the coefficients. -/
def Dc : ℕ := (s.c.map Rat.den).prod
/-- Integer coefficients `c_j · Dc`. -/
def as : List ℤ := s.c.map fun c => c.num * ((s.Dc / c.den : ℕ) : ℤ)
def pa : ℕ := s.p.num.toNat * s.q.den
def qa : ℕ := s.q.num.toNat * s.p.den
def Dd : ℕ := s.Dc * (s.p.den * s.q.den)
/-- The word bound at table bound `U`. -/
def W (U : ℕ) : ℕ :=
  4 * (sr2lvkdrAbs s.as + 1) * (s.pa + s.qa + s.Dd + 1) * U ^ (s.c.length + 1)
/-- The accumulated fraction. -/
def Z1 (lf : ℕ → ℤ × ℤ) : ℤ × ℤ := sr2lvkdrAccF lf 0 s.as (0, 1)
def ZF (lf : ℕ → ℤ × ℤ) (n : ℕ) : ℤ :=
  (s.Z1 lf).1 * ((s.pa : ℤ) * n + s.qa) + (if s.ceil then (s.Z1 lf).2 * s.Dd - 1 else 0)
def DF (lf : ℕ → ℤ × ℤ) : ℤ := (s.Z1 lf).2 * s.Dd
/-- **The value** computed by the program. -/
def val (lf : ℕ → ℤ × ℤ) (n : ℕ) : ℕ := sr2lvkdrFl (s.ZF lf n) (s.DF lf)

lemma as_length : s.as.length = s.c.length := by simp [as]

lemma Dc_pos : 0 < s.Dc := by
  unfold Dc
  apply List.prod_pos
  intro x hx
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
  exact c.den_pos

lemma Dd_pos : 0 < s.Dd := by
  unfold Dd
  exact Nat.mul_pos s.Dc_pos (Nat.mul_pos s.p.den_pos s.q.den_pos)

lemma den_dvd_Dc {c : ℚ} (hc : c ∈ s.c) : c.den ∣ s.Dc :=
  List.dvd_prod (List.mem_map.mpr ⟨c, hc, rfl⟩)

lemma as_cast {c : ℚ} (hc : c ∈ s.c) :
    ((c.num * ((s.Dc / c.den : ℕ) : ℤ) : ℤ) : ℚ) = c * s.Dc := by
  obtain ⟨m, hm⟩ := s.den_dvd_Dc hc
  rw [hm, Nat.mul_div_cancel_left _ c.den_pos]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

end Sr2lvkdrLS

/-- The rational sum `Σ_r c_r num_{i+r} / den_{i+r}`. -/
def sr2lvkdrQSum (lf : ℕ → ℤ × ℤ) : ℕ → List ℚ → ℚ
  | _, [] => 0
  | i, c :: t => c * (lf i).1 / (lf i).2 + sr2lvkdrQSum lf (i + 1) t

theorem sr2lvkdrQSum_ofFn (lf : ℕ → ℤ × ℤ) : ∀ (n : ℕ) (f : Fin n → ℚ) (i : ℕ),
    sr2lvkdrQSum lf i (List.ofFn f) = ∑ j : Fin n, f j * (lf (i + j)).1 / (lf (i + j)).2
  | 0, f, i => by simp [sr2lvkdrQSum]
  | n + 1, f, i => by
    rw [List.ofFn_succ, sr2lvkdrQSum, sr2lvkdrQSum_ofFn lf n (fun j => f j.succ) (i + 1),
      Fin.sum_univ_succ]
    simp [Fin.val_succ, add_assoc, add_comm 1]

namespace Sr2lvkdrLS

variable (s : Sr2lvkdrLS)

lemma linSum_as (lf : ℕ → ℤ × ℤ) : ∀ (l : List ℚ) (i : ℕ), (∀ c ∈ l, c ∈ s.c) →
    sr2lvkdrLinSum lf i (l.map fun c => c.num * ((s.Dc / c.den : ℕ) : ℤ)) =
      s.Dc * sr2lvkdrQSum lf i l
  | [], i, _ => by simp [sr2lvkdrLinSum, sr2lvkdrQSum]
  | c :: t, i, h => by
    simp only [List.map_cons, sr2lvkdrLinSum, sr2lvkdrQSum]
    rw [linSum_as lf t (i + 1) (fun x hx => h x (by simp [hx])), s.as_cast (h c (by simp))]
    ring

/-- **The value of a linear form**: `⌊(Σ_r c_r λ_r)(p n + q)⌋₊` or the ceiling. -/
theorem val_eq (hp : 0 ≤ s.p) (hq : 0 ≤ s.q) (lf : ℕ → ℤ × ℤ)
    (hde : ∀ r < s.c.length, 0 < (lf r).2) (n : ℕ) :
    s.val lf n = if s.ceil then ⌈sr2lvkdrQSum lf 0 s.c * (s.p * n + s.q)⌉₊
      else ⌊sr2lvkdrQSum lf 0 s.c * (s.p * n + s.q)⌋₊ := by
  have hacc := sr2lvkdrAccF_spec lf s.as 0 0 1 (fun r hr => by
    simpa using hde r (by rw [← s.as_length]; exact hr)) one_pos
  have hsum := s.linSum_as lf s.c 0 (fun c hc => hc)
  set Z := (s.Z1 lf).1 with hZ
  set D := (s.Z1 lf).2 with hD
  have hD0 : 0 < D := hacc.1
  have hZD : (Z : ℚ) / D = s.Dc * sr2lvkdrQSum lf 0 s.c := by
    have := hacc.2; simp only [Int.cast_zero, zero_div, zero_add] at this
    rw [hZ, hD, Z1, this]; exact hsum
  have hDd := s.Dd_pos
  have hDF : 0 < s.DF lf := by unfold DF; rw [← hD]; exact mul_pos hD0 (by exact_mod_cast hDd)
  have hpa : ((s.pa : ℕ) : ℚ) = s.p * s.p.den * s.q.den := by
    unfold pa; push_cast
    have h1 : ((s.p.num.toNat : ℕ) : ℚ) = (s.p.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hp)
    rw [h1, ← Rat.mul_den_eq_num]
  have hqa : ((s.qa : ℕ) : ℚ) = s.q * s.q.den * s.p.den := by
    unfold qa; push_cast
    have h1 : ((s.q.num.toNat : ℕ) : ℚ) = (s.q.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
    rw [h1, ← Rat.mul_den_eq_num]
  have hX : ((Z * ((s.pa : ℤ) * n + s.qa) : ℤ) : ℚ) / (s.DF lf : ℤ) =
      sr2lvkdrQSum lf 0 s.c * (s.p * n + s.q) := by
    unfold DF; rw [← hD]
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD0.ne'
    have hDc : (s.Dc : ℚ) ≠ 0 := by exact_mod_cast s.Dc_pos.ne'
    have hpd : (s.p.den : ℚ) ≠ 0 := by exact_mod_cast s.p.den_pos.ne'
    have hqd : (s.q.den : ℚ) ≠ 0 := by exact_mod_cast s.q.den_pos.ne'
    have hZq : (Z : ℚ) = s.Dc * sr2lvkdrQSum lf 0 s.c * D := by
      rw [← hZD]; field_simp
    push_cast
    rw [hpa, hqa, hZq]
    unfold Dd; push_cast
    field_simp
  unfold val ZF
  rw [← hZ, ← hD]
  cases hc : s.ceil
  · simp only [Bool.false_eq_true, ite_false, add_zero]
    rw [sr2lvkdrFl_floor hDF, hX]
  · simp only [ite_true]
    have : D * s.Dd = s.DF lf := by unfold DF; rw [← hD]
    rw [this, ← add_sub_assoc, sr2lvkdrFl_ceil hDF, hX]

end Sr2lvkdrLS

/-- The program of one linear form: `Z, D` in locals `z, z+1`, the result in `z+2`; `LAM`, `n`,
`PB` in locals `lam`, `nl`, `pb`; the division procedure `srDivNatBody` at `iDiv`. -/
def sr2lvkdrLinS (z lam nl pb iDiv : ℕ) (s : Sr2lvkdrLS) : Stmt :=
  .set z (k 0) ;; (.set (z + 1) (k 1) ;; (sr2lvkdrAccS z lam 0 s.as ;;
    (.set z (v z *' (k s.pa *' v nl +' k s.qa)) ;; (.set (z + 1) (v (z + 1) *' k s.Dd) ;;
    (.set z (v z +' (if s.ceil then v (z + 1) -' k 1 else k 0)) ;;
    (.ite (v z <' k 1) (.set (z + 2) (k 0)) (.call iDiv [v z, v (z + 1)] (z + 2)) ;;
      .store (v pb +' k s.o) (v (z + 2))))))))

set_option maxHeartbeats 2000000 in
/-- **One linear form runs**: it stores `s.val lf n` at `PB + o` and changes only the locals
`z, z+1, z+2`. -/
theorem sr2lvkdrLin_ends {lim : Limits} {P : Program} {dp : ℕ} {z lam nl pb iDiv : ℕ}
    (s : Sr2lvkdrLS) (hp : P[iDiv]? = some srDivNatBody)
    (h1 : lam ≠ z) (h2 : lam ≠ z + 1) (h3 : lam ≠ z + 2) (h4 : nl ≠ z) (h5 : nl ≠ z + 1)
    (h6 : nl ≠ z + 2) (h7 : pb ≠ z) (h8 : pb ≠ z + 1) (h9 : pb ≠ z + 2)
    {loc μ : ℕ → ℤ} {LAM n PB U : ℕ} (hl : loc lam = (LAM : ℤ)) (hn : loc nl = (n : ℤ))
    (hpb : loc pb = (PB : ℤ)) (lf : ℕ → ℤ × ℤ)
    (hm : ∀ r < s.c.length, μ (LAM + 2 * r) = (lf r).1 ∧ μ (LAM + 2 * r + 1) = (lf r).2 ∧
      |(lf r).1| ≤ U ∧ 1 ≤ (lf r).2 ∧ (lf r).2 ≤ U)
    (hU : 1 ≤ U) (hnU : n ≤ U) (hW : ((s.W U : ℕ) : ℤ) ≤ lim.word)
    (hsp1 : LAM + 2 * s.c.length ≤ lim.space) (hsp2 : PB + s.o < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp < lim.depth) :
    Ends lim P dp (sr2lvkdrLinS z lam nl pb iDiv s) ⟨loc, μ⟩
      (40 * s.c.length + 30 * s.val lf n + 150) (fun σ =>
        σ.mem = Function.update μ (PB + s.o) (s.val lf n : ℤ) ∧
        ∀ x, x ≠ z → x ≠ z + 1 → x ≠ z + 2 → σ.loc x = loc x) := by
  have hcw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  set len := s.c.length with hlen
  set A := sr2lvkdrAbs s.as with hA
  set Uq := U ^ (len + 1) with hUq
  have hUq1 : 1 ≤ Uq := Nat.one_le_pow _ _ hU
  have hUl : U ^ len ≤ Uq := Nat.pow_le_pow_right hU (by omega)
  have hUl1 : 1 ≤ U ^ len := Nat.one_le_pow _ _ hU
  have hDd := s.Dd_pos
  set B := (A + 1) * (s.pa + s.qa + s.Dd + 1) * Uq with hB
  have hWB : s.W U = 4 * B := by simp only [Sr2lvkdrLS.W, hB, hA, hUq, hlen]; ring
  have hBw : (4 * B : ℤ) ≤ lim.word := by rw [hWB] at hW; exact_mod_cast hW
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hasl : s.as.length = len := s.as_length
  have hBge : s.pa + s.qa + s.Dd + 1 ≤ B := by
    rw [hB]
    calc s.pa + s.qa + s.Dd + 1 = 1 * (s.pa + s.qa + s.Dd + 1) * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) hUq1
  -- the accumulation
  unfold sr2lvkdrLinS
  refine sr2lvkdr_setThen (sr2lvkdr_gconst (σ := ⟨loc, μ⟩) (c := 0) (by omega)) ?_
    (by simp only [Expr.cost]; omega)
  refine sr2lvkdr_setThen (sr2lvkdr_gconst (σ := ⟨Function.update loc z ((0 : ℕ) : ℤ), μ⟩) (c := 1)
    (by omega)) ?_ (by simp only [Expr.cost]; omega)
  have hacc := sr2lvkdrAcc_ends (lim := lim) (P := P) (dp := dp) z lam h1 h2 lf LAM U hU s.as 0 0 0
    (Function.update (Function.update loc z ((0 : ℕ) : ℤ)) (z + 1) ((1 : ℕ) : ℤ)) μ 0 1
    (by rw [Function.update_of_ne h2, Function.update_of_ne h1]; exact hl)
    (by rw [Function.update_of_ne (by omega), Function.update_self]; rfl)
    (by rw [Function.update_self]; rfl)
    (fun r hr => by
      have := hm r (by simpa [s.as_length] using hr)
      simpa using this)
    (by simp) le_rfl (by simp)
    (by
      refine le_trans ?_ hBw
      rw [s.as_length, ← hlen]
      have : (0 + A + 1) * U ^ (0 + len) ≤ 4 * B := by
        rw [hB]; simp only [zero_add]
        calc (A + 1) * U ^ len ≤ (A + 1) * Uq := Nat.mul_le_mul_left _ hUl
          _ ≤ 4 * ((A + 1) * (s.pa + s.qa + s.Dd + 1) * Uq) := by nlinarith
      exact_mod_cast this)
    (by rw [s.as_length]; omega) hsw
  refine Ends.pieceThen hacc (fun σ ⟨hmem, hz, hD, hZb, hD1, hDb, hrest⟩ => ?_)
    (by rw [s.as_length]; simp only [Expr.cost]; omega)
  obtain ⟨loc3, μ3⟩ := σ
  simp only at hmem hz hD hrest
  subst μ3
  rw [s.as_length, ← hlen] at hZb hDb
  simp only [zero_add] at hZb hDb
  set Z := (sr2lvkdrAccF lf 0 s.as (0, 1)).1 with hZ
  set D := (sr2lvkdrAccF lf 0 s.as (0, 1)).2 with hD'
  have hl3 : loc3 lam = LAM := by rw [hrest lam h1 h2, Function.update_of_ne h2,
    Function.update_of_ne h1, hl]
  have hn3 : loc3 nl = n := by rw [hrest nl h4 h5, Function.update_of_ne h5,
    Function.update_of_ne h4, hn]
  have hpb3 : loc3 pb = PB := by rw [hrest pb h7 h8, Function.update_of_ne h8,
    Function.update_of_ne h7, hpb]
  -- bounds
  have hZB : |Z| ≤ (A : ℤ) * U ^ len := by
    rw [hA]; have h := hZb; simp only [Nat.cast_zero, zero_add] at h; exact h
  have hDB : D ≤ (U : ℤ) ^ len := by exact_mod_cast hDb
  have hpn : (s.pa : ℤ) * n + s.qa ≤ ((s.pa + s.qa) * U : ℕ) := by
    push_cast; nlinarith
  have hpn0 : (0 : ℤ) ≤ (s.pa : ℤ) * n + s.qa := by positivity
  have hZ2 : |Z * ((s.pa : ℤ) * n + s.qa)| ≤ (B : ℤ) := by
    rw [abs_mul, abs_of_nonneg hpn0]
    calc |Z| * ((s.pa : ℤ) * n + s.qa) ≤ ((A : ℤ) * U ^ len) * (((s.pa + s.qa) * U : ℕ) : ℤ) :=
          mul_le_mul hZB hpn hpn0 (by positivity)
      _ = ((A * (s.pa + s.qa) * U ^ (len + 1) : ℕ) : ℤ) := by push_cast; ring
      _ ≤ B := by
        have : A * (s.pa + s.qa) * U ^ (len + 1) ≤ B := by
          rw [hB]; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul <;> omega
        exact_mod_cast this
  have hD2 : D * s.Dd ≤ (B : ℤ) := by
    calc D * s.Dd ≤ (U : ℤ) ^ len * s.Dd := mul_le_mul_of_nonneg_right hDB (by positivity)
      _ = ((U ^ len * s.Dd : ℕ) : ℤ) := by push_cast; ring
      _ ≤ B := by
        have : U ^ len * s.Dd ≤ B := by
          rw [hB]
          calc U ^ len * s.Dd ≤ Uq * ((A + 1) * (s.pa + s.qa + s.Dd + 1)) :=
                Nat.mul_le_mul hUl (by nlinarith)
            _ = _ := by ring
        exact_mod_cast this
  have hD2p : 0 < D * s.Dd := mul_pos (by omega) (by exact_mod_cast hDd)
  have hpaw : ((s.pa : ℕ) : ℤ) ≤ lim.word := le_trans (by
    have : s.pa ≤ 4 * B := by omega
    exact_mod_cast this) hBw
  have hqaw : ((s.qa : ℕ) : ℤ) ≤ lim.word := le_trans (by
    have : s.qa ≤ 4 * B := by omega
    exact_mod_cast this) hBw
  have hDdw : ((s.Dd : ℕ) : ℤ) ≤ lim.word := le_trans (by
    have : s.Dd ≤ 4 * B := by omega
    exact_mod_cast this) hBw
  have hpnw : |(s.pa : ℤ) * n| ≤ lim.word := by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ hBw
    have : (s.pa : ℤ) * n ≤ ((s.pa + s.qa) * U : ℕ) := by push_cast; nlinarith
    refine this.trans ?_
    have : (s.pa + s.qa) * U ≤ 4 * B := by
      rw [hB]
      calc (s.pa + s.qa) * U ≤ (s.pa + s.qa + s.Dd + 1) * Uq :=
            Nat.mul_le_mul (by omega) (le_trans (le_self_pow₀ hU (by omega)) le_rfl)
        _ ≤ _ := by nlinarith
    exact_mod_cast this
  -- Z := Z (pa n + qa)
  have g1 := sr2lvkdr_gmul (sr2lvkdr_gvar (μ := μ) (lim := lim) hz)
    (sr2lvkdr_gadd (sr2lvkdr_gmul (sr2lvkdr_gconst (σ := ⟨loc3, μ⟩) hpaw)
      (sr2lvkdr_gvar (μ := μ) (lim := lim) hn3) hpnw) (sr2lvkdr_gconst (σ := ⟨loc3, μ⟩) hqaw)
      (by rw [abs_of_nonneg hpn0]; refine le_trans hpn ?_; refine le_trans ?_ hBw
          have : (s.pa + s.qa) * U ≤ 4 * B := by
            rw [hB]
            calc (s.pa + s.qa) * U ≤ (s.pa + s.qa + s.Dd + 1) * Uq :=
                  Nat.mul_le_mul (by omega) (le_self_pow₀ hU (by omega))
              _ ≤ _ := by nlinarith
          exact_mod_cast this))
    (by refine hZ2.trans (le_trans ?_ hBw); omega)
  refine sr2lvkdr_setThen g1 ?_ (by simp only [Expr.cost]; omega)
  -- D := D Dd
  have hD3 : Function.update loc3 z (Z * ((s.pa : ℤ) * n + s.qa)) (z + 1) = D := by
    rw [Function.update_of_ne (by omega)]; exact hD
  have g2 := sr2lvkdr_gmul (sr2lvkdr_gvar (μ := μ) (lim := lim) hD3)
    (sr2lvkdr_gconst (σ := ⟨Function.update loc3 z (Z * ((s.pa : ℤ) * n + s.qa)), μ⟩) hDdw)
    (by rw [abs_of_pos hD2p]; exact hD2.trans (le_trans (by omega) hBw))
  refine sr2lvkdr_setThen g2 ?_ (by simp only [Expr.cost]; omega)
  -- the ceiling shift
  set loc4 := Function.update (Function.update loc3 z (Z * ((s.pa : ℤ) * n + s.qa))) (z + 1)
    (D * s.Dd) with hloc4
  have h4z : loc4 z = Z * ((s.pa : ℤ) * n + s.qa) := by
    rw [hloc4, Function.update_of_ne (by omega), Function.update_self]
  have h4D : loc4 (z + 1) = D * s.Dd := by rw [hloc4, Function.update_self]
  have hZF : s.ZF lf n = Z * ((s.pa : ℤ) * n + s.qa) +
      (if s.ceil then D * s.Dd - 1 else 0) := rfl
  have hDF : s.DF lf = D * s.Dd := rfl
  have g3 : Expr.Gives lim ⟨loc4, μ⟩ (v z +' (if s.ceil then v (z + 1) -' k 1 else k 0))
      (s.ZF lf n) := by
    rw [hZF]
    cases hc : s.ceil
    · simp only [Bool.false_eq_true, ite_false, add_zero]
      have := sr2lvkdr_gadd (sr2lvkdr_gvar (μ := μ) (lim := lim) h4z)
        (sr2lvkdr_gconst (σ := ⟨loc4, μ⟩) (c := 0) (by omega))
        (by simpa using hZ2.trans (le_trans (by omega) hBw))
      simpa using this
    · simp only [ite_true]
      exact sr2lvkdr_gadd (sr2lvkdr_gvar (μ := μ) (lim := lim) h4z)
        (sr2lvkdr_gsub (sr2lvkdr_gvar (μ := μ) (lim := lim) h4D)
          (sr2lvkdr_gconst (σ := ⟨loc4, μ⟩) (c := 1) (by omega))
          (by rw [abs_of_nonneg (by omega)]; push_cast; linarith))
        (by push_cast; refine (abs_add_le _ _).trans ?_
            rw [abs_of_nonneg (show (0 : ℤ) ≤ D * s.Dd - 1 by omega)]; linarith)
  have hZFb : |s.ZF lf n| ≤ 2 * (B : ℤ) := by
    rw [hZF]; refine (abs_add_le _ _).trans ?_
    split_ifs
    · rw [abs_of_nonneg (show (0 : ℤ) ≤ D * s.Dd - 1 by omega)]; linarith
    · rw [abs_zero]; linarith
  refine sr2lvkdr_setThen g3 ?_ (by
    cases s.ceil <;> simp only [Expr.cost, Bool.false_eq_true, ite_false, ite_true] <;> omega)
  set loc5 := Function.update loc4 z (s.ZF lf n) with hloc5
  have h5z : loc5 z = s.ZF lf n := by rw [hloc5, Function.update_self]
  have h5D : loc5 (z + 1) = s.DF lf := by
    rw [hloc5, Function.update_of_ne (by omega), h4D]; exact hDF.symm
  have h5pb : loc5 pb = PB := by
    rw [hloc5, Function.update_of_ne h7, hloc4, Function.update_of_ne h8,
      Function.update_of_ne h7, hpb3]
  have hDFp : 0 < s.DF lf := hD2p
  have hce : (if s.ceil then v (z + 1) -' k 1 else k 0).cost ≤ 3 := by
    split <;> simp [Expr.cost]
  have hcc : (v z <' k 1).cost = 3 := rfl
  have hst : ∀ (r : ℤ) (loc6 : ℕ → ℤ), loc6 pb = PB → loc6 (z + 2) = r →
      r = (s.val lf n : ℤ) → (∀ x, x ≠ z → x ≠ z + 1 → x ≠ z + 2 → loc6 x = loc x) →
      ∀ T : ℕ, 5 ≤ T → Ends lim P dp (.store (v pb +' k s.o) (v (z + 2))) ⟨loc6, μ⟩ T (fun σ =>
        σ.mem = Function.update μ (PB + s.o) (s.val lf n : ℤ) ∧
        ∀ x, x ≠ z → x ≠ z + 1 → x ≠ z + 2 → σ.loc x = loc x) := by
    intro r loc6 h6pb h6r hr h6rest T hT
    have ga := sr2lvkdr_gaddr (μ := μ) (lim := lim) (c := s.o) h6pb (by omega) hsw
    refine Ends.storeLast ?_ ⟨ga.1, trivial, ?_⟩ (by simp only [Expr.cost]; omega)
    · refine ⟨?_, h6rest⟩
      simp only [Expr.val, Op.eval, h6pb, h6r, hr]
      rw [show ((PB : ℤ) + (s.o : ℤ)).toNat = PB + s.o by omega]
    · rw [ga.2]; exact ⟨by positivity, by exact_mod_cast hsp2⟩
  have hrest5 : ∀ x, x ≠ z → x ≠ z + 1 → x ≠ z + 2 → loc5 x = loc x := by
    intro x hx hx' hx''
    rw [hloc5, Function.update_of_ne hx, hloc4, Function.update_of_ne hx',
      Function.update_of_ne hx, hrest x hx hx', Function.update_of_ne hx',
      Function.update_of_ne hx]
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_) ⟨trivial, by simp; omega⟩
    (by simp only [Cond.cost, Expr.cost]; omega)
  · -- `Z < 1`: the value is `0`
    have hc' : s.ZF lf n < 1 := by simpa [Cond.Holds, Expr.val, h5z] using hc
    have hv : s.val lf n = 0 := by simp [Sr2lvkdrLS.val, sr2lvkdrFl, hc']
    refine sr2lvkdr_setThen (sr2lvkdr_gconst (σ := ⟨loc5, μ⟩) (c := 0) (by omega)) ?_
      (by simp only [Expr.cost]; omega)
    refine hst _ _ (by rw [Function.update_of_ne h9, h5pb]) (Function.update_self _ _ _)
      (by rw [hv]) (fun x hx hx' hx'' => by rw [Function.update_of_ne hx'', hrest5 x hx hx' hx''])
      _ (by simp only [Expr.cost]; omega)
  · have hc' : ¬ s.ZF lf n < 1 := by simpa [Cond.Holds, Expr.val, h5z] using hc
    have hZn : s.ZF lf n = ((s.ZF lf n).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have hDn : s.DF lf = ((s.DF lf).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have hv : s.val lf n = (s.ZF lf n).toNat / (s.DF lf).toNat := by
      simp [Sr2lvkdrLS.val, sr2lvkdrFl, hc']
    have hdiv := srDivNat_meets (lim := lim) (P := P) (d := dp + 1) (p := iDiv)
      (a := (s.ZF lf n).toNat) (b := (s.DF lf).toNat) (μ := μ) hp (by omega)
      (by
        have : (((s.ZF lf n).toNat + (s.DF lf).toNat + 1 : ℕ) : ℤ) = s.ZF lf n + s.DF lf + 1 := by
          push_cast; omega
        rw [this]
        have := abs_le.mp hZFb
        rw [hDF] at hDFp ⊢
        linarith)
    refine Ends.callThen hdiv (fun r μ' ⟨hμ', hr⟩ => ?_) ⟨fun e he => ?_, ?_⟩ hd
      (by simp only [srDivNatSteps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Expr.cost]; rw [← hv]; omega)
    · subst hμ'
      refine hst _ _ (by rw [Function.update_of_ne h9, h5pb]) (Function.update_self _ _ _)
        (by rw [hr, hv]) (fun x hx hx' hx'' => by
          rw [Function.update_of_ne hx'', hrest5 x hx hx' hx'']) _ ?_
      simp only [srDivNatSteps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Expr.cost]; rw [← hv]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> trivial
    · simp only [List.map_cons, List.map_nil, Expr.val, h5z, h5D]
      rw [← hZn, ← hDn]

/-! ## 4. A list of linear forms -/

/-- The programs of a list of linear forms, one after the other. -/
def sr2lvkdrLinL (z lam nl pb iDiv : ℕ) : List Sr2lvkdrLS → Stmt
  | [] => .skip
  | s :: t => sr2lvkdrLinS z lam nl pb iDiv s ;; sr2lvkdrLinL z lam nl pb iDiv t

/-- The memory after a list of linear forms. -/
def sr2lvkdrLinMem (PB : ℕ) (lf : ℕ → ℤ × ℤ) (n : ℕ) (μ : ℕ → ℤ) (ss : List Sr2lvkdrLS) :
    ℕ → ℤ :=
  ss.foldl (fun μ s => Function.update μ (PB + s.o) (s.val lf n : ℤ)) μ

/-- The time of a list of linear forms. -/
def sr2lvkdrLinT (lf : ℕ → ℤ × ℤ) (n : ℕ) (ss : List Sr2lvkdrLS) : ℕ :=
  (ss.map fun s => 40 * s.c.length + 30 * s.val lf n + 150).sum

theorem sr2lvkdrLinMem_not_mem (PB : ℕ) (lf : ℕ → ℤ × ℤ) (n : ℕ) :
    ∀ (ss : List Sr2lvkdrLS) (μ : ℕ → ℤ) (a : ℕ), (∀ s ∈ ss, PB + s.o ≠ a) →
      sr2lvkdrLinMem PB lf n μ ss a = μ a
  | [], _, _, _ => rfl
  | s :: t, μ, a, h => by
    simp only [sr2lvkdrLinMem, List.foldl_cons] at *
    exact (sr2lvkdrLinMem_not_mem PB lf n t _ a (fun s' hs' => h s' (by simp [hs']))).trans
      (Function.update_of_ne (h s (by simp)).symm _ _)

theorem sr2lvkdrLinMem_mem (PB : ℕ) (lf : ℕ → ℤ × ℤ) (n : ℕ) :
    ∀ (ss : List Sr2lvkdrLS) (μ : ℕ → ℤ), (ss.map (·.o)).Nodup → ∀ s ∈ ss,
      sr2lvkdrLinMem PB lf n μ ss (PB + s.o) = (s.val lf n : ℤ)
  | [], _, _, _, hs => absurd hs (by simp)
  | s' :: t, μ, hnd, s, hs => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [sr2lvkdrLinMem, List.foldl_cons] at *
    rcases List.mem_cons.mp hs with rfl | hs
    · exact (sr2lvkdrLinMem_not_mem PB lf n t _ (PB + s.o)
        (fun x hx h => hnd.1 ⟨x, hx, by omega⟩)).trans (Function.update_self _ _ _)
    · exact sr2lvkdrLinMem_mem PB lf n t _ hnd.2 s hs

/-- **A list of linear forms runs.** -/
theorem sr2lvkdrLinL_ends {lim : Limits} {P : Program} {dp : ℕ} {z lam nl pb iDiv : ℕ}
    (hp : P[iDiv]? = some srDivNatBody)
    (h1 : lam ≠ z) (h2 : lam ≠ z + 1) (h3 : lam ≠ z + 2) (h4 : nl ≠ z) (h5 : nl ≠ z + 1)
    (h6 : nl ≠ z + 2) (h7 : pb ≠ z) (h8 : pb ≠ z + 1) (h9 : pb ≠ z + 2)
    {LAM n PB U nb : ℕ} (lf : ℕ → ℤ × ℤ) (hU : 1 ≤ U) (hnU : n ≤ U)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp < lim.depth) :
    ∀ (ss : List Sr2lvkdrLS) (loc μ : ℕ → ℤ), loc lam = (LAM : ℤ) → loc nl = (n : ℤ) →
      loc pb = (PB : ℤ) →
      (∀ r < nb, μ (LAM + 2 * r) = (lf r).1 ∧ μ (LAM + 2 * r + 1) = (lf r).2 ∧
        |(lf r).1| ≤ U ∧ 1 ≤ (lf r).2 ∧ (lf r).2 ≤ U) →
      (∀ s ∈ ss, s.c.length ≤ nb ∧ ((s.W U : ℕ) : ℤ) ≤ lim.word ∧ PB + s.o < lim.space ∧
        (LAM + 2 * nb ≤ PB + s.o ∨ PB + s.o < LAM)) →
      LAM + 2 * nb ≤ lim.space →
      Ends lim P dp (sr2lvkdrLinL z lam nl pb iDiv ss) ⟨loc, μ⟩ (sr2lvkdrLinT lf n ss) (fun σ =>
        σ.mem = sr2lvkdrLinMem PB lf n μ ss ∧
        ∀ x, x ≠ z → x ≠ z + 1 → x ≠ z + 2 → σ.loc x = loc x)
  | [], loc, μ, _, _, _, _, _, _ => Ends.skip ⟨rfl, fun _ _ _ _ => rfl⟩
  | s :: t, loc, μ, hl, hn, hpb, hm, hss, hsp => by
    obtain ⟨hlen, hW, hsp2, hout⟩ := hss s (by simp)
    unfold sr2lvkdrLinL
    refine Ends.pieceThen (sr2lvkdrLin_ends s hp h1 h2 h3 h4 h5 h6 h7 h8 h9 hl hn hpb lf
      (fun r hr => hm r (by omega)) hU hnU hW (by omega) hsp2 hsw hd)
      (fun σ ⟨hmem, hrest⟩ => ?_) (by simp only [sr2lvkdrLinT, List.map_cons, List.sum_cons]; omega)
    obtain ⟨loc1, μ1⟩ := σ
    simp only at hmem hrest
    subst hmem
    have ih := sr2lvkdrLinL_ends (lim := lim) (P := P) (dp := dp) hp h1 h2 h3 h4 h5 h6 h7 h8 h9
      (LAM := LAM) (n := n) (PB := PB) (U := U) (nb := nb) lf hU hnU hsw hd t loc1
      (Function.update μ (PB + s.o) (s.val lf n : ℤ))
      (by rw [hrest lam h1 h2 h3, hl]) (by rw [hrest nl h4 h5 h6, hn])
      (by rw [hrest pb h7 h8 h9, hpb])
      (fun r hr => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hm r hr)
      (fun s' hs' => hss s' (by simp [hs'])) hsp
    refine ih.mono (by simp only [sr2lvkdrLinT, List.map_cons, List.sum_cons]; omega)
      fun σ ⟨hm', hr'⟩ => ⟨by rw [hm']; rfl, fun x hx hx' hx'' => by rw [hr' x hx hx' hx'',
        hrest x hx hx' hx'']⟩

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
# Shared-rows 2.8532298: kind RAM library, the head of a param procedure (`ModSr2LayKindRamLibHead`)

Family-agnostic (prefix `sr2lkrh`). A param procedure (args `[N, PB] ++ es`, locals `0 = N`,
`1 = PB`, `2 … m+1 = es`) starts with the **head**

    LAM := PB + np ; _ := lam(N, LAM, es…) ; n := (N < 1 ? 0 : log2 N) ; LinL ss

(locals `m+2 = LAM`, `m+3 = n`, `m+4` = ignored result, `m+5 … m+7` = scratch of the linear forms
`sr2lvkdrLinL`, ModSr2LayVisKindDenseRamLin). The λ program writes its table at `LAM`; the head then
stores every linear form `s ∈ ss` at `PB + s.o` (`s.o < np`, i.e. below the table).

`sr2lkrh_ends`: the head ends with memory `sr2lvkdrLinMem PB (sr2lkrhLf LAM μ₁) n μ₁ ss`, where `μ₁`
is the memory after the λ call (the table is read back with `sr2lkrhLf`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The argument expressions `es` (locals `2 … m+1`). -/
def sr2lkrhEs (m : ℕ) : List Expr := (List.range m).map fun i => v (2 + i)

/-- **The head** of a param procedure. -/
def sr2lkrhHead (m np iLam iLog iDiv : ℕ) (ss : List Sr2lvkdrLS) : Stmt :=
  .set (m + 2) (v 1 +' k np) ;;
    (.call iLam ([v 0, v (m + 2)] ++ sr2lkrhEs m) (m + 4) ;;
      (.ite (v 0 <' k 1) (.set (m + 3) (k 0)) (.call iLog [v 0] (m + 3)) ;;
        sr2lvkdrLinL (m + 5) (m + 2) (m + 3) 1 iDiv ss))

/-- The `λ` table at `LAM`, read back. -/
def sr2lkrhLf (LAM : ℕ) (μ : ℕ → ℤ) (r : ℕ) : ℤ × ℤ := (μ (LAM + 2 * r), μ (LAM + 2 * r + 1))

/-- The argument values `[N, PB] ++ es`. -/
abbrev sr2lkrhVals (N PB : ℕ) (es : List ℕ) : List ℤ :=
  [(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))

lemma sr2lkrh_frame_es {N PB : ℕ} {es : List ℕ} {i : ℕ} (hi : i < es.length) :
    frame (sr2lkrhVals N PB es) (2 + i) = (es[i] : ℤ) := by
  simp only [frame, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp [show 2 + i - 2 = i by omega, hi]

lemma sr2lkrh_cost_es (m : ℕ) : ((sr2lkrhEs m).map Expr.cost).sum = m := by
  unfold sr2lkrhEs
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih]
    simp [Expr.cost]

/-- Values of the λ-call arguments. -/
lemma sr2lkrh_vals_lam {N PB LAM : ℕ} {es : List ℕ} {m : ℕ} (hm : es.length = m) (μ : ℕ → ℤ) :
    ([v 0, v (m + 2)] ++ sr2lkrhEs m).map
        (·.val ⟨Function.update (frame (sr2lkrhVals N PB es)) (m + 2) (LAM : ℤ), μ⟩) =
      sr2lkrhVals N LAM es := by
  simp only [List.map_append, List.map_cons, List.map_nil, Expr.val, List.cons_append,
    List.nil_append]
  rw [Function.update_of_ne (by omega), Function.update_self]
  refine List.cons_eq_cons.mpr ⟨by simp [frame], List.cons_eq_cons.mpr ⟨rfl, ?_⟩⟩
  · apply List.ext_getElem
    · simp [sr2lkrhEs, hm]
    · intro i h1 h2
      simp only [sr2lkrhEs, List.map_map, List.getElem_map, List.getElem_range, Function.comp,
        Expr.val]
      have hi : i < m := by simpa [sr2lkrhEs] using h1
      rw [Function.update_of_ne (by omega)]
      exact sr2lkrh_frame_es (N := N) (PB := PB) (by omega)

lemma sr2lkrh_safe_lam (lim : Limits) (σ : State) (m : ℕ) :
    ∀ e ∈ [v 0, v (m + 2)] ++ sr2lkrhEs m, e.Safe lim σ := by
  intro e he
  simp only [sr2lkrhEs, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
    or_false] at he
  rcases he with ((rfl | rfl) | ⟨_, _, rfl⟩) <;> trivial

set_option maxHeartbeats 1000000 in
/-- **The head runs.** `Rl` is the postcondition of the λ program (besides "nothing below `LAM`
changed"); it must bound the table entries by `U`. -/
theorem sr2lkrh_ends {lim : Limits} {P : Program} {dp m np iLam iLog iDiv nb U : ℕ}
    (hlog : P[iLog]? = some srLog2Body) (hdiv : P[iDiv]? = some srDivNatBody)
    {N PB : ℕ} {es : List ℕ} (hm : es.length = m) {μ : ℕ → ℤ} {Tl TL : ℕ}
    {Rl : (ℕ → ℤ) → Prop} (ss : List Sr2lvkdrLS)
    (hlam : Meets lim P iLam (dp + 1) (sr2lkrhVals N (PB + np) es) μ Tl
      (fun _ μ' => Rl μ' ∧ ∀ a < PB + np, μ' a = μ a))
    (htab : ∀ μ', Rl μ' → ∀ r < nb, |μ' (PB + np + 2 * r)| ≤ U ∧
      1 ≤ μ' (PB + np + 2 * r + 1) ∧ μ' (PB + np + 2 * r + 1) ≤ U)
    (hTL : ∀ μ', Rl μ' → sr2lvkdrLinT (sr2lkrhLf (PB + np) μ') (Nat.log2 N) ss ≤ TL)
    (hss : ∀ s ∈ ss, s.c.length ≤ nb ∧ ((s.W U : ℕ) : ℤ) ≤ lim.word ∧ s.o < np)
    (hU : 1 ≤ U) (hnU : Nat.log2 N ≤ U)
    (hsp : PB + np + 2 * nb ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hNw : ((2 * N + 2 : ℕ) : ℤ) ≤ lim.word) (hd : dp < lim.depth) :
    Ends lim P dp (sr2lkrhHead m np iLam iLog iDiv ss) ⟨frame (sr2lkrhVals N PB es), μ⟩
      (Tl + srLog2Steps N + TL + m + 60)
      (fun σ => ∃ μ₁, Rl μ₁ ∧ (∀ a < PB + np, μ₁ a = μ a) ∧
        σ.mem = sr2lvkdrLinMem PB (sr2lkrhLf (PB + np) μ₁) (Nat.log2 N) μ₁ ss ∧
        (∀ x < m + 2, σ.loc x = frame (sr2lkrhVals N PB es) x) ∧
        σ.loc (m + 2) = ((PB + np : ℕ) : ℤ) ∧ σ.loc (m + 3) = (Nat.log2 N : ℤ)) := by
  have hcw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  set loc0 := frame (sr2lkrhVals N PB es) with hloc0
  have h0 : loc0 0 = (N : ℤ) := by simp [hloc0, frame]
  have h1 : loc0 1 = (PB : ℤ) := by simp [hloc0, frame]
  unfold sr2lkrhHead
  -- LAM := PB + np
  have hg : Expr.Gives lim ⟨loc0, μ⟩ (v 1 +' k np) ((PB + np : ℕ) : ℤ) :=
    sr2lvkdr_gaddr h1 (by omega) hsw
  have hcs : ((sr2lkrhEs m).map Expr.cost).sum = m := sr2lkrh_cost_es m
  have ha1 : (v 1 +' k np).cost ≤ 5 := by simp only [Expr.cost]; omega
  have ha2 : (k 0).cost ≤ 2 := by simp only [Expr.cost]; omega
  have ha3 : ([v 0].map Expr.cost).sum ≤ 2 := by simp [Expr.cost]
  have hcs2 : (([v 0, v (m + 2)] ++ sr2lkrhEs m).map Expr.cost).sum = m + 2 := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, hcs, Expr.cost]
    omega
  refine sr2lvkdr_setThen hg ?_ (by simp only [Expr.cost]; omega)
  -- the λ call
  refine Ends.callThen hlam (fun r μ₁ ⟨hR, hkeep⟩ => ?_)
    ⟨sr2lkrh_safe_lam lim _ m, sr2lkrh_vals_lam hm μ⟩ hd ?_
  rotate_left
  · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, sr2lkrh_cost_es, Expr.cost]
    omega
  set loc1 := Function.update (Function.update loc0 (m + 2) ((PB + np : ℕ) : ℤ)) (m + 4) r
    with hloc1
  have l0 : loc1 0 = (N : ℤ) := by
    rw [hloc1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), h0]
  have lL : loc1 (m + 2) = ((PB + np : ℕ) : ℤ) := by
    rw [hloc1, Function.update_of_ne (by omega), Function.update_self]
  have lkeep : ∀ x < m + 2, loc1 x = loc0 x := fun x hx => by
    rw [hloc1, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  -- the linear forms, from any locals with the right values
  have hlin : ∀ loc2 : ℕ → ℤ, loc2 (m + 2) = ((PB + np : ℕ) : ℤ) →
      loc2 (m + 3) = (Nat.log2 N : ℤ) → loc2 1 = (PB : ℤ) →
      (∀ x < m + 2, loc2 x = loc0 x) →
      Ends lim P dp (sr2lvkdrLinL (m + 5) (m + 2) (m + 3) 1 iDiv ss) ⟨loc2, μ₁⟩ TL
        (fun σ => ∃ μ₁, Rl μ₁ ∧ (∀ a < PB + np, μ₁ a = μ a) ∧
          σ.mem = sr2lvkdrLinMem PB (sr2lkrhLf (PB + np) μ₁) (Nat.log2 N) μ₁ ss ∧
          (∀ x < m + 2, σ.loc x = loc0 x) ∧
          σ.loc (m + 2) = ((PB + np : ℕ) : ℤ) ∧ σ.loc (m + 3) = (Nat.log2 N : ℤ)) := by
    intro loc2 e2 e3 e1 ekeep
    refine (sr2lvkdrLinL_ends (z := m + 5) (lam := m + 2) (nl := m + 3) (pb := 1)
      (LAM := PB + np) (n := Nat.log2 N) (PB := PB) (U := U) (nb := nb) hdiv
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (sr2lkrhLf (PB + np) μ₁) hU hnU hsw hd ss loc2 μ₁ e2 e3 e1
      (fun r hr => ⟨rfl, rfl, (htab μ₁ hR r hr).1, (htab μ₁ hR r hr).2.1,
        (htab μ₁ hR r hr).2.2⟩)
      (fun s hs => ⟨(hss s hs).1, (hss s hs).2.1, by have := (hss s hs).2.2; omega,
        Or.inr (by have := (hss s hs).2.2; omega)⟩) (by omega)).mono (hTL μ₁ hR)
      fun σ ⟨hmem, hloc⟩ => ⟨μ₁, hR, hkeep, hmem, fun x hx => by
        rw [hloc x (by omega) (by omega) (by omega)]; exact ekeep x hx,
        by rw [hloc _ (by omega) (by omega) (by omega)]; exact e2,
        by rw [hloc _ (by omega) (by omega) (by omega)]; exact e3⟩
  -- the branch on `N < 1`
  have hcc : (v 0 <' k 1 : Cond).cost ≤ 10 := by simp only [Cond.cost, Expr.cost]; omega
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_) (by
      refine ⟨trivial, ?_⟩
      show (k 1).Safe lim _
      exact (sr2lvkdr_gconst (c := 1) (by push_cast at hNw; omega)).1)
    (by simp only [Cond.cost, Expr.cost]; omega)
  · have hN : N = 0 := by
      simp only [Cond.Holds, Expr.val, l0] at hc
      omega
    subst hN
    refine sr2lvkdr_setThen (z := (0 : ℤ)) (sr2lvkdr_gconst (by
      have := hcw 0 (Nat.zero_le _); simpa using this)) ?_ (by simp only [Expr.cost]; omega)
    refine (hlin _ (by rw [Function.update_of_ne (by omega)]; exact lL)
      (by rw [Function.update_self]; rfl) (by rw [Function.update_of_ne (by omega),
        lkeep 1 (by omega), h1]) (fun x hx => by
          rw [Function.update_of_ne (by omega), lkeep x hx])).mono (by omega) fun σ h => h
  · have hN : 1 ≤ N := by
      simp only [Cond.Holds, Expr.val, l0] at hc
      omega
    refine Ends.callThen (srLog2_meets (d := dp + 1) (μ := μ₁) hlog hN hNw)
      (fun r' μ₂ ⟨hμ, hr'⟩ => ?_) ⟨fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; trivial,
        by simp [Expr.val, l0]⟩ hd (by simp [Expr.cost]; omega)
    subst hμ hr'
    refine (hlin _ (by rw [Function.update_of_ne (by omega)]; exact lL)
      (by rw [Function.update_self]) (by rw [Function.update_of_ne (by omega),
        lkeep 1 (by omega), h1]) (fun x hx => by
          rw [Function.update_of_ne (by omega), lkeep x hx])).mono (by
          simp only [srLog2Steps]; omega) fun σ h => h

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
# Shared-rows 2.8532298: kind RAM library, a straight-line block machine (`ModSr2LayKindRamLibIns`)

Family-agnostic (prefix `sr2lkri`). A param procedure computes many integers of a block at `PB`
from each other (sums, products, quotients, powers of two, logarithms, table lookups). Each such
step is an **instruction** `Sr2lkriIns` on the cells `PB + o`: it reads one or two cells and writes
one. The statement of a list of instructions (`sr2lkriS`, `PB` in local `pb`, scratch local `z`)
ends with the memory `sr2lkriRun PB l μ` (`sr2lkri_ends`), whenever every instruction is safe at the
memory it meets (`sr2lkriOkL`). Its time is `sr2lkriTL`.

Instructions (`g a = μ (PB + a)`): `cst o c` (`c`), `add o a b`, `addc o a c`, `mul o a b`,
`mulc o a c`, `minc o a c` (`min (g a) c`), `div o a b` (`⌊g a / g b⌋`, `g b ≥ 1`, by `srDivNat`),
`cdiv o a b` (`(g a + g b − 1) / g b` = `sr2itCopies (g b) (g a)`, `0` if `g b = 0`), `pow2 o a`
(`2^{g a}`, by `paPow2`), `log2 o a` (`Nat.log2 (g a)`), `tab o a l` (`l[g a]`, a constant table
compiled to a chain of tests).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- One instruction of the block machine. -/
inductive Sr2lkriIns
  | cst (o c : ℕ)
  | add (o a b : ℕ)
  | addc (o a c : ℕ)
  | mul (o a b : ℕ)
  | mulc (o a c : ℕ)
  | minc (o a c : ℕ)
  | div (o a b : ℕ)
  | cdiv (o a b : ℕ)
  | pow2 (o a : ℕ)
  | log2 (o a : ℕ)
  | tab (o a : ℕ) (l : List ℕ)

namespace Sr2lkriIns

/-- The written offset. -/
def o : Sr2lkriIns → ℕ
  | cst o _ | add o _ _ | addc o _ _ | mul o _ _ | mulc o _ _ | minc o _ _ | div o _ _
  | cdiv o _ _ | pow2 o _ | log2 o _ | tab o _ _ => o

/-- All offsets (written and read). -/
def offs : Sr2lkriIns → List ℕ
  | cst o _ => [o]
  | add o a b | mul o a b | div o a b | cdiv o a b => [o, a, b]
  | addc o a _ | mulc o a _ | minc o a _ | tab o a _ | pow2 o a | log2 o a => [o, a]

/-- The value written, from the block `g`. -/
def val (g : ℕ → ℤ) : Sr2lkriIns → ℤ
  | cst _ c => c
  | add _ a b => g a + g b
  | addc _ a c => g a + c
  | mul _ a b => g a * g b
  | mulc _ a c => g a * c
  | minc _ a c => min (g a) c
  | div _ a b => (((g a).toNat / (g b).toNat : ℕ) : ℤ)
  | cdiv _ a b => ((((g a).toNat + (g b).toNat - 1) / (g b).toNat : ℕ) : ℤ)
  | pow2 _ a => ((2 ^ (g a).toNat : ℕ) : ℤ)
  | log2 _ a => ((Nat.log2 (g a).toNat : ℕ) : ℤ)
  | tab _ a l => ((l.getD (g a).toNat 0 : ℕ) : ℤ)

/-- The instruction is safe at the block `g` (word bound `W`). -/
def Ok (W : ℤ) (g : ℕ → ℤ) : Sr2lkriIns → Prop
  | cst _ c => (c : ℤ) ≤ W
  | add _ a b => |g a + g b| ≤ W
  | addc _ a c => (c : ℤ) ≤ W ∧ |g a + c| ≤ W
  | mul _ a b => |g a * g b| ≤ W
  | mulc _ a c => (c : ℤ) ≤ W ∧ |g a * c| ≤ W
  | minc _ _ c => (c : ℤ) ≤ W
  | div _ a b => 0 ≤ g a ∧ 1 ≤ g b ∧ g a + g b + 1 ≤ W
  | cdiv _ a b => 0 ≤ g a ∧ 0 ≤ g b ∧ g a + 2 * g b + 1 ≤ W
  | pow2 _ a => 0 ≤ g a ∧ ((2 ^ (g a).toNat + (g a).toNat + 1 : ℕ) : ℤ) ≤ W
  | log2 _ a => 0 ≤ g a ∧ 2 * g a + 2 ≤ W
  | tab _ a l => 0 ≤ g a ∧ (∀ x ∈ l, (x : ℤ) ≤ W) ∧ (l.length : ℤ) ≤ W

/-- The time bound at the block `g`. -/
def T (g : ℕ → ℤ) : Sr2lkriIns → ℕ
  | cst _ _ => 10
  | add _ _ _ | mul _ _ _ => 20
  | addc _ _ _ | mulc _ _ _ => 15
  | minc _ _ _ => 25
  | div _ a b => 25 + srDivNatSteps (g a).toNat (g b).toNat
  | cdiv _ a b => 40 + srDivNatSteps ((g a).toNat + (g b).toNat - 1) (g b).toNat
  | pow2 _ a => 50 + 30 * (g a).toNat
  | log2 _ a => 30 + srLog2Steps (g a).toNat
  | tab _ _ l => 15 * (l.length + 1)

end Sr2lkriIns

/-- The address `PB + o` (`PB` in local `pb`). -/
abbrev sr2lkriA (pb o : ℕ) : Expr := v pb +' k o

/-- The cell `PB + a`. -/
abbrev sr2lkriL (pb a : ℕ) : Expr := .load (sr2lkriA pb a)

/-- The test chain of a table: `l[g a]`, entries from index `i`. -/
def sr2lkriTab (pb o a : ℕ) : ℕ → List ℕ → Stmt
  | _, [] => .store (sr2lkriA pb o) (k 0)
  | i, x :: t => .ite (sr2lkriL pb a =' k i) (.store (sr2lkriA pb o) (k x)) (sr2lkriTab pb o a (i + 1) t)

/-- The statement of one instruction (procedures `iDiv`, `iPow`, `iLog`; scratch local `z`). -/
def sr2lkriStmt (pb z iDiv iPow iLog : ℕ) : Sr2lkriIns → Stmt
  | .cst o c => .store (sr2lkriA pb o) (k c)
  | .add o a b => .store (sr2lkriA pb o) (sr2lkriL pb a +' sr2lkriL pb b)
  | .addc o a c => .store (sr2lkriA pb o) (sr2lkriL pb a +' k c)
  | .mul o a b => .store (sr2lkriA pb o) (sr2lkriL pb a *' sr2lkriL pb b)
  | .mulc o a c => .store (sr2lkriA pb o) (sr2lkriL pb a *' k c)
  | .minc o a c => .ite (sr2lkriL pb a <' k c) (.store (sr2lkriA pb o) (sr2lkriL pb a))
      (.store (sr2lkriA pb o) (k c))
  | .div o a b => .call iDiv [sr2lkriL pb a, sr2lkriL pb b] z ;; .store (sr2lkriA pb o) (v z)
  | .cdiv o a b => .ite (sr2lkriL pb b <' k 1) (.store (sr2lkriA pb o) (k 0))
      (.call iDiv [sr2lkriL pb a +' sr2lkriL pb b -' k 1, sr2lkriL pb b] z ;;
        .store (sr2lkriA pb o) (v z))
  | .pow2 o a => .call iPow [sr2lkriL pb a] z ;; .store (sr2lkriA pb o) (v z)
  | .log2 o a => .ite (sr2lkriL pb a <' k 1) (.store (sr2lkriA pb o) (k 0))
      (.call iLog [sr2lkriL pb a] z ;; .store (sr2lkriA pb o) (v z))
  | .tab o a l => sr2lkriTab pb o a 0 l

/-- The statement of a list of instructions. -/
def sr2lkriS (pb z iDiv iPow iLog : ℕ) : List Sr2lkriIns → Stmt
  | [] => .skip
  | i :: t => sr2lkriStmt pb z iDiv iPow iLog i ;; sr2lkriS pb z iDiv iPow iLog t

/-- The block `g = μ (PB + ·)`. -/
abbrev sr2lkriG (PB : ℕ) (μ : ℕ → ℤ) : ℕ → ℤ := fun a => μ (PB + a)

/-- One instruction on the memory. -/
def sr2lkriStep (PB : ℕ) (i : Sr2lkriIns) (μ : ℕ → ℤ) : ℕ → ℤ :=
  Function.update μ (PB + i.o) (i.val (sr2lkriG PB μ))

/-- The memory after a list of instructions. -/
def sr2lkriRun (PB : ℕ) : List Sr2lkriIns → (ℕ → ℤ) → ℕ → ℤ
  | [], μ => μ
  | i :: t, μ => sr2lkriRun PB t (sr2lkriStep PB i μ)

/-- Every instruction is safe at the memory it meets. -/
def sr2lkriOkL (W : ℤ) (PB : ℕ) : List Sr2lkriIns → (ℕ → ℤ) → Prop
  | [], _ => True
  | i :: t, μ => i.Ok W (sr2lkriG PB μ) ∧ sr2lkriOkL W PB t (sr2lkriStep PB i μ)

/-- The time of a list of instructions. -/
def sr2lkriTL (PB : ℕ) : List Sr2lkriIns → (ℕ → ℤ) → ℕ
  | [], _ => 0
  | i :: t, μ => i.T (sr2lkriG PB μ) + sr2lkriTL PB t (sr2lkriStep PB i μ)

/-! ## 1. Expressions -/

section
variable {lim : Limits} {loc μ : ℕ → ℤ} {pb PB : ℕ}

lemma sr2lkri_gA (hl : loc pb = PB) {o : ℕ} (hsp : PB + o < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    Expr.Gives lim ⟨loc, μ⟩ (sr2lkriA pb o) ((PB + o : ℕ) : ℤ) :=
  sr2lvkdr_gaddr hl hsp.le hsw

lemma sr2lkri_gL (hl : loc pb = PB) {a : ℕ} (hsp : PB + a < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    Expr.Gives lim ⟨loc, μ⟩ (sr2lkriL pb a) (μ (PB + a)) :=
  sr2lvkdr_gload (sr2lkri_gA hl hsp hsw) hsp rfl

/-- A store at `PB + o`. -/
lemma sr2lkri_store {P : Program} {dp T : ℕ} {o : ℕ} {e : Expr} {w : ℤ} {Q : State → Prop}
    (hl : loc pb = PB) (hsp : PB + o < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (he : Expr.Gives lim ⟨loc, μ⟩ e w) (hT : e.cost + 5 ≤ T)
    (h : Q ⟨loc, Function.update μ (PB + o) w⟩) :
    Ends lim P dp (.store (sr2lkriA pb o) e) ⟨loc, μ⟩ T Q := by
  have ha := sr2lkri_gA (μ := μ) hl hsp hsw
  refine Ends.store ha.1 he.1 ⟨by rw [ha.2]; positivity, by rw [ha.2]; exact_mod_cast hsp⟩
    (by simp only [sr2lkriA, Expr.cost]; omega) ?_
  simp only [ha.2, he.2, Int.toNat_natCast]
  exact h

end

/-! ## 2. One instruction -/

/-- The post-state of one instruction. -/
def sr2lkriPost (pb z PB : ℕ) (loc μ' : ℕ → ℤ) (σ : State) : Prop :=
  σ.mem = μ' ∧ ∀ x, x ≠ z → σ.loc x = loc x

lemma sr2lkri_tab_ends {lim : Limits} {P : Program} {dp : ℕ} {loc μ : ℕ → ℤ} {pb PB o a : ℕ}
    (hl : loc pb = PB) (ho : PB + o < lim.space) (ha : PB + a < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hga : 0 ≤ μ (PB + a)) :
    ∀ (l : List ℕ) (i : ℕ), (∀ x ∈ l, (x : ℤ) ≤ lim.word) → ((i + l.length : ℕ) : ℤ) ≤ lim.word →
      i ≤ (μ (PB + a)).toNat →
      Ends lim P dp (sr2lkriTab pb o a i l) ⟨loc, μ⟩ (15 * (l.length + 1))
        (fun σ => σ.mem = Function.update μ (PB + o) ((l.getD ((μ (PB + a)).toNat - i) 0 : ℕ) : ℤ) ∧
          σ.loc = loc)
  | [], i, _, _, _ => by
    have hw0 : ((0 : ℕ) : ℤ) ≤ lim.word := le_trans (by positivity) hsw
    exact sr2lkri_store hl ho hsw (sr2lvkdr_gconst hw0) (by simp [Expr.cost]) ⟨by simp, rfl⟩
  | x :: t, i, hx, hil, hi => by
    have hiw : ((i : ℕ) : ℤ) ≤ lim.word := le_trans (by simp at hil ⊢; omega) hil
    have hgl := sr2lkri_gL (μ := μ) hl ha hsw
    refine Ends.ite (15 * (t.length + 1)) ⟨hgl.1, hiw⟩ (fun hc => ?_) (fun hc => ?_)
      (by simp only [Cond.cost, sr2lkriL, sr2lkriA, Expr.cost, List.length_cons]; omega)
    · simp only [Cond.Holds] at hc; rw [hgl.2] at hc; simp only [Expr.val] at hc
      have hxi : (μ (PB + a)).toNat - i = 0 := by omega
      refine (sr2lkri_store (Q := fun σ => σ.mem = Function.update μ (PB + o) (x : ℤ) ∧
        σ.loc = loc) hl ho hsw (sr2lvkdr_gconst (hx x (by simp))) (by simp [Expr.cost]; omega)
        ⟨rfl, rfl⟩).mono le_rfl fun σ h => ⟨by rw [h.1, hxi]; simp, h.2⟩
    · simp only [Cond.Holds] at hc; rw [hgl.2] at hc; simp only [Expr.val] at hc
      have hi' : i + 1 ≤ (μ (PB + a)).toNat := by omega
      refine (sr2lkri_tab_ends hl ho ha hsw hga t (i + 1) (fun y hy => hx y (by simp [hy]))
        (by simp at hil ⊢; omega) hi').mono (by simp) fun σ h => ⟨?_, h.2⟩
      rw [h.1]
      congr 2
      rw [show (μ (PB + a)).toNat - i = ((μ (PB + a)).toNat - (i + 1)) + 1 by omega]
      simp

set_option maxHeartbeats 1000000 in
/-- **One instruction runs.** -/
theorem sr2lkri_one_ends {lim : Limits} {P : Program} {dp pb z iDiv iPow iLog : ℕ}
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hpz : pb ≠ z)
    {PB D : ℕ} (i : Sr2lkriIns) (hD : ∀ x ∈ i.offs, x < D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp < lim.depth)
    {loc μ : ℕ → ℤ} (hl : loc pb = PB) (hok : i.Ok lim.word (sr2lkriG PB μ)) :
    Ends lim P dp (sr2lkriStmt pb z iDiv iPow iLog i) ⟨loc, μ⟩ (i.T (sr2lkriG PB μ))
      (sr2lkriPost pb z PB loc (sr2lkriStep PB i μ)) := by
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hsw
  have gL : ∀ a, PB + a < lim.space → Expr.Gives lim ⟨loc, μ⟩ (sr2lkriL pb a) (μ (PB + a)) :=
    fun a ha => sr2lkri_gL hl ha hsw
  have gLz : ∀ a r, PB + a < lim.space →
      Expr.Gives lim ⟨Function.update loc z r, μ⟩ (sr2lkriL pb a) (μ (PB + a)) := fun a r ha =>
    sr2lkri_gL (by rw [Function.update_of_ne hpz]; exact hl) ha hsw
  have post : ∀ w : ℤ, sr2lkriPost pb z PB loc (Function.update μ (PB + i.o) w)
      ⟨loc, Function.update μ (PB + i.o) w⟩ := fun w => ⟨rfl, fun _ _ => rfl⟩
  have postz : ∀ (w r : ℤ), sr2lkriPost pb z PB loc (Function.update μ (PB + i.o) w)
      ⟨Function.update loc z r, Function.update μ (PB + i.o) w⟩ := fun w r =>
    ⟨rfl, fun x hx => Function.update_of_ne hx _ _⟩
  cases i with
  | cst o c =>
    have ho : PB + o < lim.space := by have := hD o (by simp [Sr2lkriIns.offs]); omega
    exact sr2lkri_store hl ho hsw (sr2lvkdr_gconst hok) (by simp [Expr.cost, Sr2lkriIns.T])
      (post _)
  | add o a b =>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hD
    exact sr2lkri_store hl (by omega) hsw (sr2lvkdr_gadd (gL a (by omega)) (gL b (by omega)) hok)
      (by simp [Expr.cost, Sr2lkriIns.T]) (post _)
  | addc o a c =>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hD
    exact sr2lkri_store hl (by omega) hsw (sr2lvkdr_gadd (gL a (by omega))
      (sr2lvkdr_gconst hok.1) hok.2) (by simp [Expr.cost, Sr2lkriIns.T]) (post _)
  | mul o a b =>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hD
    exact sr2lkri_store hl (by omega) hsw (sr2lvkdr_gmul (gL a (by omega)) (gL b (by omega)) hok)
      (by simp [Expr.cost, Sr2lkriIns.T]) (post _)
  | mulc o a c =>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hD
    exact sr2lkri_store hl (by omega) hsw (sr2lvkdr_gmul (gL a (by omega))
      (sr2lvkdr_gconst hok.1) hok.2) (by simp [Expr.cost, Sr2lkriIns.T]) (post _)
  | minc o a c =>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hD
    have g1 := gL a (by omega)
    refine Ends.ite 10 ⟨g1.1, hok⟩ (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost, Sr2lkriIns.T])
    · simp only [Cond.Holds] at hc; rw [g1.2] at hc; simp only [Expr.val] at hc
      refine sr2lkri_store hl (by omega) hsw g1 (by simp [Expr.cost]) ?_
      have : min (sr2lkriG PB μ a) (c : ℤ) = μ (PB + a) := min_eq_left hc.le
      exact this ▸ post _
    · simp only [Cond.Holds] at hc; rw [g1.2] at hc; simp only [Expr.val] at hc
      refine sr2lkri_store hl (by omega) hsw (sr2lvkdr_gconst hok) (by simp [Expr.cost]) ?_
      have : min (sr2lkriG PB μ a) (c : ℤ) = c := min_eq_right (by simp only [sr2lkriG]; omega)
      exact this ▸ post _
  | div o a b =>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hD
    obtain ⟨h0, h1, hw⟩ := hok
    simp only [sr2lkriG] at h0 h1 hw
    have g1 := gL a (by omega)
    have g2 := gL b (by omega)
    have ea : ((μ (PB + a)).toNat : ℤ) = μ (PB + a) := Int.toNat_of_nonneg h0
    have eb : ((μ (PB + b)).toNat : ℤ) = μ (PB + b) := Int.toNat_of_nonneg (by omega)
    refine Ends.callThen (srDivNat_meets (d := dp + 1) (μ := μ) (a := (μ (PB + a)).toNat)
      (b := (μ (PB + b)).toNat) hdiv (by omega) (by push_cast; rw [ea, eb]; omega))
      (fun r μ' ⟨hμ, hr⟩ => ?_) ⟨fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact g1.1
        · exact g2.1, by simp only [List.map_cons, List.map_nil, g1.2, g2.2, ea, eb]⟩ hd
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sr2lkriL,
        sr2lkriA, Expr.cost, Sr2lkriIns.T, sr2lkriG]; omega)
    subst hμ hr
    exact sr2lkri_store (by rw [Function.update_of_ne hpz]; exact hl) (by omega) hsw
      ⟨trivial, by simp only [Expr.val, Function.update_self, Sr2lkriIns.val, sr2lkriG]⟩
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sr2lkriL, sr2lkriA, Expr.cost, Sr2lkriIns.T, sr2lkriG]; omega) (postz _ _)
  | cdiv o a b =>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hD
    obtain ⟨h0, h1, hw⟩ := hok
    simp only [sr2lkriG] at h0 h1 hw
    have g1 := gL a (by omega)
    have g2 := gL b (by omega)
    have ea : ((μ (PB + a)).toNat : ℤ) = μ (PB + a) := Int.toNat_of_nonneg h0
    have eb : ((μ (PB + b)).toNat : ℤ) = μ (PB + b) := Int.toNat_of_nonneg h1
    have hw1 : ((1 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
    refine Ends.ite (srDivNatSteps ((μ (PB + a)).toNat + (μ (PB + b)).toNat - 1)
        (μ (PB + b)).toNat + 30) ⟨g2.1, hw1⟩ (fun hc => ?_) (fun hc => ?_)
      (by simp only [Cond.cost, Expr.cost, Sr2lkriIns.T, sr2lkriG, sr2lkriL, sr2lkriA]; omega)
    · simp only [Cond.Holds] at hc; rw [g2.2] at hc; simp only [Expr.val] at hc
      have hb0 : (μ (PB + b)).toNat = 0 := by omega
      refine sr2lkri_store hl (by omega) hsw (sr2lvkdr_gconst (c := 0) (by simpa using hw0))
        (by simp [Expr.cost]) ?_
      have : (((((sr2lkriG PB μ a).toNat + (sr2lkriG PB μ b).toNat - 1) /
          (sr2lkriG PB μ b).toNat : ℕ) : ℤ)) = ((0 : ℕ) : ℤ) := by simp [sr2lkriG, hb0]
      exact this ▸ post _
    · simp only [Cond.Holds] at hc; rw [g2.2] at hc; simp only [Expr.val] at hc
      have hb1 : 1 ≤ (μ (PB + b)).toNat := by omega
      have gs := sr2lvkdr_gsub (sr2lvkdr_gadd g1 g2 (by rw [abs_le]; constructor <;> omega))
        (sr2lvkdr_gconst (σ := ⟨loc, μ⟩) hw1) (by push_cast; rw [abs_le]; constructor <;> omega)
      have ev : μ (PB + a) + μ (PB + b) - ((1 : ℕ) : ℤ) =
          (((μ (PB + a)).toNat + (μ (PB + b)).toNat - 1 : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (show 1 ≤ (μ (PB + a)).toNat + (μ (PB + b)).toNat by omega)]
        rw [ea, eb]
      rw [ev] at gs
      have hab1 : 1 ≤ (μ (PB + a)).toNat + (μ (PB + b)).toNat := by omega
      refine Ends.callThen (srDivNat_meets (d := dp + 1) (μ := μ)
        (a := (μ (PB + a)).toNat + (μ (PB + b)).toNat - 1)
        (b := (μ (PB + b)).toNat) hdiv hb1 (by push_cast [Nat.cast_sub hab1]; rw [ea, eb]; omega))
        (fun r μ' ⟨hμ, hr⟩ => ?_) ⟨fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact gs.1
          · exact g2.1, by simp only [List.map_cons, List.map_nil, gs.2, g2.2, eb]⟩ hd
        (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sr2lkriL,
          sr2lkriA, Expr.cost]; omega)
      subst hμ hr
      refine sr2lkri_store (by rw [Function.update_of_ne hpz]; exact hl) (by omega) hsw
        ⟨trivial, by simp only [Expr.val, Function.update_self, Sr2lkriIns.val, sr2lkriG]⟩
        (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sr2lkriL, sr2lkriA, Expr.cost, Sr2lkriIns.T, sr2lkriG]; omega) (postz _ _)
  | pow2 o a =>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hD
    obtain ⟨h0, hw⟩ := hok
    simp only [sr2lkriG] at h0 hw
    have g1 := gL a (by omega)
    have ea : ((μ (PB + a)).toNat : ℤ) = μ (PB + a) := Int.toNat_of_nonneg h0
    refine Ends.callThen (paPow2_meets (d := dp + 1) hpow μ hw)
      (fun r μ' ⟨hr, hμ⟩ => ?_) ⟨fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; exact g1.1, by simp only [List.map_cons, List.map_nil, g1.2, ea]⟩ hd
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sr2lkriL,
        sr2lkriA, Expr.cost, Sr2lkriIns.T, sr2lkriG]; omega)
    subst hμ hr
    exact sr2lkri_store (by rw [Function.update_of_ne hpz]; exact hl) (by omega) hsw
      ⟨trivial, by simp only [Expr.val, Function.update_self, Sr2lkriIns.val, sr2lkriG]⟩
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sr2lkriL, sr2lkriA, Expr.cost, Sr2lkriIns.T, sr2lkriG]; omega) (postz _ _)
  | log2 o a =>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hD
    obtain ⟨h0, hw⟩ := hok
    simp only [sr2lkriG] at h0 hw
    have g1 := gL a (by omega)
    have ea : ((μ (PB + a)).toNat : ℤ) = μ (PB + a) := Int.toNat_of_nonneg h0
    have hw1 : ((1 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
    refine Ends.ite (srLog2Steps (μ (PB + a)).toNat + 20) ⟨g1.1, hw1⟩ (fun hc => ?_) (fun hc => ?_)
      (by simp only [Cond.cost, Expr.cost, Sr2lkriIns.T, sr2lkriG, sr2lkriL, sr2lkriA]; omega)
    · simp only [Cond.Holds] at hc; rw [g1.2] at hc; simp only [Expr.val] at hc
      have ha0 : (μ (PB + a)).toNat = 0 := by omega
      refine sr2lkri_store hl (by omega) hsw (sr2lvkdr_gconst (c := 0) (by simpa using hw0))
        (by simp [Expr.cost]) ?_
      have : (((Nat.log2 (sr2lkriG PB μ a).toNat : ℕ) : ℤ)) = ((0 : ℕ) : ℤ) := by
        simp [sr2lkriG, ha0]
      exact this ▸ post _
    · simp only [Cond.Holds] at hc; rw [g1.2] at hc; simp only [Expr.val] at hc
      refine Ends.callThen (srLog2_meets (d := dp + 1) (μ := μ) (n := (μ (PB + a)).toNat) hlog
        (by omega) (by push_cast; rw [ea]; omega))
        (fun r μ' ⟨hμ, hr⟩ => ?_) ⟨fun e he => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          subst he; exact g1.1, by simp only [List.map_cons, List.map_nil, g1.2, ea]⟩ hd
        (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sr2lkriL,
          sr2lkriA, Expr.cost]; omega)
      subst hμ hr
      exact sr2lkri_store (by rw [Function.update_of_ne hpz]; exact hl) (by omega) hsw
        ⟨trivial, by simp only [Expr.val, Function.update_self, Sr2lkriIns.val, sr2lkriG]⟩
        (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sr2lkriL, sr2lkriA, Expr.cost, Sr2lkriIns.T, sr2lkriG]; omega) (postz _ _)
  | tab o a l =>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hD
    obtain ⟨h0, hx, hlen⟩ := hok
    simp only [sr2lkriG] at h0
    refine (sr2lkri_tab_ends hl (by omega) (by omega) hsw h0 l 0 hx (by simpa using hlen)
      (Nat.zero_le _)).mono (by simp [Sr2lkriIns.T]) fun σ h => ⟨?_, fun x _ => by rw [h.2]⟩
    rw [h.1]
    simp [sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, sr2lkriG]

/-! ## 3. A list of instructions -/

set_option maxHeartbeats 400000 in
/-- **A list of instructions runs**: the memory becomes `sr2lkriRun PB l μ`; locals other than `z`
are kept. -/
theorem sr2lkri_ends {lim : Limits} {P : Program} {dp pb z iDiv iPow iLog : ℕ}
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hpz : pb ≠ z)
    {PB D : ℕ} (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : dp < lim.depth) :
    ∀ (l : List Sr2lkriIns) (loc μ : ℕ → ℤ), (∀ i ∈ l, ∀ x ∈ i.offs, x < D) → loc pb = PB →
      sr2lkriOkL lim.word PB l μ →
      Ends lim P dp (sr2lkriS pb z iDiv iPow iLog l) ⟨loc, μ⟩ (sr2lkriTL PB l μ)
        (fun σ => σ.mem = sr2lkriRun PB l μ ∧ ∀ x, x ≠ z → σ.loc x = loc x)
  | [], loc, μ, _, _, _ => Ends.skip ⟨rfl, fun _ _ => rfl⟩
  | i :: t, loc, μ, hD, hl, hok => by
    refine Ends.pieceThen (sr2lkri_one_ends hdiv hpow hlog hpz i (hD i (by simp)) hsp hsw hd hl
      hok.1) (fun σ ⟨hm, hloc⟩ => ?_) (by simp [sr2lkriTL])
    obtain ⟨loc', μ'⟩ := σ
    simp only at hm hloc
    subst hm
    have hl' : loc' pb = PB := by rw [hloc pb hpz, hl]
    refine (sr2lkri_ends hdiv hpow hlog hpz hsp hsw hd t loc' _ (fun j hj => hD j (by simp [hj]))
      hl' hok.2).mono (by simp [sr2lkriTL]) fun σ ⟨h1, h2⟩ => ⟨by rw [h1]; rfl, fun x hx => by
        rw [h2 x hx, hloc x hx]⟩

/-! ## 4. Reading the result -/

theorem sr2lkriRun_append (PB : ℕ) (l₁ l₂ : List Sr2lkriIns) (μ : ℕ → ℤ) :
    sr2lkriRun PB (l₁ ++ l₂) μ = sr2lkriRun PB l₂ (sr2lkriRun PB l₁ μ) := by
  induction l₁ generalizing μ with
  | nil => rfl
  | cons i t ih => exact ih _

theorem sr2lkriOkL_append (W : ℤ) (PB : ℕ) (l₁ l₂ : List Sr2lkriIns) (μ : ℕ → ℤ) :
    sr2lkriOkL W PB (l₁ ++ l₂) μ ↔
      sr2lkriOkL W PB l₁ μ ∧ sr2lkriOkL W PB l₂ (sr2lkriRun PB l₁ μ) := by
  induction l₁ generalizing μ with
  | nil => simp [sr2lkriOkL, sr2lkriRun]
  | cons i t ih => simp only [List.cons_append, sr2lkriOkL, ih, sr2lkriRun, and_assoc]

theorem sr2lkriTL_append (PB : ℕ) (l₁ l₂ : List Sr2lkriIns) (μ : ℕ → ℤ) :
    sr2lkriTL PB (l₁ ++ l₂) μ = sr2lkriTL PB l₁ μ + sr2lkriTL PB l₂ (sr2lkriRun PB l₁ μ) := by
  induction l₁ generalizing μ with
  | nil => simp [sr2lkriTL, sr2lkriRun]
  | cons i t ih => simp only [List.cons_append, sr2lkriTL, ih, sr2lkriRun]; omega

/-- Cells that no instruction writes keep their value. -/
theorem sr2lkriRun_keep (PB : ℕ) (l : List Sr2lkriIns) (μ : ℕ → ℤ) (a : ℕ)
    (ha : ∀ i ∈ l, PB + i.o ≠ a) : sr2lkriRun PB l μ a = μ a := by
  induction l generalizing μ with
  | nil => rfl
  | cons i t ih =>
    simp only [sr2lkriRun]
    rw [ih _ (fun j hj => ha j (by simp [hj])), sr2lkriStep,
      Function.update_of_ne (Ne.symm (ha i (by simp)))]

/-- One step at its own cell. -/
@[simp] theorem sr2lkriStep_self (PB : ℕ) (i : Sr2lkriIns) (μ : ℕ → ℤ) :
    sr2lkriStep PB i μ (PB + i.o) = i.val (sr2lkriG PB μ) := by
  simp [sr2lkriStep]

theorem sr2lkriStep_ne (PB : ℕ) (i : Sr2lkriIns) (μ : ℕ → ℤ) (a : ℕ) (ha : a ≠ PB + i.o) :
    sr2lkriStep PB i μ a = μ a := by
  simp [sr2lkriStep, Function.update_of_ne ha]

/-- The memory of one step, at `PB + x`. -/
theorem sr2lkriStep_g (PB : ℕ) (i : Sr2lkriIns) (μ : ℕ → ℤ) (x : ℕ) :
    sr2lkriStep PB i μ (PB + x) = if x = i.o then i.val (sr2lkriG PB μ) else μ (PB + x) := by
  split_ifs with h
  · subst h; simp
  · exact sr2lkriStep_ne PB i μ _ (by omega)

/-! ## 5. Shifting and locality -/

@[simp] theorem sr2lkriG_zero (g : ℕ → ℤ) : sr2lkriG 0 g = g := by
  funext a; simp [sr2lkriG]

theorem sr2lkriStep_shift (PB : ℕ) (i : Sr2lkriIns) (μ : ℕ → ℤ) :
    sr2lkriG PB (sr2lkriStep PB i μ) = sr2lkriStep 0 i (sr2lkriG PB μ) := by
  funext y
  simp only [sr2lkriG, sr2lkriStep, Function.update_apply, Nat.zero_add]
  by_cases h : y = i.o
  · subst h; simp
  · rw [if_neg (by omega), if_neg h]

/-- The run seen from `PB` is the run of the block at `0`. -/
theorem sr2lkriRun_shift (PB : ℕ) (l : List Sr2lkriIns) (μ : ℕ → ℤ) :
    sr2lkriG PB (sr2lkriRun PB l μ) = sr2lkriRun 0 l (sr2lkriG PB μ) := by
  induction l generalizing μ with
  | nil => rfl
  | cons i t ih => simp only [sr2lkriRun]; rw [ih, sr2lkriStep_shift]

theorem sr2lkriOkL_shift (W : ℤ) (PB : ℕ) (l : List Sr2lkriIns) (μ : ℕ → ℤ) :
    sr2lkriOkL W PB l μ ↔ sr2lkriOkL W 0 l (sr2lkriG PB μ) := by
  induction l generalizing μ with
  | nil => simp [sr2lkriOkL]
  | cons i t ih => simp only [sr2lkriOkL, ih, sr2lkriStep_shift, sr2lkriG_zero]

theorem sr2lkriTL_shift (PB : ℕ) (l : List Sr2lkriIns) (μ : ℕ → ℤ) :
    sr2lkriTL PB l μ = sr2lkriTL 0 l (sr2lkriG PB μ) := by
  induction l generalizing μ with
  | nil => rfl
  | cons i t ih => simp only [sr2lkriTL, ih, sr2lkriStep_shift, sr2lkriG_zero]

/-- One instruction depends only on the cells below `D`. -/
theorem sr2lkriIns_congr {D : ℕ} (i : Sr2lkriIns) (hD : ∀ x ∈ i.offs, x < D) {g g' : ℕ → ℤ}
    (h : ∀ x < D, g x = g' x) (W : ℤ) :
    i.val g = i.val g' ∧ (i.Ok W g ↔ i.Ok W g') ∧ i.T g = i.T g' := by
  have hh : ∀ x ∈ i.offs, g x = g' x := fun x hx => h x (hD x hx)
  cases i <;>
    simp only [Sr2lkriIns.offs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hh <;>
    simp [Sr2lkriIns.val, Sr2lkriIns.Ok, Sr2lkriIns.T, hh]

theorem sr2lkriStep_congr {D : ℕ} (i : Sr2lkriIns) (hD : ∀ x ∈ i.offs, x < D) {g g' : ℕ → ℤ}
    (h : ∀ x < D, g x = g' x) : ∀ x < D, sr2lkriStep 0 i g x = sr2lkriStep 0 i g' x := by
  intro x hx
  have := (sr2lkriIns_congr i hD (g := g) (g' := g') h 0).1
  simp only [sr2lkriStep, sr2lkriG_zero, Function.update_apply, Nat.zero_add, this, h x hx]

/-- **Locality**: a list of instructions on offsets below `D` sees only the cells below `D`. -/
theorem sr2lkri_congr {D : ℕ} (W : ℤ) : ∀ (l : List Sr2lkriIns),
    (∀ i ∈ l, ∀ x ∈ i.offs, x < D) → ∀ {g g' : ℕ → ℤ}, (∀ x < D, g x = g' x) →
      (sr2lkriOkL W 0 l g ↔ sr2lkriOkL W 0 l g') ∧ sr2lkriTL 0 l g = sr2lkriTL 0 l g' ∧
        ∀ x < D, sr2lkriRun 0 l g x = sr2lkriRun 0 l g' x
  | [], _, g, g', h => ⟨by simp [sr2lkriOkL], rfl, h⟩
  | i :: t, hD, g, g', h => by
    have hi := hD i (by simp)
    have c1 := sr2lkriIns_congr i hi (g := g) (g' := g') h W
    have ih := sr2lkri_congr W t (fun j hj => hD j (by simp [hj])) (sr2lkriStep_congr i hi h)
    simp only [sr2lkriOkL, sr2lkriTL, sr2lkriRun, sr2lkriG_zero]
    exact ⟨and_congr c1.2.1 ih.1, by rw [c1.2.2, ih.2.1], ih.2.2⟩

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
# W16(d) nested kind RAM: a block machine with loops (`ModSr2LayNestedKindRamPeIr`)

Prefix `sr2lnkrei`. Family-agnostic. The straight-line block machine `Sr2lkriIns`
(ModSr2LayKindRamLibIns) extended with subtraction, indirect loads and stores, branches and
counting loops (`Sr2lnkreiP`). All working values live in a block of `D` cells at `PB` (base in
local `pb`). A program is compiled once (`sr2lnkreiC`) and proved once (**`sr2lnkrei_ends`**):
the statement ends in the memory `sr2lnkreiRun PB p μ` within `sr2lnkreiT PB p μ` steps, whenever
`p` is well formed (`Sr2lnkreiP.Wf D`) and safe at the memory it meets (`sr2lnkreiOk`).
So every program built on it is verified by pure functional reasoning about `sr2lnkreiRun`.

Nodes (`g a = μ (PB + a)`):
* `ins i`: an instruction of the straight-line machine.
* `sub o a b`: `g o := g a − g b`.
* `ld o a`: `g o := μ (g a)` (any address below `space`).
* `st a b`: `μ (g a) := g b`, for an address outside the block.
* `seq p q`, `ite a b p q` (`if g a < g b`), `ieq a b p q` (`if g a = g b`).
* `loop c n b`: `for g c = 0, …, g n − 1 do b` (the body writes neither `c` nor `n`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Programs of the block machine with loops. -/
inductive Sr2lnkreiP
  | skip
  | ins (i : Sr2lkriIns)
  | sub (o a b : ℕ)
  | ld (o a : ℕ)
  | st (a b : ℕ)
  | seq (p q : Sr2lnkreiP)
  | ite (a b : ℕ) (p q : Sr2lnkreiP)
  | ieq (a b : ℕ) (p q : Sr2lnkreiP)
  | loop (c n : ℕ) (b : Sr2lnkreiP)

namespace Sr2lnkreiP

/-- The block cells a program may write. -/
def wr : Sr2lnkreiP → List ℕ
  | skip => []
  | ins i => [i.o]
  | sub o _ _ => [o]
  | ld o _ => [o]
  | st _ _ => []
  | seq p q => p.wr ++ q.wr
  | ite _ _ p q => p.wr ++ q.wr
  | ieq _ _ p q => p.wr ++ q.wr
  | loop c _ b => c :: b.wr

/-- Well-formedness: offsets below `D`; loop counters and bounds not written by the body. -/
def Wf (D : ℕ) : Sr2lnkreiP → Prop
  | skip => True
  | ins i => ∀ x ∈ i.offs, x < D
  | sub o a b => o < D ∧ a < D ∧ b < D
  | ld o a => o < D ∧ a < D
  | st a b => a < D ∧ b < D
  | seq p q => p.Wf D ∧ q.Wf D
  | ite a b p q => a < D ∧ b < D ∧ p.Wf D ∧ q.Wf D
  | ieq a b p q => a < D ∧ b < D ∧ p.Wf D ∧ q.Wf D
  | loop c n b => c < D ∧ n < D ∧ c ≠ n ∧ c ∉ b.wr ∧ n ∉ b.wr ∧ b.Wf D

/-- A list of programs in sequence. -/
def seqL : List Sr2lnkreiP → Sr2lnkreiP
  | [] => skip
  | p :: t => seq p (seqL t)

end Sr2lnkreiP

/-! ## 1. Semantics -/

/-- The iterates of a loop: counter `0`, then body and increment. -/
def sr2lnkreiIt (PB c : ℕ) (f : (ℕ → ℤ) → ℕ → ℤ) (μ : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => Function.update μ (PB + c) 0
  | j + 1 => Function.update (f (sr2lnkreiIt PB c f μ j)) (PB + c) ((j : ℤ) + 1)

/-- **The memory after a program.** -/
def sr2lnkreiRun (PB : ℕ) : Sr2lnkreiP → (ℕ → ℤ) → ℕ → ℤ
  | .skip, μ => μ
  | .ins i, μ => sr2lkriStep PB i μ
  | .sub o a b, μ => Function.update μ (PB + o) (μ (PB + a) - μ (PB + b))
  | .ld o a, μ => Function.update μ (PB + o) (μ (μ (PB + a)).toNat)
  | .st a b, μ => Function.update μ (μ (PB + a)).toNat (μ (PB + b))
  | .seq p q, μ => sr2lnkreiRun PB q (sr2lnkreiRun PB p μ)
  | .ite a b p q, μ =>
    if μ (PB + a) < μ (PB + b) then sr2lnkreiRun PB p μ else sr2lnkreiRun PB q μ
  | .ieq a b p q, μ =>
    if μ (PB + a) = μ (PB + b) then sr2lnkreiRun PB p μ else sr2lnkreiRun PB q μ
  | .loop c n b, μ => sr2lnkreiIt PB c (sr2lnkreiRun PB b) μ (μ (PB + n)).toNat

/-- **Safety** at word bound `W`, space `S`, block `[PB, PB + D)`. -/
def sr2lnkreiOk (W : ℤ) (S PB D : ℕ) : Sr2lnkreiP → (ℕ → ℤ) → Prop
  | .skip, _ => True
  | .ins i, μ => i.Ok W (sr2lkriG PB μ)
  | .sub _ a b, μ => |μ (PB + a) - μ (PB + b)| ≤ W
  | .ld _ a, μ => 0 ≤ μ (PB + a) ∧ μ (PB + a) < S
  | .st a _, μ => 0 ≤ μ (PB + a) ∧ μ (PB + a) < S ∧
      ((μ (PB + a)).toNat < PB ∨ PB + D ≤ (μ (PB + a)).toNat)
  | .seq p q, μ => sr2lnkreiOk W S PB D p μ ∧ sr2lnkreiOk W S PB D q (sr2lnkreiRun PB p μ)
  | .ite a b p q, μ =>
    if μ (PB + a) < μ (PB + b) then sr2lnkreiOk W S PB D p μ else sr2lnkreiOk W S PB D q μ
  | .ieq a b p q, μ =>
    if μ (PB + a) = μ (PB + b) then sr2lnkreiOk W S PB D p μ else sr2lnkreiOk W S PB D q μ
  | .loop c n b, μ => (((μ (PB + n)).toNat : ℕ) : ℤ) + 1 ≤ W ∧
      ∀ j < (μ (PB + n)).toNat, sr2lnkreiOk W S PB D b (sr2lnkreiIt PB c (sr2lnkreiRun PB b) μ j)

/-- **The time bound.** -/
def sr2lnkreiT (PB : ℕ) : Sr2lnkreiP → (ℕ → ℤ) → ℕ
  | .skip, _ => 0
  | .ins i, μ => i.T (sr2lkriG PB μ)
  | .sub _ _ _, _ => 15
  | .ld _ _, _ => 15
  | .st _ _, _ => 15
  | .seq p q, μ => sr2lnkreiT PB p μ + sr2lnkreiT PB q (sr2lnkreiRun PB p μ)
  | .ite a b p q, μ =>
    12 + if μ (PB + a) < μ (PB + b) then sr2lnkreiT PB p μ else sr2lnkreiT PB q μ
  | .ieq a b p q, μ =>
    12 + if μ (PB + a) = μ (PB + b) then sr2lnkreiT PB p μ else sr2lnkreiT PB q μ
  | .loop c n b, μ => 30 + ∑ j ∈ range (μ (PB + n)).toNat,
      (sr2lnkreiT PB b (sr2lnkreiIt PB c (sr2lnkreiRun PB b) μ j) + 30)

/-! ## 2. Compilation -/

/-- **The compiled statement** (block base in local `pb`, scratch local `z`). -/
def sr2lnkreiC (pb z iDiv iPow iLog : ℕ) : Sr2lnkreiP → Stmt
  | .skip => .skip
  | .ins i => sr2lkriStmt pb z iDiv iPow iLog i
  | .sub o a b => .store (sr2lkriA pb o) (sr2lkriL pb a -' sr2lkriL pb b)
  | .ld o a => .store (sr2lkriA pb o) (.load (sr2lkriL pb a))
  | .st a b => .store (sr2lkriL pb a) (sr2lkriL pb b)
  | .seq p q => .seq (sr2lnkreiC pb z iDiv iPow iLog p) (sr2lnkreiC pb z iDiv iPow iLog q)
  | .ite a b p q => .ite (.lt (sr2lkriL pb a) (sr2lkriL pb b))
      (sr2lnkreiC pb z iDiv iPow iLog p) (sr2lnkreiC pb z iDiv iPow iLog q)
  | .ieq a b p q => .ite (.eq (sr2lkriL pb a) (sr2lkriL pb b))
      (sr2lnkreiC pb z iDiv iPow iLog p) (sr2lnkreiC pb z iDiv iPow iLog q)
  | .loop c _n b => .seq (.store (sr2lkriA pb c) (k 0))
      (.while (.lt (sr2lkriL pb c) (sr2lkriL pb _n))
        (.seq (sr2lnkreiC pb z iDiv iPow iLog b)
          (.store (sr2lkriA pb c) (sr2lkriL pb c +' k 1))))

/-! ## 3. Kept cells -/

theorem sr2lnkrei_it_c (PB c : ℕ) (f : (ℕ → ℤ) → ℕ → ℤ) (μ : ℕ → ℤ) (j : ℕ) :
    sr2lnkreiIt PB c f μ j (PB + c) = j := by
  cases j <;> simp [sr2lnkreiIt]

/-- **Unwritten block cells keep their value.** -/
theorem sr2lnkrei_keep {W : ℤ} {S PB D x : ℕ} (hx : x < D) :
    ∀ (p : Sr2lnkreiP) (μ : ℕ → ℤ), p.Wf D → x ∉ p.wr → sr2lnkreiOk W S PB D p μ →
      sr2lnkreiRun PB p μ (PB + x) = μ (PB + x)
  | .skip, _, _, _, _ => rfl
  | .ins i, μ, _, hw, _ => by
    simp only [Sr2lnkreiP.wr, List.mem_singleton] at hw
    exact sr2lkriStep_ne PB i μ _ (by omega)
  | .sub o a b, μ, _, hw, _ => by
    simp only [Sr2lnkreiP.wr, List.mem_singleton] at hw
    simp only [sr2lnkreiRun]; rw [Function.update_of_ne (by omega)]
  | .ld o a, μ, _, hw, _ => by
    simp only [Sr2lnkreiP.wr, List.mem_singleton] at hw
    simp only [sr2lnkreiRun]; rw [Function.update_of_ne (by omega)]
  | .st a b, μ, _, _, hok => by
    simp only [sr2lnkreiOk] at hok
    simp only [sr2lnkreiRun]; rw [Function.update_of_ne (by omega)]
  | .seq p q, μ, hwf, hw, hok => by
    simp only [Sr2lnkreiP.wr, List.mem_append, not_or] at hw
    simp only [sr2lnkreiRun]
    rw [sr2lnkrei_keep hx q _ hwf.2 hw.2 hok.2, sr2lnkrei_keep hx p _ hwf.1 hw.1 hok.1]
  | .ite a b p q, μ, hwf, hw, hok => by
    simp only [Sr2lnkreiP.wr, List.mem_append, not_or] at hw
    simp only [sr2lnkreiRun, sr2lnkreiOk] at hok ⊢
    split_ifs at hok ⊢
    · exact sr2lnkrei_keep hx p _ hwf.2.2.1 hw.1 hok
    · exact sr2lnkrei_keep hx q _ hwf.2.2.2 hw.2 hok
  | .ieq a b p q, μ, hwf, hw, hok => by
    simp only [Sr2lnkreiP.wr, List.mem_append, not_or] at hw
    simp only [sr2lnkreiRun, sr2lnkreiOk] at hok ⊢
    split_ifs at hok ⊢
    · exact sr2lnkrei_keep hx p _ hwf.2.2.1 hw.1 hok
    · exact sr2lnkrei_keep hx q _ hwf.2.2.2 hw.2 hok
  | .loop c n b, μ, hwf, hw, hok => by
    simp only [Sr2lnkreiP.wr, List.mem_cons, not_or] at hw
    simp only [sr2lnkreiRun]
    obtain ⟨-, hok⟩ := hok
    have : ∀ j ≤ (μ (PB + n)).toNat,
        sr2lnkreiIt PB c (sr2lnkreiRun PB b) μ j (PB + x) = μ (PB + x) := by
      intro j
      induction j with
      | zero => intro _; simp only [sr2lnkreiIt]; rw [Function.update_of_ne (by omega)]
      | succ j ih =>
        intro hj
        simp only [sr2lnkreiIt]
        rw [Function.update_of_ne (by omega),
          sr2lnkrei_keep hx b _ hwf.2.2.2.2.2 hw.2 (hok j (by omega)), ih (by omega)]
    exact this _ le_rfl

/-- The loop bound is kept by the iterates. -/
theorem sr2lnkrei_it_keep {W : ℤ} {S PB D c n : ℕ} {b : Sr2lnkreiP} (hn : n < D) (hcn : c ≠ n)
    (hb : b.Wf D) (hnw : n ∉ b.wr) (μ : ℕ → ℤ) :
    ∀ j, (∀ i < j, sr2lnkreiOk W S PB D b (sr2lnkreiIt PB c (sr2lnkreiRun PB b) μ i)) →
      sr2lnkreiIt PB c (sr2lnkreiRun PB b) μ j (PB + n) = μ (PB + n)
  | 0, _ => by simp only [sr2lnkreiIt]; rw [Function.update_of_ne (by omega)]
  | j + 1, h => by
    simp only [sr2lnkreiIt]
    rw [Function.update_of_ne (by omega), sr2lnkrei_keep hn b _ hb hnw (h j (by omega)),
      sr2lnkrei_it_keep hn hcn hb hnw μ j fun i hi => h i (by omega)]

/-! ## 4. The compiled statement ends -/

section Ends

variable {lim : Limits} {P : Program} {dp pb z iDiv iPow iLog : ℕ}

theorem sr2lnkrei_gL' {loc μ : ℕ → ℤ} {PB a : ℕ} (hl : loc pb = PB) (hsp : PB + a < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    Expr.Gives lim ⟨loc, μ⟩ (sr2lkriL pb a) (μ (PB + a)) :=
  sr2lvkdr_gload (sr2lvkdr_gaddr (μ := μ) (by rw [hl]) hsp.le hsw) hsp rfl

set_option maxHeartbeats 1000000 in
/-- **The compiled program ends** in the memory `sr2lnkreiRun PB p μ`; locals other than `z`
are kept. -/
theorem sr2lnkrei_ends (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hpz : pb ≠ z) {PB D : ℕ} (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp < lim.depth) :
    ∀ (p : Sr2lnkreiP) (loc μ : ℕ → ℤ), p.Wf D → loc pb = PB →
      sr2lnkreiOk lim.word lim.space PB D p μ →
      Ends lim P dp (sr2lnkreiC pb z iDiv iPow iLog p) ⟨loc, μ⟩ (sr2lnkreiT PB p μ)
        (fun σ => σ.mem = sr2lnkreiRun PB p μ ∧ ∀ x, x ≠ z → σ.loc x = loc x)
  | .skip, loc, μ, _, _, _ => Ends.skip ⟨rfl, fun _ _ => rfl⟩
  | .ins i, loc, μ, hwf, hl, hok =>
    (sr2lkri_one_ends hdiv hpow hlog hpz i hwf hsp hsw hd hl hok).mono le_rfl
      fun σ h => ⟨h.1, h.2⟩
  | .sub o a b, loc, μ, hwf, hl, hok => by
    obtain ⟨ho, ha, hb⟩ := hwf
    exact sr2lkri_store hl (by omega) hsw (sr2lvkdr_gsub (sr2lnkrei_gL' hl (by omega) hsw)
      (sr2lnkrei_gL' hl (by omega) hsw) hok) (by simp [Expr.cost, sr2lnkreiT])
      ⟨rfl, fun _ _ => rfl⟩
  | .ld o a, loc, μ, hwf, hl, hok => by
    obtain ⟨ho, ha⟩ := hwf
    obtain ⟨h0, h1⟩ := hok
    have ga := sr2lnkrei_gL' (μ := μ) hl (show PB + a < lim.space by omega) hsw
    have e : μ (PB + a) = (((μ (PB + a)).toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg h0).symm
    rw [e] at ga
    have hlt : (μ (PB + a)).toNat < lim.space := by omega
    exact sr2lkri_store hl (by omega) hsw (sr2lvkdr_gload ga hlt rfl)
      (by simp [Expr.cost, sr2lnkreiT]) ⟨rfl, fun _ _ => rfl⟩
  | .st a b, loc, μ, hwf, hl, hok => by
    obtain ⟨ha, hb⟩ := hwf
    obtain ⟨h0, h1, -⟩ := hok
    have ga := sr2lnkrei_gL' (μ := μ) hl (show PB + a < lim.space by omega) hsw
    have gb := sr2lnkrei_gL' (μ := μ) hl (show PB + b < lim.space by omega) hsw
    refine Ends.store ga.1 gb.1 (by rw [ga.2]; exact ⟨h0, h1⟩)
      (by simp [Expr.cost, sr2lnkreiT]) ?_
    refine ⟨?_, fun _ _ => rfl⟩
    simp only [ga.2, gb.2, sr2lnkreiRun]
  | .seq p q, loc, μ, hwf, hl, hok => by
    refine Ends.seq (sr2lnkreiT PB p μ) (sr2lnkreiT PB q (sr2lnkreiRun PB p μ))
      ((sr2lnkrei_ends hdiv hpow hlog hpz hsp hsw hd p loc μ hwf.1 hl hok.1).mono le_rfl ?_)
      (by simp [sr2lnkreiT])
    rintro ⟨loc', μ'⟩ ⟨hm, hloc⟩
    simp only at hm hloc
    subst hm
    have hl' : loc' pb = PB := by rw [hloc pb hpz, hl]
    refine (sr2lnkrei_ends hdiv hpow hlog hpz hsp hsw hd q loc' _ hwf.2 hl' hok.2).mono le_rfl
      fun σ ⟨h1, h2⟩ => ⟨h1, fun x hx => by rw [h2 x hx, hloc x hx]⟩
  | .ite a b p q, loc, μ, hwf, hl, hok => by
    obtain ⟨ha, hb, hp, hq⟩ := hwf
    have ga := sr2lnkrei_gL' (μ := μ) hl (show PB + a < lim.space by omega) hsw
    have gb := sr2lnkrei_gL' (μ := μ) hl (show PB + b < lim.space by omega) hsw
    simp only [sr2lnkreiOk] at hok
    refine Ends.ite (if μ (PB + a) < μ (PB + b) then sr2lnkreiT PB p μ else sr2lnkreiT PB q μ)
      ⟨ga.1, gb.1⟩ (fun hc => ?_) (fun hc => ?_)
      (by simp only [Cond.cost, sr2lkriL, sr2lkriA, Expr.cost, sr2lnkreiT]; omega)
    · simp only [Cond.Holds, ga.2, gb.2] at hc
      rw [if_pos hc] at hok ⊢
      refine (sr2lnkrei_ends hdiv hpow hlog hpz hsp hsw hd p loc μ hp hl hok).mono le_rfl ?_
      intro σ h; simp only [sr2lnkreiRun, if_pos hc]; exact h
    · simp only [Cond.Holds, ga.2, gb.2] at hc
      rw [if_neg hc] at hok ⊢
      refine (sr2lnkrei_ends hdiv hpow hlog hpz hsp hsw hd q loc μ hq hl hok).mono le_rfl ?_
      intro σ h; simp only [sr2lnkreiRun, if_neg hc]; exact h
  | .ieq a b p q, loc, μ, hwf, hl, hok => by
    obtain ⟨ha, hb, hp, hq⟩ := hwf
    have ga := sr2lnkrei_gL' (μ := μ) hl (show PB + a < lim.space by omega) hsw
    have gb := sr2lnkrei_gL' (μ := μ) hl (show PB + b < lim.space by omega) hsw
    simp only [sr2lnkreiOk] at hok
    refine Ends.ite (if μ (PB + a) = μ (PB + b) then sr2lnkreiT PB p μ else sr2lnkreiT PB q μ)
      ⟨ga.1, gb.1⟩ (fun hc => ?_) (fun hc => ?_)
      (by simp only [Cond.cost, sr2lkriL, sr2lkriA, Expr.cost, sr2lnkreiT]; omega)
    · simp only [Cond.Holds, ga.2, gb.2] at hc
      rw [if_pos hc] at hok ⊢
      refine (sr2lnkrei_ends hdiv hpow hlog hpz hsp hsw hd p loc μ hp hl hok).mono le_rfl ?_
      intro σ h; simp only [sr2lnkreiRun, if_pos hc]; exact h
    · simp only [Cond.Holds, ga.2, gb.2] at hc
      rw [if_neg hc] at hok ⊢
      refine (sr2lnkrei_ends hdiv hpow hlog hpz hsp hsw hd q loc μ hq hl hok).mono le_rfl ?_
      intro σ h; simp only [sr2lnkreiRun, if_neg hc]; exact h
  | .loop c n b, loc, μ, hwf, hl, hok => by
    obtain ⟨hc, hn, hcn, hcw, hnw, hb⟩ := hwf
    obtain ⟨hm, hok⟩ := hok
    set m := (μ (PB + n)).toNat with hmdef
    set It := sr2lnkreiIt PB c (sr2lnkreiRun PB b) μ with hIt
    have hw0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hsw
    have gc : ∀ (l' : ℕ → ℤ) (μ' : ℕ → ℤ), l' pb = PB →
        Expr.Gives lim ⟨l', μ'⟩ (sr2lkriA pb c) ((PB + c : ℕ) : ℤ) := fun l' μ' h =>
      sr2lvkdr_gaddr (μ := μ') (by rw [h]) (by omega) hsw
    let I : ℕ → State → Prop := fun j σ =>
      σ.mem = It j ∧ σ.loc pb = PB ∧ ∀ x, x ≠ z → σ.loc x = loc x
    have hkeepn : ∀ j ≤ m, It j (PB + n) = μ (PB + n) := fun j hj =>
      sr2lnkrei_it_keep (W := lim.word) (S := lim.space) (D := D) hn hcn hb hnw μ j
        fun i hi => hok i (by omega)
    have hcc : (Cond.lt (sr2lkriL pb c) (sr2lkriL pb n)).cost = 9 := by
      simp [Cond.cost, Expr.cost]
    refine Ends.seq 5 (∑ j ∈ range m, ((Cond.lt (sr2lkriL pb c) (sr2lkriL pb n)).cost + 1 +
        (sr2lnkreiT PB b (It j) + 10)) + ((Cond.lt (sr2lkriL pb c) (sr2lkriL pb n)).cost + 1)) ?_ ?_
    rotate_left
    · rw [hcc]
      show 5 + (∑ j ∈ range m, (9 + 1 + (sr2lnkreiT PB b (It j) + 10)) + (9 + 1)) ≤
        30 + ∑ j ∈ range m, (sr2lnkreiT PB b (It j) + 30)
      have : ∑ j ∈ range m, (9 + 1 + (sr2lnkreiT PB b (It j) + 10)) ≤
          ∑ j ∈ range m, (sr2lnkreiT PB b (It j) + 30) := sum_le_sum fun j _ => by omega
      omega
    refine Ends.store (gc loc μ hl).1 (sr2lvkdr_gconst (c := 0) (by simpa using hw0)).1
      (by rw [(gc loc μ hl).2]; exact ⟨by positivity, by exact_mod_cast (show PB + c < lim.space by omega)⟩)
      (by simp [Expr.cost]) ?_
    simp only [(gc loc μ hl).2, Int.toNat_natCast]
    refine Ends.while (c := .lt (sr2lkriL pb c) (sr2lkriL pb n)) I m
      (fun j => sr2lnkreiT PB b (It j) + 10) ⟨?_, hl, fun _ _ => rfl⟩ ?_ ?_
    · simp only [hIt, sr2lnkreiIt]; rfl
    · rintro j ⟨loc', μ'⟩ hj ⟨hm', hl', hloc'⟩
      simp only at hm' hl' hloc'
      subst hm'
      have gcl := sr2lnkrei_gL' (μ := It j) hl' (show PB + c < lim.space by omega) hsw
      have gnl := sr2lnkrei_gL' (μ := It j) hl' (show PB + n < lim.space by omega) hsw
      refine ⟨⟨gcl.1, gnl.1⟩, ?_, ?_⟩
      · show Expr.val _ (sr2lkriL pb c) < Expr.val _ (sr2lkriL pb n)
        rw [gcl.2, gnl.2, hkeepn j hj.le, hIt, sr2lnkrei_it_c]; omega
      · refine Ends.seq (sr2lnkreiT PB b (It j)) 10
          ((sr2lnkrei_ends hdiv hpow hlog hpz hsp hsw hd b loc' (It j) hb hl' (hok j hj)).mono
            le_rfl ?_) le_rfl
        rintro ⟨loc'', μ''⟩ ⟨hm'', hloc''⟩
        simp only at hm'' hloc''
        subst hm''
        have hl'' : loc'' pb = PB := by rw [hloc'' pb hpz, hl']
        have hcv : sr2lnkreiRun PB b (It j) (PB + c) = j := by
          rw [sr2lnkrei_keep hc b _ hb hcw (hok j hj), hIt, sr2lnkrei_it_c]
        have gcl' := sr2lnkrei_gL' (μ := sr2lnkreiRun PB b (It j)) hl''
          (show PB + c < lim.space by omega) hsw
        rw [hcv] at gcl'
        have g1 : Expr.Gives lim ⟨loc'', sr2lnkreiRun PB b (It j)⟩ (k 1) ((1 : ℕ) : ℤ) :=
          sr2lvkdr_gconst (by push_cast; omega)
        have gs := sr2lvkdr_gadd gcl' g1 (by
          rw [abs_of_nonneg (by positivity)]; push_cast
          have : (j : ℤ) + 1 ≤ m := by exact_mod_cast hj
          omega)
        refine Ends.store (gc loc'' _ hl'').1 gs.1
          (by rw [(gc loc'' _ hl'').2]; exact ⟨by positivity, by exact_mod_cast (show PB + c < lim.space by omega)⟩)
          (by simp [Expr.cost]) ⟨?_, hl'', fun x hx => (hloc'' x hx).trans (hloc' x hx)⟩
        show Function.update (sr2lnkreiRun PB b (It j))
          ((sr2lkriA pb c).val ⟨loc'', sr2lnkreiRun PB b (It j)⟩).toNat
          ((sr2lkriL pb c +' k 1).val ⟨loc'', sr2lnkreiRun PB b (It j)⟩) = It (j + 1)
        rw [(gc loc'' _ hl'').2, gs.2, Int.toNat_natCast, hIt]
        simp only [sr2lnkreiIt]; push_cast; rfl
    · rintro ⟨loc', μ'⟩ ⟨hm', hl', hloc'⟩
      simp only at hm' hl' hloc'
      subst hm'
      have gcl := sr2lnkrei_gL' (μ := It m) hl' (show PB + c < lim.space by omega) hsw
      have gnl := sr2lnkrei_gL' (μ := It m) hl' (show PB + n < lim.space by omega) hsw
      refine ⟨⟨gcl.1, gnl.1⟩, ?_, ⟨rfl, hloc'⟩⟩
      show ¬ Expr.val _ (sr2lkriL pb c) < Expr.val _ (sr2lkriL pb n)
      rw [gcl.2, gnl.2, hkeepn m le_rfl, hIt, sr2lnkrei_it_c]; omega

end Ends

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
# W16(a) affine kind RAM, K test: a specification calculus for the block machine
(`ModSr2LayAffineKindRamQKSp`)

Prefix `sr2lakqk`. Family-agnostic. `Sr2lakqkSp W S PB D F p μ t Q`: the block program `p`
(ModSr2LayNestedKindRamPeIr) is safe at `μ`, takes at most `t` steps, and its final memory
satisfies `Q`. Rules for every node: `sr2lakqk_sp_seq`, `_ins`, `_sub`, `_ld`, `_st`, `_ite`,
`_ieq`, `_skip`, and the counting loop with an invariant (`sr2lakqk_sp_loop`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Safe, within `t` steps, ending in `Q`. -/
def Sr2lakqkSp (W : ℤ) (S PB D F : ℕ) (p : Sr2lnkreiP) (μ : ℕ → ℤ) (t : ℕ)
    (Q : (ℕ → ℤ) → Prop) : Prop :=
  sr2lnkreiOk W S PB D p μ ∧ sr2lnkreiT PB p μ ≤ t ∧ Q (sr2lnkreiRun PB p μ) ∧
    ∀ x < F, sr2lnkreiRun PB p μ x = μ x

section Sp

variable {W : ℤ} {S PB D F : ℕ}

theorem sr2lakqk_sp_mono {p : Sr2lnkreiP} {μ : ℕ → ℤ} {t t' : ℕ} {Q Q' : (ℕ → ℤ) → Prop}
    (h : Sr2lakqkSp W S PB D F p μ t Q) (ht : t ≤ t') (hQ : ∀ μ', Q μ' → Q' μ') :
    Sr2lakqkSp W S PB D F p μ t' Q' :=
  ⟨h.1, h.2.1.trans ht, hQ _ h.2.2.1, h.2.2.2⟩

theorem sr2lakqk_sp_seq {p q : Sr2lnkreiP} {μ : ℕ → ℤ} {t₁ t₂ : ℕ} {Q₁ Q₂ : (ℕ → ℤ) → Prop}
    (hp : Sr2lakqkSp W S PB D F p μ t₁ Q₁)
    (hq : ∀ μ', Q₁ μ' → Sr2lakqkSp W S PB D F q μ' t₂ Q₂) :
    Sr2lakqkSp W S PB D F (.seq p q) μ (t₁ + t₂) Q₂ := by
  obtain ⟨h1, h2, h3, h3'⟩ := hp
  obtain ⟨h4, h5, h6, h6'⟩ := hq _ h3
  exact ⟨⟨h1, h4⟩, by simp only [sr2lnkreiT]; omega, h6, fun x hx => by
    simp only [sr2lnkreiRun]; rw [h6' x hx, h3' x hx]⟩

theorem sr2lakqk_sp_skip {μ : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop} (h : Q μ) :
    Sr2lakqkSp W S PB D F .skip μ 0 Q :=
  ⟨trivial, le_rfl, h, fun _ _ => rfl⟩

theorem sr2lakqk_sp_ins {i : Sr2lkriIns} {μ : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop}
    (hF : F ≤ PB + i.o) (hok : i.Ok W (sr2lkriG PB μ))
    (h : Q (Function.update μ (PB + i.o) (i.val (sr2lkriG PB μ)))) :
    Sr2lakqkSp W S PB D F (.ins i) μ (i.T (sr2lkriG PB μ)) Q :=
  ⟨hok, le_rfl, h, fun x hx => by
    simp only [sr2lnkreiRun, sr2lkriStep]; rw [Function.update_of_ne (by omega)]⟩

theorem sr2lakqk_sp_sub {o a b : ℕ} {μ : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop}
    (hF : F ≤ PB + o) (hok : |μ (PB + a) - μ (PB + b)| ≤ W)
    (h : Q (Function.update μ (PB + o) (μ (PB + a) - μ (PB + b)))) :
    Sr2lakqkSp W S PB D F (.sub o a b) μ 15 Q :=
  ⟨hok, le_rfl, h, fun x hx => by
    simp only [sr2lnkreiRun]; rw [Function.update_of_ne (by omega)]⟩

theorem sr2lakqk_sp_ld {o a : ℕ} {μ : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop} {x : ℕ}
    (hF : F ≤ PB + o) (hx : μ (PB + a) = x) (hS : x < S)
    (h : Q (Function.update μ (PB + o) (μ x))) :
    Sr2lakqkSp W S PB D F (.ld o a) μ 15 Q := by
  refine ⟨⟨by rw [hx]; positivity, by rw [hx]; exact_mod_cast hS⟩, le_rfl, ?_, fun y hy => ?_⟩
  · simp only [sr2lnkreiRun, hx, Int.toNat_natCast]
    exact h
  · simp only [sr2lnkreiRun]; rw [Function.update_of_ne (by omega)]

theorem sr2lakqk_sp_st {a b : ℕ} {μ : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop} {x : ℕ}
    (hx : μ (PB + a) = x) (hS : x < S) (hout : PB + D ≤ x) (hF : F ≤ x)
    (h : Q (Function.update μ x (μ (PB + b)))) :
    Sr2lakqkSp W S PB D F (.st a b) μ 15 Q := by
  refine ⟨⟨by rw [hx]; positivity, by rw [hx]; exact_mod_cast hS, by
    rw [hx, Int.toNat_natCast]; exact Or.inr hout⟩, le_rfl, ?_, fun y hy => ?_⟩
  · simp only [sr2lnkreiRun, hx, Int.toNat_natCast]
    exact h
  · simp only [sr2lnkreiRun, hx, Int.toNat_natCast]; rw [Function.update_of_ne (by omega)]

theorem sr2lakqk_sp_ite {a b : ℕ} {p q : Sr2lnkreiP} {μ : ℕ → ℤ} {t : ℕ}
    {Q : (ℕ → ℤ) → Prop}
    (hp : μ (PB + a) < μ (PB + b) → Sr2lakqkSp W S PB D F p μ t Q)
    (hq : ¬ μ (PB + a) < μ (PB + b) → Sr2lakqkSp W S PB D F q μ t Q) :
    Sr2lakqkSp W S PB D F (.ite a b p q) μ (12 + t) Q := by
  by_cases hc : μ (PB + a) < μ (PB + b)
  · obtain ⟨h1, h2, h3, h4⟩ := hp hc
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sr2lnkreiOk, sr2lnkreiT, sr2lnkreiRun, if_pos hc]
    exacts [h1, by omega, h3, h4]
  · obtain ⟨h1, h2, h3, h4⟩ := hq hc
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sr2lnkreiOk, sr2lnkreiT, sr2lnkreiRun, if_neg hc]
    exacts [h1, by omega, h3, h4]

theorem sr2lakqk_sp_ieq {a b : ℕ} {p q : Sr2lnkreiP} {μ : ℕ → ℤ} {t : ℕ}
    {Q : (ℕ → ℤ) → Prop}
    (hp : μ (PB + a) = μ (PB + b) → Sr2lakqkSp W S PB D F p μ t Q)
    (hq : ¬ μ (PB + a) = μ (PB + b) → Sr2lakqkSp W S PB D F q μ t Q) :
    Sr2lakqkSp W S PB D F (.ieq a b p q) μ (12 + t) Q := by
  by_cases hc : μ (PB + a) = μ (PB + b)
  · obtain ⟨h1, h2, h3, h4⟩ := hp hc
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sr2lnkreiOk, sr2lnkreiT, sr2lnkreiRun, if_pos hc]
    exacts [h1, by omega, h3, h4]
  · obtain ⟨h1, h2, h3, h4⟩ := hq hc
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sr2lnkreiOk, sr2lnkreiT, sr2lnkreiRun, if_neg hc]
    exacts [h1, by omega, h3, h4]

/-- **The counting loop** `for c < g n do b`, with an invariant `I j` before round `j`. -/
theorem sr2lakqk_sp_loop {c n : ℕ} {b : Sr2lnkreiP} {μ : ℕ → ℤ} (I : ℕ → (ℕ → ℤ) → Prop)
    (tb m : ℕ) (hFc : F ≤ PB + c) (hm : μ (PB + n) = m) (hW : (m : ℤ) + 1 ≤ W)
    (h0 : I 0 (Function.update μ (PB + c) 0))
    (hs : ∀ j < m, ∀ μ', I j μ' → μ' (PB + c) = j →
      Sr2lakqkSp W S PB D F b μ' tb fun μ'' =>
        I (j + 1) (Function.update μ'' (PB + c) ((j : ℤ) + 1))) :
    Sr2lakqkSp W S PB D F (.loop c n b) μ (30 + m * (tb + 30)) (I m) := by
  set It := sr2lnkreiIt PB c (sr2lnkreiRun PB b) μ with hIt
  have hI : ∀ j ≤ m, I j (It j) ∧ ∀ x < F, It j x = μ x := by
    intro j
    induction j with
    | zero => intro _; exact ⟨h0, fun x hx => by
        simp only [hIt, sr2lnkreiIt]; rw [Function.update_of_ne (by omega)]⟩
    | succ j ih =>
      intro hj
      have h := hs j (by omega) (It j) (ih (by omega)).1 (sr2lnkrei_it_c PB c _ μ j)
      refine ⟨by simpa [hIt, sr2lnkreiIt] using h.2.2.1, fun x hx => ?_⟩
      simp only [hIt, sr2lnkreiIt]
      rw [Function.update_of_ne (by omega), h.2.2.2 x hx]
      exact (ih (by omega)).2 x hx
  have hm' : (μ (PB + n)).toNat = m := by rw [hm]; simp
  refine ⟨⟨by rw [hm']; exact hW, fun j hj => ?_⟩, ?_, ?_, ?_⟩
  · rw [hm'] at hj
    exact (hs j hj (It j) (hI j hj.le).1 (sr2lnkrei_it_c PB c _ μ j)).1
  · simp only [sr2lnkreiT, hm']
    rw [← hIt]
    have : ∑ j ∈ range m, (sr2lnkreiT PB b (It j) + 30) ≤ ∑ _j ∈ range m, (tb + 30) :=
      sum_le_sum fun j hj => by
        have := (hs j (mem_range.1 hj) (It j) (hI j (mem_range.1 hj).le).1
          (sr2lnkrei_it_c PB c _ μ j)).2.1
        omega
    rw [sum_const, card_range, smul_eq_mul] at this
    omega
  · simp only [sr2lnkreiRun, hm']
    exact (hI m le_rfl).1
  · simp only [sr2lnkreiRun, hm']
    exact (hI m le_rfl).2




end Sp

/-! ## The block/outside view -/

section Sq

/-- `μ` is the block `g` (offsets `< D`) at `PB` and the outside memory `ν`. -/
def Sr2lakqkRep (PB D : ℕ) (μ g ν : ℕ → ℤ) : Prop :=
  (∀ o < D, μ (PB + o) = g o) ∧ ∀ x, (x < PB ∨ PB + D ≤ x) → μ x = ν x

variable {W : ℤ} {S PB D : ℕ}

/-- Specification on the view: from any memory with view `(g, ν)`. -/
def Sr2lakqkSq (W : ℤ) (S PB D : ℕ) (p : Sr2lnkreiP) (g ν : ℕ → ℤ) (t : ℕ)
    (P : (ℕ → ℤ) → (ℕ → ℤ) → Prop) : Prop :=
  ∀ μ, Sr2lakqkRep PB D μ g ν →
    Sr2lakqkSp W S PB D PB p μ t fun μ' => ∃ g' ν', Sr2lakqkRep PB D μ' g' ν' ∧ P g' ν'

theorem sr2lakqk_rep_blk {μ g ν : ℕ → ℤ} (h : Sr2lakqkRep PB D μ g ν) {o : ℕ} (ho : o < D)
    (v : ℤ) : Sr2lakqkRep PB D (Function.update μ (PB + o) v) (Function.update g o v) ν := by
  refine ⟨fun o' ho' => ?_, fun x hx => ?_⟩
  · by_cases e : o' = o
    · subst e; simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne e]; exact h.1 o' ho'
  · rw [Function.update_of_ne (by omega)]; exact h.2 x hx

theorem sr2lakqk_rep_out {μ g ν : ℕ → ℤ} (h : Sr2lakqkRep PB D μ g ν) {x : ℕ} (hx : PB + D ≤ x)
    (v : ℤ) : Sr2lakqkRep PB D (Function.update μ x v) g (Function.update ν x v) := by
  refine ⟨fun o ho => ?_, fun y hy => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h.1 o ho
  · by_cases e : y = x
    · subst e; simp
    · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h.2 y hy

theorem sr2lakqk_ins_G {μ g : ℕ → ℤ} (i : Sr2lkriIns) (hD : ∀ x ∈ i.offs, x < D)
    (h : ∀ o < D, μ (PB + o) = g o) :
    i.val (sr2lkriG PB μ) = i.val g ∧ (i.Ok W (sr2lkriG PB μ) ↔ i.Ok W g) ∧
      i.T (sr2lkriG PB μ) = i.T g := by
  have hx : ∀ x ∈ i.offs, μ (PB + x) = g x := fun x hx => h x (hD x hx)
  clear h hD
  cases i <;> simp_all [Sr2lkriIns.offs, Sr2lkriIns.val, Sr2lkriIns.Ok, Sr2lkriIns.T, sr2lkriG]

theorem sr2lakqk_sq_mono {p : Sr2lnkreiP} {g ν : ℕ → ℤ} {t t' : ℕ}
    {P P' : (ℕ → ℤ) → (ℕ → ℤ) → Prop}
    (h : Sr2lakqkSq W S PB D p g ν t P) (ht : t ≤ t') (hP : ∀ g' ν', P g' ν' → P' g' ν') :
    Sr2lakqkSq W S PB D p g ν t' P' := fun μ hμ =>
  sr2lakqk_sp_mono (h μ hμ) ht fun _ ⟨g', ν', h1, h2⟩ => ⟨g', ν', h1, hP _ _ h2⟩

theorem sr2lakqk_sq_seq {p q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t₁ t₂ : ℕ}
    {P₁ P₂ : (ℕ → ℤ) → (ℕ → ℤ) → Prop}
    (hp : Sr2lakqkSq W S PB D p g ν t₁ P₁)
    (hq : ∀ g' ν', P₁ g' ν' → Sr2lakqkSq W S PB D q g' ν' t₂ P₂) :
    Sr2lakqkSq W S PB D (.seq p q) g ν (t₁ + t₂) P₂ := fun μ hμ =>
  sr2lakqk_sp_seq (hp μ hμ) fun _ ⟨g', ν', h1, h2⟩ => hq g' ν' h2 _ h1

theorem sr2lakqk_sq_skip {g ν : ℕ → ℤ} {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (h : P g ν) :
    Sr2lakqkSq W S PB D .skip g ν 0 P := fun _ hμ => sr2lakqk_sp_skip ⟨g, ν, hμ, h⟩

theorem sr2lakqk_sq_ins {i : Sr2lkriIns} {g ν : ℕ → ℤ} {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop}
    (hD : ∀ x ∈ i.offs, x < D) (hok : i.Ok W g) (h : P (Function.update g i.o (i.val g)) ν) :
    Sr2lakqkSq W S PB D (.ins i) g ν (i.T g) P := by
  intro μ hμ
  obtain ⟨e1, e2, e3⟩ := sr2lakqk_ins_G (W := W) i hD hμ.1
  have ho : i.o < D := hD _ (by cases i <;> simp [Sr2lkriIns.offs, Sr2lkriIns.o])
  rw [← e3]
  refine sr2lakqk_sp_ins (by omega) (e2.2 hok) ⟨_, ν, sr2lakqk_rep_blk hμ ho _, ?_⟩
  rw [e1]; exact h

theorem sr2lakqk_sq_sub {o a b : ℕ} {g ν : ℕ → ℤ} {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop}
    (ho : o < D) (ha : a < D) (hb : b < D) (hok : |g a - g b| ≤ W)
    (h : P (Function.update g o (g a - g b)) ν) :
    Sr2lakqkSq W S PB D (.sub o a b) g ν 15 P := by
  intro μ hμ
  rw [← hμ.1 a ha, ← hμ.1 b hb] at hok h
  exact sr2lakqk_sp_sub (by omega) hok ⟨_, ν, sr2lakqk_rep_blk hμ ho _, h⟩

theorem sr2lakqk_sq_ld {o a : ℕ} {g ν : ℕ → ℤ} {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} {x : ℕ}
    (ho : o < D) (ha : a < D) (hx : g a = x) (hS : x < S) (hout : x < PB ∨ PB + D ≤ x)
    (h : P (Function.update g o (ν x)) ν) :
    Sr2lakqkSq W S PB D (.ld o a) g ν 15 P := by
  intro μ hμ
  refine sr2lakqk_sp_ld (by omega) (by rw [hμ.1 a ha]; exact hx) hS
    ⟨_, ν, sr2lakqk_rep_blk hμ ho _, ?_⟩
  rw [hμ.2 x hout]; exact h

theorem sr2lakqk_sq_st {a b : ℕ} {g ν : ℕ → ℤ} {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} {x : ℕ}
    (ha : a < D) (hb : b < D) (hx : g a = x) (hS : x < S) (hout : PB + D ≤ x)
    (h : P g (Function.update ν x (g b))) :
    Sr2lakqkSq W S PB D (.st a b) g ν 15 P := by
  intro μ hμ
  refine sr2lakqk_sp_st (by rw [hμ.1 a ha]; exact hx) hS hout (by omega)
    ⟨g, _, sr2lakqk_rep_out hμ hout _, ?_⟩
  rw [hμ.1 b hb]; exact h

theorem sr2lakqk_sq_ite {a b : ℕ} {p q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (ha : a < D) (hb : b < D)
    (hp : g a < g b → Sr2lakqkSq W S PB D p g ν t P)
    (hq : ¬ g a < g b → Sr2lakqkSq W S PB D q g ν t P) :
    Sr2lakqkSq W S PB D (.ite a b p q) g ν (12 + t) P := by
  intro μ hμ
  refine sr2lakqk_sp_ite (fun hc => hp ?_ μ hμ) (fun hc => hq ?_ μ hμ)
  · rwa [hμ.1 a ha, hμ.1 b hb] at hc
  · rwa [hμ.1 a ha, hμ.1 b hb] at hc

theorem sr2lakqk_sq_ieq {a b : ℕ} {p q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (ha : a < D) (hb : b < D)
    (hp : g a = g b → Sr2lakqkSq W S PB D p g ν t P)
    (hq : ¬ g a = g b → Sr2lakqkSq W S PB D q g ν t P) :
    Sr2lakqkSq W S PB D (.ieq a b p q) g ν (12 + t) P := by
  intro μ hμ
  refine sr2lakqk_sp_ieq (fun hc => hp ?_ μ hμ) (fun hc => hq ?_ μ hμ)
  · rwa [hμ.1 a ha, hμ.1 b hb] at hc
  · rwa [hμ.1 a ha, hμ.1 b hb] at hc

/-- **The counting loop** on the view. -/
theorem sr2lakqk_sq_loop {c n : ℕ} {b : Sr2lnkreiP} {g ν : ℕ → ℤ}
    (I : ℕ → (ℕ → ℤ) → (ℕ → ℤ) → Prop) (tb m : ℕ) (hc : c < D) (hn : n < D) (hm : g n = m)
    (hW : (m : ℤ) + 1 ≤ W) (h0 : I 0 (Function.update g c 0) ν)
    (hs : ∀ j < m, ∀ g' ν', I j g' ν' → g' c = j →
      Sr2lakqkSq W S PB D b g' ν' tb fun g'' ν'' =>
        I (j + 1) (Function.update g'' c ((j : ℤ) + 1)) ν'') :
    Sr2lakqkSq W S PB D (.loop c n b) g ν (30 + m * (tb + 30)) (I m) := by
  intro μ hμ
  refine sr2lakqk_sp_loop (fun j μ' => ∃ g' ν', Sr2lakqkRep PB D μ' g' ν' ∧ I j g' ν') tb m
    (by omega) (by rw [hμ.1 n hn]; exact hm) hW ⟨_, ν, sr2lakqk_rep_blk hμ hc _, h0⟩ ?_
  rintro j hj μ' ⟨g', ν', hr, hI⟩ hcj
  have hg : g' c = j := by rw [← hr.1 c hc]; exact hcj
  exact sr2lakqk_sp_mono (hs j hj g' ν' hI hg μ' hr) le_rfl
    fun _ ⟨g'', ν'', h1, h2⟩ => ⟨_, ν'', sr2lakqk_rep_blk h1 hc _, h2⟩

end Sq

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
# Nested kind RAM: a procedure around a block-machine program (`ModSr2LayNestedKindRamEdBw`)

Prefix `sr2lnkrtEd`. Family-agnostic. `sr2lnkrtEdBw na pb z iDiv iPow iLog r p` is a procedure
body with `na` arguments. Argument `pb` holds the block base `PB`. The body stores its arguments
at `PB + 0 … PB + na − 1`, runs the block program `p` (ModSr2LayNestedKindRamPeIr), and returns
the block cell `r`.

**`sr2lnkrtEdBw_meets`**: the memory at the end is `sr2lnkreiRun PB p (sr2lnkrtEdIn PB args μ)`
and the result is its cell `PB + r`. The time is `10 na + sr2lnkreiT … + 10`. So a block program
with loops, run on its arguments, becomes a `Meets`, and the program is verified by reasoning
about `sr2lnkreiRun` alone.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Store locals `0 … n − 1` at `PB + 0 … PB + n − 1` (base in local `pb`). -/
def sr2lnkrtEdSt (pb : ℕ) : ℕ → Stmt
  | 0 => .skip
  | n + 1 => sr2lnkrtEdSt pb n ;; .store (sr2lkriA pb n) (v n)

/-- The memory with the first `n` arguments stored at `PB`. -/
def sr2lnkrtEdInN (PB : ℕ) (args : List ℤ) (μ : ℕ → ℤ) (n : ℕ) : ℕ → ℤ :=
  fun a => if PB ≤ a ∧ a < PB + n then args.getD (a - PB) 0 else μ a

/-- The memory with all arguments stored at `PB`. -/
def sr2lnkrtEdIn (PB : ℕ) (args : List ℤ) (μ : ℕ → ℤ) : ℕ → ℤ :=
  sr2lnkrtEdInN PB args μ args.length

/-- **The wrapper body.** -/
def sr2lnkrtEdBw (na pb z iDiv iPow iLog r : ℕ) (p : Sr2lnkreiP) : Stmt :=
  sr2lnkrtEdSt pb na ;; sr2lnkreiC pb z iDiv iPow iLog p ;; .set 0 (sr2lkriL pb r)

/-- Time of the wrapper. -/
def sr2lnkrtEdBwT (na : ℕ) (PB : ℕ) (p : Sr2lnkreiP) (μ : ℕ → ℤ) : ℕ :=
  10 * na + sr2lnkreiT PB p μ + 10

theorem sr2lnkrtEd_inN_get {PB : ℕ} {args : List ℤ} {μ : ℕ → ℤ} {n i : ℕ} (hi : i < n) :
    sr2lnkrtEdInN PB args μ n (PB + i) = args.getD i 0 := by
  simp [sr2lnkrtEdInN, hi]

theorem sr2lnkrtEd_inN_out {PB : ℕ} {args : List ℤ} {μ : ℕ → ℤ} {n a : ℕ}
    (ha : a < PB ∨ PB + n ≤ a) : sr2lnkrtEdInN PB args μ n a = μ a := by
  simp only [sr2lnkrtEdInN]
  rw [ite_eq_right_iff.2 fun h => absurd h (by omega)]

theorem sr2lnkrtEd_in_get {PB : ℕ} {args : List ℤ} {μ : ℕ → ℤ} {i : ℕ} (hi : i < args.length) :
    sr2lnkrtEdIn PB args μ (PB + i) = args.getD i 0 := sr2lnkrtEd_inN_get hi

theorem sr2lnkrtEd_in_out {PB : ℕ} {args : List ℤ} {μ : ℕ → ℤ} {a : ℕ}
    (ha : a < PB ∨ PB + args.length ≤ a) : sr2lnkrtEdIn PB args μ a = μ a :=
  sr2lnkrtEd_inN_out ha

theorem sr2lnkrtEd_inN_succ (PB : ℕ) (args : List ℤ) (μ : ℕ → ℤ) (n : ℕ) :
    Function.update (sr2lnkrtEdInN PB args μ n) (PB + n) (args.getD n 0) =
      sr2lnkrtEdInN PB args μ (n + 1) := by
  funext a
  by_cases ha : a = PB + n
  · subst ha; simp [sr2lnkrtEdInN]
  · rw [Function.update_of_ne ha]
    simp only [sr2lnkrtEdInN]
    by_cases h1 : PB ≤ a ∧ a < PB + n
    · simp only [h1, show a < PB + (n + 1) by omega, and_self, ↓reduceIte]
    · rw [ite_eq_right_iff.2 fun h => absurd h h1, ite_eq_right_iff.2 fun h => absurd h (by omega)]

section Ends

variable {lim : Limits} {P : Program} {dp : ℕ}

/-- The argument stores. -/
theorem sr2lnkrtEd_st_ends {pb PB : ℕ} {args : List ℤ} {μ : ℕ → ℤ}
    (hPB : args.getD pb 0 = (PB : ℤ)) (hsp : PB + args.length ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    ∀ n ≤ args.length, Ends lim P dp (sr2lnkrtEdSt pb n) ⟨frame args, μ⟩ (10 * n)
      (fun σ => σ = ⟨frame args, sr2lnkrtEdInN PB args μ n⟩)
  | 0, _ => Ends.skip (by
      congr 1; funext a; simp [sr2lnkrtEdInN])
  | n + 1, hn => by
    refine Ends.seq (10 * n) 10 ((sr2lnkrtEd_st_ends hPB hsp hsw n (by omega)).mono le_rfl
      fun σ h => ?_) (by omega)
    subst h
    have ga := sr2lvkdr_gaddr (lim := lim) (loc := frame args) (μ := sr2lnkrtEdInN PB args μ n)
      (i := pb) (c := n) (B := PB) (by simpa [frame] using hPB) (by omega) hsw
    refine Ends.store ga.1 (sr2lvkdr_gvar (lim := lim) (μ := sr2lnkrtEdInN PB args μ n)
      (loc := frame args) (i := n) rfl).1 ?_ (by simp [Expr.cost]) ?_
    · rw [ga.2]
      exact ⟨by positivity, by exact_mod_cast (show PB + n < lim.space by omega)⟩
    · simp only [ga.2, Int.toNat_natCast]
      show (⟨frame args, Function.update (sr2lnkrtEdInN PB args μ n) (PB + n)
        ((v n).val ⟨frame args, sr2lnkrtEdInN PB args μ n⟩)⟩ : State) = _
      simp only [Expr.val, frame]
      rw [sr2lnkrtEd_inN_succ]

set_option maxHeartbeats 1000000 in
/-- **A block program as a procedure.** -/
theorem sr2lnkrtEdBw_meets {p na pb z iDiv iPow iLog r PB D : ℕ} {prog : Sr2lnkreiP}
    (hp : P[p]? = some (sr2lnkrtEdBw na pb z iDiv iPow iLog r prog))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {args : List ℤ} {μ : ℕ → ℤ}
    (hlen : args.length = na) (hpb : pb < na) (hPB : args.getD pb 0 = (PB : ℤ)) (hz : na ≤ z)
    (hnD : na ≤ D) (hr : r < D) (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : dp < lim.depth) (hwf : prog.Wf D)
    (hok : sr2lnkreiOk lim.word lim.space PB D prog (sr2lnkrtEdIn PB args μ)) :
    Meets lim P p dp args μ (sr2lnkrtEdBwT na PB prog (sr2lnkrtEdIn PB args μ)) fun res μ' =>
      μ' = sr2lnkreiRun PB prog (sr2lnkrtEdIn PB args μ) ∧
        res = sr2lnkreiRun PB prog (sr2lnkrtEdIn PB args μ) (PB + r) := by
  refine Meets.of_body hp ?_
  unfold sr2lnkrtEdBw sr2lnkrtEdBwT
  have hloc : frame args pb = (PB : ℤ) := by simpa [frame] using hPB
  refine Ends.seq (10 * na) (sr2lnkreiT PB prog (sr2lnkrtEdIn PB args μ) + 10)
    ((sr2lnkrtEd_st_ends hPB (by omega) hsw na (by omega)).mono le_rfl fun σ h => ?_) (by omega)
  subst h
  rw [← hlen]
  refine Ends.seq (sr2lnkreiT PB prog (sr2lnkrtEdIn PB args μ)) 10
    ((sr2lnkrei_ends hdiv hpow hlog (show pb ≠ z by omega) hsp hsw hd prog (frame args)
      (sr2lnkrtEdIn PB args μ) hwf hloc hok).mono le_rfl fun σ h => ?_) le_rfl
  obtain ⟨σl, σm⟩ := σ
  obtain ⟨hm, hl⟩ := h
  simp only at hm hl
  subst hm
  have hl' : σl pb = (PB : ℤ) := by rw [hl pb (by omega), hloc]
  have g := sr2lnkrei_gL' (lim := lim) (μ := sr2lnkreiRun PB prog (sr2lnkrtEdIn PB args μ)) hl'
    (show PB + r < lim.space by omega) hsw
  refine Ends.set g.1 (by simp [Expr.cost]) ?_
  exact ⟨rfl, by simp only [Function.update_self]; exact g.2⟩

end Ends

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
# Dense visible kind RAM: the rank of a cell from its digits (`ModSr2LayVisKindDenseRamHorner`)

Prefix `sr2lvkdhr`. Args `[DIG, w, C]` with binary digits `DIG[q] = ⌊Y / 2^q⌋ mod 2` (`q < w`)
of a ghost number `Y`: returns `(Y mod 2^w) mod C` by Horner's rule from the top digit, reducing
mod `C` after each step by one conditional subtraction (`sr2lvkdhr_meets`, time `33w + 12`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The loop body. Locals: `0 DIG, 1 w, 2 C, 3 j, 4 r, 5 bit`. -/
def sr2lvkdhrRound : Stmt :=
  .set 5 (.load (v 0 +' v 1 -' k 1 -' v 3)) ;;
    (.set 4 (v 4 +' v 4 +' v 5) ;;
      .ite (.lt (v 4) (v 2)) .skip (.set 4 (v 4 -' v 2)))

/-- The Horner procedure. -/
def sr2lvkdhrBody : Stmt := .set 4 (k 0) ;; (Stmt.for 3 (v 1) sr2lvkdhrRound ;; .set 0 (v 4))

/-- Time of the Horner procedure. -/
def sr2lvkdhrT (w : ℕ) : ℕ := w * 33 + 12

/-- The top `j + 1` digits from the top `j` digits. -/
theorem sr2lvkdhr_top (Y b j : ℕ) :
    Y / 2 ^ b % 2 ^ (j + 1) = 2 * (Y / 2 ^ (b + 1) % 2 ^ j) + Y / 2 ^ b % 2 := by
  rw [pow_succ', Nat.mod_mul, pow_succ, ← Nat.div_div_eq_div_mul]
  ring

set_option maxHeartbeats 4000000 in
/-- **The Horner procedure meets** its contract. -/
theorem sr2lvkdhr_meets {lim : Limits} {P : Program} {p d : ℕ} (hp : P[p]? = some sr2lvkdhrBody)
    {μ : ℕ → ℤ} {DIG w C Y : ℕ} (hC : 1 ≤ C)
    (hbits : ∀ q < w, μ (DIG + q) = ((Y / 2 ^ q % 2 : ℕ) : ℤ))
    (hsp : DIG + w ≤ lim.space) (hword : (lim.space : ℤ) + 2 * C ≤ lim.word) :
    Meets lim P p d [(DIG : ℤ), (w : ℤ), (C : ℤ)] μ (sr2lvkdhrT w)
      fun res μ' => μ' = μ ∧ res = ((Y % 2 ^ w % C : ℕ) : ℤ) := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdhrBody sr2lvkdhrT
  have hspz : ((DIG + w : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspz
  have hD0 : (0 : ℤ) ≤ DIG := Nat.cast_nonneg _
  let I : ℕ → State → Prop := fun j σ => ∃ z5 : ℤ,
    σ = ⟨frame [(DIG : ℤ), (w : ℤ), (C : ℤ), (j : ℤ),
      ((Y / 2 ^ (w - j) % 2 ^ j % C : ℕ) : ℤ), z5], μ⟩
  light_set (0 : ℤ)
  refine Ends.next (w * 33 + 6) (Ends.for I w 25 ?start ?round ?done ?bound
    (by linarith) (by simp only [Expr.cost]; omega)) (by simp only [Expr.cost]; omega)
  case start =>
    refine ⟨0, ?_⟩
    simp only [State.mk.injEq, and_true, Nat.sub_zero, pow_zero, Nat.mod_one, Nat.zero_mod]
    rw [update_frame_setLocal]
    funext i
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [frame]
  case bound =>
    rintro j σ hj - ⟨z5, rfl⟩
    simp [frame]
  case done =>
    rintro σ - ⟨z5, rfl⟩
    refine Ends.setLast ?_ (by simp) (by simp [Expr.cost])
    simp [frame]
  case round =>
    rintro j σ hj - ⟨z5, rfl⟩
    set r := Y / 2 ^ (w - j) % 2 ^ j % C with hr
    have hrC : r < C := Nat.mod_lt _ (by omega)
    have hrz : (r : ℤ) < C := by exact_mod_cast hrC
    have hbit := hbits (w - 1 - j) (by omega)
    have hb01 : Y / 2 ^ (w - 1 - j) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    set b := Y / 2 ^ (w - 1 - j) % 2 with hb
    have hbz : (b : ℤ) < 2 := by exact_mod_cast hb01
    have hld : μ ((DIG : ℤ) + w - 1 - j).toNat = (b : ℤ) := by
      rw [show ((DIG : ℤ) + w - 1 - j).toNat = DIG + (w - 1 - j) by omega, hbit]
    have hld' := hld
    simp at hld'
    have hCz : (1 : ℤ) ≤ C := by exact_mod_cast hC
    light_set (b : ℤ) using hld, hld'
    light_set (2 * (r : ℤ) + b)
    have hnew : Y / 2 ^ (w - (j + 1)) % 2 ^ (j + 1) % C =
        if 2 * r + b < C then 2 * r + b else 2 * r + b - C := by
      have htop := sr2lvkdhr_top Y (w - 1 - j) j
      rw [show w - 1 - j + 1 = w - j by omega] at htop
      rw [show w - (j + 1) = w - 1 - j by omega, htop, ← hb]
      have e : (2 * (Y / 2 ^ (w - j) % 2 ^ j) + b) % C = (2 * r + b) % C := by
        rw [hr]
        exact (((Nat.mod_modEq _ C).mul_left 2).add_right b).symm
      rw [e]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    light_if f1 f2 : 2 * r + b < C
    · light_skip
      refine ⟨by simp, b, ?_⟩
      simp only [State.mk.injEq, and_true]
      rw [hnew, if_pos f1, update_frame_setLocal]
      simp
    · light_set (2 * (r : ℤ) + b - C)
      refine ⟨by simp, b, ?_⟩
      simp only [State.mk.injEq, and_true]
      rw [hnew, if_neg f2, update_frame_setLocal]
      simp only [setLocal]
      push_cast [Nat.cast_sub (show C ≤ 2 * r + b by omega)]
      ring_nf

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
# Dense visible kind RAM: the Pascal table (`ModSr2LayVisKindDenseRamPascal`)

Prefix `sr2lvkdpt`. Args `[W, ST, PT]`: writes `PT[s·ST + κ] = C(s, κ)` for `s < W`, `κ < ST`
(`sr2lvkdpt_meets`), the table the cell loop `sr2lvkde_meets` reads. One flat loop over
`i < W·ST` with the row `s = i / ST` and column `κ = i % ST` kept in locals:
`κ = 0 ↦ 1`, `s = 0 ↦ 0`, else `PT[i − ST − 1] + PT[i − ST]` (Pascal's rule). Time
`sr2lvkdptT W ST = 55·W·ST + 10`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The loop body. Locals: `0 W, 1 ST, 2 PT, 3 i, 4 s, 5 κ`. -/
def sr2lvkdptRound : Stmt :=
  .ite (.eq (v 5) (k 0)) (.store (v 2 +' v 3) (k 1))
    (.ite (.eq (v 4) (k 0)) (.store (v 2 +' v 3) (k 0))
      (.store (v 2 +' v 3) (.load (v 2 +' v 3 -' v 1 -' k 1) +' .load (v 2 +' v 3 -' v 1)))) ;;
  (.set 5 (v 5 +' k 1) ;;
    .ite (.eq (v 5) (v 1)) (.set 5 (k 0) ;; .set 4 (v 4 +' k 1)) .skip)

/-- The Pascal table procedure. -/
def sr2lvkdptBody : Stmt := Stmt.for 3 (v 0 *' v 1) sr2lvkdptRound ;; .set 0 (k 0)

/-- Time of the Pascal table procedure. -/
def sr2lvkdptT (W ST : ℕ) : ℕ := W * ST * 55 + 10

/-- The memory after `j` cells. -/
def sr2lvkdptM (μ : ℕ → ℤ) (ST PT j : ℕ) (a : ℕ) : ℤ :=
  if PT ≤ a ∧ a < PT + j then (((a - PT) / ST).choose ((a - PT) % ST) : ℤ) else μ a

theorem sr2lvkdpt_M0 (μ : ℕ → ℤ) (ST PT : ℕ) : sr2lvkdptM μ ST PT 0 = μ := by
  funext a; simp only [sr2lvkdptM]; rw [if_neg (by omega)]

theorem sr2lvkdpt_M_succ (μ : ℕ → ℤ) (ST PT j : ℕ) :
    Function.update (sr2lvkdptM μ ST PT j) (PT + j) (((j / ST).choose (j % ST) : ℕ) : ℤ) =
      sr2lvkdptM μ ST PT (j + 1) := by
  funext a
  simp only [Function.update_apply, sr2lvkdptM]
  by_cases ha : a = PT + j
  · subst ha; rw [if_pos rfl, if_pos (by omega), show PT + j - PT = j by omega]
  · rw [if_neg ha]
    by_cases h1 : PT ≤ a ∧ a < PT + j
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

theorem sr2lvkdpt_dm {ST q r : ℕ} (hST : 0 < ST) (hr : r < ST) :
    (ST * q + r) / ST = q ∧ (ST * q + r) % ST = r := by
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_add_div hST, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- The next row/column. -/
theorem sr2lvkdpt_next {ST s κ : ℕ} (hST : 0 < ST) (hκ : κ < ST) :
    (ST * s + κ + 1) / ST = (if κ + 1 = ST then s + 1 else s) ∧
      (ST * s + κ + 1) % ST = (if κ + 1 = ST then 0 else κ + 1) := by
  split_ifs with h
  · have e : ST * s + κ + 1 = ST * (s + 1) + 0 := by rw [Nat.mul_succ]; omega
    rw [e]; exact sr2lvkdpt_dm hST hST
  · rw [show ST * s + κ + 1 = ST * s + (κ + 1) by omega]
    exact sr2lvkdpt_dm hST (by omega)

set_option maxHeartbeats 4000000 in
/-- **The Pascal table procedure meets** its contract. -/
theorem sr2lvkdpt_meets {lim : Limits} {P : Program} {p d : ℕ} (hp : P[p]? = some sr2lvkdptBody)
    {μ : ℕ → ℤ} {W ST PT : ℕ} (hsp : PT + W * ST ≤ lim.space)
    (hword : (lim.space : ℤ) + 2 ^ W ≤ lim.word) :
    Meets lim P p d [(W : ℤ), (ST : ℤ), (PT : ℤ)] μ (sr2lvkdptT W ST)
      fun res μ' => res = 0 ∧
        (∀ s < W, ∀ κ < ST, μ' (PT + s * ST + κ) = (s.choose κ : ℤ)) ∧
        ∀ a, a < PT ∨ PT + W * ST ≤ a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdptBody sr2lvkdptT
  have h2W : (1 : ℤ) ≤ 2 ^ W := one_le_pow₀ (by norm_num)
  have hspW : ((PT + W * ST : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspW
  have hPT0 : (0 : ℤ) ≤ PT := Nat.cast_nonneg _
  have hWST0 : (0 : ℤ) ≤ (W : ℤ) * ST := by positivity
  let I : ℕ → State → Prop := fun j σ =>
    σ = ⟨frame [(W : ℤ), (ST : ℤ), (PT : ℤ), (j : ℤ), ((j / ST : ℕ) : ℤ), ((j % ST : ℕ) : ℤ)],
      sr2lvkdptM μ ST PT j⟩
  refine Ends.next (W * ST * 55 + 8) (Ends.for I (W * ST) 45 ?start ?round ?done ?bound
    (by push_cast; linarith) (by simp only [Expr.cost]; omega)) (by omega)
  case start =>
    simp only [I, State.mk.injEq, sr2lvkdpt_M0, and_true, Nat.zero_div, Nat.zero_mod]
    funext i
    simp only [frame, Function.update_apply]
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro j σ hj - rfl
    simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨⟨trivial, trivial, ?_⟩, by push_cast; ring⟩
    rw [abs_of_nonneg hWST0]; linarith
  case done =>
    rintro σ - rfl
    refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost])
    refine ⟨by simp, fun s hs κ hκ => ?_, fun a ha => ?_⟩
    · have hST : 0 < ST := by omega
      have hlt : s * ST + κ < W * ST := by
        have : (s + 1) * ST ≤ W * ST := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul] at this; omega
      simp only [sr2lvkdptM]
      rw [if_pos (by omega), show PT + s * ST + κ - PT = ST * s + κ by rw [Nat.mul_comm]; omega]
      rw [(sr2lvkdpt_dm hST hκ).1, (sr2lvkdpt_dm hST hκ).2]
    · simp only [sr2lvkdptM]
      rw [if_neg (by omega)]
  case round =>
    rintro j σ hj - rfl
    have hST : 0 < ST := by
      rcases Nat.eq_zero_or_pos ST with h | h
      · subst h; simp at hj
      · exact h
    obtain ⟨s, hs⟩ : ∃ s, j / ST = s := ⟨_, rfl⟩
    obtain ⟨κ, hκ⟩ : ∃ κ, j % ST = κ := ⟨_, rfl⟩
    have hκlt : κ < ST := hκ ▸ Nat.mod_lt _ hST
    have hjd : j = ST * s + κ := by rw [← hs, ← hκ, Nat.div_add_mod]
    have hsW : s < W := by
      by_contra hc
      have : W * ST ≤ s * ST := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_comm ST s] at hjd; omega
    have hWle : W ≤ W * ST := Nat.le_mul_of_pos_right _ hST
    have hSTle : ST ≤ W * ST := Nat.le_mul_of_pos_left _ (by omega)
    have hnext := sr2lvkdpt_next (s := s) hST hκlt
    rw [← hjd] at hnext
    have hM := sr2lvkdpt_M_succ μ ST PT j
    rw [hs, hκ] at hM ⊢
    have hchoose : s.choose κ ≤ 2 ^ W :=
      (Nat.choose_le_two_pow s κ).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hwordN : ((lim.space + 2 ^ W : ℕ) : ℤ) ≤ lim.word := by push_cast; exact hword
    generalize hTW : 2 ^ W = TW at hchoose hwordN
    -- the rest of the round (after the store)
    have hrest : Ends lim P d (.set 5 (v 5 +' k 1) ;;
          .ite (.eq (v 5) (v 1)) (.set 5 (k 0) ;; .set 4 (v 4 +' k 1)) .skip)
          ⟨frame [(W : ℤ), (ST : ℤ), (PT : ℤ), (j : ℤ), (s : ℤ), (κ : ℤ)],
            sr2lvkdptM μ ST PT (j + 1)⟩ 14
          (fun σ' => σ'.loc 3 = j ∧
            I (j + 1) { σ' with loc := Function.update σ'.loc 3 ((j : ℤ) + 1) }) := by
      light_set ((κ : ℤ) + 1)
      light_if f1 f2 : κ + 1 = ST
      · rw [if_pos f1, if_pos f1] at hnext
        light_set (0 : ℤ)
        light_set ((s : ℤ) + 1)
        refine ⟨by simp, ?_⟩
        simp only [I, State.mk.injEq, and_true, update_frame_setLocal]
        rw [hnext.1, hnext.2]
        simp
      · rw [if_neg f2, if_neg f2] at hnext
        light_skip
        refine ⟨by simp, ?_⟩
        simp only [I, State.mk.injEq, and_true, update_frame_setLocal]
        rw [hnext.1, hnext.2]
        simp
    light_if f1 f2 : κ = 0
    · light_store (PT + j) (1 : ℤ)
      rw [f1, Nat.choose_zero_right, Nat.cast_one] at hM
      rw [hM]
      exact hrest.mono (by light_time) fun _ h => h
    light_if g1 g2 : s = 0
    · light_store (PT + j) (0 : ℤ)
      rw [g1, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero] at hM
      rw [hM]
      exact hrest.mono (by light_time) fun _ h => h
    -- the two cells of the previous row
    have hj1 : ST + 1 ≤ j := by
      have : ST ≤ ST * s := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hA : sr2lvkdptM μ ST PT j (PT + j - ST - 1) = (((s - 1).choose (κ - 1) : ℕ) : ℤ) := by
      simp only [sr2lvkdptM]
      rw [if_pos (by omega)]
      have e : PT + j - ST - 1 - PT = ST * (s - 1) + (κ - 1) := by
        rw [Nat.mul_sub_one]
        have : ST ≤ ST * s := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [e, (sr2lvkdpt_dm hST (by omega)).1, (sr2lvkdpt_dm hST (by omega)).2]
    have hB : sr2lvkdptM μ ST PT j (PT + j - ST) = (((s - 1).choose κ : ℕ) : ℤ) := by
      simp only [sr2lvkdptM]
      rw [if_pos (by omega)]
      have e : PT + j - ST - PT = ST * (s - 1) + κ := by
        rw [Nat.mul_sub_one]
        have : ST ≤ ST * s := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [e, (sr2lvkdpt_dm hST hκlt).1, (sr2lvkdpt_dm hST hκlt).2]
    have hpas : s.choose κ = (s - 1).choose (κ - 1) + (s - 1).choose κ := by
      have := Nat.choose_succ_succ (s - 1) (κ - 1)
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show s - 1 + 1 = s by omega,
        show κ - 1 + 1 = κ by omega] at this
      exact this
    have hA' : sr2lvkdptM μ ST PT j ((PT : ℤ) + j - ST - 1).toNat =
        (((s - 1).choose (κ - 1) : ℕ) : ℤ) := by
      rw [show ((PT : ℤ) + j - ST - 1).toNat = PT + j - ST - 1 by omega, hA]
    have hB' : sr2lvkdptM μ ST PT j ((PT : ℤ) + j - ST).toNat =
        (((s - 1).choose κ : ℕ) : ℤ) := by
      rw [show ((PT : ℤ) + j - ST).toNat = PT + j - ST by omega, hB]
    light_store (PT + j) ((s.choose κ : ℕ) : ℤ) using hA', hB', hpas
    rw [hM]
    exact hrest.mono (by light_time) fun _ h => h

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
# Projected visible kind RAM: the projected cells of one tag (`ModSr2LayVisKindProjRamCells`)

Prefix `sr2lvkprb`. Generic pieces of the projected G procedure (no family definitions):
* `sr2lvkprbCpyBody` (args `[SRC, n, DST]`): copies `n` words (`sr2lvkprb_cpy_meets`).
* `sr2lvkprbGrpBody` (args `[LB, DB, TB, yc, ac, Lc, Py, Pa, n, OUT]`): the `n` cells of one
  (repetition, group): cell `c` reads the chunk `Yl / 2^{c·yc} mod 2^yc` from the bit row `LB`
  and the string `YX / 2^{c·ac} mod 2^ac` from the bit row `DB` (Horner), and copies the table
  row `TB[(ch·2^ac + st)·Lc + i]` (`i < Lc`) to `OUT + c·Lc + i` (`sr2lvkprb_grp_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Copy -/

/-- Args `[SRC, n, DST]`; local `3` the index. -/
def sr2lvkprbCpyBody : Stmt :=
  Stmt.for 3 (v 1) (.store (v 2 +' v 3) (.load (v 0 +' v 3))) ;; .set 0 (k 0)

/-- Time of the copy. -/
def sr2lvkprbCpyT (n : ℕ) : ℕ := n * 20 + 10

/-- The memory after `j` words. -/
def sr2lvkprbCpyM (μ : ℕ → ℤ) (SRC DST j : ℕ) (a : ℕ) : ℤ :=
  if DST ≤ a ∧ a < DST + j then μ (SRC + (a - DST)) else μ a

theorem sr2lvkprb_cpyM_succ (μ : ℕ → ℤ) (SRC DST j : ℕ) :
    Function.update (sr2lvkprbCpyM μ SRC DST j) (DST + j) (μ (SRC + j)) =
      sr2lvkprbCpyM μ SRC DST (j + 1) := by
  funext a
  simp only [Function.update_apply, sr2lvkprbCpyM]
  by_cases ha : a = DST + j
  · subst ha; rw [if_pos rfl, if_pos (by omega), show DST + j - DST = j by omega]
  · rw [if_neg ha]
    by_cases h1 : DST ≤ a ∧ a < DST + j
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

set_option maxHeartbeats 4000000 in
/-- **The copy meets** its contract. -/
theorem sr2lvkprb_cpy_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lvkprbCpyBody) {μ : ℕ → ℤ} {SRC n DST : ℕ}
    (hdis : SRC + n ≤ DST ∨ DST + n ≤ SRC) (hspS : SRC + n ≤ lim.space)
    (hspD : DST + n ≤ lim.space) (hval : ∀ i < n, |μ (SRC + i)| ≤ lim.word)
    (hword : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(SRC : ℤ), (n : ℤ), (DST : ℤ)] μ (sr2lvkprbCpyT n)
      fun res μ' => res = 0 ∧ (∀ i < n, μ' (DST + i) = μ (SRC + i)) ∧
        ∀ a, a < DST ∨ DST + n ≤ a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkprbCpyBody sr2lvkprbCpyT
  have hspz : ((SRC + n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspS
  have hspz' : ((DST + n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspD
  push_cast at hspz hspz'
  let I : ℕ → State → Prop := fun j σ =>
    σ = ⟨frame [(SRC : ℤ), (n : ℤ), (DST : ℤ), (j : ℤ)], sr2lvkprbCpyM μ SRC DST j⟩
  refine Ends.next (n * 20 + 6) (Ends.for I n 12 ?start ?round ?done ?bound
    (by push_cast; omega) (by simp only [Expr.cost]; omega)) (by omega)
  case start =>
    have hM0 : sr2lvkprbCpyM μ SRC DST 0 = μ := by
      funext a; simp only [sr2lvkprbCpyM]; rw [if_neg (by omega)]
    simp only [I, State.mk.injEq, hM0, and_true]
    funext i
    simp only [frame, Function.update_apply]
    rcases i with _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro j σ hj - rfl
    simp [frame]
  case done =>
    rintro σ - rfl
    refine Ends.setLast ?_ (by simp; omega) (by simp [Expr.cost])
    refine ⟨by simp, fun i hi => ?_, fun a ha => ?_⟩
    · simp only [sr2lvkprbCpyM]
      rw [if_pos (by omega), show DST + i - DST = i by omega]
    · simp only [sr2lvkprbCpyM]
      rw [if_neg (by omega)]
  case round =>
    rintro j σ hj - rfl
    have hl : sr2lvkprbCpyM μ SRC DST j ((SRC : ℤ) + j).toNat = μ (SRC + j) := by
      rw [show ((SRC : ℤ) + j).toNat = SRC + j by omega]
      simp only [sr2lvkprbCpyM]
      rw [if_neg (by omega)]
    have hl' : sr2lvkprbCpyM μ SRC DST j (SRC + j) = μ (SRC + j) := by
      simp only [sr2lvkprbCpyM]
      rw [if_neg (by omega)]
    have hv := hval j hj
    light_store (DST + j) (μ (SRC + j)) using hl, hl', hv
    rw [sr2lvkprb_cpyM_succ]
    refine ⟨by simp, ?_⟩
    simp only [I, State.mk.injEq, and_true, update_frame_setLocal]
    simp

/-! ## 2. The cells of one (repetition, group) -/

/-- The loop body. Locals: `0 LB, 1 DB, 2 TB, 3 yc, 4 ac, 5 Lc, 6 2^yc, 7 2^ac, 8 n, 9 OUT,
10 c, 11 ch, 12 st, 13 junk`. -/
def sr2lvkprbGrpRound (iHor iCpy : ℕ) : Stmt :=
  .call iHor [v 0 +' v 10 *' v 3, v 3, v 6] 11 ;;
  (.call iHor [v 1 +' v 10 *' v 4, v 4, v 7] 12 ;;
  .call iCpy [v 2 +' (v 11 *' v 7 +' v 12) *' v 5, v 5, v 9 +' v 10 *' v 5] 13)

/-- The group procedure. -/
def sr2lvkprbGrpBody (iHor iCpy : ℕ) : Stmt :=
  Stmt.for 10 (v 8) (sr2lvkprbGrpRound iHor iCpy) ;; .set 0 (k 0)

/-- Time of the group procedure. -/
def sr2lvkprbGrpT (yc ac Lc n : ℕ) : ℕ := n * (33 * yc + 33 * ac + 20 * Lc + 160) + 20

/-- The value written at cell `c`, slot `i`. -/
def sr2lvkprbV (T : ℕ → ℕ → ℕ → ℤ) (Yl YX yc ac c i : ℕ) : ℤ :=
  T (Yl / 2 ^ (c * yc) % 2 ^ yc) (YX / 2 ^ (c * ac) % 2 ^ ac) i

theorem sr2lvkprb_mul_lt {c n w q : ℕ} (hc : c < n) (hq : q < w) : c * w + q < n * w := by
  have : (c + 1) * w ≤ n * w := Nat.mul_le_mul_right _ hc
  rw [Nat.add_mul, one_mul] at this; omega

theorem sr2lvkprb_mul_le {c n w : ℕ} (hc : c < n) : c * w + w ≤ n * w := by
  have : (c + 1) * w ≤ n * w := Nat.mul_le_mul_right _ hc
  rw [Nat.add_mul, one_mul] at this; omega

theorem sr2lvkprb_tab_le {ch st Py Pa Lc : ℕ} (hch : ch < Py) (hst : st < Pa) :
    (ch * Pa + st) * Lc + Lc ≤ Py * Pa * Lc := by
  have h1 : ch * Pa + st < Py * Pa := sr2lvkprb_mul_lt hch hst
  have := Nat.mul_le_mul_right Lc (show ch * Pa + st + 1 ≤ Py * Pa by omega)
  rw [Nat.add_mul, one_mul] at this; exact this

theorem sr2lvkprb_bits_shift {μ : ℕ → ℤ} {B Y n w c : ℕ} (hc : c < n)
    (h : ∀ q < n * w, μ (B + q) = ((Y / 2 ^ q % 2 : ℕ) : ℤ)) :
    ∀ q < w, μ (B + c * w + q) = ((Y / 2 ^ (c * w) / 2 ^ q % 2 : ℕ) : ℤ) := by
  intro q hq
  rw [add_assoc, h _ (sr2lvkprb_mul_lt hc hq), Nat.div_div_eq_div_mul, ← pow_add]

set_option maxHeartbeats 8000000 in
/-- **The group procedure meets** its contract. -/
theorem sr2lvkprb_grp_meets {lim : Limits} {P : Program} {p d iHor iCpy : ℕ}
    (hp : P[p]? = some (sr2lvkprbGrpBody iHor iCpy)) (hpH : P[iHor]? = some sr2lvkdhrBody)
    (hpC : P[iCpy]? = some sr2lvkprbCpyBody) (hd : d < lim.depth)
    {μ : ℕ → ℤ} {LB DB TB yc ac Lc n OUT Yl YX : ℕ} {T : ℕ → ℕ → ℕ → ℤ}
    (hbL : ∀ q < n * yc, μ (LB + q) = ((Yl / 2 ^ q % 2 : ℕ) : ℤ))
    (hbX : ∀ q < n * ac, μ (DB + q) = ((YX / 2 ^ q % 2 : ℕ) : ℤ))
    (htab : ∀ ch < 2 ^ yc, ∀ st < 2 ^ ac, ∀ i < Lc,
      μ (TB + (ch * 2 ^ ac + st) * Lc + i) = T ch st i)
    (hT : ∀ ch st i, 0 ≤ T ch st i ∧ T ch st i ≤ 1)
    (hdL : LB + n * yc ≤ OUT ∨ OUT + n * Lc ≤ LB)
    (hdX : DB + n * ac ≤ OUT ∨ OUT + n * Lc ≤ DB)
    (hdT : TB + 2 ^ yc * 2 ^ ac * Lc ≤ OUT ∨ OUT + n * Lc ≤ TB)
    (hspL : LB + n * yc ≤ lim.space) (hspX : DB + n * ac ≤ lim.space)
    (hspT : TB + 2 ^ yc * 2 ^ ac * Lc ≤ lim.space) (hspO : OUT + n * Lc ≤ lim.space)
    (hnS : n ≤ lim.space) (hPP : 2 ^ yc * 2 ^ ac ≤ lim.space)
    (hwY : (lim.space : ℤ) + 2 * 2 ^ yc ≤ lim.word)
    (hwA : (lim.space : ℤ) + 2 * 2 ^ ac ≤ lim.word) :
    Meets lim P p d [(LB : ℤ), (DB : ℤ), (TB : ℤ), (yc : ℤ), (ac : ℤ), (Lc : ℤ),
      ((2 ^ yc : ℕ) : ℤ), ((2 ^ ac : ℕ) : ℤ), (n : ℤ), (OUT : ℤ)] μ (sr2lvkprbGrpT yc ac Lc n)
      fun res μ' => res = 0 ∧
        (∀ c < n, ∀ i < Lc, μ' (OUT + c * Lc + i) = sr2lvkprbV T Yl YX yc ac c i) ∧
        ∀ a, a < OUT ∨ OUT + n * Lc ≤ a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkprbGrpBody sr2lvkprbGrpT
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have h2y : (1 : ℤ) ≤ 2 ^ yc := one_le_pow₀ (by norm_num)
  have h2a : (1 : ℤ) ≤ 2 ^ ac := one_le_pow₀ (by norm_num)
  let I : ℕ → State → Prop := fun j σ => ∃ (μ' : ℕ → ℤ) (z11 z12 z13 : ℤ),
    σ = ⟨frame [(LB : ℤ), (DB : ℤ), (TB : ℤ), (yc : ℤ), (ac : ℤ), (Lc : ℤ),
      ((2 ^ yc : ℕ) : ℤ), ((2 ^ ac : ℕ) : ℤ), (n : ℤ), (OUT : ℤ), (j : ℤ), z11, z12, z13], μ'⟩ ∧
      (∀ c < j, ∀ i < Lc, μ' (OUT + c * Lc + i) = sr2lvkprbV T Yl YX yc ac c i) ∧
      ∀ a, a < OUT ∨ OUT + j * Lc ≤ a → μ' a = μ a
  have hn : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast hnS
    linarith
  refine Ends.next (n * (33 * yc + 33 * ac + 20 * Lc + 160) + 16)
    (Ends.for I n (33 * yc + 33 * ac + 20 * Lc + 150) ?start ?round ?done ?bound
    hn (by simp only [Expr.cost]; ring_nf; omega)) (by omega)
  case start =>
    refine ⟨μ, 0, 0, 0, ?_, fun c hc => absurd hc (Nat.not_lt_zero _), fun a _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    funext i
    simp only [frame, Function.update_apply]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro j σ hj - ⟨μ', z11, z12, z13, rfl, -⟩
    simp [frame]
  case done =>
    rintro σ - ⟨μ', z11, z12, z13, rfl, hG1, hG2⟩
    refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost])
    exact ⟨by simp, hG1, hG2⟩
  case round =>
    rintro j σ hj - ⟨μ', z11, z12, z13, rfl, hG1, hG2⟩
    have hjL := sr2lvkprb_mul_le (w := Lc) hj
    have hjY := sr2lvkprb_mul_le (w := yc) hj
    have hjA := sr2lvkprb_mul_le (w := ac) hj
    have hnLe : j * Lc ≤ n * Lc := Nat.mul_le_mul_right _ hj.le
    -- the bit rows are untouched
    have hbL' := sr2lvkprb_bits_shift hj fun q hq => (hG2 (LB + q) (by omega)).trans (hbL q hq)
    have hbX' := sr2lvkprb_bits_shift hj fun q hq => (hG2 (DB + q) (by omega)).trans (hbX q hq)
    have hH1 := sr2lvkdhr_meets (lim := lim) (d := d + 1) (μ := μ') hpH (DIG := LB + j * yc)
      (w := yc) (C := 2 ^ yc) (Y := Yl / 2 ^ (j * yc)) Nat.one_le_two_pow hbL' (by omega)
      (by push_cast; linarith)
    obtain ⟨ch, hch⟩ : ∃ x, x = Yl / 2 ^ (j * yc) % 2 ^ yc % 2 ^ yc := ⟨_, rfl⟩
    obtain ⟨st, hst⟩ : ∃ x, x = YX / 2 ^ (j * ac) % 2 ^ ac % 2 ^ ac := ⟨_, rfl⟩
    simp only [← hch] at hH1
    light_call hH1 using sr2lvkdhrT with r1 μ1 ⟨hm1, rfl⟩
    subst μ1
    have hH2 := sr2lvkdhr_meets (lim := lim) (d := d + 1) (μ := μ') hpH (DIG := DB + j * ac)
      (w := ac) (C := 2 ^ ac) (Y := YX / 2 ^ (j * ac)) Nat.one_le_two_pow hbX' (by omega)
      (by push_cast; linarith)
    simp only [← hst] at hH2
    light_call hH2 using sr2lvkdhrT with r2 μ2 ⟨hm2, rfl⟩
    subst μ2
    have hchl : ch < 2 ^ yc := hch ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
    have hstl : st < 2 ^ ac := hst ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
    have htl := sr2lvkprb_tab_le (Lc := Lc) hchl hstl
    have hsrc : ∀ i < Lc, μ' (TB + (ch * 2 ^ ac + st) * Lc + i) = T ch st i := fun i hi =>
      (hG2 _ (by omega)).trans (htab ch hchl st hstl i hi)
    have hCp := sr2lvkprb_cpy_meets (lim := lim) (d := d + 1) (μ := μ') hpC
      (SRC := TB + (ch * 2 ^ ac + st) * Lc) (n := Lc) (DST := OUT + j * Lc) (by omega) (by omega)
      (by omega) (fun i hi => by
        rw [hsrc i hi, abs_of_nonneg (hT ch st i).1]; have := (hT ch st i).2; linarith)
      (by linarith)
    have hPPc : ch * 2 ^ ac + st < 2 ^ yc * 2 ^ ac := sr2lvkprb_mul_lt hchl hstl
    have hLle : (ch * 2 ^ ac + st) * Lc ≤ lim.space := by omega
    have f1 : ((ch : ℕ) : ℤ) * (2 : ℤ) ^ ac + ((st : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show ch * 2 ^ ac + st ≤ lim.space by omega)
    have f2 : (((ch : ℕ) : ℤ) * (2 : ℤ) ^ ac + ((st : ℕ) : ℤ)) * (Lc : ℤ) ≤ lim.space := by
      exact_mod_cast hLle
    have f3 : (j : ℤ) * (Lc : ℤ) ≤ lim.space := by
      exact_mod_cast (show j * Lc ≤ lim.space by omega)
    have g1 : (0 : ℤ) ≤ ((ch : ℕ) : ℤ) * (2 : ℤ) ^ ac := by positivity
    have g2 : (0 : ℤ) ≤ (((ch : ℕ) : ℤ) * (2 : ℤ) ^ ac + ((st : ℕ) : ℤ)) * (Lc : ℤ) := by
      positivity
    have g3 : (0 : ℤ) ≤ (j : ℤ) * (Lc : ℤ) := by positivity
    have f4 : (TB : ℤ) + (((ch : ℕ) : ℤ) * (2 : ℤ) ^ ac + ((st : ℕ) : ℤ)) * (Lc : ℤ) + Lc ≤
        lim.space := by
      exact_mod_cast (show TB + (ch * 2 ^ ac + st) * Lc + Lc ≤ lim.space by omega)
    have f5 : (OUT : ℤ) + (j : ℤ) * (Lc : ℤ) + Lc ≤ lim.space := by
      exact_mod_cast (show OUT + j * Lc + Lc ≤ lim.space by omega)
    light_call hCp using sr2lvkdhrT, sr2lvkprbCpyT with r3 μ3 ⟨-, hc1, hc2⟩
    refine ⟨by simp, μ3, ((ch : ℕ) : ℤ), ((st : ℕ) : ℤ), r3, ?_, fun c hc i hi => ?_,
      fun a ha => ?_⟩
    · simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp only [setLocal]
      push_cast
      rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | rfl
      · have := sr2lvkprb_mul_lt (w := Lc) h hi
        rw [hc2 _ (by omega)]; exact hG1 c h i hi
      · rw [hc1 i hi, hsrc i hi]
        simp only [sr2lvkprbV, hch, hst, Nat.mod_mod]
    · rw [Nat.add_mul, one_mul] at ha
      rw [hc2 a (by omega), hG2 a (by omega)]

/-! ## 3. One repetition: all groups -/

/-- Prefix sums `Σ_{g' < g} w g'`. -/
def sr2lvkprbPre (w : ℕ → ℕ) (g : ℕ) : ℕ := ∑ g' ∈ Finset.range g, w g'

theorem sr2lvkprb_pre_succ (w : ℕ → ℕ) (g : ℕ) :
    sr2lvkprbPre w (g + 1) = sr2lvkprbPre w g + w g := Finset.sum_range_succ _ _

theorem sr2lvkprb_pre_mono (w : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : sr2lvkprbPre w a ≤ sr2lvkprbPre w b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

theorem sr2lvkprb_ld {μ : ℕ → ℤ} {a : ℤ} {b : ℕ} (h : a = (b : ℤ)) {z : ℤ} (hz : μ b = z) :
    μ a.toNat = z := by
  subst h; simpa using hz

/-- The data of a repetition: per group `g`, the projected flag `P` (`0/1`) and copies `kk`
(`n g = P g · kk g` cells), the chunk/string/slot widths `yc, ac, Lc`, the table offset `toff`
and the table `T g ch st i`. -/
structure Sr2lvkprbD where
  P : ℕ → ℕ
  kk : ℕ → ℕ
  yc : ℕ → ℕ
  ac : ℕ → ℕ
  Lc : ℕ → ℕ
  toff : ℕ → ℕ
  T : ℕ → ℕ → ℕ → ℕ → ℤ

namespace Sr2lvkprbD
variable (D : Sr2lvkprbD)
/-- Cells of group `g`. -/
def ncl (g : ℕ) : ℕ := D.P g * D.kk g
/-- Slot, chunk-bit and string-bit prefixes. -/
def p0 (g : ℕ) : ℕ := sr2lvkprbPre (fun g => D.ncl g * D.Lc g) g
def p2 (g : ℕ) : ℕ := sr2lvkprbPre (fun g => D.ncl g * D.yc g) g
def p3 (g : ℕ) : ℕ := sr2lvkprbPre (fun g => D.ncl g * D.ac g) g
end Sr2lvkprbD

/-- The descriptor and param cells the repetition reads (`PB + 32 + 16 g + (7, 8, 10, 11)` =
`kk, p0, p2, p3`; `CD + 8 g + (0 … 6)` = `P, yc, ac, Lc, 2^yc, 2^ac, toff`). -/
structure Sr2lvkprbAt (μ : ℕ → ℤ) (PB CD nb : ℕ) (D : Sr2lvkprbD) : Prop where
  kk : ∀ g < nb, μ (PB + (39 + g * 16)) = (D.kk g : ℤ)
  p0 : ∀ g < nb, μ (PB + (40 + g * 16)) = (D.p0 g : ℤ)
  p2 : ∀ g < nb, μ (PB + (42 + g * 16)) = (D.p2 g : ℤ)
  p3 : ∀ g < nb, μ (PB + (43 + g * 16)) = (D.p3 g : ℤ)
  P : ∀ g < nb, μ (CD + (0 + g * 8)) = (D.P g : ℤ)
  yc : ∀ g < nb, μ (CD + (1 + g * 8)) = (D.yc g : ℤ)
  ac : ∀ g < nb, μ (CD + (2 + g * 8)) = (D.ac g : ℤ)
  Lc : ∀ g < nb, μ (CD + (3 + g * 8)) = (D.Lc g : ℤ)
  py : ∀ g < nb, μ (CD + (4 + g * 8)) = ((2 ^ D.yc g : ℕ) : ℤ)
  pa : ∀ g < nb, μ (CD + (5 + g * 8)) = ((2 ^ D.ac g : ℕ) : ℤ)
  toff : ∀ g < nb, μ (CD + (6 + g * 8)) = (D.toff g : ℤ)
  tab : ∀ g < nb, ∀ ch < 2 ^ D.yc g, ∀ st < 2 ^ D.ac g, ∀ i < D.Lc g,
    μ (CD + D.toff g + (ch * 2 ^ D.ac g + st) * D.Lc g + i) = D.T g ch st i

/-- The loop body. Locals: `0 PB, 1 CD, 2 LB, 3 DB, 4 OUT, 5 g, 6 n, 7 yc, 8 ac, 9 Lc, 10 2^yc,
11 2^ac, 12 TB, 13 p0, 14 p2, 15 p3, 16 junk`. -/
def sr2lvkprbRepRound (iGrp : ℕ) : Stmt :=
  .set 6 (.load (v 1 +' k 0 +' v 5 *' k 8) *' .load (v 0 +' k 39 +' v 5 *' k 16)) ;;
  (.set 7 (.load (v 1 +' k 1 +' v 5 *' k 8)) ;;
  (.set 8 (.load (v 1 +' k 2 +' v 5 *' k 8)) ;;
  (.set 9 (.load (v 1 +' k 3 +' v 5 *' k 8)) ;;
  (.set 10 (.load (v 1 +' k 4 +' v 5 *' k 8)) ;;
  (.set 11 (.load (v 1 +' k 5 +' v 5 *' k 8)) ;;
  (.set 12 (v 1 +' .load (v 1 +' k 6 +' v 5 *' k 8)) ;;
  (.set 13 (.load (v 0 +' k 40 +' v 5 *' k 16)) ;;
  (.set 14 (.load (v 0 +' k 42 +' v 5 *' k 16)) ;;
  (.set 15 (.load (v 0 +' k 43 +' v 5 *' k 16)) ;;
  .call iGrp [v 2 +' v 14, v 3 +' v 15, v 12, v 7, v 8, v 9, v 10, v 11, v 6, v 4 +' v 13] 16)))))))))

/-- The repetition procedure (`nb` groups). -/
def sr2lvkprbRepBody (nb iGrp : ℕ) : Stmt :=
  Stmt.for 5 (k nb) (sr2lvkprbRepRound iGrp) ;; .set 0 (k 0)

/-- Time of the repetition procedure (uniform bounds `Ym, Am, Lm, Km` on the group sizes). -/
def sr2lvkprbRepT (nb Ym Am Lm Km : ℕ) : ℕ := nb * (sr2lvkprbGrpT Ym Am Lm Km + 200) + 10

theorem sr2lvkprb_grpT_mono {y a l n y' a' l' n' : ℕ} (hy : y ≤ y') (ha : a ≤ a') (hl : l ≤ l')
    (hn : n ≤ n') : sr2lvkprbGrpT y a l n ≤ sr2lvkprbGrpT y' a' l' n' := by
  unfold sr2lvkprbGrpT
  have := Nat.mul_le_mul hn (show 33 * y + 33 * a + 20 * l + 160 ≤ 33 * y' + 33 * a' + 20 * l' + 160
    by omega)
  omega

set_option maxHeartbeats 16000000 in
/-- **The repetition procedure meets** its contract. -/
theorem sr2lvkprb_rep_meets {lim : Limits} {P : Program} {p d nb iGrp iHor iCpy : ℕ}
    (hp : P[p]? = some (sr2lvkprbRepBody nb iGrp))
    (hpG : P[iGrp]? = some (sr2lvkprbGrpBody iHor iCpy)) (hpH : P[iHor]? = some sr2lvkdhrBody)
    (hpC : P[iCpy]? = some sr2lvkprbCpyBody) (hd : d + 1 < lim.depth)
    {μ : ℕ → ℤ} {PB CD CDL LB DB OUT Yl YX Ym Am Lm Km : ℕ} {D : Sr2lvkprbD}
    (hat : Sr2lvkprbAt μ PB CD nb D)
    (hbL : ∀ q < D.p2 nb, μ (LB + q) = ((Yl / 2 ^ q % 2 : ℕ) : ℤ))
    (hbX : ∀ q < D.p3 nb, μ (DB + q) = ((YX / 2 ^ q % 2 : ℕ) : ℤ))
    (hT : ∀ g ch st i, 0 ≤ D.T g ch st i ∧ D.T g ch st i ≤ 1)
    (hbd : ∀ g < nb, D.yc g ≤ Ym ∧ D.ac g ≤ Am ∧ D.Lc g ≤ Lm ∧ D.ncl g ≤ Km)
    (htsz : ∀ g < nb, D.toff g + 2 ^ D.yc g * 2 ^ D.ac g * D.Lc g ≤ CDL) (hCD8 : 8 * nb ≤ CDL)
    (hdL : LB + D.p2 nb ≤ OUT ∨ OUT + D.p0 nb ≤ LB)
    (hdX : DB + D.p3 nb ≤ OUT ∨ OUT + D.p0 nb ≤ DB)
    (hdC : CD + CDL ≤ OUT ∨ OUT + D.p0 nb ≤ CD)
    (hdP : PB + (32 + 16 * nb) ≤ OUT ∨ OUT + D.p0 nb ≤ PB)
    (hspL : LB + D.p2 nb ≤ lim.space) (hspX : DB + D.p3 nb ≤ lim.space)
    (hspC : CD + CDL ≤ lim.space) (hspP : PB + (32 + 16 * nb) ≤ lim.space)
    (hspO : OUT + D.p0 nb ≤ lim.space) (hKm : Km ≤ lim.space)
    (hPP : 2 ^ Ym * 2 ^ Am ≤ lim.space)
    (hwY : (lim.space : ℤ) + 2 * 2 ^ Ym ≤ lim.word)
    (hwA : (lim.space : ℤ) + 2 * 2 ^ Am ≤ lim.word) :
    Meets lim P p d [(PB : ℤ), (CD : ℤ), (LB : ℤ), (DB : ℤ), (OUT : ℤ)] μ
      (sr2lvkprbRepT nb Ym Am Lm Km)
      fun res μ' => res = 0 ∧
        (∀ g < nb, ∀ c < D.ncl g, ∀ i < D.Lc g, μ' (OUT + D.p0 g + c * D.Lc g + i) =
          sr2lvkprbV (D.T g) (Yl / 2 ^ D.p2 g) (YX / 2 ^ D.p3 g) (D.yc g) (D.ac g) c i) ∧
        ∀ a, a < OUT ∨ OUT + D.p0 nb ≤ a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkprbRepBody sr2lvkprbRepT
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hnbS : nb ≤ lim.space := by omega
  have h2Ym : (1 : ℤ) ≤ 2 ^ Ym := one_le_pow₀ (by norm_num)
  have hsw : (lim.space : ℤ) ≤ lim.word := by linarith
  let I : ℕ → State → Prop := fun j σ => ∃ (μ' : ℕ → ℤ) (z6 z7 z8 z9 z10 z11 z12 z13 z14 z15
      z16 : ℤ),
    σ = ⟨frame [(PB : ℤ), (CD : ℤ), (LB : ℤ), (DB : ℤ), (OUT : ℤ), (j : ℤ), z6, z7, z8, z9, z10,
      z11, z12, z13, z14, z15, z16], μ'⟩ ∧
      (∀ g < j, ∀ c < D.ncl g, ∀ i < D.Lc g, μ' (OUT + D.p0 g + c * D.Lc g + i) =
        sr2lvkprbV (D.T g) (Yl / 2 ^ D.p2 g) (YX / 2 ^ D.p3 g) (D.yc g) (D.ac g) c i) ∧
      ∀ a, a < OUT ∨ OUT + D.p0 j ≤ a → μ' a = μ a
  refine Ends.next (nb * (sr2lvkprbGrpT Ym Am Lm Km + 200) + 6)
    (Ends.for I nb (sr2lvkprbGrpT Ym Am Lm Km + 190) ?start ?round ?done ?bound
    (by have : (1 : ℤ) ≤ 2 ^ Ym := one_le_pow₀ (by norm_num)
        have : (nb : ℤ) ≤ lim.space := by exact_mod_cast hnbS
        linarith) (by simp only [Expr.cost]; ring_nf; omega)) (by omega)
  case start =>
    refine ⟨μ, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ?_, fun g hg => absurd hg (Nat.not_lt_zero _),
      fun a _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    funext i
    simp only [frame, Function.update_apply]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro j σ hj - ⟨μ', z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, rfl, -⟩
    have : (nb : ℤ) ≤ lim.space := by exact_mod_cast hnbS
    simp; linarith
  case done =>
    rintro σ - ⟨μ', z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, rfl, hG1, hG2⟩
    refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost])
    exact ⟨by simp, hG1, hG2⟩
  case round =>
    rintro j σ hj - ⟨μ', z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, rfl, hG1, hG2⟩
    obtain ⟨hyj, haj, hLj, hnj⟩ := hbd j hj
    have e0 := sr2lvkprb_pre_succ (fun g => D.ncl g * D.Lc g) j
    have e2 := sr2lvkprb_pre_succ (fun g => D.ncl g * D.yc g) j
    have e3 := sr2lvkprb_pre_succ (fun g => D.ncl g * D.ac g) j
    have m0 := sr2lvkprb_pre_mono (fun g => D.ncl g * D.Lc g) (show j + 1 ≤ nb by omega)
    have m2 := sr2lvkprb_pre_mono (fun g => D.ncl g * D.yc g) (show j + 1 ≤ nb by omega)
    have m3 := sr2lvkprb_pre_mono (fun g => D.ncl g * D.ac g) (show j + 1 ≤ nb by omega)
    change D.p0 (j + 1) = D.p0 j + D.ncl j * D.Lc j at e0
    change D.p2 (j + 1) = D.p2 j + D.ncl j * D.yc j at e2
    change D.p3 (j + 1) = D.p3 j + D.ncl j * D.ac j at e3
    change D.p0 (j + 1) ≤ D.p0 nb at m0
    change D.p2 (j + 1) ≤ D.p2 nb at m2
    change D.p3 (j + 1) ≤ D.p3 nb at m3
    have hout : ∀ a, (a < OUT ∨ OUT + D.p0 nb ≤ a) → μ' a = μ a := fun a ha =>
      hG2 a (by have := sr2lvkprb_pre_mono (fun g => D.ncl g * D.Lc g) hj.le; change D.p0 j ≤ D.p0 nb at this; omega)
    have h16 : j * 16 + 16 ≤ 16 * nb := by have := sr2lvkprb_mul_le (w := 16) hj; omega
    have h8 : j * 8 + 8 ≤ 8 * nb := by have := sr2lvkprb_mul_le (w := 8) hj; omega
    have lP := sr2lvkprb_ld (μ := μ') (a := (CD : ℤ) + (j : ℤ) * 8) (b := CD + (0 + j * 8))
      (by push_cast; ring) ((hout _ (by omega)).trans (hat.P j hj))
    have lK := sr2lvkprb_ld (μ := μ') (a := (PB : ℤ) + 39 + (j : ℤ) * 16) (b := PB + (39 + j * 16))
      (by push_cast; ring) ((hout _ (by omega)).trans (hat.kk j hj))
    have ly := sr2lvkprb_ld (μ := μ') (a := (CD : ℤ) + 1 + (j : ℤ) * 8) (b := CD + (1 + j * 8))
      (by push_cast; ring) ((hout _ (by omega)).trans (hat.yc j hj))
    have la := sr2lvkprb_ld (μ := μ') (a := (CD : ℤ) + 2 + (j : ℤ) * 8) (b := CD + (2 + j * 8))
      (by push_cast; ring) ((hout _ (by omega)).trans (hat.ac j hj))
    have lL := sr2lvkprb_ld (μ := μ') (a := (CD : ℤ) + 3 + (j : ℤ) * 8) (b := CD + (3 + j * 8))
      (by push_cast; ring) ((hout _ (by omega)).trans (hat.Lc j hj))
    have lpy := sr2lvkprb_ld (μ := μ') (a := (CD : ℤ) + 4 + (j : ℤ) * 8) (b := CD + (4 + j * 8))
      (by push_cast; ring) ((hout _ (by omega)).trans (hat.py j hj))
    have lpa := sr2lvkprb_ld (μ := μ') (a := (CD : ℤ) + 5 + (j : ℤ) * 8) (b := CD + (5 + j * 8))
      (by push_cast; ring) ((hout _ (by omega)).trans (hat.pa j hj))
    have lto := sr2lvkprb_ld (μ := μ') (a := (CD : ℤ) + 6 + (j : ℤ) * 8) (b := CD + (6 + j * 8))
      (by push_cast; ring) ((hout _ (by omega)).trans (hat.toff j hj))
    have l0 := sr2lvkprb_ld (μ := μ') (a := (PB : ℤ) + 40 + (j : ℤ) * 16) (b := PB + (40 + j * 16))
      (by push_cast; ring) ((hout _ (by omega)).trans (hat.p0 j hj))
    have l2 := sr2lvkprb_ld (μ := μ') (a := (PB : ℤ) + 42 + (j : ℤ) * 16) (b := PB + (42 + j * 16))
      (by push_cast; ring) ((hout _ (by omega)).trans (hat.p2 j hj))
    have l3 := sr2lvkprb_ld (μ := μ') (a := (PB : ℤ) + 43 + (j : ℤ) * 16) (b := PB + (43 + j * 16))
      (by push_cast; ring) ((hout _ (by omega)).trans (hat.p3 j hj))
    have hjz : (j : ℤ) < nb := by exact_mod_cast hj
    have hnz : ((D.ncl j : ℕ) : ℤ) = (D.P j : ℤ) * (D.kk j : ℤ) := by
      simp only [Sr2lvkprbD.ncl]; push_cast; ring
    have hnb : (D.P j : ℤ) * (D.kk j : ℤ) ≤ lim.space := by
      rw [← hnz]; exact_mod_cast (show D.ncl j ≤ lim.space by omega)
    have hnb0 : (0 : ℤ) ≤ (D.P j : ℤ) * (D.kk j : ℤ) := by positivity
    light_set ((D.ncl j : ℕ) : ℤ) using lP, lK, hnz, hnb, hnb0
    light_set (D.yc j : ℤ) using ly
    light_set (D.ac j : ℤ) using la
    light_set (D.Lc j : ℤ) using lL
    light_set ((2 ^ D.yc j : ℕ) : ℤ) using lpy
    light_set ((2 ^ D.ac j : ℕ) : ℤ) using lpa
    have hto : (CD : ℤ) + (D.toff j : ℤ) ≤ lim.space := by
      have := htsz j hj
      exact_mod_cast (show CD + D.toff j ≤ lim.space by omega)
    light_set ((CD + D.toff j : ℕ) : ℤ) using lto, hto
    light_set (D.p0 j : ℤ) using l0
    light_set (D.p2 j : ℤ) using l2
    light_set (D.p3 j : ℤ) using l3
    -- the group call
    have hPy : 2 ^ D.yc j ≤ 2 ^ Ym := Nat.pow_le_pow_right (by norm_num) hyj
    have hPa : 2 ^ D.ac j ≤ 2 ^ Am := Nat.pow_le_pow_right (by norm_num) haj
    have hPPj : 2 ^ D.yc j * 2 ^ D.ac j ≤ lim.space := (Nat.mul_le_mul hPy hPa).trans hPP
    have hPyz : ((2 ^ D.yc j : ℕ) : ℤ) ≤ ((2 ^ Ym : ℕ) : ℤ) := by exact_mod_cast hPy
    have hPaz : ((2 ^ D.ac j : ℕ) : ℤ) ≤ ((2 ^ Am : ℕ) : ℤ) := by exact_mod_cast hPa
    push_cast at hPyz hPaz
    have htj := htsz j hj
    have hGr := sr2lvkprb_grp_meets (lim := lim) (d := d + 1) (μ := μ') hpG hpH hpC (by omega)
      (LB := LB + D.p2 j) (DB := DB + D.p3 j) (TB := CD + D.toff j) (yc := D.yc j) (ac := D.ac j)
      (Lc := D.Lc j) (n := D.ncl j) (OUT := OUT + D.p0 j) (Yl := Yl / 2 ^ D.p2 j)
      (YX := YX / 2 ^ D.p3 j) (T := D.T j)
      (fun q hq => by
        rw [hout _ (by omega), add_assoc, hbL _ (by omega), Nat.div_div_eq_div_mul, ← pow_add])
      (fun q hq => by
        rw [hout _ (by omega), add_assoc, hbX _ (by omega), Nat.div_div_eq_div_mul, ← pow_add])
      (fun ch hch st hst i hi => by
        have := sr2lvkprb_tab_le (Lc := D.Lc j) hch hst
        rw [hout _ (by omega)]; exact hat.tab j hj ch hch st hst i hi)
      (hT j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hPPj (by push_cast; linarith) (by push_cast; linarith)
    have hgT := sr2lvkprb_grpT_mono hyj haj hLj hnj
    light_call hGr using hgT with r1 μ1 ⟨-, hc1, hc2⟩
    refine ⟨by simp, μ1, ((D.ncl j : ℕ) : ℤ), (D.yc j : ℤ), (D.ac j : ℤ), (D.Lc j : ℤ),
      ((2 ^ D.yc j : ℕ) : ℤ), ((2 ^ D.ac j : ℕ) : ℤ), ((CD + D.toff j : ℕ) : ℤ), (D.p0 j : ℤ),
      (D.p2 j : ℤ), (D.p3 j : ℤ), r1, ?_, fun g hg c hc i hi => ?_, fun a ha => ?_⟩
    · simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp only [setLocal]
      push_cast
      rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hg with h | rfl
      · have h1 := sr2lvkprb_mul_lt (w := D.Lc g) hc hi
        have h2 := sr2lvkprb_pre_succ (fun g => D.ncl g * D.Lc g) g
        have h3 := sr2lvkprb_pre_mono (fun g => D.ncl g * D.Lc g) (show g + 1 ≤ j by omega)
        change D.p0 (g + 1) = D.p0 g + D.ncl g * D.Lc g at h2
        change D.p0 (g + 1) ≤ D.p0 j at h3
        rw [hc2 _ (by omega)]; exact hG1 g h c hc i hi
      · exact hc1 c hc i hi
    · rw [hc2 a (by omega), hG2 a (by omega)]

theorem Sr2lvkprbAt.congr {μ μ' : ℕ → ℤ} {PB CD nb CDL : ℕ} {D : Sr2lvkprbD}
    (h : Sr2lvkprbAt μ PB CD nb D)
    (htsz : ∀ g < nb, D.toff g + 2 ^ D.yc g * 2 ^ D.ac g * D.Lc g ≤ CDL) (hCD8 : 8 * nb ≤ CDL)
    (hk : ∀ a, (PB ≤ a ∧ a < PB + (32 + 16 * nb)) ∨ (CD ≤ a ∧ a < CD + CDL) → μ' a = μ a) :
    Sr2lvkprbAt μ' PB CD nb D := by
  have h16 : ∀ g < nb, g * 16 + 16 ≤ 16 * nb := fun g hg => by
    have := sr2lvkprb_mul_le (w := 16) hg; omega
  have h8 : ∀ g < nb, g * 8 + 8 ≤ 8 * nb := fun g hg => by
    have := sr2lvkprb_mul_le (w := 8) hg; omega
  refine ⟨fun g hg => ?_, fun g hg => ?_, fun g hg => ?_, fun g hg => ?_, fun g hg => ?_,
    fun g hg => ?_, fun g hg => ?_, fun g hg => ?_, fun g hg => ?_, fun g hg => ?_,
    fun g hg => ?_, fun g hg ch hch st hst i hi => ?_⟩
  all_goals first
    | (have := h16 g hg; rw [hk _ (by omega)])
    | (have := h8 g hg; rw [hk _ (by omega)])
    | skip
  · exact h.kk g hg
  · exact h.p0 g hg
  · exact h.p2 g hg
  · exact h.p3 g hg
  · exact h.P g hg
  · exact h.yc g hg
  · exact h.ac g hg
  · exact h.Lc g hg
  · exact h.py g hg
  · exact h.pa g hg
  · exact h.toff g hg
  · have := sr2lvkprb_tab_le (Lc := D.Lc g) hch hst
    have := htsz g hg
    rw [hk _ (by omega)]; exact h.tab g hg ch hch st hst i hi

/-- A cell slot lies below the repetition width. -/
theorem sr2lvkprb_cell_lt (D : Sr2lvkprbD) {nb g c i : ℕ} (hg : g < nb) (hc : c < D.ncl g)
    (hi : i < D.Lc g) : D.p0 g + c * D.Lc g + i < D.p0 nb := by
  have h1 := sr2lvkprb_mul_lt (w := D.Lc g) hc hi
  have h2 := sr2lvkprb_pre_succ (fun g => D.ncl g * D.Lc g) g
  have h3 := sr2lvkprb_pre_mono (fun g => D.ncl g * D.Lc g) (show g + 1 ≤ nb by omega)
  change D.p0 (g + 1) = D.p0 g + D.ncl g * D.Lc g at h2
  change D.p0 (g + 1) ≤ D.p0 nb at h3
  omega

/-! ## 4. One tag: all repetitions -/

/-- The loop body. Locals: `0 PB, 1 CD, 2 LB, 3 DB, 4 OUT, 5 s, 6 t, 7 RW0, 8 RW2, 9 RW3,
10 nKr, 11 NFd + NOd, 12 junk`. -/
def sr2lvkprbTagRound (iRep : ℕ) : Stmt :=
  .call iRep [v 0, v 1, v 2 +' v 10 +' v 5 *' v 8, v 3 +' v 11 +' v 5 *' v 9, v 4 +' v 5 *' v 7] 12

/-- The tag procedure: args `[PB, CD, LB, DB, OUT]`, header `PB + (5, 7, 11, 12, 18, 20, 21) =
NFd, NOd, nKr, t, RW0, RW2, RW3`. -/
def sr2lvkprbTagBody (iRep : ℕ) : Stmt :=
  .set 6 (.load (v 0 +' k 12)) ;;
  (.set 7 (.load (v 0 +' k 18)) ;;
  (.set 8 (.load (v 0 +' k 20)) ;;
  (.set 9 (.load (v 0 +' k 21)) ;;
  (.set 10 (.load (v 0 +' k 11)) ;;
  (.set 11 (.load (v 0 +' k 5) +' .load (v 0 +' k 7)) ;;
  (Stmt.for 5 (v 6) (sr2lvkprbTagRound iRep) ;; .set 0 (k 0)))))))

/-- Time of the tag procedure. -/
def sr2lvkprbTagT (t nb Ym Am Lm Km : ℕ) : ℕ := t * (sr2lvkprbRepT nb Ym Am Lm Km + 40) + 60

set_option maxHeartbeats 16000000 in
/-- **The tag procedure meets** its contract: cell `(s, g, c)` of the tag gets the table row of
its chunk (bits of `l` from `nKr + s·RW2 + p2 g + c·yc`) and string (bits of `X` from
`NFd + NOd + s·RW3 + p3 g + c·ac`) at `OUT + s·RW0 + p0 g + c·Lc`. -/
theorem sr2lvkprb_tag_meets {lim : Limits} {P : Program} {p d nb iRep iGrp iHor iCpy : ℕ}
    (hp : P[p]? = some (sr2lvkprbTagBody iRep)) (hpR : P[iRep]? = some (sr2lvkprbRepBody nb iGrp))
    (hpG : P[iGrp]? = some (sr2lvkprbGrpBody iHor iCpy)) (hpH : P[iHor]? = some sr2lvkdhrBody)
    (hpC : P[iCpy]? = some sr2lvkprbCpyBody) (hd : d + 2 < lim.depth)
    {μ : ℕ → ℤ} {PB CD CDL LB DB OUT l X t nKr NFd NOd Ym Am Lm Km : ℕ} {D : Sr2lvkprbD}
    (hat : Sr2lvkprbAt μ PB CD nb D)
    (h5 : μ (PB + 5) = (NFd : ℤ)) (h7 : μ (PB + 7) = (NOd : ℤ)) (h11 : μ (PB + 11) = (nKr : ℤ))
    (h12 : μ (PB + 12) = (t : ℤ)) (h18 : μ (PB + 18) = (D.p0 nb : ℤ))
    (h20 : μ (PB + 20) = (D.p2 nb : ℤ)) (h21 : μ (PB + 21) = (D.p3 nb : ℤ))
    (hbL : ∀ q < nKr + t * D.p2 nb, μ (LB + q) = ((l / 2 ^ q % 2 : ℕ) : ℤ))
    (hbX : ∀ q < NFd + NOd + t * D.p3 nb, μ (DB + q) = ((X / 2 ^ q % 2 : ℕ) : ℤ))
    (hT : ∀ g ch st i, 0 ≤ D.T g ch st i ∧ D.T g ch st i ≤ 1)
    (hbd : ∀ g < nb, D.yc g ≤ Ym ∧ D.ac g ≤ Am ∧ D.Lc g ≤ Lm ∧ D.ncl g ≤ Km)
    (htsz : ∀ g < nb, D.toff g + 2 ^ D.yc g * 2 ^ D.ac g * D.Lc g ≤ CDL) (hCD8 : 8 * nb ≤ CDL)
    (hdL : LB + (nKr + t * D.p2 nb) ≤ OUT ∨ OUT + t * D.p0 nb ≤ LB)
    (hdX : DB + (NFd + NOd + t * D.p3 nb) ≤ OUT ∨ OUT + t * D.p0 nb ≤ DB)
    (hdC : CD + CDL ≤ OUT ∨ OUT + t * D.p0 nb ≤ CD)
    (hdP : PB + (32 + 16 * nb) ≤ OUT ∨ OUT + t * D.p0 nb ≤ PB)
    (hspL : LB + (nKr + t * D.p2 nb) ≤ lim.space)
    (hspX : DB + (NFd + NOd + t * D.p3 nb) ≤ lim.space)
    (hspC : CD + CDL ≤ lim.space) (hspP : PB + (32 + 16 * nb) ≤ lim.space)
    (hspO : OUT + t * D.p0 nb ≤ lim.space) (hKm : Km ≤ lim.space) (ht : t ≤ lim.space)
    (hR0 : D.p0 nb ≤ lim.space) (hR2 : D.p2 nb ≤ lim.space) (hR3 : D.p3 nb ≤ lim.space)
    (hPP : 2 ^ Ym * 2 ^ Am ≤ lim.space)
    (hwY : (lim.space : ℤ) + 2 * 2 ^ Ym ≤ lim.word)
    (hwA : (lim.space : ℤ) + 2 * 2 ^ Am ≤ lim.word) :
    Meets lim P p d [(PB : ℤ), (CD : ℤ), (LB : ℤ), (DB : ℤ), (OUT : ℤ)] μ
      (sr2lvkprbTagT t nb Ym Am Lm Km)
      fun res μ' => res = 0 ∧
        (∀ s < t, ∀ g < nb, ∀ c < D.ncl g, ∀ i < D.Lc g,
          μ' (OUT + s * D.p0 nb + D.p0 g + c * D.Lc g + i) =
            sr2lvkprbV (D.T g) (l / 2 ^ (nKr + s * D.p2 nb) / 2 ^ D.p2 g)
              (X / 2 ^ (NFd + NOd + s * D.p3 nb) / 2 ^ D.p3 g) (D.yc g) (D.ac g) c i) ∧
        ∀ a, a < OUT ∨ OUT + t * D.p0 nb ≤ a → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkprbTagBody sr2lvkprbTagT
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have h2Ym : (1 : ℤ) ≤ 2 ^ Ym := one_le_pow₀ (by norm_num)
  have hsw : (lim.space : ℤ) ≤ lim.word := by linarith
  have l12 := sr2lvkprb_ld (μ := μ) (a := (PB : ℤ) + 12) (b := PB + 12) (by push_cast; ring) h12
  have l18 := sr2lvkprb_ld (μ := μ) (a := (PB : ℤ) + 18) (b := PB + 18) (by push_cast; ring) h18
  have l20 := sr2lvkprb_ld (μ := μ) (a := (PB : ℤ) + 20) (b := PB + 20) (by push_cast; ring) h20
  have l21 := sr2lvkprb_ld (μ := μ) (a := (PB : ℤ) + 21) (b := PB + 21) (by push_cast; ring) h21
  have l11 := sr2lvkprb_ld (μ := μ) (a := (PB : ℤ) + 11) (b := PB + 11) (by push_cast; ring) h11
  have l5 := sr2lvkprb_ld (μ := μ) (a := (PB : ℤ) + 5) (b := PB + 5) (by push_cast; ring) h5
  have l7 := sr2lvkprb_ld (μ := μ) (a := (PB : ℤ) + 7) (b := PB + 7) (by push_cast; ring) h7
  have hspPz : ((PB + (32 + 16 * nb) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspP
  push_cast at hspPz
  light_set (t : ℤ) using l12
  light_set (D.p0 nb : ℤ) using l18
  light_set (D.p2 nb : ℤ) using l20
  light_set (D.p3 nb : ℤ) using l21
  light_set (nKr : ℤ) using l11
  light_set ((NFd : ℤ) + NOd) using l5, l7
  let I : ℕ → State → Prop := fun j σ => ∃ (μ' : ℕ → ℤ) (z12 : ℤ),
    σ = ⟨frame [(PB : ℤ), (CD : ℤ), (LB : ℤ), (DB : ℤ), (OUT : ℤ), (j : ℤ), (t : ℤ),
      (D.p0 nb : ℤ), (D.p2 nb : ℤ), (D.p3 nb : ℤ), (nKr : ℤ), (NFd : ℤ) + NOd, z12], μ'⟩ ∧
      (∀ s < j, ∀ g < nb, ∀ c < D.ncl g, ∀ i < D.Lc g,
        μ' (OUT + s * D.p0 nb + D.p0 g + c * D.Lc g + i) =
          sr2lvkprbV (D.T g) (l / 2 ^ (nKr + s * D.p2 nb) / 2 ^ D.p2 g)
            (X / 2 ^ (NFd + NOd + s * D.p3 nb) / 2 ^ D.p3 g) (D.yc g) (D.ac g) c i) ∧
      ∀ a, a < OUT ∨ OUT + j * D.p0 nb ≤ a → μ' a = μ a
  refine Ends.next (t * (sr2lvkprbRepT nb Ym Am Lm Km + 40) + 6)
    (Ends.for I t (sr2lvkprbRepT nb Ym Am Lm Km + 30) ?start ?round ?done ?bound
    (by push_cast; linarith) (by simp only [Expr.cost]; ring_nf; omega))
    (by simp only [Expr.cost]; omega)
  case start =>
    refine ⟨μ, 0, ?_, fun s hs => absurd hs (Nat.not_lt_zero _), fun a _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    funext i
    simp only [frame, Function.update_apply, setLocal]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro j σ hj - ⟨μ', z12, rfl, -⟩
    simp [frame]
  case done =>
    rintro σ - ⟨μ', z12, rfl, hG1, hG2⟩
    refine Ends.setLast ?_ (by simp; linarith) (by simp [Expr.cost])
    exact ⟨by simp, hG1, hG2⟩
  case round =>
    rintro j σ hj - ⟨μ', z12, rfl, hG1, hG2⟩
    have hj0 := sr2lvkprb_mul_le (w := D.p0 nb) hj
    have hj2 := sr2lvkprb_mul_le (w := D.p2 nb) hj
    have hj3 := sr2lvkprb_mul_le (w := D.p3 nb) hj
    have hout : ∀ a, (a < OUT ∨ OUT + t * D.p0 nb ≤ a) → μ' a = μ a := fun a ha =>
      hG2 a (by omega)
    have hat' := hat.congr htsz hCD8 fun a ha => hout a (by omega)
    have hRp := sr2lvkprb_rep_meets (lim := lim) (d := d + 1) (μ := μ') hpR hpG hpH hpC
      (by omega) (CDL := CDL) (LB := LB + nKr + j * D.p2 nb) (DB := DB + (NFd + NOd) + j * D.p3 nb)
      (OUT := OUT + j * D.p0 nb) (Yl := l / 2 ^ (nKr + j * D.p2 nb))
      (YX := X / 2 ^ (NFd + NOd + j * D.p3 nb)) (Ym := Ym) (Am := Am) (Lm := Lm) (Km := Km) hat'
      (fun q hq => by
        rw [hout _ (by omega), show LB + nKr + j * D.p2 nb + q = LB + (nKr + j * D.p2 nb + q) by
          omega, hbL _ (by omega), Nat.div_div_eq_div_mul, ← pow_add, add_assoc])
      (fun q hq => by
        rw [hout _ (by omega), show DB + (NFd + NOd) + j * D.p3 nb + q =
          DB + (NFd + NOd + j * D.p3 nb + q) by omega, hbX _ (by omega), Nat.div_div_eq_div_mul,
          ← pow_add, add_assoc])
      hT hbd htsz hCD8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hspC hspP
      (by omega) hKm hPP hwY hwA
    have f1 : (j : ℤ) * (D.p2 nb : ℤ) ≤ lim.space := by exact_mod_cast (show j * D.p2 nb ≤ lim.space by omega)
    have f2 : (j : ℤ) * (D.p3 nb : ℤ) ≤ lim.space := by exact_mod_cast (show j * D.p3 nb ≤ lim.space by omega)
    have f3 : (j : ℤ) * (D.p0 nb : ℤ) ≤ lim.space := by exact_mod_cast (show j * D.p0 nb ≤ lim.space by omega)
    have f4 : (LB : ℤ) + nKr + (j : ℤ) * (D.p2 nb : ℤ) ≤ lim.space := by
      exact_mod_cast (show LB + nKr + j * D.p2 nb ≤ lim.space by omega)
    have f5 : (DB : ℤ) + ((NFd : ℤ) + NOd) + (j : ℤ) * (D.p3 nb : ℤ) ≤ lim.space := by
      exact_mod_cast (show DB + (NFd + NOd) + j * D.p3 nb ≤ lim.space by omega)
    have f6 : (OUT : ℤ) + (j : ℤ) * (D.p0 nb : ℤ) ≤ lim.space := by
      exact_mod_cast (show OUT + j * D.p0 nb ≤ lim.space by omega)
    have g1 : (0 : ℤ) ≤ (j : ℤ) * (D.p2 nb : ℤ) := by positivity
    have g2 : (0 : ℤ) ≤ (j : ℤ) * (D.p3 nb : ℤ) := by positivity
    have g3 : (0 : ℤ) ≤ (j : ℤ) * (D.p0 nb : ℤ) := by positivity
    light_call hRp using sr2lvkprbRepT with r1 μ1 ⟨-, hc1, hc2⟩
    refine ⟨by simp, μ1, r1, ?_, fun s hs g hg c hc i hi => ?_, fun a ha => ?_⟩
    · simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      simp only [setLocal]
      push_cast
      rfl
    · have hcl := sr2lvkprb_cell_lt D hg hc hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
      · have := sr2lvkprb_mul_le (w := D.p0 nb) h
        rw [hc2 _ (by omega)]; exact hG1 s h g hg c hc i hi
      · exact hc1 g hg c hc i hi
    · rw [Nat.add_mul, one_mul] at ha
      rw [hc2 a (by omega), hG2 a (by omega)]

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
# Projected visible kind RAM: the cell layout of one tag row (`ModSr2LayVisKindProjRamCellsMath`)

Prefix `sr2lvkprh`. Pure arithmetic on the cell layout `Sr2lvkprbD` of the tag procedure
(ModSr2LayVisKindProjRamCells): the slot `s·W + p0 g + c·Lc g + i` (`W = p0 nb`, `s < t`,
`g < nb`, `c < n g`, `i < Lc g`) of a cell is unique (`sr2lvkprh_inj`), and every slot below
`t·W` is one (`sr2lvkprh_decode`). So the tag procedure writes the whole row `[OUT, OUT + t·W)`.
-/

namespace APSPResearch.Modular.SharedRows



/-- Every slot below `p0 nb` is in a cell of the repetition. -/
theorem sr2lvkprh_decode_rep (D : Sr2lvkprbD) {nb r : ℕ} (hr : r < D.p0 nb) :
    ∃ g c i, g < nb ∧ c < D.ncl g ∧ i < D.Lc g ∧ r = D.p0 g + c * D.Lc g + i := by
  classical
  have hex : ∃ g, r < D.p0 (g + 1) := ⟨nb, lt_of_lt_of_le hr
    (sr2lvkprb_pre_mono (fun g => D.ncl g * D.Lc g) (Nat.le_succ nb))⟩
  let g := Nat.find hex
  have hg1 : r < D.p0 (g + 1) := Nat.find_spec hex
  have hg0 : D.p0 g ≤ r := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h]; simp [Sr2lvkprbD.p0, sr2lvkprbPre]
    · have := Nat.find_min hex (show g - 1 < g by omega)
      rw [show g - 1 + 1 = g by omega] at this; omega
  have hgnb : g < nb := by
    by_contra hc
    have := sr2lvkprb_pre_mono (fun g => D.ncl g * D.Lc g) (show nb ≤ g by omega)
    change D.p0 nb ≤ D.p0 g at this
    omega
  have e := sr2lvkprb_pre_succ (fun g => D.ncl g * D.Lc g) g
  change D.p0 (g + 1) = D.p0 g + D.ncl g * D.Lc g at e
  have hL : 0 < D.Lc g := by
    rcases Nat.eq_zero_or_pos (D.Lc g) with h | h
    · rw [h, Nat.mul_zero] at e; omega
    · exact h
  refine ⟨g, (r - D.p0 g) / D.Lc g, (r - D.p0 g) % D.Lc g, hgnb, ?_, Nat.mod_lt _ hL, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hL]; omega
  · have := Nat.div_add_mod (r - D.p0 g) (D.Lc g)
    rw [Nat.mul_comm] at this; omega

/-- **Every slot below `t·W` is in a cell.** -/
theorem sr2lvkprh_decode (D : Sr2lvkprbD) {nb t x : ℕ} (hx : x < t * D.p0 nb) :
    ∃ s g c i, s < t ∧ g < nb ∧ c < D.ncl g ∧ i < D.Lc g ∧
      x = s * D.p0 nb + D.p0 g + c * D.Lc g + i := by
  have hW : 0 < D.p0 nb := by
    rcases Nat.eq_zero_or_pos (D.p0 nb) with h | h
    · rw [h, Nat.mul_zero] at hx; omega
    · exact h
  obtain ⟨g, c, i, hg, hc, hi, e⟩ := sr2lvkprh_decode_rep D (Nat.mod_lt x hW)
  refine ⟨x / D.p0 nb, g, c, i, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx), hg, hc,
    hi, ?_⟩
  have := Nat.div_add_mod x (D.p0 nb)
  rw [Nat.mul_comm] at this; omega

/-- The value the tag procedure writes, as a chunk and a string. -/
theorem sr2lvkprh_V (T : ℕ → ℕ → ℕ → ℤ) (l X K0 B0 p2 p3 yc ac c i : ℕ) :
    sr2lvkprbV T (l / 2 ^ K0 / 2 ^ p2) (X / 2 ^ B0 / 2 ^ p3) yc ac c i =
      T (l / 2 ^ (K0 + p2 + c * yc) % 2 ^ yc) (X / 2 ^ (B0 + p3 + c * ac) % 2 ^ ac) i := by
  simp only [sr2lvkprbV, Nat.div_div_eq_div_mul, ← pow_add]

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
# Kind RAM library, layout writer: expand, gather, column sums, maximum (`ModSr2LayAffineKindRamFrLx`)

Family-agnostic (prefix `sr2lkrfl`). Four small procedures used by the affine layout-record
writer (ModSr2LayAffineKindRamFrL):

* `sr2lkrflXBody`, args `[nb, NS, BT]`: with `NS[j] = ns j` (`j < nb`), writes the expanded type
  list `BT[i] = (sr2lkrflXs ns nb).getD i 0` (`ns 0` zeros, then `ns 1` ones, …) and returns its
  length `Σ_{j<nb} ns j` (`sr2lkrflX_meets`).
* `sr2lkrflGBody`, args `[n, BT, SRC, SW, W, DST, DS]`: gathers rows,
  `DST[b·DS + q] := SRC[BT[b]·SW + q]` for `b < n`, `q < W` (`sr2lkrflG_meets`).
* `sr2lkrflSBody`, args `[n, C, X, sx, Y, sy, TOT]`: column prefix sums,
  `Y[b·sy + c] := Σ_{i<b} X[i·sx + c]`, `TOT[c] := Σ_{i<n} X[i·sx + c]` (`sr2lkrflS_meets`).
* `sr2lkrflMBody`, args `[n, X, sx, m0]`: returns `max m0 (max_b X[b·sx])` (`sr2lkrflM_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Expand -/

/-- The expanded list: `ns i` copies of `i`, for `i < j`. -/
def sr2lkrflXs (ns : ℕ → ℕ) (j : ℕ) : List ℕ :=
  (List.range j).flatMap fun i => List.replicate (ns i) i

theorem sr2lkrflXs_succ (ns : ℕ → ℕ) (j : ℕ) :
    sr2lkrflXs ns (j + 1) = sr2lkrflXs ns j ++ List.replicate (ns j) j := by
  simp [sr2lkrflXs, List.range_succ, List.flatMap_append]

theorem sr2lkrflXs_length (ns : ℕ → ℕ) : ∀ j, (sr2lkrflXs ns j).length = ∑ i ∈ range j, ns i
  | 0 => by simp [sr2lkrflXs]
  | j + 1 => by
    rw [sr2lkrflXs_succ, List.length_append, sr2lkrflXs_length ns j, sum_range_succ,
      List.length_replicate]

theorem sr2lkrflXs_getD_lt (ns : ℕ → ℕ) (j i : ℕ) (hi : i < ∑ x ∈ range j, ns x) :
    (sr2lkrflXs ns (j + 1)).getD i 0 = (sr2lkrflXs ns j).getD i 0 := by
  rw [sr2lkrflXs_succ, List.getD_append _ _ _ _ (by rw [sr2lkrflXs_length]; exact hi)]

theorem sr2lkrflXs_getD_new (ns : ℕ → ℕ) (j r : ℕ) (hr : r < ns j) :
    (sr2lkrflXs ns (j + 1)).getD (∑ x ∈ range j, ns x + r) 0 = j := by
  rw [sr2lkrflXs_succ, List.getD_append_right _ _ _ _ (by rw [sr2lkrflXs_length]; omega),
    sr2lkrflXs_length, show ∑ x ∈ range j, ns x + r - ∑ x ∈ range j, ns x = r by omega]
  simp [List.getD_eq_getElem?_getD, hr]

/-- The expand procedure. Locals: `0 nb, 1 NS, 2 BT, 3 j, 4 r, 5 β, 6 cnt`. -/
def sr2lkrflXBody : Stmt :=
  .set 5 (k 0) ;;
  Stmt.for 3 (v 0)
    (.set 6 (M (v 1 +' v 3)) ;;
      Stmt.for 4 (v 6) (.store (v 2 +' v 5) (v 3) ;; .set 5 (v 5 +' k 1))) ;;
  .set 0 (v 5)

/-- Time of the expand procedure (`ns j ≤ B`). -/
def sr2lkrflXT (nb B : ℕ) : ℕ := nb * (17 * B + 20) + 12

/-- Memory invariant of the expand procedure: the first `m` cells written from `l`. -/
def Sr2lkrflXI (μ : ℕ → ℤ) (BT m : ℕ) (l : List ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ i < m, μ' (BT + i) = (l.getD i 0 : ℤ)) ∧ ∀ a, (a < BT ∨ BT + m ≤ a) → μ' a = μ a

set_option maxHeartbeats 4000000 in
/-- **The expand procedure meets** its contract. -/
theorem sr2lkrflX_meets {lim : Limits} {P : Program} {p d : ℕ} (hp : P[p]? = some sr2lkrflXBody)
    {μ : ℕ → ℤ} {nb NS BT B : ℕ} {ns : ℕ → ℕ}
    (hns : ∀ j < nb, μ (NS + j) = (ns j : ℤ)) (hB : ∀ j < nb, ns j ≤ B)
    (hsp1 : BT + ∑ j ∈ range nb, ns j ≤ lim.space) (hsp2 : NS + nb ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hdis : NS + nb ≤ BT ∨ BT + ∑ j ∈ range nb, ns j ≤ NS) :
    Meets lim P p d [(nb : ℤ), (NS : ℤ), (BT : ℤ)] μ (sr2lkrflXT nb B)
      (fun r μ' => r = ((∑ j ∈ range nb, ns j : ℕ) : ℤ) ∧
        Sr2lkrflXI μ BT (∑ j ∈ range nb, ns j) (sr2lkrflXs ns nb) μ') := by
  refine Meets.of_body hp ?_
  unfold sr2lkrflXBody sr2lkrflXT
  have hmono : ∀ j ≤ nb, ∑ i ∈ range j, ns i ≤ ∑ i ∈ range nb, ns i := fun j hj =>
    sum_le_sum_of_subset (range_mono hj)
  light_set (0 : ℤ)
  refine Ends.next (nb * (17 * B + 20) + 6) (Ends.for (fun j σ => ∃ r c : ℤ, ∃ μ' : ℕ → ℤ,
      σ = ⟨frame [(nb : ℤ), (NS : ℤ), (BT : ℤ), (j : ℤ), r, ((∑ i ∈ range j, ns i : ℕ) : ℤ), c],
        μ'⟩ ∧ Sr2lkrflXI μ BT (∑ i ∈ range j, ns i) (sr2lkrflXs ns j) μ') nb (17 * B + 12)
      ?start ?round ?done ?bound (by omega) (le_of_eq (by simp only [Expr.cost]; ring))) ?tail
  case start =>
    refine ⟨0, 0, μ, ?_, fun i hi => by simp at hi, fun a _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    funext i
    simp only [frame, Function.update_apply, setLocal]
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro j σ - - ⟨r, c, μ', rfl, -⟩
    simp
  case done =>
    rintro σ - ⟨r, c, μ', rfl, hI⟩
    light_set ((∑ i ∈ range nb, ns i : ℕ) : ℤ)
    exact ⟨by simp, hI⟩
  case tail => simp only [Expr.cost]; omega
  case round =>
    rintro j σ hj - ⟨r, c, μ', rfl, hI⟩
    have hS1 : ∑ i ∈ range j, ns i + ns j ≤ ∑ i ∈ range nb, ns i := by
      rw [← sum_range_succ]; exact hmono (j + 1) hj
    have hSs : ∑ i ∈ range (j + 1), ns i = ∑ i ∈ range j, ns i + ns j := sum_range_succ _ _
    have hBj := hB j hj
    obtain ⟨Sj, hSj⟩ : ∃ x, ∑ i ∈ range j, ns i = x := ⟨_, rfl⟩
    obtain ⟨nj, hnj⟩ : ∃ x, ns j = x := ⟨_, rfl⟩
    rw [hSj] at hI hS1 hSs ⊢
    rw [hnj] at hS1 hSs hBj
    have hrd : μ' (NS + j) = (nj : ℤ) := by
      rw [hI.2 _ (by omega), hns j hj, hnj]
    have hrd' : μ' (((NS : ℤ) + (j : ℤ)).toNat) = (nj : ℤ) := by
      rw [show ((NS : ℤ) + (j : ℤ)).toNat = NS + j by omega]; exact hrd
    light_set (nj : ℤ) using hrd'
    refine Ends.for (fun r' σ => ∃ μ'' : ℕ → ℤ,
        σ = ⟨frame [(nb : ℤ), (NS : ℤ), (BT : ℤ), (j : ℤ), (r' : ℤ), ((Sj + r' : ℕ) : ℤ), (nj : ℤ)],
          μ''⟩ ∧ Sr2lkrflXI μ BT (Sj + r') (sr2lkrflXs ns (j + 1)) μ'') nj 9
      ?istart ?iround ?idone ?ibound (by omega) (by simp only [Expr.cost]; omega)
    case istart =>
      refine ⟨μ', ?_, fun i hi => ?_, hI.2⟩
      · simp only [State.mk.injEq, and_true]
        funext i
        simp only [frame, Function.update_apply, setLocal]
        rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp
      · rw [hI.1 i (by omega), sr2lkrflXs_getD_lt ns j i (by omega)]
    case ibound =>
      rintro r' σ - - ⟨μ'', rfl, -⟩
      simp
    case idone =>
      rintro σ - ⟨μ'', rfl, hJ⟩
      refine ⟨by simp, nj, nj, μ'', ?_, ?_⟩
      · simp only [State.mk.injEq, and_true]
        funext i
        simp only [frame, Function.update_apply]
        rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [hSs]
      · rw [hSs]; exact hJ
    case iround =>
      rintro r' σ hr' - ⟨μ'', rfl, hJ⟩
      light_store (BT + (Sj + r')) (j : ℤ)
      light_set ((Sj + r' + 1 : ℕ) : ℤ)
      refine ⟨by simp, Function.update μ'' (BT + (Sj + r')) (j : ℤ), ?_, fun i hi => ?_,
        fun a ha => ?_⟩
      · simp only [State.mk.injEq, and_true]
        funext i
        simp only [frame, Function.update_apply]
        rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp; omega
      · by_cases hie : i = Sj + r'
        · subst hie
          rw [Function.update_self]
          have := sr2lkrflXs_getD_new ns j r' (by omega)
          rw [hSj] at this; rw [this]
        · rw [Function.update_of_ne (by omega), hJ.1 i (by omega)]
      · rw [Function.update_of_ne (by omega), hJ.2 a (by omega)]

/-! ## 2. Gather rows -/

theorem sr2lkrfl_idx_ne {b b' q q' D : ℕ} (hq : q < D) (hq' : q' < D) (h : (b, q) ≠ (b', q')) :
    b * D + q ≠ b' * D + q' := by
  intro he
  have h1 : (b * D + q) / D = b := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq, add_zero]
  have h2 : (b' * D + q') / D = b' := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq', add_zero]
  have hb : b = b' := by rw [← h1, he, h2]
  subst hb
  exact h (by simp; omega)

theorem sr2lkrfl_row_le {b n D q : ℕ} (hb : b < n) (hq : q < D) : b * D + q < n * D := by
  calc b * D + q < b * D + D := by omega
    _ = (b + 1) * D := by ring
    _ ≤ n * D := Nat.mul_le_mul_right _ hb

/-- The gather procedure: args `[n, BT, SRC, SW, W, DST, DS]`,
`DST[b·DS + q] := SRC[BT[b]·SW + q]` for `b < n`, `q < W`. Locals: `7 b, 8 x, 9 q`. -/
def sr2lkrflGBody : Stmt :=
  Stmt.for 7 (v 0)
    (.set 8 (M (v 1 +' v 7)) ;;
      Stmt.for 9 (v 4) (.store (v 5 +' v 7 *' v 6 +' v 9) (M (v 2 +' v 8 *' v 3 +' v 9))))

/-- Time of the gather procedure. -/
def sr2lkrflGT (n W : ℕ) : ℕ := n * (24 * W + 19) + 6

/-- Memory invariant of the gather procedure after `b` rows and `q` entries of row `b`. -/
def Sr2lkrflGI (μ : ℕ → ℤ) (n W DST DS b q : ℕ) (f : ℕ → ℕ → ℤ) (μ' : ℕ → ℤ) : Prop :=
  (∀ b' q', (b' < b ∨ (b' = b ∧ q' < q)) → q' < W → μ' (DST + (b' * DS + q')) = f b' q') ∧
    (∀ a, (a < DST ∨ DST + n * DS ≤ a) → μ' a = μ a) ∧
    ∀ a, DST ≤ a → W ≤ (a - DST) % DS → μ' a = μ a

set_option maxHeartbeats 4000000 in
/-- **The gather procedure meets** its contract. -/
theorem sr2lkrflG_meets {lim : Limits} {P : Program} {p d : ℕ} (hp : P[p]? = some sr2lkrflGBody)
    {μ : ℕ → ℤ} {n BT SRC SW W DST DS SZ : ℕ} {bt : ℕ → ℕ} {tab : ℕ → ℕ → ℤ}
    (hbt : ∀ b < n, μ (BT + b) = (bt b : ℤ))
    (hsz : ∀ b < n, ∀ q < W, bt b * SW + q < SZ)
    (htab : ∀ b < n, ∀ q < W, μ (SRC + (bt b * SW + q)) = tab (bt b) q)
    (hWD : W ≤ DS)
    (hsp1 : BT + n ≤ lim.space) (hsp2 : SRC + SZ ≤ lim.space) (hsp3 : DST + n * DS ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd1 : BT + n ≤ DST ∨ DST + n * DS ≤ BT) (hd2 : SRC + SZ ≤ DST ∨ DST + n * DS ≤ SRC) :
    Meets lim P p d [(n : ℤ), (BT : ℤ), (SRC : ℤ), (SW : ℤ), (W : ℤ), (DST : ℤ), (DS : ℤ)] μ
      (sr2lkrflGT n W)
      (fun _ μ' => (∀ b < n, ∀ q < W, μ' (DST + (b * DS + q)) = tab (bt b) q) ∧
        (∀ a, (a < DST ∨ DST + n * DS ≤ a) → μ' a = μ a) ∧
        ∀ a, DST ≤ a → W ≤ (a - DST) % DS → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lkrflGBody sr2lkrflGT
  have hnS : n ≤ lim.space := by omega
  refine Ends.for (fun b σ => ∃ x q : ℤ, ∃ μ' : ℕ → ℤ,
      σ = ⟨frame [(n : ℤ), (BT : ℤ), (SRC : ℤ), (SW : ℤ), (W : ℤ), (DST : ℤ), (DS : ℤ), (b : ℤ),
        x, q], μ'⟩ ∧ Sr2lkrflGI μ n W DST DS b 0 (fun b q => tab (bt b) q) μ') n (24 * W + 11)
    ?start ?round ?done ?bound (by omega) (le_of_eq (by simp only [Expr.cost]; ring))
  case start =>
    refine ⟨0, 0, μ, ?_, fun b' q' h _ => by omega, fun a _ => rfl, fun a _ _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    funext i
    simp only [frame, Function.update_apply]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro j σ - - ⟨x, q, μ', rfl, -⟩
    simp
  case done =>
    rintro σ - ⟨x, q, μ', rfl, hI⟩
    exact ⟨fun b hb q hq => hI.1 b q (Or.inl hb) hq, hI.2.1, hI.2.2⟩
  case round =>
    rintro b σ hb - ⟨x, q, μ', rfl, hI⟩
    have hrd : μ' (BT + b) = (bt b : ℤ) := by rw [hI.2.1 _ (by omega), hbt b hb]
    have hrd' : μ' (((BT : ℤ) + (b : ℤ)).toNat) = (bt b : ℤ) := by
      rw [show ((BT : ℤ) + (b : ℤ)).toNat = BT + b by omega]; exact hrd
    have hbD : b * DS + DS ≤ n * DS := by
      have := Nat.mul_le_mul_right DS hb; rw [Nat.succ_mul] at this; exact this
    light_set (bt b : ℤ) using hrd'
    refine Ends.for (fun q σ => ∃ μ'' : ℕ → ℤ,
        σ = ⟨frame [(n : ℤ), (BT : ℤ), (SRC : ℤ), (SW : ℤ), (W : ℤ), (DST : ℤ), (DS : ℤ), (b : ℤ),
          (bt b : ℤ), (q : ℤ)], μ''⟩ ∧ Sr2lkrflGI μ n W DST DS b q (fun b q => tab (bt b) q) μ'')
      W 16 ?istart ?iround ?idone ?ibound (by omega) (by simp only [Expr.cost]; omega)
    case istart =>
      refine ⟨μ', ?_, fun b' q' h hq' => hI.1 b' q' (by omega) hq', hI.2.1, hI.2.2⟩
      simp only [State.mk.injEq, and_true]
      funext i
      simp only [frame, Function.update_apply, setLocal]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
    case ibound =>
      rintro q σ - - ⟨μ'', rfl, -⟩
      simp
    case idone =>
      rintro σ - ⟨μ'', rfl, hJ⟩
      refine ⟨by simp, (bt b : ℤ), (W : ℤ), μ'', ?_, fun b' q' h hq' => hJ.1 b' q' ?_ hq', hJ.2.1,
        hJ.2.2⟩
      · simp only [State.mk.injEq, and_true]
        funext i
        simp only [frame, Function.update_apply]
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
      · omega
    case iround =>
      rintro q σ hq - ⟨μ'', rfl, hJ⟩
      have hs := hsz b hb q hq
      have hsrc : μ'' (SRC + (bt b * SW + q)) = tab (bt b) q := by
        rw [hJ.2.1 _ (by omega), htab b hb q hq]
      have hsrc' : μ'' (((SRC : ℤ) + (bt b : ℤ) * (SW : ℤ) + (q : ℤ)).toNat) = tab (bt b) q := by
        rw [show ((SRC : ℤ) + (bt b : ℤ) * (SW : ℤ) + (q : ℤ)).toNat = SRC + (bt b * SW + q) by
          omega]
        exact hsrc
      have hbq := sr2lkrfl_row_le hb (show q < DS by omega)
      light_store (DST + (b * DS + q)) (tab (bt b) q) using hsrc'
      have hmq : (b * DS + q) % DS = q := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨by simp, Function.update μ'' (DST + (b * DS + q)) (tab (bt b) q), ?_, ?_, ?_, ?_⟩
      · simp only [State.mk.injEq, and_true]
        funext i
        simp only [frame, Function.update_apply]
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
      · intro b' q' h hq'
        by_cases he : b' = b ∧ q' = q
        · obtain ⟨rfl, rfl⟩ := he; rw [Function.update_self]
        · rw [Function.update_of_ne (fun h' => sr2lkrfl_idx_ne (show q' < DS by omega)
            (show q < DS by omega) (by simp; tauto) (by omega)), hJ.1 b' q' (by omega) hq']
      · intro a ha
        rw [Function.update_of_ne (by omega), hJ.2.1 a ha]
      · intro a h1 h2
        have hne : a ≠ DST + (b * DS + q) := by
          rintro rfl
          rw [show DST + (b * DS + q) - DST = b * DS + q by omega, hmq] at h2
          omega
        rw [Function.update_of_ne hne, hJ.2.2 a h1 h2]

/-! ## 3. Column sums -/

/-- The column-sum procedure: args `[n, C, X, sx, Y, sy, TOT]`, for every column `c < C`:
`Y[b·sy + c] := Σ_{i<b} X[i·sx + c]` (`b < n`) and `TOT[c] := Σ_{i<n} X[i·sx + c]`.
Locals: `7 c, 8 b, 9 acc`. -/
def sr2lkrflSBody : Stmt :=
  Stmt.for 7 (v 1)
    (.set 9 (k 0) ;;
      Stmt.for 8 (v 0)
        (.store (v 4 +' v 8 *' v 5 +' v 7) (v 9) ;; .set 9 (v 9 +' M (v 2 +' v 8 *' v 3 +' v 7))) ;;
      .store (v 6 +' v 7) (v 9))

/-- Time of the column-sum procedure. -/
def sr2lkrflST (n C : ℕ) : ℕ := C * (28 * n + 21) + 6

/-- Partial column sums. -/
def sr2lkrflPs (x : ℕ → ℕ → ℕ) (b c : ℕ) : ℕ := ∑ i ∈ range b, x i c

/-- Memory invariant of the column-sum procedure. -/
def Sr2lkrflSI (μ : ℕ → ℤ) (n C Y sy TOT c b : ℕ) (x : ℕ → ℕ → ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ c' b', ((c' < c ∧ b' < n) ∨ (c' = c ∧ b' < b)) →
      μ' (Y + (b' * sy + c')) = (sr2lkrflPs x b' c' : ℤ)) ∧
    (∀ c' < c, μ' (TOT + c') = (sr2lkrflPs x n c' : ℤ)) ∧
    ∀ a, (a < Y ∨ Y + n * sy ≤ a) → (a < TOT ∨ TOT + C ≤ a) → μ' a = μ a

theorem sr2lkrflPs_mono (x : ℕ → ℕ → ℕ) {b b' : ℕ} (c : ℕ) (h : b ≤ b') :
    sr2lkrflPs x b c ≤ sr2lkrflPs x b' c :=
  sum_le_sum_of_subset (range_mono h)

set_option maxHeartbeats 8000000 in
/-- **The column-sum procedure meets** its contract. -/
theorem sr2lkrflS_meets {lim : Limits} {P : Program} {p d : ℕ} (hp : P[p]? = some sr2lkrflSBody)
    {μ : ℕ → ℤ} {n C X sx Y sy TOT XS : ℕ} {x : ℕ → ℕ → ℕ}
    (hxs : ∀ b < n, ∀ c < C, b * sx + c < XS)
    (hx : ∀ b < n, ∀ c < C, μ (X + (b * sx + c)) = (x b c : ℤ))
    (hC : C ≤ sy) (hw : ∀ c < C, (sr2lkrflPs x n c : ℤ) ≤ lim.word)
    (hsp1 : X + XS ≤ lim.space) (hsp2 : Y + n * sy ≤ lim.space) (hsp3 : TOT + C ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd1 : X + XS ≤ Y ∨ Y + n * sy ≤ X) (hd2 : X + XS ≤ TOT ∨ TOT + C ≤ X)
    (hd3 : Y + n * sy ≤ TOT ∨ TOT + C ≤ Y) :
    Meets lim P p d [(n : ℤ), (C : ℤ), (X : ℤ), (sx : ℤ), (Y : ℤ), (sy : ℤ), (TOT : ℤ)] μ
      (sr2lkrflST n C)
      (fun _ μ' => (∀ b < n, ∀ c < C, μ' (Y + (b * sy + c)) = (sr2lkrflPs x b c : ℤ)) ∧
        (∀ c < C, μ' (TOT + c) = (sr2lkrflPs x n c : ℤ)) ∧
        ∀ a, (a < Y ∨ Y + n * sy ≤ a) → (a < TOT ∨ TOT + C ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lkrflSBody sr2lkrflST
  have hCS : C ≤ lim.space := by omega
  refine Ends.for (fun c σ => ∃ b acc : ℤ, ∃ μ' : ℕ → ℤ,
      σ = ⟨frame [(n : ℤ), (C : ℤ), (X : ℤ), (sx : ℤ), (Y : ℤ), (sy : ℤ), (TOT : ℤ), (c : ℤ),
        b, acc], μ'⟩ ∧ Sr2lkrflSI μ n C Y sy TOT c 0 x μ') C (28 * n + 13)
    ?start ?round ?done ?bound (by omega) (le_of_eq (by simp only [Expr.cost]; ring))
  case start =>
    refine ⟨0, 0, μ, ?_, fun c' b' h => by omega, fun c' h => by omega, fun a _ _ => rfl⟩
    simp only [State.mk.injEq, and_true]
    funext i
    simp only [frame, Function.update_apply]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
  case bound =>
    rintro j σ - - ⟨b, acc, μ', rfl, -⟩
    simp
  case done =>
    rintro σ - ⟨b, acc, μ', rfl, hI⟩
    exact ⟨fun b hb c hc => hI.1 c b (Or.inl ⟨hc, hb⟩), hI.2.1, hI.2.2⟩
  case round =>
    rintro c σ hc - ⟨b, acc, μ', rfl, hI⟩
    have hwc := hw c hc
    have hnS : n ≤ lim.space := by
      have : n ≤ n * sy := Nat.le_mul_of_pos_right n (by omega)
      omega
    light_set (0 : ℤ)
    refine Ends.next (28 * n + 6) (Ends.for (fun b σ => ∃ μ'' : ℕ → ℤ,
        σ = ⟨frame [(n : ℤ), (C : ℤ), (X : ℤ), (sx : ℤ), (Y : ℤ), (sy : ℤ), (TOT : ℤ), (c : ℤ),
          (b : ℤ), (sr2lkrflPs x b c : ℤ)], μ''⟩ ∧ Sr2lkrflSI μ n C Y sy TOT c b x μ'')
      n 20 ?istart ?iround ?idone ?ibound (by omega) (le_of_eq (by simp only [Expr.cost]; ring)))
      (by simp only [Expr.cost]; omega)
    case istart =>
      refine ⟨μ', ?_, fun c' b' h => hI.1 c' b' (by omega), hI.2.1, hI.2.2⟩
      simp only [State.mk.injEq, and_true]
      funext i
      simp only [frame, Function.update_apply, setLocal]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [sr2lkrflPs]
    case ibound =>
      rintro b σ - - ⟨μ'', rfl, -⟩
      simp
    case idone =>
      rintro σ - ⟨μ'', rfl, hJ⟩
      have hTc : TOT + c < Y ∨ Y + n * sy ≤ TOT + c := by omega
      light_store (TOT + c) (sr2lkrflPs x n c : ℤ)
      refine ⟨by simp, (n : ℤ), (sr2lkrflPs x n c : ℤ), Function.update μ'' (TOT + c) (sr2lkrflPs x n c : ℤ), ?_, ?_,
        ?_, ?_⟩
      · simp only [State.mk.injEq, and_true]
        funext i
        simp only [frame, Function.update_apply]
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
      · intro c' b' h
        have hbs := sr2lkrfl_row_le (show b' < n by omega) (show c' < sy by omega)
        rw [Function.update_of_ne (by omega)]
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · by_cases hcc : c' = c
          · subst hcc; exact hJ.1 c' b' (Or.inr ⟨rfl, h2⟩)
          · exact hJ.1 c' b' (Or.inl ⟨by omega, h2⟩)
        · omega
      · intro c' hc'
        by_cases hcc : c' = c
        · subst hcc; rw [Function.update_self]
        · rw [Function.update_of_ne (by omega)]; exact hJ.2.1 c' (by omega)
      · intro a h1 h2
        rw [Function.update_of_ne (by omega)]; exact hJ.2.2 a h1 h2
    case iround =>
      rintro b σ hb - ⟨μ'', rfl, hJ⟩
      have hbs := sr2lkrfl_row_le hb (show c < sy by omega)
      have hxb := hxs b hb c hc
      have hrd : μ'' (X + (b * sx + c)) = (x b c : ℤ) := by
        rw [hJ.2.2 _ (by omega) (by omega), hx b hb c hc]
      have hrd' : μ'' (((X : ℤ) + (b : ℤ) * (sx : ℤ) + (c : ℤ)).toNat) = (x b c : ℤ) := by
        rw [show ((X : ℤ) + (b : ℤ) * (sx : ℤ) + (c : ℤ)).toNat = X + (b * sx + c) by omega]
        exact hrd
      have hps : sr2lkrflPs x (b + 1) c = sr2lkrflPs x b c + x b c := sum_range_succ _ _
      have hpsw : (sr2lkrflPs x (b + 1) c : ℤ) ≤ lim.word :=
        le_trans (by exact_mod_cast sr2lkrflPs_mono x c (show b + 1 ≤ n by omega)) hwc
      have hpsw0 : (sr2lkrflPs x b c : ℤ) ≤ lim.word :=
        le_trans (by exact_mod_cast sr2lkrflPs_mono x c (show b ≤ n by omega)) hwc
      light_store (Y + (b * sy + c)) (sr2lkrflPs x b c : ℤ)
      have hpsZ : (sr2lkrflPs x (b + 1) c : ℤ) = (sr2lkrflPs x b c : ℤ) + (x b c : ℤ) := by
        rw [hps]; push_cast; ring
      have hx0 : (0 : ℤ) ≤ (x b c : ℤ) := Nat.cast_nonneg _
      have hp0 : (0 : ℤ) ≤ (sr2lkrflPs x b c : ℤ) := Nat.cast_nonneg _
      have hrd2 : Function.update μ'' (Y + (b * sy + c)) (sr2lkrflPs x b c : ℤ)
          (((X : ℤ) + (b : ℤ) * (sx : ℤ) + (c : ℤ)).toNat) = (x b c : ℤ) := by
        rw [show ((X : ℤ) + (b : ℤ) * (sx : ℤ) + (c : ℤ)).toNat = X + (b * sx + c) by omega,
          Function.update_of_ne (by omega)]
        exact hrd
      light_set (sr2lkrflPs x (b + 1) c : ℤ) using hrd2, hpsZ
      refine ⟨by simp, Function.update μ'' (Y + (b * sy + c)) (sr2lkrflPs x b c : ℤ), ?_, ?_, ?_, ?_⟩
      · simp only [State.mk.injEq, and_true]
        funext i
        simp only [frame, Function.update_apply]
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
      · intro c' b' h
        by_cases he : b' = b ∧ c' = c
        · obtain ⟨rfl, rfl⟩ := he; rw [Function.update_self]
        · rw [Function.update_of_ne (fun h' => sr2lkrfl_idx_ne (show c' < sy by omega)
            (show c < sy by omega) (by simp; tauto) (by omega))]
          exact hJ.1 c' b' (by omega)
      · intro c' hc'
        rw [Function.update_of_ne (by omega)]; exact hJ.2.1 c' hc'
      · intro a h1 h2
        rw [Function.update_of_ne (by omega)]; exact hJ.2.2 a h1 h2

/-! ## 4. Maximum -/

/-- Running maximum `max (… (max m0 (x 0)) …) (x (b−1))`. -/
def sr2lkrflMx (x : ℕ → ℕ) (m0 : ℕ) : ℕ → ℕ
  | 0 => m0
  | b + 1 => max (sr2lkrflMx x m0 b) (x b)

/-- The maximum procedure: args `[n, X, sx, m0]`, returns `max(m0, X[b·sx] : b < n)`.
Locals: `4 b, 5 acc, 6 t`. -/
def sr2lkrflMBody : Stmt :=
  .set 5 (v 3) ;;
  Stmt.for 4 (v 0)
    (.set 6 (M (v 1 +' v 4 *' v 2)) ;; .ite (v 5 <' v 6) (.set 5 (v 6)) .skip) ;;
  .set 0 (v 5)

/-- Time of the maximum procedure. -/
def sr2lkrflMT (n : ℕ) : ℕ := 24 * n + 12

set_option maxHeartbeats 4000000 in
/-- **The maximum procedure meets** its contract. -/
theorem sr2lkrflM_meets {lim : Limits} {P : Program} {p d : ℕ} (hp : P[p]? = some sr2lkrflMBody)
    {μ : ℕ → ℤ} {n X sx m0 : ℕ} {x : ℕ → ℕ}
    (hx : ∀ b < n, μ (X + b * sx) = (x b : ℤ)) (hxw : ∀ b < n, (x b : ℤ) ≤ lim.word)
    (hm0 : (m0 : ℤ) ≤ lim.word) (hsp : ∀ b < n, X + b * sx < lim.space)
    (hn : n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (X : ℤ), (sx : ℤ), (m0 : ℤ)] μ (sr2lkrflMT n)
      (fun r μ' => r = (sr2lkrflMx x m0 n : ℤ) ∧ μ' = μ) := by
  refine Meets.of_body hp ?_
  unfold sr2lkrflMBody sr2lkrflMT
  have hmw : ∀ b ≤ n, (sr2lkrflMx x m0 b : ℤ) ≤ lim.word := by
    intro b hb
    induction b with
    | zero => exact hm0
    | succ b ih =>
      simp only [sr2lkrflMx]
      rcases le_total (sr2lkrflMx x m0 b) (x b) with h | h
      · rw [max_eq_right h]; exact hxw b (by omega)
      · rw [max_eq_left h]; exact ih (by omega)
  light_set (m0 : ℤ)
  refine Ends.next (24 * n + 6) (Ends.for (fun b σ => ∃ t : ℤ,
      σ = ⟨frame [(n : ℤ), (X : ℤ), (sx : ℤ), (m0 : ℤ), (b : ℤ), (sr2lkrflMx x m0 b : ℤ), t], μ⟩)
    n 16 ?start ?round ?done ?bound (by omega) (le_of_eq (by simp only [Expr.cost]; ring)))
    (by simp only [Expr.cost]; omega)
  case start =>
    refine ⟨0, ?_⟩
    simp only [State.mk.injEq, and_true]
    funext i
    simp only [frame, Function.update_apply, setLocal]
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [sr2lkrflMx]
  case bound =>
    rintro j σ - - ⟨t, rfl⟩
    simp
  case done =>
    rintro σ - ⟨t, rfl⟩
    light_set (sr2lkrflMx x m0 n : ℤ)
    exact ⟨by simp, rfl⟩
  case round =>
    rintro b σ hb - ⟨t, rfl⟩
    have hrd : μ (((X : ℤ) + (b : ℤ) * (sx : ℤ)).toNat) = (x b : ℤ) := by
      rw [show ((X : ℤ) + (b : ℤ) * (sx : ℤ)).toNat = X + b * sx by
        have := hsp b hb; omega]
      exact hx b hb
    have hspb := hsp b hb
    have hmb := hmw b hb.le
    have hxb := hxw b hb
    light_set (x b : ℤ) using hrd
    light_if h1 h2 : (sr2lkrflMx x m0 b : ℤ) < (x b : ℤ)
    · light_set (x b : ℤ)
      refine ⟨by simp, (x b : ℤ), ?_⟩
      simp only [State.mk.injEq, and_true]
      funext i
      simp only [frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [sr2lkrflMx]
      omega
    · light_skip
      refine ⟨by simp, (x b : ℤ), ?_⟩
      simp only [State.mk.injEq, and_true]
      funext i
      simp only [frame, Function.update_apply]
      rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [sr2lkrflMx]
      omega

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
# Hub planner core, stage B: the five scalars of the root record (`ModSr2Hub2PlanQCoreBLayS`)

Prefix `sr2h2qcBs`. The procedure `sr2h2qcBsBody`, args `[nP, b, DST]` (`b = nB`), writes

`[2^{uS b} (nP / (2^{a b} 17^{s b}) + 1), 2^{f b}, 17^{x b}, 17^{ρ b}, 17^{g b} 2^{f b}]`

at `DST`, for constants `a s uS f x ρ g` (`sr2h2qcBs_meets`, generic). At the root type with
`a = uS + oS + fS + ap + rl`, `s = sp`, `f = 17 nF`, `x = dXb`, `g = nF` these are the scalars
`sr2h2qcBSc M n nP` (`sr2h2qcBs_sc_eq`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The scalar procedure. Locals `0 nP, 1 b, 2 DST, 3 A, 4 B, 5 q, 6 C, 7 E`. -/
def sr2h2qcBsBody (a s u f x ρ g i2 i17 iD : ℕ) : Stmt :=
  .call i2 [k a *' v 1] 3 ;;
  .call i17 [k s *' v 1] 4 ;;
  .call iD [v 0, v 3 *' v 4] 5 ;;
  .call i2 [k u *' v 1] 6 ;;
  .store (v 2) (v 6 *' (v 5 +' k 1)) ;;
  .call i2 [k f *' v 1] 6 ;;
  .store (v 2 +' k 1) (v 6) ;;
  .call i17 [k x *' v 1] 7 ;;
  .store (v 2 +' k 2) (v 7) ;;
  .call i17 [k ρ *' v 1] 7 ;;
  .store (v 2 +' k 3) (v 7) ;;
  .call i17 [k g *' v 1] 7 ;;
  .store (v 2 +' k 4) (v 7 *' v 6) ;;
  .set 0 (k 0)

/-- The values written. -/
def sr2h2qcBsVals (a s u f x ρ g nP b : ℕ) : List ℕ :=
  [2 ^ (u * b) * (nP / (2 ^ (a * b) * 17 ^ (s * b)) + 1), 2 ^ (f * b), 17 ^ (x * b),
    17 ^ (ρ * b), 17 ^ (g * b) * 2 ^ (f * b)]

/-- The time. -/
def sr2h2qcBsT (a s u f x ρ g nP b : ℕ) : ℕ :=
  30 * (a * b) + 30 * (s * b) + 30 * (nP / (2 ^ (a * b) * 17 ^ (s * b))) + 30 * (u * b) +
    30 * (f * b) + 30 * (x * b) + 30 * (ρ * b) + 30 * (g * b) + 800

/-- The word bound. -/
def sr2h2qcBsW (a s u f x ρ g nP b : ℕ) : ℕ :=
  2 ^ (a * b) * 17 ^ (s * b) + 2 ^ (a * b) + 17 ^ (s * b) + nP +
    2 ^ (u * b) * (nP / (2 ^ (a * b) * 17 ^ (s * b)) + 1) + 2 ^ (u * b) + 2 ^ (f * b) +
    17 ^ (x * b) + 17 ^ (ρ * b) + 17 ^ (g * b) * 2 ^ (f * b) + 17 ^ (g * b) +
    (a + s + u + f + x + ρ + g + 1) * (b + 1) + 100

set_option maxHeartbeats 4000000 in
/-- **The scalar procedure meets.** -/
theorem sr2h2qcBs_meets {lim : Limits} {P : Program} {p d : ℕ} {a s u f x ρ g i2 i17 iD : ℕ}
    (hp : P[p]? = some (sr2h2qcBsBody a s u f x ρ g i2 i17 iD))
    (h2 : P[i2]? = some paPow2Body) (h17 : P[i17]? = some a1sKPow17Body)
    (hD : P[iD]? = some srDivNatBody) {μ : ℕ → ℤ} {nP b DST : ℕ}
    (hw : ((sr2h2qcBsW a s u f x ρ g nP b : ℕ) : ℤ) ≤ lim.word)
    (hsp : DST + 5 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 ≤ lim.depth) :
    Meets lim P p d [(nP : ℤ), (b : ℤ), (DST : ℤ)] μ (sr2h2qcBsT a s u f x ρ g nP b)
      fun _ μ' => Seg μ' DST ((sr2h2qcBsVals a s u f x ρ g nP b).map fun z : ℕ => (z : ℤ)) ∧
        ∀ y, y < DST ∨ DST + 5 ≤ y → μ' y = μ y := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcBsBody sr2h2qcBsT sr2h2qcBsVals
  unfold sr2h2qcBsW at hw
  generalize hA : 2 ^ (a * b) = A at hw ⊢
  generalize hB : 17 ^ (s * b) = B at hw ⊢
  generalize hQ : nP / (A * B) = Q at hw ⊢
  generalize hC : 2 ^ (u * b) = C at hw ⊢
  generalize hF : 2 ^ (f * b) = F at hw ⊢
  generalize hX : 17 ^ (x * b) = X at hw ⊢
  generalize hR : 17 ^ (ρ * b) = R at hw ⊢
  generalize hG : 17 ^ (g * b) = G at hw ⊢
  have hab : a * b ≤ (a + s + u + f + x + ρ + g + 1) * (b + 1) := by nlinarith
  have hsb : s * b ≤ (a + s + u + f + x + ρ + g + 1) * (b + 1) := by nlinarith
  have hub : u * b ≤ (a + s + u + f + x + ρ + g + 1) * (b + 1) := by nlinarith
  have hfb : f * b ≤ (a + s + u + f + x + ρ + g + 1) * (b + 1) := by nlinarith
  have hxb : x * b ≤ (a + s + u + f + x + ρ + g + 1) * (b + 1) := by nlinarith
  have hρb : ρ * b ≤ (a + s + u + f + x + ρ + g + 1) * (b + 1) := by nlinarith
  have hgb : g * b ≤ (a + s + u + f + x + ρ + g + 1) * (b + 1) := by nlinarith
  have hcs : a + s + u + f + x + ρ + g + b ≤ (a + s + u + f + x + ρ + g + 1) * (b + 1) := by
    nlinarith
  generalize (a + s + u + f + x + ρ + g + 1) * (b + 1) = Z at hw hab hsb hub hfb hxb hρb hgb hcs
  have hW : ∀ z : ℕ, z ≤ A * B + A + B + nP + C * (Q + 1) + C + F + X + R + G * F + G + Z + 100 →
      (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hB1 : 1 ≤ A * B := by
    rw [← hA, ← hB]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have c1 := Nat.mul_comm a b; have c2 := Nat.mul_comm s b; have c3 := Nat.mul_comm u b
  have c4 := Nat.mul_comm f b; have c5 := Nat.mul_comm x b; have c6 := Nat.mul_comm ρ b
  have c7 := Nat.mul_comm g b
  have hDS : srDivNatSteps nP (A * B) = 30 * Q + 35 := by rw [srDivNatSteps, hQ]
  have hCQw : (C : ℤ) * ((Q : ℤ) + 1) ≤ lim.word := by
    have := hW (C * (Q + 1)) (by omega); push_cast at this; exact this
  have hGFw : (G : ℤ) * (F : ℤ) ≤ lim.word := by
    have := hW (G * F) (by omega); push_cast at this; exact this
  have hQle : Q ≤ nP := by rw [← hQ]; exact Nat.div_le_self _ _
  have hCQ0 : 0 ≤ (C : ℤ) * ((Q : ℤ) + 1) := by positivity
  have hGF0 : 0 ≤ (G : ℤ) * (F : ℤ) := by positivity
  -- A
  light_call (paPow2_meets h2 _ (e := a * b) (hW _ (by rw [hA]; omega))) with r1 μ1 ⟨rfl, rfl⟩
  rw [hA]
  light_call (a1sKPow17_meets h17 _ (e := s * b) (hW _ (by rw [hB]; omega))) with r2 μ2 ⟨rfl, rfl⟩
  rw [hB]
  light_call (srDivNat_meets hD (a := nP) (b := A * B) hB1 (hW _ (by omega)))
    using hDS with r3 μ3 ⟨rfl, rfl⟩
  rw [hQ]
  light_call (paPow2_meets h2 _ (e := u * b) (hW _ (by rw [hC]; omega))) with r4 μ4 ⟨rfl, rfl⟩
  rw [hC]
  light_store DST ((C * (Q + 1) : ℕ) : ℤ)
  light_call (paPow2_meets h2 _ (e := f * b) (hW _ (by rw [hF]; omega))) with r5 μ5 ⟨rfl, rfl⟩
  rw [hF]
  light_store (DST + 1) ((F : ℕ) : ℤ)
  light_call (a1sKPow17_meets h17 _ (e := x * b) (hW _ (by rw [hX]; omega))) with r6 μ6 ⟨rfl, rfl⟩
  rw [hX]
  light_store (DST + 2) ((X : ℕ) : ℤ)
  light_call (a1sKPow17_meets h17 _ (e := ρ * b) (hW _ (by rw [hR]; omega))) with r7 μ7 ⟨rfl, rfl⟩
  rw [hR]
  light_store (DST + 3) ((R : ℕ) : ℤ)
  light_call (a1sKPow17_meets h17 _ (e := g * b) (hW _ (by rw [hG]; omega))) with r8 μ8 ⟨rfl, rfl⟩
  rw [hG]
  light_store (DST + 4) ((G * F : ℕ) : ℤ)
  light_set 0
  refine ⟨fun i hi => ?_, fun y hy => ?_⟩
  · simp only [List.length_map, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [Function.update]
  · simp only [Function.update]
    split_ifs <;> first | rfl | omega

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
# BLDRB a: a generic bound on the block machine run (`ModSr2LayNestedKindRamTuAsASMBldRBa`)

If every instruction of `l` is safe (`sr2lkriOkL W 0 l g`), `0 ≤ W`, the initial block is nonnegative and the cells `< np` are `≤ W`,
and all offsets are `< np`, then the same holds after the run. -/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lkriIns_val_bound {W : ℤ} {g : ℕ → ℤ} (hW : 0 ≤ W) (hg : ∀ x, 0 ≤ g x) (i : Sr2lkriIns)
    (h : i.Ok W (fun a => g a)) : 0 ≤ i.val g ∧ i.val g ≤ W := by
  cases i with
  | cst o c => simp only [Sr2lkriIns.val]; simp only [Sr2lkriIns.Ok] at h; exact ⟨by positivity, h⟩
  | add o a b =>
    simp only [Sr2lkriIns.val]; simp only [Sr2lkriIns.Ok] at h
    have := hg a; have := hg b
    exact ⟨by omega, (le_abs_self _).trans h⟩
  | addc o a c =>
    simp only [Sr2lkriIns.val]; simp only [Sr2lkriIns.Ok] at h
    have := hg a
    exact ⟨by positivity, (le_abs_self _).trans h.2⟩
  | mul o a b =>
    simp only [Sr2lkriIns.val]; simp only [Sr2lkriIns.Ok] at h
    exact ⟨mul_nonneg (hg a) (hg b), (le_abs_self _).trans h⟩
  | mulc o a c =>
    simp only [Sr2lkriIns.val]; simp only [Sr2lkriIns.Ok] at h
    exact ⟨mul_nonneg (hg a) (by positivity), (le_abs_self _).trans h.2⟩
  | minc o a c =>
    simp only [Sr2lkriIns.val]; simp only [Sr2lkriIns.Ok] at h
    exact ⟨le_min (hg a) (by positivity), (min_le_right _ _).trans h⟩
  | div o a b =>
    simp only [Sr2lkriIns.val]; simp only [Sr2lkriIns.Ok] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨by positivity, ?_⟩
    have : (g a).toNat / (g b).toNat ≤ (g a).toNat := Nat.div_le_self _ _
    have h4 : (((g a).toNat : ℕ) : ℤ) = g a := Int.toNat_of_nonneg h1
    have : (((g a).toNat / (g b).toNat : ℕ) : ℤ) ≤ (((g a).toNat : ℕ) : ℤ) := by exact_mod_cast this
    omega
  | cdiv o a b =>
    simp only [Sr2lkriIns.val]; simp only [Sr2lkriIns.Ok] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨by positivity, ?_⟩
    have : ((g a).toNat + (g b).toNat - 1) / (g b).toNat ≤ (g a).toNat + (g b).toNat - 1 :=
      Nat.div_le_self _ _
    have h4 : (((g a).toNat : ℕ) : ℤ) = g a := Int.toNat_of_nonneg h1
    have h5 : (((g b).toNat : ℕ) : ℤ) = g b := Int.toNat_of_nonneg h2
    have : ((((g a).toNat + (g b).toNat - 1) / (g b).toNat : ℕ) : ℤ) ≤
        (((g a).toNat + (g b).toNat - 1 : ℕ) : ℤ) := by exact_mod_cast this
    omega
  | pow2 o a =>
    simp only [Sr2lkriIns.val]; simp only [Sr2lkriIns.Ok] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨by positivity, le_trans ?_ h2⟩
    exact_mod_cast (by omega : 2 ^ (g a).toNat ≤ 2 ^ (g a).toNat + (g a).toNat + 1)
  | log2 o a =>
    simp only [Sr2lkriIns.val]; simp only [Sr2lkriIns.Ok] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨by positivity, ?_⟩
    have h4 : (((g a).toNat : ℕ) : ℤ) = g a := Int.toNat_of_nonneg h1
    have : Nat.log2 (g a).toNat ≤ (g a).toNat := Nat.log2_le_self _
    have : ((Nat.log2 (g a).toNat : ℕ) : ℤ) ≤ (((g a).toNat : ℕ) : ℤ) := by exact_mod_cast this
    omega
  | tab o a l =>
    simp only [Sr2lkriIns.val]; simp only [Sr2lkriIns.Ok] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨by positivity, ?_⟩
    by_cases hm : (g a).toNat < l.length
    · have : l.getD (g a).toNat 0 ∈ l := by
        rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem hm
      exact h2 _ this
    · rw [List.getD_eq_default _ _ (by omega)]; simpa using hW

theorem sr2lkriRun_bound {W : ℤ} {np : ℕ} (hW : 0 ≤ W) :
    ∀ (l : List Sr2lkriIns) (g : ℕ → ℤ), (∀ i ∈ l, i.o < np) → (∀ x, 0 ≤ g x) →
      (∀ x < np, g x ≤ W) → sr2lkriOkL W 0 l g →
      (∀ x, 0 ≤ sr2lkriRun 0 l g x) ∧ ∀ x < np, sr2lkriRun 0 l g x ≤ W
  | [], g, _, h0, h1, _ => ⟨h0, h1⟩
  | i :: t, g, ho, h0, h1, hok => by
    obtain ⟨hi, ht⟩ := hok
    have hv := sr2lkriIns_val_bound hW h0 i (by simpa using hi)
    simp only [sr2lkriRun]
    refine sr2lkriRun_bound hW t _ (fun j hj => ho j (List.mem_cons_of_mem _ hj)) ?_ ?_ ht
    · intro x
      simp only [sr2lkriStep, Function.update]
      split_ifs
      · simpa using hv.1
      · exact h0 x
    · intro x hx
      simp only [sr2lkriStep, Function.update]
      split_ifs
      · simpa using hv.2
      · exact h1 x hx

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
# W16(a) affine kind RAM, E0 mass table: a frameless view calculus (`ModSr2LayAffineKindRamE0MSq`)

Prefix `sr2lake0m`. Family-agnostic. The view calculus `Sr2lakqkSq` (ModSr2LayAffineKindRamQKSp)
keeps every cell below the block and only stores above it. The mass-table writer stores its table
*below* its block, so this file gives the same calculus without the frame: `Sr2lake0mSq`, with
the rules `seq`, `skip`, `ins`, `sub`, `ld`, `st` (on both sides of the block), `ite`, `ieq` and
the counting loop. What the outside memory `ν` becomes is tracked by the postconditions.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Sq0

variable {W : ℤ} {S PB D : ℕ}

/-- Specification on the view `(g, ν)`, without a frame. -/
def Sr2lake0mSq (W : ℤ) (S PB D : ℕ) (p : Sr2lnkreiP) (g ν : ℕ → ℤ) (t : ℕ)
    (P : (ℕ → ℤ) → (ℕ → ℤ) → Prop) : Prop :=
  ∀ μ, Sr2lakqkRep PB D μ g ν →
    Sr2lakqkSp W S PB D 0 p μ t fun μ' => ∃ g' ν', Sr2lakqkRep PB D μ' g' ν' ∧ P g' ν'

theorem sr2lake0m_rep_out {μ g ν : ℕ → ℤ} (h : Sr2lakqkRep PB D μ g ν) {x : ℕ}
    (hx : x < PB ∨ PB + D ≤ x) (v : ℤ) :
    Sr2lakqkRep PB D (Function.update μ x v) g (Function.update ν x v) := by
  refine ⟨fun o ho => ?_, fun y hy => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h.1 o ho
  · by_cases e : y = x
    · subst e; simp
    · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h.2 y hy

theorem sr2lake0m_mono {p : Sr2lnkreiP} {g ν : ℕ → ℤ} {t t' : ℕ}
    {P P' : (ℕ → ℤ) → (ℕ → ℤ) → Prop}
    (h : Sr2lake0mSq W S PB D p g ν t P) (ht : t ≤ t') (hP : ∀ g' ν', P g' ν' → P' g' ν') :
    Sr2lake0mSq W S PB D p g ν t' P' := fun μ hμ =>
  sr2lakqk_sp_mono (h μ hμ) ht fun _ ⟨g', ν', h1, h2⟩ => ⟨g', ν', h1, hP _ _ h2⟩

theorem sr2lake0m_tmono {p : Sr2lnkreiP} {g ν : ℕ → ℤ} {t t' : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (ht : t ≤ t') (h : Sr2lake0mSq W S PB D p g ν t P) :
    Sr2lake0mSq W S PB D p g ν t' P := sr2lake0m_mono h ht fun _ _ h => h

theorem sr2lake0m_seq {p q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t₁ t₂ : ℕ}
    {P₁ P₂ : (ℕ → ℤ) → (ℕ → ℤ) → Prop}
    (hp : Sr2lake0mSq W S PB D p g ν t₁ P₁)
    (hq : ∀ g' ν', P₁ g' ν' → Sr2lake0mSq W S PB D q g' ν' t₂ P₂) :
    Sr2lake0mSq W S PB D (.seq p q) g ν (t₁ + t₂) P₂ := fun μ hμ =>
  sr2lakqk_sp_seq (hp μ hμ) fun _ ⟨g', ν', h1, h2⟩ => hq g' ν' h2 _ h1

theorem sr2lake0m_skip {g ν : ℕ → ℤ} {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (h : P g ν) :
    Sr2lake0mSq W S PB D .skip g ν 0 P := fun _ hμ => sr2lakqk_sp_skip ⟨g, ν, hμ, h⟩

theorem sr2lake0m_ins {i : Sr2lkriIns} {g ν : ℕ → ℤ} {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop}
    (hD : ∀ x ∈ i.offs, x < D) (hok : i.Ok W g) (h : P (Function.update g i.o (i.val g)) ν) :
    Sr2lake0mSq W S PB D (.ins i) g ν (i.T g) P := by
  intro μ hμ
  obtain ⟨e1, e2, e3⟩ := sr2lakqk_ins_G (W := W) i hD hμ.1
  have ho : i.o < D := hD _ (by cases i <;> simp [Sr2lkriIns.offs, Sr2lkriIns.o])
  rw [← e3]
  refine sr2lakqk_sp_ins (by omega) (e2.2 hok) ⟨_, ν, sr2lakqk_rep_blk hμ ho _, ?_⟩
  rw [e1]; exact h

theorem sr2lake0m_sub {o a b : ℕ} {g ν : ℕ → ℤ} {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop}
    (ho : o < D) (ha : a < D) (hb : b < D) (hok : |g a - g b| ≤ W)
    (h : P (Function.update g o (g a - g b)) ν) :
    Sr2lake0mSq W S PB D (.sub o a b) g ν 15 P := by
  intro μ hμ
  rw [← hμ.1 a ha, ← hμ.1 b hb] at hok h
  exact sr2lakqk_sp_sub (by omega) hok ⟨_, ν, sr2lakqk_rep_blk hμ ho _, h⟩

theorem sr2lake0m_ld {o a : ℕ} {g ν : ℕ → ℤ} {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} {x : ℕ}
    (ho : o < D) (ha : a < D) (hx : g a = x) (hS : x < S) (hout : x < PB ∨ PB + D ≤ x)
    (h : P (Function.update g o (ν x)) ν) :
    Sr2lake0mSq W S PB D (.ld o a) g ν 15 P := by
  intro μ hμ
  refine sr2lakqk_sp_ld (by omega) (by rw [hμ.1 a ha]; exact hx) hS
    ⟨_, ν, sr2lakqk_rep_blk hμ ho _, ?_⟩
  rw [hμ.2 x hout]; exact h

theorem sr2lake0m_st {a b : ℕ} {g ν : ℕ → ℤ} {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} {x : ℕ}
    (ha : a < D) (hb : b < D) (hx : g a = x) (hS : x < S) (hout : x < PB ∨ PB + D ≤ x)
    (h : P g (Function.update ν x (g b))) :
    Sr2lake0mSq W S PB D (.st a b) g ν 15 P := by
  intro μ hμ
  have hx' : μ (PB + a) = x := by rw [hμ.1 a ha]; exact hx
  refine ⟨⟨by rw [hx']; positivity, by rw [hx']; exact_mod_cast hS, by
    rw [hx', Int.toNat_natCast]; exact hout⟩, le_rfl, ?_, fun y hy => absurd hy (by omega)⟩
  simp only [sr2lnkreiRun, hx', Int.toNat_natCast]
  refine ⟨g, _, sr2lake0m_rep_out hμ hout _, ?_⟩
  rw [hμ.1 b hb]; exact h

theorem sr2lake0m_ite {a b : ℕ} {p q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (ha : a < D) (hb : b < D)
    (hp : g a < g b → Sr2lake0mSq W S PB D p g ν t P)
    (hq : ¬ g a < g b → Sr2lake0mSq W S PB D q g ν t P) :
    Sr2lake0mSq W S PB D (.ite a b p q) g ν (12 + t) P := by
  intro μ hμ
  refine sr2lakqk_sp_ite (fun hc => hp ?_ μ hμ) (fun hc => hq ?_ μ hμ)
  · rwa [hμ.1 a ha, hμ.1 b hb] at hc
  · rwa [hμ.1 a ha, hμ.1 b hb] at hc

theorem sr2lake0m_ieq {a b : ℕ} {p q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (ha : a < D) (hb : b < D)
    (hp : g a = g b → Sr2lake0mSq W S PB D p g ν t P)
    (hq : ¬ g a = g b → Sr2lake0mSq W S PB D q g ν t P) :
    Sr2lake0mSq W S PB D (.ieq a b p q) g ν (12 + t) P := by
  intro μ hμ
  refine sr2lakqk_sp_ieq (fun hc => hp ?_ μ hμ) (fun hc => hq ?_ μ hμ)
  · rwa [hμ.1 a ha, hμ.1 b hb] at hc
  · rwa [hμ.1 a ha, hμ.1 b hb] at hc

/-- **The counting loop** on the view. -/
theorem sr2lake0m_loop {c n : ℕ} {b : Sr2lnkreiP} {g ν : ℕ → ℤ}
    (I : ℕ → (ℕ → ℤ) → (ℕ → ℤ) → Prop) (tb m : ℕ) (hc : c < D) (hn : n < D) (hm : g n = m)
    (hW : (m : ℤ) + 1 ≤ W) (h0 : I 0 (Function.update g c 0) ν)
    (hs : ∀ j < m, ∀ g' ν', I j g' ν' → g' c = j →
      Sr2lake0mSq W S PB D b g' ν' tb fun g'' ν'' =>
        I (j + 1) (Function.update g'' c ((j : ℤ) + 1)) ν'') :
    Sr2lake0mSq W S PB D (.loop c n b) g ν (30 + m * (tb + 30)) (I m) := by
  intro μ hμ
  refine sr2lakqk_sp_loop (fun j μ' => ∃ g' ν', Sr2lakqkRep PB D μ' g' ν' ∧ I j g' ν') tb m
    (by omega) (by rw [hμ.1 n hn]; exact hm) hW ⟨_, ν, sr2lakqk_rep_blk hμ hc _, h0⟩ ?_
  rintro j hj μ' ⟨g', ν', hr, hI⟩ hcj
  have hg : g' c = j := by rw [← hr.1 c hc]; exact hcj
  exact sr2lakqk_sp_mono (hs j hj g' ν' hI hg μ' hr) le_rfl
    fun _ ⟨g'', ν'', h1, h2⟩ => ⟨_, ν'', sr2lakqk_rep_blk h1 hc _, h2⟩

/-! ## Chaining forms -/

theorem sr2lake0m_ins_then {i : Sr2lkriIns} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (hD : ∀ x ∈ i.offs, x < D) (hok : i.Ok W g)
    (h : Sr2lake0mSq W S PB D q (Function.update g i.o (i.val g)) ν t P) :
    Sr2lake0mSq W S PB D (.seq (.ins i) q) g ν (i.T g + t) P :=
  sr2lake0m_seq (P₁ := fun g' ν' => g' = Function.update g i.o (i.val g) ∧ ν' = ν)
    (sr2lake0m_ins hD hok ⟨rfl, rfl⟩) fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ h

theorem sr2lake0m_sub_then {o a b : ℕ} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (ho : o < D) (ha : a < D) (hb : b < D)
    (hok : |g a - g b| ≤ W)
    (h : Sr2lake0mSq W S PB D q (Function.update g o (g a - g b)) ν t P) :
    Sr2lake0mSq W S PB D (.seq (.sub o a b) q) g ν (15 + t) P :=
  sr2lake0m_seq (P₁ := fun g' ν' => g' = Function.update g o (g a - g b) ∧ ν' = ν)
    (sr2lake0m_sub ho ha hb hok ⟨rfl, rfl⟩) fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ h

theorem sr2lake0m_ld_then {o a : ℕ} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} {x : ℕ} (ho : o < D) (ha : a < D) (hx : g a = x)
    (hS : x < S) (hout : x < PB ∨ PB + D ≤ x)
    (h : Sr2lake0mSq W S PB D q (Function.update g o (ν x)) ν t P) :
    Sr2lake0mSq W S PB D (.seq (.ld o a) q) g ν (15 + t) P :=
  sr2lake0m_seq (P₁ := fun g' ν' => g' = Function.update g o (ν x) ∧ ν' = ν)
    (sr2lake0m_ld ho ha hx hS hout ⟨rfl, rfl⟩) fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ h

theorem sr2lake0m_st_then {a b : ℕ} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} {x : ℕ} (ha : a < D) (hb : b < D) (hx : g a = x)
    (hS : x < S) (hout : x < PB ∨ PB + D ≤ x)
    (h : Sr2lake0mSq W S PB D q g (Function.update ν x (g b)) t P) :
    Sr2lake0mSq W S PB D (.seq (.st a b) q) g ν (15 + t) P :=
  sr2lake0m_seq (P₁ := fun g' ν' => g' = g ∧ ν' = Function.update ν x (g b))
    (sr2lake0m_st ha hb hx hS hout ⟨rfl, rfl⟩) fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ h



end Sq0

end APSPResearch.Modular.SharedRows

end
end

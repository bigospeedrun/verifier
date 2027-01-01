module

public import Submission.M124
public import Submission.M132
public import Submission.M133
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
# Kind RAM library, frame digits: generic expression builders (`ModSr2LayVisKindProjRamFrEx`)

Family-agnostic (prefix `sr2lkrfd`), for the expression language `Sr2lnkrexE`
(ModSr2LayNestedKindRamPeEx) and its calculus `Sr2lnkrexG` (ModSr2LayNestedKindRamPeExG).
Shared by the projected and the affine wFrame. Every builder takes the **env length `n0`** of the
place where it is used; its inputs are given as **levels** `< n0` (bind them with `lett` first),
so the builders never re-evaluate a caller expression in an extended environment.

* `sr2lkrfdModE a b` = `a % b` (`a − (a / b)·b`), `sr2lkrfd_mod`.
* `sr2lkrfdLowE n0 lx le` = `x % 2^e` by a top-down bit fold (no long division: time
  `O(log² x)`), `sr2lkrfd_low`.
* `sr2lkrfdFieldE n0 lx lk lm` = `x / 2^k % 2^m` (`(x % 2^(k+m)) / 2^k`, the quotient is
  `< 2^m`), `sr2lkrfd_field`.
* `sr2lkrfdEncDE n0 lD lK dig` = `sr2itEncD D f K` (Horner over the reversed index; the digit
  expression `dig` reads the copy index `c` at level `n0 + 2`), `sr2lkrfd_encD`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Environment reads -/

theorem sr2lkrfd_gdL {l₁ l₂ : List ℕ} {k : ℕ} (hk : k < l₁.length) :
    (l₁ ++ l₂).getD k 0 = l₁.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem sr2lkrfd_gdR {l₁ l₂ : List ℕ} {n i : ℕ} (hn : l₁.length = n) :
    (l₁ ++ l₂).getD (n + i) 0 = l₂.getD i 0 := by
  subst hn
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-! ## 2. Remainder -/

/-- `a % b` as `a − (a / b) · b`. -/
def sr2lkrfdModE (a b : Sr2lnkrexE) : Sr2lnkrexE := .sub a (.mul (.div a b) b)

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem sr2lkrfd_mod {a b : Sr2lnkrexE} {x y ta tb : ℕ}
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hb : Sr2lnkrexG W S PB D ν b env y tb)
    (hy : 1 ≤ y) (h : ((x + y + 1 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrfdModE a b) env (x % y)
      (2 * ta + 2 * tb + 100 + srDivNatSteps x y) := by
  have hd := Sr2lnkrexG.div ha hb hy h
  have hle : x / y * y ≤ x := Nat.div_mul_le_self x y
  have hxW : (x : ℤ) ≤ W := by have := h; push_cast at this; omega
  have hm := Sr2lnkrexG.mul hd hb ((Nat.cast_le.mpr hle).trans hxW)
  have hs := Sr2lnkrexG.sub ha hm
  rw [show x - x / y * y = x % y by rw [Nat.mod_eq_sub_div_mul]] at hs
  exact hs.mono (by omega)

/-! ## 3. Low bits by a top-down fold -/

/-- The fold body (env `n0 + 5`: `…, x, e, lg` → levels `n0 … n0+2` are `lg` only;
see `sr2lkrfdLowE`). Levels: `n0` = `lg`, `n0 + 1` = `j`, `n0 + 2` = `r`, `n0 + 3` = `2^b`. -/
def sr2lkrfdLowB (n0 : ℕ) : Sr2lnkrexE :=
  .lett (.pow2 (.sub (.v n0) (.v (n0 + 1))))
    (.lt (.v (n0 + 2)) (.v (n0 + 3)) (.v (n0 + 2)) (.sub (.v (n0 + 2)) (.v (n0 + 3))))

/-- `x % 2^e` for `x` at level `lx` and `e` at level `le` (`lx, le < n0`). -/
def sr2lkrfdLowE (n0 lx le : ℕ) : Sr2lnkrexE :=
  .lett (.log2 (.v lx))
    (.red .fold (.sub (.add (.v n0) (.c 1)) (.v le)) (.v lx) (sr2lkrfdLowB n0))

/-- Time bound of `sr2lkrfdLowE`. -/
def sr2lkrfdLowT (x : ℕ) : ℕ := 30 * Nat.log2 x + 400 + (Nat.log2 x + 1) * (30 * Nat.log2 x + 300)

theorem sr2lkrfd_log2_lt (x : ℕ) : x < 2 ^ (Nat.log2 x + 1) := by
  exact Nat.lt_log2_self

theorem sr2lkrfd_pow_log2_le {x : ℕ} (hx : x ≠ 0) : 2 ^ Nat.log2 x ≤ x :=
  Nat.log2_self_le hx

/-- One top-down step: from `x % 2^(b+1)` to `x % 2^b`. -/
theorem sr2lkrfd_low_step (x b : ℕ) :
    (if x % 2 ^ (b + 1) < 2 ^ b then x % 2 ^ (b + 1) else x % 2 ^ (b + 1) - 2 ^ b) = x % 2 ^ b := by
  have h1 : x % 2 ^ (b + 1) % 2 ^ b = x % 2 ^ b :=
    Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (Nat.le_succ b))
  have h2 : x % 2 ^ (b + 1) < 2 ^ b * 2 := by rw [← pow_succ]; exact Nat.mod_lt _ (by positivity)
  generalize x % 2 ^ (b + 1) = r at *
  split_ifs with h
  · rw [← h1, Nat.mod_eq_of_lt h]
  · rw [← h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem sr2lkrfd_low {lx le : ℕ} {xv ev : ℕ} (hlx : lx < env.length) (hle : le < env.length)
    (hx : env.getD lx 0 = xv) (he : env.getD le 0 = ev) (hW : 2 * (xv : ℤ) + 2 ≤ W)
    (heW : (ev : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrfdLowE env.length lx le) env (xv % 2 ^ ev)
      (sr2lkrfdLowT xv) := by
  set n0 := env.length with hn0
  obtain ⟨lg, hlg⟩ : ∃ lg, Nat.log2 xv = lg := ⟨_, rfl⟩
  have hxlt : xv < 2 ^ (lg + 1) := hlg ▸ sr2lkrfd_log2_lt xv
  have hz0 : xv = 0 → lg = 0 := fun h => by subst h; rw [← hlg]; rfl
  have hpw : 0 < xv → 2 ^ lg ≤ xv := fun h => hlg ▸ sr2lkrfd_pow_log2_le h.ne'
  have hlgx : lg + 1 ≤ xv ∨ xv = 0 := by
    rcases Nat.eq_zero_or_pos xv with h | h
    · exact Or.inr h
    · left
      have := hpw h
      have : lg < 2 ^ lg := Nat.lt_two_pow_self
      omega
  have hlgW : ((lg + 1 : ℕ) : ℤ) ≤ W := by
    rcases hlgx with h | h
    · have : ((lg + 1 : ℕ) : ℤ) ≤ (xv : ℤ) := by exact_mod_cast h
      omega
    · have := hz0 h; subst h; subst this; simp at hW ⊢; omega
  have hxW : (xv : ℤ) ≤ W := by omega
  have hW0 : (0 : ℤ) ≤ W := by omega
  -- the bound variable `lg`
  have hL := Sr2lnkrexG.log2 (S := S) (PB := PB) (D := D) (ν := ν)
    (Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hlx (by rw [hx]; exact hxW))
    (by rw [hx]; exact hW)
  rw [hx, hlg] at hL
  suffices hred : Sr2lnkrexG W S PB D ν (.red .fold (.sub (.add (.v n0) (.c 1)) (.v le)) (.v lx)
      (sr2lkrfdLowB n0)) (env ++ [lg]) (xv % 2 ^ ev)
      (15 + 87 + 30 + (lg + 1) * (30 * lg + 300)) by
    refine (Sr2lnkrexG.lett hL hred).mono ?_
    unfold sr2lkrfdLowT; simp only [srLog2Steps] at hL ⊢; rw [hlg]; omega
  set env2 := env ++ [lg] with henv2
  have hl2 : env2.length = n0 + 1 := by simp [henv2, hn0]
  have g_lx : env2.getD lx 0 = xv := by rw [henv2, sr2lkrfd_gdL hlx, hx]
  have g_le : env2.getD le 0 = ev := by rw [henv2, sr2lkrfd_gdL hle, he]
  have g_lg : env2.getD n0 0 = lg := by
    have := sr2lkrfd_gdR (l₂ := [lg]) (i := 0) hn0.symm; simpa [henv2] using this
  -- the count
  have hc := Sr2lnkrexG.sub (Sr2lnkrexG.add (Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := env2) (k := n0) (by omega) (by rw [g_lg]; push_cast at hlgW; omega))
    (Sr2lnkrexG.c (n := 1) (by omega)) (by push_cast at hlgW ⊢; omega))
    (Sr2lnkrexG.v (k := le) (by omega) (by rw [g_le]; exact heW))
  rw [g_lg, g_le] at hc
  have hz := Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env2) (k := lx)
    (by omega) (by rw [g_lx]; exact hxW)
  rw [g_lx] at hz
  set m := lg + 1 - ev with hm
  have hmW : (m : ℤ) + 1 ≤ W := by
    have : m ≤ lg + 1 := by omega
    have : ((m : ℕ) : ℤ) ≤ ((lg + 1 : ℕ) : ℤ) := by exact_mod_cast this
    have : ((lg + 1 : ℕ) : ℤ) + 1 ≤ 2 * (xv : ℤ) + 2 := by
      rcases hlgx with h | h
      · have : ((lg + 1 : ℕ) : ℤ) ≤ (xv : ℤ) := by exact_mod_cast h
        omega
      · have := hz0 h; subst h; subst this; simp
    omega
  have hred := Sr2lnkrexG.red (k := .fold) (b := sr2lkrfdLowB n0)
    (fun j => xv % 2 ^ (lg + 1 - j)) hz hc hmW
    (by simp [Nat.mod_eq_of_lt hxlt]) (tb := 30 * lg + 250) (fun j hj => by
      refine ⟨xv % 2 ^ (lg + 1 - (j + 1)), ?_, by simp [sr2lnkrexCmb], ?_⟩
      · -- the body at `env2 ++ [j, r]`
        set env3 := sr2lnkrexBE .fold env2 j (xv % 2 ^ (lg + 1 - j)) with henv3
        have hl3 : env3.length = n0 + 3 := by simp [henv3, sr2lnkrexBE, hl2]
        have g3 : ∀ k < n0 + 1, env3.getD k 0 = env2.getD k 0 := fun k hk => by
          simp only [henv3, sr2lnkrexBE]; exact sr2lkrfd_gdL (by omega)
        have g_j : env3.getD (n0 + 1) 0 = j := by
          simp only [henv3, sr2lnkrexBE]
          simpa using sr2lkrfd_gdR (l₂ := [j, xv % 2 ^ (lg + 1 - j)]) (i := 0) hl2
        have g_r : env3.getD (n0 + 2) 0 = xv % 2 ^ (lg + 1 - j) := by
          simp only [henv3, sr2lnkrexBE]
          simpa using sr2lkrfd_gdR (l₂ := [j, xv % 2 ^ (lg + 1 - j)]) (i := 1) hl2
        have hr_le : xv % 2 ^ (lg + 1 - j) ≤ xv := Nat.mod_le _ _
        have hrW : ((xv % 2 ^ (lg + 1 - j) : ℕ) : ℤ) ≤ W := by
          have : ((xv % 2 ^ (lg + 1 - j) : ℕ) : ℤ) ≤ (xv : ℤ) := by exact_mod_cast hr_le
          omega
        set b := lg - j with hb
        have hjm : j < lg + 1 - ev := hj
        have hbW : ((2 ^ b + b + 1 : ℕ) : ℤ) ≤ W := by
          rcases Nat.eq_zero_or_pos xv with h0 | h0
          · have := hz0 h0; subst h0
            rw [show b = 0 by omega]; simp at hW ⊢; omega
          · have hpb : 2 ^ b ≤ xv :=
              (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (hpw h0)
            have : ((2 ^ b + b + 1 : ℕ) : ℤ) ≤ 2 * (xv : ℤ) := by
              have : 2 ^ b + b + 1 ≤ 2 * xv := by omega
              exact_mod_cast this
            omega
        have hsub := Sr2lnkrexG.sub
          (Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env3) (k := n0)
            (by omega) (by rw [g3 _ (by omega), g_lg]; push_cast at hlgW; omega))
          (Sr2lnkrexG.v (k := n0 + 1) (by omega) (by rw [g_j]; push_cast at hlgW; omega))
        rw [g3 _ (by omega), g_lg, g_j] at hsub
        have hp := Sr2lnkrexG.pow2 hsub hbW
        have hb30 : 30 * b ≤ 30 * lg := by omega
        suffices hin : Sr2lnkrexG W S PB D ν (.lt (.v (n0 + 2)) (.v (n0 + 3)) (.v (n0 + 2))
            (.sub (.v (n0 + 2)) (.v (n0 + 3)))) (env3 ++ [2 ^ b])
            (xv % 2 ^ (lg + 1 - (j + 1))) 100 by
          exact (Sr2lnkrexG.lett hp hin).mono (by omega)
        set env4 := env3 ++ [2 ^ b] with henv4
        have g4 : ∀ k < n0 + 3, env4.getD k 0 = env3.getD k 0 := fun k hk =>
          sr2lkrfd_gdL (by omega)
        have g_p : env4.getD (n0 + 3) 0 = 2 ^ b := by
          simpa using sr2lkrfd_gdR (l₂ := [2 ^ b]) (i := 0) hl3
        have hvr := Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env4)
          (k := n0 + 2) (by simp [henv4, hl3]) (by rw [g4 _ (by omega), g_r]; exact hrW)
        rw [g4 _ (by omega), g_r] at hvr
        have hvp := Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env4)
          (k := n0 + 3) (by simp [henv4, hl3]) (by rw [g_p]; push_cast at hbW ⊢; omega)
        rw [g_p] at hvp
        have hstep : lg + 1 - (j + 1) = b := by omega
        have hj1 : lg + 1 - j = b + 1 := by omega
        have := Sr2lnkrexG.lt hvr hvp (fun _ => hvr) (fun _ => Sr2lnkrexG.sub hvr hvp)
        rw [hj1, sr2lkrfd_low_step] at this
        rw [hstep]
        refine this.mono ?_
        omega
      · have : ((xv % 2 ^ (lg + 1 - (j + 1)) : ℕ) : ℤ) ≤ (xv : ℤ) := by
          exact_mod_cast Nat.mod_le _ _
        omega)
  have hfin : xv % 2 ^ (lg + 1 - m) = xv % 2 ^ ev := by
    by_cases hev : ev ≤ lg + 1
    · rw [show lg + 1 - m = ev by omega]
    · rw [show lg + 1 - m = lg + 1 by omega, Nat.mod_eq_of_lt hxlt,
        Nat.mod_eq_of_lt (hxlt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  rw [hfin] at hred
  refine hred.mono ?_
  have : m ≤ lg + 1 := by omega
  have : m * (30 * lg + 250 + 50) ≤ (lg + 1) * (30 * lg + 300) :=
    Nat.mul_le_mul this (by omega)
  omega

/-! ## 4. Bit fields -/

/-- `x / 2^k % 2^m` for `x, k, m` at levels `lx, lk, lm < n0`. -/
def sr2lkrfdFieldE (n0 lx lk lm : ℕ) : Sr2lnkrexE :=
  .lett (.add (.v lk) (.v lm)) (.div (sr2lkrfdLowE (n0 + 1) lx n0) (.pow2 (.v lk)))

/-- Time bound of `sr2lkrfdFieldE`. -/
def sr2lkrfdFieldT (x k m : ℕ) : ℕ := sr2lkrfdLowT x + 30 * k + 30 * 2 ^ m + 300

theorem sr2lkrfd_field {lx lk lm : ℕ} {xv kv mv : ℕ} (hlx : lx < env.length)
    (hlk : lk < env.length) (hlm : lm < env.length)
    (hx : env.getD lx 0 = xv) (hk : env.getD lk 0 = kv) (hm : env.getD lm 0 = mv)
    (hW : 2 * (xv : ℤ) + 2 ≤ W) (hkW : ((2 ^ kv + kv + xv + mv + 1 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrfdFieldE env.length lx lk lm) env (xv / 2 ^ kv % 2 ^ mv)
      (sr2lkrfdFieldT xv kv mv) := by
  obtain ⟨P2, hP2⟩ : ∃ P2, 2 ^ kv = P2 := ⟨_, rfl⟩
  have hle : ∀ y : ℕ, y ≤ P2 + kv + xv + mv + 1 → (y : ℤ) ≤ W :=
    fun y hy => (Nat.cast_le.mpr hy).trans (hP2 ▸ hkW)
  have hkmW : ((kv + mv : ℕ) : ℤ) ≤ W := hle _ (by omega)
  have ha := Sr2lnkrexG.add (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (Sr2lnkrexG.v (env := env) hlk (by rw [hk]; exact hle _ (by omega)))
    (Sr2lnkrexG.v (env := env) hlm (by rw [hm]; exact hle _ (by omega))) (by rw [hk, hm]; exact hkmW)
  rw [hk, hm] at ha
  have hl1 : (env ++ [kv + mv]).length = env.length + 1 := by simp
  have g_x : (env ++ [kv + mv]).getD lx 0 = xv := by rw [sr2lkrfd_gdL hlx, hx]
  have g_e : (env ++ [kv + mv]).getD env.length 0 = kv + mv := by
    simpa only [add_zero, List.getD_cons_zero] using sr2lkrfd_gdR (l₁ := env) (l₂ := [kv + mv]) (i := 0) rfl
  have g_k : (env ++ [kv + mv]).getD lk 0 = kv := by rw [sr2lkrfd_gdL hlk, hk]
  have hlow := sr2lkrfd_low (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [kv + mv]) (lx := lx) (le := env.length) (by simp; omega) (by simp)
    g_x g_e hW hkmW
  rw [hl1] at hlow
  have hp := Sr2lnkrexG.pow2 (Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [kv + mv]) (k := lk) (by simp; omega) (by rw [g_k]; exact hle _ (by omega)))
    (by rw [g_k]; exact hle _ (by rw [hP2]; omega))
  rw [g_k] at hp
  have hlt : xv % 2 ^ (kv + mv) ≤ xv := Nat.mod_le _ _
  have hd := Sr2lnkrexG.div hlow hp (Nat.one_le_two_pow) (hle _ (by rw [hP2]; omega))
  have hval : xv % 2 ^ (kv + mv) / 2 ^ kv = xv / 2 ^ kv % 2 ^ mv := by
    rw [pow_add, Nat.mod_mul_right_div_self]
  rw [hval] at hd
  refine (Sr2lnkrexG.lett ha hd).mono ?_
  have hq : srDivNatSteps (xv % 2 ^ (kv + mv)) (2 ^ kv) ≤ 30 * 2 ^ mv + 35 := by
    unfold srDivNatSteps
    rw [hval]
    have : xv / 2 ^ kv % 2 ^ mv < 2 ^ mv := Nat.mod_lt _ (by positivity)
    omega
  unfold sr2lkrfdFieldT
  omega

/-! ## 5. Little-endian digit codes (`sr2itEncD`) by Horner -/

/-- `sr2itEncD D f K` for `D, K` at levels `lD, lK < n0`; the digit expression `dig` reads the
digit index at level `n0 + 2` (levels `n0, n0 + 1` are the loop index and accumulator). -/
def sr2lkrfdEncDE (n0 lD lK : ℕ) (dig : Sr2lnkrexE) : Sr2lnkrexE :=
  .red .fold (.v lK) (.c 0)
    (.lett (.sub (.sub (.v lK) (.c 1)) (.v n0)) (.add (.mul (.v (n0 + 1)) (.v lD)) dig))

/-- Time bound of `sr2lkrfdEncDE`. -/
def sr2lkrfdEncDT (K td : ℕ) : ℕ := 55 + K * (td + 229)

theorem sr2lkrfd_encD_succ (D : ℕ) (g : ℕ → ℕ) : ∀ j : ℕ,
    sr2itEncD D g (j + 1) = g 0 + D * sr2itEncD D (fun c => g (c + 1)) j
  | 0 => by simp [sr2itEncD]
  | j + 1 => by
    rw [sr2itEncD, sr2lkrfd_encD_succ D g j, sr2itEncD]
    ring

theorem sr2lkrfd_encD {lD lK : ℕ} {dig : Sr2lnkrexE} {Dv Kv td : ℕ} {f : ℕ → ℕ}
    (hlD : lD < env.length) (hlK : lK < env.length)
    (hD : env.getD lD 0 = Dv) (hK : env.getD lK 0 = Kv)
    (hf : ∀ c < Kv, f c < Dv) (hDK : ((Dv ^ Kv : ℕ) : ℤ) ≤ W) (hDW : (Dv : ℤ) ≤ W)
    (hKW : (Kv : ℤ) + 1 ≤ W)
    (hdig : ∀ j a c, c < Kv →
      Sr2lnkrexG W S PB D ν dig (env ++ [j, a] ++ [c]) (f c) td) :
    Sr2lnkrexG W S PB D ν (sr2lkrfdEncDE env.length lD lK dig) env (sr2itEncD Dv f Kv)
      (sr2lkrfdEncDT Kv td) := by
  set n0 := env.length with hn0
  have hW0 : (0 : ℤ) ≤ W := by omega
  -- the Horner values
  let H : ℕ → ℕ := fun j => sr2itEncD Dv (fun c => f (c + (Kv - j))) j
  have hH0 : H 0 = 0 := rfl
  have hHs : ∀ j < Kv, H (j + 1) = H j * Dv + f (Kv - 1 - j) := by
    intro j hj
    simp only [H]
    rw [sr2lkrfd_encD_succ]
    have e1 : (fun c => (fun c => f (c + (Kv - (j + 1)))) (c + 1)) = fun c => f (c + (Kv - j)) := by
      funext c; dsimp only; congr 1; omega
    simp only [e1, show 0 + (Kv - (j + 1)) = Kv - 1 - j by omega]
    ring
  have hHlt : ∀ j ≤ Kv, H j < Dv ^ j := fun j hj =>
    sr2itEncD_lt fun c hc => hf _ (by omega)
  have hHK : H Kv = sr2itEncD Dv f Kv := by
    simp only [H, Nat.sub_self, add_zero]
  have hpowmono : ∀ j ≤ Kv, Dv ^ j ≤ Dv ^ Kv := by
    intro j hj
    rcases Nat.eq_zero_or_pos Dv with h0 | h0
    · rcases Nat.eq_zero_or_pos Kv with h1 | h1
      · rw [show j = 0 by omega, h1]
      · exact absurd (hf 0 h1) (by omega)
    · exact Nat.pow_le_pow_right h0 hj
  have hHW : ∀ j ≤ Kv, ((H j : ℕ) : ℤ) ≤ W := fun j hj => by
    have : H j ≤ Dv ^ Kv := ((hHlt j hj).le).trans (hpowmono j hj)
    have : ((H j : ℕ) : ℤ) ≤ ((Dv ^ Kv : ℕ) : ℤ) := by exact_mod_cast this
    omega
  have hz := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 0)
    (by simpa using hW0)
  have hn := Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) hlK
    (by rw [hK]; omega)
  rw [hK] at hn
  have hred := Sr2lnkrexG.red (k := .fold)
    (b := .lett (.sub (.sub (.v lK) (.c 1)) (.v n0)) (.add (.mul (.v (n0 + 1)) (.v lD)) dig))
    H hz hn hKW hH0 (tb := td + 179) (fun j hj => by
      refine ⟨H (j + 1), ?_, by simp [sr2lnkrexCmb], hHW _ (by omega)⟩
      simp only [sr2lnkrexBE]
      have hl2 : (env ++ [j, H j]).length = n0 + 2 := by simp [hn0]
      have g_K : (env ++ [j, H j]).getD lK 0 = Kv := by rw [sr2lkrfd_gdL hlK, hK]
      have g_j : (env ++ [j, H j]).getD n0 0 = j := by
        simpa using sr2lkrfd_gdR (l₁ := env) (l₂ := [j, H j]) (i := 0) hn0.symm
      have hs := Sr2lnkrexG.sub (Sr2lnkrexG.sub (Sr2lnkrexG.v (W := W) (S := S) (PB := PB)
          (D := D) (ν := ν) (env := env ++ [j, H j]) (k := lK) (by simp; omega)
          (by rw [g_K]; omega)) (Sr2lnkrexG.c (n := 1) (by omega)))
        (Sr2lnkrexG.v (k := n0) (by simp [hn0]) (by rw [g_j]; omega))
      rw [g_K, g_j] at hs
      set e3 := env ++ [j, H j] ++ [Kv - 1 - j] with he3
      have g_a : e3.getD (n0 + 1) 0 = H j := by
        rw [he3, sr2lkrfd_gdL (by simp [hn0])]
        simpa using sr2lkrfd_gdR (l₁ := env) (l₂ := [j, H j]) (i := 1) hn0.symm
      have g_D : e3.getD lD 0 = Dv := by
        rw [he3, sr2lkrfd_gdL (by simp; omega), sr2lkrfd_gdL hlD, hD]
      have hmul_le : H j * Dv ≤ H (j + 1) := by rw [hHs j hj]; omega
      have hmW : ((H j * Dv : ℕ) : ℤ) ≤ W :=
        (Nat.cast_le.mpr hmul_le).trans (hHW _ (by omega))
      have hm := Sr2lnkrexG.mul (Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
          (env := e3) (k := n0 + 1) (by simp [he3, hn0]) (by rw [g_a]; exact hHW j hj.le))
        (Sr2lnkrexG.v (k := lD) (by simp [he3]; omega) (by rw [g_D]; exact hDW))
        (by rw [g_a, g_D]; exact hmW)
      rw [g_a, g_D] at hm
      have hadd := Sr2lnkrexG.add hm (hdig j (H j) (Kv - 1 - j) (by omega))
        (by rw [← hHs j hj]; exact hHW _ (by omega))
      rw [← hHs j hj] at hadd
      exact (Sr2lnkrexG.lett hs hadd).mono (by omega))
  rw [hHK] at hred
  exact hred.mono (by unfold sr2lkrfdEncDT; rw [show td + 179 + 50 = td + 229 by omega])

/-! ## 6. Right shift by a sum of bits -/

/-- `x / 2^e` for `x, e` at levels `lx, le < n0`: `Σ_{i < log₂x + 1 − e} bit_{e+i}(x) · 2^i`. -/
def sr2lkrfdShrE (n0 lx le : ℕ) : Sr2lnkrexE :=
  .red .sum (.sub (.add (.log2 (.v lx)) (.c 1)) (.v le)) (.c 0)
    (.lett (.add (.v le) (.v n0))
      (.lett (.c 1) (.mul (sr2lkrfdFieldE (n0 + 3) lx (n0 + 1) (n0 + 2)) (.pow2 (.v n0)))))

/-- Time bound of `sr2lkrfdShrE`. -/
def sr2lkrfdShrT (x : ℕ) : ℕ :=
  30 * Nat.log2 x + 200 + (Nat.log2 x + 1) * (sr2lkrfdLowT x + 90 * Nat.log2 x + 700)

theorem sr2lkrfd_bits_sum : ∀ (M y : ℕ), y < 2 ^ M →
    ∑ i ∈ range M, y / 2 ^ i % 2 * 2 ^ i = y
  | 0, y, h => by simp at h; simp [h]
  | M + 1, y, h => by
    rw [sum_range_succ]
    have hq : y / 2 ^ M < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at h; omega
    have ih := sr2lkrfd_bits_sum M (y % 2 ^ M) (Nat.mod_lt _ (by positivity))
    have hc : ∀ i ∈ range M, y % 2 ^ M / 2 ^ i % 2 * 2 ^ i = y / 2 ^ i % 2 * 2 ^ i := by
      intro i hi
      have hi' := mem_range.1 hi
      congr 1
      rw [show 2 ^ M = 2 ^ i * 2 ^ (M - i) by rw [← pow_add]; congr 1; omega,
        Nat.mod_mul_right_div_self]
      exact Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
    rw [← sum_congr rfl hc, ih, Nat.mod_eq_of_lt hq]
    have := Nat.mod_add_div y (2 ^ M)
    rw [mul_comm] at this
    omega

theorem sr2lkrfd_shr {lx le : ℕ} {xv ev : ℕ} (hlx : lx < env.length) (hle : le < env.length)
    (hx : env.getD lx 0 = xv) (he : env.getD le 0 = ev) (hW : 4 * (xv : ℤ) + 4 ≤ W)
    (heW : (ev : ℤ) + 1 ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lkrfdShrE env.length lx le) env (xv / 2 ^ ev)
      (sr2lkrfdShrT xv) := by
  set n0 := env.length with hn0
  obtain ⟨lg, hlg⟩ : ∃ lg, Nat.log2 xv = lg := ⟨_, rfl⟩
  have hxlt : xv < 2 ^ (lg + 1) := hlg ▸ sr2lkrfd_log2_lt xv
  have hz0 : xv = 0 → lg = 0 := fun h => by subst h; rw [← hlg]; rfl
  have hpw : 0 < xv → 2 ^ lg ≤ xv := fun h => hlg ▸ sr2lkrfd_pow_log2_le h.ne'
  have hlgx : lg + 1 ≤ xv ∨ xv = 0 := by
    rcases Nat.eq_zero_or_pos xv with h | h
    · exact Or.inr h
    · left
      have := hpw h
      have : lg < 2 ^ lg := Nat.lt_two_pow_self
      omega
  have hle' : ∀ y : ℕ, y ≤ 4 * xv + 3 → (y : ℤ) ≤ W := fun y hy => by
    have : (y : ℤ) ≤ 4 * (xv : ℤ) + 3 := by exact_mod_cast hy
    omega
  have hlgW : lg + 2 ≤ 4 * xv + 3 := by rcases hlgx with h | h <;> [omega; (have := hz0 h; omega)]
  -- the count
  have hc := Sr2lnkrexG.sub (Sr2lnkrexG.add (Sr2lnkrexG.log2 (Sr2lnkrexG.v (W := W) (S := S)
      (PB := PB) (D := D) (ν := ν) (env := env) hlx (by rw [hx]; exact hle' _ (by omega)))
      (by rw [hx]; omega)) (Sr2lnkrexG.c (n := 1) (hle' 1 (by omega)))
      (by rw [hx, hlg]; exact hle' _ (by omega)))
    (Sr2lnkrexG.v (k := le) hle (by rw [he]; omega))
  rw [hx, he, hlg] at hc
  set M := lg + 1 - ev with hM
  have hyM : xv / 2 ^ ev < 2 ^ M := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact hxlt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsum := Sr2lnkrexG.sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env)
    (b := .lett (.add (.v le) (.v n0))
      (.lett (.c 1) (.mul (sr2lkrfdFieldE (n0 + 3) lx (n0 + 1) (n0 + 2)) (.pow2 (.v n0)))))
    (fun i => xv / 2 ^ ev / 2 ^ i % 2 * 2 ^ i) hc (hle' _ (by omega) |>.trans' (by omega))
    (tb := sr2lkrfdLowT xv + 90 * lg + 600) (fun i hi => by
      have hiM : i < M := hi
      have hei : ev + i ≤ lg := by omega
      have hpei : 2 ^ (ev + i) ≤ xv ∨ xv = 0 := by
        rcases Nat.eq_zero_or_pos xv with h | h
        · exact Or.inr h
        · exact Or.inl ((Nat.pow_le_pow_right (by norm_num) hei).trans (hpw h))
      have hpi : 2 ^ i ≤ 2 ^ (ev + i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hP : 2 ^ (ev + i) ≤ xv + 1 := by
        rcases hpei with h | h
        · omega
        · have := hz0 h; subst h; subst this
          rw [show ev + i = 0 by omega]; simp
      set e1 := env ++ [i] with he1
      have g1 : ∀ k < n0, e1.getD k 0 = env.getD k 0 := fun k hk => sr2lkrfd_gdL hk
      have g_i : e1.getD n0 0 = i := by
        simpa only [add_zero, List.getD_cons_zero] using
          sr2lkrfd_gdR (l₁ := env) (l₂ := [i]) (i := 0) hn0.symm
      have ha := Sr2lnkrexG.add (Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
          (env := e1) (k := le) (by simp [he1]; omega) (by rw [g1 _ hle, he]; omega))
        (Sr2lnkrexG.v (k := n0) (by simp [he1, hn0]) (by rw [g_i]; exact hle' _ (by omega)))
        (by rw [g1 _ hle, he, g_i]; exact hle' _ (by omega))
      rw [g1 _ hle, he, g_i] at ha
      set e2 := e1 ++ [ev + i] with he2
      have hl2 : e2.length = n0 + 2 := by simp [he2, he1, hn0]
      have hone := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e2)
        (n := 1) (hle' 1 (by omega))
      set e3 := e2 ++ [1] with he3
      have hl3 : e3.length = n0 + 3 := by simp [he3, hl2]
      have g3x : e3.getD lx 0 = xv := by
        rw [he3, sr2lkrfd_gdL (by omega), he2, sr2lkrfd_gdL (by simp [he1]; omega), g1 _ hlx, hx]
      have g3k : e3.getD (n0 + 1) 0 = ev + i := by
        rw [he3, sr2lkrfd_gdL (by omega), he2]
        simpa only [add_zero, List.getD_cons_zero] using
          sr2lkrfd_gdR (l₁ := e1) (l₂ := [ev + i]) (i := 0) (by simp [he1, hn0])
      have g3m : e3.getD (n0 + 2) 0 = 1 := by
        simpa only [add_zero, List.getD_cons_zero] using
          sr2lkrfd_gdR (l₁ := e2) (l₂ := [1]) (i := 0) hl2
      have g3i : e3.getD n0 0 = i := by
        rw [he3, sr2lkrfd_gdL (by omega), he2, sr2lkrfd_gdL (by simp [he1, hn0]), g_i]
      have hf := sr2lkrfd_field (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e3)
        (lx := lx) (lk := n0 + 1) (lm := n0 + 2) (by omega) (by omega) (by omega) g3x g3k g3m
        (by omega) (hle' _ (by omega))
      rw [hl3, pow_one] at hf
      have hp := Sr2lnkrexG.pow2 (Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
          (env := e3) (k := n0) (by omega) (by rw [g3i]; exact hle' _ (by omega)))
        (by rw [g3i]; exact hle' _ (by omega))
      rw [g3i] at hp
      have hbit : xv / 2 ^ (ev + i) % 2 = xv / 2 ^ ev / 2 ^ i % 2 := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]
      have hb2 : xv / 2 ^ (ev + i) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hm := Sr2lnkrexG.mul hf hp (hle' _ (by
        have : xv / 2 ^ (ev + i) % 2 * 2 ^ i ≤ 2 ^ i :=
          (Nat.mul_le_mul_right _ (by omega : xv / 2 ^ (ev + i) % 2 ≤ 1)).trans (one_mul _).le
        omega))
      rw [hbit] at hm
      refine (Sr2lnkrexG.lett ha (Sr2lnkrexG.lett hone hm)).mono ?_
      unfold sr2lkrfdFieldT
      have : 30 * 2 ^ 1 = 60 := by norm_num
      omega)
    (by rw [sr2lkrfd_bits_sum M _ hyM]; exact hle' _ (by
      have : xv / 2 ^ ev ≤ xv := Nat.div_le_self _ _
      omega))
  rw [sr2lkrfd_bits_sum M _ hyM] at hsum
  refine hsum.mono ?_
  unfold sr2lkrfdShrT
  simp only [srLog2Steps]
  rw [hlg]
  have : M * (sr2lkrfdLowT xv + 90 * lg + 600 + 50) ≤
      (lg + 1) * (sr2lkrfdLowT xv + 90 * lg + 700) := Nat.mul_le_mul (by omega) (by omega)
  omega

end G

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
# W16(a) affine kind RAM, wFrame item (c): the slot digits, inner part (`ModSr2LayAffineKindRamFrY`)

Prefix `sr2lakrfy`. The digit expressions of the affine frame (`sr2lakfAcuC/CuC/AbuC`) at one
slot copy `c'`, as a **continuation**: `sr2lakrfyC fin` binds, at env length `23`,

    23 sl  = SL[slb + c']                        (slot block + 1, or 0)
    24 y   = sl = 0 ? Y0[r] : YB[Pn + sl − 1]    (local name)
    25 x   = preF_r y                            (sr2lkrfrPreE)
    26 ac  = x / B % A                           (acuC)
    27 cu  = x % B                               (cuC)

and then runs `fin`. The finals: `v 26` (acu), `v 27` (cu) and `sr2lakrfyAbu` (abu):

    28 key = sl = 0 ? K0[r] : KB[Pn + sl − 1]
    29 o   = ordOf_r key ac cu                   (sr2lkrfrOrdE)
    30 oc  = o < E ? o : 0
       (key·E + oc) % ab                         (long remainder)

Levels read from the outer env: `3 DCX`, `10 r`, `13 slb`, `15 Pn`, `16 A`, `17 B`, `18 E`,
`19 ab`, `22 c'`. The digit context `DCX` holds `SL` at `+7`, `YB` at `+8`, `KB` at `+9`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Expressions -/

/-- Read `DCX[k]` (`DCX` at level 3). -/
def sr2lakrfyP (k : ℕ) : Sr2lnkrexE := ld (add (v 3) (c k))

/-- The slot copy prefix, then `fin` at env length 28. -/
def sr2lakrfyC (Rs : List Sr2IncRec) (Y0 : List ℕ) (fin : Sr2lnkrexE) : Sr2lnkrexE :=
  lett (ld (add (sr2lakrfyP 7) (add (v 13) (v 22)))) <|
  lett (eq (v 23) (c 0) (tab Y0 (v 10)) (ld (add (sr2lakrfyP 8) (add (v 15) (sub (v 23) (c 1)))))) <|
  lett (sr2lkrfrPreE Rs 10 24) <|
  lett (sr2lkrfdModE (Sr2lnkrexE.div (v 25) (v 17)) (v 16)) <|
  lett (sr2lkrfdModE (v 25) (v 17)) fin

/-- The `abu` final (env length 28). -/
def sr2lakrfyAbu (Rs : List Sr2IncRec) (K0 : List ℕ) : Sr2lnkrexE :=
  lett (eq (v 23) (c 0) (tab K0 (v 10)) (ld (add (sr2lakrfyP 9) (add (v 15) (sub (v 23) (c 1)))))) <|
  lett (sr2lkrfrOrdE Rs 10 28 26 27) <|
  lett (Sr2lnkrexE.lt (v 29) (v 18) (v 29) (c 0)) <|
  sr2lnkrexmLmd 31 (add (mul (v 28) (v 18)) (v 30)) (v 19)

/-! ## 2. Values -/

/-- A default record. -/
def sr2lakrfyR0 : Sr2IncRec := ⟨1, 1, 1, 1, [], [], [], []⟩

/-- The record `r` of `Rs`. -/
def sr2lakrfyRec (Rs : List Sr2IncRec) (r : ℕ) : Sr2IncRec := Rs.getD r sr2lakrfyR0

theorem sr2lakrfy_rec_eq {Rs : List Sr2IncRec} {r : ℕ} (h : r < Rs.length) :
    sr2lakrfyRec Rs r = Rs[r] := by
  unfold sr2lakrfyRec; rw [List.getD_eq_getElem _ _ h]

/-- The local name at slot value `sl` (`ybv` = the stored name when `sl ≠ 0`). -/
def sr2lakrfyYv (Y0 : List ℕ) (r sl ybv : ℕ) : ℕ := if sl = 0 then Y0.getD r 0 else ybv

/-- `acuC`, `cuC`. -/
def sr2lakrfyAc (R : Sr2IncRec) (y : ℕ) : ℕ := R.preF y / R.B % R.A
def sr2lakrfyCu (R : Sr2IncRec) (y : ℕ) : ℕ := R.preF y % R.B

/-- The clamped ordinal and `abuC`. -/
def sr2lakrfyOc (R : Sr2IncRec) (key y : ℕ) : ℕ :=
  if R.ordOf key (sr2lakrfyAc R y) (sr2lakrfyCu R y) < R.E then
    R.ordOf key (sr2lakrfyAc R y) (sr2lakrfyCu R y) else 0

def sr2lakrfyAb (R : Sr2IncRec) (ab key y : ℕ) : ℕ := (key * R.E + sr2lakrfyOc R key y) % ab

/-! ## 3. Times and bounds -/

/-- The word bound used throughout (`V` bounds the stored values and the small tables). -/
def sr2lakrfyBw (Rs : List Sr2IncRec) (S V : ℕ) : ℕ := S + 16 * ((V + 2) * (sr2lkrfrM Rs + 2))

/-- The dividend bound of the long remainder (`X` bounds keys, `ab`, `|K0|`; no space term). -/
def sr2lakrfyBx (Rs : List Sr2IncRec) (X : ℕ) : ℕ :=
  16 * (X * sr2lkrfrM Rs + sr2lkrfrM Rs + X + 2)

/-- Time of the prefix (without the final). -/
def sr2lakrfyTc (Rs : List Sr2IncRec) (V : ℕ) : ℕ :=
  1200 + 15 * V + sr2lkrfrPreT Rs + 120 * sr2lkrfrM Rs

/-- Time of the `abu` final. -/
def sr2lakrfyTa (Rs : List Sr2IncRec) (X : ℕ) : ℕ :=
  700 + 15 * X + sr2lkrfrOrdT Rs + sr2lnkrexmLdT (sr2lakrfyBx Rs X) (sr2lakrfyBx Rs X)

/-! ## 4. Env helpers -/

theorem sr2lakrfy_ext {e : List ℕ} {k x : ℕ} (hk : k < e.length) (h : e.getD k 0 = x) (y : ℕ) :
    (e ++ [y]).getD k 0 = x := by rw [sr2lnkrexm_getD_left _ hk, h]

theorem sr2lakrfy_top {e : List ℕ} {n : ℕ} (hn : e.length = n) (y : ℕ) :
    (e ++ [y]).getD n 0 = y := by
  subst hn; simpa using sr2lnkrexm_getD_app e [y] 0

/-! ## 5. The prefix -/

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The slot copy prefix** `sr2lakrfyC fin`. -/
theorem sr2lakrfy_c (Rs : List Sr2IncRec) (Y0 : List ℕ) {fin : Sr2lnkrexE} {e : List ℕ}
    {DCX r slb Pn A B c' SLp YBp slv ybv V X val tf : ℕ}
    (hlen : e.length = 23) (h3 : e.getD 3 0 = DCX) (h10 : e.getD 10 0 = r)
    (h13 : e.getD 13 0 = slb) (h15 : e.getD 15 0 = Pn) (h16 : e.getD 16 0 = A)
    (h17 : e.getD 17 0 = B) (h22 : e.getD 22 0 = c')
    (hrl : r < Rs.length) (hA : A = Rs[r].A) (hB : B = Rs[r].B) (hA0 : 0 < A) (hB0 : 0 < B)
    (hD7 : ν (DCX + 7) = (SLp : ℤ)) (hD8 : ν (DCX + 8) = (YBp : ℤ)) (hDP : DCX + 10 ≤ PB)
    (hsl : ν (SLp + (slb + c')) = (slv : ℤ)) (hslP : SLp + (slb + c') < PB)
    (hyb : slv ≠ 0 → ν (YBp + (Pn + (slv - 1))) = (ybv : ℤ))
    (hybP : slv ≠ 0 → YBp + (Pn + (slv - 1)) < PB) (hPS : PB ≤ S)
    (hV : r ≤ V ∧ slv ≤ V ∧ (slv ≠ 0 → ybv ≤ V) ∧ (∀ x ∈ Y0, x ≤ V) ∧ Y0.length ≤ V)
    (hW : ((sr2lakrfyBw Rs S V : ℕ) : ℤ) ≤ W) (hX : Y0.length ≤ X)
    (hfin : Sr2lnkrexG W S PB D ν fin
      (e ++ [slv] ++ [sr2lakrfyYv Y0 r slv ybv] ++ [Rs[r].preF (sr2lakrfyYv Y0 r slv ybv)] ++
        [sr2lakrfyAc Rs[r] (sr2lakrfyYv Y0 r slv ybv)] ++
        [sr2lakrfyCu Rs[r] (sr2lakrfyYv Y0 r slv ybv)]) val tf) :
    Sr2lnkrexG W S PB D ν (sr2lakrfyC Rs Y0 fin) e val (tf + sr2lakrfyTc Rs X) := by
  obtain ⟨hrV, hslV, hybV, hY0, hY0l⟩ := hV
  set M := sr2lkrfrM Rs with hM
  have hWn : ∀ x : ℕ, x ≤ sr2lakrfyBw Rs S V → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hBw : S + 4 * V + 4 * M + 8 ≤ sr2lakrfyBw Rs S V := by
    unfold sr2lakrfyBw; nlinarith
  have hAM : A ≤ M := by
    rw [hA, hM]; have := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).1 r
    rwa [show (sr2lkrfrTA Rs).getD r 0 = Rs[r].A from sr2lkrfr_map_get _ _ hrl] at this
  have hBM : B ≤ M := by
    rw [hB, hM]; have := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).2.1 r
    rwa [show (sr2lkrfrTB Rs).getD r 0 = Rs[r].B from sr2lkrfr_map_get _ _ hrl] at this
  -- level reads
  have Gv : ∀ {env : List ℕ} {k x : ℕ}, k < env.length → env.getD k 0 = x →
      x ≤ sr2lakrfyBw Rs S V → Sr2lnkrexG W S PB D ν (v k) env x 15 :=
    fun hk hx hb => Sr2lnkrexG.vat hk hx (hWn _ hb)
  have Gc : ∀ {env : List ℕ} {x : ℕ}, x ≤ sr2lakrfyBw Rs S V →
      Sr2lnkrexG W S PB D ν (c x) env x 10 := fun hb => Sr2lnkrexG.c (hWn _ hb)
  have GP : ∀ {env : List ℕ} {k y : ℕ}, 3 < env.length → env.getD 3 0 = DCX → k < 10 →
      ν (DCX + k) = (y : ℤ) → y ≤ sr2lakrfyBw Rs S V →
      Sr2lnkrexG W S PB D ν (sr2lakrfyP k) env y (15 + 10 + 20 + 15) := by
    intro env k y h3' hc hk hy hyb
    exact Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv h3' hc (by omega)) (Gc (by omega)) (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) hy (hWn _ hyb)
  have hSLb : SLp ≤ S := by omega
  -- 23: sl
  have G23 : Sr2lnkrexG W S PB D ν (ld (add (sr2lakrfyP 7) (add (v 13) (v 22)))) e slv
      (60 + (15 + 15 + 20) + 20 + 15) :=
    Sr2lnkrexG.ldv (Sr2lnkrexG.add (GP (by omega) h3 (by norm_num) hD7 (by omega))
      (Sr2lnkrexG.add (Gv (by omega) h13 (by omega)) (Gv (by omega) h22 (by omega))
        (hWn _ (by omega))) (hWn _ (by omega))) (by omega) (Or.inl hslP) hsl (hWn _ (by omega))
  set e1 := e ++ [slv] with he1
  have l1 : e1.length = 24 := by simp [he1, hlen]
  have g1_3 := sr2lakrfy_ext (by omega) h3 slv
  have g1_10 := sr2lakrfy_ext (by omega) h10 slv
  have g1_15 := sr2lakrfy_ext (by omega) h15 slv
  have g1_16 := sr2lakrfy_ext (by omega) h16 slv
  have g1_17 := sr2lakrfy_ext (by omega) h17 slv
  have g1_23 := sr2lakrfy_top hlen slv
  rw [← he1] at g1_3 g1_10 g1_15 g1_16 g1_17 g1_23
  -- 24: y
  set yv := sr2lakrfyYv Y0 r slv ybv with hyv
  have hyvV : yv ≤ V := by
    rw [hyv]; unfold sr2lakrfyYv; split_ifs
    · by_cases hr : r < Y0.length
      · rw [List.getD_eq_getElem _ _ hr]; exact hY0 _ (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    · exact hybV ‹_›
  have G24 : Sr2lnkrexG W S PB D ν
      (eq (v 23) (c 0) (tab Y0 (v 10)) (ld (add (sr2lakrfyP 8) (add (v 15) (sub (v 23) (c 1))))))
      e1 yv (15 + 10 + 12 + max (15 + 15 * (Y0.length + 1)) (60 + (15 + (15 + 10 + 27) + 20) + 20 + 15)) := by
    have h := Sr2lnkrexG.eq (vp := Y0.getD r 0) (vq := ybv)
      (Gv (env := e1) (by omega) g1_23 (by omega)) (Gc (env := e1) (x := 0) (by omega))
      (fun _ => Sr2lnkrexG.tab (Gv (by omega) g1_10 (by omega))
        (fun x hx => hWn _ (by have := hY0 x hx; omega)) (hWn _ (by omega)))
      (fun hne => Sr2lnkrexG.ldv (Sr2lnkrexG.add (GP (by omega) g1_3 (by norm_num) hD8 (by omega))
        (Sr2lnkrexG.add (Gv (by omega) g1_15 (by omega))
          (Sr2lnkrexG.sub (Gv (by omega) g1_23 (by omega)) (Gc (x := 1) (by omega)))
          (hWn _ (by have := hybP hne; omega))) (hWn _ (by have := hybP hne; omega)))
        (by have := hybP hne; omega) (Or.inl (hybP hne)) (hyb hne) (hWn _ (by omega)))
    exact h
  set e2 := e1 ++ [yv] with he2
  have l2 : e2.length = 25 := by simp [he2, l1]
  have g2_10 := sr2lakrfy_ext (by omega) g1_10 yv
  have g2_16 := sr2lakrfy_ext (by omega) g1_16 yv
  have g2_17 := sr2lakrfy_ext (by omega) g1_17 yv
  have g2_24 := sr2lakrfy_top l1 yv
  rw [← he2] at g2_10 g2_16 g2_17 g2_24
  -- 25: x
  have G25 := sr2lkrfr_pre (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Rs (lr := 10) (ly := 24) (r := r) (y := yv)
    (by omega) g2_10 (by omega) g2_24 hrl (hWn _ (by omega))
  set xv := Rs[r].preF yv with hxv
  have hxM : xv ≤ M := by
    rw [hxv]; unfold Sr2IncRec.preF
    by_cases hy : yv < Rs[r].pre.length
    · rw [List.getD_eq_getElem _ _ hy]
      have hFP := sr2lkrfr_mem_all Rs |>.2.2.2.2.2.2.1
      have := sr2lkrfr_ent_le Rs hFP (sr2lkrfrOff (·.pre) Rs r + yv)
      unfold sr2lkrfrFP at this
      rw [sr2lkrfr_flat_get (·.pre) Rs r hrl yv hy, List.getD_eq_getElem _ _ hy] at this
      exact this
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  set e3 := e2 ++ [xv] with he3
  have l3 : e3.length = 26 := by simp [he3, l2]
  have g3_16 := sr2lakrfy_ext (by omega) g2_16 xv
  have g3_17 := sr2lakrfy_ext (by omega) g2_17 xv
  have g3_25 := sr2lakrfy_top l2 xv
  rw [← he3] at g3_16 g3_17 g3_25
  -- 26: ac
  have hxB : xv / B ≤ M := (Nat.div_le_self _ _).trans hxM
  have Gd := Sr2lnkrexG.div (Gv (env := e3) (k := 25) (x := xv) (by omega) g3_25 (by omega))
    (Gv (env := e3) (k := 17) (x := B) (by omega) g3_17 (by omega)) hB0 (hWn _ (by omega))
  have G26 := sr2lkrfd_mod Gd (Gv (env := e3) (k := 16) (x := A) (by omega) g3_16 (by omega)) hA0 (hWn _ (by omega))
  set acv := sr2lakrfyAc Rs[r] yv with hacv
  have hac : xv / B % A = acv := by rw [hacv, hA, hB]; rfl
  rw [hac] at G26
  set e4 := e3 ++ [acv] with he4
  have l4 : e4.length = 27 := by simp [he4, l3]
  have g4_17 := sr2lakrfy_ext (by omega) g3_17 acv
  have g4_25 := sr2lakrfy_ext (by omega) g3_25 acv
  rw [← he4] at g4_17 g4_25
  -- 27: cu
  have G27 := sr2lkrfd_mod (Gv (env := e4) (k := 25) (x := xv) (by omega) g4_25 (by omega))
    (Gv (env := e4) (k := 17) (x := B) (by omega) g4_17 (by omega)) hB0 (hWn _ (by omega))
  set cuv := sr2lakrfyCu Rs[r] yv with hcuv
  have hcu : xv % B = cuv := by rw [hcuv, hB]; rfl
  rw [hcu] at G27
  have H := Sr2lnkrexG.lett G23 (Sr2lnkrexG.lett G24 (Sr2lnkrexG.lett G25
    (Sr2lnkrexG.lett G26 (Sr2lnkrexG.lett G27 hfin))))
  refine H.mono ?_
  have t1 : srDivNatSteps xv B ≤ 30 * M + 35 := by
    unfold srDivNatSteps; have := Nat.div_le_self xv B; omega
  have t2 : srDivNatSteps (xv / B) A ≤ 30 * M + 35 := by
    unfold srDivNatSteps; have := Nat.div_le_self (xv / B) A; omega
  have t4 : max (15 + 15 * (Y0.length + 1)) (60 + (15 + (15 + 10 + 27) + 20) + 20 + 15) ≤
      15 * X + 300 := by omega
  unfold sr2lakrfyTc
  omega

set_option maxHeartbeats 4000000 in
/-- **The `abu` final** `sr2lakrfyAbu` (env length 28, after `sr2lakrfyC`). -/
theorem sr2lakrfy_abu (Rs : List Sr2IncRec) (K0 : List ℕ) {e : List ℕ}
    {DCX r Pn E ab slv yv KBp kbv V X : ℕ}
    (hlen : e.length = 28) (h3 : e.getD 3 0 = DCX) (h10 : e.getD 10 0 = r)
    (h15 : e.getD 15 0 = Pn) (h18 : e.getD 18 0 = E) (h19 : e.getD 19 0 = ab)
    (h23 : e.getD 23 0 = slv) (hrl : r < Rs.length) (h26 : e.getD 26 0 = sr2lakrfyAc Rs[r] yv)
    (h27 : e.getD 27 0 = sr2lakrfyCu Rs[r] yv) (hE : E = Rs[r].E) (hA0 : 0 < Rs[r].A) (hB0 : 0 < Rs[r].B)
    (hab : 1 ≤ ab)
    (hD9 : ν (DCX + 9) = (KBp : ℤ)) (hDP : DCX + 10 ≤ PB)
    (hkb : slv ≠ 0 → ν (KBp + (Pn + (slv - 1))) = (kbv : ℤ))
    (hkbP : slv ≠ 0 → KBp + (Pn + (slv - 1)) < PB) (hPS : PB ≤ S)
    (hV : r ≤ V ∧ slv ≤ V ∧ (slv ≠ 0 → kbv ≤ V) ∧ ab ≤ V ∧ (∀ x ∈ K0, x ≤ V) ∧ K0.length ≤ V)
    (hW : ((sr2lakrfyBw Rs S V : ℕ) : ℤ) ≤ W)
    (hX : K0.length ≤ X ∧ (∀ x ∈ K0, x ≤ X) ∧ (slv ≠ 0 → kbv ≤ X) ∧ ab ≤ X) :
    Sr2lnkrexG W S PB D ν (sr2lakrfyAbu Rs K0) e
      (sr2lakrfyAb Rs[r] ab (sr2lakrfyYv K0 r slv kbv) yv) (sr2lakrfyTa Rs X) := by
  obtain ⟨hK0lX, hK0X, hkbX, habX⟩ := hX
  obtain ⟨hrV, hslV, hkbV, habV, hK0, hK0l⟩ := hV
  set M := sr2lkrfrM Rs with hM
  have hWn : ∀ x : ℕ, x ≤ sr2lakrfyBw Rs S V → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hBw : S + 4 * V + 4 * M + 8 ≤ sr2lakrfyBw Rs S V := by
    unfold sr2lakrfyBw; nlinarith
  have hBw2 : 16 * (V * M + M + V + 2) ≤ sr2lakrfyBw Rs S V := by
    unfold sr2lakrfyBw; nlinarith
  have hAM : Rs[r].A ≤ M := by
    have := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).1 r
    rwa [show (sr2lkrfrTA Rs).getD r 0 = Rs[r].A from sr2lkrfr_map_get _ _ hrl] at this
  have hBM : Rs[r].B ≤ M := by
    have := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).2.1 r
    rwa [show (sr2lkrfrTB Rs).getD r 0 = Rs[r].B from sr2lkrfr_map_get _ _ hrl] at this
  have hEM : E ≤ M := by
    rw [hE]; have := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).2.2.1 r
    rwa [show (sr2lkrfrTE Rs).getD r 0 = Rs[r].E from sr2lkrfr_map_get _ _ hrl] at this
  have hac : sr2lakrfyAc Rs[r] yv < Rs[r].A := Nat.mod_lt _ hA0
  have hcu : sr2lakrfyCu Rs[r] yv < Rs[r].B := Nat.mod_lt _ hB0
  have Gv : ∀ {env : List ℕ} {k x : ℕ}, k < env.length → env.getD k 0 = x →
      x ≤ sr2lakrfyBw Rs S V → Sr2lnkrexG W S PB D ν (v k) env x 15 :=
    fun hk hx hb => Sr2lnkrexG.vat hk hx (hWn _ hb)
  have Gc : ∀ {env : List ℕ} {x : ℕ}, x ≤ sr2lakrfyBw Rs S V →
      Sr2lnkrexG W S PB D ν (c x) env x 10 := fun hb => Sr2lnkrexG.c (hWn _ hb)
  -- 28: key
  set kv := sr2lakrfyYv K0 r slv kbv with hkv
  have hkvV : kv ≤ V := by
    rw [hkv]; unfold sr2lakrfyYv; split_ifs
    · by_cases hr : r < K0.length
      · rw [List.getD_eq_getElem _ _ hr]; exact hK0 _ (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    · exact hkbV ‹_›
  have hkvX : kv ≤ X := by
    rw [hkv]; unfold sr2lakrfyYv; split_ifs
    · by_cases hr : r < K0.length
      · rw [List.getD_eq_getElem _ _ hr]; exact hK0X _ (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    · exact hkbX ‹_›
  have G28 : Sr2lnkrexG W S PB D ν
      (eq (v 23) (c 0) (tab K0 (v 10)) (ld (add (sr2lakrfyP 9) (add (v 15) (sub (v 23) (c 1))))))
      e kv (15 + 10 + 12 + max (15 + 15 * (K0.length + 1)) (60 + (15 + (15 + 10 + 27) + 20) + 20 + 15)) := by
    have h := Sr2lnkrexG.eq (vp := K0.getD r 0) (vq := kbv)
      (Gv (env := e) (k := 23) (x := slv) (by omega) h23 (by omega)) (Gc (env := e) (x := 0) (by omega))
      (fun _ => Sr2lnkrexG.tab (Gv (k := 10) (x := r) (by omega) h10 (by omega))
        (fun x hx => hWn _ (by have := hK0 x hx; omega)) (hWn _ (by omega)))
      (fun hne => Sr2lnkrexG.ldv (Sr2lnkrexG.add
          (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (k := 3) (x := DCX) (by omega) h3 (by omega))
            (Gc (x := 9) (by omega)) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hD9
            (hWn _ (by have := hkbP hne; omega)))
          (Sr2lnkrexG.add (Gv (k := 15) (x := Pn) (by omega) h15 (by have := hkbP hne; omega))
            (Sr2lnkrexG.sub (Gv (k := 23) (x := slv) (by omega) h23 (by omega)) (Gc (x := 1) (by omega)))
            (hWn _ (by have := hkbP hne; omega))) (hWn _ (by have := hkbP hne; omega)))
        (by have := hkbP hne; omega) (Or.inl (hkbP hne)) (hkb hne) (hWn _ (by omega)))
    exact h
  set e1 := e ++ [kv] with he1
  have l1 : e1.length = 29 := by simp [he1, hlen]
  have g1_10 := sr2lakrfy_ext (by omega) h10 kv
  have g1_18 := sr2lakrfy_ext (by omega) h18 kv
  have g1_19 := sr2lakrfy_ext (by omega) h19 kv
  have g1_26 := sr2lakrfy_ext (by omega) h26 kv
  have g1_27 := sr2lakrfy_ext (by omega) h27 kv
  have g1_28 := sr2lakrfy_top hlen kv
  rw [← he1] at g1_10 g1_18 g1_19 g1_26 g1_27 g1_28
  -- 29: ordinal
  have G29 := sr2lkrfr_ord (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Rs (lr := 10) (lk := 28)
    (la := 26) (ls := 27) (r := r) (key := kv) (a := sr2lakrfyAc Rs[r] yv) (s := sr2lakrfyCu Rs[r] yv)
    (by omega) g1_10 (by omega) g1_28 (by omega) g1_26 (by omega) g1_27 hrl hac hcu
    (hWn _ (by omega))
  set ov := Rs[r].ordOf kv (sr2lakrfyAc Rs[r] yv) (sr2lakrfyCu Rs[r] yv) with hov
  have hovW : (ov : ℤ) ≤ W := G29.le
  set e2 := e1 ++ [ov] with he2
  have l2 : e2.length = 30 := by simp [he2, l1]
  have g2_18 := sr2lakrfy_ext (by omega) g1_18 ov
  have g2_19 := sr2lakrfy_ext (by omega) g1_19 ov
  have g2_28 := sr2lakrfy_ext (by omega) g1_28 ov
  have g2_29 := sr2lakrfy_top l1 ov
  rw [← he2] at g2_18 g2_19 g2_28 g2_29
  -- 30: clamped ordinal
  have G30 := Sr2lnkrexG.lt (p := v 29) (q := c 0) (vp := ov) (vq := 0) (tp := 15) (tq := 10)
    (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 29) (by omega) g2_29 hovW)
    (Gv (k := 18) (x := E) (by omega) g2_18 (by omega))
    (fun _ => Sr2lnkrexG.vat (k := 29) (by omega) g2_29 hovW) (fun _ => Gc (by omega))
  set oc := sr2lakrfyOc Rs[r] kv yv with hoc
  have hoc' : (if ov < E then ov else 0) = oc := by rw [hoc, hE]; rfl
  rw [hoc'] at G30
  have hocE : oc ≤ M := by
    rw [← hoc']; split_ifs <;> omega
  set e3 := e2 ++ [oc] with he3
  have l3 : e3.length = 31 := by simp [he3, l2]
  have g3_18 := sr2lakrfy_ext (by omega) g2_18 oc
  have g3_19 := sr2lakrfy_ext (by omega) g2_19 oc
  have g3_28 := sr2lakrfy_ext (by omega) g2_28 oc
  have g3_30 := sr2lakrfy_top l2 oc
  rw [← he3] at g3_18 g3_19 g3_28 g3_30
  -- the long remainder
  have hkE : kv * E ≤ V * M := Nat.mul_le_mul hkvV hEM
  have Ga := Sr2lnkrexG.add (Sr2lnkrexG.mul (Gv (k := 28) (x := kv) (by omega) g3_28 (by omega))
      (Gv (k := 18) (x := E) (by omega) g3_18 (by omega)) (hWn _ (by omega)))
    (Gv (k := 30) (x := oc) (by omega) g3_30 (by omega)) (hWn _ (by omega))
  have Gb := Gv (env := e3 ++ [kv * E + oc]) (k := 19) (x := ab) (by simp [l3])
    (sr2lakrfy_ext (by omega) g3_19 _) (by omega)
  have G31 := Sr2lnkrexG.lmd l3 Ga Gb hab (hWn _ (by omega))
  have hval : (kv * E + oc) % ab = sr2lakrfyAb Rs[r] ab kv yv := by
    unfold sr2lakrfyAb; rw [← hE]
  rw [hval] at G31
  have H := Sr2lnkrexG.lett G28 (Sr2lnkrexG.lett G29 (Sr2lnkrexG.lett G30 G31))
  refine H.mono ?_
  have hkEX : kv * E ≤ X * M := Nat.mul_le_mul hkvX hEM
  have hBx : 16 * (X * M + M + X + 2) = sr2lakrfyBx Rs X := rfl
  have hLd := sr2lnkrexm_ldT_mono (x := kv * E + oc) (y := ab) (X := sr2lakrfyBx Rs X)
    (Y := sr2lakrfyBx Rs X) (by omega) (by omega)
  have t4 : max (15 + 15 * (K0.length + 1)) (60 + (15 + (15 + 10 + 27) + 20) + 20 + 15) ≤
      15 * X + 300 := by omega
  unfold sr2lakrfyTa
  omega

end G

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
# W16(a) affine kind RAM, wFrame item (c): the digit expressions, outer part (`ModSr2LayAffineKindRamFrYh`)

Prefix `sr2lakrfy`. The full digit expressions for the two-index fill `sr2lkrf2_meets`
(ModSr2LayVisKindProjRamFrLp; env `[nc, OUT, PB, DCX, i]`, `i = s·G + g`, row counters at
`DCX`, `DCX + 1`). The **digit context** `DCX`:

    0 l₁   1 l₂   2 G   3 nP   4 nB   5 GRC   6 KK   7 SL   8 YB   9 KB   10 POOL

The head `sr2lakrfyH don body` binds

     5 l₁   6 l₂   7 G   8 s = i / G   9 g = i − s·G   10 r = GRC[g]   11 kk = KK[g]   12 nB
    13 slb = (s·nB + g)·nB   14 a = (don ? POOL[l₂] : l₂)   15 Pn = (l₁·nP + a)·nB
    16 A_r  17 B_r  18 E_r  19 Ab[r]

and the three digit expressions run `sr2itEncD` over the `kk` copies (`sr2lkrfdEncDE`, digit at
level 22) with the slot prefix `sr2lakrfyC` (ModSr2LayAffineKindRamFrY).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The head, levels 5–12. -/
def sr2lakrfyH1 (body : Sr2lnkrexE) : Sr2lnkrexE :=
  lett (sr2lakrfyP 0) <| lett (sr2lakrfyP 1) <| lett (sr2lakrfyP 2) <|
  lett (Sr2lnkrexE.div (v 4) (v 7)) <| lett (sub (v 4) (mul (v 8) (v 7))) <|
  lett (ld (add (sr2lakrfyP 5) (v 9))) <| lett (ld (add (sr2lakrfyP 6) (v 9))) <|
  lett (sr2lakrfyP 4) body

/-- The head, levels 13–19. -/
def sr2lakrfyH2 (Rs : List Sr2IncRec) (Ab : List ℕ) (don : Bool) (body : Sr2lnkrexE) :
    Sr2lnkrexE :=
  lett (mul (add (mul (v 8) (v 12)) (v 9)) (v 12)) <|
  lett (if don then ld (add (sr2lakrfyP 10) (v 6)) else v 6) <|
  lett (mul (add (mul (v 5) (sr2lakrfyP 3)) (v 14)) (v 12)) <|
  lett (tab (sr2lkrfrTA Rs) (v 10)) <| lett (tab (sr2lkrfrTB Rs) (v 10)) <|
  lett (tab (sr2lkrfrTE Rs) (v 10)) <| lett (tab Ab (v 10)) body

/-- **The digit expressions**: `acu` (`kind 0`), `cu` (`kind 1`), `abu` (`kind 2`). -/
def sr2lakrfyE (Rs : List Sr2IncRec) (Y0 K0 Ab : List ℕ) : ℕ → Sr2lnkrexE
  | 0 => sr2lakrfyH1 (sr2lakrfyH2 Rs Ab false (sr2lkrfdEncDE 20 16 11 (sr2lakrfyC Rs Y0 (v 26))))
  | 1 => sr2lakrfyH1 (sr2lakrfyH2 Rs Ab false (sr2lkrfdEncDE 20 17 11 (sr2lakrfyC Rs Y0 (v 27))))
  | _ => sr2lakrfyH1 (sr2lakrfyH2 Rs Ab true
      (sr2lkrfdEncDE 20 19 11 (sr2lakrfyC Rs Y0 (sr2lakrfyAbu Rs K0))))


section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The head, levels 5–12.** -/
theorem sr2lakrfy_h1 (Rs : List Sr2IncRec) {body : Sr2lnkrexE}
    {nc OUT DCX i l₁ l₂ G nB GRCp KKp r kk t V val tb : ℕ}
    (hD0 : ν DCX = (l₁ : ℤ)) (hD1 : ν (DCX + 1) = (l₂ : ℤ)) (hD2 : ν (DCX + 2) = (G : ℤ))
    (hD4 : ν (DCX + 4) = (nB : ℤ)) (hD5 : ν (DCX + 5) = (GRCp : ℤ))
    (hD6 : ν (DCX + 6) = (KKp : ℤ)) (hDP : DCX + 11 ≤ PB) (hPS : PB ≤ S)
    (hG : 1 ≤ G) (hit : i / G < t)
    (hr : ν (GRCp + i % G) = (r : ℤ)) (hrP : GRCp + i % G < PB)
    (hk : ν (KKp + i % G) = (kk : ℤ)) (hkP : KKp + i % G < PB)
    (hV : nc ≤ S ∧ OUT ≤ S ∧ i ≤ V ∧ l₁ ≤ V ∧ l₂ ≤ V ∧ G ≤ V ∧ nB ≤ V ∧ r ≤ V ∧ kk ≤ V ∧ t ≤ V)
    (hW : ((sr2lakrfyBw Rs S V : ℕ) : ℤ) ≤ W)
    (hbody : Sr2lnkrexG W S PB D ν body
      [nc, OUT, PB, DCX, i, l₁, l₂, G, i / G, i % G, r, kk, nB] val tb) :
    Sr2lnkrexG W S PB D ν (sr2lakrfyH1 body) [nc, OUT, PB, DCX, i] val
      (tb + 1500 + 30 * t) := by
  obtain ⟨hnc, hOUT, hi, hl1, hl2, hGV, hnB, hrV, hkV, htV⟩ := hV
  set M := sr2lkrfrM Rs with hM
  have hWn : ∀ x : ℕ, x ≤ sr2lakrfyBw Rs S V → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hBw : S + 4 * V + 4 * M + 8 ≤ sr2lakrfyBw Rs S V := by
    unfold sr2lakrfyBw; nlinarith
  have Gv : ∀ {env : List ℕ} {k x : ℕ}, k < env.length → env.getD k 0 = x →
      x ≤ sr2lakrfyBw Rs S V → Sr2lnkrexG W S PB D ν (v k) env x 15 :=
    fun hk hx hb => Sr2lnkrexG.vat hk hx (hWn _ hb)
  have Gc : ∀ {env : List ℕ} {x : ℕ}, x ≤ sr2lakrfyBw Rs S V →
      Sr2lnkrexG W S PB D ν (c x) env x 10 := fun hb => Sr2lnkrexG.c (hWn _ hb)
  have GP : ∀ {env : List ℕ} {k y : ℕ}, 3 < env.length → env.getD 3 0 = DCX → k < 11 →
      ν (DCX + k) = (y : ℤ) → y ≤ sr2lakrfyBw Rs S V →
      Sr2lnkrexG W S PB D ν (sr2lakrfyP k) env y (15 + 10 + 20 + 15) := by
    intro env k y h3' hc hk hy hyb
    exact Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv h3' hc (by omega)) (Gc (by omega)) (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) hy (hWn _ hyb)
  have hGRb : GRCp ≤ S := by omega
  have hKKb : KKp ≤ S := by omega
  have hmod : i - i / G * G = i % G := (Nat.mod_eq_sub_div_mul).symm
  have hdl : i / G * G ≤ i := Nat.div_mul_le_self i G
  have hdi : i / G ≤ i := Nat.div_le_self i G
  -- the eight bindings, innermost first
  have B12 := Sr2lnkrexG.lett
    (GP (env := [nc, OUT, PB, DCX, i, l₁, l₂, G, i / G, i % G, r, kk]) (k := 4) (y := nB)
      (by simp) rfl (by norm_num) hD4 (by omega)) hbody
  have B11 := Sr2lnkrexG.lett
    (Sr2lnkrexG.ldv (env := [nc, OUT, PB, DCX, i, l₁, l₂, G, i / G, i % G, r])
      (Sr2lnkrexG.add (GP (k := 6) (y := KKp) (by simp) rfl (by norm_num) hD6 (by omega))
        (Gv (k := 9) (x := i % G) (by simp) rfl (by have := Nat.mod_le i G; omega))
        (hWn _ (by omega))) (by omega) (Or.inl hkP) hk (hWn _ (by omega))) B12
  have B10 := Sr2lnkrexG.lett
    (Sr2lnkrexG.ldv (env := [nc, OUT, PB, DCX, i, l₁, l₂, G, i / G, i % G])
      (Sr2lnkrexG.add (GP (k := 5) (y := GRCp) (by simp) rfl (by norm_num) hD5 (by omega))
        (Gv (k := 9) (x := i % G) (by simp) rfl (by have := Nat.mod_le i G; omega))
        (hWn _ (by omega))) (by omega) (Or.inl hrP) hr (hWn _ (by omega))) B11
  have G9 := Sr2lnkrexG.sub (env := [nc, OUT, PB, DCX, i, l₁, l₂, G, i / G])
    (Gv (k := 4) (x := i) (by simp) rfl (by omega))
    (Sr2lnkrexG.mul (Gv (k := 8) (x := i / G) (by simp) rfl (by omega))
      (Gv (k := 7) (x := G) (by simp) rfl (by omega)) (hWn _ (by omega)))
  rw [hmod] at G9
  have B9 := Sr2lnkrexG.lett G9 B10
  have B8 := Sr2lnkrexG.lett
    (Sr2lnkrexG.div (env := [nc, OUT, PB, DCX, i, l₁, l₂, G])
      (Gv (k := 4) (x := i) (by simp) rfl (by omega)) (Gv (k := 7) (x := G) (by simp) rfl (by omega))
      hG (hWn _ (by omega))) B9
  have B7 := Sr2lnkrexG.lett
    (GP (env := [nc, OUT, PB, DCX, i, l₁, l₂]) (k := 2) (y := G) (by simp) rfl (by norm_num) hD2
      (by omega)) B8
  have B6 := Sr2lnkrexG.lett
    (GP (env := [nc, OUT, PB, DCX, i, l₁]) (k := 1) (y := l₂) (by simp) rfl (by norm_num) hD1
      (by omega)) B7
  have B5 := Sr2lnkrexG.lett
    (GP (env := [nc, OUT, PB, DCX, i]) (k := 0) (y := l₁) (by simp) rfl (by norm_num)
      (by simpa using hD0) (by omega)) B6
  refine B5.mono ?_
  have : srDivNatSteps i G ≤ 30 * t + 35 := by unfold srDivNatSteps; omega
  omega

/-- The point of a point row: `a = l₂`. -/
theorem sr2lakrfy_aP {env : List ℕ} {l₂ B0 : ℕ} (h6 : 6 < env.length) (hl : env.getD 6 0 = l₂)
    (hB : l₂ ≤ B0) (hW : (B0 : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (if false then ld (add (sr2lakrfyP 10) (v 6)) else v 6) env l₂ 200 :=
  (Sr2lnkrexG.vat h6 hl (le_trans (by exact_mod_cast hB) hW)).mono (by norm_num)

/-- The point of a donor row: `a = POOL[l₂]`. -/
theorem sr2lakrfy_aD {env : List ℕ} {DCX l₂ POOLp av B0 : ℕ} (h3 : 3 < env.length)
    (hc : env.getD 3 0 = DCX) (h6 : 6 < env.length) (hl : env.getD 6 0 = l₂)
    (hD10 : ν (DCX + 10) = (POOLp : ℤ)) (hDP : DCX + 11 ≤ PB)
    (hpool : ν (POOLp + l₂) = (av : ℤ)) (hpP : POOLp + l₂ < PB) (hPS : PB ≤ S)
    (hB : S + av ≤ B0) (hW : (B0 : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (if true then ld (add (sr2lakrfyP 10) (v 6)) else v 6) env av 200 := by
  have hWn : ∀ x : ℕ, x ≤ B0 → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hW
  rw [if_pos rfl]
  have a1 : DCX + 10 < S := by omega
  have a2 : POOLp + l₂ < S := by omega
  have G1 := Sr2lnkrexG.ldv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (x := DCX + 10)
    (Sr2lnkrexG.add (Sr2lnkrexG.vat h3 hc (hWn DCX (by omega)))
      (Sr2lnkrexG.c (n := 10) (hWn 10 (by omega))) (hWn (DCX + 10) (by omega))) a1
    (Or.inl (by omega)) hD10 (hWn POOLp (by omega))
  have G2 := Sr2lnkrexG.ldv (x := POOLp + l₂)
    (Sr2lnkrexG.add G1 (Sr2lnkrexG.vat h6 hl (hWn l₂ (by omega))) (hWn (POOLp + l₂) (by omega)))
    a2 (Or.inl hpP) hpool (hWn av (by omega))
  exact G2.mono (by norm_num)

set_option maxHeartbeats 4000000 in
/-- **The head, levels 13–19.** -/
theorem sr2lakrfy_h2 (Rs : List Sr2IncRec) (Ab : List ℕ) (don : Bool) {body : Sr2lnkrexE}
    {nc OUT DCX i l₁ l₂ G sv gv r kk nB nP av V X val tb : ℕ}
    (hD3 : ν (DCX + 3) = (nP : ℤ)) (hDP : DCX + 11 ≤ PB) (hPS : PB ≤ S) (hnB : 1 ≤ nB)
    (hrl : r < Rs.length)
    (ha : Sr2lnkrexG W S PB D ν (if don then ld (add (sr2lakrfyP 10) (v 6)) else v 6)
      [nc, OUT, PB, DCX, i, l₁, l₂, G, sv, gv, r, kk, nB, (sv * nB + gv) * nB] av 200)
    (hslb : (sv * nB + gv) * nB ≤ S) (hPn : (l₁ * nP + av) * nB ≤ S)
    (hV : nc ≤ S ∧ OUT ≤ S ∧ i ≤ V ∧ l₁ ≤ V ∧ l₂ ≤ V ∧ G ≤ V ∧ sv ≤ V ∧ gv ≤ V ∧ r ≤ V ∧
      kk ≤ V ∧ nB ≤ V ∧ nP ≤ V ∧ (∀ x ∈ Ab, x ≤ V) ∧ Ab.length ≤ V)
    (hW : ((sr2lakrfyBw Rs S V : ℕ) : ℤ) ≤ W) (hX : Ab.length ≤ X)
    (hbody : Sr2lnkrexG W S PB D ν body
      [nc, OUT, PB, DCX, i, l₁, l₂, G, sv, gv, r, kk, nB, (sv * nB + gv) * nB, av,
        (l₁ * nP + av) * nB, Rs[r].A, Rs[r].B, Rs[r].E, Ab.getD r 0] val tb) :
    Sr2lnkrexG W S PB D ν (sr2lakrfyH2 Rs Ab don body)
      [nc, OUT, PB, DCX, i, l₁, l₂, G, sv, gv, r, kk, nB] val
      (tb + 1000 + 3 * sr2lkrfrTT Rs + 15 * X) := by
  obtain ⟨hnc, hOUT, hi, hl1, hl2, hGV, hsV, hgV, hrV, hkV, hnBV, hnPV, hAb, hAbl⟩ := hV
  set M := sr2lkrfrM Rs with hM
  have hWn : ∀ x : ℕ, x ≤ sr2lakrfyBw Rs S V → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hBw : S + 4 * V + 4 * M + 8 ≤ sr2lakrfyBw Rs S V := by
    unfold sr2lakrfyBw; nlinarith
  have hMW : (M : ℤ) ≤ W := hWn _ (by omega)
  have Gv : ∀ {env : List ℕ} {k x : ℕ}, k < env.length → env.getD k 0 = x →
      x ≤ sr2lakrfyBw Rs S V → Sr2lnkrexG W S PB D ν (v k) env x 15 :=
    fun hk hx hb => Sr2lnkrexG.vat hk hx (hWn _ hb)
  have Gc : ∀ {env : List ℕ} {x : ℕ}, x ≤ sr2lakrfyBw Rs S V →
      Sr2lnkrexG W S PB D ν (c x) env x 10 := fun hb => Sr2lnkrexG.c (hWn _ hb)
  obtain ⟨hA, hB, hE, -, -, -, -, -, -, -⟩ := sr2lkrfr_mem_all Rs
  have hsn : sv * nB + gv ≤ (sv * nB + gv) * nB := Nat.le_mul_of_pos_right _ hnB
  have hs1 : sv * nB ≤ sv * nB + gv := Nat.le_add_right _ _
  have hp1 : l₁ * nP + av ≤ (l₁ * nP + av) * nB := Nat.le_mul_of_pos_right _ hnB
  have hp2 : l₁ * nP ≤ l₁ * nP + av := Nat.le_add_right _ _
  set slb := (sv * nB + gv) * nB with hslbd
  set Pn := (l₁ * nP + av) * nB with hPnd
  have B19 := Sr2lnkrexG.lett
    (Sr2lnkrexG.tab (env := [nc, OUT, PB, DCX, i, l₁, l₂, G, sv, gv, r, kk, nB, slb, av, Pn,
        Rs[r].A, Rs[r].B, Rs[r].E])
      (Gv (k := 10) (x := r) (by simp) rfl (by omega)) (l := Ab)
      (fun x hx => hWn _ (by have := hAb x hx; omega)) (hWn _ (by omega))) hbody
  have B18 := Sr2lnkrexG.lett
    (sr2lkrfr_fld (env := [nc, OUT, PB, DCX, i, l₁, l₂, G, sv, gv, r, kk, nB, slb, av, Pn,
        Rs[r].A, Rs[r].B]) (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Rs hE (lr := 10) (r := r)
      (by simp) rfl hrl (hWn _ (by omega)) hMW) B19
  have B17 := Sr2lnkrexG.lett
    (sr2lkrfr_fld (env := [nc, OUT, PB, DCX, i, l₁, l₂, G, sv, gv, r, kk, nB, slb, av, Pn,
        Rs[r].A]) (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Rs hB (lr := 10) (r := r)
      (by simp) rfl hrl (hWn _ (by omega)) hMW) B18
  have B16 := Sr2lnkrexG.lett
    (sr2lkrfr_fld (env := [nc, OUT, PB, DCX, i, l₁, l₂, G, sv, gv, r, kk, nB, slb, av, Pn])
      (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Rs hA (lr := 10) (r := r)
      (by simp) rfl hrl (hWn _ (by omega)) hMW) B17
  have GP3 : Sr2lnkrexG W S PB D ν (sr2lakrfyP 3)
      [nc, OUT, PB, DCX, i, l₁, l₂, G, sv, gv, r, kk, nB, slb, av] nP (15 + 10 + 20 + 15) :=
    Sr2lnkrexG.ldv (Sr2lnkrexG.add (Gv (k := 3) (x := DCX) (by simp) rfl (by omega))
      (Gc (x := 3) (by omega)) (hWn _ (by omega))) (by omega) (Or.inl (by omega)) hD3 (hWn _ (by omega))
  have B15 := Sr2lnkrexG.lett
    (Sr2lnkrexG.mul (Sr2lnkrexG.add (Sr2lnkrexG.mul (Gv (k := 5) (x := l₁) (by simp) rfl (by omega))
        GP3 (hWn _ (by omega))) (Gv (k := 14) (x := av) (by simp) rfl (by omega)) (hWn _ (by omega)))
      (Gv (k := 12) (x := nB) (by simp) rfl (by omega)) (hWn _ (by omega))) B16
  have B14 := Sr2lnkrexG.lett ha B15
  have B13 := Sr2lnkrexG.lett
    (Sr2lnkrexG.mul (env := [nc, OUT, PB, DCX, i, l₁, l₂, G, sv, gv, r, kk, nB])
      (Sr2lnkrexG.add (Sr2lnkrexG.mul (Gv (k := 8) (x := sv) (by simp) rfl (by omega))
        (Gv (k := 12) (x := nB) (by simp) rfl (by omega)) (hWn _ (by omega)))
        (Gv (k := 9) (x := gv) (by simp) rfl (by omega)) (hWn _ (by omega)))
      (Gv (k := 12) (x := nB) (by simp) rfl (by omega)) (hWn _ (by omega))) B14
  refine B13.mono ?_
  omega

end G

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
# W16(a) affine kind RAM, wFrame item (c): the digit expressions, values (`ModSr2LayAffineKindRamFrYe`)

Prefix `sr2lakrfy`. `sr2lakrfy_hd` assembles head + Horner; `sr2lakrfy_e0/e1/e2` give the value
of the three digit expressions `sr2lakrfyE … k` (`acu`, `cu`, `abu`) at the env
`[nc, OUT, PB, DCX, i]` of the two-index fill:

    sr2itEncD Dv (sr2lakrfyDig Rs Y0 K0 Ab k slf ybf kbf r slb Pn) kk

with `slf`, `ybf`, `kbf` the contents of the SL, YB, KB tables (`slb = (s·nB+g)·nB`,
`Pn = (l₁·nP+a)·nB`, `s = i / G`, `g = i % G`, `r = GRC[g]`, `kk = KK[g]`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The slot value of copy `c'`. -/
def sr2lakrfySlv (slf : ℕ → ℕ) (slb c' : ℕ) : ℕ := slf (slb + c')

/-- The local name of copy `c'`. -/
def sr2lakrfyYc (Y0 : List ℕ) (slf ybf : ℕ → ℕ) (r slb Pn c' : ℕ) : ℕ :=
  sr2lakrfyYv Y0 r (sr2lakrfySlv slf slb c') (ybf (Pn + (sr2lakrfySlv slf slb c' - 1)))

/-- **The digit of copy `c'`** of kind `k`. -/
def sr2lakrfyDig (Rs : List Sr2IncRec) (Y0 K0 Ab : List ℕ) (k : ℕ) (slf ybf kbf : ℕ → ℕ)
    (r slb Pn : ℕ) (c' : ℕ) : ℕ :=
  match k with
  | 0 => sr2lakrfyAc (sr2lakrfyRec Rs r) (sr2lakrfyYc Y0 slf ybf r slb Pn c')
  | 1 => sr2lakrfyCu (sr2lakrfyRec Rs r) (sr2lakrfyYc Y0 slf ybf r slb Pn c')
  | _ => sr2lakrfyAb (sr2lakrfyRec Rs r) (Ab.getD r 0)
      (sr2lakrfyYv K0 r (sr2lakrfySlv slf slb c') (kbf (Pn + (sr2lakrfySlv slf slb c' - 1))))
      (sr2lakrfyYc Y0 slf ybf r slb Pn c')

/-- The digit radix of kind `k`. -/
def sr2lakrfyDv (Rs : List Sr2IncRec) (Ab : List ℕ) (k r : ℕ) : ℕ :=
  match k with
  | 0 => (sr2lakrfyRec Rs r).A
  | 1 => (sr2lakrfyRec Rs r).B
  | _ => Ab.getD r 0

/-- **Time of one digit entry** (`kk ≤ V`). -/
def sr2lakrfyTe (Rs : List Sr2IncRec) (X t : ℕ) : ℕ :=
  2600 + 30 * t + 3 * sr2lkrfrTT Rs + 15 * X +
    (55 + X * (sr2lakrfyTc Rs X + sr2lakrfyTa Rs X + 15 + 229))

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **Head and Horner.** -/
theorem sr2lakrfy_hd (Rs : List Sr2IncRec) (Ab : List ℕ) (don : Bool) {dig : Sr2lnkrexE}
    {lD : ℕ} {nc OUT DCX i l₁ l₂ G nB nP GRCp KKp r kk av t V X Dv td : ℕ} {f : ℕ → ℕ}
    (hD0 : ν DCX = (l₁ : ℤ)) (hD1 : ν (DCX + 1) = (l₂ : ℤ)) (hD2 : ν (DCX + 2) = (G : ℤ))
    (hD3 : ν (DCX + 3) = (nP : ℤ))
    (hD4 : ν (DCX + 4) = (nB : ℤ)) (hD5 : ν (DCX + 5) = (GRCp : ℤ))
    (hD6 : ν (DCX + 6) = (KKp : ℤ)) (hDP : DCX + 11 ≤ PB) (hPS : PB ≤ S)
    (hG : 1 ≤ G) (hit : i / G < t) (hnB : 1 ≤ nB)
    (hr : ν (GRCp + i % G) = (r : ℤ)) (hrP : GRCp + i % G < PB)
    (hk : ν (KKp + i % G) = (kk : ℤ)) (hkP : KKp + i % G < PB) (hrl : r < Rs.length)
    (ha : Sr2lnkrexG W S PB D ν (if don then ld (add (sr2lakrfyP 10) (v 6)) else v 6)
      [nc, OUT, PB, DCX, i, l₁, l₂, G, i / G, i % G, r, kk, nB, (i / G * nB + i % G) * nB] av 200)
    (hslb : (i / G * nB + i % G) * nB ≤ S) (hPn : (l₁ * nP + av) * nB ≤ S)
    (hV : nc ≤ S ∧ OUT ≤ S ∧ i ≤ V ∧ l₁ ≤ V ∧ l₂ ≤ V ∧ G ≤ V ∧ nB ≤ V ∧ nP ≤ V ∧ r ≤ V ∧
      kk ≤ V ∧ t ≤ V ∧ (∀ x ∈ Ab, x ≤ V) ∧ Ab.length ≤ V)
    (hW : ((sr2lakrfyBw Rs S V : ℕ) : ℤ) ≤ W) (hX : kk ≤ X ∧ Ab.length ≤ X)
    (hlD : lD < 20)
    (hDv : [nc, OUT, PB, DCX, i, l₁, l₂, G, i / G, i % G, r, kk, nB, (i / G * nB + i % G) * nB, av,
        (l₁ * nP + av) * nB, Rs[r].A, Rs[r].B, Rs[r].E, Ab.getD r 0].getD lD 0 = Dv)
    (hf : ∀ c' < kk, f c' < Dv) (hDK : ((Dv ^ kk : ℕ) : ℤ) ≤ W) (hDW : (Dv : ℤ) ≤ W)
    (hdig : ∀ j a c', c' < kk → Sr2lnkrexG W S PB D ν dig
      ([nc, OUT, PB, DCX, i, l₁, l₂, G, i / G, i % G, r, kk, nB, (i / G * nB + i % G) * nB, av,
        (l₁ * nP + av) * nB, Rs[r].A, Rs[r].B, Rs[r].E, Ab.getD r 0] ++ [j, a] ++ [c']) (f c') td)
    (htd : td ≤ sr2lakrfyTc Rs X + sr2lakrfyTa Rs X + 15) :
    Sr2lnkrexG W S PB D ν (sr2lakrfyH1 (sr2lakrfyH2 Rs Ab don (sr2lkrfdEncDE 20 lD 11 dig)))
      [nc, OUT, PB, DCX, i] (sr2itEncD Dv f kk) (sr2lakrfyTe Rs X t) := by
  obtain ⟨hnc, hOUT, hi, hl1, hl2, hGV, hnBV, hnPV, hrV, hkV, htV, hAb, hAbl⟩ := hV
  have hWn : ∀ x : ℕ, x ≤ sr2lakrfyBw Rs S V → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hBw : S + 4 * V + 4 * sr2lkrfrM Rs + 8 ≤ sr2lakrfyBw Rs S V := by
    unfold sr2lakrfyBw; nlinarith
  have hgV : i % G ≤ V := (Nat.mod_le i G).trans hi
  have hsV : i / G ≤ V := (Nat.div_le_self i G).trans hi
  have hE := sr2lkrfd_encD (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [nc, OUT, PB, DCX, i, l₁, l₂, G, i / G, i % G, r, kk, nB, (i / G * nB + i % G) * nB, av,
        (l₁ * nP + av) * nB, Rs[r].A, Rs[r].B, Rs[r].E, Ab.getD r 0])
    (lD := lD) (lK := 11) (Dv := Dv) (Kv := kk) (td := td) (f := f) (dig := dig)
    (by simpa using hlD) (by simp) hDv rfl hf hDK hDW
    (by have := hWn (kk + 1) (by omega); push_cast at this; exact this) hdig
  have H2 := sr2lakrfy_h2 (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Rs Ab don
    (nc := nc) (OUT := OUT) (DCX := DCX) (i := i) (l₁ := l₁) (l₂ := l₂) (G := G) (sv := i / G)
    (gv := i % G) (r := r) (kk := kk) (nB := nB) (nP := nP) (av := av) (V := V)
    hD3 hDP hPS hnB hrl ha hslb hPn
    ⟨hnc, hOUT, hi, hl1, hl2, hGV, hsV, hgV, hrV, hkV, hnBV, hnPV, hAb, hAbl⟩ hW (X := X) hX.2 hE
  have H1 := sr2lakrfy_h1 (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Rs
    (nc := nc) (OUT := OUT) (DCX := DCX) (i := i) (l₁ := l₁) (l₂ := l₂) (G := G) (nB := nB)
    (GRCp := GRCp) (KKp := KKp) (r := r) (kk := kk) (t := t) (V := V)
    hD0 hD1 hD2 hD4 hD5 hD6 hDP hPS hG hit hr hrP hk hkP
    ⟨hnc, hOUT, hi, hl1, hl2, hGV, hnBV, hrV, hkV, htV⟩ hW H2
  refine H1.mono ?_
  unfold sr2lakrfyTe sr2lkrfdEncDT
  have : kk * (td + 229) ≤ X * (sr2lakrfyTc Rs X + sr2lakrfyTa Rs X + 15 + 229) :=
    Nat.mul_le_mul hX.1 (by omega)
  omega

set_option maxHeartbeats 8000000 in
/-- **The `acu`/`cu` digit expressions** (kinds `0`, `1`; point rows, `a = l₂`). -/
theorem sr2lakrfy_e01 (Rs : List Sr2IncRec) (Y0 K0 Ab : List ℕ) (k : ℕ) (hk01 : k = 0 ∨ k = 1)
    {nc OUT DCX i l₁ l₂ G nB nP GRCp KKp SLp YBp r kk t V X : ℕ} {slf ybf kbf : ℕ → ℕ}
    (hD0 : ν DCX = (l₁ : ℤ)) (hD1 : ν (DCX + 1) = (l₂ : ℤ)) (hD2 : ν (DCX + 2) = (G : ℤ))
    (hD3 : ν (DCX + 3) = (nP : ℤ)) (hD4 : ν (DCX + 4) = (nB : ℤ))
    (hD5 : ν (DCX + 5) = (GRCp : ℤ)) (hD6 : ν (DCX + 6) = (KKp : ℤ))
    (hD7 : ν (DCX + 7) = (SLp : ℤ)) (hD8 : ν (DCX + 8) = (YBp : ℤ))
    (hDP : DCX + 11 ≤ PB) (hPS : PB ≤ S)
    (hG : 1 ≤ G) (hit : i / G < t) (hnB : 1 ≤ nB)
    (hr : ν (GRCp + i % G) = (r : ℤ)) (hrP : GRCp + i % G < PB)
    (hk : ν (KKp + i % G) = (kk : ℤ)) (hkP : KKp + i % G < PB) (hrl : r < Rs.length)
    (hA0 : 0 < Rs[r].A) (hB0 : 0 < Rs[r].B)
    (hslb : (i / G * nB + i % G) * nB ≤ S) (hPn : (l₁ * nP + l₂) * nB ≤ S)
    (hSL : ∀ c' < kk, ν (SLp + ((i / G * nB + i % G) * nB + c')) =
        (slf ((i / G * nB + i % G) * nB + c') : ℤ) ∧
      SLp + ((i / G * nB + i % G) * nB + c') < PB ∧ slf ((i / G * nB + i % G) * nB + c') ≤ V)
    (hYB : ∀ c' < kk, sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' ≠ 0 →
      ν (YBp + ((l₁ * nP + l₂) * nB + (sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' - 1))) =
        (ybf ((l₁ * nP + l₂) * nB + (sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' - 1)) : ℤ) ∧
      YBp + ((l₁ * nP + l₂) * nB + (sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' - 1)) < PB ∧
      ybf ((l₁ * nP + l₂) * nB + (sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' - 1)) ≤ V)
    (hV : nc ≤ S ∧ OUT ≤ S ∧ i ≤ V ∧ l₁ ≤ V ∧ l₂ ≤ V ∧ G ≤ V ∧ nB ≤ V ∧ nP ≤ V ∧ r ≤ V ∧
      kk ≤ V ∧ t ≤ V ∧ (∀ x ∈ Ab, x ≤ V) ∧ Ab.length ≤ V ∧ (∀ x ∈ Y0, x ≤ V) ∧ Y0.length ≤ V)
    (hW : ((sr2lakrfyBw Rs S V : ℕ) : ℤ) ≤ W)
    (hX : kk ≤ X ∧ Ab.length ≤ X ∧ Y0.length ≤ X)
    (hDK : ((sr2lakrfyDv Rs Ab k r ^ kk : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakrfyE Rs Y0 K0 Ab k) [nc, OUT, PB, DCX, i]
      (sr2itEncD (sr2lakrfyDv Rs Ab k r)
        (sr2lakrfyDig Rs Y0 K0 Ab k slf ybf kbf r ((i / G * nB + i % G) * nB) ((l₁ * nP + l₂) * nB)) kk)
      (sr2lakrfyTe Rs X t) := by
  obtain ⟨hnc, hOUT, hi, hl1, hl2, hGV, hnBV, hnPV, hrV, hkV, htV, hAb, hAbl, hY0, hY0l⟩ := hV
  have hWn : ∀ x : ℕ, x ≤ sr2lakrfyBw Rs S V → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hBw : S + 4 * V + 4 * sr2lkrfrM Rs + 8 ≤ sr2lakrfyBw Rs S V := by
    unfold sr2lakrfyBw; nlinarith
  have hRe := sr2lakrfy_rec_eq hrl
  have hAM : Rs[r].A ≤ sr2lkrfrM Rs := by
    have := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).1 r
    rwa [show (sr2lkrfrTA Rs).getD r 0 = Rs[r].A from sr2lkrfr_map_get _ _ hrl] at this
  have hBM : Rs[r].B ≤ sr2lkrfrM Rs := by
    have := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).2.1 r
    rwa [show (sr2lkrfrTB Rs).getD r 0 = Rs[r].B from sr2lkrfr_map_get _ _ hrl] at this
  set slb := (i / G * nB + i % G) * nB with hslbd
  set Pn := (l₁ * nP + l₂) * nB with hPnd
  have ha := sr2lakrfy_aP (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [nc, OUT, PB, DCX, i, l₁, l₂, G, i / G, i % G, r, kk, nB, slb]) (l₂ := l₂)
    (by simp) rfl (show l₂ ≤ sr2lakrfyBw Rs S V by omega) hW
  rcases hk01 with rfl | rfl
  · -- acu
    have H := sr2lakrfy_hd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Rs Ab false
      (dig := sr2lakrfyC Rs Y0 (v 26)) (lD := 16) (nc := nc) (OUT := OUT) (DCX := DCX) (i := i)
      (l₁ := l₁) (l₂ := l₂) (G := G) (nB := nB) (nP := nP) (GRCp := GRCp) (KKp := KKp) (r := r)
      (kk := kk) (av := l₂) (t := t) (V := V) (Dv := Rs[r].A)
      (td := sr2lakrfyTc Rs X + 15)
      (f := sr2lakrfyDig Rs Y0 K0 Ab 0 slf ybf kbf r slb Pn)
      hD0 hD1 hD2 hD3 hD4 hD5 hD6 hDP hPS hG hit hnB hr hrP hk hkP hrl ha hslb hPn
      ⟨hnc, hOUT, hi, hl1, hl2, hGV, hnBV, hnPV, hrV, hkV, htV, hAb, hAbl⟩ hW (X := X)
      ⟨hX.1, hX.2.1⟩ (by norm_num)
      (by simp)
      (fun c' _ => by simp only [sr2lakrfyDig, hRe]; exact Nat.mod_lt _ hA0)
      (by simpa [sr2lakrfyDv, hRe] using hDK) (hWn _ (by omega))
      (fun j a c' hc => by
        obtain ⟨hs1, hs2, hs3⟩ := hSL c' hc
        have hfin := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 26)
          (env := [nc, OUT, PB, DCX, i, l₁, l₂, G, i / G, i % G, r, kk, nB, slb, l₂, Pn, Rs[r].A,
            Rs[r].B, Rs[r].E, Ab.getD r 0] ++ [j, a] ++ [c'] ++ [slf (slb + c')] ++
            [sr2lakrfyYv Y0 r (slf (slb + c')) (ybf (Pn + (slf (slb + c') - 1)))] ++
            [Rs[r].preF (sr2lakrfyYv Y0 r (slf (slb + c')) (ybf (Pn + (slf (slb + c') - 1))))] ++
            [sr2lakrfyAc Rs[r] (sr2lakrfyYv Y0 r (slf (slb + c')) (ybf (Pn + (slf (slb + c') - 1))))] ++
            [sr2lakrfyCu Rs[r] (sr2lakrfyYv Y0 r (slf (slb + c')) (ybf (Pn + (slf (slb + c') - 1))))])
          (y := sr2lakrfyAc Rs[r] (sr2lakrfyYv Y0 r (slf (slb + c')) (ybf (Pn + (slf (slb + c') - 1)))))
          (by simp) (by simp)
          (hWn _ (by
            have : sr2lakrfyAc Rs[r] (sr2lakrfyYv Y0 r (slf (slb + c')) (ybf (Pn + (slf (slb + c') - 1))))
              < Rs[r].A := Nat.mod_lt _ hA0
            omega))
        have H := sr2lakrfy_c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Rs Y0
          (fin := v 26) (e := [nc, OUT, PB, DCX, i, l₁, l₂, G, i / G, i % G, r, kk, nB, slb, l₂, Pn,
            Rs[r].A, Rs[r].B, Rs[r].E, Ab.getD r 0] ++ [j, a] ++ [c'])
          (DCX := DCX) (r := r) (slb := slb) (Pn := Pn) (A := Rs[r].A) (B := Rs[r].B) (c' := c')
          (SLp := SLp) (YBp := YBp) (slv := slf (slb + c')) (ybv := ybf (Pn + (slf (slb + c') - 1)))
          (V := V) (X := X) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) hrl rfl rfl hA0 hB0 hD7 hD8 (by omega) hs1 hs2
          (fun hne => (hYB c' hc hne).1) (fun hne => (hYB c' hc hne).2.1) hPS
          ⟨hrV, hs3, fun hne => (hYB c' hc hne).2.2, hY0, hY0l⟩ hW hX.2.2 hfin
        simp only [sr2lakrfyDig, sr2lakrfyYc, sr2lakrfySlv, hRe]
        exact H.mono (by omega))
      (by omega)
    simpa [sr2lakrfyDv, sr2lakrfyE, hRe] using H
  · -- cu
    have H := sr2lakrfy_hd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Rs Ab false
      (dig := sr2lakrfyC Rs Y0 (v 27)) (lD := 17) (nc := nc) (OUT := OUT) (DCX := DCX) (i := i)
      (l₁ := l₁) (l₂ := l₂) (G := G) (nB := nB) (nP := nP) (GRCp := GRCp) (KKp := KKp) (r := r)
      (kk := kk) (av := l₂) (t := t) (V := V) (Dv := Rs[r].B)
      (td := sr2lakrfyTc Rs X + 15)
      (f := sr2lakrfyDig Rs Y0 K0 Ab 1 slf ybf kbf r slb Pn)
      hD0 hD1 hD2 hD3 hD4 hD5 hD6 hDP hPS hG hit hnB hr hrP hk hkP hrl ha hslb hPn
      ⟨hnc, hOUT, hi, hl1, hl2, hGV, hnBV, hnPV, hrV, hkV, htV, hAb, hAbl⟩ hW (X := X)
      ⟨hX.1, hX.2.1⟩ (by norm_num)
      (by simp)
      (fun c' _ => by simp only [sr2lakrfyDig, hRe]; exact Nat.mod_lt _ hB0)
      (by simpa [sr2lakrfyDv, hRe] using hDK) (hWn _ (by omega))
      (fun j a c' hc => by
        obtain ⟨hs1, hs2, hs3⟩ := hSL c' hc
        have hfin := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 27)
          (env := [nc, OUT, PB, DCX, i, l₁, l₂, G, i / G, i % G, r, kk, nB, slb, l₂, Pn, Rs[r].A,
            Rs[r].B, Rs[r].E, Ab.getD r 0] ++ [j, a] ++ [c'] ++ [slf (slb + c')] ++
            [sr2lakrfyYv Y0 r (slf (slb + c')) (ybf (Pn + (slf (slb + c') - 1)))] ++
            [Rs[r].preF (sr2lakrfyYv Y0 r (slf (slb + c')) (ybf (Pn + (slf (slb + c') - 1))))] ++
            [sr2lakrfyAc Rs[r] (sr2lakrfyYv Y0 r (slf (slb + c')) (ybf (Pn + (slf (slb + c') - 1))))] ++
            [sr2lakrfyCu Rs[r] (sr2lakrfyYv Y0 r (slf (slb + c')) (ybf (Pn + (slf (slb + c') - 1))))])
          (y := sr2lakrfyCu Rs[r] (sr2lakrfyYv Y0 r (slf (slb + c')) (ybf (Pn + (slf (slb + c') - 1)))))
          (by simp) (by simp)
          (hWn _ (by
            have : sr2lakrfyCu Rs[r] (sr2lakrfyYv Y0 r (slf (slb + c')) (ybf (Pn + (slf (slb + c') - 1))))
              < Rs[r].B := Nat.mod_lt _ hB0
            omega))
        have H := sr2lakrfy_c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Rs Y0
          (fin := v 27) (e := [nc, OUT, PB, DCX, i, l₁, l₂, G, i / G, i % G, r, kk, nB, slb, l₂, Pn,
            Rs[r].A, Rs[r].B, Rs[r].E, Ab.getD r 0] ++ [j, a] ++ [c'])
          (DCX := DCX) (r := r) (slb := slb) (Pn := Pn) (A := Rs[r].A) (B := Rs[r].B) (c' := c')
          (SLp := SLp) (YBp := YBp) (slv := slf (slb + c')) (ybv := ybf (Pn + (slf (slb + c') - 1)))
          (V := V) (X := X) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          (by simp) hrl rfl rfl hA0 hB0 hD7 hD8 (by omega) hs1 hs2
          (fun hne => (hYB c' hc hne).1) (fun hne => (hYB c' hc hne).2.1) hPS
          ⟨hrV, hs3, fun hne => (hYB c' hc hne).2.2, hY0, hY0l⟩ hW hX.2.2 hfin
        simp only [sr2lakrfyDig, sr2lakrfyYc, sr2lakrfySlv, hRe]
        exact H.mono (by omega))
      (by omega)
    simpa [sr2lakrfyDv, sr2lakrfyE, hRe] using H

set_option maxHeartbeats 8000000 in
/-- **The `abu` digit expression** (kind `2`; donor rows, `a = POOL[l₂]`). -/
theorem sr2lakrfy_e2 (Rs : List Sr2IncRec) (Y0 K0 Ab : List ℕ)
    {nc OUT DCX i l₁ l₂ G nB nP GRCp KKp SLp YBp KBp POOLp av r kk t V X : ℕ} {slf ybf kbf : ℕ → ℕ}
    (hD0 : ν DCX = (l₁ : ℤ)) (hD1 : ν (DCX + 1) = (l₂ : ℤ)) (hD2 : ν (DCX + 2) = (G : ℤ))
    (hD3 : ν (DCX + 3) = (nP : ℤ)) (hD4 : ν (DCX + 4) = (nB : ℤ))
    (hD5 : ν (DCX + 5) = (GRCp : ℤ)) (hD6 : ν (DCX + 6) = (KKp : ℤ))
    (hD7 : ν (DCX + 7) = (SLp : ℤ)) (hD8 : ν (DCX + 8) = (YBp : ℤ))
    (hD9 : ν (DCX + 9) = (KBp : ℤ)) (hD10 : ν (DCX + 10) = (POOLp : ℤ))
    (hDP : DCX + 11 ≤ PB) (hPS : PB ≤ S)
    (hpool : ν (POOLp + l₂) = (av : ℤ)) (hpP : POOLp + l₂ < PB) (havV : av ≤ V)
    (hG : 1 ≤ G) (hit : i / G < t) (hnB : 1 ≤ nB)
    (hr : ν (GRCp + i % G) = (r : ℤ)) (hrP : GRCp + i % G < PB)
    (hk : ν (KKp + i % G) = (kk : ℤ)) (hkP : KKp + i % G < PB) (hrl : r < Rs.length)
    (hA0 : 0 < Rs[r].A) (hB0 : 0 < Rs[r].B) (hab : 1 ≤ Ab.getD r 0)
    (hslb : (i / G * nB + i % G) * nB ≤ S) (hPn : (l₁ * nP + av) * nB ≤ S)
    (hSL : ∀ c' < kk, ν (SLp + ((i / G * nB + i % G) * nB + c')) =
        (slf ((i / G * nB + i % G) * nB + c') : ℤ) ∧
      SLp + ((i / G * nB + i % G) * nB + c') < PB ∧ slf ((i / G * nB + i % G) * nB + c') ≤ V)
    (hYB : ∀ c' < kk, sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' ≠ 0 →
      ν (YBp + ((l₁ * nP + av) * nB + (sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' - 1))) =
        (ybf ((l₁ * nP + av) * nB + (sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' - 1)) : ℤ) ∧
      YBp + ((l₁ * nP + av) * nB + (sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' - 1)) < PB ∧
      ybf ((l₁ * nP + av) * nB + (sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' - 1)) ≤ V)
    (hKB : ∀ c' < kk, sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' ≠ 0 →
      ν (KBp + ((l₁ * nP + av) * nB + (sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' - 1))) =
        (kbf ((l₁ * nP + av) * nB + (sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' - 1)) : ℤ) ∧
      KBp + ((l₁ * nP + av) * nB + (sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' - 1)) < PB ∧
      kbf ((l₁ * nP + av) * nB + (sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' - 1)) ≤ V)
    (hV : nc ≤ S ∧ OUT ≤ S ∧ i ≤ V ∧ l₁ ≤ V ∧ l₂ ≤ V ∧ G ≤ V ∧ nB ≤ V ∧ nP ≤ V ∧ r ≤ V ∧
      kk ≤ V ∧ t ≤ V ∧ (∀ x ∈ Ab, x ≤ V) ∧ Ab.length ≤ V ∧ (∀ x ∈ Y0, x ≤ V) ∧ Y0.length ≤ V ∧
      (∀ x ∈ K0, x ≤ V) ∧ K0.length ≤ V)
    (hW : ((sr2lakrfyBw Rs S V : ℕ) : ℤ) ≤ W)
    (hX : kk ≤ X ∧ Ab.length ≤ X ∧ Y0.length ≤ X ∧ K0.length ≤ X ∧ (∀ x ∈ K0, x ≤ X) ∧
      (∀ x ∈ Ab, x ≤ X))
    (hKX : ∀ c' < kk, sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' ≠ 0 →
      kbf ((l₁ * nP + av) * nB + (sr2lakrfySlv slf ((i / G * nB + i % G) * nB) c' - 1)) ≤ X)
    (hDK : ((sr2lakrfyDv Rs Ab 2 r ^ kk : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakrfyE Rs Y0 K0 Ab 2) [nc, OUT, PB, DCX, i]
      (sr2itEncD (sr2lakrfyDv Rs Ab 2 r)
        (sr2lakrfyDig Rs Y0 K0 Ab 2 slf ybf kbf r ((i / G * nB + i % G) * nB) ((l₁ * nP + av) * nB)) kk)
      (sr2lakrfyTe Rs X t) := by
  obtain ⟨hnc, hOUT, hi, hl1, hl2, hGV, hnBV, hnPV, hrV, hkV, htV, hAb, hAbl, hY0, hY0l, hK0, hK0l⟩ := hV
  have hWn : ∀ x : ℕ, x ≤ sr2lakrfyBw Rs S V → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hBw : S + 4 * V + 4 * sr2lkrfrM Rs + 8 ≤ sr2lakrfyBw Rs S V := by
    unfold sr2lakrfyBw; nlinarith
  have hRe := sr2lakrfy_rec_eq hrl
  have habV : Ab.getD r 0 ≤ V := by
    by_cases h : r < Ab.length
    · rw [List.getD_eq_getElem _ _ h]; exact hAb _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  have habX : Ab.getD r 0 ≤ X := by
    by_cases h : r < Ab.length
    · rw [List.getD_eq_getElem _ _ h]; exact hX.2.2.2.2.2 _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  set slb := (i / G * nB + i % G) * nB with hslbd
  set Pn := (l₁ * nP + av) * nB with hPnd
  have ha := sr2lakrfy_aD (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [nc, OUT, PB, DCX, i, l₁, l₂, G, i / G, i % G, r, kk, nB, slb]) (DCX := DCX) (l₂ := l₂)
    (POOLp := POOLp) (av := av) (B0 := sr2lakrfyBw Rs S V)
    (by simp) rfl (by simp) rfl hD10 hDP hpool hpP hPS (by omega) hW
  have H := sr2lakrfy_hd (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Rs Ab true
    (dig := sr2lakrfyC Rs Y0 (sr2lakrfyAbu Rs K0)) (lD := 19) (nc := nc) (OUT := OUT) (DCX := DCX)
    (i := i) (l₁ := l₁) (l₂ := l₂) (G := G) (nB := nB) (nP := nP) (GRCp := GRCp) (KKp := KKp)
    (r := r) (kk := kk) (av := av) (t := t) (V := V) (Dv := Ab.getD r 0)
    (td := sr2lakrfyTc Rs X + sr2lakrfyTa Rs X)
    (f := sr2lakrfyDig Rs Y0 K0 Ab 2 slf ybf kbf r slb Pn)
    hD0 hD1 hD2 hD3 hD4 hD5 hD6 hDP hPS hG hit hnB hr hrP hk hkP hrl ha hslb hPn
    ⟨hnc, hOUT, hi, hl1, hl2, hGV, hnBV, hnPV, hrV, hkV, htV, hAb, hAbl⟩ hW (X := X)
    ⟨hX.1, hX.2.1⟩ (by norm_num)
    (by simp)
    (fun c' _ => by simp only [sr2lakrfyDig, sr2lakrfyAb, hRe]; exact Nat.mod_lt _ (by omega))
    (by simpa [sr2lakrfyDv] using hDK) (hWn _ (by omega))
    (fun j a c' hc => by
      obtain ⟨hs1, hs2, hs3⟩ := hSL c' hc
      set sl := slf (slb + c') with hsl
      set yv := sr2lakrfyYv Y0 r sl (ybf (Pn + (sl - 1))) with hyv
      have hfin := sr2lakrfy_abu (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Rs K0
        (e := [nc, OUT, PB, DCX, i, l₁, l₂, G, i / G, i % G, r, kk, nB, slb, av, Pn, Rs[r].A,
          Rs[r].B, Rs[r].E, Ab.getD r 0] ++ [j, a] ++ [c'] ++ [sl] ++ [yv] ++ [Rs[r].preF yv] ++
          [sr2lakrfyAc Rs[r] yv] ++ [sr2lakrfyCu Rs[r] yv])
        (DCX := DCX) (r := r) (Pn := Pn) (E := Rs[r].E) (ab := Ab.getD r 0) (slv := sl) (yv := yv)
        (KBp := KBp) (kbv := kbf (Pn + (sl - 1))) (V := V) (X := X)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) hrl (by simp)
        (by simp) rfl hA0 hB0 hab hD9 (by omega)
        (fun hne => (hKB c' hc hne).1) (fun hne => (hKB c' hc hne).2.1) hPS
        ⟨hrV, hs3, fun hne => (hKB c' hc hne).2.2, habV, hK0, hK0l⟩ hW
        ⟨hX.2.2.2.1, hX.2.2.2.2.1, fun hne => hKX c' hc hne, habX⟩
      have H := sr2lakrfy_c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) Rs Y0
        (fin := sr2lakrfyAbu Rs K0) (e := [nc, OUT, PB, DCX, i, l₁, l₂, G, i / G, i % G, r, kk, nB,
          slb, av, Pn, Rs[r].A, Rs[r].B, Rs[r].E, Ab.getD r 0] ++ [j, a] ++ [c'])
        (DCX := DCX) (r := r) (slb := slb) (Pn := Pn) (A := Rs[r].A) (B := Rs[r].B) (c' := c')
        (SLp := SLp) (YBp := YBp) (slv := sl) (ybv := ybf (Pn + (sl - 1)))
        (V := V) (X := X) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) hrl rfl rfl hA0 hB0 hD7 hD8 (by omega) hs1 hs2
        (fun hne => (hYB c' hc hne).1) (fun hne => (hYB c' hc hne).2.1) hPS
        ⟨hrV, hs3, fun hne => (hYB c' hc hne).2.2, hY0, hY0l⟩ hW hX.2.2.1 hfin
      simp only [sr2lakrfyDig, sr2lakrfyYc, sr2lakrfySlv, hRe]
      exact H.mono (by omega))
    (by omega)
  simpa [sr2lakrfyDv, sr2lakrfyE] using H

end G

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
# Projected wFrame: the point digit expressions (`ModSr2LayVisKindProjRamFrD`)

Prefix `sr2lvkpfrd`. The expression `sr2lvkpfrdPtE Rs LcT IsPT nb lD fin` fills one entry
`ci = s·nb + g` of the point digit table (fill procedure `sr2lkrf2`, env
`[nc, OUT, PB, CTX, ci]`). It binds

    5 v = CTX[0]   6 a = CTX[1]   7 PAR = CTX[2]   8 s = ci / nb   9 g = ci − s·nb
    10 kk = PAR[39 + 16 g]   11 x = ROW[v·nP + a]  (ROW = CTX[3], nP = CTX[5])
    12 k0 = PAR[7] + s·PAR[18] + PAR[40 + 16 g]   13 Lc = LcT[g]   14 isP = IsPT[g]
    15 A = TA[g]   16 B = TB[g]

and returns `sr2itEncD D (c ↦ F (preF_g (y c))) kk` (Horner, `sr2lkrfdEncDE`), `D` the value at
level `lD`, `y c = isP = 1 ? x / 2^(k0 + c·Lc) % 2^Lc : 0`, `F` the value of the final `fin`
(at env length 23, `preF` at level 22). With `fin = sr2lvkpfrdAcuF` this is the `acu` code
(`F p = p / B % A`, `D = A`), with `fin = sr2lvkpfrdCuF` the `cu` code (`F p = p % B`, `D = B`).
**`sr2lvkpfrd_pt`**: value, safety and time (`Sr2lnkrexG`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Expressions -/

/-- `PAR[k]` (`PAR` at level 7). -/
def sr2lvkpfrdP (k : ℕ) : Sr2lnkrexE := ld (add (v 7) (c k))

/-- The copy digit (env length 20, copy index at level 19). -/
def sr2lvkpfrdDig (Rs : List Sr2IncRec) (fin : Sr2lnkrexE) : Sr2lnkrexE :=
  lett (add (v 12) (mul (v 19) (v 13))) <|
  lett (eq (v 14) (c 1) (sr2lkrfdFieldE 21 11 20 13) (c 0)) <|
  lett (sr2lkrfrPreE Rs 9 21) fin

/-- The `acu` final: `pre / B % A`. -/
def sr2lvkpfrdAcuF : Sr2lnkrexE := sr2lkrfdModE (Sr2lnkrexE.div (v 22) (v 16)) (v 15)

/-- The `cu` final: `pre % B`. -/
def sr2lvkpfrdCuF : Sr2lnkrexE := sr2lkrfdModE (v 22) (v 16)

/-- **The point digit expression.** -/
def sr2lvkpfrdPtE (Rs : List Sr2IncRec) (LcT IsPT : List ℕ) (nb lD : ℕ) (fin : Sr2lnkrexE) :
    Sr2lnkrexE :=
  lett (ld (v 3)) <|
  lett (ld (add (v 3) (c 1))) <|
  lett (ld (add (v 3) (c 2))) <|
  lett (Sr2lnkrexE.div (v 4) (c nb)) <|
  lett (sub (v 4) (mul (v 8) (c nb))) <|
  lett (ld (add (add (v 7) (c 39)) (mul (c 16) (v 9)))) <|
  lett (ld (add (ld (add (v 3) (c 3))) (add (mul (v 5) (ld (add (v 3) (c 5)))) (v 6)))) <|
  lett (add (add (sr2lvkpfrdP 7) (mul (v 8) (sr2lvkpfrdP 18)))
    (ld (add (add (v 7) (c 40)) (mul (c 16) (v 9))))) <|
  lett (tab LcT (v 9)) <|
  lett (tab IsPT (v 9)) <|
  lett (tab (sr2lkrfrTA Rs) (v 9)) <|
  lett (tab (sr2lkrfrTB Rs) (v 9)) <|
  sr2lkrfdEncDE 17 lD 10 (sr2lvkpfrdDig Rs fin)

/-- Time of the copy digit (without the final). -/
def sr2lvkpfrdDigT (Rs : List Sr2IncRec) (x KB M : ℕ) : ℕ :=
  500 + sr2lkrfdLowT x + 30 * KB + 30 * 2 ^ M + sr2lkrfrPreT Rs

/-- Time of the final (`acu` or `cu`). -/
def sr2lvkpfrdFinT (M : ℕ) : ℕ := 400 + 100 * M

/-- Time of the point digit expression (final time `tf`). -/
def sr2lvkpfrdPtT (Rs : List Sr2IncRec) (x KB M ci nb kk tf : ℕ) : ℕ :=
  2000 + srDivNatSteps ci nb + 60 * (M + 1) + 4 * sr2lkrfrTT Rs +
    sr2lkrfdEncDT kk (tf + sr2lvkpfrdDigT Rs x KB M)

/-! ## 2. Bounds -/

theorem sr2lvkpfrd_preF_le (Rs : List Sr2IncRec) {g : ℕ} (hg : g < Rs.length) (y : ℕ) :
    Rs[g].preF y ≤ sr2lkrfrM Rs := by
  unfold Sr2IncRec.preF
  by_cases h : y < Rs[g].pre.length
  · rw [List.getD_eq_getElem _ _ h]
    have hmem : Rs[g].pre[y] ∈ sr2lkrfrFP Rs := by
      unfold sr2lkrfrFP
      exact List.mem_flatMap.mpr ⟨Rs[g], List.getElem_mem _, List.getElem_mem _⟩
    exact (sr2lkrfr_le_M Rs (sr2lkrfr_mem_all Rs).2.2.2.2.2.2.1).1 _ hmem
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-! ## 3. The finals -/

theorem sr2lvkpfrd_acuF {e : List ℕ} {pre A B M : ℕ} (he : e.length = 22)
    (hA : e.getD 15 0 = A) (hB : e.getD 16 0 = B) (hA1 : 1 ≤ A) (hB1 : 1 ≤ B)
    (hp : pre ≤ M) (hAM : A ≤ M) (hBM : B ≤ M) (hW : ((2 * M + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lvkpfrdAcuF (e ++ [pre]) (pre / B % A) (sr2lvkpfrdFinT M) := by
  have hWn : ∀ n : ℕ, n ≤ 2 * M + 2 → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hW
  have g22 : (e ++ [pre]).getD 22 0 = pre := by
    simpa [he] using sr2lkrfd_gdR (l₁ := e) (l₂ := [pre]) (i := 0) he
  have g15 : (e ++ [pre]).getD 15 0 = A := by rw [sr2lkrfd_gdL (by omega), hA]
  have g16 : (e ++ [pre]).getD 16 0 = B := by rw [sr2lkrfd_gdL (by omega), hB]
  have Gp := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (k := 22) (by simp [he]) g22 (hWn _ (by omega))
  have GA := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (k := 15) (by simp [he]) g15 (hWn _ (by omega))
  have GB := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (k := 16) (by simp [he]) g16 (hWn _ (by omega))
  have Gd := Sr2lnkrexG.div Gp GB hB1 (hWn _ (by omega))
  have hq : pre / B ≤ M := (Nat.div_le_self _ _).trans hp
  have Gm := sr2lkrfd_mod Gd GA hA1 (hWn _ (by omega))
  refine Gm.mono ?_
  have h1 : srDivNatSteps pre B ≤ 30 * M + 35 := by
    unfold srDivNatSteps; have := Nat.div_le_self pre B; omega
  have h2 : srDivNatSteps (pre / B) A ≤ 30 * M + 35 := by
    unfold srDivNatSteps; have := Nat.div_le_self (pre / B) A; omega
  unfold sr2lvkpfrdFinT; omega

theorem sr2lvkpfrd_cuF {e : List ℕ} {pre B M : ℕ} (he : e.length = 22)
    (hB : e.getD 16 0 = B) (hB1 : 1 ≤ B)
    (hp : pre ≤ M) (hBM : B ≤ M) (hW : ((2 * M + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lvkpfrdCuF (e ++ [pre]) (pre % B) (sr2lvkpfrdFinT M) := by
  have hWn : ∀ n : ℕ, n ≤ 2 * M + 2 → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hW
  have g22 : (e ++ [pre]).getD 22 0 = pre := by
    simpa [he] using sr2lkrfd_gdR (l₁ := e) (l₂ := [pre]) (i := 0) he
  have g16 : (e ++ [pre]).getD 16 0 = B := by rw [sr2lkrfd_gdL (by omega), hB]
  have Gp := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (k := 22) (by simp [he]) g22 (hWn _ (by omega))
  have GB := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (k := 16) (by simp [he]) g16 (hWn _ (by omega))
  have Gm := sr2lkrfd_mod Gp GB hB1 (hWn _ (by omega))
  refine Gm.mono ?_
  have h1 : srDivNatSteps pre B ≤ 30 * M + 35 := by
    unfold srDivNatSteps; have := Nat.div_le_self pre B; omega
  unfold sr2lvkpfrdFinT; omega

/-! ## 4. The copy digit -/

set_option maxHeartbeats 2000000 in
theorem sr2lvkpfrd_dig (Rs : List Sr2IncRec) (fin : Sr2lnkrexE) (F : ℕ → ℕ) {tf M KB : ℕ}
    {nc OUT PB' CTX ci vr a PAR s g kk x k0 Lc isP A B j acc cc : ℕ}
    (hg : g < Rs.length) (hM : sr2lkrfrM Rs ≤ M) (hLc : Lc ≤ M) (hisP : isP ≤ M)
    (hkc : k0 + cc * Lc ≤ KB) (hcc : cc ≤ KB)
    (hW : ((2 ^ KB + KB + 2 * x + 2 * M + g + 4 : ℕ) : ℤ) ≤ W)
    (hfin : ∀ e : List ℕ, ∀ pre, e.length = 22 → e.getD 15 0 = A → e.getD 16 0 = B →
      pre ≤ M → Sr2lnkrexG W S PB D ν fin (e ++ [pre]) (F pre) tf) :
    Sr2lnkrexG W S PB D ν (sr2lvkpfrdDig Rs fin)
      ([nc, OUT, PB', CTX, ci, vr, a, PAR, s, g, kk, x, k0, Lc, isP, A, B] ++ [j, acc] ++ [cc])
      (F (Rs[g].preF (if isP = 1 then x / 2 ^ (k0 + cc * Lc) % 2 ^ Lc else 0)))
      (tf + sr2lvkpfrdDigT Rs x KB M) := by
  have hWn : ∀ n : ℕ, n ≤ 2 ^ KB + KB + 2 * x + 2 * M + g + 4 → (n : ℤ) ≤ W :=
    fun n hn => le_trans (by exact_mod_cast hn) hW
  have hKB : KB < 2 ^ KB := Nat.lt_two_pow_self
  set E20 := [nc, OUT, PB', CTX, ci, vr, a, PAR, s, g, kk, x, k0, Lc, isP, A, B] ++ [j, acc] ++ [cc]
    with hE20
  -- 20 kc
  have hcL : cc * Lc ≤ KB := by omega
  have G1 := Sr2lnkrexG.add (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E20)
    (Sr2lnkrexG.vat (k := 12) (y := k0) (by simp [hE20]) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 19) (y := cc) (by simp [hE20]) rfl (hWn _ (by omega)))
      (Sr2lnkrexG.vat (k := 13) (y := Lc) (by simp [hE20]) rfl (hWn _ (by omega))) (hWn _ (by omega)))
    (hWn _ (by omega))
  -- 21 y
  set kc := k0 + cc * Lc with hkcdef
  set E21 := E20 ++ [kc] with hE21
  have hkc2 : 2 ^ kc ≤ 2 ^ KB := Nat.pow_le_pow_right (by norm_num) hkc
  set y := (if isP = 1 then x / 2 ^ kc % 2 ^ Lc else 0) with hy
  have hyx : y ≤ x := by
    rw [hy]; split_ifs
    · exact (Nat.mod_le _ _).trans (Nat.div_le_self _ _)
    · exact Nat.zero_le _
  have G2 : Sr2lnkrexG W S PB D ν (eq (v 14) (c 1) (sr2lkrfdFieldE 21 11 20 13) (c 0)) E21 y
      (60 + sr2lkrfdFieldT x kc Lc) := by
    have Gf := sr2lkrfd_field (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E21)
      (lx := 11) (lk := 20) (lm := 13) (xv := x) (kv := kc) (mv := Lc) (by simp [hE21, hE20])
      (by simp [hE21, hE20]) (by simp [hE21, hE20]) rfl rfl rfl
      (by have := hWn (2 * x + 2) (by omega); push_cast at this; exact this)
      (hWn _ (by omega))
    have He := Sr2lnkrexG.eq (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E21)
      (p := sr2lkrfdFieldE 21 11 20 13) (q := c 0) (vp := x / 2 ^ kc % 2 ^ Lc) (vq := 0)
      (tp := sr2lkrfdFieldT x kc Lc) (tq := 10)
      (Sr2lnkrexG.vat (k := 14) (y := isP) (by simp [hE21, hE20]) rfl (hWn _ (by omega)))
      (Sr2lnkrexG.c (n := 1) (hWn 1 (by omega))) (fun _ => Gf)
      (fun _ => Sr2lnkrexG.c (n := 0) (hWn 0 (by omega)))
    refine He.mono ?_
    have := le_max_left (sr2lkrfdFieldT x kc Lc) 10
    have := le_max_right (sr2lkrfdFieldT x kc Lc) 10
    unfold sr2lkrfdFieldT at *
    omega
  -- 22 pre
  set E22 := E21 ++ [y] with hE22
  have hpre := sr2lvkpfrd_preF_le Rs hg y
  have G3 := sr2lkrfr_pre (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E22) Rs
    (lr := 9) (ly := 21) (r := g) (y := y) (by simp [hE22, hE21, hE20]) rfl
    (by simp [hE22, hE21, hE20]) rfl hg (hWn _ (by omega))
  have G4 := hfin E22 (Rs[g].preF y) (by simp [hE22, hE21, hE20]) rfl rfl (hpre.trans hM)
  refine (Sr2lnkrexG.lett G1 (Sr2lnkrexG.lett G2 (Sr2lnkrexG.lett G3 G4))).mono ?_
  have hF : sr2lkrfdFieldT x kc Lc ≤ sr2lkrfdLowT x + 30 * KB + 30 * 2 ^ M + 300 := by
    have : 2 ^ Lc ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hLc
    unfold sr2lkrfdFieldT; omega
  unfold sr2lvkpfrdDigT; omega

/-! ## 5. The point digit -/

set_option maxHeartbeats 8000000 in
/-- **The point digit expression**: value `sr2itEncD D (c ↦ F (preF_g (y c))) kk`. -/
theorem sr2lvkpfrd_pt (Rs : List Sr2IncRec) (LcT IsPT : List ℕ) (nb lD : ℕ) (fin : Sr2lnkrexE)
    (F : ℕ → ℕ) {tf M KB Dv : ℕ}
    {nc OUT CTX ci vr a PAR ROW nP x NOd RW preg kk s g : ℕ}
    (hci : ci = s * nb + g) (hg : g < nb) (hgR : g < Rs.length) (hnP : 1 ≤ nP)
    (hc0 : ν CTX = vr) (hc1 : ν (CTX + 1) = a) (hc2 : ν (CTX + 2) = PAR)
    (hc3 : ν (CTX + 3) = ROW) (hc5 : ν (CTX + 5) = nP)
    (hx : ν (ROW + (vr * nP + a)) = x) (hNOd : ν (PAR + 7) = NOd) (hRW : ν (PAR + 18) = RW)
    (hkk : ν (PAR + 39 + 16 * g) = kk) (hpre : ν (PAR + 40 + 16 * g) = preg)
    (hA1 : CTX + 5 < PB) (hA2 : PAR + 40 + 16 * g < PB) (hA3 : ROW + (vr * nP + a) < PB)
    (hPS : PB ≤ S)
    (hM : sr2lkrfrM Rs ≤ M) (hLcT : ∀ y ∈ LcT, y ≤ M) (hLcL : LcT.length ≤ M)
    (hIsT : ∀ y ∈ IsPT, y ≤ M) (hIsL : IsPT.length ≤ M)
    (hKB : NOd + s * RW + preg + kk * LcT.getD g 0 ≤ KB) (hkkB : kk ≤ KB)
    (hW : ((2 ^ KB + KB + 2 * x + 2 * M + PB + ci + nb + nP + RW + 8 : ℕ) : ℤ) ≤ W)
    (hlD : lD < 17)
    (hD : [nc, OUT, PB, CTX, ci, vr, a, PAR, s, g, kk, x, NOd + s * RW + preg, LcT.getD g 0,
      IsPT.getD g 0, Rs[g].A, Rs[g].B].getD lD 0 = Dv)
    (hDW : ((Dv ^ kk : ℕ) : ℤ) ≤ W) (hDv : Dv ≤ M) (hF : ∀ p, F p < Dv)
    (hfin : ∀ e : List ℕ, ∀ pre, e.length = 22 → e.getD 15 0 = Rs[g].A →
      e.getD 16 0 = Rs[g].B → pre ≤ M → Sr2lnkrexG W S PB D ν fin (e ++ [pre]) (F pre) tf) :
    Sr2lnkrexG W S PB D ν (sr2lvkpfrdPtE Rs LcT IsPT nb lD fin) [nc, OUT, PB, CTX, ci]
      (sr2itEncD Dv (fun cc => F (Rs[g].preF (if IsPT.getD g 0 = 1 then
        x / 2 ^ (NOd + s * RW + preg + cc * LcT.getD g 0) % 2 ^ LcT.getD g 0 else 0))) kk)
      (sr2lvkpfrdPtT Rs x KB M ci nb kk tf) := by
  have hWn : ∀ n : ℕ, n ≤ 2 ^ KB + KB + 2 * x + 2 * M + PB + ci + nb + nP + RW + 8 →
      (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hW
  have hKB2 : KB < 2 ^ KB := Nat.lt_two_pow_self
  have hsn : s * nb ≤ ci := by omega
  have hvr : vr ≤ vr * nP := Nat.le_mul_of_pos_right _ hnP
  have hLcM : LcT.getD g 0 ≤ M := by
    by_cases h : g < LcT.length
    · rw [List.getD_eq_getElem _ _ h]; exact hLcT _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  have hIsM : IsPT.getD g 0 ≤ M := by
    by_cases h : g < IsPT.length
    · rw [List.getD_eq_getElem _ _ h]; exact hIsT _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  have hAM : Rs[g].A ≤ M := by
    have := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).1 g
    unfold sr2lkrfrTA at this; rw [sr2lkrfr_map_get _ _ hgR] at this; omega
  have hBM : Rs[g].B ≤ M := by
    have := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).2.1 g
    unfold sr2lkrfrTB at this; rw [sr2lkrfr_map_get _ _ hgR] at this; omega
  -- loads from the context record
  have Ld : ∀ (e : List ℕ) (k y : ℕ), CTX + k < PB → ν (CTX + k) = y → (y : ℤ) ≤ W →
      ((CTX + k : ℕ) : ℤ) ≤ W → 3 < e.length → e.getD 3 0 = CTX →
      Sr2lnkrexG W S PB D ν (ld (add (v 3) (c k))) e y 60 := by
    intro e k y hk hy hyW hkW he3 hg3
    have := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (k := 3) (y := CTX) he3 hg3 (hWn _ (by omega))) (Sr2lnkrexG.c (n := k)
      (hWn _ (by omega))) hkW) (by omega) (Or.inl hk) hy hyW
    exact this.mono (by omega)
  -- 5 vr
  set E5 : List ℕ := [nc, OUT, PB, CTX, ci] with hE5
  have G5 : Sr2lnkrexG W S PB D ν (ld (v 3)) E5 vr 30 :=
    Sr2lnkrexG.ldv (Sr2lnkrexG.vat (k := 3) (y := CTX) (by simp [hE5]) rfl (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) (by rw [hc0]) (hWn _ (by omega))
  -- 6 a
  set E6 := E5 ++ [vr] with hE6
  have G6 := Ld E6 1 a (by omega) hc1 (hWn _ (by omega)) (hWn _ (by omega)) (by simp [hE6, hE5])
    rfl
  -- 7 PAR
  set E7 := E6 ++ [a] with hE7
  have G7 := Ld E7 2 PAR (by omega) hc2 (hWn _ (by omega)) (hWn _ (by omega))
    (by simp [hE7, hE6, hE5]) rfl
  -- 8 s
  set E8 := E7 ++ [PAR] with hE8
  have hnb1 : 1 ≤ nb := by omega
  have hsv : ci / nb = s := by rw [hci]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt hg, zero_add]
  have G8 := Sr2lnkrexG.div (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E8) (k := 4) (y := ci) (by simp [hE8, hE7, hE6, hE5]) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.c (n := nb) (hWn _ (by omega))) hnb1 (hWn _ (by omega))
  rw [hsv] at G8
  -- 9 g
  set E9 := E8 ++ [s] with hE9
  have G9 := Sr2lnkrexG.sub (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E9) (k := 4) (y := ci) (by simp [hE9, hE8, hE7, hE6, hE5]) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 8) (y := s) (by simp [hE9, hE8, hE7, hE6, hE5]) rfl
      (hWn _ (by
        rcases Nat.eq_zero_or_pos s with h | h
        · omega
        · have := Nat.le_mul_of_pos_right s (show 0 < nb by omega); omega)))
      (Sr2lnkrexG.c (n := nb) (hWn _ (by omega))) (hWn _ (by omega)))
  rw [show ci - s * nb = g by omega] at G9
  -- 10 kk
  set E10 := E9 ++ [g] with hE10
  have G10 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S)
    (PB := PB) (D := D) (ν := ν) (env := E10) (k := 7) (y := PAR)
      (by simp [hE10, hE9, hE8, hE7, hE6, hE5]) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.c (n := 39) (hWn _ (by omega))) (hWn _ (by omega)))
    (Sr2lnkrexG.mul (Sr2lnkrexG.c (n := 16) (hWn _ (by omega)))
      (Sr2lnkrexG.vat (k := 9) (y := g) (by simp [hE10, hE9, hE8, hE7, hE6, hE5]) rfl
        (hWn _ (by omega))) (hWn _ (by omega))) (hWn _ (by omega))) (by omega)
    (Or.inl (by omega)) hkk (hWn _ (by omega))
  -- 11 x
  set E11 := E10 ++ [kk] with hE11
  have hl11 : 3 < E11.length := by simp [hE11, hE10, hE9, hE8, hE7, hE6, hE5]
  have G11a := Ld E11 3 ROW (by omega) hc3 (hWn _ (by omega)) (hWn _ (by omega)) hl11 rfl
  have G11b := Ld E11 5 nP (by omega) hc5 (hWn _ (by omega)) (hWn _ (by omega)) hl11 rfl
  have G11 := Sr2lnkrexG.ldv (Sr2lnkrexG.add G11a (Sr2lnkrexG.add (Sr2lnkrexG.mul
    (Sr2lnkrexG.vat (k := 5) (y := vr) (by simp [hE11, hE10, hE9, hE8, hE7, hE6, hE5]) rfl
      (hWn _ (by omega))) G11b (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 6) (y := a) (by simp [hE11, hE10, hE9, hE8, hE7, hE6, hE5]) rfl
      (hWn _ (by omega))) (hWn _ (by omega))) (hWn _ (by omega))) (by omega) (Or.inl hA3) hx
    (hWn _ (by omega))
  -- 12 k0
  set E12 := E11 ++ [x] with hE12
  have hl12 : 7 < E12.length := by simp [hE12, hE11, hE10, hE9, hE8, hE7, hE6, hE5]
  have LdP : ∀ (k y : ℕ), PAR + k < PB → ν (PAR + k) = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (sr2lvkpfrdP k) E12 y 60 := by
    intro k y hk hy hyW
    have := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (k := 7) (y := PAR) hl12 rfl (hWn _ (by omega))) (Sr2lnkrexG.c (n := k)
      (hWn _ (by omega))) (hWn _ (by omega))) (by omega) (Or.inl hk) hy hyW
    exact this.mono (by omega)
  have hsRW : s * RW ≤ KB := by omega
  have G12 := Sr2lnkrexG.add (Sr2lnkrexG.add (LdP 7 NOd (by omega) hNOd (hWn _ (by omega)))
    (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 8) (y := s) (by simp [hE12, hE11, hE10, hE9, hE8, hE7,
      hE6, hE5]) rfl (hWn _ (by
        rcases Nat.eq_zero_or_pos s with h | h
        · omega
        · have := Nat.le_mul_of_pos_right s (show 0 < nb by omega); omega)))
      (LdP 18 RW (by omega) hRW (hWn _ (by omega))) (hWn _ (by omega))) (hWn _ (by omega)))
    (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.add (Sr2lnkrexG.vat (k := 7) (y := PAR) hl12 rfl
      (hWn _ (by omega))) (Sr2lnkrexG.c (n := 40) (hWn _ (by omega))) (hWn _ (by omega)))
      (Sr2lnkrexG.mul (Sr2lnkrexG.c (n := 16) (hWn _ (by omega)))
        (Sr2lnkrexG.vat (k := 9) (y := g) (by simp [hE12, hE11, hE10, hE9, hE8, hE7, hE6, hE5])
          rfl (hWn _ (by omega))) (hWn _ (by omega))) (hWn _ (by omega))) (by omega)
      (Or.inl hA2) hpre (hWn _ (by omega))) (hWn _ (by omega))
  -- 13–16 tables
  set k0 := NOd + s * RW + preg with hk0
  set E13 := E12 ++ [k0] with hE13
  have hl9 : ∀ e : List ℕ, e.getD 9 0 = g → 9 < e.length → ∀ l : List ℕ, (∀ y ∈ l, y ≤ M) →
      l.length ≤ M → Sr2lnkrexG W S PB D ν (tab l (v 9)) e (l.getD g 0) (15 + 15 * (M + 1)) := by
    intro e he hl l hlM hlL
    refine (Sr2lnkrexG.tab (Sr2lnkrexG.vat (k := 9) (y := g) hl he (hWn _ (by omega)))
      (fun y hy => hWn _ (by have := hlM y hy; omega)) (hWn _ (by omega))).mono (by omega)
  have G13 := hl9 E13 rfl (by simp [hE13, hE12, hE11, hE10, hE9, hE8, hE7, hE6, hE5]) LcT hLcT hLcL
  set E14 := E13 ++ [LcT.getD g 0] with hE14
  have G14 := hl9 E14 rfl (by simp [hE14, hE13, hE12, hE11, hE10, hE9, hE8, hE7, hE6, hE5]) IsPT
    hIsT hIsL
  set E15 := E14 ++ [IsPT.getD g 0] with hE15
  have hMW : ((sr2lkrfrM Rs : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have G15 := sr2lkrfr_fld (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E15) Rs
    (sr2lkrfr_mem_all Rs).1 (lr := 9) (r := g)
    (by simp [hE15, hE14, hE13, hE12, hE11, hE10, hE9, hE8, hE7, hE6, hE5]) rfl hgR
    (hWn _ (by omega)) hMW
  set E16 := E15 ++ [Rs[g].A] with hE16
  have G16 := sr2lkrfr_fld (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E16) Rs
    (sr2lkrfr_mem_all Rs).2.1 (lr := 9) (r := g)
    (by simp [hE16, hE15, hE14, hE13, hE12, hE11, hE10, hE9, hE8, hE7, hE6, hE5]) rfl hgR
    (hWn _ (by omega)) hMW
  set E17 := E16 ++ [Rs[g].B] with hE17
  -- the Horner code
  have hE17v : E17 = [nc, OUT, PB, CTX, ci, vr, a, PAR, s, g, kk, x, k0, LcT.getD g 0,
      IsPT.getD g 0, Rs[g].A, Rs[g].B] := by
    simp [hE17, hE16, hE15, hE14, hE13, hE12, hE11, hE10, hE9, hE8, hE7, hE6, hE5]
  have hlen17 : E17.length = 17 := by rw [hE17v]; rfl
  have GH := sr2lkrfd_encD (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E17)
    (lD := lD) (lK := 10) (dig := sr2lvkpfrdDig Rs fin) (Dv := Dv) (Kv := kk)
    (td := tf + sr2lvkpfrdDigT Rs x KB M)
    (f := fun cc => F (Rs[g].preF (if IsPT.getD g 0 = 1 then
        x / 2 ^ (k0 + cc * LcT.getD g 0) % 2 ^ LcT.getD g 0 else 0)))
    (by omega) (by omega) (by rw [hE17v]; exact hD) (by rw [hE17v]; rfl)
    (fun cc _ => hF _) hDW (hWn _ (by omega))
    (by have := hWn (kk + 1) (by omega); push_cast at this; exact this)
    (fun j acc cc hcc => by
      rw [hE17v]
      have hccL : cc * LcT.getD g 0 ≤ kk * LcT.getD g 0 := Nat.mul_le_mul_right _ hcc.le
      exact sr2lvkpfrd_dig Rs fin F hgR hM hLcM hIsM (by omega) (by omega) (hWn _ (by omega))
        hfin)
  rw [hlen17] at GH
  refine (Sr2lnkrexG.lett G5 (Sr2lnkrexG.lett G6 (Sr2lnkrexG.lett G7 (Sr2lnkrexG.lett G8
    (Sr2lnkrexG.lett G9 (Sr2lnkrexG.lett G10 (Sr2lnkrexG.lett G11 (Sr2lnkrexG.lett G12
    (Sr2lnkrexG.lett G13 (Sr2lnkrexG.lett G14 (Sr2lnkrexG.lett G15 (Sr2lnkrexG.lett G16
    GH)))))))))))).mono ?_
  unfold sr2lvkpfrdPtT
  omega

end G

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
# Projected wFrame: the donor digit, copy part (`ModSr2LayVisKindProjRamFrDn`)

Prefix `sr2lvkpfrn`. The copy digit of the `abu` code of a donor (`sr2lakfAbuC`): at env length
29 (copy index at level 28) with the donor prefix (ModSr2LayVisKindProjRamFrDp)

    9 g  11 a  12 x  13 k0  14 Lc  15 isP  16 A  17 B  18 E  19 ab  21 tag  22 kb  23 rb
    24 yc  25 fc

it binds `29 kc = k0 + c·Lc`, `30 y`, `31 pre = preF_g y`, `32 acu = pre / B % A`,
`33 cu = pre % B`, `34 k1 = kb + c·yc`, `35 k2 = rb + c·fc`,
`36 key = isP = 1 ? (tag / 2^k1 % 2^yc) · 2^fc + a / 2^k2 % 2^fc : 0`, `37 o = ordOf key acu cu`,
`38 oc = o < E ? o : 0` and returns `(key · E + oc) % ab` (`sr2lvkpfrnV`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Values and the expression -/

/-- The local key of a donor copy. -/
def sr2lvkpfrnKey (isP tag a k1 k2 yc fc : ℕ) : ℕ :=
  if isP = 1 then tag / 2 ^ k1 % 2 ^ yc * 2 ^ fc + a / 2 ^ k2 % 2 ^ fc else 0

/-- The value of the donor copy digit. -/
def sr2lvkpfrnV (R : Sr2IncRec) (ab isP x tag a k0 Lc kb rb yc fc cc : ℕ) : ℕ :=
  (sr2lvkpfrnKey isP tag a (kb + cc * yc) (rb + cc * fc) yc fc * R.E +
    (if R.ordOf (sr2lvkpfrnKey isP tag a (kb + cc * yc) (rb + cc * fc) yc fc)
        (R.preF (if isP = 1 then x / 2 ^ (k0 + cc * Lc) % 2 ^ Lc else 0) / R.B % R.A)
        (R.preF (if isP = 1 then x / 2 ^ (k0 + cc * Lc) % 2 ^ Lc else 0) % R.B) < R.E then
      R.ordOf (sr2lvkpfrnKey isP tag a (kb + cc * yc) (rb + cc * fc) yc fc)
        (R.preF (if isP = 1 then x / 2 ^ (k0 + cc * Lc) % 2 ^ Lc else 0) / R.B % R.A)
        (R.preF (if isP = 1 then x / 2 ^ (k0 + cc * Lc) % 2 ^ Lc else 0) % R.B)
    else 0)) % ab

/-- The donor copy digit (env length 29, copy index at level 28). -/
def sr2lvkpfrnDig (Rs : List Sr2IncRec) : Sr2lnkrexE :=
  lett (add (v 13) (mul (v 28) (v 14))) <|
  lett (eq (v 15) (c 1) (sr2lkrfdFieldE 30 12 29 14) (c 0)) <|
  lett (sr2lkrfrPreE Rs 9 30) <|
  lett (sr2lkrfdModE (Sr2lnkrexE.div (v 31) (v 17)) (v 16)) <|
  lett (sr2lkrfdModE (v 31) (v 17)) <|
  lett (add (v 22) (mul (v 28) (v 24))) <|
  lett (add (v 23) (mul (v 28) (v 25))) <|
  lett (eq (v 15) (c 1)
    (add (mul (sr2lkrfdFieldE 36 21 34 24) (pow2 (v 25))) (sr2lkrfdFieldE 36 11 35 25)) (c 0)) <|
  lett (sr2lkrfrOrdE Rs 9 36 32 33) <|
  lett (Sr2lnkrexE.lt (v 37) (v 18) (v 37) (c 0)) <|
  sr2lkrfdModE (add (mul (v 36) (v 18)) (v 38)) (v 19)

/-- The key bound `2^(2M) (M + 1) + M`. -/
def sr2lvkpfrnKM (M : ℕ) : ℕ := 2 ^ (2 * M) * (M + 1) + M

/-- Time of the donor copy digit. -/
def sr2lvkpfrnDigT (Rs : List Sr2IncRec) (X KB M : ℕ) : ℕ :=
  3000 + 3 * sr2lkrfdLowT X + 90 * KB + 120 * 2 ^ M + sr2lkrfrPreT Rs + sr2lkrfrOrdT Rs +
    300 * M + 60 * sr2lvkpfrnKM M

theorem sr2lvkpfrn_lowT_mono {x y : ℕ} (h : x ≤ y) : sr2lkrfdLowT x ≤ sr2lkrfdLowT y := by
  have := sr2lnkrexm_log2_mono h
  unfold sr2lkrfdLowT
  have := Nat.mul_le_mul (show Nat.log2 x + 1 ≤ Nat.log2 y + 1 by omega)
    (show 30 * Nat.log2 x + 300 ≤ 30 * Nat.log2 y + 300 by omega)
  omega

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
/-- **The donor copy digit.** -/
theorem sr2lvkpfrn_dig (Rs : List Sr2IncRec) {M KB X : ℕ}
    {nc OUT CTX ci vr j PAR s g kk a x k0 Lc isP ab nK tag kb rb yc fc j' acc cc : ℕ}
    (hgR : g < Rs.length) (hM : sr2lkrfrM Rs ≤ M) (hLc : Lc ≤ M) (hisP : isP ≤ M)
    (hab : ab ≤ M) (hab1 : 1 ≤ ab) (hyc : yc ≤ M) (hfc : fc ≤ M)
    (hA1 : 1 ≤ Rs[g].A) (hB1 : 1 ≤ Rs[g].B)
    (hkc : k0 + cc * Lc ≤ KB) (hk1 : kb + cc * yc ≤ KB) (hk2 : rb + cc * fc ≤ KB)
    (hcc : cc ≤ KB) (hx : x ≤ X) (ha : a ≤ X) (htag : tag ≤ X)
    (hW : ((2 ^ KB + KB + 2 * X + 2 * M + g + 2 ^ M + sr2lvkpfrnKM M + 4 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lvkpfrnDig Rs)
      ([nc, OUT, PB, CTX, ci, vr, j, PAR, s, g, kk, a, x, k0, Lc, isP, Rs[g].A, Rs[g].B, Rs[g].E,
        ab, nK, tag, kb, rb, yc, fc] ++ [j', acc] ++ [cc])
      (sr2lvkpfrnV Rs[g] ab isP x tag a k0 Lc kb rb yc fc cc)
      (sr2lvkpfrnDigT Rs X KB M) := by
  have hWn : ∀ n : ℕ, n ≤ 2 ^ KB + KB + 2 * X + 2 * M + g + 2 ^ M + sr2lvkpfrnKM M + 4 →
      (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hW
  have hKB : KB < 2 ^ KB := Nat.lt_two_pow_self
  have hM2 : M < 2 ^ M := Nat.lt_two_pow_self
  have hAM : Rs[g].A ≤ M := by
    have := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).1 g
    unfold sr2lkrfrTA at this; rw [sr2lkrfr_map_get _ _ hgR] at this; omega
  have hBM : Rs[g].B ≤ M := by
    have := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).2.1 g
    unfold sr2lkrfrTB at this; rw [sr2lkrfr_map_get _ _ hgR] at this; omega
  have hEM : Rs[g].E ≤ M := by
    have := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).2.2.1 g
    unfold sr2lkrfrTE at this; rw [sr2lkrfr_map_get _ _ hgR] at this; omega
  have hLowX : ∀ y, y ≤ X → sr2lkrfdLowT y ≤ sr2lkrfdLowT X := fun y hy => sr2lvkpfrn_lowT_mono hy
  have hFT : ∀ y k m, y ≤ X → k ≤ KB → m ≤ M →
      sr2lkrfdFieldT y k m ≤ sr2lkrfdLowT X + 30 * KB + 30 * 2 ^ M + 300 := by
    intro y k m hy hk hm
    have := hLowX y hy
    have : 2 ^ m ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hm
    unfold sr2lkrfdFieldT; omega
  set E29 := [nc, OUT, PB, CTX, ci, vr, j, PAR, s, g, kk, a, x, k0, Lc, isP, Rs[g].A, Rs[g].B,
    Rs[g].E, ab, nK, tag, kb, rb, yc, fc] ++ [j', acc] ++ [cc] with hE29
  have hl29 : E29.length = 29 := by simp [hE29]
  -- 29 kc
  have hcL : cc * Lc ≤ KB := by omega
  have G29 := Sr2lnkrexG.add (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E29)
    (Sr2lnkrexG.vat (k := 13) (y := k0) (by omega) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 28) (y := cc) (by omega) rfl (hWn _ (by omega)))
      (Sr2lnkrexG.vat (k := 14) (y := Lc) (by omega) rfl (hWn _ (by omega))) (hWn _ (by omega)))
    (hWn _ (by omega))
  -- 30 y
  set kc := k0 + cc * Lc with hkcd
  set E30 := E29 ++ [kc] with hE30
  have hl30 : E30.length = 30 := by simp [hE30, hl29]
  have hkc2 : 2 ^ kc ≤ 2 ^ KB := Nat.pow_le_pow_right (by norm_num) hkc
  set y := (if isP = 1 then x / 2 ^ kc % 2 ^ Lc else 0) with hy
  have hyx : y ≤ x := by
    rw [hy]; split_ifs
    · exact (Nat.mod_le _ _).trans (Nat.div_le_self _ _)
    · exact Nat.zero_le _
  have G30 : Sr2lnkrexG W S PB D ν (eq (v 15) (c 1) (sr2lkrfdFieldE 30 12 29 14) (c 0)) E30 y
      (60 + sr2lkrfdFieldT x kc Lc) := by
    have Gf := sr2lkrfd_field (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E30)
      (lx := 12) (lk := 29) (lm := 14) (xv := x) (kv := kc) (mv := Lc) (by omega) (by omega)
      (by omega) rfl rfl rfl
      (by have := hWn (2 * x + 2) (by omega); push_cast at this; exact this) (hWn _ (by omega))
    rw [hl30] at Gf
    have He := Sr2lnkrexG.eq (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E30)
      (p := sr2lkrfdFieldE 30 12 29 14) (q := c 0) (vp := x / 2 ^ kc % 2 ^ Lc) (vq := 0)
      (tp := sr2lkrfdFieldT x kc Lc) (tq := 10)
      (Sr2lnkrexG.vat (k := 15) (y := isP) (by omega) rfl (hWn _ (by omega)))
      (Sr2lnkrexG.c (n := 1) (hWn 1 (by omega))) (fun _ => Gf)
      (fun _ => Sr2lnkrexG.c (n := 0) (hWn 0 (by omega)))
    refine He.mono ?_
    have := le_max_left (sr2lkrfdFieldT x kc Lc) 10
    have := le_max_right (sr2lkrfdFieldT x kc Lc) 10
    unfold sr2lkrfdFieldT at *
    omega
  -- 31 pre
  set E31 := E30 ++ [y] with hE31
  have hl31 : E31.length = 31 := by simp [hE31, hl30]
  have hpre := sr2lvkpfrd_preF_le Rs hgR y
  have G31 := sr2lkrfr_pre (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E31) Rs
    (lr := 9) (ly := 30) (r := g) (y := y) (by omega) rfl (by omega) rfl hgR (hWn _ (by omega))
  -- 32 acu
  set p := Rs[g].preF y with hp
  set E32 := E31 ++ [p] with hE32
  have hl32 : E32.length = 32 := by simp [hE32, hl31]
  have G32p := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E32)
    (k := 31) (y := p) (by omega) rfl (hWn _ (by omega))
  have G32 := sr2lkrfd_mod (Sr2lnkrexG.div G32p (Sr2lnkrexG.vat (k := 17) (y := Rs[g].B) (by omega)
      rfl (hWn _ (by omega))) hB1 (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 16) (y := Rs[g].A) (by omega) rfl (hWn _ (by omega))) hA1
    (hWn _ (by have := Nat.div_le_self p Rs[g].B; omega))
  -- 33 cu
  set ac := p / Rs[g].B % Rs[g].A with hac
  have hacA : ac < Rs[g].A := Nat.mod_lt _ (by omega)
  set E33 := E32 ++ [ac] with hE33
  have hl33 : E33.length = 33 := by simp [hE33, hl32]
  have G33 := sr2lkrfd_mod (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := E33) (k := 31) (y := p) (by omega) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 17) (y := Rs[g].B) (by omega) rfl (hWn _ (by omega))) hB1
    (hWn _ (by omega))
  set cu := p % Rs[g].B with hcu
  have hcuB : cu < Rs[g].B := Nat.mod_lt _ (by omega)
  -- 34 k1, 35 k2
  set E34 := E33 ++ [cu] with hE34
  have hl34 : E34.length = 34 := by simp [hE34, hl33]
  have hc1 : cc * yc ≤ KB := by omega
  have hc2 : cc * fc ≤ KB := by omega
  have G34 := Sr2lnkrexG.add (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E34)
    (Sr2lnkrexG.vat (k := 22) (y := kb) (by omega) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 28) (y := cc) (by omega) rfl (hWn _ (by omega)))
      (Sr2lnkrexG.vat (k := 24) (y := yc) (by omega) rfl (hWn _ (by omega))) (hWn _ (by omega)))
    (hWn _ (by omega))
  set E35 := E34 ++ [kb + cc * yc] with hE35
  have hl35 : E35.length = 35 := by simp [hE35, hl34]
  have G35 := Sr2lnkrexG.add (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E35)
    (Sr2lnkrexG.vat (k := 23) (y := rb) (by omega) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 28) (y := cc) (by omega) rfl (hWn _ (by omega)))
      (Sr2lnkrexG.vat (k := 25) (y := fc) (by omega) rfl (hWn _ (by omega))) (hWn _ (by omega)))
    (hWn _ (by omega))
  -- 36 key
  set E36 := E35 ++ [rb + cc * fc] with hE36
  have hl36 : E36.length = 36 := by simp [hE36, hl35]
  set key := sr2lvkpfrnKey isP tag a (kb + cc * yc) (rb + cc * fc) yc fc with hkey
  have h2y : 2 ^ yc ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hyc
  have h2f : 2 ^ fc ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hfc
  have hKMe : 2 ^ (2 * M) = 2 ^ M * 2 ^ M := by rw [two_mul, pow_add]
  have hkeyB : key ≤ 2 ^ (2 * M) := by
    rw [hkey]; unfold sr2lvkpfrnKey; split_ifs
    · have e1 : tag / 2 ^ (kb + cc * yc) % 2 ^ yc < 2 ^ yc := Nat.mod_lt _ (by positivity)
      have e2 : a / 2 ^ (rb + cc * fc) % 2 ^ fc < 2 ^ fc := Nat.mod_lt _ (by positivity)
      have e3 : tag / 2 ^ (kb + cc * yc) % 2 ^ yc * 2 ^ fc + a / 2 ^ (rb + cc * fc) % 2 ^ fc ≤
          2 ^ yc * 2 ^ fc := by
        have := Nat.mul_le_mul_right (2 ^ fc) (show tag / 2 ^ (kb + cc * yc) % 2 ^ yc + 1 ≤ 2 ^ yc
          by omega)
        rw [add_mul, one_mul] at this; omega
      rw [hKMe]; exact e3.trans (Nat.mul_le_mul h2y h2f)
    · exact Nat.zero_le _
  have hKMb : 2 ^ (2 * M) ≤ sr2lvkpfrnKM M := by
    unfold sr2lvkpfrnKM; nlinarith [Nat.one_le_two_pow (n := 2 * M)]
  have G36 : Sr2lnkrexG W S PB D ν (eq (v 15) (c 1)
      (add (mul (sr2lkrfdFieldE 36 21 34 24) (pow2 (v 25))) (sr2lkrfdFieldE 36 11 35 25)) (c 0))
      E36 key (2 * (sr2lkrfdLowT X + 30 * KB + 30 * 2 ^ M + 300) + 30 * M + 200) := by
    have Gf1 := sr2lkrfd_field (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E36)
      (lx := 21) (lk := 34) (lm := 24) (xv := tag) (kv := kb + cc * yc) (mv := yc) (by omega)
      (by omega) (by omega) rfl rfl rfl
      (by have := hWn (2 * tag + 2) (by omega); push_cast at this; exact this)
      (hWn _ (by have := Nat.pow_le_pow_right (n := 2) (by norm_num) hk1; omega))
    have Gf2 := sr2lkrfd_field (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E36)
      (lx := 11) (lk := 35) (lm := 25) (xv := a) (kv := rb + cc * fc) (mv := fc) (by omega)
      (by omega) (by omega) rfl rfl rfl
      (by have := hWn (2 * a + 2) (by omega); push_cast at this; exact this)
      (hWn _ (by have := Nat.pow_le_pow_right (n := 2) (by norm_num) hk2; omega))
    rw [hl36] at Gf1 Gf2
    have Gp := Sr2lnkrexG.pow2 (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := E36) (k := 25) (y := fc) (by omega) rfl (hWn _ (by omega))) (hWn _ (by omega))
    have e1 : tag / 2 ^ (kb + cc * yc) % 2 ^ yc < 2 ^ yc := Nat.mod_lt _ (by positivity)
    have e2 : a / 2 ^ (rb + cc * fc) % 2 ^ fc < 2 ^ fc := Nat.mod_lt _ (by positivity)
    have hm1 : tag / 2 ^ (kb + cc * yc) % 2 ^ yc * 2 ^ fc ≤ 2 ^ (2 * M) := by
      rw [hKMe]; exact Nat.mul_le_mul (by omega) h2f
    have Gm := Sr2lnkrexG.mul Gf1 Gp (hWn _ (by omega))
    have hsum : tag / 2 ^ (kb + cc * yc) % 2 ^ yc * 2 ^ fc + a / 2 ^ (rb + cc * fc) % 2 ^ fc ≤
        2 ^ (2 * M) := by
      have := Nat.mul_le_mul_right (2 ^ fc) (show tag / 2 ^ (kb + cc * yc) % 2 ^ yc + 1 ≤ 2 ^ yc
        by omega)
      rw [add_mul, one_mul] at this
      rw [hKMe]; exact le_trans (by omega) (Nat.mul_le_mul h2y h2f)
    have Ga := Sr2lnkrexG.add Gm Gf2 (hWn _ (by omega))
    have He := Sr2lnkrexG.eq (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E36)
      (vq := 0) (tq := 10)
      (Sr2lnkrexG.vat (k := 15) (y := isP) (by omega) rfl (hWn _ (by omega)))
      (Sr2lnkrexG.c (n := 1) (hWn 1 (by omega))) (fun _ => Ga)
      (fun _ => Sr2lnkrexG.c (n := 0) (hWn 0 (by omega)))
    have hv : (if isP = 1 then tag / 2 ^ (kb + cc * yc) % 2 ^ yc * 2 ^ fc +
        a / 2 ^ (rb + cc * fc) % 2 ^ fc else 0) = key := by rw [hkey]; rfl
    rw [hv] at He
    refine He.mono ?_
    have t1 := hFT tag (kb + cc * yc) yc htag hk1 hyc
    have t2 := hFT a (rb + cc * fc) fc ha hk2 hfc
    have := le_max_left (sr2lkrfdFieldT tag (kb + cc * yc) yc + (15 + 50 + 30 * fc) + 20 +
      sr2lkrfdFieldT a (rb + cc * fc) fc + 20) 10
    have := le_max_right (sr2lkrfdFieldT tag (kb + cc * yc) yc + (15 + 50 + 30 * fc) + 20 +
      sr2lkrfdFieldT a (rb + cc * fc) fc + 20) 10
    omega
  -- 37 o
  set E37 := E36 ++ [key] with hE37
  have hl37 : E37.length = 37 := by simp [hE37, hl36]
  have G37 := sr2lkrfr_ord (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E37) Rs
    (lr := 9) (lk := 36) (la := 32) (ls := 33) (r := g) (key := key) (a := ac) (s := cu)
    (by omega) rfl (by omega) rfl (by omega) rfl (by omega) rfl hgR hacA hcuB (hWn _ (by omega))
  -- 38 oc
  set o := Rs[g].ordOf key ac cu with ho
  have hoW := G37.le
  set E38 := E37 ++ [o] with hE38
  have hl38 : E38.length = 38 := by simp [hE38, hl37]
  have G38 := Sr2lnkrexG.lt (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E38)
    (vp := o) (vq := 0) (tp := 15) (tq := 10)
    (Sr2lnkrexG.vat (k := 37) (y := o) (by omega) rfl hoW)
    (Sr2lnkrexG.vat (k := 18) (y := Rs[g].E) (by omega) rfl (hWn _ (by omega)))
    (fun _ => Sr2lnkrexG.vat (k := 37) (y := o) (by omega) rfl hoW)
    (fun _ => Sr2lnkrexG.c (n := 0) (hWn 0 (by omega)))
  -- final
  set oc := (if o < Rs[g].E then o else 0) with hoc
  have hocE : oc ≤ M := by rw [hoc]; split_ifs <;> omega
  set E39 := E38 ++ [oc] with hE39
  have hl39 : E39.length = 39 := by simp [hE39, hl38]
  have hkE : key * Rs[g].E ≤ 2 ^ (2 * M) * M := Nat.mul_le_mul hkeyB hEM
  have hKM2 : key * Rs[g].E + oc ≤ sr2lvkpfrnKM M := by
    unfold sr2lvkpfrnKM; nlinarith
  have GF := sr2lkrfd_mod (Sr2lnkrexG.add (Sr2lnkrexG.mul (Sr2lnkrexG.vat (W := W) (S := S)
      (PB := PB) (D := D) (ν := ν) (env := E39) (k := 36) (y := key) (by omega) rfl
        (hWn _ (by omega)))
      (Sr2lnkrexG.vat (k := 18) (y := Rs[g].E) (by omega) rfl (hWn _ (by omega)))
      (hWn _ (by omega)))
      (Sr2lnkrexG.vat (k := 38) (y := oc) (by omega) rfl (hWn _ (by omega))) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 19) (y := ab) (by omega) rfl (hWn _ (by omega))) hab1
    (hWn _ (by omega))
  have hval : (key * Rs[g].E + oc) % ab = sr2lvkpfrnV Rs[g] ab isP x tag a k0 Lc kb rb yc fc cc := by
    rfl
  rw [hval] at GF
  refine (Sr2lnkrexG.lett G29 (Sr2lnkrexG.lett G30 (Sr2lnkrexG.lett G31 (Sr2lnkrexG.lett G32
    (Sr2lnkrexG.lett G33 (Sr2lnkrexG.lett G34 (Sr2lnkrexG.lett G35 (Sr2lnkrexG.lett G36
    (Sr2lnkrexG.lett G37 (Sr2lnkrexG.lett G38 GF)))))))))).mono ?_
  have tF := hFT x kc Lc hx hkc hLc
  have h1 : srDivNatSteps p Rs[g].B ≤ 30 * M + 35 := by
    unfold srDivNatSteps; have := Nat.div_le_self p Rs[g].B; omega
  have h2 : srDivNatSteps (p / Rs[g].B) Rs[g].A ≤ 30 * M + 35 := by
    unfold srDivNatSteps; have := Nat.div_le_self (p / Rs[g].B) Rs[g].A
    have := Nat.div_le_self p Rs[g].B; omega
  have h3 : srDivNatSteps (key * Rs[g].E + oc) ab ≤ 30 * sr2lvkpfrnKM M + 35 := by
    unfold srDivNatSteps; have := Nat.div_le_self (key * Rs[g].E + oc) ab; omega
  have := le_max_left 15 10
  unfold sr2lvkpfrnDigT
  omega

end G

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
# Projected wFrame: the prefix expressions (`ModSr2LayVisKindProjRamFrS`)

Prefix `sr2lvkpfrs`. Expressions for `sr2lkrf2` fills with one entry per row (env
`[1, OUT, PB, CTX, 0]`), context record `CTX = [v, a|j, PAR, ROW, POOL, nP, BIN, numJ]`
(`BIN`, `ROW` = the dense frame's tables, `PAR` = the param block):

* `sr2lvkpfrsOutE`: `BIN[i] + 2^NF · (nP / 2^(nK+FF+FO) + 1) · (ROW[i] / 2^NO)`, `i = v·nP + a`
  (`NF, nK, FF, NO, FO` at `PAR[5, 3, 6, 9, 10]`) — the outer bin `outerN`;
* `sr2lvkpfrsRpE`: `ROW[i] % 2^NOd` (`NOd` at `PAR[7]`) — `rpreN`;
* `sr2lvkpfrsClE`: `v·nP + a` — the class;
* `sr2lvkpfrsMpE` (donors): `j / nP + (numJ / nP + 1) · (a / 2^(nK+FF) % 2^FOd + 2^FOd ·
  (a % 2^nKr))`, `a = POOL[j]` (`FOd, nKr` at `PAR[8, 11]`; long divisions) — `mpreN`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Expressions -/

/-- `CTX[k]` (`CTX` at level 3). -/
def sr2lvkpfrsC (k : ℕ) : Sr2lnkrexE := ld (add (v 3) (c k))

/-- The outer bin. -/
def sr2lvkpfrsOutE : Sr2lnkrexE :=
  lett (ld (v 3)) <|
  lett (sr2lvkpfrsC 1) <|
  lett (sr2lvkpfrsC 2) <|
  lett (add (mul (v 5) (sr2lvkpfrsC 5)) (v 6)) <|
  lett (ld (add (sr2lvkpfrsC 6) (v 8))) <|
  lett (ld (add (sr2lvkpfrsC 3) (v 8))) <|
  lett (sr2lvkpfrdP 9) <|
  lett (sr2lkrfdShrE 12 10 11) <|
  lett (add (add (sr2lvkpfrdP 3) (sr2lvkpfrdP 6)) (sr2lvkpfrdP 10)) <|
  lett (sr2lvkpfrsC 5) <|
  lett (sr2lkrfdShrE 15 14 13) <|
  add (v 9) (mul (mul (pow2 (sr2lvkpfrdP 5)) (add (v 15) (c 1))) (v 12))

/-- The row prefix. -/
def sr2lvkpfrsRpE : Sr2lnkrexE :=
  lett (ld (v 3)) <|
  lett (sr2lvkpfrsC 1) <|
  lett (sr2lvkpfrsC 2) <|
  lett (add (mul (v 5) (sr2lvkpfrsC 5)) (v 6)) <|
  lett (ld (add (sr2lvkpfrsC 3) (v 8))) <|
  lett (sr2lvkpfrdP 7) <|
  sr2lkrfdLowE 11 9 10

/-- The class. -/
def sr2lvkpfrsClE : Sr2lnkrexE := add (mul (ld (v 3)) (sr2lvkpfrsC 5)) (sr2lvkpfrsC 1)

/-- The middle prefix (donors). -/
def sr2lvkpfrsMpE : Sr2lnkrexE :=
  lett (ld (v 3)) <|
  lett (sr2lvkpfrsC 1) <|
  lett (sr2lvkpfrsC 2) <|
  lett (ld (add (sr2lvkpfrsC 4) (v 6))) <|
  lett (sr2lvkpfrsC 5) <|
  lett (sr2lnkrexmLdiv 10 (v 6) (v 9)) <|
  lett (add (sr2lnkrexmLdiv 11 (sr2lvkpfrsC 7) (v 9)) (c 1)) <|
  lett (add (sr2lvkpfrdP 3) (sr2lvkpfrdP 6)) <|
  lett (sr2lvkpfrdP 8) <|
  lett (sr2lkrfdShrE 14 8 12) <|
  lett (sr2lkrfdLowE 15 14 13) <|
  lett (sr2lvkpfrdP 11) <|
  lett (sr2lkrfdLowE 17 8 16) <|
  add (v 10) (mul (v 11) (add (v 15) (mul (pow2 (v 13)) (v 17))))

/-! ## 2. Loads -/

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lvkpfrs_ldc {e : List ℕ} {CTX k y : ℕ} (hl : 3 < e.length) (h3 : e.getD 3 0 = CTX)
    (hk : CTX + k < PB) (hPS : PB ≤ S) (hy : ν (CTX + k) = y)
    (hW : ((max (CTX + k) y : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lvkpfrsC k) e y 60 := by
  have hWn : ∀ n : ℕ, n ≤ max (CTX + k) y → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hW
  exact (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (k := 3) (y := CTX) hl h3 (hWn _ (by omega))) (Sr2lnkrexG.c (n := k)
    (hWn _ (by omega))) (hWn _ (by omega))) (by omega) (Or.inl hk) hy
    (hWn _ (by omega))).mono (by omega)

theorem sr2lvkpfrs_ldp {e : List ℕ} {PAR k y : ℕ} (hl : 7 < e.length) (h7 : e.getD 7 0 = PAR)
    (hk : PAR + k < PB) (hPS : PB ≤ S) (hy : ν (PAR + k) = y)
    (hW : ((max (PAR + k) y : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lvkpfrdP k) e y 60 := by
  have hWn : ∀ n : ℕ, n ≤ max (PAR + k) y → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hW
  exact (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (k := 7) (y := PAR) hl h7 (hWn _ (by omega))) (Sr2lnkrexG.c (n := k)
    (hWn _ (by omega))) (hWn _ (by omega))) (by omega) (Or.inl hk) hy
    (hWn _ (by omega))).mono (by omega)

/-- The common prefix `5 v, 6 a, 7 PAR, 8 i = v·nP + a`. -/
theorem sr2lvkpfrs_pre {nc OUT CTX ci vr a PAR nP Y : ℕ}
    (hc0 : ν CTX = vr) (hc1 : ν (CTX + 1) = a) (hc2 : ν (CTX + 2) = PAR) (hc5 : ν (CTX + 5) = nP)
    (hA : CTX + 7 < PB) (hPA : PAR < PB) (hPS : PB ≤ S) (hY : vr * nP + a + vr + PB ≤ Y)
    (hnY : nP ≤ Y) (hW : ((Y : ℕ) : ℤ) ≤ W) {e : Sr2lnkrexE} {val te : ℕ}
    (he : Sr2lnkrexG W S PB D ν e [nc, OUT, PB, CTX, ci, vr, a, PAR, vr * nP + a] val te) :
    Sr2lnkrexG W S PB D ν (lett (ld (v 3)) <| lett (sr2lvkpfrsC 1) <| lett (sr2lvkpfrsC 2) <|
      lett (add (mul (v 5) (sr2lvkpfrsC 5)) (v 6)) e) [nc, OUT, PB, CTX, ci] val (te + 400) := by
  have hWn : ∀ n : ℕ, n ≤ Y → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hW
  have G5 : Sr2lnkrexG W S PB D ν (ld (v 3)) [nc, OUT, PB, CTX, ci] vr 30 :=
    Sr2lnkrexG.ldv (Sr2lnkrexG.vat (k := 3) (y := CTX) (by simp) rfl (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) (by rw [hc0]) (hWn _ (by omega))
  have G6 := sr2lvkpfrs_ldc (CTX := CTX) (W := W) (D := D) (e := [nc, OUT, PB, CTX, ci] ++ [vr]) (k := 1)
    (by simp) rfl (by omega) hPS hc1 (hWn _ (by omega))
  have G7 := sr2lvkpfrs_ldc (CTX := CTX) (W := W) (D := D) (e := [nc, OUT, PB, CTX, ci] ++ [vr] ++ [a]) (k := 2)
    (by simp) rfl (by omega) hPS hc2 (hWn _ (by omega))
  have G8 := Sr2lnkrexG.add (Sr2lnkrexG.mul (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := [nc, OUT, PB, CTX, ci] ++ [vr] ++ [a] ++ [PAR]) (k := 5) (y := vr)
      (by simp) rfl (hWn _ (by omega)))
    (sr2lvkpfrs_ldc (CTX := CTX) (k := 5) (by simp) rfl (by omega) hPS hc5 (hWn _ (by omega)))
    (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 6) (y := a) (by simp) rfl (hWn _ (by omega))) (hWn _ (by omega))
  have he' : Sr2lnkrexG W S PB D ν e ([nc, OUT, PB, CTX, ci] ++ [vr] ++ [a] ++ [PAR] ++
      [vr * nP + a]) val te := he
  exact (Sr2lnkrexG.lett G5 (Sr2lnkrexG.lett G6 (Sr2lnkrexG.lett G7
    (Sr2lnkrexG.lett G8 he')))).mono (by omega)

/-! ## 3. The outer bin, the row prefix, the class -/

/-- Time of the outer bin. -/
def sr2lvkpfrsOutT (rv nP NF : ℕ) : ℕ := 3000 + sr2lkrfdShrT rv + sr2lkrfdShrT nP + 30 * NF

set_option maxHeartbeats 4000000 in
theorem sr2lvkpfrs_out {nc OUT CTX ci vr a PAR nP BIN ROW bv rv NF nK FF NO FO Y : ℕ}
    (hc0 : ν CTX = vr) (hc1 : ν (CTX + 1) = a) (hc2 : ν (CTX + 2) = PAR)
    (hc3 : ν (CTX + 3) = ROW) (hc5 : ν (CTX + 5) = nP) (hc6 : ν (CTX + 6) = BIN)
    (hb : ν (BIN + (vr * nP + a)) = bv) (hr : ν (ROW + (vr * nP + a)) = rv)
    (hNF : ν (PAR + 5) = NF) (hnK : ν (PAR + 3) = nK) (hFF : ν (PAR + 6) = FF)
    (hNO : ν (PAR + 9) = NO) (hFO : ν (PAR + 10) = FO)
    (hA : CTX + 7 < PB) (hA1 : BIN + (vr * nP + a) < PB) (hA2 : ROW + (vr * nP + a) < PB)
    (hA3 : PAR + 10 < PB) (hPS : PB ≤ S)
    (hY : vr * nP + a + vr + PB + 4 * rv + 4 * nP + 2 ^ NF + NF + NO + nK + FF + FO + 8 +
      2 ^ NF * (nP / 2 ^ (nK + FF + FO) + 1) +
      (bv + 2 ^ NF * (nP / 2 ^ (nK + FF + FO) + 1) * (rv / 2 ^ NO)) ≤ Y)
    (hW : ((Y : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lvkpfrsOutE [nc, OUT, PB, CTX, ci]
      (bv + 2 ^ NF * (nP / 2 ^ (nK + FF + FO) + 1) * (rv / 2 ^ NO))
      (sr2lvkpfrsOutT rv nP NF + 400) := by
  have hWn : ∀ n : ℕ, n ≤ Y → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hW
  have hus : nP / 2 ^ (nK + FF + FO) ≤ nP := Nat.div_le_self _ _
  have hu : rv / 2 ^ NO ≤ rv := Nat.div_le_self _ _
  have hm1 : 2 ^ NF ≤ 2 ^ NF * (nP / 2 ^ (nK + FF + FO) + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hp0 : 0 < 2 ^ NF := Nat.two_pow_pos _
  have hz0 : 0 ≤ nP / 2 ^ (nK + FF + FO) := Nat.zero_le _
  have hz1 : 0 ≤ rv / 2 ^ NO := Nat.zero_le _
  refine sr2lvkpfrs_pre hc0 hc1 hc2 hc5 hA (by omega) hPS (by omega) (by omega) hW ?_
  set E9 : List ℕ := [nc, OUT, PB, CTX, ci, vr, a, PAR, vr * nP + a] with hE9
  have G9 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (sr2lvkpfrs_ldc (CTX := CTX) (W := W) (D := D) (e := E9) (k := 6)
    (by simp [hE9]) rfl (by omega) hPS hc6 (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 8) (y := vr * nP + a) (by simp [hE9]) rfl (hWn _ (by omega)))
    (hWn _ (by omega))) (by omega) (Or.inl hA1) hb (hWn _ (by omega))
  set E10 := E9 ++ [bv] with hE10
  have G10 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (sr2lvkpfrs_ldc (CTX := CTX) (W := W) (D := D) (e := E10) (k := 3)
    (by simp [hE10, hE9]) rfl (by omega) hPS hc3 (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 8) (y := vr * nP + a) (by simp [hE10, hE9]) rfl (hWn _ (by omega)))
    (hWn _ (by omega))) (by omega) (Or.inl hA2) hr (hWn _ (by omega))
  set E11 := E10 ++ [rv] with hE11
  have G11 := sr2lvkpfrs_ldp (PAR := PAR) (W := W) (D := D) (e := E11) (k := 9) (by simp [hE11, hE10, hE9]) rfl
    (by omega) hPS hNO (hWn _ (by omega))
  set E12 := E11 ++ [NO] with hE12
  have hl12 : E12.length = 12 := by simp [hE12, hE11, hE10, hE9]
  have G12 := sr2lkrfd_shr (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E12)
    (lx := 10) (le := 11) (xv := rv) (ev := NO) (by omega) (by omega) rfl rfl
    (by have := hWn (4 * rv + 4) (by omega); push_cast at this; exact this)
    (by have := hWn (NO + 1) (by omega); push_cast at this; exact this)
  rw [hl12] at G12
  set E13 := E12 ++ [rv / 2 ^ NO] with hE13
  have hl13 : 7 < E13.length := by simp [hE13, hl12]
  have G13 := Sr2lnkrexG.add (Sr2lnkrexG.add
    (sr2lvkpfrs_ldp (PAR := PAR) (W := W) (D := D) (e := E13) (k := 3) hl13 rfl (by omega) hPS hnK
      (hWn _ (by omega)))
    (sr2lvkpfrs_ldp (PAR := PAR) (k := 6) hl13 rfl (by omega) hPS hFF (hWn _ (by omega))) (hWn _ (by omega)))
    (sr2lvkpfrs_ldp (PAR := PAR) (k := 10) hl13 rfl (by omega) hPS hFO (hWn _ (by omega))) (hWn _ (by omega))
  set E14 := E13 ++ [nK + FF + FO] with hE14
  have G14 := sr2lvkpfrs_ldc (CTX := CTX) (W := W) (D := D) (e := E14) (k := 5) (by simp [hE14, hE13, hl12]) rfl
    (by omega) hPS hc5 (hWn _ (by omega))
  set E15 := E14 ++ [nP] with hE15
  have hl15 : E15.length = 15 := by simp [hE15, hE14, hE13, hl12]
  have G15 := sr2lkrfd_shr (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E15)
    (lx := 14) (le := 13) (xv := nP) (ev := nK + FF + FO) (by omega) (by omega) rfl rfl
    (by have := hWn (4 * nP + 4) (by omega); push_cast at this; exact this)
    (by have := hWn (nK + FF + FO + 1) (by omega); push_cast at this; exact this)
  rw [hl15] at G15
  set E16 := E15 ++ [nP / 2 ^ (nK + FF + FO)] with hE16
  have hl16 : 7 < E16.length := by simp [hE16, hl15]
  have Gp := Sr2lnkrexG.pow2 (sr2lvkpfrs_ldp (PAR := PAR) (W := W) (D := D) (e := E16) (k := 5) hl16 rfl
    (by omega) hPS hNF (hWn _ (by omega))) (hWn _ (by omega))
  have Gs := Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E16) (k := 15) (y := nP / 2 ^ (nK + FF + FO)) (by simp [hE16, hl15]) rfl
    (hWn _ (by omega))) (Sr2lnkrexG.c (n := 1) (hWn _ (by omega))) (hWn _ (by omega))
  have hm2 : 2 ^ NF * (nP / 2 ^ (nK + FF + FO) + 1) * (rv / 2 ^ NO) ≤ Y := by omega
  have hm3 : 2 ^ NF * (nP / 2 ^ (nK + FF + FO) + 1) ≤ Y := by omega
  have Gm := Sr2lnkrexG.mul (Sr2lnkrexG.mul Gp Gs (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 12) (y := rv / 2 ^ NO) (by simp [hE16, hl15]) rfl (hWn _ (by omega)))
    (hWn _ (by omega))
  have Ga := Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E16) (k := 9) (y := bv) (by simp [hE16, hl15]) rfl (hWn _ (by omega))) Gm
    (hWn _ (by omega))
  refine (Sr2lnkrexG.lett G9 (Sr2lnkrexG.lett G10 (Sr2lnkrexG.lett G11 (Sr2lnkrexG.lett G12
    (Sr2lnkrexG.lett G13 (Sr2lnkrexG.lett G14 (Sr2lnkrexG.lett G15 Ga))))))).mono ?_
  unfold sr2lvkpfrsOutT; omega

theorem sr2lvkpfrs_rp {nc OUT CTX ci vr a PAR nP ROW rv NOd Y : ℕ}
    (hc0 : ν CTX = vr) (hc1 : ν (CTX + 1) = a) (hc2 : ν (CTX + 2) = PAR)
    (hc3 : ν (CTX + 3) = ROW) (hc5 : ν (CTX + 5) = nP)
    (hr : ν (ROW + (vr * nP + a)) = rv) (hNOd : ν (PAR + 7) = NOd)
    (hA : CTX + 7 < PB) (hA2 : ROW + (vr * nP + a) < PB) (hA3 : PAR + 7 < PB) (hPS : PB ≤ S)
    (hY : vr * nP + a + vr + PB + nP + 2 * rv + NOd + 4 ≤ Y) (hW : ((Y : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lvkpfrsRpE [nc, OUT, PB, CTX, ci] (rv % 2 ^ NOd)
      (sr2lkrfdLowT rv + 600) := by
  have hWn : ∀ n : ℕ, n ≤ Y → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hW
  refine sr2lvkpfrs_pre hc0 hc1 hc2 hc5 hA (by omega) hPS (by omega) (by omega) hW ?_
  set E9 : List ℕ := [nc, OUT, PB, CTX, ci, vr, a, PAR, vr * nP + a] with hE9
  have G9 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (sr2lvkpfrs_ldc (CTX := CTX) (W := W) (D := D) (e := E9) (k := 3)
    (by simp [hE9]) rfl (by omega) hPS hc3 (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 8) (y := vr * nP + a) (by simp [hE9]) rfl (hWn _ (by omega)))
    (hWn _ (by omega))) (by omega) (Or.inl hA2) hr (hWn _ (by omega))
  set E10 := E9 ++ [rv] with hE10
  have G10 := sr2lvkpfrs_ldp (PAR := PAR) (W := W) (D := D) (e := E10) (k := 7) (by simp [hE10, hE9]) rfl
    (by omega) hPS hNOd (hWn _ (by omega))
  set E11 := E10 ++ [NOd] with hE11
  have hl11 : E11.length = 11 := by simp [hE11, hE10, hE9]
  have G11 := sr2lkrfd_low (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E11)
    (lx := 9) (le := 10) (xv := rv) (ev := NOd) (by omega) (by omega) rfl rfl
    (by have := hWn (2 * rv + 2) (by omega); push_cast at this; exact this) (hWn _ (by omega))
  rw [hl11] at G11
  exact (Sr2lnkrexG.lett G9 (Sr2lnkrexG.lett G10 G11)).mono (by omega)

theorem sr2lvkpfrs_cl {nc OUT CTX ci vr a nP Y : ℕ}
    (hc0 : ν CTX = vr) (hc1 : ν (CTX + 1) = a) (hc5 : ν (CTX + 5) = nP)
    (hA : CTX + 7 < PB) (hPS : PB ≤ S) (hY : vr * nP + a + vr + PB + nP + 4 ≤ Y)
    (hW : ((Y : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lvkpfrsClE [nc, OUT, PB, CTX, ci] (vr * nP + a) 200 := by
  have hWn : ∀ n : ℕ, n ≤ Y → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hW
  have G0 : Sr2lnkrexG W S PB D ν (ld (v 3)) [nc, OUT, PB, CTX, ci] vr 30 :=
    Sr2lnkrexG.ldv (Sr2lnkrexG.vat (k := 3) (y := CTX) (by simp) rfl (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) (by rw [hc0]) (hWn _ (by omega))
  exact (Sr2lnkrexG.add (Sr2lnkrexG.mul G0 (sr2lvkpfrs_ldc (CTX := CTX) (k := 5) (by simp) rfl (by omega) hPS
    hc5 (hWn _ (by omega))) (hWn _ (by omega)))
    (sr2lvkpfrs_ldc (CTX := CTX) (k := 1) (by simp) rfl (by omega) hPS hc1 (hWn _ (by omega)))
    (hWn _ (by omega))).mono (by omega)

/-- Time of the middle prefix. -/
def sr2lvkpfrsMpT (j numJ nP a KB : ℕ) : ℕ :=
  4000 + sr2lnkrexmLdT j nP + sr2lnkrexmLdT numJ nP + sr2lkrfdShrT a + 2 * sr2lkrfdLowT a +
    30 * KB

set_option maxHeartbeats 4000000 in
theorem sr2lvkpfrs_mp {nc OUT CTX ci vr j PAR POOL nP numJ a nK FF FOd nKr KB Y : ℕ}
    (hc0 : ν CTX = vr) (hc1 : ν (CTX + 1) = j) (hc2 : ν (CTX + 2) = PAR)
    (hc4 : ν (CTX + 4) = POOL) (hc5 : ν (CTX + 5) = nP) (hc7 : ν (CTX + 7) = numJ)
    (hpa : ν (POOL + j) = a) (hnK : ν (PAR + 3) = nK) (hFF : ν (PAR + 6) = FF)
    (hFOd : ν (PAR + 8) = FOd) (hnKr : ν (PAR + 11) = nKr)
    (hA : CTX + 7 < PB) (hA1 : POOL + j < PB) (hA3 : PAR + 11 < PB) (hPS : PB ≤ S)
    (hnP : 1 ≤ nP) (hK : nK + FF + FOd ≤ KB) (hKr : nKr ≤ KB)
    (hY : 16 * (j + numJ + nP + 2) + vr + PB + 2 ^ KB + KB + 4 * a + 4 +
      (j / nP + (numJ / nP + 1) * (a / 2 ^ (nK + FF) % 2 ^ FOd + 2 ^ FOd * (a % 2 ^ nKr))) ≤ Y)
    (hW : ((Y : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lvkpfrsMpE [nc, OUT, PB, CTX, ci]
      (j / nP + (numJ / nP + 1) * (a / 2 ^ (nK + FF) % 2 ^ FOd + 2 ^ FOd * (a % 2 ^ nKr)))
      (sr2lvkpfrsMpT j numJ nP a KB) := by
  have hWn : ∀ n : ℕ, n ≤ Y → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hW
  have hp0 : 0 < 2 ^ FOd := Nat.two_pow_pos _
  have hz0 : 0 ≤ j / nP := Nat.zero_le _
  have hz1 : 0 ≤ numJ / nP := Nat.zero_le _
  have hz2 : 0 ≤ a / 2 ^ (nK + FF) := Nat.zero_le _
  have hz3 : 0 ≤ a / 2 ^ (nK + FF) % 2 ^ FOd := Nat.zero_le _
  have hz4 : 0 ≤ a % 2 ^ nKr := Nat.zero_le _
  have hKB2 : KB < 2 ^ KB := Nat.lt_two_pow_self
  have hF2 : 2 ^ FOd ≤ 2 ^ KB := Nat.pow_le_pow_right (by norm_num) (by omega)
  set E5 : List ℕ := [nc, OUT, PB, CTX, ci] with hE5
  have G5 : Sr2lnkrexG W S PB D ν (ld (v 3)) E5 vr 30 :=
    Sr2lnkrexG.ldv (Sr2lnkrexG.vat (k := 3) (y := CTX) (by simp [hE5]) rfl (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) (by rw [hc0]) (hWn _ (by omega))
  set E6 := E5 ++ [vr] with hE6
  have G6 := sr2lvkpfrs_ldc (CTX := CTX) (W := W) (D := D) (e := E6) (k := 1) (by simp [hE6, hE5]) rfl
    (by omega) hPS hc1 (hWn _ (by omega))
  set E7 := E6 ++ [j] with hE7
  have G7 := sr2lvkpfrs_ldc (CTX := CTX) (W := W) (D := D) (e := E7) (k := 2) (by simp [hE7, hE6, hE5]) rfl
    (by omega) hPS hc2 (hWn _ (by omega))
  set E8 := E7 ++ [PAR] with hE8
  have G8 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (sr2lvkpfrs_ldc (CTX := CTX) (W := W) (D := D) (e := E8) (k := 4)
    (by simp [hE8, hE7, hE6, hE5]) rfl (by omega) hPS hc4 (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 6) (y := j) (by simp [hE8, hE7, hE6, hE5]) rfl (hWn _ (by omega)))
    (hWn _ (by omega))) (by omega) (Or.inl hA1) hpa (hWn _ (by omega))
  set E9 := E8 ++ [a] with hE9
  have G9 := sr2lvkpfrs_ldc (CTX := CTX) (W := W) (D := D) (e := E9) (k := 5) (by simp [hE9, hE8, hE7, hE6, hE5])
    rfl (by omega) hPS hc5 (hWn _ (by omega))
  set E10 := E9 ++ [nP] with hE10
  have hl10 : E10.length = 10 := by simp [hE10, hE9, hE8, hE7, hE6, hE5]
  have G10 := Sr2lnkrexG.ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E10)
    (a := v 6) (b := v 9) hl10
    (Sr2lnkrexG.vat (k := 6) (y := j) (by omega) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 9) (y := nP) (by simp [hl10]) (by
      rw [sr2lkrfd_gdL (by omega)]; rfl) (hWn _ (by omega))) hnP (hWn _ (by omega))
  set E11 := E10 ++ [j / nP] with hE11
  have hl11 : E11.length = 11 := by simp [hE11, hl10]
  have G11a := Sr2lnkrexG.ldiv (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E11)
    (a := sr2lvkpfrsC 7) (b := v 9) hl11
    (sr2lvkpfrs_ldc (CTX := CTX) (k := 7) (by omega) rfl (by omega) hPS hc7 (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 9) (y := nP) (by simp [hl11]) (by
      rw [sr2lkrfd_gdL (by omega)]; rfl) (hWn _ (by omega))) hnP (hWn _ (by omega))
  have hqJ : numJ / nP ≤ numJ := Nat.div_le_self _ _
  have G11 := Sr2lnkrexG.add G11a (Sr2lnkrexG.c (n := 1) (hWn _ (by omega))) (hWn _ (by omega))
  set SL := numJ / nP + 1 with hSL
  set E12 := E11 ++ [SL] with hE12
  have hl12 : E12.length = 12 := by simp [hE12, hl11]
  have G12 := Sr2lnkrexG.add
    (sr2lvkpfrs_ldp (PAR := PAR) (W := W) (D := D) (e := E12) (k := 3) (by omega) rfl (by omega) hPS hnK
      (hWn _ (by omega)))
    (sr2lvkpfrs_ldp (PAR := PAR) (k := 6) (by omega) rfl (by omega) hPS hFF (hWn _ (by omega)))
    (hWn _ (by omega))
  set E13 := E12 ++ [nK + FF] with hE13
  have hl13 : E13.length = 13 := by simp [hE13, hl12]
  have G13 := sr2lvkpfrs_ldp (PAR := PAR) (W := W) (D := D) (e := E13) (k := 8) (by omega) rfl (by omega) hPS
    hFOd (hWn _ (by omega))
  set E14 := E13 ++ [FOd] with hE14
  have hl14 : E14.length = 14 := by simp [hE14, hl13]
  have G14 := sr2lkrfd_shr (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E14)
    (lx := 8) (le := 12) (xv := a) (ev := nK + FF) (by omega) (by omega) rfl rfl
    (by have := hWn (4 * a + 4) (by omega); push_cast at this; exact this)
    (by have := hWn (nK + FF + 1) (by omega); push_cast at this; exact this)
  rw [hl14] at G14
  set sh := a / 2 ^ (nK + FF) with hsh
  have hsha : sh ≤ a := Nat.div_le_self _ _
  set E15 := E14 ++ [sh] with hE15
  have hl15 : E15.length = 15 := by simp [hE15, hl14]
  have G15 := sr2lkrfd_low (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E15)
    (lx := 14) (le := 13) (xv := sh) (ev := FOd) (by omega) (by omega) rfl rfl
    (by have := hWn (2 * sh + 2) (by omega); push_cast at this; exact this) (hWn _ (by omega))
  rw [hl15] at G15
  set dS := sh % 2 ^ FOd with hdS
  set E16 := E15 ++ [dS] with hE16
  have hl16 : E16.length = 16 := by simp [hE16, hl15]
  have G16 := sr2lvkpfrs_ldp (PAR := PAR) (W := W) (D := D) (e := E16) (k := 11) (by omega) rfl (by omega) hPS
    hnKr (hWn _ (by omega))
  set E17 := E16 ++ [nKr] with hE17
  have hl17 : E17.length = 17 := by simp [hE17, hl16]
  have G17 := sr2lkrfd_low (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E17)
    (lx := 8) (le := 16) (xv := a) (ev := nKr) (by omega) (by omega) rfl rfl
    (by have := hWn (2 * a + 2) (by omega); push_cast at this; exact this) (hWn _ (by omega))
  rw [hl17] at G17
  set lo := a % 2 ^ nKr with hlo
  set E18 := E17 ++ [lo] with hE18
  have hl18 : E18.length = 18 := by simp [hE18, hl17]
  have hin : dS + 2 ^ FOd * lo ≤ SL * (dS + 2 ^ FOd * lo) := Nat.le_mul_of_pos_left _ (by omega)
  have hin2 : 2 ^ FOd * lo ≤ dS + 2 ^ FOd * lo := by omega
  have GF := Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E18) (k := 10) (y := j / nP) (by omega) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 11) (y := SL) (by omega) rfl (hWn _ (by omega)))
      (Sr2lnkrexG.add (Sr2lnkrexG.vat (k := 15) (y := dS) (by omega) rfl (hWn _ (by omega)))
        (Sr2lnkrexG.mul (Sr2lnkrexG.pow2 (Sr2lnkrexG.vat (k := 13) (y := FOd) (by omega) rfl
          (hWn _ (by omega))) (hWn _ (by omega)))
          (Sr2lnkrexG.vat (k := 17) (y := lo) (by omega) rfl (hWn _ (by
            have := Nat.mod_le a (2 ^ nKr); omega))) (hWn _ (by omega))) (hWn _ (by omega)))
      (hWn _ (by omega))) (hWn _ (by omega))
  have hval : j / nP + SL * (dS + 2 ^ FOd * lo) =
      j / nP + (numJ / nP + 1) * (a / 2 ^ (nK + FF) % 2 ^ FOd + 2 ^ FOd * (a % 2 ^ nKr)) := rfl
  rw [hval] at GF
  refine (Sr2lnkrexG.lett G5 (Sr2lnkrexG.lett G6 (Sr2lnkrexG.lett G7 (Sr2lnkrexG.lett G8
    (Sr2lnkrexG.lett G9 (Sr2lnkrexG.lett G10 (Sr2lnkrexG.lett G11 (Sr2lnkrexG.lett G12
    (Sr2lnkrexG.lett G13 (Sr2lnkrexG.lett G14 (Sr2lnkrexG.lett G15 (Sr2lnkrexG.lett G16
    (Sr2lnkrexG.lett G17 GF))))))))))))).mono ?_
  have := sr2lvkpfrn_lowT_mono hsha
  unfold sr2lvkpfrsMpT
  omega

end G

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
# Projected wFrame: the donor digit expression (`ModSr2LayVisKindProjRamFrDp`)

Prefix `sr2lvkpfrp`. The expression `sr2lvkpfrpE Rs LcT IsPT AbT YcT FcT nb` fills one entry
`ci = s·nb + g` of the donor digit table (fill `sr2lkrf2` over donors `(v, j)`, env
`[nc, OUT, PB, CTX, ci]`, context record `CTX = [v, j, PAR, ROW, POOL, nP]`). It binds

    5 v  6 j  7 PAR  8 s = ci / nb  9 g = ci − s·nb  10 kk = PAR[39 + 16g]
    11 a = POOL[j]  12 x = ROW[v·nP + a]  13 k0 = PAR[7] + s·PAR[18] + PAR[40 + 16g]
    14 Lc  15 isP  16 A  17 B  18 E  19 ab   (tables at g)
    20 nK = PAR[3]  21 tag = a % 2^nK
    22 kb = PAR[11] + s·PAR[20] + PAR[42 + 16g]
    23 rb = PAR[3] + PAR[6] + PAR[8] + s·PAR[19] + PAR[41 + 16g]
    24 yc  25 fc   (tables at g)

and returns `sr2itEncD ab (sr2lvkpfrnV Rs[g] ab isP x tag a k0 Lc kb rb yc fc) kk`
(`sr2lvkpfrp_dn`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- `PAR[k + 16 g]` (`PAR` at level 7, `g` at level 9). -/
def sr2lvkpfrpG (k : ℕ) : Sr2lnkrexE := ld (add (add (v 7) (c k)) (mul (c 16) (v 9)))

/-- **The donor digit expression.** -/
def sr2lvkpfrpE (Rs : List Sr2IncRec) (LcT IsPT AbT YcT FcT : List ℕ) (nb : ℕ) : Sr2lnkrexE :=
  lett (ld (v 3)) <|
  lett (ld (add (v 3) (c 1))) <|
  lett (ld (add (v 3) (c 2))) <|
  lett (Sr2lnkrexE.div (v 4) (c nb)) <|
  lett (sub (v 4) (mul (v 8) (c nb))) <|
  lett (sr2lvkpfrpG 39) <|
  lett (ld (add (ld (add (v 3) (c 4))) (v 6))) <|
  lett (ld (add (ld (add (v 3) (c 3))) (add (mul (v 5) (ld (add (v 3) (c 5)))) (v 11)))) <|
  lett (add (add (sr2lvkpfrdP 7) (mul (v 8) (sr2lvkpfrdP 18))) (sr2lvkpfrpG 40)) <|
  lett (tab LcT (v 9)) <|
  lett (tab IsPT (v 9)) <|
  lett (tab (sr2lkrfrTA Rs) (v 9)) <|
  lett (tab (sr2lkrfrTB Rs) (v 9)) <|
  lett (tab (sr2lkrfrTE Rs) (v 9)) <|
  lett (tab AbT (v 9)) <|
  lett (sr2lvkpfrdP 3) <|
  lett (sr2lkrfdLowE 21 11 20) <|
  lett (add (add (sr2lvkpfrdP 11) (mul (v 8) (sr2lvkpfrdP 20))) (sr2lvkpfrpG 42)) <|
  lett (add (add (add (add (sr2lvkpfrdP 3) (sr2lvkpfrdP 6)) (sr2lvkpfrdP 8))
    (mul (v 8) (sr2lvkpfrdP 19))) (sr2lvkpfrpG 41)) <|
  lett (tab YcT (v 9)) <|
  lett (tab FcT (v 9)) <|
  sr2lkrfdEncDE 26 19 10 (sr2lvkpfrnDig Rs)

/-- Time of the donor digit expression. -/
def sr2lvkpfrpT (Rs : List Sr2IncRec) (X KB M ci nb kk : ℕ) : ℕ :=
  5000 + srDivNatSteps ci nb + 120 * (M + 1) + 4 * sr2lkrfrTT Rs + sr2lkrfdLowT X +
    sr2lkrfdEncDT kk (sr2lvkpfrnDigT Rs X KB M)

theorem sr2lvkpfrp_getD_le {l : List ℕ} {M : ℕ} (h : ∀ y ∈ l, y ≤ M) (g : ℕ) : l.getD g 0 ≤ M := by
  by_cases hg : g < l.length
  · rw [List.getD_eq_getElem _ _ hg]; exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

/-- Opaque (to `omega`) bundle of env facts. -/
def sr2lvkpfrpBd (e : List ℕ) (CTX PAR s g : ℕ) : Prop :=
  e.getD 3 0 = CTX ∧ e.getD 7 0 = PAR ∧ e.getD 8 0 = s ∧ e.getD 9 0 = g

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The donor digit expression**: value `sr2itEncD ab (sr2lvkpfrnV …) kk`. -/
theorem sr2lvkpfrp_dn (Rs : List Sr2IncRec) (LcT IsPT AbT YcT FcT : List ℕ) (nb : ℕ)
    {M KB X : ℕ}
    {nc OUT CTX ci vr j PAR ROW POOL nP a x nK FF NOd FOd nKr RW0 RW1 RW2 pr0 pr1 pr2 kk s g : ℕ}
    (hci : ci = s * nb + g) (hg : g < nb) (hgR : g < Rs.length) (hnP : 1 ≤ nP)
    (hc0 : ν CTX = vr) (hc1 : ν (CTX + 1) = j) (hc2 : ν (CTX + 2) = PAR)
    (hc3 : ν (CTX + 3) = ROW) (hc4 : ν (CTX + 4) = POOL) (hc5 : ν (CTX + 5) = nP)
    (hpa : ν (POOL + j) = a) (hx : ν (ROW + (vr * nP + a)) = x)
    (hnK : ν (PAR + 3) = nK) (hFF : ν (PAR + 6) = FF) (hNOd : ν (PAR + 7) = NOd)
    (hFOd : ν (PAR + 8) = FOd) (hnKr : ν (PAR + 11) = nKr)
    (hR0 : ν (PAR + 18) = RW0) (hR1 : ν (PAR + 19) = RW1) (hR2 : ν (PAR + 20) = RW2)
    (hkk : ν (PAR + 39 + 16 * g) = kk) (hp0 : ν (PAR + 40 + 16 * g) = pr0)
    (hp1 : ν (PAR + 41 + 16 * g) = pr1) (hp2 : ν (PAR + 42 + 16 * g) = pr2)
    (hA1 : CTX + 5 < PB) (hA2 : PAR + 42 + 16 * g < PB) (hA3 : ROW + (vr * nP + a) < PB)
    (hA4 : POOL + j < PB) (hPS : PB ≤ S)
    (hM : sr2lkrfrM Rs ≤ M) (hT : ∀ l ∈ [LcT, IsPT, AbT, YcT, FcT], (∀ y ∈ l, y ≤ M) ∧ l.length ≤ M)
    (hAb1 : 1 ≤ AbT.getD g 0) (hRA : 1 ≤ Rs[g].A) (hRB : 1 ≤ Rs[g].B)
    (hK0 : NOd + s * RW0 + pr0 + kk * LcT.getD g 0 ≤ KB)
    (hK1 : nKr + s * RW2 + pr2 + kk * YcT.getD g 0 ≤ KB)
    (hK2 : nK + FF + FOd + s * RW1 + pr1 + kk * FcT.getD g 0 ≤ KB) (hkkB : kk ≤ KB)
    (hxX : x ≤ X) (haX : a ≤ X)
    (hW : ((2 ^ KB + KB + 2 * X + 2 * M + PB + ci + nb + nP + RW0 + RW1 + RW2 + 2 ^ M +
      sr2lvkpfrnKM M + 8 : ℕ) : ℤ) ≤ W)
    (hDW : ((AbT.getD g 0 ^ kk : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lvkpfrpE Rs LcT IsPT AbT YcT FcT nb) [nc, OUT, PB, CTX, ci]
      (sr2itEncD (AbT.getD g 0) (sr2lvkpfrnV Rs[g] (AbT.getD g 0) (IsPT.getD g 0) x (a % 2 ^ nK) a
        (NOd + s * RW0 + pr0) (LcT.getD g 0) (nKr + s * RW2 + pr2)
        (nK + FF + FOd + s * RW1 + pr1) (YcT.getD g 0) (FcT.getD g 0)) kk)
      (sr2lvkpfrpT Rs X KB M ci nb kk) := by
  have hWn : ∀ n : ℕ, n ≤ 2 ^ KB + KB + 2 * X + 2 * M + PB + ci + nb + nP + RW0 + RW1 + RW2 +
      2 ^ M + sr2lvkpfrnKM M + 8 → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hW
  have hKB2 : KB < 2 ^ KB := Nat.lt_two_pow_self
  have hM2 : 0 < 2 ^ M := Nat.two_pow_pos _
  have hMM : M < 2 ^ M := Nat.lt_two_pow_self
  have hsn : s * nb ≤ ci := by omega
  have hvr : vr ≤ vr * nP := Nat.le_mul_of_pos_right _ hnP
  have hsx : ∀ y, y ≤ s * y ∨ s = 0 := fun y => by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact Or.inr h
    · exact Or.inl (Nat.le_mul_of_pos_left _ h)
  have hsb : s ≤ ci := by have := Nat.le_mul_of_pos_right s (show 0 < nb by omega); omega
  obtain ⟨⟨hLcT, hLcL⟩, ⟨hIsT, hIsL⟩, ⟨hAbT, hAbL⟩, ⟨hYcT, hYcL⟩, ⟨hFcT, hFcL⟩⟩ :
      ((∀ y ∈ LcT, y ≤ M) ∧ LcT.length ≤ M) ∧ ((∀ y ∈ IsPT, y ≤ M) ∧ IsPT.length ≤ M) ∧
      ((∀ y ∈ AbT, y ≤ M) ∧ AbT.length ≤ M) ∧ ((∀ y ∈ YcT, y ≤ M) ∧ YcT.length ≤ M) ∧
      ((∀ y ∈ FcT, y ≤ M) ∧ FcT.length ≤ M) := by simpa using hT
  have hLcM := sr2lvkpfrp_getD_le hLcT g
  have hIsM := sr2lvkpfrp_getD_le hIsT g
  have hAbM := sr2lvkpfrp_getD_le hAbT g
  have hYcM := sr2lvkpfrp_getD_le hYcT g
  have hFcM := sr2lvkpfrp_getD_le hFcT g
  have hMW : ((sr2lkrfrM Rs : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast hM) (hWn M (by omega))
  -- generic loads
  have Ld : ∀ (e : List ℕ) (k y : ℕ), CTX + k < PB → ν (CTX + k) = y → (y : ℤ) ≤ W →
      3 < e.length → e.getD 3 0 = CTX →
      Sr2lnkrexG W S PB D ν (ld (add (v 3) (c k))) e y 60 := by
    intro e k y hk hy hyW he3 hg3
    have := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (k := 3) (y := CTX) he3 hg3 (hWn _ (by omega))) (Sr2lnkrexG.c (n := k)
      (hWn _ (by omega))) (hWn _ (by omega))) (by omega) (Or.inl hk) hy hyW
    exact this.mono (by omega)
  have LdP : ∀ (e : List ℕ) (k y : ℕ), PAR + k < PB → ν (PAR + k) = y → (y : ℤ) ≤ W →
      7 < e.length → e.getD 7 0 = PAR → Sr2lnkrexG W S PB D ν (sr2lvkpfrdP k) e y 60 := by
    intro e k y hk hy hyW he hg7
    have := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (k := 7) (y := PAR) he hg7 (hWn _ (by omega))) (Sr2lnkrexG.c (n := k)
      (hWn _ (by omega))) (hWn _ (by omega))) (by omega) (Or.inl hk) hy hyW
    exact this.mono (by omega)
  have LdG : ∀ (e : List ℕ) (k y : ℕ), k ≤ 42 → PAR + k + 16 * g < PB →
      ν (PAR + k + 16 * g) = y → (y : ℤ) ≤ W → 9 < e.length → e.getD 7 0 = PAR →
      e.getD 9 0 = g → Sr2lnkrexG W S PB D ν (sr2lvkpfrpG k) e y 125 := by
    intro e k y hk42 hk hy hyW he hg7 hg9
    have := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S)
      (PB := PB) (D := D) (ν := ν) (k := 7) (y := PAR) (by omega) hg7 (hWn _ (by omega)))
      (Sr2lnkrexG.c (n := k) (hWn _ (by omega))) (hWn _ (by omega)))
      (Sr2lnkrexG.mul (Sr2lnkrexG.c (n := 16) (hWn _ (by omega)))
        (Sr2lnkrexG.vat (k := 9) (y := g) he hg9 (hWn _ (by omega))) (hWn _ (by omega)))
      (hWn _ (by omega))) (by omega) (Or.inl hk) hy hyW
    exact this.mono (by omega)
  have Tb : ∀ (e : List ℕ) (l : List ℕ), e.getD 9 0 = g → 9 < e.length → (∀ y ∈ l, y ≤ M) →
      l.length ≤ M → Sr2lnkrexG W S PB D ν (tab l (v 9)) e (l.getD g 0) (15 + 15 * (M + 1)) := by
    intro e l he hl hlM hlL
    refine (Sr2lnkrexG.tab (Sr2lnkrexG.vat (k := 9) (y := g) hl he (hWn _ (by omega)))
      (fun y hy => hWn _ (by have := hlM y hy; omega)) (hWn _ (by omega))).mono (by omega)
  have Fl : ∀ (e : List ℕ) (f : Sr2IncRec → ℕ), Rs.map f ∈ sr2lkrfrAll Rs → e.getD 9 0 = g →
      9 < e.length → Sr2lnkrexG W S PB D ν (tab (Rs.map f) (v 9)) e (f Rs[g]) (sr2lkrfrTT Rs) :=
    fun e f hf he hl => sr2lkrfr_fld (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e) Rs
      hf hl he hgR (hWn _ (by omega)) hMW
  have hAM : Rs[g].A ≤ M := by
    have := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).1 g
    unfold sr2lkrfrTA at this; rw [sr2lkrfr_map_get _ _ hgR] at this; omega
  have hBM : Rs[g].B ≤ M := by
    have := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).2.1 g
    unfold sr2lkrfrTB at this; rw [sr2lkrfr_map_get _ _ hgR] at this; omega
  have hEM : Rs[g].E ≤ M := by
    have := sr2lkrfr_ent_le Rs (sr2lkrfr_mem_all Rs).2.2.1 g
    unfold sr2lkrfrTE at this; rw [sr2lkrfr_map_get _ _ hgR] at this; omega
  -- 5..7
  set E5 : List ℕ := [nc, OUT, PB, CTX, ci] with hE5
  have G5 : Sr2lnkrexG W S PB D ν (ld (v 3)) E5 vr 30 :=
    Sr2lnkrexG.ldv (Sr2lnkrexG.vat (k := 3) (y := CTX) (by simp [hE5]) rfl (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) (by rw [hc0]) (hWn _ (by omega))
  set E6 := E5 ++ [vr] with hE6
  have G6 := Ld E6 1 j (by omega) hc1 (hWn _ (by omega)) (by simp [hE6, hE5]) rfl
  set E7 := E6 ++ [j] with hE7
  have G7 := Ld E7 2 PAR (by omega) hc2 (hWn _ (by omega)) (by simp [hE7, hE6, hE5]) rfl
  -- 8 s, 9 g
  set E8 := E7 ++ [PAR] with hE8
  have hnb1 : 1 ≤ nb := by omega
  have hsv : ci / nb = s := by rw [hci]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt hg, zero_add]
  have G8 := Sr2lnkrexG.div (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E8) (k := 4) (y := ci) (by simp [hE8, hE7, hE6, hE5]) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.c (n := nb) (hWn _ (by omega))) hnb1 (hWn _ (by omega))
  rw [hsv] at G8
  set E9 := E8 ++ [s] with hE9
  have G9 := Sr2lnkrexG.sub (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E9) (k := 4) (y := ci) (by simp [hE9, hE8, hE7, hE6, hE5]) rfl (hWn _ (by omega)))
    (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 8) (y := s) (by simp [hE9, hE8, hE7, hE6, hE5]) rfl
      (hWn _ (by omega))) (Sr2lnkrexG.c (n := nb) (hWn _ (by omega))) (hWn _ (by omega)))
  rw [show ci - s * nb = g by omega] at G9
  -- 10 kk
  set E10 := E9 ++ [g] with hE10
  have G10 := LdG E10 39 kk (by omega) (by omega) hkk (hWn _ (by omega))
    (by simp [hE10, hE9, hE8, hE7, hE6, hE5]) rfl rfl
  -- 11 a
  set E11 := E10 ++ [kk] with hE11
  have G11 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Ld E11 4 POOL (by omega) hc4 (hWn _ (by omega))
    (by simp [hE11, hE10, hE9, hE8, hE7, hE6, hE5]) rfl)
    (Sr2lnkrexG.vat (k := 6) (y := j) (by simp [hE11, hE10, hE9, hE8, hE7, hE6, hE5]) rfl
      (hWn _ (by omega))) (hWn _ (by omega))) (by omega) (Or.inl hA4) hpa (hWn _ (by omega))
  -- 12 x
  set E12 := E11 ++ [a] with hE12
  have hl12 : 3 < E12.length := by simp [hE12, hE11, hE10, hE9, hE8, hE7, hE6, hE5]
  have hl12b : 11 < E12.length := by simp [hE12, hE11, hE10, hE9, hE8, hE7, hE6, hE5]
  have G12 := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Ld E12 3 ROW (by omega) hc3 (hWn _ (by omega)) hl12 rfl)
    (Sr2lnkrexG.add (Sr2lnkrexG.mul
      (Sr2lnkrexG.vat (k := 5) (y := vr) (by omega) rfl (hWn _ (by omega)))
      (Ld E12 5 nP (by omega) hc5 (hWn _ (by omega)) hl12 rfl) (hWn _ (by omega)))
      (Sr2lnkrexG.vat (k := 11) (y := a) (by simp [hE12, hE11, hE10, hE9, hE8, hE7, hE6, hE5]) rfl
        (hWn _ (by omega))) (hWn _ (by omega))) (hWn _ (by omega))) (by omega) (Or.inl hA3) hx
    (hWn _ (by omega))
  -- 13 k0
  set E13 := E12 ++ [x] with hE13
  have hl13 : 9 < E13.length := by simp [hE13, hE12, hE11, hE10, hE9, hE8, hE7, hE6, hE5]
  have G13 := Sr2lnkrexG.add (Sr2lnkrexG.add (LdP E13 7 NOd (by omega) hNOd (hWn _ (by omega))
      (by omega) rfl)
    (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 8) (y := s) (by omega) rfl (hWn _ (by omega)))
      (LdP E13 18 RW0 (by omega) hR0 (hWn _ (by omega)) (by omega) rfl) (hWn _ (by omega)))
      (hWn _ (by omega)))
    (LdG E13 40 pr0 (by omega) (by omega) hp0 (hWn _ (by omega)) hl13 rfl rfl)
    (hWn _ (by omega))
  -- 14..19 tables
  obtain ⟨k0, hk0⟩ : ∃ k : ℕ, k = NOd + s * RW0 + pr0 := ⟨_, rfl⟩
  have Ap : ∀ (e : List ℕ) (y k v : ℕ), e.getD k 0 = v → k < e.length → (e ++ [y]).getD k 0 = v :=
    fun e y k v h hk => by rw [List.getD_append _ _ _ _ hk]; exact h
  have hg13 : E13.getD 9 0 = g := rfl
  have BdAp : ∀ (e : List ℕ) (y : ℕ), sr2lvkpfrpBd e CTX PAR s g → 9 < e.length →
      sr2lvkpfrpBd (e ++ [y]) CTX PAR s g := fun e y h hk => by
    unfold sr2lvkpfrpBd at h ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [List.getD_append _ _ _ _ (by omega)] <;> simp only [h]
  have hB13 : sr2lvkpfrpBd E13 CTX PAR s g := ⟨rfl, rfl, rfl, rfl⟩
  have hn13 : E13.length = 13 := by simp [hE13, hE12, hE11, hE10, hE9, hE8, hE7, hE6, hE5]
  obtain ⟨E14, hE14⟩ : ∃ E : List ℕ, E = E13 ++ [k0] := ⟨_, rfl⟩
  have hB14 : sr2lvkpfrpBd E14 CTX PAR s g := by rw [hE14]; exact BdAp _ _ hB13 (by omega)
  have hn14 : E14.length = 14 := by simp only [hE14, List.length_append, List.length_singleton, hn13]
  have hg14 : E14.getD 9 0 = g := by rw [hE14]; exact Ap _ _ _ _ hg13 (by omega)
  have G14 := Tb E14 LcT hg14 (by omega) hLcT hLcL
  obtain ⟨E15, hE15⟩ : ∃ E : List ℕ, E = E14 ++ [LcT.getD g 0] := ⟨_, rfl⟩
  have hB15 : sr2lvkpfrpBd E15 CTX PAR s g := by rw [hE15]; exact BdAp _ _ hB14 (by omega)
  have hn15 : E15.length = 15 := by simp only [hE15, List.length_append, List.length_singleton, hn14]
  have hg15 : E15.getD 9 0 = g := by rw [hE15]; exact Ap _ _ _ _ hg14 (by omega)
  have G15 := Tb E15 IsPT hg15 (by omega) hIsT hIsL
  obtain ⟨E16, hE16⟩ : ∃ E : List ℕ, E = E15 ++ [IsPT.getD g 0] := ⟨_, rfl⟩
  have hB16 : sr2lvkpfrpBd E16 CTX PAR s g := by rw [hE16]; exact BdAp _ _ hB15 (by omega)
  have hn16 : E16.length = 16 := by simp only [hE16, List.length_append, List.length_singleton, hn15]
  have hg16 : E16.getD 9 0 = g := by rw [hE16]; exact Ap _ _ _ _ hg15 (by omega)
  have G16 := Fl E16 (·.A) (sr2lkrfr_mem_all Rs).1 hg16 (by omega)
  obtain ⟨E17, hE17⟩ : ∃ E : List ℕ, E = E16 ++ [Rs[g].A] := ⟨_, rfl⟩
  have hB17 : sr2lvkpfrpBd E17 CTX PAR s g := by rw [hE17]; exact BdAp _ _ hB16 (by omega)
  have hn17 : E17.length = 17 := by simp only [hE17, List.length_append, List.length_singleton, hn16]
  have hg17 : E17.getD 9 0 = g := by rw [hE17]; exact Ap _ _ _ _ hg16 (by omega)
  have G17 := Fl E17 (·.B) (sr2lkrfr_mem_all Rs).2.1 hg17 (by omega)
  obtain ⟨E18, hE18⟩ : ∃ E : List ℕ, E = E17 ++ [Rs[g].B] := ⟨_, rfl⟩
  have hB18 : sr2lvkpfrpBd E18 CTX PAR s g := by rw [hE18]; exact BdAp _ _ hB17 (by omega)
  have hn18 : E18.length = 18 := by simp only [hE18, List.length_append, List.length_singleton, hn17]
  have hg18 : E18.getD 9 0 = g := by rw [hE18]; exact Ap _ _ _ _ hg17 (by omega)
  have G18 := Fl E18 (·.E) (sr2lkrfr_mem_all Rs).2.2.1 hg18 (by omega)
  obtain ⟨E19, hE19⟩ : ∃ E : List ℕ, E = E18 ++ [Rs[g].E] := ⟨_, rfl⟩
  have hB19 : sr2lvkpfrpBd E19 CTX PAR s g := by rw [hE19]; exact BdAp _ _ hB18 (by omega)
  have hn19 : E19.length = 19 := by simp only [hE19, List.length_append, List.length_singleton, hn18]
  have hg19 : E19.getD 9 0 = g := by rw [hE19]; exact Ap _ _ _ _ hg18 (by omega)
  have G19 := Tb E19 AbT hg19 (by omega) hAbT hAbL
  -- 20 nK, 21 tag
  obtain ⟨E20, hE20⟩ : ∃ E : List ℕ, E = E19 ++ [AbT.getD g 0] := ⟨_, rfl⟩
  have hB20 : sr2lvkpfrpBd E20 CTX PAR s g := by rw [hE20]; exact BdAp _ _ hB19 (by omega)
  have hl20 : E20.length = 20 := by
    simp only [hE20, List.length_append, List.length_singleton, hn19]
  have G20 := LdP E20 3 nK (by omega) hnK (hWn _ (by omega)) (by omega) hB20.2.1
  obtain ⟨E21, hE21⟩ : ∃ E : List ℕ, E = E20 ++ [nK] := ⟨_, rfl⟩
  have hB21 : sr2lvkpfrpBd E21 CTX PAR s g := by rw [hE21]; exact BdAp _ _ hB20 (by omega)
  have hl21 : E21.length = 21 := by simp [hE21, hl20]
  have hE21v : E21 = [nc, OUT, PB, CTX, ci, vr, j, PAR, s, g, kk, a, x, k0, LcT.getD g 0,
      IsPT.getD g 0, Rs[g].A, Rs[g].B, Rs[g].E, AbT.getD g 0, nK] := by
    simp [hE21, hE20, hE19, hE18, hE17, hE16, hE15, hE14, hE13,
      hE12, hE11, hE10, hE9, hE8, hE7, hE6, hE5]
  have hx21 : E21.getD 11 0 = a := by rw [hE21v]; rfl
  have he21 : E21.getD 20 0 = nK := by rw [hE21v]; rfl
  have G21 := sr2lkrfd_low (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E21)
    (lx := 11) (le := 20) (xv := a) (ev := nK) (by omega) (by omega) hx21 he21
    (by have := hWn (2 * a + 2) (by omega); push_cast at this; exact this) (hWn _ (by omega))
  rw [hl21] at G21
  -- 22 kb
  obtain ⟨tag, htag'⟩ : ∃ t : ℕ, ∃ _ : Unit, a % 2 ^ nK = t := ⟨_, (), rfl⟩
  have htagX : tag ≤ X := by obtain ⟨_, ht⟩ := htag'; rw [← ht]; exact (Nat.mod_le _ _).trans haX
  replace G21 : Sr2lnkrexG W S PB D ν (sr2lkrfdLowE 21 11 20) E21 tag (sr2lkrfdLowT a) := by
    obtain ⟨_, ht⟩ := htag'; rw [← ht]; exact G21
  obtain ⟨E22, hE22⟩ : ∃ E : List ℕ, E = E21 ++ [tag] := ⟨_, rfl⟩
  have hB22 : sr2lvkpfrpBd E22 CTX PAR s g := by rw [hE22]; exact BdAp _ _ hB21 (by omega)
  have hl22 : E22.length = 22 := by simp [hE22, hl21]
  have G22 := Sr2lnkrexG.add (Sr2lnkrexG.add (LdP E22 11 nKr (by omega) hnKr (hWn _ (by omega))
      (by omega) hB22.2.1)
    (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 8) (y := s) (by omega) hB22.2.2.1 (hWn _ (by omega)))
      (LdP E22 20 RW2 (by omega) hR2 (hWn _ (by omega)) (by omega) hB22.2.1)
      (hWn _ (by omega)))
      (hWn _ (by omega)))
    (LdG E22 42 pr2 (by omega) (by omega) hp2 (hWn _ (by omega)) (by omega) hB22.2.1 hB22.2.2.2)
    (hWn _ (by omega))
  -- 23 rb
  obtain ⟨kb, hkb⟩ : ∃ k : ℕ, k = nKr + s * RW2 + pr2 := ⟨_, rfl⟩
  obtain ⟨E23, hE23⟩ : ∃ E : List ℕ, E = E22 ++ [kb] := ⟨_, rfl⟩
  have hB23 : sr2lvkpfrpBd E23 CTX PAR s g := by rw [hE23]; exact BdAp _ _ hB22 (by omega)
  have hl23 : E23.length = 23 := by simp [hE23, hl22]
  have P1 := LdP E23 3 nK (by omega) hnK (hWn _ (by omega)) (by omega) hB23.2.1
  have P2 := LdP E23 6 FF (by omega) hFF (hWn _ (by omega)) (by omega) hB23.2.1
  have P3 := LdP E23 8 FOd (by omega) hFOd (hWn _ (by omega)) (by omega) hB23.2.1
  have P4 := LdP E23 19 RW1 (by omega) hR1 (hWn _ (by omega)) (by omega) hB23.2.1
  have P5 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E23) (k := 8)
    (y := s) (by omega) hB23.2.2.1 (hWn _ (by omega))
  have P6 := LdG E23 41 pr1 (by omega) (by omega) hp1 (hWn _ (by omega)) (by omega) hB23.2.1
    hB23.2.2.2
  have Q1 := Sr2lnkrexG.add P1 P2 (hWn _ (by omega))
  have Q2 := Sr2lnkrexG.add Q1 P3 (hWn _ (by omega))
  have Q3 := Sr2lnkrexG.mul P5 P4 (hWn _ (by omega))
  have Q4 := Sr2lnkrexG.add Q2 Q3 (hWn _ (by omega))
  have G23 := Sr2lnkrexG.add Q4 P6 (hWn _ (by omega))
  -- 24 yc, 25 fc
  obtain ⟨rb, hrb⟩ : ∃ k : ℕ, k = nK + FF + FOd + s * RW1 + pr1 := ⟨_, rfl⟩
  obtain ⟨E24, hE24⟩ : ∃ E : List ℕ, E = E23 ++ [rb] := ⟨_, rfl⟩
  have hB24 : sr2lvkpfrpBd E24 CTX PAR s g := by rw [hE24]; exact BdAp _ _ hB23 (by omega)
  have hl24 : E24.length = 24 := by simp [hE24, hl23]
  have G24 := Tb E24 YcT hB24.2.2.2 (by omega) hYcT hYcL
  obtain ⟨E25, hE25⟩ : ∃ E : List ℕ, E = E24 ++ [YcT.getD g 0] := ⟨_, rfl⟩
  have hB25 : sr2lvkpfrpBd E25 CTX PAR s g := by rw [hE25]; exact BdAp _ _ hB24 (by omega)
  have G25 := Tb E25 FcT hB25.2.2.2 (by simp [hE25, hl24]) hFcT hFcL
  obtain ⟨E26, hE26⟩ : ∃ E : List ℕ, E = E25 ++ [FcT.getD g 0] := ⟨_, rfl⟩
  have hE26v : E26 = [nc, OUT, PB, CTX, ci, vr, j, PAR, s, g, kk, a, x, k0, LcT.getD g 0,
      IsPT.getD g 0, Rs[g].A, Rs[g].B, Rs[g].E, AbT.getD g 0, nK, tag, kb, rb, YcT.getD g 0,
      FcT.getD g 0] := by
    simp [hE26, hE25, hE24, hE23, hE22, hE21, hE20, hE19, hE18, hE17, hE16, hE15, hE14, hE13,
      hE12, hE11, hE10, hE9, hE8, hE7, hE6, hE5]
  have hlen26 : E26.length = 26 := by rw [hE26v]; rfl
  have GH := sr2lkrfd_encD (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E26)
    (lD := 19) (lK := 10) (dig := sr2lvkpfrnDig Rs) (Dv := AbT.getD g 0) (Kv := kk)
    (td := sr2lvkpfrnDigT Rs X KB M)
    (f := sr2lvkpfrnV Rs[g] (AbT.getD g 0) (IsPT.getD g 0) x tag a k0 (LcT.getD g 0) kb rb
      (YcT.getD g 0) (FcT.getD g 0))
    (by omega) (by omega) (by rw [hE26v]; rfl) (by rw [hE26v]; rfl)
    (fun cc _ => Nat.mod_lt _ (by omega)) hDW (hWn _ (by omega))
    (by have := hWn (kk + 1) (by omega); push_cast at this; exact this)
    (fun j' acc cc hcc => by
      rw [hE26v]
      have h0 : cc * LcT.getD g 0 ≤ kk * LcT.getD g 0 := Nat.mul_le_mul_right _ hcc.le
      have h1 : cc * YcT.getD g 0 ≤ kk * YcT.getD g 0 := Nat.mul_le_mul_right _ hcc.le
      have h2 : cc * FcT.getD g 0 ≤ kk * FcT.getD g 0 := Nat.mul_le_mul_right _ hcc.le
      exact sr2lvkpfrn_dig Rs hgR hM hLcM hIsM hAbM hAb1 hYcM hFcM hRA hRB (by omega) (by omega)
        (by omega) (by omega) hxX haX htagX (hWn _ (by omega)))
  rw [hlen26] at GH
  obtain ⟨_, htag⟩ := htag'
  subst htag
  subst hk0 hkb hrb
  subst hE26 hE25 hE24 hE23 hE22 hE21 hE20 hE19 hE18 hE17 hE16 hE15 hE14
  refine (Sr2lnkrexG.lett G5 (Sr2lnkrexG.lett G6 (Sr2lnkrexG.lett G7 (Sr2lnkrexG.lett G8
    (Sr2lnkrexG.lett G9 (Sr2lnkrexG.lett G10 (Sr2lnkrexG.lett G11 (Sr2lnkrexG.lett G12
    (Sr2lnkrexG.lett G13 (Sr2lnkrexG.lett G14 (Sr2lnkrexG.lett G15 (Sr2lnkrexG.lett G16
    (Sr2lnkrexG.lett G17 (Sr2lnkrexG.lett G18 (Sr2lnkrexG.lett G19 (Sr2lnkrexG.lett G20
    (Sr2lnkrexG.lett G21 (Sr2lnkrexG.lett G22 (Sr2lnkrexG.lett G23 (Sr2lnkrexG.lett G24
    (Sr2lnkrexG.lett G25 GH))))))))))))))))))))).mono ?_
  have := sr2lvkpfrn_lowT_mono haX
  unfold sr2lvkpfrpT
  omega

end G

end APSPResearch.Modular.SharedRows

end
end

module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Submission.M13
public import Submission.M20
public import Submission.M25
public meta import Submission.M3
public import Submission.M35
public import Submission.M40
public import Submission.M50
public import Submission.M51
public import Submission.M57
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Base copy of `ModAcbEnt` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModAcbEnt` itself is unchanged.

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true

@[expose] public section


namespace APSPResearch
namespace Modular

open Finset

/-- The binomial term of the expansion of `(f+m)^n`. -/
private def bt (m f n k : ℕ) : ℕ := n.choose k * f ^ k * m ^ (n - k)

private lemma bt_step_up (m f n k : ℕ) (hm : 0 < m) (hk : k < n) (hfk : f ≤ k) (hn : n = m + f) :
    bt m f n (k+1) ≤ bt m f n k := by
  obtain ⟨r, rfl⟩ : ∃ r, n = k + 1 + r := ⟨n - (k+1), by omega⟩
  have h1 : (k + 1 + r).choose (k+1) * (k+1) = (k+1+r).choose k * (k + 1 + r - k) := by
    have := Nat.choose_succ_right_eq (k+1+r) k
    exact this
  have e1 : k + 1 + r - (k+1) = r := by omega
  have e2 : k + 1 + r - k = r + 1 := by omega
  rw [e2] at h1
  unfold bt
  simp only [e1, e2]
  have hpos : 0 < (k+1) * m := Nat.mul_pos (by omega) hm
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have key : (r+1) * f ≤ (k+1) * m := by nlinarith
  calc (k + 1 + r).choose (k+1) * f ^ (k+1) * m ^ r * ((k+1) * m)
      = ((k + 1 + r).choose (k+1) * (k+1)) * f ^ (k+1) * m ^ (r+1) := by ring
    _ = (k+1+r).choose k * (r+1) * f ^ (k+1) * m ^ (r+1) := by rw [h1]
    _ = (k+1+r).choose k * f ^ k * m ^ (r+1) * ((r+1) * f) := by ring
    _ ≤ (k+1+r).choose k * f ^ k * m ^ (r+1) * ((k+1) * m) := Nat.mul_le_mul_left _ key

private lemma bt_step_down (m f n k : ℕ) (hm : 0 < m) (hk : k < n) (hfk : k < f) (hn : n = m + f) :
    bt m f n k ≤ bt m f n (k+1) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = k + 1 + r := ⟨n - (k+1), by omega⟩
  have h1 : (k + 1 + r).choose (k+1) * (k+1) = (k+1+r).choose k * (k + 1 + r - k) := by
    have := Nat.choose_succ_right_eq (k+1+r) k
    exact this
  have e1 : k + 1 + r - (k+1) = r := by omega
  have e2 : k + 1 + r - k = r + 1 := by omega
  rw [e2] at h1
  unfold bt
  simp only [e1, e2]
  have hpos : 0 < (k+1) * m := Nat.mul_pos (by omega) hm
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have key : (k+1) * m ≤ (r+1) * f := by nlinarith
  calc (k+1+r).choose k * f ^ k * m ^ (r+1) * ((k+1) * m)
      ≤ (k+1+r).choose k * f ^ k * m ^ (r+1) * ((r+1) * f) := Nat.mul_le_mul_left _ key
    _ = (k+1+r).choose k * (r+1) * f ^ (k+1) * m ^ (r+1) := by ring
    _ = ((k + 1 + r).choose (k+1) * (k+1)) * f ^ (k+1) * m ^ (r+1) := by rw [h1]
    _ = (k + 1 + r).choose (k+1) * f ^ (k+1) * m ^ r * ((k+1) * m) := by ring

private lemma bt_le (m f k : ℕ) (hm : 0 < m) : bt m f (m+f) k ≤ bt m f (m+f) f := by
  rcases le_total k f with h | h
  · -- increasing up to f
    have : ∀ d, d ≤ f → bt m f (m+f) (f - d) ≤ bt m f (m+f) f := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have := bt_step_down m f (m+f) (f - (d+1)) hm (by omega) (by omega) rfl
        have e : f - (d+1) + 1 = f - d := by omega
        rw [e] at this
        exact this.trans (ih (by omega))
    simpa [Nat.sub_sub_self h] using this (f - k) (by omega)
  · have : ∀ d, f + d ≤ m + f → bt m f (m+f) (f + d) ≤ bt m f (m+f) f := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have := bt_step_up m f (m+f) (f + d) hm (by omega) (by omega) rfl
        exact (this).trans (ih (by omega)) |> fun h => by simpa [add_assoc] using h
    by_cases hk : k ≤ m + f
    · have := this (k - f) (by omega)
      simpa [Nat.add_sub_cancel' h] using this
    · simp [bt, Nat.choose_eq_zero_of_lt (by omega : m + f < k)]

private lemma nat_ent (m f : ℕ) (hm : 0 < m) (hf : 0 < f) :
    (m+f)^(m+f) ≤ (m+f+1) * ((m+f).choose f * f^f * m^m) := by
  have hs : ∑ k ∈ range (m+f+1), bt m f (m+f) k = (m+f)^(m+f) := by
    have := (add_pow f m (m+f))
    unfold bt
    rw [add_comm f m] at this
    rw [this]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Nat.cast_id]; ring
  rw [← hs]
  calc ∑ k ∈ range (m+f+1), bt m f (m+f) k ≤ ∑ k ∈ range (m+f+1), bt m f (m+f) f :=
        Finset.sum_le_sum fun k _ => bt_le m f k hm
    _ = (m+f+1) * ((m+f).choose f * f^f * m^m) := by
        simp [bt, Finset.sum_const]

theorem modA_binom_entropy_done : stub_pi% @modA_binom_entropy.stmt := by
  intro m f
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [entE]
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp [entE]
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hfR : (0:ℝ) < f := by exact_mod_cast hf
  have h := nat_ent m f hm hf
  have hR : ((m:ℝ)+f)^(m+f) ≤ ((m:ℝ)+f+1) * (((m+f).choose f : ℝ) * (f:ℝ)^f * (m:ℝ)^m) := by
    exact_mod_cast h
  have hmn : (0:ℝ) < (m:ℝ) + f := by linarith
  have e : (2:ℝ) ^ entE m f = ((m:ℝ)+f)^(m+f) / ((f:ℝ)^f * (m:ℝ)^m) := by
    unfold entE
    have h2 : (2:ℝ) ^ ((m + f : ℝ) * Real.logb 2 (m + f) - m * Real.logb 2 m - f * Real.logb 2 f)
        = (2:ℝ) ^ ((m + f : ℝ) * Real.logb 2 (m + f)) / ((2:ℝ) ^ ((m:ℝ) * Real.logb 2 m) *
          (2:ℝ) ^ ((f:ℝ) * Real.logb 2 f)) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_sub (by norm_num), div_div]
    rw [h2]
    have k : ∀ x : ℝ, 0 < x → ∀ c : ℝ, (2:ℝ) ^ (c * Real.logb 2 x) = x ^ c := by
      intro x hx c
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx]
    rw [k _ hmn, k _ hmR, k _ hfR]
    have a1 : ((m:ℝ)+f) ^ ((m:ℝ)+f) = ((m:ℝ)+f)^(m+f) := by
      rw [← Nat.cast_add, Real.rpow_natCast]
    rw [a1, Real.rpow_natCast, Real.rpow_natCast, mul_comm]
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith [hR]

end Modular
end APSPResearch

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
# IP1 (sparse): fixed-power rank of the contracted sharing pattern (`ModIp`)

* `IpEmb`, `ipEmb_power`, `ipRank_of_emb`: the `n`-th power of `shareTensor d φ` is a
  restriction (by injective group maps) of `shareTensor d' φ'` whenever `d.g ^ n ≤ d'.g` for
  every group, with `φ'` the `n`-th power of `φ` extended by zero.
* `ipSparse_rank` (**IP1-S**): for a certified sparse factor `(a, k)` at block size `M` and any
  `U`-table `Φ` on its `k` copies, some fixed power `n ≥ 1` has rank `≤ 2^{n M (k·price + ε)}`.
  The ceiling of `modIncRank_le` is absorbed by passing to block size `kjM` with `jMε ≥ 1`.
-/

namespace APSPResearch
namespace Modular

open Classical

/-! ## Zhou version of `modIncRank_le` -/

private theorem ipPow_floor_le (M : ℕ) (x : ℚ) (hx : 0 ≤ x) (h : ℝ) (hh : 0 ≤ h) :
    (((2 ^ ⌊(M : ℚ) * x⌋₊ : ℕ) : ℝ)) ^ h ≤ (2 : ℝ) ^ ((M : ℝ) * (x : ℝ) * h) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply mul_le_mul_of_nonneg_right _ hh
  have h1 : ((⌊(M : ℚ) * x⌋₊ : ℚ)) ≤ (M : ℚ) * x := Nat.floor_le (by positivity)
  exact_mod_cast h1

private theorem ipPow_M (M : ℕ) (h : ℝ) :
    (((2 ^ M : ℕ) : ℝ)) ^ h = (2 : ℝ) ^ ((M : ℝ) * h) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-- **R2f-M with `hZhou`.** -/
theorem ipIncRank_le
    (hZhou : ∀ f : FiniteTensorClass ℂ →+* ℝ, Monotone f → Nonempty (ZhouPlacement f))
    (a : IncAxes) (ha : a.Valid) (hok : PriceTestOK a) (M : ℕ)
    (φ : (ShareDims.ofAxes a M).LegU → ℚ) (hφ : ∃ u, φ u ≠ 0) :
    finiteTensorAsymptoticRank (shareTensor (ShareDims.ofAxes a M) φ) ≤
      (⌈(2 : ℝ) ^ ((M : ℝ) * a.price)⌉₊ : ℕ) := by
  obtain ⟨u, hu⟩ := hφ
  obtain ⟨hd0, hdrm, hrl, hmw, -⟩ := id ha
  have hdr : a.d < a.r := lt_of_lt_of_le hdrm (min_le_left _ _)
  have hdm : a.d < a.m := lt_of_lt_of_le hdrm (min_le_right _ _)
  have hpos : ∀ k : ℕ, 0 < 2 ^ k := fun k => Nat.two_pow_pos k
  have hne : shareTensor (ShareDims.ofAxes a M) φ
      (⟨0, hpos _⟩, ⟨0, hpos _⟩, u.1, u.2.1) (⟨0, hpos _⟩, ⟨0, hpos _⟩, u.2.1)
      (⟨0, hpos _⟩, ⟨0, hpos _⟩, u.1, u.2.2) ≠ 0 := by
    simpa [shareTensor] using hu
  apply (finiteTensorAsymptoticRank_rat_le_complex _).trans
  have hcast : (fun x y z => algebraMap ℚ ℂ (shareTensor (ShareDims.ofAxes a M) φ x y z)) =
      fun x y z => ((shareTensor (ShareDims.ofAxes a M) φ x y z : ℚ) : ℂ) := by
    funext x y z; simp
  rw [hcast]
  have hneC : ((shareTensor (ShareDims.ofAxes a M) φ
      (⟨0, hpos _⟩, ⟨0, hpos _⟩, u.1, u.2.1) (⟨0, hpos _⟩, ⟨0, hpos _⟩, u.2.1)
      (⟨0, hpos _⟩, ⟨0, hpos _⟩, u.1, u.2.2) : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hne
  apply finiteTensorAsymptoticRank_le_of_spectral _ _ hneC
  intro f hf
  obtain ⟨Z⟩ := hZhou f hf
  obtain ⟨U, hU⟩ := modSharePrice_le_done a ha hok Z
  have ax := Z.axioms
  have hnn : ∀ x y : Z.X, 0 ≤ Z.h {x, y} := fun x y => by rw [ax.pair]; exact dist_nonneg
  have hBC := hnn Z.B Z.C
  have hAB := hnn Z.A Z.B
  have hAC := hnn Z.A Z.C
  have hCU := hnn Z.C U
  have hACU : 0 ≤ Z.h {Z.A, Z.C, U} :=
    hAC.trans (ax.mono _ _ (by intro x hx; simp at hx ⊢; tauto))
  have hABU : 0 ≤ Z.h {Z.A, Z.B, U} :=
    hAB.trans (ax.mono _ _ (by intro x hx; simp at hx ⊢; tauto))
  have hb := Z.bound U (ShareDims.ofAxes a M) φ (hpos _) (hpos _) (hpos _) (hpos _) (hpos _) (hpos _)
  have e1 := ipPow_M M (Z.h {Z.B, Z.C})
  have e2 := ipPow_floor_le M (a.w - a.m) (by linarith) _ hAB
  have e3 := ipPow_floor_le M (a.l - a.r) (by linarith) _ hAC
  have e4 := ipPow_floor_le M (a.r - a.d) (by linarith) _ hACU
  have e5 := ipPow_floor_le M a.m (by linarith) _ hABU
  have e6 := ipPow_floor_le M a.d (by linarith) _ hCU
  have hsp : sharePrice Z.h Z.A Z.B Z.C U a ≤ a.price := hU
  unfold sharePrice at hsp
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hprod : ((ShareDims.ofAxes a M).BC : ℝ) ^ Z.h {Z.B, Z.C} *
      ((ShareDims.ofAxes a M).AB : ℝ) ^ Z.h {Z.A, Z.B} *
      ((ShareDims.ofAxes a M).AC : ℝ) ^ Z.h {Z.A, Z.C} *
      ((ShareDims.ofAxes a M).ACU : ℝ) ^ Z.h {Z.A, Z.C, U} *
      ((ShareDims.ofAxes a M).ABU : ℝ) ^ Z.h {Z.A, Z.B, U} *
      ((ShareDims.ofAxes a M).CU : ℝ) ^ Z.h {Z.C, U} ≤
      (2 : ℝ) ^ ((M : ℝ) * a.price) := by
    have q1 : ((ShareDims.ofAxes a M).BC : ℝ) ^ Z.h {Z.B, Z.C} =
        (2 : ℝ) ^ ((M : ℝ) * Z.h {Z.B, Z.C}) := e1
    calc _ ≤ (2 : ℝ) ^ ((M : ℝ) * Z.h {Z.B, Z.C}) *
          (2 : ℝ) ^ ((M : ℝ) * ((a.w - a.m : ℚ) : ℝ) * Z.h {Z.A, Z.B}) *
          (2 : ℝ) ^ ((M : ℝ) * ((a.l - a.r : ℚ) : ℝ) * Z.h {Z.A, Z.C}) *
          (2 : ℝ) ^ ((M : ℝ) * ((a.r - a.d : ℚ) : ℝ) * Z.h {Z.A, Z.C, U}) *
          (2 : ℝ) ^ ((M : ℝ) * (a.m : ℝ) * Z.h {Z.A, Z.B, U}) *
          (2 : ℝ) ^ ((M : ℝ) * (a.d : ℝ) * Z.h {Z.C, U}) := by
          rw [q1]; gcongr
          all_goals first | exact e2 | exact e3 | exact e4 | exact e5 | exact e6
      _ ≤ _ := by
          simp only [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          nlinarith [mul_le_mul_of_nonneg_left hsp hM]
  exact hb.trans (hprod.trans (Nat.le_ceil _))

/-! ## Embeddings of powers of sharing patterns -/

/-- Injective group maps from `n`-tuples of `d`-coordinates into `d'`-coordinates. -/
structure IpEmb (d d' : ShareDims) (n : ℕ) where
  bc : (Fin n → Fin d.BC) → Fin d'.BC
  ab : (Fin n → Fin d.AB) → Fin d'.AB
  ac : (Fin n → Fin d.AC) → Fin d'.AC
  acu : (Fin n → Fin d.ACU) → Fin d'.ACU
  abu : (Fin n → Fin d.ABU) → Fin d'.ABU
  cu : (Fin n → Fin d.CU) → Fin d'.CU
  ibc : Function.Injective bc
  iab : Function.Injective ab
  iac : Function.Injective ac
  iacu : Function.Injective acu
  iabu : Function.Injective abu
  icu : Function.Injective cu

namespace IpEmb

variable {d d' : ShareDims} {n : ℕ} (e : IpEmb d d' n)

def legA (a : Fin n → d.LegA) : d'.LegA :=
  (e.ab fun i => (a i).1, e.ac fun i => (a i).2.1, e.acu fun i => (a i).2.2.1,
    e.abu fun i => (a i).2.2.2)

def legB (b : Fin n → d.LegB) : d'.LegB :=
  (e.bc fun i => (b i).1, e.ab fun i => (b i).2.1, e.abu fun i => (b i).2.2)

def legC (c : Fin n → d.LegC) : d'.LegC :=
  (e.bc fun i => (c i).1, e.ac fun i => (c i).2.1, e.acu fun i => (c i).2.2.1,
    e.cu fun i => (c i).2.2.2)

/-- The `n`-th power of `φ`, extended by zero. -/
noncomputable def phi (φ : d.LegU → ℚ) : d'.LegU → ℚ := fun u =>
  if h : ∃ p : (Fin n → Fin d.ACU) × (Fin n → Fin d.ABU) × (Fin n → Fin d.CU),
      (e.acu p.1, e.abu p.2.1, e.cu p.2.2) = u then
    ∏ i, φ (h.choose.1 i, h.choose.2.1 i, h.choose.2.2 i)
  else 0

theorem phi_apply (φ : d.LegU → ℚ) (x : Fin n → Fin d.ACU) (y : Fin n → Fin d.ABU)
    (z : Fin n → Fin d.CU) : e.phi φ (e.acu x, e.abu y, e.cu z) = ∏ i, φ (x i, y i, z i) := by
  have h : ∃ p : (Fin n → Fin d.ACU) × (Fin n → Fin d.ABU) × (Fin n → Fin d.CU),
      (e.acu p.1, e.abu p.2.1, e.cu p.2.2) = (e.acu x, e.abu y, e.cu z) := ⟨(x, y, z), rfl⟩
  unfold phi
  rw [dif_pos h]
  have hs := h.choose_spec
  have h1 : h.choose.1 = x := e.iacu (congrArg Prod.fst hs)
  have h2 : h.choose.2.1 = y := e.iabu (congrArg (fun p => p.2.1) hs)
  have h3 : h.choose.2.2 = z := e.icu (congrArg (fun p => p.2.2) hs)
  rw [h1, h2, h3]

theorem power_eq (φ : d.LegU → ℚ) (a : Fin n → d.LegA) (b : Fin n → d.LegB)
    (c : Fin n → d.LegC) :
    finiteTensorPower (shareTensor d φ) n a b c =
      shareTensor d' (e.phi φ) (e.legA a) (e.legB b) (e.legC c) := by
  unfold finiteTensorPower shareTensor legA legB legC
  dsimp only
  by_cases hall : ∀ i, (a i).1 = (b i).2.1 ∧ (a i).2.1 = (c i).2.1 ∧ (b i).1 = (c i).1 ∧
      (a i).2.2.1 = (c i).2.2.1 ∧ (a i).2.2.2 = (b i).2.2
  · have h1 : (e.ab fun i => (a i).1) = e.ab fun i => (b i).2.1 :=
      congrArg e.ab (funext fun i => (hall i).1)
    have h2 : (e.ac fun i => (a i).2.1) = e.ac fun i => (c i).2.1 :=
      congrArg e.ac (funext fun i => (hall i).2.1)
    have h3 : (e.bc fun i => (b i).1) = e.bc fun i => (c i).1 :=
      congrArg e.bc (funext fun i => (hall i).2.2.1)
    have h4 : (e.acu fun i => (a i).2.2.1) = e.acu fun i => (c i).2.2.1 :=
      congrArg e.acu (funext fun i => (hall i).2.2.2.1)
    have h5 : (e.abu fun i => (a i).2.2.2) = e.abu fun i => (b i).2.2 :=
      congrArg e.abu (funext fun i => (hall i).2.2.2.2)
    rw [if_pos ⟨h1, h2, h3, h4, h5⟩, phi_apply]
    exact Finset.prod_congr rfl fun i _ => if_pos (hall i)
  · obtain ⟨i, hi⟩ := not_forall.1 hall
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), if_neg]
    rintro ⟨h1, h2, h3, h4, h5⟩
    exact hi ⟨congrFun (e.iab h1) i, congrFun (e.iac h2) i, congrFun (e.ibc h3) i,
      congrFun (e.iacu h4) i, congrFun (e.iabu h5) i⟩

end IpEmb

/-- The `(m·n)`-th power splits into `m` groups of `n`. -/
theorem ipPower_split {X Y Z : Type} (T : X → Y → Z → ℚ) (m n : ℕ) (x : Fin (m * n) → X)
    (y : Fin (m * n) → Y) (z : Fin (m * n) → Z) :
    finiteTensorPower T (m * n) x y z =
      finiteTensorPower (finiteTensorPower T n) m (fun j i => x (finProdFinEquiv (j, i)))
        (fun j i => y (finProdFinEquiv (j, i))) (fun j i => z (finProdFinEquiv (j, i))) := by
  unfold finiteTensorPower
  rw [← Fintype.prod_prod_type']
  exact (Fintype.prod_equiv finProdFinEquiv _ _ fun _ => rfl).symm

/-- Rank bounds transfer along an embedding of powers. -/
theorem ipRank_of_emb {d d' : ShareDims} {n : ℕ} (e : IpEmb d d' n) (φ : d.LegU → ℚ)
    {m r : ℕ} (h : FiniteTensorRankLE (finiteTensorPower (shareTensor d' (e.phi φ)) m) r) :
    FiniteTensorRankLE (finiteTensorPower (shareTensor d φ) (m * n)) r := by
  have h' := finiteTensorRankLE_reindex
    (fun (x : Fin (m * n) → d.LegA) (j : Fin m) => e.legA fun i => x (finProdFinEquiv (j, i)))
    (fun (y : Fin (m * n) → d.LegB) (j : Fin m) => e.legB fun i => y (finProdFinEquiv (j, i)))
    (fun (z : Fin (m * n) → d.LegC) (j : Fin m) => e.legC fun i => z (finProdFinEquiv (j, i))) h
  convert h' using 1
  funext x y z
  rw [ipPower_split]
  unfold finiteTensorPower
  exact Finset.prod_congr rfl fun j _ => e.power_eq φ _ _ _

/-- An injection `(Fin n → Fin k) → Fin N` when `k ^ n ≤ N`. -/
noncomputable def ipInj (k n N : ℕ) (h : k ^ n ≤ N) : (Fin n → Fin k) → Fin N :=
  fun x => Fin.castLE h (Fintype.equivFinOfCardEq (by simp) x)

theorem ipInj_injective (k n N : ℕ) (h : k ^ n ≤ N) : Function.Injective (ipInj k n N h) :=
  fun _ _ hxy => (Fintype.equivFinOfCardEq _).injective (Fin.castLE_injective h hxy)

/-- An embedding from componentwise power bounds. -/
noncomputable def ipEmbOfLe (d d' : ShareDims) (n : ℕ) (hBC : d.BC ^ n ≤ d'.BC)
    (hAB : d.AB ^ n ≤ d'.AB) (hAC : d.AC ^ n ≤ d'.AC) (hACU : d.ACU ^ n ≤ d'.ACU)
    (hABU : d.ABU ^ n ≤ d'.ABU) (hCU : d.CU ^ n ≤ d'.CU) : IpEmb d d' n where
  bc := ipInj _ _ _ hBC
  ab := ipInj _ _ _ hAB
  ac := ipInj _ _ _ hAC
  acu := ipInj _ _ _ hACU
  abu := ipInj _ _ _ hABU
  cu := ipInj _ _ _ hCU
  ibc := ipInj_injective _ _ _ _
  iab := ipInj_injective _ _ _ _
  iac := ipInj_injective _ _ _ _
  iacu := ipInj_injective _ _ _ _
  iabu := ipInj_injective _ _ _ _
  icu := ipInj_injective _ _ _ _

/-! ## IP1-S: the sparse factor -/

theorem ipFloor_pow_le (M k j : ℕ) (x : ℚ) (hx : 0 ≤ x) :
    ((2 ^ ⌊(M : ℚ) * x⌋₊) ^ k) ^ j ≤ 2 ^ ⌊((k * M * j : ℕ) : ℚ) * x⌋₊ := by
  rw [← pow_mul, ← pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.le_floor
  have h1 : ((⌊(M : ℚ) * x⌋₊ : ℚ)) ≤ (M : ℚ) * x := Nat.floor_le (by positivity)
  push_cast
  have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  have hj : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  calc (⌊(M : ℚ) * x⌋₊ : ℚ) * (k * j) ≤ (M : ℚ) * x * (k * j) := by gcongr
    _ = (k : ℚ) * M * j * x := by ring

/-- The rank of a tensor on singleton legs is at most one. -/
theorem ipRank_unit {X Y Z : Type} [Fintype X] [Fintype Y] (T : X → Y → Z → ℚ)
    (hX : Fintype.card X = 1) (hY : Fintype.card Y = 1) : FiniteTensorRankLE T 1 := by
  have h := finiteTensorRankLE_finite T
  rwa [Fintype.card_prod, hX, hY] at h

/-- The zero tensor has rank zero. -/
theorem ipRank_zero {X Y Z : Type} (T : X → Y → Z → ℚ) (h0 : ∀ x y z, T x y z = 0) :
    FiniteTensorRankLE T 0 :=
  (finiteTensorRankLE_iff _ _).2 ⟨fun t => t.elim0, fun t => t.elim0, fun t => t.elim0,
    fun x y z => by simp [h0]⟩

theorem ipPrice_pos (a : IncAxes) (ha : a.Valid) : (0 : ℝ) < a.price := by
  obtain ⟨hd0, hdrm, hrl, hmw, hwl, hp⟩ := ha
  have hdr : a.d < a.r := lt_of_lt_of_le hdrm (min_le_left _ _)
  have h1 : a.l + 1 ≤ a.price := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have : (0 : ℚ) < a.price := by linarith
  exact_mod_cast this

/-- **IP1-S.** A fixed power of the sparse factor `(a, k)` at block size `M`, for any `U`-table
`Φ` on its `k` copies, has rank at most `2^{n M (k·price + ε)}`. -/
theorem ipSparse_rank
    (hZhou : ∀ f : FiniteTensorClass ℂ →+* ℝ, Monotone f → Nonempty (ZhouPlacement f))
    (a : IncAxes) (ha : a.Valid) (hok : PriceTestOK a) (k M : ℕ)
    (Φ : (incDimsPow (ShareDims.ofAxes a M) k).LegU → ℚ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n r : ℕ, 0 < n ∧
      FiniteTensorRankLE (finiteTensorPower (shareTensor (incDimsPow (ShareDims.ofAxes a M) k) Φ) n) r ∧
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * ((k : ℝ) * a.price + ε)) := by
  have hp := ipPrice_pos a ha
  have hexp0 : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) * (M : ℝ) * ((k : ℝ) * a.price + ε) := fun n => by
    positivity
  -- zero table
  by_cases hΦ : ∀ u, Φ u = 0
  · refine ⟨1, 0, one_pos, ipRank_zero _ fun x y z => ?_, by
      simpa using Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _⟩
    unfold finiteTensorPower shareTensor
    simp [hΦ]
  push Not at hΦ
  obtain ⟨u, hu⟩ := hΦ
  -- trivial block
  by_cases hkM : k = 0 ∨ M = 0
  · have hBC : (incDimsPow (ShareDims.ofAxes a M) k).BC = 1 := by
      rcases hkM with hk | hM <;> simp [incDimsPow, ShareDims.ofAxes, *]
    have hcard : ∀ g : ℕ, ∀ x : ℚ, g = (2 ^ ⌊(M : ℚ) * x⌋₊) ^ k → g = 1 := by
      intro g x hg
      rcases hkM with hk | hM <;> simp [*]
    have hAB : (incDimsPow (ShareDims.ofAxes a M) k).AB = 1 := hcard _ _ rfl
    have hAC : (incDimsPow (ShareDims.ofAxes a M) k).AC = 1 := hcard _ _ rfl
    have hACU : (incDimsPow (ShareDims.ofAxes a M) k).ACU = 1 := hcard _ _ rfl
    have hABU : (incDimsPow (ShareDims.ofAxes a M) k).ABU = 1 := hcard _ _ rfl
    have hCU : (incDimsPow (ShareDims.ofAxes a M) k).CU = 1 := hcard _ _ rfl
    refine ⟨1, 1, one_pos, ipRank_unit _ ?_ ?_, ?_⟩
    · simp [ShareDims.LegA, hAB, hAC, hACU, hABU]
    · simp [ShareDims.LegB, hBC, hAB, hABU]
    · push_cast
      exact Real.one_le_rpow (by norm_num) (by positivity)
  push Not at hkM
  obtain ⟨hk, hM⟩ := hkM
  -- choose `j` with `j M ε ≥ 1`
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  have hj1 : 1 ≤ j := by
    have : (0 : ℝ) < j := (by positivity : (0 : ℝ) < 1 / ε).trans hj
    exact_mod_cast this
  have hjε : 1 ≤ (j : ℝ) * M * ε := by
    have h1 : 1 ≤ (j : ℝ) * ε := by
      have := (div_lt_iff₀ hε).1 hj
      linarith
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM
    nlinarith
  set N := k * M * j with hN
  obtain ⟨hd0, hdrm, hrl, hmw, -⟩ := id ha
  have hdr : a.d < a.r := lt_of_lt_of_le hdrm (min_le_left _ _)
  have hdm : a.d < a.m := lt_of_lt_of_le hdrm (min_le_right _ _)
  have e : IpEmb (incDimsPow (ShareDims.ofAxes a M) k) (ShareDims.ofAxes a N) j :=
    ipEmbOfLe _ (ShareDims.ofAxes a N) j
    (by simp only [incDimsPow, ShareDims.ofAxes, hN]; rw [← pow_mul, ← pow_mul]; ring_nf; rfl)
    (ipFloor_pow_le M k j _ (by linarith)) (ipFloor_pow_le M k j _ (by linarith))
    (ipFloor_pow_le M k j _ (by linarith)) (ipFloor_pow_le M k j _ (by linarith))
    (ipFloor_pow_le M k j _ (by linarith))
  -- the extended table is nonzero
  have hφ' : ∃ u', e.phi Φ u' ≠ 0 := by
    refine ⟨(e.acu fun _ => u.1, e.abu fun _ => u.2.1, e.cu fun _ => u.2.2), ?_⟩
    rw [IpEmb.phi_apply]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => hu
  have hasy := ipIncRank_le hZhou a ha hok N (e.phi Φ) hφ'
  set R : ℝ := (2 : ℝ) ^ ((j : ℝ) * M * ((k : ℝ) * a.price + ε)) with hR
  have hR0 : 0 < R := by positivity
  have hlt : ((⌈(2 : ℝ) ^ ((N : ℝ) * a.price)⌉₊ : ℕ) : ℝ) < R := by
    set x := (2 : ℝ) ^ ((N : ℝ) * a.price) with hx
    have hx1 : 1 ≤ x := Real.one_le_rpow (by norm_num) (by positivity)
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * M * ε) := by
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hjε
    have hRx : R = x * (2 : ℝ) ^ ((j : ℝ) * M * ε) := by
      rw [hR, hx, ← Real.rpow_add (by norm_num)]
      congr 1
      rw [hN]; push_cast; ring
    calc ((⌈x⌉₊ : ℕ) : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
      _ ≤ x * 2 := by linarith
      _ ≤ R := by rw [hRx]; gcongr
  obtain ⟨m, r, hm, hr, hrR⟩ :=
    (finiteTensorAsymptoticRank_lt_iff _ R hR0).1 (hasy.trans_lt hlt)
  refine ⟨m * j, r, Nat.mul_pos hm hj1, ipRank_of_emb e Φ hr, hrR.le.trans (le_of_eq ?_)⟩
  rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  push_cast
  ring

end Modular
end APSPResearch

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
# IP2-M `ipMix_rank`: mixed blocks

* `ipRank_pow`, `ipRank_pow_mul`: rank bounds of powers of powers.
* `ipShare_mul`: `shareTensor (incDimsMul d e) φ` with a product table `φ = φ₁(hi) · φ₂(lo)` is the
  tensor product of the two patterns (coordinates split by `finProdFinEquiv`, `hi` most
  significant).
* `IpSplitT fs M φ`: the typed product structure along the factor list; `ipMixT_rank`: the rank
  bound by induction on the factors (common power `n₁n₂`, slack `ε/2 + ε/2`).
* `ipSplit_typed`: the flat `IncPhiSplit` (mixed radix, group 0 most significant) gives
  `IpSplitT` for `ipPhiQ`.

The dense factor enters through the hypothesis `hDense : type_of% @ipDense_rank` (IP1-D).
-/

namespace APSPResearch
namespace Modular

open Classical Finset

/-! ## Powers -/

theorem ipRank_pow {X Y Z : Type} (S : X → Y → Z → ℚ) {r : ℕ} (h : FiniteTensorRankLE S r) :
    ∀ m : ℕ, FiniteTensorRankLE (finiteTensorPower S m) (r ^ m)
  | 0 => by
    refine (finiteTensorRankLE_iff _ _).2 ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, ?_⟩
    intro x y z
    simp only [finiteTensorPower, Finset.univ_eq_empty, prod_empty, mul_one, sum_const,
      Finset.card_univ, Fintype.card_fin, pow_zero]
    simp
  | m + 1 => by
    have ih := ipRank_pow S h m
    have ht := (FiniteTensorRankLE.tensor h ih)
    have h' := finiteTensorRankLE_reindex (fun x : Fin (m + 1) → X => (x 0, Fin.tail x))
      (fun y : Fin (m + 1) → Y => (y 0, Fin.tail y)) (fun z : Fin (m + 1) → Z => (z 0, Fin.tail z)) ht
    rw [pow_succ, mul_comm]
    convert h' using 1
    funext x y z
    simp only [finiteTensorPower, Fin.prod_univ_succ, Fin.tail]

theorem ipRank_pow_mul {X Y Z : Type} (T : X → Y → Z → ℚ) {n r : ℕ}
    (h : FiniteTensorRankLE (finiteTensorPower T n) r) (m : ℕ) :
    FiniteTensorRankLE (finiteTensorPower T (m * n)) (r ^ m) := by
  have h' := finiteTensorRankLE_reindex
    (fun (x : Fin (m * n) → X) (j : Fin m) (i : Fin n) => x (finProdFinEquiv (j, i)))
    (fun (y : Fin (m * n) → Y) (j : Fin m) (i : Fin n) => y (finProdFinEquiv (j, i)))
    (fun (z : Fin (m * n) → Z) (j : Fin m) (i : Fin n) => z (finProdFinEquiv (j, i)))
    (ipRank_pow _ h m)
  convert h' using 1
  funext x y z
  exact ipPower_split T m n x y z

/-! ## Kronecker products of sharing patterns -/

section Kron

variable {d e : ShareDims}

/-- High and low parts of a product coordinate. -/
def ipHi {m n : ℕ} (v : Fin (m * n)) : Fin m := (finProdFinEquiv.symm v).1
def ipLo {m n : ℕ} (v : Fin (m * n)) : Fin n := (finProdFinEquiv.symm v).2

theorem ipHiLo_eq {m n : ℕ} {v w : Fin (m * n)} : v = w ↔ ipHi v = ipHi w ∧ ipLo v = ipLo w := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)

def ipHiA (a : (incDimsMul d e).LegA) : d.LegA := (ipHi a.1, ipHi a.2.1, ipHi a.2.2.1, ipHi a.2.2.2)
def ipLoA (a : (incDimsMul d e).LegA) : e.LegA := (ipLo a.1, ipLo a.2.1, ipLo a.2.2.1, ipLo a.2.2.2)
def ipHiB (b : (incDimsMul d e).LegB) : d.LegB := (ipHi b.1, ipHi b.2.1, ipHi b.2.2)
def ipLoB (b : (incDimsMul d e).LegB) : e.LegB := (ipLo b.1, ipLo b.2.1, ipLo b.2.2)
def ipHiC (c : (incDimsMul d e).LegC) : d.LegC := (ipHi c.1, ipHi c.2.1, ipHi c.2.2.1, ipHi c.2.2.2)
def ipLoC (c : (incDimsMul d e).LegC) : e.LegC := (ipLo c.1, ipLo c.2.1, ipLo c.2.2.1, ipLo c.2.2.2)
def ipHiU (u : (incDimsMul d e).LegU) : d.LegU := (ipHi u.1, ipHi u.2.1, ipHi u.2.2)
def ipLoU (u : (incDimsMul d e).LegU) : e.LegU := (ipLo u.1, ipLo u.2.1, ipLo u.2.2)

theorem ipShare_mul (φ : (incDimsMul d e).LegU → ℚ) (φ₁ : d.LegU → ℚ) (φ₂ : e.LegU → ℚ)
    (hφ : ∀ u, φ u = φ₁ (ipHiU u) * φ₂ (ipLoU u)) (a b c) :
    shareTensor (incDimsMul d e) φ a b c =
      shareTensor d φ₁ (ipHiA a) (ipHiB b) (ipHiC c) * shareTensor e φ₂ (ipLoA a) (ipLoB b) (ipLoC c) := by
  unfold shareTensor ipHiA ipLoA ipHiB ipLoB ipHiC ipLoC
  dsimp only
  rw [hφ]
  simp only [ipHiU, ipLoU]
  have hc : (a.1 = b.2.1 ∧ a.2.1 = c.2.1 ∧ b.1 = c.1 ∧ a.2.2.1 = c.2.2.1 ∧ a.2.2.2 = b.2.2) ↔
      ((ipHi a.1 = ipHi b.2.1 ∧ ipHi a.2.1 = ipHi c.2.1 ∧ ipHi b.1 = ipHi c.1 ∧
          ipHi a.2.2.1 = ipHi c.2.2.1 ∧ ipHi a.2.2.2 = ipHi b.2.2) ∧
        (ipLo a.1 = ipLo b.2.1 ∧ ipLo a.2.1 = ipLo c.2.1 ∧ ipLo b.1 = ipLo c.1 ∧
          ipLo a.2.2.1 = ipLo c.2.2.1 ∧ ipLo a.2.2.2 = ipLo b.2.2)) := by
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨congrArg ipHi h1, congrArg ipHi h2, congrArg ipHi h3, congrArg ipHi h4,
        congrArg ipHi h5⟩, ⟨congrArg ipLo h1, congrArg ipLo h2, congrArg ipLo h3,
        congrArg ipLo h4, congrArg ipLo h5⟩⟩
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, ⟨g1, g2, g3, g4, g5⟩⟩
      exact ⟨ipHiLo_eq.2 ⟨h1, g1⟩, ipHiLo_eq.2 ⟨h2, g2⟩, ipHiLo_eq.2 ⟨h3, g3⟩,
        ipHiLo_eq.2 ⟨h4, g4⟩, ipHiLo_eq.2 ⟨h5, g5⟩⟩
  rw [if_congr hc rfl rfl]
  by_cases h1 : (ipHi a.1 = ipHi b.2.1 ∧ ipHi a.2.1 = ipHi c.2.1 ∧ ipHi b.1 = ipHi c.1 ∧
          ipHi a.2.2.1 = ipHi c.2.2.1 ∧ ipHi a.2.2.2 = ipHi b.2.2)
  · by_cases h2 : (ipLo a.1 = ipLo b.2.1 ∧ ipLo a.2.1 = ipLo c.2.1 ∧ ipLo b.1 = ipLo c.1 ∧
          ipLo a.2.2.1 = ipLo c.2.2.1 ∧ ipLo a.2.2.2 = ipLo b.2.2)
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]
    · rw [if_neg (fun h => h2 h.2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]

theorem ipRank_mul (φ : (incDimsMul d e).LegU → ℚ) (φ₁ : d.LegU → ℚ) (φ₂ : e.LegU → ℚ)
    (hφ : ∀ u, φ u = φ₁ (ipHiU u) * φ₂ (ipLoU u)) {n r₁ r₂ : ℕ}
    (h₁ : FiniteTensorRankLE (finiteTensorPower (shareTensor d φ₁) n) r₁)
    (h₂ : FiniteTensorRankLE (finiteTensorPower (shareTensor e φ₂) n) r₂) :
    FiniteTensorRankLE (finiteTensorPower (shareTensor (incDimsMul d e) φ) n) (r₁ * r₂) := by
  have h' := finiteTensorRankLE_reindex
    (fun x : Fin n → (incDimsMul d e).LegA => (fun i => ipHiA (x i), fun i => ipLoA (x i)))
    (fun y : Fin n → (incDimsMul d e).LegB => (fun i => ipHiB (y i), fun i => ipLoB (y i)))
    (fun z : Fin n → (incDimsMul d e).LegC => (fun i => ipHiC (z i), fun i => ipLoC (z i)))
    (FiniteTensorRankLE.tensor h₁ h₂)
  convert h' using 1
  funext x y z
  simp only [finiteTensorPower, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => ipShare_mul φ φ₁ φ₂ hφ _ _ _

end Kron

/-! ## Typed mixed blocks -/

/-- Typed split-product structure of a `U` table along the factor list. -/
def IpSplitT (M : ℕ) : (fs : List IncFactor) → ((incMixDims fs M).LegU → ℚ) → Prop
  | [], _ => True
  | f :: fs, φ => ∃ (φ₁ : (incDimsPow (f.dims1 M) f.mult).LegU → ℚ)
      (φ₂ : (incMixDims fs M).LegU → ℚ), IpSplitT M fs φ₂ ∧
      ∀ u, φ u = φ₁ (ipHiU (d := incDimsPow (f.dims1 M) f.mult) (e := incMixDims fs M) u) *
        φ₂ (ipLoU (d := incDimsPow (f.dims1 M) f.mult) (e := incMixDims fs M) u)

/-- One factor (sparse: IP1-S; dense: IP1-D). -/
theorem ipFactor_rank (hDense : stub_pi% @ipDense_rank.stmt)
    (hZhou : ∀ f : FiniteTensorClass ℂ →+* ℝ, Monotone f → Nonempty (ZhouPlacement f))
    (f : IncFactor) (hf : f.OK) (M : ℕ) (φ : (incDimsPow (f.dims1 M) f.mult).LegU → ℚ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n r : ℕ, 0 < n ∧
      FiniteTensorRankLE (finiteTensorPower (shareTensor (incDimsPow (f.dims1 M) f.mult) φ) n) r ∧
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * (f.price + ε)) := by
  cases f with
  | sparse a k => exact ipSparse_rank hZhou a hf.1 hf.2 k M φ ε hε
  | dense l w c k => exact hDense l w c hf.1 hf.2.1 hf.2.2 k M φ ε hε

/-- **IP2-M (typed).** -/
theorem ipMixT_rank (hDense : stub_pi% @ipDense_rank.stmt)
    (hZhou : ∀ f : FiniteTensorClass ℂ →+* ℝ, Monotone f → Nonempty (ZhouPlacement f)) (M : ℕ) :
    ∀ fs : List IncFactor, (∀ f ∈ fs, f.OK) → ∀ φ : (incMixDims fs M).LegU → ℚ, IpSplitT M fs φ →
      ∀ ε : ℝ, 0 < ε → ∃ n r : ℕ, 0 < n ∧
        FiniteTensorRankLE (finiteTensorPower (shareTensor (incMixDims fs M) φ) n) r ∧
        (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * (incMixPrice fs + ε))
  | [], _, φ, _, ε, hε => by
    refine ⟨1, 1, one_pos, ipRank_unit _ ?_ ?_, ?_⟩
    · simp only [incMixDims, List.foldr, ShareDims.LegA]
      exact Fintype.card_eq_one_iff.2 ⟨fun _ => (0, 0, 0, 0), fun y => funext fun i =>
        Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _)
          (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))⟩
    · simp only [incMixDims, List.foldr, ShareDims.LegB]
      exact Fintype.card_eq_one_iff.2 ⟨fun _ => (0, 0, 0), fun y => funext fun i =>
        Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
    · push_cast
      exact Real.one_le_rpow (by norm_num) (by simp [incMixPrice]; positivity)
  | f :: fs, hfs, φ, ⟨φ₁, φ₂, hs, hφ⟩, ε, hε => by
    obtain ⟨n₁, r₁, hn₁, hr₁, hb₁⟩ :=
      ipFactor_rank hDense hZhou f (hfs f List.mem_cons_self) M φ₁ (ε / 2) (by positivity)
    obtain ⟨n₂, r₂, hn₂, hr₂, hb₂⟩ := ipMixT_rank hDense hZhou M fs
      (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) φ₂ hs (ε / 2) (by positivity)
    have h1 := ipRank_pow_mul _ hr₁ n₂
    have h2 := ipRank_pow_mul _ hr₂ n₁
    rw [mul_comm n₁ n₂] at h2
    refine ⟨n₂ * n₁, r₁ ^ n₂ * r₂ ^ n₁, Nat.mul_pos hn₂ hn₁,
      ipRank_mul (d := incDimsPow (f.dims1 M) f.mult) (e := incMixDims fs M) φ φ₁ φ₂ hφ h1 h2, ?_⟩
    have e2 : incMixPrice (f :: fs) = f.price + incMixPrice fs := by simp [incMixPrice]
    rw [e2]
    push_cast
    calc (r₁ : ℝ) ^ n₂ * (r₂ : ℝ) ^ n₁ ≤
          ((2 : ℝ) ^ ((n₁ : ℝ) * M * (f.price + ε / 2))) ^ n₂ *
            ((2 : ℝ) ^ ((n₂ : ℝ) * M * (incMixPrice fs + ε / 2))) ^ n₁ := by gcongr
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          ring

/-! ## From the flat split to the typed one -/

theorem ipUs_prod (M : ℕ) : ∀ fs : List IncFactor,
    ((incMixUs fs M).map (·.1)).prod = (incMixDims fs M).ACU ∧
      ((incMixUs fs M).map (·.2.1)).prod = (incMixDims fs M).ABU ∧
      ((incMixUs fs M).map (·.2.2)).prod = (incMixDims fs M).CU
  | [] => ⟨rfl, rfl, rfl⟩
  | f :: fs => by
    obtain ⟨h1, h2, h3⟩ := ipUs_prod M fs
    simp only [incMixUs, List.map_cons, List.prod_cons] at h1 h2 h3 ⊢
    exact ⟨by rw [h1]; rfl, by rw [h2]; rfl, by rw [h3]; rfl⟩

theorem ipDigit_zero (a : ℕ) (as : List ℕ) (v : ℕ) (hv : v < a * as.prod) :
    incSplitDigit (a :: as) v 0 = v / as.prod := by
  unfold incSplitDigit
  simp only [List.drop_succ_cons, List.drop_zero, List.getD_cons_zero]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by
    rcases Nat.eq_zero_or_pos as.prod with h | h
    · rw [h, mul_zero] at hv; omega
    · exact h)]
  exact hv

theorem ipDigit_succ (a : ℕ) (as : List ℕ) (v j : ℕ) :
    incSplitDigit (a :: as) v (j + 1) = incSplitDigit as (v % as.prod) j := by
  unfold incSplitDigit
  simp only [List.drop_succ_cons, List.getD_cons_succ]
  by_cases hj : j < as.length
  · have hsplit : as.prod = (as.drop (j + 1)).prod * (as.getD j 1 * (as.take j).prod) := by
      conv_lhs => rw [← List.take_append_drop j as]
      rw [List.prod_append, List.drop_eq_getElem_cons hj, List.prod_cons, List.getD_eq_getElem _ _ hj]
      ring
    rw [hsplit, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  · simp only [List.getElem?_eq_none (show as.length ≤ j by omega), Option.getD_none, Nat.mod_one,
      List.getD_eq_getElem?_getD]

/-- The flat split, read on typed coordinates, is a typed split. -/
theorem ipSplit_typed (M : ℕ) : ∀ (fs : List IncFactor) (ψ : ℕ → ℕ → ℕ → ℕ → ℚ),
    IpSplitT M fs (fun u => ∏ j ∈ range fs.length,
      ψ j (incSplitDigit ((incMixUs fs M).map (·.1)) u.1 j)
        (incSplitDigit ((incMixUs fs M).map (·.2.1)) u.2.1 j)
        (incSplitDigit ((incMixUs fs M).map (·.2.2)) u.2.2 j))
  | [], _ => trivial
  | f :: fs, ψ => by
    refine ⟨fun u => ψ 0 u.1 u.2.1 u.2.2, _, ipSplit_typed M fs (fun j => ψ (j + 1)), ?_⟩
    intro u
    obtain ⟨h1, h2, h3⟩ := ipUs_prod M fs
    beta_reduce
    rw [List.length_cons, prod_range_succ', mul_comm]
    congr 1
    · simp only [incMixUs, List.map_cons]
      have hu1 : (u.1 : ℕ) < (incDimsPow (f.dims1 M) f.mult).ACU * (incMixDims fs M).ACU := u.1.isLt
      have hu2 : (u.2.1 : ℕ) < (incDimsPow (f.dims1 M) f.mult).ABU * (incMixDims fs M).ABU :=
        u.2.1.isLt
      have hu3 : (u.2.2 : ℕ) < (incDimsPow (f.dims1 M) f.mult).CU * (incMixDims fs M).CU :=
        u.2.2.isLt
      simp only [incMixUs] at h1 h2 h3
      rw [ipDigit_zero _ _ _ (by rw [h1]; exact hu1), ipDigit_zero _ _ _ (by rw [h2]; exact hu2),
        ipDigit_zero _ _ _ (by rw [h3]; exact hu3), h1, h2, h3]
      rfl
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp only [incMixUs, List.map_cons]
      simp only [incMixUs] at h1 h2 h3
      rw [ipDigit_succ, ipDigit_succ, ipDigit_succ, h1, h2, h3]
      rfl

/-- **IP2-M** (given IP1-D). -/
theorem ipMix_rank_of (hDense : stub_pi% @ipDense_rank.stmt) : stub_pi% @ipMix_rank.stmt := by
  intro hZhou fs hfs M Φ hΦ ε hε
  obtain ⟨-, -, ⟨e1, e2, e3, φs, hφs⟩⟩ := hΦ
  apply ipMixT_rank hDense hZhou M fs hfs _ _ ε hε
  have heq : ipPhiQ (incMixDims fs M) Φ = fun u => ∏ j ∈ range (incMixUs fs M).length,
      ((φs j (incSplitDigit ((incMixUs fs M).map (·.1)) u.1 j)
        (incSplitDigit ((incMixUs fs M).map (·.2.1)) u.2.1 j)
        (incSplitDigit ((incMixUs fs M).map (·.2.2)) u.2.2 j) : ℤ) : ℚ) := by
    funext u
    unfold ipPhiQ
    rw [hφs _ u.1.isLt _ u.2.1.isLt _ u.2.2.isLt, Int.cast_prod]
  rw [heq]
  have hl : (incMixUs fs M).length = fs.length := by simp [incMixUs]
  rw [hl]
  exact ipSplit_typed M fs fun j a b c => (φs j a b c : ℚ)

end Modular
end APSPResearch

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
# IP1-D `ipDense_rank`: the dense factor

* `ipdSel`: the 0/1 matrix-product tensor in the orientation of `ScaledIntegerSelectorFormula`
  (`p : rows × inner`, `q : inner × cols`, `o : rows × cols`); `ipdSel_rank`: a scaled integer
  selector formula of rank `r` gives a rational rank-`r` decomposition.
* `ipdPow_eq`, `ipdRank_core`: on a block with trivial `U` leg, the `n`-th power of
  `shareTensor d Φ` is `Φ(·)^n` times a restriction (by injections of the index tuples) of the
  `q`-th power of the selector tensor, whenever `d.AC^n ≤ rows^q`, `d.AB^n ≤ inner^q`,
  `d.BC^n ≤ cols^q`.
* `ipDense_rank_done`: the action of `ppAction_exists` at slack `ε / (2(k+1))`, with
  `qθ ≥ knM` and `n` large enough that the ceiling slack `θ(mc + ε')` is `≤ nMε/2`.
* `ipMix_rank_done` (IP2-M) := `ipMix_rank_of ipDense_rank_done`.
-/

namespace APSPResearch
namespace Modular

open Classical Finset

/-- The 0/1 matrix-product tensor in the orientation of `ScaledIntegerSelectorFormula`. -/
def ipdSel (i k j : ℕ) : Fin i × Fin k → Fin k × Fin j → Fin i × Fin j → ℚ :=
  fun p q o => if p.1 = o.1 ∧ q.2 = o.2 ∧ p.2 = q.1 then 1 else 0

theorem ipdSel_rank {i k j r : ℕ} (F : ScaledIntegerSelectorFormula i k j r) :
    FiniteTensorRankLE (ipdSel i k j) r := by
  have hs : (F.scale : ℚ) ≠ 0 := by exact_mod_cast F.scale_pos.ne'
  refine (finiteTensorRankLE_iff _ _).2 ⟨fun t p => (F.formula.leftWeight t p : ℚ) / F.scale,
    fun t q => (F.formula.rightWeight t q : ℚ), fun t o => (F.formula.outputWeight o t : ℚ), ?_⟩
  intro p q o
  have h := congrArg (fun z : ℤ => (z : ℚ)) (F.coeff o.1 o.2 p q)
  simp only [Int.cast_sum, Int.cast_mul] at h
  have h2 : (∑ t, (F.formula.leftWeight t p : ℚ) / F.scale * (F.formula.rightWeight t q : ℚ) *
      (F.formula.outputWeight o t : ℚ)) =
      (∑ t, (F.formula.outputWeight (o.1, o.2) t : ℚ) * (F.formula.leftWeight t p : ℚ) *
        (F.formula.rightWeight t q : ℚ)) / F.scale := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [h2, h]
  unfold ipdSel
  split_ifs <;> simp [hs]

theorem ipdRank_smul {X Y Z : Type} (T : X → Y → Z → ℚ) (c : ℚ) {r : ℕ}
    (h : FiniteTensorRankLE T r) : FiniteTensorRankLE (fun x y z => c * T x y z) r := by
  obtain ⟨A, B, C, h⟩ := (finiteTensorRankLE_iff _ _).1 h
  refine (finiteTensorRankLE_iff _ _).2 ⟨fun t x => c * A t x, B, C, fun x y z => ?_⟩
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

section Core

variable (d : ShareDims) {n q R W C : ℕ}

/-- Power identity on a block with trivial `U` leg. -/
theorem ipdPow_eq (hACU : ∀ u v : Fin d.ACU, u = v) (hABU : ∀ u v : Fin d.ABU, u = v)
    (Φ : d.LegU → ℚ) (u0 : d.LegU) (hΦ : ∀ u, Φ u = Φ u0)
    (eR : (Fin n → Fin d.AC) → (Fin q → Fin R)) (eW : (Fin n → Fin d.AB) → (Fin q → Fin W))
    (eC : (Fin n → Fin d.BC) → (Fin q → Fin C)) (iR : Function.Injective eR)
    (iW : Function.Injective eW) (iC : Function.Injective eC)
    (x : Fin n → d.LegA) (y : Fin n → d.LegB) (z : Fin n → d.LegC) :
    finiteTensorPower (shareTensor d Φ) n x y z =
      Φ u0 ^ n * finiteTensorPower (ipdSel R W C) q
        (fun j => (eR (fun i => (x i).2.1) j, eW (fun i => (x i).1) j))
        (fun j => (eW (fun i => (y i).2.1) j, eC (fun i => (y i).1) j))
        (fun j => (eR (fun i => (z i).2.1) j, eC (fun i => (z i).1) j)) := by
  unfold finiteTensorPower shareTensor ipdSel
  by_cases hall : (fun i => (x i).1) = (fun i => (y i).2.1) ∧
      (fun i => (x i).2.1) = (fun i => (z i).2.1) ∧ (fun i => (y i).1) = (fun i => (z i).1)
  · obtain ⟨h1, h2, h3⟩ := hall
    have hl : ∀ i ∈ (univ : Finset (Fin n)), (if (x i).1 = (y i).2.1 ∧ (x i).2.1 = (z i).2.1 ∧
        (y i).1 = (z i).1 ∧ (x i).2.2.1 = (z i).2.2.1 ∧ (x i).2.2.2 = (y i).2.2 then
        Φ ((x i).2.2.1, (x i).2.2.2, (z i).2.2.2) else 0) = Φ u0 := by
      intro i _
      rw [if_pos ⟨congrFun h1 i, congrFun h2 i, congrFun h3 i, hACU _ _, hABU _ _⟩, hΦ]
    rw [Finset.prod_congr rfl hl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_eq_one, mul_one]
    intro j _
    rw [if_pos]
    exact ⟨by rw [h2], by rw [h3], by rw [h1]⟩
  · have hi : ∃ i, ¬((x i).1 = (y i).2.1 ∧ (x i).2.1 = (z i).2.1 ∧ (y i).1 = (z i).1) := by
      by_contra hne
      push Not at hne
      exact hall ⟨funext fun i => (hne i).1, funext fun i => (hne i).2.1,
        funext fun i => ((hne i).2.2)⟩
    obtain ⟨i, hi⟩ := hi
    have hj : ∃ j, ¬(eR (fun i => (x i).2.1) j = eR (fun i => (z i).2.1) j ∧
        eC (fun i => (y i).1) j = eC (fun i => (z i).1) j ∧
        eW (fun i => (x i).1) j = eW (fun i => (y i).2.1) j) := by
      by_contra hne
      push Not at hne
      exact hall ⟨iW (funext fun j => (hne j).2.2), iR (funext fun j => (hne j).1),
        iC (funext fun j => ((hne j).2.1))⟩
    obtain ⟨j, hj⟩ := hj
    rw [Finset.prod_eq_zero (Finset.mem_univ i), Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    · exact if_neg hj
    · rw [if_neg]
      rintro ⟨h1, h2, h3, -, -⟩
      exact hi ⟨h1, h2, h3⟩

/-- Rank of the `n`-th power of a block with trivial `U` leg, from a selector action. -/
theorem ipdRank_core (hACU : d.ACU = 1) (hABU : d.ABU = 1) (hCU : d.CU = 1)
    (Φ : d.LegU → ℚ) (a : SelectorArenaMenuAction) (n q : ℕ) (hR : d.AC ^ n ≤ a.rows ^ q)
    (hW : d.AB ^ n ≤ a.inner ^ q) (hC : d.BC ^ n ≤ a.cols ^ q) :
    FiniteTensorRankLE (finiteTensorPower (shareTensor d Φ) n) (a.rank ^ q) := by
  have sub : ∀ m : ℕ, m = 1 → ∀ u v : Fin m, u = v := fun m hm u v => by
    subst hm; exact Subsingleton.elim u v
  have u0 : d.LegU := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  have hΦ : ∀ u, Φ u = Φ u0 := fun u => by
    congr 1
    exact Prod.ext (sub _ hACU _ _) (Prod.ext (sub _ hABU _ _) (sub _ hCU _ _))
  obtain ⟨eR⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n → Fin d.AC) (β := Fin q → Fin a.rows) (by simpa using hR)
  obtain ⟨eW⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n → Fin d.AB) (β := Fin q → Fin a.inner) (by simpa using hW)
  obtain ⟨eC⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n → Fin d.BC) (β := Fin q → Fin a.cols) (by simpa using hC)
  have h := ipdRank_smul _ (Φ u0 ^ n) (finiteTensorRankLE_reindex
    (fun (x : Fin n → d.LegA) j => (eR (fun i => (x i).2.1) j, eW (fun i => (x i).1) j))
    (fun (y : Fin n → d.LegB) j => (eW (fun i => (y i).2.1) j, eC (fun i => (y i).1) j))
    (fun (z : Fin n → d.LegC) j => (eR (fun i => (z i).2.1) j, eC (fun i => (z i).1) j))
    (ipRank_pow _ (ipdSel_rank a.formula) q))
  convert h using 1
  funext x y z
  exact ipdPow_eq d (sub _ hACU) (sub _ hABU) Φ u0 hΦ eR eW eC eR.injective eW.injective
    eC.injective x y z

end Core

/-- `((2^⌊Mx⌋)^k)^n ≤ R^q` when `R = 2^{θx}` and `knM ≤ qθ`. -/
theorem ipdCard_le (x : ℚ) (hx : 0 < x) (k n M q : ℕ) (θ : ℝ)
    (hq : (k : ℝ) * n * M ≤ q * θ) (R : ℕ) (hR : (R : ℝ) = (2 : ℝ) ^ (θ * (x : ℝ))) :
    ((2 ^ ⌊(M : ℚ) * x⌋₊) ^ k) ^ n ≤ R ^ q := by
  have hf : ((⌊(M : ℚ) * x⌋₊ : ℚ)) ≤ (M : ℚ) * x := Nat.floor_le (by positivity)
  have hf' : ((⌊(M : ℚ) * x⌋₊ : ℕ) : ℝ) ≤ (M : ℝ) * (x : ℝ) := by exact_mod_cast hf
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have key : ((((2 ^ ⌊(M : ℚ) * x⌋₊) ^ k) ^ n : ℕ) : ℝ) ≤ ((R ^ q : ℕ) : ℝ) := by
    calc ((((2 ^ ⌊(M : ℚ) * x⌋₊) ^ k) ^ n : ℕ) : ℝ)
        = (2 : ℝ) ^ (((⌊(M : ℚ) * x⌋₊ * k * n : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast]; push_cast; rw [← pow_mul, ← pow_mul, mul_assoc]
      _ ≤ (2 : ℝ) ^ (θ * x * q) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          calc (⌊(M : ℚ) * x⌋₊ : ℝ) * k * n ≤ (M : ℝ) * x * k * n := by gcongr
            _ = x * (k * n * M) := by ring
            _ ≤ x * (q * θ) := by gcongr
            _ = θ * x * q := by ring
      _ = ((R ^ q : ℕ) : ℝ) := by
          rw [Nat.cast_pow, hR, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact_mod_cast key

/-- **IP1-D.** -/
theorem ipDense_rank_done : stub_pi% @ipDense_rank.stmt := by
  intro l w c hl hw hc k M Φ ε hε
  have hACU :
      (incDimsPow ((IncFactor.dense l w c k).dims1 M) k).ACU = 1 := by simp [incDimsPow, IncFactor.dims1]
  have hABU :
      (incDimsPow ((IncFactor.dense l w c k).dims1 M) k).ABU = 1 := by simp [incDimsPow, IncFactor.dims1]
  have hCU :
      (incDimsPow ((IncFactor.dense l w c k).dims1 M) k).CU = 1 := by simp [incDimsPow, IncFactor.dims1]
  have hAC :
      (incDimsPow ((IncFactor.dense l w c k).dims1 M) k).AC = (2 ^ ⌊(M : ℚ) * l⌋₊) ^ k := rfl
  have hAB :
      (incDimsPow ((IncFactor.dense l w c k).dims1 M) k).AB = (2 ^ ⌊(M : ℚ) * w⌋₊) ^ k := rfl
  have hBC :
      (incDimsPow ((IncFactor.dense l w c k).dims1 M) k).BC = (2 ^ ⌊(M : ℚ) * c⌋₊) ^ k := rfl
  -- the action at slack `ε'`
  set ε' : ℝ := ε / (2 * ((k : ℝ) + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨a, ⟨θ, hθ, hrows, hinner, hcols, hrank⟩, hdims⟩ :=
    ppAction_exists (l, w, c) ⟨hl, hw, hc⟩ ε' hε'0
  simp only at hrows hinner hcols hrank
  set mc := matrixCurve (l : ℝ) (w : ℝ) (c : ℝ) with hmc
  have hmc0 : 0 ≤ mc + ε' := by
    have h1 : (1 : ℝ) ≤ a.rank := by
      have : 1 ≤ a.rank := le_trans (by nlinarith [hdims.1, hdims.2.1]) hdims.2.2.2.1
      exact_mod_cast this
    by_contra hneg
    push Not at hneg
    have : (2 : ℝ) ^ (θ * (mc + ε')) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (mul_neg_of_pos_of_neg hθ hneg)
    linarith
  by_cases hM : M = 0
  · -- trivial block
    refine ⟨1, a.rank ^ 0, one_pos, ipdRank_core _ hACU hABU hCU Φ a 1 0 ?_ ?_ ?_, ?_⟩
    · rw [hAC, hM]; simp
    · rw [hAB, hM]; simp
    · rw [hBC, hM]; simp
    · simp [hM]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM
  -- choose `n` with `θ (mc + ε') ≤ n M ε / 2`
  set n : ℕ := ⌈θ * (mc + ε') * 2 / ((M : ℝ) * ε)⌉₊ + 1 with hn
  have hn1 : 0 < n := Nat.succ_pos _
  have hnθ : θ * (mc + ε') ≤ (n : ℝ) * M * ε / 2 := by
    have h1 : θ * (mc + ε') * 2 / ((M : ℝ) * ε) ≤ n := by
      rw [hn]; push_cast
      exact (Nat.le_ceil _).trans (by linarith)
    have hMε : 0 < (M : ℝ) * ε := by positivity
    rw [div_le_iff₀ hMε] at h1
    linarith
  -- choose `q` with `knM ≤ qθ < knM + θ`
  set q : ℕ := ⌈(k : ℝ) * n * M / θ⌉₊ with hq
  have hq1 : (k : ℝ) * n * M ≤ q * θ := by
    rw [← div_le_iff₀ hθ]; exact Nat.le_ceil _
  have hq2 : (q : ℝ) * θ ≤ (k : ℝ) * n * M + θ := by
    have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (k : ℝ) * n * M / θ)
    rw [← hq] at h
    have h' : (q : ℝ) * θ < ((k : ℝ) * n * M / θ + 1) * θ := mul_lt_mul_of_pos_right h hθ
    rw [add_mul, div_mul_cancel₀ _ hθ.ne', one_mul] at h'
    exact h'.le
  refine ⟨n, a.rank ^ q, hn1, ipdRank_core _ hACU hABU hCU Φ a n q ?_ ?_ ?_, ?_⟩
  · rw [hAC]; exact ipdCard_le l hl k n M q θ hq1 _ hrows
  · rw [hAB]; exact ipdCard_le w hw k n M q θ hq1 _ hinner
  · rw [hBC]; exact ipdCard_le c hc k n M q θ hq1 _ hcols
  · have hr0 : (0 : ℝ) ≤ a.rank := Nat.cast_nonneg _
    calc ((a.rank ^ q : ℕ) : ℝ) = (a.rank : ℝ) ^ q := by push_cast; rfl
      _ ≤ ((2 : ℝ) ^ (θ * (mc + ε'))) ^ q := pow_le_pow_left₀ hr0 hrank q
      _ = (2 : ℝ) ^ ((q : ℝ) * θ * (mc + ε')) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * M * ((k : ℝ) * mc + ε)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have e1 : (q : ℝ) * θ * (mc + ε') ≤ ((k : ℝ) * n * M + θ) * (mc + ε') :=
            mul_le_mul_of_nonneg_right hq2 hmc0
          have e2 : (k : ℝ) * n * M * ε' ≤ (n : ℝ) * M * ε / 2 := by
            have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have : (k : ℝ) * ε' ≤ ε / 2 := by
              rw [hε', mul_div_assoc']
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
            have hnM : (0 : ℝ) ≤ (n : ℝ) * M := by positivity
            nlinarith
          nlinarith

/-- **IP2-M.** -/
theorem ipMix_rank_done : stub_pi% @ipMix_rank.stmt := ipMix_rank_of ipDense_rank_done

end Modular
end APSPResearch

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
# IP-P `ipPlan_exists`: plans exist

* `ippDims_pos`: every dimension of a mixed block is positive.
* `IppGood S ε e`: `e` is a valid entry, and its size is within the budget of every menu entry
  of `S` that has its dimensions and admits its table.
* `ipp_entry`: for an admissible `(d, Φ)` of some menu entry, take the menu entry `s*` admitting
  it with the least `M(price+ε)`, then `ipMix_rank_done` → `ipEnt_of_rank_done`.
* `ipp_admFinite`: the admissible pairs `(d, Φ)` of a finite menu form a finite set (0/1 lists
  of fixed length).
* `ipPlan_exists_done`.
-/

namespace APSPResearch
namespace Modular

open Classical

/-! ## Positivity of the dimensions -/

theorem ippDims1_pos (f : IncFactor) (M : ℕ) :
    0 < (f.dims1 M).BC ∧ 0 < (f.dims1 M).AB ∧ 0 < (f.dims1 M).AC ∧ 0 < (f.dims1 M).ACU ∧
      0 < (f.dims1 M).ABU ∧ 0 < (f.dims1 M).CU := by
  cases f <;> simp [IncFactor.dims1, ShareDims.ofAxes]

theorem ippDims_pos (M : ℕ) : ∀ fs : List IncFactor,
    0 < (incMixDims fs M).BC ∧ 0 < (incMixDims fs M).AB ∧ 0 < (incMixDims fs M).AC ∧
      0 < (incMixDims fs M).ACU ∧ 0 < (incMixDims fs M).ABU ∧ 0 < (incMixDims fs M).CU
  | [] => by simp [incMixDims]
  | f :: fs => by
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ippDims_pos M fs
    obtain ⟨j1, j2, j3, j4, j5, j6⟩ := ippDims1_pos f M
    have e : incMixDims (f :: fs) M =
        incDimsMul (incDimsPow (f.dims1 M) f.mult) (incMixDims fs M) := rfl
    rw [e]
    simp only [incDimsMul, incDimsPow]
    exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity⟩

theorem ippXs_pos (fs : List IncFactor) (M : ℕ) : 1 ≤ ipXs (incMixDims fs M) := by
  obtain ⟨-, i2, i3, i4, i5, -⟩ := ippDims_pos M fs
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos i2 i3) i4) i5

/-! ## Good entries -/

/-- A valid entry within the budget of every menu entry of `S` that it serves. -/
def IppGood (S : List (List IncFactor × ℕ)) (ε : ℝ) (e : IpEnt) : Prop :=
  e.Ok ∧ ∀ s ∈ S, incMixDims s.1 s.2 = e.d → ipAdm (incMixUs s.1 s.2) e.d e.Φ →
    (e.size : ℝ) ≤ (2 : ℝ) ^ (((e.s * s.2 : ℕ) : ℝ) * (incMixPrice s.1 + ε))

/-- The size of an entry built from the menu entry `(fs, M)`. -/
theorem ipp_size_le (fs : List IncFactor) (hfs : ∀ f ∈ fs, f.OK) (M : ℕ) (Φ : List ℤ) (n r : ℕ)
    (ε : ℝ) (hε : 0 < ε) (hr : (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * (incMixPrice fs + ε)))
    (F : PpFormula) (hF : F.U.R ≤ max r 1) :
    ((⟨incMixDims fs M, Φ, n, F⟩ : IpEnt).size : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * (incMixPrice fs + ε)) := by
  set B := (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * (incMixPrice fs + ε)) with hB
  obtain ⟨hX, hY, hZ⟩ := ipMixDims_le_done fs hfs M
  have hleg : ∀ x : ℕ, (x : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * incMixPrice fs) → ((x ^ n : ℕ) : ℝ) ≤ B := by
    intro x hx
    calc ((x ^ n : ℕ) : ℝ) = (x : ℝ) ^ n := by push_cast; rfl
      _ ≤ ((2 : ℝ) ^ ((M : ℝ) * incMixPrice fs)) ^ n := pow_le_pow_left₀ (by positivity) hx n
      _ = (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * incMixPrice fs) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ B := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : (0 : ℝ) ≤ (n : ℝ) * M * ε := by positivity
          nlinarith
  have h1 : (1 : ℝ) ≤ B := by
    have hx1 : 1 ≤ ipXs (incMixDims fs M) ^ n := Nat.one_le_pow _ _ (ippXs_pos fs M)
    have := hleg _ hX
    calc (1 : ℝ) ≤ ((ipXs (incMixDims fs M) ^ n : ℕ) : ℝ) := by exact_mod_cast hx1
      _ ≤ B := this
  have hR : (F.U.R : ℝ) ≤ B := by
    have : (F.U.R : ℝ) ≤ max (r : ℝ) 1 := by exact_mod_cast hF
    exact this.trans (max_le hr h1)
  unfold IpEnt.size
  simp only
  push_cast
  exact max_le hR (max_le (by exact_mod_cast hleg _ hX) (max_le (by exact_mod_cast hleg _ hY)
    (by exact_mod_cast hleg _ hZ)))

/-- One good entry for each admissible pair of the menu. -/
theorem ipp_entry
    (hZhou : ∀ f : FiniteTensorClass ℂ →+* ℝ, Monotone f → Nonempty (ZhouPlacement f))
    (S : List (List IncFactor × ℕ)) (hS : ∀ s ∈ S, ∀ f ∈ s.1, f.OK) (ε : ℝ) (hε : 0 < ε)
    (s0 : List IncFactor × ℕ) (hs0 : s0 ∈ S) (Φ : List ℤ)
    (hΦ : ipAdm (incMixUs s0.1 s0.2) (incMixDims s0.1 s0.2) Φ) :
    ∃ e : IpEnt, IppGood S ε e ∧ e.d = incMixDims s0.1 s0.2 ∧ e.Φ = Φ := by
  set d0 := incMixDims s0.1 s0.2 with hd0
  set A := S.toFinset.filter fun s => incMixDims s.1 s.2 = d0 ∧ ipAdm (incMixUs s.1 s.2) d0 Φ
  have hA : A.Nonempty := ⟨s0, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hs0, rfl, hΦ⟩⟩
  obtain ⟨s1, hs1, hmin⟩ := Finset.exists_min_image A
    (fun s : List IncFactor × ℕ => (s.2 : ℝ) * (incMixPrice s.1 + ε)) hA
  obtain ⟨hs1S, hd1, hΦ1⟩ := Finset.mem_filter.1 hs1
  have hs1S' := List.mem_toFinset.1 hs1S
  rw [← hd1] at hΦ1
  obtain ⟨n, r, hn, hrank, hr⟩ := ipMix_rank_done hZhou s1.1 (hS s1 hs1S') s1.2 Φ hΦ1 ε hε
  obtain ⟨F, hok, hF⟩ := ipEnt_of_rank_done _ Φ n r hn hrank
  have hsz := ipp_size_le s1.1 (hS s1 hs1S') s1.2 Φ n r ε hε hr F hF
  refine ⟨⟨incMixDims s1.1 s1.2, Φ, n, F⟩, ⟨hok, ?_⟩, hd1, rfl⟩
  intro s hs hds hadm
  have hsA : s ∈ A := Finset.mem_filter.2 ⟨List.mem_toFinset.2 hs, hds.trans hd1, by
    have h : ipAdm (incMixUs s.1 s.2) (incMixDims s1.1 s1.2) Φ := hadm
    rwa [hd1] at h⟩
  have hm := hmin s hsA
  refine hsz.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  simp only at hm ⊢
  push_cast
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * s1.2 * (incMixPrice s1.1 + ε) = n * (s1.2 * (incMixPrice s1.1 + ε)) := by ring
    _ ≤ n * (s.2 * (incMixPrice s.1 + ε)) := mul_le_mul_of_nonneg_left hm hn0
    _ = n * s.2 * (incMixPrice s.1 + ε) := by ring

/-- A list of good entries covering a list of pairs. -/
theorem ipp_list (S : List (List IncFactor × ℕ)) (ε : ℝ) :
    ∀ P : List (ShareDims × List ℤ),
      (∀ p ∈ P, ∃ e : IpEnt, IppGood S ε e ∧ e.d = p.1 ∧ e.Φ = p.2) →
      ∃ ents : List IpEnt, (∀ p ∈ P, ∃ e ∈ ents, e.d = p.1 ∧ e.Φ = p.2) ∧
        ∀ e ∈ ents, IppGood S ε e
  | [], _ => ⟨[], by simp, by simp⟩
  | p :: P, h => by
    obtain ⟨ents, h1, h2⟩ := ipp_list S ε P fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨e, he, hd, hΦ⟩ := h p List.mem_cons_self
    refine ⟨e :: ents, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨e, List.mem_cons_self, hd, hΦ⟩
      · obtain ⟨e', he', h'⟩ := h1 q hq
        exact ⟨e', List.mem_cons_of_mem _ he', h'⟩
    · intro e' he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact he
      · exact h2 e' he'

/-- 0/1 lists of a fixed length form a finite set. -/
theorem ipp_binFinite (N : ℕ) :
    {Φ : List ℤ | Φ.length = N ∧ ∀ v ∈ Φ, v = 0 ∨ v = 1}.Finite := by
  refine ((List.finite_length_eq Bool N).image (List.map fun b : Bool => if b then (1 : ℤ) else 0)).subset ?_
  intro Φ ⟨hlen, hbin⟩
  refine ⟨Φ.map fun v => decide (v = 1), by simpa using hlen, ?_⟩
  rw [List.map_map]
  conv_rhs => rw [← List.map_id Φ]
  refine List.map_congr_left fun v hv => ?_
  rcases hbin v hv with rfl | rfl <;> simp

/-- The admissible pairs of a finite menu. -/
theorem ipp_admFinite (S : List (List IncFactor × ℕ)) :
    {p : ShareDims × List ℤ | ∃ s ∈ S, p.1 = incMixDims s.1 s.2 ∧
      ipAdm (incMixUs s.1 s.2) p.1 p.2}.Finite := by
  refine (S.toFinset.finite_toSet.biUnion fun s _ =>
    (ipp_binFinite ((incMixDims s.1 s.2).ACU * (incMixDims s.1 s.2).ABU *
      (incMixDims s.1 s.2).CU)).image fun Φ => (incMixDims s.1 s.2, Φ)).subset ?_
  rintro ⟨d, Φ⟩ ⟨s, hs, hd, hadm⟩
  simp only at hd hadm
  subst hd
  refine Set.mem_biUnion (x := s) (by simpa using hs) ⟨Φ, ⟨hadm.1, hadm.2.1⟩, rfl⟩

/-- **IP-P.** -/
theorem ipPlan_exists_done : stub_pi% @ipPlan_exists.stmt := by
  intro hZhou S hS ε hε
  obtain ⟨ents, hcov, hgood⟩ := ipp_list S ε (ipp_admFinite S).toFinset.toList (by
    intro p hp
    obtain ⟨s, hs, hd, hadm⟩ := (Set.Finite.mem_toFinset _).1 (Finset.mem_toList.1 hp)
    obtain ⟨e, he, hed, heΦ⟩ := ipp_entry hZhou S hS ε hε s hs p.2 (hd ▸ hadm)
    exact ⟨e, he, hed.trans hd.symm, heΦ⟩)
  obtain ⟨c, hc⟩ := ppConv_fine_exists ε hε
  refine ⟨⟨ents, c⟩, fun e he => (hgood e he).1, fun s hs => ⟨?_, ?_⟩, hc⟩
  · intro Φ hΦ
    exact hcov (incMixDims s.1 s.2, Φ) (Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2
      ⟨s, hs, rfl, hΦ⟩))
  · intro e he hd hadm
    exact (hgood e he).2 s hs hd.symm hadm

end Modular
end APSPResearch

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
# IP-T `ipTime_rate`: the explicit time is within the rate

On `ps = ipParsOf s t L Bd` (write `Y = M t`, `p = incMixPrice s.1`):
* `ipt_cost_le`: the cost is `≤ Csum · 2^{Y(p+ε)}`. Covering makes the off-menu term 0. Every
  admissible entry has size `≤ 2^{sM(p+ε)}` per `s` blocks (`IpCovers`), and `s ≥ 1`
  (`pl.Valid`), so its trivial remainder `ipTriv^{t mod s}` is at most the constant
  `max 1 ipTriv ^ s`. `ipTriv` stays opaque.
* `ipt_log_le`: `ipLog^3 ≤ C · 2^{Yε} (L+1)^ε`, because `incSize + Bd + 2 ≤ c·2^{YA}(L+1)`.
* `ppToom_le` (ModPpRate) for the Toom factor.
-/

namespace APSPResearch
namespace Modular

open Classical

/-! ## Parameters -/

theorem ipt_usOf : ∀ us : List (ℕ × ℕ × ℕ), ipUsOf (incUsPars us) = us
  | [] => rfl
  | u :: us => by
    show ipUsOf (u.1 :: u.2.1 :: u.2.2 :: incUsPars us) = u :: us
    rw [ipUsOf, ipt_usOf us]

theorem ipt_pars (s : List IncFactor × ℕ) (t L Bd : ℕ) :
    ipDimsOf (ipParsOf s t L Bd) = incMixDims s.1 s.2 ∧
      ipUsOf ((ipParsOf s t L Bd).drop 10) = incMixUs s.1 s.2 ∧
      (ipParsOf s t L Bd).getD 6 0 = t ∧ (ipParsOf s t L Bd).getD 7 0 = L ∧
      ipLog (ipParsOf s t L Bd) =
        Nat.log 2 (incSize (incMixDims s.1 s.2) t L + Bd + 2) + 1 := by
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  show ipUsOf (incUsPars (incMixUs s.1 s.2)) = _
  exact ipt_usOf _

/-! ## Prices -/

theorem ipt_price_nonneg : ∀ fs : List IncFactor, (∀ f ∈ fs, f.OK) → 0 ≤ incMixPrice fs
  | [], _ => by simp [incMixPrice]
  | f :: fs, h => by
    have ih := ipt_price_nonneg fs fun g hg => h g (List.mem_cons_of_mem _ hg)
    have hf : 0 ≤ f.price := by
      have hok := h f List.mem_cons_self
      cases f with
      | sparse a k => exact mul_nonneg (Nat.cast_nonneg _) (ipPrice_pos a hok.1).le
      | dense l w c k =>
        obtain ⟨hl, hw, hc⟩ := hok
        exact mul_nonneg (Nat.cast_nonneg _) (matrixCurve_pos _ _ _ (by exact_mod_cast hl)
          (by exact_mod_cast hw) (by exact_mod_cast hc)).le
    have e : incMixPrice (f :: fs) = f.price + incMixPrice fs := by simp [incMixPrice]
    rw [e]; linarith

/-! ## Cost -/

theorem ipt_foldr_le (B : ℝ) (hB : 0 ≤ B) :
    ∀ l : List ℕ, (∀ x ∈ l, (x : ℝ) ≤ B) → ((l.foldr max 0 : ℕ) : ℝ) ≤ B
  | [], _ => by simpa using hB
  | a :: l, h => by
    rw [List.foldr_cons, Nat.cast_max]
    exact max_le (h a List.mem_cons_self)
      (ipt_foldr_le B hB l fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem ipt_teff_le (d : ShareDims) (t : ℕ) : ipTeff d t ≤ t := by
  unfold ipTeff; split_ifs <;> omega

/-- The trivial-remainder constant of a plan. -/
noncomputable def iptCsum (pl : IpPlan) : ℕ := (pl.ents.map fun e => max 1 (ipTriv e.d) ^ e.s).sum

theorem ipt_cost_le (pl : IpPlan) (hv : pl.Valid) (s : List IncFactor × ℕ) (ε : ℝ)
    (hpε : 0 ≤ incMixPrice s.1 + ε) (hcov : IpCovers pl s ε) (t : ℕ) :
    (ipCost pl (incMixDims s.1 s.2) (incMixUs s.1 s.2) (ipTeff (incMixDims s.1 s.2) t) : ℝ) ≤
      (iptCsum pl : ℝ) * (2 : ℝ) ^ (((s.2 * t : ℕ) : ℝ) * (incMixPrice s.1 + ε)) := by
  set d := incMixDims s.1 s.2
  set us := incMixUs s.1 s.2
  set te := ipTeff d t
  set B := (iptCsum pl : ℝ) * (2 : ℝ) ^ (((s.2 * t : ℕ) : ℝ) * (incMixPrice s.1 + ε))
  have hB : 0 ≤ B := by positivity
  unfold ipCost
  rw [if_pos hcov.1, Nat.cast_max, Nat.cast_zero]
  refine max_le hB (ipt_foldr_le B hB _ ?_)
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨heS, hdec⟩ := List.mem_filter.1 he
  obtain ⟨hed, hadm⟩ := of_decide_eq_true hdec
  have hsz := hcov.2 e heS hed (hed ▸ hadm)
  have hs1 : 1 ≤ e.s := (hv e heS).1
  have hte : te ≤ t := ipt_teff_le d t
  unfold IpEnt.cost
  push_cast
  have hM0 : (0 : ℝ) ≤ (s.2 : ℝ) * (incMixPrice s.1 + ε) := by positivity
  have h1 : (e.size : ℝ) ^ (te / e.s) ≤ (2 : ℝ) ^ (((s.2 * t : ℕ) : ℝ) * (incMixPrice s.1 + ε)) := by
    calc (e.size : ℝ) ^ (te / e.s)
        ≤ ((2 : ℝ) ^ (((e.s * s.2 : ℕ) : ℝ) * (incMixPrice s.1 + ε))) ^ (te / e.s) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hsz _
      _ = (2 : ℝ) ^ (((te / e.s * e.s : ℕ) : ℝ) * ((s.2 : ℝ) * (incMixPrice s.1 + ε))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
      _ ≤ (2 : ℝ) ^ (((t : ℕ) : ℝ) * ((s.2 : ℝ) * (incMixPrice s.1 + ε))) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          apply mul_le_mul_of_nonneg_right _ hM0
          exact_mod_cast (Nat.div_mul_le_self te e.s).trans hte
      _ = _ := by congr 1; push_cast; ring
  have h2 : ((ipTriv e.d : ℕ) : ℝ) ^ (te % e.s) ≤ (iptCsum pl : ℝ) := by
    have hle : ipTriv e.d ^ (te % e.s) ≤ max 1 (ipTriv e.d) ^ e.s :=
      calc ipTriv e.d ^ (te % e.s) ≤ max 1 (ipTriv e.d) ^ (te % e.s) :=
            Nat.pow_le_pow_left (le_max_right _ _) _
        _ ≤ max 1 (ipTriv e.d) ^ e.s :=
            Nat.pow_le_pow_right (lt_of_lt_of_le one_pos (le_max_left _ _))
              (Nat.mod_lt _ (by omega)).le
    have hsum : max 1 (ipTriv e.d) ^ e.s ≤ iptCsum pl :=
      List.le_sum_of_mem (List.mem_map.2 ⟨e, heS, rfl⟩)
    exact_mod_cast hle.trans hsum
  calc (e.size : ℝ) ^ (te / e.s) * ((ipTriv e.d : ℕ) : ℝ) ^ (te % e.s)
      ≤ (2 : ℝ) ^ (((s.2 * t : ℕ) : ℝ) * (incMixPrice s.1 + ε)) * (iptCsum pl : ℝ) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = B := by ring

/-! ## Logarithm -/

theorem ipt_poly {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : ℝ) (L : ℕ), 0 ≤ Y →
      (Y + Real.log ((L : ℝ) + 1) + 1) ^ 3 ≤ C * (2 : ℝ) ^ (Y * ε) * ((L : ℝ) + 1) ^ ε := by
  set δ := ε / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a := 1 / (δ * Real.log 2)
  set b := 1 / δ
  refine ⟨(a + b + 1) ^ 3, by positivity, ?_⟩
  intro Y L hY
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(L.cast_nonneg : (0 : ℝ) ≤ L)]
  set u := (2 : ℝ) ^ (Y * δ)
  set v := ((L : ℝ) + 1) ^ δ
  have hu : 1 ≤ u := Real.one_le_rpow (by norm_num) (by positivity)
  have hv : 1 ≤ v := Real.one_le_rpow hL1 hδ0.le
  have hYu : Y ≤ a * u := by
    have h := Real.log_le_rpow_div (x := (2 : ℝ) ^ Y) (by positivity) hδ0
    rw [Real.log_rpow (by norm_num), ← Real.rpow_mul (by norm_num)] at h
    have : Y = Y * Real.log 2 / Real.log 2 := by field_simp
    rw [this, div_le_iff₀ hl2]
    calc Y * Real.log 2 ≤ (2 : ℝ) ^ (Y * δ) / δ := h
      _ = a * u * Real.log 2 := by simp only [a, u]; field_simp
  have hyv : Real.log ((L : ℝ) + 1) ≤ b * v := by
    have h := Real.log_le_rpow_div (x := (L : ℝ) + 1) (by positivity) hδ0
    calc Real.log ((L : ℝ) + 1) ≤ ((L : ℝ) + 1) ^ δ / δ := h
      _ = b * v := by simp only [b, v]; field_simp
  have hy0 : 0 ≤ Real.log ((L : ℝ) + 1) := Real.log_nonneg hL1
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hsum : Y + Real.log ((L : ℝ) + 1) + 1 ≤ (a + b + 1) * (u * v) := by
    have huv : 1 ≤ u * v := one_le_mul_of_one_le_of_one_le hu hv
    nlinarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hv) ha,
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hu) hb]
  have h3 : (Y + Real.log ((L : ℝ) + 1) + 1) ^ 3 ≤ ((a + b + 1) * (u * v)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hsum 3
  have eu : u ^ 3 = (2 : ℝ) ^ (Y * ε) := by
    simp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1
    simp only [hδ]; push_cast; ring
  have ev : v ^ 3 = ((L : ℝ) + 1) ^ ε := by
    simp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1
    simp only [hδ]; push_cast; ring
  calc _ ≤ ((a + b + 1) * (u * v)) ^ 3 := h3
    _ = (a + b + 1) ^ 3 * u ^ 3 * v ^ 3 := by ring
    _ = _ := by rw [eu, ev]

theorem ipt_log_le (s : List IncFactor × ℕ) (hfs : ∀ f ∈ s.1, f.OK) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t L Bd : ℕ, Bd ≤ 2 ^ (s.2 * t * κ) →
      ((Nat.log 2 (incSize (incMixDims s.1 s.2) t L + Bd + 2) + 1 : ℕ) : ℝ) ^ 3 ≤
        C * (2 : ℝ) ^ (((s.2 * t : ℕ) : ℝ) * ε) * ((L : ℝ) + 1) ^ ε := by
  set d := incMixDims s.1 s.2
  set p := incMixPrice s.1
  obtain ⟨A, hA⟩ := exists_nat_ge (max (max p κ) 1)
  have hA1 : (1 : ℝ) ≤ A := (le_max_right _ _).trans hA
  have hAp : p ≤ A := (le_max_left _ _).trans ((le_max_left _ _).trans hA)
  have hAκ : (κ : ℝ) ≤ A := (le_max_right _ _).trans ((le_max_left _ _).trans hA)
  have hA0 : (0 : ℝ) < A := by linarith
  set cU : ℕ := d.ACU * d.ABU * d.CU
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c2 : ℝ := Real.log (cU + 7) / Real.log 2 + 1 / Real.log 2 + 1
  have hcU7 : (0 : ℝ) < (cU : ℝ) + 7 := by positivity
  have hc2a : 0 ≤ Real.log (cU + 7) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith [(cU.cast_nonneg : (0 : ℝ) ≤ cU)])) hl2.le
  have hc2 : 1 ≤ c2 := by
    have : 0 ≤ 1 / Real.log 2 := by positivity
    simp only [c2]; linarith
  obtain ⟨C₀, hC₀, hpoly⟩ := ipt_poly (ε := ε / A) (by positivity)
  refine ⟨c2 ^ 3 * C₀, by positivity, ?_⟩
  intro t L Bd hBd
  set Y : ℝ := ((s.2 * t : ℕ) : ℝ)
  have hY : 0 ≤ Y := Nat.cast_nonneg _
  set E : ℝ := (2 : ℝ) ^ (Y * A)
  have hE1 : 1 ≤ E := Real.one_le_rpow (by norm_num) (by positivity)
  have hL0 : (0 : ℝ) ≤ L := L.cast_nonneg
  obtain ⟨hX, hYs, hZ⟩ := ipMixDims_le_done s.1 hfs s.2
  have hleg : ∀ x : ℕ, (x : ℝ) ≤ (2 : ℝ) ^ ((s.2 : ℝ) * p) → ((x ^ t : ℕ) : ℝ) ≤ E := by
    intro x hx
    calc ((x ^ t : ℕ) : ℝ) = (x : ℝ) ^ t := by push_cast; rfl
      _ ≤ ((2 : ℝ) ^ ((s.2 : ℝ) * p)) ^ t := pow_le_pow_left₀ (by positivity) hx t
      _ = (2 : ℝ) ^ (Y * p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1
          simp only [Y]; push_cast; ring
      _ ≤ E := Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hAp hY)
  have hBdE : (Bd : ℝ) ≤ E := by
    have h1 : (Bd : ℝ) ≤ ((2 ^ (s.2 * t * κ) : ℕ) : ℝ) := by exact_mod_cast hBd
    refine h1.trans ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    simp only [Y]; push_cast
    have : (0 : ℝ) ≤ (s.2 : ℝ) * t := by positivity
    nlinarith
  -- the size bound
  have hsize : ((incSize d t L + Bd + 2 : ℕ) : ℝ) ≤ ((cU : ℝ) + 7) * E * ((L : ℝ) + 1) := by
    have e1 : d.AB ^ t * d.AC ^ t * d.ACU ^ t * d.ABU ^ t = ipXs d ^ t := by
      simp only [ipXs, mul_pow]
    have e2 : d.BC ^ t * d.AB ^ t * d.ABU ^ t = ipYs d ^ t := by simp only [ipYs, mul_pow]
    have e3 : d.BC ^ t * d.AC ^ t * d.ACU ^ t * d.CU ^ t = ipZs d ^ t := by
      simp only [ipZs, mul_pow]
    have hX' := hleg _ hX
    have hY' := hleg _ hYs
    have hZ' := hleg _ hZ
    have h2L : ((2 * L - 1 : ℕ) : ℝ) ≤ 2 * L + 1 := by
      have : 2 * L - 1 ≤ 2 * L + 1 := by omega
      exact_mod_cast this
    unfold incSize
    rw [e1, e2, e3]
    push_cast
    have hcU0 : (0 : ℝ) ≤ cU := cU.cast_nonneg
    have hX0 : (0 : ℝ) ≤ ((ipXs d ^ t : ℕ) : ℝ) := Nat.cast_nonneg _
    have hY0 : (0 : ℝ) ≤ ((ipYs d ^ t : ℕ) : ℝ) := Nat.cast_nonneg _
    have hZ0 : (0 : ℝ) ≤ ((ipZs d ^ t : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at hX' hY' hZ' hX0 hY0 hZ0 h2L
    have hcUc : ((d.ACU : ℝ) * d.ABU * d.CU) = cU := by simp only [cU]; push_cast; ring
    rw [hcUc]
    nlinarith [mul_le_mul_of_nonneg_right hX' hL0, mul_le_mul_of_nonneg_right hY' hL0,
      mul_le_mul_of_nonneg_right hZ' (by linarith : (0 : ℝ) ≤ 2 * L + 1),
      mul_le_mul_of_nonneg_left h2L hZ0, mul_nonneg hcU0 hL0, mul_nonneg hcU0 (by linarith : (0:ℝ) ≤ E - 1),
      mul_nonneg (mul_nonneg hcU0 (by linarith : (0:ℝ) ≤ E - 1)) hL0, mul_nonneg (by linarith : (0:ℝ) ≤ E - 1) hL0]
  -- logarithm
  set S : ℕ := incSize d t L + Bd + 2
  have hS0 : (0 : ℝ) < (S : ℝ) := by positivity
  have hlogS : Real.log (S : ℝ) ≤ Real.log ((cU : ℝ) + 7) + Y * A * Real.log 2 +
      Real.log ((L : ℝ) + 1) := by
    calc Real.log (S : ℝ) ≤ Real.log (((cU : ℝ) + 7) * E * ((L : ℝ) + 1)) :=
          Real.log_le_log hS0 hsize
      _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
            (by positivity), Real.log_rpow (by norm_num)]
  have hlg : (((Nat.log 2 S + 1 : ℕ)) : ℝ) ≤ c2 * (Y * A + Real.log ((L : ℝ) + 1) + 1) := by
    have hnl := Real.natLog_le_logb S 2
    rw [Real.logb, Nat.cast_ofNat] at hnl
    push_cast
    have hq : Real.log (S : ℝ) / Real.log 2 ≤ Real.log ((cU : ℝ) + 7) / Real.log 2 + Y * A +
        Real.log ((L : ℝ) + 1) / Real.log 2 := by
      rw [div_le_iff₀ hl2]
      have : (Real.log ((cU : ℝ) + 7) / Real.log 2 + Y * A + Real.log ((L : ℝ) + 1) / Real.log 2) *
          Real.log 2 = Real.log ((cU : ℝ) + 7) + Y * A * Real.log 2 + Real.log ((L : ℝ) + 1) := by
        field_simp
      rw [this]; exact hlogS
    have hy0 : 0 ≤ Real.log ((L : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hYA : 0 ≤ Y * A := by positivity
    have hinv : Real.log ((L : ℝ) + 1) / Real.log 2 ≤ (1 / Real.log 2) * Real.log ((L : ℝ) + 1) := by
      rw [div_eq_inv_mul, one_div]
    have hinv0 : 0 ≤ 1 / Real.log 2 := by positivity
    simp only [c2]
    nlinarith [mul_le_mul_of_nonneg_right (by simp only [c2] at hc2; linarith :
      1 / Real.log 2 ≤ Real.log (cU + 7) / Real.log 2 + 1 / Real.log 2 + 1) hy0,
      mul_le_mul_of_nonneg_right (le_of_eq (rfl : (1 : ℝ) = 1)) hYA,
      mul_nonneg hc2a hYA, mul_nonneg hc2a hy0, mul_nonneg hinv0 hYA]
  have hp := hpoly (Y * A) L (by positivity)
  have hlg0 : (0 : ℝ) ≤ ((Nat.log 2 S + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have e2 : (2 : ℝ) ^ (Y * A * (ε / A)) = (2 : ℝ) ^ (Y * ε) := by
    congr 1; field_simp
  have hLε : ((L : ℝ) + 1) ^ (ε / A) ≤ ((L : ℝ) + 1) ^ ε := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    rw [div_le_iff₀ hA0]; nlinarith
  rw [e2] at hp
  calc (((Nat.log 2 S + 1 : ℕ)) : ℝ) ^ 3 ≤ (c2 * (Y * A + Real.log ((L : ℝ) + 1) + 1)) ^ 3 :=
        pow_le_pow_left₀ hlg0 hlg 3
    _ = c2 ^ 3 * (Y * A + Real.log ((L : ℝ) + 1) + 1) ^ 3 := by ring
    _ ≤ c2 ^ 3 * (C₀ * (2 : ℝ) ^ (Y * ε) * ((L : ℝ) + 1) ^ ε) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine hp.trans ?_
        apply mul_le_mul_of_nonneg_left hLε (by positivity)
    _ = _ := by ring

/-! ## IP-T -/

/-- **IP-T.** -/
theorem ipTime_rate_done : stub_pi% @ipTime_rate.stmt := by
  intro pl K s ε κ hε hv hfs hcov hfine
  have hp := ipt_price_nonneg s.1 hfs
  obtain ⟨C₁, hC₁, hlog⟩ := ipt_log_le s hfs κ hε
  set Bb : ℝ := (pl.conv.b : ℝ) ^ (1 + ε)
  set Cs : ℝ := (iptCsum pl : ℝ)
  refine ⟨K * (C₁ * Cs * Bb + 1), ?_⟩
  intro t L Bd hBd
  obtain ⟨hd, hus, ht, hL, hlg⟩ := ipt_pars s t L Bd
  set Y : ℝ := ((s.2 * t : ℕ) : ℝ)
  have hY : 0 ≤ Y := Nat.cast_nonneg _
  set p := incMixPrice s.1
  have hcost := ipt_cost_le pl hv s ε (by linarith) hcov t
  have hT := ppToom_le pl.conv hε hfine L
  have hLg := hlog t L Bd hBd
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [(L.cast_nonneg : (0 : ℝ) ≤ L)]
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (Y * (p + 2 * ε)) * ((L : ℝ) + 1) ^ (1 + 2 * ε) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
      (Real.one_le_rpow hL1 (by linarith))
  have hprod : ((ipLog (ipParsOf s t L Bd) : ℕ) : ℝ) ^ 3 *
      ((ipCost pl (incMixDims s.1 s.2) (incMixUs s.1 s.2) (ipTeff (incMixDims s.1 s.2) t) : ℝ) *
        (((2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b L : ℕ) : ℝ)) ≤
      C₁ * Cs * Bb * ((2 : ℝ) ^ (Y * (p + 2 * ε)) * ((L : ℝ) + 1) ^ (1 + 2 * ε)) := by
    rw [hlg]
    have e1 : (2 : ℝ) ^ (Y * ε) * (2 : ℝ) ^ (Y * (p + ε)) = (2 : ℝ) ^ (Y * (p + 2 * ε)) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    have e2 : ((L : ℝ) + 1) ^ ε * ((L : ℝ) + 1) ^ (1 + ε) = ((L : ℝ) + 1) ^ (1 + 2 * ε) := by
      rw [← Real.rpow_add (by linarith)]; ring_nf
    calc _ ≤ (C₁ * (2 : ℝ) ^ (Y * ε) * ((L : ℝ) + 1) ^ ε) *
          ((Cs * (2 : ℝ) ^ (Y * (p + ε))) * (Bb * ((L : ℝ) + 1) ^ (1 + ε))) := by
          apply mul_le_mul hLg (mul_le_mul hcost hT (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = C₁ * Cs * Bb * (((2 : ℝ) ^ (Y * ε) * (2 : ℝ) ^ (Y * (p + ε))) *
          (((L : ℝ) + 1) ^ ε * ((L : ℝ) + 1) ^ (1 + ε))) := by ring
      _ = _ := by rw [e1, e2]
  unfold ipTime
  rw [hd, hus, ht, hL]
  push_cast
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  have hcast : (((2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b L : ℕ) : ℝ) =
      ((2 * pl.conv.b - 1 : ℕ) : ℝ) ^ Nat.clog pl.conv.b L := by rw [Nat.cast_pow]
  rw [hcast] at hprod
  calc _ ≤ (K : ℝ) * (C₁ * Cs * Bb * ((2 : ℝ) ^ (Y * (p + 2 * ε)) * ((L : ℝ) + 1) ^ (1 + 2 * ε)) +
          (2 : ℝ) ^ (Y * (p + 2 * ε)) * ((L : ℝ) + 1) ^ (1 + 2 * ε)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        linarith
    _ = _ := by ring

end Modular
end APSPResearch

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
# Shared-Row Ledger Soundness: Logarithms, Entropy, Moments, and Dense/Rectangular Curves

1. `srLn2Lo_le_log_two`, `log_two_le_srLn2Hi`: exact enclosure `srLn2Lo / 2^82 ≤ ln 2 ≤ srLn2Hi / 2^82`.
2. `srLg_sound`: `(srLg v : ℝ) ≤ Real.logb 2 v` for all positive rationals `v`.
3. `srFactor_sound`: `(2 : ℝ) ^ (-(t : ℝ)) ≤ (srFactor t : ℝ)` for all `0 ≤ t`.
4. `srEntropy_sound` & `srEntropy_binom_sound`: binary entropy lower bound and finite binomial
   bound via `ModAcbEnt.modA_binom_entropy_done`.
5. `srChi_sound` & `srChi_unlike_perm_sound`: unlike-permutation Chernoff/tilted moment bound
   and finite Vandermonde cardinality inequality.
6. `srPowTable_sound`, `srCycle_sound`, `srPsi_sound`: prime-cycle generating polynomial and
   moment lower bound via `ModAcbCyc.modA_cycle_runs_done`.
7. `srDense_eq_matrixCurve`, `srRectangular_eq_matrixCurve`: exact identity between `srDense` /
   `srRectangular` and Uznański's `matrixCurve` / `incMixPrice` (`ModIncProd`).
-/

namespace APSPResearch
namespace Modular

open Finset

/-! ## 1. Scale, Ceiling Division, and Exact `ln 2` Enclosure -/

lemma srScale_pos_nat : 0 < srScale := by decide

lemma srScale_pos : (0 : ℝ) < (srScale : ℝ) := by
  exact_mod_cast srScale_pos_nat

lemma srScale_eq_pow : srScale = 2 ^ 82 := by decide

lemma srUp_ge {num den : ℕ} (hden : 0 < den) : (num : ℝ) / (den : ℝ) ≤ (srUp num den : ℝ) := by
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  rw [div_le_iff₀ hdenR]
  have hnat : num ≤ srUp num den * den := by
    unfold srUp
    have hdm := Nat.div_add_mod (num + den - 1) den
    have hlt := Nat.mod_lt (num + den - 1) hden
    rw [mul_comm] at hdm
    omega
  exact_mod_cast hnat


lemma srLnTicksLoop_lower_le (stepLo stepHi : ℕ) (z : ℝ) (hz0 : 0 ≤ z)
    (hstepLo : (stepLo : ℝ) ≤ (srScale : ℝ) * z ^ 2) :
    ∀ (fuel m lo hi lower upper : ℕ),
      (lo : ℝ) ≤ (srScale : ℝ) * z ^ (2 * m + 1) →
      (lower : ℝ) ≤ ∑ k ∈ range m, (srScale : ℝ) * (z ^ (2 * k + 1) / (2 * k + 1)) →
      ((srLnTicksLoop fuel (2 * m + 1) stepLo stepHi lo hi lower upper).1 : ℝ) ≤
        2 * ∑ k ∈ range (m + fuel), (srScale : ℝ) * (z ^ (2 * k + 1) / (2 * k + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m lo hi lower upper _ hlow
    simp only [srLnTicksLoop, add_zero, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  | succ fuel ih =>
    intro m lo hi lower upper hlo hlow
    have hS := srScale_pos
    have he : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
    simp only [srLnTicksLoop, he]
    have hrec := ih (m + 1) (lo * stepLo / srScale) (srUp (hi * stepHi) srScale)
      (lower + lo / (2 * m + 1)) (upper + srUp hi (2 * m + 1))
    rw [show m + 1 + fuel = m + (fuel + 1) by ring] at hrec
    apply hrec
    · calc ((lo * stepLo / srScale : ℕ) : ℝ)
          ≤ ((lo * stepLo : ℕ) : ℝ) / (srScale : ℝ) := Nat.cast_div_le
        _ = (lo : ℝ) * (stepLo : ℝ) / (srScale : ℝ) := by push_cast; ring
        _ ≤ ((srScale : ℝ) * z ^ (2 * m + 1)) * ((srScale : ℝ) * z ^ 2) / (srScale : ℝ) := by
            gcongr
        _ = (srScale : ℝ) * z ^ (2 * (m + 1) + 1) := by field_simp; ring
    · rw [Finset.sum_range_succ]
      push_cast
      have h1 : ((lo / (2 * m + 1) : ℕ) : ℝ) ≤ (lo : ℝ) / (2 * (m : ℝ) + 1) := by
        have := Nat.cast_div_le (α := ℝ) (m := lo) (n := 2 * m + 1)
        simpa using this
      have h2 : (lo : ℝ) / (2 * (m : ℝ) + 1) ≤
          (srScale : ℝ) * (z ^ (2 * m + 1) / (2 * (m : ℝ) + 1)) := by
        rw [← mul_div_assoc]; gcongr
      linarith

lemma srLnTicksLoop_upper_ge (stepLo stepHi : ℕ) (z : ℝ) (_hz0 : 0 ≤ z)
    (hstepHi : (srScale : ℝ) * z ^ 2 ≤ (stepHi : ℝ)) :
    ∀ (fuel m lo hi lower upper : ℕ),
      (srScale : ℝ) * z ^ (2 * m + 1) ≤ (hi : ℝ) →
      ∑ k ∈ range m, (srScale : ℝ) * (z ^ (2 * k + 1) / (2 * k + 1)) ≤ (upper : ℝ) →
      2 * (∑ k ∈ range (m + fuel), (srScale : ℝ) * (z ^ (2 * k + 1) / (2 * k + 1))) + 1 ≤
        ((srLnTicksLoop fuel (2 * m + 1) stepLo stepHi lo hi lower upper).2 : ℝ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m lo hi lower upper _ hup
    simp only [srLnTicksLoop, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  | succ fuel ih =>
    intro m lo hi lower upper hhi hup
    have hS := srScale_pos
    have he : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
    simp only [srLnTicksLoop, he]
    have hrec := ih (m + 1) (lo * stepLo / srScale) (srUp (hi * stepHi) srScale)
      (lower + lo / (2 * m + 1)) (upper + srUp hi (2 * m + 1))
    rw [show m + 1 + fuel = m + (fuel + 1) by ring] at hrec
    apply hrec
    · calc (srScale : ℝ) * z ^ (2 * (m + 1) + 1)
          = ((srScale : ℝ) * z ^ (2 * m + 1)) * ((srScale : ℝ) * z ^ 2) / (srScale : ℝ) := by
            field_simp; ring
        _ ≤ (hi : ℝ) * (stepHi : ℝ) / (srScale : ℝ) := by gcongr
        _ = ((hi * stepHi : ℕ) : ℝ) / (srScale : ℝ) := by push_cast; ring
        _ ≤ (srUp (hi * stepHi) srScale : ℝ) := srUp_ge srScale_pos_nat
    · rw [Finset.sum_range_succ]
      push_cast
      have h1 : (srScale : ℝ) * (z ^ (2 * m + 1) / (2 * (m : ℝ) + 1)) ≤
          (hi : ℝ) / (2 * (m : ℝ) + 1) := by
        rw [← mul_div_assoc]; gcongr
      have h2 : (hi : ℝ) / (2 * (m : ℝ) + 1) ≤ (srUp hi (2 * m + 1) : ℝ) := by
        have := srUp_ge (num := hi) (den := 2 * m + 1) (by omega)
        simpa using this
      linarith

/-- Lower bound for `srLnTicks`: `(srLnTicks p q).1 ≤ srScale * Real.log (p / q)` for `0 < q ≤ p`. -/
theorem srLnTicks_lower_le {p q : ℕ} (hq : 0 < q) (hqp : q ≤ p) :
    ((srLnTicks p q).1 : ℝ) ≤ (srScale : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqpr : (q : ℝ) ≤ p := by exact_mod_cast hqp
  set z : ℝ := ((p : ℝ) - q) / (p + q) with hz
  have hpq_pos : (0 : ℝ) < p + q := by linarith
  have hz0 : 0 ≤ z := div_nonneg (by linarith) hpq_pos.le
  have hz1 : z < 1 := by rw [hz, div_lt_one hpq_pos]; linarith
  have hS := srScale_pos
  set lo0 : ℕ := srScale * (p - q) / (p + q) with hlo0
  have hlo0_le : (lo0 : ℝ) ≤ (srScale : ℝ) * z := by
    have := Nat.cast_div_le (α := ℝ) (m := srScale * (p - q)) (n := p + q)
    rw [hlo0]
    refine this.trans ?_
    rw [Nat.cast_mul, Nat.cast_sub hqp, hz]; push_cast; rw [mul_div_assoc]
  set stepLo : ℕ := lo0 * lo0 / srScale with hstepLo
  have hstepLo_le : (stepLo : ℝ) ≤ (srScale : ℝ) * z ^ 2 := by
    have := Nat.cast_div_le (α := ℝ) (m := lo0 * lo0) (n := srScale)
    rw [hstepLo]
    refine this.trans ?_
    rw [Nat.cast_mul]
    calc (lo0 : ℝ) * lo0 / (srScale : ℝ)
        ≤ ((srScale : ℝ) * z) * ((srScale : ℝ) * z) / (srScale : ℝ) := by gcongr
      _ = (srScale : ℝ) * z ^ 2 := by field_simp
  unfold srLnTicks
  dsimp only
  have hloop := srLnTicksLoop_lower_le stepLo (srUp (srUp (srScale * (p - q)) (p + q) *
    srUp (srScale * (p - q)) (p + q)) srScale) z hz0 hstepLo_le 32 0 lo0
    (srUp (srScale * (p - q)) (p + q)) 0 0 (by simpa using hlo0_le) (by simp)
  simp only [zero_add] at hloop
  have hx : |z| < 1 := by rw [abs_of_nonneg hz0]; exact hz1
  have hs := (Real.hasSum_log_sub_log_of_abs_lt_one hx).mul_left (srScale : ℝ)
  have hsum_le : 2 * ∑ k ∈ range 32, (srScale : ℝ) * (z ^ (2 * k + 1) / (2 * k + 1)) ≤
      (srScale : ℝ) * (Real.log (1 + z) - Real.log (1 - z)) := by
    have := sum_le_hasSum (range 32) (fun i _ => by positivity) hs
    refine le_trans (le_of_eq ?_) this
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hlog : Real.log (1 + z) - Real.log (1 - z) = Real.log ((p : ℝ) / q) := by
    have h1 : 0 < 1 + z := by linarith
    have h2 : 0 < 1 - z := by linarith
    rw [← Real.log_div h1.ne' h2.ne']
    congr 1
    have e1 : 1 + z = 2 * p / (p + q) := by rw [hz]; field_simp; ring
    have e2 : 1 - z = 2 * q / (p + q) := by rw [hz]; field_simp; ring
    rw [e1, e2]; field_simp
  rw [hlog] at hsum_le
  exact hloop.trans hsum_le

/-- Exact lower bound on `ln 2`: `srLn2Lo / srScale ≤ Real.log 2`. -/
theorem srLn2Lo_le_log_two : (srLn2Lo : ℝ) / (srScale : ℝ) ≤ Real.log 2 := by
  rw [div_le_iff₀ srScale_pos, srLn2Lo_eq]
  have h := srLnTicks_lower_le (p := 2) (q := 1) (by omega) (by omega)
  simpa [mul_comm] using h

/-- Exact upper bound on `ln 2`: `Real.log 2 ≤ srLn2Hi / srScale`. -/
theorem log_two_le_srLn2Hi : Real.log 2 ≤ (srLn2Hi : ℝ) / (srScale : ℝ) := by
  rw [le_div_iff₀ srScale_pos, srLn2Hi_eq]
  have hS := srScale_pos
  have hz : |(1 / 3 : ℝ)| < 1 := by norm_num
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one hz
  have hv : Real.log (1 + 1 / 3) - Real.log (1 - 1 / 3) = Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [hv] at hs
  set f : ℕ → ℝ := fun k => 2 * (1 / (2 * (k : ℝ) + 1)) * (1 / 3) ^ (2 * k + 1) with hf
  have hsum := hs.summable.sum_add_tsum_nat_add 32
  rw [hs.tsum_eq] at hsum
  set g : ℕ → ℝ := fun i => (2 * (1 / 65) * (1 / 3) ^ 65) * (1 / 9) ^ i with hg
  have hgs : HasSum g ((2 * (1 / 65) * (1 / 3) ^ 65) * (1 - 1 / 9)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∀ i, f (i + 32) ≤ g i := by
    intro i
    simp only [hf, hg]
    have e : (1 / 3 : ℝ) ^ (2 * (i + 32) + 1) = (1 / 3) ^ 65 * (1 / 9) ^ i := by
      rw [show 2 * (i + 32) + 1 = 65 + 2 * i by ring, pow_add, pow_mul]; norm_num
    rw [e]
    have hden : 1 / (2 * ((i + 32 : ℕ) : ℝ) + 1) ≤ 1 / 65 := by
      apply one_div_le_one_div_of_le (by norm_num)
      push_cast
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      linarith
    have hp : (0 : ℝ) ≤ (1 / 3) ^ 65 * (1 / 9) ^ i := by positivity
    calc 2 * (1 / (2 * ((i + 32 : ℕ) : ℝ) + 1)) * ((1 / 3) ^ 65 * (1 / 9) ^ i)
        ≤ 2 * (1 / 65) * ((1 / 3) ^ 65 * (1 / 9) ^ i) := by gcongr
      _ = _ := by ring
  have htail : ∑' i, f (i + 32) ≤ (2 * (1 / 65) * (1 / 3) ^ 65) * (1 - 1 / 9)⁻¹ := by
    rw [← hgs.tsum_eq]
    exact Summable.tsum_le_tsum hle ((summable_nat_add_iff 32).mpr hs.summable) hgs.summable
  have htail_tick : (srScale : ℝ) * ((2 * (1 / 65) * (1 / 3) ^ 65) * (1 - 1 / 9)⁻¹) ≤ 1 := by
    rw [srScale_eq_pow]; push_cast; norm_num
  have hhi0 : (srScale : ℝ) * (1 / 3 : ℝ) ≤ (srUp (srScale * (2 - 1)) (2 + 1) : ℝ) := by
    have := srUp_ge (num := srScale * (2 - 1)) (den := 2 + 1) (by omega)
    refine le_trans ?_ this
    push_cast; ring_nf; exact le_rfl
  have hstepHi : (srScale : ℝ) * (1 / 3 : ℝ) ^ 2 ≤
      (srUp (srUp (srScale * (2 - 1)) (2 + 1) * srUp (srScale * (2 - 1)) (2 + 1)) srScale : ℝ) := by
    have := srUp_ge (num := srUp (srScale * (2 - 1)) (2 + 1) * srUp (srScale * (2 - 1)) (2 + 1))
      (den := srScale) srScale_pos_nat
    refine le_trans ?_ this
    rw [Nat.cast_mul]
    calc (srScale : ℝ) * (1 / 3 : ℝ) ^ 2
        = ((srScale : ℝ) * (1 / 3)) * ((srScale : ℝ) * (1 / 3)) / (srScale : ℝ) := by field_simp
      _ ≤ (srUp (srScale * (2 - 1)) (2 + 1) : ℝ) *
            (srUp (srScale * (2 - 1)) (2 + 1) : ℝ) / (srScale : ℝ) := by gcongr
  have hloop := srLnTicksLoop_upper_ge
    (srScale * (2 - 1) / (2 + 1) * (srScale * (2 - 1) / (2 + 1)) / srScale)
    (srUp (srUp (srScale * (2 - 1)) (2 + 1) * srUp (srScale * (2 - 1)) (2 + 1)) srScale)
    (1 / 3 : ℝ) (by norm_num) hstepHi 32 0 (srScale * (2 - 1) / (2 + 1))
    (srUp (srScale * (2 - 1)) (2 + 1)) 0 0 (by simpa using hhi0) (by simp)
  simp only [mul_zero, zero_add] at hloop
  have hsum_eq : (srScale : ℝ) * ∑ k ∈ range 32, f k =
      2 * ∑ k ∈ range 32, (srScale : ℝ) * ((1 / 3 : ℝ) ^ (2 * k + 1) / (2 * k + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hf]; field_simp
  have hprod : Real.log 2 * (srScale : ℝ) ≤
      (srScale : ℝ) * ∑ k ∈ range 32, f k + 1 := by
    have hmul : (srScale : ℝ) * Real.log 2 =
        (srScale : ℝ) * ∑ k ∈ range 32, f k + (srScale : ℝ) * ∑' i, f (i + 32) := by
      rw [← hsum, mul_add]
    have hst : (srScale : ℝ) * ∑' i, f (i + 32) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left htail hS.le) htail_tick
    linarith
  unfold srLnTicks
  dsimp only
  calc Real.log 2 * (srScale : ℝ)
      ≤ (srScale : ℝ) * ∑ k ∈ range 32, f k + 1 := hprod
    _ = 2 * ∑ k ∈ range 32, (srScale : ℝ) * ((1 / 3 : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) + 1 := by
        rw [hsum_eq]
    _ ≤ _ := hloop

/-! ## 2. Soundness of `srLg` and `srFactor` -/

lemma srBitLen_pos {n : ℕ} (hn : 0 < n) : srBitLen n = Nat.log2 n + 1 := by
  unfold srBitLen
  have : (n == 0) = false := beq_false_of_ne (by omega)
  simp [this]

/-- Soundness of `srLg`: `(srLg v : ℝ) ≤ Real.logb 2 v` for every positive rational `v`. -/
theorem srLg_sound {v : ℚ} (hv : 0 < v) : (srLg v : ℝ) ≤ Real.logb 2 (v : ℝ) := by
  have hnum : 0 < v.num := Rat.num_pos.mpr hv
  have hu : 0 < v.num.toNat := by omega
  have hq0 : 0 < v.den := v.den_pos
  have hvr : (v : ℝ) = (v.num.toNat : ℝ) / (v.den : ℝ) := by
    have : (v.num.toNat : ℤ) = v.num := by omega
    rw [Rat.cast_def]; congr 1; exact_mod_cast this.symm
  set p0 := v.num.toNat
  set q0 := v.den
  set a := Nat.log2 p0
  set b := Nat.log2 q0
  have hsh : (srBitLen p0 : ℤ) - (srBitLen q0 : ℤ) = (a : ℤ) - (b : ℤ) := by
    rw [srBitLen_pos hu, srBitLen_pos hq0]; push_cast; ring
  have r1 : (2 : ℝ) ^ a ≤ p0 := by exact_mod_cast Nat.log2_self_le (by omega : p0 ≠ 0)
  have r2 : (p0 : ℝ) < 2 ^ (a + 1) := by exact_mod_cast Nat.lt_log2_self (n := p0)
  have r3 : (2 : ℝ) ^ b ≤ q0 := by exact_mod_cast Nat.log2_self_le (by omega : q0 ≠ 0)
  have r4 : (q0 : ℝ) < 2 ^ (b + 1) := by exact_mod_cast Nat.lt_log2_self (n := q0)
  have ha : (0 : ℝ) < 2 ^ a := by positivity
  have hb : (0 : ℝ) < 2 ^ b := by positivity
  have hq0r : (0 : ℝ) < q0 := by exact_mod_cast hq0
  have q1l : 1 ≤ (p0 : ℝ) / 2 ^ a := by rw [le_div_iff₀ ha]; linarith
  have q1u : (p0 : ℝ) / 2 ^ a < 2 := by rw [div_lt_iff₀ ha, pow_succ] at *; linarith
  have q2l : 1 ≤ (q0 : ℝ) / 2 ^ b := by rw [le_div_iff₀ hb]; linarith
  have q2u : (q0 : ℝ) / 2 ^ b < 2 := by rw [div_lt_iff₀ hb, pow_succ] at *; linarith
  set shift0 : ℤ := (a : ℤ) - (b : ℤ)
  set p1 : ℕ := if shift0 < 0 then p0 <<< (-shift0).toNat else p0
  set q1 : ℕ := if shift0 > 0 then q0 <<< shift0.toNat else q0
  have hq1_pos : 0 < q1 := by
    dsimp only [q1]
    split_ifs
    · rw [Nat.shiftLeft_eq]; positivity
    · exact hq0
  have hr_eq : (p1 : ℝ) / (q1 : ℝ) = ((p0 : ℝ) / 2 ^ a) / ((q0 : ℝ) / 2 ^ b) := by
    dsimp only [p1, q1]
    by_cases hneg : shift0 < 0
    · have hnpos : ¬ (shift0 > 0) := by omega
      simp only [hneg, ↓reduceIte, hnpos, Nat.shiftLeft_eq]
      have hbe : b = a + (-shift0).toNat := by omega
      rw [hbe]; push_cast; rw [pow_add]; field_simp
    · by_cases hpos : shift0 > 0
      · simp only [hneg, ↓reduceIte, hpos, Nat.shiftLeft_eq]
        have hae : a = b + shift0.toNat := by omega
        rw [hae]; push_cast; rw [pow_add]; field_simp
      · simp only [hneg, ↓reduceIte, hpos]
        have hab : a = b := by omega
        rw [hab]; field_simp
  have hq2p : 0 < (q0 : ℝ) / 2 ^ b := by linarith
  have hratio_lo : (1 / 2 : ℝ) < (p1 : ℝ) / (q1 : ℝ) := by
    rw [hr_eq, lt_div_iff₀ hq2p]; linarith
  have hratio_hi : (p1 : ℝ) / (q1 : ℝ) < 2 := by
    rw [hr_eq, div_lt_iff₀ hq2p]; linarith
  have he0 : (v : ℝ) = (2 : ℝ) ^ shift0 * ((p1 : ℝ) / (q1 : ℝ)) := by
    rw [hvr, hr_eq, zpow_sub₀ (by norm_num)]; simp only [zpow_natCast]; field_simp
  set shift : ℤ := if p1 < q1 then shift0 - 1 else shift0
  set p2 : ℕ := if p1 < q1 then p1 * 2 else p1
  have hq1r : (0 : ℝ) < q1 := by exact_mod_cast hq1_pos
  have hnorm : q1 ≤ p2 ∧ p2 < 2 * q1 ∧ (v : ℝ) = (2 : ℝ) ^ shift * ((p2 : ℝ) / (q1 : ℝ)) := by
    dsimp only [shift, p2]
    split_ifs with hlt
    · rw [lt_div_iff₀ hq1r] at hratio_lo
      have h1 : (q1 : ℝ) ≤ (p1 : ℝ) * 2 := by linarith
      refine ⟨by exact_mod_cast h1, by omega, ?_⟩
      rw [he0, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; field_simp
    · rw [div_lt_iff₀ hq1r] at hratio_hi
      exact ⟨by omega, by exact_mod_cast hratio_hi, he0⟩
  obtain ⟨hq1p2, _hp2q1, hv_norm⟩ := hnorm
  have hlower_le := srLnTicks_lower_le hq1_pos hq1p2
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2Hi_ge := log_two_le_srLn2Hi
  have hS := srScale_pos
  have hln2Hi_pos : (0 : ℝ) < (srLn2Hi : ℝ) := by
    have : 0 < srLn2Hi := by decide
    exact_mod_cast this
  have hln2_mul : (srScale : ℝ) * Real.log 2 ≤ (srLn2Hi : ℝ) := by
    rwa [le_div_iff₀ hS, mul_comm] at hln2Hi_ge
  have hlog_nn : 0 ≤ Real.log ((p2 : ℝ) / q1) :=
    Real.log_nonneg (by rw [le_div_iff₀ hq1r, one_mul]; exact_mod_cast hq1p2)
  have hp2q1_pos : (0 : ℝ) < (p2 : ℝ) / q1 := div_pos (by exact_mod_cast lt_of_lt_of_le hq1_pos hq1p2) hq1r
  have hlb : Real.logb 2 (v : ℝ) = (shift : ℝ) + Real.log ((p2 : ℝ) / q1) / Real.log 2 := by
    rw [hv_norm, Real.logb, Real.log_mul (by positivity) hp2q1_pos.ne', Real.log_zpow]
    field_simp
  have hsrLg_eq : srLg v = (shift : ℚ) +
      (((srLnTicks p2 q1).1 * srScale / srLn2Hi : ℕ) : ℚ) / (srScale : ℚ) := by
    simp only [srLg, show (srBitLen v.num.toNat : ℤ) - (srBitLen v.den : ℤ) = shift0 from hsh]
    dsimp only [shift, p2, p1, q1]
    split_ifs <;> rfl
  rw [hsrLg_eq, hlb]
  push_cast
  have hdiv1 : ((((srLnTicks p2 q1).1 * srScale / srLn2Hi : ℕ) : ℝ)) / (srScale : ℝ) ≤
      ((srLnTicks p2 q1).1 : ℝ) / (srLn2Hi : ℝ) := by
    have h1 := Nat.cast_div_le (α := ℝ) (m := (srLnTicks p2 q1).1 * srScale) (n := srLn2Hi)
    rw [div_le_div_iff₀ hS hln2Hi_pos]
    have h2 : (((srLnTicks p2 q1).1 * srScale / srLn2Hi : ℕ) : ℝ) * (srLn2Hi : ℝ) ≤
        ((srLnTicks p2 q1).1 * srScale : ℕ) := by
      rwa [le_div_iff₀ hln2Hi_pos] at h1
    push_cast at h2
    linarith
  have hdiv2 : ((srLnTicks p2 q1).1 : ℝ) / (srLn2Hi : ℝ) ≤
      Real.log ((p2 : ℝ) / q1) / Real.log 2 := by
    rw [div_le_div_iff₀ hln2Hi_pos hln2_pos]
    calc ((srLnTicks p2 q1).1 : ℝ) * Real.log 2
        ≤ ((srScale : ℝ) * Real.log ((p2 : ℝ) / q1)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hlower_le hln2_pos.le
      _ = Real.log ((p2 : ℝ) / q1) * ((srScale : ℝ) * Real.log 2) := by ring
      _ ≤ Real.log ((p2 : ℝ) / q1) * (srLn2Hi : ℝ) :=
          mul_le_mul_of_nonneg_left hln2_mul hlog_nn
  linarith

private lemma srFactorLoop_le (x : ℕ) (y : ℝ) (hy : 0 ≤ y) (hx : (x : ℝ) ≤ (srScale : ℝ) * y) :
    ∀ (fuel j term total : ℕ),
      0 < j →
      0 < total →
      (term : ℝ) ≤ (srScale : ℝ) * (y ^ (j - 1) / ((j - 1).factorial : ℝ)) →
      (total : ℝ) ≤ (srScale : ℝ) * ∑ k ∈ range j, y ^ k / (k.factorial : ℝ) →
      (srScale : ℝ) * (srScale : ℝ) / ((srScale : ℝ) * Real.exp y) ≤
        (srFactorLoop fuel j x term total : ℝ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j term total _ htot _ htot_le
    unfold srFactorLoop
    have hS := srScale_pos
    have htotR : (0 : ℝ) < (total : ℝ) := by exact_mod_cast htot
    have hexp_ge : ∑ k ∈ range j, y ^ k / (k.factorial : ℝ) ≤ Real.exp y :=
      Real.sum_le_exp_of_nonneg hy j
    have htot_exp : (total : ℝ) ≤ (srScale : ℝ) * Real.exp y :=
      htot_le.trans (mul_le_mul_of_nonneg_left hexp_ge hS.le)
    calc (srScale : ℝ) * (srScale : ℝ) / ((srScale : ℝ) * Real.exp y)
        ≤ (srScale : ℝ) * (srScale : ℝ) / (total : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) htotR htot_exp
      _ = ((srScale * srScale : ℕ) : ℝ) / (total : ℝ) := by push_cast; ring
      _ ≤ (srUp (srScale * srScale) total : ℝ) := srUp_ge htot
  | succ fuel ih =>
    intro j term total hj htot hterm htot_le
    unfold srFactorLoop
    have hS := srScale_pos
    set term' := (term * x) / (j * srScale)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hterm'_le : (term' : ℝ) ≤ (srScale : ℝ) * (y ^ j / (j.factorial : ℝ)) := by
      have hdiv := Nat.cast_div_le (α := ℝ) (m := term * x) (n := j * srScale)
      refine hdiv.trans ?_
      push_cast
      have hfac : ((j.factorial : ℕ) : ℝ) = (j : ℝ) * (((j - 1).factorial : ℕ) : ℝ) := by
        cases j with
        | zero => omega
        | succ j' => simp [Nat.factorial_succ]
      have hpow : y ^ j = y ^ (j - 1) * y := by
        cases j with
        | zero => omega
        | succ j' => simp [pow_succ]
      calc (term : ℝ) * (x : ℝ) / ((j : ℝ) * (srScale : ℝ))
          ≤ ((srScale : ℝ) * (y ^ (j - 1) / ((j - 1).factorial : ℝ))) *
              ((srScale : ℝ) * y) / ((j : ℝ) * (srScale : ℝ)) := by gcongr
        _ = (srScale : ℝ) * (y ^ j / (j.factorial : ℝ)) := by
            rw [hfac, hpow]; field_simp
    refine ih (j + 1) term' (total + term') (by omega) (Nat.add_pos_left htot _) (by simpa using hterm'_le) ?_
    rw [Finset.sum_range_succ, mul_add]
    push_cast
    linarith

/-- Soundness of `srFactor`: `2 ^ (-t) ≤ srFactor t` for all `0 ≤ t`. -/
theorem srFactor_sound {t : ℚ} (ht : 0 ≤ t) : (2 : ℝ) ^ (-(t : ℝ)) ≤ (srFactor t : ℝ) := by
  have hS := srScale_pos
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htR : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  set y : ℝ := (t : ℝ) * Real.log 2
  have hy : 0 ≤ y := mul_nonneg htR hln2_pos.le
  have hnum_eq : (t.num.toNat : ℝ) = (t : ℝ) * (t.den : ℝ) := by
    have hnn : 0 ≤ t.num := Rat.num_nonneg.mpr ht
    have h1 : (t.num.toNat : ℤ) = t.num := by omega
    have h2 : (t : ℝ) * (t.den : ℝ) = (t.num : ℝ) := by
      have := Rat.mul_den_eq_num t
      exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) this
    rw [h2]; exact_mod_cast h1
  set x : ℕ := (t.num.toNat * srLn2Lo) / t.den
  have hx_le : (x : ℝ) ≤ (srScale : ℝ) * y := by
    have hdiv := Nat.cast_div_le (α := ℝ) (m := t.num.toNat * srLn2Lo) (n := t.den)
    refine hdiv.trans ?_
    have hden_pos : (0 : ℝ) < (t.den : ℝ) := by exact_mod_cast t.den_pos
    have hln2 := srLn2Lo_le_log_two
    rw [div_le_iff₀ hS] at hln2
    rw [Nat.cast_mul, hnum_eq]
    calc (t : ℝ) * (t.den : ℝ) * (srLn2Lo : ℝ) / (t.den : ℝ)
        = (t : ℝ) * (srLn2Lo : ℝ) := by field_simp
      _ ≤ (t : ℝ) * (Real.log 2 * (srScale : ℝ)) := mul_le_mul_of_nonneg_left hln2 htR
      _ = (srScale : ℝ) * y := by simp only [y]; ring
  have hloop := srFactorLoop_le x y hy hx_le 24 1 srScale srScale (by omega) srScale_pos_nat
    (by simp) (by simp)
  unfold srFactor srFactorNum
  push_cast
  have hexp_eq : Real.exp y = (2 : ℝ) ^ (t : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [y, mul_comm]
  have hrpow : (2 : ℝ) ^ (-(t : ℝ)) = 1 / Real.exp y := by
    rw [hexp_eq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [hrpow, le_div_iff₀ hS]
  calc 1 / Real.exp y * (srScale : ℝ)
      = (srScale : ℝ) * (srScale : ℝ) / ((srScale : ℝ) * Real.exp y) := by field_simp
    _ ≤ (srFactorLoop 24 1 x srScale srScale : ℝ) := hloop

/-! ## 3. Entropy (`srEntropy`) and Unlike-Permutation (`srChi`) Soundness -/

/-- Exact real binary entropy `a log₂((a+b)/a) + b log₂((a+b)/b)`. -/
noncomputable def srEntropyR (a b : ℝ) : ℝ :=
  a * Real.logb 2 ((a + b) / a) + b * Real.logb 2 ((a + b) / b)

/-- Soundness of `srEntropy`: `(srEntropy a b : ℝ) ≤ srEntropyR a b` for `0 < a, 0 < b`. -/
theorem srEntropy_sound {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    (srEntropy a b : ℝ) ≤ srEntropyR (a : ℝ) (b : ℝ) := by
  unfold srEntropy srEntropyR
  push_cast
  have h1 := srLg_sound (v := (a + b) / a) (by positivity)
  have h2 := srLg_sound (v := (a + b) / b) (by positivity)
  push_cast at h1 h2
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.le
  have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.le
  nlinarith

lemma srEntropyR_eq_entE (m f : ℕ) (hm : 0 < m) (hf : 0 < f) :
    srEntropyR (m : ℝ) (f : ℝ) = entE m f := by
  unfold srEntropyR entE
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf
  have hmf : (0 : ℝ) < (m : ℝ) + f := by linarith
  rw [Real.logb_div hmf.ne' hmR.ne', Real.logb_div hmf.ne' hfR.ne']
  ring


/-- Witness `z` used internally by `srChi`. -/
def srChiZ (m f t : ℚ) (shared : ℚ := 0) : ℚ :=
  let b := srFactor t
  let u := m + shared
  let r := b * (m - f) + shared
  let disc := r * r + 4 * b * u * f
  let radNat := Nat.sqrt ((srScale * srScale * disc.num.toNat) / disc.den)
  let denom := (radNat : ℚ) / (srScale : ℚ) + r
  let zRaw := (srScale : ℚ) * (2 * f) / denom
  ((zRaw.num.toNat / zRaw.den : ℕ) : ℚ) / (srScale : ℚ)

lemma srLg_one_div_sound {v : ℚ} (hv : 0 < v) :
    (srLg (1 / v) : ℝ) ≤ -Real.logb 2 (v : ℝ) := by
  have h := srLg_sound (v := 1 / v) (by positivity)
  have hcast : ((1 / v : ℚ) : ℝ) = (v : ℝ)⁻¹ := by push_cast; simp
  rw [hcast, Real.logb_inv] at h
  exact h

/-- Soundness of `srChi`: whenever the internal tilt `z = srChiZ m f t shared` is positive,
`srChi m f t shared` is a lower bound on the tilted unlike-permutation exponent with `b = 2^{-t}`. -/
theorem srChi_sound {m f t shared : ℚ} (ht : 0 < t) (hm : 0 < m) (hf : 0 < f)
    (hsh : 0 ≤ shared) (hz : 0 < srChiZ m f t shared) :
    (srChi m f t shared : ℝ) ≤
      srEntropyR ((m + shared : ℚ) : ℝ) (f : ℝ) -
        (m : ℝ) * Real.logb 2 (1 + (2 : ℝ) ^ (-(t : ℝ)) * (srChiZ m f t shared : ℝ)) -
        ((f + shared : ℚ) : ℝ) * Real.logb 2 (1 + (srChiZ m f t shared : ℝ)) +
        (f : ℝ) * Real.logb 2 (srChiZ m f t shared : ℝ) := by
  have htne : (t == 0) = false := beq_false_of_ne ht.ne'
  have hb_ge : (2 : ℝ) ^ (-(t : ℝ)) ≤ (srFactor t : ℝ) := srFactor_sound ht.le
  have hb_pos : (0 : ℚ) < srFactor t := by
    have : (0 : ℝ) < (srFactor t : ℝ) := lt_of_lt_of_le (by positivity) hb_ge
    exact_mod_cast this
  have hu : 0 < m + shared := by linarith
  have hfs : 0 < f + shared := by linarith
  set z := srChiZ m f t shared
  have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have h1 : (srEntropy (m + shared) f : ℝ) ≤ srEntropyR ((m + shared : ℚ) : ℝ) (f : ℝ) :=
    srEntropy_sound hu hf
  have h2 : (srLg (1 / (1 + srFactor t * z)) : ℝ) ≤
      -Real.logb 2 (1 + (2 : ℝ) ^ (-(t : ℝ)) * (z : ℝ)) := by
    have hlg := srLg_one_div_sound (v := 1 + srFactor t * z) (by positivity)
    push_cast at hlg
    have hmono : Real.logb 2 (1 + (2 : ℝ) ^ (-(t : ℝ)) * (z : ℝ)) ≤
        Real.logb 2 (1 + (srFactor t : ℝ) * (z : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
    linarith
  have h3 : (srLg (1 / (1 + z)) : ℝ) ≤ -Real.logb 2 (1 + (z : ℝ)) := by
    have hlg := srLg_one_div_sound (v := 1 + z) (by positivity)
    simpa using hlg
  have h4 : (srLg z : ℝ) ≤ Real.logb 2 (z : ℝ) := srLg_sound hz
  have hchi_eq : srChi m f t shared =
      srEntropy (m + shared) f + m * srLg (1 / (1 + srFactor t * z)) +
        (f + shared) * srLg (1 / (1 + z)) + f * srLg z := by
    unfold srChi
    simp only [htne, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hchi_eq]
  push_cast
  have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.le
  have hfR : (0 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf.le
  have hfsR : (0 : ℝ) ≤ ((f + shared : ℚ) : ℝ) := by exact_mod_cast hfs.le
  push_cast at h1 hfsR ⊢
  nlinarith

/-- Finite Vandermonde Chernoff bound: for any `b ≥ 0`, `z > 0`, and `M, F, S : ℕ`,
`z^F * ∑_{k=0}^F C(M, k) C(F+S, F-k) b^k ≤ (1 + b z)^M (1 + z)^{F+S}`. -/
lemma vandermonde_chernoff_le (M F S : ℕ) {b z : ℝ} (hb : 0 ≤ b) (hz : 0 ≤ z) :
    z ^ F * (∑ k ∈ range (F + 1), (M.choose k : ℝ) * ((F + S).choose (F - k) : ℝ) * b ^ k) ≤
      (1 + b * z) ^ M * (1 + z) ^ (F + S) := by
  have h1 : (1 + b * z) ^ M = ∑ k ∈ range (M + 1), (M.choose k : ℝ) * (b * z) ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h2 : (1 + z) ^ (F + S) = ∑ j ∈ range (F + S + 1), ((F + S).choose j : ℝ) * z ^ j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, Finset.sum_mul_sum, Finset.mul_sum]
  let f : ℕ × ℕ → ℝ := fun p =>
    ((M.choose p.1 : ℝ) * (b * z) ^ p.1) * (((F + S).choose p.2 : ℝ) * z ^ p.2)
  have hsub : (range (F + 1)).filter (fun k => k ≤ M) ⊆ range (F + 1) := Finset.filter_subset _ _
  have hzero : ∑ k ∈ range (F + 1), z ^ F * ((M.choose k : ℝ) * ((F + S).choose (F - k) : ℝ) * b ^ k) =
      ∑ k ∈ (range (F + 1)).filter (fun k => k ≤ M),
        z ^ F * ((M.choose k : ℝ) * ((F + S).choose (F - k) : ℝ) * b ^ k) := by
    symm
    refine Finset.sum_subset hsub fun k _ hnot => ?_
    simp only [mem_filter, not_and, not_le] at hnot
    have hgt : M < k := hnot (by assumption)
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [hzero]
  let emb : ℕ ↪ ℕ × ℕ := ⟨fun k => (k, F - k), fun a b h => (Prod.mk.inj h).1⟩
  have hmap : ((range (F + 1)).filter (fun k => k ≤ M)).map emb ⊆
      range (M + 1) ×ˢ range (F + S + 1) := by
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨k, hk, rfl⟩
    simp only [mem_filter, mem_range] at hk
    simp only [mem_product, mem_range]
    change k < M + 1 ∧ F - k < F + S + 1
    omega
  calc ∑ k ∈ (range (F + 1)).filter (fun k => k ≤ M),
        z ^ F * ((M.choose k : ℝ) * ((F + S).choose (F - k) : ℝ) * b ^ k)
      = ∑ k ∈ (range (F + 1)).filter (fun k => k ≤ M), f (emb k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [mem_filter, mem_range] at hk
        simp only [f, emb, mul_pow]
        have hF : k + (F - k) = F := by omega
        calc z ^ F * ((M.choose k : ℝ) * ((F + S).choose (F - k) : ℝ) * b ^ k)
            = (M.choose k : ℝ) * ((F + S).choose (F - k) : ℝ) * b ^ k * z ^ (k + (F - k)) := by
              rw [hF]; ring
          _ = (M.choose k : ℝ) * (b ^ k * z ^ k) * (((F + S).choose (F - k) : ℝ) * z ^ (F - k)) := by
              rw [pow_add]; ring
    _ = ∑ p ∈ ((range (F + 1)).filter (fun k => k ≤ M)).map emb, f p :=
        (Finset.sum_map _ emb f).symm
    _ ≤ ∑ p ∈ range (M + 1) ×ˢ range (F + S + 1), f p :=
        Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ => by dsimp only [f]; positivity
    _ = ∑ k ∈ range (M + 1), ∑ j ∈ range (F + S + 1),
          (M.choose k : ℝ) * (b * z) ^ k * (((F + S).choose j : ℝ) * z ^ j) := by
        rw [Finset.sum_product]


/-! ## 4. Dense (`srDense`) and Rectangular (`srRectangular`) Matrix-Multiplication Soundness -/

/-- Exact identity between `l + c + srDense l w c` and `rectangularCurve l c w`. -/
lemma srDense_eq_rectangularCurve (l w c : ℚ) :
    ((l + c + srDense l w c : ℚ) : ℝ) = rectangularCurve (l : ℝ) (c : ℝ) (w : ℝ) := by
  unfold srDense rectangularCurve
  push_cast
  congr 1
  have hmax : max (0 : ℝ) ((w : ℝ) * ((l : ℝ) + (c : ℝ)) - (l : ℝ) * (c : ℝ)) =
      max (0 : ℝ) (((l : ℝ) + (c : ℝ)) * (w : ℝ) - (l : ℝ) * (c : ℝ)) := by
    congr 1; ring
  rw [hmax, sq]
  ring

/-- Soundness of `srDense`: when `srDenseValid l w c = true` (`0 < w ≤ min l c`),
`l + c + srDense l w c` equals Uznański's `matrixCurve l w c` and `incMixPrice [.dense l w c 1]`. -/
theorem srDense_eq_matrixCurve {l w c : ℚ} (hv : srDenseValid l w c = true) :
    ((l + c + srDense l w c : ℚ) : ℝ) = matrixCurve (l : ℝ) (w : ℝ) (c : ℝ) ∧
    incMixPrice [.dense l w c 1] = ((l + c + srDense l w c : ℚ) : ℝ) := by
  simp only [srDenseValid, Bool.and_eq_true, decide_eq_true_eq, le_min_iff] at hv
  obtain ⟨_hw, hwl, hwc⟩ := hv
  have hwlR : (w : ℝ) ≤ (l : ℝ) := by exact_mod_cast hwl
  have hwcR : (w : ℝ) ≤ (c : ℝ) := by exact_mod_cast hwc
  have hm : matrixCurve (l : ℝ) (w : ℝ) (c : ℝ) = rectangularCurve (l : ℝ) (c : ℝ) (w : ℝ) := by
    unfold matrixCurve
    simp only [hwlR, hwcR, and_self, ↓reduceIte, rectangularCurve_comm]
  have h1 : ((l + c + srDense l w c : ℚ) : ℝ) = matrixCurve (l : ℝ) (w : ℝ) (c : ℝ) := by
    rw [hm, srDense_eq_rectangularCurve]
  refine ⟨h1, ?_⟩
  simp [incMixPrice, IncFactor.price, h1]

/-- Soundness of `srRectangular`: for any positive shape `(r, i, j)`,
`srRectangular r i j` equals Uznański's `matrixCurve r i j` and `incMixPrice [.dense r i j 1]`. -/
theorem srRectangular_eq_matrixCurve (r i j : ℚ) :
    ((srRectangular r i j : ℚ) : ℝ) = matrixCurve (r : ℝ) (i : ℝ) (j : ℝ) ∧
    incMixPrice [.dense r i j 1] = ((srRectangular r i j : ℚ) : ℝ) := by
  have h1 : ((srRectangular r i j : ℚ) : ℝ) = matrixCurve (r : ℝ) (i : ℝ) (j : ℝ) := by
    unfold srRectangular matrixCurve
    by_cases hri : r ≤ i
    · have hriR : (r : ℝ) ≤ (i : ℝ) := by exact_mod_cast hri
      simp only [hri, ↓reduceIte]
      by_cases hjr : j ≤ r
      · have hjrR : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hjr
        have hjiR : (j : ℝ) ≤ (i : ℝ) := hjrR.trans hriR
        simp only [hjr, ↓reduceIte]
        rw [srDense_eq_rectangularCurve]
        split_ifs with h1 h2
        · have heq : (i : ℝ) = (j : ℝ) := le_antisymm h1.2 hjiR
          have heq2 : (r : ℝ) = (j : ℝ) := le_antisymm (hriR.trans (heq ▸ le_rfl)) hjrR
          rw [heq, heq2]
        · have heq : (r : ℝ) = (j : ℝ) := le_antisymm h2 hjrR
          rw [heq, rectangularCurve_comm]
        · rw [rectangularCurve_comm]
      · have hrjR : (r : ℝ) < (j : ℝ) := by exact_mod_cast (not_le.mp hjr)
        simp only [hjr, ↓reduceIte]
        by_cases hji : j ≤ i
        · have hjiR : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
          simp only [hji, ↓reduceIte]
          rw [srDense_eq_rectangularCurve]
          split_ifs with h1 h2
          · have heq : (i : ℝ) = (r : ℝ) := le_antisymm h1.1 hriR
            have heq2 : (j : ℝ) = (r : ℝ) := le_antisymm (hjiR.trans heq.le) hrjR.le
            rw [heq, heq2]
          · rw [rectangularCurve_comm]
          · exact absurd hrjR.le h2
        · have hijR : (i : ℝ) < (j : ℝ) := by exact_mod_cast (not_le.mp hji)
          simp only [hji, ↓reduceIte]
          rw [srDense_eq_rectangularCurve]
          split_ifs with h1 h2
          · have heq : (i : ℝ) = (r : ℝ) := le_antisymm h1.1 hriR
            rw [heq, rectangularCurve_comm]
          · rfl
          · exact absurd hrjR.le h2
    · have hir : i < r := not_le.mp hri
      have hirR : (i : ℝ) < (r : ℝ) := by exact_mod_cast hir
      simp only [hri, ↓reduceIte]
      by_cases hji : j ≤ i
      · have hjiR : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
        have hjrR : (j : ℝ) ≤ (r : ℝ) := hjiR.trans hirR.le
        simp only [hji, ↓reduceIte]
        rw [srDense_eq_rectangularCurve]
        split_ifs with h1 h2
        · have heq : (i : ℝ) = (j : ℝ) := le_antisymm h1.2 hjiR
          rw [heq, rectangularCurve_comm]
        · linarith
        · rfl
      · have hijR : (i : ℝ) < (j : ℝ) := by exact_mod_cast (not_le.mp hji)
        simp only [hji, ↓reduceIte]
        by_cases hjr : j ≤ r
        · simp only [hjr, ↓reduceIte]
          rw [srDense_eq_rectangularCurve]
          simp only [hirR.le, hijR.le, and_self, ↓reduceIte, rectangularCurve_comm]
        · simp only [hjr, ↓reduceIte]
          rw [srDense_eq_rectangularCurve]
          simp only [hirR.le, hijR.le, and_self, ↓reduceIte]
  refine ⟨h1, ?_⟩
  simp [incMixPrice, IncFactor.price, h1]

end Modular
end APSPResearch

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
# Shared-Row Ledger Soundness: Prime-Cycle Generating Polynomial (`srCycle`, `srPsi`)

1. `srPowTable_sound`: entry `k ≤ q` of `srPowTable q (srFactorNum t)` bounds `(2^{-t})^k`.
2. `srCycle_sound`: evaluating `srCycle t q` at `z ≥ 0` upper-bounds the exact prime-cycle
   generating polynomial `srCyclePolyR q t z`.
3. `srPsi_sound`: `srPsi m f t q z` lower-bounds the prime-cycle moment rate
   `srEntropyR m f + f log₂ z - ((m + f) / q) log₂(srCyclePolyR q t z)`.
-/

namespace APSPResearch
namespace Modular

open Finset

private lemma srPowTable_go_spec (bNum : ℕ) (b : ℝ) (hb0 : 0 ≤ b)
    (hb : b ≤ (bNum : ℝ) / (srScale : ℝ)) :
    ∀ (rem cur : ℕ) (acc : List ℕ),
      (∀ i < acc.length, b ^ (acc.length - 1 - i) ≤ (acc.getD i srScale : ℝ) / (srScale : ℝ)) →
      b ^ acc.length ≤ (cur : ℝ) / (srScale : ℝ) →
      let res := srPowTable.go bNum rem cur acc
      res.length = acc.length + rem ∧
      ∀ k < res.length, b ^ k ≤ (res.getD k srScale : ℝ) / (srScale : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro cur acc hacc _
    simp only [srPowTable.go, List.length_reverse, add_zero, true_and]
    intro k hk
    have hget : acc.reverse.getD k srScale = acc.getD (acc.length - 1 - k) srScale := by
      rw [List.getD_eq_getElem _ _ (by simpa using hk),
        List.getD_eq_getElem _ _ (by omega), List.getElem_reverse]
    rw [hget]
    have hidx : acc.length - 1 - (acc.length - 1 - k) = k := by omega
    simpa [hidx] using hacc (acc.length - 1 - k) (by omega)
  | succ rem ih =>
    intro cur acc hacc hcur
    simp only [srPowTable.go]
    have hnext : b ^ (acc.length + 1) ≤ (srUp (cur * bNum) srScale : ℝ) / (srScale : ℝ) := by
      have hS := srScale_pos
      have hup := srUp_ge (num := cur * bNum) (den := srScale) srScale_pos_nat
      rw [pow_succ]
      calc b ^ acc.length * b
          ≤ ((cur : ℝ) / (srScale : ℝ)) * ((bNum : ℝ) / (srScale : ℝ)) :=
            mul_le_mul hcur hb hb0 (by positivity)
        _ = (((cur * bNum : ℕ) : ℝ) / (srScale : ℝ)) / (srScale : ℝ) := by push_cast; ring
        _ ≤ (srUp (cur * bNum) srScale : ℝ) / (srScale : ℝ) :=
            div_le_div_of_nonneg_right hup hS.le
    have hcons : ∀ i < (cur :: acc).length,
        b ^ ((cur :: acc).length - 1 - i) ≤ ((cur :: acc).getD i srScale : ℝ) / (srScale : ℝ) := by
      intro i hi
      cases i with
      | zero => simpa using hcur
      | succ i' =>
        simp only [List.length_cons, Nat.add_sub_cancel, List.getD_cons_succ]
        have : acc.length - (i' + 1) = acc.length - 1 - i' := by omega
        rw [this]
        exact hacc i' (by simpa using hi)
    have hres := ih (srUp (cur * bNum) srScale) (cur :: acc) hcons (by simpa using hnext)
    simpa [List.length_cons, add_assoc, add_comm 1 rem] using hres

/-- Soundness of `srPowTable`: entry `k ≤ q` bounds `(2^{-t})^k` from above. -/
theorem srPowTable_sound (q : ℕ) {t : ℚ} (ht : 0 ≤ t) {k : ℕ} (hk : k ≤ q) :
    ((2 : ℝ) ^ (-(t : ℝ))) ^ k ≤
      ((srPowTable q (srFactorNum t)).getD k srScale : ℝ) / (srScale : ℝ) := by
  have hb := srFactor_sound ht
  unfold srFactor at hb
  push_cast at hb
  have hgo := srPowTable_go_spec (srFactorNum t) ((2 : ℝ) ^ (-(t : ℝ))) (by positivity) hb
    (q + 1) srScale [] (by simp) (by simp [srScale_pos.ne'])
  unfold srPowTable
  exact hgo.2 k (by omega)











end Modular
end APSPResearch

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
# Prime-17 Affine Mask-Section `TransporterAction`, Bit-Exchange & Orbit Bounds (`ModSrPrime17ActionSub`)

1. **Prime-17 Site Affine Group & Bit-Exchange (`SrAff17`, `srAff17Apply`, `srAff17ActWord`,
   `srSiteExch`)**:
   - `SrAff17 := (ZMod 17)ˣ × ZMod 17` acting on `ZMod 17` by `j ↦ a * j + b`, and pure cyclic
     shift `b ∈ ZMod 17` acting by `j ↦ j + b`.
   - Exact finite average bounds `srThetaNums_17_joint_bound` (over `b ∈ ZMod 17`) and
     `srThetaNums_17_sep_bound` (over `(a, b) ∈ SrAff17`) against `srThetaNums 17`.
2. **Multi-Site Prime-17 Mask-Section `TransporterAction` (`srPrime17Action`)**:
   - Works for any finite additive groups `X, K` with linear shift projections
     `PF : X →+ (Fin mF → ZMod 17)`, `PFO : X →+ (Fin mO → ZMod 17)`,
     `PO : K →+ (Fin mO → ZMod 17)` (instantiated concretely on `SrShiftVec17 L := Fin L → ZMod 17`).
   - Gives `canonA, canonX, canonB, canonK` and `srPrime17_exact_partition` immediately from
     `ModSrCoreMath.isForeignPair_iff_existsUnique_accepts`.
3.
   - `srShift17_fix_card`: for every nonzero `b : ZMod 17`, `|Fix(b)| = 2` (only all-0 and all-1).
   - `srShift17_avg_fix_frac`: exact average fixed fraction `(1 + 16 * 2^(-16)) / 17` bounded by
     `2 ^ (-17 * srFreeRate 17)`.
   - `srBurnside_orbit_count` & `srOrbit_card_le_two_div`: `|orbits| = D * (1 + b_G) / |G|`,
     so `b_G < 1 → |orbits| ≤ 2 * D / |G|` and faithfulness (no nonzero global kernel element).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## 1. Prime-17 Site Affine Group, Word Action & Bit-Exchange -/

/-- Prime-17 fact instance so `ZMod 17` is a field and `(ZMod 17)ˣ` has cardinality `16`. -/
instance instFactPrime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The affine group `Aff(F₁₇) = (ZMod 17)ˣ × ZMod 17` of order `16 * 17 = 272`. -/
abbrev SrAff17 : Type := (ZMod 17)ˣ × ZMod 17

/-- A single prime-17 site word `ZMod 17 → Bool`. -/
abbrev SrWord17 : Type := ZMod 17 → Bool

/-- Affine coordinate map `j ↦ a * j + b` on `ZMod 17`. -/
def srAff17Apply (g : SrAff17) (j : ZMod 17) : ZMod 17 :=
  (g.1 : ZMod 17) * j + g.2

/-- Pure cyclic shift `j ↦ j + b` as an element `(1, b) ∈ SrAff17`. -/
def srShift17Aff (b : ZMod 17) : SrAff17 := (1, b)

lemma srAff17Apply_shift (b j : ZMod 17) : srAff17Apply (srShift17Aff b) j = j + b := by
  simp [srAff17Apply, srShift17Aff]

private lemma zmod17_unit_inv_mul (u : (ZMod 17)ˣ) (x : ZMod 17) :
    ((u⁻¹ : (ZMod 17)ˣ) : ZMod 17) * ((u : ZMod 17) * x) = x := by
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]



/-- Left action of `g ∈ SrAff17` on a site word `w : ZMod 17 → Bool` by coordinate permutation:
`(srAff17ActWord g w) (srAff17Apply g j) = w j`. -/
def srAff17ActWord (g : SrAff17) (w : SrWord17) : SrWord17 :=
  fun j => w (((g.1⁻¹ : (ZMod 17)ˣ) : ZMod 17) * (j - g.2))

/-- Pure cyclic shift action of `b : ZMod 17` on `w : SrWord17`: `(b · w)(j) = w(j - b)`. -/
def srShift17ActWord (b : ZMod 17) (w : SrWord17) : SrWord17 :=
  fun j => w (j - b)


lemma srAff17ActWord_apply (g : SrAff17) (w : SrWord17) (j : ZMod 17) :
    srAff17ActWord g w (srAff17Apply g j) = w j := by
  unfold srAff17ActWord srAff17Apply
  rw [add_sub_cancel_right, zmod17_unit_inv_mul]

lemma srShift17ActWord_zero (w : SrWord17) : srShift17ActWord 0 w = w := by
  funext j; simp [srShift17ActWord]

lemma srShift17ActWord_add (b₁ b₂ : ZMod 17) (w : SrWord17) :
    srShift17ActWord (b₁ + b₂) w = srShift17ActWord b₁ (srShift17ActWord b₂ w) := by
  funext j; simp [srShift17ActWord, sub_sub]




/-- Finite subset of `ZMod 17` represented by a 17-bit integer mask `mask : ℕ`. -/
def srMaskSet17 (mask : ℕ) : Finset (ZMod 17) :=
  Finset.univ.filter fun j : ZMod 17 => mask.testBit j.val

/-- Site bit-exchange `|g(S) \ T|` for 17-bit masks `maskS`, `maskT` and `g ∈ SrAff17`. -/
def srSiteExch (maskS maskT : ℕ) (g : SrAff17) : ℕ :=
  ((srMaskSet17 maskS).image (srAff17Apply g) \ srMaskSet17 maskT).card

lemma srSiteExch_le_17 (maskS maskT : ℕ) (g : SrAff17) :
    srSiteExch maskS maskT g ≤ 17 := by
  unfold srSiteExch
  calc ((srMaskSet17 maskS).image (srAff17Apply g) \ srMaskSet17 maskT).card
      ≤ (Finset.univ : Finset (ZMod 17)).card := Finset.card_le_univ _
    _ = 17 := ZMod.card 17

/-! ### Bit-Level Equivalence with `srPopCount32`, `srScaleMask`, and `srThetaNums 17` -/

private def srPopByte (b : ℕ) : ℕ :=
  let b1 := b - ((b >>> 1) &&& 0x55)
  let b2 := (b1 &&& 0x33) + ((b1 >>> 2) &&& 0x33)
  (b2 + (b2 >>> 4)) &&& 0x0f

private lemma srPopByte_eq_card :
    ∀ b : Fin 256,
      srPopByte b.val = (Finset.univ.filter fun i : Fin 8 => b.val.testBit i.val).card := by
  decide +kernel

private lemma srPopByte_le_8 (b : Fin 256) : srPopByte b.val ≤ 8 := by
  rw [srPopByte_eq_card]
  exact (Finset.card_le_univ _).trans (by simp)

private lemma testBit_add_mul_256 {a b : ℕ} (ha : a < 256) (i : ℕ) :
    (a + 256 * b).testBit i = if i < 8 then a.testBit i else b.testBit (i - 8) := by
  rcases lt_or_ge i 8 with hi | hi
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i ∣ 256 := by
      rw [show (256 : ℕ) = 2 ^ 8 by decide]; exact Nat.pow_dvd_pow 2 (by omega)
    rcases hpow with ⟨q, hq⟩
    have h2q : 2 ∣ q := by
      have h1 : 2 ^ (i + 1) ∣ 2 ^ 8 := Nat.pow_dvd_pow 2 (by omega)
      rw [show (2 ^ 8 : ℕ) = 256 by decide, hq, pow_succ] at h1
      exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ i)).mp h1
    rcases h2q with ⟨r, rfl⟩
    have heq : a + 256 * b = a + (2 * r * b) * 2 ^ i := by rw [hq]; ring
    rw [heq, Nat.add_mul_div_right _ _ (by positivity)]
    have hmod : (a / 2 ^ i + 2 * r * b) % 2 = (a / 2 ^ i) % 2 := by
      rw [show 2 * r * b = (r * b) * 2 by ring, Nat.add_mul_mod_self_right]
    simp [hmod]
  · simp only [not_lt.mpr hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hp : 2 ^ i = 256 * 2 ^ (i - 8) := by
      rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add, Nat.add_sub_of_le hi]
    have hdiv : (a + 256 * b) / 2 ^ i = b / 2 ^ (i - 8) := by
      rw [hp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega : 0 < 256),
        Nat.div_eq_of_lt ha, zero_add]
    rw [hdiv]

private lemma testBit_add_bytes {a b c : ℕ} (ha : a < 256) (hb : b < 256) (i : ℕ) :
    (a + 256 * b + 65536 * c).testBit i =
      if i < 8 then a.testBit i
      else if i < 16 then b.testBit (i - 8)
      else c.testBit (i - 16) := by
  have heq : a + 256 * b + 65536 * c = a + 256 * (b + 256 * c) := by ring
  rw [heq, testBit_add_mul_256 ha]
  split_ifs with h1 h2
  · rfl
  · rw [testBit_add_mul_256 hb]; simp [show i - 8 < 8 by omega]
  · rw [testBit_add_mul_256 hb]; simp [show ¬(i - 8 < 8) by omega, show i - 8 - 8 = i - 16 by omega]

private lemma add_bytes_land {a b c m0 m1 m2 : ℕ} (ha : a < 256) (hb : b < 256)
    (hm0 : m0 < 256) (hm1 : m1 < 256) :
    (a + 256 * b + 65536 * c) &&& (m0 + 256 * m1 + 65536 * m2) =
      (a &&& m0) + 256 * (b &&& m1) + 65536 * (c &&& m2) := by
  have ha' : a &&& m0 < 256 := lt_of_le_of_lt Nat.and_le_left ha
  have hb' : b &&& m1 < 256 := lt_of_le_of_lt Nat.and_le_left hb
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, testBit_add_bytes ha hb, testBit_add_bytes hm0 hm1,
    testBit_add_bytes ha' hb']
  split_ifs <;> simp [Nat.testBit_and]

private lemma add_bytes_shift_land {a b c k m m2 : ℕ}
    (ha : a < 256) (hb : b < 256) (hc : c < 2) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (hm : m < 2 ^ (8 - k)) :
    ((a + 256 * b + 65536 * c) >>> k) &&& (m + 256 * m + 65536 * m2) =
      ((a >>> k) &&& m) + 256 * ((b >>> k) &&& m) := by
  have hm256 : m < 256 := lt_of_lt_of_le hm (by
    rw [show (256 : ℕ) = 2 ^ 8 by decide]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have ha' : (a >>> k) &&& m < 256 := lt_of_le_of_lt Nat.and_le_right hm256
  have hb' : (b >>> k) &&& m < 256 := lt_of_le_of_lt Nat.and_le_right hm256
  have hzero_m : ∀ j, 8 - k ≤ j → m.testBit j = false := fun j hj =>
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hj))
  apply Nat.eq_of_testBit_eq; intro i
  have hrhs : (((a >>> k) &&& m) + 256 * ((b >>> k) &&& m)).testBit i =
      if i < 8 then ((a >>> k) &&& m).testBit i else if i < 16 then ((b >>> k) &&& m).testBit (i - 8) else false := by
    simpa using testBit_add_bytes ha' hb' (c := 0) i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_add_bytes ha hb, testBit_add_bytes hm256 hm256, hrhs]
  rcases lt_or_ge i 8 with hi8 | hi8
  · simp only [hi8, ↓reduceIte, Nat.testBit_and, Nat.testBit_shiftRight]
    rcases lt_or_ge i (8 - k) with hik | hik
    · simp [show k + i < 8 by omega]
    · simp [hzero_m i hik]
  · rcases lt_or_ge i 16 with hi16 | hi16
    · simp only [not_lt.mpr hi8, hi16, ↓reduceIte, Nat.testBit_and, Nat.testBit_shiftRight]
      rcases lt_or_ge (i - 8) (8 - k) with hik | hik
      · simp [show ¬(k + i < 8) by omega, show k + i < 16 by omega, show k + i - 8 = k + (i - 8) by omega]
      · simp [hzero_m (i - 8) hik]
    · simp only [not_lt.mpr hi8, not_lt.mpr hi16, ↓reduceIte, show ¬(k + i < 8) by omega,
        show ¬(k + i < 16) by omega]
      have hc0 : c.testBit (k + i - 16) = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hc (by
          have h1 : 2 ^ 1 ≤ 2 ^ (k + i - 16) := Nat.pow_le_pow_right (by norm_num) (by omega)
          simpa using h1))
      simp [hc0]

private lemma srPopCount32_eq_bytes (b0 b1 : Fin 256) (b2 : Fin 2) :
    srPopCount32 (b0.val + 256 * b1.val + 65536 * b2.val) =
      srPopByte b0.val + srPopByte b1.val + b2.val := by
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt
  set x := b0.val + 256 * b1.val + 65536 * b2.val
  have hs1 : (x >>> 1) &&& 0x55555555 =
      ((b0.val >>> 1) &&& 0x55) + 256 * ((b1.val >>> 1) &&& 0x55) := by
    rw [show (0x55555555 : ℕ) = 0x55 + 256 * 0x55 + 65536 * 0x5555 by decide]
    exact add_bytes_shift_land hb0 hb1 hb2 (by omega) (by omega) (by decide)
  set p1_0 := b0.val - ((b0.val >>> 1) &&& 0x55)
  set p1_1 := b1.val - ((b1.val >>> 1) &&& 0x55)
  have hp1_0_lt : p1_0 < 256 := lt_of_le_of_lt (Nat.sub_le _ _) hb0
  have hp1_1_lt : p1_1 < 256 := lt_of_le_of_lt (Nat.sub_le _ _) hb1
  have hsub0 : (b0.val >>> 1) &&& 0x55 ≤ b0.val :=
    le_trans Nat.and_le_left (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _)
  have hsub1 : (b1.val >>> 1) &&& 0x55 ≤ b1.val :=
    le_trans Nat.and_le_left (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _)
  have hx1 : x - ((x >>> 1) &&& 0x55555555) = p1_0 + 256 * p1_1 + 65536 * b2.val := by
    rw [hs1]; dsimp only [x, p1_0, p1_1]; omega
  set x1 := p1_0 + 256 * p1_1 + 65536 * b2.val
  have hx2a : x1 &&& 0x33333333 = (p1_0 &&& 0x33) + 256 * (p1_1 &&& 0x33) + 65536 * b2.val := by
    rw [show (0x33333333 : ℕ) = 0x33 + 256 * 0x33 + 65536 * 0x3333 by decide,
      add_bytes_land hp1_0_lt hp1_1_lt (by decide) (by decide)]
    have hb2m : b2.val &&& 0x3333 = b2.val := by
      have : b2.val = 0 ∨ b2.val = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [hb2m]
  have hx2b : (x1 >>> 2) &&& 0x33333333 =
      ((p1_0 >>> 2) &&& 0x33) + 256 * ((p1_1 >>> 2) &&& 0x33) := by
    rw [show (0x33333333 : ℕ) = 0x33 + 256 * 0x33 + 65536 * 0x3333 by decide]
    exact add_bytes_shift_land hp1_0_lt hp1_1_lt hb2 (by omega) (by omega) (by decide)
  set p2_0 := (p1_0 &&& 0x33) + ((p1_0 >>> 2) &&& 0x33)
  set p2_1 := (p1_1 &&& 0x33) + ((p1_1 >>> 2) &&& 0x33)
  have hx2 : (x1 &&& 0x33333333) + ((x1 >>> 2) &&& 0x33333333) =
      p2_0 + 256 * p2_1 + 65536 * b2.val := by
    rw [hx2a, hx2b]; dsimp only [p2_0, p2_1]; ring
  set x2 := p2_0 + 256 * p2_1 + 65536 * b2.val
  have hp2_bnd : ∀ b : Fin 256,
      let q1 := b.val - ((b.val >>> 1) &&& 0x55)
      let q2 := (q1 &&& 0x33) + ((q1 >>> 2) &&& 0x33)
      q2 + (q2 >>> 4) < 128 ∧ q2 % 16 ≤ 4 := by decide +kernel
  have hq0 : p2_0 + (p2_0 >>> 4) < 128 ∧ p2_0 % 16 ≤ 4 := hp2_bnd b0
  have hq1 : p2_1 + (p2_1 >>> 4) < 128 ∧ p2_1 % 16 ≤ 4 := hp2_bnd b1
  rw [Nat.shiftRight_eq_div_pow] at hq0 hq1
  have hx3 : (x2 + (x2 >>> 4)) &&& 0x0f0f0f0f =
      srPopByte b0.val + 256 * srPopByte b1.val + 65536 * b2.val := by
    have hshift4 : x2 >>> 4 = (p2_0 >>> 4) + (p2_1 % 16) * 16 +
        256 * ((p2_1 >>> 4) + (b2.val % 16) * 16) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      dsimp only [x2]; omega
    have hsum : x2 + (x2 >>> 4) =
        ((p2_0 + (p2_0 >>> 4)) % 16 + 16 * ((p2_0 + (p2_0 >>> 4)) / 16 + p2_1 % 16)) +
        256 * ((p2_1 + (p2_1 >>> 4)) % 16 + 16 * ((p2_1 + (p2_1 >>> 4)) / 16 + b2.val % 16)) +
        65536 * b2.val := by
      rw [hshift4]; dsimp only [x2]; omega
    have hc0 : (p2_0 + (p2_0 >>> 4)) % 16 + 16 * ((p2_0 + (p2_0 >>> 4)) / 16 + p2_1 % 16) < 256 := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    have hc1 : (p2_1 + (p2_1 >>> 4)) % 16 + 16 * ((p2_1 + (p2_1 >>> 4)) / 16 + b2.val % 16) < 256 := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [hsum, show (0x0f0f0f0f : ℕ) = 0x0f + 256 * 0x0f + 65536 * 0x0f0f by decide,
      add_bytes_land hc0 hc1 (by decide) (by decide)]
    have hand16 : ∀ u v : ℕ, (u % 16 + 16 * v) &&& 0x0f = u % 16 := fun u v => by
      rw [show (0x0f : ℕ) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega
    have hb2m : b2.val &&& 0x0f0f = b2.val := by
      have : b2.val = 0 ∨ b2.val = 1 := by omega
      rcases this with h | h <;> simp [h]
    have hpb0 : srPopByte b0.val = (p2_0 + (p2_0 >>> 4)) % 16 := by
      change (p2_0 + (p2_0 >>> 4)) &&& 0x0f = _
      rw [show (0x0f : ℕ) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have hpb1 : srPopByte b1.val = (p2_1 + (p2_1 >>> 4)) % 16 := by
      change (p2_1 + (p2_1 >>> 4)) &&& 0x0f = _
      rw [show (0x0f : ℕ) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    rw [hand16, hand16, hb2m, hpb0, hpb1]
  set x3 := srPopByte b0.val + 256 * srPopByte b1.val + 65536 * b2.val
  have hp0 := srPopByte_le_8 b0; have hp1 := srPopByte_le_8 b1
  have hx4 : x3 + (x3 >>> 8) =
      (srPopByte b0.val + srPopByte b1.val) + 256 * (srPopByte b1.val + b2.val) + 65536 * b2.val := by
    have hsh8 : x3 >>> 8 = srPopByte b1.val + 256 * b2.val := by
      rw [Nat.shiftRight_eq_div_pow]; dsimp only [x3]; omega
    rw [hsh8]; dsimp only [x3]; ring
  set x4 := (srPopByte b0.val + srPopByte b1.val) + 256 * (srPopByte b1.val + b2.val) + 65536 * b2.val
  have hx5 : (x4 + (x4 >>> 16)) &&& 0x3f = srPopByte b0.val + srPopByte b1.val + b2.val := by
    have hsh16 : x4 >>> 16 = b2.val := by rw [Nat.shiftRight_eq_div_pow]; dsimp only [x4]; omega
    rw [hsh16, show (0x3f : ℕ) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    dsimp only [x4]; omega
  unfold srPopCount32
  dsimp only
  rw [hx1, hx2, hx3, hx4, hx5]

/-- Exactness of `srPopCount32` on all 17-bit masks `x < 2^17`. -/
lemma srPopCount32_eq_card_17 {x : ℕ} (hx : x < 2 ^ 17) :
    srPopCount32 x = (Finset.univ.filter fun j : ZMod 17 => x.testBit j.val).card := by
  let b0 : Fin 256 := ⟨x % 256, Nat.mod_lt _ (by omega)⟩
  let b1 : Fin 256 := ⟨(x / 256) % 256, Nat.mod_lt _ (by omega)⟩
  let b2 : Fin 2 := ⟨x / 65536, by omega⟩
  have hx_eq : x = b0.val + 256 * b1.val + 65536 * b2.val := by dsimp [b0, b1, b2]; omega
  rw [hx_eq, srPopCount32_eq_bytes b0 b1 b2, srPopByte_eq_card b0, srPopByte_eq_card b1]
  have h17 : (Finset.univ.filter fun j : ZMod 17 => (b0.val + 256 * b1.val + 65536 * b2.val).testBit j.val).card =
      (Finset.univ.filter fun i : Fin 8 => b0.val.testBit i.val).card +
      (Finset.univ.filter fun i : Fin 8 => b1.val.testBit i.val).card +
      (if b2.val = 1 then 1 else 0) := by
    have hsplit : (Finset.univ.filter fun j : ZMod 17 => (b0.val + 256 * b1.val + 65536 * b2.val).testBit j.val) =
        ((Finset.univ.filter fun i : Fin 8 => b0.val.testBit i.val).image (fun i : Fin 8 => (i.val : ZMod 17)) ∪
         (Finset.univ.filter fun i : Fin 8 => b1.val.testBit i.val).image (fun i : Fin 8 => ((i.val + 8 : ℕ) : ZMod 17))) ∪
        (if b2.val = 1 then {(16 : ZMod 17)} else ∅) := by
      ext j
      simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
      rw [testBit_add_bytes b0.isLt b1.isLt]
      have hj : j.val < 17 := ZMod.val_lt j
      rcases lt_or_ge j.val 8 with hj8 | hj8
      · simp only [hj8, ↓reduceIte]
        constructor
        · intro h; left; left; exact ⟨⟨j.val, hj8⟩, h, ZMod.natCast_zmod_val j⟩
        · rintro ((⟨i, hi, heq⟩ | ⟨i, _, heq⟩) | h16)
          · have hval : i.val = j.val := by
              have := congrArg ZMod.val heq; rw [ZMod.val_natCast_of_lt (by omega)] at this; exact this
            rwa [← hval]
          · have := congrArg ZMod.val heq; rw [ZMod.val_natCast_of_lt (by omega)] at this; omega
          · split_ifs at h16 with hb2
            · simp only [mem_singleton] at h16; subst h16
              have : (16 : ZMod 17).val = 16 := by decide
              omega
            · simp at h16
      · rcases lt_or_ge j.val 16 with hj16 | hj16
        · simp only [not_lt.mpr hj8, hj16, ↓reduceIte]
          constructor
          · intro h; left; right
            refine ⟨⟨j.val - 8, by omega⟩, h, ?_⟩
            rw [Nat.sub_add_cancel hj8, ZMod.natCast_zmod_val]
          · rintro ((⟨i, _, heq⟩ | ⟨i, hi, heq⟩) | h16)
            · have := congrArg ZMod.val heq; rw [ZMod.val_natCast_of_lt (by omega)] at this; omega
            · have hval : i.val + 8 = j.val := by
                have := congrArg ZMod.val heq; rw [ZMod.val_natCast_of_lt (by omega)] at this; exact this
              have : j.val - 8 = i.val := by omega
              rwa [this]
            · split_ifs at h16 with hb2
              · simp only [mem_singleton] at h16; subst h16
                have : (16 : ZMod 17).val = 16 := by decide
                omega
              · simp at h16
        · have hj_eq : j.val = 16 := by omega
          simp only [hj_eq, Nat.sub_self]
          have hjz : j = (16 : ZMod 17) := by rw [← ZMod.natCast_zmod_val j, hj_eq]; rfl
          constructor
          · intro h; right
            have hb2_1 : b2.val = 1 := by
              rcases Nat.lt_succ_iff_lt_or_eq.mp b2.isLt with h0 | h1
              · have : b2.val = 0 := by omega
                simp [this] at h
              · exact h1
            simp [hb2_1, hjz]
          · rintro ((⟨i, _, heq⟩ | ⟨i, _, heq⟩) | h16)
            · have := congrArg ZMod.val heq; rw [ZMod.val_natCast_of_lt (by omega)] at this; omega
            · have := congrArg ZMod.val heq; rw [ZMod.val_natCast_of_lt (by omega)] at this; omega
            · split_ifs at h16 with hb2
              · simp [hb2]
              · simp at h16
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => Fin.ext (by
            have := congrArg ZMod.val h
            rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this)),
          Finset.card_image_of_injective _ (fun i₁ i₂ h => Fin.ext (by
            have := congrArg ZMod.val h
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this; omega))]
      split_ifs <;> simp
    · rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨i₂, _, h2⟩
      have := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this; omega
    · rw [Finset.disjoint_left]
      intro y hy1 hy2
      split_ifs at hy2 with hb2
      · simp only [mem_singleton] at hy2; subst hy2
        rcases Finset.mem_union.mp hy1 with h1 | h1
        · rcases Finset.mem_image.mp h1 with ⟨i, _, heq⟩
          have := congrArg ZMod.val heq; rw [ZMod.val_natCast_of_lt (by omega)] at this
          have : (16 : ZMod 17).val = 16 := by decide
          omega
        · rcases Finset.mem_image.mp h1 with ⟨i, _, heq⟩
          have := congrArg ZMod.val heq; rw [ZMod.val_natCast_of_lt (by omega)] at this
          have : (16 : ZMod 17).val = 16 := by decide
          omega
      · simp at hy2
  rw [h17]
  rcases Nat.lt_succ_iff_lt_or_eq.mp b2.isLt with h0 | h1
  · have : b2.val = 0 := by omega
    simp [this]
  · simp [h1]

private lemma srScaleMask_foldl_testBit (a : ℕ) (xs : List ℕ) (acc k : ℕ) :
    (xs.foldl (fun acc j => acc ||| (1 <<< ((a * j) % 17))) acc).testBit k =
      (acc.testBit k || xs.any (fun j => (a * j) % 17 == k)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons j rest ih =>
    rw [List.foldl_cons, ih, List.any_cons, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, Bool.or_assoc]
    rfl

private lemma srScaleMask_lt (sBits : List ℕ) (a : ℕ) :
    srScaleMask 17 sBits a < 2 ^ 17 := by
  have haux : ∀ (xs : List ℕ) (acc : ℕ), acc < 2 ^ 17 →
      xs.foldl (fun acc j => acc ||| (1 <<< ((a * j) % 17))) acc < 2 ^ 17 := by
    intro xs; induction xs with
    | nil => intro acc h; exact h
    | cons j rest ih =>
      intro acc hacc; simp only [List.foldl_cons]
      refine ih _ (Nat.or_lt_two_pow hacc ?_)
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by omega) (Nat.mod_lt _ (by omega))
  exact haux sBits 0 (by positivity)

/-- Bit-level equivalence between `srSiteExch` and the `srPopCount32` expression in `srThetaLoop1B`. -/
lemma srSiteExch_eq_popCount32 (s r a b : ℕ) (_hr : r < 2 ^ 17)
    (ha1 : 1 ≤ a) (ha17 : a < 17) (hb17 : b < 17) :
    let allMask := (1 <<< 17) - 1
    let notR := allMask ^^^ r
    let uA := srScaleMask 17 (srMaskBits 17 s) a
    let u := ((uA <<< b) ||| (uA >>> (17 - b))) &&& allMask
    srPopCount32 (u &&& notR) =
      srSiteExch s r (Units.mk0 (a : ZMod 17) (by
        intro h0
        have := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt ha17, ZMod.val_zero] at this; omega), (b : ZMod 17)) := by
  dsimp only
  set allMask := (1 <<< 17) - 1
  set notR := allMask ^^^ r
  set uA := srScaleMask 17 (srMaskBits 17 s) a
  set u := ((uA <<< b) ||| (uA >>> (17 - b))) &&& allMask
  have hallMask : allMask = 2 ^ 17 - 1 := by decide
  have hu_lt : u < 2 ^ 17 := by
    calc u ≤ allMask := Nat.and_le_right
      _ < 2 ^ 17 := by rw [hallMask]; omega
  have hand_lt : u &&& notR < 2 ^ 17 := lt_of_le_of_lt Nat.and_le_left hu_lt
  rw [srPopCount32_eq_card_17 hand_lt]
  unfold srSiteExch
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_image, srMaskSet17]
  have hk17 : k.val < 17 := ZMod.val_lt k
  have huA_lt : uA < 2 ^ 17 := srScaleMask_lt _ _
  have hnotR_bit : notR.testBit k.val = !r.testBit k.val := by
    dsimp only [notR]
    rw [Nat.testBit_xor, hallMask, Nat.testBit_two_pow_sub_one, decide_eq_true hk17, Bool.true_xor]
  have hu_bit : u.testBit k.val = uA.testBit ((k.val + 17 - b) % 17) := by
    dsimp only [u]
    rw [Nat.testBit_and, hallMask, Nat.testBit_two_pow_sub_one, decide_eq_true hk17, Bool.and_true,
      Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    rcases lt_or_ge k.val b with hkb | hkb
    · simp only [decide_eq_false (show ¬(b ≤ k.val) by omega), Bool.false_and, Bool.false_or]
      have heq : (k.val + 17 - b) % 17 = 17 - b + k.val := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [heq]
    · simp only [decide_eq_true hkb, Bool.true_and]
      have hge17 : 17 ≤ 17 - b + k.val := by omega
      have hfalse : uA.testBit (17 - b + k.val) = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le huA_lt (Nat.pow_le_pow_right (by omega) hge17))
      rw [hfalse, Bool.or_false]
      have heq : (k.val + 17 - b) % 17 = k.val - b := by
        have : k.val + 17 - b = (k.val - b) + 17 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [heq]
  rw [Nat.testBit_and, hnotR_bit, hu_bit]
  have huA_bit : ∀ m < 17, uA.testBit m = true ↔ ∃ j : ZMod 17, s.testBit j.val = true ∧ (a * j.val) % 17 = m := by
    intro m hm
    dsimp only [uA, srScaleMask]
    rw [srScaleMask_foldl_testBit]
    simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, beq_iff_eq, srMaskBits,
      List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨j, ⟨hj17, hjs⟩, hmod⟩
      refine ⟨(j : ZMod 17), ?_, ?_⟩
      · rwa [ZMod.val_natCast_of_lt hj17]
      · rwa [ZMod.val_natCast_of_lt hj17]
    · rintro ⟨j, hjs, hmod⟩
      exact ⟨j.val, ⟨ZMod.val_lt j, hjs⟩, hmod⟩
  rw [Bool.and_eq_true, Bool.not_eq_true', huA_bit _ (Nat.mod_lt _ (by omega))]
  have heq_aff : ∀ j : ZMod 17,
      (a * j.val) % 17 = (k.val + 17 - b) % 17 ↔
        srAff17Apply (Units.mk0 (a : ZMod 17) (by
          intro h0; have := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt ha17, ZMod.val_zero] at this; omega), (b : ZMod 17)) j = k := by
    intro j
    simp only [srAff17Apply, Units.val_mk0]
    constructor
    · intro h
      have hcast : (((a * j.val : ℕ) : ZMod 17)) = (((k.val + 17 - b : ℕ) : ZMod 17)) := by
        rw [← ZMod.natCast_mod (a * j.val), h, ZMod.natCast_mod]
      have h1 : (a : ZMod 17) * j = k - (b : ZMod 17) := by
        have hl : (((a * j.val : ℕ) : ZMod 17)) = (a : ZMod 17) * j := by
          push_cast; rw [ZMod.natCast_zmod_val]
        have hr' : (((k.val + 17 - b : ℕ) : ZMod 17)) = k - (b : ZMod 17) := by
          have hle : b ≤ k.val + 17 := by omega
          rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
        rw [← hl, ← hr', hcast]
      rw [h1, sub_add_cancel]
    · intro h
      have h1 : (a : ZMod 17) * j = k - (b : ZMod 17) := by rw [← h, add_sub_cancel_right]
      have h2 : (((a * j.val : ℕ) : ZMod 17)) = (((k.val + 17 - b : ℕ) : ZMod 17)) := by
        have hl : (((a * j.val : ℕ) : ZMod 17)) = (a : ZMod 17) * j := by
          push_cast; rw [ZMod.natCast_zmod_val]
        have hr' : (((k.val + 17 - b : ℕ) : ZMod 17)) = k - (b : ZMod 17) := by
          have hle : b ≤ k.val + 17 := by omega
          rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
        rw [hl, hr', h1]
      have hval := congrArg ZMod.val h2
      rw [ZMod.val_natCast, ZMod.val_natCast] at hval
      exact hval
  simp only [heq_aff, Bool.eq_false_iff]

private lemma srThetaLoop1B_eq_sum (allMask notR uA : ℕ) (bp : List ℕ) :
    ∀ (n acc : ℕ),
      srThetaLoop1B 17 allMask notR uA bp n acc =
        acc + ∑ b ∈ Finset.range n,
          bp.getD (srPopCount32 ((((uA <<< b) ||| (uA >>> (17 - b))) &&& allMask) &&& notR)) 0 := by
  intro n; induction n with
  | zero => intro acc; simp [srThetaLoop1B]
  | succ n ih =>
    intro acc
    simp only [srThetaLoop1B, ih, Finset.sum_range_succ]
    ring

private lemma srThetaLoop1A_eq_sum (allMask notR : ℕ) (sBits bp : List ℕ) :
    ∀ (n acc : ℕ),
      srThetaLoop1A 17 allMask notR sBits bp n acc =
        acc + ∑ a ∈ Finset.range n,
          ∑ b ∈ Finset.range 17,
            bp.getD (srPopCount32 ((((srScaleMask 17 sBits (a + 1) <<< b) |||
              (srScaleMask 17 sBits (a + 1) >>> (17 - b))) &&& allMask) &&& notR)) 0 := by
  intro n; induction n with
  | zero => intro acc; simp [srThetaLoop1A]
  | succ n ih =>
    intro acc
    simp only [srThetaLoop1A, srThetaLoop1B_eq_sum, ih, Finset.sum_range_succ]
    ring

private lemma srPowTable_17_getD_eq (bNum k : ℕ) (hk : k ≤ 17) :
    (srPowTable 17 bNum).getD k 0 = (srPowTable 17 bNum).getD k srScale := by
  have hlen : (srPowTable 17 bNum).length = 18 := by
    have hgo : ∀ rem cur acc, (srPowTable.go bNum rem cur acc).length = acc.length + rem := by
      intro rem; induction rem with
      | zero => intro cur acc; simp [srPowTable.go]
      | succ rem ih => intro cur acc; simp [srPowTable.go, ih]; omega
    exact hgo 18 srScale []
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

/-- **Deliverable 1a (`joint = true`)**: the exact finite average of `2^(-t * srSiteExch s r (1, b))`
over pure cyclic shifts `b ∈ ZMod 17` is bounded by `srThetaNums 17 r (srMaskBits 17 s) true`. -/
theorem srThetaNums_17_joint_bound (s r : ℕ) (hr : r < 2 ^ 17) {t : ℚ} (ht : 0 ≤ t) :
    (1 / 17 : ℝ) * ∑ b : ZMod 17, ((2 : ℝ) ^ (-(t : ℝ))) ^ (srSiteExch s r (srShift17Aff b)) ≤
      ((srThetaNums 17 r (srMaskBits 17 s) true [srPowTable 17 (srFactorNum t)]).headD 0 : ℝ) /
        (srScale : ℝ) := by
  set bp := srPowTable 17 (srFactorNum t)
  set allMask := (1 <<< 17) - 1
  set notR := allMask ^^^ r
  set uA := srScaleMask 17 (srMaskBits 17 s) 1
  have hhead : (srThetaNums 17 r (srMaskBits 17 s) true [bp]).headD 0 =
      srUp (srThetaLoop1B 17 allMask notR uA bp 17 0) 17 := by
    simp [srThetaNums, allMask, notR, uA]
  rw [hhead, srThetaLoop1B_eq_sum, zero_add]
  have hS := srScale_pos
  have hsum_eq : ∑ b : ZMod 17, ((2 : ℝ) ^ (-(t : ℝ))) ^ (srSiteExch s r (srShift17Aff b)) =
      ∑ b ∈ Finset.range 17, ((2 : ℝ) ^ (-(t : ℝ))) ^
        (srPopCount32 ((((uA <<< b) ||| (uA >>> (17 - b))) &&& allMask) &&& notR)) := by
    refine Finset.sum_bij (fun (b : ZMod 17) _ => b.val) ?_ ?_ ?_ ?_
    · intro b _; exact Finset.mem_range.mpr (ZMod.val_lt b)
    · intro b₁ _ b₂ _ h; exact ZMod.val_injective 17 h
    · intro b hb; exact ⟨(b : ZMod 17), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩
    · intro b _
      have hb17 : b.val < 17 := ZMod.val_lt b
      have heq := srSiteExch_eq_popCount32 s r 1 b.val hr (by omega) (by omega) hb17
      dsimp only at heq
      have hunit : (Units.mk0 ((1 : ℕ) : ZMod 17) (by decide) : (ZMod 17)ˣ) = 1 := by ext; simp
      rw [heq, ZMod.natCast_zmod_val, hunit]; rfl
  rw [hsum_eq]
  have hle_sum : ∑ b ∈ Finset.range 17, ((2 : ℝ) ^ (-(t : ℝ))) ^
        (srPopCount32 ((((uA <<< b) ||| (uA >>> (17 - b))) &&& allMask) &&& notR)) ≤
      ((∑ b ∈ Finset.range 17,
        bp.getD (srPopCount32 ((((uA <<< b) ||| (uA >>> (17 - b))) &&& allMask) &&& notR)) 0 : ℕ) : ℝ) /
        (srScale : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun b hb => ?_
    have hb17 : b < 17 := Finset.mem_range.mp hb
    have hcnt_le : srPopCount32 ((((uA <<< b) ||| (uA >>> (17 - b))) &&& allMask) &&& notR) ≤ 17 := by
      have heq := srSiteExch_eq_popCount32 s r 1 b hr (by omega) (by omega) hb17
      dsimp only at heq; rw [heq]; exact srSiteExch_le_17 _ _ _
    rw [srPowTable_17_getD_eq _ _ hcnt_le]
    exact srPowTable_sound 17 ht hcnt_le
  have hup := srUp_ge (num := ∑ b ∈ Finset.range 17,
    bp.getD (srPopCount32 ((((uA <<< b) ||| (uA >>> (17 - b))) &&& allMask) &&& notR)) 0)
    (den := 17) (by omega)
  calc (1 / 17 : ℝ) * ∑ b ∈ Finset.range 17, _
      ≤ (1 / 17 : ℝ) * (((∑ b ∈ Finset.range 17, _ : ℕ) : ℝ) / (srScale : ℝ)) :=
        mul_le_mul_of_nonneg_left hle_sum (by norm_num)
    _ = (((∑ b ∈ Finset.range 17, _ : ℕ) : ℝ) / 17) / (srScale : ℝ) := by ring
    _ ≤ (srUp (∑ b ∈ Finset.range 17, _) 17 : ℝ) / (srScale : ℝ) :=
        div_le_div_of_nonneg_right hup hS.le

/-- **Deliverable 1b (`joint = false`)**: the exact finite average of `2^(-t * srSiteExch s r g)`
over the full affine group `g ∈ SrAff17` (`|SrAff17| = 272`) is bounded by
`srThetaNums 17 r (srMaskBits 17 s) false`. -/
theorem srThetaNums_17_sep_bound (s r : ℕ) (hr : r < 2 ^ 17) {t : ℚ} (ht : 0 ≤ t) :
    (1 / 272 : ℝ) * ∑ g : SrAff17, ((2 : ℝ) ^ (-(t : ℝ))) ^ (srSiteExch s r g) ≤
      ((srThetaNums 17 r (srMaskBits 17 s) false [srPowTable 17 (srFactorNum t)]).headD 0 : ℝ) /
        (srScale : ℝ) := by
  set bp := srPowTable 17 (srFactorNum t)
  set allMask := (1 <<< 17) - 1
  set notR := allMask ^^^ r
  have hhead : (srThetaNums 17 r (srMaskBits 17 s) false [bp]).headD 0 =
      srUp (srThetaLoop1A 17 allMask notR (srMaskBits 17 s) bp 16 0) 272 := by
    simp [srThetaNums, allMask, notR]
  rw [hhead, srThetaLoop1A_eq_sum, zero_add]
  have hS := srScale_pos
  have hval_ne_zero : ∀ u : (ZMod 17)ˣ, (u : ZMod 17).val ≠ 0 := fun u h0 =>
    u.ne_zero (by rw [← ZMod.natCast_zmod_val (u : ZMod 17), h0]; rfl)
  have hsum_eq : ∑ g : SrAff17, ((2 : ℝ) ^ (-(t : ℝ))) ^ (srSiteExch s r g) =
      ∑ a ∈ Finset.range 16, ∑ b ∈ Finset.range 17, ((2 : ℝ) ^ (-(t : ℝ))) ^
        (srPopCount32 ((((srScaleMask 17 (srMaskBits 17 s) (a + 1) <<< b) |||
          (srScaleMask 17 (srMaskBits 17 s) (a + 1) >>> (17 - b))) &&& allMask) &&& notR)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_bij (fun (u : (ZMod 17)ˣ) _ => (u : ZMod 17).val - 1) ?_ ?_ ?_ ?_
    · intro u _
      have hu0 := hval_ne_zero u; have hu17 := ZMod.val_lt (u : ZMod 17)
      exact Finset.mem_range.mpr (by omega)
    · intro u₁ _ u₂ _ h
      have h1 := hval_ne_zero u₁; have h2 := hval_ne_zero u₂
      exact Units.ext (ZMod.val_injective 17 (by omega))
    · intro a ha
      have ha17 : a + 1 < 17 := by have := Finset.mem_range.mp ha; omega
      have hne : ((a + 1 : ℕ) : ZMod 17) ≠ 0 := by
        intro h0; have := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt ha17, ZMod.val_zero] at this; omega
      refine ⟨Units.mk0 ((a + 1 : ℕ) : ZMod 17) hne, Finset.mem_univ _, ?_⟩
      rw [Units.val_mk0, ZMod.val_natCast_of_lt ha17]; omega
    · intro u _
      have hu0 := hval_ne_zero u; have hu17 := ZMod.val_lt (u : ZMod 17)
      have hau : (u : ZMod 17).val - 1 + 1 = (u : ZMod 17).val := by omega
      rw [hau]
      refine Finset.sum_bij (fun (b : ZMod 17) _ => b.val) ?_ ?_ ?_ ?_
      · intro b _; exact Finset.mem_range.mpr (ZMod.val_lt b)
      · intro b₁ _ b₂ _ h; exact ZMod.val_injective 17 h
      · intro b hb; exact ⟨(b : ZMod 17), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩
      · intro b _
        have hb17 : b.val < 17 := ZMod.val_lt b
        have heq := srSiteExch_eq_popCount32 s r (u : ZMod 17).val b.val hr (by omega) hu17 hb17
        dsimp only at heq
        rw [heq]
        congr 1; congr 1
        refine Prod.ext (Units.ext ?_) (ZMod.natCast_zmod_val b).symm
        simp
  rw [hsum_eq]
  have hle_sum : ∑ a ∈ Finset.range 16, ∑ b ∈ Finset.range 17, ((2 : ℝ) ^ (-(t : ℝ))) ^
        (srPopCount32 ((((srScaleMask 17 (srMaskBits 17 s) (a + 1) <<< b) |||
          (srScaleMask 17 (srMaskBits 17 s) (a + 1) >>> (17 - b))) &&& allMask) &&& notR)) ≤
      ((∑ a ∈ Finset.range 16, ∑ b ∈ Finset.range 17,
        bp.getD (srPopCount32 ((((srScaleMask 17 (srMaskBits 17 s) (a + 1) <<< b) |||
          (srScaleMask 17 (srMaskBits 17 s) (a + 1) >>> (17 - b))) &&& allMask) &&& notR)) 0 : ℕ) : ℝ) /
        (srScale : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun b hb => ?_
    have ha17 : a + 1 < 17 := by have := Finset.mem_range.mp ha; omega
    have hb17 : b < 17 := Finset.mem_range.mp hb
    have hcnt_le : srPopCount32 ((((srScaleMask 17 (srMaskBits 17 s) (a + 1) <<< b) |||
        (srScaleMask 17 (srMaskBits 17 s) (a + 1) >>> (17 - b))) &&& allMask) &&& notR) ≤ 17 := by
      have heq := srSiteExch_eq_popCount32 s r (a + 1) b hr (by omega) ha17 hb17
      dsimp only at heq; rw [heq]; exact srSiteExch_le_17 _ _ _
    rw [srPowTable_17_getD_eq _ _ hcnt_le]
    exact srPowTable_sound 17 ht hcnt_le
  have hup := srUp_ge (num := ∑ a ∈ Finset.range 16, ∑ b ∈ Finset.range 17,
    bp.getD (srPopCount32 ((((srScaleMask 17 (srMaskBits 17 s) (a + 1) <<< b) |||
      (srScaleMask 17 (srMaskBits 17 s) (a + 1) >>> (17 - b))) &&& allMask) &&& notR)) 0)
    (den := 272) (by omega)
  calc (1 / 272 : ℝ) * ∑ a ∈ Finset.range 16, ∑ b ∈ Finset.range 17, _
      ≤ (1 / 272 : ℝ) * (((∑ a ∈ Finset.range 16, ∑ b ∈ Finset.range 17, _ : ℕ) : ℝ) / (srScale : ℝ)) :=
        mul_le_mul_of_nonneg_left hle_sum (by norm_num)
    _ = (((∑ a ∈ Finset.range 16, ∑ b ∈ Finset.range 17, _ : ℕ) : ℝ) / 272) / (srScale : ℝ) := by ring
    _ ≤ (srUp (∑ a ∈ Finset.range 16, ∑ b ∈ Finset.range 17, _) 272 : ℝ) / (srScale : ℝ) :=
        div_le_div_of_nonneg_right hup hS.le

/-! ## 2. Multi-Site Prime-17 Mask-Section `TransporterAction` (`srPrime17Action`) -/

/-- Word space of `m` prime-17 sites: `Fin m → ZMod 17 → Bool`. -/
abbrev SrSites17 (m : ℕ) : Type := Fin m → SrWord17

/-- Additive shift-vector group `Fin L → ZMod 17`. -/
abbrev SrShiftVec17 (L : ℕ) : Type := Fin L → ZMod 17

/-- **Deliverable 2: Multi-Site Prime-17 Mask-Section `TransporterAction`**:
For any finite additive groups `X, K` and linear shift projections
`PF : X →+ (Fin mF → ZMod 17)`, `PFO : X →+ (Fin mO → ZMod 17)`, `PO : K →+ (Fin mO → ZMod 17)`,
defines the commuting action:
- `F x u` shifts each fixed site `s : Fin mF` by `PF x s`;
- `O x k v` shifts each omitted site `s : Fin mO` by `PFO x s + PO k s`. -/
def srPrime17Action {X K : Type*} [AddCommGroup X] [AddCommGroup K] {mF mO : ℕ}
    (PF : X →+ (Fin mF → ZMod 17))
    (PFO : X →+ (Fin mO → ZMod 17))
    (PO : K →+ (Fin mO → ZMod 17)) :
    TransporterAction X K (SrSites17 mF) (SrSites17 mO) where
  F x u s := srShift17ActWord (PF x s) (u s)
  O x k v s := srShift17ActWord (PFO x s + PO k s) (v s)
  F_zero u := by
    funext s j; simp [srShift17ActWord]
  F_add x₁ x₂ u := by
    funext s j; simp [srShift17ActWord, sub_sub]
  O_zero v := by
    funext s j; simp [srShift17ActWord]
  O_add x₁ x₂ k₁ k₂ v := by
    funext s j
    simp only [srShift17ActWord, map_add, Pi.add_apply]
    congr 1; ring

/-- Concrete `LinearOrder` on `SrSites17 m = Fin m → SrWord17` via `Fintype.equivFin`. -/
@[instance_reducible]
noncomputable def srSites17LinearOrder (m : ℕ) : LinearOrder (SrSites17 m) :=
  LinearOrder.lift' (Fintype.equivFin (SrSites17 m)) (Fintype.equivFin (SrSites17 m)).injective

/-- Concrete `LinearOrder` on `SrShiftVec17 L = Fin L → ZMod 17` via `Fintype.equivFin`. -/
@[instance_reducible]
noncomputable def srShiftVec17LinearOrder (L : ℕ) : LinearOrder (SrShiftVec17 L) :=
  LinearOrder.lift' (Fintype.equivFin (SrShiftVec17 L)) (Fintype.equivFin (SrShiftVec17 L)).injective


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
# Prime-17 Affine Mask-Section Action: Orbit Bounds, 6-Class Moments & Light-RAM Evaluator (`ModSrPrime17Action`)

1.
   - `srShift17_fix_card`: for every nonzero shift `b : ZMod 17`, `|Fix(b)| = 2` (only all-0 and all-1).
   - `srShift17_avg_fix_frac`: exact average fixed fraction `(1 + 16 * 2^(-16)) / 17 ≤ 2 ^ (-17 * srFreeRate 17)`.
   - `srBurnside_orbit_count` & `srOrbit_card_le_two_div`: `|orbits| * |G| = D * (1 + b_G)`, so
     `b_G < 1 → |orbits| ≤ 2 * D / |G|` and faithfulness (no nonzero global kernel element).
2.
   - `srPrime17Exch`: total bit-exchange across `mF + mO` prime-17 sites.
   - `srPrime17_avg_joint_sites` & `srPrime17_avg_sep_sites`: multi-site product expectations over
     random cyclic shifts (`joint = true`) and full affine frames (`joint = false`) bounded by
     products of `srThetaNums 17`.
3. **Light-RAM Site-Permutation & Chosen-Transporter Evaluator (`srPrime17MapBody`, `srPrime17Map_ends`)**:
   - Applies a stored tuple affine permutation `(a_s, b_s)` across `m` prime-17 sites and verifies
     the chosen-transporter difference `δ_R - δ_D = δ` in `O(m)` Light-RAM steps.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset Light

/-- **Prime-17 Fixed-Point Cardinality**: for any nonzero cyclic shift `b : ZMod 17`,
a site word `w : SrWord17` is fixed by `b` if and only if `w` is constant (all-0 or all-1),
so `|Fix(b)| = 2`. -/
theorem srShift17_fix_card {b : ZMod 17} (hb : b ≠ 0) :
    (Finset.univ.filter fun w : SrWord17 => srShift17ActWord b w = w).card = 2 := by
  have hconst : ∀ w : SrWord17, srShift17ActWord b w = w ↔ (∀ j : ZMod 17, w j = w 0) := by
    intro w
    constructor
    · intro hfix
      have hstep : ∀ k : ℕ, w ((k : ZMod 17) * b) = w 0 := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          have h1 := congrFun hfix (((k + 1 : ℕ) : ZMod 17) * b)
          dsimp only [srShift17ActWord] at h1
          have hsub : ((k + 1 : ℕ) : ZMod 17) * b - b = (k : ZMod 17) * b := by push_cast; ring
          rw [hsub] at h1; exact h1.symm.trans ih
      intro j
      have hb_inv : (j * b⁻¹) * b = j := by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
      have hk := hstep (j * b⁻¹).val
      rwa [ZMod.natCast_zmod_val, hb_inv] at hk
    · intro hc; funext j; simp [srShift17ActWord, hc (j - b), hc j]
  have hset : (Finset.univ.filter fun w : SrWord17 => srShift17ActWord b w = w) =
      {(fun _ => false), (fun _ => true)} := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hconst]
    constructor
    · intro hc
      cases h0 : w 0
      · left; funext j; exact (hc j).trans h0
      · right; funext j; exact (hc j).trans h0
    · rintro (rfl | rfl) j <;> rfl
  rw [hset, Finset.card_pair]
  intro h; have := congrFun h 0; simp at this

/-- Exact average fixed-point fraction at a single prime-17 site over `b ∈ ZMod 17`:
`(|Fix(0)| + ∑_{b ≠ 0} |Fix(b)|) / (17 * 2^17) = (1 + 16 * 2^(-16)) / 17`,
and this is bounded above by `2 ^ (-17 * srFreeRate 17)`. -/
theorem srShift17_avg_fix_frac :
    ((∑ b : ZMod 17, ((Finset.univ.filter fun w : SrWord17 =>
        srShift17ActWord b w = w).card : ℝ)) / (17 * (2 : ℝ) ^ 17)) =
      (1 + 16 * (2 : ℝ) ^ (-16 : ℤ)) / 17 ∧
    (1 + 16 * (2 : ℝ) ^ (-16 : ℤ)) / 17 ≤ (2 : ℝ) ^ (-(17 * (srFreeRate 17 : ℝ))) := by
  have h0 : (Finset.univ.filter fun w : SrWord17 => srShift17ActWord 0 w = w).card = 2 ^ 17 := by
    have : (Finset.univ.filter fun w : SrWord17 => srShift17ActWord 0 w = w) = Finset.univ := by
      ext w; simp [srShift17ActWord_zero]
    rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, ZMod.card 17]
  have hsum : ∑ b : ZMod 17, ((Finset.univ.filter fun w : SrWord17 =>
      srShift17ActWord b w = w).card : ℝ) = (2 : ℝ) ^ 17 + 16 * 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 17)), h0]
    have herase : ∑ b ∈ (Finset.univ : Finset (ZMod 17)).erase 0,
        ((Finset.univ.filter fun w : SrWord17 => srShift17ActWord b w = w).card : ℝ) =
        ∑ _b ∈ (Finset.univ : Finset (ZMod 17)).erase 0, (2 : ℝ) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [srShift17_fix_card (Finset.ne_of_mem_erase hb)]; norm_num
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card 17]
    norm_num
  constructor
  · rw [hsum]; norm_num
  · have hfr : (srFreeRate 17 : ℝ) =
        (srLg (((17 * (2 ^ 16) : ℕ) : ℚ) / (((2 ^ 16 + 16 : ℕ) : ℚ))) : ℝ) / 17 := by
      unfold srFreeRate; push_cast; norm_num
    have hlg := srLg_sound (v := ((17 * (2 ^ 16) : ℕ) : ℚ) / (((2 ^ 16 + 16 : ℕ) : ℚ))) (by positivity)
    have h17 : 17 * (srFreeRate 17 : ℝ) ≤ Real.logb 2 (((17 * (2 ^ 16) : ℕ) : ℝ) / ((2 ^ 16 + 16 : ℕ) : ℝ)) := by
      rw [hfr, mul_div_cancel₀ _ (by norm_num)]
      simpa using hlg
    have hpow : (2 : ℝ) ^ (-(Real.logb 2 (((17 * (2 ^ 16) : ℕ) : ℝ) / ((2 ^ 16 + 16 : ℕ) : ℝ)))) ≤
        (2 : ℝ) ^ (-(17 * (srFreeRate 17 : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h17)
    have heval : (2 : ℝ) ^ (-(Real.logb 2 (((17 * (2 ^ 16) : ℕ) : ℝ) / ((2 ^ 16 + 16 : ℕ) : ℝ)))) =
        (1 + 16 * (2 : ℝ) ^ (-16 : ℤ)) / 17 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
      norm_num
    linarith



/-- Total bit-exchange summed over `mF` fixed sites and `mO` omitted sites under relative
affine permutations `gF : Fin mF → SrAff17` and `gO : Fin mO → SrAff17`. -/
def srPrime17Exch {mF mO : ℕ}
    (maskFS maskFT : Fin mF → ℕ) (maskOS maskOT : Fin mO → ℕ)
    (gF : Fin mF → SrAff17) (gO : Fin mO → SrAff17) : ℕ :=
  (∑ s : Fin mF, srSiteExch (maskFS s) (maskFT s) (gF s)) +
  (∑ s : Fin mO, srSiteExch (maskOS s) (maskOT s) (gO s))




inductive SrTupleClass : Type
  | SN | DN | SK | DK | DS | DD
deriving DecidableEq, Repr

/-- - `SN`: `O_f + Z`
- `DN`: `O_f + min(D_o, b' + Z)`
- `SK`: `Z_0`
- `DK`: `min(D_o, b' + Z_0)`
- `DS`: `D_f + min(D_o, a' + Z)`
- `DD`: `D_f + min(D_o, a' + b' + Z)` -/
def srClassScore (Of Df Oo Do rho xf a' b' : ℝ) : SrTupleClass → ℝ
  | .SN => Of + min Oo (rho + xf)
  | .DN => Of + min Do (b' + min Oo (rho + xf))
  | .SK => min Oo rho
  | .DK => min Do (b' + min Oo rho)
  | .DS => Df + min Do (a' + min Oo (rho + xf))
  | .DD => Df + min Do (a' + b' + min Oo (rho + xf))




/-! ## 3. Light-RAM Site-Permutation & Chosen-Transporter Evaluator (`srPrime17MapBody`) -/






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
# Shared-rows ledger soundness at 2.8532298: entries, states and products (W3, `ModSr2LedgerSoundBase`)

The base layer of W3. A log `log : List Sr2Entry` *passes* (`Sr2LOk σ κ log`) when every entry
passes `sr2LEntryOkM σ κ`; the certificate (`srCert2_checkM`) passes with `σ = sr2LSlack = 1e-9`,
`κ = sr2LBillCap = 2.8532297389`.

* entry extraction: `Sr2LOk.guard` (`σ ≤ v`), `Sr2LOk.req`, `Sr2LOk.bill` (`r ≤ κ`), `Sr2LOk.chi`
  (the preconditions of `srChi_sound`, `sr2LS_chi_sound`);
* `Sr2StateInv`: concise §6 "one setup estimate" with slack `σ`, from an all-OK `sr2LStateLog`
  (`sr2LS_state_sound`), plus its consequences (`Sr2StateInv.setup_costs`: histogram tiling,
  phase rows, rotation edges, padded batches, packing `R > w − G`, `3k < 1`);
* `Sr2ProductOK`: the product identity `B* + w + L + C = F − X − k`, the axes `0 < W < min(L,C)`,
  and the price (7) `π + σ ≤ L + C + X + k − d`, with the dense price equal to `matrixCurve`
  (`srDense_eq_matrixCurve`) and the sparse gate giving a valid `IncAxes` (`sr2LS_product_sound`);
  hence the budget `B* + w + π + σ ≤ F − d` (`Sr2ProductOK.budget_le`, `.budget_dense_real`).
-/

namespace APSPResearch.Modular.SharedRows

/-! ## Passing logs -/

/-- Every entry of `log` passes the quantitative check (`slack σ`, bill cap `κ`). -/
def Sr2LOk (σ κ : ℚ) (log : List Sr2Entry) : Prop := ∀ e ∈ log, sr2LEntryOkM σ κ e = true

theorem sr2LOk_iff_all {σ κ : ℚ} {log : List Sr2Entry} :
    Sr2LOk σ κ log ↔ log.all (sr2LEntryOkM σ κ) = true := by
  simp [Sr2LOk, List.all_eq_true]

theorem sr2LOk_append {σ κ : ℚ} {l₁ l₂ : List Sr2Entry} :
    Sr2LOk σ κ (l₁ ++ l₂) ↔ Sr2LOk σ κ l₁ ∧ Sr2LOk σ κ l₂ := by
  simp only [Sr2LOk, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

theorem Sr2LOk.left {σ κ : ℚ} {l₁ l₂ : List Sr2Entry} (h : Sr2LOk σ κ (l₁ ++ l₂)) :
    Sr2LOk σ κ l₁ := (sr2LOk_append.1 h).1

theorem Sr2LOk.right {σ κ : ℚ} {l₁ l₂ : List Sr2Entry} (h : Sr2LOk σ κ (l₁ ++ l₂)) :
    Sr2LOk σ κ l₂ := (sr2LOk_append.1 h).2

theorem Sr2LOk.of_infix {σ κ : ℚ} {l₁ l₂ : List Sr2Entry} (hi : l₁ <:+: l₂)
    (h : Sr2LOk σ κ l₂) : Sr2LOk σ κ l₁ :=
  fun e he => h e (hi.subset he)

theorem Sr2LOk.guard {σ κ : ℚ} {log : List Sr2Entry} (h : Sr2LOk σ κ log) {tag : Sr2Tag}
    {v : ℚ} (hm : Sr2Entry.guard tag v ∈ log) : σ ≤ v := by
  simpa [sr2LEntryOkM] using h _ hm

theorem Sr2LOk.req {σ κ : ℚ} {log : List Sr2Entry} (h : Sr2LOk σ κ log) {tag : Sr2Tag}
    {b : Bool} (hm : Sr2Entry.req tag b ∈ log) : b = true := by
  simpa [sr2LEntryOkM] using h _ hm

theorem Sr2LOk.bill {σ κ : ℚ} {log : List Sr2Entry} (h : Sr2LOk σ κ log) {tag : Sr2Bill}
    {r : ℚ} (hm : Sr2Entry.bill tag r ∈ log) : r ≤ κ := by
  simpa [sr2LEntryOkM] using h _ hm

theorem Sr2LOk.chi {σ κ : ℚ} {log : List Sr2Entry} (h : Sr2LOk σ κ log) {m f t sh : ℚ}
    (hm : Sr2Entry.chi m f t sh ∈ log) :
    0 < m ∧ 0 < f ∧ 0 ≤ sh ∧ (t = 0 ∨ 0 < sr2LChiZ m f t sh) := by
  have := h _ hm
  simp only [sr2LEntryOkM, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

/-- A passing quantitative log passes the plain checker (the form used by W17). -/
theorem Sr2LOk.plain {σ κ T : ℚ} {log : List Sr2Entry} (h : Sr2LOk σ κ log) (hσ : 0 < σ)
    (hκ : κ < T) : log.all (sr2LEntryOk T) = true := by
  rw [List.all_eq_true]
  exact fun e he => sr2LEntryOk_of_M hσ hκ (h e he)



/-! ## The setup estimate (concise §6) -/

/-- **One setup estimate** (concise §6), with every strict inequality carrying slack `σ`:
`0 ≤ X ≤ w ≤ parent`, `0 ≤ G < w`, `d, k > 0`, `d + k < w < 1/3`, `A, B > 3/4`,
`R + G − t > 2/3`, `min(R + X + G, A + G, B + X) > 9/10`. -/
structure Sr2StateInv (σ : ℚ) (s : Sr2Lists) (parent w d k t : ℚ) : Prop where
  X_nonneg : 0 ≤ s.X
  X_le : s.X ≤ w
  w_le : w ≤ parent
  G_nonneg : 0 ≤ s.G
  G_lt : s.G < w
  dk : σ ≤ w - d - k
  k_pos : σ ≤ k
  d_pos : σ ≤ d
  w_lt : σ ≤ 1 / 3 - w
  A_gt : σ ≤ s.A - 3 / 4
  B_gt : σ ≤ s.B - 3 / 4
  RG : σ ≤ s.R + s.G - t - 2 / 3
  RXG : σ ≤ s.R + s.X + s.G - 9 / 10
  AG : σ ≤ s.A + s.G - 9 / 10
  BX : σ ≤ s.B + s.X - 9 / 10

/-- `Proof.state` soundness: a passing `sr2LStateLog` gives the setup estimate. -/
theorem sr2LS_state_sound {σ κ : ℚ} {s : Sr2Lists} {parent w d k t : ℚ}
    (h : Sr2LOk σ κ (sr2LStateLog s parent w d k t)) : Sr2StateInv σ s parent w d k t := by
  have hr := h.req (tag := .order) (List.mem_cons_self ..)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  have g1 := h.guard (tag := .state) (v := w - d - k) (by simp [sr2LStateLog])
  have g2 := h.guard (tag := .state) (v := k) (by simp [sr2LStateLog])
  have g3 := h.guard (tag := .state) (v := d) (by simp [sr2LStateLog])
  have g4 := h.guard (tag := .setup) (v := 1 / 3 - w) (by simp [sr2LStateLog])
  have g5 := h.guard (tag := .setup) (v := min s.A s.B - 3 / 4) (by simp [sr2LStateLog])
  have g6 := h.guard (tag := .setup) (v := s.R + s.G - t - 2 / 3) (by simp [sr2LStateLog])
  have g7 := h.guard (tag := .setup)
    (v := min (min (s.R + s.X + s.G) (s.A + s.G)) (s.B + s.X) - 9 / 10) (by simp [sr2LStateLog])
  have hA := min_le_left s.A s.B
  have hB := min_le_right s.A s.B
  have h1 := min_le_left (min (s.R + s.X + s.G) (s.A + s.G)) (s.B + s.X)
  have h2 := min_le_right (min (s.R + s.X + s.G) (s.A + s.G)) (s.B + s.X)
  have h3 := min_le_left (s.R + s.X + s.G) (s.A + s.G)
  have h4 := min_le_right (s.R + s.X + s.G) (s.A + s.G)
  exact ⟨hr.1.1.1.1, hr.1.1.1.2, hr.1.1.2, hr.1.2, hr.2, g1, g2, g3, g4, by linarith,
    by linarith, g6, by linarith, by linarith, by linarith⟩

namespace Sr2StateInv

variable {σ : ℚ} {s : Sr2Lists} {parent w d k t : ℚ}

/-- The setup consequences of concise §6, as rates strictly below `F − d` (`F = R + A + B`):
histogram tiling `F − X − G − 3j/4 + w` (`j = min(R, A − X, B − G)`), phase rows `R + B + k + w`,
rotation edges `R + A + w`, padded batches `R + A, R + B, A + B`; also packing `R > w − G` and
`3k < 1`. Needs `σ > 0` and a nonnegative tag `t`. -/
theorem setup_costs (h : Sr2StateInv σ s parent w d k t) (hσ : 0 < σ) (ht : 0 ≤ t) :
    let F := s.R + s.A + s.B
    F - s.X - s.G - 3 / 4 * min (min s.R (s.A - s.X)) (s.B - s.G) + w < F - d ∧
    s.R + s.B + k + w < F - d ∧ s.R + s.A + w < F - d ∧
    s.R + s.A < F - d ∧ s.R + s.B < F - d ∧ s.A + s.B < F - d ∧
    w - s.G < s.R ∧ 3 * k < 1 := by
  have := h.X_nonneg; have := h.G_nonneg; have := h.dk; have := h.k_pos; have := h.d_pos
  have := h.w_lt; have := h.A_gt; have := h.B_gt; have := h.RG; have := h.RXG
  have := h.AG; have := h.BX; have := h.G_lt
  refine ⟨?_, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩
  have hj : 27 / 40 ≤ s.X + s.G + 3 / 4 * min (min s.R (s.A - s.X)) (s.B - s.G) := by
    rcases min_choice (min s.R (s.A - s.X)) (s.B - s.G) with hm | hm <;> rw [hm]
    · rcases min_choice s.R (s.A - s.X) with hm' | hm' <;> rw [hm'] <;> linarith
    · linarith
  linarith

/-- Strict form of the order facts: `0 < d`, `0 < k`, `d + k < w < 1/3`, for `σ > 0`. -/
theorem strict (h : Sr2StateInv σ s parent w d k t) (hσ : 0 < σ) :
    0 < d ∧ 0 < k ∧ d + k < w ∧ w < 1 / 3 ∧ 3 / 4 < s.A ∧ 3 / 4 < s.B := by
  have := h.dk; have := h.k_pos; have := h.d_pos; have := h.w_lt; have := h.A_gt
  have := h.B_gt
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Sr2StateInv

/-! ## Products (concise §6, (7)) -/

/-- The price `π` charged for a product: the dense curve `L + C + srDense L W C` if it passes the
dense test, else the sparse allowance (`bound − EPS`, or the primary's explicit price). -/
def sr2LPrice (p : Sr2ProductRec) : ℚ := if p.isDense then p.dense else p.alloc

/-- `F = R + A + B` of the product's state. -/
def _root_.APSPResearch.Modular.Sr2ProductRec.F (p : Sr2ProductRec) : ℚ := p.s.R + p.s.A + p.s.B

/-- **Product soundness** (concise §6): the product identity, the array axes, and the price (7)
with slack `σ`, either dense (the price is the rectangular curve) or sparse with a gate whose
normalized axes are a valid `IncAxes` with a price witness. -/
structure Sr2ProductOK (σ κ : ℚ) (p : Sr2ProductRec) : Prop where
  /-- `B* + w + L + C = F − X − k`. -/
  ident : p.b + p.w + p.l + p.c = p.s.R + p.s.A + p.s.B - p.s.X - p.k
  b_pos : σ ≤ p.b
  u_pos : σ ≤ p.u
  u_lt_l : σ ≤ p.l - p.u
  u_lt_c : σ ≤ p.c - p.u
  xkd : σ ≤ p.s.X + p.k - p.d
  /-- (7): `π + σ ≤ L + C + X + k − d`. -/
  price_le : sr2LPrice p + σ ≤ p.bound
  /-- Dense, or sparse with a certified gate. -/
  kind : (p.isDense = true ∧ srDenseValid p.l p.u p.c = true) ∨
    (p.isDense = false ∧ ∃ g, p.gate = some g ∧ (p.axes g).Valid ∧ g.fan ≠ .absent ∧
      p.l + p.c ≤ p.alloc ∧ ∀ a, p.price = some a → p.b + p.w + a ≤ κ)

/-- Validity of the normalized axes `(L, W, r, m_U, d_U, a)/C` from the gate guards. -/
theorem sr2LS_axes_valid {p : Sr2ProductRec} {g : Sr2Gate} (hu : 0 < p.u) (hul : p.u < p.l)
    (huc : p.u < p.c) (hrd : 0 < g.r - g.loss) (hmd : 0 < g.middle - g.loss) (hd : 0 < g.loss)
    (hum : 0 < p.u - g.middle) (hrl : g.r ≤ p.l) (hlc : p.l + p.c ≤ p.alloc) :
    (p.axes g).Valid := by
  have hc : 0 < p.c := by linarith
  simp only [IncAxes.Valid, Sr2ProductRec.axes]
  refine ⟨div_pos hd hc, lt_min ?_ ?_, ?_, ?_, le_min ?_ ?_, ?_⟩
  · exact div_lt_div_of_pos_right (by linarith) hc
  · exact div_lt_div_of_pos_right (by linarith) hc
  · exact div_le_div_of_nonneg_right hrl hc.le
  · exact div_le_div_of_nonneg_right (by linarith) hc.le
  · exact div_le_div_of_nonneg_right hul.le hc.le
  · rw [div_le_one hc]; exact huc.le
  · have e1 : p.l / p.c + p.u / p.c = (p.l + p.u) / p.c := by ring
    have e2 : p.l / p.c + 1 = (p.l + p.c) / p.c := by field_simp
    have e3 : p.u / p.c + 1 = (p.u + p.c) / p.c := by field_simp
    rw [e1, e2, e3]
    refine max_le ?_ (max_le ?_ ?_) <;>
      exact div_le_div_of_nonneg_right (by linarith) hc.le

/-- `Proof.product` soundness: a passing `sr2LProductLog p` gives `Sr2ProductOK`. -/
theorem sr2LS_product_sound {σ κ : ℚ} (hσ : 0 < σ) {p : Sr2ProductRec}
    (h : Sr2LOk σ κ (sr2LProductLog p)) : Sr2ProductOK σ κ p := by
  have hid := h.req (tag := .productIdentity) (List.mem_cons_self ..)
  simp only [decide_eq_true_eq] at hid
  have g1 := h.guard (tag := .axes) (v := p.b) (by simp [sr2LProductLog])
  have g2 := h.guard (tag := .axes) (v := p.u) (by simp [sr2LProductLog])
  have g3 := h.guard (tag := .axes) (v := p.l - p.u) (by simp [sr2LProductLog])
  have g4 := h.guard (tag := .axes) (v := p.c - p.u) (by simp [sr2LProductLog])
  have g5 := h.guard (tag := .axes) (v := p.s.X + p.k - p.d) (by simp [sr2LProductLog])
  have hid' : p.b + p.w + p.l + p.c = p.s.R + p.s.A + p.s.B - p.s.X - p.k := hid
  cases hd : p.isDense with
  | true =>
    have g6 := h.guard (tag := .dense) (v := p.bound - p.dense) (by simp [sr2LProductLog, hd])
    refine ⟨hid', g1, g2, g3, g4, g5, ?_, Or.inl ⟨hd, ?_⟩⟩
    · simp only [sr2LPrice, hd, ite_true]; linarith
    · simp only [srDenseValid, Bool.and_eq_true, decide_eq_true_eq, le_min_iff]
      exact ⟨by linarith, by linarith, by linarith⟩
  | false =>
    cases hg : p.gate with
    | none =>
      have := h.req (tag := .missingPrice) (b := false) (by simp [sr2LProductLog, hd, hg])
      exact absurd this (by decide)
    | some g =>
      have s1 := h.guard (tag := .sparse) (v := g.r - g.loss) (by simp [sr2LProductLog, hd, hg])
      have s2 := h.guard (tag := .sparse) (v := g.middle - g.loss)
        (by simp [sr2LProductLog, hd, hg])
      have s3 := h.guard (tag := .sparse) (v := g.loss) (by simp [sr2LProductLog, hd, hg])
      have s4 := h.guard (tag := .sparse) (v := p.u - g.middle) (by simp [sr2LProductLog, hd, hg])
      have s5 := h.guard (tag := .sparse) (v := p.bound - p.alloc)
        (by simp [sr2LProductLog, hd, hg])
      have s6 := h.req (tag := .sparseOutput) (b := decide (g.r ≤ p.l) && decide (p.l + p.c ≤ p.alloc))
        (by simp [sr2LProductLog, hd, hg])
      have s7 := h.req (tag := .missingPrice) (b := g.fan != .absent)
        (by simp [sr2LProductLog, hd, hg])
      simp only [Bool.and_eq_true, decide_eq_true_eq] at s6
      simp only [bne_iff_ne, ne_eq] at s7
      refine ⟨hid', g1, g2, g3, g4, g5, ?_, Or.inr ⟨hd, g, hg, ?_, s7, s6.2, ?_⟩⟩
      · simp only [sr2LPrice, hd, Bool.false_eq_true, ite_false]; linarith
      · exact sr2LS_axes_valid (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) s6.1 s6.2
      · intro a ha
        exact h.bill (tag := .primary) (by simp [sr2LProductLog, hd, hg, ha])

namespace Sr2ProductOK

variable {σ κ : ℚ} {p : Sr2ProductRec}

/-- The product budget (1)/(7): `B* + w + π + σ ≤ F − d`. -/
theorem budget_le (h : Sr2ProductOK σ κ p) : p.b + p.w + sr2LPrice p + σ ≤ p.F - p.d := by
  have := h.ident; have := h.price_le
  simp only [Sr2ProductRec.F, Sr2ProductRec.bound] at *
  linarith


/-- Dense case over the reals: `B* + w + matrixCurve(L, W, C) + σ ≤ F − d`. -/
theorem budget_dense_real (h : Sr2ProductOK σ κ p) (hd : p.isDense = true) :
    ((p.b + p.w : ℚ) : ℝ) + matrixCurve (p.l : ℝ) (p.u : ℝ) (p.c : ℝ) + (σ : ℝ) ≤
      ((p.F - p.d : ℚ) : ℝ) := by
  have hv : srDenseValid p.l p.u p.c = true := by
    rcases h.kind with ⟨_, hv⟩ | ⟨hd', _⟩
    · exact hv
    · rw [hd] at hd'; exact absurd hd' (by decide)
  rw [← (srDense_eq_matrixCurve hv).1]
  have hb := h.budget_le
  simp only [sr2LPrice, hd, ite_true, Sr2ProductRec.dense] at hb
  exact_mod_cast hb

/-- Sparse case: the gate, its valid axes and `C · a.price + σ ≤ bound`, i.e. `B* + w + C·π + σ ≤
F − d` with `π = (p.axes g).price`. -/
theorem sparse (h : Sr2ProductOK σ κ p) (hσ : 0 < σ) (hd : p.isDense = false) :
    ∃ g, p.gate = some g ∧ (p.axes g).Valid ∧ g.fan ≠ .absent ∧
      p.c * (p.axes g).price = p.alloc ∧ p.b + p.w + p.c * (p.axes g).price + σ ≤ p.F - p.d := by
  rcases h.kind with ⟨hd', _⟩ | ⟨_, g, hg, hv, hf, _, _⟩
  · rw [hd] at hd'; exact absurd hd' (by decide)
  have hc : 0 < p.c := by have := h.u_pos; have := h.u_lt_c; linarith
  have he : p.c * (p.axes g).price = p.alloc := by
    simp only [Sr2ProductRec.axes]; field_simp
  refine ⟨g, hg, hv, hf, he, ?_⟩
  have hb := h.budget_le
  simp only [sr2LPrice, hd, Bool.false_eq_true, ite_false] at hb
  rw [he]; exact hb

end Sr2ProductOK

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
# Shared-rows ledger soundness at 2.8532298: record closure of the log (W3, `ModSr2LedgerSoundWF`)

The checker emits *records* (`.product`, `.state`, `.affine`) for its consumers next to the
claims that certify them. This file proves that every record of `sr2LLog C` sits inside the
sub-log that generated it (`Sr2LWF`, "record closure"), so a passing log certifies every record:

* `sr2LS_products_ok` : every `.product p` of a passing closed log has `Sr2ProductOK`;
* `sr2LS_states_ok`   : every `.state r` has `Sr2StateInv` (concise §6);
* `sr2LS_affines_ok`  : every `.affine r` comes from a passing `sr2LAffineLog` with
  `r.gains = sr2LGains r.aff r.powers` (the input of W17's `sr2MomLedger_affine_sound`).

For the certificate (`srCert2_checkM`): `sr2LS_cert_ok`, `sr2LS_cert_products`,
`sr2LS_cert_states`, `sr2LS_cert_affines`, `sr2LS_cert_priceCalls` (every sparse price call of
W19/W24 has valid axes and a witness).
-/

namespace APSPResearch.Modular.SharedRows

/-- Whether an entry is a record that needs a generator. -/
def sr2LIsRec : Sr2Entry → Bool
  | .product _ => true
  | .state _ => true
  | .affine _ => true
  | .guard _ _ => false
  | .req _ _ => false
  | .bill _ _ => false
  | .chi _ _ _ _ => false
  | .comparison _ _ _ _ => false
  | .note _ => false

/-- The generating sub-log of a record is an infix of `log`. -/
def Sr2LGen (log : List Sr2Entry) : Sr2Entry → Prop
  | .product p => sr2LProductLog p <:+: log
  | .state r => sr2LStateLog r.s r.parent r.w r.d r.k r.t <:+: log
  | .affine r => (∃ (s : Sr2Lists) (parent w d : ℚ) (price : Option ℚ),
      sr2LAffineLog s parent w d r.aff r.powers price <:+: log) ∧
      r.gains = sr2LGains r.aff r.powers
  | _ => True

/-- Record closure: every record of `log` has its generator inside `log`. -/
structure Sr2LWF (log : List Sr2Entry) : Prop where
  gen : ∀ e ∈ log, Sr2LGen log e

theorem sr2LGen_mono {l l' : List Sr2Entry} (hi : l <:+: l') {e : Sr2Entry} (h : Sr2LGen l e) :
    Sr2LGen l' e := by
  cases e with
  | product p => exact h.trans hi
  | state r => exact h.trans hi
  | affine r =>
    obtain ⟨⟨s, pa, w, d, pr, h1⟩, h2⟩ := h
    exact ⟨⟨s, pa, w, d, pr, h1.trans hi⟩, h2⟩
  | _ => trivial

theorem sr2LWF_append {l₁ l₂ : List Sr2Entry} (h₁ : Sr2LWF l₁) (h₂ : Sr2LWF l₂) :
    Sr2LWF (l₁ ++ l₂) := by
  refine ⟨fun e he => ?_⟩
  rcases List.mem_append.1 he with he | he
  · exact sr2LGen_mono (List.prefix_append _ _).isInfix (h₁.gen e he)
  · exact sr2LGen_mono (List.suffix_append _ _).isInfix (h₂.gen e he)

theorem sr2LWF_plain {l : List Sr2Entry} (h : ∀ e ∈ l, sr2LIsRec e = false) : Sr2LWF l := by
  refine ⟨fun e he => ?_⟩
  have := h e he
  cases e <;> trivial

theorem sr2LWF_nil : Sr2LWF [] := ⟨fun _ h => absurd h List.not_mem_nil⟩

theorem sr2LWF_stateLog (s : Sr2Lists) (parent w d k t : ℚ) :
    Sr2LWF (sr2LStateLog s parent w d k t) := by
  refine ⟨fun e he => ?_⟩
  simp only [sr2LStateLog, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | trivial | exact List.infix_refl _

theorem sr2LWF_productLog (p : Sr2ProductRec) : Sr2LWF (sr2LProductLog p) := by
  refine ⟨fun e he => ?_⟩
  have key : ∀ q, Sr2Entry.product q ∈ sr2LProductLog p → q = p := by
    intro q hq
    unfold sr2LProductLog at hq
    split at hq
    · simpa using hq
    · split at hq
      · simp at hq
      · split at hq <;> simpa using hq
  have hs : ∀ r, Sr2Entry.state r ∉ sr2LProductLog p := by
    intro r hr
    unfold sr2LProductLog at hr
    split at hr
    · simp at hr
    · split at hr
      · simp at hr
      · split at hr <;> simp at hr
  have ha : ∀ r, Sr2Entry.affine r ∉ sr2LProductLog p := by
    intro r hr
    unfold sr2LProductLog at hr
    split at hr
    · simp at hr
    · split at hr
      · simp at hr
      · split at hr <;> simp at hr
  cases e with
  | product q => rw [key q he]; exact List.infix_refl _
  | state r => exact absurd he (hs r)
  | affine r => exact absurd he (ha r)
  | _ => trivial

/-- Generic: closed prefix plus a tail whose records are generated by the whole log. -/
theorem sr2LWF_of_tail {pre tail : List Sr2Entry} (hpre : Sr2LWF pre)
    (htail : ∀ e ∈ tail, Sr2LGen (pre ++ tail) e) : Sr2LWF (pre ++ tail) := by
  refine ⟨fun e he => ?_⟩
  rcases List.mem_append.1 he with he | he
  · exact sr2LGen_mono (List.prefix_append _ _).isInfix (hpre.gen e he)
  · exact htail e he

theorem sr2LWF_affineLog (s : Sr2Lists) (parent w d : ℚ) (a : Sr2Affine) (powers : ℚ × ℚ)
    (price : Option ℚ) : Sr2LWF (sr2LAffineLog s parent w d a powers price) := by
  unfold sr2LAffineLog
  refine sr2LWF_of_tail (sr2LWF_append (sr2LWF_append (sr2LWF_stateLog _ _ _ _ _ _)
    (sr2LWF_plain (by simp [sr2LIsRec]))) (sr2LWF_productLog _)) ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · trivial
  · exact ⟨⟨s, parent, w, d, price, by unfold sr2LAffineLog; exact List.infix_refl _⟩, rfl⟩

theorem sr2LWF_visibleLog (s : Sr2Lists) (parent w d : ℚ) (v : Sr2Word) (loss : Option ℚ) :
    Sr2LWF (sr2LVisibleLog s parent w d v loss) := by
  unfold sr2LVisibleLog
  refine sr2LWF_append (sr2LWF_append (sr2LWF_append (sr2LWF_stateLog _ _ _ _ _ _)
    (sr2LWF_plain (by simp [sr2LIsRec]))) ?_) (sr2LWF_plain (by simp [sr2LIsRec]))
  split
  · exact sr2LWF_productLog _
  · exact sr2LWF_append (sr2LWF_plain (by simp [sr2LIsRec])) (sr2LWF_productLog _)

theorem sr2LWF_finishLog (s : Sr2Lists) (w ell : ℚ) (term : Sr2Terminal) :
    Sr2LWF (sr2LFinishLog s w ell term) := by
  unfold sr2LFinishLog
  refine sr2LWF_append (sr2LWF_append ?_ (sr2LWF_visibleLog ..)) (sr2LWF_visibleLog ..)
  split <;> exact sr2LWF_plain (by simp [sr2LIsRec])

theorem sr2LWF_pointsLog (s : Sr2Lists) (k w : ℚ) :
    ∀ l : List (ℚ × ℚ × Sr2Word), Sr2LWF (sr2LPointsLog s k w l)
  | [] => sr2LWF_nil
  | (g, b, v) :: rest => by
    unfold sr2LPointsLog
    exact sr2LWF_append (sr2LWF_visibleLog ..) (sr2LWF_pointsLog s k w rest)

theorem sr2LWF_segmentLog (s : Sr2Lists) (parent d : ℚ) (term : Sr2Term) (word : Sr2SegWord)
    (inner : Sr2Inner) : Sr2LWF (sr2LSegmentLog s parent d term word inner) := by
  unfold sr2LSegmentLog
  split
  · exact sr2LWF_visibleLog ..
  · exact sr2LWF_append (sr2LWF_append (sr2LWF_plain (by simp [sr2LIsRec]))
      (sr2LWF_visibleLog ..)) (sr2LWF_finishLog ..)
  · refine sr2LWF_append (sr2LWF_append (sr2LWF_append (sr2LWF_append (sr2LWF_append
      (sr2LWF_stateLog ..) (sr2LWF_plain (by simp [sr2LIsRec]))) (sr2LWF_productLog _)) ?_)
      (sr2LWF_plain (by simp [sr2LIsRec]))) (sr2LWF_pointsLog ..)
    split <;> exact sr2LWF_plain (by simp [sr2LIsRec])
  · exact sr2LWF_append (sr2LWF_append (sr2LWF_append (sr2LWF_append
      (sr2LWF_plain (by simp [sr2LIsRec])) (sr2LWF_affineLog ..))
      (sr2LWF_plain (by simp [sr2LIsRec]))) (sr2LWF_visibleLog ..)) (sr2LWF_visibleLog ..)
  · exact sr2LWF_plain (by simp [sr2LIsRec])

theorem sr2LWF_segsLog (s : Sr2Lists) (row : Sr2TurnAnchor) (powers : ℚ × ℚ) (inner : Sr2Inner) :
    ∀ l, Sr2LWF (sr2LSegsLog s row powers inner l)
  | [] => sr2LWF_nil
  | (l, r, mode, (w0, w1)) :: rest => by
    unfold sr2LSegsLog
    exact sr2LWF_append (sr2LWF_append (sr2LWF_append (sr2LWF_plain (by simp [sr2LIsRec]))
      (sr2LWF_segmentLog ..)) (sr2LWF_segmentLog ..)) (sr2LWF_segsLog s row powers inner rest)

theorem sr2LWF_turnLog (pc : ℚ) (s : Sr2Lists) (row : Sr2TurnAnchor) (powers : ℚ × ℚ)
    (branches : List Sr2Mode) (inner : Sr2Inner) :
    Sr2LWF (sr2LTurnLog pc s row powers branches inner) := by
  unfold sr2LTurnLog
  exact sr2LWF_append (sr2LWF_append (sr2LWF_affineLog ..)
    (sr2LWF_plain (by simp [sr2LIsRec]))) (sr2LWF_segsLog ..)

theorem sr2LWF_gridRowsLog (s : Sr2Lists) (w k share cut ell cap : ℚ) :
    ∀ (prev : Option (ℚ × ℚ)) (vs : List Sr2Vertex) (lines : List (ℚ × ℚ)),
      Sr2LWF (sr2LGridRowsLog s w k share cut ell cap prev vs lines)
  | _, [], _ => sr2LWF_nil
  | prev, v :: vs, lines => by
    unfold sr2LGridRowsLog
    exact sr2LWF_append (sr2LWF_append (sr2LWF_visibleLog ..)
      (sr2LWF_plain (by simp [sr2LIsRec]))) (sr2LWF_gridRowsLog s w k share cut ell cap _ vs _)

theorem sr2LWF_scoreLogs (sc : Sr2Score) (l : List ℚ) : Sr2LWF (l.flatMap sc.log) := by
  apply sr2LWF_plain
  intro e he
  simp only [List.mem_flatMap] at he
  obtain ⟨u, _, he⟩ := he
  unfold Sr2Score.log at he
  split at he <;> simp at he <;> rcases he with rfl | rfl <;> rfl

theorem sr2LWF_gridLog (s : Sr2Lists) (w d : ℚ) (br : Sr2Branch) (k share cut penalty : ℚ)
    (score : Sr2Score) : Sr2LWF (sr2LGridLog s w d br k share cut penalty score) := by
  unfold sr2LGridLog
  refine sr2LWF_append (sr2LWF_append (sr2LWF_append (sr2LWF_append (sr2LWF_append
    (sr2LWF_append (sr2LWF_plain (by simp [sr2LIsRec])) (sr2LWF_finishLog ..)) ?_)
    (sr2LWF_plain (by simp [sr2LIsRec]))) (sr2LWF_scoreLogs ..))
    (sr2LWF_plain (by simp [sr2LIsRec]))) (sr2LWF_gridRowsLog ..)
  split <;> exact sr2LWF_plain (by simp [sr2LIsRec])

theorem sr2LWF_highLog (pc : ℚ) (s : Sr2Lists) (row : Sr2HighAnchor) (grouped : Bool) :
    Sr2LWF (sr2LHighLog pc s row grouped) := by
  unfold sr2LHighLog
  refine sr2LWF_append (sr2LWF_append (sr2LWF_append (sr2LWF_append (sr2LWF_stateLog ..)
    (sr2LWF_plain (by simp [sr2LIsRec]))) (sr2LWF_productLog _)) ?_) (sr2LWF_gridLog ..)
  split
  · split
    · exact sr2LWF_gridLog ..
    · exact sr2LWF_plain (by simp [sr2LIsRec])
  · exact sr2LWF_nil

theorem sr2LWF_anchorLog (C : SrCert2) (k : Sr2FamilyKind) (side : Bool) :
    Sr2LWF (sr2LAnchorLog C k side) := by
  unfold sr2LAnchorLog
  split
  · exact sr2LWF_append (sr2LWF_plain (by simp [sr2LAnchorHdr, sr2LIsRec]))
      (sr2LWF_turnLog ..)
  · exact sr2LWF_append (sr2LWF_plain (by simp [sr2LAnchorHdr, sr2LIsRec]))
      (sr2LWF_highLog ..)
  · exact sr2LWF_append (sr2LWF_plain (by simp [sr2LAnchorHdr, sr2LIsRec]))
      (sr2LWF_highLog ..)

theorem sr2LWF_familiesLog (C : SrCert2) :
    ∀ (lo : ℚ) (fams : List Sr2Family), Sr2LWF (sr2LFamiliesLog C lo fams)
  | _, [] => sr2LWF_nil
  | lo, f :: rest => by
    unfold sr2LFamiliesLog sr2LFamilyLog
    exact sr2LWF_append (sr2LWF_append (sr2LWF_append (sr2LWF_anchorLog ..)
      (sr2LWF_anchorLog ..)) (sr2LWF_plain (by simp [sr2LCoverLog, sr2LIsRec])))
      (sr2LWF_familiesLog C f.stop rest)

theorem sr2LWF_momentLog (C : SrCert2) (checks : List (ℚ × ℚ)) (lo u gain : ℚ) :
    Sr2LWF (sr2LMomentLog C checks lo u gain) := by
  apply sr2LWF_plain
  intro e he
  simp only [sr2LMomentLog, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨_, _, rfl | rfl⟩ | rfl <;> rfl

theorem sr2LWF_rootLog (C : SrCert2) : Sr2LWF (sr2LRootLog C) := by
  unfold sr2LRootLog
  exact sr2LWF_append (sr2LWF_append (sr2LWF_append (sr2LWF_plain (by simp [sr2LIsRec]))
    (sr2LWF_affineLog ..)) (sr2LWF_momentLog ..)) (sr2LWF_momentLog ..)

/-- The full replay log is record-closed. -/
theorem sr2LWF_log (C : SrCert2) : Sr2LWF (sr2LLog C) := by
  unfold sr2LLog
  exact sr2LWF_append (sr2LWF_append (sr2LWF_plain (by simp [sr2LModelLog, sr2LIsRec]))
    (sr2LWF_familiesLog ..)) (sr2LWF_rootLog C)

/-! ## Records of passing closed logs -/

theorem sr2LS_products_ok {σ κ : ℚ} (hσ : 0 < σ) {log : List Sr2Entry} (hw : Sr2LWF log)
    (h : Sr2LOk σ κ log) {p : Sr2ProductRec} (hp : Sr2Entry.product p ∈ log) :
    Sr2ProductOK σ κ p :=
  sr2LS_product_sound hσ (h.of_infix (hw.gen _ hp))

theorem sr2LS_states_ok {σ κ : ℚ} {log : List Sr2Entry} (hw : Sr2LWF log)
    (h : Sr2LOk σ κ log) {r : Sr2StateRec} (hr : Sr2Entry.state r ∈ log) :
    Sr2StateInv σ r.s r.parent r.w r.d r.k r.t :=
  sr2LS_state_sound (h.of_infix (hw.gen _ hr))

theorem sr2LS_affines_ok {σ κ : ℚ} {log : List Sr2Entry} (hw : Sr2LWF log)
    (h : Sr2LOk σ κ log) {r : Sr2AffineRec} (hr : Sr2Entry.affine r ∈ log) :
    (∃ (s : Sr2Lists) (parent w d : ℚ) (price : Option ℚ),
      Sr2LOk σ κ (sr2LAffineLog s parent w d r.aff r.powers price)) ∧
    r.gains = sr2LGains r.aff r.powers := by
  obtain ⟨⟨s, pa, w, d, pr, hi⟩, hg⟩ := hw.gen _ hr
  exact ⟨⟨s, pa, w, d, pr, h.of_infix hi⟩, hg⟩

theorem sr2LS_mem_products {log : List Sr2Entry} {p : Sr2ProductRec}
    (hp : p ∈ sr2LProducts log) : Sr2Entry.product p ∈ log := by
  unfold sr2LProducts at hp
  obtain ⟨e, he, hep⟩ := List.mem_filterMap.1 hp
  cases e <;> simp at hep
  subst hep; exact he

theorem sr2LS_mem_states {log : List Sr2Entry} {r : Sr2StateRec}
    (hr : r ∈ sr2LStates log) : Sr2Entry.state r ∈ log := by
  unfold sr2LStates at hr
  obtain ⟨e, he, hep⟩ := List.mem_filterMap.1 hr
  cases e <;> simp at hep
  subst hep; exact he

theorem sr2LS_mem_affines {log : List Sr2Entry} {r : Sr2AffineRec}
    (hr : r ∈ sr2LAffines log) : Sr2Entry.affine r ∈ log := by
  unfold sr2LAffines at hr
  obtain ⟨e, he, hep⟩ := List.mem_filterMap.1 hr
  cases e <;> simp at hep
  subst hep; exact he

/-! ## The certificate -/

theorem sr2LS_cert_ok : Sr2LOk sr2LSlack sr2LBillCap (sr2LLog srCert2) :=
  sr2LOk_iff_all.2 srCert2_checkM

/-- Every product of the certificate is sound (identity, axes, price (7) with slack `1e-9`). -/
theorem sr2LS_cert_products :
    ∀ p ∈ sr2LProducts (sr2LLog srCert2), Sr2ProductOK sr2LSlack sr2LBillCap p :=
  fun _ hp => sr2LS_products_ok sr2LSlack_pos (sr2LWF_log _) sr2LS_cert_ok
    (sr2LS_mem_products hp)

/-- Every list state of the certificate satisfies the setup estimate (concise §6). -/
theorem sr2LS_cert_states :
    ∀ r ∈ sr2LStates (sr2LLog srCert2), Sr2StateInv sr2LSlack r.s r.parent r.w r.d r.k r.t :=
  fun _ hr => sr2LS_states_ok (sr2LWF_log _) sr2LS_cert_ok (sr2LS_mem_states hr)

/-- Every affine layout of the certificate comes from a passing `sr2LAffineLog` (in the plain
form consumed by W17's `sr2MomLedger_affine_sound`) and records its checker gains. -/
theorem sr2LS_cert_affines :
    ∀ r ∈ sr2LAffines (sr2LLog srCert2),
      (∃ (s : Sr2Lists) (parent w d : ℚ) (price : Option ℚ),
        (sr2LAffineLog s parent w d r.aff r.powers price).all (sr2LEntryOk srCert2.target) =
          true) ∧
      r.gains = sr2LGains r.aff r.powers := by
  intro r hr
  obtain ⟨⟨s, pa, w, d, pr, h⟩, hg⟩ :=
    sr2LS_affines_ok (sr2LWF_log _) sr2LS_cert_ok (sr2LS_mem_affines hr)
  exact ⟨⟨s, pa, w, d, pr, h.plain sr2LSlack_pos (by decide +kernel)⟩, hg⟩

/-- Every sparse price call (W19 six-cone, W24 cap) has valid axes and a witness. -/
theorem sr2LS_cert_priceCalls :
    ∀ c ∈ sr2LPriceCalls (sr2LLog srCert2), c.1.Valid ∧ c.2 ≠ .absent := by
  intro c hc
  unfold sr2LPriceCalls at hc
  obtain ⟨p, hp, hpc⟩ := List.mem_filterMap.1 hc
  have hok := sr2LS_cert_products p hp
  cases hd : p.isDense
  · obtain ⟨g, hg, hv, hf, _, _⟩ := hok.sparse sr2LSlack_pos hd
    simp only [hd, ite_false, hg, Option.map_some, Option.some.injEq,
      Bool.false_eq_true] at hpc
    subst hpc
    exact ⟨hv, hf⟩
  · simp [hd] at hpc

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
# Affine moments: distinct frames by tilting (`ModSr2LayAffineKindMomSep`)

For a nonnegative site factor
`θ i j` (the orientation mean at a site of fixed type `i` meeting type `j`) and positive tilts
`Y j`, with `n = |ι|`,

  `(1/n!) Σ_σ Π_p θ (d p) (d (σ p)) ≤ (n+1)^{|κ|} · Π_p (Σ_j θ (d p) j · (c_j/n) · Y_j) / Y_{d p}`.

1. `Π_p w(d(σ p)) = Π_p w(d p)` for every weight `w`, so the tilt `w_j = c_j Y_j` can be inserted.
2. The fibres of `σ ↦ d ∘ σ` have at most `Π_j c_j!` elements (the stabilizer of `d`), so the sum
   over `σ` is at most `Π_j c_j!` times the sum over all maps `r : ι → κ`, which factorizes.
3. Multinomial: `n^n Π_j c_j! ≤ (n+1)^{|κ|} n! Π_j c_j^{c_j}`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

section Generic

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Number of positions of type `j`. -/
def sr2lkmCnt (d : ι → κ) (j : κ) : ℕ := (univ.filter fun p => d p = j).card

theorem sr2lkmCnt_sum (d : ι → κ) : ∑ j, sr2lkmCnt d j = Fintype.card ι := by
  unfold sr2lkmCnt
  rw [← Finset.card_eq_sum_card_fiberwise (f := d) (s := univ) (t := univ) (fun _ _ => mem_univ _),
    card_univ]

theorem sr2lkmCnt_pos (d : ι → κ) (p : ι) : 0 < sr2lkmCnt d (d p) :=
  Finset.card_pos.mpr ⟨p, by simp⟩

/-- A product over positions of a function of the type is a product of powers of the counts. -/
theorem sr2lkm_prod_type {M : Type*} [CommMonoid M] (d : ι → κ) (w : κ → M) :
    ∏ p, w (d p) = ∏ j, w j ^ sr2lkmCnt d j := by
  rw [← Finset.prod_fiberwise (s := univ) (g := d) (f := fun p => w (d p))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2]), prod_const]
  rfl

/-- Step 1: reindexing by `σ`. -/
theorem sr2lkm_prod_perm {M : Type*} [CommMonoid M] (d : ι → κ) (w : κ → M) (σ : Equiv.Perm ι) :
    ∏ p, w (d (σ p)) = ∏ p, w (d p) :=
  Equiv.prod_comp σ (fun p => w (d p))

/-- Step 2: fibres of `σ ↦ d ∘ σ` are at most the stabilizer. -/
theorem sr2lkm_fiber_card_le (d : ι → κ) (r : ι → κ) :
    (univ.filter fun σ : Equiv.Perm ι => d ∘ σ = r).card ≤ ∏ j, (sr2lkmCnt d j).factorial := by
  rcases (univ.filter fun σ : Equiv.Perm ι => d ∘ σ = r).eq_empty_or_nonempty with h | ⟨σ0, hσ0⟩
  · rw [h, card_empty]; exact Nat.zero_le _
  · have hσ0' : d ∘ σ0 = r := (mem_filter.mp hσ0).2
    have hstab : Fintype.card {g : Equiv.Perm ι // d ∘ g = d} = ∏ j, (sr2lkmCnt d j).factorial := by
      rw [DomMulAct.stabilizer_card]
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      unfold sr2lkmCnt
      rw [Fintype.card_subtype]
    rw [← hstab, ← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun σ => ⟨σ.1 * σ0⁻¹, ?_⟩) ?_
    · have h1 : d ∘ σ.1 = r := (mem_filter.mp σ.2).2
      funext p
      simp only [Function.comp_apply, Equiv.Perm.coe_mul]
      have := congrFun h1 (σ0⁻¹ p)
      have h2 := congrFun hσ0' (σ0⁻¹ p)
      simp only [Function.comp_apply] at this h2
      rw [this, ← h2]; simp
    · intro a b hab
      simp only [Subtype.mk.injEq, mul_left_inj] at hab
      exact Subtype.ext hab

/-- Step 2': a nonnegative function of `d ∘ σ` summed over permutations is at most the stabilizer
size times its sum over all maps. -/
theorem sr2lkm_perm_sum_le_all (d : ι → κ) (H : (ι → κ) → ℝ) (hH : ∀ r, 0 ≤ H r) :
    ∑ σ : Equiv.Perm ι, H (d ∘ σ) ≤ (∏ j, (sr2lkmCnt d j).factorial : ℕ) * ∑ r : ι → κ, H r := by
  rw [← Finset.sum_fiberwise (s := univ) (g := fun σ : Equiv.Perm ι => d ∘ σ)
    (f := fun σ => H (d ∘ σ)), Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.sum_congr rfl (fun σ hσ => by rw [(mem_filter.mp hσ).2]), sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast sr2lkm_fiber_card_le d r) (hH r)

/-- Per-coordinate maximum of `c^v / v!` at `v = c`, in `ℕ`. -/
theorem sr2lkm_pow_fact_le (c v : ℕ) : c ^ v * c.factorial ≤ v.factorial * c ^ c := by
  rcases le_total v c with hvc | hcv
  · -- `c! = v! · c.descFactorial (c - v) ≤ v! · c^(c - v)`
    have h1 : (c - (c - v)).factorial * c.descFactorial (c - v) = c.factorial :=
      Nat.factorial_mul_descFactorial (Nat.sub_le c v)
    rw [Nat.sub_sub_self hvc] at h1
    have h2 : c.descFactorial (c - v) ≤ c ^ (c - v) := Nat.descFactorial_le_pow c (c - v)
    have h3 : c ^ c = c ^ v * c ^ (c - v) := by rw [← pow_add, Nat.add_sub_cancel' hvc]
    rw [← h1, h3]
    calc c ^ v * (v.factorial * c.descFactorial (c - v))
        = v.factorial * (c ^ v * c.descFactorial (c - v)) := by ring
      _ ≤ v.factorial * (c ^ v * c ^ (c - v)) := by gcongr
  · have h1 : c.factorial * c ^ (v - c) ≤ v.factorial := Nat.factorial_mul_pow_sub_le_factorial hcv
    have h3 : c ^ v = c ^ c * c ^ (v - c) := by rw [← pow_add, Nat.add_sub_cancel' hcv]
    rw [h3]
    calc c ^ c * c ^ (v - c) * c.factorial = (c.factorial * c ^ (v - c)) * c ^ c := by ring
      _ ≤ v.factorial * c ^ c := by gcongr

/-- Step 3 (**multinomial bound**): `n^n Π_j c_j! ≤ (n+1)^{|κ|} n! Π_j c_j^{c_j}` for any counts
`c` with sum `n`. -/
theorem sr2lkm_multinomial_le (c : κ → ℕ) :
    (∑ j, c j) ^ (∑ j, c j) * ∏ j, (c j).factorial ≤
      ((∑ j, c j) + 1) ^ Fintype.card κ * ((∑ j, c j).factorial * ∏ j, c j ^ c j) := by
  set n := ∑ j, c j with hn
  rw [Finset.sum_pow_eq_sum_piAntidiag univ c n, Finset.sum_mul]
  have hterm : ∀ v ∈ piAntidiag univ n,
      Nat.multinomial univ v * (∏ j, c j ^ v j) * ∏ j, (c j).factorial ≤
        n.factorial * ∏ j, c j ^ c j := by
    intro v hv
    have hsum : ∑ j, v j = n := (mem_piAntidiag.mp hv).1
    have hspec := Nat.multinomial_spec univ v
    rw [hsum] at hspec
    -- multiply both sides by `Π v_j!`
    have hpos : 0 < ∏ j, (v j).factorial := Finset.prod_pos fun j _ => Nat.factorial_pos _
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (∏ j, (v j).factorial) * (Nat.multinomial univ v * (∏ j, c j ^ v j) * ∏ j, (c j).factorial)
        = ((∏ j, (v j).factorial) * Nat.multinomial univ v) *
            ∏ j, (c j ^ v j * (c j).factorial) := by rw [Finset.prod_mul_distrib]; ring
      _ = n.factorial * ∏ j, (c j ^ v j * (c j).factorial) := by rw [hspec]
      _ ≤ n.factorial * ∏ j, ((v j).factorial * c j ^ c j) := by
          exact Nat.mul_le_mul_left _ (Finset.prod_le_prod' fun j _ => sr2lkm_pow_fact_le (c j) (v j))
      _ = (∏ j, (v j).factorial) * (n.factorial * ∏ j, c j ^ c j) := by
          rw [Finset.prod_mul_distrib]; ring
  simp only [Nat.cast_id]
  calc ∑ v ∈ piAntidiag univ n, Nat.multinomial univ v * (∏ j, c j ^ v j) * ∏ j, (c j).factorial
      ≤ ∑ _v ∈ piAntidiag univ n, n.factorial * ∏ j, c j ^ c j := Finset.sum_le_sum hterm
    _ = (piAntidiag univ n).card * (n.factorial * ∏ j, c j ^ c j) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ (n + 1) ^ Fintype.card κ * (n.factorial * ∏ j, c j ^ c j) := by
        gcongr
        calc (piAntidiag univ n).card ≤ (Fintype.piFinset fun _ : κ => range (n + 1)).card := by
              refine card_le_card fun v hv => ?_
              rw [Fintype.mem_piFinset]
              intro j
              have hsum : ∑ j, v j = n := (mem_piAntidiag.mp hv).1
              have : v j ≤ n := hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
              exact mem_range.mpr (by omega)
          _ = (n + 1) ^ Fintype.card κ := by
              rw [Fintype.card_piFinset, prod_const, card_range, card_univ]

/-- **Distinct-frame tilting bound** (unnormalized): for nonnegative `θ` and positive tilts `Y`,
`Σ_σ Π_p θ (d p) (d (σ p)) ≤ Π_j c_j! · Π_p (Σ_j θ (d p) j c_j Y_j) / (c_{d p} Y_{d p})`. -/
theorem sr2lkm_perm_moment_le (d : ι → κ) (θ : κ → κ → ℝ) (hθ : ∀ i j, 0 ≤ θ i j)
    (Y : κ → ℝ) (hY : ∀ j, 0 < Y j) :
    ∑ σ : Equiv.Perm ι, ∏ p, θ (d p) (d (σ p)) ≤
      (∏ j, (sr2lkmCnt d j).factorial : ℕ) *
        ∏ p, (∑ j, θ (d p) j * ((sr2lkmCnt d j : ℝ) * Y j)) /
          ((sr2lkmCnt d (d p) : ℝ) * Y (d p)) := by
  set w : κ → ℝ := fun j => (sr2lkmCnt d j : ℝ) * Y j with hw
  have hwp : ∀ p, 0 < w (d p) := fun p =>
    mul_pos (by exact_mod_cast sr2lkmCnt_pos d p) (hY _)
  -- insert the tilt
  have htilt : ∀ σ : Equiv.Perm ι, ∏ p, θ (d p) (d (σ p)) =
      ∏ p, θ (d p) (d (σ p)) * w (d (σ p)) / w (d p) := by
    intro σ
    have hW : ∏ p, w (d (σ p)) = ∏ p, w (d p) := sr2lkm_prod_perm d w σ
    have hne : ∏ p, w (d p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => (hwp p).ne'
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hW, mul_div_assoc, div_self hne, mul_one]
  rw [Finset.sum_congr rfl fun σ _ => htilt σ]
  set H : (ι → κ) → ℝ := fun r => ∏ p, θ (d p) (r p) * w (r p) / w (d p) with hH
  have hHnn : ∀ r, 0 ≤ H r := fun r => Finset.prod_nonneg fun p _ =>
    div_nonneg (mul_nonneg (hθ _ _) (mul_nonneg (Nat.cast_nonneg _) (hY _).le)) (hwp p).le
  have h1 := sr2lkm_perm_sum_le_all d H hHnn
  have hall : ∑ r : ι → κ, H r = ∏ p, (∑ j, θ (d p) j * w j) / w (d p) := by
    rw [hH]
    rw [← Fintype.prod_sum (fun p j => θ (d p) j * w j / w (d p))]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Finset.sum_div]
  calc ∑ σ : Equiv.Perm ι, ∏ p, θ (d p) (d (σ p)) * w (d (σ p)) / w (d p)
      = ∑ σ : Equiv.Perm ι, H (d ∘ σ) := rfl
    _ ≤ _ := h1
    _ = _ := by rw [hall]

theorem sr2lkm_perm_mean_le (d : ι → κ) (θ : κ → κ → ℝ) (hθ : ∀ i j, 0 ≤ θ i j)
    (Y : κ → ℝ) (hY : ∀ j, 0 < Y j) :
    (∑ σ : Equiv.Perm ι, ∏ p, θ (d p) (d (σ p))) / ((Fintype.card ι).factorial : ℝ) ≤
      ((Fintype.card ι + 1 : ℕ) : ℝ) ^ Fintype.card κ *
        ∏ p, (∑ j, θ (d p) j * ((sr2lkmCnt d j : ℝ) / (Fintype.card ι : ℝ)) * Y j) / Y (d p) := by
  set n := Fintype.card ι with hn
  set c := sr2lkmCnt d with hc
  have hfact : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rcases Nat.eq_zero_or_pos n with h0 | hnpos
  · -- no positions: both products are empty
    rw [hn] at h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp only [univ_eq_empty, prod_empty, sum_const, card_univ, Fintype.card_perm, h0,
      Nat.factorial_zero, mul_one, zero_add, one_pow, le_refl]
    rw [hn, h0]; norm_num
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hmain := sr2lkm_perm_moment_le d θ hθ Y hY
  -- rewrite the right side of `hmain` as `A · n^n / Π c^c`
  set A : ℝ := ∏ p, (∑ j, θ (d p) j * ((c j : ℝ) / (n : ℝ)) * Y j) / Y (d p) with hA
  have hcp : ∀ p, (0 : ℝ) < (c (d p) : ℝ) := fun p => by exact_mod_cast sr2lkmCnt_pos d p
  have hrw : ∏ p, (∑ j, θ (d p) j * ((c j : ℝ) * Y j)) / ((c (d p) : ℝ) * Y (d p)) =
      A * ∏ p, ((n : ℝ) / (c (d p) : ℝ)) := by
    rw [hA, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hYp := (hY (d p)).ne'
    have hcp' := (hcp p).ne'
    rw [Finset.sum_div, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hcc : ∏ p, ((n : ℝ) / (c (d p) : ℝ)) = (n : ℝ) ^ n / ∏ j, (c j : ℝ) ^ c j := by
    rw [Finset.prod_div_distrib, prod_const, card_univ, ← hn]
    congr 1
    exact sr2lkm_prod_type d (fun j => (c j : ℝ))
  have hmult := sr2lkm_multinomial_le c
  rw [sr2lkmCnt_sum] at hmult
  have hmultR : (n : ℝ) ^ n * (∏ j, (c j).factorial : ℕ) ≤
      ((n + 1 : ℕ) : ℝ) ^ Fintype.card κ * ((n.factorial : ℝ) * ∏ j, (c j : ℝ) ^ c j) := by
    exact_mod_cast hmult
  have hPcc : (0 : ℝ) < ∏ j, (c j : ℝ) ^ c j := by
    refine Finset.prod_pos fun j _ => ?_
    rcases Nat.eq_zero_or_pos (c j) with hz | hz
    · rw [hz, pow_zero]; exact one_pos
    · exact pow_pos (by exact_mod_cast hz) _
  have hAnn : 0 ≤ A := Finset.prod_nonneg fun p _ => div_nonneg
    (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hθ _ _)
      (div_nonneg (Nat.cast_nonneg _) hnR.le)) (hY j).le) (hY _).le
  rw [div_le_iff₀ hfact]
  calc ∑ σ : Equiv.Perm ι, ∏ p, θ (d p) (d (σ p))
      ≤ (∏ j, (c j).factorial : ℕ) * (A * ((n : ℝ) ^ n / ∏ j, (c j : ℝ) ^ c j)) := by
        rw [← hcc, ← hrw]; exact hmain
    _ = A * (((n : ℝ) ^ n * (∏ j, (c j).factorial : ℕ)) / ∏ j, (c j : ℝ) ^ c j) := by ring
    _ ≤ A * ((((n + 1 : ℕ) : ℝ) ^ Fintype.card κ * ((n.factorial : ℝ) * ∏ j, (c j : ℝ) ^ c j)) /
          ∏ j, (c j : ℝ) ^ c j) := by gcongr
    _ = ((n + 1 : ℕ) : ℝ) ^ Fintype.card κ * A * (n.factorial : ℝ) := by
        field_simp

end Generic

end APSPResearch.Modular.SharedRows

end
end

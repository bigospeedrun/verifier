module

public import Submission.M104
public import Submission.M119
public import Submission.M13
public import Submission.M162
public import Submission.M205
public import Submission.M206
public import Submission.M276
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
# W21 cap final (part 2): certified tree ⇒ no price violation (ModSr2CapFinal)

The analog of `srContact_sharePrice_le` / `srContact_incRank_le` (ModSrContactBridge) for a cap
tree.

* `Sr2CFPtOK a z`: at the spectral point `z`, every Zhou placement with these sides has a share
  placement with price `≤ a.price` (the conclusion of `sr2CS2_point` / `sr2Bst_point`).
* `Sr2CFGood a z`: the dense test, the (B.5) mass test, or `Sr2CFPtOK a z`.
* `sr2CF_sharePrice_le`: `(∀ z > 0, Sr2CFGood a z)` ⇒ every Zhou placement has a share placement
  with price `≤ a.price`; `sr2CF_priceOK`: the same ⇒ `Sr2PriceOK a`.
* `Sr2CFLeafOK gs st a` (the **remaining per-leaf facts**, as one hypothesis):
  * `ord`: at a point of an `ord` cone (`ordinaryAt gs C`), `Sr2CFGood a z`;
  * `cover`: at a point `z` where every simplex direction `ℓ` lies in the hull of a certified
    group at a node containing `z` (`Sr2CFGroupAt`, the outcome of `sr2CF_cover`),
    `Sr2CFPtOK a z` (CapReal's `sr2CR_*` + Boost's `sr2Bst_point` through `Sr2CapPtMix`).
* `sr2CF_tree_priceOK` (**item 4**): `CapTreeCert … → a.Valid → Sr2CFLeafOK gs st a →
  Sr2PriceOK a`.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open Sr2Cap

section Sr2CFFinal

/-- No price violation at the spectral point `z` (every Zhou placement with sides `s(z)`). -/
def Sr2CFPtOK (a : IncAxes) (z₀ z₁ z₂ : ℝ) : Prop :=
  ∀ {fr : FiniteTensorClass ℂ →+* ℝ} (Z : ZhouPlacement fr),
    dist Z.A Z.B = fs z₀ z₁ z₂ z₁ → dist Z.A Z.C = fs z₀ z₁ z₂ z₂ →
    dist Z.B Z.C ≤ fs z₀ z₁ z₂ z₀ → ∃ U : Z.X, sharePrice Z.h Z.A Z.B Z.C U a ≤ a.price

/-- The per-point alternatives: dense, (B.5) masses, or a point certificate. -/
def Sr2CFGood (a : IncAxes) (z₀ z₁ z₂ : ℝ) : Prop :=
  0 ≤ fDense z₀ z₁ z₂ a ∨
    (0 ≤ fJ z₀ z₁ z₂ a ∧ ∃ m₀ m₁ m₂ : ℝ, 0 < m₀ ∧ 0 < m₁ ∧ 0 < m₂ ∧
      0 ≤ fMass z₀ z₁ z₂ a m₀ m₁ m₂) ∨
    Sr2CFPtOK a z₀ z₁ z₂


/-- **No price violation** (drop-in for `srContact_sharePrice_le`). -/
theorem sr2CF_sharePrice_le (a : IncAxes) (ha : a.Valid)
    (hok : ∀ z₀ z₁ z₂ : ℝ, 0 < z₀ → 0 < z₁ → 0 < z₂ → Sr2CFGood a z₀ z₁ z₂)
    {f : FiniteTensorClass ℂ →+* ℝ} (Z : ZhouPlacement f) :
    ∃ U : Z.X, sharePrice Z.h Z.A Z.B Z.C U a ≤ a.price := by
  have F := zb_axes_facts a ha
  have P := Z.axioms
  obtain ⟨hAB1, hAC1, hBC1⟩ := zb_side_le_one P
  by_cases hE : dist Z.A Z.B + dist Z.A Z.C ≤ 1 ∨ dist Z.A Z.B + dist Z.B Z.C ≤ 1 ∨
      dist Z.A Z.C + dist Z.B Z.C ≤ 1
  · refine ⟨Z.A, ?_⟩
    rw [zb_share_at_A P]
    exact zb_dense_easy a F _ _ _ dist_nonneg dist_nonneg dist_nonneg hAB1 hAC1 hBC1 hE
  push Not at hE
  obtain ⟨e1, e2, e3⟩ := hE
  have hAC : dist Z.A Z.C < 1 := lt_of_le_of_ne hAC1 fun h1 => by
    have := zb_antipodal_AC P h1; linarith
  have hAB : dist Z.A Z.B < 1 := lt_of_le_of_ne hAB1 fun h1 => by
    have := zb_antipodal_AB P h1; linarith
  obtain ⟨z₀, z₁, z₂, hz₀, hz₁, hz₂, f₁, f₂, f₀⟩ :=
    zb_domain (dist Z.A Z.B) (dist Z.A Z.C) (dist Z.B Z.C) (by linarith) hAB (by linarith) hAC
      e1 (zb_copos3 P)
  have hΔ := zb_fDelta_pos z₀ z₁ z₂ hz₀ hz₁ hz₂
  rcases hok z₀ z₁ z₂ hz₀ hz₁ hz₂ with hD | ⟨hJ, m₀, m₁, m₂, hm₀, hm₁, hm₂, hM⟩ | hcell
  · refine ⟨Z.A, ?_⟩
    rw [zb_share_at_A P, ← f₁, ← f₂]
    have key : fs z₀ z₁ z₂ z₀ + (a.w : ℝ) * fs z₀ z₁ z₂ z₁ + (a.l : ℝ) * fs z₀ z₁ z₂ z₂ =
        (fS z₀ z₁ z₂ z₀ + (a.w : ℝ) * fS z₀ z₁ z₂ z₁ + (a.l : ℝ) * fS z₀ z₁ z₂ z₂) /
          fDelta z₀ z₁ z₂ := by unfold fs; ring
    have hb : fs z₀ z₁ z₂ z₀ + (a.w : ℝ) * fs z₀ z₁ z₂ z₁ + (a.l : ℝ) * fs z₀ z₁ z₂ z₂ ≤
        a.price := by
      rw [key, div_le_iff₀ hΔ]; unfold fDense at hD; linarith
    linarith
  · set S := m₀ + m₁ + m₂ with hS
    have hS0 : 0 < S := by positivity
    have hm : m₀ / S + m₁ / S + m₂ / S = 1 := by
      rw [← add_div, ← add_div]; exact div_self hS0.ne'
    have hF : 0 ≤ fMass z₀ z₁ z₂ a (m₀ / S) (m₁ / S) (m₂ / S) := by
      have := zb_fMass_smul z₀ z₁ z₂ a (1 / S) m₀ m₁ m₂
      simp only [one_div_mul_eq_div] at this
      rw [this]; positivity
    obtain ⟨O, d, hd₀, hd₁, hd₂, hch⟩ :=
      zbChordExists_of_B1 (zbChordB1_of_sector (zbSectorChord_of_tri zbChordTri_done)) Z
        ![m₀ / S, m₁ / S, m₂ / S]
        (fun i => by fin_cases i <;> simp <;> positivity)
        (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact hm)
    have hR := zbVarianceAlg_done ![z₀, z₁, z₂] ![m₀ / S, m₁ / S, m₂ / S]
      ![dist O Z.A, dist O Z.C, dist O Z.B] d
      (fun i => by fin_cases i <;> simpa) (fun i => by fin_cases i <;> simp <;> positivity)
      (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact hm) hch
      (fun k => by
        fin_cases k
        · simpa using hd₀.trans f₀
        · simpa [f₁] using hd₁
        · simpa [f₂] using hd₂)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hR
    have ht : (0 : ℚ) ≤ a.t := by
      exact_mod_cast (show (0 : ℝ) ≤ a.t by
        simp only [IncAxes.t]; push_cast; linarith [F.d_lt_r, F.d_lt_m, F.d_pos])
    have hp : (0 : ℚ) ≤ a.p := by
      exact_mod_cast (show (0 : ℝ) ≤ a.p by
        simp only [IncAxes.p]; push_cast; linarith [F.d_lt_m, F.d_pos])
    have hq : (0 : ℚ) ≤ a.q := by
      exact_mod_cast (show (0 : ℝ) ≤ a.q by
        simp only [IncAxes.q]; push_cast; linarith [F.d_lt_r, F.d_pos])
    have hB5 := modB5_alg_done a z₀ z₁ z₂ (m₀ / S) (m₁ / S) (m₂ / S) (dist O Z.A) (dist O Z.C)
      (dist O Z.B) hz₀ hz₁ hz₂ (by positivity) (by positivity) (by positivity) hm dist_nonneg
      dist_nonneg dist_nonneg ht hp hq hR hJ hF
    refine ⟨O, (zb_share_at_O P a F O).trans ?_⟩
    rw [← f₁, ← f₂]; linarith [hB5, f₀]
  · exact hcell Z f₁.symm f₂.symm f₀

private theorem sr2CF_pow_floor_le (M : ℕ) (x : ℚ) (hx : 0 ≤ x) (h : ℝ) (hh : 0 ≤ h) :
    (((2 ^ ⌊(M : ℚ) * x⌋₊ : ℕ) : ℝ)) ^ h ≤ (2 : ℝ) ^ ((M : ℝ) * (x : ℝ) * h) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply mul_le_mul_of_nonneg_right _ hh
  have h1 : ((⌊(M : ℚ) * x⌋₊ : ℚ)) ≤ (M : ℚ) * x := Nat.floor_le (by positivity)
  exact_mod_cast h1

/-- **Rank certificate** (drop-in for `srContact_incRank_le`): the per-point alternatives give
`Sr2PriceOK a`. -/
theorem sr2CF_priceOK (a : IncAxes) (ha : a.Valid)
    (hok : ∀ z₀ z₁ z₂ : ℝ, 0 < z₀ → 0 < z₁ → 0 < z₂ → Sr2CFGood a z₀ z₁ z₂) :
    SharedRows.Sr2PriceOK a := by
  refine ⟨ha, fun M φ hφ => ?_⟩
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
  obtain ⟨Z⟩ := zhou_realization_done f hf
  obtain ⟨U, hU⟩ := sr2CF_sharePrice_le a ha hok Z
  have ax := Z.axioms
  have hnn : ∀ x y : Z.X, 0 ≤ Z.h {x, y} := fun x y => by rw [ax.pair]; exact dist_nonneg
  have hACU : 0 ≤ Z.h {Z.A, Z.C, U} :=
    (hnn Z.A Z.C).trans (ax.mono _ _ (by intro x hx; simp at hx ⊢; tauto))
  have hABU : 0 ≤ Z.h {Z.A, Z.B, U} :=
    (hnn Z.A Z.B).trans (ax.mono _ _ (by intro x hx; simp at hx ⊢; tauto))
  have e1 : (((2 ^ M : ℕ) : ℝ)) ^ Z.h {Z.B, Z.C} = (2 : ℝ) ^ ((M : ℝ) * Z.h {Z.B, Z.C}) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have e2 := sr2CF_pow_floor_le M (a.w - a.m) (by linarith) _ (hnn Z.A Z.B)
  have e3 := sr2CF_pow_floor_le M (a.l - a.r) (by linarith) _ (hnn Z.A Z.C)
  have e4 := sr2CF_pow_floor_le M (a.r - a.d) (by linarith) _ hACU
  have e5 := sr2CF_pow_floor_le M a.m (by linarith) _ hABU
  have e6 := sr2CF_pow_floor_le M a.d (by linarith) _ (hnn Z.C U)
  unfold sharePrice at hU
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
          simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast; nlinarith [mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg (α := ℝ) M)]
  have hb := Z.bound U (ShareDims.ofAxes a M) φ (hpos _) (hpos _) (hpos _) (hpos _) (hpos _)
    (hpos _)
  exact hb.trans (hprod.trans (Nat.le_ceil _))

def Sr2CFLeafOK (gs : List (ℕ × List FT)) (st : Settings) (a : IncAxes) : Prop :=
  (∀ z₀ z₁ z₂ : ℝ, 0 < z₀ → 0 < z₁ → 0 < z₂ → Sr2CFOrd gs z₀ z₁ z₂ → Sr2CFGood a z₀ z₁ z₂) ∧
  (∀ z₀ z₁ z₂ : ℝ, 0 < z₀ → 0 < z₁ → 0 < z₂ →
    (∀ ℓ : Fin 3 → ℝ, (∀ i, 0 ≤ ℓ i) → ℓ 0 + ℓ 1 + ℓ 2 = 1 → Sr2CFGroupAt gs st z₀ z₁ z₂ ℓ) →
    Sr2CFPtOK a z₀ z₁ z₂)

/-- Every positive point of a certified tree is good (given the per-leaf facts). -/
theorem sr2CF_tree_good {ax : Axes} {st : Settings} {s0 s1 s2 : ℤ} {gs : List (ℕ × List FT)}
    {skel : Node Unit} (hcert : CapTreeCert ax st s0 s1 s2 gs skel) (a : IncAxes)
    (hleaf : Sr2CFLeafOK gs st a) (z₀ z₁ z₂ : ℝ) (hz₀ : 0 < z₀) (hz₁ : 0 < z₁)
    (hz₂ : 0 < z₂) : Sr2CFGood a z₀ z₁ z₂ := by
  rcases sr2CF_cover hcert z₀ z₁ z₂ hz₀.le hz₁.le hz₂.le with hord | hcov
  · exact hleaf.1 z₀ z₁ z₂ hz₀ hz₁ hz₂ hord
  · exact Or.inr (Or.inr (hleaf.2 z₀ z₁ z₂ hz₀ hz₁ hz₂ hcov))

/-- **Item 4: a certified cap tree has no price violation** — `CapTreeCert … → Sr2PriceOK a`,
modulo the per-leaf facts `Sr2CFLeafOK`. -/
theorem sr2CF_tree_priceOK {ax : Axes} {st : Settings} {s0 s1 s2 : ℤ}
    {gs : List (ℕ × List FT)} {skel : Node Unit} (hcert : CapTreeCert ax st s0 s1 s2 gs skel)
    (a : IncAxes) (ha : a.Valid) (hleaf : Sr2CFLeafOK gs st a) : SharedRows.Sr2PriceOK a :=
  sr2CF_priceOK a ha (sr2CF_tree_good hcert a hleaf)

end Sr2CFFinal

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
# W21 cap final (part 4): the `ord` leaves (ModSr2CapFinalOrd)

* `sr2CF_ord_C0`: `ordinaryAt gs C` ⇒ `V(μ) − J²/Q ≤ 0` at every positive `z = C.zpt u`.
* `sr2CF_cs`: weighted Cauchy–Schwarz, `Σ gᵢrᵢ ≤ J` from `Q·Σ μᵢrᵢ² ≤ J²`.
* `sr2CF_ptOK_of_C0`: `J ≥ 0` and `V(μ) − J²/Q ≤ 0` ⇒ `Sr2CFPtOK a z` (first barycenter, chord
  (B.1)–(B.3) through `zbVarianceAlg_done`, `zb_share_at_O`).
* `sr2CF_ord_good`: the `ord` half of `Sr2CFLeafOK` from `CapTreeCert`, `Sr2GIAxes ax a` and
  `a.Valid`.
-/

namespace APSPResearch
namespace Modular

open Classical Sr2Cap

section Sr2CFOrdSec

/-- `ordinaryAt` exposes the slack form of group 0. -/
theorem sr2CF_ord_slack (gs : List (ℕ × List FT)) (C : Cone3) (h : ordinaryAt gs C = true) :
    ∃ d x slack rest, gs = (d, [x, slack]) :: rest ∧ nonnegAt slack d C = true := by
  unfold ordinaryAt at h
  split at h
  · exact ⟨_, _, _, _, rfl, h⟩
  · simp at h

/-- The denominator of group 0 at a positive point. -/
theorem sr2CF_den_pos {ax : Axes} {τ0 τ1 τ2 : ℤ} (a : IncAxes) (hax : Sr2GIAxes ax a)
    (ha : a.Valid) (hτ : ∀ k, 0 < sr2GI_tau τ0 τ1 τ2 k) (z : ℕ → ℝ) (hz0 : 0 < z 0)
    (hz1 : 0 < z 1) (hz2 : 0 < z 2) : 0 < (sr2GI_fg ax τ0 τ1 τ2 0 0).eval z := by
  have A := sr2GI_at z hz0 hz1 hz2
  set gz : Fin 3 → ℝ :=
    ![((ax.r + ax.m - ax.d : ℤ) : ℝ), ((ax.r + ax.d : ℤ) : ℝ), ((ax.m : ℤ) : ℝ)] with hgzdef
  have hden : (sr2GI_fg ax τ0 τ1 τ2 0 0).eval z =
      sr2GI_Gf (sr2GI_T z) (sr2GI_tau τ0 τ1 τ2) gz *
        (sr2GI_tau τ0 τ1 τ2 0 ^ 2 * (sr2GI_E z * (sr2GI_T z 0 * sr2GI_T z 1 * sr2GI_T z 2))) := by
    show (Sr2Cap.fSlackDen ax τ0 τ1 τ2).1.eval z = _
    simp only [Sr2Cap.fSlackDen]
    sr2GI_ev
    simp only [sr2GI_Gf, sr2GI_mass, sr2GI_tau, gz, Fin.isValue,
      Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    ring
  rw [hden]
  obtain ⟨hc, hl, hw, hr, hm, hd, hp⟩ := hax
  have F := zb_axes_facts a ha
  have hrr : (ax.r : ℝ) = a.r * ax.c := by rw [hr]; field_simp
  have hmm : (ax.m : ℝ) = a.m * ax.c := by rw [hm]; field_simp
  have hdd : (ax.d : ℝ) = a.d * ax.c := by rw [hd]; field_simp
  have hg0 : 0 < gz 0 := by
    simp only [gz, Matrix.cons_val_zero]; push_cast; rw [hrr, hmm, hdd]
    have := F.d_lt_r; have := F.d_pos; have := F.d_lt_m
    have : (0 : ℝ) < ((a.r : ℝ) + a.m - a.d) * ax.c := mul_pos (by linarith) hc
    linarith
  have hg1 : 0 < gz 1 := by
    simp only [gz, Matrix.cons_val_one, Matrix.head_cons]; push_cast; rw [hrr, hdd]
    have := F.d_lt_r; have := F.d_pos
    have : (0 : ℝ) < ((a.r : ℝ) + a.d) * ax.c := mul_pos (by linarith) hc
    linarith
  have hg2 : 0 < gz 2 := by
    simp only [gz, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; push_cast; rw [hmm]
    have := F.d_lt_m; have := F.d_pos
    exact mul_pos (by linarith) hc
  have hT0 := A.Tpos 0; have hT1 := A.Tpos 1; have hT2 := A.Tpos 2
  have hE := A.Epos
  have hm0 := sr2GI_mass_pos hτ 0; have hm1 := sr2GI_mass_pos hτ 1
  have hm2 := sr2GI_mass_pos hτ 2
  have ht0 := hτ 0
  have hGf : 0 < sr2GI_Gf (sr2GI_T z) (sr2GI_tau τ0 τ1 τ2) gz := by
    unfold sr2GI_Gf; positivity
  positivity

/-- The weights `g = (t, q, p)` of valid axes are positive. -/
theorem sr2CF_g_pos (a : IncAxes) (ha : a.Valid) (k : Fin 3) : 0 < sr2GI_g a k := by
  have F := zb_axes_facts a ha
  have h1 := F.d_lt_r; have h2 := F.d_lt_m; have h3 := F.d_pos
  fin_cases k <;>
    simp only [sr2GI_g, IncAxes.t, IncAxes.q, IncAxes.p, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> push_cast <;> linarith

/-- **The ordinary test** at a point of an `ord` cone: `V(μ) − J²/Q ≤ 0`. -/
theorem sr2CF_ord_C0 {ax : Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List FT)} {bs : List (List ℕ)}
    (hok : formsOK ax τ0 τ1 τ2 = true) (hwf : groupsWF gs = true)
    (hgs : gs = attachB (formGroups ax τ0 τ1 τ2) bs) (a : IncAxes) (hax : Sr2GIAxes ax a)
    (ha : a.Valid) (C : Cone3) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hz0 : 0 < C.zpt u 0)
    (hz1 : 0 < C.zpt u 1) (hz2 : 0 < C.zpt u 2) (hord : ordinaryAt gs C = true) :
    srV (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
        (sr2GI_mu (sr2GI_t (C.zpt u)) (sr2GI_tau τ0 τ1 τ2)) -
      sr2GI_J a (sr2GI_s (C.zpt u)) ^ 2 /
        sr2GI_Q a (sr2GI_mu (sr2GI_t (C.zpt u)) (sr2GI_tau τ0 τ1 τ2)) ≤ 0 := by
  have hτ : ∀ k, 0 < sr2GI_tau τ0 τ1 τ2 k := by
    simp only [formsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨-, h0⟩, h1⟩, h2⟩, -⟩, -⟩ := hok
    intro k; fin_cases k <;> simp [sr2GI_tau] <;> assumption
  have A := sr2GI_at _ hz0 hz1 hz2
  obtain ⟨d, x, slack, rest, hgsE, hnn⟩ := sr2CF_ord_slack gs C hord
  have hFT : FTok slack d := by
    have hg := groupsWF_ok gs hwf (d, [x, slack]) (by rw [hgsE]; exact List.mem_cons_self ..)
    exact hg slack (by simp)
  have hsl := nonnegAt_sound slack d C hFT hnn u hu
  have hform : slack.1 = sr2GI_fg ax τ0 τ1 τ2 0 1 := by
    have := sr2GI_form hwf hgs 0 1 (by norm_num)
    rw [hgsE] at this; simpa using this
  rw [hform] at hsl
  have hden := sr2CF_den_pos a hax ha hτ (C.zpt u) hz0 hz1 hz2
  have hg0 := sr2GI_g0_C hwf hgs C u hz0 hz1 hz2 a hax hτ (sr2CF_g_pos a ha)
  rw [sr2GI_gRat hwf hgs 0 0 (by norm_num)] at hg0
  have hneg : -((sr2GI_fg ax τ0 τ1 τ2 0 (0 + 1)).eval (C.zpt u) /
      (sr2GI_fg ax τ0 τ1 τ2 0 0).eval (C.zpt u)) ≤ 0 := by
    rw [neg_nonpos]; exact div_nonneg hsl hden.le
  rw [hg0] at hneg
  have hG : 0 < sr2GI_e (C.zpt u) * sr2GI_t (C.zpt u) 0 * sr2GI_t (C.zpt u) 1 *
      sr2GI_t (C.zpt u) 2 *
      srBeta (sr2GI_t (C.zpt u)) (sr2GI_mu (sr2GI_t (C.zpt u)) (sr2GI_tau τ0 τ1 τ2)) 0 ^ 2 := by
    have := A.e_pos; have := A.t_pos 0; have := A.t_pos 1; have := A.t_pos 2
    have := sr2GI_bs_pos (fun k => A.t_pos k) hτ
    positivity
  rcases div_nonpos_iff.mp hneg with h1 | h1
  · exact absurd h1.2 (not_le.mpr hG)
  · exact h1.1

/-- Weighted Cauchy–Schwarz: `Σ gᵢrᵢ ≤ J` from `Q·R ≤ J²`, `R = Σ μᵢrᵢ²`. -/
theorem sr2CF_cs (g r μ : Fin 3 → ℝ) (hμ : ∀ i, 0 < μ i) (hg : ∀ i, 0 < g i)
    (J : ℝ) (hJ : 0 ≤ J)
    (h : (g 0 ^ 2 / μ 0 + g 1 ^ 2 / μ 1 + g 2 ^ 2 / μ 2) *
      (μ 0 * r 0 ^ 2 + μ 1 * r 1 ^ 2 + μ 2 * r 2 ^ 2) ≤ J ^ 2) :
    g 0 * r 0 + g 1 * r 1 + g 2 * r 2 ≤ J := by
  set Q := g 0 ^ 2 / μ 0 + g 1 ^ 2 / μ 1 + g 2 ^ 2 / μ 2 with hQ
  set R := μ 0 * r 0 ^ 2 + μ 1 * r 1 ^ 2 + μ 2 * r 2 ^ 2 with hR
  have hQ0 : 0 < Q := by
    have := hμ 0; have := hμ 1; have := hμ 2; have := hg 0; have := hg 1; have := hg 2
    positivity
  rcases eq_or_lt_of_le hJ with hJ0 | hJ0
  · -- `J = 0`: `R ≤ 0`, so every `r_i = 0`
    rw [← hJ0] at h
    have hR0 : R ≤ 0 := by
      by_contra hc; push Not at hc; nlinarith [mul_pos hQ0 hc]
    have a0 := mul_nonneg (hμ 0).le (sq_nonneg (r 0))
    have a1 := mul_nonneg (hμ 1).le (sq_nonneg (r 1))
    have a2 := mul_nonneg (hμ 2).le (sq_nonneg (r 2))
    have z0 : μ 0 * r 0 ^ 2 = 0 := by linarith
    have z1 : μ 1 * r 1 ^ 2 = 0 := by linarith
    have z2 : μ 2 * r 2 ^ 2 = 0 := by linarith
    have hr : ∀ i, r i = 0 := fun i => by
      have : μ i * r i ^ 2 = 0 := by fin_cases i <;> assumption
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' (hμ i).ne'
      · exact pow_eq_zero_iff (two_ne_zero) |>.mp h'
    rw [hr 0, hr 1, hr 2, ← hJ0]; ring_nf; exact le_rfl
  · have key : ∀ i, g i * r i ≤ J / (2 * Q) * (g i ^ 2 / μ i) + Q / (2 * J) * (μ i * r i ^ 2) := by
      intro i
      have hμi := hμ i
      have e : J / (2 * Q) * (g i ^ 2 / μ i) + Q / (2 * J) * (μ i * r i ^ 2) - g i * r i =
          (J * g i - Q * μ i * r i) ^ 2 / (2 * Q * J * μ i) := by
        field_simp; ring
      have : 0 ≤ (J * g i - Q * μ i * r i) ^ 2 / (2 * Q * J * μ i) := by positivity
      linarith
    have hsum : g 0 * r 0 + g 1 * r 1 + g 2 * r 2 ≤ J / (2 * Q) * Q + Q / (2 * J) * R := by
      have := key 0; have := key 1; have := key 2
      have e : J / (2 * Q) * Q + Q / (2 * J) * R =
          (J / (2 * Q) * (g 0 ^ 2 / μ 0) + Q / (2 * J) * (μ 0 * r 0 ^ 2)) +
          (J / (2 * Q) * (g 1 ^ 2 / μ 1) + Q / (2 * J) * (μ 1 * r 1 ^ 2)) +
          (J / (2 * Q) * (g 2 ^ 2 / μ 2) + Q / (2 * J) * (μ 2 * r 2 ^ 2)) := by
        rw [hQ, hR]; ring
      linarith
    have h2 : Q / (2 * J) * R ≤ J / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have h3 : J / (2 * Q) * Q = J / 2 := by field_simp
    linarith

theorem sr2CF_ptOK_of_C0 (a : IncAxes) (ha : a.Valid) (z₀ z₁ z₂ : ℝ) (hz₀ : 0 < z₀)
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (μ : Fin 3 → ℝ) (hμ : ∀ i, 0 < μ i)
    (hμ1 : μ 0 + μ 1 + μ 2 = 1) (hJ : 0 ≤ sr2GI_J a (sr2CS2_s z₀ z₁ z₂))
    (hC : srV (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) μ -
      sr2GI_J a (sr2CS2_s z₀ z₁ z₂) ^ 2 / sr2GI_Q a μ ≤ 0) : Sr2CFPtOK a z₀ z₁ z₂ := by
  intro fr Z f₁ f₂ f₀
  have F := zb_axes_facts a ha
  have P := Z.axioms
  have hsf : 0 < sr2CS2_e z₀ z₁ z₂ ∧ ∀ k, 0 < sr2CS2_s z₀ z₁ z₂ k ∧ sr2CS2_s z₀ z₁ z₂ k < 1 ∧
      0 < sr2CS2_t z₀ z₁ z₂ k := sr_simplex_facts z₀ z₁ z₂ hz₀ hz₁ hz₂
  obtain ⟨O, d, hd₀, hd₁, hd₂, hch⟩ :=
    zbChordExists_of_B1 (zbChordB1_of_sector (zbSectorChord_of_tri zbChordTri_done)) Z
      ![μ 0, μ 1, μ 2]
      (fun i => by fin_cases i <;> simp [hμ 0, hμ 1, hμ 2])
      (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact hμ1)
  have hR := zbVarianceAlg_done ![z₀, z₁, z₂] ![μ 0, μ 1, μ 2]
    ![dist O Z.A, dist O Z.C, dist O Z.B] d
    (fun i => by fin_cases i <;> simpa) (fun i => by fin_cases i <;> simp [hμ 0, hμ 1, hμ 2])
    (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact hμ1) hch
    (fun k => by
      fin_cases k
      · simpa using hd₀.trans f₀
      · simpa [f₁] using hd₁
      · simpa [f₂] using hd₂)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hR
  -- `fV = V(μ)`
  have hV : fV z₀ z₁ z₂ (μ 0) (μ 1) (μ 2) =
      srV (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) μ := by
    rw [srV_eq_zbVt (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) μ rfl rfl rfl rfl (hsf.2 0).2.2.ne' (hsf.2 1).2.2.ne'
      (hsf.2 2).2.2.ne' hμ1]
    simp only [fV, zbVt]
    rfl
  rw [hV] at hR
  set J := sr2GI_J a (sr2CS2_s z₀ z₁ z₂)
  set Q := sr2GI_Q a μ
  have hg := sr2CF_g_pos a ha
  have hQ0 : 0 < Q := by
    have := hg 0; have := hg 1; have := hg 2; have := hμ 0; have := hμ 1; have := hμ 2
    simp only [Q, sr2GI_Q]; positivity
  have hQV : Q * srV (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) μ ≤ J ^ 2 := by
    have h1 : srV (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) μ ≤ J ^ 2 / Q := by
      linarith
    rw [le_div_iff₀ hQ0] at h1; linarith
  have hcs := sr2CF_cs (sr2GI_g a) ![dist O Z.A, dist O Z.C, dist O Z.B] μ hμ hg J hJ (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    calc _ ≤ Q * srV (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) μ :=
          mul_le_mul_of_nonneg_left hR hQ0.le
      _ ≤ J ^ 2 := hQV)
  simp only [sr2GI_g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hcs
  refine ⟨O, (zb_share_at_O P a F O).trans ?_⟩
  have hJdef : J = (a.price : ℝ) - (sr2CS2_s z₀ z₁ z₂ 0 +
      ((a.w : ℝ) - a.p) * sr2CS2_s z₀ z₁ z₂ 1 + ((a.l : ℝ) - a.q) * sr2CS2_s z₀ z₁ z₂ 2) := rfl
  have hs0 : sr2CS2_s z₀ z₁ z₂ 0 = fs z₀ z₁ z₂ z₀ := rfl
  have hs1 : sr2CS2_s z₀ z₁ z₂ 1 = fs z₀ z₁ z₂ z₁ := rfl
  have hs2 : sr2CS2_s z₀ z₁ z₂ 2 = fs z₀ z₁ z₂ z₂ := rfl
  rw [hs0, hs1, hs2] at hJdef
  rw [f₁, f₂]
  linarith [hcs, f₀]

/-- **The `ord` half of the leaf facts**: at a positive point of an `ord` cone of a certified
tree, the point certificate holds (so `Sr2CFGood`). -/
theorem sr2CF_ord_good {ax : Axes} {st : Settings} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List FT)}
    {skel : Node Unit} (hcert : CapTreeCert ax st τ0 τ1 τ2 gs skel) (a : IncAxes)
    (hax : Sr2GIAxes ax a) (ha : a.Valid) (z₀ z₁ z₂ : ℝ) (hz₀ : 0 < z₀) (hz₁ : 0 < z₁)
    (hz₂ : 0 < z₂) (hord : Sr2CFOrd gs z₀ z₁ z₂) : Sr2CFGood a z₀ z₁ z₂ := by
  obtain ⟨hok, hwf, ⟨bs, hgs⟩, -, -⟩ := hcert
  obtain ⟨C, u, hu, e0, e1, e2, hC⟩ := hord
  have hτ : ∀ k, 0 < sr2GI_tau τ0 τ1 τ2 k := by
    have hok' := hok
    simp only [formsOK, Bool.and_eq_true, decide_eq_true_eq] at hok'
    obtain ⟨⟨⟨⟨⟨-, h0⟩, h1⟩, h2⟩, -⟩, -⟩ := hok'
    intro k; fin_cases k <;> simp [sr2GI_tau] <;> assumption
  have hC0 := sr2CF_ord_C0 hok hwf hgs a hax ha C u hu (e0 ▸ hz₀) (e1 ▸ hz₁) (e2 ▸ hz₂) hC
  have hJ := sr2GI_J_nonneg hok hax (C.zpt u) (e0 ▸ hz₀) (e1 ▸ hz₁) (e2 ▸ hz₂)
  have A := sr2GI_at _ (e0 ▸ hz₀) (e1 ▸ hz₁) (e2 ▸ hz₂)
  have hs : sr2GI_s (C.zpt u) = sr2CS2_s z₀ z₁ z₂ := by
    simp only [sr2GI_s, sr2CS2_s, e0, e1, e2]
  have he : sr2GI_e (C.zpt u) = sr2CS2_e z₀ z₁ z₂ := by
    simp only [sr2GI_e, sr2CS2_e, hs]
  have ht : sr2GI_t (C.zpt u) = sr2CS2_t z₀ z₁ z₂ := by
    funext k; simp only [sr2GI_t, sr2CS2_t, hs, he]
  have hpos : ∀ k, 0 < sr2GI_t (C.zpt u) k := fun k => A.t_pos k
  rw [hs, he, ht] at hC0
  rw [hs] at hJ
  rw [ht] at hpos
  exact Or.inr (Or.inr (sr2CF_ptOK_of_C0 a ha z₀ z₁ z₂ hz₀ hz₁ hz₂ _
    (sr2GI_mu_pos hpos hτ) (sr2GI_mu_sum hpos hτ) hJ hC0))

/-- **The remaining per-leaf fact of one tree** (CapReal + Boost): a full sector cover of the
simplex by certified groups at nodes containing `z` gives a point certificate. -/
def Sr2CFCoverOK (gs : List (ℕ × List FT)) (st : Settings) (a : IncAxes) : Prop :=
  ∀ z₀ z₁ z₂ : ℝ, 0 < z₀ → 0 < z₁ → 0 < z₂ →
    (∀ ℓ : Fin 3 → ℝ, (∀ i, 0 ≤ ℓ i) → ℓ 0 + ℓ 1 + ℓ 2 = 1 → Sr2CFGroupAt gs st z₀ z₁ z₂ ℓ) →
    Sr2CFPtOK a z₀ z₁ z₂

/-- **Item 4, final form**: a certified cap tree with axes `ax = c·a` has rank-certified axes,
modulo only the cover fact `Sr2CFCoverOK` (the `ord` leaves are proved). -/
theorem sr2CF_tree_priceOK_of_cover {ax : Axes} {st : Settings} {τ0 τ1 τ2 : ℤ}
    {gs : List (ℕ × List FT)} {skel : Node Unit} (hcert : CapTreeCert ax st τ0 τ1 τ2 gs skel)
    (a : IncAxes) (hax : Sr2GIAxes ax a) (ha : a.Valid) (hcov : Sr2CFCoverOK gs st a) :
    SharedRows.Sr2PriceOK a :=
  sr2CF_tree_priceOK hcert a ha ⟨sr2CF_ord_good hcert a hax ha, hcov⟩

end Sr2CFOrdSec

end Modular
end APSPResearch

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
# W21 cap final (part 6): the sector cover gives the mixed point certificate (ModSr2CapFinalMix)

At a positive point `z` where every simplex direction lies in the hull of a certified group at a
node containing `z` (`sr2CF_cover`), assemble `Sr2CapPtMix a z` with one `Cr = max 0 C_true`:

* the head (masses, `b_*`, `C_true ≤ Cr`) from CapReal's `sr2CR_ptMix_box` at one node box whose
  `tangent` passes (any certified group provides it, `sr2CF_check_tan`);
* for each loss direction `x` (`ℓ = ω·x` on the simplex), the group covering `ℓ`:
  plain groups by `sr2CR_path`, radial groups by the hypothesis `Sr2CFRadialOK` (CapBoost); both at
  `Cr_box = sr2CR_Cr B du dv ≥ Cr` (`sr2CR_Cr_box`), lowered to `Cr` by `sr2CFM_path*`;
* then `sr2Bst_point` gives `Sr2CFPtOK`.

`sr2CF_coverOK`: `CapTreeCert … → Sr2GIAxes ax a → a.Valid → Sr2CFRadialOK … → Sr2CFCoverOK`.
`sr2CF_tree_priceOK_rad`: the same into `Sr2PriceOK a`.
-/

namespace APSPResearch
namespace Modular

open Classical Sr2Cap

section Sr2CFMixSec

theorem sr2CF_zpt_succ2 (C : Cone3) (u : ℕ → ℝ) (k : ℕ) : C.zpt u (k + 2) = C.zpt u 2 := by
  simp [Cone3.zpt, Ck.zr, Cone3.toCk, Vx.get]

/-- Two cone points agreeing on the three coordinates are equal as functions. -/
theorem sr2CF_zpt_ext {C C' : Cone3} {u u' : ℕ → ℝ} (h0 : C.zpt u 0 = C'.zpt u' 0)
    (h1 : C.zpt u 1 = C'.zpt u' 1) (h2 : C.zpt u 2 = C'.zpt u' 2) : C.zpt u = C'.zpt u' := by
  funext k
  rcases k with _ | _ | k
  · exact h0
  · exact h1
  · rw [sr2CF_zpt_succ2, sr2CF_zpt_succ2]; exact h2

/-- A passing group check passes `tangent` at its box. -/
theorem sr2CF_check_tan {st : Settings} {B : Box} {side a b u : ℕ} {g : GTrace}
    (h : checkGroup st B side a b u g = true) :
    ∃ box' pts', tangent B st.du st.dv (region st.cuts (1 - 2 * (side : ℤ)) a b) =
      some (box', pts') := by
  unfold checkGroup at h
  cases ht : tangent B st.du st.dv (region st.cuts (1 - 2 * (side : ℤ)) a b) with
  | none => simp [ht] at h
  | some q => exact ⟨q.1, q.2, rfl⟩

/-- **Radial groups (CapBoost's per-group fact)**, in the shape of `sr2CR_path`: a radial group
certified at a node box gives the boosted path certificate at `Cr_box`. -/
def Sr2CFRadialOK (gs : List (ℕ × List FT)) (st : Settings) (τ0 τ1 τ2 : ℤ) : Prop :=
  ∀ (C : Cone3) (u : ℕ → ℝ), (∀ i, 0 ≤ u i) → 0 < C.zpt u 0 → 0 < C.zpt u 1 → 0 < C.zpt u 2 →
  ∀ (B : Box), boxAt gs C = some B → ∀ (side a' b' un : ℕ), (side = 0 ∨ side = 1) →
  ∀ (gu gz : ℤ) (t1 t2 : Trace), checkGroup st B side a' b' un (.radial gu gz t1 t2) = true →
  ∀ x : Fin 3 → ℝ, sr2IvHull (sr2IvRegion st.cuts (1 - 2 * (side : ℤ)) a' b')
      (fun i => sr2CR_om (C.zpt u) (sr2GI_tau τ0 τ1 τ2) st.du st.dv i * x i) →
    Sr2CapPathBoostReal (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u))
      (sr2CR_m (C.zpt u) (sr2GI_tau τ0 τ1 τ2) st.du st.dv) x (sr2GI_e (C.zpt u))
      (sr2CR_bs (C.zpt u) (sr2GI_tau τ0 τ1 τ2)) (sr2CR_Cr B st.du st.dv)

set_option maxHeartbeats 1600000 in
/-- **The cover fact of one tree** from CapReal, CapBoost (`sr2Bst_point`) and the radial
per-group fact. -/
theorem sr2CF_coverOK {ax : Axes} {st : Settings} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List FT)}
    {skel : Node Unit} (hcert : CapTreeCert ax st τ0 τ1 τ2 gs skel) (a : IncAxes)
    (hax : Sr2GIAxes ax a) (ha : a.Valid) (hrad : Sr2CFRadialOK gs st τ0 τ1 τ2) :
    Sr2CFCoverOK gs st a := by
  intro z₀ z₁ z₂ hz₀ hz₁ hz₂ hcov
  obtain ⟨hok, hwf, ⟨bs, hgs⟩, hcutsB, -⟩ := hcert
  have hlen := (sr2CF_cuts_real hcutsB).1
  -- a base node: the group covering `e₀`
  obtain ⟨C0, u0, B0, side0, it0, hu0, e0, e1, e2, hB0, ⟨g0, hchk0⟩, -, -⟩ :=
    hcov ![1, 0, 0] (by intro i; fin_cases i <;> simp) (by simp)
  have p0 : 0 < C0.zpt u0 0 := e0 ▸ hz₀
  have p1 : 0 < C0.zpt u0 1 := e1 ▸ hz₁
  have p2 : 0 < C0.zpt u0 2 := e2 ▸ hz₂
  obtain ⟨box', pts', htan⟩ := sr2CF_check_tan hchk0
  obtain ⟨hS0, hR0⟩ := sr2CR_boxReal hwf hgs hok a hax C0 u0 hu0 p0 p1 p2 hB0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hom, -⟩ :=
    sr2CR_tan p0 p1 p2 (sr2GI_tau_pos hok) hR0 htan
  have hh : 0 ≤ sr2CS2_h (sr2GI_s (C0.zpt u0)) (sr2GI_t (C0.zpt u0)) (sr2GI_e (C0.zpt u0)) :=
    (sr2GI_mem_pos hR0.h hS0.pos.2.2.2.1).le
  have A := sr2GI_at _ p0 p1 p2
  have hG : 0 ≤ sr2CS2_G (sr2GI_t (C0.zpt u0)) (sr2GI_e (C0.zpt u0)) := by
    have := A.e_pos; have := A.t_pos 0; have := A.t_pos 1; have := A.t_pos 2
    unfold sr2CS2_G; positivity
  have hmix := sr2CR_ptMix_box hwf hgs hok a hax C0 u0 hu0 p0 p1 p2 hB0 htan
    (Cr := max 0 (sr2CR_Ct a (C0.zpt u0) (sr2GI_tau τ0 τ1 τ2) st.du st.dv))
    (le_max_right _ _) (le_max_left _ _) (by
      intro x hx0 hx1
      have hℓ0 : ∀ i, 0 ≤ sr2CR_om (C0.zpt u0) (sr2GI_tau τ0 τ1 τ2) st.du st.dv i * x i :=
        fun i => mul_nonneg (hom i).le (hx0 i)
      have hℓ1 : sr2CR_om (C0.zpt u0) (sr2GI_tau τ0 τ1 τ2) st.du st.dv 0 * x 0 +
          sr2CR_om (C0.zpt u0) (sr2GI_tau τ0 τ1 τ2) st.du st.dv 1 * x 1 +
          sr2CR_om (C0.zpt u0) (sr2GI_tau τ0 τ1 τ2) st.du st.dv 2 * x 2 = 1 := by
        simpa [Fin.sum_univ_three] using hx1
      obtain ⟨C, u, B, side, it, hu, f0, f1, f2, hB, ⟨g, hchk⟩, hside, hhull⟩ :=
        hcov (fun i => sr2CR_om (C0.zpt u0) (sr2GI_tau τ0 τ1 τ2) st.du st.dv i * x i) hℓ0 hℓ1
      have q0 : 0 < C.zpt u 0 := f0 ▸ hz₀
      have q1 : 0 < C.zpt u 1 := f1 ▸ hz₁
      have q2 : 0 < C.zpt u 2 := f2 ▸ hz₂
      have hzf : C.zpt u = C0.zpt u0 :=
        sr2CF_zpt_ext (f0.trans e0.symm) (f1.trans e1.symm) (f2.trans e2.symm)
      have hside' : side = 0 ∨ side = 1 := by omega
      obtain ⟨hCt, hCr0⟩ := sr2CR_Cr_box hwf hgs hok a hax C u hu q0 q1 q2 hB st.du st.dv
      rw [hzf] at hCt
      have hle : max 0 (sr2CR_Ct a (C0.zpt u0) (sr2GI_tau τ0 τ1 τ2) st.du st.dv) ≤
          sr2CR_Cr B st.du st.dv := max_le hCr0.le hCt
      have hx' : sr2IvHull (sr2IvRegion st.cuts (1 - 2 * (side : ℤ)) it.a it.b)
          (fun i => sr2CR_om (C.zpt u) (sr2GI_tau τ0 τ1 τ2) st.du st.dv i * x i) := by
        rw [hzf]; exact hhull
      cases g with
      | plain tr =>
        left
        have hp := sr2CR_path hwf hgs hok a hax C u hu q0 q1 q2 hB st hlen side it.a it.b it.u
          hside' tr hchk x hx'
        rw [hzf] at hp
        exact sr2CFM_pathOrd hh hG (le_max_left _ _) hle hp
      | radial gu gz t1 t2 =>
        right
        have hp := hrad C u hu q0 q1 q2 B hB side it.a it.b it.u hside' gu gz t1 t2 hchk x hx'
        rw [hzf] at hp
        exact sr2CFM_pathBoost hh hG (le_max_left _ _) hle hp)
  rw [e0, e1, e2] at hmix
  intro fr Z f₁ f₂ f₀
  exact sr2Bst_point a (zb_axes_facts a ha) Z z₀ z₁ z₂ hz₀ hz₁ hz₂ f₁ f₂ f₀ hmix


end Sr2CFMixSec

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
* `sr2CFB_ofAx ax`: the rational axes `ax/c` of a tree; `sr2CFB_giAxes`: `Sr2GIAxes ax (ax/c)`.
* `sr2CFB_capCalls_eq` (kernel): the cap price calls of the certificate log are exactly the seven
  trees' axes, one per fan (`capAnchor 1 0 ↦ F1a`, `1 1 ↦ F1b`, `2 0 ↦ F2a`, `2 1 ↦ F2b`,
  `3 0 ↦ F3a`, `4 1 ↦ F4b`, `capPrimary ↦ P`); `sr2CFB_rootCalls_eq`: the root log's price calls
  are the primary tree's.
* `sr2CFB_valid`: all seven axes are `IncAxes.Valid` (kernel).
* `Sr2CFBAllLeafOK`: `Sr2CFCoverOK` for the seven trees at `ax/c` (the `ord` leaves are proved in
  ModSr2CapFinalOrd).
* `sr2CFB_bridge_of : Sr2CFBAllLeafOK → Sr2CapBridgeOK` and
  `sr2CFB_primaryPrice_of : Sr2CFCoverOK cdP_gs cdP_st (ax_P/c) → Sr2PrimaryPriceOK`,
  from `capCert_all` and `sr2CF_tree_priceOK_of_cover`. Once the leaf facts are proved, these become
  `sr2cb_bridge_done` and `sr2pl_primaryPrice_done`.
-/

namespace APSPResearch
namespace Modular

open Sr2Cap SharedRows

section Sr2CFBridge

/-- The rational axes `ax/c` of a cap tree. -/
def sr2CFB_ofAx (ax : Axes) : IncAxes :=
  ⟨(ax.l : ℚ) / ax.c, (ax.w : ℚ) / ax.c, (ax.r : ℚ) / ax.c, (ax.m : ℚ) / ax.c,
    (ax.d : ℚ) / ax.c, (ax.p : ℚ) / ax.c⟩

theorem sr2CFB_giAxes (ax : Axes) (hc : 0 < ax.c) : Sr2GIAxes ax (sr2CFB_ofAx ax) := by
  refine ⟨by exact_mod_cast hc, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sr2CFB_ofAx]

/-- Comparison key of a price call (`IncAxes` has no `DecidableEq`). -/
def sr2CFB_key (c : IncAxes × Sr2Fan) : List ℚ × Sr2Fan :=
  ([c.1.l, c.1.w, c.1.r, c.1.m, c.1.d, c.1.price], c.2)

theorem sr2CFB_key_inj {c c' : IncAxes × Sr2Fan} (h : sr2CFB_key c = sr2CFB_key c') : c = c' := by
  obtain ⟨⟨l, w, r, m, d, p⟩, f⟩ := c
  obtain ⟨⟨l', w', r', m', d', p'⟩, f'⟩ := c'
  simp only [sr2CFB_key, Prod.mk.injEq, List.cons.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩, rfl⟩ := h
  rfl

/-- The seven cap calls, in ledger order. -/
def sr2CFB_capCalls : List (IncAxes × Sr2Fan) :=
  [(sr2CFB_ofAx cdF1a_ax, .capAnchor 1 0), (sr2CFB_ofAx cdF1b_ax, .capAnchor 1 1),
   (sr2CFB_ofAx cdF2a_ax, .capAnchor 2 0), (sr2CFB_ofAx cdF2b_ax, .capAnchor 2 1),
   (sr2CFB_ofAx cdF3a_ax, .capAnchor 3 0), (sr2CFB_ofAx cdF4b_ax, .capAnchor 4 1),
   (sr2CFB_ofAx cdP_ax, .capPrimary)]

/-- **The cap price calls of the certificate log are the seven trees** (kernel replay). -/
theorem sr2CFB_capCalls_eq :
    ((sr2LPriceCalls (sr2LLog srCert2)).filter (fun c => c.2.isCap)).map sr2CFB_key =
      sr2CFB_capCalls.map sr2CFB_key := by
  decide +kernel

/-- The root log's price calls: only the primary tree. -/
theorem sr2CFB_rootCalls_eq :
    (sr2LPriceCalls (sr2LRootLog srCert2)).map sr2CFB_key =
      [sr2CFB_key (sr2CFB_ofAx cdP_ax, .capPrimary)] := by
  decide +kernel

theorem sr2CFB_valid_all : sr2CFB_capCalls.all (fun c => sr2pfValidB c.1) = true := by
  decide +kernel

theorem sr2CFB_c_pos : 0 < cdP_ax.c ∧ 0 < cdF1a_ax.c ∧ 0 < cdF1b_ax.c ∧ 0 < cdF2a_ax.c ∧
    0 < cdF2b_ax.c ∧ 0 < cdF3a_ax.c ∧ 0 < cdF4b_ax.c := by
  decide +kernel

/-- The per-leaf facts for all seven trees (the remaining hypotheses of the cap bridge). -/
def Sr2CFBAllLeafOK : Prop :=
  Sr2CFCoverOK cdP_gs cdP_st (sr2CFB_ofAx cdP_ax) ∧
  Sr2CFCoverOK cdF1a_gs cdF1a_st (sr2CFB_ofAx cdF1a_ax) ∧
  Sr2CFCoverOK cdF1b_gs cdF1b_st (sr2CFB_ofAx cdF1b_ax) ∧
  Sr2CFCoverOK cdF2a_gs cdF2a_st (sr2CFB_ofAx cdF2a_ax) ∧
  Sr2CFCoverOK cdF2b_gs cdF2b_st (sr2CFB_ofAx cdF2b_ax) ∧
  Sr2CFCoverOK cdF3a_gs cdF3a_st (sr2CFB_ofAx cdF3a_ax) ∧
  Sr2CFCoverOK cdF4b_gs cdF4b_st (sr2CFB_ofAx cdF4b_ax)

/-- Every one of the seven cap calls is rank-certified (given the leaf facts). -/
theorem sr2CFB_capCalls_priceOK (h : Sr2CFBAllLeafOK) :
    ∀ c ∈ sr2CFB_capCalls, Sr2PriceOK c.1 := by
  obtain ⟨cP, c1a, c1b, c2a, c2b, c3a, c4b⟩ := capCert_all
  obtain ⟨hP, h1a, h1b, h2a, h2b, h3a, h4b⟩ := h
  obtain ⟨pP, p1a, p1b, p2a, p2b, p3a, p4b⟩ := sr2CFB_c_pos
  have hv := List.all_eq_true.mp sr2CFB_valid_all
  intro c hc
  have hval : c.1.Valid := sr2pfValidB_sound (hv c hc)
  simp only [sr2CFB_capCalls, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sr2CF_tree_priceOK_of_cover c1a _ (sr2CFB_giAxes _ p1a) hval h1a
  · exact sr2CF_tree_priceOK_of_cover c1b _ (sr2CFB_giAxes _ p1b) hval h1b
  · exact sr2CF_tree_priceOK_of_cover c2a _ (sr2CFB_giAxes _ p2a) hval h2a
  · exact sr2CF_tree_priceOK_of_cover c2b _ (sr2CFB_giAxes _ p2b) hval h2b
  · exact sr2CF_tree_priceOK_of_cover c3a _ (sr2CFB_giAxes _ p3a) hval h3a
  · exact sr2CF_tree_priceOK_of_cover c4b _ (sr2CFB_giAxes _ p4b) hval h4b
  · exact sr2CF_tree_priceOK_of_cover cP _ (sr2CFB_giAxes _ pP) hval hP

/-- **The cap bridge (W23)**, from `capCert_all` and the leaf facts. -/
theorem sr2CFB_bridge_of (h : Sr2CFBAllLeafOK) : Sr2CapBridgeOK := by
  intro p hp hd g hg hcap
  have hcall : (p.axes g, g.fan) ∈
      (sr2LPriceCalls (sr2LLog srCert2)).filter (fun c => c.2.isCap) := by
    refine List.mem_filter.mpr ⟨?_, hcap⟩
    unfold sr2LPriceCalls
    exact List.mem_filterMap.mpr ⟨p, hp, by simp [hd, hg]⟩
  have hk := List.mem_map_of_mem (f := sr2CFB_key) hcall
  rw [sr2CFB_capCalls_eq] at hk
  obtain ⟨c, hc, hkey⟩ := List.mem_map.mp hk
  have := sr2CFB_key_inj hkey
  subst this
  exact sr2CFB_capCalls_priceOK h _ hc

/-- **The root primary price (R6)**, from `capCert_all` and the primary tree's leaf facts. -/
theorem sr2CFB_primaryPrice_of (h : Sr2CFCoverOK cdP_gs cdP_st (sr2CFB_ofAx cdP_ax)) :
    Sr2PrimaryPriceOK := by
  intro a fan hmem _
  have hk := List.mem_map_of_mem (f := sr2CFB_key) hmem
  rw [sr2CFB_rootCalls_eq, List.mem_singleton] at hk
  have hA : a = sr2CFB_ofAx cdP_ax := (Prod.mk.inj (sr2CFB_key_inj hk)).1
  rw [hA]
  have hin : (sr2CFB_ofAx cdP_ax, Sr2Fan.capPrimary) ∈ sr2CFB_capCalls :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_singleton_self _))))))
  have hv1 : sr2pfValidB (sr2CFB_ofAx cdP_ax) = true :=
    List.all_eq_true.mp sr2CFB_valid_all (sr2CFB_ofAx cdP_ax, Sr2Fan.capPrimary) hin
  have hval : (sr2CFB_ofAx cdP_ax).Valid := sr2pfValidB_sound hv1
  exact sr2CF_tree_priceOK_of_cover capCert_all.1 _ (sr2CFB_giAxes _ sr2CFB_c_pos.1) hval h

end Sr2CFBridge

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
* `Sr2CFDAllRadialOK`: `Sr2CFRadialOK` for the seven trees (CapBoost's `sr2Bst_radial`, which
  covers all trees, discharges it).
* `sr2CFD_bridge_of : Sr2CFDAllRadialOK → Sr2CapBridgeOK` (`type_of% @sr2cb_bridge`);
* `sr2CFD_primaryPrice_of : Sr2CFRadialOK cdP_gs cdP_st … → Sr2PrimaryPriceOK`
  (`type_of% @sr2pl_primaryPrice`).
-/

namespace APSPResearch
namespace Modular

open Sr2Cap SharedRows

section Sr2CFDone

/-- The radial per-group fact for the seven cap trees. -/
def Sr2CFDAllRadialOK : Prop :=
  Sr2CFRadialOK cdP_gs cdP_st cdP_s0 cdP_s1 cdP_s2 ∧
  Sr2CFRadialOK cdF1a_gs cdF1a_st cdF1a_s0 cdF1a_s1 cdF1a_s2 ∧
  Sr2CFRadialOK cdF1b_gs cdF1b_st cdF1b_s0 cdF1b_s1 cdF1b_s2 ∧
  Sr2CFRadialOK cdF2a_gs cdF2a_st cdF2a_s0 cdF2a_s1 cdF2a_s2 ∧
  Sr2CFRadialOK cdF2b_gs cdF2b_st cdF2b_s0 cdF2b_s1 cdF2b_s2 ∧
  Sr2CFRadialOK cdF3a_gs cdF3a_st cdF3a_s0 cdF3a_s1 cdF3a_s2 ∧
  Sr2CFRadialOK cdF4b_gs cdF4b_st cdF4b_s0 cdF4b_s1 cdF4b_s2

theorem sr2CFD_valid {c : IncAxes × Sr2Fan} (hc : c ∈ sr2CFB_capCalls) : c.1.Valid := by
  have h : sr2pfValidB c.1 = true := List.all_eq_true.mp sr2CFB_valid_all c hc
  exact sr2pfValidB_sound h

/-- The cover facts of all seven trees from the radial facts. -/
theorem sr2CFD_allLeaf (h : Sr2CFDAllRadialOK) : Sr2CFBAllLeafOK := by
  obtain ⟨cP, c1a, c1b, c2a, c2b, c3a, c4b⟩ := capCert_all
  obtain ⟨hP, h1a, h1b, h2a, h2b, h3a, h4b⟩ := h
  obtain ⟨pP, p1a, p1b, p2a, p2b, p3a, p4b⟩ := sr2CFB_c_pos
  have m1a : (sr2CFB_ofAx cdF1a_ax, Sr2Fan.capAnchor 1 0) ∈ sr2CFB_capCalls :=
    List.mem_cons_self ..
  have m1b : (sr2CFB_ofAx cdF1b_ax, Sr2Fan.capAnchor 1 1) ∈ sr2CFB_capCalls :=
    List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have m2a : (sr2CFB_ofAx cdF2a_ax, Sr2Fan.capAnchor 2 0) ∈ sr2CFB_capCalls :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have m2b : (sr2CFB_ofAx cdF2b_ax, Sr2Fan.capAnchor 2 1) ∈ sr2CFB_capCalls :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..)))
  have m3a : (sr2CFB_ofAx cdF3a_ax, Sr2Fan.capAnchor 3 0) ∈ sr2CFB_capCalls :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have m4b : (sr2CFB_ofAx cdF4b_ax, Sr2Fan.capAnchor 4 1) ∈ sr2CFB_capCalls :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  have mP : (sr2CFB_ofAx cdP_ax, Sr2Fan.capPrimary) ∈ sr2CFB_capCalls :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_singleton_self _))))))
  exact ⟨sr2CF_coverOK cP _ (sr2CFB_giAxes _ pP) (sr2CFD_valid mP) hP,
    sr2CF_coverOK c1a _ (sr2CFB_giAxes _ p1a) (sr2CFD_valid m1a) h1a,
    sr2CF_coverOK c1b _ (sr2CFB_giAxes _ p1b) (sr2CFD_valid m1b) h1b,
    sr2CF_coverOK c2a _ (sr2CFB_giAxes _ p2a) (sr2CFD_valid m2a) h2a,
    sr2CF_coverOK c2b _ (sr2CFB_giAxes _ p2b) (sr2CFD_valid m2b) h2b,
    sr2CF_coverOK c3a _ (sr2CFB_giAxes _ p3a) (sr2CFD_valid m3a) h3a,
    sr2CF_coverOK c4b _ (sr2CFB_giAxes _ p4b) (sr2CFD_valid m4b) h4b⟩

/-- **W23 cap bridge** (`type_of% @sr2cb_bridge`), modulo the radial facts. -/
theorem sr2CFD_bridge_of (h : Sr2CFDAllRadialOK) : Sr2CapBridgeOK :=
  sr2CFB_bridge_of (sr2CFD_allLeaf h)

/-- **R6 primary price** (`type_of% @sr2pl_primaryPrice`), modulo the primary tree's radial
fact. -/
theorem sr2CFD_primaryPrice_of (h : Sr2CFRadialOK cdP_gs cdP_st cdP_s0 cdP_s1 cdP_s2) :
    Sr2PrimaryPriceOK := by
  obtain ⟨cP, -⟩ := capCert_all
  have mP : (sr2CFB_ofAx cdP_ax, Sr2Fan.capPrimary) ∈ sr2CFB_capCalls :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_singleton_self _))))))
  exact sr2CFB_primaryPrice_of
    (sr2CF_coverOK cP _ (sr2CFB_giAxes _ sr2CFB_c_pos.1) (sr2CFD_valid mP) h)

end Sr2CFDone

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# W23 / R6: the cap bridge and the primary price (ModSr2CapFinalStubsDone)

* `sr2CFS_radialOK`: a certified cap tree satisfies `Sr2CFRadialOK` (CapBoost's
  `sr2Bst_radial`, with the tree's `groupsWF`, `formsOK`, attachment and cuts).
* `sr2cb_bridge_done : type_of% @sr2cb_bridge` and
  `sr2pl_primaryPrice_done : type_of% @sr2pl_primaryPrice` (through `sr2CFD_bridge_of` and
  `sr2CFD_primaryPrice_of`, ModSr2CapFinalDone).
-/

namespace APSPResearch
namespace Modular

open Sr2Cap

theorem sr2CFS_radialOK {ax : Axes} {st : Settings} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List FT)}
    {skel : Node Unit} (hcert : CapTreeCert ax st τ0 τ1 τ2 gs skel) (a : IncAxes)
    (hax : Sr2GIAxes ax a) : Sr2CFRadialOK gs st τ0 τ1 τ2 := by
  obtain ⟨hok, hwf, ⟨bs, hgs⟩, hcutsB, -⟩ := hcert
  exact fun C u hu h0 h1 h2 B hB side a' b' un hside gu gz t1 t2 hchk x hx =>
    sr2Bst_radial hwf hgs hok a hax (sr2CF_cuts_real hcutsB).1 C u hu h0 h1 h2 B hB side a' b' un
      hside gu gz t1 t2 hchk x hx

theorem sr2CFS_allRadial : Sr2CFDAllRadialOK := by
  obtain ⟨cP, c1a, c1b, c2a, c2b, c3a, c4b⟩ := capCert_all
  obtain ⟨pP, p1a, p1b, p2a, p2b, p3a, p4b⟩ := sr2CFB_c_pos
  exact ⟨sr2CFS_radialOK cP _ (sr2CFB_giAxes _ pP), sr2CFS_radialOK c1a _ (sr2CFB_giAxes _ p1a),
    sr2CFS_radialOK c1b _ (sr2CFB_giAxes _ p1b), sr2CFS_radialOK c2a _ (sr2CFB_giAxes _ p2a),
    sr2CFS_radialOK c2b _ (sr2CFB_giAxes _ p2b), sr2CFS_radialOK c3a _ (sr2CFB_giAxes _ p3a),
    sr2CFS_radialOK c4b _ (sr2CFB_giAxes _ p4b)⟩

namespace SharedRows

/-- **W23: the cap bridge.** -/
theorem sr2cb_bridge_done : stub_pi% @sr2cb_bridge.stmt :=
  sr2CFD_bridge_of sr2CFS_allRadial

/-- **R6: the primary price.** -/
theorem sr2pl_primaryPrice_done : stub_pi% @sr2pl_primaryPrice.stmt :=
  sr2CFD_primaryPrice_of (sr2CFS_radialOK capCert_all.1 _ (sr2CFB_giAxes _ sr2CFB_c_pos.1))

end SharedRows

end Modular
end APSPResearch

end
end

module

public import Submission.M10
public import Submission.M16
public meta import Submission.M3
public import Submission.M35
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# Theorem 17 for the all-edges host

The all-edges host obeys the bound of Theorem 17 with the parameters `D = ⌊n^{1/18}⌋`,
`g = ⌈D^{0.0315}⌉`: `claim_ae_theorem_17₂₆ : Claim.Theorem_17 aeModel strassen paramD₂₆ paramG₂₆`.
Beside the host of Theorem 17 it fills the `n²` marks, `O(n²)`, and makes at most `n²` more scans
of `O(√D/g)` steps, `O(n² √D/g)`; both are within the third term `n² D g`.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## From a host to the claim -/

/-- `claim17_of_host` for the all-edges task. -/
theorem aeClaim17_of_host (MM : ℕ → ℝ) (D g : ℕ → ℕ) (time : (List ℕ → ℕ) → ℕ → ℕ → ℕ)
    (need : (List ℕ → Need) → ℕ → ℕ → Need)
    (host : ∀ (Q : Program) (pS : ℕ) (Tn : List ℕ → ℕ) (r : List ℕ → Need), PolyNeedN r →
      SolvesN lopDetectTask Q pS Tn r →
      ∃ (R : Program) (p' : ℕ), Solves aeTask (Q ++ R) p' (time Tn) (need r) ∧ PolyNeed (need r))
    (bound : ObeysBound17 MM D g time) :
    Claim.Theorem_17 aeModel MM D g := by
  obtain ⟨C, hC, bound⟩ := bound
  refine ⟨C, hC, fun T hT => ?_⟩
  obtain ⟨Q, pS, Tn, r, hpoly, hsolves, hle⟩ := hT
  obtain ⟨R, p', hs, hp⟩ := host Q pS Tn r hpoly hsolves
  exact ⟨timeUpTo (time Tn), hs.solvedIn hp, fun n κ u h16 hDn hg1 hg hκ hu =>
    timeUpTo_le fun U hU =>
      bound Tn T hle n U κ h16 hDn hg1 hg hκ (hU.trans (max_le hu (by positivity)))⟩

/-! ## The need -/

/-- The need of the all-edges host is polynomial if that of the host of Theorem 17 is. -/
theorem aeHostNeed_poly {Dfun Gfun wD wG : ℕ → ℕ} {need : List ℕ → Need}
    (h : PolyNeed (hostNeed Dfun Gfun wD wG need)) :
    PolyNeed (aeHostNeed Dfun Gfun wD wG need) := by
  have hw : PolyBounded fun n U => (hostNeed Dfun Gfun wD wG need n U).word :=
    h.word PolyBounded.fst PolyBounded.snd
  have hc : PolyBounded fun n U => (hostNeed Dfun Gfun wD wG need n U).cells :=
    h.cells PolyBounded.fst PolyBounded.snd
  have hd : PolyBounded fun n U => (hostNeed Dfun Gfun wD wG need n U).depth :=
    h.depth PolyBounded.fst PolyBounded.snd
  unfold aeHostNeed
  poly_need [hw, hc, hd, PolyBounded.fst]

/-! ## The time -/

private theorem steps_tScanCall :
    Steps (fun θ => tScanCall (pieceSizeNat θ.D θ.g)) fun θ => Real.sqrt θ.D / θ.g := by
  have hone : ∀ θ : CostParams, θ.Hyp → 1 ≤ Real.sqrt θ.D / θ.g := fun θ hθ =>
    (one_le_div hθ.g_pos).2 hθ.hgD
  have hpiece : Steps (fun θ => pieceSizeNat θ.D θ.g) fun θ => Real.sqrt θ.D / θ.g := by
    refine Dominated.of_le_const_mul (C := 2) (by norm_num) fun θ hθ => ?_
    have hlt : (pieceSizeNat θ.D θ.g : ℝ) * θ.g < (Nat.sqrt θ.D : ℝ) + θ.g := by
      exact_mod_cast Nat.ceilDiv_mul_lt (a := Nat.sqrt θ.D) hθ.hg
    rw [← mul_div_assoc, le_div_iff₀ hθ.g_pos]
    linarith [hlt, Real.nat_sqrt_le_real_sqrt (a := θ.D), hθ.hgD]
  exact (hpiece.const_mul.add (.const hone)).add (.const hone)

/-- A scan with the bookkeeping of the marks. -/
private theorem steps_tScanCall20 :
    Steps (fun θ => tScanCall (pieceSizeNat θ.D θ.g) + 20) fun θ => Real.sqrt θ.D / θ.g :=
  steps_tScanCall.add (.const fun θ hθ => (one_le_div hθ.g_pos).2 hθ.hgD)

private theorem kappaOf_le_of_hyp {θ : CostParams} (hθ : θ.Hyp) : kappaOf θ.n θ.U ≤ θ.κ := by
  rcases Nat.eq_zero_or_pos θ.U with hU | hU
  · simp [kappaOf, hU, hθ.hκ]
  · exact kappaOf_le ((by norm_num : 2 ≤ 16).trans hθ.sixteen_le_n) hU hθ.hκ hθ.hUn

private theorem steps_falsePositiveBound :
    Steps (fun θ => falsePositiveBound θ.n θ.U θ.D + 1) fun θ =>
      θ.κ * (θ.n : ℝ) ^ 3 * Real.log θ.n / Real.sqrt θ.D := by
  have hconst : 0 ≤ Hashing.falsePositiveConst :=
    zero_le_one.trans Hashing.one_le_falsePositiveConst
  refine Steps.add ?_ (.const fun θ hθ => ?_)
  · refine Dominated.of_le_const_mul hconst fun θ hθ => (Nat.floor_le ?_).trans ?_
    · have hκ' : 0 ≤ kappaOf θ.n θ.U := zero_le_one.trans (one_le_kappaOf θ.n θ.U)
      positivity
    · gcongr
      exact kappaOf_le_of_hyp hθ
  · rw [one_le_div hθ.sqrt_pos]
    calc Real.sqrt θ.D ≤ mon 1 0 0 θ := by simpa [mon_eq] using hθ.sqrt_le_n
      _ ≤ mon 3 0 1 θ := Scale.mon_le_mon (by decide) hθ
      _ = θ.κ * (θ.n : ℝ) ^ 3 * Real.log θ.n := by
          rw [mon_eq]
          ring

/-- `n²` steps of `O(√D/g)` are within `n² D g`. -/
private theorem sqrt_div_mul_le_termBuild {θ : CostParams} (hθ : θ.Hyp) :
    Real.sqrt θ.D / θ.g * (θ.n : ℝ) ^ 2 ≤ termBuild θ.n θ.D θ.g := by
  have hg := hθ.one_le_g
  have hs := hθ.one_le_sqrt
  have hsq : Real.sqrt θ.D * Real.sqrt θ.D = θ.D := Real.mul_self_sqrt θ.D.cast_nonneg
  have h1 : Real.sqrt θ.D / θ.g ≤ Real.sqrt θ.D := div_le_self (by positivity) hg
  have h2 : Real.sqrt θ.D ≤ (θ.D : ℝ) * θ.g := by nlinarith
  rw [termBuild]
  have hn : 0 ≤ (θ.n : ℝ) ^ 2 := by positivity
  nlinarith

/-- **The scans of the all-edges host**: at most `F(p) + n²` scans of `O(√D/g)` steps. -/
private theorem steps_aeScans :
    Steps (fun θ => (tScanCall (pieceSizeNat θ.D θ.g) + 20) *
      (falsePositiveBound θ.n θ.U θ.D + θ.n * θ.n)) budget := by
  have h1 : Steps (fun θ => (tScanCall (pieceSizeNat θ.D θ.g) + 20) *
      (falsePositiveBound θ.n θ.U θ.D + 1)) budget := by
    refine (steps_tScanCall20.mul steps_falsePositiveBound).mono_right fun θ hθ =>
      le_trans (le_of_eq ?_) (termScans_le_budget θ)
    have hr : 0 < Real.sqrt θ.D := hθ.sqrt_pos
    have hg : (0 : ℝ) < θ.g := hθ.g_pos
    unfold termScans
    field_simp
  have hnn : StepsMon (fun θ => θ.n * θ.n) 2 0 0 := by growth [steps_n]
  have h2 : Steps (fun θ => (tScanCall (pieceSizeNat θ.D θ.g) + 20) * (θ.n * θ.n)) budget := by
    refine (steps_tScanCall20.mul (steps_of_softO hnn)).mono_right fun θ hθ => ?_
    have : costScale.mon ![2, 0, 0] θ = (θ.n : ℝ) ^ 2 := by
      simpa using mon_eq 2 0 0 θ
    rw [this]
    exact (sqrt_div_mul_le_termBuild hθ).trans (termBuild_le_budget hθ)
  refine (h1.add h2).mono_left fun θ hθ => ?_
  rw [← Nat.mul_add]
  gcongr
  have hn := hθ.one_le_n_nat
  have : 1 ≤ θ.n * θ.n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  omega

private theorem steps_instances : Steps (fun θ => 4 * θ.n * θ.g) fun θ => (θ.n : ℝ) * θ.g :=
  (Steps.const_mul (Dominated.refl _ _)).mul (Dominated.refl _ _)

private theorem steps_tWrites :
    StepsMon (fun θ => tWrites θ.n θ.D (pieceSizeNat θ.D θ.g)) 1 2 0 := by
  unfold tWrites
  growth [steps_tWriteX, steps_tWriteY]

private theorem steps_instances_mul_tWrites :
    Steps (fun θ => 4 * θ.n * θ.g * tWrites θ.n θ.D (pieceSizeNat θ.D θ.g)) budget :=
  (steps_instances.mul (steps_of_softO steps_tWrites)).mono_right fun θ hθ =>
    le_trans (le_of_eq (by
      simp only [termBuild, mon_eq, pow_zero, mul_one, pow_one, Real.sq_sqrt θ.D.cast_nonneg]
      ring)) (termBuild_le_budget hθ)

/-- Reading the answers of one instance and setting the marks: a constant number of steps for each
query pair. -/
private theorem steps_tAEAnswers :
    Steps (fun θ => tAEAnswers (queryCapNat θ.n θ.D)) fun θ => (θ.n : ℝ) ^ 2 / Real.sqrt θ.D := by
  refine Steps.add (Steps.const_mul (Dominated.of_le fun θ hθ => cast_queryCapNat_le hθ))
    (.const fun θ hθ => ?_)
  rw [one_le_div hθ.sqrt_pos]
  exact hθ.sqrt_le_n.trans (le_self_pow₀ hθ.one_le_n two_ne_zero)

/-- The time of the all-edges host without the calls of the solver. -/
private noncomputable def aeRest (tD tG : ℕ → ℕ) (θ : CostParams) : ℕ :=
  fillTime (θ.n * θ.n) + 40 + hostSetup tD tG θ.n θ.D + aeHostMain (fun _ => 0) θ.n θ.U θ.D θ.g

private theorem supTime_zero (n D cap : ℕ) : supTime (fun _ => 0) n D cap = 0 := by
  simp [supTime]

private theorem not_smallCase_of_hyp {θ : CostParams} (hθ : θ.Hyp) : ¬ SmallCase θ.n θ.D θ.g := by
  have hg : θ.g ≤ Nat.sqrt θ.D := by
    rw [Nat.le_sqrt']
    exact_mod_cast (Real.le_sqrt θ.g.cast_nonneg θ.D.cast_nonneg).1 hθ.hgD
  have hD16 := hθ.hD16
  have hDn := hθ.hDn
  have hg1 := hθ.hg
  unfold SmallCase
  omega

private theorem aeHostTime_eq {θ : CostParams} (hθ : θ.Hyp) {Dfun Gfun : ℕ → ℕ} (tD tG : ℕ → ℕ)
    (Tn : List ℕ → ℕ) (hD : Dfun θ.n = θ.D) (hG : Gfun θ.D = θ.g) :
    aeHostTime Dfun Gfun tD tG Tn θ.n θ.U
      = 4 * θ.n * θ.g * supTime Tn θ.n θ.D (queryCapNat θ.n θ.D) + aeRest tD tG θ := by
  rw [aeHostTime, aeCoreTime, hD, hG, if_neg (not_smallCase_of_hyp hθ), aeRest, aeHostMain,
    aeHostMain, aeLoopBound, aeLoopBound, supTime_zero]
  ring

private noncomputable def restBound (θ : CostParams) : ℝ :=
  (θ.n : ℝ) * θ.g * ((θ.n : ℝ) ^ 2 / Real.sqrt θ.D) + budget θ

private theorem Steps.toRest {t : CostParams → ℕ} (h : Steps t budget) : Steps t restBound :=
  h.mono_right fun θ _ => le_add_of_nonneg_left (by positivity)

private theorem steps_hostSetup {tD tG : ℕ → ℕ} (hD : Steps (fun θ => tD θ.n) budget)
    (hG : Steps (fun θ => tG θ.D) budget) : Steps (fun θ => hostSetup tD tG θ.n θ.D) budget :=
  hD.add hG
  |>.add (by growth [steps_sqrt] : StepsMon _ 0 1 0).withinBuild
  |>.add (Scale.SoftO.const _).withinBuild

private theorem steps_aeLoopBound :
    Steps (fun θ => aeLoopBound (fun _ => 0) θ.n θ.U θ.D θ.g) restBound :=
  steps_instances_mul_tWrites.toRest
  |>.mul_add ((Scale.SoftO.const 0).withinBuild.toRest.mono_left fun θ _ => by
    rw [supTime_zero, Nat.mul_zero])
  |>.mul_add ((steps_instances.mul steps_tAEAnswers).mono_right fun _ hθ =>
    le_add_of_nonneg_right (budget_nonneg hθ))
  |>.add steps_aeScans.toRest
  |>.add (Scale.SoftO.const _).withinBuild.toRest

private theorem steps_fill : Steps (fun θ => fillTime (θ.n * θ.n)) budget := by
  have h : StepsMon (fun θ => 13 * (θ.n * θ.n) + 6) 2 0 0 := by growth [steps_n]
  exact h.withinBuild

private theorem steps_aeRest {tD tG : ℕ → ℕ} (hD : Steps (fun θ => tD θ.n) budget)
    (hG : Steps (fun θ => tG θ.D) budget) : Steps (aeRest tD tG) restBound :=
  (steps_fill.toRest.add (Scale.SoftO.const _).withinBuild.toRest).add
    (steps_hostSetup hD hG).toRest |>.add <|
    steps_chooseTime.toRest
    |>.add steps_tQueryCapNat.withinBuild.toRest
    |>.add steps_tCeilDiv_piece.withinBuild.toRest
    |>.add steps_tCeilDiv_num.withinBuild.toRest
    |>.add steps_tBitLen.withinScans.toRest
    |>.add steps_tDblTable.withinScans.toRest
    |>.add ((Scale.SoftO.const _).mul steps_tResidues).withinScans.toRest
    |>.add steps_tClasses.withinBuild.toRest
    |>.add steps_tChunks.withinBuild.toRest
    |>.add steps_aeLoopBound
    |>.add (Scale.SoftO.const _).withinBuild.toRest

private theorem cast_supTime_le {Tn : List ℕ → ℕ} {T : ℕ → ℕ → ℕ → ℝ}
    (hT : ∀ n D w w' : ℕ, 1 ≤ n → 1 ≤ D → w ≤ w' → (Tn [n, D, w] : ℝ) ≤ T n D w') {n D : ℕ}
    (hn : 1 ≤ n) (hD : 1 ≤ D) (cap : ℕ) : ((supTime Tn n D cap : ℕ) : ℝ) ≤ T n D cap := by
  obtain ⟨w, hw, hsup⟩ : ∃ w ∈ Finset.range (cap + 1),
      (Finset.range (cap + 1)).sup (fun w => Tn [n, D, w]) = Tn [n, D, w] :=
    Finset.exists_mem_eq_sup _ ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ _
  rw [supTime, hsup]
  exact hT n D w cap hn hD (Nat.lt_succ_iff.1 (Finset.mem_range.1 hw))

/-- **The bound of Theorem 17 for the all-edges host.** -/
theorem obeysBound17_aeHostTime (D g : ℕ → ℕ) {Dfun Gfun tD tG : ℕ → ℕ}
    (hDf : ∀ n, Dfun n = D n) (hGf : ∀ n, 1 ≤ n → Gfun (D n) = g n)
    (hD : Steps (fun θ => tD θ.n) budget) (hG : Steps (fun θ => tG θ.D) budget) :
    ObeysBound17 strassen D g (aeHostTime Dfun Gfun tD tG) := by
  obtain ⟨C, hC, hsteps⟩ := steps_aeRest hD hG
  refine ⟨C, hC, fun Tn T hT n U κ h16 hDn hg1 hg hκ hU => ?_⟩
  have hθ : CostParams.Hyp ⟨n, D n, g n, U, κ⟩ := ⟨h16, hDn, hg1, hg, hκ, hU⟩
  have hn1 : 1 ≤ n := hθ.one_le_n_nat
  have hD1 : 1 ≤ D n := hθ.one_le_D_nat
  have hsolver := cast_supTime_le hT hn1 hD1 (queryCapNat n (D n))
  have hrest : (aeRest tD tG ⟨n, D n, g n, U, κ⟩ : ℝ)
      ≤ C * ((n : ℝ) * g n * ((n : ℝ) ^ 2 / Real.sqrt (D n)) + budget ⟨n, D n, g n, U, κ⟩) :=
    hsteps _ hθ
  have hquery : 0 ≤ C * ((n : ℝ) * g n * ((n : ℝ) ^ 2 / Real.sqrt (D n))) := by positivity
  rw [aeHostTime_eq hθ tD tG Tn (hDf n) (hGf n hn1)]
  rw [queryCapNat_eq n hD1] at hsolver ⊢
  push_cast
  calc 4 * (n : ℝ) * g n * (supTime Tn n (D n) (queryCap n (D n)) : ℝ)
        + (aeRest tD tG ⟨n, D n, g n, U, κ⟩ : ℝ)
      ≤ 4 * (n : ℝ) * g n * T n (D n) (queryCap n (D n))
        + C * ((n : ℝ) * g n * ((n : ℝ) ^ 2 / Real.sqrt (D n)) + budget ⟨n, D n, g n, U, κ⟩) := by
        gcongr
    _ ≤ bound17 strassen D g C T n κ := by
        unfold bound17 budget
        linarith [hquery]

/-! ## The parameter routines `D = ⌊n^{1/18}⌋`, `g = ⌈D^{0.0315}⌉` -/

private def paramProcs (o : ℕ) : Program :=
  [powLtBody, rootCeilBody o, d26Body (o + 1), g26Body (o + 1)]

private def wD26 (n : ℕ) : ℕ := (n + 1) * (paramD₂₆Nat n + 1) + 19

private def wG26 (D : ℕ) : ℕ := D ^ 63 * paramG₂₆Nat D + 2001

private theorem paramProcs_get (Q R : Program) {i : ℕ} {body : Stmt}
    (h : (paramProcs Q.length)[i]? = some body) :
    (Q ++ paramProcs Q.length ++ R)[Q.length + i]? = some body := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact getElem?_append_of_eq_some h R

private theorem paramProc_d26 (Q R : Program) :
    ParamProc (Q ++ paramProcs Q.length ++ R) (Q.length + 2) paramD₂₆Nat tD26 wD26 := by
  intro lim d x μ _ _ hw hd
  exact ⟨_, paramProcs_get Q R (i := 2) rfl, d26_spec (paramProcs_get Q R (i := 1) rfl)
    (paramProcs_get Q R (i := 0) rfl) hw (by omega)⟩

private theorem paramProc_g26 (Q R : Program) :
    ParamProc (Q ++ paramProcs Q.length ++ R) (Q.length + 3) paramG₂₆Nat tG26 wG26 := by
  intro lim d x μ hx _ hw hd
  exact ⟨_, paramProcs_get Q R (i := 3) rfl, g26_spec (paramProcs_get Q R (i := 1) rfl)
    (paramProcs_get Q R (i := 0) rfl) hx hw (by omega)⟩

private theorem polyBounded_paramD₂₆Nat : PolyBounded fun n _ => paramD₂₆Nat n :=
  PolyBounded.fst.of_le fun n _ => paramD₂₆Nat_le n

private theorem polyBounded_paramG₂₆Nat {D : ℕ → ℕ} (hD : PolyBounded fun n _ => D n) :
    PolyBounded fun n _ => paramG₂₆Nat (D n) :=
  (by growth_poly [hD] : PolyBounded fun n _ => D n + 1).of_le fun n _ => by
    rcases Nat.eq_zero_or_pos (D n) with h0 | hpos
    · simp [h0, paramG₂₆Nat, rootCeil]
    · exact (paramG₂₆Nat_le hpos).trans (Nat.le_succ _)

private theorem polyBounded_wD26 : PolyBounded fun n _ => wD26 n := by
  unfold wD26
  growth_poly [polyBounded_paramD₂₆Nat]

private theorem polyBounded_wG26 : PolyBounded fun n _ => wG26 (paramD₂₆Nat n) := by
  unfold wG26
  growth_poly [polyBounded_paramD₂₆Nat, polyBounded_paramG₂₆Nat polyBounded_paramD₂₆Nat]

private theorem steps_paramD₂₆Nat : StepsMon (fun θ => paramD₂₆Nat θ.n) 1 0 0 :=
  steps_n.of_le fun θ _ => paramD₂₆Nat_le θ.n

private theorem steps_tD26 : StepsMon (fun θ => tD26 θ.n) 1 0 0 := by
  unfold tD26
  growth [steps_paramD₂₆Nat]

private theorem steps_tG26 : StepsMon (fun θ => tG26 θ.D) 0 2 0 := by
  have hg : StepsMon (fun θ => paramG₂₆Nat θ.D) 0 2 0 :=
    steps_D.of_le fun _ hθ => paramG₂₆Nat_le hθ.one_le_D_nat
  unfold tG26
  growth [hg]

/-- **Theorem 17 for the all-edges host**, with `D := ⌊n^{1/18}⌋` and `g := ⌈D^{0.0315}⌉`. -/
theorem claim_ae_theorem_17₂₆ : Claim.Theorem_17 aeModel strassen paramD₂₆ paramG₂₆ := by
  refine aeClaim17_of_host strassen paramD₂₆ paramG₂₆
    (aeHostTime paramD₂₆Nat paramG₂₆Nat tD26 tG26)
    (aeHostNeed paramD₂₆Nat paramG₂₆Nat wD26 wG26) (fun Q pS Tn r hr hs => ?_)
    (obeysBound17_aeHostTime paramD₂₆ paramG₂₆ paramD₂₆Nat_eq (fun _ hn => paramG₂₆Nat_eq hn)
      steps_tD26.withinBuild steps_tG26.withinBuild)
  have h := ae_solves (P₀ := Q ++ paramProcs Q.length) (hs.append _) (paramProc_d26 Q)
    (paramProc_g26 Q) (fun _ hn => one_le_paramD₂₆Nat hn)
  rw [List.append_assoc] at h
  exact ⟨_, _, h, aeHostNeed_poly (hostNeed_poly polyBounded_paramD₂₆Nat
    (polyBounded_paramG₂₆Nat polyBounded_paramD₂₆Nat) polyBounded_wD26 polyBounded_wG26 hr)⟩

end Light.Sec3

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
# Shared-rows 2.8532298: integer polynomials and decision trees in Light (`ModSr2FamTreePoly`)

Generic machinery for the RAM builders of the family trees (`ModSr2FamTreeRoute`,
`ModSr2FamTreeSpec`):

* `Sr2fpPoly`: integer polynomial syntax (constants, variables, `+ - *`), its evaluation in any
  commutative ring (`eval`), and its compilation to a Light `Expr` (`toExpr`). The compiled
  expression is safe, with the right value, if the word holds `((V+2)(M+1))^size`, where `V` bounds
  the variables and `M` the constants (`sr2fp_toExpr_gives`). Its cost is at most
  `(c+3)·size` when every variable costs at most `c` (`sr2fp_toExpr_cost`).
* Homogenization `homog`: `homog t` at `(L, L·x)` equals `L^deg t · t(x)` (`sr2fp_homog_eval`).
* `Sr2fpDL α`: decision trees with polynomial sign tests (`test g pos neg`, `neg` iff `g < 0`) and
  tests `p < c` on a population index (`ptest`). `compile` turns them into nested `ite`
  (`sr2fp_compile_ends`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Polynomials -/

/-- Integer polynomial syntax over variables `0, 1, 2, …`. -/
inductive Sr2fpPoly : Type
  | const (c : ℤ)
  | var (i : ℕ)
  | add (a b : Sr2fpPoly)
  | sub (a b : Sr2fpPoly)
  | mul (a b : Sr2fpPoly)
  deriving Repr

namespace Sr2fpPoly

/-- Evaluation in a commutative ring. -/
def eval {β : Type} [CommRing β] (ρ : ℕ → β) : Sr2fpPoly → β
  | const c => (c : β)
  | var i => ρ i
  | add a b => a.eval ρ + b.eval ρ
  | sub a b => a.eval ρ - b.eval ρ
  | mul a b => a.eval ρ * b.eval ρ

/-- Number of nodes. -/
def size : Sr2fpPoly → ℕ
  | const _ => 1
  | var _ => 1
  | add a b => a.size + b.size + 1
  | sub a b => a.size + b.size + 1
  | mul a b => a.size + b.size + 1

/-- Largest absolute value of a constant. -/
def cmax : Sr2fpPoly → ℕ
  | const c => c.natAbs
  | var _ => 0
  | add a b => max a.cmax b.cmax
  | sub a b => max a.cmax b.cmax
  | mul a b => max a.cmax b.cmax

/-- One more than the largest variable index (0 if there is none). -/
def nvar : Sr2fpPoly → ℕ
  | const _ => 0
  | var i => i + 1
  | add a b => max a.nvar b.nvar
  | sub a b => max a.nvar b.nvar
  | mul a b => max a.nvar b.nvar

/-- Syntactic degree (an upper bound on the degree). -/
def deg : Sr2fpPoly → ℕ
  | const _ => 0
  | var _ => 1
  | add a b => max a.deg b.deg
  | sub a b => max a.deg b.deg
  | mul a b => a.deg + b.deg

/-- Compilation to a Light expression; variable `i` becomes `ρ i`. -/
def toExpr (ρ : ℕ → Expr) : Sr2fpPoly → Expr
  | const (.ofNat n) => k n
  | const (.negSucc n) => k 0 -' k (n + 1)
  | var i => ρ i
  | add a b => a.toExpr ρ +' b.toExpr ρ
  | sub a b => a.toExpr ρ -' b.toExpr ρ
  | mul a b => a.toExpr ρ *' b.toExpr ρ


/-- Evaluation commutes with ring homomorphisms (here: the cast `ℤ → β`). -/
theorem eval_intCast {β : Type} [CommRing β] (ρ : ℕ → ℤ) (t : Sr2fpPoly) :
    t.eval (fun i => (ρ i : β)) = ((t.eval ρ : ℤ) : β) := by
  induction t with
  | const c => simp [eval]
  | var i => simp [eval]
  | add a b iha ihb => simp [eval, iha, ihb]
  | sub a b iha ihb => simp [eval, iha, ihb]
  | mul a b iha ihb => simp [eval, iha, ihb]


end Sr2fpPoly

/-! ## 2. Safety and cost of the compiled expression -/

private theorem sr2fp_pow_mono {W a b : ℕ} (hW : 1 ≤ W) (h : a ≤ b) : W ^ a ≤ W ^ b :=
  Nat.pow_le_pow_right hW h

private theorem sr2fp_two_le {V M : ℕ} : 2 ≤ (V + 2) * (M + 1) := by nlinarith

/-- The arithmetic step of an operation: `|x|, |y|` below `W^a, W^b` give
`|x ∘ y| < W^(a+b+1)` for `∘ ∈ {+, -, *}`. -/
private theorem sr2fp_op_bound {W a b : ℕ} (hW : 2 ≤ W) {x y : ℤ} (hx : |x| < ((W ^ a : ℕ) : ℤ))
    (hy : |y| < ((W ^ b : ℕ) : ℤ)) :
    |x + y| < ((W ^ (a + b + 1) : ℕ) : ℤ) ∧ |x - y| < ((W ^ (a + b + 1) : ℕ) : ℤ) ∧
      |x * y| < ((W ^ (a + b + 1) : ℕ) : ℤ) := by
  have hA : 1 ≤ W ^ a := Nat.one_le_pow _ _ (by omega)
  have hB : 1 ≤ W ^ b := Nat.one_le_pow _ _ (by omega)
  have hE : ((W ^ (a + b + 1) : ℕ) : ℤ) = ((W ^ a : ℕ) : ℤ) * ((W ^ b : ℕ) : ℤ) * (W : ℤ) := by
    rw [pow_succ, pow_add]; push_cast; ring
  have hW' : (2 : ℤ) ≤ (W : ℤ) := by exact_mod_cast hW
  have hA' : (1 : ℤ) ≤ ((W ^ a : ℕ) : ℤ) := by exact_mod_cast hA
  have hB' : (1 : ℤ) ≤ ((W ^ b : ℕ) : ℤ) := by exact_mod_cast hB
  set A : ℤ := ((W ^ a : ℕ) : ℤ)
  set B : ℤ := ((W ^ b : ℕ) : ℤ)
  rw [hE]
  have h1 : |x + y| < A * B * W := by
    calc |x + y| ≤ |x| + |y| := abs_add_le x y
      _ < A + B := by linarith
      _ ≤ A * B * 2 := by nlinarith
      _ ≤ A * B * W := by nlinarith
  have h2 : |x - y| < A * B * W := by
    calc |x - y| ≤ |x| + |y| := abs_sub _ _
      _ < A + B := by linarith
      _ ≤ A * B * 2 := by nlinarith
      _ ≤ A * B * W := by nlinarith
  have h3 : |x * y| < A * B * W := by
    rw [abs_mul]
    have hx0 := abs_nonneg x
    have hy0 := abs_nonneg y
    calc |x| * |y| ≤ |x| * B := mul_le_mul_of_nonneg_left hy.le hx0
      _ < A * B := by nlinarith
      _ ≤ A * B * W := by nlinarith
  exact ⟨h1, h2, h3⟩

/-- **The compiled polynomial is safe and has the right value**, if the variables it reads have
values `env i` of absolute value at most `V`, its constants are at most `M`, and the word holds
`((V+2)(M+1))^size`. Its value is then below that bound. -/
theorem sr2fp_toExpr_gives {lim : Limits} {σ : State} {ρ : ℕ → Expr} {env : ℕ → ℤ} {V M : ℕ}
    (t : Sr2fpPoly) (hρ : ∀ i < t.nvar, SrGives lim σ (ρ i) (env i))
    (hV : ∀ i < t.nvar, |env i| ≤ V) (hM : t.cmax ≤ M)
    (hw : ((((V + 2) * (M + 1)) ^ t.size : ℕ) : ℤ) ≤ lim.word) :
    SrGives lim σ (t.toExpr ρ) (t.eval env) ∧
      |t.eval env| < ((((V + 2) * (M + 1)) ^ t.size : ℕ) : ℤ) := by
  have hW2 : 2 ≤ (V + 2) * (M + 1) := sr2fp_two_le
  set W := (V + 2) * (M + 1) with hWdef
  induction t with
  | const c =>
    simp only [Sr2fpPoly.size, pow_one] at hw ⊢
    simp only [Sr2fpPoly.cmax] at hM
    have hcW : (c.natAbs : ℤ) < (W : ℤ) := by
      have : c.natAbs < W := by rw [hWdef]; nlinarith
      exact_mod_cast this
    have habs : |c| < (W : ℤ) := by rw [Int.abs_eq_natAbs]; exact hcW
    refine ⟨?_, by simpa [Sr2fpPoly.eval] using habs⟩
    cases c with
    | ofNat n =>
      have hn : (n : ℤ) ≤ lim.word := by
        have : ((Int.ofNat n).natAbs : ℤ) = n := by simp
        omega
      exact ⟨by simpa [Sr2fpPoly.toExpr, Expr.Safe] using hn, by simp [Sr2fpPoly.toExpr,
        Sr2fpPoly.eval, Expr.val]⟩
    | negSucc n =>
      have hn : ((n + 1 : ℕ) : ℤ) ≤ lim.word := by
        have : ((Int.negSucc n).natAbs : ℤ) = ((n + 1 : ℕ) : ℤ) := by simp [Int.natAbs_negSucc]
        omega
      refine ⟨⟨by simp [Expr.Safe]; omega, by simpa [Expr.Safe] using hn, ?_⟩, ?_⟩
      · simp only [Op.eval, Expr.val]; push_cast at hn ⊢
        rw [abs_le]; constructor <;> omega
      · simp [Sr2fpPoly.toExpr, Sr2fpPoly.eval, Expr.val, Op.eval, Int.negSucc_eq]
  | var i =>
    have hi : i < (Sr2fpPoly.var i).nvar := by simp [Sr2fpPoly.nvar]
    refine ⟨hρ i hi, ?_⟩
    simp only [Sr2fpPoly.eval, Sr2fpPoly.size, pow_one]
    have := hV i hi
    have : (V : ℤ) < (W : ℤ) := by
      have : V < W := by rw [hWdef]; nlinarith
      exact_mod_cast this
    omega
  | add a b iha ihb =>
    simp only [Sr2fpPoly.size] at hw ⊢
    simp only [Sr2fpPoly.cmax, max_le_iff] at hM
    have hwa : ((W ^ a.size : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast sr2fp_pow_mono (by omega) (by omega)) hw
    have hwb : ((W ^ b.size : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast sr2fp_pow_mono (by omega) (by omega)) hw
    obtain ⟨ga, ba⟩ := iha (fun i hi => hρ i (by simp [Sr2fpPoly.nvar]; omega))
      (fun i hi => hV i (by simp [Sr2fpPoly.nvar]; omega)) hM.1 hwa
    obtain ⟨gb, bb⟩ := ihb (fun i hi => hρ i (by simp [Sr2fpPoly.nvar]; omega))
      (fun i hi => hV i (by simp [Sr2fpPoly.nvar]; omega)) hM.2 hwb
    have hb := (sr2fp_op_bound hW2 ba bb).1
    refine ⟨⟨⟨ga.1, gb.1, ?_⟩, ?_⟩, by simpa [Sr2fpPoly.eval] using hb⟩
    · simp only [Op.eval, ga.2, gb.2]; exact le_trans hb.le hw
    · simp [Sr2fpPoly.toExpr, Sr2fpPoly.eval, Expr.val, Op.eval, ga.2, gb.2]
  | sub a b iha ihb =>
    simp only [Sr2fpPoly.size] at hw ⊢
    simp only [Sr2fpPoly.cmax, max_le_iff] at hM
    have hwa : ((W ^ a.size : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast sr2fp_pow_mono (by omega) (by omega)) hw
    have hwb : ((W ^ b.size : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast sr2fp_pow_mono (by omega) (by omega)) hw
    obtain ⟨ga, ba⟩ := iha (fun i hi => hρ i (by simp [Sr2fpPoly.nvar]; omega))
      (fun i hi => hV i (by simp [Sr2fpPoly.nvar]; omega)) hM.1 hwa
    obtain ⟨gb, bb⟩ := ihb (fun i hi => hρ i (by simp [Sr2fpPoly.nvar]; omega))
      (fun i hi => hV i (by simp [Sr2fpPoly.nvar]; omega)) hM.2 hwb
    have hb := (sr2fp_op_bound hW2 ba bb).2.1
    refine ⟨⟨⟨ga.1, gb.1, ?_⟩, ?_⟩, by simpa [Sr2fpPoly.eval] using hb⟩
    · simp only [Op.eval, ga.2, gb.2]; exact le_trans hb.le hw
    · simp [Sr2fpPoly.toExpr, Sr2fpPoly.eval, Expr.val, Op.eval, ga.2, gb.2]
  | mul a b iha ihb =>
    simp only [Sr2fpPoly.size] at hw ⊢
    simp only [Sr2fpPoly.cmax, max_le_iff] at hM
    have hwa : ((W ^ a.size : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast sr2fp_pow_mono (by omega) (by omega)) hw
    have hwb : ((W ^ b.size : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast sr2fp_pow_mono (by omega) (by omega)) hw
    obtain ⟨ga, ba⟩ := iha (fun i hi => hρ i (by simp [Sr2fpPoly.nvar]; omega))
      (fun i hi => hV i (by simp [Sr2fpPoly.nvar]; omega)) hM.1 hwa
    obtain ⟨gb, bb⟩ := ihb (fun i hi => hρ i (by simp [Sr2fpPoly.nvar]; omega))
      (fun i hi => hV i (by simp [Sr2fpPoly.nvar]; omega)) hM.2 hwb
    have hb := (sr2fp_op_bound hW2 ba bb).2.2
    refine ⟨⟨⟨ga.1, gb.1, ?_⟩, ?_⟩, by simpa [Sr2fpPoly.eval] using hb⟩
    · simp only [Op.eval, ga.2, gb.2]; exact le_trans hb.le hw
    · simp [Sr2fpPoly.toExpr, Sr2fpPoly.eval, Expr.val, Op.eval, ga.2, gb.2]

/-- Cost of the compiled polynomial. -/
theorem sr2fp_toExpr_cost {ρ : ℕ → Expr} {c : ℕ} (t : Sr2fpPoly)
    (hρ : ∀ i < t.nvar, (ρ i).cost ≤ c) : (t.toExpr ρ).cost ≤ (c + 3) * t.size := by
  induction t with
  | const z =>
    cases z <;> simp [Sr2fpPoly.toExpr, Sr2fpPoly.size, Expr.cost]
  | var i =>
    have := hρ i (by simp [Sr2fpPoly.nvar])
    simp only [Sr2fpPoly.toExpr, Sr2fpPoly.size]; omega
  | add a b iha ihb =>
    have h1 := iha fun i hi => hρ i (by simp [Sr2fpPoly.nvar]; omega)
    have h2 := ihb fun i hi => hρ i (by simp [Sr2fpPoly.nvar]; omega)
    simp only [Sr2fpPoly.toExpr, Sr2fpPoly.size, Expr.cost]; nlinarith
  | sub a b iha ihb =>
    have h1 := iha fun i hi => hρ i (by simp [Sr2fpPoly.nvar]; omega)
    have h2 := ihb fun i hi => hρ i (by simp [Sr2fpPoly.nvar]; omega)
    simp only [Sr2fpPoly.toExpr, Sr2fpPoly.size, Expr.cost]; nlinarith
  | mul a b iha ihb =>
    have h1 := iha fun i hi => hρ i (by simp [Sr2fpPoly.nvar]; omega)
    have h2 := ihb fun i hi => hρ i (by simp [Sr2fpPoly.nvar]; omega)
    simp only [Sr2fpPoly.toExpr, Sr2fpPoly.size, Expr.cost]; nlinarith

/-! ## 3. Homogenization -/

namespace Sr2fpPoly

/-- `L^n` in the variable 0. -/
def lpow : ℕ → Sr2fpPoly
  | 0 => const 1
  | n + 1 => mul (var 0) (lpow n)

/-- Homogenization: variable `i` becomes variable `i + 1`, and variable `0` is the scale `L`;
`homog t (L, L·x) = L^deg t · t(x)`. -/
def homog : Sr2fpPoly → Sr2fpPoly
  | const c => const c
  | var i => var (i + 1)
  | add a b => add (mul a.homog (lpow (max a.deg b.deg - a.deg)))
      (mul b.homog (lpow (max a.deg b.deg - b.deg)))
  | sub a b => sub (mul a.homog (lpow (max a.deg b.deg - a.deg)))
      (mul b.homog (lpow (max a.deg b.deg - b.deg)))
  | mul a b => mul a.homog b.homog

/-- The environment `(L, y₀, y₁, …)` of a homogenized polynomial. -/
def henv {β : Type} (L : β) (y : ℕ → β) : ℕ → β
  | 0 => L
  | i + 1 => y i

theorem eval_lpow {β : Type} [CommRing β] (L : β) (y : ℕ → β) (n : ℕ) :
    (lpow n).eval (henv L y) = L ^ n := by
  induction n with
  | zero => simp [lpow, eval]
  | succ n ih => simp [lpow, eval, ih, henv, pow_succ]; ring

end Sr2fpPoly

/-- **Homogenization**: `homog t (L, L·x) = L^deg t · t(x)`. -/
theorem sr2fp_homog_eval {β : Type} [CommRing β] (L : β) (x : ℕ → β) (t : Sr2fpPoly) :
    t.homog.eval (Sr2fpPoly.henv L fun i => L * x i) = L ^ t.deg * t.eval x := by
  induction t with
  | const c => simp [Sr2fpPoly.homog, Sr2fpPoly.eval, Sr2fpPoly.deg]
  | var i => simp [Sr2fpPoly.homog, Sr2fpPoly.eval, Sr2fpPoly.deg, Sr2fpPoly.henv]
  | add a b iha ihb =>
    simp only [Sr2fpPoly.homog, Sr2fpPoly.eval, Sr2fpPoly.eval_lpow, iha, ihb, Sr2fpPoly.deg]
    have ha : L ^ a.deg * L ^ (max a.deg b.deg - a.deg) = L ^ max a.deg b.deg := by
      rw [← pow_add]; congr 1; omega
    have hb : L ^ b.deg * L ^ (max a.deg b.deg - b.deg) = L ^ max a.deg b.deg := by
      rw [← pow_add]; congr 1; omega
    linear_combination (Sr2fpPoly.eval x a) * ha + (Sr2fpPoly.eval x b) * hb
  | sub a b iha ihb =>
    simp only [Sr2fpPoly.homog, Sr2fpPoly.eval, Sr2fpPoly.eval_lpow, iha, ihb, Sr2fpPoly.deg]
    have ha : L ^ a.deg * L ^ (max a.deg b.deg - a.deg) = L ^ max a.deg b.deg := by
      rw [← pow_add]; congr 1; omega
    have hb : L ^ b.deg * L ^ (max a.deg b.deg - b.deg) = L ^ max a.deg b.deg := by
      rw [← pow_add]; congr 1; omega
    linear_combination (Sr2fpPoly.eval x a) * ha - (Sr2fpPoly.eval x b) * hb
  | mul a b iha ihb =>
    simp only [Sr2fpPoly.homog, Sr2fpPoly.eval, iha, ihb, Sr2fpPoly.deg, pow_add]; ring

/-! ## 4. Decision trees -/

/-- A decision tree with leaves in `α`: `test g pos neg` goes to `neg` iff `g < 0`;
`ptest c lt ge` goes to `lt` iff the population index `p < c`. -/
inductive Sr2fpDL (α : Type) : Type
  | leaf (a : α)
  | test (g : Sr2fpPoly) (pos neg : Sr2fpDL α)
  | ptest (c : ℕ) (lt ge : Sr2fpDL α)

namespace Sr2fpDL

variable {α : Type}

/-- The selected leaf, at variables `ρ` and population `p`. -/
def eval {β : Type} [CommRing β] [LinearOrder β] (ρ : ℕ → β) (p : ℕ) : Sr2fpDL α → α
  | leaf a => a
  | test g pos neg => if g.eval ρ < 0 then neg.eval ρ p else pos.eval ρ p
  | ptest c lt ge => if p < c then lt.eval ρ p else ge.eval ρ p

/-- Map the leaves. -/
def map {γ : Type} (f : α → γ) : Sr2fpDL α → Sr2fpDL γ
  | leaf a => leaf (f a)
  | test g pos neg => test g (pos.map f) (neg.map f)
  | ptest c lt ge => ptest c (lt.map f) (ge.map f)

/-- Homogenize the guards. -/
def homT : Sr2fpDL α → Sr2fpDL α
  | leaf a => leaf a
  | test g pos neg => test g.homog pos.homT neg.homT
  | ptest c lt ge => ptest c lt.homT ge.homT

/-- Largest guard size. -/
def gsize : Sr2fpDL α → ℕ
  | leaf _ => 0
  | test g pos neg => max g.size (max pos.gsize neg.gsize)
  | ptest _ lt ge => max lt.gsize ge.gsize

/-- Largest guard constant. -/
def gcmax : Sr2fpDL α → ℕ
  | leaf _ => 0
  | test g pos neg => max g.cmax (max pos.gcmax neg.gcmax)
  | ptest _ lt ge => max lt.gcmax ge.gcmax

/-- Variables read by the guards. -/
def gnvar : Sr2fpDL α → ℕ
  | leaf _ => 0
  | test g pos neg => max g.nvar (max pos.gnvar neg.gnvar)
  | ptest _ lt ge => max lt.gnvar ge.gnvar

/-- Largest population threshold. -/
def pcmax : Sr2fpDL α → ℕ
  | leaf _ => 0
  | test _ pos neg => max pos.pcmax neg.pcmax
  | ptest c lt ge => max c (max lt.pcmax ge.pcmax)

/-- Steps of the tests (a bound: all of them). -/
def tcost : Sr2fpDL α → ℕ
  | leaf _ => 0
  | test g pos neg => 4 * g.size + 3 + pos.tcost + neg.tcost
  | ptest _ lt ge => 5 + lt.tcost + ge.tcost

/-- The leaves (with repetitions). -/
def leaves : Sr2fpDL α → List α
  | leaf a => [a]
  | test _ pos neg => pos.leaves ++ neg.leaves
  | ptest _ lt ge => lt.leaves ++ ge.leaves

/-- Compile to nested `ite`: guards via `ρ`, population via `pe`, leaves via `lf`. -/
def compile (ρ : ℕ → Expr) (pe : Expr) (lf : α → Stmt) : Sr2fpDL α → Stmt
  | leaf a => lf a
  | test g pos neg => .ite (g.toExpr ρ <' k 0) (neg.compile ρ pe lf) (pos.compile ρ pe lf)
  | ptest c lt ge => .ite (pe <' k c) (lt.compile ρ pe lf) (ge.compile ρ pe lf)

theorem eval_map {β γ : Type} [CommRing β] [LinearOrder β] (f : α → γ) (ρ : ℕ → β) (p : ℕ)
    (t : Sr2fpDL α) : (t.map f).eval ρ p = f (t.eval ρ p) := by
  induction t with
  | leaf a => rfl
  | test g pos neg ihp ihn => simp only [map, eval]; split_ifs <;> assumption
  | ptest c lt ge ihl ihg => simp only [map, eval]; split_ifs <;> assumption

theorem eval_mem_leaves {β : Type} [CommRing β] [LinearOrder β] (ρ : ℕ → β) (p : ℕ)
    (t : Sr2fpDL α) : t.eval ρ p ∈ t.leaves := by
  induction t with
  | leaf a => simp [eval, leaves]
  | test g pos neg ihp ihn =>
    simp only [eval, leaves, List.mem_append]; split_ifs
    · exact Or.inr ihn
    · exact Or.inl ihp
  | ptest c lt ge ihl ihg =>
    simp only [eval, leaves, List.mem_append]; split_ifs
    · exact Or.inl ihl
    · exact Or.inr ihg

/-- Evaluation of the guards over `ℤ` agrees with `ℚ`. -/
theorem eval_intCast (ρ : ℕ → ℤ) (p : ℕ) (t : Sr2fpDL α) :
    t.eval (fun i => (ρ i : ℚ)) p = t.eval ρ p := by
  induction t with
  | leaf a => rfl
  | test g pos neg ihp ihn =>
    simp only [eval, Sr2fpPoly.eval_intCast, Int.cast_lt_zero]; split_ifs <;> assumption
  | ptest c lt ge ihl ihg => simp only [eval]; split_ifs <;> assumption


/-- **Homogenized guards** select the same leaf at `(L, L·x)` as the original guards at `x`,
for `L > 0`. -/
theorem eval_homT {β : Type} [CommRing β] [LinearOrder β] [IsStrictOrderedRing β] {L : β}
    (hL : 0 < L) (x : ℕ → β) (p : ℕ) (t : Sr2fpDL α) :
    t.homT.eval (Sr2fpPoly.henv L fun i => L * x i) p = t.eval x p := by
  induction t with
  | leaf a => rfl
  | test g pos neg ihp ihn =>
    simp only [homT, eval, sr2fp_homog_eval, ihp, ihn]
    have hp : 0 < L ^ g.deg := pow_pos hL _
    have : L ^ g.deg * g.eval x < 0 ↔ g.eval x < 0 := by
      constructor
      · intro h; by_contra hc; push Not at hc; nlinarith
      · intro h; nlinarith
    simp only [this]
  | ptest c lt ge ihl ihg => simp only [homT, eval, ihl, ihg]

end Sr2fpDL

/-- **Running a compiled tree**: the tests are safe (their polynomials read variables of absolute
value at most `V` and the word holds `((V+2)(M+1))^S`), take at most `tcost` steps, change nothing,
and the selected leaf's statement runs. -/
theorem sr2fp_compile_ends {α : Type} {lim : Limits} {P : Program} {d : ℕ} {σ : State}
    {ρ : ℕ → Expr} {pe : Expr} {env : ℕ → ℤ} {p : ℕ} {V M S : ℕ} {lf : α → Stmt}
    {Q : α → State → Prop} {Tl : ℕ} (t : Sr2fpDL α)
    (hρ : ∀ i < t.gnvar, SrGives lim σ (ρ i) (env i) ∧ (ρ i).cost ≤ 1)
    (hV : ∀ i < t.gnvar, |env i| ≤ V)
    (hpe : SrGives lim σ pe (p : ℤ)) (hpc : pe.cost ≤ 1)
    (hM : t.gcmax ≤ M) (hS : t.gsize ≤ S)
    (hw : ((((V + 2) * (M + 1)) ^ S : ℕ) : ℤ) ≤ lim.word) (hc : (t.pcmax : ℤ) ≤ lim.word)
    (hleaf : Ends lim P d (lf (t.eval env p)) σ Tl (Q (t.eval env p))) :
    Ends lim P d (t.compile ρ pe lf) σ (Tl + t.tcost) (Q (t.eval env p)) := by
  induction t with
  | leaf a => simpa [Sr2fpDL.compile, Sr2fpDL.tcost, Sr2fpDL.eval] using hleaf
  | test g pos neg ihp ihn =>
    simp only [Sr2fpDL.gnvar] at hρ hV
    simp only [Sr2fpDL.gcmax, Sr2fpDL.gsize, max_le_iff] at hM hS
    simp only [Sr2fpDL.pcmax, Nat.cast_max, max_le_iff] at hc
    have hwg : ((((V + 2) * (M + 1)) ^ g.size : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast Nat.pow_le_pow_right (by nlinarith) hS.1) hw
    obtain ⟨hg, -⟩ := sr2fp_toExpr_gives (env := env) (V := V) (M := M) g
      (fun i hi => (hρ i (by omega)).1) (fun i hi => hV i (by omega)) hM.1 hwg
    have hgc := sr2fp_toExpr_cost (ρ := ρ) (c := 1) g (fun i hi => (hρ i (by omega)).2)
    have hw0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hw
    have hk0 : SrGives lim σ (k 0) 0 := sr_gv_const (by simpa using hw0)
    have hcost : (g.toExpr ρ <' k 0).cost + 1 ≤ 4 * g.size + 3 := by
      simp only [Cond.cost, Expr.cost]; omega
    simp only [Sr2fpDL.compile, Sr2fpDL.tcost, Sr2fpDL.eval] at hleaf ⊢
    refine Ends.iteLast (fun hcnd => ?_) (fun hcnd => ?_) ⟨hg.1, hk0.1⟩ (by omega)
    · have hlt : g.eval env < 0 := by
        simpa [Cond.Holds, hg.2, hk0.2] using hcnd
      simp only [hlt, ite_true] at hleaf ⊢
      exact (ihn (fun i hi => hρ i (by omega)) (fun i hi => hV i (by omega)) hM.2.2 hS.2.2
        hc.2 hleaf).mono (by omega) fun _ h => h
    · have hlt : ¬ g.eval env < 0 := by
        simpa [Cond.Holds, hg.2, hk0.2] using hcnd
      simp only [hlt, ite_false] at hleaf ⊢
      exact (ihp (fun i hi => hρ i (by omega)) (fun i hi => hV i (by omega)) hM.2.1 hS.2.1
        hc.1 hleaf).mono (by omega) fun _ h => h
  | ptest c lt ge ihl ihg =>
    simp only [Sr2fpDL.gnvar] at hρ hV
    simp only [Sr2fpDL.gcmax, Sr2fpDL.gsize, max_le_iff] at hM hS
    simp only [Sr2fpDL.pcmax, Nat.cast_max, max_le_iff] at hc
    have hkc : SrGives lim σ (k c) (c : ℤ) := sr_gv_const hc.1
    have hcost : (pe <' k c).cost + 1 ≤ 5 := by simp only [Cond.cost, Expr.cost]; omega
    simp only [Sr2fpDL.compile, Sr2fpDL.tcost, Sr2fpDL.eval] at hleaf ⊢
    refine Ends.iteLast (fun hcnd => ?_) (fun hcnd => ?_) ⟨hpe.1, hkc.1⟩ (by omega)
    · have hlt : p < c := by
        have : (p : ℤ) < c := by simpa [Cond.Holds, hpe.2, hkc.2] using hcnd
        exact_mod_cast this
      simp only [hlt, ite_true] at hleaf ⊢
      exact (ihl (fun i hi => hρ i (by omega)) (fun i hi => hV i (by omega)) hM.1 hS.1
        hc.2.1 hleaf).mono (by omega) fun _ h => h
    · have hlt : ¬ p < c := by
        have : ¬ (p : ℤ) < c := by simpa [Cond.Holds, hpe.2, hkc.2] using hcnd
        exact_mod_cast this
      simp only [hlt, ite_false] at hleaf ⊢
      exact (ihg (fun i hi => hρ i (by omega)) (fun i hi => hV i (by omega)) hM.2 hS.2
        hc.2.2 hleaf).mono (by omega) fun _ h => h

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
**Design of the callee (mode 0).** All addresses come from the compact descriptor.
1. Extract `srExtractRootTransposedCsr_ends` (root CSR from `InMem`, with `hLv` from `InMem`).
   This gives the full-order child CSR plus `E_CELL_OFF` (cell offsets of the child E, by `(r', j')`).
2. Reduce a COPY of the child CSR to `wRed` via `MOD_TAB` (InMem), then run
   `sr2maEncodeBody` (`sr2maEncode_meets`, mask `MASK_C` row-major: `mI = I_slab`, `mJ = 1`,
   `sr2maMemMask_child`). Keep the full-order E/L arrays for step 4.
3. Child call `SrChildSolves2` at `wRed + s` on `sr2maInst (child.reduce hwRed) childMask s`,
   with eyMask = `childMask` (MASK_C). Its step count is `stepsC … IwM`
   (`reducedSolCountMasked … le_rfl` = merged count, via `sr2ma_card_eq`). Child SCRATCH =
   `SCR + 64·(…)` (`Ok.hneed`); everything needed later must sit below it.
4. `sr2maDownBody` (`sr2maDown_meets`) gives the merged reduced solutions (`sr2ma_list_down`).
5. LIFT (linear). The receiver cell `L(r', i')` of the transposed child is a root E cell, so it
   has card ≤ 1 with unique element `e₀`. A merged solution `(r', j', d', i', l')` therefore
   yields at most one full solution, `x = T(j', i') − e₀ mod 2^w`, and only if `x ∈ E(r', j')`.
   Group the merged solutions by cell `r'·J + j'` (`sr2pmrBuildInv_ends`, nBkt = R·J). Then for
   each cell: `sr2hpIns` its E entries (key = `MOD[E_D[p]]`), and for each solution of the cell
   run `sr2hpFind` on the chain of `d'` with target `x`, emitting the 5-word full solution if
   found; finally `sr2hpClr`. Cost is O(R·J + eOut + IwM + Σ chain lengths + 2^wRed). The
   Σ chain lengths is ≤ `Iw` (unmerged): each (solution, preimage d) is a distinct unmerged
   tuple `(r', j', d, i', e₀)`.
6. Accumulate `sr2hpAcc_ends` over the full solutions; `ModSr2HubPieceAccSem` relates the result
   to `pc.val`.
Mode 1 (tail): extract, then direct masked dictionary (`srDirectDictMasked*`, cost
(R+1)(n+q+1)), then accumulate.

**Remaining, in order.**
(a) `sr2hp_acc_eq_val`: for `sols` nodup with `toFinset = srListSolsMasked pc.child
    pc.childMask`, `rd c = (readOf sols[c]).map val`, `av = aOf ∘ v`, `jm = jMap ∘ i`, show
    `sr2hpCnt … = (pc.val q).1` and `sr2hpSum … = (pc.val q).2`. An attempt with
    `Finset.card_image_of_injOn` over list indices hit `xs[i]'h` parsing inside
    `Iq.attach.image fun c => …`; index by `Fin sols.length` instead.
(b) the per-cell lift driver (step 5) and its emission list;
(c) the reduce-copy loop (step 2; check `ModSrRuntimeReduce.srReduceOrderBody` first);
(d) the top-level callee `code o ic` (descriptor unpack, modes), its `Sr2PieceCallOK` proof, and
    the memory frame: writes only to ACC_* and `[SCR, ∞)`.
Pitfalls: in long loop proofs, use `clear * - <facts>; omega`, because plain omega times out at
whnf. Use `subst μi` (not `subst hμi`). Use `dsimp only` before `rw [Function.update_of_ne]`
on `{ loc := …, mem := … }.mem a`. Budgets in `sr_next` need `simp only [Expr.cost]` before
omega.

# R5 piece library: residue-chain dictionary (`ModSr2HubPieceChain`)

Part of `sr2hb_pieceLib` (`ModSr2HubStubs`). The lift of the piece callee turns each merged
reduced child solution `(r', j', d', i', l')` into at most one full-order solution: the receiver
cell `L(r', i')` of the transposed child has at most one element `e₀`, so the only candidate is
`x = T(j', i') − e₀`, and the test is `x ∈ E(r', j')`. Scanning the whole cell `E(r', j')` per
solution is not linear. Instead, the entries of one cell are threaded into chains by their
residue mod `2^wRed` (`HEAD[r]`, `NEXT[p]`, `−1` = end); a query walks the chain of `d'` only,
whose length is the number of preimages of `d'` (total over all queries `≤ Iw`).

This file: the chain representation `sr2hpWalk` and the three loops
* `sr2hpInitStmt` — `HEAD[r] := −1` for `r < Rb` (once per piece, `O(Rb)`);
* `sr2hpInsStmt` — thread the entries `p ∈ [lo, hi)` of one cell (`O(hi − lo)`);
* `sr2hpClrStmt` — reset the heads touched by one cell (`O(hi − lo)`);
* `sr2hpFindStmt` — walk one chain comparing values with a target (`O(length)`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Chains in memory -/

/-- `sr2hpWalk μ NEXT t l`: starting at `t`, following `NEXT`, visits exactly `l`, then `−1`. -/
def sr2hpWalk (μ : ℕ → ℤ) (NEXT : ℕ) : ℤ → List ℕ → Prop
  | t, [] => t = -1
  | t, p :: l => t = (p : ℤ) ∧ sr2hpWalk μ NEXT (μ (NEXT + p)) l

/-- A walk only reads the `NEXT` cells of its members. -/
lemma sr2hpWalk_congr {μ μ' : ℕ → ℤ} {NEXT : ℕ} :
    ∀ {t : ℤ} {l : List ℕ}, (∀ p ∈ l, μ' (NEXT + p) = μ (NEXT + p)) →
      sr2hpWalk μ NEXT t l → sr2hpWalk μ' NEXT t l
  | _, [], _, h => h
  | _, p :: l, hm, ⟨h1, h2⟩ => by
    refine ⟨h1, ?_⟩
    rw [hm p (List.mem_cons_self ..)]
    exact sr2hpWalk_congr (fun q hq => hm q (List.mem_cons_of_mem _ hq)) h2

/-- The chain of residue `r` after threading the first `t` entries of `[lo, …)`: the entries
with key `r`, last threaded first. -/
def sr2hpChain (key : ℕ → ℕ) (lo t r : ℕ) : List ℕ :=
  (((List.range t).filter fun k => key (lo + k) = r).map (lo + ·)).reverse

lemma sr2hpChain_zero (key : ℕ → ℕ) (lo r : ℕ) : sr2hpChain key lo 0 r = [] := by
  simp [sr2hpChain]

lemma sr2hpChain_succ (key : ℕ → ℕ) (lo t r : ℕ) :
    sr2hpChain key lo (t + 1) r =
      if key (lo + t) = r then (lo + t) :: sr2hpChain key lo t r else sr2hpChain key lo t r := by
  unfold sr2hpChain
  rw [List.range_succ, List.filter_append]
  by_cases h : key (lo + t) = r <;> simp [h]

lemma sr2hpChain_mem {key : ℕ → ℕ} {lo t r p : ℕ} :
    p ∈ sr2hpChain key lo t r ↔ lo ≤ p ∧ p < lo + t ∧ key p = r := by
  unfold sr2hpChain
  simp only [List.mem_reverse, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨hk, hkr⟩, rfl⟩; exact ⟨by omega, by omega, hkr⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨p - lo, ⟨by omega, by rw [Nat.add_sub_cancel' h1]; exact h3⟩, by omega⟩


/-! ## 2. `HEAD[r] := −1` for `r < Rb` -/

/-- Locals: `rh = HEAD`, `rn = Rb`, counter `rc`. -/
def sr2hpInitStmt (rh rn rc : ℕ) : Stmt :=
  .set rc (k 0) ;;
  .while (v rc <' v rn)
    (.store (v rh +' v rc) (k 0 -' k 1) ;;
     .set rc (v rc +' k 1))

lemma sr2hp_gv_neg1 {lim : Limits} {σ : State} (hw : (1 : ℤ) ≤ lim.word) :
    SrGives lim σ (k 0 -' k 1) (-1) :=
  ⟨⟨by simp [Expr.Safe]; omega, by simp [Expr.Safe]; omega, by simp [Op.eval, Expr.val]; omega⟩,
   by simp [Expr.val, Op.eval]⟩

lemma sr2hpInit_ends {lim : Limits} {P : Program} {d rh rn rc HEAD Rb : ℕ} {loc μ : ℕ → ℤ}
    (hhc : rh ≠ rc) (hnc : rn ≠ rc)
    (hH : loc rh = (HEAD : ℤ)) (hN : loc rn = (Rb : ℤ))
    (hsp : HEAD + Rb ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    Ends lim P d (sr2hpInitStmt rh rn rc) ⟨loc, μ⟩ (20 * Rb + 10) fun σ =>
      σ.loc = Function.update loc rc (Rb : ℤ) ∧
      (∀ r < Rb, σ.mem (HEAD + r) = -1) ∧
      (∀ a, (a < HEAD ∨ HEAD + Rb ≤ a) → σ.mem a = μ a) := by
  unfold sr2hpInitStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I (j : ℕ) (σ : State) : Prop :=
    j ≤ Rb ∧ σ.loc = Function.update loc rc (j : ℤ) ∧ (∀ r < j, σ.mem (HEAD + r) = -1) ∧
      (∀ a, (a < HEAD ∨ HEAD + j ≤ a) → σ.mem a = μ a)
  refine Ends.whileConst I Rb 14 ⟨Nat.zero_le _, by simp, fun r hr => absurd hr (by omega),
    fun a _ => rfl⟩ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
  · intro j ⟨locj, μj⟩ hj ⟨_, hlocj, hneg, hout⟩
    dsimp only at hlocj hneg hout
    subst hlocj
    have hc : Function.update loc rc (j : ℤ) rc = (j : ℤ) := by simp
    have hh : Function.update loc rc (j : ℤ) rh = (HEAD : ℤ) := by
      rw [Function.update_of_ne hhc]; exact hH
    have hn : Function.update loc rc (j : ℤ) rn = (Rb : ℤ) := by
      rw [Function.update_of_ne hnc]; exact hN
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hc, hn]; omega, ?_⟩
    have haddr : SrGives lim ⟨Function.update loc rc (j : ℤ), μj⟩ (v rh +' v rc) ((HEAD + j : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var hh) (sr_gv_var hc) (by omega)
    refine sr_storeThen (HEAD + j) (-1) ?_ ⟨haddr, sr2hp_gv_neg1 hw1, by omega⟩ (by light_time)
    refine sr_set ((j + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var hc) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
    refine ⟨by omega, by simp, fun r hr => ?_, fun a ha => ?_⟩
    · dsimp only
      by_cases hrj : r = j
      · subst hrj; simp
      · rw [Function.update_of_ne (by omega)]; exact hneg r (by omega)
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact hout a (by omega)
  · intro ⟨locf, μf⟩ ⟨hle, hlocf, hneg, hout⟩
    dsimp only at hlocf hneg hout
    subst hlocf
    have hc : Function.update loc rc (Rb : ℤ) rc = (Rb : ℤ) := by simp
    have hn : Function.update loc rc (Rb : ℤ) rn = (Rb : ℤ) := by
      rw [Function.update_of_ne hnc]; exact hN
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hc, hn]; omega, rfl, hneg, hout⟩

/-! ## 3. Threading the entries of one cell -/

/-- Thread the entries `p ∈ [lo, hi)` into the chains of their keys `key p = MOD[CELL_D[p]]`.
Locals: `rH = HEAD`, `rX = NEXT`, `rD = CELL_D`, `rM = MOD`, `rLo = lo`, `rHi = hi`; counter
`rp`, temp `rr`. -/
def sr2hpInsStmt (rH rX rD rM rLo rHi rp rr : ℕ) : Stmt :=
  .set rp (v rLo) ;;
  .while (v rp <' v rHi)
    (.set rr (M (v rM +' M (v rD +' v rp))) ;;
     .store (v rX +' v rp) (M (v rH +' v rr)) ;;
     .store (v rH +' v rr) (v rp) ;;
     .set rp (v rp +' k 1))

/-- Hypotheses on the entries of a cell: value `val p < Q` in `CELL_D`, key `key p < Rb` in `MOD`. -/
structure Sr2hpCell (μ : ℕ → ℤ) (CELL_D MOD Q Rb lo hi : ℕ) (val key : ℕ → ℕ) : Prop where
  hval : ∀ p, lo ≤ p → p < hi → μ (CELL_D + p) = (val p : ℤ) ∧ val p < Q
  hkey : ∀ p, lo ≤ p → p < hi → μ (MOD + val p) = (key p : ℤ) ∧ key p < Rb

set_option maxHeartbeats 800000 in
lemma sr2hpIns_ends {lim : Limits} {P : Program} {d rH rX rD rM rLo rHi rp rr : ℕ}
    {HEAD NEXT CELL_D MOD Q Rb lo hi : ℕ} {val key : ℕ → ℕ} {loc μ : ℕ → ℤ}
    (hloc : [rH, rX, rD, rM, rLo, rHi].Nodup ∧ rp ∉ [rH, rX, rD, rM, rLo, rHi] ∧
      rr ∉ [rH, rX, rD, rM, rLo, rHi] ∧ rp ≠ rr)
    (hH : loc rH = (HEAD : ℤ)) (hX : loc rX = (NEXT : ℤ)) (hD : loc rD = (CELL_D : ℤ))
    (hM : loc rM = (MOD : ℤ)) (hLo : loc rLo = (lo : ℤ)) (hHi : loc rHi = (hi : ℤ))
    (hlohi : lo ≤ hi) (hcell : Sr2hpCell μ CELL_D MOD Q Rb lo hi val key)
    (hinit : ∀ r < Rb, μ (HEAD + r) = -1)
    (hsp : HEAD + Rb ≤ lim.space ∧ NEXT + hi ≤ lim.space ∧ CELL_D + hi ≤ lim.space ∧
      MOD + Q ≤ lim.space)
    (hdisj : (HEAD + Rb ≤ NEXT + lo ∨ NEXT + hi ≤ HEAD) ∧
      (HEAD + Rb ≤ CELL_D + lo ∨ CELL_D + hi ≤ HEAD) ∧ (HEAD + Rb ≤ MOD ∨ MOD + Q ≤ HEAD) ∧
      (NEXT + hi ≤ CELL_D + lo ∨ CELL_D + hi ≤ NEXT + lo) ∧ (NEXT + hi ≤ MOD ∨ MOD + Q ≤ NEXT + lo))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    Ends lim P d (sr2hpInsStmt rH rX rD rM rLo rHi rp rr) ⟨loc, μ⟩ (40 * (hi - lo) + 10) fun σ =>
      σ.loc rp = (hi : ℤ) ∧ (∀ i, i ≠ rp → i ≠ rr → σ.loc i = loc i) ∧
      (∀ r < Rb, sr2hpWalk σ.mem NEXT (σ.mem (HEAD + r)) (sr2hpChain key lo (hi - lo) r)) ∧
      (∀ a, (a < HEAD ∨ HEAD + Rb ≤ a) → (a < NEXT + lo ∨ NEXT + hi ≤ a) → σ.mem a = μ a) := by
  obtain ⟨hnd, hpn, hrn, hpr⟩ := hloc
  obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := hdisj
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hsp
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hpn hrn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  unfold sr2hpInsStmt
  refine sr_setThen (lo : ℤ) ?_ (sr_gv_var hLo) (by light_time)
  let I (t : ℕ) (σ : State) : Prop :=
    t ≤ hi - lo ∧ σ.loc rp = ((lo + t : ℕ) : ℤ) ∧ (∀ i, i ≠ rp → i ≠ rr → σ.loc i = loc i) ∧
      (∀ r < Rb, sr2hpWalk σ.mem NEXT (σ.mem (HEAD + r)) (sr2hpChain key lo t r)) ∧
      (∀ a, (a < HEAD ∨ HEAD + Rb ≤ a) → (a < NEXT + lo ∨ NEXT + lo + t ≤ a) → σ.mem a = μ a)
  refine Ends.whileConst I (hi - lo) 34 ⟨Nat.zero_le _, by simp, fun i hi1 _ => ?_,
    fun r hr => ?_, fun a _ _ => rfl⟩ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
  · simp [Function.update_of_ne hi1]
  · rw [sr2hpChain_zero]; exact hinit r hr
  · intro t ⟨loct, μt⟩ ht ⟨_, hpt, hoth, hwalk, hout⟩
    dsimp only at hpt hoth hwalk hout
    have gH : loct rH = (HEAD : ℤ) := (hoth rH (Ne.symm hpn.1) (Ne.symm hrn.1)).trans hH
    have gX : loct rX = (NEXT : ℤ) := (hoth rX (Ne.symm hpn.2.1) (Ne.symm hrn.2.1)).trans hX
    have gD : loct rD = (CELL_D : ℤ) := (hoth rD (Ne.symm hpn.2.2.1) (Ne.symm hrn.2.2.1)).trans hD
    have gM : loct rM = (MOD : ℤ) := (hoth rM (Ne.symm hpn.2.2.2.1) (Ne.symm hrn.2.2.2.1)).trans hM
    have gHi : loct rHi = (hi : ℤ) := (hoth rHi (Ne.symm hpn.2.2.2.2.2) (Ne.symm hrn.2.2.2.2.2)).trans hHi
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hpt, gHi]; omega, ?_⟩
    obtain ⟨p, hp⟩ : ∃ p, p = lo + t := ⟨_, rfl⟩
    rw [← hp] at hpt
    have hplo : lo ≤ p := by clear * - hp; omega
    have hphi : p < hi := by clear * - hp ht; omega
    obtain ⟨hvp, hvQ⟩ := hcell.hval p hplo hphi
    obtain ⟨hkp, hkR⟩ := hcell.hkey p hplo hphi
    have hμD : μt (CELL_D + p) = (val p : ℤ) := by
      rw [hout (CELL_D + p) (by clear * - hd2 hplo hphi; omega)
        (by clear * - hd4 hplo hphi hp; omega)]; exact hvp
    have hμM : μt (MOD + val p) = (key p : ℤ) := by
      rw [hout (MOD + val p) (by clear * - hd3 hvQ; omega)
        (by clear * - hd5 hvQ hp hphi; omega)]; exact hkp
    have gaD : SrGives lim ⟨loct, μt⟩ (v rD +' v rp) ((CELL_D + p : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var gD) (sr_gv_var hpt) (by omega)
    have gvD : SrGives lim ⟨loct, μt⟩ (M (v rD +' v rp)) ((val p : ℕ) : ℤ) :=
      sr_gv_load gaD (by omega) hμD
    have gaM : SrGives lim ⟨loct, μt⟩ (v rM +' M (v rD +' v rp)) ((MOD + val p : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var gM) gvD (by omega)
    have gK : SrGives lim ⟨loct, μt⟩ (M (v rM +' M (v rD +' v rp))) ((key p : ℕ) : ℤ) :=
      sr_gv_load gaM (by omega) hμM
    refine sr_setThen ((key p : ℕ) : ℤ) ?_ gK (by light_time)
    set loc1 := Function.update loct rr ((key p : ℕ) : ℤ) with hloc1
    have g1H : loc1 rH = (HEAD : ℤ) := by rw [hloc1, Function.update_of_ne (Ne.symm hrn.1)]; exact gH
    have g1X : loc1 rX = (NEXT : ℤ) := by rw [hloc1, Function.update_of_ne (Ne.symm hrn.2.1)]; exact gX
    have g1p : loc1 rp = (p : ℤ) := by rw [hloc1, Function.update_of_ne hpr]; exact hpt
    have g1r : loc1 rr = (key p : ℤ) := by simp [hloc1]
    have gaX : SrGives lim ⟨loc1, μt⟩ (v rX +' v rp) ((NEXT + p : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var g1X) (sr_gv_var g1p) (by omega)
    have gaH : SrGives lim ⟨loc1, μt⟩ (v rH +' v rr) ((HEAD + key p : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var g1H) (sr_gv_var g1r) (by omega)
    set h0 := μt (HEAD + key p) with hh0
    refine sr_storeThen (NEXT + p) h0 ?_ ⟨gaX, sr_gv_load gaH (by omega) rfl, by omega⟩
      (by light_time)
    set μ1 := Function.update μt (NEXT + p) h0 with hμ1
    have gaH1 : SrGives lim ⟨loc1, μ1⟩ (v rH +' v rr) ((HEAD + key p : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var g1H) (sr_gv_var g1r) (by omega)
    refine sr_storeThen (HEAD + key p) (p : ℤ) ?_ ⟨gaH1, sr_gv_var g1p, by omega⟩ (by light_time)
    set μ2 := Function.update μ1 (HEAD + key p) (p : ℤ) with hμ2
    refine sr_set ((p + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var g1p) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
    have hne : ∀ q, lo ≤ q → q < hi → ∀ r < Rb, NEXT + q ≠ HEAD + r := fun q hq1 hq r hr => by
      clear * - hd1 hq1 hq hr; omega
    refine ⟨by omega, by simp only [Function.update_self]; push_cast; omega, fun i hi1 hi2 => ?_, fun r hr => ?_, fun a ha1 ha2 => ?_⟩
    · simp only [Function.update_of_ne hi1, hloc1, Function.update_of_ne hi2]; exact hoth i hi1 hi2
    · -- chains
      dsimp only
      have hold := hwalk r hr
      have hmem_lt : ∀ q ∈ sr2hpChain key lo t r, lo ≤ q ∧ q < p :=
        fun q hq => by have := sr2hpChain_mem.1 hq; omega
      have hcong : ∀ q ∈ sr2hpChain key lo t r, μ2 (NEXT + q) = μt (NEXT + q) := by
        intro q hq
        have := hmem_lt q hq
        rw [hμ2, Function.update_of_ne (hne q this.1 (by omega) (key p) hkR), hμ1,
          Function.update_of_ne (by omega)]
      rw [sr2hpChain_succ, ← hp]
      by_cases hkr : key p = r
      · subst hkr
        rw [if_pos rfl]
        refine ⟨by simp [hμ2], ?_⟩
        have e1 : μ2 (NEXT + p) = h0 := by
          rw [hμ2, Function.update_of_ne (hne p hplo hphi (key p) hkR), hμ1]; simp
        rw [e1]
        exact sr2hpWalk_congr hcong hold
      · rw [if_neg hkr]
        have e2 : μ2 (HEAD + r) = μt (HEAD + r) := by
          rw [hμ2, Function.update_of_ne (by omega), hμ1, Function.update_of_ne (hne p hplo hphi r hr).symm]
        rw [e2]
        exact sr2hpWalk_congr hcong hold
    · dsimp only
      rw [hμ2, Function.update_of_ne (by clear * - ha1 hkR; omega), hμ1,
        Function.update_of_ne (by clear * - ha2 hp; omega)]
      exact hout a ha1 (by clear * - ha2 hp; omega)
  · intro ⟨locf, μf⟩ ⟨hle, hpf, hoth, hwalk, hout⟩
    dsimp only at hpf hoth hwalk hout
    have gHi : locf rHi = (hi : ℤ) := (hoth rHi (Ne.symm hpn.2.2.2.2.2) (Ne.symm hrn.2.2.2.2.2)).trans hHi
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hpf, gHi]; omega,
      by show locf rp = _; rw [hpf, Nat.add_sub_cancel' hlohi], hoth, hwalk,
      fun a h1 h2 => hout a h1 (by clear * - h2 hlohi; omega)⟩

/-! ## 4. Resetting the heads of one cell -/

/-- `HEAD[MOD[CELL_D[p]]] := −1` for `p ∈ [lo, hi)`. Locals as in `sr2hpInsStmt`. -/
def sr2hpClrStmt (rH rD rM rLo rHi rp : ℕ) : Stmt :=
  .set rp (v rLo) ;;
  .while (v rp <' v rHi)
    (.store (v rH +' M (v rM +' M (v rD +' v rp))) (k 0 -' k 1) ;;
     .set rp (v rp +' k 1))

/-- Whether residue `r` is the key of an entry of `[lo, lo + t)`. -/
def sr2hpHit (key : ℕ → ℕ) (lo t r : ℕ) : Prop := ∃ p ∈ Finset.Ico lo (lo + t), key p = r

instance (key : ℕ → ℕ) (lo t r : ℕ) : Decidable (sr2hpHit key lo t r) := by
  unfold sr2hpHit; infer_instance

lemma sr2hpHit_iff {key : ℕ → ℕ} {lo t r : ℕ} :
    sr2hpHit key lo t r ↔ ∃ p, lo ≤ p ∧ p < lo + t ∧ key p = r := by
  simp [sr2hpHit, Finset.mem_Ico, and_assoc]

set_option maxHeartbeats 800000 in
lemma sr2hpClr_ends {lim : Limits} {P : Program} {d rH rD rM rLo rHi rp : ℕ}
    {HEAD CELL_D MOD Q Rb lo hi : ℕ} {val key : ℕ → ℕ} {loc μ : ℕ → ℤ}
    (hloc : rp ≠ rH ∧ rp ≠ rD ∧ rp ≠ rM ∧ rp ≠ rHi)
    (hH : loc rH = (HEAD : ℤ)) (hD : loc rD = (CELL_D : ℤ))
    (hM : loc rM = (MOD : ℤ)) (hLo : loc rLo = (lo : ℤ)) (hHi : loc rHi = (hi : ℤ))
    (hlohi : lo ≤ hi) (hcell : Sr2hpCell μ CELL_D MOD Q Rb lo hi val key)
    (hsp : HEAD + Rb ≤ lim.space ∧ CELL_D + hi ≤ lim.space ∧ MOD + Q ≤ lim.space)
    (hdisj : (HEAD + Rb ≤ CELL_D + lo ∨ CELL_D + hi ≤ HEAD) ∧ (HEAD + Rb ≤ MOD ∨ MOD + Q ≤ HEAD))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    Ends lim P d (sr2hpClrStmt rH rD rM rLo rHi rp) ⟨loc, μ⟩ (40 * (hi - lo) + 10) fun σ =>
      σ.loc = Function.update loc rp (hi : ℤ) ∧
      (∀ r < Rb, σ.mem (HEAD + r) =
        if sr2hpHit key lo (hi - lo) r then -1 else μ (HEAD + r)) ∧
      (∀ a, (a < HEAD ∨ HEAD + Rb ≤ a) → σ.mem a = μ a) := by
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hloc
  obtain ⟨hd2, hd3⟩ := hdisj
  obtain ⟨hs1, hs3, hs4⟩ := hsp
  unfold sr2hpClrStmt
  refine sr_setThen (lo : ℤ) ?_ (sr_gv_var hLo) (by light_time)
  classical
  let I (t : ℕ) (σ : State) : Prop :=
    t ≤ hi - lo ∧ σ.loc = Function.update loc rp ((lo + t : ℕ) : ℤ) ∧
      (∀ r < Rb, σ.mem (HEAD + r) = if sr2hpHit key lo t r then -1 else μ (HEAD + r)) ∧
      (∀ a, (a < HEAD ∨ HEAD + Rb ≤ a) → σ.mem a = μ a)
  refine Ends.whileConst I (hi - lo) 34 ⟨Nat.zero_le _, by simp, fun r hr => ?_,
    fun a _ => rfl⟩ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
  · rw [if_neg]; rw [sr2hpHit_iff]; rintro ⟨p, h1, h2, -⟩; omega
  · intro t ⟨loct, μt⟩ ht ⟨_, hlt, hheads, hout⟩
    dsimp only at hlt hheads hout
    subst hlt
    have gp : Function.update loc rp ((lo + t : ℕ) : ℤ) rp = ((lo + t : ℕ) : ℤ) := by simp
    have gH : Function.update loc rp ((lo + t : ℕ) : ℤ) rH = (HEAD : ℤ) := by
      rw [Function.update_of_ne (Ne.symm hp1)]; exact hH
    have gD : Function.update loc rp ((lo + t : ℕ) : ℤ) rD = (CELL_D : ℤ) := by
      rw [Function.update_of_ne (Ne.symm hp2)]; exact hD
    have gM : Function.update loc rp ((lo + t : ℕ) : ℤ) rM = (MOD : ℤ) := by
      rw [Function.update_of_ne (Ne.symm hp3)]; exact hM
    have gHi : Function.update loc rp ((lo + t : ℕ) : ℤ) rHi = (hi : ℤ) := by
      rw [Function.update_of_ne (Ne.symm hp4)]; exact hHi
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, gp, gHi]; omega, ?_⟩
    obtain ⟨p, hp⟩ : ∃ p, p = lo + t := ⟨_, rfl⟩
    rw [← hp] at gp gH gD gM gHi ⊢
    have hplo : lo ≤ p := by clear * - hp; omega
    have hphi : p < hi := by clear * - hp ht; omega
    obtain ⟨hvp, hvQ⟩ := hcell.hval p hplo hphi
    obtain ⟨hkp, hkR⟩ := hcell.hkey p hplo hphi
    have hμD : μt (CELL_D + p) = (val p : ℤ) := by
      rw [hout (CELL_D + p) (by clear * - hd2 hplo hphi; omega)]; exact hvp
    have hμM : μt (MOD + val p) = (key p : ℤ) := by
      rw [hout (MOD + val p) (by clear * - hd3 hvQ; omega)]; exact hkp
    have gaD : SrGives lim ⟨Function.update loc rp (p : ℤ), μt⟩ (v rD +' v rp)
        ((CELL_D + p : ℕ) : ℤ) := sr_gv_addN (sr_gv_var gD) (sr_gv_var gp) (by omega)
    have gaM : SrGives lim ⟨Function.update loc rp (p : ℤ), μt⟩ (v rM +' M (v rD +' v rp))
        ((MOD + val p : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var gM) (sr_gv_load gaD (by omega) hμD) (by omega)
    have gaH : SrGives lim ⟨Function.update loc rp (p : ℤ), μt⟩
        (v rH +' M (v rM +' M (v rD +' v rp))) ((HEAD + key p : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var gH) (sr_gv_load gaM (by omega) hμM) (by omega)
    refine sr_storeThen (HEAD + key p) (-1) ?_ ⟨gaH, sr2hp_gv_neg1 hw1, by omega⟩ (by light_time)
    refine sr_set ((p + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var gp) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
    refine ⟨by omega, by dsimp only; rw [Function.update_idem]; congr 2; omega, fun r hr => ?_, fun a ha => ?_⟩
    · dsimp only
      have hhit : sr2hpHit key lo (t + 1) r ↔ sr2hpHit key lo t r ∨ key p = r := by
        rw [sr2hpHit_iff, sr2hpHit_iff]
        constructor
        · rintro ⟨q, h1, h2, h3⟩
          by_cases hq : q = p
          · subst hq; exact Or.inr h3
          · exact Or.inl ⟨q, h1, by omega, h3⟩
        · rintro (⟨q, h1, h2, h3⟩ | h)
          · exact ⟨q, h1, by omega, h3⟩
          · exact ⟨p, hplo, by omega, h⟩
      by_cases hkr : key p = r
      · subst hkr; simp only [Function.update_self]
        rw [if_pos (hhit.2 (Or.inr rfl))]
      · rw [Function.update_of_ne (by omega), hheads r hr]
        by_cases hh : sr2hpHit key lo t r
        · rw [if_pos hh, if_pos (hhit.2 (Or.inl hh))]
        · rw [if_neg hh, if_neg (fun h => (hhit.1 h).elim hh hkr)]
    · dsimp only
      rw [Function.update_of_ne (by clear * - ha hkR; omega)]; exact hout a ha
  · intro ⟨locf, μf⟩ ⟨hle, hlf, hheads, hout⟩
    dsimp only at hlf hheads hout
    subst hlf
    have gp : Function.update loc rp ((lo + (hi - lo) : ℕ) : ℤ) rp = ((lo + (hi - lo) : ℕ) : ℤ) := by
      simp
    have gHi : Function.update loc rp ((lo + (hi - lo) : ℕ) : ℤ) rHi = (hi : ℤ) := by
      rw [Function.update_of_ne (Ne.symm hp4)]; exact hHi
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, gp, gHi]; omega,
      by rw [Nat.add_sub_cancel' hlohi], hheads, hout⟩

/-- After threading a cell (from all heads `−1`) and resetting it, all heads are `−1` again:
a head not hit by the cell had an empty chain. -/
lemma sr2hp_heads_reset {μ μ' : ℕ → ℤ} {NEXT HEAD Rb lo t : ℕ} {key : ℕ → ℕ}
    (hwalk : ∀ r < Rb, sr2hpWalk μ NEXT (μ (HEAD + r)) (sr2hpChain key lo t r))
    (hclr : ∀ r < Rb, μ' (HEAD + r) = if sr2hpHit key lo t r then -1 else μ (HEAD + r)) :
    ∀ r < Rb, μ' (HEAD + r) = -1 := by
  classical
  intro r hr
  rw [hclr r hr]
  split_ifs with hh
  · rfl
  · have hnil : sr2hpChain key lo t r = [] := by
      rcases hc : sr2hpChain key lo t r with _ | ⟨q, l⟩
      · rfl
      · exfalso
        have := sr2hpChain_mem.1 (hc ▸ List.mem_cons_self .. : q ∈ sr2hpChain key lo t r)
        exact hh (sr2hpHit_iff.2 ⟨q, this.1, this.2.1, this.2.2⟩)
    have := hwalk r hr
    rw [hnil] at this
    exact this

/-! ## 5. Walking one chain -/


lemma sr2hpWalk_drop {μ : ℕ → ℤ} {NEXT : ℕ} {t : ℤ} {l : List ℕ} {i : ℕ} (hi : i < l.length)
    (h : sr2hpWalk μ NEXT t (l.drop i)) :
    t = (l[i] : ℤ) ∧ sr2hpWalk μ NEXT (μ (NEXT + l[i])) (l.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi] at h
  exact h


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# R5 piece library: one lift step of the per-cell lift driver (`ModSr2HubPieceLiftStep`)

Part of `sr2hb_pieceLib` (`ModSr2HubStubs`), task (b). The lift driver (`ModSr2HubPieceLift`)
groups the merged reduced child solutions by cell `r'·J + j'` (counting sort `akkBuildCsrBody`),
threads the `E` entries of one cell into residue chains (`ModSr2HubPieceChain`), and for each
merged solution `(r', j', d', i', l')` of the cell runs **one lift step**:

* read the record `t = VAL[m]` (words `r', j', d', i'`), `T = T_OUT[j'·I + i']`,
  the receiver segment `[ls, le) = [L_OFF[r'·I + i'], L_OFF[r'·I + i' + 1])`;
* if it is nonempty, `e₀ = L_VAL[ls]`, `x = T − e₀ mod Q`, walk the chain of `d'` with target `x`
  (`sr2hpFindStmt`), and if found emit the full record `(r', j', x, i', e₀)` at `OUT + 5·cnt`.

Driver locals (fixed numbering used by all `ModSr2HubPieceLift*` files):
args `0 MSOL, 1 nM, 2 J, 3 I, 4 RJ, 5 T_OUT, 6 L_OFF, 7 L_VAL, 8 ECELL, 9 E_D, 10 MOD, 11 Q,
12 Rb, 13 KEY, 14 OFF, 15 CUR, 16 VAL, 17 HEAD, 18 NEXT, 19 OUT`; scratch `20 c, 21 cnt, 22 lo,
23 hi, 24 m, 25 mEnd, 26 rp, 27 rr`, step scratch `28 t, 29 base, 30 r', 31 j', 32 d', 33 i',
34 T, 35 ls, 36 e₀, 37 x, 38 cursor, 39 flag, 40 out base`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Emitting one record -/



/-! ## 2. One lift step -/

/-- `x = T − e mod Q` for `T, e < Q`. -/
def sr2plX (T e Q : ℕ) : ℕ := if T < e then T + Q - e else T - e

lemma sr2plX_lt {T e Q : ℕ} (hT : T < Q) (he : e < Q) : sr2plX T e Q < Q := by
  unfold sr2plX; split_ifs <;> omega


/-- Whether the step on these data emits a record. -/
def sr2plEm (ls le Tv ev Q : ℕ) (l : List ℕ) (cv : ℕ → ℤ) : Prop :=
  ls < le ∧ ((sr2plX Tv ev Q : ℕ) : ℤ) ∈ l.map cv

instance (ls le Tv ev Q : ℕ) (l : List ℕ) (cv : ℕ → ℤ) : Decidable (sr2plEm ls le Tv ev Q l cv) := by
  unfold sr2plEm; infer_instance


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
# Shared-rows 2.8532298: phase greedy, class keys (`ModSr2LayCoreRamPhaseKey`)

A class `κ = (pop, sig)` with `pop < np`, `|sig| = nb` and digits `< B` has the key
`pop + np · ofDigits B sig < np · B^nb`, injective on such classes.
`sr2lcpKeyBody`: args `[CB, nb, np, B]` with the class entry at `CB` (`pop`, then the digits);
returns the key.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The key of a class. -/
def sr2lcpKeyOf (np B : ℕ) (κ : ℕ × List ℕ) : ℕ := κ.1 + np * Nat.ofDigits B κ.2

theorem sr2lcp_ofDigits_sum (B : ℕ) (L : List ℕ) :
    ∑ r ∈ Finset.range L.length, L.getD r 0 * B ^ r = Nat.ofDigits B L := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', Nat.ofDigits_cons, ← ih, Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun r _ => by ring

theorem sr2lcp_digits_lt (B : ℕ) (f : ℕ → ℕ) (hf : ∀ r, f r < B) (j : ℕ) :
    ∑ r ∈ Finset.range j, f r * B ^ r < B ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := hf j
    have h2 : f j * B ^ j ≤ (B - 1) * B ^ j := Nat.mul_le_mul_right _ (by omega)
    have h3 : (B - 1) * B ^ j + B ^ j = B ^ j * B := by
      rcases B with _ | B
      · omega
      · simp [Nat.add_sub_cancel]; ring
    omega

theorem sr2lcp_keyOf_lt {np B : ℕ} {κ : ℕ × List ℕ} (hp : κ.1 < np) (hB : 1 < B)
    (hd : ∀ s ∈ κ.2, s < B) : sr2lcpKeyOf np B κ < np * B ^ κ.2.length := by
  unfold sr2lcpKeyOf
  have := Nat.ofDigits_lt_base_pow_length hB hd
  have h2 : np * Nat.ofDigits B κ.2 + np ≤ np * B ^ κ.2.length := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this
  omega

theorem sr2lcp_keyOf_inj {np B : ℕ} {κ κ' : ℕ × List ℕ} (hp : κ.1 < np) (hp' : κ'.1 < np)
    (hB : 1 < B) (hd : ∀ s ∈ κ.2, s < B) (hd' : ∀ s ∈ κ'.2, s < B)
    (hl : κ.2.length = κ'.2.length) (h : sr2lcpKeyOf np B κ = sr2lcpKeyOf np B κ') : κ = κ' := by
  unfold sr2lcpKeyOf at h
  have hnp : 0 < np := by omega
  have h1 : κ.1 = κ'.1 := by
    have := congrArg (· % np) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hp'] at this
    exact this
  have h2 : Nat.ofDigits B κ.2 = Nat.ofDigits B κ'.2 := by
    rw [h1] at h
    exact Nat.eq_of_mul_eq_mul_left hnp (by omega)
  exact Prod.ext h1 (Nat.ofDigits_inj_of_len_eq hB hl hd hd' h2)

/-- `acc := 0; pw := 1; for r < nb: acc += CB[1 + r] · pw; pw *= B; return CB[0] + np · acc`.
Registers: `0 CB, 1 nb, 2 np, 3 B, 4 acc, 5 pw, 6 r`. -/
def sr2lcpKeyBody : Stmt :=
  .set 4 (k 0) ;; .set 5 (k 1) ;;
  Stmt.for 6 (v 1) (.set 4 (v 4 +' M (v 0 +' k 1 +' v 6) *' v 5) ;; .set 5 (v 5 *' v 3)) ;;
  .set 0 (M (v 0) +' v 2 *' v 4)

/-- Time of the key procedure. -/
def sr2lcpKeyTime (nb : ℕ) : ℕ := 50 * nb + 50

set_option maxHeartbeats 1000000 in
theorem sr2lcpKey_meets {lim : Limits} {P : Program} {d iK : ℕ} {μ : ℕ → ℤ}
    {CB nb np B : ℕ} (κ : ℕ × List ℕ)
    (hP : P[iK]? = some sr2lcpKeyBody)
    (hlen : κ.2.length = nb) (hpop : κ.1 < np) (hB : 1 < B) (hdig : ∀ s ∈ κ.2, s < B)
    (hm0 : μ CB = (κ.1 : ℤ)) (hmr : ∀ r < nb, μ (CB + 1 + r) = (κ.2.getD r 0 : ℤ))
    (hsp : CB + 1 + nb ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw : ((np * B ^ (nb + 1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P iK d [(CB : ℤ), (nb : ℤ), (np : ℤ), (B : ℤ)] μ (sr2lcpKeyTime nb) fun r μ' =>
      r = (sr2lcpKeyOf np B κ : ℤ) ∧ μ' = μ := by
  refine Meets.of_body hP ?_
  unfold sr2lcpKeyBody sr2lcpKeyTime
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hnp : 1 ≤ np := by omega
  have hBp : ∀ j ≤ nb + 1, B ^ j ≤ np * B ^ (nb + 1) := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hBw : ∀ a : ℕ, a ≤ np * B ^ (nb + 1) → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hw
  set f : ℕ → ℕ := fun r => κ.2.getD r 0 with hf
  have hfB : ∀ r, f r < B := by
    intro r; simp only [hf]
    by_cases hr : r < κ.2.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
      exact hdig _ (List.getElem_mem hr)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp; omega
  set S : ℕ → ℕ := fun j => ∑ r ∈ Finset.range j, f r * B ^ r with hS
  have hSlt : ∀ j, S j < B ^ j := fun j => sr2lcp_digits_lt B f hfB j
  set args : List ℤ := [(CB : ℤ), (nb : ℤ), (np : ℤ), (B : ℤ)] with hargs
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  refine sr_setThen ((1 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  set l0 := Function.update (Function.update (frame args) 4 ((0 : ℕ) : ℤ)) 5 ((1 : ℕ) : ℤ) with hl0
  let I (j : ℕ) (σ : State) : Prop :=
    σ.mem = μ ∧ (∀ r < 4, σ.loc r = frame args r) ∧ σ.loc 4 = (S j : ℤ) ∧ σ.loc 5 = ((B ^ j : ℕ) : ℤ)
  refine sr_next (Q1 := fun σ => I nb σ) (nb * 40 + 10) (Ends.for I nb 23
    ⟨rfl, fun r hr => by simp [hl0, Function.update_of_ne (show r ≠ 4 by omega),
      Function.update_of_ne (show r ≠ 5 by omega), Function.update_of_ne (show r ≠ 6 by omega)],
      by simp [hl0, hS], by simp [hl0]⟩ ?_ (fun σ _ h => h) ?_ (hle _ (by omega))
    (by simp only [Expr.cost]; omega)) (by light_time) ?_
  · rintro j ⟨lj, μj⟩ hj h6 ⟨hm, hl, h4, h5⟩
    dsimp only at hm hl h4 h5 h6
    have e0 : lj 0 = CB := by rw [hl 0 (by omega)]; simp [hargs]
    have e3 : lj 3 = B := by rw [hl 3 (by omega)]; simp [hargs]
    have hSj := hSlt j
    have hfj := hfB j
    have hBj : B ^ (j + 1) ≤ np * B ^ (nb + 1) := hBp _ (by omega)
    have hprod : f j * B ^ j < B ^ (j + 1) := by
      rw [pow_succ, mul_comm (B ^ j) B]; exact Nat.mul_lt_mul_of_pos_right hfj (by positivity)
    have hSj1 : S (j + 1) = S j + f j * B ^ j := by simp [hS, Finset.sum_range_succ]
    have hS1lt := hSlt (j + 1)
    have gA : SrGives lim ⟨lj, μj⟩ (v 0 +' k 1 +' v 6) ((CB + 1 + j : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_addN (sr_gv_var e0) (sr_gv_const (c := 1) (by omega)) (hle _ (by omega)))
        (sr_gv_var h6) (hle _ (by omega))
    have gD : SrGives lim ⟨lj, μj⟩ (M (v 0 +' k 1 +' v 6)) ((f j : ℕ) : ℤ) :=
      sr_gv_load gA (by omega) (by show μj _ = _; rw [hm, hmr j hj])
    have gP : SrGives lim ⟨lj, μj⟩ (M (v 0 +' k 1 +' v 6) *' v 5) ((f j * B ^ j : ℕ) : ℤ) :=
      sr_gv_mulN gD (sr_gv_var h5) (hBw _ (by omega))
    refine sr_setThen ((S j + f j * B ^ j : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var h4) gP (hBw _ (by omega))) (by light_time)
    refine sr_set ((B ^ j * B : ℕ) : ℤ) ?_ (sr_gv_mulN (sr_gv_var (by simp [h5]))
      (sr_gv_var (by simp [e3])) (hBw _ (by rw [← pow_succ]; omega))) (by light_time)
    refine ⟨by simp [h6], hm, fun r hr => ?_, by simp [hSj1], by simp [pow_succ]⟩
    simp [Function.update_of_ne (show r ≠ 4 by omega), Function.update_of_ne (show r ≠ 5 by omega),
      Function.update_of_ne (show r ≠ 6 by omega), hl r hr]
  · rintro j ⟨lj, μj⟩ _ _ ⟨_, hl, _, _⟩
    dsimp only at hl
    exact ⟨trivial, by simp [Expr.val, hl 1 (by omega), hargs]⟩
  · rintro ⟨lf, μf⟩ ⟨hm, hl, h4, _⟩
    dsimp only at hm hl h4
    have e0 : lf 0 = CB := by rw [hl 0 (by omega)]; simp [hargs]
    have e2 : lf 2 = np := by rw [hl 2 (by omega)]; simp [hargs]
    have hkey : sr2lcpKeyOf np B κ = κ.1 + np * S nb := by
      simp only [sr2lcpKeyOf, hS, hf, ← hlen, sr2lcp_ofDigits_sum]
    have hSnb := hSlt nb
    have hk2 : κ.1 + np * S nb ≤ np * B ^ (nb + 1) := by
      have : np * S nb + np ≤ np * B ^ nb := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hSnb
      have : np * B ^ nb ≤ np * B ^ (nb + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    refine sr_set ((κ.1 + np * S nb : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_load (sr_gv_var e0) (by omega) (by show μf _ = _; rw [hm, hm0]))
      (sr_gv_mulN (sr_gv_var e2) (sr_gv_var h4) (hBw _ (by omega))) (hBw _ hk2)) (by light_time)
    exact ⟨by simp [hkey], hm⟩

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
# Shared-rows 2.8532298: phase greedy, the class loop (`ModSr2LayCoreRamPhaseGreedy`)

A generic RAM greedy for `greedyPhase edges` (`ModSrCoreMath`) on any `edges : Fin E → PhaseEdge V Q`:
* the edges with `max a b = c` are a linked list from `HEAD[c]` through `NXT` (`-1` ends);
* the edge arguments are a 6-word record `EA[6p ..] = (a, b, qlo, qhi, HBr, wt)`;
* one edge's table is added into `BUF` by a procedure `iPE` (any procedure meeting
  `Sr2lcpPESpec`, here `sr2lcpPEBody`), called with the other endpoint's phase and the direction;
* the class phase is the first minimum of `BUF` (`srArgMinBufStmt`).

Args of `sr2lcpGBody iPE`: `0 V, 1 Q, 2 w, 3 PH, 4 HEAD, 5 NXT, 6 BUF, 7 EA, 8 LV, 9 RED`.
Temps: `16 c, 17 p, 18 6p, 19 a, 20 b, 21 dir, 22 ξo, 23 call result` (`12–15` belong to the
buffer statements of `ModSrPhaseSub`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A linked list from head value `h` through the next-table `NXT`, ended by `-1`. -/
def Sr2lcpLL (μ : ℕ → ℤ) (NXT : ℕ) : ℤ → List ℕ → Prop
  | h, [] => h = -1
  | h, p :: t => h = (p : ℤ) ∧ Sr2lcpLL μ NXT (μ (NXT + p)) t

theorem Sr2lcpLL.congr {μ μ' : ℕ → ℤ} {NXT : ℕ} (h : ℤ) (l : List ℕ)
    (hagree : ∀ p ∈ l, μ' (NXT + p) = μ (NXT + p)) (hl : Sr2lcpLL μ NXT h l) :
    Sr2lcpLL μ' NXT h l := by
  induction l generalizing h with
  | nil => exact hl
  | cons p t ih =>
    refine ⟨hl.1, ?_⟩
    rw [hagree p (by simp)]
    exact ih _ (fun q hq => hagree q (by simp [hq])) hl.2

/-- One edge step: load the record of edge `p`, pick the direction and the other phase, call. -/
def sr2lcpEdgeStmt (iPE : ℕ) : Stmt :=
  .set 18 (k 6 *' v 17) ;;
  .set 19 (M (v 7 +' v 18)) ;;
  .set 20 (M (v 7 +' v 18 +' k 1)) ;;
  .ite (v 19 =' v 16) (.set 21 (k 1) ;; .set 22 (M (v 3 +' v 20)))
    (.set 21 (k 0) ;; .set 22 (M (v 3 +' v 19))) ;;
  .set 24 (M (v 7 +' v 18 +' k 2)) ;; .set 25 (M (v 7 +' v 18 +' k 3)) ;;
  .set 26 (M (v 7 +' v 18 +' k 4)) ;; .set 27 (M (v 7 +' v 18 +' k 5)) ;;
  .call iPE [v 6, v 1, v 2, v 9, v 8, v 24, v 25, v 26, v 22, v 21, v 27] 23

/-- The list loop of class `c`. -/
def sr2lcpListLoop (iPE : ℕ) : Stmt :=
  .while (k 0 <' v 17 +' k 1) (sr2lcpEdgeStmt iPE ;; .set 17 (M (v 5 +' v 17)))

/-- The class loop. -/
def sr2lcpGBody (iPE : ℕ) : Stmt :=
  .set 16 (k 0) ;;
  .while (v 16 <' v 0)
    (.set 17 (M (v 4 +' v 16)) ;;
     .ite (v 17 <' k 0)
       (.store (v 3 +' v 16) (k 0))
       (srZeroBufStmt ;; sr2lcpListLoop iPE ;; srArgMinBufStmt ;; .store (v 3 +' v 16) (v 13)) ;;
     .set 16 (v 16 +' k 1))

section
variable {V Q E : ℕ} [NeZero Q]

/-- The value of an edge's table at class value `s` when the other endpoint has phase `ξo`. -/
def sr2lcpECost (edges : Fin E → PhaseEdge V Q) (p : ℕ) (ξo dir s : ℕ) : ℕ :=
  if hp : p < E then
    (edges ⟨p, hp⟩).cost (if dir = 1 then (⟨s % Q, Nat.mod_lt _ (NeZero.pos Q)⟩ : Fin Q) -
        ⟨ξo % Q, Nat.mod_lt _ (NeZero.pos Q)⟩
      else (⟨ξo % Q, Nat.mod_lt _ (NeZero.pos Q)⟩ : Fin Q) - ⟨s % Q, Nat.mod_lt _ (NeZero.pos Q)⟩)
  else 0

theorem sr2lcp_stepCost_le (edges : Fin E → PhaseEdge V Q) (ξ : Fin V → Fin Q) (c : Fin V)
    (s : Fin Q) : stepCost edges ξ c s ≤ phaseTableSum edges := by
  have h1 : stepCost edges ξ c s ≤ ∑ c' : Fin Q, stepCost edges ξ c c' :=
    Finset.single_le_sum (f := fun c' => stepCost edges ξ c c') (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s)
  refine h1.trans ?_
  unfold stepCost phaseTableSum; rw [Finset.sum_comm]
  calc ∑ e ∈ Finset.univ.filter (fun e : Fin E => max (edges e).a (edges e).b = c),
        ∑ c' : Fin Q, (edges e).cost
          (if (edges e).a = c then c' - ξ (edges e).b else ξ (edges e).a - c')
      = ∑ e ∈ Finset.univ.filter (fun e : Fin E => max (edges e).a (edges e).b = c),
          ∑ d : Fin Q, (edges e).cost d := by
        refine Finset.sum_congr rfl fun e _ => ?_; split_ifs
        · exact Equiv.sum_comp (Equiv.subRight (ξ (edges e).b)) (edges e).cost
        · exact Equiv.sum_comp (Equiv.subLeft (ξ (edges e).a)) (edges e).cost
    _ ≤ ∑ e : Fin E, ∑ d : Fin Q, (edges e).cost d :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end

section
variable {V Q E : ℕ} [NeZero Q]

/-- The specification of the one-edge procedure, as the class loop uses it. -/
def Sr2lcpPESpec (lim : Limits) (P : Program) (iPE : ℕ) (edges : Fin E → PhaseEdge V Q)
    (w BUF RED LV : ℕ) (qlo qhi HBr wt eT : ℕ → ℕ) (frz : (ℕ → ℤ) → Prop) : Prop :=
  ∀ (d p : ℕ) (μ' : ℕ → ℤ) (b0 : ℕ → ℕ) (ξo dir : ℕ), p < E → frz μ' → ξo < Q →
    (dir = 0 ∨ dir = 1) → (∀ s < Q, μ' (BUF + s) = (b0 s : ℤ)) →
    (∀ s < Q, ((b0 s + sr2lcpECost edges p ξo dir s : ℕ) : ℤ) ≤ lim.word) →
    Meets lim P iPE d [(BUF : ℤ), (Q : ℤ), (w : ℤ), (RED : ℤ), (LV : ℤ), (qlo p : ℤ),
        (qhi p : ℤ), (HBr p : ℤ), (ξo : ℤ), (dir : ℤ), (wt p : ℤ)] μ' (eT p)
      fun _ μ'' => (∀ s < Q, μ'' (BUF + s) = ((b0 s + sr2lcpECost edges p ξo dir s : ℕ) : ℤ)) ∧
        ∀ a, (a < BUF ∨ BUF + Q ≤ a) → μ'' a = μ' a

/-- The edge records. -/
def Sr2lcpEA (μ : ℕ → ℤ) (EA : ℕ) (edges : Fin E → PhaseEdge V Q) (qlo qhi HBr wt : ℕ → ℕ) :
    Prop :=
  ∀ p (hp : p < E), μ (EA + 6 * p) = ((edges ⟨p, hp⟩).a.val : ℤ) ∧
    μ (EA + 6 * p + 1) = ((edges ⟨p, hp⟩).b.val : ℤ) ∧ μ (EA + 6 * p + 2) = (qlo p : ℤ) ∧
    μ (EA + 6 * p + 3) = (qhi p : ℤ) ∧ μ (EA + 6 * p + 4) = (HBr p : ℤ) ∧
    μ (EA + 6 * p + 5) = (wt p : ℤ)

/-- The term an edge adds to the step cost of its later endpoint `c`. -/
theorem sr2lcp_ecost_step (edges : Fin E → PhaseEdge V Q) (ξ : Fin V → Fin Q) (p : ℕ)
    (hp : p < E) (c : Fin V) (s : Fin Q) :
    sr2lcpECost edges p
      (if (edges ⟨p, hp⟩).a = c then (ξ (edges ⟨p, hp⟩).b).val else (ξ (edges ⟨p, hp⟩).a).val)
      (if (edges ⟨p, hp⟩).a = c then 1 else 0) s.val =
    (edges ⟨p, hp⟩).cost (if (edges ⟨p, hp⟩).a = c then s - ξ (edges ⟨p, hp⟩).b
      else ξ (edges ⟨p, hp⟩).a - s) := by
  unfold sr2lcpECost
  rw [dif_pos hp]
  by_cases h : (edges ⟨p, hp⟩).a = c
  · simp only [h, if_true]
    congr 1; congr 1 <;> ext <;> simp [Nat.mod_eq_of_lt (Fin.isLt _)]
  · simp only [h, if_false, show (0 : ℕ) ≠ 1 by decide]
    congr 1; congr 1 <;> ext <;> simp [Nat.mod_eq_of_lt (Fin.isLt _)]

set_option maxHeartbeats 1000000 in
theorem sr2lcpEdge_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    (edges : Fin E → PhaseEdge V Q) (iPE : ℕ) {w PH BUF EA LV RED : ℕ}
    (qlo qhi HBr wt eT : ℕ → ℕ) (frz : (ℕ → ℤ) → Prop) (ξ : Fin V → Fin Q) (b0 : ℕ → ℕ)
    (c p : ℕ) (hp : p < E) (hc : c < V)
    (hmax : max (edges ⟨p, hp⟩).a (edges ⟨p, hp⟩).b = ⟨c, hc⟩)
    (h1 : loc 1 = Q) (h2 : loc 2 = w) (h3 : loc 3 = PH) (h6 : loc 6 = BUF) (h7 : loc 7 = EA)
    (h8 : loc 8 = LV) (h9 : loc 9 = RED) (h16 : loc 16 = c) (h17 : loc 17 = p)
    (hEA : Sr2lcpEA μ EA edges qlo qhi HBr wt) (hfrz : frz μ)
    (hPH : ∀ u (hu : u < c), μ (PH + u) = ((ξ ⟨u, by omega⟩).val : ℤ))
    (hbuf : ∀ s < Q, μ (BUF + s) = (b0 s : ℤ))
    (hspE : EA + 6 * E ≤ lim.space) (hspP : PH + V ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h6w : (6 : ℤ) ≤ lim.word)
    (hPE : Sr2lcpPESpec lim P iPE edges w BUF RED LV qlo qhi HBr wt eT frz)
    (hword : ∀ s : Fin Q, ((b0 s.val + (edges ⟨p, hp⟩).cost
      (if (edges ⟨p, hp⟩).a = ⟨c, hc⟩ then s - ξ (edges ⟨p, hp⟩).b else ξ (edges ⟨p, hp⟩).a - s)
        : ℕ) : ℤ) ≤ lim.word)
    (hd : d < lim.depth) :
    Ends lim P d (sr2lcpEdgeStmt iPE) ⟨loc, μ⟩ (eT p + 70) fun σ =>
      (∀ r < 18, σ.loc r = loc r) ∧
      (∀ s : Fin Q, σ.mem (BUF + s.val) = ((b0 s.val + (edges ⟨p, hp⟩).cost
        (if (edges ⟨p, hp⟩).a = ⟨c, hc⟩ then s - ξ (edges ⟨p, hp⟩).b
          else ξ (edges ⟨p, hp⟩).a - s) : ℕ) : ℤ)) ∧
      ∀ a, (a < BUF ∨ BUF + Q ≤ a) → σ.mem a = μ a := by
  unfold sr2lcpEdgeStmt
  set e := edges ⟨p, hp⟩ with he
  obtain ⟨hA, hB, hLo, hHi, hHB, hWT⟩ := hEA p hp
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hpE : 6 * p + 6 ≤ 6 * E := by omega
  refine sr_setThen ((6 * p : ℕ) : ℤ) ?_
    (sr_gv_mulN (a := 6) (b := p) (sr_gv_const (c := 6) h6w) (sr_gv_var h17) (hle _ (by omega)))
    (by light_time)
  set l1 := Function.update loc 18 ((6 * p : ℕ) : ℤ) with hl1
  have g7 : SrGives lim ⟨l1, μ⟩ (v 7 +' v 18) ((EA + 6 * p : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var (by simp [hl1, h7])) (sr_gv_var (by simp [hl1])) (hle _ (by omega))
  refine sr_setThen ((e.a.val : ℕ) : ℤ) ?_ (sr_gv_load g7 (by omega) hA) (by light_time)
  set l2 := Function.update l1 19 ((e.a.val : ℕ) : ℤ) with hl2
  have g7' : SrGives lim ⟨l2, μ⟩ (v 7 +' v 18) ((EA + 6 * p : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var (by simp [hl2, hl1, h7])) (sr_gv_var (by simp [hl2, hl1])) (hle _ (by omega))
  refine sr_setThen ((e.b.val : ℕ) : ℤ) ?_
    (sr_gv_load (sr_gv_addN g7' (sr_gv_const (c := 1) (by omega)) (hle _ (by omega))) (by omega) hB)
    (by light_time)
  set l3 := Function.update l2 20 ((e.b.val : ℕ) : ℤ) with hl3
  -- direction and other phase
  have hcmp : e.a = ⟨c, hc⟩ ∨ e.b = ⟨c, hc⟩ := by
    rcases max_choice e.a e.b with h | h
    · left; rw [← h]; exact hmax
    · right; rw [← h]; exact hmax
  have hne := e.hne
  set dir : ℕ := if e.a = ⟨c, hc⟩ then 1 else 0 with hdir
  set oth : Fin V := if e.a = ⟨c, hc⟩ then e.b else e.a with hoth
  have hoth_lt : oth.val < c := by
    rw [hoth]; split_ifs with h
    · have := le_max_right e.a e.b; rw [hmax] at this
      exact lt_of_le_of_ne this (fun h' => hne (h.trans (Fin.ext h').symm))
    · have := le_max_left e.a e.b; rw [hmax] at this
      exact lt_of_le_of_ne this (fun h' => h (Fin.ext h'))
  set ξo : ℕ := (ξ oth).val with hξo
  let Qd (σ : State) : Prop := σ.loc = Function.update (Function.update l3 21 (dir : ℤ)) 22 (ξo : ℤ) ∧
    σ.mem = μ
  have hPHo : μ (PH + oth.val) = (ξo : ℤ) := hPH oth.val hoth_lt
  refine sr_next (Q1 := Qd) 11 (Ends.ite 7 ⟨trivial, trivial⟩ (fun hcnd => ?_) (fun hcnd => ?_)
    (by light_time)) (by light_time) ?_
  · have hac : e.a = ⟨c, hc⟩ := by
      apply Fin.ext
      simp [Cond.Holds, Expr.val, hl3, hl2, hl1, h16] at hcnd; exact_mod_cast hcnd
    refine sr_setThen ((1 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
    refine sr_set ((ξo : ℕ) : ℤ) ?_ (sr_gv_load (sr_gv_addN (a := PH) (b := e.b.val)
      (sr_gv_var (by simp [hl3, hl2, hl1, h3])) (sr_gv_var (by simp [hl3]))
      (hle _ (by have := e.b.isLt; omega))) (by have := e.b.isLt; omega)
      (by rw [← hPHo, hoth, if_pos hac])) (by light_time)
    exact ⟨by simp [hdir, hac], rfl⟩
  · have hac : ¬ e.a = ⟨c, hc⟩ := by
      intro h; apply hcnd
      simp [Cond.Holds, Expr.val, hl3, hl2, hl1, h16, h]
    refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
    refine sr_set ((ξo : ℕ) : ℤ) ?_ (sr_gv_load (sr_gv_addN (a := PH) (b := e.a.val)
      (sr_gv_var (by simp [hl3, hl2, hl1, h3])) (sr_gv_var (by simp [hl3, hl2]))
      (hle _ (by have := e.a.isLt; omega))) (by have := e.a.isLt; omega)
      (by rw [← hPHo, hoth, if_neg hac])) (by light_time)
    exact ⟨by simp [hdir, hac], rfl⟩
  rintro ⟨l4, μ4⟩ ⟨hl4, hm4⟩
  dsimp only at hl4 hm4
  subst hl4
  rw [hm4]
  set l4 := Function.update (Function.update l3 21 (dir : ℤ)) 22 (ξo : ℤ) with hl4
  have g7'' : SrGives lim ⟨l4, μ⟩ (v 7 +' v 18) ((EA + 6 * p : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var (by simp [hl4, hl3, hl2, hl1, h7])) (sr_gv_var (by simp [hl4, hl3, hl2, hl1]))
      (hle _ (by omega))
  refine sr_setThen ((qlo p : ℕ) : ℤ) ?_
    (sr_gv_load (sr_gv_addN g7'' (sr_gv_const (c := 2) (by omega)) (hle _ (by omega))) (by omega) hLo)
    (by light_time)
  set l5 := Function.update l4 24 ((qlo p : ℕ) : ℤ) with hl5
  have g5 : SrGives lim ⟨l5, μ⟩ (v 7 +' v 18) ((EA + 6 * p : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var (by simp [hl5, hl4, hl3, hl2, hl1, h7]))
      (sr_gv_var (by simp [hl5, hl4, hl3, hl2, hl1])) (hle _ (by omega))
  refine sr_setThen ((qhi p : ℕ) : ℤ) ?_
    (sr_gv_load (sr_gv_addN g5 (sr_gv_const (c := 3) (by omega)) (hle _ (by omega))) (by omega) hHi)
    (by light_time)
  set l6 := Function.update l5 25 ((qhi p : ℕ) : ℤ) with hl6
  have g6 : SrGives lim ⟨l6, μ⟩ (v 7 +' v 18) ((EA + 6 * p : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var (by simp [hl6, hl5, hl4, hl3, hl2, hl1, h7]))
      (sr_gv_var (by simp [hl6, hl5, hl4, hl3, hl2, hl1])) (hle _ (by omega))
  refine sr_setThen ((HBr p : ℕ) : ℤ) ?_
    (sr_gv_load (sr_gv_addN g6 (sr_gv_const (c := 4) (by omega)) (hle _ (by omega))) (by omega) hHB)
    (by light_time)
  set l7 := Function.update l6 26 ((HBr p : ℕ) : ℤ) with hl7
  have g8 : SrGives lim ⟨l7, μ⟩ (v 7 +' v 18) ((EA + 6 * p : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var (by simp [hl7, hl6, hl5, hl4, hl3, hl2, hl1, h7]))
      (sr_gv_var (by simp [hl7, hl6, hl5, hl4, hl3, hl2, hl1])) (hle _ (by omega))
  refine sr_setThen ((wt p : ℕ) : ℤ) ?_
    (sr_gv_load (sr_gv_addN g8 (sr_gv_const (c := 5) (by omega)) (hle _ (by omega))) (by omega) hWT)
    (by light_time)
  set l8 := Function.update l7 27 ((wt p : ℕ) : ℤ) with hl8
  have hξoQ : ξo < Q := (ξ oth).isLt
  have hdir01 : dir = 0 ∨ dir = 1 := by rw [hdir]; split_ifs <;> simp
  have hstep : ∀ s : Fin Q, sr2lcpECost edges p ξo dir s.val = e.cost
      (if e.a = ⟨c, hc⟩ then s - ξ e.b else ξ e.a - s) := by
    intro s
    have := sr2lcp_ecost_step edges ξ p hp ⟨c, hc⟩ s
    rw [← he] at this
    rw [← this, hξo, hoth, hdir]
    split_ifs <;> rfl
  have hw' : ∀ s < Q, ((b0 s + sr2lcpECost edges p ξo dir s : ℕ) : ℤ) ≤ lim.word := by
    intro s hs; have := hword ⟨s, hs⟩; rw [← hstep ⟨s, hs⟩] at this; exact this
  have hM := hPE (d + 1) p μ b0 ξo dir hp hfrz hξoQ hdir01 hbuf hw'
  refine Ends.callLast hM (fun r μ'' hR => ?_) ⟨by simp [Expr.Safe], by
    simp [Expr.val, hl8, hl7, hl6, hl5, hl4, hl3, hl2, hl1, h1, h2, h6, h8, h9]⟩ hd
    (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  refine ⟨fun r hr => ?_, fun s => ?_, hR.2⟩
  · simp [Function.update_of_ne (show r ≠ 23 by omega), hl8, hl7, hl6, hl5, hl4, hl3, hl2, hl1,
      Function.update_of_ne (show r ≠ 27 by omega), Function.update_of_ne (show r ≠ 26 by omega),
      Function.update_of_ne (show r ≠ 25 by omega), Function.update_of_ne (show r ≠ 24 by omega),
      Function.update_of_ne (show r ≠ 22 by omega), Function.update_of_ne (show r ≠ 21 by omega),
      Function.update_of_ne (show r ≠ 20 by omega), Function.update_of_ne (show r ≠ 19 by omega),
      Function.update_of_ne (show r ≠ 18 by omega)]
  · show μ'' _ = _
    rw [hR.1 s.val s.isLt, hstep s]

end

section
variable {V Q E : ℕ} [NeZero Q]

/-- The step-cost term of edge `p` at class `c` and value `s`. -/
def sr2lcpTerm (edges : Fin E → PhaseEdge V Q) (ξ : Fin V → Fin Q) (c : Fin V) (s : Fin Q)
    (p : ℕ) : ℕ :=
  if hp : p < E then (edges ⟨p, hp⟩).cost (if (edges ⟨p, hp⟩).a = c then s - ξ (edges ⟨p, hp⟩).b
    else ξ (edges ⟨p, hp⟩).a - s) else 0

set_option maxHeartbeats 1000000 in
theorem sr2lcpList_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    (edges : Fin E → PhaseEdge V Q) (iPE : ℕ) {w PH BUF EA LV RED NXT : ℕ}
    (qlo qhi HBr wt eT : ℕ → ℕ) (frz : (ℕ → ℤ) → Prop) (ξ : Fin V → Fin Q) (b0 : ℕ → ℕ)
    (c : ℕ) (hc : c < V) (L : List ℕ)
    (hL : ∀ p ∈ L, ∃ hp : p < E, max (edges ⟨p, hp⟩).a (edges ⟨p, hp⟩).b = ⟨c, hc⟩)
    (h1 : loc 1 = Q) (h2 : loc 2 = w) (h3 : loc 3 = PH) (h5 : loc 5 = NXT) (h6 : loc 6 = BUF)
    (h7 : loc 7 = EA) (h8 : loc 8 = LV) (h9 : loc 9 = RED) (h16 : loc 16 = c)
    (hLL : Sr2lcpLL μ NXT (loc 17) L)
    (hEA : Sr2lcpEA μ EA edges qlo qhi HBr wt) (hfrz : frz μ)
    (hfrzB : ∀ μ' μ'', frz μ' → (∀ a, (a < BUF ∨ BUF + Q ≤ a) → μ'' a = μ' a) → frz μ'')
    (hPH : ∀ u (hu : u < c), μ (PH + u) = ((ξ ⟨u, by omega⟩).val : ℤ))
    (hbuf : ∀ s < Q, μ (BUF + s) = (b0 s : ℤ))
    (hdEA : EA + 6 * E ≤ BUF ∨ BUF + Q ≤ EA) (hdN : NXT + E ≤ BUF ∨ BUF + Q ≤ NXT)
    (hdP : PH + V ≤ BUF ∨ BUF + Q ≤ PH)
    (hspE : EA + 6 * E ≤ lim.space) (hspP : PH + V ≤ lim.space) (hspN : NXT + E ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h6w : (6 : ℤ) ≤ lim.word)
    (hPE : Sr2lcpPESpec lim P iPE edges w BUF RED LV qlo qhi HBr wt eT frz)
    (hword : ∀ s : Fin Q, ((b0 s.val + (L.map (sr2lcpTerm edges ξ ⟨c, hc⟩ s)).sum : ℕ) : ℤ) ≤
      lim.word)
    (hd : d < lim.depth) :
    Ends lim P d (sr2lcpListLoop iPE) ⟨loc, μ⟩
      (∑ i ∈ Finset.range L.length, (eT (L.getD i 0) + 81) + 6) fun σ =>
      (∀ r < 17, σ.loc r = loc r) ∧
      (∀ s : Fin Q, σ.mem (BUF + s.val) =
        ((b0 s.val + (L.map (sr2lcpTerm edges ξ ⟨c, hc⟩ s)).sum : ℕ) : ℤ)) ∧
      ∀ a, (a < BUF ∨ BUF + Q ≤ a) → σ.mem a = μ a := by
  unfold sr2lcpListLoop
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hmono : ∀ (s : Fin Q) i, b0 s.val + ((L.take i).map (sr2lcpTerm edges ξ ⟨c, hc⟩ s)).sum ≤
      b0 s.val + (L.map (sr2lcpTerm edges ξ ⟨c, hc⟩ s)).sum := by
    intro s i
    have := List.take_append_drop i L
    conv_rhs => rw [← this]
    rw [List.map_append, List.sum_append]; omega
  let I (i : ℕ) (σ : State) : Prop :=
    (∀ r < 17, σ.loc r = loc r) ∧ Sr2lcpLL σ.mem NXT (σ.loc 17) (L.drop i) ∧
    (∀ s : Fin Q, σ.mem (BUF + s.val) =
      ((b0 s.val + ((L.take i).map (sr2lcpTerm edges ξ ⟨c, hc⟩ s)).sum : ℕ) : ℤ)) ∧
    ∀ a, (a < BUF ∨ BUF + Q ≤ a) → σ.mem a = μ a
  have hEw := hle (NXT + E) hspN
  refine (Ends.while I L.length (fun i => eT (L.getD i 0) + 75) ?_ ?_ ?_).mono
    (by simp only [Cond.cost, Expr.cost]; apply le_of_eq; congr 1
        exact Finset.sum_congr rfl fun i _ => by ring) (fun _ h => h)
  · exact ⟨fun _ _ => rfl, by simpa using hLL, fun s => by simp [hbuf s.val s.isLt], fun _ _ => rfl⟩
  · rintro i ⟨li, μi⟩ hi ⟨hl, hLLi, hb, hout⟩
    dsimp only at hl hLLi hb hout
    rw [List.drop_eq_getElem_cons hi] at hLLi
    obtain ⟨h17, hLLn⟩ := hLLi
    set p := L[i] with hpdef
    obtain ⟨hp, hmax⟩ := hL p (List.getElem_mem hi)
    have hgd : L.getD i 0 = p := by simp [hi, hpdef]
    refine ⟨by simp [Cond.Safe, Expr.Safe, Op.eval, h17, abs_le]; omega,
      by simp [Cond.Holds, Expr.val, Op.eval, h17]; try omega, ?_⟩
    have hEAi : Sr2lcpEA μi EA edges qlo qhi HBr wt := by
      intro q hq
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hEA q hq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hout _ (by omega)] <;> assumption
    have hE := sr2lcpEdge_ends (lim := lim) (P := P) (d := d) (loc := li) (μ := μi) edges iPE
      (w := w) (PH := PH) (BUF := BUF) (EA := EA) (LV := LV) (RED := RED)
      qlo qhi HBr wt eT frz ξ (fun s => b0 s + ((L.take i).map
        (sr2lcpTerm edges ξ ⟨c, hc⟩ ⟨s % Q, Nat.mod_lt _ (NeZero.pos Q)⟩)).sum) c p hp hc hmax
      (by rw [hl 1 (by omega), h1]) (by rw [hl 2 (by omega), h2]) (by rw [hl 3 (by omega), h3])
      (by rw [hl 6 (by omega), h6]) (by rw [hl 7 (by omega), h7]) (by rw [hl 8 (by omega), h8])
      (by rw [hl 9 (by omega), h9]) (by rw [hl 16 (by omega), h16]) h17 hEAi
      (hfrzB μ μi hfrz hout)
      (fun u hu => by rw [hout _ (by omega)]; exact hPH u hu)
      (fun s hs => by rw [hb ⟨s, hs⟩]; simp [Nat.mod_eq_of_lt hs])
      hspE hspP hsw h6w hPE
      (fun s => by
        refine le_trans ?_ (hword s)
        have := hmono s (i + 1)
        rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append] at this
        simp only [Nat.mod_eq_of_lt s.isLt, Fin.eta]
        have ht : (sr2lcpTerm edges ξ ⟨c, hc⟩ s p) = (edges ⟨p, hp⟩).cost
            (if (edges ⟨p, hp⟩).a = ⟨c, hc⟩ then s - ξ (edges ⟨p, hp⟩).b
              else ξ (edges ⟨p, hp⟩).a - s) := by simp [sr2lcpTerm, hp]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ← hpdef, ht] at this
        exact_mod_cast (by omega : _ ≤ _))
      hd
    refine sr_next (eT p + 70) hE (by rw [hgd]; omega) ?_
    rintro ⟨l2, μ2⟩ ⟨hl2, hb2, hout2⟩
    dsimp only at hl2 hb2 hout2
    have g17 : l2 17 = (p : ℤ) := by rw [hl2 17 (by omega), h17]
    have g5 : l2 5 = (NXT : ℤ) := by rw [hl2 5 (by omega), hl 5 (by omega), h5]
    refine sr_set (μi (NXT + p)) ?_ (sr_gv_load (sr_gv_addN (sr_gv_var g5) (sr_gv_var g17)
      (hle _ (by omega))) (by omega) (by show μ2 _ = _; rw [hout2 _ (by omega)]))
      (by rw [hgd]; light_time)
    refine ⟨fun r hr => ?_, ?_, fun s => ?_, fun a ha => ?_⟩
    · dsimp only; rw [Function.update_of_ne (by omega), hl2 r (by omega), hl r hr]
    · dsimp only; simp only [Function.update_self]
      refine Sr2lcpLL.congr _ _ (fun q hq => ?_) hLLn
      have : q < E := (hL q (List.mem_of_mem_drop hq)).1
      rw [hout2 _ (by omega)]
    · dsimp only
      rw [hb2 s, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]
      have ht : (sr2lcpTerm edges ξ ⟨c, hc⟩ s p) = (edges ⟨p, hp⟩).cost
          (if (edges ⟨p, hp⟩).a = ⟨c, hc⟩ then s - ξ (edges ⟨p, hp⟩).b
            else ξ (edges ⟨p, hp⟩).a - s) := by simp [sr2lcpTerm, hp]
      simp only [Nat.mod_eq_of_lt s.isLt, Fin.eta, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, ← hpdef, ht]
      push_cast; ring
    · dsimp only; rw [hout2 a ha, hout a ha]
  · rintro ⟨lf, μf⟩ ⟨hl, hLLf, hb, hout⟩
    dsimp only at hl hLLf hb hout
    rw [List.drop_length] at hLLf
    have h17 : lf 17 = -1 := hLLf
    refine ⟨by simp [Cond.Safe, Expr.Safe, Op.eval, h17, abs_le]; omega,
      by simp [Cond.Holds, Expr.val, Op.eval, h17],
      hl, fun s => by show μf _ = _; rw [hb s, List.take_length], hout⟩

end

section
variable {V Q E : ℕ} [NeZero Q]

/-- The list of a class enumerates the edges whose later endpoint is the class. -/
def Sr2lcpBuckets (μ : ℕ → ℤ) (HEAD NXT : ℕ) (edges : Fin E → PhaseEdge V Q) (bk : ℕ → List ℕ) :
    Prop :=
  ∀ c (hc : c < V), Sr2lcpLL μ NXT (μ (HEAD + c)) (bk c) ∧ (bk c).Nodup ∧
    ∀ p, p ∈ bk c ↔ ∃ hp : p < E, max (edges ⟨p, hp⟩).a (edges ⟨p, hp⟩).b = ⟨c, hc⟩

theorem sr2lcp_stepCost_list (edges : Fin E → PhaseEdge V Q) (ξ : Fin V → Fin Q) (c : Fin V)
    (L : List ℕ) (hnd : L.Nodup)
    (hL : ∀ p, p ∈ L ↔ ∃ hp : p < E, max (edges ⟨p, hp⟩).a (edges ⟨p, hp⟩).b = c) (s : Fin Q) :
    stepCost edges ξ c s = (L.map (sr2lcpTerm edges ξ c s)).sum := by
  rw [← List.sum_toFinset _ hnd]
  unfold stepCost
  have hset : (Finset.univ.filter (fun e : Fin E => max (edges e).a (edges e).b = c)).map
      Fin.valEmbedding = L.toFinset := by
    ext p
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      List.mem_toFinset, hL]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e.isLt, by simpa using he⟩
    · rintro ⟨hp, h⟩; exact ⟨⟨p, hp⟩, h, rfl⟩
  rw [← hset, Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [sr2lcpTerm, e.isLt]

/-- Time of the class loop. -/
def sr2lcpGTime (Q V : ℕ) (bk : ℕ → List ℕ) (eT : ℕ → ℕ) : ℕ :=
  ∑ c ∈ Finset.range V, (if bk c = [] then 40 else
    44 * Q + 100 + ∑ i ∈ Finset.range (bk c).length, (eT ((bk c).getD i 0) + 81)) + 10

set_option maxHeartbeats 2000000 in
theorem sr2lcpG_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    (edges : Fin E → PhaseEdge V Q) (iPE : ℕ) {w PH HEAD NXT BUF EA LV RED : ℕ}
    (qlo qhi HBr wt eT : ℕ → ℕ) (frz : (ℕ → ℤ) → Prop) (bk : ℕ → List ℕ)
    (hbk : Sr2lcpBuckets μ HEAD NXT edges bk)
    (hEA : Sr2lcpEA μ EA edges qlo qhi HBr wt) (hfrz : frz μ)
    (hfrzG : ∀ μ' μ'', frz μ' → (∀ a, (a < PH ∨ PH + V ≤ a) → (a < BUF ∨ BUF + Q ≤ a) →
      μ'' a = μ' a) → frz μ'')
    (hdEA : EA + 6 * E ≤ BUF ∨ BUF + Q ≤ EA) (hdN : NXT + E ≤ BUF ∨ BUF + Q ≤ NXT)
    (hdP : PH + V ≤ BUF ∨ BUF + Q ≤ PH)
    (hdEAP : EA + 6 * E ≤ PH ∨ PH + V ≤ EA) (hdNP : NXT + E ≤ PH ∨ PH + V ≤ NXT)
    (hdH : HEAD + V ≤ PH ∨ PH + V ≤ HEAD) (hdHB : HEAD + V ≤ BUF ∨ BUF + Q ≤ HEAD)
    (hspE : EA + 6 * E ≤ lim.space) (hspP : PH + V ≤ lim.space) (hspN : NXT + E ≤ lim.space)
    (hspH : HEAD + V ≤ lim.space) (hspB : BUF + Q ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h6w : (6 : ℤ) ≤ lim.word)
    (hPE : Sr2lcpPESpec lim P iPE edges w BUF RED LV qlo qhi HBr wt eT frz)
    (htab : (phaseTableSum edges : ℤ) ≤ lim.word)
    (hd : d < lim.depth) :
    Ends lim P d (sr2lcpGBody iPE)
      ⟨frame [(V : ℤ), (Q : ℤ), (w : ℤ), (PH : ℤ), (HEAD : ℤ), (NXT : ℤ), (BUF : ℤ), (EA : ℤ),
        (LV : ℤ), (RED : ℤ)], μ⟩
      (sr2lcpGTime Q V bk eT) fun σ =>
      (∀ c (hc : c < V), σ.mem (PH + c) = ((greedyPhase edges ⟨c, hc⟩).val : ℤ)) ∧
      ∀ a, (a < PH ∨ PH + V ≤ a) → (a < BUF ∨ BUF + Q ≤ a) → σ.mem a = μ a := by
  unfold sr2lcpGBody sr2lcpGTime
  set args : List ℤ := [(V : ℤ), (Q : ℤ), (w : ℤ), (PH : ℤ), (HEAD : ℤ), (NXT : ℤ), (BUF : ℤ),
    (EA : ℤ), (LV : ℤ), (RED : ℤ)] with hargs
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hQpos : 0 < Q := NeZero.pos Q
  let good (r : ℕ) : Prop := r < 12 ∨ (16 ≤ r ∧ r < 17)
  let I (c : ℕ) (σ : State) : Prop :=
    ∃ hcV : c ≤ V,
      (∀ r < 12, σ.loc r = frame args r) ∧ σ.loc 16 = (c : ℤ) ∧
      (∀ u (hu : u < c), σ.mem (PH + u) =
        ((greedyPhasePrefix edges c hcV ⟨u, by omega⟩).val : ℤ)) ∧
      ∀ a, (a < PH ∨ PH + V ≤ a) → (a < BUF ∨ BUF + Q ≤ a) → σ.mem a = μ a
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by light_time)
  refine (Ends.while I V (fun c => if bk c = [] then 30 else
      44 * Q + 90 + ∑ i ∈ Finset.range (bk c).length, (eT ((bk c).getD i 0) + 81)) ?_ ?_ ?_).mono
    ?_ (fun _ h => h)
  · refine ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (show r ≠ 16 by omega)],
      by simp, fun u hu => by omega, fun _ _ _ => rfl⟩
  · rintro c ⟨lc, μc⟩ hc ⟨hcV, hl, h16, hph, hout⟩
    dsimp only at hl h16 hph hout
    have e : ∀ r (hr : r < 10), lc r = args.getD r 0 := fun r hr => hl r (by omega)
    have e0 : lc 0 = V := by simpa [hargs] using e 0 (by omega)
    have e1 : lc 1 = Q := by simpa [hargs] using e 1 (by omega)
    have e2 : lc 2 = w := by simpa [hargs] using e 2 (by omega)
    have e3 : lc 3 = PH := by simpa [hargs] using e 3 (by omega)
    have e4 : lc 4 = HEAD := by simpa [hargs] using e 4 (by omega)
    have e5 : lc 5 = NXT := by simpa [hargs] using e 5 (by omega)
    have e6 : lc 6 = BUF := by simpa [hargs] using e 6 (by omega)
    have e7 : lc 7 = EA := by simpa [hargs] using e 7 (by omega)
    have e8 : lc 8 = LV := by simpa [hargs] using e 8 (by omega)
    have e9 : lc 9 = RED := by simpa [hargs] using e 9 (by omega)
    have hVw := hle (PH + V) hspP
    refine ⟨⟨trivial, trivial⟩, by simp [Cond.Holds, Expr.val, h16, e0]; omega, ?_⟩
    obtain ⟨hLL, hnd, hmem⟩ := hbk c hc
    set ξp := greedyPhasePrefix edges c hcV with hξp
    have hμH : μc (HEAD + c) = μ (HEAD + c) := hout _ (by omega) (by omega)
    have hLLc : Sr2lcpLL μc NXT (μ (HEAD + c)) (bk c) :=
      Sr2lcpLL.congr _ _ (fun p hp => by
        have : p < E := ((hmem p).mp hp).1
        exact hout _ (by omega) (by omega)) hLL
    have hnext : greedyPhasePrefix edges (c + 1) hc = Function.update ξp ⟨c, hc⟩
        (argMinFin (stepCost edges ξp ⟨c, hc⟩)) := rfl
    set am : ℤ := ((argMinFin (stepCost edges ξp ⟨c, hc⟩)).val : ℤ) with ham
    -- the state after storing the phase of class c
    let Q1 (σ : State) : Prop := ∃ (l' μ' : ℕ → ℤ), σ = ⟨l', Function.update μ' (PH + c) am⟩ ∧
      (∀ r < 12, l' r = lc r) ∧ l' 16 = c ∧
      (∀ u (hu : u < c), μ' (PH + u) = ((ξp ⟨u, by omega⟩).val : ℤ)) ∧
      (∀ a, (a < PH ∨ PH + V ≤ a) → (a < BUF ∨ BUF + Q ≤ a) → μ' a = μ a)
    have hfin : ∀ σ T, Q1 σ → 4 ≤ T → Ends lim P d (.set 16 (v 16 +' k 1)) σ T (I (c + 1)) := by
      rintro σ T ⟨l', μ', rfl, hl', h16', hph', hout'⟩ hT
      refine sr_set ((c + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var h16') (sr_gv_const (c := 1) (by omega))
        (hle _ (by omega))) (by light_time)
      refine ⟨hc, fun r hr => ?_, by simp, fun u hu => ?_, fun a ha hb => ?_⟩
      · dsimp only; rw [Function.update_of_ne (by omega), hl' r hr]; exact hl r hr
      · dsimp only
        rw [hnext]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
        · rw [Function.update_of_ne (by omega), hph' u hu, Function.update_of_ne]
          intro h; have := congrArg Fin.val h; simp at this; omega
        · simp [ham]
      · dsimp only; rw [Function.update_of_ne (by rcases ha with ha | ha <;> omega), hout' a ha hb]
    have g4 : lc 4 = HEAD := e4
    by_cases hemp : bk c = []
    · -- empty bucket: the step cost is zero
      have hzero : stepCost edges ξp ⟨c, hc⟩ = fun _ => 0 := by
        funext s; rw [sr2lcp_stepCost_list edges ξp ⟨c, hc⟩ (bk c) hnd hmem s, hemp]; rfl
      have ham0 : am = 0 := by rw [ham, hzero, sr_argMinFin_zero]; rfl
      rw [hemp] at hLLc
      have hh : μ (HEAD + c) = -1 := hLLc
      simp only [hemp, if_true]
      refine sr_setThen (μ (HEAD + c)) ?_ (sr_gv_load (sr_gv_addN (sr_gv_var g4) (sr_gv_var h16)
        (hle _ (by omega))) (by omega) hμH) (by light_time)
      set l1 := Function.update lc 17 (μ (HEAD + c)) with hl1
      refine sr_next (Q1 := Q1) 14 (Ends.ite 10 ⟨trivial, by simp [Expr.Safe]; omega⟩
        (fun hcnd => ?_) (fun hcnd => absurd (by simp [Cond.Holds, Expr.val, hl1, hh]) hcnd)
        (by light_time)) (by light_time) (fun σ hσ => hfin σ _ hσ (by light_time))
      refine sr_store (PH + c) 0 ?_ ⟨sr_gv_addN (a := PH) (b := c) (sr_gv_var (by simp [hl1, e3]))
        (sr_gv_var (by simp [hl1, h16])) (hle _ (by omega)), sr_gv_const (c := 0) (by omega), by omega⟩
        (by light_time)
      refine ⟨l1, μc, by rw [ham0], fun r hr => by simp [hl1, Function.update_of_ne (show r ≠ 17 by omega)],
        by simp [hl1, h16], hph, hout⟩
    · -- nonempty bucket
      obtain ⟨p0, rest, hcons⟩ := List.exists_cons_of_ne_nil hemp
      have hh : μ (HEAD + c) = (p0 : ℤ) := by rw [hcons] at hLLc; exact hLLc.1
      simp only [hemp, if_false]
      refine sr_setThen (μ (HEAD + c)) ?_ (sr_gv_load (sr_gv_addN (sr_gv_var g4) (sr_gv_var h16)
        (hle _ (by omega))) (by omega) hμH) (by light_time)
      set l1 := Function.update lc 17 (μ (HEAD + c)) with hl1
      set Sg := ∑ i ∈ Finset.range (bk c).length, (eT ((bk c).getD i 0) + 81) with hSg
      refine sr_next (Q1 := Q1) (44 * Q + 64 + Sg) (Ends.ite (44 * Q + 60 + Sg)
        ⟨trivial, by simp [Expr.Safe]; omega⟩
        (fun hcnd => absurd hcnd (by
          simp only [Cond.Holds, Expr.val, hl1, Function.update_self, hh]; omega))
        (fun _ => ?_) (by light_time)) (by light_time) (fun σ hσ => hfin σ _ hσ (by light_time))
      refine sr_next (18 * Q + 10) (srZeroBuf_ends (loc := l1) (μ := μc) (by simp [hl1, e1])
        (by simp [hl1, e6]) hspB hsw)
        (by light_time) ?_
      rintro ⟨l2, μ2⟩ ⟨hl2a, hl2b, hout2, hz2⟩
      dsimp only at hl2a hl2b hout2 hz2
      have hstep : ∀ s : Fin Q, stepCost edges ξp ⟨c, hc⟩ s =
          ((bk c).map (sr2lcpTerm edges ξp ⟨c, hc⟩ s)).sum :=
        sr2lcp_stepCost_list edges ξp ⟨c, hc⟩ (bk c) hnd (hmem)
      have hL := sr2lcpList_ends (lim := lim) (P := P) (d := d) (loc := l2) (μ := μ2) edges iPE
        (w := w) (PH := PH) (BUF := BUF) (EA := EA) (LV := LV) (RED := RED) (NXT := NXT)
        qlo qhi HBr wt eT frz ξp (fun _ => 0) c hc (bk c) (fun p hp => (hmem p).mp hp)
        (by rw [hl2a 1 (by omega)]; simp [hl1, e1]) (by rw [hl2a 2 (by omega)]; simp [hl1, e2])
        (by rw [hl2a 3 (by omega)]; simp [hl1, e3]) (by rw [hl2a 5 (by omega)]; simp [hl1, e5])
        (by rw [hl2a 6 (by omega)]; simp [hl1, e6]) (by rw [hl2a 7 (by omega)]; simp [hl1, e7])
        (by rw [hl2a 8 (by omega)]; simp [hl1, e8]) (by rw [hl2a 9 (by omega)]; simp [hl1, e9])
        (by rw [hl2b 16 (by omega)]; simp [hl1, h16])
        (by rw [hl2b 17 (by omega)]; simp only [hl1, Function.update_self]
            exact Sr2lcpLL.congr _ _ (fun p hp => by
              have : p < E := ((hmem p).mp hp).1
              exact hout2 _ (by omega)) hLLc)
        (by intro q hq; obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hEA q hq
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              (rw [hout2 _ (by omega), hout _ (by omega) (by omega)]; assumption))
        (hfrzG μ μ2 hfrz (fun a ha hb => by rw [hout2 a hb, hout a ha hb]))
        (fun μ' μ'' h1 h2 => hfrzG μ' μ'' h1 (fun a _ hb => h2 a hb))
        (fun u hu => by rw [hout2 _ (by omega), hph u hu])
        (fun s hs => by rw [hz2 s hs]; rfl)
        hdEA hdN hdP hspE hspP hspN hsw h6w hPE
        (fun s => by
          rw [← hstep s]
          exact le_trans (by exact_mod_cast (by simpa using sr2lcp_stepCost_le edges ξp ⟨c, hc⟩ s)) htab)
        hd
      refine sr_next (Sg + 6) hL (by light_time) ?_
      rintro ⟨l3, μ3⟩ ⟨hl3, hb3, hout3⟩
      dsimp only at hl3 hb3 hout3
      have hbuf3 : ∀ s : Fin Q, μ3 (BUF + s.val) = (stepCost edges ξp ⟨c, hc⟩ s : ℤ) := by
        intro s; rw [hb3 s, hstep s]; simp
      have g1 : l3 1 = Q := by rw [hl3 1 (by omega), hl2a 1 (by omega)]; simp [hl1, e1]
      have g6 : l3 6 = BUF := by rw [hl3 6 (by omega), hl2a 6 (by omega)]; simp [hl1, e6]
      refine sr_next (26 * Q + 20) (srArgMinBuf_ends (g := stepCost edges ξp ⟨c, hc⟩) g1 g6 hbuf3
        hspB hsw) (by light_time) ?_
      rintro ⟨l4, μ4⟩ ⟨hl4a, hl4b, hm4, h13⟩
      dsimp only at hl4a hl4b hm4 h13
      subst hm4
      have g3 : l4 3 = PH := by
        rw [hl4a 3 (by omega), hl3 3 (by omega), hl2a 3 (by omega)]; simp [hl1, e3]
      have g16 : l4 16 = c := by
        rw [hl4b 16 (by omega), hl3 16 (by omega), hl2b 16 (by omega)]; simp [hl1, h16]
      refine sr_store (PH + c) _ ?_ ⟨sr_gv_addN (a := PH) (b := c) (sr_gv_var g3)
        (sr_gv_var g16) (hle _ (by omega)), sr_gv_var h13, by omega⟩ (by light_time)
      refine ⟨l4, μ4, rfl, fun r hr => ?_, g16, fun u hu => ?_, fun a ha hb => ?_⟩
      · rw [hl4a r hr, hl3 r (by omega), hl2a r hr]; simp [hl1, Function.update_of_ne (show r ≠ 17 by omega)]
      · rw [hout3 _ (by omega), hout2 _ (by omega), hph u hu]
      · rw [hout3 a hb, hout2 a hb, hout a ha hb]
  · rintro ⟨lf, μf⟩ ⟨hcV, hl, h16, hph, hout⟩
    dsimp only at hl h16 hph hout
    have e0 : lf 0 = V := by simpa [hargs] using hl 0 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp [Cond.Holds, Expr.val, h16, e0], fun c hc => ?_, hout⟩
    show μf _ = _
    rw [hph c hc]; rfl
  · simp only [Cond.cost, Expr.cost]
    have := Finset.sum_le_sum (s := Finset.range V)
      (f := fun c => 1 + 1 + 1 + 1 + (if bk c = [] then 30 else
        44 * Q + 90 + ∑ i ∈ Finset.range (bk c).length, (eT ((bk c).getD i 0) + 81)))
      (g := fun c => if bk c = [] then 40 else
        44 * Q + 100 + ∑ i ∈ Finset.range (bk c).length, (eT ((bk c).getD i 0) + 81))
      (fun c _ => by split_ifs <;> omega)
    omega

end

end APSPResearch.Modular.SharedRows

end
end

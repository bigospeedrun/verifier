import Submission.M142
import Submission.M4
import Submission.M43
import Submission.M6
import Submission.M67
import Submission.M68
import Submission.M71
import Submission.M72
import Submission.M76
import Submission.M77
import Submission.M86
import Submission.M87
import Submission.M90
import Submission.M93
import Submission.M94
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierL2_Build_WriteCost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer: `frontierL2W_cost`

`frontierL2W_cost` bounds four clocks. Each is a part of the form `L2WCostFits pairC q`.
`frontierL2W_cost_of_parts` merges them into one clock. All four parts are proved from the panel
parts (`FrontierL2_Build_WritePanel`) and two remaining math stubs:

| part | proof |
|---|---|
| `l2w_widthFits` | `T.width = l2Packed ≤ l2WidthMax` (`frontierL2P_packed_done`), then `l2Width_main` |
| `l2w_denseFits` | region cells (`l2w_cellsSum_le`: arena `≤ K·fuelTerm`, `l2wa_span_le`) + per job dense work `≤ panelWork+22·|r||c|`; `(w+66)·entries` by `l2w_bitsFits` |
| `l2w_tileFits` | region cells as above + per job descriptor `≤ 106·panelWork+l2wTileC·|r||c|`; `w ≤ h2WMax ≤ 2W(env+1)` (`l2w_wMax_clock`, `l2w_n_le_env`) |
| `l2w_dispatchFits` | per job (`l2w_job_fuel_le`, from `runtimeBatchScatterFuel_logRate`): `fuel ≤ coef(d)·ι^{121/10+ε}+(16·bits+52)·count+73`; `bits ≤ w` (from `L2WLay`) |

**Remaining stubs (math):**
* `l2w_fuelSumFits` (L): `Σ_{J∈D} coef(d)·(a.inner^d)^{121/10+ε} ≤ clock`. Grid chunking with
  `ρκ = ι^{121/10}` gives `Σ_{J∈g} ι^{121/10+ε} ≤ 2(R·C·ι^ε+C·ι^{11/10+ε})`. Then apply
  `l2w_inventory` at `e = 11/10+ε` and `frontierL2P_levelStartup_done`.
* `l2w_bitsFits` (S/M): `(h2WMax+1)·outer·l2Packed ≤ clock`.

**Margin.** `coef(d) = O(log n)`, `ι^ε` and `ball^ε` cost `n^{≤10⁻¹²}`. `l2w_reads_lower` (proved:
`reads ≥ 0.403054777`) together with `ψ < 0.40305471` gives `(b+φ)(reads-ψ) ≥ 2.9·10⁻⁹`, which pays
for them, so `ψ ≤ 0.4030547` is not needed.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- A clock quantity of the writer's output fits the H2 clock. -/
def L2WCostFits (pairC W : ℕ) (q : H2QTiles → ℕ) : Prop :=
  ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (T : H2QTiles), 1 < x.p → PlanGood x hp plan pairC →
    L2WOut x hp hn source plan T → L2WLay W T x hp plan →
    q T ≤ h2Clock K N g (foldedScratchOracleTask.pars x)

/-- (margin, proved) The exact read budget: `reads ≥ 0.403054777`. The true value is `0.40305477708`. -/
theorem l2w_reads_lower : (403054777/10^9 : ℝ) ≤ savedHighSparseReadBudget := by
  norm_num [savedHighSparseReadBudget, PriceTreeReplay.replayBudgets, savedBudgetDecrease]

/-- (width, proved) `T.width = l2Packed ≤ l2WidthMax ≤ C·(h2Env+1)`. -/
theorem l2w_widthFits (pairC W : ℕ) : L2WCostFits pairC W (·.width) := by
  obtain ⟨C,N,hW⟩ := l2Width_main pairC
  refine ⟨C,N,l2WidthMax pairC,fun x _ hp hn source plan T _ hG _ hL => ?_⟩
  have hWidth : T.width ≤ l2WidthMax pairC (foldedScratchOracleTask.pars x) :=
    hL.2.2.2.1 ▸ frontierL2P_packed_done pairC x hp plan hG
  unfold h2Clock
  split_ifs with hR
  · simpa using hWidth.trans (hW _ hR)
  · exact hWidth.trans (Nat.le_add_left _ _)

/-- The coefficient words of the low action (independent of depth). -/
def l2wCoefLen : ℕ :=
  l2wAction.rank*(l2wAction.rows*l2wAction.inner)+l2wAction.rank*(l2wAction.inner*l2wAction.cols)+
    l2wAction.rows*l2wAction.cols*l2wAction.rank

/-- A linear combination of three clocks and a constant is a clock. -/
theorem l2w_clock_lin (a b c₀ K₁ N₁ K₂ N₂ K₃ N₃ : ℕ) (g₁ g₂ g₃ : List ℕ → ℕ) :
    ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ pars, a*h2Clock K₁ N₁ g₁ pars+b*h2Clock K₂ N₂ g₂ pars+
      h2Clock K₃ N₃ g₃ pars+c₀ ≤ h2Clock K N g pars :=
  ⟨_,_,_,fun pars => le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_trans
    (Nat.add_le_add (h2Clock_affine a 0 K₁ N₁ g₁ pars) (h2Clock_affine b 0 K₂ N₂ g₂ pars))
    (h2Clock_add _ _ _ _ 0 _ _ pars)) _) c₀) (h2Clock_add _ _ K₃ N₃ c₀ _ g₃ pars)⟩

/-- `n ≤ h2Env` on regular parameters: the read exponent is at least `3-b ≥ 1`. -/
theorem l2w_n_le_env {N : ℕ} {pars : List ℕ} (hR : h2Regular N pars) : parN pars ≤ h2Env pars := by
  obtain ⟨-,-,hp2,-⟩ := hR
  set n := parN pars
  rcases Nat.eq_zero_or_pos n with h0 | hn1
  · rw [h0]; exact Nat.zero_le _
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hφ : 0 ≤ h2Phase pars := by
    unfold h2Phase Real.logb
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ parP pars by omega)))
      (Real.log_nonneg hnR)
  have hRead := savedHighSparseIncidenceExponent_le_read (h2Phase pars) 0 0 hφ
    (le_trans (by norm_num) l2w_reads_lower) (by norm_num)
  have hE : (1 : ℝ) ≤ savedHighSparsePerTrialReadExponent (h2Phase pars)+h2EnvSlack := by
    have : (0 : ℝ) ≤ h2EnvSlack := by unfold h2EnvSlack; positivity
    unfold savedHighSparseIncidenceExponent fullFoldWitnessBlockExponent at hRead
    linarith
  have h1 : (n : ℝ) ≤ (n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)+h2EnvSlack) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hnR hE
  have h2 : (0 : ℝ) ≤ (n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+h2EnvSlack) :=
    by positivity
  have h3 := ((show (n : ℝ) ≤ (n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+
      h2EnvSlack)+(n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)+h2EnvSlack) by
    linarith).trans (Nat.le_ceil _)).trans (h2Env_ceil_le pars)
  exact_mod_cast h3

/-- The word size fits a clock: `h2WMax W = W·(log n+2) ≤ 2W·(env+1)`. -/
theorem l2w_wMax_clock (W : ℕ) (pars : List ℕ) :
    h2WMax W pars ≤ h2Clock (2*W) 1 (h2WMax W) pars := by
  unfold h2Clock
  split_ifs with hR
  · have h1 := l2w_n_le_env hR
    have h2 := Nat.log_le_self 2 (parN pars)
    unfold h2WMax
    calc W*(Nat.log 2 (parN pars)+2) ≤ W*(2*(h2Env pars+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*W*(h2Env pars+1)+0 := by ring
  · exact Nat.le_add_left _ _

/-- The constant of the tile part per entry. -/
def l2wTileC : ℕ := 2+(1380+10*l2wCoefLen+selectorArenaMetadataTime+selectorJobDispatchRowTime)

/-- The machine coefficient of a depth-`d` job of the low action. -/
def l2wFuelCoef (d : ℕ) : ℕ :=
  selectorBilinearMachineCoefficient l2wAction.rows l2wAction.inner l2wAction.cols l2wAction.rank d+
    45*d+232

/-- The core-fuel term of one plan job: `coef(d)·(a.inner^d)^{121/10+ε}`. -/
def l2wFuelTerm {M k : ℕ} (J : L2WJob M k) : ℝ :=
  (l2wFuelCoef J.depth : ℝ)*(((l2wAction.inner : ℕ) : ℝ)^J.depth)^((121/10 : ℝ)+l2wEps)

/-- (dispatch math, L) The core fuel of a good plan fits a clock. Grid chunking gives
`Σ_{J∈g} ι^{121/10+ε} ≤ 2(R·C·ι^ε+C·ι^{11/10+ε})` (`ρκ = ι^{121/10}`); then `l2w_inventory` at
`e = 11/10+ε` and `frontierL2P_levelStartup_done`. The `coef(d) = O(log n)` factor, `ι^ε` and
`ball^ε` cost `n^{≤10⁻¹²}`, paid by `l2w_reads_lower` (`(b+φ)(reads-ψ) ≥ 2.9·10⁻⁹`). -/
theorem l2w_fuelSumFits (pairC : ℕ) : ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) [NeZero (outer x hp)]
    (hW : l2Win x hp ≤ outer x hp) (D : List (L2WJob (mid x hp) (outer x hp))),
    PlanGood x hp plan pairC → L2WPlanGood x hp hn source plan hW D →
    (D.map l2wFuelTerm).sum ≤ (h2Clock K N g (foldedScratchOracleTask.pars x) : ℝ) := by
  sorry

/-- (dispatch math, S/M) The batch-read term: `(h2WMax+1)·outer·l2Packed` fits a clock. This is the
entries bound `l2w_entriesFits` with a `log n` factor, inside the same slack. -/
theorem l2w_bitsFits (pairC W : ℕ) : ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (plan : Plan x hp), PlanGood x hp plan pairC →
    (h2WMax W (foldedScratchOracleTask.pars x)+1)*(outer x hp*l2Packed x hp plan) ≤
      h2Clock K N g (foldedScratchOracleTask.pars x) := by
  sorry

/-- The charge of a batch is at most its fuel plus `29`. -/
theorem l2w_charge_le (c f : ℕ) : selectorBatchDispatchCharge c f ≤ f+29 := by
  unfold selectorBatchDispatchCharge; split_ifs <;> omega

/-- (per job, proved) `fuel ≤ coef(d)·ι^{121/10+ε}+(16·bits+52)·count+73`, from
`SelectorTileArena.runtimeBatchScatterFuel_logRate` with `inner' = a.inner^{d-1}` (`d ≥ 1`). -/
theorem l2w_job_fuel_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} {T : H2QTiles}
    (hD : L2WPlanGood x hp hn source plan hW D) (hR : L2WRealizes x hp hn source plan hW D T)
    (j : Fin D.length) :
    (((T.jobs j).fuel : ℕ) : ℝ) ≤ l2wFuelTerm D[j]+
      (((16*(T.jobs j).d.bits+52)*(T.jobs j).b.count+73 : ℕ) : ℝ) := by
  obtain ⟨-,hRows,hInner,hCols,hRank,hDepth,-,-⟩ := hR.2 j
  obtain ⟨hd,-⟩ := hD.2.2.1 j
  obtain ⟨t,ht,hr,hi,-,hRate,hL,hRt,hO⟩ := l2wAction_spec
  set J := T.jobs j
  set d := D[j].depth
  have hd1 : 1 ≤ d := by rw [hd]; unfold l2wDepth; exact le_max_left _ _
  have hι : 2 ≤ l2wAction.inner := by
    rw [hi]; exact le_trans (by norm_num) (Nat.le_self_pow (by omega) (2^10))
  have hLog : J.p.depth = (Nat.log J.p.inner (l2wAction.inner^(d-1))).succ := by
    rw [hInner,Nat.log_pow (by omega),hDepth]; omega
  have hW0 : (0 : ℝ) ≤ 121/10+l2wEps := by unfold l2wEps; positivity
  have h := SelectorTileArena.runtimeBatchScatterFuel_logRate J.p J.h J.F ((121/10 : ℝ)+l2wEps)
    J.d.bits J.b.count hLog (Nat.pow_pos (by omega))
    (by rw [hRows,hInner,hRank]; exact hL) (by rw [hInner,hCols,hRank]; exact hRt)
    (by rw [hRows,hCols,hRank]; exact hO) (by rw [hRank]; exact lt_of_lt_of_le (Nat.mul_pos (by rw [hr]; positivity) (by omega)) hL)
    hW0 (by rw [hRank,hInner]; exact hRate)
  have e1 : (J.p.inner : ℝ)^((121/10 : ℝ)+l2wEps)*((l2wAction.inner^(d-1) : ℕ) : ℝ)^((121/10 : ℝ)+l2wEps) =
      (((l2wAction.inner : ℕ) : ℝ)^d)^((121/10 : ℝ)+l2wEps) := by
    rw [hInner,← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    push_cast
    rw [← pow_succ']
    congr 1; omega
  have e2 : selectorBilinearMachineCoefficient J.p.rows J.p.inner J.p.cols J.p.rank J.p.depth+
      45*J.p.depth+232 = l2wFuelCoef d := by
    rw [hRows,hInner,hCols,hRank,hDepth]; rfl
  rw [e2,mul_assoc,e1] at h
  unfold SelectorTileScheduledJob.fuel
  exact h

/-- (dispatch, proved from the two math parts) `7+Σ charge ≤ Σ fuelTerm+154·(w_max+1)·entries+7`. -/
theorem l2w_dispatchFits (pairC W : ℕ) : L2WCostFits pairC W (fun T =>
    7+∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) := by
  obtain ⟨KF,NF,gF,hF⟩ := l2w_fuelSumFits pairC
  obtain ⟨KB,NB,gB,hB⟩ := l2w_bitsFits pairC W
  obtain ⟨K,N,g,hc⟩ := l2w_clock_lin 1 154 7 KF NF KB NB 0 0 gF gB (fun _ => 0)
  refine ⟨K,N,g,fun x _ hp hn source plan T _ hG hOut hL => le_trans ?_ (hc _)⟩
  set pars := foldedScratchOracleTask.pars x
  have hbits : ∀ j < T.total, (T.jobs j).d.bits ≤ T.w := hL.2.2.2.2.2.2.2.2.2.2.2
  have hw : T.w ≤ h2WMax W pars := hL.2.1
  rcases hOut with ⟨-,h0⟩ | ⟨hNZ,hW,D,hD,hR⟩
  · simp only [h0,Finset.range_zero,Finset.sum_empty]
    omega
  · have hTot := hR.1
    have hFS := hF x hp hn source plan hW D hG hD
    have hBS := hB x hp plan hG
    have hEnt := l2w_entries_le hD
    set S := ∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel
    have hjob : ∀ i : Fin D.length,
        ((selectorBatchDispatchCharge (T.jobs i).b.count (T.jobs i).fuel : ℕ) : ℝ) ≤
          l2wFuelTerm D[i]+(((16*T.w+154)*(D[i].rows.length*D[i].cols.length) : ℕ) : ℝ) := by
      intro i
      obtain ⟨-,-,-,-,-,-,hCount,-⟩ := hR.2 i
      obtain ⟨-,hr0,-,hc0,-⟩ := hD.2.2.1 i
      have hpos : 1 ≤ D[i].rows.length*D[i].cols.length := Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (by omega) (by omega))
      have hb := hbits i (by rw [hTot]; exact i.2)
      have h1 := l2w_job_fuel_le hD hR i
      have h2 : (16*(T.jobs i).d.bits+52)*(T.jobs i).b.count+73+29 ≤
          (16*T.w+154)*(D[i].rows.length*D[i].cols.length) := by
        rw [hCount]
        have := Nat.mul_le_mul_right (D[i].rows.length*D[i].cols.length)
          (show 16*(T.jobs i).d.bits+52 ≤ 16*T.w+52 by omega)
        nlinarith
      have h3 := l2w_charge_le (T.jobs i).b.count (T.jobs i).fuel
      have h3' : ((selectorBatchDispatchCharge (T.jobs i).b.count (T.jobs i).fuel : ℕ) : ℝ) ≤
          (((T.jobs i).fuel : ℕ) : ℝ)+29 := by exact_mod_cast h3
      have h2' : ((((16*(T.jobs i).d.bits+52)*(T.jobs i).b.count+73 : ℕ)) : ℝ)+29 ≤
          (((16*T.w+154)*(D[i].rows.length*D[i].cols.length) : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    have hSum : (S : ℝ) ≤ (D.map l2wFuelTerm).sum+(((16*T.w+154)*l2wEntries D : ℕ) : ℝ) := by
      have eS : S = ∑ i : Fin D.length,
          selectorBatchDispatchCharge (T.jobs i).b.count (T.jobs i).fuel := by
        simp only [S]; rw [hTot,Finset.sum_range]
      rw [eS,Nat.cast_sum,← Fin.sum_univ_fun_getElem D l2wFuelTerm,l2wEntries,
        ← Fin.sum_univ_fun_getElem D (fun J => J.rows.length*J.cols.length),Finset.mul_sum,
        Nat.cast_sum,← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hjob i
    have hE2 : (16*T.w+154)*l2wEntries D ≤ 154*h2Clock KB NB gB pars := by
      calc (16*T.w+154)*l2wEntries D ≤ 154*((h2WMax W pars+1)*(outer x hp*l2Packed x hp plan)) := by
            have := Nat.mul_le_mul (show 16*T.w+154 ≤ 154*(h2WMax W pars+1) by omega) hEnt
            linarith
        _ ≤ _ := Nat.mul_le_mul_left _ hBS
    have hReal : ((7+S : ℕ) : ℝ) ≤ ((1*h2Clock KF NF gF pars+154*h2Clock KB NB gB pars+
        h2Clock 0 0 (fun _ => 0) pars+7 : ℕ) : ℝ) := by
      have hE2' : (((16*T.w+154)*l2wEntries D : ℕ) : ℝ) ≤ ((154*h2Clock KB NB gB pars : ℕ) : ℝ) := by
        exact_mod_cast hE2
      push_cast at hE2' hSum ⊢
      have : (0 : ℝ) ≤ (h2Clock 0 0 (fun _ => 0) pars : ℝ) := Nat.cast_nonneg _
      linarith
    exact_mod_cast hReal

/-! ## Region cells: the arena is charged to the core fuel -/

/-- The arena constant of the low action: `endAddress+1-start ≤ K·(d+1)·rank^d`. -/
def l2wArenaK : ℕ := 1000*(l2wAction.rank+1)^2

/-- (per job, proved) The region cells of a job: the arena is at most `K·fuelTerm`
(`l2wa_span_le`, `rank ≤ ι^{121/10+ε}`, `d+1 ≤ coef(d)`), and `bits ≤ w`. -/
theorem l2w_job_cells_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} {T : H2QTiles}
    (hD : L2WPlanGood x hp hn source plan hW D) (hR : L2WRealizes x hp hn source plan hW D T)
    (j : Fin D.length) (hb : (T.jobs j).d.bits ≤ T.w) :
    ((l2wJobCells (T.jobs j) : ℕ) : ℝ) ≤ (l2wArenaK : ℝ)*l2wFuelTerm D[j]+
      (((T.w+44)*(D[j].rows.length*D[j].cols.length) : ℕ) : ℝ) := by
  obtain ⟨-,hRows,hInner,hCols,hRank,hDepth,hCount,-⟩ := hR.2 j
  obtain ⟨-,hr0,-,hc0,-⟩ := hD.2.2.1 j
  obtain ⟨t,ht,hr,hi,-,hRate,hL,hRt,hO⟩ := l2wAction_spec
  set J := T.jobs j
  set d := D[j].depth
  set e := D[j].rows.length*D[j].cols.length
  have hpos : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hm : 1 ≤ l2wAction.rank := le_trans (Nat.mul_pos (by rw [hr]; positivity)
    (by rw [hi]; positivity)) hL
  have hSpan := l2wa_span_le J.p
    (by simp only [SelectorTileArena.leftWidth]; rw [hRows,hInner,hRank]; exact hL)
    (by simp only [SelectorTileArena.rightWidth]; rw [hInner,hCols,hRank]; exact hRt)
    (by simp only [SelectorTileArena.outWidth]; rw [hRows,hCols,hRank]; exact hO)
    (by rw [hRank]; exact hm)
  rw [hRank,hDepth] at hSpan
  -- the arena in reals
  have hι0 : (0 : ℝ) ≤ ((l2wAction.inner : ℕ) : ℝ) := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ 121/10+l2wEps := by unfold l2wEps; positivity
  have hPow : ((l2wAction.rank^d : ℕ) : ℝ) ≤ (((l2wAction.inner : ℕ) : ℝ)^d)^((121/10 : ℝ)+l2wEps) := by
    push_cast
    calc (l2wAction.rank : ℝ)^d ≤ ((((l2wAction.inner : ℕ) : ℝ))^((121/10 : ℝ)+l2wEps))^d :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hRate d
      _ = (((l2wAction.inner : ℕ) : ℝ)^d)^((121/10 : ℝ)+l2wEps) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast (((l2wAction.inner : ℕ) : ℝ)) d,
            ← Real.rpow_mul hι0, ← Real.rpow_mul hι0, mul_comm]
  have hCoef : ((d+1 : ℕ) : ℝ) ≤ (l2wFuelCoef d : ℝ) := by
    unfold l2wFuelCoef; exact_mod_cast (by omega : d+1 ≤ _)
  have hArena : (((J.p.endAddress+1-J.p.start : ℕ)) : ℝ) ≤ (l2wArenaK : ℝ)*l2wFuelTerm D[j] := by
    have h1 : (((J.p.endAddress+1-J.p.start : ℕ)) : ℝ) ≤
        ((l2wArenaK*((d+1)*l2wAction.rank^d) : ℕ) : ℝ) := by
      unfold l2wArenaK; exact_mod_cast hSpan
    have h2 : (((d+1)*l2wAction.rank^d : ℕ) : ℝ) ≤ l2wFuelTerm D[j] := by
      unfold l2wFuelTerm
      rw [Nat.cast_mul]
      exact mul_le_mul hCoef hPow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [Nat.cast_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hRest : J.d.bits+5*J.b.count+39 ≤ (T.w+44)*e := by
    rw [hCount]
    have h1 : T.w ≤ T.w*e := Nat.le_mul_of_pos_right _ hpos
    have h2 : (T.w+44)*e = T.w*e+44*e := by ring
    omega
  have hRest' : ((J.d.bits+5*J.b.count+39 : ℕ) : ℝ) ≤ (((T.w+44)*e : ℕ) : ℝ) := by
    exact_mod_cast hRest
  unfold l2wJobCells
  rw [show J.p.endAddress+1-J.p.start+J.d.bits+5*J.b.count+39 =
    (J.p.endAddress+1-J.p.start)+(J.d.bits+5*J.b.count+39) by ring]
  push_cast [Nat.cast_add] at hArena hRest' ⊢
  linarith

/-- (sum, proved) The region cells of a realized plan. -/
theorem l2w_cellsSum_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} {T : H2QTiles}
    (hD : L2WPlanGood x hp hn source plan hW D) (hR : L2WRealizes x hp hn source plan hW D T)
    (hb : ∀ j < T.total, (T.jobs j).d.bits ≤ T.w) :
    ((l2wRegion T : ℕ) : ℝ) ≤ (l2wArenaK : ℝ)*(D.map l2wFuelTerm).sum+
      (((T.w+44)*l2wEntries D : ℕ) : ℝ) := by
  have hTot := hR.1
  unfold l2wRegion
  rw [hTot,Finset.sum_range,Nat.cast_sum,← Fin.sum_univ_fun_getElem D l2wFuelTerm,Finset.mul_sum,
    l2wEntries,← Fin.sum_univ_fun_getElem D (fun J => J.rows.length*J.cols.length),Finset.mul_sum,
    Nat.cast_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => l2w_job_cells_le hD hR i (hb i (by rw [hTot]; exact i.2))

/-- Per job: the dense work besides the region. -/
theorem l2w_job_dense_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} {T : H2QTiles}
    (hD : L2WPlanGood x hp hn source plan hW D) (hR : L2WRealizes x hp hn source plan hW D T)
    (j : Fin D.length) :
    ((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth+
      ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth+2*(T.jobs j).b.count+20 ≤
      l2wPanelWork D[j]+22*(D[j].rows.length*D[j].cols.length) := by
  obtain ⟨-,hRows,hInner,hCols,hRank,hDepth,hCount,-⟩ := hR.2 j
  obtain ⟨-,hr0,-,hc0,-⟩ := hD.2.2.1 j
  have hpos : 1 ≤ D[j].rows.length*D[j].cols.length := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  unfold l2wPanelWork
  rw [hRows,hInner,hCols,hDepth,hCount]
  omega

/-- The entries term: `(w+66)·entries ≤ 66·(h2WMax+1)·outer·l2Packed`. -/
theorem l2w_wEntries_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} (hD : L2WPlanGood x hp hn source plan hW D)
    {w W : ℕ} (hw : w ≤ h2WMax W (foldedScratchOracleTask.pars x)) :
    (w+66)*l2wEntries D ≤
      66*((h2WMax W (foldedScratchOracleTask.pars x)+1)*(outer x hp*l2Packed x hp plan)) := by
  have hEnt := l2w_entries_le hD
  have := Nat.mul_le_mul (show w+66 ≤ 66*(h2WMax W (foldedScratchOracleTask.pars x)+1) by omega) hEnt
  linarith

/-- (dense, proved from the panel, fuel and bits parts)
`h2QDenseTime ≤ K·Σ fuelTerm+Σ panelWork+66·(w_max+1)·entries+1`. -/
theorem l2w_denseFits (pairC W : ℕ) : L2WCostFits pairC W h2QDenseTime := by
  obtain ⟨KP,NP,gP,hP⟩ := frontierL2W_panelFits_of_parts pairC
  obtain ⟨KF,NF,gF,hF⟩ := l2w_fuelSumFits pairC
  obtain ⟨KB,NB,gB,hB⟩ := l2w_bitsFits pairC W
  obtain ⟨K,N,g,hc⟩ := l2w_clock_lin l2wArenaK 66 1 KF NF KB NB KP NP gF gB gP
  refine ⟨K,N,g,fun x _ hp hn source plan T _ hG hOut hL => le_trans ?_ (hc _)⟩
  set pars := foldedScratchOracleTask.pars x
  have hReg : T.hi-T.lo ≤ l2wRegion T := hL.2.2.2.2.2.2.2.2.2.2.1
  have hbits : ∀ j < T.total, (T.jobs j).d.bits ≤ T.w := hL.2.2.2.2.2.2.2.2.2.2.2
  have hw : T.w ≤ h2WMax W pars := hL.2.1
  rcases hOut with ⟨-,h0⟩ | ⟨hNZ,hW,D,hD,hR⟩
  · unfold h2QDenseTime
    unfold l2wRegion at hReg
    rw [h0] at hReg ⊢
    simp only [Finset.range_zero,Finset.sum_empty] at hReg ⊢
    omega
  · have hTot := hR.1
    have hPan : (D.map l2wPanelWork).sum ≤ h2Clock KP NP gP pars := hP x hp hn source plan hW D hG hD
    have hFS : (D.map l2wFuelTerm).sum ≤ (h2Clock KF NF gF pars : ℝ) := hF x hp hn source plan hW D hG hD
    have hBS : (h2WMax W pars+1)*(outer x hp*l2Packed x hp plan) ≤ h2Clock KB NB gB pars :=
      hB x hp plan hG
    have hCells := l2w_cellsSum_le hD hR hbits
    have hWE : (T.w+66)*l2wEntries D ≤ 66*((h2WMax W pars+1)*(outer x hp*l2Packed x hp plan)) :=
      l2w_wEntries_le hD hw
    have hrest : h2QDenseTime T ≤ l2wRegion T+1+((D.map l2wPanelWork).sum+22*l2wEntries D) := by
      unfold h2QDenseTime
      dsimp only
      rw [hTot,Finset.sum_range]
      have h1 : ∑ i : Fin D.length, (((T.jobs i).p.rows*(T.jobs i).p.inner)^(T.jobs i).p.depth+
          ((T.jobs i).p.inner*(T.jobs i).p.cols)^(T.jobs i).p.depth+2*(T.jobs i).b.count+20) ≤
          ∑ i : Fin D.length, (l2wPanelWork D[i]+22*(D[i].rows.length*D[i].cols.length)) :=
        Finset.sum_le_sum fun i _ => l2w_job_dense_le hD hR i
      have e1 : ∑ i : Fin D.length, (l2wPanelWork D[i]+22*(D[i].rows.length*D[i].cols.length)) =
          (D.map l2wPanelWork).sum+22*l2wEntries D := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,l2wEntries]
        congr 1
        · exact Fin.sum_univ_fun_getElem D l2wPanelWork
        · congr 1; exact Fin.sum_univ_fun_getElem D (fun J => J.rows.length*J.cols.length)
      omega
    have hReal : (h2QDenseTime T : ℝ) ≤ ((l2wArenaK*h2Clock KF NF gF pars+
        66*h2Clock KB NB gB pars+h2Clock KP NP gP pars+1 : ℕ) : ℝ) := by
      have a1 : (h2QDenseTime T : ℝ) ≤ (l2wRegion T : ℝ)+1+((D.map l2wPanelWork).sum : ℝ)+
          ((22*l2wEntries D : ℕ) : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hrest; push_cast at this ⊢; linarith
      have a2 : ((D.map l2wPanelWork).sum : ℝ) ≤ (h2Clock KP NP gP pars : ℝ) := by exact_mod_cast hPan
      have a3 : (((T.w+44)*l2wEntries D : ℕ) : ℝ)+((22*l2wEntries D : ℕ) : ℝ) ≤
          ((66*h2Clock KB NB gB pars : ℕ) : ℝ) := by
        have : (T.w+44)*l2wEntries D+22*l2wEntries D ≤ 66*h2Clock KB NB gB pars := by
          have h1 := Nat.mul_le_mul_left 66 hBS
          have h2 : (T.w+44)*l2wEntries D+22*l2wEntries D = (T.w+66)*l2wEntries D := by ring
          omega
        exact_mod_cast this
      have a4 : (l2wArenaK : ℝ)*(D.map l2wFuelTerm).sum ≤
          (l2wArenaK : ℝ)*(h2Clock KF NF gF pars : ℝ) :=
        mul_le_mul_of_nonneg_left hFS (Nat.cast_nonneg _)
      push_cast at hCells a1 a2 a3 ⊢
      linarith
    exact_mod_cast hReal

/-- Per job of a realized plan: the descriptor time. -/
theorem l2w_job_tile_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))} {T : H2QTiles}
    (hD : L2WPlanGood x hp hn source plan hW D) (hR : L2WRealizes x hp hn source plan hW D T)
    (j : Fin D.length) :
    h2QJobDescTime (T.jobs j) ≤ 106*l2wPanelWork D[j]+l2wTileC*(D[j].rows.length*D[j].cols.length) := by
  obtain ⟨-,hRows,hInner,hCols,hRank,hDepth,hCount,-⟩ := hR.2 j
  obtain ⟨-,hr0,-,hc0,-⟩ := hD.2.2.1 j
  have hpos : 1 ≤ D[j].rows.length*D[j].cols.length := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  have hLen : ((T.jobs j).p.coefficientWords (T.jobs j).F).length = l2wCoefLen := by
    simp only [SelectorTileArena.coefficientWords,List.length_append,selectorArenaCoeffWords_length,
      SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,SelectorTileArena.outWidth,l2wCoefLen,
      hRows,hInner,hCols,hRank]
  have hd : D[j].depth ≤ (l2wAction.rows*l2wAction.inner)^D[j].depth := by
    obtain ⟨t,ht,hr,hi,-⟩ := l2wAction_spec
    have : 1 < l2wAction.rows*l2wAction.inner := by
      have h1 : 2 ≤ l2wAction.rows := by
        rw [hr]; exact le_trans (by norm_num) (Nat.le_self_pow (by omega) (2^11))
      have h2 : 1 ≤ l2wAction.inner := by rw [hi]; exact Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    exact (Nat.lt_pow_self this).le
  have hd2 : D[j].depth ≤ l2wPanelWork D[j] :=
    le_trans hd (le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _))
  unfold l2wPanelWork h2QJobDescTime selectorArenaShapeTime l2wTileC at *
  rw [hLen,hDepth]
  have h1 := Nat.le_mul_of_pos_right
    (1380+10*l2wCoefLen+selectorArenaMetadataTime+selectorJobDispatchRowTime) hpos
  nlinarith

/-- (tile, proved from the panel, fuel and bits parts)
`h2QTileTime ≤ K·Σ fuelTerm+106·Σ panelWork+c·entries+w+2`. -/
theorem l2w_tileFits (pairC W : ℕ) : L2WCostFits pairC W h2QTileTime := by
  obtain ⟨KP,NP,gP,hP⟩ := frontierL2W_panelFits_of_parts pairC
  obtain ⟨KF,NF,gF,hF⟩ := l2w_fuelSumFits pairC
  obtain ⟨KB,NB,gB,hB⟩ := l2w_bitsFits pairC W
  obtain ⟨KE,NE,gE,hE⟩ := l2w_entriesFits pairC
  obtain ⟨K₁,N₁,g₁,hc₁⟩ := l2w_clock_lin l2wArenaK 66 2 KF NF KB NB (2*W) 1 gF gB (h2WMax W)
  obtain ⟨K,N,g,hc⟩ := l2w_clock_lin 106 l2wTileC 0 KP NP KE NE K₁ N₁ gP gE g₁
  refine ⟨K,N,g,fun x _ hp hn source plan T _ hG hOut hL => le_trans ?_ (hc _)⟩
  set pars := foldedScratchOracleTask.pars x
  have hReg : T.hi-T.lo ≤ l2wRegion T := hL.2.2.2.2.2.2.2.2.2.2.1
  have hbits : ∀ j < T.total, (T.jobs j).d.bits ≤ T.w := hL.2.2.2.2.2.2.2.2.2.2.2
  have hw : T.w ≤ h2WMax W pars := hL.2.1
  have hwC : T.w ≤ h2Clock (2*W) 1 (h2WMax W) pars := hw.trans (l2w_wMax_clock W pars)
  have hc1 := hc₁ pars
  rcases hOut with ⟨-,h0⟩ | ⟨hNZ,hW,D,hD,hR⟩
  · unfold h2QTileTime
    unfold l2wRegion at hReg
    rw [h0] at hReg ⊢
    simp only [Finset.range_zero,Finset.sum_empty] at hReg ⊢
    omega
  · have hTot := hR.1
    have hPan : (D.map l2wPanelWork).sum ≤ h2Clock KP NP gP pars := hP x hp hn source plan hW D hG hD
    have hFS : (D.map l2wFuelTerm).sum ≤ (h2Clock KF NF gF pars : ℝ) := hF x hp hn source plan hW D hG hD
    have hBS : (h2WMax W pars+1)*(outer x hp*l2Packed x hp plan) ≤ h2Clock KB NB gB pars :=
      hB x hp plan hG
    have hEnt : l2wEntries D ≤ h2Clock KE NE gE pars := (l2w_entries_le hD).trans (hE x hp plan hG)
    have hCells := l2w_cellsSum_le hD hR hbits
    have hWE : (T.w+66)*l2wEntries D ≤ 66*((h2WMax W pars+1)*(outer x hp*l2Packed x hp plan)) :=
      l2w_wEntries_le hD hw
    have hrest : h2QTileTime T ≤ l2wRegion T+2+T.w+
        (106*(D.map l2wPanelWork).sum+l2wTileC*l2wEntries D) := by
      unfold h2QTileTime
      rw [hTot,Finset.sum_range]
      have h1 : ∑ i : Fin D.length, h2QJobDescTime (T.jobs i) ≤
          ∑ i : Fin D.length, (106*l2wPanelWork D[i]+l2wTileC*(D[i].rows.length*D[i].cols.length)) :=
        Finset.sum_le_sum fun i _ => l2w_job_tile_le hD hR i
      have e1 : ∑ i : Fin D.length, (106*l2wPanelWork D[i]+l2wTileC*(D[i].rows.length*
          D[i].cols.length)) = 106*(D.map l2wPanelWork).sum+l2wTileC*l2wEntries D := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,l2wEntries]
        congr 1
        · congr 1; exact Fin.sum_univ_fun_getElem D l2wPanelWork
        · congr 1; exact Fin.sum_univ_fun_getElem D (fun J => J.rows.length*J.cols.length)
      omega
    have hReal : (h2QTileTime T : ℝ) ≤ ((l2wArenaK*h2Clock KF NF gF pars+66*h2Clock KB NB gB pars+
        h2Clock (2*W) 1 (h2WMax W) pars+2+(106*h2Clock KP NP gP pars+l2wTileC*h2Clock KE NE gE pars)
        : ℕ) : ℝ) := by
      have a1 : (h2QTileTime T : ℝ) ≤ (l2wRegion T : ℝ)+2+(T.w : ℝ)+
          ((106*(D.map l2wPanelWork).sum+l2wTileC*l2wEntries D : ℕ) : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hrest; push_cast at this ⊢; linarith
      have a2 : 106*(D.map l2wPanelWork).sum+l2wTileC*l2wEntries D ≤
          106*h2Clock KP NP gP pars+l2wTileC*h2Clock KE NE gE pars := by gcongr
      have a2' : ((106*(D.map l2wPanelWork).sum+l2wTileC*l2wEntries D : ℕ) : ℝ) ≤
          ((106*h2Clock KP NP gP pars+l2wTileC*h2Clock KE NE gE pars : ℕ) : ℝ) := by exact_mod_cast a2
      have a3 : (((T.w+44)*l2wEntries D : ℕ) : ℝ) ≤ ((66*h2Clock KB NB gB pars : ℕ) : ℝ) := by
        have : (T.w+44)*l2wEntries D ≤ 66*h2Clock KB NB gB pars := by
          have h1 := Nat.mul_le_mul_left 66 hBS
          have h2 : (T.w+44)*l2wEntries D ≤ (T.w+66)*l2wEntries D := Nat.mul_le_mul_right _ (by omega)
          omega
        exact_mod_cast this
      have a4 : (l2wArenaK : ℝ)*(D.map l2wFuelTerm).sum ≤
          (l2wArenaK : ℝ)*(h2Clock KF NF gF pars : ℝ) :=
        mul_le_mul_of_nonneg_left hFS (Nat.cast_nonneg _)
      have a5 : (T.w : ℝ) ≤ (h2Clock (2*W) 1 (h2WMax W) pars : ℝ) := by exact_mod_cast hwC
      push_cast at hCells a1 a2' a3 ⊢
      linarith
    have hNat : h2QTileTime T ≤ l2wArenaK*h2Clock KF NF gF pars+66*h2Clock KB NB gB pars+
        h2Clock (2*W) 1 (h2WMax W) pars+2+(106*h2Clock KP NP gP pars+l2wTileC*h2Clock KE NE gE pars) := by
      exact_mod_cast hReal
    calc h2QTileTime T ≤ _ := hNat
      _ ≤ h2Clock K₁ N₁ g₁ pars+(106*h2Clock KP NP gP pars+l2wTileC*h2Clock KE NE gE pars) := by
          have := hc1; omega
      _ = 106*h2Clock KP NP gP pars+l2wTileC*h2Clock KE NE gE pars+h2Clock K₁ N₁ g₁ pars+0 := by ring

/-- Merge clocks: every one of four clocks is below their sum clock. -/
theorem l2w_clock_merge (K₁ N₁ K₂ N₂ : ℕ) (g₁ g₂ : List ℕ → ℕ) :
    ∀ pars, h2Clock K₁ N₁ g₁ pars ≤
        h2Clock (K₁+K₂) (max N₁ N₂) (fun p => h2Clock K₁ N₁ g₁ p+h2Clock K₂ N₂ g₂ p) pars ∧
      h2Clock K₂ N₂ g₂ pars ≤
        h2Clock (K₁+K₂) (max N₁ N₂) (fun p => h2Clock K₁ N₁ g₁ p+h2Clock K₂ N₂ g₂ p) pars :=
  fun _ => ⟨h2Clock_mono (Nat.le_add_right _ _) (le_max_left _ _) (Nat.le_add_right _ _),
    h2Clock_mono (Nat.le_add_left _ _) (le_max_right _ _) (Nat.le_add_left _ _)⟩

/-- (composition, proved) `frontierL2W_cost` from the four parts. -/
theorem frontierL2W_cost_of_parts : type_of% @frontierL2W_cost := by
  intro pairC W
  obtain ⟨K₁,N₁,g₁,h₁⟩ := l2w_dispatchFits pairC W
  obtain ⟨K₂,N₂,g₂,h₂⟩ := l2w_tileFits pairC W
  obtain ⟨K₃,N₃,g₃,h₃⟩ := l2w_widthFits pairC W
  obtain ⟨K₄,N₄,g₄,h₄⟩ := l2w_denseFits pairC W
  let Ka := K₁+K₂
  let Na := max N₁ N₂
  let ga := fun p => h2Clock K₁ N₁ g₁ p+h2Clock K₂ N₂ g₂ p
  let Kb := K₃+K₄
  let Nb := max N₃ N₄
  let gb := fun p => h2Clock K₃ N₃ g₃ p+h2Clock K₄ N₄ g₄ p
  refine ⟨Ka+Kb,max Na Nb,fun p => h2Clock Ka Na ga p+h2Clock Kb Nb gb p,?_⟩
  intro x _ hp hn source plan T hP hG hOut hL
  set pars := foldedScratchOracleTask.pars x
  have hA := l2w_clock_merge K₁ N₁ K₂ N₂ g₁ g₂ pars
  have hB := l2w_clock_merge K₃ N₃ K₄ N₄ g₃ g₄ pars
  have hAB := l2w_clock_merge Ka Na Kb Nb ga gb pars
  exact ⟨(h₁ x hp hn source plan T hP hG hOut hL).trans (hA.1.trans hAB.1),
    (h₂ x hp hn source plan T hP hG hOut hL).trans (hA.2.trans hAB.1),
    (h₃ x hp hn source plan T hP hG hOut hL).trans (hB.1.trans hAB.2),
    (h₄ x hp hn source plan T hP hG hOut hL).trans (hB.2.trans hAB.2)⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2w_reads_lower
#print axioms APSPResearch.Frontier.l2w_widthFits
#print axioms APSPResearch.Frontier.frontierL2W_cost_of_parts
#print axioms APSPResearch.Frontier.l2w_denseFits
#print axioms APSPResearch.Frontier.l2w_tileFits
#print axioms APSPResearch.Frontier.l2w_job_fuel_le
#print axioms APSPResearch.Frontier.l2w_n_le_env
#print axioms APSPResearch.Frontier.l2w_job_cells_le
#print axioms APSPResearch.Frontier.l2w_cellsSum_le

end

/-! ### merged from `FrontierL2_Build_WMathCells` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 writer, math part `cells`: the polynomial space bound `frontierL2W_cells`

Only `L2WLay` is used: every arena fits below `2^(w-1)` (`Fits.top`), every batch count is below
`2^(w-1)`, the descriptor table gives `T.total < 2^(w-1)`, and `T.w ≤ W·(log₂ n+2)`. -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

/-- The arena pieces counted by `l2wJobCells` lie below the end address. -/
theorem l2wm_arena_parts_le (p : SelectorTileArena)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank) :
    (p.rows*p.inner)^p.depth+(p.inner*p.cols)^p.depth+(p.coefficientWords F).length ≤
      p.endAddress := by
  have hc := p.coefficientWords_end F
  have h1 : p.leftCoef ≤ p.leftCoef := le_rfl
  simp only [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
    SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
    SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
    SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
    SelectorTileMetadataLayout.limit,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth] at hc ⊢
  omega

theorem l2wm_jobCells_le {w : ℕ} (J : SelectorTileScheduledJob w) :
    l2wJobCells J ≤ 202*2^w := by
  have htop := J.h.top
  have hcount := J.batchCount_le_word
  have hparts := l2wm_arena_parts_le J.p J.F
  have hw : 1 ≤ w := le_trans (by norm_num) J.h.width
  have h2 : (2 : ℕ)^w = 2*2^(w-1) := by
    rw [← pow_succ']; congr 1; omega
  have htop' : J.p.endAddress < 2^(w-1) := by exact_mod_cast htop
  have hcount' : J.b.count ≤ 2^(w-1) := by exact_mod_cast hcount
  have hbits' : J.d.bits ≤ 2^(w-1) := by exact_mod_cast J.d.bitsFit
  have hpos : 1 ≤ 2^(w-1) := Nat.one_le_two_pow
  unfold l2wJobCells
  omega

theorem l2wm_parN_le (pars : List ℕ) : parN pars+1 ≤ (pars.map (·+1)).prod := by
  cases pars with
  | nil => simp [parN]
  | cons n ps =>
    have : 0 < (ps.map (·+1)).prod := List.prod_pos (by simp)
    simp only [parN,List.getElem?_cons_zero,Option.getD_some,List.map_cons,List.prod_cons]
    exact Nat.le_mul_of_pos_right _ this

theorem l2wm_four_pow_le (W : ℕ) (pars : List ℕ) {w : ℕ} (hw : w ≤ h2WMax W pars) :
    4^w ≤ 2^(4*W)*(parN pars+1)^(2*W) := by
  have hL : 2^(Nat.log 2 (parN pars)) ≤ parN pars+1 := by
    rcases Nat.eq_zero_or_pos (parN pars) with h|h
    · simp [h]
    · exact (Nat.pow_log_le_self 2 h.ne').trans (Nat.le_succ _)
  calc 4^w ≤ 4^(h2WMax W pars) := Nat.pow_le_pow_right (by norm_num) hw
    _ = 2^(4*W)*(2^(Nat.log 2 (parN pars)))^(2*W) := by
        unfold h2WMax
        rw [show (4 : ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1; ring
    _ ≤ 2^(4*W)*(parN pars+1)^(2*W) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _)

theorem frontierL2W_cells_done : type_of% @APSPResearch.Frontier.frontierL2W_cells := by
  intro pairC W
  refine ⟨4*W+10,2*W,polyBound (4*W+10) (2*W),fun _ => le_rfl,?_⟩
  intro x _ hp hn source plan T _ _ hL
  obtain ⟨h12,hWMax,-,-,-,-,-,-,-,hLayout,hRegion,-⟩ := hL
  set pars := foldedScratchOracleTask.pars x
  have h4 := l2wm_four_pow_le W pars hWMax
  have hpoly : 2^(4*W+10)*(parN pars+1)^(2*W) ≤ polyBound (4*W+10) (2*W) pars := by
    unfold polyBound
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (l2wm_parN_le pars) _)
  -- total < 2^(w-1)
  have hTop := hLayout.tableTop
  have hBase := hLayout.baseLower
  have hTot : T.total ≤ 2^T.w := by
    have : (T.total : ℤ) < (2 : ℤ)^(T.w-1) := by omega
    have : T.total < 2^(T.w-1) := by exact_mod_cast this
    exact this.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have hReg : l2wRegion T ≤ 202*4^T.w := by
    unfold l2wRegion
    calc ∑ j ∈ Finset.range T.total, l2wJobCells (T.jobs j)
        ≤ ∑ _j ∈ Finset.range T.total, 202*2^T.w := Finset.sum_le_sum fun j _ => l2wm_jobCells_le _
      _ = T.total*(202*2^T.w) := by simp
      _ ≤ 2^T.w*(202*2^T.w) := Nat.mul_le_mul_right _ hTot
      _ = 202*4^T.w := by rw [show (4 : ℕ) = 2*2 by norm_num, mul_pow]; ring
  have h2w : 2^T.w ≤ 4^T.w := Nat.pow_le_pow_left (by norm_num) _
  have hw4 : T.w ≤ 4^T.w := (Nat.lt_two_pow_self).le.trans h2w
  have h1 : 1 ≤ 4^T.w := Nat.one_le_pow _ _ (by norm_num)
  have hfin : 1024*4^T.w ≤ polyBound (4*W+10) (2*W) pars := by
    calc 1024*4^T.w ≤ 1024*(2^(4*W)*(parN pars+1)^(2*W)) := Nat.mul_le_mul_left _ h4
      _ = 2^(4*W+10)*(parN pars+1)^(2*W) := by
          rw [← mul_assoc, pow_add, mul_comm (2^(4*W)) (2^10)]; norm_num
      _ ≤ _ := hpoly
  constructor
  · unfold h2QTileCells
    have : 2^T.w*1 ≤ 2^T.w*2^T.w := Nat.mul_le_mul_left _ Nat.one_le_two_pow
    omega
  · omega

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2W_cells_done

end

/-! ### merged from `FrontierL2_Build_EmitPlace` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit place: the stage `frontierL2WE_place`

The body `l2wepBody` (FrontierL2_Build_EmitPlaceBody) from `L2WELabeled`, glued into an
`L2Stage`:
* the kept facts move along (`l2weKept_transport`), as every write is at or above `fr`;
* the allocation `[fr, top+8)` is `src` (`4|D|` words), the A table (`|D|`), the A panels
  (`Σ (rows·inner)^d`), the request and offset lists (`2·entries`) and the record;
* the time is `O(Σ panelWork+entries+log n)` and fits a clock via `hPanel`,
  `l2w_entriesFits_done` and `l2w_wMax_clock`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Transport of the kept facts -/

theorem l2wePanelsAt_transport {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {D : List (L2WJob (mid x hp) (outer x hp))}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {bt top : ℕ}
    (h : L2WPanelsAt x hp hn source plan D mem live bt top) (hSame : ∀ z < top, mem' z = mem z)
    (hLive : live ⊆ live') : L2WPanelsAt x hp hn source plan D mem' live' bt top := by
  rcases h with h0|⟨inst,hW,hG,hb,hsp,hJ⟩
  · exact Or.inl h0
  · refine Or.inr ⟨inst,hW,hG,hb,fun i h1 h2 => hLive (hsp i h1 h2),fun j => ?_⟩
    obtain ⟨b,hb1,hb2,hb3,hb4⟩ := hJ j
    have hj := j.isLt
    refine ⟨b,by rw [hSame _ (by omega)]; exact hb1,hb2,fun i h1 h2 => hLive (hb3 i h1 h2),
      fun c w => ?_⟩
    have := h2QDenseIndex_lt' c w
    rw [hSame _ (by omega)]; exact hb4 c w

theorem l2weLabAt_transport {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {lt top : ℕ}
    (h : L2WELabAt x hp hn source mem live lt top) (hSame : ∀ z < top, mem' z = mem z)
    (hLive : live ⊆ live') : L2WELabAt x hp hn source mem' live' lt top := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun q hq side => ?_,h2,fun i a b => hLive (h3 i a b)⟩
  have hb : lt+2*q+(if side then 1 else 0) < top := by
    generalize x.n*x.n = N at hq h2
    split_ifs <;> omega
  rw [hSame _ hb]; exact h1 q hq side

theorem l2weKept_transport {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {lay : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {pr bt lt top : ℕ}
    (h : L2WEKept x hp hn source plan lay D mem live pr bt lt top)
    (hSame : ∀ z < top, mem' z = mem z) (hLive : live ⊆ live') :
    L2WEKept x hp hn source plan lay D mem' live' pr bt lt top :=
  ⟨h.1,h.2.1,l2wPlanAt_transport h.2.2.1 hSame hLive,l2wePanelsAt_transport h.2.2.2.1 hSame hLive,
    l2weLabAt_transport h.2.2.2.2 hSame hLive⟩

/-! ## Sums and bounds -/

theorem l2wep_sum_get {α : Type*} (D : List α) (g : α → ℕ) :
    ∑ j ∈ Finset.range D.length, (D[j]?.map g).getD 0 = (D.map g).sum := by
  induction D with
  | nil => simp
  | cons a D ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simp [ih,add_comm]

theorem l2wep_time_sum (f : ℕ → ℕ) (m : ℕ) :
    ∑ j ∈ Finset.range m, (1+l2wepTime (f j)+7) = 26*∑ j ∈ Finset.range m, f j+88*m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]; simp only [l2wepTime]; ring

theorem l2wep_alloc_time_le {M k : ℕ} (D : List (L2WJob M k)) :
    l2wbAllocTime l2weL (D.map L2WJob.depth) ≤ 103*((D.map l2wPanelWork).sum+1) := by
  have key : ((D.map L2WJob.depth).map fun t => 48+12*t+13*l2weL^t).sum ≤
      73*(D.map l2wPanelWork).sum := by
    induction D with
    | nil => simp
    | cons J D ih =>
      simp only [List.map_cons,List.sum_cons] at ih ⊢
      have h1 : J.depth < l2weL^J.depth := Nat.lt_pow_self (by have := l2weL_ge; omega)
      have h2 : l2weL^J.depth ≤ l2wPanelWork J := by unfold l2wPanelWork l2weL; omega
      omega
  unfold l2wbAllocTime
  omega

theorem l2wep_pow_le_work {M k : ℕ} (D : List (L2WJob M k)) :
    ((D.map L2WJob.depth).map (l2weL^·)).sum ≤ (D.map l2wPanelWork).sum := by
  induction D with
  | nil => simp
  | cons J D ih =>
    simp only [List.map_cons,List.sum_cons] at ih ⊢
    have h2 : l2weL^J.depth ≤ l2wPanelWork J := by unfold l2wPanelWork l2weL; omega
    omega

theorem l2wep_len_le_work {M k : ℕ} (D : List (L2WJob M k)) : D.length ≤ (D.map l2wPanelWork).sum := by
  induction D with
  | nil => simp
  | cons J D ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    have h1 : 1 ≤ l2weL^J.depth := Nat.one_le_pow _ _ (by have := l2weL_ge; omega)
    have h2 : l2weL^J.depth ≤ l2wPanelWork J := by unfold l2wPanelWork l2weL; omega
    omega

/-- The cells of the stage, for every good plan. -/
theorem l2wep_cells (pairC : ℕ) : ∃ s k : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))),
    PlanGood x hp plan pairC →
    ((outer x hp = 0 ∧ D = []) ∨ ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
      L2WPlanGood x hp hn source plan hW D) →
    5*D.length+((D.map L2WJob.depth).map (l2weL^·)).sum+2*l2wEntries D+8 ≤
      polyBound s k (foldedScratchOracleTask.pars x) := by
  obtain ⟨s,k,hS⟩ := l2wb_sizePoly_done pairC
  refine ⟨2*s+8,2*k,fun x _ hp hn source plan D hG hOut => ?_⟩
  have hP8 := h2Q_polyBound_ge (2*s+8) (2*k) (foldedScratchOracleTask.pars x)
  rcases hOut with ⟨-,rfl⟩|⟨inst,hW,hGood⟩
  · simp [l2wEntries]; omega
  obtain ⟨hA,hQ⟩ := hS x hp plan hG
  set pars := foldedScratchOracleTask.pars x
  have hE := l2w_entries_le_done hGood
  have hC := l2w_panel_crude_done hGood
  have hL := l2wep_len_le_work D
  have hSz := l2wep_pow_le_work D
  generalize hEd : l2wEntries D = E at hE hC
  generalize hWd : (D.map l2wPanelWork).sum = Wk at hC hL hSz
  generalize hAd : polyBound s k pars = A at hA hQ
  generalize hQd : (l2wAction.rows*l2wAction.inner*l2wAction.cols)^(l2Win x hp+1) = Q at hQ hC
  have hEA : E ≤ A := hE.trans hA
  have hMul := l2wb_polyBound_mul s k pars
  rw [hAd] at hMul
  have m1 : E*(2*Q+2*E) ≤ A*(2*A+2*A) := Nat.mul_le_mul hEA (by omega)
  have hA1 := h2Q_polyBound_pos s k pars
  rw [hAd] at hA1
  have hAA : A ≤ A*A := Nat.le_mul_of_pos_right _ hA1
  have h4 : A*(2*A+2*A) = 4*(A*A) := by ring
  have e : polyBound (2*s+8) (2*k) pars = 256*polyBound (2*s) (2*k) pars := by
    unfold polyBound; rw [pow_add]; ring
  rw [e,← hMul]
  omega

/-! ## Facts of the layout -/

def l2wepNr {M k : ℕ} (D : List (L2WJob M k)) (j : ℕ) : ℕ := (D[j]?.map fun J => J.rows.length).getD 0
def l2wepNc {M k : ℕ} (D : List (L2WJob M k)) (j : ℕ) : ℕ := (D[j]?.map fun J => J.cols.length).getD 0

theorem l2wepNr_eq {M k : ℕ} (D : List (L2WJob M k)) (j : ℕ) (h : j < D.length) :
    l2wepNr D j = D[j].rows.length := by simp [l2wepNr,List.getElem?_eq_getElem h]

theorem l2wepNc_eq {M k : ℕ} (D : List (L2WJob M k)) (j : ℕ) (h : j < D.length) :
    l2wepNc D j = D[j].cols.length := by simp [l2wepNc,List.getElem?_eq_getElem h]

theorem l2wep_entries {M k : ℕ} (D : List (L2WJob M k)) :
    ∑ j ∈ Finset.range D.length, l2wepNr D j*l2wepNc D j = l2wEntries D := by
  rw [l2wEntries,← l2wep_sum_get]
  refine Finset.sum_congr rfl fun j hj => ?_
  cases h : D[j]? <;> simp [l2wepNr,l2wepNc,h]

theorem l2wep_top_eq (fr bt tab : ℕ) (ds : List ℕ) (nr nc bP : ℕ → ℕ) :
    (l2wepCfg fr bt tab ds nr nc bP).cur ds.length =
      fr+5*ds.length+(ds.map (l2weL^·)).sum+2*∑ j ∈ Finset.range ds.length, nr j*nc j := by
  have hE : (l2wepCfg fr bt tab ds nr nc bP).E = fr+4*ds.length+ds.length+(ds.map (l2weL^·)).sum := by
    show l2wbAPtr l2weL ds (fr+4*ds.length) ds.length = _
    unfold l2wbAPtr; rw [List.take_length]
  unfold L2wepCfg.cur
  rw [hE]
  simp only [L2wepCfg.cnt]
  show _+2*∑ i ∈ Finset.range ds.length, nr i*nc i = _
  ring

theorem l2wep_memP_row (c : L2wepCfg) (μ : ℕ → ℤ) {t j i : ℕ} (ht : c.t = t) (hj : j < c.t)
    (hi : i < 4) : c.memP μ t (c.fr+4*j+i) = ((c.row j).getD i 0 : ℤ) := by
  subst ht
  unfold L2wepCfg.memP
  rw [if_pos (by omega),show (c.fr+4*j+i-c.fr)/4 = j by omega,show (c.fr+4*j+i-c.fr)%4 = i by omega]

theorem l2wep_memP_mid (c : L2wepCfg) (μ : ℕ → ℤ) {t z : ℕ} (ht : c.t = t)
    (h1 : c.fr+4*c.t ≤ z ∨ z < c.fr) (h2 : z < c.E) : c.memP μ t z = μ z := by
  subst ht
  unfold L2wepCfg.memP
  rw [if_neg (by omega),if_neg (by omega)]

theorem l2wep_span {L : Set ℤ} {a : ℕ} {len : ℤ}
    (h : ∀ z : ℕ, a ≤ z → (z : ℤ) < a+len → (z : ℤ) ∈ L) : oracleLightDenseSpan L a len := by
  intro i h0 h1
  have := h (a+i.toNat) (by omega) (by omega)
  rwa [show ((a+i.toNat : ℕ) : ℤ) = (a : ℤ)+i by omega] at this

theorem l2wep_span_pt {L : Set ℤ} {a : ℕ} {len : ℤ} (h : oracleLightDenseSpan L a len) :
    ∀ z : ℕ, a ≤ z → (z : ℤ) < a+len → (z : ℤ) ∈ L := by
  intro z h1 h2
  have := h ((z : ℤ)-a) (by omega) (by omega)
  rwa [show (a : ℤ)+((z : ℤ)-a) = z by ring] at this

/-- The word need. -/
def l2wepWord (pars : List ℕ) : ℕ := (l2weW+l2weL+10)*(parN pars+2)

theorem l2wepWord_poly : ∃ s k : ℕ, ∀ pars, l2wepWord pars ≤ polyBound s k pars := by
  refine ⟨2*(l2weW+l2weL+10),1,fun pars => ?_⟩
  have hN := l2wm_parN_le pars
  have hC : 2*(l2weW+l2weL+10) ≤ 2^(2*(l2weW+l2weL+10)) := Nat.lt_two_pow_self.le
  unfold l2wepWord polyBound
  rw [pow_one]
  generalize (pars.map (·+1)).prod = Q at hN
  generalize l2weW+l2weL+10 = C at hC
  calc C*(parN pars+2) ≤ C*(2*Q) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*C)*Q := by ring
    _ ≤ 2^(2*C)*Q := Nat.mul_le_mul_right _ hC

set_option maxHeartbeats 32000000 in
/-- The place stage, `type_of% @frontierL2WE_place`. -/
theorem frontierL2WE_place_done : type_of% @APSPResearch.Frontier.frontierL2WE_place := by
  intro ps hPanel
  obtain ⟨sC,kC,hCells⟩ := l2wep_cells ps.pairC
  obtain ⟨sW,kW,hWp⟩ := l2wepWord_poly
  obtain ⟨K₂,N₂,g₂,h₂⟩ := hPanel
  obtain ⟨K₃,N₃,g₃,h₃⟩ := l2w_entriesFits_done ps.pairC
  refine ⟨{
    lib := l2wepLib
    entry := 0
    K := 600*(K₂+(K₃+2*1)+1)
    N := max N₂ (max N₃ 1)
    g := fun pars => 600*(g₂ pars+(g₃ pars+h2WMax 1 pars)+1)
    need := fun pars => ⟨l2wepWord pars,polyBound sC kC pars,2⟩
    need_poly := ?_
    spec := ?_ }⟩
  · refine ⟨sC+sW+2,kC+kW,fun pars => ⟨?_,?_,?_⟩⟩
    · exact (hWp pars).trans (polyBound_mono (by omega) (by omega) pars)
    · exact polyBound_mono (by omega) (by omega) pars
    · have := h2Q_polyBound_ge (sC+sW+2) (kC+kW) pars
      show 2 ≤ _; omega
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hLaid,hLay,pr,bt,lt,D,hRec,hSpR,hrf,hKept⟩ := hPre
  have hKept0 := hKept
  obtain ⟨hlp,hpr,hPlan,hPan,hLab⟩ := hKept
  obtain ⟨tab,hSeg,hSpP,hpt,htr,hSpT,hJ⟩ := hPlan
  obtain ⟨hIn,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,-⟩ := id hLaid
  have hPG : PlanGood x hp plan ps.pairC := hLaid.1.2.2.1
  set pars := foldedScratchOracleTask.pars x with hpars
  have hpn : parN pars = x.n := by simp [hpars,parN,foldedScratchOracleTask,oracleTask]
  have hWd : ((l2wepWord pars : ℕ) : ℤ) ≤ lim.word := hOk.word
  have hCl : fr+polyBound sC kC pars ≤ lim.space := hOk.cells
  have hsw : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hDp : d+2 ≤ lim.depth := hOk.depth
  -- the record and the plan
  have m1 : mem (r+1) = (pr : ℤ) := by simpa using hRec 1 (by simp)
  have m2 : mem (r+2) = (bt : ℤ) := by simpa using hRec 2 (by simp)
  have m3 : mem (r+3) = (gh.lay : ℤ) := by simpa using hRec 3 (by simp)
  have m4 : mem (r+4) = ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ) := by
    simpa using hRec 4 (by simp)
  have m5 : mem (r+5) = (lt : ℤ) := by simpa using hRec 5 (by simp)
  have lr : ∀ i < 6, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hSpR (i : ℤ) (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have p1 : mem (pr+1) = (tab : ℤ) := by simpa using hSeg 1 (by simp)
  have p2 : mem (pr+2) = ((D.map L2WJob.depth).length : ℤ) := by simpa using hSeg 2 (by simp)
  have lp1 : ((pr+1 : ℕ) : ℤ) ∈ live := by
    have := hSpP 1 (by norm_num) (by norm_num); push_cast; exact this
  have lp2 : ((pr+2 : ℕ) : ℤ) ∈ live := by
    have := hSpP 2 (by norm_num) (by norm_num); push_cast; exact this
  have c0 : mem gh.stop = (x.n : ℤ) := by
    have := hCtx 0 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have ls1 : (gh.stop : ℤ) ∈ live := by
    have := hCtxL 0 (by norm_num) (by norm_num); simpa using this
  have ls0 : ((gh.lay+10 : ℕ) : ℤ) ∈ live := by
    have := hLayL 10 (by norm_num) (by norm_num); push_cast; exact this
  have hlen : (D.map L2WJob.depth).length = D.length := List.length_map _
  have rows : ∀ j < (D.map L2WJob.depth).length, mem (tab+8*j+1) = (l2wepNr D j : ℤ) ∧
      mem (tab+8*j+3) = (l2wepNc D j : ℤ) ∧ ((tab+8*j+1 : ℕ) : ℤ) ∈ live ∧
      ((tab+8*j+3 : ℕ) : ℤ) ∈ live := by
    intro j hj
    rw [hlen] at hj
    obtain ⟨rp,cp,gp,hS,-⟩ := hJ ⟨j,hj⟩
    refine ⟨?_,?_,?_,?_⟩
    · rw [l2wepNr_eq D j hj]; have := hS 1 (by simp); simpa [Nat.add_assoc] using this
    · rw [l2wepNc_eq D j hj]; have := hS 3 (by simp); simpa [Nat.add_assoc] using this
    · have := hSpT (8*j+1) (by omega) (by push_cast; omega); push_cast; simpa [add_assoc] using this
    · have := hSpT (8*j+3) (by omega) (by push_cast; omega); push_cast; simpa [add_assoc] using this
  have dps : ∀ j (h : j < (D.map L2WJob.depth).length),
      mem (tab+8*j+4) = ((D.map L2WJob.depth)[j] : ℤ) ∧ ((tab+8*j+4 : ℕ) : ℤ) ∈ live := by
    intro j h
    rw [List.length_map] at h
    obtain ⟨rp,cp,gp,hS,-⟩ := hJ ⟨j,h⟩
    refine ⟨?_,?_⟩
    · have := hS 4 (by simp)
      simpa [Nat.add_assoc] using this
    · have := hSpT (8*j+4) (by omega) (by push_cast; omega)
      push_cast; simpa [add_assoc] using this
  have hBP : ∀ j < D.length, ∃ b : ℕ, mem (bt+j) = b ∧ ((bt+j : ℕ) : ℤ) ∈ live ∧ bt+j < r ∧ b ≤ r := by
    intro j hj
    rcases hPan with ⟨-,hD⟩|⟨inst,hW,hG,hb,hsp,hJb⟩
    · subst hD; simp at hj
    · obtain ⟨b,hb1,hb2,-,-⟩ := hJb ⟨j,hj⟩
      refine ⟨b,hb1,?_,by omega,by omega⟩
      have := hsp (j : ℤ) (by positivity) (by exact_mod_cast hj); push_cast; exact this
  have bps : ∀ j < (D.map L2WJob.depth).length, mem (bt+j) = ((mem (bt+j)).toNat : ℤ) ∧
      ((bt+j : ℕ) : ℤ) ∈ live ∧ bt+j < fr := by
    intro j hj
    rw [hlen] at hj
    obtain ⟨b,hb1,hb2,hb3,-⟩ := hBP j hj
    exact ⟨by rw [hb1]; simp,hb2,by omega⟩
  have wB : ∀ j < (D.map L2WJob.depth).length, (mem (bt+j)).toNat ≤ lim.space := by
    intro j hj
    rw [hlen] at hj
    obtain ⟨b,hb1,-,-,hb4⟩ := hBP j hj
    rw [hb1]; simp; omega
  -- the cells
  have hOut : (outer x hp = 0 ∧ D = []) ∨ ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
      L2WPlanGood x hp hn source plan hW D := by
    rcases hPan with h|⟨inst,hW,hG,-⟩
    · exact Or.inl h
    · exact Or.inr ⟨inst,hW,hG⟩
  have hC : 5*D.length+((D.map L2WJob.depth).map (l2weL^·)).sum+2*l2wEntries D+8 ≤
      polyBound sC kC pars := hCells x hp hn source plan D hPG hOut
  have hTop := l2wep_top_eq fr bt tab (D.map L2WJob.depth) (l2wepNr D) (l2wepNc D)
    (fun j => (mem (bt+j)).toNat)
  have hent : ∑ j ∈ Finset.range (D.map L2WJob.depth).length, l2wepNr D j*l2wepNc D j = l2wEntries D := by
    rw [hlen]; exact l2wep_entries D
  -- the words
  have hC2 : 2 ≤ l2weW+l2weL+10 := by omega
  have hWd' : ((l2weW+l2weL+10)*(x.n+2) : ℤ) ≤ lim.word := by
    unfold l2wepWord at hWd; rw [hpn] at hWd; exact_mod_cast hWd
  have wn : ((2*x.n+2 : ℕ) : ℤ) ≤ lim.word := by
    have := Nat.mul_le_mul hC2 (le_refl (x.n+2))
    have : ((2*x.n+2 : ℕ) : ℤ) ≤ ((l2weW+l2weL+10)*(x.n+2) : ℕ) := by exact_mod_cast (by omega)
    push_cast at this ⊢; omega
  have wW : ((l2wepW x.n : ℕ) : ℤ) ≤ lim.word := by
    have := Nat.mul_le_mul (show l2weW ≤ l2weW+l2weL+10 by omega)
      (show Nat.log 2 x.n+2 ≤ x.n+2 by have := Nat.log_le_self 2 x.n; omega)
    have : ((l2wepW x.n : ℕ) : ℤ) ≤ ((l2weW+l2weL+10)*(x.n+2) : ℕ) := by
      unfold l2wepW; exact_mod_cast this
    push_cast at this hWd' ⊢; omega
  have wL : ((l2weL+8 : ℕ) : ℤ) ≤ lim.word := by
    have := Nat.le_mul_of_pos_right (l2weW+l2weL+10) (show 0 < x.n+2 by omega)
    have : ((l2weL+8 : ℕ) : ℤ) ≤ ((l2weW+l2weL+10)*(x.n+2) : ℕ) := by exact_mod_cast (by omega)
    push_cast at this hWd' ⊢; omega
  -- the run
  have key := l2wepBody_iends (P := P) (d := d) (b := base) hInst (mem := mem) (live := live)
    (r := r) (fr := fr) (pr := pr) (bt := bt) (lay := gh.lay)
    (B := (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card) (lt := lt) (tab := tab)
    (stop := gh.stop) (n := x.n) (ds := D.map L2WJob.depth) (nr := l2wepNr D) (nc := l2wepNc D)
    (bP := fun j => (mem (bt+j)).toNat) m1 m2 m3 m4 m5 lr p1 p2 lp1 lp2 h10 c0 ls0 ls1 rows dps bps
    (by omega) (by omega) (by rw [hlen]; omega) (by omega) (by omega)
    (by omega) hsw wn wW wL wB (by omega)
  obtain ⟨σ',t,live',hExec,ht,o1,hll,μA,hkA,hAP,hmem,hspan,hrec⟩ := key
  set ds := D.map L2WJob.depth with hds
  set c := l2wepCfg fr bt tab ds (l2wepNr D) (l2wepNc D) (fun j => (mem (bt+j)).toNat) with hc
  set top := c.cur ds.length with htop
  have hcf : c.fr = fr := rfl
  have hct : c.t = ds.length := rfl
  have hcE : c.E = l2wbAPtr l2weL ds (fr+4*ds.length) ds.length := rfl
  have hc0 : c.cur 0 = c.E := by simp [L2wepCfg.cur]
  have hA0 : l2wbAPtr l2weL ds (fr+4*ds.length) 0 = fr+4*ds.length+ds.length := by simp [l2wbAPtr]
  have hL : ∀ i (h : i < D.length), l2weL^ds[i]'(by rw [hlen]; exact h) =
      (l2wAction.rows*l2wAction.inner)^D[i].depth := by
    intro i h; simp [hds,l2weL]
  have hsucc : ∀ i (h : i < D.length), l2wbAPtr l2weL ds (fr+4*ds.length) (i+1) =
      l2wbAPtr l2weL ds (fr+4*ds.length) i+(l2wAction.rows*l2wAction.inner)^D[i].depth := by
    intro i h
    rw [l2wbAPtr_succ _ _ _ _ (by rw [hlen]; exact h),hL i h]
  have hcnt : ∀ i (h : i < D.length), c.cnt i = l2weCnt D[i] := by
    intro i h; show l2wepNr D i*l2wepNc D i = _; rw [l2wepNr_eq D i h,l2wepNc_eq D i h]; rfl
  have F1 : ∀ j, fr+4*ds.length+ds.length ≤ l2wbAPtr l2weL ds (fr+4*ds.length) j := fun j => by
    rw [← hA0]; exact l2wbAPtr_mono _ _ _ (Nat.zero_le _)
  have FA : ∀ i j (h : i < D.length), i < j →
      l2wbAPtr l2weL ds (fr+4*ds.length) i+(l2wAction.rows*l2wAction.inner)^D[i].depth ≤
        l2wbAPtr l2weL ds (fr+4*ds.length) j := by
    intro i j h hij
    rw [← hsucc i h]; exact l2wbAPtr_mono _ _ _ hij
  have FR : ∀ i j (h : i < D.length), i < j → c.cur i+2*l2weCnt D[i] ≤ c.cur j := by
    intro i j h hij
    rw [← hcnt i h,← c.cur_succ i]; exact c.cur_mono hij
  have FE : ∀ j, c.E ≤ c.cur j := fun j => by rw [← hc0]; exact c.cur_mono (Nat.zero_le _)
  have hEfr := F1 ds.length
  rw [← hcE] at hEfr
  have hlow : ∀ z < fr, σ'.mem z = mem z := by
    intro z hz
    rw [hmem]; dsimp only
    rw [if_neg (by omega),l2wep_memP_mid c μA hct (Or.inr hz) (by omega),hkA z (Or.inl (by omega))]
  have hwid : l2weWid pars = l2wepW x.n := by unfold l2weWid h2WMax l2wepW; rw [hpn]
  have hwid' : l2weWid (foldedScratchOracleTask.pars x) = l2wepW x.n := hwid
  have hR8 : ∀ i < 8, σ'.mem (top+i) = ((([top+8,pr,bt,gh.lay,
      (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card,lt,fr,l2wepW x.n] : List ℕ).getD i 0 : ℕ) : ℤ) := by
    intro i hi
    rw [hmem]; dsimp only; rw [if_pos (by omega),Nat.add_sub_cancel_left]
  refine ⟨_,by simpa using (l2wepLib_get hInst).1,σ',t,live',top,top+8,?_,hExec,o1,by omega,
    by omega,?_,by simpa using hR8 0 (by norm_num),by simpa using hrec 0 (by norm_num),hlow,?_⟩
  · -- the clock
    have hT1 : ∑ j ∈ Finset.range ds.length, (1+l2wepTime (l2wepNr D j*l2wepNc D j)+7) =
        26*l2wEntries D+88*ds.length := by rw [l2wep_time_sum,hent]
    have hAT : l2wbAllocTime l2weL ds ≤ 103*((D.map l2wPanelWork).sum+1) := l2wep_alloc_time_le D
    have hLW := l2wep_len_le_work D
    have hWM := l2w_wMax_clock 1 pars
    have hWMe : h2WMax 1 pars = Nat.log 2 x.n+2 := by unfold h2WMax; rw [hpn]; ring
    have hPW : (D.map l2wPanelWork).sum ≤ h2Clock K₂ N₂ g₂ pars := by
      rcases hOut with ⟨-,hD⟩|⟨inst,hW',hG⟩
      · subst hD; simp
      · exact h₂ x hp hn source plan hW' D hPG hG
    have hEn : l2wEntries D ≤ h2Clock K₃ N₃ g₃ pars := by
      rcases hOut with ⟨-,hD⟩|⟨inst,hW',hG⟩
      · subst hD; simp [l2wEntries]
      · exact (l2w_entries_le_done hG).trans (h₃ x hp plan hPG)
    have hadd := l2wb_clock_add K₃ N₃ (2*1) 1 g₃ (h2WMax 1) pars
    have hcomb := l2wb_clock_combine 600 K₂ N₂ (K₃+2*1) (max N₃ 1) g₂
      (fun pars => g₃ pars+h2WMax 1 pars) pars
    have hlt : t ≤ l2wepTimeOf x.n ds (l2wepNr D) (l2wepNc D) := ht
    unfold l2wepTimeOf at hlt
    rw [hT1] at hlt
    simp only [log2Time] at hlt
    refine le_trans ?_ hcomb
    omega
  · show top+8 ≤ fr+polyBound sC kC pars
    omega
  -- the postcondition
  refine ⟨frontierL2Bd_laidTransport hLaid (fun z hz => hlow z (by omega)) hll,by omega,
    pr,bt,lt,fr,r,D,fun j => l2wbAPtr l2weL ds (fr+4*ds.length) j,fun j => (mem (bt+j)).toNat,
    fun j => c.cur j,fun j => c.cur j+c.cnt j,?_,?_,le_rfl,by omega,
    l2weKept_transport hKept0 (fun z hz => hlow z (by omega)) hll,⟨?_,by omega,by omega,?_,?_⟩,?_,?_,?_⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    rw [hR8 i hi]
    interval_cases i <;> simp [hwid']
  · exact l2wep_span fun z h1 h2 => by
      have := hrec (z-top) (by omega)
      rwa [show top+(z-top) = z by omega] at this
  · intro j hj i hi
    simp only [List.length_cons,List.length_nil] at hi
    have hj' : j < c.t := by rw [hct,hlen]; exact hj
    have hrow := l2wep_memP_row c μA hct hj' hi
    rw [hcf] at hrow
    have hFj := F1 j
    rw [hmem]; dsimp only; rw [if_neg (by omega),hrow]
    interval_cases i <;> rfl
  · exact l2wep_span fun z h1 h2 => hspan z (Or.inl ⟨h1,by omega⟩)
  · intro j
    have hj := j.isLt
    simp only [Fin.getElem_fin]
    have a1 := F1 j
    have a2 := FA j ds.length hj (by omega)
    have a3 := FE j
    have a4 := FR j ds.length hj (by omega)
    have a5 := hcnt j hj
    rw [← hcE] at a2
    refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩
    · have hs := (hAP j (by omega)).1
      have e : ((l2weL : ℤ))^(ds[j.val]'(by omega)) =
          ((l2wAction.rows : ℤ)*l2wAction.inner)^D[j.val].depth := by
        have := hL j hj; exact_mod_cast this
      exact l2wep_span fun z h1 h2 => l2wep_span_pt hs z h1 (by rw [e]; omega)
    · exact l2wep_span fun z h1 h2 => hspan z (Or.inr ⟨by omega,by omega⟩)
    · exact l2wep_span fun z h1 h2 => hspan z (Or.inr ⟨by omega,by omega⟩)
  · intro j hj
    obtain ⟨b,hb1,-,hb3,-⟩ := hBP j hj
    show σ'.mem (bt+j) = ((mem (bt+j)).toNat : ℤ)
    rw [hlow (bt+j) (by omega),hb1]; omega
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    simp only [Fin.getElem_fin]
    have ai1 := F1 i
    have ai2 := FA i ds.length hi (by omega)
    have ai3 := FE i
    have ai4 := FR i ds.length hi (by omega)
    have ai5 := hcnt i hi
    have aj1 := F1 j
    have aj2 := FA j ds.length hj (by omega)
    have aj3 := FE j
    have aj4 := FR j ds.length hj (by omega)
    have aj5 := hcnt j hj
    rw [← hcE] at ai2 aj2
    have hne : i ≠ j → i.val < j.val ∨ j.val < i.val := fun h => by
      have := Fin.val_ne_of_ne h; omega
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,?_,?_,?_,?_,?_,?_⟩
    · rcases hne h with h'|h'
      · exact Or.inl (FA i j hi h')
      · exact Or.inr (FA j i hj h')
    · rcases hne h with h'|h'
      · have := FR i j hi h'; exact Or.inl (by omega)
      · have := FR j i hj h'; exact Or.inr (by omega)
    · rcases hne h with h'|h'
      · have := FR i j hi h'; exact Or.inl (by omega)
      · have := FR j i hj h'; exact Or.inr (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · rcases Nat.lt_trichotomy i.val j.val with h'|h'|h'
      · have := FR i j hi h'; exact Or.inl (by omega)
      · have e : i = j := Fin.ext h'
        subst e; exact Or.inl (by omega)
      · have := FR j i hj h'; exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  · intro j a ha
    have hj := j.isLt
    simp only [Fin.getElem_fin] at ha ⊢
    have a1 := F1 j
    have a2 := FA j ds.length hj (by omega)
    have a3 := FE ds.length
    rw [← hcE] at a2
    rw [hmem]; dsimp only
    rw [if_neg (by omega),l2wep_memP_mid c μA hct (Or.inl (by omega)) (by omega)]
    exact (hAP j (by omega)).2 a (by rw [hL j hj]; exact ha)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitListsGluePost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists glue: the output of the body gives `L2WELists` (`l2wel_post`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Sums of the counts -/

/-- The count sum of the jobs from `a` on. -/
def l2welDS {Mm k : ℕ} (D : List (L2WJob Mm k)) (a : ℕ) : ℕ := ((D.drop a).map l2weCnt).sum

theorem l2welDS_succ {Mm k : ℕ} (D : List (L2WJob Mm k)) {j : ℕ} (hj : j < D.length) :
    l2welDS D j = l2weCnt D[j]+l2welDS D (j+1) := by
  unfold l2welDS
  rw [List.drop_eq_getElem_cons hj, List.map_cons, List.sum_cons]

theorem l2welDS_anti {Mm k : ℕ} (D : List (L2WJob Mm k)) {a b : ℕ} (h : a ≤ b) :
    l2welDS D b ≤ l2welDS D a := by
  induction D generalizing a b with
  | nil => simp [l2welDS]
  | cons J D ih =>
    unfold l2welDS
    rcases a with _ | a <;> rcases b with _ | b
    · exact le_rfl
    · simp only [List.drop_succ_cons, List.drop_zero, List.map_cons, List.sum_cons]
      have := ih (Nat.zero_le b)
      unfold l2welDS at this
      simp only [List.drop_zero] at this
      omega
    · omega
    · simp only [List.drop_succ_cons]
      exact ih (by omega)

theorem l2welDS_le {Mm k : ℕ} (D : List (L2WJob Mm k)) (a : ℕ) :
    l2welDS D a ≤ (D.map l2weCnt).sum := by
  have := l2welDS_anti D (Nat.zero_le a)
  simpa [l2welDS] using this

theorem l2wel_getD_cnt {Mm k : ℕ} (D : List (L2WJob Mm k)) {j : ℕ} (hj : j < D.length) :
    (D.map l2weCnt).getD j 0 = l2weCnt D[j] := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem l2wel_nr_eq {Mm k : ℕ} (D : List (L2WJob Mm k)) {j : ℕ} (hj : j < D.length) :
    l2welNr D j = D[j].rows.length := by
  simp [l2welNr, List.getD_eq_getElem?_getD, hj]

theorem l2wel_nc_eq {Mm k : ℕ} (D : List (L2WJob Mm k)) {j : ℕ} (hj : j < D.length) :
    l2welNc D j = D[j].cols.length := by
  simp [l2welNc, List.getD_eq_getElem?_getD, hj]

theorem l2weAAt_transport {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {D : List (L2WJob (mid x hp) (outer x hp))}
    {mem mem' : ℕ → ℤ} {aPtr : ℕ → ℕ} {top : ℕ}
    (h : L2WEAAt x hp hn source plan D mem aPtr)
    (hb : ∀ j : Fin D.length, aPtr j+(l2wAction.rows*l2wAction.inner)^D[j].depth ≤ top)
    (hSame : ∀ z < top, mem' z = mem z) : L2WEAAt x hp hn source plan D mem' aPtr := by
  rcases h with h0 | ⟨inst,hW,hG,h⟩
  · exact Or.inl h0
  · refine Or.inr ⟨inst,hW,hG,fun j a ha c hc => ?_⟩
    have hlt : a*l2wAction.inner^D[j].depth+c < (l2wAction.rows*l2wAction.inner)^D[j].depth := by
      rw [mul_pow]
      have : a*l2wAction.inner^D[j].depth+c < (a+1)*l2wAction.inner^D[j].depth := by nlinarith
      exact this.trans_le (Nat.mul_le_mul_right _ ha)
    rw [hSame _ (by have := hb j; omega)]
    exact h j a ha c hc

theorem l2wel_post_done : type_of% @l2wel_post := by
  intro ps lim x _ hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr offPtr hP c E
    hr hfr hpr hlay hsrc hD hw hid σ' live' hOut
  obtain ⟨hLaid,hlay11,hSeg,hspan8,hr8,hr0,hKept,hAlloc,hBPtr,hApart,hAAt⟩ := hP
  obtain ⟨o1,o2,o3,o4,o5,oJ⟩ := hOut
  subst hr hfr hpr hsrc hD
  obtain ⟨hA1,hA2,hA3,hA4,hA5⟩ := hAlloc
  have hG : c.fr ≤ c.src2 := by unfold L2welCfg.src2 L2welCfg.G; omega
  have hL : c.src2+4*c.t ≤ c.L := le_rfl
  have hlow : ∀ z < c.fr, σ'.mem z = mem z := o4
  have hsig : c.sigma = l2welDS c.D 0 := by simp [L2welCfg.sigma,l2welDS]
  have hLs : c.L ≤ c.L+2*c.sigma := by omega
  have hcnt : ∀ j (hj : j < c.D.length), c.nrF j*c.ncF j = l2weCnt c.D[j] := by
    intro j hj
    unfold L2welCfg.nrF L2welCfg.ncF l2weCnt
    rw [l2wel_nr_eq _ hj,l2wel_nc_eq _ hj]
  have hreq : ∀ j, c.reqPtr j = c.L+2*l2welDS c.D (j+1) := fun j => rfl
  have hoff : ∀ j (hj : j < c.D.length), c.offPtr j = c.reqPtr j+l2weCnt c.D[j] := by
    intro j hj
    unfold L2welCfg.offPtr
    rw [l2wel_getD_cnt _ hj]
  have hreqLo : ∀ j, c.L ≤ c.reqPtr j := fun j => by rw [hreq]; omega
  -- ordering of the lists: `i < j` puts `j` below `i`
  have hord : ∀ i j (hi : i < c.D.length) (hj : j < c.D.length), i < j →
      c.offPtr j+l2weCnt c.D[j] ≤ c.reqPtr i := by
    intro i j hi hj hij
    rw [hoff j hj,hreq,hreq]
    have h1 := l2welDS_succ c.D hj
    have h2 := l2welDS_anti c.D (show i+1 ≤ j by omega)
    omega
  have hend : ∀ j (hj : j < c.D.length), c.offPtr j+l2weCnt c.D[j] ≤ c.L+2*c.sigma := by
    intro j hj
    rw [hoff j hj,hreq,hsig]
    have h1 := l2welDS_succ c.D hj
    have h2 := l2welDS_anti c.D (Nat.zero_le j)
    omega
  have ht : c.t = c.D.length := rfl
  have hbt : ∀ j (hj : j < c.D.length), bt+j < r₀ := by
    intro j hj
    obtain ⟨-,-,-,hPan,-⟩ := hKept
    rcases hPan with ⟨-,hD0⟩ | ⟨-,-,-,hb,-⟩
    · rw [hD0] at hj; simp at hj
    · omega
  have e2 := hSeg 2 (by simp)
  have e4 := hSeg 4 (by simp)
  have e5 := hSeg 5 (by simp)
  simp only [List.getElem_cons_succ,List.getElem_cons_zero] at e2 e4 e5
  refine ⟨frontierL2Bd_laidTransport hLaid (fun z hz => hlow z (by omega)) o5,by omega,
    c.pr,bt,lt,c.src2,r₀,c.D,aPtr,bPtr,c.reqPtr,c.offPtr,?seg,o3,by omega,by omega,
    l2weKept_transport hKept (fun z hz => hlow z (by omega)) o5,
    ⟨?a1,by omega,by omega,?a4,?a5⟩,?bptr,?apart,
    l2weAAt_transport hAAt (top := c.fr) (fun j => by have := (hA5 j).2.1; omega) hlow,?lists⟩
  case seg =>
    intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    have g0 := o2 0 (by simp)
    have g1 := o2 1 (by simp)
    have g2 := o2 2 (by simp)
    have g3 := o2 3 (by simp)
    have g4 := o2 4 (by simp)
    have g5 := o2 5 (by simp)
    have g6 := o2 6 (by simp)
    have g7 := o2 7 (by simp)
    simp only [List.getElem_cons_succ,List.getElem_cons_zero] at g0 g1 g2 g3 g4 g5 g6 g7
    interval_cases i
    · simpa using g0
    · simpa [hlay] using g1
    · simpa [hlay,e2] using g2
    · simpa [hlay] using g3
    · simpa [hlay,e4] using g4
    · simpa [hlay,e5] using g5
    · simpa using g6
    · simpa [hw] using g7
  case a1 =>
    intro j hj
    have hj' : j < c.t := hj
    have g := (oJ j hj').1
    have h0 := hA1 j hj
    intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    have g0 := g 0 (by simp); have g1 := g 1 (by simp); have g2 := g 2 (by simp); have g3 := g 3 (by simp)
    have k0 := h0 0 (by simp); have k1 := h0 1 (by simp)
    simp only [List.getElem_cons_succ,List.getElem_cons_zero] at g0 g1 g2 g3 k0 k1
    interval_cases i
    · simp only [List.getElem_cons_zero]; rw [g0]; simpa using k0
    · simp only [List.getElem_cons_succ,List.getElem_cons_zero]; rw [g1]; simpa using k1
    · simpa using g2
    · simpa using g3
  case a4 =>
    refine l2wep_span fun z h1 h2 => ?_
    have hj : (z-c.src2)/4 < c.D.length := by omega
    have := l2wep_span_pt (oJ _ hj).2.1 z (by push_cast; omega) (by push_cast; omega)
    simpa using this
  case a5 =>
    intro j
    have hj := j.isLt
    have hj' : (j : ℕ) < c.t := hj
    obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := hA5 j
    obtain ⟨-,-,s1,s2,-⟩ := oJ j hj'
    have hc := hcnt j hj
    have hr1 := hreqLo j
    have hr2 := hend j hj
    have hr3 := hoff j hj
    simp only [Fin.getElem_fin] at *
    refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
      fun i h0 h1 => o5 (b7 i h0 h1),?_,?_⟩
    · have hcz : ((c.nrF j : ℤ)*(c.ncF j : ℤ)) = (l2weCnt c.D[(j : ℕ)] : ℤ) := by exact_mod_cast hc
      rw [hcz] at s1; exact s1
    · have hcz : ((c.nrF j : ℤ)*(c.ncF j : ℤ)) = (l2weCnt c.D[(j : ℕ)] : ℤ) := by exact_mod_cast hc
      rw [hcz] at s2; exact s2
  case bptr =>
    intro j hj
    rw [hlow (bt+j) (by have := hbt j hj; omega)]
    exact hBPtr j hj
  case apart =>
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    have bi := (hA5 i).2.1
    have bj := (hA5 j).2.1
    have oi := hoff i hi
    have oj := hoff j hj
    have ri := hreqLo i
    have rj := hreqLo j
    obtain ⟨p1,-⟩ := hApart i j
    simp only [Fin.getElem_fin] at *
    have hij : (i : ℕ) < j ∨ (i : ℕ) = j ∨ (j : ℕ) < i := by omega
    refine ⟨p1,fun hne => ?_,fun hne => ?_,Or.inl (by omega),Or.inl (by omega),?_,
      Or.inl (by omega),Or.inr (by omega),Or.inr (by omega)⟩
    · rcases hij with h | h | h
      · right; have := hord i j hi hj h; omega
      · exact absurd (Fin.ext h) hne
      · left; have := hord j i hj hi h; omega
    · rcases hij with h | h | h
      · right; have := hord i j hi hj h; omega
      · exact absurd (Fin.ext h) hne
      · left; have := hord j i hj hi h; omega
    · rcases hij with h | h | h
      · right; have := hord i j hi hj h; omega
      · left; have e : i = j := Fin.ext h; subst e; omega
      · left; have := hord j i hj hi h; omega
  case lists =>
    intro j i hi
    have hj := j.isLt
    have hj' : (j : ℕ) < c.t := hj
    have hc := hcnt j hj
    obtain ⟨-,-,-,-,h⟩ := oJ j hj'
    obtain ⟨q1,q2⟩ := h i (by rw [hc]; simpa using hi)
    obtain ⟨u1,u2⟩ := hid j hj i (by simpa using hi)
    simp only [Fin.getElem_fin] at *
    exact ⟨q1.trans u1,q2.trans u2⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2wel_post_done

end

/-! ### merged from `FrontierL2_Build_EmitListsGlueIds` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists glue: the identities `reqF = l2weReq`, `offF = l2weOff`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2wel_work_shift (st d : ℕ) :
    (l2weArena st d).outputWork = st+(l2weArena 0 d).outputWork := by
  simp only [SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
    SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
    SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,l2weArena,SelectorTileArena.outWidth,
    SelectorTileArena.leftWidth,SelectorTileArena.rightWidth]
  omega

theorem l2wel_ids {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    {D : List (L2WJob (mid x hp) (outer x hp))}
    (c : L2welCfg (mid x hp) (outer x hp)) (E : L2welData)
    (hD : c.D = D) (hw : c.w = l2weWid (foldedScratchOracleTask.pars x))
    (hP0 : c.P0 = l2weBank (l2Packed x hp plan) D+outer x hp*l2Packed x hp plan) (hn : c.n = x.n) (hruns : c.runs = runs x hp) (hS : c.S = l2weS1 x hp plan)
    (hslab : c.slab = slabWidth x hp) (hcop : c.copies = l2Copies x hp plan)
    (hpre : ∀ q, E.pre q = l2wePre x hp plan q) (hact : ∀ q, E.act q = l2Active x hp plan q)
    (hrow : ∀ j (hj : j < D.length), ∀ a (ha : a < D[j].rows.length), E.rowv j a = D[j].rows[a])
    (hcol : ∀ j (hj : j < D.length), ∀ b (hb : b < D[j].cols.length),
      (E.c0 j b,E.c1 j b,E.c2 j b) = D[j].cols[b])
    (hrun : ∀ j (hj : j < D.length), E.run j = D[j].grp.run)
    (hside : ∀ j (hj : j < D.length), E.side j = if D[j].grp.side then 1 else 0)
    (hc1lt : ∀ j (hj : j < D.length), ∀ b (hb : b < D[j].cols.length), D[j].cols[b].2.1 < l2Copies x hp plan)
    (hrl : ∀ j (hj : j < D.length), D[j].rows.length ≤ l2wAction.rows^D[j].depth)
    (hcl : ∀ j (hj : j < D.length), D[j].cols.length ≤ l2wAction.cols^D[j].depth) :
    L2welIds x hp plan c E D := by
  subst hD
  intro j hj e he
  have hnr := l2wel_nr_eq c.D hj
  have hnc := l2wel_nc_eq c.D hj
  have hcpos : 0 < c.D[j].cols.length := by
    unfold l2weCnt at he
    rcases Nat.eq_zero_or_pos c.D[j].cols.length with h | h
    · rw [h] at he; simp at he
    · exact h
  have hrpos : 0 < c.D[j].rows.length := by
    unfold l2weCnt at he
    rcases Nat.eq_zero_or_pos c.D[j].rows.length with h | h
    · rw [h] at he; simp at he
    · exact h
  have ha : e/c.D[j].cols.length < c.D[j].rows.length := by
    unfold l2weCnt at he
    exact (Nat.div_lt_iff_lt_mul hcpos).mpr he
  have hb : e%c.D[j].cols.length < c.D[j].cols.length := Nat.mod_lt _ hcpos
  have ncF : c.ncF j = c.D[j].cols.length := hnc
  have hcb := hcol j hj _ hb
  have e0 : E.c0 j (e%c.D[j].cols.length) = (c.D[j].cols[e%c.D[j].cols.length]).1 := by
    rw [← hcb]
  have e1 : E.c1 j (e%c.D[j].cols.length) = (c.D[j].cols[e%c.D[j].cols.length]).2.1 := by
    rw [← hcb]
  have e2 : E.c2 j (e%c.D[j].cols.length) = (c.D[j].cols[e%c.D[j].cols.length]).2.2 := by
    rw [← hcb]
  constructor
  · -- the request
    unfold L2welCfg.reqF L2wejCfg.reqV L2wejCfg.Q L2welCfg.jcfg
    simp only [ncF]
    rw [hrow j hj _ ha,e0,e1,e2,hrun j hj,hside j hj,hpre,hact,hS,hn,hruns]
    unfold l2weReq l2wReqOf
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb,
      Option.getD_some]
    rw [l2we_target_eq _ _ (hc1lt j hj _ hb)]
    cases hs : c.D[j].grp.side <;> simp [hs]
  · -- the offset
    obtain ⟨hR,hC,-⟩ := l2we_RC
    have hrl' := hrl j hj
    have hcl' := hcl j hj
    unfold L2welCfg.offF L2wejCfg.offV L2welCfg.jcfg
    simp only [ncF]
    unfold l2weOff
    simp only []
    rw [l2we_idx_eq l2wAction.rows l2wAction.cols _ _ _ (by exact hR) (by exact hC)
      (lt_of_lt_of_le ha hrl') (lt_of_lt_of_le hb hcl')]
    unfold L2welCfg.obF L2welCfg.stF L2welCfg.accF L2welCfg.depF l2weSt l2weP l2weRel
    rw [hP0,hw]
    have hd : (c.D.map (·.depth)).getD j 0 = c.D[j].depth := by
      simp [List.getD_eq_getElem?_getD,hj]
    have hcnt : c.nrF j*c.ncF j = l2weCnt c.D[j] := by
      unfold l2weCnt L2welCfg.nrF L2welCfg.ncF; rw [hnr,hnc]
    rw [hd,hcnt]
    unfold l2weRw l2weCl
    norm_cast
    have hs := l2wel_work_shift (l2weBank (l2Packed x hp plan) c.D+outer x hp*l2Packed x hp plan+
      (List.map (l2weBlk (l2weWid (foldedScratchOracleTask.pars x))) (List.drop (j+1) c.D)).sum+
      l2weCnt c.D[j]+6+l2weBits (l2weWid (foldedScratchOracleTask.pars x)) c.D[j].depth) c.D[j].depth
    omega

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2wel_ids

#print axioms APSPResearch.Frontier.l2wel_ids

end

/-! ### merged from `FrontierL2_Build_EmitListsGlueClockJobs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists glue: the per-job time is linear in the panel work and the entries
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The geometry time coefficient. -/
def l2welA : ℕ := 120+14*(Nat.log 2 l2weS+1)+212

theorem l2wel_log_pow (a d : ℕ) (ha : 0 < a) : Nat.log 2 (a^d) ≤ d*(Nat.log 2 a+1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have h1 : a < 2^(Nat.log 2 a+1) := Nat.lt_pow_succ_log_self (by norm_num) a
    have h2 : a^d < (2^(Nat.log 2 a+1))^d := Nat.pow_lt_pow_left h1 (by omega)
    rw [← pow_mul, mul_comm] at h2
    have := Nat.log_lt_of_lt_pow (by positivity) h2
    omega

theorem l2wel_geoTime_le (d : ℕ) : l2weGeoTime d ≤ l2welA*(d+1) := by
  have hS : 0 < l2weS := by
    unfold l2weS
    have := l2wAction.formula.scale_pos
    omega
  have h := l2wel_log_pow l2weS d hS
  unfold l2weGeoTime l2welA log2Time l2weDiv
  change 120*d+(14*Nat.log 2 (l2wAction.formula.scale.toNat^d)+12)+200 ≤ _
  change Nat.log 2 (l2weS^d) ≤ _ at h
  have e : l2wAction.formula.scale.toNat = l2weS := rfl
  rw [e]
  nlinarith

theorem l2wel_L_ge : 2 ≤ l2weL := by
  obtain ⟨t,ht,hr,hi,-⟩ := l2wAction_spec
  unfold l2weL
  rw [hr,hi]
  have h1 : 1 ≤ (2^11)^t := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 2 ≤ (2^10)^t := by
    calc 2 ≤ 2^10 := by norm_num
      _ = (2^10)^1 := (pow_one _).symm
      _ ≤ (2^10)^t := Nat.pow_le_pow_right (by norm_num) ht
  nlinarith

theorem l2wel_d_le (d : ℕ) : d+1 ≤ l2weL^d := by
  calc d+1 ≤ 2^d := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
    _ ≤ l2weL^d := Nat.pow_le_pow_left l2wel_L_ge d

theorem l2wel_job_le {Mm k : ℕ} (J : L2WJob Mm k) (hr : 0 < J.rows.length) (hc : 0 < J.cols.length) :
    l2weGeoTime J.depth+l2wejTime J.rows.length J.cols.length+408 ≤
      l2welA*l2wPanelWork J+888*(J.rows.length*J.cols.length) := by
  have h1 := l2wel_geoTime_le J.depth
  have h2 := l2wel_d_le J.depth
  have h3 : J.depth+1 ≤ l2wPanelWork J := by
    unfold l2wPanelWork
    have : l2weL^J.depth = (l2wAction.rows*l2wAction.inner)^J.depth := rfl
    omega
  have h4 : l2welA*(J.depth+1) ≤ l2welA*l2wPanelWork J := Nat.mul_le_mul_left _ h3
  have h5 : 1 ≤ J.rows.length*J.cols.length := Nat.mul_pos hr hc
  have h6 : J.rows.length ≤ J.rows.length*J.cols.length := Nat.le_mul_of_pos_right _ hc
  have h7 : J.cols.length ≤ J.rows.length*J.cols.length := Nat.le_mul_of_pos_left _ hr
  unfold l2wejTime
  nlinarith

theorem l2wel_DTime_le {Mm k : ℕ} (D : List (L2WJob Mm k))
    (h : ∀ J ∈ D, 0 < J.rows.length ∧ 0 < J.cols.length) :
    l2welDTime D+D.length ≤ l2welA*(D.map l2wPanelWork).sum+889*l2wEntries D := by
  induction D with
  | nil => simp [l2welDTime,l2wEntries]
  | cons J D ih =>
    have ih := ih (fun J hJ => h J (List.mem_cons_of_mem _ hJ))
    obtain ⟨hr,hc⟩ := h J (List.mem_cons_self ..)
    have hj := l2wel_job_le J hr hc
    have h5 : 1 ≤ J.rows.length*J.cols.length := Nat.mul_pos hr hc
    simp only [l2welDTime,l2wEntries,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    nlinarith

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2wel_DTime_le

end

/-! ### merged from `FrontierL2_Build_EmitListsGlueNeed` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists glue: the need is polynomial
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem l2welNeed_poly_done : type_of% @l2welNeed_poly := by
  refine ⟨4*l2weW+8, 4*l2weW, fun pars => ?_⟩
  set q := (pars.map (·+1)).prod with hq
  have hn : parN pars + 1 ≤ q := oracleParam_le_prod pars 0
  have hq1 : 1 ≤ q := by omega
  set W := l2weW with hW
  set n := parN pars
  -- 2^(log n + 2) ≤ 4 q
  have hlog : 2^(Nat.log 2 n + 2) ≤ 4*q := by
    rw [pow_add]
    have : 2^(Nat.log 2 n) ≤ n + 1 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · exact (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
    nlinarith
  have hB : 2^(l2weWid pars) ≤ 4^W * q^W := by
    unfold l2weWid h2WMax
    rw [mul_comm, pow_mul]
    calc (2^(Nat.log 2 (parN pars) + 2))^W ≤ (4*q)^W := Nat.pow_le_pow_left hlog W
      _ = 4^W*q^W := mul_pow _ _ _
  set B := 2^(l2weWid pars)
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  set A := 4^W with hA
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by norm_num)
  have hq2 : q^W ≤ q^(4*W) := Nat.pow_le_pow_right hq1 (by omega)
  have hq3 : q^(2*W) ≤ q^(4*W) := Nat.pow_le_pow_right hq1 (by omega)
  have hq4 : q^W*q^W = q^(2*W) := by rw [← pow_add]; ring_nf
  have hQ1 : 1 ≤ q^(4*W) := Nat.one_le_pow _ _ hq1
  have hBB : B*B ≤ (A*A)*q^(4*W) := by
    calc B*B ≤ (A*q^W)*(A*q^W) := Nat.mul_le_mul hB hB
      _ = (A*A)*(q^W*q^W) := by ring
      _ ≤ (A*A)*q^(4*W) := Nat.mul_le_mul_left _ (hq4 ▸ hq3)
  have hBA : B ≤ A*q^(4*W) := hB.trans (Nat.mul_le_mul_left _ hq2)
  have hAA : 128*(A*A) = 2^(4*W+7) := by
    rw [hA, ← pow_add, show (4:ℕ) = 2^2 by norm_num, ← pow_mul, show (128:ℕ) = 2^7 by norm_num, ← pow_add]
    ring_nf
  have hs : (2:ℕ)^(4*W+8) = 2*(128*(A*A)) := by rw [hAA]; ring
  unfold polyBound
  have hAA1 : 1 ≤ A*A := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hA' : A ≤ A*A := Nat.le_mul_of_pos_left _ hA1
  show 4*B^2+4*B+16 ≤ _ ∧ 64*B ≤ _ ∧ 3 ≤ _
  simp only [pow_two]
  rw [← hq]
  have hXQ : 1 ≤ (A*A)*q^(4*W) := Nat.mul_pos hAA1 hQ1
  have hAQ : A*q^(4*W) ≤ (A*A)*q^(4*W) := Nat.mul_le_mul_right _ hA'
  refine ⟨?_, ?_, ?_⟩ <;> rw [hs]
  · nlinarith
  · nlinarith
  · nlinarith

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2welNeed_poly_done

end

/-! ### merged from `FrontierL2_Build_EmitListsWalkB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the tail of a round

`l2welRoundB_iends`: the `src''` row `[src[j].0, src[j].1, cur, cur+cnt]`, then `acc += blk` and
`cur += 2·cnt`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- The tail of a round (after the job call). -/
def l2welRoundB : Stmt :=
  .set 44 (v 27 +' k 4 *' v 33) ;;
  .set 45 (v 5 +' k 4 *' v 33) ;;
  .store (v 44) (M (v 45)) ;;
  .store (v 44 +' k 1) (M (v 45 +' k 1)) ;;
  .store (v 44 +' k 2) (v 28) ;;
  .store (v 44 +' k 3) (v 28 +' v 40) ;;
  .set 31 (v 31 +' v 40 +' k 6 +' M (v 26 +' k 1) +' M (v 26)) ;;
  .set 28 (v 28 +' k 2 *' v 40)

set_option maxHeartbeats 4000000 in
theorem l2welRoundB_iends {lim : Limits} {P : Program} {d : ℕ} {Mm k : ℕ} (c : L2welCfg Mm k)
    {j cur acc cnt bits span T : ℕ} {a0 a1 : ℤ} {σ : State} {r : Set ℤ}
    (hR : L2welRg c cur acc σ) (h33 : σ.loc 33 = j) (h40 : σ.loc 40 = cnt)
    (m0 : σ.mem (c.src+4*j) = a0) (m1 : σ.mem (c.src+4*j+1) = a1)
    (l0 : ((c.src+4*j : ℕ) : ℤ) ∈ r) (l1 : ((c.src+4*j+1 : ℕ) : ℤ) ∈ r)
    (mG : σ.mem c.G = (span : ℤ)) (mG1 : σ.mem (c.G+1) = (bits : ℤ))
    (lG : ((c.G : ℕ) : ℤ) ∈ r) (lG1 : ((c.G+1 : ℕ) : ℤ) ∈ r)
    (hsrc : c.src+4*j+1 < c.G) (hs2 : c.src2+4*j+4 ≤ lim.space)
    (hw1 : ((acc+cnt+6+bits+span : ℕ) : ℤ) ≤ lim.word) (hw2 : ((cur+2*cnt : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hT : 60 ≤ T) :
    IEnds lim P d l2welRoundB σ r T fun σ' r' =>
      L2welRg c (cur+2*cnt) (acc+cnt+6+bits+span) σ' ∧ σ'.loc 32 = σ.loc 32 ∧
      Seg σ'.mem (c.src2+4*j) [a0,a1,(cur : ℤ),((cur+cnt : ℕ) : ℤ)] ∧
      (∀ z, (z < c.src2+4*j ∨ c.src2+4*j+4 ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ oracleLightDenseSpan r' (c.src2+4*j) 4 := by
  obtain ⟨hRg,h28,h31⟩ := hR
  have hRg0 := hRg
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8,g11,g14,g17,g18,g21,g22,g26,g27,g29,g30⟩ := hRg0
  have hG2 : c.src2 = c.G+4 := rfl
  have W {z : ℕ} (h : z ≤ lim.space) : (z : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h) hsw
  unfold l2welRoundB
  -- 44 := src2+4j, 45 := src+4j
  refine IEnds.setG (ESR.addN (ESR.var g27) (ESR.mulN (ESR.const (W (z := 4) (by omega)))
      (ESR.var h33) (W (by omega))) (W (z := c.src2+4*j) (by omega)))
    (by simp only [Expr.cost]; omega) fun σ1 p1 p2 p3 => ?_
  refine IEnds.setG (ESR.addN (ESR.var (by rw [p2 5 (by decide)]; exact g5))
      (ESR.mulN (ESR.const (W (z := 4) (by omega))) (ESR.var (by rw [p2 33 (by decide)]; exact h33))
        (W (by omega))) (W (z := c.src+4*j) (by omega)))
    (by simp only [Expr.cost]; omega) fun σ2 b1 b2 b3 => ?_
  have e44 : σ2.loc 44 = ((c.src2+4*j : ℕ) : ℤ) := by rw [b2 44 (by decide),p1]
  have hm2 : σ2.mem = σ.mem := by rw [b3,p3]
  -- the four stores
  refine IEnds.storeG (b := c.src2+4*j) (ESR.var e44)
    (ESR.load (w := a0) (ESR.var b1) (by omega) (by rw [hm2]; exact m0) l0) (by omega)
    (by simp only [Expr.cost]; omega) fun σ3 c1 c2 c3 => ?_
  refine IEnds.storeG (b := c.src2+4*j+1)
    (ESR.addN (ESR.var (by rw [c1]; try exact e44)) (ESR.const (W (z := 1) (by omega))) (W (by omega)))
    (ESR.load (w := a1) (ESR.addN (ESR.var (by rw [c1]; try exact b1)) (ESR.const (W (z := 1) (by omega)))
      (W (by omega))) (by omega) (by rw [c3 _ (by omega),hm2]; exact m1) (Set.mem_insert_of_mem _ l1))
    (by omega) (by simp only [Expr.cost]; omega) fun σ4 d1 d2 d3 => ?_
  have e28 : σ4.loc 28 = ((cur : ℕ) : ℤ) := by rw [d1,c1,b2 28 (by decide),p2 28 (by decide),h28]
  have e40 : σ4.loc 40 = ((cnt : ℕ) : ℤ) := by rw [d1,c1,b2 40 (by decide),p2 40 (by decide),h40]
  refine IEnds.storeG (b := c.src2+4*j+2)
    (ESR.addN (ESR.var (by rw [d1,c1]; exact e44)) (ESR.const (W (z := 2) (by omega))) (W (by omega)))
    (ESR.var e28) (by omega) (by simp only [Expr.cost]; omega) fun σ5 e1 e2 e3 => ?_
  refine IEnds.storeG (b := c.src2+4*j+3)
    (ESR.addN (ESR.var (by rw [e1,d1,c1]; exact e44)) (ESR.const (W (z := 3) (by omega))) (W (by omega)))
    (ESR.addN (ESR.var (by rw [e1]; exact e28)) (ESR.var (by rw [e1]; exact e40))
      (le_trans (by exact_mod_cast (show cur+cnt ≤ cur+2*cnt by omega)) hw2))
    (by omega) (by simp only [Expr.cost]; omega) fun σ6 f1 f2 f3 => ?_
  -- the memory after the stores
  have hmem6 : ∀ z, (z < c.src2+4*j ∨ c.src2+4*j+4 ≤ z) → σ6.mem z = σ.mem z := by
    intro z hz
    rw [f3 z (by omega),e3 z (by omega),d3 z (by omega),c3 z (by omega),hm2]
  have hloc6 : ∀ y, y ≠ 44 → y ≠ 45 → σ6.loc y = σ.loc y := fun y h1 h2 => by
    rw [f1,e1,d1,c1,b2 y h2,p2 y h1]
  set rr := insert ((c.src2+4*j+3 : ℕ) : ℤ) (insert ((c.src2+4*j+2 : ℕ) : ℤ)
    (insert ((c.src2+4*j+1 : ℕ) : ℤ) (insert ((c.src2+4*j : ℕ) : ℤ) r))) with hrr
  have hrsub : r ⊆ rr := fun z hz => by simp [hrr,hz]
  -- acc += blk
  refine IEnds.setG (z := ((acc+cnt+6+bits+span : ℕ) : ℤ))
    (ESR.addN (ESR.addN (ESR.addN (ESR.addN (ESR.var (by rw [hloc6 31 (by decide) (by decide)]; exact h31))
      (ESR.var (by rw [hloc6 40 (by decide) (by decide)]; exact h40))
        (le_trans (by exact_mod_cast (show acc+cnt ≤ acc+cnt+6+bits+span by omega)) hw1))
      (ESR.const (W (z := 6) (by omega)))
        (le_trans (by exact_mod_cast (show acc+cnt+6 ≤ acc+cnt+6+bits+span by omega)) hw1))
      (ESR.load (ESR.addN (ESR.var (by rw [hloc6 26 (by decide) (by decide)]; exact g26))
        (ESR.const (W (z := 1) (by omega))) (W (by omega))) (by omega)
        (by rw [hmem6 _ (Or.inl (by omega))]; exact mG1) (hrsub lG1))
        (le_trans (by exact_mod_cast (show acc+cnt+6+bits ≤ acc+cnt+6+bits+span by omega)) hw1))
      (ESR.load (ESR.var (by rw [hloc6 26 (by decide) (by decide)]; exact g26)) (by omega)
        (by rw [hmem6 _ (Or.inl (by omega))]; exact mG) (hrsub lG)) hw1)
    (by simp only [Expr.cost]; omega) fun σ7 g1' g2' g3' => ?_
  refine IEnds.l2vsSetL (z := ((cur+2*cnt : ℕ) : ℤ))
    (ESR.addN (ESR.var (by rw [g2' 28 (by decide),hloc6 28 (by decide) (by decide)]; exact h28))
      (ESR.mulN (ESR.const (W (z := 2) (by omega)))
        (ESR.var (by rw [g2' 40 (by decide),hloc6 40 (by decide) (by decide)]; exact h40))
        (le_trans (by exact_mod_cast (show 2*cnt ≤ cur+2*cnt by omega)) hw2)) hw2)
    (by simp only [Expr.cost]; omega) fun σ8 h1' h2' h3' => ?_
  have hloc8 : ∀ y, y ≠ 44 → y ≠ 45 → y ≠ 31 → y ≠ 28 → σ8.loc y = σ.loc y := fun y a b c' d' => by
    rw [h2' y d',g2' y c',hloc6 y a b]
  have hm8 : σ8.mem = σ6.mem := by rw [h3',g3']
  refine ⟨⟨hRg.of fun y hy _ _ _ _ _ _ _ _ _ _ _ h28' => hloc8 y (by omega) (by omega) (by omega) h28',
    h1',by rw [h2' 31 (by decide)]; exact g1'⟩,hloc8 32 (by decide) (by decide) (by decide) (by decide),
    ?_,fun z hz => by rw [hm8]; exact hmem6 z hz,hrsub,?_⟩
  · intro q hq
    simp only [List.length_cons,List.length_nil] at hq
    rw [hm8]
    match q,hq with
    | 0,_ =>
      simp only [List.getElem_cons_zero,Nat.add_zero]
      rw [f3 _ (by omega),e3 _ (by omega),d3 _ (by omega)]
      exact c2
    | 1,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [f3 _ (by omega),e3 _ (by omega)]
      exact d2
    | 2,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [f3 _ (by omega)]
      exact e2
    | 3,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [f2]
  · intro q h0 h4
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp [hrr]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitListsWalkA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the head of a round

`l2welRoundA_iends`: the plan row of job `j = t-1-i`, the geometry call, `st`, `ob` and the job call,
then the tail `l2welRoundB` (in continuation form). `l2wel_jobOk`: the hypotheses of the per-job
writer from the walk facts.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false


section Acc

variable {Mm k : ℕ} {c : L2welCfg Mm k} {cur acc : ℕ} {σ : State}

theorem L2welRg.l2 (h : L2welRg c cur acc σ) : σ.loc 2 = c.fr := h.1.2.1
theorem L2welRg.l5 (h : L2welRg c cur acc σ) : σ.loc 5 = c.src := h.1.2.2.2.2.1
theorem L2welRg.l6 (h : L2welRg c cur acc σ) : σ.loc 6 = c.w := h.1.2.2.2.2.2.1
theorem L2welRg.l7 (h : L2welRg c cur acc σ) : σ.loc 7 = c.tab := h.1.2.2.2.2.2.2.1
theorem L2welRg.l8 (h : L2welRg c cur acc σ) : σ.loc 8 = c.t := h.1.2.2.2.2.2.2.2.1
theorem L2welRg.l11 (h : L2welRg c cur acc σ) : σ.loc 11 = c.lengths := h.1.2.2.2.2.2.2.2.2.1
theorem L2welRg.l14 (h : L2welRg c cur acc σ) : σ.loc 14 = ((c.n*c.n : ℕ) : ℤ) :=
  h.1.2.2.2.2.2.2.2.2.2.1
theorem L2welRg.l18 (h : L2welRg c cur acc σ) : σ.loc 18 = c.runs := h.1.2.2.2.2.2.2.2.2.2.2.2.1
theorem L2welRg.l21 (h : L2welRg c cur acc σ) : σ.loc 21 = c.S := h.1.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem L2welRg.l26 (h : L2welRg c cur acc σ) : σ.loc 26 = c.G :=
  h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem L2welRg.l30 (h : L2welRg c cur acc σ) : σ.loc 30 = c.P0 :=
  h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem L2welRg.l28 (h : L2welRg c cur acc σ) : σ.loc 28 = cur := h.2.1
theorem L2welRg.l31 (h : L2welRg c cur acc σ) : σ.loc 31 = acc := h.2.2

end Acc

theorem ESR.l2welTo {lim : Limits} {σ : State} {r : Set ℤ} {e : Expr} {z z' : ℤ} (h : ESR lim σ r e z)
    (hz : z = z') : ESR lim σ r e z' := hz ▸ h

theorem L2wejCfg.memR_off (c : L2wejCfg) (μ : ℕ → ℤ) {n e : ℕ} (hn : n = c.nr*c.nc)
    (hoff : c.off = c.req+n) (he : e < n) :
    c.memR μ n (c.req+n+e) = (c.offV (e/c.nc) (e%c.nc) : ℤ) := by
  subst hn
  unfold L2wejCfg.memR L2wejCfg.memO
  rw [if_neg (by omega),if_pos (by omega)]
  congr 3 <;> omega

theorem L2wejCfg.memR_out (c : L2wejCfg) (μ : ℕ → ℤ) {n z : ℕ} (hn : n = c.nr*c.nc)
    (hoff : c.off = c.req+n) (hz : z < c.req ∨ c.req+2*n ≤ z) : c.memR μ n z = μ z := by
  subst hn
  unfold L2wejCfg.memR L2wejCfg.memO
  rw [if_neg (by omega),if_neg (by omega)]

/-- The state after the job call of round `i` (job `j`), from the round start `σ0, r0`. -/
def L2welMid {Mm k : ℕ} (c : L2welCfg Mm k) (E : L2welData) (i j : ℕ) (σ0 : State) (r0 : Set ℤ)
    (σ : State) (r : Set ℤ) : Prop :=
  L2welRg c (c.reqPtr j) (c.accF c.w j) σ ∧ σ.loc 33 = j ∧ σ.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) ∧
  σ.loc 32 = i ∧
  σ.mem c.G = (l2weSpan (c.depF j) : ℤ) ∧ σ.mem (c.G+1) = (l2weBits c.w (c.depF j) : ℤ) ∧
  ((c.G : ℕ) : ℤ) ∈ r ∧ ((c.G+1 : ℕ) : ℤ) ∈ r ∧ r0 ⊆ r ∧
  (∀ z, (z < c.G ∨ c.G+4 ≤ z) → (z < c.reqPtr j ∨ c.reqPtr j+2*(c.nrF j*c.ncF j) ≤ z) →
    σ.mem z = σ0.mem z) ∧
  ∀ e < c.nrF j*c.ncF j, σ.mem (c.reqPtr j+e) = c.reqF c.w E j e ∧
    σ.mem (c.reqPtr j+c.nrF j*c.ncF j+e) = c.offF c.w E j e ∧
    ((c.reqPtr j+e : ℕ) : ℤ) ∈ r ∧ ((c.reqPtr j+c.nrF j*c.ncF j+e : ℕ) : ℤ) ∈ r

/-- The hypotheses of the per-job writer. -/
theorem l2wel_jobOk {lim : Limits} {Mm k : ℕ} {c : L2welCfg Mm k} {E : L2welData} {μ0 : ℕ → ℤ}
    {live0 : Set ℤ} (F : L2welWF lim c E μ0 live0)
    (hpre : ∀ q < c.copies, μ0 (c.fr+q) = E.pre q ∧ ((c.fr+q : ℕ) : ℤ) ∈ live0)
    {j : ℕ} (hj : j < c.t) {μ : ℕ → ℤ} {live : Set ℤ} (hμ : ∀ z < c.G, μ z = μ0 z) (hl : live0 ⊆ live) :
    (c.jcfg c.w E j).Ok lim μ live := by
  have hL := c.L_eq
  have hG : c.G = c.fr+c.copies+1 := rfl
  have hr := c.reqPtr_ge j
  have hoff := c.offPtr_eq j hj
  have hle := c.reqPtr_le j hj
  have hsp := F.hsp
  refine ⟨(F.pos j hj).1,(F.pos j hj).2,F.runs1,F.sw,F.wO,F.wOff j hj,F.wQ j hj,F.wReq j hj,?_,?_,?_,?_,?_⟩
  · show c.reqPtr j+c.nrF j*c.ncF j ≤ lim.space; omega
  · show c.offPtr j+c.nrF j*c.ncF j ≤ lim.space; omega
  · intro a ha
    obtain ⟨h1,h2,h3⟩ := F.rows j hj a ha
    refine ⟨by rw [show (c.jcfg c.w E j).rp+a = E.rp j+a from rfl,hμ (E.rp j+a) (by omega)]; exact h1,hl h2,?_,?_⟩
    · show E.rp j+a < c.reqPtr j; omega
    · show E.rp j+a < c.offPtr j; omega
  · intro b hb
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := F.cols j hj b hb
    refine ⟨by show μ (E.cp j+3*b) = _; rw [hμ (E.cp j+3*b) (by omega)]; exact h1,
      by show μ (E.cp j+3*b+1) = _; rw [hμ (E.cp j+3*b+1) (by omega)]; exact h2,
      by show μ (E.cp j+3*b+2) = _; rw [hμ (E.cp j+3*b+2) (by omega)]; exact h3,hl h4,hl h5,hl h6,?_,?_⟩
    · show E.cp j+3*b+2 < c.reqPtr j; omega
    · show E.cp j+3*b+2 < c.offPtr j; omega
  · intro b hb
    have hc := F.c1lt j hj b hb
    obtain ⟨p1,p2⟩ := hpre _ hc
    obtain ⟨q1,q2⟩ := F.lens _ hc
    have hlen := F.hlen
    refine ⟨by show μ (c.fr+E.c1 j b) = _; rw [hμ (c.fr+E.c1 j b) (by omega)]; exact p1,
      by show μ (c.lengths+E.c1 j b) = _; rw [hμ (c.lengths+E.c1 j b) (by omega)]; exact q1,hl p2,hl q2,?_,?_,?_,?_⟩
    all_goals (simp only [L2welCfg.jcfg]; omega)

theorem l2wel_ob_le {Mm k : ℕ} (c : L2welCfg Mm k) (E : L2welData) (j : ℕ) :
    c.obF c.w j ≤ (c.jcfg c.w E j).offV 0 0 := by
  unfold L2wejCfg.offV; exact Nat.le_add_right_of_le (Nat.le_add_right _ _)

set_option maxHeartbeats 16000000 in
/-- (round head) Steps `33 … 41` (the job call), then the tail in continuation form. -/
theorem l2welRoundA_iends {lim : Limits} {P : Program} {d b : ℕ} {Mm kk : ℕ} (c : L2welCfg Mm kk)
    (E : L2welData) {μ0 : ℕ → ℤ} {live0 : Set ℤ}
    (hb1 : P[b+1]? = some (l2weGeoBody (b+3))) (hb2 : P[b+2]? = some l2wejBody)
    (hb3 : P[b+3]? = some log2Body) (hd : d+1 < lim.depth) (F : L2welWF lim c E μ0 live0)
    (hpre : ∀ q < c.copies, μ0 (c.fr+q) = E.pre q ∧ ((c.fr+q : ℕ) : ℤ) ∈ live0)
    {i j : ℕ} (hi : i < c.t) (hj : j = c.t-1-i) {σ : State} {r : Set ℤ} {T TB : ℕ}
    {Q : State → Set ℤ → Prop}
    (hR : L2welRg c (c.reqPtr j) (c.accF c.w j) σ) (h32 : σ.loc 32 = i)
    (hlive : live0 ⊆ r) (hmem : ∀ z < c.G, σ.mem z = μ0 z)
    (hT : l2weGeoTime (c.depF j)+l2wejTime (c.nrF j) (c.ncF j)+100+TB ≤ T)
    (K : ∀ σa ra, L2welMid c E i j σ r σa ra → IEnds lim P d l2welRoundB σa ra TB Q) :
    IEnds lim P d (l2welRound b) σ r T Q := by
  have hjt : j < c.t := by omega
  have hL := c.L_eq
  have hG : c.G = c.fr+c.copies+1 := rfl
  have hsp := F.hsp
  have htab := F.htab
  have hsw := F.sw
  have hrg := c.reqPtr_ge j
  have hrl := c.reqPtr_le j hjt
  have hoff := c.offPtr_eq j hjt
  have W {z : ℕ} (h : z ≤ lim.space) : (z : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h) hsw
  obtain ⟨r0,r1,r2,r3,r4,r5⟩ := F.row j hjt
  have rl := F.rowL j hjt
  obtain ⟨gr1,gr2,gl1,gl2,gle⟩ := F.grp j hjt
  have hpos := F.pos j hjt
  have hcs := c.cnt_le_sigma j hjt
  have hacc := c.acc_le c.w j hjt
  have hwT := F.wTop
  have hbits := F.bits j hjt
  unfold l2welRound
  -- 33 := t-1-i
  refine IEnds.setG (z := ((c.t-1-i : ℕ) : ℤ)) (ESR.subN (ESR.subN (ESR.var hR.l8)
      (ESR.const (W (z := 1) (by omega))) (by omega) (W (by omega))) (ESR.var h32) (by omega) (W (by omega)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ1 a1 a2 a3 => ?_
  rw [← hj] at a1
  have hR1 := hR.upd (x := 33) (Or.inr (by decide)) a2
  -- 25 := tab+8j
  refine IEnds.setG (ESR.addN (ESR.var hR1.l7) (ESR.mulN (ESR.const (W (z := 8) (by omega)))
      (ESR.var a1) (W (by omega))) (W (z := c.tab+8*j) (by omega)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ2 b1 b2 b3 => ?_
  have hR2 := hR1.upd (x := 25) (Or.inl rfl) b2
  have m2 : σ2.mem = σ.mem := by rw [b3,a3]
  have ld (q : ℕ) (hq : q < 6) : ((c.tab+8*j+q : ℕ) : ℤ) ∈ r := hlive (rl q hq)
  -- the plan row
  refine IEnds.setG (z := ((E.rp j : ℕ) : ℤ)) (ESR.load (ESR.var b1) (by omega)
      (by rw [m2,hmem _ (by omega)]; exact r0) (by simpa using ld 0 (by norm_num)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ3 c1 c2 c3 => ?_
  have hR3 := hR2.upd (x := 34) (Or.inr (by decide)) c2
  have e25 : σ3.loc 25 = ((c.tab+8*j : ℕ) : ℤ) := by rw [c2 25 (by decide),b1]
  have rd (q : ℕ) (hq : q < 6) (σx : State) (hx : σx.loc 25 = ((c.tab+8*j : ℕ) : ℤ)) :
      ESR lim σx r (v 25 +' k q) ((c.tab+8*j+q : ℕ) : ℤ) :=
    ESR.addN (ESR.var hx) (ESR.const (W (z := q) (by omega))) (W (by omega))
  refine IEnds.setG (z := ((c.nrF j : ℕ) : ℤ)) (ESR.load (rd 1 (by norm_num) σ3 e25) (by omega)
      (by rw [c3,m2,hmem _ (by omega)]; exact r1) (ld 1 (by norm_num)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ4 d1 d2 d3 => ?_
  have hR4 := hR3.upd (x := 35) (Or.inr (by decide)) d2
  have e25' : σ4.loc 25 = ((c.tab+8*j : ℕ) : ℤ) := by rw [d2 25 (by decide),e25]
  refine IEnds.setG (z := ((E.cp j : ℕ) : ℤ)) (ESR.load (rd 2 (by norm_num) σ4 e25') (by omega)
      (by rw [d3,c3,m2,hmem _ (by omega)]; exact r2) (ld 2 (by norm_num)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ5 f1 f2 f3 => ?_
  have hR5 := hR4.upd (x := 36) (Or.inr (by decide)) f2
  have e25'' : σ5.loc 25 = ((c.tab+8*j : ℕ) : ℤ) := by rw [f2 25 (by decide),e25']
  refine IEnds.setG (z := ((c.ncF j : ℕ) : ℤ)) (ESR.load (rd 3 (by norm_num) σ5 e25'') (by omega)
      (by rw [f3,d3,c3,m2,hmem _ (by omega)]; exact r3) (ld 3 (by norm_num)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ6 g1 g2 g3 => ?_
  have hR6 := hR5.upd (x := 37) (Or.inr (by decide)) g2
  have e25₃ : σ6.loc 25 = ((c.tab+8*j : ℕ) : ℤ) := by rw [g2 25 (by decide),e25'']
  refine IEnds.setG (z := ((c.depF j : ℕ) : ℤ)) (ESR.load (rd 4 (by norm_num) σ6 e25₃) (by omega)
      (by rw [g3,f3,d3,c3,m2,hmem _ (by omega)]; exact r4) (ld 4 (by norm_num)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ7 h1 h2 h3 => ?_
  have hR7 := hR6.upd (x := 38) (Or.inr (by decide)) h2
  have e25₄ : σ7.loc 25 = ((c.tab+8*j : ℕ) : ℤ) := by rw [h2 25 (by decide),e25₃]
  refine IEnds.setG (z := ((E.gp j : ℕ) : ℤ)) (ESR.load (rd 5 (by norm_num) σ7 e25₄) (by omega)
      (by rw [h3,g3,f3,d3,c3,m2,hmem _ (by omega)]; exact r5) (ld 5 (by norm_num)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ8 k1 k2 k3 => ?_
  have hR8 := hR7.upd (x := 39) (Or.inr (by decide)) k2
  have m8 : σ8.mem = σ.mem := by rw [k3,h3,g3,f3,d3,c3,m2]
  -- registers 33 … 39 at σ8
  have q33 : σ8.loc 33 = j := by
    rw [k2 33 (by decide),h2 33 (by decide),g2 33 (by decide),f2 33 (by decide),d2 33 (by decide),
      c2 33 (by decide),b2 33 (by decide),a1]
  have q34 : σ8.loc 34 = ((E.rp j : ℕ) : ℤ) := by
    rw [k2 34 (by decide),h2 34 (by decide),g2 34 (by decide),f2 34 (by decide),d2 34 (by decide),c1]
  have q35 : σ8.loc 35 = ((c.nrF j : ℕ) : ℤ) := by
    rw [k2 35 (by decide),h2 35 (by decide),g2 35 (by decide),f2 35 (by decide),d1]
  have q36 : σ8.loc 36 = ((E.cp j : ℕ) : ℤ) := by
    rw [k2 36 (by decide),h2 36 (by decide),g2 36 (by decide),f1]
  have q37 : σ8.loc 37 = ((c.ncF j : ℕ) : ℤ) := by rw [k2 37 (by decide),h2 37 (by decide),g1]
  have q38 : σ8.loc 38 = ((c.depF j : ℕ) : ℤ) := by rw [k2 38 (by decide),h1]
  have q39 : σ8.loc 39 = ((E.gp j : ℕ) : ℤ) := k1
  have q32 : σ8.loc 32 = i := by
    rw [k2 32 (by decide),h2 32 (by decide),g2 32 (by decide),f2 32 (by decide),d2 32 (by decide),
      c2 32 (by decide),b2 32 (by decide),a2 32 (by decide),h32]
  clear a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 f1 f2 f3 g1 g2 g3 h1 h2 h3 k1 k2 k3 m2 e25 e25' e25'' e25₃ e25₄
    hR1 hR2 hR3 hR4 hR5 hR6 hR7 rd
  -- 40 := cnt
  refine IEnds.setG (z := ((c.nrF j*c.ncF j : ℕ) : ℤ)) (ESR.mulN (ESR.var q35) (ESR.var q37) (W (by omega)))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ9 n1 n2 n3 => ?_
  have hR9 := hR8.upd (x := 40) (Or.inr (by decide)) n2
  have m9 : σ9.mem = σ.mem := by rw [n3,m8]
  -- the geometry call
  have hGeo := l2weGeo_imeets (P := P) (d := d+1) (entry := b+1) (pLog := b+3) (w := c.w)
    (n := c.depF j) (out := c.G) (μ := σ9.mem) (r := r) hb1 hb3 (F.wGeo j hjt) (by omega) hsw hd
  refine IEnds.callG hGeo (.cons (ESR.var hR9.l6) (.cons (ESR.var (by rw [n2 38 (by decide)]; exact q38))
      (.cons (ESR.var hR9.l26) .nil))) (by omega) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
      fun ret μg rg ⟨⟨mg0,mg1,mg2,mg3,hsame⟩,⟨rsub,rG⟩⟩ σ10 o1 o2 o3 => ?_
  have hR10 := hR9.upd (x := 41) (Or.inr (by decide)) o2
  have mgG : ∀ z, (z < c.G ∨ c.G+4 ≤ z) → μg z = σ.mem z := fun z hz => by
    rw [hsame z hz,m9]
  have mgb : μg (c.G+1) = ((l2weBits c.w (c.depF j) : ℕ) : ℤ) := by
    rw [mg1]; unfold l2weBits; omega
  have rG0 : ((c.G : ℕ) : ℤ) ∈ rg := by simpa using rG 0 (by norm_num)
  have rG1 : ((c.G+1 : ℕ) : ℤ) ∈ rg := rG 1 (by norm_num)
  have rG2 : ((c.G+2 : ℕ) : ℤ) ∈ rg := rG 2 (by norm_num)
  -- 42 := st
  have hst : c.stF c.w j ≤ c.P0+(c.D.map (l2weBlk c.w)).sum := by unfold L2welCfg.stF; omega
  have Wst {z : ℕ} (h : z ≤ c.stF c.w j) : (z : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (h.trans hst)) hwT
  refine IEnds.setG (z := ((c.stF c.w j : ℕ) : ℤ))
    (ESR.addN (ESR.addN (ESR.addN (ESR.addN (ESR.var hR10.l30) (ESR.var hR10.l31)
      (Wst (by unfold L2welCfg.stF; omega))) (ESR.var (by rw [o2 40 (by decide),n1]))
      (Wst (by unfold L2welCfg.stF; omega))) (ESR.const (W (z := 6) (by omega)))
      (Wst (by unfold L2welCfg.stF; omega)))
      (ESR.load (ESR.addN (ESR.var hR10.l26) (ESR.const (W (z := 1) (by omega))) (W (by omega)))
        (by omega) (by rw [o3]; exact mgb) rG1) (Wst le_rfl))
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ11 s1 s2 s3 => ?_
  have hR11 := hR10.upd (x := 42) (Or.inr (by decide)) s2
  -- 43 := ob
  have hob : ((c.obF c.w j : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast l2wel_ob_le c E j) (F.wOff j hjt 0 hpos.1 0 hpos.2)
  refine IEnds.setG (z := ((c.obF c.w j : ℕ) : ℤ))
    (ESR.addN (ESR.var s1) (ESR.load (ESR.addN (ESR.var hR11.l26) (ESR.const (W (z := 2) (by omega)))
      (W (by omega))) (by omega) (by rw [s3,o3]; exact mg2) rG2) hob)
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ12 t1 t2 t3 => ?_
  have hR12 := hR11.upd (x := 43) (Or.inr (by decide)) t2
  have m12 : σ12.mem = μg := by rw [t3,s3,o3]
  have k12 : ∀ y, y ≠ 41 → y ≠ 42 → y ≠ 43 → σ12.loc y = σ9.loc y := fun y a b' c' => by
    rw [t2 y c',s2 y b',o2 y a]
  -- the job call
  have hμ : ∀ z < c.G, σ12.mem z = μ0 z := fun z hz => by
    rw [m12,mgG z (Or.inl hz),hmem z hz]
  have ok := l2wel_jobOk F hpre hjt hμ (hlive.trans rsub)
  have hJob := l2wej_imeets (P := P) (d := d+1) hb2 ok
  have v9 (y : ℕ) (z : ℤ) (h41 : y ≠ 41) (h42 : y ≠ 42) (h43 : y ≠ 43) (h40 : y ≠ 40) (h : σ8.loc y = z) :
      ESR lim σ12 rg (v y) z := ESR.var (by rw [k12 y h41 h42 h43,n2 y h40]; exact h)
  have mrun : σ12.mem (E.gp j+4) = ((E.run j : ℕ) : ℤ) := by rw [hμ _ (by omega)]; exact gr1
  have mside : σ12.mem (E.gp j+5) = ((E.side j : ℕ) : ℤ) := by rw [hμ _ (by omega)]; exact gr2
  have e39 : σ12.loc 39 = ((E.gp j : ℕ) : ℤ) := by rw [k12 39 (by decide) (by decide) (by decide),n2 39 (by decide),q39]
  have e28 := hR12.l28
  have e40 : σ12.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) := by
    rw [k12 40 (by decide) (by decide) (by decide),n1]
  have hJT : l2wejTime (c.jcfg c.w E j).nr (c.jcfg c.w E j).nc = l2wejTime (c.nrF j) (c.ncF j) := rfl
  refine IEnds.callG hJob
    (.cons (ESR.var e28) (.cons (ESR.l2welTo (ESR.addN (ESR.var e28) (ESR.var e40) (W (by omega)))
      (by rw [show (c.jcfg c.w E j).off = c.offPtr j from rfl,hoff])) (.cons (ESR.var t1) (.cons (v9 34 _ (by decide) (by decide) (by decide) (by decide) q34)
      (.cons (v9 35 _ (by decide) (by decide) (by decide) (by decide) q35)
      (.cons (v9 36 _ (by decide) (by decide) (by decide) (by decide) q36)
      (.cons (v9 37 _ (by decide) (by decide) (by decide) (by decide) q37)
      (.cons (ESR.load (ESR.addN (ESR.var e39) (ESR.const (W (z := 4) (by omega))) (W (by omega)))
        (by omega) mrun (rsub (hlive gl1)))
      (.cons (ESR.load (ESR.addN (ESR.var e39) (ESR.const (W (z := 5) (by omega))) (W (by omega)))
        (by omega) mside (rsub (hlive gl2)))
      (.cons (ESR.var hR12.l14) (.cons (ESR.var hR12.l18) (.cons (ESR.var hR12.l21)
      (.cons (ESR.var hR12.l11) (.cons (ESR.var hR12.l2) .nil))))))))))))))
    (by omega) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
    fun ret μj rj ⟨hμj,hsub,hlj⟩ σ13 u1 u2 u3 => ?_
  refine (K σ13 rj ?_).mono (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
    (fun _ _ h => h)
  have hR13 := hR12.upd (x := 41) (Or.inr (by decide)) u2
  have hn : c.nrF j*c.ncF j = (c.jcfg c.w E j).nr*(c.jcfg c.w E j).nc := rfl
  have hoffJ : (c.jcfg c.w E j).off = (c.jcfg c.w E j).req+c.nrF j*c.ncF j := hoff
  have k13 : ∀ y, y ≠ 41 → y ≠ 42 → y ≠ 43 → σ13.loc y = σ9.loc y := fun y a b' c' => by
    rw [u2 y a,k12 y a b' c']
  refine ⟨hR13,by rw [k13 33 (by decide) (by decide) (by decide),n2 33 (by decide),q33],
    by rw [k13 40 (by decide) (by decide) (by decide),n1],
    by rw [k13 32 (by decide) (by decide) (by decide),n2 32 (by decide),q32],
    ?_,?_,hsub rG0,hsub rG1,rsub.trans hsub,?_,?_⟩
  · rw [u3,hμj,← hn,L2wejCfg.memR_out (n := c.nrF j*c.ncF j) _ _ rfl hoffJ (Or.inl (show c.G < c.reqPtr j by omega)),m12]; exact mg0
  · rw [u3,hμj,← hn,L2wejCfg.memR_out (n := c.nrF j*c.ncF j) _ _ rfl hoffJ (Or.inl (show c.G+1 < c.reqPtr j by omega)),m12]; exact mgb
  · intro z hz1 hz2
    rw [u3,hμj,← hn,L2wejCfg.memR_out (n := c.nrF j*c.ncF j) _ _ rfl hoffJ hz2,m12]; exact mgG z hz1
  · intro e he
    obtain ⟨l1,l2⟩ := hlj e he
    refine ⟨?_,?_,l1,?_⟩
    · rw [u3,hμj,← hn]; exact L2wejCfg.memR_at (n := c.nrF j*c.ncF j) _ _ he
    · rw [u3,hμj,← hn]; exact L2wejCfg.memR_off (n := c.nrF j*c.ncF j) _ _ rfl hoffJ he
    · have : (c.jcfg c.w E j).off+e = c.reqPtr j+c.nrF j*c.ncF j+e := by rw [hoffJ]; rfl
      rw [← this]; exact l2

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitListsWalkRound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: one round of the walk

`l2welRound_iends_done`: the head (`l2welRoundA_iends`), the tail (`l2welRoundB_iends`), and the
invariant step.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 8000000 in
theorem l2welRound_iends_done : type_of% @l2welRound_iends := by
  intro lim P d b Mm kk c E μ0 live0 hb1 hb2 hb3 hd F hpre i hi σ r h32 hI
  obtain ⟨j,hjdef⟩ : ∃ j, j = c.t-1-i := ⟨_,rfl⟩
  rw [← hjdef]
  have hjt : j < c.t := by omega
  obtain ⟨hRegs,h28,h31,hl0,hfr,hjobs⟩ := hI
  have htj : c.t-i = j+1 := by omega
  rw [htj] at h28 h31 hfr hjobs
  have hR : L2welRg c (c.reqPtr j) (c.accF c.w j) σ := ⟨hRegs,h28,h31⟩
  have hL := c.L_eq
  have hG : c.G = c.fr+c.copies+1 := rfl
  have hS2 : c.src2 = c.G+4 := rfl
  have hsp := F.hsp
  have hsrc := F.hsrc
  have hsw := F.sw
  have hrg := c.reqPtr_ge j
  have hrl := c.reqPtr_le j hjt
  have hre := c.reqPtr_end j hjt
  have hoff := c.offPtr_eq j hjt
  have hbd := c.blk_drop c.w j hjt
  have hacc := c.acc_le c.w j hjt
  have hwT := F.wTop
  have hmem : ∀ z < c.G, σ.mem z = μ0 z := fun z hz => hfr z (Or.inl hz) (Or.inl (by omega))
  refine l2welRoundA_iends c E hb1 hb2 hb3 hd F hpre hi hjdef hR h32 hl0 hmem (TB := 60)
    (by unfold l2welRoundTime; omega) ?_
  intro σa ra hM
  obtain ⟨hRa,a33,a40,a32,aG,aG1,lG,lG1,rsub,afr,alists⟩ := hM
  have hma : ∀ z < c.G, σa.mem z = μ0 z := fun z hz => by
    rw [afr z (Or.inl hz) (Or.inl (by omega)),hmem z hz]
  refine (l2welRoundB_iends c (a0 := μ0 (c.src+4*j)) (a1 := μ0 (c.src+4*j+1)) hRa a33 a40
    (hma _ (by omega)) (hma _ (by omega)) (rsub (hl0 (F.srcL j hjt).1)) (rsub (hl0 (F.srcL j hjt).2))
    aG aG1 lG lG1 (by omega) (by omega)
    (le_trans (by exact_mod_cast (show c.accF c.w j+c.nrF j*c.ncF j+6+l2weBits c.w (c.depF j)+
      l2weSpan (c.depF j) ≤ c.P0+(c.D.map (l2weBlk c.w)).sum by omega)) hwT)
    (le_trans (by exact_mod_cast (show c.reqPtr j+2*(c.nrF j*c.ncF j) ≤ lim.space by omega)) hsw)
    hsw le_rfl).mono le_rfl ?_
  rintro σb rb ⟨hRb,b32,bseg,bfr,bsub,bspan⟩
  refine ⟨by rw [b32,a32],?_⟩
  have ht1 : c.t-(i+1) = j := by omega
  unfold L2welInv
  rw [ht1]
  obtain ⟨hRg',b28,b31⟩ := hRb
  refine ⟨hRg',by rw [b28,hre],by rw [b31,hbd]; push_cast; ring,hl0.trans (rsub.trans bsub),?_,?_⟩
  · intro z hz1 hz2
    have e1 : c.L+2*((c.D.drop j).map l2weCnt).sum = c.reqPtr j+2*(c.nrF j*c.ncF j) := hre.symm
    rw [e1] at hz1
    rw [bfr z (by omega),afr z (by omega) (by omega)]
    exact hfr z (by have : c.reqPtr j = c.L+2*((c.D.drop (j+1)).map l2weCnt).sum := rfl; omega) hz2
  · intro j' hj' hj't
    rcases Nat.eq_or_lt_of_le hj' with rfl|hlt
    · have hc := c.cnt_eq j hj't
      refine ⟨?_,bspan,?_,?_,?_⟩
      · intro q hq
        rw [bseg q (by simpa using hq)]
        simp only [List.length_cons,List.length_nil] at hq
        match q,hq with
        | 0,_ => rfl
        | 1,_ => rfl
        | 2,_ => rfl
        | 3,_ => simp only [List.getElem_cons_succ,List.getElem_cons_zero]; rw [hoff]
      · rw [hc]; intro q h0 h1
        have := (alists q.toNat (by omega)).2.2.1
        rw [show ((c.reqPtr j : ℕ) : ℤ)+q = ((c.reqPtr j+q.toNat : ℕ) : ℤ) by push_cast; omega]
        exact bsub this
      · rw [hc]; intro q h0 h1
        have := (alists q.toNat (by omega)).2.2.2
        rw [show ((c.offPtr j : ℕ) : ℤ)+q = ((c.reqPtr j+c.nrF j*c.ncF j+q.toNat : ℕ) : ℤ) by
          rw [hoff]; push_cast; omega]
        exact bsub this
      · rw [hc]; intro e he
        obtain ⟨v1,v2,-,-⟩ := alists e he
        refine ⟨by rw [bfr _ (by omega)]; exact v1,?_⟩
        rw [hoff,bfr _ (by omega)]; exact v2
    · obtain ⟨s1,s2,s3,s4,s5⟩ := hjobs j' (by omega) hj't
      have hlt' := c.reqPtr_lt hlt hj't
      have hc := c.cnt_eq j' hj't
      have hoff' := c.offPtr_eq j' hj't
      have hrg' := c.reqPtr_ge j'
      refine ⟨?_,fun q h0 h1 => bsub (rsub (s2 q h0 h1)),fun q h0 h1 => bsub (rsub (s3 q h0 h1)),
        fun q h0 h1 => bsub (rsub (s4 q h0 h1)),?_⟩
      · intro q hq
        have hq4 : q < 4 := by simpa using hq
        rw [bfr _ (by omega),afr _ (by omega) (by omega)]
        exact s1 q hq
      · intro e he
        rw [hc] at he
        obtain ⟨v1,v2⟩ := s5 e (by rw [hc]; exact he)
        refine ⟨?_,?_⟩
        · rw [bfr _ (by omega),afr _ (by omega) (by omega)]; exact v1
        · rw [bfr _ (by omega),afr _ (by omega) (by omega)]; exact v2

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2welRound_iends_done

end

/-! ### merged from `FrontierL2_Build_EmitListsWalkLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the walk over the jobs

`l2welWalk_iends_done`: the `for 32 < t` loop of `l2welRound_iends_done`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem l2welWalk_iends_done : type_of% @l2welWalk_iends := by
  intro lim P d b Mm kk c E μ0 live0 hb1 hb2 hb3 hd F hpre σ r hI
  have hts := c.t_le_sigma
  have hsp := F.hsp
  have hL := c.L_eq
  have hsw := F.sw
  refine IEnds.forVar (fun j σ r => L2welInv c c.w μ0 live0 (c.offF c.w E) (c.reqF c.w E) j σ r) c.t
    (fun j => l2welRoundTime c (c.t-1-j)) (hI.upd32 0) ?_ (fun σ r h h' => h') ?_
    (le_trans (by exact_mod_cast (show c.t ≤ lim.space by omega)) hsw) ?_
  · intro j σ r hj h32 hJ
    refine (l2welRound_iends_done c E hb1 hb2 hb3 hd F hpre hj h32 hJ).mono le_rfl ?_
    rintro σ' r' ⟨e32,hJ'⟩
    exact ⟨e32,hJ'.upd32 _⟩
  · rintro j σ r hj h32 ⟨hR,-⟩
    exact ⟨trivial,by simp [Expr.val,hR.2.2.2.2.2.2.2.1],trivial⟩
  · have e := Finset.sum_range_reflect (fun j => l2welRoundTime c j+8) c.t
    simp only [Expr.cost] at e ⊢
    unfold l2welWalkTime
    rw [← e]
    have : ∀ j ∈ Finset.range c.t, 1+l2welRoundTime c (c.t-1-j)+7 = l2welRoundTime c (c.t-1-j)+8 :=
      fun j _ => by omega
    rw [Finset.sum_congr rfl this]

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2welWalk_iends_done

end

/-! ### merged from `FrontierL2_Build_EmitListsWalkRec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the record

`l2welRec_iends_done`: the eight stores of the record `[r'+8, pr, bt, lay, B, lt, src'', w]` at
`r' = L+2σ`, then `0 := r'`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 4000000 in
/-- `l2welRec_iends` without the (unused) bound on `w`. -/
theorem l2welRec_iends' {lim : Limits} {P : Program} {d : ℕ} {Mm kk : ℕ} (c : L2welCfg Mm kk)
    {σ : State} {r : Set ℤ} {bt B lt : ℤ} (hR : c.Regs σ) (h28 : σ.loc 28 = ((c.L+2*c.sigma : ℕ) : ℤ))
    (m2 : σ.mem (c.r+2) = bt) (m4 : σ.mem (c.r+4) = B) (m5 : σ.mem (c.r+5) = lt)
    (l2 : ((c.r+2 : ℕ) : ℤ) ∈ r) (l4 : ((c.r+4 : ℕ) : ℤ) ∈ r) (l5 : ((c.r+5 : ℕ) : ℤ) ∈ r)
    (hr : c.r+8 ≤ c.fr) (hfr : c.fr ≤ c.L) (hsp : c.L+2*c.sigma+8 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d l2welRec σ r 100 fun σ' r' =>
      σ'.loc 0 = ((c.L+2*c.sigma : ℕ) : ℤ) ∧
      Seg σ'.mem (c.L+2*c.sigma) [((c.L+2*c.sigma+8 : ℕ) : ℤ),(c.pr : ℤ),bt,(c.lay : ℤ),B,lt,
        (c.src2 : ℤ),(c.w : ℤ)] ∧
      oracleLightDenseSpan r' (c.L+2*c.sigma) 8 ∧
      (∀ z, (z < c.L+2*c.sigma ∨ c.L+2*c.sigma+8 ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' := by
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8,g11,g14,g17,g18,g21,g22,g26,g27,g29,g30⟩ := hR
  have hL := c.L_eq
  have hG : c.G = c.fr+c.copies+1 := rfl
  have hS2 : c.src2 = c.G+4 := rfl
  have W {z : ℕ} (h : z ≤ lim.space) : (z : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h) hsw
  have hb0 : ∃ b0, b0 = c.L+2*c.sigma := ⟨_,rfl⟩
  obtain ⟨b0,hb0⟩ := hb0
  rw [← hb0] at h28 ⊢
  have A (σx : State) (hx : σx.loc = σ.loc) (rx : Set ℤ) (q : ℕ) (hq : q ≤ 8) :
      ESR lim σx rx (v 28 +' k q) ((b0+q : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by rw [hx]; exact h28)) (ESR.const (W (by omega))) (W (by omega))
  have Ld (σx : State) (hx : σx.loc = σ.loc) (rx : Set ℤ) (hrx : r ⊆ rx)
      (hm : ∀ z < b0, σx.mem z = σ.mem z) (q : ℕ) (hq : q < 8) (wv : ℤ) (hw : σ.mem (c.r+q) = wv)
      (hlq : ((c.r+q : ℕ) : ℤ) ∈ r) : ESR lim σx rx (M (v 1 +' k q)) wv :=
    ESR.load (ESR.addN (ESR.var (by rw [hx]; exact g1)) (ESR.const (W (by omega))) (W (by omega)))
      (by omega) (by rw [hm _ (by omega)]; exact hw) (hrx hlq)
  have Vr (σx : State) (hx : σx.loc = σ.loc) (rx : Set ℤ) (y : ℕ) (z : ℤ) (h : σ.loc y = z) :
      ESR lim σx rx (v y) z := ESR.var (by rw [hx]; exact h)
  unfold l2welRec
  -- 0
  refine IEnds.storeG (b := b0) (ESR.var h28) (A σ rfl r 8 le_rfl) (by omega)
    (by simp only [Expr.cost]; omega) fun σ1 a1 a2 a3 => ?_
  have k1 : ∀ z < b0, σ1.mem z = σ.mem z := fun z hz => a3 z (by omega)
  -- 1
  refine IEnds.storeG (b := b0+1) (A σ1 a1 _ 1 (by omega)) (Vr σ1 a1 _ 3 _ g3) (by omega)
    (by simp only [Expr.cost]; omega) fun σ2 b1 b2 b3 => ?_
  have x2 : σ2.loc = σ.loc := b1.trans a1
  have k2 : ∀ z < b0, σ2.mem z = σ.mem z := fun z hz => by rw [b3 z (by omega),k1 z hz]
  -- 2
  refine IEnds.storeG (b := b0+2) (A σ2 x2 _ 2 (by omega))
    (Ld σ2 x2 _ (fun z h => by simp [h]) k2 2 (by omega) bt m2 l2) (by omega)
    (by simp only [Expr.cost]; omega) fun σ3 c1 c2 c3 => ?_
  have x3 : σ3.loc = σ.loc := c1.trans x2
  have k3 : ∀ z < b0, σ3.mem z = σ.mem z := fun z hz => by rw [c3 z (by omega),k2 z hz]
  -- 3
  refine IEnds.storeG (b := b0+3) (A σ3 x3 _ 3 (by omega)) (Vr σ3 x3 _ 4 _ g4) (by omega)
    (by simp only [Expr.cost]; omega) fun σ4 d1 d2 d3 => ?_
  have x4 : σ4.loc = σ.loc := d1.trans x3
  have k4 : ∀ z < b0, σ4.mem z = σ.mem z := fun z hz => by rw [d3 z (by omega),k3 z hz]
  -- 4
  refine IEnds.storeG (b := b0+4) (A σ4 x4 _ 4 (by omega))
    (Ld σ4 x4 _ (fun z h => by simp [h]) k4 4 (by omega) B m4 l4) (by omega)
    (by simp only [Expr.cost]; omega) fun σ5 e1 e2 e3 => ?_
  have x5 : σ5.loc = σ.loc := e1.trans x4
  have k5 : ∀ z < b0, σ5.mem z = σ.mem z := fun z hz => by rw [e3 z (by omega),k4 z hz]
  -- 5
  refine IEnds.storeG (b := b0+5) (A σ5 x5 _ 5 (by omega))
    (Ld σ5 x5 _ (fun z h => by simp [h]) k5 5 (by omega) lt m5 l5) (by omega)
    (by simp only [Expr.cost]; omega) fun σ6 f1 f2 f3 => ?_
  have x6 : σ6.loc = σ.loc := f1.trans x5
  -- 6
  refine IEnds.storeG (b := b0+6) (A σ6 x6 _ 6 (by omega)) (Vr σ6 x6 _ 27 _ g27) (by omega)
    (by simp only [Expr.cost]; omega) fun σ7 h1 h2 h3 => ?_
  have x7 : σ7.loc = σ.loc := h1.trans x6
  -- 7
  refine IEnds.storeG (b := b0+7) (A σ7 x7 _ 7 (by omega)) (Vr σ7 x7 _ 6 _ g6) (by omega)
    (by simp only [Expr.cost]; omega) fun σ8 i1 i2 i3 => ?_
  have x8 : σ8.loc = σ.loc := i1.trans x7
  refine IEnds.l2vsSetL (x := 0) (Vr σ8 x8 _ 28 _ h28) (by simp only [Expr.cost]; omega)
    fun σ9 j1 j2 j3 => ?_
  refine ⟨j1,?_,?_,?_,fun z hz => by simp [hz]⟩
  · intro q hq
    simp only [List.length_cons,List.length_nil] at hq
    rw [j3]
    match q,hq with
    | 0,_ =>
      simp only [List.getElem_cons_zero,Nat.add_zero]
      rw [i3 _ (by omega),h3 _ (by omega),f3 _ (by omega),e3 _ (by omega),d3 _ (by omega),
        c3 _ (by omega),b3 _ (by omega)]; exact a2
    | 1,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [i3 _ (by omega),h3 _ (by omega),f3 _ (by omega),e3 _ (by omega),d3 _ (by omega),
        c3 _ (by omega)]; exact b2
    | 2,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [i3 _ (by omega),h3 _ (by omega),f3 _ (by omega),e3 _ (by omega),d3 _ (by omega)]; exact c2
    | 3,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [i3 _ (by omega),h3 _ (by omega),f3 _ (by omega),e3 _ (by omega)]; exact d2
    | 4,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [i3 _ (by omega),h3 _ (by omega),f3 _ (by omega)]; exact e2
    | 5,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [i3 _ (by omega),h3 _ (by omega)]; exact f2
    | 6,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      rw [i3 _ (by omega)]; exact h2
    | 7,_ =>
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      exact i2
  · intro q h0 h8
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [Set.mem_insert_iff]; push_cast [hb0]; omega)
  · intro z hz
    rw [j3,i3 _ (by omega),h3 _ (by omega),f3 _ (by omega),e3 _ (by omega),d3 _ (by omega),
      c3 _ (by omega),b3 _ (by omega),a3 _ (by omega)]

theorem l2welRec_iends_done : type_of% @l2welRec_iends := by
  intro lim P d Mm kk c σ r bt B lt hR h28 m2 m4 m5 l2 l4 l5 hr hfr hsp hsw hww
  exact l2welRec_iends' c hR h28 m2 m4 m5 l2 l4 l5 hr hfr hsp hsw

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2welRec_iends_done

end

/-! ### merged from `FrontierL2_Build_EmitListsWalkBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the body

`l2welBody_iends_done`: the prelude (`l2welPre_iends`), the walk (`l2welWalk_iends_done`) and the
record (`l2welRec_iends'`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- The well-formedness facts only read memory below `fr`. -/
theorem L2welWF.transport {lim : Limits} {Mm k : ℕ} {c : L2welCfg Mm k} {E : L2welData}
    {μ μ' : ℕ → ℤ} {live live' : Set ℤ} (F : L2welWF lim c E μ live)
    (hμ : ∀ z < c.fr, μ' z = μ z) (hl : live ⊆ live') : L2welWF lim c E μ' live' := by
  have htab := F.htab
  have hlen := F.hlen
  refine ⟨fun j hj => ?_,fun j hj q hq => hl (F.rowL j hj q hq),htab,fun j hj => ?_,
    fun j hj => ⟨hl (F.srcL j hj).1,hl (F.srcL j hj).2⟩,F.hsrc,fun j hj a ha => ?_,fun j hj b hb => ?_,
    F.c1lt,fun q hq => ?_,hlen,F.pos,F.runs1,F.sw,F.wO,F.bits,F.wGeo,F.wTop,F.wOff,F.wQ,F.wReq,F.hsp⟩
  · obtain ⟨a0,a1,a2,a3,a4,a5⟩ := F.row j hj
    exact ⟨by rw [hμ _ (by omega)]; exact a0,by rw [hμ _ (by omega)]; exact a1,
      by rw [hμ _ (by omega)]; exact a2,by rw [hμ _ (by omega)]; exact a3,
      by rw [hμ _ (by omega)]; exact a4,by rw [hμ _ (by omega)]; exact a5⟩
  · obtain ⟨g0,g1,g2,g3,g4⟩ := F.grp j hj
    exact ⟨by rw [hμ _ (by omega)]; exact g0,by rw [hμ _ (by omega)]; exact g1,hl g2,hl g3,g4⟩
  · obtain ⟨a0,a1,a2⟩ := F.rows j hj a ha
    exact ⟨by rw [hμ _ a2]; exact a0,hl a1,a2⟩
  · obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := F.cols j hj b hb
    exact ⟨by rw [hμ _ (by omega)]; exact b0,by rw [hμ _ (by omega)]; exact b1,
      by rw [hμ _ (by omega)]; exact b2,hl b3,hl b4,hl b5,b6⟩
  · obtain ⟨q0,q1⟩ := F.lens q hq
    exact ⟨by rw [hμ _ (by omega)]; exact q0,hl q1⟩

set_option maxHeartbeats 8000000 in
theorem l2welBody_iends_done : type_of% @l2welBody_iends := by
  intro lim P d b σ r Mm kk c E s p lo K hb1 hb2 hb3 hb4 hb5 hd I F hpre l2 l4 l5
  have hr8 := I.hr8
  have hL := c.L_eq
  have hG : c.G = c.fr+c.copies+1 := rfl
  have hS2 : c.src2 = c.G+4 := rfl
  have hsp := F.hsp
  have hsw := F.sw
  have hsrc := F.hsrc
  unfold l2welBody l2welBodyTime
  refine IEnds.seq (l2welPreTime c K) (l2welPre_iends c hb4 hb5 (by omega) I) ?_ (by omega)
  rintro σ1 r1 ⟨hR1,p28,p31,ptab,pfr,psub,plive⟩
  have F1 : L2welWF lim c E σ1.mem r1 := F.transport (fun z hz => pfr z (Or.inl hz)) psub
  have hpre1 : ∀ q < c.copies, σ1.mem (c.fr+q) = E.pre q ∧ ((c.fr+q : ℕ) : ℤ) ∈ r1 :=
    fun q hq => ⟨by rw [ptab q hq.le,hpre q hq.le],plive q hq.le⟩
  have hdl : c.D.drop c.t = [] := List.drop_length
  have hI0 : L2welInv c c.w σ1.mem r1 (c.offF c.w E) (c.reqF c.w E) 0 σ1 r1 := by
    refine ⟨hR1,?_,?_,subset_rfl,fun z _ _ => rfl,fun j hj hjt => absurd hjt (by omega)⟩
    · rw [Nat.sub_zero,hdl]; simpa using p28
    · rw [Nat.sub_zero,hdl]; simpa using p31
  refine IEnds.seq (l2welWalkTime c) (l2welWalk_iends_done c E hb1 hb2 hb3 hd F1 hpre1 hI0) ?_
    (by omega)
  rintro σ2 r2 ⟨hR2,q28,q31,qsub,qfr,qjobs⟩
  rw [Nat.sub_self,List.drop_zero] at q28 qfr
  have k2 : ∀ z < c.fr, σ2.mem z = σ.mem z := fun z hz => by
    rw [qfr z (Or.inl (by omega)) (Or.inl (by omega)),pfr z (Or.inl hz)]
  refine (l2welRec_iends' c (bt := σ.mem (c.r+2)) (B := σ.mem (c.r+4)) (lt := σ.mem (c.r+5)) hR2 q28
    (k2 _ (by omega)) (k2 _ (by omega)) (k2 _ (by omega)) (qsub (psub l2)) (qsub (psub l4))
    (qsub (psub l5)) hr8 (by omega) hsp hsw).mono (by omega) ?_
  rintro σ3 r3 ⟨e0,eseg,espan,efr,esub⟩
  refine ⟨e0,eseg,espan,fun z hz => by rw [efr z (Or.inl (by omega)),k2 z hz],
    psub.trans (qsub.trans esub),fun j hj => ?_⟩
  obtain ⟨s1,s2,s3,s4,s5⟩ := qjobs j (by omega) hj
  have hc := c.cnt_eq j hj
  have hrl := c.reqPtr_le j hj
  have hrg := c.reqPtr_ge j
  have hoff := c.offPtr_eq j hj
  rw [hc] at s3 s4 s5
  refine ⟨?_,fun q h0 h1 => esub (s2 q h0 h1),fun q h0 h1 => esub (s3 q h0 h1),
    fun q h0 h1 => esub (s4 q h0 h1),fun e he => ?_⟩
  · intro q hq
    have hq4 : q < 4 := by simpa using hq
    rw [efr _ (Or.inl (by omega)),s1 q hq,pfr _ (Or.inl (by omega)),pfr _ (Or.inl (by omega))]
  · obtain ⟨v1,v2⟩ := s5 e he
    exact ⟨by rw [efr _ (Or.inl (by omega))]; exact v1,by rw [efr _ (Or.inl (by omega))]; exact v2⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2welBody_iends_done

end

/-! ### merged from `FrontierL2_Build_IPairsDec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, pairs: the keys, the side decoder and one pair
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wp_bnat (j : ℕ) (hj : j < 2) : ((if decide (j = 1) then 1 else 0 : ℕ) : ℤ) = j ∧
    (if decide (j = 1) then 1 else 0 : ℤ) = j := by
  interval_cases j <;> simp

theorem l2wp_tau_eq (kk j5 j6 j7 : ℕ) (h5 : j5 < 2) (h6 : j6 < 2) :
    l2wTau kk (decide (j5 = 1)) (decide (j6 = 1)) j7 = j7+kk*(j6+2*j5) := by
  interval_cases j5 <;> interval_cases j6 <;> simp [l2wTau]

theorem l2wp_tau_lt (kk : ℕ) (sd opp : Bool) (st : ℕ) (h : st < kk) :
    l2wTau kk sd opp st < 4*kk := by
  cases sd <;> cases opp <;> simp [l2wTau] <;> omega

theorem l2wp_tau_inj (kk : ℕ) (sd opp sd' opp' : Bool) (st st' : ℕ) (h : st < kk) (h' : st' < kk)
    (he : l2wTau kk sd opp st = l2wTau kk sd' opp' st') : sd = sd' ∧ opp = opp' ∧ st = st' := by
  cases sd <;> cases opp <;> cases sd' <;> cases opp' <;> simp [l2wTau] at he ⊢ <;> omega

/-- Frames of the decoder writes. -/
theorem L2wpCfg.out_of {c : L2wpCfg} {sd : Bool} {rw y dst L : ℕ} (h : ¬ c.DecW sd rw y)
    (hreg : dst ≤ y → y < dst+L → c.DecW sd rw y) : Outside dst L y := by
  unfold Outside; by_contra hc; push_neg at hc; exact h (hreg hc.1 hc.2)

theorem L2wpCfg.decW_A (c : L2wpCfg) (sd : Bool) (rw y : ℕ) (h1 : c.A1+c.sk sd ≤ y)
    (h2 : y < c.A1+c.sk sd+c.G.k) : c.DecW sd rw y := Or.inr (Or.inr (Or.inl ⟨h1,h2⟩))

theorem L2wpCfg.decW_A' (c : L2wpCfg) (sd : Bool) (rw y : ℕ)
    (h1 : c.A1+(if sd then c.G.k else 2*c.G.k) ≤ y)
    (h2 : y < c.A1+(if sd then c.G.k else 2*c.G.k)+c.G.k) : c.DecW sd rw y := by
  cases sd
  · simp only [Bool.false_eq_true,if_false] at h1 h2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h1,by omega⟩)))
  · exact c.decW_A true rw y (by simpa [L2wpCfg.sk] using h1) (by simpa [L2wpCfg.sk] using h2)

theorem L2wpCfg.decW_B (c : L2wpCfg) (sd : Bool) (rw y : ℕ) (h1 : c.B2+c.sk sd ≤ y)
    (h2 : y < c.B2+c.sk sd+c.G.k) : c.DecW sd rw y :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2⟩))))

theorem L2wpCfg.decW_M (c : L2wpCfg) (sd : Bool) (rw y : ℕ) (h1 : c.MB+c.sW sd ≤ y)
    (h2 : y < c.MB+c.sW sd+c.G.W) : c.DecW sd rw y :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2⟩)))))

theorem L2wpCfg.decW_C (c : L2wpCfg) (sd : Bool) (rw y : ℕ) (h1 : c.CB+c.sk sd ≤ y)
    (h2 : y < c.CB+c.sk sd+c.G.k) : c.DecW sd rw y :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1,h2⟩)))))

/-- The read memory survives writes at or above `A1`. -/
theorem L2wpCfg.Mem.mono {lim : Limits} {c : L2wpCfg} (ok : c.Ok lim) {μ μ' : ℕ → ℤ}
    {r r' : Set ℤ} (h : c.Mem μ r) (hμ : ∀ y < c.A1, μ' y = μ y) (hr : r ⊆ r') : c.Mem μ' r' := by
  obtain ⟨e1,-⟩ := c.lay
  have h1 := ok.srt
  have h2 := ok.xi
  refine ⟨fun t ht => ⟨by rw [hμ _ (by omega)]; exact (h.1 t ht).1,hr (h.1 t ht).2⟩,
    fun i hi j hj => ⟨?_,hr (h.2.1 i hi j hj).2⟩,
    fun b hb => ⟨by rw [hμ _ (by omega)]; exact (h.2.2.1 b hb).1,hr (h.2.2.1 b hb).2⟩,
    fun q hq => hr (h.2.2.2 q hq)⟩
  have : (i+1)*c.G.W ≤ c.G.k*c.G.W := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul,Nat.one_mul] at this
  rw [hμ _ (by omega)]; exact (h.2.1 i hi j hj).1

theorem L2wpGeo.cols_getD_lt (G : L2wpGeo) (m t : ℕ) (ht : t < (G.cols m).length) :
    (G.cols m).getD t 0 < G.W := by
  rw [List.getD_eq_getElem _ _ ht]
  have := List.getElem_mem ht
  simp only [L2wpGeo.cols,List.mem_filter,List.mem_reverse,List.mem_range] at this
  exact this.1

theorem L2wpCfg.decW_false (c : L2wpCfg) (rw y : ℕ) : c.DecW false rw y ↔
    (y = rw ∨ y = rw+2 ∨ (c.A1 ≤ y ∧ y < c.A1+c.G.k) ∨ (c.A1+2*c.G.k ≤ y ∧ y < c.A1+3*c.G.k) ∨
      (c.B2 ≤ y ∧ y < c.B2+c.G.k) ∨ (c.MB ≤ y ∧ y < c.MB+c.G.W) ∨
      (c.CB ≤ y ∧ y < c.CB+c.G.k)) := by
  simp [L2wpCfg.DecW,L2wpCfg.sk,L2wpCfg.sW,l2wpSn]

theorem L2wpCfg.decW_true (c : L2wpCfg) (rw y : ℕ) : c.DecW true rw y ↔
    (y = rw+1 ∨ y = rw+3 ∨ (c.A1+c.G.k ≤ y ∧ y < c.A1+2*c.G.k) ∨
      (c.B2+c.G.k ≤ y ∧ y < c.B2+2*c.G.k) ∨ (c.MB+c.G.W ≤ y ∧ y < c.MB+2*c.G.W) ∨
      (c.CB+c.G.k ≤ y ∧ y < c.CB+2*c.G.k)) := by
  simp only [L2wpCfg.DecW,L2wpCfg.sk,L2wpCfg.sW,l2wpSn,if_true,Bool.true_eq_false,false_and,
    false_or]
  omega

theorem L2wpCfg.sgnW_false (c : L2wpCfg) (y : ℕ) : c.SgnW false y ↔
    ((c.A2 ≤ y ∧ y < c.A2+c.G.k) ∨ (c.A2+2*c.G.k ≤ y ∧ y < c.A2+3*c.G.k)) := by
  simp [L2wpCfg.SgnW,L2wpCfg.sk]

theorem L2wpCfg.sgnW_true (c : L2wpCfg) (y : ℕ) : c.SgnW true y ↔
    (c.A2+c.G.k ≤ y ∧ y < c.A2+2*c.G.k) := by
  simp only [L2wpCfg.SgnW,L2wpCfg.sk,if_true,Bool.true_eq_false,false_and,or_false]
  omega

/-- Time side conditions of the decoder and pair procedures. -/
macro "dt" : tactic => `(tactic| (simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,
  List.sum_cons,List.sum_nil,l2wpDecTime,l2wpDivTime,l2wpBitsTime,l2wpColsTime,l2wpSignsTime,
  l2wpKeysTime,l2wpPairTime,emodTime] at *; omega))

macro "dtp" : tactic => `(tactic| (simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,
  List.sum_cons,List.sum_nil,l2wpDecTime,l2wpDivTime,l2wpBitsTime,l2wpColsTime,l2wpSignsTime,
  l2wpKeysTime,l2wpPairTime,emodTime]; omega))

macro "dtg" : tactic => `(tactic| (simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,
  List.sum_cons,List.sum_nil,l2wpDecTime]; omega))

section Procs

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
/-- (part) The `4k` key codes of row `q`. -/
theorem l2wp_keys_imeets {b : ℕ} (hP : P[b+11]? = some (l2wpKeysBody b))
    (hK : P[b+10]? = some l2wpKeyBody) (hd : d < lim.depth) (c : L2wpCfg) (ok : c.Ok lim)
    {μ : ℕ → ℤ} {r : Set ℤ} {q : ℕ} (hq : q < c.G.n*c.G.n) (F S : Bool → ℕ → ℕ)
    (hF : ∀ sd t, t < 2*c.G.k → μ (c.A1+c.sk sd+t) = (F sd t : ℤ) ∧ F sd t ≤ 1 ∧
      ((c.A1+c.sk sd+t : ℕ) : ℤ) ∈ r)
    (hS : ∀ sd t, t < 2*c.G.k → μ (c.A2+c.sk sd+t) = (S sd t : ℤ) ∧ S sd t ≤ 1 ∧
      ((c.A2+c.sk sd+t : ℕ) : ℤ) ∈ r) :
    IMeets lim P (b+11) d [(c.A1 : ℤ),(c.A2 : ℤ),(c.G.k : ℤ),(c.G.Win : ℤ),((c.row q+4 : ℕ) : ℤ)]
      μ r (l2wpKeysTime c.G.k) (fun _ μ' r' =>
        (∀ (sd opp : Bool) (st : ℕ), st < c.G.k →
          μ' (c.row q+4+l2wTau c.G.k sd opp st) = (l2wpKeyOf (F sd) (S sd) c.G.k c.G.Win opp st : ℤ)) ∧
        (∀ y, Outside (c.row q+4) (4*c.G.k) y → μ' y = μ y) ∧ r ⊆ r' ∧
        ∀ t < 4*c.G.k, ((c.row q+4+t : ℕ) : ℤ) ∈ r') := by
  refine IMeets.of_body hP ?_
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := c.lay
  have hroom := ok.room
  have hpt : c.pt ≤ c.rc := by omega
  have hrowS : c.row q+c.S ≤ c.rc := by
    have : (q+1)*c.S ≤ c.G.n*c.G.n*c.S := Nat.mul_le_mul_right _ hq
    simp only [L2wpCfg.row]; first | omega_lite | nlinarith
  set kk := c.G.k with hkk
  set base := c.row q+4 with hbase
  have hbA : c.A2+3*kk ≤ base := by simp only [hbase,L2wpCfg.row]; omega
  have hbs : base+4*kk ≤ lim.space := by omega
  have hsps : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : ((z : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hz
    have := ok.sp; omega
  have hbig := ok.big
  have hwk : ∀ z : ℕ, z ≤ 4 → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ 4 := by exact_mod_cast hz
    omega
  set W : ℕ → (ℕ → ℤ) → Set ℤ → Prop := fun N μ' r' =>
    (∀ (sd opp : Bool) (st : ℕ), st < kk → l2wTau kk sd opp st < N →
      μ' (base+l2wTau kk sd opp st) = (l2wpKeyOf (F sd) (S sd) kk c.G.Win opp st : ℤ)) ∧
    (∀ y, Outside base (4*kk) y → μ' y = μ y) ∧ r ⊆ r' ∧ ∀ t < N, t < 4*kk →
      ((base+t : ℕ) : ℤ) ∈ r' with hW
  set σ0 : State := ⟨frame [(c.A1 : ℤ),(c.A2 : ℤ),(kk : ℤ),(c.G.Win : ℤ),((base : ℕ) : ℤ)],μ⟩
    with hσ0
  have f0 : σ0.loc 0 = c.A1 := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = c.A2 := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = kk := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = c.G.Win := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = base := by simp [hσ0,frame]
  obtain ⟨Tin,hTin⟩ : ∃ T, T = kk*(l2wpKeyTime kk+30)+6 := ⟨_,rfl⟩
  obtain ⟨Tmid,hTmid⟩ : ∃ T, T = 2*Tin+22 := ⟨_,rfl⟩
  have hKT : 4*Tin+90+2 ≤ l2wpKeysTime kk := by
    subst hTin; simp only [l2wpKeysTime]; first | omega_lite | nlinarith
  unfold l2wpKeysBody
  refine IEnds.thenI (4*Tin+90)
    (IEnds.for (i := 5) (hi := k 2) (b := Tmid)
    (n := 2) (Q := fun σ' r' => W (4*kk) σ'.mem r')
    (fun j5 σ' r' => (∀ y < 5, σ'.loc y = σ0.loc y) ∧ W (kk*(2*j5)) σ'.mem r') ?_ ?_ ?_ ?_
    (hwk 2 (by omega)) (by simp only [Expr.cost]; omega)) (by omega) ?_
  · refine ⟨fun y hy => ?_,fun sd opp st hst h => by omega,fun y _ => rfl,subset_rfl,
      fun t ht => by omega⟩
    simp only [Function.update_apply,show y ≠ 5 by omega,ite_false]
  · rintro j5 σ5 r5 hj5 hc5 ⟨hy5,hW5⟩
    refine IEnds.for (i := 6) (hi := k 2) (b := Tin) (n := 2)
      (fun j6 σ' r' => (∀ y < 5, σ'.loc y = σ0.loc y) ∧ σ'.loc 5 = j5 ∧
        W (kk*(j6+2*j5)) σ'.mem r') ?_ ?_ ?_ ?_ (hwk 2 (by omega))
      (by simp only [Expr.cost]; omega)
    · refine ⟨fun y hy => ?_,?_,?_⟩
      · simp only [Function.update_apply,show y ≠ 6 by omega,ite_false]; exact hy5 y hy
      · simp only [Function.update_apply,show (5 : ℕ) ≠ 6 by omega,ite_false]; exact hc5
      · simpa using hW5
    · rintro j6 σ6 r6 hj6 hc6 ⟨hy6,h65,hW6⟩
      refine IEnds.for (i := 7) (hi := v 2) (b := l2wpKeyTime kk+22) (n := kk)
        (fun j7 σ' r' => (∀ y < 5, σ'.loc y = σ0.loc y) ∧ σ'.loc 5 = j5 ∧ σ'.loc 6 = j6 ∧
          W (j7+kk*(j6+2*j5)) σ'.mem r') ?_ ?_ ?_ ?_ (hsps kk (by omega))
        (by subst hTin; simp only [Expr.cost]; first | omega_lite | nlinarith)
      · refine ⟨fun y hy => ?_,?_,?_,?_⟩
        · simp only [Function.update_apply,show y ≠ 7 by omega,ite_false]; exact hy6 y hy
        · simp only [Function.update_apply,show (5 : ℕ) ≠ 7 by omega,ite_false]; exact h65
        · simp only [Function.update_apply,show (6 : ℕ) ≠ 7 by omega,ite_false]; exact hc6
        · simpa using hW6
      · rintro j7 σ7 r7 hj7 hc7 ⟨hy7,h75,h76,hW7,hout7,hsub7,hlive7⟩
        set sd := decide (j5 = 1) with hsd
        set opp := decide (j6 = 1) with hopp
        obtain ⟨b5,b5'⟩ := l2wp_bnat j5 hj5
        obtain ⟨b6,b6'⟩ := l2wp_bnat j6 hj6
        have hsk : c.sk sd = j5*kk := by
          simp only [L2wpCfg.sk,hsd,hkk]; interval_cases j5 <;> simp
        have hj5k : j5*kk ≤ kk := by interval_cases j5 <;> simp
        have htau := l2wp_tau_eq kk j5 j6 j7 hj5 hj6
        have htlt : j7+kk*(j6+2*j5) < 4*kk := by
          rw [← htau]; exact l2wp_tau_lt kk _ _ j7 hj7
        have hFk : ∀ t < 2*kk, σ7.mem (c.A1+(if sd then kk else 0)+t) = (F sd t : ℤ) ∧
            F sd t ≤ 1 ∧ ((c.A1+(if sd then kk else 0)+t : ℕ) : ℤ) ∈ r7 := fun t ht => by
          have := hF sd t ht
          have hsk' : (if sd then kk else 0) = c.sk sd := rfl
          rw [hsk'] at ⊢
          refine ⟨?_,this.2.1,hsub7 this.2.2⟩
          rw [hout7 _ (by unfold Outside; rw [hsk]; left; omega)]
          exact this.1
        have hSk : ∀ t < 2*kk, σ7.mem (c.A2+(if sd then kk else 0)+t) = (S sd t : ℤ) ∧
            S sd t ≤ 1 ∧ ((c.A2+(if sd then kk else 0)+t : ℕ) : ℤ) ∈ r7 := fun t ht => by
          have := hS sd t ht
          have hsk' : (if sd then kk else 0) = c.sk sd := rfl
          rw [hsk'] at ⊢
          refine ⟨?_,this.2.1,hsub7 this.2.2⟩
          rw [hout7 _ (by unfold Outside; rw [hsk]; left; omega)]
          exact this.1
        have hkey := l2wp_key_imeets (d := d+1) (A1 := c.A1) (A2 := c.A2) (kk := kk)
          (Win := c.G.Win) (st := j7) hK sd opp (F sd) (S sd) hFk hSk hj7
          ⟨by omega,by omega⟩ ok.sp (μ := σ7.mem) (r := r7) ok.wKey (by omega)
        have l0 : σ7.loc 0 = c.A1 := by rw [hy7 0 (by omega),f0]
        have l1 : σ7.loc 1 = c.A2 := by rw [hy7 1 (by omega),f1]
        have l2 : σ7.loc 2 = kk := by rw [hy7 2 (by omega),f2]
        have l3 : σ7.loc 3 = c.G.Win := by rw [hy7 3 (by omega),f3]
        have l4 : σ7.loc 4 = base := by rw [hy7 4 (by omega),f4]
        refine IEnds.callI hkey (.cons (IPR.var l0) (.cons (IPR.var l1) (.cons (IPR.var l2)
          (.cons (IPR.var l3) (.cons (IPR.var (by rw [h75,b5'])) (.cons (IPR.var (by rw [h76,b6']))
          (.cons (IPR.var hc7) .nil))))))) hd (by simp [Expr.cost] <;> omega)
          fun ret μ' r' ⟨hret,hμ,hr⟩ σa a8 oa na => ?_
        subst μ' r'
        have eA : IPR lim σa r7 (v 4 +' v 7 +' v 2 *' (v 6 +' k 2 *' v 5))
            ((base+j7+kk*(j6+2*j5) : ℕ) : ℤ) :=
          IPR.addN (IPR.addN (IPR.var (by rw [oa 4 (by omega),l4]))
            (IPR.var (by rw [oa 7 (by omega),hc7])) (hsps _ (by omega)))
            (IPR.mulN (IPR.var (by rw [oa 2 (by omega),l2])) (IPR.addN (IPR.var (by rw [oa 6 (by omega),h76]))
              (IPR.mulN (IPR.const (n := 2) (hwk 2 (by omega))) (IPR.var (by rw [oa 5 (by omega),h75]))
                (hwk _ (by omega))) (hwk _ (by omega))) (hsps _ (by first | omega_lite | nlinarith)))
            (hsps _ (by omega))
        refine IEnds.storeLP eA (IPR.var a8) (by omega) (by simp [Expr.cost] <;> omega)
          fun σb ob mb1 mb2 => ?_
        refine ⟨by rw [ob,oa 7 (by omega),hc7],fun y hy => ?_,?_,?_,
          fun sd' opp' st' hst' hlt => ?_,fun y hy => ?_,
          hsub7.trans (Set.subset_insert _ _),fun t ht ht' => ?_⟩
        · simp only [Function.update_apply,show y ≠ 7 by omega,ite_false,ob]
          rw [oa y (by omega),hy7 y hy]
        · simp only [Function.update_apply,show (5 : ℕ) ≠ 7 by omega,ite_false,ob]
          rw [oa 5 (by omega),h75]
        · simp only [Function.update_apply,show (6 : ℕ) ≠ 7 by omega,ite_false,ob]
          rw [oa 6 (by omega),h76]
        · by_cases he : l2wTau kk sd' opp' st' = j7+kk*(j6+2*j5)
          · rw [← htau] at he
            obtain ⟨q1,q2,q3⟩ := l2wp_tau_inj kk _ _ _ _ _ _ hst' hj7 he
            rw [q1,q2,q3,htau,show base+(j7+kk*(j6+2*j5)) = base+j7+kk*(j6+2*j5) by omega,mb1,hret]
          · rw [mb2 _ (by omega),hμ]
            exact hW7 sd' opp' st' hst' (by omega)
        · rw [mb2 _ (by unfold Outside at hy; omega),hμ]; exact hout7 y hy
        · by_cases he : t = j7+kk*(j6+2*j5)
          · subst he
            rw [show base+(j7+kk*(j6+2*j5)) = base+j7+kk*(j6+2*j5) by omega]
            exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (hlive7 t (by omega) ht')
      · rintro σ' r' - ⟨hy,h5,h6,hW'⟩
        refine ⟨h6,fun y hy' => ?_,?_,?_⟩
        · simp only [Function.update_apply,show y ≠ 6 by omega,ite_false]; exact hy y hy'
        · simp only [Function.update_apply,show (5 : ℕ) ≠ 6 by omega,ite_false]; exact h5
        · rw [show kk*((j6+1)+2*j5) = kk+kk*(j6+2*j5) by ring]; exact hW'
      · rintro j7 σ' r' - - ⟨hy,-⟩
        exact ⟨trivial,by simp [Expr.val,hy 2 (by omega),f2],trivial⟩
    · rintro σ' r' - ⟨hy,h5,hW'⟩
      refine ⟨h5,fun y hy' => ?_,?_⟩
      · simp only [Function.update_apply,show y ≠ 5 by omega,ite_false]; exact hy y hy'
      · rw [show kk*(2*(j5+1)) = kk*(2+2*j5) by ring]; exact hW'
    · rintro j6 σ' r' - - -
      exact ⟨hwk 2 (by omega),by simp [Expr.val],trivial⟩
  · rintro σ' r' - ⟨-,hW'⟩
    rw [show 4*kk = kk*(2*2) by ring]; exact hW'
  · rintro j5 σ' r' - - -
    exact ⟨hwk 2 (by omega),by simp [Expr.val],trivial⟩
  · rintro σ' r' ⟨hw1,hw2,hw3,hw4⟩
    refine IEnds.setLP (IPR.const (n := 0) (hwk 0 (by omega))) (by simp only [Expr.cost]; omega)
      fun σx _ _ nx => ⟨fun sd opp st hst => ?_,fun y hy => by
        rw [nx]; exact hw2 y hy,hw3,fun t ht => hw4 t ht ht⟩
    rw [nx]; exact hw1 sd opp st hst (l2wp_tau_lt kk sd opp st hst)

set_option maxHeartbeats 4000000 in
/-- (part) The decoder of side `sd` at position `z`. -/
theorem l2wp_dec_imeets {b : ℕ} (hInst : Installed P b (l2wipLib b)) (hd : d < lim.depth)
    (c : L2wpCfg) (ok : c.Ok lim) {μ : ℕ → ℤ} {r : Set ℤ} (hM : c.Mem μ r) (sd : Bool) {z q : ℕ}
    (hz : z < c.G.n*c.G.side) (hq : q < c.G.n*c.G.n) :
    IMeets lim P (b+12) d (c.decVals sd z (c.row q)) μ r (l2wpDecTime c.LP) (fun _ μ' r' =>
      μ' (c.row q+l2wpSn sd) = (c.G.band z : ℤ) ∧ μ' (c.row q+2+l2wpSn sd) = (c.G.mask z : ℤ) ∧
      (∀ j < c.G.k, μ' (c.A1+c.sk sd+j) = (l2wpBit (c.G.w1 z) j : ℤ) ∧
        (sd = false → μ' (c.A1+2*c.G.k+j) = (l2wpBit (c.G.w1 z) j : ℤ))) ∧
      (∀ j < c.G.k, μ' (c.B2+c.sk sd+j) = (l2wpBit (c.G.w2 z) j : ℤ)) ∧
      (∀ j < c.G.W, μ' (c.MB+c.sW sd+j) = (l2wpBit (c.G.mask z) j : ℤ)) ∧
      (∀ t < c.G.k, μ' (c.CB+c.sk sd+t) = ((c.G.cols (c.G.mask z)).getD t 0 : ℤ)) ∧
      (∀ y, ¬ c.DecW sd (c.row q) y → μ' y = μ y) ∧ r ⊆ r' ∧
      ∀ y, c.DecW sd (c.row q) y → (y : ℤ) ∈ r') := by
  obtain ⟨-,-,-,-,-,-,hDiv,hBits,hCols,-,-,-,hDec,-⟩ := l2wipLib_get hInst
  refine IMeets.of_body hDec ?_
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := c.lay
  have hroom := ok.room
  have hsk := c.sk_le sd
  have hsW := c.sW_le sd
  have hK2 := ok.K2
  have hK4 := ok.K4
  have hwd := ok.width
  have hBc1 := ok.Bc1
  have hkW := ok.kW
  have hWL := ok.WL
  have hsp := ok.sp
  have hbig := ok.big
  set kk := c.G.k with hkk
  set WW := c.G.W with hWW
  set wd := c.G.width with hwdd
  set K4 := c.G.K4 with hK4d
  set K2 := c.G.K2 with hK2d
  set LP := c.LP with hLPd
  set pw := c.pw with hpwd
  set rw := c.row q with hrw
  have hrowS : rw+c.S ≤ c.rc := by
    have : (q+1)*c.S ≤ c.G.n*c.G.n*c.S := Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul,Nat.one_mul] at this
    simp only [hrw,L2wpCfg.row]; omega
  have hptrw : c.pt ≤ rw := by simp only [hrw,L2wpCfg.row]; omega
  have hsn : l2wpSn sd ≤ 1 := by cases sd <;> simp [l2wpSn]
  have hK2p : 1 ≤ K2 := by rw [hK2]; exact Nat.one_le_two_pow
  have hK4p : 1 ≤ K4 := by rw [hK4]; exact Nat.mul_pos hK2p hK2p
  have hK2K4 : K2 ≤ K4 := by rw [hK4]; exact Nat.le_mul_of_pos_right _ hK2p
  have hK4wd : K4 ≤ wd := by rw [hwd]; exact Nat.le_mul_of_pos_left _ hBc1
  have h2LP : 1 ≤ 2^LP := Nat.one_le_two_pow
  have hzLP : z < 2^LP := lt_of_lt_of_le hz ok.nside
  have hwdW : ((wd*2^LP : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) ok.wDiv
  have hwdL : ∀ y : ℕ, y ≤ wd*2^LP → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hwdW
  have hLPwd : 2^LP ≤ wd*2^LP := Nat.le_mul_of_pos_left _ (by omega)
  have hsps : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy => by
    have : ((y : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hy
    omega
  have hkLP : 2^kk ≤ 2^LP := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hWLP : 2^WW ≤ 2^LP := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- the values
  set x1 := z/wd with hx1
  set m1 := z%wd with hm1d
  set rk := m1/K4 with hrkd
  set m2 := m1%K4 with hm2d
  set w1v := m2/K2 with hw1d
  set w2v := m2%K2 with hw2d
  have hm1 : m1 < wd := Nat.mod_lt _ (by omega)
  have hrk : rk < c.Bc := Nat.div_lt_of_lt_mul (by rw [hwd] at hm1; linarith [Nat.mul_comm c.Bc K4])
  have hm2 : m2 < K4 := Nat.mod_lt _ (by omega)
  have hw1 : w1v < K2 := Nat.div_lt_of_lt_mul (by rw [hK4] at hm2; exact hm2)
  have hw2 : w2v < K2 := Nat.mod_lt _ (by omega)
  obtain ⟨hmk,hmkl⟩ := ok.msk rk hrk
  set mk := c.G.msk rk with hmkd
  have hBcW : c.Bc*K4 ≤ K4*2^LP := by
    have := ok.BcW; rw [← hWW] at this; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hK2L : K2*2^LP ≤ K4*2^LP := Nat.mul_le_mul_right _ hK2K4
  have hK4L : K4*2^LP ≤ wd*2^LP := Nat.mul_le_mul_right _ hK4wd
  have hK2k : K2 = 2^kk := hK2
  -- the powers stay
  have hpwk : ∀ (μ' : ℕ → ℤ) (r' : Set ℤ), (∀ y < c.A1, μ' y = μ y) → r ⊆ r' →
      ∀ b < LP, μ' (pw+b) = ((2^b : ℕ) : ℤ) ∧ ((pw+b : ℕ) : ℤ) ∈ r' := fun μ' r' h1 h2 b hb =>
    ⟨by rw [h1 _ (by omega)]; exact (hM.2.2.1 b hb).1,h2 (hM.2.2.1 b hb).2⟩
  have hDecW : ∀ y, c.DecW sd rw y → c.A1 ≤ y := fun y hy => by
    simp only [L2wpCfg.DecW] at hy; omega
  -- the frame
  set σ0 : State := ⟨frame (c.decVals sd z rw),μ⟩ with hσ0
  have fr : ∀ i : ℕ, σ0.loc i = (c.decVals sd z rw).getD i 0 := fun i => rfl
  have f0 : σ0.loc 0 = z := rfl
  have f1 : σ0.loc 1 = wd := rfl
  have f2 : σ0.loc 2 = K4 := rfl
  have f3 : σ0.loc 3 = K2 := rfl
  have f4 : σ0.loc 4 = pw := rfl
  have f5 : σ0.loc 5 = LP := rfl
  have f6 : σ0.loc 6 = c.srt := rfl
  have f7 : σ0.loc 7 = WW := rfl
  have f8 : σ0.loc 8 = kk := rfl
  have f9 : σ0.loc 9 = ((c.A1+c.sk sd : ℕ) : ℤ) := rfl
  have f10 : σ0.loc 10 = ((c.A1+(if sd then kk else 2*kk) : ℕ) : ℤ) := rfl
  have f11 : σ0.loc 11 = ((c.B2+c.sk sd : ℕ) : ℤ) := rfl
  have f12 : σ0.loc 12 = ((c.MB+c.sW sd : ℕ) : ℤ) := rfl
  have f13 : σ0.loc 13 = ((c.CB+c.sk sd : ℕ) : ℤ) := rfl
  have f14 : σ0.loc 14 = ((rw+l2wpSn sd : ℕ) : ℤ) := rfl
  have f15 : σ0.loc 15 = ((rw+2+l2wpSn sd : ℕ) : ℤ) := rfl
  have hD2 : c.A1+kk ≤ c.A1+(if sd then kk else 2*kk) ∧
      c.A1+(if sd then kk else 2*kk) ≤ c.A1+2*kk := by split <;> omega
  unfold l2wpDecBody
  -- band
  refine IEnds.callI (l2wp_div_imeets (d := d+1) hDiv (a := z) (m := wd) (pw := pw) (L := LP)
    (by omega) (by omega) (hM.2.2.1) (by omega) hsp hwdW)
    (.cons (IPR.var f0) (.cons (IPR.var f1) (.cons (IPR.var f4) (.cons (IPR.var f5) .nil)))) hd
    (by dt) fun ret μ' r' ⟨hret,hμ,hr⟩ σ1 a1 o1 n1 => ?_
  rw [hμ] at n1; subst r'
  have l1 : ∀ y < 16, σ1.loc y = σ0.loc y := fun y hy => o1 y (by omega)
  have a1' : σ1.loc 16 = x1 := by rw [a1,hret]
  refine IEnds.setI (IPR.eq (IPR.subN (IPR.var (by rw [l1 0 (by omega),f0]))
    (IPR.mulN (IPR.var (by rw [l1 1 (by omega),f1])) (IPR.var a1')
      (hwdL _ (le_trans (Nat.mul_div_le z wd) (by omega))))
    (Nat.mul_div_le z wd) (hwdL _ (by omega))) (show ((z-wd*(z/wd) : ℕ) : ℤ) = (m1 : ℤ) by
      rw [hm1d,Nat.mod_def])) (by dt) fun σ2 a2 o2 n2 => ?_
  have l2 : ∀ y < 16, σ2.loc y = σ0.loc y := fun y hy => by rw [o2 y (by omega),l1 y hy]
  -- rank
  refine IEnds.callI (l2wp_div_imeets (d := d+1) hDiv (a := m1) (m := K4) (pw := pw) (L := LP)
    (by omega) (by rw [hwd] at hm1; omega) (by rw [n2,n1]; exact hM.2.2.1) (by omega) hsp
    (hwdL _ hK4L))
    (.cons (IPR.var a2) (.cons (IPR.var (by rw [l2 2 (by omega),f2])) (.cons
      (IPR.var (by rw [l2 4 (by omega),f4])) (.cons (IPR.var (by rw [l2 5 (by omega),f5])) .nil))))
    hd (by dt) fun ret μ' r' ⟨hret,hμ,hr⟩ σ3 a3 o3 n3 => ?_
  rw [hμ] at n3; subst r'
  have l3 : ∀ y < 16, σ3.loc y = σ0.loc y := fun y hy => by rw [o3 y (by omega),l2 y hy]
  have a3' : σ3.loc 18 = rk := by rw [a3,hret]
  have a2' : σ3.loc 17 = m1 := by rw [o3 17 (by omega),a2]
  refine IEnds.setI (IPR.eq (IPR.subN (IPR.var a2')
    (IPR.mulN (IPR.var (by rw [l3 2 (by omega),f2])) (IPR.var a3')
      (hwdL _ (le_trans (Nat.mul_div_le m1 K4) (by omega))))
    (Nat.mul_div_le m1 K4) (hwdL _ (by omega))) (show ((m1-K4*(m1/K4) : ℕ) : ℤ) = (m2 : ℤ) by
      rw [hm2d,Nat.mod_def])) (by dt) fun σ4 a4 o4 n4 => ?_
  have l4 : ∀ y < 16, σ4.loc y = σ0.loc y := fun y hy => by rw [o4 y (by omega),l3 y hy]
  -- first and second labels
  refine IEnds.callI (l2wp_div_imeets (d := d+1) hDiv (a := m2) (m := K2) (pw := pw) (L := LP)
    (by omega) (by
      have : K4 ≤ K2*2^LP := by rw [hK4]; exact Nat.mul_le_mul_left _ (by rw [hK2k]; exact hkLP)
      omega) (by rw [n4,n3,n2,n1]; exact hM.2.2.1) (by omega) hsp
    (hwdL _ (le_trans hK2L hK4L)))
    (.cons (IPR.var a4) (.cons (IPR.var (by rw [l4 3 (by omega),f3])) (.cons
      (IPR.var (by rw [l4 4 (by omega),f4])) (.cons (IPR.var (by rw [l4 5 (by omega),f5])) .nil))))
    hd (by dt) fun ret μ' r' ⟨hret,hμ,hr⟩ σ5 a5 o5 n5 => ?_
  rw [hμ] at n5; subst r'
  have l5 : ∀ y < 16, σ5.loc y = σ0.loc y := fun y hy => by rw [o5 y (by omega),l4 y hy]
  have a5' : σ5.loc 20 = w1v := by rw [a5,hret]
  have a4' : σ5.loc 19 = m2 := by rw [o5 19 (by omega),a4]
  refine IEnds.setI (IPR.eq (IPR.subN (IPR.var a4')
    (IPR.mulN (IPR.var (by rw [l5 3 (by omega),f3])) (IPR.var a5')
      (hwdL _ (le_trans (Nat.mul_div_le m2 K2) (by omega))))
    (Nat.mul_div_le m2 K2) (hwdL _ (by omega))) (show ((m2-K2*(m2/K2) : ℕ) : ℤ) = (w2v : ℤ) by
      rw [hw2d,Nat.mod_def])) (by dt) fun σ6 a6 o6 n6 => ?_
  have l6 : ∀ y < 16, σ6.loc y = σ0.loc y := fun y hy => by rw [o6 y (by omega),l5 y hy]
  have hmem6 : σ6.mem = μ := by rw [n6,n5,n4,n3,n2,n1]
  -- the mask
  have hsrt := hM.1 rk hrk
  refine IEnds.setI (IPR.load (w := ((mk : ℕ) : ℤ)) (IPR.addN (IPR.var (by rw [l6 6 (by omega),f6]))
    (IPR.var (by rw [o6 18 (by omega),o5 18 (by omega),o4 18 (by omega),a3']))
    (hsps _ (by have := ok.srt; omega))) (by have := ok.srt; omega)
    (by rw [hmem6]; exact hsrt.1) hsrt.2) (by dt) fun σ7 a7 o7 n7 => ?_
  have l7 : ∀ y < 16, σ7.loc y = σ0.loc y := fun y hy => by rw [o7 y (by omega),l6 y hy]
  have hmem7 : σ7.mem = μ := by rw [n7,hmem6]
  -- the two words
  refine IEnds.storeI (b := rw+l2wpSn sd) (IPR.var (by rw [l7 14 (by omega),f14]))
    (IPR.var (by rw [o7 16 (by omega),o6 16 (by omega),o5 16 (by omega),o4 16 (by omega),
      o3 16 (by omega),o2 16 (by omega),a1']))
    (by omega) (by dt) fun σ8 o8 m8 k8 => ?_
  have g20 : σ7.loc 20 = w1v := by rw [o7 20 (by omega),o6 20 (by omega),a5']
  have g21 : σ7.loc 21 = w2v := by rw [o7 21 (by omega),a6]
  have g22 : σ7.loc 22 = mk := a7
  have hsk2 : c.sk sd+kk ≤ 2*kk := by omega
  refine IEnds.storeI (b := rw+2+l2wpSn sd) (IPR.var (by rw [o8,l7 15 (by omega),f15]))
    (IPR.var (by rw [o8,g22])) (by omega) (by dt) fun σ9 o9 m9 k9 => ?_
  set r9 := insert ((rw+2+l2wpSn sd : ℕ) : ℤ) (insert ((rw+l2wpSn sd : ℕ) : ℤ) r) with hr9
  have hsub9 : r ⊆ r9 := (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  have F9 : ∀ y, ¬ c.DecW sd rw y → σ9.mem y = μ y := fun y hy => by
    simp only [L2wpCfg.DecW,not_or] at hy
    rw [k9 _ hy.2.1,k8 _ hy.1,hmem7]
  have L9 : ∀ y, σ9.loc y = σ7.loc y := fun y => by rw [o9,o8]
  have hw2k : ((2^kk : ℕ) : ℤ) ≤ lim.word := hwdL _ (by omega)
  have hw2W : ((2^WW : ℕ) : ℤ) ≤ lim.word := hwdL _ (by omega)
  have hpwF : ∀ (μ' : ℕ → ℤ) (r' : Set ℤ), (∀ y, ¬ c.DecW sd rw y → μ' y = μ y) → r ⊆ r' →
      ∀ b < LP, μ' (pw+b) = ((2^b : ℕ) : ℤ) ∧ ((pw+b : ℕ) : ℤ) ∈ r' := fun μ' r' h1 h2 =>
    hpwk μ' r' (fun y hy => h1 y (fun h => by have := hDecW y h; omega)) h2
  -- first labels
  refine IEnds.callI (l2wp_bits_imeets (d := d+1) hBits (val := w1v) (L := kk) (pw := pw)
    (dst := c.A1+c.sk sd) (by rw [← hK2k]; exact hw1)
    (fun b hb => hpwF _ _ F9 hsub9 b (by omega)) (by omega) (by omega) (by omega) hsp hw2k)
    (.cons (IPR.var (by rw [L9,g20])) (.cons (IPR.var (by rw [L9,l7 8 (by omega),f8]))
      (.cons (IPR.var (by rw [L9,l7 4 (by omega),f4]))
      (.cons (IPR.var (by rw [L9,l7 9 (by omega),f9])) .nil)))) hd (by dt)
    fun ret μa ra ⟨va,fa,sa,la⟩ σa aa oa na => ?_
  have Fa : ∀ y, ¬ c.DecW sd rw y → μa y = μ y := fun y hy => by
    rw [fa y (L2wpCfg.out_of hy (c.decW_A sd rw y))]; exact F9 y hy
  have La : ∀ y, y ≠ 23 → σa.loc y = σ7.loc y := fun y hy => by rw [oa y hy,L9]
  -- first labels, copy
  refine IEnds.callI (l2wp_bits_imeets (d := d+1) hBits (val := w1v) (L := kk) (pw := pw)
    (dst := c.A1+(if sd then kk else 2*kk)) (by rw [← hK2k]; exact hw1)
    (fun b hb => by rw [na]; exact hpwF _ _ Fa (hsub9.trans sa) b (by omega)) (by omega)
    (by omega) (by omega) hsp hw2k)
    (.cons (IPR.var (by rw [La 20 (by omega),g20]))
      (.cons (IPR.var (by rw [La 8 (by omega),l7 8 (by omega),f8]))
      (.cons (IPR.var (by rw [La 4 (by omega),l7 4 (by omega),f4]))
      (.cons (IPR.var (by rw [La 10 (by omega),l7 10 (by omega),f10])) .nil)))) hd (by dt)
    fun ret μb rb ⟨vb,fb,sb,lb⟩ σb ab ob nb => ?_
  rw [na] at fb
  have Fb : ∀ y, ¬ c.DecW sd rw y → μb y = μ y := fun y hy => by
    rw [fb y (L2wpCfg.out_of hy (c.decW_A' sd rw y))]
    exact Fa y hy
  have Lb : ∀ y, y ≠ 23 → σb.loc y = σ7.loc y := fun y hy => by rw [ob y hy,La y hy]
  -- second labels
  refine IEnds.callI (l2wp_bits_imeets (d := d+1) hBits (val := w2v) (L := kk) (pw := pw)
    (dst := c.B2+c.sk sd) (by rw [← hK2k]; exact hw2)
    (fun b hb => by rw [nb]; exact hpwF _ _ Fb ((hsub9.trans sa).trans sb) b (by omega))
    (by omega) (by omega) (by omega) hsp hw2k)
    (.cons (IPR.var (by rw [Lb 21 (by omega),g21]))
      (.cons (IPR.var (by rw [Lb 8 (by omega),l7 8 (by omega),f8]))
      (.cons (IPR.var (by rw [Lb 4 (by omega),l7 4 (by omega),f4]))
      (.cons (IPR.var (by rw [Lb 11 (by omega),l7 11 (by omega),f11])) .nil)))) hd (by dt)
    fun ret μc rc ⟨vc,fc,sc,lc⟩ σc ac oc nc => ?_
  rw [nb] at fc
  have Fc : ∀ y, ¬ c.DecW sd rw y → μc y = μ y := fun y hy => by
    rw [fc y (L2wpCfg.out_of hy (c.decW_B sd rw y))]; exact Fb y hy
  have Lc : ∀ y, y ≠ 23 → σc.loc y = σ7.loc y := fun y hy => by rw [oc y hy,Lb y hy]
  -- mask bits
  refine IEnds.callI (l2wp_bits_imeets (d := d+1) hBits (val := mk) (L := WW) (pw := pw)
    (dst := c.MB+c.sW sd) hmk
    (fun b hb => by rw [nc]; exact hpwF _ _ Fc (((hsub9.trans sa).trans sb).trans sc) b (by omega))
    (by omega) (by omega) (by omega) hsp hw2W)
    (.cons (IPR.var (by rw [Lc 22 (by omega),g22]))
      (.cons (IPR.var (by rw [Lc 7 (by omega),l7 7 (by omega),f7]))
      (.cons (IPR.var (by rw [Lc 4 (by omega),l7 4 (by omega),f4]))
      (.cons (IPR.var (by rw [Lc 12 (by omega),l7 12 (by omega),f12])) .nil)))) hd (by dt)
    fun ret μd rd ⟨vd,fd,sd',ld⟩ σd ad od nd => ?_
  rw [nc] at fd
  have Fd : ∀ y, ¬ c.DecW sd rw y → μd y = μ y := fun y hy => by
    rw [fd y (L2wpCfg.out_of hy (c.decW_M sd rw y))]; exact Fc y hy
  have Ld : ∀ y, y ≠ 23 → σd.loc y = σ7.loc y := fun y hy => by rw [od y hy,Lc y hy]
  -- complement columns
  refine IEnds.callI (l2wp_cols_imeets (d := d+1) hCols (mb := c.MB+c.sW sd) (W := WW)
    (cb := c.CB+c.sk sd) mk (fun cc hcc => ⟨by rw [nd]; exact vd cc hcc,ld cc hcc⟩)
    (by omega) (by omega) (by omega) hsp (by omega))
    (.cons (IPR.var (by rw [Ld 12 (by omega),l7 12 (by omega),f12]))
      (.cons (IPR.var (by rw [Ld 7 (by omega),l7 7 (by omega),f7]))
      (.cons (IPR.var (by rw [Ld 13 (by omega),l7 13 (by omega),f13])) .nil))) hd (by dt)
    fun ret μe re ⟨_,ve,fe,se,le⟩ σe ae oe ne => ?_
  rw [nd] at fe
  have hcl : ((List.range WW).reverse.filter fun cc => !mk.testBit cc).length = kk := hmkl
  refine IEnds.setLP (IPR.const (n := 0) (hsps 0 (by omega))) (by dt) fun σf _ _ nf => ?_
  rw [nf,ne]
  have sub : r ⊆ re := (((hsub9.trans sa).trans sb).trans sc).trans sd' |>.trans se
  -- the values
  have vRow : ∀ y, (rw ≤ y) → μe y = σ9.mem y := fun y hy => by
    rw [fe y (by unfold Outside; omega),fd y (by unfold Outside; omega),
      fc y (by unfold Outside; omega),fb y (by unfold Outside; split <;> omega),
      fa y (by unfold Outside; omega)]
  refine ⟨?_,?_,fun j hj => ⟨?_,fun hs => ?_⟩,fun j hj => ?_,fun j hj => ?_,fun t ht => ?_,
    fun y hy => ?_,sub,fun y hy => ?_⟩
  · rw [vRow _ (by omega),k9 _ (by omega),m8]; rfl
  · rw [vRow _ (by omega),m9]; rfl
  · rw [fe _ (by unfold Outside; omega),fd _ (by unfold Outside; omega),
      fc _ (by unfold Outside; omega)]
    cases sd
    · rw [fb _ (by unfold Outside; simp; omega)]; exact va j hj
    · have := vb j hj; simp only [if_true] at this
      simp only [L2wpCfg.sk,if_true] at this ⊢; exact this
  · subst hs
    rw [fe _ (by unfold Outside; omega),fd _ (by unfold Outside; omega),
      fc _ (by unfold Outside; omega)]
    first | exact vb j hj | (have := vb j hj; simp only [Bool.false_eq_true,if_false,if_true] at this ⊢; exact this)
  · rw [fe _ (by unfold Outside; omega),fd _ (by unfold Outside; omega)]; exact vc j hj
  · rw [fe _ (by unfold Outside; rw [hcl]; omega)]; exact vd j hj
  · rw [List.getD_eq_getElem _ _ (by show t < (c.G.cols mk).length; rw [hmkl]; exact ht)]
    exact ve t (by rw [hcl]; exact ht)
  · rw [fe _ (L2wpCfg.out_of hy (fun h1 h2 => c.decW_C sd rw y h1 (by rw [hcl] at h2; exact h2)))]
    exact Fd y hy
  · have sub9 : r9 ⊆ re := (((sa.trans sb).trans sc).trans sd').trans se
    simp only [L2wpCfg.DecW] at hy
    rcases hy with h|h|⟨h1,h2⟩|⟨hs,h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
    · subst h; exact sub9 (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · subst h; exact sub9 (Set.mem_insert _ _)
    · have := la (y-(c.A1+c.sk sd)) (by omega)
      rw [show c.A1+c.sk sd+(y-(c.A1+c.sk sd)) = y by omega] at this
      exact (((sb.trans sc).trans sd').trans se) this
    · subst hs
      have := lb (y-(c.A1+2*kk)) (by omega)
      simp only [Bool.false_eq_true,if_false] at this
      rw [show c.A1+2*kk+(y-(c.A1+2*kk)) = y by omega] at this
      exact ((sc.trans sd').trans se) this
    · have := lc (y-(c.B2+c.sk sd)) (by omega)
      rw [show c.B2+c.sk sd+(y-(c.B2+c.sk sd)) = y by omega] at this
      exact (sd'.trans se) this
    · have := ld (y-(c.MB+c.sW sd)) (by omega)
      rw [show c.MB+c.sW sd+(y-(c.MB+c.sW sd)) = y by omega] at this
      exact se this
    · have := le (y-(c.CB+c.sk sd)) (by rw [hcl]; omega)
      rwa [show c.CB+c.sk sd+(y-(c.CB+c.sk sd)) = y by omega] at this

end Procs

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IPairsPair` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, pairs: one pair

`l2wp_pair_imeets` runs the pair procedure for `q = i·n+j`: reduce, split, and then the tail
`l2wp_pair_tail` (the two decoders, the signs and the keys).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Procs

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- The tail of the pair body: the decoders, the signs and the keys. -/
theorem l2wp_pair_tail {b : ℕ} (hInst : Installed P b (l2wipLib b)) (hd : d+1 < lim.depth)
    (c : L2wpCfg) (ok : c.Ok lim) {μ : ℕ → ℤ} {r r7 : Set ℤ} {i j res zl zr : ℕ} {σ7 : State}
    (hi : i < c.G.n) (hj : j < c.G.n) (hM7 : c.Mem σ7.mem r7)
    (l7 : ∀ y < 24, σ7.loc y = frame (c.pairVals i j) y)
    (g28 : σ7.loc 28 = zl) (g29 : σ7.loc 29 = zr)
    (g30 : σ7.loc 30 = ((c.pt+(i*c.G.n+j)*c.S : ℕ) : ℤ))
    (hzlq : c.G.zl res (i*c.G.n+j) = zl) (hzrq : c.G.zr res (i*c.G.n+j) = zr)
    (hzl' : zl < c.G.n*c.G.side) (hzr' : zr < c.G.n*c.G.side)
    (hk : ∀ y < c.E, σ7.mem y = μ y) (hs : r ⊆ r7) {T : ℕ}
    (hT : 2*l2wpDecTime c.LP+2*l2wpSignsTime c.G.k+l2wpKeysTime c.G.k+200 ≤ T) :
    IEnds lim P d
      (.call (b+12) [v 28,v 6,v 7,v 8,v 13,v 12,v 14,v 10,v 9,v 16,v 16 +' k 2 *' v 9,
        v 18,v 19,v 20,v 30,v 30 +' k 2] 31 ;;
      .call (b+12) [v 29,v 6,v 7,v 8,v 13,v 12,v 14,v 10,v 9,v 16 +' v 9,v 16 +' v 9,
        v 18 +' v 9,v 19 +' v 10,v 20 +' v 9,v 30 +' k 1,v 30 +' k 3] 31 ;;
      .call (b+9) [v 15,v 10,v 9,v 20,v 18 +' v 9,v 17,v 17 +' k 2 *' v 9] 31 ;;
      .call (b+9) [v 15,v 10,v 9,v 20 +' v 9,v 18,v 17 +' v 9,v 17 +' v 9] 31 ;;
      .call (b+11) [v 16,v 17,v 9,v 11,v 30 +' k 4] 31 ;;
      .set 0 (k 0)) σ7 r7 T (fun σ' r' =>
      c.RowOk σ'.mem (i*c.G.n+j) res ∧
      (∀ y, (y < c.A1 ∨ (c.pt ≤ y ∧ y < c.E ∧ Outside (c.row (i*c.G.n+j)) c.S y)) → σ'.mem y = μ y) ∧
      r ⊆ r' ∧ ∀ t < c.S, ((c.row (i*c.G.n+j)+t : ℕ) : ℤ) ∈ r') := by
  obtain ⟨-,-,-,-,-,-,-,-,-,hSigns,hKey',hKeys,hDec,-⟩ := l2wipLib_get hInst
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := c.lay
  have hroom := ok.room
  have hsp := ok.sp
  have hbig := ok.big
  have hkW := ok.kW
  have hWL := ok.WL
  have hn1 := ok.n1
  have hs1 := ok.side1
  simp only [l2wpDecTime] at hT
  set nn := c.G.n with hnn
  set sd := c.G.side with hsdd
  set q := i*nn+j with hqd
  have hq : q < nn*nn := by
    have : (i+1)*nn ≤ nn*nn := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul,Nat.one_mul] at this; omega
  set rw := c.row q with hrw
  have hrowS : rw+c.S ≤ c.rc := by
    have : (q+1)*c.S ≤ nn*nn*c.S := Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul,Nat.one_mul] at this
    simp only [hrw,L2wpCfg.row]; omega
  have hrowv : rw = c.pt+q*c.S := rfl
  have hptrw : c.pt ≤ rw := by simp only [hrw,L2wpCfg.row]; omega
  have hsps : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy => by
    have : ((y : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hy
    omega
  set σ0 : State := ⟨frame (c.pairVals i j),μ⟩ with hσ0
  replace g28 : True → σ7.loc 28 = zl := fun _ => g28
  replace g29 : True → σ7.loc 29 = zr := fun _ => g29
  replace g30 : True → σ7.loc 30 = ((c.pt+q*c.S : ℕ) : ℤ) := fun _ => g30
  replace l7 : ∀ y < 24, σ7.loc y = σ0.loc y := l7
  have f6 : True → σ0.loc 6 = ((c.G.width : ℕ) : ℤ) := fun _ => rfl
  have f7 : True → σ0.loc 7 = ((c.G.K4 : ℕ) : ℤ) := fun _ => rfl
  have f8 : True → σ0.loc 8 = ((c.G.K2 : ℕ) : ℤ) := fun _ => rfl
  have f9 : True → σ0.loc 9 = ((c.G.k : ℕ) : ℤ) := fun _ => rfl
  have f10 : True → σ0.loc 10 = ((c.G.W : ℕ) : ℤ) := fun _ => rfl
  have f11 : True → σ0.loc 11 = ((c.G.Win : ℕ) : ℤ) := fun _ => rfl
  have f12 : True → σ0.loc 12 = ((c.LP : ℕ) : ℤ) := fun _ => rfl
  have f13 : True → σ0.loc 13 = ((c.pw : ℕ) : ℤ) := fun _ => rfl
  have f14 : True → σ0.loc 14 = ((c.srt : ℕ) : ℤ) := fun _ => rfl
  have f15 : True → σ0.loc 15 = ((c.xi : ℕ) : ℤ) := fun _ => rfl
  have f16 : True → σ0.loc 16 = ((c.A1 : ℕ) : ℤ) := fun _ => rfl
  have f17 : True → σ0.loc 17 = ((c.A2 : ℕ) : ℤ) := fun _ => rfl
  have f18 : True → σ0.loc 18 = ((c.B2 : ℕ) : ℤ) := fun _ => rfl
  have f19 : True → σ0.loc 19 = ((c.MB : ℕ) : ℤ) := fun _ => rfl
  have f20 : True → σ0.loc 20 = ((c.CB : ℕ) : ℤ) := fun _ => rfl
  have hA1rw : c.A1 ≤ rw := by omega
  have L7 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ7 r7 (v y) z := fun y hy z h =>
    IPR.var (by rw [l7 y hy]; exact h)
  have hk2 : ((2*c.G.k : ℕ) : ℤ) ≤ lim.word := hsps _ (by omega)
  -- the left decoder
  refine IEnds.callI (l2wp_dec_imeets (d := d+1) hInst hd c ok hM7 false hzl' hq)
    (.cons (IPR.var (g28 trivial)) (.cons (L7 6 (by decide) _ (f6 trivial)) (.cons (L7 7 (by decide) _ (f7 trivial))
    (.cons (L7 8 (by decide) _ (f8 trivial)) (.cons (L7 13 (by decide) _ (f13 trivial)) (.cons (L7 12 (by decide) _ (f12 trivial))
    (.cons (L7 14 (by decide) _ (f14 trivial)) (.cons (L7 10 (by decide) _ (f10 trivial)) (.cons (L7 9 (by decide) _ (f9 trivial))
    (.cons (IPR.eq (L7 16 (by decide) _ (f16 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L7 16 (by decide) _ (f16 trivial)) (IPR.mulN (IPR.const (n := 2)
      (hsps _ (by omega))) (L7 9 (by decide) _ (f9 trivial)) hk2) (hsps _ (by omega))) (by simp))
    (.cons (IPR.eq (L7 18 (by decide) _ (f18 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (L7 19 (by decide) _ (f19 trivial)) (by simp [L2wpCfg.sW]))
    (.cons (IPR.eq (L7 20 (by decide) _ (f20 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.var (g30 trivial)) (by simp [l2wpSn,hrw,L2wpCfg.row]))
    (.cons (IPR.eq (IPR.addN (IPR.var (g30 trivial)) (IPR.const (n := 2) (hsps _ (by omega)))
      (hsps _ (by omega))) (by simp [l2wpSn,hrw,L2wpCfg.row]))
    .nil)))))))))))))))) (by omega) (by dtg)
    fun ret μ8 r8 ⟨d1b,d1m,d1a,d1b2,d1mb,d1c,d1f,d1s,d1l⟩ σ8 _ o8 n8 => ?_
  have hM8 : c.Mem μ8 r8 := hM7.mono ok (fun y hy => d1f y (by rw [c.decW_false]; omega)) d1s
  rw [← n8] at hM8
  have L8 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ8 r8 (v y) z := fun y hy z h =>
    IPR.var (by rw [o8 y (by omega),l7 y hy,h])
  -- the right decoder
  refine IEnds.callI (l2wp_dec_imeets (d := d+1) hInst hd c ok hM8 true hzr' hq)
    (.cons (IPR.var (by rw [o8 29 (by decide),(g29 trivial)])) (.cons (L8 6 (by decide) _ (f6 trivial))
    (.cons (L8 7 (by decide) _ (f7 trivial))
    (.cons (L8 8 (by decide) _ (f8 trivial)) (.cons (L8 13 (by decide) _ (f13 trivial)) (.cons (L8 12 (by decide) _ (f12 trivial))
    (.cons (L8 14 (by decide) _ (f14 trivial)) (.cons (L8 10 (by decide) _ (f10 trivial)) (.cons (L8 9 (by decide) _ (f9 trivial))
    (.cons (IPR.eq (IPR.addN (L8 16 (by decide) _ (f16 trivial)) (L8 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L8 16 (by decide) _ (f16 trivial)) (L8 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp))
    (.cons (IPR.eq (IPR.addN (L8 18 (by decide) _ (f18 trivial)) (L8 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L8 19 (by decide) _ (f19 trivial)) (L8 10 (by decide) _ (f10 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sW]))
    (.cons (IPR.eq (IPR.addN (L8 20 (by decide) _ (f20 trivial)) (L8 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (IPR.var (by rw [o8 30 (by decide),(g30 trivial)]))
      (IPR.const (n := 1) (hsps _ (by omega))) (hsps _ (by omega)))
      (by simp [l2wpSn,hrw,L2wpCfg.row]))
    (.cons (IPR.eq (IPR.addN (IPR.var (by rw [o8 30 (by decide),(g30 trivial)]))
      (IPR.const (n := 3) (hsps _ (by omega))) (hsps _ (by omega)))
      (by simp [l2wpSn,hrw,L2wpCfg.row]; omega))
    .nil)))))))))))))))) (by omega) (by dtg)
    fun ret μ9 r9 ⟨d2b,d2m,d2a,d2b2,d2mb,d2c,d2f,d2s,d2l⟩ σ9 _ o9 n9 => ?_
  rw [n8] at d2f
  have hM9 : c.Mem μ9 r9 := hM8.mono ok (fun y hy => by
    rw [d2f y (by rw [c.decW_true]; omega),n8]) d2s
  rw [← n9] at hM9
  have L9 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ9 r9 (v y) z := fun y hy z h =>
    IPR.var (by rw [o9 y (by omega),o8 y (by omega),l7 y hy,h])
  have hsk0 : c.sk false = 0 := rfl
  have hsk1 : c.sk true = c.G.k := rfl
  have hsW0 : c.sW false = 0 := rfl
  have hsW1 : c.sW true = c.G.W := rfl
  have hsk1' : c.sk (!false) = c.G.k := rfl
  have hsk0' : c.sk (!true) = 0 := rfl
  have hsW1' : c.sW (!false) = c.G.W := rfl
  have hsW0' : c.sW (!true) = 0 := rfl
  -- values of the decoders after both
  have hlen : ∀ z, z < nn*sd → (c.G.cols (c.G.mask z)).length = c.G.k := fun z hz => by
    have hrk : c.G.rank z < c.Bc := by
      have hK2 : 0 < c.G.K2 := by rw [ok.K2]; exact Nat.two_pow_pos _
      have hK4 : 0 < c.G.K4 := by rw [ok.K4]; exact Nat.mul_pos hK2 hK2
      have hwd : 0 < c.G.width := by rw [ok.width]; exact Nat.mul_pos (by have := ok.Bc1; omega) hK4
      have hm : z%c.G.width < c.G.width := Nat.mod_lt _ hwd
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm,← ok.width]; exact hm)
    exact (ok.msk _ hrk).2
  -- the left signs
  refine IEnds.callI (l2wp_signs_imeets (d := d+1) hSigns c ok hM9 false
    (fun t => (c.G.cols (c.G.mask zl)).getD t 0) (fun t => l2wpBit (c.G.w2 zr) t)
    (fun t ht => ⟨by
        rw [n9,d2f _ (by rw [c.decW_true]; omega)]; simpa [hsk0] using d1c t ht,
      c.G.cols_getD_lt _ _ (by rw [hlen zl hzl']; exact ht),
      d2s (d1l _ (c.decW_C false rw _ (by omega) (by omega)))⟩)
    (fun t ht => ⟨by rw [n9]; simpa [hsk1] using d2b2 t ht,
      by unfold l2wpBit; split <;> omega,d2l _ (c.decW_B true rw _ (by omega) (by omega))⟩))
    (.cons (L9 15 (by decide) _ (f15 trivial)) (.cons (L9 10 (by decide) _ (f10 trivial)) (.cons (L9 9 (by decide) _ (f9 trivial))
    (.cons (IPR.eq (L9 20 (by decide) _ (f20 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L9 18 (by decide) _ (f18 trivial)) (L9 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (L9 17 (by decide) _ (f17 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L9 17 (by decide) _ (f17 trivial)) (IPR.mulN (IPR.const (n := 2)
      (hsps _ (by omega))) (L9 9 (by decide) _ (f9 trivial)) hk2) (hsps _ (by omega))) (by simp))
    .nil))))))) (by omega) (by dtg)
    fun ret μ10 r10 ⟨s1v,s1f,s1s,s1l⟩ σ10 _ o10 n10 => ?_
  rw [n9] at s1f
  have hM10 : c.Mem μ10 r10 := hM9.mono ok (fun y hy => by
    rw [s1f y (by rw [c.sgnW_false]; omega),n9]) s1s
  rw [← n10] at hM10
  have L10 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ10 r10 (v y) z := fun y hy z h =>
    IPR.var (by rw [o10 y (by omega),o9 y (by omega),o8 y (by omega),l7 y hy,h])
  -- the right signs
  refine IEnds.callI (l2wp_signs_imeets (d := d+1) hSigns c ok hM10 true
    (fun t => (c.G.cols (c.G.mask zr)).getD t 0) (fun t => l2wpBit (c.G.w2 zl) t)
    (fun t ht => ⟨by
        rw [n10,s1f _ (by rw [c.sgnW_false]; omega)]; simpa [hsk1] using d2c t ht,
      c.G.cols_getD_lt _ _ (by rw [hlen zr hzr']; exact ht),
      s1s (d2l _ (c.decW_C true rw _ (by omega) (by omega)))⟩)
    (fun t ht => ⟨by
        rw [n10,s1f _ (by rw [c.sgnW_false]; omega),d2f _ (by rw [c.decW_true]; omega)]
        simpa [hsk0] using d1b2 t ht,
      by unfold l2wpBit; split <;> omega,
      s1s (d2s (d1l _ (c.decW_B false rw _ (by omega) (by omega))))⟩))
    (.cons (L10 15 (by decide) _ (f15 trivial)) (.cons (L10 10 (by decide) _ (f10 trivial)) (.cons (L10 9 (by decide) _ (f9 trivial))
    (.cons (IPR.eq (IPR.addN (L10 20 (by decide) _ (f20 trivial)) (L10 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (L10 18 (by decide) _ (f18 trivial)) (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L10 17 (by decide) _ (f17 trivial)) (L10 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp [L2wpCfg.sk]))
    (.cons (IPR.eq (IPR.addN (L10 17 (by decide) _ (f17 trivial)) (L10 9 (by decide) _ (f9 trivial)) (hsps _ (by omega)))
      (by simp))
    .nil))))))) (by omega) (by dtg)
    fun ret μ11 r11 ⟨s2v,s2f,s2s,s2l⟩ σ11 _ o11 n11 => ?_
  rw [n10] at s2f
  have L11 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ11 r11 (v y) z := fun y hy z h =>
    IPR.var (by rw [o11 y (by omega),o10 y (by omega),o9 y (by omega),o8 y (by omega),l7 y hy,h])
  -- the A1 and A2 arrays
  have mA : ∀ y, c.A1 ≤ y → y < c.A2 → μ11 y = μ9 y := fun y h1 h2 => by
    rw [s2f y (by rw [c.sgnW_true]; omega),s1f y (by rw [c.sgnW_false]; omega)]
  have hF : ∀ (sdd : Bool) t, t < 2*c.G.k → μ11 (c.A1+c.sk sdd+t) = (c.G.fst zl zr sdd t : ℤ) ∧
      c.G.fst zl zr sdd t ≤ 1 ∧ ((c.A1+c.sk sdd+t : ℕ) : ℤ) ∈ r11 := by
    intro sdd t ht
    have hb1 : ∀ v' u, l2wpBit v' u ≤ 1 := fun v' u => by unfold l2wpBit; split <;> omega
    refine ⟨?_,?_,?_⟩
    · rw [mA _ (by omega) (by cases sdd <;> simp [L2wpCfg.sk] <;> omega)]
      cases sdd
      · simp only [hsk0,L2wpGeo.fst,Bool.false_eq_true,if_false]
        split_ifs with h
        · rw [d2f _ (by rw [c.decW_true]; omega)]; simpa [hsk0] using (d1a t h).1
        · have := (d2a (t-c.G.k) (by omega)).1
          simp only [hsk1] at this
          rwa [show c.A1+c.G.k+(t-c.G.k) = c.A1+0+t by omega] at this
      · simp only [hsk1,L2wpGeo.fst,if_true]
        split_ifs with h
        · simpa [hsk1] using (d2a t h).1
        · rw [d2f _ (by rw [c.decW_true]; omega)]
          have := (d1a (t-c.G.k) (by omega)).2 rfl
          rwa [show c.A1+2*c.G.k+(t-c.G.k) = c.A1+c.G.k+t by omega] at this
    · cases sdd <;> simp only [L2wpGeo.fst] <;> split_ifs <;> exact hb1 _ _
    · refine s2s (s1s ?_)
      cases sdd
      · simp only [hsk0]
        by_cases h : t < c.G.k
        · exact d2s (d1l _ (c.decW_A false rw _ (by simp [hsk0]) (by simp [hsk0]; omega)))
        · exact d2l _ (c.decW_A true rw _ (by simp [hsk1]; omega) (by simp [hsk1]; omega))
      · simp only [hsk1]
        by_cases h : t < c.G.k
        · exact d2l _ (c.decW_A true rw _ (by simp [hsk1]) (by simp [hsk1]; omega))
        · exact d2s (d1l _ (c.decW_A' false rw _ (by simp; omega) (by simp; omega)))
  have hS : ∀ (sdd : Bool) t, t < 2*c.G.k → μ11 (c.A2+c.sk sdd+t) = (c.G.snd zl zr sdd t : ℤ) ∧
      c.G.snd zl zr sdd t ≤ 1 ∧ ((c.A2+c.sk sdd+t : ℕ) : ℤ) ∈ r11 := by
    intro sdd t ht
    have hsg : ∀ za zb u, c.G.sgn za zb u ≤ 1 := fun za zb u => by
      unfold L2wpGeo.sgn; omega
    refine ⟨?_,?_,?_⟩
    · cases sdd
      · simp only [hsk0,L2wpGeo.snd,Bool.false_eq_true,if_false]
        split_ifs with h
        · rw [s2f _ (by rw [c.sgnW_true]; omega)]; simpa [L2wpGeo.sgn,hsk0] using (s1v t h).1
        · have := (s2v (t-c.G.k) (by omega)).1
          simp only [hsk1] at this
          rw [show c.A2+0+t = c.A2+c.G.k+(t-c.G.k) by omega,this]; simp [L2wpGeo.sgn]
      · simp only [hsk1,L2wpGeo.snd,if_true]
        split_ifs with h
        · simpa [hsk1,L2wpGeo.sgn] using (s2v t h).1
        · rw [s2f _ (by rw [c.sgnW_true]; omega)]
          have := (s1v (t-c.G.k) (by omega)).2 rfl
          rw [show c.A2+c.G.k+t = c.A2+2*c.G.k+(t-c.G.k) by omega,this]; simp [L2wpGeo.sgn]
    · cases sdd <;> simp only [L2wpGeo.snd] <;> split_ifs <;> exact hsg _ _ _
    · cases sdd
      · simp only [hsk0]
        by_cases h : t < c.G.k
        · exact s2s (s1l _ (by rw [c.sgnW_false]; omega))
        · have := s2l (c.A2+0+t) (by rw [c.sgnW_true]; omega); exact this
      · simp only [hsk1]
        by_cases h : t < c.G.k
        · exact s2l _ (by rw [c.sgnW_true]; omega)
        · exact s2s (s1l _ (by rw [c.sgnW_false]; omega))
  -- the keys
  refine IEnds.callI (l2wp_keys_imeets (d := d+1) hKeys hKey' (by omega) c ok hq
    (fun sdd => c.G.fst zl zr sdd) (fun sdd => c.G.snd zl zr sdd) (by rw [← n11] at hF; exact hF)
    (by rw [← n11] at hS; exact hS))
    (.cons (L11 16 (by decide) _ (f16 trivial)) (.cons (L11 17 (by decide) _ (f17 trivial)) (.cons (L11 9 (by decide) _ (f9 trivial))
    (.cons (L11 11 (by decide) _ (f11 trivial))
    (.cons (IPR.eq (IPR.addN (IPR.var (by rw [o11 30 (by decide),o10 30 (by decide),
      o9 30 (by decide),o8 30 (by decide),(g30 trivial)])) (IPR.const (n := 4) (hsps _ (by omega)))
      (hsps _ (by omega))) (by simp [hrw,L2wpCfg.row]))
    .nil))))) (by omega) (by dtg)
    fun ret μ12 r12 ⟨kv,kf,ks,kl⟩ σ12 _ o12 n12 => ?_
  rw [n11] at kf
  refine IEnds.setLP (IPR.const (n := 0) (hsps 0 (by omega))) (by dtg) fun σf _ _ nf => ?_
  rw [nf,n12]
  -- the row values
  have rowv : ∀ y, rw ≤ y → y < rw+4 → μ12 y = μ9 y := fun y h1 h2 => by
    rw [kf y (by unfold Outside; omega),s2f y (by rw [c.sgnW_true]; omega),
      s1f y (by rw [c.sgnW_false]; omega)]
  refine ⟨⟨?_,?_,?_,?_,fun sdd opp st hst => ?_⟩,fun y hy => ?_,
    (((((hs.trans d1s).trans d2s).trans s1s).trans s2s).trans ks),fun t ht => ?_⟩
  · rw [rowv _ le_rfl (by omega),d2f _ (by rw [c.decW_true]; omega),hzlq]
    simpa [l2wpSn] using d1b
  · rw [rowv _ (by omega) (by omega),hzrq]; simpa [l2wpSn] using d2b
  · rw [rowv _ (by omega) (by omega),d2f _ (by rw [c.decW_true]; omega),hzlq]
    simpa [l2wpSn] using d1m
  · rw [rowv _ (by omega) (by omega),hzrq]
    have := d2m; simp only [l2wpSn,if_true] at this
    rwa [show rw+2+1 = rw+3 by omega] at this
  · rw [hzlq,hzrq]; exact kv sdd opp st hst
  · have hy' : y < c.E := by rcases hy with h|h <;> omega
    have hyr : y < rw ∨ rw+c.S ≤ y := by rcases hy with h|⟨-,-,h⟩ <;> [omega; exact h]
    rw [kf y (by unfold Outside; omega),s2f y (by rw [c.sgnW_true]; omega),
      s1f y (by rw [c.sgnW_false]; omega),d2f y (by rw [c.decW_true]; omega),
      d1f y (by rw [c.decW_false]; omega),]
    exact hk y hy'
  · by_cases h4 : t < 4
    · have : ((rw+t : ℕ) : ℤ) ∈ r9 := by
        interval_cases t
        · exact d2s (d1l _ (by rw [c.decW_false]; omega))
        · exact d2l _ (by rw [c.decW_true]; omega)
        · exact d2s (d1l _ (by rw [c.decW_false]; omega))
        · exact d2l _ (by rw [c.decW_true]; omega)
      exact ks (s2s (s1s this))
    · have := kl (t-4) (by omega)
      rwa [show rw+4+(t-4) = rw+t by omega] at this


set_option maxHeartbeats 8000000 in
/-- (part) One pair: row `q = i·n+j` of the table. -/
theorem l2wp_pair_imeets {b : ℕ} (hInst : Installed P b (l2wipLib b)) (hd : d+1 < lim.depth)
    (c : L2wpCfg) (ok : c.Ok lim) {μ : ℕ → ℤ} {r : Set ℤ} (hM : c.Mem μ r) {i j : ℕ}
    (hi : i < c.G.n) (hj : j < c.G.n) (hV : |μ (c.ab+(i*c.G.n+j))| ≤ (c.U : ℤ)) :
    IMeets lim P (b+13) d (c.pairVals i j) μ r (l2wpPairTime c.U c.LP c.G.k) (fun _ μ' r' =>
      c.RowOk μ' (i*c.G.n+j) ((μ (c.ab+(i*c.G.n+j))%(c.p : ℤ)).toNat) ∧
      (∀ y, (y < c.A1 ∨ (c.pt ≤ y ∧ y < c.E ∧ Outside (c.row (i*c.G.n+j)) c.S y)) → μ' y = μ y) ∧
      r ⊆ r' ∧ ∀ t < c.S, ((c.row (i*c.G.n+j)+t : ℕ) : ℤ) ∈ r') := by
  obtain ⟨-,-,-,-,-,hEmod,hDiv,-,-,hSigns,hKey',hKeys,hDec,hPair⟩ := l2wipLib_get hInst
  refine IMeets.of_body hPair ?_
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := c.lay
  have hroom := ok.room
  have hsp := ok.sp
  have hbig := ok.big
  have hkW := ok.kW
  have hWL := ok.WL
  have hn1 := ok.n1
  have hs1 := ok.side1
  have hps := ok.pside
  have hp1 := ok.p1
  have hab := ok.ab
  set nn := c.G.n with hnn
  set sd := c.G.side with hsdd
  set kk := c.G.k with hkk
  set q := i*nn+j with hqd
  have hq : q < nn*nn := by
    have : (i+1)*nn ≤ nn*nn := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul,Nat.one_mul] at this; omega
  have hqn : q%nn = j := by
    rw [hqd,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]
  have hqd' : q/nn = i := by
    rw [hqd,Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hj,Nat.zero_add]
  set rw := c.row q with hrw
  have hrowS : rw+c.S ≤ c.rc := by
    have : (q+1)*c.S ≤ nn*nn*c.S := Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul,Nat.one_mul] at this
    simp only [hrw,L2wpCfg.row]; omega
  have hptrw : c.pt ≤ rw := by simp only [hrw,L2wpCfg.row]; omega
  have hsps : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy => by
    have : ((y : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hy
    omega
  have h2LP : 1 ≤ 2^c.LP := Nat.one_le_two_pow
  have hns : nn*sd ≤ 2^c.LP := ok.nside
  have hsLP : sd ≤ 2^c.LP := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hns
  have hwdW : ((sd*2^c.LP : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) ok.wDiv
  have hsL : ∀ y : ℕ, y ≤ sd*2^c.LP → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hwdW
  have hssL : sd*sd ≤ sd*2^c.LP := Nat.mul_le_mul_left _ hsLP
  have hLPs : 2^c.LP ≤ sd*2^c.LP := Nat.le_mul_of_pos_left _ (by omega)
  -- the frame
  set σ0 : State := ⟨frame (c.pairVals i j),μ⟩ with hσ0
  have f0 : True → σ0.loc 0 = ((i : ℕ) : ℤ) := fun _ => rfl
  have f1 : True → σ0.loc 1 = ((j : ℕ) : ℤ) := fun _ => rfl
  have f2 : True → σ0.loc 2 = ((nn : ℕ) : ℤ) := fun _ => rfl
  have f3 : True → σ0.loc 3 = ((c.ab : ℕ) : ℤ) := fun _ => rfl
  have f4 : True → σ0.loc 4 = ((c.p : ℕ) : ℤ) := fun _ => rfl
  have f5 : True → σ0.loc 5 = ((sd : ℕ) : ℤ) := fun _ => rfl
  have f6 : True → σ0.loc 6 = ((c.G.width : ℕ) : ℤ) := fun _ => rfl
  have f7 : True → σ0.loc 7 = ((c.G.K4 : ℕ) : ℤ) := fun _ => rfl
  have f8 : True → σ0.loc 8 = ((c.G.K2 : ℕ) : ℤ) := fun _ => rfl
  have f9 : True → σ0.loc 9 = ((kk : ℕ) : ℤ) := fun _ => rfl
  have f10 : True → σ0.loc 10 = ((c.G.W : ℕ) : ℤ) := fun _ => rfl
  have f11 : True → σ0.loc 11 = ((c.G.Win : ℕ) : ℤ) := fun _ => rfl
  have f12 : True → σ0.loc 12 = ((c.LP : ℕ) : ℤ) := fun _ => rfl
  have f13 : True → σ0.loc 13 = ((c.pw : ℕ) : ℤ) := fun _ => rfl
  have f14 : True → σ0.loc 14 = ((c.srt : ℕ) : ℤ) := fun _ => rfl
  have f15 : True → σ0.loc 15 = ((c.xi : ℕ) : ℤ) := fun _ => rfl
  have f16 : True → σ0.loc 16 = ((c.A1 : ℕ) : ℤ) := fun _ => rfl
  have f17 : True → σ0.loc 17 = ((c.A2 : ℕ) : ℤ) := fun _ => rfl
  have f18 : True → σ0.loc 18 = ((c.B2 : ℕ) : ℤ) := fun _ => rfl
  have f19 : True → σ0.loc 19 = ((c.MB : ℕ) : ℤ) := fun _ => rfl
  have f20 : True → σ0.loc 20 = ((c.CB : ℕ) : ℤ) := fun _ => rfl
  have f21 : True → σ0.loc 21 = ((c.pt : ℕ) : ℤ) := fun _ => rfl
  have f22 : True → σ0.loc 22 = ((c.S : ℕ) : ℤ) := fun _ => rfl
  have f23 : True → σ0.loc 23 = ((c.E : ℕ) : ℤ) := fun _ => rfl
  unfold l2wpPairBody
  -- q and the AB entry
  have eq : IPR lim σ0 r (v 0 *' v 2 +' v 1) ((q : ℕ) : ℤ) :=
    IPR.addN (IPR.mulN (IPR.var (f0 trivial)) (IPR.var (f2 trivial)) (hsps _ (by
      have : i*nn ≤ q := Nat.le_add_right _ _
      omega))) (IPR.var (f1 trivial)) (hsps _ (by omega))
  refine IEnds.setI eq (by dtp) fun σ1 a1 o1 n1 => ?_
  replace a1 : True → _ := fun _ => a1
  set xv := μ (c.ab+q) with hxv
  refine IEnds.setI (IPR.load (w := xv) (IPR.addN (IPR.var (by rw [o1 3 (by decide),(f3 trivial)]))
    (IPR.var (a1 trivial)) (hsps _ (by omega))) (by omega) (by rw [n1]) (hM.2.2.2 q hq)) (by dtp)
    fun σ2 a2 o2 n2 => ?_
  replace a2 : True → _ := fun _ => a2
  have l2 : ∀ y < 24, σ2.loc y = σ0.loc y := fun y hy => by rw [o2 y (by omega),o1 y (by omega)]
  -- the residue
  have F : Emod.Pre lim c.p c.U c.E := ⟨hp1,hsp,ok.wEmod,hroom⟩
  have hER : emodRounds xv.natAbs c.p ≤ Nat.log 2 (c.U+1)+1 :=
    emodRounds_le (Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact hV))
  refine IEnds.callI (l2wp_emod_imeets (d := d+1) hEmod F hV)
    (.cons (IPR.var (a2 trivial)) (.cons (IPR.var (by rw [l2 4 (by decide),(f4 trivial)]))
      (.cons (IPR.var (by rw [l2 23 (by decide),(f23 trivial)])) .nil))) (by omega) (by dtp)
    fun ret μ3 r3 ⟨hret,hk3,hs3⟩ σ3 a3 o3 n3 => ?_
  replace a3 : True → _ := fun _ => a3
  rw [n2,n1] at hk3
  set res := (xv%(c.p : ℤ)).toNat with hres
  have hres' : xv%(c.p : ℤ) = (res : ℤ) := by
    rw [hres,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have hresp : res < c.p := by
    have := Int.emod_lt_of_pos xv (show (0 : ℤ) < c.p by omega)
    omega
  have a3' : σ3.loc 26 = res := by rw [(a3 trivial),hret,hres']
  replace a3' : True → _ := fun _ => a3'
  have l3 : ∀ y < 24, σ3.loc y = σ0.loc y := fun y hy => by rw [o3 y (by omega),l2 y hy]
  have hM3 : c.Mem μ3 r3 := hM.mono ok (fun y hy => hk3 y (by omega)) hs3
  rw [← n3] at hM3
  -- the two positions
  refine IEnds.callI (l2wp_div_imeets (d := d+1) hDiv (a := res) (m := sd) (pw := c.pw)
    (L := c.LP) hs1 (by omega) hM3.2.2.1 (by omega) hsp hwdW)
    (.cons (IPR.var (a3' trivial)) (.cons (IPR.var (by rw [l3 5 (by decide),(f5 trivial)]))
      (.cons (IPR.var (by rw [l3 13 (by decide),(f13 trivial)]))
      (.cons (IPR.var (by rw [l3 12 (by decide),(f12 trivial)])) .nil)))) (by omega) (by dtp)
    fun ret μ4 r4 ⟨hret,hμ4,hr4⟩ σ4 a4 o4 n4 => ?_
  replace a4 : True → _ := fun _ => a4
  rw [hμ4] at n4; subst r4
  have a4' : σ4.loc 27 = (res/sd : ℕ) := by rw [(a4 trivial),hret]
  replace a4' : True → _ := fun _ => a4'
  have l4 : ∀ y < 24, σ4.loc y = σ0.loc y := fun y hy => by rw [o4 y (by omega),l3 y hy]
  have hrs : res/sd < sd := Nat.div_lt_of_lt_mul (by omega)
  set zl := res%sd+sd*j with hzl
  set zr := res/sd+sd*i with hzr
  have hzl' : zl < nn*sd := by
    have := Nat.mod_lt res (show 0 < sd by omega)
    have : sd*(j+1) ≤ sd*nn := Nat.mul_le_mul_left _ hj
    rw [Nat.mul_add,Nat.mul_one] at this; rw [Nat.mul_comm]; omega
  have hzr' : zr < nn*sd := by
    have : sd*(i+1) ≤ sd*nn := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_add,Nat.mul_one] at this; rw [Nat.mul_comm]; omega
  have hsj : sd*j ≤ nn*sd := by
    have : sd*j ≤ sd*nn := Nat.mul_le_mul_left _ hj.le
    rw [Nat.mul_comm nn]; exact this
  have hsi : sd*i ≤ nn*sd := by
    have : sd*i ≤ sd*nn := Nat.mul_le_mul_left _ hi.le
    rw [Nat.mul_comm nn]; exact this
  have hzlv : res - sd*(res/sd) + sd*j = zl := by rw [hzl, Nat.mod_def]
  refine IEnds.setI (IPR.eq (IPR.addN (IPR.subN (IPR.var (by rw [o4 26 (by decide),(a3' trivial)]))
    (IPR.mulN (IPR.var (by rw [l4 5 (by decide),(f5 trivial)])) (IPR.var (a4' trivial)) (hsL _ (by
      have := Nat.mul_div_le res sd; omega))) (Nat.mul_div_le res sd) (hsL _ (by omega)))
    (IPR.mulN (IPR.var (by rw [l4 5 (by decide),(f5 trivial)])) (IPR.var (by rw [l4 1 (by decide),(f1 trivial)]))
      (hsL _ (by omega))) (hsL _ (by have := Nat.sub_le res (sd*(res/sd)); omega)))
    (show (((res-sd*(res/sd))+sd*j : ℕ) : ℤ) = (zl : ℤ) by rw [hzl,Nat.mod_def]))
    (by dtp) fun σ5 a5 o5 n5 => ?_
  replace a5 : True → _ := fun _ => a5
  refine IEnds.setI (IPR.addN (IPR.var (by rw [o5 27 (by decide),(a4' trivial)]))
    (IPR.mulN (IPR.var (by rw [o5 5 (by decide),l4 5 (by decide),(f5 trivial)]))
      (IPR.var (by rw [o5 0 (by decide),l4 0 (by decide),(f0 trivial)])) (hsL _ (by omega)))
    (hsL _ (by omega))) (by dtp) fun σ6 a6 o6 n6 => ?_
  replace a6 : True → _ := fun _ => a6
  have l6 : ∀ y < 24, σ6.loc y = σ0.loc y := fun y hy => by
    rw [o6 y (by omega),o5 y (by omega),l4 y hy]
  have hqS : q*c.S ≤ nn*nn*c.S := Nat.mul_le_mul_right _ hq.le
  refine IEnds.setI (IPR.addN (IPR.var (by rw [l6 21 (by decide),(f21 trivial)]))
    (IPR.mulN (IPR.var (by rw [o6 24 (by decide),o5 24 (by decide),o4 24 (by decide),
      o3 24 (by decide),o2 24 (by decide),(a1 trivial)])) (IPR.var (by rw [l6 22 (by decide),(f22 trivial)]))
      (hsps _ (by omega))) (hsps _ (by omega))) (by dtp) fun σ7 a7 o7 n7 => ?_
  replace a7 : True → _ := fun _ => a7
  have l7 : ∀ y < 24, σ7.loc y = σ0.loc y := fun y hy => by rw [o7 y (by omega),l6 y hy]
  have g28 : σ7.loc 28 = zl := by rw [o7 28 (by decide),o6 28 (by decide),(a5 trivial)]
  replace g28 : True → _ := fun _ => g28
  have g29 : σ7.loc 29 = zr := by rw [o7 29 (by decide),(a6 trivial)]
  replace g29 : True → _ := fun _ => g29
  have g30 : σ7.loc 30 = ((c.pt+q*c.S : ℕ) : ℤ) := (a7 trivial)
  replace g30 : True → _ := fun _ => g30
  have hmem7 : σ7.mem = σ3.mem := by rw [n7,n6,n5,n4]
  have hA1rw : c.A1 ≤ rw := by omega
  have hM7 : c.Mem σ7.mem r3 := by rw [hmem7]; exact hM3
  have L7 : ∀ y < 24, ∀ z : ℤ, σ0.loc y = z → IPR lim σ7 r3 (v y) z := fun y hy z h =>
    IPR.var (by rw [l7 y hy,h])
  have hzlq : c.G.zl res q = zl := by show res%sd+sd*(q%nn) = zl; rw [hqn,hzl]
  have hzrq : c.G.zr res q = zr := by show res/sd+sd*(q/nn) = zr; rw [hqd',hzr]
  exact l2wp_pair_tail hInst hd c ok hi hj hM7 l7 (g28 trivial) (g29 trivial) (g30 trivial) hzlq hzrq hzl' hzr'
    (fun y hy => by rw [hmem7,n3]; exact hk3 y hy) hs3 (by rw [← hkk]; dtp)

end Procs

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IPairsLoops` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, pairs: the entry loops

`l2wp_powers`: the powers table `2^t` at `pw`. `l2wp_pairs`: the `n²` pair calls.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem L2wpCfg.RowOk.frame {c : L2wpCfg} {μ μ' : ℕ → ℤ} {q res : ℕ} (h : c.RowOk μ q res)
    (hf : ∀ t < c.S, μ' (c.row q+t) = μ (c.row q+t)) : c.RowOk μ' q res := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  have hS : c.S = 4+4*c.G.k := rfl
  have e0 : μ' (c.row q) = μ (c.row q) := by simpa using hf 0 (by omega)
  refine ⟨by rw [e0]; exact h0,by rw [hf 1 (by omega)]; exact h1,by rw [hf 2 (by omega)]; exact h2,
    by rw [hf 3 (by omega)]; exact h3,fun sd opp st hst => ?_⟩
  have ht := l2wp_tau_lt c.G.k sd opp st hst
  have := hf (4+l2wTau c.G.k sd opp st) (by omega)
  rw [show c.row q+4+l2wTau c.G.k sd opp st = c.row q+(4+l2wTau c.G.k sd opp st) by ring,this,
    show c.row q+(4+l2wTau c.G.k sd opp st) = c.row q+4+l2wTau c.G.k sd opp st by ring]
  exact h4 sd opp st hst

section Loops

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
/-- The powers table: `mem (pw+t) = 2^t` for `t < LP`. -/
theorem l2wp_powers {c : L2wpCfg} {vals : List ℕ} {σ : State} {r0 : Set ℤ} {rest : Stmt}
    {Q : State → Set ℤ → Prop} {T : ℕ} (hR : L2wpRegsAt vals 34 σ.loc)
    (h22 : vals.getD 22 0 = c.LP) (h23 : vals.getD 23 0 = c.pw)
    (hroom : c.pw+c.LP ≤ lim.space) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hwP : ((2^c.LP : ℕ) : ℤ) ≤ lim.word) (hT : 17*c.LP+20 ≤ T)
    (h : ∀ (σ' : State) (r' : Set ℤ), L2wpRegsAt vals 34 σ'.loc →
      (∀ t < c.LP, σ'.mem (c.pw+t) = ((2^t : ℕ) : ℤ) ∧ ((c.pw+t : ℕ) : ℤ) ∈ r') →
      (∀ y, (y < c.pw ∨ c.pw+c.LP ≤ y) → σ'.mem y = σ.mem y) → r0 ⊆ r' →
      IEnds lim P d rest σ' r' (T-(17*c.LP+20)) Q) :
    IEnds lim P d (.set 34 (k 1) ;;
      .for 35 (v 22) (.store (v 23 +' v 35) (v 34) ;; .set 34 (v 34 +' v 34)) ;; rest) σ r0 T Q := by
  have hLP2 : c.LP < 2^c.LP := Nat.lt_two_pow_self
  have hw2 : ∀ y : ℕ, y ≤ 2^c.LP → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hwP
  have hws : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsp
  refine IEnds.setI (IPR.const (n := 1) (hw2 1 Nat.one_le_two_pow)) (by pcost)
    fun σ1 a1 o1 n1 => ?_
  have R1 : L2wpRegsAt vals 34 σ1.loc := hR.frame fun y hy => o1 y (by omega)
  refine IEnds.thenI (17*c.LP+6) (IEnds.for (i := 35) (hi := v 22) (n := c.LP) (b := 9)
    (Q := fun σ' r' => L2wpRegsAt vals 34 σ'.loc ∧
      (∀ t < c.LP, σ'.mem (c.pw+t) = ((2^t : ℕ) : ℤ) ∧ ((c.pw+t : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (y < c.pw ∨ c.pw+c.LP ≤ y) → σ'.mem y = σ.mem y) ∧ r0 ⊆ r')
    (fun j σ' r' => L2wpRegsAt vals 34 σ'.loc ∧ σ'.loc 34 = ((2^j : ℕ) : ℤ) ∧
      (∀ t < j, σ'.mem (c.pw+t) = ((2^t : ℕ) : ℤ) ∧ ((c.pw+t : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (y < c.pw ∨ c.pw+j ≤ y) → σ'.mem y = σ.mem y) ∧ r0 ⊆ r') ?_ ?_ ?_ ?_
    (hw2 _ hLP2.le) (by pcost)) (by pcost) ?_
  · refine ⟨R1.frame fun y hy => ?_,?_,fun t ht => absurd ht (by omega),
      fun y _ => by simp only; rw [n1],subset_rfl⟩
    · simp only [Function.update_apply,if_neg (show y ≠ 35 by omega)]
    · simp only [Function.update_apply,if_neg (show (34 : ℕ) ≠ 35 by decide),a1]; norm_num
  · rintro j σ' r' hj h35 ⟨Rj,l34,hv,hf,hs⟩
    refine IEnds.storeI (b := c.pw+j) (IPR.addN (Rj.ipr 23 (by decide) (by decide) h23)
      (IPR.var h35) (hws _ (by omega))) (IPR.var l34) (by omega) (by pcost)
      fun σa la ma fa => ?_
    have l34' : σa.loc 34 = ((2^j : ℕ) : ℤ) := by rw [la]; exact l34
    have h2j : 2^(j+1) ≤ 2^c.LP := Nat.pow_le_pow_right (by norm_num) hj
    refine IEnds.setLP (IPR.eq (IPR.addN (IPR.var l34') (IPR.var l34') (hw2 _ (by
      rw [pow_succ] at h2j; omega))) (z' := ((2^(j+1) : ℕ) : ℤ)) (by rw [pow_succ]; push_cast; ring)) (by pcost)
      fun σb lb ob mb => ?_
    refine ⟨by rw [ob 35 (by decide),la]; exact h35,Rj.frame fun y hy => ?_,?_,
      fun t ht => ?_,fun y hy => ?_,hs.trans (Set.subset_insert _ _)⟩
    · simp only [Function.update_apply,if_neg (show y ≠ 35 by omega)]
      rw [ob y (by omega),la]
    · simp only [Function.update_apply,if_neg (show (34 : ℕ) ≠ 35 by decide)]; exact lb
    · simp only
      rw [mb]
      by_cases htj : t = j
      · subst htj; exact ⟨ma,Set.mem_insert _ _⟩
      · rw [fa _ (by omega)]
        exact ⟨(hv t (by omega)).1,Set.mem_insert_of_mem _ (hv t (by omega)).2⟩
    · simp only
      rw [mb,fa _ (by omega)]
      exact hf y (by omega)
  · rintro σ' r' - ⟨Rj,-,hv,hf,hs⟩
    exact ⟨Rj,hv,hf,hs⟩
  · rintro j σ' r' hj h35 ⟨Rj,-⟩
    exact Rj.ipr 22 (by decide) (by decide) h22
  · rintro σ' r' ⟨Rq,hv,hf,hs⟩
    refine (h σ' r' Rq hv (fun y hy => by rw [hf y hy]) hs).mono (by pcost) (fun _ _ h => h)

theorem L2wpCfg.row_lt (c : L2wpCfg) {q q' t : ℕ} (hq : q < q') (ht : t < c.S) :
    c.row q+t < c.row q' := by
  have : (q+1)*c.S ≤ q'*c.S := Nat.mul_le_mul_right _ hq
  simp only [L2wpCfg.row]; rw [Nat.succ_mul] at this; omega

theorem L2wpCfg.row_E (c : L2wpCfg) {q t : ℕ} (hq : q < c.G.n*c.G.n) (ht : t < c.S) :
    c.pt ≤ c.row q+t ∧ c.row q+t < c.E := by
  have := c.row_lt hq ht
  simp only [L2wpCfg.row, L2wpCfg.E, L2wpCfg.rc] at this ⊢; omega

theorem L2wpCfg.Mem.frame {c : L2wpCfg} (ok : c.Ok lim) {μ μ' : ℕ → ℤ} {r r' : Set ℤ}
    (h : c.Mem μ r) (hf : ∀ y < c.A1, μ' y = μ y) (hr : r ⊆ r') : c.Mem μ' r' := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hsrt := ok.srt
  have hxi := ok.xi
  have hab := ok.ab
  have hA : c.A1 = c.pw+c.LP := rfl
  refine ⟨fun t ht => ?_,fun i hi j hj => ?_,fun b hb => ?_,fun q hq => hr (h4 q hq)⟩
  · rw [hf _ (by omega)]; exact ⟨(h1 t ht).1,hr (h1 t ht).2⟩
  · have : i*c.G.W+j < c.G.k*c.G.W := by
      have := Nat.mul_le_mul_right c.G.W (show i+1 ≤ c.G.k by omega)
      rw [Nat.succ_mul] at this; omega
    rw [hf _ (by omega)]; exact ⟨(h2 i hi j hj).1,hr (h2 i hi j hj).2⟩
  · rw [hf _ (by omega)]; exact ⟨(h3 b hb).1,hr (h3 b hb).2⟩

/-- The time of the pair loops. -/
def l2wpLoopTime (c : L2wpCfg) : ℕ :=
  c.G.n*(1+(c.G.n*(1+(l2wpPairTime c.U c.LP c.G.k+26)+7)+1+5)+7)+1+5

set_option maxHeartbeats 4000000 in
/-- The pair loops: row `q` of the table for every `q < n²`. -/
theorem l2wp_pairs {b : ℕ} (hInst : Installed P b (l2wipLib b)) (hd : d+2 < lim.depth)
    {c : L2wpCfg} (ok : c.Ok lim) {rr lay stop s Mm a L : ℕ} {σ : State} {r0 : Set ℤ}
    {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ}
    (hR : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ.loc) (hM : c.Mem σ.mem r0)
    (hV : ∀ q < c.G.n*c.G.n, |σ.mem (c.ab+q)| ≤ (c.U : ℤ)) (hT : l2wpLoopTime c ≤ T)
    (h : ∀ (σ' : State) (r' : Set ℤ), L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ'.loc →
      (∀ y < c.A1, σ'.mem y = σ.mem y) → r0 ⊆ r' →
      (∀ q < c.G.n*c.G.n, c.RowOk σ'.mem q ((σ.mem (c.ab+q)%(c.p : ℤ)).toNat)) →
      (∀ q < c.G.n*c.G.n, ∀ t < c.S, ((c.row q+t : ℕ) : ℤ) ∈ r') →
      IEnds lim P d rest σ' r' (T-l2wpLoopTime c) Q) :
    IEnds lim P d (.for 36 (v 8) (.for 37 (v 8) (.call (b+13) l2wpPairArgs 38)) ;; rest)
      σ r0 T Q := by
  have hroom := ok.room
  have hsp := ok.sp
  have hab := ok.ab
  have hn1 := ok.n1
  have hA : c.A1 = c.pw+c.LP := rfl
  have hnn : c.G.n ≤ c.G.n*c.G.n := Nat.le_mul_of_pos_left _ (by omega)
  have hpwE : c.pw ≤ c.E := by
    simp only [L2wpCfg.E,L2wpCfg.rc,L2wpCfg.pt,L2wpCfg.CB,L2wpCfg.MB,L2wpCfg.B2,L2wpCfg.A2,
      L2wpCfg.A1]; omega
  have hnw : ((c.G.n : ℕ) : ℤ) ≤ lim.word := by
    have : ((c.G.n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show c.G.n ≤ lim.space by omega)
    omega
  have hd' : d+1+1 < lim.depth := by omega
  -- the invariant shared by both loops: rows `q < m` are done
  let I : ℕ → State → Set ℤ → Prop := fun m σ' r' =>
    L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ'.loc ∧ (∀ y < c.A1, σ'.mem y = σ.mem y) ∧
      r0 ⊆ r' ∧ (∀ q < m, c.RowOk σ'.mem q ((σ.mem (c.ab+q)%(c.p : ℤ)).toNat)) ∧
      (∀ q < m, ∀ t < c.S, ((c.row q+t : ℕ) : ℤ) ∈ r')
  refine IEnds.thenI (l2wpLoopTime c) (IEnds.for (i := 36) (hi := v 8) (n := c.G.n)
    (b := c.G.n*(1+(l2wpPairTime c.U c.LP c.G.k+26)+7)+1+5)
    (Q := fun σ' r' => I (c.G.n*c.G.n) σ' r')
    (fun i σ' r' => I (i*c.G.n) σ' r') ?_ ?_ ?_ ?_ hnw (by simp only [l2wpLoopTime,Expr.cost]; omega))
    hT ?_
  · refine ⟨hR.frame fun y hy => ?_,fun y _ => rfl,subset_rfl,fun q hq => absurd hq (by omega),
      fun q hq => absurd hq (by omega)⟩
    simp only [Function.update_apply,if_neg (show y ≠ 36 by omega)]
  · rintro i σi ri hi l36 Ii
    refine (IEnds.for (i := 37) (hi := v 8) (n := c.G.n)
      (b := l2wpPairTime c.U c.LP c.G.k+26)
      (Q := fun σ' r' => σ'.loc 36 = i ∧
        I ((i+1)*c.G.n) { σ' with loc := Function.update σ'.loc 36 ((i : ℤ)+1) } r')
      (fun j σ' r' => σ'.loc 36 = i ∧ I (i*c.G.n+j) σ' r') ?_ ?_ ?_ ?_ hnw
      (by simp only [Expr.cost]; omega))
    · obtain ⟨Rq,hf,hs,hok,hlv⟩ := Ii
      refine ⟨by simp only [Function.update_apply,if_neg (show (36 : ℕ) ≠ 37 by decide)]; exact l36,
        Rq.frame fun y hy => ?_,hf,hs,fun q hq => hok q (by omega),fun q hq => hlv q (by omega)⟩
      simp only [Function.update_apply,if_neg (show y ≠ 37 by omega)]
    · rintro j σj rj hj l37 ⟨l36',Rq,hf,hs,hok,hlv⟩
      have hq : i*c.G.n+j < c.G.n*c.G.n := by
        have := Nat.mul_le_mul_right c.G.n (show i+1 ≤ c.G.n by omega)
        rw [Nat.succ_mul] at this; omega
      have hab' : c.ab+(i*c.G.n+j) < c.A1 := by omega
      have hM' : c.Mem σj.mem rj := hM.frame ok hf hs
      have hV' : |σj.mem (c.ab+(i*c.G.n+j))| ≤ (c.U : ℤ) := by rw [hf _ hab']; exact hV _ hq
      have hargs := IPR.args (lim := lim) (σ := σj) (r := rj) (es := l2wpPairArgs)
        (zs := c.pairVals i j) (.cons (IPR.var l36') (.cons (IPR.var l37) (.cons (Rq.ipr 8 (by decide) (by decide) (w := c.G.n) rfl) (.cons (Rq.ipr 9 (by decide) (by decide) (w := c.ab) rfl) (.cons (Rq.ipr 11 (by decide) (by decide) (w := c.p) rfl) (.cons (Rq.ipr 16 (by decide) (by decide) (w := c.G.side) rfl) (.cons (Rq.ipr 19 (by decide) (by decide) (w := c.G.width) rfl) (.cons (Rq.ipr 18 (by decide) (by decide) (w := c.G.K4) rfl) (.cons (Rq.ipr 17 (by decide) (by decide) (w := c.G.K2) rfl) (.cons (Rq.ipr 14 (by decide) (by decide) (w := c.G.k) rfl) (.cons (Rq.ipr 13 (by decide) (by decide) (w := c.G.W) rfl) (.cons (Rq.ipr 20 (by decide) (by decide) (w := c.G.Win) rfl) (.cons (Rq.ipr 22 (by decide) (by decide) (w := c.LP) rfl) (.cons (Rq.ipr 23 (by decide) (by decide) (w := c.pw) rfl) (.cons (Rq.ipr 5 (by decide) (by decide) (w := c.srt) rfl) (.cons (Rq.ipr 6 (by decide) (by decide) (w := c.xi) rfl) (.cons (Rq.ipr 24 (by decide) (by decide) (w := c.A1) rfl) (.cons (Rq.ipr 25 (by decide) (by decide) (w := c.A2) rfl) (.cons (Rq.ipr 26 (by decide) (by decide) (w := c.B2) rfl) (.cons (Rq.ipr 27 (by decide) (by decide) (w := c.MB) rfl) (.cons (Rq.ipr 28 (by decide) (by decide) (w := c.CB) rfl) (.cons (Rq.ipr 29 (by decide) (by decide) (w := c.pt) rfl) (.cons (Rq.ipr 30 (by decide) (by decide) (w := c.S) rfl) (.cons (Rq.ipr 33 (by decide) (by decide) (w := c.E) rfl) .nil))))))))))))))))))))))))
      refine IEnds.call (l2wp_pair_imeets (d := d+1) hInst hd' c ok hM' hi hj hV') hargs.1
        hargs.2.1 hargs.2.2 (by omega) (by simp only [l2wpPairArgs,Expr.cost,List.map_cons,
          List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
      rintro ret μ' r' ⟨hrow,hfr,hsr,hlr⟩
      have e38 : ∀ y, y ≠ 38 → Function.update σj.loc 38 ret y = σj.loc y := fun y hy => by
        simp only [Function.update_apply,if_neg hy]
      refine ⟨by simp only; rw [e38 _ (by decide)]; exact l37,?_,Rq.frame fun y hy => ?_,
        fun y hy => ?_,hs.trans hsr,fun q hq => ?_,fun q hq t ht => ?_⟩
      · simp only [Function.update_apply,if_neg (show (36 : ℕ) ≠ 37 by decide)]
        simpa using l36'
      · simp only [Function.update_apply,if_neg (show y ≠ 37 by omega),if_neg (show y ≠ 38 by omega)]
      · simp only; rw [hfr y (Or.inl hy),hf y hy]
      · simp only
        by_cases hqe : q = i*c.G.n+j
        · subst hqe; rw [← hf _ hab']; exact hrow
        · refine (hok q (by omega)).frame fun t ht => ?_
          have h1 := c.row_lt (show q < i*c.G.n+j by omega) ht
          have h2 := c.row_E (show q < c.G.n*c.G.n by omega) ht
          exact hfr _ (Or.inr ⟨h2.1,h2.2,Or.inl h1⟩)
      · by_cases hqe : q = i*c.G.n+j
        · subst hqe; exact hlr t ht
        · exact hsr (hlv q (by omega) t ht)
    · rintro σj rj l37 ⟨l36',Rq,hf,hs,hok,hlv⟩
      refine ⟨l36',Rq.frame fun y hy => ?_,hf,hs,fun q hq => hok q (by rw [Nat.succ_mul] at hq; omega),
        fun q hq => hlv q (by rw [Nat.succ_mul] at hq; omega)⟩
      simp only [Function.update_apply,if_neg (show y ≠ 36 by omega)]
    · rintro j σj rj - - ⟨-,Rq,-⟩
      exact Rq.ipr 8 (by decide) (by decide) rfl
  · rintro σi ri - Ii
    exact Ii
  · rintro i σi ri - - ⟨Rq,-⟩
    exact Rq.ipr 8 (by decide) (by decide) rfl
  · rintro σ' r' ⟨Rq,hf,hs,hok,hlv⟩
    exact h σ' r' Rq hf hs hok hlv

set_option maxHeartbeats 2000000 in
/-- The record `[E, srt, xi, lay, B, pt]` at `rc`, and `loc 0 = rc`. -/
theorem l2wp_emit {c : L2wpCfg} {rr lay stop s Mm a L : ℕ} {σ : State} {r0 : Set ℤ}
    (hR : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ.loc) (hE : c.E ≤ lim.space)
    (hsp : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d (selectorArenaEmit (v 32) 0 l2wpRecExprs ;; .set 0 (v 32)) σ r0 60
      (fun σ' r' => σ'.loc 0 = (c.rc : ℤ) ∧ (∀ y < c.rc, σ'.mem y = σ.mem y) ∧ r0 ⊆ r' ∧
        Seg σ'.mem c.rc [(c.E : ℤ),(c.srt : ℤ),(c.xi : ℤ),(lay : ℤ),(c.Bc : ℤ),(c.pt : ℤ)] ∧
        oracleLightDenseSpan r' c.rc 6) := by
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsp
  have hE6 : c.E = c.rc+6 := rfl
  simp only [selectorArenaEmit,l2wpRecExprs,Nat.reduceAdd]
  refine IEnds.thenI 50 (Q₁ := fun σ' r' => L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ'.loc ∧
    (∀ y < c.rc, σ'.mem y = σ.mem y) ∧ r0 ⊆ r' ∧
    Seg σ'.mem c.rc [(c.E : ℤ),(c.srt : ℤ),(c.xi : ℤ),(lay : ℤ),(c.Bc : ℤ),(c.pt : ℤ)] ∧
    oracleLightDenseSpan r' c.rc 6) ?_ (by norm_num) ?_
  refine IEnds.storeI (b := c.rc+0) (IPR.addN (hR.ipr 32 (by decide) (by decide) (w := c.rc) rfl)
    (IPR.const (hw 0 (by omega))) (hw _ (by omega))) (hR.ipr 33 (by decide) (by decide) (w := c.E) rfl)
    (by omega) (by simp only [Expr.cost]; omega) fun σ1 l1 m1 f1 => ?_
  have R1 : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ1.loc := by rw [l1]; exact hR
  refine IEnds.storeI (b := c.rc+1) (IPR.addN (R1.ipr 32 (by decide) (by decide) (w := c.rc) rfl)
    (IPR.const (hw 1 (by omega))) (hw _ (by omega))) (R1.ipr 5 (by decide) (by decide) (w := c.srt) rfl)
    (by omega) (by simp only [Expr.cost]; omega) fun σ2 l2 m2 f2 => ?_
  have R2 : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ2.loc := by rw [l2]; exact R1
  refine IEnds.storeI (b := c.rc+2) (IPR.addN (R2.ipr 32 (by decide) (by decide) (w := c.rc) rfl)
    (IPR.const (hw 2 (by omega))) (hw _ (by omega))) (R2.ipr 6 (by decide) (by decide) (w := c.xi) rfl)
    (by omega) (by simp only [Expr.cost]; omega) fun σ3 l3 m3 f3 => ?_
  have R3 : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ3.loc := by rw [l3]; exact R2
  refine IEnds.storeI (b := c.rc+3) (IPR.addN (R3.ipr 32 (by decide) (by decide) (w := c.rc) rfl)
    (IPR.const (hw 3 (by omega))) (hw _ (by omega))) (R3.ipr 3 (by decide) (by decide) (w := lay) rfl)
    (by omega) (by simp only [Expr.cost]; omega) fun σ4 l4 m4 f4 => ?_
  have R4 : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ4.loc := by rw [l4]; exact R3
  refine IEnds.storeI (b := c.rc+4) (IPR.addN (R4.ipr 32 (by decide) (by decide) (w := c.rc) rfl)
    (IPR.const (hw 4 (by omega))) (hw _ (by omega))) (R4.ipr 7 (by decide) (by decide) (w := c.Bc) rfl)
    (by omega) (by simp only [Expr.cost]; omega) fun σ5 l5 m5 f5 => ?_
  have R5 : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ5.loc := by rw [l5]; exact R4
  refine IEnds.storeI (b := c.rc+5) (IPR.addN (R5.ipr 32 (by decide) (by decide) (w := c.rc) rfl)
    (IPR.const (hw 5 (by omega))) (hw _ (by omega))) (R5.ipr 29 (by decide) (by decide) (w := c.pt) rfl)
    (by omega) (by simp only [Expr.cost]; omega) fun σ6 l6 m6 f6 => ?_
  have R6 : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ6.loc := by rw [l6]; exact R5
  refine IEnds.setLP (IPR.const (n := 0) (hw 0 (by omega))) (by simp only [Expr.cost]; omega)
    fun σ7 a7 o7 n7 => ⟨fun y h1 h2 => by rw [o7 y (by omega)]; exact R6 y h1 h2,fun y hy => ?_,?_,
      fun i hi => ?_,fun i h0 h1 => ?_⟩
  · rw [n7,f6 _ (by omega),f5 _ (by omega),f4 _ (by omega),f3 _ (by omega),f2 _ (by omega),
      f1 _ (by omega)]
  · intro z hz
    simp only [Set.mem_insert_iff]; tauto
  · rw [n7]
    simp only [List.length_cons,List.length_nil] at hi
    interval_cases i
    · show σ6.mem (c.rc+0) = _; rw [f6 _ (by omega),f5 _ (by omega),f4 _ (by omega),f3 _ (by omega),f2 _ (by omega),m1]; rfl
    · show σ6.mem (c.rc+1) = _; rw [f6 _ (by omega),f5 _ (by omega),f4 _ (by omega),f3 _ (by omega),m2]; rfl
    · show σ6.mem (c.rc+2) = _; rw [f6 _ (by omega),f5 _ (by omega),f4 _ (by omega),m3]; rfl
    · show σ6.mem (c.rc+3) = _; rw [f6 _ (by omega),f5 _ (by omega),m4]; rfl
    · show σ6.mem (c.rc+4) = _; rw [f6 _ (by omega),m5]; rfl
    · show σ6.mem (c.rc+5) = _; rw [m6]; rfl
  · have : i.toNat < 6 := by omega
    rw [show c.rc+i = ((c.rc+i.toNat : ℕ) : ℤ) by push_cast; omega]
    simp only [Set.mem_insert_iff]
    interval_cases h : i.toNat <;> simp
  rintro σ' r' ⟨R',hf,hs,hseg,hsp'⟩
  refine IEnds.setLP (R'.ipr 32 (by decide) (by decide) (w := c.rc) rfl)
    (by simp only [Expr.cost]; omega) fun σ8 a8 o8 n8 => ⟨a8,fun y hy => by rw [n8,hf y hy],hs,
      by rw [n8]; exact hseg,hsp'⟩

end Loops

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IPairsSizes` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, pairs: sizes, need and clock
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wpNeed_poly : PolyNeedN l2wpNeed := by
  refine ⟨26,4,fun pars => ?_⟩
  have hN : parN pars+1 ≤ (pars.map (·+1)).prod := oracleParam_le_prod pars 0
  have hU : parU pars+1 ≤ (pars.map (·+1)).prod := oracleParam_le_prod pars 1
  have hP : parP pars+1 ≤ (pars.map (·+1)).prod := oracleParam_le_prod pars 3
  set Q := (pars.map (·+1)).prod with hQ
  have hQ1 : 1 ≤ Q := le_trans (by omega) hN
  have hQ4 : Q ≤ Q^4 := by simpa using Nat.pow_le_pow_right hQ1 (show 1 ≤ 4 by norm_num)
  have hn4 : (parN pars+1)^4 ≤ Q^4 := Nat.pow_le_pow_left hN 4
  have hb : polyBound 26 4 pars = 2^26*Q^4 := by unfold polyBound; rfl
  refine ⟨?_,?_,?_⟩ <;> simp only [l2wpNeed] <;> rw [hb] <;> omega

theorem l2wip_time_le {x : OracleInst} (hp : 0 < x.p) (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) :
    l2wpEntryTime x hp ≤ l2wpTime (foldedScratchOracleTask.pars x) := by
  obtain ⟨-,hWM,hMW,-,-,-,-,-⟩ := pcLayout_size x hp hn hs hFit
  have hA : l2wpA x ≤ mid x hp := by
    show Nat.clog 4 x.p ≤ Nat.clog 4 (x.s*x.p)
    exact Nat.clog_mono_right 4 (Nat.le_mul_of_pos_left _ (by omega))
  have hMid : h2Mid (foldedScratchOracleTask.pars x) = mid x hp := rfl
  have hN : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hU : parU (foldedScratchOracleTask.pars x) = x.U := rfl
  have hk : outer x hp ≤ pcW x hp := by simp only [pcW]; omega
  have hLP : l2wpLP x hp = pcW x hp+l2wpA x+(Nat.log 2 x.n+1) := rfl
  unfold l2wpEntryTime l2wpTime h2EnvU l2Lg
  rw [hMid,hN,hU]
  set M := mid x hp
  set W := pcW x hp
  set kk := outer x hp
  set LP := l2wpLP x hp
  set L := Nat.log 2 x.n+M+1 with hL
  set u := Nat.log 2 (x.U+1)+1 with hu
  set n := x.n
  have hL1 : 1 ≤ L := by omega
  have hLP' : LP ≤ 12*L := by omega
  have hkL : kk ≤ 11*L := by omega
  have hLL : L ≤ L^2 := by simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ 2 by norm_num)
  have hk2 : (kk+1)^2 ≤ 144*L^2 := by
    calc (kk+1)^2 ≤ (12*L)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = 144*L^2 := by ring
  have hkk : kk*kk ≤ 121*L^2 := by
    calc kk*kk ≤ (11*L)*(11*L) := Nat.mul_le_mul hkL hkL
      _ = 121*L^2 := by ring
  have hPT : l2wpPairTime x.U LP kk+40 ≤ 43*u+2^20*L^2 := by
    unfold l2wpPairTime l2wpDivTime l2wpDecTime l2wpSignsTime l2wpKeysTime l2wpKeyTime
    have e : 4*kk*(200*kk+20+40) = 800*(kk*kk)+240*kk := by ring
    omega
  have hZ1 : n^2*L^2 ≤ (n+1)^2*(L+1)^2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
  have hZ2 : n ≤ (n+1)^2*(L+1)^2 := by
    have h1 : n ≤ (n+1)^2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hZ3 : L ≤ (n+1)^2*(L+1)^2 := by
    have h1 : L ≤ (L+1)^2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hA : 2000*(W+LP+10)+n*(n*(l2wpPairTime x.U LP kk+40)+20) ≤
      2000*(W+LP+10)+n*(n*(43*u+2^20*L^2)+20) := by
    have h1 := Nat.mul_le_mul_left n hPT
    have h2 := Nat.mul_le_mul_left n (Nat.add_le_add_right h1 20)
    omega
  have hB : 2000*(W+LP+10)+n*(n*(43*u+2^20*L^2)+20) =
      43*(n^2*u)+2^20*(n^2*L^2)+20*n+2000*(W+LP+10) := by ring
  have hC : (n+1)^2*(L+1)^2 ≤ 2^40*(n+1)^2*(L+1)^2 → True := fun _ => trivial
  clear hC
  generalize hZ : (n+1)^2*(L+1)^2 = Z at hZ1 hZ2 hZ3
  rw [Nat.mul_assoc (2^40),hZ]
  omega

theorem l2wp_time_env : ∃ C N : ℕ, ∀ pars, h2Regular N pars → l2wpTime pars ≤ C*(h2Env pars+1) := by
  obtain ⟨C,N,h⟩ := l2LayEnv_le 2
  refine ⟨43+2^44*C,N+1,fun pars hR => ?_⟩
  have hE := h pars ⟨le_trans (by omega) hR.1,hR.2⟩
  have hU := h2EnvU_le pars
  have hn : 1 ≤ parN pars := by have := hR.1; omega
  have hs : 1 ≤ parS pars := by rw [hR.2.1]; exact (fullFoldWitnessBlock_bounds hn).2.2.1
  have hreq : parN pars*parN pars ≤ l2Req pars := by
    unfold l2Req
    have : 1 ≤ (parN pars+parS pars-1)/parS pars := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact Nat.le_mul_of_pos_left _ this
  have hc := lowChannelCount_pos (h2Mid pars)
  have hL1 : 1 ≤ l2Lg pars := by unfold l2Lg; omega
  have h1 : (parN pars+1)^2 ≤ 4*(l2Req pars+1) := by
    have : (parN pars+1)^2 ≤ (2*parN pars)^2 := Nat.pow_le_pow_left (by omega) 2
    have e : (2*parN pars)^2 = 4*(parN pars*parN pars) := by ring
    omega
  have h2 : (l2Lg pars+1)^2 ≤ 4*(l2Lg pars^2*lowChannelCount (h2Mid pars)) := by
    have : (l2Lg pars+1)^2 ≤ (2*l2Lg pars)^2 := Nat.pow_le_pow_left (by omega) 2
    have e : (2*l2Lg pars)^2 = 4*l2Lg pars^2 := by ring
    have : l2Lg pars^2 ≤ l2Lg pars^2*lowChannelCount (h2Mid pars) := Nat.le_mul_of_pos_right _ hc
    omega
  have hkey : (parN pars+1)^2*(l2Lg pars+1)^2 ≤ 16*l2LayEnv 2 pars := by
    calc _ ≤ (4*(l2Req pars+1))*(4*(l2Lg pars^2*lowChannelCount (h2Mid pars))) := Nat.mul_le_mul h1 h2
      _ = 16*l2LayEnv 2 pars := by unfold l2LayEnv; ring
  have e1 : l2wpTime pars = 43*h2EnvU pars+2^40*((parN pars+1)^2*(l2Lg pars+1)^2) := by
    unfold l2wpTime; ring
  have e2 : (43+2^44*C)*(h2Env pars+1) = 43*(h2Env pars+1)+2^44*(C*(h2Env pars+1)) := by ring
  rw [e1,e2]
  omega

set_option maxHeartbeats 1000000 in
/-- The run configuration is within the limits, and its cells within the need. -/
theorem l2wp_ok {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    {source mem : ℕ → ℤ} {live : Set ℤ} {fr₀ fr srt xi d : ℕ}
    (hIn : InputFacts x hp lim source mem live fr₀) (hab : x.ab+x.n*x.n ≤ fr)
    (hsrt : srt+pcB x hp ≤ fr) (hxi : xi+outer x hp*pcW x hp ≤ fr)
    (hOk : (l2wpNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    (l2wpCfgOf x hp fr srt xi).Ok lim ∧
    (l2wpCfgOf x hp fr srt xi).E+(Nat.log 2 (x.U+1)+2) ≤
      fr+(l2wpNeed (foldedScratchOracleTask.pars x)).cells := by
  have hs : 1 ≤ x.s := hIn.pre.2.1
  obtain ⟨hMid,hWM,hMW,-,h2W4,hsp2n,-,-⟩ := pcLayout_size x hp hn hs hIn.guard.2
  obtain ⟨hTiff,-,-⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  obtain ⟨mB1,mBW,mmsk,mg⟩ := l2wp_mskFacts x hp
  obtain ⟨hside0,hsidep,hpside,-⟩ := oracleUnitSide_bounds hp
  have hA : l2wpA x ≤ mid x hp := by
    show Nat.clog 4 x.p ≤ Nat.clog 4 (x.s*x.p)
    exact Nat.clog_mono_right 4 (Nat.le_mul_of_pos_left _ (by omega))
  have hsideA : oracleUnitSide x.p = 2^l2wpA x := rfl
  have hw : ((4*x.U+4*x.p+16 : ℕ) : ℤ) ≤ lim.word := hOk.word
  have hc : fr+(2^24*(x.n+1)^4+x.U+2) ≤ lim.space := hOk.cells
  have hcl : (l2wpNeed (foldedScratchOracleTask.pars x)).cells = 2^24*(x.n+1)^4+x.U+2 := rfl
  have hWT := (hTiff (pcW x hp)).not.mp (lt_irrefl _)
  have hWk : pcW x hp = mid x hp+outer x hp := rfl
  have hLP : l2wpLP x hp = pcW x hp+l2wpA x+(Nat.log 2 x.n+1) := rfl
  have hlogn : Nat.log 2 x.n < x.n := Nat.log_lt_self 2 hn.ne'
  have hlogU : Nat.log 2 (x.U+1) ≤ x.U := by
    have := Nat.log_lt_self 2 (show x.U+1 ≠ 0 by omega); omega
  have hn2 : x.n ≤ 2^(Nat.log 2 x.n+1) := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hn2' : 2^(Nat.log 2 x.n+1) ≤ 2*x.n := by
    rw [pow_succ]; have := Nat.pow_log_le_self 2 hn.ne'; omega
  -- the cells
  have hE : (l2wpCfgOf x hp fr srt xi).E =
      fr+(pcW x hp+l2wpA x+(Nat.log 2 x.n+1))+9*outer x hp+3*pcW x hp+
        x.n*x.n*(4+4*outer x hp)+6 := by
    simp only [L2wpCfg.E,L2wpCfg.rc,L2wpCfg.pt,L2wpCfg.CB,L2wpCfg.MB,L2wpCfg.B2,L2wpCfg.A2,
      L2wpCfg.A1,L2wpCfg.S,l2wpCfgOf,l2wpGeoOf,hLP]
    ring
  have hm1 : 1 ≤ x.n+1 := by omega
  have hk4 : outer x hp ≤ 4*(x.n+1) := by omega
  have hcube : x.n*x.n*(4+4*outer x hp) ≤ 20*(x.n+1)^4 := by
    have h1 : x.n*x.n*(4+4*outer x hp) ≤ (x.n+1)*(x.n+1)*(4+4*(4*(x.n+1))) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h2 : (x.n+1)*(x.n+1)*(4+4*(4*(x.n+1))) = 4*(x.n+1)^2+16*(x.n+1)^3 := by ring
    have p2 : (x.n+1)^2 ≤ (x.n+1)^4 := Nat.pow_le_pow_right hm1 (by norm_num)
    have p3 : (x.n+1)^3 ≤ (x.n+1)^4 := Nat.pow_le_pow_right hm1 (by norm_num)
    omega
  have p1 : x.n+1 ≤ (x.n+1)^4 := by simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ 4 by norm_num)
  have hcells : (l2wpCfgOf x hp fr srt xi).E+(Nat.log 2 (x.U+1)+2) ≤
      fr+(2^24*(x.n+1)^4+x.U+2) := by
    rw [hE]; omega
  refine ⟨?_,by rw [hcl]; exact hcells⟩
  -- the words
  have hN2 : 2 ≤ 2*x.n := by omega
  have hNw : (((2*x.n)^132 : ℕ) : ℤ) ≤ lim.word := by have := hIn.word; push_cast; exact this
  have hpow {u v : ℕ} (h : u ≤ v) : (2*x.n)^u ≤ (2*x.n)^v := Nat.pow_le_pow_right (by omega) h
  have hsN : oracleUnitSide x.p ≤ 2*x.n := by
    have : x.p ≤ x.s*x.p := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h4k : 4^outer x hp ≤ (2*x.n)^8 := by
    calc 4^outer x hp ≤ 4^pcW x hp := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2^pcW x hp)^2 := by rw [← pow_mul,show 4 = 2^2 by rfl,← pow_mul,Nat.mul_comm]
      _ ≤ ((2*x.n)^4)^2 := Nat.pow_le_pow_left h2W4 2
      _ = (2*x.n)^8 := by rw [← pow_mul]
  have hwidth : pcB x hp*4^outer x hp ≤ (2*x.n)^12 := by
    calc pcB x hp*4^outer x hp ≤ (2*x.n)^4*(2*x.n)^8 := Nat.mul_le_mul (mBW.trans h2W4) h4k
      _ = (2*x.n)^12 := by rw [← pow_add]
  have h2LP : 2^l2wpLP x hp ≤ (2*x.n)^6 := by
    rw [hLP,pow_add 2 (pcW x hp+l2wpA x) (Nat.log 2 x.n+1),pow_add 2 (pcW x hp) (l2wpA x),← hsideA]
    calc 2^pcW x hp*oracleUnitSide x.p*2^(Nat.log 2 x.n+1) ≤ (2*x.n)^4*(2*x.n)*(2*x.n) :=
          Nat.mul_le_mul (Nat.mul_le_mul h2W4 hsN) hn2'
      _ = (2*x.n)^6 := by ring
  have hN1 : 2*x.n ≤ (2*x.n)^12 := by simpa using hpow (show 1 ≤ 12 by norm_num)
  have hDiv : (pcB x hp*4^outer x hp+oracleUnitSide x.p)*2^l2wpLP x hp ≤ (2*x.n)^132 := by
    have h1 : pcB x hp*4^outer x hp+oracleUnitSide x.p ≤ (2*x.n)^12*(2*x.n) := by
      have : (2*x.n)^12+(2*x.n)^12 ≤ (2*x.n)^12*(2*x.n) := by
        rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ hN2
      omega
    calc (pcB x hp*4^outer x hp+oracleUnitSide x.p)*2^l2wpLP x hp ≤ ((2*x.n)^12*(2*x.n))*(2*x.n)^6 :=
          Nat.mul_le_mul h1 h2LP
      _ = (2*x.n)^19 := by ring
      _ ≤ (2*x.n)^132 := hpow (by norm_num)
  have hKey : 4^(2*outer x hp) ≤ (2*x.n)^132 := by
    calc 4^(2*outer x hp) = (4^outer x hp)^2 := by rw [pow_mul']
      _ ≤ ((2*x.n)^8)^2 := Nat.pow_le_pow_left h4k 2
      _ = (2*x.n)^16 := by rw [← pow_mul]
      _ ≤ (2*x.n)^132 := hpow (by norm_num)
  have hBig : 2^16 ≤ (2*x.n)^132 :=
    (Nat.pow_le_pow_left hN2 16).trans (hpow (by norm_num))
  have hK4 : 4^outer x hp = 2^outer x hp*2^outer x hp := by
    rw [← mul_pow]; norm_num
  have hroom : (l2wpCfgOf x hp fr srt xi).E+(Nat.log 2 (x.U+1)+2) ≤ lim.space := by omega
  refine ⟨hIn.space,hroom,?_,?_,?_,?_,?_,hside0,hpside,rfl,hK4,rfl,mB1,hn,?_,mBW,?_,?_,
    hsrt,hxi,hab,mmsk,mg,?_⟩
  · have : ((2^16 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hBig) hNw
    simpa using this
  · exact le_trans (by exact_mod_cast hDiv) hNw
  · exact le_trans (by exact_mod_cast hKey) hNw
  · push_cast at hw; exact hw
  · show 1 ≤ x.p; omega
  · show x.n*oracleUnitSide x.p ≤ 2^l2wpLP x hp
    rw [hLP,pow_add 2 (pcW x hp+l2wpA x) (Nat.log 2 x.n+1),pow_add 2 (pcW x hp) (l2wpA x),← hsideA]
    have h1 : 1 ≤ 2^pcW x hp := Nat.one_le_two_pow
    rw [Nat.mul_comm x.n]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ h1) hn2
  · show outer x hp ≤ pcW x hp; omega
  · show pcW x hp ≤ l2wpLP x hp; omega
  · show l2Win x hp ≤ outer x hp
    simp only [l2Win]
    omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IPairsEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, pairs: the entry, the sizes and the clock
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 8000000 in
/-- The entry body. -/
theorem l2wp_entry_iends {ps : PlanStage} {base : ℕ} {P : Program}
    (hInst : Installed P base (l2wipLib base)) {lim : Limits} {d : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr srt xi : ℕ}
    (hLaid : L2LaidAt ps lim x hp source plan gh mem live gh.lay) (hlay : gh.lay+11 ≤ r)
    (hRec : Seg mem r [(fr : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ)])
    (hRecL : oracleLightDenseSpan live r 5) (hrfr : r+5 ≤ fr)
    (hS : L2WSortedAt x hp mem live srt r) (hG : L2WGammaAt x hp mem live xi r)
    (hOk : (l2wpNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    IEnds lim P d (l2wipEntry base) ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live (l2wpEntryTime x hp)
      (fun σ' r' =>
        σ'.loc 0 = ((l2wpCfgOf x hp fr srt xi).rc : ℤ) ∧ (∀ z < fr, σ'.mem z = mem z) ∧
        live ⊆ r' ∧
        Seg σ'.mem (l2wpCfgOf x hp fr srt xi).rc
          [((l2wpCfgOf x hp fr srt xi).E : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ),
            ((l2wpCfgOf x hp fr srt xi).pt : ℤ)] ∧
        oracleLightDenseSpan r' (l2wpCfgOf x hp fr srt xi).rc 6 ∧
        (∀ q < x.n*x.n, (l2wpCfgOf x hp fr srt xi).RowOk σ'.mem q (l2wpRes x source q)) ∧
        ∀ t < x.n*x.n*(l2wpCfgOf x hp fr srt xi).S,
          (((l2wpCfgOf x hp fr srt xi).pt+t : ℕ) : ℤ) ∈ r') := by
  obtain ⟨hIn,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,-,-,-,h10,-⟩ := hLaid
  obtain ⟨hF,-,-,hFree⟩ := hIn
  have hTri := hF.pre.1
  have hs1 : 1 ≤ x.s := hF.pre.2.1
  have hFit := hF.guard.2
  have hab0 := hTri.belowAB
  simp only [freeBase,descBase,powersBase,loBase] at hFree
  -- the pass context
  have cx : ∀ i (hi : i < 14), mem (gh.stop+i) = (passContext x hp gh.fr₀ gh.stop)[i]'(by
      simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi) := fun i hi => hCtx i _
  have c0 : mem gh.stop = (x.n : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 0 (by norm_num)
  have c2 : mem (gh.stop+2) = (x.ab : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 2 (by norm_num)
  have c5 : mem (gh.stop+5) = (x.s : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 5 (by norm_num)
  have c6 : mem (gh.stop+6) = (x.p : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 6 (by norm_num)
  have lc : ∀ i < 14, ((gh.stop+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCtxL i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have l10 : ((gh.lay+10 : ℕ) : ℤ) ∈ live := by
    have := hLayL 10 (by norm_num) (by norm_num); push_cast; exact this
  -- the record
  have m1 : mem (r+1) = (srt : ℤ) := by simpa using hRec 1 (by simp)
  have m2 : mem (r+2) = (xi : ℤ) := by simpa using hRec 2 (by simp)
  have m3 : mem (r+3) = (gh.lay : ℤ) := by simpa using hRec 3 (by simp)
  have m4 : mem (r+4) = (pcB x hp : ℤ) := by simpa using hRec 4 (by simp)
  have lr : ∀ i < 5, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hRecL i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  obtain ⟨sl,sv,stop',sspan⟩ := hS
  obtain ⟨gv,gtop,gspan⟩ := hG
  have hab : x.ab+x.n*x.n ≤ fr := by omega
  obtain ⟨ok,hcells⟩ := l2wp_ok (srt := srt) (xi := xi) hn hF hab (by omega) (by omega) hOk
  have hdep := hOk.depth
  have hcl := hOk.cells
  simp only [l2wpNeed] at hdep
  have hroom := ok.room
  have hsp := ok.sp
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsp
  have hwN : (((2*x.n)^132 : ℕ) : ℤ) ≤ lim.word := by push_cast; exact hF.word
  set c := l2wpCfgOf x hp fr srt xi with hc
  have hpw : c.pw = fr := rfl
  have hA1 : c.A1 = c.pw+c.LP := rfl
  have hE6 : c.E = c.rc+6 := rfl
  have hrc : c.rc = c.pt+c.G.n*c.G.n*c.S := rfl
  have hptA : c.A1 ≤ c.pt := by
    simp only [L2wpCfg.pt,L2wpCfg.CB,L2wpCfg.MB,L2wpCfg.B2,L2wpCfg.A2]; omega
  have hWc : c.G.W = pcW x hp := rfl
  have hLc : c.LP = l2wpLP x hp := rfl
  have hnc : c.G.n = x.n := rfl
  have hnnc : c.G.n*c.G.n = x.n*x.n := rfl
  have hBc : c.Bc = pcB x hp := rfl
  have hcab : c.ab = x.ab := rfl
  have hcsrt : c.srt = srt := rfl
  have hcxi : c.xi = xi := rfl
  have hkWc : c.G.k*c.G.W = outer x hp*pcW x hp := rfl
  have hn1 := ok.n1
  have hwP : ((2^c.LP : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ ok.wDiv
    have h1 := ok.side1
    exact_mod_cast Nat.le_mul_of_pos_left _ (by omega)
  -- the clock
  have hloop : l2wpLoopTime c ≤ c.G.n*(c.G.n*(l2wpPairTime c.U c.LP c.G.k+40)+20) := by
    unfold l2wpLoopTime; linarith only [hn1, Nat.zero_le (c.G.n*c.G.n)]
  have hTe : l2wpEntryTime x hp = 2000*(pcW x hp+l2wpLP x hp+10)+
      c.G.n*(c.G.n*(l2wpPairTime c.U c.LP c.G.k+40)+20) := rfl
  rw [hTe]
  unfold l2wipEntry
  have R0 : L2wpRegsAt (l2wpRegs c r gh.lay gh.stop x.s (mid x hp) (l2wpA x) (Nat.log 2 x.n+1)) 3
      (frame [0,(r : ℤ),(fr : ℤ)]) := by
    intro y h1 h2; interval_cases y <;> rfl
  refine l2wp_pre_loads (c := c) (σ := ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩) R0 m1 m2 m3 m4 h10 c0 c2 c5 c6
    (lr 1 (by norm_num)) (lr 2 (by norm_num)) (lr 3 (by norm_num)) (lr 4 (by norm_num)) l10
    (by simpa using lc 0 (by norm_num)) (lc 2 (by norm_num)) (lc 5 (by norm_num))
    (lc 6 (by norm_num)) (by omega) (by omega) (by omega) hw (by omega) fun σ1 R1 n1 => ?_
  refine l2wp_pre_calls hInst (by omega) hn hs1 hFit ok hwN R1 (by omega) fun σ2 r2 R2 n2 s2 => ?_
  refine l2wp_pre_arith (c := c) R2 rfl (by omega) hw (by omega) fun σ3 R3 n3 => ?_
  refine l2wp_powers (c := c) R3 rfl rfl (by omega) hsp hwP (by omega) fun σ4 r4 R4 hpw4 hf4 s4 => ?_
  have e4 : ∀ y < fr, σ4.mem y = mem y := fun y hy => by
    rw [hf4 y (Or.inl hy),n3,n2,n1]
  have hM : c.Mem σ4.mem r4 := by
    refine ⟨fun t ht => ⟨by rw [e4 _ (by omega)]; exact sv t ht,s4 (s2 ?_)⟩,
      fun i hi j hj => ?_,hpw4,fun q hq => s4 (s2 (hF.input_live ⟨by positivity,?_⟩))⟩
    · have := sspan t (by positivity) (by exact_mod_cast ht); push_cast; exact this
    · have hij : i*c.G.W+j < c.G.k*c.G.W := by
        have := Nat.mul_le_mul_right c.G.W (show i+1 ≤ c.G.k by omega)
        rw [Nat.succ_mul] at this; omega
      refine ⟨?_,s4 (s2 ?_)⟩
      · rw [e4 _ (by omega)]
        have := gv ⟨i,hi⟩ ⟨j,hj⟩
        simp only at this
        rw [show c.xi+i*c.G.W+j = xi+i*pcW x hp+j from rfl,this]
        show _ = (((if h : i < outer x hp ∧ j < pcW x hp then ((pcΓ x hp).2 ⟨i,h.1⟩ ⟨j,h.2⟩).val
          else 0 : ℕ)) : ℤ)
        rw [dif_pos ⟨hi,hj⟩]
      · have := gspan (i*c.G.W+j) (by positivity) (by exact_mod_cast hij)
        push_cast at this ⊢; rw [add_assoc]; exact this
    · have : x.ab+q < gh.fr₀ := by omega
      exact_mod_cast this
  have hV : ∀ q < c.G.n*c.G.n, |σ4.mem (c.ab+q)| ≤ (c.U : ℤ) := by
    intro q hq
    have hl : q < x.AB.length := by rw [hTri.lenAB]; exact hq
    rw [hcab,e4 _ (by omega),hF.kept _ (by simp only [loBase]; omega),hTri.segAB q hl]
    exact hTri.leAB _ (List.getElem_mem hl)
  refine l2wp_pairs (c := c) hInst (by omega) ok R4 hM hV (by omega)
    fun σ5 r5 R5 hf5 s5 hrows hlv => ?_
  refine (l2wp_emit (c := c) R5 (by omega) hsp).mono (by omega) ?_
  rintro σ6 r6 ⟨a6,f6,s6,seg6,sp6⟩
  have hrow : ∀ q < c.G.n*c.G.n, ∀ t < c.S, c.row q+t < c.rc := fun q hq t ht => by
    have := c.row_lt hq ht; simpa [L2wpCfg.row,hrc] using this
  refine ⟨a6,fun z hz => by rw [f6 z (by omega),hf5 z (by omega),e4 z hz],
    fun z hz => s6 (s5 (s4 (s2 hz))),seg6,sp6,fun q hq => ?_,fun t ht => ?_⟩
  · have := (hrows q hq).frame (μ' := σ6.mem) fun t ht => f6 _ (hrow q hq t ht)
    have hq' : x.ab+q < loBase x gh.fr₀ := by simp only [loBase]; omega
    rwa [hcab,e4 _ (by omega),hF.kept _ hq'] at this
  · have hS0 : 0 < c.S := by simp only [L2wpCfg.S]; omega
    have hq : t/c.S < c.G.n*c.G.n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
    have := s6 (hlv (t/c.S) hq (t%c.S) (Nat.mod_lt _ hS0))
    rwa [show c.row (t/c.S)+t%c.S = c.pt+t by
      simp only [L2wpCfg.row]; rw [Nat.add_assoc,Nat.mul_comm,Nat.div_add_mod]] at this

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IPairs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage: the pairs part `frontierL2WI_pairs`

`frontierL2WI_pairs_done : type_of% @frontierL2WI_pairs`.

The entry (`FrontierL2_Build_IPairsEntry`) reads the setup record `[fr, srt, xi, lay, B]` and the
pass context at `stop = mem (lay+10)`, computes the layout (`M`, `W`, `k`, `side`, `4^k`,
`width`, `l2Win`, `LP`), writes the powers table at `fr`, runs the pair procedure for every
`q = i·n+j < n²` and writes the record `[E, srt, xi, lay, B, pt]`. The pair procedure
(`FrontierL2_Build_IPairsDec`) reduces `μ(ab+q)` mod `p` (`emod`, charged to `h2EnvU`), splits the
residue into the two positions, decodes both sides (bands, sorted rank → mask, label bits,
complement columns), computes the GF(2) signs and the `4k` key codes by Horner's rule. The
model `L2wpGeo` is the specification by `l2wp_rowMath`.

## Parts

| part | file | content |
|---|---|---|
| `l2wp_mskFacts`, `l2wp_rowMath` | `IPairsMath` | math: the model is `l2wPairWords` / `l2wKeyAt` |
| `l2wp_emod_imeets`, `l2wp_div_imeets`, `l2wp_bits_imeets`, `l2wp_cols_imeets`, `l2wp_signs_imeets`, `l2wp_key_imeets` | `IPairsProcs` | leaf procedures |
| `l2wp_keys_imeets`, `l2wp_dec_imeets`, `l2wp_pair_imeets` | `IPairsDec` | keys, side decoder, one pair |
| `l2wp_ok`, `l2wp_entry_iends`, `l2wpNeed_poly`, `l2wip_time_le`, `l2wp_time_env` | `IPairsEntry` | sizes, entry, need, clock |

The composition `l2wp_stage` is proved here.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 4000000 in
/-- (composition) The pairs stage from the parts. -/
theorem l2wp_stage (ps : PlanStage) : Nonempty (L2Stage (L2WISetup ps) (L2WIPairs ps)) := by
  obtain ⟨C,N,hEnv⟩ := l2wp_time_env
  refine ⟨{
    lib := l2wipLib
    entry := 0
    K := C
    N := N
    g := l2wpTime
    need := l2wpNeed
    need_poly := l2wpNeed_poly
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hLaid,hlay,srt,xi,hRec,hRecL,hrfr,hsrt,hxi,hS,hG⟩ := hPre
  have hE := (l2wipLib_get hInst).1
  obtain ⟨σ',t,r',hExec,ht,o0,okeep,olive,oseg,ospan,orows,otabL⟩ :=
    l2wp_entry_iends (hn := hn) hInst hLaid hlay hRec hRecL hrfr hS hG hOk
  have hLaid' := hLaid
  obtain ⟨⟨hIn,-,-,hFree⟩,-,-,hStop,-⟩ := hLaid'
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hab : x.ab+x.n*x.n ≤ fr := by
    have := hIn.pre.1.belowAB
    simp only [freeBase,descBase,powersBase,loBase] at hFree
    omega
  obtain ⟨sl,sv,stop',sspan⟩ := hS
  obtain ⟨gv,gtop,gspan⟩ := hG
  obtain ⟨ok,hcells⟩ := l2wp_ok (srt := srt) (xi := xi) hn hIn hab (by omega) (by omega) hOk
  set c := l2wpCfgOf x hp fr srt xi with hc
  have hpw : c.pw = fr := rfl
  have hrc : c.rc = c.pt+x.n*x.n*c.S := rfl
  have hE6 : c.E = c.rc+6 := rfl
  have hpt : fr ≤ c.pt := by
    simp only [L2wpCfg.pt,L2wpCfg.CB,L2wpCfg.MB,L2wpCfg.B2,L2wpCfg.A2,L2wpCfg.A1,hpw]; omega
  have hS4 : c.S = l2wPairStride x hp := rfl
  have hcG : c.G = l2wpGeoOf x hp := rfl
  refine ⟨_,hE,σ',t,r',c.rc,c.E,?_,hExec,o0,by omega,by omega,by omega,?_,?_,okeep,?_⟩
  · -- the clock
    have h1 := l2wip_time_le hp hn hs hIn.guard.2
    unfold h2Clock
    split_ifs with hreg
    · have := hEnv _ hreg; omega
    · omega
  · simpa using oseg 0 (by simp)
  · simpa using ospan 0 le_rfl (by norm_num)
  -- the postcondition
  refine ⟨frontierL2Bd_laidTransport hLaid (fun z hz => okeep z (by omega)) olive,by omega,
    srt,xi,c.pt,oseg,ospan,by omega,hsrt,hxi,by omega,
    ⟨sl,fun j hj => by rw [okeep _ (by omega)]; exact sv j hj,by omega,
      fun i a b => olive (sspan i a b)⟩,
    ⟨fun i q => ?_,by omega,fun i a b => olive (gspan i a b)⟩,?_⟩
  · have hi := i.isLt; have hq := q.isLt
    have : i.val*pcW x hp+q.val < outer x hp*pcW x hp := by
      calc i.val*pcW x hp+q.val < i.val*pcW x hp+pcW x hp := by omega
        _ = (i.val+1)*pcW x hp := by ring
        _ ≤ outer x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
    rw [okeep _ (by omega)]
    exact gv i q
  · refine ⟨fun q hq => ?_,by rw [← hS4]; omega,fun i h0 h1 => ?_⟩
    · obtain ⟨w0,w1,w2,w3,wk⟩ := orows q hq
      obtain ⟨m1,m2⟩ := l2wp_rowMath x hp hn source hq
      refine ⟨fun i hi => ?_,fun side opp start hst => ?_⟩
      · rw [m1]
        simp only [List.length_cons,List.length_nil] at hi
        rw [← hS4]
        interval_cases i
        · simpa [L2wpCfg.row,hcG] using w0
        · simpa [L2wpCfg.row,hcG] using w1
        · simpa [L2wpCfg.row,hcG,Nat.add_assoc] using w2
        · simpa [L2wpCfg.row,hcG,Nat.add_assoc] using w3
      · rw [m2 side opp start hst,← hS4]
        exact wk side opp start hst
    · have h1' : i < ((x.n*x.n*c.S : ℕ) : ℤ) := by rw [hS4]; exact h1
      have := otabL i.toNat (by omega)
      rwa [show ((c.pt+i.toNat : ℕ) : ℤ) = (c.pt : ℤ)+i by push_cast; omega] at this

theorem frontierL2WI_pairs_done : type_of% @APSPResearch.Frontier.frontierL2WI_pairs :=
  l2wp_stage

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WI_pairs_done

end

/-! ### merged from `FrontierL2_Build_WCostBits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, cost (1/3): the entries line with a log factor; `l2w_bitsFits`

`l2wc_entries_gen`: `F·k·l2WidthMax ≤ C·(env+1)` on the regular set for any factor
`F ≤ c·L·n^δ`. The exponent is `3-b+(b+φ)ψ+7·10⁻¹⁴+δ`, and the read margin
`(b+φ)(reads-ψ) ≥ b·67·10⁻⁹ ≥ 2.9·10⁻⁹` (`l2w_reads_lower`, `savedFullFoldLowEntropy_upper`)
pays for `δ ≤ 2.9·10⁻⁹-7·10⁻¹⁴`. With `F = h2WMax+1 ≤ 133·L` this is `l2w_bitsFits`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 2000000 in
/-- The entries bound `k·l2WidthMax` times a factor `F ≤ c·L·n^δ`, paid by the read margin
`(b+φ)(reads-ψ) ≥ 2.9·10⁻⁹`. -/
theorem l2wc_entries_gen (pairC c : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hδm : 7/10^14+δ ≤ 29/10^10)
    (F : List ℕ → ℝ) (hF : ∀ pars, h2Regular 2 pars → 0 ≤ F pars ∧
      F pars ≤ (c : ℝ)*((Nat.log 2 (parN pars)+h2Mid pars+1 : ℕ) : ℝ)*(parN pars : ℝ)^δ) :
    ∃ C N : ℕ, ∀ pars, h2Regular N pars →
    F pars*(((⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars)*l2WidthMax pairC pars : ℕ) : ℝ) ≤
      (C : ℝ)*((h2Env pars : ℝ)+1) := by
  let ψ := binomialEntropy 1 (8024864471460624/10^17 : ℝ)
  let b := fullFoldWitnessBlockExponent
  let ε₁ : ℝ := 1/10^14
  let A : ℝ := 2*(2/ε₁+1)
  let K : ℝ := (c : ℝ)*(540*((pairC : ℝ)+1)*2*A^7*8)
  have hψ0 : 0 ≤ ψ := lowEntropy_nonneg
  have hψ1 : ψ ≤ 1 := lowEntropy_le_one
  have hε₁ : 0 < ε₁ := by norm_num [ε₁]
  have hA : 0 ≤ A := by positivity
  have hK : 0 ≤ K := by positivity
  refine ⟨⌈K⌉₊,2,fun pars hReg => ?_⟩
  obtain ⟨hF0,hF1⟩ := hF pars hReg
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set n := parN pars with hn
  set s := parS pars with hsdef
  set p := parP pars with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨_,hsHi,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hsHi hs1 hsn
  have hb : 0 ≤ b := by unfold b fullFoldWitnessBlockExponent; positivity
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hpn : p ≤ n := by
    have h1 : (p : ℝ) ≤ n := hpb.trans (by
      calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = n := Real.rpow_one _)
    exact_mod_cast h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hφ : 0 ≤ h2Phase pars := by
    unfold h2Phase
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ p by omega))
  have hpφ : (p : ℝ) = (n : ℝ)^(h2Phase pars) := by
    unfold h2Phase
    exact (Real.rpow_logb hn0 hn1R.ne' hp0).symm
  set φ := h2Phase pars with hφdef
  set M := h2Mid pars with hMdef
  set u := (n+s-1)/s*(n*n) with hudef
  set ℓ := Nat.log 2 n with hℓ
  set L := ℓ+M+1 with hLdef
  set chan := lowChannelCount M with hchandef
  have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hM4 : 4^M ≤ 4*(s*p) := four_pow_clog_le _ hsp
  have hMl : M ≤ ℓ+1 := by
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^M < 4^(ℓ+2) := by
      calc 4^M ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  -- the natural bound (as in `l2WidthMax_le_env`)
  have hruns : 2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1 ≤ 27*L := by
    have := outer_le M; omega
  have hw : selectorLowFullFoldCutoff M ≤ L := (selectorLowFullFoldCutoff_le M).trans (by omega)
  have hlog : (ℓ+1)^2 ≤ L^2 := Nat.pow_le_pow_left (by omega) 2
  have hW0 : l2WidthMax pairC pars ≤ 54*(pairC+1)*(u*(L^4*chan)) := by
    unfold l2WidthMax h2WidthMax
    change 2*(u*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1)*(chan*(pairC*(ℓ+1)^2)))*
      selectorLowFullFoldCutoff M ≤ _
    calc 2*(u*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1)*(chan*(pairC*(ℓ+1)^2)))*
          selectorLowFullFoldCutoff M ≤ 2*(u*(27*L)*(chan*(pairC*L^2)))*L := by gcongr
      _ = 54*pairC*(u*(L^4*chan)) := by ring
      _ ≤ 54*(pairC+1)*(u*(L^4*chan)) := by gcongr; omega
  have hkL : ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M ≤ 10*L := by
    have := outer_le M; omega
  have hW : (⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars ≤
      540*(pairC+1)*(u*(L^5*chan)) := by
    calc (⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars ≤
          (10*L)*(54*(pairC+1)*(u*(L^4*chan))) := Nat.mul_le_mul hkL hW0
      _ = _ := by ring
  -- real bounds on the three factors
  have hu : (u : ℝ) ≤ 2*(n : ℝ)^(3-b) := by
    have h := selectorWitnessBlockMajorRequests_le hn1
    have he : u = walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n := by
      rw [hudef]; unfold walshNativeBlockCount; rw [hs]; ring
    rw [he]; exact h
  have hL : (L : ℝ) ≤ A*(n : ℝ)^ε₁ := by
    have h := natLog_succ_le_rpow hn1 hε₁
    have h2 : (L : ℝ) ≤ 2*(((ℓ : ℕ) : ℝ)+1) := by
      have : L ≤ 2*(ℓ+1) := by omega
      exact_mod_cast this
    calc _ ≤ 2*(((ℓ : ℕ) : ℝ)+1) := h2
      _ ≤ 2*((2/ε₁+1)*(n : ℝ)^ε₁) := by gcongr
      _ = _ := by ring
  have hVol : ((2 : ℝ)^(2*M))^ψ ≤ 8*(n : ℝ)^((b+φ)*ψ) := by
    have h1 : (2 : ℝ)^(2*M) ≤ 8*(n : ℝ)^(b+φ) := by
      have e1 : (2 : ℝ)^(2*M) = ((4^M : ℕ) : ℝ) := by push_cast; rw [pow_mul]; norm_num
      have h4 : ((4^M : ℕ) : ℝ) ≤ 4*((s : ℝ)*(p : ℝ)) := by exact_mod_cast hM4
      rw [e1]
      calc _ ≤ 4*((s : ℝ)*(p : ℝ)) := h4
        _ ≤ 4*((2*(n : ℝ)^b)*(n : ℝ)^φ) := by rw [hpφ]; gcongr
        _ = 8*(n : ℝ)^(b+φ) := by rw [Real.rpow_add hn0]; ring
    have h8 : (8 : ℝ)^ψ ≤ 8 := by
      calc (8 : ℝ)^ψ ≤ (8 : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hψ1
        _ = 8 := Real.rpow_one _
    calc ((2 : ℝ)^(2*M))^ψ ≤ (8*(n : ℝ)^(b+φ))^ψ := Real.rpow_le_rpow (by positivity) h1 hψ0
      _ = (8 : ℝ)^ψ*(n : ℝ)^((b+φ)*ψ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hn0.le]
      _ ≤ 8*(n : ℝ)^((b+φ)*ψ) := by gcongr
  have hChan : (chan : ℝ) ≤ (L : ℝ)*(8*(n : ℝ)^((b+φ)*ψ)) := by
    have h := lowChannelCount_le M
    have hw' : (selectorLowFullFoldCutoff M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hw
    calc _ ≤ _ := h
      _ ≤ _ := by gcongr
  -- assemble
  let X := 3-b+(b+φ)*ψ+7*ε₁+δ
  have hReal : F pars*(((⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars : ℕ) : ℝ) ≤
      K*(n : ℝ)^X := by
    have hW' : (((⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars : ℕ) : ℝ) ≤
        540*((pairC : ℝ)+1)*((u : ℝ)*((L : ℝ)^5*(chan : ℝ))) := by
      exact_mod_cast hW
    have hL4 : (L : ℝ)^5 ≤ (A*(n : ℝ)^ε₁)^5 := pow_le_pow_left₀ (by positivity) hL 5
    have hF2 : F pars ≤ (c : ℝ)*(A*(n : ℝ)^ε₁)*(n : ℝ)^δ := by
      refine hF1.trans ?_
      have : ((Nat.log 2 (parN pars)+h2Mid pars+1 : ℕ) : ℝ) = (L : ℝ) := rfl
      rw [this]; gcongr
    calc _ ≤ ((c : ℝ)*(A*(n : ℝ)^ε₁)*(n : ℝ)^δ)*
          (540*((pairC : ℝ)+1)*((u : ℝ)*((L : ℝ)^5*(chan : ℝ)))) :=
          mul_le_mul hF2 hW' (Nat.cast_nonneg _) (by positivity)
      _ ≤ ((c : ℝ)*(A*(n : ℝ)^ε₁)*(n : ℝ)^δ)*(540*((pairC : ℝ)+1)*((2*(n : ℝ)^(3-b))*
            ((A*(n : ℝ)^ε₁)^5*((A*(n : ℝ)^ε₁)*(8*(n : ℝ)^((b+φ)*ψ)))))) := by
          gcongr
          exact hChan.trans (by gcongr)
      _ = K*(n : ℝ)^X := by
          have e2 : (n : ℝ)^X = (n : ℝ)^(3-b)*(((n : ℝ)^ε₁)^(6+1)*((n : ℝ)^((b+φ)*ψ)*(n : ℝ)^δ)) := by
            rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_add hn0,← Real.rpow_add hn0,
              ← Real.rpow_add hn0]
            congr 1
            simp only [X]; push_cast; ring
          rw [e2]
          simp only [K]
          ring
  have hExp : X ≤ savedHighSparsePerTrialReadExponent φ+h2EnvSlack := by
    have h := savedHighSparseIncidenceExponent_le_read φ savedHighSparseReadBudget 0 hφ le_rfl
      (by norm_num)
    simp only [savedHighSparseIncidenceExponent] at h
    have hr := l2w_reads_lower
    have hψu : ψ ≤ 40305471/10^8 := by
      have h := savedFullFoldLowEntropy_upper
      have h3 : ((8024864471460624/10^17 : ℚ) : ℝ) = (8024864471460624/10^17 : ℝ) := by norm_num
      rw [h3] at h
      exact h.le
    have hgap : (29/10^10 : ℝ) ≤ (b+φ)*(savedHighSparseReadBudget-ψ) := by
      have h1 : (67/10^9 : ℝ) ≤ savedHighSparseReadBudget-ψ := by linarith
      have h2 : (4460277595135337/10^17 : ℝ) ≤ b+φ := by
        simp only [b]; unfold fullFoldWitnessBlockExponent; linarith
      calc (29/10^10 : ℝ) ≤ (4460277595135337/10^17)*(67/10^9) := by norm_num
        _ ≤ _ := mul_le_mul h2 h1 (by norm_num) (by linarith)
    have hsl : (0 : ℝ) ≤ h2EnvSlack := by unfold h2EnvSlack; positivity
    have hX : X = 3-b+(b+φ)*savedHighSparseReadBudget-((b+φ)*(savedHighSparseReadBudget-ψ))+
        (7*ε₁+δ) := by simp only [X]; ring
    rw [hX]
    simp only [ε₁] at hX ⊢
    unfold fullFoldWitnessBlockExponent at h
    simp only [b] at hgap ⊢
    unfold fullFoldWitnessBlockExponent at hgap ⊢
    linarith
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+h2EnvSlack) := by
      positivity
    linarith
  have h0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := by positivity
  have h1 := hReal.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hnR hExp).trans hEnv) hK)
  have h2 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  nlinarith

/-- The off-regular clock of the batch-read term, for any writer width `Wc`. -/
def l2wcBitsClock (Wc pairC : ℕ) (pars : List ℕ) : ℕ :=
  (h2WMax Wc pars+1)*l2wpEntriesClock pairC pars

/-- `l2w_bitsFits` for any writer width `Wc` (`h2WMax Wc+1 ≤ (2·Wc+1)·L`). -/
theorem l2wc_bits (Wc pairC : ℕ) : ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (plan : Plan x hp), PlanGood x hp plan pairC →
    (h2WMax Wc (foldedScratchOracleTask.pars x)+1)*(outer x hp*l2Packed x hp plan) ≤
      h2Clock K N g (foldedScratchOracleTask.pars x) := by
  obtain ⟨C,N,hC⟩ := l2wc_entries_gen pairC (2*Wc+1) 0 le_rfl (by norm_num)
    (fun pars => ((h2WMax Wc pars+1 : ℕ) : ℝ)) (fun pars _ => by
      refine ⟨Nat.cast_nonneg _,?_⟩
      rw [Real.rpow_zero,mul_one]
      have : h2WMax Wc pars+1 ≤ (2*Wc+1)*(Nat.log 2 (parN pars)+h2Mid pars+1) := by
        unfold h2WMax
        have := Nat.mul_le_mul_left Wc (show Nat.log 2 (parN pars)+2 ≤
          2*(Nat.log 2 (parN pars)+h2Mid pars+1) by omega)
        nlinarith
      exact_mod_cast this)
  refine ⟨C,N,l2wcBitsClock Wc pairC,fun x _ hp plan hG => ?_⟩
  have hP := frontierL2P_packed_done pairC x hp plan hG
  have hle : (h2WMax Wc (foldedScratchOracleTask.pars x)+1)*(outer x hp*l2Packed x hp plan) ≤
      l2wcBitsClock Wc pairC (foldedScratchOracleTask.pars x) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP)
  unfold h2Clock
  split_ifs with hR
  · have h := hC _ hR
    have h' : ((l2wcBitsClock Wc pairC (foldedScratchOracleTask.pars x) : ℕ) : ℝ) ≤
        (C : ℝ)*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
      unfold l2wcBitsClock l2wpEntriesClock; push_cast at h ⊢; exact h
    have h'' : l2wcBitsClock Wc pairC (foldedScratchOracleTask.pars x) ≤
        C*(h2Env (foldedScratchOracleTask.pars x)+1) := by exact_mod_cast h'
    simpa using hle.trans h''
  · exact hle.trans (Nat.le_add_left _ _)

theorem l2w_bitsFits_done : type_of% @l2w_bitsFits := fun pairC W => l2wc_bits W pairC

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2w_bitsFits_done

end

/-! ### merged from `FrontierL2_Build_WCostYates` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, cost (2/3): the startup count at ball exponent `11/10` fits

`l2wStartupCount (11/10)` is the Yates line of `l2wBankWork` with `ball^{11/10}` in place of
`ball`; `frontierL2P_levelStartup` bounds it directly: `Σ_a C(2M,a)·ball^{11/10}·2^M ≤
cutoff·#ch·2^W`. The proof is `l2w_bank_regular` without the root line, times a factor
`F ≤ c·L·n^{3·10⁻¹¹}`. The exponent is `3-b+(b+φ)ψ+(φ-b)/2+8·10⁻¹⁵+3·10⁻¹¹`, paid by the read
margin `(b+φ)(reads-ψ) ≥ 2.9·10⁻⁹`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The Yates sum at ball exponent `11/10`: `Σ_a C(2M,a)·ball^{11/10}·2^M ≤ cutoff·#ch·2^W`. -/
theorem l2wc_yates_sum : ∃ M₀ : ℕ, ∀ M, M₀ ≤ M →
    (∑ a ∈ Finset.range (selectorLowFullFoldCutoff M),
      ((2*M).choose a : ℝ)*(binaryBallVolume ((36*M+24)/25)
        ((M-a)/2*((36*M+24)/25)/(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)) : ℝ)^(11/10 : ℝ))*2^M ≤
      (selectorLowFullFoldCutoff M : ℝ)*((lowChannelCount M : ℝ)*2^((36*M+24)/25)) := by
  obtain ⟨M₀, h⟩ := frontierL2P_levelStartup_done
  refine ⟨M₀, fun M hM => ?_⟩
  have hsq : ((4 : ℝ)^M)^(1/2 : ℝ) = 2^M := by
    rw [show (4 : ℝ)^M = ((2 : ℝ)^M)^(2 : ℕ) by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [Finset.sum_mul]
  calc _ ≤ ∑ a ∈ Finset.range (selectorLowFullFoldCutoff M),
        (lowChannelCount M : ℝ)*2^((36*M+24)/25) := by
        apply Finset.sum_le_sum
        intro a ha
        have ha' := Finset.mem_range.mp ha
        have hc := selectorLowFullFoldCutoff_le M
        have hb := h M hM a ha' ((M-a)/2) (by omega)
        rw [hsq] at hb
        refine le_trans (le_of_eq ?_) hb
        ring
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

set_option maxHeartbeats 4000000 in
/-- The regular case: `F·l2wStartupCount (11/10) ≤ K·(h2Env+1)` for `n ≥ N` and
`0 ≤ F ≤ c·L·n^{3·10⁻¹¹}`. -/
theorem l2wc_startup_regular (pairC c : ℕ) : ∃ K N : ℕ, ∀ (x : OracleInst) (hp : 0 < x.p)
    (plan : Plan x hp), PlanGood x hp plan pairC → h2Regular N (foldedScratchOracleTask.pars x) →
    ∀ F : ℝ, 0 ≤ F → F ≤ (c : ℝ)*((Nat.log 2 x.n+mid x hp+1 : ℕ) : ℝ)*(x.n : ℝ)^(3/10^11 : ℝ) →
    F*l2wStartupCount x hp plan (11/10) ≤ K*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
  obtain ⟨M₀, hY⟩ := l2wc_yates_sum
  let ψ := binomialEntropy 1 (8024864471460624/10^17 : ℝ)
  let b := fullFoldWitnessBlockExponent
  let γ := Real.logb 4 12+(9107/1000 : ℝ)*Real.logb 4 (3/4)
  let ε₁ : ℝ := 1/10^15
  let A : ℝ := 2*(2/ε₁+1)
  let C1 : ℝ := 10^6*((pairC : ℝ)+1)
  let K : ℝ := (c : ℝ)*(10^5*((pairC : ℝ)+1))*A^8*2
  have hb0 : 0 < b := by simp only [b]; unfold fullFoldWitnessBlockExponent; norm_num
  have hψ0 : 0 ≤ ψ := lowEntropy_nonneg
  have hψh : ψ ≤ 1/2 := by
    have h := savedFullFoldLowEntropy_upper
    have h3 : ((8024864471460624/10^17 : ℚ) : ℝ) = (8024864471460624/10^17 : ℝ) := by norm_num
    rw [h3] at h
    simp only [ψ]; linarith
  have hγ := l2w_gamma_le
  have hε₁ : 0 < ε₁ := by norm_num [ε₁]
  have hA : 1 ≤ A := by simp only [A]; have : 0 ≤ 2/ε₁ := by positivity
                        linarith
  have hC1 : 0 ≤ C1 := by positivity
  have hK : 0 ≤ K := by positivity
  have hEv1 : ∀ᶠ n : ℕ in atTop, ((2 : ℝ)*4^1000)^12 ≤ (n : ℝ)^(88/10^14 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hEv2 : ∀ᶠ n : ℕ in atTop, (4 : ℝ)^M₀ ≤ (n : ℝ)^b :=
    ((tendsto_rpow_atTop hb0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hEv1.and (hEv2.and (eventually_ge_atTop 2)))
  refine ⟨⌈K⌉₊, N₀, fun x hp plan hG hReg F hF0 hF => ?_⟩
  obtain ⟨hN, hs, hp2, hpb⟩ := hReg
  change N₀ ≤ x.n at hN
  change x.s = fullFoldWitnessBlock x.n at hs
  change 2 ≤ x.p at hp2
  change (x.p : ℝ) ≤ (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) at hpb
  obtain ⟨hReserve0, hM0n, hn2⟩ := hN₀ x.n hN
  set n := x.n with hndef
  set sv := x.s with hsdef
  set pv := x.p with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hsLo,hsHi,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hsLo hsHi hs1 hsn
  have hp0 : (0 : ℝ) < pv := by exact_mod_cast (show 0 < pv by omega)
  set φ := Real.logb n pv with hφdef
  have hφ0 : 0 ≤ φ := Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ pv by omega))
  have hpφ : (pv : ℝ) = (n : ℝ)^φ := (Real.rpow_logb hn0 hn1R.ne' hp0).symm
  have hφb : φ ≤ b+1/10^14 := (Real.logb_le_iff_le_rpow hn1R hp0).mpr hpb
  -- geometry
  set M := mid x hp with hMdef
  set k := outer x hp with hkdef
  set W := l2Win x hp with hWdef
  set ℓ := Nat.log 2 n with hℓ
  set L := ℓ+M+1 with hLdef
  have hMc : M = Nat.clog 4 (sv*pv) := rfl
  have hsp : 1 ≤ sv*pv := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hM4 : 4^M ≤ 4*(sv*pv) := hMc ▸ four_pow_clog_le _ hsp
  have hM4' : sv*pv ≤ 4^M := hMc ▸ Nat.le_pow_clog (by norm_num) _
  have hspR : (n : ℝ)^(b+φ) ≤ (4 : ℝ)^M := by
    have h1 : ((sv*pv : ℕ) : ℝ) ≤ ((4^M : ℕ) : ℝ) := by exact_mod_cast hM4'
    push_cast at h1
    calc (n : ℝ)^(b+φ) = (n : ℝ)^b*(n : ℝ)^φ := Real.rpow_add hn0 _ _
      _ ≤ (sv : ℝ)*pv := by rw [← hpφ]; gcongr
      _ ≤ _ := h1
  have hMl : M ≤ ℓ+1 := by
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hpn : pv ≤ n := by
      have h1 : (pv : ℝ) ≤ n := hpb.trans (by
        calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hnR (by unfold fullFoldWitnessBlockExponent; norm_num)
          _ = n := Real.rpow_one _)
      exact_mod_cast h1
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^M < 4^(ℓ+2) := by
      calc 4^M ≤ 4*(sv*pv) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  have hMM₀ : M₀ ≤ M := by
    have h1 : (4 : ℝ)^M₀ ≤ (4 : ℝ)^M := by
      have h2 : ((sv*pv : ℕ) : ℝ) ≤ ((4^M : ℕ) : ℝ) := by exact_mod_cast hM4'
      push_cast at h2
      have h3 : (sv : ℝ) ≤ (sv : ℝ)*pv := le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast (show 1 ≤ pv by omega))
      linarith
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).mp h1
  have hkceil := outer_le M
  have hkc : k = ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M := rfl
  have hkle : k ≤ 10*M+1 := by omega
  have hk : (9107/1000 : ℝ)*M ≤ k := by
    have h1 : (10107/1000 : ℝ)*M ≤ ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ := Nat.le_ceil _
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have h2 : M ≤ ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ := by
      have : (M : ℝ) ≤ ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ := by linarith
      exact_mod_cast this
    rw [hkc, Nat.cast_sub h2]
    linarith
  -- the band fit `width ≤ n·side`
  have hfit : selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k) ≤ n*oracleUnitSide pv := by
    have hA1 : (1 : ℝ) ≤ (n : ℝ)^(1/10^14 : ℝ) := Real.one_le_rpow hnR (by norm_num)
    have hUp : (pv : ℝ) ≤ (n : ℝ)^(1/10^14 : ℝ)*(n : ℝ)^fullFoldWitnessBlockExponent := by
      rw [← Real.rpow_add hn0]; simpa [add_comm] using hpb
    have hRes : (2*(4 : ℝ)^1000*(n : ℝ)^(1/10^14 : ℝ))^savedFullFoldBandRate ≤
        (n : ℝ)^(1/10^12 : ℝ) := by
      have hbase : (1 : ℝ) ≤ 2*(4 : ℝ)^1000*(n : ℝ)^(1/10^14 : ℝ) := by
        have : (1 : ℝ) ≤ 2*(4 : ℝ)^1000 :=
          one_le_two.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))
        exact one_le_mul_of_one_le_of_one_le this hA1
      have hT : savedFullFoldBandRate ≤ 12 := savedFullFoldBandRate_upper.le.trans (by norm_num)
      calc _ ≤ (2*(4 : ℝ)^1000*(n : ℝ)^(1/10^14 : ℝ))^(12 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase hT
        _ = (2*(4 : ℝ)^1000*(n : ℝ)^(1/10^14 : ℝ))^(12 : ℕ) := by
            rw [← Real.rpow_natCast]; norm_num
        _ = ((2 : ℝ)*4^1000)^12*((n : ℝ)^(1/10^14 : ℝ))^(12 : ℕ) := by rw [mul_pow]
        _ = ((2 : ℝ)*4^1000)^12*(n : ℝ)^(12/10^14 : ℝ) := by
            rw [← Real.rpow_natCast ((n : ℝ)^(1/10^14 : ℝ)) 12, ← Real.rpow_mul hn0.le]; norm_num
        _ ≤ (n : ℝ)^(88/10^14 : ℝ)*(n : ℝ)^(12/10^14 : ℝ) := by gcongr
        _ = _ := by rw [← Real.rpow_add hn0]; norm_num
    exact selectorPhysicalBands_witnessFit_rounded (index := 0) hp (by omega) hn1 hs
      fullFoldWitnessBlockExponent _ hb0.le le_rfl hA1 hUp hRes _
  -- names of the count
  obtain ⟨good, hgood⟩ : ∃ v : ℕ, v = (selectorPhysicalGoodCatalog M k).card := ⟨_, rfl⟩
  obtain ⟨side, hside⟩ : ∃ v : ℕ, v = oracleUnitSide pv := ⟨_, rfl⟩
  obtain ⟨bands, hbands⟩ : ∃ v : ℕ, v = n*side/selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k)+1 := ⟨_, rfl⟩
  obtain ⟨slabs, hslabs⟩ : ∃ v : ℕ, v = (n+sv-1)/sv := ⟨_, rfl⟩
  obtain ⟨sh, hsh⟩ : ∃ v : ℕ, v = plan.shiftsL.length*plan.shiftsR.length := ⟨_, rfl⟩
  obtain ⟨cut, hcut⟩ : ∃ v : ℕ, v = selectorLowFullFoldCutoff M := ⟨_, rfl⟩
  obtain ⟨chan, hchan⟩ : ∃ v : ℕ, v = lowChannelCount M := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ v : ℕ, v = 4^(2*k)/2^W := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ v : ℝ, v = ∑ a ∈ Finset.range cut,
      ((2*M).choose a : ℝ)*(binaryBallVolume W ((M-a)/2*W/k) : ℝ)^(11/10 : ℝ) := ⟨_, rfl⟩
  have hform : l2wStartupCount x hp plan (11/10) = (slabs : ℝ)*((2*(M+k)+1 : ℕ) : ℝ)*((4*k : ℕ) : ℝ)*
      (sh : ℝ)*(cut : ℝ)*((((bands*good : ℕ) : ℝ))^2*(((D : ℝ)+1)*S)) := by
    simp only [l2wStartupCount, runs, hbands, hgood, hslabs, hsh, hcut, hD, hS, hside, hMdef, hkdef,
      hWdef, hndef, hsdef, hpdef]
    ring
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hwidth : selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k) = good*4^k := by
    rw [hgood]; rfl
  have hsq := (oracleUnitSide_bounds hp).2.2.2
  rw [← hside] at hsq hfit
  have hX : bands*good*4^k ≤ 2*(n*side) := by
    have h1 : n*side/(good*4^k)*(good*4^k) ≤ n*side := Nat.div_mul_le_self _ _
    rw [hwidth] at hfit
    have e : bands*good*4^k = n*side/(good*4^k)*(good*4^k)+good*4^k := by
      rw [hbands, hwidth]; ring
    omega
  have e16 : (16 : ℝ)^k = ((4 : ℝ)^k)^2 := by rw [← pow_mul, pow_mul']; norm_num
  have hX2 : (((bands*good : ℕ) : ℝ))^2*(16 : ℝ)^k ≤ 16*((n : ℝ)^2*pv) := by
    have h1 : ((bands*good : ℕ) : ℝ)*(4 : ℝ)^k ≤ 2*((n : ℝ)*side) := by exact_mod_cast hX
    have h2 : ((side*side : ℕ) : ℝ) ≤ 4*(pv : ℝ) := by exact_mod_cast hsq.le
    push_cast at h2
    have h0 : (0 : ℝ) ≤ ((bands*good : ℕ) : ℝ)*(4 : ℝ)^k :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
    rw [e16]
    calc (((bands*good : ℕ) : ℝ))^2*((4 : ℝ)^k)^2 = (((bands*good : ℕ) : ℝ)*(4 : ℝ)^k)^2 := by ring
      _ ≤ (2*((n : ℝ)*side))^2 := pow_le_pow_left₀ h0 h1 2
      _ = 4*(n : ℝ)^2*((side : ℝ)*side) := by ring
      _ ≤ 4*(n : ℝ)^2*(4*pv) := by gcongr
      _ = _ := by ring
  -- yates
  have hWc : W = (36*M+24)/25 := rfl
  have hW4 : W ≤ 4*k := by
    have : 9*M ≤ k := by
      have h : ((9*M : ℕ) : ℝ) ≤ k := by push_cast; linarith only [hk, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      exact_mod_cast h
    omega
  have hDle : (D : ℝ)+1 ≤ 2*(16 : ℝ)^k/2^W := by
    have h1 : (D : ℝ) ≤ ((4^(2*k) : ℕ) : ℝ)/((2^W : ℕ) : ℝ) := by rw [hD]; exact Nat.cast_div_le
    have h2 : (2 : ℝ)^W ≤ (16 : ℝ)^k := by
      calc (2 : ℝ)^W ≤ (2 : ℝ)^(4*k) := pow_le_pow_right₀ (by norm_num) hW4
        _ = (16 : ℝ)^k := by rw [pow_mul]; norm_num
    have h3 : (1 : ℝ) ≤ (16 : ℝ)^k/2^W := (one_le_div (by positivity)).mpr h2
    push_cast at h1
    rw [show (4 : ℝ)^(2*k) = 16^k by rw [pow_mul]; norm_num] at h1
    rw [mul_div_assoc]
    linarith
  have hsq2 : ((4 : ℝ)^M)^(1/2 : ℝ) = 2^M := by
    rw [show (4 : ℝ)^M = ((2 : ℝ)^M)^(2 : ℕ) by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hchanR : (chan : ℝ) ≤ cut*(((4 : ℝ)^M)^(ψ-1/2)*2^M) := by
    have h := lowChannelCount_le M
    have e : ((2 : ℝ)^(2*M))^ψ = ((4 : ℝ)^M)^(ψ-1/2)*2^M := by
      rw [show (2 : ℝ)^(2*M) = 4^M by rw [pow_mul]; norm_num, ← hsq2,
        ← Real.rpow_add (by positivity)]
      congr 1; ring
    rw [e] at h; rw [hchan, hcut]; exact h
  have hSb : S ≤ (cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)*2^W := by
    have h := hY M hMM₀
    have h' : S*2^M ≤ cut*((chan : ℝ)*2^W) := by rw [hS, hchan, hcut]; exact h
    have h2 : S*2^M ≤ ((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)*2^W)*2^M := by
      calc S*2^M ≤ cut*((chan : ℝ)*2^W) := h'
        _ ≤ cut*((cut*(((4 : ℝ)^M)^(ψ-1/2)*2^M))*2^W) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hyates : (((bands*good : ℕ) : ℝ))^2*(((D : ℝ)+1)*S) ≤ 32*((n : ℝ)^2*pv)*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := by
    calc (((bands*good : ℕ) : ℝ))^2*(((D : ℝ)+1)*S) ≤
          (((bands*good : ℕ) : ℝ))^2*((2*(16 : ℝ)^k/2^W)*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)*2^W)) := by gcongr
      _ = 2*((((bands*good : ℕ) : ℝ))^2*(16 : ℝ)^k)*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := by
          have h2W : (2 : ℝ)^W ≠ 0 := by positivity
          have e : (2*(16 : ℝ)^k/2^W)*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)*2^W) =
              2*(16 : ℝ)^k*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := by
            rw [div_mul_eq_mul_div, div_eq_iff h2W]; ring
          rw [e]; ring
      _ ≤ 2*(16*((n : ℝ)^2*pv))*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := by gcongr
      _ = _ := by ring
  -- polylog factors
  have hcutL : cut ≤ L := by rw [hcut]; have := selectorLowFullFoldCutoff_le M; omega
  have hshL : sh ≤ pairC*L^2 := by
    have h : sh ≤ pairC*(ℓ+1)^2 := hsh ▸ hG.2.2.1
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hrunsL : 2*(M+k)+1 ≤ 27*L := by omega
  have hk2L : 2*k+1 ≤ 27*L := by omega
  have hkL : k ≤ 10*L := by omega
  have hL1 : 1 ≤ L := by omega
  have hLr1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hrunsR : ((2*(M+k)+1 : ℕ) : ℝ) ≤ 27*(L : ℝ) := by exact_mod_cast hrunsL
  have hk2R : ((2*k+1 : ℕ) : ℝ) ≤ 27*(L : ℝ) := by exact_mod_cast hk2L
  have hkR : (k : ℝ) ≤ 10*(L : ℝ) := by exact_mod_cast hkL
  have hcutR : (cut : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcutL
  have hshR : (sh : ℝ) ≤ (pairC : ℝ)*(L : ℝ)^2 := by exact_mod_cast hshL
  have h4kR : ((4*k : ℕ) : ℝ) ≤ 40*(L : ℝ) := by push_cast; linarith
  have hP : l2wStartupCount x hp plan (11/10) ≤
      34560*((pairC : ℝ)+1)*((L : ℝ)^7*(slabs : ℝ)*((n : ℝ)^2*pv)*((4 : ℝ)^M)^(ψ-1/2)) := by
    clear_value n sv M k W ℓ L ψ b
    rw [hform]
    have hyL : (((bands*good : ℕ) : ℝ))^2*(((D : ℝ)+1)*S) ≤
        32*((n : ℝ)^2*pv)*((L : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := hyates.trans (by gcongr)
    calc _ ≤ (slabs : ℝ)*(27*(L : ℝ))*(40*(L : ℝ))*((pairC : ℝ)*(L : ℝ)^2)*(L : ℝ)*
          (32*((n : ℝ)^2*pv)*((L : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2))) := by gcongr
      _ = 34560*(pairC : ℝ)*((L : ℝ)^7*(slabs : ℝ)*((n : ℝ)^2*pv)*((4 : ℝ)^M)^(ψ-1/2)) := by ring
      _ ≤ _ := by gcongr; linarith
  -- the powers of `n`
  have hslabs : (slabs : ℝ) ≤ 2*(n : ℝ)^(1-b) := by
    have h1 : (slabs : ℝ) ≤ ((n+sv-1 : ℕ) : ℝ)/(sv : ℝ) := hslabs ▸ Nat.cast_div_le
    have h2 : ((n+sv-1 : ℕ) : ℝ) ≤ 2*(n : ℝ) := by
      have : n+sv-1 ≤ 2*n := by omega
      exact_mod_cast this
    have hs0 : (0 : ℝ) < (n : ℝ)^b := by positivity
    calc (slabs : ℝ) ≤ 2*(n : ℝ)/(sv : ℝ) := h1.trans (by gcongr)
      _ ≤ 2*(n : ℝ)/(n : ℝ)^b := by gcongr
      _ = 2*(n : ℝ)^(1-b) := by rw [Real.rpow_sub hn0, Real.rpow_one]; ring
  have hLn : (L : ℝ) ≤ A*(n : ℝ)^ε₁ := by
    have h := natLog_succ_le_rpow hn1 hε₁
    have h2 : (L : ℝ) ≤ 2*(((ℓ : ℕ) : ℝ)+1) := by
      have : L ≤ 2*(ℓ+1) := by omega
      exact_mod_cast this
    calc _ ≤ 2*(((ℓ : ℕ) : ℝ)+1) := h2
      _ ≤ 2*((2/ε₁+1)*(n : ℝ)^ε₁) := by gcongr
      _ = _ := by ring
  have hbφ : 0 < (n : ℝ)^(b+φ) := by positivity
  have hG2n : ((4 : ℝ)^M)^(ψ-1/2) ≤ (n : ℝ)^((b+φ)*(ψ-1/2)) := by
    rw [Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow_of_nonpos hbφ hspR (by linarith)
  have hsplit : ∀ e : ℝ, ((n : ℝ)^ε₁)^8*(2*(n : ℝ)^(1-b))*((n : ℝ)^2*(n : ℝ)^φ)*(n : ℝ)^e =
      2*(n : ℝ)^(8*ε₁+(1-b)+2+φ+e) := by
    intro e
    rw [← Real.rpow_natCast ((n : ℝ)^ε₁) 8, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast (n : ℝ) 2]
    rw [Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_add hn0]
    push_cast
    rw [mul_comm ε₁ 8]
    ring
  set R := savedHighSparsePerTrialReadExponent φ+h2EnvSlack with hR
  have hInc := savedHighSparseIncidenceExponent_le_read φ savedHighSparseReadBudget 0 hφ0
    le_rfl (by norm_num)
  simp only [savedHighSparseIncidenceExponent] at hInc
  have hψu : ψ ≤ 40305471/10^8 := by
    have h := savedFullFoldLowEntropy_upper
    have h3 : ((8024864471460624/10^17 : ℚ) : ℝ) = (8024864471460624/10^17 : ℝ) := by norm_num
    rw [h3] at h
    exact h.le
  have hgap : (29/10^10 : ℝ) ≤ (b+φ)*(savedHighSparseReadBudget-ψ) := by
    have hr := l2w_reads_lower
    have h1 : (67/10^9 : ℝ) ≤ savedHighSparseReadBudget-ψ := by linarith
    have h2 : (4460277595135337/10^17 : ℝ) ≤ b+φ := by
      simp only [b]; unfold fullFoldWitnessBlockExponent; linarith
    calc (29/10^10 : ℝ) ≤ (4460277595135337/10^17)*(67/10^9) := by norm_num
      _ ≤ _ := mul_le_mul h2 h1 (by norm_num) (by linarith)
  have hsl : (0 : ℝ) ≤ h2EnvSlack := by unfold h2EnvSlack; positivity
  have hE2 : 8*ε₁+(1-b)+2+φ+((b+φ)*(ψ-1/2)+3/10^11) ≤ R := by
    have e1 : 8*ε₁+(1-b)+2+φ+((b+φ)*(ψ-1/2)+3/10^11) = 3-b+(b+φ)*savedHighSparseReadBudget-
        (b+φ)*(savedHighSparseReadBudget-ψ)+(φ-b)/2+(8*ε₁+3/10^11) := by ring
    rw [e1, hR]
    simp only [ε₁] at hφb ⊢
    simp only [b] at hInc hgap hφb ⊢
    unfold fullFoldWitnessBlockExponent at hInc hgap hφb ⊢
    linarith
  have hFn : F ≤ (c : ℝ)*(L : ℝ)*(n : ℝ)^(3/10^11 : ℝ) := hF
  have hReal : F*l2wStartupCount x hp plan (11/10) ≤ K*(n : ℝ)^R := by
    clear_value n sv M k W ℓ L ψ b
    have hnR' : ∀ e, e ≤ R → (n : ℝ)^e ≤ (n : ℝ)^R := fun e he =>
      Real.rpow_le_rpow_of_exponent_le hnR he
    have hst0 : 0 ≤ l2wStartupCount x hp plan (11/10) := by rw [hform]; positivity
    calc F*l2wStartupCount x hp plan (11/10) ≤ ((c : ℝ)*(L : ℝ)*(n : ℝ)^(3/10^11 : ℝ))*
          (34560*((pairC : ℝ)+1)*((L : ℝ)^7*(slabs : ℝ)*((n : ℝ)^2*pv)*((4 : ℝ)^M)^(ψ-1/2))) :=
          mul_le_mul hFn hP hst0 (by positivity)
      _ = (c : ℝ)*34560*((pairC : ℝ)+1)*((L : ℝ)^8*(slabs : ℝ)*((n : ℝ)^2*pv)*
          (((4 : ℝ)^M)^(ψ-1/2)*(n : ℝ)^(3/10^11 : ℝ))) := by ring
      _ ≤ (c : ℝ)*34560*((pairC : ℝ)+1)*((A*(n : ℝ)^ε₁)^8*(2*(n : ℝ)^(1-b))*((n : ℝ)^2*(n : ℝ)^φ)*
          ((n : ℝ)^((b+φ)*(ψ-1/2))*(n : ℝ)^(3/10^11 : ℝ))) := by
          rw [← hpφ]; gcongr
      _ = (c : ℝ)*34560*((pairC : ℝ)+1)*A^8*(((n : ℝ)^ε₁)^8*(2*(n : ℝ)^(1-b))*((n : ℝ)^2*(n : ℝ)^φ)*
          (n : ℝ)^((b+φ)*(ψ-1/2)+3/10^11)) := by rw [Real.rpow_add hn0]; ring
      _ = (c : ℝ)*34560*((pairC : ℝ)+1)*A^8*(2*(n : ℝ)^(8*ε₁+(1-b)+2+φ+((b+φ)*(ψ-1/2)+3/10^11))) := by
          rw [hsplit]
      _ ≤ (c : ℝ)*34560*((pairC : ℝ)+1)*A^8*(2*(n : ℝ)^R) := by
          gcongr
      _ ≤ K*(n : ℝ)^R := by
          simp only [K]
          have : (0 : ℝ) ≤ (c : ℝ)*((pairC : ℝ)+1)*A^8*(n : ℝ)^R := by positivity
          linarith only [mul_le_mul_of_nonneg_right (show (34560 : ℝ) ≤ 10^5 by norm_num) this]
  have hph : h2Phase (foldedScratchOracleTask.pars x) = φ := rfl
  have hEnv : (n : ℝ)^R ≤ (h2Env (foldedScratchOracleTask.pars x) : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    rw [hph]
    have : (0 : ℝ) ≤ (n : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack) := by
      positivity
    change (n : ℝ)^R ≤ (n : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack)+(n : ℝ)^R
    linarith
  have h0 : (0 : ℝ) ≤ (h2Env (foldedScratchOracleTask.pars x) : ℝ) := by positivity
  have h1 := hReal.trans (mul_le_mul_of_nonneg_left hEnv hK)
  have h2 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have h3 := mul_le_mul_of_nonneg_right h2 h0
  have h4 : (0 : ℝ) ≤ (⌈K⌉₊ : ℝ) := Nat.cast_nonneg _
  linarith only [h1, h3, h4]

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2wc_startup_regular

end

/-! ### merged from `OracleLightCartesianCellInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true
namespace APSPResearch
open Light ThreeSumApsp APSP.PriceCertificate
set_option maxHeartbeats 1800000 in
theorem oracleLightSelectorLowCartesianRawScatter_closed_initialized {lim : Limits} {P : Program}
    {d t pJob n ctx srcN srcO locN locO dstN dstO : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (eN eO : Fin n ≃ Fin n) (normal : Fin n → Fin 4) (opposite : Fin n → Fin 3)
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hc : ∀ i : Fin 6, μ (ctx+i.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][i.val] : ℤ))
    (hN : ∀ j, μ (srcN+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j, μ (srcO+j.val) = ((opposite j).val : ℤ))
    (hLocN : ∀ j, μ (locN+j.val) = ((eN j).val : ℤ))
    (hLocO : ∀ j, μ (locO+j.val) = ((eO j).val : ℤ))
    (hCtx : ctx+6 ≤ lim.space)
    (hSrcN : srcN+n ≤ lim.space) (hSrcO : srcO+n ≤ lim.space)
    (hLocNb : locN+n ≤ lim.space) (hLocOb : locO+n ≤ lim.space)
    (hDstN : dstN+n ≤ lim.space) (hDstO : dstO+n ≤ lim.space)
    (hProtect : ∀ base len, (base,len) ∈ [(ctx,6),(srcN,n),(srcO,n),(locN,n),(locO,n)] →
      Apart base len dstN n ∧ Apart base len dstO n)
    (hSep : Apart dstN n dstO n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hLiveCtx : OracleWalshInitializedRange r ctx 6)
    (hLiveSrcN : OracleWalshInitializedRange r srcN n) (hLiveSrcO : OracleWalshInitializedRange r srcO n)
    (hLiveLocN : OracleWalshInitializedRange r locN n) (hLiveLocO : OracleWalshInitializedRange r locO n)
    (h : Exec lim P d (walshRawSelectorSweepBody pJob) ⟨frame [n,ctx],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (walshRawSelectorSweepBody pJob) ⟨frame [n,ctx],μ⟩ out t r final ∧
      OracleWalshInitializedRange final dstN n ∧ OracleWalshInitializedRange final dstO n := by
  let Inv (mem : ℕ → ℤ) := ∀ z, Outside dstN n z → Outside dstO n z → mem z = μ z
  have hPreserve {p len : ℕ} (hi : (p,len) ∈ [(ctx,6),(srcN,n),(srcO,n),(locN,n),(locO,n)])
      (i : Fin len) (mem : ℕ → ℤ) (hInv : Inv mem) : mem (p+i.val) = μ (p+i.val) := by
    obtain ⟨hn,ho⟩ := hProtect p len hi
    have hI := i.isLt
    exact hInv _ (by unfold Apart at hn; unfold Outside; omega)
      (by unfold Apart at ho; unfold Outside; omega)
  refine oracleLightSelectorLowCartesianScatter_initialized eN eO Inv hJob hLiveCtx hLiveSrcN hLiveSrcO
    hLiveLocN hLiveLocO h (fun _ _ _ => rfl) ?_ ?_ ?_
  · intro mem hInv j hj
    let i : Fin 6 := ⟨j,hj⟩
    refine (hPreserve (by simp) i mem hInv).trans ?_
    change μ (ctx+j) = (List.map (fun x : ℕ => (x : ℤ)) [srcN,srcO,locN,locO,dstN,dstO])[j]
    rw [List.getElem_map]
    exact hc i
  · intro mem hInv i
    exact ⟨(hPreserve (by simp) i mem hInv).trans (hLocN i),
      (hPreserve (by simp) i mem hInv).trans (hLocO i)⟩
  · intro j mem hInv
    have hs : Apart dstN n srcO n := (hProtect srcO n (by simp)).1.symm
    have hStep := selectorLowCartesianRawScatterJob_meets (d := d+1) j eN eO normal opposite hJob
      (fun i => (hPreserve (by simp) i mem hInv).trans (hc i))
      ((hPreserve (by simp) j mem hInv).trans (hN j)) ((hPreserve (by simp) j mem hInv).trans (hO j))
      ((hPreserve (by simp) j mem hInv).trans (hLocN j)) ((hPreserve (by simp) j mem hInv).trans (hLocO j))
      hCtx hSrcN hSrcO hLocNb hLocOb hDstN hDstO hs hSep hSpace hFour
    refine ⟨_,hStep.mono le_rfl (fun _ _ hp => ?_)⟩
    intro z hn ho
    have hNI := (eN j).isLt
    have hOI := (eO j).isLt
    exact (hp.2.2.2 z (by unfold Outside at hn; omega) (by unfold Outside at ho; omega)).trans (hInv z hn ho)

set_option maxHeartbeats 2500000 in
theorem oracleLightSelectorLowCartesianPhysicalWords_initialized
    {lim : Limits} {P : Program}
    {d t entry pPack pDecode pDivmod pMod pQuot pUnpack pScatter pJob M k a V fr powers bits
      ranks srcN srcO dstN dstO locN locO ctx rankBits : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (ha : a < 4^k*3^k) (i : Fin (4^M)) (o : Fin M → Fin 3)
    (QN QO : WalshBandBlock M k)
    (he : P[entry]? = some (selectorLowCartesianRawWordsBody pPack pDecode))
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDivmod))
    (hDecode : P[pDecode]? = some (selectorLowCartesianUnpackScatterBody pUnpack pScatter))
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hScatter : P[pScatter]? = some (walshRawSelectorSweepBody pJob))
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hDepth : d+3 < lim.depth)
    (hPre : Emod.Pre lim (3^k) V fr)
    (hPreN : Emod.Pre lim 4 V fr) (hPreO : Emod.Pre lim 3 V fr)
    (hRank : a ≤ V) (hSize : 4^(M+k) ≤ V)
    (hRankBits : 2*(M+k) ≤ rankBits) (hBits : 2*(M+k) ≤ bits)
    (hMax : ((3^k : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMax4 : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits))
    (hc : ∀ j : Fin 6, μ (ctx+j.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ))
    (hLocN : ∀ j : Fin (M+k), μ (locN+j.val) =
      ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ))
    (hLocO : ∀ j : Fin (M+k), μ (locO+j.val) =
      ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ))
    (hLayout : SelectorLowCartesianRawLayout (M+k) fr bits ranks srcN srcO
      dstN dstO locN locO ctx powers)
    (hPowersLive : OracleWalshInitializedRange r powers bits)
    (hContextLive : OracleWalshInitializedRange r ctx 6)
    (hLocNLive : OracleWalshInitializedRange r locN (M+k : ℕ))
    (hLocOLive : OracleWalshInitializedRange r locO (M+k : ℕ))
    (h : Exec lim P d (selectorLowCartesianRawWordsBody pPack pDecode)
      ⟨frame [a,i.val,(selectorLowWordRank 3 M o).val,((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),fr,
        powers,bits,ranks,srcN,srcO,M+k,ctx],μ⟩ out t) :
    let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o) (selectorLowSharedOuterWordAt k a)
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowCartesianRawWordsBody pPack pDecode)
      ⟨frame [a,i.val,(selectorLowWordRank 3 M o).val,((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),fr,
        powers,bits,ranks,srcN,srcO,M+k,ctx],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready dstN (M+k : ℕ) ∧
      OracleWalshInitializedRange ready dstO (M+k : ℕ) ∧
      t ≤ selectorLowCartesianPackTime k a bits+
        selectorLowCartesianUnpackScatterTime (M+k) rankBits bits+80 ∧
      (∀ j : Fin (M+k), out.mem (dstN+j.val) = ((w.1 ((binaryLocatorIndex M k QN).symm j)).val : ℤ)) ∧
      (∀ j : Fin (M+k), out.mem (dstO+j.val) = ((w.2 ((binaryLocatorIndex M k QO).symm j)).val : ℤ)) ∧
      ∀ z < fr, Outside ranks 2 z → Outside srcN (M+k) z → Outside srcO (M+k) z →
        Outside dstN (M+k) z → Outside dstO (M+k) z → out.mem z = μ z := by
  intro w
  have hSem := selectorLowCartesianPhysicalWords_meets ha i o QN QO he hPack hDecode hUnpack hDiv hMod hQuot
    hScatter hJob hDepth hPre hPreN hPreO hRank hSize hRankBits hBits hMax hMax4 hPowers hc hLocN hLocO hLayout
  obtain ⟨code,hCode,reference,spent,hRef,hTime,hPost⟩ := hSem
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef h
  obtain ⟨hBound,hMetadata,hPair⟩ := hLayout
  simp [List.pairwise_cons] at hPair
  obtain ⟨⟨_,_,_,_⟩,⟨hNO,hNDN,hNDO⟩,⟨hODN,hODO⟩,hDST⟩ := hPair
  let eN := finSumFinEquiv.symm.trans (binaryLocatorIndex M k QN)
  let eO := finSumFinEquiv.symm.trans (binaryLocatorIndex M k QO)
  let normal := w.1 ∘ (finSumFinEquiv : Fin M ⊕ Fin k ≃ Fin (M+k)).symm
  let opposite := w.2 ∘ (finSumFinEquiv : Fin M ⊕ Fin k ≃ Fin (M+k)).symm
  have h43 : (3 : ℕ)^(M+k) ≤ 4^(M+k) := Nat.pow_le_pow_left (by decide) _
  have h4 : (4 : ℕ)^(M+k) = 2^(2*(M+k)) := by rw [pow_mul]; rfl
  have hnWord := (selectorLowWordRank 4 (M+k) normal).isLt
  have hoWord := (selectorLowWordRank 3 (M+k) opposite).isLt.trans_le h43
  have hWord := hPre.word
  have hVS : (V : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ ((3^k : ℕ) : ℤ) := by positivity
    omega
  have hFitN : ((4^M*4^k : ℕ) : ℤ) ≤ lim.word := by
    rw [← pow_add]
    exact (by exact_mod_cast hSize : ((4^(M+k) : ℕ) : ℤ) ≤ V).trans hVS
  have hFitO : ((3^M*3^k : ℕ) : ℤ) ≤ lim.word := by
    rw [← pow_add]
    exact (by exact_mod_cast h43.trans hSize : ((3^(M+k) : ℕ) : ℤ) ≤ V).trans hVS
  have hBits' : 4^(M+k) ≤ 2^bits := h4 ▸ Nat.pow_le_pow_right (by decide) hBits
  have hRankBits' : 4^(M+k) ≤ 2^rankBits := h4 ▸ Nat.pow_le_pow_right (by decide) hRankBits
  have hADiv : a/3^k < 2^bits := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (ha.trans_le (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide) (Nat.le_add_left k M)).trans hBits')))
  have hPackSem := selectorLowCartesianPack_meets (d := d+1) hPack hDiv hMod hQuot (by omega)
    ha i.isLt (selectorLowWordRank 3 M o).isLt hPre hRank hADiv hMax hFitN hFitO hPowers
    (hBound powers bits (by simp)) (hBound ranks 2 (by simp))
  obtain ⟨ready,hTrack,hN,hO⟩ := oracleLightSelectorLowCartesianRawWords_initialized
    (dstN := dstN) (dstO := dstO) hPack hDecode hDiv hMod hQuot (by simpa [frame] using hPowersLive) h (by
    intro packed after packTime work live hPackRun hLive args hRun
    obtain ⟨packCode,hPackCode,packRef,_,hPackRef,_,hPackPost⟩ := hPackSem
    rw [hPack,Option.some.injEq] at hPackCode
    subst packCode
    have hEq := (oracleNativeExec_unique hPackRef (by
      simpa [frame,List.range_succ,List.range_zero,List.map_append,List.map_cons] using hPackRun)).1
    subst packRef
    have hRanks := selectorLowCartesianPackedRanks_flat ha i o
    have hRankN : packed.mem ranks = ((selectorLowWordRank 4 (M+k) normal).val : ℤ) := by
      rw [hPackPost.2.1,hRanks]
    have hRankO : packed.mem (ranks+1) = ((selectorLowWordRank 3 (M+k) opposite).val : ℤ) := by
      rw [hPackPost.2.2.1,hRanks]
    have hFixed {p len j : ℕ}
        (hp : (p,len) ∈ [(ctx,6),(powers,bits),(locN,M+k),(locO,M+k)]) (hj : j < len) :
        packed.mem (p+j) = μ (p+j) := by
      have hB := hBound p len (List.mem_append_left _ hp)
      have hApart := hMetadata p len ranks 2 hp (by simp)
      unfold Apart at hApart
      exact hPackPost.2.2.2 _ (by omega) (by unfold Outside; omega)
    have hPowers' : Seg packed.mem powers (powList 2 bits) :=
      hPowers.congr (fun j hj => hFixed (len := bits) (by simp) (by simpa only [length_powList] using hj))
    have hAddr : ((ranks : ℤ)+1).toNat = ranks+1 := by omega
    have hRun' : Exec lim P (d+1) (selectorLowCartesianUnpackScatterBody pUnpack pScatter)
        ⟨frame [(selectorLowWordRank 4 (M+k) normal).val,(selectorLowWordRank 3 (M+k) opposite).val,
          fr,powers,bits,srcN,srcO,M+k,ctx],packed.mem⟩ after work := by
      simpa [args,frame,hRankN,hRankO,hAddr] using hRun
    obtain ⟨final,hTrack,hOutN,hOutO⟩ := oracleLightSelectorLowCartesianUnpackScatter_initialized
      (dstN := dstN) (dstO := dstO) hUnpack hScatter hDiv hMod hQuot
      (by simpa [frame] using hPowersLive.mono hLive) hRun' (by
        intro first second scat normalTime oppositeTime scatterTime scatterLive hFirst hSecond hCarry
          hSourceN hSourceO hScatterRun
        have hNPre := selectorLowRadixUnpack_meets (d := d+2) (rankBits := rankBits) (μ := packed.mem)
          normal hUnpack hDiv hMod hQuot (by omega) hPreN (hnWord.le.trans hSize) (hnWord.trans_le hRankBits')
          (hnWord.trans_le hBits') hMax4 hPowers' (hBound powers bits (by simp))
          (hBound srcN (M+k) (by simp)) (hMetadata powers bits srcN (M+k) (by simp) (by simp))
        obtain ⟨nCode,hNCode,nRef,_,hNRef,_,hNPost⟩ := hNPre
        rw [hUnpack,Option.some.injEq] at hNCode
        subst nCode
        have hNEq := (oracleNativeExec_unique hNRef (by simpa [frame] using hFirst)).1
        subst nRef
        have hStableN {p len j : ℕ}
            (hp : (p,len) ∈ [(ctx,6),(powers,bits),(locN,M+k),(locO,M+k)]) (hj : j < len) :
            first.mem (p+j) = μ (p+j) := by
          have hB := hBound p len (List.mem_append_left _ hp)
          have hApart := hMetadata p len srcN (M+k) hp (by simp)
          unfold Apart at hApart
          exact (hNPost.2.2 _ (by omega) (by unfold Outside; omega)).trans (hFixed hp hj)
        have hPowers'' : Seg first.mem powers (powList 2 bits) :=
          hPowers.congr (fun j hj => hStableN (len := bits) (by simp) (by simpa only [length_powList] using hj))
        have hOmax : (3 : ℤ)*(2 : ℤ)^bits ≤ lim.word := by
          have hz : 0 ≤ (2 : ℤ)^bits := by positivity
          omega
        have hOPre := selectorLowRadixUnpack_meets (d := d+2) (rankBits := rankBits) (μ := first.mem)
          opposite hUnpack hDiv hMod hQuot (by omega) hPreO (hoWord.le.trans hSize) (hoWord.trans_le hRankBits')
          (hoWord.trans_le hBits') hOmax hPowers'' (hBound powers bits (by simp))
          (hBound srcO (M+k) (by simp)) (hMetadata powers bits srcO (M+k) (by simp) (by simp))
        obtain ⟨oCode,hOCode,oRef,_,hORef,_,hOPost⟩ := hOPre
        rw [hUnpack,Option.some.injEq] at hOCode
        subst oCode
        have hOEq := (oracleNativeExec_unique hORef (by simpa [frame] using hSecond)).1
        subst oRef
        have hStable {p len j : ℕ}
            (hp : (p,len) ∈ [(ctx,6),(powers,bits),(locN,M+k),(locO,M+k)]) (hj : j < len) :
            second.mem (p+j) = μ (p+j) := by
          have hB := hBound p len (List.mem_append_left _ hp)
          have hApart := hMetadata p len srcO (M+k) hp (by simp)
          unfold Apart at hApart
          exact (hOPost.2.2 _ (by omega) (by unfold Outside; omega)).trans (hStableN hp hj)
        have hLogicalN (j : Fin (M+k)) : second.mem (srcN+j.val) = ((normal j).val : ℤ) := by
          have hB := hBound srcN (M+k) (by simp)
          have hJ := j.isLt
          have hApart := hNO
          unfold Apart at hApart
          exact (hOPost.2.2 _ (by omega) (by unfold Outside; omega)).trans (hNPost.2.1 j)
        have hDr : ∀ p n, (p,n) ∈ [(ctx,6),(srcN,M+k),(srcO,M+k),(locN,M+k),(locO,M+k)] →
            Apart p n dstN (M+k) ∧ Apart p n dstO (M+k) := by
          intro p n hp
          rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hp :
            (p,n) = (ctx,6) ∨ (p,n) = (srcN,M+k) ∨ (p,n) = (srcO,M+k) ∨
            (p,n) = (locN,M+k) ∨ (p,n) = (locO,M+k)) with hC|hN|hO|hL|hR
          · exact ⟨hMetadata p n _ _ (by simp [hC]) (by simp),hMetadata p n _ _ (by simp [hC]) (by simp)⟩
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hN; exact ⟨hNDN,hNDO⟩
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hO; exact ⟨hODN,hODO⟩
          · exact ⟨hMetadata p n _ _ (by simp [hL]) (by simp),hMetadata p n _ _ (by simp [hL]) (by simp)⟩
          · exact ⟨hMetadata p n _ _ (by simp [hR]) (by simp),hMetadata p n _ _ (by simp [hR]) (by simp)⟩
        have hToSpace {p n : ℕ} (hp : (p,n) ∈ [(ctx,6),(powers,bits),(locN,M+k),(locO,M+k)] ++
            [(ranks,2),(srcN,M+k),(srcO,M+k),(dstN,M+k),(dstO,M+k)]) : p+n ≤ lim.space :=
          (hBound p n hp).trans (by have := hPre.free; omega)
        have hSmall : (4 : ℤ) ≤ lim.word := by
          have hPos : (0 : ℤ) < (2 : ℤ)^bits := by positivity
          have hTwo : (1 : ℤ) ≤ (2 : ℤ)^bits := by omega
          nlinarith
        have hC := oracleLightSelectorLowCartesianRawScatter_closed_initialized eN eO normal opposite hJob
          (fun j => (hStable (by simp) j.isLt).trans (hc j)) hLogicalN hOPost.2.1
          (fun j => (hStable (by simp) j.isLt).trans (hLocN j))
          (fun j => (hStable (by simp) j.isLt).trans (hLocO j))
          (hToSpace (by simp)) (hToSpace (by simp)) (hToSpace (by simp))
          (hToSpace (by simp)) (hToSpace (by simp)) (hToSpace (by simp)) (hToSpace (by simp))
          hDr hDST hPre.space hSmall (hContextLive.mono (hLive.trans hCarry))
          (by simpa [frame,Nat.cast_add] using hSourceN) (by simpa [frame,Nat.cast_add] using hSourceO)
          (hLocNLive.mono (hLive.trans hCarry)) (hLocOLive.mono (hLive.trans hCarry))
          (by simpa [frame,Nat.cast_add] using hScatterRun)
        simpa [frame,Nat.cast_add] using hC)
    exact ⟨final,by simpa [args,frame,hRankN,hRankO,hAddr] using hTrack,
      by simpa [frame,Nat.cast_add] using hOutN,by simpa [frame,Nat.cast_add] using hOutO⟩)
  exact ⟨ready,hTrack,by simpa [frame,Nat.cast_add] using hN,by simpa [frame,Nat.cast_add] using hO,
    hTime,hPost.2⟩

set_option maxHeartbeats 2500000 in
theorem oracleLightSelectorLowAlignedCartesianPhysicalOperand_initialized {lim : Limits} {P : Program}
    {d t entry pWords pRead M k a fr wordsFr powers bits ranks srcN srcO scatterCtx
      dstN dstO weightPowers readerCtx rankBits maskLevels V locN locO
      pPack pDecode pDivmod pMod pQuot pUnpack pScatter pJob : ℕ} {μ mem : ℕ → ℤ} {ctx : ℕ} {out : State} {live : Set ℤ}
    (readerExtra : ℕ) (i : Fin (4^M)) (o : Fin M → Fin 3) (QN QO : WalshBandBlock M k)
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (band : WalshBandTransform ℤ M k)
    {sourceGates : Bool} (readerCode : SelectorLowConcreteOperandCode P pRead sourceGates)
    (he : P[entry]? = some (selectorLowCartesianOperandBody pWords pRead))
    (ha : a < 4^k*3^k)
    (hDepth : d+4 < lim.depth)
    (hWordsEntry : P[pWords]? = some (selectorLowCartesianRawWordsBody pPack pDecode))
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDivmod))
    (hDecode : P[pDecode]? = some (selectorLowCartesianUnpackScatterBody pUnpack pScatter))
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hScatter : P[pScatter]? = some (walshRawSelectorSweepBody pJob))
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hPre : Emod.Pre lim (3^k) V wordsFr)
    (hPreN : Emod.Pre lim 4 V wordsFr) (hPreO : Emod.Pre lim 3 V wordsFr)
    (hRank : a ≤ V) (hSize : 4^(M+k) ≤ V)
    (hRankBits : 2*(M+k) ≤ rankBits) (hBits : 2*(M+k) ≤ bits)
    (hMax : ((3^k : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMax4 : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg mem powers (powList 2 bits))
    (hc : ∀ j : Fin 6, mem (scatterCtx+j.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ))
    (hLocN : ∀ j : Fin (M+k), mem (locN+j.val) =
      ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ))
    (hLocO : ∀ j : Fin (M+k), mem (locO+j.val) =
      ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ))
    (hLayout : SelectorLowCartesianRawLayout (M+k) wordsFr bits ranks srcN srcO
      dstN dstO locN locO scatterCtx powers)
    (hScratch : ∀ z < fr, z < wordsFr ∧ Outside ranks 2 z ∧ Outside srcN (M+k) z ∧
      Outside srcO (M+k) z ∧ Outside dstN (M+k) z ∧ Outside dstO (M+k) z)
    (hTail : (List.range 17).map (fun j => μ (ctx+1+j)) =
      ([((selectorLowWordRank 3 M o).val : ℤ),((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,
        walshLocatorBitWord right,run,weightPowers,readerCtx] : List ℤ))
    (hPowersLive : OracleWalshInitializedRange live powers bits)
    (hScatterLive : OracleWalshInitializedRange live scatterCtx 6)
    (hLocNLive : OracleWalshInitializedRange live locN (M+k : ℕ))
    (hLocOLive : OracleWalshInitializedRange live locO (M+k : ℕ))
    (h : Exec lim P d (selectorLowCartesianOperandBody pWords pRead)
      ⟨frame ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1),mem⟩ out t) :
   let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
      (selectorLowSharedOuterWordAt k a)
    let normal := w.1 ∘ (binaryLocatorIndex M k QN).symm
    let opposite := w.2 ∘ (binaryLocatorIndex M k QO).symm
    (∀ mid,
      (∀ j : Fin (M+k), mid (dstN+j.val) = ((normal j).val : ℤ)) →
      (∀ j : Fin (M+k), mid (dstO+j.val) = ((opposite j).val : ℤ)) →
      Kept mem mid fr →
      Meets lim P pRead (d+1)
        [dstN,dstO,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,readerCtx]
        mid (walshConcreteLocatorWeightedTime M k maskLevels bits+readerExtra)
        (fun ret out => ret = walshGlobalOperand right good Γ Ξ band run normal opposite ∧
          Kept mid out fr)) →
    (∀ (produced after : State) work ready,
      live ⊆ ready →
      OracleWalshInitializedRange ready dstN (M+k : ℕ) →
      OracleWalshInitializedRange ready dstO (M+k : ℕ) →
      (∀ j : Fin (M+k), produced.mem (dstN+j.val) = ((normal j).val : ℤ)) →
      (∀ j : Fin (M+k), produced.mem (dstO+j.val) = ((opposite j).val : ℤ)) →
      Kept mem produced.mem fr →
      Exec lim P (d+1) (walshGlobalOperandBody readerCode.pCount readerCode.pGood readerCode.pContextRead)
        ⟨frame [dstN,dstO,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,readerCtx],produced.mem⟩
        after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1)
        (walshGlobalOperandBody readerCode.pCount readerCode.pGood readerCode.pContextRead)
        ⟨frame [dstN,dstO,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,readerCtx],produced.mem⟩
        after work ready final) →
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowCartesianOperandBody pWords pRead)
      ⟨frame ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1),mem⟩ out t live final ∧
      t ≤ selectorLowCartesianOperandTime M k a rankBits bits maskLevels+readerExtra ∧
      out.loc 0 = selectorLowRawBlock (selectorLowAlignedRaw right run good Γ Ξ band QN QO)
        o (selectorLowSharedOuterWordAt k a) i.val ∧ Kept mem out.mem fr := by
  intro w normal opposite hRead hReader
  have hSem := selectorLowAlignedCartesianPhysicalOperand_meets readerExtra i o QN QO right run good Γ Ξ band
    he ha hDepth hWordsEntry hPack hDecode hUnpack hDiv hMod hQuot hScatter hJob hPre hPreN hPreO
    hRank hSize hRankBits hBits hMax hMax4 hPowers hc hLocN hLocO hLayout hScratch hTail hRead
  obtain ⟨code,hCode,reference,spent,hRef,hTime,hPost⟩ := hSem
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef h
  let args : List ℤ := [a,i.val,(selectorLowWordRank 3 M o).val,((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
    powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,walshLocatorBitWord right,run,weightPowers,readerCtx]
  have hArgs : (a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1 = args :=
    selectorLowOperandRowArgs_of_tail a i.val _ hTail
  rw [hArgs] at h ⊢
  have hWordsSem := selectorLowCartesianPhysicalWords_meets (d := d+1) ha i o QN QO
    hWordsEntry hPack hDecode hUnpack hDiv hMod hQuot hScatter hJob (by omega)
    hPre hPreN hPreO hRank hSize hRankBits hBits hMax hMax4 hPowers hc hLocN hLocO hLayout
  obtain ⟨final,hTrack⟩ := oracleLightSelectorLowCartesianOperand_initialized hWordsEntry readerCode.he h (by
    intro produced work hRun
    have hRun' : Exec lim P (d+1) (selectorLowCartesianRawWordsBody pPack pDecode)
        ⟨frame [a,i.val,(selectorLowWordRank 3 M o).val,((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
          powers,bits,ranks,srcN,srcO,M+k,scatterCtx],mem⟩ produced work := by
      simpa [args,frame,List.range_succ,List.range_zero,List.map_append,List.map_cons] using hRun
    obtain ⟨ready,hTrack,hN,hO,_⟩ := oracleLightSelectorLowCartesianPhysicalWords_initialized ha i o QN QO
      hWordsEntry hPack hDecode hUnpack hDiv hMod hQuot hScatter hJob (by omega) hPre hPreN hPreO hRank
      hSize hRankBits hBits hMax hMax4 hPowers hc hLocN hLocO hLayout hPowersLive hScatterLive hLocNLive hLocOLive hRun'
    exact ⟨ready,by simpa [args,frame,List.range_succ,List.range_zero,List.map_append,List.map_cons] using hTrack,
      by simpa [args,frame,Nat.cast_add] using hN,by simpa [args,frame,Nat.cast_add] using hO⟩) (by
    intro produced after produceTime work ready hProduced hKeep hN hO hRun
    obtain ⟨wordCode,hWordCode,reference,_,hWordRef,_,hWordPost⟩ := hWordsSem
    rw [hWordsEntry,Option.some.injEq] at hWordCode
    subst wordCode
    have hEq := (oracleNativeExec_unique hWordRef (by
      simpa [args,frame,List.range_succ,List.range_zero,List.map_append,List.map_cons] using hProduced)).1
    subst reference
    have hFrame : Kept mem produced.mem fr := by
      intro z hz
      obtain ⟨hz',hr,hsn,hso,hdn,hdo⟩ := hScratch z hz
      exact hWordPost.2.2.2 z hz' hr hsn hso hdn hdo
    obtain ⟨final,hReadTrack⟩ := hReader produced after work ready hKeep
      (by simpa [args,frame,Nat.cast_add] using hN) (by simpa [args,frame,Nat.cast_add] using hO)
      hWordPost.2.1 hWordPost.2.2.1 hFrame (by simpa [args,frame,Nat.cast_add] using hRun)
    exact ⟨final,by simpa [args,frame,Nat.cast_add] using hReadTrack⟩)
  exact ⟨final,hTrack,hTime,hPost⟩

set_option maxHeartbeats 2500000 in
theorem oracleLightSelectorLowPhaseCartesianOperand_initialized {lim : Limits} {P : Program}
    {d t entry pWords pRead M k a fr wordsFr powers bits ranks srcN srcO scatterCtx
      dstN dstO weightPowers readerCtx rankBits V locN locO
      pPack pDecode pDivmod pMod pQuot pUnpack pScatter pJob : ℕ} {μ mem : ℕ → ℤ} {ctx : ℕ} {out : State} {live : Set ℤ}
    (i : Fin (4^M)) (o : Fin M → Fin 3) (QN QO : WalshBandBlock M k)
    (right : Bool) (run : ℤ)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (band : WalshBandTransform ℤ M k)
    (readerCode : SelectorLowNativeOperandCode P pRead)
    (he : P[entry]? = some (selectorLowCartesianOperandBody pWords pRead))
    (ha : a < 4^k*3^k)
    (hDepth : d+4 < lim.depth)
    (hWordsEntry : P[pWords]? = some (selectorLowCartesianRawWordsBody pPack pDecode))
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDivmod))
    (hDecode : P[pDecode]? = some (selectorLowCartesianUnpackScatterBody pUnpack pScatter))
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hScatter : P[pScatter]? = some (walshRawSelectorSweepBody pJob))
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hPre : Emod.Pre lim (3^k) V wordsFr)
    (hPreN : Emod.Pre lim 4 V wordsFr) (hPreO : Emod.Pre lim 3 V wordsFr)
    (hRank : a ≤ V) (hSize : 4^(M+k) ≤ V)
    (hRankBits : 2*(M+k) ≤ rankBits) (hBits : 2*(M+k) ≤ bits)
    (hMax : ((3^k : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMax4 : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg mem powers (powList 2 bits))
    (hc : ∀ j : Fin 6, mem (scatterCtx+j.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ))
    (hLocN : ∀ j : Fin (M+k), mem (locN+j.val) =
      ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ))
    (hLocO : ∀ j : Fin (M+k), mem (locO+j.val) =
      ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ))
    (hLayout : SelectorLowCartesianRawLayout (M+k) wordsFr bits ranks srcN srcO
      dstN dstO locN locO scatterCtx powers)
    (hScratch : ∀ z < fr, z < wordsFr ∧ Outside ranks 2 z ∧ Outside srcN (M+k) z ∧
      Outside srcO (M+k) z ∧ Outside dstN (M+k) z ∧ Outside dstO (M+k) z)
    (hTail : (List.range 17).map (fun j => μ (ctx+1+j)) =
      ([((selectorLowWordRank 3 M o).val : ℤ),((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,
        walshLocatorBitWord right,run,weightPowers,readerCtx] : List ℤ))
    (hPowersLive : OracleWalshInitializedRange live powers bits)
    (hScatterLive : OracleWalshInitializedRange live scatterCtx 6)
    (hLocNLive : OracleWalshInitializedRange live locN (M+k : ℕ))
    (hLocOLive : OracleWalshInitializedRange live locO (M+k : ℕ))
    (h : Exec lim P d (selectorLowCartesianOperandBody pWords pRead)
      ⟨frame ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1),mem⟩ out t) :
   let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
      (selectorLowSharedOuterWordAt k a)
    let normal := w.1 ∘ (binaryLocatorIndex M k QN).symm
    let opposite := w.2 ∘ (binaryLocatorIndex M k QO).symm
    (∀ mid,
      (∀ j : Fin (M+k), mid (dstN+j.val) = ((normal j).val : ℤ)) →
      (∀ j : Fin (M+k), mid (dstO+j.val) = ((opposite j).val : ℤ)) →
      Kept mem mid fr →
      Meets lim P pRead (d+1)
        [dstN,dstO,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,readerCtx]
        mid (walshNativeLocatorWeightedTime M k bits)
        (fun ret out => ret = walshGlobalOperand right {QN} Γ Ξ band run normal opposite ∧
          Kept mid out fr)) →
    (∀ (produced after : State) work ready,
      live ⊆ ready →
      OracleWalshInitializedRange ready dstN (M+k : ℕ) →
      OracleWalshInitializedRange ready dstO (M+k : ℕ) →
      (∀ j : Fin (M+k), produced.mem (dstN+j.val) = ((normal j).val : ℤ)) →
      (∀ j : Fin (M+k), produced.mem (dstO+j.val) = ((opposite j).val : ℤ)) →
      Kept mem produced.mem fr →
      Exec lim P (d+1) (walshGlobalOperandBody readerCode.pCount readerCode.pGood readerCode.pContextRead)
        ⟨frame [dstN,dstO,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,readerCtx],produced.mem⟩
        after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1)
        (walshGlobalOperandBody readerCode.pCount readerCode.pGood readerCode.pContextRead)
        ⟨frame [dstN,dstO,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,readerCtx],produced.mem⟩
        after work ready final) →
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowCartesianOperandBody pWords pRead)
      ⟨frame ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1),mem⟩ out t live final ∧
      t ≤ selectorLowCartesianOperandTime M k a rankBits bits 0 ∧
      out.loc 0 = selectorLowRawBlock (selectorLowAlignedRaw right run {QN} Γ Ξ band QN QO)
        o (selectorLowSharedOuterWordAt k a) i.val ∧ Kept mem out.mem fr := by
  intro w normal opposite hRead hReader
  have hSem := selectorLowPhaseCartesianOperand_meets i o QN QO right run Γ Ξ band
    he ha hDepth hWordsEntry hPack hDecode hUnpack hDiv hMod hQuot hScatter hJob hPre hPreN hPreO
    hRank hSize hRankBits hBits hMax hMax4 hPowers hc hLocN hLocO hLayout hScratch hTail hRead
  obtain ⟨code,hCode,reference,spent,hRef,hTime,hPost⟩ := hSem
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef h
  let args : List ℤ := [a,i.val,(selectorLowWordRank 3 M o).val,((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
    powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,walshLocatorBitWord right,run,weightPowers,readerCtx]
  have hArgs : (a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1 = args :=
    selectorLowOperandRowArgs_of_tail a i.val _ hTail
  rw [hArgs] at h ⊢
  have hWordsSem := selectorLowCartesianPhysicalWords_meets (d := d+1) ha i o QN QO
    hWordsEntry hPack hDecode hUnpack hDiv hMod hQuot hScatter hJob (by omega)
    hPre hPreN hPreO hRank hSize hRankBits hBits hMax hMax4 hPowers hc hLocN hLocO hLayout
  obtain ⟨final,hTrack⟩ := oracleLightSelectorLowCartesianOperand_initialized hWordsEntry readerCode.he h (by
    intro produced work hRun
    have hRun' : Exec lim P (d+1) (selectorLowCartesianRawWordsBody pPack pDecode)
        ⟨frame [a,i.val,(selectorLowWordRank 3 M o).val,((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
          powers,bits,ranks,srcN,srcO,M+k,scatterCtx],mem⟩ produced work := by
      simpa [args,frame,List.range_succ,List.range_zero,List.map_append,List.map_cons] using hRun
    obtain ⟨ready,hTrack,hN,hO,_⟩ := oracleLightSelectorLowCartesianPhysicalWords_initialized ha i o QN QO
      hWordsEntry hPack hDecode hUnpack hDiv hMod hQuot hScatter hJob (by omega) hPre hPreN hPreO hRank
      hSize hRankBits hBits hMax hMax4 hPowers hc hLocN hLocO hLayout hPowersLive hScatterLive hLocNLive hLocOLive hRun'
    exact ⟨ready,by simpa [args,frame,List.range_succ,List.range_zero,List.map_append,List.map_cons] using hTrack,
      by simpa [args,frame,Nat.cast_add] using hN,by simpa [args,frame,Nat.cast_add] using hO⟩) (by
    intro produced after produceTime work ready hProduced hKeep hN hO hRun
    obtain ⟨wordCode,hWordCode,reference,_,hWordRef,_,hWordPost⟩ := hWordsSem
    rw [hWordsEntry,Option.some.injEq] at hWordCode
    subst wordCode
    have hEq := (oracleNativeExec_unique hWordRef (by
      simpa [args,frame,List.range_succ,List.range_zero,List.map_append,List.map_cons] using hProduced)).1
    subst reference
    have hFrame : Kept mem produced.mem fr := by
      intro z hz
      obtain ⟨hz',hr,hsn,hso,hdn,hdo⟩ := hScratch z hz
      exact hWordPost.2.2.2 z hz' hr hsn hso hdn hdo
    obtain ⟨final,hReadTrack⟩ := hReader produced after work ready hKeep
      (by simpa [args,frame,Nat.cast_add] using hN) (by simpa [args,frame,Nat.cast_add] using hO)
      hWordPost.2.1 hWordPost.2.2.1 hFrame (by simpa [args,frame,Nat.cast_add] using hRun)
    exact ⟨final,by simpa [args,frame,Nat.cast_add] using hReadTrack⟩)
  exact ⟨final,hTrack,hTime,hPost⟩

end APSPResearch

end

/-! ### merged from `OracleLightPhysicalRequestFrameInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

set_option maxHeartbeats 1400000 in
/-- Apply the existing decoder, shift-context and lookup-preparation
postconditions to the same executions that initialize their records. -/
theorem oracleLightWalshRankedPhysicalLookup_fromStageSpecs_initialized
    {lim : Limits} {P : Program}
    {d t pRoute pRelay pDivmod pMod pQuot pDescriptor pPrepared pWrite pPrepare pLookup pRank pCtx : ℕ}
    {a b : State} {r : Set ℤ}
    (decoded allocated prepared : (ℕ → ℤ) → Prop)
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookup : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pCtx))
    (hPowers : OracleWalshInitializedRange r (a.loc 34) (a.loc 35))
    (hShiftL : a.loc 23+a.loc 28 ∈ r) (hShiftR : a.loc 24+a.loc 29 ∈ r)
    (hDecodeSpec : ∃ fuel, Meets lim P pRoute (d+1) ([30,31,32,33,34,35,0].map a.loc) a.mem fuel
      (fun _ mem => decoded mem))
    (hAllocateSpec : ∀ mem, decoded mem →
      ∃ fuel, Meets lim P pDescriptor (d+2)
        ([22,17,20,23,24,25,26,27,28,29,11].map a.loc) mem fuel (fun _ mem' => allocated mem'))
    (hPrepareSpec : ∀ mem, allocated mem →
      ∃ fuel, Meets lim P pPrepare (d+3) ((List.range 13).map a.loc) mem fuel (fun _ mem' => prepared mem'))
    (h : Exec lim P d (walshRankedPhysicalLookupBody pRoute pRelay) a b t)
    (hQuery : ∀ mem after work known, prepared mem → r ⊆ known →
      OracleWalshInitializedRange known (a.loc 22) 10 →
      OracleWalshInitializedRange known (a.loc 11) 3 →
      Exec lim P (d+3) (walshBandLocatorPairRanksBody pRank pCtx)
        ⟨frame ([13,14,15,16,17,18,19,20,21,22].map a.loc),mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+3) (walshBandLocatorPairRanksBody pRank pCtx)
        ⟨frame ([13,14,15,16,17,18,19,20,21,22].map a.loc),mem⟩ after work known final) :
    ∃ ready, OracleNativeInitializedExec lim P d (walshRankedPhysicalLookupBody pRoute pRelay) a b t r ready := by
  refine oracleLightWalshRankedPhysicalLookup_fromQuery_initialized hRoute hDiv hm hq hRelay hDescriptor
    hWrite hPrepared hPrepare hLookup hPowers hShiftL hShiftR h ?_
  intro mid routeCtx lookupCtx after td ta tp time known hDecode hAllocate hPrep hKeep hRouteCtx hLookupCtx hRun
  obtain ⟨_,hDecoded⟩ := hDecodeSpec
  have hM : decoded mid.mem :=
    oracleLightNativeCall_post (by simpa [List.map_map,Function.comp_def,Expr.val] using hDecoded) hDecode
  obtain ⟨_,hAllocated⟩ := hAllocateSpec mid.mem hM
  have hR : allocated routeCtx.mem :=
    oracleLightNativeCall_post (by simpa [List.map_map,Function.comp_def,Expr.val,frame] using hAllocated) hAllocate
  obtain ⟨prepareFuel,hPrepared⟩ := hPrepareSpec routeCtx.mem hR
  change Meets lim P pPrepare (d+3)
    [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6,a.loc 7,a.loc 8,a.loc 9,a.loc 10,a.loc 11,a.loc 12]
    routeCtx.mem prepareFuel (fun _ mem => prepared mem) at hPrepared
  have hL : prepared lookupCtx.mem := oracleLightNativeCall_post
    (by simpa [List.map_map,Function.comp_def,Expr.val,frame] using hPrepared) hPrep
  exact hQuery lookupCtx.mem after time known hL hKeep hRouteCtx hLookupCtx hRun

set_option maxHeartbeats 1600000 in
/-- Use the decoder's authenticated state to identify the two pointers
that the source relay supplies to the descriptor allocator. -/
theorem oracleLightWalshRankedSourceRoute_fromStageSpecs_initialized
    {lim : Limits} {P : Program}
    {d t pRoute pSource pRelay pDivmod pMod pQuot pDescriptor pPrepared pWrite pPrepare pLookup pRank pCtx : ℕ}
    {a b : State} {r : Set ℤ}
    (decoded allocated prepared : (ℕ → ℤ) → Prop)
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hSource : P[pSource]? = some (walshSourceRouteRelayBody pRelay))
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookup : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pCtx))
    (hPowers : OracleWalshInitializedRange r (a.loc 34) (a.loc 35))
    (hShiftL : a.loc 23+a.loc 28 ∈ r) (hShiftR : a.loc 24+a.loc 29 ∈ r)
    (hDecodeSpec : ∃ fuel, Meets lim P pRoute (d+1) ([30,31,32,33,34,35,0].map a.loc) a.mem fuel
      (fun _ mem => decoded mem))
    (hAllocateSpec : ∀ mem, decoded mem →
      let src : State := ⟨frame ((List.range 30).map a.loc),mem⟩
      let loc := frame (((List.range 30).map walshSourceRouteArg).map (·.val src))
      ∃ fuel, Meets lim P pDescriptor (d+3)
        ([22,17,20,23,24,25,26,27,28,29,11].map loc) mem fuel (fun _ mem' => allocated mem'))
    (hPrepareSpec : ∀ mem, allocated mem →
      ∃ fuel, Meets lim P pPrepare (d+4) ((List.range 13).map a.loc) mem fuel (fun _ mem' => prepared mem'))
    (h : Exec lim P d (walshRankedPhysicalLookupBody pRoute pSource) a b t)
    (hQuery : ∀ mem after work known, prepared mem → r ⊆ known →
      OracleWalshInitializedRange known (a.loc 22) 10 →
      OracleWalshInitializedRange known (a.loc 11) 3 →
      Exec lim P (d+4) (walshBandLocatorPairRanksBody pRank pCtx)
        ⟨frame ([13,14,15,16,17,18,19,20,21,22].map a.loc),mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+4) (walshBandLocatorPairRanksBody pRank pCtx)
        ⟨frame ([13,14,15,16,17,18,19,20,21,22].map a.loc),mem⟩ after work known final) :
    ∃ ready, OracleNativeInitializedExec lim P d (walshRankedPhysicalLookupBody pRoute pSource) a b t r ready := by
  refine oracleLightWalshRankedSourceRoute_fromQuery_initialized hRoute hDiv hm hq hSource hRelay
    hDescriptor hWrite hPrepared hPrepare hLookup hPowers hShiftL hShiftR h ?_
  intro mid routeCtx lookupCtx after td ta tp time known hDecode src args loc hAllocate hPrep hKeep
    hRouteCtx hLookupCtx hRun
  obtain ⟨_,hDecoded⟩ := hDecodeSpec
  have hM : decoded mid.mem :=
    oracleLightNativeCall_post (by simpa [List.map_map,Function.comp_def,Expr.val] using hDecoded) hDecode
  obtain ⟨_,hAllocated⟩ := hAllocateSpec mid.mem hM
  have hR : allocated routeCtx.mem :=
    oracleLightNativeCall_post hAllocated hAllocate
  obtain ⟨prepareFuel,hPrepared⟩ := hPrepareSpec routeCtx.mem hR
  have hL : prepared lookupCtx.mem := oracleLightNativeCall_post hPrepared hPrep
  exact hQuery lookupCtx.mem after time known hL hKeep hRouteCtx hLookupCtx hRun

/-- Transfer a read-only operand region's exact memory and initialization
facts to a later request state. -/
theorem oracleLightOperandRegion_loaded
    {regions : List (ℕ × ℕ)} {μ mem : ℕ → ℤ} {r ready : Set ℤ}
    (hStable : ∀ p n, (p,n) ∈ regions → ∀ off < n, mem (p+off) = μ (p+off))
    (hLive : ∀ p n, (p,n) ∈ regions → OracleWalshInitializedRange r p n)
    (hKeep : r ⊆ ready)
    {p n : ℕ} (hRegion : (p,n) ∈ regions) :
    OracleWalshInitializedRange ready p n ∧ ∀ off < n, mem (p+off) = μ (p+off) :=
  ⟨(hLive p n hRegion).mono hKeep,hStable p n hRegion⟩


/-- A live physical band in the operand frame authenticates every exact
cell queried by its locator, independently of the rest of the sweep arena. -/
theorem oracleLightPhysicalBandCell_of_region
    {M k base : ℕ} {r : Set ℤ} {good : Finset (WalshBandBlock M k)}
    (h : OracleWalshInitializedRange r base (((2^M*2^M)*selectorPhysicalBandWidth good : ℕ) : ℤ))
    (Q : ↥good) (normal freq : Fin k → Bool) (middle : FoldMiddle M) :
    (walshPhysicalBandCell base good Q normal freq middle : ℤ) ∈ r := by
  let i := (walshMiddleLayout M middle).val
  let j := (selectorPhysicalSortedSuffixRank good (Q,normal,freq)).val
  let W := selectorPhysicalBandWidth good
  have hi : i < 2^M*2^M := (walshMiddleLayout M middle).isLt
  have hj : j < W := (selectorPhysicalSortedSuffixRank good (Q,normal,freq)).isLt
  have hoff : i*W+j < (2^M*2^M)*W := calc
    _ < i*W+W := Nat.add_lt_add_left hj _
    _ = (i+1)*W := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hi
  have hCell := h (((i*W+j : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hoff)
  simpa [walshPhysicalBandCell,i,j,W,Nat.cast_add,add_assoc] using hCell


theorem oracleLightPhysicalBandCellOf_of_region
    {M k base : ℕ} {r : Set ℤ} {good : Finset (WalshBandBlock M k)}
    (h : OracleWalshInitializedRange r base (((2^M*2^M)*selectorPhysicalBandWidth good : ℕ) : ℤ))
    (order : ↥good ≃ Fin good.card) (Q : ↥good) (normal freq : Fin k → Bool) (middle : FoldMiddle M) :
    (walshPhysicalBandCellOf base order Q normal freq middle : ℤ) ∈ r := by
  let i := (walshMiddleLayout M middle).val
  let j := (selectorPhysicalSuffixRankOf order (Q,normal,freq)).val
  let W := selectorPhysicalBandWidth good
  have hi : i < 2^M*2^M := (walshMiddleLayout M middle).isLt
  have hj : j < W := (selectorPhysicalSuffixRankOf order (Q,normal,freq)).isLt
  have hoff : i*W+j < (2^M*2^M)*W := calc
    _ < i*W+W := Nat.add_lt_add_left hj _
    _ = (i+1)*W := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hi
  have hCell := h (((i*W+j : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hoff)
  simpa [walshPhysicalBandCellOf,i,j,W,Nat.cast_add,add_assoc] using hCell

set_option maxHeartbeats 2500000 in
/-- Authenticate the concrete ranked reader's route, shift context, and
band descriptor from the original request frame. The final query sees
the preserved input regions and both exact generated records. -/
theorem oracleLightWalshRankedPhysicalLookup_concreteFrame_initialized
    {lim : Limits} {P : Program}
    {d t pRoute pRelay pDivmod pMod pQuot pDescriptor pPrepared pWrite pPrepare pLookup pRank pCtx
      M k route arena side blocks block bands band stride lookupCtx routeCtx shiftTableL shiftTableR
      powers leftTable rightTable routeFr decodePowers bits V rank width mask normal gamma xi
      normalPtr oppositePtr base : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (right : Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (keep : ℕ → Prop)
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookup : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pCtx))
    (hDepth : d+2 < lim.depth)
    (hWidth : Emod.Pre lim width V routeFr) (hLabels : Emod.Pre lim (2^k) V routeFr)
    (hRank : rank ≤ V) (hBits : rank < 2^bits)
    (hMaxW : (width : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr)
    (hRouteFit : route+4 ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hBand : rank/width = band) (hMask : rank%width/2^k/2^k = mask) (hNormal : rank%width/2^k%2^k = normal)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hShiftLBefore : shiftTableL+shiftsL.length ≤ route)
    (hShiftRBefore : shiftTableR+shiftsR.length ≤ route)
    (hRouteCtxFit : routeCtx+10 ≤ lim.space) (hLookupCtxFit : lookupCtx+3 ≤ lim.space)
    (hRouteAllocApart : Apart route 3 routeCtx 10) (hAllocLookupApart : Apart routeCtx 10 lookupCtx 3)
    (hKeepDecode : ∀ z, keep z → z < routeFr ∧ Outside route 4 z)
    (hKeepAlloc : ∀ z, keep z → Outside routeCtx 10 z)
    (hKeepLookup : ∀ z, keep z → Outside lookupCtx 3 z)
    (hBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgFit : ∀ z ∈ ([arena,side,blocks,block,bands,band,stride,mask,normal,4^k,2^k,width] : List ℕ),
      (z : ℤ) ≤ lim.word)
    (hGroupFit : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocksFit : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hBaseFit : (base : ℤ) ≤ lim.word)
    (hSliceFit : ((mask*4^k+normal*2^k : ℕ) : ℤ) ≤ lim.word)
    (hDecodeLive : OracleWalshInitializedRange r decodePowers bits)
    (hShiftLLive : OracleWalshInitializedRange r shiftTableL shiftsL.length)
    (hShiftRLive : OracleWalshInitializedRange r shiftTableR shiftsR.length) :
    let sr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val
    let tr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val
    let fields := walshPhysicalRouteDescriptorWords M (2^M) sr tr powers leftTable rightTable i.val j.val lookupCtx
    let args := ([(route : ℤ),(arena : ℤ),(side : ℤ),(blocks : ℤ),(block : ℤ),(bands : ℤ),
      (stride : ℤ),((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ),(0 : ℤ),(0 : ℤ),(lookupCtx : ℤ),
      (width : ℤ),(gamma : ℤ),(xi : ℤ),(normalPtr : ℤ),(oppositePtr : ℤ),(M : ℤ),
      (k : ℤ),((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),walshLocatorBitWord right,(routeCtx : ℤ),(shiftTableL : ℤ),
      (shiftTableR : ℤ),(powers : ℤ),(leftTable : ℤ),(rightTable : ℤ),(i.val : ℤ),(j.val : ℤ),
      (rank : ℤ),(width : ℤ),((2^k : ℕ) : ℤ),(routeFr : ℤ),(decodePowers : ℤ),(bits : ℤ)] : List ℤ)
    (∀ z ∈ fields, |z| ≤ lim.word) →
    Exec lim P d (walshRankedPhysicalLookupBody pRoute pRelay) ⟨frame args,μ⟩ out t →
    (∀ mem after work known, (∀ z, keep z → mem z = μ z) → r ⊆ known →
      Seg mem routeCtx fields → OracleWalshInitializedRange known routeCtx 10 →
      Seg mem lookupCtx [base,width,((mask*4^k+normal*2^k : ℕ) : ℤ)] →
      OracleWalshInitializedRange known lookupCtx 3 →
      Exec lim P (d+3) (walshBandLocatorPairRanksBody pRank pCtx)
        ⟨frame [gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
          ((2^M : ℕ) : ℤ),walshLocatorBitWord right,routeCtx],mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+3) (walshBandLocatorPairRanksBody pRank pCtx)
        ⟨frame [gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
          ((2^M : ℕ) : ℤ),walshLocatorBitWord right,routeCtx],mem⟩ after work known final) →
    ∃ final, OracleNativeInitializedExec lim P d (walshRankedPhysicalLookupBody pRoute pRelay)
      ⟨frame args,μ⟩ out t r final := by
  intro sr tr fields args hFieldFit hRun hQuery
  have hFree := hWidth.free
  let stable (mem : ℕ → ℤ) := ∀ z, keep z → mem z = μ z
  let routeWords (mem : ℕ → ℤ) := Seg mem route [band,mask,normal]
  let decoded (mem : ℕ → ℤ) := routeWords mem ∧ stable mem ∧
    ∀ z < routeFr, Outside route 4 z → mem z = μ z
  let allocated (mem : ℕ → ℤ) := routeWords mem ∧ stable mem ∧ Seg mem routeCtx fields
  let prepared (mem : ℕ → ℤ) := stable mem ∧ Seg mem routeCtx fields ∧
    Seg mem lookupCtx [base,width,((mask*4^k+normal*2^k : ℕ) : ℤ)]
  refine oracleLightWalshRankedPhysicalLookup_fromStageSpecs_initialized decoded allocated prepared
    hRoute hDiv hm hq hRelay hDescriptor hWrite hPrepared hPrepare hLookup hDecodeLive
    (hShiftLLive i.val (by positivity) (by exact_mod_cast i.isLt))
    (hShiftRLive j.val (by positivity) (by exact_mod_cast j.isLt)) ?_ ?_ ?_ hRun ?_
  · have hSpec := selectorBandRoute_meets (d := d+1) (entry := pRoute) hRoute hDiv hm hq
      (by omega) hWidth hLabels hRank hBits hMaxW hMaxL hDecodePow hDecodeRegion hRouteFit hDecodeSep
    refine ⟨_,hSpec.mono le_rfl ?_⟩
    intro _ mem hPost
    refine ⟨?_,fun z hz => hPost.2.2.2.2 z (hKeepDecode z hz).1 (hKeepDecode z hz).2,
      hPost.2.2.2.2⟩
    intro q hq'
    have ht : q < 3 := hq'
    interval_cases q
    · simpa [hBand] using hPost.1
    · simpa [hMask] using hPost.2.1
    · simpa [hNormal] using hPost.2.2.1
  · intro mem hMem
    have hBefore (z : ℕ) (hz : z < route) : mem z = μ z :=
      hMem.2.2 z (by omega) (Or.inl hz)
    have hL (a : Fin shiftsL.length) : mem (shiftTableL+a.val) =
        ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ) :=
      (hBefore _ (by have := a.isLt; omega)).trans (hShiftL a)
    have hR (b : Fin shiftsR.length) : mem (shiftTableR+b.val) =
        ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ) :=
      (hBefore _ (by have := b.isLt; omega)).trans (hShiftR b)
    have hSpec := walshPhysicalRouteDescriptorFromShifts_meets (d := d+2) shiftsL shiftsR i j
      hDescriptor hWrite (by omega) hRouteCtxFit hWidth.space hShiftLRegion hShiftRRegion hL hR hFieldFit
    refine ⟨_,hSpec.mono le_rfl ?_⟩
    intro _ after hPost
    refine ⟨?_,fun z hz => (hPost.2.2 z (hKeepAlloc z hz)).trans (hMem.2.1 z hz),
      fun off hoff => hPost.1 ⟨off,hoff⟩⟩
    intro off hoff
    have ho : off < 3 := hoff
    rw [hPost.2.2 (route+off) (by unfold Outside Apart at *; omega)]
    exact hMem.1 off hoff
  · intro mem hMem
    have hBand' : mem route = (band : ℤ) := hMem.1 0 (by change 0 < 3; decide)
    have hMask' : mem (route+1) = (mask : ℤ) := hMem.1 1 (by change 1 < 3; decide)
    have hNorm' : mem (route+2) = (normal : ℤ) := hMem.1 2 (by change 2 < 3; decide)
    have hSpec := walshPhysicalLookupPrepare_meets (d := d+3) (entry := pPrepare) hPrepare
      (by omega) hLookupCtxFit hWidth.space hBand' hMask' hNorm' hArgFit hGroupFit hBlocksFit
      (by rw [← hBase]; exact hBaseFit) hSliceFit
    refine ⟨_,hSpec.mono le_rfl ?_⟩
    intro _ after hPost
    refine ⟨fun z hz => (hPost.2.2.2.2 z (hKeepLookup z hz)).trans (hMem.2.1 z hz),?_,?_⟩
    · intro off hoff
      have hOff : off < 10 := hoff
      rw [hPost.2.2.2.2 (routeCtx+off) (by unfold Outside Apart at *; omega)]
      exact hMem.2.2 off hoff
    · intro off hoff
      have hOff : off < 3 := hoff
      interval_cases off
      · simpa [hBase] using hPost.2.1
      · simpa using hPost.2.2.1
      · simpa using hPost.2.2.2.1
  · intro mem after work known hMem hKeep hRouteCtx hLookupCtx hExec
    exact hQuery mem after work known hMem.1 hKeep hMem.2.1 hRouteCtx hMem.2.2 hLookupCtx hExec


set_option maxHeartbeats 2500000 in
/-- Authenticate the concrete ranked source reader's two descriptors.
The route mask selects one catalog row before allocation writes its pointer. -/
theorem oracleLightWalshRankedSourceRoute_concreteFrame_initialized
    {lim : Limits} {P : Program}
    {d t pRoute pSource pRelay pDivmod pMod pQuot pDescriptor pPrepared pWrite pPrepare pLookup pRank pCtx
      M k route arena side blocks block bands band stride lookupCtx routeCtx shiftTableL shiftTableR
      powers leftBase rightBase routeFr decodePowers bits V rank width mask normal gamma xi
      normalPtr oppositePtr base : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (right : Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (keep : ℕ → Prop)
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hSource : P[pSource]? = some (walshSourceRouteRelayBody pRelay))
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookup : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pCtx))
    (hDepth : d+4 < lim.depth)
    (hWidth : Emod.Pre lim width V routeFr) (hLabels : Emod.Pre lim (2^k) V routeFr)
    (hRank : rank ≤ V) (hBits : rank < 2^bits)
    (hMaxW : (width : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr)
    (hRouteFit : route+4 ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hBand : rank/width = band) (hMask : rank%width/2^k/2^k = mask) (hNormal : rank%width/2^k%2^k = normal)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hShiftLBefore : shiftTableL+shiftsL.length ≤ route)
    (hShiftRBefore : shiftTableR+shiftsR.length ≤ route)
    (hRouteCtxFit : routeCtx+10 ≤ lim.space) (hLookupCtxFit : lookupCtx+3 ≤ lim.space)
    (hRouteAllocApart : Apart route 3 routeCtx 10) (hAllocLookupApart : Apart routeCtx 10 lookupCtx 3)
    (hKeepDecode : ∀ z, keep z → z < routeFr ∧ Outside route 4 z)
    (hKeepAlloc : ∀ z, keep z → Outside routeCtx 10 z)
    (hKeepLookup : ∀ z, keep z → Outside lookupCtx 3 z)
    (hBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgFit : ∀ z ∈ ([arena,side,blocks,block,bands,band,stride,mask,normal,4^k,2^k,width] : List ℕ),
      (z : ℤ) ≤ lim.word)
    (hGroupFit : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocksFit : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hBaseFit : (base : ℤ) ≤ lim.word)
    (hSliceFit : ((mask*4^k+normal*2^k : ℕ) : ℤ) ≤ lim.word)
    (hDecodeLive : OracleWalshInitializedRange r decodePowers bits)
    (hShiftLLive : OracleWalshInitializedRange r shiftTableL shiftsL.length)
    (hShiftRLive : OracleWalshInitializedRange r shiftTableR shiftsR.length) :
    let sr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val
    let tr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val
    let leftTable := if right then leftBase else leftBase+mask*2^M
    let rightTable := if right then rightBase+mask*2^M else rightBase
    let fields := walshPhysicalRouteDescriptorWords M (2^M) sr tr powers leftTable rightTable i.val j.val lookupCtx
    let args := ([(route : ℤ),(arena : ℤ),(side : ℤ),(blocks : ℤ),(block : ℤ),(bands : ℤ),
      (stride : ℤ),((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ),(0 : ℤ),(0 : ℤ),(lookupCtx : ℤ),
      (width : ℤ),(gamma : ℤ),(xi : ℤ),(normalPtr : ℤ),(oppositePtr : ℤ),(M : ℤ),
      (k : ℤ),((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),walshLocatorBitWord right,(routeCtx : ℤ),(shiftTableL : ℤ),
      (shiftTableR : ℤ),(powers : ℤ),(leftBase : ℤ),(rightBase : ℤ),(i.val : ℤ),(j.val : ℤ),
      (rank : ℤ),(width : ℤ),((2^k : ℕ) : ℤ),(routeFr : ℤ),(decodePowers : ℤ),(bits : ℤ)] : List ℤ)
    (∀ z ∈ fields, |z| ≤ lim.word) →
    Exec lim P d (walshRankedPhysicalLookupBody pRoute pSource) ⟨frame args,μ⟩ out t →
    (∀ mem after work known, (∀ z, keep z → mem z = μ z) → r ⊆ known →
      Seg mem routeCtx fields → OracleWalshInitializedRange known routeCtx 10 →
      Seg mem lookupCtx [base,width,((mask*4^k+normal*2^k : ℕ) : ℤ)] →
      OracleWalshInitializedRange known lookupCtx 3 →
      Exec lim P (d+4) (walshBandLocatorPairRanksBody pRank pCtx)
        ⟨frame [gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
          ((2^M : ℕ) : ℤ),walshLocatorBitWord right,routeCtx],mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+4) (walshBandLocatorPairRanksBody pRank pCtx)
        ⟨frame [gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
          ((2^M : ℕ) : ℤ),walshLocatorBitWord right,routeCtx],mem⟩ after work known final) →
    ∃ final, OracleNativeInitializedExec lim P d (walshRankedPhysicalLookupBody pRoute pSource)
      ⟨frame args,μ⟩ out t r final := by
  intro sr tr leftTable rightTable fields args hFieldFit hRun hQuery
  have hFree := hWidth.free
  let stable (mem : ℕ → ℤ) := ∀ z, keep z → mem z = μ z
  let routeWords (mem : ℕ → ℤ) := Seg mem route [band,mask,normal]
  let decoded (mem : ℕ → ℤ) := routeWords mem ∧ stable mem ∧
    ∀ z < routeFr, Outside route 4 z → mem z = μ z
  let allocated (mem : ℕ → ℤ) := routeWords mem ∧ stable mem ∧ Seg mem routeCtx fields
  let prepared (mem : ℕ → ℤ) := stable mem ∧ Seg mem routeCtx fields ∧
    Seg mem lookupCtx [base,width,((mask*4^k+normal*2^k : ℕ) : ℤ)]
  refine oracleLightWalshRankedSourceRoute_fromStageSpecs_initialized decoded allocated prepared
    hRoute hDiv hm hq hSource hRelay hDescriptor hWrite hPrepared hPrepare hLookup hDecodeLive
    (hShiftLLive i.val (by positivity) (by exact_mod_cast i.isLt))
    (hShiftRLive j.val (by positivity) (by exact_mod_cast j.isLt)) ?_ ?_ ?_ hRun ?_
  · have hSpec := selectorBandRoute_meets (d := d+1) (entry := pRoute) hRoute hDiv hm hq
      (by omega) hWidth hLabels hRank hBits hMaxW hMaxL hDecodePow hDecodeRegion hRouteFit hDecodeSep
    refine ⟨_,hSpec.mono le_rfl ?_⟩
    intro _ mem hPost
    refine ⟨?_,fun z hz => hPost.2.2.2.2 z (hKeepDecode z hz).1 (hKeepDecode z hz).2,
      hPost.2.2.2.2⟩
    intro q hq'
    have ht : q < 3 := hq'
    interval_cases q
    · simpa [hBand] using hPost.1
    · simpa [hMask] using hPost.2.1
    · simpa [hNormal] using hPost.2.2.1
  · intro mem hMem
    have hBefore (z : ℕ) (hz : z < route) : mem z = μ z :=
      hMem.2.2 z (by omega) (Or.inl hz)
    have hL (a : Fin shiftsL.length) : mem (shiftTableL+a.val) =
        ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ) :=
      (hBefore _ (by have := a.isLt; omega)).trans (hShiftL a)
    have hR (b : Fin shiftsR.length) : mem (shiftTableR+b.val) =
        ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ) :=
      (hBefore _ (by have := b.isLt; omega)).trans (hShiftR b)
    have hSpec := walshPhysicalRouteDescriptorFromShifts_meets (d := d+3) shiftsL shiftsR i j
      hDescriptor hWrite (by omega) hRouteCtxFit hWidth.space hShiftLRegion hShiftRRegion hL hR hFieldFit
    have hMaskMem : mem (route+1) = (mask : ℤ) := hMem.1 1 (by change 1 < 3; decide)
    have hLeftArg : (leftBase : ℤ)+(1-walshLocatorBitWord right)*(mem (route+1)*(2^M : ℕ)) =
        (leftTable : ℤ) := by
      cases right <;> simp [leftTable,walshLocatorBitWord,hMaskMem,Nat.cast_add,Nat.cast_mul]
    have hRightArg : (rightBase : ℤ)+walshLocatorBitWord right*(mem (route+1)*(2^M : ℕ)) =
        (rightTable : ℤ) := by
      cases right <;> simp [rightTable,walshLocatorBitWord,hMaskMem,Nat.cast_add,Nat.cast_mul]
    refine ⟨walshPhysicalRouteDescriptorFromShiftsTime,?_⟩
    change Meets lim P pDescriptor (d+3)
      [routeCtx,M,((2^M : ℕ) : ℤ),shiftTableL,shiftTableR,powers,
        (leftBase : ℤ)+(1-walshLocatorBitWord right)*(mem ((route : ℤ)+1).toNat*(2^M : ℕ)),
        (rightBase : ℤ)+walshLocatorBitWord right*(mem ((route : ℤ)+1).toNat*(2^M : ℕ)),
        i.val,j.val,lookupCtx] mem _ _
    rw [show ((route : ℤ)+1).toNat = route+1 by omega,hLeftArg,hRightArg]
    refine hSpec.mono le_rfl ?_
    intro _ after hPost
    refine ⟨?_,fun z hz => (hPost.2.2 z (hKeepAlloc z hz)).trans (hMem.2.1 z hz),
      fun off hoff => hPost.1 ⟨off,hoff⟩⟩
    intro off hoff
    have ho : off < 3 := hoff
    rw [hPost.2.2 (route+off) (by unfold Outside Apart at *; omega)]
    exact hMem.1 off hoff
  · intro mem hMem
    have hBand' : mem route = (band : ℤ) := hMem.1 0 (by change 0 < 3; decide)
    have hMask' : mem (route+1) = (mask : ℤ) := hMem.1 1 (by change 1 < 3; decide)
    have hNorm' : mem (route+2) = (normal : ℤ) := hMem.1 2 (by change 2 < 3; decide)
    have hSpec := walshPhysicalLookupPrepare_meets (d := d+4) (entry := pPrepare) hPrepare
      (by omega) hLookupCtxFit hWidth.space hBand' hMask' hNorm' hArgFit hGroupFit hBlocksFit
      (by rw [← hBase]; exact hBaseFit) hSliceFit
    refine ⟨_,hSpec.mono le_rfl ?_⟩
    intro _ after hPost
    refine ⟨fun z hz => (hPost.2.2.2.2 z (hKeepLookup z hz)).trans (hMem.2.1 z hz),?_,?_⟩
    · intro off hoff
      have hOff : off < 10 := hoff
      rw [hPost.2.2.2.2 (routeCtx+off) (by unfold Outside Apart at *; omega)]
      exact hMem.2.2 off hoff
    · intro off hoff
      have hOff : off < 3 := hoff
      interval_cases off
      · simpa [hBase] using hPost.2.1
      · simpa using hPost.2.2.1
      · simpa using hPost.2.2.2.1
  · intro mem after work known hMem hKeep hRouteCtx hLookupCtx hExec
    exact hQuery mem after work known hMem.1 hKeep hMem.2.1 hRouteCtx hMem.2.2 hLookupCtx hExec


/-- Transfer the query's selector words, locator matrices and XOR powers
along the same read-only frame that the descriptor chain preserves. -/
theorem oracleLightPhysicalQueryInputs_of_frame
    {M k normalPtr oppositePtr gamma xi powers : ℕ}
    {μ mem : ℕ → ℤ} {keep : ℕ → Prop}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (hStable : ∀ z, keep z → mem z = μ z)
    (hNormalKeep : ∀ j < M+k, keep (normalPtr+j))
    (hOppositeKeep : ∀ j < M+k, keep (oppositePtr+j))
    (hGammaKeep : ∀ j < M*(M+k), keep (gamma+j))
    (hXiKeep : ∀ j < k*(M+k), keep (xi+j))
    (hPowerKeep : ∀ j < M, keep (powers+j))
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hPowers : ∀ j < M, μ (powers+j) = ((2^j : ℕ) : ℤ)) :
    (∀ j : Fin (M+k), mem (normalPtr+j.val) = ((normal j).val : ℤ)) ∧
    (∀ j : Fin (M+k), mem (oppositePtr+j.val) = ((opposite j).val : ℤ)) ∧
    (∀ (i : Fin M) (j : Fin (M+k)), mem (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ)) ∧
    (∀ (i : Fin k) (j : Fin (M+k)), mem (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ)) ∧
    (∀ j < M, mem (powers+j) = ((2^j : ℕ) : ℤ)) := by
  have hIndex {rows cols : ℕ} (i : Fin rows) (j : Fin cols) : i.val*cols+j.val < rows*cols := by
    have hNext := Nat.mul_le_mul_right cols (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hNext
    have := j.isLt
    omega
  refine ⟨fun j => (hStable _ (hNormalKeep _ j.isLt)).trans (hN j),
    fun j => (hStable _ (hOppositeKeep _ j.isLt)).trans (hO j),?_,?_,
    fun j h => (hStable _ (hPowerKeep j h)).trans (hPowers j h)⟩
  · intro i j
    exact (hStable _ (by simpa [Nat.add_assoc] using hGammaKeep _ (hIndex i j))).trans (hΓ i j)
  · intro i j
    exact (hStable _ (by simpa [Nat.add_assoc] using hXiKeep _ (hIndex i j))).trans (hΞ i j)

/-- Execute the actual final physical query using the caller frame and the two
initialized descriptors produced by the ranked lookup prefix. -/
theorem oracleLightWalshPhysicalQuery_fromPreservedFrame_initialized
    {lim : Limits} {P : Program}
    {d t pRank pRow pCtx pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx bandBase i j : ℕ}
    {μ mem : ℕ → ℤ} {out : State} {r known : Set ℤ} {keep : ℕ → Prop}
    (right : Bool) (good : Finset (WalshBandBlock M k))
    (Q : ↥good) (slice : Fin k → Bool)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (s u : Fin M → ZMod 2)
    (hr : P[pRank]? = some (walshLocatorRankBody pRow))
    (hrow : P[pRow]? = some walshLocatorParityRowBody)
    (hc : P[pCtx]? = some (walshPhysicalRouteContextBody pRoute))
    (hRoute : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hl : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+1 < lim.depth)
    (hStable : ∀ z, keep z → mem z = μ z)
    (hKeep : r ⊆ known)
    (hNormalKeep : ∀ j < M+k, keep (normalPtr+j))
    (hOppositeKeep : ∀ j < M+k, keep (oppositePtr+j))
    (hGammaKeep : ∀ j < M*(M+k), keep (gamma+j))
    (hXiKeep : ∀ j < k*(M+k), keep (xi+j))
    (hPowerKeep : ∀ j < M, keep (powers+j))
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hNormalFit : normalPtr+(M+k) ≤ lim.space) (hOppositeFit : oppositePtr+(M+k) ≤ lim.space)
    (hGammaFit : gamma+M*(M+k) ≤ lim.space) (hXiFit : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInner : ((2^M : ℕ) : ℤ) ≤ lim.word) (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowerVals : ∀ n < M, μ (powers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : powers+M ≤ lim.space)
    (hPowers : OracleWalshInitializedRange r powers M)
    (hLeft : OracleWalshInitializedRange r leftTable ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r rightTable ((2^M : ℕ) : ℤ))
    (hContext : OracleWalshInitializedRange known routeCtx 10)
    (hLookup : OracleWalshInitializedRange known lookupCtx 3)
    (hNormal : OracleWalshInitializedRange r normalPtr ((M+k : ℕ) : ℤ))
    (hOpposite : OracleWalshInitializedRange r oppositePtr ((M+k : ℕ) : ℤ))
    (hGamma : OracleWalshInitializedRange r gamma ((M*(M+k) : ℕ) : ℤ))
    (hXi : OracleWalshInitializedRange r xi ((k*(M+k) : ℕ) : ℤ)) :
    let sr := (walshWordIndex M (fun z => walshBitEquiv.symm (s z))).val
    let ur := (walshWordIndex M (fun z => walshBitEquiv.symm (u z))).val
    let args := ([gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),
      walshLocatorBitWord right,routeCtx] : List ℤ)
    Seg mem routeCtx (walshPhysicalRouteDescriptorWords M (2^M) sr ur powers leftTable rightTable i j lookupCtx) →
    Seg mem lookupCtx [bandBase,selectorPhysicalBandWidth good,
      (((selectorPhysicalGoodRank good Q).val*4^k+(walshWordIndex k slice).val*2^k : ℕ) : ℤ)] →
    OracleWalshInitializedRange r bandBase (((2^M*2^M)*selectorPhysicalBandWidth good : ℕ) : ℤ) →
    Exec lim P d (walshBandLocatorPairRanksBody pRank pCtx) ⟨frame args,mem⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshBandLocatorPairRanksBody pRank pCtx)
      ⟨frame args,mem⟩ out t known final := by
  intro sr ur args hFields hLookupWords hBand hRun
  obtain ⟨hN',hO',hΓ',hΞ',hPowers'⟩ :=
    oracleLightPhysicalQueryInputs_of_frame Γ Ξ normal opposite hStable hNormalKeep
      hOppositeKeep hGammaKeep hXiKeep hPowerKeep hN hO hΓ hΞ hPowerVals
  apply oracleLightWalshRawPhysicalBandLookup_fromCells_initialized right good Q slice Γ Ξ normal
    opposite s u hr hrow hc hRoute hx hg hl hDepth hN' hO' hΓ' hΞ' hNormalFit hOppositeFit
    hGammaFit hXiFit hSpace hFour hInner hOuter hPowers' hPowerFit (hPowers.mono hKeep)
    (hLeft.mono hKeep) (hRight.mono hKeep) hContext hLookup (hNormal.mono hKeep)
    (hOpposite.mono hKeep) (hGamma.mono hKeep) (hXi.mono hKeep) hFields
  · simpa using hLookupWords 0 (by change 0 < 3; decide)
  · simpa using hLookupWords 1 (by change 1 < 3; decide)
  · simpa using hLookupWords 2 (by change 2 < 3; decide)
  · intro middle
    exact hKeep (oracleLightPhysicalBandCell_of_region hBand Q slice _ middle)
  · exact hRun

theorem oracleLightWalshPhysicalQuery_fromPreservedFrameOf_initialized
    {lim : Limits} {P : Program}
    {d t pRank pRow pCtx pRoute pXor pGate pSink M k gamma xi normalPtr oppositePtr
      routeCtx powers leftTable rightTable lookupCtx bandBase i j : ℕ}
    {μ mem : ℕ → ℤ} {out : State} {r known : Set ℤ} {keep : ℕ → Prop}
    (right : Bool) (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card)
    (Q : ↥good) (slice : Fin k → Bool)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (s u : Fin M → ZMod 2)
    (hr : P[pRank]? = some (walshLocatorRankBody pRow))
    (hrow : P[pRow]? = some walshLocatorParityRowBody)
    (hc : P[pCtx]? = some (walshPhysicalRouteContextBody pRoute))
    (hRoute : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hl : P[pSink]? = some walshPhysicalBandLookupBody)
    (hDepth : d+1 < lim.depth)
    (hStable : ∀ z, keep z → mem z = μ z)
    (hKeep : r ⊆ known)
    (hNormalKeep : ∀ j < M+k, keep (normalPtr+j))
    (hOppositeKeep : ∀ j < M+k, keep (oppositePtr+j))
    (hGammaKeep : ∀ j < M*(M+k), keep (gamma+j))
    (hXiKeep : ∀ j < k*(M+k), keep (xi+j))
    (hPowerKeep : ∀ j < M, keep (powers+j))
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hNormalFit : normalPtr+(M+k) ≤ lim.space) (hOppositeFit : oppositePtr+(M+k) ≤ lim.space)
    (hGammaFit : gamma+M*(M+k) ≤ lim.space) (hXiFit : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInner : ((2^M : ℕ) : ℤ) ≤ lim.word) (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowerVals : ∀ n < M, μ (powers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : powers+M ≤ lim.space)
    (hPowers : OracleWalshInitializedRange r powers M)
    (hLeft : OracleWalshInitializedRange r leftTable ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r rightTable ((2^M : ℕ) : ℤ))
    (hContext : OracleWalshInitializedRange known routeCtx 10)
    (hLookup : OracleWalshInitializedRange known lookupCtx 3)
    (hNormal : OracleWalshInitializedRange r normalPtr ((M+k : ℕ) : ℤ))
    (hOpposite : OracleWalshInitializedRange r oppositePtr ((M+k : ℕ) : ℤ))
    (hGamma : OracleWalshInitializedRange r gamma ((M*(M+k) : ℕ) : ℤ))
    (hXi : OracleWalshInitializedRange r xi ((k*(M+k) : ℕ) : ℤ)) :
    let sr := (walshWordIndex M (fun z => walshBitEquiv.symm (s z))).val
    let ur := (walshWordIndex M (fun z => walshBitEquiv.symm (u z))).val
    let args := ([gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),
      walshLocatorBitWord right,routeCtx] : List ℤ)
    Seg mem routeCtx (walshPhysicalRouteDescriptorWords M (2^M) sr ur powers leftTable rightTable i j lookupCtx) →
    Seg mem lookupCtx [bandBase,selectorPhysicalBandWidth good,
      (((order Q).val*4^k+(walshWordIndex k slice).val*2^k : ℕ) : ℤ)] →
    OracleWalshInitializedRange r bandBase (((2^M*2^M)*selectorPhysicalBandWidth good : ℕ) : ℤ) →
    Exec lim P d (walshBandLocatorPairRanksBody pRank pCtx) ⟨frame args,mem⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshBandLocatorPairRanksBody pRank pCtx)
      ⟨frame args,mem⟩ out t known final := by
  intro sr ur args hFields hLookupWords hBand hRun
  obtain ⟨hN',hO',hΓ',hΞ',hPowers'⟩ :=
    oracleLightPhysicalQueryInputs_of_frame Γ Ξ normal opposite hStable hNormalKeep
      hOppositeKeep hGammaKeep hXiKeep hPowerKeep hN hO hΓ hΞ hPowerVals
  apply oracleLightWalshRawPhysicalBandLookup_fromCellsOf_initialized right good order Q slice Γ Ξ normal
    opposite s u hr hrow hc hRoute hx hg hl hDepth hN' hO' hΓ' hΞ' hNormalFit hOppositeFit
    hGammaFit hXiFit hSpace hFour hInner hOuter hPowers' hPowerFit (hPowers.mono hKeep)
    (hLeft.mono hKeep) (hRight.mono hKeep) hContext hLookup (hNormal.mono hKeep)
    (hOpposite.mono hKeep) (hGamma.mono hKeep) (hXi.mono hKeep) hFields
  · simpa using hLookupWords 0 (by change 0 < 3; decide)
  · simpa using hLookupWords 1 (by change 1 < 3; decide)
  · simpa using hLookupWords 2 (by change 2 < 3; decide)
  · intro middle
    exact hKeep (oracleLightPhysicalBandCellOf_of_region hBand order Q slice _ middle)
  · exact hRun

set_option maxHeartbeats 1800000 in
/-- The concrete ranked physical lookup has initialized reads through
the final selected band cell. -/
theorem oracleLightWalshRankedPhysicalLookup_concreteQuery_initialized
    {lim : Limits} {P : Program}
    {d t pRoute pRelay pDivmod pMod pQuot pDescriptor pPrepared pWrite pPrepare pLookup pRank pCtx
      pRow pRouteCtx pXor pGate pSink M k route arena side blocks block bands band stride lookupCtx routeCtx shiftTableL shiftTableR
      powers leftTable rightTable routeFr decodePowers bits V rank width mask normal gamma xi
      normalPtr oppositePtr base : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (right : Bool)
    (good : Finset (WalshBandBlock M k)) (Q : ↥good) (slice : Fin k → Bool)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normalWords : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (keep : ℕ → Prop)
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookup : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pCtx))
    (hDepth : d+2 < lim.depth)
    (hr : P[pRank]? = some (walshLocatorRankBody pRow))
    (hrow : P[pRow]? = some walshLocatorParityRowBody)
    (hc : P[pCtx]? = some (walshPhysicalRouteContextBody pRouteCtx))
    (hRouteCtx : P[pRouteCtx]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hl : P[pSink]? = some walshPhysicalBandLookupBody)
    (hQueryDepth : d+4 < lim.depth)
    (hNormalKeep : ∀ j < M+k, keep (normalPtr+j))
    (hOppositeKeep : ∀ j < M+k, keep (oppositePtr+j))
    (hGammaKeep : ∀ j < M*(M+k), keep (gamma+j))
    (hXiKeep : ∀ j < k*(M+k), keep (xi+j))
    (hPowerKeep : ∀ j < M, keep (powers+j))
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normalWords j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hNormalFit : normalPtr+(M+k) ≤ lim.space) (hOppositeFit : oppositePtr+(M+k) ≤ lim.space)
    (hGammaFit : gamma+M*(M+k) ≤ lim.space) (hXiFit : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInner : ((2^M : ℕ) : ℤ) ≤ lim.word) (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowerVals : ∀ n < M, μ (powers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : powers+M ≤ lim.space)
    (hPowers : OracleWalshInitializedRange r powers M)
    (hLeft : OracleWalshInitializedRange r leftTable ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r rightTable ((2^M : ℕ) : ℤ))
    (hNormalLive : OracleWalshInitializedRange r normalPtr ((M+k : ℕ) : ℤ))
    (hOpposite : OracleWalshInitializedRange r oppositePtr ((M+k : ℕ) : ℤ))
    (hGamma : OracleWalshInitializedRange r gamma ((M*(M+k) : ℕ) : ℤ))
    (hXi : OracleWalshInitializedRange r xi ((k*(M+k) : ℕ) : ℤ))
    (hBandLive : OracleWalshInitializedRange r base (((2^M*2^M)*selectorPhysicalBandWidth good : ℕ) : ℤ))
    (hExactWidth : width = selectorPhysicalBandWidth good)
    (hExactMask : mask = (selectorPhysicalGoodRank good Q).val)
    (hExactNormal : normal = (walshWordIndex k slice).val)
    (hWidth : Emod.Pre lim width V routeFr) (hLabels : Emod.Pre lim (2^k) V routeFr)
    (hRank : rank ≤ V) (hBits : rank < 2^bits)
    (hMaxW : (width : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr)
    (hRouteFit : route+4 ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hBand : rank/width = band) (hMask : rank%width/2^k/2^k = mask) (hNormal : rank%width/2^k%2^k = normal)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hShiftLBefore : shiftTableL+shiftsL.length ≤ route)
    (hShiftRBefore : shiftTableR+shiftsR.length ≤ route)
    (hRouteCtxFit : routeCtx+10 ≤ lim.space) (hLookupCtxFit : lookupCtx+3 ≤ lim.space)
    (hRouteAllocApart : Apart route 3 routeCtx 10) (hAllocLookupApart : Apart routeCtx 10 lookupCtx 3)
    (hKeepDecode : ∀ z, keep z → z < routeFr ∧ Outside route 4 z)
    (hKeepAlloc : ∀ z, keep z → Outside routeCtx 10 z)
    (hKeepLookup : ∀ z, keep z → Outside lookupCtx 3 z)
    (hBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgFit : ∀ z ∈ ([arena,side,blocks,block,bands,band,stride,mask,normal,4^k,2^k,width] : List ℕ),
      (z : ℤ) ≤ lim.word)
    (hGroupFit : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocksFit : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hBaseFit : (base : ℤ) ≤ lim.word)
    (hSliceFit : ((mask*4^k+normal*2^k : ℕ) : ℤ) ≤ lim.word)
    (hDecodeLive : OracleWalshInitializedRange r decodePowers bits)
    (hShiftLLive : OracleWalshInitializedRange r shiftTableL shiftsL.length)
    (hShiftRLive : OracleWalshInitializedRange r shiftTableR shiftsR.length) :
    let sr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val
    let tr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val
    let fields := walshPhysicalRouteDescriptorWords M (2^M) sr tr powers leftTable rightTable i.val j.val lookupCtx
    let args := ([(route : ℤ),(arena : ℤ),(side : ℤ),(blocks : ℤ),(block : ℤ),(bands : ℤ),
      (stride : ℤ),((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ),(0 : ℤ),(0 : ℤ),(lookupCtx : ℤ),
      (width : ℤ),(gamma : ℤ),(xi : ℤ),(normalPtr : ℤ),(oppositePtr : ℤ),(M : ℤ),
      (k : ℤ),((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),walshLocatorBitWord right,(routeCtx : ℤ),(shiftTableL : ℤ),
      (shiftTableR : ℤ),(powers : ℤ),(leftTable : ℤ),(rightTable : ℤ),(i.val : ℤ),(j.val : ℤ),
      (rank : ℤ),(width : ℤ),((2^k : ℕ) : ℤ),(routeFr : ℤ),(decodePowers : ℤ),(bits : ℤ)] : List ℤ)
    (∀ z ∈ fields, |z| ≤ lim.word) →
    Exec lim P d (walshRankedPhysicalLookupBody pRoute pRelay) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshRankedPhysicalLookupBody pRoute pRelay)
      ⟨frame args,μ⟩ out t r final := by
  intro sr tr fields args hFieldFit hRun
  refine oracleLightWalshRankedPhysicalLookup_concreteFrame_initialized right shiftsL shiftsR i j keep
    hRoute hDiv hm hq hRelay hDescriptor hWrite hPrepared hPrepare hLookup hDepth
    hWidth hLabels hRank hBits hMaxW hMaxL hDecodePow hDecodeRegion hRouteFit hDecodeSep
    hBand hMask hNormal hShiftLRegion hShiftRRegion hShiftL hShiftR hShiftLBefore hShiftRBefore
    hRouteCtxFit hLookupCtxFit hRouteAllocApart hAllocLookupApart hKeepDecode hKeepAlloc hKeepLookup
    hBase hArgFit hGroupFit hBlocksFit hBaseFit hSliceFit hDecodeLive hShiftLLive hShiftRLive
    hFieldFit hRun ?_
  intro mem after work known hStable hKeep hFields hRouteLive hLookupWords hLookupLive hQuery
  exact oracleLightWalshPhysicalQuery_fromPreservedFrame_initialized right good Q slice Γ Ξ
    normalWords opposite (shiftsL.get i) (shiftsR.get j) hr hrow hc hRouteCtx hx hg hl
    (by omega) hStable hKeep hNormalKeep hOppositeKeep hGammaKeep hXiKeep hPowerKeep
    hN hO hΓ hΞ hNormalFit hOppositeFit hGammaFit hXiFit hSpace hFour hInner hOuter hPowerVals
    hPowerFit hPowers hLeft hRight hRouteLive hLookupLive hNormalLive hOpposite hGamma hXi hFields
    (by simpa only [hExactWidth,hExactMask,hExactNormal] using hLookupWords) hBandLive hQuery

set_option maxHeartbeats 1800000 in
/-- The concrete ranked physical lookup has initialized reads through
the final selected band cell. -/
theorem oracleLightWalshRankedSourceRoute_concreteQuery_initialized
    {lim : Limits} {P : Program}
    {d t pRoute pSource pRelay pDivmod pMod pQuot pDescriptor pPrepared pWrite pPrepare pLookup pRank pCtx
      pRow pRouteCtx pXor pGate pSink M k route arena side blocks block bands band stride lookupCtx routeCtx shiftTableL shiftTableR
      powers leftBase rightBase routeFr decodePowers bits V rank width mask normal gamma xi
      normalPtr oppositePtr base : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (right : Bool)
    (good : Finset (WalshBandBlock M k)) (Q : ↥good) (slice : Fin k → Bool)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normalWords : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (keep : ℕ → Prop)
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hSource : P[pSource]? = some (walshSourceRouteRelayBody pRelay))
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookup : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pCtx))
    (hDepth : d+4 < lim.depth)
    (hr : P[pRank]? = some (walshLocatorRankBody pRow))
    (hrow : P[pRow]? = some walshLocatorParityRowBody)
    (hc : P[pCtx]? = some (walshPhysicalRouteContextBody pRouteCtx))
    (hRouteCtx : P[pRouteCtx]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hl : P[pSink]? = some walshPhysicalBandLookupBody)
    (hQueryDepth : d+5 < lim.depth)
    (hNormalKeep : ∀ j < M+k, keep (normalPtr+j))
    (hOppositeKeep : ∀ j < M+k, keep (oppositePtr+j))
    (hGammaKeep : ∀ j < M*(M+k), keep (gamma+j))
    (hXiKeep : ∀ j < k*(M+k), keep (xi+j))
    (hPowerKeep : ∀ j < M, keep (powers+j))
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normalWords j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hNormalFit : normalPtr+(M+k) ≤ lim.space) (hOppositeFit : oppositePtr+(M+k) ≤ lim.space)
    (hGammaFit : gamma+M*(M+k) ≤ lim.space) (hXiFit : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInner : ((2^M : ℕ) : ℤ) ≤ lim.word) (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowerVals : ∀ n < M, μ (powers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : powers+M ≤ lim.space)
    (hPowers : OracleWalshInitializedRange r powers M)
    (hLeft : OracleWalshInitializedRange r
      ((if right then leftBase else leftBase+mask*2^M : ℕ) : ℤ) ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r
      ((if right then rightBase+mask*2^M else rightBase : ℕ) : ℤ) ((2^M : ℕ) : ℤ))
    (hNormalLive : OracleWalshInitializedRange r normalPtr ((M+k : ℕ) : ℤ))
    (hOpposite : OracleWalshInitializedRange r oppositePtr ((M+k : ℕ) : ℤ))
    (hGamma : OracleWalshInitializedRange r gamma ((M*(M+k) : ℕ) : ℤ))
    (hXi : OracleWalshInitializedRange r xi ((k*(M+k) : ℕ) : ℤ))
    (hBandLive : OracleWalshInitializedRange r base (((2^M*2^M)*selectorPhysicalBandWidth good : ℕ) : ℤ))
    (hExactWidth : width = selectorPhysicalBandWidth good)
    (hExactMask : mask = (selectorPhysicalGoodRank good Q).val)
    (hExactNormal : normal = (walshWordIndex k slice).val)
    (hWidth : Emod.Pre lim width V routeFr) (hLabels : Emod.Pre lim (2^k) V routeFr)
    (hRank : rank ≤ V) (hBits : rank < 2^bits)
    (hMaxW : (width : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr)
    (hRouteFit : route+4 ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hBand : rank/width = band) (hMask : rank%width/2^k/2^k = mask) (hNormal : rank%width/2^k%2^k = normal)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hShiftLBefore : shiftTableL+shiftsL.length ≤ route)
    (hShiftRBefore : shiftTableR+shiftsR.length ≤ route)
    (hRouteCtxFit : routeCtx+10 ≤ lim.space) (hLookupCtxFit : lookupCtx+3 ≤ lim.space)
    (hRouteAllocApart : Apart route 3 routeCtx 10) (hAllocLookupApart : Apart routeCtx 10 lookupCtx 3)
    (hKeepDecode : ∀ z, keep z → z < routeFr ∧ Outside route 4 z)
    (hKeepAlloc : ∀ z, keep z → Outside routeCtx 10 z)
    (hKeepLookup : ∀ z, keep z → Outside lookupCtx 3 z)
    (hBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgFit : ∀ z ∈ ([arena,side,blocks,block,bands,band,stride,mask,normal,4^k,2^k,width] : List ℕ),
      (z : ℤ) ≤ lim.word)
    (hGroupFit : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocksFit : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hBaseFit : (base : ℤ) ≤ lim.word)
    (hSliceFit : ((mask*4^k+normal*2^k : ℕ) : ℤ) ≤ lim.word)
    (hDecodeLive : OracleWalshInitializedRange r decodePowers bits)
    (hShiftLLive : OracleWalshInitializedRange r shiftTableL shiftsL.length)
    (hShiftRLive : OracleWalshInitializedRange r shiftTableR shiftsR.length) :
    let sr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val
    let tr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val
    let leftTable := if right then leftBase else leftBase+mask*2^M
    let rightTable := if right then rightBase+mask*2^M else rightBase
    let fields := walshPhysicalRouteDescriptorWords M (2^M) sr tr powers leftTable rightTable i.val j.val lookupCtx
    let args := ([(route : ℤ),(arena : ℤ),(side : ℤ),(blocks : ℤ),(block : ℤ),(bands : ℤ),
      (stride : ℤ),((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ),(0 : ℤ),(0 : ℤ),(lookupCtx : ℤ),
      (width : ℤ),(gamma : ℤ),(xi : ℤ),(normalPtr : ℤ),(oppositePtr : ℤ),(M : ℤ),
      (k : ℤ),((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),walshLocatorBitWord right,(routeCtx : ℤ),(shiftTableL : ℤ),
      (shiftTableR : ℤ),(powers : ℤ),(leftBase : ℤ),(rightBase : ℤ),(i.val : ℤ),(j.val : ℤ),
      (rank : ℤ),(width : ℤ),((2^k : ℕ) : ℤ),(routeFr : ℤ),(decodePowers : ℤ),(bits : ℤ)] : List ℤ)
    (∀ z ∈ fields, |z| ≤ lim.word) →
    Exec lim P d (walshRankedPhysicalLookupBody pRoute pSource) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshRankedPhysicalLookupBody pRoute pSource)
      ⟨frame args,μ⟩ out t r final := by
  intro sr tr leftTable rightTable fields args hFieldFit hRun
  refine oracleLightWalshRankedSourceRoute_concreteFrame_initialized right shiftsL shiftsR i j keep
    hRoute hDiv hm hq hSource hRelay hDescriptor hWrite hPrepared hPrepare hLookup hDepth
    hWidth hLabels hRank hBits hMaxW hMaxL hDecodePow hDecodeRegion hRouteFit hDecodeSep
    hBand hMask hNormal hShiftLRegion hShiftRRegion hShiftL hShiftR hShiftLBefore hShiftRBefore
    hRouteCtxFit hLookupCtxFit hRouteAllocApart hAllocLookupApart hKeepDecode hKeepAlloc hKeepLookup
    hBase hArgFit hGroupFit hBlocksFit hBaseFit hSliceFit hDecodeLive hShiftLLive hShiftRLive
    hFieldFit hRun ?_
  intro mem after work known hStable hKeep hFields hRouteLive hLookupWords hLookupLive hQuery
  exact oracleLightWalshPhysicalQuery_fromPreservedFrame_initialized right good Q slice Γ Ξ
    normalWords opposite (shiftsL.get i) (shiftsR.get j) hr hrow hc hRouteCtx hx hg hl
    (by omega) hStable hKeep hNormalKeep hOppositeKeep hGammaKeep hXiKeep hPowerKeep
    hN hO hΓ hΞ hNormalFit hOppositeFit hGammaFit hXiFit hSpace hFour hInner hOuter hPowerVals
    hPowerFit hPowers hLeft hRight hRouteLive hLookupLive hNormalLive hOpposite hGamma hXi hFields
    (by simpa only [hExactWidth,hExactMask,hExactNormal] using hLookupWords) hBandLive hQuery

set_option maxHeartbeats 1800000 in
theorem oracleLightWalshRankedPhysicalLookup_concreteQueryOf_initialized
    {lim : Limits} {P : Program}
    {d t pRoute pRelay pDivmod pMod pQuot pDescriptor pPrepared pWrite pPrepare pLookup pRank pCtx
      pRow pRouteCtx pXor pGate pSink M k route arena side blocks block bands band stride lookupCtx routeCtx shiftTableL shiftTableR
      powers leftTable rightTable routeFr decodePowers bits V rank width mask normal gamma xi
      normalPtr oppositePtr base : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (right : Bool)
    (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card) (Q : ↥good) (slice : Fin k → Bool)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normalWords : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (keep : ℕ → Prop)
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookup : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pCtx))
    (hDepth : d+2 < lim.depth)
    (hr : P[pRank]? = some (walshLocatorRankBody pRow))
    (hrow : P[pRow]? = some walshLocatorParityRowBody)
    (hc : P[pCtx]? = some (walshPhysicalRouteContextBody pRouteCtx))
    (hRouteCtx : P[pRouteCtx]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hl : P[pSink]? = some walshPhysicalBandLookupBody)
    (hQueryDepth : d+4 < lim.depth)
    (hNormalKeep : ∀ j < M+k, keep (normalPtr+j))
    (hOppositeKeep : ∀ j < M+k, keep (oppositePtr+j))
    (hGammaKeep : ∀ j < M*(M+k), keep (gamma+j))
    (hXiKeep : ∀ j < k*(M+k), keep (xi+j))
    (hPowerKeep : ∀ j < M, keep (powers+j))
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normalWords j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hNormalFit : normalPtr+(M+k) ≤ lim.space) (hOppositeFit : oppositePtr+(M+k) ≤ lim.space)
    (hGammaFit : gamma+M*(M+k) ≤ lim.space) (hXiFit : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInner : ((2^M : ℕ) : ℤ) ≤ lim.word) (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowerVals : ∀ n < M, μ (powers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : powers+M ≤ lim.space)
    (hPowers : OracleWalshInitializedRange r powers M)
    (hLeft : OracleWalshInitializedRange r leftTable ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r rightTable ((2^M : ℕ) : ℤ))
    (hNormalLive : OracleWalshInitializedRange r normalPtr ((M+k : ℕ) : ℤ))
    (hOpposite : OracleWalshInitializedRange r oppositePtr ((M+k : ℕ) : ℤ))
    (hGamma : OracleWalshInitializedRange r gamma ((M*(M+k) : ℕ) : ℤ))
    (hXi : OracleWalshInitializedRange r xi ((k*(M+k) : ℕ) : ℤ))
    (hBandLive : OracleWalshInitializedRange r base (((2^M*2^M)*selectorPhysicalBandWidth good : ℕ) : ℤ))
    (hExactWidth : width = selectorPhysicalBandWidth good)
    (hExactMask : mask = (order Q).val)
    (hExactNormal : normal = (walshWordIndex k slice).val)
    (hWidth : Emod.Pre lim width V routeFr) (hLabels : Emod.Pre lim (2^k) V routeFr)
    (hRank : rank ≤ V) (hBits : rank < 2^bits)
    (hMaxW : (width : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr)
    (hRouteFit : route+4 ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hBand : rank/width = band) (hMask : rank%width/2^k/2^k = mask) (hNormal : rank%width/2^k%2^k = normal)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hShiftLBefore : shiftTableL+shiftsL.length ≤ route)
    (hShiftRBefore : shiftTableR+shiftsR.length ≤ route)
    (hRouteCtxFit : routeCtx+10 ≤ lim.space) (hLookupCtxFit : lookupCtx+3 ≤ lim.space)
    (hRouteAllocApart : Apart route 3 routeCtx 10) (hAllocLookupApart : Apart routeCtx 10 lookupCtx 3)
    (hKeepDecode : ∀ z, keep z → z < routeFr ∧ Outside route 4 z)
    (hKeepAlloc : ∀ z, keep z → Outside routeCtx 10 z)
    (hKeepLookup : ∀ z, keep z → Outside lookupCtx 3 z)
    (hBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgFit : ∀ z ∈ ([arena,side,blocks,block,bands,band,stride,mask,normal,4^k,2^k,width] : List ℕ),
      (z : ℤ) ≤ lim.word)
    (hGroupFit : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocksFit : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hBaseFit : (base : ℤ) ≤ lim.word)
    (hSliceFit : ((mask*4^k+normal*2^k : ℕ) : ℤ) ≤ lim.word)
    (hDecodeLive : OracleWalshInitializedRange r decodePowers bits)
    (hShiftLLive : OracleWalshInitializedRange r shiftTableL shiftsL.length)
    (hShiftRLive : OracleWalshInitializedRange r shiftTableR shiftsR.length) :
    let sr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val
    let tr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val
    let fields := walshPhysicalRouteDescriptorWords M (2^M) sr tr powers leftTable rightTable i.val j.val lookupCtx
    let args := ([(route : ℤ),(arena : ℤ),(side : ℤ),(blocks : ℤ),(block : ℤ),(bands : ℤ),
      (stride : ℤ),((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ),(0 : ℤ),(0 : ℤ),(lookupCtx : ℤ),
      (width : ℤ),(gamma : ℤ),(xi : ℤ),(normalPtr : ℤ),(oppositePtr : ℤ),(M : ℤ),
      (k : ℤ),((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),walshLocatorBitWord right,(routeCtx : ℤ),(shiftTableL : ℤ),
      (shiftTableR : ℤ),(powers : ℤ),(leftTable : ℤ),(rightTable : ℤ),(i.val : ℤ),(j.val : ℤ),
      (rank : ℤ),(width : ℤ),((2^k : ℕ) : ℤ),(routeFr : ℤ),(decodePowers : ℤ),(bits : ℤ)] : List ℤ)
    (∀ z ∈ fields, |z| ≤ lim.word) →
    Exec lim P d (walshRankedPhysicalLookupBody pRoute pRelay) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshRankedPhysicalLookupBody pRoute pRelay)
      ⟨frame args,μ⟩ out t r final := by
  intro sr tr fields args hFieldFit hRun
  refine oracleLightWalshRankedPhysicalLookup_concreteFrame_initialized right shiftsL shiftsR i j keep
    hRoute hDiv hm hq hRelay hDescriptor hWrite hPrepared hPrepare hLookup hDepth
    hWidth hLabels hRank hBits hMaxW hMaxL hDecodePow hDecodeRegion hRouteFit hDecodeSep
    hBand hMask hNormal hShiftLRegion hShiftRRegion hShiftL hShiftR hShiftLBefore hShiftRBefore
    hRouteCtxFit hLookupCtxFit hRouteAllocApart hAllocLookupApart hKeepDecode hKeepAlloc hKeepLookup
    hBase hArgFit hGroupFit hBlocksFit hBaseFit hSliceFit hDecodeLive hShiftLLive hShiftRLive
    hFieldFit hRun ?_
  intro mem after work known hStable hKeep hFields hRouteLive hLookupWords hLookupLive hQuery
  exact oracleLightWalshPhysicalQuery_fromPreservedFrameOf_initialized right good order Q slice Γ Ξ
    normalWords opposite (shiftsL.get i) (shiftsR.get j) hr hrow hc hRouteCtx hx hg hl
    (by omega) hStable hKeep hNormalKeep hOppositeKeep hGammaKeep hXiKeep hPowerKeep
    hN hO hΓ hΞ hNormalFit hOppositeFit hGammaFit hXiFit hSpace hFour hInner hOuter hPowerVals
    hPowerFit hPowers hLeft hRight hRouteLive hLookupLive hNormalLive hOpposite hGamma hXi hFields
    (by simpa only [hExactWidth,hExactMask,hExactNormal] using hLookupWords) hBandLive hQuery

/-- Feed the concrete reader the exact packed rank and its unchanged input
memory, using the semantic and initialized proofs of the same pack call. -/
theorem oracleLightWalshLocatorPhysicalLookup_fromPackedSpec_initialized
    {lim : Limits} {P : Program} {d t pPack pRead pMask pNormal pFrequency pRoute pRelay pPackTime : ℕ}
    {a b : State} {r : Set ℤ}
    (hPack : P[pPack]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency))
    {packedRank : ℤ}
    (hRead : P[pRead]? = some (walshRankedPhysicalLookupBody pRoute pRelay))
    (h : Exec lim P d (walshLocatorPhysicalLookupBody pPack pRead) a b t)
    (hRank : ∀ after work,
      Exec lim P (d+1) (walshAcceptedPackedRankBody pMask pNormal pFrequency)
        ⟨frame ((List.range 10).map a.loc),a.mem⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1)
        (walshAcceptedPackedRankBody pMask pNormal pFrequency)
        ⟨frame ((List.range 10).map a.loc),a.mem⟩ after work r ready)
    (hPackSpec : Meets lim P pPack (d+1) ((List.range 10).map a.loc) a.mem pPackTime
      (fun ret mem => ret = packedRank ∧ mem = a.mem))
    (hContinue : ∀ after work ready, r ⊆ ready →
      let args := ((List.range 30).map fun i => a.loc (10+i)) ++
        [packedRank,a.loc 7,a.loc 9,a.loc 40,a.loc 41,a.loc 42]
      Exec lim P (d+1) (walshRankedPhysicalLookupBody pRoute pRelay)
        ⟨frame args,a.mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (walshRankedPhysicalLookupBody pRoute pRelay)
        ⟨frame args,a.mem⟩ after work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshLocatorPhysicalLookupBody pPack pRead) a b t r final := by
  refine oracleLightWalshLocatorPhysicalLookup_initialized hPack hRead h hRank ?_
  intro packed after tp work ready hPacked hKeep
  obtain ⟨body,hCode,packed',_,hExec,_,hPost⟩ := hPackSpec
  rw [hPack, Option.some.injEq] at hCode
  subst body
  have hEq := (oracleNativeExec_unique hPacked hExec).1
  subst packed'
  exact hPost.elim fun hRet hMem => by
    simpa only [hRet,hMem] using hContinue after work ready hKeep

/-- The locator's public argument layout passes precisely the ten words
of the pack call and the populated reader ABI. -/
theorem oracleLightWalshLocatorPhysicalLookup_concreteABI_initialized
    {lim : Limits} {P : Program}
    {d t pPack pRead pMask pNormal pFrequency pDecode pRelay fuel
      normalPtr oppositePtr M k maskCtx gamma xi band width route arena side blocks block
      bands stride lookupCtx routeCtx shiftTableL shiftTableR powers leftTable rightTable
      shiftL shiftR routeFr decodePowers bits : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {packedRank : ℤ}
    (right : Bool)
    (hPack : P[pPack]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency))
    (hRead : P[pRead]? = some (walshRankedPhysicalLookupBody pDecode pRelay)) :
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band width
      route arena side blocks block bands stride lookupCtx routeCtx shiftTableL shiftTableR
      powers leftTable rightTable shiftL shiftR routeFr decodePowers bits right
    let packArgs : List ℤ := [normalPtr,((M+k : ℕ) : ℤ),maskCtx,xi,oppositePtr,k,band,width,
      ((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ)]
    let readArgs : List ℤ := [↑route,↑arena,↑side,↑blocks,↑block,↑bands,↑stride,((4^k : ℕ) : ℤ),
      ((2^k : ℕ) : ℤ),0,0,↑lookupCtx,↑width,↑gamma,↑xi,↑normalPtr,↑oppositePtr,↑M,↑k,
      ((M+k : ℕ) : ℤ),((2^M : ℕ) : ℤ),walshLocatorBitWord right,↑routeCtx,↑shiftTableL,
      ↑shiftTableR,↑powers,↑leftTable,↑rightTable,↑shiftL,↑shiftR,packedRank,↑width,
      ((2^k : ℕ) : ℤ),↑routeFr,↑decodePowers,↑bits]
    Meets lim P pPack (d+1) packArgs μ fuel (fun ret mem => ret = packedRank ∧ mem = μ) →
    Exec lim P d (walshLocatorPhysicalLookupBody pPack pRead) ⟨frame args,μ⟩ out t →
    (∀ after work, Exec lim P (d+1) (walshAcceptedPackedRankBody pMask pNormal pFrequency)
      ⟨frame packArgs,μ⟩ after work → ∃ ready,
      OracleNativeInitializedExec lim P (d+1) (walshAcceptedPackedRankBody pMask pNormal pFrequency)
        ⟨frame packArgs,μ⟩ after work r ready) →
    (∀ after work ready, r ⊆ ready →
      Exec lim P (d+1) (walshRankedPhysicalLookupBody pDecode pRelay)
        ⟨frame readArgs,μ⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (walshRankedPhysicalLookupBody pDecode pRelay)
        ⟨frame readArgs,μ⟩ after work ready final) →
    ∃ final, OracleNativeInitializedExec lim P d (walshLocatorPhysicalLookupBody pPack pRead)
      ⟨frame args,μ⟩ out t r final := by
  intro args packArgs readArgs hSpec hRun hP hR
  exact oracleLightWalshLocatorPhysicalLookup_fromPackedSpec_initialized hPack hRead hRun hP hSpec hR

/-- The accepted-suffix rank decoded by the reader gives the band,
the compact mask rank, and the compact normal rank. -/
theorem oracleLightWalshAcceptedPhysicalRankOf_decode
    {M k : ℕ} (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card) (normal : Fin (M+k) → Fin 4)
    (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool) (band : ℕ) :
    let width := selectorPhysicalBandWidth good
    let suffix := walshAcceptedNormalSuffix good normal hc hg frequency
    let rank := band*width+(selectorPhysicalSuffixRankOf order suffix).val
    rank/width = band ∧
      rank%width/2^k/2^k = (order suffix.1).val ∧
      rank%width/2^k%2^k = (walshWordIndex k suffix.2.1).val := by
  intro width suffix rank
  have hSuffix := (selectorPhysicalSuffixRankOf order suffix).isLt
  have hWidth : 0 < width := Nat.zero_lt_of_lt hSuffix
  constructor
  · dsimp [rank]
    rw [Nat.mul_comm band width, Nat.mul_add_div hWidth, Nat.div_eq_of_lt hSuffix, Nat.add_zero]
  have hRem : rank%width = (selectorPhysicalSuffixRankOf order suffix).val := by
    dsimp [rank]
    rw [Nat.mul_comm band width, Nat.mul_add_mod, Nat.mod_eq_of_lt hSuffix]
  rw [hRem, selectorPhysicalSuffixRankOf_val]
  let a := (order suffix.1).val
  let b := (walshWordIndex k suffix.2.1).val
  let c := (walshWordIndex k frequency).val
  let L := 2^k
  have hL : 0 < L := by dsimp [L]; positivity
  have hb : b < L := (walshWordIndex k suffix.2.1).isLt
  have hcf : c < L := (walshWordIndex k frequency).isLt
  have hp : 4^k = L*L := by dsimp [L]; rw [← mul_pow]; norm_num
  change (a*4^k+b*L+c)/L/L = a ∧ (a*4^k+b*L+c)/L%L = b
  have hSplit : a*4^k+b*L+c = L*(a*L+b)+c := by rw [hp]; ring
  rw [hSplit, Nat.mul_add_div hL, Nat.div_eq_of_lt hcf, Nat.add_zero]
  constructor
  · rw [Nat.mul_comm a L, Nat.mul_add_div hL, Nat.div_eq_of_lt hb, Nat.add_zero]
  · rw [Nat.mul_comm a L, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

theorem oracleLightWalshAcceptedPhysicalRank_decode
    {M k : ℕ} (good : Finset (WalshBandBlock M k)) (normal : Fin (M+k) → Fin 4)
    (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (frequency : Fin k → Bool) (band : ℕ) :
    let width := selectorPhysicalBandWidth good
    let suffix := walshAcceptedNormalSuffix good normal hc hg frequency
    let rank := band*width+(selectorPhysicalSortedSuffixRank good suffix).val
    rank/width = band ∧
      rank%width/2^k/2^k = (selectorPhysicalGoodRank good suffix.1).val ∧
      rank%width/2^k%2^k = (walshWordIndex k suffix.2.1).val :=
  oracleLightWalshAcceptedPhysicalRankOf_decode good (selectorPhysicalGoodRank good)
    normal hc hg frequency band

set_option maxHeartbeats 2300000 in
set_option linter.unusedVariables false in
/-- Initialize the full accepted physical lookup by joining its pack
call to the rank decoder and actual coefficient query. -/
theorem oracleLightWalshLocatorPhysicalLookup_concreteQuery_initialized
    {lim : Limits} {P : Program}
    {d t pPack pRead pMask pNormal pFrequency maskCtx packFuel pRoute pRelay pDivmod pMod pQuot pDescriptor pPrepared pWrite pPrepare pLookup pRank pCtx
      pRow pRouteCtx pXor pGate pSink M k route arena side blocks block bands band stride lookupCtx routeCtx shiftTableL shiftTableR
      powers leftTable rightTable routeFr decodePowers bits V gamma xi
      normalPtr oppositePtr base : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (right : Bool)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normalWords : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (keep : ℕ → Prop)
    (hcPrivate : (alignedNormalPrivate normalWords).card = M)
    (hGood : (⟨alignedNormalPrivate normalWords,hcPrivate⟩ : WalshBandBlock M k) ∈ good)
    (hPack : P[pPack]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency))
    (hRead : P[pRead]? = some (walshRankedPhysicalLookupBody pRoute pRelay)) :
    let width := selectorPhysicalBandWidth good
    let suffix := walshAcceptedNormalSuffix good normalWords hcPrivate hGood (walshRawAddress Ξ opposite 1)
    let rank := band*width+(selectorPhysicalSortedSuffixRank good suffix).val
    let mask := (selectorPhysicalGoodRank good suffix.1).val
    let normal := (walshWordIndex k suffix.2.1).val
    ∀
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookup : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pCtx))
    (hDepth : d+3 < lim.depth)
    (hr : P[pRank]? = some (walshLocatorRankBody pRow))
    (hrow : P[pRow]? = some walshLocatorParityRowBody)
    (hc : P[pCtx]? = some (walshPhysicalRouteContextBody pRouteCtx))
    (hRouteCtx : P[pRouteCtx]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hl : P[pSink]? = some walshPhysicalBandLookupBody)
    (hQueryDepth : d+5 < lim.depth)
    (hNormalKeep : ∀ j < M+k, keep (normalPtr+j))
    (hOppositeKeep : ∀ j < M+k, keep (oppositePtr+j))
    (hGammaKeep : ∀ j < M*(M+k), keep (gamma+j))
    (hXiKeep : ∀ j < k*(M+k), keep (xi+j))
    (hPowerKeep : ∀ j < M, keep (powers+j))
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normalWords j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hNormalFit : normalPtr+(M+k) ≤ lim.space) (hOppositeFit : oppositePtr+(M+k) ≤ lim.space)
    (hGammaFit : gamma+M*(M+k) ≤ lim.space) (hXiFit : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInner : ((2^M : ℕ) : ℤ) ≤ lim.word) (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowerVals : ∀ n < M, μ (powers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : powers+M ≤ lim.space)
    (hPowers : OracleWalshInitializedRange r powers M)
    (hLeft : OracleWalshInitializedRange r leftTable ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r rightTable ((2^M : ℕ) : ℤ))
    (hNormalLive : OracleWalshInitializedRange r normalPtr ((M+k : ℕ) : ℤ))
    (hOpposite : OracleWalshInitializedRange r oppositePtr ((M+k : ℕ) : ℤ))
    (hGamma : OracleWalshInitializedRange r gamma ((M*(M+k) : ℕ) : ℤ))
    (hXi : OracleWalshInitializedRange r xi ((k*(M+k) : ℕ) : ℤ))
    (hBandLive : OracleWalshInitializedRange r base (((2^M*2^M)*selectorPhysicalBandWidth good : ℕ) : ℤ))
    (hWidth : Emod.Pre lim width V routeFr) (hLabels : Emod.Pre lim (2^k) V routeFr)
    (hRank : rank ≤ V) (hBits : rank < 2^bits)
    (hMaxW : (width : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr)
    (hRouteFit : route+4 ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hShiftLBefore : shiftTableL+shiftsL.length ≤ route)
    (hShiftRBefore : shiftTableR+shiftsR.length ≤ route)
    (hRouteCtxFit : routeCtx+10 ≤ lim.space) (hLookupCtxFit : lookupCtx+3 ≤ lim.space)
    (hRouteAllocApart : Apart route 3 routeCtx 10) (hAllocLookupApart : Apart routeCtx 10 lookupCtx 3)
    (hKeepDecode : ∀ z, keep z → z < routeFr ∧ Outside route 4 z)
    (hKeepAlloc : ∀ z, keep z → Outside routeCtx 10 z)
    (hKeepLookup : ∀ z, keep z → Outside lookupCtx 3 z)
    (hBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgFit : ∀ z ∈ ([arena,side,blocks,block,bands,band,stride,mask,normal,4^k,2^k,width] : List ℕ),
      (z : ℤ) ≤ lim.word)
    (hGroupFit : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocksFit : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hBaseFit : (base : ℤ) ≤ lim.word)
    (hSliceFit : ((mask*4^k+normal*2^k : ℕ) : ℤ) ≤ lim.word)
    (hDecodeLive : OracleWalshInitializedRange r decodePowers bits)
    (hShiftLLive : OracleWalshInitializedRange r shiftTableL shiftsL.length)
    (hShiftRLive : OracleWalshInitializedRange r shiftTableR shiftsR.length),
    let sr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val
    let tr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val
    let fields := walshPhysicalRouteDescriptorWords M (2^M) sr tr powers leftTable rightTable i.val j.val lookupCtx
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band width
      route arena side blocks block bands stride lookupCtx routeCtx shiftTableL shiftTableR
      powers leftTable rightTable i.val j.val routeFr decodePowers bits right
    let packArgs : List ℤ := [normalPtr,((M+k : ℕ) : ℤ),maskCtx,xi,oppositePtr,k,band,width,
      ((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ)]
    Meets lim P pPack (d+1) packArgs μ packFuel (fun ret mem => ret = (rank : ℤ) ∧ mem = μ) →
    (∀ after work, Exec lim P (d+1) (walshAcceptedPackedRankBody pMask pNormal pFrequency)
      ⟨frame packArgs,μ⟩ after work → ∃ ready,
      OracleNativeInitializedExec lim P (d+1) (walshAcceptedPackedRankBody pMask pNormal pFrequency)
        ⟨frame packArgs,μ⟩ after work r ready) →
    (∀ z ∈ fields, |z| ≤ lim.word) →
    Exec lim P d (walshLocatorPhysicalLookupBody pPack pRead) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshLocatorPhysicalLookupBody pPack pRead)
      ⟨frame args,μ⟩ out t r final := by
  intro width suffix rank mask normal hRoute hDiv hm hq hRelay hDescriptor hWrite hPrepared hPrepare hLookup hDepth
    hr hrow hContext hRouteCtx hx hg hl hQueryDepth
    hNormalKeep hOppositeKeep hGammaKeep hXiKeep hPowerKeep hN hO hΓ hΞ hNormalFit
    hOppositeFit hGammaFit hXiFit hSpace hFour hInner hOuter hPowerVals hPowerFit
    hPowers hLeft hRight hNormalLive hOpposite hGamma hXi hBandLive
    hWidth hLabels hRank hBits hMaxW hMaxL hDecodePow hDecodeRegion hRouteFit hDecodeSep
    hShiftLRegion hShiftRRegion hShiftL hShiftR hShiftLBefore hShiftRBefore hRouteCtxFit
    hLookupCtxFit hRouteAllocApart hAllocLookupApart hKeepDecode hKeepAlloc hKeepLookup
    hBase hArgFit hGroupFit hBlocksFit hBaseFit hSliceFit hDecodeLive hShiftLLive hShiftRLive
    sr tr fields args packArgs hPackSpec hTrack hFieldFit hRun
  obtain ⟨hBand,hMask,hNormal⟩ :=
    oracleLightWalshAcceptedPhysicalRank_decode good normalWords hcPrivate hGood (walshRawAddress Ξ opposite 1) band
  refine oracleLightWalshLocatorPhysicalLookup_concreteABI_initialized right hPack hRead
    hPackSpec hRun hTrack ?_
  intro after work ready hKeep hRun'
  exact oracleLightWalshRankedPhysicalLookup_concreteQuery_initialized right good suffix.1 suffix.2.1
    Γ Ξ normalWords opposite shiftsL shiftsR i j keep hRoute hDiv hm hq hRelay hDescriptor
    hWrite hPrepared hPrepare hLookup (by omega) hr hrow hContext hRouteCtx hx hg hl (by omega)
    hNormalKeep hOppositeKeep hGammaKeep hXiKeep hPowerKeep hN hO hΓ hΞ hNormalFit
    hOppositeFit hGammaFit hXiFit hSpace hFour hInner hOuter hPowerVals hPowerFit
    (hPowers.mono hKeep) (hLeft.mono hKeep) (hRight.mono hKeep) (hNormalLive.mono hKeep)
    (hOpposite.mono hKeep) (hGamma.mono hKeep) (hXi.mono hKeep) (hBandLive.mono hKeep) rfl rfl rfl
    hWidth hLabels hRank hBits hMaxW hMaxL hDecodePow hDecodeRegion hRouteFit hDecodeSep
    hBand hMask hNormal hShiftLRegion hShiftRRegion hShiftL hShiftR hShiftLBefore hShiftRBefore
    hRouteCtxFit hLookupCtxFit hRouteAllocApart hAllocLookupApart hKeepDecode hKeepAlloc hKeepLookup
    hBase hArgFit hGroupFit hBlocksFit hBaseFit hSliceFit (hDecodeLive.mono hKeep)
    (hShiftLLive.mono hKeep) (hShiftRLive.mono hKeep) hFieldFit hRun'

set_option linter.unusedVariables false in
/-- Initialize the full accepted physical lookup by joining its pack
call to the rank decoder and actual coefficient query. -/
theorem oracleLightWalshLocatorSourceRoute_concreteQuery_initialized
    {lim : Limits} {P : Program}
    {d t pPack pRead pMask pNormal pFrequency maskCtx packFuel pRoute pSource pRelay pDivmod pMod pQuot pDescriptor pPrepared pWrite pPrepare pLookup pRank pCtx
      pRow pRouteCtx pXor pGate pSink M k route arena side blocks block bands band stride lookupCtx routeCtx shiftTableL shiftTableR
      powers leftBase rightBase routeFr decodePowers bits V gamma xi
      normalPtr oppositePtr base : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (right : Bool)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normalWords : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (keep : ℕ → Prop)
    (hcPrivate : (alignedNormalPrivate normalWords).card = M)
    (hGood : (⟨alignedNormalPrivate normalWords,hcPrivate⟩ : WalshBandBlock M k) ∈ good)
    (hPack : P[pPack]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency))
    (hRead : P[pRead]? = some (walshRankedPhysicalLookupBody pRoute pSource)) :
    let width := selectorPhysicalBandWidth good
    let suffix := walshAcceptedNormalSuffix good normalWords hcPrivate hGood (walshRawAddress Ξ opposite 1)
    let rank := band*width+(selectorPhysicalSortedSuffixRank good suffix).val
    let mask := (selectorPhysicalGoodRank good suffix.1).val
    let normal := (walshWordIndex k suffix.2.1).val
    ∀
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hSource : P[pSource]? = some (walshSourceRouteRelayBody pRelay))
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookup : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pCtx))
    (hDepth : d+5 < lim.depth)
    (hr : P[pRank]? = some (walshLocatorRankBody pRow))
    (hrow : P[pRow]? = some walshLocatorParityRowBody)
    (hc : P[pCtx]? = some (walshPhysicalRouteContextBody pRouteCtx))
    (hRouteCtx : P[pRouteCtx]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hl : P[pSink]? = some walshPhysicalBandLookupBody)
    (hQueryDepth : d+6 < lim.depth)
    (hNormalKeep : ∀ j < M+k, keep (normalPtr+j))
    (hOppositeKeep : ∀ j < M+k, keep (oppositePtr+j))
    (hGammaKeep : ∀ j < M*(M+k), keep (gamma+j))
    (hXiKeep : ∀ j < k*(M+k), keep (xi+j))
    (hPowerKeep : ∀ j < M, keep (powers+j))
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normalWords j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hNormalFit : normalPtr+(M+k) ≤ lim.space) (hOppositeFit : oppositePtr+(M+k) ≤ lim.space)
    (hGammaFit : gamma+M*(M+k) ≤ lim.space) (hXiFit : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInner : ((2^M : ℕ) : ℤ) ≤ lim.word) (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowerVals : ∀ n < M, μ (powers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : powers+M ≤ lim.space)
    (hPowers : OracleWalshInitializedRange r powers M)
    (hLeft : OracleWalshInitializedRange r
      ((if right then leftBase else leftBase+mask*2^M : ℕ) : ℤ) ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r
      ((if right then rightBase+mask*2^M else rightBase : ℕ) : ℤ) ((2^M : ℕ) : ℤ))
    (hNormalLive : OracleWalshInitializedRange r normalPtr ((M+k : ℕ) : ℤ))
    (hOpposite : OracleWalshInitializedRange r oppositePtr ((M+k : ℕ) : ℤ))
    (hGamma : OracleWalshInitializedRange r gamma ((M*(M+k) : ℕ) : ℤ))
    (hXi : OracleWalshInitializedRange r xi ((k*(M+k) : ℕ) : ℤ))
    (hBandLive : OracleWalshInitializedRange r base (((2^M*2^M)*selectorPhysicalBandWidth good : ℕ) : ℤ))
    (hWidth : Emod.Pre lim width V routeFr) (hLabels : Emod.Pre lim (2^k) V routeFr)
    (hRank : rank ≤ V) (hBits : rank < 2^bits)
    (hMaxW : (width : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr)
    (hRouteFit : route+4 ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hShiftLBefore : shiftTableL+shiftsL.length ≤ route)
    (hShiftRBefore : shiftTableR+shiftsR.length ≤ route)
    (hRouteCtxFit : routeCtx+10 ≤ lim.space) (hLookupCtxFit : lookupCtx+3 ≤ lim.space)
    (hRouteAllocApart : Apart route 3 routeCtx 10) (hAllocLookupApart : Apart routeCtx 10 lookupCtx 3)
    (hKeepDecode : ∀ z, keep z → z < routeFr ∧ Outside route 4 z)
    (hKeepAlloc : ∀ z, keep z → Outside routeCtx 10 z)
    (hKeepLookup : ∀ z, keep z → Outside lookupCtx 3 z)
    (hBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgFit : ∀ z ∈ ([arena,side,blocks,block,bands,band,stride,mask,normal,4^k,2^k,width] : List ℕ),
      (z : ℤ) ≤ lim.word)
    (hGroupFit : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocksFit : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hBaseFit : (base : ℤ) ≤ lim.word)
    (hSliceFit : ((mask*4^k+normal*2^k : ℕ) : ℤ) ≤ lim.word)
    (hDecodeLive : OracleWalshInitializedRange r decodePowers bits)
    (hShiftLLive : OracleWalshInitializedRange r shiftTableL shiftsL.length)
    (hShiftRLive : OracleWalshInitializedRange r shiftTableR shiftsR.length),
    let sr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val
    let tr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val
    let leftTable := if right then leftBase else leftBase+mask*2^M
    let rightTable := if right then rightBase+mask*2^M else rightBase
    let fields := walshPhysicalRouteDescriptorWords M (2^M) sr tr powers leftTable rightTable i.val j.val lookupCtx
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band width
      route arena side blocks block bands stride lookupCtx routeCtx shiftTableL shiftTableR
      powers leftBase rightBase i.val j.val routeFr decodePowers bits right
    let packArgs : List ℤ := [normalPtr,((M+k : ℕ) : ℤ),maskCtx,xi,oppositePtr,k,band,width,
      ((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ)]
    Meets lim P pPack (d+1) packArgs μ packFuel (fun ret mem => ret = (rank : ℤ) ∧ mem = μ) →
    (∀ after work, Exec lim P (d+1) (walshAcceptedPackedRankBody pMask pNormal pFrequency)
      ⟨frame packArgs,μ⟩ after work → ∃ ready,
      OracleNativeInitializedExec lim P (d+1) (walshAcceptedPackedRankBody pMask pNormal pFrequency)
        ⟨frame packArgs,μ⟩ after work r ready) →
    (∀ z ∈ fields, |z| ≤ lim.word) →
    Exec lim P d (walshLocatorPhysicalLookupBody pPack pRead) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshLocatorPhysicalLookupBody pPack pRead)
      ⟨frame args,μ⟩ out t r final := by
  intro width suffix rank mask normal hRoute hDiv hm hq hSource hRelay hDescriptor hWrite hPrepared hPrepare hLookup hDepth
    hr hrow hContext hRouteCtx hx hg hl hQueryDepth
    hNormalKeep hOppositeKeep hGammaKeep hXiKeep hPowerKeep hN hO hΓ hΞ hNormalFit
    hOppositeFit hGammaFit hXiFit hSpace hFour hInner hOuter hPowerVals hPowerFit
    hPowers hLeft hRight hNormalLive hOpposite hGamma hXi hBandLive
    hWidth hLabels hRank hBits hMaxW hMaxL hDecodePow hDecodeRegion hRouteFit hDecodeSep
    hShiftLRegion hShiftRRegion hShiftL hShiftR hShiftLBefore hShiftRBefore hRouteCtxFit
    hLookupCtxFit hRouteAllocApart hAllocLookupApart hKeepDecode hKeepAlloc hKeepLookup
    hBase hArgFit hGroupFit hBlocksFit hBaseFit hSliceFit hDecodeLive hShiftLLive hShiftRLive
    sr tr leftTable rightTable fields args packArgs hPackSpec hTrack hFieldFit hRun
  obtain ⟨hBand,hMask,hNormal⟩ :=
    oracleLightWalshAcceptedPhysicalRank_decode good normalWords hcPrivate hGood (walshRawAddress Ξ opposite 1) band
  refine oracleLightWalshLocatorPhysicalLookup_concreteABI_initialized right hPack hRead
    hPackSpec hRun hTrack ?_
  intro after work ready hKeep hRun'
  exact oracleLightWalshRankedSourceRoute_concreteQuery_initialized right good suffix.1 suffix.2.1
    Γ Ξ normalWords opposite shiftsL shiftsR i j keep hRoute hDiv hm hq hSource hRelay hDescriptor
    hWrite hPrepared hPrepare hLookup (by omega) hr hrow hContext hRouteCtx hx hg hl (by omega)
    hNormalKeep hOppositeKeep hGammaKeep hXiKeep hPowerKeep hN hO hΓ hΞ hNormalFit
    hOppositeFit hGammaFit hXiFit hSpace hFour hInner hOuter hPowerVals hPowerFit
    (hPowers.mono hKeep) (hLeft.mono hKeep) (hRight.mono hKeep) (hNormalLive.mono hKeep)
    (hOpposite.mono hKeep) (hGamma.mono hKeep) (hXi.mono hKeep) (hBandLive.mono hKeep) rfl rfl rfl
    hWidth hLabels hRank hBits hMaxW hMaxL hDecodePow hDecodeRegion hRouteFit hDecodeSep
    hBand hMask hNormal hShiftLRegion hShiftRRegion hShiftL hShiftR hShiftLBefore hShiftRBefore
    hRouteCtxFit hLookupCtxFit hRouteAllocApart hAllocLookupApart hKeepDecode hKeepAlloc hKeepLookup
    hBase hArgFit hGroupFit hBlocksFit hBaseFit hSliceFit (hDecodeLive.mono hKeep)
    (hShiftLLive.mono hKeep) (hShiftRLive.mono hKeep) hFieldFit hRun'

set_option maxHeartbeats 2300000 in
set_option linter.unusedVariables false in
theorem oracleLightWalshLocatorPhysicalLookup_concreteQueryOf_initialized
    {lim : Limits} {P : Program}
    {d t pPack pRead pMask pNormal pFrequency maskCtx packFuel pRoute pRelay pDivmod pMod pQuot pDescriptor pPrepared pWrite pPrepare pLookup pRank pCtx
      pRow pRouteCtx pXor pGate pSink M k route arena side blocks block bands band stride lookupCtx routeCtx shiftTableL shiftTableR
      powers leftTable rightTable routeFr decodePowers bits V gamma xi
      normalPtr oppositePtr base : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (right : Bool)
    (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normalWords : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (keep : ℕ → Prop)
    (hcPrivate : (alignedNormalPrivate normalWords).card = M)
    (hGood : (⟨alignedNormalPrivate normalWords,hcPrivate⟩ : WalshBandBlock M k) ∈ good)
    (hPack : P[pPack]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency))
    (hRead : P[pRead]? = some (walshRankedPhysicalLookupBody pRoute pRelay)) :
    let width := selectorPhysicalBandWidth good
    let suffix := walshAcceptedNormalSuffix good normalWords hcPrivate hGood (walshRawAddress Ξ opposite 1)
    let rank := band*width+(selectorPhysicalSuffixRankOf order suffix).val
    let mask := (order suffix.1).val
    let normal := (walshWordIndex k suffix.2.1).val
    ∀
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared))
    (hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite))
    (hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody)
    (hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup))
    (hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody)
    (hLookup : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pCtx))
    (hDepth : d+3 < lim.depth)
    (hr : P[pRank]? = some (walshLocatorRankBody pRow))
    (hrow : P[pRow]? = some walshLocatorParityRowBody)
    (hc : P[pCtx]? = some (walshPhysicalRouteContextBody pRouteCtx))
    (hRouteCtx : P[pRouteCtx]? = some (walshRoutedShiftedLookupBody pXor pGate))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hg : P[pGate]? = some (walshTranslationPairGateBody pSink))
    (hl : P[pSink]? = some walshPhysicalBandLookupBody)
    (hQueryDepth : d+5 < lim.depth)
    (hNormalKeep : ∀ j < M+k, keep (normalPtr+j))
    (hOppositeKeep : ∀ j < M+k, keep (oppositePtr+j))
    (hGammaKeep : ∀ j < M*(M+k), keep (gamma+j))
    (hXiKeep : ∀ j < k*(M+k), keep (xi+j))
    (hPowerKeep : ∀ j < M, keep (powers+j))
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normalWords j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hNormalFit : normalPtr+(M+k) ≤ lim.space) (hOppositeFit : oppositePtr+(M+k) ≤ lim.space)
    (hGammaFit : gamma+M*(M+k) ≤ lim.space) (hXiFit : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hInner : ((2^M : ℕ) : ℤ) ≤ lim.word) (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hPowerVals : ∀ n < M, μ (powers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : powers+M ≤ lim.space)
    (hPowers : OracleWalshInitializedRange r powers M)
    (hLeft : OracleWalshInitializedRange r leftTable ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r rightTable ((2^M : ℕ) : ℤ))
    (hNormalLive : OracleWalshInitializedRange r normalPtr ((M+k : ℕ) : ℤ))
    (hOpposite : OracleWalshInitializedRange r oppositePtr ((M+k : ℕ) : ℤ))
    (hGamma : OracleWalshInitializedRange r gamma ((M*(M+k) : ℕ) : ℤ))
    (hXi : OracleWalshInitializedRange r xi ((k*(M+k) : ℕ) : ℤ))
    (hBandLive : OracleWalshInitializedRange r base (((2^M*2^M)*selectorPhysicalBandWidth good : ℕ) : ℤ))
    (hWidth : Emod.Pre lim width V routeFr) (hLabels : Emod.Pre lim (2^k) V routeFr)
    (hRank : rank ≤ V) (hBits : rank < 2^bits)
    (hMaxW : (width : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr)
    (hRouteFit : route+4 ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hShiftLBefore : shiftTableL+shiftsL.length ≤ route)
    (hShiftRBefore : shiftTableR+shiftsR.length ≤ route)
    (hRouteCtxFit : routeCtx+10 ≤ lim.space) (hLookupCtxFit : lookupCtx+3 ≤ lim.space)
    (hRouteAllocApart : Apart route 3 routeCtx 10) (hAllocLookupApart : Apart routeCtx 10 lookupCtx 3)
    (hKeepDecode : ∀ z, keep z → z < routeFr ∧ Outside route 4 z)
    (hKeepAlloc : ∀ z, keep z → Outside routeCtx 10 z)
    (hKeepLookup : ∀ z, keep z → Outside lookupCtx 3 z)
    (hBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hArgFit : ∀ z ∈ ([arena,side,blocks,block,bands,band,stride,mask,normal,4^k,2^k,width] : List ℕ),
      (z : ℤ) ≤ lim.word)
    (hGroupFit : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocksFit : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hBaseFit : (base : ℤ) ≤ lim.word)
    (hSliceFit : ((mask*4^k+normal*2^k : ℕ) : ℤ) ≤ lim.word)
    (hDecodeLive : OracleWalshInitializedRange r decodePowers bits)
    (hShiftLLive : OracleWalshInitializedRange r shiftTableL shiftsL.length)
    (hShiftRLive : OracleWalshInitializedRange r shiftTableR shiftsR.length),
    let sr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val
    let tr := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val
    let fields := walshPhysicalRouteDescriptorWords M (2^M) sr tr powers leftTable rightTable i.val j.val lookupCtx
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band width
      route arena side blocks block bands stride lookupCtx routeCtx shiftTableL shiftTableR
      powers leftTable rightTable i.val j.val routeFr decodePowers bits right
    let packArgs : List ℤ := [normalPtr,((M+k : ℕ) : ℤ),maskCtx,xi,oppositePtr,k,band,width,
      ((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ)]
    Meets lim P pPack (d+1) packArgs μ packFuel (fun ret mem => ret = (rank : ℤ) ∧ mem = μ) →
    (∀ after work, Exec lim P (d+1) (walshAcceptedPackedRankBody pMask pNormal pFrequency)
      ⟨frame packArgs,μ⟩ after work → ∃ ready,
      OracleNativeInitializedExec lim P (d+1) (walshAcceptedPackedRankBody pMask pNormal pFrequency)
        ⟨frame packArgs,μ⟩ after work r ready) →
    (∀ z ∈ fields, |z| ≤ lim.word) →
    Exec lim P d (walshLocatorPhysicalLookupBody pPack pRead) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshLocatorPhysicalLookupBody pPack pRead)
      ⟨frame args,μ⟩ out t r final := by
  intro width suffix rank mask normal hRoute hDiv hm hq hRelay hDescriptor hWrite hPrepared hPrepare hLookup hDepth
    hr hrow hContext hRouteCtx hx hg hl hQueryDepth
    hNormalKeep hOppositeKeep hGammaKeep hXiKeep hPowerKeep hN hO hΓ hΞ hNormalFit
    hOppositeFit hGammaFit hXiFit hSpace hFour hInner hOuter hPowerVals hPowerFit
    hPowers hLeft hRight hNormalLive hOpposite hGamma hXi hBandLive
    hWidth hLabels hRank hBits hMaxW hMaxL hDecodePow hDecodeRegion hRouteFit hDecodeSep
    hShiftLRegion hShiftRRegion hShiftL hShiftR hShiftLBefore hShiftRBefore hRouteCtxFit
    hLookupCtxFit hRouteAllocApart hAllocLookupApart hKeepDecode hKeepAlloc hKeepLookup
    hBase hArgFit hGroupFit hBlocksFit hBaseFit hSliceFit hDecodeLive hShiftLLive hShiftRLive
    sr tr fields args packArgs hPackSpec hTrack hFieldFit hRun
  obtain ⟨hBand,hMask,hNormal⟩ :=
    oracleLightWalshAcceptedPhysicalRankOf_decode good order normalWords hcPrivate hGood (walshRawAddress Ξ opposite 1) band
  refine oracleLightWalshLocatorPhysicalLookup_concreteABI_initialized right hPack hRead
    hPackSpec hRun hTrack ?_
  intro after work ready hKeep hRun'
  exact oracleLightWalshRankedPhysicalLookup_concreteQueryOf_initialized right good order suffix.1 suffix.2.1
    Γ Ξ normalWords opposite shiftsL shiftsR i j keep hRoute hDiv hm hq hRelay hDescriptor
    hWrite hPrepared hPrepare hLookup (by omega) hr hrow hContext hRouteCtx hx hg hl (by omega)
    hNormalKeep hOppositeKeep hGammaKeep hXiKeep hPowerKeep hN hO hΓ hΞ hNormalFit
    hOppositeFit hGammaFit hXiFit hSpace hFour hInner hOuter hPowerVals hPowerFit
    (hPowers.mono hKeep) (hLeft.mono hKeep) (hRight.mono hKeep) (hNormalLive.mono hKeep)
    (hOpposite.mono hKeep) (hGamma.mono hKeep) (hXi.mono hKeep) (hBandLive.mono hKeep) rfl rfl rfl
    hWidth hLabels hRank hBits hMaxW hMaxL hDecodePow hDecodeRegion hRouteFit hDecodeSep
    hBand hMask hNormal hShiftLRegion hShiftRRegion hShiftL hShiftR hShiftLBefore hShiftRBefore
    hRouteCtxFit hLookupCtxFit hRouteAllocApart hAllocLookupApart hKeepDecode hKeepAlloc hKeepLookup
    hBase hArgFit hGroupFit hBlocksFit hBaseFit hSliceFit (hDecodeLive.mono hKeep)
    (hShiftLLive.mono hKeep) (hShiftRLive.mono hKeep) hFieldFit hRun'

set_option maxHeartbeats 2100000 in
/-- Authenticate both the value and initialization of the accepted rank
from the same loaded mask catalog and locator inputs. -/
theorem oracleLightWalshAcceptedPack_fromCatalog_spec_initialized
    {lim : Limits} {P : Program} {d entry pMask pNormal pFrequency pRow xi oppositePtr band pKey pFind pSearch pStep ptr ctx M k
      levels count keys powers payload : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (normal : Fin (M+k) → Fin 4) (good : Finset (WalshBandBlock M k))
    (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (opposite : Fin (M+k) → Fin 3)
    (he : P[entry]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency))
    (hNormal : P[pNormal]? = some walshCompactNormalRankBody)
    (hFrequency : P[pFrequency]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hMask : P[pMask]? = some (walshGlobalGoodCatalogBody pKey pFind))
    (hKey : P[pKey]? = some walshPrivateMaskKeyBody)
    (hFind : P[pFind]? = some (selectorMaskCatalogFindBody pSearch))
    (hSearch : P[pSearch]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hDepth : d+3 < lim.depth)
    (hRead : ∀ j : Fin (M+k), μ (ptr+j.val) = ((normal j).val : ℤ))
    (hPtr : ptr+(M+k) ≤ lim.space) (hCtx : ctx+5 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hC0 : μ ctx = (levels : ℤ))
    (hC1 : μ (ctx+1) = (count : ℤ))
    (hC2 : μ (ctx+2) = (keys : ℤ))
    (hC3 : μ (ctx+3) = (powers : ℤ))
    (hC4 : μ (ctx+4) = (payload : ℤ))
    (hMono : ∀ i j, i ≤ j → j < count → μ (keys+i) ≤ μ (keys+j))
    (hLevels : count < 2^levels) (hLevelFit : (levels : ℤ) ≤ lim.word)
    (hFit : (count+2^levels : ℕ) ≤ lim.word)
    (hKeys : keys+count ≤ lim.space) (hPay : payload+count ≤ lim.space)
    (hPowers : powers+levels ≤ lim.space)
    (hPow : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hKeysFit : ∀ i < count, |μ (keys+i)| ≤ lim.word)
    (hPayload : ∀ i < count, |μ (payload+i)| ≤ lim.word)
    (hSound : ∀ i < count, ∃ Q : ↥good,
      μ (keys+i) = selectorFiniteMaskKey Q.val.val ∧
      μ (payload+i) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1)
    (hComplete : ∀ Q : ↥good, ∃ i < count, μ (keys+i) = selectorFiniteMaskKey Q.val.val)
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hOpp : oppositePtr+(M+k) ≤ lim.space) (hMatrix : xi+k*(M+k) ≤ lim.space)
    (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word) (hK : (k : ℤ) ≤ lim.word)
    (hWidthFit : (selectorPhysicalBandWidth good : ℤ) ≤ lim.word)
    (hNormalSpan : OracleWalshInitializedRange r ptr (M+k : ℕ))
    (hOppositeSpan : OracleWalshInitializedRange r oppositePtr (M+k : ℕ))
    (hMatrixSpan : OracleWalshInitializedRange r xi (k*(M+k) : ℕ))
    (hContextSpan : OracleWalshInitializedRange r ctx 5)
    (hKeysSpan : OracleWalshInitializedRange r keys count)
    (hPayloadSpan : OracleWalshInitializedRange r payload count)
    (hPowersSpan : OracleWalshInitializedRange r powers levels) :
    let suffix := walshAcceptedNormalSuffix good normal hc hg (walshRawAddress Ξ opposite 1)
    let rank := band*selectorPhysicalBandWidth good+(selectorPhysicalSortedSuffixRank good suffix).val
    let args : List ℤ := [ptr,((M+k : ℕ) : ℤ),ctx,xi,oppositePtr,k,band,
      selectorPhysicalBandWidth good,((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ)]
    (rank : ℤ) ≤ lim.word →
    Meets lim P entry d args μ
      ((45*(M+k)+70*levels+130)+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75)
      (fun ret out => ret = (rank : ℤ) ∧ out = μ) ∧
    (∀ out t, Exec lim P d (walshAcceptedPackedRankBody pMask pNormal pFrequency)
      ⟨frame args,μ⟩ out t → ∃ ready,
      OracleNativeInitializedExec lim P d (walshAcceptedPackedRankBody pMask pNormal pFrequency)
        ⟨frame args,μ⟩ out t r ready) := by
  intro suffix rank args hRank
  have hCatalog := walshPhysicalMaskCatalog_meets (d := d+1) normal good
    hMask hKey hFind hSearch hStep (by omega) hRead hPtr hCtx hSpace hFour hCap
    hC0 hC1 hC2 hC3 hC4 hMono hLevels hLevelFit hFit hKeys hPay hPowers hPow
    hKeysFit hPayload hSound hComplete
  have hCatalog' := hCatalog.mono le_rfl (fun _ _ h => And.intro (h.2.1 hc hg) h.1)
  refine ⟨walshAcceptedPackedRank_meets good normal hc hg Ξ opposite he hNormal hFrequency hRow
    (by omega) hRead hO hΞ hPtr hOpp hMatrix hSpace hFour hCap hOuter hK hWidthFit hCatalog' hRank,?_⟩
  intro out t hRun
  have hKeySpec := (walshPrivateMaskKey_meets (d := d+2) normal hKey hRead hPtr hSpace hFour hCap).mono
    le_rfl (fun _ _ h => h.2)
  have hFields : Seg μ ctx [levels,count,keys,powers,payload] := by
    intro i hi
    have hi' : i < 5 := hi
    interval_cases i <;> first | exact hC0 | exact hC1 | exact hC2 | exact hC3 | exact hC4
  refine oracleLightWalshAcceptedPackedRank_fromCatalog_initialized hMask hKey hFind hSearch
    hStep hNormal hFrequency hRow hKeySpec hFields hNormalSpan hOppositeSpan ?_
    hContextSpan hKeysSpan hPayloadSpan hPowersSpan ?_ hRun
  · intro row hlo hhi col hcl hch
    let cols : ℤ := (M+k : ℕ)
    have hh : (row+1)*cols ≤ k*cols := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have ht : row*cols+col < k*cols := by rw [add_mul,one_mul] at hh; change col < cols at hch; omega
    simpa only [cols,add_assoc] using hMatrixSpan (row*cols+col) (by positivity) (by exact_mod_cast ht)
  · intro i hi hilt
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have hn : n < levels := by exact_mod_cast hilt
    rw [← Nat.cast_add,Int.toNat_natCast,hPow n hn]
    positivity

set_option maxHeartbeats 2100000 in
theorem oracleLightWalshAcceptedPack_fixedPhase_spec_initialized
    {lim : Limits} {P : Program} {d entry pMask pNormal pFrequency pRow xi oppositePtr band pKey ptr ctx M k : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (normal : Fin (M+k) → Fin 4) (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card)
    (hc : (alignedNormalPrivate normal).card = M)
    (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good)
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (opposite : Fin (M+k) → Fin 3)
    (he : P[entry]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency))
    (hNormal : P[pNormal]? = some walshCompactNormalRankBody)
    (hFrequency : P[pFrequency]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hMask : P[pMask]? = some (walshFixedPhaseMaskRankBody pKey))
    (hKey : P[pKey]? = some walshPrivateMaskKeyBody)
    (hDepth : d+3 < lim.depth)
    (hRead : ∀ j : Fin (M+k), μ (ptr+j.val) = ((normal j).val : ℤ))
    (hPtr : ptr+(M+k) ≤ lim.space) (hCtx : ctx+2 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hPhase : Seg μ ctx (walshFixedPhaseMaskFields order ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩))
    (hKeyWord : |selectorFiniteMaskKey (alignedNormalPrivate normal)| ≤ lim.word)
    (hRankWord : ((order ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩).val : ℤ)+1 ≤ lim.word)
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hOpp : oppositePtr+(M+k) ≤ lim.space) (hMatrix : xi+k*(M+k) ≤ lim.space)
    (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word) (hK : (k : ℤ) ≤ lim.word)
    (hWidthFit : (selectorPhysicalBandWidth good : ℤ) ≤ lim.word)
    (hNormalSpan : OracleWalshInitializedRange r ptr (M+k : ℕ))
    (hOppositeSpan : OracleWalshInitializedRange r oppositePtr (M+k : ℕ))
    (hMatrixSpan : OracleWalshInitializedRange r xi (k*(M+k) : ℕ))
    (hContextSpan : OracleWalshInitializedRange r ctx 2) :
    let suffix := walshAcceptedNormalSuffix good normal hc hg (walshRawAddress Ξ opposite 1)
    let rank := band*selectorPhysicalBandWidth good+(selectorPhysicalSuffixRankOf order suffix).val
    let args : List ℤ := [ptr,((M+k : ℕ) : ℤ),ctx,xi,oppositePtr,k,band,
      selectorPhysicalBandWidth good,((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ)]
    (rank : ℤ) ≤ lim.word →
    Meets lim P entry d args μ
      ((45*(M+k)+85)+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75)
      (fun ret out => ret = (rank : ℤ) ∧ out = μ) ∧
    (∀ out t, Exec lim P d (walshAcceptedPackedRankBody pMask pNormal pFrequency)
      ⟨frame args,μ⟩ out t → ∃ ready,
      OracleNativeInitializedExec lim P d (walshAcceptedPackedRankBody pMask pNormal pFrequency)
        ⟨frame args,μ⟩ out t r ready) := by
  intro suffix rank args hRank
  have hFields := walshFixedPhaseMaskFields_get order ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩ hPhase
  have hMaskRun := walshFixedPhaseMaskRank_meets (d := d+1) normal
    (selectorFiniteMaskKey (alignedNormalPrivate normal)) hMask hKey (by omega) hRead hPtr hCtx
    hSpace hFour hCap hFields.1 hFields.2 hKeyWord hKeyWord hRankWord
  refine ⟨walshAcceptedPackedRankOf_meets good order normal hc hg Ξ opposite he hNormal hFrequency hRow
    (by omega) hRead hO hΞ hPtr hOpp hMatrix hSpace hFour hCap hOuter hK hWidthFit
    (hMaskRun.mono le_rfl (fun _ _ h => by simpa using h)) hRank,?_⟩
  intro out t hRun
  have hKeySpec := (walshPrivateMaskKey_meets (d := d+2) normal hKey hRead hPtr hSpace hFour hCap).mono
    le_rfl (fun _ _ h => h.2)
  refine oracleLightWalshAcceptedPackedRank_fixedPhase_initialized hMask hKey hNormal hFrequency hRow
    (by simpa [args,frame] using hNormalSpan) (by simpa [args,frame] using hOppositeSpan)
    (by simpa [args,frame] using hContextSpan) ?_ hRun ?_
  · intro row hlo hhi col hcl hch
    let cols : ℤ := (M+k : ℕ)
    change row < (k : ℤ) at hhi
    change col < cols at hch
    have hh : (row+1)*cols ≤ k*cols := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have ht : row*cols+col < k*cols := by rw [add_mul,one_mul] at hh; change col < cols at hch; omega
    change (xi : ℤ)+row*cols+col ∈ r
    simpa only [add_assoc] using hMatrixSpan (row*cols+col) (by positivity) (by exact_mod_cast ht)
  · intro after work hExec
    obtain ⟨_,hCode,hEnds⟩ := hKeySpec
    rw [hKey,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨ref,_,hRef,_,hMem⟩ := hEnds
    have hExec' : Exec lim P (d+2) walshPrivateMaskKeyBody
        ⟨frame [ptr,((M+k : ℕ) : ℤ)],μ⟩ after work := by
      simpa [args,frame] using hExec
    rw [(oracleNativeExec_unique hRef hExec').1] at hMem
    exact hMem

set_option maxHeartbeats 1600000 in
/-- Apply a concrete physical locator to the exact context loaded by the
weighted operand, using acceptance certified by the executed guard. -/
theorem oracleLightWalshWeightedRequest_fromConcretePhysical_initialized
    {lim : Limits} {P : Program}
    {d t pCount pGood pRead pMask pLookup pPack pRanked pKey pFind pSearch pStep
      normal opposite M k powers ctx maskCtx levels count keys maskPowers payload keyFuel maskFuel gamma xi band width route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR xorPowers leftTable rightTable shiftL shiftR routeFr decodePowers bits : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {run : ℤ} (right : Bool)
    (good : Finset (WalshBandBlock M k)) (normalWords : Fin (M+k) → Fin 4)
    (hCount : P[pCount]? = some walshRawCountBody)
    (hGood : P[pGood]? = some (walshLocatorGoodGuardBody pMask))
    (hRead : P[pRead]? = some (walshLocatorPhysicalContextBody pLookup))
    (hLookup : P[pLookup]? = some (walshLocatorPhysicalLookupBody pPack pRanked))
    (hMask : P[pMask]? = some (walshGlobalGoodCatalogBody pKey pFind))
    (hk : P[pKey]? = some walshPrivateMaskKeyBody)
    (hf : P[pFind]? = some (selectorMaskCatalogFindBody pSearch))
    (hl : P[pSearch]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hKeySpec : Meets lim P pKey (d+3) [normal,((M+k : ℕ) : ℤ)] μ keyFuel (fun _ mem => mem = μ))
    (hMaskSpec : Meets lim P pMask (d+2) [normal,((M+k : ℕ) : ℤ),maskCtx] μ maskFuel
      (fun ret out => out = μ ∧
        (∀ (hc : (alignedNormalPrivate normalWords).card = M)
          (hg : (⟨alignedNormalPrivate normalWords,hc⟩ : WalshBandBlock M k) ∈ good),
            ret = ((selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normalWords,hc⟩,hg⟩).val : ℤ)+1) ∧
        (¬ walshGlobalGood good normalWords → ret = 0)))
    (hDepth : d+1 < lim.depth) (hCtxFit : ctx+3 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : (2 : ℤ) ≤ lim.word)
    (hContextWords : ∀ i < 43, i ≠ 0 → i ≠ 25 → i ≠ 4 → i ≠ 26 → i ≠ 31 →
      μ (ctx+i) = frame (walshLocatorPhysicalArgs normal opposite M k maskCtx gamma xi
      band width route arena side blocks block bands stride lookupCtx routeCtx shiftTableL shiftTableR
      xorPowers leftTable rightTable shiftL shiftR routeFr decodePowers bits right) i)
    (hMaskPtr : μ (ctx+2) = (maskCtx : ℤ))
    (hMaskFields : Seg μ maskCtx [levels,count,keys,maskPowers,payload])
    (hNormal : OracleWalshInitializedRange r normal (M+k : ℕ))
    (hOpposite : OracleWalshInitializedRange r opposite (M+k : ℕ))
    (hWeights : OracleWalshInitializedRange r powers ((M+k+1 : ℕ) : ℤ))
    (hReaderContext : OracleWalshInitializedRange r ctx 43)
    (hMaskContext : OracleWalshInitializedRange r maskCtx 5)
    (hKeys : OracleWalshInitializedRange r keys count)
    (hPayload : OracleWalshInitializedRange r payload count)
    (hPowers : OracleWalshInitializedRange r maskPowers levels)
    (hPowerValues : ∀ i : ℤ, 0 ≤ i → i < levels → 0 < μ ((maskPowers : ℤ)+i).toNat)
    (h : Exec lim P d (walshGlobalOperandBody pCount pGood pRead)
      ⟨frame [normal,opposite,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,powers,ctx],μ⟩ out t)
    (hPhysical : ∀ after work ready,
      walshGlobalGood good normalWords → r ⊆ ready →
      Exec lim P (d+2) (walshLocatorPhysicalLookupBody pPack pRanked)
        ⟨frame (walshLocatorPhysicalArgs normal opposite M k maskCtx gamma xi band width route arena
          side blocks block bands stride lookupCtx routeCtx shiftTableL shiftTableR xorPowers leftTable
          rightTable shiftL shiftR routeFr decodePowers bits right),μ⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) (walshLocatorPhysicalLookupBody pPack pRanked)
        ⟨frame (walshLocatorPhysicalArgs normal opposite M k maskCtx gamma xi band width route arena
          side blocks block bands stride lookupCtx routeCtx shiftTableL shiftTableR xorPowers leftTable
          rightTable shiftL shiftR routeFr decodePowers bits right),μ⟩ after work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshGlobalOperandBody pCount pGood pRead)
      ⟨frame [normal,opposite,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,powers,ctx],μ⟩ out t r final := by
  classical
  have hGuard := walshLocatorGoodGuard_meets normalWords good hGood hDepth hCtxFit hSpace hTwo hMaskPtr hMaskSpec
  have hGuardAccepted : Meets lim P pGood (d+1) [normal,((M+k : ℕ) : ℤ),ctx] μ (maskFuel+25)
      (fun ret _ => ret = 1 → walshGlobalGood good normalWords) := by
    refine hGuard.mono le_rfl ?_
    intro ret _ hPost hOne
    by_contra hBad
    simp [hBad,hOne] at hPost
  refine oracleLightWalshWeightedRequest_fromAccepted_initialized right (walshGlobalGood good normalWords)
    hCount hGood hRead hLookup hMask hk hf hl hs hKeySpec (hMaskSpec.mono le_rfl (fun _ _ h => h.1))
    hMaskPtr hMaskFields hNormal hOpposite hWeights hReaderContext hMaskContext hKeys hPayload
    hPowers hPowerValues h hGuardAccepted ?_
  have heq := walshLocatorPhysicalContextArgs_eq normal opposite right _ _
    rfl rfl rfl rfl rfl rfl hContextWords
  simpa only [heq] using hPhysical

set_option maxHeartbeats 1600000 in
theorem oracleLightWalshWeightedRequest_fixedPhase_initialized
    {lim : Limits} {P : Program}
    {d t pCount pGood pRead pMask pLookup pPack pRanked pKey
      normal opposite M k powers ctx maskCtx keyFuel maskFuel gamma xi band width route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR xorPowers leftTable rightTable shiftL shiftR routeFr decodePowers bits : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {run : ℤ} (right : Bool)
    (good : Finset (WalshBandBlock M k)) (normalWords : Fin (M+k) → Fin 4)
    (hCount : P[pCount]? = some walshRawCountBody)
    (hGood : P[pGood]? = some (walshLocatorGoodGuardBody pMask))
    (hRead : P[pRead]? = some (walshLocatorPhysicalContextBody pLookup))
    (hLookup : P[pLookup]? = some (walshLocatorPhysicalLookupBody pPack pRanked))
    (hMask : P[pMask]? = some (walshFixedPhaseMaskRankBody pKey))
    (hk : P[pKey]? = some walshPrivateMaskKeyBody)
    (hKeySpec : Meets lim P pKey (d+3) [normal,((M+k : ℕ) : ℤ)] μ keyFuel (fun _ mem => mem = μ))
    (hMaskSpec : Meets lim P pMask (d+2) [normal,((M+k : ℕ) : ℤ),maskCtx] μ maskFuel
      (fun ret out => out = μ ∧ (ret = 0 ↔ ¬ walshGlobalGood good normalWords)))
    (hDepth : d+1 < lim.depth) (hCtxFit : ctx+3 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : (2 : ℤ) ≤ lim.word)
    (hContextWords : ∀ i < 43, i ≠ 0 → i ≠ 25 → i ≠ 4 → i ≠ 26 → i ≠ 31 →
      μ (ctx+i) = frame (walshLocatorPhysicalArgs normal opposite M k maskCtx gamma xi
      band width route arena side blocks block bands stride lookupCtx routeCtx shiftTableL shiftTableR
      xorPowers leftTable rightTable shiftL shiftR routeFr decodePowers bits right) i)
    (hMaskPtr : μ (ctx+2) = (maskCtx : ℤ))
    (hNormal : OracleWalshInitializedRange r normal (M+k : ℕ))
    (hOpposite : OracleWalshInitializedRange r opposite (M+k : ℕ))
    (hWeights : OracleWalshInitializedRange r powers ((M+k+1 : ℕ) : ℤ))
    (hReaderContext : OracleWalshInitializedRange r ctx 43)
    (hMaskContext : OracleWalshInitializedRange r maskCtx 2)
    (h : Exec lim P d (walshGlobalOperandBody pCount pGood pRead)
      ⟨frame [normal,opposite,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,powers,ctx],μ⟩ out t)
    (hPhysical : ∀ after work ready,
      walshGlobalGood good normalWords → r ⊆ ready →
      Exec lim P (d+2) (walshLocatorPhysicalLookupBody pPack pRanked)
        ⟨frame (walshLocatorPhysicalArgs normal opposite M k maskCtx gamma xi band width route arena
          side blocks block bands stride lookupCtx routeCtx shiftTableL shiftTableR xorPowers leftTable
          rightTable shiftL shiftR routeFr decodePowers bits right),μ⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) (walshLocatorPhysicalLookupBody pPack pRanked)
        ⟨frame (walshLocatorPhysicalArgs normal opposite M k maskCtx gamma xi band width route arena
          side blocks block bands stride lookupCtx routeCtx shiftTableL shiftTableR xorPowers leftTable
          rightTable shiftL shiftR routeFr decodePowers bits right),μ⟩ after work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshGlobalOperandBody pCount pGood pRead)
      ⟨frame [normal,opposite,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,powers,ctx],μ⟩ out t r final := by
  classical
  have hGuard := walshLocatorGoodGuard_of_zero_iff_meets normalWords good hGood hDepth hCtxFit hSpace hTwo hMaskPtr hMaskSpec
  have hGuardAccepted : Meets lim P pGood (d+1) [normal,((M+k : ℕ) : ℤ),ctx] μ (maskFuel+25)
      (fun ret _ => ret = 1 → walshGlobalGood good normalWords) := by
    refine hGuard.mono le_rfl ?_
    intro ret _ hPost hOne
    by_contra hBad
    simp [hBad,hOne] at hPost
  refine oracleLightWalshWeightedRequest_fixedPhase_fromAccepted_initialized right (walshGlobalGood good normalWords)
    hCount hGood hRead hLookup hMask hk hKeySpec
    hMaskPtr hNormal hOpposite hWeights hReaderContext hMaskContext h hGuardAccepted ?_
  have heq := walshLocatorPhysicalContextArgs_eq normal opposite right _ _
    rfl rfl rfl rfl rfl rfl hContextWords
  simpa only [heq] using hPhysical

/-- The real context writer initializes the same words it stores
according to the published reader layout. -/
theorem oracleLightWalshLocatorPhysicalContextWrite_exact_initialized
    {lim : Limits} {P : Program} {d t entry ctx : ℕ} {μ : ℕ → ℤ}
    {out : State} {r : Set ℤ} (args : List ℤ) (hLen : args.length = 43)
    (hCode : P[entry]? = some walshLocatorPhysicalContextWriteBody)
    (hFit : ctx+43 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWords : ∀ word ∈ args, |word| ≤ lim.word)
    (h : Exec lim P d walshLocatorPhysicalContextWriteBody ⟨frame ((ctx : ℤ)::args),μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d walshLocatorPhysicalContextWriteBody
      ⟨frame ((ctx : ℤ)::args),μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready ctx 43 ∧ Seg out.mem ctx args ∧
      SameOutside μ out.mem ctx 43 := by
  obtain ⟨ready,hTrack,hLive⟩ := oracleLightWalshLocatorPhysicalContextWrite_initialized (r := r) h
  obtain ⟨body,hBody,reference,_,hRef,_,hPost⟩ :=
    walshLocatorPhysicalContextWrite_meets (d := d) (μ := μ) args hLen hCode hFit hSpace hWords
  rw [hCode,Option.some.injEq] at hBody
  subst body
  have hEq := (oracleNativeExec_unique h hRef).1
  refine ⟨ready,hTrack,?_,?_⟩
  · simpa [frame] using hLive
  · simpa only [← hEq] using hPost

end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdRead` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the reader job as an `IMeets`

`h2q3k1bs_readjob`: the job `walshWeightedReadJobBody` from an `IMeets` of the operand reader.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

theorem h2q3k1bs_readjob {lim : Limits} {P : Program} {d p pOp rows i target fuel : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} {value : ℤ} {Rd : (ℕ → ℤ) → Set ℤ → Prop}
    (hp : P[p]? = some (walshWeightedReadJobBody pOp))
    (hRd : IMeets lim P pOp (d+1) ((List.range 7).map fun j => μ (rows+7*i+j)) μ r fuel
      (fun ret out r' => ret = value ∧ Rd out r'))
    (hw : ∀ j < 7, ((rows+7*i+j : ℕ) : ℤ) ∈ r)
    (hsp : (lim.space : ℤ) ≤ lim.word) (hrow : rows+7*i+7 ≤ lim.space)
    (htg : target < lim.space) (h7 : 7 ≤ lim.word) (hv : |value| ≤ lim.word)
    (hd : d < lim.depth) :
    IMeets lim P p d [(rows : ℤ), (i : ℤ), (target : ℤ)] μ r (fuel+65)
      (fun ret μ' r' => ret = 0 ∧ ∃ out r1, Rd out r1 ∧
        μ' = Function.update out target value ∧ r' = insert (target : ℤ) r1) := by
  refine IMeets.of_body hp ?_
  unfold walshWeightedReadJobBody
  have hrw : ((rows+7*i : ℕ) : ℤ) ≤ lim.word := by omega
  have hcost : (7 : ℤ) * i ≤ lim.word := by
    have : ((rows+7*i : ℕ) : ℤ) = rows + 7*i := by push_cast; ring
    omega

  refine IEnds.setToThen ((rows+7*i : ℕ) : ℤ)
    (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le] <;> omega)
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  simp only [setLocal]
  have hsum : (((List.range 7).map fun j : ℕ => M (v 3 +' k j)).map Expr.cost).sum = 28 := by
    decide
  refine IEnds.callToThen (args := (List.range 7).map fun j : ℕ => M (v 3 +' k j)) hRd ?_ ?_
    (by omega) ?_ ?_
  · refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
      have hj' := List.mem_range.mp hj
      simp [Expr.Safe, Limits.Addr, frame, Expr.val, Op.eval, abs_le]
      omega
    · rw [List.map_map]
      refine List.map_congr_left fun j hj => ?_
      have hj' := List.mem_range.mp hj
      simp [Function.comp, Expr.val, Op.eval, frame]
      rw [show ((rows : ℤ) + 7 * (i : ℤ) + (j : ℤ)).toNat = rows + 7 * i + j by omega]
  · intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have hj' := List.mem_range.mp hj
    have := hw j hj'
    simp only [OracleNativeExpressionReads, Expr.val, Op.eval, frame] at this ⊢
    simp [OracleNativeExpressionReads, Expr.val, Op.eval, frame]
    convert this using 1
    push_cast
    ring
  · rw [hsum]
    simp [Expr.cost]
    omega
  · rintro ret μ' r' ⟨rfl, hR⟩
    simp only [setLocal]
    refine IEnds.storeToThen target ret
      (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le] <;> omega)
      (reads_reg rfl) (reads_reg rfl) (by simp only [hsum, Expr.cost]; omega) ?_
    refine IEnds.setTo 0 (by simp [Expr.Gives, Expr.Safe, Expr.val, frame]; omega)
      (reads_reg rfl) (by simp only [hsum, Expr.cost]; omega) ?_
    exact ⟨by simp [setLocal, frame], μ', r', hR, rfl, rfl⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdScat` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the scatter loop as an `IMeets`

`h2q3k1bs_scatter`: fill the arena with zeros, then run the reader job for each raw row. The reader
is an `IMeets` for every memory that agrees with the start memory outside the arena and the
reader scratch.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

theorem h2q3k1bs_scatter {lim : Limits} {P : Program}
    {d p pFill pRead pOp dst capLen cnt rows mp fr RW fuel : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (addr : Fin cnt ↪ Fin capLen) (value : Fin cnt → ℤ)
    (hp : P[p]? = some (selectorHighDictionarySeedScatterBody pFill pRead))
    (hFill : P[pFill]? = some fillBody)
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOp))
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hDst : dst+capLen ≤ fr) (hRows : rows+7*cnt ≤ fr) (hMap : mp+cnt ≤ fr)
    (hfr : fr+RW ≤ lim.space)
    (hDisjMap : Apart dst capLen mp cnt) (hDisjRows : Apart dst capLen rows (7*cnt))
    (hRank : ∀ i : Fin cnt, μ (mp+i.val) = ((addr i).val : ℤ))
    (hFit : ∀ i, |value i| ≤ lim.word)
    (rM : oracleLightDenseSpan r mp cnt)
    (rW : ∀ j : ℤ, 0 ≤ j → j < cnt → oracleLightDenseSpan r (rows+7*j) 7)
    (hRd : ∀ (i : Fin cnt) (mem : ℕ → ℤ) (r' : Set ℤ),
      (∀ z, Outside dst capLen z → (z < fr ∨ fr+RW ≤ z) → mem z = μ z) → r ⊆ r' →
      IMeets lim P pOp (d+2) ((List.range 7).map fun j => mem (rows+7*i.val+j)) mem r' fuel
        (fun ret out r'' => ret = value i ∧ ((∀ z, (z < fr ∨ fr+RW ≤ z) → out z = mem z) ∧
          r' ⊆ r''))) :
    IMeets lim P p d [(dst : ℤ), capLen, cnt, rows, mp] μ r
      (fillTime capLen+cnt*(fuel+100)+40)
      (fun ret out r' => ret = 0 ∧ (∀ i, out (dst+(addr i).val) = value i) ∧
        (∀ j : Fin capLen, j ∉ Set.range addr → out (dst+j.val) = 0) ∧
        (∀ z, Outside dst capLen z → (z < fr ∨ fr+RW ≤ z) → out z = μ z) ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' dst capLen) := by
  refine IMeets.of_body hp ?_
  unfold selectorHighDictionarySeedScatterBody
  have hfit : ((cnt : ℕ) : ℤ) ≤ lim.word := by omega
  refine IEnds.callToThen (fill_imeets (d := d+1) (dst := dst) (n := capLen) (x := 0) hFill hSpace (by omega)) ?_ ?_ (by omega) ?_ ?_
  · refine ⟨?_, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [Expr.Safe, frame] <;> omega
    · simp [frame, Expr.val]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [OracleNativeExpressionReads]
  · simp [Expr.cost, fillTime]
    omega
  · rintro ret μ1 r1 ⟨hz, hsame, hk, hspan⟩
    simp only [setLocal]
    set Inv : ℕ → (ℕ → ℤ) → Set ℤ → Prop := fun seen mem rr =>
      (∀ k : Fin cnt, k.val < seen → mem (dst+(addr k).val) = value k) ∧
      (∀ j : Fin capLen, (∀ k : Fin cnt, k.val < seen → addr k ≠ j) → mem (dst+j.val) = 0) ∧
      (∀ z, Outside dst capLen z → (z < fr ∨ fr+RW ≤ z) → mem z = μ z) ∧ r ⊆ rr ∧
      oracleLightDenseSpan rr dst capLen with hInv
    set I : ℕ → State → Set ℤ → Prop := fun seen σ rr =>
      σ.loc 0 = dst ∧ σ.loc 1 = capLen ∧ σ.loc 2 = cnt ∧ σ.loc 3 = rows ∧ σ.loc 4 = mp ∧
      Inv seen σ.mem rr with hI
    refine IEnds.seq (cnt*(1+(fuel+75)+7)+6) (Q₁ := fun σ' r' => σ'.loc 5 = cnt ∧ I cnt σ' r')
      (IEnds.for I cnt (fuel+75) ?_ ?_ ?_ ?_ hfit ?_) ?_ ?_
    · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
        ?_, ?_, ?_, hk, hspan⟩
      · intro k hk'
        omega
      · intro j _
        simpa using hz j j.isLt
      · intro z hzz hzr
        exact hsame z hzz
    · rintro j σ rr hj hloc ⟨h0, h1, h2, h3, h4, hA, hB, hC, hD, hE⟩
      let jj : Fin cnt := ⟨j, hj⟩
      have hap := (addr jj).isLt
      have hmo : Outside dst capLen (mp+j) := by
        rcases hDisjMap with h | h
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
      have hmapval : σ.mem (mp+j) = ((addr jj).val : ℤ) := by
        rw [hC (mp+j) hmo (Or.inl (by omega))]
        exact hRank jj
      have hw : ∀ j' < 7, ((rows+7*j+j' : ℕ) : ℤ) ∈ rr := by
        intro j' hj'
        have := rW j (by positivity) (by exact_mod_cast hj) j' (by positivity) (by exact_mod_cast hj')
        have h' := hD this
        push_cast
        convert h' using 1
      have hIM := h2q3k1bs_readjob (d := d+1) (p := pRead) (pOp := pOp) (rows := rows) (i := j)
        (target := dst+(addr jj).val) (μ := σ.mem) (r := rr) (value := value jj)
        (Rd := fun out r'' => (∀ z, (z < fr ∨ fr+RW ≤ z) → out z = σ.mem z) ∧ rr ⊆ r'')
        hRead (hRd jj σ.mem rr hC hD) hw hSpace (by omega) (by omega) hSmall (hFit jj) (by omega)
      refine IEnds.call hIM ?_ ?_ ?_ (by omega) (by simp [Expr.cost]; omega) ?_
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · simp [Expr.Safe, h3]
        · simp [Expr.Safe, hloc]
        · simp [Expr.Safe, Limits.Addr, Expr.val, Op.eval, h0, h4, hloc, hmapval, abs_le]
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
      · simp [Expr.val, Op.eval, h0, h3, h4, hloc, hmapval]
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · simp [OracleNativeExpressionReads]
        · simp [OracleNativeExpressionReads]
        · simp [OracleNativeExpressionReads, Expr.val, Op.eval, h4, hloc]
          exact hD (rM j (by positivity) (by exact_mod_cast hj))
      · rintro ret μ' r'' ⟨rfl, out, r2, ⟨hF, hK⟩, rfl, rfl⟩
        have hin : ∀ z, dst ≤ z → z < dst+capLen → Outside dst capLen z → False := by
          intro z h1 h2 h3
          rcases h3 with h | h <;> omega
        refine ⟨by simp [hloc], ?_⟩
        refine ⟨by simp [h0], by simp [h1], by simp [h2], by simp [h3], by simp [h4], ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only
          intro k hk
          by_cases hkj : k = jj
          · subst hkj
            simp
          · have hkl : k.val < j := by
              have : k.val ≠ j := fun h => hkj (Fin.ext h)
              omega
            have hne : (addr k).val ≠ (addr jj).val := fun h => hkj (addr.injective (Fin.ext h))
            have := (addr k).isLt
            rw [Function.update_of_ne (by omega), hF _ (Or.inl (by omega))]
            exact hA k hkl
        · dsimp only
          intro j' hj'
          have hne : (addr jj) ≠ j' := hj' jj (by simp [jj])
          have hne' : (addr jj).val ≠ j'.val := fun h => hne (Fin.ext h)
          have := j'.isLt
          rw [Function.update_of_ne (by omega), hF _ (Or.inl (by omega))]
          exact hB j' (fun k hk => hj' k (by omega))
        · dsimp only
          intro z hz hzr
          have hne : z ≠ dst+(addr jj).val := by
            intro h; subst h; exact hin _ (by omega) (by omega) hz
          rw [Function.update_of_ne hne, hF z hzr]
          exact hC z hz hzr
        · exact hD.trans (hK.trans (Set.subset_insert _ _))
        · intro i hi hl
          exact Set.mem_insert_of_mem _ (hK (hE i hi hl))
    · rintro σ rr hloc ⟨h0, h1, h2, h3, h4, hA, hB, hC, hD, hE⟩
      exact ⟨hloc, h0, h1, h2, h3, h4, hA, hB, hC, hD, hE⟩
    · rintro j σ rr hj hloc ⟨h0, h1, h2, h3, h4, hA, hB, hC, hD, hE⟩
      refine ⟨by simp [Expr.Safe], by simp [Expr.val, h2], by simp [OracleNativeExpressionReads]⟩
    · simp [Expr.cost]
    · rintro σ rr ⟨hloc, h0, h1, h2, h3, h4, hA, hB, hC, hD, hE⟩
      refine IEnds.set (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads])
        (by
          simp [Expr.cost, fillTime]
          have : cnt*(1+(fuel+75)+7) ≤ cnt*(fuel+100) := Nat.mul_le_mul_left _ (by omega)
          omega) ?_
      refine ⟨by simp, ?_, ?_, hC, hD, hE⟩
      · intro i
        exact hA i (by omega)
      · intro j hj
        exact hB j (fun k hk hkj => hj ⟨k, hkj⟩)
    · simp [Expr.cost, fillTime]
      have : cnt*(1+(fuel+75)+7) ≤ cnt*(fuel+100) := Nat.mul_le_mul_left _ (by omega)
      omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bSdCanon` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, seed: the scatter loop gives the canonical stage-zero values

`h2q3k1bs_canon`: `h2q3k1bs_scatter` for `addr = rank ∘ encoding ∘ order`, `value = raw ∘ order`,
and the stage-zero value at every cell of the table (padding included).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2QT

noncomputable section

theorem h2q3k1bs_canon {lim : Limits} {P : Program}
    {d p pFill pRead pOp dst cnt rows mp fr RW fuel n : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {G : Type*} (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (order : Fin cnt ≃ (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))))
    (hp : P[p]? = some (selectorHighDictionarySeedScatterBody pFill pRead))
    (hFill : P[pFill]? = some fillBody)
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOp))
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hDst : dst+(∑ code, alignedMaskBlockSize sites cap code) ≤ fr) (hRows : rows+7*cnt ≤ fr)
    (hMap : mp+cnt ≤ fr) (hfr : fr+RW ≤ lim.space)
    (hDisjMap : Apart dst (∑ code, alignedMaskBlockSize sites cap code) mp cnt)
    (hDisjRows : Apart dst (∑ code, alignedMaskBlockSize sites cap code) rows (7*cnt))
    (hRank : ∀ i : Fin cnt, μ (mp+i.val) =
      ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
        (selectorHighDictionaryRawEncoding sites cap normal (order i))).val : ℤ))
    (hFit : ∀ i, |raw (order i)| ≤ lim.word)
    (rM : oracleLightDenseSpan r mp cnt)
    (rW : ∀ j : ℤ, 0 ≤ j → j < cnt → oracleLightDenseSpan r (rows+7*j) 7)
    (hRd : ∀ (i : Fin cnt) (mem : ℕ → ℤ) (r' : Set ℤ),
      (∀ z, Outside dst (∑ code, alignedMaskBlockSize sites cap code) z →
        (z < fr ∨ fr+RW ≤ z) → mem z = μ z) → r ⊆ r' →
      IMeets lim P pOp (d+2) ((List.range 7).map fun j => mem (rows+7*i.val+j)) mem r' fuel
        (fun ret out r'' => ret = raw (order i) ∧ ((∀ z, (z < fr ∨ fr+RW ≤ z) → out z = mem z) ∧
          r' ⊆ r''))) :
    IMeets lim P p d [(dst : ℤ), ((∑ code, alignedMaskBlockSize sites cap code : ℕ) : ℤ), cnt,
        rows, mp] μ r
      (fillTime (∑ code, alignedMaskBlockSize sites cap code)+cnt*(fuel+100)+40)
      (fun ret out r' => ret = 0 ∧
        (∀ j : Fin (∑ code, alignedMaskBlockSize sites cap code), out (dst+j.val) =
          selectorHighDictionaryStageValue sites cap normal raw 0
            ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j)) ∧
        (∀ z, Outside dst (∑ code, alignedMaskBlockSize sites cap code) z →
          (z < fr ∨ fr+RW ≤ z) → out z = μ z) ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' dst ((∑ code, alignedMaskBlockSize sites cap code : ℕ) : ℤ)) := by
  let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
  let addr : Fin cnt ↪ Fin (∑ code, alignedMaskBlockSize sites cap code) :=
    (order.toEmbedding.trans (selectorHighDictionaryRawEncoding sites cap normal)).trans
      rank.toEmbedding
  refine (h2q3k1bs_scatter addr (raw ∘ order) hp hFill hRead hDepth hSpace hSmall hDst hRows hMap hfr
    hDisjMap hDisjRows (fun i => hRank i) hFit rM rW hRd).mono le_rfl ?_
  rintro ret out r1 ⟨hRet, hWrite, hPad, hKeep, hr, hspan⟩
  refine ⟨hRet, ?_, hKeep, hr, hspan⟩
  have hOut := selectorHighDictionaryStageZeroTable_of_scatter sites cap normal raw
    (fun j => out (dst+j.val)) ?_ ?_
  · intro j
    rw [selectorHighDictionaryStageValue_zero]
    exact congrFun hOut j
  · intro w
    have hAt := hWrite (order.symm w)
    simpa [addr] using hAt
  · intro j hj
    apply hPad j
    rintro ⟨i, hi⟩
    apply hj
    exact ⟨order i, by simpa [addr] using congrArg rank.symm hi⟩

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

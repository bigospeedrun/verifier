import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Subadditive
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Instances.Real.Lemmas
import Submission.M29
import Submission.M4
import Submission.M5
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FoldedTrial` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

/-- The product of the query's two route ratios, after cancelling the
ordinary-site label factor common to the candidate and eligible lists. -/
noncomputable def alignedQueryRouteRatio (h b τ l d r j₀ : ℕ) : ℝ :=
  ((h.choose r : ℝ) * 4^r) /
    ((b.choose l : ℝ) * τ.choose d * 4^l * (τ-d).choose j₀ * 3^j₀)

theorem alignedQueryRouteRatio_cancel (N h b τ l d r j₀ j₁ : ℕ)
    (hj₁ : j₁ ≤ N-h) :
    ((h.choose r : ℝ) / ((b.choose l : ℝ) * τ.choose d)) *
      ((4^r * ((N-h).choose j₁ : ℝ) * 3^j₁) /
        (4^l * ((τ-d).choose j₀ : ℝ) * (N-h).choose j₁ * 3^(j₀+j₁))) =
      alignedQueryRouteRatio h b τ l d r j₀ := by
  have hc : ((N-h).choose j₁ : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj₁).ne'
  rw [alignedQueryRouteRatio, pow_add]
  rw [show 4^l * ((τ-d).choose j₀ : ℝ) * (N-h).choose j₁ * (3^j₀ * 3^j₁) =
      (4^l * ((τ-d).choose j₀ : ℝ) * 3^j₀) * ((N-h).choose j₁ * 3^j₁) by ring,
    div_mul_eq_div_div, ← mul_div_assoc]
  -- Combine the two denominators after cancellation.
  field_simp [hc]

open APSP.PriceCertificate in
/-- Finite upper bound for the logarithmic query-routing rate. The only
finite errors come from the denominator binomial coefficients. -/
theorem alignedQueryRouteRatio_log_le (h b τ l d r j₀ : ℕ)
    (hr : r ≤ h) (hl : l ≤ b) (hd : d ≤ τ) (hj : j₀ ≤ τ-d) :
    Real.log (alignedQueryRouteRatio h b τ l d r j₀) ≤
      selectionEntropy h r - selectionEntropy b l - selectionEntropy τ d -
        selectionEntropy (τ-d) j₀ + ((r : ℝ) - l) * Real.log 4 - (j₀ : ℝ) * Real.log 3 +
        Real.log ((b : ℝ) + 1) + Real.log ((τ : ℝ) + 1) +
          Real.log (((τ-d : ℕ) : ℝ) + 1) := by
  have hh : 0 < (h.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  have hb : 0 < (b.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hl
  have ht : 0 < (τ.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hd
  have hj' : 0 < ((τ-d).choose j₀ : ℝ) := by exact_mod_cast Nat.choose_pos hj
  rw [alignedQueryRouteRatio, Real.log_div (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  have hupper := (log_choose_entropy_bounds h r hr).2
  have hlowB := (log_choose_entropy_bounds b l hl).1
  have hlowT := (log_choose_entropy_bounds τ d hd).1
  have hlowJ := (log_choose_entropy_bounds (τ-d) j₀ hj).1
  change _ ≤ selectionEntropy h r at hupper
  change selectionEntropy b l - _ ≤ _ at hlowB
  change selectionEntropy τ d - _ ≤ _ at hlowT
  change selectionEntropy (τ-d) j₀ - _ ≤ _ at hlowJ
  rw [sub_mul]
  linarith

/-- The product of the base's two sampling ratios after the common
resolve-site and free-label factors have cancelled. -/
noncomputable def alignedBaseReplicationRatio (N h b τ d j₀ j₁ : ℕ) : ℝ :=
  (((N-b).choose d : ℝ) * (N-b-d).choose (j₀+j₁)) /
    ((τ.choose d : ℝ) * (τ-d).choose j₀ * (N-h).choose j₁)

theorem alignedBaseReplicationRatio_cancel (N h b τ l d j₀ j₁ : ℕ) (hl : l ≤ b) :
    (((b.choose l : ℝ) * (N-b).choose d) / ((b.choose l : ℝ) * τ.choose d)) *
      ((4^l * ((N-b-d).choose (j₀+j₁) : ℝ) * 3^(j₀+j₁)) /
        (4^l * ((τ-d).choose j₀ : ℝ) * (N-h).choose j₁ * 3^(j₀+j₁))) =
      alignedBaseReplicationRatio N h b τ d j₀ j₁ := by
  have hc : (b.choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hl).ne'
  unfold alignedBaseReplicationRatio
  field_simp [hc]

open APSP.PriceCertificate in
/-- Finite logarithmic bound on the base replication ratio. -/
theorem alignedBaseReplicationRatio_log_le (N h b τ d j₀ j₁ : ℕ)
    (hd : d ≤ N-b) (hj : j₀+j₁ ≤ N-b-d)
    (ht : d ≤ τ) (hj₀ : j₀ ≤ τ-d) (hj₁ : j₁ ≤ N-h) :
    Real.log (alignedBaseReplicationRatio N h b τ d j₀ j₁) ≤
      selectionEntropy (N-b) d + selectionEntropy (N-b-d) (j₀+j₁) -
        selectionEntropy τ d - selectionEntropy (τ-d) j₀ - selectionEntropy (N-h) j₁ +
        Real.log ((τ : ℝ) + 1) +
        Real.log (((τ-d : ℕ) : ℝ) + 1) + Real.log (((N-h : ℕ) : ℝ) + 1) := by
  have h1 : 0 < ((N-b).choose d : ℝ) := by exact_mod_cast Nat.choose_pos hd
  have h2 : 0 < ((N-b-d).choose (j₀+j₁) : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have h3 : 0 < (τ.choose d : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have h4 : 0 < ((τ-d).choose j₀ : ℝ) := by exact_mod_cast Nat.choose_pos hj₀
  have h5 : 0 < ((N-h).choose j₁ : ℝ) := by exact_mod_cast Nat.choose_pos hj₁
  rw [alignedBaseReplicationRatio, Real.log_div (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  have hhi1 := (log_choose_entropy_bounds (N-b) d hd).2
  have hhi2 := (log_choose_entropy_bounds (N-b-d) (j₀+j₁) hj).2
  have hlo1 := (log_choose_entropy_bounds τ d ht).1
  have hlo2 := (log_choose_entropy_bounds (τ-d) j₀ hj₀).1
  have hlo3 := (log_choose_entropy_bounds (N-h) j₁ hj₁).1
  change _ ≤ selectionEntropy (N-b) d at hhi1
  change _ ≤ selectionEntropy (N-b-d) (j₀+j₁) at hhi2
  change selectionEntropy τ d - _ ≤ _ at hlo1
  change selectionEntropy (τ-d) j₀ - _ ≤ _ at hlo2
  change selectionEntropy (N-h) j₁ - _ ≤ _ at hlo3
  linarith

/-- Label compression reduces the logarithmic replication factor by
`d * log 4` for a block hiding `d` ordinary sites. -/
theorem alignedBaseReplicationRatio_compressed_log (N h b τ d j₀ j₁ : ℕ)
    (hd : d ≤ N-b) (hj : j₀+j₁ ≤ N-b-d)
    (ht : d ≤ τ) (hj₀ : j₀ ≤ τ-d) (hj₁ : j₁ ≤ N-h) :
    Real.log (alignedBaseReplicationRatio N h b τ d j₀ j₁ / 4^d) =
      Real.log (alignedBaseReplicationRatio N h b τ d j₀ j₁) - (d : ℝ) * Real.log 4 := by
  have h1 : 0 < ((N-b).choose d : ℝ) := by exact_mod_cast Nat.choose_pos hd
  have h2 : 0 < ((N-b-d).choose (j₀+j₁) : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have h3 : 0 < (τ.choose d : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have h4 : 0 < ((τ-d).choose j₀ : ℝ) := by exact_mod_cast Nat.choose_pos hj₀
  have h5 : 0 < ((N-h).choose j₁ : ℝ) := by exact_mod_cast Nat.choose_pos hj₁
  have h : alignedBaseReplicationRatio N h b τ d j₀ j₁ ≠ 0 := by
    unfold alignedBaseReplicationRatio
    positivity
  rw [Real.log_div h (by positivity), Real.log_pow]

open APSP.PriceCertificate in
/-- The compressed group polynomial is bounded by its three selection
entropy terms and the three-way alternative labels at changed sites. -/
theorem alignedCompressedOwnerGroup_log_bound (N o l d j : ℕ)
    (hd : d ≤ o) (hl : l ≤ N-o) (hj : j ≤ N-o-l) :
    Real.log ((o.choose d : ℝ) * (N-o).choose l * (N-o-l).choose j * 3^j) ≤
      selectionEntropy o d + selectionEntropy (N-o) l + selectionEntropy (N-o-l) j +
        (j : ℝ) * Real.log 3 := by
  have h1 : 0 < (o.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hd
  have h2 : 0 < ((N-o).choose l : ℝ) := by exact_mod_cast Nat.choose_pos hl
  have h3 : 0 < ((N-o-l).choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hu1 := (log_choose_entropy_bounds o d hd).2
  have hu2 := (log_choose_entropy_bounds (N-o) l hl).2
  have hu3 := (log_choose_entropy_bounds (N-o-l) j hj).2
  change _ ≤ selectionEntropy o d at hu1
  change _ ≤ selectionEntropy (N-o) l at hu2
  change _ ≤ selectionEntropy (N-o-l) j at hu3
  linarith

/-- Exact rational sampling rate for a uniform lower bound on hit-list size. -/
def alignedUniformSampleRate (eligible margin : ℕ) : ℚ :=
  min 1 ((margin : ℚ) / eligible)

def alignedUniformSampleBound (eligible margin size : ℕ) : ℕ :=
  2 * (⌈alignedUniformSampleRate eligible margin * (size : ℚ)⌉₊ + margin)

/-- Natural-number threshold used when the full-catalog branch has been bypassed. -/
def alignedUniformSampleBoundInteger (eligible margin size : ℕ) : ℕ :=
  2 * ((margin * size) ⌈/⌉ eligible + margin)

theorem alignedUniformSampleBoundInteger_eq (eligible margin size : ℕ)
    (h : margin < eligible) :
    alignedUniformSampleBoundInteger eligible margin size =
      alignedUniformSampleBound eligible margin size := by
  have hel : 0 < eligible := by omega
  have helQ : (0 : ℚ) < eligible := by exact_mod_cast hel
  have rate : (margin : ℚ) / eligible ≤ 1 := by
    apply (div_le_iff₀ helQ).mpr
    simpa using (show (margin : ℚ) ≤ eligible by exact_mod_cast h.le)
  unfold alignedUniformSampleBoundInteger alignedUniformSampleBound alignedUniformSampleRate
  rw [min_eq_right rate, div_mul_eq_mul_div, ← Nat.cast_mul]
  congr 2
  apply eq_of_forall_ge_iff
  intro k
  rw [ceilDiv_le_iff_le_smul hel, Nat.ceil_le, div_le_iff₀ helQ]
  change margin * size ≤ eligible * k ↔ _
  rw [mul_comm (k : ℚ)]
  exact_mod_cast (Iff.rfl : margin * size ≤ eligible * k ↔ margin * size ≤ eligible * k)

/-- The integer list threshold is a logarithmic factor times the ratio of
the unsampled list size to the coverage denominator. -/
theorem alignedUniformSampleBound_le_ratio (eligible margin size : ℕ)
    (hel : 0 < eligible) (hm : 0 < margin) (hs : eligible ≤ size) :
    (alignedUniformSampleBound eligible margin size : ℚ) ≤
      6 * (margin : ℚ) * ((size : ℚ) / eligible) := by
  let rate := alignedUniformSampleRate eligible margin
  have heR : (0 : ℚ) < eligible := by exact_mod_cast hel
  have hmR : (1 : ℚ) ≤ margin := by exact_mod_cast hm
  have hsR : (eligible : ℚ) ≤ size := by exact_mod_cast hs
  have hratio : (1 : ℚ) ≤ (size : ℚ) / eligible := by
    apply (le_div_iff₀ heR).mpr
    simpa using hsR
  have hp₀ : 0 ≤ rate := by unfold rate alignedUniformSampleRate; positivity
  have hp : rate ≤ (margin : ℚ) / eligible := min_le_right _ _
  have hc := Nat.ceil_lt_add_one (mul_nonneg hp₀ (Nat.cast_nonneg (α := ℚ) size))
  have hprod := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℚ) size)
  have heq : (margin : ℚ) / eligible * size = (margin : ℚ) * ((size : ℚ) / eligible) := by
    ring
  rw [heq] at hprod
  have hmargin := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg (α := ℚ) margin)
  rw [mul_one] at hmargin
  change ((2 * (⌈rate * (size : ℚ)⌉₊ + margin) : ℕ) : ℚ) ≤ _
  push_cast
  linarith

/-- A complete local route pays the product of its two sampling ratios. -/
theorem alignedTwoStageRoute_le_sampling_ratios {M L : Type*} [DecidableEq M] [DecidableEq L]
    (sampleMasks routeMasks : Finset M) (sampleLabels routeLabels : M → Finset L)
    (E₀ E₁ margin maskSize labelSize : ℕ)
    (hE₀ : 0 < E₀) (hE₁ : 0 < E₁) (hm : 0 < margin)
    (hsize₀ : E₀ ≤ maskSize) (hsize₁ : E₁ ≤ labelSize)
    (hmask : (sampleMasks ∩ routeMasks).card ≤ alignedUniformSampleBound E₀ margin maskSize)
    (hlabel : ∀ m ∈ sampleMasks ∩ routeMasks,
      (sampleLabels m ∩ routeLabels m).card ≤ alignedUniformSampleBound E₁ margin labelSize) :
    (((sampleMasks ∩ routeMasks).sigma (fun m => sampleLabels m ∩ routeLabels m)).card : ℚ) ≤
      (6 * (margin : ℚ))^2 * ((maskSize : ℚ) / E₀) * ((labelSize : ℚ) / E₁) := by
  have hroute := alignedTwoStageRoute_card_le sampleMasks routeMasks sampleLabels routeLabels _ _
    hmask hlabel
  calc
    _ ≤ (alignedUniformSampleBound E₀ margin maskSize : ℚ) *
        (alignedUniformSampleBound E₁ margin labelSize : ℚ) := by exact_mod_cast hroute
    _ ≤ (6 * (margin : ℚ) * ((maskSize : ℚ) / E₀)) *
        (6 * (margin : ℚ) * ((labelSize : ℚ) / E₁)) := by
      exact mul_le_mul (alignedUniformSampleBound_le_ratio _ _ _ hE₀ hm hsize₀)
        (alignedUniformSampleBound_le_ratio _ _ _ hE₁ hm hsize₁) (by positivity) (by positivity)
    _ = _ := by ring

/-- The block product pays the product of the local sampling ratios and
the stated finite margin factors. -/
theorem alignedBlockRoute_le_sampling_ratios {B : Type*} [Fintype B] [DecidableEq B]
    {G : B → Type*} [∀ b, DecidableEq (G b)]
    (routes : ∀ b, Finset (G b)) (margin maskSize labelSize E₀ E₁ : B → ℕ)
    (h : ∀ b, ((routes b).card : ℚ) ≤
      (6 * (margin b : ℚ))^2 * ((maskSize b : ℚ) / E₀ b) * ((labelSize b : ℚ) / E₁ b)) :
    ((Fintype.piFinset routes).card : ℚ) ≤
      (∏ b, (6 * (margin b : ℚ))^2) *
        (∏ b, (maskSize b : ℚ) / E₀ b) * (∏ b, (labelSize b : ℚ) / E₁ b) := by
  rw [Fintype.card_piFinset, Nat.cast_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => by positivity) (fun b _ => h b)

def alignedUniformSample {C E : Type*} [DecidableEq C] (events : Finset E)
    (cover : E → Bool) (members : E → Finset C) (schedule : List C)
    (eligible margin : ℕ) : Finset C :=
  if eligible ≤ margin then schedule.toFinset else
    alignedSampleChoices events (alignedUniformSampleRate eligible margin) (fun _ _ => 1)
      (alignedCoverCapTake cover members) schedule
      (alignedCoverCapWeight cover (fun e =>
        alignedUniformSampleBound eligible margin (schedule.toFinset ∩ members e).card))

/-- Run the integer sampler using an explicit event indexing. The
full-catalog branch handles sampling rates of one. -/
def alignedUniformSampleIndexed {C E : Type*} [DecidableEq C] {n : ℕ}
    (events : Finset E) (index : Fin n ≃ ↥events)
    (cover : E → Bool) (members : E → Finset C) (schedule : List C)
    (unique : schedule.Nodup) (eligible margin : ℕ) : Finset C :=
  if eligible ≤ margin then ⟨schedule, unique⟩ else
    let candidates := schedule.toFinset
    let eventData := Vector.ofFn fun i : Fin n => (cover (index i).val, members (index i).val)
    let bounds := Vector.ofFn fun i : Fin n =>
      let event := eventData.get i
      if event.1 then 0 else
        alignedUniformSampleBoundInteger eligible margin (candidates ∩ event.2).card
    let take (i : Fin n) (c : C) : ℕ :=
      let event := eventData.get i
      if c ∈ event.2 then (if event.1 then 0 else 2) else 1
    alignedSampleChoicesInteger eligible margin (Finset.univ.sup bounds.get)
      take schedule unique bounds.get (fun _ => 1)

theorem alignedUniformSampleIndexed_correct {C E : Type*} [DecidableEq C] {n : ℕ}
    (events : Finset E) (index : Fin n ≃ ↥events)
    (cover : E → Bool) (members : E → Finset C) (schedule : List C)
    (unique : schedule.Nodup) (eligible margin : ℕ) :
    alignedUniformSampleIndexed events index cover members schedule unique eligible margin =
      alignedUniformSample events cover members schedule eligible margin := by
  unfold alignedUniformSampleIndexed alignedUniformSample
  split
  · exact List.toFinset_eq unique
  · rename_i large
    have hlt : margin < eligible := Nat.lt_of_not_ge large
    have hel : (0 : ℚ) < eligible := by exact_mod_cast (show 0 < eligible by omega)
    have hrate : (margin : ℚ) / eligible ≤ 1 := by
      apply (div_le_iff₀ hel).mpr
      simpa using (show (margin : ℚ) ≤ eligible by exact_mod_cast hlt.le)
    dsimp only
    rw [alignedSampleChoicesInteger_correct _ _ _ _ hlt _ unique _ _
      (fun i => Finset.le_sup (Finset.mem_univ i))]
    unfold alignedUniformSampleRate
    rw [min_eq_right hrate]
    rw [← alignedSampleChoices_reindex events index]
    congr 1
    · funext i c
      by_cases hc : c ∈ members (index i).val <;> cases hcover : cover (index i).val <;>
        simp [alignedVector_get_ofFn, alignedCoverCapTake, hc, hcover]
    · funext i
      cases hcover : cover (index i).val <;>
        simp [alignedVector_get_ofFn, alignedCoverCapWeight, hcover,
          alignedUniformSampleBoundInteger_eq _ _ _ hlt]

/-- Compute candidate membership directly from an event predicate. -/
def alignedUniformSampleIndexedUsing {C E : Type*} [DecidableEq C] {n : ℕ}
    (events : Finset E) (index : Fin n ≃ ↥events)
    (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit] (schedule : List C)
    (unique : schedule.Nodup) (eligible margin : ℕ) : Finset C :=
  if eligible ≤ margin then ⟨schedule, unique⟩ else
    let eventData := Vector.ofFn fun i : Fin n => (index i).val
    let bounds := Vector.ofFn fun i : Fin n =>
      let event := eventData.get i
      if cover event then 0 else
        alignedUniformSampleBoundInteger eligible margin (schedule.countP fun c => decide (hit event c))
    let take (i : Fin n) (c : C) : ℕ :=
      let event := eventData.get i
      if hit event c then (if cover event then 0 else 2) else 1
    alignedSampleChoicesInteger eligible margin (Finset.univ.sup bounds.get)
      take schedule unique bounds.get (fun _ => 1)

theorem alignedUniformSampleIndexedUsing_correct {C E : Type*} [DecidableEq C] {n : ℕ}
    (events : Finset E) (index : Fin n ≃ ↥events)
    (cover : E → Bool) (hit : E → C → Prop) (decideHit : DecidableRel hit)
    (members : E → Finset C) (agrees : ∀ e c, hit e c ↔ c ∈ members e)
    (schedule : List C) (unique : schedule.Nodup) (eligible margin : ℕ) :
    @alignedUniformSampleIndexedUsing C E _ n events index cover hit decideHit schedule unique eligible margin =
      alignedUniformSample events cover members schedule eligible margin := by
  letI := decideHit
  unfold alignedUniformSampleIndexedUsing alignedUniformSample
  split
  · exact List.toFinset_eq unique
  · rename_i large
    have hlt : margin < eligible := Nat.lt_of_not_ge large
    have hel : (0 : ℚ) < eligible := by exact_mod_cast (show 0 < eligible by omega)
    have hrate : (margin : ℚ) / eligible ≤ 1 := by
      apply (div_le_iff₀ hel).mpr
      simpa using (show (margin : ℚ) ≤ eligible by exact_mod_cast hlt.le)
    dsimp only
    rw [alignedSampleChoicesInteger_correct _ _ _ _ hlt _ unique _ _
      (fun i => Finset.le_sup (Finset.mem_univ i))]
    unfold alignedUniformSampleRate
    rw [min_eq_right hrate]
    rw [← alignedSampleChoices_reindex events index]
    congr 1
    · funext i c
      by_cases hc : c ∈ members (index i).val <;> cases hcover : cover (index i).val <;>
        simp [alignedVector_get_ofFn, alignedCoverCapTake, agrees, hc, hcover]
    · funext i
      have hfilter : schedule.toFinset.filter (hit (index i).val) =
          schedule.toFinset ∩ members (index i).val := by
        ext c
        simp [agrees]
      have hcount : (schedule.countP fun c => decide (hit (index i).val c)) =
          (schedule.toFinset ∩ members (index i).val).card := by
        rw [← hfilter]
        exact (unique.card_eq_countP (P := hit (index i).val)).symm
      cases hcover : cover (index i).val <;>
        simp [alignedVector_get_ofFn, alignedCoverCapWeight, hcover,
          hcount, alignedUniformSampleBoundInteger_eq _ _ _ hlt]

/-- Sort the finite event set once to index its cached potential terms. -/
def alignedSamplingEventIndex {E : Type*} [LinearOrder E] (events : Finset E) :
    Fin events.card ≃ ↥events :=
  let entries := events.sort.toArray
  let specification := (events.orderIsoOfFin rfl).toEquiv
  let read (i : Fin events.card) : ↥events :=
    ⟨entries[i.val]'(by simpa [entries, Finset.length_sort] using i.isLt), by
      have h := List.get_mem events.sort ⟨i.val, by simpa [Finset.length_sort] using i.isLt⟩
      simpa only [entries, List.getElem_toArray, List.get_eq_getElem] using
        (events.mem_sort (· ≤ ·)).mp h⟩
  have same (i : Fin events.card) : read i = specification i := by
    apply Subtype.ext
    simp [read, entries, specification, Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
  { toFun := read
    invFun := specification.symm
    left_inv := fun i => (congrArg specification.symm (same i)).trans (specification.symm_apply_apply i)
    right_inv := fun e => (same (specification.symm e)).trans (specification.apply_symm_apply e) }

def alignedUniformSampleOrdered {C E : Type*} [DecidableEq C] [LinearOrder E]
    (events : Finset E) (cover : E → Bool) (members : E → Finset C)
    (schedule : List C) (eligible margin : ℕ) : Finset C :=
  if unique : schedule.Nodup then
    alignedUniformSampleIndexed events (alignedSamplingEventIndex events)
      cover members schedule unique eligible margin
  else alignedUniformSample events cover members schedule eligible margin

theorem alignedUniformSampleOrdered_eq {C E : Type*} [DecidableEq C] [LinearOrder E]
    (events : Finset E) (cover : E → Bool) (members : E → Finset C)
    (schedule : List C) (eligible margin : ℕ) :
    alignedUniformSampleOrdered events cover members schedule eligible margin =
      alignedUniformSample events cover members schedule eligible margin := by
  unfold alignedUniformSampleOrdered
  split
  · rename_i h
    exact alignedUniformSampleIndexed_correct events _ cover members schedule h eligible margin
  · rfl

/-- Count conditional-potential visits for the uniform sampler, including
the full-catalog branch in which no potentials are evaluated. -/
def alignedUniformSampleCounted {C E : Type*} [DecidableEq C] (events : Finset E)
    (cover : E → Bool) (members : E → Finset C) (schedule : List C)
    (eligible margin : ℕ) : Finset C × ℕ :=
  if eligible ≤ margin then (schedule.toFinset, 0) else
    alignedSampleChoicesCounted events (alignedUniformSampleRate eligible margin) (fun _ _ => 1)
      (alignedCoverCapTake cover members) schedule
      (alignedCoverCapWeight cover (fun e =>
        alignedUniformSampleBound eligible margin (schedule.toFinset ∩ members e).card))

theorem alignedUniformSampleCounted_correct {C E : Type*} [DecidableEq C] (events : Finset E)
    (cover : E → Bool) (members : E → Finset C) (schedule : List C)
    (eligible margin : ℕ) :
    (alignedUniformSampleCounted events cover members schedule eligible margin).1 =
      alignedUniformSample events cover members schedule eligible margin ∧
    (alignedUniformSampleCounted events cover members schedule eligible margin).2 ≤
      2 * events.card * schedule.length ^ 2 := by
  by_cases small : eligible ≤ margin
  · simp [alignedUniformSampleCounted, alignedUniformSample, small]
  · simpa only [alignedUniformSampleCounted, alignedUniformSample, if_neg small] using
      alignedSampleChoicesCounted_correct events (alignedUniformSampleRate eligible margin)
        (fun _ _ => 1) (alignedCoverCapTake cover members) schedule
        (alignedCoverCapWeight cover (fun e =>
          alignedUniformSampleBound eligible margin (schedule.toFinset ∩ members e).card))

/-- A common exponential margin suffices for all hit and list-cap events. -/
theorem alignedCoverCap_initial_lt_one {C E : Type*} [DecidableEq C]
    (candidates : Finset C) (events : Finset E)
    (cover : E → Bool) (members : E → Finset C) (bound : E → ℕ)
    (p : ℚ) (hp₀ : 0 ≤ p) (hp : p ≤ 1) (margin : ℝ)
    (hcard : (events.card : ℝ) < Real.exp margin)
    (hhit : ∀ e ∈ events, cover e = true →
      margin ≤ (p : ℝ) * (candidates ∩ members e).card)
    (hcap : ∀ e ∈ events, cover e = false →
      (p : ℝ) * (candidates ∩ members e).card + margin ≤ (bound e : ℝ) / 2) :
    alignedSamplingPotential candidates events p (fun _ _ => 1)
      (alignedCoverCapTake cover members) (alignedCoverCapWeight cover bound) < 1 := by
  rw [alignedCoverCap_initial_eq]
  have hreal (e : E) (he : e ∈ events) :
      ((if cover e then (1-p) ^ (candidates ∩ members e).card
        else (1+p) ^ (candidates ∩ members e).card / (2 : ℚ) ^ bound e : ℚ) : ℝ) ≤
        Real.exp (-margin) := by
    let m := (candidates ∩ members e).card
    have hpR : (p : ℝ) ≤ 1 := by exact_mod_cast hp
    by_cases hc : cover e = true
    · rw [if_pos hc]
      push_cast
      change (1-(p : ℝ))^m ≤ _
      calc
        _ ≤ (Real.exp (-(p : ℝ)))^m :=
          pow_le_pow_left₀ (sub_nonneg.mpr hpR)
            (by linarith [Real.add_one_le_exp (-(p : ℝ))]) _
        _ = Real.exp (-(p : ℝ) * m) := by rw [← Real.exp_nat_mul, mul_comm]
        _ ≤ _ := Real.exp_le_exp.mpr (by have h := hhit e he hc; dsimp [m]; linarith)
    · have hf : cover e = false := Bool.eq_false_iff.mpr hc
      rw [if_neg hc]
      push_cast
      change (1+(p : ℝ))^m / (2 : ℝ)^bound e ≤ _
      have hp₀R : 0 ≤ (p : ℝ) := by exact_mod_cast hp₀
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ ≤ (Real.exp (p : ℝ))^m :=
          pow_le_pow_left₀ (by positivity)
            (by simpa [add_comm] using Real.add_one_le_exp (p : ℝ)) _
        _ = Real.exp ((p : ℝ) * m) := by rw [← Real.exp_nat_mul, mul_comm]
        _ ≤ Real.exp (-margin) * Real.exp ((bound e : ℝ) * Real.log 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h := hcap e he hf
          have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hb := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (bound e) : 0 ≤ (bound e : ℝ))
          dsimp [m]
          linarith
        _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have ht :
      (∑ e ∈ events, ((if cover e then (1-p) ^ (candidates ∩ members e).card
        else (1+p) ^ (candidates ∩ members e).card / (2 : ℚ) ^ bound e : ℚ) : ℝ)) < 1 := by
    calc
      _ ≤ ∑ _e ∈ events, Real.exp (-margin) := Finset.sum_le_sum hreal
      _ = (events.card : ℝ) * Real.exp (-margin) := by simp
      _ < 1 := by
        simpa [← Real.exp_add] using mul_lt_mul_of_pos_right hcard (Real.exp_pos (-margin))
  exact_mod_cast ht

/-- Deterministic sampling for a family of incidence lists with common
coverage denominator `eligible`. The cap is at most twice the rounded
expected size plus twice the common margin. -/
theorem alignedCoverCap_sample_uniform {C E : Type*} [DecidableEq C]
    (events : Finset E) (cover : E → Bool) (members : E → Finset C)
    (schedule : List C) (hs : schedule.Nodup) (eligible margin : ℕ)
    (hel : 0 < eligible) (hmargin : 0 < margin)
    (hcard : (events.card : ℝ) < Real.exp margin)
    (hhit : ∀ e ∈ events, cover e = true → eligible ≤ (schedule.toFinset ∩ members e).card) :
    let rate : ℚ := min 1 ((margin : ℚ) / eligible)
    let bound := fun e => 2 * (⌈rate * ((schedule.toFinset ∩ members e).card : ℚ)⌉₊ + margin)
    let sample := if eligible ≤ margin then schedule.toFinset else
      alignedSampleChoices events rate (fun _ _ => 1) (alignedCoverCapTake cover members)
        schedule (alignedCoverCapWeight cover bound)
    sample ⊆ schedule.toFinset ∧
      ∀ e ∈ events, (cover e = true → (sample ∩ members e).Nonempty) ∧
        (cover e = false → (sample ∩ members e).card < bound e) := by
  dsimp only
  split
  · rename_i hsmall
    have hr : min 1 ((margin : ℚ) / eligible) = 1 := by
      apply min_eq_left
      apply (le_div_iff₀ (by exact_mod_cast hel)).mpr
      simpa using (show (eligible : ℚ) ≤ margin by exact_mod_cast hsmall)
    rw [hr]
    refine ⟨Finset.Subset.rfl, ?_⟩
    intro e he
    constructor
    · intro hc
      exact Finset.card_pos.mp (hel.trans_le (hhit e he hc))
    · intro _
      rw [one_mul, Nat.ceil_natCast]
      omega
  · rename_i hn
    let rate : ℚ := min 1 ((margin : ℚ) / eligible)
    let bound := fun e => 2 * (⌈rate * ((schedule.toFinset ∩ members e).card : ℚ)⌉₊ + margin)
    have hr : rate = (margin : ℚ) / eligible := by
      apply min_eq_right
      apply (div_le_iff₀ (by exact_mod_cast hel)).mpr
      simpa using (show (margin : ℚ) ≤ eligible by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hn)))
    have hr₀ : 0 ≤ rate := by rw [hr]; positivity
    have hr₁ : rate ≤ 1 := min_le_left _ _
    have hpot := alignedCoverCap_initial_lt_one schedule.toFinset events cover members bound
      rate hr₀ hr₁ margin hcard (by
        intro e he hc
        have h := hhit e he hc
        rw [hr]
        push_cast
        have hm : (eligible : ℝ) ≤ (schedule.toFinset ∩ members e).card := by exact_mod_cast h
        have hpos : 0 < (eligible : ℝ) := by exact_mod_cast hel
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) (by
        intro e _ _
        have h := Nat.le_ceil (rate * ((schedule.toFinset ∩ members e).card : ℚ))
        have hR : (rate : ℝ) * (schedule.toFinset ∩ members e).card ≤
            (⌈rate * ((schedule.toFinset ∩ members e).card : ℚ)⌉₊ : ℝ) := by exact_mod_cast h
        dsimp [bound]
        push_cast
        linarith)
    refine ⟨alignedSampleChoices_subset _ _ _ _ _ _ , ?_⟩
    exact alignedCoverCap_sample_correct events cover members bound rate hr₀ hr₁ schedule hs hpot

open Classical in
/-- Instantiate the first sampling layer with incident pairs of private
masks. The second family supplies the base and query lists to cap. -/
theorem alignedOwnerMaskSample_correct {I K : Type*} [Fintype I] [DecidableEq I]
    (incidences : Finset (Finset I × Finset I)) (limits : Finset K)
    (lists : K → Finset (Finset I))
    (schedule : List (Finset I)) (hs : schedule.Nodup) (hall : schedule.toFinset = Finset.univ)
    (b τ l d margin : ℕ) (hmargin : 0 < margin)
    (hprof : ∀ pair ∈ incidences, pair.2 ⊆ pair.1 ∧ pair.2.card = b ∧ pair.1.card - b = τ)
    (hel : 0 < b.choose l * τ.choose d)
    (hcard : ((incidences.card + limits.card : ℕ) : ℝ) < Real.exp margin) :
    let masks := fun pair : Finset I × Finset I =>
      Finset.univ.filter (fun m => AlignedOwnerMaskEligible pair.1 pair.2 m l d)
    let events := incidences.disjSum limits
    let cover := Sum.elim (fun _ => true) (fun _ => false)
    let members := Sum.elim masks lists
    let sample := alignedUniformSample events cover members schedule (b.choose l * τ.choose d) margin
    (∀ pair ∈ incidences, (sample ∩ masks pair).Nonempty) ∧
      (∀ k ∈ limits, (sample ∩ lists k).card <
        alignedUniformSampleBound (b.choose l * τ.choose d) margin (lists k).card) := by
  dsimp only
  let masks := fun pair : Finset I × Finset I =>
    Finset.univ.filter (fun m => AlignedOwnerMaskEligible pair.1 pair.2 m l d)
  let events := incidences.disjSum limits
  let cover := Sum.elim (fun _ : Finset I × Finset I => true) (fun _ : K => false)
  let members := Sum.elim masks lists
  have hh : ∀ e ∈ events, cover e = true →
      b.choose l * τ.choose d ≤ (schedule.toFinset ∩ members e).card := by
    intro e he hc
    cases e with
    | inl pair =>
      obtain ⟨hsub, hb, ht⟩ := hprof pair (by simpa [events] using he)
      have hcount := alignedOwnerMaskEligible_card pair.1 pair.2 hsub l d
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hb, ht] at hcount
      simpa [members, masks, hall] using hcount.ge
    | inr k => contradiction
  have hk : (events.card : ℝ) < Real.exp margin := by simpa [events] using hcard
  have hr := (alignedCoverCap_sample_uniform events cover members schedule hs
    (b.choose l * τ.choose d) margin hel hmargin hk hh).2
  change ∀ e ∈ events, _ at hr
  constructor
  · intro pair hp
    exact (hr (Sum.inl pair) (by simpa [events] using hp)).1 rfl
  · intro k hk
    have h := (hr (Sum.inr k) (by simpa [events] using hk)).2 rfl
    simpa [alignedUniformSample, alignedUniformSampleBound, alignedUniformSampleRate,
      members, cover, hall] using h

/-- Enumerate only the labelings of the given private mask. The ranks
range over four labels per ordinary coordinate. -/
def alignedOwnerLabelSchedule {I : Type*} [Fintype I] [LinearOrder I]
    (mask : Finset I) : List (I → Option (Bool × Bool)) :=
  let coords := ((maskᶜ : Finset I).orderIsoOfFin rfl).toEquiv
  let rank := (Equiv.arrowCongr coords.symm (Equiv.refl (Bool × Bool))).trans
    (alignedLabelRank (maskᶜ : Finset I).card)
  (List.finRange (4 ^ (maskᶜ : Finset I).card)).map
    (fun i => ((alignedOwnerFixedMaskEquiv mask).symm (rank.symm i)).val)

theorem alignedOwnerLabelSchedule_length {I : Type*} [Fintype I] [LinearOrder I]
    (mask : Finset I) :
    (alignedOwnerLabelSchedule mask).length = 4 ^ (Fintype.card I - mask.card) := by
  simp [alignedOwnerLabelSchedule, Finset.card_compl]

theorem alignedOwnerLabelSchedule_nodup {I : Type*} [Fintype I] [LinearOrder I]
    (mask : Finset I) : (alignedOwnerLabelSchedule mask).Nodup := by
  unfold alignedOwnerLabelSchedule
  dsimp only
  apply List.Nodup.map _ (List.nodup_finRange _)
  intro a b h
  apply Equiv.injective _
  apply (alignedOwnerFixedMaskEquiv mask).symm.injective
  exact Subtype.ext h

theorem alignedOwnerLabelSchedule_mem {I : Type*} [Fintype I] [LinearOrder I]
    (mask : Finset I) (word : I → Option (Bool × Bool)) :
    word ∈ alignedOwnerLabelSchedule mask ↔ alignedBasePrivateSites word = mask := by
  unfold alignedOwnerLabelSchedule
  dsimp only
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ((alignedOwnerFixedMaskEquiv mask).symm _).property
  · intro h
    apply List.mem_map.mpr
    let w : {word // alignedBasePrivateSites word = mask} := ⟨word,h⟩
    let rank := (Equiv.arrowCongr ((maskᶜ : Finset I).orderIsoOfFin rfl).toEquiv.symm
      (Equiv.refl (Bool × Bool))).trans (alignedLabelRank (maskᶜ : Finset I).card)
    refine ⟨rank ((alignedOwnerFixedMaskEquiv mask) w), List.mem_finRange _, ?_⟩
    have he := rank.symm_apply_apply ((alignedOwnerFixedMaskEquiv mask) w)
    exact congrArg Subtype.val ((congrArg (alignedOwnerFixedMaskEquiv mask).symm he).trans
      ((alignedOwnerFixedMaskEquiv mask).symm_apply_apply w))

open Classical in
/-- At any sampled mask, apply the same deterministic rule to its owner
labelings using the verified second-layer denominator. -/
theorem alignedOwnerLabelSample_correct {I K : Type*} [Fintype I] [DecidableEq I]
    (incidences : Finset ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool))))
    (limits : Finset K) (lists : K → Finset (I → Option (Bool × Bool)))
    (schedule : List (I → Option (Bool × Bool))) (hs : schedule.Nodup)
    (mask : Finset I)
    (hall : ∀ w, w ∈ schedule ↔ alignedBasePrivateSites w = mask)
    (hlimits : ∀ k ∈ limits, lists k ⊆ schedule.toFinset)
    (h τ l d j₀ j₁ margin : ℕ) (hmargin : 0 < margin)
    (hprof : ∀ pair ∈ incidences, AlignedDescends pair.1 pair.2 ∧
      (alignedBasePrivateSites pair.1).card = h ∧
      (alignedBasePrivateSites pair.1).card - (alignedBasePrivateSites pair.2).card = τ ∧
      AlignedOwnerMaskEligible (alignedBasePrivateSites pair.1)
        (alignedBasePrivateSites pair.2) mask l d)
    (hel : 0 < 4 ^ l * ((τ - d).choose j₀ * (Fintype.card I - h).choose j₁) * 3 ^ (j₀ + j₁))
    (hcard : ((incidences.card + limits.card : ℕ) : ℝ) < Real.exp margin) :
    let eligible := 4 ^ l * ((τ - d).choose j₀ * (Fintype.card I - h).choose j₁) * 3 ^ (j₀ + j₁)
    let labels := fun pair : (I → Option (Bool × Bool)) × (I → Option (Bool × Bool)) =>
      Finset.univ.filter (fun w => alignedBasePrivateSites w = mask ∧
        (alignedOwnerRelabelSites pair.1 w pair.2 true).card = j₀ ∧
        (alignedOwnerRelabelSites pair.1 w pair.2 false).card = j₁)
    let events := incidences.disjSum limits
    let cover := Sum.elim (fun _ => true) (fun _ => false)
    let members := Sum.elim labels lists
    let sample := alignedUniformSample events cover members schedule eligible margin
    (∀ pair ∈ incidences, (sample ∩ labels pair).Nonempty) ∧
      (∀ k ∈ limits, (sample ∩ lists k).card < alignedUniformSampleBound eligible margin (lists k).card) := by
  dsimp only
  let eligible := 4 ^ l * ((τ - d).choose j₀ * (Fintype.card I - h).choose j₁) * 3 ^ (j₀ + j₁)
  let labels := fun pair : (I → Option (Bool × Bool)) × (I → Option (Bool × Bool)) =>
    Finset.univ.filter (fun w => alignedBasePrivateSites w = mask ∧
      (alignedOwnerRelabelSites pair.1 w pair.2 true).card = j₀ ∧
      (alignedOwnerRelabelSites pair.1 w pair.2 false).card = j₁)
  let events := incidences.disjSum limits
  let cover := Sum.elim (fun _ : (I → Option (Bool × Bool)) × (I → Option (Bool × Bool)) => true)
    (fun _ : K => false)
  let members := Sum.elim labels lists
  have hh : ∀ e ∈ events, cover e = true → eligible ≤ (schedule.toFinset ∩ members e).card := by
    intro e he hc
    cases e with
    | inl pair =>
      obtain ⟨hdesc, hp, ht, hm⟩ := hprof pair (by simpa [events] using he)
      have hcount := alignedOwnerEligibleLabels_card pair.1 pair.2 mask l d j₀ j₁ hdesc hm
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ht, hp] at hcount
      have hsub : labels pair ⊆ schedule.toFinset := by
        intro w hw
        exact List.mem_toFinset.mpr ((hall w).mpr (Finset.mem_filter.mp hw).2.1)
      simpa only [members, Sum.elim_inl, Finset.inter_eq_right.mpr hsub, eligible, labels]
        using hcount.ge
    | inr k => contradiction
  have hk : (events.card : ℝ) < Real.exp margin := by simpa [events] using hcard
  have hr := (alignedCoverCap_sample_uniform events cover members schedule hs
    eligible margin hel hmargin hk hh).2
  change ∀ e ∈ events, _ at hr
  constructor
  · intro pair hp
    exact (hr (Sum.inl pair) (by simpa [events] using hp)).1 rfl
  · intro k hk
    have hb := (hr (Sum.inr k) (by simpa [events] using hk)).2 rfl
    simpa [alignedUniformSample, alignedUniformSampleBound, alignedUniformSampleRate,
      members, cover, Finset.inter_eq_right.mpr (hlimits k hk), eligible] using hb

open Classical in
/-- The first-layer sample covers the private-mask pairs. The second
layer then samples only the labelings of each selected mask and covers
every incidence eligible at that mask. -/
theorem alignedTwoStageOwnerSample_correct {I K : Type*} [Fintype I] [LinearOrder I]
    (incidences : Finset ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool))))
    (maskLimits : Finset K) (maskLists : K → Finset (Finset I))
    (labelLimits : Finset K) (labelLists : Finset I → K → Finset (I → Option (Bool × Bool)))
    (schedule : List (Finset I)) (hs : schedule.Nodup) (hall : schedule.toFinset = Finset.univ)
    (b h τ l d j₀ j₁ margin : ℕ) (hmargin : 0 < margin)
    (hprof : ∀ pair ∈ incidences, AlignedDescends pair.1 pair.2 ∧
      (alignedBasePrivateSites pair.2).card = b ∧ (alignedBasePrivateSites pair.1).card = h ∧
      (alignedBasePrivateSites pair.1).card - (alignedBasePrivateSites pair.2).card = τ)
    (helM : 0 < b.choose l * τ.choose d)
    (helL : 0 < 4 ^ l * ((τ - d).choose j₀ * (Fintype.card I - h).choose j₁) * 3 ^ (j₀ + j₁))
    (hcardM : ((incidences.card + maskLimits.card : ℕ) : ℝ) < Real.exp margin)
    (hcardL : ((incidences.card + labelLimits.card : ℕ) : ℝ) < Real.exp margin)
    (hlimits : ∀ m k, k ∈ labelLimits → ∀ word ∈ labelLists m k, alignedBasePrivateSites word = m) :
    let privatePair := fun p : (I → Option (Bool × Bool)) × (I → Option (Bool × Bool)) =>
      (alignedBasePrivateSites p.1, alignedBasePrivateSites p.2)
    let maskIncidences := incidences.image privatePair
    let eligibleMask := fun p : Finset I × Finset I =>
      Finset.univ.filter (fun m => AlignedOwnerMaskEligible p.1 p.2 m l d)
    let masks := alignedUniformSample (maskIncidences.disjSum maskLimits)
      (Sum.elim (fun _ => true) (fun _ => false)) (Sum.elim eligibleMask maskLists)
      schedule (b.choose l * τ.choose d) margin
    let eligible := 4 ^ l * ((τ - d).choose j₀ * (Fintype.card I - h).choose j₁) * 3 ^ (j₀ + j₁)
    let eligibleLabel := fun m p =>
      Finset.univ.filter (fun w => alignedBasePrivateSites w = m ∧
        (alignedOwnerRelabelSites p.1 w p.2 true).card = j₀ ∧
        (alignedOwnerRelabelSites p.1 w p.2 false).card = j₁)
    let labels := fun m => alignedUniformSample
      ((incidences.filter (fun p => m ∈ eligibleMask (privatePair p))).disjSum labelLimits)
      (Sum.elim (fun _ => true) (fun _ => false)) (Sum.elim (eligibleLabel m) (labelLists m))
      (alignedOwnerLabelSchedule m) eligible margin
    (∀ p ∈ incidences, (masks ∩ eligibleMask (privatePair p)).Nonempty ∧
      ∀ m ∈ masks ∩ eligibleMask (privatePair p), (labels m ∩ eligibleLabel m p).Nonempty) ∧
    (∀ k ∈ maskLimits, (masks ∩ maskLists k).card <
      alignedUniformSampleBound (b.choose l * τ.choose d) margin (maskLists k).card) ∧
    (∀ m k, k ∈ labelLimits → (labels m ∩ labelLists m k).card <
      alignedUniformSampleBound eligible margin (labelLists m k).card) := by
  intro privatePair maskIncidences eligibleMask masks eligible eligibleLabel labels
  have hmCard : ((maskIncidences.card + maskLimits.card : ℕ) : ℝ) < Real.exp margin := by
    apply lt_of_le_of_lt _ hcardM
    exact_mod_cast Nat.add_le_add_right (Finset.card_image_le (s := incidences) (f := privatePair)) _
  have hmProf : ∀ p ∈ maskIncidences, p.2 ⊆ p.1 ∧ p.2.card = b ∧ p.1.card - b = τ := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hd,hb,_,ht⟩ := hprof x hx
    exact ⟨alignedDescends_private_subset hd, hb, hb ▸ ht⟩
  have hm := alignedOwnerMaskSample_correct maskIncidences maskLimits maskLists
    schedule hs hall b τ l d margin hmargin hmProf helM hmCard
  have hl (m : Finset I) :
      (∀ p ∈ incidences.filter (fun p => m ∈ eligibleMask (privatePair p)),
        (labels m ∩ eligibleLabel m p).Nonempty) ∧
      (∀ k ∈ labelLimits, (labels m ∩ labelLists m k).card <
        alignedUniformSampleBound eligible margin (labelLists m k).card) := by
    let eventsAtMask := incidences.filter (fun p => m ∈ eligibleMask (privatePair p))
    have hlist : ∀ k ∈ labelLimits, labelLists m k ⊆ (alignedOwnerLabelSchedule m).toFinset := by
      intro k hk w hw
      exact List.mem_toFinset.mpr ((alignedOwnerLabelSchedule_mem m w).mpr (hlimits m k hk w hw))
    have hp' : ∀ p ∈ eventsAtMask, AlignedDescends p.1 p.2 ∧
        (alignedBasePrivateSites p.1).card = h ∧
        (alignedBasePrivateSites p.1).card - (alignedBasePrivateSites p.2).card = τ ∧
        AlignedOwnerMaskEligible (alignedBasePrivateSites p.1)
          (alignedBasePrivateSites p.2) m l d := by
      intro p hp
      obtain ⟨hi,he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hd,_,hh,ht⟩ := hprof p hi
      exact ⟨hd,hh,ht,(Finset.mem_filter.mp he).2⟩
    have hc : ((eventsAtMask.card + labelLimits.card : ℕ) : ℝ) < Real.exp margin := by
      apply lt_of_le_of_lt _ hcardL
      exact_mod_cast Nat.add_le_add_right (Finset.card_filter_le _ _) _
    exact alignedOwnerLabelSample_correct eventsAtMask labelLimits (labelLists m)
      (alignedOwnerLabelSchedule m) (alignedOwnerLabelSchedule_nodup m) m
      (alignedOwnerLabelSchedule_mem m) hlist h τ l d j₀ j₁ margin hmargin hp' helL hc
  refine ⟨?_, hm.2, fun m => (hl m).2⟩
  intro p hp
  exact ⟨hm.1 _ (Finset.mem_image_of_mem privatePair hp), fun m hm =>
    (hl m).1 p (Finset.mem_filter.mpr ⟨hp,(Finset.mem_inter.mp hm).2⟩)⟩

/-- Base events cap copies, and query events cap routed masks. -/
def alignedProfileMaskLimit {I : Type*} [Fintype I] [DecidableEq I]
    (b l d : ℕ) (event : (I → Option (Bool × Bool)) ⊕ (I → Option (Bool × Bool))) :
    Finset (Finset I) :=
  event.elim
    (fun base => alignedOwnerEditMasks (alignedBasePrivateSites base) l d)
    (fun query =>
      let q := alignedBasePrivateSites query
      q.powersetCard (q.card - (q.card - b + l - d)))

/-- The label limits count total changes for a copied base and only
query-ordinary changes for a routed query. -/
def alignedProfileLabelLimit {I : Type*} [Fintype I] [DecidableEq I]
    (mask : Finset I) (j₀ j₁ : ℕ)
    (event : (I → Option (Bool × Bool)) ⊕ (I → Option (Bool × Bool))) :
    Finset (I → Option (Bool × Bool)) :=
  match event with
  | .inl base => Finset.univ.filter fun word => alignedBasePrivateSites word = mask ∧
      (alignedOwnerRelabelSites (fun _ => none) word base true).card = j₀ + j₁
  | .inr query => Finset.univ.filter fun word => alignedBasePrivateSites word = mask ∧
      (alignedOwnerRelabelSites query word query false).card = j₁

private def alignedProfileLabelLimitHit {I : Type*} [Fintype I] [DecidableEq I]
    (mask : Finset I) (j₀ j₁ : ℕ)
    (event : (I → Option (Bool × Bool)) ⊕ (I → Option (Bool × Bool)))
    (word : I → Option (Bool × Bool)) : Prop :=
  match event with
  | .inl base => alignedBasePrivateSites word = mask ∧
      (alignedOwnerRelabelSites (fun _ => none) word base true).card = j₀ + j₁
  | .inr query => alignedBasePrivateSites word = mask ∧
      (alignedOwnerRelabelSites query word query false).card = j₁

private instance {I : Type*} [Fintype I] [DecidableEq I]
    (mask : Finset I) (j₀ j₁ : ℕ) : DecidableRel (alignedProfileLabelLimitHit mask j₀ j₁) :=
  fun event word => by
    cases event <;> unfold alignedProfileLabelLimitHit <;> infer_instance

/-- Rank words over the four ordinary labels and the private symbol in
ambient site order. -/
def alignedProfileWordCode {I : Type*} [Fintype I] [LinearOrder I] :
    (I → Option (Bool × Bool)) ≃ Fin (5 ^ Fintype.card I) :=
  let sites := (Equiv.subtypeUnivEquiv (p := fun i : I => i ∈ (Finset.univ : Finset I))
    (fun _ => Finset.mem_univ _)).symm.trans
      (Finset.univ.orderIsoOfFin Finset.card_univ).symm.toEquiv
  let label := (finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let digit := (Equiv.optionCongr label).trans (finSuccEquiv 4).symm
  (Equiv.arrowCongr sites digit).trans (alignedWordRank (Equiv.refl (Fin 5)) _)

private abbrev alignedSamplingEventOrder {A W : Type*} {a w : ℕ}
    (incidence : A ≃ Fin a) (word : W ≃ Fin w) : LinearOrder (A ⊕ (W ⊕ W)) :=
  let code := (incidence.sumCongr ((word.sumCongr word).trans finSumFinEquiv)).trans finSumFinEquiv
  LinearOrder.lift' code code.injective

private def alignedProfileMaskHit {I : Type*} [Fintype I] [DecidableEq I]
    (b l d : ℕ) (event : (Finset I × Finset I) ⊕
      ((I → Option (Bool × Bool)) ⊕ (I → Option (Bool × Bool)))) (mask : Finset I) : Prop :=
  match event with
  | .inl pair => AlignedOwnerMaskEligible pair.1 pair.2 mask l d
  | .inr (.inl base) =>
      let original := alignedBasePrivateSites base
      (original \ mask).card = l ∧ (mask \ original).card = d
  | .inr (.inr query) =>
      let original := alignedBasePrivateSites query
      mask ⊆ original ∧ mask.card = original.card - (original.card - b + l - d)

private instance {I : Type*} [Fintype I] [DecidableEq I] (b l d : ℕ) :
    DecidableRel (alignedProfileMaskHit (I := I) b l d) :=
  fun event mask => by
    rcases event with pair | (base | query) <;>
      unfold alignedProfileMaskHit AlignedOwnerMaskEligible <;> infer_instance

/-- Run the deterministic mask sampler on the projected incidence pairs
and the base and query cap events. -/
def alignedProfileMaskSample {I : Type*} [Fintype I] [LinearOrder I]
    (incidences : Finset ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool))))
    (bases queries : Finset (I → Option (Bool × Bool)))
    (schedule : List (Finset I)) (b τ l d margin : ℕ) : Finset (Finset I) :=
  let privatePair := fun p : (I → Option (Bool × Bool)) × (I → Option (Bool × Bool)) =>
    (alignedBasePrivateSites p.1, alignedBasePrivateSites p.2)
  let candidates := schedule.toFinset
  let eligibleMask := fun p : Finset I × Finset I =>
    letI : DecidablePred (fun m => AlignedOwnerMaskEligible p.1 p.2 m l d) :=
      fun m => by unfold AlignedOwnerMaskEligible; infer_instance
    candidates.filter (fun m => AlignedOwnerMaskEligible p.1 p.2 m l d)
  let maskCode := alignedMaskCode (I := I)
  letI := alignedSamplingEventOrder ((maskCode.prodCongr maskCode).trans finProdFinEquiv)
    (alignedProfileWordCode (I := I))
  let events := (incidences.image privatePair).disjSum (bases.disjSum queries)
  let cover := Sum.elim (fun _ => true) (fun _ => false)
  if unique : schedule.Nodup then
    alignedUniformSampleIndexedUsing events (alignedSamplingEventIndex events)
      cover (alignedProfileMaskHit b l d) schedule unique (b.choose l * τ.choose d) margin
  else
    alignedUniformSample events cover (Sum.elim eligibleMask (alignedProfileMaskLimit b l d))
      schedule (b.choose l * τ.choose d) margin

/-- Run the deterministic label sampler for one selected mask, restricting
the incidence events to those eligible at that mask. -/
def alignedProfileLabelSample {I : Type*} [Fintype I] [LinearOrder I]
    (incidences : Finset ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool))))
    (bases queries : Finset (I → Option (Bool × Bool)))
    (mask : Finset I) (h τ l d j₀ j₁ margin : ℕ) : Finset (I → Option (Bool × Bool)) :=
  letI : DecidablePred (fun p : (I → Option (Bool × Bool)) × (I → Option (Bool × Bool)) =>
    AlignedOwnerMaskEligible (alignedBasePrivateSites p.1) (alignedBasePrivateSites p.2) mask l d) :=
      fun _ => by unfold AlignedOwnerMaskEligible; infer_instance
  let atMask := incidences.filter fun p =>
    AlignedOwnerMaskEligible (alignedBasePrivateSites p.1) (alignedBasePrivateSites p.2) mask l d
  let schedule := alignedOwnerLabelSchedule mask
  let eligibleLabel := fun (p : (I → Option (Bool × Bool)) × (I → Option (Bool × Bool))) w =>
    alignedBasePrivateSites w = mask ∧
      (alignedOwnerRelabelSites p.1 w p.2 true).card = j₀ ∧
      (alignedOwnerRelabelSites p.1 w p.2 false).card = j₁
  let hit := Sum.elim eligibleLabel (alignedProfileLabelLimitHit mask j₀ j₁)
  letI : DecidableRel hit := fun e w => by
    cases e <;> dsimp only [hit, eligibleLabel, Sum.elim] <;> infer_instance
  let wordCode := alignedProfileWordCode (I := I)
  letI := alignedSamplingEventOrder ((wordCode.prodCongr wordCode).trans finProdFinEquiv) wordCode
  let events := atMask.disjSum (bases.disjSum queries)
  alignedUniformSampleIndexedUsing events (alignedSamplingEventIndex events)
    (Sum.elim (fun _ => true) (fun _ => false)) hit schedule (alignedOwnerLabelSchedule_nodup mask)
    (4 ^ l * ((τ - d).choose j₀ * (Fintype.card I - h).choose j₁) * 3 ^ (j₀ + j₁)) margin

open Classical in
/-- Instantiate both sampling layers with the copy and query cap events
used by the profiled owner route. -/
theorem alignedTwoStageOwnerSample_profileLimits {I : Type*} [Fintype I] [LinearOrder I]
    (incidences : Finset ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool))))
    (bases queries : Finset (I → Option (Bool × Bool)))
    (schedule : List (Finset I)) (hs : schedule.Nodup) (hall : schedule.toFinset = Finset.univ)
    (b h τ l d j₀ j₁ margin : ℕ) (hmargin : 0 < margin)
    (hprof : ∀ pair ∈ incidences, AlignedDescends pair.1 pair.2 ∧
      (alignedBasePrivateSites pair.2).card = b ∧ (alignedBasePrivateSites pair.1).card = h ∧
      (alignedBasePrivateSites pair.1).card - (alignedBasePrivateSites pair.2).card = τ)
    (helM : 0 < b.choose l * τ.choose d)
    (helL : 0 < 4 ^ l * ((τ - d).choose j₀ * (Fintype.card I - h).choose j₁) * 3 ^ (j₀ + j₁))
    (hcard : ((incidences.card + (bases.disjSum queries).card : ℕ) : ℝ) < Real.exp margin) :
    let masks := alignedProfileMaskSample incidences bases queries schedule b τ l d margin
    let labels := fun m => alignedProfileLabelSample incidences bases queries m h τ l d j₀ j₁ margin;
      (∀ p ∈ incidences,
        ∃ m ∈ masks, AlignedOwnerMaskEligible (alignedBasePrivateSites p.1)
          (alignedBasePrivateSites p.2) m l d) ∧
      (∀ p ∈ incidences, ∀ m ∈ masks, AlignedOwnerMaskEligible (alignedBasePrivateSites p.1)
          (alignedBasePrivateSites p.2) m l d →
        ∃ w ∈ labels m, alignedBasePrivateSites w = m ∧
          (alignedOwnerRelabelSites p.1 w p.2 true).card = j₀ ∧
          (alignedOwnerRelabelSites p.1 w p.2 false).card = j₁) ∧
      (∀ e ∈ bases.disjSum queries, (masks ∩ alignedProfileMaskLimit b l d e).card <
        alignedUniformSampleBound (b.choose l * τ.choose d) margin (alignedProfileMaskLimit b l d e).card) ∧
      (∀ (m : Finset I) e, e ∈ bases.disjSum queries → (labels m ∩ alignedProfileLabelLimit m j₀ j₁ e).card <
        alignedUniformSampleBound
          (4 ^ l * ((τ - d).choose j₀ * (Fintype.card I - h).choose j₁) * 3 ^ (j₀ + j₁))
          margin (alignedProfileLabelLimit m j₀ j₁ e).card) := by
  intro masks labels
  let limits := bases.disjSum queries
  have hlists : ∀ m e, e ∈ limits → ∀ word ∈ alignedProfileLabelLimit m j₀ j₁ e,
      alignedBasePrivateSites word = m := by
    intro m e _ w hw
    cases e <;> exact (Finset.mem_filter.mp hw).2.1
  have proof := alignedTwoStageOwnerSample_correct incidences limits (alignedProfileMaskLimit b l d)
    limits (fun m => alignedProfileLabelLimit m j₀ j₁) schedule hs hall b h τ l d j₀ j₁
    margin hmargin hprof helM helL hcard hcard hlists
  dsimp only at proof
  let privatePair := fun p : (I → Option (Bool × Bool)) × (I → Option (Bool × Bool)) =>
    (alignedBasePrivateSites p.1, alignedBasePrivateSites p.2)
  let eligibleMask := fun p : Finset I × Finset I =>
    Finset.univ.filter (fun m => AlignedOwnerMaskEligible p.1 p.2 m l d)
  have hmasks : masks = alignedUniformSample ((incidences.image privatePair).disjSum limits)
      (Sum.elim (fun _ => true) (fun _ => false))
      (Sum.elim eligibleMask (alignedProfileMaskLimit b l d)) schedule (b.choose l * τ.choose d) margin := by
    let maskCode := alignedMaskCode (I := I)
    letI := alignedSamplingEventOrder ((maskCode.prodCongr maskCode).trans finProdFinEquiv)
      (alignedProfileWordCode (I := I))
    dsimp only [masks, alignedProfileMaskSample]
    rw [dif_pos hs]
    exact @alignedUniformSampleIndexedUsing_correct _ _ _ _
      ((incidences.image privatePair).disjSum limits) _
      (Sum.elim (fun _ => true) (fun _ => false)) (alignedProfileMaskHit b l d) _
      (Sum.elim eligibleMask (alignedProfileMaskLimit b l d)) (by
        intro event mask
        rcases event with pair | (base | query) <;>
          simp [eligibleMask, alignedProfileMaskHit, alignedProfileMaskLimit,
            alignedOwnerEditMasks_spec, Finset.mem_powersetCard])
      schedule hs (b.choose l * τ.choose d) margin
  let eligibleLabel := fun m (p : (I → Option (Bool × Bool)) × (I → Option (Bool × Bool))) =>
    Finset.univ.filter (fun w => alignedBasePrivateSites w = m ∧
      (alignedOwnerRelabelSites p.1 w p.2 true).card = j₀ ∧
      (alignedOwnerRelabelSites p.1 w p.2 false).card = j₁)
  have hlabels (m : Finset I) :
      labels m = alignedUniformSample
        ((incidences.filter (fun p => m ∈ eligibleMask (privatePair p))).disjSum limits)
        (Sum.elim (fun _ => true) (fun _ => false))
        (Sum.elim (eligibleLabel m) (alignedProfileLabelLimit m j₀ j₁))
        (alignedOwnerLabelSchedule m)
        (4 ^ l * ((τ - d).choose j₀ * (Fintype.card I - h).choose j₁) * 3 ^ (j₀ + j₁)) margin := by
    let wordCode := alignedProfileWordCode (I := I)
    letI := alignedSamplingEventOrder ((wordCode.prodCongr wordCode).trans finProdFinEquiv) wordCode
    dsimp only [labels, alignedProfileLabelSample]
    refine (@alignedUniformSampleIndexedUsing_correct _ _ _ _ _ _ _ _ _
      (Sum.elim (eligibleLabel m) (alignedProfileLabelLimit m j₀ j₁)) ?_
      _ (alignedOwnerLabelSchedule_nodup m) _ _).trans ?_
    · intro event word
      rcases event with cover | (base | query) <;>
        simp [eligibleLabel, alignedProfileLabelLimitHit, alignedProfileLabelLimit]
    · apply congrArg (fun atMask : Finset ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool))) =>
        alignedUniformSample (atMask.disjSum limits) (Sum.elim (fun _ => true) (fun _ => false))
          (Sum.elim (eligibleLabel m) (alignedProfileLabelLimit m j₀ j₁))
          (alignedOwnerLabelSchedule m)
          (4 ^ l * ((τ - d).choose j₀ * (Fintype.card I - h).choose j₁) * 3 ^ (j₀ + j₁)) margin)
      ext p
      simp [eligibleMask, privatePair]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨m, hm⟩ := (proof.1 p hp).1
    obtain ⟨hms, hme⟩ := Finset.mem_inter.mp hm
    exact ⟨m, hmasks ▸ hms, (Finset.mem_filter.mp hme).2⟩
  · intro p hp m hms hme
    obtain ⟨w, hw⟩ := (proof.1 p hp).2 m
      (Finset.mem_inter.mpr ⟨hmasks ▸ hms, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hme⟩⟩)
    obtain ⟨hws, hwe⟩ := Finset.mem_inter.mp hw
    refine ⟨w, ?_, (Finset.mem_filter.mp hwe).2⟩
    exact hlabels m ▸ hws
  · intro e he
    rw [hmasks]
    exact proof.2.1 e he
  · intro m e he
    rw [hlabels m]
    exact proof.2.2 m e he

open Classical in
/-- The local sampling margin covers every possible incidence and both
families of cap events, even if the supplied lists contain every word. -/
theorem alignedProfileEventCount_lt_exp {I : Type*} [Fintype I]
    (incidences : Finset ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool))))
    (bases queries : Finset (I → Option (Bool × Bool))) :
    ((incidences.card + (bases.disjSum queries).card : ℕ) : ℝ) <
      Real.exp ((5 * Fintype.card I + 2 : ℕ) : ℝ) := by
  let N := Fintype.card I
  have hw : Fintype.card (I → Option (Bool × Bool)) = 5 ^ N := by
    simp [N, Fintype.card_fun, Fintype.card_prod]
  have hi : incidences.card ≤ 25 ^ N := by
    have hc := Finset.card_le_univ incidences
    rw [Fintype.card_prod, hw, ← Nat.mul_pow] at hc
    exact hc
  have hb : bases.card ≤ 5 ^ N := (Finset.card_le_univ bases).trans_eq hw
  have hq : queries.card ≤ 5 ^ N := (Finset.card_le_univ queries).trans_eq hw
  have hl : 5 ^ N ≤ 32 ^ N := Nat.pow_le_pow_left (by decide) _
  have hp : 25 ^ N ≤ 32 ^ N := Nat.pow_le_pow_left (by decide) _
  have hn : 0 < 32 ^ N := Nat.pow_pos (by decide)
  have he : incidences.card + (bases.disjSum queries).card < 2 ^ (5 * N + 2) := by
    rw [Finset.card_disjSum, Nat.pow_add, Nat.pow_mul]
    change incidences.card + (bases.card + queries.card) < 32 ^ N * 4
    omega
  calc
    _ < ((2 ^ (5 * N + 2) : ℕ) : ℝ) := by exact_mod_cast he
    _ ≤ Real.exp 1 ^ (5 * N + 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
    _ = Real.exp ((5 * N + 2 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

/-- A feasible choice of edit counts gives positive coverage denominators
for both sampling layers. -/
theorem alignedProfileCoverageDenominators_pos (N b h τ l d j₀ j₁ : ℕ)
    (remove : l ≤ b) (add : d ≤ τ) (privateChanges : j₀ ≤ τ - d)
    (ordinaryChanges : j₁ ≤ N - h) :
    0 < b.choose l * τ.choose d ∧
      0 < 4 ^ l * ((τ - d).choose j₀ * (N - h).choose j₁) * 3 ^ (j₀ + j₁) := by
  exact ⟨Nat.mul_pos (Nat.choose_pos remove) (Nat.choose_pos add),
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.mul_pos (Nat.choose_pos privateChanges) (Nat.choose_pos ordinaryChanges)))
      (Nat.pow_pos (by decide))⟩

open APSP.PriceCertificate in
/-- The logarithmic rate of the exact capped high-box allocation, with
explicit finite errors on both sides. -/
theorem alignedGlobalMaskBlocks_log_bounds {I : Type*} [Fintype I] [LinearOrder I]
    (p : ℕ) (hp : 5 * p ≤ Fintype.card I + 1) :
    let N := Fintype.card I
    let S := ∑ code, alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset I))
      (fun _ => p) code
    let E := selectionEntropy N p + ((N - p : ℕ) : ℝ) * Real.log 4
    E - Real.log ((N : ℝ) + 1) ≤ Real.log (S : ℝ) ∧
      Real.log (S : ℝ) ≤ E + Real.log ((p : ℝ) + 1) := by
  let N := Fintype.card I
  let S := ∑ code, alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset I))
    (fun _ => p) code
  let term : ℝ := (N.choose p : ℝ) * 4 ^ (N - p)
  have hpN : p ≤ N := by dsimp [N]; omega
  have hc : 0 < (N.choose p : ℝ) := by exact_mod_cast Nat.choose_pos hpN
  have ht : 0 < term := by dsimp [term]; positivity
  have hlo : term ≤ (S : ℝ) := by
    dsimp [term, S, N]
    exact_mod_cast alignedGlobalMaskBlocks_ge_cutoff (I := I) p
  have hhi : (S : ℝ) ≤ ((p : ℝ) + 1) * term := by
    dsimp [term, S, N]
    exact_mod_cast alignedGlobalMaskBlocks_le_cutoff (I := I) p hp
  have hlog : Real.log term =
      Real.log (N.choose p : ℝ) + ((N - p : ℕ) : ℝ) * Real.log 4 := by
    dsimp only [term]
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow]
  have hl := Real.log_le_log ht hlo
  have hu := Real.log_le_log (ht.trans_le hlo) hhi
  rw [Real.log_mul (by positivity : (p : ℝ) + 1 ≠ 0) ht.ne', hlog] at hu
  rw [hlog] at hl
  obtain ⟨he₁, he₂⟩ := log_choose_entropy_bounds N p hpN
  change selectionEntropy N p - Real.log ((N : ℝ) + 1) ≤ _ at he₁
  change _ ≤ selectionEntropy N p at he₂
  change selectionEntropy N p + ((N-p : ℕ) : ℝ) * Real.log 4 - Real.log ((N : ℝ) + 1) ≤
    Real.log (S : ℝ) ∧ Real.log (S : ℝ) ≤
      selectionEntropy N p + ((N-p : ℕ) : ℝ) * Real.log 4 + Real.log ((p : ℝ) + 1)
  constructor <;> linarith

/-- Reference dot product at the selected lifted coordinates. The optimized
implementation must realize this value through its prescribed-entry routine. -/
def foldedEntry {K : Type*} (block : Finset K) (A B : K → ℤ)
    (T width : ℤ) (d : ℕ) [NeZero d] : ℕ :=
  let r := (-T) % (d : ℤ)
  let row := r % width
  let col := r / width
  ∑ k ∈ block, ∑ s : ZMod d,
    (if s = (A k : ZMod d) + (row : ZMod d) then (1 : ℕ) else 0) *
    (if s = -(B k : ZMod d) - ((width*col : ℤ) : ZMod d) then 1 else 0)

theorem foldedEntry_eq_count {K : Type*} (block : Finset K) (A B : K → ℤ)
    (T width height : ℤ) (d : ℕ) [NeZero d]
    (hw : 0 < width) (harea : (d : ℤ) ≤ height*width) :
    foldedEntry block A B T width d =
      totalWitnessCount block (fun k => A k+B k-T) d := by
  classical
  let r := (-T) % (d : ℤ)
  have h := fullFold_count (K := {k // k ∈ block}) d
    (fun k => A k.val) (fun k => B k.val) T (r % width) (width * (r / width))
    (fullFold_digits d T width height hw harea).2.2
  have allMembers : (Finset.univ : Finset {k // k ∈ block}) = block.attach := by
    ext k
    simp
  rw [allMembers] at h
  let f : K → ℕ := fun k => ∑ s : ZMod d,
    (if s = (A k : ZMod d) + ((r % width : ℤ) : ZMod d) then 1 else 0) *
    (if s = -(B k : ZMod d) - ((width * (r / width) : ℤ) : ZMod d) then 1 else 0)
  let g : K → ℕ := fun k => if (d : ℤ) ∣ A k+B k-T then 1 else 0
  change (∑ k ∈ block.attach, f k.val) = (∑ k ∈ block.attach, g k.val) at h
  change (∑ k ∈ block, f k) = (∑ k ∈ block, g k)
  exact (Finset.sum_attach block f).symm.trans (h.trans (Finset.sum_attach block g))

/-- The final block classifier reads the existing count and one count per
unused prime. Its input can be supplied by any exact prescribed-entry routine. -/
def classifyReadout (pool : Finset ℕ) (hne : pool.Nonempty) (read : ℕ → ℕ)
    (m cutoff : ℕ) : Certificate :=
  classifyTrial pool.card cutoff ((pool.image fun p => read (m*p)).min'
    (hne.image _)) (read m)

theorem classifyReadout_eq {W : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (witnesses : Finset W) (gap : W → ℤ) (read : ℕ → ℕ) (m cutoff : ℕ)
    (base : read m = totalWitnessCount witnesses gap m)
    (trials : ∀ p ∈ pool, read (m*p) = totalWitnessCount witnesses gap (m*p)) :
    classifyReadout pool hne read m cutoff = certifyIncidence pool hne witnesses gap m cutoff := by
  let score := fun p => totalWitnessCount witnesses gap (m*p)
  have image : (pool.image fun p => read (m*p)) = pool.image score := by
    apply Finset.image_congr
    exact trials
  have chosen := choosePrime_spec pool score hne
  have minimum : (pool.image score).min' (hne.image score) = score (choosePrime pool score hne) := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem score chosen.1)
    · obtain ⟨p, hp, eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image score))
      exact (chosen.2 p hp).trans_eq eq
  simp only [classifyReadout, certifyIncidence, trialMinimum, base]
  congr 1
  change (pool.image fun p => read (m*p)).min' _ = score (choosePrime pool score hne)
  rw [← minimum]
  have min_congr (S T : Finset ℕ) (hs : S.Nonempty) (ht : T.Nonempty) (h : S = T) :
      S.min' hs = T.min' ht := by subst T; rfl
  exact min_congr _ _ _ _ image

/-- Exact counts at the base and trial moduli suffice to certify equality. -/
theorem classifyEqualityReadout_sound {K : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (block : Finset K) (A B : K → ℤ) (T : ℤ)
    (read : ℕ → ℕ) (m P U cutoff : ℕ) (hm : 0 < m)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ k ∈ block, (A k+B k-T).natAbs ≤ U)
    (count : ∀ d, 0 < d → read d = totalWitnessCount block (fun k => A k+B k-T) d) :
    let c := classifyReadout pool hne read m cutoff
    (c = .yes → ∃ k ∈ block, A k+B k = T) ∧
      (c = .no → ∀ k ∈ block, A k+B k ≠ T) := by
  let gap := fun k => A k+B k-T
  dsimp only
  rw [classifyReadout_eq pool hne block gap read m cutoff (count m hm)
    (fun p hp => count (m*p) (Nat.mul_pos hm (prime p hp).pos))]
  obtain ⟨yes, no⟩ := certifyIncidence_sound pool hne block gap m P U cutoff
    hP next prime large bound
  constructor
  · intro accepted
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (yes accepted)
    obtain ⟨hk', hz⟩ := Finset.mem_filter.mp hk
    exact ⟨k, hk', sub_eq_zero.mp hz⟩
  · intro rejected k hk eq
    have hcard := no rejected
    have member : k ∈ block.filter (fun j => gap j = 0) :=
      Finset.mem_filter.mpr ⟨hk, sub_eq_zero.mpr eq⟩
    have pos := Finset.card_pos.mpr ⟨k, member⟩
    change (block.filter (fun j => gap j = 0)).card = 0 at hcard
    omega

/-- Exactness of the classifier when all its reads are selected folded entries.
The width and height can vary with the trial modulus. -/
theorem classifyFoldedReadout_sound {K : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (block : Finset K) (A B : K → ℤ) (T : ℤ) (width height : ℕ → ℤ)
    (read : ℕ → ℕ) (m P U cutoff : ℕ) (hm : 0 < m)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ k ∈ block, (A k+B k-T).natAbs ≤ U)
    (fit : ∀ d, 0 < d → 0 < width d ∧ (d : ℤ) ≤ height d * width d)
    (entries : ∀ d, ∀ h : 0 < d,
      read d = @foldedEntry K block A B T (width d) d ⟨h.ne'⟩) :
    let c := classifyReadout pool hne read m cutoff
    (c = .yes → ∃ k ∈ block, A k+B k = T) ∧
      (c = .no → ∀ k ∈ block, A k+B k ≠ T) := by
  let gap := fun k => A k+B k-T
  have count (d : ℕ) (h : 0 < d) : read d = totalWitnessCount block gap d := by
    rw [entries d h]
    exact @foldedEntry_eq_count K block A B T (width d) (height d) d ⟨h.ne'⟩
      (fit d h).1 (fit d h).2
  exact classifyEqualityReadout_sound pool hne block A B T read m P U cutoff hm
    hP next prime large bound count

/-- The folded selectors and cyclic unit monomials determine the selected
coefficient at the Euclidean row and column digits. -/
def cyclicFoldedEntry {K : Type*} (block : Finset K) (A B : K → ℤ)
    (T width : ℤ) (d q : ℕ) [NeZero d] [NeZero q] : ℕ :=
  let r := (-T) % (d : ℤ)
  let row := r % width
  let col := r / width
  ∑ k ∈ block, ∑ s : ZMod d,
    ((if s = (A k : ZMod d) + (row : ZMod d) then (1 : ℕ) else 0) *
     (if s = -(B k : ZMod d) - ((width*col : ℤ) : ZMod d) then 1 else 0)) *
    (∑ u : ZMod q, (if u = (A k : ZMod q) then (1 : ℕ) else 0) *
      (if (T : ZMod q)-u = (B k : ZMod q) then 1 else 0))

theorem cyclicFoldedEntry_eq_count {K : Type*} (block : Finset K) (A B : K → ℤ)
    (T width height : ℤ) (d q : ℕ) [NeZero d] [NeZero q]
    (coprime : Nat.Coprime d q) (hw : 0 < width) (harea : (d : ℤ) ≤ height*width) :
    cyclicFoldedEntry block A B T width d q =
      totalWitnessCount block (fun k => A k+B k-T) (d*q) :=
  cyclicFold_count block d q coprime A B T _ _ (fullFold_digits d T width height hw harea).2.2

/-- A selected coefficient in a dot product over the integral cyclic algebra
implements the modular count. The two inputs are zero or a unit monomial. -/
theorem cyclicAlgebra_readout {K : Type*} (block : Finset K) (A B : K → ℤ)
    (T width : ℤ) (d q : ℕ) [NeZero d] [NeZero q] :
    let r := (-T) % (d : ℤ)
    let X : K → ZMod d → AddMonoidAlgebra ℤ (ZMod q) := fun k s =>
      if s = (A k : ZMod d) + ((r % width : ℤ) : ZMod d)
      then AddMonoidAlgebra.single (A k : ZMod q) 1 else 0
    let Y : K → ZMod d → AddMonoidAlgebra ℤ (ZMod q) := fun k s =>
      if s = -(B k : ZMod d) - ((width*(r/width) : ℤ) : ZMod d)
      then AddMonoidAlgebra.single (B k : ZMod q) 1 else 0
    (∑ k ∈ block, ∑ s : ZMod d, X k s * Y k s).coeff (T : ZMod q) =
      (cyclicFoldedEntry block A B T width d q : ℤ) := by
  simp only [cyclicFoldedEntry, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    cyclic_monomial_coefficient, Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro s _
  split <;> split <;> simp [AddMonoidAlgebra.single_mul_single, Finsupp.single_apply, eq_comm, *]

/-- The physical row and column depend on the original pair and target,
so every middle block can use the same request list. -/
def cyclicRequestPosition {I J : Type*} (T : I → J → ℤ)
    (d width height : ℕ) [NeZero d] (hw : 0 < width)
    (fit : d ≤ height*width) (i : I) (j : J) : (I × Fin width) × (J × Fin height) := by
  let r := (-T i j) % (d : ℤ)
  have digits := fullFold_digits d (T i j) width height (by exact_mod_cast hw) (by exact_mod_cast fit)
  exact ((i, ⟨(r % width).toNat, by dsimp [r]; have := digits.1.2; omega⟩),
    (j, ⟨(r / width).toNat, by dsimp [r]; have := digits.2.1.2; omega⟩))

theorem cyclicRequestPosition_injective {I J : Type*} (T : I → J → ℤ)
    (d width height : ℕ) [NeZero d] (hw : 0 < width) (fit : d ≤ height*width) :
    Function.Injective (fun ij : I × J => cyclicRequestPosition T d width height hw fit ij.1 ij.2) := by
  intro a b h
  exact Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.2.1) h)

theorem cyclicRequestPosition_card {I J : Type*} [Fintype I] [Fintype J]
    (T : I → J → ℤ) (d width height : ℕ) [NeZero d] (hw : 0 < width) (fit : d ≤ height*width) :
    ((Finset.univ : Finset (I × J)).map
      ⟨fun ij => cyclicRequestPosition T d width height hw fit ij.1 ij.2,
        cyclicRequestPosition_injective T d width height hw fit⟩).card =
      Fintype.card I * Fintype.card J := by
  rw [Finset.card_map, Finset.card_univ, Fintype.card_prod]

noncomputable def cyclicLeftMatrix {I K : Type*} (block : Finset K) (A : I → K → ℤ)
    (d q width : ℕ) : Matrix (I × Fin width) (block × ZMod d) (AddMonoidAlgebra ℤ (ZMod q)) :=
  fun i k => if k.2 = (A i.1 k.1 : ZMod d) + (i.2.val : ZMod d)
    then AddMonoidAlgebra.single (A i.1 k.1 : ZMod q) 1 else 0

noncomputable def cyclicRightMatrix {J K : Type*} (block : Finset K) (B : K → J → ℤ)
    (d q width height : ℕ) : Matrix (block × ZMod d) (J × Fin height) (AddMonoidAlgebra ℤ (ZMod q)) :=
  fun k j => if k.2 = -(B k.1 j.1 : ZMod d) - ((width*j.2.val : ℕ) : ZMod d)
    then AddMonoidAlgebra.single (B k.1 j.1 : ZMod q) 1 else 0

theorem cyclicMatrix_readout {I J K : Type*} (block : Finset K)
    (A : I → K → ℤ) (B : K → J → ℤ) (T : I → J → ℤ)
    (d q width height : ℕ) [NeZero d] [NeZero q] (hw : 0 < width)
    (fit : d ≤ height*width) (coprime : Nat.Coprime d q) (i : I) (j : J) :
    let p := cyclicRequestPosition T d width height hw fit i j
    ((cyclicLeftMatrix block A d q width * cyclicRightMatrix block B d q width height)
      p.1 p.2).coeff (T i j : ZMod q) =
    (totalWitnessCount block (fun k => A i k+B k j-T i j) (d*q) : ℤ) := by
  let r := (-T i j) % (d : ℤ)
  have hd := fullFold_digits d (T i j) width height (by exact_mod_cast hw) (by exact_mod_cast fit)
  have hrow : ((r % width).toNat : ℤ) = r % width := Int.toNat_of_nonneg hd.1.1
  have hcol : ((r / width).toNat : ℤ) = r / width := Int.toNat_of_nonneg hd.2.1.1
  have hrowMod := congrArg (fun z : ℤ => (z : ZMod d)) hrow
  have hcolMod := congrArg (fun z : ℤ => (z : ZMod d)) hcol
  simp only [r, Int.cast_natCast] at hrowMod hcolMod
  have h := cyclicAlgebra_readout block (A i) (fun k => B k j) (T i j) width d q
  rw [cyclicFoldedEntry_eq_count block (A i) (fun k => B k j) (T i j) width height d q coprime
    (by exact_mod_cast hw) (by exact_mod_cast fit)] at h
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.univ_eq_attach,
    cyclicLeftMatrix, cyclicRightMatrix, cyclicRequestPosition, Nat.cast_mul, hrowMod, hcolMod]
  dsimp only at h
  rw [← Finset.sum_attach block] at h
  simpa only [Int.cast_mul, Int.cast_natCast] using h

/-- The lifted matrix product at a block-major request has the filtering
host's count. At the full-fold endpoint only coefficient zero is read. -/
theorem fullFold_matrix_blockMajorCount (n blockSize modulus width height : ℕ)
    [NeZero modulus] (hw : 0 < width) (fit : modulus ≤ height*width)
    (ab bc ac : List ℤ) (index : ℕ) :
    let blockId := index / (n*n)
    let pair := index % (n*n)
    let block := (Finset.range n).filter
      (fun k => blockId*blockSize ≤ k ∧ k < (blockId+1)*blockSize)
    let A := fun (j k : ℕ) => bc.getD (j*n+k) 0
    let B := fun (k i : ℕ) => ac.getD (i*n+k) 0
    let T := fun (j i : ℕ) => -(ab.getD (i*n+j) 0)
    let pos := cyclicRequestPosition T modulus width height hw fit (pair%n) (pair/n)
    ((cyclicLeftMatrix block A modulus 1 width * cyclicRightMatrix block B modulus 1 width height)
      pos.1 pos.2).coeff 0 = (blockMajorModularCount n blockSize modulus ab bc ac index : ℤ) := by
  dsimp only
  let blockId := index / (n*n)
  let pair := index % (n*n)
  let block := (Finset.range n).filter
    (fun k => blockId*blockSize ≤ k ∧ k < (blockId+1)*blockSize)
  let A := fun (j k : ℕ) => bc.getD (j*n+k) 0
  let B := fun (k i : ℕ) => ac.getD (i*n+k) 0
  let T := fun (j i : ℕ) => -(ab.getD (i*n+j) 0)
  have h := cyclicMatrix_readout block A B T modulus 1 width height hw fit
    (Nat.coprime_one_right _) (pair%n) (pair/n)
  have hz : (T (pair%n) (pair/n) : ZMod 1) = 0 := Subsingleton.elim _ _
  dsimp only at h
  rw [hz, Nat.mul_one] at h
  refine h.trans (congrArg (fun x : ℕ => (x : ℤ)) ?_)
  have hp : pair / n * n + pair % n = pair := by
    simpa only [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div pair n
  unfold totalWitnessCount blockMajorModularCount
  rw [← Finset.card_filter]
  congr 1
  ext k
  simp only [block, Finset.mem_filter, Finset.mem_range]
  change (_ ∧ _) ∧ ((modulus : ℤ) ∣
    bc.getD (pair%n*n+k) 0 + ac.getD (pair/n*n+k) 0 - -ab.getD (pair/n*n+pair%n) 0)
      ↔ _
  rw [hp]
  rw [show bc.getD (pair%n*n+k) 0 + ac.getD (pair/n*n+k) 0 - -ab.getD pair 0 =
    ab.getD pair 0 + bc.getD (pair%n*n+k) 0 + ac.getD (pair/n*n+k) 0 by ring]
  tauto

/-- The active score of the block-major oracle payload is the count on
all active incidence/witness pairs, with the incidence retained in the tag. -/
theorem blockMajorPayload_score (n blockSize modulus : ℕ) (ab bc ac : List ℤ)
    (active : List ℕ) (distinct : active.Nodup) (payload : Array ℕ)
    (correct : ∀ index ∈ active,
      payload[index]?.getD 0 = blockMajorModularCount n blockSize modulus ab bc ac index) :
    let block := fun index => (Finset.range n).filter
      (fun k => index / (n*n) * blockSize ≤ k ∧ k < (index / (n*n)+1)*blockSize)
    let gap := fun (index k : ℕ) =>
      let pair := index % (n*n)
      ab.getD pair 0 + bc.getD (pair%n*n+k) 0 + ac.getD (pair/n*n+k) 0
    scoreTrialPayload active payload =
      totalWitnessCount (active.toFinset.sigma block) (fun p => gap p.1 p.2) modulus := by
  intro block gap
  apply scoreTrialPayload_eq_witnessCount active distinct payload block gap modulus
  intro index hi
  rw [correct index hi, blockMajorModularCount, totalWitnessCount, ← Finset.card_filter]
  dsimp only [block, gap]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  tauto

/-- The all-edges layer returns the flat pair indices marked by the
scheduled filter on the full block-major incidence array. -/
def blockMajorAllEdges (threshold U gapBits n blockSize rounds : ℕ)
    (read : ℕ → Array ℕ) : Finset ℕ :=
  let cells := (n+blockSize-1)/blockSize*(n*n)
  (runScheduledEquality threshold U gapBits blockSize rounds
    (fun i : Fin cells => i.val % (n*n)) read Finset.univ (Nat.log 2 cells+1)).marked

theorem blockMajorAllEdges_exact (rounds : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ threshold : ℕ, 2 ≤ threshold ∧
      ∀ (U gapBits n blockSize : ℕ), 0 < U → 0 < blockSize → Real.log U ≤ 4*c*gapBits →
      ∀ (ab bc ac : List ℤ) (read : ℕ → Array ℕ),
      (∀ pair < n*n, ∀ k < n,
        (ab.getD pair 0 + bc.getD (pair%n*n+k) 0 + ac.getD (pair/n*n+k) 0).natAbs ≤ U) →
      (∀ m index, index < (n+blockSize-1)/blockSize*(n*n) →
        (read m)[index]?.getD 0 = blockMajorModularCount n blockSize m ab bc ac index) →
      ∀ pair < n*n, pair ∈ blockMajorAllEdges threshold U gapBits n blockSize rounds read ↔
        ∃ k < n, ab.getD pair 0 + bc.getD (pair%n*n+k) 0 + ac.getD (pair/n*n+k) 0 = 0 := by
  obtain ⟨c, hc, threshold, ht, hloop⟩ :=
    runScheduledEquality_exact (W := ℕ) (Pair := ℕ) rounds
  refine ⟨c, hc, threshold, ht, ?_⟩
  intro U gapBits n blockSize hU hs hbits ab bc ac read hbound hread pair hp
  let cells := (n+blockSize-1)/blockSize*(n*n)
  let block := fun i : Fin cells => (Finset.range n).filter (fun k =>
    i.val/(n*n)*blockSize ≤ k ∧ k < (i.val/(n*n)+1)*blockSize)
  let addr := fun i : Fin cells => i.val % (n*n)
  let gap := fun (i : Fin cells) k =>
    ab.getD (addr i) 0 + bc.getD (addr i%n*n+k) 0 + ac.getD (addr i/n*n+k) 0
  have hn2 : 0 < n*n := by omega
  have hcell (i : Fin cells) (m : ℕ) :
      (read m)[i.val]?.getD 0 = totalWitnessCount (block i) (gap i) m := by
    rw [hread m i.val i.isLt, blockMajorModularCount, totalWitnessCount, ← Finset.card_filter]
    dsimp only [block, gap, addr]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    tauto
  have hscore (active : Finset (Fin cells)) (m : ℕ) :
      scoreTrialPayload ((active.sort (· ≤ ·)).map Fin.val) (read m) =
        totalWitnessCount (active.sigma block) (fun p => gap p.1 p.2) m := by
    simpa only [Finset.sort_toFinset] using
      scoreTrialPayload_eq_indexedWitnessCount (active.sort (· ≤ ·))
        (Finset.sort_nodup _ _) Fin.val (read m) block gap m (fun i _ => hcell i m)
  have hcap (i : Fin cells) : (block i).card ≤ blockSize := by
    have sub : block i ⊆ Finset.Ico (i.val/(n*n)*blockSize) ((i.val/(n*n)+1)*blockSize) :=
      fun k hk => Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2
    exact (Finset.card_le_card sub).trans_eq (by simp [Nat.card_Ico, Nat.add_mul])
  have he := hloop U gapBits blockSize hU hs hbits addr read Finset.univ block gap
    (fun i _ k hk => hbound (addr i) (Nat.mod_lt _ hn2) k
      (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
    (fun active _ => hscore active) (fun i _ => hcell i) (fun i _ => hcap i) pair
  simp only [Finset.card_univ, Fintype.card_fin] at he
  change pair ∈ (runScheduledEquality threshold U gapBits blockSize rounds addr read Finset.univ
    (Nat.log 2 cells+1)).marked ↔ _
  rw [he, ← blockMajorZeroWitness_iff n blockSize pair hs hp ab bc ac]
  simp only [Finset.mem_univ, true_and, exactWitnessCount, Finset.card_pos,
    Finset.Nonempty, Finset.mem_filter]
  constructor
  · rintro ⟨i, hi, k, hk, hz⟩
    exact ⟨i.val, i.isLt, hi, k, Finset.mem_filter.mp hk, hz⟩
  · rintro ⟨index, hi, hp', k, hk, hz⟩
    exact ⟨⟨index,hi⟩, hp', k, Finset.mem_filter.mpr hk, hz⟩

/-- The filtering host can use the signed low and high selector
evaluators directly, once their joint normalization is proved on the
scheduled requests. -/
theorem blockMajorAllEdges_of_selectors (rounds : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ threshold : ℕ, 2 ≤ threshold ∧
      ∀ (U gapBits n blockSize : ℕ), 0 < U → 0 < blockSize → Real.log U ≤ 4*c*gapBits →
      ∀ (ab bc ac : List ℤ) (depth : ℕ → ℕ) (width : ℕ → ℤ)
          (low high : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ),
      (∀ pair < n*n, ∀ k < n,
        (ab.getD pair 0 + bc.getD (pair%n*n+k) 0 + ac.getD (pair/n*n+k) 0).natAbs ≤ U) →
      (∀ m : ℕ, m ≠ 0 → ∀ index < (n+blockSize-1)/blockSize*(n*n),
        let pair := index % (n*n)
        let residue := ab.getD pair 0 % (m : ℤ)
        let row := residue % width m
        let col := residue / width m
        low m (index/(n*n)) pair row col + high m (index/(n*n)) pair row col =
          (4 : ℤ)^(depth m) * (blockMajorModularCount n blockSize m ab bc ac index : ℤ)) →
      ∀ pair < n*n, pair ∈ blockMajorAllEdges threshold U gapBits n blockSize rounds
        (fun m => foldedSelectorPayload n blockSize m (depth m) ab bc ac (width m) (low m) (high m)) ↔
        ∃ k < n, ab.getD pair 0 + bc.getD (pair%n*n+k) 0 + ac.getD (pair/n*n+k) 0 = 0 := by
  obtain ⟨c, hc, threshold, ht, exactEdges⟩ := blockMajorAllEdges_exact rounds
  refine ⟨c, hc, threshold, ht, ?_⟩
  intro U gapBits n blockSize hU hs hbits ab bc ac depth width low high bound scaled
  exact exactEdges U gapBits n blockSize hU hs hbits ab bc ac _ bound
    (fun m index hi => foldedSelectorPayload_get n blockSize m (depth m) ab bc ac
      (width m) (low m) (high m) index hi (fun hm => scaled m hm index hi))

/-- The factors may change at every read, including a fully folded read with
cyclic factor one. The classifier receives the original modular count in each case. -/
theorem classifyCyclicFoldedReadout_sound {K : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (block : Finset K) (A B : K → ℤ) (T : ℤ) (width height : ℕ → ℤ)
    (fold cyclic read : ℕ → ℕ) (m P U cutoff : ℕ) (hm : 0 < m)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ k ∈ block, (A k+B k-T).natAbs ≤ U)
    (factor : ∀ v, 0 < v → fold v * cyclic v = v ∧ (fold v).Coprime (cyclic v))
    (fit : ∀ v, 0 < v → 0 < width v ∧ (fold v : ℤ) ≤ height v * width v)
    (entries : ∀ v, ∀ hd : 0 < fold v, ∀ hq : 0 < cyclic v,
      read v = @cyclicFoldedEntry K block A B T (width v) (fold v) (cyclic v) ⟨hd.ne'⟩ ⟨hq.ne'⟩) :
    let c := classifyReadout pool hne read m cutoff
    (c = .yes → ∃ k ∈ block, A k+B k = T) ∧
      (c = .no → ∀ k ∈ block, A k+B k ≠ T) := by
  apply classifyEqualityReadout_sound pool hne block A B T read m P U cutoff hm
    hP next prime large bound
  intro v hv
  obtain ⟨hprod, hcop⟩ := factor v hv
  have hpos : 0 < fold v * cyclic v := by simpa only [hprod] using hv
  have hd := Nat.pos_of_mul_pos_right hpos
  have hq := Nat.pos_of_mul_pos_left hpos
  rw [entries v hd hq]
  have hcount := @cyclicFoldedEntry_eq_count K block A B T (width v) (height v)
    (fold v) (cyclic v) ⟨hd.ne'⟩ ⟨hq.ne'⟩ hcop (fit v hv).1 (fit v hv).2
  simpa only [hprod] using hcount

open Classical in
/-- For one owner group and coefficient, use only rows routed to this group
and requesting this coefficient. Job columns share the same selector. -/
noncomputable def alignedOwnerCoefficientProduct
    {B G Q L J R : Type*} {K : G → Type*} [Fintype B] [∀ g, Fintype (K g)] [DecidableEq G] [Semiring R]
    (copied : G → B → Prop) (key : ∀ g, B → K g)
    (route : Q → Finset G) (request : Q → L)
    (select : Q → ∀ g, K g → Prop) (value : B → L → J → R) (group : G) (ell : L) :
    Matrix {q // group ∈ route q ∧ request q = ell} J R :=
  let selector : Matrix {q // group ∈ route q ∧ request q = ell} (K group) R :=
    fun q k => if select q.val group k then 1 else 0
  let columns : Matrix (K group) J R :=
    fun k j => alignedCompressedOwnerValue copied key (fun b => value b ell j) group k
  selector * columns

open Classical in
/-- Summing the selected matrix entries over the routed groups recovers
the requested coefficient at every job column. -/
theorem alignedOwnerCoefficientProduct_readout
    {B G Q L J R : Type*} {K : G → Type*} [Fintype B] [Fintype G] [∀ g, Fintype (K g)]
    [DecidableEq G] [Semiring R]
    (copied : G → B → Prop) (key : ∀ g, B → K g)
    (route : Q → Finset G) (request : Q → L)
    (select : Q → ∀ g, K g → Prop) (value : B → L → J → R)
    (incident : Q → B → Prop) (owner : Q → B → G)
    (hcopy : ∀ q b, incident q b → copied (owner q b) b)
    (hselect : ∀ q group b, copied group b →
      (select q group (key group b) ↔ incident q b ∧ owner q b = group))
    (hroute : ∀ q group k, select q group k → group ∈ route q)
    (q : Q) (j : J) :
    (∑ group ∈ (route q).attach,
      alignedOwnerCoefficientProduct copied key route request select value group.val
        (request q) ⟨q, group.property, rfl⟩ j) =
      ∑ b, if incident q b then value b (request q) j else 0 := by
  let work := fun g => ∑ k, if select q g k then
    alignedCompressedOwnerValue copied key (fun b => value b (request q) j) g k else 0
  calc
    _ = ∑ group ∈ (route q).attach, work group.val := by
      apply Finset.sum_congr rfl
      intro group _
      simp only [alignedOwnerCoefficientProduct, work]
      apply Finset.sum_congr rfl
      intro k _
      split <;> simp_all
    _ = ∑ group ∈ route q, work group := Finset.sum_attach _ _
    _ = ∑ group, work group := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro group _ hnot
      unfold work
      apply Finset.sum_eq_zero
      intro k _
      exact if_neg (fun h => hnot (hroute q group k h))
    _ = _ := alignedCompressedOwner_sum copied key (incident q) (owner q) (select q)
      (fun b => value b (request q) j) (hcopy q) (hselect q)

open Classical in
/-- Splitting rows by coefficient preserves the total number of routed
query rows across all selector products. -/
theorem alignedOwnerCoefficientRows_count {Q G L : Type*}
    [Fintype Q] [Fintype G] [Fintype L] [DecidableEq G]
    (route : Q → Finset G) (request : Q → L) :
    (∑ g : G, ∑ ell : L, Fintype.card {q // g ∈ route q ∧ request q = ell}) =
      ∑ q : Q, (route q).card := by
  simp_rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [show (∑ g : G, ∑ ell : L, ∑ q : Q, if g ∈ route q ∧ request q = ell then 1 else 0) =
      ∑ q : Q, ∑ g : G, ∑ ell : L, if g ∈ route q ∧ request q = ell then 1 else 0 by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset L)) (t := (Finset.univ : Finset Q))]
    exact Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [← show Finset.univ.filter (fun g => g ∈ route q) = route q by ext g; simp,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : g ∈ route q <;> simp [hg, eq_comm]

open Classical in
/-- Aggregate rectangular product costs with a separate startup for each
coefficient and a row charge only for routed requests. The local product
bound is supplied by the chosen multiplication algorithm. -/
theorem alignedOwnerCoefficientWork_le {Q G L : Type*}
    [Fintype Q] [Fintype G] [Fintype L] [DecidableEq G]
    (route : Q → Finset G) (request : Q → L)
    (size : G → ℕ) (work : G → L → ℝ)
    (jobs maximum total rowBound : ℕ) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hmax : ∀ g, size g ≤ maximum) (htotal : ∑ g, size g ≤ total)
    (hroute : ∀ q, (route q).card ≤ rowBound)
    (hwork : ∀ g ell, work g ell ≤ (jobs : ℝ) *
      ((size g : ℝ) * (size g : ℝ)^α +
        (Fintype.card {q // g ∈ route q ∧ request q = ell} : ℝ) * (size g : ℝ)^β)) :
    (∑ g, ∑ ell, work g ell) ≤ (jobs : ℝ) *
      ((Fintype.card L : ℝ) * total * (maximum : ℝ)^α +
        (Fintype.card Q : ℝ) * rowBound * (maximum : ℝ)^β) := by
  let rows := fun g ell => Fintype.card {q // g ∈ route q ∧ request q = ell}
  have hlocal (g : G) (ell : L) :
      work g ell ≤ (jobs : ℝ) *
        ((size g : ℝ) * (maximum : ℝ)^α + (rows g ell : ℝ) * (maximum : ℝ)^β) := by
    apply (hwork g ell).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add <;> apply mul_le_mul_of_nonneg_left _ (by positivity) <;>
      apply Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmax g)
    · exact hα
    · exact hβ
  have hrows : (∑ g, ∑ ell, rows g ell) ≤ Fintype.card Q * rowBound := by
    rw [show (∑ g, ∑ ell, rows g ell) = ∑ q, (route q).card from
      alignedOwnerCoefficientRows_count route request]
    simpa using (Finset.sum_le_sum
      (s := (Finset.univ : Finset Q)) (fun q _ => hroute q))
  calc
    _ ≤ ∑ g, ∑ ell, (jobs : ℝ) *
        ((size g : ℝ) * (maximum : ℝ)^α + (rows g ell : ℝ) * (maximum : ℝ)^β) :=
      Finset.sum_le_sum (fun g _ => Finset.sum_le_sum (fun ell _ => hlocal g ell))
    _ = (jobs : ℝ) * (((∑ g, size g : ℕ) : ℝ) * Fintype.card L * (maximum : ℝ)^α +
        ((∑ g, ∑ ell, rows g ell : ℕ) : ℝ) * (maximum : ℝ)^β) := by
      simp_rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_add_distrib]
      simp only [Nat.cast_sum, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · rw [mul_comm ((∑ g, size g : ℕ) : ℝ)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast htotal) (by positivity)) (by positivity)
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrows) (by positivity)

/-- Rounding a real tile width down to a positive integer loses at most
a factor of two when the requested width is at least one. -/
theorem alignedTile_floor_half (x : ℝ) (hx : 1 ≤ x) :
    x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have hfloor := Nat.lt_floor_add_one x
  have hone : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    have hn : 1 ≤ ⌊x⌋₊ := by
      by_contra! hz
      have he : ⌊x⌋₊ = 0 := by omega
      rw [he, Nat.cast_zero] at hfloor
      linarith
    exact_mod_cast hn
  linarith

/-- The ceiling number of rectangular tiles gives a startup and a
per-row term. This lemma charges the tiles at the supplied scalar cost. -/
theorem alignedRectangularTileWork_le (rows jobs : ℕ) (A a k W C : ℝ)
    (hA : 1 ≤ A) (ha : 0 ≤ a) (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hjobs : A^k ≤ (jobs : ℝ)) :
    let rowTile := ⌊A^a⌋₊
    let colTile := ⌊A^k⌋₊
    (⌈(rows : ℝ) / rowTile⌉₊ : ℝ) * (⌈(jobs : ℝ) / colTile⌉₊ : ℝ) * (C * A^W) ≤
      8 * C * (jobs : ℝ) * (A^(W-k) + (rows : ℝ) * A^(W-k-a)) := by
  dsimp only
  have hAp : 0 < A := by linarith
  have hrow : 1 ≤ A^a := Real.one_le_rpow hA ha
  have hcol : 1 ≤ A^k := Real.one_le_rpow hA hk
  have hrf := alignedTile_floor_half (A^a) hrow
  have hcf := alignedTile_floor_half (A^k) hcol
  have hrp : 0 < (⌊A^a⌋₊ : ℝ) := by linarith
  have hcp : 0 < (⌊A^k⌋₊ : ℝ) := by linarith
  have hr : (⌈(rows : ℝ) / ⌊A^a⌋₊⌉₊ : ℝ) ≤ 1 + 2 * ((rows : ℝ) / A^a) := by
    have h := (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg rows) hrp.le)).le
    have hd := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) rows)
      (by positivity : 0 < A^a / 2) hrf
    rw [div_div_eq_mul_div, mul_comm (rows : ℝ) 2, mul_div_assoc] at hd
    linarith
  have hc : (⌈(jobs : ℝ) / ⌊A^k⌋₊⌉₊ : ℝ) ≤ 4 * ((jobs : ℝ) / A^k) := by
    have h := (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg jobs) hcp.le)).le
    have hd := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) jobs)
      (by positivity : 0 < A^k / 2) hcf
    rw [div_div_eq_mul_div, mul_comm (jobs : ℝ) 2, mul_div_assoc] at hd
    have hj : (1 : ℝ) ≤ (jobs : ℝ) / A^k :=
      (le_div_iff₀ (by positivity : 0 < A^k)).mpr (by simpa using hjobs)
    linarith
  calc
    _ ≤ (1 + 2 * ((rows : ℝ) / A^a)) * (4 * ((jobs : ℝ) / A^k)) * (C * A^W) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hr hc (by positivity) (by positivity)) (by positivity)
    _ ≤ (2 + 2 * ((rows : ℝ) / A^a)) * (4 * ((jobs : ℝ) / A^k)) * (C * A^W) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hAp, Real.rpow_sub hAp, Real.rpow_sub hAp]
      ring

theorem alignedTileCount_eq_ceil (n width : ℕ) (hw : 0 < width) :
    n ⌈/⌉ width = ⌈(n : ℝ) / width⌉₊ := by
  apply eq_of_forall_ge_iff
  intro k
  rw [ceilDiv_le_iff_le_smul hw, Nat.ceil_le, div_le_iff₀ (by exact_mod_cast hw)]
  change n ≤ width * k ↔ _
  rw [mul_comm (k : ℝ)]
  exact_mod_cast (Iff.rfl : n ≤ width * k ↔ n ≤ width * k)

/-- Locate the tile containing an existing matrix row or column. -/
def alignedTileIndex {n : ℕ} (width : ℕ) (hw : 0 < width) (i : Fin n) :
    Fin (n ⌈/⌉ width) :=
  ⟨i.val / width, by
    rw [alignedTileCount_eq_ceil n width hw]
    apply Nat.lt_ceil.mpr
    apply (lt_div_iff₀ (by exact_mod_cast hw)).mpr
    exact_mod_cast (Nat.div_mul_le_self i.val width).trans_lt i.isLt⟩

/-- Materialize the products of padded row and column tiles once. -/
def alignedRectangularTiles {R : Type*} [Zero R]
    {rows inner cols : ℕ} (height width : ℕ)
    (kernel : Matrix (Fin height) (Fin inner) R → Matrix (Fin inner) (Fin width) R →
      Matrix (Fin height) (Fin width) R)
    (left : Matrix (Fin rows) (Fin inner) R) (right : Matrix (Fin inner) (Fin cols) R) :
    Vector (Vector (Matrix (Fin height) (Fin width) R) (cols ⌈/⌉ width))
      (rows ⌈/⌉ height) :=
  Vector.ofFn fun r => Vector.ofFn fun c =>
    kernel
      (fun i z => if hi : r.val * height + i.val < rows then left ⟨_,hi⟩ z else 0)
      (fun z j => if hj : c.val * width + j.val < cols then right z ⟨_,hj⟩ else 0)

set_option backward.isDefEq.respectTransparency false in
theorem alignedRectangularTiles_get {R : Type*} [Semiring R]
    {rows inner cols : ℕ} (height width : ℕ) (hh : 0 < height) (hw : 0 < width)
    (kernel : Matrix (Fin height) (Fin inner) R → Matrix (Fin inner) (Fin width) R →
      Matrix (Fin height) (Fin width) R)
    (hkernel : ∀ left right, kernel left right = left * right)
    (left : Matrix (Fin rows) (Fin inner) R) (right : Matrix (Fin inner) (Fin cols) R)
    (i : Fin rows) (j : Fin cols) :
    let tiles := alignedRectangularTiles height width kernel left right
    ((tiles.get (alignedTileIndex height hh i)).get (alignedTileIndex width hw j))
      ⟨i.val % height, Nat.mod_lt _ hh⟩ ⟨j.val % width, Nat.mod_lt _ hw⟩ = (left * right) i j := by
  dsimp only
  simp only [alignedRectangularTiles, alignedVector_get_ofFn]
  rw [hkernel, Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro z _
  have hi : i.val / height * height + i.val % height = i.val := by
    simpa [Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div i.val height
  have hj : j.val / width * width + j.val % width = j.val := by
    simpa [Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div j.val width
  simp only [alignedTileIndex, hi, hj, i.isLt, j.isLt, dite_true]

theorem alignedRectangularTileCountWork_le (rows jobs : ℕ) (A a k W C : ℝ)
    (hA : 1 ≤ A) (ha : 0 ≤ a) (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hjobs : A^k ≤ (jobs : ℝ)) :
    ((rows ⌈/⌉ ⌊A^a⌋₊ : ℕ) : ℝ) * ((jobs ⌈/⌉ ⌊A^k⌋₊ : ℕ) : ℝ) * (C * A^W) ≤
      8 * C * (jobs : ℝ) * (A^(W-k) + (rows : ℝ) * A^(W-k-a)) := by
  have hp (x : ℝ) (hx : 0 ≤ x) : 0 < ⌊A^x⌋₊ := by
    have h := alignedTile_floor_half (A^x) (Real.one_le_rpow hA hx)
    have hr : (0 : ℝ) < ⌊A^x⌋₊ := by
      have ha' : 0 < A^x := by positivity
      linarith
    exact_mod_cast hr
  rw [alignedTileCount_eq_ceil _ _ (hp a ha), alignedTileCount_eq_ceil _ _ (hp k hk)]
  exact alignedRectangularTileWork_le rows jobs A a k W C hA ha hk hC hjobs

/-- Coefficient arrays of a fixed bilinear multiplication formula. -/
structure RectangularBilinearFormula (R I K J T : Type*) where
  leftWeight : T → I × K → R
  rightWeight : T → K × J → R
  outputWeight : I × J → T → R

/-- Share the linear forms and their scalar products across output entries. -/
def RectangularBilinearFormula.eval {R I K J T : Type*} [CommSemiring R]
    [Fintype I] [Fintype K] [Fintype J] [Fintype T]
    (f : RectangularBilinearFormula R I K J T)
    (A : Matrix I K R) (B : Matrix K J R) : Matrix I J R :=
  let leftForms := fun t => ∑ p : I × K, f.leftWeight t p * A p.1 p.2
  let rightForms := fun t => ∑ q : K × J, f.rightWeight t q * B q.1 q.2
  let products := fun t => leftForms t * rightForms t
  fun i j => ∑ t, f.outputWeight (i,j) t * products t

/-- A finite coefficient check suffices to verify a scaled bilinear formula on
all inputs. The coefficient of a pair of matrix entries is the scale precisely
when they form the requested output through a common inner index. -/
theorem RectangularBilinearFormula.eval_scaled {R I K J T : Type*} [CommSemiring R]
    [Fintype I] [Fintype K] [Fintype J] [Fintype T] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (f : RectangularBilinearFormula R I K J T) (scale : R)
    (h : ∀ i j (p : I × K) (q : K × J),
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then scale else 0)
    (A : Matrix I K R) (B : Matrix K J R) (i : I) (j : J) :
    f.eval A B i j = scale * (A * B) i j := by
  unfold RectangularBilinearFormula.eval
  dsimp only
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ p : I × K, ∑ q : K × J, ∑ t,
        (f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) *
          (A p.1 p.2 * B q.1 q.2) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro t _
      ac_rfl
    _ = ∑ p : I × K, ∑ q : K × J,
        (if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then scale else 0) * (A p.1 p.2 * B q.1 q.2) := by
      simp_rw [← Finset.sum_mul, h]
    _ = _ := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      simp only [Fintype.sum_prod_type]
      simp [ite_and, Finset.sum_ite_eq, eq_comm]

theorem RectangularBilinearFormula.eval_correct {R I K J T : Type*} [CommSemiring R]
    [Fintype I] [Fintype K] [Fintype J] [Fintype T] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (f : RectangularBilinearFormula R I K J T)
    (h : ∀ i j (p : I × K) (q : K × J),
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0)
    (A : Matrix I K R) (B : Matrix K J R) : f.eval A B = A * B := by
  ext i j
  simpa using f.eval_scaled 1 h A B i j

/-- Tensor two fixed formulas by multiplying their corresponding weights. -/
def RectangularBilinearFormula.tensor {R I K J T I' K' J' T' : Type*} [Mul R]
    (f : RectangularBilinearFormula R I K J T) (g : RectangularBilinearFormula R I' K' J' T') :
    RectangularBilinearFormula R (I × I') (K × K') (J × J') (T × T') where
  leftWeight t p :=
    f.leftWeight t.1 (p.1.1,p.2.1) * g.leftWeight t.2 (p.1.2,p.2.2)
  rightWeight t q :=
    f.rightWeight t.1 (q.1.1,q.2.1) * g.rightWeight t.2 (q.1.2,q.2.2)
  outputWeight ij t :=
    f.outputWeight (ij.1.1,ij.2.1) t.1 * g.outputWeight (ij.1.2,ij.2.2) t.2

theorem RectangularBilinearFormula.tensor_coeff {R I K J T I' K' J' T' : Type*}
    [CommSemiring R] [Fintype T] [Fintype T']
    [DecidableEq I] [DecidableEq K] [DecidableEq J] [DecidableEq I'] [DecidableEq K'] [DecidableEq J']
    (f : RectangularBilinearFormula R I K J T) (g : RectangularBilinearFormula R I' K' J' T')
    (hf : ∀ i j (p : I × K) (q : K × J),
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0)
    (hg : ∀ i j (p : I' × K') (q : K' × J'),
      (∑ t, g.outputWeight (i,j) t * g.leftWeight t p * g.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0)
    (i : I × I') (j : J × J') (p : (I × I') × (K × K')) (q : (K × K') × (J × J')) :
    (∑ t, (f.tensor g).outputWeight (i,j) t *
      (f.tensor g).leftWeight t p * (f.tensor g).rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0 := by
  simp only [RectangularBilinearFormula.tensor, Fintype.sum_prod_type]
  calc
    _ = (∑ t, f.outputWeight (i.1,j.1) t * f.leftWeight t (p.1.1,p.2.1) *
        f.rightWeight t (q.1.1,q.2.1)) *
      (∑ t, g.outputWeight (i.2,j.2) t * g.leftWeight t (p.1.2,p.2.2) *
        g.rightWeight t (q.1.2,q.2.2)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ac_rfl
    _ = _ := by
      rw [hf, hg]
      simp only [Prod.ext_iff]
      simp only [show ((p.1.1 = i.1 ∧ p.1.2 = i.2) ∧ (q.2.1 = j.1 ∧ q.2.2 = j.2) ∧
          p.2.1 = q.1.1 ∧ p.2.2 = q.1.2) ↔
        (p.1.1 = i.1 ∧ q.2.1 = j.1 ∧ p.2.1 = q.1.1) ∧
          (p.1.2 = i.2 ∧ q.2.2 = j.2 ∧ p.2.2 = q.1.2) by tauto]
      split <;> split <;> simp_all

/-- Apply a product of two coefficient maps with two successive matrix
products. The intermediate index changes one axis at a time. -/
def alignedTensorLinearPasses {R A B C D : Type*} [Semiring R] [Fintype C] [Fintype D]
    (u : Matrix A C R) (v : Matrix B D R) (input : Matrix C D R) : Matrix A B R :=
  let middle := u * input
  middle * v.transpose

/-- The staged passes realize the full tensor-product map. -/
theorem alignedTensorLinearPasses_apply {R A B C D : Type*} [CommSemiring R]
    [Fintype C] [Fintype D]
    (u : Matrix A C R) (v : Matrix B D R) (input : Matrix C D R) (i : A) (j : B) :
    alignedTensorLinearPasses u v input i j =
      ∑ x : C × D, (u i x.1 * v j x.2) * input x.1 x.2 := by
  unfold alignedTensorLinearPasses
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ac_rfl

/-- Reference semantics for applying a fixed coefficient map along each
axis of an input. -/
def alignedTensorLinearPower {R A B : Type*} [Semiring R] [Fintype B]
    (weight : A → B → R) :
    (n : ℕ) → ((Fin n → B) → R) → (Fin n → A) → R
  | 0, input, _ => input Fin.elim0
  | n+1, input, out =>
    let middle := fun b => alignedTensorLinearPower weight n (fun tail => input (Fin.cons b tail))
    ∑ b, weight (out 0) b * middle b (Fin.tail out)

theorem alignedTensorLinearPower_apply {R A B : Type*} [CommSemiring R] [Fintype B]
    (weight : A → B → R) (n : ℕ) (input : (Fin n → B) → R) (out : Fin n → A) :
    alignedTensorLinearPower weight n input out =
      ∑ x : Fin n → B, (∏ i, weight (out i) (x i)) * input x := by
  induction n with
  | zero =>
    rw [alignedTensorLinearPower, Fintype.sum_eq_single Fin.elim0]
    · simp
    · intro x hx
      exact (hx (funext fun i => i.elim0)).elim
  | succ n ih =>
    rw [alignedTensorLinearPower]
    simp_rw [ih, Finset.mul_sum]
    calc
      _ = ∑ x : B × (Fin n → B),
          weight (out 0) x.1 * ((∏ i, weight (Fin.tail out i) (x.2 i)) * input (Fin.cons x.1 x.2)) :=
        (Fintype.sum_prod_type _).symm
      _ = _ := by
        apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => B)) _ _
        intro x
        let word : Fin (n+1) → B := Fin.cons x.1 x.2
        change _ = (∏ i, weight (out i) (word i)) * input word
        rw [Fin.prod_univ_succ]
        simp only [word, Fin.cons_zero, Fin.cons_succ, Fin.tail]
        ac_rfl

/-- Materialize the intermediate transforms for the fixed first input
letter, then evaluate all output words from those saved arrays. -/
def alignedTensorLinearArray {R : Type*} [Semiring R] {a b : ℕ} (weight : Fin a → Fin b → R) :
    (n : ℕ) → ((Fin n → Fin b) → R) → Vector R (a^n)
  | 0, input => Vector.ofFn fun _ => input Fin.elim0
  | n+1, input =>
    let middle : Vector (Vector R (a^n)) b := Vector.ofFn fun digit =>
      alignedTensorLinearArray weight n (fun tail => input (Fin.cons digit tail))
    Vector.ofFn fun index =>
      let out := (alignedWordRank (Equiv.refl (Fin a)) (n+1)).symm index
      let tail := alignedWordRank (Equiv.refl (Fin a)) n (Fin.tail out)
      ∑ digit, weight (out 0) digit * (middle.get digit).get tail

theorem alignedTensorLinearArray_get {R : Type*} [Semiring R] {a b : ℕ}
    (weight : Fin a → Fin b → R) (n : ℕ) (input : (Fin n → Fin b) → R)
    (out : Fin n → Fin a) :
    (alignedTensorLinearArray weight n input).get (alignedWordRank (Equiv.refl (Fin a)) n out) =
      alignedTensorLinearPower weight n input out := by
  induction n with
  | zero => rw [alignedTensorLinearArray, alignedVector_get_ofFn, alignedTensorLinearPower]
  | succ n ih =>
    rw [alignedTensorLinearArray, alignedVector_get_ofFn, alignedTensorLinearPower]
    simp only [Equiv.symm_apply_apply, alignedVector_get_ofFn, ih]

/-- The digitwise tensor power of a rectangular formula. -/
def RectangularBilinearFormula.power {R I K J T : Type*} [CommMonoid R]
    (f : RectangularBilinearFormula R I K J T) (n : ℕ) :
    RectangularBilinearFormula R (Fin n → I) (Fin n → K) (Fin n → J) (Fin n → T) where
  leftWeight t p := ∏ s, f.leftWeight (t s) (p.1 s,p.2 s)
  rightWeight t q := ∏ s, f.rightWeight (t s) (q.1 s,q.2 s)
  outputWeight ij t := ∏ s, f.outputWeight (ij.1 s,ij.2 s) (t s)

theorem RectangularBilinearFormula.power_coeff_scaled {R I K J T : Type*}
    [CommSemiring R] [Fintype T] [DecidableEq I] [DecidableEq K] [DecidableEq J]
    (f : RectangularBilinearFormula R I K J T) (scale : R)
    (hf : ∀ i j (p : I × K) (q : K × J),
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then scale else 0)
    (n : ℕ) (i : Fin n → I) (j : Fin n → J)
    (p : (Fin n → I) × (Fin n → K)) (q : (Fin n → K) × (Fin n → J)) :
    (∑ t, (f.power n).outputWeight (i,j) t *
      (f.power n).leftWeight t p * (f.power n).rightWeight t q) =
      if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then scale^n else 0 := by
  simp only [RectangularBilinearFormula.power, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (s : Fin n) (t : T) =>
    f.outputWeight (i s,j s) t * f.leftWeight t (p.1 s,p.2 s) * f.rightWeight t (q.1 s,q.2 s))]
  simp_rw [hf]
  by_cases h : p.1 = i ∧ q.2 = j ∧ p.2 = q.1
  · simp [h]
  · rw [if_neg h]
    have he : ∃ s : Fin n, ¬ (p.1 s = i s ∧ q.2 s = j s ∧ p.2 s = q.1 s) := by
      by_contra hn
      push Not at hn
      exact h ⟨funext fun s => (hn s).1, funext fun s => (hn s).2.1, funext fun s => (hn s).2.2⟩
    obtain ⟨s, hs⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

theorem RectangularBilinearFormula.power_coeff {R I K J T : Type*}
    [CommSemiring R] [Fintype T] [DecidableEq I] [DecidableEq K] [DecidableEq J]
    (f : RectangularBilinearFormula R I K J T)
    (hf : ∀ i j (p : I × K) (q : K × J),
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0)
    (n : ℕ) (i : Fin n → I) (j : Fin n → J)
    (p : (Fin n → I) × (Fin n → K)) (q : (Fin n → K) × (Fin n → J)) :
    (∑ t, (f.power n).outputWeight (i,j) t *
      (f.power n).leftWeight t p * (f.power n).rightWeight t q) =
      if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0 := by
  simpa using f.power_coeff_scaled 1 hf n i j p q

/-- Evaluate the tensor power by the two input transforms, coordinatewise
scalar products, and the output transform. -/
def RectangularBilinearFormula.evalPower {R I K J T : Type*}
    [CommSemiring R] [Fintype I] [Fintype K] [Fintype J] [Fintype T]
    (f : RectangularBilinearFormula R I K J T) (n : ℕ)
    (A : Matrix (Fin n → I) (Fin n → K) R)
    (B : Matrix (Fin n → K) (Fin n → J) R) : Matrix (Fin n → I) (Fin n → J) R :=
  let leftForms := alignedTensorLinearPower f.leftWeight n (fun p => A (fun s => (p s).1) (fun s => (p s).2))
  let rightForms := alignedTensorLinearPower f.rightWeight n (fun q => B (fun s => (q s).1) (fun s => (q s).2))
  let products := fun t => leftForms t * rightForms t
  fun i j => alignedTensorLinearPower f.outputWeight n products (fun s => (i s,j s))

theorem RectangularBilinearFormula.evalPower_eq {R I K J T : Type*}
    [CommSemiring R] [Fintype I] [Fintype K] [Fintype J] [Fintype T]
    (f : RectangularBilinearFormula R I K J T) (n : ℕ)
    (A : Matrix (Fin n → I) (Fin n → K) R)
    (B : Matrix (Fin n → K) (Fin n → J) R) :
    f.evalPower n A B = (f.power n).eval A B := by
  ext i j
  unfold RectangularBilinearFormula.evalPower RectangularBilinearFormula.eval
  dsimp only
  rw [alignedTensorLinearPower_apply]
  apply Finset.sum_congr rfl
  intro t _
  simp only [RectangularBilinearFormula.power, alignedTensorLinearPower_apply]
  congr 1
  congr 1
  · exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => I) (fun _ => K))
      _ _ (fun _ => rfl)
  · exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => K) (fun _ => J))
      _ _ (fun _ => rfl)

theorem RectangularBilinearFormula.evalPower_correct {R I K J T : Type*}
    [CommSemiring R] [Fintype I] [Fintype K] [Fintype J] [Fintype T]
    [DecidableEq I] [DecidableEq K] [DecidableEq J]
    (f : RectangularBilinearFormula R I K J T)
    (hf : ∀ i j (p : I × K) (q : K × J),
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0)
    (n : ℕ) (A : Matrix (Fin n → I) (Fin n → K) R)
    (B : Matrix (Fin n → K) (Fin n → J) R) :
    f.evalPower n A B = A * B := by
  rw [f.evalPower_eq]
  exact (f.power n).eval_correct (f.power_coeff hf n) A B

/-- The finite-index implementation stores both input transforms and the
coordinatewise products before evaluating the output transform. -/
def RectangularBilinearFormula.evalPowerArray {R : Type*} [CommSemiring R]
    {i₀ k₀ j₀ r₀ : ℕ}
    (f : RectangularBilinearFormula R (Fin i₀) (Fin k₀) (Fin j₀) (Fin r₀)) (n : ℕ)
    (A : Matrix (Fin n → Fin i₀) (Fin n → Fin k₀) R)
    (B : Matrix (Fin n → Fin k₀) (Fin n → Fin j₀) R) :
    Matrix (Fin n → Fin i₀) (Fin n → Fin j₀) R :=
  let rank := alignedWordRank (Equiv.refl (Fin r₀)) n
  let outRank := alignedWordRank (Equiv.refl (Fin (i₀*j₀))) n
  let leftForms := alignedTensorLinearArray
    (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) n
    (fun p => A (fun s => (finProdFinEquiv.symm (p s)).1) (fun s => (finProdFinEquiv.symm (p s)).2))
  let rightForms := alignedTensorLinearArray
    (fun t q => f.rightWeight t (finProdFinEquiv.symm q)) n
    (fun q => B (fun s => (finProdFinEquiv.symm (q s)).1) (fun s => (finProdFinEquiv.symm (q s)).2))
  let products := Vector.ofFn fun t => leftForms.get t * rightForms.get t
  let output := alignedTensorLinearArray (fun p t => f.outputWeight (finProdFinEquiv.symm p) t)
    n (fun t => products.get (rank t))
  fun i j => output.get (outRank (fun s => finProdFinEquiv (i s,j s)))

theorem alignedTensorLinearPower_reindex_input {R A B C : Type*}
    [CommSemiring R] [Fintype B] [Fintype C] (e : B ≃ C) (weight : A → B → R)
    (n : ℕ) (input : (Fin n → B) → R) (out : Fin n → A) :
    alignedTensorLinearPower (fun a c => weight a (e.symm c)) n
      (fun word => input (fun s => e.symm (word s))) out =
        alignedTensorLinearPower weight n input out := by
  rw [alignedTensorLinearPower_apply, alignedTensorLinearPower_apply]
  exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) e.symm) _ _ (fun _ => rfl)

set_option backward.isDefEq.respectTransparency false in
theorem RectangularBilinearFormula.evalPowerArray_eq {R : Type*} [CommSemiring R]
    {i₀ k₀ j₀ r₀ : ℕ}
    (f : RectangularBilinearFormula R (Fin i₀) (Fin k₀) (Fin j₀) (Fin r₀)) (n : ℕ)
    (A : Matrix (Fin n → Fin i₀) (Fin n → Fin k₀) R)
    (B : Matrix (Fin n → Fin k₀) (Fin n → Fin j₀) R) :
    f.evalPowerArray n A B = f.evalPower n A B := by
  ext i j
  unfold RectangularBilinearFormula.evalPowerArray RectangularBilinearFormula.evalPower
  simp only [alignedTensorLinearArray_get, alignedVector_get_ofFn]
  have hl := alignedTensorLinearPower_reindex_input
    (finProdFinEquiv : Fin i₀ × Fin k₀ ≃ Fin (i₀*k₀)) f.leftWeight n
    (fun p => A (fun s => (p s).1) (fun s => (p s).2))
  have hr := alignedTensorLinearPower_reindex_input
    (finProdFinEquiv : Fin k₀ × Fin j₀ ≃ Fin (k₀*j₀)) f.rightWeight n
    (fun q => B (fun s => (q s).1) (fun s => (q s).2))
  simp only [hl, hr, alignedTensorLinearPower_apply, Equiv.symm_apply_apply]

theorem RectangularBilinearFormula.evalPowerArray_correct {R : Type*} [CommSemiring R]
    {i₀ k₀ j₀ r₀ : ℕ}
    (f : RectangularBilinearFormula R (Fin i₀) (Fin k₀) (Fin j₀) (Fin r₀))
    (hf : ∀ i j (p : Fin i₀ × Fin k₀) (q : Fin k₀ × Fin j₀),
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0)
    (n : ℕ) (A : Matrix (Fin n → Fin i₀) (Fin n → Fin k₀) R)
    (B : Matrix (Fin n → Fin k₀) (Fin n → Fin j₀) R) :
    f.evalPowerArray n A B = A * B := by
  rw [f.evalPowerArray_eq, f.evalPower_correct hf]

/-- Scalar arithmetic for the materialized transform. At each level there
are `b` recursive arrays and `a^(n+1)` length-`b` dot products. This
allows one addition and one multiplication for every dot-product term. -/
def alignedTensorLinearScalarWork (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b * alignedTensorLinearScalarWork a b n + 2*b*a^(n+1)

theorem alignedTensorLinearScalarWork_le (a b r n : ℕ) (ha : a ≤ r) (hb : b ≤ r) :
    alignedTensorLinearScalarWork a b n ≤ 2*b*n*r^n := by
  induction n with
  | zero => simp [alignedTensorLinearScalarWork]
  | succ n ih =>
    rw [alignedTensorLinearScalarWork]
    calc
      _ ≤ r * (2*b*n*r^n) + 2*b*r^(n+1) :=
        Nat.add_le_add (Nat.mul_le_mul hb ih)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
      _ = _ := by rw [Nat.pow_succ]; ring

/-- Scalar arithmetic of the two input transforms, the retained scalar
products, and the output transform. -/
def alignedBilinearPowerScalarWork (i k j r n : ℕ) : ℕ :=
  alignedTensorLinearScalarWork r (i*k) n + alignedTensorLinearScalarWork r (k*j) n +
    r^n + alignedTensorLinearScalarWork (i*j) r n

/-- When the formula rank dominates the three array dimensions, the
materialized tensor evaluator pays a linear factor in depth over `r^n`. -/
theorem alignedBilinearPowerScalarWork_le (i k j r n : ℕ)
    (ha : i*k ≤ r) (hb : k*j ≤ r) (hc : i*j ≤ r) :
    alignedBilinearPowerScalarWork i k j r n ≤
      (2 * (i*k + k*j + r) * n + 1) * r^n := by
  unfold alignedBilinearPowerScalarWork
  calc
    _ ≤ 2*(i*k)*n*r^n + 2*(k*j)*n*r^n + r^n + 2*r*n*r^n :=
      Nat.add_le_add (Nat.add_le_add_right
        (Nat.add_le_add (alignedTensorLinearScalarWork_le _ _ _ _ le_rfl ha)
          (alignedTensorLinearScalarWork_le _ _ _ _ le_rfl hb)) _)
        (alignedTensorLinearScalarWork_le _ _ _ _ hc le_rfl)
    _ = _ := by ring

theorem alignedRankPower_le_rate (k r n : ℕ) (A W : ℝ)
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hrank : (r : ℝ) ≤ (k : ℝ)^W)
    (hpad : (k : ℝ)^n ≤ (k : ℝ) * A) :
    (r : ℝ)^n ≤ (k : ℝ)^W * A^W := by
  calc
    _ ≤ ((k : ℝ)^W)^n := pow_le_pow_left₀ (by positivity) hrank _
    _ = ((k : ℝ)^n)^W := by
      rw [← Real.rpow_natCast ((k : ℝ)^W), ← Real.rpow_natCast (k : ℝ)]
      rw [← Real.rpow_mul (by positivity : 0 ≤ (k : ℝ)),
        ← Real.rpow_mul (by positivity : 0 ≤ (k : ℝ)), mul_comm W]
    _ ≤ ((k : ℝ) * A)^W := Real.rpow_le_rpow (by positivity) hpad hW
    _ = _ := Real.mul_rpow (Nat.cast_nonneg _) hA

/-- A rank bound for a fixed formula transfers to its tensor powers.
Padding the inner dimension by at most a factor of `k` contributes only
the fixed factor `k^W`; the arithmetic count retains its depth factor. -/
theorem alignedBilinearPowerScalarWork_le_rate (i k j r n : ℕ) (A W : ℝ)
    (ha : i*k ≤ r) (hb : k*j ≤ r) (hc : i*j ≤ r)
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hrank : (r : ℝ) ≤ (k : ℝ)^W)
    (hpad : (k : ℝ)^n ≤ (k : ℝ) * A) :
    (alignedBilinearPowerScalarWork i k j r n : ℝ) ≤
      ((2 * (i*k + k*j + r) * n + 1 : ℕ) : ℝ) * (k : ℝ)^W * A^W := by
  have hp := alignedRankPower_le_rate k r n A W hW hA hrank hpad
  calc
    _ ≤ ((2 * (i*k + k*j + r) * n + 1 : ℕ) : ℝ) * (r : ℝ)^n := by
      exact_mod_cast alignedBilinearPowerScalarWork_le i k j r n ha hb hc
    _ ≤ ((2 * (i*k + k*j + r) * n + 1 : ℕ) : ℝ) * ((k : ℝ)^W * A^W) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

/-- The integer magnitude bound for a dot product also holds during
accumulation, for every subset of the terms already processed. -/
theorem alignedPartialDot_abs_le {T : Type*} [Fintype T]
    (s : Finset T) (a b : T → ℤ) (U V : ℤ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (ha : ∀ t, |a t| ≤ U) (hb : ∀ t, |b t| ≤ V) :
    |∑ t ∈ s, a t * b t| ≤ (Fintype.card T : ℤ) * (U * V) := by
  calc
    _ ≤ ∑ t ∈ s, |a t * b t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ s, U * V := by
      apply Finset.sum_le_sum
      intro t _
      rw [abs_mul]
      exact mul_le_mul (ha t) (hb t) (abs_nonneg _) hU
    _ = (s.card : ℤ) * (U * V) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast s.card_le_univ)
      (mul_nonneg hU hV)

/-- For bounded integer coefficients, each staged transform grows
magnitudes by at most one fixed factor per coordinate. -/
theorem alignedTensorLinearPower_abs_le {A B : Type*} [Fintype B]
    (weight : A → B → ℤ) (W U : ℤ) (hW : 0 ≤ W)
    (hw : ∀ a b, |weight a b| ≤ W)
    (n : ℕ) (input : (Fin n → B) → ℤ) (hi : ∀ x, |input x| ≤ U) (out : Fin n → A) :
    |alignedTensorLinearPower weight n input out| ≤ ((Fintype.card B : ℤ) * W)^n * U := by
  induction n with
  | zero =>
    rw [alignedTensorLinearPower, pow_zero, one_mul]
    exact hi _
  | succ n ih =>
    rw [alignedTensorLinearPower]
    dsimp only
    calc
      _ ≤ ∑ b, |weight (out 0) b * alignedTensorLinearPower weight n
          (fun tail => input (Fin.cons b tail)) (Fin.tail out)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : B, W * (((Fintype.card B : ℤ) * W)^n * U) := by
        apply Finset.sum_le_sum
        intro b _
        rw [abs_mul]
        exact mul_le_mul (hw _ _) (ih _ (fun x => hi _) _) (abs_nonneg _) hW
      _ = _ := by simp [pow_succ]; ring

/-- At a depth-`n+1` transform node the same bound applies while the
current dot product is being accumulated, in any order. -/
theorem alignedTensorLinearPartial_abs_le {A B : Type*} [Fintype B]
    (weight : A → B → ℤ) (W U : ℤ) (hW : 0 ≤ W) (hU : 0 ≤ U)
    (hw : ∀ a b, |weight a b| ≤ W)
    (n : ℕ) (input : (Fin (n+1) → B) → ℤ) (hi : ∀ x, |input x| ≤ U)
    (out : Fin (n+1) → A) (s : Finset B) :
    |∑ b ∈ s, weight (out 0) b * alignedTensorLinearPower weight n
        (fun tail => input (Fin.cons b tail)) (Fin.tail out)| ≤
      ((Fintype.card B : ℤ) * W)^(n+1) * U := by
  calc
    _ ≤ (Fintype.card B : ℤ) * (W * (((Fintype.card B : ℤ) * W)^n * U)) :=
      alignedPartialDot_abs_le s _ _ W _ hW (by positivity) (hw _)
        (fun b => alignedTensorLinearPower_abs_le weight W U hW hw n
          (fun tail => input (Fin.cons b tail)) (fun x => hi _) _)
    _ = _ := by rw [pow_succ]; ring

/-- The three staged transforms and the scalar product give an explicit
integer magnitude bound for every output of the tensor evaluator. -/
theorem RectangularBilinearFormula.evalPower_abs_le {I K J T : Type*}
    [Fintype I] [Fintype K] [Fintype J] [Fintype T]
    (f : RectangularBilinearFormula ℤ I K J T)
    (WL WR WO U V : ℤ) (hWL : 0 ≤ WL) (hWR : 0 ≤ WR) (hWO : 0 ≤ WO)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hl : ∀ t p, |f.leftWeight t p| ≤ WL)
    (hr : ∀ t q, |f.rightWeight t q| ≤ WR)
    (ho : ∀ p t, |f.outputWeight p t| ≤ WO)
    (n : ℕ) (A : Matrix (Fin n → I) (Fin n → K) ℤ)
    (B : Matrix (Fin n → K) (Fin n → J) ℤ)
    (hA : ∀ i k, |A i k| ≤ U) (hB : ∀ k j, |B k j| ≤ V)
    (i : Fin n → I) (j : Fin n → J) :
    |f.evalPower n A B i j| ≤
      (((Fintype.card (I × K) : ℤ) * WL) * ((Fintype.card (K × J) : ℤ) * WR) *
        ((Fintype.card T : ℤ) * WO))^n * (U*V) := by
  let L := ((Fintype.card (I × K) : ℤ) * WL)^n * U
  let R := ((Fintype.card (K × J) : ℤ) * WR)^n * V
  let left := alignedTensorLinearPower f.leftWeight n (fun p => A (fun s => (p s).1) (fun s => (p s).2))
  let right := alignedTensorLinearPower f.rightWeight n (fun q => B (fun s => (q s).1) (fun s => (q s).2))
  have hl' (t) : |left t| ≤ L := alignedTensorLinearPower_abs_le _ _ _ hWL hl _ _ (fun _ => hA _ _) _
  have hr' (t) : |right t| ≤ R := alignedTensorLinearPower_abs_le _ _ _ hWR hr _ _ (fun _ => hB _ _) _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hp (t) : |left t * right t| ≤ L*R := by
    rw [abs_mul]
    exact mul_le_mul (hl' t) (hr' t) (abs_nonneg _) hL
  calc
    _ ≤ ((Fintype.card T : ℤ) * WO)^n * (L*R) :=
      alignedTensorLinearPower_abs_le _ _ _ hWO ho _ _ hp _
    _ = _ := by dsimp [L, R]; simp only [mul_pow]; ring

/-- Multiply a rational coefficient by a common denominator using integer
arithmetic. The division in the scale factor is exact. -/
def alignedClearRationalCoeff (D : ℕ) (q : ℚ) : ℤ :=
  q.num * (D / q.den : ℕ)

theorem alignedClearRationalCoeff_cast (D : ℕ) (q : ℚ) (hD : q.den ∣ D) :
    (alignedClearRationalCoeff D q : ℚ) = (D : ℚ) * q := by
  have h := Nat.div_mul_cancel hD
  have hc : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = D := by exact_mod_cast h
  have hn : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hdiv : ((D / q.den : ℕ) : ℚ) = (D : ℚ) / (q.den : ℚ) :=
    (eq_div_iff hn).mpr hc
  unfold alignedClearRationalCoeff
  rw [Int.cast_mul, Int.cast_natCast, hdiv]
  conv_rhs => rw [← q.num_div_den]
  ring

def RectangularBilinearFormula.clearDenominators {I K J T : Type*}
    (f : RectangularBilinearFormula ℚ I K J T) (DL DR DO : ℕ) :
    RectangularBilinearFormula ℤ I K J T where
  leftWeight t p := alignedClearRationalCoeff DL (f.leftWeight t p)
  rightWeight t q := alignedClearRationalCoeff DR (f.rightWeight t q)
  outputWeight p t := alignedClearRationalCoeff DO (f.outputWeight p t)

theorem RectangularBilinearFormula.clearDenominators_coeff {I K J T : Type*}
    [Fintype T] [DecidableEq I] [DecidableEq K] [DecidableEq J]
    (f : RectangularBilinearFormula ℚ I K J T) (DL DR DO : ℕ)
    (hL : ∀ t p, (f.leftWeight t p).den ∣ DL)
    (hR : ∀ t q, (f.rightWeight t q).den ∣ DR)
    (hO : ∀ p t, (f.outputWeight p t).den ∣ DO)
    (hf : ∀ i j (p : I × K) (q : K × J),
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0)
    (i : I) (j : J) (p : I × K) (q : K × J) :
    (∑ t, (f.clearDenominators DL DR DO).outputWeight (i,j) t *
      (f.clearDenominators DL DR DO).leftWeight t p * (f.clearDenominators DL DR DO).rightWeight t q) =
      if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then (DL : ℤ) * DR * DO else 0 := by
  apply Int.cast_injective (α := ℚ)
  simp only [RectangularBilinearFormula.clearDenominators, Int.cast_sum, Int.cast_mul,
    alignedClearRationalCoeff_cast _ _ (hL _ _), alignedClearRationalCoeff_cast _ _ (hR _ _),
    alignedClearRationalCoeff_cast _ _ (hO _ _)]
  calc
    _ = ((DL : ℚ)*DR*DO) * (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [hf]; split <;> simp_all

theorem RectangularBilinearFormula.evalPowerArray_exact_div
    {i₀ k₀ j₀ r₀ : ℕ}
    (f : RectangularBilinearFormula ℤ (Fin i₀) (Fin k₀) (Fin j₀) (Fin r₀))
    (scale : ℤ) (hs : scale ≠ 0)
    (hf : ∀ i j (p : Fin i₀ × Fin k₀) (q : Fin k₀ × Fin j₀),
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then scale else 0)
    (n : ℕ) (A : Matrix (Fin n → Fin i₀) (Fin n → Fin k₀) ℤ)
    (B : Matrix (Fin n → Fin k₀) (Fin n → Fin j₀) ℤ)
    (i : Fin n → Fin i₀) (j : Fin n → Fin j₀) :
    f.evalPowerArray n A B i j / scale^n = (A * B) i j := by
  rw [f.evalPowerArray_eq, f.evalPower_eq,
    (f.power n).eval_scaled (scale^n) (f.power_coeff_scaled scale hf n)]
  exact Int.mul_ediv_cancel_left _ (pow_ne_zero _ hs)

/-- The product of a finite list of denominators gives an executable common
denominator, with no search for a rational representation. -/
def alignedCommonDenominator {A : Type*} [Fintype A] (coeff : A → ℚ) : ℕ :=
  ∏ a, (coeff a).den

theorem alignedCommonDenominator_pos {A : Type*} [Fintype A] (coeff : A → ℚ) :
    0 < alignedCommonDenominator coeff :=
  Finset.prod_pos (fun _ _ => Rat.den_pos _)

theorem alignedCommonDenominator_dvd {A : Type*} [Fintype A] (coeff : A → ℚ) (a : A) :
    (coeff a).den ∣ alignedCommonDenominator coeff :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ a)

/-- A verified rational formula can be evaluated with integer operations
throughout its tensor powers, followed by exact output division. -/
theorem RectangularBilinearFormula.integerPower_correct {i₀ k₀ j₀ r₀ : ℕ}
    (f : RectangularBilinearFormula ℚ (Fin i₀) (Fin k₀) (Fin j₀) (Fin r₀))
    (hf : ∀ i j (p : Fin i₀ × Fin k₀) (q : Fin k₀ × Fin j₀),
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0)
    (n : ℕ) (A : Matrix (Fin n → Fin i₀) (Fin n → Fin k₀) ℤ)
    (B : Matrix (Fin n → Fin k₀) (Fin n → Fin j₀) ℤ)
    (i : Fin n → Fin i₀) (j : Fin n → Fin j₀) :
    let DL := alignedCommonDenominator (Function.uncurry f.leftWeight)
    let DR := alignedCommonDenominator (Function.uncurry f.rightWeight)
    let DO := alignedCommonDenominator (Function.uncurry f.outputWeight)
    (f.clearDenominators DL DR DO).evalPowerArray n A B i j / ((DL : ℤ) * DR * DO)^n =
      (A * B) i j := by
  dsimp only
  apply RectangularBilinearFormula.evalPowerArray_exact_div
  · exact mul_ne_zero (mul_ne_zero
      (by exact_mod_cast (alignedCommonDenominator_pos (Function.uncurry f.leftWeight)).ne')
      (by exact_mod_cast (alignedCommonDenominator_pos (Function.uncurry f.rightWeight)).ne'))
      (by exact_mod_cast (alignedCommonDenominator_pos (Function.uncurry f.outputWeight)).ne')
  · exact f.clearDenominators_coeff _ _ _
      (fun t p => alignedCommonDenominator_dvd (Function.uncurry f.leftWeight) (t,p))
      (fun t q => alignedCommonDenominator_dvd (Function.uncurry f.rightWeight) (t,q))
      (fun p t => alignedCommonDenominator_dvd (Function.uncurry f.outputWeight) (p,t)) hf

/-- Scalar work including the shared scale power and one division per
materialized output. The base formula and its common denominators are fixed. -/
def alignedIntegerPowerScalarWork (i k j r n : ℕ) : ℕ :=
  alignedBilinearPowerScalarWork i k j r n + n + (i*j)^n

theorem alignedIntegerPowerScalarWork_le (i k j r n : ℕ)
    (ha : i*k ≤ r) (hb : k*j ≤ r) (hc : i*j ≤ r) (hr : 0 < r) :
    alignedIntegerPowerScalarWork i k j r n ≤
      ((2 * (i*k + k*j + r) + 1) * n + 2) * r^n := by
  have hp : 1 ≤ r^n := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hr.ne')
  unfold alignedIntegerPowerScalarWork
  calc
    _ ≤ (2 * (i*k + k*j + r) * n + 1) * r^n + n * r^n + r^n :=
      Nat.add_le_add
        (Nat.add_le_add (alignedBilinearPowerScalarWork_le i k j r n ha hb hc)
          (by simpa using Nat.mul_le_mul_left n hp))
        (Nat.pow_le_pow_left hc n)
    _ = _ := by ring

/-- Padding and exact integer decoding preserve the rectangular rate, with
the depth factor and fixed padding constant shown explicitly. -/
theorem alignedIntegerPowerScalarWork_le_rate (i k j r n : ℕ) (A W : ℝ)
    (ha : i*k ≤ r) (hb : k*j ≤ r) (hc : i*j ≤ r) (hr : 0 < r)
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hrank : (r : ℝ) ≤ (k : ℝ)^W)
    (hpad : (k : ℝ)^n ≤ (k : ℝ) * A) :
    (alignedIntegerPowerScalarWork i k j r n : ℝ) ≤
      ((2 * (i*k + k*j + r) + 1) * n + 2 : ℕ) * (k : ℝ)^W * A^W := by
  calc
    _ ≤ ((2 * (i*k + k*j + r) + 1) * n + 2 : ℕ) * (r : ℝ)^n := by
      exact_mod_cast alignedIntegerPowerScalarWork_le i k j r n ha hb hc hr
    _ ≤ ((2 * (i*k + k*j + r) + 1) * n + 2 : ℕ) * ((k : ℝ)^W * A^W) :=
      mul_le_mul_of_nonneg_left
        (alignedRankPower_le_rate k r n A W hW hA hrank hpad) (Nat.cast_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- Choosing the next power of the fixed inner dimension gives an
executable depth and pads the inner dimension by at most a factor of `k`. -/
theorem alignedIntegerPowerScalarWork_log (i k j r A : ℕ) (W : ℝ)
    (hk : 1 < k) (hA : 0 < A)
    (ha : i*k ≤ r) (hb : k*j ≤ r) (hc : i*j ≤ r) (hr : 0 < r)
    (hW : 0 ≤ W) (hrank : (r : ℝ) ≤ (k : ℝ)^W) :
    let n := (Nat.log k A).succ
    A ≤ k^n ∧
      (alignedIntegerPowerScalarWork i k j r n : ℝ) ≤
        ((2 * (i*k + k*j + r) + 1) * n + 2 : ℕ) * (k : ℝ)^W * (A : ℝ)^W := by
  dsimp only
  refine ⟨(Nat.lt_pow_succ_log_self hk A).le, ?_⟩
  apply alignedIntegerPowerScalarWork_le_rate i k j r _ _ W ha hb hc hr hW
    (Nat.cast_nonneg _) hrank
  have hpad : k ^ (Nat.log k A).succ ≤ k * A := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hA.ne')
  exact_mod_cast hpad

set_option backward.isDefEq.respectTransparency false in
/-- Zero-padding the shared dimension of a tile preserves its product. -/
theorem alignedPadInner_mul {R : Type*} [Semiring R] {I J : Type*}
    {inner padded : ℕ} (h : inner ≤ padded)
    (A : Matrix I (Fin inner) R) (B : Matrix (Fin inner) J R)
    (i : I) (j : J) :
    let A' : Matrix I (Fin padded) R :=
      fun x z => if hz : z.val < inner then A x ⟨z.val, hz⟩ else 0
    let B' : Matrix (Fin padded) J R :=
      fun z y => if hz : z.val < inner then B ⟨z.val, hz⟩ y else 0
    (A' * B') i j = (A * B) i j := by
  dsimp only
  rw [Matrix.mul_apply, Matrix.mul_apply]
  symm
  let e := Fin.castLEEmb h
  apply Fintype.sum_of_injective e e.injective
  · intro z hz
    have hout : ¬ z.val < inner := by
      intro hlt
      exact hz ⟨⟨z.val, hlt⟩, Fin.ext rfl⟩
    simp [hout]
  · intro z
    change A i z * B z j =
      (if hz : z.val < inner then A i ⟨z.val, hz⟩ else 0) *
      (if hz : z.val < inner then B ⟨z.val, hz⟩ j else 0)
    simp [z.isLt]

/-- A fixed magnitude growth factor per padded tensor level costs a
fixed polynomial in the original inner dimension. -/
theorem alignedTensorGrowth_le_polynomial (k A C : ℕ) (hk : 1 < k) (hA : 0 < A) :
    C ^ (Nat.log k A).succ ≤ (k * A) ^ (Nat.log k C).succ := by
  have hpad : k ^ (Nat.log k A).succ ≤ k * A := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hA.ne')
  calc
    _ ≤ (k ^ (Nat.log k C).succ) ^ (Nat.log k A).succ :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self hk C).le _
    _ = (k ^ (Nat.log k A).succ) ^ (Nat.log k C).succ := by
      simp only [← pow_mul]
      rw [Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left hpad _

/-- A fixed number of bits per tensor level plus the input magnitude bits
suffices for any value bounded by the staged growth estimate. -/
theorem alignedTensorGrowth_lt_word (C n U x : ℕ) (hx : x ≤ C^n * U) :
    x < 2 ^ ((Nat.log 2 C).succ * n + (Nat.log 2 U).succ) := by
  have hC : C ≤ 2 ^ (Nat.log 2 C).succ :=
    (Nat.lt_pow_succ_log_self (by decide) C).le
  have hU : U < 2 ^ (Nat.log 2 U).succ :=
    Nat.lt_pow_succ_log_self (by decide) U
  calc
    x ≤ (2 ^ (Nat.log 2 C).succ)^n * U :=
      hx.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hC n))
    _ < (2 ^ (Nat.log 2 C).succ)^n * 2 ^ (Nat.log 2 U).succ :=
      Nat.mul_lt_mul_of_pos_left hU (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]

/-- With one sign bit, the staged magnitude bound guarantees a lossless
round trip through the signed word representation used by the RAM. -/
theorem alignedTensorGrowth_signed_word (C n U : ℕ) (x : ℤ)
    (hx : x.natAbs ≤ C^n * U) :
    let w := ((Nat.log 2 C).succ * n + (Nat.log 2 U).succ).succ
    (BitVec.ofInt w x).toInt = x := by
  dsimp only
  have habs : |x| < (2 : ℤ) ^ ((Nat.log 2 C).succ * n + (Nat.log 2 U).succ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast alignedTensorGrowth_lt_word C n U x.natAbs hx
  apply BitVec.toInt_ofInt_eq_self (Nat.succ_pos _)
  all_goals rw [Nat.succ_sub_one]
  · exact (abs_lt.mp habs).1.le
  · exact (abs_lt.mp habs).2

/-- The RAM's modular multiplication and addition evaluate an integer
dot-product accumulator modulo the word size. -/
theorem alignedWordDot_fold {w : ℕ} (terms : List (ℤ × ℤ)) (acc : ℤ) :
    terms.foldl (fun s p => s + BitVec.ofInt w p.1 * BitVec.ofInt w p.2)
        (BitVec.ofInt w acc) =
      BitVec.ofInt w (terms.foldl (fun s p => s + p.1 * p.2) acc) := by
  induction terms generalizing acc with
  | nil => rfl
  | cons p terms ih =>
    simp only [List.foldl_cons]
    have hstep : BitVec.ofInt w acc + BitVec.ofInt w p.1 * BitVec.ofInt w p.2 =
        BitVec.ofInt w (acc + p.1 * p.2) := by
      rw [BitVec.ofInt_add, BitVec.ofInt_mul]
    rw [hstep]
    exact ih _

/-- A word-sized dot product decodes to the same signed integer as the
unbounded computation whenever its result meets the magnitude bound. -/
theorem alignedWordDot_signed (C n U : ℕ) (terms : List (ℤ × ℤ)) (acc : ℤ)
    (h : (terms.foldl (fun s p => s + p.1 * p.2) acc).natAbs ≤ C^n * U) :
    let w := ((Nat.log 2 C).succ * n + (Nat.log 2 U).succ).succ
    (terms.foldl (fun s p => s + BitVec.ofInt w p.1 * BitVec.ofInt w p.2)
      (BitVec.ofInt w acc)).toInt = terms.foldl (fun s p => s + p.1 * p.2) acc := by
  dsimp only
  rw [alignedWordDot_fold]
  exact alignedTensorGrowth_signed_word C n U _ h

/-- Interpolate one coefficient of a polynomial bilinear formula.
Evaluation at each node uses its own copy of the scalar products. -/
noncomputable def RectangularBilinearFormula.interpolateCoeff
    {I K J T S : Type*} [Fintype S] [DecidableEq S]
    (f : RectangularBilinearFormula (Polynomial ℚ) I K J T)
    (node : S → ℚ) (degree : ℕ) :
    RectangularBilinearFormula ℚ I K J (S × T) where
  leftWeight st p := (f.leftWeight st.2 p).eval (node st.1)
  rightWeight st p := (f.rightWeight st.2 p).eval (node st.1)
  outputWeight p st := (Lagrange.basis Finset.univ node st.1).coeff degree *
    (f.outputWeight p st.2).eval (node st.1)

theorem RectangularBilinearFormula.interpolateCoeff_correct
    {I K J T S : Type*} [Fintype T] [Fintype S] [DecidableEq S]
    (f : RectangularBilinearFormula (Polynomial ℚ) I K J T)
    (node : S → ℚ) (degree : ℕ) (hn : Function.Injective node)
    (i : I) (j : J) (p : I × K) (q : K × J)
    (hdegree : (∑ t, f.outputWeight (i,j) t * f.leftWeight t p *
      f.rightWeight t q).degree < Fintype.card S) :
    let g := f.interpolateCoeff node degree
    (∑ t, g.outputWeight (i,j) t * g.leftWeight t p * g.rightWeight t q) =
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q).coeff degree := by
  let P := ∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q
  have hi : P = Lagrange.interpolate Finset.univ node (fun a => P.eval (node a)) :=
    Lagrange.eq_interpolate hn.injOn (by simpa using hdegree)
  dsimp only
  change _ = P.coeff degree
  rw [hi, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.coeff_C_mul]
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Finset.sum_mul, interpolateCoeff]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- A polynomial coefficient tensor that factors through a common power
of the parameter retains its constant coefficient after taking powers. -/
theorem RectangularBilinearFormula.power_polynomial_coeff
    {I K J T : Type*} [Fintype T]
    (f : RectangularBilinearFormula (Polynomial ℚ) I K J T) (d D : ℕ)
    (g : I → J → (I × K) → (K × J) → Polynomial ℚ)
    (hfactor : ∀ i j p q, (∑ t, f.outputWeight (i,j) t * f.leftWeight t p *
      f.rightWeight t q) = Polynomial.X^d * g i j p q)
    (hdegree : ∀ i j p q, (∑ t, f.outputWeight (i,j) t * f.leftWeight t p *
      f.rightWeight t q).natDegree ≤ D)
    (n : ℕ) (i : Fin n → I) (j : Fin n → J)
    (p : (Fin n → I) × (Fin n → K)) (q : (Fin n → K) × (Fin n → J)) :
    let P := ∑ t, (f.power n).outputWeight (i,j) t *
      (f.power n).leftWeight t p * (f.power n).rightWeight t q
    P.natDegree ≤ n*D ∧ P.coeff (d*n) =
      ∏ s, (g (i s) (j s) (p.1 s,p.2 s) (q.1 s,q.2 s)).coeff 0 := by
  dsimp only
  simp only [RectangularBilinearFormula.power, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (s : Fin n) (t : T) =>
    f.outputWeight (i s,j s) t * f.leftWeight t (p.1 s,p.2 s) * f.rightWeight t (q.1 s,q.2 s))]
  constructor
  · exact (Polynomial.natDegree_prod_le _ _).trans
      (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun s _ =>
        hdegree (i s) (j s) (p.1 s,p.2 s) (q.1 s,q.2 s)))
  · simp_rw [hfactor]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    simp only [Polynomial.coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self]
    simp only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]

/-- Extract an exact rational matrix multiplication formula from a
polynomial witness using `n*D+1` nodes at tensor depth `n`. -/
theorem RectangularBilinearFormula.interpolatePower_correct
    {I K J T : Type*} [Fintype T] [DecidableEq I] [DecidableEq K] [DecidableEq J]
    (f : RectangularBilinearFormula (Polynomial ℚ) I K J T) (d D : ℕ)
    (g : I → J → (I × K) → (K × J) → Polynomial ℚ)
    (hfactor : ∀ i j p q, (∑ t, f.outputWeight (i,j) t * f.leftWeight t p *
      f.rightWeight t q) = Polynomial.X^d * g i j p q)
    (hdegree : ∀ i j p q, (∑ t, f.outputWeight (i,j) t * f.leftWeight t p *
      f.rightWeight t q).natDegree ≤ D)
    (hg : ∀ i j (p : I × K) (q : K × J), (g i j p q).coeff 0 =
      if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0)
    (n : ℕ) (i : Fin n → I) (j : Fin n → J)
    (p : (Fin n → I) × (Fin n → K)) (q : (Fin n → K) × (Fin n → J)) :
    let node (s : Fin (n*D+1)) : ℚ := s.val
    let F := (f.power n).interpolateCoeff node (d*n)
    (∑ t, F.outputWeight (i,j) t * F.leftWeight t p * F.rightWeight t q) =
      if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0 := by
  dsimp only
  obtain ⟨hd, hc⟩ := f.power_polynomial_coeff d D g hfactor hdegree n i j p q
  let node (s : Fin (n*D+1)) : ℚ := s.val
  have hn : Function.Injective node := by
    intro x y h
    apply Fin.ext
    change (x.val : ℚ) = (y.val : ℚ) at h
    exact_mod_cast h
  have hdeg : (∑ t, (f.power n).outputWeight (i,j) t *
      (f.power n).leftWeight t p * (f.power n).rightWeight t q).degree <
      Fintype.card (Fin (n*D+1)) := by
    rw [Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd))
  rw [(f.power n).interpolateCoeff_correct node (d*n) hn i j p q hdeg, hc]
  simp_rw [hg]
  by_cases h : p.1 = i ∧ q.2 = j ∧ p.2 = q.1
  · simp [h]
  · rw [if_neg h]
    have he : ∃ s : Fin n, ¬ (p.1 s = i s ∧ q.2 s = j s ∧ p.2 s = q.1 s) := by
      by_contra hn
      push Not at hn
      exact h ⟨funext fun s => (hn s).1, funext fun s => (hn s).2.1, funext fun s => (hn s).2.2⟩
    obtain ⟨s, hs⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

/-- The interpolation overhead can be absorbed in any positive
additional exponent by choosing one sufficiently deep fixed power. -/
theorem alignedInterpolatedRank_eventually (k r D : ℕ) (W ε : ℝ)
    (hk : 1 < k) (hε : 0 < ε) (hr : (r : ℝ) ≤ (k : ℝ)^W) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((n*D+1)*r^n : ℕ) < ((k^n : ℕ) : ℝ)^(W+ε) := by
  let a := (k : ℝ)^ε
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have ha : 1 < a := Real.one_lt_rpow hk' hε
  have hp : ∀ n : ℕ, 0 < a^n := fun _ => pow_pos (by linarith) _
  have hlim : Filter.Tendsto (fun n : ℕ => ((n : ℝ)*D+1)/a^n) Filter.atTop (nhds 0) := by
    have h₁ := (tendsto_pow_const_div_const_pow_of_one_lt 1 ha).const_mul (D : ℝ)
    have h₀ := tendsto_pow_const_div_const_pow_of_one_lt 0 ha
    have hsum := h₁.add h₀
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr (fun n => ?_)
    simp only [pow_one, pow_zero]
    rw [add_div]
    simp only [div_eq_mul_inv]
    ring
  filter_upwards [hlim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn
  have hh : (n : ℝ)*D+1 < a^n := by
    simpa using (div_lt_iff₀ (hp n)).mp hn
  have hbase : 0 < (k : ℝ)^W := Real.rpow_pos_of_pos (by linarith) _
  push_cast
  calc
    _ ≤ ((n : ℝ)*D+1) * ((k : ℝ)^W)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity)
    _ < a^n * ((k : ℝ)^W)^n := mul_lt_mul_of_pos_right hh (pow_pos hbase _)
    _ = ((k : ℝ)^n)^(W+ε) := by
      rw [← mul_pow, ← Real.rpow_add (by linarith : (0 : ℝ) < k)]
      rw [← Real.rpow_natCast ((k : ℝ)^(ε+W)), ← Real.rpow_natCast (k : ℝ)]
      rw [← Real.rpow_mul (by positivity : 0 ≤ (k : ℝ)),
        ← Real.rpow_mul (by positivity : 0 ≤ (k : ℝ))]
      congr 1
      ring

/-- A polynomial formula gives a single fixed finite rational formula
at any exponent strictly above its base rank rate. -/
theorem RectangularBilinearFormula.exists_fixed_interpolated
    {i₀ k₀ j₀ r₀ : ℕ}
    (f : RectangularBilinearFormula (Polynomial ℚ) (Fin i₀) (Fin k₀) (Fin j₀) (Fin r₀))
    (d D : ℕ) (W ε : ℝ) (hk : 1 < k₀) (hε : 0 < ε)
    (hr : (r₀ : ℝ) ≤ (k₀ : ℝ)^W)
    (g : Fin i₀ → Fin j₀ → (Fin i₀ × Fin k₀) → (Fin k₀ × Fin j₀) → Polynomial ℚ)
    (hfactor : ∀ i j p q, (∑ t, f.outputWeight (i,j) t * f.leftWeight t p *
      f.rightWeight t q) = Polynomial.X^d * g i j p q)
    (hdegree : ∀ i j p q, (∑ t, f.outputWeight (i,j) t * f.leftWeight t p *
      f.rightWeight t q).natDegree ≤ D)
    (hg : ∀ i j (p : Fin i₀ × Fin k₀) (q : Fin k₀ × Fin j₀),
      (g i j p q).coeff 0 = if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0) :
    ∃ n r : ℕ, 0 < n ∧ (r : ℝ) < ((k₀^n : ℕ) : ℝ)^(W+ε) ∧
      ∃ F : RectangularBilinearFormula ℚ (Fin (i₀^n)) (Fin (k₀^n)) (Fin (j₀^n)) (Fin r),
        ∀ i j (p : Fin (i₀^n) × Fin (k₀^n)) (q : Fin (k₀^n) × Fin (j₀^n)),
          (∑ t, F.outputWeight (i,j) t * F.leftWeight t p * F.rightWeight t q) =
            if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0 := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (alignedInterpolatedRank_eventually k₀ r₀ D W ε hk hε hr)
  let n := N+1
  let r := (n*D+1)*r₀^n
  have hr' : (r : ℝ) < ((k₀^n : ℕ) : ℝ)^(W+ε) := hN n (Nat.le_succ N)
  let node (s : Fin (n*D+1)) : ℚ := s.val
  let F := (f.power n).interpolateCoeff node (d*n)
  let ei : Fin (i₀^n) ≃ (Fin n → Fin i₀) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Fin i₀) = i₀^n)).symm
  let ek : Fin (k₀^n) ≃ (Fin n → Fin k₀) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Fin k₀) = k₀^n)).symm
  let ej : Fin (j₀^n) ≃ (Fin n → Fin j₀) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Fin j₀) = j₀^n)).symm
  let et : Fin r ≃ Fin (n*D+1) × (Fin n → Fin r₀) :=
    (Fintype.equivFinOfCardEq (by simp [r] :
      Fintype.card (Fin (n*D+1) × (Fin n → Fin r₀)) = r)).symm
  refine ⟨n, r, Nat.succ_pos _, hr', {
    leftWeight := fun t p => F.leftWeight (et t) (ei p.1, ek p.2)
    rightWeight := fun t q => F.rightWeight (et t) (ek q.1, ej q.2)
    outputWeight := fun ij t => F.outputWeight (ei ij.1, ej ij.2) (et t)
  }, ?_⟩
  intro i j p q
  simp only
  rw [Fintype.sum_equiv et _ (fun t => F.outputWeight (ei i, ej j) t *
    F.leftWeight t (ei p.1, ek p.2) * F.rightWeight t (ek q.1, ej q.2)) (fun _ => rfl)]
  have hc := f.interpolatePower_correct d D g hfactor hdegree hg n (ei i) (ej j)
    (ei p.1, ek p.2) (ek q.1, ej q.2)
  simpa only [F, node, Equiv.apply_eq_iff_eq] using hc

/-- Polynomial identity for the small Coppersmith–Winograd tensor.
The three displayed parts of the degeneration use `q`, one, and one
products of three linear forms, respectively. -/
theorem smallCW_polynomial_identity {R : Type*} [CommRing R] (q : ℕ)
    (u x₀ y₀ z₀ : R) (x y z : Fin q → R) :
    u * (∑ a : Fin q, (x₀+u*x a)*(y₀+u*y a)*(z₀+u*z a)) -
        (x₀+u^2*(∑ a : Fin q, x a))*(y₀+u^2*(∑ a : Fin q, y a))*(z₀+u^2*(∑ a : Fin q, z a)) +
        (1-u*q)*(x₀*y₀*z₀) =
      u^3 * (∑ a : Fin q, (x₀*y a*z a + x a*y₀*z a + x a*y a*z₀)) +
        u^4 * ((∑ a : Fin q, x a*y a*z a) -
          (x₀*(∑ a : Fin q, y a)*(∑ a : Fin q, z a) + (∑ a : Fin q, x a)*y₀*(∑ a : Fin q, z a) +
            (∑ a : Fin q, x a)*(∑ a : Fin q, y a)*z₀)) -
        u^6 * ((∑ a : Fin q, x a)*(∑ a : Fin q, y a)*(∑ a : Fin q, z a)) := by
  have hexpand (a : Fin q) :
      (x₀+u*x a)*(y₀+u*y a)*(z₀+u*z a) =
        x₀*y₀*z₀ + u*(x a*y₀*z₀+x₀*y a*z₀+x₀*y₀*z a) +
        u^2*(x₀*y a*z a+x a*y₀*z a+x a*y a*z₀) + u^3*(x a*y a*z a) := by ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- The small Coppersmith–Winograd degeneration has zero coefficients
below degree three and gives the desired tensor at degree three. -/
theorem smallCW_polynomial_lowCoeffs (q : ℕ) (x₀ y₀ z₀ : ℚ)
    (x y z : Fin q → ℚ) (j : ℕ) (hj : j ≤ 3) :
    let u : Polynomial ℚ := Polynomial.X
    let C := Polynomial.C (R := ℚ)
    let P := u * (∑ a : Fin q, (C x₀+u*C (x a))*(C y₀+u*C (y a))*(C z₀+u*C (z a))) -
      (C x₀+u^2*(∑ a : Fin q, C (x a)))*(C y₀+u^2*(∑ a : Fin q, C (y a)))*
        (C z₀+u^2*(∑ a : Fin q, C (z a))) + (1-u*q)*(C x₀*C y₀*C z₀)
    P.coeff j = if j = 3 then (∑ a : Fin q, (x₀*y a*z a+x a*y₀*z a+x a*y a*z₀)) else 0 := by
  dsimp only
  rw [smallCW_polynomial_identity q Polynomial.X _ _ _ (fun a => Polynomial.C (x a))
    (fun a => Polynomial.C (y a)) (fun a => Polynomial.C (z a))]
  have h₄ : ¬ 4 ≤ j := by omega
  have h₆ : ¬ 6 ≤ j := by omega
  by_cases he : j = 3
  · subst j
    norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_add]
  · have h₃ : ¬ 3 ≤ j := by omega
    simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', h₃, h₄, h₆, he]

open Polynomial in
/-- The polynomial approximation to the full Coppersmith–Winograd tensor. -/
noncomputable def fullCWPolynomial (q : ℕ) (x₀ y₀ z₀ xBoundary yBoundary zBoundary : ℚ)
    (x y z : Fin q → ℚ) : Polynomial ℚ :=
  X * (∑ a : Fin q, (C x₀+X*C (x a))*(C y₀+X*C (y a))*(C z₀+X*C (z a))) -
    (C x₀+X^2*(∑ a : Fin q, C (x a))-X^3*C xBoundary)*
    (C y₀+X^2*(∑ a : Fin q, C (y a))-X^3*C yBoundary)*
    (C z₀+X^2*(∑ a : Fin q, C (z a))-X^3*C zBoundary) + (1-X*(q : Polynomial ℚ))*(C x₀*C y₀*C z₀)

/-- The same `q+2` products realize the full Coppersmith–Winograd
tensor after adding the three boundary variables to the correction. -/
theorem fullCW_polynomial_lowCoeffs (q : ℕ) (x₀ y₀ z₀ xBoundary yBoundary zBoundary : ℚ)
    (x y z : Fin q → ℚ) (j : ℕ) (hj : j ≤ 3) :
    (fullCWPolynomial q x₀ y₀ z₀ xBoundary yBoundary zBoundary x y z).coeff j = if j = 3 then
      (∑ a : Fin q, (x₀*y a*z a+x a*y₀*z a+x a*y a*z₀)) +
      xBoundary*y₀*z₀+x₀*yBoundary*z₀+x₀*y₀*zBoundary else 0 := by
  let u : Polynomial ℚ := Polynomial.X
  let C := Polynomial.C (R := ℚ)
  let A := C x₀+u^2*(∑ a : Fin q, C (x a))
  let B := C y₀+u^2*(∑ a : Fin q, C (y a))
  let E := C z₀+u^2*(∑ a : Fin q, C (z a))
  let S := u * (∑ a : Fin q, (C x₀+u*C (x a))*(C y₀+u*C (y a))*(C z₀+u*C (z a)))
  let L := (1-u*q)*(C x₀*C y₀*C z₀)
  let V := C xBoundary*B*E+A*C yBoundary*E+A*B*C zBoundary
  let U := -(C xBoundary*C yBoundary*E+C xBoundary*B*C zBoundary+A*C yBoundary*C zBoundary)+u^3*(C xBoundary*C yBoundary*C zBoundary)
  change (S-(A-u^3*C xBoundary)*(B-u^3*C yBoundary)*(E-u^3*C zBoundary)+L).coeff j = _
  have h : S-(A-u^3*C xBoundary)*(B-u^3*C yBoundary)*(E-u^3*C zBoundary)+L =
      (S-A*B*E+L)+u^3*V+u^6*U := by
    dsimp only [V,U]
    ring
  rw [h, Polynomial.coeff_add, Polynomial.coeff_add]
  rw [show (S-A*B*E+L).coeff j = _ from smallCW_polynomial_lowCoeffs q x₀ y₀ z₀ x y z j hj]
  change _ + (Polynomial.X^3*V).coeff j + (Polynomial.X^6*U).coeff j = _
  by_cases he : j = 3
  · subst j
    norm_num [Polynomial.coeff_X_pow_mul', Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, V, A, B, E, u, C]
    ring
  · have h₃ : ¬ 3 ≤ j := by omega
    have h₆ : ¬ 6 ≤ j := by omega
    simp [Polynomial.coeff_X_pow_mul', h₃, h₆, he]

theorem fullCW_polynomial_factor (q : ℕ) (x₀ y₀ z₀ xb yb zb : ℚ) (x y z : Fin q → ℚ) :
    ∃ g : Polynomial ℚ,
      fullCWPolynomial q x₀ y₀ z₀ xb yb zb x y z = Polynomial.X^3*g ∧
      g.coeff 0 = (∑ a : Fin q, (x₀*y a*z a+x a*y₀*z a+x a*y a*z₀)) +
        xb*y₀*z₀+x₀*yb*z₀+x₀*y₀*zb := by
  have hdiv : Polynomial.X^3 ∣ fullCWPolynomial q x₀ y₀ z₀ xb yb zb x y z := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro j hj
    simpa [Nat.ne_of_lt hj] using fullCW_polynomial_lowCoeffs q x₀ y₀ z₀ xb yb zb x y z j hj.le
  obtain ⟨g,hg⟩ := hdiv
  refine ⟨g,hg,?_⟩
  have hc := fullCW_polynomial_lowCoeffs q x₀ y₀ z₀ xb yb zb x y z 3 le_rfl
  rw [hg] at hc
  simpa [Polynomial.coeff_X_pow_mul'] using hc

open Polynomial in
theorem fullCW_polynomial_natDegree (q : ℕ) (x₀ y₀ z₀ xb yb zb : ℚ) (x y z : Fin q → ℚ) :
    (fullCWPolynomial q x₀ y₀ z₀ xb yb zb x y z).natDegree ≤ 9 := by
  have hlin (a b : ℚ) : (C a+X*C b).natDegree ≤ 1 := by
    exact natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le.trans (by simp))
  have hcor (a b : ℚ) (v : Fin q → ℚ) :
      (C a+X^2*(∑ i : Fin q, C (v i))-X^3*C b).natDegree ≤ 3 := by
    have hsum : (∑ i : Fin q, C (v i)).natDegree ≤ 0 :=
      natDegree_sum_le_of_forall_le _ _ (fun _ _ => by simp)
    have hx (k : ℕ) : ((X : Polynomial ℚ)^k).natDegree = k := by simp
    apply (natDegree_sub_le_of_le (m := 3) (n := 3))
    · apply natDegree_add_le_of_degree_le (by simp)
      exact natDegree_mul_le.trans (by rw [hx]; omega)
    · exact natDegree_mul_le.trans (by simp)
  have hmul {p₁ p₂ p₃ : Polynomial ℚ} {a b c : ℕ}
      (h₁ : p₁.natDegree ≤ a) (h₂ : p₂.natDegree ≤ b) (h₃ : p₃.natDegree ≤ c) :
      (p₁*p₂*p₃).natDegree ≤ a+b+c :=
    natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add h₁ h₂)) h₃)
  unfold fullCWPolynomial
  apply natDegree_add_le_of_degree_le
  · apply (natDegree_sub_le_of_le (m := 9) (n := 9))
    · refine natDegree_mul_le.trans ?_
      have hsum : (∑ a : Fin q, (C x₀+X*C (x a))*(C y₀+X*C (y a))*(C z₀+X*C (z a))).natDegree ≤ 3 :=
        natDegree_sum_le_of_forall_le _ _ (fun a _ => hmul (hlin _ _) (hlin _ _) (hlin _ _))
      simpa using (show 1 + _ ≤ 9 from Nat.add_le_add_left hsum 1 |>.trans (by decide))
    · exact hmul (hcor _ _ _) (hcor _ _ _) (hcor _ _ _)
  · have hq : (q : Polynomial ℚ).natDegree = 0 := by simp
    have ha : (1-X*(q : Polynomial ℚ)).natDegree ≤ 1 :=
      natDegree_sub_le_of_le (m := 1) (n := 1) (by simp) (natDegree_mul_le.trans (by simp [hq]))
    have hb := hmul (a := 0) (b := 0) (c := 0)
      (show (C x₀).natDegree ≤ 0 by simp) (show (C y₀).natDegree ≤ 0 by simp)
      (show (C z₀).natDegree ≤ 0 by simp)
    exact natDegree_mul_le.trans ((Nat.add_le_add ha hb).trans (by decide))

/-- Coordinate labels for the full tensor. The right summand contains
the zero label and the boundary label, in that order. -/
abbrev CWCoordinate (q : ℕ) := Fin q ⊕ Bool

def cwBasis {q : ℕ} (a b : CWCoordinate q) : ℚ := if a = b then 1 else 0

noncomputable def fullCWCoordinatePolynomial {q : ℕ} (a b c : CWCoordinate q) : Polynomial ℚ :=
  fullCWPolynomial q (cwBasis a (.inr false)) (cwBasis b (.inr false)) (cwBasis c (.inr false))
    (cwBasis a (.inr true)) (cwBasis b (.inr true)) (cwBasis c (.inr true))
    (fun i => cwBasis a (.inl i)) (fun i => cwBasis b (.inl i)) (fun i => cwBasis c (.inl i))

/-- The full tensor has three diagonal middle blocks and three scalar
boundary blocks. -/
def fullCWTensor {q : ℕ} : CWCoordinate q → CWCoordinate q → CWCoordinate q → ℚ
  | .inr false, .inl i, .inl j
  | .inl i, .inr false, .inl j
  | .inl i, .inl j, .inr false => if i = j then 1 else 0
  | .inr true, .inr false, .inr false
  | .inr false, .inr true, .inr false
  | .inr false, .inr false, .inr true => 1
  | _, _, _ => 0

theorem fullCWCoordinatePolynomial_coeff {q : ℕ} (a b c : CWCoordinate q) (j : ℕ) (hj : j ≤ 3) :
    (fullCWCoordinatePolynomial a b c).coeff j = if j = 3 then fullCWTensor a b c else 0 := by
  unfold fullCWCoordinatePolynomial
  rw [fullCW_polynomial_lowCoeffs _ _ _ _ _ _ _ _ _ _ _ hj]
  by_cases h : j = 3
  · simp only [h, ite_true]
    cases a with
    | inl i =>
      cases b with
      | inl k =>
        cases c with
        | inl l => simp [cwBasis, fullCWTensor]
        | inr l => cases l <;> simp [fullCWTensor, cwBasis]
      | inr k =>
        cases c with
        | inl l => cases k <;> simp [fullCWTensor, cwBasis]
        | inr l => cases k <;> cases l <;> simp [cwBasis, fullCWTensor]
    | inr i =>
      cases b with
      | inl k =>
        cases c with
        | inl l => cases i <;> simp [fullCWTensor, cwBasis]
        | inr l => cases i <;> cases l <;> simp [cwBasis, fullCWTensor]
      | inr k =>
        cases c with
        | inl l => cases i <;> cases k <;> simp [cwBasis, fullCWTensor]
        | inr l => cases i <;> cases k <;> cases l <;> simp [cwBasis, fullCWTensor]
  · simp [h]

open Polynomial in
/-- The mode weights in the `q+2` polynomial rank-one terms. -/
noncomputable def cwModeWeight {q : ℕ} (t a : CWCoordinate q) : Polynomial ℚ :=
  match t with
  | .inl i => C (cwBasis a (.inr false)) + X*C (cwBasis a (.inl i))
  | .inr false => C (cwBasis a (.inr false)) +
      X^2*(∑ i : Fin q, C (cwBasis a (.inl i))) - X^3*C (cwBasis a (.inr true))
  | .inr true => C (cwBasis a (.inr false))

open Polynomial in
noncomputable def cwTermWeight {q : ℕ} : CWCoordinate q → Polynomial ℚ
  | .inl _ => X
  | .inr false => -1
  | .inr true => 1-X*(q : Polynomial ℚ)

noncomputable def cwCoordinateTerm {q : ℕ} (a b c t : CWCoordinate q) : Polynomial ℚ :=
  cwTermWeight t * cwModeWeight t c * cwModeWeight t a * cwModeWeight t b

theorem fullCWCoordinatePolynomial_decomposition {q : ℕ} (a b c : CWCoordinate q) :
    fullCWCoordinatePolynomial a b c =
      ∑ t, cwCoordinateTerm a b c t := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  unfold fullCWCoordinatePolynomial fullCWPolynomial
  rw [Finset.mul_sum]
  simp only [cwCoordinateTerm, cwTermWeight, cwModeWeight, neg_mul, one_mul, mul_assoc,
    mul_left_comm, mul_comm]
  ring

theorem fullCWCoordinatePolynomial_factor {q : ℕ} (a b c : CWCoordinate q) :
    ∃ g : Polynomial ℚ, fullCWCoordinatePolynomial a b c = Polynomial.X^3*g ∧
      g.coeff 0 = fullCWTensor a b c := by
  have h : Polynomial.X^3 ∣ fullCWCoordinatePolynomial a b c := by
    refine Polynomial.X_pow_dvd_iff.mpr (fun j hj => ?_)
    simpa [Nat.ne_of_lt hj] using fullCWCoordinatePolynomial_coeff a b c j hj.le
  obtain ⟨g,hg⟩ := h
  refine ⟨g,hg,?_⟩
  have hc := fullCWCoordinatePolynomial_coeff a b c 3 le_rfl
  rw [hg] at hc
  simpa [Polynomial.coeff_X_pow_mul'] using hc

/-- At a middle coordinate, label 0 makes the left variable scalar,
label 1 makes the right variable scalar, and label 2 makes the output scalar. -/
def cwMiddleLeft {q n : ℕ} (o : Fin n → Fin 3)
    (i : {s // o s = 1} → Fin q) (k : {s // o s = 2} → Fin q)
    (s : Fin n) : CWCoordinate q :=
  if h : o s = 1 then .inl (i ⟨s,h⟩)
  else if h : o s = 2 then .inl (k ⟨s,h⟩) else .inr false

def cwMiddleRight {q n : ℕ} (o : Fin n → Fin 3)
    (k : {s // o s = 2} → Fin q) (j : {s // o s = 0} → Fin q)
    (s : Fin n) : CWCoordinate q :=
  if h : o s = 2 then .inl (k ⟨s,h⟩)
  else if h : o s = 0 then .inl (j ⟨s,h⟩) else .inr false

def cwMiddleOutput {q n : ℕ} (o : Fin n → Fin 3)
    (i : {s // o s = 1} → Fin q) (j : {s // o s = 0} → Fin q)
    (s : Fin n) : CWCoordinate q :=
  if h : o s = 1 then .inl (i ⟨s,h⟩)
  else if h : o s = 0 then .inl (j ⟨s,h⟩) else .inr false

theorem cwMiddleTensor_mulCoeff {q n : ℕ} (o : Fin n → Fin 3)
    (i i' : {s // o s = 1} → Fin q) (k k' : {s // o s = 2} → Fin q)
    (j j' : {s // o s = 0} → Fin q) :
    (∏ s, fullCWTensor (cwMiddleLeft o i' k s) (cwMiddleRight o k' j' s)
      (cwMiddleOutput o i j s)) = if i' = i ∧ j' = j ∧ k = k' then 1 else 0 := by
  have localCoeff (s : Fin n) :
      fullCWTensor (cwMiddleLeft o i' k s) (cwMiddleRight o k' j' s) (cwMiddleOutput o i j s) =
        (if (∀ h : o s = 1, i' ⟨s,h⟩ = i ⟨s,h⟩) ∧
            (∀ h : o s = 0, j' ⟨s,h⟩ = j ⟨s,h⟩) ∧
            (∀ h : o s = 2, k ⟨s,h⟩ = k' ⟨s,h⟩) then 1 else 0) := by
    have ho : o s = 0 ∨ o s = 1 ∨ o s = 2 := by
      have hb := (o s).isLt
      have hval : (o s).val = 0 ∨ (o s).val = 1 ∨ (o s).val = 2 := by omega
      rcases hval with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases ho with h | h | h <;>
      simp [cwMiddleLeft, cwMiddleRight, cwMiddleOutput, fullCWTensor, h]
  simp_rw [localCoeff]
  by_cases h : i' = i ∧ j' = j ∧ k = k'
  · simp [h]
  · rw [if_neg h]
    have he : ∃ s : Fin n, ¬ ((∀ h : o s = 1, i' ⟨s,h⟩ = i ⟨s,h⟩) ∧
        (∀ h : o s = 0, j' ⟨s,h⟩ = j ⟨s,h⟩) ∧
        (∀ h : o s = 2, k ⟨s,h⟩ = k' ⟨s,h⟩)) := by
      by_contra hn
      push Not at hn
      exact h ⟨funext fun s => (hn s.val).1 s.property,
        funext fun s => (hn s.val).2.1 s.property, funext fun s => (hn s.val).2.2 s.property⟩
    obtain ⟨s, hs⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

/-- Restrict the polynomial tensor power to a single middle-block pattern. -/
noncomputable def cwMiddleFormula (q n : ℕ) (o : Fin n → Fin 3) :
    RectangularBilinearFormula (Polynomial ℚ)
      ({s // o s = 1} → Fin q) ({s // o s = 2} → Fin q) ({s // o s = 0} → Fin q)
      (Fin n → CWCoordinate q) where
  leftWeight t p := ∏ s, cwModeWeight (t s) (cwMiddleLeft o p.1 p.2 s)
  rightWeight t q' := ∏ s, cwModeWeight (t s) (cwMiddleRight o q'.1 q'.2 s)
  outputWeight ij t := ∏ s, cwTermWeight (t s) * cwModeWeight (t s) (cwMiddleOutput o ij.1 ij.2 s)

private theorem tensorSumOfFactors {R S T : Type*} [CommSemiring R] [Fintype S] [Fintype T] [DecidableEq S]
    (v : S → T → R) (g : S → R) (h : ∀ s, (∑ t, v s t) = g s) :
    (∑ ts : S → T, ∏ s, v s (ts s)) = ∏ s, g s := by
  rw [← Fintype.prod_sum v]
  exact Finset.prod_congr rfl (fun s _ => h s)

theorem fullCWCoordinatePower_sum {q n : ℕ} (a b c : Fin n → CWCoordinate q) :
    (∑ t : Fin n → CWCoordinate q, ∏ s : Fin n, cwCoordinateTerm (a s) (b s) (c s) (t s)) =
      ∏ s : Fin n, fullCWCoordinatePolynomial (a s) (b s) (c s) :=
  tensorSumOfFactors
    (fun s t => cwCoordinateTerm (a s) (b s) (c s) t)
    (fun s => fullCWCoordinatePolynomial (a s) (b s) (c s))
    (fun s => (fullCWCoordinatePolynomial_decomposition (a s) (b s) (c s)).symm)

theorem fullCWCoordinatePower_coeff {q n : ℕ} (a b c : Fin n → CWCoordinate q) :
    (∏ s, fullCWCoordinatePolynomial (a s) (b s) (c s)).coeff (3*n) =
      ∏ s, fullCWTensor (a s) (b s) (c s) := by
  choose g hg hc using fun s => fullCWCoordinatePolynomial_factor (a s) (b s) (c s)
  simp_rw [hg]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    Polynomial.coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp only [← Polynomial.coeff_zero_eq_eval_zero, hc]

theorem fullCWCoordinatePower_degree {q n : ℕ} (a b c : Fin n → CWCoordinate q) :
    (∏ s, fullCWCoordinatePolynomial (a s) (b s) (c s)).natDegree ≤ n*9 := by
  have hd (s : Fin n) : (fullCWCoordinatePolynomial (a s) (b s) (c s)).natDegree ≤ 9 :=
    fullCW_polynomial_natDegree q _ _ _ _ _ _ _ _ _
  exact (Polynomial.natDegree_prod_le _ _).trans
    (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun s _ => hd s))

theorem cwMiddleFormula_sum (q n : ℕ) (o : Fin n → Fin 3)
    (i i' : {s // o s = 1} → Fin q) (k k' : {s // o s = 2} → Fin q)
    (j j' : {s // o s = 0} → Fin q) :
    let F := cwMiddleFormula q n o
    (∑ t, F.outputWeight (i,j) t * F.leftWeight t (i',k) * F.rightWeight t (k',j')) =
      ∏ s, fullCWCoordinatePolynomial (cwMiddleLeft o i' k s) (cwMiddleRight o k' j' s)
        (cwMiddleOutput o i j s) := by
  simpa only [cwMiddleFormula, cwCoordinateTerm, ← Finset.prod_mul_distrib] using
    fullCWCoordinatePower_sum (cwMiddleLeft o i' k) (cwMiddleRight o k' j') (cwMiddleOutput o i j)

theorem cwMiddleFormula_interpolate (q n : ℕ) (o : Fin n → Fin 3)
    (i i' : {s // o s = 1} → Fin q) (k k' : {s // o s = 2} → Fin q)
    (j j' : {s // o s = 0} → Fin q) :
    let node (s : Fin (n*9+1)) : ℚ := s.val
    let F := (cwMiddleFormula q n o).interpolateCoeff node (3*n)
    (∑ t, F.outputWeight (i,j) t * F.leftWeight t (i',k) * F.rightWeight t (k',j')) =
      if i' = i ∧ j' = j ∧ k = k' then 1 else 0 := by
  let node (s : Fin (n*9+1)) : ℚ := s.val
  have hn : Function.Injective node := by
    intro a b h
    apply Fin.ext
    change (a.val : ℚ) = (b.val : ℚ) at h
    exact_mod_cast h
  let F := cwMiddleFormula q n o
  let P := ∑ t, F.outputWeight (i,j) t * F.leftWeight t (i',k) * F.rightWeight t (k',j')
  have hp := cwMiddleFormula_sum q n o i i' k k' j j'
  change P = _ at hp
  have hd : P.natDegree ≤ n*9 := by
    rw [hp]
    exact fullCWCoordinatePower_degree _ _ _
  have hdeg : P.degree < Fintype.card (Fin (n*9+1)) := by
    rw [Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd))
  have hcoeff : P.coeff (3*n) = if i' = i ∧ j' = j ∧ k = k' then 1 else 0 := by
    rw [hp, fullCWCoordinatePower_coeff]
    exact cwMiddleTensor_mulCoeff o i i' k k' j j'
  exact (F.interpolateCoeff_correct node (3*n) hn i j (i',k) (k',j') hdeg).trans hcoeff

private theorem fullCWTensor_middle_support {q : ℕ} (a b c : CWCoordinate q)
    (ha : a ≠ .inr true) (hb : b ≠ .inr true) (hc : c ≠ .inr true)
    (h : fullCWTensor a b c ≠ 0) :
    (if a = .inr false then 1 else 0 : ℕ) +
      (if b = .inr false then 1 else 0 : ℕ) +
      (if c = .inr false then 1 else 0 : ℕ) = 1 := by
  rcases a with a | (_|_) <;> rcases b with b | (_|_) <;> rcases c with c | (_|_) <;>
    simp_all [fullCWTensor]

/-- A nonzero mixed coefficient requires the three scalar-position sets
to form a partition of the tensor coordinates. -/
theorem cwMiddleMixed_partition {q n : ℕ} (oa ob oc : Fin n → Fin 3)
    (i : {s // oa s = 1} → Fin q) (k : {s // oa s = 2} → Fin q)
    (k' : {s // ob s = 2} → Fin q) (j' : {s // ob s = 0} → Fin q)
    (i' : {s // oc s = 1} → Fin q) (j : {s // oc s = 0} → Fin q)
    (h : (∏ s, fullCWTensor (cwMiddleLeft oa i k s) (cwMiddleRight ob k' j' s)
      (cwMiddleOutput oc i' j s)) ≠ 0) :
    ∀ s, (if oa s = 0 then 1 else 0 : ℕ) + (if ob s = 1 then 1 else 0 : ℕ) +
      (if oc s = 2 then 1 else 0 : ℕ) = 1 := by
  intro s
  have hfin (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by
    have hb := b.isLt
    have hv : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
    rcases hv with e | e | e
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Or.inl (Fin.ext e))
    · exact Or.inr (Or.inr (Fin.ext e))
  have hz₁ : cwMiddleLeft oa i k s = .inr false ↔ oa s = 0 := by
    rcases hfin (oa s) with e | e | e <;> simp [cwMiddleLeft, e]
  have hz₂ : cwMiddleRight ob k' j' s = .inr false ↔ ob s = 1 := by
    rcases hfin (ob s) with e | e | e <;> simp [cwMiddleRight, e]
  have hz₃ : cwMiddleOutput oc i' j s = .inr false ↔ oc s = 2 := by
    rcases hfin (oc s) with e | e | e <;> simp [cwMiddleOutput, e]
  have hb₁ : cwMiddleLeft oa i k s ≠ .inr true := by
    rcases hfin (oa s) with e | e | e <;> simp [cwMiddleLeft, e]
  have hb₂ : cwMiddleRight ob k' j' s ≠ .inr true := by
    rcases hfin (ob s) with e | e | e <;> simp [cwMiddleRight, e]
  have hb₃ : cwMiddleOutput oc i' j s ≠ .inr true := by
    rcases hfin (oc s) with e | e | e <;> simp [cwMiddleOutput, e]
  have hlocal : fullCWTensor (cwMiddleLeft oa i k s) (cwMiddleRight ob k' j' s)
      (cwMiddleOutput oc i' j s) ≠ 0 :=
    fun he => h (Finset.prod_eq_zero (Finset.mem_univ s) he)
  simpa only [hz₁, hz₂, hz₃] using fullCWTensor_middle_support _ _ _ hb₁ hb₂ hb₃ hlocal

/-- A family whose scalar-position partitions only close on identical
labels has no cross terms between distinct rectangular blocks. -/
theorem cwMiddleMixed_zero_of_isolated {q n : ℕ} {L : Type*} (pattern : L → Fin n → Fin 3)
    (ha : ∀ a b c, (∀ s, (if pattern a s = 0 then 1 else 0 : ℕ) +
      (if pattern b s = 1 then 1 else 0 : ℕ) + (if pattern c s = 2 then 1 else 0 : ℕ) = 1) →
      a = b ∧ b = c)
    (a b c : L) (hneq : ¬ (a = b ∧ b = c))
    (i : {s // pattern a s = 1} → Fin q) (k : {s // pattern a s = 2} → Fin q)
    (k' : {s // pattern b s = 2} → Fin q) (j' : {s // pattern b s = 0} → Fin q)
    (i' : {s // pattern c s = 1} → Fin q) (j : {s // pattern c s = 0} → Fin q) :
    (∏ s, fullCWTensor (cwMiddleLeft (pattern a) i k s)
      (cwMiddleRight (pattern b) k' j' s) (cwMiddleOutput (pattern c) i' j s)) = 0 := by
  by_contra hn
  exact hneq (ha a b c (cwMiddleMixed_partition _ _ _ _ _ _ _ _ _ hn))

/-- An explicit isolated family: on each consecutive triple, choose
either `(0,1,2)` or its cyclic shift `(1,2,0)`. -/
def cwBinaryPattern {m : ℕ} (bits : Fin m → Bool) (s : Fin (m*3)) : Fin 3 :=
  let p : Fin m × Fin 3 := finProdFinEquiv.symm s
  if bits p.1 then p.2 + 1 else p.2

theorem cwBinaryPattern_isolated {m : ℕ} (a b c : Fin m → Bool)
    (h : ∀ s, (if cwBinaryPattern a s = 0 then 1 else 0 : ℕ) +
      (if cwBinaryPattern b s = 1 then 1 else 0 : ℕ) +
      (if cwBinaryPattern c s = 2 then 1 else 0 : ℕ) = 1) :
    a = b ∧ b = c := by
  constructor
  · funext i
    have h0 := h (finProdFinEquiv (i, (0 : Fin 3)))
    cases ha : a i <;> cases hb : b i <;> cases hc : c i <;>
      simp [cwBinaryPattern, ha, hb, hc] at h0 ⊢
  · funext i
    have h1 := h (finProdFinEquiv (i, (1 : Fin 3)))
    cases ha : a i <;> cases hb : b i <;> cases hc : c i <;>
      simp [cwBinaryPattern, ha, hb, hc] at h1 ⊢

/-- Each scalar-position set has one coordinate per binary choice. -/
def cwBinaryPattern_fiber {m : ℕ} (bits : Fin m → Bool) (r : Fin 3) :
    {s // cwBinaryPattern bits s = r} ≃ Fin m where
  toFun s := (finProdFinEquiv.symm s.val : Fin m × Fin 3).1
  invFun i :=
    ⟨finProdFinEquiv (i, if bits i then r-1 else r), by
      simp only [cwBinaryPattern, Equiv.symm_apply_apply]
      cases bits i <;> simp⟩
  left_inv s := by
    apply Subtype.ext
    let p : Fin m × Fin 3 := finProdFinEquiv.symm s.val
    have hp : (if bits p.1 then p.2+1 else p.2) = r := s.property
    change finProdFinEquiv (p.1, if bits p.1 then r-1 else r) = s.val
    have he : (if bits p.1 then r-1 else r) = p.2 := by
      cases hb : bits p.1
      · simpa [hb] using hp.symm
      · simp only [hb, ite_true] at hp
        rw [← hp]
        simp
    rw [he, Prod.eta]
    exact finProdFinEquiv.apply_symm_apply s.val
  right_inv i := by simp

theorem cwBinaryPattern_axis_card (q : ℕ) {m : ℕ} (bits : Fin m → Bool) (r : Fin 3) :
    Fintype.card ({s // cwBinaryPattern bits s = r} → Fin q) = q^m := by
  simp [Fintype.card_congr (cwBinaryPattern_fiber bits r)]

theorem cwBinaryPattern_label_card (m : ℕ) : Fintype.card (Fin m → Bool) = 2^m := by
  simp

/-- The polynomial power has no mixed leading terms between distinct
labels of the binary family. -/
theorem cwBinaryPattern_mixed_coeff_zero {q m : ℕ} (a b c : Fin m → Bool)
    (hneq : ¬ (a = b ∧ b = c))
    (i : {s // cwBinaryPattern a s = 1} → Fin q)
    (k : {s // cwBinaryPattern a s = 2} → Fin q)
    (k' : {s // cwBinaryPattern b s = 2} → Fin q)
    (j' : {s // cwBinaryPattern b s = 0} → Fin q)
    (i' : {s // cwBinaryPattern c s = 1} → Fin q)
    (j : {s // cwBinaryPattern c s = 0} → Fin q) :
    (∏ s, fullCWCoordinatePolynomial (cwMiddleLeft (cwBinaryPattern a) i k s)
      (cwMiddleRight (cwBinaryPattern b) k' j' s)
      (cwMiddleOutput (cwBinaryPattern c) i' j s)).coeff (3*(m*3)) = 0 := by
  rw [fullCWCoordinatePower_coeff]
  exact cwMiddleMixed_zero_of_isolated cwBinaryPattern cwBinaryPattern_isolated
    a b c hneq i k k' j' i' j

/-- A mode sees only its own scalar-position set in the middle
component of a pattern. -/
def cwScalarMask {n : ℕ} (r : Fin 3) (p : Fin n → Fin 3) : Fin n → Bool :=
  fun s => decide (p s = r)

theorem cwMiddle_partition_assemble {n : ℕ} (a b c : Fin n → Fin 3)
    (h : ∀ s, (if a s = 0 then 1 else 0 : ℕ) + (if b s = 1 then 1 else 0 : ℕ) +
      (if c s = 2 then 1 else 0 : ℕ) = 1) :
    ∃ p : Fin n → Fin 3, cwScalarMask 0 p = cwScalarMask 0 a ∧
      cwScalarMask 1 p = cwScalarMask 1 b ∧ cwScalarMask 2 p = cwScalarMask 2 c := by
  let p : Fin n → Fin 3 := fun s => if a s = 0 then 0 else if b s = 1 then 1 else 2
  have hm (s : Fin n) : cwScalarMask 0 p s = cwScalarMask 0 a s ∧
      cwScalarMask 1 p s = cwScalarMask 1 b s ∧ cwScalarMask 2 p s = cwScalarMask 2 c s := by
    have hs := h s
    by_cases ha : a s = 0 <;> by_cases hb : b s = 1 <;> by_cases hc : c s = 2 <;>
      simp [ha, hb, hc, cwScalarMask, p] at hs ⊢
  exact ⟨p, funext fun s => (hm s).1, funext fun s => (hm s).2.1, funext fun s => (hm s).2.2⟩

/-- Pruning patterns that share an eligible scalar-position set leaves
a family with no mixed products. Eligibility is tested separately on
the three sets, as in hash-based extraction. -/
theorem cwMiddle_prune_isolates {n : ℕ}
    (eligible : Fin 3 → (Fin n → Bool) → Prop)
    (a b c : Fin n → Fin 3)
    (ha : ∀ p, (∀ r, eligible r (cwScalarMask r p)) →
      cwScalarMask 0 p = cwScalarMask 0 a → p = a)
    (hb : ∀ p, (∀ r, eligible r (cwScalarMask r p)) →
      cwScalarMask 1 p = cwScalarMask 1 b → p = b)
    (hc : ∀ p, (∀ r, eligible r (cwScalarMask r p)) →
      cwScalarMask 2 p = cwScalarMask 2 c → p = c)
    (ea : eligible 0 (cwScalarMask 0 a)) (eb : eligible 1 (cwScalarMask 1 b))
    (ec : eligible 2 (cwScalarMask 2 c))
    (h : ∀ s, (if a s = 0 then 1 else 0 : ℕ) + (if b s = 1 then 1 else 0 : ℕ) +
      (if c s = 2 then 1 else 0 : ℕ) = 1) :
    a = b ∧ b = c := by
  obtain ⟨p,h₀,h₁,h₂⟩ := cwMiddle_partition_assemble a b c h
  have ep (r : Fin 3) : eligible r (cwScalarMask r p) := by
    fin_cases r
    · exact h₀.symm ▸ ea
    · exact h₁.symm ▸ eb
    · exact h₂.symm ▸ ec
  exact ⟨(ha p ep h₀).symm.trans (hb p ep h₁), (hb p ep h₁).symm.trans (hc p ep h₂)⟩

def cwMaskWeight {n : ℕ} {R : Type*} [AddCommMonoid R]
    (weight : Fin n → R) (mask : Fin n → Bool) : R :=
  ∑ s, if mask s then weight s else 0

/-- The standard three affine hashes form an arithmetic progression
whenever the three selected coordinate sets form a partition. -/
theorem cwMiddle_hash_progression {n : ℕ} {R : Type*} [Field R] [NeZero (2 : R)]
    (weight : Fin n → R) (α β : R) (a b c : Fin n → Fin 3)
    (h : ∀ s, (if a s = 0 then 1 else 0 : ℕ) + (if b s = 1 then 1 else 0 : ℕ) +
      (if c s = 2 then 1 else 0 : ℕ) = 1) :
    let x := α + cwMaskWeight weight (cwScalarMask 0 a)
    let y := β + cwMaskWeight weight (cwScalarMask 1 b)
    let z := (α + β + (∑ s, weight s) - cwMaskWeight weight (cwScalarMask 2 c)) / 2
    x + y = 2*z := by
  have hs : cwMaskWeight weight (cwScalarMask 0 a) +
      cwMaskWeight weight (cwScalarMask 1 b) + cwMaskWeight weight (cwScalarMask 2 c) =
      ∑ s, weight s := by
    simp only [cwMaskWeight, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    have hloc := h s
    by_cases ha : a s = 0 <;> by_cases hb : b s = 1 <;> by_cases hc : c s = 2 <;>
      simp [cwScalarMask, ha, hb, hc] at hloc ⊢
  dsimp only
  rw [← hs]
  field_simp
  ring

noncomputable def cwCollisionPairs {n : ℕ} (good : Finset (Fin n → Fin 3)) :
    Finset ((Fin n → Fin 3) × (Fin n → Fin 3)) := by
  classical
  exact (good ×ˢ good).filter fun p =>
    p.1 ≠ p.2 ∧ ∃ r, cwScalarMask r p.1 = cwScalarMask r p.2

noncomputable def cwPrunedPatterns {n : ℕ} (good : Finset (Fin n → Fin 3)) :
    Finset (Fin n → Fin 3) := by
  classical
  exact good \ ((cwCollisionPairs good).image Prod.fst)

/-- Every removed pattern is the first projection of an ordered
collision. Charging collisions therefore bounds all pruning losses. -/
theorem cwPrunedPatterns_card {n : ℕ} (good : Finset (Fin n → Fin 3)) :
    good.card ≤ (cwPrunedPatterns good).card + (cwCollisionPairs good).card := by
  classical
  let bad := (cwCollisionPairs good).image Prod.fst
  have hs : bad ⊆ good := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have he : (good \ bad).card + bad.card = good.card :=
    Finset.card_sdiff_add_card_eq_card hs
  calc
    good.card = (cwPrunedPatterns good).card + bad.card := he.symm
    _ ≤ _ := Nat.add_le_add_left Finset.card_image_le _

theorem cwPrunedPatterns_unique {n : ℕ} (good : Finset (Fin n → Fin 3))
    (a b : Fin n → Fin 3) (ha : a ∈ cwPrunedPatterns good) (hb : b ∈ good)
    (r : Fin 3) (h : cwScalarMask r a = cwScalarMask r b) :
    a = b := by
  classical
  obtain ⟨ha',hn⟩ := Finset.mem_sdiff.mp ha
  by_contra he
  apply hn
  exact Finset.mem_image.mpr ⟨(a,b),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha',hb⟩, he, ⟨r,h⟩⟩, rfl⟩

/-- A finite averaging argument allows an extraction to charge expected
collision counts without choosing a particular seed in advance. -/
theorem cwPrunedPatterns_exists {n : ℕ} {Seed : Type*} (seeds : Finset Seed)
    (hne : seeds.Nonempty) (good : Seed → Finset (Fin n → Fin 3)) (target : ℕ)
    (h : seeds.card*target + ∑ s ∈ seeds, (cwCollisionPairs (good s)).card ≤
      ∑ s ∈ seeds, (good s).card) :
    ∃ s ∈ seeds, target ≤ (cwPrunedPatterns (good s)).card := by
  classical
  by_contra! hn
  have hlt : (∑ s ∈ seeds, (good s).card) <
      ∑ s ∈ seeds, (target + (cwCollisionPairs (good s)).card) := by
    obtain ⟨s,hs⟩ := hne
    apply Finset.sum_lt_sum
    · intro a ha
      have hi := cwPrunedPatterns_card (good a)
      have hj := hn a ha
      omega
    · refine ⟨s, hs, ?_⟩
      have hi := cwPrunedPatterns_card (good s)
      have hj := hn s hs
      omega
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge h) hlt

noncomputable def cwEligiblePatterns {n : ℕ}
    (eligible : Fin 3 → (Fin n → Bool) → Prop) : Finset (Fin n → Fin 3) := by
  classical
  exact Finset.univ.filter fun p => ∀ r, eligible r (cwScalarMask r p)

theorem cwEligiblePruned_isolated {n : ℕ} (eligible : Fin 3 → (Fin n → Bool) → Prop)
    (a b c : Fin n → Fin 3)
    (ha : a ∈ cwPrunedPatterns (cwEligiblePatterns eligible))
    (hb : b ∈ cwPrunedPatterns (cwEligiblePatterns eligible))
    (hc : c ∈ cwPrunedPatterns (cwEligiblePatterns eligible))
    (h : ∀ s, (if a s = 0 then 1 else 0 : ℕ) + (if b s = 1 then 1 else 0 : ℕ) +
      (if c s = 2 then 1 else 0 : ℕ) = 1) : a = b ∧ b = c := by
  classical
  have good (p : Fin n → Fin 3) :
      p ∈ cwEligiblePatterns eligible ↔ ∀ r, eligible r (cwScalarMask r p) := by
    simp [cwEligiblePatterns]
  have keep {p} (hp : p ∈ cwPrunedPatterns (cwEligiblePatterns eligible)) :
      ∀ r, eligible r (cwScalarMask r p) :=
    (good p).mp (Finset.mem_sdiff.mp hp).1
  have unique {p} (hp : p ∈ cwPrunedPatterns (cwEligiblePatterns eligible))
      (r : Fin 3) (u : Fin n → Fin 3) (hu : ∀ r, eligible r (cwScalarMask r u))
      (hm : cwScalarMask r u = cwScalarMask r p) : u = p :=
    (cwPrunedPatterns_unique _ p u hp ((good u).mpr hu) r hm.symm).symm
  exact cwMiddle_prune_isolates eligible a b c (unique ha 0) (unique hb 1) (unique hc 2)
    (keep ha 0) (keep hb 1) (keep hc 2) h

def cwAffineHash {n : ℕ} {R : Type*} [Field R]
    (weight : Fin n → R) (offset : R × R) (r : Fin 3) (mask : Fin n → Bool) : R :=
  if r = 0 then offset.1 + cwMaskWeight weight mask
  else if r = 1 then offset.2 + cwMaskWeight weight mask
  else (offset.1 + offset.2 + (∑ s, weight s) - cwMaskWeight weight mask)/2

theorem cwAffineHash_pattern_progression {n : ℕ} {R : Type*} [Field R] [NeZero (2 : R)]
    (weight : Fin n → R) (offset : R × R) (p : Fin n → Fin 3) :
    cwAffineHash weight offset 0 (cwScalarMask 0 p) +
      cwAffineHash weight offset 1 (cwScalarMask 1 p) =
      2 * cwAffineHash weight offset 2 (cwScalarMask 2 p) := by
  apply cwMiddle_hash_progression weight offset.1 offset.2 p p p
  intro s
  generalize p s = r
  fin_cases r <;> decide

/-- For fixed coordinate weights and a fixed pattern, valid offset
pairs are in bijection with the allowed progression-free colors. -/
def cwEligibleOffsetEquiv {n : ℕ} {R : Type*} [Field R] [NeZero (2 : R)] [DecidableEq R]
    (weight : Fin n → R) (p : Fin n → Fin 3) (colors : Finset R)
    (hfree : ∀ x ∈ colors, ∀ y ∈ colors, ∀ z ∈ colors,
      x+y = 2*z → x = y) :
    {offset : R × R // ∀ r, cwAffineHash weight offset r (cwScalarMask r p) ∈ colors} ≃
      {color // color ∈ colors} := by
  let u := cwMaskWeight weight (cwScalarMask 0 p)
  let v := cwMaskWeight weight (cwScalarMask 1 p)
  have hz (offset : R × R) (color : R) (hx : offset.1+u = color)
      (hy : offset.2+v = color) :
      cwAffineHash weight offset 2 (cwScalarMask 2 p) = color := by
    have hp := cwAffineHash_pattern_progression weight offset p
    change offset.1+u + (offset.2+v) =
      2 * cwAffineHash weight offset 2 (cwScalarMask 2 p) at hp
    rw [hx, hy, ← two_mul] at hp
    exact (mul_left_cancel₀ (NeZero.ne (2 : R)) hp).symm
  refine {
    toFun := fun s => ⟨s.val.1+u, s.property 0⟩
    invFun := fun c => ⟨(c.val-u,c.val-v), ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · intro r
    fin_cases r
    · change c.val-u+u ∈ colors
      rw [sub_add_cancel]
      exact c.property
    · change c.val-v+v ∈ colors
      rw [sub_add_cancel]
      exact c.property
    · change cwAffineHash weight (c.val-u,c.val-v) 2 (cwScalarMask 2 p) ∈ colors
      rw [hz _ c.val (sub_add_cancel _ _) (sub_add_cancel _ _)]
      exact c.property
  · intro s
    have he : s.val.1+u = s.val.2+v :=
      hfree _ (s.property 0) _ (s.property 1) _ (s.property 2)
        (cwAffineHash_pattern_progression weight s.val p)
    apply Subtype.ext
    apply Prod.ext
    · exact add_sub_cancel_right _ _
    · change s.val.1+u-v = s.val.2
      rw [he, add_sub_cancel_right]
  · intro c
    apply Subtype.ext
    exact sub_add_cancel _ _

theorem cwEligibleOffset_card {n : ℕ} {R : Type*} [Field R] [NeZero (2 : R)]
    [Fintype R] [DecidableEq R] (weight : Fin n → R) (p : Fin n → Fin 3)
    (colors : Finset R)
    (hfree : ∀ x ∈ colors, ∀ y ∈ colors, ∀ z ∈ colors, x+y = 2*z → x = y) :
    (Finset.univ.filter fun offset : R × R =>
      ∀ r, cwAffineHash weight offset r (cwScalarMask r p) ∈ colors).card = colors.card := by
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr (cwEligibleOffsetEquiv weight p colors hfree)).trans
    (Fintype.card_coe colors)

/-- When two masks differ at `i`, all weights except the weight at
`i` determine the remaining weight under a hash collision. -/
theorem cwMaskCollision_restrict_injective {R : Type*} [AddCancelCommMonoid R]
    {n : ℕ} (a b : Fin n → Bool) (i : Fin n) (hi : a i ≠ b i) :
    Function.Injective
      (fun w : {w : Fin n → R // cwMaskWeight w a = cwMaskWeight w b} =>
        fun j : {j : Fin n // j ≠ i} => w.val j.val) := by
  intro w w' he
  apply Subtype.ext
  have he' (j : Fin n) (hj : j ≠ i) : w.val j = w'.val j :=
    congrFun he ⟨j,hj⟩
  let s := (Finset.univ : Finset (Fin n)).erase i
  have hsum (mask : Fin n → Bool) :
      (∑ j ∈ s, if mask j then w.val j else 0) =
        ∑ j ∈ s, if mask j then w'.val j else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [he' j (Finset.mem_erase.mp hj).1]
  have hsplit (v : Fin n → R) (mask : Fin n → Bool) :
      cwMaskWeight v mask = (∑ j ∈ s, if mask j then v j else 0) +
        (if mask i then v i else 0) :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have hwa := w.property
  have hwb := w'.property
  rw [hsplit, hsplit, hsum, hsum] at hwa
  rw [hsplit, hsplit] at hwb
  have hip : w.val i = w'.val i := by
    cases ha : a i <;> cases hb : b i
    · exact (hi (ha.trans hb.symm)).elim
    · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, add_zero] at hwa hwb
      exact add_left_cancel (hwa.symm.trans hwb)
    · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, add_zero] at hwa hwb
      exact add_left_cancel (hwa.trans hwb.symm)
    · exact (hi (ha.trans hb.symm)).elim
  funext j
  by_cases h : j = i
  · simpa [h] using hip
  · exact he' j h

/-- The weight vectors realizing a collision of distinct masks number
at most `|R|^(n-1)`. -/
theorem cwMaskCollision_card_le {R : Type*} [AddCancelCommMonoid R] [Fintype R]
    [DecidableEq R] {n : ℕ} (a b : Fin n → Bool) (hne : a ≠ b) :
    Fintype.card {w : Fin n → R // cwMaskWeight w a = cwMaskWeight w b} ≤
      (Fintype.card R)^(n-1) := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! h
    exact hne (funext h)
  have hc : Fintype.card {j : Fin n // j ≠ i} = n-1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq i]
  simpa [hc] using Fintype.card_le_of_injective _ (cwMaskCollision_restrict_injective (R := R) a b i hi)

theorem cwEligibleHash_eq {n : ℕ} {R : Type*} [Field R] [NeZero (2 : R)] [DecidableEq R]
    (weight : Fin n → R) (offset : R × R) (p : Fin n → Fin 3) (colors : Finset R)
    (hfree : ∀ x ∈ colors, ∀ y ∈ colors, ∀ z ∈ colors, x+y = 2*z → x = y)
    (hel : ∀ r, cwAffineHash weight offset r (cwScalarMask r p) ∈ colors) (r : Fin 3) :
    cwAffineHash weight offset r (cwScalarMask r p) =
      cwAffineHash weight offset 0 (cwScalarMask 0 p) := by
  have hp := cwAffineHash_pattern_progression weight offset p
  have hxy := hfree _ (hel 0) _ (hel 1) _ (hel 2) hp
  rw [← hxy, ← two_mul] at hp
  have hxz := mul_left_cancel₀ (NeZero.ne (2 : R)) hp
  fin_cases r
  · rfl
  · exact hxy.symm
  · exact hxz.symm

/-- If two eligible patterns share a scalar-position set, they have the
same color. Consequently the linear weight sums agree in every mode. -/
theorem cwEligiblePair_maskWeight_eq {n : ℕ} {R : Type*} [Field R] [NeZero (2 : R)]
    [DecidableEq R] (weight : Fin n → R) (offset : R × R) (a b : Fin n → Fin 3)
    (colors : Finset R)
    (hfree : ∀ x ∈ colors, ∀ y ∈ colors, ∀ z ∈ colors, x+y = 2*z → x = y)
    (ha : ∀ r, cwAffineHash weight offset r (cwScalarMask r a) ∈ colors)
    (hb : ∀ r, cwAffineHash weight offset r (cwScalarMask r b) ∈ colors)
    (s : Fin 3) (hs : cwScalarMask s a = cwScalarMask s b) (r : Fin 3) :
    cwMaskWeight weight (cwScalarMask r a) = cwMaskWeight weight (cwScalarMask r b) := by
  have hc : cwAffineHash weight offset 0 (cwScalarMask 0 a) =
      cwAffineHash weight offset 0 (cwScalarMask 0 b) := by
    rw [← cwEligibleHash_eq weight offset a colors hfree ha s,
      ← cwEligibleHash_eq weight offset b colors hfree hb s, hs]
  have he : cwAffineHash weight offset r (cwScalarMask r a) =
      cwAffineHash weight offset r (cwScalarMask r b) := by
    rw [cwEligibleHash_eq weight offset a colors hfree ha r,
      cwEligibleHash_eq weight offset b colors hfree hb r, hc]
  fin_cases r
  · exact add_left_cancel he
  · exact add_left_cancel he
  · simp only [cwAffineHash] at he
    exact (sub_right_inj.mp ((div_left_inj' (NeZero.ne (2 : R))).mp he))

/-- A pair sharing one mode but differing in another is eligible under
at most one field power fewer seeds than a single pattern. -/
theorem cwEligibleCollision_card_le {n : ℕ} {R : Type*} [Field R] [NeZero (2 : R)]
    [Fintype R] [DecidableEq R] (a b : Fin n → Fin 3) (colors : Finset R)
    (hfree : ∀ x ∈ colors, ∀ y ∈ colors, ∀ z ∈ colors, x+y = 2*z → x = y)
    (s r : Fin 3) (hs : cwScalarMask s a = cwScalarMask s b)
    (hr : cwScalarMask r a ≠ cwScalarMask r b) :
    Fintype.card {seed : (Fin n → R) × (R × R) //
      (∀ mode, cwAffineHash seed.1 seed.2 mode (cwScalarMask mode a) ∈ colors) ∧
      (∀ mode, cwAffineHash seed.1 seed.2 mode (cwScalarMask mode b) ∈ colors)} ≤
      (Fintype.card R)^(n-1) * colors.card := by
  let valid (seed : (Fin n → R) × (R × R)) :=
    (∀ mode, cwAffineHash seed.1 seed.2 mode (cwScalarMask mode a) ∈ colors) ∧
    (∀ mode, cwAffineHash seed.1 seed.2 mode (cwScalarMask mode b) ∈ colors)
  let C := {w : Fin n → R // cwMaskWeight w (cwScalarMask r a) = cwMaskWeight w (cwScalarMask r b)}
  let inj (seed : {x // valid x}) : C × {c // c ∈ colors} :=
    (⟨seed.val.1, cwEligiblePair_maskWeight_eq _ _ a b colors hfree
      seed.property.1 seed.property.2 s hs r⟩,
     cwEligibleOffsetEquiv seed.val.1 a colors hfree ⟨seed.val.2, seed.property.1⟩)
  have hinj : Function.Injective inj := by
    rintro ⟨⟨w,u⟩,hu⟩ ⟨⟨w',v⟩,hv⟩ he
    have hw : w = w' := congrArg (fun z : C × {c // c ∈ colors} => z.1.val) he
    subst w'
    have huv := (cwEligibleOffsetEquiv w a colors hfree).injective (congrArg Prod.snd he)
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val huv))
  calc
    _ ≤ Fintype.card (C × {c // c ∈ colors}) := Fintype.card_le_of_injective inj hinj
    _ = Fintype.card C * colors.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (cwMaskCollision_card_le (R := R) _ _ hr)

abbrev CWHashSeed (n : ℕ) (R : Type*) := (Fin n → R) × (R × R)

abbrev cwHashEligible {n : ℕ} {R : Type*} [Field R] (colors : Finset R)
    (seed : CWHashSeed n R) (p : Fin n → Fin 3) : Prop :=
  ∀ r, cwAffineHash seed.1 seed.2 r (cwScalarMask r p) ∈ colors

theorem cwHashEligible_seed_card {n : ℕ} {R : Type*} [Field R] [NeZero (2 : R)]
    [Fintype R] [DecidableEq R] (p : Fin n → Fin 3) (colors : Finset R)
    (hfree : ∀ x ∈ colors, ∀ y ∈ colors, ∀ z ∈ colors, x+y = 2*z → x = y) :
    (Finset.univ.filter fun s : CWHashSeed n R => cwHashEligible colors s p).card =
      (Fintype.card R)^n * colors.card := by
  let e (w : Fin n → R) := cwEligibleOffsetEquiv w p colors hfree
  let E : {s : CWHashSeed n R // cwHashEligible colors s p} ≃
      (Fin n → R) × {c // c ∈ colors} := {
    toFun s := (s.val.1, e s.val.1 ⟨s.val.2, s.property⟩)
    invFun p := ⟨(p.1, ((e p.1).symm p.2).val), ((e p.1).symm p.2).property⟩
    left_inv s := by
      apply Subtype.ext
      exact Prod.ext rfl (congrArg Subtype.val ((e s.val.1).symm_apply_apply ⟨s.val.2,s.property⟩))
    right_inv p := by exact Prod.ext rfl ((e p.1).apply_symm_apply p.2) }
  rw [← Fintype.card_subtype, Fintype.card_congr E]
  simp

private theorem cwSumFilterCards {S T : Type*} (s : Finset S) (t : Finset T)
    (P : S → T → Prop) [DecidableRel P] :
    (∑ a ∈ s, (t.filter (P a)).card) = ∑ b ∈ t, (s.filter fun a => P a b).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private theorem cwScalarMask_separates {n : ℕ} {a b : Fin n → Fin 3} (hne : a ≠ b) :
    ∃ r, cwScalarMask r a ≠ cwScalarMask r b := by
  by_contra! h
  apply hne
  funext s
  have he := congrFun (h (a s)) s
  simpa [cwScalarMask, eq_comm] using he.symm

theorem cwHashPruned_exists {n : ℕ} {R : Type*} [Field R] [NeZero (2 : R)]
    [Fintype R] [DecidableEq R] (patterns : Finset (Fin n → Fin 3)) (colors : Finset R)
    (hfree : ∀ x ∈ colors, ∀ y ∈ colors, ∀ z ∈ colors, x+y = 2*z → x = y)
    (target : ℕ)
    (h : Fintype.card (CWHashSeed n R) * target +
      (cwCollisionPairs patterns).card * ((Fintype.card R)^(n-1) * colors.card) ≤
      patterns.card * ((Fintype.card R)^n * colors.card)) :
    ∃ seed : CWHashSeed n R,
      target ≤ (cwPrunedPatterns (patterns.filter (cwHashEligible colors seed))).card := by
  let good (seed : CWHashSeed n R) := patterns.filter (cwHashEligible colors seed)
  let seeds := (Finset.univ : Finset (CWHashSeed n R))
  let pairs := cwCollisionPairs patterns
  have htotal : (∑ s ∈ seeds, (good s).card) =
      patterns.card * ((Fintype.card R)^n * colors.card) := by
    unfold good
    rw [cwSumFilterCards seeds patterns (cwHashEligible colors)]
    simp only [seeds, cwHashEligible_seed_card _ colors hfree, Finset.sum_const,
      nsmul_eq_mul, Nat.cast_id]
  have hfilter (seed : CWHashSeed n R) :
      cwCollisionPairs (good seed) = pairs.filter (fun p =>
        cwHashEligible colors seed p.1 ∧ cwHashEligible colors seed p.2) := by
    ext p
    simp only [cwCollisionPairs, good, pairs, Finset.mem_filter, Finset.mem_product]
    tauto
  have hpairs : (∑ s ∈ seeds, (cwCollisionPairs (good s)).card) ≤
      pairs.card * ((Fintype.card R)^(n-1) * colors.card) := by
    simp_rw [hfilter]
    rw [cwSumFilterCards]
    calc
      _ ≤ ∑ _p ∈ pairs, (Fintype.card R)^(n-1) * colors.card := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨_, hne, s, hs⟩ := Finset.mem_filter.mp hp
        obtain ⟨r,hr⟩ := cwScalarMask_separates hne
        change (Finset.univ.filter _).card ≤ _
        rw [← Fintype.card_subtype]
        exact cwEligibleCollision_card_le p.1 p.2 colors hfree s r hs hr
      _ = _ := by simp
  have hbudget : seeds.card*target + ∑ s ∈ seeds, (cwCollisionPairs (good s)).card ≤
      ∑ s ∈ seeds, (good s).card := by
    rw [htotal]
    exact (Nat.add_le_add_left hpairs _).trans (by simpa [seeds, pairs] using h)
  obtain ⟨seed,_,hs⟩ := cwPrunedPatterns_exists seeds Finset.univ_nonempty good target hbudget
  exact ⟨seed,hs⟩

def cwPositions {n : ℕ} (r : Fin 3) (p : Fin n → Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun s => p s = r

theorem cwPositions_eq_of_mask_eq {n : ℕ} (r : Fin 3) (a b : Fin n → Fin 3)
    (h : cwScalarMask r a = cwScalarMask r b) : cwPositions r a = cwPositions r b := by
  ext s
  have hs := congrFun h s
  simpa [cwPositions, cwScalarMask] using hs

theorem cwPositions_two_determine {n : ℕ} (r : Fin 3) (a b : Fin n → Fin 3)
    (h₁ : cwPositions r a = cwPositions r b)
    (h₂ : cwPositions (r+1) a = cwPositions (r+1) b) : a = b := by
  funext s
  have ha : a s = r ↔ b s = r := by
    simpa [cwPositions] using Iff.of_eq (congrArg (s ∈ ·) h₁)
  have hb : a s = r+1 ↔ b s = r+1 := by
    simpa [cwPositions] using Iff.of_eq (congrArg (s ∈ ·) h₂)
  generalize a s = x at ha hb ⊢
  generalize b s = y at ha hb ⊢
  fin_cases r <;> fin_cases x <;> fin_cases y <;> simp_all

/-- With one scalar-position set fixed, the next set determines the
pattern and must be chosen from the remaining coordinates. -/
theorem cwPatternFiber_card_le {n : ℕ} (patterns : Finset (Fin n → Fin 3))
    (sizes : Fin 3 → ℕ) (hsize : ∀ p ∈ patterns, ∀ r, (cwPositions r p).card = sizes r)
    (r : Fin 3) (p : Fin n → Fin 3) (hp : p ∈ patterns) :
    (patterns.filter fun a => cwPositions r a = cwPositions r p).card ≤
      (n - sizes r).choose (sizes (r+1)) := by
  let rest := (Finset.univ : Finset (Fin n)) \ cwPositions r p
  have hr : r+1 ≠ r := by fin_cases r <;> decide
  have hcard : rest.card = n-sizes r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hsize p hp r]
  rw [← hcard, ← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (cwPositions (r+1))
  · intro a ha
    obtain ⟨hmem, he⟩ := Finset.mem_filter.mp ha
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, hsize a hmem _⟩
    intro s hs
    have hsr : a s = r+1 := by simpa [cwPositions] using hs
    have hn : s ∉ cwPositions r a := by
      simp [cwPositions, hsr, hr]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he ▸ hn⟩
  · intro a ha b hb he
    exact cwPositions_two_determine r a b
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he

/-- The number of ordered collision pairs is bounded by the sum of
the three binomial fiber bounds, excluding the original pattern. -/
theorem cwCollisionPairs_card_le_shape {n : ℕ} (patterns : Finset (Fin n → Fin 3))
    (sizes : Fin 3 → ℕ) (hsize : ∀ p ∈ patterns, ∀ r, (cwPositions r p).card = sizes r) :
    (cwCollisionPairs patterns).card ≤
      patterns.card * ∑ r : Fin 3, ((n - sizes r).choose (sizes (r+1)) - 1) := by
  classical
  let fiber (p : Fin n → Fin 3) (r : Fin 3) :=
    (patterns.filter fun a => cwPositions r a = cwPositions r p).erase p
  let cover (p : Fin n → Fin 3) := (Finset.univ : Finset (Fin 3)).biUnion
    (fun r => {p} ×ˢ fiber p r)
  have hsub : cwCollisionPairs patterns ⊆ patterns.biUnion cover := by
    rintro ⟨p,a⟩ h
    obtain ⟨hmem,hne,r,he⟩ := Finset.mem_filter.mp h
    obtain ⟨hp,ha⟩ := Finset.mem_product.mp hmem
    refine Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,?_⟩⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨ha,
        (cwPositions_eq_of_mask_eq r p a he).symm⟩⟩⟩
  have hf (p : Fin n → Fin 3) (hp : p ∈ patterns) (r : Fin 3) :
      ({p} ×ˢ fiber p r).card ≤ (n - sizes r).choose (sizes (r+1)) - 1 := by
    simp only [Finset.card_product, Finset.card_singleton, one_mul, fiber]
    have hmem : p ∈ patterns.filter (fun a => cwPositions r a = cwPositions r p) :=
      Finset.mem_filter.mpr ⟨hp, rfl⟩
    rw [Finset.card_erase_of_mem hmem]
    exact Nat.sub_le_sub_right (cwPatternFiber_card_le patterns sizes hsize r p hp) _
  calc
    _ ≤ (patterns.biUnion cover).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ patterns, (cover p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ patterns, ∑ r : Fin 3, ((n - sizes r).choose (sizes (r+1)) - 1) := by
      apply Finset.sum_le_sum
      intro p hp
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => hf p hp r)
    _ = _ := by simp

theorem cwHashPruned_exists_shape {n : ℕ} {R : Type*} [Field R] [NeZero (2 : R)]
    [Fintype R] [DecidableEq R] (patterns : Finset (Fin n → Fin 3)) (sizes : Fin 3 → ℕ)
    (hsize : ∀ p ∈ patterns, ∀ r, (cwPositions r p).card = sizes r)
    (colors : Finset R)
    (hfree : ∀ x ∈ colors, ∀ y ∈ colors, ∀ z ∈ colors, x+y = 2*z → x = y)
    (target : ℕ)
    (h : Fintype.card (CWHashSeed n R) * target +
      (patterns.card * ∑ r : Fin 3, ((n-sizes r).choose (sizes (r+1))-1)) *
        ((Fintype.card R)^(n-1) * colors.card) ≤
      patterns.card * ((Fintype.card R)^n * colors.card)) :
    ∃ seed : CWHashSeed n R,
      target ≤ (cwPrunedPatterns (patterns.filter (cwHashEligible colors seed))).card := by
  apply cwHashPruned_exists patterns colors hfree target
  exact (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (cwCollisionPairs_card_le_shape patterns sizes hsize)) _).trans h

/-- Assign labels by two disjoint scalar-position sets. The third set
is the complement of their union. -/
def cwPatternOfSets {n : ℕ} (A B : Finset (Fin n)) (i : Fin n) : Fin 3 :=
  if i ∈ A then 0 else if i ∈ B then 1 else 2

theorem cwPatternOfSets_positions {n : ℕ} (A B : Finset (Fin n)) (h : Disjoint A B) :
    cwPositions 0 (cwPatternOfSets A B) = A ∧
    cwPositions 1 (cwPatternOfSets A B) = B ∧
    cwPositions 2 (cwPatternOfSets A B) = (A ∪ B)ᶜ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i
  all_goals
    simp only [cwPositions, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl, Finset.mem_union]
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B
    · exact (Finset.disjoint_left.mp h ha hb).elim
    · simp [cwPatternOfSets, ha, hb]
    · simp [cwPatternOfSets, ha, hb]
    · simp [cwPatternOfSets, ha, hb]

private def cwShapeChoices (n a b : ℕ) :
    Finset (Σ _ : Finset (Fin n), Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard a).sigma
    (fun A => Aᶜ.powersetCard b)

def cwShapePatterns (n a b : ℕ) : Finset (Fin n → Fin 3) :=
  (cwShapeChoices n a b).image (fun p => cwPatternOfSets p.1 p.2)

private theorem cwShapeChoices_data {n a b : ℕ} {A B : Finset (Fin n)}
    (h : (⟨A,B⟩ : Σ _ : Finset (Fin n), Finset (Fin n)) ∈ cwShapeChoices n a b) :
    Disjoint A B ∧ A.card = a ∧ B.card = b := by
  obtain ⟨ha,hb⟩ := Finset.mem_sigma.mp h
  obtain ⟨hsub,hbc⟩ := Finset.mem_powersetCard.mp hb
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_compl.mp (hsub hj)) hi
  exact ⟨hd,(Finset.mem_powersetCard.mp ha).2,hbc⟩

/-- Exactly `choose(n,a) * choose(n-a,b)` patterns have these
scalar-position cardinalities. -/
theorem cwShapePatterns_card (n a b : ℕ) :
    (cwShapePatterns n a b).card = n.choose a * (n-a).choose b := by
  unfold cwShapePatterns
  rw [Finset.card_image_of_injOn]
  · unfold cwShapeChoices
    rw [Finset.card_sigma]
    calc
      _ = ∑ _A ∈ (Finset.univ : Finset (Fin n)).powersetCard a, (n-a).choose b := by
        apply Finset.sum_congr rfl
        intro A hA
        rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hA).2]
      _ = _ := by simp [Finset.card_powersetCard]
  · rintro ⟨A,B⟩ hAB ⟨C,D⟩ hCD he
    obtain ⟨ha,hb,_⟩ := cwPatternOfSets_positions A B (cwShapeChoices_data hAB).1
    obtain ⟨hc,hd,_⟩ := cwPatternOfSets_positions C D (cwShapeChoices_data hCD).1
    have hac : A = C := ha.symm.trans ((congrArg (cwPositions 0) he).trans hc)
    have hbd : B = D := hb.symm.trans ((congrArg (cwPositions 1) he).trans hd)
    subst C
    subst D
    rfl

theorem cwShapePatterns_sizes {n a b : ℕ} {p : Fin n → Fin 3} (hp : p ∈ cwShapePatterns n a b) :
    (cwPositions 0 p).card = a ∧ (cwPositions 1 p).card = b ∧
      (cwPositions 2 p).card = n-a-b := by
  obtain ⟨⟨A,B⟩,hAB,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hd,ha,hb⟩ := cwShapeChoices_data hAB
  obtain ⟨h₀,h₁,h₂⟩ := cwPatternOfSets_positions A B hd
  refine ⟨(congrArg Finset.card h₀).trans ha, (congrArg Finset.card h₁).trans hb, ?_⟩
  change (cwPositions 2 (cwPatternOfSets A B)).card = _
  rw [h₂, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hd, ha, hb, Nat.sub_sub]

theorem cwShapePatterns_mem {n a b : ℕ} (p : Fin n → Fin 3) :
    p ∈ cwShapePatterns n a b ↔ (cwPositions 0 p).card = a ∧ (cwPositions 1 p).card = b := by
  constructor
  · intro h
    obtain ⟨h₀,h₁,_⟩ := cwShapePatterns_sizes h
    exact ⟨h₀,h₁⟩
  · rintro ⟨h₀,h₁⟩
    apply Finset.mem_image.mpr
    refine ⟨⟨cwPositions 0 p,cwPositions 1 p⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h₀⟩,
        Finset.mem_powersetCard.mpr ⟨?_,h₁⟩⟩
      intro s hs
      have h : p s = 1 := by simpa [cwPositions] using hs
      simp [cwPositions, h]
    · change cwPatternOfSets (cwPositions 0 p) (cwPositions 1 p) = p
      funext s
      simp only [cwPatternOfSets, cwPositions, Finset.mem_filter, Finset.mem_univ, true_and]
      generalize p s = r
      fin_cases r <;> decide

/-- A progression-free set below half the modulus remains
progression-free after reduction, with its cardinality preserved. -/
theorem cwBehrendColors {M N : ℕ} (hM : 2*N ≤ M) :
    ∃ colors : Finset (ZMod M), colors.card = rothNumberNat N ∧
      ∀ x ∈ colors, ∀ y ∈ colors, ∀ z ∈ colors, x+y = 2*z → x = y := by
  obtain ⟨S,hS,hcard,hfree⟩ := rothNumberNat_spec N
  let colors := S.image (fun x : ℕ => (x : ZMod M))
  have hbound (x : ℕ) (hx : x ∈ S) : x < N := Finset.mem_range.mp (hS hx)
  refine ⟨colors, ?_, ?_⟩
  · dsimp only [colors]
    rw [Finset.card_image_of_injOn, hcard]
    intro x hx y hy he
    have hxl : x < M := by have := hbound x hx; omega
    have hyl : y < M := by have := hbound y hy; omega
    simpa only [ZMod.val_natCast_of_lt hxl, ZMod.val_natCast_of_lt hyl] using
      congrArg ZMod.val he
  · intro x hx y hy z hz he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    have hab : a+b < M := by have := hbound a ha; have := hbound b hb; omega
    have hcc : c+c < M := by have := hbound c hc; omega
    have he' : ((a+b : ℕ) : ZMod M) = ((c+c : ℕ) : ZMod M) := by
      simpa [two_mul] using he
    have hnat : a+b = c+c := by
      simpa only [ZMod.val_natCast_of_lt hab, ZMod.val_natCast_of_lt hcc] using
        congrArg ZMod.val he'
    exact congrArg (fun a : ℕ => (a : ZMod M))
      (threeAPFree_iff_eq_right.mp hfree ha hc hb hnat)

theorem cwBehrendColors_lower_bound (M : ℕ) :
    ∃ colors : Finset (ZMod M),
      ((M / 2 : ℕ) : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (M / 2 : ℕ))) ≤ colors.card ∧
      ∀ x ∈ colors, ∀ y ∈ colors, ∀ z ∈ colors, x+y = 2*z → x = y := by
  obtain ⟨colors,hcard,hfree⟩ := cwBehrendColors (M := M) (N := M/2) (by omega)
  exact ⟨colors, hcard ▸ Behrend.roth_lower_bound, hfree⟩

/-- At sufficiently large modulus the Behrend loss can be charged to
any fixed positive exponent slack. -/
theorem cwBehrendColors_power (M : ℕ) (ε : ℝ) (hε : 0 < ε) (hM : 2 ≤ M)
    (hlog : (4/ε)^2 ≤ Real.log (M / 2 : ℕ)) :
    ∃ colors : Finset (ZMod M), ((M / 2 : ℕ) : ℝ)^(1-ε) ≤ colors.card ∧
      ∀ x ∈ colors, ∀ y ∈ colors, ∀ z ∈ colors, x+y = 2*z → x = y := by
  obtain ⟨colors,hcard,hfree⟩ := cwBehrendColors_lower_bound M
  let N : ℝ := (M / 2 : ℕ)
  have hN : 0 < N := by
    change (0 : ℝ) < ((M / 2 : ℕ) : ℝ)
    exact_mod_cast (show 0 < M/2 by omega)
  have hfour : 0 < 4/ε := div_pos (by norm_num) hε
  have hroot : 4/ε ≤ Real.sqrt (Real.log N) := by
    have hh := Real.sqrt_le_sqrt hlog
    rwa [Real.sqrt_sq_eq_abs, abs_of_pos hfour] at hh
  have hx : 4 ≤ Real.sqrt (Real.log N) * ε := (div_le_iff₀ hε).mp hroot
  have hnn : 0 ≤ Real.log N := (sq_nonneg (4/ε)).trans hlog
  have hz : -ε * Real.log N ≤ -4 * Real.sqrt (Real.log N) := by
    have hh := mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg (Real.log N))
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt hnn] at hh
    nlinarith only [hh]
  refine ⟨colors, ?_, hfree⟩
  change N^(1-ε) ≤ (colors.card : ℝ)
  calc
    _ = N * Real.exp (-ε * Real.log N) := by
      rw [Real.rpow_def_of_pos hN, show Real.log N * (1-ε) =
        Real.log N + -ε * Real.log N by ring, Real.exp_add, Real.exp_log hN]
    _ ≤ N * Real.exp (-4 * Real.sqrt (Real.log N)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) hN.le
    _ ≤ _ := hcard

/-- The interpolation nodes and polynomial rank term indices shared by
all restrictions of the same Coppersmith–Winograd tensor power. -/
abbrev CWPowerTerm (q n : ℕ) := Fin (n*9+1) × (Fin n → CWCoordinate q)

noncomputable def cwPowerInputWeight {q n : ℕ} (t : CWPowerTerm q n)
    (a : Fin n → CWCoordinate q) : ℚ :=
  (∏ s, cwModeWeight (t.2 s) (a s)).eval (t.1.val : ℚ)

noncomputable def cwPowerOutputWeight {q n : ℕ} (t : CWPowerTerm q n)
    (c : Fin n → CWCoordinate q) : ℚ :=
  (Lagrange.basis Finset.univ (fun i : Fin (n*9+1) => (i.val : ℚ)) t.1).coeff (3*n) *
    (∏ s, cwTermWeight (t.2 s) * cwModeWeight (t.2 s) (c s)).eval (t.1.val : ℚ)

/-- Interpolation recovers every coefficient of the full tensor power
with the same scalar multiplication indices. -/
theorem cwPowerWeights_correct {q n : ℕ} (a b c : Fin n → CWCoordinate q) :
    (∑ t : CWPowerTerm q n, cwPowerOutputWeight t c *
      cwPowerInputWeight t a * cwPowerInputWeight t b) =
      ∏ s, fullCWTensor (a s) (b s) (c s) := by
  let U := Fin n → CWCoordinate q
  let F : RectangularBilinearFormula (Polynomial ℚ) U U Unit U := {
    leftWeight := fun t p => ∏ s, cwModeWeight (t s) (p.1 s)
    rightWeight := fun t p => ∏ s, cwModeWeight (t s) (p.1 s)
    outputWeight := fun _ t => ∏ s, cwTermWeight (t s) * cwModeWeight (t s) (c s)
  }
  let P := ∑ t, F.outputWeight (a,()) t * F.leftWeight t (a,b) * F.rightWeight t (b,())
  have hp : P = ∏ s, fullCWCoordinatePolynomial (a s) (b s) (c s) := by
    simpa only [P, F, cwCoordinateTerm, ← Finset.prod_mul_distrib] using
      fullCWCoordinatePower_sum a b c
  have hd : P.natDegree ≤ n*9 := by
    rw [hp]
    exact fullCWCoordinatePower_degree a b c
  have hdeg : P.degree < Fintype.card (Fin (n*9+1)) := by
    rw [Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd))
  let node (i : Fin (n*9+1)) : ℚ := i.val
  have hn : Function.Injective node := by
    intro i j h
    apply Fin.ext
    change (i.val : ℚ) = (j.val : ℚ) at h
    exact_mod_cast h
  have hc : P.coeff (3*n) = ∏ s, fullCWTensor (a s) (b s) (c s) :=
    (congrArg (fun p : Polynomial ℚ => p.coeff (3*n)) hp).trans (fullCWCoordinatePower_coeff a b c)
  exact (F.interpolateCoeff_correct node (3*n) hn a () (a,b) (b,()) hdeg).trans hc

theorem cwPowerTerm_card (q n : ℕ) : Fintype.card (CWPowerTerm q n) = (n*9+1)*(q+2)^n := by
  simp [CWPowerTerm, CWCoordinate]

/-- A uniform family of isolated patterns forms a direct sum of
rectangular products using just one copy of the interpolated rank terms. -/
theorem cwPower_directSum {q n : ℕ} {L I K J : Type*}
    [DecidableEq L] [DecidableEq I] [DecidableEq K] [DecidableEq J]
    (pattern : L → Fin n → Fin 3)
    (ei : ∀ a, I ≃ ({s // pattern a s = 1} → Fin q))
    (ek : ∀ a, K ≃ ({s // pattern a s = 2} → Fin q))
    (ej : ∀ a, J ≃ ({s // pattern a s = 0} → Fin q))
    (hiso : ∀ a b c, (∀ s, (if pattern a s = 0 then 1 else 0 : ℕ) +
      (if pattern b s = 1 then 1 else 0 : ℕ) + (if pattern c s = 2 then 1 else 0 : ℕ) = 1) →
      a = b ∧ b = c)
    (a b c : L) (i i' : I) (k k' : K) (j j' : J) :
    (∑ t : CWPowerTerm q n,
      cwPowerOutputWeight t (cwMiddleOutput (pattern c) (ei c i) (ej c j)) *
      cwPowerInputWeight t (cwMiddleLeft (pattern a) (ei a i') (ek a k)) *
      cwPowerInputWeight t (cwMiddleRight (pattern b) (ek b k') (ej b j'))) =
      if a = b ∧ b = c ∧ i' = i ∧ j' = j ∧ k = k' then 1 else 0 := by
  rw [cwPowerWeights_correct]
  by_cases h : a = b ∧ b = c
  · obtain ⟨rfl,rfl⟩ := h
    rw [cwMiddleTensor_mulCoeff]
    simp only [Equiv.apply_eq_iff_eq, true_and]
  · have hn : ¬ (a = b ∧ b = c ∧ i' = i ∧ j' = j ∧ k = k') :=
      fun e => h ⟨e.1,e.2.1⟩
    rw [if_neg hn]
    exact cwMiddleMixed_zero_of_isolated pattern hiso a b c h _ _ _ _ _ _

/-- Contract three linear combinations against a diagonal direct sum of
bilinear blocks. Only matching block labels contribute. -/
theorem diagonalBilinear_contraction {R L T : Type*}
    [CommSemiring R] [Fintype L] [Fintype T] [DecidableEq L]
    (X Y Z : L → T → R) (u v w : L → R) (δ : R)
    (h : ∀ a b c, (∑ t, X a t * Y b t * Z c t) =
      if a = b ∧ b = c then δ else 0) :
    (∑ t, (∑ a, u a * X a t) * (∑ b, v b * Y b t) * (∑ c, w c * Z c t)) =
      (∑ a, u a * v a * w a) * δ := by
  calc
    _ = ∑ t, ∑ a, ∑ b, ∑ c, (u a * v b * w c) * (X a t * Y b t * Z c t) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro a _
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      ac_rfl
    _ = ∑ a, ∑ b, ∑ c, (u a * v b * w c) * (if a = b ∧ b = c then δ else 0) := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset T)) (t := (Finset.univ : Finset L))]
      simp_rw [← Finset.mul_sum, h]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.sum_eq_single a]
      · rw [Fintype.sum_eq_single a]
        · simp
        · intro c hc
          simp [Ne.symm hc]
      · intro b hb
        simp [Ne.symm hb]

/-- Substitute one independent matrix product for each scalar product
of an outer formula. The composed formula uses the inner direct sum's
term indices, so its rank bound does not pay for a separate copy per
outer term. -/
def RectangularBilinearFormula.composeDiagonal
    {R I K J I' K' J' L T : Type*} [CommSemiring R] [Fintype L]
    (f : RectangularBilinearFormula R I K J L)
    (inner : L → RectangularBilinearFormula R I' K' J' T) :
    RectangularBilinearFormula R (I × I') (K × K') (J × J') T where
  leftWeight t p := ∑ a, f.leftWeight a (p.1.1,p.2.1) * (inner a).leftWeight t (p.1.2,p.2.2)
  rightWeight t q := ∑ b, f.rightWeight b (q.1.1,q.2.1) * (inner b).rightWeight t (q.1.2,q.2.2)
  outputWeight ij t := ∑ c, f.outputWeight (ij.1.1,ij.2.1) c * (inner c).outputWeight (ij.1.2,ij.2.2) t

theorem RectangularBilinearFormula.composeDiagonal_correct
    {R I K J I' K' J' L T : Type*} [CommSemiring R] [Fintype L] [Fintype T]
    [DecidableEq I] [DecidableEq K] [DecidableEq J]
    [DecidableEq I'] [DecidableEq K'] [DecidableEq J'] [DecidableEq L]
    (f : RectangularBilinearFormula R I K J L)
    (inner : L → RectangularBilinearFormula R I' K' J' T)
    (hf : ∀ i j (p : I × K) (q : K × J),
      (∑ a, f.outputWeight (i,j) a * f.leftWeight a p * f.rightWeight a q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0)
    (hd : ∀ a b c i j (p : I' × K') (q : K' × J'),
      (∑ t, (inner c).outputWeight (i,j) t * (inner a).leftWeight t p *
        (inner b).rightWeight t q) =
        if c = a ∧ a = b then (if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0) else 0)
    (i : I × I') (j : J × J') (p : (I × I') × (K × K')) (q : (K × K') × (J × J')) :
    let F := f.composeDiagonal inner
    (∑ t, F.outputWeight (i,j) t * F.leftWeight t p * F.rightWeight t q) =
      if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0 := by
  dsimp only [composeDiagonal]
  rw [diagonalBilinear_contraction _ _ _ _ _ _
    (if p.1.2 = i.2 ∧ q.2.2 = j.2 ∧ p.2.2 = q.1.2 then 1 else 0)
    (fun c a b => hd a b c i.2 j.2 (p.1.2,p.2.2) (q.1.2,q.2.2)), hf]
  simp only [Prod.ext_iff]
  split_ifs <;> simp_all

/-- An injection of outer terms into isolated CW patterns suffices for
substitution. All products share the interpolated CW term set. -/
theorem cwPower_substitution {q n : ℕ} {L M I K J I' K' J' : Type*}
    [Fintype L] [DecidableEq L] [DecidableEq M]
    [DecidableEq I] [DecidableEq K] [DecidableEq J]
    [DecidableEq I'] [DecidableEq K'] [DecidableEq J']
    (f : RectangularBilinearFormula ℚ I K J L)
    (hf : ∀ i j (p : I × K) (r : K × J),
      (∑ a, f.outputWeight (i,j) a * f.leftWeight a p * f.rightWeight a r) =
        if p.1 = i ∧ r.2 = j ∧ p.2 = r.1 then 1 else 0)
    (embed : L ↪ M) (pattern : M → Fin n → Fin 3)
    (ei : ∀ a, I' ≃ ({s // pattern a s = 1} → Fin q))
    (ek : ∀ a, K' ≃ ({s // pattern a s = 2} → Fin q))
    (ej : ∀ a, J' ≃ ({s // pattern a s = 0} → Fin q))
    (hiso : ∀ a b c, (∀ s, (if pattern a s = 0 then 1 else 0 : ℕ) +
      (if pattern b s = 1 then 1 else 0 : ℕ) + (if pattern c s = 2 then 1 else 0 : ℕ) = 1) →
      a = b ∧ b = c) :
    ∃ F : RectangularBilinearFormula ℚ (I × I') (K × K') (J × J') (CWPowerTerm q n),
      ∀ i j (p : (I × I') × (K × K')) (r : (K × K') × (J × J')),
        (∑ t, F.outputWeight (i,j) t * F.leftWeight t p * F.rightWeight t r) =
          if p.1 = i ∧ r.2 = j ∧ p.2 = r.1 then 1 else 0 := by
  let inner (a : L) : RectangularBilinearFormula ℚ I' K' J' (CWPowerTerm q n) :=
    { leftWeight := fun t p =>
        cwPowerInputWeight t (cwMiddleLeft (pattern (embed a)) (ei (embed a) p.1) (ek (embed a) p.2))
      rightWeight := fun t r =>
        cwPowerInputWeight t (cwMiddleRight (pattern (embed a)) (ek (embed a) r.1) (ej (embed a) r.2))
      outputWeight := fun ij t =>
        cwPowerOutputWeight t
          (cwMiddleOutput (pattern (embed a)) (ei (embed a) ij.1) (ej (embed a) ij.2)) }
  refine ⟨f.composeDiagonal inner, f.composeDiagonal_correct inner hf ?_⟩
  intro a b c i j p r
  dsimp only [inner]
  rw [cwPower_directSum pattern ei ek ej hiso]
  simp only [Function.Embedding.apply_eq_iff_eq]
  by_cases h : a = b ∧ b = c
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h' : ¬ (c = a ∧ a = b) := fun ⟨hca, hab⟩ => h ⟨hab, hab.symm.trans hca.symm⟩
    rw [if_neg (fun H => h ⟨H.1, H.2.1⟩), if_neg h']

/-- Tensor powers preserve diagonal independence and raise the block
capacity and the number of shared terms to the same power. -/
theorem RectangularBilinearFormula.power_diagonal_coeff
    {R I K J L T : Type*} [CommSemiring R] [Fintype T]
    [DecidableEq I] [DecidableEq K] [DecidableEq J] [DecidableEq L]
    (inner : L → RectangularBilinearFormula R I K J T)
    (hd : ∀ a b c i j (p : I × K) (r : K × J),
      (∑ t, (inner c).outputWeight (i,j) t * (inner a).leftWeight t p *
        (inner b).rightWeight t r) =
        if c = a ∧ a = b then (if p.1 = i ∧ r.2 = j ∧ p.2 = r.1 then 1 else 0) else 0)
    (n : ℕ) (a b c : Fin n → L) (i : Fin n → I) (j : Fin n → J)
    (p : (Fin n → I) × (Fin n → K)) (r : (Fin n → K) × (Fin n → J)) :
    let A := fun (t : Fin n → T) => ∏ s, (inner (a s)).leftWeight (t s) (p.1 s,p.2 s)
    let B := fun (t : Fin n → T) => ∏ s, (inner (b s)).rightWeight (t s) (r.1 s,r.2 s)
    let C := fun (t : Fin n → T) => ∏ s, (inner (c s)).outputWeight (i s,j s) (t s)
    (∑ t, C t * A t * B t) =
      if c = a ∧ a = b then (if p.1 = i ∧ r.2 = j ∧ p.2 = r.1 then 1 else 0) else 0 := by
  dsimp only
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (s : Fin n) (t : T) =>
    (inner (c s)).outputWeight (i s,j s) t * (inner (a s)).leftWeight t (p.1 s,p.2 s) *
      (inner (b s)).rightWeight t (r.1 s,r.2 s))]
  simp_rw [hd]
  by_cases h : c = a ∧ a = b ∧ p.1 = i ∧ r.2 = j ∧ p.2 = r.1
  · obtain ⟨rfl,rfl,hp,hr,hk⟩ := h
    simp [hp,hr,hk]
  · have hs : ∃ s, ¬ (c s = a s ∧ a s = b s ∧
        p.1 s = i s ∧ r.2 s = j s ∧ p.2 s = r.1 s) := by
      by_contra hn
      push Not at hn
      exact h ⟨funext fun s => (hn s).1, funext fun s => (hn s).2.1,
        funext fun s => (hn s).2.2.1, funext fun s => (hn s).2.2.2.1,
        funext fun s => (hn s).2.2.2.2⟩
    obtain ⟨s, hs⟩ := hs
    have hz : (if c s = a s ∧ a s = b s then
      (if p.1 s = i s ∧ r.2 s = j s ∧ p.2 s = r.1 s then (1 : R) else 0) else 0) = 0 := by
      split <;> (try split) <;> simp_all
    rw [Finset.prod_eq_zero (Finset.mem_univ s) hz]
    split <;> (try split) <;> simp_all

/-- A power of an outer formula can use a different tensor depth from
the diagonal family, as long as its terms fit in the powered block labels. -/
theorem RectangularBilinearFormula.power_substitution
    {R I K J I' K' J' L S T : Type*} [CommSemiring R] [Fintype L] [Fintype S] [Fintype T]
    [DecidableEq I] [DecidableEq K] [DecidableEq J]
    [DecidableEq I'] [DecidableEq K'] [DecidableEq J'] [DecidableEq L] [DecidableEq S]
    (f : RectangularBilinearFormula R I K J S)
    (hf : ∀ i j (p : I × K) (r : K × J),
      (∑ a, f.outputWeight (i,j) a * f.leftWeight a p * f.rightWeight a r) =
        if p.1 = i ∧ r.2 = j ∧ p.2 = r.1 then 1 else 0)
    (inner : L → RectangularBilinearFormula R I' K' J' T)
    (hd : ∀ a b c i j (p : I' × K') (r : K' × J'),
      (∑ t, (inner c).outputWeight (i,j) t * (inner a).leftWeight t p *
        (inner b).rightWeight t r) =
        if c = a ∧ a = b then (if p.1 = i ∧ r.2 = j ∧ p.2 = r.1 then 1 else 0) else 0)
    (m n : ℕ) (hcapacity : Fintype.card S ^ m ≤ Fintype.card L ^ n) :
    ∃ F : RectangularBilinearFormula R
        ((Fin m → I) × (Fin n → I')) ((Fin m → K) × (Fin n → K'))
        ((Fin m → J) × (Fin n → J')) (Fin n → T),
      ∀ i j p r, (∑ t, F.outputWeight (i,j) t * F.leftWeight t p * F.rightWeight t r) =
        if p.1 = i ∧ r.2 = j ∧ p.2 = r.1 then 1 else 0 := by
  have hcard : Fintype.card (Fin m → S) ≤ Fintype.card (Fin n → L) := by
    simpa using hcapacity
  let embed : (Fin m → S) ↪ (Fin n → L) :=
    (Fintype.equivFin _).toEmbedding.trans
      ((Fin.castLEEmb hcard).trans (Fintype.equivFin _).symm.toEmbedding)
  let blocks (a : Fin m → S) :
      RectangularBilinearFormula R (Fin n → I') (Fin n → K') (Fin n → J') (Fin n → T) :=
    { leftWeight := fun t p => ∏ s, (inner (embed a s)).leftWeight (t s) (p.1 s,p.2 s)
      rightWeight := fun t r => ∏ s, (inner (embed a s)).rightWeight (t s) (r.1 s,r.2 s)
      outputWeight := fun ij t => ∏ s, (inner (embed a s)).outputWeight (ij.1 s,ij.2 s) (t s) }
  refine ⟨(f.power m).composeDiagonal blocks,
    (f.power m).composeDiagonal_correct blocks (f.power_coeff hf m) ?_⟩
  intro a b c i j p r
  simpa only [blocks, Function.Embedding.apply_eq_iff_eq] using
    (RectangularBilinearFormula.power_diagonal_coeff inner hd n (embed a) (embed b) (embed c) i j p r)

/-- The outer depth that fits the block count also gives the expected
logarithmic dimension growth, with at most one outer tensor factor lost. -/
theorem rectangularSubstitution_depth (S L n : ℕ) (hS : 1 < S) (hL : 1 ≤ L) :
    ∃ m : ℕ, S^m ≤ L^n ∧ ∀ x y : ℕ, 1 ≤ x → 1 ≤ y →
      let rate := Real.log L / Real.log S * Real.log x + Real.log y
      (n : ℝ) * rate - Real.log x ≤ Real.log ((x^m * y^n : ℕ) : ℝ) ∧
        Real.log ((x^m * y^n : ℕ) : ℝ) ≤ (n : ℝ) * rate := by
  have hs : 1 < (S : ℝ) := by exact_mod_cast hS
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hlog : 0 < Real.log S := Real.log_pos hs
  let d : ℝ := (n : ℝ) * (Real.log L / Real.log S)
  let m : ℕ := ⌊d⌋₊
  have hd : 0 ≤ d := mul_nonneg (by positivity) (div_nonneg (Real.log_nonneg hl) hlog.le)
  have hm := Nat.floor_le hd
  have hm' := Nat.lt_floor_add_one d
  have hmul : d * Real.log S = (n : ℝ) * Real.log L := by
    dsimp [d]
    rw [mul_assoc, div_mul_cancel₀ _ hlog.ne']
  refine ⟨m, ?_, ?_⟩
  · have h : (S : ℝ)^m ≤ (L : ℝ)^n := by
      apply (Real.log_le_log_iff (pow_pos (by linarith) _) (pow_pos (by linarith) _)).mp
      rw [Real.log_pow, Real.log_pow, ← hmul]
      exact mul_le_mul_of_nonneg_right hm hlog.le
    exact_mod_cast h
  · intro x y hx hy
    have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
    have hy' : 1 ≤ (y : ℝ) := by exact_mod_cast hy
    have hxlog := Real.log_nonneg hx'
    dsimp only
    push_cast
    rw [Real.log_mul (pow_ne_zero _ (by linarith : (x : ℝ) ≠ 0))
      (pow_ne_zero _ (by linarith : (y : ℝ) ≠ 0)), Real.log_pow, Real.log_pow]
    have hlo := mul_le_mul_of_nonneg_right hm'.le hxlog
    have hhi := mul_le_mul_of_nonneg_right hm hxlog
    change d < (m : ℝ) + 1 at hm'
    change (m : ℝ) ≤ d at hm
    change d * Real.log x ≤ ((m : ℝ) + 1) * Real.log x at hlo
    change (m : ℝ) * Real.log x ≤ d * Real.log x at hhi
    dsimp [d] at hlo hhi
    constructor <;> nlinarith only [hlo, hhi]

/-- On each axis, substitution updates the log-dimension divided by
log-rank by an affine map, up to the explicitly bounded rounding loss. -/
theorem rectangularSubstitution_logRate (S L T n : ℕ)
    (hS : 1 < S) (hL : 1 ≤ L) (hT : 1 < T) (hn : 0 < n) :
    ∃ m : ℕ, S^m ≤ L^n ∧ ∀ x y : ℕ, 1 ≤ x → 1 ≤ y →
      let target := Real.log L / Real.log T * (Real.log x / Real.log S) +
        Real.log y / Real.log T
      let actual := Real.log ((x^m * y^n : ℕ) : ℝ) / Real.log ((T^n : ℕ) : ℝ)
      target - Real.log x / ((n : ℝ) * Real.log T) ≤ actual ∧ actual ≤ target := by
  obtain ⟨m, hm, hg⟩ := rectangularSubstitution_depth S L n hS hL
  refine ⟨m, hm, ?_⟩
  intro x y hx hy
  have ht : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) * Real.log T := mul_pos hn' ht
  obtain ⟨hlo,hhi⟩ := hg x y hx hy
  dsimp only
  rw [Nat.cast_pow, Real.log_pow]
  have heq : (Real.log L / Real.log T * (Real.log x / Real.log S) +
      Real.log y / Real.log T) * ((n : ℝ) * Real.log T) =
      (n : ℝ) * (Real.log L / Real.log S * Real.log x + Real.log y) := by
    field_simp [ht.ne', (Real.log_pos (by exact_mod_cast hS : 1 < (S : ℝ))).ne']
  constructor
  · apply (le_div_iff₀ hden).2
    rw [sub_mul, heq, div_mul_cancel₀ _ hden.ne']
    exact hlo
  · apply (div_le_iff₀ hden).2
    rwa [heq]

/-- The ideal affine update converges geometrically to the log dimension
per log-rank after dividing out the block count. -/
theorem rectangularSubstitution_iterate (a b x : ℝ) (ha : a ≠ 1) (k : ℕ) :
    (fun z : ℝ => a*z + b)^[k] x =
      b/(1-a) + a^k * (x - b/(1-a)) := by
  have hf : a * (b/(1-a)) + b = b/(1-a) := by
    field_simp [sub_ne_zero.mpr (Ne.symm ha)]
    ring
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    linear_combination hf

theorem rectangularSubstitution_tendsto (a b x : ℝ) (ha : 0 ≤ a) (ha' : a < 1) :
    Filter.Tendsto (fun k => (fun z : ℝ => a*z + b)^[k] x)
      Filter.atTop (nhds (b/(1-a))) := by
  simp_rw [rectangularSubstitution_iterate a b x ha'.ne]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha').mul_const
    (x - b/(1-a)) |>.const_add (b/(1-a))

/-- One choice of tensor depths gives a finite formula and approximates
the affine update simultaneously for every dimension up to the given bound. -/
theorem RectangularBilinearFormula.power_substitution_approx
    {R I K J I' K' J' L S T : Type*} [CommSemiring R] [Fintype L] [Fintype S] [Fintype T]
    [DecidableEq I] [DecidableEq K] [DecidableEq J]
    [DecidableEq I'] [DecidableEq K'] [DecidableEq J'] [DecidableEq L] [DecidableEq S]
    (f : RectangularBilinearFormula R I K J S)
    (hf : ∀ i j (p : I × K) (r : K × J),
      (∑ a, f.outputWeight (i,j) a * f.leftWeight a p * f.rightWeight a r) =
        if p.1 = i ∧ r.2 = j ∧ p.2 = r.1 then 1 else 0)
    (inner : L → RectangularBilinearFormula R I' K' J' T)
    (hd : ∀ a b c i j (p : I' × K') (r : K' × J'),
      (∑ t, (inner c).outputWeight (i,j) t * (inner a).leftWeight t p *
        (inner b).rightWeight t r) =
        if c = a ∧ a = b then (if p.1 = i ∧ r.2 = j ∧ p.2 = r.1 then 1 else 0) else 0)
    (hS : 1 < Fintype.card S) (hL : 1 ≤ Fintype.card L) (hT : 1 < Fintype.card T)
    (B : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ m n : ℕ, 0 < n ∧
      (∀ x y : ℕ, 1 ≤ x → x ≤ B → 1 ≤ y →
        Real.log (Fintype.card L) / Real.log (Fintype.card T) *
          (Real.log x / Real.log (Fintype.card S)) +
          Real.log y / Real.log (Fintype.card T) - ε <
          Real.log ((x^m * y^n : ℕ) : ℝ) / Real.log ((Fintype.card T ^ n : ℕ) : ℝ)) ∧
      ∃ F : RectangularBilinearFormula R
          ((Fin m → I) × (Fin n → I')) ((Fin m → K) × (Fin n → K'))
          ((Fin m → J) × (Fin n → J')) (Fin n → T),
        ∀ i j p r, (∑ t, F.outputWeight (i,j) t * F.leftWeight t p * F.rightWeight t r) =
          if p.1 = i ∧ r.2 = j ∧ p.2 = r.1 then 1 else 0 := by
  have ht : 0 < Real.log (Fintype.card T) := Real.log_pos (by exact_mod_cast hT)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log B / (ε * Real.log (Fintype.card T)))
  let n := N+1
  have hn : 0 < n := Nat.succ_pos _
  have hN' : (N : ℝ) ≤ n := by exact_mod_cast Nat.le_succ N
  have hsmall : Real.log B < ε * ((n : ℝ) * Real.log (Fintype.card T)) := by
    have h := (div_lt_iff₀ (mul_pos hε ht)).mp (hN.trans_le hN')
    rwa [← mul_assoc, mul_comm (n : ℝ) ε, mul_assoc] at h
  obtain ⟨m, hm, hg⟩ := rectangularSubstitution_logRate _ _ _ n hS hL hT hn
  refine ⟨m, n, hn, ?_, f.power_substitution hf inner hd m n hm⟩
  intro x y hx hxb hy
  have hlog : Real.log x ≤ Real.log B := Real.log_le_log
    (by exact_mod_cast (show 0 < x by omega)) (by exact_mod_cast hxb)
  have hden : 0 < (n : ℝ) * Real.log (Fintype.card T) :=
    mul_pos (by exact_mod_cast hn) ht
  have herr := (div_lt_iff₀ hden).2 (hlog.trans_lt hsmall)
  exact (sub_lt_sub_left herr _).trans_le (hg x y hx hy).1

/-- Approximate substitution can be repeated with arbitrarily small total
loss for any fixed finite number of steps, simultaneously on every axis. -/
theorem rectangularSubstitution_iterate_approx {D : Type*}
    (P : (D → ℝ) → Prop) (a : ℝ) (b x : D → ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : P x)
    (step : ∀ u, P u → ∀ δ : ℝ, 0 < δ →
      ∃ v, P v ∧ ∀ d, a * u d + b d - δ < v d)
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ u, P u ∧ ∀ d, (fun z : ℝ => a*z + b d)^[k] (x d) - ε < u d := by
  induction k generalizing ε with
  | zero =>
    exact ⟨x, hx, fun d => sub_lt_self _ hε⟩
  | succ k ih =>
    obtain ⟨u, hu, hnear⟩ := ih (ε/2) (by positivity)
    obtain ⟨v, hv, hstep⟩ := step u hu (ε/2) (by positivity)
    refine ⟨v, hv, fun d => ?_⟩
    rw [Function.iterate_succ_apply']
    have hmul := mul_le_mul_of_nonneg_left (hnear d).le ha
    have herr := mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ ε/2)
    nlinarith only [hmul, herr, hstep d]

/-- A finite collection of axis rates can simultaneously approach the
fixed point whenever the approximate update preserves feasibility. -/
theorem rectangularSubstitution_fixedPoint_approx {D : Type*} [Finite D]
    (P : (D → ℝ) → Prop) (a : ℝ) (b x : D → ℝ)
    (ha : 0 ≤ a) (ha' : a < 1) (hx : P x)
    (step : ∀ u, P u → ∀ δ : ℝ, 0 < δ →
      ∃ v, P v ∧ ∀ d, a * u d + b d - δ < v d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ u, P u ∧ ∀ d, b d/(1-a) - ε < u d := by
  have hnear : ∀ᶠ k : ℕ in Filter.atTop, ∀ d,
      b d/(1-a) - ε/2 < (fun z : ℝ => a*z + b d)^[k] (x d) :=
    Filter.eventually_all.2 fun d =>
      (rectangularSubstitution_tendsto a (b d) (x d) ha ha').eventually
        (eventually_gt_nhds (by linarith))
  obtain ⟨k, hk⟩ := hnear.exists
  obtain ⟨u, hu, hstep⟩ :=
    rectangularSubstitution_iterate_approx P a b x ha ha'.le hx step k (ε/2) (by positivity)
  exact ⟨u, hu, fun d => by linarith [hk d, hstep d]⟩

/-- Simultaneous homogeneous direct-sum bound over a commutative semiring.
A single finite formula attains all three normalized log dimensions
up to the requested positive loss. -/
theorem RectangularBilinearFormula.exists_of_diagonal
    {R L T : Type*} [CommSemiring R] [Fintype L] [Fintype T] [DecidableEq L]
    (i₀ k₀ j₀ : ℕ) (hi : 1 ≤ i₀) (hk : 1 ≤ k₀) (hj : 1 ≤ j₀)
    (inner : L → RectangularBilinearFormula R (Fin i₀) (Fin k₀) (Fin j₀) T)
    (hd : ∀ a b c i j (p : Fin i₀ × Fin k₀) (r : Fin k₀ × Fin j₀),
      (∑ t, (inner c).outputWeight (i,j) t * (inner a).leftWeight t p *
        (inner b).rightWeight t r) =
        if c = a ∧ a = b then (if p.1 = i ∧ r.2 = j ∧ p.2 = r.1 then 1 else 0) else 0)
    (hL : 1 ≤ Fintype.card L) (hLT : Fintype.card L < Fintype.card T)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (d : Fin 3 → ℕ) (r : ℕ), (∀ a, 1 ≤ d a) ∧ 1 < r ∧
      (∀ a, Real.log ((![i₀,k₀,j₀] : Fin 3 → ℕ) a) /
        (Real.log (Fintype.card T) - Real.log (Fintype.card L)) - ε <
        Real.log (d a) / Real.log r) ∧
      ∃ F : RectangularBilinearFormula R (Fin (d 0)) (Fin (d 1)) (Fin (d 2)) (Fin r),
        ∀ i j p q, (∑ t, F.outputWeight (i,j) t * F.leftWeight t p * F.rightWeight t q) =
          if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0 := by
  let e : Fin 3 → ℕ := ![i₀,k₀,j₀]
  let a := Real.log (Fintype.card L) / Real.log (Fintype.card T)
  let b : Fin 3 → ℝ := fun s => Real.log (e s) / Real.log (Fintype.card T)
  let P (u : Fin 3 → ℝ) := ∃ (d : Fin 3 → ℕ) (r : ℕ), (∀ s, 1 ≤ d s) ∧ 1 < r ∧
    (∀ s, u s = Real.log (d s) / Real.log r) ∧
    ∃ F : RectangularBilinearFormula R (Fin (d 0)) (Fin (d 1)) (Fin (d 2)) (Fin r),
      ∀ i j p q, (∑ t, F.outputWeight (i,j) t * F.leftWeight t p * F.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0
  have he : ∀ s, 1 ≤ e s := by
    intro s
    fin_cases s
    · exact hi
    · exact hk
    · exact hj
  have hT : 1 < Fintype.card T := hL.trans_lt hLT
  have ht : 0 < Real.log (Fintype.card T) := Real.log_pos (by exact_mod_cast hT)
  have hl : 0 ≤ Real.log (Fintype.card L) := Real.log_nonneg (by exact_mod_cast hL)
  have hlt : Real.log (Fintype.card L) < Real.log (Fintype.card T) :=
    Real.log_lt_log (by exact_mod_cast (show 0 < Fintype.card L by omega)) (by exact_mod_cast hLT)
  have hzero : P (fun _ => 0) := by
    refine ⟨fun _ => 1, 2, fun _ => le_rfl, by decide, by simp, ?_⟩
    refine ⟨⟨fun _ _ => 1, fun _ _ => 1, fun _ t => if t = 0 then 1 else 0⟩, ?_⟩
    intro i j p q
    simp [Subsingleton.elim p.1 i, Subsingleton.elim q.2 j, Subsingleton.elim p.2 q.1]
  have hstep : ∀ u, P u → ∀ δ : ℝ, 0 < δ →
      ∃ v, P v ∧ ∀ s, a * u s + b s - δ < v s := by
    intro u hu δ hδ
    obtain ⟨d, r, hdpos, hr, hu, f, hf⟩ := hu
    obtain ⟨m,n,hn,hnear,F,hF⟩ := f.power_substitution_approx hf inner hd
      (by simpa using hr) hL hT (max (d 0) (max (d 1) (d 2))) δ hδ
    let D : Fin 3 → ℕ := fun s => d s ^ m * e s ^ n
    let r' := Fintype.card T ^ n
    let ei : Fin (D 0) ≃ ((Fin m → Fin (d 0)) × (Fin n → Fin i₀)) :=
      (Fintype.equivFinOfCardEq (by simp [D, e])).symm
    let ek : Fin (D 1) ≃ ((Fin m → Fin (d 1)) × (Fin n → Fin k₀)) :=
      (Fintype.equivFinOfCardEq (by simp [D, e])).symm
    let ej : Fin (D 2) ≃ ((Fin m → Fin (d 2)) × (Fin n → Fin j₀)) :=
      (Fintype.equivFinOfCardEq (by simp [D, e])).symm
    let et : Fin r' ≃ (Fin n → T) := (Fintype.equivFinOfCardEq (by simp [r'])).symm
    refine ⟨fun s => Real.log (D s) / Real.log r', ?_, ?_⟩
    · refine ⟨D, r', fun s => Nat.one_le_iff_ne_zero.mpr ?_, one_lt_pow₀ hT hn.ne',
        fun _ => rfl, ?_⟩
      · exact Nat.mul_ne_zero (pow_ne_zero _ (by have := hdpos s; omega))
          (pow_ne_zero _ (by have := he s; omega))
      · refine ⟨⟨fun t p => F.leftWeight (et t) (ei p.1,ek p.2),
          fun t q => F.rightWeight (et t) (ek q.1,ej q.2),
          fun ij t => F.outputWeight (ei ij.1,ej ij.2) (et t)⟩, ?_⟩
        intro i j p q
        dsimp only
        rw [Fintype.sum_equiv et _ (fun t => F.outputWeight (ei i,ej j) t *
          F.leftWeight t (ei p.1,ek p.2) * F.rightWeight t (ek q.1,ej q.2)) (fun _ => rfl)]
        simpa only [Equiv.apply_eq_iff_eq] using hF (ei i) (ej j) (ei p.1,ek p.2) (ek q.1,ej q.2)
    · intro s
      have hmax : d s ≤ max (d 0) (max (d 1) (d 2)) := by
        fin_cases s
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      simpa only [a, b, hu, D, r', Fintype.card_fin] using
        hnear (d s) (e s) (hdpos s) hmax (he s)
  obtain ⟨u, ⟨d,r,hdpos,hr,hu,F,hF⟩, hnear⟩ :=
    rectangularSubstitution_fixedPoint_approx P a b (fun _ => 0)
      (div_nonneg hl ht.le) ((div_lt_one ht).2 hlt) hzero hstep ε hε
  refine ⟨d,r,hdpos,hr,?_,F,hF⟩
  intro s
  have hrate : b s / (1-a) = Real.log (e s) /
      (Real.log (Fintype.card T) - Real.log (Fintype.card L)) := by
    dsimp [a,b]
    field_simp [ht.ne', (sub_pos.mpr hlt).ne']
  simpa only [hrate, hu] using hnear s

/-- A homogeneous isolated pattern family gives simultaneous rectangular
rank rates with the full CW interpolation cost and the block count saving. -/
theorem cwPower_exists_rectangular_rates {q n : ℕ} {L : Type*}
    [Fintype L] [DecidableEq L]
    (i k j : ℕ) (hi : 1 ≤ i) (hk : 1 ≤ k) (hj : 1 ≤ j)
    (pattern : L → Fin n → Fin 3)
    (ei : ∀ a, Fin i ≃ ({s // pattern a s = 1} → Fin q))
    (ek : ∀ a, Fin k ≃ ({s // pattern a s = 2} → Fin q))
    (ej : ∀ a, Fin j ≃ ({s // pattern a s = 0} → Fin q))
    (hiso : ∀ a b c, (∀ s, (if pattern a s = 0 then 1 else 0 : ℕ) +
      (if pattern b s = 1 then 1 else 0 : ℕ) + (if pattern c s = 2 then 1 else 0 : ℕ) = 1) →
      a = b ∧ b = c)
    (hL : 1 ≤ Fintype.card L) (hLT : Fintype.card L < (n*9+1)*(q+2)^n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (d : Fin 3 → ℕ) (r : ℕ), (∀ a, 1 ≤ d a) ∧ 1 < r ∧
      (∀ a, Real.log ((![i,k,j] : Fin 3 → ℕ) a) /
        (Real.log ((n*9+1)*(q+2)^n : ℕ) - Real.log (Fintype.card L)) - ε <
        Real.log (d a) / Real.log r) ∧
      ∃ F : RectangularBilinearFormula ℚ (Fin (d 0)) (Fin (d 1)) (Fin (d 2)) (Fin r),
        ∀ i j p q, (∑ t, F.outputWeight (i,j) t * F.leftWeight t p * F.rightWeight t q) =
          if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0 := by
  let inner (a : L) : RectangularBilinearFormula ℚ (Fin i) (Fin k) (Fin j) (CWPowerTerm q n) :=
    { leftWeight := fun t p =>
        cwPowerInputWeight t (cwMiddleLeft (pattern a) (ei a p.1) (ek a p.2))
      rightWeight := fun t r =>
        cwPowerInputWeight t (cwMiddleRight (pattern a) (ek a r.1) (ej a r.2))
      outputWeight := fun ij t =>
        cwPowerOutputWeight t (cwMiddleOutput (pattern a) (ei a ij.1) (ej a ij.2)) }
  rw [← cwPowerTerm_card q n] at hLT ⊢
  refine RectangularBilinearFormula.exists_of_diagonal i k j hi hk hj inner ?_ hL hLT ε hε
  intro a b c i' j' p r
  dsimp only [inner]
  rw [cwPower_directSum pattern ei ek ej hiso]
  by_cases h : a = b ∧ b = c
  · obtain ⟨rfl,rfl⟩ := h
    simp
  · have h' : ¬ (c = a ∧ a = b) := fun ⟨hca, hab⟩ => h ⟨hab,hab.symm.trans hca.symm⟩
    rw [if_neg (fun H => h ⟨H.1,H.2.1⟩), if_neg h']

/-- Pruning inside a fixed shape suffices. Any mixed partition of three
surviving masks already has that shape and passes all three hash tests. -/
theorem cwHashPruned_shape_isolated {n a b : ℕ} {R : Type*}
    [Field R] [DecidableEq R] [Fintype R]
    (colors : Finset R) (seed : CWHashSeed n R)
    (x y z : Fin n → Fin 3)
    (hx : x ∈ cwPrunedPatterns ((cwShapePatterns n a b).filter (cwHashEligible colors seed)))
    (hy : y ∈ cwPrunedPatterns ((cwShapePatterns n a b).filter (cwHashEligible colors seed)))
    (hz : z ∈ cwPrunedPatterns ((cwShapePatterns n a b).filter (cwHashEligible colors seed)))
    (h : ∀ s, (if x s = 0 then 1 else 0 : ℕ) + (if y s = 1 then 1 else 0 : ℕ) +
      (if z s = 2 then 1 else 0 : ℕ) = 1) : x = y ∧ y = z := by
  let good := (cwShapePatterns n a b).filter (cwHashEligible colors seed)
  have keep {p} (hp : p ∈ cwPrunedPatterns good) :
      p ∈ cwShapePatterns n a b ∧ cwHashEligible colors seed p :=
    Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
  obtain ⟨p,h₀,h₁,h₂⟩ := cwMiddle_partition_assemble x y z h
  have hp : p ∈ good := Finset.mem_filter.mpr ⟨
    cwShapePatterns_mem p |>.mpr ⟨
      (congrArg Finset.card (cwPositions_eq_of_mask_eq 0 _ _ h₀)).trans
        (cwShapePatterns_sizes (keep hx).1).1,
      (congrArg Finset.card (cwPositions_eq_of_mask_eq 1 _ _ h₁)).trans
        (cwShapePatterns_sizes (keep hy).1).2.1⟩,
    by
      intro r
      fin_cases r
      · exact h₀.symm ▸ (keep hx).2 0
      · exact h₁.symm ▸ (keep hy).2 1
      · exact h₂.symm ▸ (keep hz).2 2⟩
  have e₀ := cwPrunedPatterns_unique good x p hx hp 0 h₀.symm
  have e₁ := cwPrunedPatterns_unique good y p hy hp 1 h₁.symm
  have e₂ := cwPrunedPatterns_unique good z p hz hp 2 h₂.symm
  exact ⟨e₀.trans e₁.symm, e₁.trans e₂.symm⟩

/-- If the field size is at least twice the collision factor, at
least half the eligible incidence count is available to certify survivors. -/
theorem cwHashShape_budget {n : ℕ} {R : Type*} [Fintype R]
    (P C colors target : ℕ) (hn : 0 < n)
    (hC : 2*C ≤ Fintype.card R)
    (htarget : 2*(Fintype.card R)^2*target ≤ P*colors) :
    Fintype.card (CWHashSeed n R)*target +
      (P*C)*((Fintype.card R)^(n-1)*colors) ≤ P*((Fintype.card R)^n*colors) := by
  let M := Fintype.card R
  have hc : Fintype.card (CWHashSeed n R) = M^n*M^2 := by simp [M, pow_two]
  have hp : M^(n-1)*M = M^n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hc]
  change M^n*M^2*target + P*C*(M^(n-1)*colors) ≤ P*(M^n*colors)
  have hfirst : 2*(M^n*M^2*target) ≤ P*(M^n*colors) := by
    calc
      _ = M^n*(2*M^2*target) := by ring
      _ ≤ M^n*(P*colors) := Nat.mul_le_mul_left _ htarget
      _ = _ := by ring
  have hsecond : 2*(P*C*(M^(n-1)*colors)) ≤ P*(M^n*colors) := by
    calc
      _ = P*(M^(n-1)*(2*C)*colors) := by ring
      _ ≤ P*(M^(n-1)*M*colors) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC))
      _ = _ := by rw [hp]
  omega

/-- The target obtained by integer division satisfies the reduced
survivor budget. -/
theorem cwHashShape_budget_floor {n : ℕ} {R : Type*} [Fintype R]
    (P C colors : ℕ) (hn : 0 < n) (hC : 2*C ≤ Fintype.card R) :
    let M := Fintype.card R
    let target := P*colors / (2*M^2)
    Fintype.card (CWHashSeed n R)*target +
      (P*C)*(M^(n-1)*colors) ≤ P*(M^n*colors) := by
  dsimp only
  apply cwHashShape_budget P C colors _ hn hC
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

/-- The Behrend lower bound can certify the hashing budget directly
from the modulus, without constructing a finite color set in Lean. -/
theorem cwHashShape_behrend_budget (n M P C target : ℕ) [NeZero M]
    (hn : 0 < n) (hC : 2*C ≤ M)
    (htarget : ((2*M^2*target : ℕ) : ℝ) ≤
      (P : ℝ) * (((M/2 : ℕ) : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (M/2 : ℕ))))) :
    ∃ colors : Finset (ZMod M),
      (∀ x ∈ colors, ∀ y ∈ colors, ∀ z ∈ colors, x+y = 2*z → x = y) ∧
      Fintype.card (CWHashSeed n (ZMod M))*target + (P*C)*(M^(n-1)*colors.card) ≤
        P*(M^n*colors.card) := by
  obtain ⟨colors,hcard,hfree⟩ := cwBehrendColors_lower_bound M
  have htarget' : 2*M^2*target ≤ P*colors.card := by
    exact_mod_cast htarget.trans (mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ (P : ℝ)))
  refine ⟨colors,hfree,?_⟩
  have hm : Fintype.card (ZMod M) = M := ZMod.card M
  have hb := cwHashShape_budget (R := ZMod M) P C colors.card target hn
    (by rwa [hm]) (by rwa [hm])
  simpa only [hm] using hb

/-- The finite hashing budget for a specified shape supplies a rational
matrix multiplication formula with the corresponding rectangular rates. -/
theorem cwShape_exists_rectangular_rates {R : Type*}
    [Field R] [NeZero (2 : R)] [Fintype R] [DecidableEq R]
    (n a b q target : ℕ) (hn : 0 < n) (hq : 1 ≤ q) (hpos : 0 < target)
    (colors : Finset R)
    (hfree : ∀ x ∈ colors, ∀ y ∈ colors, ∀ z ∈ colors, x+y = 2*z → x = y)
    (hbudget : let s : Fin 3 → ℕ := ![a,b,n-a-b]
      let P := n.choose a * (n-a).choose b
      Fintype.card (CWHashSeed n R) * target +
        (P * ∑ r : Fin 3, ((n-s r).choose (s (r+1))-1)) *
          ((Fintype.card R)^(n-1) * colors.card) ≤ P * ((Fintype.card R)^n * colors.card))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (d : Fin 3 → ℕ) (r : ℕ), (∀ u, 1 ≤ d u) ∧ 1 < r ∧
      (∀ u, Real.log ((![q^b,q^(n-a-b),q^a] : Fin 3 → ℕ) u) /
        (Real.log ((n*9+1)*(q+2)^n : ℕ) - Real.log target) - ε <
        Real.log (d u) / Real.log r) ∧
      ∃ F : RectangularBilinearFormula ℚ (Fin (d 0)) (Fin (d 1)) (Fin (d 2)) (Fin r),
        ∀ i j p w, (∑ t, F.outputWeight (i,j) t * F.leftWeight t p * F.rightWeight t w) =
          if p.1 = i ∧ w.2 = j ∧ p.2 = w.1 then 1 else 0 := by
  classical
  let s : Fin 3 → ℕ := ![a,b,n-a-b]
  have hs : ∀ p ∈ cwShapePatterns n a b, ∀ u, (cwPositions u p).card = s u := by
    intro p hp u
    obtain ⟨h₀,h₁,h₂⟩ := cwShapePatterns_sizes hp
    fin_cases u
    · exact h₀
    · exact h₁
    · exact h₂
  obtain ⟨seed,hseed⟩ := cwHashPruned_exists_shape (cwShapePatterns n a b) s hs colors hfree target
    (by simpa only [cwShapePatterns_card] using hbudget)
  let good := cwPrunedPatterns ((cwShapePatterns n a b).filter (cwHashEligible colors seed))
  let L := {p // p ∈ good}
  have hcount : target ≤ Fintype.card L := by simpa [L, good] using hseed
  have hL : 1 ≤ Fintype.card L := hpos.trans_le hcount
  have htotal : Fintype.card L ≤ 3^n := by
    simpa [L] using Fintype.card_le_of_injective (Subtype.val : L → (Fin n → Fin 3)) Subtype.val_injective
  have hLT : Fintype.card L < (n*9+1)*(q+2)^n := by
    have hpow : 3^n ≤ (q+2)^n := Nat.pow_le_pow_left (by omega) _
    exact (htotal.trans hpow).trans_lt (by
      have hp : 0 < (q+2)^n := by positivity
      exact lt_mul_of_one_lt_left hp (by omega))
  have eqAxis (p : L) (u : Fin 3) :
      Fin (q ^ s u) ≃ ({t // p.val t = u} → Fin q) := by
    have hp : p.val ∈ cwShapePatterns n a b :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp p.property).1).1
    have hc : Fintype.card {t // p.val t = u} = s u := by
      rw [← hs p.val hp u]
      apply Fintype.card_ofFinset (cwPositions u p.val)
    exact (Fintype.equivFinOfCardEq (by simp [hc])).symm
  obtain ⟨d,r,hd,hr,hnear,F,hF⟩ := cwPower_exists_rectangular_rates
    (q := q) (q^b) (q^(n-a-b)) (q^a) (one_le_pow₀ hq) (one_le_pow₀ hq) (one_le_pow₀ hq)
    (Subtype.val : L → Fin n → Fin 3) (fun p => eqAxis p 1)
    (fun p => eqAxis p 2) (fun p => eqAxis p 0)
    (fun x y z h => by
      obtain ⟨hxy,hyz⟩ := cwHashPruned_shape_isolated colors seed _ _ _
        x.property y.property z.property h
      exact ⟨Subtype.ext hxy,Subtype.ext hyz⟩)
    hL hLT ε hε
  refine ⟨d,r,hd,hr,?_,F,hF⟩
  intro u
  have hl : Real.log target ≤ Real.log (Fintype.card L) :=
    Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hcount)
  have ht : Real.log (Fintype.card L) < Real.log ((n*9+1)*(q+2)^n : ℕ) :=
    Real.log_lt_log (by exact_mod_cast (show 0 < Fintype.card L by omega)) (by exact_mod_cast hLT)
  have hlog : 0 ≤ Real.log ((![q^b,q^(n-a-b),q^a] : Fin 3 → ℕ) u) := by
    apply Real.log_nonneg
    fin_cases u <;> change 1 ≤ (↑(q^_) : ℝ) <;> exact_mod_cast (one_le_pow₀ hq : 1 ≤ q^_)
  exact (sub_le_sub_right
    (div_le_div_of_nonneg_left hlog (sub_pos.mpr ht) (sub_le_sub_left hl _)) ε).trans_lt (hnear u)

/-- An odd prime modulus and scalar numerical inequalities suffice to
certify a finite rational formula with the specified rectangular rates. -/
theorem cwShape_exists_rectangular_rates_behrend
    (n a b q target M : ℕ) (hn : 0 < n) (hq : 1 ≤ q) (hpos : 0 < target)
    (hprime : M.Prime) (hodd : 2 < M)
    (hC : let s : Fin 3 → ℕ := ![a,b,n-a-b]
      2 * ∑ u : Fin 3, ((n-s u).choose (s (u+1))-1) ≤ M)
    (htarget : ((2*M^2*target : ℕ) : ℝ) ≤
      ((n.choose a * (n-a).choose b : ℕ) : ℝ) *
        (((M/2 : ℕ) : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (M/2 : ℕ)))))
    (rates : Fin 3 → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hrates : ∀ u, rates u ≤ Real.log ((![q^b,q^(n-a-b),q^a] : Fin 3 → ℕ) u) /
      (Real.log ((n*9+1)*(q+2)^n : ℕ) - Real.log target) - ε) :
    ∃ (d : Fin 3 → ℕ) (r : ℕ), (∀ u, 1 ≤ d u) ∧ 1 < r ∧
      (∀ u, rates u < Real.log (d u) / Real.log r) ∧
      ∃ F : RectangularBilinearFormula ℚ (Fin (d 0)) (Fin (d 1)) (Fin (d 2)) (Fin r),
        ∀ i j p w, (∑ t, F.outputWeight (i,j) t * F.leftWeight t p * F.rightWeight t w) =
          if p.1 = i ∧ w.2 = j ∧ p.2 = w.1 then 1 else 0 := by
  let : Fact M.Prime := ⟨hprime⟩
  let : NeZero M := ⟨hprime.ne_zero⟩
  let : NeZero (2 : ZMod M) := ⟨by
    intro h
    have hdvd : M ∣ 2 := (ZMod.natCast_eq_zero_iff 2 M).mp (by simpa using h)
    exact (not_le_of_gt hodd) (Nat.le_of_dvd (by decide) hdvd)⟩
  obtain ⟨colors,hfree,hbudget⟩ := cwHashShape_behrend_budget n M _ _ target hn hC htarget
  obtain ⟨d,r,hd,hr,hnear,F,hF⟩ := cwShape_exists_rectangular_rates
    n a b q target hn hq hpos colors hfree (by simpa only [ZMod.card] using hbudget) ε hε
  exact ⟨d,r,hd,hr,fun u => (hrates u).trans_lt (hnear u),F,hF⟩

/-- Evaluation and interpolation give a decomposition of
ordinary convolution with exactly the output length as its term count. -/
theorem convolutionTensor_rank_upper_field (K : Type) [Field K] [CharZero K] (r s : ℕ) :
    ∃ (X : Fin (r+s-1) → Fin r → K) (Y : Fin (r+s-1) → Fin s → K)
      (Z : Fin (r+s-1) → Fin (r+s-1) → K),
      ∀ i j k, (∑ t, Z t k * X t i * Y t j) =
        if i.val + j.val = k.val then 1 else 0 := by
  let node (t : Fin (r+s-1)) : K := t.val
  have hn : Function.Injective node := by
    intro a b h
    apply Fin.ext
    change (a.val : K) = (b.val : K) at h
    exact_mod_cast h
  refine ⟨fun t i => node t ^ i.val, fun t j => node t ^ j.val,
    fun t k => (Lagrange.basis Finset.univ node t).coeff k.val, ?_⟩
  intro i j k
  let P : Polynomial K := Polynomial.X ^ (i.val + j.val)
  have hdeg : P.degree < Fintype.card (Fin (r+s-1)) := by
    rw [Fintype.card_fin]
    apply Polynomial.degree_le_natDegree.trans_lt
    apply WithBot.coe_lt_coe.mpr
    rw [show P.natDegree = i.val+j.val by simp [P]]
    have hi := i.isLt
    have hj := j.isLt
    change i.val + j.val < r+s-1
    omega
  have hP : P = Lagrange.interpolate Finset.univ node (fun t => P.eval (node t)) :=
    Lagrange.eq_interpolate hn.injOn (by simpa using hdeg)
  have hcoeff := congrArg (fun Q : Polynomial K => Q.coeff k.val) hP
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
  calc
    _ = ∑ t, (Polynomial.C (P.eval (node t)) *
        Lagrange.basis Finset.univ node t).coeff k.val := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Polynomial.coeff_C_mul]
      simp [P, pow_add]
      ring
    _ = P.coeff k.val := hcoeff.symm
    _ = _ := by simp [P, Polynomial.coeff_X_pow, eq_comm]

/-- Evaluation and interpolation give a rational decomposition of
ordinary convolution with exactly the output length as its term count. -/
theorem convolutionTensor_rank_upper (r s : ℕ) :
    ∃ (X : Fin (r+s-1) → Fin r → ℚ) (Y : Fin (r+s-1) → Fin s → ℚ)
      (Z : Fin (r+s-1) → Fin (r+s-1) → ℚ),
      ∀ i j k, (∑ t, Z t k * X t i * Y t j) =
        if i.val + j.val = k.val then 1 else 0 :=
  convolutionTensor_rank_upper_field ℚ r s

/-- Wolstenholme's inequality in the form used to convert the angular
constraint on tensor characters into a weighted exponent bound. -/
theorem rectangular_wolstenholme (A B C u v w : ℝ)
    (hangles : A+B+C = Real.pi) :
    2*(v*w*Real.cos A + w*u*Real.cos B + u*v*Real.cos C) ≤ u^2 + v^2 + w^2 := by
  have hA : Real.cos A = -(Real.cos C * Real.cos B - Real.sin C * Real.sin B) := by
    have he : A = Real.pi - (C+B) := by linarith
    rw [he, Real.cos_pi_sub, Real.cos_add]
  have hB := Real.sin_sq_add_cos_sq B
  have hC := Real.sin_sq_add_cos_sq C
  have hid :
      (u-v*Real.cos C-w*Real.cos B)^2 + (v*Real.sin C-w*Real.sin B)^2 =
        u^2+v^2+w^2 - 2*(v*w*Real.cos A+w*u*Real.cos B+u*v*Real.cos C) := by
    rw [hA]
    linear_combination w^2*hB + v^2*hC
  have hnonneg := add_nonneg
    (sq_nonneg (u-v*Real.cos C-w*Real.cos B))
    (sq_nonneg (v*Real.sin C-w*Real.sin B))
  rw [hid] at hnonneg
  linarith

/-- The angular constraint implies the input/output-size exponent on
the branch where the smallest coefficient is at most the harmonic threshold. -/
theorem rectangular_angle_size_bound (a b c A B C : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) (hc : c ≤ a*b/(a+b))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hA' : A ≤ Real.pi/2) (hB' : B ≤ Real.pi/2) (hC' : C ≤ Real.pi/2)
    (hsum : Real.pi/2 ≤ A+B+C) :
    a*Real.cos A^2 + b*Real.cos B^2 + c*Real.cos C^2 ≤ a+b := by
  let t := (Real.pi/2)/(A+B+C)
  have hsum' : 0 < A+B+C := (half_pos Real.pi_pos).trans_le hsum
  have ht : 0 ≤ t := div_nonneg (half_pos Real.pi_pos).le hsum'.le
  have ht' : t ≤ 1 := (div_le_one hsum').2 hsum
  have he : 2*(t*A)+2*(t*B)+2*(t*C) = Real.pi := by
    calc
      _ = 2*(t*(A+B+C)) := by ring
      _ = _ := by dsimp [t]; rw [div_mul_cancel₀ _ hsum'.ne']; ring
  have hmono (D : ℝ) (hD : 0 ≤ D) (hD' : D ≤ Real.pi/2) :
      Real.cos D^2 ≤ Real.cos (t*D)^2 := by
    have hle : t*D ≤ D := mul_le_of_le_one_left hD ht'
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg ht hD)
      (by linarith [Real.pi_pos]) hle
    have hnon := Real.cos_nonneg_of_mem_Icc (show D ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos], hD'⟩)
    exact pow_le_pow_left₀ hnon hcos _
  have hangle := rectangular_wolstenholme _ _ _ b a (a+b) he
  have hdouble (D : ℝ) : Real.cos (2*D) = 2*Real.cos D^2-1 := by
    rw [Real.cos_two_mul]
  simp only [hdouble] at hangle
  have hbound : (a+b)*(a*Real.cos (t*A)^2 + b*Real.cos (t*B)^2) +
      a*b*Real.cos (t*C)^2 ≤ (a+b)*(a+b) := by
    nlinarith only [hangle]
  calc
    _ ≤ a*Real.cos A^2 + b*Real.cos B^2 + (a*b/(a+b))*Real.cos C^2 := by
      gcongr
    _ ≤ a*Real.cos (t*A)^2 + b*Real.cos (t*B)^2 + (a*b/(a+b))*Real.cos (t*C)^2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hmono A hA hA') ha)
        (mul_le_mul_of_nonneg_left (hmono B hB hB') hb))
        (mul_le_mul_of_nonneg_left (hmono C hC hC') (div_nonneg (mul_nonneg ha hb) hab.le))
    _ ≤ a+b := by
      apply le_of_mul_le_mul_left _ hab
      calc
        _ = (a+b)*(a*Real.cos (t*A)^2 + b*Real.cos (t*B)^2) +
            a*b*Real.cos (t*C)^2 := by
          field_simp [hab.ne']
        _ ≤ _ := hbound

/-- The two sorted selector shapes of the APSP witness lie on the
size-bound branch of the angular estimate. -/
theorem apsp_selector_angle_bounds (A B C : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hA' : A ≤ Real.pi/2) (hB' : B ≤ Real.pi/2) (hC' : C ≤ Real.pi/2)
    (hsum : Real.pi/2 ≤ A+B+C) :
    11*Real.cos A^2 + (11/10)*Real.cos B^2 + Real.cos C^2 ≤ 121/10 ∧
    10*Real.cos A^2 + Real.cos B^2 + (9/10)*Real.cos C^2 ≤ 11 := by
  constructor
  · convert rectangular_angle_size_bound 11 (11/10) 1 A B C
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hA hB hC hA' hB' hC' hsum using 1 <;> ring
  · convert rectangular_angle_size_bound 10 1 (9/10) A B C
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hA hB hC hA' hB' hC' hsum using 1 <;> ring

/-- A quadratic nonnegative on all positive ratios constrains its
linear coefficient, including when either endpoint coefficient vanishes. -/
theorem quadratic_positive_ratio_bound (A B C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ t > 0, 0 ≤ A*t^2+B*t+C) : -2*Real.sqrt (A*C) ≤ B := by
  by_cases hb : 0 ≤ B
  · linarith [Real.sqrt_nonneg (A*C)]
  · have hd : discrim A B C ≤ 0 := by
      apply discrim_le_zero
      intro t
      by_cases ht : 0 < t
      · simpa only [pow_two] using h t ht
      · exact add_nonneg (add_nonneg (mul_nonneg hA (mul_self_nonneg t))
          (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hb) (le_of_not_gt ht))) hC
    have hs := Real.sq_sqrt (mul_nonneg hA hC)
    unfold discrim at hd
    by_contra! he
    have hmul := mul_pos (show 0 < -B - 2*Real.sqrt (A*C) by linarith)
      (show 0 < -B + 2*Real.sqrt (A*C) by linarith [Real.sqrt_nonneg (A*C)])
    nlinarith only [hd, hs, hmul]

/-- The pairwise rational bound forces a lower bound on the product
of the two directed offsets. -/
theorem rectangular_pair_offset_bound (p q c d : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ 1) (hq' : q ≤ 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ t > 0, p/(1+c*t) + q*t/(t+d) ≤ 1) :
    Real.sqrt (p*q) - Real.sqrt ((1-p)*(1-q)) ≤ Real.sqrt (c*d) := by
  have hquad (t : ℝ) (ht : 0 < t) :
      0 ≤ ((1-q)*c)*t^2+(1-p-q+c*d)*t+(1-p)*d := by
    have h₁ : 0 < 1+c*t := by positivity
    have h₂ : 0 < t+d := by positivity
    have hh := mul_nonneg (sub_nonneg.mpr (h t ht)) (mul_nonneg h₁.le h₂.le)
    calc
      0 ≤ (1-(p/(1+c*t)+q*t/(t+d)))*((1+c*t)*(t+d)) := hh
      _ = _ := by
        field_simp [h₁.ne', h₂.ne']
        ring
  have hlin := quadratic_positive_ratio_bound _ _ _
    (mul_nonneg (sub_nonneg.mpr hq') hc) (mul_nonneg (sub_nonneg.mpr hp') hd) hquad
  have he : Real.sqrt (((1-q)*c)*((1-p)*d)) =
      Real.sqrt ((1-p)*(1-q)) * Real.sqrt (c*d) := by
    rw [show ((1-q)*c)*((1-p)*d) = ((1-p)*(1-q))*(c*d) by ring,
      Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq'))]
  rw [he] at hlin
  have hs₁ := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq'))
  have hs₂ := Real.sq_sqrt (mul_nonneg hc hd)
  have hs₃ := Real.sq_sqrt (mul_nonneg hp hq)
  by_contra! hbad
  have hmul := mul_pos
    (show 0 < Real.sqrt (p*q) - (Real.sqrt ((1-p)*(1-q)) + Real.sqrt (c*d)) by linarith)
    (show 0 < Real.sqrt (p*q) + (Real.sqrt ((1-p)*(1-q)) + Real.sqrt (c*d)) by
      linarith [Real.sqrt_nonneg ((1-p)*(1-q)), Real.sqrt_nonneg (c*d)])
  nlinarith only [hlin, hs₁, hs₂, hs₃, hmul]

/-- In the first quadrant the offset inequality bounds the cosine
of the sum of the two dot-product angles. -/
theorem rectangular_pair_angle_bound (A B c d : ℝ)
    (hA : 0 ≤ A) (hA' : A ≤ Real.pi/2) (hB : 0 ≤ B) (hB' : B ≤ Real.pi/2)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ t > 0, Real.cos A^2/(1+c*t) + Real.cos B^2*t/(t+d) ≤ 1) :
    Real.cos (A+B) ≤ Real.sqrt (c*d) := by
  have hs (x : ℝ) : 1 - Real.cos x^2 = Real.sin x^2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  have hp (x : ℝ) : Real.cos x^2 ≤ 1 := by
    linarith [hs x, sq_nonneg (Real.sin x)]
  have hcpos (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ Real.pi/2) : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx'⟩
  have hspos (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ Real.pi/2) : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])
  have hab := rectangular_pair_offset_bound _ _ c d
    (sq_nonneg (Real.cos A)) (sq_nonneg (Real.cos B)) (hp A) (hp B) hc hd h
  rw [hs A, hs B, Real.sqrt_mul (sq_nonneg (Real.cos A)),
    Real.sqrt_mul (sq_nonneg (Real.sin A)),
    Real.sqrt_sq (hcpos A hA hA'), Real.sqrt_sq (hcpos B hB hB'),
    Real.sqrt_sq (hspos A hA hA'), Real.sqrt_sq (hspos B hB hB')] at hab
  simpa only [Real.cos_add] using hab

/-- Three pairwise cosine bounds and the three directed offset
budgets imply the angular constraint. -/
theorem rectangular_angles_of_offsets (A B C ab ac ba bc ca cb : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hab : 0 ≤ ab) (hac : 0 ≤ ac) (hba : 0 ≤ ba)
    (hbc : 0 ≤ bc) (hca : 0 ≤ ca) (hcb : 0 ≤ cb)
    (hbudgetA : ab+ac ≤ 1) (hbudgetB : ba+bc ≤ 1) (hbudgetC : ca+cb ≤ 1)
    (hAB : Real.cos (A+B) ≤ Real.sqrt (ab*ba))
    (hAC : Real.cos (A+C) ≤ Real.sqrt (ac*ca))
    (hBC : Real.cos (B+C) ≤ Real.sqrt (bc*cb)) :
    Real.pi/2 ≤ A+B+C := by
  by_contra! hsmall
  have hcos (D : ℝ) (hlo : -(Real.pi/2) < D) (hhi : D < Real.pi/2) :
      0 < Real.cos D := Real.cos_pos_of_mem_Ioo ⟨hlo,hhi⟩
  have ha := hcos A (by linarith [Real.pi_pos]) (by linarith)
  have hb := hcos B (by linarith [Real.pi_pos]) (by linarith)
  have hc := hcos C (by linarith [Real.pi_pos]) (by linarith)
  have row (X Y Z : ℝ) (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hx : 0 ≤ X)
      (hs : X+Y+Z < Real.pi/2) :
      Real.cos X < Real.cos (X+Y)*Real.cos Y + Real.cos (X+Z)*Real.cos Z := by
    have h₁ := Real.two_mul_cos_mul_cos (X+Y) Y
    have h₂ := Real.two_mul_cos_mul_cos (X+Z) Z
    rw [show X+Y-Y = X by ring] at h₁
    rw [show X+Z-Z = X by ring] at h₂
    have h₃ := Real.cos_add_cos (X+Y+Y) (X+Z+Z)
    rw [show (X+Y+Y+(X+Z+Z))/2 = X+Y+Z by ring,
      show (X+Y+Y-(X+Z+Z))/2 = Y-Z by ring] at h₃
    have hpos := mul_pos (hcos (X+Y+Z) (by linarith [Real.pi_pos]) hs)
      (hcos (Y-Z) (by linarith) (by linarith))
    linarith only [h₁,h₂,h₃,hpos]
  have hrowA := mul_lt_mul_of_pos_right (row A B C hB hC hA hsmall) ha
  have hrowB := mul_lt_mul_of_pos_right (row B A C hA hC hB (by linarith)) hb
  have hrowC := mul_lt_mul_of_pos_right (row C A B hA hB hC (by linarith)) hc
  rw [add_comm B A] at hrowB
  rw [add_comm C A, add_comm C B] at hrowC
  have pair (X Y c d : ℝ) (hx : 0 ≤ Real.cos X) (hy : 0 ≤ Real.cos Y)
      (hc : 0 ≤ c) (hd : 0 ≤ d) (h : Real.cos (X+Y) ≤ Real.sqrt (c*d)) :
      2*Real.cos (X+Y)*Real.cos X*Real.cos Y ≤ c*Real.cos X^2+d*Real.cos Y^2 := by
    have hmul := mul_le_mul_of_nonneg_right h (mul_nonneg hx hy)
    rw [Real.sqrt_mul hc] at hmul
    have hsq := sq_nonneg (Real.sqrt c*Real.cos X - Real.sqrt d*Real.cos Y)
    nlinarith only [hmul, hsq, congrArg (fun z : ℝ => z*Real.cos X^2) (Real.sq_sqrt hc),
      congrArg (fun z : ℝ => z*Real.cos Y^2) (Real.sq_sqrt hd)]
  have hpAB := pair A B ab ba ha.le hb.le hab hba hAB
  have hpAC := pair A C ac ca ha.le hc.le hac hca hAC
  have hpBC := pair B C bc cb hb.le hc.le hbc hcb hBC
  have hboundA := mul_le_mul_of_nonneg_right hbudgetA (sq_nonneg (Real.cos A))
  have hboundB := mul_le_mul_of_nonneg_right hbudgetB (sq_nonneg (Real.cos B))
  have hboundC := mul_le_mul_of_nonneg_right hbudgetC (sq_nonneg (Real.cos C))
  nlinarith only [hrowA,hrowB,hrowC,hpAB,hpAC,hpBC,hboundA,hboundB,hboundC]

/-- The ratio inequalities and the offset budgets imply the two
weighted bounds needed by the selector shapes. -/
theorem apsp_selector_bounds_of_ratios (A B C ab ac ba bc ca cb : ℝ)
    (hA : A ∈ Set.Icc 0 (Real.pi/2)) (hB : B ∈ Set.Icc 0 (Real.pi/2))
    (hC : C ∈ Set.Icc 0 (Real.pi/2))
    (hab : 0 ≤ ab) (hac : 0 ≤ ac) (hba : 0 ≤ ba)
    (hbc : 0 ≤ bc) (hca : 0 ≤ ca) (hcb : 0 ≤ cb)
    (hbudgetA : ab+ac ≤ 1) (hbudgetB : ba+bc ≤ 1) (hbudgetC : ca+cb ≤ 1)
    (hAB : ∀ t > 0, Real.cos A^2/(1+ab*t) + Real.cos B^2*t/(t+ba) ≤ 1)
    (hAC : ∀ t > 0, Real.cos A^2/(1+ac*t) + Real.cos C^2*t/(t+ca) ≤ 1)
    (hBC : ∀ t > 0, Real.cos B^2/(1+bc*t) + Real.cos C^2*t/(t+cb) ≤ 1) :
    11*Real.cos A^2 + (11/10)*Real.cos B^2 + Real.cos C^2 ≤ 121/10 ∧
    10*Real.cos A^2 + Real.cos B^2 + (9/10)*Real.cos C^2 ≤ 11 := by
  apply apsp_selector_angle_bounds A B C hA.1 hB.1 hC.1 hA.2 hB.2 hC.2
  exact rectangular_angles_of_offsets A B C ab ac ba bc ca cb hA.1 hB.1 hC.1
    hab hac hba hbc hca hcb hbudgetA hbudgetB hbudgetC
    (rectangular_pair_angle_bound A B ab ba hA.1 hA.2 hB.1 hB.2 hab hba hAB)
    (rectangular_pair_angle_bound A C ac ca hA.1 hA.2 hC.1 hC.2 hac hca hAC)
    (rectangular_pair_angle_bound B C bc cb hB.1 hB.2 hC.1 hC.2 hbc hcb hBC)

/-- Comparison at positive increments bounds the right derivative at
zero when the functions agree there. -/
theorem deriv_zero_le_of_pos_comparison (f g : ℝ → ℝ) (df dg : ℝ)
    (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0)
    (hzero : f 0 = g 0) (h : ∀ x > 0, f x ≤ g x) : df ≤ dg := by
  have hd := (hg.sub hf).hasDerivWithinAt (s := Set.Ioi 0)
  have hlim := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have he : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff]
    exact ⟨And.left, fun hx => ⟨hx,hx.ne'⟩⟩
  rw [he] at hlim
  apply sub_nonneg.mp
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  rw [slope_fun_def_field]
  simp only [Pi.sub_apply, hzero, sub_self, sub_zero]
  exact div_nonneg (sub_nonneg.mpr (h x hx')) hx'.le

/-- Taking the first-order coefficient of the finite increment comparison
gives the two-variable ratio inequality. -/
theorem rectangular_ratio_of_finite_increment (p q c d r s : ℝ)
    (hc : 0 ≤ c) (hr : 0 < r) (hs : 0 < s)
    (h : ∀ e > 0,
      (1+e*r/(r+d*s))^q * (1+e*s/(s+c*(1+e)*r))^p ≤ 1+e) :
    p*s/(s+c*r) + q*r/(r+d*s) ≤ 1 := by
  let F : ℝ → ℝ := fun e => 1+e*r/(r+d*s)
  let G : ℝ → ℝ := fun e => 1+e*s/(s+c*(1+e)*r)
  have hF : HasDerivAt F (r/(r+d*s)) 0 := by
    simpa [F] using (((hasDerivAt_id (0 : ℝ)).mul_const r).div_const (r+d*s)).const_add 1
  have hden : 0 < s+c*r := by positivity
  have hdG : HasDerivAt (fun e : ℝ => s+c*(1+e)*r) (c*r) 0 := by
    simpa [mul_comm] using (((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul c |>.mul_const r).const_add s
  have hG : HasDerivAt G (s/(s+c*r)) 0 := by
    have he : s*(s+c*r)*((s+c*r)⁻¹*(s+c*r)⁻¹) = s*(s+c*r)⁻¹ := by
      field_simp [hden.ne']
    simpa [G, div_eq_mul_inv, pow_two, he] using
      (((hasDerivAt_id (0 : ℝ)).mul_const s).div hdG (by simpa using hden.ne')).const_add 1
  have hF0 : F 0 = 1 := by simp [F]
  have hG0 : G 0 = 1 := by simp [G]
  have hprod : HasDerivAt (fun e => F e ^ q * G e ^ p)
      (p*s/(s+c*r) + q*r/(r+d*s)) 0 := by
    have hF' : HasDerivAt (fun e => F e ^ q) (r/(r+d*s)*q) 0 := by
      simpa only [hF0, Real.one_rpow, mul_one] using
        hF.rpow_const (p := q) (Or.inl (by rw [hF0]; norm_num))
    have hG' : HasDerivAt (fun e => G e ^ p) (s/(s+c*r)*p) 0 := by
      simpa only [hG0, Real.one_rpow, mul_one] using
        hG.rpow_const (p := p) (Or.inl (by rw [hG0]; norm_num))
    have hpq := hF'.mul hG'
    simp only [hF0, hG0, Real.one_rpow, mul_one, one_mul] at hpq
    rw [show r/(r+d*s)*q+s/(s+c*r)*p = p*s/(s+c*r)+q*r/(r+d*s) by ring] at hpq
    exact hpq
  exact deriv_zero_le_of_pos_comparison _ _ _ _ hprod
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add 1)
    (by simp [hF0,hG0]) h

/-- Homogeneity combines the two directed coordinate growth estimates
into the pairwise ratio inequality. -/
theorem rectangular_ratio_of_coordinate_growth (g : ℝ → ℝ → ℝ) (p q c d : ℝ)
    (hc : 0 ≤ c)
    (hpos : ∀ r s, 0 < r → 0 < s → 0 < g r s)
    (hhom : ∀ k r s, 0 < k → 0 < r → 0 < s → g (k*r) (k*s) = k*g r s)
    (hfirst : ∀ r s h, 0 < r → 0 < s → 0 < h →
      g r s * (1+h*r/(r+d*s))^q ≤ g ((1+h)*r) s)
    (hsecond : ∀ r s h, 0 < r → 0 < s → 0 < h →
      g r s * (1+h*s/(s+c*r))^p ≤ g r ((1+h)*s)) :
    ∀ t > 0, p/(1+c*t) + q*t/(t+d) ≤ 1 := by
  intro t ht
  suffices h : ∀ e > 0, (1+e*t/(t+d*1))^q * (1+e*1/(1+c*(1+e)*t))^p ≤ 1+e by
    simpa using rectangular_ratio_of_finite_increment p q c d t 1 hc ht one_pos h
  intro e he
  have hscale : 0 < 1+e := by positivity
  have ht' : 0 < (1+e)*t := mul_pos hscale ht
  have hx := hfirst t 1 e ht one_pos he
  have hy := hsecond ((1+e)*t) 1 e ht' one_pos he
  have hbase : 0 ≤ (1+e*1/(1+c*(1+e)*t))^p := by
    apply Real.rpow_nonneg
    positivity
  have hz := mul_le_mul_of_nonneg_right hx hbase
  have hfinal := hz.trans (by simpa only [mul_assoc] using hy)
  rw [hhom (1+e) t 1 hscale ht one_pos] at hfinal
  apply le_of_mul_le_mul_left _ (hpos t 1 ht one_pos)
  simpa only [mul_assoc, mul_comm (1+e) (g t 1)] using hfinal

/-- An affine upper envelope and a lower increment slope yield the
multiplicative increase for a powered convolution profile. -/
theorem rectangular_power_growth_of_affine (F : ℝ → ℝ) (L c p x y : ℝ)
    (hF : 0 ≤ F x) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hx : 0 < x) (hy : 0 ≤ y)
    (hupper : F x ≤ L*(x+c)) (hincr : F x+L*y ≤ F (x+y)) :
    (F x)^p * (1+y/(x+c))^p ≤ (F (x+y))^p := by
  have hden : 0 < x+c := by positivity
  have hb : 0 ≤ 1+y/(x+c) := by positivity
  rw [← Real.mul_rpow hF hb]
  apply Real.rpow_le_rpow (mul_nonneg hF hb) _ hp
  calc
    _ = F x + (F x/(x+c))*y := by ring
    _ ≤ F x + L*y := by
      gcongr
      exact (div_le_iff₀ hden).2 hupper
    _ ≤ _ := hincr

/-- After shifting the profile argument by one half, the coupled
tripling inequalities compare values at (x) and (3x). They force
the limiting slopes to agree and bound the sum of the two profiles. -/
theorem rectangular_common_slope_tripling (F G : ℝ → ℝ) (LF LG : ℝ)
    (hf : Filter.Tendsto (fun x => F x / x) Filter.atTop (nhds LF))
    (hg : Filter.Tendsto (fun x => G x / x) Filter.atTop (nhds LG))
    (hF : ∀ x > (1/2 : ℝ), 2*F x+G x ≤ F (3*x))
    (hG : ∀ x > (1/2 : ℝ), F x+2*G x ≤ G (3*x)) :
    LF = LG ∧ ∀ x > (1/2 : ℝ), F x+G x ≤ 2*LF*x := by
  have hscale : Filter.Tendsto (fun x : ℝ => 3*x) Filter.atTop Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 3)).2 Filter.tendsto_id
  have hcompare (f g : ℝ → ℝ) (l m : ℝ)
      (hf : Filter.Tendsto (fun x => f x / x) Filter.atTop (nhds l))
      (hg : Filter.Tendsto (fun x => g x / x) Filter.atTop (nhds m))
      (h : ∀ x > (1/2 : ℝ), 2*f x+g x ≤ f (3*x)) : m ≤ l := by
    have hlim : (2*l+m)/3 ≤ l := by
      apply le_of_tendsto_of_tendsto (((hf.const_mul 2).add hg).div_const 3) (hf.comp hscale)
      filter_upwards [Filter.eventually_gt_atTop (1/2 : ℝ)] with x hx
      have hx' : 0 < x := by linarith
      change (2*(f x/x)+g x/x)/3 ≤ f (3*x)/(3*x)
      calc
        _ = (2*f x+g x)/(3*x) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (h x hx) (by positivity)
    linarith
  have he : LF = LG := le_antisymm
    (hcompare G F LG LF hg hf (fun x hx => by simpa only [add_comm] using hG x hx))
    (hcompare F G LF LG hf hg hF)
  refine ⟨he, fun x hx => ?_⟩
  have hx' : 0 < x := by linarith
  let X (n : ℕ) : ℝ := 3^n*x
  have hX : Filter.Tendsto X Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).atTop_mul_const hx'
  have hXlarge (n : ℕ) : (1/2 : ℝ) < X n := by
    have hpow : (1 : ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
    exact hx.trans_le (by simpa [X] using mul_le_mul_of_nonneg_right hpow hx'.le)
  have hXstep (n : ℕ) : X (n+1) = 3*X n := by simp [X,pow_succ]; ring
  have hstep (n : ℕ) : F (X n)/X n+G (X n)/X n ≤ F (X (n+1))/X (n+1)+G (X (n+1))/X (n+1) := by
    have h := add_le_add (hF (X n) (hXlarge n)) (hG (X n) (hXlarge n))
    have hn : 0 < X n := by linarith [hXlarge n]
    rw [hXstep]
    calc
      _ = (3*(F (X n)+G (X n)))/(3*X n) := by ring
      _ ≤ (F (3*X n)+G (3*X n))/(3*X n) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      _ = _ := by ring
  have hmono : Monotone (fun n => F (X n)/X n+G (X n)/X n) := monotone_nat_of_le_succ hstep
  have hlim : F x/x+G x/x ≤ LF+LG := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds ((hf.comp hX).add (hg.comp hX))
    intro n
    simpa [X] using hmono (Nat.zero_le n)
  have hsum : (F x+G x)/x ≤ LF+LG := by rwa [add_div]
  have hb := (div_le_iff₀ hx').mp hsum
  rw [← he] at hb
  linarith

/-- A common positive slope and the combined envelope produce two
individual affine envelopes whose offsets sum to at most one. -/
theorem rectangular_offsets_of_common_slope (F G : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hF : ∀ x > 0, L*x ≤ F x) (hG : ∀ x > 0, L*x ≤ G x)
    (hFi : ∀ x y, 0 < x → x ≤ y → F x+L*(y-x) ≤ F y)
    (hGi : ∀ x y, 0 < x → x ≤ y → G x+L*(y-x) ≤ G y)
    (hsum : ∀ x > 0, F x+G x ≤ L*(2*x+1)) :
    ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ c+d ≤ 1 ∧
      (∀ x > 0, F x ≤ L*(x+c)) ∧ (∀ x > 0, G x ≤ L*(x+d)) := by
  let U (x : ℝ) := F x/L-x
  let V (x : ℝ) := G x/L-x
  have hU (x : ℝ) (hx : 0 < x) : 0 ≤ U x := by
    exact sub_nonneg.mpr ((le_div_iff₀ hL).2 (by simpa [mul_comm] using hF x hx))
  have hV (x : ℝ) (hx : 0 < x) : 0 ≤ V x := by
    exact sub_nonneg.mpr ((le_div_iff₀ hL).2 (by simpa [mul_comm] using hG x hx))
  have hUV (x : ℝ) (hx : 0 < x) : U x+V x ≤ 1 := by
    have h := (div_le_iff₀ hL).2 (show F x+G x ≤ (2*x+1)*L by
      simpa [mul_comm] using hsum x hx)
    dsimp [U,V]
    rw [add_div] at h
    linarith
  have hUi (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : U x ≤ U y := by
    have h := div_le_div_of_nonneg_right (hFi x y hx hxy) hL.le
    rw [add_div, mul_comm L, mul_div_cancel_right₀ _ hL.ne'] at h
    dsimp [U]
    linarith
  have hVi (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : V x ≤ V y := by
    have h := div_le_div_of_nonneg_right (hGi x y hx hxy) hL.le
    rw [add_div, mul_comm L, mul_div_cancel_right₀ _ hL.ne'] at h
    dsimp [V]
    linarith
  let S := U '' Set.Ioi 0
  let T := V '' Set.Ioi 0
  have hSne : S.Nonempty := ⟨U 1, ⟨1,by simp,rfl⟩⟩
  have hTne : T.Nonempty := ⟨V 1, ⟨1,by simp,rfl⟩⟩
  have hST (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : U x+V y ≤ 1 :=
    (add_le_add (hUi x (max x y) hx (le_max_left _ _))
      (hVi y (max x y) hy (le_max_right _ _))).trans (hUV _ (hx.trans_le (le_max_left _ _)))
  have hSb : BddAbove S := ⟨1, by
    rintro _ ⟨x,hx,rfl⟩
    linarith [hUV x hx,hV x hx]⟩
  have hTb : BddAbove T := ⟨1, by
    rintro _ ⟨x,hx,rfl⟩
    linarith [hUV x hx,hU x hx]⟩
  have hsup : sSup S + sSup T ≤ 1 := by
    have h := csSup_le hSne (show ∀ z ∈ S, z ≤ 1-sSup T by
      rintro _ ⟨x,hx,rfl⟩
      have hh := csSup_le hTne (show ∀ z ∈ T, z ≤ 1-U x by
        rintro _ ⟨y,hy,rfl⟩
        linarith [hST x y hx hy])
      linarith)
    linarith
  refine ⟨sSup S,sSup T,(hU 1 zero_lt_one).trans (le_csSup hSb ⟨1,by simp,rfl⟩),
    (hV 1 zero_lt_one).trans (le_csSup hTb ⟨1,by simp,rfl⟩),hsup,?_,?_⟩
  · intro x hx
    have h := le_csSup hSb (show U x ∈ S from ⟨x,hx,rfl⟩)
    rw [mul_comm L]
    apply (div_le_iff₀ hL).1
    dsimp [U] at h
    linarith
  · intro x hx
    have h := le_csSup hTb (show V x ∈ T from ⟨x,hx,rfl⟩)
    rw [mul_comm L]
    apply (div_le_iff₀ hL).1
    dsimp [V] at h
    linarith

/-- A nonnegative, increasing, concave convolution profile
has a limiting slope, which is a lower bound on every forward secant. -/
theorem rectangular_concave_profile_slope (F : ℝ → ℝ)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) F) (hmono : MonotoneOn F (Set.Ioi 0))
    (hpos : ∀ x > 0, 0 ≤ F x) :
    ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto (fun x => F x/x) Filter.atTop (nhds L) ∧
      (∀ x y, 0 < x → x ≤ y → F x+L*(y-x) ≤ F y) ∧
      ∀ x > 0, L*x ≤ F x := by
  let D (x : ℝ) := slope F 1 (max 2 x)
  have hD : Antitone D := by
    intro x y hxy
    apply hconc.antitoneOn_slope_gt (by simp : (1 : ℝ) ∈ Set.Ioi 0)
    · have hx := le_max_left (2 : ℝ) x
      exact ⟨show 0 < max 2 x by linarith, show 1 < max 2 x by linarith⟩
    · have hy := le_max_left (2 : ℝ) y
      exact ⟨show 0 < max 2 y by linarith, show 1 < max 2 y by linarith⟩
    · exact max_le_max_left _ hxy
  have hDb : BddBelow (Set.range D) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x,rfl⟩
    have hh := le_max_left (2 : ℝ) x
    dsimp [D]
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono (by simp) (by change 0 < max 2 x; linarith)
      (by linarith))) (by linarith)
  let L := ⨅ x, D x
  have hlimD : Filter.Tendsto D Filter.atTop (nhds L) := tendsto_atTop_ciInf hD hDb
  have hinv (c : ℝ) : Filter.Tendsto (fun x : ℝ => c/x) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop (nhds 0)).const_mul c
  have hopen (c : ℝ) : Filter.Tendsto (fun x : ℝ => 1-c/x) Filter.atTop (nhds 1) := by
    simpa using (hinv c).const_sub 1
  have hlim : Filter.Tendsto (fun x => F x/x) Filter.atTop (nhds L) := by
    have hh := (hlimD.mul (hopen 1)).add (hinv (F 1))
    simp only [mul_one, add_zero] at hh
    apply hh.congr'
    filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with x hx
    have hx₀ : x ≠ 0 := by linarith
    have hx₁ : x-1 ≠ 0 := by linarith
    dsimp [D]
    rw [max_eq_right hx.le, slope_def_field]
    field_simp [hx₀, hx₁]
    ring
  have hL : 0 ≤ L := by
    apply ge_of_tendsto hlim
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (hpos x hx) hx.le
  have hsec (y : ℝ) : Filter.Tendsto (fun z => (F z-F y)/(z-y)) Filter.atTop (nhds L) := by
    have hh := (hlim.sub (hinv (F y))).div (hopen y) (by norm_num : (1 : ℝ) ≠ 0)
    simp only [sub_zero, div_one] at hh
    apply hh.congr'
    filter_upwards [Filter.eventually_gt_atTop (max 0 y)] with z hz
    have hz₀ : z ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hz).ne'
    have hzy : z-y ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right 0 y) hz]
    change (F z/z-F y/z)/(1-y/z) = (F z-F y)/(z-y)
    field_simp [hz₀,hzy]
  have hinc (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : F x+L*(y-x) ≤ F y := by
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    have h : L ≤ (F y-F x)/(y-x) := by
      apply le_of_tendsto (hsec y)
      filter_upwards [Filter.eventually_gt_atTop y] with z hz
      exact hconc.slope_anti_adjacent hx (hx.trans (hlt.trans hz)) hlt hz
    have hh := (le_div_iff₀ (sub_pos.mpr hlt)).mp h
    linarith
  refine ⟨L,hL,hlim,hinc,?_⟩
  intro x hx
  by_contra! hbad
  have hL' : 0 < L := by
    by_contra! hn
    have he : L = 0 := le_antisymm hn hL
    simp [he,not_lt_of_ge (hpos x hx)] at hbad
  let z := (L*x-F x)/(2*L)
  have hz : 0 < z := div_pos (sub_pos.mpr hbad) (by positivity)
  have hF : 0 ≤ F x := hpos x hx
  have hzx : z ≤ x := (div_le_iff₀ (by positivity : 0 < 2*L)).2 (by nlinarith)
  have he : 2*L*z = L*x-F x := by
    dsimp [z]
    rw [mul_div_cancel₀ _ (by positivity : 2*L ≠ 0)]
  have hi := hinc z x hz hzx
  nlinarith only [hi,hpos z hz,he,hbad]

/-- Concavity and coupled tripling give the common increment slope
and both affine offset bounds for the unshifted profiles. -/
theorem rectangular_concave_profiles_affine (F G : ℝ → ℝ)
    (hFc : ConcaveOn ℝ (Set.Ioi 0) F) (hGc : ConcaveOn ℝ (Set.Ioi 0) G)
    (hFm : MonotoneOn F (Set.Ioi 0)) (hGm : MonotoneOn G (Set.Ioi 0))
    (hFl : ∀ x > 0, 0 < F x) (hGl : ∀ x > 0, 0 < G x)
    (hF : ∀ x > 0, 2*F x+G x ≤ F (3*x+1))
    (hG : ∀ x > 0, F x+2*G x ≤ G (3*x+1)) :
    ∃ L c d : ℝ, 0 < L ∧ 0 ≤ c ∧ 0 ≤ d ∧ c+d ≤ 1 ∧
      (∀ x > 0, F x ≤ L*(x+c)) ∧ (∀ x > 0, G x ≤ L*(x+d)) ∧
      (∀ x y, 0 < x → x ≤ y → F x+L*(y-x) ≤ F y) ∧
      (∀ x y, 0 < x → x ≤ y → G x+L*(y-x) ≤ G y) := by
  obtain ⟨LF,_,hlimF,hincF,hlowerF⟩ := rectangular_concave_profile_slope F hFc hFm (fun x hx => (hFl x hx).le)
  obtain ⟨LG,_,hlimG,hincG,hlowerG⟩ := rectangular_concave_profile_slope G hGc hGm (fun x hx => (hGl x hx).le)
  have hshift : Filter.Tendsto (fun x : ℝ => x-1/2) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro y
    filter_upwards [Filter.eventually_ge_atTop (y+1/2)] with x hx
    linarith
  have hfactor : Filter.Tendsto (fun x : ℝ => 1-(1/2)/x) Filter.atTop (nhds 1) := by
    simpa only [div_eq_mul_inv, one_mul, mul_zero, sub_zero] using
      ((tendsto_inv_atTop_zero : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop
        (nhds 0)).const_mul (2⁻¹)).const_sub 1
  have htranslate (H : ℝ → ℝ) (L : ℝ)
      (h : Filter.Tendsto (fun x => H x/x) Filter.atTop (nhds L)) :
      Filter.Tendsto (fun x => H (x-1/2)/x) Filter.atTop (nhds L) := by
    have hh := (h.comp hshift).mul hfactor
    rw [mul_one] at hh
    apply hh.congr'
    filter_upwards [Filter.eventually_gt_atTop (1/2 : ℝ)] with x hx
    change H (x-1/2)/(x-1/2)*(1-(1/2)/x) = H (x-1/2)/x
    rw [show 1-(1/2)/x = (x-1/2)/x by rw [sub_div, div_self (by linarith)]]
    rw [← mul_div_assoc, div_mul_cancel₀ _ (by linarith : x-1/2 ≠ 0)]
  have harg (x : ℝ) : 3*(x-1/2)+1 = 3*x-1/2 := by ring
  obtain ⟨he,hbound⟩ := rectangular_common_slope_tripling
    (fun x => F (x-1/2)) (fun x => G (x-1/2)) LF LG (htranslate F LF hlimF)
    (htranslate G LG hlimG)
    (fun x hx => by simpa only [harg] using hF (x-1/2) (sub_pos.mpr hx))
    (fun x hx => by simpa only [harg] using hG (x-1/2) (sub_pos.mpr hx))
  subst LG
  have hsum (x : ℝ) (hx : 0 < x) : F x+G x ≤ LF*(2*x+1) := by
    have h := hbound (x+1/2) (by linarith)
    rw [add_sub_cancel_right] at h
    linarith
  have hLF' : 0 < LF := by
    linarith [hsum 1 one_pos,hFl 1 one_pos,hGl 1 one_pos]
  obtain ⟨c,d,hc,hd,hcd,hupF,hupG⟩ := rectangular_offsets_of_common_slope F G LF
    hLF' hlowerF hlowerG hincF hincG hsum
  exact ⟨LF,c,d,hLF',hc,hd,hcd,hupF,hupG,hincF,hincG⟩

/-- Powered one-variable profiles for opposite orientations provide
the two coordinate growth bounds of a homogeneous convolution. -/
theorem rectangular_ratio_of_affine_profiles
    (g : ℝ → ℝ → ℝ) (F G : ℝ → ℝ) (p q c d LF LG : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hposF : ∀ x > 0, 0 < F x) (hposG : ∀ x > 0, 0 < G x)
    (hupF : ∀ x > 0, F x ≤ LF*(x+c)) (hupG : ∀ x > 0, G x ≤ LG*(x+d))
    (hincF : ∀ x y, 0 < x → x ≤ y → F x+LF*(y-x) ≤ F y)
    (hincG : ∀ x y, 0 < x → x ≤ y → G x+LG*(y-x) ≤ G y)
    (hrepF : ∀ r s, 0 < r → 0 < s → g r s = r*(F (s/r))^p)
    (hrepG : ∀ r s, 0 < r → 0 < s → g r s = s*(G (r/s))^q) :
    ∀ t > 0, p/(1+c*t) + q*t/(t+d) ≤ 1 := by
  have growth (H : ℝ → ℝ) (e c L a b h : ℝ)
      (he : 0 ≤ e) (hc : 0 ≤ c) (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
      (hpos : ∀ x > 0, 0 < H x) (hup : ∀ x > 0, H x ≤ L*(x+c))
      (hinc : ∀ x y, 0 < x → x ≤ y → H x+L*(y-x) ≤ H y) :
      (a*(H (b/a))^e) * (1+h*b/(b+c*a))^e ≤ a*(H ((1+h)*b/a))^e := by
    have hx : 0 < b/a := div_pos hb ha
    have hy : 0 ≤ h*b/a := by positivity
    have hi := hinc (b/a) (b/a+h*b/a) hx (by linarith)
    rw [add_sub_cancel_left] at hi
    have hin := rectangular_power_growth_of_affine H L c e (b/a) (h*b/a)
      (hpos _ hx).le hc he hx hy (hup _ hx) hi
    have he₁ : b/a+h*b/a = (1+h)*b/a := by ring
    have hden : 0 < b+c*a := by positivity
    have hxden : 0 < b/a+c := by positivity
    have he₂ : (h*b/a)/(b/a+c) = h*b/(b+c*a) := by
      field_simp [ha.ne',hden.ne',hxden.ne']
    rw [he₁,he₂] at hin
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hin ha.le
  apply rectangular_ratio_of_coordinate_growth g p q c d hc
  · intro r s hr hs
    rw [hrepF r s hr hs]
    exact mul_pos hr (Real.rpow_pos_of_pos (hposF _ (div_pos hs hr)) _)
  · intro k r s hk hr hs
    rw [hrepF _ _ (mul_pos hk hr) (mul_pos hk hs), hrepF r s hr hs,
      mul_div_mul_left _ _ hk.ne', mul_assoc]
  · intro r s h hr hs hh
    rw [hrepG r s hr hs, hrepG _ _ (by positivity) hs]
    exact growth G q d LG s r h hq hd hs hr hh hposG hupG hincG
  · intro r s h hr hs hh
    rw [hrepF r s hr hs, hrepF _ _ hr (by positivity)]
    exact growth F p c LF r s h hp hc hr hs hh hposF hupF hincF

/-- The weighted selector bounds stated directly in terms of the
three dot-product parameters. -/
theorem apsp_selector_parameter_bounds (p q r ab ac ba bc ca cb : ℝ)
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (hab : 0 ≤ ab) (hac : 0 ≤ ac) (hba : 0 ≤ ba)
    (hbc : 0 ≤ bc) (hca : 0 ≤ ca) (hcb : 0 ≤ cb)
    (hbudgetA : ab+ac ≤ 1) (hbudgetB : ba+bc ≤ 1) (hbudgetC : ca+cb ≤ 1)
    (hAB : ∀ t > 0, p/(1+ab*t) + q*t/(t+ba) ≤ 1)
    (hAC : ∀ t > 0, p/(1+ac*t) + r*t/(t+ca) ≤ 1)
    (hBC : ∀ t > 0, q/(1+bc*t) + r*t/(t+cb) ≤ 1) :
    11*p+(11/10)*q+r ≤ 121/10 ∧ 10*p+q+(9/10)*r ≤ 11 := by
  let angle (x : ℝ) := Real.arccos (Real.sqrt x)
  have hrange (x : ℝ) : angle x ∈ Set.Icc 0 (Real.pi/2) :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 (Real.sqrt_nonneg _)⟩
  have hcos (x : ℝ) (hx : x ∈ Set.Icc 0 1) : Real.cos (angle x)^2 = x := by
    have hu : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt hx.2
    rw [show angle x = Real.arccos (Real.sqrt x) by rfl,
      Real.cos_arccos ((by norm_num : (-1 : ℝ) ≤ 0).trans (Real.sqrt_nonneg _)) hu,
      Real.sq_sqrt hx.1]
  have h := apsp_selector_bounds_of_ratios (angle p) (angle q) (angle r) ab ac ba bc ca cb
    (hrange _) (hrange _) (hrange _) hab hac hba hbc hca hcb hbudgetA hbudgetB hbudgetC
  simp only [hcos p hp, hcos q hq, hcos r hr] at h
  exact h hAB hAC hBC

/-- Monotonicity and midpoint concavity on positive lengths imply
concavity for arbitrary real mixture weights. -/
theorem rectangular_concave_of_midpoint (F : ℝ → ℝ)
    (hmono : MonotoneOn F (Set.Ioi 0))
    (hmid : ∀ x y, 0 < x → 0 < y → (F x+F y)/2 ≤ F ((x+y)/2)) :
    ConcaveOn ℝ (Set.Ioi 0) F := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  change a*F x+b*F y ≤ F (a*x+b*y)
  let X (t : ℝ) := (1-t)*x+t*y
  let D (t : ℝ) := (1-t)*F x+t*F y-F (X t)
  have hXlo (t : ℝ) (ht : t ∈ Set.Icc 0 1) : min x y ≤ X t := by
    dsimp [X]
    calc
      min x y = (1-t)*min x y+t*min x y := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.1)
  have hX (t : ℝ) (ht : t ∈ Set.Icc 0 1) : 0 < X t :=
    (lt_min hx hy).trans_le (hXlo t ht)
  have hDmid (u v : ℝ) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
      D ((u+v)/2) ≤ (D u+D v)/2 := by
    have h := hmid (X u) (X v) (hX u hu) (hX v hv)
    have he : X ((u+v)/2) = (X u+X v)/2 := by dsimp [X]; ring
    dsimp only [D]
    rw [he]
    linarith only [h]
  have hzero : D 0 = 0 := by simp [D,X]
  have hone : D 1 = 0 := by simp [D,X]
  let S := D '' Set.Icc 0 1
  have hne : S.Nonempty := ⟨D 0,⟨0,by simp,rfl⟩⟩
  have hbd : BddAbove S := by
    refine ⟨max (F x) (F y)-F (min x y), ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have hF := hmono (lt_min hx hy) (hX t ht) (hXlo t ht)
    have hchord : (1-t)*F x+t*F y ≤ max (F x) (F y) := by
      calc
        _ ≤ (1-t)*max (F x) (F y)+t*max (F x) (F y) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
        _ = _ := by ring
    exact sub_le_sub hchord hF
  have hsup : sSup S ≤ sSup S/2 := by
    apply csSup_le hne
    rintro _ ⟨t,ht,rfl⟩
    rcases le_or_gt t (1/2 : ℝ) with h | h
    · have hv : 2*t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [ht.1],by linarith⟩
      have hhalf := hDmid 0 (2*t) (by simp) hv
      rw [show (0+2*t)/2 = t by ring,hzero,zero_add] at hhalf
      exact hhalf.trans (div_le_div_of_nonneg_right (le_csSup hbd ⟨_,hv,rfl⟩) (by norm_num))
    · have hv : 2*t-1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith,by linarith [ht.2]⟩
      have hhalf := hDmid 1 (2*t-1) (by simp) hv
      rw [show (1+(2*t-1))/2 = t by ring,hone,zero_add] at hhalf
      exact hhalf.trans (div_le_div_of_nonneg_right (le_csSup hbd ⟨_,hv,rfl⟩) (by norm_num))
  have hDb : D b ≤ sSup S := le_csSup hbd ⟨b,⟨hb,by linarith⟩,rfl⟩
  have hDb' : D b ≤ 0 := by linarith
  have hea : 1-b = a := by linarith
  simpa only [D,X,hea,sub_nonpos] using hDb'

/-- For a continuous increasing profile, midpoint inequalities at
positive rational lengths suffice for real concavity. -/
theorem rectangular_concave_of_rat_midpoint (F : ℝ → ℝ)
    (hcont : ContinuousOn F (Set.Ioi 0)) (hmono : MonotoneOn F (Set.Ioi 0))
    (hmid : ∀ u v : ℚ, 0 < u → 0 < v →
      (F (u : ℝ)+F (v : ℝ))/2 ≤ F (((u : ℝ)+(v : ℝ))/2)) :
    ConcaveOn ℝ (Set.Ioi 0) F := by
  apply rectangular_concave_of_midpoint F hmono
  intro x y hx hy
  obtain ⟨u,_,hu,huLim⟩ := Real.exists_seq_rat_strictAnti_tendsto x
  obtain ⟨v,_,hv,hvLim⟩ := Real.exists_seq_rat_strictAnti_tendsto y
  have huPos (n : ℕ) : 0 < (u n : ℝ) := hx.trans (hu n)
  have hvPos (n : ℕ) : 0 < (v n : ℝ) := hy.trans (hv n)
  have compF (z : ℝ) (hz : 0 < z) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
      (hlim : Filter.Tendsto w Filter.atTop (nhds z)) :
      Filter.Tendsto (fun n => F (w n)) Filter.atTop (nhds (F z)) :=
    (hcont z hz).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hlim, Filter.Eventually.of_forall hw⟩)
  apply le_of_tendsto_of_tendsto'
    (((compF x hx _ huPos huLim).add (compF y hy _ hvPos hvLim)).div_const 2)
    (compF ((x+y)/2) (by positivity) (fun n => ((u n : ℝ)+(v n : ℝ))/2)
      (fun n => by have := huPos n; have := hvPos n; positivity)
      ((huLim.add hvLim).div_const 2))
  intro n
  exact hmid _ _ (by exact_mod_cast huPos n) (by exact_mod_cast hvPos n)

/-- The change of coordinates in the two-sector convolution splitting
combines the two inputs and removes the highest coefficient of the second. -/
noncomputable def convolutionSplitPlus {R : Type*} [CommRing R] (a b : Polynomial R) : Polynomial R :=
  a+b*Polynomial.X

noncomputable def convolutionSplitMinus {R : Type*} [CommRing R] (e : ℕ) (b : Polynomial R) : Polynomial R :=
  b-Polynomial.C (b.coeff e)*Polynomial.X^e

theorem convolutionSplit_top {R : Type*} [CommRing R] (e : ℕ)
    (a b : Polynomial R) (ha : a.natDegree ≤ e) :
    (convolutionSplitPlus a b).coeff (e+1) = b.coeff e := by
  rw [convolutionSplitPlus, Polynomial.coeff_add, Polynomial.coeff_mul_X,
    Polynomial.coeff_eq_zero_of_natDegree_lt (ha.trans_lt (Nat.lt_succ_self e)), zero_add]

theorem convolutionSplit_degree {R : Type*} [CommRing R] (e : ℕ)
    (a b : Polynomial R) (ha : a.natDegree ≤ e) (hb : b.natDegree ≤ e) :
    (convolutionSplitPlus a b).natDegree ≤ e+1 ∧
      (convolutionSplitMinus e b).natDegree ≤ e-1 := by
  constructor
  · apply Polynomial.natDegree_add_le_of_degree_le
    · exact ha.trans (Nat.le_succ e)
    · exact (Polynomial.natDegree_mul_le).trans
        (Nat.add_le_add hb Polynomial.natDegree_X_le)
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [convolutionSplitMinus, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
    by_cases he : n = e
    · simp [he]
    · have hn' : e < n := by omega
      simp [he, Polynomial.coeff_eq_zero_of_natDegree_lt (hb.trans_lt hn')]

/-- The original polynomial pair is recovered from the split coordinates. -/
theorem convolutionSplit_reconstruct {R : Type*} [CommRing R] (e : ℕ)
    (a b : Polynomial R) (ha : a.natDegree ≤ e) :
    let p := convolutionSplitPlus a b
    let h := convolutionSplitMinus e b
    let b' := h+Polynomial.C (p.coeff (e+1))*Polynomial.X^e
    b' = b ∧ p-b'*Polynomial.X = a := by
  dsimp only
  rw [convolutionSplit_top e a b ha]
  constructor <;> simp only [convolutionSplitPlus, convolutionSplitMinus] <;> ring

/-- In the split coordinates, multiplication by the shared input is
diagonal except for an upper-to-lower correction. This is the coefficient
identity underlying the two-sector degeneration. -/
theorem convolutionSplit_mul {R : Type*} [CommRing R] (d e : ℕ)
    (f a b : Polynomial R) (hf : f.natDegree ≤ d) (hb : b.natDegree ≤ e) :
    convolutionSplitPlus (f*a) (f*b) = f*convolutionSplitPlus a b ∧
      convolutionSplitMinus (d+e) (f*b) = f*convolutionSplitMinus e b +
        Polynomial.C (b.coeff e)*Polynomial.X^e * convolutionSplitMinus d f := by
  constructor
  · unfold convolutionSplitPlus
    ring
  · unfold convolutionSplitMinus
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hf hb, Polynomial.C_mul, pow_add]
    ring

/-- Every pair with the split degree limits comes from a pair of the
original degree. The zero polynomials are included in both coordinates. -/
theorem convolutionSplit_surjective {R : Type*} [CommRing R] (e : ℕ) (he : 0 < e)
    (p h : Polynomial R) (hp : p.natDegree ≤ e+1) (hh : h.natDegree ≤ e-1) :
    ∃ a b : Polynomial R, a.natDegree ≤ e ∧ b.natDegree ≤ e ∧
      convolutionSplitPlus a b = p ∧ convolutionSplitMinus e b = h := by
  let b := h+Polynomial.C (p.coeff (e+1))*Polynomial.X^e
  let a := p-b*Polynomial.X
  have hb : b.natDegree ≤ e := Polynomial.natDegree_add_le_of_degree_le
    (hh.trans (Nat.sub_le _ _)) (Polynomial.natDegree_C_mul_X_pow_le _ _)
  have hc : b.coeff e = p.coeff (e+1) := by
    have hzero := Polynomial.coeff_eq_zero_of_natDegree_lt
      (hh.trans_lt (by omega : e-1 < e))
    simp [b,hzero]
  refine ⟨a,b,?_,hb,?_,?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have hbX : (b*Polynomial.X).natDegree ≤ e+1 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add hb Polynomial.natDegree_X_le)
    by_cases hen : n = e+1
    · rw [hen]
      simp [a, Polynomial.coeff_mul_X, hc]
    · have hlt : e+1 < n := by omega
      simp [a, Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hlt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hbX.trans_lt hlt)]
  · simp [convolutionSplitPlus,a]
  · simp [convolutionSplitMinus,hc,b]

/-- Rescaling the lower input and output leaves the off-diagonal term
with a factor of the degeneration parameter. The formula at parameter
zero is the pair of independent products with the shared first input. -/
theorem convolutionSplit_scaled {R : Type*} [Field R] (d e : ℕ) (he : 0 < e)
    (f p h : Polynomial R) (hf : f.natDegree ≤ d)
    (hp : p.natDegree ≤ e+1) (hh : h.natDegree ≤ e-1)
    (u : R) (hu : u ≠ 0) :
    let b := Polynomial.C u⁻¹*h + Polynomial.C (p.coeff (e+1))*Polynomial.X^e
    let a := p-b*Polynomial.X
    a.natDegree ≤ e ∧ b.natDegree ≤ e ∧
      convolutionSplitPlus (f*a) (f*b) = f*p ∧
      Polynomial.C u*convolutionSplitMinus (d+e) (f*b) = f*h +
        Polynomial.C u*Polynomial.C (p.coeff (e+1))*Polynomial.X^e*convolutionSplitMinus d f := by
  let h' := Polynomial.C u⁻¹*h
  have hh' : h'.natDegree ≤ e-1 := (Polynomial.natDegree_C_mul_le _ _).trans hh
  obtain ⟨a,b,ha,hb,hp',hs'⟩ := convolutionSplit_surjective e he p h' hp hh'
  obtain ⟨heB,heA⟩ := convolutionSplit_reconstruct e a b ha
  rw [hp',hs'] at heB heA
  dsimp only at heB heA ⊢
  rw [heB] at heA
  rw [show Polynomial.C u⁻¹*h + Polynomial.C (p.coeff (e+1))*Polynomial.X^e = b from heB, heA]
  refine ⟨ha,hb,?_,?_⟩
  · rw [(convolutionSplit_mul d e f a b hf hb).1,hp']
  · rw [(convolutionSplit_mul d e f a b hf hb).2,hs',
      ← convolutionSplit_top e a b ha,hp']
    have hc : Polynomial.C u * Polynomial.C u⁻¹ = (1 : Polynomial R) := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hu, Polynomial.C_1]
    calc
      _ = f*(Polynomial.C u * Polynomial.C u⁻¹)*h +
          Polynomial.C u*Polynomial.C (p.coeff (e+1))*Polynomial.X^e*convolutionSplitMinus d f := by
        dsimp [h']
        ring
      _ = _ := by rw [hc,mul_one]

/-- Sector labels for the second input and the output of the three-sector
splitting. Here (r,s) are the largest local indices, so the short
convolutions have input lengths (r+1,s+1). -/
def convolutionInputSector (r s y : ℕ) : Fin 3 :=
  if y < s+1 then 0 else if y < 2*s+r+2 then 1 else 2

def convolutionOutputSector (r s z : ℕ) : Fin 3 :=
  if z < s+r+1 then 0 else if z < 2*s+r+2 then 1 else 2

theorem convolution_outer_sector_stays (r s x y : ℕ) (hx : x ≤ r)
    (h : convolutionInputSector r s y ≠ 1) :
    convolutionOutputSector r s (x+y) = convolutionInputSector r s y := by
  unfold convolutionInputSector convolutionOutputSector at *
  split_ifs at * <;> simp_all <;> omega

/-- Polynomial coefficient obtained by rescaling the middle second input
and middle output by reciprocal factors. A nonzero off-sector
coefficient always carries one positive power of the parameter. -/
noncomputable def convolutionThreeSectorCoeff {R : Type*} [CommRing R]
    (r s x y z : ℕ) : Polynomial R :=
  if x+y = z then
    if convolutionInputSector r s y = convolutionOutputSector r s z then 1 else Polynomial.X
  else 0

theorem convolutionThreeSector_eval {R : Type*} [Field R]
    (r s x y z : ℕ) (hx : x ≤ r) (u : R) (hu : u ≠ 0) :
    (convolutionThreeSectorCoeff (R := R) r s x y z).eval u =
      (if x+y = z then 1 else 0) *
      (if convolutionInputSector r s y = 1 then u else 1) *
      (if convolutionOutputSector r s z = 1 then u⁻¹ else 1) := by
  by_cases hz : x+y = z
  · subst z
    by_cases hy : convolutionInputSector r s y = 1
    · by_cases ho : convolutionOutputSector r s (x+y) = 1
      · simp [convolutionThreeSectorCoeff,hy,ho,hu]
      · simp [convolutionThreeSectorCoeff,hy,ho,Ne.symm ho]
    · have hm := convolution_outer_sector_stays r s x y hx hy
      simp [convolutionThreeSectorCoeff,hm,hy]
  · simp [convolutionThreeSectorCoeff,hz]

theorem convolutionThreeSector_degree {R : Type*} [CommRing R] (r s x y z : ℕ) :
    (convolutionThreeSectorCoeff (R := R) r s x y z).natDegree ≤ 1 := by
  unfold convolutionThreeSectorCoeff
  split_ifs <;> simp [Polynomial.natDegree_X_le]

theorem convolutionThreeSector_constant {R : Type*} [CommRing R] (r s x y z : ℕ) :
    (convolutionThreeSectorCoeff (R := R) r s x y z).coeff 0 =
      if x+y = z ∧ convolutionInputSector r s y = convolutionOutputSector r s z
      then 1 else 0 := by
  by_cases hz : x+y = z
  · by_cases h : convolutionInputSector r s y = convolutionOutputSector r s z
    · simp [convolutionThreeSectorCoeff,hz,h]
    · simp [convolutionThreeSectorCoeff,hz,h]
  · simp [convolutionThreeSectorCoeff,hz]

theorem convolutionThreeSector_left {R : Type*} [CommRing R] (r s x y z : ℕ)
    (hy : y ≤ s) (hz : z ≤ s+r) :
    (convolutionThreeSectorCoeff (R := R) r s x y z).coeff 0 =
      if x+y = z then 1 else 0 := by
  rw [convolutionThreeSector_constant]
  simp [convolutionInputSector,convolutionOutputSector,
    show y < s+1 by omega,show z < s+r+1 by omega]

theorem convolutionThreeSector_right {R : Type*} [CommRing R] (r s x y z : ℕ) :
    (convolutionThreeSectorCoeff (R := R) r s x (2*s+r+2+y) (2*s+r+2+z)).coeff 0 =
      if x+y = z then 1 else 0 := by
  rw [convolutionThreeSector_constant]
  simp [convolutionInputSector,convolutionOutputSector,
    show ¬ (2*s+r+2+y < s+1) by omega, show ¬ (2*s+r+2+y < 2*s+r+2) by omega,
    show ¬ (2*s+r+2+z < s+r+1) by omega, show ¬ (2*s+r+2+z < 2*s+r+2) by omega,
    show (x+(2*s+r+2+y) = 2*s+r+2+z) ↔ x+y = z by omega]

/-- In the middle sector, reversing the first input index exchanges
the roles of the second input and output. -/
theorem convolutionThreeSector_middle {R : Type*} [CommRing R] (r s x y z : ℕ)
    (hx : x ≤ r) (hy : y ≤ r+s) (hz : z ≤ s) :
    (convolutionThreeSectorCoeff (R := R) r s (r-x) (s+1+y) (s+r+1+z)).coeff 0 =
      if x+z = y then 1 else 0 := by
  rw [convolutionThreeSector_constant]
  simp [convolutionInputSector,convolutionOutputSector,
    show ¬ (s+1+y < s+1) by omega, show s+1+y < 2*s+r+2 by omega,
    show ¬ (s+r+1+z < s+r+1) by omega, show s+r+1+z < 2*s+r+2 by omega,
    show (r-x+(s+1+y) = s+r+1+z) ↔ x+z = y by omega]

/-- A finite Fourier average detects equality of sums of two sector
labels. The modulus is twice the number of sectors, so congruence
of the two sums implies equality. -/
theorem sharedLeg_fourier_filter {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (hM : 0 < M) (ζ : K) (hζ : IsPrimitiveRoot ζ (2*M))
    (g h u v : Fin M) :
    (∑ l ∈ Finset.range (2*M),
      ζ ^ ((l : ℤ)*(g.val : ℤ)) * ζ ^ ((l : ℤ)*((u.val : ℤ)-h.val)) *
        (((2*M : ℕ) : K)⁻¹ * ζ ^ (-(l : ℤ)*(v.val : ℤ)))) =
      if g.val+u.val = h.val+v.val then 1 else 0 := by
  have hN : ((2*M : ℕ) : K) ≠ 0 := by exact_mod_cast (show 2*M ≠ 0 by omega)
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  let D : ℤ := (g.val : ℤ)+u.val-h.val-v.val
  have he : D = 0 ↔ g.val+u.val = h.val+v.val := by
    dsimp [D]
    omega
  calc
    _ = ((2*M : ℕ) : K)⁻¹ * ∑ l ∈ Finset.range (2*M), (ζ^D)^l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [mul_left_comm _ _ (ζ ^ (-(l : ℤ)*(v.val : ℤ))), ← mul_assoc]
      rw [← zpow_add₀ hz, mul_assoc, ← zpow_add₀ hz, ← zpow_natCast, ← zpow_mul]
      congr 2
      dsimp [D]
      ring
    _ = _ := by
      by_cases hd : D = 0
      · rw [if_pos (he.mp hd)]
        simp only [hd,zpow_zero,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
          inv_mul_cancel₀ hN]
      · rw [if_neg (fun e => hd (he.mpr e))]
        have hn : ζ^D ≠ 1 := by
          intro heq
          have hdvd := (hζ.zpow_eq_one_iff_dvd D).mp heq
          have hlo : -(2*(M : ℤ)) < D := by
            dsimp [D]
            have hh := h.isLt
            have hv := v.isLt
            omega
          have hhi : D < 2*(M : ℤ) := by
            dsimp [D]
            have hg := g.isLt
            have hu := u.isLt
            omega
          have hlt : D.natAbs < ((2*M : ℕ) : ℤ).natAbs := by omega
          exact hd (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt)
        have hpow : (ζ^D)^(2*M) = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm D, zpow_mul, hζ.zpow_eq_one, one_zpow]
        have hsum : ∑ l ∈ Finset.range (2*M), (ζ^D)^l = 0 := by
          apply eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr (Ne.symm hn))
          rw [mul_neg_geom_sum,hpow,sub_self]
        rw [hsum,mul_zero]

/-- Once the Fourier filter imposes equality of sums, the total
degeneration weight is a nonnegative square. -/
theorem sharedLeg_weight_eq_square {M : ℕ} (g h u v : Fin M)
    (he : g.val+u.val = h.val+v.val) :
    (g.val : ℤ)^2 + (2*(h.val : ℤ)*u.val-(h.val : ℤ)^2) -
      2*(h.val : ℤ)*v.val = ((g.val : ℤ)-h.val)^2 := by
  have hbal : (g.val : ℤ)+u.val = h.val+v.val := by exact_mod_cast he
  linear_combination (2*(h.val : ℤ))*hbal

noncomputable def sharedLeg_separationCoeff {K : Type*} [CommRing K]
    {M : ℕ} (μ : K) (g h u v : Fin M) : Polynomial K :=
  if g.val+u.val = h.val+v.val then
    Polynomial.C μ * Polynomial.X ^ (((g.val : ℤ)-h.val)^2).toNat
  else 0

/-- The constant coefficient keeps only the intended sector and equal
indices on the two dot-product legs. -/
theorem sharedLeg_separation_constant {K : Type*} [CommRing K]
    {M : ℕ} (μ : K) (g h u v : Fin M) :
    (sharedLeg_separationCoeff μ g h u v).coeff 0 =
      if g = h ∧ u = v then μ else 0 := by
  by_cases he : g.val+u.val = h.val+v.val
  · rw [sharedLeg_separationCoeff, if_pos he, Polynomial.coeff_C_mul_X_pow]
    have hz : (((g.val : ℤ)-h.val)^2).toNat = 0 ↔ g = h ∧ u = v := by
      constructor
      · intro hzero
        have hs : ((g.val : ℤ)-h.val)^2 = 0 := by
          have hcast := Int.toNat_of_nonneg (sq_nonneg ((g.val : ℤ)-h.val))
          rw [hzero, Int.natCast_zero] at hcast
          exact hcast.symm
        have hgh : (g.val : ℤ) = h.val := by nlinarith
        have huv : u.val = v.val := by omega
        exact ⟨Fin.ext (by exact_mod_cast hgh),Fin.ext huv⟩
      · rintro ⟨rfl,rfl⟩
        simp
    simp only [show (0 = (((g.val : ℤ)-h.val)^2).toNat) ↔ (g = h ∧ u = v) from eq_comm.trans hz]
  · have hn : ¬ (g = h ∧ u = v) := by rintro ⟨rfl,rfl⟩; exact he rfl
    simp [sharedLeg_separationCoeff,he,hn]

/-- At a nonzero parameter the polynomial coefficient is obtained
by summing the independently rescaled Fourier copies. -/
theorem sharedLeg_separation_eval {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (hM : 0 < M) (ζ : K) (hζ : IsPrimitiveRoot ζ (2*M))
    (μ t : K) (ht : t ≠ 0) (g h u v : Fin M) :
    (sharedLeg_separationCoeff μ g h u v).eval t =
      ∑ l ∈ Finset.range (2*M),
        (ζ^((l : ℤ)*g.val) * t^((g.val : ℤ)^2)) *
        (ζ^((l : ℤ)*((u.val : ℤ)-h.val)) * t^(2*(h.val : ℤ)*u.val-(h.val : ℤ)^2)) *
        (((2*M : ℕ) : K)⁻¹ * ζ^(-(l : ℤ)*v.val) * t^(-(2*(h.val : ℤ)*v.val))) * μ := by
  let scale := t^((g.val : ℤ)^2) * t^(2*(h.val : ℤ)*u.val-(h.val : ℤ)^2) * t^(-(2*(h.val : ℤ)*v.val))
  calc
    _ = (if g.val+u.val = h.val+v.val then 1 else 0) * (scale*μ) := by
      by_cases he : g.val+u.val = h.val+v.val
      · have hweight := sharedLeg_weight_eq_square g h u v he
        simp only [sharedLeg_separationCoeff, he, ite_true, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_mul]
        dsimp only [scale]
        rw [← zpow_add₀ ht, ← zpow_add₀ ht, ← sub_eq_add_neg, hweight,
          ← zpow_natCast, Int.toNat_of_nonneg (sq_nonneg _), mul_comm]
      · simp [sharedLeg_separationCoeff, he]
    _ = _ := by
      rw [← sharedLeg_fourier_filter M hM ζ hζ g h u v, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      dsimp only [scale]
      ring

/-- Polynomial overhead disappears when comparing all positive powers. -/
theorem le_of_pow_le_polynomial_mul_pow (A B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (k : ℕ)
    (h : ∀ n : ℕ, A^n ≤ C*((n : ℝ)+1)^k*B^n) : A ≤ B := by
  by_contra! hbad
  rcases hB.eq_or_lt with hzero | hpos
  · exact (not_le_of_gt (by simpa [← hzero] using hbad : 0 < A)) (by simpa [← hzero] using h 1)
  let r := A/B
  have hr : 1 < r := (one_lt_div hpos).2 hbad
  have hr' : 0 < r := zero_lt_one.trans hr
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt k hr).const_mul (C*(2 : ℝ)^k)
  rw [mul_zero] at hlim
  have hh : (1 : ℝ) ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hbase : r^n ≤ C*((n : ℝ)+1)^k := by
      dsimp [r]
      rw [div_pow]
      exact (div_le_iff₀ (pow_pos hpos _)).2 (h n)
    have hbin : ((n : ℝ)+1)^k ≤ (2 : ℝ)^k*(n : ℝ)^k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hh := hbase.trans (mul_le_mul_of_nonneg_left hbin hC)
    change 1 ≤ C*2^k*((n : ℝ)^k/r^n)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hr' _)).2
    simpa only [one_mul, mul_assoc] using hh
  norm_num at hh

/-- The multiplicity of each letter in a word, viewed as a bounded
integer for the finite count-vector space. -/
def sectorWordCounts {L : Type*} [DecidableEq L] {n : ℕ}
    (w : Fin n → L) (a : L) : Fin (n+1) :=
  ⟨(Finset.univ.filter fun i => w i = a).card,
    Nat.lt_succ_of_le (by
      simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => w i = a)))⟩

/-- Grouping a word product by letters gives the product of powers
specified by its count vector. -/
theorem sectorWord_prod_of_counts {L R : Type*} [Fintype L] [DecidableEq L]
    [CommMonoid R] {n : ℕ} (w : Fin n → L) (a : L → R) :
    (∏ i, a (w i)) = ∏ l, a l ^ (sectorWordCounts w l).val := by
  rw [← Finset.prod_fiberwise' Finset.univ w a]
  simp [sectorWordCounts]

/-- If each multiplicity class has bounded total weight, summing the
classes and removing the polynomial overhead bounds the sum of weights. -/
theorem sectorWord_sum_le_of_fiber_bound {L : Type*} [Fintype L] [DecidableEq L]
    (a : L → ℝ) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (m : L → Fin (n+1)),
      ((Finset.univ.filter fun w : Fin n → L => sectorWordCounts w = m).card : ℝ) *
        (∏ l, a l ^ (m l).val) ≤ C*B^n) :
    (∑ l, a l) ≤ B := by
  classical
  apply le_of_pow_le_polynomial_mul_pow _ B C hB hC (Fintype.card L)
  intro n
  calc
    _ = ∑ w : Fin n → L, ∏ i, a (w i) := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) l => a l)]
      simp
    _ = ∑ m : L → Fin (n+1), ∑ w ∈ Finset.univ.filter (fun w => sectorWordCounts w = m),
        ∏ i, a (w i) := (Finset.sum_fiberwise Finset.univ sectorWordCounts (fun w : Fin n → L => ∏ i, a (w i))).symm
    _ ≤ ∑ _m : L → Fin (n+1), C*B^n := by
      apply Finset.sum_le_sum
      intro m _
      calc
        _ = ∑ _w ∈ Finset.univ.filter (fun w => sectorWordCounts w = m),
            ∏ l, a l ^ (m l).val := by
          apply Finset.sum_congr rfl
          intro w hw
          rw [sectorWord_prod_of_counts,(Finset.mem_filter.mp hw).2]
        _ ≤ C*B^n := by simpa only [Finset.sum_const,nsmul_eq_mul] using h n m
    _ = _ := by simp [Nat.cast_pow, mul_assoc, mul_left_comm, mul_comm]

/-- The class inequality from a shared-leg separation implies the
power-sum inequality for its sector values. Empty classes contribute zero. -/
theorem sectorWord_power_sum_of_separation {L : Type*} [Fintype L] [DecidableEq L]
    (value : L → ℝ) (parent p : ℝ) (hv : ∀ l, 0 ≤ value l)
    (hparent : 0 ≤ parent) (hp : 0 < p)
    (h : ∀ (n : ℕ) (m : L → Fin (n+1)),
      let M : ℝ := (Finset.univ.filter fun w : Fin n → L => sectorWordCounts w = m).card
      M^(1+p) * (∏ l, value l ^ (m l).val) ≤ 2*M*parent^n) :
    (∑ l, (value l)^(1/p)) ≤ parent^(1/p) := by
  apply sectorWord_sum_le_of_fiber_bound _ _ ((2 : ℝ)^(1/p))
    (Real.rpow_nonneg hparent _) (by positivity)
  intro n m
  let M : ℝ := (Finset.univ.filter fun w : Fin n → L => sectorWordCounts w = m).card
  have hM : 0 ≤ M := by positivity
  change M*(∏ l, ((value l)^(1/p)) ^ (m l).val) ≤ (2 : ℝ)^(1/p)*(parent^(1/p))^n
  rcases hM.eq_or_lt with he | hM'
  · rw [← he,zero_mul]
    positivity
  have hh := h n m
  change M^(1+p)*(∏ l, value l ^ (m l).val) ≤ 2*M*parent^n at hh
  rw [Real.rpow_add hM',Real.rpow_one,mul_assoc,mul_comm (2 : ℝ) M,mul_assoc] at hh
  have hcancel := le_of_mul_le_mul_left hh hM'
  have hprod : 0 ≤ ∏ l, value l ^ (m l).val := Finset.prod_nonneg (fun l _ => pow_nonneg (hv l) _)
  have hmPow : 0 ≤ M^p := Real.rpow_nonneg hM _
  have hpow := Real.rpow_le_rpow (mul_nonneg hmPow hprod) hcancel (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow hmPow hprod,
    Real.mul_rpow (by positivity) (pow_nonneg hparent _), ← Real.rpow_mul hM] at hpow
  have hep : p*(1/p) = 1 := by field_simp [hp.ne']
  rw [hep,Real.rpow_one, ← Real.rpow_natCast_mul hparent,
    mul_comm (n : ℝ), Real.rpow_mul_natCast hparent] at hpow
  rw [← Real.finsetProd_rpow _ _ (fun l _ => pow_nonneg (hv l) _) _] at hpow
  simp_rw [← Real.rpow_natCast_mul (hv _), mul_comm (_ : ℝ) (1/p), Real.rpow_mul_natCast (hv _)] at hpow
  exact hpow

/-- Words in a specified multiplicity class can index both unshared
legs of a tensor power. A nonzero coefficient uses the same word on
both legs, and within that word factors coordinate by coordinate. -/
theorem sectorWord_matched_power {K L X Y Z : Type*} [CommRing K]
    [Fintype L] [DecidableEq L] {n : ℕ} (m : L → Fin (n+1))
    (T : L → X → Y → Z → K) (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z)
    (a b : {w : Fin n → L // sectorWordCounts w = m}) :
    (∏ i, if a.val i = b.val i then T (a.val i) (x i) (y i) (z i) else 0) =
      if a = b then ∏ i, T (a.val i) (x i) (y i) (z i) else 0 := by
  by_cases h : a = b
  · subst b
    simp
  · have hd : ∃ i, a.val i ≠ b.val i := by
      by_contra hn
      push Not at hn
      exact h (Subtype.ext (funext hn))
    obtain ⟨i,hi⟩ := hd
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The separation coefficient has degree at most the squared distance
between the extreme sector labels. -/
theorem sharedLeg_separation_degree {K : Type*} [CommRing K] {M : ℕ}
    (μ : K) (g h u v : Fin M) :
    (sharedLeg_separationCoeff μ g h u v).natDegree ≤ (M-1)^2 := by
  unfold sharedLeg_separationCoeff
  split
  · refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have hg := g.isLt
    have hh := h.isLt
    have hdiff : |(g.val : ℤ)-h.val| ≤ ((M-1 : ℕ) : ℤ) := abs_le.mpr ⟨by omega,by omega⟩
    have hs := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [sq_abs, ← Nat.cast_pow] at hs
    exact_mod_cast (show ((((g.val : ℤ)-h.val)^2).toNat : ℤ) ≤ (((M-1)^2 : ℕ) : ℤ) by
      rw [Int.toNat_of_nonneg (sq_nonneg _)]
      exact hs)
  · simp

/-- Applying the separation to a class gives independent blocks indexed
by the common word. Each block retains a dot-product leg of size equal
to the cardinality of the class. -/
theorem sectorWord_sharedLeg_constant {K L X Y Z : Type*} [CommRing K]
    [Fintype L] [DecidableEq L] {n : ℕ} (m : L → Fin (n+1))
    (T : L → X → Y → Z → K) (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z)
    (g a b u v : {w : Fin n → L // sectorWordCounts w = m}) :
    let E := Fintype.equivFin {w : Fin n → L // sectorWordCounts w = m}
    let μ := ∏ i, if a.val i = b.val i then T (a.val i) (x i) (y i) (z i) else 0
    (sharedLeg_separationCoeff μ (E g) (E a) (E u) (E v)).coeff 0 =
      if g = a ∧ a = b ∧ u = v then ∏ i, T (a.val i) (x i) (y i) (z i) else 0 := by
  dsimp only
  rw [sharedLeg_separation_constant,sectorWord_matched_power]
  simp only [Equiv.apply_eq_iff_eq]
  by_cases h : a = b <;> simp [h]

/-- A finite trilinear restriction is specified by one coefficient map
on each leg. -/
def FiniteTensorRestriction {K X Y Z U V W : Type*} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) (S : U → V → W → K) : Prop :=
  ∃ (A : X → U → K) (B : Y → V → K) (C : Z → W → K),
    ∀ u v w, S u v w = ∑ x, ∑ y, ∑ z, T x y z * A x u * B y v * C z w

/-- The direct sum of copies is supported on matching copy labels. -/
def finiteTensorCopies {K X Y Z L : Type*} [Zero K] [DecidableEq L]
    (T : X → Y → Z → K) : (L × X) → (L × Y) → (L × Z) → K :=
  fun x y z => if x.1 = y.1 ∧ x.1 = z.1 then T x.2 y.2 z.2 else 0

/-- A weighted sum of restrictions is a restriction of the direct sum.
The weight on each summand is absorbed into its first leg. -/
theorem finiteTensorCopies_restrict_sum {K X Y Z U V W L : Type*} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [DecidableEq L]
    (T : X → Y → Z → K) (S : L → U → V → W → K) (c : L → K)
    (hS : ∀ l, FiniteTensorRestriction T (S l)) :
    FiniteTensorRestriction (finiteTensorCopies (L := L) T) (fun u v w => ∑ l, c l*S l u v w) := by
  choose A B C h using hS
  refine ⟨fun x u => c x.1*A x.1 x.2 u, fun y v => B y.1 y.2 v,
    fun z w => C z.1 z.2 w, ?_⟩
  intro u v w
  simp only [Fintype.sum_prod_type, finiteTensorCopies]
  apply Finset.sum_congr rfl
  intro l _
  rw [h l]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_eq_single l]
  · apply Finset.sum_congr rfl
    intro y _
    rw [Fintype.sum_eq_single l]
    · apply Finset.sum_congr rfl
      intro z _
      simp only [and_self, ite_true]
      ac_rfl
    · intro z hz
      simp [Ne.symm hz]
  · intro y hy
    simp [Ne.symm hy]

/-- Interpolation turns a coefficient of a polynomial family into an
exact restriction of finitely many copies. The restriction hypothesis
is required only at the chosen interpolation nodes. -/
theorem finiteTensor_restrict_interpolated {K X Y Z U V W L : Type*} [Field K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [DecidableEq L]
    (T : X → Y → Z → K) (P : U → V → W → Polynomial K)
    (node : L → K) (hn : Function.Injective node)
    (hdeg : ∀ u v w, (P u v w).degree < Fintype.card L)
    (hP : ∀ l, FiniteTensorRestriction T (fun u v w => (P u v w).eval (node l)))
    (d : ℕ) :
    FiniteTensorRestriction (finiteTensorCopies (L := L) T) (fun u v w => (P u v w).coeff d) := by
  have hh := finiteTensorCopies_restrict_sum T
    (fun l u v w => (P u v w).eval (node l))
    (fun l => (Lagrange.basis Finset.univ node l).coeff d) hP
  have he : (fun u v w => (P u v w).coeff d) =
      fun u v w => ∑ l, (Lagrange.basis Finset.univ node l).coeff d*(P u v w).eval (node l) := by
    funext u v w
    have hi : P u v w = Lagrange.interpolate Finset.univ node (fun l => (P u v w).eval (node l)) :=
      Lagrange.eq_interpolate hn.injOn (by simpa using hdeg u v w)
    have hc := congrArg (fun p : Polynomial K => p.coeff d) hi
    rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hc
    simp only [Polynomial.coeff_C_mul] at hc
    exact hc.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))
  rwa [he]

/-- Restrictions can be tensor-powered coordinatewise. -/
theorem finiteTensor_restrict_power {K X Y Z U V W : Type*} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) (S : U → V → W → K) (h : FiniteTensorRestriction T S) (n : ℕ) :
    FiniteTensorRestriction (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) =>
      ∏ i, T (x i) (y i) (z i))
      (fun (u : Fin n → U) (v : Fin n → V) (w : Fin n → W) => ∏ i, S (u i) (v i) (w i)) := by
  obtain ⟨A,B,C,hS⟩ := h
  refine ⟨fun x u => ∏ i, A (x i) (u i), fun y v => ∏ i, B (y i) (v i),
    fun z w => ∏ i, C (z i) (w i), ?_⟩
  intro u v w
  simp_rw [hS, Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

/-- A degree-D degeneration costs at most nD+1 copies when converted
to an exact restriction of the nth tensor power. -/
theorem finiteTensor_restrict_degeneration_power {K X Y Z U V W : Type*}
    [Field K] [CharZero K] [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) (P : U → V → W → Polynomial K) (D n : ℕ)
    (hdeg : ∀ u v w, (P u v w).natDegree ≤ D)
    (hP : ∀ t : K, t ≠ 0 → FiniteTensorRestriction T (fun u v w => (P u v w).eval t)) :
    FiniteTensorRestriction (finiteTensorCopies (L := Fin (n*D+1))
      (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) => ∏ i, T (x i) (y i) (z i)))
      (fun (u : Fin n → U) (v : Fin n → V) (w : Fin n → W) => ∏ i, (P (u i) (v i) (w i)).eval 0) := by
  let Q (u : Fin n → U) (v : Fin n → V) (w : Fin n → W) := ∏ i, P (u i) (v i) (w i)
  let node (l : Fin (n*D+1)) : K := (l.val : K)+1
  have hn : Function.Injective node := by
    intro a b h
    apply Fin.ext
    have he : (a.val : K) = b.val := add_right_cancel h
    exact_mod_cast he
  have hnz (l : Fin (n*D+1)) : node l ≠ 0 := by
    change (l.val : K)+1 ≠ 0
    exact_mod_cast Nat.succ_ne_zero l.val
  have hd u v w : (Q u v w).degree < Fintype.card (Fin (n*D+1)) := by
    have hd' : (Q u v w).natDegree ≤ n*D :=
      (Polynomial.natDegree_prod_le _ _).trans (by
        simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdeg (u i) (v i) (w i)))
    rw [Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd'))
  have hQ (l : Fin (n*D+1)) : FiniteTensorRestriction
      (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) => ∏ i, T (x i) (y i) (z i))
      (fun u v w => (Q u v w).eval (node l)) := by
    simpa only [Q, Polynomial.eval_prod] using finiteTensor_restrict_power T
      (fun u v w => (P u v w).eval (node l)) (hP _ (hnz l)) n
  simpa only [Q, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod] using
    finiteTensor_restrict_interpolated _ Q node hn hd hQ 0

/-- Character laws used by interpolation, stated on finite tensor
coefficients. The power and copy laws are the finite forms of
multiplicativity and additivity. -/
structure FiniteTensorCharacter (K : Type) [CommSemiring K] where
  value : {X Y Z : Type} → [Fintype X] → [Fintype Y] → [Fintype Z] →
    (X → Y → Z → K) → ℝ
  nonneg : ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K), 0 ≤ value T
  monotone : ∀ {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W] {T : X → Y → Z → K} {S : U → V → W → K},
    FiniteTensorRestriction T S → value S ≤ value T
  copies : ∀ {X Y Z L : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype L] [DecidableEq L] (T : X → Y → Z → K),
    value (finiteTensorCopies (L := L) T) = Fintype.card L * value T
  directSum : ∀ {X Y Z L : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype L] [DecidableEq L] (T : L → X → Y → Z → K),
    value (fun (x : X × L) (y : L × Y) (z : L × Z) =>
      if x.2 = y.1 ∧ y.1 = z.1 then T y.1 x.1 y.2 z.2 else 0) = ∑ l, value (T l)
  tensor : ∀ {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W] (T : X → Y → Z → K) (S : U → V → W → K),
    value (fun (x : X × U) (y : Y × V) (z : Z × W) =>
      T x.1 y.1 z.1 * S x.2 y.2 z.2) = value T * value S
  wordProduct : ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (n : ℕ) (T : Fin n → X → Y → Z → K),
    value (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) =>
      ∏ i, T i (x i) (y i) (z i)) = ∏ i, value (T i)
  power : ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) (n : ℕ),
    value (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) =>
      ∏ i, T (x i) (y i) (z i)) = (value T)^n

/-- Every character satisfying the finite restriction, copy, and power
laws is monotone under a polynomial degeneration. -/
theorem FiniteTensorCharacter.degeneration_le {K X Y Z U V W : Type}
    [Field K] [CharZero K] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W] (χ : FiniteTensorCharacter K)
    (T : X → Y → Z → K) (P : U → V → W → Polynomial K) (D : ℕ)
    (hdeg : ∀ u v w, (P u v w).natDegree ≤ D)
    (hP : ∀ t : K, t ≠ 0 → FiniteTensorRestriction T (fun u v w => (P u v w).eval t)) :
    χ.value (fun u v w => (P u v w).eval 0) ≤ χ.value T := by
  apply le_of_pow_le_polynomial_mul_pow _ _ ((D : ℝ)+1) (χ.nonneg T) (by positivity) 1
  intro n
  have h := χ.monotone (finiteTensor_restrict_degeneration_power T P D n hdeg hP)
  rw [χ.copies, χ.power T n, χ.power (fun u v w => (P u v w).eval 0) n, Fintype.card_fin] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (χ.nonneg T) n)
  push_cast
  rw [pow_one]
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hD : 0 ≤ (D : ℝ) := by positivity
  nlinarith only [hn,hD]

/-- Reindexing the three legs and scaling them pointwise gives a finite
restriction. This includes deleting coordinates by restricting the index sets. -/
theorem finiteTensor_restrict_reindex_scale {K X Y Z U V W : Type*} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (T : X → Y → Z → K) (f : U → X) (g : V → Y) (h : W → Z)
    (a : U → K) (b : V → K) (c : W → K) :
    FiniteTensorRestriction T (fun u v w => T (f u) (g v) (h w)*a u*b v*c w) := by
  refine ⟨fun x u => if x = f u then a u else 0,
    fun y v => if y = g v then b v else 0, fun z w => if z = h w then c w else 0, ?_⟩
  intro u v w
  rw [Fintype.sum_eq_single (f u)]
  · rw [Fintype.sum_eq_single (g v)]
    · rw [Fintype.sum_eq_single (h w)]
      · simp
      · intro z hz
        simp [hz]
    · intro y hy
      simp [hy]
  · intro x hx
    simp [hx]

/-- For each nonzero parameter the separating polynomial is an actual
restriction of twice as many copies as there are matched sectors. -/
theorem sharedLeg_restrict_at_nonzero {K X Y Z : Type*} [Field K] [CharZero K]
    [Fintype X] [Fintype Y] [Fintype Z]
    (M : ℕ) (hM : 0 < M) (ζ : K) (hζ : IsPrimitiveRoot ζ (2*M))
    (T : Fin M → X → Y → Z → K) (t : K) (ht : t ≠ 0) :
    FiniteTensorRestriction (finiteTensorCopies (L := Fin (2*M))
      (fun (x : X) (y : Fin M × Y) (z : Fin M × Z) =>
        if y.1 = z.1 then T y.1 x y.2 z.2 else 0))
      (fun (x : X × Fin M) (y : Fin M × Y × Fin M) (z : Fin M × Z × Fin M) =>
        (sharedLeg_separationCoeff (if y.1 = z.1 then T y.1 x.1 y.2.1 z.2.1 else 0)
          x.2 y.1 y.2.2 z.2.2).eval t) := by
  classical
  let base (x : X) (y : Fin M × Y) (z : Fin M × Z) :=
    if y.1 = z.1 then T y.1 x y.2 z.2 else 0
  let A (l : ℕ) (x : X × Fin M) := ζ^((l : ℤ)*x.2.val)*t^((x.2.val : ℤ)^2)
  let B (l : ℕ) (y : Fin M × Y × Fin M) :=
    ζ^((l : ℤ)*((y.2.2.val : ℤ)-y.1.val))*t^(2*(y.1.val : ℤ)*y.2.2.val-(y.1.val : ℤ)^2)
  let C (l : ℕ) (z : Fin M × Z × Fin M) :=
    ((2*M : ℕ) : K)⁻¹*ζ^(-(l : ℤ)*z.2.2.val)*t^(-(2*(z.1.val : ℤ)*z.2.2.val))
  let S (l : Fin (2*M)) (x : X × Fin M) (y : Fin M × Y × Fin M) (z : Fin M × Z × Fin M) :=
    base x.1 (y.1,y.2.1) (z.1,z.2.1)*A l.val x*B l.val y*C l.val z
  have hs (l : Fin (2*M)) : FiniteTensorRestriction base (S l) :=
    finiteTensor_restrict_reindex_scale base Prod.fst (fun y => (y.1,y.2.1))
      (fun z => (z.1,z.2.1)) (A l.val) (B l.val) (C l.val)
  have hr := finiteTensorCopies_restrict_sum base S (fun _ => 1) hs
  convert hr using 1
  funext x y z
  simp only [one_mul,S]
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => base x.1 (y.1,y.2.1) (z.1,z.2.1)*A l x*B l y*C l z)]
  rw [sharedLeg_separation_eval M hM ζ hζ _ _ ht]
  apply Finset.sum_congr rfl
  intro l _
  by_cases he : y.1 = z.1
  · simp only [A,B,C,base,he,ite_true]
    ring
  · simp [base,he]

/-- Shared-leg separation bounds the sum of the sector values after
adjoining a dot-product leg of size M to each sector. -/
theorem sharedLeg_character_separation {K X Y Z : Type} [Field K] [CharZero K]
    [Fintype X] [Fintype Y] [Fintype Z] (χ : FiniteTensorCharacter K)
    (M : ℕ) (hM : 0 < M) (ζ : K) (hζ : IsPrimitiveRoot ζ (2*M))
    (T : Fin M → X → Y → Z → K) :
    (∑ l, χ.value (fun (x : X) (y : Y × Fin M) (z : Z × Fin M) =>
      if y.2 = z.2 then T l x y.1 z.1 else 0)) ≤
      (2*(M : ℝ))*χ.value (fun (x : X) (y : Fin M × Y) (z : Fin M × Z) =>
        if y.1 = z.1 then T y.1 x y.2 z.2 else 0) := by
  let base (x : X) (y : Fin M × Y) (z : Fin M × Z) :=
    if y.1 = z.1 then T y.1 x y.2 z.2 else 0
  let P (x : X × Fin M) (y : Fin M × Y × Fin M) (z : Fin M × Z × Fin M) :=
    sharedLeg_separationCoeff (base x.1 (y.1,y.2.1) (z.1,z.2.1)) x.2 y.1 y.2.2 z.2.2
  let B (l : Fin M) (x : X) (y : Y × Fin M) (z : Z × Fin M) :=
    if y.2 = z.2 then T l x y.1 z.1 else 0
  have h := χ.degeneration_le (finiteTensorCopies (L := Fin (2*M)) base) P ((M-1)^2)
    (fun _ _ _ => sharedLeg_separation_degree _ _ _ _ _)
    (fun t ht => sharedLeg_restrict_at_nonzero M hM ζ hζ T t ht)
  have he : (fun x y z => (P x y z).eval 0) =
      fun x y z => if x.2 = y.1 ∧ y.1 = z.1 then B y.1 x.1 y.2 z.2 else 0 := by
    funext x y z
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [P]
    rw [sharedLeg_separation_constant]
    by_cases h : y.1 = z.1 <;> simp [base,B,h,ite_and]
  rw [he,χ.directSum B,χ.copies,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

/-- If adjoining the shared-leg dot product multiplies a sector value
by M to the character's dot exponent, the raw class bound has the
factor (M^{1+p}) on the separated side. -/
theorem sharedLeg_character_class_bound {K X Y Z : Type} [Field K] [CharZero K]
    [Fintype X] [Fintype Y] [Fintype Z] (χ : FiniteTensorCharacter K)
    (M : ℕ) (hM : 0 < M) (ζ : K) (hζ : IsPrimitiveRoot ζ (2*M))
    (T : Fin M → X → Y → Z → K) (p V parent : ℝ)
    (hsector : ∀ l, χ.value (fun (x : X) (y : Y × Fin M) (z : Z × Fin M) =>
      if y.2 = z.2 then T l x y.1 z.1 else 0) = (M : ℝ)^p*V)
    (hparent : χ.value (fun (x : X) (y : Fin M × Y) (z : Fin M × Z) =>
      if y.1 = z.1 then T y.1 x y.2 z.2 else 0) ≤ parent) :
    (M : ℝ)^(1+p)*V ≤ 2*(M : ℝ)*parent := by
  have h := sharedLeg_character_separation χ M hM ζ hζ T
  simp only [hsector,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [Real.rpow_add (by exact_mod_cast hM), Real.rpow_one, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hparent (by positivity))

/-- A monotone value on positive integer dimensions that respects
powers is determined by its value at dimension two. -/
theorem dimension_value_eq_rpow (f : ℕ → ℝ) (hone : f 1 = 1)
    (hm : ∀ a b, 0 < a → a ≤ b → f a ≤ f b)
    (hpow : ∀ a n, 0 < a → f (a^n) = (f a)^n)
    (q : ℕ) (hq : 0 < q) :
    f q = (q : ℝ)^(Real.log (f 2)/Real.log 2) := by
  have hf (a : ℕ) (ha : 0 < a) : 1 ≤ f a := by rw [← hone]; exact hm 1 a one_pos ha
  have hf₂ : 0 < f 2 := zero_lt_one.trans_le (hf 2 (by decide))
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  let d := Real.log q / Real.log 2
  let y := Real.log (f q)
  let z := Real.log (f 2)
  have hz : 0 ≤ z := Real.log_nonneg (hf 2 (by decide))
  have hd : 0 ≤ d := div_nonneg (Real.log_nonneg hq') hlog₂.le
  have happrox (n : ℕ) : |(n : ℝ)*(y-d*z)| ≤ z := by
    let m := ⌊(n : ℝ)*d⌋₊
    have hn₀ : 0 ≤ (n : ℝ)*d := by positivity
    have hm₀ : (m : ℝ) ≤ (n : ℝ)*d := Nat.floor_le hn₀
    have hm₁ : (n : ℝ)*d < (m : ℝ)+1 := Nat.lt_floor_add_one _
    have he : ((n : ℝ)*d)*Real.log 2 = (n : ℝ)*Real.log q := by
      dsimp [d]
      rw [mul_assoc, div_mul_cancel₀ _ hlog₂.ne']
    have ord (a b : ℕ) : (2 : ℝ)^a ≤ (q : ℝ)^b ↔ (a : ℝ)*Real.log 2 ≤ (b : ℝ)*Real.log q := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact (Real.log_le_log_iff (by positivity) (pow_pos (by linarith) _)).symm
    have hlo : 2^m ≤ q^n := by
      exact_mod_cast (ord m n).2 (he ▸ mul_le_mul_of_nonneg_right hm₀ hlog₂.le)
    have hhi : q^n ≤ 2^(m+1) := by
      have hh : (q : ℝ)^n ≤ (2 : ℝ)^(m+1) := by
        apply (Real.log_le_log_iff (pow_pos (by linarith) _) (by positivity)).1
        rw [Real.log_pow,Real.log_pow,Nat.cast_succ,← he]
        exact mul_le_mul_of_nonneg_right hm₁.le hlog₂.le
      exact_mod_cast hh
    have h₁ := hm _ _ (by positivity : 0 < (2 : ℕ)^m) hlo
    have h₂ := hm _ _ (pow_pos hq _) hhi
    rw [hpow 2 m (by decide),hpow q n hq] at h₁
    rw [hpow q n hq,hpow 2 (m+1) (by decide)] at h₂
    have hqpos : 0 < f q := zero_lt_one.trans_le (hf q hq)
    have hl₁ := Real.log_le_log (pow_pos hf₂ _) h₁
    have hl₂ := Real.log_le_log (pow_pos hqpos _) h₂
    rw [Real.log_pow,Real.log_pow] at hl₁ hl₂
    rw [Nat.cast_succ] at hl₂
    have hml := mul_le_mul_of_nonneg_right hm₀ hz
    have hmu := mul_le_mul_of_nonneg_right hm₁.le hz
    exact abs_le.mpr ⟨by nlinarith only [hl₁,hl₂,hml,hmu],
      by nlinarith only [hl₁,hl₂,hml,hmu]⟩
  have hyz : y = d*z := by
    by_contra hne
    have hpos : 0 < |y-d*z| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n,hn⟩ := exists_nat_gt (z/|y-d*z|)
    have hc := happrox n
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))] at hc
    exact (not_lt_of_ge hc) ((div_lt_iff₀ hpos).1 hn)
  have hfq : 0 < f q := zero_lt_one.trans_le (hf q hq)
  rw [Real.rpow_def_of_pos (by linarith)]
  apply (Real.log_injOn_pos hfq (Real.exp_pos _))
  rw [Real.log_exp]
  change y = _
  rw [hyz]
  dsimp [d,z]
  ring

/-- A change of finite labels preserves the character value. -/
theorem FiniteTensorCharacter.reindex {K X Y Z U V W : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (χ : FiniteTensorCharacter K) (T : X → Y → Z → K)
    (f : U ≃ X) (g : V ≃ Y) (h : W ≃ Z) :
    χ.value (fun u v w => T (f u) (g v) (h w)) = χ.value T := by
  classical
  apply le_antisymm
  · apply χ.monotone
    simpa only [mul_one] using finiteTensor_restrict_reindex_scale T f g h
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
  · apply χ.monotone
    simpa only [mul_one,Equiv.apply_symm_apply] using
      finiteTensor_restrict_reindex_scale (fun u v w => T (f u) (g v) (h w))
        f.symm g.symm h.symm (fun _ => 1) (fun _ => 1) (fun _ => 1)

/-- A dot product has one scalar leg and two matching vector legs. -/
def finiteDotTensor (K : Type) [Zero K] [One K] (q : ℕ) : Unit → Fin q → Fin q → K :=
  fun _ y z => if y = z then 1 else 0

theorem FiniteTensorCharacter.dot_power {K : Type} [CommSemiring K]
    (χ : FiniteTensorCharacter K) (q n : ℕ) :
    χ.value (finiteDotTensor K (q^n)) = (χ.value (finiteDotTensor K q))^n := by
  let f : Unit ≃ (Fin n → Unit) := Equiv.ofUnique _ _
  let g : Fin (q^n) ≃ (Fin n → Fin q) := (Fintype.equivFinOfCardEq (by simp)).symm
  have h := χ.reindex (fun (x : Fin n → Unit) (y z : Fin n → Fin q) =>
    ∏ i, finiteDotTensor K q (x i) (y i) (z i)) f g g
  rw [χ.power (finiteDotTensor K q) n] at h
  have he : (fun x y z => ∏ i, finiteDotTensor K q (f x i) (g y i) (g z i)) =
      finiteDotTensor K (q^n) := by
    funext x y z
    by_cases hy : y = z
    · subst z
      simp [finiteDotTensor]
    · have hh : ∃ i, g y i ≠ g z i := by
        by_contra he
        push Not at he
        exact hy (g.injective (funext he))
      obtain ⟨i,hi⟩ := hh
      rw [show finiteDotTensor K (q^n) x y z = 0 by simp [finiteDotTensor,hy]]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rwa [he] at h

/-- The exponent of a dot-product character is fixed by its value at
dimension two. -/
theorem FiniteTensorCharacter.dot_eq_rpow {K : Type} [CommSemiring K]
    (χ : FiniteTensorCharacter K) (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (q : ℕ) (hq : 0 < q) :
    χ.value (finiteDotTensor K q) =
      (q : ℝ)^(Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) := by
  apply dimension_value_eq_rpow (fun a => χ.value (finiteDotTensor K a)) _ _ _ q hq
  · have h := χ.reindex (fun (_ _ _ : Unit) => (1 : K))
      (Equiv.refl Unit) (Equiv.ofUnique (Fin 1) Unit) (Equiv.ofUnique (Fin 1) Unit)
    have he : finiteDotTensor K 1 = fun _ _ _ => 1 := by
      funext x y z
      simp [finiteDotTensor, Subsingleton.elim y z]
    rw [he]
    simpa only [hnormal] using h
  · intro a b _ hab
    apply χ.monotone
    change FiniteTensorRestriction (finiteDotTensor K b)
      (fun (_ : Unit) (v w : Fin a) => if v = w then 1 else 0)
    simpa only [finiteDotTensor,mul_one,Fin.castLE_inj] using
      finiteTensor_restrict_reindex_scale (finiteDotTensor K b) (id : Unit → Unit)
        (Fin.castLE hab) (Fin.castLE hab) (fun _ => 1) (fun _ => 1) (fun _ => 1)
  · intro a n _
    exact χ.dot_power a n

/-- Adjoining a dot product on the two unshared legs multiplies the
character value by the appropriate power of the dimension. -/
theorem FiniteTensorCharacter.tensor_dot_eq {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (T : X → Y → Z → K) (M : ℕ) (hM : 0 < M) :
    χ.value (fun (x : X) (y : Y × Fin M) (z : Z × Fin M) =>
      if y.2 = z.2 then T x y.1 z.1 else 0) =
      (M : ℝ)^(Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) * χ.value T := by
  let f : X ≃ X × Unit := ⟨fun x => (x,()), Prod.fst, fun _ => rfl,
    fun ⟨_,_⟩ => rfl⟩
  have h := χ.reindex (fun (x : X × Unit) (y : Y × Fin M) (z : Z × Fin M) =>
    T x.1 y.1 z.1 * finiteDotTensor K M x.2 y.2 z.2) f (Equiv.refl _) (Equiv.refl _)
  rw [χ.tensor T (finiteDotTensor K M), χ.dot_eq_rpow hnormal M hM, mul_comm] at h
  have he : (fun x (y : Y × Fin M) (z : Z × Fin M) =>
      T (f x).1 y.1 z.1 * finiteDotTensor K M (f x).2 y.2 z.2) =
      (fun x y z => if y.2 = z.2 then T x y.1 z.1 else 0) := by
    funext x y z
    by_cases h : y.2 = z.2 <;> simp [f,finiteDotTensor,h]
  simpa only [Equiv.refl_apply,he] using h

/-- Restricting both unshared legs to words from a single count class
preserves the product tensor inside each matching word. -/
theorem sectorWord_class_restriction {K L X Y Z : Type} [CommRing K]
    [Fintype L] [DecidableEq L] [Fintype X] [Fintype Y] [Fintype Z]
    (T : L → X → Y → Z → K) {n M : ℕ} (m : L → Fin (n+1))
    (E : Fin M ≃ {w : Fin n → L // sectorWordCounts w = m}) :
    FiniteTensorRestriction
      (fun (x : Fin n → X) (y : Fin n → L × Y) (z : Fin n → L × Z) =>
        ∏ i, if (y i).1 = (z i).1 then T (y i).1 (x i) (y i).2 (z i).2 else 0)
      (fun (x : Fin n → X) (y : Fin M × (Fin n → Y)) (z : Fin M × (Fin n → Z)) =>
        if y.1 = z.1 then ∏ i, T ((E y.1).val i) (x i) (y.2 i) (z.2 i) else 0) := by
  classical
  let base (x : Fin n → X) (y : Fin n → L × Y) (z : Fin n → L × Z) :=
    ∏ i, if (y i).1 = (z i).1 then T (y i).1 (x i) (y i).2 (z i).2 else 0
  let fy (y : Fin M × (Fin n → Y)) (i : Fin n) := ((E y.1).val i,y.2 i)
  let fz (z : Fin M × (Fin n → Z)) (i : Fin n) := ((E z.1).val i,z.2 i)
  have h := finiteTensor_restrict_reindex_scale base id fy fz
    (fun _ => 1) (fun _ => 1) (fun _ => 1)
  convert h using 1
  funext x y z
  dsimp only [base,id,fy,fz]
  rw [mul_one,mul_one,mul_one,sectorWord_matched_power m T x y.2 z.2 (E y.1) (E z.1)]
  simp only [Equiv.apply_eq_iff_eq]

/-- The shared-leg tensor-character power-sum inequality. The root
hypothesis holds, for example, in the complex numbers. -/
theorem sharedLeg_character_power_sum {K L X Y Z : Type} [Field K] [CharZero K]
    [Fintype L] [DecidableEq L] [Fintype X] [Fintype Y] [Fintype Z]
    (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (hroot : ∀ M : ℕ, 0 < M → ∃ ζ : K, IsPrimitiveRoot ζ (2*M))
    (T : L → X → Y → Z → K)
    (p : ℝ) (hp : 0 < p) (hparam : p = Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) :
    (∑ l, (χ.value (T l))^(1/p)) ≤
      (χ.value (fun (x : X) (y : L × Y) (z : L × Z) =>
        if y.1 = z.1 then T y.1 x y.2 z.2 else 0))^(1/p) := by
  classical
  let base (x : X) (y : L × Y) (z : L × Z) :=
    if y.1 = z.1 then T y.1 x y.2 z.2 else 0
  change _ ≤ (χ.value base)^(1/p)
  apply sectorWord_power_sum_of_separation (fun l => χ.value (T l))
    (χ.value base) p (fun l => χ.nonneg _) (χ.nonneg _) hp
  intro n m
  let W := {w : Fin n → L // sectorWordCounts w = m}
  let M := Fintype.card W
  have hcard : ((Finset.univ.filter fun w : Fin n → L => sectorWordCounts w = m).card) = M := by
    simp [W,M,Fintype.card_subtype]
  dsimp only
  rw [hcard]
  by_cases hM : M = 0
  · simp [hM, Real.zero_rpow (by linarith : 1+p ≠ 0)]
  have hM' : 0 < M := Nat.pos_of_ne_zero hM
  obtain ⟨ζ,hζ⟩ := hroot M hM'
  let E : Fin M ≃ W := (Fintype.equivFin W).symm
  let S (l : Fin M) (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) :=
    ∏ i, T ((E l).val i) (x i) (y i) (z i)
  apply sharedLeg_character_class_bound χ M hM' ζ hζ S
  · intro l
    rw [χ.tensor_dot_eq hnormal (S l) M hM', ← hparam]
    congr 1
    dsimp only [S]
    rw [χ.wordProduct n (fun i => T ((E l).val i)),
      sectorWord_prod_of_counts (E l).val (fun k => χ.value (T k)), (E l).property]
  · have h := χ.monotone (sectorWord_class_restriction T m E)
    rw [χ.power base n] at h
    exact h

/-- The ordinary convolution tensor, with each argument giving the
largest index of its input. -/
def finiteConvolutionTensor (K : Type*) [Zero K] [One K] (r s : ℕ) :
    Fin (r+1) → Fin (s+1) → Fin (r+s+1) → K :=
  fun x y z => if x.val+y.val = z.val then 1 else 0

/-- The three-sector polynomial, on the original finite tensor legs,
is a restriction at each nonzero parameter. -/
theorem convolutionThreeSector_restrict {K : Type} [Field K] (r s : ℕ)
    (t : K) (ht : t ≠ 0) :
    FiniteTensorRestriction (finiteConvolutionTensor K r (3*s+r+2))
      (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1)) (z : Fin (r+(3*s+r+2)+1)) =>
        (convolutionThreeSectorCoeff r s x.val y.val z.val).eval t) := by
  let A (_ : Fin (r+1)) : K := 1
  let B (y : Fin (3*s+r+2+1)) : K := if convolutionInputSector r s y.val = 1 then t else 1
  let C (z : Fin (r+(3*s+r+2)+1)) : K := if convolutionOutputSector r s z.val = 1 then t⁻¹ else 1
  have h := finiteTensor_restrict_reindex_scale (finiteConvolutionTensor K r (3*s+r+2))
    id id id A B C
  have he : (fun x y z => (convolutionThreeSectorCoeff (R := K) r s x.val y.val z.val).eval t) =
      fun x y z => finiteConvolutionTensor K r (3*s+r+2) x y z * A x * B y * C z := by
    funext x y z
    rw [convolutionThreeSector_eval r s _ _ _ (Nat.le_of_lt_succ x.isLt) t ht]
    simp only [finiteConvolutionTensor,A,B,C,mul_one]
  rwa [he]

/-- Dropping the cross-sector coefficients cannot increase any tensor
character. The comparison uses the full finite convolution at the
length required by the three-sector splitting. -/
theorem convolutionThreeSector_character_le {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K) (r s : ℕ) :
    χ.value (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1)) (z : Fin (r+(3*s+r+2)+1)) =>
      if x.val+y.val = z.val ∧
        convolutionInputSector r s y.val = convolutionOutputSector r s z.val then (1 : K) else 0)
      ≤ χ.value (finiteConvolutionTensor K r (3*s+r+2)) := by
  have h := χ.degeneration_le (finiteConvolutionTensor K r (3*s+r+2))
    (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1)) (z : Fin (r+(3*s+r+2)+1)) =>
      convolutionThreeSectorCoeff r s x.val y.val z.val) 1
    (fun x y z => convolutionThreeSector_degree r s x.val y.val z.val)
    (convolutionThreeSector_restrict r s)
  have he : (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1)) (z : Fin (r+(3*s+r+2)+1)) =>
      (convolutionThreeSectorCoeff (R := K) r s x.val y.val z.val).eval 0) =
      fun x y z => if x.val+y.val = z.val ∧
        convolutionInputSector r s y.val = convolutionOutputSector r s z.val then 1 else 0 := by
    funext x y z
    rw [← Polynomial.coeff_zero_eq_eval_zero, convolutionThreeSector_constant]
  rwa [he] at h

/-- A tensor supported on equal sector labels restricts to a version
where the labels are explicit on both unshared legs. -/
theorem finiteTensor_restrict_matching_labels {K X Y Z L : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq L]
    (T : X → Y → Z → K) (f : Y → L) (g : Z → L) :
    FiniteTensorRestriction
      (fun x y z => if f y = g z then T x y z else 0)
      (fun x (y : L × Y) (z : L × Z) =>
        if y.1 = z.1 then (if f y.2 = y.1 ∧ g z.2 = y.1 then T x y.2 z.2 else 0) else 0) := by
  classical
  have h := finiteTensor_restrict_reindex_scale (fun x y z => if f y = g z then T x y z else 0)
    id Prod.snd Prod.snd (fun _ => 1)
    (fun (y : L × Y) => if f y.2 = y.1 then 1 else 0)
    (fun (z : L × Z) => if g z.2 = z.1 then 1 else 0)
  convert h using 1
  funext x y z
  by_cases hy : f y.2 = y.1 <;> by_cases hz : g z.2 = z.1 <;>
    by_cases he : y.1 = z.1 <;> simp_all

/-- The three-sector degeneration gives a power-sum bound for the
three convolution sectors in their original coordinate labels. -/
theorem convolutionThreeSector_character_power_sum {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (hroot : ∀ M : ℕ, 0 < M → ∃ ζ : K, IsPrimitiveRoot ζ (2*M))
    (r s : ℕ) (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) :
    (∑ l : Fin 3, (χ.value (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1))
        (z : Fin (r+(3*s+r+2)+1)) =>
      if convolutionInputSector r s y.val = l ∧ convolutionOutputSector r s z.val = l
      then finiteConvolutionTensor K r (3*s+r+2) x y z else 0))^(1/p)) ≤
      (χ.value (finiteConvolutionTensor K r (3*s+r+2)))^(1/p) := by
  let T := finiteConvolutionTensor K r (3*s+r+2)
  let f (y : Fin (3*s+r+2+1)) := convolutionInputSector r s y.val
  let g (z : Fin (r+(3*s+r+2)+1)) := convolutionOutputSector r s z.val
  let masked := fun (l : Fin 3) x y z => if f y = l ∧ g z = l then T x y z else 0
  have hsum := sharedLeg_character_power_sum χ hnormal hroot masked p hp hparam
  have hp' := one_div_nonneg.mpr hp.le
  refine hsum.trans (Real.rpow_le_rpow (χ.nonneg _) ?_ hp')
  have hrestrict := χ.monotone (finiteTensor_restrict_matching_labels T f g)
  refine hrestrict.trans ?_
  have he : (fun x y z => if f y = g z then T x y z else 0) =
      (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1)) (z : Fin (r+(3*s+r+2)+1)) =>
        if x.val+y.val = z.val ∧ f y = g z then (1 : K) else 0) := by
    funext x y z
    by_cases h : f y = g z <;> simp [T,finiteConvolutionTensor,h]
  rw [he]
  exact convolutionThreeSector_character_le χ r s

/-- The middle sector has the convolution output on its second leg. -/
def finiteConvolutionTensorTranspose (K : Type) [Zero K] [One K] (r s : ℕ) :
    Fin (r+1) → Fin (r+s+1) → Fin (s+1) → K :=
  fun x y z => finiteConvolutionTensor K r s x z y

/-- The three sector masks contain two ordinary small convolutions
and one small convolution with its last two legs exchanged. -/
theorem convolutionThreeSector_tripling {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (hroot : ∀ M : ℕ, 0 < M → ∃ ζ : K, IsPrimitiveRoot ζ (2*M))
    (r s : ℕ) (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) :
    2*(χ.value (finiteConvolutionTensor K r s))^(1/p) +
      (χ.value (finiteConvolutionTensorTranspose K r s))^(1/p) ≤
      (χ.value (finiteConvolutionTensor K r (3*s+r+2)))^(1/p) := by
  let mask (l : Fin 3) (x : Fin (r+1)) (y : Fin (3*s+r+2+1))
      (z : Fin (r+(3*s+r+2)+1)) :=
    if convolutionInputSector r s y.val = l ∧ convolutionOutputSector r s z.val = l
    then finiteConvolutionTensor K r (3*s+r+2) x y z else 0
  have h₀ : FiniteTensorRestriction (mask 0) (finiteConvolutionTensor K r s) := by
    let f (y : Fin (s+1)) : Fin (3*s+r+2+1) := ⟨y.val,by have := y.isLt; omega⟩
    let g (z : Fin (r+s+1)) : Fin (r+(3*s+r+2)+1) := ⟨z.val,by have := z.isLt; omega⟩
    have h := finiteTensor_restrict_reindex_scale (mask 0) id f g
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
    convert h using 1
    funext x y z
    have hy := y.isLt
    have hz := z.isLt
    simp only [id_eq,mul_one,and_self,ite_true,mask,f,g,finiteConvolutionTensor,convolutionInputSector,convolutionOutputSector,
      hy, show z.val < s+r+1 by omega]
  have h₂ : FiniteTensorRestriction (mask 2) (finiteConvolutionTensor K r s) := by
    let f (y : Fin (s+1)) : Fin (3*s+r+2+1) := ⟨2*s+r+2+y.val,by have := y.isLt; omega⟩
    let g (z : Fin (r+s+1)) : Fin (r+(3*s+r+2)+1) := ⟨2*s+r+2+z.val,by have := z.isLt; omega⟩
    have h := finiteTensor_restrict_reindex_scale (mask 2) id f g
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
    convert h using 1
    funext x y z
    simp only [id_eq,mul_one,and_self,ite_true,ite_false,mask,f,g,finiteConvolutionTensor,convolutionInputSector,convolutionOutputSector,
      show ¬ (2*s+r+2+y.val < s+1) by omega,
      show ¬ (2*s+r+2+y.val < 2*s+r+2) by omega,
      show ¬ (2*s+r+2+z.val < s+r+1) by omega,
      show ¬ (2*s+r+2+z.val < 2*s+r+2) by omega,
      show x.val+(2*s+r+2+y.val) = 2*s+r+2+z.val ↔ x.val+y.val = z.val by omega]
  have h₁ : FiniteTensorRestriction (mask 1) (finiteConvolutionTensorTranspose K r s) := by
    let f (x : Fin (r+1)) : Fin (r+1) := ⟨r-x.val,by omega⟩
    let g (y : Fin (r+s+1)) : Fin (3*s+r+2+1) := ⟨s+1+y.val,by have := y.isLt; omega⟩
    let h (z : Fin (s+1)) : Fin (r+(3*s+r+2)+1) := ⟨s+r+1+z.val,by have := z.isLt; omega⟩
    have hR := finiteTensor_restrict_reindex_scale (mask 1) f g h
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
    convert hR using 1
    funext x y z
    have hx := x.isLt
    have hy := y.isLt
    have hz := z.isLt
    simp only [mul_one,and_self,ite_true,ite_false,mask,f,g,h,finiteConvolutionTensorTranspose,finiteConvolutionTensor,
      convolutionInputSector,convolutionOutputSector,
      show ¬ (s+1+y.val < s+1) by omega, show s+1+y.val < 2*s+r+2 by omega,
      show ¬ (s+r+1+z.val < s+r+1) by omega, show s+r+1+z.val < 2*s+r+2 by omega,
      show r-x.val+(s+1+y.val) = s+r+1+z.val ↔ x.val+z.val = y.val by omega]
  have hsum := convolutionThreeSector_character_power_sum χ hnormal hroot r s p hp hparam
  change (∑ l : Fin 3, (χ.value (mask l))^(1/p)) ≤ _ at hsum
  rw [Fin.sum_univ_three] at hsum
  have h₀' := Real.rpow_le_rpow (χ.nonneg _) (χ.monotone h₀) (one_div_nonneg.mpr hp.le)
  have h₁' := Real.rpow_le_rpow (χ.nonneg _) (χ.monotone h₁) (one_div_nonneg.mpr hp.le)
  have h₂' := Real.rpow_le_rpow (χ.nonneg _) (χ.monotone h₂) (one_div_nonneg.mpr hp.le)
  linarith only [hsum,h₀',h₁',h₂']

/-- A shifted polynomial coefficient is the contraction against
one slice of the convolution tensor. -/
theorem convolution_coeff_sum {K : Type*} [CommRing K] (e x k : ℕ)
    (f : Polynomial K) (hf : f.natDegree ≤ e) :
    (Polynomial.X^x*f).coeff k =
      ∑ j : Fin (e+1), (if x+j.val = k then 1 else 0)*f.coeff j.val := by
  rw [Polynomial.coeff_X_pow_mul']
  by_cases h : x ≤ k
  · rw [if_pos h]
    by_cases hk : k-x ≤ e
    · let j : Fin (e+1) := ⟨k-x,Nat.lt_succ_of_le hk⟩
      rw [Fintype.sum_eq_single j]
      · have hj : x+j.val = k := by dsimp [j]; omega
        simp [j,hj]
      · intro a ha
        have hh : x+a.val ≠ k := by
          intro he
          apply ha
          apply Fin.ext
          dsimp [j]
          omega
        simp [hh]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt (Nat.lt_of_not_ge hk))]
      apply Eq.symm
      apply Finset.sum_eq_zero
      intro j _
      have hj := j.isLt
      have hh : x+j.val ≠ k := by omega
      simp [hh]
  · rw [if_neg h]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro j _
    have hh : x+j.val ≠ k := by omega
    simp [hh]

/-- Polynomial encoders on the unshared input leg and linear
decoders on the output leg give a restriction of matched convolutions. -/
theorem finiteConvolution_restrict_encoded {K U V L : Type*}
    [CommRing K] [Fintype L] [DecidableEq L]
    (d e : ℕ) (input : L → U → Polynomial K) (output : L → Fin (d+e+1) → V → K)
    (hinput : ∀ l u, (input l u).natDegree ≤ e) :
    FiniteTensorRestriction
      (fun (x : Fin (d+1)) (y : L × Fin (e+1)) (z : L × Fin (d+e+1)) =>
        if y.1 = z.1 then finiteConvolutionTensor K d e x y.2 z.2 else 0)
      (fun (x : Fin (d+1)) (u : U) (v : V) =>
        ∑ l, ∑ k, (Polynomial.X^x.val * input l u).coeff k.val * output l k v) := by
  refine ⟨fun x x' => if x=x' then 1 else 0,
    fun y u => (input y.1 u).coeff y.2.val,
    fun z v => output z.1 z.2 v, ?_⟩
  intro x u v
  rw [Fintype.sum_eq_single x]
  · simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro l _
    simp_rw [convolution_coeff_sum e x.val _ _ (hinput l u),Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_eq_single l]
    · simp [finiteConvolutionTensor]
    · intro a ha
      simp [Ne.symm ha]
  · intro a ha
    simp [ha]

/-- Decoder for the two original output polynomials. The first split
coordinate adds a shift of the second product; the lower coordinate
reads only coefficients below its discarded top degree. -/
def convolutionSplitDecoder {K : Type*} [CommRing K] (N : ℕ) (t : K)
    (l : Fin 2) (j : Fin (N+1)) : Sum (Fin (N+2)) (Fin N) → K
  | .inl k => if j.val+l.val = k.val then 1 else 0
  | .inr k => if l = 1 ∧ j.val = k.val then t else 0

theorem convolutionSplitDecoder_correct {K : Type*} [CommRing K]
    (N : ℕ) (t : K) (f : Fin 2 → Polynomial K)
    (hf : ∀ l, (f l).natDegree ≤ N) (k : Sum (Fin (N+2)) (Fin N)) :
    (∑ l, ∑ j, (f l).coeff j.val * convolutionSplitDecoder N t l j k) =
      match k with
      | .inl j => (convolutionSplitPlus (f 0) (f 1)).coeff j.val
      | .inr j => (Polynomial.C t*convolutionSplitMinus N (f 1)).coeff j.val := by
  cases k with
  | inl j =>
    dsimp only
    rw [Fin.sum_univ_two, convolutionSplitPlus, Polynomial.coeff_add]
    have h₀ := convolution_coeff_sum N 0 j.val (f 0) (hf 0)
    have h₁ := convolution_coeff_sum N 1 j.val (f 1) (hf 1)
    simp only [pow_zero,pow_one,one_mul,zero_add] at h₀ h₁
    rw [mul_comm (f 1) Polynomial.X,h₀,h₁]
    simp only [convolutionSplitDecoder,Fin.val_zero,Fin.val_one,add_zero]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;>
      rw [mul_comm] <;> simp only [add_comm]
  | inr j =>
    dsimp only
    rw [Fin.sum_univ_two, Polynomial.coeff_C_mul, convolutionSplitMinus,
      Polynomial.coeff_sub,Polynomial.coeff_C_mul_X_pow]
    have hj := j.isLt
    simp only [convolutionSplitDecoder, show (0 : Fin 2) ≠ 1 by decide, false_and,
      ite_false,mul_zero,Finset.sum_const_zero,zero_add,true_and,
      show j.val ≠ N by omega,sub_zero]
    let j' : Fin (N+1) := ⟨j.val, by omega⟩
    rw [Fintype.sum_eq_single j']
    · simp only [j',ite_true]
      exact mul_comm _ _
    · intro k hk
      have hne : k.val ≠ j.val := fun he => hk (Fin.ext he)
      simp [hne]

/-- Basis polynomials of the two split input coordinates. -/
noncomputable def convolutionSplitUpperBasis {K : Type*} [CommRing K] {e : ℕ} :
    Sum (Fin (e+2)) (Fin e) → Polynomial K
  | .inl j => Polynomial.X^j.val
  | .inr _ => 0

noncomputable def convolutionSplitLowerBasis {K : Type*} [CommRing K] {e : ℕ} :
    Sum (Fin (e+2)) (Fin e) → Polynomial K
  | .inl _ => 0
  | .inr j => Polynomial.X^j.val

/-- The rescaled two-sector coefficient as a polynomial in the
degeneration parameter, separate from the convolution variable. -/
noncomputable def convolutionTwoSectorCoeff {K : Type*} [CommRing K] (d e : ℕ)
    (x : Fin (d+1)) (u : Sum (Fin (e+2)) (Fin e)) :
    Sum (Fin (d+e+2)) (Fin (d+e)) → Polynomial K
  | .inl k => Polynomial.C ((Polynomial.X^x.val * convolutionSplitUpperBasis u).coeff k.val)
  | .inr k =>
    let f : Polynomial K := Polynomial.X^x.val
    let p : Polynomial K := convolutionSplitUpperBasis u
    let h : Polynomial K := convolutionSplitLowerBasis u
    Polynomial.C ((f*h).coeff k.val) + Polynomial.X *
      Polynomial.C ((Polynomial.C (p.coeff (e+1))*Polynomial.X^e *
        convolutionSplitMinus d f).coeff k.val)

theorem convolutionTwoSector_restrict {K : Type*} [Field K] (d e : ℕ)
    (he : 0 < e) (t : K) (ht : t ≠ 0) :
    FiniteTensorRestriction
      (fun (x : Fin (d+1)) (y : Fin 2 × Fin (e+1)) (z : Fin 2 × Fin (d+e+1)) =>
        if y.1 = z.1 then finiteConvolutionTensor K d e x y.2 z.2 else 0)
      (fun x u v => (convolutionTwoSectorCoeff d e x u v).eval t) := by
  let p (u : Sum (Fin (e+2)) (Fin e)) : Polynomial K := convolutionSplitUpperBasis u
  let h (u : Sum (Fin (e+2)) (Fin e)) : Polynomial K := convolutionSplitLowerBasis u
  let b u := Polynomial.C t⁻¹*h u + Polynomial.C ((p u).coeff (e+1))*Polynomial.X^e
  let a u := p u-b u*Polynomial.X
  let input (l : Fin 2) u := if l = 0 then a u else b u
  have hp (u) : (p u).natDegree ≤ e+1 := by
    cases u with
    | inl j => exact (Polynomial.natDegree_X_pow_le _).trans (Nat.le_of_lt_succ j.isLt)
    | inr _ => simp [p,convolutionSplitUpperBasis]
  have hh (u) : (h u).natDegree ≤ e-1 := by
    cases u with
    | inl _ => simp [h,convolutionSplitLowerBasis]
    | inr j => exact (Polynomial.natDegree_X_pow_le _).trans (by have := j.isLt; omega)
  have H (x : Fin (d+1)) u := convolutionSplit_scaled d e he (Polynomial.X^x.val) (p u) (h u)
    ((Polynomial.natDegree_X_pow_le _).trans (Nat.le_of_lt_succ x.isLt)) (hp u) (hh u) t ht
  have hinput (l : Fin 2) u : (input l u).natDegree ≤ e := by
    have hu := H 0 u
    by_cases hl : l = 0
    · simpa only [input,hl,ite_true] using hu.1
    · simpa only [input,hl,ite_false] using hu.2.1
  have hR := finiteConvolution_restrict_encoded d e input (convolutionSplitDecoder (d+e) t) hinput
  have heval : (fun (x : Fin (d+1)) (u : Sum (Fin (e+2)) (Fin e))
      (v : Sum (Fin (d+e+2)) (Fin (d+e))) => (convolutionTwoSectorCoeff d e x u v).eval t) =
      (fun x u v => ∑ l, ∑ k, (Polynomial.X^x.val*input l u).coeff k.val *
        convolutionSplitDecoder (d+e) t l k v) := by
    funext x u v
    have hf (l : Fin 2) : (Polynomial.X^x.val * input l u).natDegree ≤ d+e :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        ((Polynomial.natDegree_X_pow_le _).trans (Nat.le_of_lt_succ x.isLt)) (hinput l u))
    rw [convolutionSplitDecoder_correct (d+e) t _ hf v]
    have hup := (H x u).2.2.1
    have hlo := (H x u).2.2.2
    change convolutionSplitPlus (Polynomial.X^x.val*a u) (Polynomial.X^x.val*b u) = _ at hup
    change Polynomial.C t*convolutionSplitMinus (d+e) (Polynomial.X^x.val*b u) = _ at hlo
    cases v with
    | inl j =>
      simp only [convolutionTwoSectorCoeff,Polynomial.eval_C,input,ite_true,
        show (1 : Fin 2) ≠ 0 by decide,ite_false,hup]
      rfl
    | inr j =>
      simp only [convolutionTwoSectorCoeff,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
        Polynomial.eval_C,input,show (1 : Fin 2) ≠ 0 by decide,ite_false,hlo,
        Polynomial.coeff_add,Polynomial.coeff_C_mul,mul_assoc]
      rfl
  rwa [heval]

theorem convolutionTwoSector_degree {K : Type*} [CommRing K] (d e : ℕ)
    (x : Fin (d+1)) (u : Sum (Fin (e+2)) (Fin e)) (v : Sum (Fin (d+e+2)) (Fin (d+e))) :
    (convolutionTwoSectorCoeff (K := K) d e x u v).natDegree ≤ 1 := by
  cases v with
  | inl _ => simp [convolutionTwoSectorCoeff]
  | inr _ =>
    dsimp only [convolutionTwoSectorCoeff]
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact (Polynomial.natDegree_mul_le).trans (by
        rw [Polynomial.natDegree_C, add_zero]
        exact Polynomial.natDegree_X_le)

/-- The finite two-sector degeneration supplies the corresponding
character comparison on the split coordinates. -/
theorem convolutionTwoSector_character_le {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K) (d e : ℕ) (he : 0 < e) :
    χ.value (fun (x : Fin (d+1)) u v => (convolutionTwoSectorCoeff d e x u v).eval 0) ≤
      χ.value (fun (x : Fin (d+1)) (y : Fin 2 × Fin (e+1)) (z : Fin 2 × Fin (d+e+1)) =>
        if y.1 = z.1 then finiteConvolutionTensor K d e x y.2 z.2 else 0) :=
  χ.degeneration_le _ (convolutionTwoSectorCoeff d e) 1
    (convolutionTwoSector_degree d e) (convolutionTwoSector_restrict d e he)

/-- At parameter zero only the two matched convolution sectors survive. -/
theorem convolutionTwoSector_eval_zero {K : Type*} [CommRing K] (d e : ℕ)
    (x : Fin (d+1)) (u : Sum (Fin (e+2)) (Fin e)) (v : Sum (Fin (d+e+2)) (Fin (d+e))) :
    (convolutionTwoSectorCoeff (K := K) d e x u v).eval 0 =
      match u,v with
      | .inl y,.inl z => if x.val+y.val = z.val then 1 else 0
      | .inr y,.inr z => if x.val+y.val = z.val then 1 else 0
      | _,_ => 0 := by
  cases u <;> cases v <;> simp [convolutionTwoSectorCoeff,convolutionSplitUpperBasis,
    convolutionSplitLowerBasis,← pow_add,Polynomial.coeff_X_pow,eq_comm] <;> split <;> simp

/-- The character value of two matched copies is the character value
of the original tensor times the value of a size-two dot product. -/
theorem convolutionMatchedTwo_value {K : Type} [CommSemiring K]
    (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1) (d e : ℕ) (p : ℝ)
    (hparam : p = Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) :
    χ.value (fun (x : Fin (d+1)) (y : Fin 2 × Fin (e+1)) (z : Fin 2 × Fin (d+e+1)) =>
      if y.1 = z.1 then finiteConvolutionTensor K d e x y.2 z.2 else 0) =
        (2 : ℝ)^p * χ.value (finiteConvolutionTensor K d e) := by
  have h := χ.reindex (fun (x : Fin (d+1)) (y : Fin (e+1) × Fin 2) (z : Fin (d+e+1) × Fin 2) =>
    if y.2 = z.2 then finiteConvolutionTensor K d e x y.1 z.1 else 0)
    (Equiv.refl _) (Equiv.prodComm _ _) (Equiv.prodComm _ _)
  rw [χ.tensor_dot_eq hnormal _ 2 (by decide), ← hparam] at h
  exact h

/-- Adjacent convolution lengths satisfy the finite midpoint
inequality after taking the inverse dot-exponent power. -/
theorem convolutionTwoSector_midpoint {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (hroot : ∀ M : ℕ, 0 < M → ∃ ζ : K, IsPrimitiveRoot ζ (2*M))
    (d e : ℕ) (he : 0 < e) (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) :
    (χ.value (finiteConvolutionTensor K d (e+1)))^(1/p) +
      (χ.value (finiteConvolutionTensor K d (e-1)))^(1/p) ≤
      2*(χ.value (finiteConvolutionTensor K d e))^(1/p) := by
  let U := Sum (Fin (e+2)) (Fin e)
  let V := Sum (Fin (d+e+2)) (Fin (d+e))
  let B (x : Fin (d+1)) (u : U) (v : V) := (convolutionTwoSectorCoeff (K := K) d e x u v).eval 0
  let f : U → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  let g : V → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  let S (l : Fin 2) x u v := if f u = l ∧ g v = l then B x u v else 0
  have hmasked : (fun x u v => if f u = g v then B x u v else 0) = B := by
    funext x u v
    cases u <;> cases v <;> simp [f,g,B,convolutionTwoSector_eval_zero]
  have hrestrict := χ.monotone (finiteTensor_restrict_matching_labels B f g)
  rw [hmasked] at hrestrict
  have hsum := sharedLeg_character_power_sum χ hnormal hroot S p hp hparam
  have h₀ : FiniteTensorRestriction (S 0) (finiteConvolutionTensor K d (e+1)) := by
    have h := finiteTensor_restrict_reindex_scale (S 0) id (Sum.inl : Fin (e+2) → U)
      (Sum.inl : Fin (d+e+2) → V) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    change FiniteTensorRestriction (S 0)
      (fun (x : Fin (d+1)) (y : Fin (e+2)) (z : Fin (d+e+2)) =>
        if x.val+y.val = z.val then 1 else 0)
    simpa [S,f,g,B,convolutionTwoSector_eval_zero,finiteConvolutionTensor,Nat.add_assoc] using h
  have h₁ : FiniteTensorRestriction (S 1) (finiteConvolutionTensor K d (e-1)) := by
    let fy (y : Fin (e-1+1)) : U := .inr (Fin.cast (by omega) y)
    let fz (z : Fin (d+(e-1)+1)) : V := .inr (Fin.cast (by omega) z)
    have h := finiteTensor_restrict_reindex_scale (S 1) id fy fz (fun _ => 1) (fun _ => 1) (fun _ => 1)
    change FiniteTensorRestriction (S 1)
      (fun (x : Fin (d+1)) (y : Fin (e-1+1)) (z : Fin (d+(e-1)+1)) =>
        if x.val+y.val = z.val then 1 else 0)
    simpa [S,f,g,B,fy,fz,convolutionTwoSector_eval_zero,finiteConvolutionTensor] using h
  have hB := convolutionTwoSector_character_le χ d e he
  rw [convolutionMatchedTwo_value χ hnormal d e p hparam] at hB
  have hpow := Real.rpow_le_rpow (χ.nonneg _) (hrestrict.trans hB) (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (by positivity) (χ.nonneg _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show p*(1/p) = 1 by field_simp [hp.ne'], Real.rpow_one] at hpow
  rw [Fin.sum_univ_two] at hsum
  have hhi := Real.rpow_le_rpow (χ.nonneg _) (χ.monotone h₀) (one_div_nonneg.mpr hp.le)
  have hlo := Real.rpow_le_rpow (χ.nonneg _) (χ.monotone h₁) (one_div_nonneg.mpr hp.le)
  exact (add_le_add hhi hlo).trans (hsum.trans hpow)

/-- A product of two blocks of length m has one remainder block and
at most one carry block in the basis of powers of X^m-1. -/
theorem convolutionReplication_block {K : Type*} [Field K] (m : ℕ) (hm : 0 < m)
    (a b : Polynomial K) (ha : a.natDegree < m) (hb : b.natDegree < m) :
    let P := (Polynomial.X : Polynomial K)^m-Polynomial.C 1
    let q := (a*b) %ₘ P
    let c := (a*b) /ₘ P
    q.natDegree < m ∧ c.natDegree < m ∧ q+P*c = a*b := by
  let P := (Polynomial.X : Polynomial K)^m-Polynomial.C 1
  have hmonic : P.Monic := Polynomial.monic_X_pow_sub_C 1 hm.ne'
  have hd : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C
  have hne : P ≠ 1 := by
    intro he
    rw [he,Polynomial.natDegree_one] at hd
    omega
  refine ⟨?_,?_,Polynomial.modByMonic_add_div _ _⟩
  · change ((a*b) %ₘ P).natDegree < m
    rw [← hd]
    exact Polynomial.natDegree_modByMonic_lt (a*b) hmonic hne
  · change ((a*b) /ₘ P).natDegree < m
    rw [Polynomial.natDegree_divByMonic _ hmonic,hd]
    have hdeg : (a*b).natDegree ≤ a.natDegree+b.natDegree := Polynomial.natDegree_mul_le
    omega

/-- Remainder evaluation at a root of the block modulus equals
pointwise multiplication of the two evaluated blocks. -/
theorem convolutionReplication_eval {K : Type*} [Field K] (m : ℕ)
    (a b : Polynomial K) (α : K) (hα : α^m = 1) :
    ((a*b) %ₘ ((Polynomial.X : Polynomial K)^m-Polynomial.C 1)).eval α =
      a.eval α*b.eval α := by
  have h := congrArg (fun p : Polynomial K => p.eval α)
    (Polynomial.modByMonic_add_div (a*b) ((Polynomial.X : Polynomial K)^m-Polynomial.C 1))
  simpa only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,hα,sub_self,zero_mul,add_zero] using h

/-- Products in the block basis split into the no-carry block at
index a+b and the carry block at index a+b+1. -/
theorem convolutionReplication_basis_mul {K : Type*} [CommRing K]
    (P f g : Polynomial K) (a b : ℕ) :
    (f*P^a)*(g*P^b) = ((f*g) %ₘ P)*P^(a+b) + ((f*g) /ₘ P)*P^(a+b+1) := by
  calc
    _ = (f*g)*P^(a+b) := by rw [pow_add]; ring
    _ = (((f*g) %ₘ P)+P*((f*g) /ₘ P))*P^(a+b) :=
      congrArg (fun x => x*P^(a+b)) (Polynomial.modByMonic_add_div (f*g) P).symm
    _ = _ := by rw [pow_succ]; ring

/-- After input rescaling, the output block at a+b retains its weight,
and the carry block at a+b+1 acquires exactly one parameter factor. -/
theorem convolutionReplication_weights {K : Type*} [Field K]
    (t : K) (ht : t ≠ 0) (a b : ℕ) :
    t^(-(a : ℤ))*t^(-(b : ℤ))*t^((a+b : ℕ) : ℤ) = 1 ∧
      t^(-(a : ℤ))*t^(-(b : ℤ))*t^((a+b+1 : ℕ) : ℤ) = t := by
  constructor
  · rw [← zpow_add₀ ht,← zpow_add₀ ht]
    push_cast
    rw [show -(a : ℤ)+(-(b : ℤ))+((a : ℤ)+b) = 0 by ring,zpow_zero]
  · rw [← zpow_add₀ ht,← zpow_add₀ ht]
    push_cast
    rw [show -(a : ℤ)+(-(b : ℤ))+((a : ℤ)+b+1) = 1 by ring,zpow_one]

/-- Block monomials have distinct leading degrees, in the usual
quotient-and-remainder order. -/
theorem convolutionReplication_basis_degree {K : Type*} [Field K] (m : ℕ) (hm : 0 < m)
    (a i : ℕ) :
    let P := (Polynomial.X : Polynomial K)^m-Polynomial.C 1
    ((Polynomial.X : Polynomial K)^i*P^a).natDegree = i+m*a := by
  dsimp only
  have hP : ((Polynomial.X : Polynomial K)^m - Polynomial.C 1).Monic :=
    Polynomial.monic_X_pow_sub_C _ hm.ne'
  rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ hP.ne_zero),
    Polynomial.natDegree_pow, Polynomial.natDegree_X, Polynomial.natDegree_pow,
    Polynomial.natDegree_X_pow_sub_C, mul_one, mul_comm a m]

/-- Uniqueness of monic division makes both the quotient and
remainder linear in the dividend. -/
theorem convolutionMonicDiv_smul {K : Type*} [Field K] (P : Polynomial K)
    (hp : P.Monic) (t : K) (f : Polynomial K) :
    (t • f) /ₘ P = t • (f /ₘ P) ∧ (t • f) %ₘ P = t • (f %ₘ P) := by
  apply Polynomial.div_modByMonic_unique _ _ hp
  simp only [Polynomial.smul_eq_C_mul]
  constructor
  · calc
      _ = Polynomial.C t*((f %ₘ P)+P*(f /ₘ P)) := by ring
      _ = _ := by rw [Polynomial.modByMonic_add_div]
  · by_cases ht : t = 0
    · simpa [ht] using (Ne.bot_lt (show P.degree ≠ ⊥ from
        fun h => hp.ne_zero (Polynomial.degree_eq_bot.1 h)))
    · rw [Polynomial.degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr ht)]
      exact Polynomial.degree_modByMonic_lt _ hp

noncomputable def convolutionMonicQuotient {K : Type*} [Field K]
    (P : Polynomial K) (hp : P.Monic) : Polynomial K →ₗ[K] Polynomial K where
  toFun f := f /ₘ P
  map_add' f g := by
    apply (Polynomial.div_modByMonic_unique (f /ₘ P+g /ₘ P) (f %ₘ P+g %ₘ P) hp ?_).1
    refine ⟨?_,(Polynomial.degree_add_le _ _).trans_lt
      (max_lt (Polynomial.degree_modByMonic_lt _ hp) (Polynomial.degree_modByMonic_lt _ hp))⟩
    calc
      _ = (f %ₘ P+P*(f /ₘ P)) + (g %ₘ P+P*(g /ₘ P)) := by ring
      _ = _ := by rw [Polynomial.modByMonic_add_div, Polynomial.modByMonic_add_div]
  map_smul' t f := (convolutionMonicDiv_smul P hp t f).1

noncomputable def convolutionMonicRemainder {K : Type*} [Field K]
    (P : Polynomial K) (hp : P.Monic) : Polynomial K →ₗ[K] Polynomial K where
  toFun f := f %ₘ P
  map_add' f g := Polynomial.add_modByMonic f g
  map_smul' t f := (convolutionMonicDiv_smul P hp t f).2

/-- Decode the nth block by removing n powers of the block modulus
and taking the remainder of the resulting polynomial. -/
noncomputable def convolutionBlockDecoder {K : Type*} [Field K]
    (P : Polynomial K) (hp : P.Monic) : ℕ → Polynomial K →ₗ[K] Polynomial K
  | 0 => convolutionMonicRemainder P hp
  | n+1 => (convolutionBlockDecoder P hp n).comp (convolutionMonicQuotient P hp)

theorem convolutionBlockDecoder_basis {K : Type*} [Field K]
    (P f : Polynomial K) (hp : P.Monic) (hf : f.degree < P.degree) (n a : ℕ) :
    convolutionBlockDecoder P hp n (f*P^a) = if n = a then f else 0 := by
  induction n generalizing a with
  | zero =>
    cases a with
    | zero =>
      simpa [convolutionBlockDecoder,convolutionMonicRemainder] using
        (Polynomial.modByMonic_eq_self_iff hp).2 hf
    | succ a =>
      simp only [convolutionBlockDecoder,convolutionMonicRemainder,LinearMap.coe_mk,
        AddHom.coe_mk, Nat.zero_ne_add_one, ite_false,pow_succ,← mul_assoc]
      exact Polynomial.mul_self_modByMonic hp
  | succ n ih =>
    cases a with
    | zero =>
      simp only [pow_zero,mul_one,convolutionBlockDecoder,LinearMap.comp_apply,
        convolutionMonicQuotient,LinearMap.coe_mk,AddHom.coe_mk,
        (Polynomial.divByMonic_eq_zero_iff hp).2 hf,map_zero,Nat.succ_ne_zero,ite_false]
    | succ a =>
      simp only [convolutionBlockDecoder,LinearMap.comp_apply,convolutionMonicQuotient,
        LinearMap.coe_mk,AddHom.coe_mk,Nat.succ_inj]
      rw [pow_succ,← mul_assoc,mul_comm (f*P^a) P,Polynomial.mul_divByMonic_cancel_left _ hp,ih]

/-- Decoding the rescaled product preserves the remainder at its
product index and leaves exactly one parameter factor on the carry. -/
theorem convolutionReplication_decoded {K : Type*} [Field K] (m : ℕ) (hm : 0 < m)
    (f g : Polynomial K) (hf : f.natDegree < m) (hg : g.natDegree < m)
    (t : K) (ht : t ≠ 0) (a b n : ℕ) :
    let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
    let hp : P.Monic := Polynomial.monic_X_pow_sub_C _ hm.ne'
    t^(n : ℤ) • convolutionBlockDecoder P hp n
      ((t^(-(a : ℤ)) • (f*P^a))*(t^(-(b : ℤ)) • (g*P^b))) =
      (if n = a+b then (f*g) %ₘ P else 0) +
      (if n = a+b+1 then t • ((f*g) /ₘ P) else 0) := by
  let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
  let hp : P.Monic := Polynomial.monic_X_pow_sub_C _ hm.ne'
  obtain ⟨hq,hc,_⟩ := convolutionReplication_block m hm f g hf hg
  have hP : P.degree = (m : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hp.ne_zero]
    exact congrArg (fun j : ℕ => (j : WithBot ℕ)) Polynomial.natDegree_X_pow_sub_C
  have small (q : Polynomial K) (hq : q.natDegree < m) : q.degree < P.degree := by
    rw [hP]
    exact q.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hq)
  change t^(n : ℤ) • convolutionBlockDecoder P hp n
    ((t^(-(a : ℤ)) • (f*P^a))*(t^(-(b : ℤ)) • (g*P^b))) = _
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,smul_smul,
    mul_comm (t^(n : ℤ)),convolutionReplication_basis_mul,map_add,
    convolutionBlockDecoder_basis P _ hp (small _ hq),
    convolutionBlockDecoder_basis P _ hp (small _ hc),smul_add]
  have hw := convolutionReplication_weights t ht a b
  by_cases h₁ : n = a+b
  · subst n
    simp only [ite_true, if_neg (Nat.ne_of_lt (Nat.lt_succ_self (a+b))),
      hw.1,one_smul,smul_zero,add_zero]
  · by_cases h₂ : n = a+b+1
    · subst n
      simp only [ite_true, if_neg (Nat.ne_of_gt (Nat.lt_succ_self (a+b))),
        hw.2,smul_zero,zero_add]
    · simp [h₁,h₂]

/-- Polynomials of bounded degree expand in the finite monomial basis. -/
theorem finiteConvolution_monomial_expansion {K : Type*} [CommRing K]
    (d : ℕ) (f : Polynomial K) (hf : f.natDegree ≤ d) :
    f = ∑ i : Fin (d+1), Polynomial.C (f.coeff i.val)*Polynomial.X^i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Polynomial.C (f.coeff i)*Polynomial.X^i)]
  exact Polynomial.as_sum_range_C_mul_X_pow' f (Nat.lt_succ_of_le hf)

/-- Encoding both finite inputs as polynomials and linearly decoding
their product is a restriction of ordinary convolution. -/
theorem finiteConvolution_restrict_polynomial {K U V W : Type*} [CommRing K]
    (d e : ℕ) (A : U → Polynomial K) (B : V → Polynomial K)
    (C : W → Polynomial K →ₗ[K] K)
    (hA : ∀ u, (A u).natDegree ≤ d) (hB : ∀ v, (B v).natDegree ≤ e) :
    FiniteTensorRestriction (finiteConvolutionTensor K d e)
      (fun u v w => C w (A u*B v)) := by
  refine ⟨fun x u => (A u).coeff x.val, fun y v => (B v).coeff y.val,
    fun z w => C w (Polynomial.X^z.val), ?_⟩
  intro u v w
  dsimp only
  calc
    _ = ∑ x : Fin (d+1), ∑ y : Fin (e+1),
        (A u).coeff x.val * (B v).coeff y.val * C w (Polynomial.X^(x.val+y.val)) := by
      conv_lhs =>
        rw [finiteConvolution_monomial_expansion d (A u) (hA u),
          finiteConvolution_monomial_expansion e (B v) (hB v)]
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      have hp : Polynomial.C ((A u).coeff x.val)*Polynomial.X^x.val *
          (Polynomial.C ((B v).coeff y.val)*Polynomial.X^y.val) =
          ((A u).coeff x.val * (B v).coeff y.val) • (Polynomial.X^(x.val+y.val)) := by
        rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul, pow_add]
        ring
      rw [hp,map_smul,smul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      let z : Fin (d+e+1) := ⟨x.val+y.val, by
        have hx := x.isLt
        have hy := y.isLt
        omega⟩
      rw [Fintype.sum_eq_single z]
      · simp [finiteConvolutionTensor,z]
      · intro w' hw'
        have hne : x.val+y.val ≠ w'.val := fun h => hw' (Fin.ext h.symm)
        simp [finiteConvolutionTensor,hne]

/-- The evaluation basis block for a root label and block index fits
inside the corresponding enlarged convolution input. -/
theorem convolutionReplication_encoded_degree {K : Type*} [Field K]
    (m r : ℕ) (hm : 0 < m) (α : Fin m → K) (hα : Function.Injective α)
    (i : Fin m) (a : Fin (r+1)) (t : K) :
    let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
    (t • (Lagrange.basis Finset.univ α i * P^a.val)).natDegree ≤ m*(r+1)-1 := by
  let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
  have hP : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C
  have hbas : (Lagrange.basis Finset.univ α i).natDegree = m-1 := by
    simpa using Lagrange.natDegree_basis hα.injOn (Finset.mem_univ i)
  have ha : a.val ≤ r := Nat.le_of_lt_succ a.isLt
  have hm' := Nat.mul_le_mul_left m ha
  calc
    _ ≤ (Lagrange.basis Finset.univ α i * P^a.val).natDegree := by
      rw [Polynomial.smul_eq_C_mul]
      exact Polynomial.natDegree_C_mul_le _ _
    _ ≤ (Lagrange.basis Finset.univ α i).natDegree + (P^a.val).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ m*(r+1)-1 := by
      rw [hbas,Polynomial.natDegree_pow,hP,Nat.mul_succ,mul_comm a.val m]
      omega

/-- Evaluating two interpolation basis elements at a common root
selects exactly the matching copy label. -/
theorem convolutionReplication_basis_remainder_eval {K : Type*} [Field K]
    (m : ℕ) (α : Fin m → K) (hα : Function.Injective α)
    (hroot : ∀ i, α i^m = 1) (i j k : Fin m) :
    (((Lagrange.basis Finset.univ α i)*(Lagrange.basis Finset.univ α j)) %ₘ
      ((Polynomial.X : Polynomial K)^m-Polynomial.C 1)).eval (α k) =
      if i = k ∧ j = k then 1 else 0 := by
  rw [convolutionReplication_eval _ _ _ _ (hroot k)]
  have hb (l : Fin m) : (Lagrange.basis Finset.univ α l).eval (α k) =
      if l = k then 1 else 0 := by
    by_cases h : l = k
    · subst l
      simpa using Lagrange.eval_basis_self hα.injOn (Finset.mem_univ k)
    · rw [if_neg h]
      exact Lagrange.eval_basis_of_ne h (Finset.mem_univ _)
  rw [hb i,hb j]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi,hj]

/-- The polynomial coefficient for replication separates the
no-carry and carry evaluations. -/
noncomputable def convolutionReplicationCoeff {K : Type*} [Field K] (m : ℕ)
    (α : Fin m → K) (i j k : Fin m) (a b n : ℕ) : Polynomial K :=
  let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
  let F := Lagrange.basis Finset.univ α i * Lagrange.basis Finset.univ α j
  if n = a+b then Polynomial.C ((F %ₘ P).eval (α k))
  else if n = a+b+1 then Polynomial.X*Polynomial.C ((F /ₘ P).eval (α k)) else 0

/-- At nonzero parameters the replication polynomial is a finite
restriction of the enlarged convolution. -/
theorem convolutionReplication_restrict {K : Type*} [Field K]
    (m r s : ℕ) (hm : 0 < m) (α : Fin m → K) (hα : Function.Injective α)
    (t : K) (ht : t ≠ 0) :
    FiniteTensorRestriction (finiteConvolutionTensor K (m*(r+1)-1) (m*(s+1)-1))
      (fun (x : Fin m × Fin (r+1)) (y : Fin m × Fin (s+1)) (z : Fin m × Fin (r+s+1)) =>
        (convolutionReplicationCoeff m α x.1 y.1 z.1 x.2.val y.2.val z.2.val).eval t) := by
  let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
  let hp : P.Monic := Polynomial.monic_X_pow_sub_C _ hm.ne'
  let B (i : Fin m) := Lagrange.basis Finset.univ α i
  let encode (n : ℕ) (x : Fin m × Fin (n+1)) := t^(-(x.2.val : ℤ)) • (B x.1 * P^x.2.val)
  let evalMap (k : Fin m) : Polynomial K →ₗ[K] K :=
    { toFun := fun f => f.eval (α k)
      map_add' := fun f g => Polynomial.eval_add
      map_smul' := fun a f => by simp [Polynomial.smul_eq_C_mul] }
  let decode (z : Fin m × Fin (r+s+1)) : Polynomial K →ₗ[K] K :=
    t^(z.2.val : ℤ) • ((evalMap z.1).comp (convolutionBlockDecoder P hp z.2.val))
  have hr := finiteConvolution_restrict_polynomial _ _ (encode r) (encode s) decode
    (fun x => convolutionReplication_encoded_degree m r hm α hα x.1 x.2 _)
    (fun x => convolutionReplication_encoded_degree m s hm α hα x.1 x.2 _)
  have he : (fun (x : Fin m × Fin (r+1)) (y : Fin m × Fin (s+1)) (z : Fin m × Fin (r+s+1)) =>
      (convolutionReplicationCoeff m α x.1 y.1 z.1 x.2.val y.2.val z.2.val).eval t) =
      (fun x y z => decode z (encode r x * encode s y)) := by
    funext x y z
    have hb (i : Fin m) : (B i).natDegree < m := by
      dsimp only [B]
      rw [Lagrange.natDegree_basis hα.injOn (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
      omega
    have h := congrArg (evalMap z.1)
      (convolutionReplication_decoded m hm (B x.1) (B y.1) (hb x.1) (hb y.1)
        t ht x.2.val y.2.val z.2.val)
    rw [map_smul,map_add] at h
    change _ = t^(z.2.val : ℤ) * evalMap z.1 (convolutionBlockDecoder P hp z.2.val
      (encode r x * encode s y))
    rw [← smul_eq_mul,h]
    by_cases h₀ : z.2.val = x.2.val+y.2.val
    · simp [convolutionReplicationCoeff,h₀,B,evalMap]
    · by_cases h₁ : z.2.val = x.2.val+y.2.val+1
      · simp [convolutionReplicationCoeff,h₁,B,evalMap,Polynomial.smul_eq_C_mul]
        exact mul_comm _ _
      · simp [convolutionReplicationCoeff,h₀,h₁,evalMap]
  rwa [he]

/-- Replication forces linear growth of the convolution character
when both input lengths are enlarged by the same positive factor. -/
theorem convolutionReplication_character {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K) (m r s : ℕ) (hm : 0 < m)
    (α : Fin m → K) (hα : Function.Injective α) (hroot : ∀ i, α i^m = 1) :
    (m : ℝ)*χ.value (finiteConvolutionTensor K r s) ≤
      χ.value (finiteConvolutionTensor K (m*(r+1)-1) (m*(s+1)-1)) := by
  let P (x : Fin m × Fin (r+1)) (y : Fin m × Fin (s+1)) (z : Fin m × Fin (r+s+1)) :=
    convolutionReplicationCoeff m α x.1 y.1 z.1 x.2.val y.2.val z.2.val
  have hd (x : Fin m × Fin (r+1)) (y : Fin m × Fin (s+1)) (z : Fin m × Fin (r+s+1)) :
      (P x y z).natDegree ≤ 1 := by
    dsimp only [P,convolutionReplicationCoeff]
    split_ifs
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_C,add_zero]
        exact Polynomial.natDegree_X_le)
    · simp
  have h := χ.degeneration_le _ P 1 hd (convolutionReplication_restrict m r s hm α hα)
  have he : (fun x y z => (P x y z).eval 0) =
      finiteTensorCopies (L := Fin m) (finiteConvolutionTensor K r s) := by
    funext x y z
    have hbase := convolutionReplication_basis_remainder_eval m α hα hroot x.1 y.1 z.1
    by_cases h₀ : z.2.val = x.2.val+y.2.val
    · simp only [P,convolutionReplicationCoeff,if_pos h₀,Polynomial.eval_C,hbase,
        finiteTensorCopies,finiteConvolutionTensor,if_pos h₀.symm]
      by_cases hx : x.1 = z.1 <;> by_cases hy : y.1 = z.1 <;> simp [hx,hy] <;> exact Ne.symm hy
    · have h₀' : x.2.val+y.2.val ≠ z.2.val := Ne.symm h₀
      by_cases h₁ : z.2.val = x.2.val+y.2.val+1 <;>
        simp [P,convolutionReplicationCoeff,finiteTensorCopies,finiteConvolutionTensor,h₀,h₀',h₁]
  rwa [he,χ.copies,Fintype.card_fin] at h

/-- Rounding a scaled nonnegative length down changes the normalized
length by at most the reciprocal of the scale. -/
theorem scaled_floor_tendsto (x : ℝ) (hx : 0 ≤ x) :
    Filter.Tendsto (fun n : ℕ => (⌊(n : ℝ)*x⌋₊ : ℝ)/(n : ℝ))
      Filter.atTop (nhds x) := by
  have hinv : Filter.Tendsto (fun n : ℕ => 1/(n : ℝ)) Filter.atTop (nhds 0) := by
    rw [show (fun n : ℕ => 1/(n : ℝ)) = (fun t : ℝ => t⁻¹) ∘ (fun n : ℕ => (n : ℝ)) from
      funext fun _ => one_div _]
    exact (tendsto_inv_atTop_zero : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0)).comp
      tendsto_natCast_atTop_atTop
  have hlo : Filter.Tendsto (fun n : ℕ => x-1/(n : ℝ)) Filter.atTop (nhds x) := by
    simpa only [sub_zero] using hinv.const_sub x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply (le_div_iff₀ hn').2
    rw [sub_mul,div_mul_cancel₀ _ hn'.ne']
    linarith only [Nat.lt_floor_add_one ((n : ℝ)*x)]
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀ hn').2 (by
      rw [mul_comm x]
      exact Nat.floor_le (mul_nonneg hn'.le hx))

/-- Normalized convolution values on the integer grid. -/
noncomputable def scaledConvolutionSample (F : ℕ → ℕ → ℝ) (x y : ℝ) (n : ℕ) : ℝ :=
  F ⌊(n : ℝ)*x⌋₊ ⌊(n : ℝ)*y⌋₊ / (n : ℝ)

noncomputable def scaledConvolutionProfile (F : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ :=
  sSup (Set.range (scaledConvolutionSample F x y))

/-- Monotonicity and integer replication propagate each finite-scale
lower bound to all sufficiently large scales. -/
theorem scaledConvolution_tendsto (F : ℕ → ℕ → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hupper : ∀ a b, F a b ≤ (a : ℝ)+b)
    (hmono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (hrep : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Filter.Tendsto (scaledConvolutionSample F x y) Filter.atTop
      (nhds (scaledConvolutionProfile F x y)) := by
  let A := scaledConvolutionSample F x y
  have hbd : BddAbove (Set.range A) := by
    refine ⟨x+y,?_⟩
    rintro _ ⟨n,rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [A,scaledConvolutionSample] using add_nonneg hx hy
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    change F _ _ / (n : ℝ) ≤ x+y
    apply (div_le_iff₀ hn').2
    apply (hupper _ _).trans
    linarith only [Nat.floor_le (mul_nonneg hn'.le hx), Nat.floor_le (mul_nonneg hn'.le hy)]
  apply tendsto_order.2
  constructor
  · intro z hz
    obtain ⟨_,⟨m,rfl⟩,hm⟩ := exists_lt_of_lt_csSup (Set.range_nonempty A) hz
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · have hz' : z < 0 := by simpa [A,scaledConvolutionSample] using hm
      exact Filter.Eventually.of_forall fun n => hz'.trans_le (div_nonneg (hnn _ _) (by positivity))
    let f := F ⌊(m : ℝ)*x⌋₊ ⌊(m : ℝ)*y⌋₊
    have hquot : Filter.Tendsto (fun n : ℕ => ((n/m : ℕ) : ℝ)/(n : ℝ)) Filter.atTop
        (nhds (1/(m : ℝ))) := by
      simpa only [mul_one_div,Nat.floor_div_natCast,Nat.floor_natCast] using
        scaled_floor_tendsto (1/(m : ℝ)) (by positivity)
    have hlim : Filter.Tendsto (fun n : ℕ => ((n/m : ℕ) : ℝ)*f/(n : ℝ)) Filter.atTop (nhds (A m)) := by
      simpa [A,scaledConvolutionSample,f,div_eq_mul_inv,mul_left_comm,mul_assoc,mul_comm] using
        hquot.mul_const f
    filter_upwards [hlim.eventually (eventually_gt_nhds hm)] with n hn
    apply hn.trans_le
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hcompare (u : ℝ) (hu : 0 ≤ u) :
        (n/m)*⌊(m : ℝ)*u⌋₊ ≤ ⌊(n : ℝ)*u⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_mul]
      calc
        _ ≤ ((n/m : ℕ) : ℝ)*((m : ℝ)*u) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg (by positivity) hu)) (by positivity)
        _ = (((n/m)*m : ℕ) : ℝ)*u := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self n m) hu
    exact (hrep (n/m) _ _).trans (hmono _ _ _ _ (hcompare x hx) (hcompare y hy))
  · intro z hz
    exact Filter.Eventually.of_forall fun n => (le_csSup hbd ⟨n,rfl⟩).trans_lt hz

/-- The normalized profile is homogeneous under positive integer
scaling, by restricting its defining limit to a subsequence. -/
theorem scaledConvolutionProfile_nat_scale (F : ℕ → ℕ → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hupper : ∀ a b, F a b ≤ (a : ℝ)+b)
    (hmono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (hrep : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) (hk : 0 < k) :
    scaledConvolutionProfile F ((k : ℝ)*x) ((k : ℝ)*y) =
      (k : ℝ)*scaledConvolutionProfile F x y := by
  have hsub : Filter.Tendsto (fun n : ℕ => n*k) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (g := fun n : ℕ => n*k) _ Filter.tendsto_id
    intro n
    exact Nat.le_mul_of_pos_right n hk
  have h := (scaledConvolution_tendsto F hnn hupper hmono hrep x y hx hy).comp hsub
  apply tendsto_nhds_unique
    (scaledConvolution_tendsto F hnn hupper hmono hrep _ _ (by positivity) (by positivity))
  apply (h.const_mul (k : ℝ)).congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [Function.comp_apply,scaledConvolutionSample,Nat.cast_mul,mul_assoc]
  field_simp [hn',hk']

/-- Coordinatewise monotonicity passes to the limiting profile. -/
theorem scaledConvolutionProfile_mono (F : ℕ → ℕ → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hupper : ∀ a b, F a b ≤ (a : ℝ)+b)
    (hmono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (hrep : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b))
    {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxu : x ≤ u) (hyv : y ≤ v) :
    scaledConvolutionProfile F x y ≤ scaledConvolutionProfile F u v := by
  apply le_of_tendsto_of_tendsto'
    (scaledConvolution_tendsto F hnn hupper hmono hrep x y hx hy)
    (scaledConvolution_tendsto F hnn hupper hmono hrep u v (hx.trans hxu) (hy.trans hyv))
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply hmono
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left hxu (by positivity))
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left hyv (by positivity))

/-- Positive rational scaling follows by clearing the denominator
with integer homogeneity. -/
theorem scaledConvolutionProfile_rat_scale (F : ℕ → ℕ → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hupper : ∀ a b, F a b ≤ (a : ℝ)+b)
    (hmono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (hrep : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (q : ℚ) (hq : 0 < q) :
    scaledConvolutionProfile F ((q : ℝ)*x) ((q : ℝ)*y) =
      (q : ℝ)*scaledConvolutionProfile F x y := by
  let a := q.num.toNat
  let b := q.den
  have ha : 0 < a := by
    have hp := Rat.num_pos.mpr hq
    dsimp [a]
    omega
  have hb : 0 < b := q.den_pos
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have he : (b : ℝ)*(q : ℝ) = a := by
    rw [Rat.cast_def]
    have hcast : (a : ℝ) = (q.num : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (Rat.num_pos.mpr hq).le)
    rw [hcast, mul_comm, div_mul_cancel₀ _ (show (q.den : ℝ) ≠ 0 from hb'.ne')]
  have h₁ := scaledConvolutionProfile_nat_scale F hnn hupper hmono hrep
    ((q : ℝ)*x) ((q : ℝ)*y) (mul_nonneg hq'.le hx) (mul_nonneg hq'.le hy) b hb
  have h₂ := scaledConvolutionProfile_nat_scale F hnn hupper hmono hrep x y hx hy a ha
  rw [← mul_assoc, he, ← mul_assoc, he,h₂] at h₁
  apply mul_left_cancel₀ hb'.ne'
  rw [← mul_assoc, he]
  exact h₁.symm

/-- Monotonicity and density of the positive rationals extend
homogeneity to positive real scales. -/
theorem scaledConvolutionProfile_real_scale (F : ℕ → ℕ → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hupper : ∀ a b, F a b ≤ (a : ℝ)+b)
    (hmono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (hrep : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℝ) (ht : 0 < t) :
    scaledConvolutionProfile F (t*x) (t*y) = t*scaledConvolutionProfile F x y := by
  let G := scaledConvolutionProfile F
  have compare (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) : G (u*x) (u*y) ≤ G (v*x) (v*y) :=
    scaledConvolutionProfile_mono F hnn hupper hmono hrep
      (mul_nonneg hu.le hx) (mul_nonneg hu.le hy)
      (mul_le_mul_of_nonneg_right huv hx) (mul_le_mul_of_nonneg_right huv hy)
  have hscale (q : ℚ) (hq : 0 < q) : G ((q : ℝ)*x) ((q : ℝ)*y) = (q : ℝ)*G x y :=
    scaledConvolutionProfile_rat_scale F hnn hupper hmono hrep x y hx hy q hq
  apply le_antisymm
  · obtain ⟨q,_,hqt,hq⟩ := Real.exists_seq_rat_strictAnti_tendsto t
    apply ge_of_tendsto (hq.mul_const (G x y))
    apply Filter.Eventually.of_forall
    intro n
    have hn := ht.trans (hqt n)
    rw [← hscale (q n) (by exact_mod_cast hn)]
    exact compare t (q n) ht (hqt n).le
  · obtain ⟨q,_,hqt,hq⟩ := Real.exists_seq_rat_strictMono_tendsto t
    apply le_of_tendsto (hq.mul_const (G x y))
    filter_upwards [hq.eventually (eventually_gt_nhds ht)] with n hn
    rw [← hscale (q n) (by exact_mod_cast hn)]
    exact compare (q n) t hn (hqt n).le

/-- The profile is continuous on the positive quadrant. Comparing
ratios of the two coordinates gives a squeeze by homogeneous scalings. -/
theorem scaledConvolutionProfile_continuousAt (F : ℕ → ℕ → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hupper : ∀ a b, F a b ≤ (a : ℝ)+b)
    (hmono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (hrep : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b))
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ContinuousAt (fun z : ℝ × ℝ => scaledConvolutionProfile F z.1 z.2) (x,y) := by
  let G := scaledConvolutionProfile F
  let lo (z : ℝ × ℝ) := min (z.1/x) (z.2/y)
  let hi (z : ℝ × ℝ) := max (z.1/x) (z.2/y)
  have hX : Filter.Tendsto (fun z : ℝ × ℝ => z.1/x) (nhds (x,y)) (nhds 1) := by
    simpa only [div_self hx.ne'] using (continuousAt_fst : ContinuousAt (fun z : ℝ × ℝ => z.1) (x,y)).tendsto.div_const x
  have hY : Filter.Tendsto (fun z : ℝ × ℝ => z.2/y) (nhds (x,y)) (nhds 1) := by
    simpa only [div_self hy.ne'] using (continuousAt_snd : ContinuousAt (fun z : ℝ × ℝ => z.2) (x,y)).tendsto.div_const y
  have hlo : Filter.Tendsto lo (nhds (x,y)) (nhds 1) := by simpa [lo] using hX.min hY
  have hhi : Filter.Tendsto hi (nhds (x,y)) (nhds 1) := by simpa [hi] using hX.max hY
  have limits (f : ℝ × ℝ → ℝ) (h : Filter.Tendsto f (nhds (x,y)) (nhds 1)) :
      Filter.Tendsto (fun z => f z*G x y) (nhds (x,y)) (nhds (G x y)) := by
    simpa only [one_mul] using h.mul_const (G x y)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (limits lo hlo) (limits hi hhi)
  · filter_upwards [hlo.eventually (eventually_gt_nhds zero_lt_one)] with z hz
    change 0 < lo z at hz
    have h₁ : lo z*x ≤ z.1 := (le_div_iff₀ hx).1 (min_le_left _ _)
    have h₂ : lo z*y ≤ z.2 := (le_div_iff₀ hy).1 (min_le_right _ _)
    rw [← scaledConvolutionProfile_real_scale F hnn hupper hmono hrep x y hx.le hy.le _ hz]
    exact scaledConvolutionProfile_mono F hnn hupper hmono hrep
      (mul_nonneg hz.le hx.le) (mul_nonneg hz.le hy.le) h₁ h₂
  · filter_upwards [hlo.eventually (eventually_gt_nhds zero_lt_one)] with z hz
    change 0 < lo z at hz
    have h₁ : z.1 ≤ hi z*x := (div_le_iff₀ hx).1 (le_max_left _ _)
    have h₂ : z.2 ≤ hi z*y := (div_le_iff₀ hy).1 (le_max_right _ _)
    have hh : 0 < hi z := hz.trans_le ((min_le_left _ _).trans (le_max_left _ _))
    have hz₁ : 0 ≤ z.1 := (mul_nonneg hz.le hx.le).trans ((le_div_iff₀ hx).1 (min_le_left _ _))
    have hz₂ : 0 ≤ z.2 := (mul_nonneg hz.le hy.le).trans ((le_div_iff₀ hy).1 (min_le_right _ _))
    rw [← scaledConvolutionProfile_real_scale F hnn hupper hmono hrep x y hx.le hy.le _ hh]
    exact scaledConvolutionProfile_mono F hnn hupper hmono hrep hz₁ hz₂ h₁ h₂

/-- The finite convolution estimates needed to pass to the
homogeneous profile. Lengths are actual dimensions, including zero. -/
structure ConvolutionGridLaws (F : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ F a b
  upper : ∀ a b, F a b ≤ (a : ℝ)+b
  monotone : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d
  replicate : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b)

theorem ConvolutionGridLaws.power_tendsto {F : ℕ → ℕ → ℝ} (hF : ConvolutionGridLaws F)
    (x y q : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q) :
    Filter.Tendsto (fun n : ℕ => (scaledConvolutionSample F x y n)^q) Filter.atTop
      (nhds ((scaledConvolutionProfile F x y)^q)) :=
  (scaledConvolution_tendsto F hF.nonneg hF.upper hF.monotone hF.replicate x y hx hy).rpow_const
    (Or.inr hq)

theorem scaledFloor_eventually_pos (x : ℝ) (hx : 0 < x) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < ⌊(n : ℝ)*x⌋₊ := by
  filter_upwards [(scaled_floor_tendsto x hx.le).eventually (eventually_gt_nhds hx)]
    with n hn
  have hh := (div_pos_iff.mp hn).resolve_right (fun h => not_lt_of_ge (Nat.cast_nonneg n) h.2)
  exact_mod_cast hh.1

/-- The finite tripling estimate passes to real lengths. Flooring
the enlarged target leaves room for the tripled rounded source. -/
theorem scaledConvolutionProfile_tripling {F G : ℕ → ℕ → ℝ}
    (hF : ConvolutionGridLaws F) (hG : ConvolutionGridLaws G)
    (q : ℝ) (hq : 0 ≤ q)
    (htrip : ∀ a b : ℕ, 0 < a → 0 < b →
      2*(F a b)^q+(G a b)^q ≤ (F a (3*b+a))^q)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    2*(scaledConvolutionProfile F x y)^q+(scaledConvolutionProfile G x y)^q ≤
      (scaledConvolutionProfile F x (3*y+x))^q := by
  apply le_of_tendsto_of_tendsto_of_frequently
    (((hF.power_tendsto x y q hx.le hy.le hq).const_mul 2).add
      (hG.power_tendsto x y q hx.le hy.le hq))
    (hF.power_tendsto x (3*y+x) q hx.le (by positivity) hq)
  apply Filter.Eventually.frequently
  filter_upwards [scaledFloor_eventually_pos x hx, scaledFloor_eventually_pos y hy]
    with n ha hb
  let a := ⌊(n : ℝ)*x⌋₊
  let b := ⌊(n : ℝ)*y⌋₊
  let c := ⌊(n : ℝ)*(3*y+x)⌋₊
  have hc : 3*b+a ≤ c := by
    apply Nat.le_floor
    push_cast
    have hn : 0 ≤ (n : ℝ) := by positivity
    have ha' : (a : ℝ) ≤ (n : ℝ)*x := Nat.floor_le (mul_nonneg hn hx.le)
    have hb' : (b : ℝ) ≤ (n : ℝ)*y := Nat.floor_le (mul_nonneg hn hy.le)
    linarith only [ha',hb']
  have h := (htrip a b ha hb).trans
    (Real.rpow_le_rpow (hF.nonneg _ _) (hF.monotone a _ a c le_rfl hc) hq)
  change 2*(F a b/(n : ℝ))^q+(G a b/(n : ℝ))^q ≤ (F a c/(n : ℝ))^q
  rw [Real.div_rpow (hF.nonneg _ _) (by positivity),
    Real.div_rpow (hG.nonneg _ _) (by positivity),Real.div_rpow (hF.nonneg _ _) (by positivity)]
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right h (Real.rpow_nonneg (by positivity) _)

/-- Adjacent midpoint inequalities give the midpoint inequality
for any pair of positive integer endpoints with an integer midpoint. -/
theorem discrete_midpoint_of_adjacent (H : ℕ → ℝ)
    (h : ∀ n : ℕ, 0 < n → H n+H (n+2) ≤ 2*H (n+1))
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hm : a+b = 2*c) :
    H a+H b ≤ 2*H c := by
  let Δ (j : ℕ) := H (j+2)-H (j+1)
  have hd : Antitone Δ := by
    apply antitone_nat_of_succ_le
    intro j
    have hh := h (j+1) (by omega)
    dsimp only [Δ]
    linarith only [hh]
  have step (u v k : ℕ) (hu : 0 < u) (huv : u ≤ v) :
      H (v+k)-H v ≤ H (u+k)-H u := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hd (show u+k-1 ≤ v+k-1 by omega)
      have eu : u+k-1+1 = u+k := by omega
      have ev : v+k-1+1 = v+k := by omega
      have eu' : u+k-1+2 = u+(k+1) := by omega
      have ev' : v+k-1+2 = v+(k+1) := by omega
      dsimp only [Δ] at hs
      rw [eu',ev',eu,ev] at hs
      linarith only [hs,ih]
  rcases le_total a b with hab | hba
  · have hu : a ≤ c := by omega
    have h₁ : a+(c-a) = c := by omega
    have h₂ : c+(c-a) = b := by omega
    have hh := step a c (c-a) ha hu
    rw [h₁,h₂] at hh
    linarith only [hh]
  · have hu : b ≤ c := by omega
    have h₁ : b+(c-b) = c := by omega
    have h₂ : c+(c-b) = a := by omega
    have hh := step b c (c-b) hb hu
    rw [h₁,h₂] at hh
    linarith only [hh]

/-- Doubling the scale aligns rounded endpoint lengths on an even
grid. Replication recovers their values, and the integer midpoint
stays below the rounded real midpoint. -/
theorem scaledConvolutionProfile_midpoint {F : ℕ → ℕ → ℝ}
    (hF : ConvolutionGridLaws F) (q : ℝ) (hq : 0 ≤ q)
    (hmid : ∀ a b : ℕ, 0 < a → 0 < b →
      (F a b)^q+(F a (b+2))^q ≤ 2*(F a (b+1))^q)
    (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (scaledConvolutionProfile F x y)^q+(scaledConvolutionProfile F x z)^q ≤
      2*(scaledConvolutionProfile F x ((y+z)/2))^q := by
  have hsub : Filter.Tendsto (fun n : ℕ => 2*n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) Filter.tendsto_id
  apply le_of_tendsto_of_tendsto_of_frequently
    ((hF.power_tendsto x y q hx.le hy.le hq).add (hF.power_tendsto x z q hx.le hz.le hq))
    (((hF.power_tendsto x ((y+z)/2) q hx.le (by positivity) hq).comp hsub).const_mul 2)
  apply Filter.Eventually.frequently
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ), scaledFloor_eventually_pos x hx,
    scaledFloor_eventually_pos y hy,scaledFloor_eventually_pos z hz] with n hn ha hb hc
  let a := ⌊(n : ℝ)*x⌋₊
  let b := ⌊(n : ℝ)*y⌋₊
  let c := ⌊(n : ℝ)*z⌋₊
  let A := ⌊((2*n : ℕ) : ℝ)*x⌋₊
  let B := ⌊((2*n : ℕ) : ℝ)*((y+z)/2)⌋₊
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have h2N : 0 < ((2*n : ℕ) : ℝ) := by positivity
  have hA : 2*a ≤ A := by
    apply Nat.le_floor
    push_cast
    linarith only [Nat.floor_le (mul_nonneg hN.le hx.le)]
  have hB : b+c ≤ B := by
    apply Nat.le_floor
    push_cast
    linarith only [Nat.floor_le (mul_nonneg hN.le hy.le),Nat.floor_le (mul_nonneg hN.le hz.le)]
  have hApos : 0 < A := (show 0 < 2*a by omega).trans_le hA
  have hlow (j : ℕ) : (F a j/(n : ℝ))^q ≤ (F A (2*j)/((2*n : ℕ) : ℝ))^q := by
    apply Real.rpow_le_rpow (div_nonneg (hF.nonneg _ _) hN.le) _ hq
    calc
      _ = (2*F a j)/((2*n : ℕ) : ℝ) := by push_cast; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        ((hF.replicate 2 a j).trans (hF.monotone _ _ _ _ hA le_rfl)) h2N.le
  have hi := discrete_midpoint_of_adjacent (fun j => (F A j)^q) (fun j hj => hmid A j hApos hj)
    (2*b) (2*c) (b+c) (by omega) (by omega) (by omega)
  have hi' := hi.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hF.nonneg _ _) (hF.monotone A _ A _ le_rfl hB) hq) (by norm_num))
  change (F a b/(n : ℝ))^q+(F a c/(n : ℝ))^q ≤
    2*(F A B/((2*n : ℕ) : ℝ))^q
  refine (add_le_add (hlow b) (hlow c)).trans ?_
  simp only [Real.div_rpow (hF.nonneg _ _) h2N.le, ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi' (Real.rpow_nonneg h2N.le _)

theorem finiteConvolutionTensor_restrict_lengths {K : Type} [CommSemiring K]
    {r s u v : ℕ} (hr : r ≤ u) (hs : s ≤ v) :
    FiniteTensorRestriction (finiteConvolutionTensor K u v)
      (finiteConvolutionTensor K r s) := by
  change FiniteTensorRestriction (finiteConvolutionTensor K u v) (fun (x : Fin (r+1)) (y : Fin (s+1)) (z : Fin (r+s+1)) => if x.val+y.val = z.val then 1 else 0)
  simpa [finiteConvolutionTensor] using
    (finiteTensor_restrict_reindex_scale (finiteConvolutionTensor K u v)
      (Fin.castLE (Nat.succ_le_succ hr)) (Fin.castLE (Nat.succ_le_succ hs))
      (Fin.castLE (Nat.succ_le_succ (Nat.add_le_add hr hs)))
      (fun _ => 1) (fun _ => 1) (fun _ => 1))

/-- Extend the character's convolution values to lengths with an empty input. -/
noncomputable def convolutionCharacterGrid {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) : ℕ → ℕ → ℝ
  | r+1, s+1 => χ.value (finiteConvolutionTensor K r s)
  | _, _ => 0

theorem convolutionCharacterGrid_nonneg {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) (a b : ℕ) :
    0 ≤ convolutionCharacterGrid χ a b := by
  cases a <;> cases b <;> simp [convolutionCharacterGrid, χ.nonneg]

theorem convolutionCharacterGrid_mono {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) :
    convolutionCharacterGrid χ a b ≤ convolutionCharacterGrid χ c d := by
  cases a with
  | zero => exact convolutionCharacterGrid_nonneg χ c d
  | succ a =>
    cases b with
    | zero => exact convolutionCharacterGrid_nonneg χ c d
    | succ b =>
      cases c with
      | zero => omega
      | succ c =>
        cases d with
        | zero => omega
        | succ d =>
          exact χ.monotone (finiteConvolutionTensor_restrict_lengths
            (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

theorem convolutionCharacterGrid_replicate {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K)
    (roots : ∀ m : ℕ, 0 < m → ∃ α : Fin m → K, Function.Injective α ∧ ∀ i, α i^m = 1)
    (m a b : ℕ) :
    (m : ℝ) * convolutionCharacterGrid χ a b ≤ convolutionCharacterGrid χ (m*a) (m*b) := by
  by_cases hm : m = 0
  · subst m
    simp [convolutionCharacterGrid]
  cases a with
  | zero => simp [convolutionCharacterGrid]
  | succ a =>
    cases b with
    | zero => simp [convolutionCharacterGrid]
    | succ b =>
      have hm' := Nat.pos_of_ne_zero hm
      obtain ⟨α,hα,hroot⟩ := roots m hm'
      have ha : (m*(a+1)-1)+1 = m*(a+1) :=
        Nat.sub_add_cancel (Nat.mul_pos hm' (Nat.succ_pos a))
      have hb : (m*(b+1)-1)+1 = m*(b+1) :=
        Nat.sub_add_cancel (Nat.mul_pos hm' (Nat.succ_pos b))
      rw [← ha, ← hb]
      exact convolutionReplication_character χ m a b hm' α hα hroot

theorem convolutionCharacter_upper {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K) (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1)
    (r s : ℕ) :
    χ.value (finiteConvolutionTensor K r s) ≤ (r : ℝ)+s+1 := by
  let T := fun _ _ _ : Unit => (1 : K)
  have hd : (r+1)+(s+1)-1 = r+s+1 := by omega
  obtain ⟨X,Y,Z,h⟩ := convolutionTensor_rank_upper_field K (r+1) (s+1)
  have hR : FiniteTensorRestriction (finiteTensorCopies (L := Fin ((r+1)+(s+1)-1)) T)
      (fun (i : Fin (r+1)) (j : Fin (s+1)) (k : Fin ((r+1)+(s+1)-1)) =>
        if i.val+j.val = k.val then (1 : K) else 0) := by
    refine ⟨fun t i => X t.1 i, fun t j => Y t.1 j, fun t k => Z t.1 k, ?_⟩
    intro i j k
    dsimp only
    rw [← h i j k]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, finiteTensorCopies, T]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.sum_eq_single x]
    · rw [Fintype.sum_eq_single x]
      · simp [mul_comm, mul_left_comm]
      · intro z hz
        simp [Ne.symm hz]
    · intro y hy
      simp [Ne.symm hy]
  have hle := χ.monotone hR
  rw [χ.copies,Fintype.card_fin,show χ.value T = 1 from hunit,mul_one] at hle
  rw [hd] at hle
  push_cast at hle
  exact hle

theorem convolutionCharacterGrid_laws {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K)
    (roots : ∀ m : ℕ, 0 < m → ∃ α : Fin m → K, Function.Injective α ∧ ∀ i, α i^m = 1)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1) :
    ConvolutionGridLaws (convolutionCharacterGrid χ) where
  nonneg := convolutionCharacterGrid_nonneg χ
  monotone := fun _ _ _ _ => convolutionCharacterGrid_mono χ
  replicate := convolutionCharacterGrid_replicate χ roots
  upper a b := by
    cases a with
    | zero => simp [convolutionCharacterGrid]
    | succ a =>
      cases b with
      | zero => simp [convolutionCharacterGrid, add_nonneg]
      | succ b =>
        simp only [convolutionCharacterGrid, Nat.cast_succ]
        linarith [convolutionCharacter_upper χ hunit a b]

theorem convolutionCharacterGrid_laws_complex (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1) :
    ConvolutionGridLaws (convolutionCharacterGrid χ) := by
  refine convolutionCharacterGrid_laws χ (fun m hm => ?_) hunit
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / m)
  have hp : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  refine ⟨fun i => ζ ^ i.val, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (hp.pow_inj i.isLt j.isLt hij)
  · intro i
    change (ζ ^ i.val) ^ m = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, hp.pow_eq_one, one_pow]

theorem convolutionCharacterProfile_midpoint (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2)
    (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (scaledConvolutionProfile (convolutionCharacterGrid χ) x y)^(1/p) +
      (scaledConvolutionProfile (convolutionCharacterGrid χ) x z)^(1/p) ≤
      2*(scaledConvolutionProfile (convolutionCharacterGrid χ) x ((y+z)/2))^(1/p) := by
  refine scaledConvolutionProfile_midpoint (convolutionCharacterGrid_laws_complex χ hunit)
    (1/p) (by positivity) ?_ x y z hx hy hz
  intro a b ha hb
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have hr (m : ℕ) (hm : 0 < m) : ∃ ζ : ℂ, IsPrimitiveRoot ζ (2*m) :=
        ⟨_, Complex.isPrimitiveRoot_exp (2*m) (by omega)⟩
      have hsub : b+1-1 = b := by omega
      have hvalue := congrArg (fun n => χ.value (finiteConvolutionTensor ℂ a n)) hsub
      have hmid := convolutionTwoSector_midpoint χ hunit hr a (b+1)
        (Nat.succ_pos b) p hp hparam
      change χ.value (finiteConvolutionTensor ℂ a (b+1+1))^(1/p) +
        χ.value (finiteConvolutionTensor ℂ a (b+1-1))^(1/p) ≤ _ at hmid
      rw [hvalue] at hmid
      simpa only [convolutionCharacterGrid] using (add_comm _ _).le.trans hmid

theorem FiniteTensorRestriction.swapLast {K X Y Z U V W : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z]
    {T : X → Y → Z → K} {S : U → V → W → K}
    (h : FiniteTensorRestriction T S) :
    FiniteTensorRestriction (fun x z y => T x y z) (fun u w v => S u v w) := by
  obtain ⟨A,B,C,h⟩ := h
  refine ⟨A,C,B,?_⟩
  intro u w v
  simp only
  rw [h]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  ac_rfl

/-- Precomposition by the exchange of the last two legs preserves the character laws. -/
def FiniteTensorCharacter.swapLast {K : Type} [CommSemiring K]
    (χ : FiniteTensorCharacter K) : FiniteTensorCharacter K where
  value T := χ.value (fun x z y => T x y z)
  nonneg T := χ.nonneg (fun x z y => T x y z)
  monotone h := χ.monotone h.swapLast
  copies := by
    intro X Y Z L _ _ _ _ _ T
    have h := χ.copies (L := L) (fun x z y => T x y z)
    convert h using 2
    funext x z y
    simp only [finiteTensorCopies, and_comm]
  directSum T := by
    have h := χ.directSum (fun l x z y => T l x y z)
    convert h using 2
    funext x z y
    by_cases hy : x.2 = y.1 <;> by_cases hz : y.1 = z.1 <;>
      simp_all [eq_comm]
  tensor T S := χ.tensor (fun x z y => T x y z) (fun u w v => S u v w)
  wordProduct n T := χ.wordProduct n (fun i x z y => T i x y z)
  power T n := χ.power (fun x z y => T x y z) n

theorem convolutionCharacterProfile_tripling (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    2*(scaledConvolutionProfile (convolutionCharacterGrid χ) x y)^(1/p) +
      (scaledConvolutionProfile (convolutionCharacterGrid χ.swapLast) x y)^(1/p) ≤
      (scaledConvolutionProfile (convolutionCharacterGrid χ) x (3*y+x))^(1/p) := by
  refine scaledConvolutionProfile_tripling (convolutionCharacterGrid_laws_complex χ hunit)
    (convolutionCharacterGrid_laws_complex χ.swapLast hunit) (1/p) (by positivity)
    ?_ x y hx hy
  intro a b ha hb
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have hr (m : ℕ) (hm : 0 < m) : ∃ ζ : ℂ, IsPrimitiveRoot ζ (2*m) :=
        ⟨_, Complex.isPrimitiveRoot_exp (2*m) (by omega)⟩
      have htrip := convolutionThreeSector_tripling χ hunit hr a b p hp hparam
      have hmono : convolutionCharacterGrid χ (a+1) ((3*b+a+2)+1) ≤
          convolutionCharacterGrid χ (a+1) (3*(b+1)+(a+1)) :=
        convolutionCharacterGrid_mono χ le_rfl (by omega)
      exact htrip.trans (Real.rpow_le_rpow
        (convolutionCharacterGrid_nonneg χ (a+1) ((3*b+a+2)+1)) hmono (by positivity))

theorem scaledConvolutionProfile_pos {F : ℕ → ℕ → ℝ}
    (hF : ConvolutionGridLaws F) (h₁ : 0 < F 1 1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < scaledConvolutionProfile F x y := by
  have hb : BddAbove (Set.range (scaledConvolutionSample F x y)) := by
    refine ⟨x+y, ?_⟩
    rintro _ ⟨n,rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [scaledConvolutionSample] using add_nonneg hx.le hy.le
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply (div_le_iff₀ hn').2
    apply (hF.upper _ _).trans
    linarith only [Nat.floor_le (mul_nonneg hn'.le hx.le),
      Nat.floor_le (mul_nonneg hn'.le hy.le)]
  have he : ∀ᶠ n : ℕ in Filter.atTop,
      0 < n ∧ 0 < ⌊(n : ℝ)*x⌋₊ ∧ 0 < ⌊(n : ℝ)*y⌋₊ :=
    (Filter.eventually_gt_atTop 0).and
      ((scaledFloor_eventually_pos x hx).and (scaledFloor_eventually_pos y hy))
  obtain ⟨n,hn,ha,hb'⟩ := he.exists
  exact (div_pos (h₁.trans_le (hF.monotone _ _ _ _ ha hb')) (by exact_mod_cast hn)).trans_le
    (le_csSup hb ⟨n,rfl⟩)

theorem convolutionCharacterGrid_one {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1) :
    convolutionCharacterGrid χ 1 1 = 1 := by
  let e := Equiv.ofUnique (Fin 1) Unit
  have h := χ.reindex (fun _ _ _ : Unit => (1 : K)) e e e
  have he : finiteConvolutionTensor K 0 0 = fun _ _ _ => 1 := by
    funext x y z
    change (if x.val+y.val = z.val then (1 : K) else 0) = 1
    have hx := x.isLt
    have hy := y.isLt
    have hz := z.isLt
    rw [if_pos (by omega)]
  change χ.value (finiteConvolutionTensor K 0 0) = 1
  rw [he]
  exact h.trans hunit

noncomputable def convolutionCharacterPoweredProfile (χ : FiniteTensorCharacter ℂ)
    (p x : ℝ) : ℝ :=
  (scaledConvolutionProfile (convolutionCharacterGrid χ) 1 x)^(1/p)

theorem convolutionCharacterProfile_affine (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2) :
    let F := convolutionCharacterPoweredProfile χ p
    let G := convolutionCharacterPoweredProfile χ.swapLast p
    ∃ L c d : ℝ, 0 < L ∧ 0 ≤ c ∧ 0 ≤ d ∧ c+d ≤ 1 ∧
      (∀ x > 0, F x ≤ L*(x+c)) ∧ (∀ x > 0, G x ≤ L*(x+d)) ∧
      (∀ x y, 0 < x → x ≤ y → F x+L*(y-x) ≤ F y) ∧
      (∀ x y, 0 < x → x ≤ y → G x+L*(y-x) ≤ G y) := by
  have hdot : χ.swapLast.value (finiteDotTensor ℂ 2) = χ.value (finiteDotTensor ℂ 2) := by
    change χ.value (fun x z y => finiteDotTensor ℂ 2 x y z) = _
    congr 1
    funext x y z
    simp only [finiteDotTensor, eq_comm]
  have hparam' : p = Real.log (χ.swapLast.value (finiteDotTensor ℂ 2))/Real.log 2 :=
    by rw [hdot]; exact hparam
  have hpos (C : FiniteTensorCharacter ℂ)
      (hu : C.value (fun _ _ _ : Unit => (1 : ℂ)) = 1) (x : ℝ) (hx : 0 < x) :
      0 < scaledConvolutionProfile (convolutionCharacterGrid C) 1 x :=
    scaledConvolutionProfile_pos (convolutionCharacterGrid_laws_complex C hu)
      (by rw [convolutionCharacterGrid_one C hu]; exact one_pos) one_pos hx
  have hmono (C : FiniteTensorCharacter ℂ)
      (hu : C.value (fun _ _ _ : Unit => (1 : ℂ)) = 1) :
      MonotoneOn (convolutionCharacterPoweredProfile C p) (Set.Ioi 0) := by
    intro x hx y _ hxy
    have h := convolutionCharacterGrid_laws_complex C hu
    exact Real.rpow_le_rpow (hpos C hu x hx).le
      (scaledConvolutionProfile_mono _ h.nonneg h.upper h.monotone h.replicate
        zero_le_one hx.le le_rfl hxy) (by positivity)
  have hconc (C : FiniteTensorCharacter ℂ)
      (hu : C.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
      (he : p = Real.log (C.value (finiteDotTensor ℂ 2))/Real.log 2) :
      ConcaveOn ℝ (Set.Ioi 0) (convolutionCharacterPoweredProfile C p) := by
    apply rectangular_concave_of_midpoint _ (hmono C hu)
    intro x y hx hy
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [mul_comm]
    exact convolutionCharacterProfile_midpoint C hu p hp he 1 x y one_pos hx hy
  apply rectangular_concave_profiles_affine _ _
    (hconc χ hunit hparam) (hconc χ.swapLast hunit hparam')
    (hmono χ hunit) (hmono χ.swapLast hunit)
    (fun x hx => Real.rpow_pos_of_pos (hpos χ hunit x hx) _)
    (fun x hx => Real.rpow_pos_of_pos (hpos χ.swapLast hunit x hx) _)
  · intro x hx
    exact convolutionCharacterProfile_tripling χ hunit p hp hparam 1 x one_pos hx
  · intro x hx
    have hgrid : convolutionCharacterGrid χ.swapLast.swapLast = convolutionCharacterGrid χ := by
      funext a b
      cases a <;> cases b <;> rfl
    have h := convolutionCharacterProfile_tripling χ.swapLast hunit p hp hparam' 1 x one_pos hx
    rw [hgrid, add_comm] at h
    exact h

theorem FiniteTensorRestriction.swapFirst {K X Y Z U V W : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z]
    {T : X → Y → Z → K} {S : U → V → W → K}
    (h : FiniteTensorRestriction T S) :
    FiniteTensorRestriction (fun y x z => T x y z) (fun v u w => S u v w) := by
  obtain ⟨A,B,C,h⟩ := h
  refine ⟨B,A,C,?_⟩
  intro v u w
  simp only
  rw [h, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro z _
  ac_rfl

def FiniteTensorCharacter.swapFirst {K : Type} [CommSemiring K]
    (χ : FiniteTensorCharacter K) : FiniteTensorCharacter K where
  value T := χ.value (fun y x z => T x y z)
  nonneg T := χ.nonneg (fun y x z => T x y z)
  monotone h := χ.monotone h.swapFirst
  copies := by
    intro X Y Z L _ _ _ _ _ T
    have h := χ.copies (L := L) (fun y x z => T x y z)
    convert h using 2
    funext y x z
    simp only [finiteTensorCopies]
    by_cases hxy : x.1 = y.1 <;> simp_all [eq_comm]
  directSum := by
    intro X Y Z L _ _ _ _ _ T
    let D (y : Y × L) (x : L × X) (z : L × Z) :=
      if y.2 = x.1 ∧ x.1 = z.1 then T x.1 x.2 y.1 z.2 else 0
    have h := χ.directSum (L := L) (fun l y x z => T l x y z)
    have hre := χ.reindex D (Equiv.prodComm L Y) (Equiv.prodComm X L) (Equiv.refl (L × Z))
    convert hre.trans h using 2
    funext y x z
    change (if x.2 = y.1 ∧ y.1 = z.1 then T y.1 x.1 y.2 z.2 else 0) =
      (if y.1 = x.2 ∧ x.2 = z.1 then T x.2 x.1 y.2 z.2 else 0)
    by_cases hxy : x.2 = y.1
    · simp [hxy]
    · simp [hxy, Ne.symm hxy]
  tensor T S := χ.tensor (fun y x z => T x y z) (fun v u w => S u v w)
  wordProduct n T := χ.wordProduct n (fun i y x z => T i x y z)
  power T n := χ.power (fun y x z => T x y z) n

theorem convolutionCharacterGrid_swapFirst (χ : FiniteTensorCharacter ℂ) (a b : ℕ) :
    convolutionCharacterGrid χ.swapFirst a b = convolutionCharacterGrid χ b a := by
  cases a with
  | zero => cases b <;> rfl
  | succ a =>
    cases b with
    | zero => rfl
    | succ b =>
      change χ.value (fun y x z => finiteConvolutionTensor ℂ a b x y z) = _
      change _ = χ.value (finiteConvolutionTensor ℂ b a)
      have h := χ.reindex (finiteConvolutionTensor ℂ b a) (Equiv.refl (Fin (b+1)))
        (Equiv.refl (Fin (a+1))) (finCongr (by omega : a+b+1 = b+a+1))
      convert h using 2
      funext y x z
      simp [finiteConvolutionTensor, add_comm]

theorem convolutionCharacterProfile_swapFirst (χ : FiniteTensorCharacter ℂ) (x y : ℝ) :
    scaledConvolutionProfile (convolutionCharacterGrid χ.swapFirst) x y =
      scaledConvolutionProfile (convolutionCharacterGrid χ) y x := by
  unfold scaledConvolutionProfile
  congr 2
  funext n
  simp only [scaledConvolutionSample, convolutionCharacterGrid_swapFirst]

theorem convolutionCharacterProfile_ray (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p : ℝ) (hp : 0 < p) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    scaledConvolutionProfile (convolutionCharacterGrid χ) r s =
      r*(convolutionCharacterPoweredProfile χ p (s/r))^p := by
  have h := convolutionCharacterGrid_laws_complex χ hunit
  have hscale := scaledConvolutionProfile_real_scale _ h.nonneg h.upper h.monotone
    h.replicate 1 (s/r) zero_le_one (div_nonneg hs.le hr.le) r hr
  rw [mul_one, show r*(s/r) = s by field_simp] at hscale
  have hpos := scaledConvolutionProfile_pos h
    (by rw [convolutionCharacterGrid_one χ hunit]; exact one_pos) one_pos (div_pos hs hr)
  rw [convolutionCharacterPoweredProfile, ← Real.rpow_mul hpos.le, one_div_mul_cancel hp.ne',
    Real.rpow_one]
  exact hscale

theorem convolutionCharacterProfile_ratio_of_bounds (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p q c d L M : ℝ) (hp : 0 < p) (hq : 0 < q) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hup : ∀ x > 0, convolutionCharacterPoweredProfile χ p x ≤ L*(x+c))
    (hup' : ∀ x > 0, convolutionCharacterPoweredProfile χ.swapFirst q x ≤ M*(x+d))
    (hinc : ∀ x y, 0 < x → x ≤ y → convolutionCharacterPoweredProfile χ p x+L*(y-x) ≤
      convolutionCharacterPoweredProfile χ p y)
    (hinc' : ∀ x y, 0 < x → x ≤ y → convolutionCharacterPoweredProfile χ.swapFirst q x+M*(y-x) ≤
      convolutionCharacterPoweredProfile χ.swapFirst q y) :
    ∀ t > 0, p/(1+c*t) + q*t/(t+d) ≤ 1 := by
  have hpos (C : FiniteTensorCharacter ℂ)
      (hu : C.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
      (e x : ℝ) (hx : 0 < x) : 0 < convolutionCharacterPoweredProfile C e x :=
    Real.rpow_pos_of_pos (scaledConvolutionProfile_pos (convolutionCharacterGrid_laws_complex C hu)
      (by rw [convolutionCharacterGrid_one C hu]; exact one_pos) one_pos hx) _
  apply rectangular_ratio_of_affine_profiles (scaledConvolutionProfile (convolutionCharacterGrid χ))
    (convolutionCharacterPoweredProfile χ p) (convolutionCharacterPoweredProfile χ.swapFirst q)
    p q c d L M hp.le hq.le hc hd (hpos χ hunit p) (hpos χ.swapFirst hunit q)
    hup hup' hinc hinc' (convolutionCharacterProfile_ray χ hunit p hp)
  intro r s hr hs
  rw [← convolutionCharacterProfile_swapFirst χ s r]
  exact convolutionCharacterProfile_ray χ.swapFirst hunit q hq s r hs hr

theorem convolutionCharacterProfile_pair_ratio (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hparam : p = Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2)
    (hparam' : q = Real.log (χ.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2) :
    ∃ c c' d d' : ℝ, 0 ≤ c ∧ 0 ≤ c' ∧ 0 ≤ d ∧ 0 ≤ d' ∧ c+c' ≤ 1 ∧ d+d' ≤ 1 ∧
      ∀ t > 0, p/(1+c*t) + q*t/(t+d) ≤ 1 := by
  obtain ⟨L,c,c',_,hc,hc',hcc',hup,_,hinc,_⟩ :=
    convolutionCharacterProfile_affine χ hunit p hp hparam
  obtain ⟨M,d,d',_,hd,hd',hdd',hup',_,hinc',_⟩ :=
    convolutionCharacterProfile_affine χ.swapFirst hunit q hq hparam'
  refine ⟨c,c',d,d',hc,hc',hd,hd',hcc',hdd',?_⟩
  exact convolutionCharacterProfile_ratio_of_bounds χ hunit p q c d L M hp hq hc hd
    hup hup' hinc hinc'

theorem FiniteTensorCharacter.swapLast_dot {K : Type} [CommSemiring K]
    (χ : FiniteTensorCharacter K) (n : ℕ) :
    χ.swapLast.value (finiteDotTensor K n) = χ.value (finiteDotTensor K n) := by
  change χ.value (fun x z y => finiteDotTensor K n x y z) = _
  congr 1
  funext x y z
  simp only [finiteDotTensor, eq_comm]

theorem convolutionCharacter_selector_bounds (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p q r : ℝ) (hp : p ∈ Set.Ioc 0 1) (hq : q ∈ Set.Ioc 0 1) (hr : r ∈ Set.Ioc 0 1)
    (hP : p = Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2)
    (hQ : q = Real.log (χ.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2)
    (hR : r = Real.log (χ.swapLast.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2) :
    11*p+(11/10)*q+r ≤ 121/10 ∧ 10*p+q+(9/10)*r ≤ 11 := by
  obtain ⟨L,ab,ac,_,hab,hac,hA,huAB,huAC,hiAB,hiAC⟩ :=
    convolutionCharacterProfile_affine χ hunit p hp.1 hP
  obtain ⟨M,ba,bc,_,hba,hbc,hB,huBA,huBC,hiBA,hiBC⟩ :=
    convolutionCharacterProfile_affine χ.swapFirst hunit q hq.1 hQ
  obtain ⟨N,ca,cb,_,hca,hcb,hC,huCA,huCB,hiCA,hiCB⟩ :=
    convolutionCharacterProfile_affine χ.swapLast.swapFirst hunit r hr.1 hR
  have braid :
      convolutionCharacterPoweredProfile χ.swapFirst.swapLast.swapFirst r =
        convolutionCharacterPoweredProfile χ.swapLast.swapFirst.swapLast r := rfl
  apply apsp_selector_parameter_bounds p q r ab ac ba bc ca cb
    ⟨hp.1.le,hp.2⟩ ⟨hq.1.le,hq.2⟩ ⟨hr.1.le,hr.2⟩
    hab hac hba hbc hca hcb hA hB hC
  · exact convolutionCharacterProfile_ratio_of_bounds χ hunit p q ab ba L M hp.1 hq.1
      hab hba huAB huBA hiAB hiBA
  · exact convolutionCharacterProfile_ratio_of_bounds χ.swapLast hunit p r ac ca L N hp.1 hr.1
      hac hca huAC huCA hiAC hiCA
  · refine convolutionCharacterProfile_ratio_of_bounds χ.swapFirst.swapLast hunit
      q r bc cb M N hq.1 hr.1 hbc hcb huBC ?_ hiBC ?_
    · simpa only [braid] using huCB
    · simpa only [braid] using hiCB

theorem convolutionCharacter_selector_bounds_nonneg (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p q r : ℝ) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (hP : p = Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2)
    (hQ : q = Real.log (χ.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2)
    (hR : r = Real.log (χ.swapLast.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2) :
    11*p+(11/10)*q+r ≤ 121/10 ∧ 10*p+q+(9/10)*r ≤ 11 := by
  rcases eq_or_lt_of_le hp.1 with hp₀ | hpPos
  · constructor <;> linarith only [hp₀, hq.2, hr.2]
  rcases eq_or_lt_of_le hq.1 with hq₀ | hqPos
  · constructor <;> linarith only [hq₀, hp.2, hr.2]
  rcases eq_or_lt_of_le hr.1 with hr₀ | hrPos
  · constructor <;> linarith only [hr₀, hp.2, hq.2]
  exact convolutionCharacter_selector_bounds χ hunit p q r
    ⟨hpPos,hp.2⟩ ⟨hqPos,hq.2⟩ ⟨hrPos,hr.2⟩ hP hQ hR

theorem FiniteTensorCharacter.dotParameter_mem_Icc {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1) :
    Real.log (χ.value (finiteDotTensor K 2))/Real.log 2 ∈ Set.Icc (0 : ℝ) 1 := by
  let T := fun _ _ _ : Unit => (1 : K)
  have hlo : 1 ≤ χ.value (finiteDotTensor K 2) := by
    have h := χ.monotone (finiteTensor_restrict_reindex_scale (finiteDotTensor K 2)
      (id : Unit → Unit) (fun _ : Unit => (0 : Fin 2)) (fun _ : Unit => (0 : Fin 2))
      (fun _ => 1) (fun _ => 1) (fun _ => 1))
    simpa [finiteDotTensor, hunit] using h
  have hhi : χ.value (finiteDotTensor K 2) ≤ 2 := by
    have hR : FiniteTensorRestriction (finiteTensorCopies (L := Fin 2) T) (finiteDotTensor K 2) := by
      refine ⟨fun _ _ => 1, fun y v => if y.1 = v then 1 else 0,
        fun z w => if z.1 = w then 1 else 0, ?_⟩
      intro u v w
      simp only [Fintype.sum_prod_type, Fintype.sum_unique, finiteTensorCopies, T,
        mul_one]
      simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hvw : v = w
      · subst w
        simp [finiteDotTensor, eq_comm]
      · have hn (x : Fin 2) : ¬(x = v ∧ x = w) :=
          fun h => hvw (h.1.symm.trans h.2)
        simp [finiteDotTensor, hvw, hn]
    have h := χ.monotone hR
    rw [χ.copies, Fintype.card_fin, show χ.value T = 1 from hunit, mul_one] at h
    exact_mod_cast h
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  exact ⟨div_nonneg (Real.log_nonneg hlo) hlog.le,
    (div_le_iff₀ hlog).2 (by simpa using Real.log_le_log (zero_lt_one.trans_le hlo) hhi)⟩

/-- A matrix multiplication tensor with dimension parameters indexed by
the leg on which the corresponding index is absent. -/
def finiteSelectorTensor (K : Type) [Zero K] [One K] (a b c : ℕ) :
    (Fin b × Fin c) → (Fin a × Fin c) → (Fin a × Fin b) → K :=
  fun x y z => if y.1 = z.1 ∧ x.1 = z.2 ∧ x.2 = y.2 then 1 else 0

theorem FiniteTensorCharacter.selector_value {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1)
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    χ.value (finiteSelectorTensor K a b c) =
      (a : ℝ)^(Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) *
      (b : ℝ)^(Real.log (χ.swapFirst.value (finiteDotTensor K 2))/Real.log 2) *
      (c : ℝ)^(Real.log (χ.swapLast.swapFirst.value (finiteDotTensor K 2))/Real.log 2) := by
  let A := finiteDotTensor K a
  let B (x : Fin b) (y : Unit) (z : Fin b) := finiteDotTensor K b y x z
  let C (x y : Fin c) (z : Unit) := finiteDotTensor K c z x y
  let AB (x : Unit × Fin b) (y : Fin a × Unit) (z : Fin a × Fin b) :=
    A x.1 y.1 z.1 * B x.2 y.2 z.2
  let ABC (x : (Unit × Fin b) × Fin c) (y : (Fin a × Unit) × Fin c)
      (z : (Fin a × Fin b) × Unit) := AB x.1 y.1 z.1 * C x.2 y.2 z.2
  let ex := Equiv.prodCongr (Equiv.punitProd (Fin b)).symm (Equiv.refl (Fin c))
  let ey := Equiv.prodCongr (Equiv.prodPUnit (Fin a)).symm (Equiv.refl (Fin c))
  let ez := (Equiv.prodPUnit (Fin a × Fin b)).symm
  have he := χ.reindex ABC ex ey ez
  have ht : (fun x y z => ABC (ex x) (ey y) (ez z)) = finiteSelectorTensor K a b c := by
    funext x y z
    simp only [ABC,AB,A,B,C,ex,ey,ez,Equiv.prodCongr_apply,
      finiteDotTensor,finiteSelectorTensor]
    split_ifs <;> simp_all
  rw [ht] at he
  calc
    _ = χ.value ABC := he
    _ = (χ.value A * χ.value B) * χ.value C := by
      rw [show χ.value ABC = χ.value AB * χ.value C from χ.tensor AB C,
        show χ.value AB = χ.value A * χ.value B from χ.tensor A B]
    _ = _ := by
      change (χ.value (finiteDotTensor K a) * χ.swapFirst.value (finiteDotTensor K b)) *
        χ.swapLast.swapFirst.value (finiteDotTensor K c) = _
      rw [χ.dot_eq_rpow hunit a ha, χ.swapFirst.dot_eq_rpow hunit b hb,
        χ.swapLast.swapFirst.dot_eq_rpow hunit c hc]

theorem convolutionCharacter_selector_values (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (n : ℕ) (hn : 0 < n) :
    χ.value (finiteSelectorTensor ℂ (n^110) (n^11) (n^10)) ≤ (n : ℝ)^121 ∧
    χ.value (finiteSelectorTensor ℂ (n^100) (n^10) (n^9)) ≤ (n : ℝ)^110 := by
  let p := Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2
  let q := Real.log (χ.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2
  let r := Real.log (χ.swapLast.swapFirst.value (finiteDotTensor ℂ 2))/Real.log 2
  obtain ⟨h₁,h₂⟩ := convolutionCharacter_selector_bounds_nonneg χ hunit p q r
    (χ.dotParameter_mem_Icc hunit) (χ.swapFirst.dotParameter_mem_Icc hunit)
    (χ.swapLast.swapFirst.dotParameter_mem_Icc hunit) rfl rfl rfl
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h (a b c d : ℕ) (hle : (a : ℝ)*p+(b : ℝ)*q+(c : ℝ)*r ≤ d) :
      χ.value (finiteSelectorTensor ℂ (n^a) (n^b) (n^c)) ≤ (n : ℝ)^d := by
    rw [χ.selector_value hunit _ _ _ (pow_pos hn _) (pow_pos hn _) (pow_pos hn _)]
    change ((n^a : ℕ) : ℝ)^p * ((n^b : ℕ) : ℝ)^q * ((n^c : ℕ) : ℝ)^r ≤ _
    push_cast
    simp only [← Real.rpow_natCast (n : ℝ), ← Real.rpow_mul hn₀.le, ← Real.rpow_add hn₀]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ hle
  exact ⟨h 110 11 10 121 (by norm_num; linarith only [h₁]),
    h 100 10 9 110 (by norm_num; linarith only [h₂])⟩

/-- Rank at most `r` is restriction from `r` copies of the scalar tensor. -/
def FiniteTensorRankLE {K X Y Z : Type} [CommSemiring K]
    (T : X → Y → Z → K) (r : ℕ) : Prop :=
  FiniteTensorRestriction (finiteTensorCopies (L := Fin r) (fun _ _ _ : Unit => (1 : K))) T

set_option maxHeartbeats 800000 in
theorem finiteTensorRankLE_iff {K X Y Z : Type} [CommSemiring K]
    (T : X → Y → Z → K) (r : ℕ) :
    FiniteTensorRankLE T r ↔
      ∃ (A : Fin r → X → K) (B : Fin r → Y → K) (C : Fin r → Z → K),
        ∀ x y z, T x y z = ∑ t, A t x * B t y * C t z := by
  have hsum (A : Fin r → X → K) (B : Fin r → Y → K) (C : Fin r → Z → K) (x y z) :
      (∑ t : Fin r × Unit, ∑ u : Fin r × Unit, ∑ v : Fin r × Unit,
        finiteTensorCopies (fun _ _ _ : Unit => (1 : K)) t u v *
          A t.1 x * B u.1 y * C v.1 z) = ∑ t, A t x * B t y * C t z := by
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, finiteTensorCopies]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_eq_single t]
    · rw [Fintype.sum_eq_single t]
      · simp
      · intro v hv
        simp [Ne.symm hv]
    · intro u hu
      simp [Ne.symm hu]
  constructor
  · rintro ⟨A,B,C,h⟩
    refine ⟨fun t => A (t,()), fun t => B (t,()), fun t => C (t,()),
      ?_⟩
    intro x y z
    have h' := h x y z
    simp only [Fintype.sum_prod_type, Fintype.sum_unique] at h'
    rw [h']
    simpa only [Fintype.sum_prod_type, Fintype.sum_unique] using
      hsum (fun t => A (t,())) (fun t => B (t,())) (fun t => C (t,())) x y z
  · rintro ⟨A,B,C,h⟩
    exact ⟨fun t => A t.1, fun t => B t.1, fun t => C t.1,
      fun x y z => (h x y z).trans (hsum _ _ _ x y z).symm⟩

theorem finiteSelectorTensor_power_rank {K : Type} [CommSemiring K]
    (a b c k r : ℕ)
    (h : FiniteTensorRankLE (fun (x : Fin k → Fin b × Fin c)
      (y : Fin k → Fin a × Fin c) (z : Fin k → Fin a × Fin b) =>
        ∏ i, finiteSelectorTensor K a b c (x i) (y i) (z i)) r) :
    FiniteTensorRankLE (finiteSelectorTensor K (a^k) (b^k) (c^k)) r := by
  classical
  let e (d : ℕ) : Fin (d^k) ≃ (Fin k → Fin d) :=
    Fintype.equivOfCardEq (by simp)
  obtain ⟨A,B,C,hcoeff⟩ := (finiteTensorRankLE_iff _ _).1 h
  refine (finiteTensorRankLE_iff _ _).2
    ⟨fun t x => A t (fun i => (e b x.1 i, e c x.2 i)),
      fun t y => B t (fun i => (e a y.1 i, e c y.2 i)),
      fun t z => C t (fun i => (e a z.1 i, e b z.2 i)), ?_⟩
  intro x y z
  rw [← hcoeff]
  by_cases he : y.1 = z.1 ∧ x.1 = z.2 ∧ x.2 = y.2
  · simp [finiteSelectorTensor, he]
  · have hn : ¬ ∀ i, e a y.1 i = e a z.1 i ∧
        e b x.1 i = e b z.2 i ∧ e c x.2 i = e c y.2 i := by
      intro hall
      exact he ⟨(e a).injective (funext fun i => (hall i).1),
        (e b).injective (funext fun i => (hall i).2.1),
        (e c).injective (funext fun i => (hall i).2.2)⟩
    obtain ⟨i,hi⟩ := not_forall.mp hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp [finiteSelectorTensor,he]
    · simp [finiteSelectorTensor,hi]

theorem finiteSelectorTensor_formula {K : Type} [CommSemiring K] (a b c r : ℕ)
    (h : FiniteTensorRankLE (finiteSelectorTensor K a b c) r) :
    ∃ f : RectangularBilinearFormula K (Fin b) (Fin c) (Fin a) (Fin r),
      ∀ i j (p : Fin b × Fin c) (q : Fin c × Fin a),
        (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
          if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0 := by
  obtain ⟨A,B,C,hcoeff⟩ := (finiteTensorRankLE_iff _ _).1 h
  refine ⟨⟨A, fun t (k,j) => B t (j,k), fun (i,j) t => C t (j,i)⟩, ?_⟩
  intro i j p q
  simpa [finiteSelectorTensor, and_comm, and_left_comm, mul_assoc, mul_left_comm, mul_comm]
    using (hcoeff p (q.2,q.1) (j,i)).symm

theorem finiteTensorRankLE_finite {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) :
    FiniteTensorRankLE T (Fintype.card (X × Y)) := by
  classical
  let e := (Fintype.equivFin (X × Y)).symm
  refine (finiteTensorRankLE_iff _ _).2 ⟨fun t x => if (e t).1 = x then 1 else 0,
    fun t y => if (e t).2 = y then 1 else 0, fun t z => T (e t).1 (e t).2 z, ?_⟩
  intro x y z
  let f (p : X × Y) := (if p.1 = x then 1 else 0) * (if p.2 = y then 1 else 0) * T p.1 p.2 z
  change T x y z = ∑ t, f (e t)
  rw [Equiv.sum_comp e f, Fintype.sum_eq_single (x,y)]
  · simp [f]
  · intro p hp
    rcases p with ⟨u,v⟩
    by_cases hu : u = x
    · have hv : v ≠ y := fun h => hp (Prod.ext hu h)
      simp [f, hv]
    · simp [f, hu]

/-- The minimum number of scalar summands in a finite tensor decomposition. -/
noncomputable def finiteTensorRank {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) : ℕ := by
  classical
  exact Nat.find ⟨_, finiteTensorRankLE_finite T⟩

theorem finiteTensorRank_spec {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) :
    FiniteTensorRankLE T (finiteTensorRank T) := by
  classical
  exact Nat.find_spec (H := ⟨_, finiteTensorRankLE_finite T⟩)

theorem finiteTensorRank_min {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] {T : X → Y → Z → K} {r : ℕ} (h : FiniteTensorRankLE T r) :
    finiteTensorRank T ≤ r := by
  classical
  exact Nat.find_min' (H := ⟨_, finiteTensorRankLE_finite T⟩) h

theorem FiniteTensorRankLE.tensor {K X Y Z U V W : Type} [CommSemiring K]
    {T : X → Y → Z → K} {S : U → V → W → K} {r s : ℕ}
    (hT : FiniteTensorRankLE T r) (hS : FiniteTensorRankLE S s) :
    FiniteTensorRankLE (fun (x : X × U) (y : Y × V) (z : Z × W) =>
      T x.1 y.1 z.1 * S x.2 y.2 z.2) (r*s) := by
  classical
  obtain ⟨A,B,C,h⟩ := (finiteTensorRankLE_iff _ _).1 hT
  obtain ⟨D,E,F,h'⟩ := (finiteTensorRankLE_iff _ _).1 hS
  let e : Fin (r*s) ≃ Fin r × Fin s := Fintype.equivOfCardEq (by simp)
  refine (finiteTensorRankLE_iff _ _).2
    ⟨fun t x => A (e t).1 x.1 * D (e t).2 x.2,
      fun t y => B (e t).1 y.1 * E (e t).2 y.2,
      fun t z => C (e t).1 z.1 * F (e t).2 z.2, ?_⟩
  intro x y z
  let f (t : Fin r × Fin s) :=
    (A t.1 x.1 * D t.2 x.2) * (B t.1 y.1 * E t.2 y.2) * (C t.1 z.1 * F t.2 z.2)
  change _ = ∑ t, f (e t)
  rw [h, h', Equiv.sum_comp e f, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  dsimp [f]
  ac_rfl

theorem FiniteTensorCharacter.le_rank {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (χ : FiniteTensorCharacter K)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1)
    (T : X → Y → Z → K) : χ.value T ≤ (finiteTensorRank T : ℝ) := by
  have h := χ.monotone (finiteTensorRank_spec T)
  rwa [χ.copies, Fintype.card_fin, hunit, mul_one] at h

theorem FiniteTensorRankLE.of_restriction {K X Y Z U V W : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z]
    {T : X → Y → Z → K} {S : U → V → W → K} {r : ℕ}
    (hr : FiniteTensorRankLE T r) (h : FiniteTensorRestriction T S) :
    FiniteTensorRankLE S r := by
  obtain ⟨A,B,C,h⟩ := h
  obtain ⟨D,E,F,hr⟩ := (finiteTensorRankLE_iff _ _).1 hr
  refine (finiteTensorRankLE_iff _ _).2
    ⟨fun t u => ∑ x, D t x * A x u, fun t v => ∑ y, E t y * B y v,
      fun t w => ∑ z, F t z * C z w, ?_⟩
  intro u v w
  simp_rw [h, hr, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Z)) (t := (Finset.univ : Finset (Fin r))),
    Finset.sum_comm (s := (Finset.univ : Finset Y)) (t := (Finset.univ : Finset (Fin r))),
    Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset (Fin r)))]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Z)) (t := (Finset.univ : Finset Y))]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ac_rfl

theorem finiteTensorRank_mono {K X Y Z U V W : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    {T : X → Y → Z → K} {S : U → V → W → K} (h : FiniteTensorRestriction T S) :
    finiteTensorRank S ≤ finiteTensorRank T :=
  finiteTensorRank_min ((finiteTensorRank_spec T).of_restriction h)

def finiteTensorPower {K X Y Z : Type} [CommMonoid K]
    (T : X → Y → Z → K) (n : ℕ) :
    (Fin n → X) → (Fin n → Y) → (Fin n → Z) → K :=
  fun x y z => ∏ i, T (x i) (y i) (z i)

/-- The infimum of the positive-power rank roots. -/
noncomputable def finiteTensorAsymptoticRank {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) : ℝ :=
  ⨅ n : ℕ, (finiteTensorRank (finiteTensorPower T (n+1)) : ℝ)^(1/(n+1 : ℝ))

theorem FiniteTensorCharacter.le_asymptoticRank {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (χ : FiniteTensorCharacter K)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1)
    (T : X → Y → Z → K) :
    χ.value T ≤ finiteTensorAsymptoticRank T := by
  unfold finiteTensorAsymptoticRank
  apply le_ciInf
  intro n
  have h := χ.le_rank hunit (finiteTensorPower T (n+1))
  change χ.value (fun (x : Fin (n+1) → X) (y : Fin (n+1) → Y) (z : Fin (n+1) → Z) =>
    ∏ i, T (x i) (y i) (z i)) ≤ _ at h
  rw [χ.power] at h
  have hn : 0 < (n+1 : ℝ) := by positivity
  have hroot := Real.rpow_le_rpow (pow_nonneg (χ.nonneg T) _) h (by positivity : 0 ≤ 1/(n+1 : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (χ.nonneg T), Nat.cast_add, Nat.cast_one,
    mul_one_div_cancel hn.ne', Real.rpow_one] at hroot
  exact hroot

theorem finiteTensorAsymptoticRank_nonneg {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) : 0 ≤ finiteTensorAsymptoticRank T := by
  unfold finiteTensorAsymptoticRank
  exact le_ciInf fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem finiteTensorAsymptoticRank_lt_iff {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) (R : ℝ) (hR : 0 < R) :
    finiteTensorAsymptoticRank T < R ↔
      ∃ n r : ℕ, 0 < n ∧ FiniteTensorRankLE (finiteTensorPower T n) r ∧ (r : ℝ) < R^n := by
  have hcmp (n r : ℕ) (hn : 0 < n) :
      (r : ℝ)^(1/(n : ℝ)) < R ↔ (r : ℝ) < R^n := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [← Real.rpow_natCast R n,
      ← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg r) _) hR.le hn',
      ← Real.rpow_mul (Nat.cast_nonneg r), one_div_mul_cancel hn'.ne', Real.rpow_one]
  constructor
  · intro h
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) h
    exact ⟨n+1, _, Nat.succ_pos _, finiteTensorRank_spec _,
      (hcmp _ _ (Nat.succ_pos n)).1 (by simpa only [Nat.cast_succ] using hn)⟩
  · rintro ⟨n,r,hn,hr,hbound⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hbd : BddBelow (Set.range (fun m : ℕ =>
        (finiteTensorRank (finiteTensorPower T (m+1)) : ℝ)^(1/(m+1 : ℝ)))) :=
      ⟨0, by rintro _ ⟨m,rfl⟩; positivity⟩
    have hle : (finiteTensorRank (finiteTensorPower T (k+1)) : ℝ) ≤ r :=
      by exact_mod_cast finiteTensorRank_min hr
    calc
      finiteTensorAsymptoticRank T ≤
          (finiteTensorRank (finiteTensorPower T (k+1)) : ℝ)^(1/(k+1 : ℝ)) := ciInf_le hbd k
      _ ≤ (r : ℝ)^(1/(k+1 : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
      _ < R := by simpa only [Nat.cast_succ] using (hcmp _ _ hn).2 hbound

theorem finiteSelectorTensor_formula_of_asymptoticRank_lt {K : Type} [CommSemiring K]
    (a b c : ℕ) (R : ℝ)
    (h : finiteTensorAsymptoticRank (finiteSelectorTensor K a b c) < R) :
    ∃ n r : ℕ, 0 < n ∧ (r : ℝ) < R^n ∧
      ∃ f : RectangularBilinearFormula K (Fin (b^n)) (Fin (c^n)) (Fin (a^n)) (Fin r),
        ∀ i j (p : Fin (b^n) × Fin (c^n)) (q : Fin (c^n) × Fin (a^n)),
          (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
            if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0 := by
  have hR := (finiteTensorAsymptoticRank_nonneg _).trans_lt h
  obtain ⟨n,r,hn,hr,hrb⟩ := (finiteTensorAsymptoticRank_lt_iff _ _ hR).1 h
  exact ⟨n,r,hn,hrb,finiteSelectorTensor_formula _ _ _ _
    (finiteSelectorTensor_power_rank a b c n r hr)⟩

theorem finiteTensorRank_power_add_le {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) (m n : ℕ) :
    finiteTensorRank (finiteTensorPower T (m+n)) ≤
      finiteTensorRank (finiteTensorPower T m) * finiteTensorRank (finiteTensorPower T n) := by
  let A := finiteTensorPower T m
  let B := finiteTensorPower T n
  let P (x : (Fin m → X) × (Fin n → X)) (y : (Fin m → Y) × (Fin n → Y))
      (z : (Fin m → Z) × (Fin n → Z)) := A x.1 y.1 z.1 * B x.2 y.2 z.2
  let split {V : Type} (f : Fin (m+n) → V) :=
    (fun i : Fin m => f (Fin.castAdd n i), fun j : Fin n => f (Fin.natAdd m j))
  classical
  have hR := finiteTensor_restrict_reindex_scale P split split split
    (fun _ => 1) (fun _ => 1) (fun _ => 1)
  have h : FiniteTensorRestriction P (finiteTensorPower T (m+n)) := by
    convert hR using 1
    funext x y z
    simp only [mul_one, P, A, B, split, finiteTensorPower, Fin.prod_univ_add]
  exact finiteTensorRank_min
    (((finiteTensorRank_spec A).tensor (finiteTensorRank_spec B)).of_restriction h)

theorem finiteTensorRank_pos_of_entry {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] {T : X → Y → Z → K}
    {x : X} {y : Y} {z : Z} (h : T x y z ≠ 0) : 0 < finiteTensorRank T := by
  by_contra! hn
  have he : finiteTensorRank T = 0 := by omega
  have hR := finiteTensorRank_spec T
  rw [he] at hR
  obtain ⟨A,B,C,hcoeff⟩ := (finiteTensorRankLE_iff _ _).1 hR
  exact h (by simpa using hcoeff x y z)

theorem finiteTensorRank_power_pos {K X Y Z : Type} [CommSemiring K] [Nontrivial K]
    [NoZeroDivisors K] [Fintype X] [Fintype Y]
    {T : X → Y → Z → K} {x : X} {y : Y} {z : Z} (h : T x y z ≠ 0) (n : ℕ) :
    0 < finiteTensorRank (finiteTensorPower T n) := by
  apply finiteTensorRank_pos_of_entry (x := fun _ => x) (y := fun _ => y) (z := fun _ => z)
  simpa [finiteTensorPower] using pow_ne_zero n h

theorem finiteTensorRank_log_subadditive {K X Y Z : Type} [CommSemiring K] [Nontrivial K]
    [NoZeroDivisors K] [Fintype X] [Fintype Y] [Fintype Z]
    {T : X → Y → Z → K} {x : X} {y : Y} {z : Z} (h : T x y z ≠ 0) :
    Subadditive (fun n => Real.log (finiteTensorRank (finiteTensorPower T n) : ℝ)) := by
  intro m n
  have hpos (i : ℕ) : 0 < (finiteTensorRank (finiteTensorPower T i) : ℝ) :=
    by exact_mod_cast finiteTensorRank_power_pos h i
  rw [← Real.log_mul (hpos m).ne' (hpos n).ne']
  exact Real.log_le_log (hpos (m+n)) (by exact_mod_cast finiteTensorRank_power_add_le T m n)

theorem finiteTensorRank_root_tendsto {K X Y Z : Type} [CommSemiring K] [Nontrivial K]
    [NoZeroDivisors K] [Fintype X] [Fintype Y] [Fintype Z]
    {T : X → Y → Z → K} {x : X} {y : Y} {z : Z} (h : T x y z ≠ 0) :
    Filter.Tendsto (fun n : ℕ => (finiteTensorRank (finiteTensorPower T n) : ℝ)^(1/(n : ℝ)))
      Filter.atTop (nhds (finiteTensorAsymptoticRank T)) := by
  let u (n : ℕ) := Real.log (finiteTensorRank (finiteTensorPower T n) : ℝ)
  have hs : Subadditive u := finiteTensorRank_log_subadditive h
  have hb : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    apply div_nonneg (Real.log_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast finiteTensorRank_power_pos h n
  have he (n : ℕ) : Real.exp (u n / n) =
      (finiteTensorRank (finiteTensorPower T n) : ℝ)^(1/(n : ℝ)) := by
    have hp : 0 < (finiteTensorRank (finiteTensorPower T n) : ℝ) := by
      exact_mod_cast finiteTensorRank_power_pos h n
    rw [Real.rpow_def_of_pos hp, div_eq_mul_inv, one_div, mul_comm]
  have ht := ((Real.continuous_exp.tendsto _).comp (hs.tendsto_lim hb)).congr
    (fun n => he n)
  have heq : Real.exp hs.lim = finiteTensorAsymptoticRank T := by
    apply le_antisymm
    · apply le_ciInf
      intro n
      rw [← Nat.cast_succ, ← he]
      exact Real.exp_le_exp.mpr (hs.lim_le_div hb (Nat.succ_ne_zero n))
    · apply ge_of_tendsto ht
      filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hbd : BddBelow (Set.range (fun k : ℕ =>
          (finiteTensorRank (finiteTensorPower T (k+1)) : ℝ)^(1/(k+1 : ℝ)))) :=
        ⟨0, by rintro _ ⟨k,rfl⟩; positivity⟩
      simpa only [finiteTensorAsymptoticRank, Nat.cast_succ] using ciInf_le hbd m
  rwa [heq] at ht

theorem FiniteTensorRestriction.refl {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) :
    FiniteTensorRestriction T T := by
  classical
  simpa only [id_eq,mul_one] using
    finiteTensor_restrict_reindex_scale T id id id (fun _ => 1) (fun _ => 1) (fun _ => 1)

theorem FiniteTensorRestriction.trans {K X Y Z U V W I J L : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : X → Y → Z → K} {S : U → V → W → K} {P : I → J → L → K}
    (h₁ : FiniteTensorRestriction T S) (h₂ : FiniteTensorRestriction S P) :
    FiniteTensorRestriction T P := by
  obtain ⟨A,B,C,h₁⟩ := h₁
  obtain ⟨D,E,F,h₂⟩ := h₂
  refine ⟨fun x i => ∑ u, A x u * D u i, fun y j => ∑ v, B y v * E v j,
    fun z l => ∑ w, C z w * F w l, ?_⟩
  intro i j l
  simp only [h₂,h₁,Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset X)),
    Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset X)),
    Finset.sum_comm (s := (Finset.univ : Finset U)) (t := (Finset.univ : Finset X)),
    Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset Y)),
    Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset Y)),
    Finset.sum_comm (s := (Finset.univ : Finset U)) (t := (Finset.univ : Finset Y)),
    Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset Z)),
    Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset Z)),
    Finset.sum_comm (s := (Finset.univ : Finset U)) (t := (Finset.univ : Finset Z))]
  iterate 3
    apply Finset.sum_congr rfl
    intro _ _
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset V)),
    Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset U)),
    Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset U))]
  iterate 3
    apply Finset.sum_congr rfl
    intro _ _
  ac_rfl

/-- Tensor product of coefficient arrays, with corresponding legs paired. -/
def finiteTensorProduct {K X Y Z U V W : Type} [Mul K]
    (T : X → Y → Z → K) (S : U → V → W → K) :
    (X × U) → (Y × V) → (Z × W) → K :=
  fun x y z => T x.1 y.1 z.1 * S x.2 y.2 z.2

theorem FiniteTensorRestriction.tensor {K X Y Z U V W I J L I' J' L' : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : X → Y → Z → K} {S : U → V → W → K} {P : I → J → L → K}
    {Q : I' → J' → L' → K}
    (hT : FiniteTensorRestriction T P) (hS : FiniteTensorRestriction S Q) :
    FiniteTensorRestriction (finiteTensorProduct T S) (finiteTensorProduct P Q) := by
  obtain ⟨A,B,C,hT⟩ := hT
  obtain ⟨D,E,F,hS⟩ := hS
  refine ⟨fun x i => A x.1 i.1 * D x.2 i.2, fun y j => B y.1 j.1 * E y.2 j.2,
    fun z l => C z.1 l.1 * F z.2 l.2, ?_⟩
  intro i j l
  simp only [finiteTensorProduct,hT,hS,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset U)),
    Finset.sum_comm (s := (Finset.univ : Finset Y)) (t := (Finset.univ : Finset V)),
    Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset V)),
    Finset.sum_comm (s := (Finset.univ : Finset Z)) (t := (Finset.univ : Finset W)),
    Finset.sum_comm (s := (Finset.univ : Finset Y)) (t := (Finset.univ : Finset W)),
    Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset W))]
  iterate 6
    apply Finset.sum_congr rfl
    intro _ _
  ac_rfl

/-- Finite tensors bundled with the index sets needed to compare tensors
whose dimensions differ. -/
structure FiniteTensor (K : Type) where
  X : Type
  Y : Type
  Z : Type
  [finiteX : Fintype X]
  [finiteY : Fintype Y]
  [finiteZ : Fintype Z]
  coeff : X → Y → Z → K

attribute [instance] FiniteTensor.finiteX FiniteTensor.finiteY FiniteTensor.finiteZ

instance {K : Type} [CommSemiring K] : Preorder (FiniteTensor K) where
  le S T := FiniteTensorRestriction T.coeff S.coeff
  le_refl T := FiniteTensorRestriction.refl T.coeff
  le_trans _ _ _ h₁ h₂ := FiniteTensorRestriction.trans h₂ h₁

def FiniteTensor.tensor {K : Type} [Mul K] (T S : FiniteTensor K) : FiniteTensor K where
  X := T.X × S.X
  Y := T.Y × S.Y
  Z := T.Z × S.Z
  coeff := finiteTensorProduct T.coeff S.coeff

theorem FiniteTensor.tensor_mono {K : Type} [CommSemiring K] {T S P Q : FiniteTensor K}
    (h₁ : T ≤ P) (h₂ : S ≤ Q) : T.tensor S ≤ P.tensor Q :=
  FiniteTensorRestriction.tensor h₁ h₂

/-- Coefficients of a direct sum vanish across distinct blocks. -/
def finiteTensorDirectSum {K X Y Z U V W : Type} [Zero K]
    (T : X → Y → Z → K) (S : U → V → W → K) :
    (X ⊕ U) → (Y ⊕ V) → (Z ⊕ W) → K
  | .inl x, .inl y, .inl z => T x y z
  | .inr u, .inr v, .inr w => S u v w
  | _, _, _ => 0

private def sumBlockMap {K X U I J : Type} [Zero K]
    (A : X → I → K) (D : U → J → K) : (X ⊕ U) → (I ⊕ J) → K
  | .inl x, .inl i => A x i
  | .inr u, .inr j => D u j
  | _, _ => 0

theorem FiniteTensorRestriction.directSum {K X Y Z U V W I J L I' J' L' : Type}
    [CommSemiring K] [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : X → Y → Z → K} {S : U → V → W → K} {P : I → J → L → K}
    {Q : I' → J' → L' → K}
    (hT : FiniteTensorRestriction T P) (hS : FiniteTensorRestriction S Q) :
    FiniteTensorRestriction (finiteTensorDirectSum T S) (finiteTensorDirectSum P Q) := by
  obtain ⟨A,B,C,hT⟩ := hT
  obtain ⟨D,E,F,hS⟩ := hS
  refine ⟨sumBlockMap A D, sumBlockMap B E, sumBlockMap C F, ?_⟩
  intro i j l
  cases i <;> cases j <;> cases l <;>
    simp [Fintype.sum_sum_type, finiteTensorDirectSum, sumBlockMap, hT, hS]

def FiniteTensor.directSum {K : Type} [Zero K] (T S : FiniteTensor K) : FiniteTensor K where
  X := T.X ⊕ S.X
  Y := T.Y ⊕ S.Y
  Z := T.Z ⊕ S.Z
  coeff := finiteTensorDirectSum T.coeff S.coeff

theorem FiniteTensor.directSum_mono {K : Type} [CommSemiring K] {T S P Q : FiniteTensor K}
    (h₁ : T ≤ P) (h₂ : S ≤ Q) : T.directSum S ≤ P.directSum Q :=
  FiniteTensorRestriction.directSum h₁ h₂

theorem FiniteTensor.le_directSum_left {K : Type} [CommSemiring K] (T S : FiniteTensor K) :
    T ≤ T.directSum S := by
  classical
  change FiniteTensorRestriction (finiteTensorDirectSum T.coeff S.coeff) T.coeff
  simpa only [finiteTensorDirectSum, mul_one] using
    finiteTensor_restrict_reindex_scale (finiteTensorDirectSum T.coeff S.coeff)
      Sum.inl Sum.inl Sum.inl (fun _ => 1) (fun _ => 1) (fun _ => 1)

theorem FiniteTensor.le_directSum_right {K : Type} [CommSemiring K] (T S : FiniteTensor K) :
    S ≤ T.directSum S := by
  classical
  change FiniteTensorRestriction (finiteTensorDirectSum T.coeff S.coeff) S.coeff
  simpa only [finiteTensorDirectSum, mul_one] using
    finiteTensor_restrict_reindex_scale (finiteTensorDirectSum T.coeff S.coeff)
      Sum.inr Sum.inr Sum.inr (fun _ => 1) (fun _ => 1) (fun _ => 1)

/-- The natural number `n` in the tensor semiring is the diagonal tensor
consisting of `n` scalar blocks. -/
def FiniteTensor.diagonal (K : Type) [Zero K] [One K] (n : ℕ) : FiniteTensor K where
  X := Fin n × Unit
  Y := Fin n × Unit
  Z := Fin n × Unit
  coeff := finiteTensorCopies (fun _ _ _ : Unit => (1 : K))

theorem FiniteTensor.le_diagonal_iff {K : Type} [CommSemiring K] (T : FiniteTensor K) (n : ℕ) :
    T ≤ diagonal K n ↔ FiniteTensorRankLE T.coeff n := Iff.rfl

theorem FiniteTensor.diagonal_mono {K : Type} [CommSemiring K] {m n : ℕ} (h : m ≤ n) :
    diagonal K m ≤ diagonal K n := by
  classical
  let f (x : Fin m × Unit) : Fin n × Unit := (Fin.castLE h x.1, x.2)
  change FiniteTensorRestriction (diagonal K n).coeff (diagonal K m).coeff
  have he : (fun x y z => (diagonal K n).coeff (f x) (f y) (f z)) = (diagonal K m).coeff := by
    funext x y z
    simp [diagonal, finiteTensorCopies, f, Fin.castLE_inj]
  rw [← he]
  change FiniteTensorRestriction (diagonal K n).coeff
    (fun (x y z : Fin m × Unit) => (diagonal K n).coeff (f x) (f y) (f z))
  simpa only [mul_one] using finiteTensor_restrict_reindex_scale (diagonal K n).coeff f f f
    (fun _ => 1) (fun _ => 1) (fun _ => 1)

theorem FiniteTensor.mutualRestriction_of_reindex {K : Type} [CommSemiring K]
    (T S : FiniteTensor K) (ex : T.X ≃ S.X) (ey : T.Y ≃ S.Y) (ez : T.Z ≃ S.Z)
    (h : ∀ x y z, T.coeff x y z = S.coeff (ex x) (ey y) (ez z)) :
    T ≤ S ∧ S ≤ T := by
  classical
  constructor
  · change FiniteTensorRestriction S.coeff T.coeff
    have he : T.coeff = fun x y z => S.coeff (ex x) (ey y) (ez z) := by
      funext x y z
      exact h x y z
    rw [he]
    simpa only [mul_one] using
      finiteTensor_restrict_reindex_scale S.coeff ex ey ez (fun _ => 1) (fun _ => 1) (fun _ => 1)
  · change FiniteTensorRestriction T.coeff S.coeff
    have he : S.coeff = fun x y z => T.coeff (ex.symm x) (ey.symm y) (ez.symm z) := by
      funext x y z
      simp only [h, Equiv.apply_symm_apply]
    rw [he]
    simpa only [mul_one] using
      finiteTensor_restrict_reindex_scale T.coeff ex.symm ey.symm ez.symm
        (fun _ => 1) (fun _ => 1) (fun _ => 1)

theorem FiniteTensor.tensor_directSum_distrib {K : Type} [CommSemiring K]
    (T S P : FiniteTensor K) :
    (T.directSum S).tensor P ≤ (T.tensor P).directSum (S.tensor P) ∧
    (T.tensor P).directSum (S.tensor P) ≤ (T.directSum S).tensor P := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.sumProdDistrib T.X S.X P.X) (Equiv.sumProdDistrib T.Y S.Y P.Y)
    (Equiv.sumProdDistrib T.Z S.Z P.Z)
  rintro ⟨x,u⟩ ⟨y,v⟩ ⟨z,w⟩
  cases x <;> cases y <;> cases z <;> first | rfl | exact zero_mul _

theorem FiniteTensor.directSum_assoc {K : Type} [CommSemiring K]
    (T S P : FiniteTensor K) :
    (T.directSum S).directSum P ≤ T.directSum (S.directSum P) ∧
    T.directSum (S.directSum P) ≤ (T.directSum S).directSum P := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.sumAssoc T.X S.X P.X) (Equiv.sumAssoc T.Y S.Y P.Y)
    (Equiv.sumAssoc T.Z S.Z P.Z)
  rintro ((x | x) | x) ((y | y) | y) ((z | z) | z) <;> rfl

theorem FiniteTensor.tensor_assoc {K : Type} [CommSemiring K]
    (T S P : FiniteTensor K) :
    (T.tensor S).tensor P ≤ T.tensor (S.tensor P) ∧
    T.tensor (S.tensor P) ≤ (T.tensor S).tensor P := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.prodAssoc T.X S.X P.X) (Equiv.prodAssoc T.Y S.Y P.Y)
    (Equiv.prodAssoc T.Z S.Z P.Z)
  intro x y z
  exact mul_assoc _ _ _

def FiniteTensor.empty (K : Type) : FiniteTensor K where
  X := Empty
  Y := Empty
  Z := Empty
  coeff := fun x => x.elim

def FiniteTensor.scalar (K : Type) [One K] : FiniteTensor K where
  X := Unit
  Y := Unit
  Z := Unit
  coeff := fun _ _ _ => 1

theorem FiniteTensor.directSum_comm {K : Type} [CommSemiring K] (T S : FiniteTensor K) :
    T.directSum S ≤ S.directSum T ∧ S.directSum T ≤ T.directSum S := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.sumComm T.X S.X) (Equiv.sumComm T.Y S.Y) (Equiv.sumComm T.Z S.Z)
  rintro (x | x) (y | y) (z | z) <;> rfl

theorem FiniteTensor.tensor_comm {K : Type} [CommSemiring K] (T S : FiniteTensor K) :
    T.tensor S ≤ S.tensor T ∧ S.tensor T ≤ T.tensor S := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.prodComm T.X S.X) (Equiv.prodComm T.Y S.Y) (Equiv.prodComm T.Z S.Z)
  intro x y z
  exact mul_comm _ _

theorem FiniteTensor.directSum_empty {K : Type} [CommSemiring K] (T : FiniteTensor K) :
    T.directSum (empty K) ≤ T ∧ T ≤ T.directSum (empty K) := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.sumEmpty T.X Empty) (Equiv.sumEmpty T.Y Empty) (Equiv.sumEmpty T.Z Empty)
  rintro (x | x) (y | y) (z | z) <;>
    first | rfl | exact Empty.elim x | exact Empty.elim y | exact Empty.elim z

theorem FiniteTensor.tensor_scalar {K : Type} [CommSemiring K] (T : FiniteTensor K) :
    T.tensor (scalar K) ≤ T ∧ T ≤ T.tensor (scalar K) := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.prodPUnit T.X) (Equiv.prodPUnit T.Y) (Equiv.prodPUnit T.Z)
  intro x y z
  exact mul_one _

theorem FiniteTensor.tensor_empty {K : Type} [CommSemiring K] (T : FiniteTensor K) :
    T.tensor (empty K) ≤ empty K ∧ empty K ≤ T.tensor (empty K) := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.prodEmpty T.X) (Equiv.prodEmpty T.Y) (Equiv.prodEmpty T.Z)
  rintro ⟨x,⟨⟩⟩

/-- Tensor classes modulo mutual restriction, ordered by restriction. -/
abbrev FiniteTensorClass (K : Type) [CommSemiring K] :=
  Antisymmetrization (FiniteTensor K) (· ≤ ·)

def FiniteTensor.toClass {K : Type} [CommSemiring K] (T : FiniteTensor K) : FiniteTensorClass K :=
  toAntisymmetrization (· ≤ ·) T

theorem FiniteTensor.toClass_eq {K : Type} [CommSemiring K] {T S : FiniteTensor K}
    (h : T ≤ S ∧ S ≤ T) : T.toClass = S.toClass :=
  Quotient.sound h

namespace FiniteTensorClass

variable {K : Type} [CommSemiring K]

instance : Add (FiniteTensorClass K) :=
  ⟨Quotient.map₂ FiniteTensor.directSum fun _ _ h _ _ g =>
    ⟨FiniteTensor.directSum_mono h.1 g.1, FiniteTensor.directSum_mono h.2 g.2⟩⟩

instance : Mul (FiniteTensorClass K) :=
  ⟨Quotient.map₂ FiniteTensor.tensor fun _ _ h _ _ g =>
    ⟨FiniteTensor.tensor_mono h.1 g.1, FiniteTensor.tensor_mono h.2 g.2⟩⟩

instance : Zero (FiniteTensorClass K) := ⟨(FiniteTensor.empty K).toClass⟩
instance : One (FiniteTensorClass K) := ⟨(FiniteTensor.scalar K).toClass⟩

theorem mk_add (T S : FiniteTensor K) : T.toClass + S.toClass = (T.directSum S).toClass := rfl
theorem mk_mul (T S : FiniteTensor K) : T.toClass * S.toClass = (T.tensor S).toClass := rfl

private theorem add_comm' (a b : FiniteTensorClass K) : a+b = b+a := by
  induction a using Antisymmetrization.induction_on
  induction b using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.directSum_comm _ _)

private theorem mul_comm' (a b : FiniteTensorClass K) : a*b = b*a := by
  induction a using Antisymmetrization.induction_on
  induction b using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.tensor_comm _ _)

private theorem add_zero' (a : FiniteTensorClass K) : a+0 = a := by
  induction a using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.directSum_empty _)

private theorem mul_one' (a : FiniteTensorClass K) : a*1 = a := by
  induction a using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.tensor_scalar _)

private theorem mul_zero' (a : FiniteTensorClass K) : a*0 = 0 := by
  induction a using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.tensor_empty _)

private theorem right_distrib' (a b c : FiniteTensorClass K) : (a+b)*c = a*c+b*c := by
  induction a using Antisymmetrization.induction_on
  induction b using Antisymmetrization.induction_on
  induction c using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.tensor_directSum_distrib _ _ _)

instance : CommSemiring (FiniteTensorClass K) where
  add_assoc a b c := by
    induction a using Antisymmetrization.induction_on
    induction b using Antisymmetrization.induction_on
    induction c using Antisymmetrization.induction_on
    exact FiniteTensor.toClass_eq (FiniteTensor.directSum_assoc _ _ _)
  add_comm := add_comm'
  zero_add a := (add_comm' _ _).trans (add_zero' a)
  add_zero := add_zero'
  nsmul := nsmulRec
  mul_assoc a b c := by
    induction a using Antisymmetrization.induction_on
    induction b using Antisymmetrization.induction_on
    induction c using Antisymmetrization.induction_on
    exact FiniteTensor.toClass_eq (FiniteTensor.tensor_assoc _ _ _)
  mul_comm := mul_comm'
  one_mul a := (mul_comm' _ _).trans (mul_one' a)
  mul_one := mul_one'
  zero_mul a := (mul_comm' _ _).trans (mul_zero' a)
  mul_zero := mul_zero'
  right_distrib := right_distrib'
  left_distrib a b c := by rw [mul_comm' a (b+c), right_distrib', mul_comm' b a, mul_comm' c a]

theorem mk_le_mk (T S : FiniteTensor K) : T.toClass ≤ S.toClass ↔ T ≤ S :=
  toAntisymmetrization_le_toAntisymmetrization_iff

theorem add_mono {a b c d : FiniteTensorClass K} (h : a ≤ b) (g : c ≤ d) :
    a+c ≤ b+d := by
  induction a using Antisymmetrization.induction_on
  induction b using Antisymmetrization.induction_on
  induction c using Antisymmetrization.induction_on
  induction d using Antisymmetrization.induction_on
  exact (mk_le_mk _ _).2 (FiniteTensor.directSum_mono ((mk_le_mk _ _).1 h) ((mk_le_mk _ _).1 g))

theorem mul_mono {a b c d : FiniteTensorClass K} (h : a ≤ b) (g : c ≤ d) :
    a*c ≤ b*d := by
  induction a using Antisymmetrization.induction_on
  induction b using Antisymmetrization.induction_on
  induction c using Antisymmetrization.induction_on
  induction d using Antisymmetrization.induction_on
  exact (mk_le_mk _ _).2 (FiniteTensor.tensor_mono ((mk_le_mk _ _).1 h) ((mk_le_mk _ _).1 g))

end FiniteTensorClass

theorem FiniteTensor.diagonal_add {K : Type} [CommSemiring K] (m n : ℕ) :
    ((diagonal K m).directSum (diagonal K n)).toClass = (diagonal K (m+n)).toClass := by
  let e : ((Fin m × Unit) ⊕ (Fin n × Unit)) ≃ (Fin (m+n) × Unit) :=
    (Equiv.sumProdDistrib (Fin m) (Fin n) Unit).symm.trans
      (Equiv.prodCongr finSumFinEquiv (Equiv.refl Unit))
  have he (x : (Fin m × Unit) ⊕ (Fin n × Unit)) :
      (e x).1 = finSumFinEquiv (x.map Prod.fst Prod.fst) := by
    cases x <;> rfl
  apply toClass_eq
  apply mutualRestriction_of_reindex _ _ e e e
  intro x y z
  change (Fin m × Unit) ⊕ (Fin n × Unit) at x y z
  change finiteTensorDirectSum (diagonal K m).coeff (diagonal K n).coeff x y z =
    (if (e x).1 = (e y).1 ∧ (e x).1 = (e z).1 then 1 else 0)
  rw [he,he,he]
  simp only [Equiv.apply_eq_iff_eq]
  cases x <;> cases y <;> cases z <;> simp [finiteTensorDirectSum, diagonal, finiteTensorCopies]

theorem FiniteTensorClass.natCast_eq_diagonal {K : Type} [CommSemiring K] (n : ℕ) :
    (n : FiniteTensorClass K) = (FiniteTensor.diagonal K n).toClass := by
  have hzero : (0 : FiniteTensorClass K) = (FiniteTensor.diagonal K 0).toClass := by
    symm
    change (FiniteTensor.diagonal K 0).toClass = (FiniteTensor.empty K).toClass
    apply FiniteTensor.toClass_eq
    let e := Equiv.equivEmpty (Fin 0 × Unit)
    apply FiniteTensor.mutualRestriction_of_reindex _ _ e e e
    intro x _ _
    exact Fin.elim0 x.1
  have hone : (1 : FiniteTensorClass K) = (FiniteTensor.diagonal K 1).toClass := by
    symm
    change (FiniteTensor.diagonal K 1).toClass = (FiniteTensor.scalar K).toClass
    apply FiniteTensor.toClass_eq
    let e := (Equiv.prodPUnit (Fin 1)).trans (Equiv.ofUnique (Fin 1) Unit)
    apply FiniteTensor.mutualRestriction_of_reindex _ _ e e e
    intro x y z
    change (if x.1 = y.1 ∧ x.1 = z.1 then (1 : K) else 0) = 1
    simp [Subsingleton.elim x.1 y.1, Subsingleton.elim y.1 z.1]
  induction n with
  | zero => exact hzero
  | succ n ih =>
    rw [Nat.cast_succ, ih, hone, FiniteTensorClass.mk_add, FiniteTensor.diagonal_add]

theorem FiniteTensorClass.le_natCast_iff {K : Type} [CommSemiring K]
    (T : FiniteTensor K) (n : ℕ) :
    T.toClass ≤ (n : FiniteTensorClass K) ↔ FiniteTensorRankLE T.coeff n := by
  rw [natCast_eq_diagonal, mk_le_mk, FiniteTensor.le_diagonal_iff]

theorem FiniteTensorClass.exists_le_natCast {K : Type} [CommSemiring K]
    (a : FiniteTensorClass K) : ∃ n : ℕ, a ≤ (n : FiniteTensorClass K) := by
  induction a using Antisymmetrization.induction_on with
  | h T =>
    exact ⟨_, (le_natCast_iff T _).2 (finiteTensorRank_spec T.coeff)⟩

theorem FiniteTensorClass.zero_le_all {K : Type} [CommSemiring K] (a : FiniteTensorClass K) :
    0 ≤ a := by
  induction a using Antisymmetrization.induction_on with
  | h T =>
    apply (mk_le_mk (FiniteTensor.empty K) T).2
    refine ⟨fun _ => Empty.elim, fun _ => Empty.elim, fun _ => Empty.elim, ?_⟩
    intro x _ _
    exact Empty.elim x

theorem FiniteTensorClass.one_le_of_ne_zero {K : Type} [Field K]
    (a : FiniteTensorClass K) (ha : a ≠ 0) : 1 ≤ a := by
  induction a using Antisymmetrization.induction_on with
  | h T =>
    have hn : ∃ x y z, T.coeff x y z ≠ 0 := by
      by_contra! h
      apply ha
      apply FiniteTensor.toClass_eq
      refine ⟨?_, (mk_le_mk _ _).1 (zero_le_all T.toClass)⟩
      change FiniteTensorRestriction (FiniteTensor.empty K).coeff T.coeff
      refine ⟨Empty.elim, Empty.elim, Empty.elim, ?_⟩
      intro x y z
      haveI : IsEmpty (FiniteTensor.empty K).X := inferInstanceAs (IsEmpty Empty)
      simp [h x y z]
    obtain ⟨x,y,z,hxyz⟩ := hn
    apply (mk_le_mk (FiniteTensor.scalar K) T).2
    classical
    change FiniteTensorRestriction T.coeff (fun _ _ _ : Unit => (1 : K))
    simpa only [mul_inv_cancel₀ hxyz,mul_one] using
      finiteTensor_restrict_reindex_scale T.coeff (fun _ : Unit => x) (fun _ : Unit => y)
        (fun _ : Unit => z) (fun _ => (T.coeff x y z)⁻¹) (fun _ => 1) (fun _ => 1)

theorem FiniteTensor.diagonal_order_iff {K : Type} [Field K] (m n : ℕ) :
    diagonal K m ≤ diagonal K n ↔ m ≤ n := by
  refine ⟨?_, diagonal_mono⟩
  intro h
  have hr := (le_diagonal_iff _ _).1 h
  obtain ⟨A,B,C,hcoef⟩ := (finiteTensorRankLE_iff _ _).1 hr
  let M : Matrix (Fin m) (Fin n) K := fun i t => A t (i,())
  let N : Matrix (Fin n) (Fin m) K := fun t j => B t (j,()) * C t (j,())
  have hMN : M*N = 1 := by
    ext i j
    have hh := hcoef (i,()) (j,()) (j,())
    change (if i = j ∧ i = j then (1 : K) else 0) = _ at hh
    change (M*N) i j = (1 : Matrix (Fin m) (Fin m) K) i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [M,N,and_self,mul_assoc] using hh.symm
  calc
    m = Matrix.rank (1 : Matrix (Fin m) (Fin m) K) := by simp
    _ = (M*N).rank := by rw [hMN]
    _ ≤ M.rank := Matrix.rank_mul_le_left _ _
    _ ≤ n := Matrix.rank_le_width _

theorem FiniteTensorClass.natCast_order_iff {K : Type} [Field K] (m n : ℕ) :
    (m : FiniteTensorClass K) ≤ (n : FiniteTensorClass K) ↔ m ≤ n := by
  rw [natCast_eq_diagonal, natCast_eq_diagonal, mk_le_mk, FiniteTensor.diagonal_order_iff]

def FiniteTensor.ofCoefficients {K X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) : FiniteTensor K where
  X := X
  Y := Y
  Z := Z
  coeff := T

theorem FiniteTensorClass.mk_power_add {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) (m n : ℕ) :
    (FiniteTensor.ofCoefficients (finiteTensorPower T (m+n))).toClass =
      (FiniteTensor.ofCoefficients (finiteTensorPower T m)).toClass *
        (FiniteTensor.ofCoefficients (finiteTensorPower T n)).toClass := by
  let e (V : Type) : (Fin (m+n) → V) ≃ (Fin m → V) × (Fin n → V) :=
    (Equiv.arrowCongr (finSumFinEquiv (m := m) (n := n)).symm (Equiv.refl V)).trans
      (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) V)
  rw [mk_mul]
  apply FiniteTensor.toClass_eq
  apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
  intro x y z
  change (∏ i : Fin (m+n), T (x i) (y i) (z i)) =
    (∏ i : Fin m, T (x (Fin.castAdd n i)) (y (Fin.castAdd n i)) (z (Fin.castAdd n i))) *
    (∏ i : Fin n, T (x (Fin.natAdd m i)) (y (Fin.natAdd m i)) (z (Fin.natAdd m i)))
  exact Fin.prod_univ_add _

theorem FiniteTensorClass.mk_power {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) (n : ℕ) :
    (FiniteTensor.ofCoefficients (finiteTensorPower T n)).toClass =
      (FiniteTensor.ofCoefficients T).toClass ^ n := by
  have h₀ : (FiniteTensor.ofCoefficients (finiteTensorPower T 0)).toClass =
      (1 : FiniteTensorClass K) := by
    change _ = (FiniteTensor.scalar K).toClass
    apply FiniteTensor.toClass_eq
    let e (V : Type) : (Fin 0 → V) ≃ Unit := Equiv.ofUnique _ _
    apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
    intro x y z
    change (∏ i : Fin 0, T (x i) (y i) (z i)) = (1 : K)
    simp
  have h₁ : (FiniteTensor.ofCoefficients (finiteTensorPower T 1)).toClass =
      (FiniteTensor.ofCoefficients T).toClass := by
    apply FiniteTensor.toClass_eq
    let e (V : Type) : (Fin 1 → V) ≃ V :=
      ⟨fun f => f 0, fun v _ => v, fun f => funext fun i =>
        congrArg f (Subsingleton.elim 0 i), fun _ => rfl⟩
    apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
    intro x y z
    change (∏ i : Fin 1, T (x i) (y i) (z i)) = T (x 0) (y 0) (z 0)
    exact Fin.prod_univ_one _
  induction n with
  | zero => rw [pow_zero]; exact h₀
  | succ n ih => rw [pow_succ, ← ih, ← h₁, ← mk_power_add]

theorem FiniteTensorClass.mk_pow_le_natCast_iff {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) (k r : ℕ) :
    (FiniteTensor.ofCoefficients T).toClass ^ k ≤ (r : FiniteTensorClass K) ↔
      FiniteTensorRankLE (finiteTensorPower T k) r := by
  rw [← mk_power]
  exact le_natCast_iff _ _

theorem finiteTensorAsymptoticRank_lt_iff_class {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) (R : ℝ) (hR : 0 < R) :
    finiteTensorAsymptoticRank T < R ↔
      ∃ n r : ℕ, 0 < n ∧ (FiniteTensor.ofCoefficients T).toClass ^ n ≤
        (r : FiniteTensorClass K) ∧ (r : ℝ) < R^n := by
  simp only [FiniteTensorClass.mk_pow_le_natCast_iff, finiteTensorAsymptoticRank_lt_iff T R hR]

theorem FiniteTensorClass.mk_wordProduct {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (n : ℕ) (T : Fin n → X → Y → Z → K) :
    (FiniteTensor.ofCoefficients (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) =>
      ∏ i, T i (x i) (y i) (z i))).toClass =
      ∏ i, (FiniteTensor.ofCoefficients (T i)).toClass := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    let S : X → Y → Z → K := fun _ _ _ => 1
    have he : finiteTensorPower S 0 = fun _ _ _ => 1 := by
      funext x y z
      simp [finiteTensorPower]
    have h := mk_power S 0
    rw [he,pow_zero] at h
    exact h
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← ih (fun i => T i.succ), mk_mul]
    let e (V : Type) : (Fin (n+1) → V) ≃ V × (Fin n → V) :=
      ⟨fun f => (f 0, fun i => f i.succ), fun p => Fin.cons p.1 p.2,
        by intro f; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp,
        by intro p; simp⟩
    apply FiniteTensor.toClass_eq
    apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
    intro x y z
    exact Fin.prod_univ_succ _

theorem FiniteTensorClass.mk_copies {K X Y Z L : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [DecidableEq L] (T : X → Y → Z → K) :
    (FiniteTensor.ofCoefficients (finiteTensorCopies (L := L) T)).toClass =
      (Fintype.card L : FiniteTensorClass K) * (FiniteTensor.ofCoefficients T).toClass := by
  rw [natCast_eq_diagonal, mk_mul]
  let e (V : Type) : L × V ≃ (Fin (Fintype.card L) × Unit) × V :=
    Equiv.prodCongr ((Fintype.equivFin L).trans (Equiv.prodPUnit _).symm) (Equiv.refl V)
  apply FiniteTensor.toClass_eq
  apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
  intro x y z
  change L × X at x
  change L × Y at y
  change L × Z at z
  change (if x.1 = y.1 ∧ x.1 = z.1 then T x.2 y.2 z.2 else 0) =
    (if Fintype.equivFin L x.1 = Fintype.equivFin L y.1 ∧
      Fintype.equivFin L x.1 = Fintype.equivFin L z.1 then 1 else 0) * T x.2 y.2 z.2
  simp only [Equiv.apply_eq_iff_eq]
  split_ifs <;> simp

private def indexedTensorSum {K X Y Z L : Type} [Zero K] [DecidableEq L]
    (T : L → X → Y → Z → K) : (L × X) → (L × Y) → (L × Z) → K :=
  fun x y z => if x.1 = y.1 ∧ x.1 = z.1 then T x.1 x.2 y.2 z.2 else 0

theorem FiniteTensorClass.mk_indexedSum_fin {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (n : ℕ) (T : Fin n → X → Y → Z → K) :
    (FiniteTensor.ofCoefficients (indexedTensorSum T)).toClass =
      ∑ i, (FiniteTensor.ofCoefficients (T i)).toClass := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    change _ = (FiniteTensor.empty K).toClass
    apply FiniteTensor.toClass_eq
    apply FiniteTensor.mutualRestriction_of_reindex _ _
      (Equiv.equivEmpty (Fin 0 × X)) (Equiv.equivEmpty (Fin 0 × Y)) (Equiv.equivEmpty (Fin 0 × Z))
    intro x _ _
    exact Fin.elim0 x.1
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih (fun i => T i.succ), mk_add]
    let e (V : Type) : V ⊕ (Fin n × V) ≃ Fin (n+1) × V :=
      (Equiv.sumCongr (Equiv.punitProd V).symm (Equiv.refl _)).trans
        ((Equiv.sumProdDistrib Unit (Fin n) V).symm.trans
          (Equiv.prodCongr
            ((Equiv.sumComm Unit (Fin n)).trans
              ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm))
            (Equiv.refl V)))
    have el (V : Type) (v : V) : e V (.inl v) = (0,v) := by
      simp [e]
    have er (V : Type) (v : Fin n × V) : e V (.inr v) = (v.1.succ,v.2) := by
      simp [e]
    symm
    apply FiniteTensor.toClass_eq
    apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
    intro x y z
    change X ⊕ (Fin n × X) at x
    change Y ⊕ (Fin n × Y) at y
    change Z ⊕ (Fin n × Z) at z
    change finiteTensorDirectSum (T 0) (indexedTensorSum (fun i : Fin n => T i.succ)) x y z =
      indexedTensorSum T (e X x) (e Y y) (e Z z)
    have hzero (i : Fin n) : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    cases x <;> cases y <;> cases z <;>
      simp [el,er,finiteTensorDirectSum,indexedTensorSum, Fin.succ_ne_zero,hzero]

theorem FiniteTensorClass.mk_indexedSum {K X Y Z L : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [DecidableEq L]
    (T : L → X → Y → Z → K) :
    (FiniteTensor.ofCoefficients (fun (x : X × L) (y : L × Y) (z : L × Z) =>
      if x.2 = y.1 ∧ y.1 = z.1 then T y.1 x.1 y.2 z.2 else 0)).toClass =
      ∑ l, (FiniteTensor.ofCoefficients (T l)).toClass := by
  let e := Fintype.equivFin L
  let S (l : Fin (Fintype.card L)) := T (e.symm l)
  have he := mk_indexedSum_fin (Fintype.card L) S
  rw [Equiv.sum_comp e.symm (fun l => (FiniteTensor.ofCoefficients (T l)).toClass)] at he
  refine Eq.trans ?_ he
  apply FiniteTensor.toClass_eq
  apply FiniteTensor.mutualRestriction_of_reindex _ _
    ((Equiv.prodComm X L).trans (Equiv.prodCongr e (Equiv.refl X)))
    (Equiv.prodCongr e (Equiv.refl Y)) (Equiv.prodCongr e (Equiv.refl Z))
  intro x y z
  change X × L at x
  change L × Y at y
  change L × Z at z
  change (if x.2 = y.1 ∧ y.1 = z.1 then T y.1 x.1 y.2 z.2 else 0) =
    (if e x.2 = e y.1 ∧ e x.2 = e z.1 then T (e.symm (e x.2)) x.1 y.2 z.2 else 0)
  simp only [Equiv.apply_eq_iff_eq, Equiv.symm_apply_apply]
  by_cases h : x.2 = y.1 <;> simp [h]

/-- A monotone semiring homomorphism supplies the coefficient-level character laws. -/
def FiniteTensorCharacter.ofSemiringHom {K : Type} [CommSemiring K]
    (f : FiniteTensorClass K →+* ℝ) (hf : Monotone f) : FiniteTensorCharacter K where
  value T := f (FiniteTensor.ofCoefficients T).toClass
  nonneg T := by
    rw [← f.map_zero]
    exact hf (FiniteTensorClass.zero_le_all _)
  monotone h := hf ((FiniteTensorClass.mk_le_mk _ _).2 h)
  copies T := by rw [FiniteTensorClass.mk_copies, map_mul, map_natCast]
  directSum T := by rw [FiniteTensorClass.mk_indexedSum, map_sum]
  tensor T S := map_mul f (FiniteTensor.ofCoefficients T).toClass (FiniteTensor.ofCoefficients S).toClass
  wordProduct n T := by rw [FiniteTensorClass.mk_wordProduct, map_prod]
  power T n := by
    change f (FiniteTensor.ofCoefficients (finiteTensorPower T n)).toClass = _
    rw [FiniteTensorClass.mk_power, map_pow]

theorem FiniteTensorCharacter.ofSemiringHom_normalized {K : Type} [CommSemiring K]
    (f : FiniteTensorClass K →+* ℝ) (hf : Monotone f) :
    (FiniteTensorCharacter.ofSemiringHom f hf).value (fun _ _ _ : Unit => (1 : K)) = 1 := by
  change f (1 : FiniteTensorClass K) = 1
  exact map_one f

end APSPResearch

end

-- ported by pkg/scripts/port.py

import Mathlib.Analysis.Complex.ExponentialBounds
import Submission.M39
import Submission.M4
import Submission.M6
import Submission.M79
import Submission.M85
import Submission.M86
import Submission.M89
import Submission.M90
import Submission.M93
import Submission.M95

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Mix_CountsRates` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_classCounts`, layer 1: the rates of an action as finite sums

For a well-formed action (`depth+|owners| = |sizes|`), `actionRates g act (List.ofFn r)` is the
record of `Fin`-indexed sums `rateT`, `rateR`, `rateZ` below (`actionRates_ofFn`).
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate APSPResearch.Mix
open scoped BigOperators
open Classical
noncomputable section

theorem zipWith_sum_getD {α β M : Type*} [AddCommMonoid M] (f : α → β → M) (l1 : List α) (l2 : List β) (n : ℕ)
    (h1 : l1.length = n) (h2 : l2.length = n) (a0 : α) (b0 : β) :
    (List.zipWith f l1 l2).sum = ∑ i : Fin n, f (l1.getD i a0) (l2.getD i b0) := by
  have e : List.zipWith f l1 l2 = List.ofFn fun i : Fin n => f (l1.getD i a0) (l2.getD i b0) := by
    apply List.ext_getElem
    · simp [h1, h2]
    · intro i hi1 hi2
      simp only [List.length_zipWith, h1, h2, min_self] at hi1
      simp only [List.getElem_zipWith, List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ (by rw [h1]; exact hi1),
        List.getD_eq_getElem _ _ (by rw [h2]; exact hi1)]
  rw [e, List.sum_ofFn]

theorem map_zip_sum_getD {α β M : Type*} [AddCommMonoid M] (f : α × β → M) (l1 : List α) (l2 : List β) (n : ℕ)
    (h1 : l1.length = n) (h2 : l2.length = n) (a0 : α) (b0 : β) :
    ((l1.zip l2).map f).sum = ∑ i : Fin n, f (l1.getD i a0, l2.getD i b0) := by
  have e : (l1.zip l2).map f = List.ofFn fun i : Fin n => f (l1.getD i a0, l2.getD i b0) := by
    apply List.ext_getElem
    · simp [h1, h2]
    · intro i hi1 hi2
      simp only [List.length_map, List.length_zip, h1, h2, min_self] at hi1
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ (by rw [h1]; exact hi1),
        List.getD_eq_getElem _ _ (by rw [h2]; exact hi1)]
  rw [e, List.sum_ofFn]

section
variable (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)

/-- Owner rate of shell `d` (`0` on erased shells). -/
def rU (d : ℕ) : ℚ := (List.replicate act.depth (0:ℚ) ++ act.owners).getD d 0
/-- Visibility mask of shell `d`. -/
def rM (d : ℕ) : ℚ :=
  (List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length (1:ℚ)).getD d 0
/-- Size fraction of shell `d`. -/
def rS (d : ℕ) : ℚ := g.sizes.getD d 0

variable (r : Fin g.sizes.length → ℝ)

def rateX : ℝ := ∑ d : Fin g.sizes.length, (rM act d : ℝ)*r d
def rateW : ℝ := ∑ d : Fin g.sizes.length, (rU act d : ℝ)*((rS g d : ℝ)-r d)
def rateP : ℝ := ∑ d : Fin g.sizes.length, (rM act d : ℝ)*((rS g d : ℝ)-r d)
def rateH : ℝ := ∑ d : Fin g.sizes.length, ((rS g d : ℝ)-r d)*binomialEntropy 1 (rU act d)
def rateZ : ℝ := binomialEntropy ((g.c : ℝ)-1+rateX g act r+rateW g act r) (rateW g act r)
def rateT : ℝ := mixTableCost g.c g.v (g.sizes.take act.depth).sum (rateX g act r)+
  (binomialEntropy (rateP g act r) (rateW g act r)-rateH g act r)
def rateR : ℝ := ∑ d : Fin g.sizes.length, mixReadShellCost (rS g d) (rU act d) (rM act d) (r d)

theorem actionRates_ofFn (hlen : act.depth+act.owners.length = g.sizes.length) :
    actionRates g act (List.ofFn r) =
      ⟨rateT g act r, rateR g act r, rateZ g act r, mixOmega act.a act.k+g.xi⟩ := by
  have lu : (List.replicate act.depth (0:ℚ) ++ act.owners).length = g.sizes.length := by
    simp [hlen]
  have lm : (List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length 1).length =
      g.sizes.length := by simp [hlen]
  have lz : ((List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length 1).zip
      (List.replicate act.depth (0:ℚ) ++ act.owners)).length = g.sizes.length := by simp [lu, lm]
  have lr : (List.ofFn r).length = g.sizes.length := List.length_ofFn
  have gz : ∀ d : ℕ, d < g.sizes.length → ((List.replicate act.depth (0:ℚ) ++
      List.replicate act.owners.length 1).zip (List.replicate act.depth (0:ℚ) ++ act.owners)).getD d
      (0,0) = (rM act d, rU act d) := by
    intro d hd
    rw [List.getD_eq_getElem _ _ (by rw [lz]; exact hd), List.getElem_zip]
    simp only [rM, rU]
    rw [List.getD_eq_getElem _ _ (by rw [lm]; exact hd), List.getD_eq_getElem _ _ (by rw [lu]; exact hd)]
  have gr : ∀ d : Fin g.sizes.length, (List.ofFn r).getD d 0 = r d := by
    intro d
    rw [List.getD_eq_getElem _ _ (by rw [lr]; exact d.isLt), List.getElem_ofFn]
  have ls : g.sizes.length = g.sizes.length := rfl
  have gs : ∀ d : Fin g.sizes.length, g.sizes.getD d 0 = rS g d := fun _ => rfl
  have gm : ∀ d : Fin g.sizes.length,
      (List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length 1).getD d 0 = rM act d :=
    fun _ => rfl
  have gu : ∀ d : Fin g.sizes.length,
      (List.replicate act.depth (0:ℚ) ++ act.owners).getD d 0 = rU act d := fun _ => rfl
  -- the pieces
  have hx : mixMaskDot (List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length (1:ℚ))
      (List.ofFn r) = rateX g act r := by
    unfold mixMaskDot rateX
    rw [zipWith_sum_getD _ _ _ _ lm lr 0 0]
    exact Finset.sum_congr rfl fun d _ => by rw [gm d, gr d]
  have hpd : ∀ a : ℚ × ℚ → ℚ, mixProfileDot ((List.replicate act.depth (0:ℚ) ++
      List.replicate act.owners.length (1:ℚ)).zip (List.replicate act.depth (0:ℚ) ++ act.owners)) a
      (List.ofFn r) = ∑ d : Fin g.sizes.length, (a (rM act d, rU act d) : ℝ)*r d := by
    intro a
    unfold mixProfileDot
    rw [zipWith_sum_getD _ _ _ _ lz lr (0,0) 0]
    exact Finset.sum_congr rfl fun d _ => by rw [gz d d.isLt, gr d]
  have hdot : ((mixDot g.sizes (List.replicate act.depth (0:ℚ) ++ act.owners) : ℚ) : ℝ) =
      ∑ d : Fin g.sizes.length, (rS g d : ℝ)*(rU act d : ℝ) := by
    have : mixDot g.sizes (List.replicate act.depth (0:ℚ) ++ act.owners) =
        ∑ d : Fin g.sizes.length, rS g d*rU act d := by
      unfold mixDot
      rw [map_zip_sum_getD _ _ _ _ ls lu 0 0]
      exact Finset.sum_congr rfl fun d _ => by rw [gs d, gu d]
    rw [this]; push_cast; rfl
  have haff : ∀ f : ℚ × ℚ → ℝ, mixAffinePrivateSum g.sizes (List.ofFn r)
      (List.map f ((List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length (1:ℚ)).zip
        (List.replicate act.depth (0:ℚ) ++ act.owners))) =
      ∑ d : Fin g.sizes.length, ((rS g d : ℝ)-r d)*f (rM act d, rU act d) := by
    intro f
    have lmap : (List.map f ((List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length 1).zip
        (List.replicate act.depth 0 ++ act.owners))).length = g.sizes.length := by
      rw [List.length_map, lz]
    unfold mixAffinePrivateSum
    rw [zipWith_sum_getD _ _ _ _ ls lmap 0 (f (0,0)),
      zipWith_sum_getD _ _ _ _ lr lmap 0 (f (0,0)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [List.getD_map, gz d d.isLt, gr d, gs d]
    ring
  have hroute : (List.zipWith mixShellCost ((g.sizes.zip g.sizes).zip
      ((List.replicate act.depth (0:ℚ) ++ act.owners).zip
        (List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length (1:ℚ)))) (List.ofFn r)).sum =
      rateR g act r := by
    have l2 : ((g.sizes.zip g.sizes).zip ((List.replicate act.depth (0:ℚ) ++ act.owners).zip
        (List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length (1:ℚ)))).length =
        g.sizes.length := by simp only [List.length_zip, lu, lm, min_self]
    rw [zipWith_sum_getD _ _ _ _ l2 lr ((0,0),(0,0)) 0]
    unfold rateR
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [gr d, List.getD_eq_getElem _ _ (by rw [l2]; exact d.isLt)]
    simp only [List.getElem_zip]
    rw [← List.getD_eq_getElem _ (0:ℚ), ← List.getD_eq_getElem _ (0:ℚ),
      ← List.getD_eq_getElem _ (0:ℚ)]
    rfl
  unfold actionRates mixRates
  simp only []
  rw [hx, hpd, hpd, hroute, haff, haff, haff, hdot]
  dsimp only
  have eW : ∑ d : Fin g.sizes.length, (rS g d : ℝ)*(rU act d : ℝ) -
      ∑ d : Fin g.sizes.length, (rU act d : ℝ)*r d = rateW g act r := by
    unfold rateW; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have eU : ∑ d : Fin g.sizes.length, ((rS g d : ℝ)-r d)*(rU act d : ℝ) = rateW g act r := by
    unfold rateW; exact Finset.sum_congr rfl fun d _ => by ring
  have eP : ∑ d : Fin g.sizes.length, ((rS g d : ℝ)-r d)*(rM act d : ℝ) = rateP g act r := by
    unfold rateP; exact Finset.sum_congr rfl fun d _ => by ring
  rw [eW, eU, eP]
  rfl

theorem rM_eq (hlen : act.depth+act.owners.length = g.sizes.length) (d : ℕ) (hd : d < g.sizes.length) :
    rM act d = if act.depth ≤ d then 1 else 0 := by
  unfold rM
  split_ifs with h
  · rw [List.getD_append_right _ _ _ _ (by simpa using h)]
    simp only [List.length_replicate]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  · rw [List.getD_append _ _ _ _ (by simp; omega)]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]

theorem rU_eq (d : ℕ) :
    rU act d = if act.depth ≤ d then act.owners.getD (d-act.depth) 0 else 0 := by
  unfold rU
  split_ifs with h
  · rw [List.getD_append_right _ _ _ _ (by simpa using h)]
    simp only [List.length_replicate]
  · rw [List.getD_append _ _ _ _ (by simp; omega)]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]

theorem rU_bounds (hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1) (d : ℕ) : 0 ≤ rU act d ∧ rU act d ≤ 1 := by
  rw [rU_eq]
  split_ifs
  · rw [List.getD_eq_getElem?_getD]
    cases h : act.owners[d-act.depth]? with
    | none => simp
    | some u => simpa using hu u (List.mem_of_getElem? h)
  · simp

theorem rM_bounds (d : ℕ) : 0 ≤ rM act d ∧ rM act d ≤ 1 := by
  unfold rM
  rw [List.getD_eq_getElem?_getD]
  cases h : (List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length (1:ℚ))[d]? with
  | none => simp
  | some u =>
    have := List.mem_of_getElem? h
    simp only [List.mem_append, List.mem_replicate] at this
    rcases this with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp

theorem rS_eq (d : Fin g.sizes.length) : rS g d = g.sizes.get d := by
  unfold rS; rw [List.getD_eq_getElem _ _ d.isLt]; rfl

end

end
end APSPResearch.Frontier

#print axioms APSPResearch.Frontier.actionRates_ofFn

end

/-! ### merged from `FrontierH2_Mix_CountsJensen` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_classCounts`, layer 2: Jensen for the action rates

On the box `0 ≤ r_d ≤ σ_d`, the rates `rateZ`, `rateT`, `rateR` are concave: a weighted mean
of rates is at most the rate of the weighted mean profile (`rateZ_jensen` etc.).
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate APSPResearch.Mix
open scoped BigOperators
open Classical
noncomputable section

section
variable (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)

/-- The weighted mean profile. -/
def avgP {I : Type*} [Fintype I] (w : I → ℝ) (x : I → Fin g.sizes.length → ℝ) :
    Fin g.sizes.length → ℝ := fun d => ∑ i, w i*x i d

/-- The box of profiles. -/
def InBox (r : Fin g.sizes.length → ℝ) : Prop := ∀ d, 0 ≤ r d ∧ r d ≤ (rS g d : ℝ)

variable {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
  (x : I → Fin g.sizes.length → ℝ)

include hw1 in
/-- Weighted means commute with affine forms. -/
theorem wsum_affine (a : ℝ) (b : Fin g.sizes.length → ℝ) :
    ∑ i, w i*(a+∑ d : Fin g.sizes.length, b d*x i d) = a+∑ d : Fin g.sizes.length, b d*avgP g w x d := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, avgP,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => by ring

include hw1 in
theorem rateX_avg : rateX g act (avgP g w x) = ∑ i, w i*rateX g act (x i) := by
  have := wsum_affine g w hw1 x 0 (fun d => (rM act d : ℝ))
  simp only [zero_add] at this
  unfold rateX; rw [← this]

include hw1 in
theorem rateW_avg : rateW g act (avgP g w x) = ∑ i, w i*rateW g act (x i) := by
  have := wsum_affine g w hw1 x (∑ d : Fin g.sizes.length, (rU act d : ℝ)*(rS g d : ℝ)) (fun d => -(rU act d : ℝ))
  unfold rateW
  have e : ∀ y : Fin g.sizes.length → ℝ, ∑ d : Fin g.sizes.length, (rU act d : ℝ)*((rS g d : ℝ)-y d) =
      (∑ d : Fin g.sizes.length, (rU act d : ℝ)*(rS g d : ℝ))+∑ d : Fin g.sizes.length, -(rU act d : ℝ)*y d := by
    intro y; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun d _ => by ring
  rw [e, ← this]
  exact Finset.sum_congr rfl fun i _ => by rw [e]

include hw1 in
theorem rateP_avg : rateP g act (avgP g w x) = ∑ i, w i*rateP g act (x i) := by
  have := wsum_affine g w hw1 x (∑ d : Fin g.sizes.length, (rM act d : ℝ)*(rS g d : ℝ)) (fun d => -(rM act d : ℝ))
  unfold rateP
  have e : ∀ y : Fin g.sizes.length → ℝ, ∑ d : Fin g.sizes.length, (rM act d : ℝ)*((rS g d : ℝ)-y d) =
      (∑ d : Fin g.sizes.length, (rM act d : ℝ)*(rS g d : ℝ))+∑ d : Fin g.sizes.length, -(rM act d : ℝ)*y d := by
    intro y; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun d _ => by ring
  rw [e, ← this]
  exact Finset.sum_congr rfl fun i _ => by rw [e]

include hw1 in
theorem rateH_avg : rateH g act (avgP g w x) = ∑ i, w i*rateH g act (x i) := by
  have := wsum_affine g w hw1 x (∑ d : Fin g.sizes.length, (rS g d : ℝ)*binomialEntropy 1 (rU act d))
    (fun d => -binomialEntropy 1 (rU act d))
  unfold rateH
  have e : ∀ y : Fin g.sizes.length → ℝ, ∑ d : Fin g.sizes.length, ((rS g d : ℝ)-y d)*binomialEntropy 1 (rU act d) =
      (∑ d : Fin g.sizes.length, (rS g d : ℝ)*binomialEntropy 1 (rU act d))+∑ d : Fin g.sizes.length, -binomialEntropy 1 (rU act d)*y d := by
    intro y; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun d _ => by ring
  rw [e, ← this]
  exact Finset.sum_congr rfl fun i _ => by rw [e]

theorem take_sum_eq_q (k : ℕ) : (g.sizes.take k).sum =
    ∑ d : Fin g.sizes.length, if d.val < k then rS g d else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < g.sizes.length
    · rw [List.sum_take_succ _ _ hk, ih]
      have e : g.sizes[k] = ∑ d : Fin g.sizes.length, if d = ⟨k, hk⟩ then rS g d else 0 := by
        rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte, rS]
        rw [List.getD_eq_getElem _ _ hk]
      rw [e, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h1 : d.val < k
      · have : d ≠ ⟨k, hk⟩ := fun h => by rw [h] at h1; exact lt_irrefl _ h1
        simp [h1, Nat.lt_succ_of_lt h1, this]
      · by_cases h2 : d.val = k
        · have : d = ⟨k, hk⟩ := Fin.ext h2
          simp [h1, h2, this]
        · have : d ≠ ⟨k, hk⟩ := fun h => h2 (by rw [h])
          have h3 : ¬ d.val < k+1 := by omega
          simp [h1, h3, this]
    · rw [List.take_of_length_le (show g.sizes.length ≤ k+1 by omega)]
      rw [List.take_of_length_le (show g.sizes.length ≤ k by omega)] at ih
      rw [ih]
      exact Finset.sum_congr rfl fun d _ => by
        have : d.val < k := by omega
        have : d.val < k+1 := by omega
        simp [*]

/-- Sizes of the erased prefix and of the visible shells. -/
theorem take_sum_eq (k : ℕ) : (((g.sizes.take k).sum : ℚ) : ℝ) =
    ∑ d : Fin g.sizes.length, if d.val < k then (rS g d : ℝ) else 0 := by
  rw [take_sum_eq_q]; push_cast
  exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp

theorem one_sub_take (hs : g.sizes.sum = 1) (hlen : act.depth+act.owners.length = g.sizes.length) :
    1-(((g.sizes.take act.depth).sum : ℚ) : ℝ) = ∑ d : Fin g.sizes.length, (rM act d : ℝ)*(rS g d : ℝ) := by
  have h1 : (1:ℝ) = ∑ d : Fin g.sizes.length, (rS g d : ℝ) := by
    have := take_sum_eq g g.sizes.length
    rw [List.take_length, hs] at this
    push_cast at this
    rw [this]; exact Finset.sum_congr rfl fun d _ => by simp [d.isLt]
  rw [h1, take_sum_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [rM_eq g act hlen d d.isLt]
  split_ifs <;> first | omega | (push_cast; ring)

theorem rU_le_rM (hlen : act.depth+act.owners.length = g.sizes.length)
    (hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1) (d : Fin g.sizes.length) : rU act d ≤ rM act d := by
  rw [rM_eq g act hlen d d.isLt]
  have := (rU_bounds act hu d).2
  rw [rU_eq] at this ⊢
  split_ifs at this ⊢ <;> simp_all

section dom
variable (hlen : act.depth+act.owners.length = g.sizes.length)
  (hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1) {r : Fin g.sizes.length → ℝ} (hr : InBox g r)
include hlen hu hr

theorem rateX_nonneg : 0 ≤ rateX g act r :=
  Finset.sum_nonneg fun d _ => mul_nonneg (by exact_mod_cast (rM_bounds act d).1) (hr d).1

theorem rateW_nonneg : 0 ≤ rateW g act r :=
  Finset.sum_nonneg fun d _ => mul_nonneg (by exact_mod_cast (rU_bounds act hu d).1)
    (sub_nonneg.2 (hr d).2)

theorem rateW_le_P : rateW g act r ≤ rateP g act r :=
  Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast rU_le_rM g act hlen hu d) (sub_nonneg.2 (hr d).2)

end dom

variable (hlen : act.depth+act.owners.length = g.sizes.length)
  (hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1) (hc : 1 ≤ g.c) (hs : g.sizes.sum = 1)
  (hbox : ∀ i, InBox g (x i))

include hw hw1 hlen hu hc hbox in
theorem rateZ_jensen : ∑ i, w i*rateZ g act (x i) ≤ rateZ g act (avgP g w x) := by
  unfold rateZ
  rw [rateX_avg g act w hw1 x, rateW_avg g act w hw1 x]
  have hc' : (1:ℝ) ≤ g.c := by exact_mod_cast hc
  have := binomialEntropy_weighted_sum_le w
    (fun i => (g.c : ℝ)-1+rateX g act (x i)+rateW g act (x i)) (fun i => rateW g act (x i)) hw hw1
    (fun i => rateW_nonneg g act hlen hu (hbox i))
    (fun i => by linarith [rateX_nonneg g act hlen hu (hbox i)])
  refine this.trans (le_of_eq ?_)
  congr 1
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1,
    one_mul]

include hw hw1 hlen hu hc hs hbox in
theorem rateT_jensen : ∑ i, w i*rateT g act (x i) ≤ rateT g act (avgP g w x) := by
  unfold rateT mixTableCost
  rw [rateX_avg g act w hw1 x, rateW_avg g act w hw1 x, rateP_avg g act w hw1 x,
    rateH_avg g act w hw1 x]
  have hc' : (1:ℝ) ≤ g.c := by exact_mod_cast hc
  have hP : ∀ y, 1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-rateX g act y = rateP g act y := by
    intro y
    rw [one_sub_take g act hs hlen]
    unfold rateX rateP; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hk1 : ∀ i, 0 ≤ 1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-rateX g act (x i) := by
    intro i; rw [hP]
    exact le_trans (rateW_nonneg g act hlen hu (hbox i)) (rateW_le_P g act hlen hu (hbox i))
  have hk2 : ∀ i, 1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-rateX g act (x i) ≤
      (g.c : ℝ)-(((g.sizes.take act.depth).sum : ℚ) : ℝ) := by
    intro i; linarith [rateX_nonneg g act hlen hu (hbox i)]
  have j1 := binomialEntropy_weighted_sum_le w
    (fun _ => (g.c : ℝ)-(((g.sizes.take act.depth).sum : ℚ) : ℝ))
    (fun i => 1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-rateX g act (x i)) hw hw1 hk1 hk2
  have eA : ∑ i, w i*((g.c : ℝ)-(((g.sizes.take act.depth).sum : ℚ) : ℝ)) =
      (g.c : ℝ)-(((g.sizes.take act.depth).sum : ℚ) : ℝ) := by rw [← Finset.sum_mul, hw1, one_mul]
  have eB : ∑ i, w i*(1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-rateX g act (x i)) =
      1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-∑ i, w i*rateX g act (x i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  rw [eA, eB] at j1
  have j2 := binomialEntropy_weighted_sum_le w (fun i => rateP g act (x i))
    (fun i => rateW g act (x i)) hw hw1 (fun i => rateW_nonneg g act hlen hu (hbox i))
    (fun i => rateW_le_P g act hlen hu (hbox i))
  have e2 : ∑ i, w i*(binomialEntropy g.c ((g.sizes.take act.depth).sum : ℚ)-
      binomialEntropy 1 ((g.sizes.take act.depth).sum : ℚ)-binomialEntropy g.c (1-(g.v : ℝ))-
      2*((g.v : ℝ)-rateX g act (x i))+binomialEntropy ((g.c : ℝ)-(((g.sizes.take act.depth).sum : ℚ) : ℝ))
        (1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-rateX g act (x i))+
      (binomialEntropy (rateP g act (x i)) (rateW g act (x i))-rateH g act (x i))) =
      (binomialEntropy g.c ((g.sizes.take act.depth).sum : ℚ)-
      binomialEntropy 1 ((g.sizes.take act.depth).sum : ℚ)-binomialEntropy g.c (1-(g.v : ℝ))-
      2*((g.v : ℝ)-∑ i, w i*rateX g act (x i)))+
      ∑ i, w i*binomialEntropy ((g.c : ℝ)-(((g.sizes.take act.depth).sum : ℚ) : ℝ))
        (1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-rateX g act (x i))+
      (∑ i, w i*binomialEntropy (rateP g act (x i)) (rateW g act (x i))-
        ∑ i, w i*rateH g act (x i)) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hw1, one_mul, Finset.mul_sum]
    ring
  rw [e2]
  linarith

include hw hw1 hlen hu hbox in
theorem rateR_jensen : ∑ i, w i*rateR g act (x i) ≤ rateR g act (avgP g w x) := by
  unfold rateR mixReadShellCost
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun d _ => ?_
  have hm := rM_bounds act d
  have hu' := rU_bounds act hu d
  have hm0 : (0:ℝ) ≤ rM act d := by exact_mod_cast hm.1
  have hu0 : (0:ℝ) ≤ rU act d := by exact_mod_cast hu'.1
  have hu1 : (rU act d : ℝ) ≤ 1 := by exact_mod_cast hu'.2
  have j := binomialEntropy_weighted_sum_le w (fun _ => (rS g d : ℝ))
    (fun i => x i d+(rU act d : ℝ)*((rS g d : ℝ)-x i d)) hw hw1
    (fun i => by have := hbox i d; nlinarith)
    (fun i => by have := hbox i d; nlinarith)
  rw [← Finset.sum_mul, hw1, one_mul] at j
  have e : ∑ i, w i*(x i d+(rU act d : ℝ)*((rS g d : ℝ)-x i d)) =
      avgP g w x d+(rU act d : ℝ)*((rS g d : ℝ)-avgP g w x d) := by
    calc ∑ i, w i*(x i d+(rU act d : ℝ)*((rS g d : ℝ)-x i d))
        = ∑ i, ((1-(rU act d : ℝ))*(w i*x i d)+((rU act d : ℝ)*(rS g d : ℝ))*w i) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (1-(rU act d : ℝ))*∑ i, w i*x i d+((rU act d : ℝ)*(rS g d : ℝ))*∑ i, w i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [hw1]; unfold avgP; ring
  rw [e] at j
  have e2 : ∑ i, w i*((rM act d : ℝ)*(binomialEntropy (rS g d : ℝ)
      (x i d+(rU act d : ℝ)*((rS g d : ℝ)-x i d))-((rS g d : ℝ)-x i d)*binomialEntropy 1 (rU act d)+
      2*x i d)) = (rM act d : ℝ)*(∑ i, w i*binomialEntropy (rS g d : ℝ)
      (x i d+(rU act d : ℝ)*((rS g d : ℝ)-x i d))-((rS g d : ℝ)-avgP g w x d)*binomialEntropy 1 (rU act d)+
      2*avgP g w x d) := by
    calc _ = ∑ i, ((rM act d : ℝ)*(w i*binomialEntropy (rS g d : ℝ)
            (x i d+(rU act d : ℝ)*((rS g d : ℝ)-x i d)))+
          ((rM act d : ℝ)*binomialEntropy 1 (rU act d)+2*(rM act d : ℝ))*(w i*x i d)-
          ((rM act d : ℝ)*(rS g d : ℝ)*binomialEntropy 1 (rU act d))*w i) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (rM act d : ℝ)*∑ i, w i*binomialEntropy (rS g d : ℝ)
            (x i d+(rU act d : ℝ)*((rS g d : ℝ)-x i d))+
          ((rM act d : ℝ)*binomialEntropy 1 (rU act d)+2*(rM act d : ℝ))*∑ i, w i*x i d-
          ((rM act d : ℝ)*(rS g d : ℝ)*binomialEntropy 1 (rU act d))*∑ i, w i := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
      _ = _ := by rw [hw1]; unfold avgP; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left (by linarith) hm0

end

section cont
variable (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)

theorem rateX_cont : Continuous (rateX g act) := by
  unfold rateX; fun_prop
theorem rateW_cont : Continuous (rateW g act) := by
  unfold rateW; fun_prop
theorem rateP_cont : Continuous (rateP g act) := by
  unfold rateP; fun_prop
theorem rateH_cont : Continuous (rateH g act) := by
  unfold rateH; fun_prop

theorem rateZ_cont : Continuous (rateZ g act) := by
  unfold rateZ
  exact continuous_binomialEntropy_comp
    ((continuous_const.add (rateX_cont g act)).add (rateW_cont g act)) (rateW_cont g act)

theorem rateT_cont : Continuous (rateT g act) := by
  unfold rateT mixTableCost
  refine Continuous.add ?_ (((continuous_binomialEntropy_comp (rateP_cont g act)
    (rateW_cont g act))).sub (rateH_cont g act))
  refine Continuous.add ?_ (continuous_binomialEntropy_comp continuous_const
    (continuous_const.sub (rateX_cont g act)))
  exact continuous_const.sub (continuous_const.mul (continuous_const.sub (rateX_cont g act)))

theorem rateR_cont : Continuous (rateR g act) := by
  unfold rateR mixReadShellCost
  refine continuous_finsetSum _ fun d _ => continuous_const.mul ?_
  refine Continuous.add (Continuous.sub (continuous_binomialEntropy_comp continuous_const ?_) ?_) ?_
  · exact (continuous_apply d).add (continuous_const.mul (continuous_const.sub (continuous_apply d)))
  · exact (continuous_const.sub (continuous_apply d)).mul continuous_const
  · exact continuous_const.mul (continuous_apply d)

end cont

end
end APSPResearch.Frontier
#print axioms APSPResearch.Frontier.rateH_avg
#print axioms APSPResearch.Frontier.rateZ_jensen
#print axioms APSPResearch.Frontier.rateT_jensen
#print axioms APSPResearch.Frontier.rateR_jensen
#print axioms APSPResearch.Frontier.rateR_cont
#print axioms APSPResearch.Frontier.rateT_cont
#print axioms APSPResearch.Frontier.rateZ_cont

end

/-! ### merged from `FrontierH2_Mix_CountsUnit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_classCounts`, layer 3: one unit

A unit `U` matching the geometry `g` (`sizes t = ⌊cum_t·h⌋`, `|n-c·h| ≤ 2`), an action, and a
profile `ρ ≤ shellSize`. Its counts are at most `2^(h·(rate(r̃)+η))`, where `r̃ d = min(ρ_d/h, σ_d)`
is the clamped normalized profile.

Part 1: geometry deviations (`shell_dev`, `prefix_dev`).
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate APSPResearch.Mix
open scoped BigOperators
open Classical
noncomputable section

/-- Uniform continuity of the binomial entropy on a box. -/
theorem bE_uc (R η : ℝ) (hη : 0 < η) : ∃ δ > 0, ∀ a b a' b' : ℝ, |a| ≤ R → |b| ≤ R → |a'| ≤ R →
    |b'| ≤ R → |a-a'| ≤ δ → |b-b'| ≤ δ → binomialEntropy a b ≤ binomialEntropy a' b'+η := by
  obtain ⟨δ, hδ, h⟩ := uc_box (fun p : Fin 2 → ℝ => binomialEntropy (p 0) (p 1))
    (continuous_binomialEntropy_comp (continuous_apply 0) (continuous_apply 1)) R η hη
  refine ⟨δ, hδ, fun a b a' b' ha hb ha' hb' h1 h2 => ?_⟩
  have := h ![a, b] ![a', b'] (fun i => by fin_cases i <;> simpa) (fun i => by fin_cases i <;> simpa)
    (fun i => by fin_cases i <;> simpa)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  linarith [le_abs_self (binomialEntropy a b-binomialEntropy a' b')]

section geo
variable (g : PriceTreeReplay.Geometry) (U : UnitSpec) (hL : U.L+1 = g.sizes.length)
  (hsz : ∀ t ≤ U.L, U.sizes t = ⌊(((g.sizes.take t).sum : ℚ) : ℝ)*U.h⌋₊)
  (hs : g.sizes.sum = 1) (hnn : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)

/-- Index of a unit shell among the geometry's shells. -/
def shI (d : Fin (U.L+1)) : Fin g.sizes.length := Fin.cast hL d

include hnn in
theorem cum_nonneg (t : ℕ) : (0:ℝ) ≤ (((g.sizes.take t).sum : ℚ) : ℝ) := by
  rw [take_sum_eq]
  refine Finset.sum_nonneg fun d _ => ?_
  split_ifs
  · rw [rS_eq]; exact_mod_cast hnn d
  · rfl

include hnn in
theorem cum_mono (t : ℕ) : (((g.sizes.take t).sum : ℚ) : ℝ) ≤ (((g.sizes.take (t+1)).sum : ℚ) : ℝ) := by
  rw [take_sum_eq, take_sum_eq]
  refine Finset.sum_le_sum fun d _ => ?_
  split_ifs <;> first | rfl | omega | (rw [rS_eq]; exact_mod_cast hnn d)

theorem cum_succ (d : Fin g.sizes.length) : (((g.sizes.take (d.val+1)).sum : ℚ) : ℝ) =
    (((g.sizes.take d.val).sum : ℚ) : ℝ)+(rS g d : ℝ) := by
  rw [List.sum_take_succ _ _ d.isLt, rS_eq]; push_cast; rfl

include hs in
theorem cum_full : (((g.sizes.take g.sizes.length).sum : ℚ) : ℝ) = 1 := by
  rw [List.take_length, hs]; simp

theorem floor_dev (x : ℝ) (hx : 0 ≤ x) : |(⌊x⌋₊ : ℝ)-x| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [Nat.floor_le hx, Nat.lt_floor_add_one x]

include hsz hnn in
theorem prefix_dev (t : ℕ) (ht : t ≤ U.L) :
    |(U.sizes t : ℝ)-(((g.sizes.take t).sum : ℚ) : ℝ)*U.h| ≤ 1 := by
  rw [hsz t ht]
  exact floor_dev _ (mul_nonneg (cum_nonneg g hnn t) (Nat.cast_nonneg _))

include hsz hs hnn in
theorem shell_dev (d : Fin (U.L+1)) :
    |(U.shellSize d : ℝ)-(rS g (shI g U hL d) : ℝ)*U.h| ≤ 1 := by
  have hσ := cum_succ g (shI g U hL d)
  simp only [shI, Fin.val_cast] at hσ
  unfold UnitSpec.shellSize
  split_ifs with h
  · have hm : U.sizes d.val ≤ U.sizes (d.val+1) := U.hmono (Nat.le_succ _)
    rw [Nat.cast_sub hm, hsz _ (by omega), hsz _ (by omega)]
    have a1 := Nat.floor_le (mul_nonneg (cum_nonneg g hnn (d.val+1)) (Nat.cast_nonneg U.h))
    have a2 := Nat.lt_floor_add_one ((((g.sizes.take (d.val+1)).sum : ℚ) : ℝ)*U.h)
    have b1 := Nat.floor_le (mul_nonneg (cum_nonneg g hnn d.val) (Nat.cast_nonneg U.h))
    have b2 := Nat.lt_floor_add_one ((((g.sizes.take d.val).sum : ℚ) : ℝ)*U.h)
    have hv : ((shI g U hL d : Fin g.sizes.length) : ℕ) = d.val := rfl
    rw [hv, hσ]
    rw [hσ] at a1 a2
    rw [abs_le]; constructor <;> linarith
  · have hdL : d.val = U.L := by omega
    have hm : U.sizes U.L ≤ U.h := U.hsize
    rw [Nat.cast_sub hm, hsz _ le_rfl]
    have hfull := cum_full g hs
    rw [← hL] at hfull
    have e : (((g.sizes.take (U.L+1)).sum : ℚ) : ℝ) = (((g.sizes.take U.L).sum : ℚ) : ℝ)+
        (rS g (shI g U hL d) : ℝ) := by rw [← hdL]; exact hσ
    rw [hfull] at e
    have b1 := Nat.floor_le (mul_nonneg (cum_nonneg g hnn U.L) (Nat.cast_nonneg U.h))
    have b2 := Nat.lt_floor_add_one ((((g.sizes.take U.L).sum : ℚ) : ℝ)*U.h)
    have : (rS g (shI g U hL d) : ℝ) = 1-(((g.sizes.take U.L).sum : ℚ) : ℝ) := by linarith
    rw [this, abs_le]; constructor <;> nlinarith

end geo

section act
variable (g : PriceTreeReplay.Geometry) (U : UnitSpec) (hL : U.L+1 = g.sizes.length)
  (act : PriceTreeReplay.Action) (hlen : act.depth+act.owners.length = g.sizes.length)
  (hdep : act.depth < g.sizes.length) (hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1)
  (ρ : Fin (U.L+1) → ℕ) (hρ : ∀ d, ρ d ≤ U.shellSize d)

include hL hdep in
theorem uact_j : (unitActOf U ρ act).j = act.depth := by
  show min act.depth U.L = act.depth
  exact min_eq_left (by omega)

include hL hdep hu hρ in
theorem uact_w_dev (d : Fin (U.L+1)) :
    |((unitActOf U ρ act).w d : ℝ)-(rU act d : ℝ)*((U.shellSize d : ℝ)-ρ d)| ≤ 1 := by
  have hj : min act.depth U.L = act.depth := min_eq_left (by omega)
  show |((if min act.depth U.L ≤ d.val then
      min ⌊act.owners.getD (d.val-min act.depth U.L) 0*((U.shellSize d-ρ d : ℕ) : ℚ)⌋₊
        (U.shellSize d-ρ d) else 0 : ℕ) : ℝ)-_| ≤ 1
  rw [hj, rU_eq]
  split_ifs with h
  · set q := act.owners.getD (d.val-act.depth) 0 with hq
    have hq01 : 0 ≤ q ∧ q ≤ 1 := by
      have := rU_bounds act hu d.val
      rw [rU_eq, if_pos h] at this; exact this
    set m := U.shellSize d-ρ d with hm
    have hqm : ⌊q*(m : ℚ)⌋₊ ≤ m := by
      have : q*(m : ℚ) ≤ m := by nlinarith [hq01.2, (Nat.cast_nonneg m : (0:ℚ) ≤ m)]
      exact_mod_cast (Nat.floor_le_floor this).trans (by simp)
    rw [min_eq_left hqm]
    have hmr : ((U.shellSize d : ℝ)-ρ d) = (m : ℝ) := by rw [hm, Nat.cast_sub (hρ d)]
    rw [hmr]
    have h0 : (0:ℚ) ≤ q*m := mul_nonneg hq01.1 (Nat.cast_nonneg _)
    have f1 := Nat.floor_le h0
    have f2 := Nat.lt_floor_add_one (q*(m : ℚ))
    have f1' : ((⌊q*(m : ℚ)⌋₊ : ℚ) : ℝ) ≤ ((q*m : ℚ) : ℝ) := by exact_mod_cast f1
    have f2' : ((q*m : ℚ) : ℝ) < ((⌊q*(m : ℚ)⌋₊ : ℚ) : ℝ)+1 := by exact_mod_cast f2
    push_cast at f1' f2' ⊢
    rw [abs_le]; constructor <;> linarith
  · simp

/-- The clamped normalized profile. -/
def rtP (d : Fin g.sizes.length) : ℝ :=
  min ((ρ (Fin.cast hL.symm d) : ℝ)/U.h) (rS g d)

theorem rtP_box (hnn : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i) : InBox g (rtP g U hL ρ) := by
  intro d
  refine ⟨le_min (by positivity) ?_, min_le_right _ _⟩
  rw [rS_eq]; exact_mod_cast hnn d

end act

theorem sum_rS (g : PriceTreeReplay.Geometry) (hs : g.sizes.sum = 1) :
    ∑ d : Fin g.sizes.length, (rS g d : ℝ) = 1 := by
  have := take_sum_eq g g.sizes.length
  rw [List.take_length, hs] at this
  push_cast at this
  rw [this]; exact Finset.sum_congr rfl fun d _ => by simp [d.isLt]

section dev
variable (g : PriceTreeReplay.Geometry) (U : UnitSpec) (hL : U.L+1 = g.sizes.length)
  (hsz : ∀ t ≤ U.L, U.sizes t = ⌊(((g.sizes.take t).sum : ℚ) : ℝ)*U.h⌋₊)
  (hs : g.sizes.sum = 1) (hnn : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)
  (act : PriceTreeReplay.Action) (hlen : act.depth+act.owners.length = g.sizes.length)
  (hdep : act.depth < g.sizes.length) (hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1)
  (ρ : Fin (U.L+1) → ℕ) (hρ : ∀ d, ρ d ≤ U.shellSize d) (hpos : 0 < U.h)

theorem sum_shI (F : Fin g.sizes.length → ℝ) :
    ∑ d', F d' = ∑ d : Fin (U.L+1), F (shI g U hL d) :=
  (Fintype.sum_equiv (finCongr hL) _ _ fun _ => rfl).symm

include hsz hs hnn hpos in
theorem dev_s (d : Fin (U.L+1)) :
    |(U.shellSize d : ℝ)/U.h-(rS g (shI g U hL d) : ℝ)| ≤ 1/U.h := by
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have := shell_dev g U hL hsz hs hnn d
  rw [show (U.shellSize d : ℝ)/U.h-(rS g (shI g U hL d) : ℝ) =
    ((U.shellSize d : ℝ)-(rS g (shI g U hL d) : ℝ)*U.h)/U.h by field_simp, abs_div,
    abs_of_pos hh]
  exact div_le_div_of_nonneg_right this hh.le

include hsz hs hnn hρ hpos in
theorem dev_r (d : Fin (U.L+1)) :
    |(ρ d : ℝ)/U.h-rtP g U hL ρ (shI g U hL d)| ≤ 1/U.h := by
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hs' := dev_s g U hL hsz hs hnn hpos d
  have hρ' : (ρ d : ℝ)/U.h ≤ (U.shellSize d : ℝ)/U.h :=
    div_le_div_of_nonneg_right (by exact_mod_cast hρ d) hh.le
  have e : (ρ (Fin.cast hL.symm (shI g U hL d)) : ℝ) = ρ d := rfl
  unfold rtP; rw [e]
  rcases le_total ((ρ d : ℝ)/U.h) (rS g (shI g U hL d)) with h | h
  · rw [min_eq_left h, sub_self, abs_zero]; positivity
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    rw [abs_le] at hs'; linarith [hs'.2]

include hsz hs hnn hρ hL hdep hu hpos in
theorem dev_w (d : Fin (U.L+1)) :
    |((unitActOf U ρ act).w d : ℝ)/U.h-(rU act d : ℝ)*((rS g (shI g U hL d) : ℝ)-
      rtP g U hL ρ (shI g U hL d))| ≤ 3/U.h := by
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have h1 := uact_w_dev g U hL act hdep hu ρ hρ d
  have h2 := dev_s g U hL hsz hs hnn hpos d
  have h3 := dev_r g U hL hsz hs hnn ρ hρ hpos d
  have hub := rU_bounds act hu d
  have hu0 : (0:ℝ) ≤ rU act d := by exact_mod_cast hub.1
  have hu1 : (rU act d : ℝ) ≤ 1 := by exact_mod_cast hub.2
  have e1 : ((unitActOf U ρ act).w d : ℝ)/U.h-(rU act d : ℝ)*((rS g (shI g U hL d) : ℝ)-
      rtP g U hL ρ (shI g U hL d)) =
      (((unitActOf U ρ act).w d : ℝ)-(rU act d : ℝ)*((U.shellSize d : ℝ)-ρ d))/U.h+
      (rU act d : ℝ)*(((U.shellSize d : ℝ)/U.h-(rS g (shI g U hL d) : ℝ))-
        ((ρ d : ℝ)/U.h-rtP g U hL ρ (shI g U hL d))) := by field_simp; ring
  rw [e1]
  have a1 : |(((unitActOf U ρ act).w d : ℝ)-(rU act d : ℝ)*((U.shellSize d : ℝ)-ρ d))/U.h| ≤
      1/U.h := by
    rw [abs_div, abs_of_pos hh]; exact div_le_div_of_nonneg_right h1 hh.le
  have a2 : |(rU act d : ℝ)*(((U.shellSize d : ℝ)/U.h-(rS g (shI g U hL d) : ℝ))-
      ((ρ d : ℝ)/U.h-rtP g U hL ρ (shI g U hL d)))| ≤ 2/U.h := by
    rw [abs_mul, abs_of_nonneg hu0]
    have := abs_sub _ _ |>.trans (add_le_add h2 h3)
    have : |((U.shellSize d : ℝ)/U.h-(rS g (shI g U hL d) : ℝ))-
      ((ρ d : ℝ)/U.h-rtP g U hL ρ (shI g U hL d))| ≤ 2/U.h := by
      refine (abs_sub _ _).trans ?_; rw [show (2:ℝ)/U.h = 1/U.h+1/U.h by ring]
      exact add_le_add h2 h3
    calc (rU act d : ℝ)*_ ≤ 1*(2/U.h) := mul_le_mul hu1 this (abs_nonneg _) zero_le_one
      _ = 2/U.h := one_mul _
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (1:ℝ)/U.h+2/U.h := add_le_add a1 a2
    _ = (3:ℝ)/U.h := by ring

include hsz hs hnn hρ hL hdep hu hpos in
theorem devW : |((unitActOf U ρ act).wsum : ℝ)/U.h-rateW g act (rtP g U hL ρ)| ≤
    3*(U.L+1)/U.h := by
  unfold rateW UnitAct.wsum
  rw [sum_shI g U hL, Nat.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun d _ => dev_w g U hL hsz hs hnn act hdep hu ρ hρ hpos d).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring_nf; rfl

/-- The key count of `unitSys_keys_le`. -/
def keyN : ℕ := (U.n-U.h)+∑ d : Fin (U.L+1),
  if (unitActOf U ρ act).j ≤ d.val then ρ d+(unitActOf U ρ act).w d else 0

include hL hdep hlen in
theorem keyN_cast : (keyN U act ρ : ℝ) = ((U.n-U.h : ℕ) : ℝ)+∑ d : Fin (U.L+1),
    ((rM act d : ℝ)*ρ d+((unitActOf U ρ act).w d : ℝ)) := by
  unfold keyN
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [uact_j g U hL act hdep ρ, rM_eq g act hlen d (by omega)]
  split_ifs with h
  · push_cast; ring
  · have := (unitActOf U ρ act).hw d (by rw [uact_j g U hL act hdep ρ]; omega)
    rw [this]; simp

include hsz hs hnn hρ hL hdep hu hpos hlen in
theorem devN (K : ℝ) (hn : |(U.n : ℝ)-(g.c : ℝ)*U.h| ≤ K) :
    |(keyN U act ρ : ℝ)/U.h-((g.c : ℝ)-1+rateX g act (rtP g U hL ρ)+
      rateW g act (rtP g U hL ρ))| ≤ (4*(U.L+1)+K)/U.h := by
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hW := devW g U hL hsz hs hnn act hdep hu ρ hρ hpos
  rw [keyN_cast g U hL act hlen hdep ρ, Nat.cast_sub U.hh]
  have eX : rateX g act (rtP g U hL ρ) = ∑ d : Fin (U.L+1), (rM act d : ℝ)*rtP g U hL ρ (shI g U hL d) := by
    unfold rateX; rw [sum_shI g U hL]; rfl
  have hX : |(∑ d : Fin (U.L+1), (rM act d : ℝ)*ρ d)/U.h-rateX g act (rtP g U hL ρ)| ≤ (U.L+1)/U.h := by
    rw [eX, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ d : Fin (U.L+1), |(rM act d : ℝ)*ρ d/U.h-(rM act d : ℝ)*rtP g U hL ρ (shI g U hL d)| ≤
        1/U.h := by
      intro d
      have hm := rM_bounds act d
      have hm0 : (0:ℝ) ≤ rM act d := by exact_mod_cast hm.1
      have hm1 : (rM act d : ℝ) ≤ 1 := by exact_mod_cast hm.2
      rw [show (rM act d : ℝ)*ρ d/U.h-(rM act d : ℝ)*rtP g U hL ρ (shI g U hL d) =
        (rM act d : ℝ)*((ρ d : ℝ)/U.h-rtP g U hL ρ (shI g U hL d)) by ring, abs_mul, abs_of_nonneg hm0]
      calc (rM act d : ℝ)*_ ≤ 1*(1/U.h) :=
            mul_le_mul hm1 (dev_r g U hL hsz hs hnn ρ hρ hpos d) (abs_nonneg _) zero_le_one
        _ = 1/U.h := one_mul _
    refine (Finset.sum_le_sum fun d _ => this d).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hN : |((U.n : ℝ)-U.h)/U.h-((g.c : ℝ)-1)| ≤ K/U.h := by
    rw [show ((U.n : ℝ)-U.h)/U.h-((g.c : ℝ)-1) = ((U.n : ℝ)-(g.c : ℝ)*U.h)/U.h by field_simp; ring,
      abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right hn hh.le
  have hWs : (((unitActOf U ρ act).wsum : ℕ) : ℝ) = ∑ d : Fin (U.L+1), ((unitActOf U ρ act).w d : ℝ) := by
    unfold UnitAct.wsum; push_cast; rfl
  rw [hWs] at hW
  have e : ((U.n : ℝ)-U.h+∑ d : Fin (U.L+1), ((rM act d : ℝ)*ρ d+((unitActOf U ρ act).w d : ℝ)))/U.h-
      ((g.c : ℝ)-1+rateX g act (rtP g U hL ρ)+rateW g act (rtP g U hL ρ)) =
      (((U.n : ℝ)-U.h)/U.h-((g.c : ℝ)-1))+
      ((∑ d : Fin (U.L+1), (rM act d : ℝ)*ρ d)/U.h-rateX g act (rtP g U hL ρ))+
      ((∑ d : Fin (U.L+1), ((unitActOf U ρ act).w d : ℝ))/U.h-rateW g act (rtP g U hL ρ)) := by
    rw [Finset.sum_add_distrib]; field_simp; ring
  rw [e]
  calc _ ≤ |((U.n : ℝ)-U.h)/U.h-((g.c : ℝ)-1)|+
        |(∑ d : Fin (U.L+1), (rM act d : ℝ)*ρ d)/U.h-rateX g act (rtP g U hL ρ)|+
        |(∑ d : Fin (U.L+1), ((unitActOf U ρ act).w d : ℝ))/U.h-rateW g act (rtP g U hL ρ)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ K/U.h+(U.L+1)/U.h+3*(U.L+1)/U.h := add_le_add (add_le_add hN hX) hW
    _ = (4*(U.L+1)+K)/U.h := by ring

include hL hdep hlen in
theorem wsum_le_keyN : (unitActOf U ρ act).wsum ≤ keyN U act ρ := by
  unfold keyN UnitAct.wsum
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine Finset.sum_le_sum fun d _ => ?_
  split_ifs with h
  · omega
  · rw [(unitActOf U ρ act).hw d (by omega)]

include hL hdep hlen in
/-- Keys of one unit group: `≤ 2·2^E(keyN, wsum)`. -/
theorem unit_keys_le (S : (unitActOf U ρ act).Sample) (hshape : (unitActOf U ρ act).Shaped ρ S)
    (gg : (unitActOf U ρ act).Grp S) :
    (((unitActOf U ρ act).unitSys ρ S).keys gg : ℝ) ≤
      2*(2:ℝ)^(binomialEntropy (keyN U act ρ) (unitActOf U ρ act).wsum) := by
  have hC1 : 1 ≤ (keyN U act ρ).choose (unitActOf U ρ act).wsum :=
    Nat.choose_pos (wsum_le_keyN g U hL act hlen hdep ρ)
  have hC := choose_le_two_rpow (keyN U act ρ) (unitActOf U ρ act).wsum
  have hk : ((unitActOf U ρ act).unitSys ρ S).keys gg ≤
      1+(keyN U act ρ).choose (unitActOf U ρ act).wsum := by
    rcases gg with _ | ⟨p, ω, hω⟩
    · have he : IsEmpty {κ : UnitAct.RawKey U // (unitActOf U ρ act).FitsG ρ S none κ} :=
        ⟨fun x => x.2⟩
      show Fintype.card (Option {κ : UnitAct.RawKey U // (unitActOf U ρ act).FitsG ρ S none κ}) ≤ _
      rw [Fintype.card_option, Fintype.card_eq_zero]; omega
    · exact UnitAct.unitSys_keys_le_done _ ρ S hshape p ω (List.mem_toFinset.1 hω)
  have : (((unitActOf U ρ act).unitSys ρ S).keys gg : ℝ) ≤
      1+((keyN U act ρ).choose (unitActOf U ρ act).wsum : ℝ) := by exact_mod_cast hk
  have h1 : (1:ℝ) ≤ ((keyN U act ρ).choose (unitActOf U ρ act).wsum : ℝ) := by exact_mod_cast hC1
  linarith

/-- Homogeneity at the unit scale. -/
theorem bE_scale (h : ℕ) (hpos : 0 < h) (N K : ℝ) :
    binomialEntropy N K = h*binomialEntropy (N/h) (K/h) := by
  have hh : (0:ℝ) < h := by exact_mod_cast hpos
  rw [← bE_homog _ _ _ hh, mul_div_cancel₀ _ hh.ne', mul_div_cancel₀ _ hh.ne']

theorem bE_one_mul (t u : ℝ) (ht : 0 ≤ t) : binomialEntropy t (u*t) = t*binomialEntropy 1 u := by
  rcases ht.lt_or_eq with ht | ht
  · rw [show u*t = t*u by ring, ← bE_homog t 1 u ht, mul_one]
  · subst ht; simp [binomialEntropy]

theorem shellSize_le (U : UnitSpec) (d : Fin (U.L+1)) : U.shellSize d ≤ U.h := by
  unfold UnitSpec.shellSize
  split_ifs with h
  · have := U.hmono (show d.val+1 ≤ U.L by omega)
    have := U.hsize; omega
  · omega

include hsz hs hnn hρ hL hdep hu hpos in
/-- One visible shell of the route exponent. -/
theorem shell_route_dev (η1 δ : ℝ) (huc : ∀ a b a' b' : ℝ, |a| ≤ 3 → |b| ≤ 3 → |a'| ≤ 3 →
      |b'| ≤ 3 → |a-a'| ≤ δ → |b-b'| ≤ δ → binomialEntropy a b ≤ binomialEntropy a' b'+η1)
    (hδ : 4/(U.h : ℝ) ≤ δ) (hδ1 : δ ≤ 1) (d : Fin (U.L+1)) :
    binomialEntropy (U.shellSize d) (((ρ d+(unitActOf U ρ act).w d : ℕ) : ℝ))-
      binomialEntropy (U.shellSize d-ρ d : ℕ) ((unitActOf U ρ act).w d)+2*ρ d ≤
    U.h*(binomialEntropy (rS g (shI g U hL d)) (rtP g U hL ρ (shI g U hL d)+(rU act d : ℝ)*
        ((rS g (shI g U hL d) : ℝ)-rtP g U hL ρ (shI g U hL d)))-
      ((rS g (shI g U hL d) : ℝ)-rtP g U hL ρ (shI g U hL d))*binomialEntropy 1 (rU act d)+
      2*rtP g U hL ρ (shI g U hL d)+2*η1)+2 := by
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hbox := rtP_box g U hL ρ hnn (shI g U hL d)
  have hσ1 : ((rS g (shI g U hL d) : ℚ) : ℝ) ≤ 1 := by
    have := sum_rS g hs
    rw [← this]
    exact Finset.single_le_sum (f := fun i : Fin g.sizes.length => ((rS g i : ℚ) : ℝ))
      (fun i _ => by rw [rS_eq]; exact_mod_cast hnn i) (Finset.mem_univ _)
  have hub := rU_bounds act hu d
  have hu0 : (0:ℝ) ≤ ((rU act d : ℚ) : ℝ) := by exact_mod_cast hub.1
  have hu1 : ((rU act d : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hub.2
  have ds := abs_le.1 (dev_s g U hL hsz hs hnn hpos d)
  have dr := abs_le.1 (dev_r g U hL hsz hs hnn ρ hρ hpos d)
  have dw := abs_le.1 (dev_w g U hL hsz hs hnn act hdep hu ρ hρ hpos d)
  have h1h : (1:ℝ)/U.h ≤ δ/4 := by
    rw [div_le_iff₀ hh] at hδ; rw [div_le_iff₀ hh]; linarith
  have h3h : (3:ℝ)/U.h = 3*(1/U.h) := by ring
  rw [h3h] at dw
  have hpr : ρ d ≤ U.shellSize d := hρ d
  have hsub : (((U.shellSize d-ρ d : ℕ) : ℝ))/U.h = (U.shellSize d : ℝ)/U.h-(ρ d : ℝ)/U.h := by
    rw [Nat.cast_sub hpr, sub_div]
  have hadd : (((ρ d+(unitActOf U ρ act).w d : ℕ) : ℝ))/U.h =
      (ρ d : ℝ)/U.h+((unitActOf U ρ act).w d : ℝ)/U.h := by push_cast; rw [add_div]
  set σ : ℝ := ((rS g (shI g U hL d) : ℚ) : ℝ)
  set r : ℝ := rtP g U hL ρ (shI g U hL d)
  set u : ℝ := ((rU act d : ℚ) : ℝ)
  set x : ℝ := (U.shellSize d : ℝ)/U.h
  set y : ℝ := (ρ d : ℝ)/U.h
  set z : ℝ := ((unitActOf U ρ act).w d : ℝ)/U.h
  set ε : ℝ := 1/U.h
  have hp0 : 0 ≤ u*(σ-r) := mul_nonneg hu0 (by linarith [hbox.2])
  have hp1 : u*(σ-r) ≤ σ-r := by nlinarith [hbox.2]
  have hr0 := hbox.1
  have hr1 := hbox.2
  have e1 := huc x (y+z) σ (r+u*(σ-r))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have e2 := huc (σ-r) (u*(σ-r)) (x-y) z
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [bE_one_mul _ _ (sub_nonneg.2 hr1)] at e2
  rw [bE_scale U.h hpos (U.shellSize d : ℝ), bE_scale U.h hpos (((U.shellSize d-ρ d : ℕ) : ℝ)),
    hsub, hadd]
  have hρh : (ρ d : ℝ) = U.h*y := by simp only [y]; field_simp
  have hε : (U.h : ℝ)*ε = 1 := by simp only [ε]; field_simp
  rw [hρh]
  have m1 := mul_le_mul_of_nonneg_left e1 hh.le
  have m2 := mul_le_mul_of_nonneg_left e2 hh.le
  have m3 := mul_le_mul_of_nonneg_left dr.2 hh.le
  nlinarith

end dev

theorem rateX_le_one (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)
    (hs : g.sizes.sum = 1) {r : Fin g.sizes.length → ℝ} (hr : InBox g r) : rateX g act r ≤ 1 := by
  rw [← sum_rS g hs]
  refine Finset.sum_le_sum fun d _ => ?_
  have hm := rM_bounds act d
  have hm1 : (rM act d : ℝ) ≤ 1 := by exact_mod_cast hm.2
  have hm0 : (0:ℝ) ≤ rM act d := by exact_mod_cast hm.1
  nlinarith [hr d]

theorem rateW_le_one (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)
    (hs : g.sizes.sum = 1) (hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1) {r : Fin g.sizes.length → ℝ}
    (hr : InBox g r) : rateW g act r ≤ 1 := by
  rw [← sum_rS g hs]
  refine Finset.sum_le_sum fun d _ => ?_
  have hm := rU_bounds act hu d
  have hm1 : (rU act d : ℝ) ≤ 1 := by exact_mod_cast hm.2
  have hm0 : (0:ℝ) ≤ rU act d := by exact_mod_cast hm.1
  nlinarith [hr d]

/-- **Unit keys at rate `Z`.** -/
theorem unit_keys_rate (g : PriceTreeReplay.Geometry) (hs : g.sizes.sum = 1)
    (hnn : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i) (hc : 1 ≤ g.c) (η : ℝ) (hη : 0 < η)
    (K : ℝ) (hK0 : 0 ≤ K) :
    ∃ N : ℕ, ∀ (U : UnitSpec) (hL : U.L+1 = g.sizes.length)
      (_hsz : ∀ t ≤ U.L, U.sizes t = ⌊(((g.sizes.take t).sum : ℚ) : ℝ)*U.h⌋₊)
      (_hn : |(U.n : ℝ)-(g.c : ℝ)*U.h| ≤ K)
      (act : PriceTreeReplay.Action) (_hlen : act.depth+act.owners.length = g.sizes.length)
      (_hdep : act.depth < g.sizes.length) (_hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1)
      (ρ : Fin (U.L+1) → ℕ) (_hρ : ∀ d, ρ d ≤ U.shellSize d), N ≤ U.h →
      ∀ (S : (unitActOf U ρ act).Sample), (unitActOf U ρ act).Shaped ρ S →
      ∀ gg, (((unitActOf U ρ act).unitSys ρ S).keys gg : ℝ) ≤
        (2:ℝ)^((U.h : ℝ)*(rateZ g act (rtP g U hL ρ)+η)) := by
  have hc' : (1:ℝ) ≤ g.c := by exact_mod_cast hc
  obtain ⟨δ0, hδ0, huc⟩ := bE_uc ((g.c : ℝ)+2) (η/2) (by linarith)
  set δ := min δ0 1 with hδ
  have hδp : 0 < δ := lt_min hδ0 one_pos
  refine ⟨max (⌈(4*(g.sizes.length : ℝ)+K)/δ⌉₊+1) (⌈2/η⌉₊+1), ?_⟩
  intro U hL hsz hn act hlen hdep hu ρ hρ hN S hshape gg
  have hN1 := le_of_max_le_left hN
  have hN2 := le_of_max_le_right hN
  have hpos : 0 < U.h := by omega
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hLr : ((U.L : ℝ)+1) = g.sizes.length := by exact_mod_cast hL
  have hK : (4*((U.L : ℝ)+1)+K)/U.h ≤ δ := by
    rw [hLr, div_le_iff₀ hh]
    have a := Nat.le_ceil ((4*(g.sizes.length : ℝ)+K)/δ)
    have b : ((⌈(4*(g.sizes.length : ℝ)+K)/δ⌉₊ : ℕ) : ℝ)+1 ≤ U.h := by exact_mod_cast hN1
    rw [div_le_iff₀ hδp] at a
    nlinarith
  have hW := devW g U hL hsz hs hnn act hdep hu ρ hρ hpos
  have hNd := devN g U hL hsz hs hnn act hlen hdep hu ρ hρ hpos K hn
  have hbox := rtP_box g U hL ρ hnn
  have hX0 := rateX_nonneg g act hlen hu hbox
  have hW0 := rateW_nonneg g act hlen hu hbox
  have hX1 := rateX_le_one g act hs hbox
  have hW1 := rateW_le_one g act hs hu hbox
  have hK' : 3*((U.L : ℝ)+1)/U.h ≤ δ := le_trans (div_le_div_of_nonneg_right (by linarith) hh.le) hK
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ0' : δ ≤ δ0 := min_le_left _ _
  have i1 := abs_le.1 (hNd.trans hK)
  have i2 := abs_le.1 (hW.trans hK')
  have hE := huc ((keyN U act ρ : ℝ)/U.h) (((unitActOf U ρ act).wsum : ℝ)/U.h)
    ((g.c : ℝ)-1+rateX g act (rtP g U hL ρ)+rateW g act (rtP g U hL ρ)) (rateW g act (rtP g U hL ρ))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    ((hNd.trans hK).trans hδ0') ((hW.trans hK').trans hδ0')
  have h2 : (2:ℝ) ≤ (2:ℝ)^((U.h : ℝ)*(η/2)) := by
    have a := Nat.le_ceil (2/η)
    have b : ((⌈2/η⌉₊ : ℕ) : ℝ)+1 ≤ U.h := by exact_mod_cast hN2
    have : (1:ℝ) ≤ (U.h : ℝ)*(η/2) := by
      rw [div_le_iff₀ hη] at a; nlinarith
    calc (2:ℝ) = (2:ℝ)^(1:ℝ) := (Real.rpow_one 2).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two this
  have hk := unit_keys_le g U hL act hlen hdep ρ S hshape gg
  rw [bE_scale U.h hpos] at hk
  calc (((unitActOf U ρ act).unitSys ρ S).keys gg : ℝ)
      ≤ 2*(2:ℝ)^((U.h : ℝ)*binomialEntropy ((keyN U act ρ : ℝ)/U.h)
          (((unitActOf U ρ act).wsum : ℝ)/U.h)) := hk
    _ ≤ (2:ℝ)^((U.h : ℝ)*(η/2))*(2:ℝ)^((U.h : ℝ)*(rateZ g act (rtP g U hL ρ)+η/2)) := by
        refine mul_le_mul h2 (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
          (by positivity)
        unfold rateZ
        exact mul_le_mul_of_nonneg_left hE hh.le
    _ = _ := by rw [← Real.rpow_add two_pos]; ring_nf

theorem poly_absorb (A a : ℝ) (ha : 0 ≤ a) (K : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → A*(a*m+4)^K ≤ (2:ℝ)^(γ*m) := by
  have hb : 0 < γ*Real.log 2 := mul_pos hγ (Real.log_pos one_lt_two)
  have ho := (isLittleO_pow_exp_pos_mul_atTop K hb).def
    (show (0:ℝ) < 1/(abs A*(a+4)^K+1) by positivity)
  obtain ⟨b, hb'⟩ := Filter.eventually_atTop.1 ho
  refine ⟨⌈max b 1⌉₊, fun m hm => ?_⟩
  have hm' : max b 1 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have hm1 : (1:ℝ) ≤ m := (le_max_right _ _).trans hm'
  have h1 := hb' m ((le_max_left _ _).trans hm')
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_pos (Real.exp_pos _)] at h1
  have h2 : (a*m+4)^K ≤ (a+4)^K*(m : ℝ)^K := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) K
  have h3 : (2:ℝ)^(γ*m) = Real.exp (γ*Real.log 2*m) := by
    rw [Real.rpow_def_of_pos two_pos]; ring_nf
  rw [h3]
  have hP : 0 ≤ (a*m+4)^K := by positivity
  calc A*(a*m+4)^K ≤ abs A*((a+4)^K*(m : ℝ)^K) := mul_le_mul (le_abs_self A) h2 hP (abs_nonneg A)
    _ = (abs A*(a+4)^K)*(m : ℝ)^K := by ring
    _ ≤ (abs A*(a+4)^K+1)*(1/(abs A*(a+4)^K+1)*Real.exp (γ*Real.log 2*m)) := by
        apply mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    _ = Real.exp (γ*Real.log 2*m) := by field_simp

theorem choose_le_choose_add (a b c : ℕ) : a.choose b ≤ (a+c).choose (b+c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show a+(c+1) = (a+c)+1 by ring, show b+(c+1) = (b+c)+1 by ring, Nat.choose_succ_succ]
    omega

section ratio
variable {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
  (hfeas : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d+A.w d ≤ U.shellSize d)
include hfeas

theorem elig_pos : 0 < A.eligCount ρ := by
  unfold UnitAct.eligCount
  refine Nat.mul_pos (Finset.prod_pos fun d _ => ?_) (by positivity)
  split_ifs with h
  · exact Nat.choose_pos (by have := hfeas d h; omega)
  · exact one_pos

theorem elig_le_compat : A.eligCount ρ ≤ A.compatCount ρ := by
  unfold UnitAct.eligCount UnitAct.compatCount
  refine Nat.mul_le_mul (Finset.prod_le_prod' fun d _ => ?_) (Nat.pow_le_pow_right (by norm_num) ?_)
  · split_ifs with h
    · have := choose_le_choose_add (U.shellSize d-ρ d) (A.w d) (ρ d)
      rwa [Nat.sub_add_cancel (by have := hfeas d h; omega), add_comm (A.w d)] at this
    · rfl
  · unfold UnitAct.wsum
    refine Finset.sum_le_sum fun d _ => ?_
    split_ifs with h
    · omega
    · rw [A.hw d (by omega)]

theorem compat_div_elig : (A.compatCount ρ : ℝ)/A.eligCount ρ ≤
    ∏ d : Fin (U.L+1), (if A.j ≤ d.val then (((U.shellSize d-ρ d : ℕ) : ℝ)+1)*
      (2:ℝ)^(binomialEntropy (U.shellSize d) (ρ d+A.w d : ℕ)-
        binomialEntropy (U.shellSize d-ρ d : ℕ) (A.w d)+2*ρ d) else 1) := by
  unfold UnitAct.eligCount UnitAct.compatCount UnitAct.wsum
  push_cast
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod (fun d _ => by positivity) fun d _ => ?_
  split_ifs with h
  · have hf := hfeas d h
    have hc := choose_le_two_rpow (U.shellSize d) (ρ d+A.w d)
    rw [Nat.cast_add] at hc
    have he := two_rpow_le_choose (U.shellSize d-ρ d) (A.w d) (by omega)
    have hep : (0:ℝ) < ((U.shellSize d-ρ d).choose (A.w d) : ℕ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    rw [div_le_iff₀ (by positivity)]
    set C1 : ℝ := (((U.shellSize d).choose (ρ d+A.w d) : ℕ) : ℝ)
    set C2 : ℝ := (((U.shellSize d-ρ d).choose (A.w d) : ℕ) : ℝ)
    set P : ℝ := (2:ℝ)^(binomialEntropy (U.shellSize d) ((ρ d : ℝ)+(A.w d : ℝ)))
    set Q : ℝ := (2:ℝ)^(binomialEntropy (U.shellSize d-ρ d : ℕ) (A.w d))
    set F : ℝ := (4:ℝ)^(ρ d)
    set G : ℝ := (4:ℝ)^(A.w d)
    have hQ : 0 < Q := by positivity
    have e2 : (2:ℝ)^(2*(ρ d : ℝ)) = F := by
      rw [Real.rpow_mul (by norm_num), show (2:ℝ)^(2:ℝ) = 4 by norm_num, Real.rpow_natCast]
    have hexp : (2:ℝ)^(binomialEntropy (U.shellSize d) ((ρ d : ℝ)+(A.w d : ℝ))-
        binomialEntropy (U.shellSize d-ρ d : ℕ) (A.w d)+2*ρ d) = P/Q*F := by
      rw [Real.rpow_add two_pos, Real.rpow_sub two_pos, e2]
    rw [hexp, pow_add]
    have key : 1 ≤ ((((U.shellSize d-ρ d : ℕ) : ℝ)+1)*C2)/Q := (one_le_div hQ).2 he
    have hP0 : 0 ≤ P := by positivity
    calc C1*(F*G) ≤ P*(F*G) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ P*(F*G)*(((((U.shellSize d-ρ d : ℕ) : ℝ)+1)*C2)/Q) :=
          le_mul_of_one_le_right (by positivity) key
      _ = _ := by field_simp
  · rw [A.hw d (by omega)]; simp

end ratio

end
end APSPResearch.Frontier

#print axioms APSPResearch.Frontier.bE_uc
#print axioms APSPResearch.Frontier.shell_dev
#print axioms APSPResearch.Frontier.prefix_dev
#print axioms APSPResearch.Frontier.uact_w_dev
#print axioms APSPResearch.Frontier.dev_w
#print axioms APSPResearch.Frontier.devN
#print axioms APSPResearch.Frontier.unit_keys_le
#print axioms APSPResearch.Frontier.unit_keys_rate
#print axioms APSPResearch.Frontier.compat_div_elig
#print axioms APSPResearch.Frontier.shell_route_dev

end

/-! ### merged from `FrontierH2_Mix_CountsVol` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_classCounts`, layer 3b: volume and route of one unit

`vol_comb`: the key volume of a sampled unit system is at most
`8Λ(n+2)^j(h+1)^(L+2)·2^Φ`, where `Φ` is the entropy exponent of
`catalog · C(n-s_j, pout)4^(n-s_j-pout) · C(pout, W)/Π C(s_d-ρ_d, w_d)`.
`words_card_ge`: words with `k` private sites number at least `C(n,k)4^(n-k)`.
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate APSPResearch.Mix
open scoped BigOperators
open Classical
noncomputable section

/-- A word from its ordinary sites and their letters. -/
def mkW {n : ℕ} (M : Finset (Fin n)) (g : {i // i ∈ M} → Bool × Bool) : Word n :=
  fun i => if h : i ∈ M then some (g ⟨i, h⟩) else none

theorem privSet_mkW {n : ℕ} (M : Finset (Fin n)) (g : {i // i ∈ M} → Bool × Bool) :
    privSet (mkW M g) = Mᶜ := by
  ext i; by_cases hi : i ∈ M <;> simp [privSet, mkW, hi]

theorem words_card_ge (n k : ℕ) (hk : k ≤ n) :
    n.choose k*4^(n-k) ≤ (Finset.univ.filter fun w : Word n => (privSet w).card = k).card := by
  let T := (Finset.powersetCard (n-k) (Finset.univ : Finset (Fin n))).sigma
    fun M => (Finset.univ : Finset ({i // i ∈ M} → Bool × Bool))
  have hT : T.card = n.choose k*4^(n-k) := by
    rw [Finset.card_sigma]
    have : ∀ M ∈ Finset.powersetCard (n-k) (Finset.univ : Finset (Fin n)),
        (Finset.univ : Finset ({i // i ∈ M} → Bool × Bool)).card = 4^(n-k) := by
      intro M hM
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, (Finset.mem_powersetCard.1 hM).2]
      rfl
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.choose_symm hk]
  rw [← hT]
  refine Finset.card_le_card_of_injOn (fun x => mkW x.1 x.2) ?_ ?_
  · intro x hx
    have hM := (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hx).1).2
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    rw [privSet_mkW, Finset.card_compl, hM, Fintype.card_fin]; omega
  · rintro ⟨M, g⟩ _ ⟨M', g'⟩ _ he
    have he' : ∀ i, mkW M g i = mkW M' g' i := fun i => congrFun he i
    have hMM : M = M' := by
      ext i
      have := he' i
      by_cases h : i ∈ M <;> by_cases h' : i ∈ M' <;> simp_all [mkW]
    subst hMM
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext ⟨i, hi⟩
    have := he' i
    simpa [mkW, hi] using this

section comb
variable {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)

/-- Erased-shell entropy sum of the owner choices. -/
def hSum : ℝ := ∑ d : Fin (U.L+1),
  if A.j ≤ d.val then binomialEntropy ((U.shellSize d-ρ d : ℕ) : ℝ) (A.w d) else 0

theorem shell_prod_le (hfeas : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d+A.w d ≤ U.shellSize d) :
    (2:ℝ)^(hSum A ρ) ≤ ((U.h : ℝ)+1)^(U.L+1)*
      ((∏ d : Fin (U.L+1), if A.j ≤ d.val then (U.shellSize d-ρ d).choose (A.w d) else 1 : ℕ) : ℝ) := by
  unfold hSum
  rw [Real.rpow_sum_of_pos two_pos, Nat.cast_prod]
  have : ((U.h : ℝ)+1)^(U.L+1) = ∏ _d : Fin (U.L+1), ((U.h : ℝ)+1) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun d _ => by positivity) fun d _ => ?_
  split_ifs with h
  · have hf := hfeas d h
    have he := two_rpow_le_choose (U.shellSize d-ρ d) (A.w d) (by omega)
    have hs := shellSize_le U d
    have h1 : (((U.shellSize d-ρ d : ℕ) : ℝ)+1) ≤ (U.h : ℝ)+1 := by
      have : U.shellSize d-ρ d ≤ U.h := by omega
      exact_mod_cast Nat.add_le_add_right this 1
    calc _ ≤ _ := he
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  · simp

theorem elig_le_above (hfeas : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d+A.w d ≤ U.shellSize d) :
    (∏ d : Fin (U.L+1), if A.j ≤ d.val then (U.shellSize d-ρ d).choose (A.w d) else 1) ≤
      (A.pout ρ).choose A.wsum := by
  have := prod_choose_le_choose_sum Finset.univ
    (fun d : Fin (U.L+1) => if A.j ≤ d.val then U.shellSize d-ρ d else 0) A.w
  refine le_trans (le_of_eq (Finset.prod_congr rfl fun d _ => ?_)) this
  split_ifs with h
  · rfl
  · rw [A.hw d (by omega)]; rfl

/-- The volume exponent. -/
def volExp : ℝ :=
  binomialEntropy U.n (U.sizes A.j)-binomialEntropy U.h (U.sizes A.j)+
    binomialEntropy ((U.n-U.sizes A.j : ℕ) : ℝ) (A.pout ρ)+2*((U.n-U.sizes A.j-A.pout ρ : ℕ) : ℝ)+
    binomialEntropy (A.pout ρ) A.wsum-hSum A ρ

theorem vol_comb (S : A.Sample) (hok : SampleOK A ρ S) (hρ : ∀ d, ρ d ≤ U.shellSize d)
    (hj : U.sizes A.j ≤ U.h) (hjL : A.j ≤ U.L)
    (hfeas : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d+A.w d ≤ U.shellSize d) :
    (∑ gg : A.Grp S, ((A.unitSys ρ S).keys gg : ℝ)) ≤
      8*UnitAct.listFactor U*((U.n : ℝ)+2)^U.L*((U.h : ℝ)+1)^(U.L+2)*(2:ℝ)^(volExp A ρ) := by
  set Λ : ℝ := (UnitAct.listFactor U : ℝ) with hΛ
  have hΛ1 : (1:ℝ) ≤ Λ := by
    simp only [hΛ, UnitAct.listFactor]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  set el' : ℕ := ∏ d : Fin (U.L+1), if A.j ≤ d.val then (U.shellSize d-ρ d).choose (A.w d) else 1
  have hel'0 : 0 < el' := Finset.prod_pos fun d _ => by
    split_ifs with h
    · exact Nat.choose_pos (by have := hfeas d h; omega)
    · exact one_pos
  have hel'le := elig_le_above A ρ hfeas
  have hel : (A.eligCount ρ : ℝ) = el'*4^A.wsum := by
    unfold UnitAct.eligCount; simp only [el']; push_cast; rfl
  have hab : (A.aboveCount ρ : ℝ) = (A.pout ρ).choose A.wsum*4^A.wsum := by
    unfold UnitAct.aboveCount; push_cast; rfl
  have hel'r : (0:ℝ) < el' := by exact_mod_cast hel'0
  have h4 : (0:ℝ) < 4^A.wsum := by positivity
  set q : ℝ := ((A.pout ρ).choose A.wsum : ℝ)/el' with hq
  have hratio : (A.aboveCount ρ : ℝ)/A.eligCount ρ = q := by
    rw [hel, hab, hq]; field_simp
  have hq1 : 1 ≤ q := by
    rw [hq, one_le_div hel'r]; exact_mod_cast hel'le
  -- copies
  set Cm : ℕ := ⌊Λ*(q+1)⌋₊
  have hcopy : ∀ p κ, A.copyCount ρ S p κ ≤ Cm := fun p κ =>
    Nat.le_floor (by have := hok.2.2.1 p κ; rw [hratio] at this; exact this)
  have hCm : (Cm : ℝ) ≤ Λ*(q+1) := Nat.floor_le (by positivity)
  have hvol := UnitAct.unitSys_volume_le_done A ρ S hok.2.1 hρ Cm hcopy
  have hvol' : (∑ gg : A.Grp S, ((A.unitSys ρ S).keys gg : ℝ)) ≤
      2*(U.catalog A.j).length*(((U.n-U.sizes A.j).choose (A.pout ρ) : ℝ)*
        4^(U.n-U.sizes A.j-A.pout ρ))*Cm+1 := by
    have h2 := (Nat.cast_le (α := ℝ)).2 hvol
    push_cast at h2
    refine le_trans (le_of_eq ?_) h2
    exact (Nat.cast_sum _ _).symm
  -- catalog
  have hcat := UnitSpec.catalog_length_le_done U A.j hj
  set r1 : ℝ := (U.n.choose (U.sizes A.j) : ℝ)/U.h.choose (U.sizes A.j) with hr1
  have hCh : (0:ℝ) < U.h.choose (U.sizes A.j) := by exact_mod_cast Nat.choose_pos hj
  have hr1_1 : 1 ≤ r1 := by
    rw [hr1, one_le_div hCh]; exact_mod_cast Nat.choose_le_choose _ U.hh
  set B : ℝ := ((U.n-U.sizes A.j).choose (A.pout ρ) : ℝ)*4^(U.n-U.sizes A.j-A.pout ρ) with hB
  have hpout : A.pout ρ ≤ U.n-U.sizes A.j := by
    have h1 : A.pout ρ ≤ ∑ d : Fin (U.L+1), (if A.j ≤ d.val then U.shellSize d else 0) :=
      Finset.sum_le_sum fun d _ => by split_ifs <;> omega
    rw [UnitSpec.sum_shellSize U A.j hjL] at h1
    have := U.hh; omega
  have hB1 : 1 ≤ B := by
    have : (1:ℝ) ≤ ((U.n-U.sizes A.j).choose (A.pout ρ) : ℝ) := by
      exact_mod_cast Nat.choose_pos hpout
    have : (1:ℝ) ≤ 4^(U.n-U.sizes A.j-A.pout ρ) := one_le_pow₀ (by norm_num)
    nlinarith
  have hn2 : (1:ℝ) ≤ ((U.n : ℝ)+2)^A.j := one_le_pow₀ (by linarith [(Nat.cast_nonneg U.n : (0:ℝ) ≤ U.n)])
  set R : ℝ := ((U.n : ℝ)+2)^A.j*r1*B*(4*Λ)*q with hR
  have hR1 : 1 ≤ R := by
    have a1 : 1 ≤ ((U.n : ℝ)+2)^A.j*r1 := one_le_mul_of_one_le_of_one_le hn2 hr1_1
    have a2 : 1 ≤ ((U.n : ℝ)+2)^A.j*r1*B := one_le_mul_of_one_le_of_one_le a1 hB1
    have a3 : 1 ≤ ((U.n : ℝ)+2)^A.j*r1*B*(4*Λ) := one_le_mul_of_one_le_of_one_le a2 (by linarith)
    exact one_le_mul_of_one_le_of_one_le a3 hq1
  have hsum2R : (∑ gg : A.Grp S, ((A.unitSys ρ S).keys gg : ℝ)) ≤ 2*R := by
    have hcat' : ((U.catalog A.j).length : ℝ) ≤ ((U.n : ℝ)+2)^A.j*r1 := hcat
    have hCm' : (Cm : ℝ) ≤ 2*Λ*q := by nlinarith
    have hB0 : 0 ≤ B := by linarith
    have : 2*((U.catalog A.j).length : ℝ)*B*Cm ≤ R := by
      calc 2*((U.catalog A.j).length : ℝ)*B*Cm ≤ 2*(((U.n : ℝ)+2)^A.j*r1)*B*(2*Λ*q) := by
            gcongr
        _ = R := by rw [hR]; ring
    linarith
  -- entropy bounds of each factor
  have e1 : r1 ≤ (2:ℝ)^(binomialEntropy U.n (U.sizes A.j))*((U.h : ℝ)+1)/
      (2:ℝ)^(binomialEntropy U.h (U.sizes A.j)) := by
    have a := choose_le_two_rpow U.n (U.sizes A.j)
    have b := two_rpow_le_choose U.h (U.sizes A.j) hj
    rw [hr1, div_le_div_iff₀ hCh (by positivity)]
    calc (U.n.choose (U.sizes A.j) : ℝ)*(2:ℝ)^(binomialEntropy U.h (U.sizes A.j))
        ≤ (2:ℝ)^(binomialEntropy U.n (U.sizes A.j))*(((U.h : ℝ)+1)*U.h.choose (U.sizes A.j)) :=
          mul_le_mul a b (by positivity) (by positivity)
      _ = _ := by ring
  have e2 : B ≤ (2:ℝ)^(binomialEntropy ((U.n-U.sizes A.j : ℕ) : ℝ) (A.pout ρ))*
      (2:ℝ)^(2*((U.n-U.sizes A.j-A.pout ρ : ℕ) : ℝ)) := by
    rw [hB, Real.rpow_mul (by norm_num), show (2:ℝ)^(2:ℝ) = 4 by norm_num, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (choose_le_two_rpow _ _) (by positivity)
  have e3 : q ≤ (2:ℝ)^(binomialEntropy (A.pout ρ) A.wsum)*((U.h : ℝ)+1)^(U.L+1)/
      (2:ℝ)^(hSum A ρ) := by
    have a := choose_le_two_rpow (A.pout ρ) A.wsum
    have b := shell_prod_le A ρ hfeas
    rw [hq, div_le_div_iff₀ hel'r (by positivity)]
    calc ((A.pout ρ).choose A.wsum : ℝ)*(2:ℝ)^(hSum A ρ)
        ≤ (2:ℝ)^(binomialEntropy (A.pout ρ) A.wsum)*(((U.h : ℝ)+1)^(U.L+1)*el') :=
          mul_le_mul a b (by positivity) (by positivity)
      _ = _ := by ring
  have hnL : ((U.n : ℝ)+2)^A.j ≤ ((U.n : ℝ)+2)^U.L :=
    pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg U.n : (0:ℝ) ≤ U.n)]) hjL
  have hexp : (2:ℝ)^(volExp A ρ) = (2:ℝ)^(binomialEntropy U.n (U.sizes A.j))/
      (2:ℝ)^(binomialEntropy U.h (U.sizes A.j))*
      ((2:ℝ)^(binomialEntropy ((U.n-U.sizes A.j : ℕ) : ℝ) (A.pout ρ))*
      (2:ℝ)^(2*((U.n-U.sizes A.j-A.pout ρ : ℕ) : ℝ)))*
      ((2:ℝ)^(binomialEntropy (A.pout ρ) A.wsum)/(2:ℝ)^(hSum A ρ)) := by
    unfold volExp
    rw [Real.rpow_sub two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos,
      Real.rpow_sub two_pos]
    ring
  have hr10 : 0 ≤ r1 := by linarith
  have hq0 : 0 ≤ q := by linarith
  calc _ ≤ 2*R := hsum2R
    _ = 8*Λ*((U.n : ℝ)+2)^A.j*r1*B*q := by rw [hR]; ring
    _ ≤ 8*Λ*((U.n : ℝ)+2)^U.L*((2:ℝ)^(binomialEntropy U.n (U.sizes A.j))*((U.h : ℝ)+1)/
          (2:ℝ)^(binomialEntropy U.h (U.sizes A.j)))*
        ((2:ℝ)^(binomialEntropy ((U.n-U.sizes A.j : ℕ) : ℝ) (A.pout ρ))*
          (2:ℝ)^(2*((U.n-U.sizes A.j-A.pout ρ : ℕ) : ℝ)))*
        ((2:ℝ)^(binomialEntropy (A.pout ρ) A.wsum)*((U.h : ℝ)+1)^(U.L+1)/(2:ℝ)^(hSum A ρ)) := by
        gcongr
    _ = _ := by rw [hexp, pow_succ ((U.h : ℝ)+1) (U.L+1)]; ring

end comb

section rcomb
variable {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)

/-- The route exponent. -/
def rSum : ℝ := ∑ d : Fin (U.L+1), if A.j ≤ d.val then
  binomialEntropy (U.shellSize d) (ρ d+A.w d : ℕ)-
    binomialEntropy (U.shellSize d-ρ d : ℕ) (A.w d)+2*ρ d else 0

theorem route_comb (S : A.Sample) (hok : SampleOK A ρ S)
    (hfeas : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d+A.w d ≤ U.shellSize d) (q : Word U.n) :
    (((A.unitSys ρ S).route q).card : ℝ) ≤
      2*UnitAct.listFactor U*((U.h : ℝ)+1)^(U.L+1)*(2:ℝ)^(rSum A ρ) := by
  have hel := elig_pos A ρ hfeas
  have hel' : (0:ℝ) < A.eligCount ρ := by exact_mod_cast hel
  have hc1 : 1 ≤ (A.compatCount ρ : ℝ)/A.eligCount ρ := by
    rw [one_le_div hel']; exact_mod_cast elig_le_compat A ρ hfeas
  have hprod : (A.compatCount ρ : ℝ)/A.eligCount ρ ≤ ((U.h : ℝ)+1)^(U.L+1)*(2:ℝ)^(rSum A ρ) := by
    refine (compat_div_elig A ρ hfeas).trans ?_
    unfold rSum
    rw [Real.rpow_sum_of_pos two_pos]
    have : ((U.h : ℝ)+1)^(U.L+1) = ∏ _d : Fin (U.L+1), ((U.h : ℝ)+1) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [this, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun d _ => by split_ifs <;> positivity) fun d _ => ?_
    split_ifs with h
    · have hf := hfeas d h
      have hs := shellSize_le U d
      have h1 : (((U.shellSize d-ρ d : ℕ) : ℝ)+1) ≤ (U.h : ℝ)+1 := by
        have : U.shellSize d-ρ d ≤ U.h := by omega
        exact_mod_cast Nat.add_le_add_right this 1
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    · simp
  have hΛ : (0:ℝ) ≤ UnitAct.listFactor U := by positivity
  rcases hp : A.prefixIdx q with _ | p
  · have : (A.unitSys ρ S).route q = ∅ := by
      unfold APSPResearch.Mix.UnitAct.unitSys; simp only [hp]  -- (pkg/port: merged context adds a DecidablePred instance; restating the match no longer unifies)
    rw [this, Finset.card_empty, Nat.cast_zero]; positivity
  · have h1 : (((A.unitSys ρ S).route q).card : ℝ) ≤ A.routeCount ρ S p q := by
      exact_mod_cast UnitAct.unitSys_route_card A ρ S q p hp
    have h2 := hok.2.2.2 p q hp
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ (UnitAct.listFactor U : ℝ)*(2*((A.compatCount ρ : ℝ)/A.eligCount ρ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hΛ
      _ ≤ (UnitAct.listFactor U : ℝ)*(2*(((U.h : ℝ)+1)^(U.L+1)*(2:ℝ)^(rSum A ρ))) := by gcongr
      _ = _ := by ring

end rcomb


private theorem urr_pow_comb (Y : ℝ) (G : ℕ) :
    2*Y^(G+7)*Y^G*(4:ℝ)^G = 2*(4:ℝ)^G*Y^(2*G+7) := by ring

private theorem urr_fin (V LF H X Ph W T Tg : ℝ)
    (hLF : 0 ≤ LF) (hH : 0 ≤ H) (hT : 0 ≤ T) (hW : 0 ≤ W)
    (hvc : V ≤ 2*LF*H*X) (hX : X ≤ T*W)
    (hpoly : 2*LF*H*W ≤ Ph) (hPT : Ph*T ≤ Tg) : V ≤ Tg := by
  have h2 : 0 ≤ 2*LF*H := by positivity
  have s1 : 2*LF*H*X ≤ 2*LF*H*(T*W) := mul_le_mul_of_nonneg_left hX h2
  have s2 : 2*LF*H*(T*W) = (2*LF*H*W)*T := by ring
  have s3 : (2*LF*H*W)*T ≤ Ph*T := mul_le_mul_of_nonneg_right hpoly hT
  linarith

/-- **Unit route at rate `R`.** -/
theorem unit_route_rate (g : PriceTreeReplay.Geometry) (hs : g.sizes.sum = 1)
    (hnn : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i) (hc : 1 ≤ g.c) (η : ℝ) (hη : 0 < η)
    (K : ℝ) (hK0 : 0 ≤ K) :
    ∃ N : ℕ, ∀ (U : UnitSpec) (hL : U.L+1 = g.sizes.length)
      (_hsz : ∀ t ≤ U.L, U.sizes t = ⌊(((g.sizes.take t).sum : ℚ) : ℝ)*U.h⌋₊)
      (_hn : |(U.n : ℝ)-(g.c : ℝ)*U.h| ≤ K)
      (act : PriceTreeReplay.Action) (_hlen : act.depth+act.owners.length = g.sizes.length)
      (_hdep : act.depth < g.sizes.length) (_hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1)
      (ρ : Fin (U.L+1) → ℕ) (_hρ : ∀ d, ρ d ≤ U.shellSize d), N ≤ U.h →
      ∀ (S : (unitActOf U ρ act).Sample), SampleOK (unitActOf U ρ act) ρ S →
      ∀ q, (((unitActOf U ρ act).unitSys ρ S).route q).card ≤
        (2:ℝ)^((U.h : ℝ)*(rateR g act (rtP g U hL ρ)+η)) := by
  have hc' : (1:ℝ) ≤ g.c := by exact_mod_cast hc
  set G := g.sizes.length with hG
  have hG0 : (0:ℝ) < G := by
    have : 0 < G := by
      rcases Nat.eq_zero_or_pos G with h | h
      · exfalso; rw [hG, List.length_eq_zero_iff] at h; rw [h] at hs; simp at hs
      · exact h
    exact_mod_cast this
  set η1 := η/(4*G) with hη1
  have hη1p : 0 < η1 := by positivity
  obtain ⟨δ0, hδ0, huc⟩ := bE_uc 3 η1 hη1p
  set δ := min δ0 1 with hδ
  have hδp : 0 < δ := lt_min hδ0 one_pos
  obtain ⟨Np, hNp⟩ := poly_absorb (2*4^G) ((g.c : ℝ)+K+2) (by linarith) (2*G+7) (η/2) (by positivity)
  refine ⟨max (max (⌈4/δ⌉₊+1) Np) 1, ?_⟩
  intro U hL hsz hn act hlen hdep hu ρ hρ hN S hok q
  have hN1 : ⌈4/δ⌉₊+1 ≤ U.h := le_trans (le_max_left _ _) (le_of_max_le_left hN)
  have hN2 : Np ≤ U.h := le_trans (le_max_right _ _) (le_of_max_le_left hN)
  have hpos : 0 < U.h := le_of_max_le_right hN
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hδh : 4/(U.h : ℝ) ≤ δ := by
    rw [div_le_iff₀ hh]
    have a := Nat.le_ceil (4/δ)
    have b : ((⌈4/δ⌉₊ : ℕ) : ℝ)+1 ≤ U.h := by exact_mod_cast hN1
    rw [div_le_iff₀ hδp] at a; nlinarith
  have huc' : ∀ a b a' b' : ℝ, |a| ≤ 3 → |b| ≤ 3 → |a'| ≤ 3 → |b'| ≤ 3 → |a-a'| ≤ δ → |b-b'| ≤ δ →
      binomialEntropy a b ≤ binomialEntropy a' b'+η1 := fun a b a' b' h1 h2 h3 h4 h5 h6 =>
    huc a b a' b' h1 h2 h3 h4 (h5.trans (min_le_left _ _)) (h6.trans (min_le_left _ _))
  have hfeas := unitActOf_feasible U ρ act hρ
  have hrc := route_comb (unitActOf U ρ act) ρ S hok hfeas q
  -- the exponent
  have hj := uact_j g U hL act hdep ρ
  have hLr : ((U.L : ℝ)+1) = G := by rw [hG]; exact_mod_cast hL
  have hR : rSum (unitActOf U ρ act) ρ ≤ U.h*(rateR g act (rtP g U hL ρ)+2*G*η1)+2*G := by
    unfold rSum rateR
    rw [sum_shI g U hL]
    have : ∀ d : Fin (U.L+1), (if (unitActOf U ρ act).j ≤ d.val then
        binomialEntropy (U.shellSize d) (ρ d+(unitActOf U ρ act).w d : ℕ)-
          binomialEntropy (U.shellSize d-ρ d : ℕ) ((unitActOf U ρ act).w d)+2*ρ d else 0) ≤
        U.h*(mixReadShellCost (rS g (shI g U hL d)) (rU act (shI g U hL d)) (rM act (shI g U hL d))
          (rtP g U hL ρ (shI g U hL d))+2*η1)+2 := by
      intro d
      have hv : (shI g U hL d).val = d.val := rfl
      rw [hv, rM_eq g act hlen d (by omega)]
      unfold mixReadShellCost
      rw [hj]
      split_ifs with h
      · have := shell_route_dev g U hL hsz hs hnn act hdep hu ρ hρ hpos η1 δ huc' hδh
          (min_le_right _ _) d
        rw [hv] at this
        push_cast; push_cast at this; linarith
      · push_cast; nlinarith
    refine (Finset.sum_le_sum fun d _ => this d).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    push_cast; rw [hLr]; ring
  -- the polynomial
  have hh1' : (1:ℝ) ≤ U.h := by exact_mod_cast hpos
  have hKh : K ≤ K*U.h := by have := mul_le_mul_of_nonneg_left hh1' hK0; linarith
  have hKh0 : 0 ≤ K*U.h := mul_nonneg hK0 hh.le
  have hch : (U.h : ℝ) ≤ (g.c : ℝ)*U.h := by
    have := mul_le_mul_of_nonneg_right hc' hh.le; linarith
  have hn' : (U.n : ℝ)+2 ≤ ((g.c : ℝ)+K+2)*U.h+4 := by linarith [(abs_le.1 hn).2]
  have hh1 : (U.h : ℝ)+1 ≤ ((g.c : ℝ)+K+2)*U.h+4 := by linarith
  have hX : (1:ℝ) ≤ ((g.c : ℝ)+K+2)*U.h+4 := by linarith
  have hpoly : 2*(UnitAct.listFactor U : ℝ)*((U.h : ℝ)+1)^(U.L+1)*(2:ℝ)^(2*(G : ℝ)) ≤
      (2:ℝ)^((η/2)*U.h) := by
    refine le_trans ?_ (hNp U.h hN2)
    have e4 : (2:ℝ)^(2*(G : ℝ)) = 4^G := by
      rw [Real.rpow_mul (by norm_num), show (2:ℝ)^(2:ℝ) = 4 by norm_num, Real.rpow_natCast]
    rw [e4]
    have hΛ : (UnitAct.listFactor U : ℝ) ≤ (((g.c : ℝ)+K+2)*U.h+4)^(G+7) := by
      unfold UnitAct.listFactor; push_cast
      calc ((U.n : ℝ)+2)^(U.L+8) ≤ (((g.c : ℝ)+K+2)*U.h+4)^(U.L+8) :=
            pow_le_pow_left₀ (by positivity) hn' _
        _ = _ := by rw [hG, ← hL]
    have hH : ((U.h : ℝ)+1)^(U.L+1) ≤ (((g.c : ℝ)+K+2)*U.h+4)^G := by
      rw [hG, ← hL]; exact pow_le_pow_left₀ (by positivity) hh1 _
    calc 2*(UnitAct.listFactor U : ℝ)*((U.h : ℝ)+1)^(U.L+1)*4^G
        ≤ 2*(((g.c : ℝ)+K+2)*U.h+4)^(G+7)*(((g.c : ℝ)+K+2)*U.h+4)^G*4^G := by gcongr
      _ = 2*4^G*(((g.c : ℝ)+K+2)*U.h+4)^(2*G+7) := urr_pow_comb _ G
  have e2 : (2:ℝ)^(rSum (unitActOf U ρ act) ρ) ≤
      (2:ℝ)^((U.h : ℝ)*(rateR g act (rtP g U hL ρ)+η/2))*(2:ℝ)^(2*(G : ℝ)) := by
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two (hR.trans (le_of_eq ?_))
    rw [hη1]; field_simp; ring
  have hPT : (2:ℝ)^((η/2)*U.h)*(2:ℝ)^((U.h : ℝ)*(rateR g act (rtP g U hL ρ)+η/2)) ≤
      (2:ℝ)^((U.h : ℝ)*(rateR g act (rtP g U hL ρ)+η)) := by
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two (le_of_eq ?_)
    ring
  exact urr_fin _ _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
    hrc e2 hpoly hPT

theorem bE_one_zero : binomialEntropy 1 0 = 0 := by simp [binomialEntropy]

section vdev
variable (g : PriceTreeReplay.Geometry) (U : UnitSpec) (hL : U.L+1 = g.sizes.length)
  (hsz : ∀ t ≤ U.L, U.sizes t = ⌊(((g.sizes.take t).sum : ℚ) : ℝ)*U.h⌋₊)
  (hs : g.sizes.sum = 1) (hnn : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)
  (act : PriceTreeReplay.Action) (hlen : act.depth+act.owners.length = g.sizes.length)
  (hdep : act.depth < g.sizes.length) (hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1)
  (ρ : Fin (U.L+1) → ℕ) (hρ : ∀ d, ρ d ≤ U.shellSize d) (hpos : 0 < U.h)

include hsz hs hnn hρ hL hdep hlen hpos in
theorem devP : |((unitActOf U ρ act).pout ρ : ℝ)/U.h-rateP g act (rtP g U hL ρ)| ≤
    2*(U.L+1)/U.h := by
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hj := uact_j g U hL act hdep ρ
  have e1 : ((unitActOf U ρ act).pout ρ : ℝ) =
      ∑ d : Fin (U.L+1), (rM act d : ℝ)*((U.shellSize d : ℝ)-ρ d) := by
    unfold UnitAct.pout; push_cast
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hj, rM_eq g act hlen d (by omega)]
    split_ifs with h
    · rw [Nat.cast_sub (hρ d)]; simp
    · simp
  have e2 : rateP g act (rtP g U hL ρ) = ∑ d : Fin (U.L+1),
      (rM act d : ℝ)*((rS g (shI g U hL d) : ℝ)-rtP g U hL ρ (shI g U hL d)) := by
    unfold rateP; rw [sum_shI g U hL]; rfl
  rw [e1, e2, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ d : Fin (U.L+1), |(rM act d : ℝ)*((U.shellSize d : ℝ)-ρ d)/U.h-
      (rM act d : ℝ)*((rS g (shI g U hL d) : ℝ)-rtP g U hL ρ (shI g U hL d))| ≤ 2/U.h := by
    intro d
    have hm := rM_bounds act d
    have hm0 : (0:ℝ) ≤ rM act d := by exact_mod_cast hm.1
    have hm1 : (rM act d : ℝ) ≤ 1 := by exact_mod_cast hm.2
    have ds := abs_le.1 (dev_s g U hL hsz hs hnn hpos d)
    have dr := abs_le.1 (dev_r g U hL hsz hs hnn ρ hρ hpos d)
    rw [show (rM act d : ℝ)*((U.shellSize d : ℝ)-ρ d)/U.h-
        (rM act d : ℝ)*((rS g (shI g U hL d) : ℝ)-rtP g U hL ρ (shI g U hL d)) =
        (rM act d : ℝ)*(((U.shellSize d : ℝ)/U.h-(rS g (shI g U hL d) : ℝ))-
          ((ρ d : ℝ)/U.h-rtP g U hL ρ (shI g U hL d))) by field_simp; ring, abs_mul,
      abs_of_nonneg hm0]
    have : |((U.shellSize d : ℝ)/U.h-(rS g (shI g U hL d) : ℝ))-
        ((ρ d : ℝ)/U.h-rtP g U hL ρ (shI g U hL d))| ≤ 2/U.h := by
      rw [abs_le, show (2:ℝ)/U.h = 1/U.h+1/U.h by ring]; constructor <;> linarith
    calc _ ≤ (1:ℝ)*(2/U.h) := mul_le_mul hm1 this (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine (Finset.sum_le_sum fun d _ => this d).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

include hsz hs hnn hρ hL hdep hu hpos in
theorem shell_H_dev (η1 δ : ℝ) (huc : ∀ a b a' b' : ℝ, |a| ≤ 3 → |b| ≤ 3 → |a'| ≤ 3 →
      |b'| ≤ 3 → |a-a'| ≤ δ → |b-b'| ≤ δ → binomialEntropy a b ≤ binomialEntropy a' b'+η1)
    (hη1 : 0 ≤ η1) (hδ : 4/(U.h : ℝ) ≤ δ) (hδ1 : δ ≤ 1) (d : Fin (U.L+1)) :
    -(if (unitActOf U ρ act).j ≤ d.val then
        binomialEntropy ((U.shellSize d-ρ d : ℕ) : ℝ) ((unitActOf U ρ act).w d) else 0) ≤
      U.h*(-(((rS g (shI g U hL d) : ℚ) : ℝ)-rtP g U hL ρ (shI g U hL d))*
        binomialEntropy 1 ((rU act d : ℚ) : ℝ)+η1) := by
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hj := uact_j g U hL act hdep ρ
  have hbox := rtP_box g U hL ρ hnn (shI g U hL d)
  have hσ1 : ((rS g (shI g U hL d) : ℚ) : ℝ) ≤ 1 := by
    have := sum_rS g hs
    rw [← this]
    exact Finset.single_le_sum (f := fun i : Fin g.sizes.length => ((rS g i : ℚ) : ℝ))
      (fun i _ => by rw [rS_eq]; exact_mod_cast hnn i) (Finset.mem_univ _)
  rw [hj]
  split_ifs with h
  · have hub := rU_bounds act hu d
    have hu0 : (0:ℝ) ≤ ((rU act d : ℚ) : ℝ) := by exact_mod_cast hub.1
    have hu1 : ((rU act d : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hub.2
    have ds := abs_le.1 (dev_s g U hL hsz hs hnn hpos d)
    have dr := abs_le.1 (dev_r g U hL hsz hs hnn ρ hρ hpos d)
    have dw := abs_le.1 (dev_w g U hL hsz hs hnn act hdep hu ρ hρ hpos d)
    have h1h : (1:ℝ)/U.h ≤ δ/4 := by
      rw [div_le_iff₀ hh] at hδ; rw [div_le_iff₀ hh]; linarith
    have h3h : (3:ℝ)/U.h = 3*(1/U.h) := by ring
    rw [h3h] at dw
    have hpr : ρ d ≤ U.shellSize d := hρ d
    have hsub : (((U.shellSize d-ρ d : ℕ) : ℝ))/U.h = (U.shellSize d : ℝ)/U.h-(ρ d : ℝ)/U.h := by
      rw [Nat.cast_sub hpr, sub_div]
    rw [bE_scale U.h hpos (((U.shellSize d-ρ d : ℕ) : ℝ)), hsub]
    set σ : ℝ := ((rS g (shI g U hL d) : ℚ) : ℝ)
    set r : ℝ := rtP g U hL ρ (shI g U hL d)
    set u : ℝ := ((rU act d : ℚ) : ℝ)
    set x : ℝ := (U.shellSize d : ℝ)/U.h
    set y : ℝ := (ρ d : ℝ)/U.h
    set z : ℝ := ((unitActOf U ρ act).w d : ℝ)/U.h
    set ε : ℝ := 1/U.h
    have hp0 : 0 ≤ u*(σ-r) := mul_nonneg hu0 (by linarith [hbox.2])
    have hp1 : u*(σ-r) ≤ σ-r := by nlinarith [hbox.2]
    have hr0 := hbox.1
    have hr1 := hbox.2
    have e2 := huc (σ-r) (u*(σ-r)) (x-y) z
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [bE_one_mul _ _ (sub_nonneg.2 hr1)] at e2
    have m2 := mul_le_mul_of_nonneg_left e2 hh.le
    nlinarith
  · have : rU act d = 0 := by rw [rU_eq, if_neg (by omega)]
    rw [this, Rat.cast_zero, bE_one_zero]
    simp only [neg_zero, mul_zero, zero_add]
    exact mul_nonneg hh.le hη1

theorem div_dev {N t K h : ℝ} (hh : 0 < h) (hd : |N-t*h| ≤ K) : |N/h-t| ≤ K/h := by
  rw [show N/h-t = (N-t*h)/h by field_simp, abs_div, abs_of_pos hh]
  exact div_le_div_of_nonneg_right hd hh.le

theorem wsum_le_pout {U : UnitSpec} (ρ : Fin (U.L+1) → ℕ) (act : PriceTreeReplay.Action)
    (hρ : ∀ d, ρ d ≤ U.shellSize d) :
    (unitActOf U ρ act).wsum ≤ (unitActOf U ρ act).pout ρ := by
  have hf := unitActOf_feasible U ρ act hρ
  unfold UnitAct.wsum UnitAct.pout
  refine Finset.sum_le_sum fun d _ => ?_
  split_ifs with h
  · have := hf d h; omega
  · rw [(unitActOf U ρ act).hw d (by omega)]

set_option maxHeartbeats 1600000 in
include hsz hs hnn hρ hL hdep hu hpos hlen in
theorem volExp_le (η1 δ R : ℝ) (huc : ∀ a b a' b' : ℝ, |a| ≤ R → |b| ≤ R → |a'| ≤ R →
      |b'| ≤ R → |a-a'| ≤ δ → |b-b'| ≤ δ → binomialEntropy a b ≤ binomialEntropy a' b'+η1)
    (hη1 : 0 ≤ η1) (hR : (g.c : ℝ)+|(g.v : ℝ)|+3 ≤ R) (hc : (1:ℝ) ≤ g.c)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hδ : (3*((U.L : ℝ)+1)+8+K)/U.h ≤ δ) (hδ1 : δ ≤ 1)
    (hn : |(U.n : ℝ)-(g.c : ℝ)*U.h| ≤ K) (k : ℕ) (hk : |(k : ℝ)-(1-(g.v : ℝ))*U.h| ≤ 8) :
    volExp (unitActOf U ρ act) ρ-binomialEntropy U.n k-2*((U.n : ℝ)-k) ≤
      U.h*(rateT g act (rtP g U hL ρ)+((U.L : ℝ)+6)*η1)+2*(9+2*((U.L : ℝ)+1)) := by
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hj := uact_j g U hL act hdep ρ
  have hjL : act.depth ≤ U.L := by omega
  have hL0 : (0:ℝ) ≤ U.L := Nat.cast_nonneg _
  -- shells
  have hHs : -hSum (unitActOf U ρ act) ρ ≤
      U.h*(-rateH g act (rtP g U hL ρ)+((U.L : ℝ)+1)*η1) := by
    have hR3 : (3:ℝ) ≤ R := by linarith [abs_nonneg (g.v : ℝ)]
    have h4 : 4/(U.h : ℝ) ≤ δ := le_trans (div_le_div_of_nonneg_right (by linarith) hh.le) hδ
    have := fun d => shell_H_dev g U hL hsz hs hnn act hdep hu ρ hρ hpos η1 δ
      (fun a b a' b' h1 h2 h3 h4 h5 h6 => huc a b a' b' (h1.trans hR3) (h2.trans hR3)
        (h3.trans hR3) (h4.trans hR3) h5 h6) hη1 h4 hδ1 d
    unfold hSum rateH
    rw [sum_shI g U hL, ← Finset.sum_neg_distrib]
    refine (Finset.sum_le_sum fun d _ => this d).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_neg_distrib]
    push_cast
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun d _ => by rw [neg_mul]; rfl
  -- quantities
  have hbox := rtP_box g U hL ρ hnn
  have hX0 := rateX_nonneg g act hlen hu hbox
  have hW0 := rateW_nonneg g act hlen hu hbox
  have hWP := rateW_le_P g act hlen hu hbox
  have hP : rateP g act (rtP g U hL ρ) =
      1-(((g.sizes.take act.depth).sum : ℚ) : ℝ)-rateX g act (rtP g U hL ρ) := by
    rw [one_sub_take g act hs hlen]
    unfold rateP rateX
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hdd0 := cum_nonneg g hnn act.depth
  -- naturals
  have hsj : U.sizes act.depth ≤ U.h := (U.hmono hjL).trans U.hsize
  have hpo : (unitActOf U ρ act).pout ρ ≤ U.h-U.sizes act.depth := by
    have h1 : (unitActOf U ρ act).pout ρ ≤
        ∑ d : Fin (U.L+1), (if (unitActOf U ρ act).j ≤ d.val then U.shellSize d else 0) :=
      Finset.sum_le_sum fun d _ => by split_ifs <;> omega
    rw [UnitSpec.sum_shellSize U _ (by rw [hj]; exact hjL), hj] at h1
    exact h1
  have hwp := wsum_le_pout ρ act hρ
  have hhn := U.hh
  -- deviations
  have dn := div_dev hh hn
  have dj := div_dev hh (prefix_dev g U hsz hnn act.depth hjL)
  have dP := devP g U hL hsz hs hnn act hlen hdep ρ hρ hpos
  have dW := devW g U hL hsz hs hnn act hdep hu ρ hρ hpos
  have dk := div_dev hh hk
  -- scale
  have s1 : binomialEntropy U.n (U.sizes (unitActOf U ρ act).j) =
      U.h*binomialEntropy ((U.n : ℝ)/U.h) ((U.sizes act.depth : ℝ)/U.h) := by
    rw [hj]; exact bE_scale U.h hpos _ _
  have s2 : binomialEntropy U.h (U.sizes (unitActOf U ρ act).j) =
      U.h*binomialEntropy 1 ((U.sizes act.depth : ℝ)/U.h) := by
    rw [hj, bE_scale U.h hpos, div_self hh.ne']
  have s3 : binomialEntropy ((U.n-U.sizes (unitActOf U ρ act).j : ℕ) : ℝ) ((unitActOf U ρ act).pout ρ) =
      U.h*binomialEntropy ((U.n : ℝ)/U.h-(U.sizes act.depth : ℝ)/U.h)
        (((unitActOf U ρ act).pout ρ : ℝ)/U.h) := by
    rw [hj, bE_scale U.h hpos, Nat.cast_sub (by omega), sub_div]
  have s4 : binomialEntropy ((unitActOf U ρ act).pout ρ) (unitActOf U ρ act).wsum =
      U.h*binomialEntropy (((unitActOf U ρ act).pout ρ : ℝ)/U.h)
        (((unitActOf U ρ act).wsum : ℝ)/U.h) := bE_scale U.h hpos _ _
  have s5 : binomialEntropy U.n k = U.h*binomialEntropy ((U.n : ℝ)/U.h) ((k : ℝ)/U.h) :=
    bE_scale U.h hpos _ _
  have s6 : (((U.n-U.sizes (unitActOf U ρ act).j-(unitActOf U ρ act).pout ρ : ℕ)) : ℝ) =
      (U.n : ℝ)-U.sizes act.depth-(unitActOf U ρ act).pout ρ := by
    rw [hj, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  unfold volExp
  rw [s1, s2, s3, s4, s5, s6]
  -- name everything
  set c : ℝ := ((g.c : ℚ) : ℝ) with hcdef
  set v : ℝ := ((g.v : ℚ) : ℝ) with hvdef
  set dd : ℝ := (((g.sizes.take act.depth).sum : ℚ) : ℝ) with hdddef
  set X := rateX g act (rtP g U hL ρ) with hXdef
  set W := rateW g act (rtP g U hL ρ) with hWdef
  set P := rateP g act (rtP g U hL ρ) with hPdef
  set H := rateH g act (rtP g U hL ρ) with hHdef
  set ε : ℝ := 1/U.h with hεdef
  have hhε : (U.h : ℝ)*ε = 1 := by rw [hεdef]; field_simp
  have hε0 : 0 < ε := by positivity
  have hεδ : (3*((U.L : ℝ)+1)+8+K)*ε ≤ δ := by
    rw [hεdef, mul_one_div]; exact hδ
  have hLε : 0 ≤ (U.L : ℝ)*ε := mul_nonneg hL0 hε0.le
  have hKε : 0 ≤ K*ε := mul_nonneg hK0 hε0.le
  have hε1 : ε ≤ δ/11 := by linarith
  set a1 : ℝ := (U.n : ℝ)/U.h with ha1
  set a2 : ℝ := (U.sizes act.depth : ℝ)/U.h with ha2
  set a3 : ℝ := ((unitActOf U ρ act).pout ρ : ℝ)/U.h with ha3
  set a4 : ℝ := ((unitActOf U ρ act).wsum : ℝ)/U.h with ha4
  set a5 : ℝ := (k : ℝ)/U.h with ha5
  have e1 : (U.n : ℝ) = U.h*a1 := by rw [ha1]; field_simp
  have e2 : (U.sizes act.depth : ℝ) = U.h*a2 := by rw [ha2]; field_simp
  have e3 : ((unitActOf U ρ act).pout ρ : ℝ) = U.h*a3 := by rw [ha3]; field_simp
  have e5 : (k : ℝ) = U.h*a5 := by rw [ha5]; field_simp
  rw [e1, e2, e3, e5]
  -- the deviations in ε
  have dn' := abs_le.1 (show |a1-c| ≤ K*ε by rw [hεdef]; linarith [dn, show K/U.h = K*(1/U.h) by ring])
  have dj' := abs_le.1 (show |a2-dd| ≤ ε by rw [hεdef]; exact dj)
  have dP' := abs_le.1 (show |a3-P| ≤ 2*((U.L : ℝ)+1)*ε by
    rw [hεdef, mul_one_div]; exact dP)
  have dW' := abs_le.1 (show |a4-W| ≤ 3*((U.L : ℝ)+1)*ε by
    rw [hεdef, mul_one_div]; exact dW)
  have dk' := abs_le.1 (show |a5-(1-v)| ≤ 8*ε by
    rw [hεdef, mul_one_div]; exact dk)
  -- ranges
  have ha20 : 0 ≤ a2 := by positivity
  have ha21 : a2 ≤ 1 := by rw [ha2, div_le_one hh]; exact_mod_cast hsj
  have ha30 : 0 ≤ a3 := by positivity
  have ha31 : a3 ≤ 1-a2 := by
    have : ((unitActOf U ρ act).pout ρ : ℝ) ≤ ((U.h-U.sizes act.depth : ℕ) : ℝ) := by exact_mod_cast hpo
    rw [Nat.cast_sub hsj] at this
    rw [ha3, ha2, div_le_iff₀ hh, sub_mul, div_mul_cancel₀ _ hh.ne', one_mul]; linarith
  have ha40 : 0 ≤ a4 := by positivity
  have ha43 : a4 ≤ a3 := by
    rw [ha4, ha3]; exact div_le_div_of_nonneg_right (by exact_mod_cast hwp) hh.le
  have ha50 : 0 ≤ a5 := by positivity
  have hv1 := neg_abs_le v
  have hv2 := le_abs_self v
  have hXP : X ≤ 1-dd := by linarith
  -- uniform continuity
  have hb : ∀ x : ℝ, -R ≤ x → x ≤ R → |x| ≤ R := fun x h1 h2 => abs_le.2 ⟨h1, h2⟩
  have t1 := huc a1 a2 c dd (hb _ (by linarith) (by linarith)) (hb _ (by linarith) (by linarith))
    (hb _ (by linarith) (by linarith)) (hb _ (by linarith) (by linarith))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have t2 := huc 1 dd 1 a2 (hb _ (by linarith) (by linarith)) (hb _ (by linarith) (by linarith))
    (hb _ (by linarith) (by linarith)) (hb _ (by linarith) (by linarith))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have t3 := huc (a1-a2) a3 (c-dd) P (hb _ (by linarith) (by linarith))
    (hb _ (by linarith) (by linarith)) (hb _ (by linarith) (by linarith))
    (hb _ (by linarith) (by linarith))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have t4 := huc a3 a4 P W (hb _ (by linarith) (by linarith)) (hb _ (by linarith) (by linarith))
    (hb _ (by linarith) (by linarith)) (hb _ (by linarith) (by linarith))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have t5 := huc c (1-v) a1 a5 (hb _ (by linarith) (by linarith))
    (hb _ (by linarith) (by linarith)) (hb _ (by linarith) (by linarith))
    (hb _ (by linarith) (by linarith))
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have m1 := mul_le_mul_of_nonneg_left t1 hh.le
  have m2 := mul_le_mul_of_nonneg_left t2 hh.le
  have m3 := mul_le_mul_of_nonneg_left t3 hh.le
  have m4 := mul_le_mul_of_nonneg_left t4 hh.le
  have m5 := mul_le_mul_of_nonneg_left t5 hh.le
  have hlin : U.h*a5-U.h*a2-U.h*a3 ≤ U.h*(X-v)+(9+2*((U.L : ℝ)+1)) := by
    have : a5-a2-a3 ≤ (X-v)+(9+2*((U.L : ℝ)+1))*ε := by linarith
    have := mul_le_mul_of_nonneg_left this hh.le
    have hLhε : (U.h : ℝ)*((U.L : ℝ)*ε) = U.L := by rw [mul_left_comm, hhε, mul_one]
    linarith
  unfold rateT mixTableCost
  rw [← hcdef, ← hvdef, ← hdddef, ← hXdef, ← hHdef, ← hPdef, ← hWdef]
  have hPe : (1:ℝ)-dd-X = P := by linarith
  rw [hPe]
  linarith

end vdev


private theorem uvr_pow_comb (Y : ℝ) (G : ℕ) :
    8*Y^(G+7)*Y^G*Y^(G+1)*Y*(4:ℝ)^(9+2*G) = 8*(4:ℝ)^(9+2*G)*Y^(3*G+9) := by ring

private theorem uvr_fin (V LF A B N1 C Q4 E1 E2 T W Ph Tf Tg X : ℝ)
    (hLF : 0 ≤ LF) (hA : 0 ≤ A) (hB : 0 ≤ B) (hN1 : 0 ≤ N1) (hC : 0 ≤ C) (hQ : 0 ≤ Q4)
    (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hT : 0 ≤ T) (hW : 0 ≤ W)
    (hvc : V ≤ 8*LF*A*B*X) (hX : X ≤ E1*E2*T*W) (hE1le : E1 ≤ N1*C) (hE2e : E2 = Q4)
    (hpoly : 8*LF*A*B*N1*W ≤ Ph) (hPT : Ph*T = Tf) (hTf : Tf ≤ Tg) :
    V ≤ (C*Q4)*Tg := by
  have h8 : 0 ≤ 8*LF*A*B := by positivity
  subst hE2e
  have s1 : 8*LF*A*B*X ≤ 8*LF*A*B*((N1*C)*E2*T*W) :=
    mul_le_mul_of_nonneg_left (hX.trans (by gcongr)) h8
  have s2 : 8*LF*A*B*((N1*C)*E2*T*W) = (8*LF*A*B*N1*W)*((C*E2)*T) := by ring
  have s3 : (8*LF*A*B*N1*W)*((C*E2)*T) ≤ Ph*((C*E2)*T) :=
    mul_le_mul_of_nonneg_right hpoly (by positivity)
  have s4 : Ph*((C*E2)*T) = (C*E2)*Tf := by rw [← hPT]; ring
  have s5 : (C*E2)*Tf ≤ (C*E2)*Tg := mul_le_mul_of_nonneg_left hTf (by positivity)
  linarith

/-- **Unit volume at rate `T`,** against the base words with `k ≈ (1-v)h` private sites. -/
theorem unit_vol_rate (g : PriceTreeReplay.Geometry) (hs : g.sizes.sum = 1)
    (hnn : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i) (hc : 1 ≤ g.c) (η : ℝ) (hη : 0 < η)
    (K : ℝ) (hK0 : 0 ≤ K) :
    ∃ N : ℕ, ∀ (U : UnitSpec) (hL : U.L+1 = g.sizes.length)
      (_hsz : ∀ t ≤ U.L, U.sizes t = ⌊(((g.sizes.take t).sum : ℚ) : ℝ)*U.h⌋₊)
      (_hn : |(U.n : ℝ)-(g.c : ℝ)*U.h| ≤ K)
      (act : PriceTreeReplay.Action) (_hlen : act.depth+act.owners.length = g.sizes.length)
      (_hdep : act.depth < g.sizes.length) (_hu : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1)
      (ρ : Fin (U.L+1) → ℕ) (_hρ : ∀ d, ρ d ≤ U.shellSize d), N ≤ U.h →
      ∀ (S : (unitActOf U ρ act).Sample), SampleOK (unitActOf U ρ act) ρ S →
      ∀ k : ℕ, k ≤ U.n → |(k : ℝ)-(1-(g.v : ℝ))*U.h| ≤ 8 →
      (∑ gg, (((unitActOf U ρ act).unitSys ρ S).keys gg : ℝ)) ≤
        ((U.n.choose k : ℝ)*4^(U.n-k))*(2:ℝ)^((U.h : ℝ)*(rateT g act (rtP g U hL ρ)+η)) := by
  have hc' : (1:ℝ) ≤ g.c := by exact_mod_cast hc
  set G := g.sizes.length with hG
  have hG0 : (0:ℝ) < G := by
    have : 0 < G := by
      rcases Nat.eq_zero_or_pos G with h | h
      · exfalso; rw [hG, List.length_eq_zero_iff] at h; rw [h] at hs; simp at hs
      · exact h
    exact_mod_cast this
  set η1 := η/(4*((G : ℝ)+5)) with hη1
  have hη1p : 0 < η1 := by positivity
  set R : ℝ := (g.c : ℝ)+|(g.v : ℝ)|+3 with hR
  obtain ⟨δ0, hδ0, huc⟩ := bE_uc R η1 hη1p
  set δ := min δ0 1 with hδ
  have hδp : 0 < δ := lt_min hδ0 one_pos
  obtain ⟨Np, hNp⟩ := poly_absorb (8*4^(9+2*G)) ((g.c : ℝ)+K+2) (by linarith) (3*G+9) (η/2) (by positivity)
  refine ⟨max (max (⌈(3*(G : ℝ)+8+K)/δ⌉₊+1) Np) 1, ?_⟩
  intro U hL hsz hn act hlen hdep hu ρ hρ hN S hok k hkn hk
  have hN1 : ⌈(3*(G : ℝ)+8+K)/δ⌉₊+1 ≤ U.h := le_trans (le_max_left _ _) (le_of_max_le_left hN)
  have hN2 : Np ≤ U.h := le_trans (le_max_right _ _) (le_of_max_le_left hN)
  have hpos : 0 < U.h := le_of_max_le_right hN
  have hh : (0:ℝ) < U.h := by exact_mod_cast hpos
  have hLr : ((U.L : ℝ)+1) = G := by rw [hG]; exact_mod_cast hL
  have hδh : (3*((U.L : ℝ)+1)+8+K)/U.h ≤ δ := by
    rw [hLr, div_le_iff₀ hh]
    have a := Nat.le_ceil ((3*(G : ℝ)+8+K)/δ)
    have b : ((⌈(3*(G : ℝ)+8+K)/δ⌉₊ : ℕ) : ℝ)+1 ≤ U.h := by exact_mod_cast hN1
    rw [div_le_iff₀ hδp] at a; nlinarith
  have huc' : ∀ a b a' b' : ℝ, |a| ≤ R → |b| ≤ R → |a'| ≤ R → |b'| ≤ R → |a-a'| ≤ δ → |b-b'| ≤ δ →
      binomialEntropy a b ≤ binomialEntropy a' b'+η1 := fun a b a' b' h1 h2 h3 h4 h5 h6 =>
    huc a b a' b' h1 h2 h3 h4 (h5.trans (min_le_left _ _)) (h6.trans (min_le_left _ _))
  have hj := uact_j g U hL act hdep ρ
  have hjL : (unitActOf U ρ act).j ≤ U.L := by rw [hj]; omega
  have hsj : U.sizes (unitActOf U ρ act).j ≤ U.h := (U.hmono hjL).trans U.hsize
  have hvc := vol_comb (unitActOf U ρ act) ρ S hok hρ hsj hjL (unitActOf_feasible U ρ act hρ)
  have hve := volExp_le g U hL hsz hs hnn act hlen hdep hu ρ hρ hpos η1 δ R huc' hη1p.le le_rfl hc'
    K hK0 hδh (min_le_right _ _) hn k hk
  rw [hLr] at hve
  -- the base share
  have hb1 := two_rpow_le_choose U.n k hkn
  have hb2 : (2:ℝ)^(2*((U.n : ℝ)-k)) = 4^(U.n-k) := by
    rw [← Nat.cast_sub hkn, Real.rpow_mul (by norm_num), show (2:ℝ)^(2:ℝ) = 4 by norm_num,
      Real.rpow_natCast]
  have hexp : (2:ℝ)^(volExp (unitActOf U ρ act) ρ) ≤
      (2:ℝ)^(binomialEntropy U.n k)*(2:ℝ)^(2*((U.n : ℝ)-k))*
        (2:ℝ)^((U.h : ℝ)*(rateT g act (rtP g U hL ρ)+((G : ℝ)+5)*η1))*(2:ℝ)^(2*(9+2*(G : ℝ))) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : (U.L : ℝ)+6 = G+5 := by linarith
    rw [this] at hve; linarith
  have hGη : ((G : ℝ)+5)*η1 = η/4 := by rw [hη1]; field_simp
  rw [hGη] at hexp
  -- polynomial
  have hh1' : (1:ℝ) ≤ U.h := by exact_mod_cast hpos
  have hKh : K ≤ K*U.h := by have := mul_le_mul_of_nonneg_left hh1' hK0; linarith
  have hKh0 : 0 ≤ K*U.h := mul_nonneg hK0 hh.le
  have hch : (U.h : ℝ) ≤ (g.c : ℝ)*U.h := by
    have := mul_le_mul_of_nonneg_right hc' hh.le; linarith
  have hn' : (U.n : ℝ)+2 ≤ ((g.c : ℝ)+K+2)*U.h+4 := by linarith [(abs_le.1 hn).2]
  have hh1 : (U.h : ℝ)+1 ≤ ((g.c : ℝ)+K+2)*U.h+4 := by linarith
  have hX : (1:ℝ) ≤ ((g.c : ℝ)+K+2)*U.h+4 := by linarith
  set Y : ℝ := ((g.c : ℝ)+K+2)*U.h+4 with hY
  have hpoly : 8*(UnitAct.listFactor U : ℝ)*((U.n : ℝ)+2)^U.L*((U.h : ℝ)+1)^(U.L+2)*((U.n : ℝ)+1)*
      (2:ℝ)^(2*(9+2*(G : ℝ))) ≤ (2:ℝ)^((η/2)*U.h) := by
    refine le_trans ?_ (hNp U.h hN2)
    have e4 : (2:ℝ)^(2*(9+2*(G : ℝ))) = 4^(9+2*G) := by
      rw [Real.rpow_mul (by norm_num), show (2:ℝ)^(2:ℝ) = 4 by norm_num]
      exact_mod_cast Real.rpow_natCast 4 (9+2*G)
    rw [e4]
    have hLG : U.L+1 = G := by rw [hG]; exact hL
    have h1 : (UnitAct.listFactor U : ℝ) ≤ Y^(G+7) := by
      unfold UnitAct.listFactor; push_cast
      calc ((U.n : ℝ)+2)^(U.L+8) ≤ Y^(U.L+8) := pow_le_pow_left₀ (by positivity) hn' _
        _ = _ := by congr 1; omega
    have h2 : ((U.n : ℝ)+2)^U.L ≤ Y^G :=
      (pow_le_pow_left₀ (by positivity) hn' _).trans (pow_le_pow_right₀ hX (by omega))
    have h3 : ((U.h : ℝ)+1)^(U.L+2) ≤ Y^(G+1) := by
      calc ((U.h : ℝ)+1)^(U.L+2) ≤ Y^(U.L+2) := pow_le_pow_left₀ (by positivity) hh1 _
        _ = _ := by congr 1; omega
    have h4 : (U.n : ℝ)+1 ≤ Y := by linarith
    calc 8*(UnitAct.listFactor U : ℝ)*((U.n : ℝ)+2)^U.L*((U.h : ℝ)+1)^(U.L+2)*((U.n : ℝ)+1)*4^(9+2*G)
        ≤ 8*Y^(G+7)*Y^G*Y^(G+1)*Y*4^(9+2*G) := by gcongr
      _ = 8*4^(9+2*G)*Y^(3*G+9) := uvr_pow_comb Y G
  have hexpT : (η/2)*U.h + (U.h : ℝ)*(rateT g act (rtP g U hL ρ)+η/4) =
      (U.h : ℝ)*(rateT g act (rtP g U hL ρ)+3*η/4) := by ring
  have hPT : (2:ℝ)^((η/2)*U.h) * (2:ℝ)^((U.h : ℝ)*(rateT g act (rtP g U hL ρ)+η/4)) =
      (2:ℝ)^((U.h : ℝ)*(rateT g act (rtP g U hL ρ)+3*η/4)) := by
    rw [← Real.rpow_add two_pos, hexpT]
  have hTf : (2:ℝ)^((U.h : ℝ)*(rateT g act (rtP g U hL ρ)+3*η/4)) ≤
      (2:ℝ)^((U.h : ℝ)*(rateT g act (rtP g U hL ρ)+η)) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have := mul_le_mul_of_nonneg_left (show 3*η/4 ≤ η by linarith) hh.le
    nlinarith
  exact uvr_fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    hvc hexp hb1 hb2 hpoly hPT hTf
end
end APSPResearch.Frontier

#print axioms APSPResearch.Frontier.words_card_ge
#print axioms APSPResearch.Frontier.vol_comb
#print axioms APSPResearch.Frontier.unit_route_rate
#print axioms APSPResearch.Frontier.devP
#print axioms APSPResearch.Frontier.shell_H_dev
#print axioms APSPResearch.Frontier.volExp_le
#print axioms APSPResearch.Frontier.unit_vol_rate


end

/-! ### merged from `FrontierH2_MixUMFix` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch.Frontier
open APSPResearch.Mix
open scoped BigOperators

/-- `propShare` is within `F-1` of `m/F`, scaled by `F` (any `f`). -/
theorem umfix_propShare_dev : ∀ (F m f : ℕ), 1 ≤ F →
    |(F : ℤ)*(propShare m F f : ℤ)-(m : ℤ)| ≤ (F : ℤ)-1 := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
  intro m f hF
  rcases Nat.lt_or_ge F 2 with h1 | h2
  · have hF1 : F = 1 := by omega
    subst hF1; rw [propShare_one]; simp
  · rw [propShare_ge_two h2]
    set a := F/2 with ha
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ F-a := by omega
    have hdiv := Nat.div_add_mod (m*a) F
    have hmod := Nat.mod_lt (m*a) (show 0 < F by omega)
    set q := m*a/F with hq
    set r := m*a % F with hr
    have hqm : q ≤ m := by
      have : m*a ≤ m*F := Nat.mul_le_mul_left _ (by omega)
      exact Nat.div_le_of_le_mul (by linarith)
    split_ifs with hf
    · have h := ih a (by omega) q f ha1
      rw [abs_le] at h ⊢
      obtain ⟨h3, h4⟩ := h
      -- F p - m with a p - q ∈ [-(a-1), a-1], F q = m a - r
      set p := (propShare q a f : ℤ)
      have e : (F : ℤ)*q = (m : ℤ)*a-r := by
        have := congrArg (Nat.cast : ℕ → ℤ) hdiv
        push_cast at this; linarith
      have hFa : (F : ℤ) ≤ 2*a+1 := by omega
      have hFa' : 2*(a : ℤ) ≤ F := by omega
      have hr0 : (0 : ℤ) ≤ r := by positivity
      have hrF : (r : ℤ) ≤ F-1 := by omega
      -- a*(F p - m) = F (a p - q) + (F q - m a) = F(a p - q) - r
      have key : (a : ℤ)*((F : ℤ)*p-m) = (F : ℤ)*((a : ℤ)*p-q)-r := by linear_combination e
      constructor
      · -- a(Fp - m) ≥ -F(a-1) - (F-1) > -a F  ⇒ Fp - m > -F
        by_contra hc
        push Not at hc
        have : (F : ℤ)*p-m ≤ -(F : ℤ) := by omega
        have h5 : (a : ℤ)*((F : ℤ)*p-m) ≤ (a : ℤ)*(-(F : ℤ)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        have h6 : (F : ℤ)*(-((a : ℤ)-1)) ≤ (F : ℤ)*((a : ℤ)*p-q) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        nlinarith
      · have h6 : (F : ℤ)*((a : ℤ)*p-q) ≤ (F : ℤ)*((a : ℤ)-1) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        by_contra hc
        push Not at hc
        have : (F : ℤ) ≤ (F : ℤ)*p-m := by omega
        have h5 : (a : ℤ)*(F : ℤ) ≤ (a : ℤ)*((F : ℤ)*p-m) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        nlinarith
    · set b := F-a with hb
      have h := ih b (by omega) (m-q) (f-a) hb1
      rw [abs_le] at h ⊢
      obtain ⟨h3, h4⟩ := h
      set p := (propShare (m-q) b (f-a) : ℤ)
      have hmq : ((m-q : ℕ) : ℤ) = (m : ℤ)-q := by push_cast [Nat.cast_sub hqm]; ring
      rw [hmq] at h3 h4
      have e : (F : ℤ)*q = (m : ℤ)*a-r := by
        have := congrArg (Nat.cast : ℕ → ℤ) hdiv
        push_cast at this; linarith
      have hab : (a : ℤ)+b = F := by omega
      have hr0 : (0 : ℤ) ≤ r := by positivity
      have hrF : (r : ℤ) ≤ F-1 := by omega
      -- b (F p - m) = F (b p - (m-q)) + (F (m - q) - m b) = F(b p - (m-q)) + r
      have key : (b : ℤ)*((F : ℤ)*p-m) = (F : ℤ)*((b : ℤ)*p-((m : ℤ)-q))+r := by
        linear_combination (-1 : ℤ)*e - (m : ℤ)*hab
      constructor
      · have h6 : (F : ℤ)*(-((b : ℤ)-1)) ≤ (F : ℤ)*((b : ℤ)*p-((m : ℤ)-q)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        by_contra hc
        push Not at hc
        have : (F : ℤ)*p-m ≤ -(F : ℤ) := by omega
        have h5 : (b : ℤ)*((F : ℤ)*p-m) ≤ (b : ℤ)*(-(F : ℤ)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        nlinarith
      · have h6 : (F : ℤ)*((b : ℤ)*p-((m : ℤ)-q)) ≤ (F : ℤ)*((b : ℤ)-1) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        by_contra hc
        push Not at hc
        have : (F : ℤ) ≤ (F : ℤ)*p-m := by omega
        have h5 : (b : ℤ)*(F : ℤ) ≤ (b : ℤ)*((F : ℤ)*p-m) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        nlinarith

/-- Real form: `|p - m/F| ≤ 1 - 1/F`. -/
theorem umfix_propShare_dev_real (F m f : ℕ) (hF : 1 ≤ F) :
    |(propShare m F f : ℝ)-(m : ℝ)/F| ≤ 1-1/(F : ℝ) := by
  have h := umfix_propShare_dev F m f hF
  have hFr : (0 : ℝ) < F := by exact_mod_cast hF
  have h' : |(F : ℝ)*(propShare m F f : ℝ)-(m : ℝ)| ≤ (F : ℝ)-1 := by
    have := (Int.cast_le (R := ℝ)).2 h
    push_cast at this
    simpa using this
  have e : (propShare m F f : ℝ)-(m : ℝ)/F = ((F : ℝ)*(propShare m F f : ℝ)-(m : ℝ))/F := by
    field_simp
  rw [e, abs_div, abs_of_pos hFr, div_le_iff₀ hFr]
  have : (1-1/(F : ℝ))*F = F-1 := by field_simp
  rw [this]; exact h'

/-- The new site clause holds for the geometry: `S = 2⌈c·mid⌉`, `n_f = propShare S F f`,
`mass = 2·mid`: `|n_f - c·mass/F| ≤ 2` (in fact `< 1+1/F`). -/
theorem umfix_sites_clause (c : ℝ) (hc : 0 ≤ c) (mid F f : ℕ) (hF : 1 ≤ F) :
    |((propShare (2*⌈c*(mid : ℝ)⌉₊) F f : ℕ) : ℝ)-c*((2*mid : ℕ) : ℝ)/F| ≤ 2 := by
  set S := 2*⌈c*(mid : ℝ)⌉₊ with hS
  have hFr : (0 : ℝ) < F := by exact_mod_cast hF
  have hFr1 : (1 : ℝ) ≤ F := by exact_mod_cast hF
  have h1 := umfix_propShare_dev_real F S f hF
  have hcm : 0 ≤ c*(mid : ℝ) := mul_nonneg hc (Nat.cast_nonneg _)
  have hc1 : c*(mid : ℝ) ≤ ⌈c*(mid : ℝ)⌉₊ := Nat.le_ceil _
  have hc2 : (⌈c*(mid : ℝ)⌉₊ : ℝ) < c*(mid : ℝ)+1 := Nat.ceil_lt_add_one hcm
  have hSr : (S : ℝ) = 2*(⌈c*(mid : ℝ)⌉₊ : ℝ) := by rw [hS]; push_cast; ring
  have hd : |(S : ℝ)/F-c*((2*mid : ℕ) : ℝ)/F| ≤ 2/F := by
    rw [show (S : ℝ)/F-c*((2*mid : ℕ) : ℝ)/F = ((S : ℝ)-c*((2*mid : ℕ) : ℝ))/F by ring,
      abs_div, abs_of_pos hFr]
    refine div_le_div_of_nonneg_right ?_ hFr.le
    rw [abs_le]; push_cast; constructor <;> nlinarith
  have h2F : 2/(F : ℝ) ≤ 1+1/F := by
    rw [div_le_iff₀ hFr, add_mul, div_mul_cancel₀ _ hFr.ne']; nlinarith
  calc _ ≤ |(propShare S F f : ℝ)-(S : ℝ)/F|+|(S : ℝ)/F-c*((2*mid : ℕ) : ℝ)/F| := abs_sub_le _ _ _
    _ ≤ (1-1/(F : ℝ))+(1+1/F) := add_le_add h1 (hd.trans h2F)
    _ = 2 := by ring

/-- Consumer side: from the new clause and the spread clause, `|n_f - c·h_f| ≤ c+2`. -/
theorem umfix_unit_dev {F : ℕ} (fam : Mix.UnitFam F) (c : ℝ) (hc : 0 ≤ c)
    (hn : ∀ f, |((fam.U f).n : ℝ)-c*(fam.mass : ℝ)/F| ≤ 2)
    (hh : ∀ f f', (fam.U f).h ≤ (fam.U f').h+1) (f : Fin F) :
    |((fam.U f).n : ℝ)-c*(fam.U f).h| ≤ c+2 := by
  have hF : (0 : ℝ) < F := by exact_mod_cast Nat.zero_lt_of_lt f.isLt
  have hm : (fam.mass : ℝ) = ∑ f', ((fam.U f').h : ℝ) := by
    unfold Mix.UnitFam.mass; push_cast; rfl
  have hdev : |((fam.U f).h : ℝ)-(fam.mass : ℝ)/F| ≤ 1 := by
    have hlo : (fam.mass : ℝ) ≤ F*(((fam.U f).h : ℝ)+1) := by
      rw [hm]
      calc ∑ f', ((fam.U f').h : ℝ) ≤ ∑ _f' : Fin F, (((fam.U f).h : ℝ)+1) :=
            Finset.sum_le_sum fun f' _ => by exact_mod_cast hh f' f
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hhi : F*(((fam.U f).h : ℝ)-1) ≤ (fam.mass : ℝ) := by
      rw [hm]
      calc F*(((fam.U f).h : ℝ)-1) = ∑ _f' : Fin F, (((fam.U f).h : ℝ)-1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun f' _ => by
            have := hh f f'
            have : ((fam.U f).h : ℝ) ≤ (fam.U f').h+1 := by exact_mod_cast this
            linarith
    have a1 : (fam.mass : ℝ)/F ≤ (fam.U f).h+1 := by rw [div_le_iff₀ hF]; linarith
    have a2 : ((fam.U f).h : ℝ)-1 ≤ (fam.mass : ℝ)/F := by rw [le_div_iff₀ hF]; linarith
    rw [abs_le]; constructor <;> linarith
  have h1 := hn f
  calc |((fam.U f).n : ℝ)-c*(fam.U f).h|
      ≤ |((fam.U f).n : ℝ)-c*(fam.mass : ℝ)/F|+|c*(fam.mass : ℝ)/F-c*(fam.U f).h| := abs_sub_le _ _ _
    _ ≤ 2+c*1 := by
        refine add_le_add h1 ?_
        rw [show c*(fam.mass : ℝ)/F-c*(fam.U f).h = -(c*(((fam.U f).h : ℝ)-(fam.mass : ℝ)/F)) by ring,
          abs_neg, abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left hdev hc
    _ = c+2 := by ring

/-- Consumer side (Q3 cost lemmas): the old upper bound `n ≤ |c|+2+2m|c|/F` follows from the new
clause and `mass = 2m`, so `h2Q3_cat_le`, `h2Q3_margW_le`, `h2Q3S_n_real` keep their statements. -/
theorem umfix_n_upper (n c mass m F : ℝ) (hF : 0 < F) (hm : 0 ≤ m) (hmass : mass = 2*m)
    (hN : |n-c*mass/F| ≤ 2) : n ≤ |c|+2+2*m*(|c|/F) := by
  have h3 := (abs_le.mp hN).2
  rw [hmass] at h3
  have h4 : c*(2*m)/F ≤ 2*m*(|c|/F) := by
    rw [show c*(2*m)/F = 2*m*(c/F) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_abs_self c) hF.le) (by positivity)
  have := abs_nonneg c
  linarith

end APSPResearch.Frontier

end

/-! ### merged from `FrontierH2_Mix_CountsAgg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_classCounts`, layer 4: aggregation over the units of a class

`agg`: for a finite family of concave (Jensen on the box) continuous rate functions `Φ a`, the
`h`-weighted sum of the unit rates `Σ_f h_f Φ_{sel f}(x_f)` is at most
`(Σ_f h_f)·(Σ_a λ_a ψ_a + 2η)`, where `λ_a` is the fraction of units with action `a` and `ψ_a`
dominates `Φ_a` at the mean profile `mean_a` of the near-profiles `y_f`, once all `h_f` are large
and within `1` of each other.
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate APSPResearch.Mix
open scoped BigOperators
noncomputable section

/-- Weighted and plain means of nearby points are close. -/
theorem avg_close {F : ℕ} (A : Finset (Fin F)) (hA : A.Nonempty) (h : Fin F → ℕ) (δ : ℝ)
    (hN : ∀ f, (2:ℝ)/h f ≤ δ) (hpos : ∀ f, 0 < h f) (hh1 : ∀ f f', h f ≤ h f'+1)
    (x y : Fin F → ℝ) (hx : ∀ f, |x f| ≤ 1) (hxy : ∀ f, |x f-y f| ≤ 1/h f) :
    |(∑ f ∈ A, (h f : ℝ)/(∑ f' ∈ A, (h f' : ℝ))*x f)-(∑ f ∈ A, y f)/A.card| ≤ δ := by
  set H := ∑ f' ∈ A, (h f' : ℝ) with hH
  have hcard : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hhp : ∀ f, (0:ℝ) < h f := fun f => by exact_mod_cast hpos f
  have hHp : 0 < H := Finset.sum_pos (fun f _ => hhp f) hA
  have hδ2 : ∀ f, (1:ℝ)/h f ≤ δ/2 := fun f => by
    have := hN f; rw [div_le_iff₀ (hhp f)] at this ⊢; linarith
  have h1 : ∀ f, 1 ≤ δ/2*h f := fun f => by
    have := hδ2 f; rw [div_le_iff₀ (hhp f)] at this; linarith
  have hAH : (A.card : ℝ) ≤ δ/2*H := by
    rw [hH, Finset.mul_sum]
    calc (A.card : ℝ) = ∑ f ∈ A, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun f _ => h1 f
  have hw : ∀ f ∈ A, |(h f : ℝ)/H-1/A.card| ≤ 1/H := by
    intro f _
    have e : (h f : ℝ)/H-1/A.card = ((h f : ℝ)*A.card-H)/(H*A.card) := by field_simp
    have hs : |(h f : ℝ)*A.card-H| ≤ A.card := by
      have : (h f : ℝ)*A.card-H = ∑ f' ∈ A, ((h f : ℝ)-h f') := by
        rw [Finset.sum_sub_distrib, hH]; simp [mul_comm]
      rw [this]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ f' ∈ A, |(h f : ℝ)-h f'| ≤ ∑ f' ∈ A, (1:ℝ) := Finset.sum_le_sum fun f' _ => by
            have a1 : (h f : ℝ) ≤ h f'+1 := by exact_mod_cast hh1 f f'
            have a2 : (h f' : ℝ) ≤ h f+1 := by exact_mod_cast hh1 f' f
            exact abs_le.2 ⟨by linarith, by linarith⟩
        _ = A.card := by simp
    rw [e, abs_div, abs_of_pos (mul_pos hHp hcard), div_le_div_iff₀ (mul_pos hHp hcard) hHp]
    have := mul_le_mul_of_nonneg_right hs hHp.le
    linarith
  have e : (∑ f ∈ A, (h f : ℝ)/H*x f)-(∑ f ∈ A, y f)/A.card =
      (∑ f ∈ A, ((h f : ℝ)/H-1/A.card)*x f)+(∑ f ∈ A, (x f-y f))/A.card := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    field_simp; ring
  rw [e]
  have b1 : |∑ f ∈ A, ((h f : ℝ)/H-1/A.card)*x f| ≤ δ/2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ f ∈ A, |((h f : ℝ)/H-1/A.card)*x f| ≤ ∑ f ∈ A, 1/H := Finset.sum_le_sum fun f hf => by
          rw [abs_mul]
          calc _ ≤ 1/H*1 := mul_le_mul (hw f hf) (hx f) (abs_nonneg _) (by positivity)
            _ = 1/H := mul_one _
      _ = A.card/H := by simp [div_eq_mul_inv]
      _ ≤ δ/2 := by rw [div_le_iff₀ hHp]; exact hAH
  have b2 : |(∑ f ∈ A, (x f-y f))/A.card| ≤ δ/2 := by
    rw [abs_div, abs_of_pos hcard, div_le_iff₀ hcard]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ f ∈ A, |x f-y f| ≤ ∑ f ∈ A, δ/2 := Finset.sum_le_sum fun f _ => (hxy f).trans (hδ2 f)
      _ = δ/2*A.card := by simp [mul_comm]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ δ/2+δ/2 := add_le_add b1 b2
    _ = δ := by ring

/-- **Aggregation.** -/
theorem agg (g : PriceTreeReplay.Geometry) (hσ : ∀ d : Fin g.sizes.length, (rS g d : ℝ) ≤ 1)
    {α : Type} [Fintype α] [DecidableEq α]
    (Φ : α → (Fin g.sizes.length → ℝ) → ℝ) (hcont : ∀ a, Continuous (Φ a))
    (hjen : ∀ a (F : ℕ) (w : Fin F → ℝ) (x : Fin F → Fin g.sizes.length → ℝ), (∀ i, 0 ≤ w i) →
      ∑ i, w i = 1 → (∀ i, InBox g (x i)) → ∑ i, w i*Φ a (x i) ≤ Φ a (avgP g w x))
    (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ (F : ℕ) (h : Fin F → ℕ) (sel : Fin F → α) (x y : Fin F → Fin g.sizes.length → ℝ)
      (ψ : α → ℝ), (∀ f, N ≤ h f) → (∀ f f', h f ≤ h f'+1) → (∀ f, InBox g (x f)) →
      (∀ f d, |x f d-y f d| ≤ 1/h f) →
      (∀ a, Φ a (fun d => (∑ f ∈ Finset.univ.filter (fun f => sel f = a), y f d)/
          (Finset.univ.filter (fun f => sel f = a)).card) ≤ ψ a) →
      (∀ a, |ψ a| ≤ |Φ a (fun d => (∑ f ∈ Finset.univ.filter (fun f => sel f = a), y f d)/
          (Finset.univ.filter (fun f => sel f = a)).card)|) →
      ∑ f, (h f : ℝ)*Φ (sel f) (x f) ≤
        (∑ f, (h f : ℝ))*(∑ a, ((Finset.univ.filter (fun f => sel f = a)).card : ℝ)/F*ψ a+2*η) := by
  -- a bound on the rates near the box
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, ∀ a m, (∀ d, |m d| ≤ 2) → |Φ a m| ≤ B := by
    have : ∀ a, ∃ B : ℝ, ∀ m ∈ Metric.closedBall (0 : Fin g.sizes.length → ℝ) 2, ‖Φ a m‖ ≤ B :=
      fun a => (isCompact_closedBall _ _).exists_bound_of_continuousOn (hcont a).continuousOn
    choose Bf hBf using this
    refine ⟨∑ a, |Bf a|, fun a m hm => ?_⟩
    have hm' : m ∈ Metric.closedBall (0 : Fin g.sizes.length → ℝ) 2 := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro d; rw [Real.norm_eq_abs]; exact hm d
    have := hBf a m hm'
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun a => |Bf a|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a)))
  -- a common modulus of continuity
  obtain ⟨δ, hδp, huc⟩ : ∃ δ > 0, ∀ a (x y : Fin g.sizes.length → ℝ), (∀ i, |x i| ≤ 2) →
      (∀ i, |y i| ≤ 2) → (∀ i, |x i-y i| ≤ δ) → |Φ a x-Φ a y| ≤ η := by
    have := fun a => uc_box (Φ a) (hcont a) 2 η hη
    choose δf hδf hδ using this
    by_cases hne : Nonempty α
    · obtain ⟨a0, -, ha0⟩ := Finset.exists_min_image Finset.univ δf Finset.univ_nonempty
      exact ⟨δf a0, hδf a0, fun a x y hx hy hxy =>
        hδ a x y hx hy fun i => (hxy i).trans (ha0 a (Finset.mem_univ _))⟩
    · exact ⟨1, one_pos, fun a => (hne ⟨a⟩).elim⟩
  refine ⟨max (⌈2/δ⌉₊+1) (⌈|B|/η⌉₊+1), ?_⟩
  intro F h sel x y ψ hN hh1 hbox hxy hψ hψB
  have hpos : ∀ f, 0 < h f := fun f => by have := le_of_max_le_left (hN f); omega
  have hhp : ∀ f, (0:ℝ) < h f := fun f => by exact_mod_cast hpos f
  have hN1 : ∀ f, (2:ℝ)/h f ≤ δ := fun f => by
    have a := Nat.le_ceil (2/δ)
    have b : ((⌈2/δ⌉₊ : ℕ) : ℝ)+1 ≤ h f := by exact_mod_cast le_of_max_le_left (hN f)
    rw [div_le_iff₀ (hhp f)]; rw [div_le_iff₀ hδp] at a; nlinarith
  have hN2 : ∀ f, |B| ≤ η*h f := fun f => by
    have a := Nat.le_ceil (|B|/η)
    have b : ((⌈|B|/η⌉₊ : ℕ) : ℝ)+1 ≤ h f := by exact_mod_cast le_of_max_le_right (hN f)
    rw [div_le_iff₀ hη] at a; nlinarith
  have hx1 : ∀ f d, |x f d| ≤ 1 := fun f d =>
    abs_le.2 ⟨by linarith [(hbox f d).1], (hbox f d).2.trans (hσ d)⟩
  have hy2 : ∀ f d, |y f d| ≤ 2 := fun f d => by
    have a := abs_le.1 (hxy f d)
    have b : (1:ℝ)/h f ≤ 1 := by rw [div_le_one (hhp f)]; exact_mod_cast hpos f
    have c := abs_le.1 (hx1 f d)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  set M := ∑ f, (h f : ℝ) with hM
  -- per action
  have hact : ∀ a, ∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ)*Φ a (x f) ≤
      (∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ))*(ψ a+η) := by
    intro a
    set A := Finset.univ.filter (fun f => sel f = a) with hA
    rcases A.eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    set H := ∑ f ∈ A, (h f : ℝ) with hH
    have hHp : 0 < H := Finset.sum_pos (fun f _ => hhp f) hne
    set w : Fin F → ℝ := fun f => if sel f = a then (h f : ℝ)/H else 0 with hw
    have hw0 : ∀ f, 0 ≤ w f := fun f => by
      simp only [hw]; split_ifs
      · exact div_nonneg (hhp f).le hHp.le
      · exact le_rfl
    have hwA : ∀ (φ : Fin F → ℝ), ∑ f, w f*φ f = ∑ f ∈ A, (h f : ℝ)/H*φ f := by
      intro φ
      rw [hA, Finset.sum_filter]
      exact Finset.sum_congr rfl fun f _ => by simp only [hw]; split_ifs <;> simp
    have hw1 : ∑ f, w f = 1 := by
      have := hwA (fun _ => 1)
      simp only [mul_one] at this
      rw [this, ← Finset.sum_div, ← hH, div_self hHp.ne']
    have hj := hjen a F w x hw0 hw1 hbox
    rw [hwA] at hj
    have hclose : ∀ d, |avgP g w x d-(fun d => (∑ f ∈ A, y f d)/A.card) d| ≤ δ := by
      intro d
      have := avg_close A hne h δ hN1 hpos hh1 (fun f => x f d) (fun f => y f d) (fun f => hx1 f d)
        (fun f => hxy f d)
      unfold avgP
      rw [hwA (fun f => x f d)]
      exact this
    have hmean : ∀ d, |(fun d => (∑ f ∈ A, y f d)/A.card) d| ≤ 2 := by
      intro d
      have hc : (0:ℝ) < A.card := by exact_mod_cast hne.card_pos
      show |(∑ f ∈ A, y f d)/A.card| ≤ 2
      rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ f ∈ A, |y f d| ≤ ∑ f ∈ A, (2:ℝ) := Finset.sum_le_sum fun f _ => hy2 f d
        _ = 2*A.card := by simp [mul_comm]
    have havg : ∀ d, |avgP g w x d| ≤ 2 := by
      intro d
      have := hclose d
      have m := hmean d
      unfold avgP
      rw [hwA (fun f => x f d)]
      have : |∑ f ∈ A, (h f : ℝ)/H*x f d| ≤ 1 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ f ∈ A, |(h f : ℝ)/H*x f d| ≤ ∑ f ∈ A, (h f : ℝ)/H := Finset.sum_le_sum fun f _ => by
              rw [abs_mul, abs_of_nonneg (div_nonneg (hhp f).le hHp.le)]
              calc _ ≤ (h f : ℝ)/H*1 := mul_le_mul_of_nonneg_left (hx1 f d)
                    (div_nonneg (hhp f).le hHp.le)
                _ = _ := mul_one _
          _ = 1 := by rw [← Finset.sum_div, ← hH, div_self hHp.ne']
      linarith
    have hu := huc a _ _ havg hmean hclose
    have h1 : Φ a (avgP g w x) ≤ ψ a+η := by
      have := (abs_le.1 hu).2; have := hψ a; linarith
    have : ∑ f ∈ A, (h f : ℝ)*Φ a (x f) = H*∑ f ∈ A, (h f : ℝ)/H*Φ a (x f) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (hj.trans h1) hHp.le
  -- sum over actions
  have hsplit : ∑ f, (h f : ℝ)*Φ (sel f) (x f) =
      ∑ a, ∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ)*Φ a (x f) := by
    rw [← Finset.sum_fiberwise Finset.univ sel]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f hf => ?_
    rw [(Finset.mem_filter.1 hf).2]
  rw [hsplit]
  refine (Finset.sum_le_sum fun a _ => hact a).trans ?_
  rcases Nat.eq_zero_or_pos F with hF | hF
  · subst hF; simp [hM]
  have hFr : (0:ℝ) < F := by exact_mod_cast hF
  -- H_a against M λ_a
  have hdev : ∀ a, |(∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ))-
      M*((Finset.univ.filter (fun f => sel f = a)).card : ℝ)/F| ≤
      (Finset.univ.filter (fun f => sel f = a)).card := by
    intro a
    have e : (∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ))-
        M*((Finset.univ.filter (fun f => sel f = a)).card : ℝ)/F =
        ∑ f ∈ Finset.univ.filter (fun f => sel f = a), ((h f : ℝ)-M/F) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ f, |(h f : ℝ)-M/F| ≤ 1 := by
      intro f
      have e2 : (h f : ℝ)-M/F = (∑ f', ((h f : ℝ)-h f'))/F := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hM]; field_simp
      rw [e2, abs_div, abs_of_pos hFr, div_le_one hFr]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ f', |(h f : ℝ)-h f'| ≤ ∑ _f' : Fin F, (1:ℝ) := Finset.sum_le_sum fun f' _ => by
            have a1 : (h f : ℝ) ≤ h f'+1 := by exact_mod_cast hh1 f f'
            have a2 : (h f' : ℝ) ≤ h f+1 := by exact_mod_cast hh1 f' f
            exact abs_le.2 ⟨by linarith, by linarith⟩
        _ = F := by simp
    calc _ ≤ ∑ f ∈ Finset.univ.filter (fun f => sel f = a), (1:ℝ) :=
          Finset.sum_le_sum fun f _ => this f
      _ = _ := by simp
  have hψb : ∀ a, |ψ a| ≤ |B| := fun a => (hψB a).trans ((hBd a _ fun d => by
    by_cases hne : (Finset.univ.filter (fun f => sel f = a)).Nonempty
    · have hc : (0:ℝ) < (Finset.univ.filter (fun f => sel f = a)).card := by
        exact_mod_cast hne.card_pos
      rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ f ∈ Finset.univ.filter (fun f => sel f = a), (2:ℝ) :=
            Finset.sum_le_sum fun f _ => hy2 f d
        _ = _ := by simp [mul_comm]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp).trans (le_abs_self B))
  have hterm : ∀ a, (∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ))*(ψ a+η) ≤
      M*(((Finset.univ.filter (fun f => sel f = a)).card : ℝ)/F*ψ a)+
      ((Finset.univ.filter (fun f => sel f = a)).card : ℝ)*|B|+
      (∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ))*η := by
    intro a
    have d := hdev a
    have p := hψb a
    set Ha := ∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ)
    set ca : ℝ := ((Finset.univ.filter (fun f => sel f = a)).card : ℝ)
    have hca : 0 ≤ ca := Nat.cast_nonneg _
    have : (Ha-M*ca/F)*ψ a ≤ ca*|B| := by
      calc (Ha-M*ca/F)*ψ a ≤ |(Ha-M*ca/F)*ψ a| := le_abs_self _
        _ = |Ha-M*ca/F| * |ψ a| := abs_mul _ _
        _ ≤ ca*|B| := mul_le_mul d p (abs_nonneg _) hca
    have e : M*(ca/F*ψ a) = M*ca/F*ψ a := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (le_refl η) (show (0:ℝ) ≤ Ha from
      Finset.sum_nonneg fun f _ => (hhp f).le)
    linarith
  refine (Finset.sum_le_sum fun a _ => hterm a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.sum_mul]
  have hfib : ∑ a, (∑ f ∈ Finset.univ.filter (fun f => sel f = a), (h f : ℝ)) = M :=
    Finset.sum_fiberwise Finset.univ sel _
  have hcard : ∑ a, ((Finset.univ.filter (fun f => sel f = a)).card : ℝ) = F := by
    have := Finset.sum_fiberwise Finset.univ sel (fun _ => (1:ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at this
    exact this
  rw [hfib, hcard]
  have hFB : (F : ℝ)*|B| ≤ M*η := by
    rw [hM, Finset.sum_mul]
    calc (F : ℝ)*|B| = ∑ _f : Fin F, |B| := by simp
      _ ≤ _ := Finset.sum_le_sum fun f _ => by rw [mul_comm]; exact hN2 f
  linarith

end
end APSPResearch.Frontier
#print axioms APSPResearch.Frontier.avg_close
#print axioms APSPResearch.Frontier.agg

end

/-! ### merged from `FrontierH2_Mix_Counts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_classCounts` (proved)

A valid class is the product of its unit systems. Per unit, `unit_keys_rate`, `unit_vol_rate`
and `unit_route_rate` bound keys, volume and route at the rates of the clamped unit profile
`r̃_f`. `agg` sums them over units (h-weighted Jensen per action, then uniform continuity to
the mean profile). The base count is at least the product of the unit base shares for an
integer split `Σ k_f = mass - anchor` with `k_f ≈ (1-v)h_f` (`split_exists`, `baseCount_ge`).
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate APSPResearch.Mix
open scoped BigOperators
open Classical
noncomputable section

/-- An integer split of `T ≤ Σ h` proportional to `h`. -/
theorem split_exists {F : ℕ} (h : Fin F → ℕ) (T : ℕ) (hT : T ≤ ∑ f, h f) (hM : 0 < ∑ f, h f) :
    ∃ k : Fin F → ℕ, ∑ f, k f = T ∧ ∀ f, k f ≤ h f ∧
      |(k f : ℝ)-(T : ℝ)*h f/((∑ f, h f : ℕ) : ℝ)| < 1 := by
  set M := ∑ f, h f with hMdef
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  set P : ℕ → ℕ := fun i => ∑ f : Fin F, if f.val < i then h f else 0 with hPdef
  set K : ℕ → ℕ := fun i => ⌊(T : ℝ)*P i/M⌋₊ with hKdef
  have hPmono : Monotone P := fun i j hij => Finset.sum_le_sum fun f _ => by
    split_ifs <;> omega
  have hKmono : Monotone K := fun i j hij => by
    simp only [hKdef]
    refine Nat.floor_mono (div_le_div_of_nonneg_right ?_ hMr.le)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hPmono hij) (Nat.cast_nonneg _)
  have hPsucc : ∀ f : Fin F, P (f.val+1) = P f.val+h f := by
    intro f
    simp only [hPdef]
    have : ∀ f' : Fin F, (if f'.val < f.val+1 then h f' else 0) =
        (if f'.val < f.val then h f' else 0)+(if f' = f then h f' else 0) := by
      intro f'
      by_cases h1 : f' = f
      · subst h1; simp
      · have : f'.val ≠ f.val := fun e => h1 (Fin.ext e)
        rw [if_neg h1]
        split_ifs <;> omega
    rw [Finset.sum_congr rfl fun f' _ => this f', Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hPF : P F = M := Finset.sum_congr rfl fun f _ => by rw [if_pos f.isLt]
  have hP0 : P 0 = 0 := by simp [hPdef]
  have hKF : K F = T := by
    simp only [hKdef]; rw [hPF, mul_div_assoc, div_self hMr.ne', mul_one, Nat.floor_natCast]
  have hK0 : K 0 = 0 := by simp [hKdef, hP0]
  have hKle : ∀ i, (K i : ℝ) ≤ (T : ℝ)*P i/M := fun i => Nat.floor_le (by positivity)
  have hKgt : ∀ i, (T : ℝ)*P i/M-1 < K i := fun i => by
    have := Nat.lt_floor_add_one ((T : ℝ)*P i/M); linarith
  refine ⟨fun f => K (f.val+1)-K f.val, ?_, fun f => ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => K (i+1)-K i) F, Finset.sum_range_tsub hKmono, hKF, hK0]
    rfl
  · have hc : ((K (f.val+1)-K f.val : ℕ) : ℝ) = (K (f.val+1) : ℝ)-K f.val :=
      Nat.cast_sub (hKmono (Nat.le_succ _))
    have hx : (T : ℝ)*P (f.val+1)/M-(T : ℝ)*P f.val/M = (T : ℝ)*h f/M := by
      rw [hPsucc]; push_cast; ring
    have a1 := hKle (f.val+1)
    have a2 := hKgt f.val
    have a3 := hKle f.val
    have a4 := hKgt (f.val+1)
    have hd : |(((K (f.val+1)-K f.val : ℕ)) : ℝ)-(T : ℝ)*h f/M| < 1 := by
      rw [hc, abs_lt]; constructor <;> linarith
    refine ⟨?_, hd⟩
    have hTh : (T : ℝ)*h f/M ≤ h f := by
      rw [div_le_iff₀ hMr, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hT) (Nat.cast_nonneg _)
    have : ((K (f.val+1)-K f.val : ℕ) : ℝ) < h f+1 := by linarith [(abs_lt.1 hd).2]
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)

/-- The base words are at least the product of the unit base shares. -/
theorem baseCount_ge {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ) (k : Fin F → ℕ)
    (hk : ∑ f, k f = fam.mass-anchor) (hkn : ∀ f, k f ≤ (fam.U f).n) :
    (∏ f, ((fam.U f).n.choose (k f) : ℝ)*4^((fam.U f).n-k f)) ≤ fam.baseCount anchor := by
  have h1 : ∀ f, (fam.U f).n.choose (k f)*4^((fam.U f).n-k f) ≤
      Fintype.card {w : Word (fam.U f).n // (privSet w).card = k f} := fun f => by
    rw [Fintype.card_subtype]
    convert words_card_ge _ _ (hkn f)
  have h2 : Fintype.card (∀ f, {w : Word (fam.U f).n // (privSet w).card = k f}) ≤
      fam.baseCount anchor := by
    unfold UnitFam.baseCount
    refine Fintype.card_le_of_injective (fun b => ⟨fun f => (b f).1, ?_⟩) ?_
    · simp only [(b _).2]; exact hk
    · intro b b' he
      funext f
      exact Subtype.ext (congrFun (congrArg Subtype.val he) f)
  rw [Fintype.card_pi] at h2
  have : (∏ f, ((fam.U f).n.choose (k f) : ℝ)*4^((fam.U f).n-k f)) ≤
      ((∏ f, Fintype.card {w : Word (fam.U f).n // (privSet w).card = k f} : ℕ) : ℝ) := by
    push_cast
    exact Finset.prod_le_prod (fun f _ => by positivity) fun f _ => by exact_mod_cast h1 f
  exact this.trans (by exact_mod_cast h2)

theorem prod_two_rpow_le {F : ℕ} (a : Fin F → ℝ) (b : Fin F → ℝ) (hb : ∀ f, 0 ≤ b f)
    (h : ∀ f, b f ≤ (2:ℝ)^(a f)) : ∏ f, b f ≤ (2:ℝ)^(∑ f, a f) := by
  rw [Real.rpow_sum_of_pos two_pos]
  exact Finset.prod_le_prod (fun f _ => hb f) fun f _ => h f

theorem abs_max_zero_le (t : ℝ) : |max 0 t| ≤ |t| := by
  rcases le_total t 0 with h | h
  · rw [max_eq_left h, abs_zero]; exact abs_nonneg _
  · rw [max_eq_right h]

theorem h2Mix_classCounts_done : type_of% @h2Mix_classCounts := by
  intro C ε hε F hF
  have hσ : ∀ d : Fin C.g.sizes.length, ((rS C.g d : ℚ) : ℝ) ≤ 1 := by
    intro d
    have := sum_rS C.g C.hs
    rw [← this]
    exact Finset.single_le_sum (f := fun i : Fin C.g.sizes.length => ((rS C.g i : ℚ) : ℝ))
      (fun i _ => by rw [rS_eq]; exact_mod_cast C.nonneg i) (Finset.mem_univ _)
  set η := ε/3 with hη
  have hηp : 0 < η := by positivity
  have hva := C.hvalid
  have hsh := C.hshape
  obtain ⟨Nk, hNk⟩ := unit_keys_rate C.g C.hs C.nonneg C.hc η hηp ((C.g.c : ℝ)+2) (by have := (Rat.cast_nonneg (K := ℝ)).2 (zero_le_one.trans C.hc); linarith)
  obtain ⟨Nr, hNr⟩ := unit_route_rate C.g C.hs C.nonneg C.hc η hηp ((C.g.c : ℝ)+2) (by have := (Rat.cast_nonneg (K := ℝ)).2 (zero_le_one.trans C.hc); linarith)
  obtain ⟨Nv, hNv⟩ := unit_vol_rate C.g C.hs C.nonneg C.hc η hηp ((C.g.c : ℝ)+2) (by have := (Rat.cast_nonneg (K := ℝ)).2 (zero_le_one.trans C.hc); linarith)
  obtain ⟨NZ, hNZ⟩ := agg C.g hσ (fun a : PriceTreeReplay.MenuAction C.g C.tree => rateZ C.g a.action)
    (fun a => rateZ_cont C.g a.action)
    (fun a F w x hw hw1 hbox => rateZ_jensen (hw := hw) (hw1 := hw1) (hlen := (hva a).2)
      (hu := (hsh a).2.2.2) (hc := C.hc) (hbox := hbox)) η hηp
  obtain ⟨NT, hNT⟩ := agg C.g hσ (fun a : PriceTreeReplay.MenuAction C.g C.tree => rateT C.g a.action)
    (fun a => rateT_cont C.g a.action)
    (fun a F w x hw hw1 hbox => rateT_jensen (hw := hw) (hw1 := hw1) (hlen := (hva a).2)
      (hu := (hsh a).2.2.2) (hc := C.hc) (hs := C.hs) (hbox := hbox)) η hηp
  obtain ⟨NR, hNR⟩ := agg C.g hσ (fun a : PriceTreeReplay.MenuAction C.g C.tree => rateR C.g a.action)
    (fun a => rateR_cont C.g a.action)
    (fun a F w x hw hw1 hbox => rateR_jensen (hw := hw) (hw1 := hw1) (hlen := (hva a).2)
      (hu := (hsh a).2.2.2) (hbox := hbox)) η hηp
  refine ⟨max (max (max Nk Nr) (max Nv NZ)) (max (max NT NR) 1), ?_⟩
  intro fam anchor hN hUM sel smp hsmp c hvc
  obtain ⟨hLm, hszm, hanc, hnm, hhm⟩ := hUM
  have hc0 : (0:ℝ) ≤ (C.g.c : ℝ) := (Rat.cast_nonneg (K := ℝ)).2 (zero_le_one.trans C.hc)
  have hNf : ∀ f, Nk ≤ (fam.U f).h ∧ Nr ≤ (fam.U f).h ∧ Nv ≤ (fam.U f).h ∧ NZ ≤ (fam.U f).h ∧
      NT ≤ (fam.U f).h ∧ NR ≤ (fam.U f).h ∧ 1 ≤ (fam.U f).h := fun f => by
    have := hN f; omega
  have hLf : ∀ f, (fam.U f).L+1 = C.g.sizes.length := fun f => by rw [fam.hL f]; exact hLm
  have hszf : ∀ f, ∀ t ≤ (fam.U f).L,
      (fam.U f).sizes t = ⌊(((C.g.sizes.take t).sum : ℚ) : ℝ)*(fam.U f).h⌋₊ :=
    fun f t ht => hszm f t (by rw [← fam.hL f]; exact ht)
  have hpos : ∀ f, 0 < (fam.U f).h := fun f => (hNf f).2.2.2.2.2.2
  have hhp : ∀ f, (0:ℝ) < (fam.U f).h := fun f => by exact_mod_cast hpos f
  -- the profiles
  set x : Fin F → Fin C.g.sizes.length → ℝ := fun f => rtP C.g (fam.U f) (hLf f) (fam.clsρ c f)
    with hxdef
  set y : Fin F → Fin C.g.sizes.length → ℝ :=
    fun f d => (((c f (Fin.cast hLm.symm d) : ℕ)) : ℝ)/(fam.U f).h with hydef
  have hbox : ∀ f, InBox C.g (x f) := fun f => rtP_box C.g (fam.U f) (hLf f) _ C.nonneg
  have hxy : ∀ f d, |x f d-y f d| ≤ 1/(fam.U f).h := by
    intro f d
    have := dev_r C.g (fam.U f) (hLf f) (hszf f) C.hs C.nonneg (fam.clsρ c f) (hvc.2 f) (hpos f)
      (Fin.cast (hLf f).symm d)
    rw [abs_sub_comm]; exact this
  set mean : PriceTreeReplay.MenuAction C.g C.tree → Fin C.g.sizes.length → ℝ := fun a d =>
    (∑ f ∈ Finset.univ.filter (fun f => sel c f = a), y f d)/
      (Finset.univ.filter (fun f => sel c f = a)).card with hmean
  have hmp : ∀ a, actionRates C.g a.action (meanProf fam (sel c) c a) =
      ⟨rateT C.g a.action (mean a), rateR C.g a.action (mean a), rateZ C.g a.action (mean a),
        mixOmega a.action.a a.action.k+C.g.xi⟩ := by
    intro a
    unfold meanProf
    rw [List.ofFn_congr hLm]
    exact actionRates_ofFn C.g a.action _ (hva a).2
  have hRZ : (classRate C fam (sel c) c).Z =
      ∑ a, partWeight (sel c) a*max 0 (rateZ C.g a.action (mean a)) := by
    simp only [classRate, mixZBar, hmp]
  have hRT : (classRate C fam (sel c) c).table =
      ∑ a, partWeight (sel c) a*rateT C.g a.action (mean a) := by
    simp only [classRate, hmp]
  have hRR : (classRate C fam (sel c) c).route =
      ∑ a, partWeight (sel c) a*rateR C.g a.action (mean a) := by
    simp only [classRate, hmp]
  have hpw : ∀ a, partWeight (sel c) a =
      ((Finset.univ.filter (fun f => sel c f = a)).card : ℝ)/F := fun a => rfl
  simp only [hpw] at hRZ hRT hRR
  have aZ := hNZ F (fun f => (fam.U f).h) (sel c) x y (fun a => max 0 (rateZ C.g a.action (mean a)))
    (fun f => (hNf f).2.2.2.1) hhm hbox hxy (fun a => le_max_right _ _)
    (fun a => abs_max_zero_le _)
  have aT := hNT F (fun f => (fam.U f).h) (sel c) x y (fun a => rateT C.g a.action (mean a))
    (fun f => (hNf f).2.2.2.2.1) hhm hbox hxy (fun a => le_rfl) (fun a => le_rfl)
  have aR := hNR F (fun f => (fam.U f).h) (sel c) x y (fun a => rateR C.g a.action (mean a))
    (fun f => (hNf f).2.2.2.2.2.1) hhm hbox hxy (fun a => le_rfl) (fun a => le_rfl)
  set M : ℝ := ∑ f, ((fam.U f).h : ℝ) with hM
  have hMm : (fam.mass : ℝ) = M := by unfold UnitFam.mass; push_cast; rfl
  have hDm : ∀ t : ℝ, ((2:ℝ)^fam.mass)^t = (2:ℝ)^(M*t) := by
    intro t; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hMm]
  have hexp : ∀ (r : Fin F → ℝ) (A : ℝ), (∑ f, ((fam.U f).h : ℝ)*r f) ≤ M*(A+2*η) →
      (∑ f, ((fam.U f).h : ℝ)*(r f+η)) ≤ M*(A+ε) := by
    intro r A h
    have e : (∑ f, ((fam.U f).h : ℝ)*(r f+η)) = (∑ f, ((fam.U f).h : ℝ)*r f)+M*η := by
      rw [hM, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [e]
    have : M*ε = M*(3*η) := by rw [hη]; ring
    nlinarith
  have hS : fam.classSys anchor (selPolicy C sel) smp c =
      MixSys.pi (Qi := fun f => Word (fam.U f).n) (Bi := fun f => Word (fam.U f).n)
        (fun f => (fam.uact (selPolicy C sel) c f).unitSys (fam.clsρ c f) (smp c f)) := by
    unfold UnitFam.classSys; exact if_pos hvc
  unfold ClassCounts
  dsimp only
  rw [hS, hRZ, hRT, hRR, hDm, hDm, hDm]
  have hkeys : ∀ gp, ((MixSys.pi (Qi := fun f => Word (fam.U f).n) (Bi := fun f => Word (fam.U f).n)
      (fun f => (fam.uact (selPolicy C sel) c f).unitSys (fam.clsρ c f) (smp c f))).keys gp : ℝ) =
      ∏ f, (((fam.uact (selPolicy C sel) c f).unitSys (fam.clsρ c f) (smp c f)).keys (gp f) : ℝ) := by
    intro gp
    unfold MixSys.keys; rw [← Nat.cast_prod]; congr 1
    exact @Fintype.card_pi _ (fun f => ((fam.uact (selPolicy C sel) c f).unitSys (fam.clsρ c f)
      (smp c f)).K (gp f)) _ _ (fun f => MixSys.fK _ (gp f))
  refine ⟨fun gp => ?_, ?_, fun q => ?_⟩
  · -- keys
    rw [hkeys]
    refine (prod_two_rpow_le (fun f => ((fam.U f).h : ℝ)*(rateZ C.g (sel c f).action (x f)+η)) _
      (fun _ => by positivity) fun f => hNk (fam.U f) (hLf f) (hszf f) (umfix_unit_dev fam (C.g.c : ℝ) hc0 hnm hhm f) (sel c f).action
        (hva _).2 (hva _).1 (hsh _).2.2.2 (fam.clsρ c f) (hvc.2 f) (hNf f).1 (smp c f)
        (hsmp c hvc f).2.1 (gp f)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (hexp _ _ aZ)
  · -- volume
    have hanc_le : anchor ≤ fam.mass := by
      rw [← hvc.1]; unfold UnitFam.mass
      refine Finset.sum_le_sum fun f _ => ?_
      have := UnitSpec.sum_shellSize (fam.U f) 0 (Nat.zero_le _)
      simp only [Nat.zero_le, if_true, (fam.U f).hzero, Nat.sub_zero] at this
      rw [← this]; exact Finset.sum_le_sum fun d _ => hvc.2 f d
    have hMpos : 0 < ∑ f, (fam.U f).h :=
      Finset.sum_pos (fun f _ => hpos f) ⟨⟨0, hF⟩, Finset.mem_univ _⟩
    obtain ⟨k, hksum, hk⟩ := split_exists (fun f => (fam.U f).h) (fam.mass-anchor)
      (Nat.sub_le _ _) hMpos
    have hkn : ∀ f, k f ≤ (fam.U f).n := fun f => (hk f).1.trans (fam.U f).hh
    have hMr : (0:ℝ) < M := by rw [← hMm]; exact_mod_cast hMpos
    have hkdev : ∀ f, |(k f : ℝ)-(1-(C.g.v : ℝ))*(fam.U f).h| ≤ 8 := by
      intro f
      have h1 := (hk f).2
      have hcast : ((∑ f, (fam.U f).h : ℕ) : ℝ) = M := by rw [← hMm]; rfl
      have hT : ((fam.mass-anchor : ℕ) : ℝ) = M-anchor := by rw [Nat.cast_sub hanc_le, hMm]
      rw [hcast, hT] at h1
      have hhM : ((fam.U f).h : ℝ) ≤ M := Finset.single_le_sum (f := fun f => ((fam.U f).h : ℝ))
        (fun _ _ => by positivity) (Finset.mem_univ f)
      have hanc' := hanc
      rw [hMm] at hanc'
      have e : (M-anchor)*(fam.U f).h/M-(1-(C.g.v : ℝ))*(fam.U f).h =
          (fam.U f).h/M*((C.g.v : ℝ)*M-anchor) := by field_simp; ring
      have h2 : |((fam.U f).h : ℝ)/M*((C.g.v : ℝ)*M-anchor)| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have : ((fam.U f).h : ℝ)/M ≤ 1 := (div_le_one hMr).2 hhM
        have h3 : |(C.g.v : ℝ)*M-anchor| ≤ 2 := by rw [abs_sub_comm]; exact hanc'
        calc ((fam.U f).h : ℝ)/M*|(C.g.v : ℝ)*M-anchor| ≤ 1*2 :=
              mul_le_mul this h3 (abs_nonneg _) zero_le_one
          _ = 2 := one_mul _
      have := abs_sub_le (k f : ℝ) ((M-anchor)*(fam.U f).h/M) ((1-(C.g.v : ℝ))*(fam.U f).h)
      rw [e] at this; linarith
    have hsum : (∑ gp, ((MixSys.pi (Qi := fun f => Word (fam.U f).n) (Bi := fun f => Word (fam.U f).n)
        (fun f => (fam.uact (selPolicy C sel) c f).unitSys (fam.clsρ c f) (smp c f))).keys gp : ℝ)) =
        ∏ f, ∑ gg, (((fam.uact (selPolicy C sel) c f).unitSys (fam.clsρ c f) (smp c f)).keys gg : ℝ) := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun gp _ => hkeys gp
    rw [hsum]
    calc _ ≤ ∏ f, ((((fam.U f).n.choose (k f) : ℝ)*4^((fam.U f).n-k f))*
          (2:ℝ)^(((fam.U f).h : ℝ)*(rateT C.g (sel c f).action (x f)+η))) :=
          Finset.prod_le_prod (fun f _ => Finset.sum_nonneg fun _ _ => by positivity) fun f _ =>
            hNv (fam.U f) (hLf f) (hszf f) (umfix_unit_dev fam (C.g.c : ℝ) hc0 hnm hhm f) (sel c f).action (hva _).2 (hva _).1
              (hsh _).2.2.2 (fam.clsρ c f) (hvc.2 f) (hNf f).2.2.1 (smp c f) (hsmp c hvc f) (k f)
              (hkn f) (hkdev f)
      _ = (∏ f, (((fam.U f).n.choose (k f) : ℝ)*4^((fam.U f).n-k f)))*
          (2:ℝ)^(∑ f, ((fam.U f).h : ℝ)*(rateT C.g (sel c f).action (x f)+η)) := by
          rw [Finset.prod_mul_distrib, Real.rpow_sum_of_pos two_pos]
      _ ≤ _ := by
          refine mul_le_mul (baseCount_ge fam anchor k hksum hkn)
            (Real.rpow_le_rpow_of_exponent_le one_le_two (hexp _ _ aT)) (by positivity)
            (by positivity)
  · -- route
    have hr : ((MixSys.pi (Qi := fun f => Word (fam.U f).n) (Bi := fun f => Word (fam.U f).n)
        (fun f => (fam.uact (selPolicy C sel) c f).unitSys (fam.clsρ c f) (smp c f))).route q).card =
        ∏ f, (((fam.uact (selPolicy C sel) c f).unitSys (fam.clsρ c f) (smp c f)).route (q f)).card :=
      Fintype.card_piFinset _
    rw [hr]; push_cast
    refine (prod_two_rpow_le (fun f => ((fam.U f).h : ℝ)*(rateR C.g (sel c f).action (x f)+η)) _
      (fun _ => by positivity) fun f => hNr (fam.U f) (hLf f) (hszf f) (umfix_unit_dev fam (C.g.c : ℝ) hc0 hnm hhm f) (sel c f).action
        (hva _).2 (hva _).1 (hsh _).2.2.2 (fam.clsρ c f) (hvc.2 f) (hNf f).2.1 (smp c f)
        (hsmp c hvc f) (q f)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (hexp _ _ aR)

end
end APSPResearch.Frontier

#print axioms APSPResearch.Frontier.split_exists
#print axioms APSPResearch.Frontier.baseCount_ge
#print axioms APSPResearch.Frontier.h2Mix_classCounts_done

end

/-! ### merged from `FrontierH2_MixShape_Proofs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Proofs of the `FrontierH2_MixShape` stubs: the curve and its convexity

* `mixOmega_eq_matrixCurve_done`: the certificate's `omega` is the sorted curve value
  (`matrixCurve_eq_sorted`).
* `matrixCurve_convexOn_done`: on `0 < a ≤ 1 ≤ k` the curve `Ω(a,1,k)` is a supremum of
  linear functions `k cos²A + cos²B + a cos²C` over admissible angle triples
  (`rectangular_angle_curve_bound`). The supremum is attained at every point of the domain
  (`shape_support`). In the middle branch the attaining angles are the half-angles of the
  triangle with sides `(a, ak, k)`, which is Wolstenholme's equality case.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate Real

noncomputable section

theorem mixOmega_eq_matrixCurve_done : type_of% @APSPResearch.Mix.mixOmega_eq_matrixCurve := by
  intro a k _ _
  rw [matrixCurve_eq_sorted]
  unfold mixOmega rectangularCurve
  push_cast
  rfl

/-- On the shape domain the curve is the middle-branch formula with `a` smallest. -/
theorem shapeCurve_eq (a k : ℝ) (h : (a,k) ∈ ShapeDom) :
    matrixCurve a 1 k = rectangularCurve k 1 a := by
  obtain ⟨_, ha1, hk⟩ := h
  unfold matrixCurve
  split_ifs with h₁ h₂
  · obtain rfl : a = 1 := le_antisymm ha1 h₁.1
    rfl
  · rfl
  · exact absurd (ha1.trans hk) h₂

/-- Every point of the shape domain has an admissible angle triple attaining the curve. -/
theorem shape_support (a k : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hk : 1 ≤ k) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A ≤ π/2 ∧ B ≤ π/2 ∧ C ≤ π/2 ∧
      π/2 ≤ A+B+C ∧ k*cos A^2 + 1*cos B^2 + a*cos C^2 = rectangularCurve k 1 a := by
  have hk0 : 0 < k := by linarith
  rcases le_or_gt (a + a*k - k) 0 with hγ | hγ
  · refine ⟨0, 0, π/2, le_rfl, le_rfl, by positivity, by positivity, by positivity, le_rfl,
      by linarith, ?_⟩
    unfold rectangularCurve
    rw [max_eq_left (by linarith)]
    simp
  have hα : 0 < a*k + k - a := by nlinarith
  have hβ : 0 < a - a*k + k := by nlinarith
  have hs : 0 < a + a*k + k := by positivity
  set Sa := √a with hSa
  set Sk := √k with hSk
  set S := √(a + a*k + k) with hS
  set Sα := √(a*k + k - a) with hSα
  set Sβ := √(a - a*k + k) with hSβ
  set Sγ := √(a + a*k - k) with hSγ
  have hSa2 : Sa^2 = a := sq_sqrt ha.le
  have hSk2 : Sk^2 = k := sq_sqrt hk0.le
  have hS2 : S^2 = a + a*k + k := sq_sqrt hs.le
  have hSα2 : Sα^2 = a*k + k - a := sq_sqrt hα.le
  have hSβ2 : Sβ^2 = a - a*k + k := sq_sqrt hβ.le
  have hSγ2 : Sγ^2 = a + a*k - k := sq_sqrt hγ.le
  have hSa0 : 0 < Sa := sqrt_pos.2 ha
  have hSk0 : 0 < Sk := sqrt_pos.2 hk0
  have hS0 : 0 < S := sqrt_pos.2 hs
  have hSα0 : 0 < Sα := sqrt_pos.2 hα
  have hSβ0 : 0 < Sβ := sqrt_pos.2 hβ
  have hSγ0 : 0 < Sγ := sqrt_pos.2 hγ
  set cA := S*Sα/(2*k*Sa) with hcA
  set sA := Sβ*Sγ/(2*k*Sa) with hsA
  set cB := S*Sβ/(2*Sa*Sk) with hcB
  set sB := Sα*Sγ/(2*Sa*Sk) with hsB
  have hcA0 : 0 ≤ cA := by positivity
  have hsA0 : 0 ≤ sA := by positivity
  have hcB0 : 0 ≤ cB := by positivity
  have hsB0 : 0 ≤ sB := by positivity
  have hcA2 : cA^2 = (a + a*k + k)*(a*k + k - a)/(4*k^2*a) := by
    rw [show cA^2 = S^2*Sα^2/(4*k^2*Sa^2) by ring, hS2, hSα2, hSa2]
  have hsA2 : sA^2 = (a - a*k + k)*(a + a*k - k)/(4*k^2*a) := by
    rw [show sA^2 = Sβ^2*Sγ^2/(4*k^2*Sa^2) by ring, hSβ2, hSγ2, hSa2]
  have hcB2 : cB^2 = (a + a*k + k)*(a - a*k + k)/(4*a*k) := by
    rw [show cB^2 = S^2*Sβ^2/(4*Sa^2*Sk^2) by ring, hS2, hSβ2, hSa2, hSk2]
  have hsB2 : sB^2 = (a*k + k - a)*(a + a*k - k)/(4*a*k) := by
    rw [show sB^2 = Sα^2*Sγ^2/(4*Sa^2*Sk^2) by ring, hSα2, hSγ2, hSa2, hSk2]
  have hA1 : cA^2 + sA^2 = 1 := by
    rw [hcA2, hsA2]; field_simp; ring
  have hB1 : cB^2 + sB^2 = 1 := by
    rw [hcB2, hsB2]; field_simp; ring
  have hcA1 : cA ≤ 1 :=
    (pow_le_one_iff_of_nonneg hcA0 two_ne_zero).1 (by linarith [sq_nonneg sA])
  have hcB1 : cB ≤ 1 :=
    (pow_le_one_iff_of_nonneg hcB0 two_ne_zero).1 (by linarith [sq_nonneg sB])
  set A := arccos cA with hA
  set B := arccos cB with hB
  have hcosA : cos A = cA := cos_arccos (by linarith) hcA1
  have hcosB : cos B = cB := cos_arccos (by linarith) hcB1
  have hsinA : sin A = sA := by
    rw [hA, sin_arccos, ← hA1, add_sub_cancel_left, sqrt_sq hsA0]
  have hsinB : sin B = sB := by
    rw [hB, sin_arccos, ← hB1, add_sub_cancel_left, sqrt_sq hsB0]
  have hA0 : 0 ≤ A := arccos_nonneg _
  have hB0 : 0 ≤ B := arccos_nonneg _
  have hAπ : A ≤ π/2 := arccos_le_pi_div_two.2 hcA0
  have hBπ : B ≤ π/2 := arccos_le_pi_div_two.2 hcB0
  have hcosAB : 0 ≤ cos (A+B) := by
    rw [cos_add, hcosA, hcosB, hsinA, hsinB,
      show cA*cB - sA*sB = (S^2-Sγ^2)*Sα*Sβ/(4*k*Sa^2*Sk) by ring, hS2, hSγ2]
    have : 0 ≤ a + a*k + k - (a + a*k - k) := by linarith
    positivity
  have hAB : A+B ≤ π/2 := by
    by_contra h
    have := cos_neg_of_pi_div_two_lt_of_lt (not_le.1 h) (by linarith [pi_pos])
    linarith
  have hcosC : cos (π/2 - (A+B)) = S*Sγ/(2*a*Sk) := by
    rw [cos_pi_div_two_sub, sin_add, hcosA, hcosB, hsinA, hsinB]
    calc sA*cB + cA*sB = (Sβ^2 + Sα^2)*S*Sγ/(4*k*Sa^2*Sk) := by ring
      _ = (2*k)*S*Sγ/(4*k*a*Sk) := by rw [hSβ2, hSα2, hSa2]; ring_nf
      _ = S*Sγ/(2*a*Sk) := by field_simp; ring
  refine ⟨A, B, π/2 - (A+B), hA0, hB0, by linarith, hAπ, hBπ, by linarith, by linarith, ?_⟩
  rw [hcosA, hcosB, hcosC, hcA2, hcB2,
    show (S*Sγ/(2*a*Sk))^2 = S^2*Sγ^2/(4*a^2*Sk^2) by ring, hS2, hSγ2, hSk2]
  unfold rectangularCurve
  rw [max_eq_right (by linarith)]
  field_simp
  ring

theorem shapeDom_convex : Convex ℝ ShapeDom := by
  intro x hx y hy θ₁ θ₂ hθ₁ hθ₂ hθ
  obtain ⟨hx0, hx1, hx2⟩ := hx
  obtain ⟨hy0, hy1, hy2⟩ := hy
  simp only [ShapeDom, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hθ₁ with h | h
    · subst h; simp at hθ; subst hθ; simpa using hy0
    · nlinarith
  · nlinarith
  · nlinarith

theorem matrixCurve_convexOn_done : type_of% @APSPResearch.Mix.matrixCurve_convexOn := by
  refine ⟨shapeDom_convex, ?_⟩
  intro x hx y hy θ₁ θ₂ hθ₁ hθ₂ hθ
  have hm := shapeDom_convex hx hy hθ₁ hθ₂ hθ
  obtain ⟨A, B, C, hA0, hB0, hC0, hAπ, hBπ, hCπ, hsum, heq⟩ :=
    shape_support _ _ hm.1 hm.2.1 hm.2.2
  have bound (p : ℝ × ℝ) (hp : p ∈ ShapeDom) :
      p.2*cos A^2 + 1*cos B^2 + p.1*cos C^2 ≤ matrixCurve p.1 1 p.2 := by
    rw [shapeCurve_eq _ _ hp]
    exact rectangular_angle_curve_bound _ _ _ A B C (by linarith [hp.2.2]) one_pos hp.1
      hA0 hB0 hC0 hAπ hBπ hCπ hsum
  have hbx := mul_le_mul_of_nonneg_left (bound x hx) hθ₁
  have hby := mul_le_mul_of_nonneg_left (bound y hy) hθ₂
  have hcB : cos B^2 = θ₁*cos B^2 + θ₂*cos B^2 := by rw [← add_mul, hθ, one_mul]
  simp only [smul_eq_mul]
  rw [shapeCurve_eq (θ₁ • x + θ₂ • y).1 (θ₁ • x + θ₂ • y).2 hm, ← heq]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  nlinarith

theorem mixShape_curve_le_done : type_of% @APSPResearch.Mix.mixShape_curve_le := by
  intro ι s lam z a k W ξ hlam hz hzbar hdom hW
  set w : ι → ℝ := fun i => lam i * z i / mixZBar s lam z with hw
  have hw0 : ∀ i ∈ s, 0 ≤ w i := fun i hi =>
    div_nonneg (mul_nonneg (hlam i hi) (hz i hi)) hzbar.le
  have hw1 : ∑ i ∈ s, w i = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hzbar.ne'
  have havg (f : ι → ℝ) : mixAvg s lam z f = ∑ i ∈ s, w i * f i := by
    unfold mixAvg
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [w]; ring
  have hpt : (mixAvg s lam z a, mixAvg s lam z k) = ∑ i ∈ s, w i • (a i, k i) := by
    rw [havg, havg]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hmem : (mixAvg s lam z a, mixAvg s lam z k) ∈ ShapeDom :=
    hpt ▸ shapeDom_convex.sum_mem hw0 hw1 hdom
  refine ⟨hmem, ?_⟩
  have hJ := matrixCurve_convexOn_done.map_sum_le hw0 hw1 hdom
  rw [← hpt] at hJ
  simp only [smul_eq_mul] at hJ
  rw [havg W]
  calc _ ≤ ∑ i ∈ s, w i * matrixCurve (a i) 1 (k i) + ξ := by linarith
    _ = ∑ i ∈ s, w i * (matrixCurve (a i) 1 (k i) + ξ) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ i ∈ s, w i * W i :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hW i hi) (hw0 i hi)

theorem mixShape_mesh_done : type_of% @APSPResearch.Mix.mixShape_mesh := by
  intro a₀ k₁ η ha₀ hη
  refine ⟨(List.range (⌈(1-a₀)/η⌉₊ + 1)).flatMap (fun i : ℕ =>
    (List.range (⌈(k₁-1)/η⌉₊ + 1)).map (fun j : ℕ => (min 1 (a₀ + (i : ℚ)*η), 1 + (j : ℚ)*η))), ?_, ?_⟩
  · intro p hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨i, -, j, -, rfl⟩ := hp
    exact ⟨lt_min one_pos (by positivity), min_le_left _ _,
      le_add_of_nonneg_right (by positivity)⟩
  · intro a k ha0 ha1 hk1 hk
    have hηr : (0:ℝ) < η := by exact_mod_cast hη
    have hx0 : 0 ≤ (a - a₀)/η := div_nonneg (by linarith) hηr.le
    have hy0 : 0 ≤ (k - 1)/η := div_nonneg (by linarith) hηr.le
    have hxc := Nat.le_ceil ((a - a₀)/η)
    have hyc := Nat.le_ceil ((k - 1)/η)
    have hxc' := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hx0) hηr
    have hyc' := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hy0) hηr
    rw [div_le_iff₀ hηr] at hxc hyc
    rw [add_mul, div_mul_cancel₀ _ hηr.ne', one_mul] at hxc' hyc'
    refine ⟨(min 1 (a₀ + (⌈(a - a₀)/η⌉₊ : ℚ)*η), 1 + (⌈(k - 1)/η⌉₊ : ℚ)*η), ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨⌈(a - a₀)/η⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.2 ?_), ⌈(k - 1)/η⌉₊,
        Nat.lt_succ_of_le (Nat.ceil_le.2 ?_), rfl⟩
      · have h1 : (a - a₀)/η ≤ (((1-a₀)/η : ℚ) : ℝ) := by
          push_cast
          exact div_le_div_of_nonneg_right (by linarith) hηr.le
        have h2 : (((1-a₀)/η : ℚ) : ℝ) ≤ ((⌈(1-a₀)/η⌉₊ : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_ceil ((1-a₀)/η)
        exact h1.trans h2
      · have h1 : (k - 1)/η ≤ (((k₁-1)/η : ℚ) : ℝ) := by
          push_cast
          exact div_le_div_of_nonneg_right (by linarith) hηr.le
        have h2 : (((k₁-1)/η : ℚ) : ℝ) ≤ ((⌈(k₁-1)/η⌉₊ : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_ceil ((k₁-1)/η)
        exact h1.trans h2
    · push_cast
      refine ⟨le_min ha1 (by linarith), (min_le_right _ _).trans (by linarith), by linarith,
        by linarith⟩

end
end APSPResearch.Mix

#print axioms APSPResearch.Mix.mixOmega_eq_matrixCurve_done
#print axioms APSPResearch.Mix.matrixCurve_convexOn_done
#print axioms APSPResearch.Mix.mixShape_curve_le_done
#print axioms APSPResearch.Mix.mixShape_mesh_done

end

/-! ### merged from `FrontierH2_Mix_Policy` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Proof of `h2Mix_policy`

The nearby-assignment lemma `PriceTreeReplay.checkDecoded_nearby_assignment` is applied with
dimension `ℓ+1` (`ℓ = C.g.sizes.length`). Coordinate `0` is the unit coordinate, and
coordinate `j+1` holds the per-unit shell fraction `c f j / h_f`. The domain is the box
`[-1,1]^{ℓ+1}`, and the ideal profile is the `cappedProfiles_repair` of the mean. The mean is
within `(3ℓ+2)/h` of the ideal (`mixPolicy_mass_est` and the floor bounds of
`UnitMatches`). The policy of a class is the assignment it returns, decoded to menu actions.
`F` is the `F` of the lemma.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped BigOperators

noncomputable section

/-- Averaging estimate: near-equal unit sizes and the anchor count put the mean resolved mass
near `v`. -/
theorem mixPolicy_mass_est {F : ℕ} (hF : 0 < F) (h a : Fin F → ℝ) (N0 ℓ v : ℝ) (hN0 : 0 < N0)
    (hℓ : 0 ≤ ℓ) (hh : ∀ f, N0 ≤ h f) (hspread : ∀ f f', h f ≤ h f' + 1)
    (ha0 : ∀ f, 0 ≤ a f) (haℓ : ∀ f, a f ≤ ℓ * h f)
    (hmass : |(∑ f, a f) - v * ∑ f, h f| ≤ 2) :
    |v - (∑ f, a f / h f)/F| ≤ (ℓ+2)/N0 := by
  have hFr : (0:ℝ) < F := by exact_mod_cast hF
  have hF1 : (1:ℝ) ≤ F := by exact_mod_cast hF
  have hhpos : ∀ f, 0 < h f := fun f => hN0.trans_le (hh f)
  set S := ∑ f, h f with hSdef
  set A := ∑ f, a f with hAdef
  have hS : (F:ℝ)*N0 ≤ S := by
    have := Finset.sum_le_sum (s := Finset.univ) (fun f _ => hh f)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have hSN : N0 ≤ S := le_trans (by nlinarith) hS
  have hSpos : 0 < S := hN0.trans_le hSN
  set m := S/F with hm
  have hmN : N0 ≤ m := by rw [hm, le_div_iff₀ hFr]; linarith [hS]
  have hmpos : 0 < m := hN0.trans_le hmN
  have hdev : ∀ f, |m - h f| ≤ 1 := by
    intro f
    have hup : S ≤ ∑ _f' : Fin F, (h f + 1) := Finset.sum_le_sum (fun f' _ => hspread f' f)
    have hlo : ∑ _f' : Fin F, (h f - 1) ≤ S :=
      Finset.sum_le_sum (fun f' _ => by linarith [hspread f f'])
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hup hlo
    rw [abs_le]
    constructor
    · rw [hm, le_sub_iff_add_le, le_div_iff₀ hFr]; linarith
    · rw [hm, sub_le_iff_le_add, div_le_iff₀ hFr]; linarith
  have hterm : ∀ f, |a f / h f - a f / m| ≤ ℓ/N0 := by
    intro f
    have e : a f / h f - a f / m = (a f / h f) * ((m - h f)/m) := by
      have := (hhpos f).ne'
      have := hmpos.ne'
      field_simp
    rw [e, abs_mul, abs_of_nonneg (div_nonneg (ha0 f) (hhpos f).le), abs_div, abs_of_pos hmpos]
    have h1 : a f / h f ≤ ℓ := by rw [div_le_iff₀ (hhpos f)]; exact haℓ f
    have h2 : |m - h f| / m ≤ 1/N0 := by
      rw [div_le_div_iff₀ hmpos hN0]
      nlinarith [hdev f, abs_nonneg (m - h f)]
    calc a f / h f * (|m - h f| / m) ≤ ℓ * (1/N0) :=
          mul_le_mul h1 h2 (div_nonneg (abs_nonneg _) hmpos.le) hℓ
      _ = ℓ/N0 := by ring
  have hA : A / S = (∑ f, a f / m)/F := by
    rw [← Finset.sum_div, hm, ← hAdef]
    field_simp
  have havg : |(∑ f, a f / h f)/F - A/S| ≤ ℓ/N0 := by
    rw [hA, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hFr, div_le_iff₀ hFr]
    calc |∑ f, (a f / h f - a f / m)| ≤ ∑ f, |a f / h f - a f / m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _f : Fin F, ℓ/N0 := Finset.sum_le_sum fun f _ => hterm f
      _ = ℓ/N0 * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hvA : |v - A/S| ≤ 2/N0 := by
    have e : v - A/S = (v*S - A)/S := by field_simp
    rw [e, abs_div, abs_of_pos hSpos, abs_sub_comm, div_le_div_iff₀ hSpos hN0]
    nlinarith [hmass, abs_nonneg (A - v*S)]
  have htri := abs_sub_le v (A/S) ((∑ f, a f / h f)/F)
  rw [abs_sub_comm (A/S)] at htri
  calc _ ≤ _ := htri
    _ ≤ 2/N0 + ℓ/N0 := add_le_add hvA havg
    _ = (ℓ+2)/N0 := by ring

/-- A shell never exceeds the private set. -/
theorem mixPolicy_shellSize_le (U : Mix.UnitSpec) (d : Fin (U.L+1)) : U.shellSize d ≤ U.h := by
  unfold Mix.UnitSpec.shellSize
  split_ifs with hd
  · exact (Nat.sub_le _ _).trans ((U.hmono (by omega : d.val+1 ≤ U.L)).trans U.hsize)
  · exact Nat.sub_le _ _

/-- Floor bound of a shell of a matching unit: `shellSize ≤ s_j·h + 1`. -/
theorem mixPolicy_shellSize_cap (C : MixCert) {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ)
    (hM : UnitMatches C fam anchor) (f : Fin F) (j : Fin C.g.sizes.length) :
    ((fam.U f).shellSize (fam.sh f (Fin.cast hM.1.symm j)) : ℝ) ≤
      (C.g.sizes.get j : ℝ) * (fam.U f).h + 1 := by
  obtain ⟨hL, hsz, -, -, -⟩ := hM
  have hUL : (fam.U f).L = fam.L := fam.hL f
  let P : ℕ → ℝ := fun t => (((C.g.sizes.take t).sum : ℚ) : ℝ)
  have hP0 : ∀ t, 0 ≤ P t := by
    intro t
    have : (0:ℚ) ≤ (C.g.sizes.take t).sum := List.sum_nonneg (fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_of_mem_take hx)
      exact C.nonneg i)
    show (0:ℝ) ≤ (((C.g.sizes.take t).sum : ℚ) : ℝ)
    exact_mod_cast this
  have hstep : ∀ t (ht : t < C.g.sizes.length), P (t+1) = P t + (C.g.sizes[t] : ℝ) := by
    intro t ht
    simp only [P]
    rw [List.sum_take_succ _ _ ht]
    push_cast
    rfl
  have hfl : ∀ t ≤ fam.L, ((fam.U f).sizes t : ℝ) ≤ P t * (fam.U f).h ∧
      P t * (fam.U f).h < (fam.U f).sizes t + 1 := by
    intro t ht
    rw [hsz f t ht]
    exact ⟨Nat.floor_le (mul_nonneg (hP0 t) (Nat.cast_nonneg _)), Nat.lt_floor_add_one _⟩
  rw [List.get_eq_getElem]
  unfold Mix.UnitSpec.shellSize
  change ((if j.val < (fam.U f).L then (fam.U f).sizes (j.val+1) - (fam.U f).sizes j.val
    else (fam.U f).h - (fam.U f).sizes (fam.U f).L : ℕ) : ℝ) ≤ _
  split_ifs with hj
  · rw [Nat.cast_sub ((fam.U f).hmono (Nat.le_succ _))]
    have h1 := (hfl (j.val+1) (by omega)).1
    have h2 := (hfl j.val (by omega)).2
    rw [hstep j.val j.isLt, add_mul] at h1
    linarith
  · have hjv : j.val = (fam.U f).L := by omega
    rw [Nat.cast_sub (fam.U f).hsize, ← hjv]
    have h2 := (hfl j.val (by omega)).2
    have hfull : P (j.val+1) = 1 := by
      simp only [P]
      rw [show j.val+1 = C.g.sizes.length by omega, List.take_length, C.hs]
      simp
    rw [hstep j.val j.isLt] at hfull
    have e : (C.g.sizes[j.val] : ℝ) = 1 - P j.val := by linarith
    rw [e]
    nlinarith

set_option maxHeartbeats 2000000 in
theorem h2Mix_policy_done : type_of% @h2Mix_policy := by
  intro C ε hε
  have hbudgets : C.g.budgets.length = 3 := by rw [C.hbudgets]; rfl
  let project (p : Fin (C.g.sizes.length+1) → ℝ) (d : Fin C.g.sizes.length) := p d.succ
  let B : ℚ := 1
  let box : Set (Fin (C.g.sizes.length+1) → ℝ) := Set.Icc (fun _ => -(B : ℝ)) (fun _ => (B : ℝ))
  obtain ⟨F, hF, ρ, hρ, policy⟩ := PriceTreeReplay.checkDecoded_nearby_assignment C.g C.tree
    C.accepted hbudgets C.hc C.hxi C.hs C.nonneg C.hv C.hv' (0 : Fin (C.g.sizes.length+1)) B
    (by norm_num [B]) box isCompact_Icc project
    (continuous_pi fun d => continuous_apply d.succ) ε hε
  have hsizeSum : ∑ d, (C.g.sizes.get d : ℝ) = 1 := by
    rw [← Rat.cast_sum, ← List.sum_ofFn, List.ofFn_get, C.hs, Rat.cast_one]
  have hsize (d) : 0 ≤ (C.g.sizes.get d : ℝ) := Rat.cast_nonneg.mpr (C.nonneg d)
  have hsizeOne (d) : (C.g.sizes.get d : ℝ) ≤ 1 := hsizeSum ▸
    Finset.single_le_sum (fun u _ => hsize u) (Finset.mem_univ d)
  have hv0 : (0:ℝ) ≤ C.g.v := Rat.cast_nonneg.mpr C.hv
  have hv1 : (C.g.v : ℝ) ≤ 1 := by exact_mod_cast C.hv'
  have hFr : (0:ℝ) < F := by exact_mod_cast hF
  -- the menu is nonempty: run the lemma on constant counts `v·sizes`
  have hne : Nonempty (PriceTreeReplay.MenuAction C.g C.tree) := by
    let z : Fin C.g.sizes.length → ℚ := fun j => C.g.v * C.g.sizes.get j
    let counts : Fin F → Fin (C.g.sizes.length+1) → ℚ := fun _ => Fin.cases 1 z
    have hcz : ∀ f j, |counts f j| ≤ B := by
      intro f j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [counts, B]
      · have h0 : (0:ℚ) ≤ C.g.v * C.g.sizes.get j := mul_nonneg C.hv (C.nonneg j)
        have hs1 : C.g.sizes.get j ≤ 1 := by exact_mod_cast hsizeOne j
        have h1 : C.g.v * C.g.sizes.get j ≤ 1 := by nlinarith [C.hv', C.nonneg j]
        simp only [counts, z, Fin.cases_succ, B]
        rw [abs_of_nonneg h0]
        exact h1
    have hmean : ∀ j, meanPartCounts counts j = ((Fin.cases 1 z j : ℚ) : ℝ) := by
      intro j
      simp only [meanPartCounts, counts, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    have hbm := meanPartCounts_mem_box hF counts B hcz
    have hcapz : project (meanPartCounts counts) ∈
        cappedProfiles (fun i : Fin C.g.sizes.length => (C.g.sizes.get i : ℝ)) (C.g.v : ℝ) := by
      refine ⟨⟨fun d => ?_, fun d => ?_⟩, ?_⟩
      · change 0 ≤ meanPartCounts counts d.succ
        rw [hmean]
        simp only [Fin.cases_succ, z]
        push_cast
        exact mul_nonneg hv0 (hsize d)
      · change meanPartCounts counts d.succ ≤ (C.g.sizes.get d : ℝ)
        rw [hmean]
        simp only [Fin.cases_succ, z]
        push_cast
        nlinarith [hsize d]
      · change ∑ d : Fin C.g.sizes.length, meanPartCounts counts d.succ = (C.g.v : ℝ)
        simp only [hmean, Fin.cases_succ, z]
        push_cast
        rw [← Finset.mul_sum, hsizeSum, mul_one]
    obtain ⟨quota, assign, -, -, -⟩ := policy counts (fun _ => rfl) hcz hbm
      (meanPartCounts counts) hbm (fun d => by simpa using hρ) hcapz
      (fun quota assign hok a => actionPartCounts_mem_box hF counts quota B hcz assign hok a)
    exact ⟨(Fintype.equivFin _).symm (assign ⟨0, hF⟩)⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((3*(C.g.sizes.length : ℝ)+5)/ρ)
  refine ⟨F, hF, N0+1, ?_⟩
  intro fam anchor hN hM
  have hL : fam.L + 1 = C.g.sizes.length := hM.1
  have hanc := hM.2.2.1
  have hspread := hM.2.2.2.2
  let decode := (Fintype.equivFin (PriceTreeReplay.MenuAction C.g C.tree)).symm
  let idx (j : Fin C.g.sizes.length) : Fin (fam.L+1) := Fin.cast hL.symm j
  have hcap (f) (j) : ((fam.U f).shellSize (fam.sh f (idx j)) : ℝ) ≤
      (C.g.sizes.get j : ℝ) * (fam.U f).h + 1 := mixPolicy_shellSize_cap C fam anchor hM f j
  have hNr : (0:ℝ) < ((N0+1 : ℕ) : ℝ) := by positivity
  have hhN (f) : ((N0+1 : ℕ) : ℝ) ≤ ((fam.U f).h : ℝ) := by exact_mod_cast hN f
  have hhpos (f) : (0:ℝ) < ((fam.U f).h : ℝ) := hNr.trans_le (hhN f)
  have key : ∀ c : fam.Cls, ∃ s : Fin F → PriceTreeReplay.MenuAction C.g C.tree,
      fam.ValidCls anchor c → PolicyGood C fam s c ε := by
    intro c
    by_cases hc : fam.ValidCls anchor c
    swap
    · exact ⟨fun _ => Classical.arbitrary _, fun h => (hc h).elim⟩
    let counts : Fin F → Fin (C.g.sizes.length+1) → ℚ :=
      fun f => Fin.cases 1 (fun j => ((c f (idx j) : ℕ) : ℚ)/(fam.U f).h)
    have hcf (f) (j : Fin C.g.sizes.length) :
        ((c f (idx j) : ℕ) : ℝ) ≤ (fam.U f).shellSize (fam.sh f (idx j)) := by
      have := hc.2 f (fam.sh f (idx j))
      exact_mod_cast this
    have hle_h (f) (j) : ((c f (idx j) : ℕ) : ℝ) ≤ ((fam.U f).h : ℝ) :=
      (hcf f j).trans (by exact_mod_cast mixPolicy_shellSize_le _ _)
    have hcnt (f) (j : Fin C.g.sizes.length) :
        ((counts f j.succ : ℚ) : ℝ) = ((c f (idx j) : ℕ) : ℝ) / ((fam.U f).h : ℝ) := by
      simp [counts]
    have hcz : ∀ f j, |counts f j| ≤ B := by
      intro f j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [counts, B]
      · have : |((counts f j.succ : ℚ) : ℝ)| ≤ 1 := by
          rw [hcnt f j, abs_of_nonneg (by positivity), div_le_one (hhpos f)]
          exact hle_h f j
        exact_mod_cast this
    have hbm := meanPartCounts_mem_box hF counts B hcz
    let prof (j : Fin C.g.sizes.length) : ℝ := meanPartCounts counts j.succ
    have hprof (j) : prof j = (∑ f, ((c f (idx j) : ℕ) : ℝ) / ((fam.U f).h : ℝ))/F := by
      simp only [prof, meanPartCounts, hcnt]
    have hprof0 (j) : 0 ≤ prof j := by rw [hprof]; positivity
    obtain ⟨z, hz, hrepair⟩ := cappedProfiles_repair (fun d => (C.g.sizes.get d : ℝ)) prof
      (C.g.v : ℝ) hsize hprof0 hv0 (hsizeSum ▸ hv1)
    have hpcap (j) : max 0 (prof j - C.g.sizes.get j) ≤ 1/((N0+1 : ℕ) : ℝ) := by
      refine max_le (by positivity) ?_
      rw [hprof, sub_le_iff_le_add, div_le_iff₀ hFr]
      calc ∑ f, ((c f (idx j) : ℕ) : ℝ) / ((fam.U f).h : ℝ)
          ≤ ∑ _f : Fin F, (1/((N0+1 : ℕ) : ℝ) + C.g.sizes.get j) := by
            refine Finset.sum_le_sum fun f _ => ?_
            rw [div_le_iff₀ (hhpos f), add_mul]
            have h1 := (hcf f j).trans (hcap f j)
            have h2 : 1 ≤ (1/((N0+1:ℕ):ℝ)) * ((fam.U f).h : ℝ) := by
              rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hNr, one_mul]
              exact hhN f
            linarith
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    -- the resolved mass of the mean
    have ha (f) : (∑ j, ((c f (idx j) : ℕ) : ℝ)) = ((∑ d', fam.clsρ c f d' : ℕ) : ℝ) := by
      push_cast
      exact Fintype.sum_equiv (finCongr (by rw [fam.hL f, hL])) _ _ (fun j => rfl)
    have hA : (∑ f, ∑ j, ((c f (idx j) : ℕ) : ℝ)) = (anchor : ℝ) := by
      simp only [ha]
      rw [← Nat.cast_sum]
      exact_mod_cast hc.1
    have hmassR : (fam.mass : ℝ) = ∑ f, ((fam.U f).h : ℝ) := by
      simp [Mix.UnitFam.mass]
    have hest := mixPolicy_mass_est hF (fun f => ((fam.U f).h : ℝ))
      (fun f => ∑ j, ((c f (idx j) : ℕ) : ℝ)) ((N0+1 : ℕ) : ℝ) (C.g.sizes.length : ℝ)
      (C.g.v : ℝ) hNr (by positivity) hhN
      (fun f f' => by exact_mod_cast hspread f f') (fun f => by positivity)
      (fun f => by
        calc (∑ j, ((c f (idx j) : ℕ) : ℝ)) ≤ ∑ _j : Fin C.g.sizes.length, ((fam.U f).h : ℝ) :=
              Finset.sum_le_sum fun j _ => hle_h f j
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      (by rw [hA, ← hmassR]; exact hanc)
    have hsumprof : ∑ j, prof j =
        (∑ f, (∑ j, ((c f (idx j) : ℕ) : ℝ)) / ((fam.U f).h : ℝ))/F := by
      simp only [hprof]
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_div]
    have hdist : (∑ d, |z d - prof d|) < ρ := by
      have hsum2 : (∑ d, max 0 (prof d - C.g.sizes.get d)) ≤
          (C.g.sizes.length : ℝ)*(1/((N0+1 : ℕ) : ℝ)) := by
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin C.g.sizes.length)))
          (fun d _ => hpcap d)
      have hN0' : (3*(C.g.sizes.length : ℝ)+5) < ρ*((N0+1 : ℕ) : ℝ) := by
        have := (div_lt_iff₀ hρ).mp hN0
        push_cast
        nlinarith
      calc _ ≤ |(C.g.v : ℝ) - ∑ d, prof d| + 2 * ∑ d, max 0 (prof d - C.g.sizes.get d) := hrepair
        _ ≤ ((C.g.sizes.length : ℝ)+2)/((N0+1 : ℕ) : ℝ) +
            2*((C.g.sizes.length : ℝ)*(1/((N0+1 : ℕ) : ℝ))) := by
          rw [hsumprof]
          exact add_le_add hest (mul_le_mul_of_nonneg_left hsum2 (by norm_num))
        _ = (3*(C.g.sizes.length : ℝ)+2)/((N0+1 : ℕ) : ℝ) := by ring
        _ < ρ := by
          rw [div_lt_iff₀ hNr]
          linarith
    let ideal : Fin (C.g.sizes.length+1) → ℝ := Fin.cases (meanPartCounts counts 0) z
    have hideal : ideal ∈ box := by
      constructor <;> intro d <;> refine Fin.cases ?_ (fun j => ?_) d
      · exact hbm.1 0
      · exact (by norm_num [B] : -((B : ℚ) : ℝ) ≤ 0).trans (hz.1.1 j)
      · exact hbm.2 0
      · exact ((hz.1.2 j).trans (hsizeOne j)).trans (by norm_num [B])
    have hnear (d) : |meanPartCounts counts d - ideal d| < ρ := by
      refine Fin.cases ?_ (fun j => ?_) d
      · simpa [ideal] using hρ
      · change |prof j - z j| < ρ
        rw [abs_sub_comm]
        exact (Finset.single_le_sum (fun d _ => abs_nonneg (z d - prof d))
          (Finset.mem_univ j)).trans_lt hdist
    have hproj : project ideal = z := by
      funext d
      simp [project, ideal]
    obtain ⟨quota, assign, -, hfind, hexc⟩ := policy counts (fun _ => rfl) hcz hbm ideal hideal
      hnear (by rw [hproj]; exact hz)
      (fun quota assign hok a => actionPartCounts_mem_box hF counts quota B hcz assign hok a)
    have hok := chooseAssignment_sound _ _ _ _ _ hfind
    refine ⟨fun f => decode (assign f), fun _ => ?_⟩
    intro i
    refine le_trans (le_of_eq ?_) (hexc i)
    rw [← Equiv.sum_comp decode]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcard : (Finset.univ.filter fun f => decode (assign f) = decode a).card = quota a := by
      rw [← hok.1 a]
      congr 1
      ext f
      simp
    have hw : partWeight (fun f => decode (assign f)) (decode a) = (quota a : ℝ)/F := by
      unfold partWeight
      rw [hcard]
    rw [hw]
    by_cases hq : quota a = 0
    · simp [hq]
    · congr 2
      unfold meanProf
      rw [List.ofFn_congr hL]
      congr 1
      funext j
      show _ = actionPartCounts counts quota assign a j.succ
      simp only [actionPartCounts, hq, ↓reduceIte, hcard, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [Equiv.apply_eq_iff_eq, decode]
      split_ifs
      · rw [hcnt]
      · rfl
  choose sel hsel using key
  exact ⟨sel, fun c hc => hsel c hc⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Mix_policy_done

end

/-! ### merged from `FrontierH2_Mix_MenuBasic` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Basic lemmas for `h2Mix_menu`

* the curve on `ShapeDom` is `k+1+φ(a,k)`, with `φ` nondecreasing in `a`, nonincreasing in `k`,
  and `0 ≤ φ ≤ 1/4`;
* the negativity bound `binomialEntropy (m+w) w ≥ -2(t(1+M)+2√t)` for `w ≥ -t`, `0 ≤ m ≤ M`;
* list bounds for the `x` and `w` sums of `mixRates`.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

noncomputable section

/-- The excess of the curve over `k+1` on the shape domain. -/
def mixPhi (a k : ℝ) : ℝ := (max 0 ((k+1)*a-k*1))^2/(4*k*1*a)

theorem menu_curve_eq (a k : ℝ) (h : (a,k) ∈ ShapeDom) : matrixCurve a 1 k = k+1+mixPhi a k := by
  rw [shapeCurve_eq a k h]
  rfl

theorem mixPhi_nonneg (a k : ℝ) (ha : 0 < a) (hk : 1 ≤ k) : 0 ≤ mixPhi a k := by
  unfold mixPhi
  have : 0 < 4*k*1*a := by positivity
  positivity

theorem mixPhi_le (a k : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hk : 1 ≤ k) : mixPhi a k ≤ 1/4 := by
  unfold mixPhi
  have hk0 : 0 < k := by linarith
  have hm : max 0 ((k+1)*a-k*1) ≤ a := max_le ha.le (by nlinarith)
  have hm0 : 0 ≤ max 0 ((k+1)*a-k*1) := le_max_left _ _
  rw [div_le_iff₀ (by positivity)]
  have : (max 0 ((k+1)*a-k*1))^2 ≤ a^2 := pow_le_pow_left₀ hm0 hm 2
  nlinarith

/-- `φ` is nonincreasing in `k`. -/
theorem mixPhi_anti_k (a k k' : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hk : 1 ≤ k) (hkk : k ≤ k') :
    mixPhi a k' ≤ mixPhi a k := by
  unfold mixPhi
  have hk0 : 0 < k := by linarith
  have hk'0 : 0 < k' := by linarith
  have hm0 : 0 ≤ max 0 ((k'+1)*a-k'*1) := le_max_left _ _
  have hm : max 0 ((k'+1)*a-k'*1) ≤ max 0 ((k+1)*a-k*1) :=
    max_le_max le_rfl (by nlinarith)
  have hsq : (max 0 ((k'+1)*a-k'*1))^2 ≤ (max 0 ((k+1)*a-k*1))^2 := pow_le_pow_left₀ hm0 hm 2
  calc (max 0 ((k'+1)*a-k'*1))^2/(4*k'*1*a) ≤ (max 0 ((k+1)*a-k*1))^2/(4*k'*1*a) :=
        div_le_div_of_nonneg_right hsq (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)

/-- `φ` is nondecreasing in `a`. -/
theorem mixPhi_mono_a (a a' k : ℝ) (ha : 0 < a) (haa : a ≤ a') (hk : 1 ≤ k) :
    mixPhi a k ≤ mixPhi a' k := by
  unfold mixPhi
  have hk0 : 0 < k := by linarith
  have ha' : 0 < a' := ha.trans_le haa
  by_cases h : (k+1)*a-k*1 ≤ 0
  · rw [max_eq_left h]
    have : 0 < 4*k*1*a' := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    positivity
  · push Not at h
    have h' : 0 < (k+1)*a'-k*1 := by nlinarith
    rw [max_eq_right h.le, max_eq_right h'.le,
      div_le_div_iff₀ (by positivity) (by positivity)]
    -- ((k+1)a-k)²·a' ≤ ((k+1)a'-k)²·a  ⟸  (a'-a)(k² - (k+1)² a a') ≤ 0
    have hprod : k^2 ≤ ((k+1)*a)*((k+1)*a') := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr haa) (sub_nonneg.mpr hprod)]

/-! ## Negativity of the group entropy -/

theorem menu_xlogx_superadd (m s : ℝ) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    m*Real.log m+s*Real.log s ≤ (m+s)*Real.log (m+s) := by
  have h1 : m*Real.log m ≤ m*Real.log (m+s) := by
    rcases hm.eq_or_lt with h | h
    · subst h; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) hm
  have h2 : s*Real.log s ≤ s*Real.log (m+s) := by
    rcases hs.eq_or_lt with h | h
    · subst h; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) hs
  linarith

theorem menu_neg_log_le (s : ℝ) (hs : 0 < s) : -(s*Real.log s) ≤ 2*Real.sqrt s := by
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsq : Real.sqrt s ^2 = s := Real.sq_sqrt hs.le
  have hl : Real.log s = 2*Real.log (Real.sqrt s) := by
    rw [← hsq, Real.log_pow]; push_cast; ring_nf; rw [hsq]
  have hb : -Real.log (Real.sqrt s) ≤ 1/Real.sqrt s := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv] at this
    rw [one_div]; linarith [inv_pos.mpr hq]
  rw [hl]
  have : s*(1/Real.sqrt s) = Real.sqrt s := by
    rw [mul_one_div, div_eq_iff hq.ne', ← sq, hsq]
  nlinarith

/-- **Negativity bound.** With `n = m+w`, `n-w = m ∈ [0,M]` and `w ≥ -t`. -/
theorem menu_entropy_ge (m w t M : ℝ) (hm : 0 ≤ m) (hmM : m ≤ M) (ht : 0 ≤ t) (hw : -t ≤ w) :
    -(2*(t*(1+M)+2*Real.sqrt t)) ≤ binomialEntropy (m+w) w := by
  have hl2 : (1/2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl2p : 0 < Real.log 2 := by linarith
  have hκ : 0 ≤ t*(1+M)+2*Real.sqrt t := by
    have : 0 ≤ M := hm.trans hmM
    positivity
  rw [binomialEntropy_mul_log, show m+w-w = m by ring, le_div_iff₀ hl2p]
  -- reduce to `-(t(1+M)+2√t) ≤ ψ(m+w) - ψ(w) - ψ(m)`
  suffices h : -(t*(1+M)+2*Real.sqrt t) ≤ (m+w)*Real.log (m+w)-w*Real.log w-m*Real.log m by
    nlinarith
  rcases le_or_gt 0 w with hw0 | hw0
  · have := menu_xlogx_superadd m w hm hw0
    linarith
  set s := -w with hsdef
  have hs : 0 < s := by linarith
  have hwlog : w*Real.log w = -(s*Real.log s) := by
    rw [hsdef, Real.log_neg_eq_log]; ring
  rcases le_or_gt m s with hms | hms
  · -- `m+w ≤ 0`
    have hsup := menu_xlogx_superadd (s-m) m (by linarith) hm
    have e1 : (m+w)*Real.log (m+w) = -((s-m)*Real.log (s-m)) := by
      rw [show m+w = -(s-m) by rw [hsdef]; ring, Real.log_neg_eq_log]; ring
    rw [e1, hwlog]
    rw [show s-m+m = s by ring] at hsup
    linarith
  · -- `a := m-s > 0`
    set a := m-s with hadef
    have ha : 0 < a := by linarith
    have hmpos : 0 < m := by linarith
    have e1 : m+w = a := by rw [hadef, hsdef]; ring
    rw [e1, hwlog]
    -- ψ(m) - ψ(a) - ψ(s) = a log(m/a) + s log m - s log s
    have hA : a*Real.log (m/a) ≤ s := by
      have := Real.log_le_sub_one_of_pos (div_pos hmpos ha)
      have e : a*(m/a-1) = s := by field_simp; rw [hadef]; ring
      nlinarith
    have hlogm : Real.log m ≤ M := (Real.log_le_sub_one_of_pos hmpos).trans (by linarith)
    have hB : s*Real.log m ≤ s*M := mul_le_mul_of_nonneg_left hlogm hs.le
    have hC := menu_neg_log_le s hs
    have hsq : Real.sqrt s ≤ Real.sqrt t := Real.sqrt_le_sqrt (by linarith)
    have hst : s ≤ t := by linarith
    have eA : a*Real.log (m/a) = a*Real.log m-a*Real.log a := by
      rw [Real.log_div hmpos.ne' ha.ne']; ring
    have em : m = a+s := by rw [hadef]; ring
    have hM0 : 0 ≤ 1+M := by linarith [hm.trans hmM]
    have : s*(1+M) ≤ t*(1+M) := mul_le_mul_of_nonneg_right hst hM0
    -- m log m = a log m + s log m
    have e2 : m*Real.log m = a*Real.log m+s*Real.log m := by rw [em]; ring
    nlinarith

/-! ## List bounds for `mixRates` -/

theorem menu_x_bounds : ∀ (mu : List (ℚ × ℚ)) (p : List ℝ),
    (∀ q ∈ mu, 0 ≤ q.1 ∧ q.1 ≤ 1) → (∀ r ∈ p, 0 ≤ r ∧ r ≤ 1) →
    0 ≤ (mu.zipWith (fun q r => ((q.1 : ℚ) : ℝ)*r) p).sum ∧
      (mu.zipWith (fun q r => ((q.1 : ℚ) : ℝ)*r) p).sum ≤ p.length
  | [], p, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | q :: mu, r :: p, hq, hr => by
    have ih := menu_x_bounds mu p (fun q' h => hq q' (List.mem_cons_of_mem _ h))
      (fun r' h => hr r' (List.mem_cons_of_mem _ h))
    obtain ⟨hq0, hq1⟩ := hq q List.mem_cons_self
    obtain ⟨hr0, hr1⟩ := hr r List.mem_cons_self
    have hq0' : (0:ℝ) ≤ q.1 := by exact_mod_cast hq0
    have hq1' : (q.1:ℝ) ≤ 1 := by exact_mod_cast hq1
    simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons]
    push_cast
    constructor <;> nlinarith [ih.1, ih.2]

theorem menu_w_bound (η : ℝ) (hη : 0 ≤ η) : ∀ (s : List ℚ) (mu : List (ℚ × ℚ)) (p : List ℝ),
    (∀ q ∈ mu, 0 ≤ q.2 ∧ q.2 ≤ 1) → List.Forall₂ (fun (a : ℚ) (b : ℝ) => b ≤ a+η) s p →
    -((p.length : ℝ)*η) ≤ ((((s.zip (mu.map Prod.snd)).map fun x => x.1*x.2).sum : ℚ) : ℝ) -
      (mu.zipWith (fun q r => ((q.2 : ℚ) : ℝ)*r) p).sum
  | [], mu, p, _, h => by
    cases h; cases mu <;> simp
  | _ :: _, [], p, _, h => by
    simp only [List.map_nil, List.zip_nil_right, List.map_nil, List.sum_nil, Rat.cast_zero,
      List.zipWith_nil_left, sub_zero, neg_nonpos]
    positivity
  | a :: s, q :: mu, p, hq, h => by
    cases h with
    | cons hab hrest =>
      rename_i b p'
      have ih := menu_w_bound η hη s mu p' (fun q' h => hq q' (List.mem_cons_of_mem _ h)) hrest
      obtain ⟨hq0, hq1⟩ := hq q List.mem_cons_self
      have hq0' : (0:ℝ) ≤ q.2 := by exact_mod_cast hq0
      have hq1' : (q.2:ℝ) ≤ 1 := by exact_mod_cast hq1
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, List.zipWith_cons_cons,
        List.length_cons]
      push_cast at ih ⊢
      have : -η ≤ (a:ℝ)*q.2-q.2*b := by nlinarith
      nlinarith

end

end APSPResearch.Mix

#print axioms APSPResearch.Mix.mixPhi_mono_a
#print axioms APSPResearch.Mix.mixPhi_anti_k
#print axioms APSPResearch.Mix.menu_entropy_ge
#print axioms APSPResearch.Mix.menu_w_bound

end

/-! ### merged from `FrontierH2_Mix_MenuClass` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Class-level facts for `h2Mix_menu`

`menu_class_abstract`: for weights `λ ≥ 0` with `Σλ ≤ 1`, actions in `ShapeDom` on the curve
(`W = curve+ξ`), groups `z ≥ -κ`, and the three goodness inequalities, the clamped sums
`S₁ = Σλ(W-k-1)z⁺`, `S₂ = Σλ(W-k-a)z⁺`, `S₃ = Σλkz⁺` and `Z = Σλz⁺` satisfy the budgets up
to `κ`, and for `Z > 0` the z⁺-weighted shape lies in `ShapeDom` above the curve (Jensen).
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

noncomputable section

theorem menu_class_abstract {ι : Type*} [Fintype ι] (lam z tab rou aa kk WW : ι → ℝ)
    (ξ κ ε Bt Bq Bk kmax amin : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hΛ : ∑ i, lam i ≤ 1) (hBt : 0 ≤ Bt) (hBq : 0 ≤ Bq) (hBk : 0 ≤ Bk)
    (hξ : 0 ≤ ξ) (hκ : 0 ≤ κ) (hkmax : 0 ≤ kmax)
    (hdom : ∀ i, (aa i, kk i) ∈ ShapeDom) (hW : ∀ i, WW i = matrixCurve (aa i) 1 (kk i)+ξ)
    (hk : ∀ i, kk i ≤ kmax) (ha : ∀ i, amin ≤ aa i) (hz : ∀ i, -κ ≤ z i)
    (G0 : ∑ i, lam i*((tab i+(WW i-kk i-1)*z i)-Bt) ≤ ε)
    (G1 : ∑ i, lam i*((rou i+(WW i-kk i-aa i)*z i)-Bq) ≤ ε)
    (G2 : ∑ i, lam i*(kk i*z i-Bk) ≤ ε) :
    let zp := fun i => max 0 (z i)
    let Z := mixZBar Finset.univ lam zp
    let S1 := ∑ i, lam i*((WW i-kk i-1)*zp i)
    let S2 := ∑ i, lam i*((WW i-kk i-aa i)*zp i)
    let S3 := ∑ i, lam i*(kk i*zp i)
    0 ≤ Z ∧ 0 ≤ S1 ∧ 0 ≤ S2 ∧ Z ≤ S3 ∧
    (∑ i, lam i*tab i)+S1 ≤ Bt+ε+(1/4+ξ)*κ ∧ (∑ i, lam i*rou i)+S2 ≤ Bq+ε+(5/4+ξ)*κ ∧
    S3 ≤ Bk+ε+kmax*κ ∧
    (0 < Z →
      let as := mixAvg Finset.univ lam zp aa
      let ks := mixAvg Finset.univ lam zp kk
      let Ws := mixAvg Finset.univ lam zp WW
      (as, ks) ∈ ShapeDom ∧ ks+1+mixPhi as ks+ξ ≤ Ws ∧ S1 = (Ws-ks-1)*Z ∧
        S2 = (Ws-ks-as)*Z ∧ S3 = ks*Z ∧ amin ≤ as ∧ ks ≤ kmax) := by
  intro zp Z S1 S2 S3
  have hzp0 (i) : 0 ≤ zp i := le_max_left _ _
  have hzpz (i) : zp i - κ ≤ z i := by
    show max 0 (z i) - κ ≤ z i
    rcases le_total 0 (z i) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith [hz i]
  -- per-action coefficient facts
  have hφ (i) : WW i-kk i-1 = mixPhi (aa i) (kk i)+ξ := by
    rw [hW i, menu_curve_eq _ _ (hdom i)]; ring
  have hc1 (i) : 0 ≤ WW i-kk i-1 ∧ WW i-kk i-1 ≤ 1/4+ξ := by
    obtain ⟨h0, h1, h2⟩ := hdom i
    rw [hφ i]
    exact ⟨by linarith [mixPhi_nonneg _ _ h0 h2], by linarith [mixPhi_le _ _ h0 h1 h2]⟩
  have hc2 (i) : 0 ≤ WW i-kk i-aa i ∧ WW i-kk i-aa i ≤ 5/4+ξ := by
    obtain ⟨h0, h1, h2⟩ := hdom i
    have e : WW i-kk i-aa i = (WW i-kk i-1)+(1-aa i) := by ring
    rw [e]
    constructor <;> linarith [hc1 i]
  have hk1 (i) : 1 ≤ kk i := (hdom i).2.2
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hlam i) (mul_nonneg (hc1 i).1 (hzp0 i))
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hlam i) (mul_nonneg (hc2 i).1 (hzp0 i))
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (hzp0 i)
  have hZS3 : Z ≤ S3 := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hzp0 i) (hk1 i)) (hlam i)
  have hΛ0 : 0 ≤ ∑ i, lam i := Finset.sum_nonneg fun i _ => hlam i
  -- goodness with clamped groups
  have key0 : (∑ i, lam i*tab i)+S1-(∑ i, lam i)*Bt-(∑ i, lam i)*((1/4+ξ)*κ) ≤ ε := by
    calc _ = ∑ i, (lam i*tab i+lam i*((WW i-kk i-1)*zp i)-lam i*Bt-lam i*((1/4+ξ)*κ)) := by
          simp only [S1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          have h1 : (WW i-kk i-1)*(zp i-κ) ≤ (WW i-kk i-1)*z i :=
            mul_le_mul_of_nonneg_left (hzpz i) (hc1 i).1
          have h2 : (WW i-kk i-1)*κ ≤ (1/4+ξ)*κ := mul_le_mul_of_nonneg_right (hc1 i).2 hκ
          have := hlam i
          nlinarith
      _ ≤ ε := G0
  have key1 : (∑ i, lam i*rou i)+S2-(∑ i, lam i)*Bq-(∑ i, lam i)*((5/4+ξ)*κ) ≤ ε := by
    calc _ = ∑ i, (lam i*rou i+lam i*((WW i-kk i-aa i)*zp i)-lam i*Bq-lam i*((5/4+ξ)*κ)) := by
          simp only [S2, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          have h1 : (WW i-kk i-aa i)*(zp i-κ) ≤ (WW i-kk i-aa i)*z i :=
            mul_le_mul_of_nonneg_left (hzpz i) (hc2 i).1
          have h2 : (WW i-kk i-aa i)*κ ≤ (5/4+ξ)*κ := mul_le_mul_of_nonneg_right (hc2 i).2 hκ
          have := hlam i
          nlinarith
      _ ≤ ε := G1
  have key2 : S3-(∑ i, lam i)*Bk-(∑ i, lam i)*(kmax*κ) ≤ ε := by
    calc _ = ∑ i, (lam i*(kk i*zp i)-lam i*Bk-lam i*(kmax*κ)) := by
          simp only [S3, Finset.sum_sub_distrib, Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
          have hk0 : 0 ≤ kk i := by linarith [hk1 i]
          have h1 : kk i*(zp i-κ) ≤ kk i*z i := mul_le_mul_of_nonneg_left (hzpz i) hk0
          have h2 : kk i*κ ≤ kmax*κ := mul_le_mul_of_nonneg_right (hk i) hκ
          have := hlam i
          nlinarith
      _ ≤ ε := G2
  have hb0 : (∑ i, lam i)*Bt ≤ Bt := mul_le_of_le_one_left hBt hΛ
  have hb1 : (∑ i, lam i)*Bq ≤ Bq := mul_le_of_le_one_left hBq hΛ
  have hb2 : (∑ i, lam i)*Bk ≤ Bk := mul_le_of_le_one_left hBk hΛ
  have hκ0 : (∑ i, lam i)*((1/4+ξ)*κ) ≤ (1/4+ξ)*κ := mul_le_of_le_one_left (by positivity) hΛ
  have hκ1 : (∑ i, lam i)*((5/4+ξ)*κ) ≤ (5/4+ξ)*κ := mul_le_of_le_one_left (by positivity) hΛ
  have hkm : (∑ i, lam i)*(kmax*κ) ≤ kmax*κ := mul_le_of_le_one_left (by positivity) hΛ
  refine ⟨hZ0, hS1, hS2, hZS3, by linarith, by linarith, ?_, ?_⟩
  · linarith
  · intro hZpos as ks Ws
    obtain ⟨hD, hC⟩ := mixShape_curve_le_done Finset.univ lam zp aa kk WW ξ (fun i _ => hlam i)
      (fun i _ => hzp0 i) hZpos (fun i _ => hdom i) (fun i _ => (hW i).ge)
    have hZne : Z ≠ 0 := hZpos.ne'
    have eZ : Z = ∑ i, lam i*zp i := rfl
    have pa : as*Z = ∑ i, lam i*aa i*zp i := by
      show mixAvg Finset.univ lam zp aa*mixZBar Finset.univ lam zp = _
      unfold mixAvg; exact div_mul_cancel₀ _ hZne
    have pk : ks*Z = ∑ i, lam i*kk i*zp i := by
      show mixAvg Finset.univ lam zp kk*mixZBar Finset.univ lam zp = _
      unfold mixAvg; exact div_mul_cancel₀ _ hZne
    have pW : Ws*Z = ∑ i, lam i*WW i*zp i := by
      show mixAvg Finset.univ lam zp WW*mixZBar Finset.univ lam zp = _
      unfold mixAvg; exact div_mul_cancel₀ _ hZne
    refine ⟨hD, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [menu_curve_eq _ _ hD] at hC; linarith
    · show ∑ i, lam i*((WW i-kk i-1)*zp i) = _
      rw [sub_mul, sub_mul, pW, pk, one_mul, eZ, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · show ∑ i, lam i*((WW i-kk i-aa i)*zp i) = _
      rw [sub_mul, sub_mul, pW, pk, pa, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · show ∑ i, lam i*(kk i*zp i) = _
      rw [pk]
      exact Finset.sum_congr rfl fun i _ => by ring
    · refine le_of_mul_le_mul_right ?_ hZpos
      rw [pa, eZ, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [ha i, mul_nonneg (hlam i) (hzp0 i)]
    · refine le_of_mul_le_mul_right ?_ hZpos
      rw [pk, eZ, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [hk i, mul_nonneg (hlam i) (hzp0 i)]

end

end APSPResearch.Mix

#print axioms APSPResearch.Mix.menu_class_abstract

end

/-! ### merged from `FrontierH2_Mix_MenuConcrete` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The class facts of `h2Mix_menu` for an actual class

`menu_class_concrete` instantiates `Mix.menu_class_abstract` at the actions of the certificate
menu, the weights `partWeight sel`, the profiles `meanProf`, and the groups of `actionRates`.
Goodness gives the three budget inequalities (`menu_excess`). The profiles exceed the shell
sizes by at most `1/Nm` (`UnitMatches`, `ValidCls`), so every group is `≥ -κ` with
`κ = menuKappa C Nm → 0` (`Mix.menu_entropy_ge`).
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate
open scoped BigOperators
open Classical
noncomputable section
def menuBk : ℝ := ((Mix.savedMixBudgets[2]?.getD 0 : ℚ) : ℝ)
theorem menu_excess (g : PriceTreeReplay.Geometry) (hb : g.budgets = Mix.savedMixBudgets)
    (prof : List ℝ) (act : PriceTreeReplay.Action) :
    PriceTreeReplay.actionBudgetExcess g prof act 0 = (Mix.actionRates g act prof).table +
      (((Mix.actionRates g act prof).W : ℝ)-act.k-1)*(Mix.actionRates g act prof).group -
      savedHighProductStartupBudget ∧
    PriceTreeReplay.actionBudgetExcess g prof act 1 = (Mix.actionRates g act prof).route +
      (((Mix.actionRates g act prof).W : ℝ)-act.k-act.a)*(Mix.actionRates g act prof).group -
      savedHighSparseReadBudget ∧
    PriceTreeReplay.actionBudgetExcess g prof act 2 =
      (act.k : ℝ)*(Mix.actionRates g act prof).group - menuBk := by
  have eb : Mix.savedMixBudgets = [Mix.savedMixBudgets[0]?.getD 0,
      Mix.savedMixBudgets[1]?.getD 0, Mix.savedMixBudgets[2]?.getD 0] := rfl
  have ec : Mix.mixCosts g.sizes g.sizes g.c g.v act.depth act.owners act.a act.k g.xi prof =
      [(Mix.actionRates g act prof).table + (((Mix.actionRates g act prof).W-act.k-1 : ℚ) : ℝ)*
        (Mix.actionRates g act prof).group,
       (Mix.actionRates g act prof).route + (((Mix.actionRates g act prof).W-act.k-act.a : ℚ) : ℝ)*
        (Mix.actionRates g act prof).group,
       (act.k : ℝ)*(Mix.actionRates g act prof).group] := rfl
  obtain ⟨h0, h1, h2⟩ := Mix.mixExcess_three (Mix.savedMixBudgets[0]?.getD 0)
    (Mix.savedMixBudgets[1]?.getD 0) (Mix.savedMixBudgets[2]?.getD 0)
    ((Mix.actionRates g act prof).table + (((Mix.actionRates g act prof).W-act.k-1 : ℚ) : ℝ)*
      (Mix.actionRates g act prof).group)
    ((Mix.actionRates g act prof).route + (((Mix.actionRates g act prof).W-act.k-act.a : ℚ) : ℝ)*
      (Mix.actionRates g act prof).group)
    ((act.k : ℝ)*(Mix.actionRates g act prof).group)
  have hs0 : ((Mix.savedMixBudgets[0]?.getD 0 : ℚ) : ℝ) = savedHighProductStartupBudget := rfl
  have hs1 : ((Mix.savedMixBudgets[1]?.getD 0 : ℚ) : ℝ) = savedHighSparseReadBudget := rfl
  rw [Mix.actionBudgetExcess_eq, Mix.actionBudgetExcess_eq, Mix.actionBudgetExcess_eq, hb, ec, eb]
  rw [h0, h1, h2, hs0, hs1]
  refine ⟨?_, ?_, rfl⟩ <;> push_cast <;> ring

theorem menu_budgets_nonneg :
    0 ≤ savedHighProductStartupBudget ∧ 0 ≤ savedHighSparseReadBudget ∧ 0 ≤ menuBk := by
  refine ⟨?_, ?_, ?_⟩
  · unfold savedHighProductStartupBudget
    exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ _)
  · unfold savedHighSparseReadBudget
    exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ _)
  · unfold menuBk
    exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ _)

/-- The largest inner exponent of the menu (a crude bound). -/
def menuKmax (C : MixCert) : ℝ := ∑ b : PriceTreeReplay.MenuAction C.g C.tree, (b.action.k : ℝ)

/-- A positive lower bound on the row exponents of the menu. -/
def menuAmin (C : MixCert) : ℝ :=
  1/(1+∑ b : PriceTreeReplay.MenuAction C.g C.tree, 1/(b.action.a : ℝ))

/-- The negativity allowance of the groups at unit size `Nm`. -/
def menuKappa (C : MixCert) (Nm : ℕ) : ℝ :=
  let t : ℝ := (C.g.sizes.length : ℝ)/Nm
  2*(t*(1+((C.g.c : ℝ)-1+C.g.sizes.length))+2*Real.sqrt t)

theorem menuKmax_spec (C : MixCert) :
    0 ≤ menuKmax C ∧ ∀ b : PriceTreeReplay.MenuAction C.g C.tree, (b.action.k : ℝ) ≤ menuKmax C := by
  have hk (b : PriceTreeReplay.MenuAction C.g C.tree) : (0:ℝ) ≤ b.action.k := by
    have := (C.hshape b).2.2.1
    have : (1:ℝ) ≤ b.action.k := by exact_mod_cast this
    linarith
  exact ⟨Finset.sum_nonneg fun b _ => hk b,
    fun b => Finset.single_le_sum (fun b _ => hk b) (Finset.mem_univ b)⟩

theorem menuAmin_spec (C : MixCert) :
    0 < menuAmin C ∧ ∀ b : PriceTreeReplay.MenuAction C.g C.tree, menuAmin C ≤ (b.action.a : ℝ) := by
  have ha (b : PriceTreeReplay.MenuAction C.g C.tree) : (0:ℝ) < b.action.a := by
    exact_mod_cast (C.hshape b).1
  have hS : 0 ≤ ∑ b : PriceTreeReplay.MenuAction C.g C.tree, 1/(b.action.a : ℝ) :=
    Finset.sum_nonneg fun b _ => (one_div_pos.mpr (ha b)).le
  refine ⟨by unfold menuAmin; positivity, fun b => ?_⟩
  have h1 : 1/(b.action.a : ℝ) ≤ ∑ b : PriceTreeReplay.MenuAction C.g C.tree, 1/(b.action.a : ℝ) :=
    Finset.single_le_sum (fun b _ => (one_div_pos.mpr (ha b)).le) (Finset.mem_univ b)
  unfold menuAmin
  rw [div_le_iff₀ (by positivity)]
  have := ha b
  rw [div_le_iff₀ this] at h1
  nlinarith

theorem menu_avg_le {F : ℕ} (S : Finset (Fin F)) (t : Fin F → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ f ∈ S, t f ≤ B) : (∑ f ∈ S, t f)/S.card ≤ B := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS; simpa using hB
  · have hc : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
    rw [div_le_iff₀ hc]
    calc ∑ f ∈ S, t f ≤ ∑ _f ∈ S, B := Finset.sum_le_sum h
      _ = B*S.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The mean profiles are fractions, and exceed the shell sizes by at most `1/Nm`. -/
theorem menu_profile (C : MixCert) {F : ℕ} (fam : Mix.UnitFam F) (anchor Nm : ℕ) (hNm0 : 0 < Nm)
    (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (c : fam.Cls)
    (hNm : ∀ f, Nm ≤ (fam.U f).h) (hM : UnitMatches C fam anchor) (hc : fam.ValidCls anchor c)
    (b : PriceTreeReplay.MenuAction C.g C.tree) :
    (meanProf fam sel c b).length = C.g.sizes.length ∧
    (∀ r ∈ meanProf fam sel c b, 0 ≤ r ∧ r ≤ 1) ∧
    List.Forall₂ (fun (s : ℚ) (r : ℝ) => r ≤ s+1/Nm) C.g.sizes (meanProf fam sel c b) := by
  have hL : fam.L+1 = C.g.sizes.length := hM.1
  have hNr : (0:ℝ) < Nm := by exact_mod_cast hNm0
  have hh (f) : (0:ℝ) < (fam.U f).h := by exact_mod_cast hNm0.trans_le (hNm f)
  have hterm0 (f) (d : Fin (fam.L+1)) : 0 ≤ ((c f d : ℕ) : ℝ)/(fam.U f).h := by positivity
  have hterm1 (f) (d : Fin (fam.L+1)) : ((c f d : ℕ) : ℝ)/(fam.U f).h ≤ 1 := by
    rw [div_le_one (hh f)]
    have h1 : ((c f d : ℕ)) ≤ (fam.U f).shellSize (fam.sh f d) := hc.2 f (fam.sh f d)
    have h2 := mixPolicy_shellSize_le (fam.U f) (fam.sh f d)
    exact_mod_cast h1.trans h2
  have hterm2 (f) (j : Fin C.g.sizes.length) :
      ((c f (Fin.cast hL.symm j) : ℕ) : ℝ)/(fam.U f).h ≤ (C.g.sizes.get j : ℝ)+1/Nm := by
    have h1 : ((c f (Fin.cast hL.symm j) : ℕ)) ≤
        (fam.U f).shellSize (fam.sh f (Fin.cast hL.symm j)) := hc.2 f (fam.sh f (Fin.cast hL.symm j))
    have h1' : ((c f (Fin.cast hL.symm j) : ℕ) : ℝ) ≤
        (fam.U f).shellSize (fam.sh f (Fin.cast hL.symm j)) := by exact_mod_cast h1
    have h2 : ((fam.U f).shellSize (fam.sh f (Fin.cast hL.symm j)) : ℝ) ≤
        (C.g.sizes.get j : ℝ)*(fam.U f).h+1 := mixPolicy_shellSize_cap C fam anchor hM f j
    have h3 : (1:ℝ) ≤ 1/Nm*(fam.U f).h := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hNr, one_mul]
      exact_mod_cast hNm f
    rw [div_le_iff₀ (hh f), add_mul]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simp [meanProf, hL]
  · intro r hr
    obtain ⟨d, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨div_nonneg (Finset.sum_nonneg fun f _ => hterm0 f d) (Nat.cast_nonneg _),
      menu_avg_le _ _ 1 zero_le_one fun f _ => hterm1 f d⟩
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [meanProf, hL], fun i h1 h2 => ?_⟩
    simp only [meanProf, List.get_ofFn]
    refine menu_avg_le _ _ _ (by have := C.nonneg ⟨i, h1⟩; positivity) fun f _ => ?_
    exact hterm2 f ⟨i, h1⟩

/-- Every group of an action at a mean profile is at least `-κ`. -/
theorem menu_group_ge (C : MixCert) (Nm : ℕ) (hNm0 : 0 < Nm) (act : PriceTreeReplay.Action)
    (hown : ∀ u ∈ act.owners, 0 ≤ u ∧ u ≤ 1) (p : List ℝ) (hlen : p.length = C.g.sizes.length)
    (hp : ∀ r ∈ p, 0 ≤ r ∧ r ≤ 1)
    (hcap : List.Forall₂ (fun (s : ℚ) (r : ℝ) => r ≤ s+1/Nm) C.g.sizes p) :
    -menuKappa C Nm ≤ (Mix.actionRates C.g act p).group := by
  have hNr : (0:ℝ) < Nm := by exact_mod_cast hNm0
  have hu : ∀ q ∈ (List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length 1).zip
      (List.replicate act.depth (0:ℚ) ++ act.owners), (0 ≤ q.1 ∧ q.1 ≤ 1) ∧ (0 ≤ q.2 ∧ q.2 ≤ 1) := by
    intro q hq
    obtain ⟨h1, h2⟩ := List.of_mem_zip hq
    refine ⟨?_, ?_⟩
    · rcases List.mem_append.mp h1 with h | h <;> rw [List.eq_of_mem_replicate h] <;> norm_num
    · rcases List.mem_append.mp h2 with h | h
      · rw [List.eq_of_mem_replicate h]; norm_num
      · exact hown _ h
  have hmu : ((List.replicate act.depth (0:ℚ) ++ List.replicate act.owners.length 1).zip
      (List.replicate act.depth (0:ℚ) ++ act.owners)).map Prod.snd =
      List.replicate act.depth (0:ℚ) ++ act.owners := List.map_snd_zip (by simp)
  have hX := Mix.menu_x_bounds _ p (fun q h => (hu q h).1) hp
  have hW := Mix.menu_w_bound (1/Nm) (by positivity) C.g.sizes _ p (fun q h => (hu q h).2) hcap
  rw [hmu, hlen] at hW
  rw [hlen] at hX
  have hc1 : (1:ℝ) ≤ C.g.c := by exact_mod_cast C.hc
  have hX0 : 0 ≤ Mix.mixProfileDot ((List.replicate act.depth (0:ℚ) ++
      List.replicate act.owners.length 1).zip (List.replicate act.depth (0:ℚ) ++ act.owners))
      Prod.fst p := hX.1
  have hX1 : Mix.mixProfileDot ((List.replicate act.depth (0:ℚ) ++
      List.replicate act.owners.length 1).zip (List.replicate act.depth (0:ℚ) ++ act.owners))
      Prod.fst p ≤ C.g.sizes.length := hX.2
  have hW' : -((C.g.sizes.length : ℝ)*(1/Nm)) ≤
      ((Mix.mixDot C.g.sizes (List.replicate act.depth (0:ℚ) ++ act.owners) : ℚ) : ℝ) -
      Mix.mixProfileDot ((List.replicate act.depth (0:ℚ) ++
        List.replicate act.owners.length 1).zip (List.replicate act.depth (0:ℚ) ++ act.owners))
        Prod.snd p := hW
  have hκ : menuKappa C Nm = 2*(((C.g.sizes.length : ℝ)/Nm)*(1+((C.g.c : ℝ)-1+C.g.sizes.length))+
      2*Real.sqrt ((C.g.sizes.length : ℝ)/Nm)) := rfl
  rw [hκ]
  refine Mix.menu_entropy_ge _ _ ((C.g.sizes.length : ℝ)/Nm) ((C.g.c : ℝ)-1+C.g.sizes.length)
    ?_ ?_ (by positivity) ?_
  · show 0 ≤ (C.g.c : ℝ)-1+Mix.mixProfileDot ((List.replicate act.depth (0:ℚ) ++
      List.replicate act.owners.length 1).zip (List.replicate act.depth (0:ℚ) ++ act.owners))
      Prod.fst p
    linarith
  · show (C.g.c : ℝ)-1+Mix.mixProfileDot ((List.replicate act.depth (0:ℚ) ++
      List.replicate act.owners.length 1).zip (List.replicate act.depth (0:ℚ) ++ act.owners))
      Prod.fst p ≤ _
    linarith
  · show _ ≤ ((Mix.mixDot C.g.sizes (List.replicate act.depth (0:ℚ) ++ act.owners) : ℚ) : ℝ) -
      Mix.mixProfileDot ((List.replicate act.depth (0:ℚ) ++
        List.replicate act.owners.length 1).zip (List.replicate act.depth (0:ℚ) ++ act.owners))
        Prod.snd p
    rw [div_eq_mul_one_div]; linarith

theorem menuKappa_nonneg (C : MixCert) (Nm : ℕ) : 0 ≤ menuKappa C Nm := by
  have hc1 : (1:ℝ) ≤ C.g.c := by exact_mod_cast C.hc
  have : 0 ≤ 1+((C.g.c : ℝ)-1+C.g.sizes.length) := by positivity
  show 0 ≤ 2*(((C.g.sizes.length : ℝ)/Nm)*(1+((C.g.c : ℝ)-1+C.g.sizes.length))+
      2*Real.sqrt ((C.g.sizes.length : ℝ)/Nm))
  positivity

/-- **Class facts.** The clamped sums of an actual good class. -/
theorem menu_class_concrete (C : MixCert) {F : ℕ} (fam : Mix.UnitFam F) (anchor Nm : ℕ)
    (hNm0 : 0 < Nm) (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (c : fam.Cls) (ε : ℝ)
    (hNm : ∀ f, Nm ≤ (fam.U f).h) (hM : UnitMatches C fam anchor) (hc : fam.ValidCls anchor c)
    (hgood : PolicyGood C fam sel c ε) :
    ∃ S1 S2 S3 : ℝ, 0 ≤ (classRate C fam sel c).Z ∧ 0 ≤ S1 ∧ 0 ≤ S2 ∧
      (classRate C fam sel c).Z ≤ S3 ∧
      (classRate C fam sel c).table+S1 ≤
        savedHighProductStartupBudget+ε+(1/4+(C.g.xi : ℝ))*menuKappa C Nm ∧
      (classRate C fam sel c).route+S2 ≤
        savedHighSparseReadBudget+ε+(5/4+(C.g.xi : ℝ))*menuKappa C Nm ∧
      S3 ≤ menuBk+ε+menuKmax C*menuKappa C Nm ∧
      (0 < (classRate C fam sel c).Z →
        ((classRate C fam sel c).a, (classRate C fam sel c).k) ∈ Mix.ShapeDom ∧
        (classRate C fam sel c).k+1+Mix.mixPhi (classRate C fam sel c).a (classRate C fam sel c).k+
          (C.g.xi : ℝ) ≤ (classRate C fam sel c).W ∧
        S1 = ((classRate C fam sel c).W-(classRate C fam sel c).k-1)*(classRate C fam sel c).Z ∧
        S2 = ((classRate C fam sel c).W-(classRate C fam sel c).k-(classRate C fam sel c).a)*
          (classRate C fam sel c).Z ∧
        S3 = (classRate C fam sel c).k*(classRate C fam sel c).Z ∧
        menuAmin C ≤ (classRate C fam sel c).a ∧ (classRate C fam sel c).k ≤ menuKmax C) := by
  obtain ⟨hBt, hBq, hBk⟩ := menu_budgets_nonneg
  have hξ : (0:ℝ) ≤ C.g.xi := by exact_mod_cast C.hxi
  have hlam (b : PriceTreeReplay.MenuAction C.g C.tree) : 0 ≤ partWeight sel b :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hΛ : ∑ b, partWeight sel b ≤ 1 := by
    unfold partWeight
    rw [← Finset.sum_div, ← Nat.cast_sum]
    have h := (Finset.card_eq_sum_card_fiberwise (f := sel) (s := Finset.univ)
      (t := Finset.univ) (fun x _ => Finset.mem_univ (sel x))).symm
    rw [Finset.card_univ, Fintype.card_fin] at h
    have h' : (∑ b, (Finset.univ.filter fun f => sel f = b).card) = F := by
      convert h
    rw [h']
    exact div_self_le_one _
  have hdom (b : PriceTreeReplay.MenuAction C.g C.tree) :
      ((b.action.a : ℝ), (b.action.k : ℝ)) ∈ Mix.ShapeDom := by
    obtain ⟨h1, h2, h3, -⟩ := C.hshape b
    exact ⟨(by exact_mod_cast h1 : (0:ℝ) < b.action.a), (by exact_mod_cast h2 : (b.action.a:ℝ) ≤ 1),
      (by exact_mod_cast h3 : (1:ℝ) ≤ b.action.k)⟩
  have hW (b : PriceTreeReplay.MenuAction C.g C.tree) :
      (((Mix.actionRates C.g b.action (meanProf fam sel c b)).W : ℚ) : ℝ) =
        matrixCurve (b.action.a : ℝ) 1 (b.action.k : ℝ)+(C.g.xi : ℝ) := by
    obtain ⟨h1, -, h3, -⟩ := C.hshape b
    show (((Mix.mixOmega b.action.a b.action.k+C.g.xi : ℚ)) : ℝ) = _
    push_cast
    rw [Mix.mixOmega_eq_matrixCurve_done _ _ h1 (by linarith)]
  have hz (b : PriceTreeReplay.MenuAction C.g C.tree) :
      -menuKappa C Nm ≤ (Mix.actionRates C.g b.action (meanProf fam sel c b)).group := by
    obtain ⟨hl, hp, hcap⟩ := menu_profile C fam anchor Nm hNm0 sel c hNm hM hc b
    exact menu_group_ge C Nm hNm0 b.action (C.hshape b).2.2.2 _ hl hp hcap
  have G (i : Fin 3) := hgood i
  have G0 : ∑ b, partWeight sel b*(((Mix.actionRates C.g b.action (meanProf fam sel c b)).table+
      ((((Mix.actionRates C.g b.action (meanProf fam sel c b)).W : ℚ) : ℝ)-(b.action.k : ℝ)-1)*
        (Mix.actionRates C.g b.action (meanProf fam sel c b)).group)-
      savedHighProductStartupBudget) ≤ ε := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) (G 0)
    rw [(menu_excess C.g C.hbudgets (meanProf fam sel c b) b.action).1]
  have G1 : ∑ b, partWeight sel b*(((Mix.actionRates C.g b.action (meanProf fam sel c b)).route+
      ((((Mix.actionRates C.g b.action (meanProf fam sel c b)).W : ℚ) : ℝ)-(b.action.k : ℝ)-
        (b.action.a : ℝ))*(Mix.actionRates C.g b.action (meanProf fam sel c b)).group)-
      savedHighSparseReadBudget) ≤ ε := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) (G 1)
    rw [(menu_excess C.g C.hbudgets (meanProf fam sel c b) b.action).2.1]
  have G2 : ∑ b, partWeight sel b*((b.action.k : ℝ)*
      (Mix.actionRates C.g b.action (meanProf fam sel c b)).group-menuBk) ≤ ε := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) (G 2)
    rw [(menu_excess C.g C.hbudgets (meanProf fam sel c b) b.action).2.2]
  have A := Mix.menu_class_abstract (partWeight sel)
    (fun b => (Mix.actionRates C.g b.action (meanProf fam sel c b)).group)
    (fun b => (Mix.actionRates C.g b.action (meanProf fam sel c b)).table)
    (fun b => (Mix.actionRates C.g b.action (meanProf fam sel c b)).route)
    (fun b => (b.action.a : ℝ)) (fun b => (b.action.k : ℝ))
    (fun b => (((Mix.actionRates C.g b.action (meanProf fam sel c b)).W : ℚ) : ℝ))
    (C.g.xi : ℝ) (menuKappa C Nm) ε savedHighProductStartupBudget savedHighSparseReadBudget menuBk
    (menuKmax C) (menuAmin C) hlam hΛ hBt hBq hBk hξ (menuKappa_nonneg C Nm) (menuKmax_spec C).1
    hdom hW (menuKmax_spec C).2 (menuAmin_spec C).2 hz G0 G1 G2
  dsimp only at A
  exact ⟨_, _, _, A⟩

end
end APSPResearch.Frontier

#print axioms APSPResearch.Frontier.menu_excess
#print axioms APSPResearch.Frontier.menu_budgets_nonneg
#print axioms APSPResearch.Frontier.menu_profile
#print axioms APSPResearch.Frontier.menu_group_ge
#print axioms APSPResearch.Frontier.menu_class_concrete


end

/-! ### merged from `FrontierH2_Mix_Menu` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_menu`: the honest finite menu

The menu is a grid of entries with mesh `1/N`:
* row exponent `a = i/N ∈ (0,1]`, rounded down;
* inner exponent `b = j/N ≥ 1`, rounded up;
* key exponent `Z = l/N`, rounded up from `Z+2ε`.

Each entry carries the tile of `Mix.mixTile_exists` at `(a,b)` with exponent
`W = curve(a,1,b)+ε`. Its table and route reserves are the budgets minus the tile costs.
All entries share the column exponent `U = (1-b₀)/(2b₀) - 1/10^11` (the dictionary cap).

A good class lies in `ShapeDom` above the curve by Jensen (`menu_class_concrete`), and the
curve excess `φ` is monotone. So the rounded entry dominates the class, up to `O(1/N+ε)`
plus the negativity allowance `κ(Nm)`, which `Nm` makes small.
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate
open scoped BigOperators
open Classical
noncomputable section

/-- The common column exponent: the dictionary cap `(1-b)/(2b) - 1/10^11`. -/
def menuCap : ℝ := (1-fullFoldWitnessBlockExponent)/(2*fullFoldWitnessBlockExponent)-1/10^11

theorem menu_cap_gap : menuBk+1/10^10 ≤ menuCap := by
  have e : (Mix.savedMixBudgets[2]?.getD 0 : ℚ) =
      (1-4460277595135337/10^17-3/10^10)/(2*(4460277595135337/10^17)) := by
    decide +kernel
  unfold menuBk menuCap fullFoldWitnessBlockExponent
  rw [e]
  push_cast
  norm_num

/-- `κ(Nm) → 0`. -/
theorem menuKappa_small (C : MixCert) (κ0 : ℝ) (hκ0 : 0 < κ0) :
    ∃ Nm : ℕ, 0 < Nm ∧ menuKappa C Nm ≤ κ0 := by
  have hc1 : (1:ℝ) ≤ C.g.c := by exact_mod_cast C.hc
  set Mx : ℝ := (C.g.c : ℝ)-1+C.g.sizes.length with hMx
  have hMx0 : 0 ≤ Mx := by positivity
  set q : ℝ := min 1 (κ0/(2*(3+Mx))) with hq
  have hq0 : 0 < q := lt_min one_pos (by positivity)
  have hq1 : q ≤ 1 := min_le_left _ _
  have hqk : q ≤ κ0/(2*(3+Mx)) := min_le_right _ _
  set ℓ : ℝ := (C.g.sizes.length : ℝ)
  refine ⟨⌈ℓ/q^2⌉₊+1, Nat.succ_pos _, ?_⟩
  have hNr : (0:ℝ) < ((⌈ℓ/q^2⌉₊+1 : ℕ) : ℝ) := by positivity
  have hℓ : 0 ≤ ℓ := Nat.cast_nonneg _
  have hτ : ℓ/((⌈ℓ/q^2⌉₊+1 : ℕ) : ℝ) ≤ q^2 := by
    rw [div_le_iff₀ hNr]
    have h1 : ℓ/q^2 ≤ ⌈ℓ/q^2⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at h1
    push_cast
    nlinarith [sq_nonneg q]
  have hτ0 : 0 ≤ ℓ/((⌈ℓ/q^2⌉₊+1 : ℕ) : ℝ) := by positivity
  have hsq : Real.sqrt (ℓ/((⌈ℓ/q^2⌉₊+1 : ℕ) : ℝ)) ≤ q := by
    calc _ ≤ Real.sqrt (q^2) := Real.sqrt_le_sqrt hτ
      _ = q := Real.sqrt_sq hq0.le
  have hτq : ℓ/((⌈ℓ/q^2⌉₊+1 : ℕ) : ℝ) ≤ q := hτ.trans (by nlinarith)
  show 2*((ℓ/((⌈ℓ/q^2⌉₊+1 : ℕ) : ℝ))*(1+Mx)+2*Real.sqrt (ℓ/((⌈ℓ/q^2⌉₊+1 : ℕ) : ℝ))) ≤ κ0
  have h1 : (ℓ/((⌈ℓ/q^2⌉₊+1 : ℕ) : ℝ))*(1+Mx) ≤ q*(1+Mx) :=
    mul_le_mul_of_nonneg_right hτq (by positivity)
  have h2 : q*(2*(3+Mx)) ≤ κ0 := by
    rwa [le_div_iff₀ (by positivity)] at hqk
  nlinarith

/-! ### Grid points and tiles -/

def menuA (N i : ℕ) : ℚ := ((max 1 (min i N) : ℕ) : ℚ)/N
def menuB (N j : ℕ) : ℚ := ((max N j : ℕ) : ℚ)/N

theorem menuA_pos {N : ℕ} (hN : 0 < N) (i : ℕ) : 0 < menuA N i := by
  unfold menuA
  have : (0:ℚ) < ((max 1 (min i N) : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < max 1 (min i N))
  positivity

theorem menuA_le_one {N : ℕ} (hN : 0 < N) (i : ℕ) : menuA N i ≤ 1 := by
  unfold menuA
  rw [div_le_one (by exact_mod_cast hN)]
  exact_mod_cast (by omega : max 1 (min i N) ≤ N)

theorem menuB_ge_one {N : ℕ} (hN : 0 < N) (j : ℕ) : 1 ≤ menuB N j := by
  unfold menuB
  rw [le_div_iff₀ (by exact_mod_cast hN), one_mul]
  exact_mod_cast (le_max_left N j)

theorem menu_shape {N : ℕ} (hN : 0 < N) (i j : ℕ) :
    (((menuA N i : ℚ) : ℝ), ((menuB N j : ℚ) : ℝ)) ∈ Mix.ShapeDom :=
  ⟨(by exact_mod_cast menuA_pos hN i : (0:ℝ) < (menuA N i : ℚ)),
    (by exact_mod_cast menuA_le_one hN i : ((menuA N i : ℚ) : ℝ) ≤ 1),
    (by exact_mod_cast menuB_ge_one hN j : (1:ℝ) ≤ (menuB N j : ℚ))⟩

theorem menuB_pos {N : ℕ} (hN : 0 < N) (j : ℕ) : 0 < menuB N j :=
  lt_of_lt_of_le one_pos (menuB_ge_one hN j)

/-- The tile of grid point `(i,j)`. -/
def menuTile {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) (i j : ℕ) : SelectorArenaMenuAction :=
  Classical.choose (Mix.mixTile_exists (menuA N i) (menuB N j) (menuA_pos hN i) (menuB_pos hN j)
    _ le_rfl ε hε).2.2

theorem menuTile_spec {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) (i j : ℕ) :
    let t := menuTile hN ε hε i j
    1 < t.inner ∧
    (t.rank : ℝ) ≤ (t.inner : ℝ)^(matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ)+ε) ∧
    t.rows*t.inner ≤ t.rank ∧ t.inner*t.cols ≤ t.rank ∧ t.rows*t.cols ≤ t.rank ∧
    (t.rows : ℝ) = (t.inner : ℝ)^((menuA N i : ℚ) : ℝ) ∧
    (t.cols : ℝ) = (t.inner : ℝ)^((menuB N j : ℚ) : ℝ) := by
  intro t
  have H := Mix.mixTile_exists (menuA N i) (menuB N j) (menuA_pos hN i) (menuB_pos hN j)
    _ le_rfl ε hε
  have hR : (SelectorCurveShape.ofRational (menuA N i) (menuB N j)
      (matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ))).Realizes ε t :=
    Classical.choose_spec H.2.2
  obtain ⟨hr, hc, -⟩ := H
  have hi : 0 < (SelectorCurveShape.ofRational (menuA N i) (menuB N j)
      (matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ))).inner :=
    Nat.mul_pos (menuA N i).den_pos (menuB N j).den_pos
  have hi' : (0:ℝ) < (SelectorCurveShape.ofRational (menuA N i) (menuB N j)
      (matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ))).inner := by exact_mod_cast hi
  obtain ⟨h1, h2, h3⟩ := SelectorCurveShape.Realizes.dims_rpow hR hi
  obtain ⟨n, hn, -, -, -, hrank, hl, hm, ho⟩ := hR
  refine ⟨h1, hrank, hl, hm, ho, ?_, ?_⟩
  · rw [h2, hr, mul_div_assoc, div_self hi'.ne', mul_one]
  · rw [h3, hc, mul_div_assoc, div_self hi'.ne', mul_one]

theorem menu_grid_facts {N : ℕ} (hN : 0 < N) (ε : ℝ) (_hε : 0 < ε) (i j : ℕ) :
    (0:ℝ) < (menuA N i : ℚ) ∧ ((menuA N i : ℚ) : ℝ) ≤ 1 ∧ (1:ℝ) ≤ (menuB N j : ℚ) ∧
    0 ≤ Mix.mixPhi (menuA N i : ℚ) (menuB N j : ℚ) ∧
    Mix.mixPhi (menuA N i : ℚ) (menuB N j : ℚ) ≤ 1/4 ∧
    matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ)+ε-(menuB N j : ℚ)-1 =
      Mix.mixPhi (menuA N i : ℚ) (menuB N j : ℚ)+ε ∧
    matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ)+ε-(menuB N j : ℚ)-(menuA N i : ℚ) =
      1-(menuA N i : ℚ)+Mix.mixPhi (menuA N i : ℚ) (menuB N j : ℚ)+ε := by
  obtain ⟨h0, h1, h2⟩ := menu_shape hN i j
  have e := Mix.menu_curve_eq _ _ (menu_shape hN i j)
  refine ⟨h0, h1, h2, Mix.mixPhi_nonneg _ _ h0 h2, Mix.mixPhi_le _ _ h0 h1 h2, ?_, ?_⟩ <;>
    rw [e] <;> ring

/-- The key exponent of grid point `(i,j,l)`, gated so that every entry's column range fits
the cap (`H2MMenu.hZb`); dominating entries are never gated. -/
def menuZ (N : ℕ) (ε : ℝ) (j l : ℕ) : ℝ :=
  if (l : ℝ)/N*((menuB N j : ℚ) : ℝ)+2*ε ≤ menuCap then (l : ℝ)/N else 0

theorem menuZ_nonneg (N : ℕ) (ε : ℝ) (j l : ℕ) : 0 ≤ menuZ N ε j l := by
  unfold menuZ; split_ifs <;> positivity

/-- Entry and tile at grid point `(i,j,l)`. -/
def menuCell (Cs : ℝ) (hCs : 0 ≤ Cs) {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) (i j l : ℕ) :
    H2MRate × SelectorArenaMenuAction :=
  ({ base :=
      { i := (menuTile hN ε hε i j).rows, k := (menuTile hN ε hε i j).inner,
        j := (menuTile hN ε hε i j).cols, rank := (menuTile hN ε hε i j).rank,
        a := (menuA N i : ℚ), b := (menuB N j : ℚ),
        W := matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ)+ε,
        Z := menuZ N ε j l,
        B := savedHighProductStartupBudget-menuZ N ε j l*
          (matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ)+ε-(menuB N j : ℚ)-1)-menuCap,
        R := savedHighSparseReadBudget-menuZ N ε j l*
          (matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ)+ε-(menuB N j : ℚ)-
            (menuA N i : ℚ))-menuCap,
        U := menuCap, δ := 1/10^11, Cs := Cs, rate := savedHighSparseReadBudget, rowC := 0, N := 0,
        hk := (menuTile_spec hN ε hε i j).1
        hZ := menuZ_nonneg N ε j l
        hδ := by norm_num
        hδcap := by norm_num
        ha := (menu_grid_facts hN ε hε i j).1.le
        hb := by linarith [(menu_grid_facts hN ε hε i j).2.2.1]
        hW := by
          obtain ⟨h0, -, h2, h3, -, h5, -⟩ := menu_grid_facts hN ε hε i j
          linarith
        hs := by
          obtain ⟨-, -, -, h3, -, h5, -⟩ := menu_grid_facts hN ε hε i j
          rw [h5]; linarith
        hr := by
          obtain ⟨-, h1, -, h3, -, -, h6⟩ := menu_grid_facts hN ε hε i j
          rw [h6]; linarith
        hLeft := (menuTile_spec hN ε hε i j).2.2.1
        hRight := (menuTile_spec hN ε hε i j).2.2.2.1
        hOut := (menuTile_spec hN ε hε i j).2.2.2.2.1
        hRank := (menuTile_spec hN ε hε i j).2.1
        hCs := hCs
        hRowC := le_rfl
        hRate := le_rfl
        hStartPos := by linarith [menu_budgets_nonneg.1]
        hReadPos := by linarith [menu_budgets_nonneg.2.1]
        hStart := by linarith
        hRead := by linarith }
     σ := 1/10^11, hσ := by norm_num, hcap := by norm_num }, menuTile hN ε hε i j)

theorem menuCell_dom (Cs : ℝ) (hCs : 0 ≤ Cs) {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε)
    (i j l : ℕ) :
    (menuCell Cs hCs hN ε hε i j l).1.base.Z = menuZ N ε j l ∧
    (menuCell Cs hCs hN ε hε i j l).1.base.b = (menuB N j : ℚ) ∧
    menuCap+(menuCell Cs hCs hN ε hε i j l).1.base.B+(menuCell Cs hCs hN ε hε i j l).1.σ =
      savedHighProductStartupBudget-menuZ N ε j l*(Mix.mixPhi (menuA N i : ℚ) (menuB N j : ℚ)+ε)+
        1/10^11 ∧
    menuCap+(menuCell Cs hCs hN ε hε i j l).1.base.R+(menuCell Cs hCs hN ε hε i j l).1.σ =
      savedHighSparseReadBudget-menuZ N ε j l*
        (1-(menuA N i : ℚ)+Mix.mixPhi (menuA N i : ℚ) (menuB N j : ℚ)+ε)+1/10^11 := by
  obtain ⟨-, -, -, -, -, h5, h6⟩ := menu_grid_facts hN ε hε i j
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show menuCap+(savedHighProductStartupBudget-menuZ N ε j l*
      (matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ)+ε-(menuB N j : ℚ)-1)-menuCap)+
      1/10^11 = _
    rw [h5]; ring
  · show menuCap+(savedHighSparseReadBudget-menuZ N ε j l*
      (matrixCurve ((menuA N i : ℚ) : ℝ) 1 ((menuB N j : ℚ) : ℝ)+ε-(menuB N j : ℚ)-
        (menuA N i : ℚ))-menuCap)+1/10^11 = _
    rw [h6]; ring

/-! ### The grid as a list -/

def menuIdx (N J i j l : ℕ) : ℕ := i+(N+1)*(j+(J+1)*l)

theorem menuIdx_dec (N J i j l : ℕ) (hi : i ≤ N) (hj : j ≤ J) :
    menuIdx N J i j l % (N+1) = i ∧ (menuIdx N J i j l/(N+1)) % (J+1) = j ∧
      menuIdx N J i j l/(N+1)/(J+1) = l := by
  unfold menuIdx
  have h1 : (i+(N+1)*(j+(J+1)*l))/(N+1) = j+(J+1)*l := by
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos N), Nat.div_eq_of_lt (by omega), zero_add]
  have h2 : (j+(J+1)*l)/(J+1) = l := by
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos J), Nat.div_eq_of_lt (by omega), zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [h1, h2]

theorem menuIdx_lt (N J L i j l : ℕ) (hi : i ≤ N) (hj : j ≤ J) (hl : l ≤ L) :
    menuIdx N J i j l < (N+1)*((J+1)*(L+1)) := by
  unfold menuIdx
  have hl' : (J+1)*l ≤ (J+1)*L := Nat.mul_le_mul_left _ hl
  have h1 : j+(J+1)*l+1 ≤ (J+1)*(L+1) := by rw [Nat.mul_succ]; omega
  have hm : (N+1)*(j+(J+1)*l+1) ≤ (N+1)*((J+1)*(L+1)) := Nat.mul_le_mul_left _ h1
  rw [Nat.mul_succ] at hm
  omega

def menuCells (Cs : ℝ) (hCs : 0 ≤ Cs) {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) (J L : ℕ) :
    List (H2MRate × SelectorArenaMenuAction) :=
  List.ofFn fun x : Fin ((N+1)*((J+1)*(L+1))) =>
    menuCell Cs hCs hN ε hε (x.1 % (N+1)) ((x.1/(N+1)) % (J+1)) (x.1/(N+1)/(J+1))

theorem menuCap_pos : 0 < menuCap :=
  lt_of_lt_of_le (by linarith [menu_budgets_nonneg.2.2] : (0:ℝ) < menuBk+1/10^10) menu_cap_gap

theorem menuZ_mul_lt {N : ℕ} (ε : ℝ) (hε : 0 < ε) (j l : ℕ) :
    menuZ N ε j l*((menuB N j : ℚ) : ℝ) < menuCap := by
  unfold menuZ
  split_ifs with h
  · linarith
  · simpa using menuCap_pos

/-- The menu. -/
def menuMenu (Cs : ℝ) (hCs : 0 ≤ Cs) {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1/10^12) (J L : ℕ) : H2MMenu where
  entries := (menuCells Cs hCs hN ε hε J L).map Prod.fst
  U := menuCap
  N := 0
  rate := savedHighSparseReadBudget+4*ε
  rowC := 1
  hU := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hx
    rfl
  hRate := by linarith
  hReserve := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hx
    show (1:ℝ)/10^11+2*(1/10^11)+(savedHighSparseReadBudget+4*ε-savedHighSparseReadBudget) ≤ 1/10^10
    norm_num
    linarith
  hRowC := one_pos
  tiles := (menuCells Cs hCs hN ε hε J L).map Prod.snd
  hTiles := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro x hx
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hx
    obtain ⟨-, -, -, -, -, h6, h7⟩ := menuTile_spec hN ε hε ((y : ℕ) % (N+1)) ((y/(N+1)) % (J+1))
    exact ⟨rfl, rfl, rfl, rfl, h6, h7⟩
  hUcap := le_rfl
  hZb := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hx
    exact menuZ_mul_lt ε hε _ _
  hJunk := by
    intro h
    simp only [List.get_eq_getElem, List.getElem_map, menuCells, List.getElem_ofFn,
      Nat.zero_mod, Nat.zero_div]
    rw [(menuCell_dom Cs hCs hN ε hε 0 0 0).2.2.1]
    have hz : menuZ N ε 0 0 = 0 := by unfold menuZ; split_ifs <;> simp
    rw [hz]
    have := menu_budgets_nonneg.1
    norm_num
    linarith
  hNonempty := by
    intro h
    have := congrArg List.length h
    simp [menuCells] at this
  hδmin := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hx
    show (1:ℝ)/10^11 ≤ 1/10^11
    exact le_rfl

theorem menuMenu_length (Cs : ℝ) (hCs : 0 ≤ Cs) {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1/10^12) (J L : ℕ) :
    (menuMenu Cs hCs hN ε hε hε1 J L).entries.length = (N+1)*((J+1)*(L+1)) := by
  simp only [menuMenu, menuCells, List.length_map, List.length_ofFn]

theorem menuMenu_get (Cs : ℝ) (hCs : 0 ≤ Cs) {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1/10^12) (J L n : ℕ) (h : n < (menuMenu Cs hCs hN ε hε hε1 J L).entries.length) :
    (menuMenu Cs hCs hN ε hε hε1 J L).entries.get ⟨n, h⟩ =
      (menuCell Cs hCs hN ε hε (n % (N+1)) ((n/(N+1)) % (J+1)) (n/(N+1)/(J+1))).1 := by
  simp only [menuMenu, menuCells, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]

/-- The entry index of a class: grid point below `a`, above `k`, above `Z+2ε`. -/
def menuEntryOf (N J L : ℕ) (ε : ℝ) (r : ClassRate) : ℕ :=
  menuIdx N J (min (if 0 < r.Z then ⌊r.a*N⌋₊ else N) N)
    (min (if 0 < r.Z then ⌈r.k*N⌉₊ else N) J) (min ⌈(r.Z+2*ε)*N⌉₊ L)

/-- The real arithmetic of domination. -/
theorem menu_dom_core (Z table route S1 S2 S3 ae be φe Ze ε ν Zmax kmax Bt Bq Bk σ cap : ℝ)
    (hZ0 : 0 ≤ Z) (hS2 : 0 ≤ S2)
    (hT : table+S1 ≤ Bt+2*ε) (hR : route+S2 ≤ Bq+2*ε) (hK : S3 ≤ Bk+2*ε)
    (hZe1 : Z+2*ε ≤ Ze) (hZe2 : Ze ≤ Z+2*ε+ν) (hν0 : 0 ≤ ν) (hν : ν ≤ ε) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hφ0 : 0 ≤ φe) (hφ1 : φe ≤ 1/4) (ha0 : 0 < ae) (ha1 : ae ≤ 1) (hb1 : 1 ≤ be)
    (F4 : Z*φe ≤ S1) (F5 : Z*(1-ae+φe) ≤ S2+Z*ν) (F6 : Z*be ≤ S3+Z*ν) (F7 : be ≤ kmax+1)
    (F8 : Z ≤ Zmax) (hσ : (2*Zmax+11)*ε ≤ σ) (hcap : Bk+(Zmax+3*kmax+10)*ε ≤ cap) :
    Ze*(φe+ε)+table+2*ε ≤ Bt+σ ∧ Ze*(1-ae+φe+ε)+route+2*ε ≤ Bq+σ ∧ Ze*be+2*ε ≤ cap ∧
      route+2*ε ≤ Bq+4*ε := by
  have hd0 : 0 ≤ Ze-Z := by linarith
  have hd1 : Ze-Z ≤ 3*ε := by linarith
  have hZm : 0 ≤ Zmax := hZ0.trans F8
  have p1 : (Ze-Z)*(φe+ε) ≤ (3*ε)*(5/4) :=
    mul_le_mul hd1 (by linarith) (by linarith) (by linarith)
  have p2 : Z*ε ≤ Zmax*ε := mul_le_mul_of_nonneg_right F8 hε0.le
  have p3 : (Ze-Z)*(1-ae+φe+ε) ≤ (3*ε)*(9/4) :=
    mul_le_mul hd1 (by linarith) (by linarith) (by linarith)
  have p4 : Z*ν ≤ Zmax*ε := mul_le_mul F8 hν hν0 hZm
  have p5 : (Ze-Z)*be ≤ (3*ε)*(kmax+1) := mul_le_mul hd1 F7 (by linarith) (by linarith)
  have e1 : Ze*(φe+ε) = Z*φe+Z*ε+(Ze-Z)*(φe+ε) := by ring
  have e2 : Ze*(1-ae+φe+ε) = Z*(1-ae+φe)+Z*ε+(Ze-Z)*(1-ae+φe+ε) := by ring
  have e3 : Ze*be = Z*be+(Ze-Z)*be := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e2]; nlinarith
  · rw [e3]; nlinarith
  · linarith

/-- **Domination.** A class satisfying the class facts is dominated by its grid entry. -/
theorem menu_dominates (Cs : ℝ) (hCs : 0 ≤ Cs) {N : ℕ} (hN : 0 < N) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1/10^12) (kmax amin : ℝ) (hkm0 : 0 ≤ kmax)
    (hεs : ε*(2*(menuBk+2)+3*kmax+20) ≤ 1/10^12)
    (hNε : 1/(N : ℝ) ≤ ε) (hNa : 1/(N : ℝ) ≤ amin)
    (r : ClassRate) (S1 S2 S3 : ℝ) (hZ0 : 0 ≤ r.Z) (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2)
    (hZS3 : r.Z ≤ S3)
    (hT : r.table+S1 ≤ savedHighProductStartupBudget+2*ε)
    (hR : r.route+S2 ≤ savedHighSparseReadBudget+2*ε) (hK : S3 ≤ menuBk+2*ε)
    (hJ : 0 < r.Z → (r.a, r.k) ∈ Mix.ShapeDom ∧ r.k+1+Mix.mixPhi r.a r.k ≤ r.W ∧
      S1 = (r.W-r.k-1)*r.Z ∧ S2 = (r.W-r.k-r.a)*r.Z ∧ S3 = r.k*r.Z ∧ amin ≤ r.a ∧ r.k ≤ kmax) :
    ∃ h : menuEntryOf N (⌈kmax*N⌉₊+N) ⌈(menuBk+2+1)*N⌉₊ ε r <
        (menuMenu Cs hCs hN ε hε hε1 (⌈kmax*N⌉₊+N) ⌈(menuBk+2+1)*N⌉₊).entries.length,
      Dominates ε menuCap (savedHighSparseReadBudget+4*ε)
        ((menuMenu Cs hCs hN ε hε hε1 (⌈kmax*N⌉₊+N) ⌈(menuBk+2+1)*N⌉₊).entries.get ⟨_, h⟩) r := by
  set J := ⌈kmax*N⌉₊+N with hJdef
  set L := ⌈(menuBk+2+1)*N⌉₊ with hLdef
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hBk := menu_budgets_nonneg.2.2
  have hN1 : 1/(N : ℝ) ≤ 1 := hNε.trans (hε1.trans (by norm_num))
  -- the key index
  obtain ⟨l0, hl0⟩ : ∃ l0, l0 = ⌈(r.Z+2*ε)*N⌉₊ := ⟨_, rfl⟩
  have hx0 : 0 ≤ (r.Z+2*ε)*N := by positivity
  have hl0a : (r.Z+2*ε)*N ≤ l0 := hl0 ▸ Nat.le_ceil _
  have hl0b : (l0 : ℝ) < (r.Z+2*ε)*N+1 := hl0 ▸ Nat.ceil_lt_add_one hx0
  have hZmax : r.Z ≤ menuBk+2 := by linarith
  have hlL : l0 ≤ L := by
    rw [hl0, hLdef]
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) hNr.le)
  have hZe1 : r.Z+2*ε ≤ (l0 : ℝ)/N := by rw [le_div_iff₀ hNr]; linarith
  have hZe2 : (l0 : ℝ)/N ≤ r.Z+2*ε+1/N := by
    rw [div_le_iff₀ hNr, add_mul, one_div_mul_cancel hNr.ne']; linarith
  -- the shape indices
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 = (if 0 < r.Z then ⌊r.a*N⌋₊ else N) := ⟨_, rfl⟩
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 = (if 0 < r.Z then ⌈r.k*N⌉₊ else N) := ⟨_, rfl⟩
  obtain ⟨hiN, hjJ, F4, F5, F6, F7⟩ : i0 ≤ N ∧ j0 ≤ J ∧
      r.Z*Mix.mixPhi (menuA N i0 : ℚ) (menuB N j0 : ℚ) ≤ S1 ∧
      r.Z*(1-(menuA N i0 : ℚ)+Mix.mixPhi (menuA N i0 : ℚ) (menuB N j0 : ℚ)) ≤ S2+r.Z*(1/N) ∧
      r.Z*(menuB N j0 : ℚ) ≤ S3+r.Z*(1/N) ∧ ((menuB N j0 : ℚ) : ℝ) ≤ kmax+1 := by
    by_cases hpos : 0 < r.Z
    · simp only [hpos, ↓reduceIte] at hi0 hj0
      obtain ⟨⟨ha0, ha1, hk1⟩, hC, eS1, eS2, eS3, ham, hkm⟩ := hJ hpos
      have ha0' : (0:ℝ) < r.a := ha0
      have ha1' : r.a ≤ 1 := ha1
      have hk1' : (1:ℝ) ≤ r.k := hk1
      have haN0 : 0 ≤ r.a*N := by positivity
      have hkN0 : 0 ≤ r.k*N := by positivity
      have hf1 : (i0 : ℝ) ≤ r.a*N := hi0 ▸ Nat.floor_le haN0
      have hf2 : r.a*N < i0+1 := hi0 ▸ Nat.lt_floor_add_one _
      have hc1 : r.k*N ≤ j0 := hj0 ▸ Nat.le_ceil _
      have hc2 : (j0 : ℝ) < r.k*N+1 := hj0 ▸ Nat.ceil_lt_add_one hkN0
      have haN1 : 1 ≤ r.a*N := by
        have := hNa.trans ham
        rwa [div_le_iff₀ hNr] at this
      have hi1 : 1 ≤ i0 := by
        rw [hi0]; exact Nat.le_floor (by exact_mod_cast haN1)
      have hiN : i0 ≤ N := by
        have : (i0 : ℝ) ≤ N := hf1.trans (by nlinarith)
        exact_mod_cast this
      have hjN : N ≤ j0 := by
        have : (N : ℝ) ≤ j0 := (by nlinarith : (N : ℝ) ≤ r.k*N).trans hc1
        exact_mod_cast this
      have hjJ : j0 ≤ J := by
        have := Nat.ceil_mono (mul_le_mul_of_nonneg_right hkm hNr.le : r.k*N ≤ kmax*N)
        rw [hJdef, hj0]; omega
      have eA : ((menuA N i0 : ℚ) : ℝ) = (i0 : ℝ)/N := by
        unfold menuA; rw [show max 1 (min i0 N) = i0 by omega]; push_cast; rfl
      have eB : ((menuB N j0 : ℚ) : ℝ) = (j0 : ℝ)/N := by
        unfold menuB; rw [show max N j0 = j0 by omega]; push_cast; rfl
      have hae1 : (i0 : ℝ)/N ≤ r.a := by rw [div_le_iff₀ hNr]; linarith
      have hae2 : r.a ≤ (i0 : ℝ)/N+1/N := by
        rw [← add_div, le_div_iff₀ hNr]; linarith
      have hbe1 : r.k ≤ (j0 : ℝ)/N := by rw [le_div_iff₀ hNr]; linarith
      have hbe2 : (j0 : ℝ)/N ≤ r.k+1/N := by
        rw [div_le_iff₀ hNr, add_mul, one_div_mul_cancel hNr.ne']; linarith
      have hae0 : 0 < (i0 : ℝ)/N := by
        have : (1:ℝ) ≤ i0 := by exact_mod_cast hi1
        positivity
      have hφ : Mix.mixPhi ((i0 : ℝ)/N) ((j0 : ℝ)/N) ≤ Mix.mixPhi r.a r.k :=
        (Mix.mixPhi_mono_a _ _ _ hae0 hae1 (hk1'.trans hbe1)).trans
          (Mix.mixPhi_anti_k _ _ _ ha0' ha1' hk1' hbe1)
      rw [eA, eB]
      refine ⟨hiN, hjJ, ?_, ?_, ?_, by linarith⟩
      · rw [eS1, mul_comm _ r.Z]; exact mul_le_mul_of_nonneg_left (by linarith) hZ0
      · rw [eS2, mul_comm _ r.Z, ← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hZ0
      · rw [eS3, mul_comm _ r.Z, ← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hZ0
    · simp only [hpos, ↓reduceIte] at hi0 hj0
      have hZ : r.Z = 0 := le_antisymm (not_lt.1 hpos) hZ0
      have eB : ((menuB N j0 : ℚ) : ℝ) = 1 := by
        unfold menuB; rw [hj0, max_self]; push_cast; exact div_self hNr.ne'
      rw [hZ, eB]
      refine ⟨hi0.le, by rw [hj0, hJdef]; omega, by linarith, by linarith, by linarith, by linarith⟩
  have hidx : menuEntryOf N J L ε r = menuIdx N J i0 j0 l0 := by
    unfold menuEntryOf
    rw [← hi0, ← hj0, ← hl0, min_eq_left hiN, min_eq_left hjJ, min_eq_left hlL]
  have hlt : menuEntryOf N J L ε r < (menuMenu Cs hCs hN ε hε hε1 J L).entries.length := by
    rw [menuMenu_length, hidx]; exact menuIdx_lt N J L i0 j0 l0 hiN hjJ hlL
  refine ⟨hlt, ?_⟩
  rw [menuMenu_get]
  obtain ⟨d1, d2, d3⟩ := menuIdx_dec N J i0 j0 l0 hiN hjJ
  rw [hidx, d1, d2, d3]
  obtain ⟨eZ, eb, eB, eR⟩ := menuCell_dom Cs hCs hN ε hε i0 j0 l0
  obtain ⟨ha0', ha1', hb1', hφ0, hφ1, -, -⟩ := menu_grid_facts hN ε hε i0 j0
  have hkε := mul_nonneg hkm0 hε.le
  have hBε := mul_nonneg hBk hε.le
  have core := menu_dom_core r.Z r.table r.route S1 S2 S3 (menuA N i0 : ℚ) (menuB N j0 : ℚ)
    (Mix.mixPhi (menuA N i0 : ℚ) (menuB N j0 : ℚ)) ((l0 : ℝ)/N) ε (1/N) (menuBk+2) kmax
    savedHighProductStartupBudget savedHighSparseReadBudget menuBk (1/10^11) menuCap hZ0 hS2 hT hR
    hK hZe1 hZe2 (by positivity) hNε hε (hε1.trans (by norm_num)) hφ0 hφ1 ha0' ha1' hb1' F4 F5 F6
    F7 hZmax (by linarith only [hεs, hkε, hε.le]) (by linarith only [menu_cap_gap, hεs, hkε, hBε, hε.le])
  have hZg : menuZ N ε j0 l0 = (l0 : ℝ)/N := if_pos core.2.2.1
  rw [hZg] at eZ eB eR
  generalize (menuCell Cs hCs hN ε hε i0 j0 l0).1 = e at eZ eb eB eR ⊢
  unfold Dominates
  rw [eZ, eb]
  refine ⟨hZe1, ?_, ?_, ?_, core.2.2.2⟩
  · linarith only [core.1, eB]
  · linarith only [core.2.1, eR]
  · linarith only [core.2.2.1]

/-- **`h2Mix_menu`.** -/
theorem h2Mix_menu_done : type_of% @h2Mix_menu := by
  intro C Cp Cs hCp hCs
  obtain ⟨hBt, hBq, hBk⟩ := menu_budgets_nonneg
  have hξ : (0:ℝ) ≤ C.g.xi := by exact_mod_cast C.hxi
  obtain ⟨hkm0, -⟩ := menuKmax_spec C
  obtain ⟨ham0, -⟩ := menuAmin_spec C
  have hD0 : 0 < 2*(menuBk+2)+3*menuKmax C+20 := by positivity
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1/(10^12*(2*(menuBk+2)+3*menuKmax C+20)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  have hεD : ε*(2*(menuBk+2)+3*menuKmax C+20) = 1/10^12 := by
    rw [hεdef]; field_simp
  have hε1 : ε ≤ 1/10^12 := by nlinarith
  obtain ⟨Nm, hNm0, hκ⟩ := menuKappa_small C (ε/(2+(C.g.xi : ℝ)+menuKmax C)) (by positivity)
  have hκ0 := menuKappa_nonneg C Nm
  have hκ' : menuKappa C Nm*(2+(C.g.xi : ℝ)+menuKmax C) ≤ ε := by
    rwa [le_div_iff₀ (by positivity)] at hκ
  have hkκ := mul_nonneg hkm0 hκ0
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈1/ε+1/menuAmin C⌉₊+1 := ⟨_, rfl⟩
  have hN : 0 < N := by omega
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hNge : 1/ε+1/menuAmin C ≤ N := by
    have := Nat.le_ceil (1/ε+1/menuAmin C)
    rw [hNdef]; push_cast; linarith
  have hia := one_div_pos.2 ham0
  have hie := one_div_pos.2 hε0
  have hNε : 1/(N : ℝ) ≤ ε := by
    rw [div_le_iff₀ hNr]
    have h : 1/ε ≤ N := by linarith
    rw [div_le_iff₀ hε0] at h; linarith
  have hNa : 1/(N : ℝ) ≤ menuAmin C := by
    rw [div_le_iff₀ hNr]
    have h : 1/menuAmin C ≤ N := by linarith
    rw [div_le_iff₀ ham0] at h; linarith
  refine ⟨ε, hε0, menuMenu Cs hCs.le hN ε hε0 hε1 (⌈menuKmax C*N⌉₊+N) ⌈(menuBk+2+1)*N⌉₊,
    menuEntryOf N (⌈menuKmax C*N⌉₊+N) ⌈(menuBk+2+1)*N⌉₊ ε, Nm, ?_, rfl, ?_, ?_⟩
  · rw [menuMenu_length]; positivity
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hx
    rfl
  · intro F fam anchor sel c hNm hM hc hgood
    obtain ⟨S1, S2, S3, hZ0, hS1, hS2, hZS3, hT, hR, hK, hJ⟩ :=
      menu_class_concrete C fam anchor Nm hNm0 sel c ε hNm hM hc hgood
    exact menu_dominates Cs hCs.le hN ε hε0 hε1 (menuKmax C) (menuAmin C) hkm0 hεD.le hNε hNa _
      S1 S2 S3 hZ0 hS1 hS2 hZS3 (by nlinarith) (by nlinarith) (by nlinarith)
      (fun hpos => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hJ hpos
        exact ⟨h1, by linarith, h3, h4, h5, h6, h7⟩)

end
end APSPResearch.Frontier

#print axioms APSPResearch.Frontier.menu_cap_gap
#print axioms APSPResearch.Frontier.menuKappa_small
#print axioms APSPResearch.Frontier.menuTile_spec
#print axioms APSPResearch.Frontier.menuCell_dom
#print axioms APSPResearch.Frontier.menuMenu_get
#print axioms APSPResearch.Frontier.menu_dom_core
#print axioms APSPResearch.Frontier.menuIdx_lt
#print axioms APSPResearch.Frontier.menu_dominates
#print axioms APSPResearch.Frontier.h2Mix_menu_done

end

/-! ### merged from `FrontierH2_Q3_Owner` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, part b2': sub-skeleton of `frontierH2Q3_owner`

`frontierH2Q3_owner_of_parts : type_of% @frontierH2Q3_owner` is proved here from five native
stages (`H2QStage.seq`) and three math parts.

## Native stages

Every record repeats the earlier pointers, so each stage reaches everything it reads.

| part | stage | size |
|---|---|---|
| `frontierH2Q3O_shells` | `H2ADicted' → H2Q3OCat`. For every `(τ,f,t ≤ L)`, the nested catalog `buildNestedMaskCatalog` of the unit (from the unit spec table). For every request: the unit words (partition rows plus query letters), the full path, the shell of every unit site, and the prefix index at every depth. Record `[fr,rd,cat,sh,pre]`. | L |
| `frontierH2Q3O_policy` | `H2Q3OCat → H2Q3OPol`. Enumerate the valid classes per partition (`ValidCls`: shell-wise counts summing to `anchor`). Write the computable policy (a fixed quota table on a ρ-net, then `chooseAssignment`) and the computable entry rule (a decidable rational domination test with margin `ε`). Record `+[pol]`. | M (native) + L (math) |
| `frontierH2Q3O_samples` | `H2Q3OPol → H2Q3OSmp`. For every `(τ, valid c, f, prefix)`, the fixed-point sampler `smpFix` (FrontierH2_MixLocal_SampleFix*). It is correct and `SampleOK` on every valid class for every input. The clock needs `h2Q3MargConst C ≤ ε·F`. Record `+[smp]`. Assembled from parts in FrontierH2_Q3_Samples* (`frontierH2Q3O_samples_done`). | L |
| `frontierH2Q3O_owners` | `H2Q3OSmp → H2Q3ORoutes`. For every request: enumerate its route (valid classes × routed sampled words per unit × its tag), number the groups by first appearance, write the group records with their descriptors `[τ,cls,(p_f,ω_f)_f]` and key lists, and the route list. For every anchor (`C(h,a)·4^a` per request): its owner (first eligible sampled word per unit) and key slot. Record `+[ng,grp,rOff,aOff]`. | XL |
| `frontierH2Q3O_marg` | `H2Q3ORoutes → H2Q3OMarg`. The marginal tables, by pre-aggregation to unit coordinates, padding to the class profile and per-unit Kronecker maps with outputs restricted to fitting keys (see the cost note below), then the copy of every group's keys for every column of the tag. Writes `[tag,entry,keys,valPtr]` records. Record `[fr,rd,ng,grp',rOff,aOff]`. Clock linear in `h2Q3MargWork`. | XL |

## Math parts

* `h2Mix_owner_dec` (proved here from three parts): `h2Mix_owner` restated with a **per-class
  entry map** (fix of defect 4; `entryOf : ClassRate → ℕ` is not computable), and with the
  exports above. Its parts are:
  * `h2Mix_menu_dec` (M), a copy of `h2Mix_menu_done` with ε, U and σ exported;
  * `h2Mix_policy_big` (M), a copy of `h2Mix_policy_done` with `m ≤ F`;
  * `h2Mix_pack_dec` (M), a copy of `h2Mix_pack_done` with `entC`.
* `h2Q3O_margCost` (L): `h2Q3MargWork ≤ KM·(h2Env+1)` on the regular set (see the cost note).
  **Proved** as `h2Q3O_margCost_done` (FrontierH2_Q3_MargCost).
* `h2Q3O_owned` (S/M): from `H2Q3OMarg` to `H2MOwned'`. The owner facts are
  `h2Mix_owner_correct` (proved). The inventory is `H2MOwnerCost` at the stage's `sel`, `smp`
  and `entC`, after raising the menu threshold (`H2MMenu.withN`).
* Inside the stages: the policy rule is good (`h2Mix_policy`, computable variant); the entry rule
  dominates (`h2Mix_menu`, decidable variant); greedy samples are `SampleOK`
  (`unitSample_exists`, greedy variant).

**Cost risk (marg): resolved.** The certificate's `table` count is `R+A` (`mixRates`): the
marginal-table *volume* (prefix histories × outside words × erased-shell counts, relative to the
bank), plus replication `A = B(p,w)−C ≥ 0`. It pays neither of the two naive marginals.
* (a) Brute-force completions per group cost `Σ_g keys·(lost labels)·cols`. That is the table
  volume times the fiber `∏_{d<j} C(|shell d|,ρ_d)·4^{ρ_d}`, which is `Dm^{Θ(1)}` at the leaves
  where `table < 0` (FRONTIER_MIX_CHECK: down to `−0.096`).
* (b) One marginal per prefix, read off the bank, costs `bank·#prefixes`, that is `Dm^{R+lost}`
  relative to the bank. It overshoots `R+A` by the same lost-label factor.
The budget pays the paper's construction (docs/balanced_query_masks.md, "Choosing a marginal
table"):
* For each `(τ, valid class c)`, pre-aggregate the bank into unit coordinates and pad it to the
  full Cartesian array at the class profile (`h2Q3MargIn`). Bank slices themselves are not
  Cartesian, because caps are per site group.
* Apply the per-unit zero-one maps `word ↦ (prefix, rawKey)` one unit at a time, in increasing
  order of output/input ratio, with outputs restricted to keys that fit sampled words
  (`h2Q3MargOut`). By `h2Q3_sorted_prefix_sum_le` (proved), every intermediate
  volume is at most `max(in, out)`.
* Each step costs the current volume times `|catalog_f|`, so the whole pass costs
  `(Σ_f|Pre_f|+1)·max(in,out)` per slice (`h2Q3MargWork`).
* The groups then copy their keys out of these tables (`(F+1)·Σ_g keys·cols`).
`in ≤ baseCount ≤ D.count` (the bank, paid in a2), and `tags·out ≤ Σ` over the class's groups
of keys (`MixSys.pi`), which the inventory bounds. The evaluation factor is
`2^{O(n_f)} = Dm^{O(c/F)}`, so it needs `h2Q3MargConst C ≤ ε·F` and `≤ σ_e·F`.
`h2Mix_owner_dec` exports both, which is possible because `F` can be raised freely
(FRONTIER_MIX_CHECK §4). `W ≥ k+1` is not an issue: the menu's `hs`, `hZ` and `hStart` give
`U+B ≤ startup`. The math is the part `h2Q3O_margCost` (L). The marg stage
is stated with this clock: `S.K ≤ K₀·(KM+1)`, where `KM` bounds `h2Q3MargWork`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Codes -/

/-- Base-5 code of a unit word. -/
def h2Q3WordCode {n : ℕ} (w : Mix.Word n) : ℕ := ∑ j : Fin n, h2QLetter (w j)*5^j.val

/-- Bitmask of a set of unit positions. -/
def h2Q3Mask {n : ℕ} (s : Finset (Fin n)) : ℕ := ∑ j ∈ s, 2^j.val

/-- Fixed-width (`L+2`) words of a history: its mask, then levels `0..L` (padded with `∅`). -/
def h2Q3HistWords {n : ℕ} (L : ℕ) (h : Mix.Hist n) : List ℤ :=
  (h2Q3Mask h.1 : ℤ) :: (List.range (L+1)).map fun t => (h2Q3Mask (h.2.getD t ∅) : ℤ)

/-- Mixed-radix code of an incidence class. -/
def h2Q3ClsCode {F : ℕ} (fam : Mix.UnitFam F) (c : fam.Cls) : ℕ :=
  ∑ f : Fin F, ∑ d : Fin (fam.L+1), (c f d).val*(fam.nmax+1)^(f.val*(fam.L+1)+d.val)

/-- Number of class codes. -/
def h2Q3NC {F : ℕ} (fam : Mix.UnitFam F) : ℕ := (fam.nmax+1)^(F*(fam.L+1))

/-- Prefix index of a unit word at depth `t` (`-1` if none). -/
def h2Q3Prefix (U : Mix.UnitSpec) (t : ℕ) (q : Mix.Word U.n) : ℤ :=
  match U.fullPath q with
  | none => -1
  | some p => match (U.catalog t).finIdxOf? (Mix.histTrunc U.L t p) with
    | none => -1
    | some k => (k.val : ℤ)

/-- Words of a raw key: the code of its outside word and of its erased counts. -/
def h2Q3RawKeyWords (U : Mix.UnitSpec) (κ : Mix.UnitAct.RawKey U) : List ℤ :=
  [(h2Q3WordCode κ.1 : ℤ), ((∑ d : Fin (U.L+1), (κ.2 d).val*(U.n+1)^d.val : ℕ) : ℤ)]

/-! ## b2-internal formats -/

/-- The unit catalogs at `cat`: per `(τ,f,t ≤ L)` a pointer and a length, the histories in
fixed-width words. -/
def H2Q3OCatAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (L : ℕ) (mem : ℕ → ℤ)
    (live : Set ℤ) (cat fr : ℕ) : Prop :=
  cat+T*F*(L+1)*2 ≤ fr ∧ oracleLightDenseSpan live cat (T*F*(L+1)*2) ∧
  ∀ (τ : Fin T) (f : Fin F) (t : Fin (L+1)), ∃ ptr : ℕ,
    Seg mem (cat+((τ.val*F+f.val)*(L+1)+t.val)*2)
      [(ptr : ℤ),((((G.fam τ).U f).catalog t.val).length : ℤ)] ∧
    Seg mem ptr ((((G.fam τ).U f).catalog t.val).flatMap (h2Q3HistWords L)) ∧
    ptr+(L+2)*(((G.fam τ).U f).catalog t.val).length ≤ fr ∧
    oracleLightDenseSpan live ptr ((L+2)*(((G.fam τ).U f).catalog t.val).length)

/-- Shells and prefixes per request. The unit-local site `j` of unit `f` (picked partition)
holds its shell index at `sh+(z·F+f)·nmax+j`. The prefix index at depth `t` is at
`pre+(z·F+f)·(L+1)+t`. -/
def H2Q3OShellAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (L nmax : ℕ) (mem : ℕ → ℤ)
    (live : Set ℤ) (sh pre fr : ℕ) : Prop :=
  sh+h2QReqs x hp*F*nmax ≤ fr ∧ oracleLightDenseSpan live sh (h2QReqs x hp*F*nmax) ∧
  pre+h2QReqs x hp*F*(L+1) ≤ fr ∧ oracleLightDenseSpan live pre (h2QReqs x hp*F*(L+1)) ∧
  ∀ (z : Fin (h2QReqs x hp)) (f : Fin F),
    let τ := G.pick (D.query z)
    (∀ (j : Fin ((G.fam τ).U f).n) (d : Fin (((G.fam τ).U f).L+1)),
      j ∈ ((G.fam τ).U f).shell (G.qword τ (D.query z) f) d ↔
        mem (sh+(z.val*F+f.val)*nmax+j.val) = (d.val : ℤ)) ∧
    ∀ t : Fin (L+1), mem (pre+(z.val*F+f.val)*(L+1)+t.val) =
      h2Q3Prefix ((G.fam τ).U f) t.val (G.qword τ (D.query z) f)

/-- The policy and entry tables at `pol` (`[NC,polTab,entTab]`): for every valid class, the menu
action of every unit (two words) and the menu entry. -/
def H2Q3OPolAt (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (entC : ∀ τ, (G.fam τ).Cls → ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (NC pol fr : ℕ) : Prop :=
  ∃ polTab entTab : ℕ, Seg mem pol [(NC : ℤ),(polTab : ℤ),(entTab : ℤ)] ∧
    oracleLightDenseSpan live pol 3 ∧ pol+3 ≤ fr ∧ (∀ τ, h2Q3NC (G.fam τ) ≤ NC) ∧
    polTab+T*NC*F*2 ≤ fr ∧ oracleLightDenseSpan live polTab (T*NC*F*2) ∧
    entTab+T*NC ≤ fr ∧ oracleLightDenseSpan live entTab (T*NC) ∧
    ∀ τ c, (G.fam τ).ValidCls D.anchor c →
      mem (entTab+τ.val*NC+h2Q3ClsCode (G.fam τ) c) = (entC τ c : ℤ) ∧
      ∀ f : Fin F, Seg mem (polTab+((τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val)*2)
        [((sel τ c f).1.val : ℤ),((sel τ c f).2.val : ℤ)]

/-- The cost facts of the policy and the entries (regular set, threshold `Nb`). -/
def H2Q3OPolGood (C : MixCert) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T)
    (sel : Sel C G) (entC : ∀ τ, (G.fam τ).Cls → ℕ) : Prop :=
  h2Regular Nb (foldedScratchOracleTask.pars x) → ∀ τ c, (G.fam τ).ValidCls D.anchor c →
    PolicyGood C (G.fam τ) (sel τ c) c ε ∧ ∃ h : entC τ c < M.entries.length,
      Dominates ε M.U M.rate (M.entries.get ⟨_, h⟩) (classRate C (G.fam τ) (sel τ c) c)

/-- The samples at `smp`: per `(τ, valid c, f)` a base pointer, per prefix `p` a pointer and a
length of its sampled unit words (codes). -/
def H2Q3OSmpAt (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (mem : ℕ → ℤ) (live : Set ℤ) (NC smpTab fr : ℕ) : Prop :=
  smpTab+T*NC*F ≤ fr ∧ oracleLightDenseSpan live smpTab (T*NC*F) ∧
  ∀ τ c, (G.fam τ).ValidCls D.anchor c → ∀ f : Fin F, ∃ base : ℕ,
    mem (smpTab+(τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val) = (base : ℤ) ∧
    let A := (G.fam τ).uact (selPolicy C (sel τ)) c f
    base+2*(((G.fam τ).U f).catalog A.j).length ≤ fr ∧
    oracleLightDenseSpan live base (2*(((G.fam τ).U f).catalog A.j).length) ∧
    ∀ p : A.Pre, ∃ ptr : ℕ, Seg mem (base+2*p.val) [(ptr : ℤ),((smp τ c f p).length : ℤ)] ∧
      Seg mem ptr ((smp τ c f p).map fun ω => (h2Q3WordCode ω : ℤ)) ∧
      ptr+(smp τ c f p).length ≤ fr ∧ oracleLightDenseSpan live ptr (smp τ c f p).length

/-- The samples' facts: correct for every input, the list-length cap `5^n+25^n` for every input
(`h2q3s7_smpFix_length`; the b2 stages that scan a sample list, `owners` and `marg`, need it for
their every-input clocks), and the full spec on the regular set. -/
def H2Q3OSmpGood (C : MixCert) (Nb : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) : Prop :=
  (∀ τ, (G.fam τ).SmpCorrect D.anchor (selPolicy C (sel τ)) (smp τ)) ∧
  (∀ τ c f p, (smp τ c f p).length ≤ 5^((G.fam τ).U f).n+5^((G.fam τ).U f).n*5^((G.fam τ).U f).n) ∧
  (h2Regular Nb (foldedScratchOracleTask.pars x) →
    ∀ τ, (G.fam τ).SmpOK D.anchor (selPolicy C (sel τ)) (smp τ))

open Classical in
/-- The entry map of groups from the per-class entries (cf. `entryFn`). Invalid classes (junk
groups of `MixSys.empty`) take entry `0`, so `entC` is only read on valid classes. -/
def h2Q3EntryFn (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ) :
    (ownerSys C G sel smp hreq).G → ℕ :=
  fun g =>
    let τ : Fin T := g.1.1
    let c : (G.fam τ).Cls := g.1.2.1
    if (G.fam τ).ValidCls D.anchor c then entC τ c else 0

/-- The explicit owner of the stage data. -/
def h2Q3Owner (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ) :
    H2MOwner D :=
  toOwner (ownerSys C G sel smp hreq) (h2Q3EntryFn C G sel smp hreq entC) (fun g => g.2.val)

/-- (proved) Every class system has a key in every group. -/
theorem h2Q3_classSys_K_nonempty {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ) (pol : fam.Policy)
    (smp : fam.Smp pol) (c : fam.Cls) (g : (fam.classSys anchor pol smp c).G) :
    Nonempty ((fam.classSys anchor pol smp c).K g) := by
  revert g
  unfold Mix.UnitFam.classSys
  have key : ∀ (P : Prop) {_ : Decidable P} (S₁ S₂ : Mix.MixSys fam.UW fam.UW), (∀ g, Nonempty (S₁.K g)) →
      (∀ g, Nonempty (S₂.K g)) → ∀ g, Nonempty ((if P then S₁ else S₂).K g) := by
    intro P _ S₁ S₂ h₁ h₂
    by_cases h : P
    · rw [if_pos h]; exact h₁
    · rw [if_neg h]; exact h₂
  exact key _ _ _ (fun _ => ⟨fun _ => none⟩) (fun _ => ⟨()⟩)

/-- (proved) Every group of the explicit owner has a key (`K` is a product of options, or
`Unit` for an invalid class), on every input. -/
theorem h2Q3Owner_keys_pos (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ)
    (g : Fin (h2Q3Owner C G sel smp hreq entC).groups) :
    0 < (h2Q3Owner C G sel smp hreq entC).keys g := by
  unfold H2MOwner.keys
  apply @Fintype.card_pos_iff _ ((h2Q3Owner C G sel smp hreq entC).finK g) |>.2
  set g' := (Fintype.equivFin (ownerSys C G sel smp hreq).G).symm g
  exact h2Q3_classSys_K_nonempty _ _ _ _ g'.1.2.1 g'.1.2.2

/-- (proved) The owner of `h2Q3Owner` depends on the request only through its query and tag. -/
theorem h2Q3Owner_query (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ) :
    H2MOwnerQuery (h2Q3Owner C G sel smp hreq entC) := by
  intro z z' β hq hr
  have ht : (⟨D.request z, hreq z⟩ : Fin D.tags) = ⟨D.request z', hreq z'⟩ := Fin.ext hr
  change Fintype.equivFin _ ((Mix.MixSys.sigma (partSys C G sel smp)
      (fun z _ => G.pick (D.query z))).owner z β, (⟨D.request z, hreq z⟩ : Fin D.tags)) =
    Fintype.equivFin _ ((Mix.MixSys.sigma (partSys C G sel smp)
      (fun z _ => G.pick (D.query z))).owner z' β, (⟨D.request z', hreq z'⟩ : Fin D.tags))
  rw [ht]
  congr 2
  have key : ∀ q q' : D.I → Option (Bool × Bool), q = q' →
      (⟨G.pick q, ((G.fam (G.pick q)).globalSys D.anchor (selPolicy C (sel (G.pick q)))
        (smp (G.pick q))).owner (G.qword (G.pick q) q) (G.bw (G.pick q) β)⟩ :
        Σ τ, (partSys C G sel smp τ).G) =
      ⟨G.pick q', ((G.fam (G.pick q')).globalSys D.anchor (selPolicy C (sel (G.pick q')))
        (smp (G.pick q'))).owner (G.qword (G.pick q') q') (G.bw (G.pick q') β)⟩ := by
    rintro q _ rfl; rfl
  exact key _ _ hq

open Classical in
/-- The descriptor of group `g` at `descPtr` and its key list at `keyPtr` (key slot `t` holds
`2F` words, the raw keys per unit). The descriptor `[τ, cls, (p_f, ω_f)_f]` determines the copied
bases and the keys through the unit definitions `KeyFits` and `rawKey`. The slots hold pairwise
distinct word lists, and the slot of a copied base holds its raw keys, so slot `t` is the key of
`β` iff `β`'s raw-key words are the words of slot `t`. Slots no copied base reaches (a unit
component `none`, written `[-1, 0]`, or an unrealized combination) get the value `0` in marg.
Every descriptor word `ω_f` is a **sampled** word of its prefix (`ω_f ∈ smp τ c f p_f`), which
marg's value lemma `h2Q3M_value` needs (routed groups only have sampled words, `h2Q3NRte`). -/
def H2Q3ODescOK (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
    (O : H2MOwner D) (g : Fin O.groups) (slot : O.K g ≃ Fin (O.keys g)) (mem : ℕ → ℤ)
    (descPtr keyPtr : ℕ) : Prop :=
  ∃ (τ : Fin T) (c : (G.fam τ).Cls) (_ : (G.fam τ).ValidCls D.anchor c)
    (p : ∀ f, ((G.fam τ).uact (selPolicy C (sel τ)) c f).Pre)
    (ω : ∀ f, Mix.Word ((G.fam τ).U f).n),
    Seg mem descPtr ([(τ.val : ℤ),(h2Q3ClsCode (G.fam τ) c : ℤ)] ++
      (List.finRange F).flatMap fun f => [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)]) ∧
    (∀ f, ω f ∈ smp τ c f (p f)) ∧
    (∀ β, O.copied g β ↔ ∀ f, ((G.fam τ).uact (selPolicy C (sel τ)) c f).KeyFits
      ((G.fam τ).clsρ c f) (p f) (ω f)
      (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f))) ∧
    (∀ β β', O.copied g β → O.copied g β' → (O.key g β = O.key g β' ↔
      ∀ f, ((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f) =
        ((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β' f))) ∧
    (∀ t t' : Fin (O.keys g), (∀ i < 2*F, mem (keyPtr+t.val*(2*F)+i) = mem (keyPtr+t'.val*(2*F)+i)) →
      t = t') ∧
    (∀ β, O.copied g β → Seg mem (keyPtr+(slot (O.key g β)).val*(2*F))
      ((List.finRange F).flatMap fun f => h2Q3RawKeyWords ((G.fam τ).U f)
        (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f)))) ∧
    ∀ t < O.keys g, ∀ f : Fin F, 0 ≤ mem (keyPtr+t*(2*F)+2*f.val) →
      ∃ κ, ((G.fam τ).uact (selPolicy C (sel τ)) c f).KeyFits ((G.fam τ).clsρ c f) (p f) (ω f) κ ∧
        Seg mem (keyPtr+t*(2*F)+2*f.val) (h2Q3RawKeyWords ((G.fam τ).U f) κ)

open Classical in
/-- The routed groups before the marginals, for explicit numbering, slots and lists: records
`[tag,entry,keys,descPtr,keyPtr]`, the descriptors and key lists, the route lists and the anchor
lists (as in `H2MTabsAt'`). Every record is routed, and the records are ordered by
`(τ, code, tag)` (lexicographically), so `marg` handles each class in one run, tag by tag. -/
def H2Q3ORoutesAt' (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (hc : D.AnchorsCapped) {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
    (O : H2MOwner D) {ng : ℕ} (gs : Fin ng → Fin O.groups) (slot : ∀ g, O.K g ≃ Fin (O.keys g))
    (descPtr keyPtr : Fin ng → ℕ) (rl : Fin (h2QReqs x hp) → List (Fin ng))
    (sk : Fin (h2QReqs x hp) → Fin ng → List ℕ) (rPtr aPtr : Fin (h2QReqs x hp) → ℕ)
    (mem : ℕ → ℤ) (live : Set ℤ) (grp rOff aOff fr : ℕ) : Prop :=
  letI := D.fin
  letI := D.ord
  letI := O.finK
  Function.Injective gs ∧
    grp+5*ng ≤ fr ∧ oracleLightDenseSpan live grp (5*ng) ∧
    rOff+2*h2QReqs x hp ≤ fr ∧ oracleLightDenseSpan live rOff (2*h2QReqs x hp) ∧
    aOff+2*h2QReqs x hp ≤ fr ∧ oracleLightDenseSpan live aOff (2*h2QReqs x hp) ∧
    (∀ s, Seg mem (grp+5*s.val) [(O.tag (gs s) : ℤ),(O.entry (gs s) : ℤ),(O.keys (gs s) : ℤ),
        (descPtr s : ℤ),(keyPtr s : ℤ)] ∧
      descPtr s+(2+2*F) ≤ fr ∧ oracleLightDenseSpan live (descPtr s) (2+2*F) ∧
      keyPtr s+O.keys (gs s)*(2*F) ≤ fr ∧ oracleLightDenseSpan live (keyPtr s) (O.keys (gs s)*(2*F)) ∧
      H2Q3ODescOK C G sel smp O (gs s) (slot (gs s)) mem (descPtr s) (keyPtr s)) ∧
    (∀ z, Seg mem (rOff+2*z.val) [(rPtr z : ℤ),((rl z).length : ℤ)] ∧
      Seg mem (rPtr z) ((rl z).map fun s => (s.val : ℤ)) ∧
      rPtr z+(rl z).length ≤ fr ∧ oracleLightDenseSpan live (rPtr z) (rl z).length ∧
      (rl z).Nodup ∧ ∀ g, g ∈ O.route z ↔ ∃ s ∈ rl z, gs s = g) ∧
    (∀ z, Seg mem (aOff+2*z.val) [(aPtr z : ℤ),((rl z).length : ℤ)] ∧
      aPtr z+2*(rl z).length ≤ fr ∧ oracleLightDenseSpan live (aPtr z) (2*(rl z).length) ∧
      (rl z).Pairwise (· < ·) ∧
      (0 < D.cols → ∀ s k, k ∈ sk z s ↔ ∃ β ∈ D.anchors hc z, gs s = O.owner z β ∧
        (slot (gs s) (O.key (gs s) β)).val = k) ∧
      ∀ t : Fin (rl z).length, ∃ kp : ℕ, mem (aPtr z+2*t.val) = (kp : ℤ) ∧
        mem (aPtr z+2*t.val+1) = ((sk z ((rl z).get t)).length : ℤ) ∧
        Seg mem kp ((sk z ((rl z).get t)).map fun k => (k : ℤ)) ∧
        kp+(sk z ((rl z).get t)).length ≤ fr ∧
        oracleLightDenseSpan live kp (sk z ((rl z).get t)).length) ∧
    (∀ s : Fin ng, ∃ z, s ∈ rl z) ∧
    (∀ s s' : Fin ng, s ≤ s' → mem (descPtr s) < mem (descPtr s') ∨
      (mem (descPtr s) = mem (descPtr s') ∧ (mem (descPtr s+1) < mem (descPtr s'+1) ∨
        (mem (descPtr s+1) = mem (descPtr s'+1) ∧ O.tag (gs s) ≤ O.tag (gs s'))))) ∧
    (∑ z, (rl z).length) ≤ polyBound 64 32 [x.n] ∧
    (∀ z s, (sk z s).Nodup)

/-- `H2Q3ORoutesAt'` for some numbering, slots and lists. -/
def H2Q3ORoutesAt (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (hc : D.AnchorsCapped) {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
    (O : H2MOwner D) (mem : ℕ → ℤ) (live : Set ℤ) (ng grp rOff aOff fr : ℕ) : Prop :=
  ∃ (gs : Fin ng → Fin O.groups) (slot : ∀ g, O.K g ≃ Fin (O.keys g)) (descPtr keyPtr : Fin ng → ℕ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (sk : Fin (h2QReqs x hp) → Fin ng → List ℕ)
    (rPtr aPtr : Fin (h2QReqs x hp) → ℕ),
    H2Q3ORoutesAt' C hc G sel smp O gs slot descPtr keyPtr rl sk rPtr aPtr mem live grp rOff aOff fr

/-- The base of every b2 stage: the a2 output at `rd`, the geometry constants `L`, `nmax`, and
the catalog, shell and prefix tables (below `r`). -/
def H2Q3OBase (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (D : H2ADict x hp) (hc : D.AnchorsCapped) {F T : ℕ} (G : H2MGeom D hc F T)
    (lim : Limits) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (L nmax rd frd cat sh pre r : ℕ) : Prop :=
  frd ≤ r ∧ H2ADictedAt' C Q ps D hc G lim hn source plan b hb mem live rd frd ∧
  (∀ τ, (G.fam τ).L = L ∧ (G.fam τ).nmax = nmax) ∧
  H2Q3OCatAt G L mem live cat r ∧ H2Q3OShellAt G L nmax mem live sh pre r

/-! ## Stage predicates -/

/-- After `shells`: record `[fr,rd,cat,sh,pre]`. -/
def H2Q3OCat (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rd frd cat sh pre L nmax : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped) (F T : ℕ)
    (G : H2MGeom D hc F T),
    Seg mem r [(fr : ℤ),(rd : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ)] ∧ oracleLightDenseSpan live r 5 ∧
    r+5 ≤ fr ∧ H2Q3OBase C Q ps D hc G lim hn source plan b hb mem live L nmax rd frd cat sh pre r

/-- After `policy`: record `[fr,rd,cat,sh,pre,pol]`. -/
def H2Q3OPol (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rd frd cat sh pre pol L nmax NC : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped) (F T : ℕ)
    (G : H2MGeom D hc F T) (sel : Sel C G) (entC : ∀ τ, (G.fam τ).Cls → ℕ),
    Seg mem r [(fr : ℤ),(rd : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(pol : ℤ)] ∧
    oracleLightDenseSpan live r 6 ∧ r+6 ≤ fr ∧
    H2Q3OBase C Q ps D hc G lim hn source plan b hb mem live L nmax rd frd cat sh pre r ∧
    H2Q3OPolAt C G sel entC mem live NC pol r ∧ H2Q3OPolGood C Nb M ε G sel entC ∧
    NC = (nmax+1)^(F*(L+1))

/-- After `samples`: record `[fr,rd,cat,sh,pre,pol,smp]`. -/
def H2Q3OSmp (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rd frd cat sh pre pol smpT L nmax NC : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped) (F T : ℕ)
    (G : H2MGeom D hc F T) (sel : Sel C G) (entC : ∀ τ, (G.fam τ).Cls → ℕ) (smp : SmpAll C G sel),
    Seg mem r [(fr : ℤ),(rd : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(pol : ℤ),(smpT : ℤ)] ∧
    oracleLightDenseSpan live r 7 ∧ r+7 ≤ fr ∧
    H2Q3OBase C Q ps D hc G lim hn source plan b hb mem live L nmax rd frd cat sh pre r ∧
    H2Q3OPolAt C G sel entC mem live NC pol r ∧ H2Q3OPolGood C Nb M ε G sel entC ∧
    H2Q3OSmpAt C G sel smp mem live NC smpT r ∧ H2Q3OSmpGood C Nb G sel smp ∧
    NC = (nmax+1)^(F*(L+1))

/-- After `owners`: record `[fr,rd,cat,sh,pre,pol,smp,ng,grp,rOff,aOff]`. -/
def H2Q3ORoutes (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rd frd cat sh pre pol smpT ng grp rOff aOff L nmax NC : ℕ) (D : H2ADict x hp)
    (hc : D.AnchorsCapped) (F T : ℕ) (G : H2MGeom D hc F T) (sel : Sel C G)
    (entC : ∀ τ, (G.fam τ).Cls → ℕ) (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags),
    Seg mem r [(fr : ℤ),(rd : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(pol : ℤ),(smpT : ℤ),(ng : ℤ),
      (grp : ℤ),(rOff : ℤ),(aOff : ℤ)] ∧
    oracleLightDenseSpan live r 11 ∧ r+11 ≤ fr ∧
    H2Q3OBase C Q ps D hc G lim hn source plan b hb mem live L nmax rd frd cat sh pre r ∧
    H2Q3OPolAt C G sel entC mem live NC pol r ∧ H2Q3OPolGood C Nb M ε G sel entC ∧
    H2Q3OSmpAt C G sel smp mem live NC smpT r ∧ H2Q3OSmpGood C Nb G sel smp ∧
    H2Q3ORoutesAt C hc G sel smp (h2Q3Owner C G sel smp hreq entC) mem live ng grp rOff aOff r ∧
    NC = (nmax+1)^(F*(L+1))

/-- After `marg`: record `[fr,rd,ng,grp',rOff,aOff]` (the `H2MOwned'` record) with the tables of
`H2MTabsAt` for the explicit owner, and the cost facts of the stage data. -/
def H2Q3OMarg (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rd frd ng grp rOff aOff : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped) (F T : ℕ)
    (G : H2MGeom D hc F T) (sel : Sel C G) (entC : ∀ τ, (G.fam τ).Cls → ℕ) (smp : SmpAll C G sel)
    (hreq : ∀ z, D.request z < D.tags),
    Seg mem r [(fr : ℤ),(rd : ℤ),(ng : ℤ),(grp : ℤ),(rOff : ℤ),(aOff : ℤ)] ∧
    oracleLightDenseSpan live r 6 ∧ frd ≤ r ∧ r+6 ≤ fr ∧
    H2ADictedAt' C Q ps D hc G lim hn source plan b hb mem live rd frd ∧
    H2Q3OPolGood C Nb M ε G sel entC ∧ H2Q3OSmpGood C Nb G sel smp ∧
    H2MTabsAt hc (h2Q3Owner C G sel smp hreq entC) mem live ng grp rOff aOff r

/-! ## The marginal algorithm and its work -/

/-- (proved) For sorted log-ratios, every prefix sum is at most `max 0 total`. So applying the
per-unit maps in increasing ratio order keeps every intermediate volume at most
`max(in, out)`. -/
theorem h2Q3_sorted_prefix_sum_le :
    ∀ (l : List ℝ), l.Pairwise (· ≤ ·) → ∀ k, (l.take k).sum ≤ max 0 l.sum
  | [], _, k => by simp
  | a :: t, _, 0 => by simp
  | a :: t, h, k+1 => by
    rw [List.pairwise_cons] at h
    have ih := h2Q3_sorted_prefix_sum_le t h.2 k
    simp only [List.take_succ_cons, List.sum_cons]
    by_cases ha : a ≤ 0
    · rcases le_total 0 t.sum with ht | ht
      · rw [max_eq_right ht] at ih
        exact le_max_of_le_right (by linarith)
      · rw [max_eq_left ht] at ih
        exact le_max_of_le_left (by linarith)
    · rw [not_le] at ha
      have hnn : 0 ≤ (t.drop k).sum :=
        List.sum_nonneg fun y hy => le_trans ha.le (h.1 y (List.mem_of_mem_drop hy))
      have := List.sum_take_add_sum_drop t k
      exact le_max_of_le_right (by linarith)

/-- Padded input volume of class `c`: all unit-coordinate words with the class's private profile
`priv_f = h_f − Σ_d ρ_d(c,f)` in every unit. These form a full Cartesian product. Under shaped
samples every copied base of a class-`c` group has this profile, so the bank, pre-aggregated
into unit coordinates (`G.bw`), fits this array (zero padding elsewhere). -/
def h2Q3MargIn {F : ℕ} (fam : Mix.UnitFam F) (c : fam.Cls) : ℕ :=
  Fintype.card {b : fam.UW // ∀ f, (Mix.privSet (b f)).card + ∑ d, fam.clsρ c f d = (fam.U f).h}

open Classical in
/-- Output volume of class `c`, restricted to the keys that fit a sampled owner word: per unit,
`Σ_{groups g_f} #{κ | FitsG g_f κ}`. -/
def h2Q3MargOut {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol)
    (c : fam.Cls) : ℕ :=
  ∏ f, ∑ g : (fam.uact pol c f).Grp (smp c f),
    Fintype.card {κ : Mix.UnitAct.RawKey (fam.U f) // (fam.uact pol c f).FitsG (fam.clsρ c f) (smp c f) g κ}

/-- Evaluation factor of one pass: the number of prefixes over all units. -/
def h2Q3MargCat {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (c : fam.Cls) : ℕ :=
  ∑ f, Fintype.card (fam.uact pol c f).Pre

/-- Per-`(τ,c)` overhead of the native marg pass: `(sites+2)·Σ_f 5^{n_f}`. It pays for mapping
bank rows to unit coordinates (`O(sites)` per base), for computing raw keys (`O(n_f)`), and for
the direct-address tables of key codes (`< 5^{n_f}` per prefix). On the regular set it is
`Dm^{4|c|/F}`·polylog (`h2Q3_margW_le`); off it, `n_f ≤ sites` keeps it polynomial. -/
def h2Q3MargW {F : ℕ} (fam : Mix.UnitFam F) (sites : ℕ) : ℕ := (sites+2)*∑ f, 5^(fam.U f).n

open Classical in
/-- The work of `marg` on the regular set. For every partition `τ` and valid class `c`, run three
steps for every (tag, column), each at the overhead `h2Q3MargW`:
* pre-aggregate the bank into unit coordinates (one pass, `count`);
* pad to the class profile;
* run the Kronecker pass, at `(cat+1)·max(in,out)`.
Then copy every group's keys. -/
def h2Q3MargWork (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
    (O : H2MOwner D) : ℕ :=
  (∑ τ, ∑ c ∈ Finset.univ.filter (fun c => (G.fam τ).ValidCls D.anchor c),
    ((h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c+1)*
      max (h2Q3MargIn (G.fam τ) c) (h2Q3MargOut (G.fam τ) (selPolicy C (sel τ)) (smp τ) c)+D.count)*
      h2Q3MargW (G.fam τ) (h2QSites x hp)) *
    (D.tags*D.cols) +
  (F+1)*(∑ g, O.keys g)*D.cols

/-! ## Math parts -/

/-- The menu with a raised regularity threshold. -/
def H2MMenu.withN (M : H2MMenu) (N : ℕ) : H2MMenu := { M with N := N }

/-- The cost conclusion of the owner for a menu `M` (the corrected `h2Mix_owner`). The entries
are a per-class map `entC`, which b2 computes, instead of `entryOf ∘ classRate`. -/
def H2MOwnerCost (C : MixCert) (Cp Cs : ℝ) (M : H2MMenu) (F Nh : ℕ) (ε : ℝ) : Prop :=
  ∀ {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (hc : D.AnchorsCapped)
    {T : ℕ} (G : H2MGeom D hc F T), G.Sized →
    (∀ τ f, Nh ≤ ((G.fam τ).U f).h) → (∀ τ, UnitMatches C (G.fam τ) D.anchor) →
    H2MDictPack M.U Cp Cs (ε/4) D →
    ∀ (sel : Sel C G), (∀ τ c, (G.fam τ).ValidCls D.anchor c → PolicyGood C (G.fam τ) (sel τ c) c ε) →
    ∀ (smp : SmpAll C G sel), (∀ τ, (G.fam τ).SmpOK D.anchor (selPolicy C (sel τ)) (smp τ)) →
    ∀ (entC : ∀ τ, (G.fam τ).Cls → ℕ), (∀ τ c, (G.fam τ).ValidCls D.anchor c →
      ∃ h : entC τ c < M.entries.length,
        Dominates ε M.U M.rate (M.entries.get ⟨_, h⟩) (classRate C (G.fam τ) (sel τ c) c)) →
    ∀ hreq : ∀ z, D.request z < D.tags, H2MInventory M (h2Q3Owner C G sel smp hreq entC)

/-- The marg work bound `KM` above the threshold `N₀`, under the same regular-set facts as
`H2MOwnerCost`, plus the site count of the descriptor (`H2ADictNat`'s `e : D.I ≃ Fin sites`), which
bounds the number of partitions `T ≤ |I|^{F-1}`. -/
def H2Q3OMargCost (C : MixCert) (Cp Cs : ℝ) (M : H2MMenu) (F Nh : ℕ) (ε : ℝ) (KM N₀ : ℕ) : Prop :=
  ∀ {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (hc : D.AnchorsCapped),
    @Fintype.card D.I D.fin ≤ h2QSites x hp →
    ∀ {T : ℕ} (G : H2MGeom D hc F T), G.Sized →
    (∀ τ f, Nh ≤ ((G.fam τ).U f).h) → (∀ τ, UnitMatches C (G.fam τ) D.anchor) →
    H2MDictPack M.U Cp Cs (ε/4) D →
    ∀ (sel : Sel C G), (∀ τ c, (G.fam τ).ValidCls D.anchor c → PolicyGood C (G.fam τ) (sel τ c) c ε) →
    ∀ (smp : SmpAll C G sel), (∀ τ, (G.fam τ).SmpOK D.anchor (selPolicy C (sel τ)) (smp τ)) →
    ∀ (entC : ∀ τ, (G.fam τ).Cls → ℕ), (∀ τ c, (G.fam τ).ValidCls D.anchor c →
      ∃ h : entC τ c < M.entries.length,
        Dominates ε M.U M.rate (M.entries.get ⟨_, h⟩) (classRate C (G.fam τ) (sel τ c) c)) →
    ∀ hreq : ∀ z, D.request z < D.tags, h2Regular (max M.N N₀) (foldedScratchOracleTask.pars x) →
      h2Q3MargWork C G sel smp (h2Q3Owner C G sel smp hreq entC) ≤
        KM*(h2Env (foldedScratchOracleTask.pars x)+1)

/-- The unit-count requirement of the marg evaluation factor. `2^{n_f} ≤ 2^{|c|+2}·Dm^{|c|/F}`
(`n_f ≤ c·h_f+2`, `h_f ≤ mass/F+1`, `Dm = 2^{mass}`) must fit `Dm^{σ/2}` and `Dm^{ε/8}`. -/
def h2Q3MargConst (C : MixCert) : ℝ := 64*(|(C.g.c : ℝ)|+1)

/-- (L) The marg work fits the clock on the regular set. Proof outline:
* in: `h2Q3MargIn ≤ baseCount anchor ≤ D.count` (injection, valid class: `Σρ = anchor`), so
  `tags·cols·count ≤ Cs·reqs·p·Dm^{ε/4−G}` (pack).
* out: `classSys` is `MixSys.pi`, so `tags·h2Q3MargOut ≤ Σ_{class groups} keys`. The total is
  `Σ_g keys ≤ Σ_e Cs·reqs·p·Dm^{σ_e−G+B_e}` (`H2MInventory`), `cols ≤ Dm^U`, and
  `U+B_e ≤ startup` (`hs`, `hZ`, `hStart`).
* `cat`, `T`, `#classes` are `Dm^{o(1)}·Dm^{|c|/F}` (`catalog_length_le_done`, `Sized`,
  `UnitMatches`). `hFσ` and `hFε` absorb them into `Dm^{σ_e}` and `Dm^{ε/8}`.
* `mixSlack_groupedCost_le` (ε := 2σ_e, resp. `ε/2` with `δ = ε/8`) converts to `h2Env`. -/
theorem h2Q3O_margCost (C : MixCert) (Cp Cs : ℝ) (M : H2MMenu) (F Nh : ℕ) (ε : ℝ)
    (hCost : H2MOwnerCost C Cp Cs M F Nh ε) (hε : 0 < ε) (hε1 : ε ≤ 1/10^11)
    (hFε : h2Q3MargConst C ≤ ε*F) (hFσ : ∀ e ∈ M.entries, h2Q3MargConst C ≤ e.σ*F) :
    ∃ KM N₀ : ℕ, H2Q3OMargCost C Cp Cs M F Nh ε KM N₀ := by
  sorry

/-- Every valid class of a good policy has a dominating menu entry (what the policy stage's
entry search needs). -/
def H2MMenuDom (C : MixCert) (M : H2MMenu) (ε : ℝ) (Nh : ℕ) : Prop :=
  ∀ {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ) (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree)
    (c : fam.Cls), (∀ f, Nh ≤ (fam.U f).h) → UnitMatches C fam anchor → fam.ValidCls anchor c →
    PolicyGood C fam sel c ε →
    ∃ i : Fin M.entries.length, Dominates ε M.U M.rate (M.entries.get i) (classRate C fam sel c)

/-- **Robust domination** (what the policy stage's native entry rule needs). Every valid class of
a policy that is good at `ε/2` has a menu entry that dominates, at margin `ε`, every rate whose
`Z`, `table` and `route` are within `κ` of the class rate (`Dominates` reads only these three).
The plain `H2MMenuDom` is not enough: the class rate is transcendental (binomial entropies), and a
native rule can only read it off a finite grid of normalized profiles (or an approximation), so
the chosen entry must dominate a whole neighbourhood. -/
def H2MMenuDomR (C : MixCert) (M : H2MMenu) (ε : ℝ) (Nh : ℕ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ)
    (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (c : fam.Cls),
    (∀ f, Nh ≤ (fam.U f).h) → UnitMatches C fam anchor → fam.ValidCls anchor c →
    PolicyGood C fam sel c (ε/2) →
    ∃ i : Fin M.entries.length, ∀ r : ClassRate,
      |r.Z-(classRate C fam sel c).Z| ≤ κ → |r.table-(classRate C fam sel c).table| ≤ κ →
      |r.route-(classRate C fam sel c).route| ≤ κ → Dominates ε M.U M.rate (M.entries.get i) r

/-- Good policies exist on every matching family (what the policy stage computes). -/
def H2MPolExists (C : MixCert) (F Nh : ℕ) (ε : ℝ) : Prop :=
  ∀ (fam : Mix.UnitFam F) (anchor : ℕ), (∀ f, Nh ≤ (fam.U f).h) → UnitMatches C fam anchor →
    ∃ sel : fam.Cls → Fin F → PriceTreeReplay.MenuAction C.g C.tree,
      ∀ c, fam.ValidCls anchor c → PolicyGood C fam (sel c) c ε

/-- (proved) The menu's column exponent `menuCap = (1−b)/(2b) − 1/10^11` is rational. -/
theorem h2Q3_menuCap_rat : ∃ q : ℚ, menuCap = q :=
  ⟨(1-4460277595135337/10^17)/(2*(4460277595135337/10^17))-1/10^11, by
    unfold menuCap fullFoldWitnessBlockExponent; push_cast; norm_num⟩

/-- (M) `h2Mix_menu_done` (FrontierH2_Mix_Menu) with its constants exported. That proof takes
`ε = 1/(10^12·(2(B_k+2)+3k_max+20)) ≤ 1/10^12`, `U = menuCap = (1−b)/(2b) − 1/10^11` and every
`σ = 1/10^11`. `menuCap` is rational, because `fullFoldWitnessBlockExponent` is the real
`4460277595135337/10^17` (`h2Q3_menuCap_rat`). -/
theorem h2Mix_menu_dec (C : MixCert) (Cp Cs : ℝ) (hCp : 0 < Cp) (hCs : 0 < Cs) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/10^12 ∧ ∃ (M : H2MMenu) (entryOf : ClassRate → ℕ) (Nm : ℕ),
      0 < M.entries.length ∧ M.rate = savedHighSparseReadBudget+4*ε ∧
      (∀ e ∈ M.entries, e.base.Cs = Cs) ∧ 0 ≤ M.U ∧ (∃ q : ℚ, M.U = q) ∧
      (∃ σ0 : ℝ, 0 < σ0 ∧ ∀ e ∈ M.entries, σ0 ≤ e.σ) ∧
      ∀ {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ)
        (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (c : fam.Cls),
        (∀ f, Nm ≤ (fam.U f).h) → UnitMatches C fam anchor → fam.ValidCls anchor c →
        PolicyGood C fam sel c ε →
        ∃ h : entryOf (classRate C fam sel c) < M.entries.length,
          Dominates ε M.U M.rate (M.entries.get ⟨_, h⟩) (classRate C fam sel c) := by
  sorry

/-- (M) `h2Mix_menu_dec` plus robust domination (`H2MMenuDomR`) for the same menu. Proof outline
(a copy of `h2Mix_menu_dec_done`, FrontierH2_Q3_OwnerDecMenu, with a robust `menu_dominates`):
* choose the threshold `Nm` for goodness `ε/2` (`menuKappa_small` at `ε/(2(2+ξ+k_max))`), so
  `menu_class_concrete` gives `route+S2 ≤ Bq+3ε/2`, `table+S1 ≤ Bt+3ε/2`, `S3 ≤ Bk+3ε/2`;
* take the entry of index `⌈(Z+2ε+κ)N⌉` (instead of `⌈(Z+2ε)N⌉`) with `κ := ε-1/N > 0`
  (`N > 1/ε`), so `menu_dom_core` runs with `ν = κ+1/N ≤ ε`;
* the table and route conclusions of `menu_dom_core` keep slack `σ-(2Z_max+11)ε ≥ 8·10^{-12} ≥ κ`,
  and `route+2ε+κ ≤ Bq+4ε` from the `3ε/2` bound. -/
theorem h2Mix_menu_decR (C : MixCert) (Cp Cs : ℝ) (hCp : 0 < Cp) (hCs : 0 < Cs) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/10^12 ∧ ∃ (M : H2MMenu) (Nm : ℕ),
      0 < M.entries.length ∧ M.rate = savedHighSparseReadBudget+4*ε ∧
      (∀ e ∈ M.entries, e.base.Cs = Cs) ∧ 0 ≤ M.U ∧ (∃ q : ℚ, M.U = q) ∧
      (∃ σ0 : ℝ, 0 < σ0 ∧ ∀ e ∈ M.entries, σ0 ≤ e.σ) ∧ H2MMenuDomR C M ε Nm := by
  sorry

/-- (M) `h2Mix_policy_done` (FrontierH2_Mix_Policy) with `m ≤ F`. It needs a copy of
`checkDecoded_nearby_assignment` with `minParts := max m (…)`; `F` grows with `minParts`
(FRONTIER_MIX_CHECK §4). -/
theorem h2Mix_policy_big (C : MixCert) (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ F : ℕ, m ≤ F ∧ 0 < F ∧ ∃ N0 : ℕ, ∀ (fam : Mix.UnitFam F) (anchor : ℕ),
      (∀ f, N0 ≤ (fam.U f).h) → UnitMatches C fam anchor →
      ∃ sel : fam.Cls → Fin F → PriceTreeReplay.MenuAction C.g C.tree,
        ∀ c, fam.ValidCls anchor c → PolicyGood C fam (sel c) c ε := by
  sorry

/-- (M) `h2Mix_pack_done` (FrontierH2_Mix_Pack) for the per-class entry map `entC` (through
`h2Q3EntryFn`) in place of `entryOf ∘ classRate`. The proof reads the entry of a group only
through domination of its valid class. -/
theorem h2Mix_pack_dec (C : MixCert) (Cp Cs ε : ℝ) (hε : 0 < ε) (M : H2MMenu) (F : ℕ) (hF : 0 < F)
    (hlen : 0 < M.entries.length) (hrate : M.rate = savedHighSparseReadBudget+4*ε)
    (hCsE : ∀ e ∈ M.entries, e.base.Cs = Cs) :
    ∃ N2 : ℕ, ∀ {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
      (hc : D.AnchorsCapped) {T : ℕ} (G : H2MGeom D hc F T) (hreq : ∀ z, D.request z < D.tags),
      G.Sized → (∀ τ f, N2 ≤ ((G.fam τ).U f).h) → (∀ τ, UnitMatches C (G.fam τ) D.anchor) →
      H2MDictPack M.U Cp Cs (ε/4) D →
      ∀ (sel : Sel C G) (smp : SmpAll C G sel),
      (∀ τ, (G.fam τ).SmpOK D.anchor (selPolicy C (sel τ)) (smp τ)) →
      (∀ τ c, (G.fam τ).ValidCls D.anchor c → PolicyGood C (G.fam τ) (sel τ c) c ε) →
      (∀ τ c, (G.fam τ).ValidCls D.anchor c →
        ClassCounts C (G.fam τ) D.anchor (sel τ) (smp τ) c ε) →
      ∀ (entC : ∀ τ, (G.fam τ).Cls → ℕ), (∀ τ c, (G.fam τ).ValidCls D.anchor c →
        ∃ h : entC τ c < M.entries.length,
          Dominates ε M.U M.rate (M.entries.get ⟨_, h⟩) (classRate C (G.fam τ) (sel τ c) c)) →
      H2MInventory M (h2Q3Owner C G sel smp hreq entC) := by
  sorry

/-- The corrected `h2Mix_owner`, with the per-class entry map. It returns the menu, the unit
count, the unit size and the margin, with these exports:
* the rational column exponent;
* `ε ≤ 1e-12` (so `η = ε/4 ≤ h2MEtaMax`);
* `cF ≤ ε·F` and `cF ≤ σ_e·F`;
* robust menu domination and existence of a policy good at `ε/2`, for the policy stage (its
  native rule reads both off a finite grid, `H2MMenuDomR`);
* the cost conclusion. -/
theorem h2Mix_owner_dec (C : MixCert) (Cp Cs : ℝ) (hCp : 0 < Cp) (hCs : 0 < Cs) (cF : ℝ) :
    ∃ (M : H2MMenu) (F Nh : ℕ) (ε : ℝ), 0 < F ∧ 0 < ε ∧ 0 ≤ M.U ∧ (∃ q : ℚ, M.U = q) ∧
      ε ≤ 1/10^12 ∧ cF ≤ ε*F ∧ (∀ e ∈ M.entries, cF ≤ e.σ*F) ∧ H2MMenuDomR C M ε Nh ∧
      H2MPolExists C F Nh (ε/2) ∧ H2MOwnerCost C Cp Cs M F Nh ε := by
  obtain ⟨ε,hε,hε12,M,Nm,hlen,hrate,hCsE,hU0,hUq,⟨σ0,hσ0,hσle⟩,⟨κ,hκ,hdom⟩⟩ :=
    h2Mix_menu_decR C Cp Cs hCp hCs
  obtain ⟨F,hmF,hF,N0,hpol⟩ := h2Mix_policy_big C (ε/2) (half_pos hε) (⌈cF/ε⌉₊+⌈cF/σ0⌉₊)
  obtain ⟨N1,hcnt⟩ := h2Mix_classCounts_done C ε hε F hF
  obtain ⟨N2,hpack⟩ := h2Mix_pack_dec C Cp Cs ε hε M F hF hlen hrate hCsE
  have hF1 : (⌈cF/ε⌉₊ : ℝ) ≤ F := by exact_mod_cast le_trans (Nat.le_add_right _ _) hmF
  have hF2 : (⌈cF/σ0⌉₊ : ℝ) ≤ F := by exact_mod_cast le_trans (Nat.le_add_left _ _) hmF
  have hcε : cF ≤ ε*F := by
    have := (Nat.le_ceil (cF/ε)).trans hF1
    rw [div_le_iff₀ hε] at this
    linarith
  have hcσ : cF ≤ σ0*F := by
    have := (Nat.le_ceil (cF/σ0)).trans hF2
    rw [div_le_iff₀ hσ0] at this
    linarith
  refine ⟨M,F,max (max N0 Nm) (max N1 N2),ε,hF,hε,hU0,hUq,hε12,hcε,
    fun e he => hcσ.trans (mul_le_mul_of_nonneg_right (hσle e he) (Nat.cast_nonneg _)),?_,?_,?_⟩
  · refine ⟨κ,hκ,fun fam anchor sel c hh hU hv hg => hdom fam anchor sel c
      (fun f => le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (hh f))) hU hv hg⟩
  · intro fam anchor hh hU
    exact hpol fam anchor (fun f => le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (hh f))) hU
  · intro x _ hp D hc T G hG hh hU hP sel hsel smp hsmp entC hent hreq
    exact hpack D hc G hreq hG (fun τ f => le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (hh τ f))) hU hP sel smp hsmp hsel
      (fun τ c hc' => hcnt (G.fam τ) D.anchor (fun f => le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (hh τ f))) (hU τ) (sel τ) (smp τ) (hsmp τ) c hc') entC hent

/-- (S/M) The b2 output from the last stage. The proof uses:
* the owner facts from `h2Mix_owner_correct` (proved; `SmpCorrect` holds for every input);
* the inventory from `H2MOwnerCost` on the regular set of `max Q.N (max Nb M.N)`, which implies
  regularity at `Q.N` (a2 facts), at `Nb` (b2 facts) and at `M.N`.

`H2MInventory` only reads `M.N` through the regularity test. -/
theorem h2Q3O_owned {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
    (hCost : H2MOwnerCost C Q.Cp Q.Cs M Q.F Q.Nh ε) (hU : Q.U = M.U) (hη : Q.η = ε/4)
    {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : H2Q3OMarg C Q Nb M ε ps lim x hp hn source plan b hb mem live r fr) :
    H2MOwned' (M.withN (max Q.N (max Nb M.N))) ps lim x hp hn source plan b hb mem live r fr := by
  sorry

/-! ## The native stages -/

/-- (shells, native L; sub-skeleton in FrontierH2_Q3_OwnerShells*) Catalogs per unit and depth;
shells and prefixes per request. The regular-set clock pays the greedy catalogs
(`≤ 9(n+2)·8^n` tests per parent, `MaskCatalog.localMaskStepCap`) and, per request and unit, a
scan of the catalogs (`≤ (L+2)²(n+2)^L·2^n` words): `2^{O(n_f)} = Dm^{O(|c|/F)}`, which must fit
`Dm^{1/(5·10^11)}` over the requests (`h2q3nic_absorb`). So, as for `samples`, the unit count
must be large: `h2Q3MargConst C ≤ ε·F` with `ε ≤ 10^{-11}`. -/
theorem frontierH2Q3O_shells (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1/10^11) (hFε : h2Q3MargConst C ≤ ε*Q.F) :
    Nonempty (H2QStage (H2ADicted' C Q ps) (H2Q3OCat C Q ps)) := by
  sorry

/-- (policy, native M; math L; sub-skeleton in FrontierH2_Q3_OwnerPolicy*) The computable policy
and entry rule: per class, the cell of its normalized profile `c f d / h_f` on a fixed grid, then
two constant tables (`H2MPolExists` at `ε/2` and `H2MMenuDomR` at a representative of the cell,
uniform continuity of the budget excesses and of the rates).
The regular-set facts need large instances, **and** the a2 facts: `Q.N ≤ Nb` (the geometry only
matches the certificate on the regular set of `Q.N`). -/
theorem frontierH2Q3O_policy (C : MixCert) (ps : PlanStage) (M : H2MMenu) (ε : ℝ) (F Nh : ℕ)
    (Cp Cs : ℝ) (hCost : H2MOwnerCost C Cp Cs M F Nh ε) (hDomR : H2MMenuDomR C M ε Nh)
    (hPolE : H2MPolExists C F Nh (ε/2)) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (Q : H2MDictReq) (Nb : ℕ), Q.F = F → Q.Nh = Nh → N₀ ≤ Nb → Q.N ≤ Nb →
      Nonempty (H2QStage (H2Q3OCat C Q ps) (H2Q3OPol C Q Nb M ε ps)) := by
  sorry

/-- (samples, native L; sub-skeleton in FrontierH2_Q3_Samples*) The fixed-point sampler
`smpFix` for every `(τ, valid c, f, prefix)`. It is correct and `SampleOK` on every valid class
for every input (`smpFix_ok`, feasibility from `ValidCls`). The clock needs `F` large: the
sampler enumerates `5^{n_f}` unit words, and `2^{O(n_f)} = Dm^{O(|c|/F)}` must fit
`Dm^{ε/4}` (`h2Q3MargConst C ≤ ε·F`, the same constant as marg). -/
theorem frontierH2Q3O_samples (C : MixCert) (ps : PlanStage) (M : H2MMenu) (ε : ℝ) (F : ℕ)
    (hε : 0 < ε) (hε1 : ε ≤ 1/10^11) (hFε : h2Q3MargConst C ≤ ε*F) :
    ∃ N₀ : ℕ, ∀ (Q : H2MDictReq) (Nb : ℕ), Q.F = F → N₀ ≤ Nb →
      Nonempty (H2QStage (H2Q3OPol C Q Nb M ε ps) (H2Q3OSmp C Q Nb M ε ps)) := by
  sorry

/-- (owners, native XL) Routes, group records with descriptors and key lists, anchor owners and
key slots.

`H2Q3ORoutesAt` includes the incidence bound `Σ z, |rl z| ≤ polyBound 64 32 [n]` on every input
(`marg` passes it on to `H2MTabsAt'`, which c1 needs off the regular set). Discharge it from
this stage's own clock and space bounds: the route lists are written by the stage.

The regular-set clock (selection work `Σ_g rows g·keys g·(Λ+1)·poly(sites)`, `h2Q3_rowKeyArea`)
needs the inventory of the explicit owner, so the stage takes the owner cost `hCost` (with
`Q.U = M.U`, `Q.η = ε/4`) and the unit-count bound `hFε`, `ε ≤ 10^{-11}` (sample lists are
`≤ 2·25^{n_f} ≤ Dm^{ε/8}`), exactly as `marg`. -/
theorem frontierH2Q3O_owners (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (hCost : H2MOwnerCost C Q.Cp Q.Cs M Q.F Q.Nh ε) (hU : Q.U = M.U)
    (hη : Q.η = ε/4) (hε : 0 < ε) (hε1 : ε ≤ 1/10^11) (hFε : h2Q3MargConst C ≤ ε*Q.F) :
    Nonempty (H2QStage (H2Q3OSmp C Q Nb M ε ps) (H2Q3ORoutes C Q Nb M ε ps)) := by
  sorry

/-- (marg, native XL) The compressed operands of every routed group. For every `(τ, valid c)`:
* pre-aggregate the bank into unit coordinates and pad it to the class profile;
* run the per-unit Kronecker pass in increasing ratio order, with outputs restricted to the
  keys that fit sampled words;
* copy the keys of every group.
Correct for every input: slices are taken by the words' own profiles, and off the regular set
there may be several. On the regular set (stage threshold `≥ max Q.N (max Nb (max M.N N₀))`) the
time is at most `K₀·(h2Q3MargWork + h2Env + 1)`, so `S.K ≤ K₀·(KM+1)`. -/
theorem frontierH2Q3O_marg (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (hε : 0 < ε) (hε1 : ε ≤ 1/10^11) (hFε : h2Q3MargConst C ≤ ε*Q.F) :
    ∃ K₀ : ℕ, ∀ KM N₀ : ℕ, H2Q3OMargCost C Q.Cp Q.Cs M Q.F Q.Nh ε KM N₀ →
      Q.U = M.U → Q.η = ε/4 →
      ∃ S : H2QStage (H2Q3ORoutes C Q Nb M ε ps) (H2Q3OMarg C Q Nb M ε ps), S.K ≤ K₀*(KM+1) := by
  sorry

/-! ## Composition (proved) -/

/-- (composition) b2' from the five stages and the two math parts. -/
theorem frontierH2Q3_owner_of_parts : type_of% @frontierH2Q3_owner := fun C ps Cp Cs hCp hCs => by
  obtain ⟨M,F,Nh,ε,hF,hε,hU0,hUq,hε12,hFε,hFσ,hDomR,hPolE,hCost⟩ :=
    h2Mix_owner_dec C Cp Cs hCp hCs (h2Q3MargConst C)
  have hε1 : ε ≤ 1/10^11 := hε12.trans (by norm_num)
  obtain ⟨KM,N₀,hMC⟩ := h2Q3O_margCost C Cp Cs M F Nh ε hCost hε hε1 hFε hFσ
  refine ⟨M.U,ε/4,F,Nh,div_pos hε (by norm_num),
    (by unfold h2MEtaMax; linarith),hU0,M.hUcap,hF,hUq,fun N => ?_⟩
  obtain ⟨N₂,hP⟩ := frontierH2Q3O_policy C ps M ε F Nh Cp Cs hCost hDomR hPolE hε
  obtain ⟨N₃,hS⟩ := frontierH2Q3O_samples C ps M ε F hε hε1 hFε
  let Q : H2MDictReq := ⟨M.U,Cp,Cs,ε/4,F,Nh,N⟩
  let Nb := max (max N₂ N₃) N
  obtain ⟨S₁⟩ := frontierH2Q3O_shells C Q ps ε hε hε1 hFε
  obtain ⟨S₂⟩ := hP Q Nb rfl rfl (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  obtain ⟨S₃⟩ := hS Q Nb rfl (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨S₄⟩ := frontierH2Q3O_owners C Q Nb M ε ps hCost rfl rfl hε hε1 hFε
  obtain ⟨K₀,hM⟩ := frontierH2Q3O_marg C Q Nb M ε ps hε hε1 hFε
  obtain ⟨S₅,-⟩ := hM KM N₀ hMC rfl rfl
  exact ⟨M.withN (max N (max Nb M.N)),⟨(S₁.seq (S₂.seq (S₃.seq (S₄.seq S₅)))).mapPost
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h2Q3O_owned (Q := Q) hCost rfl rfl h⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3_sorted_prefix_sum_le
#print axioms APSPResearch.Frontier.frontierH2Q3_owner_of_parts

end

/-! ### merged from `FrontierH2_MixLocal_SampleElig` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Eligible owners of one incidence

* `UnitAct.eligible_shaped`: an eligible owner word of an incidence has the routed shape.
* `UnitAct.eligCount_le_card`: an incidence has at least `eligCount` eligible owner words.
  The words are built from a `(w d)`-subset of the private sites of the key in every visible
  shell `d ≥ j`, with any letter on the chosen sites.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

/-- Distinct shells of a query with a history are disjoint. -/
private theorem sElig_shell_disj {q : Word U.n} {fp : Hist U.n} (h : U.fullPath q = some fp)
    {a b : Fin (U.L+1)} (hab : a ≠ b) : Disjoint (U.shell q a) (U.shell q b) := by
  have key : ∀ a b : Fin (U.L+1), a.val < b.val → Disjoint (U.shell q a) (U.shell q b) := by
    intro a b hab
    exact Finset.disjoint_of_subset_left (U.shell_sub_level h a (t := a.val+1) (by omega)
      (by omega)) (U.shell_disj_level h b (t := a.val+1) (by omega)).symm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
  · exact key _ _ hlt
  · exact (key _ _ hlt).symm

/-- Private and ordinary sites partition the unit. -/
private theorem sElig_priv_add_ord {n : ℕ} (w : Word n) :
    (privSet w).card + (ordSet w).card = n := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => w i = none)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem eligible_shaped (ρ : Fin (U.L+1) → ℕ) {q b : Word U.n} {p : A.Pre}
    (hinc : U.Inc ρ q b) (hp : A.prefixIdx q = some p) {ω : Word U.n}
    (he : A.Eligible p q (A.rawKey p b).1 ω) : A.ShapedW ρ p ω := by
  obtain ⟨hq, -, hdesc, hprof⟩ := hinc
  obtain ⟨fp, hfp⟩ := A.prefix_fullPath hp
  obtain ⟨hE, hγω, hw⟩ := he
  refine ⟨hE, ?_⟩
  have hEp := A.erased_sub_priv hp hfp
  have hqω : ∀ i l, q i = some l → ω i = some l := by
    intro i l hl
    have hiE : i ∉ A.erased p := fun hi => by
      have := hEp hi
      simp [privSet, hl] at this
    apply hγω
    rw [A.rawKey_fst]
    simp only [hiE, ↓reduceIte]
    exact hdesc i l hl
  have hsplit : (ordSet ω).card =
      (ordSet q).card + (Finset.univ.filter fun i => q i = none ∧ ω i ≠ none).card := by
    rw [ordSet, ← Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i => ω i ≠ none) (fun i => q i = none),
      Finset.filter_filter, Finset.filter_filter, add_comm]
    congr 2
    · apply Finset.filter_congr
      intro i _
      constructor
      · exact fun h => h.2
      · intro hqi
        refine ⟨?_, hqi⟩
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hqi
        rw [hqω i l hl]; simp
    · apply Finset.filter_congr
      intro i _
      exact And.comm
  have hshell := U.card_eq_sum_shell hfp (fun i => q i = none ∧ ω i ≠ none) A.j A.hj
    (by
      intro i hi
      refine ⟨by simp [privSet, hi.1], ?_⟩
      rw [← A.erased_eq hp hfp]
      exact fun h => hi.2 (hE i h))
  have hsum : ∑ d : Fin (U.L+1), ((U.shell q d).filter fun i => q i = none ∧ ω i ≠ none).card =
      ∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0 := by
    apply Finset.sum_congr rfl
    intro d _
    split_ifs with hd
    · have h1 : ((U.shell q d).filter fun i => q i = none ∧ ω i ≠ none) =
          (U.shell q d).filter fun i => ω i ≠ none := by
        apply Finset.filter_congr
        intro i hi
        have := U.shell_sub_priv hfp d hi
        simp only [privSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp [this]
      rw [h1]
      have h2 := resolved_split (U.shell q d) (A.rawKey p b).1 ω hγω
      rw [A.resolved_visible hp hfp d hd b, hw d hd] at h2
      have h3 : resolvedIn (U.shell q d) b = ρ d := congrFun hprof d
      rw [h3] at h2
      exact h2
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hP
      have hsub := U.shell_sub_level hfp d (t := A.j) (by omega) A.hj
      rw [← A.erased_eq hp hfp] at hsub
      exact hP.2 (hE i (hsub hi))
  have hq' := sElig_priv_add_ord q
  rw [hsplit, hshell, hsum]
  omega

theorem eligCount_le_card (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d)
    {q b : Word U.n} {p : A.Pre} (hinc : U.Inc ρ q b) (hp : A.prefixIdx q = some p) :
    A.eligCount ρ ≤ (Finset.univ.filter fun ω => A.Eligible p q (A.rawKey p b).1 ω).card := by
  clear hρ
  obtain ⟨hq, -, -, hprof⟩ := hinc
  obtain ⟨fp, hfp⟩ := A.prefix_fullPath hp
  set γ := (A.rawKey p b).1 with hγ
  let F : Fin (U.L+1) → Finset (Fin U.n) := fun d => (U.shell q d).filter fun i => γ i = none
  have hFcard : ∀ d : Fin (U.L+1), A.j ≤ d.val → (F d).card = U.shellSize d - ρ d := by
    intro d hd
    have h1 := Finset.card_filter_add_card_filter_not (s := U.shell q d) (fun i => γ i = none)
    have h2 : ((U.shell q d).filter fun i => ¬ γ i = none).card = ρ d := by
      rw [← congrFun hprof d]
      exact A.resolved_visible hp hfp d hd b
    rw [U.shell_card' hq hfp d] at h1
    simp only [F]
    omega
  let Ts : Finset (Fin (U.L+1) → Finset (Fin U.n)) :=
    Fintype.piFinset fun d => (F d).powersetCard (A.w d)
  let Uof : (Fin (U.L+1) → Finset (Fin U.n)) → Finset (Fin U.n) := fun T => Finset.univ.biUnion T
  let Wof : (Fin (U.L+1) → Finset (Fin U.n)) → Finset (Word U.n) := fun T =>
    Fintype.piFinset fun i => if i ∈ Uof T then Finset.univ.filter (fun l : Ltr => l ≠ none)
      else {γ i}
  have hTs : ∀ T ∈ Ts, ∀ d, T d ⊆ F d ∧ (T d).card = A.w d := by
    intro T hT d
    simp only [Ts, Fintype.mem_piFinset, Finset.mem_powersetCard] at hT
    exact hT d
  have hW : ∀ T ω, ω ∈ Wof T → ∀ i, (i ∈ Uof T → ω i ≠ none) ∧ (i ∉ Uof T → ω i = γ i) := by
    intro T ω hω i
    simp only [Wof, Fintype.mem_piFinset] at hω
    have := hω i
    constructor
    · intro hi
      simp only [hi, ↓reduceIte] at this
      simpa using this
    · intro hi
      simp only [hi, ↓reduceIte] at this
      simpa using this
  have hUγ : ∀ T ∈ Ts, ∀ i ∈ Uof T, γ i = none := by
    intro T hT i hi
    simp only [Uof, Finset.mem_biUnion, Finset.mem_univ, true_and] at hi
    obtain ⟨d, hd⟩ := hi
    have := (hTs T hT d).1 hd
    simp only [F, Finset.mem_filter] at this
    exact this.2
  have hU : ∀ T ∈ Ts, ∀ ω ∈ Wof T, ∀ i, i ∈ Uof T ↔ (γ i = none ∧ ω i ≠ none) := by
    intro T hT ω hω i
    constructor
    · intro hi
      exact ⟨hUγ T hT i hi, (hW T ω hω i).1 hi⟩
    · rintro ⟨h1, h2⟩
      by_contra hi
      exact h2 ((hW T ω hω i).2 hi ▸ h1)
  have hTd : ∀ T ∈ Ts, ∀ d i, i ∈ U.shell q d → (i ∈ Uof T ↔ i ∈ T d) := by
    intro T hT d i hi
    simp only [Uof, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d', hd'⟩
      by_cases hdd : d' = d
      · exact hdd ▸ hd'
      · have h1 := (hTs T hT d').1 hd'
        simp only [F, Finset.mem_filter] at h1
        exact absurd hi (Finset.disjoint_left.mp (sElig_shell_disj hfp hdd) h1.1)
    · exact fun h => ⟨d, h⟩
  -- every built word is eligible
  have hsub : Ts.biUnion Wof ⊆ Finset.univ.filter fun ω => A.Eligible p q γ ω := by
    intro ω hω
    simp only [Finset.mem_biUnion] at hω
    obtain ⟨T, hT, hωT⟩ := hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hnot : i ∉ Uof T := by
        intro hU'
        simp only [Uof, Finset.mem_biUnion, Finset.mem_univ, true_and] at hU'
        obtain ⟨d, hd⟩ := hU'
        have hdj : A.j ≤ d.val := by
          by_contra hlt
          have := (hTs T hT d).2
          rw [A.hw d (by omega), Finset.card_eq_zero] at this
          rw [this] at hd
          simp at hd
        have h1 := (hTs T hT d).1 hd
        simp only [F, Finset.mem_filter] at h1
        exact A.shell_disj_erased hp hfp d hdj i h1.1 hi
      rw [(hW T ω hωT i).2 hnot, hγ, A.rawKey_fst]
      simp only [hi, ↓reduceIte]
    · intro i l hl
      have hnot : i ∉ Uof T := fun h => by rw [hUγ T hT i h] at hl; simp at hl
      rw [(hW T ω hωT i).2 hnot, hl]
    · intro d hd
      rw [← (hTs T hT d).2]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, h⟩
        exact (hTd T hT d i hi).mp ((hU T hT ω hωT i).mpr h)
      · intro hi
        have h1 := (hTs T hT d).1 hi
        simp only [F, Finset.mem_filter] at h1
        exact ⟨h1.1, (hU T hT ω hωT i).mp ((hTd T hT d i h1.1).mpr hi)⟩
  -- the built words are counted exactly
  have hdisj : (Ts : Set (Fin (U.L+1) → Finset (Fin U.n))).PairwiseDisjoint Wof := by
    intro T1 hT1 T2 hT2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ω h1 h2
    apply hne
    funext d
    ext i
    by_cases hi : i ∈ U.shell q d
    · rw [← hTd T1 hT1 d i hi, ← hTd T2 hT2 d i hi, hU T1 hT1 ω h1, hU T2 hT2 ω h2]
    · have g : ∀ T ∈ Ts, i ∉ T d := fun T hT h => by
        have := (hTs T hT d).1 h
        simp only [F, Finset.mem_filter] at this
        exact hi this.1
      exact iff_of_false (g T1 hT1) (g T2 hT2)
  have hWcard : ∀ T ∈ Ts, (Wof T).card = 4 ^ A.wsum := by
    intro T hT
    have h4 : (Finset.univ.filter fun l : Ltr => l ≠ none).card = 4 := by decide
    have hUc : (Uof T).card = A.wsum := by
      simp only [Uof]
      rw [Finset.card_biUnion]
      · unfold wsum
        exact Finset.sum_congr rfl fun d _ => (hTs T hT d).2
      · intro d1 _ d2 _ hne
        exact Finset.disjoint_of_subset_left
          (fun i hi => (by simpa [F] using (hTs T hT d1).1 hi : i ∈ U.shell q d1 ∧ _).1)
          (Finset.disjoint_of_subset_right
            (fun i hi => (by simpa [F] using (hTs T hT d2).1 hi : i ∈ U.shell q d2 ∧ _).1)
            (sElig_shell_disj hfp hne))
    simp only [Wof, Fintype.card_piFinset]
    rw [← hUc]
    have : ∀ i, (if i ∈ Uof T then Finset.univ.filter (fun l : Ltr => l ≠ none)
        else {γ i}).card = if i ∈ Uof T then 4 else 1 := by
      intro i
      split_ifs
      · exact h4
      · rfl
    simp only [this, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hTscard : Ts.card = ∏ d : Fin (U.L+1),
      if A.j ≤ d.val then (U.shellSize d - ρ d).choose (A.w d) else 1 := by
    simp only [Ts, Fintype.card_piFinset, Finset.card_powersetCard]
    apply Finset.prod_congr rfl
    intro d _
    split_ifs with hd
    · rw [hFcard d hd]
    · rw [A.hw d (by omega), Nat.choose_zero_right]
  calc A.eligCount ρ = (Ts.biUnion Wof).card := by
        rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hWcard, Finset.sum_const,
          smul_eq_mul, hTscard]
        rfl
    _ ≤ _ := Finset.card_le_card hsub

end UnitAct

end APSPResearch.Mix

#print axioms APSPResearch.Mix.UnitAct.eligible_shaped
#print axioms APSPResearch.Mix.UnitAct.eligCount_le_card

end

/-! ### merged from `FrontierH2_MixLocal_SampleCap` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Per-key and per-query caps on shaped owner words

* `UnitAct.keyFits_card_le`: at most `aboveCount ρ` shaped words lie above one key.
* `UnitAct.routeOK_card_le`: at most `compatCount ρ` shaped words are routed for one query of
  prefix `p`.

Both inject the words into a choice of resolved sites plus a letter on each of them
(`sCap_fiber`, `sCap_biUnion_le`).
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

/-- Words equal to `γ` outside `T` and resolved on `T`. -/
private theorem sCap_fiber {n : ℕ} (γ : Word n) (T : Finset (Fin n)) :
    (Finset.univ.filter fun ω : Word n =>
      (∀ i, i ∉ T → ω i = γ i) ∧ ∀ i ∈ T, ω i ≠ none).card ≤ 4^T.card := by
  let f : Word n → (T → Bool × Bool) := fun ω i => (ω i.1).getD (false, false)
  have hinj : Set.InjOn f (Finset.univ.filter fun ω : Word n =>
      (∀ i, i ∉ T → ω i = γ i) ∧ ∀ i ∈ T, ω i ≠ none) := by
    intro ω hω ω' hω' he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hω hω'
    funext i
    by_cases hi : i ∈ T
    · have h1 := congrFun he ⟨i, hi⟩
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hω.2 i hi)
      obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.mp (hω'.2 i hi)
      simp only [f, ha, ha', Option.getD_some] at h1
      rw [ha, ha', h1]
    · rw [hω.1 i hi, hω'.1 i hi]
  calc _ ≤ (Finset.univ : Finset (T → Bool × Bool)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = 4^T.card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_coe]

/-- Words fixed by a choice `t ∈ 𝒯` of at most `K` resolved sites. -/
private theorem sCap_biUnion_le {n : ℕ} {ι : Type*} (X : Finset (Word n)) (γ : Word n)
    (𝒯 : Finset ι) (S : ι → Finset (Fin n)) (K : ℕ) (hK : ∀ t ∈ 𝒯, (S t).card ≤ K)
    (hX : ∀ ω ∈ X, ∃ t ∈ 𝒯, (∀ i, i ∉ S t → ω i = γ i) ∧ ∀ i ∈ S t, ω i ≠ none) :
    X.card ≤ 𝒯.card * 4^K := by
  have hsub : X ⊆ 𝒯.biUnion fun t => Finset.univ.filter fun ω : Word n =>
      (∀ i, i ∉ S t → ω i = γ i) ∧ ∀ i ∈ S t, ω i ≠ none := by
    intro ω hω
    obtain ⟨t, ht, h⟩ := hX ω hω
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun t ht => ?_
  exact (sCap_fiber γ (S t)).trans (Nat.pow_le_pow_right (by norm_num) (hK t ht))

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

/-- `keyFits_outside` for one shaped word, under the routed-capacity hypothesis. -/
private theorem sCap_keyFits_outside (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d)
    (p : A.Pre) (ω : Word U.n) (hS : A.ShapedW ρ p ω)
    {κ : RawKey U} (h : A.KeyFits ρ p ω κ) :
    (Finset.univ.filter fun i => i ∉ A.erased p ∧ κ.1 i = none).card = A.pout ρ := by
  obtain ⟨hE, hord⟩ := hS
  obtain ⟨h1, h2, h3, -, -⟩ := h
  let E := A.erased p
  let Nκ := Finset.univ.filter fun i => κ.1 i = none
  let Nω := Finset.univ.filter fun i => ω i = none
  let T := Finset.univ.filter fun i => κ.1 i = none ∧ ω i ≠ none
  have hsplit : Nκ = Nω ∪ T := by
    ext i
    simp only [Nκ, Nω, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk; by_cases hw : ω i = none
      · exact Or.inl hw
      · exact Or.inr ⟨hk, hw⟩
    · rintro (hw | ⟨hk, -⟩)
      · cases hk : κ.1 i with
        | none => rfl
        | some l => rw [h2 i l hk] at hw; exact absurd hw (by simp)
      · exact hk
  have hdisj : Disjoint Nω T := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Nω, T, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact hi'.2 hi
  have hNκ : Nκ.card = Nω.card + A.wsum := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    exact congrArg _ h3
  have hNω : Nω.card + (ordSet ω).card = U.n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin U.n)))
      (fun i => ω i = none)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hEsub : E ⊆ Nκ := by
    intro i hi
    simp only [Nκ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (h1 i hi).1
  have hset : (Finset.univ.filter fun i => i ∉ A.erased p ∧ κ.1 i = none) = Nκ \ E := by
    ext i
    simp only [Nκ, E, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hordE : (ordSet ω).card ≤ U.n - U.sizes A.j := by
    have hsub : ordSet ω ⊆ Eᶜ := by
      intro i hi
      simp only [ordSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_compl.mpr fun he => hi (hE i he)
    have := Finset.card_le_card hsub
    rwa [Finset.card_compl, Fintype.card_fin, A.erased_card p] at this
  let R := ∑ d : Fin (U.L+1), (if A.j ≤ d.val then ρ d else 0)
  have hsumRW : (∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0) = R + A.wsum := by
    rw [A.wsum_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp
  have hpout : A.pout ρ + R = U.h - U.sizes A.j := by
    rw [← U.sum_shellSize A.j A.hj]
    unfold pout
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs with hd
    · have := hρ d hd; omega
    · rfl
  rw [hset, Finset.card_sdiff_of_subset hEsub, hNκ, A.erased_card p]
  rw [hsumRW] at hord
  have := U.hh
  omega

theorem keyFits_card_le (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d)
    (p : A.Pre) (κ : RawKey U) :
    (Finset.univ.filter fun ω => A.ShapedW ρ p ω ∧ A.KeyFits ρ p ω κ).card ≤ A.aboveCount ρ := by
  rcases Finset.eq_empty_or_nonempty
      (Finset.univ.filter fun ω => A.ShapedW ρ p ω ∧ A.KeyFits ρ p ω κ) with he | ⟨ω0, hω0⟩
  · rw [he]; exact Nat.zero_le _
  have hω0' := (Finset.mem_filter.mp hω0).2
  have hP := A.sCap_keyFits_outside ρ hρ p ω0 hω0'.1 hω0'.2
  refine (sCap_biUnion_le _ κ.1
    ((Finset.univ.filter fun i => i ∉ A.erased p ∧ κ.1 i = none).powersetCard A.wsum) id
    A.wsum ?_ ?_).trans_eq ?_
  · intro t ht; exact (Finset.mem_powersetCard.mp ht).2.le
  · intro ω hω
    obtain ⟨-, hK⟩ := (Finset.mem_filter.mp hω).2
    refine ⟨Finset.univ.filter fun i => κ.1 i = none ∧ ω i ≠ none, ?_, ?_, ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨?_, hK.2.2.1⟩
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨fun he => hi.2 (hK.1 i he).2, hi.1⟩
    · intro i hi
      simp only [id, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hi
      cases hk : κ.1 i with
      | none => rw [hi hk]
      | some l => exact hK.2.1 i l hk
    · intro i hi
      simp only [id, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi.2
  · rw [Finset.card_powersetCard, hP]; rfl

/-- A private site of `q` outside the erased mask lies in a visible shell. -/
private theorem sCap_mem_shell {q : Word U.n} {p : A.Pre} {fp : Hist U.n}
    (hp : A.prefixIdx q = some p) (hfp : U.fullPath q = some fp) {i : Fin U.n}
    (hqi : q i = none) (hiE : i ∉ A.erased p) :
    ∃ d : Fin (U.L+1), A.j ≤ d.val ∧ i ∈ U.shell q d := by
  have hc := U.card_eq_sum_shell hfp (fun x => x = i) A.j A.hj (by
    intro x hx; subst hx
    refine ⟨by simp [privSet, hqi], ?_⟩
    rw [← A.erased_eq hp hfp]; exact hiE)
  have h1 : (Finset.univ.filter fun x => x = i).card = 1 :=
    Finset.card_eq_one.mpr ⟨i, by ext; simp⟩
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← hc, h1]; norm_num)
  obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp hd
  obtain ⟨hxs, rfl⟩ := Finset.mem_filter.mp hx
  refine ⟨d, ?_, hxs⟩
  by_contra hlt
  have := U.shell_sub_level hfp d (t := A.j) (by omega) A.hj hxs
  rw [← A.erased_eq hp hfp] at this
  exact hiE this

/-- A shaped routed word forces the query to have `h` private sites. -/
private theorem sCap_priv_card (ρ : Fin (U.L+1) → ℕ) {q ω : Word U.n} {p : A.Pre}
    {fp : Hist U.n} (hp : A.prefixIdx q = some p) (hfp : U.fullPath q = some fp)
    (hS : A.ShapedW ρ p ω) (hR : A.RouteOK ρ p q ω) : (privSet q).card = U.h := by
  obtain ⟨-, hord⟩ := hS
  obtain ⟨hE, hdesc, hres⟩ := hR
  have h1 : (ordSet ω).card =
      (ordSet q).card + (Finset.univ.filter fun i => ω i ≠ none ∧ q i = none).card := by
    rw [ordSet, ← Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i => ω i ≠ none) (fun i => q i ≠ none),
      Finset.filter_filter, Finset.filter_filter]
    congr 1
    · congr 1; ext i; simp only [ordSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; refine ⟨?_, h⟩
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp h
        rw [hdesc i l hl]; simp
    · congr 1; ext i; simp
  have h2 : (Finset.univ.filter fun i => ω i ≠ none ∧ q i = none).card =
      ∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0 := by
    rw [U.card_eq_sum_shell hfp _ A.j A.hj ?_]
    · refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hd
      · rw [← hres d hd]; unfold resolvedIn; congr 1
        apply Finset.filter_congr
        intro i hi
        have := U.shell_sub_priv hfp d hi
        simp only [privSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp [this]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi hc
        have hiE : i ∈ A.erased p := by
          rw [A.erased_eq hp hfp]; exact U.shell_sub_level hfp d (by omega) A.hj hi
        exact hc.1 (hE i hiE)
    · intro i hi
      refine ⟨by simp [privSet, hi.2], ?_⟩
      rw [← A.erased_eq hp hfp]
      exact fun hiE => hi.1 (hE i hiE)
  have h3 : (ordSet q).card + (privSet q).card = U.n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin U.n)))
      (fun i => q i ≠ none)
    simp only [not_not, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have := U.hh
  omega

theorem routeOK_card_le (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d)
    {p : A.Pre} {q : Word U.n} (hp : A.prefixIdx q = some p) :
    (Finset.univ.filter fun ω => A.ShapedW ρ p ω ∧ A.RouteOK ρ p q ω).card ≤ A.compatCount ρ := by
  obtain ⟨fp, hfp⟩ := A.prefix_fullPath hp
  rcases Finset.eq_empty_or_nonempty
      (Finset.univ.filter fun ω => A.ShapedW ρ p ω ∧ A.RouteOK ρ p q ω) with he | ⟨ω0, hω0⟩
  · rw [he]; exact Nat.zero_le _
  have hq : (privSet q).card = U.h :=
    A.sCap_priv_card ρ hp hfp (Finset.mem_filter.mp hω0).2.1 (Finset.mem_filter.mp hω0).2.2
  let 𝒯 : Finset ((d : Fin (U.L+1)) → Finset (Fin U.n)) := Fintype.piFinset fun d =>
    if A.j ≤ d.val then (U.shell q d).powersetCard (ρ d + A.w d) else {∅}
  refine (sCap_biUnion_le _ q 𝒯 (fun t => Finset.univ.biUnion t)
    (∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0) ?_ ?_).trans_eq ?_
  · intro t ht
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d _ => ?_)
    have := Fintype.mem_piFinset.mp ht d
    split_ifs at this ⊢ with hd
    · exact (Finset.mem_powersetCard.mp this).2.le
    · rw [Finset.mem_singleton.mp this]; simp
  · intro ω hω
    obtain ⟨-, hE, hdesc, hres⟩ := (Finset.mem_filter.mp hω).2
    refine ⟨fun d => if A.j ≤ d.val then (U.shell q d).filter fun i => ω i ≠ none else ∅,
      ?_, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun d => ?_
      split_ifs with hd
      · exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hres d hd⟩
      · exact Finset.mem_singleton_self _
    · intro i hi
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hi
      cases hqi : q i with
      | some l => exact hdesc i l hqi
      | none =>
        by_cases hiE : i ∈ A.erased p
        · exact hE i hiE
        · obtain ⟨d, hd, hid⟩ := A.sCap_mem_shell hp hfp hqi hiE
          have := hi d
          simp only [hd, ite_true, Finset.mem_filter, not_and, not_not] at this
          exact this hid
    · intro i hi
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hi
      obtain ⟨d, hd⟩ := hi
      split_ifs at hd
      · exact (Finset.mem_filter.mp hd).2
      · simp at hd
  · unfold compatCount
    congr 1
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun d _ => ?_
    split_ifs
    · rw [Finset.card_powersetCard, U.shell_card' hq hfp]
    · rfl

end UnitAct

end APSPResearch.Mix

#print axioms APSPResearch.Mix.UnitAct.keyFits_card_le
#print axioms APSPResearch.Mix.UnitAct.routeOK_card_le

end

/-! ### merged from `FrontierH2_MixLocal_SampleGreedy` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Greedy derandomization with a pessimistic estimator (generic)

Candidates `xs : List α` are decided one by one. A candidate is included iff that does not
raise the potential `phi`. The potential is the conditional expectation, under independent
inclusion with probability `π`, of
* one term per cover set `c`: the indicator that `c` stays uncovered, and
* one term per capped set `(a, t)`: `2^(X_a - t)`, where `X_a` counts included members of `a`.

`phi S (x :: rest) = (1-π)·phi S rest + π·phi (x :: S) rest`, so the greedy choice never
raises `phi`. If it starts below `1`, every cover set is hit and every cap holds
(`run_spec`). `complete` adds the first member of every cover set still missed. It is a
no-op when everything is already covered, and it makes the sample a cover for every input.

Everything here is computable: exact `ℚ` arithmetic, `List.countP`, `List.any`.
-/

namespace APSPResearch.Mix.Greedy

variable {α : Type*}

/-- The pessimistic estimator. `S`: included so far; `rest`: undecided. -/
def phi (π : ℚ) (covers : List (α → Bool)) (caps : List ((α → Bool) × ℕ))
    (S rest : List α) : ℚ :=
  (covers.map fun c => if S.any c then 0 else (1-π)^(rest.countP c)).sum +
  (caps.map fun a => 2^(S.countP a.1) * (1+π)^(rest.countP a.1) / 2^a.2).sum

/-- The greedy pass. -/
def run (π : ℚ) (covers : List (α → Bool)) (caps : List ((α → Bool) × ℕ)) :
    List α → List α → List α
  | S, [] => S
  | S, x :: rest =>
    if phi π covers caps (x :: S) rest ≤ phi π covers caps S rest then
      run π covers caps (x :: S) rest
    else run π covers caps S rest

/-- Cover completion: add the first candidate of every cover set that is still missed. -/
def complete (covers : List (α → Bool)) (xs S : List α) : List α :=
  covers.foldl (fun S c => if S.any c then S else
    match xs.find? c with
    | some x => x :: S
    | none => S) S

theorem phi_cons (π : ℚ) (covers : List (α → Bool)) (caps : List ((α → Bool) × ℕ))
    (S : List α) (x : α) (rest : List α) :
    phi π covers caps S (x :: rest) =
      (1-π) * phi π covers caps S rest + π * phi π covers caps (x :: S) rest := by
  unfold phi
  have hc : ∀ c : α → Bool,
      (if S.any c then 0 else (1-π)^((x :: rest).countP c)) =
        (1-π) * (if S.any c then 0 else (1-π)^(rest.countP c)) +
          π * (if (x :: S).any c then 0 else (1-π)^(rest.countP c)) := by
    intro c
    by_cases hS : S.any c = true
    · have : (x :: S).any c = true := by simp [List.any_cons, hS]
      simp [hS, this]
    · simp only [Bool.not_eq_true] at hS
      by_cases hx : c x = true
      · have : (x :: S).any c = true := by simp [List.any_cons, hx]
        simp [hS, this, List.countP_cons_of_pos hx, pow_succ]
        ring
      · simp only [Bool.not_eq_true] at hx
        have : (x :: S).any c = false := by simp [List.any_cons, hx, hS]
        have hx' : ¬ c x = true := by rw [hx]; simp
        simp only [hS, this, List.countP_cons_of_neg hx', Bool.false_eq_true, ↓reduceIte]
        ring
  have hk : ∀ a : (α → Bool) × ℕ,
      2^(S.countP a.1) * (1+π)^((x :: rest).countP a.1) / 2^a.2 =
        (1-π) * (2^(S.countP a.1) * (1+π)^(rest.countP a.1) / 2^a.2) +
          π * (2^((x :: S).countP a.1) * (1+π)^(rest.countP a.1) / 2^a.2) := by
    intro a
    by_cases hx : a.1 x = true
    · rw [List.countP_cons_of_pos hx, List.countP_cons_of_pos hx]
      ring
    · rw [List.countP_cons_of_neg hx, List.countP_cons_of_neg hx]
      ring
  rw [List.map_congr_left (fun c _ => hc c), List.map_congr_left (fun a _ => hk a)]
  simp only [List.sum_map_add, List.sum_map_mul_left]
  ring

theorem run_phi (π : ℚ) (h0 : 0 ≤ π) (h1 : π ≤ 1) (covers : List (α → Bool))
    (caps : List ((α → Bool) × ℕ)) :
    ∀ (rest S : List α), phi π covers caps (run π covers caps S rest) [] ≤
      phi π covers caps S rest := by
  intro rest
  induction rest with
  | nil => intro S; simp [run]
  | cons x rest ih =>
    intro S
    rw [phi_cons]
    simp only [run]
    split_ifs with hle
    · refine (ih _).trans ?_
      nlinarith
    · refine (ih _).trans ?_
      push Not at hle
      nlinarith

theorem run_mem (π : ℚ) (covers : List (α → Bool)) (caps : List ((α → Bool) × ℕ)) :
    ∀ (rest S : List α) (x : α), x ∈ run π covers caps S rest → x ∈ S ∨ x ∈ rest := by
  intro rest
  induction rest with
  | nil => intro S x hx; exact Or.inl hx
  | cons y rest ih =>
    intro S x hx
    simp only [run] at hx
    split_ifs at hx
    · rcases ih _ _ hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases ih _ _ hx with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- A potential below `1` at the end means: every cover set is hit and every cap holds. -/
theorem phi_lt_one {π : ℚ} {covers : List (α → Bool)}
    {caps : List ((α → Bool) × ℕ)} {R : List α} (h : phi π covers caps R [] < 1) :
    (∀ c ∈ covers, R.any c = true) ∧ (∀ a ∈ caps, R.countP a.1 < a.2) := by
  unfold phi at h
  simp only [List.countP_nil, pow_zero, mul_one] at h
  have hA : 0 ≤ (covers.map fun c => if R.any c then (0:ℚ) else 1).sum := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
    split_ifs <;> norm_num
  have hB : 0 ≤ (caps.map fun a => (2:ℚ)^(R.countP a.1) / 2^a.2).sum := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
    positivity
  constructor
  · intro c hc
    by_contra hne
    have hle := List.single_le_sum (l := covers.map fun c =>
        if R.any c then (0:ℚ) else 1) (by
      intro y hy
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
      split_ifs <;> norm_num) _ (List.mem_map_of_mem hc)
    simp only [hne, ↓reduceIte] at hle
    linarith
  · intro a ha
    have hle := List.single_le_sum (l := caps.map fun a =>
        (2:ℚ)^(R.countP a.1) / 2^a.2) (by
      intro y hy
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
      positivity) _ (List.mem_map_of_mem ha)
    have hlt : (2:ℚ)^(R.countP a.1) / 2^a.2 < 1 := by linarith
    rw [div_lt_one (by positivity)] at hlt
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp hlt

/-- The greedy pass meets every cover set and every cap if the start potential is below `1`. -/
theorem run_spec {π : ℚ} (h0 : 0 ≤ π) (h1 : π ≤ 1) {covers : List (α → Bool)}
    {caps : List ((α → Bool) × ℕ)} {xs : List α} (h : phi π covers caps [] xs < 1) :
    (∀ c ∈ covers, (run π covers caps [] xs).any c = true) ∧
      (∀ a ∈ caps, (run π covers caps [] xs).countP a.1 < a.2) :=
  phi_lt_one ((run_phi π h0 h1 covers caps xs []).trans_lt h)

theorem complete_mem (covers : List (α → Bool)) (xs : List α) :
    ∀ (S : List α) (x : α), x ∈ complete covers xs S → x ∈ S ∨ x ∈ xs := by
  unfold complete
  induction covers with
  | nil => intro S x hx; exact Or.inl hx
  | cons c cs ih =>
    intro S x hx
    simp only [List.foldl_cons] at hx
    rcases ih _ x hx with h | h
    · split_ifs at h
      · exact Or.inl h
      · split at h
        · rename_i y hy
          rcases List.mem_cons.mp h with rfl | h
          · exact Or.inr (List.mem_of_find?_eq_some hy)
          · exact Or.inl h
        · exact Or.inl h
    · exact Or.inr h

theorem complete_of_covered (covers : List (α → Bool)) (xs : List α) :
    ∀ S : List α, (∀ c ∈ covers, S.any c = true) → complete covers xs S = S := by
  unfold complete
  induction covers with
  | nil => intro S _; rfl
  | cons c cs ih =>
    intro S hS
    simp only [List.foldl_cons, hS c (List.mem_cons_self ..), ↓reduceIte]
    exact ih S fun c' hc' => hS c' (List.mem_cons_of_mem _ hc')

/-- Completion covers every cover set that has a candidate. -/
theorem complete_covers (covers : List (α → Bool)) (xs : List α) :
    ∀ S : List α, ∀ c ∈ covers, (∃ x ∈ xs, c x = true) →
      (complete covers xs S).any c = true := by
  have hmono : ∀ (cs : List (α → Bool)) (S : List α) (c : α → Bool), S.any c = true →
      (cs.foldl (fun S c => if S.any c then S else
        match xs.find? c with
        | some x => x :: S
        | none => S) S).any c = true := by
    intro cs
    induction cs with
    | nil => intro S c h; exact h
    | cons c' cs ih =>
      intro S c h
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · exact h
      · split
        · simp [List.any_cons, h]
        · exact h
  unfold complete
  intro S c hc hx
  induction covers generalizing S with
  | nil => simp at hc
  | cons c' cs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hc with rfl | hc'
    · apply hmono
      split_ifs with hS
      · exact hS
      · obtain ⟨x, hx, hcx⟩ := hx
        have hsome : (xs.find? c).isSome := List.find?_isSome.mpr ⟨x, hx, hcx⟩
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
        simp only [hy, List.any_cons, List.find?_some hy, Bool.true_or]
    · exact ih _ hc'

end APSPResearch.Mix.Greedy

#print axioms APSPResearch.Mix.Greedy.run_spec
#print axioms APSPResearch.Mix.Greedy.complete_covers

end

/-! ### merged from `FrontierH2_MixLocal_SampleAlg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The deterministic sampler `UnitAct.smpOf`

Explicit and choice-free. Words are enumerated in base 5 (`allWords`, not `Finset.toList`).
For each prefix `p`:
* candidates: the shaped words of `p` (`cands`);
* cover sets: the eligible owners of every local incidence `(q, b)` of prefix `p`
  (`coverList`);
* caps: per key word `k`, the owners fitting `(k, canonKey)`, with threshold `tK`; per query
  `q` of prefix `p`, its routed owners, with threshold `tR` (`capList`);
* rate `π = 1/K`, `K = max 1 (elig / (4n+2))`.

The sample is greedy completion (`Greedy.complete`) of the greedy pessimistic-estimator pass
(`Greedy.run`).
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

/-- The five letters, in a fixed order. -/
def ltrs : List Ltr :=
  [none, some (false, false), some (false, true), some (true, false), some (true, true)]

theorem mem_ltrs (l : Ltr) : l ∈ ltrs := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [ltrs]

theorem nodup_ltrs : ltrs.Nodup := by decide

/-- All words of length `n`, in base-5 order. -/
def allWords : (n : ℕ) → List (Word n)
  | 0 => [Fin.elim0]
  | n+1 => ltrs.flatMap fun l => (allWords n).map fun w => Fin.cons l w

theorem mem_allWords : ∀ {n : ℕ} (w : Word n), w ∈ allWords n
  | 0, w => by
    simp only [allWords, List.mem_singleton]
    funext i; exact i.elim0
  | n+1, w => by
    simp only [allWords, List.mem_flatMap, List.mem_map]
    exact ⟨w 0, mem_ltrs _, Fin.tail w, mem_allWords _, Fin.cons_self_tail w⟩

theorem nodup_allWords : ∀ n : ℕ, (allWords n).Nodup
  | 0 => by simp [allWords]
  | n+1 => by
    simp only [allWords]
    rw [List.nodup_flatMap]
    refine ⟨fun l _ => (nodup_allWords n).map (fun a b h => Fin.cons_right_injective (α := fun _ => Ltr) l h), ?_⟩
    refine nodup_ltrs.pairwise_of_forall_ne fun l _ l' _ hne => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨w', -, hw'⟩ := List.mem_map.mp hx'
    have := congrFun hw' 0
    simp at this
    exact hne this.symm

theorem length_allWords : ∀ n : ℕ, (allWords n).length = 5 ^ n
  | 0 => rfl
  | n+1 => by
    simp only [allWords, List.length_flatMap, List.length_map, length_allWords n]
    simp [ltrs, pow_succ]; ring

/-- Counting along the enumeration is counting in the finite type. -/
theorem countP_allWords {n : ℕ} (P : Word n → Prop) [DecidablePred P] :
    (allWords n).countP (fun w => decide (P w)) = (Finset.univ.filter P).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_allWords n).filter _)]
  congr 1
  ext w
  simp [mem_allWords]

/-- Count of a finset-filter of a list, against `countP`. -/
theorem card_toFinset_filter_le {β : Type*} [DecidableEq β] (l : List β) (P : β → Prop)
    [DecidablePred P] : (l.toFinset.filter P).card ≤ l.countP (fun x => decide (P x)) := by
  rw [List.countP_eq_length_filter]
  calc (l.toFinset.filter P).card = (l.filter (fun x => decide (P x))).toFinset.card := by
        congr 1; ext x; simp
    _ ≤ _ := List.toFinset_card_le _

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

/-- Candidates of prefix `p`: the shaped words. -/
def cands (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) : List (Word U.n) :=
  (allWords U.n).filter fun ω => decide (A.ShapedW ρ p ω)

/-- Cover sets of prefix `p`: eligible owners of each incidence `(q, b)` of prefix `p`. -/
def coverList (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) : List (Word U.n → Bool) :=
  (allWords U.n).flatMap fun q => (allWords U.n).filterMap fun b =>
    if U.Inc ρ q b ∧ A.prefixIdx q = some p then
      some (fun ω => decide (A.Eligible p q (A.rawKey p b).1 ω))
    else none

/-- The erased counts of every key that fits a word. -/
def canonKey (ρ : Fin (U.L+1) → ℕ) : Fin (U.L+1) → Fin (U.n+1) :=
  fun d => if d.val < A.j then ⟨ρ d % (U.n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ else 0

/-- Copy threshold: `⌊Λ (above + elig) / elig⌋ + 1`. -/
def tK (ρ : Fin (U.L+1) → ℕ) : ℕ :=
  listFactor U * (A.aboveCount ρ + A.eligCount ρ) / A.eligCount ρ + 1

/-- Route threshold: `⌊Λ (compat + elig) / elig⌋ + 1`. -/
def tR (ρ : Fin (U.L+1) → ℕ) : ℕ :=
  listFactor U * (A.compatCount ρ + A.eligCount ρ) / A.eligCount ρ + 1

/-- Capped sets of prefix `p`: copies of each key, routes of each query of prefix `p`. -/
def capList (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) : List ((Word U.n → Bool) × ℕ) :=
  (allWords U.n).map (fun k => (fun ω => decide (A.KeyFits ρ p ω (k, A.canonKey ρ)), A.tK ρ)) ++
  (allWords U.n).filterMap fun q =>
    if A.prefixIdx q = some p then some (fun ω => decide (A.RouteOK ρ p q ω), A.tR ρ) else none

/-- The rate denominator `K = max 1 (elig / (4n+2))`. -/
def rateK (ρ : Fin (U.L+1) → ℕ) : ℕ := max 1 (A.eligCount ρ / (4 * U.n + 2))

/-- The deterministic sample. -/
def smpOf (ρ : Fin (U.L+1) → ℕ) : A.Sample := fun p =>
  Greedy.complete (A.coverList ρ p) (A.cands ρ p)
    (Greedy.run (1 / (A.rateK ρ : ℚ)) (A.coverList ρ p) (A.capList ρ p) [] (A.cands ρ p))

end UnitAct

end APSPResearch.Mix

#print axioms APSPResearch.Mix.UnitAct.smpOf

end

/-! ### merged from `FrontierH2_MixLocal_SampleBound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Numerical bounds for the start potential of the sampler

With `c = 4n+2` and `K = max 1 (e / c)`:
* `cover_bound`: `25^n (1 - 1/K)^e < 1/4` (at most `25^n` incidences, each with `≥ e` eligible
  candidates);
* `cap_bound`: `5^n (1 + 1/K)^X / 2^(⌊Λ (X+e)/e⌋ + 1) < 1/4` when `Λ ≥ 16n+8` (at most `5^n`
  capped sets, each with `≤ X` candidates);
* `listFactor_ge`: `Λ = (n+2)^(L+8) ≥ 16n+8`.

All three use crude estimates only: `2.7 < e < 2.72`, `1 + x ≤ exp x`.
-/

namespace APSPResearch.Mix.SampleBound

open Real

theorem exp_one_gt : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9

theorem exp_one_lt : exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)

theorem exp_nat (k : ℕ) : exp (k : ℝ) = exp 1 ^ k := by
  rw [← Real.exp_nat_mul, mul_one]

theorem rateK_spec (n e : ℕ) (he : 1 ≤ e) :
    1 ≤ max 1 (e / (4*n+2)) ∧ e ≤ 2 * (4*n+2) * max 1 (e / (4*n+2)) := by
  refine ⟨le_max_left _ _, ?_⟩
  have h1 := Nat.lt_div_mul_add (a := e) (b := 4*n+2) (by omega)
  rcases Nat.eq_zero_or_pos (e / (4*n+2)) with h0 | hpos
  · have hm : max 1 (e / (4*n+2)) = 1 := by rw [h0]; rfl
    rw [h0] at h1; rw [hm]; omega
  · rw [max_eq_right hpos]; nlinarith

theorem cover_bound (n e : ℕ) (he : 1 ≤ e) :
    (25:ℝ)^n * (1 - 1/((max 1 (e / (4*n+2)) : ℕ) : ℝ))^e < 1/4 := by
  set K := max 1 (e / (4*n+2)) with hK
  rcases Nat.lt_or_ge (e / (4*n+2)) 2 with hsmall | hbig
  · have hK1 : K = 1 := by rw [hK]; omega
    rw [hK1]
    simp [zero_pow (by omega : e ≠ 0)]
  · have hKe : K = e / (4*n+2) := by rw [hK]; omega
    have hKe' : K * (4*n+2) ≤ e := by rw [hKe]; exact Nat.div_mul_le_self _ _
    have hKpos : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hb0 : (0:ℝ) ≤ 1 - 1/K := by
      rw [sub_nonneg, div_le_one hKpos]; exact_mod_cast (show 1 ≤ K by omega)
    have hb1 : 1 - 1/(K:ℝ) ≤ 1 := by
      have : (0:ℝ) ≤ 1/K := by positivity
      linarith
    have hstep1 : (1 - 1/(K:ℝ))^e ≤ (1 - 1/(K:ℝ))^(K*(4*n+2)) :=
      pow_le_pow_of_le_one hb0 hb1 hKe'
    have hstep2 : (1 - 1/(K:ℝ))^(K*(4*n+2)) ≤ exp (-(4*n+2 : ℝ)) := by
      have hle : 1 - 1/(K:ℝ) ≤ exp (-(1/K)) := by
        have := Real.add_one_le_exp (-(1/(K:ℝ))); linarith
      calc (1 - 1/(K:ℝ))^(K*(4*n+2)) ≤ (exp (-(1/K)))^(K*(4*n+2)) :=
            pow_le_pow_left₀ hb0 hle _
        _ = exp (-(4*n+2 : ℝ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          field_simp
    have h25 : (25:ℝ)^n ≤ exp (4*n) := by
      have h : (25:ℝ) ≤ exp 4 := by
        have := exp_nat 4
        push_cast at this
        rw [this]
        have := exp_one_gt
        nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) this.le 4]
      calc (25:ℝ)^n ≤ (exp 4)^n := pow_le_pow_left₀ (by norm_num) h _
        _ = exp (4*n) := by rw [← Real.exp_nat_mul]; ring_nf
    have h2 : exp (-2 : ℝ) < 1/4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have := exp_nat 2
      push_cast at this
      rw [this]
      have := exp_one_gt
      nlinarith
    calc (25:ℝ)^n * (1 - 1/(K:ℝ))^e ≤ exp (4*n) * exp (-(4*n+2 : ℝ)) :=
          mul_le_mul h25 (hstep1.trans hstep2) (pow_nonneg hb0 _) (Real.exp_pos _).le
      _ = exp (-2) := by rw [← Real.exp_add]; ring_nf
      _ < 1/4 := h2

theorem cap_bound (n e X Λ : ℕ) (he : 1 ≤ e) (hΛ : 16*n+8 ≤ Λ) :
    (5:ℝ)^n * (1 + 1/((max 1 (e / (4*n+2)) : ℕ) : ℝ))^X / 2^(Λ*(X+e)/e + 1) < 1/4 := by
  set K := max 1 (e / (4*n+2)) with hK
  obtain ⟨hK1, hKe⟩ := rateK_spec n e he
  rw [← hK] at hK1 hKe
  set t := Λ*(X+e)/e + 1 with ht
  have hKpos : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hepos : (0:ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  -- (1 + 1/K)^X ≤ exp (X/K) ≤ exp (2(4n+2) X / e)
  have hA : (1 + 1/(K:ℝ))^X ≤ exp ((2*(4*n+2) : ℝ) * (X/e)) := by
    have h1 : 1 + 1/(K:ℝ) ≤ exp (1/K) := by
      have := Real.add_one_le_exp (1/(K:ℝ)); linarith
    have h2 : (1:ℝ)/K ≤ 2*(4*n+2)/e := by
      rw [div_le_div_iff₀ hKpos hepos]
      have : (e:ℝ) ≤ 2*(4*n+2)*K := by exact_mod_cast hKe
      linarith
    calc (1 + 1/(K:ℝ))^X ≤ (exp (1/K))^X := pow_le_pow_left₀ (by positivity) h1 _
      _ = exp (X * (1/K)) := by rw [← Real.exp_nat_mul]
      _ ≤ exp ((2*(4*n+2) : ℝ) * (X/e)) := by
        apply Real.exp_le_exp.mpr
        have hX : (0:ℝ) ≤ X := Nat.cast_nonneg _
        calc (X:ℝ) * (1/K) ≤ X * (2*(4*n+2)/e) := mul_le_mul_of_nonneg_left h2 hX
          _ = _ := by ring
  -- t ≥ Λ (X/e + 1)
  have hT : (Λ:ℝ) * (X/e + 1) ≤ t := by
    have h := Nat.lt_div_mul_add (a := Λ*(X+e)) (b := e) (by omega)
    have h' : ((Λ*(X+e) : ℕ) : ℝ) ≤ ((Λ*(X+e)/e : ℕ) : ℝ) * e + e := by
      exact_mod_cast h.le
    have : (Λ:ℝ) * (X/e + 1) = ((Λ*(X+e) : ℕ) : ℝ) / e := by
      push_cast; field_simp
    rw [this, div_le_iff₀ hepos, ht]
    push_cast at h' ⊢
    linarith
  -- 2^t ≥ exp (t/2)
  have hB : exp ((t:ℝ)/2) ≤ 2^t := by
    have h : exp (1/2 : ℝ) ≤ 2 := by
      have hsq : exp (1/2 : ℝ) ^ 2 = exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [exp_one_lt, Real.exp_pos (1/2 : ℝ)]
    calc exp ((t:ℝ)/2) = (exp (1/2))^t := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ 2^t := pow_le_pow_left₀ (Real.exp_pos _).le h _
  have h5 : (5:ℝ)^n ≤ exp (2*n) := by
    have h : (5:ℝ) ≤ exp 2 := by
      have := exp_nat 2
      push_cast at this
      rw [this]
      have := exp_one_gt
      nlinarith
    calc (5:ℝ)^n ≤ (exp 2)^n := pow_le_pow_left₀ (by norm_num) h _
      _ = exp (2*n) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : exp (-2 : ℝ) < 1/4 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have := exp_nat 2
    push_cast at this
    rw [this]
    have := exp_one_gt
    nlinarith
  have hx : (0:ℝ) ≤ X/e := by positivity
  have hΛr : (16*n+8 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hexp : 2*n + (2*(4*n+2) : ℝ) * (X/e) - t/2 ≤ -2 := by
    nlinarith
  have h2t : (0:ℝ) < 2^t := by positivity
  calc (5:ℝ)^n * (1 + 1/(K:ℝ))^X / 2^t ≤ exp (2*n) * exp ((2*(4*n+2) : ℝ) * (X/e)) /
        exp ((t:ℝ)/2) := by
        rw [div_le_div_iff₀ h2t (Real.exp_pos _)]
        calc (5:ℝ)^n * (1 + 1/(K:ℝ))^X * exp ((t:ℝ)/2) ≤
            exp (2*n) * exp ((2*(4*n+2) : ℝ) * (X/e)) * exp ((t:ℝ)/2) := by
              gcongr
          _ ≤ exp (2*n) * exp ((2*(4*n+2) : ℝ) * (X/e)) * 2^t := by
              gcongr
    _ = exp (2*n + (2*(4*n+2) : ℝ) * (X/e) - t/2) := by
        rw [← Real.exp_add, ← Real.exp_sub]
    _ ≤ exp (-2) := Real.exp_le_exp.mpr hexp
    _ < 1/4 := h2

theorem listFactor_ge (n L : ℕ) : 16*n+8 ≤ (n+2)^(L+8) := by
  have h1 : (n+2)^3 ≤ (n+2)^(L+8) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (n+2)^3 = n^3+6*n^2+12*n+8 := by ring
  have h4 : n ≤ n^2 := by rw [sq]; exact Nat.le_mul_self n
  have h2 : 16*n+8 ≤ (n+2)^3 := by rw [h3]; omega
  omega

end APSPResearch.Mix.SampleBound

#print axioms APSPResearch.Mix.SampleBound.cover_bound
#print axioms APSPResearch.Mix.SampleBound.cap_bound

end

/-! ### merged from `FrontierH2_MixLocal_SampleMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `unitSample_exists`: the deterministic sampler meets the spec

`UnitAct.smpOf_ok`: the explicit sampler `smpOf` (FrontierH2_MixLocal_SampleAlg) covers, is
shaped, and meets both list bounds (the route bound only for queries of the prefix, as in the
corrected statement). The start potential is below `3/4` (`phi0_lt`), by the counting lemmas
(FrontierH2_MixLocal_SampleElig, _SampleCap) and the numeric bounds (_SampleBound). So the
greedy pass meets every cover and cap (`Greedy.run_spec`), and completion adds nothing.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

namespace UnitSpec

variable (U : UnitSpec)

/-- Truncations of catalog histories are catalog histories. -/
theorem trunc_mem : ∀ t, ∀ fp ∈ U.catalog t, ∀ j ≤ t, histTrunc t j fp ∈ U.catalog j := by
  intro t
  induction t with
  | zero =>
    intro fp hfp j hj
    obtain rfl : j = 0 := by omega
    have : histTrunc 0 0 fp = fp := by simp [histTrunc, histLevel]
    rw [this]; exact hfp
  | succ t ih =>
    intro fp hfp j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hj'
    · have : histTrunc (t+1) (t+1) fp = fp := by simp [histTrunc, histLevel]
      rw [this]; exact hfp
    have hfp' := hfp
    simp only [catalog, buildNestedMaskCatalog, List.mem_flatMap, List.mem_map] at hfp'
    obtain ⟨parent, hpar, child, -, rfl⟩ := hfp'
    have htr : histTrunc (t+1) j (child, parent.1 :: parent.2) = histTrunc t j parent := by
      have e1 : t + 1 - j = (t - j) + 1 := by omega
      unfold histTrunc histLevel
      rw [if_neg (show j ≠ t+1 by omega), show t+1-1-j = t-j by omega, e1, List.drop_succ_cons]
      by_cases hjt : j = t
      · subst hjt; simp
      · rw [if_neg hjt, show t - j = (t-1-j)+1 by omega]; simp
    rw [htr]; exact ih parent hpar j (by omega)

end UnitSpec

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

theorem prefixIdx_exists {q : Word U.n} {fp : Hist U.n} (hfp : U.fullPath q = some fp) :
    ∃ p, A.prefixIdx q = some p := by
  have hmem := U.trunc_mem U.L fp (U.fullPath_spec hfp).1 A.j A.hj
  unfold prefixIdx
  rw [hfp, Option.bind_some]
  cases h : (U.catalog A.j).finIdxOf? (histTrunc U.L A.j fp) with
  | none => rw [List.finIdxOf?_eq_none_iff] at h; exact absurd hmem h
  | some p => exact ⟨p, rfl⟩

theorem eligCount_pos (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d) :
    1 ≤ A.eligCount ρ := by
  unfold eligCount
  apply Nat.mul_pos _ (by positivity)
  apply Finset.prod_pos
  intro d _
  split_ifs with hd
  · exact Nat.choose_pos (by have := hρ d hd; omega)
  · exact Nat.one_pos

theorem countP_cands (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (P : Word U.n → Prop)
    [DecidablePred P] :
    (A.cands ρ p).countP (fun ω => decide (P ω)) =
      (Finset.univ.filter fun ω => A.ShapedW ρ p ω ∧ P ω).card := by
  unfold cands
  rw [List.countP_filter, ← countP_allWords]
  congr 1
  funext ω
  simp [and_comm]

theorem length_coverList_le (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    (A.coverList ρ p).length ≤ 25 ^ U.n := by
  unfold coverList
  rw [List.length_flatMap]
  have := List.sum_le_card_nsmul ((allWords U.n).map fun q => ((allWords U.n).filterMap
      fun b => if U.Inc ρ q b ∧ A.prefixIdx q = some p then
        some (fun ω => decide (A.Eligible p q (A.rawKey p b).1 ω)) else none).length) (5^U.n) (by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    exact (List.length_filterMap_le _ _).trans (length_allWords _).le)
  simp only [List.length_map, length_allWords, smul_eq_mul] at this
  calc _ ≤ 5 ^ U.n * 5 ^ U.n := this
    _ = 25 ^ U.n := by rw [← mul_pow]; norm_num

theorem sum_map_le {β : Type*} (l : List β) (f : β → ℚ) (B : ℚ) (N : ℕ) (hB : 0 ≤ B)
    (hl : l.length ≤ N) (h : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ N * B := by
  have := List.sum_le_card_nsmul (l.map f) B (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact h x hx)
  rw [List.length_map, nsmul_eq_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hB)

/-- The start potential is below `3/4`. -/
theorem phi0_lt (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d) (p : A.Pre) :
    Greedy.phi (1 / (A.rateK ρ : ℚ)) (A.coverList ρ p) (A.capList ρ p) [] (A.cands ρ p) < 3/4 := by
  set K := A.rateK ρ with hKdef
  have hKdef' : K = max 1 (A.eligCount ρ / (4 * U.n + 2)) := rfl
  set π : ℚ := 1 / (K : ℚ) with hπ
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKq : (1:ℚ) ≤ K := by exact_mod_cast hK1
  have hπ0 : 0 ≤ π := by positivity
  have hπ1 : π ≤ 1 := by rw [hπ, div_le_one (by linarith)]; exact hKq
  have he := A.eligCount_pos ρ hρ
  set e := A.eligCount ρ with hedef
  set Λ := listFactor U with hΛ
  have hΛ16 : 16 * U.n + 8 ≤ Λ := SampleBound.listFactor_ge U.n U.L
  -- cover part
  have hC : ((A.coverList ρ p).map fun c =>
      if ([] : List (Word U.n)).any c then (0:ℚ) else (1-π)^((A.cands ρ p).countP c)).sum ≤
      (25 ^ U.n : ℕ) * (1-π)^e := by
    apply sum_map_le _ _ _ _ (pow_nonneg (by linarith) _) (A.length_coverList_le ρ p)
    intro c hc
    simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte]
    unfold coverList at hc
    obtain ⟨q, -, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨b, -, hb⟩ := List.mem_filterMap.mp hc
    split_ifs at hb with hib
    cases hb
    obtain ⟨hinc, hp⟩ := hib
    apply pow_le_pow_of_le_one (by linarith) (by linarith)
    rw [A.countP_cands ρ p (fun ω => A.Eligible p q (A.rawKey p b).1 ω)]
    refine (A.eligCount_le_card ρ hρ hinc hp).trans (le_of_eq ?_)
    congr 1
    apply Finset.filter_congr
    intro ω _
    exact ⟨fun h => ⟨A.eligible_shaped ρ hinc hp h, h⟩, fun h => h.2⟩
  -- key caps
  have hKc : (((allWords U.n).map (fun k => ((fun ω => decide (A.KeyFits ρ p ω (k, A.canonKey ρ))),
      A.tK ρ))).map fun a => (2:ℚ)^(([] : List (Word U.n)).countP a.1) *
        (1+π)^((A.cands ρ p).countP a.1) / 2^a.2).sum ≤
      (5 ^ U.n : ℕ) * ((1+π)^(A.aboveCount ρ) / 2^(A.tK ρ)) := by
    apply sum_map_le _ _ _ _ (by positivity) (by simp [length_allWords])
    intro a ha
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
    simp only [List.countP_nil, pow_zero, one_mul]
    gcongr
    · linarith
    · rw [A.countP_cands ρ p (fun ω => A.KeyFits ρ p ω (k, A.canonKey ρ))]
      exact A.keyFits_card_le ρ hρ p _
  -- route caps
  have hRc : (((allWords U.n).filterMap fun q =>
      if A.prefixIdx q = some p then some ((fun ω => decide (A.RouteOK ρ p q ω)), A.tR ρ)
      else none).map fun a => (2:ℚ)^(([] : List (Word U.n)).countP a.1) *
        (1+π)^((A.cands ρ p).countP a.1) / 2^a.2).sum ≤
      (5 ^ U.n : ℕ) * ((1+π)^(A.compatCount ρ) / 2^(A.tR ρ)) := by
    apply sum_map_le _ _ _ _ (by positivity)
      ((List.length_filterMap_le _ _).trans (length_allWords _).le)
    intro a ha
    obtain ⟨q, -, hq⟩ := List.mem_filterMap.mp ha
    split_ifs at hq with hp
    cases hq
    simp only [List.countP_nil, pow_zero, one_mul]
    gcongr
    · linarith
    · rw [A.countP_cands ρ p (fun ω => A.RouteOK ρ p q ω)]
      exact A.routeOK_card_le ρ hρ hp
  -- numeric bounds
  have nC : (((25 ^ U.n : ℕ) : ℚ) * (1-π)^e : ℚ) < 1/4 := by
    have h := SampleBound.cover_bound U.n e he
    rw [← hKdef'] at h
    have : ((((25 ^ U.n : ℕ) : ℚ) * (1-π)^e : ℚ) : ℝ) < 1/4 := by
      rw [hπ]; push_cast; exact h
    rw [show (1/4 : ℝ) = ((1/4 : ℚ) : ℝ) by norm_num, Rat.cast_lt] at this
    exact this
  have nK : (((5 ^ U.n : ℕ) : ℚ) * ((1+π)^(A.aboveCount ρ) / 2^(A.tK ρ)) : ℚ) < 1/4 := by
    have h := SampleBound.cap_bound U.n e (A.aboveCount ρ) Λ he hΛ16
    rw [← hKdef'] at h
    have : ((((5 ^ U.n : ℕ) : ℚ) * ((1+π)^(A.aboveCount ρ) / 2^(A.tK ρ)) : ℚ) : ℝ) < 1/4 := by
      rw [hπ]; push_cast
      rw [← mul_div_assoc]
      unfold tK; rw [← hedef, ← hΛ, add_comm (A.aboveCount ρ) e]
      convert h using 4
      ring_nf
    rw [show (1/4 : ℝ) = ((1/4 : ℚ) : ℝ) by norm_num, Rat.cast_lt] at this
    exact this
  have nR : (((5 ^ U.n : ℕ) : ℚ) * ((1+π)^(A.compatCount ρ) / 2^(A.tR ρ)) : ℚ) < 1/4 := by
    have h := SampleBound.cap_bound U.n e (A.compatCount ρ) Λ he hΛ16
    rw [← hKdef'] at h
    have : ((((5 ^ U.n : ℕ) : ℚ) * ((1+π)^(A.compatCount ρ) / 2^(A.tR ρ)) : ℚ) : ℝ) < 1/4 := by
      rw [hπ]; push_cast
      rw [← mul_div_assoc]
      unfold tR; rw [← hedef, ← hΛ, add_comm (A.compatCount ρ) e]
      convert h using 4
      ring_nf
    rw [show (1/4 : ℝ) = ((1/4 : ℚ) : ℝ) by norm_num, Rat.cast_lt] at this
    exact this
  unfold Greedy.phi
  rw [show A.capList ρ p = _ ++ _ from rfl, List.map_append, List.sum_append]
  linarith

/-- Any sample of candidates that hits every cover set and meets every cap meets the corrected
spec. -/
theorem sampleOK_of (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d) (S : A.Sample)
    (hcovS : ∀ p, ∀ c ∈ A.coverList ρ p, (S p).any c = true)
    (hcapS : ∀ p, ∀ a ∈ A.capList ρ p, (S p).countP a.1 < a.2)
    (hmemS : ∀ p ω, ω ∈ S p → ω ∈ A.cands ρ p) :
    A.Covers ρ S ∧ A.Shaped ρ S ∧
      (∀ p κ, (A.copyCount ρ S p κ : ℝ) ≤
        listFactor U * ((A.aboveCount ρ : ℝ) / A.eligCount ρ + 1)) ∧
      (∀ p q, A.prefixIdx q = some p → (A.routeCount ρ S p q : ℝ) ≤
        listFactor U * ((A.compatCount ρ : ℝ) / A.eligCount ρ + 1)) := by
  have he := A.eligCount_pos ρ hρ
  have hepos : (0:ℝ) < A.eligCount ρ := by exact_mod_cast he
  -- a count below a threshold `⌊Λ (X + e)/e⌋ + 1` meets the real bound
  have hthr : ∀ (c X : ℕ), c < listFactor U * (X + A.eligCount ρ) / A.eligCount ρ + 1 →
      (c : ℝ) ≤ listFactor U * ((X : ℝ) / A.eligCount ρ + 1) := by
    intro c X hc
    have h1 : c ≤ listFactor U * (X + A.eligCount ρ) / A.eligCount ρ := by omega
    have h2 : (c : ℝ) ≤ ((listFactor U * (X + A.eligCount ρ) : ℕ) : ℝ) / A.eligCount ρ :=
      (Nat.cast_le.mpr h1).trans (Nat.cast_div_le)
    refine h2.trans (le_of_eq ?_)
    push_cast
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- cover
    intro q b hinc
    obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.mp hinc.2.1
    obtain ⟨p, hp⟩ := A.prefixIdx_exists hfp
    refine ⟨p, hp, ?_⟩
    have hmem : (fun ω => decide (A.Eligible p q (A.rawKey p b).1 ω)) ∈ A.coverList ρ p := by
      unfold coverList
      refine List.mem_flatMap.mpr ⟨q, mem_allWords q, List.mem_filterMap.mpr
        ⟨b, mem_allWords b, ?_⟩⟩
      rw [if_pos ⟨hinc, hp⟩]
    have := hcovS p _ hmem
    obtain ⟨ω, hω, hel⟩ := List.any_eq_true.mp this
    exact ⟨ω, hω, of_decide_eq_true hel⟩
  · -- shape
    intro p ω hω
    have h := hmemS p ω hω
    unfold cands at h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · -- copies
    intro p κ
    by_cases hex : ∃ ω, A.KeyFits ρ p ω κ
    · obtain ⟨ω0, hω0⟩ := hex
      have h2 := congrArg Prod.snd (A.keyFits_eq hω0)
      have hκ : κ = (κ.1, A.canonKey ρ) := Prod.ext rfl (h2 : κ.2 = A.canonKey ρ)
      apply hthr
      have hcap : ((fun ω => decide (A.KeyFits ρ p ω (κ.1, A.canonKey ρ))), A.tK ρ) ∈
          A.capList ρ p :=
        List.mem_append_left _ (List.mem_map.mpr ⟨κ.1, mem_allWords _, rfl⟩)
      have hlt := hcapS p _ hcap
      unfold copyCount
      refine lt_of_le_of_lt ?_ hlt
      refine le_trans (Finset.card_le_card ?_) (card_toFinset_filter_le (S p)
        (fun ω => A.KeyFits ρ p ω (κ.1, A.canonKey ρ)))
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hκ ▸ hx.2⟩
    · have h0 : A.copyCount ρ S p κ = 0 := by
        unfold copyCount
        exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun ω hω =>
          hex ⟨ω, by simp only [Finset.mem_filter] at hω; exact hω.2⟩)
      rw [h0, Nat.cast_zero]
      positivity
  · -- routes
    intro p q hp
    apply hthr
    have hcap : ((fun ω => decide (A.RouteOK ρ p q ω)), A.tR ρ) ∈ A.capList ρ p :=
      List.mem_append_right _ (List.mem_filterMap.mpr ⟨q, mem_allWords _, by rw [if_pos hp]⟩)
    have hlt := hcapS p _ hcap
    refine lt_of_le_of_lt ?_ hlt
    refine le_trans ?_ (card_toFinset_filter_le (S p) (fun ω => A.RouteOK ρ p q ω))
    unfold routeCount
    refine Finset.card_le_card_of_injOn (fun ω => ω.1) ?_ ?_
    · intro ω hω
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hω
      simp only [Finset.coe_filter, Set.mem_setOf_eq]
      exact ⟨ω.2, hω⟩
    · intro ω _ ω' _ h
      exact Subtype.ext h

/-- The explicit sampler meets the corrected spec. -/
theorem smpOf_ok (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d) :
    A.Covers ρ (A.smpOf ρ) ∧ A.Shaped ρ (A.smpOf ρ) ∧
      (∀ p κ, (A.copyCount ρ (A.smpOf ρ) p κ : ℝ) ≤
        listFactor U * ((A.aboveCount ρ : ℝ) / A.eligCount ρ + 1)) ∧
      (∀ p q, A.prefixIdx q = some p → (A.routeCount ρ (A.smpOf ρ) p q : ℝ) ≤
        listFactor U * ((A.compatCount ρ : ℝ) / A.eligCount ρ + 1)) := by
  have hK1 : (1:ℚ) ≤ A.rateK ρ := by exact_mod_cast (le_max_left _ _ : 1 ≤ A.rateK ρ)
  have hπ0 : (0:ℚ) ≤ 1 / (A.rateK ρ : ℚ) := by positivity
  have hπ1 : 1 / (A.rateK ρ : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hK1
  have hrun := fun p => Greedy.run_spec hπ0 hπ1 ((A.phi0_lt ρ hρ p).trans (by norm_num))
  have hS : ∀ p, A.smpOf ρ p = Greedy.run (1 / (A.rateK ρ : ℚ)) (A.coverList ρ p)
      (A.capList ρ p) [] (A.cands ρ p) :=
    fun p => Greedy.complete_of_covered _ _ _ (hrun p).1
  refine A.sampleOK_of ρ hρ _ (fun p => by rw [hS]; exact (hrun p).1)
    (fun p => by rw [hS]; exact (hrun p).2) (fun p ω hω => ?_)
  rw [hS] at hω
  rcases Greedy.run_mem _ _ _ _ _ ω hω with h | h
  · simp at h
  · exact h

end UnitAct

/-- `unitSample_exists` (corrected statement), witnessed by the explicit sampler `smpOf`. -/
theorem UnitAct.unitSample_exists_done : type_of% @UnitAct.unitSample_exists :=
  fun A ρ hρ => ⟨A.smpOf ρ, A.smpOf_ok ρ hρ⟩

end APSPResearch.Mix

#print axioms APSPResearch.Mix.UnitAct.smpOf_ok
#print axioms APSPResearch.Mix.UnitAct.unitSample_exists_done

end

/-! ### merged from `FrontierH2_MixLocal_SampleFix` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Fixed-point greedy (generic): the potential in `ℕ` scaled by `2^b`

The same pessimistic estimator as `Greedy.phi`, with rate `π = 1/K`, but every term is
computed as an upward-rounded `b`-bit fixed-point number and saturated at `1`:
* uncovered cover term `(1-π)^u`: `covHat`, iterated `⌈v (K-1)/K⌉` from `2^b`;
* cap term `min 1 (2^X (1+π)^u / 2^t)`: `capHat`, from a float `(1+π)^u ≈ m·2^e/2^b` (`powF`:
  `⌈m (K+1)/K⌉`, halved upward when `≥ 2^(b+1)`), then shifted right by `t-X-e`, upward.

All operations are `ℕ` multiply, add, divide by `K` or by a power of two, and compare.

Proof (`runFix_spec`). The saturated exact potential `phiS` still has the convex step
inequality (`phiS_cons`; `min 1 ·` is concave). Each computed term is within `(4u+1)/2^b`
above its exact value (`covHat_bounds`, `capHat_bounds`). So each greedy step raises `phiS` by
at most `N (4ℓ+1)/2^b` (`N` = number of terms, `ℓ` = number of candidates). Since
`phiS ≤ phi`, `phi₀ + ℓ N (4ℓ+1)/2^b < 1` gives covers and caps as before.
-/

namespace APSPResearch.Mix.Greedy

/-! ## Fixed-point primitives -/

/-- `⌈v·a/d⌉`. -/
def mulUp (v a d : ℕ) : ℕ := (v * a + d - 1) / d

/-- `⌈v/2^k⌉`. -/
def shrUp (v k : ℕ) : ℕ := (v + 2^k - 1) / 2^k

theorem ceilDiv_bounds (x d : ℕ) (hd : 0 < d) :
    (x : ℚ) / d ≤ (((x + d - 1) / d : ℕ) : ℚ) ∧ (((x + d - 1) / d : ℕ) : ℚ) ≤ x / d + 1 := by
  have hdq : (0:ℚ) < d := by exact_mod_cast hd
  have h1 := Nat.div_mul_le_self (x + d - 1) d
  have h2 := Nat.lt_div_mul_add (a := x + d - 1) hd
  constructor
  · rw [div_le_iff₀ hdq]
    have : x ≤ (x + d - 1) / d * d := by omega
    exact_mod_cast this
  · rw [← sub_le_iff_le_add, sub_eq_add_neg]
    have : (x + d - 1) / d * d ≤ x + d := by omega
    have hq : ((((x + d - 1) / d : ℕ) : ℚ)) * d ≤ x + d := by exact_mod_cast this
    have : ((((x + d - 1) / d : ℕ) : ℚ)) ≤ (x + d) / d := by rw [le_div_iff₀ hdq]; exact hq
    rw [add_div, div_self hdq.ne'] at this
    linarith

theorem mulUp_bounds (v a d : ℕ) (hd : 0 < d) :
    (v : ℚ) * a / d ≤ mulUp v a d ∧ (mulUp v a d : ℚ) ≤ v * a / d + 1 := by
  have := ceilDiv_bounds (v * a) d hd
  push_cast at this
  exact this

theorem shrUp_bounds (v k : ℕ) :
    (v : ℚ) / 2^k ≤ shrUp v k ∧ (shrUp v k : ℚ) ≤ v / 2^k + 1 := by
  have := ceilDiv_bounds v (2^k) (by positivity)
  push_cast at this
  exact this

/-- `(1+ε)^m ≤ 1 + 2mε` when `2mε ≤ 1`. -/
theorem one_add_pow_le (ε : ℚ) (hε : 0 ≤ ε) :
    ∀ m : ℕ, 2 * m * ε ≤ 1 → (1 + ε)^m ≤ 1 + 2 * m * ε := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    push_cast at hm ⊢
    have h := ih (by nlinarith)
    rw [pow_succ]
    calc (1 + ε)^m * (1 + ε) ≤ (1 + 2 * m * ε) * (1 + ε) :=
          mul_le_mul_of_nonneg_right h (by linarith)
      _ ≤ _ := by nlinarith

/-! ## Cover terms -/

/-- `(1-1/K)^u` in fixed point, rounded up. -/
def covHat (K b u : ℕ) : ℕ := (fun v => mulUp v (K-1) K)^[u] (2^b)

theorem covHat_bounds (K b : ℕ) (hK : 1 ≤ K) : ∀ u : ℕ,
    (2:ℚ)^b * (1 - 1/K)^u ≤ covHat K b u ∧ (covHat K b u : ℚ) ≤ 2^b * (1 - 1/K)^u + u := by
  have hKq : (1:ℚ) ≤ K := by exact_mod_cast hK
  have hr0 : (0:ℚ) ≤ 1 - 1/K := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hKq
  have hr1 : (1:ℚ) - 1/K ≤ 1 := by have : (0:ℚ) ≤ 1/K := by positivity
                                   linarith
  have hcast : ((K - 1 : ℕ) : ℚ) / K = 1 - 1/K := by
    rw [Nat.cast_sub hK, Nat.cast_one]; field_simp
  intro u
  induction u with
  | zero => simp [covHat]
  | succ u ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hstep : covHat K b (u+1) = mulUp (covHat K b u) (K-1) K := by
      simp only [covHat, Function.iterate_succ_apply']
    rw [hstep]
    obtain ⟨m1, m2⟩ := mulUp_bounds (covHat K b u) (K-1) K (by omega)
    rw [mul_div_assoc, hcast] at m1 m2
    constructor
    · calc (2:ℚ)^b * (1 - 1/K)^(u+1) = (2^b * (1 - 1/K)^u) * (1 - 1/K) := by ring
        _ ≤ covHat K b u * (1 - 1/K) := mul_le_mul_of_nonneg_right ih1 hr0
        _ ≤ _ := m1
    · calc (mulUp (covHat K b u) (K-1) K : ℚ) ≤ covHat K b u * (1 - 1/K) + 1 := m2
        _ ≤ (2^b * (1 - 1/K)^u + u) * (1 - 1/K) + 1 :=
          by gcongr
        _ = 2^b * (1 - 1/K)^(u+1) + u * (1 - 1/K) + 1 := by ring
        _ ≤ _ := by
          have hu : (0:ℚ) ≤ u := Nat.cast_nonneg _
          have : (u:ℚ) * (1 - 1/K) ≤ u := by nlinarith
          push_cast
          linarith

/-! ## Cap terms -/

/-- `(1+1/K)^u` as a float `m·2^e/2^b` with `m ≥ 2^b`, rounded up. -/
def powF (K b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2^b, 0)
  | u+1 =>
    let me := powF K b u
    let m' := mulUp me.1 (K+1) K
    if 2^(b+1) ≤ m' then (shrUp m' 1, me.2 + 1) else (m', me.2)

theorem powF_spec (K b : ℕ) (hK : 1 ≤ K) : ∀ u : ℕ,
    2^b ≤ (powF K b u).1 ∧
    (2:ℚ)^b * (1 + 1/K)^u ≤ (powF K b u).1 * 2^(powF K b u).2 ∧
    ((powF K b u).1 : ℚ) * 2^(powF K b u).2 ≤ 2^b * (1 + 1/K)^u * (1 + 1/2^b)^(2*u) := by
  have hKq : (1:ℚ) ≤ K := by exact_mod_cast hK
  have hq1 : (1:ℚ) ≤ 1 + 1/K := by have : (0:ℚ) ≤ 1/K := by positivity
                                   linarith
  have hcast : ((K + 1 : ℕ) : ℚ) / K = 1 + 1/K := by
    push_cast; field_simp
  have hε : (0:ℚ) ≤ 1/2^b := by positivity
  intro u
  induction u with
  | zero => simp [powF]
  | succ u ih =>
    obtain ⟨ih0, ih1, ih2⟩ := ih
    set m := (powF K b u).1
    set e := (powF K b u).2
    set m' := mulUp m (K+1) K with hm'
    obtain ⟨m1, m2⟩ := mulUp_bounds m (K+1) K (by omega)
    rw [mul_div_assoc, hcast] at m1 m2
    have hm0 : (2:ℚ)^b ≤ m := by exact_mod_cast ih0
    have hb0 : (0:ℚ) < 2^b := by positivity
    -- one rounding costs a factor `1 + 2^-b` on anything `≥ 2^b`
    have hround : ∀ y : ℚ, 2^b ≤ y → y + 1 ≤ y * (1 + 1/2^b) := by
      intro y hy
      have : 1 ≤ y * (1/2^b) := by rw [mul_one_div, le_div_iff₀ hb0]; linarith
      nlinarith
    have hmq : (2:ℚ)^b ≤ m * (1 + 1/K) := by nlinarith
    have hm'up : (m' : ℚ) ≤ m * (1 + 1/K) * (1 + 1/2^b) := (m2.trans (hround _ hmq))
    have hsucc : powF K b (u+1) =
        if 2^(b+1) ≤ m' then (shrUp m' 1, e + 1) else (m', e) := rfl
    rw [hsucc]
    have hpow : (1 + 1/(2:ℚ)^b)^(2*(u+1)) = (1 + 1/2^b)^(2*u) * (1 + 1/2^b)^2 := by
      rw [← pow_add]; ring_nf
    split_ifs with hbig
    · obtain ⟨s1, s2⟩ := shrUp_bounds m' 1
      have hbigq : (2:ℚ)^(b+1) ≤ m' := by exact_mod_cast hbig
      refine ⟨?_, ?_, ?_⟩
      · have : (2:ℚ)^b ≤ shrUp m' 1 := by
          refine le_trans ?_ s1; rw [pow_succ] at hbigq; rw [le_div_iff₀ (by norm_num)]
          simpa using hbigq
        exact_mod_cast this
      · calc (2:ℚ)^b * (1 + 1/K)^(u+1) = (2^b * (1 + 1/K)^u) * (1 + 1/K) := by ring
          _ ≤ (m * 2^e) * (1 + 1/K) := mul_le_mul_of_nonneg_right ih1 (by linarith)
          _ = (m * (1 + 1/K)) * 2^e := by ring
          _ ≤ m' * 2^e := mul_le_mul_of_nonneg_right m1 (by positivity)
          _ = (m' / 2^1) * 2^(e+1) := by rw [pow_succ]; ring
          _ ≤ (shrUp m' 1 : ℚ) * 2^(e+1) := mul_le_mul_of_nonneg_right s1 (by positivity)
      · have hh : (2:ℚ)^b ≤ m' / 2^1 := by
          rw [le_div_iff₀ (by norm_num)]; rw [pow_succ] at hbigq; simpa using hbigq
        have hs : (shrUp m' 1 : ℚ) ≤ (m' / 2^1) * (1 + 1/2^b) := s2.trans (hround _ hh)
        calc (shrUp m' 1 : ℚ) * 2^(e+1) ≤ (m' / 2^1) * (1 + 1/2^b) * 2^(e+1) :=
              mul_le_mul_of_nonneg_right hs (by positivity)
          _ = m' * 2^e * (1 + 1/2^b) := by rw [pow_succ]; ring
          _ ≤ m * (1 + 1/K) * (1 + 1/2^b) * 2^e * (1 + 1/2^b) := by gcongr
          _ = (m * 2^e) * (1 + 1/K) * (1 + 1/2^b)^2 := by ring
          _ ≤ (2^b * (1 + 1/K)^u * (1 + 1/2^b)^(2*u)) * (1 + 1/K) * (1 + 1/2^b)^2 := by gcongr
          _ = _ := by rw [hpow]; ring
    · refine ⟨?_, ?_, ?_⟩
      · have : (2:ℚ)^b ≤ m' := hmq.trans m1
        exact_mod_cast this
      · calc (2:ℚ)^b * (1 + 1/K)^(u+1) = (2^b * (1 + 1/K)^u) * (1 + 1/K) := by ring
          _ ≤ (m * 2^e) * (1 + 1/K) := mul_le_mul_of_nonneg_right ih1 (by linarith)
          _ = (m * (1 + 1/K)) * 2^e := by ring
          _ ≤ m' * 2^e := mul_le_mul_of_nonneg_right m1 (by positivity)
      · have h1 : (1:ℚ) ≤ (1 + 1/2^b) := by linarith
        calc (m' : ℚ) * 2^e ≤ m * (1 + 1/K) * (1 + 1/2^b) * 2^e := by gcongr
          _ = (m * 2^e) * (1 + 1/K) * (1 + 1/2^b) := by ring
          _ ≤ (m * 2^e) * (1 + 1/K) * (1 + 1/2^b)^2 := by
              gcongr; nlinarith
          _ ≤ (2^b * (1 + 1/K)^u * (1 + 1/2^b)^(2*u)) * (1 + 1/K) * (1 + 1/2^b)^2 := by gcongr
          _ = _ := by rw [hpow]; ring

/-- `min 1 (2^X (1+1/K)^u / 2^t)` in fixed point, rounded up. -/
def capHat (K b X u t : ℕ) : ℕ :=
  if t ≤ X + (powF K b u).2 then 2^b
  else min (2^b) (shrUp (powF K b u).1 (t - (X + (powF K b u).2)))

theorem capHat_bounds (K b X u t : ℕ) (hK : 1 ≤ K) (hu : 4 * u ≤ 2^b) :
    let T : ℚ := 2^X * (1 + 1/K)^u / 2^t
    min 1 T ≤ (capHat K b X u t : ℚ) / 2^b ∧
      (capHat K b X u t : ℚ) / 2^b ≤ min 1 T + (4*u+1) / 2^b := by
  intro T
  obtain ⟨h0, h1, h2⟩ := powF_spec K b hK u
  set m := (powF K b u).1
  set e := (powF K b u).2
  have hb0 : (0:ℚ) < 2^b := by positivity
  have hε : (0:ℚ) ≤ 1/2^b := by positivity
  have hpowε : (1 + 1/(2:ℚ)^b)^(2*u) ≤ 1 + 4*u/2^b := by
    have := one_add_pow_le (1/2^b) hε (2*u) (by
      push_cast; rw [show (2:ℚ) * (2 * u) * (1/2^b) = 4*u/2^b by ring, div_le_one hb0]
      exact_mod_cast hu)
    push_cast at this
    calc _ ≤ 1 + 2 * (2 * (u:ℚ)) * (1/2^b) := this
      _ = _ := by ring
  have hm0 : (2:ℚ)^b ≤ m := by exact_mod_cast h0
  have hq : (0:ℚ) < (1 + 1/K)^u := by positivity
  have hT0 : 0 ≤ T := by positivity
  have hmin : min 1 T ≤ 1 := min_le_left _ _
  have hu0 : (0:ℚ) ≤ 4*u/2^b := by positivity
  unfold capHat
  split_ifs with hte
  · -- saturated: the true value is at least `1/(1+ε)^(2u)`
    push_cast
    rw [div_self hb0.ne']
    refine ⟨hmin, ?_⟩
    by_cases hT1 : 1 ≤ T
    · rw [min_eq_left hT1]; have : (0:ℚ) ≤ (4*u+1)/2^b := by positivity
      linarith
    · push Not at hT1
      rw [min_eq_right hT1.le]
      -- T ≥ 2^(X+e-t) / (1+ε)^(2u) ≥ 1 - 4u/2^b
      have hTlow : 1 ≤ T * (1 + 1/2^b)^(2*u) := by
        have hme : (2:ℚ)^b * 2^e ≤ 2^b * (1 + 1/K)^u * (1 + 1/2^b)^(2*u) :=
          le_trans (mul_le_mul_of_nonneg_right hm0 (by positivity)) h2
        have he : (2:ℚ)^e ≤ (1 + 1/K)^u * (1 + 1/2^b)^(2*u) := by
          exact le_of_mul_le_mul_left (by linarith [hme] : (2:ℚ)^b * 2^e ≤
            2^b * ((1 + 1/K)^u * (1 + 1/2^b)^(2*u))) hb0
        have hXt : (2:ℚ)^t ≤ 2^X * 2^e := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have h2t : (0:ℚ) < 2^t := by positivity
        calc (1:ℚ) = 2^t / 2^t := (div_self h2t.ne').symm
          _ ≤ 2^X * 2^e / 2^t := by gcongr
          _ ≤ 2^X * ((1 + 1/K)^u * (1 + 1/2^b)^(2*u)) / 2^t := by gcongr
          _ = T * (1 + 1/2^b)^(2*u) := by simp only [T]; ring
      have : 1 ≤ T * (1 + 4*u/2^b) := hTlow.trans (mul_le_mul_of_nonneg_left hpowε hT0)
      have : T * (4*u/2^b) ≤ 4*u/2^b := by nlinarith
      rw [add_div]
      have : (0:ℚ) ≤ 1/2^b := hε
      nlinarith
  · push Not at hte
    set k := t - (X + e)
    obtain ⟨s1, s2⟩ := shrUp_bounds m k
    have hk : t = X + e + k := by omega
    have hT : T * 2^b = 2^b * (1 + 1/K)^u / (2^e * 2^k) := by
      simp only [T]; rw [hk, pow_add, pow_add]; field_simp
    have h2k : (0:ℚ) < 2^k := by positivity
    have h2e : (0:ℚ) < 2^e := by positivity
    -- `T·2^b ≤ m/2^k ≤ T·2^b (1+ε)^(2u)`
    have hlow : T * 2^b ≤ m / 2^k := by
      rw [hT, div_le_div_iff₀ (by positivity) h2k]
      nlinarith
    have hup : (m : ℚ) / 2^k ≤ T * 2^b * (1 + 1/2^b)^(2*u) := by
      rw [hT, div_mul_eq_mul_div, div_le_div_iff₀ h2k (by positivity)]
      nlinarith
    have hval : ((min (2^b) (shrUp m k) : ℕ) : ℚ) / 2^b = min 1 ((shrUp m k : ℚ) / 2^b) := by
      push_cast
      rw [← min_div_div_right hb0.le, div_self hb0.ne']
    rw [hval]
    have hs1 : T ≤ (shrUp m k : ℚ) / 2^b := by
      rw [le_div_iff₀ hb0]; exact hlow.trans s1
    have hs2 : (shrUp m k : ℚ) / 2^b ≤ T + T * (4*u/2^b) + 1/2^b := by
      rw [div_le_iff₀ hb0]
      have : (shrUp m k : ℚ) ≤ T * 2^b * (1 + 4*u/2^b) + 1 :=
        s2.trans (by gcongr; exact hup.trans (mul_le_mul_of_nonneg_left hpowε (by positivity)))
      have e1 : (T + T * (4*u/2^b) + 1/2^b) * 2^b = T * 2^b * (1 + 4*u/2^b) + 1 := by
        field_simp
      rw [e1]; exact this
    refine ⟨min_le_min_left _ hs1, ?_⟩
    by_cases hT1 : 1 ≤ T
    · rw [min_eq_left hT1]
      have : (0:ℚ) ≤ (4*u+1)/2^b := by positivity
      linarith [min_le_left 1 ((shrUp m k : ℚ) / 2^b)]
    · push Not at hT1
      rw [min_eq_right hT1.le]
      have : T * (4*u/2^b) ≤ 4*u/2^b := by nlinarith
      have e2 : (4*(u:ℚ)+1)/2^b = 4*u/2^b + 1/2^b := by ring
      rw [e2]
      linarith [min_le_right 1 ((shrUp m k : ℚ) / 2^b)]

end APSPResearch.Mix.Greedy

end

/-! ### merged from `FrontierH2_MixLocal_SampleFixRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Fixed-point greedy pass (generic)

`runFix K b` decides candidates by the computed potential `phiHat` (`ℕ`, scale `2^b`). The
exact saturated potential `phiS` is a supermartingale (`phiS_cons`), `phiHat` is within
`N (4ℓ+1)` units above it (`phiHat_bounds`), and `phiS ≤ phi`. So `runFix_spec` holds:
if `phi₀ + ℓ N (4ℓ+1)/2^b < 1`, every cover set is hit and every cap holds.
-/

namespace APSPResearch.Mix.Greedy

variable {α : Type*}

/-- The exact saturated potential, rate `1/K`. -/
def phiS (K : ℕ) (covers : List (α → Bool)) (caps : List ((α → Bool) × ℕ))
    (S rest : List α) : ℚ :=
  (covers.map fun c => if S.any c then 0 else (1 - 1/(K:ℚ))^(rest.countP c)).sum +
  (caps.map fun a => min 1 ((2:ℚ)^(S.countP a.1) * (1 + 1/(K:ℚ))^(rest.countP a.1) / 2^a.2)).sum

/-- The computed potential, in units of `2^-b`. -/
def phiHat (K b : ℕ) (covers : List (α → Bool)) (caps : List ((α → Bool) × ℕ))
    (S rest : List α) : ℕ :=
  (covers.map fun c => if S.any c then 0 else covHat K b (rest.countP c)).sum +
  (caps.map fun a => capHat K b (S.countP a.1) (rest.countP a.1) a.2).sum

/-- The fixed-point greedy pass. -/
def runFix (K b : ℕ) (covers : List (α → Bool)) (caps : List ((α → Bool) × ℕ)) :
    List α → List α → List α
  | S, [] => S
  | S, x :: rest =>
    if phiHat K b covers caps (x :: S) rest ≤ phiHat K b covers caps S rest then
      runFix K b covers caps (x :: S) rest
    else runFix K b covers caps S rest

theorem sum_map_div {β : Type*} (l : List β) (f : β → ℚ) (c : ℚ) :
    (l.map f).sum / c = (l.map fun x => f x / c).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [add_div, ih]

theorem sum_bounds {β : Type*} (l : List β) (f g : β → ℚ) (δ : ℚ)
    (h : ∀ x ∈ l, f x ≤ g x ∧ g x ≤ f x + δ) :
    (l.map f).sum ≤ (l.map g).sum ∧ (l.map g).sum ≤ (l.map f).sum + l.length * δ := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := h x (List.mem_cons_self ..)
    obtain ⟨i1, i2⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    constructor <;> linarith

theorem phiHat_bounds (K b : ℕ) (hK : 1 ≤ K) (covers : List (α → Bool))
    (caps : List ((α → Bool) × ℕ)) (S rest : List α) (hb : 4 * rest.length ≤ 2^b) :
    phiS K covers caps S rest ≤ (phiHat K b covers caps S rest : ℚ) / 2^b ∧
      (phiHat K b covers caps S rest : ℚ) / 2^b ≤ phiS K covers caps S rest +
        (covers.length + caps.length) * ((4 * rest.length + 1) / 2^b) := by
  have hb0 : (0:ℚ) < 2^b := by positivity
  have hδ : (0:ℚ) ≤ (4 * rest.length + 1) / 2^b := by positivity
  unfold phiHat phiS
  push_cast [Nat.cast_list_sum, List.map_map]
  rw [add_div, sum_map_div, sum_map_div]
  obtain ⟨c1, c2⟩ := sum_bounds covers
    (fun c => if S.any c then 0 else (1 - 1/(K:ℚ))^(rest.countP c))
    (fun c => (((fun c => ((if S.any c then 0 else covHat K b (rest.countP c) : ℕ) : ℚ)) c) / 2^b))
    ((4 * rest.length + 1) / 2^b) (by
      intro c _
      dsimp only
      split_ifs
      · simp [hδ]
      · obtain ⟨l1, l2⟩ := covHat_bounds K b hK (rest.countP c)
        have hu : ((rest.countP c : ℕ) : ℚ) ≤ rest.length := by
          exact_mod_cast List.countP_le_length
        constructor
        · rw [le_div_iff₀ hb0]; linarith
        · rw [div_le_iff₀ hb0]
          have : ((rest.countP c : ℕ) : ℚ) ≤ (4 * rest.length + 1) / 2^b * 2^b := by
            rw [div_mul_cancel₀ _ hb0.ne']; linarith
          nlinarith)
  obtain ⟨k1, k2⟩ := sum_bounds caps
    (fun a => min 1 ((2:ℚ)^(S.countP a.1) * (1 + 1/(K:ℚ))^(rest.countP a.1) / 2^a.2))
    (fun a => (((fun a => ((capHat K b (S.countP a.1) (rest.countP a.1) a.2 : ℕ) : ℚ)) a) / 2^b))
    ((4 * rest.length + 1) / 2^b) (by
      intro a _
      dsimp only
      have hu : rest.countP a.1 ≤ rest.length := List.countP_le_length
      obtain ⟨l1, l2⟩ := capHat_bounds K b (S.countP a.1) (rest.countP a.1) a.2 hK (by omega)
      refine ⟨l1, l2.trans ?_⟩
      gcongr)
  simp only [Function.comp_def] at c1 c2 k1 k2 ⊢
  push_cast at c1 c2 k1 k2 ⊢
  constructor
  · linarith
  · nlinarith

theorem phiS_cons (K : ℕ) (hK : 1 ≤ K) (covers : List (α → Bool))
    (caps : List ((α → Bool) × ℕ)) (S : List α) (x : α) (rest : List α) :
    (1 - 1/(K:ℚ)) * phiS K covers caps S rest + (1/(K:ℚ)) * phiS K covers caps (x :: S) rest ≤
      phiS K covers caps S (x :: rest) := by
  set π : ℚ := 1/(K:ℚ) with hπ
  have hπ0 : 0 ≤ π := by positivity
  have hπ1 : π ≤ 1 := by
    rw [hπ, div_le_one (by exact_mod_cast hK)]; exact_mod_cast hK
  unfold phiS
  rw [← hπ]
  have hc : ∀ c : α → Bool,
      (1-π) * (if S.any c then 0 else (1-π)^(rest.countP c)) +
          π * (if (x :: S).any c then 0 else (1-π)^(rest.countP c)) ≤
        (if S.any c then 0 else (1-π)^((x :: rest).countP c)) := by
    intro c
    by_cases hS : S.any c = true
    · have : (x :: S).any c = true := by simp [List.any_cons, hS]
      simp [hS, this]
    · simp only [Bool.not_eq_true] at hS
      by_cases hx : c x = true
      · have : (x :: S).any c = true := by simp [List.any_cons, hx]
        simp [hS, this, List.countP_cons_of_pos hx, pow_succ]
        nlinarith [pow_nonneg (by linarith : (0:ℚ) ≤ 1 - π) (rest.countP c)]
      · simp only [Bool.not_eq_true] at hx
        have hx' : ¬ c x = true := by rw [hx]; simp
        have : (x :: S).any c = false := by simp [List.any_cons, hx, hS]
        simp only [hS, this, List.countP_cons_of_neg hx', Bool.false_eq_true, ↓reduceIte]
        nlinarith
  have hk : ∀ a : (α → Bool) × ℕ,
      (1-π) * min 1 ((2:ℚ)^(S.countP a.1) * (1+π)^(rest.countP a.1) / 2^a.2) +
          π * min 1 ((2:ℚ)^((x :: S).countP a.1) * (1+π)^(rest.countP a.1) / 2^a.2) ≤
        min 1 ((2:ℚ)^(S.countP a.1) * (1+π)^((x :: rest).countP a.1) / 2^a.2) := by
    intro a
    set A : ℚ := (2:ℚ)^(S.countP a.1) * (1+π)^(rest.countP a.1) / 2^a.2 with hA
    by_cases hx : a.1 x = true
    · rw [List.countP_cons_of_pos hx, List.countP_cons_of_pos hx]
      have e1 : (2:ℚ)^(S.countP a.1 + 1) * (1+π)^(rest.countP a.1) / 2^a.2 = 2 * A := by
        rw [hA, pow_succ]; ring
      have e2 : (2:ℚ)^(S.countP a.1) * (1+π)^(rest.countP a.1 + 1) / 2^a.2 =
          (1-π) * A + π * (2 * A) := by rw [hA, pow_succ]; ring
      rw [e1, e2]
      apply le_min
      · nlinarith [min_le_left (1:ℚ) A, min_le_left (1:ℚ) (2*A)]
      · nlinarith [min_le_right (1:ℚ) A, min_le_right (1:ℚ) (2*A)]
    · rw [List.countP_cons_of_neg hx, List.countP_cons_of_neg hx, ← hA]
      ring_nf; rfl
  calc (1-π) * ((covers.map fun c => if S.any c then 0 else (1-π)^(rest.countP c)).sum +
        (caps.map fun a => min 1 ((2:ℚ)^(S.countP a.1) * (1+π)^(rest.countP a.1) / 2^a.2)).sum) +
      π * ((covers.map fun c => if (x :: S).any c then 0 else (1-π)^(rest.countP c)).sum +
        (caps.map fun a => min 1 ((2:ℚ)^((x :: S).countP a.1) * (1+π)^(rest.countP a.1) /
          2^a.2)).sum)
      = (covers.map fun c => (1-π) * (if S.any c then 0 else (1-π)^(rest.countP c)) +
          π * (if (x :: S).any c then 0 else (1-π)^(rest.countP c))).sum +
        (caps.map fun a => (1-π) * min 1 ((2:ℚ)^(S.countP a.1) * (1+π)^(rest.countP a.1) /
          2^a.2) + π * min 1 ((2:ℚ)^((x :: S).countP a.1) * (1+π)^(rest.countP a.1) /
          2^a.2)).sum := by
        simp only [List.sum_map_add, List.sum_map_mul_left]; ring
    _ ≤ _ := add_le_add (List.sum_le_sum fun c _ => hc c) (List.sum_le_sum fun a _ => hk a)

theorem phiS_le_phi (K : ℕ) (hK : 1 ≤ K) (covers : List (α → Bool))
    (caps : List ((α → Bool) × ℕ)) (S rest : List α) :
    phiS K covers caps S rest ≤ phi (1/(K:ℚ)) covers caps S rest := by
  unfold phiS phi
  exact add_le_add le_rfl (List.sum_le_sum fun a _ => min_le_right _ _)

theorem runFix_phiS (K b : ℕ) (hK : 1 ≤ K) (covers : List (α → Bool))
    (caps : List ((α → Bool) × ℕ)) :
    ∀ (rest S : List α), 4 * rest.length ≤ 2^b →
      phiS K covers caps (runFix K b covers caps S rest) [] ≤ phiS K covers caps S rest +
        rest.length * ((covers.length + caps.length) * ((4 * rest.length + 1) / 2^b)) := by
  set N : ℚ := covers.length + caps.length
  have hN : 0 ≤ N := by positivity
  intro rest
  induction rest with
  | nil => intro S _; simp [runFix]
  | cons x rest ih =>
    intro S hb
    simp only [List.length_cons] at hb ⊢
    have hb' : 4 * rest.length ≤ 2^b := by omega
    set D : ℚ := N * ((4 * rest.length + 1) / 2^b) with hD
    have hD' : D ≤ N * ((4 * ((rest.length + 1 : ℕ) : ℚ) + 1) / 2^b) := by
      rw [hD]; gcongr; push_cast; linarith
    have hD0 : 0 ≤ D := by positivity
    obtain ⟨ex1, ex2⟩ := phiHat_bounds K b hK covers caps S rest hb'
    obtain ⟨in1, in2⟩ := phiHat_bounds K b hK covers caps (x :: S) rest hb'
    have hcons := phiS_cons K hK covers caps S x rest
    have hπ0 : (0:ℚ) ≤ 1/K := by positivity
    have hπ1 : (1:ℚ)/K ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hK)]; exact_mod_cast hK
    -- the cheaper exact option is at most the current potential
    have hmin : min (phiS K covers caps S rest) (phiS K covers caps (x :: S) rest) ≤
        phiS K covers caps S (x :: rest) := by
      refine le_trans ?_ hcons
      nlinarith [min_le_left (phiS K covers caps S rest) (phiS K covers caps (x :: S) rest),
        min_le_right (phiS K covers caps S rest) (phiS K covers caps (x :: S) rest)]
    simp only [runFix]
    have hlen : ((rest.length + 1 : ℕ) : ℚ) = rest.length + 1 := by push_cast; ring
    split_ifs with hle
    · have hleq : (phiHat K b covers caps (x :: S) rest : ℚ) / 2^b ≤
          (phiHat K b covers caps S rest : ℚ) / 2^b := by
        gcongr
      have hstep : phiS K covers caps (x :: S) rest ≤ phiS K covers caps S (x :: rest) + D := by
        rcases min_choice (phiS K covers caps S rest) (phiS K covers caps (x :: S) rest)
          with h | h <;> rw [h] at hmin <;> linarith
      have := ih (x :: S) hb'
      have hrest : (rest.length : ℚ) * D ≤ rest.length *
          (N * ((4 * ((rest.length + 1 : ℕ) : ℚ) + 1) / 2^b)) := by gcongr
      push_cast at hrest hD' ⊢
      nlinarith
    · push Not at hle
      have hleq : (phiHat K b covers caps S rest : ℚ) / 2^b ≤
          (phiHat K b covers caps (x :: S) rest : ℚ) / 2^b := by
        gcongr
      have hstep : phiS K covers caps S rest ≤ phiS K covers caps S (x :: rest) + D := by
        rcases min_choice (phiS K covers caps S rest) (phiS K covers caps (x :: S) rest)
          with h | h <;> rw [h] at hmin <;> linarith
      have := ih S hb'
      have hrest : (rest.length : ℚ) * D ≤ rest.length *
          (N * ((4 * ((rest.length + 1 : ℕ) : ℚ) + 1) / 2^b)) := by gcongr
      push_cast at hrest hD' ⊢
      nlinarith

theorem phiS_lt_one {K : ℕ} (hK : 1 ≤ K) {covers : List (α → Bool)}
    {caps : List ((α → Bool) × ℕ)} {R : List α} (h : phiS K covers caps R [] < 1) :
    (∀ c ∈ covers, R.any c = true) ∧ (∀ a ∈ caps, R.countP a.1 < a.2) := by
  unfold phiS at h
  simp only [List.countP_nil, pow_zero, mul_one] at h
  have hA : 0 ≤ (covers.map fun c => if R.any c then (0:ℚ) else 1).sum := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
    split_ifs <;> norm_num
  have hB : 0 ≤ (caps.map fun a => min (1:ℚ) ((2:ℚ)^(R.countP a.1) / 2^a.2)).sum := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
    positivity
  constructor
  · intro c hc
    by_contra hne
    have hle := List.single_le_sum (l := covers.map fun c =>
        if R.any c then (0:ℚ) else 1) (by
      intro y hy
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hy
      split_ifs <;> norm_num) _ (List.mem_map_of_mem hc)
    simp only [hne, ↓reduceIte] at hle
    linarith
  · intro a ha
    have hle := List.single_le_sum (l := caps.map fun a =>
        min (1:ℚ) ((2:ℚ)^(R.countP a.1) / 2^a.2)) (by
      intro y hy
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
      positivity) _ (List.mem_map_of_mem ha)
    have hlt : min (1:ℚ) ((2:ℚ)^(R.countP a.1) / 2^a.2) < 1 := by linarith
    have hlt' : (2:ℚ)^(R.countP a.1) / 2^a.2 < 1 := by
      by_contra hge; push Not at hge; rw [min_eq_left hge] at hlt; linarith
    rw [div_lt_one (by positivity)] at hlt'
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp hlt'

theorem runFix_mem (K b : ℕ) (covers : List (α → Bool)) (caps : List ((α → Bool) × ℕ)) :
    ∀ (rest S : List α) (x : α), x ∈ runFix K b covers caps S rest → x ∈ S ∨ x ∈ rest := by
  intro rest
  induction rest with
  | nil => intro S x hx; exact Or.inl hx
  | cons y rest ih =>
    intro S x hx
    simp only [runFix] at hx
    split_ifs at hx
    · rcases ih _ _ hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases ih _ _ hx with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The fixed-point pass meets every cover set and cap if the exact start potential plus the
accumulated rounding slack is below `1`. -/
theorem runFix_spec {K b : ℕ} (hK : 1 ≤ K) {covers : List (α → Bool)}
    {caps : List ((α → Bool) × ℕ)} {xs : List α} (hb : 4 * xs.length ≤ 2^b)
    (h : phi (1/(K:ℚ)) covers caps [] xs +
      xs.length * ((covers.length + caps.length) * ((4 * xs.length + 1) / 2^b)) < 1) :
    (∀ c ∈ covers, (runFix K b covers caps [] xs).any c = true) ∧
      (∀ a ∈ caps, (runFix K b covers caps [] xs).countP a.1 < a.2) :=
  phiS_lt_one hK (lt_of_le_of_lt ((runFix_phiS K b hK covers caps xs [] hb).trans
    (by linarith [phiS_le_phi K hK covers caps [] xs])) h)

end APSPResearch.Mix.Greedy

#print axioms APSPResearch.Mix.Greedy.runFix_spec

end

/-! ### merged from `FrontierH2_MixLocal_SampleFixMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The fixed-point sampler `UnitAct.smpFix`

Same candidates, cover sets, caps and rate `1/K` as `smpOf`. The greedy decisions use the
`ℕ` fixed-point potential `Greedy.phiHat` with `b = fixBits U = 10n+6` bits, and the same
cover-completion pass follows.

* `smpFix_ok`: the corrected spec, the same conclusion as `smpOf_ok`. The exact start
  potential is `< 3/4` (`phi0_lt`), and the rounding slack `ℓ·N·(4ℓ+1)/2^b` is `< 1/4`
  (`fix_slack_lt`, `ℓ ≤ 5^n` candidates, `N ≤ 3·25^n` terms).
* `smpFix_correct_of`: Covers and Shaped for every profile, as long as each incidence has an
  eligible word. This needs no rate or precision fact; completion guarantees it.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

/-- The fixed-point precision `b = 10n + 6`. -/
def fixBits (U : UnitSpec) : ℕ := 10 * U.n + 6

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

/-- The fixed-point deterministic sample. -/
def smpFix (ρ : Fin (U.L+1) → ℕ) : A.Sample := fun p =>
  Greedy.complete (A.coverList ρ p) (A.cands ρ p)
    (Greedy.runFix (A.rateK ρ) (fixBits U) (A.coverList ρ p) (A.capList ρ p) [] (A.cands ρ p))

theorem length_cands_le (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) : (A.cands ρ p).length ≤ 5 ^ U.n :=
  (List.length_filter_le _ _).trans (length_allWords _).le

theorem length_capList_le (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    (A.capList ρ p).length ≤ 2 * 5 ^ U.n := by
  unfold capList
  rw [List.length_append, List.length_map, length_allWords]
  have := (List.length_filterMap_le (fun q => if A.prefixIdx q = some p then
    some ((fun ω => decide (A.RouteOK ρ p q ω)), A.tR ρ) else none) (allWords U.n)).trans
    (length_allWords U.n).le
  omega

theorem fix_bits_ge (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    4 * (A.cands ρ p).length ≤ 2 ^ fixBits U := by
  have h1 := A.length_cands_le ρ p
  have h2 : 5 ^ U.n ≤ 8 ^ U.n := Nat.pow_le_pow_left (by norm_num) _
  have h4 : 8 ^ U.n ≤ 2 ^ (10 * U.n) := by
    rw [show (8:ℕ) = 2^3 by norm_num, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold fixBits
  rw [pow_add]
  omega

/-- The accumulated rounding slack is below `1/4`. -/
theorem fix_slack_lt (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    ((A.cands ρ p).length : ℚ) * (((A.coverList ρ p).length + (A.capList ρ p).length) *
      ((4 * (A.cands ρ p).length + 1) / 2 ^ fixBits U)) < 1/4 := by
  set ℓ := (A.cands ρ p).length
  set N := (A.coverList ρ p).length + (A.capList ρ p).length
  have hℓ : ℓ ≤ 5 ^ U.n := A.length_cands_le ρ p
  have hN : N ≤ 3 * 25 ^ U.n := by
    have := A.length_coverList_le ρ p
    have := A.length_capList_le ρ p
    have : 5 ^ U.n ≤ 25 ^ U.n := Nat.pow_le_pow_left (by norm_num) _
    omega
  have h1 : 1 ≤ 5 ^ U.n := Nat.one_le_pow _ _ (by norm_num)
  have hnat : ℓ * N * (4 * ℓ + 1) * 4 < 2 ^ fixBits U := by
    have e1 : 2 ^ fixBits U = 64 * 1024 ^ U.n := by
      unfold fixBits; rw [pow_add, pow_mul]; norm_num; ring
    have e2 : 5 ^ U.n * 25 ^ U.n * 5 ^ U.n = 625 ^ U.n := by
      rw [← mul_pow, ← mul_pow]; norm_num
    have h625 : 625 ^ U.n ≤ 1024 ^ U.n := Nat.pow_le_pow_left (by norm_num) _
    calc ℓ * N * (4 * ℓ + 1) * 4 ≤ 5 ^ U.n * (3 * 25 ^ U.n) * (5 * 5 ^ U.n) * 4 := by
          gcongr; omega
      _ = 60 * (5 ^ U.n * 25 ^ U.n * 5 ^ U.n) := by ring
      _ = 60 * 625 ^ U.n := by rw [e2]
      _ < 64 * 1024 ^ U.n := by
          have : 0 < 625 ^ U.n := by positivity
          omega
      _ = _ := e1.symm
  have hq : ((ℓ * N * (4 * ℓ + 1) : ℕ) : ℚ) * 4 < 2 ^ fixBits U := by
    have : ((ℓ * N * (4 * ℓ + 1) * 4 : ℕ) : ℚ) < ((2 ^ fixBits U : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul (ℓ * N * (4 * ℓ + 1)) 4] at this
    push_cast at this ⊢
    exact this
  have hb : (0:ℚ) < 2 ^ fixBits U := by positivity
  have heq : (ℓ : ℚ) * (((A.coverList ρ p).length + (A.capList ρ p).length) *
      ((4 * ℓ + 1) / 2 ^ fixBits U)) = ((ℓ * N * (4 * ℓ + 1) : ℕ) : ℚ) / 2 ^ fixBits U := by
    simp only [N]; push_cast; ring
  rw [heq, div_lt_iff₀ hb]
  linarith

/-- The fixed-point sampler meets the corrected spec. -/
theorem smpFix_ok (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d : Fin (U.L+1), A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d) :
    A.Covers ρ (A.smpFix ρ) ∧ A.Shaped ρ (A.smpFix ρ) ∧
      (∀ p κ, (A.copyCount ρ (A.smpFix ρ) p κ : ℝ) ≤
        listFactor U * ((A.aboveCount ρ : ℝ) / A.eligCount ρ + 1)) ∧
      (∀ p q, A.prefixIdx q = some p → (A.routeCount ρ (A.smpFix ρ) p q : ℝ) ≤
        listFactor U * ((A.compatCount ρ : ℝ) / A.eligCount ρ + 1)) := by
  have hK : 1 ≤ A.rateK ρ := le_max_left _ _
  have hrun := fun p => Greedy.runFix_spec hK (A.fix_bits_ge ρ p)
    (lt_of_lt_of_eq (add_lt_add (A.phi0_lt ρ hρ p) (A.fix_slack_lt ρ p)) (by norm_num))
  have hS : ∀ p, A.smpFix ρ p = Greedy.runFix (A.rateK ρ) (fixBits U) (A.coverList ρ p)
      (A.capList ρ p) [] (A.cands ρ p) :=
    fun p => Greedy.complete_of_covered _ _ _ (hrun p).1
  refine A.sampleOK_of ρ hρ _ (fun p => by rw [hS]; exact (hrun p).1)
    (fun p => by rw [hS]; exact (hrun p).2) (fun p ω hω => ?_)
  rw [hS] at hω
  rcases Greedy.runFix_mem _ _ _ _ _ _ ω hω with h | h
  · simp at h
  · exact h

/-- Correctness for every profile: completion covers every incidence that has an eligible
word, and all sampled words are candidates. -/
theorem smpFix_correct_of (ρ : Fin (U.L+1) → ℕ)
    (hex : ∀ q b, U.Inc ρ q b → ∀ p, A.prefixIdx q = some p →
      ∃ ω, A.Eligible p q (A.rawKey p b).1 ω) :
    A.Covers ρ (A.smpFix ρ) ∧ A.Shaped ρ (A.smpFix ρ) := by
  refine ⟨?_, ?_⟩
  · intro q b hinc
    obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.mp hinc.2.1
    obtain ⟨p, hp⟩ := A.prefixIdx_exists hfp
    refine ⟨p, hp, ?_⟩
    have hmem : (fun ω => decide (A.Eligible p q (A.rawKey p b).1 ω)) ∈ A.coverList ρ p := by
      unfold coverList
      refine List.mem_flatMap.mpr ⟨q, mem_allWords q, List.mem_filterMap.mpr
        ⟨b, mem_allWords b, ?_⟩⟩
      rw [if_pos ⟨hinc, hp⟩]
    obtain ⟨ω, hω⟩ := hex q b hinc p hp
    have hcand : ω ∈ A.cands ρ p := by
      unfold cands
      exact List.mem_filter.mpr ⟨mem_allWords ω,
        decide_eq_true (A.eligible_shaped ρ hinc hp hω)⟩
    have := Greedy.complete_covers (A.coverList ρ p) (A.cands ρ p)
      (Greedy.runFix (A.rateK ρ) (fixBits U) (A.coverList ρ p) (A.capList ρ p) [] (A.cands ρ p))
      _ hmem ⟨ω, hcand, decide_eq_true hω⟩
    obtain ⟨ω', hω', hel⟩ := List.any_eq_true.mp this
    exact ⟨ω', hω', of_decide_eq_true hel⟩
  · intro p ω hω
    have h : ω ∈ A.cands ρ p := by
      rcases Greedy.complete_mem _ _ _ ω hω with h | h
      · rcases Greedy.runFix_mem _ _ _ _ _ _ ω h with h | h
        · simp at h
        · exact h
      · exact h
    unfold cands at h
    exact of_decide_eq_true (List.mem_filter.mp h).2

end UnitAct

end APSPResearch.Mix

#print axioms APSPResearch.Mix.UnitAct.smpFix_ok
#print axioms APSPResearch.Mix.UnitAct.smpFix_correct_of

end

/-! ### merged from `FrontierH2_Q3_SamplesSkel` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Samples stage: sub-skeleton (parts, all `sorry`)

Pure layer (this file, generic in the candidate type):
* `runFix_delta_iff`: the greedy test only reads the terms whose set contains the candidate.
* `runCnt`: the counter form of `runFix` (per set: hit flag / count of included members and
  count of undecided members), proved equal to `runFix`.
* `smpFix_correct_all`: `SmpCorrect` for every input (needs `hex`, see report).
Native layer: the formats and part specifications are in `FrontierH2_Q3_SamplesFmt`, the part
stubs in `FrontierH2_Q3_SamplesParts`, and the proved assembly in `FrontierH2_Q3_Samples`.
`samplesParts` below is the earlier plan; the precise list is in `FrontierH2_Q3_SamplesParts`.
-/

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- Only the sets containing `x` change when `x` is added. -/
theorem runFix_delta_iff {α : Type} (K b : ℕ) (covers : List (α → Bool))
    (caps : List ((α → Bool) × ℕ)) (S rest : List α) (x : α) :
    Greedy.phiHat K b covers caps (x :: S) rest ≤ Greedy.phiHat K b covers caps S rest ↔
      ((covers.filter fun c => c x).map (fun c => if (x :: S).any c then 0
          else Greedy.covHat K b (rest.countP c))).sum +
        ((caps.filter fun a => a.1 x).map fun a => Greedy.capHat K b ((x :: S).countP a.1)
          (rest.countP a.1) a.2).sum ≤
      ((covers.filter fun c => c x).map (fun c => if S.any c then 0
          else Greedy.covHat K b (rest.countP c))).sum +
        ((caps.filter fun a => a.1 x).map fun a => Greedy.capHat K b (S.countP a.1)
          (rest.countP a.1) a.2).sum := by
  have key : ∀ {β : Type} (l : List β) (p : β → Bool) (f g : β → ℕ),
      (∀ y ∈ l, p y = false → f y = g y) →
      (l.map f).sum + ((l.filter p).map g).sum = (l.map g).sum + ((l.filter p).map f).sum := by
    intro β l p f g h
    induction l with
    | nil => simp
    | cons y l ih =>
      have ih' := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      by_cases hy : p y = true
      · simp [List.filter_cons, hy] at *
        omega
      · have hy' : p y = false := by simpa using hy
        have := h y (List.mem_cons_self ..) hy'
        simp [List.filter_cons, hy'] at *
        omega
  unfold Greedy.phiHat
  have hc := key covers (fun c => c x)
    (fun c => if (x :: S).any c then 0 else Greedy.covHat K b (rest.countP c))
    (fun c => if S.any c then 0 else Greedy.covHat K b (rest.countP c)) (by
      intro c _ hc
      simp [List.any_cons, hc])
  have hk := key caps (fun a => a.1 x)
    (fun a => Greedy.capHat K b ((x :: S).countP a.1) (rest.countP a.1) a.2)
    (fun a => Greedy.capHat K b (S.countP a.1) (rest.countP a.1) a.2) (by
      intro a _ ha
      simp [List.countP_cons, ha])
  omega

/-- The counter state of a pass: per cover set the hit flag, per cap the included count; the
undecided counts are the `rest` counts, kept as running tables. -/
structure GreedyCnt (nc nk : ℕ) where
  hit : Fin nc → Bool
  covRem : Fin nc → ℕ
  capX : Fin nk → ℕ
  capRem : Fin nk → ℕ

/-- `SampleCorrect` of the sampler for every input and every replay action: an incidence forces
`ρ d ≤ shellSize d`, hence `ρ d + w d ≤ shellSize d` for the action `unitActOf`, hence an
eligible word exists. -/
theorem smpFix_correct_all (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) (act : PriceTreeReplay.Action) :
    (unitActOf U ρ act).Covers ρ ((unitActOf U ρ act).smpFix ρ) ∧
      (unitActOf U ρ act).Shaped ρ ((unitActOf U ρ act).smpFix ρ) := by
  refine UnitAct.smpFix_correct_of _ ρ ?_
  intro q b hinc p hp
  have hρ : ∀ d, ρ d ≤ U.shellSize d := by
    intro d
    obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.mp hinc.2.1
    rw [← U.shell_card' hinc.1 hfp d, ← congrFun hinc.2.2.2 d]
    exact (Finset.card_filter_le _ _)
  have h1 := unitActOf_feasible U ρ act hρ
  have h2 := UnitAct.eligCount_le_card (unitActOf U ρ act) ρ (fun d hd => h1 d hd) hinc hp
  have h3 := UnitAct.eligCount_pos (unitActOf U ρ act) ρ (fun d hd => h1 d hd)
  obtain ⟨ω, hω⟩ := Finset.card_pos.mp (lt_of_lt_of_le h3 h2)
  exact ⟨ω, (Finset.mem_filter.mp hω).2⟩

/-! ## Native part list (each a `Nonempty (H2QStage _ _)` or an `IEnds` lemma, to be stated when
the first is proved):
* P1 `smpWords`   : base-5 word decode/encode, `h2Q3WordCode`, the loop over all `5^n` words.
* P2 `smpUnit`    : native evaluators of `ShapedW`, `Inc`, `prefixIdx`, `rawKey`, `Eligible`,
                    `KeyFits`, `RouteOK` from the catalog/prefix tables (read-only).
* P3 `smpNum`     : native `mulUp`, `shrUp`, `covHat`, `powF`, `capHat` on O(n)-bit words with
                    the word-bound proof (`10n+6` bits, `K ≤ 5^n`); correct vs the pure defs.
* P4 `smpCount`   : the counter tables (cover/cap membership, remaining counts) per prefix.
* P5 `smpGreedy`  : the greedy loop (delta test) and its spec `= runFix`.
* P6 `smpComplete`: the completion pass `= complete`.
* P7 `smpDriver`  : loops over `(τ, valid c, f, p)`, writes `smpTab`, base/ptr/len records.
* P8 `smpAssemble`: the `H2QStage` (`need`, `K`, `g`, polynomial bound; `SmpAt` and `SmpGood`
                    from `smpFix_ok`, the regular-set threshold `N₀`). -/
def samplesParts : Unit := ()

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IColsCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, cols part: the code

The library `l2wcLib` of `frontierL2WI_cols` (all frames are lists of naturals):

| # | procedure | frame | content |
|---|---|---|---|
| 0 | `l2wcEntry` | `[0, r, fr]` | read the context, call the parts, write the record |
| 1 | `l2wcCeilBody` | `[a, b]` | `⌈a/b⌉` by counting |
| 2 | `l2wcTablesBody` | `[cut, sites, cb, M, H, tab0, tab1, T]` | for every size `j < cut`: `chan` |
| 3 | `l2wcChanBody` | `[j, sites, cb, M, H, tab0, tab1, T, g]` | visit the size-`j` subsets of `Fin sites` in lexicographic order |
| 4 | `l2wcVisitBody` | `[j, cb, M, H, tab0, tab1, T, g]` | count the low coordinates, write the two class codes of the `T` copies of channel `g` |
| 5 | `l2wcClassesBody` | `[ct, lp, H, slabs, copies, tab0, tab1, lengths]` | for every class `κ < 4H`: header and list |
| 6 | `l2wcClassBody` | `[lp, cnt, slabs, copies, codes, lengths, κ]` | for every slab: `slab` |
| 7 | `l2wcSlabBody` | `[lp, cnt, slab, copies, codes, lengths, κ]` | for every copy with code `κ`: `copy` |
| 8 | `l2wcCopyBody` | `[lp, cnt, slab, c, len]` | the triples `(slab, c, deg)`, `deg < len` |
| 9 | `fillBody` | | |
| 10 | `selectorSubsetSuffixBody` | | |
| 11 | `selectorSubsetPivotBody` | | |
| 12 | `selectorSubsetStepBody` | | |
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

/-! ## Code -/

/-- `q := 0; while q·b < a: q := q+1`; returns `⌈a/b⌉`. -/
def l2wcCeilBody : Stmt :=
  .set 2 (k 0) ;;
  .while (v 2 *' v 1 <' v 0) (.set 2 (v 2 +' k 1)) ;;
  .set 0 (v 2)

/-- One subset (frame `[j, cb, M, H, tab0, tab1, T, o]`): `A = #{i < j | cb[i] < M}`,
`B = j-A`, `rem = (H-1)-max(A,B)` (truncated), then fill `T` cells at `tab0+o` with
`rem+H·[A<B]` and at `tab1+o` with `rem+H·(2+[B<A])`. -/
def l2wcVisitBody (pFill : ℕ) : Stmt :=
  .set 8 (k 0) ;;
  Stmt.for 9 (v 0) (.ite (M (v 1 +' v 9) <' v 2) (.set 8 (v 8 +' k 1)) .skip) ;;
  .set 10 (v 0 -' v 8) ;;
  .set 11 (v 8) ;;
  .ite (v 8 <' v 10) (.set 11 (v 10)) .skip ;;
  .set 12 (k 0) ;;
  .ite (v 11 <' v 3) (.set 12 (v 3 -' k 1 -' v 11)) .skip ;;
  .set 13 (v 12) ;;
  .ite (v 8 <' v 10) (.set 13 (v 12 +' v 3)) .skip ;;
  .set 14 (v 12 +' v 3 +' v 3) ;;
  .ite (v 10 <' v 8) (.set 14 (v 14 +' v 3)) .skip ;;
  .call pFill [v 4 +' v 7, v 6, v 13] 15 ;;
  .call pFill [v 5 +' v 7, v 6, v 14] 15 ;;
  .set 0 (k 0)

/-- All size-`j` subsets (frame `[j, sites, cb, M, H, tab0, tab1, T, o]`), from the table offset
`o = g·T`; returns `(g+C(sites, j))·T`. -/
def l2wcChanBody (pSuffix pStep pVisit : ℕ) : Stmt :=
  .call pSuffix [v 0, v 2, k 0] 9 ;;
  .set 9 (k 1) ;;
  .while (k 0 <' v 9)
    (.call pVisit [v 0, v 2, v 3, v 4, v 5, v 6, v 7, v 8] 10 ;;
     .set 8 (v 8 +' v 7) ;;
     .call pStep [v 0, v 1, v 2] 9) ;;
  .set 0 (v 8)

/-- All sizes `j < cut` (frame `[cut, sites, cb, M, H, tab0, tab1, T]`). -/
def l2wcTablesBody (pChan : ℕ) : Stmt :=
  .set 8 (k 0) ;;
  Stmt.for 9 (v 0) (.call pChan [v 9, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] 8) ;;
  .set 0 (v 8)

/-- The triples of one copy (frame `[lp, cnt, slab, c, len]`); returns `cnt+len`. -/
def l2wcCopyBody : Stmt :=
  Stmt.for 5 (v 4) (
    .set 6 (v 0 +' k 3 *' v 1) ;;
    .store (v 6) (v 2) ;;
    .store (v 6 +' k 1) (v 3) ;;
    .store (v 6 +' k 2) (v 5) ;;
    .set 1 (v 1 +' k 1)) ;;
  .set 0 (v 1)

/-- One slab of a class (frame `[lp, cnt, slab, copies, codes, lengths, κ]`). -/
def l2wcSlabBody (pCopy : ℕ) : Stmt :=
  Stmt.for 7 (v 3) (.ite (M (v 4 +' v 7) =' v 6)
    (.call pCopy [v 0, v 1, v 2, v 7, M (v 5 +' v 7)] 1) .skip) ;;
  .set 0 (v 1)

/-- One class (frame `[lp, cnt, slabs, copies, codes, lengths, κ]`). -/
def l2wcClassBody (pSlab : ℕ) : Stmt :=
  Stmt.for 7 (v 2) (.call pSlab [v 0, v 1, v 7, v 3, v 4, v 5, v 6] 1) ;;
  .set 0 (v 1)

/-- All classes (frame `[ct, lp, H, slabs, copies, tab0, tab1, lengths]`): class `κ < 4H` uses
`tab0` if `κ < 2H` and `tab1` otherwise; header `[lp+3·cnt, len]` at `ct+2κ`. Returns the total
count. -/
def l2wcClassesBody (pClass : ℕ) : Stmt :=
  .set 8 (k 0) ;;
  Stmt.for 9 (k 4 *' v 2) (
    .set 10 (v 5) ;;
    .ite (v 9 <' k 2 *' v 2) .skip (.set 10 (v 6)) ;;
    .store (v 0 +' k 2 *' v 9) (v 1 +' k 3 *' v 8) ;;
    .call pClass [v 1, v 8, v 3, v 4, v 10, v 7, v 9] 11 ;;
    .store (v 0 +' k 2 *' v 9 +' k 1) (v 11 -' v 8) ;;
    .set 8 (v 11)) ;;
  .set 0 (v 8)

/-- The arguments of the tables call. -/
def l2wcTablesArgs : List Expr := [v 8, v 9, v 2, v 11, v 12, v 14, v 15, v 10]

/-- The arguments of the classes call. -/
def l2wcClassesArgs : List Expr := [v 16, v 17, v 12, v 13, v 7, v 14, v 15, v 6]

/-- The entry (frame `[0, r, fr]`). -/
def l2wcEntry (pCeil pTables pClasses : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 3)) ;;
  .set 4 (M (v 3 +' k 10)) ;;
  .set 5 (M (v 3 +' k 1)) ;;
  .set 6 (M (v 3 +' k 9)) ;;
  .set 7 (M (v 5 +' k 1)) ;;
  .set 8 (M (v 5 +' k 2)) ;;
  .set 9 (M (v 5 +' k 3)) ;;
  .set 10 (M (v 5 +' k 4)) ;;
  .call pCeil [v 9, k 2] 11 ;;
  .call pCeil [v 11 +' k 1, k 2] 12 ;;
  .call pCeil [M (v 4 +' k 0), M (v 4 +' k 5)] 13 ;;
  .set 14 (v 2 +' v 9) ;;
  .set 15 (v 14 +' v 7) ;;
  .set 16 (v 15 +' v 7) ;;
  .set 17 (v 16 +' k 8 *' v 12) ;;
  .call pTables l2wcTablesArgs 18 ;;
  .call pClasses l2wcClassesArgs 18 ;;
  .set 19 (v 17 +' k 3 *' v 18) ;;
  .store (v 19) (v 19 +' k 7) ;;
  .store (v 19 +' k 1) (M (v 1 +' k 1)) ;;
  .store (v 19 +' k 2) (M (v 1 +' k 2)) ;;
  .store (v 19 +' k 3) (v 3) ;;
  .store (v 19 +' k 4) (M (v 1 +' k 4)) ;;
  .store (v 19 +' k 5) (M (v 1 +' k 5)) ;;
  .store (v 19 +' k 6) (v 16) ;;
  .set 0 (v 19)

/-- The library. -/
def l2wcLib (base : ℕ) : Program :=
  [l2wcEntry (base+1) (base+2) (base+5),
   l2wcCeilBody,
   l2wcTablesBody (base+3),
   l2wcChanBody (base+10) (base+12) (base+4),
   l2wcVisitBody (base+9),
   l2wcClassesBody (base+6),
   l2wcClassBody (base+7),
   l2wcSlabBody (base+8),
   l2wcCopyBody,
   fillBody,
   selectorSubsetSuffixBody,
   selectorSubsetPivotBody,
   selectorSubsetStepBody (base+11) (base+10)]

theorem l2wcLib_get {P : Program} {base : ℕ} (h : Installed P base (l2wcLib base)) :
    P[base]? = some (l2wcEntry (base+1) (base+2) (base+5)) ∧
    P[base+1]? = some l2wcCeilBody ∧
    P[base+2]? = some (l2wcTablesBody (base+3)) ∧
    P[base+3]? = some (l2wcChanBody (base+10) (base+12) (base+4)) ∧
    P[base+4]? = some (l2wcVisitBody (base+9)) ∧
    P[base+5]? = some (l2wcClassesBody (base+6)) ∧
    P[base+6]? = some (l2wcClassBody (base+7)) ∧
    P[base+7]? = some (l2wcSlabBody (base+8)) ∧
    P[base+8]? = some l2wcCopyBody ∧
    P[base+9]? = some fillBody ∧
    P[base+10]? = some selectorSubsetSuffixBody ∧
    P[base+11]? = some selectorSubsetPivotBody ∧
    P[base+12]? = some (selectorSubsetStepBody (base+11) (base+10)) := by
  have g := fun i (hi : i < 13) => h i (by simp [l2wcLib]; omega)
  refine ⟨by simpa [l2wcLib] using g 0 (by omega),by simpa [l2wcLib] using g 1 (by omega),
    by simpa [l2wcLib] using g 2 (by omega),by simpa [l2wcLib] using g 3 (by omega),
    by simpa [l2wcLib] using g 4 (by omega),by simpa [l2wcLib] using g 5 (by omega),
    by simpa [l2wcLib] using g 6 (by omega),by simpa [l2wcLib] using g 7 (by omega),
    by simpa [l2wcLib] using g 8 (by omega),by simpa [l2wcLib] using g 9 (by omega),
    by simpa [l2wcLib] using g 10 (by omega),by simpa [l2wcLib] using g 11 (by omega),
    by simpa [l2wcLib] using g 12 (by omega)⟩

/-! ## Bridges for the subset procedures -/

section Bridges

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wc_suffix_imeets {p len ptr first : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some selectorSubsetSuffixBody) (hptr : ptr+len ≤ lim.space)
    (hfit : ((first+len : ℕ) : ℤ) ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hone : 1 ≤ lim.word) :
    IMeets lim P p d [(len : ℤ),(ptr : ℤ),(first : ℤ)] μ r (16*len+15) fun _ μ' r' =>
      (∀ j < len, μ' (ptr+j) = ((first+j : ℕ) : ℤ)) ∧ SameOutside μ μ' ptr len ∧ r ⊆ r' ∧
      oracleLightDenseSpan r' ptr len := by
  refine (IMeets.of_meets (r := r) (Rl := fun _ r' => r ⊆ r' ∧ oracleLightDenseSpan r' ptr len)
    (selectorSubsetSuffix_meets (d := d) (μ := μ) hp hptr hfit hw hone) ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.2.1,h.1.2.2,h.2⟩)
  intro body out t hb he
  rw [hp,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',hI,hw'⟩ := oracleLightGoodCatalogSubsetSuffix_initialized (ready := r) he
  exact ⟨r',hI,hI.keeps,by simpa [frame] using hw'⟩

theorem l2wc_step_imeets {p pPivot pSuffix k n ptr : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (a : ℕ → ℕ)
    (hp : P[p]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (ha : ∀ j < k, μ (ptr+j) = (a j : ℤ)) (haFit : ∀ j < k, a j < n)
    (hk : k ≤ n) (hptr : ptr+k ≤ lim.space) (hn : (n : ℤ) ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d < lim.depth)
    (hSpan : oracleLightDenseSpan r ptr k) :
    IMeets lim P p d [(k : ℤ),(n : ℤ),(ptr : ℤ)] μ r (60*k+95) fun ret μ' r' =>
      (let q := selectorSubsetPivot a n k k
       if q = 0 then ret = 0 ∧ μ' = μ else
        ret = 1 ∧
        (∀ j < k, μ' (ptr+j) = ((if j < q-1 then a j else a (q-1)+1+(j-(q-1)) : ℕ) : ℤ)) ∧
        SameOutside μ μ' ptr k) ∧ r ⊆ r' ∧ oracleLightDenseSpan r' ptr k := by
  refine (IMeets.of_meets (r := r) (Rl := fun _ r' => r ⊆ r' ∧ oracleLightDenseSpan r' ptr k)
    (selectorSubsetStep_meets (d := d) (μ := μ) a hp hPivot hSuffix ha haFit hk hptr hn hw hone
      hdepth) ?_).mono le_rfl (fun _ _ _ h => ⟨h.1,h.2⟩)
  intro body out t hb he
  rw [hp,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',hI,hw'⟩ := oracleLightGoodCatalogSubsetStep_initialized (ready := r) a hPivot hSuffix
    ha haFit hk hptr hn hw hone hSpan he
  exact ⟨r',hI,hI.keeps,hw'⟩

end Bridges

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawBandsGlue` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw bands: the composition `frontierL2WBV_rawBands_of`

`bt := src [lay, rt, B, w, bL, bR, slab, g]` ; `fwht [lay, bt, B, M bt]` ; `return bt`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- Frame `[lay, rt, sc, B, w, bL, bR, slab, g, bt, _]`. -/
def l2wbvBandsBody (pS pF : ℕ) : Stmt :=
  .call pS [v 0, v 1, v 3, v 4, v 5, v 6, v 7, v 8] 9 ;;
  .call pF [v 0, v 9, v 3, M (v 9)] 10 ;;
  .set 0 (v 9)

def l2wbvBandsLib {ps : PlanStage} (S : L2WBVBandSrc ps) (F : L2WBVBandFwht ps) (base : ℕ) : Program :=
  l2wbvBandsBody (base+1+S.entry) (base+1+(S.lib (base+1)).length+F.entry) ::
    (S.lib (base+1) ++ F.lib (base+1+(S.lib (base+1)).length))

theorem l2wbvBandsLib_installed {ps : PlanStage} (S : L2WBVBandSrc ps) (F : L2WBVBandFwht ps)
    {P : Program} {base : ℕ} (h : Installed P base (l2wbvBandsLib S F base)) :
    P[base+0]? = some (l2wbvBandsBody (base+1+S.entry) (base+1+(S.lib (base+1)).length+F.entry)) ∧
    Installed P (base+1) (S.lib (base+1)) ∧
    Installed P (base+1+(S.lib (base+1)).length) (F.lib (base+1+(S.lib (base+1)).length)) := by
  set a := (S.lib (base+1)).length
  refine ⟨by rw [h 0 (by simp [l2wbvBandsLib])]; simp [l2wbvBandsLib,a],?_,?_⟩
  · intro i hi
    have := h (1+i) (by simp [l2wbvBandsLib,a] at hi ⊢; omega)
    rw [show base+(1+i) = base+1+i by omega] at this
    rw [this,l2wbvBandsLib]
    simp only [List.getElem?_cons_succ,show 1+i = i+1 by omega]
    rw [List.getElem?_append_left hi]
  · intro i hi
    have := h (1+a+i) (by simp [l2wbvBandsLib,a] at hi ⊢; omega)
    rw [show base+(1+a+i) = base+1+a+i by omega] at this
    rw [this,l2wbvBandsLib]
    simp only [show 1+a+i = (a+i)+1 by omega,List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by omega)]
    simp only [a, Nat.add_sub_cancel_left]

/-- The table of Walsh sums is the band table. -/
theorem l2wbvBandTab_of_src {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {source mem' mem : ℕ → ℤ}
    {live live' : Set ℤ} {rt f₁ e₁ bt f slab : ℕ} {w : ℤ} {bL bR : ℕ}
    (hRes : L2WBVResAt x source mem live rt f₁ e₁)
    (hT : L2WBVSrcTabAt x hp (fun ρ nb fq h => ∑ a : Fin (outer x hp) → Bool,
        binaryWalsh a fq * l2wbvSrcVal x hp (fun c => mem (rt+1+c)) slab (decide (w = 1))
          (if w = 1 then bR else bL) ρ nb a h) (2^outer x hp) mem' live' bt f) :
    L2WBVBandTabAt x hp
      (l2bkBand x hp source (slab*(x.n*x.n)) (decide (w = 1)) (if w = 1 then bR else bL)) mem' live' bt f := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hT
  refine ⟨h1,h2,h3,by exact_mod_cast h4,fun Q hQ ρ hρ hs nb fq h => ?_⟩
  rw [h5 ρ hρ nb fq h]
  unfold walshTransformBand
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [l2wbv_bandSrc_eq source (fun c => mem (rt+1+c)) (fun a ha b hb => ?_) slab _ _ Q hQ ρ hs nb a h]
  have := hRes.2.2.2.2 a ha b hb
  rw [show rt+1+(a*x.n+b) = rt+1+(a*x.n+b) from rfl]
  exact ⟨this.1, by simpa [Nat.add_assoc] using this.2⟩

@[simp] theorem l2wbvb_toNat (a : ℕ) : ((a : ℤ)).toNat = a := Int.toNat_natCast a

set_option maxHeartbeats 8000000 in
/-- (glue) The band tables from the source table and the in-place transform. -/
theorem frontierL2WBV_rawBands_of (ps : PlanStage) (S : L2WBVBandSrc ps) (F : L2WBVBandFwht ps) :
    Nonempty (L2WBVRawBands ps) := by
  obtain ⟨s1,k1,h1⟩ := S.scratch_poly
  obtain ⟨s2,k2,h2⟩ := F.scratch_poly
  obtain ⟨w1,l1,g1⟩ := S.word_poly
  obtain ⟨w2,l2,g2⟩ := F.word_poly
  refine ⟨{
    lib := l2wbvBandsLib S F
    entry := 0
    C := S.C+F.C+100
    depth := S.depth+F.depth+1
    scratch := fun pars => S.scratch pars+F.scratch pars
    scratch_poly := ?_
    word := fun pars => S.word pars+F.word pars
    word_poly := ?_
    spec := ?_ }⟩
  · refine ⟨s1+s2+1,k1+k2,fun pars => ?_⟩
    show S.scratch pars+F.scratch pars ≤ _
    have a1 := polyBound_mono (show s1 ≤ s1+s2 by omega) (show k1 ≤ k1+k2 by omega) pars
    have a2 := polyBound_mono (show s2 ≤ s1+s2 by omega) (show k2 ≤ k1+k2 by omega) pars
    have e1 := h2Q_polyBound_succ (s1+s2) (k1+k2) pars
    have := h1 pars; have := h2 pars
    omega
  · refine ⟨w1+w2+1,l1+l2,fun pars => ?_⟩
    show S.word pars+F.word pars ≤ _
    have a1 := polyBound_mono (show w1 ≤ w1+w2 by omega) (show l1 ≤ l1+l2 by omega) pars
    have a2 := polyBound_mono (show w2 ≤ w1+w2 by omega) (show l2 ≤ l1+l2 by omega) pars
    have e1 := h2Q_polyBound_succ (w1+w2) (l1+l2) pars
    have := g1 pars; have := g2 pars
    omega
  intro base P hInst lim d x _ hp source plan gh mem live rt f₁ e₁ sc top g w bL bR slab
    hLaid h11 hRes he1 hSc htop hDep hSp hsw hWd
  beta_reduce
  obtain ⟨hb0,hIS,hIF⟩ := l2wbvBandsLib_installed S F hInst
  have hWS : (S.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_add_right _ _) hWd
  have hWF : (F.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_add_left _ _) hWd
  have hrl1 : 1 ≤ l2wbvRootLine x hp := by
    unfold l2wbvRootLine; exact Nat.le_mul_of_pos_right _ (by omega) |>.trans' (Nat.one_le_pow _ _ (by norm_num))
  have hd : d < lim.depth := by omega
  have hTX : (S.C+F.C+100)*l2wbvRootLine x hp = S.C*l2wbvRootLine x hp+F.C*l2wbvRootLine x hp+100*l2wbvRootLine x hp := by ring
  refine IMeets.of_body hb0 ?_
  unfold l2wbvBandsBody
  have hS := S.spec (base+1) P hIS lim (d+1) x hp source plan gh mem live rt f₁ e₁ g w bL bR slab
    hLaid h11 hRes he1 (by omega) (by omega) hsw hWS
  refine IEnds.callToThen hS ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> lp_side [setLocal]
  · simp [Expr.val,frame]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,frame]
  rintro _ μ1 live1 ⟨bt,fb,rfl,hgbt,hbtf,hfbs,hL1,hK1,hT1,hMeta⟩
  have hK1' : ∀ z < g, μ1 z = mem z := fun z hz => hK1 z (Or.inl hz)
  have hLaid1 := frontierL2Bd_laidTransport hLaid (fun z hz => hK1' z (by omega)) hL1
  have hbt1 := hT1.1
  have v_bt : μ1 bt = (fb : ℤ) := hT1.2.1
  have l_bt : (bt : ℤ) ∈ live1 := by simpa using hT1.2.2.1 0 le_rfl (by omega)
  have hF := F.spec (base+1+(S.lib (base+1)).length) P hIF lim (d+1) x hp source plan gh μ1 live1 _ bt fb fb
    hLaid1 (by omega) hT1 hMeta le_rfl (by omega) (by omega) hsw hWF
  refine IEnds.callToThen hF ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> lp_side [setLocal]
  · simp [Expr.val,frame,setLocal,v_bt]
  · intro y hy; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,frame,setLocal,l_bt]
  rintro _ μ2 live2 ⟨-,hL2,hK2,hT2⟩
  refine IEnds.setTo (bt : ℤ) ⟨trivial,by simp [Expr.val,frame,setLocal]⟩
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]; omega) ?_
  refine ⟨bt,fb,by simp [frame,setLocal],hgbt,hbtf,by omega,hL1.trans hL2,?_,?_⟩
  · intro z hz
    show μ2 z = mem z
    rcases hz with hz|hz
    · rw [hK2 z (Or.inl (by omega)),hK1 z (Or.inl hz)]
    · rw [hK2 z (Or.inr hz),hK1 z (Or.inr hz)]
  · exact l2wbvBandTab_of_src hRes hT2

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

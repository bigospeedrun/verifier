module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Seminorm
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.SeparationQuotient.Basic
public import Submission.EndStatement
public import Submission.M19
public import Submission.M20
public import Submission.M25
public import Submission.M26
public meta import Submission.M3
public meta import Submission.M4
public import Submission.M60
public meta import Submission.M8
public import Submission.M9
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SpectralDiagonal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/PlacementDiagonal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/DiagonalMonotonicity.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/RestrictionProfiles.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/GeometricRestriction.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/IncrementFieldTransfer.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/IncrementLimit.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/IntersectingSubmodularity.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/TriangleAPDegeneration.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/TriangleAPComparison.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Rank.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/ManyRelocationDepth.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/CubeTable/ManyRelocationPricing.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Levels.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Limit.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/IndependentRelocation.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/Padding.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Shorten.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/DualNorming.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/DualHull.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Dual.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Norm.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/FiniteMetricModel.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SectorChord.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SectorBoundary.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SectorTriangleSeminorm.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SectorSeminorm.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SectorQuadratic.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Coupling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/EndpointTable/Recursion.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Fermion/WickFields.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Fermion/WickOrder.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Fermion/CARWeighted.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Fermion/WickSkew.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Fermion/WickReversal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Fermion/WickResidual.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # The binary diagonal price on occupied sites

A finite site set is enumerated by `Fin S.card` to allow arbitrary ambient
universes. Grouping repeated labels onto their occupied sites preserves its
binary diagonal class because surjective grouping is a semiring homomorphism.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SpectralPlacementPrices

open SiteTensor

variable {K X : Type*} [Field K] [PseudoMetricSpace X] (P : SpectralPlacementPrices K X)

/-- The binary diagonal price of the finite set of occupied sites, extended by zero
on the empty set. -/
def diagonal (S : Finset X) : ℝ :=
  if S.Nonempty then P.price (Raw.diagonal (Fin S.card) K (Fin 2))
    (fun i ↦ (S.equivFin.symm i).val) else 0

@[simp] theorem diagonal_empty : P.diagonal ∅ = 0 := by simp [diagonal]

/-- On an injective placement equivalent nonzero tensors have equal prices. -/
theorem price_eq_of_class_eq {I : Type} [Fintype I] [Nonempty I] (p : I ↪ X)
    {T V : Raw.{0} I K} (he : ofRaw T = ofRaw V) : P.price T p = P.price V p := by
  cases subsingleton_or_nontrivial I with
  | inl hs =>
    let i : I := Classical.choice inferInstance
    have e : (p : I → X) = fun _ ↦ p i := funext (fun j ↦ congrArg p (Subsingleton.elim j i))
    rw [e, P.collapsed, P.collapsed]
  | inr ht =>
    by_cases hT : T.coeff = 0
    · have hV := (ofRaw_eq_zero_iff V).mp (he.symm.trans ((ofRaw_eq_zero_iff T).mpr hT))
      rw [P.zero_tensor T hT, P.zero_tensor V hV]
    · have hV : V.coeff ≠ 0 := fun h ↦ hT ((ofRaw_eq_zero_iff T).mp
        (he.trans ((ofRaw_eq_zero_iff V).mpr h)))
      obtain ⟨φ, hφ⟩ := P.normalized p
      rw [hφ T hT, hφ V hV, he]

/-- The price of the binary full diagonal on any nonempty list of labels
depends only on the occupied set. This includes all collisions. -/
theorem price_binaryDiagonal_eq {I : Type} [Fintype I] [Nonempty I] (p : I → X) :
    P.price (Raw.diagonal I K (Fin 2)) p = P.diagonal (Finset.univ.image p) := by
  let S := Finset.univ.image p
  have hS : S.Nonempty := Finset.univ_nonempty.image p
  let x : Fin S.card ↪ X := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let σ (i : I) := S.equivFin ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩
  have hσ : Function.Surjective σ := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (S.equivFin.symm j).property
    refine ⟨i, S.equivFin.symm.injective ?_⟩
    exact Subtype.ext (by simpa only [σ, Equiv.symm_apply_apply] using hi)
  have hp : p = x ∘ σ := funext (fun i ↦ by simp [x, σ])
  have : Nonempty (Fin S.card) := ⟨σ (Classical.choice inferInstance)⟩
  change P.price _ p = P.diagonal S
  rw [diagonal, if_pos hS, hp, P.group]
  apply P.price_eq_of_class_eq x
  change groupClass σ (ofRaw (Raw.diagonal I K (Fin 2))) = _
  rw [ofRaw_diagonal_fin_eq_natCast, ofRaw_diagonal_fin_eq_natCast]
  exact map_natCast (groupRingHom σ hσ) 2

@[simp] theorem diagonal_singleton (x : X) : P.diagonal {x} = 0 := by
  have h := P.price_binaryDiagonal_eq (fun _ : Unit ↦ x)
  rw [P.collapsed, Finset.image_const Finset.univ_nonempty] at h
  exact h.symm

theorem diagonal_pair (x y : X) : P.diagonal {x, y} = dist x y := by
  have h := P.price_binaryDiagonal_eq ![x, y]
  rw [P.wire] at h
  simpa [Finset.univ_fin2] using h.symm

/-- The binary diagonal pays at most one unit of price per unit displacement
of each index, including collisions at either endpoint. -/
theorem diagonal_transport {I : Type} [Fintype I] (p q : I → X) :
    dist (P.diagonal (Finset.univ.image p)) (P.diagonal (Finset.univ.image q)) ≤
      ∑ i, dist (p i) (q i) := by
  cases isEmpty_or_nonempty I with
  | inl => simp
  | inr =>
    rw [← P.price_binaryDiagonal_eq, ← P.price_binaryDiagonal_eq]
    have h := P.transport (Raw.diagonal I K (Fin 2)) p q
    simpa [Raw.diagonal, Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ))] using h


end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

/-- Arithmetic operations in a tensor transform, with explicitly assigned
scratch addresses. An input label denotes one read from the source matrix. -/
inductive SelectorTraceOp (I : Type) where
  | read (dst : ℕ) (src : I)
  | copy (dst src : ℕ)
  | clear (dst : ℕ)
  | madd (dst src : ℕ) (weight : ℤ)
  | mul (dst left right : ℕ)

namespace SelectorTraceOp

variable {I : Type}

def dst : SelectorTraceOp I → ℕ
  | .read d _ | .copy d _ | .clear d | .madd d _ _ | .mul d _ _ => d

def step (input : I → ℤ) (mem : ℕ → ℤ) : SelectorTraceOp I → (ℕ → ℤ)
  | .read d s => Function.update mem d (input s)
  | .copy d s => Function.update mem d (mem s)
  | .clear d => Function.update mem d 0
  | .madd d s c => Function.update mem d (mem d + c * mem s)
  | .mul d s t => Function.update mem d (mem s * mem t)

def run (input : I → ℤ) (ops : List (SelectorTraceOp I)) (mem : ℕ → ℤ) : ℕ → ℤ :=
  ops.foldl (step input) mem

theorem step_other (op : SelectorTraceOp I) (input : I → ℤ) (mem : ℕ → ℤ) {x : ℕ}
    (hx : x ≠ op.dst) : step input mem op x = mem x := by
  cases op <;> simp_all [step, dst, Function.update_of_ne]

@[simp] theorem run_nil (input : I → ℤ) (mem : ℕ → ℤ) :
    run input [] mem = mem := rfl

@[simp] theorem run_cons (input : I → ℤ) (op : SelectorTraceOp I) (ops : List (SelectorTraceOp I))
    (mem : ℕ → ℤ) : run input (op :: ops) mem = run input ops (step input mem op) := rfl

@[simp] theorem run_append (input : I → ℤ) (left right : List (SelectorTraceOp I)) (mem : ℕ → ℤ) :
    run input (left ++ right) mem = run input right (run input left mem) :=
  List.foldl_append

theorem run_other (input : I → ℤ) (ops : List (SelectorTraceOp I)) (mem : ℕ → ℤ) (x : ℕ)
    (hx : ∀ op ∈ ops, x ≠ op.dst) : run input ops mem x = mem x := by
  induction ops generalizing mem with
  | nil => rfl
  | cons op ops ih =>
    rw [run_cons, ih _ (fun q hq => hx q (by simp [hq]))]
    exact step_other op input mem (hx op (by simp))

theorem run_blocks_preserve (input : I → ℤ) {n : ℕ} (blocks : Fin n → List (SelectorTraceOp I))
    (mem : ℕ → ℤ) (x : ℕ)
    (h : ∀ j m, run input (blocks j) m x = m x) :
    run input (List.ofFn blocks).flatten mem x = mem x := by
  induction n generalizing mem with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, run_append, ih _ _ (fun j => h j.succ)]
    exact h 0 mem

theorem run_blocks_at (input : I → ℤ) {n : ℕ} (blocks : Fin n → List (SelectorTraceOp I))
    (selected : Fin n) (mem : ℕ → ℤ) (x : ℕ) (value : ℤ)
    (Good : (ℕ → ℤ) → Prop) (hinit : Good mem)
    (hkeep : ∀ j m, Good m → Good (run input (blocks j) m))
    (hvalue : ∀ m, Good m → run input (blocks selected) m x = value)
    (hother : ∀ j, j ≠ selected → ∀ m, run input (blocks j) m x = m x) :
    run input (List.ofFn blocks).flatten mem x = value := by
  induction n generalizing mem with
  | zero => exact selected.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, run_append]
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_zero_or_eq_succ selected
    · rw [run_blocks_preserve _ _ _ _ (fun j => hother j.succ (Fin.succ_ne_zero _))]
      exact hvalue _ hinit
    · exact ih (fun j => blocks j.succ) k _ (hkeep 0 _ hinit) (fun j => hkeep j.succ) hvalue
        (fun j h => hother j.succ (fun e => h (Fin.succ_injective _ e)))



end SelectorTraceOp

/-- One destination and its input addresses specify the instructions of a
single dot product. -/
def selectorTraceDot {I : Type} (dest : ℕ) {n : ℕ} (source : Fin n → ℕ)
    (weight : Fin n → ℤ) : List (SelectorTraceOp I) :=
  .clear dest :: List.ofFn fun j => .madd dest (source j) (weight j)

theorem selectorTraceDot_dst {I : Type} (dest : ℕ) {n : ℕ} (source : Fin n → ℕ)
    (weight : Fin n → ℤ) (op : SelectorTraceOp I)
    (hop : op ∈ selectorTraceDot dest source weight) : op.dst = dest := by
  simp only [selectorTraceDot, List.mem_cons, List.mem_ofFn] at hop
  rcases hop with rfl | ⟨j, rfl⟩ <;> rfl

private theorem selectorTraceAccum_run {I : Type} (input : I → ℤ)
    (m : ℕ → ℤ) (dest : ℕ) {n : ℕ} (source : Fin n → ℕ) (weight : Fin n → ℤ)
    (hsrc : ∀ j, source j ≠ dest) :
    SelectorTraceOp.run input (List.ofFn fun j => .madd dest (source j) (weight j)) m dest =
      m dest + ∑ j, weight j * m (source j) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, SelectorTraceOp.run_cons, ih _ _ _ (fun j => hsrc j.succ)]
    simp [SelectorTraceOp.step, Fin.sum_univ_succ, Function.update_of_ne, hsrc, add_assoc]

theorem selectorTraceDot_run {I : Type} (input : I → ℤ)
    (m : ℕ → ℤ) (dest : ℕ) {n : ℕ} (source : Fin n → ℕ) (weight : Fin n → ℤ)
    (hsrc : ∀ j, source j ≠ dest) :
    SelectorTraceOp.run input (selectorTraceDot dest source weight) m dest =
      ∑ j, weight j * m (source j) := by
  rw [selectorTraceDot, SelectorTraceOp.run_cons, selectorTraceAccum_run _ _ _ _ _ hsrc]
  simp [SelectorTraceOp.step, Function.update_of_ne, hsrc]

theorem selectorTraceDot_run_other {I : Type} (input : I → ℤ)
    (m : ℕ → ℤ) (dest x : ℕ) {n : ℕ} (source : Fin n → ℕ) (weight : Fin n → ℤ)
    (hx : x ≠ dest) :
    SelectorTraceOp.run input (selectorTraceDot dest source weight) m x = m x :=
  SelectorTraceOp.run_other _ _ _ _ fun _ hop => (selectorTraceDot_dst _ _ _ _ hop) ▸ hx

/-- Scratch is sliced into disjoint child transforms, followed by one
contiguous output range for the current transform. -/
def selectorTraceSpace (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => b * selectorTraceSpace a b n + a^(n+1)

def selectorTraceOffset (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b * selectorTraceSpace a b n

def selectorTraceAddress (a b n base : ℕ) (index : Fin (a^n)) : ℕ :=
  base + selectorTraceOffset a b n + index.val

theorem selectorTraceAddress_mem (a b n base : ℕ) (i : Fin (a^n)) :
    base ≤ selectorTraceAddress a b n base i ∧
      selectorTraceAddress a b n base i < base+selectorTraceSpace a b n := by
  have h := i.isLt
  cases n <;> simp only [selectorTraceAddress, selectorTraceSpace, selectorTraceOffset, pow_zero] at *
  all_goals omega

def selectorTraceChildBase (a b n base : ℕ) (digit : Fin b) : ℕ :=
  base+digit.val*selectorTraceSpace a b n

theorem selectorTraceChildBase_end (a b n base : ℕ) (digit : Fin b) :
    selectorTraceChildBase a b n base digit + selectorTraceSpace a b n ≤
      base+b*selectorTraceSpace a b n := by
  unfold selectorTraceChildBase
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt digit.isLt)) _

theorem selectorTraceChildBase_disjoint (a b n base : ℕ) (d e : Fin b) (hde : d ≠ e)
    (x : ℕ) (hx₁ : selectorTraceChildBase a b n base d ≤ x)
    (hx₂ : x < selectorTraceChildBase a b n base d + selectorTraceSpace a b n) :
    x < selectorTraceChildBase a b n base e ∨
      selectorTraceChildBase a b n base e + selectorTraceSpace a b n ≤ x := by
  have hne : d.val ≠ e.val := fun h => hde (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · left
    apply hx₂.trans_le
    unfold selectorTraceChildBase
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  · right
    apply le_trans _ hx₁
    unfold selectorTraceChildBase
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

def selectorTraceNodeDot {I : Type} {a b : ℕ} (weight : Fin a → Fin b → ℤ) (n base : ℕ)
    (index : Fin (a^(n+1))) : List (SelectorTraceOp I) :=
  let out := finFunctionFinEquiv.symm index
  selectorTraceDot (selectorTraceAddress a b (n+1) base index)
    (fun digit => selectorTraceAddress a b n (selectorTraceChildBase a b n base digit)
      (finFunctionFinEquiv (Fin.tail out)))
    (weight (out 0))

/-- Unroll the staged evaluation into reads, accumulator resets, and
multiply-adds. Each child stage is evaluated once and its outputs are reused. -/
def selectorTraceCode {I : Type} {a b : ℕ} (weight : Fin a → Fin b → ℤ) :
    (n base : ℕ) → ((Fin n → Fin b) → I) → List (SelectorTraceOp I)
  | 0, base, index => [.read base (index Fin.elim0)]
  | n+1, base, index =>
    (List.ofFn fun digit => selectorTraceCode weight n (selectorTraceChildBase a b n base digit)
      (fun tail => index (Fin.cons digit tail))).flatten ++
      (List.ofFn (selectorTraceNodeDot weight n base)).flatten

theorem selectorTraceCode_dst_mem {I : Type} {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base : ℕ) (index : (Fin n → Fin b) → I) (op : SelectorTraceOp I)
    (hop : op ∈ selectorTraceCode weight n base index) :
    base ≤ op.dst ∧ op.dst < base + selectorTraceSpace a b n := by
  induction n generalizing base with
  | zero =>
    have he : op = .read base (index Fin.elim0) := by simpa [selectorTraceCode] using hop
    subst op
    simp [SelectorTraceOp.dst, selectorTraceSpace]
  | succ n ih =>
    simp only [selectorTraceCode, List.mem_append, List.mem_flatten, List.mem_ofFn,
      exists_exists_eq_and] at hop
    rcases hop with ⟨digit, hdigit⟩ | ⟨out, hout⟩
    · have hh := ih _ _ hdigit
      refine ⟨(Nat.le_add_right _ _).trans hh.1, hh.2.trans_le ?_⟩
      exact (selectorTraceChildBase_end _ _ _ _ _).trans (by simp [selectorTraceSpace])
    · have hd := selectorTraceDot_dst _ _ _ _ hout
      rw [hd]
      exact selectorTraceAddress_mem a b _ base out


theorem selectorTraceCode_run_outside {I : Type} {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base : ℕ) (index : (Fin n → Fin b) → I) (input : I → ℤ) (mem : ℕ → ℤ) (x : ℕ)
    (hx : x < base ∨ base+selectorTraceSpace a b n ≤ x) :
    SelectorTraceOp.run input (selectorTraceCode weight n base index) mem x = mem x := by
  apply SelectorTraceOp.run_other
  intro op hop he
  obtain ⟨hl,hr⟩ := selectorTraceCode_dst_mem weight n base index op hop
  omega

/-- Running the explicit trace returns the staged transform at its output
addresses, regardless of the initial contents of scratch memory. -/
theorem selectorTraceCode_run {I : Type} {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base : ℕ) (index : (Fin n → Fin b) → I) (input : I → ℤ) (mem : ℕ → ℤ)
    (out : Fin n → Fin a) :
    SelectorTraceOp.run input (selectorTraceCode weight n base index) mem
      (selectorTraceAddress a b n base (finFunctionFinEquiv out)) =
      alignedTensorLinearPower weight n (input ∘ index) out := by
  induction n generalizing base mem with
  | zero =>
    simp [selectorTraceCode, selectorTraceAddress, selectorTraceOffset,
      alignedTensorLinearPower, SelectorTraceOp.step]
  | succ n ih =>
    let blocks (d : Fin b) := selectorTraceCode weight n (selectorTraceChildBase a b n base d)
      (fun tail => index (Fin.cons d tail))
    let addr (i : Fin (a^(n+1))) := selectorTraceAddress a b (n+1) base i
    let source (d : Fin b) := selectorTraceAddress a b n (selectorTraceChildBase a b n base d)
      (finFunctionFinEquiv (Fin.tail out))
    let answer (d : Fin b) := alignedTensorLinearPower weight n
      (fun tail => input (index (Fin.cons d tail))) (Fin.tail out)
    let Good (m : ℕ → ℤ) := ∀ d, m (source d) = answer d
    let state := SelectorTraceOp.run input (List.ofFn blocks).flatten mem
    have hbefore : Good state := by
      intro digit
      apply SelectorTraceOp.run_blocks_at input blocks digit _ _ _ (fun _ => True) trivial
      · intro _ _ _
        trivial
      · intro m _
        exact ih _ _ m (Fin.tail out)
      · intro d hd m
        apply selectorTraceCode_run_outside
        have h := selectorTraceAddress_mem a b n (selectorTraceChildBase a b n base digit)
          (finFunctionFinEquiv (Fin.tail out))
        exact selectorTraceChildBase_disjoint _ _ _ _ _ _ (Ne.symm hd) _ h.1 h.2
    have hordered (d : Fin b) (i : Fin (a^(n+1))) : source d < addr i := by
      apply (selectorTraceAddress_mem a b n (selectorTraceChildBase a b n base d)
        (finFunctionFinEquiv (Fin.tail out))).2.trans_le
      exact (selectorTraceChildBase_end _ _ _ _ _).trans (Nat.le_add_right _ _)
    rw [selectorTraceCode, SelectorTraceOp.run_append]
    change SelectorTraceOp.run input (List.ofFn (selectorTraceNodeDot weight n base)).flatten
      state (addr (finFunctionFinEquiv out)) = _
    apply SelectorTraceOp.run_blocks_at input _ (finFunctionFinEquiv out) _ _ _ Good
    · exact hbefore
    · intro i m hm d
      exact (selectorTraceDot_run_other input m (addr i) (source d) _ _
        (ne_of_lt (hordered d i))).trans (hm d)
    · intro m hm
      have hd := selectorTraceDot_run input m (addr (finFunctionFinEquiv out)) source
        (weight (out 0)) (fun d => ne_of_lt (hordered d _))
      change ∀ d, m (source d) = answer d at hm
      simp only [hm] at hd
      simpa only [selectorTraceNodeDot, Equiv.symm_apply_apply, alignedTensorLinearPower,
        Function.comp_apply] using hd
    · intro i hi m
      apply selectorTraceDot_run_other
      intro he
      apply hi
      symm
      apply Fin.ext
      dsimp [addr, selectorTraceAddress] at he
      omega





/-- Layout of the two input transforms, scalar products, and output transform. -/
structure SelectorTraceLayout where
  left : ℕ
  right : ℕ
  products : ℕ
  output : ℕ






def selectorTraceReadMatrices {i k j n : ℕ}
    (A : Matrix (Fin n → Fin i) (Fin n → Fin k) ℤ)
    (B : Matrix (Fin n → Fin k) (Fin n → Fin j) ℤ) :
    ((Fin n → Fin (i*k)) ⊕ (Fin n → Fin (k*j))) → ℤ :=
  Sum.elim
    (fun p => A (fun s => (finProdFinEquiv.symm (p s)).1) (fun s => (finProdFinEquiv.symm (p s)).2))
    (fun q => B (fun s => (finProdFinEquiv.symm (q s)).1) (fun s => (finProdFinEquiv.symm (q s)).2))





/-- Read-only addresses and the one multiply-add temporary used during
translation to the word RAM. -/
structure SelectorTraceRAMLayout (I : Type) where
  input : I → ℕ
  coefficient : ℤ → ℕ
  zero : ℕ
  scratch : ℕ

namespace SelectorTraceRAMLayout

variable {I : Type}













end SelectorTraceRAMLayout

end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

namespace SelectorTraceOp

/-- Addresses read from the writable part of memory. Input and coefficient
addresses are supplied separately by the RAM layout. -/
def sources {I : Type} : SelectorTraceOp I → List ℕ
  | .read .. | .clear .. => []
  | .copy _ s | .madd _ s _ => [s]
  | .mul _ s t => [s,t]

end SelectorTraceOp

namespace SelectorTraceRAMLayout

variable {I : Type}

def ReadOnly (layout : SelectorTraceRAMLayout I) (x : ℕ) : Prop :=
  x = layout.zero ∨ x ∈ Set.range layout.input ∨ x ∈ Set.range layout.coefficient

/-- The temporary cannot alias a live value, and no trace instruction can
overwrite a supplied input or a supplied constant. -/
structure Safe (layout : SelectorTraceRAMLayout I) (ops : List (SelectorTraceOp I)) : Prop where
  readOnly_scratch : ∀ a, layout.ReadOnly a → a ≠ layout.scratch
  dst_readOnly : ∀ op ∈ ops, ¬layout.ReadOnly op.dst
  dst_scratch : ∀ op ∈ ops, op.dst ≠ layout.scratch
  src_scratch : ∀ op ∈ ops, ∀ s ∈ op.sources, s ≠ layout.scratch


/-- Only those inputs and coefficients that occur in this particular trace
must already be available in the read-only region. -/
structure Supplied {w : ℕ} (layout : SelectorTraceRAMLayout I)
    (ops : List (SelectorTraceOp I)) (input : I → ℤ) (m : ℤ → BitVec w) : Prop where
  zero : m layout.zero = 0
  read : ∀ d s, .read d s ∈ ops → m (layout.input s) = BitVec.ofInt w (input s)
  coefficient : ∀ d s c, .madd d s c ∈ ops → m (layout.coefficient c) = BitVec.ofInt w c







end SelectorTraceRAMLayout




end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

/-- Operations in the serialized selector trace. One record supplies a
destination, two sources, and one flag for each operation. -/
inductive SelectorRecordOp
  | add | sub | mul
  deriving DecidableEq

structure SelectorRecord where
  op : SelectorRecordOp
  dst : ℤ
  left : ℤ
  right : ℤ

namespace SelectorRecord

def flag (r : SelectorRecord) (op : SelectorRecordOp) : ℤ :=
  if r.op = op then 1 else 0

def encode (r : SelectorRecord) : List ℤ :=
  [r.dst, r.left, r.right, r.flag .add, r.flag .sub, r.flag .mul]


def apply {w : ℕ} (mem : ℤ → BitVec w) (r : SelectorRecord) : ℤ → BitVec w :=
  Function.update mem r.dst
    (match r.op with
     | .add => mem r.left + mem r.right
     | .sub => mem r.left - mem r.right
     | .mul => mem r.left * mem r.right)

def Fits (r : SelectorRecord) (w : ℕ) : Prop :=
  12 ≤ r.dst ∧ r.dst < (2 : ℤ)^(w-1) ∧
  12 ≤ r.left ∧ r.left < (2 : ℤ)^(w-1) ∧
  12 ≤ r.right ∧ r.right < (2 : ℤ)^(w-1)

/-- The record occupies six initialized consecutive words. -/
def Loaded {w : ℕ} (r : SelectorRecord) (m : ℤ → BitVec w) (p : ℤ) : Prop :=
  m p = BitVec.ofInt w r.dst ∧
  m (p+1) = BitVec.ofInt w r.left ∧
  m (p+2) = BitVec.ofInt w r.right ∧
  m (p+3) = BitVec.ofInt w (r.flag .add) ∧
  m (p+4) = BitVec.ofInt w (r.flag .sub) ∧
  m (p+5) = BitVec.ofInt w (r.flag .mul)

end SelectorRecord

def selectorStraightStep {w : ℕ} (m : ℤ → BitVec w) :
    EndStatement.Instr → ℤ → BitVec w
  | .add d l r => Function.update m d (m l+m r)
  | .sub d l r => Function.update m d (m l-m r)
  | .mul d l r => Function.update m d (m l*m r)
  | .load d s => Function.update m d (m (m s).toInt)
  | .store d s => Function.update m (m d).toInt (m s)
  | _ => m

private def selectorStraight : EndStatement.Instr → Prop
  | .add .. | .sub .. | .mul .. | .load .. | .store .. => True
  | _ => False

private theorem selectorProgram_lookup (before code after : List EndStatement.Instr)
    (i : ℕ) (hi : i < code.length) :
    (before ++ code ++ after).getD (before.length+i) .reject = code.getD i .reject := by
  simp only [List.getD, List.append_assoc,
    List.getElem?_append_right (by omega : before.length ≤ before.length+i),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi]

private theorem selectorStraight_continue {w : ℕ} (before code after : List EndStatement.Instr)
    (t : ℕ) (m : ℤ → BitVec w) (h : ∀ op ∈ code, selectorStraight op) :
    EndStatement.exec (before ++ code ++ after) (t+code.length) before.length m =
      EndStatement.exec (before ++ code ++ after) t (before.length+code.length)
        (code.foldl selectorStraightStep m) := by
  induction code generalizing before m with
  | nil => simp
  | cons op code ih =>
    let P := before ++ (op :: code) ++ after
    have hop : P.getD before.length .reject = op := by
      simp [P, List.getD, List.append_assoc]
    change EndStatement.exec P (t+(op::code).length) before.length m =
      EndStatement.exec P t (before.length+(op::code).length) ((op::code).foldl selectorStraightStep m)
    have hfirst : EndStatement.exec P (t+(op::code).length) before.length m =
        EndStatement.exec P (t+code.length) (before.length+1) (selectorStraightStep m op) := by
      have ho := h op List.mem_cons_self
      cases op <;> simp only [selectorStraight] at ho
      all_goals
        simp only [List.length_cons, ← Nat.add_assoc, EndStatement.exec, hop, selectorStraightStep]
        congr 1
        funext x
        rw [Function.update_apply]
    rw [hfirst]
    have hnext := ih (before ++ [op]) (selectorStraightStep m op) (fun q hq => h q (by simp [hq]))
    simpa [P, List.append_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hnext

def selectorReadField (r : ℤ) : List EndStatement.Instr := [.load r 0, .add 0 0 1]

def selectorRecordFields : List EndStatement.Instr :=
  selectorReadField 4 ++ selectorReadField 5 ++ selectorReadField 6 ++
    selectorReadField 7 ++ selectorReadField 8 ++ selectorReadField 9

def selectorRecordALU : List EndStatement.Instr :=
  [.load 5 5, .load 6 6,
   .add 10 5 6, .mul 10 10 7,
   .sub 11 5 6, .mul 11 11 8, .add 10 10 11,
   .mul 11 5 6, .mul 11 11 9, .add 10 10 11, .store 4 10]

/-- Fixed branchless body for one record. Registers 0 and 1 hold the
record cursor and the unit constant. Registers 4 through 11 are temporary. -/
def selectorInterpreterBody : List EndStatement.Instr :=
  selectorRecordFields ++ selectorRecordALU

theorem selectorInterpreterBody_length : selectorInterpreterBody.length = 23 := by decide

private theorem selectorReadField_fold {w : ℕ} (m : ℤ → BitVec w) (p d : ℤ)
    (hd₀ : d ≠ 0) (hd₁ : d ≠ 1) (hw : 0 < w)
    (hp : 0 ≤ p) (hp' : p < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) :
    (selectorReadField d).foldl selectorStraightStep m =
      Function.update (Function.update m d (m p)) 0 (BitVec.ofInt w (p+1)) := by
  have hdecode : (m 0).toInt = p := by
    have hbound : 0 ≤ (2 : ℤ)^(w-1) := by positivity
    rw [hptr, BitVec.toInt_ofInt_eq_self hw (by omega) hp']
  simp only [selectorReadField, List.foldl_cons, List.foldl_nil, selectorStraightStep, hdecode]
  rw [Function.update_of_ne (Ne.symm hd₀), Function.update_of_ne (Ne.symm hd₁), hptr, hone]
  rw [BitVec.ofInt_add]
  rfl

private def selectorRecordReadState {w : ℕ} (r : SelectorRecord) (p : ℤ)
    (m : ℤ → BitVec w) : ℤ → BitVec w :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update m 4 (BitVec.ofInt w r.dst)) 5 (BitVec.ofInt w r.left))
    6 (BitVec.ofInt w r.right)) 7 (BitVec.ofInt w (r.flag .add)))
    8 (BitVec.ofInt w (r.flag .sub))) 9 (BitVec.ofInt w (r.flag .mul))) 0 (BitVec.ofInt w (p+6))

private theorem selectorRecordFields_fold {w : ℕ} (r : SelectorRecord) (p : ℤ)
    (m : ℤ → BitVec w) (hw : 0 < w) (hp : 12 ≤ p) (hp' : p+6 < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hload : r.Loaded m p) :
    selectorRecordFields.foldl selectorStraightStep m = selectorRecordReadState r p m := by
  rcases hload with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  simp only [selectorRecordFields, List.foldl_append]
  have hstep (q : ℤ) (j : ℤ → BitVec w) (d : ℤ) (hq : p ≤ q) (hq' : q ≤ p+5)
      (hd₀ : d ≠ 0) (hd₁ : d ≠ 1) (hj : j 0 = BitVec.ofInt w q) (hj₁ : j 1 = 1) :=
    selectorReadField_fold j q d hd₀ hd₁ hw (by omega) (by omega) hj hj₁
  rw [hstep p m 4 (by omega) (by omega) (by decide) (by decide) hptr hone, h₀]
  rw [hstep (p+1) _ 5 (by omega) (by omega) (by decide) (by decide) (by simp)
    (by simpa using hone)]
  rw [hstep (p+2) _ 6 (by omega) (by omega) (by decide) (by decide)
    (by simp; congr 1; omega) (by simpa using hone)]
  rw [hstep (p+3) _ 7 (by omega) (by omega) (by decide) (by decide)
    (by simp; congr 1; omega) (by simpa using hone)]
  rw [hstep (p+4) _ 8 (by omega) (by omega) (by decide) (by decide)
    (by simp; congr 1; omega) (by simpa using hone)]
  rw [hstep (p+5) _ 9 (by omega) (by omega) (by decide) (by decide)
    (by simp; congr 1; omega) (by simpa using hone)]
  funext x
  by_cases hx : x = 0
  · subst x
    simp [selectorRecordReadState]
    congr 1; omega
  · simp (disch := omega) only [selectorRecordReadState, Function.update_of_ne, h₁,h₂,h₃,h₄,h₅]
    simp only [Function.update_apply, hx, ite_false]

private theorem selectorALU_agrees {w : ℕ} (r : SelectorRecord) (m : ℤ → BitVec w)
    (hw : 0 < w) (hf : r.Fits w)
    (hd : m 4 = BitVec.ofInt w r.dst)
    (hl : m 5 = BitVec.ofInt w r.left)
    (hr : m 6 = BitVec.ofInt w r.right)
    (hAdd : m 7 = BitVec.ofInt w (r.flag .add))
    (hSub : m 8 = BitVec.ofInt w (r.flag .sub))
    (hMul : m 9 = BitVec.ofInt w (r.flag .mul))
    (x : ℤ) (hx : x < 4 ∨ 12 ≤ x) :
    selectorRecordALU.foldl selectorStraightStep m x = r.apply m x := by
  rcases hf with ⟨hd₀,hd₁,hl₀,hl₁,hr₀,hr₁⟩
  have hdecode (a : ℤ) (ha : 12 ≤ a) (ha' : a < (2 : ℤ)^(w-1)) :
      (BitVec.ofInt w a).toInt = a := by
    have hh : 0 ≤ (2 : ℤ)^(w-1) := by positivity
    exact BitVec.toInt_ofInt_eq_self hw (by omega) ha'
  have hD : (m 4).toInt = r.dst := hd ▸ hdecode _ hd₀ hd₁
  have hL : (m 5).toInt = r.left := hl ▸ hdecode _ hl₀ hl₁
  have hR : (m 6).toInt = r.right := hr ▸ hdecode _ hr₀ hr₁
  by_cases hd' : x = r.dst
  · subst x
    cases hop : r.op <;>
      simp (disch := omega) [selectorRecordALU, selectorStraightStep, Function.update_of_ne,
        hD, hL, hR, hAdd, hSub, hMul, SelectorRecord.apply, SelectorRecord.flag, hop]
  · simp (disch := omega) only [selectorRecordALU, selectorStraightStep, List.foldl_cons,
      List.foldl_nil, Function.update_of_ne, Function.update_self, hD, SelectorRecord.apply]

def selectorInterpreterStep {w : ℕ} (m : ℤ → BitVec w) : ℤ → BitVec w :=
  selectorInterpreterBody.foldl selectorStraightStep m

theorem selectorInterpreterStep_spec {w : ℕ} (r : SelectorRecord) (p : ℤ)
    (m : ℤ → BitVec w) (hw : 0 < w) (hf : r.Fits w)
    (hp : 12 ≤ p) (hp' : p+6 < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hload : r.Loaded m p) :
    let result := selectorInterpreterStep m
    result 0 = BitVec.ofInt w (p+6) ∧ result 1 = 1 ∧
    result 2 = m 2 ∧ result 3 = m 3 ∧
    ∀ x : ℤ, (x < 0 ∨ 12 ≤ x) → result x = r.apply m x := by
  let fields := selectorRecordReadState r p m
  have h₄ : fields 4 = BitVec.ofInt w r.dst := by simp [fields,selectorRecordReadState]
  have h₅ : fields 5 = BitVec.ofInt w r.left := by simp [fields,selectorRecordReadState]
  have h₆ : fields 6 = BitVec.ofInt w r.right := by simp [fields,selectorRecordReadState]
  have h₇ : fields 7 = BitVec.ofInt w (r.flag .add) := by simp [fields,selectorRecordReadState]
  have h₈ : fields 8 = BitVec.ofInt w (r.flag .sub) := by simp [fields,selectorRecordReadState]
  have h₉ : fields 9 = BitVec.ofInt w (r.flag .mul) := by simp [fields,selectorRecordReadState]
  have hdata (x : ℤ) (hx : x < 0 ∨ 12 ≤ x) : fields x = m x := by
    simp (disch := omega) only [fields,selectorRecordReadState,Function.update_of_ne]
  have hr₀ : 12 ≤ r.dst := hf.1
  dsimp only
  simp only [selectorInterpreterStep, selectorInterpreterBody, List.foldl_append]
  rw [selectorRecordFields_fold r p m hw hp hp' hptr hone hload]
  change _ ∧ _ ∧ _ ∧ _ ∧
    ∀ x : ℤ, (x < 0 ∨ 12 ≤ x) → selectorRecordALU.foldl selectorStraightStep fields x = r.apply m x
  have hh (x : ℤ) (hx : x < 4 ∨ 12 ≤ x) :=
    selectorALU_agrees r fields hw hf h₄ h₅ h₆ h₇ h₈ h₉ x hx
  refine ⟨(hh 0 (Or.inl (by decide))).trans ?_,
    (hh 1 (Or.inl (by decide))).trans ?_,
    (hh 2 (Or.inl (by decide))).trans ?_,
    (hh 3 (Or.inl (by decide))).trans ?_, ?_⟩
  · simp (disch := omega) only [SelectorRecord.apply, Function.update_of_ne,
      fields, selectorRecordReadState, Function.update_self]
  · simpa (disch := omega) only [SelectorRecord.apply, Function.update_of_ne,
      fields, selectorRecordReadState] using hone
  · simp (disch := omega) only [SelectorRecord.apply, Function.update_of_ne,
      fields, selectorRecordReadState]
  · simp (disch := omega) only [SelectorRecord.apply, Function.update_of_ne,
      fields, selectorRecordReadState]
  · intro x hx
    rw [hh x (hx.imp (by omega) id)]
    simp only [SelectorRecord.apply, Function.update_apply, hdata x hx,
      hdata r.left (Or.inr hf.2.2.1), hdata r.right (Or.inr hf.2.2.2.2.1)]

theorem selectorInterpreterBody_continue {w : ℕ} (before after : List EndStatement.Instr)
    (t : ℕ) (m : ℤ → BitVec w) :
    let P := before ++ selectorInterpreterBody ++ after
    EndStatement.exec P (t+23) before.length m =
      EndStatement.exec P t (before.length+23) (selectorInterpreterStep m) := by
  simpa only [selectorInterpreterStep, selectorInterpreterBody_length] using
    selectorStraight_continue before selectorInterpreterBody after t m (by
      intro op hop
      simp [selectorInterpreterBody, selectorRecordFields, selectorReadField,
        selectorRecordALU] at hop
      aesop (add simp selectorStraight))

/-- One fixed program interprets a runtime number of serialized records.
Register 2 starts at minus the count, and register 3 provides a negative
word for unconditional jumps. -/
def selectorInterpreter (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 2 (entry+2), .bltz 3 (entry+27)] ++ selectorInterpreterBody ++
    [.add 2 2 1, .bltz 3 entry]

theorem selectorInterpreter_length (entry : ℕ) : (selectorInterpreter entry).length = 27 := by
  simp [selectorInterpreter, selectorInterpreterBody_length]

def selectorInterpreterTick {w : ℕ} (m : ℤ → BitVec w) : ℤ → BitVec w :=
  let s := selectorInterpreterStep m
  Function.update s 2 (s 2+s 1)

set_option maxHeartbeats 600000 in
private theorem selectorInterpreter_step_continue {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hc : (m 2).toInt < 0) (hj : ((selectorInterpreterStep m) 3).toInt < 0) :
    let P := before ++ selectorInterpreter before.length ++ after
    EndStatement.exec P (t+26) before.length m =
      EndStatement.exec P t before.length (selectorInterpreterTick m) := by
  let entry := before.length
  let P := before ++ selectorInterpreter entry ++ after
  let pre := before ++ [EndStatement.Instr.bltz 2 (entry+2), .bltz 3 (entry+27)]
  let post := [EndStatement.Instr.add 2 2 1, .bltz 3 entry] ++ after
  have heq : pre ++ selectorInterpreterBody ++ post = P := by
    simp [pre,post,P,selectorInterpreter,List.append_assoc]
  have hpre : pre.length = entry+2 := by simp [pre,entry]
  have h₀ : P.getD entry .reject = .bltz 2 (entry+2) := by
    change (before ++ selectorInterpreter entry ++ after).getD (before.length+0) .reject = _
    rw [selectorProgram_lookup _ _ _ _ (by simp [selectorInterpreter_length])]
    simp [selectorInterpreter, List.getD]
  have h₂₅ : P.getD (entry+25) .reject = .add 2 2 1 := by
    rw [show entry+25 = before.length+25 from rfl]
    unfold P
    rw [selectorProgram_lookup _ _ _ _ (by simp [selectorInterpreter_length])]
    simp [selectorInterpreter, List.getD, selectorInterpreterBody_length]
  have h₂₆ : P.getD (entry+26) .reject = .bltz 3 entry := by
    rw [show entry+26 = before.length+26 from rfl]
    unfold P
    rw [selectorProgram_lookup _ _ _ _ (by simp [selectorInterpreter_length])]
    simp [selectorInterpreter, List.getD, selectorInterpreterBody_length]
  change EndStatement.exec P (t+26) entry m =
    EndStatement.exec P t entry (selectorInterpreterTick m)
  clear_value P
  calc
    _ = EndStatement.exec P (t+25) (entry+2) m := by
      rw [show t+26 = (t+25)+1 by omega, EndStatement.exec, h₀]
      change EndStatement.exec P (t+25) (if (m 2).toInt < 0 then entry+2 else entry+1) m = _
      rw [if_pos hc]
    _ = EndStatement.exec P (t+2) (entry+25) (selectorInterpreterStep m) := by
      have hh := selectorInterpreterBody_continue pre post (t+2) m
      simpa only [heq,hpre,Nat.add_assoc] using hh
    _ = _ := by
      let s := selectorInterpreterStep m
      have hjs : (s 3).toInt < 0 := hj
      have hmem : (fun x : ℤ => if x = 2 then s 2+s 1 else s x) = selectorInterpreterTick m := by
        funext x
        simp only [selectorInterpreterTick, s, Function.update_apply]
      rw [show t+2 = (t+1)+1 by omega, EndStatement.exec, h₂₅]
      change EndStatement.exec P (t+1) (entry+26) (fun x => if x = 2 then s 2+s 1 else s x) = _
      rw [EndStatement.exec, h₂₆]
      simp only [Int.reduceEq, ite_false]
      rw [if_pos hjs, hmem]

private theorem selectorInterpreter_stop_continue {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hc : 0 ≤ (m 2).toInt) (hj : (m 3).toInt < 0) :
    let P := before ++ selectorInterpreter before.length ++ after
    EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P t (before.length+27) m := by
  let entry := before.length
  let P := before ++ selectorInterpreter entry ++ after
  have h₀ : P.getD entry .reject = .bltz 2 (entry+2) := by
    change (before ++ selectorInterpreter entry ++ after).getD (before.length+0) .reject = _
    rw [selectorProgram_lookup _ _ _ _ (by simp [selectorInterpreter_length])]
    simp [selectorInterpreter,List.getD]
  have h₁ : P.getD (entry+1) .reject = .bltz 3 (entry+27) := by
    rw [show entry+1 = before.length+1 from rfl]
    unfold P
    rw [selectorProgram_lookup _ _ _ _ (by simp [selectorInterpreter_length])]
    simp [selectorInterpreter,List.getD]
  change EndStatement.exec P (t+2) entry m = EndStatement.exec P t (entry+27) m
  clear_value P
  rw [show t+2 = (t+1)+1 by omega, EndStatement.exec, h₀]
  change EndStatement.exec P (t+1) (if (m 2).toInt < 0 then entry+2 else entry+1) m = _
  rw [if_neg (not_lt.mpr hc), EndStatement.exec, h₁]
  change EndStatement.exec P t (if (m 3).toInt < 0 then entry+27 else (entry+1)+1) m = _
  rw [if_pos hj]

def selectorRecordsLoaded {w : ℕ} (m : ℤ → BitVec w) (start : ℤ)
    (records : List SelectorRecord) : Prop :=
  ∀ i : Fin records.length, (records.get i).Loaded m (start+6*(i.val : ℤ))

private theorem selectorRecordsFold_congr {w : ℕ} (records : List SelectorRecord)
    (m m' : ℤ → BitVec w) (hm : ∀ x : ℤ, (x < 0 ∨ 12 ≤ x) → m x = m' x)
    (hfit : ∀ r ∈ records, r.Fits w) (x : ℤ) (hx : x < 0 ∨ 12 ≤ x) :
    records.foldl SelectorRecord.apply m x = records.foldl SelectorRecord.apply m' x := by
  induction records generalizing m m' with
  | nil => exact hm x hx
  | cons r rs ih =>
    apply ih _ _ _ (fun s hs => hfit s (by simp [hs]))
    intro z hz
    have hf := hfit r List.mem_cons_self
    simp only [SelectorRecord.apply, Function.update_apply, hm z hz,
      hm r.left (Or.inr hf.2.2.1), hm r.right (Or.inr hf.2.2.2.2.1)]

/-- The fixed interpreter executes a supplied record stream and resumes
the enclosing program after exactly 26 steps per record plus two dispatch
steps. The record stream is immutable and the result agrees with the fold
of its arithmetic operations on all data addresses. -/
theorem selectorInterpreter_continue {w : ℕ} (before after : List EndStatement.Instr)
    (records : List SelectorRecord) (m : ℤ → BitVec w) (p : ℤ) (t : ℕ) (hw : 0 < w)
    (hp : 12 ≤ p) (hend : p+6*(records.length : ℤ) < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1)
    (hcount : m 2 = BitVec.ofInt w (-(records.length : ℤ))) (hjump : (m 3).toInt < 0)
    (hfit : ∀ r ∈ records, r.Fits w) (hloaded : selectorRecordsLoaded m p records)
    (hdisjoint : ∀ r ∈ records, ¬(p ≤ r.dst ∧ r.dst < p+6*(records.length : ℤ))) :
    let P := before ++ selectorInterpreter before.length ++ after
    let result := (selectorInterpreterTick^[records.length]) m
    (EndStatement.exec P (t+(26*records.length+2)) before.length m =
      EndStatement.exec P t (before.length+27) result) ∧
    result 0 = BitVec.ofInt w (p+6*(records.length : ℤ)) ∧ result 2 = 0 ∧
    ∀ x : ℤ, (x < 0 ∨ 12 ≤ x) → result x = records.foldl SelectorRecord.apply m x := by
  induction records generalizing p m with
  | nil =>
    have hc : m 2 = 0 := by simpa using hcount
    have hcs : 0 ≤ (m 2).toInt := by simp [hc]
    simpa only [List.length_nil, Nat.cast_zero, mul_zero, add_zero, zero_add,
      Function.iterate_zero_apply, List.foldl_nil] using
      (show _ ∧ m 0 = BitVec.ofInt w p ∧ m 2 = 0 ∧ ∀ x : ℤ, (x < 0 ∨ 12 ≤ x) → m x = m x from
        ⟨selectorInterpreter_stop_continue before after m t hcs hjump,hptr,hc,fun _ _ => rfl⟩)
  | cons r rs ih =>
    let n := rs.length
    have hEnd : p+6*((n : ℤ)+1) < (2 : ℤ)^(w-1) := by
      simpa only [n,List.length_cons,Nat.cast_succ] using hend
    have hcnt : m 2 = BitVec.ofInt w (-((n : ℤ)+1)) := by
      simpa only [n,List.length_cons,Nat.cast_succ] using hcount
    have hcs : (m 2).toInt < 0 := by
      rw [hcnt, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      omega
    have hf := hfit r List.mem_cons_self
    have hload : r.Loaded m p := by
      simpa [selectorRecordsLoaded] using hloaded ⟨0,Nat.succ_pos _⟩
    let next := selectorInterpreterTick m
    obtain ⟨hnext₀,hnext₁,hnext₂,hnext₃,hdata⟩ :=
      selectorInterpreterStep_spec r p m hw hf hp (by omega) hptr hone hload
    have hn (x : ℤ) (hx : x < 0 ∨ 12 ≤ x) : next x = r.apply m x := by
      simpa (disch := omega) only [next,selectorInterpreterTick,Function.update_of_ne] using hdata x hx
    have hptr' : next 0 = BitVec.ofInt w (p+6) := by
      simpa only [next,selectorInterpreterTick,Function.update_of_ne (by decide : (0 : ℤ) ≠ 2)] using hnext₀
    have hone' : next 1 = 1 := by
      simpa only [next,selectorInterpreterTick,Function.update_of_ne (by decide : (1 : ℤ) ≠ 2)] using hnext₁
    have hcount' : next 2 = BitVec.ofInt w (-(rs.length : ℤ)) := by
      simp only [next,selectorInterpreterTick,Function.update_self,hnext₂,hnext₁,hcnt]
      change BitVec.ofInt w (-((n : ℤ)+1)) + BitVec.ofInt w 1 = _
      rw [← BitVec.ofInt_add]
      congr 1
      simp only [n]
      omega
    have hjs : ((selectorInterpreterStep m) 3).toInt < 0 := by rwa [hnext₃]
    have hjump' : (next 3).toInt < 0 := by
      simpa only [next,selectorInterpreterTick,Function.update_of_ne (by decide : (3 : ℤ) ≠ 2)] using hjs
    have hloaded' : selectorRecordsLoaded next (p+6) rs := by
      intro i
      let q := p+6+6*(i.val : ℤ)
      have hh : (rs.get i).Loaded m q := by
        have hi := hloaded i.succ
        change (rs.get i).Loaded m (p+6*((i.succ).val : ℤ)) at hi
        have he : p+6*((i.succ).val : ℤ) = q := by simp [q]; omega
        rwa [he] at hi
      have hframe (x : ℤ) (hx₁ : q ≤ x) (hx₂ : x < q+6) : next x = m x := by
        have hi := i.isLt
        have hi' : (i.val : ℤ) < n := by exact_mod_cast hi
        rw [hn x (by dsimp [q] at hx₁; omega)]
        apply Function.update_of_ne
        intro he
        have hm := hdisjoint r List.mem_cons_self
        simp only [List.length_cons,Nat.cast_succ] at hm
        dsimp [q,n] at *
        omega
      simpa (disch := omega) only [SelectorRecord.Loaded, hframe] using hh
    have hf' (r' : SelectorRecord) (hr' : r' ∈ rs) : r'.Fits w := hfit r' (by simp [hr'])
    have hdisjoint' (r' : SelectorRecord) (hr' : r' ∈ rs) :
        ¬(p+6 ≤ r'.dst ∧ r'.dst < (p+6)+6*(rs.length : ℤ)) := by
      have h := hdisjoint r' (by simp [hr'])
      simp only [List.length_cons,Nat.cast_succ] at h
      omega
    obtain ⟨hexec,hendptr,hendcount,hfinal⟩ :=
      ih next (p+6) (by omega) (by dsimp [n] at hEnd; omega)
        hptr' hone' hcount' hjump' hf' hloaded' hdisjoint'
    simp only [List.length_cons, Function.iterate_succ_apply]
    refine ⟨?_,?_,hendcount,?_⟩
    · rw [show t+(26*(rs.length+1)+2) = (t+(26*rs.length+2))+26 by omega]
      exact (selectorInterpreter_step_continue before after m _ hcs hjs).trans hexec
    · rw [hendptr]
      congr 1
      push_cast
      omega
    · intro x hx
      exact (hfinal x hx).trans (selectorRecordsFold_congr rs next (r.apply m) hn hf' x hx)




def selectorRecordsWords (records : List SelectorRecord) : List ℤ :=
  (records.map SelectorRecord.encode).flatten


theorem selectorRecordsLoaded_of_words {w : ℕ} (m : ℤ → BitVec w) (p : ℤ)
    (records : List SelectorRecord)
    (hwords : ∀ j (hj : j < (selectorRecordsWords records).length),
      m (p+(j : ℤ)) = BitVec.ofInt w (selectorRecordsWords records)[j]) :
    selectorRecordsLoaded m p records := by
  induction records generalizing p with
  | nil => intro i; exact i.elim0
  | cons r rs ih =>
    have hwhole : ∀ j (hj : j < (r.encode ++ selectorRecordsWords rs).length),
        m (p+(j : ℤ)) = BitVec.ofInt w (r.encode ++ selectorRecordsWords rs)[j] :=
      fun j hj => hwords j hj
    have hsize : r.encode.length = 6 := rfl
    intro i
    obtain rfl | ⟨k,rfl⟩ := Fin.eq_zero_or_eq_succ i
    · change r.Loaded m (p+6*((0 : ℕ) : ℤ))
      simp only [Nat.cast_zero,mul_zero,add_zero]
      have hfirst (j : ℕ) (hj : j < 6) :
          m (p+(j : ℤ)) = BitVec.ofInt w (r.encode[j]'(by simpa [SelectorRecord.encode] using hj)) := by
        have hb : j < (r.encode ++ selectorRecordsWords rs).length := by
          rw [List.length_append,hsize]
          omega
        have hs := hwhole j hb
        rw [List.getElem_append_left (as := r.encode) (by rwa [hsize])] at hs
        exact hs
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · simpa [SelectorRecord.encode] using hfirst 0 (by decide)
      · simpa [SelectorRecord.encode] using hfirst 1 (by decide)
      · simpa [SelectorRecord.encode] using hfirst 2 (by decide)
      · simpa [SelectorRecord.encode] using hfirst 3 (by decide)
      · simpa [SelectorRecord.encode] using hfirst 4 (by decide)
      · simpa [SelectorRecord.encode] using hfirst 5 (by decide)
    · have hh : selectorRecordsLoaded m (p+6) rs := by
        apply ih
        intro j hj
        have hb : 6+j < (r.encode ++ selectorRecordsWords rs).length := by
          rw [List.length_append,hsize]
          omega
        have hs := hwhole (6+j) hb
        rw [List.getElem_append_right (as := r.encode) (by rw [hsize]; omega)] at hs
        simpa only [hsize, Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_ofNat, Int.add_assoc] using hs
      have h := hh k
      have he : p+6*((k.succ).val : ℤ) = p+6+6*(k.val : ℤ) := by simp; omega
      change (rs.get k).Loaded m (p+6*((k.succ).val : ℤ))
      rwa [he]




end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

/-! The fixed emitter uses cell zero as a runtime destination cursor, cell
one as the unit, and the following cells for the live record fields. A
field is written by indirect store, so no instruction depends on the arena
address or on the tensor depth. -/

def selectorEmitField (src : ℤ) : List EndStatement.Instr :=
  [.store 0 src, .add 0 0 1]

def selectorEmitFields (registers : List ℤ) : List EndStatement.Instr :=
  (registers.map selectorEmitField).flatten


private theorem selectorEmit_lookup (before code after : List EndStatement.Instr)
    (i : ℕ) (hi : i < code.length) :
    (before ++ code ++ after).getD (before.length+i) .reject = code.getD i .reject := by
  simp only [List.getD,List.append_assoc,
    List.getElem?_append_right (by omega : before.length ≤ before.length+i),
    Nat.add_sub_cancel_left,List.getElem?_append_left hi]

def selectorEmitFieldStep {w : ℕ} (m : ℤ → BitVec w) (src : ℤ) : ℤ → BitVec w :=
  Function.update (Function.update m (m 0).toInt (m src)) 0 (m 0+m 1)

private theorem selectorEmitFieldStep_eq {w : ℕ} (m : ℤ → BitVec w) (src p : ℤ)
    (hw : 0 < w) (hp : 12 ≤ p) (hp' : p < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) :
    selectorEmitFieldStep m src =
      Function.update (Function.update m p (m src)) 0 (BitVec.ofInt w (p+1)) := by
  have hbound : 0 ≤ (2 : ℤ)^(w-1) := by positivity
  have hd : (m 0).toInt = p := by rw [hptr, BitVec.toInt_ofInt_eq_self hw (by omega) hp']
  rw [selectorEmitFieldStep,hd,hptr,hone,BitVec.ofInt_add]
  rfl

private theorem selectorEmitField_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (src p : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hp' : p < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) :
    let P := before ++ selectorEmitField src ++ after
    EndStatement.exec P (t+2) before.length m =
      EndStatement.exec P t (before.length+2) (selectorEmitFieldStep m src) := by
  let P := before ++ selectorEmitField src ++ after
  let entry := before.length
  have h₀ : P.getD entry .reject = .store 0 src := by
    change P.getD (before.length+0) .reject = _
    unfold P
    rw [selectorEmit_lookup _ _ _ _ (by simp [selectorEmitField])]
    rfl
  have h₁ : P.getD (entry+1) .reject = .add 0 0 1 := by
    unfold P entry
    rw [selectorEmit_lookup _ _ _ _ (by simp [selectorEmitField])]
    rfl
  have hbound : 0 ≤ (2 : ℤ)^(w-1) := by positivity
  have hd : (m 0).toInt = p := by rw [hptr, BitVec.toInt_ofInt_eq_self hw (by omega) hp']
  change EndStatement.exec P (t+2) entry m =
    EndStatement.exec P t (entry+2) (selectorEmitFieldStep m src)
  clear_value P
  rw [show t+2 = (t+1)+1 by omega, EndStatement.exec,h₀]
  change EndStatement.exec P (t+1) (entry+1)
    (fun x => if x = (m 0).toInt then m src else m x) = _
  rw [EndStatement.exec,h₁]
  change EndStatement.exec P t (entry+2)
    (fun x => if x = 0 then
      (if (0 : ℤ) = (m 0).toInt then m src else m 0) +
        (if (1 : ℤ) = (m 0).toInt then m src else m 1)
      else if x = (m 0).toInt then m src else m x) = _
  simp only [hd, if_neg (by omega : (0 : ℤ) ≠ p),
    if_neg (by omega : (1 : ℤ) ≠ p), selectorEmitFieldStep]
  congr 1
  funext x
  simp only [Function.update_apply]

def selectorEmitFieldsState {w : ℕ} (m : ℤ → BitVec w) (registers : List ℤ) : ℤ → BitVec w :=
  registers.foldl selectorEmitFieldStep m

/-- Emit the values of a fixed set of source registers starting at the
runtime cursor. No data outside the written interval changes, except the
cursor itself. -/
theorem selectorEmitFields_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (registers : List ℤ) (p : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+(registers.length : ℤ) < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1)
    (hregisters : ∀ r ∈ registers, 1 ≤ r ∧ r < 12) :
    let code := selectorEmitFields registers
    let P := before ++ code ++ after
    let result := selectorEmitFieldsState m registers
    (EndStatement.exec P (t+2*registers.length) before.length m =
      EndStatement.exec P t (before.length+2*registers.length) result) ∧
    result 0 = BitVec.ofInt w (p+(registers.length : ℤ)) ∧
    (∀ i : Fin registers.length, result (p+(i.val : ℤ)) = m (registers.get i)) ∧
    (∀ x : ℤ, x ≠ 0 → (x < p ∨ p+(registers.length : ℤ) ≤ x) → result x = m x) := by
  induction registers generalizing m p before with
  | nil => exact ⟨rfl, by simpa [selectorEmitFieldsState] using hptr, fun i => i.elim0, fun _ _ _ => rfl⟩
  | cons r rs ih =>
    have hEnd : p+((rs.length : ℤ)+1) < (2 : ℤ)^(w-1) := by
      simpa only [List.length_cons,Nat.cast_succ] using hend
    let m' := selectorEmitFieldStep m r
    have hm' : m' = Function.update (Function.update m p (m r)) 0 (BitVec.ofInt w (p+1)) :=
      selectorEmitFieldStep_eq m r p hw hp (by omega) hptr hone
    have hptr' : m' 0 = BitVec.ofInt w (p+1) := by rw [hm',Function.update_self]
    have hframe (x : ℤ) (hx₀ : x ≠ 0) (hx : x ≠ p) : m' x = m x := by
      rw [hm',Function.update_of_ne hx₀,Function.update_of_ne hx]
    have hone' : m' 1 = 1 := by
      rw [hframe _ (by decide) (by omega),hone]
    have hr (q : ℤ) (hq : q ∈ rs) : 1 ≤ q ∧ q < 12 := hregisters _ (by simp [hq])
    let pre := before ++ selectorEmitField r
    have hpref : pre.length = before.length+2 := by simp [pre,selectorEmitField]
    obtain ⟨hexec,hcursor,hdata,houtside⟩ :=
      ih pre m' (p+1) (by omega) (by omega) hptr' hone' hr
    let P := before ++ selectorEmitFields (r::rs) ++ after
    let next := selectorEmitFieldsState m' rs
    change (EndStatement.exec P _ before.length m = EndStatement.exec P t _ next) ∧
      next 0 = _ ∧ _ ∧ _
    refine ⟨?_,?_,?_,?_⟩
    · have hh := selectorEmitField_continue before (selectorEmitFields rs ++ after)
        m r p (t+2*rs.length) hw hp (by omega) hptr
      have hP : before ++ selectorEmitField r ++ (selectorEmitFields rs ++ after) = P := by
        simp [P,selectorEmitFields,List.append_assoc]
      have hP' : pre ++ selectorEmitFields rs ++ after = P := by
        simp [P,pre,selectorEmitFields,List.append_assoc]
      have hh' : EndStatement.exec P (t+2*(r::rs).length) before.length m =
          EndStatement.exec P (t+2*rs.length) pre.length m' := by
        rw [show t+2*(r::rs).length = (t+2*rs.length)+2 by simp; omega, hpref]
        exact hP ▸ hh
      rw [hh']
      have hexec' := hP' ▸ hexec
      have hpc : pre.length+2*rs.length = before.length+2*(r::rs).length := by
        rw [hpref]; simp; omega
      rwa [hpc] at hexec'
    · change selectorEmitFieldsState m' rs 0 = _
      rw [hcursor]
      congr 1
      simp only [List.length_cons,Nat.cast_succ]
      omega
    · intro i
      obtain rfl | ⟨j,rfl⟩ := Fin.eq_zero_or_eq_succ i
      · change selectorEmitFieldsState m' rs (p+0) = m r
        rw [add_zero,houtside p (by omega) (Or.inl (by omega)),hm']
        rw [Function.update_of_ne (by omega : p ≠ 0),Function.update_self]
      · have he : p+((j.succ).val : ℤ) = p+1+(j.val : ℤ) := by simp; omega
        change selectorEmitFieldsState m' rs (p+((j.succ).val : ℤ)) = m (rs.get j)
        rw [he,hdata]
        have hh := hr (rs.get j) (List.get_mem rs j)
        exact hframe _ (by omega) (by omega)
    · intro x hx₀ hx
      have hx' : x < p+1 ∨ p+1+(rs.length : ℤ) ≤ x := by
        simp only [List.length_cons,Nat.cast_succ] at hx
        omega
      have hne : x ≠ p := by
        simp only [List.length_cons,Nat.cast_succ] at hx
        omega
      exact (houtside x hx₀ hx').trans (hframe x hx₀ hne)

private theorem selectorEmitFields_loaded {w : ℕ} (registers : List ℤ)
    (records : List SelectorRecord) (m result : ℤ → BitVec w) (p : ℤ)
    (hdata : ∀ i : Fin registers.length, result (p+(i.val : ℤ)) = m (registers.get i))
    (hencode : registers.map m = (selectorRecordsWords records).map (BitVec.ofInt w)) :
    selectorRecordsLoaded result p records := by
  apply selectorRecordsLoaded_of_words
  intro j hj
  have he : registers.length = (selectorRecordsWords records).length := by
    simpa only [List.length_map] using congrArg List.length hencode
  have hj' : j < registers.length := he ▸ hj
  have hgot := congrArg (fun xs : List (BitVec w) => xs[j]?) hencode
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj,
    Option.map_some, Option.some.injEq] at hgot
  exact (hdata ⟨j,hj'⟩).trans hgot

/-- Accumulator reset from register 8. The flag words come from the unit
in register 1 and zero in register 2. -/
def selectorEmitDotClear : List EndStatement.Instr :=
  selectorEmitFields [8,8,8,2,1,2]

/-- Emit the records for one multiply-add. Registers 5, 6, 7 and 8
hold the temporary, coefficient, source, and accumulator addresses. -/
def selectorEmitDotTermRegisters : List ℤ :=
  [5,6,7,2,2,1, 8,8,5,1,2,2]

def selectorEmitDotTerm : List EndStatement.Instr :=
  selectorEmitFields selectorEmitDotTermRegisters

def selectorClearRecord (dst : ℤ) : SelectorRecord := ⟨.sub,dst,dst,dst⟩

def selectorMaddRecords (temp coef src dst : ℤ) : List SelectorRecord :=
  [⟨.mul,temp,coef,src⟩, ⟨.add,dst,dst,temp⟩]

theorem selectorEmitDotClear_length : selectorEmitDotClear.length = 12 := by decide

theorem selectorEmitDotTerm_length : selectorEmitDotTerm.length = 24 := by decide

theorem selectorEmitDotClear_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (p d : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+6 < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (hd : m 8 = BitVec.ofInt w d) :
    let P := before ++ selectorEmitDotClear ++ after
    ∃ result, EndStatement.exec P (t+12) before.length m =
        EndStatement.exec P t (before.length+12) result ∧
      result 0 = BitVec.ofInt w (p+6) ∧ (selectorClearRecord d).Loaded result p ∧
      ∀ x : ℤ, x ≠ 0 → (x < p ∨ p+6 ≤ x) → result x = m x := by
  let registers : List ℤ := [8,8,8,2,1,2]
  obtain ⟨hexec,hcursor,hdata,hframe⟩ :=
    selectorEmitFields_continue before after m registers p t hw hp hend hptr hone
      (by simp [registers])
  have hloaded := selectorEmitFields_loaded registers [selectorClearRecord d] _
    (selectorEmitFieldsState m registers) p hdata (by
      simp [registers,selectorClearRecord,selectorRecordsWords,SelectorRecord.encode,
        SelectorRecord.flag,hd,hone,hzero])
  have h := hloaded (0 : Fin 1)
  exact ⟨_,hexec,hcursor,by simpa using h,hframe⟩

theorem selectorEmitDotTerm_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (p temp coef src dst : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+12 < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (htemp : m 5 = BitVec.ofInt w temp) (hcoef : m 6 = BitVec.ofInt w coef)
    (hsrc : m 7 = BitVec.ofInt w src) (hdst : m 8 = BitVec.ofInt w dst) :
    let P := before ++ selectorEmitDotTerm ++ after
    let result := selectorEmitFieldsState m selectorEmitDotTermRegisters
    EndStatement.exec P (t+24) before.length m =
      EndStatement.exec P t (before.length+24) result ∧
    result 0 = BitVec.ofInt w (p+12) ∧
    selectorRecordsLoaded result p (selectorMaddRecords temp coef src dst) ∧
    ∀ x : ℤ, x ≠ 0 → (x < p ∨ p+12 ≤ x) → result x = m x := by
  let registers : List ℤ := [5,6,7,2,2,1, 8,8,5,1,2,2]
  obtain ⟨hexec,hcursor,hdata,hframe⟩ :=
    selectorEmitFields_continue before after m registers p t hw hp hend hptr hone
      (by simp [registers])
  have hloaded := selectorEmitFields_loaded registers (selectorMaddRecords temp coef src dst) _
    (selectorEmitFieldsState m registers) p hdata (by
      simp [registers,selectorMaddRecords,selectorRecordsWords,SelectorRecord.encode,
        SelectorRecord.flag,htemp,hcoef,hsrc,hdst,hone,hzero])
  exact ⟨hexec,hcursor,hloaded,hframe⟩

private theorem selectorEmitAdd_at {w : ℕ} (P : List EndStatement.Instr)
    (pc fuel : ℕ) (m : ℤ → BitVec w) (d l r : ℤ)
    (h : P.getD pc .reject = .add d l r) :
    EndStatement.exec P (fuel+1) pc m =
      EndStatement.exec P fuel (pc+1) (Function.update m d (m l+m r)) := by
  rw [EndStatement.exec,h]
  change EndStatement.exec P fuel (pc+1) (fun x => if x = d then m l+m r else m x) = _
  congr 1
  funext x
  rw [Function.update_apply]

private theorem selectorEmitJump_at {w : ℕ} (P : List EndStatement.Instr)
    (pc fuel : ℕ) (m : ℤ → BitVec w) (reg : ℤ) (target : ℕ)
    (h : P.getD pc .reject = .bltz reg target) :
    EndStatement.exec P (fuel+1) pc m =
      EndStatement.exec P fuel (if (m reg).toInt < 0 then target else pc+1) m := by
  rw [EndStatement.exec,h]

def selectorEmitTermControl (entry : ℕ) : List EndStatement.Instr :=
  [.add 6 6 1, .add 7 7 9, .add 3 3 1, .bltz 4 entry]

/-- One runtime loop advances the coefficient and source pointers after
each emitted multiply-add. The child stride is in cell 9, and cell 3
starts at minus the number of children. -/
def selectorEmitDotLoop (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 3 (entry+2), .bltz 4 (entry+30)] ++ selectorEmitDotTerm ++ selectorEmitTermControl entry

theorem selectorEmitDotLoop_length (entry : ℕ) : (selectorEmitDotLoop entry).length = 30 := by
  simp [selectorEmitDotLoop,selectorEmitDotTerm_length,selectorEmitTermControl]

def selectorEmitDotAdvance {w : ℕ} (m : ℤ → BitVec w) : ℤ → BitVec w :=
  Function.update (Function.update (Function.update m 6 (m 6+m 1)) 7 (m 7+m 9)) 3 (m 3+m 1)

def selectorEmitDotTick {w : ℕ} (m : ℤ → BitVec w) : ℤ → BitVec w :=
  selectorEmitDotAdvance (selectorEmitFieldsState m selectorEmitDotTermRegisters)

private theorem selectorEmitDotLoop_step {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (p temp coef src dst : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+12 < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (htemp : m 5 = BitVec.ofInt w temp) (hcoef : m 6 = BitVec.ofInt w coef)
    (hsrc : m 7 = BitVec.ofInt w src) (hdst : m 8 = BitVec.ofInt w dst)
    (hc : (m 3).toInt < 0) (hj : (m 4).toInt < 0) :
    let entry := before.length
    let P := before ++ selectorEmitDotLoop entry ++ after
    EndStatement.exec P (t+29) entry m =
      EndStatement.exec P t entry (selectorEmitDotTick m) := by
  let entry := before.length
  let P := before ++ selectorEmitDotLoop entry ++ after
  let pre := before ++ [EndStatement.Instr.bltz 3 (entry+2), .bltz 4 (entry+30)]
  let post := selectorEmitTermControl entry ++ after
  let s := selectorEmitFieldsState m selectorEmitDotTermRegisters
  have hpre : pre.length = entry+2 := by simp [pre,entry]
  have hP : pre ++ selectorEmitDotTerm ++ post = P := by
    simp [P,pre,post,selectorEmitDotLoop,List.append_assoc]
  have hlookup (i : ℕ) (hi : i < 30) :
      P.getD (entry+i) .reject = (selectorEmitDotLoop entry).getD i .reject :=
    selectorEmit_lookup before _ after i (selectorEmitDotLoop_length entry ▸ hi)
  have h₀ : P.getD entry .reject = .bltz 3 (entry+2) := (hlookup 0 (by decide)).trans rfl
  have h₂₆ : P.getD (entry+26) .reject = .add 6 6 1 := (hlookup 26 (by decide)).trans rfl
  have h₂₇ : P.getD (entry+27) .reject = .add 7 7 9 := (hlookup 27 (by decide)).trans rfl
  have h₂₈ : P.getD (entry+28) .reject = .add 3 3 1 := (hlookup 28 (by decide)).trans rfl
  have h₂₉ : P.getD (entry+29) .reject = .bltz 4 entry := (hlookup 29 (by decide)).trans rfl
  obtain ⟨hexec,_,_,hframe⟩ := selectorEmitDotTerm_continue pre post
    m p temp coef src dst (t+4) hw hp hend hptr hone hzero htemp hcoef hsrc hdst
  change EndStatement.exec P (t+29) entry m =
    EndStatement.exec P t entry (selectorEmitDotTick m)
  clear_value P
  calc
    _ = EndStatement.exec P (t+28) (entry+2) m := by
      have h := selectorEmitJump_at P entry (t+28) m 3 (entry+2) h₀
      simpa only [hc,ite_true] using h
    _ = EndStatement.exec P (t+4) (entry+26) s := by
      simpa only [hP,hpre,Nat.add_assoc] using hexec
    _ = _ := by
      let s₁ := Function.update s 6 (s 6+s 1)
      let s₂ := Function.update s₁ 7 (s₁ 7+s₁ 9)
      let s₃ := Function.update s₂ 3 (s₂ 3+s₂ 1)
      have hshift : s₃ = selectorEmitDotTick m := by
        simp [s₁,s₂,s₃,selectorEmitDotTick,selectorEmitDotAdvance,s]
      have hjs : (s₃ 4).toInt < 0 := by
        simp only [s₃,s₂,s₁,Function.update_of_ne (by decide : (4 : ℤ) ≠ 3),
          Function.update_of_ne (by decide : (4 : ℤ) ≠ 7),
          Function.update_of_ne (by decide : (4 : ℤ) ≠ 6)]
        change (selectorEmitFieldsState m selectorEmitDotTermRegisters 4).toInt < 0
        rwa [hframe 4 (by decide) (Or.inl (by omega))]
      have h₁ := selectorEmitAdd_at P (entry+26) (t+3) s 6 6 1 h₂₆
      have h₂ := selectorEmitAdd_at P (entry+27) (t+2) s₁ 7 7 9 h₂₇
      have h₃ := selectorEmitAdd_at P (entry+28) (t+1) s₂ 3 3 1 h₂₈
      have h₄ := selectorEmitJump_at P (entry+29) t s₃ 4 entry h₂₉
      rw [if_pos hjs] at h₄
      exact h₁.trans (h₂.trans (h₃.trans (hshift ▸ h₄)))

private theorem selectorEmitDotLoop_stop {w : ℕ}
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w) (t : ℕ)
    (hc : 0 ≤ (m 3).toInt) (hj : (m 4).toInt < 0) :
    let entry := before.length
    let P := before ++ selectorEmitDotLoop entry ++ after
    EndStatement.exec P (t+2) entry m = EndStatement.exec P t (entry+30) m := by
  let entry := before.length
  let P := before ++ selectorEmitDotLoop entry ++ after
  have h₀ : P.getD entry .reject = .bltz 3 (entry+2) :=
    (selectorEmit_lookup before (selectorEmitDotLoop entry) after 0 (by simp [selectorEmitDotLoop_length])).trans rfl
  have h₁ : P.getD (entry+1) .reject = .bltz 4 (entry+30) :=
    (selectorEmit_lookup before (selectorEmitDotLoop entry) after 1 (by simp [selectorEmitDotLoop_length])).trans rfl
  change EndStatement.exec P (t+2) entry m = EndStatement.exec P t (entry+30) m
  clear_value P
  have ha := selectorEmitJump_at P entry (t+1) m 3 (entry+2) h₀
  have hb := selectorEmitJump_at P (entry+1) t m 4 (entry+30) h₁
  rw [if_neg (not_lt.mpr hc)] at ha
  rw [if_pos hj] at hb
  exact ha.trans hb

private theorem selectorRecordsLoaded_transfer {w : ℕ} {m m' : ℤ → BitVec w}
    (p : ℤ) (records : List SelectorRecord)
    (h : selectorRecordsLoaded m p records)
    (he : ∀ x, p ≤ x → x < p+6*(records.length : ℤ) → m' x = m x) :
    selectorRecordsLoaded m' p records := by
  intro i
  have hi : (i.val : ℤ) < (records.length : ℤ) := by exact_mod_cast i.isLt
  have hh := h i
  simpa (disch := omega) only [SelectorRecord.Loaded, he] using hh

/-- The fixed emitter visits a runtime number of equal-stride child
outputs, generating a pair of arithmetic records for each child. The
result specifies the exact record addresses and the cells preserved. -/
theorem selectorEmitDotLoop_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (n : ℕ) (p temp coef src dst stride : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+12*(n : ℤ) < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (hcnt : m 3 = BitVec.ofInt w (-(n : ℤ))) (hjump : (m 4).toInt < 0)
    (htemp : m 5 = BitVec.ofInt w temp) (hcoef : m 6 = BitVec.ofInt w coef)
    (hsrc : m 7 = BitVec.ofInt w src) (hdst : m 8 = BitVec.ofInt w dst)
    (hstride : m 9 = BitVec.ofInt w stride) :
    let entry := before.length
    let P := before ++ selectorEmitDotLoop entry ++ after
    let result := (selectorEmitDotTick^[n]) m
    (EndStatement.exec P (t+(29*n+2)) entry m = EndStatement.exec P t (entry+30) result) ∧
    result 0 = BitVec.ofInt w (p+12*(n : ℤ)) ∧ result 3 = 0 ∧
    (∀ i : Fin n, selectorRecordsLoaded result (p+12*(i.val : ℤ))
      (selectorMaddRecords temp (coef+(i.val : ℤ)) (src+(i.val : ℤ)*stride) dst)) ∧
    (∀ x : ℤ, x ≠ 0 → x ≠ 3 → x ≠ 6 → x ≠ 7 →
      (x < p ∨ p+12*(n : ℤ) ≤ x) → result x = m x) := by
  induction n generalizing m p coef src with
  | zero =>
    have hz : m 3 = 0 := by simpa using hcnt
    have hcs : 0 ≤ (m 3).toInt := by simp [hz]
    simpa only [mul_zero,zero_add,add_zero,Nat.cast_zero,Function.iterate_zero_apply] using
      (show _ ∧ m 0 = BitVec.ofInt w p ∧ m 3 = 0 ∧
          (∀ i : Fin 0, selectorRecordsLoaded m (p+12*(i.val : ℤ))
            (selectorMaddRecords temp (coef+(i.val : ℤ)) (src+(i.val : ℤ)*stride) dst)) ∧
          (∀ x : ℤ, x ≠ 0 → x ≠ 3 → x ≠ 6 → x ≠ 7 → (x < p ∨ p ≤ x) → m x = m x) from
        ⟨selectorEmitDotLoop_stop before after m t hcs hjump, hptr, hz,
          fun i => i.elim0, fun _ _ _ _ _ _ => rfl⟩)
  | succ n ih =>
    have hEnd : p+12*((n : ℤ)+1) < (2 : ℤ)^(w-1) := by
      simpa only [Nat.cast_succ] using hend
    have hb : p+12 < (2 : ℤ)^(w-1) := by omega
    have hcs : (m 3).toInt < 0 := by
      rw [hcnt, BitVec.toInt_ofInt_eq_self hw (by simp only [Nat.cast_succ]; omega) (by omega)]
      omega
    let s := selectorEmitFieldsState m selectorEmitDotTermRegisters
    let next := selectorEmitDotTick m
    obtain ⟨_,hsPtr,hTerms,hFrame⟩ := selectorEmitDotTerm_continue before after m
      p temp coef src dst t hw hp hb hptr hone hzero htemp hcoef hsrc hdst
    have hReg (a : ℤ) (ha : 1 ≤ a) (ha' : a < 12) : s a = m a :=
      hFrame a (by omega) (Or.inl (by omega))
    have hnext (a : ℤ) (ha₃ : a ≠ 3) (ha₆ : a ≠ 6) (ha₇ : a ≠ 7) : next a = s a := by
      simp only [next,selectorEmitDotTick,selectorEmitDotAdvance,s,
        Function.update_of_ne ha₃, Function.update_of_ne ha₆, Function.update_of_ne ha₇]
    have hPtr' : next 0 = BitVec.ofInt w (p+12) :=
      (hnext _ (by decide) (by decide) (by decide)).trans hsPtr
    have hkeep (a : ℤ) (ha : 1 ≤ a) (ha' : a < 12)
        (ha₃ : a ≠ 3) (ha₆ : a ≠ 6) (ha₇ : a ≠ 7) : next a = m a :=
      (hnext _ ha₃ ha₆ ha₇).trans (hReg _ ha ha')
    have hone' : next 1 = 1 := (hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone
    have hzero' : next 2 = 0 := (hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hzero
    have hj' : (next 4).toInt < 0 := by
      rwa [hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    have ht' : next 5 = BitVec.ofInt w temp :=
      (hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans htemp
    have hd' : next 8 = BitVec.ofInt w dst :=
      (hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hdst
    have hs' : next 9 = BitVec.ofInt w stride :=
      (hkeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hstride
    have hcoef' : next 6 = BitVec.ofInt w (coef+1) := by
      change s 6+s 1 = _
      rw [hReg 6 (by decide) (by decide),hReg 1 (by decide) (by decide),hcoef,hone,BitVec.ofInt_add]
      rfl
    have hsrc' : next 7 = BitVec.ofInt w (src+stride) := by
      change s 7+s 9 = _
      rw [hReg 7 (by decide) (by decide),hReg 9 (by decide) (by decide),hsrc,hstride,BitVec.ofInt_add]
    have hcnt' : next 3 = BitVec.ofInt w (-(n : ℤ)) := by
      change s 3+s 1 = _
      rw [hReg 3 (by decide) (by decide),hReg 1 (by decide) (by decide),hcnt,hone]
      change BitVec.ofInt w (-(↑(n+1) : ℤ)) + BitVec.ofInt w 1 = _
      rw [← BitVec.ofInt_add]
      congr 1
      push_cast
      omega
    obtain ⟨hexec,hendPtr,hendCnt,hrecord,hframe⟩ :=
      ih next (p+12) (coef+1) (src+stride) (by omega) (by omega)
        hPtr' hone' hzero' hcnt' hj' ht' hcoef' hsrc' hd' hs'
    simp only [Function.iterate_succ_apply]
    refine ⟨?_,?_,hendCnt,?_,?_⟩
    · rw [show t+(29*(n+1)+2) = (t+(29*n+2))+29 by omega]
      exact (selectorEmitDotLoop_step before after m p temp coef src dst _ hw hp hb hptr hone hzero
        htemp hcoef hsrc hdst hcs hjump).trans hexec
    · rw [hendPtr]
      congr 1
      push_cast
      omega
    · intro i
      obtain rfl | ⟨j,rfl⟩ := Fin.eq_zero_or_eq_succ i
      · simp only [Fin.val_zero,Nat.cast_zero,Int.zero_mul,Int.mul_zero,add_zero]
        apply selectorRecordsLoaded_transfer _ _ hTerms
        intro x hx₁ hx₂
        have hxu : x < p+12 := by simpa [selectorMaddRecords] using hx₂
        have hx : 12 ≤ x := hp.trans hx₁
        exact (hframe x (by omega) (by omega) (by omega) (by omega) (Or.inl hxu)).trans
          (hnext _ (by omega) (by omega) (by omega))
      · have hj₁ : p+12*((j.succ).val : ℤ) = p+12+12*(j.val : ℤ) := by simp; omega
        have hj₂ : coef+((j.succ).val : ℤ) = coef+1+(j.val : ℤ) := by simp; omega
        have hj₃ : src+((j.succ).val : ℤ)*stride = src+stride+(j.val : ℤ)*stride := by
          simp
          ring
        rw [hj₁,hj₂,hj₃]
        exact hrecord j
    · intro x hx₀ hx₃ hx₆ hx₇ hx
      have hxt : x < p+12 ∨ p+12+12*(n : ℤ) ≤ x := by
        simp only [Nat.cast_succ] at hx
        omega
      have hxb : x < p ∨ p+12 ≤ x := by
        simp only [Nat.cast_succ] at hx
        omega
      exact (hframe x hx₀ hx₃ hx₆ hx₇ hxt).trans
        ((hnext x hx₃ hx₆ hx₇).trans (hFrame x hx₀ hxb))

/-- The complete node-dot emitter starts with the accumulator reset, then
emits the runtime number of multiply-adds. -/
def selectorEmitDotProgram (entry : ℕ) : List EndStatement.Instr :=
  selectorEmitDotClear ++ selectorEmitDotLoop (entry+12)

theorem selectorEmitDotProgram_length (entry : ℕ) : (selectorEmitDotProgram entry).length = 42 := by
  simp [selectorEmitDotProgram,selectorEmitDotClear_length,selectorEmitDotLoop_length]

theorem selectorEmitDotProgram_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (n : ℕ) (p temp coef src dst stride : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+6+12*(n : ℤ) < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (hcnt : m 3 = BitVec.ofInt w (-(n : ℤ))) (hjump : (m 4).toInt < 0)
    (htemp : m 5 = BitVec.ofInt w temp) (hcoef : m 6 = BitVec.ofInt w coef)
    (hsrc : m 7 = BitVec.ofInt w src) (hdst : m 8 = BitVec.ofInt w dst)
    (hstride : m 9 = BitVec.ofInt w stride) :
    let entry := before.length
    let P := before ++ selectorEmitDotProgram entry ++ after
    ∃ result, EndStatement.exec P (t+(29*n+14)) entry m =
        EndStatement.exec P t (entry+42) result ∧
      result 0 = BitVec.ofInt w (p+6+12*(n : ℤ)) ∧ result 3 = 0 ∧
      (selectorClearRecord dst).Loaded result p ∧
      (∀ i : Fin n, selectorRecordsLoaded result (p+6+12*(i.val : ℤ))
        (selectorMaddRecords temp (coef+(i.val : ℤ)) (src+(i.val : ℤ)*stride) dst)) ∧
      (∀ x : ℤ, x ≠ 0 → x ≠ 3 → x ≠ 6 → x ≠ 7 →
        (x < p ∨ p+6+12*(n : ℤ) ≤ x) → result x = m x) := by
  let entry := before.length
  let pre := before ++ selectorEmitDotClear
  let P := before ++ selectorEmitDotProgram entry ++ after
  have hp' : p+6 < (2 : ℤ)^(w-1) := by omega
  have hpre : pre.length = entry+12 := by simp [pre,entry,selectorEmitDotClear_length]
  obtain ⟨s,hexec,hptr',hclear,hframe⟩ :=
    selectorEmitDotClear_continue before (selectorEmitDotLoop pre.length ++ after)
      m p dst (t+(29*n+2)) hw hp hp' hptr hone hzero hdst
  have hm (x : ℤ) (hx : 1 ≤ x) (hx' : x < 12) : s x = m x :=
    hframe _ (by omega) (Or.inl (by omega))
  have hj' : (s 4).toInt < 0 := by rwa [hm _ (by decide) (by decide)]
  obtain ⟨hloop,hcursor,hstop,hterms,hfinal⟩ := selectorEmitDotLoop_continue pre after
    s n (p+6) temp coef src dst stride t hw (by omega) hend hptr'
    ((hm _ (by decide) (by decide)).trans hone)
    ((hm _ (by decide) (by decide)).trans hzero)
    ((hm _ (by decide) (by decide)).trans hcnt) hj'
    ((hm _ (by decide) (by decide)).trans htemp)
    ((hm _ (by decide) (by decide)).trans hcoef)
    ((hm _ (by decide) (by decide)).trans hsrc)
    ((hm _ (by decide) (by decide)).trans hdst)
    ((hm _ (by decide) (by decide)).trans hstride)
  have hP₁ : before ++ selectorEmitDotClear ++ (selectorEmitDotLoop pre.length ++ after) = P := by
    simp [P,hpre,selectorEmitDotProgram,List.append_assoc]
  have hP₂ : pre ++ selectorEmitDotLoop pre.length ++ after = P := by
    simp [P,pre,hpre,selectorEmitDotProgram,List.append_assoc,entry]
  let result := (selectorEmitDotTick^[n]) s
  change ∃ out, EndStatement.exec P (t+(29*n+14)) entry m =
    EndStatement.exec P t (entry+42) out ∧ _ 
  refine ⟨result,?_,hcursor,hstop,?_,hterms,?_⟩
  · have hFirst : EndStatement.exec P (t+(29*n+14)) entry m =
        EndStatement.exec P (t+(29*n+2)) pre.length s := by
      rw [show t+(29*n+14) = (t+(29*n+2))+12 by omega, hpre]
      exact hP₁ ▸ hexec
    have hLast : EndStatement.exec P (t+(29*n+2)) pre.length s =
        EndStatement.exec P t (pre.length+30) result := hP₂ ▸ hloop
    exact hFirst.trans (by simpa only [hpre,Nat.add_assoc] using hLast)
  · have hclearFrame (x : ℤ) (hx₀ : p ≤ x) (hx₁ : x < p+6) : result x = s x :=
      hfinal x (by omega) (by omega) (by omega) (by omega) (Or.inl hx₁)
    simpa (disch := omega) only [SelectorRecord.Loaded,hclearFrame] using hclear
  · intro x hx₀ hx₃ hx₆ hx₇ hx
    exact (hfinal x hx₀ hx₃ hx₆ hx₇ (by omega)).trans (hframe x hx₀ (by omega))

/-- For a chosen output word, its child entries lie along the stride used
by the runtime emitter. The starting address is the tail rank in the
first child, and the stride is a whole reserved child region. -/
theorem selectorTraceNodeDot_source_stride (a b n base : ℕ) (tail : Fin (a^n)) (digit : Fin b) :
    selectorTraceAddress a b n (selectorTraceChildBase a b n base digit) tail =
      selectorTraceAddress a b n base tail+digit.val*selectorTraceSpace a b n := by
  unfold selectorTraceAddress selectorTraceChildBase
  omega

theorem selectorTraceNodeDot_arithmetic_sources {I : Type} {a b : ℕ}
    (weight : Fin a → Fin b → ℤ) (n base : ℕ) (index : Fin (a^(n+1))) :
    let out := finFunctionFinEquiv.symm index
    let first := selectorTraceAddress a b n base (finFunctionFinEquiv (Fin.tail out))
    selectorTraceNodeDot (I := I) weight n base index =
      selectorTraceDot (selectorTraceAddress a b (n+1) base index)
        (fun digit => first+digit.val*selectorTraceSpace a b n) (weight (out 0)) := by
  dsimp only [selectorTraceNodeDot]
  congr 1
  funext digit
  exact selectorTraceNodeDot_source_stride _ _ _ _ _ digit

end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

theorem selectorRadix_cons {b n : ℕ} (digit : Fin b) (tail : Fin n → Fin b) :
    (finFunctionFinEquiv (Fin.cons digit tail)).val =
      digit.val+b*(finFunctionFinEquiv tail).val := by
  rw [finFunctionFinEquiv_apply,Fin.sum_univ_succ,finFunctionFinEquiv_apply]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,
    pow_succ', ← mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

/-- The next output in numeric order increments its low digit and carries
into its tail rank only when the low digit wraps. -/
def selectorNextRank (a head tail : ℕ) : ℕ × ℕ :=
  if head+1 < a then (head+1,tail) else (0,tail+1)

theorem selectorNextRank_correct (a head tail i : ℕ)
    (hh : head < a) (hi : i = head+a*tail) :
    (selectorNextRank a head tail).1 < a ∧
      i+1 = (selectorNextRank a head tail).1+a*(selectorNextRank a head tail).2 := by
  unfold selectorNextRank
  split <;> rename_i h
  · exact ⟨h, by change i+1 = head+1+a*tail; omega⟩
  · simp only [Nat.mul_succ,zero_add]
    have hae : head+1 = a := by omega
    exact ⟨by omega, by omega⟩

theorem selectorRank_head_tail {a n : ℕ} (index : Fin (a^(n+1))) (head tail : ℕ)
    (hh : head < a) (hi : index.val = head+a*tail) :
    (finFunctionFinEquiv.symm index 0).val = head ∧
      (finFunctionFinEquiv (Fin.tail (finFunctionFinEquiv.symm index))).val = tail := by
  let out := finFunctionFinEquiv.symm index
  have hout : Fin.cons (out 0) (Fin.tail out) = out := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
  have h := selectorRadix_cons (out 0) (Fin.tail out)
  rw [hout,show finFunctionFinEquiv out = index from Equiv.apply_symm_apply _ _] at h
  have hhead' := congrArg (fun v : ℕ => v % a) h
  have hhead := congrArg (fun v : ℕ => v % a) hi
  have htail' := congrArg (fun v : ℕ => v / a) h
  have htail := congrArg (fun v : ℕ => v / a) hi
  have ha : 0 < a := by omega
  have ho := (out 0).isLt
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ho] at hhead'
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh] at hhead
  simp only [Nat.add_mul_div_left _ _ ha,Nat.div_eq_of_lt ho,zero_add] at htail'
  simp only [Nat.add_mul_div_left _ _ ha,Nat.div_eq_of_lt hh,zero_add] at htail
  exact ⟨hhead'.symm.trans hhead, htail'.symm.trans htail⟩

/-- The input is a strided array indexed in the same low-digit-first radix
order used for the output array. -/
def selectorNumericTrace {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base inputBase inputStride : ℕ) : List (SelectorTraceOp ℕ) :=
  selectorTraceCode weight n base (fun word => inputBase+inputStride*(finFunctionFinEquiv word).val)

private theorem selectorNumericTrace_zero {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (base inputBase inputStride : ℕ) :
    selectorNumericTrace weight 0 base inputBase inputStride = [.read base inputBase] := by
  simp [selectorNumericTrace,selectorTraceCode]

def selectorChildRecipe {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base inputBase inputStride : ℕ) (digit : Fin b) : List (SelectorTraceOp ℕ) :=
  selectorNumericTrace weight n (selectorTraceChildBase a b n base digit)
    (inputBase+inputStride*digit.val) (inputStride*b)

private theorem selectorNumericTrace_succ {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base inputBase inputStride : ℕ) :
    selectorNumericTrace weight (n+1) base inputBase inputStride =
      (List.ofFn (selectorChildRecipe weight n base inputBase inputStride)).flatten ++
        (List.ofFn (selectorTraceNodeDot weight n base)).flatten := by
  unfold selectorNumericTrace
  rw [selectorTraceCode]
  congr 2
  congr 1
  funext digit
  unfold selectorChildRecipe selectorNumericTrace
  congr 1
  funext tail
  rw [selectorRadix_cons]
  ring

def selectorNumericNodeDot {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base : ℕ) (index : Fin (a^(n+1))) (head : Fin a) (tail : ℕ) :
    List (SelectorTraceOp ℕ) :=
  selectorTraceDot (selectorTraceAddress a b (n+1) base index)
    (fun digit => base+selectorTraceOffset a b n+tail+digit.val*selectorTraceSpace a b n)
    (weight head)

private theorem selectorNumericNodeDot_eq {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base : ℕ) (index : Fin (a^(n+1))) (head : Fin a) (tail : ℕ)
    (hi : index.val = head.val+a*tail) :
    selectorNumericNodeDot weight n base index head tail = selectorTraceNodeDot weight n base index := by
  obtain ⟨hHead,hTail⟩ := selectorRank_head_tail index head.val tail head.isLt hi
  rw [selectorTraceNodeDot_arithmetic_sources]
  have h : finFunctionFinEquiv.symm index 0 = head := Fin.ext hHead
  simp only [selectorNumericNodeDot,selectorTraceAddress,h,hTail]

/-- A traversal task records only scalar counters and addresses, independent
of the input matrices. Parent continuations stay on the explicit stack. -/
inductive SelectorBuildTask
  | visit (depth base inputBase inputStride : ℕ)
  | children (childDepth base inputBase inputStride nextDigit : ℕ)
  | outputs (childDepth base nextIndex head tail : ℕ)

namespace SelectorBuildTask

def Valid (a : ℕ) : SelectorBuildTask → Prop
  | .visit .. | .children .. => True
  | .outputs _ _ index head tail => head < a ∧ index = head+a*tail

def reference {a b : ℕ} (weight : Fin a → Fin b → ℤ) :
    SelectorBuildTask → List (SelectorTraceOp ℕ)
  | .visit n base ib stride => selectorNumericTrace weight n base ib stride
  | .children n base ib stride d =>
    ((List.ofFn (selectorChildRecipe weight n base ib stride)).drop d).flatten
  | .outputs n base i _ _ =>
    ((List.ofFn (selectorTraceNodeDot weight n base)).drop i).flatten

def step {a b : ℕ} (weight : Fin a → Fin b → ℤ) :
    SelectorBuildTask → List (SelectorTraceOp ℕ) × List SelectorBuildTask
  | .visit 0 base ib _ => ([.read base ib], [])
  | .visit (n+1) base ib stride =>
    ([], [.children n base ib stride 0, .outputs n base 0 0 0])
  | .children n base ib stride d =>
    if hd : d < b then
      ([], [.visit n (selectorTraceChildBase a b n base ⟨d,hd⟩) (ib+stride*d) (stride*b),
        .children n base ib stride (d+1)])
    else ([], [])
  | .outputs n base index head tail =>
    if hi : index < a^(n+1) then
      if hh : head < a then
        let next := selectorNextRank a head tail
        (selectorNumericNodeDot weight n base ⟨index,hi⟩ ⟨head,hh⟩ tail,
          [.outputs n base (index+1) next.1 next.2])
      else ([], [])
    else ([], [])

def visitFuel (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => b*(visitFuel a b n+1)+a^(n+1)+3

def fuel (a b : ℕ) : SelectorBuildTask → ℕ
  | .visit n .. => visitFuel a b n
  | .children n _ _ _ d => (b-d)*(visitFuel a b n+1)+1
  | .outputs n _ idx _ _ => a^(n+1)-idx+1

theorem step_preserves_valid {a b : ℕ} (weight : Fin a → Fin b → ℤ) (ha : 0 < a)
    (task : SelectorBuildTask) (h : task.Valid a) :
    ∀ q ∈ (task.step weight).2, q.Valid a := by
  cases task with
  | visit n base ib stride =>
    cases n <;> simp [step,Valid,ha]
  | children n base ib stride d =>
    simp only [step]
    split <;> simp [Valid]
  | outputs n base idx head tail =>
    rcases h with ⟨hh,hi⟩
    simp only [step,dif_pos hh]
    split <;> simp [Valid,selectorNextRank_correct a head tail idx hh hi]

private theorem step_reference {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (task : SelectorBuildTask) (h : task.Valid a) :
    task.reference weight = (task.step weight).1 ++
      ((task.step weight).2.map (reference weight)).flatten := by
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero => exact selectorNumericTrace_zero weight _ _ _
    | succ n =>
      rw [reference,selectorNumericTrace_succ]
      simp [step,reference]
  | children n base ib stride d =>
    by_cases hd : d < b
    · rw [reference, List.drop_eq_getElem_cons (by simpa using hd)]
      simp [step, hd, reference,selectorChildRecipe]
    · have hdrop : (List.ofFn (selectorChildRecipe weight n base ib stride)).length ≤ d := by
        simpa using not_lt.mp hd
      rw [reference,List.drop_eq_nil_of_le hdrop]
      simp [step,hd]
  | outputs n base idx head tail =>
    rcases h with ⟨hh,hi⟩
    by_cases hidx : idx < a^(n+1)
    · rw [reference,List.drop_eq_getElem_cons (by simpa using hidx)]
      simp [step,hidx,hh,reference,selectorNumericNodeDot_eq weight n base ⟨idx,hidx⟩ ⟨head,hh⟩ tail hi]
    · have hdrop : (List.ofFn (selectorTraceNodeDot (I := ℕ) weight n base)).length ≤ idx := by
        simpa using not_lt.mp hidx
      rw [reference,List.drop_eq_nil_of_le hdrop]
      simp [step,hidx]

theorem step_fuel {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (task : SelectorBuildTask) (h : task.Valid a) :
    ((task.step weight).2.map (fuel a b)).sum+1 = task.fuel a b := by
  cases task with
  | visit n base ib stride =>
    cases n <;> (simp [step,fuel,visitFuel]; try omega)
  | children n base ib stride d =>
    by_cases hd : d < b
    · simp [step,hd,fuel]
      have he : b-d = (b-(d+1))+1 := by omega
      rw [he,Nat.add_mul]
      omega
    · simp [step,hd,fuel,Nat.sub_eq_zero_of_le (not_lt.mp hd)]
  | outputs n base idx head tail =>
    have hh : head < a := h.1
    by_cases hidx : idx < a^(n+1)
    · simp [step,hidx,hh,fuel]
      omega
    · simp [step,hidx,fuel,Nat.sub_eq_zero_of_le (not_lt.mp hidx)]

/-- Execute the stack traversal with a finite fuel. Each step expands at
most two tasks and emits only the records for its current node/output. -/
def run {a b : ℕ} (weight : Fin a → Fin b → ℤ) :
    ℕ → List SelectorBuildTask → List (SelectorTraceOp ℕ) × List SelectorBuildTask
  | 0, tasks => ([],tasks)
  | _+1, [] => ([],[])
  | count+1, task::rest =>
    let next := task.step weight
    let result := run weight count (next.2++rest)
    (next.1++result.1,result.2)

theorem run_eq_reference {a b : ℕ} (weight : Fin a → Fin b → ℤ) (ha : 0 < a)
    (tasks : List SelectorBuildTask) (budget : ℕ)
    (h : ∀ task ∈ tasks, task.Valid a)
    (hbudget : (tasks.map (fuel a b)).sum ≤ budget) :
    run weight budget tasks = ((tasks.map (reference weight)).flatten,[]) := by
  induction budget generalizing tasks with
  | zero =>
    cases tasks with
    | nil => rfl
    | cons task rest =>
      have hpos := step_fuel weight task (h task (by simp))
      simp only [List.map_cons,List.sum_cons] at hbudget
      omega
  | succ budget ih =>
    cases tasks with
    | nil => rfl
    | cons task rest =>
      let next := task.step weight
      have ht := h task List.mem_cons_self
      have hv : ∀ q ∈ next.2++rest, q.Valid a := by
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact step_preserves_valid weight ha task ht q hq
        · exact h _ (List.mem_cons_of_mem _ hq)
      have hb : ((next.2++rest).map (fuel a b)).sum ≤ budget := by
        have he := step_fuel weight task ht
        simp only [List.map_append,List.sum_append]
        simp only [List.map_cons,List.sum_cons] at hbudget
        change (next.2.map (fuel a b)).sum+1 = task.fuel a b at he
        omega
      have hr := ih _ hv hb
      rw [run]
      change (next.1++(run weight budget (next.2++rest)).1,(run weight budget (next.2++rest)).2) = _
      rw [hr]
      simp only [List.map_append,List.flatten_append,List.map_cons,List.flatten_cons]
      rw [← List.append_assoc,← step_reference weight task ht]

end SelectorBuildTask

/-- One numerical transform schedule is generated from a single initial
task. The caller supplies no trace, no tree of nodes, and no output index
table. -/
def selectorBuildSchedule {a b : ℕ} (weight : Fin a → Fin b → ℤ)
    (n base inputBase inputStride : ℕ) : List (SelectorTraceOp ℕ) :=
  (SelectorBuildTask.run weight (SelectorBuildTask.visitFuel a b n)
    [.visit n base inputBase inputStride]).1

theorem selectorBuildSchedule_eq {a b : ℕ} (weight : Fin a → Fin b → ℤ) (ha : 0 < a)
    (n base inputBase inputStride : ℕ) :
    selectorBuildSchedule weight n base inputBase inputStride =
      selectorNumericTrace weight n base inputBase inputStride := by
  have h := SelectorBuildTask.run_eq_reference weight ha
    [.visit n base inputBase inputStride] (SelectorBuildTask.visitFuel a b n)
    (by simp [SelectorBuildTask.Valid]) (by simp [SelectorBuildTask.fuel])
  unfold selectorBuildSchedule
  rw [h]
  simp [SelectorBuildTask.reference]

theorem selectorBuildSchedule_run {a b : ℕ} (weight : Fin a → Fin b → ℤ) (ha : 0 < a)
    (n base inputBase inputStride : ℕ) (input mem : ℕ → ℤ) (out : Fin n → Fin a) :
    SelectorTraceOp.run input (selectorBuildSchedule weight n base inputBase inputStride) mem
      (selectorTraceAddress a b n base (finFunctionFinEquiv out)) =
      alignedTensorLinearPower weight n
        (fun word => input (inputBase+inputStride*(finFunctionFinEquiv word).val)) out := by
  rw [selectorBuildSchedule_eq weight ha]
  exact selectorTraceCode_run weight n base _ input mem out




/-- Emit a leaf input transfer. Registers 7 and 8 supply the input and
scratch addresses and register 10 contains the address of a supplied zero
cell. Registers 1 and 2 are the flag constants. -/
def selectorEmitLeaf : List EndStatement.Instr := selectorEmitFields [8,7,10,1,2,2]

def selectorLeafRecord (dst src zero : ℤ) : SelectorRecord := ⟨.add,dst,src,zero⟩

theorem selectorEmitLeaf_length : selectorEmitLeaf.length = 12 := by decide

theorem selectorEmitLeaf_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (p dst src zero : ℤ) (t : ℕ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+6 < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hzero : m 2 = 0)
    (hdst : m 8 = BitVec.ofInt w dst) (hsrc : m 7 = BitVec.ofInt w src)
    (hz : m 10 = BitVec.ofInt w zero) :
    let P := before ++ selectorEmitLeaf ++ after
    ∃ result, EndStatement.exec P (t+12) before.length m =
        EndStatement.exec P t (before.length+12) result ∧
      result 0 = BitVec.ofInt w (p+6) ∧ (selectorLeafRecord dst src zero).Loaded result p ∧
      ∀ x : ℤ, x ≠ 0 → (x < p ∨ p+6 ≤ x) → result x = m x := by
  let registers : List ℤ := [8,7,10,1,2,2]
  obtain ⟨he,hp',hdata,hframe⟩ :=
    selectorEmitFields_continue before after m registers p t hw hp hend hptr hone
      (by simp [registers])
  refine ⟨_,he,hp',⟨?_,?_,?_,?_,?_,?_⟩,hframe⟩
  · simpa [registers,selectorLeafRecord,hdst] using hdata ⟨0,by decide⟩
  · simpa [registers,selectorLeafRecord,hsrc] using hdata ⟨1,by decide⟩
  · simpa [registers,selectorLeafRecord,hz] using hdata ⟨2,by decide⟩
  · simpa [registers,selectorLeafRecord,SelectorRecord.flag,hone] using hdata ⟨3,by decide⟩
  · simpa [registers,selectorLeafRecord,SelectorRecord.flag,hzero] using hdata ⟨4,by decide⟩
  · simpa [registers,selectorLeafRecord,SelectorRecord.flag,hzero] using hdata ⟨5,by decide⟩

theorem selectorLeafRecord_correct {w : ℕ} (m : ℤ → BitVec w) (dst src zero : ℤ)
    (hz : m zero = 0) :
    (selectorLeafRecord dst src zero).apply m = Function.update m dst (m src) := by
  simp [selectorLeafRecord,SelectorRecord.apply,hz]

/-- The fixed output-rank carry uses registers 10 and 11 for the low digit
and tail, 12 for low digit minus radix, and 14 for the full output rank.
Cell 13 stores minus the radix. -/
def selectorRankCarry (entry : ℕ) : List EndStatement.Instr :=
  [.add 14 14 1, .add 10 10 1, .add 12 12 1, .bltz 12 (entry+7),
    .add 10 2 2, .add 12 13 2, .add 11 11 1]

private theorem selectorCarryAdd_at {w : ℕ} (P : List EndStatement.Instr)
    (pc fuel : ℕ) (m : ℤ → BitVec w) (d l r : ℤ)
    (h : P.getD pc .reject = .add d l r) :
    EndStatement.exec P (fuel+1) pc m =
      EndStatement.exec P fuel (pc+1) (Function.update m d (m l+m r)) := by
  rw [EndStatement.exec,h]
  change EndStatement.exec P fuel (pc+1) (fun x => if x = d then m l+m r else m x) = _
  congr 1
  funext x
  rw [Function.update_apply]

private theorem selectorCarryJump_at {w : ℕ} (P : List EndStatement.Instr)
    (pc fuel : ℕ) (m : ℤ → BitVec w) (reg : ℤ) (target : ℕ)
    (h : P.getD pc .reject = .bltz reg target) :
    EndStatement.exec P (fuel+1) pc m =
      EndStatement.exec P fuel (if (m reg).toInt < 0 then target else pc+1) m := by
  rw [EndStatement.exec,h]

theorem selectorRankCarry_continue {w : ℕ} (before after : List EndStatement.Instr)
    (m : ℤ → BitVec w) (a head tail idx t : ℕ)
    (hw : 0 < w) (hh : head < a) (ha : (a : ℤ) ≤ (2 : ℤ)^(w-1))
    (hone : m 1 = 1) (hzero : m 2 = 0)
    (hhead : m 10 = BitVec.ofInt w head) (htail : m 11 = BitVec.ofInt w tail)
    (hgap : m 12 = BitVec.ofInt w ((head : ℤ)-a))
    (hreset : m 13 = BitVec.ofInt w (-(a : ℤ)))
    (hidx : m 14 = BitVec.ofInt w idx) :
    let entry := before.length
    let P := before ++ selectorRankCarry entry ++ after
    let steps := if head+1 < a then 4 else 7
    let rank := selectorNextRank a head tail
    ∃ result, EndStatement.exec P (t+steps) entry m =
        EndStatement.exec P t (entry+7) result ∧
      result 10 = BitVec.ofInt w rank.1 ∧ result 11 = BitVec.ofInt w rank.2 ∧
      result 12 = BitVec.ofInt w ((rank.1 : ℤ)-a) ∧
      result 14 = BitVec.ofInt w ((idx : ℤ)+1) ∧
      ∀ x : ℤ, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 14 → result x = m x := by
  let entry := before.length
  let P := before ++ selectorRankCarry entry ++ after
  let s₁ := Function.update m 14 (m 14+m 1)
  let s₂ := Function.update s₁ 10 (s₁ 10+s₁ 1)
  let s₃ := Function.update s₂ 12 (s₂ 12+s₂ 1)
  let s₄ := Function.update s₃ 10 (s₃ 2+s₃ 2)
  let s₅ := Function.update s₄ 12 (s₄ 13+s₄ 2)
  let s₆ := Function.update s₅ 11 (s₅ 11+s₅ 1)
  have hlookup (j : ℕ) (hj : j < 7) :
      P.getD (entry+j) .reject = (selectorRankCarry entry).getD j .reject := by
    simp only [P,entry,List.getD,List.append_assoc,
      List.getElem?_append_right (by omega : before.length ≤ before.length+j),
      Nat.add_sub_cancel_left,List.getElem?_append_left (show j < (selectorRankCarry before.length).length from hj)]
  have h₀ : P.getD entry .reject = .add 14 14 1 := (hlookup 0 (by decide)).trans rfl
  have h₁ : P.getD (entry+1) .reject = .add 10 10 1 := (hlookup 1 (by decide)).trans rfl
  have h₂ : P.getD (entry+2) .reject = .add 12 12 1 := (hlookup 2 (by decide)).trans rfl
  have h₃ : P.getD (entry+3) .reject = .bltz 12 (entry+7) := (hlookup 3 (by decide)).trans rfl
  have h₄ : P.getD (entry+4) .reject = .add 10 2 2 := (hlookup 4 (by decide)).trans rfl
  have h₅ : P.getD (entry+5) .reject = .add 12 13 2 := (hlookup 5 (by decide)).trans rfl
  have h₆ : P.getD (entry+6) .reject = .add 11 11 1 := (hlookup 6 (by decide)).trans rfl
  have hgap' : s₃ 12 = BitVec.ofInt w ((head : ℤ)+1-a) := by
    simp [s₃,s₂,s₁,hgap,hone, BitVec.ofInt_add, show (head : ℤ)+1-a = ((head : ℤ)-a)+1 by omega]
  have hcurrent : (s₃ 12).toInt = ((head : ℤ)+1-a) := by
    rw [hgap',BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
  have hcursor : s₃ 14 = BitVec.ofInt w ((idx : ℤ)+1) := by
    simp [s₃,s₂,s₁,hidx,hone,BitVec.ofInt_add]
  have hpre (t' : ℕ) :
      EndStatement.exec P (t'+3) entry m = EndStatement.exec P t' (entry+3) s₃ :=
    (selectorCarryAdd_at P entry (t'+2) m 14 14 1 h₀).trans
      ((selectorCarryAdd_at P (entry+1) (t'+1) s₁ 10 10 1 h₁).trans
        (selectorCarryAdd_at P (entry+2) t' s₂ 12 12 1 h₂))
  change ∃ result, EndStatement.exec P _ entry m = EndStatement.exec P t (entry+7) result ∧ _
  by_cases hwrap : head+1 < a
  · simp only [selectorNextRank,hwrap,ite_true]
    have hn : (s₃ 12).toInt < 0 := by rw [hcurrent]; omega
    have hj := selectorCarryJump_at P (entry+3) t s₃ 12 (entry+7) h₃
    rw [if_pos hn] at hj
    refine ⟨s₃,(hpre (t+1)).trans hj,?_,?_,?_,hcursor,?_⟩
    · simp [s₃,s₂,s₁,hhead,hone,Nat.cast_add,BitVec.ofInt_add]
    · simpa [s₃,s₂,s₁] using htail
    · simpa only [Nat.cast_add,Nat.cast_one] using hgap'
    · intro x hx₁ hx₂ hx₃ hx₄
      simp [s₃,s₂,s₁, Function.update_of_ne, hx₁,hx₃,hx₄]
  · simp only [selectorNextRank,hwrap,ite_false]
    have hn : ¬(s₃ 12).toInt < 0 := by rw [hcurrent]; omega
    have hj := selectorCarryJump_at P (entry+3) (t+3) s₃ 12 (entry+7) h₃
    rw [if_neg hn] at hj
    have hpost : EndStatement.exec P (t+3) (entry+4) s₃ = EndStatement.exec P t (entry+7) s₆ :=
      (selectorCarryAdd_at P (entry+4) (t+2) s₃ 10 2 2 h₄).trans
        ((selectorCarryAdd_at P (entry+5) (t+1) s₄ 12 13 2 h₅).trans
          (selectorCarryAdd_at P (entry+6) t s₅ 11 11 1 h₆))
    refine ⟨s₆,(hpre (t+4)).trans (hj.trans hpost),?_,?_,?_,?_,?_⟩
    · simp [s₆,s₅,s₄,s₃,s₂,s₁,hzero]
    · simp [s₆,s₅,s₄,s₃,s₂,s₁,htail,hone,Nat.cast_add,BitVec.ofInt_add]
    · simp [s₆,s₅,s₄,s₃,s₂,s₁,hreset,hzero]
    · simpa [s₆,s₅,s₄] using hcursor
    · intro x hx₁ hx₂ hx₃ hx₄
      simp [s₆,s₅,s₄,s₃,s₂,s₁,Function.update_of_ne,hx₁,hx₂,hx₃,hx₄]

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
# ModCk: Kronecker evaluation reads off the signs of all coefficients

For a homogeneous `G : ℤ[u0,u1,u2]` of degree `d ≤ 12` with `ℓ¹ G < 2^(W-1)`, evaluating `G` at
`(2^(13W), 2^W, 1)` packs the 169 coefficient fields `13*α0+α1` into one integer; after adding the bias
`biasN W 169` every digit is nonnegative and clean, and one `land` tests all signs at once.
-/

namespace APSPResearch
namespace Modular
namespace Ck

open MvPolynomial Finset

def kpt (W : ℕ) : Fin 3 → ℤ := ![2 ^ (13 * W), 2 ^ W, 1]

noncomputable def alpha (d f : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (f / 13) + Finsupp.single 1 (f % 13) + Finsupp.single 2 (d - f / 13 - f % 13)

/-- field `f` coefficient of a degree-`d` form. -/
noncomputable def gc (d : ℕ) (G : P3) (f : ℕ) : ℤ :=
  if f / 13 + f % 13 ≤ d then G.coeff (alpha d f) else 0

theorem eq_alpha {d : ℕ} (hd : d ≤ 12) {α : Fin 3 →₀ ℕ} (hα : α 0 + α 1 + α 2 = d) :
    α = alpha d (13 * α 0 + α 1) := by
  have h0 : α 0 ≤ 12 := by omega
  have h1 : α 1 ≤ 12 := by omega
  have e0 : (13 * α 0 + α 1) / 13 = α 0 := by omega
  have e1 : (13 * α 0 + α 1) % 13 = α 1 := by omega
  ext i
  fin_cases i <;> simp [alpha, e0, e1] <;> omega

theorem eval_kpt (W d : ℕ) (hd : d ≤ 12) (G : P3) (hG : G.IsHomogeneous d) :
    eval (kpt W) G = ∑ f ∈ range 169, gc d G f * 2 ^ (W * f) := by
  classical
  rw [eval_eq']
  have hdeg : ∀ α ∈ G.support, α 0 + α 1 + α 2 = d := by
    intro α hα
    have := hG (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  have hprod : ∀ α ∈ G.support, ∏ i, kpt W i ^ α i = (2 : ℤ) ^ (W * (13 * α 0 + α 1)) := by
    intro α _
    simp only [Fin.prod_univ_three, kpt]
    simp
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  rw [Finset.sum_congr rfl (fun α hα => by rw [hprod α hα])]
  have hmaps : ∀ α ∈ G.support, (fun α : Fin 3 →₀ ℕ => 13 * α 0 + α 1) α ∈ range 169 := by
    intro α hα; have := hdeg α hα; simp only [mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro f hf
  have key : ∀ α ∈ G.support, 13 * α 0 + α 1 = f → α = alpha d f ∧ f / 13 + f % 13 ≤ d := by
    intro α hα hφ
    have h := hdeg α hα
    subst hφ
    refine ⟨eq_alpha hd h, ?_⟩
    omega
  by_cases hc : f / 13 + f % 13 ≤ d
  · have hφ : 13 * (alpha d f) 0 + (alpha d f) 1 = f := by simp [alpha]; omega
    rw [Finset.sum_eq_single (alpha d f)]
    · simp only [gc, if_pos hc]
      rw [hφ]
    · intro b hb hne
      simp only [mem_filter] at hb
      exact absurd (key b hb.1 hb.2).1 hne
    · intro hn
      by_cases h0 : G.coeff (alpha d f) = 0
      · simp [gc, hc, h0]
      · exfalso; apply hn
        simp only [mem_filter, mem_support_iff]
        exact ⟨h0, hφ⟩
  · have : (G.support.filter fun α : Fin 3 →₀ ℕ => 13 * α 0 + α 1 = f) = ∅ := by
      ext α; simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact absurd (key α h1 h2).2 hc
      · intro h; simp at h
    rw [this]; simp [gc, hc]

theorem abs_gc_le (d : ℕ) (G : P3) (f : ℕ) : (gc d G f).natAbs ≤ l1 G := by
  classical
  unfold gc
  split_ifs
  · by_cases h : G.coeff (alpha d f) = 0
    · simp [h]
    · exact Finset.single_le_sum (f := fun m => (G.coeff m).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_support_iff.mpr h)
  · simp

theorem leaf_coeff_nonneg (W d : ℕ) (hW : 1 ≤ W) (hd : d ≤ 12) (G : P3) (hG : G.IsHomogeneous d)
    (hl : l1 G < 2 ^ (W - 1))
    (h : ((eval (kpt W) G + (biasN W 169 : ℤ)).toNat &&& biasN W 169) = biasN W 169) :
    ∀ α, 0 ≤ G.coeff α := by
  classical
  have hlt : ∀ f, |gc d G f| < 2 ^ (W - 1) := by
    intro f
    have := abs_gc_le d G f
    have h2 : (gc d G f).natAbs < 2 ^ (W - 1) := lt_of_le_of_lt this hl
    rw [Int.abs_eq_natAbs]; exact_mod_cast h2
  have hy0 : ∀ f, 0 ≤ gc d G f + 2 ^ (W - 1) := by
    intro f; have := hlt f; rw [abs_lt] at this; linarith [this.1]
  let y : ℕ → ℕ := fun f => (gc d G f + 2 ^ (W - 1)).toNat
  have hy : ∀ f, (y f : ℤ) = gc d G f + 2 ^ (W - 1) := fun f => Int.toNat_of_nonneg (hy0 f)
  have hyW : ∀ f, y f < 2 ^ W := by
    intro f
    have := hlt f; rw [abs_lt] at this
    have h3 : (y f : ℤ) < 2 ^ W := by
      rw [hy]
      have : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; linarith [this]
    exact_mod_cast h3
  have hsum : (eval (kpt W) G + (biasN W 169 : ℤ)) = (Sdig W y 169 : ℤ) := by
    rw [eval_kpt W d hd G hG, biasN_eq W 169 hW]
    unfold Sdig
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro f _
    rw [hy]; ring
  have hY : (eval (kpt W) G + (biasN W 169 : ℤ)).toNat = Sdig W y 169 := by
    rw [hsum]; exact Int.toNat_natCast _
  rw [hY] at h
  have hd2 := digits_top W 169 hW y hyW _ rfl h
  intro α
  by_cases hα : G.coeff α = 0
  · simp [hα]
  have hsup : α ∈ G.support := mem_support_iff.mpr hα
  have hdeg : α 0 + α 1 + α 2 = d := by
    have := hG (mem_support_iff.mp hsup)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  have hf : 13 * α 0 + α 1 < 169 := by omega
  have h1 := hd2 _ hf
  have h3 : (2 : ℤ) ^ (W - 1) ≤ y (13 * α 0 + α 1) := by exact_mod_cast h1
  rw [hy] at h3
  have h4 : 0 ≤ gc d G (13 * α 0 + α 1) := by linarith
  have e0 : (13 * α 0 + α 1) / 13 = α 0 := by omega
  have e1 : (13 * α 0 + α 1) % 13 = α 1 := by omega
  have hc : (13 * α 0 + α 1) / 13 + (13 * α 0 + α 1) % 13 ≤ d := by omega
  unfold gc at h4
  rw [if_pos hc, ← eq_alpha hd hdeg] at h4
  exact h4

end Ck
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


/-! # Partial diagonals at a finite placement

Grouping a diagonal along an injection assigns a single label at each site
of its image and a trivial slot elsewhere. Hence the prices of all subsets of
one finite placement can be read from its single normalized spectral point.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

section

open SiteTensor

namespace SiteTensor.Raw

/-- Grouping by an injection produces the common diagonal on its image. -/
theorem ofRaw_group_diagonal_eq_mask {J I : Type} {K : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Field K] (σ : J ↪ I) (S : Finset I)
    (hS : ∀ i, i ∈ S ↔ ∃ j, σ j = i) (α : Type) [Fintype α] :
    ofRaw ((diagonal J K α).group σ) = ofRaw (maskDiagonal K S α) := by
  classical
  let fiber (i : I) (h : i ∈ S) : {j : J // σ j = i} :=
    ⟨((hS i).mp h).choose, ((hS i).mp h).choose_spec⟩
  have unique (i : I) (a b : {j : J // σ j = i}) : a = b :=
    Subtype.ext (σ.injective (a.property.trans b.property.symm))
  let e (i : I) : ((j : {j : J // σ j = i}) → α) ≃ (i ∈ S → α) :=
    { toFun := fun x h ↦ x (fiber i h)
      invFun := fun x j ↦ x ((hS i).mpr ⟨j, j.property⟩)
      left_inv := fun x ↦ funext fun j ↦ congrArg x (unique i _ j)
      right_inv := fun _ ↦ rfl }
  apply ofRaw_eq_iff.mpr (reindex_equivalent e ?_)
  intro x
  simp only [Raw.group, Raw.diagonal, Raw.maskDiagonal, Crossing.basisTensor]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply propext
  constructor
  · intro hx
    funext i hi
    change x i (fiber i hi) = a
    obtain ⟨j, hj⟩ := fiber i hi
    subst i
    exact congrFun hx j
  · intro hx
    funext j
    have hj : σ j ∈ S := (hS _).mpr ⟨j,rfl⟩
    exact (congrArg (x _) (unique _ _ (fiber _ hj))).trans (congrFun (congrFun hx _) hj)

end SiteTensor.Raw

namespace SpectralPlacementPrices

variable {K X : Type*} [Field K] [PseudoMetricSpace X]

theorem diagonal_nonneg (P : SpectralPlacementPrices K X) (S : Finset X) : 0 ≤ P.diagonal S := by
  classical
  by_cases h : S.Nonempty
  · simp only [diagonal, h, ite_true]
    let i : Fin S.card := ⟨0, Finset.card_pos.mpr h⟩
    simpa only [dist_self] using P.dist_le_diagonal
      (fun j : Fin S.card ↦ (S.equivFin.symm j).val) i i
  · simp [diagonal, h]

/-- At an injective placement one point evaluates the prices of all of its
nonempty subsets. -/
theorem exists_point_diagonal_map (P : SpectralPlacementPrices K X) {I : Type}
    [Fintype I] [Nontrivial I] (x : I ↪ X) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop),
      ∃ c : ℝ, 0 ≤ c ∧ ∀ (S : Finset I), S.Nonempty →
        P.diagonal (S.map x) =
          c * Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fin 2))) : ℝ) := by
  classical
  obtain ⟨φ, hφ⟩ := P.normalized x
  let c := P.price (Raw.diagonal I K (Fin 2)) x
  have hc : 0 ≤ c := by
    let i := Classical.arbitrary I
    simpa only [dist_self] using P.dist_le_diagonal x i i
  refine ⟨φ, c, hc, ?_⟩
  intro S hS
  let σ : S ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hs (i : I) : i ∈ S ↔ ∃ j, σ j = i := by
    constructor
    · intro hi
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.property
  have hocc : Finset.univ.image (x ∘ σ) = S.map x := by
    ext y
    simp [σ, Function.comp_def]
  let _ : Nonempty S := hS.to_subtype
  have hd : (Raw.diagonal S K (Fin 2)).coeff ≠ 0 := by
    obtain ⟨s,hs'⟩ := hS
    intro hz
    have he (a : Fin 2) : ((fun _ : S ↦ (0 : Fin 2)) = fun _ ↦ a) ↔ a = 0 :=
      ⟨fun h ↦ (congrFun h ⟨s,hs'⟩).symm, by rintro rfl; rfl⟩
    have h : (Raw.diagonal S K (Fin 2)).coeff (fun _ ↦ (0 : Fin 2)) = 0 :=
      congrFun hz _
    simp [Raw.diagonal, he] at h
  rw [← hocc, ← P.price_binaryDiagonal_eq, P.group, hφ _ ((Raw.group_ne_zero_iff _ _).mpr hd),
    Raw.ofRaw_group_diagonal_eq_mask σ S hs]

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Monotonicity under adjoining sites

To forget some recipients of a common label, locally forget the corresponding
basis indices. The restriction inequality at a point on the larger site set then
compares the two diagonal prices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical

section

open SiteTensor

namespace SpectralPlacementPrices

variable {K : Type*} {X : Type} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)

/-- The price of a binary diagonal is monotone in its finite set of recipients. -/
theorem diagonal_mono : Monotone P.diagonal := by
  intro S T hST
  by_cases he : S = ∅
  · subst S
    rw [P.diagonal_empty]
    exact P.diagonal_nonneg T
  have hS := Finset.nonempty_iff_ne_empty.mpr he
  have hT := hS.mono hST
  cases subsingleton_or_nontrivial T with
  | inl hs =>
    obtain ⟨s, hsS⟩ := hS
    have hTS : T ⊆ S := fun t ht ↦ by
      have hts : t = s := congrArg Subtype.val (Subsingleton.elim (⟨t, ht⟩ : T) ⟨s,hST hsS⟩)
      exact hts.symm ▸ hsS
    rw [Finset.Subset.antisymm hST hTS]
  | inr hnt =>
    let e : T ↪ X := Function.Embedding.subtype _
    let U : Finset T := Finset.univ.filter (fun i ↦ i.val ∈ S)
    have hU : U.Nonempty := by
      obtain ⟨x,hx⟩ := hS
      exact ⟨⟨x,hST hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
    have hUS : U.map e = S := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp hi).2
      · exact fun hx ↦ Finset.mem_map.mpr ⟨⟨x,hST hx⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hx⟩, rfl⟩
    have hUT : (Finset.univ : Finset T).map e = T := by ext; simp [e]
    obtain ⟨φ, c, hc, hm⟩ := P.exists_point_diagonal_map e
    have hle := rawLogPrice_mono φ hc
      (Raw.maskDiagonal_restricts_of_subset (K := K) (Finset.subset_univ U) (Fin 2))
    change c * Real.logb 2 _ ≤ c * Real.logb 2 _ at hle
    rw [← hm U hU, ← hm Finset.univ Finset.univ_nonempty, hUS, hUT] at hle
    exact hle

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Matrix-entry histograms in a power of a restriction

In the `n`th grouped power each local matrix entry appears with an exponent
between `0` and `n`. Grouping by all these exponents simultaneously expresses
the power as a linear combination of restrictions by zero-one matrices.
These matrices and the source tensor are defined over the ground field even
when the original restriction matrices have extension-field entries.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

noncomputable section

variable {I K E : Type*} [Fintype I] [Field K] [Field E]
    {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- One multiplicity for each matrix entry at each site. -/
abbrev RestrictionProfile (A B : I → Type*) (n : ℕ) := (Σ i, B i × A i) → Fin (n + 1)

def localHistogram {n : ℕ} {V : Type*} (w : Fin n → V) (v : V) : Fin (n + 1) :=
  ⟨(Finset.univ.filter (w · = v)).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le Finset.univ (w · = v))⟩

private theorem prod_histogram {V : Type*} [Fintype V] {n : ℕ} (w : Fin n → V) (f : V → E) :
    ∏ v, f v ^ (localHistogram w v : ℕ) = ∏ j, f (w j) := by
  simpa only [localHistogram, Finset.prod_const] using Finset.prod_fiberwise' Finset.univ w f

def profileMatrix (n : ℕ) (p : RestrictionProfile A B n) (i : I)
    (b : Fin n → B i) (a : Fin n → A i) : K :=
  if (localHistogram fun j ↦ (b j, a j)) = fun v ↦ p ⟨i, v⟩ then 1 else 0

/-- A ground tensor obtained by restricting `S^n` with local histogram indicators. -/
def profileRestriction (n : ℕ) (S : (∀ i, A i) → K) (p : RestrictionProfile A B n)
    (b : ∀ i, Fin n → B i) : K :=
  ∑ a, groupedPower n S a * ∏ i, profileMatrix n p i (b i) (a i)

theorem profileRestriction_restricts (n : ℕ) (S : (∀ i, A i) → K) (p : RestrictionProfile A B n) :
    Crossing.IsRestriction (profileRestriction n S p) (groupedPower n S) :=
  ⟨profileMatrix n p, fun _ ↦ rfl⟩

omit [∀ i, Fintype (B i)] in
/-- A power of a restriction multiplies the corresponding local matrix entries
across the copies of each leg. -/
private theorem groupedPower_restrict_eq (n : ℕ) (S : (∀ i, A i) → E)
    (T : (∀ i, B i) → E) (M : ∀ i, B i → A i → E)
    (h : ∀ b, T b = ∑ a, S a * ∏ i, M i (b i) (a i)) (b : ∀ i, Fin n → B i) :
    groupedPower n T b = ∑ a, groupedPower n S a * ∏ i, ∏ j, M i (b i j) (a i j) := by
  unfold groupedPower coordinatePower
  simp_rw [h, Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.piComm (fun (_ : Fin n) i ↦ A i))
  intro a
  rw [Finset.prod_mul_distrib, Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ M i (b i j) (a j i))]
  rfl

/-- A family independent of the extension and restriction matrices spans all
`n`th powers of restrictions over the extension. -/
theorem groupedPower_mem_span_profileRestrictions [Algebra K E] (n : ℕ)
    (S : (∀ i, A i) → K) {T : (∀ i, B i) → E}
    (h : Crossing.IsRestriction T (fun a ↦ algebraMap K E (S a))) :
    groupedPower n T ∈ Submodule.span E (Set.range (fun p : RestrictionProfile A B n ↦
      fun x ↦ algebraMap K E (profileRestriction n S p x))) := by
  classical
  obtain ⟨M, hM⟩ := h
  let w (p : RestrictionProfile A B n) := ∏ i, ∏ v : B i × A i, M i v.1 v.2 ^ (p ⟨i, v⟩ : ℕ)
  apply (Submodule.mem_span_range_iff_exists_fun E).mpr
  refine ⟨w, ?_⟩
  ext b
  rw [groupedPower_restrict_eq n _ T M hM b]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, profileRestriction,
    map_sum, map_mul, map_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let p₀ : RestrictionProfile A B n := fun ⟨i,v⟩ ↦ localHistogram (fun j ↦ (b i j, a i j)) v
  have hind (p : RestrictionProfile A B n) :
      (∏ i, algebraMap K E (profileMatrix n p i (b i) (a i))) = if p = p₀ then 1 else 0 := by
    simp only [profileMatrix, apply_ite, map_one, map_zero, Fintype.prod_boole]
    have heq : (∀ i, (localHistogram fun j ↦ (b i j, a i j)) = fun v ↦ p ⟨i, v⟩) ↔ p = p₀ := by
      constructor
      · intro h
        funext ⟨i,v⟩
        exact (congrFun (h i) v).symm
      · rintro rfl i
        rfl
    simp only [heq]
    split <;> simp_all
  simp only [hind, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hw : w p₀ = ∏ i, ∏ j, M i (b i j) (a i j) :=
    Finset.prod_congr rfl (fun i _ ↦ prod_histogram (fun j ↦ (b i j, a i j)) (fun v ↦ M i v.1 v.2))
  simp only [hw, groupedPower, coordinatePower, map_prod, mul_comm]

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Ground-field spectral values respect geometric border restriction

In a tensor power of fixed format the matrix-entry profiles give polynomially
many restrictions defined over the ground field. Their linear span contains
the powers of all restrictions over the extension field and consequently
of their Zariski closure. Descending span membership and taking powers
bounds the value at each individual spectral point of the ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped NNReal

universe v

variable {I K E : Type*} [Fintype I] [Nonempty I] [Field K] [Field E] [Algebra K E]
    {A B : I → Type v} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

omit [Nonempty I] in
/-- The power of a geometric degeneration of `S` belongs to the ground-field
span of the profile restrictions in every degree. -/
theorem groupedPower_mem_span_of_geometric_restriction (T : (∀ i, B i) → K) (S : (∀ i, A i) → K)
    (hTS : (fun b ↦ algebraMap K E (T b)) ∈ affineZariskiClosure
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))}) (n : ℕ) :
    groupedPower n T ∈ Submodule.span K (Set.range (profileRestriction (B := B) n S)) := by
  classical
  apply mem_span_of_map_mem_span (E := E)
  let U := Submodule.span E (Set.range (fun p : RestrictionProfile A B n ↦
    fun x ↦ algebraMap K E (profileRestriction n S p x)))
  let f (b : ∀ i, Fin n → B i) : MvPolynomial (∀ i, B i) E := ∏ j, MvPolynomial.X (fun i ↦ b i j)
  have hmap : Set.MapsTo (fun Y w ↦ MvPolynomial.eval Y (f w))
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))} (U : Set _) := by
    intro Y hY
    have heval : (fun w ↦ MvPolynomial.eval Y (f w)) = groupedPower n Y := by
      funext w
      simp [f, groupedPower, coordinatePower]
    change (fun w ↦ MvPolynomial.eval Y (f w)) ∈ U
    rw [heval]
    exact groupedPower_mem_span_profileRestrictions n S hY
  have hh := mapsTo_affineZariskiClosure_of_polynomial f hmap hTS
  simpa [affineZariskiClosure_submodule, groupedPower, coordinatePower, f, U] using hh

/-- If a tensor belongs after scalar extension to the Zariski closure of the
sitewise linear restrictions of another tensor, its value at every spectral
point of the ground field is bounded by the value of the source. -/
theorem coeffValue_le_of_geometric_restriction
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))
    (T : (∀ i, B i) → K) (S : (∀ i, A i) → K)
    (hTS : (fun b ↦ algebraMap K E (T b)) ∈ affineZariskiClosure
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))}) :
    coeffValue φ T ≤ coeffValue φ S := by
  classical
  apply nnreal_le_of_pow_le_polynomial_mul_pow (Fintype.card (Σ i, B i × A i))
  intro n _
  have hb (p : RestrictionProfile A B n) :
      coeffValue φ (profileRestriction n S p) ≤ coeffValue φ S ^ n := by
    rw [← coeffValue_groupedPower φ n S]
    exact φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (profileRestriction_restricts n S p))
  have ht := coeffValue_span_le φ (profileRestriction n S)
    (groupedPower_mem_span_of_geometric_restriction T S hTS n) hb
  simpa [RestrictionProfile, coeffValue_groupedPower] using ht

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # The common-label comparison over arbitrary ground fields

The source and target have coefficients obtained by counting compatible labels.
Base change commutes with this presentation, so the degeneration over the
algebraic closure concerns the scalar extensions of the original two tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical

theorem Crossing.map_basisTensor {K E I J : Type*} [CommSemiring K] [CommSemiring E]
    [Fintype I] [Fintype J] {A : I → Type*} (f : K →+* E) (a : J → ∀ i, A i) (x : ∀ i, A i) :
    f (basisTensor (F := K) a x) = basisTensor (F := E) a x := by
  simp [basisTensor]

/-- Over the algebraic closure the base-changed target is in the fixed-format
closure of restrictions of the base-changed source. -/
theorem commonLabel_geometricRestriction (K : Type*) [Field K] (q k m : ℕ) :
    (fun b ↦ algebraMap K (AlgebraicClosure K)
      (Crossing.basisTensor (F := K) (incrementTargetBasis q k m) b)) ∈
      affineZariskiClosure {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K (AlgebraicClosure K)
        (Crossing.basisTensor (F := K)
          (incrementSourceBasis q k m (2 * (k + 1) * (q - 1) + 1)) a))} := by
  simpa only [Crossing.map_basisTensor] using commonLabel_borderRestriction (AlgebraicClosure K) q k m

/-- Comparison at every spectral point of the original field, including all finite fields. -/
theorem commonLabel_value_le (K : Type*) [Field K] (q k m : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} (IncrementSite k m) K → _ → Prop)) :
    SiteTensor.coeffValue φ (Crossing.basisTensor (F := K) (incrementTargetBasis q k m)) ≤
      SiteTensor.coeffValue φ (Crossing.basisTensor (F := K)
        (incrementSourceBasis q k m (2 * (k+1) * (q-1) + 1))) :=
  SiteTensor.coeffValue_le_of_geometric_restriction (E := AlgebraicClosure K) φ _ _
    (commonLabel_geometricRestriction K q k m)

end SpectralBooks
end LinearAlgebra
end OAI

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


/-! # Passing from finite diagonal labels to the one-site increment inequality -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The finite diagonal comparison for labels of size `q` implies the one-site
increment bound. Here `a, az, i, iz` are the prices of `A, A ∪ {z}, I, I ∪ {z}`
respectively. Restricting to `q = 2^n` bounds the logarithmic overhead independently of `n`. -/
theorem priceIncrement_of_finite_diagonal {r : ℕ} (hr : 0 < r) {a az i iz : ℝ}
    (hiz : 0 ≤ iz)
    (hfinite : ∀ q : ℕ, 2 ≤ q →
      (az + i) * Real.logb 2 q ≤ a * Real.logb 2 q +
        iz * Real.logb 2 (2 * r * (q - 1) + 1 : ℕ)) :
    az - a ≤ iz - i := by
  by_contra! h
  have hgap : 0 < az + i - a - iz := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((iz * Real.logb 2 (2 * r : ℕ)) / (az + i - a - iz))
  let n := m + 1
  let q := 2 ^ n
  have hq : 2 ≤ q := by
    dsimp [q, n]
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ m := by positivity
    omega
  have hlogq : Real.logb 2 q = n := by
    simp [q, Nat.cast_pow, Real.logb_pow]
  have hsize : 2 * r * (q - 1) + 1 ≤ 2 * r * q := by
    have heq : q = (q - 1) + 1 := by omega
    conv_rhs => rw [heq, Nat.mul_add, Nat.mul_one]
    omega
  have hlogL : Real.logb 2 (2 * r * (q - 1) + 1 : ℕ) ≤
      Real.logb 2 (2 * r : ℕ) + n := by
    rw [← hlogq, ← Real.logb_mul (by positivity) (by positivity)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast hsize
  have hcomp := (hfinite q hq).trans (add_le_add_right (mul_le_mul_of_nonneg_left hlogL hiz) _)
  rw [hlogq] at hcomp
  have hlarge : iz * Real.logb 2 (2 * r : ℕ) < n * (az + i - a - iz) := by
    exact (div_lt_iff₀ hgap).mp (hm.trans_le (by exact_mod_cast Nat.le_succ m))
  linarith


end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Intersecting submodularity at a spectral placement

The four partial diagonals are evaluated by a single point of the tensor
spectrum on the same placement. We apply the finite common-label degeneration
at that point, eliminate its linear label overhead and telescope.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

section

open SiteTensor

variable {K X : Type*} [Field K] [PseudoMetricSpace X]

/-- In every characteristic, the diagonal prices in a spectral space are
intersecting submodular (Lemma `lem:submod`). -/
theorem SpectralPlacementPrices.intersectingSubmodular
    (P : SpectralPlacementPrices K X) [DecidableEq X] :
    IntersectingSubmodular P.diagonal := by
  classical
  apply intersectingSubmodular_iff_diminishingIncrements.mpr
  intro I A z hI hIA hz
  let k := I.card - 1
  let m := (A \ I).card
  obtain ⟨e, hj, ho, ha, hu⟩ := exists_incrementSite_embedding hI hIA hz
  have hcard := Finset.card_pos.mpr hI
  have hk : k + 1 = I.card := by dsimp [k]; omega
  have hjne : (incrementJointMask k m).Nonempty := ⟨.inl 0, by simp [incrementJointMask]⟩
  have hone : (incrementOldMask k m).Nonempty := ⟨.inl 0, by simp [incrementOldMask]⟩
  have hane : (incrementAuxMask k m).Nonempty := Finset.insert_nonempty _ _
  have hune : (Finset.univ : Finset (IncrementSite k m)).Nonempty := Finset.univ_nonempty
  haveI : Nontrivial (IncrementSite k m) := ⟨⟨.inl 0, .inr none, by simp⟩⟩
  obtain ⟨φ, c, hc, hd⟩ := P.exists_point_diagonal_map e
  apply priceIncrement_of_finite_diagonal hcard (P.diagonal_nonneg _)
  intro q hq
  let L := 2 * (k+1) * (q-1) + 1
  have hqpos : 0 < q := by omega
  have hL : 0 < L := Nat.zero_lt_succ _
  let D (S : Finset (IncrementSite k m)) (n : ℕ) :=
    (φ.val (ofRaw (Raw.maskDiagonal K S (Fin n))) : ℝ)
  have hD (S : Finset (IncrementSite k m)) (hs : S.Nonempty) (n : ℕ) (hn : 0 < n) :
      0 < D S n := by
    let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have h := φ.property.2.2.2.2 _ _
      (show (1 : TensorClass.{0} (IncrementSite k m) K) ≤ ofRaw (Raw.maskDiagonal K S (Fin n)) from
        Raw.one_restricts_of_nonzero _ (Raw.maskDiagonal_ne_zero S hs (Fin n)))
    rw [φ.property.2.1] at h
    exact_mod_cast zero_lt_one.trans_le h
  have comp := commonLabel_value_le K q k m φ
  unfold coeffValue at comp
  rw [ofCoeffs_incrementTargetBasis, ofCoeffs_incrementSourceBasis,
    φ.property.2.2.2.1, φ.property.2.2.2.1] at comp
  have hr : D Finset.univ q * D (incrementJointMask k m) q ≤
      D (incrementOldMask k m) q * D (incrementAuxMask k m) L := by exact_mod_cast comp
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos (hD _ hune q hqpos) (hD _ hjne q hqpos)) hr
  rw [Real.logb_mul (hD _ hune _ hqpos).ne' (hD _ hjne _ hqpos).ne',
    Real.logb_mul (hD _ hone _ hqpos).ne' (hD _ hane _ hL).ne'] at hlog
  have hp (S : Finset (IncrementSite k m)) (hs : S.Nonempty) (n : ℕ) (hn : 0 < n) :
      c * Real.logb 2 (D S n) = P.diagonal (S.map e) * Real.logb 2 n := by
    dsimp only [D]
    rw [maskDiagonal_log_price φ S hs hn, hd S hs, mul_assoc]
  have res := mul_le_mul_of_nonneg_left hlog hc
  rw [mul_add, mul_add, hp _ hune _ hqpos, hp _ hjne _ hqpos, hp _ hone _ hqpos,
    hp _ hane _ hL, hu, hj, ho, ha, ← add_mul] at res
  simpa only [L, hk] using res


end

end SpectralBooks
end LinearAlgebra
end OAI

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


/-! # Specializing the wire triangle to arithmetic-progression support

The square `(i - 2j + k)²` splits into three integer weights, each depending
only on the two edge labels at one site. The local Laurent weights give a
polynomial path on the support of the triangle tensor. Its value at zero
retains exactly the arithmetic progressions, in every characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Polynomial

section

open scoped Classical

/-- For a sum of coordinate basis tensors, locally additive integer weights
with nonnegative total on each term specialize to the terms of total weight zero. -/
theorem basisTensor_zeroWeight_mem_closure (K : Type*) [Field K] [Infinite K]
    {I J : Type*} [Fintype I] [Fintype J] {A : I → Type*} [∀ i, Fintype (A i)]
    (a : J → ∀ i, A i) (w : ∀ i, A i → ℤ) (hw : ∀ j, 0 ≤ ∑ i, w i (a j i)) :
    (fun x ↦ ∑ j, if x = a j ∧ ∑ i, w i (a j i) = 0 then 1 else 0) ∈
      affineZariskiClosure {Y | Crossing.IsRestriction Y (Crossing.basisTensor (F := K) a)} := by
  classical
  let e (j : J) : ℤ := ∑ i, w i (a j i)
  let P (x : ∀ i, A i) : K[X] := ∑ j, if x = a j then X ^ (e j).toNat else 0
  have ht (t : K) (ht : t ≠ 0) : (fun x ↦ (P x).eval t) ∈
      {Y | Crossing.IsRestriction Y (Crossing.basisTensor (F := K) a)} := by
    apply (Crossing.restriction_basisTensor_iff _ _).mpr
    refine ⟨fun i b c ↦ if b = c then t ^ w i c else 0, fun x ↦ ?_⟩
    simp only [P, Polynomial.eval_finsetSum, Fintype.prod_ite_zero]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : x = a j
    · subst x
      simp only [ite_true, eval_X_pow, ← zpow_natCast, e, Int.toNat_of_nonneg (hw j)]
      rw [ite_cond_eq_true _ _ (propext ⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩)]
      exact Finset.induction_on (motive := fun s ↦ t ^ (∑ i ∈ s, w i (a j i)) =
        ∏ i ∈ s, t ^ w i (a j i)) Finset.univ (by simp) (fun i s hi ih ↦ by
          simp [hi, zpow_add₀ ht, ih])
    · simp [h, ← funext_iff]
  have hzero (x : ∀ i, A i) : (P x).eval 0 =
      ∑ j, if x = a j ∧ ∑ i, w i (a j i) = 0 then 1 else 0 := by
    simp only [P, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hx : x = a j
    · by_cases he : e j = 0
      · have he' : ∑ i, w i (a j i) = 0 := he
        simp [hx, he, he']
      · have hpos : (e j).toNat ≠ 0 := by have hh := hw j; change 0 ≤ e j at hh; omega
        simp [hx, zero_pow hpos, ← show e j = ∑ i, w i (a j i) from rfl, he]
    · simp [hx]
  rw [← funext hzero]
  exact polynomialCurve_zero_mem_affineZariskiClosure P ht

/-- The three weights sum to a square on every term of the triangle tensor. -/
private def triangleAPWeight (q : ℕ) : Fin 3 → Fin q × Fin q → ℤ :=
  ![fun x ↦ ((x.1.val : ℤ) - 2 * x.2.val) ^ 2,
    fun x ↦ (x.2.val : ℤ) ^ 2 - 4 * x.1.val * x.2.val,
    fun x ↦ 2 * (x.1.val : ℤ) * x.2.val]

private theorem triangleAPWeight_sum {q : ℕ} (s : Fin q × Fin q × Fin q) :
    ∑ i, triangleAPWeight q i (triangleWireTerm q s i) =
      ((s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val) ^ 2 := by
  rw [Fin.sum_univ_three]
  change ((s.1.val : ℤ) - 2 * s.2.1.val) ^ 2 +
    ((s.2.2.val : ℤ) ^ 2 - 4 * s.2.1.val * s.2.2.val) +
    2 * (s.2.2.val : ℤ) * s.1.val = _
  ring

/-- The AP tensor belongs to the restriction closure of the wire triangle. -/
theorem triangleAPTensor_mem_restrictionClosure (K : Type*) [Field K] [Infinite K] (q : ℕ) :
    triangleAPTensor K q ∈ affineZariskiClosure {Y | Crossing.IsRestriction Y
      (Crossing.basisTensor (F := K) (triangleWireTerm q))} := by
  have h := basisTensor_zeroWeight_mem_closure K (triangleWireTerm q) (triangleAPWeight q)
    (fun j ↦ triangleAPWeight_sum j ▸ sq_nonneg _)
  convert h using 1
  funext x
  simp [triangleAPTensor, triangleAPWeight_sum]

/-- This comparison is valid for every spectral point of the original field,
including finite fields, by descent from the algebraic closure. -/
theorem triangleAPTensor_value_le_wire (K : Type*) [Field K] (q : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} (Fin 3) K → _ → Prop)) :
    SiteTensor.coeffValue φ (triangleAPTensor K q) ≤ SiteTensor.coeffValue φ
      (Crossing.basisTensor (F := K) (triangleWireTerm q)) := by
  apply SiteTensor.coeffValue_le_of_geometric_restriction (E := AlgebraicClosure K)
  have ht : (fun b ↦ algebraMap K (AlgebraicClosure K) (triangleAPTensor K q b)) =
      triangleAPTensor (AlgebraicClosure K) q := by
    funext b
    simp [triangleAPTensor]
  have hs : (fun b ↦ algebraMap K (AlgebraicClosure K) (Crossing.basisTensor (triangleWireTerm q) b)) =
      Crossing.basisTensor (F := AlgebraicClosure K) (triangleWireTerm q) := by
    funext b
    simp [Crossing.basisTensor]
  rw [ht, hs]
  exact triangleAPTensor_mem_restrictionClosure (AlgebraicClosure K) q

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # The comparison between the triangle of wires and the common pair of labels -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor


/-- Each ground-field spectral point values the common pair of labels at most
as highly as the three wires of twice the label dimension. -/
theorem triangleDiagonal_value_le (K : Type*) [Field K] (r : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop)) :
    coeffValue φ (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ≤
      coeffValue φ (Crossing.basisTensor (F := K) (triangleWireTerm (2*r))) :=
  (φ.2.2.2.2.2 _ _ (show ofCoeffs (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ≤
    ofCoeffs (triangleAPTensor K (2*r)) from diagonal_restricts_triangleAPTensor K r)).trans
    (triangleAPTensor_value_le_wire K (2*r) φ)

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # The height and radical tests for rectangular matrix multiplication

The load at a site is the sum of its incident logarithmic wire dimensions.
This file proves the equivalence of the two numerical tests in the rectangular
rank theorem, including the cases of zero loads and saturated flattenings.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped BigOperators Topology
noncomputable section

/-- The three site loads for the cyclically ordered wires. -/
def loads (w12 w23 w31 : ℝ) : Fin 3 → ℝ := ![w31 + w12, w12 + w23, w23 + w31]


/-- The flattening and radical inequalities of the rectangular rank theorem. -/
def RadicalTest (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  (∀ i, m i ≤ L) ∧ L ≤ ∑ i, Real.sqrt (L ^ 2 - m i ^ 2)

















end

end SpectralBooks
end LinearAlgebra
end OAI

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


/-! # Cycling the marked indices in a relocation tree

In each round of the many-index relocation argument all marked coordinates are
split once. The ideal table and its threshold at a node depend on its finite
branch history. Thus the finitely many wire-ratio estimates needed for a fixed
schedule can be made simultaneous before selecting an actual branch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter

namespace ManyRelocation

/-- A fixed order of marks, repeated once per round. -/
def rounds (r : ℕ) : ℕ → List (Fin r)
  | 0 => []
  | n + 1 => List.finRange r ++ rounds r n

@[simp] theorem count_rounds {r : ℕ} (j : Fin r) (n : ℕ) : (rounds r n).count j = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rounds, ih, Nat.add_comm]

@[simp] theorem length_rounds (r n : ℕ) : (rounds r n).length = r * n := by
  induction n with
  | zero => simp [rounds]
  | succ n ih => simp [rounds, ih, Nat.mul_succ, Nat.add_comm]

variable {ι T : Type*} (child : T → ι → Bool → T)

/-- The leaf tables reached after splitting a specified list of coordinates. -/
def Reaches : List ι → T → T → Prop
  | [], N, M => N = M
  | i :: rest, N, M => ∃ b, Reaches rest (child N i b) M

/-- A side condition holds at every internal node of the prescribed finite tree. -/
def AtEveryNode (ok : T → ι → Prop) : List ι → T → Prop
  | [], _ => True
  | i :: rest, N => ok N i ∧ ∀ b, AtEveryNode ok rest (child N i b)

/-- All internal nodes can use the same sufficiently large tensor power, even
when their individual dimension thresholds depend on the history of splits. -/
theorem eventually_atEveryNode {I : Type*} {l : Filter I} (ok : I → T → ι → Prop)
    (inv : T → Prop) (pres : ∀ N i b, inv N → inv (child N i b))
    (h : ∀ N i, inv N → ∀ᶠ n in l, ok n N i) (sites : List ι) (N : T) (hN : inv N) :
    ∀ᶠ n in l, AtEveryNode child (ok n) sites N := by
  induction sites generalizing N with
  | nil => exact .of_forall fun _ => trivial
  | cons i rest ih =>
    filter_upwards [h N i hN, ih (child N i false) (pres N i false hN),
        ih (child N i true) (pres N i true hN)] with n hroot hleft hright
    exact ⟨hroot, fun b => by cases b <;> assumption⟩

/-- Each split halves the range on its own coordinate and never increases the
range along other coordinates. -/
theorem width_at_leaf [DecidableEq ι] (width : T → ι → ℝ)
    (hsplit : ∀ N i b, width (child N i b) i ≤ width N i / 2)
    (hother : ∀ N i j b, j ≠ i → width (child N i b) j ≤ width N j)
    {sites : List ι} {N M : T} (h : Reaches child sites N M) (j : ι) :
    width M j ≤ width N j / 2 ^ sites.count j := by
  induction sites generalizing N with
  | nil => cases h; simp
  | cons i rest ih =>
    obtain ⟨b, h⟩ := h
    refine (ih h).trans ?_
    by_cases hij : j = i
    · subst j
      simp only [List.count_cons_self, pow_succ]
      rw [mul_comm ((2 : ℝ) ^ _), ← div_div]
      exact div_le_div_of_nonneg_right (hsplit N i b) (by positivity)
    · simp only [List.count_cons_of_ne (Ne.symm hij)]
      exact div_le_div_of_nonneg_right (hother N i j b hij) (by positivity)

theorem le_of_reaches [Preorder T] (parent : ∀ N i b, child N i b ≤ N)
    {sites : List ι} {N M : T} (h : Reaches child sites N M) : M ≤ N := by
  induction sites generalizing N with
  | nil => cases h; rfl
  | cons i rest ih =>
    obtain ⟨b, hb⟩ := h
    exact (ih hb).trans (parent N i b)

/-- Select a surviving actual tensor at every split. The error in the lower
bound on the interior value and the upper bound on endpoint values both grow
by at most one step tolerance per level. -/
theorem selectedLeaf {X : Type*} (inside : X → ℝ) (bounded : X → T → ℝ → Prop)
    (ok : T → ι → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (step : ∀ x N i σ, ok N i → 0 ≤ σ → bounded x N σ →
      ∃ y b, inside x ≤ inside y + ε ∧ bounded y (child N i b) (σ + ε))
    (sites : List ι) (N : T) (x : X) {σ : ℝ} (hσ : 0 ≤ σ) (hx : bounded x N σ)
    (hcheck : AtEveryNode child ok sites N) :
    ∃ y M, Reaches child sites N M ∧ inside x ≤ inside y + sites.length * ε ∧
      bounded y M (σ + sites.length * ε) := by
  induction sites generalizing N x σ with
  | nil => exact ⟨x, N, rfl, by simp, by simpa using hx⟩
  | cons i rest ih =>
    obtain ⟨y, b, hxy, hy⟩ := step x N i σ hcheck.1 hσ hx
    obtain ⟨z, M, hpath, hyz, hz⟩ := ih (child N i b) y (add_nonneg hσ hε) hy (hcheck.2 b)
    refine ⟨z, M, ⟨b, hpath⟩, ?_, ?_⟩
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · convert hz using 1
      simp [add_mul]
      ring

end ManyRelocation

end SpectralBooks
end LinearAlgebra
end OAI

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


/-! # From finite exterior splits to a coupled relocation inequality

The number of rounds is fixed before taking large tensor powers. At each
coordinate its original transport bound controls every midpoint in the finite
tree. A selected path accumulates at most one slack per level, independently
for the interior and endpoint estimates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology
namespace CubeTable

variable {r : ℕ}

/-- Gap ranges contained in the prescribed wire-price bounds for every mark. -/
def AdmissibleGaps (g : Fin r → ℝ) (N : CubeTable r) : Prop :=
  ∀ i, -g i ≤ lower N i ∧ upper N i ≤ g i

theorem admissibleGaps_of_transport {g : Fin r → ℝ} {N : CubeTable r}
    (h : ∀ i x, |gap N i x| ≤ g i) : AdmissibleGaps g N :=
  fun i => ⟨lower_ge_of_forall _ _ (fun x => (abs_le.mp (h i x)).1),
    upper_le_of_forall _ _ (fun x => (abs_le.mp (h i x)).2)⟩

theorem AdmissibleGaps.child {g : Fin r → ℝ} {N : CubeTable r} (h : AdmissibleGaps g N)
    (i : Fin r) (b : Bool) : AdmissibleGaps g (child N i b) :=
  fun j => ⟨(h j).1.trans (lower_le_child N i j b), (upper_child_le N i j b).trans (h j).2⟩

theorem AdmissibleGaps.abs_midpoint_le {g : Fin r → ℝ} {N : CubeTable r}
    (h : AdmissibleGaps g N) (i : Fin r) : |midpoint N i| ≤ g i :=
  abs_le.mpr ⟨(h i).1.trans (midpoint_mem N i).1, (midpoint_mem N i).2.trans (h i).2⟩

/-- One-sided endpoint comparison of an actual node and its ideal table. -/
def EndpointBound (actual table : CubeTable r) (slack : ℝ) : Prop :=
  ∀ x, actual x ≤ table x + slack

/-- One geometric split selects a child whose interior price pays at most the
split error, including the cost of summing, and whose endpoint bounds pay at
most that error on top of their existing slack. -/
def SelectedSplit {X : Type*} (endpoint : X → CubeTable r) (inside : X → ℝ)
    (ε : ℝ) (N : CubeTable r) (i : Fin r) : Prop :=
  ∀ x σ, 0 ≤ σ → EndpointBound (endpoint x) N σ →
    ∃ y b, inside x ≤ inside y + ε ∧ EndpointBound (endpoint y) (child N i b) (σ + ε)

/-- Eliminate fixed-depth and power-normalization errors. The leaf functional
may be any endpoint estimate whose excess over `B` is bounded by the maximal
coordinate variation times `K`. In the coupling application `K = 2r`. -/
theorem root_le_of_selected_splits {X : ℕ → Type*} (endpoint : ∀ n, X n → CubeTable r)
    (inside : ∀ n, X n → ℝ) (root : ∀ n, X n) (M : CubeTable r) (g : Fin r → ℝ)
    {d B K : ℝ} (hM : AdmissibleGaps g M)
    (hroot : ∀ᶠ n : ℕ in atTop, d ≤ inside n (root n) ∧ endpoint n (root n) ≤ M)
    (step : ∀ ε > 0, ∀ N i, |midpoint N i| ≤ g i →
      ∀ᶠ n : ℕ in atTop, SelectedSplit (endpoint n) (inside n) ε N i)
    (leaf : ∀ᶠ n : ℕ in atTop, ∀ (y : X n) (N : CubeTable r) (σ ω : ℝ),
      N ≤ M → 0 ≤ ω → (∀ i, width N i ≤ ω) → EndpointBound (endpoint n y) N σ →
        inside n y ≤ B + K * ω + σ) : d ≤ B := by
  let W := ∑ i : Fin r, |width M i|
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hw (i : Fin r) : width M i ≤ W :=
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (width M j)) (Finset.mem_univ i))
  apply relocation_width_limit (w := K * W)
  intro a
  let sites := ManyRelocation.rounds r a
  have he (ε : ℝ) (hε : 0 < ε) :
      d ≤ (B + K * W / 2 ^ a) + (2 * sites.length) * ε := by
    have hcheck := ManyRelocation.eventually_atEveryNode child
      (fun n => SelectedSplit (endpoint n) (inside n) ε) (AdmissibleGaps g)
      (fun _ i b h => h.child i b) (fun N i h => step ε hε N i (h.abs_midpoint_le i)) sites M hM
    obtain ⟨n, ⟨⟨hd, hR⟩, htree⟩, hleaf⟩ := ((hroot.and hcheck).and leaf).exists
    have hentry : EndpointBound (endpoint n (root n)) M 0 := fun x => by simpa using hR x
    obtain ⟨y, N, path, interior, bound⟩ := ManyRelocation.selectedLeaf child (inside n)
      (fun x => EndpointBound (endpoint n x)) _ hε.le
      (fun x N i σ ok hs hx => ok x σ hs hx) sites M (root n) le_rfl hentry htree
    have hNM := ManyRelocation.le_of_reaches child child_le path
    have hsmall (i : Fin r) : width N i ≤ W / 2 ^ a := by
      have h := ManyRelocation.width_at_leaf child width width_child
        (fun N j k b _ => width_child_le N j k b) path i
      simp only [sites, ManyRelocation.count_rounds] at h
      exact h.trans (div_le_div_of_nonneg_right (hw i) (by positivity))
    have hprice := hleaf y N _ (W / 2 ^ a) hNM (by positivity) hsmall bound
    simp only [zero_add] at interior bound hprice
    rw [← mul_div_assoc] at hprice
    linarith
  have hzero : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := (hzero.const_mul (2 * (sites.length : ℝ))).const_add (B + K * W / 2 ^ a)
  apply ge_of_tendsto' (by simpa using hlim)
  exact fun k => he _ (by positivity)

theorem IsCoupling.cost_le_of_endpointBound {π N M : CubeTable r} {t : Fin r → ℝ} {σ : ℝ}
    (hπ : IsCoupling π t) (h : EndpointBound N M σ) : cost π N ≤ cost π M + σ := by
  calc
    _ ≤ ∑ x, π x * (M x + σ) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hπ.nonneg x)
    _ = _ := by simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ.total, cost]

/-- Independent relocation at each actual node, together with the exterior split
at every admissible midpoint, gives the root bound for every coupling of the
prescribed marginals. -/
theorem manySiteCoupledRelocation {X : ℕ → Type*} (endpoint : ∀ n, X n → CubeTable r)
    (inside : ∀ n, X n → ℝ) (root : ∀ n, X n) (M : CubeTable r) (g : Fin r → ℝ)
    {d : ℝ} (hM : AdmissibleGaps g M) {t : Fin r → ℝ} (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hroot : ∀ᶠ n : ℕ in atTop, d ≤ inside n (root n) ∧ endpoint n (root n) ≤ M)
    (step : ∀ ε > 0, ∀ N i, |midpoint N i| ≤ g i →
      ∀ᶠ n : ℕ in atTop, SelectedSplit (endpoint n) (inside n) ε N i)
    (hind : ∀ᶠ n : ℕ in atTop, ∀ y, inside n y ≤ cost (independent t) (endpoint n y))
    (π : CubeTable r) (hπ : IsCoupling π t) : d ≤ cost π M := by
  apply root_le_of_selected_splits endpoint inside root M g (K := 2 * r) hM hroot step
  filter_upwards [hind] with n hn
  intro y N σ ω hN hω hw hB
  have hprod := independent_isCoupling ht
  linarith [hn y, hprod.cost_le_of_endpointBound hB,
    cost_le_cost_of_width hprod hπ N hω hw, cost_mono hπ hN]

/-- All coordinates use the same Bernoulli outcome, including the case of no marks. -/
noncomputable def synchronized (r : ℕ) (t : ℝ) : CubeTable r := fun x =>
  (if (fun _ => false) = x then 1-t else 0) + (if (fun _ => true) = x then t else 0)

theorem synchronized_isCoupling {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    IsCoupling (synchronized r t) (fun _ => t) := by
  constructor
  · intro x
    unfold synchronized
    split_ifs <;> linarith [ht.1, ht.2]
  · simp [synchronized, Finset.sum_add_distrib]
  · intro i
    have hm (x : Fin r → Bool) : (if x i then synchronized r t x else 0) =
        if (fun _ => true) = x then t else 0 := by
      by_cases h0 : (fun _ => false) = x
      · subst x
        have hne : (fun _ : Fin r => true) ≠ (fun _ => false) :=
          fun h => Bool.noConfusion (congrFun h i)
        simp [hne]
      by_cases h1 : (fun _ => true) = x
      · subst x
        simp [synchronized, h0]
      simp [synchronized, h0, h1]
    simp [hm]

theorem cost_synchronized (t : ℝ) (M : CubeTable r) :
    cost (synchronized r t) M = (1-t) * M (fun _ => false) + t * M (fun _ => true) := by
  simp [cost, synchronized, add_mul, Finset.sum_add_distrib, ite_mul]

/-- The corresponding bound along synchronized geodesics. -/
theorem synchronized_of_forall_couplings {d t : ℝ} {M : CubeTable r}
    (ht : t ∈ Set.Icc 0 1)
    (h : ∀ π : CubeTable r, IsCoupling π (fun _ => t) → d ≤ cost π M) :
    d ≤ (1-t) * M (fun _ => false) + t * M (fun _ => true) := by
  simpa only [cost_synchronized] using h _ (synchronized_isCoupling ht)

end CubeTable

end SpectralBooks
end LinearAlgebra
end OAI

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


/-! # Adjacent exterior dimensions

Choosing the integer degree nearest from below to `(Q+1)/(1+Q^s)`, with
the top endpoint clamped to `Q-1`, controls both successive binomial ratios.
The resulting bounds are uniform in the prescribed exponent `s ∈ [-1,1]`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real

private theorem interior_floor {Q : ℕ} (hQ : 2 ≤ Q) {x : ℝ} (h₁ : 1 ≤ x) (h₂ : x ≤ Q) :
    ∃ b : ℕ, b + 2 ≤ Q ∧ (b : ℝ) + 1 ≤ x ∧ x ≤ (b : ℝ) + 2 := by
  by_cases htop : ⌊x⌋₊ < Q
  · have hb := (Nat.one_le_floor_iff x).mpr h₁
    obtain ⟨b, hb'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ⌊x⌋₊ ≠ 0)
    refine ⟨b, by omega, ?_, ?_⟩
    · simpa [hb'] using Nat.floor_le (by linarith : 0 ≤ x)
    · have := Nat.lt_floor_add_one x
      rw [hb', Nat.cast_succ] at this
      linarith
  · have hb : Q - 2 + 2 = Q := by omega
    refine ⟨Q - 2, hb.le, ?_, ?_⟩
    · have hx := Nat.floor_le (by linarith : 0 ≤ x)
      have h : Q ≤ ⌊x⌋₊ := by omega
      have : (Q : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h
      rw [Nat.cast_sub hQ]
      push_cast
      linarith
    · rw [Nat.cast_sub hQ]
      push_cast
      linarith

private theorem choose_adjacent {Q : ℕ} (b : ℕ) (hb : b + 1 ≤ Q) :
    (Q.choose (b + 1) : ℝ) / Q.choose b = ((Q : ℝ) - b) / ((b : ℝ) + 1) := by
  have hc : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos (by omega : b ≤ Q)
  apply (div_eq_div_iff hc.ne' (by positivity)).mpr
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq Q b)
  push_cast [Nat.cast_sub (by omega : b ≤ Q)] at h
  linarith only [h]

/-- The logarithmic forms of `H₊/H = Q^(s+o(1))` and `H₋/H = Q^(-s+o(1))`.
The three degrees are `b`, `b+1`, and `b+2`, with the central degree `b+1`.
Both upper bounds are exact, and both lower bounds have additive error two. -/
theorem relocation_level_bounds {Q : ℕ} (hQ : 2 ≤ Q) {s : ℝ} (hs : s ∈ Set.Icc (-1) 1) :
    ∃ b : ℕ, b + 2 ≤ Q ∧
      logb 2 (Q.choose (b + 2)) - logb 2 (Q.choose (b + 1)) ∈
        Set.Icc (s * logb 2 Q - 2) (s * logb 2 Q) ∧
      logb 2 (Q.choose b) - logb 2 (Q.choose (b + 1)) ∈
        Set.Icc (-(s * logb 2 Q) - 2) (-(s * logb 2 Q)) := by
  have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ₀ : (0 : ℝ) < Q := by linarith
  let r := (Q : ℝ) ^ s
  have hr : 0 < r := Real.rpow_pos_of_pos hQ₀ _
  have hr₁ : (Q : ℝ)⁻¹ ≤ r := by
    simpa [r, Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Q) hs.1
  have hr₂ : r ≤ Q := by
    simpa [r, Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Q) hs.2
  have hQr : 1 ≤ (Q : ℝ) * r := by simpa [mul_comm] using (inv_le_iff_one_le_mul₀ hQ₀).mp hr₁
  have hden : 0 < 1 + r := by linarith
  obtain ⟨b, hb, hbx, hxb⟩ := interior_floor hQ
    ((le_div_iff₀ hden).mpr (by linarith : 1 * (1 + r) ≤ (Q : ℝ) + 1))
    ((div_le_iff₀ hden).mpr (by linarith))
  have hbx' := (le_div_iff₀ hden).mp hbx
  have hxb' := (div_le_iff₀ hden).mp hxb
  let A := (Q : ℝ) - b - 1
  let B := (b : ℝ) + 1
  have hA : 1 ≤ A := by
    have : (b : ℝ) + 2 ≤ Q := by exact_mod_cast hb
    dsimp [A]
    linarith
  have hB : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) b]
  let p := A / (B + 1)
  let m := B / (A + 1)
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  have hm : 0 < m := div_pos (by linarith) (by linarith)
  have hPu : p ≤ r := by
    apply (div_le_iff₀ (by linarith : 0 < B + 1)).mpr
    dsimp [A, B]
    linarith only [hxb']
  have hMu : m ≤ r⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by linarith : 0 < A + 1) hr]
    dsimp [A, B]
    linarith only [hbx']
  have hprod : 1 / 4 ≤ p * m := by
    dsimp [p, m]
    rw [div_mul_div_comm]
    apply (le_div_iff₀ (mul_pos (by linarith) (by linarith))).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
  have hlprod := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 4) hprod
  have hlog : logb 2 (1 / 4) = -2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlog, Real.logb_mul hp.ne' hm.ne'] at hlprod
  have hpl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hp hPu
  have hml := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hm hMu
  have hlr : logb 2 r = s * logb 2 Q := Real.logb_rpow_eq_mul_logb_of_pos hQ₀
  rw [hlr] at hpl
  rw [Real.logb_inv, hlr] at hml
  have hc (k : ℕ) (hk : k ≤ Q) : (0 : ℝ) < Q.choose k := by exact_mod_cast Nat.choose_pos hk
  have hp' : (Q.choose (b+2) : ℝ) / Q.choose (b+1) = p := by
    convert choose_adjacent (b + 1) hb using 1
    dsimp [p, A, B]
    push_cast
    ring
  have hm' : (Q.choose b : ℝ) / Q.choose (b+1) = m := by
    rw [← inv_div, choose_adjacent b (by omega), inv_div]
    dsimp [m, A, B]
    ring
  refine ⟨b, hb, ?_, ?_⟩
  · rw [← Real.logb_div (hc _ hb).ne' (hc _ (by omega)).ne', hp']
    exact ⟨by linarith, hpl⟩
  · rw [← Real.logb_div (hc _ (by omega)).ne' (hc _ (by omega)).ne', hm']
    exact ⟨by linarith, hml⟩

/-- A dyadic dimension realizes any threshold in the interval of permitted
logarithmic price slopes, including the zero-cost case. -/
theorem relocation_level_bounds_for_threshold {n : ℕ} (hn : 0 < n) {t c : ℝ}
    (ht : 0 ≤ t) (hc : |c| ≤ n * t) :
    ∃ b : ℕ, b + 2 ≤ 2^n ∧
      t * (logb 2 ((2^n : ℕ).choose (b + 2)) - logb 2 ((2^n : ℕ).choose (b + 1))) ≤ c ∧
      t * (logb 2 ((2^n : ℕ).choose b) - logb 2 ((2^n : ℕ).choose (b + 1))) ≤ -c := by
  have hQ : 2 ≤ (2 : ℕ)^n := Nat.le_pow hn
  have hlog : logb 2 ((2^n : ℕ) : ℝ) = n := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  obtain ⟨s, hs, hcs⟩ : ∃ s ∈ Set.Icc (-1 : ℝ) 1, t * (s * n) = c := by
    rcases ht.eq_or_lt with rfl | ht'
    · have hc' : c = 0 := by simpa using hc
      exact ⟨0, by constructor <;> norm_num, by simp [hc']⟩
    have hnt : 0 < (n : ℝ) * t := by positivity
    refine ⟨c / (n * t), ⟨(le_div_iff₀ hnt).mpr ?_, (div_le_iff₀ hnt).mpr ?_⟩, ?_⟩
    · linarith [(abs_le.mp hc).1]
    · linarith [(abs_le.mp hc).2]
    · field_simp
  obtain ⟨b, hb, hp, hm⟩ := relocation_level_bounds hQ hs
  rw [hlog] at hp hm
  refine ⟨b, hb, (mul_le_mul_of_nonneg_left hp.2 ht).trans_eq hcs, ?_⟩
  exact (mul_le_mul_of_nonneg_left hm.2 ht).trans_eq (by rw [mul_neg, hcs])

open Filter
open scoped Topology

private theorem ratio_slope_limit {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, f n ∈ Set.Icc (n * a - 2) (n * a)) :
    Tendsto (fun n : ℕ ↦ f n / n) atTop (𝓝 a) := by
  have hl : Tendsto (fun n : ℕ ↦ a - 2 / (n : ℝ)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0, h] with n hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    apply (le_div_iff₀ hn').mpr
    rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith only [h.1]
  · filter_upwards [eventually_gt_atTop 0, h] with n hn h
    exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (by linarith only [h.2])

/-- Choosing adjacent degrees at every tensor power realizes the two
opposite slopes in the limit, after division by the power. -/
theorem relocation_level_limits {q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : s ∈ Set.Icc (-1) 1) :
    ∃ b : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, b n + 2 ≤ q^n) ∧
      Tendsto (fun n : ℕ ↦ (logb 2 ((q^n).choose (b n + 2)) -
        logb 2 ((q^n).choose (b n + 1))) / n) atTop (𝓝 (logb 2 q * s)) ∧
      Tendsto (fun n : ℕ ↦ (logb 2 ((q^n).choose (b n)) -
        logb 2 ((q^n).choose (b n + 1))) / n) atTop (𝓝 (-(logb 2 q * s))) := by
  classical
  choose f hf using fun (n : ℕ) (hn : 0 < n) ↦ relocation_level_bounds (hq.trans (Nat.le_pow hn)) hs
  let b (n : ℕ) := if hn : 0 < n then f n hn else 0
  refine ⟨b, ?_, ratio_slope_limit ?_, ratio_slope_limit ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simpa [b, hn] using (hf n hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h := (hf n hn).2.1
    rw [Nat.cast_pow, Real.logb_pow] at h
    simpa [b, hn, mul_comm, mul_left_comm, mul_assoc] using h
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h := (hf n hn).2.2
    rw [Nat.cast_pow, Real.logb_pow] at h
    simpa [b, hn, mul_comm, mul_left_comm, mul_assoc] using h

end SpectralBooks
end LinearAlgebra
end OAI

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


/-! # Limiting the two exterior relocation bounds

The adjacent exterior levels contribute opposite slopes to the normalized
log prices of the creation-first and contraction-first restrictions. With the
slope chosen from the endpoint prices, the two limits agree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Real
open scoped Topology

/-- Divide the ordinary two-summand bound by the power and pass to its limit.
Here `plus` and `minus` are the base-two logs of the two adjacent level ratios. -/
theorem relocation_le_of_ratio_limits {wA wB wC u d c slope : ℝ}
    (plus minus : ℕ → ℝ)
    (hplus : Tendsto (fun n : ℕ ↦ plus n / n) atTop (𝓝 slope))
    (hminus : Tendsto (fun n : ℕ ↦ minus n / n) atTop (𝓝 (-slope)))
    (hbound : ∀ᶠ n : ℕ in atTop, (n : ℝ) * wC ≤ c +
      max (n * wB + ((1 - u) * d) * plus n) (n * wA + (u * d) * minus n)) :
    wC ≤ max (wB + ((1 - u) * d) * slope) (wA + (u * d) * (-slope)) := by
  have hl := (tendsto_const_div_atTop_nhds_zero_nat c).add <|
    ((hplus.const_mul ((1 - u) * d)).const_add wB).max
      ((hminus.const_mul (u * d)).const_add wA)
  rw [zero_add] at hl
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_gt_atTop 0, hbound] with n hn h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change wC ≤ c / n + max (wB + ((1 - u) * d) * (plus n / n)) (wA + (u * d) * (minus n / n))
  apply (mul_le_mul_iff_of_pos_right hn').mp
  rw [add_mul, max_mul_of_nonneg _ _ hn'.le]
  convert h using 1 <;> first | rfl | field_simp

/-- A price difference of at most `d * logb 2 q` is realized by a slope
`logb 2 q * s` with `s ∈ [-1,1]`. Using these levels makes both branches
converge to the linear interpolation of the endpoint prices. -/
theorem relocation_le_of_two_bounds {wA wB wC u d c : ℝ} {q : ℕ}
    (hd : 0 < d) (hq : 2 ≤ q)
    (hmove : |wA - wB| ≤ d * logb 2 q)
    (hbranches : ∀ s : ℝ, s ∈ Set.Icc (-1) 1 → ∃ plus minus : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ plus n / n) atTop (𝓝 (logb 2 q * s)) ∧
      Tendsto (fun n : ℕ ↦ minus n / n) atTop (𝓝 (-(logb 2 q * s))) ∧
      ∀ᶠ n : ℕ in atTop, (n : ℝ) * wC ≤ c +
        max (n * wB + ((1 - u) * d) * plus n) (n * wA + (u * d) * minus n)) :
    wC ≤ (1 - u) * wA + u * wB := by
  have hlog : 0 < logb 2 q := Real.logb_pos (by norm_num) (by exact_mod_cast lt_of_lt_of_le Nat.one_lt_two hq)
  have hden := mul_pos hd hlog
  let s := (wA - wB) / (d * logb 2 q)
  have hs : s ∈ Set.Icc (-1) 1 := by
    have h := abs_le.mp hmove
    exact ⟨(le_div_iff₀ hden).mpr (by linarith), (div_le_iff₀ hden).mpr (by linarith)⟩
  obtain ⟨plus, minus, hplus, hminus, h⟩ := hbranches s hs
  have hbal : d * logb 2 q * s = wA - wB := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hden.ne'
  apply (relocation_le_of_ratio_limits plus minus hplus hminus h).trans
  apply max_le <;> linarith only [hbal, congrArg (u * ·) hbal]

end SpectralBooks
end LinearAlgebra
end OAI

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


/-! # Independent endpoint choices in placement interpolation

Successive one-index relocation gives the product-law bound for any finite
set of marked indices. The other indices retain their original placements.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset Function

/-- The two-coordinate product law as the four entries of an endpoint table.
The first coordinate indexes rows and the second indexes columns. -/
theorem independent_relocation_two {X Y : Type*} (H : X → Y → ℝ)
    (a b z : X) (c d w : Y) {t u : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hrow : ∀ y, H z y ≤ (1 - t) * H a y + t * H b y)
    (hcol : ∀ x, H x w ≤ (1 - u) * H x c + u * H x d) :
    H z w ≤ (1 - t) * (1 - u) * H a c + (1 - t) * u * H a d +
      t * (1 - u) * H b c + t * u * H b d := by
  calc
    H z w ≤ (1 - t) * H a w + t * H b w := hrow w
    _ ≤ (1 - t) * ((1 - u) * H a c + u * H a d) +
        t * ((1 - u) * H b c + u * H b d) :=
      add_le_add (mul_le_mul_of_nonneg_left (hcol a) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (hcol b) ht.1)
    _ = _ := by ring

/-- If each marked coordinate satisfies one-index relocation in every
background placement, the price is bounded by the expected endpoint price
when the marked coordinates make independent Bernoulli choices. The subset
`U` consists of the coordinates placed at their second endpoint. -/
theorem independent_relocation {I X : Type*} [DecidableEq I] (H : (I → X) → ℝ)
    (a b z : I → X) (t : I → ℝ) (s : Finset I) (p : I → X)
    (ht : ∀ i ∈ s, t i ∈ Set.Icc 0 1)
    (hmove : ∀ i ∈ s, ∀ q : I → X, H (update q i (z i)) ≤
      (1 - t i) * H (update q i (a i)) + t i * H (update q i (b i))) :
    H (s.piecewise z p) ≤ ∑ U ∈ s.powerset,
      (∏ i ∈ s, if i ∈ U then t i else 1 - t i) *
        H (s.piecewise (U.piecewise b a) p) := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i s hi ih =>
    have ht' := fun j (hj : j ∈ s) ↦ ht j (mem_insert_of_mem hj)
    have hmove' := fun j (hj : j ∈ s) ↦ hmove j (mem_insert_of_mem hj)
    rw [piecewise_insert, sum_powerset_insert hi]
    refine (hmove i (mem_insert_self ..) _).trans ?_
    simp only [update_piecewise_of_notMem _ _ _ hi]
    apply (add_le_add
      (mul_le_mul_of_nonneg_left (ih (update p i (a i)) ht' hmove')
        (sub_nonneg.mpr (ht i (mem_insert_self ..)).2))
      (mul_le_mul_of_nonneg_left (ih (update p i (b i)) ht' hmove')
        (ht i (mem_insert_self ..)).1)).trans_eq
    simp only [mul_sum]
    congr 1
    · apply sum_congr rfl
      intro U hU
      have hiU := notMem_mono (mem_powerset.mp hU) hi
      rw [prod_insert hi, if_neg hiU, piecewise_insert,
        U.piecewise_eq_of_notMem b a hiU, update_piecewise_of_notMem _ _ _ hi, mul_assoc]
    · apply sum_congr rfl
      intro U _
      have hprod : (∏ j ∈ s, if j ∈ insert i U then t j else 1 - t j) =
          ∏ j ∈ s, if j ∈ U then t j else 1 - t j := by
        apply prod_congr rfl
        intro j hj
        simp [ne_of_mem_of_not_mem hj hi]
      have hcorner : s.piecewise ((insert i U).piecewise b a) p =
          s.piecewise (U.piecewise b a) p := by
        apply s.piecewise_congr _ (fun _ _ ↦ rfl)
        intro j hj
        exact piecewise_insert_of_ne _ _ _ (ne_of_mem_of_not_mem hj hi)
      rw [prod_insert hi, if_pos (mem_insert_self ..), hprod, piecewise_insert,
        piecewise_insert_self, hcorner, update_piecewise_of_notMem _ _ _ hi, mul_assoc]

/-- The product-law inequality indexed by the Boolean cube of all endpoint choices. -/
theorem independent_relocation_cube {I X : Type*} [Fintype I] [DecidableEq I]
    (H : (I → X) → ℝ) (a b z : I → X) (t : I → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hmove : ∀ i, ∀ q : I → X, H (update q i (z i)) ≤
      (1 - t i) * H (update q i (a i)) + t i * H (update q i (b i))) :
    H z ≤ ∑ e : I → Bool, (∏ i, if e i then t i else 1 - t i) *
      H (fun i ↦ if e i then b i else a i) := by
  classical
  have h := independent_relocation H a b z t univ z (fun i _ ↦ ht i) (fun i _ ↦ hmove i)
  simp only [piecewise_univ, powerset_univ] at h
  let e : Finset I ≃ (I → Bool) :=
    { toFun := fun U i ↦ decide (i ∈ U)
      invFun := fun v ↦ univ.filter fun i ↦ v i
      left_inv := fun U ↦ by ext i; simp
      right_inv := fun v ↦ by ext i; simp }
  exact h.trans_eq (Fintype.sum_equiv e _ _ (fun U ↦ by simp [e]; exact Or.inl rfl))

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # A uniform dyadic format for finite-site tensors

Padding each local basis by zeros allows every moving mark to have the same
power-of-two dimension. The projection back to the original coordinates is
a local restriction even when some local basis, or the site set, is empty.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

variable {I : Type*} [Fintype I] {K : Type*} [CommSemiring K]

/-- Mutual restriction preserves nonvanishing, including for empty site sets. -/
theorem Equivalent.coeff_ne_zero_iff {T U : Raw I K} (h : T.Equivalent U) :
    T.coeff ≠ 0 ↔ U.coeff ≠ 0 := by
  apply not_congr
  rw [← ofRaw_eq_zero_iff T, ← ofRaw_eq_zero_iff U, ofRaw_eq_iff.mpr h]

/-- Embed every local basis into a common dyadic index set and pad by zeros.
The exponent is positive, even for a tensor with no sites. -/
theorem exists_dyadic_padding (T : Raw.{0} I K) :
    ∃ k : ℕ, 0 < k ∧ ∃ U : Raw.{0} I K,
      (∀ i, Fintype.card (U.Leg i) = 2 ^ k) ∧ T.Equivalent U := by
  classical
  let d := Finset.univ.sup (fun i => Fintype.card (T.Leg i))
  let k := d + 1
  have hd (i : I) : Fintype.card (T.Leg i) ≤ d :=
    Finset.le_sup (f := fun i => Fintype.card (T.Leg i)) (Finset.mem_univ i)
  let e (i : I) : T.Leg i ↪ Fin (2 ^ k) :=
    (Fintype.equivFin (T.Leg i)).toEmbedding.trans
      (Fin.castLEEmb ((hd i).trans ((Nat.le_succ d).trans k.lt_two_pow_self.le)))
  let U : Raw.{0} I K := ⟨fun _ => Fin (2 ^ k), fun _ => inferInstance,
    pushCoeff (fun x i => e i (x i)) T.coeff⟩
  exact ⟨k, Nat.succ_pos _, U, fun _ => Fintype.card_fin _, equivalent_pushCoeff e T.coeff⟩

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-!
# Shared-rows parameters for the 2.8532298 target (`ModSr2Params`)

The ledger data module (W2) must prove that its transcription agrees with these constants
(by `decide +kernel`); downstream proofs should only use the names below.

Two margins replace the single contact-era `srContactMargin`:
* `srBillMargin = 61/10^9` — the bill margin of every non-primary bill (`r ≤ srTarget2 − srBillMargin`,
  absorbed below `srTarget2 − srBillMargin/2`, ModSr2Quant).
* `srCeilExp2Q = srPrimaryBill2 + srCeilPad2` — the internal rate ceiling of the root solver: the primary
  bill plus the implementation overhead `srCeilPad2 = 253/10^94` (the least 94-place bound above the
  bins, size and debit rates). Proofs use only the lemmas of the "Ceiling specification" block.
* `srEndpoint2` — the final exponent, the least rational with 40-digit numerator and denominator
  strictly above `srPrimaryBill2` (and hence above the ceiling).
* `srLocalSlack = 1/10^9` — the smallest local slack in the certificate (sparse
  `bound − price = EPS` exactly, grid intercepts `+EPS`). Any per-node ε must be at most a
  fraction of `srLocalSlack`, **not** of `srBillMargin` (C28).
-/

namespace APSPResearch.Modular.SharedRows

/-! ## 1. Global constants -/

def srTarget2 : ℚ := 14266149 / 5000000

def srP2 : ℚ := 799647887 / 2500000000

def srCut2 : ℚ := 599 / 200000

/-- Base scale `c = 1 − cut = 0.997005`; the child base is `N = 2^⌊c ⌊log₂ n⌋⌋` (handoff, C15). -/
def srC2 : ℚ := 199401 / 200000

def srNu2 : ℚ := 33 / 6250

/-- `J = cut / c` (handoff "parameter table"). -/
def srJ2 : ℚ := 599 / 199401

/-- `H = 3 + J − ν`, the child slab total `F_slab = H − x` (handoff "child state"). -/
def srH2 : ℚ := 3 + srJ2 - srNu2

def srTail2 : ℚ := 79 / 250

def srPowMain2 : ℚ := 340689183881 / 500000000000

def srPowPure2 : ℚ := 4569599801 / 10000000000

def srPrimaryPrice2 : ℚ := 88012202702242990861 / 40000000000000000000

/-- Primary bill `2.853208380000000000000000` (the largest bill of the certificate; visits, primary
product and recursive corrections are balanced at it). -/
def srPrimaryBill2 : ℚ := 142660419 / 50000000

/-- Bill margin `6.1·10⁻⁸` (C7): strictly below the reserve `srTarget2 − srPrimaryBill2 = 6.11·10⁻⁸`. -/
def srBillMargin : ℚ := 61 / 10 ^ 9

/-- Local slack `10⁻⁹` (C7): a strict lower bound for every internal guard of the certificate. -/
def srLocalSlack : ℚ := 1 / 10 ^ 9

/-- Implementation overhead of the root solver above the primary bill (knob). -/
def srCeilPad2 : ℚ := 253 / 10 ^ 94

/-- Final exponent: the least 40-digit rational strictly above the primary bill (knob). -/
def srEndpoint2 : ℚ := 9999999999999999999999999999999868709765 / 3504826380749659791760460201648457484821

/-- Rational rate ceiling `srPrimaryBill2 + srCeilPad2` (see the ceiling specification). -/
def srCeilExp2Q : ℚ := srPrimaryBill2 + srCeilPad2

/-- Real rate ceiling for the tuned root solver. -/
noncomputable def srCeilExp2 : ℝ := ((srCeilExp2Q : ℚ) : ℝ)

/-! ## 2. Family intervals (three roles, C18) -/

def srFamStop2 (f : Fin 6) : ℚ :=
  match f with
  | ⟨0, _⟩ => 621 / 20000
  | ⟨1, _⟩ => 891 / 20000
  | ⟨2, _⟩ => 3783 / 40000
  | ⟨3, _⟩ => 204899697 / 1000000000
  | ⟨4, _⟩ => 285937 / 1000000
  | ⟨5, _⟩ => 79 / 250

/-- Charged left end of family `f`: `0` for `f = 0`, else the previous stop. -/
def srFamChargedL2 (f : Fin 6) : ℚ :=
  match f with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 621 / 20000
  | ⟨2, _⟩ => 891 / 20000
  | ⟨3, _⟩ => 3783 / 40000
  | ⟨4, _⟩ => 204899697 / 1000000000
  | ⟨5, _⟩ => 285937 / 1000000

def srFamAnchorL2 (f : Fin 6) : ℚ :=
  match f with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 621 / 20000
  | ⟨2, _⟩ => 891 / 20000
  | ⟨3, _⟩ => 3783 / 40000
  | ⟨4, _⟩ => 102439 / 500000
  | ⟨5, _⟩ => 285937 / 1000000

def srFamAnchorR2 (f : Fin 6) : ℚ :=
  match f with
  | ⟨0, _⟩ => 621 / 20000
  | ⟨1, _⟩ => 891 / 20000
  | ⟨2, _⟩ => 3783 / 40000
  | ⟨3, _⟩ => 102723 / 500000
  | ⟨4, _⟩ => 285937 / 1000000
  | ⟨5, _⟩ => 79 / 250

def srFamAnchorW0_2 (f : Fin 6) : ℚ :=
  match f with
  | ⟨0, _⟩ => 64043 / 200000
  | ⟨1, _⟩ => 39441 / 125000
  | ⟨2, _⟩ => 1547 / 5000
  | ⟨3, _⟩ => 2447 / 8000
  | ⟨4, _⟩ => 16041 / 50000
  | ⟨5, _⟩ => 16041 / 50000

def srFamAnchorW1_2 (f : Fin 6) : ℚ :=
  match f with
  | ⟨0, _⟩ => 158573 / 500000
  | ⟨1, _⟩ => 19733 / 62500
  | ⟨2, _⟩ => 633 / 2000
  | ⟨3, _⟩ => 29797 / 100000
  | ⟨4, _⟩ => 16041 / 50000
  | ⟨5, _⟩ => 16041 / 50000

def srFamAnchorD0_2 (f : Fin 6) : ℚ :=
  match f with
  | ⟨0, _⟩ => 1456120170241 / 10000000000000
  | ⟨1, _⟩ => 799005588551 / 5000000000000
  | ⟨2, _⟩ => 1659722760627 / 10000000000000
  | ⟨3, _⟩ => 1888324928119 / 10000000000000
  | ⟨4, _⟩ => 2392281765401 / 10000000000000
  | ⟨5, _⟩ => 92018821987 / 312500000000

def srFamAnchorD1_2 (f : Fin 6) : ℚ :=
  match f with
  | ⟨0, _⟩ => 99875378953 / 625000000000
  | ⟨1, _⟩ => 207462591359 / 1250000000000
  | ⟨2, _⟩ => 1888944859551 / 10000000000000
  | ⟨3, _⟩ => 598731455273 / 2500000000000
  | ⟨4, _⟩ => 117784010261 / 400000000000
  | ⟨5, _⟩ => 3164177172389 / 10000000000000

/-- Largest anchor order `0.32082` (families 5, 6). -/
def srWMax2 : ℚ := 16041 / 50000

/-- Smallest anchor order `0.29792` (family 4, right anchor). -/
def srWMin2 : ℚ := 931 / 3125

/-! ## 3. Exact identities -/




theorem srCeilExp2Q_eq : srCeilExp2Q = 28532083800000000000000000000000000000000000000000000000000000000000000000000000000000000000253 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [srCeilExp2Q, srPrimaryBill2, srCeilPad2]

theorem srCeilExp2_eq : srCeilExp2 = ((srCeilExp2Q : ℚ) : ℝ) := rfl



/-! ## 4. Orderings and ranges -/

theorem srC2_pos : 0 < srC2 := by norm_num [srC2]
theorem srH2_bounds : 2 < srH2 ∧ srH2 < 3 := by norm_num [srH2, srJ2, srNu2]




/-! ### Margins -/





theorem srPrimaryBill2_lt_ceil : srPrimaryBill2 < srCeilExp2Q := by
  rw [srCeilExp2Q_eq]; norm_num [srPrimaryBill2]


/-! ### Ceiling specification

**The only proofs that use the numeric value of the rate ceiling.** Consumers cite these lemmas
instead of unfolding `srCeilExp2Q` / `srCeilExp2`. Changing the ceiling edits the knobs
`srPrimaryBill2`, `srCeilPad2`, `srEndpoint2` and the literals in `srCeilExp2Q_eq` and
`srCeilExp2Q_num_den`; the other proofs below are value-free (they `rw [srCeilExp2Q_eq]` and
`norm_num`) and fail exactly when the new value violates a consumer's requirement.
`srCeil_bins` carries the bins-rate arithmetic of ModSr2HubRateBins (`sr2hr_bins_exp`): BinScale
count exponent `B* + 21/(5·10^97)`, IP slack `sr2hrEps1 = 10⁻¹⁰⁰`, primary price, grouping
allowance `10⁻⁹²`, and `b + p + price ≤ srPrimaryBill2`. -/

/-- Reduced numerator and denominator (the dyadic sizes `srDyadicExpExact L r = ⌊L r.num / r.den⌋`). -/
theorem srCeilExp2Q_num_den : srCeilExp2Q.num.toNat = 28532083800000000000000000000000000000000000000000000000000000000000000000000000000000000000253 ∧
    srCeilExp2Q.den = 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rw [srCeilExp2Q_eq]
  constructor <;> decide +kernel

theorem srCeil_nonneg : 0 ≤ srCeilExp2Q := by rw [srCeilExp2Q_eq]; norm_num

theorem srCeil_ge_27_10 : (27 / 10 : ℚ) ≤ srCeilExp2Q := by rw [srCeilExp2Q_eq]; norm_num

theorem srCeil_le_143_50 : srCeilExp2Q ≤ 143 / 50 := by rw [srCeilExp2Q_eq]; norm_num

/-- Debits rates: `bill + δ < ceiling` for `δ ≤ 1200001/10^98` (`sr2hb2Delta`, `sr2hbDelta`). -/
theorem srCeil_gt_bill_add {δ : ℚ} (hδ : δ ≤ 1200001 / 10 ^ 98) : srPrimaryBill2 + δ < srCeilExp2Q := by
  have h : srPrimaryBill2 + 1200001 / 10 ^ 98 < srCeilExp2Q := by
    rw [srCeilExp2Q_eq]; norm_num [srPrimaryBill2]
  linarith

/-- Bins rate (`sr2hr_bins_exp`): the sufficient comparison (first conjunct) and the size product. -/
theorem srCeil_bins :
    srPrimaryBill2 + 21 / (5 * 10 ^ 97) + 1 / 10 ^ 100 * (1 + srP2) +
        (srPrimaryPrice2 + srP2 + 1 / 10 ^ 100 * (1 + srP2)) / 10 ^ 92 ≤ srCeilExp2Q ∧
      srPrimaryBill2 + 500021 / (5 * 10 ^ 97) ≤ srCeilExp2Q := by
  rw [srCeilExp2Q_eq]
  constructor <;> norm_num [srPrimaryBill2, srPrimaryPrice2, srP2]

/-- Lower bounds used by the root solver and the full driver. -/
theorem srCeil_lower :
    2 + srP2 ≤ srCeilExp2Q ∧ 9 / 4 + srP2 < srCeilExp2Q ∧ 3 - srP2 < srCeilExp2Q ∧
      (2 : ℚ) ≤ srCeilExp2Q ∧ 9 / 4 + 3 * srP2 / 2 ≤ srCeilExp2Q := by
  rw [srCeilExp2Q_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [srP2]

theorem srCeilExp2_lower :
    3 - ((srP2 : ℚ) : ℝ) < srCeilExp2 ∧ 2 + ((srP2 : ℚ) : ℝ) ≤ srCeilExp2 ∧
      9 / 4 + ((srP2 : ℚ) : ℝ) < srCeilExp2 ∧ (2 : ℝ) ≤ srCeilExp2 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := srCeil_lower
  rw [srCeilExp2_eq]
  have e1 : ((3 - srP2 : ℚ) : ℝ) < ((srCeilExp2Q : ℚ) : ℝ) := by exact_mod_cast h3
  have e2 : ((2 + srP2 : ℚ) : ℝ) ≤ ((srCeilExp2Q : ℚ) : ℝ) := by exact_mod_cast h1
  have e3 : ((9 / 4 + srP2 : ℚ) : ℝ) < ((srCeilExp2Q : ℚ) : ℝ) := by exact_mod_cast h2
  have e4 : ((2 : ℚ) : ℝ) ≤ ((srCeilExp2Q : ℚ) : ℝ) := by exact_mod_cast h4
  push_cast at e1 e2 e3 e4
  exact ⟨e1, e2, e3, e4⟩

/-- Dyadic exponent facts (RAM time budgets, ModSr2Hub2PlanQCoreFRamZTime): with
`⌊L·c⌋ = L·num/den`, `⌊2.46 L⌋ ≤ ⌊L c⌋ ≤ 3L` and the edge budget for `L ≥ 100`. -/
theorem srCeil_dyadic (L : ℕ) :
    246 * L / 100 ≤ L * srCeilExp2Q.num.toNat / srCeilExp2Q.den ∧
      L * srCeilExp2Q.num.toNat / srCeilExp2Q.den ≤ 3 * L ∧
      (100 ≤ L → 22 + (2 * (L + 1) + L * 38 / 100) ≤ L * srCeilExp2Q.num.toNat / srCeilExp2Q.den) := by
  obtain ⟨h1, h2⟩ := srCeilExp2Q_num_den
  rw [h1, h2]
  refine ⟨?_, ?_, fun hL => ?_⟩ <;> omega

/-- The final exponent is strictly above the ceiling (and nonnegative). -/
theorem srCeil_lt_endpoint : srCeilExp2Q < srEndpoint2 := by
  rw [srCeilExp2Q_eq]; norm_num [srEndpoint2]


/-! ### Family intervals -/






theorem srFamAnchor2_lt (f : Fin 6) : srFamAnchorL2 f < srFamAnchorR2 f := by
  fin_cases f <;> norm_num [srFamAnchorL2, srFamAnchorR2]

/-- The charged interval lies inside the anchor interval (C18/C21). -/
theorem srFamCharged2_sub_anchor (f : Fin 6) :
    srFamAnchorL2 f ≤ srFamChargedL2 f ∧ srFamStop2 f ≤ srFamAnchorR2 f := by
  fin_cases f <;> norm_num [srFamAnchorL2, srFamChargedL2, srFamStop2, srFamAnchorR2]




theorem srFamAnchorR2_le_tail (f : Fin 6) : srFamAnchorR2 f ≤ srTail2 := by
  fin_cases f <;> norm_num [srFamAnchorR2, srTail2]

/-- Anchor savings are positive and below `1/3`. -/
theorem srFamAnchorD2_bounds (f : Fin 6) :
    0 < srFamAnchorD0_2 f ∧ srFamAnchorD0_2 f < 1 / 3 ∧
      0 < srFamAnchorD1_2 f ∧ srFamAnchorD1_2 f < 1 / 3 := by
  fin_cases f <;> norm_num [srFamAnchorD0_2, srFamAnchorD1_2]

/-! ### Anchor orders and `c · w < p` (C22) -/


theorem srFamAnchorW0_2_bounds (f : Fin 6) :
    srWMin2 ≤ srFamAnchorW0_2 f ∧ srFamAnchorW0_2 f ≤ srWMax2 := by
  fin_cases f <;> norm_num [srFamAnchorW0_2, srWMin2, srWMax2]

theorem srFamAnchorW1_2_bounds (f : Fin 6) :
    srWMin2 ≤ srFamAnchorW1_2 f ∧ srFamAnchorW1_2 f ≤ srWMax2 := by
  fin_cases f <;> norm_num [srFamAnchorW1_2, srWMin2, srWMax2]

/-- `c · w_max < p` follows from `c · w_max ≤ 0.3198591448 < 0.3198591548` (the last comparison leaves `10⁻⁸`). -/
theorem sr2_c_mul_wMax_lt_p : srC2 * srWMax2 < srP2 := by norm_num [srC2, srWMax2, srP2]

/-- Every order `w ≤ w_max` satisfies `c · w < p`. -/
theorem sr2_c_mul_lt_p {w : ℚ} (hw : w ≤ srWMax2) : srC2 * w < srP2 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw srC2_pos.le) sr2_c_mul_wMax_lt_p

/-- Linear interpolation between two orders in `[w_min, w_max]` stays in `[w_min, w_max]`. -/
theorem sr2_interp_order_bounds {x0 x1 x w0 w1 : ℚ} (hlt : x0 < x1) (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (hw0 : srWMin2 ≤ w0 ∧ w0 ≤ srWMax2) (hw1 : srWMin2 ≤ w1 ∧ w1 ≤ srWMax2) :
    srWMin2 ≤ ((x1 - x) * w0 + (x - x0) * w1) / (x1 - x0) ∧
      ((x1 - x) * w0 + (x - x0) * w1) / (x1 - x0) ≤ srWMax2 := by
  have hden : 0 < x1 - x0 := sub_pos.mpr hlt
  have h1 : 0 ≤ x1 - x := sub_nonneg.mpr hx1
  have h2 : 0 ≤ x - x0 := sub_nonneg.mpr hx0
  constructor
  · rw [le_div_iff₀ hden]; nlinarith [hw0.1, hw1.1]
  · rw [div_le_iff₀ hden]; nlinarith [hw0.2, hw1.2]

/-! ## 5. Real-valued forms and the polylog absorption under the ceiling -/


theorem srP2_real : ((srP2 : ℚ) : ℝ) = 799647887 / 2500000000 := by
  norm_num [srP2]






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
# Shared-Rows Two-Mark Balanced Adaptive Recovery Engine (`research/shared_rows/`)

1.
2.
3.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  exact Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))

section PrimeParityFamily

/-- Prime-and-parity hash bit: inner product `a · bits(u mod r)` over `ℤ/2ℤ`. -/
def primeParityHash (M r : ℕ) (a : Fin M → ZMod 2) (u : ℕ) : ZMod 2 :=
  ∑ i : Fin M, if Nat.testBit (u % r) i.val then a i else 0

/-- For distinct `u, v < 2^L`, fewer than `L` primes in `P` satisfy `u % r = v % r`. -/
theorem card_bad_primes_lt {L : ℕ} {P : Finset ℕ}
    (hprime : ∀ r ∈ P, Nat.Prime r)
    {u v : ℕ} (hne : u ≠ v) (hu : u < 2 ^ L) (hv : v < 2 ^ L) :
    (P.filter (fun r => u % r = v % r)).card < L := by
  set S := P.filter (fun r => u % r = v % r)
  set d := max u v - min u v
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hd_lt : d < 2 ^ L := by dsimp only [d]; omega
  have hdvd : ∀ r ∈ S, r ∣ d := by
    intro r hr
    have hmod : u % r = v % r := (Finset.mem_filter.mp hr).2
    dsimp only [d]
    rcases le_total u v with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]
      exact (Nat.modEq_iff_dvd' hle).mp hmod
    · rw [max_eq_left hle, min_eq_right hle]
      exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
  have hprod_dvd_aux : ∀ T : Finset ℕ, (∀ r ∈ T, Nat.Prime r) → (∀ r ∈ T, r ∣ d) →
      ∏ r ∈ T, r ∣ d := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert a T ha ih =>
      intro hpr hdT
      rw [Finset.prod_insert ha]
      have ha_prime : Nat.Prime a := hpr a (Finset.mem_insert_self a T)
      have ha_dvd : a ∣ d := hdT a (Finset.mem_insert_self a T)
      have hT_dvd : ∏ r ∈ T, r ∣ d :=
        ih (fun r hr => hpr r (Finset.mem_insert_of_mem hr))
           (fun r hr => hdT r (Finset.mem_insert_of_mem hr))
      have hcop : Nat.Coprime a (∏ r ∈ T, r) := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hne : a ≠ r := fun h => ha (h ▸ hr)
        exact (Nat.coprime_primes ha_prime (hpr r (Finset.mem_insert_of_mem hr))).mpr hne
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hT_dvd
  have hprod_dvd : ∏ r ∈ S, r ∣ d :=
    hprod_dvd_aux S (fun r hr => hprime r (Finset.mem_filter.mp hr).1) hdvd
  have hprod_le : ∏ r ∈ S, r ≤ d := Nat.le_of_dvd hd_pos hprod_dvd
  have hpow_le : 2 ^ S.card ≤ ∏ r ∈ S, r := by
    calc
      2 ^ S.card = ∏ _r ∈ S, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ r ∈ S, r := Finset.prod_le_prod' fun r hr =>
        (hprime r (Finset.mem_filter.mp hr).1).two_le
  have hlt_pow : 2 ^ S.card < 2 ^ L := lt_of_le_of_lt (le_trans hpow_le hprod_le) hd_lt
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt_pow

/-- For any `0 < r < 2^M` with `u % r ≠ v % r`, toggling a differing bit coordinate pairs
colliding and non-colliding vectors `a : Fin M → ZMod 2`, so exactly half collide. -/
theorem two_mul_card_good_prime_collisions {M r u v : ℕ}
    (hr_pos : 0 < r) (hr : r < 2 ^ M) (hmod : u % r ≠ v % r) :
    2 * (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
      primeParityHash M r a u = primeParityHash M r a v)).card = 2 ^ M := by
  have huM : u % r < 2 ^ M := lt_trans (Nat.mod_lt u hr_pos) hr
  have hvM : v % r < 2 ^ M := lt_trans (Nat.mod_lt v hr_pos) hr
  have hex : ∃ i₀ : Fin M, Nat.testBit (u % r) i₀.val ≠ Nat.testBit (v % r) i₀.val := by
    by_contra hall
    push Not at hall
    apply hmod
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < M
    · exact hall ⟨k, hk⟩
    · have h1 : Nat.testBit (u % r) k = false :=
        Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le huM (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have h2 : Nat.testBit (v % r) k = false :=
        Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hvM (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [h1, h2]
  rcases hex with ⟨i₀, hi₀⟩
  let flip : (Fin M → ZMod 2) → (Fin M → ZMod 2) :=
    fun a => Function.update a i₀ (a i₀ + 1)
  have hflip_inv : ∀ a, flip (flip a) = a := by
    intro a
    funext i
    by_cases hi : i = i₀
    · subst hi
      simp only [flip, Function.update_self, add_assoc]
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h2, add_zero]
    · simp only [flip, Function.update_of_ne hi]
  have hflip_diff : ∀ a,
      (primeParityHash M r (flip a) u - primeParityHash M r (flip a) v) =
      (primeParityHash M r a u - primeParityHash M r a v) + 1 := by
    intro a
    unfold primeParityHash
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest :
        ∑ i ∈ Finset.univ.erase i₀,
          ((if Nat.testBit (u % r) i.val then flip a i else 0) -
           (if Nat.testBit (v % r) i.val then flip a i else 0)) =
        ∑ i ∈ Finset.univ.erase i₀,
          ((if Nat.testBit (u % r) i.val then a i else 0) -
           (if Nat.testBit (v % r) i.val then a i else 0)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp only [flip, Function.update_of_ne hne]
    rw [hrest]
    have hzero :
        ((if Nat.testBit (u % r) i₀.val then flip a i₀ else 0) -
         (if Nat.testBit (v % r) i₀.val then flip a i₀ else 0)) =
        ((if Nat.testBit (u % r) i₀.val then a i₀ else 0) -
         (if Nat.testBit (v % r) i₀.val then a i₀ else 0)) + 1 := by
      cases hu_b : Nat.testBit (u % r) i₀.val <;> cases hv_b : Nat.testBit (v % r) i₀.val
      · exact absurd (hu_b.trans hv_b.symm) hi₀
      · simp only [flip, Function.update_self, ↓reduceIte, Bool.false_eq_true, zero_sub]
        have hneg : -(1 : ZMod 2) = 1 := by decide
        ring_nf; rw [hneg]
      · simp only [flip, Function.update_self, ↓reduceIte, Bool.false_eq_true, sub_zero]
      · exact absurd (hu_b.trans hv_b.symm) hi₀
    rw [hzero]; ring
  set C := Finset.univ.filter (fun a : Fin M → ZMod 2 =>
    primeParityHash M r a u = primeParityHash M r a v)
  set NC := Finset.univ.filter (fun a : Fin M → ZMod 2 =>
    primeParityHash M r a u ≠ primeParityHash M r a v)
  have hcard_eq : C.card = NC.card := by
    refine Finset.card_bij (fun a _ => flip a) ?_ ?_ ?_
    · intro a ha
      have heq : primeParityHash M r a u = primeParityHash M r a v := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hcontra
      have hd := hflip_diff a
      rw [hcontra, heq, sub_self, sub_self, zero_add] at hd
      exact (by decide : (0 : ZMod 2) ≠ 1) hd
    · intro a₁ _ a₂ _ h
      have := congrArg flip h
      simpa only [hflip_inv] using this
    · intro b hb
      have hne : primeParityHash M r b u ≠ primeParityHash M r b v := (Finset.mem_filter.mp hb).2
      refine ⟨flip b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv b⟩
      have hd := hflip_diff b
      have hsub_ne : primeParityHash M r b u - primeParityHash M r b v ≠ 0 :=
        sub_ne_zero.mpr hne
      have hsub_one : primeParityHash M r b u - primeParityHash M r b v = 1 := by
        generalize hx : primeParityHash M r b u - primeParityHash M r b v = x at hsub_ne
        fin_cases x
        · exact absurd rfl hsub_ne
        · rfl
      rw [hsub_one] at hd
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h2] at hd
      exact sub_eq_zero.mp hd
  have hsum : C.card + NC.card = 2 ^ M := by
    have hdisj := card_filter_add_not (Finset.univ : Finset (Fin M → ZMod 2))
      (fun a => primeParityHash M r a u = primeParityHash M r a v)
    simpa [C, NC, Fintype.card_pi, ZMod.card] using hdisj
  omega

theorem primeParity_collision_bound_nat {L M : ℕ} {P : Finset ℕ}
    (hprime : ∀ r ∈ P, Nat.Prime r)
    (hbound : ∀ r ∈ P, r < 2 ^ M)
    (hcard : L ^ 3 ≤ P.card)
    {u v : ℕ} (hne : u ≠ v) (hu : u < 2 ^ L) (hv : v < 2 ^ L) :
    2 * L ^ 2 * ((P ×ˢ (Finset.univ : Finset (Fin M → ZMod 2))).filter
      (fun ra => primeParityHash M ra.1 ra.2 u = primeParityHash M ra.1 ra.2 v)).card ≤
      (L ^ 2 + 1) * P.card * 2 ^ M := by
  set bad := P.filter (fun r => u % r = v % r)
  set good := P.filter (fun r => u % r ≠ v % r)
  have hbad_le : bad.card ≤ L := le_of_lt (card_bad_primes_lt hprime hne hu hv)
  have hsplit_card : bad.card + good.card = P.card :=
    card_filter_add_not P (fun r => u % r = v % r)
  have hcoll_sum :
      ((P ×ˢ (Finset.univ : Finset (Fin M → ZMod 2))).filter
        (fun ra => primeParityHash M ra.1 ra.2 u = primeParityHash M ra.1 ra.2 v)).card =
      ∑ r ∈ P, (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
        primeParityHash M r a u = primeParityHash M r a v)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_filter]
  rw [hcoll_sum]
  have h2coll : 2 * ∑ r ∈ P, (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
      primeParityHash M r a u = primeParityHash M r a v)).card ≤ (P.card + L) * 2 ^ M := by
    rw [← Finset.sum_filter_add_sum_filter_not P (fun r => u % r = v % r)]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have hbad_sum : ∑ r ∈ bad, 2 * (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
        primeParityHash M r a u = primeParityHash M r a v)).card ≤ 2 * bad.card * 2 ^ M := by
      calc
        ∑ r ∈ bad, 2 * (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
            primeParityHash M r a u = primeParityHash M r a v)).card
            ≤ ∑ _r ∈ bad, 2 * 2 ^ M := by
              refine Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left 2 ?_
              have hle := Finset.card_filter_le (Finset.univ : Finset (Fin M → ZMod 2))
                (fun a => primeParityHash M r a u = primeParityHash M r a v)
              simpa [Fintype.card_pi, ZMod.card] using hle
        _ = 2 * bad.card * 2 ^ M := by rw [Finset.sum_const, smul_eq_mul]; ring
    have hgood_sum : ∑ r ∈ good, 2 * (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
        primeParityHash M r a u = primeParityHash M r a v)).card = good.card * 2 ^ M := by
      calc
        ∑ r ∈ good, 2 * (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
            primeParityHash M r a u = primeParityHash M r a v)).card
            = ∑ _r ∈ good, 2 ^ M := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hmem := Finset.mem_filter.mp hr
              exact two_mul_card_good_prime_collisions
                (hprime r hmem.1).pos (hbound r hmem.1) hmem.2
        _ = good.card * 2 ^ M := by rw [Finset.sum_const, smul_eq_mul]
    calc
      ∑ r ∈ bad, 2 * (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
          primeParityHash M r a u = primeParityHash M r a v)).card +
      ∑ r ∈ good, 2 * (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
          primeParityHash M r a u = primeParityHash M r a v)).card
          ≤ 2 * bad.card * 2 ^ M + good.card * 2 ^ M := Nat.add_le_add hbad_sum (le_of_eq hgood_sum)
      _ = (bad.card + good.card + bad.card) * 2 ^ M := by ring
      _ = (P.card + bad.card) * 2 ^ M := by rw [hsplit_card]
      _ ≤ (P.card + L) * 2 ^ M := Nat.mul_le_mul_right _ (Nat.add_le_add_left hbad_le _)
  have hL3 : L ^ 2 * L ≤ P.card := by
    have : L ^ 2 * L = L ^ 3 := by ring
    omega
  calc
    2 * L ^ 2 * ∑ r ∈ P, (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
        primeParityHash M r a u = primeParityHash M r a v)).card
        = L ^ 2 * (2 * ∑ r ∈ P, (Finset.univ.filter (fun a : Fin M → ZMod 2 =>
            primeParityHash M r a u = primeParityHash M r a v)).card) := by ring
    _ ≤ L ^ 2 * ((P.card + L) * 2 ^ M) := Nat.mul_le_mul_left _ h2coll
    _ = (L ^ 2 * P.card + L ^ 2 * L) * 2 ^ M := by ring
    _ ≤ (L ^ 2 * P.card + P.card) * 2 ^ M :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left hL3 _)
    _ = (L ^ 2 + 1) * P.card * 2 ^ M := by ring


end PrimeParityFamily

section BijectivePoolLayout

/-- A hash function `h` on `L`-bit strings depends only on suffix bits strictly after `t`. -/
def SuffixOnly {L : ℕ} (t : ℕ) (h : (Fin L → ZMod 2) → ZMod 2) : Prop :=
  ∀ x y : Fin L → ZMod 2, (∀ i : Fin L, t < i.val → x i = y i) → h x = h y

/-- A `B`-bit sequential pool layout on `L`-bit strings (`B ≤ L`):
bit `t < B` is XORed with `h t (suffix after t)`, while bits `≥ B` are kept unchanged. -/
structure PoolLayout (L B : ℕ) where
  h : Fin B → (Fin L → ZMod 2) → ZMod 2
  suffix_only : ∀ t : Fin B, SuffixOnly t.val (h t)

/-- Forward pool-layout map: `y_i = x_i + h_i(x_{i+1}, ..., x_{L-1})` for `i < B`,
and `y_i = x_i` for `i ≥ B`. -/
def applyPoolLayout {L B : ℕ} (lay : PoolLayout L B) (x : Fin L → ZMod 2) : Fin L → ZMod 2 :=
  fun i => if hi : i.val < B then x i + lay.h ⟨i.val, hi⟩ x else x i

/-- Explicit computable back-substitution inverse, recovering bits from `L - 1` down to `L - k`. -/
def invertPoolLayoutAux {L B : ℕ} (lay : PoolLayout L B) (y : Fin L → ZMod 2) :
    ℕ → (Fin L → ZMod 2)
  | 0 => y
  | k + 1 =>
    let xprev := invertPoolLayoutAux lay y k
    if hk : k < L then
      let idx : Fin L := ⟨L - 1 - k, by omega⟩
      if hi : idx.val < B then
        Function.update xprev idx (y idx - lay.h ⟨idx.val, hi⟩ xprev)
      else xprev
    else xprev

/-- Full back-substitution inverse of `applyPoolLayout`. -/
def invertPoolLayout {L B : ℕ} (lay : PoolLayout L B) (y : Fin L → ZMod 2) : Fin L → ZMod 2 :=
  invertPoolLayoutAux lay y L

private lemma invertPoolLayoutAux_unchanged_of_lt {L B : ℕ} (lay : PoolLayout L B)
    (y : Fin L → ZMod 2) :
    ∀ k ≤ L, ∀ i : Fin L, i.val < L - k →
      invertPoolLayoutAux lay y k i = y i := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro hk i hi
    have hkL : k < L := by omega
    simp only [invertPoolLayoutAux, hkL, ↓reduceDIte]
    have hne : i ≠ ⟨L - 1 - k, by omega⟩ := by
      intro h; have : i.val = L - 1 - k := congrArg Fin.val h; omega
    split_ifs
    · rw [Function.update_of_ne hne]; exact ih (by omega) i (by omega)
    · exact ih (by omega) i (by omega)

private lemma invertPoolLayoutAux_stab {L B : ℕ} (lay : PoolLayout L B) (y : Fin L → ZMod 2) :
    ∀ (k₁ k₂ : ℕ), k₁ ≤ k₂ → k₂ ≤ L → ∀ i : Fin L, L - k₁ ≤ i.val →
      invertPoolLayoutAux lay y k₂ i = invertPoolLayoutAux lay y k₁ i := by
  intro k₁ k₂ hle hk₂ i hi
  induction k₂ with
  | zero =>
    have : k₁ = 0 := by omega
    subst this; rfl
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hk₂L : k₂ < L := by omega
      simp only [invertPoolLayoutAux, hk₂L, ↓reduceDIte]
      have hne : i ≠ ⟨L - 1 - k₂, by omega⟩ := by
        intro h; have : i.val = L - 1 - k₂ := congrArg Fin.val h; omega
      split_ifs
      · rw [Function.update_of_ne hne]; exact ih (by omega) (by omega)
      · exact ih (by omega) (by omega)

private lemma invertPoolLayoutAux_left {L B : ℕ} (lay : PoolLayout L B) (x : Fin L → ZMod 2) :
    ∀ k ≤ L, ∀ i : Fin L, L - k ≤ i.val →
      invertPoolLayoutAux lay (applyPoolLayout lay x) k i = x i := by
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro hk i hi
    have hkL : k < L := by omega
    have hprev := ih (by omega)
    simp only [invertPoolLayoutAux, hkL, ↓reduceDIte]
    by_cases heq : i = ⟨L - 1 - k, by omega⟩
    · rw [heq]
      split_ifs with hB
      · rw [Function.update_self]
        have hsuf : lay.h ⟨(⟨L - 1 - k, by omega⟩ : Fin L).val, hB⟩
              (invertPoolLayoutAux lay (applyPoolLayout lay x) k) =
            lay.h ⟨(⟨L - 1 - k, by omega⟩ : Fin L).val, hB⟩ x := by
          apply lay.suffix_only ⟨(⟨L - 1 - k, by omega⟩ : Fin L).val, hB⟩
          intro j hj
          exact hprev j (by dsimp only at hj; omega)
        rw [hsuf]
        simp only [applyPoolLayout, hB, ↓reduceDIte, add_sub_cancel_right]
      · have hunc := invertPoolLayoutAux_unchanged_of_lt lay (applyPoolLayout lay x) k
          (by omega) ⟨L - 1 - k, by omega⟩ (by dsimp only; omega)
        rw [hunc]
        simp only [applyPoolLayout, hB, ↓reduceDIte]
    · have hgt : L - k ≤ i.val := by
        have hne_val : i.val ≠ L - 1 - k := fun h => heq (Fin.ext h)
        omega
      split_ifs
      · rw [Function.update_of_ne heq]; exact hprev i hgt
      · exact hprev i hgt

theorem applyPoolLayout_leftInverse {L B : ℕ} (lay : PoolLayout L B) :
    Function.LeftInverse (invertPoolLayout lay) (applyPoolLayout lay) := by
  intro x
  funext i
  exact invertPoolLayoutAux_left lay x L le_rfl i (by omega)

theorem applyPoolLayout_rightInverse {L B : ℕ} (lay : PoolLayout L B) :
    Function.RightInverse (invertPoolLayout lay) (applyPoolLayout lay) := by
  intro y
  funext i
  set r := L - 1 - i.val
  have hrL : r < L := by omega
  have hr_val : L - 1 - r = i.val := by dsimp only [r]; omega
  have hi_eq : (⟨L - 1 - r, by omega⟩ : Fin L) = i := Fin.ext hr_val
  have hval : invertPoolLayout lay y i = invertPoolLayoutAux lay y (r + 1) i :=
    invertPoolLayoutAux_stab lay y (r + 1) L (by omega) le_rfl i (by dsimp only [r]; omega)
  unfold applyPoolLayout
  by_cases hB : i.val < B
  · simp only [hB, ↓reduceDIte]
    have hsuf : lay.h ⟨i.val, hB⟩ (invertPoolLayout lay y) =
        lay.h ⟨i.val, hB⟩ (invertPoolLayoutAux lay y r) := by
      apply lay.suffix_only ⟨i.val, hB⟩
      intro j hj
      dsimp only at hj
      exact invertPoolLayoutAux_stab lay y r L (by omega) le_rfl j (by dsimp only [r]; omega)
    rw [hsuf, hval]
    simp only [invertPoolLayoutAux, hrL, ↓reduceDIte]
    have hB' : (⟨L - 1 - r, by omega⟩ : Fin L).val < B := by rw [hi_eq]; exact hB
    simp only [hB', ↓reduceDIte]
    have hidx : (⟨(⟨L - 1 - r, by omega⟩ : Fin L).val, hB'⟩ : Fin B) = ⟨i.val, hB⟩ :=
      Fin.ext hr_val
    rw [hidx, hi_eq, Function.update_self, sub_add_cancel]
  · simp only [hB, ↓reduceDIte]
    rw [hval]
    simp only [invertPoolLayoutAux, hrL, ↓reduceDIte]
    have hB' : ¬ (⟨L - 1 - r, by omega⟩ : Fin L).val < B := by rw [hi_eq]; exact hB
    simp only [hB', ↓reduceDIte]
    exact invertPoolLayoutAux_unchanged_of_lt lay y r (by omega) i (by dsimp only [r]; omega)

theorem applyPoolLayout_bijective {L B : ℕ} (lay : PoolLayout L B) :
    Function.Bijective (applyPoolLayout lay) :=
  ⟨(applyPoolLayout_leftInverse lay).injective, (applyPoolLayout_rightInverse lay).surjective⟩

/-- L-1)`, then they MUST differ at bit `t`, so their `t`-th logical
pool bits are strictly distinct for EVERY suffix-only hash `h_t`. -/
theorem suffix_eq_implies_bit_ne {L B : ℕ} (lay : PoolLayout L B) (t : Fin B) (ht : t.val < L)
    {x y : Fin L → ZMod 2} (hne : x ≠ y)
    (hpref : ∀ j : Fin L, j.val < t.val → applyPoolLayout lay x j = applyPoolLayout lay y j)
    (hsuf : ∀ j : Fin L, t.val < j.val → x j = y j) :
    applyPoolLayout lay x ⟨t.val, ht⟩ ≠ applyPoolLayout lay y ⟨t.val, ht⟩ := by
  intro heq_t
  have hht : lay.h t x = lay.h t y := lay.suffix_only t x y hsuf
  have hxt : x ⟨t.val, ht⟩ = y ⟨t.val, ht⟩ := by
    simp only [applyPoolLayout, t.isLt, ↓reduceDIte] at heq_t
    rw [hht] at heq_t
    exact add_right_cancel heq_t
  have hall_ge : ∀ k ≤ t.val, ∀ j : Fin L, t.val - k ≤ j.val → x j = y j := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      rcases Nat.eq_or_lt_of_le (by omega : t.val ≤ j.val) with h | h
      · have : j = ⟨t.val, ht⟩ := Fin.ext h.symm
        rw [this]; exact hxt
      · exact hsuf j h
    | succ k ih =>
      intro hk j hj
      have hprev := ih (by omega)
      by_cases hgt : t.val - k ≤ j.val
      · exact hprev j hgt
      · have hj_eq : j.val = t.val - (k + 1) := by omega
        have hj_lt_t : j.val < t.val := by omega
        have hj_lt_B : j.val < B := lt_trans hj_lt_t t.isLt
        have hlay := hpref j hj_lt_t
        simp only [applyPoolLayout, hj_lt_B, ↓reduceDIte] at hlay
        have hhj : lay.h ⟨j.val, hj_lt_B⟩ x = lay.h ⟨j.val, hj_lt_B⟩ y := by
          apply lay.suffix_only ⟨j.val, hj_lt_B⟩
          intro i hi
          exact hprev i (by dsimp only at hi; omega)
        rw [hhj] at hlay
        exact add_right_cancel hlay
  apply hne
  funext j
  exact hall_ge t.val le_rfl j (by omega)

end BijectivePoolLayout

section TwoMarkRecovery

/-- Total number of missing names across all reads `r : Fin R`. -/
def totalMissing {R : ℕ} {α : Type*} (S : Fin R → Finset α) : ℕ :=
  ∑ r : Fin R, (S r).card

/-- Ordered collision count `∑_r ∑_a c_{r,a} (c_{r,a} - 1)` of missing names under pool map `p`. -/
def orderedCollisions {R : ℕ} {α Pool : Type*} [Fintype Pool] [DecidableEq Pool]
    (S : Fin R → Finset α) (p : α → Pool) : ℕ :=
  ∑ r : Fin R, ∑ a : Pool,
    let c := ((S r).filter (fun u => p u = a)).card
    c * (c - 1)

/-- Number of missing names remaining in nonsingleton buckets (`c ≥ 2`). -/
def nonsingletonCount {R : ℕ} {α Pool : Type*} [Fintype Pool] [DecidableEq Pool]
    (S : Fin R → Finset α) (p : α → Pool) : ℕ :=
  ∑ r : Fin R, ∑ a : Pool,
    let c := ((S r).filter (fun u => p u = a)).card
    if 2 ≤ c then c else 0

/-- Nonsingleton missing names are bounded above by the ordered collision count. -/
theorem nonsingletonCount_le_orderedCollisions {R : ℕ} {α Pool : Type*}
    [Fintype Pool] [DecidableEq Pool]
    (S : Fin R → Finset α) (p : α → Pool) :
    nonsingletonCount S p ≤ orderedCollisions S p := by
  unfold nonsingletonCount orderedCollisions
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun a _ => ?_
  dsimp only
  split_ifs with h2
  · have : 1 ≤ ((S r).filter (fun u => p u = a)).card - 1 := by omega
    nlinarith
  · exact Nat.zero_le _

/-- Ordered collision count equals the number of ordered distinct colliding pairs across reads. -/
lemma orderedCollisions_eq_sum_pairs {R : ℕ} {α Pool : Type*}
    [Fintype Pool] [DecidableEq Pool] [DecidableEq α]
    (S : Fin R → Finset α) (p : α → Pool) :
    orderedCollisions S p =
      ∑ r : Fin R, ((S r ×ˢ S r).filter (fun uv => uv.1 ≠ uv.2 ∧ p uv.1 = p uv.2)).card := by
  unfold orderedCollisions
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : ∀ a : Pool,
      let c := ((S r).filter (fun u => p u = a)).card
      c * (c - 1) =
        (((S r).filter (fun u => p u = a)) ×ˢ ((S r).filter (fun u => p u = a))
          |>.filter (fun uv => uv.1 ≠ uv.2)).card := by
    intro a
    set A := (S r).filter (fun u => p u = a)
    have hdiag : ((A ×ˢ A).filter (fun uv => uv.1 = uv.2)).card = A.card := by
      refine Finset.card_bij (fun uv _ => uv.1) ?_ ?_ ?_
      · intro uv huv; exact (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1
      · intro uv₁ huv₁ uv₂ huv₂ h
        have h1 := (Finset.mem_filter.mp huv₁).2
        have h2 := (Finset.mem_filter.mp huv₂).2
        exact Prod.ext h (h1.symm.trans (h.trans h2))
      · intro u hu
        exact ⟨(u, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hu⟩, rfl⟩, rfl⟩
    have hsum := card_filter_add_not (A ×ˢ A) (fun uv => uv.1 = uv.2)
    rw [Finset.card_product, hdiag] at hsum
    have hsub : A.card * (A.card - 1) = A.card * A.card - A.card := by
      cases A.card with
      | zero => simp
      | succ n => simp [Nat.mul_succ]
    dsimp only
    rw [hsub]
    exact Nat.sub_eq_of_eq_add' hsum.symm
  simp_rw [h1]
  rw [← Finset.card_biUnion]
  · congr 1
    ext ⟨u, v⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_product]
    constructor
    · rintro ⟨a, ⟨⟨hu, hpu⟩, ⟨hv, hpv⟩⟩, hne⟩
      exact ⟨⟨hu, hv⟩, hne, hpu.trans hpv.symm⟩
    · rintro ⟨⟨hu, hv⟩, hne, hp⟩
      exact ⟨p u, ⟨⟨hu, rfl⟩, ⟨hv, hp.symm⟩⟩, hne⟩
  · intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro uv huv₁ huv₂
    simp only [Finset.mem_filter, Finset.mem_product] at huv₁ huv₂
    exact hne (huv₁.1.1.2.symm.trans huv₂.1.1.2)

/-- Initial ordered collision bound when each read has support `≤ K`. -/
theorem initial_orderedCollisions_le {R K : ℕ} {α : Type*} [DecidableEq α]
    (S : Fin R → Finset α) (hcap : ∀ r, (S r).card ≤ K) :
    orderedCollisions S (fun _ : α => (0 : Fin 1)) ≤ K * totalMissing S := by
  unfold orderedCollisions totalMissing
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.filter_true]
  calc
    (S r).card * ((S r).card - 1) ≤ (S r).card * (S r).card :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ K * (S r).card := Nat.mul_le_mul_right _ (hcap r)

theorem greedyBitStep_contraction {R : ℕ} {α Pool H : Type*}
    [Fintype Pool] [DecidableEq Pool] [DecidableEq α] [DecidableEq H]
    (S : Fin R → Finset α) (p : α → Pool)
    (cands : Finset H) (hcands : cands.Nonempty)
    (bitOf : H → α → Bool) (num denom : ℕ)
    (hbias : ∀ u v : α, u ≠ v → p u = p v →
      (cands.filter (fun h => bitOf h u = bitOf h v)).card * denom ≤ num * cands.card) :
    ∃ hstar ∈ cands,
      orderedCollisions S (fun u => (p u, bitOf hstar u)) * denom ≤
        num * orderedCollisions S p := by
  obtain ⟨hstar, hhstar_mem, hhstar_min⟩ :=
    Finset.exists_min_image cands (fun h => orderedCollisions S (fun u => (p u, bitOf h u))) hcands
  refine ⟨hstar, hhstar_mem, ?_⟩
  have hsum_le : cands.card * (orderedCollisions S (fun u => (p u, bitOf hstar u)) * denom) ≤
      (∑ h ∈ cands, orderedCollisions S (fun u => (p u, bitOf h u))) * denom := by
    rw [← mul_assoc]
    refine Nat.mul_le_mul_right denom ?_
    calc
      cands.card * orderedCollisions S (fun u => (p u, bitOf hstar u))
          = ∑ _h ∈ cands, orderedCollisions S (fun u => (p u, bitOf hstar u)) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ h ∈ cands, orderedCollisions S (fun u => (p u, bitOf h u)) :=
            Finset.sum_le_sum fun h hh => hhstar_min h hh
  have havg : (∑ h ∈ cands, orderedCollisions S (fun u => (p u, bitOf h u))) * denom ≤
      cands.card * (num * orderedCollisions S p) := by
    simp_rw [orderedCollisions_eq_sum_pairs]
    rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    set P_r := (S r ×ˢ S r).filter (fun uv => uv.1 ≠ uv.2 ∧ p uv.1 = p uv.2)
    have hinner : ∀ h ∈ cands,
        ((S r ×ˢ S r).filter (fun uv =>
          uv.1 ≠ uv.2 ∧ (p uv.1, bitOf h uv.1) = (p uv.2, bitOf h uv.2))).card =
        ∑ uv ∈ P_r, if bitOf h uv.1 = bitOf h uv.2 then 1 else 0 := by
      intro h _
      rw [← Finset.card_filter]
      congr 1
      ext ⟨u, v⟩
      simp only [P_r, Finset.mem_filter, Prod.mk.injEq]
      tauto
    calc
      (∑ h ∈ cands, ((S r ×ˢ S r).filter (fun uv =>
          uv.1 ≠ uv.2 ∧ (p uv.1, bitOf h uv.1) = (p uv.2, bitOf h uv.2))).card) * denom
          = (∑ h ∈ cands, ∑ uv ∈ P_r, if bitOf h uv.1 = bitOf h uv.2 then 1 else 0) * denom := by
            rw [Finset.sum_congr rfl hinner]
      _ = (∑ uv ∈ P_r, ∑ h ∈ cands, if bitOf h uv.1 = bitOf h uv.2 then 1 else 0) * denom := by
            rw [Finset.sum_comm]
      _ = ∑ uv ∈ P_r, (cands.filter (fun h => bitOf h uv.1 = bitOf h uv.2)).card * denom := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun uv _ => ?_
            rw [Finset.card_filter]
      _ ≤ ∑ _uv ∈ P_r, num * cands.card := by
            refine Finset.sum_le_sum fun uv huv => ?_
            have hmem := (Finset.mem_filter.mp huv).2
            exact hbias uv.1 uv.2 hmem.1 hmem.2
      _ = P_r.card * (num * cands.card) := by rw [Finset.sum_const, smul_eq_mul]
      _ = cands.card * (num * P_r.card) := by ring
  have hcands_pos : 0 < cands.card := Finset.Nonempty.card_pos hcands
  exact Nat.le_of_mul_le_mul_left (le_trans hsum_le havg) hcands_pos

/-- Elementary `ℚ` bound: `(1 + 1 / L^2)^B ≤ 2` for `L ≥ 2` and `B ≤ L`. -/
theorem pow_one_add_inv_sq_le_two {L B : ℕ} (hL : 2 ≤ L) (hB : B ≤ L) :
    (1 + 1 / (L : ℚ) ^ 2) ^ B ≤ 2 := by
  have hL_q : (2 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  have hL_pos : (0 : ℚ) < (L : ℚ) := by linarith
  have hinv_nn : (0 : ℚ) ≤ 1 / (L : ℚ) ^ 2 := by positivity
  have h1 : (1 + 1 / (L : ℚ) ^ 2) ^ B ≤ (1 + 1 / (L : ℚ) ^ 2) ^ L :=
    pow_le_pow_right₀ (by linarith) hB
  have hinv_le1 : (1 : ℚ) / (L : ℚ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hbern : (1 : ℚ) + (L : ℚ) * (-(1 / (L : ℚ) ^ 2)) ≤ (1 + -(1 / (L : ℚ) ^ 2)) ^ L :=
    one_add_mul_le_pow (by linarith) L
  have hhalf : (1 : ℚ) / 2 ≤ (1 - 1 / (L : ℚ) ^ 2) ^ L := by
    have hsimp : (1 : ℚ) + (L : ℚ) * (-(1 / (L : ℚ) ^ 2)) = 1 - 1 / (L : ℚ) := by
      field_simp; ring
    have h12 : (1 : ℚ) / 2 ≤ 1 - 1 / (L : ℚ) := by
      have : 1 / (L : ℚ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith
      linarith
    have hsub : (1 : ℚ) + -(1 / (L : ℚ) ^ 2) = 1 - 1 / (L : ℚ) ^ 2 := by ring
    rw [hsub] at hbern
    linarith
  have hprod : (1 - 1 / (L : ℚ) ^ 2) ^ L * (1 + 1 / (L : ℚ) ^ 2) ^ L ≤ 1 := by
    rw [← mul_pow]
    have hbase : (1 - 1 / (L : ℚ) ^ 2) * (1 + 1 / (L : ℚ) ^ 2) ≤ 1 := by
      have : (1 - 1 / (L : ℚ) ^ 2) * (1 + 1 / (L : ℚ) ^ 2) = 1 - 1 / (L : ℚ) ^ 4 := by ring
      rw [this]
      have : (0 : ℚ) ≤ 1 / (L : ℚ) ^ 4 := by positivity
      linarith
    have hnn : (0 : ℚ) ≤ (1 - 1 / (L : ℚ) ^ 2) * (1 + 1 / (L : ℚ) ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    calc
      ((1 - 1 / (L : ℚ) ^ 2) * (1 + 1 / (L : ℚ) ^ 2)) ^ L ≤ 1 ^ L :=
        pow_le_pow_left₀ hnn hbase L
      _ = 1 := one_pow L
  have h2 : (1 + 1 / (L : ℚ) ^ 2) ^ L ≤ 2 := by
    have hnn : (0 : ℚ) ≤ (1 + 1 / (L : ℚ) ^ 2) ^ L := by positivity
    nlinarith
  exact le_trans h1 h2

theorem greedyLayout_nonsingleton_quarter {R K L B : ℕ} {α Pool : Type*}
    [Fintype Pool] [DecidableEq Pool]
    (S : Fin R → Finset α) (p_final : α → Pool)
    (hL : 2 ≤ L) (hB : B ≤ L) (h8K : 8 * K ≤ 2 ^ B)
    (hcontr : (orderedCollisions S p_final : ℚ) ≤
      ((1 + 1 / (L : ℚ) ^ 2) / 2) ^ B * (K * totalMissing S : ℚ)) :
    4 * nonsingletonCount S p_final ≤ totalMissing S := by
  have hns : (nonsingletonCount S p_final : ℚ) ≤ (orderedCollisions S p_final : ℚ) := by
    exact_mod_cast nonsingletonCount_le_orderedCollisions S p_final
  have hpow := pow_one_add_inv_sq_le_two hL hB
  have h8Kq : (8 : ℚ) * (K : ℚ) ≤ (2 : ℚ) ^ B := by exact_mod_cast h8K
  have h2B_pos : (0 : ℚ) < (2 : ℚ) ^ B := by positivity
  have hM_nn : (0 : ℚ) ≤ (totalMissing S : ℚ) := by positivity
  have hdiv : ((1 + 1 / (L : ℚ) ^ 2) / 2) ^ B * (K : ℚ) ≤ 1 / 4 := by
    rw [div_pow]
    have hnum : (1 + 1 / (L : ℚ) ^ 2) ^ B * (K : ℚ) ≤ 2 * (K : ℚ) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h2B_pos (by norm_num)]
    linarith
  have hq : (4 : ℚ) * (nonsingletonCount S p_final : ℚ) ≤ (totalMissing S : ℚ) := by
    have hstep : ((1 + 1 / (L : ℚ) ^ 2) / 2) ^ B * (K * totalMissing S : ℚ) ≤
        (1 / 4 : ℚ) * (totalMissing S : ℚ) := by
      have : ((1 + 1 / (L : ℚ) ^ 2) / 2) ^ B * (K * totalMissing S : ℚ) =
          (((1 + 1 / (L : ℚ) ^ 2) / 2) ^ B * (K : ℚ)) * (totalMissing S : ℚ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hdiv hM_nn
    linarith
  exact_mod_cast hq

/-! ### Two-Mark `(count, sum)` Singleton Recovery & `O(log n)` Rounds -/

/-- First mark: count of missing names of read `r` in logical pool `a`. -/
def bucketCount {R : ℕ} {Pool : Type*} [DecidableEq Pool]
    (S : Fin R → Finset ℕ) (p : ℕ → Pool) (r : Fin R) (a : Pool) : ℕ :=
  ((S r).filter (fun u => p u = a)).card

/-- Second mark: sum of missing name identifiers of read `r` in logical pool `a`. -/
def bucketSum {R : ℕ} {Pool : Type*} [DecidableEq Pool]
    (S : Fin R → Finset ℕ) (p : ℕ → Pool) (r : Fin R) (a : Pool) : ℕ :=
  ∑ u ∈ (S r).filter (fun u => p u = a), u

theorem twoMark_singleton_exact {R : ℕ} {Pool : Type*} [DecidableEq Pool]
    (S : Fin R → Finset ℕ) (p : ℕ → Pool) (r : Fin R) (a : Pool)
    (h1 : bucketCount S p r a = 1) :
    (S r).filter (fun u => p u = a) = {bucketSum S p r a} ∧
    bucketSum S p r a ∈ S r ∧ p (bucketSum S p r a) = a := by
  unfold bucketCount bucketSum at *
  rcases Finset.card_eq_one.mp h1 with ⟨u, hu⟩
  have hsum : ∑ x ∈ (S r).filter (fun x => p x = a), x = u := by rw [hu, Finset.sum_singleton]
  have hmem : u ∈ (S r).filter (fun x => p x = a) := by rw [hu]; exact Finset.mem_singleton_self u
  have hmem' := Finset.mem_filter.mp hmem
  exact ⟨by rw [hsum]; exact hu, hsum.symm ▸ hmem'.1, hsum.symm ▸ hmem'.2⟩

/-- Residual missing names after removing all singleton buckets recovered by `(count, sum)`. -/
def residualMissing {R : ℕ} {Pool : Type*} [DecidableEq Pool]
    (S : Fin R → Finset ℕ) (p : ℕ → Pool) (r : Fin R) : Finset ℕ :=
  (S r).filter (fun u => 2 ≤ bucketCount S p r (p u))

lemma sum_card_residualMissing_eq_nonsingletonCount {R : ℕ} {Pool : Type*}
    [Fintype Pool] [DecidableEq Pool]
    (S : Fin R → Finset ℕ) (p : ℕ → Pool) :
    totalMissing (residualMissing S p) = nonsingletonCount S p := by
  unfold totalMissing residualMissing nonsingletonCount bucketCount
  refine Finset.sum_congr rfl fun r _ => ?_
  have hpart : ((S r).filter (fun u => 2 ≤ ((S r).filter (fun x => p x = p u)).card)).card =
      ∑ a : Pool, (((S r).filter (fun u => 2 ≤ ((S r).filter (fun x => p x = p u)).card)).filter
        (fun u => p u = a)).card := by
    rw [Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := p) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_eq_sum_ones]
  rw [hpart]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h2 : 2 ≤ ((S r).filter (fun x => p x = a)).card
  · simp only [h2, ↓reduceIte]
    congr 1
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hu, _⟩, hpa⟩; exact ⟨hu, hpa⟩
    · rintro ⟨hu, hpa⟩; exact ⟨⟨hu, hpa.symm ▸ h2⟩, hpa⟩
  · simp only [h2, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu hpa
    have hge := (Finset.mem_filter.mp hu).2
    rw [hpa] at hge
    exact h2 hge



end TwoMarkRecovery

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


/-! # Moving the two crossing centers at smooth unit vectors

The shifted crossing supplies a lower bound on the larger of the two placement costs.
Testing it on small displacements gives the manuscript's squared dual norm inequality.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open Filter Topology
section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The limiting cost inequality for two shifted crossing factorizations, with arbitrary
centers on the two cuts. Each displayed cost accounts for one half of its symmetric placement. -/
def ShiftedCrossingCost (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y : E), ‖x‖ = 1 → ‖y‖ = 1 → ∀ t u δ : ℝ, 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 → ∀ p m : E,
    t + u ≤ max (t * ‖x - p‖ + u * ‖y - p‖ + ‖p‖ * Real.sqrt (t ^ 2 + u ^ 2 + δ))
      (t * ‖x - m‖ + u * ‖-y - m‖ + ‖m‖ * Real.sqrt (t ^ 2 + u ^ 2 - δ))

private theorem exists_positive_direction (L : E →L[ℝ] ℝ) {r : ℝ}
    (hr : 0 ≤ r) (h : r < ‖L‖) : ∃ z : E, r * ‖z‖ < L z := by
  obtain ⟨z, hz⟩ := L.exists_mul_lt_of_lt_opNorm hr h
  rw [Real.norm_eq_abs, lt_abs] at hz
  rcases hz with h | h
  · exact ⟨z, h⟩
  · exact ⟨-z, by simpa using h⟩

private theorem eventually_cost_lt {x y z : E} {f g : E →L[ℝ] ℝ} {t u r : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    (hz : r * ‖z‖ < t * f z + u * g z) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ‖ε • z‖ * r < t + u := by
  let cost (ε : ℝ) := t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε * (‖z‖ * r)
  have dx : HasDerivAt (fun ε : ℝ => ‖x - ε • z‖) (-f z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hf.hasLineDerivAt (-z)
  have dy : HasDerivAt (fun ε : ℝ => ‖y - ε • z‖) (-g z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hg.hasLineDerivAt (-z)
  have hd : HasDerivAt cost (t * -f z + u * -g z + ‖z‖ * r) 0 := by
    simpa [cost, Pi.add_def] using ((dx.const_mul t).add (dy.const_mul u)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (‖z‖ * r))
  have hs := hd.hasDerivWithinAt (s := Set.Ioi (0 : ℝ)) |>.limsup_slope_le'
    (Set.notMem_Ioi.mpr le_rfl) (show t * -f z + u * -g z + ‖z‖ * r < 0 by linarith)
  filter_upwards [hs, self_mem_nhdsWithin] with ε hε hpos
  have hp : 0 < ε := hpos
  rw [slope_def_field, sub_zero, div_lt_iff₀ hp, zero_mul, sub_lt_zero] at hε
  simpa [cost, norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_assoc, hx, hy] using hε

/-- Equation (crossing-dual) at the smooth unit vectors. A failed inequality provides
a single shift and directions along which both placement costs strictly decrease. -/
theorem ShiftedCrossingCost.smooth_dual {x y : E} {f g : E →L[ℝ] ℝ}
    (cost : ShiftedCrossingCost E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  let A := ‖t • f + u • g‖
  let B := ‖t • f - u • g‖
  let S := t ^ 2 + u ^ 2
  have htf : ‖t • f‖ ≤ t := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using
      mul_le_mul_of_nonneg_left (hf.le_of_lipschitz lipschitzWith_one_norm) ht.le
  have hug : ‖u • g‖ ≤ u := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hu] using
      mul_le_mul_of_nonneg_left (hg.le_of_lipschitz lipschitzWith_one_norm) hu.le
  have hA : A ≤ t + u := (norm_add_le _ _).trans (add_le_add htf hug)
  have hB : B ≤ t + u := (norm_sub_le _ _).trans (add_le_add htf hug)
  have hA₀ : 0 ≤ A := norm_nonneg _
  have hB₀ : 0 ≤ B := norm_nonneg _
  have hA₂ : A ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ A) hA, sq_nonneg (t-u)]
  have hB₂ : B ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ B) hB, sq_nonneg (t-u)]
  change A ^ 2 + B ^ 2 ≤ 2 * S
  by_contra! hfail
  let δ := (A ^ 2 - B ^ 2) / 2
  have hmin : -S < δ := by dsimp [δ]; linarith
  have hmax : δ < S := by dsimp [δ]; linarith
  have hplus : Real.sqrt (S + δ) < A := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S + δ by linarith), show S + δ < A ^ 2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S + δ)]
  have hminus : Real.sqrt (S - δ) < B := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S - δ by linarith), show S - δ < B ^ 2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S - δ)]
  obtain ⟨p, hp⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hplus
  obtain ⟨m, hm⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hminus
  have hg' : HasFDerivAt (‖·‖) (-g) (-y) := by
    simpa using hg.hasFDerivAt_norm_smul_neg (show (-1 : ℝ) < 0 by norm_num)
  have ep := eventually_cost_lt hx hy hf hg (t := t) (u := u) (z := p) (by simpa using hp)
  have em := eventually_cost_lt hx (norm_neg y ▸ hy) hf hg' (t := t) (u := u) (z := m)
    (by simpa [sub_eq_add_neg] using hm)
  obtain ⟨ε, h₁, h₂⟩ := (ep.and em).exists
  exact (not_lt_of_ge (cost x y hx hy t u δ ht hu hmin hmax (ε • p) (ε • m)))
    (max_lt h₁ h₂)

end

end

end SpectralBooks
end LinearAlgebra
end OAI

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


/-! # Norming by derivatives of the norm

The derivative of a norm at any nonzero differentiability point also occurs
at the normalization of that point. In finite dimension these derivatives
approximate the norm of every vector from below.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of the norm at its differentiable unit vectors. -/
def smoothNormDerivatives (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E →L[ℝ] ℝ) :=
  {f | ∃ x : E, ‖x‖ = 1 ∧ HasFDerivAt (fun z : E => ‖z‖) f x}

theorem smoothNormDerivatives_norm_le_one {f : E →L[ℝ] ℝ}
    (hf : f ∈ smoothNormDerivatives E) : ‖f‖ ≤ 1 := by
  obtain ⟨x, _, hx⟩ := hf
  rw [← hx.fderiv]
  exact NNReal.coe_one ▸ norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := E))

theorem exists_smoothNormDerivative_gt [FiniteDimensional ℝ E] [Nontrivial E]
    (v : E) {r : ℝ} (hr : r < ‖v‖) :
    ∃ f ∈ smoothNormDerivatives E, r < f v := by
  obtain ⟨x, hxv, hx⟩ := Metric.dense_iff.mp (dense_differentiableAt_norm (E := E))
    v ((‖v‖ - r) / 2) (by linarith)
  change DifferentiableAt ℝ (fun z : E => ‖z‖) x at hx
  have hx0 : x ≠ 0 := fun h => not_differentiableAt_norm_zero E (h ▸ hx)
  let f := fderiv ℝ (fun z : E => ‖z‖) x
  have hmem : f ∈ smoothNormDerivatives E :=
    ⟨‖x‖⁻¹ • x, norm_smul_inv_norm (𝕜 := ℝ) hx0,
      hx.hasFDerivAt.hasFDerivAt_norm_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hx0))⟩
  refine ⟨f, hmem, ?_⟩
  have hdiff : f (x - v) ≤ ‖x - v‖ := calc
    f (x - v) ≤ ‖f (x - v)‖ := le_norm_self _
    _ ≤ ‖f‖ * ‖x - v‖ := f.le_opNorm _
    _ ≤ 1 * ‖x - v‖ := by gcongr; exact smoothNormDerivatives_norm_le_one hmem
    _ = ‖x - v‖ := one_mul _
  rw [map_sub, show f x = ‖x‖ from hx.fderiv_norm_self] at hdiff
  rw [Metric.mem_ball, dist_eq_norm] at hxv
  have htri := norm_sub_norm_le v x
  rw [norm_sub_rev] at htri
  linarith

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # The closed convex hull of norming functionals

In finite dimension every linear functional on the dual is evaluation at a
vector. Separation then shows that the dual unit ball is contained in the
closed convex hull of any family which recovers the norm pointwise.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem mem_closure_convexHull_of_norming {S : Set (E →L[ℝ] ℝ)}
    (hS : ∀ x : E, ∀ r < ‖x‖, ∃ g ∈ S, r < g x) {f : E →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1) :
    f ∈ closure (convexHull ℝ S) := by
  by_contra hout
  obtain ⟨L, r, hsep, hr⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ S).closure isClosed_closure hout
  let L' : Module.Dual ℝ (Module.Dual ℝ E) :=
    L.toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap
  let x := (Module.evalEquiv ℝ E).symm L'
  have heval (g : E →L[ℝ] ℝ) : g x = L g :=
    Module.apply_evalEquiv_symm_apply ℝ E g.toLinearMap L'
  have hfx : f x ≤ ‖x‖ := calc
    f x ≤ ‖f x‖ := le_abs_self _
    _ ≤ 1 * ‖x‖ := f.le_of_opNorm_le hf x
    _ = ‖x‖ := one_mul _
  rw [← heval f] at hr
  obtain ⟨g, hg, hrg⟩ := hS x r (hr.trans_le hfx)
  rw [heval g] at hrg
  exact (hsep g (subset_closure (subset_convexHull ℝ S hg))).not_gt hrg

end SpectralBooks
end LinearAlgebra
end OAI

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
# Extending the crossing inequality to the dual ball

For fixed weights the sum of the squared norms on the two crossing cuts is jointly
convex and continuous. It therefore obeys any uniform bound on the product
of the closed convex hulls of the test functionals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A uniform crossing bound on test vectors extends to their closed convex hull. -/
theorem crossingBound_closure_convexHull (S : Set E) (t u C : ℝ)
    (h : ∀ f ∈ S, ∀ g ∈ S, ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ C)
    {f g : E} (hf : f ∈ closure (convexHull ℝ S)) (hg : g ∈ closure (convexHull ℝ S)) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ C := by
  let plus : E × E →ₗ[ℝ] E := t • LinearMap.fst ℝ E E + u • LinearMap.snd ℝ E E
  let minus : E × E →ₗ[ℝ] E := t • LinearMap.fst ℝ E E - u • LinearMap.snd ℝ E E
  let A := {p : E × E | ‖t • p.1 + u • p.2‖ ^ 2 + ‖t • p.1 - u • p.2‖ ^ 2 ≤ C}
  have hsq : ConvexOn ℝ univ (fun x : E ↦ ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  have hplus : ConvexOn ℝ univ (fun p : E × E ↦ ‖plus p‖ ^ 2) := hsq.comp_linearMap plus
  have hminus : ConvexOn ℝ univ (fun p : E × E ↦ ‖minus p‖ ^ 2) := hsq.comp_linearMap minus
  have hc : Convex ℝ A := by
    simpa [A, plus, minus] using (hplus.add hminus).convex_le C
  have hclosed : IsClosed A := isClosed_le (by fun_prop) continuous_const
  have hp : (f, g) ∈ closure (convexHull ℝ (S ×ˢ S)) := by
    rw [convexHull_prod, closure_prod_eq]
    exact ⟨hf, hg⟩
  exact closure_minimal (convexHull_min (fun p hp ↦ h p.1 hp.1 p.2 hp.2) hc) hclosed hp

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- The dual unit ball is the closed convex hull of the derivatives at smooth unit vectors. -/
theorem closure_convexHull_smoothNormDerivatives :
    closure (convexHull ℝ (smoothNormDerivatives E)) = Metric.closedBall 0 1 := by
  apply Subset.antisymm
  · apply closure_minimal _ Metric.isClosed_closedBall
    apply convexHull_min _ (convex_closedBall ..)
    intro f hf
    simpa using smoothNormDerivatives_norm_le_one hf
  · exact fun _ hf ↦ mem_closure_convexHull_of_norming
      (fun x _ hr ↦ exists_smoothNormDerivative_gt x hr) (by simpa using hf)

/-- The crossing-dual inequality at smooth unit vectors controls all dual vectors
of norm at most one, with the same weights and bound. -/
theorem dualBall_crossingBound_of_smooth (t u : ℝ)
    (h : ∀ (x y : E) (f g : E →L[ℝ] ℝ), ‖x‖ = 1 → ‖y‖ = 1 →
      HasFDerivAt (fun z : E ↦ ‖z‖) f x → HasFDerivAt (fun z : E ↦ ‖z‖) g y →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2))
    (f g : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  apply crossingBound_closure_convexHull (smoothNormDerivatives E) t u
  · rintro a ⟨x, hx, ha⟩ b ⟨y, hy, hb⟩
    exact h x y a b hx hy ha hb
  · simpa [closure_convexHull_smoothNormDerivatives] using hf
  · simpa [closure_convexHull_smoothNormDerivatives] using hg

end SpectralBooks
end LinearAlgebra
end OAI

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


/-! # Recovering the norm from the dual parallelogram bound -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Applying the upper parallelogram bound to the two diagonals recovers its reverse. -/
theorem parallelogram_eq_of_le (h : ∀ a b : V,
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) (x y : V) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  refine le_antisymm (h x y) ?_
  have h' := h (x + y) (x - y)
  have hp : x + y + (x - y) = (2 : ℝ) • x := by rw [two_smul]; abel
  have hm : x + y - (x - y) = (2 : ℝ) • y := by rw [two_smul]; abel
  rw [hp, hm, norm_smul, norm_smul, Real.norm_ofNat] at h'
  linarith

/-- The dual parallelogram bound forces the original norm to come from a real inner product.
The Hahn–Banach embedding into the bidual followed by inverse Riesz is an isometry into
the dual with its Jordan–von Neumann inner product. -/
theorem innerProductSpace_of_dualParallelogramLe
    (h : ∀ a b : StrongDual ℝ V,
      ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) :
    Nonempty (InnerProductSpace ℝ V) := by
  let : InnerProductSpace ℝ (StrongDual ℝ V) :=
    InnerProductSpace.ofNorm ℝ fun a b ↦ by simpa [sq] using parallelogram_eq_of_le h a b
  let j := NormedSpace.inclusionInDoubleDualLi (E := V) ℝ
  let r := (InnerProductSpace.toDual ℝ (StrongDual ℝ V)).symm
  refine ⟨InnerProductSpace.ofNorm ℝ fun x y ↦ ?_⟩
  simpa only [← r.map_add, ← r.map_sub, ← j.map_add, ← j.map_sub,
    LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
    using parallelogram_law_with_norm_mul ℝ (r (j x)) (r (j y))

/-- The positive-weight bound on the dual unit ball gives the full-norm inequality
by normalizing the two nonzero functionals separately. -/
theorem innerProductSpace_of_dualBallParallelogramLe
    (h : ∀ (t u : ℝ), 0 < t → 0 < u → ∀ f g : StrongDual ℝ V, ‖f‖ ≤ 1 → ‖g‖ ≤ 1 →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2)) :
    Nonempty (InnerProductSpace ℝ V) := by
  apply innerProductSpace_of_dualParallelogramLe
  intro a b
  by_cases ha : a = 0
  · subst a; simp; linarith
  by_cases hb : b = 0
  · subst b; simp; linarith
  have normed (v : StrongDual ℝ V) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hv)]
  simpa [smul_smul, norm_ne_zero_iff.mpr ha, norm_ne_zero_iff.mpr hb] using
    h ‖a‖ ‖b‖ (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
      (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) (normed a ha) (normed b hb)

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # Finite metric configurations for spectral norm rigidity -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Every finite labeled configuration of `E` occurs isometrically in `X`. -/
def FiniteMetricModel (X E : Type*) [PseudoMetricSpace X] [PseudoMetricSpace E] : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → E), ∃ q : I → X, ∀ i j, dist (q i) (q j) = dist (p i) (p j)

/-- The finite-configuration form of the manuscript's norm rigidity criterion.
Translations into the sector let us use scale one here. -/
def SectorNormRigidity (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    FiniteMetricModel X E → Nonempty (InnerProductSpace ℝ E)

/-- A separate positive scale is allowed for each finite configuration. -/
def ScaledFiniteMetricModel (X E : Type*) [PseudoMetricSpace X] [PseudoMetricSpace E] : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → E), ∃ c : ℝ, 0 < c ∧ ∃ q : I → X,
    ∀ i j, dist (q i) (q j) = c * dist (p i) (p j)


end SpectralBooks
end LinearAlgebra
end OAI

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
# Comparing affine chords with parallel displacements

Contract one chord toward a center chosen to land its initial point at the
interior base of the other chord. At a sufficiently small scale this center
lies in the parameter domain, so Busemann convexity compares the two speeds.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set Filter
open scoped Topology

variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : Set E} (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q))

include hseg hcon

/-- Comparing proportional chords when the chord on the left starts in the interior. -/
theorem convex_chord_dist_le {p q r s : E} (hp : p ∈ interior C)
    (hq : q ∈ C) (hr : r ∈ C) (hs : s ∈ C) {c : ℝ} (hc : 0 < c)
    (he : q - p = c • (s - r)) : dist (H p) (H q) ≤ c * dist (H r) (H s) := by
  let z (t : ℝ) := (1-t)⁻¹ • (p - t • r)
  have hcont : ContinuousAt z 0 := by dsimp [z]; fun_prop (disch := norm_num)
  have hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ C := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply hcont (mem_interior_iff_mem_nhds.1 ?_)
    simpa [z] using hp
  have ht₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  have htc : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < c :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc)
  have ht₀ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hz,ht₁,htc,ht₀⟩ := (hz.and (ht₁.and (htc.and ht₀))).exists
  have hbase : (1-t) • z t + t • r = p := by
    simp [z, smul_smul, sub_ne_zero.mpr ht₁.ne']
  have htI : t / c ∈ Icc 0 1 := ⟨div_nonneg ht₀.le hc.le, (div_le_one hc).2 htc.le⟩
  have htq : (t / c) • (q - p) = t • (s - r) := by
    rw [he, smul_smul, div_mul_cancel₀ _ hc.ne']
  have hend : (1-t) • z t + t • s = (1 - t/c) • p + (t/c) • q := by
    calc
      (1-t) • z t + t • s = ((1-t) • z t + t • r) + t • (s-r) := by rw [smul_sub]; abel
      _ = p + (t / c) • (q - p) := by rw [hbase, htq]
      _ = _ := by rw [smul_sub, sub_smul, one_smul]; abel
  have h := hcon (z t) hz r hr s hs t ⟨ht₀.le,ht₁.le⟩
  rw [hbase, hend, hseg p (interior_subset hp) q hq _ htI] at h
  have h' := mul_le_mul_of_nonneg_left h hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h'
  apply le_of_mul_le_mul_left _ ht₀
  convert h' using 1
  ring

/-- Proportional chords with both bases in the interior have equal rescaled lengths. -/
theorem convex_chord_dist_eq {p q r s : E} (hp : p ∈ interior C)
    (hq : q ∈ C) (hr : r ∈ interior C) (hs : s ∈ C) {c : ℝ} (hc : 0 < c)
    (he : q - p = c • (s-r)) : dist (H p) (H q) = c * dist (H r) (H s) := by
  refine le_antisymm (convex_chord_dist_le H hseg hcon hp hq (interior_subset hr) hs hc he) ?_
  have he' : s - r = c⁻¹ • (q-p) := by rw [he, inv_smul_smul₀ hc.ne']
  have h := convex_chord_dist_le H hseg hcon hr hs (interior_subset hp) hq (inv_pos.mpr hc) he'
  simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_le_mul_of_nonneg_left h hc.le

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-!
# Extending a seminorm description from the interior

Moving both endpoints toward a fixed interior point gives interior chords.
Their image endpoints tend to the original endpoints by the constant-speed law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]

/-- An affine constant-speed map on a convex set with nonempty interior inherits
the interior seminorm distance formula on every chord of the set. -/
theorem convex_chord_dist_boundary {C : Set E} (hC : Convex ℝ C)
    (hI : (interior C).Nonempty) (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1-t) • p + t • q)) = t * dist (H p) (H q))
    (N : Seminorm ℝ E) (hN : ∀ p ∈ interior C, ∀ q ∈ interior C,
      dist (H p) (H q) = N (p-q)) :
    ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) := by
  obtain ⟨o, ho⟩ := hI
  let chord (x : E) (t : ℝ) := (1-t) • x + t • o
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hzero : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim (x : E) (hx : x ∈ C) :
      Tendsto (fun t ↦ H (chord x t)) (𝓝[>] 0) (𝓝 (H x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := hzero.mul_const (dist (H x) (H o))
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [hsmall] with t ht
    exact (hseg x hx o (interior_subset ho) t ⟨ht.1.le, ht.2.le⟩).symm.trans (dist_comm _ _)
  have hint (x : E) (hx : x ∈ C) (t : ℝ) (ht : t ∈ Ioo 0 1) :
      chord x t ∈ interior C :=
    hC.openSegment_self_interior_subset_interior hx ho
      ⟨1-t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel _ _, rfl⟩
  intro p hp q hq
  have hnorm := ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).mul_const (N (p-q))
  apply tendsto_nhds_unique ((hlim p hp).dist (hlim q hq))
  simp only [sub_zero, one_mul] at hnorm
  apply hnorm.congr'
  filter_upwards [hsmall] with t ht
  rw [hN _ (hint p hp t ht) _ (hint q hq t ht)]
  simp only [chord, add_sub_add_right_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]

end SpectralBooks
end LinearAlgebra
end OAI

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
# A seminorm from parallel chords of a convex domain

An interior neighborhood contains a homothetic copy of each finite
configuration. Proportionality for parallel chords makes the rescaled distance
independent of the copy and turns the triangle inequality into subadditivity.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]

private theorem seminorm_of_interior_chords {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (H : E → X)
    (hchord : ∀ {p q r s : E}, p ∈ U → q ∈ U → r ∈ U → s ∈ U →
      ∀ {c : ℝ}, 0 < c → q - p = c • (s - r) → dist (H p) (H q) = c * dist (H r) (H s)) :
    ∃ N : Seminorm ℝ E, ∀ p ∈ U, ∀ q ∈ U, dist (H p) (H q) = N (p - q) := by
  classical
  obtain ⟨o, ho⟩ := hne
  have shrink (v : E) : ∀ᶠ t : ℝ in 𝓝[>] 0, o + t • v ∈ U := by
    have hlim : Tendsto (fun t : ℝ ↦ o + t • v) (𝓝[>] 0) (𝓝 o) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).smul_const v).const_add o
    exact hlim (hU.mem_nhds ho)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  choose k hk hkU using fun v ↦ (hpos.and (shrink v)).exists
  let f (v : E) := dist (H o) (H (o + k v • v)) / k v
  have rep {p q : E} (hp : p ∈ U) (hq : q ∈ U) {c : ℝ} (hc : 0 < c) (v : E)
      (he : q - p = c • v) : dist (H p) (H q) = c * f v := by
    calc
      _ = (c / k v) * dist (H o) (H (o + k v • v)) := by
        apply hchord hp hq ho (hkU v) (div_pos hc (hk v))
        rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (hk v).ne', he]
      _ = _ := by dsimp [f]; ring
  have fzero : f 0 = 0 := by simp [f]
  have fneg (v : E) : f (-v) = f v := by
    have h := rep (hkU v) ho (hk v) (-v) (by simp)
    rw [dist_comm, rep ho (hkU v) (hk v) v (by simp)] at h
    exact (mul_left_cancel₀ (hk v).ne' h).symm
  have fpos (a : ℝ) (ha : 0 < a) (v : E) : f (a • v) = a * f v := by
    let t := k (a • v)
    have ht : 0 < t := hk _
    have h : o + t • (a • v) ∈ U := hkU _
    have hd := rep ho h ht (a • v) (by simp)
    rw [rep ho h (mul_pos ht ha) v (by rw [add_sub_cancel_left, smul_smul]), mul_assoc] at hd
    exact (mul_left_cancel₀ ht.ne' hd).symm
  have fadd (v w : E) : f (v + w) ≤ f v + f w := by
    obtain ⟨t, ht, hv, hvw⟩ := (hpos.and ((shrink v).and (shrink (v+w)))).exists
    have hd := dist_triangle (H o) (H (o+t • v)) (H (o+t • (v+w)))
    rw [rep ho hvw ht (v+w) (by simp), rep ho hv ht v (by simp),
      rep hv hvw ht w (by simp [smul_add]), ← mul_add] at hd
    exact le_of_mul_le_mul_left hd ht
  refine ⟨Seminorm.of f fadd (fun a v ↦ ?_), fun p hp q hq ↦ ?_⟩
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · have h := fpos (-a) (neg_pos.mpr ha) v
      rw [neg_smul, fneg] at h
      simpa [Real.norm_eq_abs, abs_of_neg ha] using h
    · simp [fzero]
    · rw [Real.norm_of_nonneg ha.le, fpos a ha]
  · change dist (H p) (H q) = f (p-q)
    rw [dist_comm]
    simpa using rep hq hp zero_lt_one (p-q) (by simp)

/-- A constant-speed affine parametrization of a convex domain with nonempty
interior in a Busemann convex space induces a seminorm on its difference space. -/
theorem convex_seminorm_of_affine {C : Set E} (hC : Convex ℝ C)
    (hI : (interior C).Nonempty) (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q)) :
    ∃ N : Seminorm ℝ E, ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) := by
  obtain ⟨N, hN⟩ := seminorm_of_interior_chords isOpen_interior hI H
    (fun {_ _ _ _} hp hq hr hs {_} hc he ↦ convex_chord_dist_eq H hseg hcon hp (interior_subset hq)
      hr (interior_subset hs) hc he)
  exact ⟨N, convex_chord_dist_boundary hC hI H hseg N hN⟩

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # The seminorm on the parameter quadrant of an unbounded sector -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set

variable {X : Type*} [PseudoMetricSpace X]

/-- The distance on a Busemann convex affine sector extends to a seminorm
on the difference space of its parameters. -/
theorem quadrant_seminorm_of_affine (H : (ℝ × ℝ) → X)
    (hseg : ∀ p q : ℝ × ℝ, 0 ≤ p → 0 ≤ q → ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z p q : ℝ × ℝ, 0 ≤ z → 0 ≤ p → 0 ≤ q → ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q)) :
    ∃ N : Seminorm ℝ (ℝ × ℝ), ∀ p q, 0 ≤ p → 0 ≤ q → dist (H p) (H q) = N (p - q) := by
  have hC : Convex ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    (convex_Ici _).prod (convex_Ici _)
  have hI : (interior (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))).Nonempty := by
    refine ⟨(1,1), ?_⟩
    rw [interior_prod_eq, interior_Ici]
    change 0 < (1 : ℝ) ∧ 0 < (1 : ℝ)
    norm_num
  obtain ⟨N, hN⟩ := convex_seminorm_of_affine hC hI H
    (fun p hp q hq ↦ hseg p q hp hq) (fun z hz p hp q hq ↦ hcon z p q hz hp hq)
  exact ⟨N, fun p q hp hq ↦ hN p hp q hq⟩

end SpectralBooks
end LinearAlgebra
end OAI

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
# The Euclidean distance identity in a seminormed sector

After taking the separated quotient of the sector seminorm, every finite
configuration of this normed space can be translated into the positive
quadrant. Consequently the manuscript's finite-configuration norm rigidity
criterion applies even when the sector has a kernel.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

private theorem finite_translate_quadrant {I : Type} [Fintype I] (p : I → ℝ × ℝ) :
    ∃ k : ℝ × ℝ, ∀ i, 0 ≤ p i + k := by
  classical
  refine ⟨(∑ i, |(p i).1|, ∑ i, |(p i).2|), fun i ↦ ⟨?_, ?_⟩⟩
  · have hs : |(p i).1| ≤ ∑ j, |(p j).1| := Finset.single_le_sum
      (fun j _ ↦ abs_nonneg (p j).1) (Finset.mem_univ i)
    change 0 ≤ (p i).1 + ∑ j, |(p j).1|
    linarith [neg_le_abs (p i).1]
  · have hs : |(p i).2| ≤ ∑ j, |(p j).2| := Finset.single_le_sum
      (fun j _ ↦ abs_nonneg (p j).2) (Finset.mem_univ i)
    change 0 ≤ (p i).2 + ∑ j, |(p j).2|
    linarith [neg_le_abs (p i).2]

private theorem seminorm_sq_of_quotient_rigidity {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (N : Seminorm ℝ V)
    (hquot : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (π : V →ₗ[ℝ] E), Function.Surjective π → (∀ z, ‖π z‖ = N z) →
      Nonempty (InnerProductSpace ℝ E))
    (x y : V) (s t : ℝ) :
    N (s • x - t • y) ^ 2 = s ^ 2 * N x ^ 2 + t ^ 2 * N y ^ 2 +
      s * t * (N (x-y) ^ 2 - N x ^ 2 - N y ^ 2) := by
  classical
  let := N.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℝ V := ⟨fun a z ↦ (map_smul_eq_mul N a z).le⟩
  let E := SeparationQuotient V
  let π : V →ₗ[ℝ] E := (SeparationQuotient.mkCLM ℝ V).toLinearMap
  have hπ : Function.Surjective π := SeparationQuotient.surjective_mk
  let : FiniteDimensional ℝ E := FiniteDimensional.of_surjective π hπ
  have hnorm (z : V) : ‖π z‖ = N z := rfl
  have hpar : ∀ x y : E, ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ =
      2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
    let : InnerProductSpace ℝ E := (hquot E π hπ hnorm).some
    exact parallelogram_law_with_norm_mul ℝ
  let : InnerProductSpace ℝ E := InnerProductSpace.ofNorm ℝ hpar
  simp only [← hnorm, map_sub, map_smul, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, mul_pow, sq_abs]
  ring

/-- Polarization of the sector seminorm. The expression at the right permits
computing the cosine coefficient from the three distances at parameter one. -/
theorem quadrant_seminorm_sq_of_rigidity {X : Type*} [MetricSpace X]
    (hX : SectorNormRigidity X) (H : ℝ × ℝ → X) (N : Seminorm ℝ (ℝ × ℝ))
    (hN : ∀ p q, 0 ≤ p → 0 ≤ q → dist (H p) (H q) = N (p - q))
    (x y : ℝ × ℝ) (s t : ℝ) :
    N (s • x - t • y) ^ 2 = s ^ 2 * N x ^ 2 + t ^ 2 * N y ^ 2 +
      s * t * (N (x-y) ^ 2 - N x ^ 2 - N y ^ 2) := by
  classical
  apply seminorm_sq_of_quotient_rigidity N _ x y s t
  intro E _ _ _ π hπ hnorm
  apply hX E
  intro I _ p
  choose v hv using fun i ↦ hπ (p i)
  obtain ⟨k, hk⟩ := finite_translate_quadrant v
  refine ⟨fun i ↦ H (v i + k), fun i j ↦ ?_⟩
  rw [hN _ _ (hk i) (hk j), add_sub_add_right_eq_sub, ← hv, ← hv, dist_eq_norm,
    ← map_sub, hnorm]


end SpectralBooks
end LinearAlgebra
end OAI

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


/-! # Endpoint couplings in the exterior-algebra wire decomposition

The exponent table records the four placements of two marked indices. Splitting
the first index reduces the range of the two column gaps by an exact factor
of two in each child. Consequently the independent endpoint cost at each leaf
is controlled by the cost of any coupling of the initial marginals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

abbrev EndpointTable := Fin 2 → Fin 2 → ℝ

namespace EndpointTable

noncomputable section

/-- Endpoint masses of a point at fraction `u` along an interval. -/
def bernoulliWeight (u : ℝ) : Fin 2 → ℝ := ![1 - u, u]

/-- Product distribution of the two endpoint choices. -/
def independent (u v : ℝ) : EndpointTable := fun i j ↦ bernoulliWeight u i * bernoulliWeight v j

/-- Cost of the endpoint coupling `w` on the table `N`. -/
def cost (w N : EndpointTable) : ℝ := ∑ i, ∑ j, w i j * N i j

/-- A coupling of the two prescribed Bernoulli distributions. -/
structure IsCoupling (w : EndpointTable) (u v : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ w i j
  row_sum : ∀ i, ∑ j, w i j = bernoulliWeight u i
  col_sum : ∀ j, ∑ i, w i j = bernoulliWeight v j

theorem independent_isCoupling {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    IsCoupling (independent u v) u v := by
  have hnonneg {a : ℝ} (ha : a ∈ Set.Icc 0 1) (i : Fin 2) : 0 ≤ bernoulliWeight a i := by
    fin_cases i
    · exact sub_nonneg.mpr ha.2
    · exact ha.1
  refine ⟨fun i j ↦ mul_nonneg (hnonneg hu i) (hnonneg hv j), ?_, ?_⟩
  · intro i
    change (∑ j, bernoulliWeight u i * bernoulliWeight v j) = _
    rw [← Finset.mul_sum]
    simp [Fin.sum_univ_two, bernoulliWeight]
  · intro j
    change (∑ i, bernoulliWeight u i * bernoulliWeight v j) = _
    rw [← Finset.sum_mul]
    simp [Fin.sum_univ_two, bernoulliWeight]

/-- The coupling supported on synchronized choices of endpoints. -/
def synchronized (u : ℝ) : EndpointTable := fun i j ↦ if i = j then bernoulliWeight u i else 0

theorem synchronized_isCoupling {u : ℝ} (hu : u ∈ Set.Icc 0 1) : IsCoupling (synchronized u) u u := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold synchronized
    split_ifs
    · fin_cases i
      · exact sub_nonneg.mpr hu.2
      · exact hu.1
    · rfl
  · intro i
    simp [synchronized]
  · intro j
    simp [synchronized]

theorem cost_synchronized (u : ℝ) (M : EndpointTable) :
    cost (synchronized u) M = (1-u) * M 0 0 + u * M 1 1 := by
  simp [cost, Fin.sum_univ_two, synchronized, bernoulliWeight]

/-- Difference of the upper and lower entries in a column. -/
def gap (N : EndpointTable) (j : Fin 2) : ℝ := N 0 j - N 1 j

/-- Width of the two column gaps. -/
def width (N : EndpointTable) : ℝ := |gap N 0 - gap N 1|

/-- The threshold for the two exterior levels at a node. -/
def midpoint (N : EndpointTable) : ℝ := (gap N 0 + gap N 1) / 2

/-- Exponent tables of the two children in the exterior decomposition. -/
def plus (N : EndpointTable) : EndpointTable := ![fun j ↦ min (N 0 j) (N 1 j + midpoint N), N 1]

def minus (N : EndpointTable) : EndpointTable := ![N 0, fun j ↦ min (N 1 j) (N 0 j - midpoint N)]

theorem plus_le (N : EndpointTable) : plus N ≤ N := by
  intro i j
  fin_cases i
  · exact min_le_left _ _
  · rfl

theorem minus_le (N : EndpointTable) : minus N ≤ N := by
  intro i j
  fin_cases i
  · rfl
  · exact min_le_left _ _

theorem gap_plus (N : EndpointTable) (j : Fin 2) : gap (plus N) j = min (gap N j) (midpoint N) := by
  change min (N 0 j) (N 1 j + midpoint N) - N 1 j = _
  rw [← min_sub_sub_right, add_sub_cancel_left]
  rfl

theorem gap_minus (N : EndpointTable) (j : Fin 2) : gap (minus N) j = max (gap N j) (midpoint N) := by
  change N 0 j - min (N 1 j) (N 0 j - midpoint N) = _
  rw [← max_sub_sub_left, sub_sub_cancel]
  rfl

private theorem midpoint_width (x y : ℝ) :
    |min x ((x+y)/2) - min y ((x+y)/2)| = |x-y| / 2 ∧
    |max x ((x+y)/2) - max y ((x+y)/2)| = |x-y| / 2 := by
  rcases le_total x y with h | h
  · have hx : x ≤ (x+y)/2 := by linarith
    have hy : (x+y)/2 ≤ y := by linarith
    rw [min_eq_left hx, min_eq_right hy, max_eq_right hx, max_eq_left hy,
      abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr hy),
      abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> ring
  · have hx : (x+y)/2 ≤ x := by linarith
    have hy : y ≤ (x+y)/2 := by linarith
    rw [min_eq_right hx, min_eq_left hy, max_eq_left hx, max_eq_right hy,
      abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg (sub_nonneg.mpr hy),
      abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> ring

theorem width_plus (N : EndpointTable) : width (plus N) = width N / 2 := by
  simpa only [width, gap_plus, midpoint] using (midpoint_width (gap N 0) (gap N 1)).1

theorem width_minus (N : EndpointTable) : width (minus N) = width N / 2 := by
  simpa only [width, gap_minus, midpoint] using (midpoint_width (gap N 0) (gap N 1)).2

/-- The mixed difference is the only part of the table detected by changing
a coupling while keeping its marginals. -/
theorem cost_sub_cost {w π : EndpointTable} {u v : ℝ} (hw : IsCoupling w u v)
    (hπ : IsCoupling π u v) (N : EndpointTable) :
    cost w N - cost π N = (w 0 0 - π 0 0) * (gap N 0 - gap N 1) := by
  have hr0 := (hw.row_sum 0).trans (hπ.row_sum 0).symm
  have hr1 := (hw.row_sum 1).trans (hπ.row_sum 1).symm
  have hc0 := (hw.col_sum 0).trans (hπ.col_sum 0).symm
  simp only [Fin.sum_univ_two] at hr0 hr1 hc0
  have h01 : w 0 1 = π 0 1 - (w 0 0 - π 0 0) := by linarith
  have h10 : w 1 0 = π 1 0 - (w 0 0 - π 0 0) := by linarith
  have h11 : w 1 1 = π 1 1 + (w 0 0 - π 0 0) := by linarith
  simp only [cost, Fin.sum_univ_two, gap, h01, h10, h11]
  ring

theorem cost_le_cost_add_width {w π : EndpointTable} {u v : ℝ} (hw : IsCoupling w u v)
    (hπ : IsCoupling π u v) (hu : 0 ≤ u) (N : EndpointTable) :
    cost w N ≤ cost π N + width N := by
  have hbound {p : EndpointTable} (hp : IsCoupling p u v) : p 0 0 ≤ 1 := by
    have h := hp.row_sum 0
    simp [Fin.sum_univ_two, bernoulliWeight] at h
    linarith [hp.nonneg 0 1]
  have ha : |w 0 0 - π 0 0| ≤ 1 := abs_le.mpr
    ⟨by linarith [hw.nonneg 0 0, hbound hπ], by linarith [hπ.nonneg 0 0, hbound hw]⟩
  have h : |cost w N - cost π N| ≤ width N := by
    rw [cost_sub_cost hw hπ, abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans_eq (one_mul _)
  linarith [(abs_le.mp h).2]

theorem cost_mono {π : EndpointTable} {u v : ℝ} (hπ : IsCoupling π u v) {M N : EndpointTable}
    (h : M ≤ N) : cost π M ≤ cost π N :=
  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (h i j) (hπ.nonneg i j)



theorem cost_independent (u v : ℝ) (N : EndpointTable) :
    cost (independent u v) N =
      (1-u)*(1-v)*N 0 0 + (1-u)*v*N 0 1 + u*(1-v)*N 1 0 + u*v*N 1 1 := by
  simp [Fin.sum_univ_two, cost, independent, bernoulliWeight, add_assoc]

/-- The initial gap bound follows from the two triangle inequalities for an
endpoint wire, and remains valid through all splits. -/
def GapBound (t : ℝ) (N : EndpointTable) : Prop := ∀ j, |gap N j| ≤ t

theorem GapBound.midpoint_le {N : EndpointTable} {t : ℝ} (h : GapBound t N) :
    |midpoint N| ≤ t := by
  have h0 := abs_le.mp (h 0)
  have h1 := abs_le.mp (h 1)
  unfold midpoint
  exact abs_le.mpr ⟨by linarith, by linarith⟩


theorem GapBound.plus {N : EndpointTable} {t : ℝ} (h : GapBound t N) : GapBound t N.plus := by
  intro j
  rw [gap_plus]
  obtain ⟨hlo, hhi⟩ := abs_le.mp (h j)
  exact abs_le.mpr ⟨le_min hlo (abs_le.mp h.midpoint_le).1, (min_le_left _ _).trans hhi⟩

theorem GapBound.minus {N : EndpointTable} {t : ℝ} (h : GapBound t N) : GapBound t N.minus := by
  intro j
  rw [gap_minus]
  obtain ⟨hlo, hhi⟩ := abs_le.mp (h j)
  exact abs_le.mpr ⟨hlo.trans (le_max_left _ _), max_le hhi (abs_le.mp h.midpoint_le).2⟩

/-- All actual endpoint exponents lie within the specified one-sided slack
of an ideal exponent table. -/
def BoundedBy (actual ideal : EndpointTable) (slack : ℝ) : Prop :=
  ∀ i j, actual i j ≤ ideal i j + slack

/-- Restrictions using the same endpoint and the opposite endpoint give the
plus table, up to accumulated error of the wire-dimension estimates. -/
theorem boundedBy_plus {P N Y : EndpointTable} {σ ε : ℝ} (hP : BoundedBy P N σ)
    (hsame : ∀ i j, Y i j ≤ P i j + ε)
    (hcross : ∀ j, Y 0 j ≤ P 1 j + N.midpoint + ε) : BoundedBy Y N.plus (σ+ε) := by
  intro i j
  fin_cases i
  · change Y 0 j ≤ min (N 0 j) (N 1 j + N.midpoint) + _
    rw [← min_add_add_right]
    exact le_min (by linarith [hP 0 j, hsame 0 j]) (by linarith [hP 1 j, hcross j])
  · change Y 1 j ≤ N 1 j + _
    linarith [hP 1 j, hsame 1 j]

/-- The second exterior restriction gives the minus table. -/
theorem boundedBy_minus {P N Y : EndpointTable} {σ ε : ℝ} (hP : BoundedBy P N σ)
    (hsame : ∀ i j, Y i j ≤ P i j + ε)
    (hcross : ∀ j, Y 1 j ≤ P 0 j - N.midpoint + ε) : BoundedBy Y N.minus (σ+ε) := by
  intro i j
  fin_cases i
  · change Y 0 j ≤ N 0 j + _
    linarith [hP 0 j, hsame 0 j]
  · change Y 1 j ≤ min (N 1 j) (N 0 j - N.midpoint) + _
    rw [← min_add_add_right]
    exact le_min (by linarith [hP 1 j, hsame 1 j]) (by linarith [hP 0 j, hcross j])

/-- Total mass one makes an additive uniform bound on entries transfer
without amplification to any endpoint coupling. -/
theorem IsCoupling.cost_le_of_boundedBy {w N M : EndpointTable} {u v σ : ℝ} (hw : IsCoupling w u v)
    (h : BoundedBy N M σ) : cost w N ≤ cost w M + σ := by
  have ht : (∑ i, ∑ j, w i j) = 1 := by simp [hw.row_sum, Fin.sum_univ_two, bernoulliWeight]
  calc
    cost w N ≤ ∑ i, ∑ j, w i j * (M i j + σ) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (h i j) (hw.nonneg i j)
    _ = cost w M + σ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht,
      one_mul, cost]

variable {X : Type*}

/-- A depth-`a` path selected by retaining a child almost as large as its parent.
The ideal tables carry exact gap widths, while the actual exponents incur
at most `ε` of error per split. -/
theorem selectedPath (endpoint : X → EndpointTable) (interior : X → ℝ)
    {t ε : ℝ} (hε : 0 ≤ ε)
    (step : ∀ x N σ, GapBound t N → 0 ≤ σ → BoundedBy (endpoint x) N σ →
      ∃ (y : X) (C : EndpointTable), (C = N.plus ∨ C = N.minus) ∧
        interior x ≤ interior y + ε ∧ BoundedBy (endpoint y) C (σ+ε))
    (root : X) (M : EndpointTable) (hM : GapBound t M) (hroot : endpoint root ≤ M) (a : ℕ) :
    ∃ y N, GapBound t N ∧ N ≤ M ∧ width N = width M / 2^a ∧
      interior root ≤ interior y + a*ε ∧ BoundedBy (endpoint y) N (a*ε) := by
  induction a with
  | zero =>
    exact ⟨root, M, hM, le_rfl, by simp, by simp,
      fun i j ↦ by simpa using hroot i j⟩
  | succ a ih =>
    obtain ⟨x, N, hN, hNM, hw, hv, hb⟩ := ih
    obtain ⟨y, C, hC, hxy, hy⟩ := step x N (a*ε) hN (by positivity) hb
    have hs : GapBound t C ∧ C ≤ N ∧ C.width = N.width / 2 := by
      rcases hC with rfl | rfl
      · exact ⟨hN.plus, plus_le _, width_plus _⟩
      · exact ⟨hN.minus, minus_le _, width_minus _⟩
    refine ⟨y, C, hs.1, hs.2.1.trans hNM, ?_, ?_, ?_⟩
    · rw [hs.2.2, hw, div_div, pow_succ]
    · push_cast
      linarith
    · simpa [Nat.cast_succ, add_mul] using hy

/-- Independent relocation at the selected leaf converts its two accumulated
errors (the interior value and the endpoint exponents) into an arbitrary
coupling bound for the root. -/
theorem selectedPath_coupling_bound (endpoint : X → EndpointTable) (interior : X → ℝ)
    {t ε u v : ℝ} (hε : 0 ≤ ε) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (π : EndpointTable) (hπ : IsCoupling π u v)
    (hinter : ∀ y, interior y ≤ cost (independent u v) (endpoint y))
    (step : ∀ x N σ, GapBound t N → 0 ≤ σ → BoundedBy (endpoint x) N σ →
      ∃ (y : X) (C : EndpointTable), (C = N.plus ∨ C = N.minus) ∧
        interior x ≤ interior y + ε ∧ BoundedBy (endpoint y) C (σ+ε))
    (root : X) (M : EndpointTable) (hM : GapBound t M) (hroot : endpoint root ≤ M) (a : ℕ) :
    interior root ≤ cost π M + width M / 2^a + 2*a*ε := by
  obtain ⟨y, N, _, hNM, hw, hroot', hy⟩ := selectedPath endpoint interior hε step root M hM hroot a
  have hind := independent_isCoupling hu hv
  linarith [hinter y, hind.cost_le_of_boundedBy hy, cost_le_cost_add_width hind hπ hu.1 N,
    cost_mono hπ hNM]

end
end EndpointTable

end SpectralBooks
end LinearAlgebra
end OAI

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


/-! # Passing from exterior splits of finite wires to a coupled distance bound

At wire dimension `2^n` the root exponents have size `n`. The cost of
choosing a summand and the error in the two adjacent exterior dimensions
are bounded independently of `n`. Their total cost at a fixed depth thus
vanishes after division by `n`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace EndpointTable

open Filter
open scoped Topology



/-- The same gap bound applies directly to a spectral wire pseudodistance
before passing to its metric quotient. -/
theorem gapBound_of_triangle {X : Type*} (d : X → X → ℝ)
    (symm : ∀ x y, d x y = d y x) (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (A B : Fin 2 → X) : GapBound (d (A 0) (A 1)) (fun i j ↦ d (A i) (B j)) := by
  intro j
  change |d (A 0) (B j) - d (A 1) (B j)| ≤ d (A 0) (A 1)
  exact abs_le.mpr ⟨by linarith [triangle (A 1) (A 0) (B j), symm (A 0) (A 1)],
    by linarith [triangle (A 0) (A 1) (B j)]⟩

private theorem gap_smul (k : ℝ) (M : EndpointTable) (j : Fin 2) :
    gap (k • M) j = k * gap M j := by simp [gap, mul_sub]

private theorem width_smul {k : ℝ} (hk : 0 ≤ k) (M : EndpointTable) :
    width (k • M) = k * width M := by simp [width, gap_smul, ← mul_sub, abs_mul, abs_of_nonneg hk]

private theorem cost_smul (w M : EndpointTable) (k : ℝ) : cost w (k • M) = k * cost w M := by
  simp only [cost, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr! 2 with i _ j
  ring

private theorem gapBound_smul {t k : ℝ} {M : EndpointTable} (h : GapBound t M) (hk : 0 ≤ k) :
    GapBound (k*t) (k • M) := by
  intro j
  rw [gap_smul, abs_mul, abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left (h j) hk

/-- The concrete finite split estimates for the two possible orderings of
the exterior operators. All exponents include the ancestor wire normalization. -/
def HasSplit {X : Type*} (endpoint : X → EndpointTable) (interior : X → ℝ) (t e : ℝ) : Prop :=
  ∀ x c, |c| ≤ t → ∃ y, interior x ≤ interior y + e ∧ endpoint y ≤ endpoint x ∧
    ((∀ j, endpoint y 0 j ≤ endpoint x 1 j + c + e) ∨
     (∀ j, endpoint y 1 j ≤ endpoint x 0 j - c + e))

/-- Finite-dimensional estimate obtained by following a largest-price
child at each step and keeping the exact ideal exponent table. -/
theorem HasSplit.finite_coupling_bound {X : Type*} {endpoint : X → EndpointTable} {interior : X → ℝ}
    {t e u v : ℝ} (split : HasSplit endpoint interior t e) (he : 0 ≤ e)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) {π : EndpointTable} (hπ : IsCoupling π u v)
    (hind : ∀ x, interior x ≤ cost (independent u v) (endpoint x))
    (root : X) (M : EndpointTable) (hM : GapBound t M) (hroot : endpoint root ≤ M) (a : ℕ) :
    interior root ≤ cost π M + width M / 2^a + 2*a*e := by
  apply selectedPath_coupling_bound endpoint interior he hu hv π hπ hind _ root M hM hroot a
  intro x N σ hN _ hactual
  obtain ⟨y, hy, hweak, hstrong⟩ := split x N.midpoint hN.midpoint_le
  have hs (i j) : endpoint y i j ≤ endpoint x i j + e :=
    (hweak i j).trans (le_add_of_nonneg_right he)
  rcases hstrong with hp | hm
  · exact ⟨y, N.plus, Or.inl rfl, hy, boundedBy_plus hactual hs hp⟩
  · exact ⟨y, N.minus, Or.inr rfl, hy, boundedBy_minus hactual hs hm⟩

/-- Exact coupling from finite exterior splittings with dimension-independent
error. The index `n` is the base-two logarithm of wire dimension. -/
theorem coupling_of_exterior_splits {X : ℕ → Type*} (endpoint : ∀ n, X n → EndpointTable)
    (interior : ∀ n, X n → ℝ) {t e u v d : ℝ} (he : 0 ≤ e)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) {π : EndpointTable} (hπ : IsCoupling π u v)
    (M : EndpointTable) (hM : GapBound t M)
    (split : ∀ n : ℕ, 1 ≤ n → HasSplit (endpoint n) (interior n) (n*t) e)
    (hind : ∀ n : ℕ, 1 ≤ n → ∀ x, interior n x ≤ cost (independent u v) (endpoint n x))
    (hroot : ∀ n : ℕ, 1 ≤ n → ∃ x, n*d ≤ interior n x ∧ endpoint n x ≤ (n : ℝ) • M) :
    d ≤ cost π M := by
  apply relocation_width_limit (w := width M)
  intro a
  have herr : Tendsto (fun n : ℕ ↦ 2*(a:ℝ)*e/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply ge_of_tendsto (by simpa using herr.const_add (cost π M + width M / 2^a))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨x, hx, htab⟩ := hroot n hn
  have h := hx.trans ((split n hn).finite_coupling_bound he hu hv hπ (hind n hn) x _
    (gapBound_smul hM hn'.le) htab a)
  rw [cost_smul, width_smul hn'.le] at h
  have h' : (n:ℝ) * (d - (cost π M + width M / 2^a)) ≤ 2*a*e := by
    rw [mul_sub, mul_add, ← mul_div_assoc]
    linarith only [h]
  have h'' : d - (cost π M + width M / 2^a) ≤ 2*(a:ℝ)*e/n :=
    (le_div_iff₀ hn').mpr (by simpa [mul_comm] using h')
  linarith only [h'']


end EndpointTable

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Normal-ordered fields and single contractions

The creator and annihilator parts of each field take values in an associative
algebra. Commuting an annihilator through a normal product produces one term
for each removed field, with a sign determined by its position.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open scoped BigOperators

variable {α k E : Type*} [CommRing k] [Ring E] [Algebra k E]

/-- Normal ordering puts the creator part of the first field on the left and
its annihilator part on the right, crossing every remaining field. -/
def normal (k : Type*) [CommRing k] [Algebra k E] (C A : α → E) : List α → E
  | [] => 1
  | f :: r => C f * normal k C A r + (-1 : k) ^ r.length • (normal k C A r * A f)

private def contractions (C A : α → E) (κ : α → α → k) (x : α) (r : List α) : E :=
  ∑ j : Fin r.length, ((-1 : k) ^ j.val * κ x r[j.val]) • normal k C A (r.eraseIdx j.val)

private theorem contractions_cons (C A : α → E) (κ : α → α → k) (x f : α) (r : List α) :
    contractions C A κ x (f :: r) = κ x f • normal k C A r -
      C f * contractions C A κ x r +
      (-1 : k) ^ r.length • (contractions C A κ x r * A f) := by
  classical
  unfold contractions
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero, List.eraseIdx_zero,
    Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ, normal, Finset.mul_sum,
    Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hlen : (r.eraseIdx j.val).length + 1 = r.length := by
    have hj := j.isLt
    rw [List.length_eraseIdx_of_lt j.isLt]
    omega
  have hsign : (-1 : k) ^ r.length = -((-1 : k) ^ (r.eraseIdx j.val).length) := by
    conv_lhs => rw [← hlen, pow_succ]
    simp
  simp [hsign, pow_succ, smul_add, smul_smul, mul_comm,
    mul_left_comm]

/-- The one-annihilator Wick identity. The summand with index `j` contracts
the annihilator against the field at position `j`. -/
theorem ann_mul_normal (C A : α → E) (κ : α → α → k)
    (hac : ∀ x y, A x * C y + C y * A x = algebraMap k E (κ x y))
    (haa : ∀ x y, A x * A y + A y * A x = 0) (x : α) (r : List α) :
    A x * normal k C A r = (-1 : k) ^ r.length • (normal k C A r * A x) +
      ∑ j : Fin r.length, ((-1 : k) ^ j.val * κ x r[j.val]) • normal k C A (r.eraseIdx j.val) := by
  change _ = _ + contractions C A κ x r
  induction r with
  | nil => simp [normal, contractions]
  | cons f r ih =>
    have hc := eq_sub_of_add_eq (hac x f)
    have ha := eq_neg_of_add_eq_zero_left (haa x f)
    rw [contractions_cons, normal, List.length_cons, pow_succ]
    simp only [mul_neg, mul_one, neg_smul, mul_add, mul_smul_comm, ← mul_assoc (A x), hc,
      sub_mul, mul_assoc (C f), ih, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      add_mul, smul_add, mul_assoc, ha, mul_neg, smul_neg]
    abel

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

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


/-! # Partial matchings in the product of two normal-ordered fermion words

A matching either retains the first field of the left word, or pairs it with
one remaining field of the right word and erases that field. The matched
scalar is central, and its sign counts the intervening fields.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open scoped BigOperators

variable {α : Type*}

/-- Partial bipartite matchings of the positions of two words. -/
def Matching : List α → List α → Type
  | [], _ => Unit
  | _ :: l, r => Matching l r ⊕ Σ j : Fin r.length, Matching l (r.eraseIdx j.val)

instance matchingFintype : (l r : List α) → Fintype (Matching l r)
  | [], _ => inferInstanceAs (Fintype Unit)
  | _ :: l, r => by
    letI := matchingFintype l r
    letI (j : Fin r.length) := matchingFintype l (r.eraseIdx j.val)
    exact inferInstanceAs (Fintype (_ ⊕ Σ _ : Fin r.length, _))

namespace Matching

/-- All unmatched fields, in their original order across both blocks. -/
def residual : {l r : List α} → Matching l r → List α
  | [], r, _ => r
  | x :: _, _, .inl m => x :: residual m
  | _ :: _, _, .inr ⟨_, m⟩ => residual m

/-- The product of all scalar kernels, with the sign from bringing each matched
pair together in the order first-field then second-field. -/
def weight {k : Type*} [CommRing k] (κ : α → α → k) :
    {l r : List α} → Matching l r → k
  | [], _, _ => 1
  | _ :: _, _, .inl m => weight κ m
  | x :: l, r, .inr ⟨j, m⟩ =>
    ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) * weight κ m

/-- Erasing the two fields of a pair preserves the parity of the total length. -/
theorem residual_sign {k : Type*} [CommRing k] (l r : List α) (p : Matching l r) :
    (-1 : k) ^ (residual p).length = (-1 : k) ^ l.length * (-1 : k) ^ r.length := by
  induction l generalizing r with
  | nil => simp [residual]
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simpa [residual, pow_succ, mul_assoc, mul_comm, mul_left_comm] using
        congrArg (fun v : k ↦ v * (-1)) (ih r p)
    · rw [residual, ih]
      have h := j.isLt
      have hlen : (r.eraseIdx j.val).length + 1 = r.length := by
        rw [List.length_eraseIdx_of_lt h]
        omega
      rw [List.length_cons, ← congrArg (fun n : ℕ ↦ (-1 : k) ^ n) hlen, pow_succ, pow_succ]
      ring

end Matching

variable {k E : Type*} [CommRing k] [Ring E] [Algebra k E]

/-- Evaluate each signed matching on an arbitrary function of its residual word. -/
def wickSum (κ : α → α → k) (H : List α → E) (l r : List α) : E :=
  ∑ p : Matching l r, p.weight κ • H p.residual

private theorem wickSum_cons (κ : α → α → k) (H : List α → E) (x : α) (l r : List α) :
    wickSum κ H (x :: l) r = wickSum κ (fun w ↦ H (x :: w)) l r +
      ∑ j : Fin r.length, ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) •
        wickSum κ H l (r.eraseIdx j.val) := by
  unfold wickSum
  change (∑ p : Matching l r ⊕ (Σ j : Fin r.length, Matching l (r.eraseIdx j.val)), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Matching.residual, Matching.weight, Finset.smul_sum, smul_smul]

variable (C A : α → E) (κ : α → α → k)

private theorem wickSum_normal_cons (x : α) (l r : List α) :
    wickSum κ (fun w ↦ normal k C A (x :: w)) l r =
      C x * wickSum κ (normal k C A) l r + ((-1 : k)^l.length * (-1 : k)^r.length) •
        (wickSum κ (normal k C A) l r * A x) := by
  simp only [wickSum, normal, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [Matching.residual_sign, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul,
    mul_comm (m.weight κ) _]

/-- The finite Wick expansion for two normal products. Each partial matching
contracts only pairs between the two blocks, and the remaining fields stay
inside a single normal product in their original order. -/
theorem normal_mul_normal
    (hac : ∀ x y, A x * C y + C y * A x = algebraMap k E (κ x y))
    (haa : ∀ x y, A x * A y + A y * A x = 0) (l r : List α) :
    normal k C A l * normal k C A r =
      ∑ p : Matching l r, p.weight κ • normal k C A p.residual := by
  change _ = wickSum κ (normal k C A) l r
  induction l generalizing r with
  | nil =>
    change (1 : E) * normal k C A r = ∑ _ : Unit, (1 : k) • normal k C A r
    simp
  | cons x l ih =>
    rw [normal, wickSum_cons, wickSum_normal_cons, ← ih]
    simp_rw [← ih]
    rw [add_mul, smul_mul_assoc, mul_assoc, mul_assoc, ann_mul_normal C A κ hac haa, mul_add,
      smul_add, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul, mul_assoc, add_assoc]
    simp only [mul_smul_comm, smul_smul]

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Fermionic anticommutation for finite superpositions of modes

A finite linear combination of creation or deletion modes preserves the
anticommutation rules by bilinearity. The mixed contraction is the scalar
dot product of the two coefficient families.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset

variable {k E ι : Type*} [CommRing k] [Ring E] [Algebra k E] [Fintype ι]

/-- Bilinearity of the anticommutator over a finite set of modes. -/
private theorem weighted_anticommutator (a c : ι → E) (v w : ι → k) :
    (∑ i, v i • a i) * (∑ j, w j • c j) + (∑ j, w j • c j) * (∑ i, v i • a i) =
      ∑ i, ∑ j, (v i * w j) • (a i * c j + c j * a i) := by
  simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, smul_add]
  rw [Finset.sum_comm (f := fun j i ↦ (w j * v i) • (a i * c j)),
    ← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by simp [Finset.sum_add_distrib, mul_comm]

/-- Two linear combinations of mutually anticommuting modes anticommute. -/
theorem weighted_same_modes (a : ι → E) (h : ∀ i j, a i * a j + a j * a i = 0)
    (v w : ι → k) :
    (∑ i, v i • a i) * (∑ j, w j • a j) + (∑ j, w j • a j) * (∑ i, v i • a i) = 0 := by
  rw [weighted_anticommutator]
  simp [h]

/-- The mixed creation–deletion contraction is the scalar pairing of the coefficients. -/
theorem weighted_mixed_modes [DecidableEq ι] (a c : ι → E)
    (h : ∀ i j, a i * c j + c j * a i = if i = j then 1 else 0) (v w : ι → k) :
    (∑ i, v i • a i) * (∑ j, w j • c j) + (∑ j, w j • c j) * (∑ i, v i • a i) =
      algebraMap k E (∑ i, v i * w i) := by
  rw [weighted_anticommutator]
  simp [h, smul_ite, Algebra.algebraMap_eq_smul_one]

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Exchange of blocks in a normal-ordered fermion word

Exchanging adjacent fields inside a normal product negates it. Consequently,
two consecutive blocks may be exchanged with sign `(-1)^(length₁*length₂)`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

variable (k : Type*) {α E : Type*} [CommRing k] [Ring E] [Algebra k E]
variable (C A : α → E)
variable (hcc : ∀ x y, C x * C y + C y * C x = 0)
variable (haa : ∀ x y, A x * A y + A y * A x = 0)

private theorem normal_prefix_smul (p l r : List α) (a : k) (hlen : l.length = r.length)
    (h : normal k C A l = a • normal k C A r) :
    normal k C A (p ++ l) = a • normal k C A (p ++ r) := by
  induction p with
  | nil => exact h
  | cons x p ih =>
    simp only [List.cons_append, normal, ih, List.length_append, hlen,
      mul_smul_comm, smul_mul_assoc, smul_add]
    rw [smul_comm]

include hcc haa in
/-- Adjacent exchange in any context of the word. -/
theorem normal_swap_adjacent (p : List α) (x y : α) (s : List α) :
    normal k C A (p ++ x :: y :: s) = -normal k C A (p ++ y :: x :: s) := by
  have hc := eq_neg_of_add_eq_zero_left (hcc x y)
  have ha := eq_neg_of_add_eq_zero_left (haa y x)
  rw [← neg_one_smul k]
  apply normal_prefix_smul <;> try rfl
  simp only [normal, one_smul, List.length_cons, pow_succ, mul_neg, mul_one, neg_smul,
    mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, ← mul_assoc (C x) (C y), hc,
    neg_mul, mul_assoc, ha, smul_neg]
  abel

include hcc haa in
private theorem normal_move_one (p : List α) (x : α) (r s : List α) :
    normal k C A (p ++ x :: (r ++ s)) =
      (-1 : k) ^ r.length • normal k C A (p ++ r ++ x :: s) := by
  induction r generalizing p with
  | nil => simp
  | cons y r ih =>
    simp only [List.cons_append, List.length_cons, pow_succ, mul_neg, mul_one, neg_smul]
    rw [normal_swap_adjacent k C A hcc haa]
    simpa [List.append_assoc] using congrArg Neg.neg (ih (p ++ [y]))

include hcc haa in
/-- Exchange of consecutive subwords with an arbitrary prefix and suffix. -/
theorem normal_swap_blocks (p l r s : List α) :
    normal k C A (p ++ l ++ r ++ s) =
      (-1 : k) ^ (l.length * r.length) • normal k C A (p ++ r ++ l ++ s) := by
  induction l generalizing p with
  | nil => simp
  | cons x l ih =>
    have step₁ := ih (p ++ [x])
    have step₂ := normal_move_one k C A hcc haa p x r (l ++ s)
    simp only [List.append_assoc, List.nil_append, List.cons_append] at step₁
    simp only [List.append_assoc, List.length_cons, Nat.succ_mul, pow_add, List.cons_append] at step₂ ⊢
    rw [step₁, step₂, smul_smul]

include hcc haa in
/-- Exchange the two blocks of a normal-ordered word. -/
theorem normal_append_swap (l r : List α) :
    normal k C A (l ++ r) = (-1 : k) ^ (l.length * r.length) • normal k C A (r ++ l) := by
  simpa using normal_swap_blocks k C A hcc haa [] l r []

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # Interchanging the two blocks of a Wick matching -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion.Matching

variable {α : Type*}

/-- Keep a new first field of the right block unpaired. -/
def skipCol (x : α) : {l r : List α} → Matching l r → Matching l (x :: r)
  | [], _, _ => ()
  | _ :: _, _, .inl p => .inl (skipCol x p)
  | _ :: _, _, .inr ⟨j, p⟩ => .inr ⟨j.succ, skipCol x p⟩

/-- Insert a pair joining the row at position `j` to a new right-hand field `x`. -/
def pairAt (x : α) : {l r : List α} → (j : Fin l.length) →
    Matching (l.eraseIdx j.val) r → Matching l (x :: r)
  | [], _, j, _ => Fin.elim0 j
  | _ :: _, _, ⟨0, _⟩, p => .inr ⟨0, p⟩
  | _ :: l, r, ⟨j+1, h⟩, p =>
    match (p : Matching (_ :: l.eraseIdx j) r) with
    | .inl q => .inl (pairAt x ⟨j, Nat.lt_of_succ_lt_succ h⟩ q)
    | .inr ⟨k,q⟩ => .inr ⟨k.succ, pairAt x ⟨j, Nat.lt_of_succ_lt_succ h⟩ q⟩

/-- The empty matching against a block of length zero. -/
def noCols : (l : List α) → Matching l []
  | [] => ()
  | _ :: l => .inl (noCols l)

/-- The same edges, with the left and right blocks exchanged. -/
def reverse : {l r : List α} → Matching l r → Matching r l
  | [], r, _ => noCols r
  | x :: _, _, .inl p => skipCol x (reverse p)
  | x :: _, _, .inr ⟨j,p⟩ => pairAt x j (reverse p)


end Fermion.Matching

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Ordered unmatched fields under exchange of the two Wick blocks -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion.Matching

variable {α : Type*}

/-- The fields of the left word that survive the contractions, in their original order. -/
def leftRest : {l r : List α} → Matching l r → List α
  | [], _, _ => []
  | x :: _, _, .inl p => x :: leftRest p
  | _ :: _, _, .inr ⟨_,p⟩ => leftRest p

/-- The fields of the right word that survive the contractions, in their original order. -/
def rightRest : {l r : List α} → Matching l r → List α
  | [], r, _ => r
  | _ :: _, _, .inl p => rightRest p
  | _ :: _, _, .inr ⟨_,p⟩ => rightRest p

theorem residual_eq_append {l r : List α} (p : Matching l r) :
    p.residual = p.leftRest ++ p.rightRest := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [residual, leftRest, rightRest, ih]

private theorem rest_skipCol (x : α) {l r : List α} (p : Matching l r) :
    (skipCol x p).leftRest = p.leftRest ∧ (skipCol x p).rightRest = x :: p.rightRest := by
  induction l generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons y l ih =>
    rcases p with p | ⟨j,p⟩ <;> simp [skipCol, leftRest, rightRest, (ih p).1, (ih p).2]

private theorem rest_pairAt (x : α) {l r : List α} (j : Fin l.length)
    (p : Matching (l.eraseIdx j.val) r) :
    (pairAt x j p).leftRest = p.leftRest ∧ (pairAt x j p).rightRest = p.rightRest := by
  induction l generalizing r with
  | nil => exact Fin.elim0 j
  | cons y l ih =>
    obtain ⟨_|j,hj⟩ := j
    · exact ⟨rfl,rfl⟩
    · change Matching (y :: l.eraseIdx j) r at p
      rcases p with p | ⟨k,p⟩ <;>
        simpa [pairAt, leftRest, rightRest] using ih ⟨j, Nat.lt_of_succ_lt_succ hj⟩ p

private theorem rest_noCols (l : List α) :
    (noCols l).leftRest = l ∧ (noCols l).rightRest = [] := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons x l ih => simp [noCols, leftRest, rightRest, ih]

private theorem rest_reverse {l r : List α} (p : Matching l r) :
    p.reverse.leftRest = p.rightRest ∧ p.reverse.rightRest = p.leftRest := by
  induction l generalizing r with
  | nil => exact rest_noCols r
  | cons x l ih =>
    rcases p with p | ⟨j,p⟩
    · simp only [reverse, leftRest, rightRest, (rest_skipCol x p.reverse).1,
        (rest_skipCol x p.reverse).2, (ih p).1, (ih p).2, and_self]
    · simpa only [reverse, leftRest, rightRest, (rest_pairAt x j p.reverse).1,
        (rest_pairAt x j p.reverse).2] using ih p

/-- Exchanging the two blocks preserves the unmatched right fields as the new left word. -/
@[simp] theorem leftRest_reverse {l r : List α} (p : Matching l r) :
    p.reverse.leftRest = p.rightRest := (rest_reverse p).1

/-- Exchanging the two blocks preserves the unmatched left fields as the new right word. -/
@[simp] theorem rightRest_reverse {l r : List α} (p : Matching l r) :
    p.reverse.rightRest = p.leftRest := (rest_reverse p).2

end Fermion.Matching

end SpectralBooks
end LinearAlgebra
end OAI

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
# Stage F RAM, layout record (`ModSr2Hub2PlanQCoreFRamZL1`), prefix `sr2h2qcfzl`
-/

namespace APSPResearch.Modular.SharedRows

structure Sr2h2qcfzlLay where
  RE : ℕ
  n : ℕ
  nSub : ℕ
  nE : ℕ
  nT : ℕ
  nRd : ℕ
  nCls : ℕ
  space : ℕ
  B : ℕ
  LO : ℕ
  cap : ℕ
  Itot : ℕ
  capC : ℕ
  capS : ℕ
  LayCap : ℕ
  PrwCap : ℕ
  KeyCap : ℕ
  SCRsz : ℕ
  RW : ℕ
  WS : ℕ
  RD : ℕ
  RO : ℕ
  PRJ : ℕ
  BLK : ℕ
  BO : ℕ
  CNTR : ℕ
  PCL : ℕ
  PH : ℕ
  ORIG : ℕ
  CO : ℕ
  CJ : ℕ
  JINV : ℕ
  CM : ℕ
  POS : ℕ
  PAR : ℕ
  RS : ℕ
  WSR : ℕ
  RBO : ℕ
  CB : ℕ
  WSC : ℕ
  CW : ℕ
  COFF : ℕ
  CNTC : ℕ
  SB : ℕ
  WSS : ℕ
  SW : ℕ
  SOFF : ℕ
  CNTS : ℕ
  OB : ℕ
  SCR : ℕ
  LAY : ℕ
  KEYS : ℕ
  PRW : ℕ
  LAYI : ℕ
  PRT : ℕ
  CNT : ℕ
  TJ : ℕ
  hB : B = n * n * n
  hLO : LO = RE + 4 + B
  hcap : cap = B + n + 1
  hItot : Itot = nE * n
  hcapC : capC = nE * n
  hcapS : capS = nE * nRd
  hLayCap : LayCap = Itot
  hPrwCap : PrwCap = 2 * Itot
  hKeyCap : KeyCap = 4 * Itot
  hSCRsz : SCRsz = 6 + n + 2 * (capC + 1) + 19 * Itot
  hRW : RW = LO
  hWS : WS = RW + 6 * nE
  hRD : RD = WS + 6 * nE
  hRO : RO = RD + 6 * nE
  hPRJ : PRJ = RO + (nT + 1)
  hBLK : BLK = PRJ + 6 * nE
  hBO : BO = BLK + 6 * nE
  hCNTR : CNTR = BO + (nT + 1)
  hPCL : PCL = CNTR + 2
  hPH : PH = PCL + n * nSub
  hORIG : ORIG = PH + nCls
  hCO : CO = ORIG + nSub
  hCJ : CJ = CO + (n * nSub + 1)
  hJINV : JINV = CJ + n * n
  hCM : CM = JINV + n
  hPOS : POS = CM + n * n
  hPAR : PAR = POS + n * nSub
  hRS : RS = PAR + (10 * nT + 8)
  hWSR : WSR = RS + 6 * nRd
  hRBO : RBO = WSR + 6 * nRd
  hCB : CB = RBO + (n + 1)
  hWSC : WSC = CB + 6 * capC
  hCW : CW = WSC + 6 * capC
  hCOFF : COFF = CW + 6 * capC
  hCNTC : CNTC = COFF + (nT + 1)
  hSB : SB = CNTC + 1
  hWSS : WSS = SB + 6 * capS
  hSW : SW = WSS + 6 * capS
  hSOFF : SOFF = SW + 6 * capS
  hCNTS : CNTS = SOFF + (nT + 1)
  hOB : OB = CNTS + 1
  hSCR : SCR = OB + n * nSub
  hLAY : LAY = SCR + SCRsz
  hKEYS : KEYS = LAY + 4 * LayCap
  hPRW : PRW = KEYS + 6 * KeyCap
  hLAYI : LAYI = PRW + (3 * PrwCap + 3)
  hPRT : PRT = LAYI + (LayCap + 1)
  hCNT : CNT = PRT + n
  hTJ : TJ = CNT + 1
  /-- the single fit -/
  hfit : TJ + 5 * cap ≤ space

namespace Sr2h2qcfzlLay
variable (z : Sr2h2qcfzlLay)


/-- Part P: `hsp : PAR + 10 nT ≤ space`, `hdisj` against `CLS` (below `RE`, `CLS + 2 + 2 nT ≤ RE`). -/
theorem lay_p : z.PAR + 10 * z.nT ≤ z.space ∧ z.RE + 4 ≤ z.PAR := by
  have := z.hfit
  have := z.hRW; have := z.hLO; have := z.hWS; have := z.hRD; have := z.hRO; have := z.hPRJ
  have := z.hBLK; have := z.hBO; have := z.hCNTR; have := z.hPCL; have := z.hPH; have := z.hORIG
  have := z.hCO; have := z.hCJ; have := z.hJINV; have := z.hCM; have := z.hPOS; have := z.hPAR
  have := z.hRS; have := z.hWSR; have := z.hRBO; have := z.hCB; have := z.hWSC; have := z.hCW
  have := z.hCOFF; have := z.hCNTC; have := z.hSB; have := z.hWSS; have := z.hSW; have := z.hSOFF
  have := z.hCNTS; have := z.hOB; have := z.hSCR; have := z.hLAY; have := z.hKEYS; have := z.hPRW
  have := z.hLAYI; have := z.hPRT; have := z.hCNT; have := z.hTJ
  constructor <;> omega

/-- Part R: `l1..l8`, `hEDG` is `EDG + 5 nE ≤ RW` (EDG below `RE`), `hSBd`, `hSBs` from `SUB + n ≤ RE`. -/
theorem lay_r : z.RW + 6 * z.nE ≤ z.WS ∧ z.WS + 6 * z.nE ≤ z.RD ∧ z.RD + 6 * z.nE ≤ z.RO ∧
    z.RO + z.nT + 1 ≤ z.PRJ ∧ z.PRJ + 6 * z.nE ≤ z.BLK ∧ z.BLK + 6 * z.nE ≤ z.BO ∧
    z.BO + z.nT + 1 ≤ z.CNTR ∧ z.CNTR + 2 ≤ z.space ∧ z.RE + 4 ≤ z.RW := by
  have := z.hfit; have := z.hLO
  have := z.hRW; have := z.hWS; have := z.hRD; have := z.hRO; have := z.hPRJ
  have := z.hBLK; have := z.hBO; have := z.hCNTR; have := z.hPCL; have := z.hPH; have := z.hORIG
  have := z.hCO; have := z.hCJ; have := z.hJINV; have := z.hCM; have := z.hPOS; have := z.hPAR
  have := z.hRS; have := z.hWSR; have := z.hRBO; have := z.hCB; have := z.hWSC; have := z.hCW
  have := z.hCOFF; have := z.hCNTC; have := z.hSB; have := z.hWSS; have := z.hSW; have := z.hSOFF
  have := z.hCNTS; have := z.hOB; have := z.hSCR; have := z.hLAY; have := z.hKEYS; have := z.hPRW
  have := z.hLAYI; have := z.hPRT; have := z.hCNT; have := z.hTJ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Part G (output side): CO, POS, CJ, CM pairwise disjoint (sizes `nK+1, nK, N, N`), all in space. -/
theorem lay_g : z.CO + (z.n * z.nSub + 1) ≤ z.CJ ∧ z.CJ + z.n * z.n ≤ z.CM ∧
    z.CM + z.n * z.n ≤ z.POS ∧ z.POS + z.n * z.nSub ≤ z.space ∧
    z.CO + (z.n * z.nSub + 1) ≤ z.space ∧ z.CJ + z.n * z.n ≤ z.space ∧ z.CM + z.n * z.n ≤ z.space := by
  have := z.hfit; have := z.hJINV
  have := z.hRW; have := z.hLO; have := z.hWS; have := z.hRD; have := z.hRO; have := z.hPRJ
  have := z.hBLK; have := z.hBO; have := z.hCNTR; have := z.hPCL; have := z.hPH; have := z.hORIG
  have := z.hCO; have := z.hCJ; have := z.hCM; have := z.hPOS; have := z.hPAR
  have := z.hRS; have := z.hWSR; have := z.hRBO; have := z.hCB; have := z.hWSC; have := z.hCW
  have := z.hCOFF; have := z.hCNTC; have := z.hSB; have := z.hWSS; have := z.hSW; have := z.hSOFF
  have := z.hCNTS; have := z.hOB; have := z.hSCR; have := z.hLAY; have := z.hKEYS; have := z.hPRW
  have := z.hLAYI; have := z.hPRT; have := z.hCNT; have := z.hTJ
  have h1 : z.n * z.n ≥ 0 := Nat.zero_le _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Part C: all layout inequalities `lRD .. s5` (RD size `6 nE ≥ 6 nR`, `CO` size `n nSub + 1`, `CJ` size `n n`, reads `RBLK RI` below `RE`). -/
theorem lay_c : z.RD + 6 * z.nE ≤ z.RS ∧ z.CO + (z.n * z.nSub + 1) ≤ z.RS ∧ z.CJ + z.n * z.n ≤ z.RS ∧
    z.PAR + 10 * z.nT + 8 ≤ z.RS ∧ z.RS + 6 * z.nRd ≤ z.WSR ∧ z.WSR + 6 * z.nRd ≤ z.RBO ∧
    z.RBO + z.n + 1 ≤ z.CB ∧ z.CB + 6 * z.capC ≤ z.WSC ∧ z.WSC + 6 * z.capC ≤ z.CW ∧
    z.CW + 6 * z.capC ≤ z.COFF ∧ z.COFF + z.nT + 1 ≤ z.CNTC ∧ z.CNTC + 1 ≤ z.SB ∧
    z.SB + 6 * z.capS ≤ z.WSS ∧ z.WSS + 6 * z.capS ≤ z.SW ∧ z.SW + 6 * z.capS ≤ z.SOFF ∧
    z.SOFF + z.nT + 1 ≤ z.CNTS ∧ z.CNTS + 1 ≤ z.space := by
  have := z.hfit; have := z.hJINV
  have := z.hRW; have := z.hLO; have := z.hWS; have := z.hRD; have := z.hRO; have := z.hPRJ
  have := z.hBLK; have := z.hBO; have := z.hCNTR; have := z.hPCL; have := z.hPH; have := z.hORIG
  have := z.hCO; have := z.hCJ; have := z.hCM; have := z.hPOS; have := z.hPAR
  have := z.hRS; have := z.hWSR; have := z.hRBO; have := z.hCB; have := z.hWSC; have := z.hCW
  have := z.hCOFF; have := z.hCNTC; have := z.hSB; have := z.hWSS; have := z.hSW; have := z.hSOFF
  have := z.hCNTS; have := z.hOB; have := z.hSCR; have := z.hLAY; have := z.hKEYS; have := z.hPRW
  have := z.hLAYI; have := z.hPRT; have := z.hCNT; have := z.hTJ
  have h1 : z.n * z.n ≥ 0 := Nat.zero_le _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Part OB: `OB + n nSub ≤ space`; disjoint from `BIN` (below `RE`). -/
theorem lay_ob : z.OB + z.n * z.nSub ≤ z.space ∧ z.RE + 4 ≤ z.OB := by
  have := z.hfit; have := z.hSCR
  have := z.hRW; have := z.hLO; have := z.hWS; have := z.hRD; have := z.hRO; have := z.hPRJ
  have := z.hBLK; have := z.hBO; have := z.hCNTR; have := z.hPCL; have := z.hPH; have := z.hORIG
  have := z.hCO; have := z.hCJ; have := z.hJINV; have := z.hCM; have := z.hPOS; have := z.hPAR
  have := z.hRS; have := z.hWSR; have := z.hRBO; have := z.hCB; have := z.hWSC; have := z.hCW
  have := z.hCOFF; have := z.hCNTC; have := z.hSB; have := z.hWSS; have := z.hSW; have := z.hSOFF
  have := z.hCNTS; have := z.hOB; have := z.hLAY; have := z.hKEYS; have := z.hPRW
  have := z.hLAYI; have := z.hPRT; have := z.hCNT; have := z.hTJ
  constructor <;> omega

/-- Part K: the space and disjointness fields of `Sr2h2qcfkG.Ok` (scratch, LAY, PRW, KEYS, CNT; inputs below `SCR`). -/
theorem lay_k : z.SCR + z.SCRsz ≤ z.LAY ∧ z.LAY + 4 * z.LayCap ≤ z.KEYS ∧
    z.KEYS + 6 * z.KeyCap ≤ z.PRW ∧ z.PRW + 3 * z.PrwCap ≤ z.LAYI ∧ z.LAYI + z.LayCap + 1 ≤ z.CNT ∧
    z.PRW + 3 * z.PrwCap ≤ z.space ∧ z.KEYS + 6 * z.KeyCap ≤ z.space ∧ z.LAY + 4 * z.LayCap ≤ z.space ∧
    z.SCR + z.SCRsz ≤ z.space ∧ z.CNT < z.space ∧ z.OB + z.n * z.nSub ≤ z.SCR ∧
    z.CNTS + 1 ≤ z.OB ∧ z.LAYI + z.LayCap + 1 ≤ z.space := by
  have := z.hfit
  have := z.hRW; have := z.hLO; have := z.hWS; have := z.hRD; have := z.hRO; have := z.hPRJ
  have := z.hBLK; have := z.hBO; have := z.hCNTR; have := z.hPCL; have := z.hPH; have := z.hORIG
  have := z.hCO; have := z.hCJ; have := z.hJINV; have := z.hCM; have := z.hPOS; have := z.hPAR
  have := z.hRS; have := z.hWSR; have := z.hRBO; have := z.hCB; have := z.hWSC; have := z.hCW
  have := z.hCOFF; have := z.hCNTC; have := z.hSB; have := z.hWSS; have := z.hSW; have := z.hSOFF
  have := z.hCNTS; have := z.hOB; have := z.hSCR; have := z.hLAY; have := z.hKEYS; have := z.hPRW
  have := z.hLAYI; have := z.hPRT; have := z.hCNT; have := z.hTJ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega


end Sr2h2qcfzlLay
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
`sr2h2qcfzg_mk RE n nSub nE nT nRd nCls space hfit`: the layout record `Sr2h2qcfzlLay` of ZL1 with every address an explicit running sum
from `RE + 4`; `hfit : RE + sr2h2qcfzgCells .. ≤ space` is the only fit. `sr2h2qcfzgCells` is independent of `RE`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The number of cells of the layout beyond `RE` (up to and including the W temp `5 cap`). -/
def sr2h2qcfzgCells (n nSub nE nT nRd nCls : ℕ) : ℕ :=
  4 + n * n * n + 30 * nE + 2 * (nT + 1) + 2 + n * nSub + nCls + nSub + (n * nSub + 1) + n * n + n + n * n + n * nSub + (10 * nT + 8) + 12 * nRd + (n + 1) + 18 * (nE * n) + (nT + 1) + 1 + 18 * (nE * nRd) + (nT + 1) + 1 + n * nSub + (6 + n + 2 * (nE * n + 1) + 19 * (nE * n)) + 4 * (nE * n) + 24 * (nE * n) + (6 * (nE * n) + 3) + (nE * n + 1) + n + 1 + 5 * (n * n * n + n + 1)

/-- The record. -/
def sr2h2qcfzg_mk (RE n nSub nE nT nRd nCls space : ℕ)
    (hfit : RE + sr2h2qcfzgCells n nSub nE nT nRd nCls ≤ space) : Sr2h2qcfzlLay :=
  let B : ℕ := n * n * n
  let LO : ℕ := RE + 4 + B
  let cap : ℕ := B + n + 1
  let Itot : ℕ := nE * n
  let capC : ℕ := nE * n
  let capS : ℕ := nE * nRd
  let LayCap : ℕ := Itot
  let PrwCap : ℕ := 2 * Itot
  let KeyCap : ℕ := 4 * Itot
  let SCRsz : ℕ := 6 + n + 2 * (capC + 1) + 19 * Itot
  let RW : ℕ := LO
  let WS : ℕ := RW + 6 * nE
  let RD : ℕ := WS + 6 * nE
  let RO : ℕ := RD + 6 * nE
  let PRJ : ℕ := RO + (nT + 1)
  let BLK : ℕ := PRJ + 6 * nE
  let BO : ℕ := BLK + 6 * nE
  let CNTR : ℕ := BO + (nT + 1)
  let PCL : ℕ := CNTR + 2
  let PH : ℕ := PCL + n * nSub
  let ORIG : ℕ := PH + nCls
  let CO : ℕ := ORIG + nSub
  let CJ : ℕ := CO + (n * nSub + 1)
  let JINV : ℕ := CJ + n * n
  let CM : ℕ := JINV + n
  let POS : ℕ := CM + n * n
  let PAR : ℕ := POS + n * nSub
  let RS : ℕ := PAR + (10 * nT + 8)
  let WSR : ℕ := RS + 6 * nRd
  let RBO : ℕ := WSR + 6 * nRd
  let CB : ℕ := RBO + (n + 1)
  let WSC : ℕ := CB + 6 * capC
  let CW : ℕ := WSC + 6 * capC
  let COFF : ℕ := CW + 6 * capC
  let CNTC : ℕ := COFF + (nT + 1)
  let SB : ℕ := CNTC + 1
  let WSS : ℕ := SB + 6 * capS
  let SW : ℕ := WSS + 6 * capS
  let SOFF : ℕ := SW + 6 * capS
  let CNTS : ℕ := SOFF + (nT + 1)
  let OB : ℕ := CNTS + 1
  let SCR : ℕ := OB + n * nSub
  let LAY : ℕ := SCR + SCRsz
  let KEYS : ℕ := LAY + 4 * LayCap
  let PRW : ℕ := KEYS + 6 * KeyCap
  let LAYI : ℕ := PRW + (3 * PrwCap + 3)
  let PRT : ℕ := LAYI + (LayCap + 1)
  let CNT : ℕ := PRT + n
  let TJ : ℕ := CNT + 1
  { RE := RE, n := n, nSub := nSub, nE := nE, nT := nT, nRd := nRd, nCls := nCls, space := space,
    B := B, LO := LO, cap := cap, Itot := Itot, capC := capC, capS := capS, LayCap := LayCap, PrwCap := PrwCap, KeyCap := KeyCap, SCRsz := SCRsz, RW := RW, WS := WS, RD := RD, RO := RO, PRJ := PRJ, BLK := BLK, BO := BO, CNTR := CNTR, PCL := PCL, PH := PH, ORIG := ORIG, CO := CO, CJ := CJ, JINV := JINV, CM := CM, POS := POS, PAR := PAR, RS := RS, WSR := WSR, RBO := RBO, CB := CB, WSC := WSC, CW := CW, COFF := COFF, CNTC := CNTC, SB := SB, WSS := WSS, SW := SW, SOFF := SOFF, CNTS := CNTS, OB := OB, SCR := SCR, LAY := LAY, KEYS := KEYS, PRW := PRW, LAYI := LAYI, PRT := PRT, CNT := CNT, TJ := TJ,
    hB := rfl, hLO := rfl, hcap := rfl, hItot := rfl, hcapC := rfl, hcapS := rfl, hLayCap := rfl, hPrwCap := rfl, hKeyCap := rfl, hSCRsz := rfl, hRW := rfl, hWS := rfl, hRD := rfl, hRO := rfl, hPRJ := rfl, hBLK := rfl, hBO := rfl, hCNTR := rfl, hPCL := rfl, hPH := rfl, hORIG := rfl, hCO := rfl, hCJ := rfl, hJINV := rfl, hCM := rfl, hPOS := rfl, hPAR := rfl, hRS := rfl, hWSR := rfl, hRBO := rfl, hCB := rfl, hWSC := rfl, hCW := rfl, hCOFF := rfl, hCNTC := rfl, hSB := rfl, hWSS := rfl, hSW := rfl, hSOFF := rfl, hCNTS := rfl, hOB := rfl, hSCR := rfl, hLAY := rfl, hKEYS := rfl, hPRW := rfl, hLAYI := rfl, hPRT := rfl, hCNT := rfl, hTJ := rfl,
    hfit := by
      unfold sr2h2qcfzgCells at hfit
      omega }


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
`sr2h2qcfzg_cells_le`: `sr2h2qcfzgCells n nSub nE nT nRd nCls ≤ 14 nT + 500 (n+1)^5` from `nE ≤ n^3`, `nSub ≤ 64 n`, `nRd ≤ n n`, `nCls ≤ 64 n^2`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfzg_cells_le {n nSub nE nT nRd nCls : ℕ} (hE : nE ≤ n ^ 3) (hSub : nSub ≤ 64 * n)
    (hRd : nRd ≤ n * n) (hCls : nCls ≤ 64 * n ^ 2) :
    sr2h2qcfzgCells n nSub nE nT nRd nCls ≤ 14 * nT + 600 * (n + 1) ^ 5 := by
  unfold sr2h2qcfzgCells
  have e5 : n ^ 5 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have e4 : n ^ 4 ≤ (n + 1) ^ 5 := le_trans (Nat.pow_le_pow_left (by omega) 4) (Nat.pow_le_pow_right (by omega) (by omega))
  have e3 : n ^ 3 ≤ (n + 1) ^ 5 := le_trans (Nat.pow_le_pow_left (by omega) 3) (Nat.pow_le_pow_right (by omega) (by omega))
  have e2 : n ^ 2 ≤ (n + 1) ^ 5 := le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) (by omega))
  have e1 : n ≤ (n + 1) ^ 5 := le_trans (Nat.le_self_pow (by norm_num) n) (le_trans e5 le_rfl)
  have h1 : nE * n ≤ (n + 1) ^ 5 := le_trans (by calc nE * n ≤ n ^ 3 * n := Nat.mul_le_mul_right _ hE
                                                    _ = n ^ 4 := by ring) e4
  have h2 : nE * nRd ≤ (n + 1) ^ 5 := le_trans (by calc nE * nRd ≤ n ^ 3 * (n * n) := Nat.mul_le_mul hE hRd
                                                    _ = n ^ 5 := by ring) e5
  have h3 : n * nSub ≤ 64 * (n * n) := by
    calc n * nSub ≤ n * (64 * n) := Nat.mul_le_mul_left _ hSub
      _ = 64 * (n * n) := by ring
  have e0 : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have q3 : n * n * n = n ^ 3 := by ring
  have q2 : n * n = n ^ 2 := by ring
  have hE' : nE ≤ n * n * n := by rw [q3]; exact hE
  have hCls' : nCls ≤ 64 * (n * n) := by rw [q2]; exact hCls
  have f3 : n * n * n ≤ (n + 1) ^ 5 := by rw [q3]; exact e3
  have f2 : n * n ≤ (n + 1) ^ 5 := by rw [q2]; exact e2
  generalize n * nSub = a at *
  generalize nE * n = b at *
  generalize nE * nRd = c at *
  generalize n * n * n = s3 at *
  generalize n * n = s2 at *
  generalize (n + 1) ^ 5 = t at *
  omega

end APSPResearch.Modular.SharedRows

end
end

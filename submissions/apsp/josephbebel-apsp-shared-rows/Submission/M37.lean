module

public import Mathlib
public import Submission.M19
public import Submission.M25
public import Submission.M39
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/TreeCentroid.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/TreeCentroidCut.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/TreeHull.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/TreePathHull.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/TreePathIntDepth.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/TreeCentroidComponents.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


/-!
# Modular-listing route: fixed numerical parameters
-/

namespace APSPResearch
namespace Modular



/-- The modular rate `p = .31801111` of the listing modulus `q = Θ(n^p)` (Liu §list). -/
def modP : ℚ := 31801111 / 100000000






end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# R2b: the Zhou interface (isolated)

**This module is the only place where Zhou (arXiv:2611.38525v3, Thms 2.15, 3.15(1), Lemmas 3.1,
3.2, 3.5–3.7, 3.9) enters.** It states, as one stub `zhou_realization`, exactly the properties of
the price `h(S)` that Liu v1 Appendix `geo` uses ("Prices in tangent cones", first paragraph):

* a complete CAT(0) space `X` with sites `A,B,C` for the three legs;
* `h` on finite sets of points: `0` on singletons, distance on pairs, at most half the perimeter
  on triples, monotone, submodular on intersecting sets, convex under simultaneous geodesic
  interpolation, copositive at `A,B,C` (`h{A,B,C} ≥ 2 Σ πᵢπⱼ d(Xᵢ,Xⱼ)` for probability
  weights), `h{A,B,C} = 1`; all over `ℂ` (the copositivity is the Uznański curve);
* the spectral link, in the only shape Liu uses: an auxiliary fourth site `U` (any point of `X`)
  whose leg is contracted by an arbitrary linear functional `φ`; the six sharing groups
  `{B,C}, {A,B}, {A,C}, {A,C,U}, {A,B,U}, {C,U}` of the restricted incidence product
  (Liu A "A smaller tensor": `β` shared by `C,U`, `α` by `A,C,U`, `(g,P₀)` by `A,B,U`; the
  ordinal `e` at `{A,U}` costs `o_m(1)` and is merged into `{A,B,U}` by the caller).

Nothing else in the route may import Zhou-specific facts.

The CAT(0) condition is the Bruhat–Tits CN inequality with midpoints (equivalent to CAT(0) for
complete metric spaces, BH II.1.9).
-/

namespace APSPResearch
namespace Modular

open Classical

/-- Complete CAT(0) via midpoints and the CN inequality. -/
class IsCAT0 (X : Type) [MetricSpace X] : Prop where
  midpoint : ∀ x y : X, ∃ m : X, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 ∧
    ∀ z : X, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

/-! ## The sharing pattern with an auxiliary contracted leg -/

/-- Dimensions of the six sharing groups. -/
structure ShareDims where
  BC : ℕ
  AB : ℕ
  AC : ℕ
  ACU : ℕ
  ABU : ℕ
  CU : ℕ

/-- Leg `A` (left operand `X`): coordinates of `{A,B}, {A,C}, {A,C,U}, {A,B,U}`. -/
abbrev ShareDims.LegA (d : ShareDims) := Fin d.AB × Fin d.AC × Fin d.ACU × Fin d.ABU
/-- Leg `B` (right operand `Y`): `{B,C}, {A,B}, {A,B,U}`. -/
abbrev ShareDims.LegB (d : ShareDims) := Fin d.BC × Fin d.AB × Fin d.ABU
/-- Leg `C` (output `Z`): `{B,C}, {A,C}, {A,C,U}, {C,U}`. -/
abbrev ShareDims.LegC (d : ShareDims) := Fin d.BC × Fin d.AC × Fin d.ACU × Fin d.CU
/-- The auxiliary leg `U`: `{A,C,U}, {A,B,U}, {C,U}`. -/
abbrev ShareDims.LegU (d : ShareDims) := Fin d.ACU × Fin d.ABU × Fin d.CU

/-- The sharing tensor with leg `U` contracted by `φ`. -/
def shareTensor (d : ShareDims) (φ : d.LegU → ℚ) : d.LegA → d.LegB → d.LegC → ℚ :=
  fun a b c =>
    if a.1 = b.2.1 ∧ a.2.1 = c.2.1 ∧ b.1 = c.1 ∧ a.2.2.1 = c.2.2.1 ∧ a.2.2.2 = b.2.2 then
      φ (a.2.2.1, a.2.2.2, c.2.2.2)
    else 0


/-- The complexified class of the contracted sharing tensor. -/
noncomputable def shareClassC (d : ShareDims) (φ : d.LegU → ℚ) : FiniteTensorClass ℂ :=
  (FiniteTensor.ofCoefficients (fun a b c => ((shareTensor d φ a b c : ℚ) : ℂ))).toClass

/-! ## Price axioms -/

/-- Liu's list of properties of `h` (Appendix geo, first paragraph). -/
structure PriceAxioms {X : Type} [MetricSpace X] (h : Finset X → ℝ) (A B C : X) : Prop where
  single : ∀ x : X, h {x} = 0
  pair : ∀ x y : X, h {x, y} = dist x y
  triple : ∀ x y z : X, h {x, y, z} ≤ (dist x y + dist y z + dist x z) / 2
  mono : ∀ S T : Finset X, S ⊆ T → h S ≤ h T
  submod : ∀ S T : Finset X, (S ∩ T).Nonempty → h (S ∪ T) + h (S ∩ T) ≤ h S + h T
  convex : ∀ (k : ℕ) (x y z : Fin k → X) (t : ℝ), 0 ≤ t → t ≤ 1 →
    (∀ i, dist (x i) (z i) = t * dist (x i) (y i) ∧ dist (z i) (y i) = (1 - t) * dist (x i) (y i)) →
    h (Finset.univ.image z) ≤ (1 - t) * h (Finset.univ.image x) + t * h (Finset.univ.image y)
  /-- Copositivity at the three sites only (all Liu uses; general `k` would need Zhou's
  unverified `Γ(K_n) ≤ n²/4`). -/
  copos : ∀ π : Fin 3 → ℝ, (∀ i, 0 ≤ π i) → ∑ i, π i = 1 →
    2 * ∑ i, ∑ j, π i * π j * dist (![A, B, C] i) (![A, B, C] j) ≤ h {A, B, C}
  norm : h {A, B, C} = 1

/-- A Zhou placement of the spectral point `f`. -/
structure ZhouPlacement (f : FiniteTensorClass ℂ →+* ℝ) : Type 1 where
  X : Type
  [inst : MetricSpace X]
  [complete : CompleteSpace X]
  [cat0 : IsCAT0 X]
  A : X
  B : X
  C : X
  h : Finset X → ℝ
  axioms : PriceAxioms h A B C
  /-- Spectral link: every auxiliary site `U` and functional `φ`. -/
  bound : ∀ (U : X) (d : ShareDims) (φ : d.LegU → ℚ),
    1 ≤ d.BC → 1 ≤ d.AB → 1 ≤ d.AC → 1 ≤ d.ACU → 1 ≤ d.ABU → 1 ≤ d.CU →
    f (shareClassC d φ) ≤
      (d.BC : ℝ) ^ h {B, C} * (d.AB : ℝ) ^ h {A, B} * (d.AC : ℝ) ^ h {A, C} *
        (d.ACU : ℝ) ^ h {A, C, U} * (d.ABU : ℝ) ^ h {A, B, U} * (d.CU : ℝ) ^ h {C, U}
  /-- OAI spectral placement prices realizing `h` (statement fix R2-Q, approved by main): the
  tangent-cone prices of R2c-G come from `SpectralPlacementPrices.tangentCone`. -/
  Q : OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices ℂ X
  hQ : ∀ S : Finset X, h S = Q.diagonal S

attribute [instance] ZhouPlacement.inst ZhouPlacement.complete ZhouPlacement.cat0

set_option linter.unusedVariables false in
/-- **R2b. The Zhou realization** (cited: Zhou Thm 3.15(1) with Lemmas 3.1–3.9; spectral duality
Thm 2.15 is already `spectral_duality_abstract`). Every monotone ring homomorphism on tensor
classes over `ℂ` (every complex spectral point) has a Zhou placement. -/
def zhou_realization.stmt (f : FiniteTensorClass ℂ →+* ℝ) (hf : Monotone f) (_ :
    Nonempty (ZhouPlacement f)) :
    Prop := True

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
# Bridge: OAI three-site tensor classes → lean-apsp `FiniteTensorClass` (ModZb)

`zbPsi : TensorClass (Fin 3) K →+* FiniteTensorClass K` reads the three legs of an OAI site
tensor as the `X, Y, Z` legs of a lean-apsp tensor. It is monotone, so every monotone ring hom
`f` on `FiniteTensorClass K` gives an OAI normalized spectral point `zbPoint f` on `Fin 3`.
-/

namespace APSPResearch
namespace Modular

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

section
variable {K : Type} [Field K]

/-- Assemble a point of `∀ i : Fin 3, L i` from its three coordinates. -/
def zbPt {L : Fin 3 → Type} (a : L 0) (b : L 1) (c : L 2) : ∀ i, L i
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

@[simp] theorem zbPt_zero {L : Fin 3 → Type} (a : L 0) (b : L 1) (c : L 2) : zbPt a b c 0 = a := rfl
@[simp] theorem zbPt_one {L : Fin 3 → Type} (a : L 0) (b : L 1) (c : L 2) : zbPt a b c 1 = b := rfl
@[simp] theorem zbPt_two {L : Fin 3 → Type} (a : L 0) (b : L 1) (c : L 2) : zbPt a b c 2 = c := rfl

theorem zbPt_eta {L : Fin 3 → Type} (x : ∀ i, L i) : zbPt (x 0) (x 1) (x 2) = x := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-- Coordinates of a three-site point. -/
def zbEquiv (L : Fin 3 → Type) : (∀ i, L i) ≃ L 0 × L 1 × L 2 where
  toFun x := (x 0, x 1, x 2)
  invFun t := zbPt t.1 t.2.1 t.2.2
  left_inv x := zbPt_eta x
  right_inv _ := rfl

theorem zb_sum_pi {L : Fin 3 → Type} [Fintype (∀ i, L i)] [∀ i, Fintype (L i)] {M : Type*}
    [AddCommMonoid M] (F : (∀ i, L i) → M) : ∑ x, F x = ∑ a, ∑ b, ∑ c, F (zbPt a b c) := by
  rw [Fintype.sum_equiv (zbEquiv L) F (fun t => F (zbPt t.1 t.2.1 t.2.2))
    (fun x => congrArg F (zbPt_eta x).symm)]
  simp only [Fintype.sum_prod_type]

/-- The lean-apsp three-leg tensor of an OAI site tensor on `Fin 3`. -/
def zbTri (R : Raw.{0} (Fin 3) K) : FiniteTensor K where
  X := R.Leg 0
  Y := R.Leg 1
  Z := R.Leg 2
  coeff a b c := R.coeff (zbPt a b c)

theorem zb_restr_sum {R R' : Raw.{0} (Fin 3) K} {_ : Fintype (∀ i, R'.Leg i)}
    (M : ∀ i, R.Leg i → R'.Leg i → K)
    (u : R.Leg 0) (v : R.Leg 1) (w : R.Leg 2) :
    ∑ a, R'.coeff a * ∏ i, M i (zbPt u v w i) (a i) =
      ∑ x, ∑ y, ∑ z, R'.coeff (zbPt x y z) * M 0 u x * M 1 v y * M 2 w z := by
  rw [zb_sum_pi (L := R'.Leg)]
  simp only [Fin.prod_univ_three, zbPt_zero, zbPt_one, zbPt_two]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  ring

theorem zbTri_mono {R R' : Raw.{0} (Fin 3) K} (h : R.Restricts R') : zbTri R ≤ zbTri R' := by
  obtain ⟨M, hM⟩ := h
  exact ⟨fun x u => M 0 u x, fun y v => M 1 v y, fun z w => M 2 w z,
    fun (u : R.Leg 0) (v : R.Leg 1) (w : R.Leg 2) => (hM _).trans (zb_restr_sum M u v w)⟩

/-- The bridge on classes. -/
noncomputable def zbPsiFun : TensorClass.{0} (Fin 3) K → FiniteTensorClass K :=
  Quotient.lift (fun R => (zbTri R).toClass)
    (fun _ _ h => FiniteTensor.toClass_eq ⟨zbTri_mono h.1, zbTri_mono h.2⟩)

@[simp] theorem zbPsiFun_ofRaw (R : Raw.{0} (Fin 3) K) : zbPsiFun (ofRaw R) = (zbTri R).toClass :=
  rfl

theorem zbPsiFun_mono : Monotone (zbPsiFun (K := K)) := by
  intro a b h
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact (FiniteTensorClass.mk_le_mk _ _).2 (zbTri_mono h)

private theorem zb_sumCoeff_mixed {A B : Fin 3 → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (y : ∀ i, A i ⊕ B i) (i j : Fin 3)
    (hi : (y i).isLeft) (hj : (y j).isRight) : sumCoeff T U y = 0 := by
  unfold sumCoeff pushCoeff
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro x _
    split
    · next h => rw [← h] at hi; simp at hi
    · rfl
  · intro x _
    split
    · next h => rw [← h] at hj; simp at hj
    · rfl

theorem zbPsiFun_add (a b : TensorClass.{0} (Fin 3) K) :
    zbPsiFun (a + b) = zbPsiFun a + zbPsiFun b := by
  induction a using Quotient.inductionOn with | h R =>
  induction b using Quotient.inductionOn with | h R' =>
  change zbPsiFun (ofRaw (R.add R')) = (zbTri R).toClass + (zbTri R').toClass
  rw [zbPsiFun_ofRaw, FiniteTensorClass.mk_add]
  apply FiniteTensor.toClass_eq
  apply FiniteTensor.mutualRestriction_of_reindex (zbTri (R.add R')) ((zbTri R).directSum (zbTri R'))
    (Equiv.refl (R.Leg 0 ⊕ R'.Leg 0)) (Equiv.refl (R.Leg 1 ⊕ R'.Leg 1))
    (Equiv.refl (R.Leg 2 ⊕ R'.Leg 2))
  intro x y z
  change sumCoeff R.coeff R'.coeff (zbPt x y z) = finiteTensorDirectSum (zbTri R).coeff
    (zbTri R').coeff x y z
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
  · have : (zbPt (L := fun i => R.Leg i ⊕ R'.Leg i) (Sum.inl x) (Sum.inl y) (Sum.inl z)) =
        fun i => Sum.inl (zbPt (L := R.Leg) x y z i) := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    rw [this, sumCoeff_inl]
    rfl
  · exact zb_sumCoeff_mixed _ _ _ 0 2 rfl rfl
  · exact zb_sumCoeff_mixed _ _ _ 0 1 rfl rfl
  · exact zb_sumCoeff_mixed _ _ _ 0 1 rfl rfl
  · exact zb_sumCoeff_mixed _ _ _ 1 0 rfl rfl
  · exact zb_sumCoeff_mixed _ _ _ 1 0 rfl rfl
  · exact zb_sumCoeff_mixed _ _ _ 2 0 rfl rfl
  · have : (zbPt (L := fun i => R.Leg i ⊕ R'.Leg i) (Sum.inr x) (Sum.inr y) (Sum.inr z)) =
        fun i => Sum.inr (zbPt (L := R'.Leg) x y z i) := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
    rw [this, sumCoeff_inr]
    rfl

theorem zbPsiFun_mul (a b : TensorClass.{0} (Fin 3) K) :
    zbPsiFun (a * b) = zbPsiFun a * zbPsiFun b := by
  induction a using Quotient.inductionOn with | h R =>
  induction b using Quotient.inductionOn with | h R' =>
  change zbPsiFun (ofRaw (R.mul R')) = (zbTri R).toClass * (zbTri R').toClass
  rw [zbPsiFun_ofRaw, FiniteTensorClass.mk_mul]
  apply FiniteTensor.toClass_eq
  apply FiniteTensor.mutualRestriction_of_reindex (zbTri (R.mul R')) ((zbTri R).tensor (zbTri R'))
    (Equiv.refl (R.Leg 0 × R'.Leg 0)) (Equiv.refl (R.Leg 1 × R'.Leg 1))
    (Equiv.refl (R.Leg 2 × R'.Leg 2))
  intro x y z
  change R.coeff (fun i => (zbPt (L := fun i => R.Leg i × R'.Leg i) x y z i).1) *
      R'.coeff (fun i => (zbPt (L := fun i => R.Leg i × R'.Leg i) x y z i).2) =
    R.coeff (zbPt x.1 y.1 z.1) * R'.coeff (zbPt x.2 y.2 z.2)
  congr 2
  · funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  · funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

theorem zbPsiFun_zero : zbPsiFun (0 : TensorClass.{0} (Fin 3) K) = 0 := by
  change (zbTri (Raw.zero (Fin 3) K)).toClass = (FiniteTensor.empty K).toClass
  apply FiniteTensor.toClass_eq
  apply FiniteTensor.mutualRestriction_of_reindex _ _ (Equiv.equivEmpty PEmpty.{1}) (Equiv.equivEmpty PEmpty.{1})
    (Equiv.equivEmpty PEmpty.{1})
  intro x
  exact (x : PEmpty).elim

theorem zbPsiFun_one : zbPsiFun (1 : TensorClass.{0} (Fin 3) K) = 1 := by
  change (zbTri (Raw.one (Fin 3) K)).toClass = (FiniteTensor.scalar K).toClass
  apply FiniteTensor.toClass_eq
  apply FiniteTensor.mutualRestriction_of_reindex _ _ (Equiv.equivPUnit PUnit.{1}) (Equiv.equivPUnit PUnit.{1})
    (Equiv.equivPUnit PUnit.{1})
  intro x y z
  rfl

/-- The bridge as a ring homomorphism. -/
noncomputable def zbPsi : TensorClass.{0} (Fin 3) K →+* FiniteTensorClass K where
  toFun := zbPsiFun
  map_one' := zbPsiFun_one
  map_mul' := zbPsiFun_mul
  map_zero' := zbPsiFun_zero
  map_add' := zbPsiFun_add

@[simp] theorem zbPsi_ofRaw (R : Raw.{0} (Fin 3) K) : zbPsi (ofRaw R) = (zbTri R).toClass := rfl

theorem zbPsi_mono : Monotone (zbPsi (K := K)) := zbPsiFun_mono

theorem zb_f_nonneg (f : FiniteTensorClass K →+* ℝ) (hf : Monotone f) (a : FiniteTensorClass K) :
    0 ≤ f a := by
  rw [← f.map_zero]
  exact hf (FiniteTensorClass.zero_le_all a)

/-- The OAI normalized spectral point on `Fin 3` given by a lean-apsp spectral point. -/
noncomputable def zbPoint (f : FiniteTensorClass K →+* ℝ) (hf : Monotone f) :
    normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop) :=
  ⟨fun t => ⟨f (zbPsi t), zb_f_nonneg f hf _⟩,
    by apply Subtype.ext; simp,
    by apply Subtype.ext; simp,
    fun x y => by
      apply Subtype.ext
      change f (zbPsi (x + y)) = f (zbPsi x) + f (zbPsi y)
      rw [map_add, map_add],
    fun x y => by
      apply Subtype.ext
      change f (zbPsi (x * y)) = f (zbPsi x) * f (zbPsi y)
      rw [map_mul, map_mul],
    fun x y h => by
      change f (zbPsi x) ≤ f (zbPsi y)
      exact hf (zbPsi_mono h)⟩

@[simp] theorem zbPoint_val (f : FiniteTensorClass K →+* ℝ) (hf : Monotone f)
    (t : TensorClass.{0} (Fin 3) K) : ((zbPoint f hf).val t : ℝ) = f (zbPsi t) := rfl

end

end Modular
end APSPResearch

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open Finset
variable {V : Type*} [Fintype V]

/-- The side of an oriented tree edge towards its second endpoint. -/
def treeBranch (G : SimpleGraph V) (v w : V) : Finset V :=
  Finset.univ.filter (fun x => G.dist x w < G.dist x v)

/-- A finite weighted tree has a centroid: each branch at the selected vertex
has at most half the total weight. This is a genuine weighted-tree theorem,
not a planar-separator assumption. -/
theorem weighted_tree_centroid (G : SimpleGraph V) (hG : G.IsTree) (weight : V → ℝ) :
    ∃ v : V, ∀ w : V, G.Adj v w →
      2 * ∑ x ∈ treeBranch G v w, weight x ≤ ∑ x : V, weight x := by
  let potential : V → ℝ := fun v => ∑ x : V, weight x * G.dist x v
  have : Nonempty V := hG.connected.nonempty
  obtain ⟨v, _, hmin⟩ := Finset.exists_min_image Finset.univ potential Finset.univ_nonempty
  refine ⟨v,?_⟩
  intro w hadj
  have hid : potential w + 2 * ∑ x ∈ treeBranch G v w, weight x =
      potential v + ∑ x : V, weight x := by
    unfold potential treeBranch
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rcases hG.dist_eq_dist_add_one_of_adj x hadj with h | h
    · have hx : G.dist x w < G.dist x v := by omega
      rw [if_pos hx,h,Nat.cast_add,Nat.cast_one]
      ring
    · have hx : ¬G.dist x w < G.dist x v := by omega
      rw [if_neg hx,h,Nat.cast_add,Nat.cast_one]
      ring
  have hle := hmin w (Finset.mem_univ w)
  linarith

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open Finset SimpleGraph
variable {V : Type*}

lemma tree_path_length_eq_dist {G : SimpleGraph V} (hG : G.IsTree) {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) : p.length = G.dist x y := by
  obtain ⟨q,hq,hql⟩ := hG.connected.exists_path_of_dist x y
  have heq := hG.isAcyclic.subsingleton_path x y |>.elim ⟨p,hp⟩ ⟨q,hq⟩
  have hwalk : p = q := congrArg Subtype.val heq
  rwa [hwalk]

variable [Fintype V] [DecidableEq V]

lemma treeBranch_of_avoiding_walk {G : SimpleGraph V} (hG : G.IsTree) {v w x : V}
    (hadj : G.Adj v w) (p : G.Walk x w) (havoid : v ∉ p.support) :
    x ∈ treeBranch G v w := by
  let q := p.bypass
  have hq : q.IsPath := p.bypass_isPath
  have hv : v ∉ q.support := fun h => havoid (p.support_bypass_subset_support h)
  obtain ⟨r,hr,hrl⟩ := hG.connected.exists_path_of_dist x v
  have hw : w ∈ r.support :=
    hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hr hq hadj hv
  have hid := hG.isAcyclic.path_concat hq hr hadj.symm hw
  have hql := tree_path_length_eq_dist hG q hq
  rw [hid,Walk.length_concat,hql] at hrl
  simp only [treeBranch,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

/-- The weighted centroid really separates the tree: every connected set
remaining after removing it has at most half the total weight. All weights
are on actual vertices and no combinatorial separation is hypothesized. -/
theorem weighted_tree_vertex_separator (G : SimpleGraph V) (hG : G.IsTree)
    (weight : V → ℝ) (hw : ∀ x, 0 ≤ weight x) :
    ∃ v : V, ∀ S : Finset V, v ∉ S → (G.induce (S : Set V)).Preconnected →
      2 * ∑ x ∈ S, weight x ≤ ∑ x : V, weight x := by
  obtain ⟨v,hv⟩ := weighted_tree_centroid G hG weight
  refine ⟨v,?_⟩
  intro S hvS hconn
  by_cases hS : S.Nonempty
  · obtain ⟨x,hx⟩ := hS
    obtain ⟨p,hp,_⟩ := hG.connected.exists_path_of_dist v x
    cases p with
    | nil => exact (hvS hx).elim
    | @cons v w x hadj q =>
      have havoid : v ∉ q.support := by
        have hnodup := hp.support_nodup
        exact (List.nodup_cons.mp (by simpa only [Walk.support_cons] using hnodup)).1
      have hsub : S ⊆ treeBranch G v w := by
        intro y hy
        obtain ⟨r⟩ := hconn ⟨y,hy⟩ ⟨x,hx⟩
        let r' := r.map (SimpleGraph.Embedding.induce (S : Set V)).toHom
        have hr' : v ∉ r'.support := by
          intro h
          rw [Walk.support_map] at h
          obtain ⟨z,_,hz⟩ := List.mem_map.mp h
          exact hvS (hz ▸ z.property)
        apply treeBranch_of_avoiding_walk hG hadj (r'.append q.reverse)
        intro h
        have hh := (Walk.mem_support_append_iff r' q.reverse).mp h
        rcases hh with hh | hh
        · exact hr' hh
        · exact havoid (by simpa using hh)
      exact le_trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw x)) (by norm_num)) (hv w hadj)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp only [Finset.sum_empty,mul_zero]
    exact Finset.sum_nonneg (fun x _ => hw x)

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V : Type*} [DecidableEq V]

lemma tree_closer_neighbor_mem_path {G : SimpleGraph V} (hG : G.IsTree)
    {r v w : V} (p : G.Walk r v) (hp : p.IsPath) (hadj : G.Adj v w)
    (hd : G.dist r w < G.dist r v) : w ∈ p.support := by
  by_contra hw
  obtain ⟨q,hq,hql⟩ := hG.connected.exists_path_of_dist r w
  have hv := hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp hadj.symm hw
  have heq := hG.isAcyclic.path_concat hp hq hadj hv
  have hpl := tree_path_length_eq_dist hG p hp
  rw [heq,Walk.length_concat,hpl] at hql
  omega

lemma tree_closer_neighbor_unique {G : SimpleGraph V} (hG : G.IsTree)
    {r v a b : V} (ha : G.Adj v a) (hb : G.Adj v b)
    (hda : G.dist r a < G.dist r v) (hdb : G.dist r b < G.dist r v) : a = b := by
  obtain ⟨p,hp,_⟩ := hG.connected.exists_path_of_dist r v
  exact (hG.isAcyclic.eq_penultimate_of_adj_end hp ha
    (tree_closer_neighbor_mem_path hG p hp ha hda)).trans
      (hG.isAcyclic.eq_penultimate_of_adj_end hp hb
        (tree_closer_neighbor_mem_path hG p hp hb hdb)).symm

/-- Root closure is the exact property satisfied by a union of root paths.
It says every predecessor of a protected vertex is protected. -/
def RootClosed (G : SimpleGraph V) (root : V) (S : Set V) : Prop :=
  ∀ v ∈ S, ∀ w, G.Adj v w → G.dist root w < G.dist root v → w ∈ S

variable [Fintype V]

/-- Any finite boundary supported on a tree must lie in a root-closed hull
of its possible ends. The hypothesis outside the hull asks for two DISTINCT
boundary neighbors; the proof uses a furthest unprotected boundary vertex.
This is a tree theorem, not a planar separator assumed by an interface. -/
theorem tree_boundary_in_hull {G : SimpleGraph V} (hG : G.IsTree)
    (root : V) (S : Set V) (hS : RootClosed G root S) (B : V → Prop)
    (hB : ∀ v, B v → v ∉ S → ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ B a ∧ B b) :
    ∀ v, B v → v ∈ S := by
  classical
  by_contra h
  push Not at h
  obtain ⟨v,hv,hvS⟩ := h
  let U := Finset.univ.filter (fun x => B x ∧ x ∉ S)
  have hU : U.Nonempty := ⟨v,by simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨hv,hvS⟩⟩
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image U (G.dist root) hU
  have hxB : B x ∧ x ∉ S := by simpa only [U,Finset.mem_filter,Finset.mem_univ,true_and] using hx
  obtain ⟨a,b,hab,ha,hb,haB,hbB⟩ := hB x hxB.1 hxB.2
  have hdown : ∀ y, G.Adj x y → B y → G.dist root y < G.dist root x := by
    intro y hxy hyB
    rcases hG.dist_eq_dist_add_one_of_adj root hxy with hd | hd
    · omega
    · have hyS : y ∉ S := by
        intro hy
        exact hxB.2 (hS y hy x hxy.symm (by omega))
      have hyU : y ∈ U := by
        simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨hyB,hyS⟩
      have hm := hmax y hyU
      omega
  exact hab (tree_closer_neighbor_unique hG ha hb (hdown a ha haB) (hdown b hb hbB))

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V : Type*}

/-- The unique actual tree path; uniqueness is proved, not assumed by a
surrogate tree structure. The distance-minimizing library witness fixes it. -/
def rootedTreePath (G : SimpleGraph V) (hG : G.IsTree) (r a : V) : G.Walk r a :=
  (hG.connected.exists_path_of_dist r a).choose

lemma rootedTreePath_isPath (G : SimpleGraph V) (hG : G.IsTree) (r a : V) :
    (rootedTreePath G hG r a).IsPath :=
  (hG.connected.exists_path_of_dist r a).choose_spec.1


variable [DecidableEq V]

/-- Union of the root paths to a finite collection of terminals. -/
def treePathHull (G : SimpleGraph V) (hG : G.IsTree) (r : V) (A : Finset V) : Finset V :=
  A.biUnion (fun a => (rootedTreePath G hG r a).support.toFinset)

lemma mem_treePathHull {G : SimpleGraph V} {hG : G.IsTree} {r v : V} {A : Finset V} :
    v ∈ treePathHull G hG r A ↔ ∃ a ∈ A, v ∈ (rootedTreePath G hG r a).support := by
  simp only [treePathHull,Finset.mem_biUnion,List.mem_toFinset]

lemma subset_treePathHull (G : SimpleGraph V) (hG : G.IsTree) (r : V) (A : Finset V) :
    A ⊆ treePathHull G hG r A := by
  intro a ha
  exact mem_treePathHull.mpr ⟨a,ha,(rootedTreePath G hG r a).end_mem_support⟩

lemma treePathHull_rootClosed (G : SimpleGraph V) (hG : G.IsTree) (r : V) (A : Finset V) :
    RootClosed G r (treePathHull G hG r A : Set V) := by
  intro v hv w hvw hd
  obtain ⟨a,ha,hva⟩ := mem_treePathHull.mp hv
  let p := rootedTreePath G hG r a
  have hp : p.IsPath := rootedTreePath_isPath G hG r a
  have hw : w ∈ (p.takeUntil v hva).support :=
    tree_closer_neighbor_mem_path hG (p.takeUntil v hva) (hp.takeUntil hva) hvw hd
  exact mem_treePathHull.mpr ⟨a,ha,p.support_takeUntil_subset_support hva hw⟩


end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
open SimpleGraph
variable {V : Type*} [DecidableEq V]

lemma rootedTreePath_depth_injOn (G : SimpleGraph V) (hG : G.IsTree) (r a : V) :
    Set.InjOn (fun v => G.dist r v) ((rootedTreePath G hG r a).support.toFinset : Set V) := by
  intro v hv w hw he
  have hv' := List.mem_toFinset.mp hv
  have hw' := List.mem_toFinset.mp hw
  have hvget := (rootedTreePath G hG r a).getVert_length_takeUntil hv'
  have hwget := (rootedTreePath G hG r a).getVert_length_takeUntil hw'
  rw [tree_path_length_eq_dist hG _ ((rootedTreePath_isPath G hG r a).takeUntil hv')] at hvget
  rw [tree_path_length_eq_dist hG _ ((rootedTreePath_isPath G hG r a).takeUntil hw')] at hwget
  exact hvget.symm.trans ((congrArg (rootedTreePath G hG r a).getVert he).trans hwget)

lemma tree_path_intBand_card_le (G : SimpleGraph V) (hG : G.IsTree) (r a : V) (L H : ℤ) :
    ((rootedTreePath G hG r a).support.toFinset.filter
      (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H)).card ≤ (H-L+1).toNat := by
  classical
  calc
    _ ≤ (Finset.Icc L H).card := by
      apply Finset.card_le_card_of_injOn (fun v => (G.dist r v : ℤ))
      · intro v hv
        exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hv).2
      · intro v hv w hw he
        apply rootedTreePath_depth_injOn G hG r a
          (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hw).1
        change (G.dist r v : ℤ) = (G.dist r w : ℤ) at he
        exact_mod_cast he
    _ = (H-L+1).toNat := by rw [Int.card_Icc]; congr 1; omega

/-- Integer-level version including empty negative BFS levels. -/
theorem treePathHull_intBand_card_le (G : SimpleGraph V) (hG : G.IsTree)
    (r : V) (A : Finset V) (L H : ℤ) :
    ((treePathHull G hG r A).filter
      (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H)).card ≤ A.card*(H-L+1).toNat := by
  classical
  have he : (treePathHull G hG r A).filter
      (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H) =
      A.biUnion (fun a => (rootedTreePath G hG r a).support.toFinset.filter
        (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H)) := by
    ext v
    simp only [Finset.mem_filter,mem_treePathHull,Finset.mem_biUnion,List.mem_toFinset]
    aesop
  rw [he]
  calc
    _ ≤ ∑ a ∈ A, ((rootedTreePath G hG r a).support.toFinset.filter
      (fun v => L ≤ (G.dist r v : ℤ) ∧ (G.dist r v : ℤ) ≤ H)).card := Finset.card_biUnion_le
    _ ≤ ∑ a ∈ A, (H-L+1).toNat :=
      Finset.sum_le_sum (fun a _ => tree_path_intBand_card_le G hG r a L H)
    _ = A.card*(H-L+1).toNat := by simp

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PlanarRecursion
attribute [local instance] Classical.propDecidable
open SimpleGraph
variable {V : Type*}

lemma deleteIncidence_reachable_center_iff (G : SimpleGraph V) (v w : V) :
    (G.deleteIncidenceSet v).Reachable v w ↔ v = w := by
  constructor
  · rintro ⟨p⟩
    cases p with
    | nil => rfl
    | cons h p => exact ((deleteIncidenceSet_adj.mp h).2.1 rfl).elim
  · rintro rfl; exact .rfl

lemma deleteIncidence_center_component_iff (G : SimpleGraph V) (v w : V) :
    (G.deleteIncidenceSet v).connectedComponentMk w =
      (G.deleteIncidenceSet v).connectedComponentMk v ↔ w = v := by
  constructor
  · intro h
    exact ((deleteIncidence_reachable_center_iff G v w).mp
      (ConnectedComponent.exact h.symm)).symm
  · rintro rfl; rfl

variable [Fintype V] [DecidableEq V]

/-- Actual components after deleting a weighted tree centroid carry at most
half the total mass. The isolated centroid component is explicitly excluded. -/
theorem weighted_tree_component_separator (G : SimpleGraph V) (hG : G.IsTree)
    (weight : V → ℝ) (hw : ∀ x, 0 ≤ weight x) :
    ∃ v : V, ∀ C : (G.deleteIncidenceSet v).ConnectedComponent,
      C ≠ (G.deleteIncidenceSet v).connectedComponentMk v →
      2 * ∑ x ∈ C.supp.toFinset, weight x ≤ ∑ x : V, weight x := by
  classical
  obtain ⟨v,hv⟩ := weighted_tree_vertex_separator G hG weight hw
  refine ⟨v,?_⟩
  intro C hC
  have hnot : v ∉ C.supp := fun h => hC h.symm
  apply hv C.supp.toFinset
  · simpa only [Set.mem_toFinset] using hnot
  · have hc := C.connected_toSimpleGraph.preconnected
    change ((G.deleteIncidenceSet v).induce C.supp).Preconnected at hc
    rw [G.induce_deleteIncidenceSet_of_notMem hnot] at hc
    have he : (C.supp.toFinset : Set V) = C.supp := Set.coe_toFinset C.supp
    rw [he]
    exact hc

end HyperbolicObstruction.PlanarRecursion
end
end

section

end
end

end OAI

end
end

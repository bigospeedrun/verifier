module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Tactic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Order.Field
public import Submission.M13
public meta import Submission.M8
public import Submission.M9
set_option autoImplicit true
set_option maxHeartbeats 800000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Cube.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/CubeTable/CubeCost.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Fermion/Pascal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/BlockDiagRank.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/KroneckerRank.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/ComparisonCatalyst.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/ComparisonPreorder.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Convex/FixedPoint.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Spectrum/NormalizedStates.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Spectrum/MultiplicativeStates.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Convex/RationalSpan.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Convex/RationalDenominators.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Convex/RationalCone.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Convex/ConeSupport.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Convex/FiniteConeClosed.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Convex/Farkas.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Spectrum/Catalyst.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Spectrum/Coordinates.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Spectrum/StateObstruction.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

/-!
# Lemma 6: Schönhage's identity

Sections 2.1 and 2.2. After Strassen's identity (equation (1)), which the paper
recalls, this file treats Schönhage's. It has ten terms `λ`, each the product of a linear form `φ_λ`
in the seven left variables, a linear form `ψ_λ` in the seven right variables and a linear form
`χ_λ` in the ten output variables. Lemma 6 says that `∑_λ φ_λ ψ_λ χ_λ = G + E`, an identity of
polynomials in the 24 variables: `G` holds the outer product and the inner product that are wanted,
and `E` is an error.

* A linear form is the vector of its coefficients. `formL`, `formR` and `formO` turn it into a
  polynomial, and they are linear (`formL_eq_linearCombination` and its two companions).
* The proof of `lemma_6` is the paper's. The coefficient of `z_ij` comes only from the term `P_ij`.
  In the coefficient of `z₀` the products `x_i y_j` cancel, the cross terms vanish because the
  columns of `p̂` and the rows of `q̂` sum to zero (`pHat_column_sum`, `qHat_row_sum`), and what
  remains is the inner product (`sum_pHat_mul_qHat`).
* Second observation after the lemma: every term contributes to `z₀`, and only `P_ij` contributes to
  `z_ij` (`Term.contributes_z0`, `Term.contributes_z_iff`).

The later files on Section 2 use the second observation and the coefficients of the forms; none of
their proofs uses `lemma_6`.
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-- Equation (1) and the display after it: Strassen's seven products give the product of
two 2 × 2 matrices.  The entries may be blocks, so they are taken in a ring that need not be
commutative. -/
theorem eq_1 {R : Type} [Ring R] (a11 a12 a21 a22 b11 b12 b21 b22 : R) :
    !![a11, a12; a21, a22] * !![b11, b12; b21, b22] =
      !![(a11 + a22) * (b11 + b22) + a22 * (b21 - b11) - (a11 + a12) * b22
            + (a12 - a22) * (b21 + b22),
         a11 * (b12 - b22) + (a11 + a12) * b22;
         (a21 + a22) * b11 + a22 * (b21 - b11),
         (a11 + a22) * (b11 + b22) - (a21 + a22) * b11 + a11 * (b12 - b22)
            + (a21 - a11) * (b11 + b12)] := by
  simp only [Matrix.mul_fin_two, EmbeddingLike.apply_eq_iff_eq, Matrix.vecCons_inj, and_true]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> noncomm_ring

/-! ### The alphabets -/

/-- The left variables, listed: `x i` is `.inl i`, and `p i j` is `.inr (i, j)`. -/
def LeftVar.equiv : LeftVar ≃ Fin 3 ⊕ Fin 2 × Fin 2 where
  toFun
    | .x i => .inl i
    | .p i j => .inr (i, j)
  invFun
    | .inl i => .x i
    | .inr (i, j) => .p i j
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with _ | ⟨_, _⟩ <;> rfl

/-- The right variables, listed: `y j` is `.inl j`, and `q i j` is `.inr (i, j)`. -/
def RightVar.equiv : RightVar ≃ Fin 3 ⊕ Fin 2 × Fin 2 where
  toFun
    | .y j => .inl j
    | .q i j => .inr (i, j)
  invFun
    | .inl j => .y j
    | .inr (i, j) => .q i j
  left_inv t := by cases t <;> rfl
  right_inv t := by rcases t with _ | ⟨_, _⟩ <;> rfl

/-- The terms, listed: `P i j` is `some (i, j)`, and `P0` is `none`. -/
def Term.equiv : Term ≃ Option (Fin 3 × Fin 3) where
  toFun
    | .P i j => some (i, j)
    | .P0 => none
  invFun
    | some (i, j) => .P i j
    | none => .P0
  left_inv t := by cases t <;> rfl
  right_inv t := by rcases t with _ | ⟨_, _⟩ <;> rfl

/-- Section 2.2: there are "seven left variables". -/
theorem card_leftVar : Fintype.card LeftVar = 7 := by
  simp [Fintype.card_congr LeftVar.equiv]

/-- Section 2.2: there are "seven right variables". -/
theorem card_rightVar : Fintype.card RightVar = 7 := by
  simp [Fintype.card_congr RightVar.equiv]

/-- Section 2.2: "Schönhage's identity has ten terms". -/
theorem card_term : Fintype.card Term = 10 := by
  simp [Fintype.card_congr Term.equiv]

/-- A sum over the ten terms, split into the `P_ij` and `P₀`. -/
private theorem sum_term {A : Type*} [AddCommMonoid A] (f : Term → A) :
    ∑ lam, f lam = ∑ i, ∑ j, f (.P i j) + f .P0 := by
  rw [← Term.equiv.symm.sum_comp f, Fintype.sum_option, Fintype.sum_prod_type, add_comm]
  rfl

/-! ### Linear forms as polynomials -/

/-- `formL` is the linear map that sends the form consisting of the single variable `s` to the
polynomial `s`. -/
theorem formL_eq_linearCombination (f : LeftVar → ℤ) :
    formL f = Fintype.linearCombination ℤ polyL f := by
  simp only [formL, Fintype.linearCombination_apply, MvPolynomial.smul_eq_C_mul]

/-- `formR` is the linear map that sends the form consisting of the single variable `t` to the
polynomial `t`. -/
theorem formR_eq_linearCombination (f : RightVar → ℤ) :
    formR f = Fintype.linearCombination ℤ polyR f := by
  simp only [formR, Fintype.linearCombination_apply, MvPolynomial.smul_eq_C_mul]

/-- `formO` is the linear map that sends the form consisting of the single variable `z` to the
polynomial `z`. -/
theorem formO_eq_linearCombination (f : OutVar → ℤ) :
    formO f = Fintype.linearCombination ℤ polyO f := by
  simp only [formO, Fintype.linearCombination_apply, MvPolynomial.smul_eq_C_mul]

/-- The form consisting of a single left variable is that variable. -/
theorem formL_single (s : LeftVar) : formL (Pi.single s 1) = polyL s := by
  simp [formL_eq_linearCombination]

/-- The form consisting of a single right variable is that variable. -/
theorem formR_single (t : RightVar) : formR (Pi.single t 1) = polyR t := by
  simp [formR_eq_linearCombination]

/-- The form consisting of a single output variable is that variable. -/
theorem formO_single (z : OutVar) : formO (Pi.single z 1) = polyO z := by
  simp [formO_eq_linearCombination]

/-- Section 2.2, the display of the linear forms: `φ_{P_ij} = x_i + p̂_ij`. -/
theorem formL_phi_P (i j : Fin 3) : formL (phi (.P i j)) = polyL (.x i) + formL (pHat i j) := by
  simp [phi, xForm, formL_eq_linearCombination]

/-- Section 2.2, the display of the linear forms: `ψ_{P_ij} = y_j + q̂_ij`. -/
theorem formR_psi_P (i j : Fin 3) : formR (psi (.P i j)) = polyR (.y j) + formR (qHat i j) := by
  simp [psi, yForm, formR_eq_linearCombination]

/-- Section 2.2, the display of the linear forms: `χ_{P_ij} = z_ij + z₀`. -/
theorem formO_chi_P (i j : Fin 3) : formO (chi (.P i j)) = polyO (.z i j) + polyO .z0 := by
  simp [chi, zForm, z0Form, formO_eq_linearCombination]

/-- Section 2.2, the display of the linear forms: `φ_{P₀} = -(x₁ + x₂ + x₃)`. -/
theorem formL_phi_P0 : formL (phi .P0) = -(polyL (.x 0) + polyL (.x 1) + polyL (.x 2)) := by
  simp [phi, xForm, formL_eq_linearCombination]

/-- Section 2.2, the display of the linear forms: `ψ_{P₀} = y₁ + y₂ + y₃`. -/
theorem formR_psi_P0 : formR (psi .P0) = polyR (.y 0) + polyR (.y 1) + polyR (.y 2) := by
  simp [psi, yForm, formR_eq_linearCombination]

/-- Section 2.2, the display of the linear forms: `χ_{P₀} = z₀`. -/
theorem formO_chi_P0 : formO (chi .P0) = polyO .z0 :=
  formO_single .z0

/-! ### Lemma 6 -/

/-- Section 2.2: "every column of p̂ […] sums to zero". -/
theorem pHat_column_sum (j : Fin 3) : ∑ i, pHat i j = 0 := by
  fin_cases j <;> simp [Fin.sum_univ_three, pHat]

/-- Section 2.2: "every row of q̂ sums to zero". -/
theorem qHat_row_sum (i : Fin 3) : ∑ j, qHat i j = 0 := by
  fin_cases i <;> simp [Fin.sum_univ_three, qHat]

/-- Section 2.2: "Notice that ∑_{i,j=1}^{3} p̂_ij q̂_ij = ∑_{i,j=1}^{2} p_ij q_ij is the desired
inner product." -/
theorem sum_pHat_mul_qHat :
    ∑ i : Fin 3, ∑ j : Fin 3, formL (pHat i j) * formR (qHat i j)
      = ∑ i : Fin 2, ∑ j : Fin 2, polyL (.p i j) * polyR (.q i j) := by
  simp [Fin.sum_univ_three, Fin.sum_univ_two, pHat, qHat, pForm, qForm,
    formL_eq_linearCombination, formR_eq_linearCombination]

/-- **Lemma 6**.  "Summing over the ten terms, ∑_λ φ_λ ψ_λ χ_λ = G + E, where E :=
∑_{i,j=1}^{3} (x_i q̂_ij + p̂_ij y_j + p̂_ij q̂_ij) z_ij."  An identity of polynomials with integer
coefficients in the 24 variables. -/
theorem lemma_6 : ∑ lam, formL (phi lam) * formR (psi lam) * formO (chi lam) = G + E := by
  -- The column sums of p̂ and the row sums of q̂, as identities of polynomials.
  have hcol : ∀ j, ∑ i, formL (pHat i j) = 0 := fun j => by
    simp only [formL_eq_linearCombination, ← map_sum, pHat_column_sum, map_zero]
  have hrow : ∀ i, ∑ j, formR (qHat i j) = 0 := fun i => by
    simp only [formR_eq_linearCombination, ← map_sum, qHat_row_sum, map_zero]
  simp only [Fin.sum_univ_three] at hcol hrow
  -- Write out the ten terms, and write the inner product in G as ∑ p̂_ij q̂_ij.
  simp only [sum_term, formL_phi_P, formR_psi_P, formO_chi_P, formL_phi_P0, formR_psi_P0,
    formO_chi_P0, G, E, ← sum_pHat_mul_qHat, Fin.sum_univ_three]
  -- The coefficients of the z_ij agree term by term.  In the coefficient of z₀ the products x_i y_j
  -- cancel, and the cross terms are ∑_i x_i ∑_j q̂_ij + ∑_j y_j ∑_i p̂_ij = 0.
  linear_combination polyO .z0 * (polyL (.x 0) * hrow 0 + polyL (.x 1) * hrow 1
    + polyL (.x 2) * hrow 2 + polyR (.y 0) * hcol 0 + polyR (.y 1) * hcol 1 + polyR (.y 2) * hcol 2)

/-! ### Which terms contribute to which output variables -/

/-- Section 2.2, second observation: "every term contributes to z₀". -/
@[simp]
theorem Term.contributes_z0 (lam : Term) : lam.Contributes .z0 := by
  cases lam <;> simp [Term.Contributes, chi, zForm, z0Form]

/-- Section 2.2, second observation: "only P_ij contributes to z_ij". -/
@[simp]
theorem Term.contributes_z_iff (lam : Term) (i j : Fin 3) :
    lam.Contributes (.z i j) ↔ lam = .P i j := by
  cases lam <;> simp [Term.Contributes, chi, zForm, z0Form, Pi.single_apply, eq_comm]

/-- The second observation in one statement: a term contributes to `z` if and only if `z` is inner,
that is `z₀`, or the term is `z.privateTerm`, which is `P_ij` for `z = z_ij`. (This is the term that
the private leaf of Section 2.4.3 has at a level with the variable `z`.) -/
theorem Term.contributes_iff (lam : Term) (z : OutVar) :
    lam.Contributes z ↔ z.IsInner ∨ lam = z.privateTerm := by
  decide +revert

/-- A sum over the terms contributing to `z` has the one summand `P_ij` for `z = z_ij`, and runs
over all terms for `z = z₀`. This is how step (4) of the recursions assembles the slice at `z`. -/
theorem Term.sum_contributes {A : Type*} [AddCommMonoid A] (c : Term → A) (z : OutVar) :
    ∑ lam : Term with lam.Contributes z, c lam
      = match z with
        | .z i j => c (.P i j)
        | .z0 => ∑ lam, c lam := by
  cases z with
  | z i j => simp [filter_eq']
  | z0 => simp

/-- Section 2.2: "the χ_λ forms are all sums of output variables (without any minus signs or other
coefficients)". -/
theorem chi_eq_ite (lam : Term) (z : OutVar) :
    chi lam z = if lam.Contributes z then 1 else 0 := by
  decide +revert

end ThreeSumApsp

end
end

section

/-!
# Lemmas 7 and 8: what `Full` computes

Section 2.3.2. Lemma 7: at the leaf `τ`, `Full(a, b)` multiplies `Φ_τ(a)` by
`Ψ_τ(b)`, and it returns `Mult(a, b)`, whose entry at `w` is the sum of these products over the
leaves contributing to `w` (equation (2)). Lemma 8:
`Mult(a, b)[w] = ∑_{u,v} γ(u₁, v₁, w₁) ⋯ γ(u_L, v_L, w_L) a[u] b[v]`, with the `γ` of equation (3).

* `Φ_τ` and `Ψ_τ` are the same expression for two families of linear forms (`encodeWith`), so what
  holds for both is proved once.
* Lemma 7 is proved by induction on `L`, as in the paper. Step (2) is the encoding:
  `Φ_{λτ'}(a) = Φ_{τ'}(A_λ)` and `Ψ_{λτ'}(b) = Ψ_{τ'}(B_λ)` (`Phi_cons`, `Psi_cons`). Step (4) is
  the decoding: the leaves contributing to `z w'` are the `λτ'` with `λ` contributing to `z` and
  `τ'` to `w'` (`Leaf.contributes_succ`), so `Full` and `Mult` both satisfy
  `c[z w'] = ∑_{λ contributing to z} C_λ[w']` (`Full_succ`, `Mult_succ`).
* Lemma 8: the leaves contributing to `w` choose a term contributing to `w_ℓ` independently at each
  level `ℓ` (`Leaf.filter_contributes_eq_piFinset`), so the sum over these leaves of a product over
  the levels is a product of sums (`prod_gamma_eq_sum_contributes`).
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-! ### Which leaves contribute to an output string -/

/-- In the proof of Lemma 7: "the leaves contributing to zw' are the λτ' with λ
contributing to z and τ' contributing to w'".  Here `λ = τ 0`, `τ' = Fin.tail τ`, `z = w 0` and
`w' = Fin.tail w`. -/
theorem Leaf.contributes_succ {L : ℕ} {τ : Leaf (L + 1)} {w : OutStr (L + 1)} :
    Leaf.Contributes τ w
      ↔ (τ 0).Contributes (w 0) ∧ Leaf.Contributes (Fin.tail τ) (Fin.tail w) := by
  simp only [Leaf.Contributes, Fin.forall_fin_succ, Fin.tail]

/-- A sum over the strings of length `L + 1` is a sum over the first variable `s` and the rest `u'`
of the string `s u'`. -/
private theorem sum_strings_succ {α : Type*} [Fintype α] {L : ℕ} (f : (Fin (L + 1) → α) → ℤ) :
    ∑ u, f u = ∑ s, ∑ u', f (Fin.cons s u') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ fun _ => rfl).symm

/-- A sum over the leaves contributing to `w`, split by the first term of the leaf. -/
theorem Leaf.sum_contributes_succ {L : ℕ} (w : OutStr (L + 1)) (f : Leaf (L + 1) → ℤ) :
    ∑ τ : Leaf (L + 1) with Leaf.Contributes τ w, f τ
      = ∑ lam : Term with lam.Contributes (w 0),
          ∑ τ' : Leaf L with Leaf.Contributes τ' (Fin.tail w), f (Fin.cons lam τ') := by
  simp only [sum_filter, sum_strings_succ, Leaf.contributes_succ, Fin.cons_zero,
    Fin.tail_cons]
  refine sum_congr rfl fun lam _ => ?_
  by_cases h : lam.Contributes (w 0) <;> simp [h]

/-- In the proof of Lemma 8: the leaves contributing to `w` "are the leaves whose term at
level ℓ contributes to w_ℓ, independently for each ℓ". -/
theorem Leaf.filter_contributes_eq_piFinset {L : ℕ} (w : OutStr L) :
    (univ.filter fun τ : Leaf L => Leaf.Contributes τ w)
      = Fintype.piFinset fun ℓ => univ.filter fun lam : Term => lam.Contributes (w ℓ) := by
  ext τ
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  rfl

/-- Membership in `Leaves(U)`. -/
@[simp]
theorem mem_Leaves {L : ℕ} {U : Finset (OutStr L)} {τ : Leaf L} :
    τ ∈ Leaves U ↔ ∃ w ∈ U, Leaf.Contributes τ w := by
  simp [Leaves]

/-! ### The two encodings at once -/

section encodeWith

variable {α : Type} [Fintype α] (c : Term → α → ℤ) {L : ℕ}

/-- The number `∑_u a[u] ∏_ℓ c_{τ_ℓ}(u_ℓ)`, for an array `a` on the strings over a finite alphabet
and the coefficients `c` of a family of linear forms, one for each term. By definition it is
`Φ_τ(a)` for `c = φ` and `Ψ_τ(b)` for `c = ψ`. -/
def encodeWith (τ : Leaf L) (a : (Fin L → α) → ℤ) : ℤ := ∑ u, a u * ∏ ℓ, c (τ ℓ) (u ℓ)

/-- For `L = 0` the only string is empty, and so are the products over the levels. -/
theorem encodeWith_zero (τ : Leaf 0) (a : (Fin 0 → α) → ℤ) : encodeWith c τ a = a Fin.elim0 := by
  simp [encodeWith, Subsingleton.elim (default : Fin 0 → α) Fin.elim0]

/-- The number at the leaf `λτ'` for `a` is the number at the leaf `τ'` for `∑_s c_λ(s) a_s`. -/
theorem encodeWith_cons (lam : Term) (τ' : Leaf L) (a : (Fin (L + 1) → α) → ℤ) :
    encodeWith c (Fin.cons lam τ' : Leaf (L + 1)) a
      = encodeWith c τ' fun u' => ∑ s, c lam s * sliceAt a s u' := by
  simp only [encodeWith, sum_strings_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    sliceAt, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun u' _ => sum_congr rfl fun s _ => by ring

end encodeWith

/-! ### Lemma 7 -/

/-- In the proof of Lemma 7: "for every leaf λτ' we have
Φ_{λτ'}(a) = ∑_s φ_λ(s) Φ_{τ'}(a_s) = Φ_{τ'}(A_λ)". -/
theorem Phi_cons {L : ℕ} (lam : Term) (τ' : Leaf L) (a : LeftStr (L + 1) → ℤ) :
    Phi (Fin.cons lam τ' : Leaf (L + 1)) a = Phi τ' (encodeStepL lam a) :=
  encodeWith_cons phi lam τ' a

/-- In the proof of Lemma 7: "and similarly Ψ_{λτ'}(b) = Ψ_{τ'}(B_λ)". -/
theorem Psi_cons {L : ℕ} (lam : Term) (τ' : Leaf L) (b : RightStr (L + 1) → ℤ) :
    Psi (Fin.cons lam τ' : Leaf (L + 1)) b = Psi τ' (encodeStepR lam b) :=
  encodeWith_cons psi lam τ' b

/-- "For L = 0, the only leaf is the empty string τ, and Φ_τ(a) = a […], as the products over the
levels are empty" (proof of Lemma 7). -/
private theorem Phi_zero (τ : Leaf 0) (a : LeftStr 0 → ℤ) : Phi τ a = a Fin.elim0 :=
  encodeWith_zero phi τ a

/-- "and Ψ_τ(b) = b" (proof of Lemma 7). -/
private theorem Psi_zero (τ : Leaf 0) (b : RightStr 0 → ℤ) : Psi τ b = b Fin.elim0 :=
  encodeWith_zero psi τ b

/-- **Lemma 7**, first half.  "At the leaf τ, Full(a, b) multiplies Φ_τ(a) by Ψ_τ(b)". -/
theorem Lemma7.multiplied_at_leaf {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (τ : Leaf L) :
    Full.multipliedAt L a b τ = (Phi τ a, Psi τ b) := by
  induction L with
  | zero =>
    rw [Phi_zero, Psi_zero]
    rfl
  | succ L ih =>
    -- The leaf `τ` is `λ τ'` with `λ = τ 0` and `τ' = Fin.tail τ`. By steps (2) and (3) it is the
    -- leaf `τ'` of `Full(A_λ, B_λ)`.
    have hstep : Full.multipliedAt (L + 1) a b τ
        = Full.multipliedAt L (encodeStepL (τ 0) a) (encodeStepR (τ 0) b) (Fin.tail τ) := rfl
    rw [hstep, ih, ← Phi_cons, ← Psi_cons, Fin.cons_self_tail]

/-- Step (4) of `Full`, as it is read in the proof of Lemma 7:
`c[z w'] = ∑_{λ contributing to z} C_λ[w']`. -/
theorem Full_succ {L : ℕ} (a : LeftStr (L + 1) → ℤ) (b : RightStr (L + 1) → ℤ)
    (w : OutStr (L + 1)) :
    Full (L + 1) a b w = ∑ lam : Term with lam.Contributes (w 0),
      Full L (encodeStepL lam a) (encodeStepR lam b) (Fin.tail w) := by
  rw [Term.sum_contributes]
  rfl

/-- In the proof of Lemma 7:
`Mult(a, b)[z w'] = ∑_{λ contributing to z} Mult(A_λ, B_λ)[w']`. -/
theorem Mult_succ {L : ℕ} (a : LeftStr (L + 1) → ℤ) (b : RightStr (L + 1) → ℤ)
    (w : OutStr (L + 1)) :
    Mult a b w = ∑ lam : Term with lam.Contributes (w 0),
      Mult (encodeStepL lam a) (encodeStepR lam b) (Fin.tail w) := by
  simp only [Mult, Leaf.sum_contributes_succ, Phi_cons, Psi_cons]

/-- **Lemma 7**, second half.  "and it returns Mult(a, b)." -/
theorem Lemma7.returns_Mult {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) :
    Full L a b = Mult a b := by
  induction L with
  | zero =>
    funext w
    simp [Full, Full.run, Mult, Leaf.Contributes, Phi_zero, Psi_zero]
  | succ L ih =>
    funext w
    simp only [Full_succ, Mult_succ, ih]

/-- **Lemma 7**.  "At the leaf τ, Full(a, b) multiplies Φ_τ(a) by Ψ_τ(b), and it returns
Mult(a, b)." -/
theorem lemma_7 {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) :
    (∀ τ : Leaf L, Full.multipliedAt L a b τ = (Phi τ a, Psi τ b)) ∧ Full L a b = Mult a b :=
  ⟨Lemma7.multiplied_at_leaf a b, Lemma7.returns_Mult a b⟩

/-! ### Lemma 8 -/

/-- The display in the proof of Lemma 8: the sum, over the leaves `τ` contributing
to `w`, of `∏_ℓ φ_{τ_ℓ}(u_ℓ) ψ_{τ_ℓ}(v_ℓ)` "is the product of sums ∏_ℓ ∑_{τ_ℓ contributing to w_ℓ}
φ_{τ_ℓ}(u_ℓ) ψ_{τ_ℓ}(v_ℓ) = ∏_ℓ γ(u_ℓ, v_ℓ, w_ℓ) by (3)". -/
theorem prod_gamma_eq_sum_contributes {L : ℕ} (u : LeftStr L) (v : RightStr L) (w : OutStr L) :
    ∏ ℓ, gamma (u ℓ) (v ℓ) (w ℓ)
      = ∑ τ : Leaf L with Leaf.Contributes τ w, (∏ ℓ, phi (τ ℓ) (u ℓ)) * ∏ ℓ, psi (τ ℓ) (v ℓ) := by
  simp only [gamma]
  rw [prod_univ_sum, Leaf.filter_contributes_eq_piFinset]
  exact sum_congr rfl fun τ _ => prod_mul_distrib

/-- **Lemma 8**.  "For all arrays a, b and every output string w,
Mult(a, b)[w] = ∑_{u,v} γ(u₁, v₁, w₁) γ(u₂, v₂, w₂) ⋯ γ(u_L, v_L, w_L) a[u] b[v],
the sum over all left strings u and right strings v." -/
theorem lemma_8 {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (w : OutStr L) :
    Mult a b w = ∑ u, ∑ v, (∏ ℓ, gamma (u ℓ) (v ℓ) (w ℓ)) * a u * b v := by
  -- "the coefficient of a[u] b[v] in (2) is ∑_τ ∏_ℓ φ_{τ_ℓ}(u_ℓ) ψ_{τ_ℓ}(v_ℓ), summed over the
  -- leaves τ contributing to w": expand `Φ_τ(a) Ψ_τ(b)` and sum over `τ` last.
  simp only [Mult, Phi, Psi, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [prod_gamma_eq_sum_contributes, sum_mul, sum_mul]
  exact sum_congr rfl fun τ _ => by ring

end ThreeSumApsp

end
end

section

/-!
# Sections 2.4.1 and 2.4.2: the encodings, the recursion `Pruned`, and Lemma 10

The encoding of an array is computed by `Full` with the other array left out (`computeEncoding_phi`,
`computeEncoding_psi`).  `Pruned(S)` is `Full` without that phase, and each call computes only the
outputs in the set `S` that is passed to it.  Lemma 10 (`lemma_10`) has three claims.

* Values.  One induction gives a closed form (`Pruned_eq_restrictTo_sum`): at a string of `S`,
  `Pruned` returns the sum, over the leaves contributing to the string, of the product of the two
  numbers looked up at the leaf.  With the encodings of `a` and `b` this sum is `Mult(a, b)` by
  definition (`Lemma10.values`), which is what `Full` returns by Lemma 7
  (`Pruned_eq_restrictTo_Full`).  The paper compares `Pruned` with `Full` level by level instead.
* Leaves visited.  A vertex below the root is called exactly if it contributes to a string of `U`
  (`Pruned.called_iff_root_or`, `Pruned.called_iff`; the step of the induction is
  `Pruned.called_succ`).  For leaves this is `Lemma10.leaves_visited`.  The set passed to a vertex
  consists of the suffixes of these strings (`Pruned.mem_passed_iff`; no later proof uses this).
* Total size.  A set of strings is no larger than its set of leaves, because a string is determined
  by its private leaf (`card_le_card_Leaves`), and the leaves of `Leaves(S)` that begin with
  `λ` are the leaves of `Leaves(S_λ)` with `λ` put in front (`card_Leaves_succ`).  So the
  sets passed at one depth have total size at most `|Leaves(U)|` (`Pruned.sum_card_passed_le`), and
  there are `L + 1` depths (`Lemma10.total_size`).

Which calls `Pruned` makes depends only on the set passed to it, so the second and the third claim
are proved for any two arrays in place of the two encodings.
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-! ### Section 2.4.1: the encodings -/

/-- Section 2.4.1, the procedure that computes the encoding of `a`: "we run Full with b left out and
without step (4): […] the left number at the leaf τ is Φ_τ(a), and the leaf stores it." What is left
of `Full` is step (2) for `a`, the recursive calls of step (3), and at depth `L` the number that has
been reached. "The encoding of b […] is computed in the same way", so the procedure is written once,
for the coefficients `c` of any family of linear forms: `c = φ` for `a`, and `c = ψ` for `b`. -/
def computeEncoding {α : Type} [Fintype α] (c : Term → α → ℤ) :
    (L : ℕ) → ((Fin L → α) → ℤ) → Leaf L → ℤ
  | 0, a, _ => a Fin.elim0
  | L + 1, a, τ => computeEncoding c L (fun u' => ∑ s, c (τ 0) s * sliceAt a s u') (Fin.tail τ)

/-- At the leaf `τ` the procedure of Section 2.4.1 stores `∑_u a[u] ∏_ℓ c_{τ_ℓ}(u_ℓ)`. -/
theorem computeEncoding_eq_encodeWith {α : Type} [Fintype α] (c : Term → α → ℤ) {L : ℕ}
    (a : (Fin L → α) → ℤ) (τ : Leaf L) : computeEncoding c L a τ = encodeWith c τ a := by
  induction L with
  | zero => rw [computeEncoding, encodeWith_zero]
  | succ n ih => rw [computeEncoding, ih, ← encodeWith_cons, Fin.cons_self_tail]

/-- The procedure of Section 2.4.1 computes the encoding of `a`. -/
theorem computeEncoding_phi {L : ℕ} (a : LeftStr L → ℤ) : computeEncoding phi L a = encodingL a :=
  funext (computeEncoding_eq_encodeWith phi a)

/-- The procedure of Section 2.4.1 computes the encoding of `b`. -/
theorem computeEncoding_psi {L : ℕ} (b : RightStr L → ℤ) : computeEncoding psi L b = encodingR b :=
  funext (computeEncoding_eq_encodeWith psi b)

/-! ### Section 2.4.2: the sets `S_λ` of step (2) -/

/-- Membership in a slice of a set of output strings. -/
@[simp]
theorem mem_sliceSet {n : ℕ} (S : Finset (OutStr (n + 1))) (z : OutVar) (w' : OutStr n) :
    w' ∈ sliceSet S z ↔ (Fin.cons z w' : OutStr (n + 1)) ∈ S := by
  simp [sliceSet]

/-- Section 2.4.2, step (2): "i.e., S_{P_ij} := S_{z_ij} ∪ S_{z₀}". -/
theorem childSet_P {n : ℕ} (S : Finset (OutStr (n + 1))) (i j : Fin 3) :
    childSet S (.P i j) = sliceSet S (.z i j) ∪ sliceSet S .z0 := by
  have hz : (univ.filter fun z => (Term.P i j).Contributes z) = {.z i j, .z0} := by
    decide +revert
  rw [childSet, hz, biUnion_insert, singleton_biUnion]

/-- Section 2.4.2, step (2): "and S_{P₀} := S_{z₀}". -/
theorem childSet_P0 {n : ℕ} (S : Finset (OutStr (n + 1))) :
    childSet S .P0 = sliceSet S .z0 := by
  have hz : (univ.filter fun z => Term.P0.Contributes z) = {.z0} := by decide
  rw [childSet, hz, singleton_biUnion]

/-- Section 2.4.2, step (4): "These restrictions make sense, since S_{z_ij} ⊆ S_{P_ij} and S_{z₀} ⊆
S_λ for every λ, by step (2)": `S_z ⊆ S_λ` whenever `λ` contributes to `z`. -/
theorem sliceSet_subset_childSet {n : ℕ} (S : Finset (OutStr (n + 1))) {lam : Term} {z : OutVar}
    (h : lam.Contributes z) : sliceSet S z ⊆ childSet S lam :=
  subset_biUnion_of_mem (fun z => sliceSet S z) (mem_filter.mpr ⟨mem_univ z, h⟩)

/-- In the proof of Lemma 10: "S_λ consists of the last L-k-1 variables of each string in S
such that λ contributes to the first variable of that string." -/
theorem mem_childSet {n : ℕ} {S : Finset (OutStr (n + 1))} {lam : Term} {w' : OutStr n} :
    w' ∈ childSet S lam ↔ ∃ w ∈ S, lam.Contributes (w 0) ∧ Fin.tail w = w' := by
  simp only [childSet, mem_biUnion, mem_filter, mem_univ, true_and, mem_sliceSet]
  constructor
  · rintro ⟨z, hz, hw⟩
    exact ⟨_, hw, by simpa using hz, by simp⟩
  · rintro ⟨w, hw, hz, rfl⟩
    exact ⟨w 0, hz, by rwa [Fin.cons_self_tail]⟩

/-! ### Lemma 10, first claim: the values -/

/-- At a string of `S`, an array restricted to `S` has its own entry. -/
theorem restrictTo_of_mem {n : ℕ} {S : Finset (OutStr n)} {w : OutStr n} (h : w ∈ S)
    (c : OutStr n → ℤ) : restrictTo S c w = c w :=
  if_pos h

/-- An array restricted to the empty set is the zero array. -/
@[simp]
theorem restrictTo_empty {n : ℕ} (c : OutStr n → ℤ) : restrictTo ∅ c = 0 :=
  rfl

/-- The array `C_λ` of step (3) of `Pruned`; it is the zero array if `S_λ = ∅`. -/
def Pruned.childResult {n : ℕ} (encA encB : Leaf (n + 1) → ℤ) (S : Finset (OutStr (n + 1)))
    (lam : Term) : OutStr n → ℤ :=
  if (childSet S lam).Nonempty then
    Pruned n (sliceAt encA lam) (sliceAt encB lam) (childSet S lam)
  else 0

/-- Steps (2) to (4) of `Pruned`, written out. -/
theorem Pruned_succ {n : ℕ} (encA encB : Leaf (n + 1) → ℤ) (S : Finset (OutStr (n + 1))) :
    Pruned (n + 1) encA encB S = restrictTo S fun w =>
      match w 0 with
      | .z i j => Pruned.childResult encA encB S (.P i j) (Fin.tail w)
      | .z0 => ∑ lam, Pruned.childResult encA encB S lam (Fin.tail w) := by
  simp only [Pruned, Pruned.run, Pruned.childResult, apply_ite Prod.fst]
  try rfl

/-- Step (4) of `Pruned` at one string: the entry at `w ∈ S` is the sum of the `C_λ`, at the rest of
`w`, over the terms `λ` that contribute to the first variable of `w`. -/
theorem Pruned_succ_apply {n : ℕ} (encA encB : Leaf (n + 1) → ℤ)
    (S : Finset (OutStr (n + 1))) (w : OutStr (n + 1)) :
    Pruned (n + 1) encA encB S w = if w ∈ S then
      ∑ lam : Term with lam.Contributes (w 0), Pruned.childResult encA encB S lam (Fin.tail w)
    else 0 := by
  rw [Pruned_succ, restrictTo, Term.sum_contributes]
  try rfl

/-- What `Pruned` returns, for arbitrary arrays in place of the two encodings: at each string of
`S`, the sum, over the leaves contributing to it, of the product of the two numbers looked up at the
leaf in step (1). -/
theorem Pruned_eq_restrictTo_sum {n : ℕ} (encA encB : Leaf n → ℤ) (S : Finset (OutStr n)) :
    Pruned n encA encB S
      = restrictTo S fun w => ∑ τ : Leaf n with Leaf.Contributes τ w, encA τ * encB τ := by
  induction n with
  | zero =>
    -- The only leaf is the empty string, and it contributes to the empty output string.
    have hleaf (w : OutStr 0) :
        (univ.filter fun τ : Leaf 0 => Leaf.Contributes τ w) = {Fin.elim0} :=
      eq_singleton_iff_unique_mem.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, fun ℓ => ℓ.elim0⟩, fun _ _ => Subsingleton.elim _ _⟩
    simp only [Pruned, Pruned.run, hleaf, sum_singleton]
  | succ n ih =>
    -- The induction hypothesis describes each `C_λ`, also when `S_λ = ∅`.
    have hC (lam : Term) : Pruned.childResult encA encB S lam
        = restrictTo (childSet S lam) fun w' =>
          ∑ τ' : Leaf n with Leaf.Contributes τ' w',
            encA (Fin.cons lam τ') * encB (Fin.cons lam τ') := by
      unfold Pruned.childResult
      split_ifs with hne
      · exact ih _ _ _
      · rw [not_nonempty_iff_eq_empty.mp hne, restrictTo_empty]
    -- Step (4) reads `C_λ` only at strings of `S_λ`, and a leaf is its first term and the rest.
    funext w
    rw [Pruned_succ_apply, restrictTo, Leaf.sum_contributes_succ]
    split_ifs with hw
    · refine sum_congr rfl fun lam hlam => ?_
      have hmem : Fin.tail w ∈ childSet S lam :=
        mem_childSet.mpr ⟨w, hw, (mem_filter.mp hlam).2, rfl⟩
      rw [hC, restrictTo_of_mem hmem]
    · rfl

/-- **Lemma 10**, first claim.  "Let a and b be input arrays, and let U be a set of output
strings of length L. Called at the root, Pruned(U) returns Mult(a, b) restricted to U." -/
theorem Lemma10.values {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (U : Finset (OutStr L)) :
    Pruned L (encodingL a) (encodingR b) U = restrictTo U (Mult a b) :=
  -- By definition, `Mult` is the sum over the contributing leaves of the products of the encoded
  -- numbers.
  Pruned_eq_restrictTo_sum _ _ U

/-- Section 2.4.2, the specification of `Pruned`: it "returns the array returned by the vertex
τ₁⋯τ_k of Full, restricted to the strings in S".  Here `a` and `b` are the input arrays of that
vertex: by `Phi_cons` and `Psi_cons`, applied once for each level, the parts of the two encodings
below a vertex are the encodings of its input arrays. -/
theorem Pruned_eq_restrictTo_Full {n : ℕ} (a : LeftStr n → ℤ) (b : RightStr n → ℤ)
    (S : Finset (OutStr n)) :
    Pruned n (encodingL a) (encodingR b) S = restrictTo S (Full n a b) := by
  rw [Lemma10.values, Lemma7.returns_Mult]

/-! ### Lemma 10, second claim: the calls that are made and the sets passed to them -/

/-- Section 2.3.2: "a vertex τ₁ ⋯ τ_k contributes to an output string w if τ_ℓ contributes to w_ℓ at
every level ℓ ≤ k."  Only `k ≤ L` occurs; the hypothesis `h` is there so that `w_ℓ` makes sense. -/
def Vertex.Contributes {k L : ℕ} (τ : Vertex k) (w : OutStr L) : Prop :=
  ∀ (ℓ : Fin k) (h : (ℓ : ℕ) < L), (τ ℓ).Contributes (w ⟨ℓ, h⟩)

/-- Section 2.3.2: for a vertex at depth `L`, that is, a leaf, "contributes to" means that `τ_ℓ`
contributes to `w_ℓ` at every level. -/
theorem Vertex.contributes_iff_leaf {L : ℕ} (τ : Leaf L) (w : OutStr L) :
    Vertex.Contributes τ w ↔ Leaf.Contributes τ w :=
  ⟨fun h ℓ => h ℓ ℓ.2, fun h ℓ _ => h ℓ⟩

/-- The vertex `λ τ₁⋯τ_k` contributes to `w` if and only if `λ` contributes to the first variable of
`w` and `τ₁⋯τ_k` contributes to the rest of `w`. -/
theorem Vertex.contributes_cons {k L : ℕ} {lam : Term} {τ : Vertex k} {w : OutStr (L + 1)} :
    Vertex.Contributes (Fin.cons lam τ : Vertex (k + 1)) w
      ↔ lam.Contributes (w 0) ∧ Vertex.Contributes τ (Fin.tail w) := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.succ_pos L), fun ℓ hℓ => h ℓ.succ (Nat.succ_lt_succ hℓ)⟩
  · rintro ⟨h0, h1⟩ ℓ h
    induction ℓ using Fin.cases with
    | zero => exact h0
    | succ i => exact h1 i (Nat.lt_of_succ_lt_succ h)

/-- The calls made by the child `λ` of `Pruned(S)`: none if `S_λ = ∅`. -/
def Pruned.childCalls {n : ℕ} (encA encB : Leaf (n + 1) → ℤ) (S : Finset (OutStr (n + 1)))
    (lam : Term) : Multiset PrunedCall :=
  if (childSet S lam).Nonempty then
    Pruned.calls n (sliceAt encA lam) (sliceAt encB lam) (childSet S lam)
  else 0

/-- The calls made by `Pruned(S)`: the call itself, and the calls made by the children `λ` with
`S_λ ≠ ∅`. -/
theorem Pruned.calls_succ {n : ℕ} (encA encB : Leaf (n + 1) → ℤ) (S : Finset (OutStr (n + 1))) :
    Pruned.calls (n + 1) encA encB S = ⟨⟨0, Fin.elim0⟩, ⟨n + 1, S⟩⟩ ::ₘ
      univ.val.bind fun lam => (Pruned.childCalls encA encB S lam).map (.under lam) := by
  simp only [Pruned.calls, Pruned.run, Pruned.childCalls, apply_ite Prod.snd]

/-- The calls of `Pruned(S)`, one level unfolded (steps (2) and (3)): the call itself, and for each
term `λ` with `S_λ ≠ ∅` the calls of `Pruned_λ(S_λ)`. -/
theorem Pruned.mem_calls_succ {n : ℕ} {encA encB : Leaf (n + 1) → ℤ}
    {S : Finset (OutStr (n + 1))} {c : PrunedCall} :
    c ∈ Pruned.calls (n + 1) encA encB S ↔
      c = ⟨⟨0, Fin.elim0⟩, ⟨n + 1, S⟩⟩
        ∨ ∃ lam : Term, (childSet S lam).Nonempty
            ∧ ∃ c' ∈ Pruned.calls n (sliceAt encA lam) (sliceAt encB lam) (childSet S lam),
                c = c'.under lam := by
  rw [Pruned.calls_succ, Multiset.mem_cons, Multiset.mem_bind]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨lam, -, h⟩
    obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.mp h
    unfold Pruned.childCalls at hc'
    split_ifs at hc' with hne
    · exact ⟨lam, hne, c', hc', rfl⟩
    · simp at hc'
  · rintro ⟨lam, hne, c', hc', rfl⟩
    refine ⟨lam, mem_univ lam, Multiset.mem_map.mpr ⟨c', ?_, rfl⟩⟩
    rwa [Pruned.childCalls, if_pos hne]

/-- A call below the child `λ` is at the vertex `τ` of depth `k + 1` exactly if `λ` is the first
term of `τ` and, seen from the child, the call is at the rest of `τ`. -/
private theorem PrunedCall.vertex_under_eq_iff {lam : Term} {c : PrunedCall} {k : ℕ}
    {τ : Vertex (k + 1)} :
    (c.under lam).vertex = ⟨k + 1, τ⟩ ↔ lam = τ 0 ∧ c.vertex = ⟨k, Fin.tail τ⟩ := by
  obtain ⟨⟨k', τ'⟩, T⟩ := c
  constructor
  · intro h
    simp only [PrunedCall.under, Sigma.mk.injEq, Nat.add_right_cancel_iff] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl := eq_of_heq h
    simp
  · rintro ⟨rfl, h⟩
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl := eq_of_heq h
    simp [PrunedCall.under]

/-- `Pruned(U)`, called at the root, calls the vertex `τ`.  For a leaf this is `Pruned.Visits`. -/
def Pruned.Called {L k : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L)) (τ : Vertex k) :
    Prop :=
  ∃ c ∈ Pruned.calls L encA encB U, c.vertex = ⟨k, τ⟩

/-- The root is called. -/
theorem Pruned.called_root {L : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L))
    (τ : Vertex 0) : Pruned.Called encA encB U τ := by
  obtain rfl : τ = Fin.elim0 := Subsingleton.elim _ _
  cases L with
  | zero => exact ⟨_, Multiset.mem_singleton_self _, rfl⟩
  | succ n => exact ⟨_, Pruned.mem_calls_succ.mpr (.inl rfl), rfl⟩

/-- Step (3): a vertex `λ τ'` below the root is called exactly if `S_λ ≠ ∅` and the child `λ` calls
`τ'`. -/
theorem Pruned.called_succ {n k : ℕ} (encA encB : Leaf (n + 1) → ℤ) (S : Finset (OutStr (n + 1)))
    (τ : Vertex (k + 1)) :
    Pruned.Called encA encB S τ ↔ (childSet S (τ 0)).Nonempty ∧
      Pruned.Called (sliceAt encA (τ 0)) (sliceAt encB (τ 0)) (childSet S (τ 0)) (Fin.tail τ) := by
  constructor
  · rintro ⟨c, hc, hcτ⟩
    rcases Pruned.mem_calls_succ.mp hc with rfl | ⟨lam, hne, c', hc', rfl⟩
    · exact absurd (congrArg Sigma.fst hcτ) (by simp)
    · obtain ⟨rfl, hc'τ⟩ := PrunedCall.vertex_under_eq_iff.mp hcτ
      exact ⟨hne, c', hc', hc'τ⟩
  · rintro ⟨hne, c', hc', hc'τ⟩
    exact ⟨c'.under (τ 0), Pruned.mem_calls_succ.mpr (.inr ⟨τ 0, hne, c', hc', rfl⟩),
      PrunedCall.vertex_under_eq_iff.mpr ⟨rfl, hc'τ⟩⟩

/-- The vertex `λ τ'` contributes to a string of `S` exactly if `τ'` contributes to a string of
`S_λ`. -/
private theorem exists_contributes_childSet {n k : ℕ} (S : Finset (OutStr (n + 1)))
    (τ : Vertex (k + 1)) :
    (∃ w' ∈ childSet S (τ 0), Vertex.Contributes (Fin.tail τ) w')
      ↔ ∃ w ∈ S, Vertex.Contributes τ w := by
  have hcons (w : OutStr (n + 1)) : Vertex.Contributes τ w
      ↔ (τ 0).Contributes (w 0) ∧ Vertex.Contributes (Fin.tail τ) (Fin.tail w) := by
    rw [← Vertex.contributes_cons, Fin.cons_self_tail]
  constructor
  · rintro ⟨w', hw', hτ'⟩
    obtain ⟨w, hw, hz, rfl⟩ := mem_childSet.mp hw'
    exact ⟨w, hw, (hcons w).mpr ⟨hz, hτ'⟩⟩
  · rintro ⟨w, hw, hτ⟩
    exact ⟨_, mem_childSet.mpr ⟨w, hw, ((hcons w).mp hτ).1, rfl⟩, ((hcons w).mp hτ).2⟩

/-- A vertex at depth `k ≤ L` is called by `Pruned(U)` if and only if it is the root or it
contributes to some string of `U` (proof of Lemma 10).  The induction follows the
recursion: the vertex `λ τ'` is called by `Pruned(U)` exactly if `τ'` is called by `Pruned(U_λ)`. -/
theorem Pruned.called_iff_root_or {L k : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L))
    (hkL : k ≤ L) (τ : Vertex k) :
    Pruned.Called encA encB U τ ↔ k = 0 ∨ ∃ w ∈ U, Vertex.Contributes τ w := by
  induction L generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact iff_of_true (Pruned.called_root encA encB U τ) (.inl rfl)
  | succ n ih =>
    cases k with
    | zero => exact iff_of_true (Pruned.called_root encA encB U τ) (.inl rfl)
    | succ k =>
      have ihτ := ih (sliceAt encA (τ 0)) (sliceAt encB (τ 0)) (childSet U (τ 0))
        (Nat.le_of_succ_le_succ hkL) (Fin.tail τ)
      rw [Pruned.called_succ, ← exists_contributes_childSet]
      constructor
      · rintro ⟨⟨w', hw'⟩, hcalled⟩
        rcases ihτ.mp hcalled with rfl | hτ'
        · -- The child `λ` itself, as a vertex at depth 0, contributes to every string of `U_λ`.
          exact .inr ⟨w', hw', fun ℓ => ℓ.elim0⟩
        · exact .inr hτ'
      · rintro (hk | ⟨w', hw', hτ'⟩)
        · exact absurd hk (Nat.succ_ne_zero k)
        · exact ⟨⟨w', hw'⟩, ihτ.mpr (.inr ⟨w', hw', hτ'⟩)⟩

/-- In the proof of Lemma 10: "the vertex is called if and only if this set is nonempty",
that is, if and only if the vertex contributes to some string of `U`.

NOTE.  As printed this fails for the root when `U = ∅` (the root is always called).  The hypothesis
`hk` excludes only that case.  `hkL` says that `τ` is a vertex of the recursion tree, whose depth is
at most `L` (Section 2.3.1); the type `Vertex k` exists for every `k`. -/
theorem Pruned.called_iff {L k : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L))
    (hk : 1 ≤ k ∨ U.Nonempty) (hkL : k ≤ L) (τ : Vertex k) :
    Pruned.Called encA encB U τ ↔ ∃ w ∈ U, Vertex.Contributes τ w := by
  rw [Pruned.called_iff_root_or _ _ U hkL τ]
  constructor
  · rintro (rfl | h)
    · obtain ⟨w, hw⟩ := hk.resolve_left (by omega)
      exact ⟨w, hw, fun ℓ => ℓ.elim0⟩
    · exact h
  · exact Or.inr

/-- A call at depth `k` is passed strings of length `L - k`. -/
theorem Pruned.depth_add_length {L : ℕ} {encA encB : Leaf L → ℤ} {U : Finset (OutStr L)}
    {c : PrunedCall} (hc : c ∈ Pruned.calls L encA encB U) : c.vertex.1 + c.passed.1 = L := by
  induction L generalizing c with
  | zero =>
    obtain rfl := Multiset.mem_singleton.mp hc
    rfl
  | succ n ih =>
    rcases Pruned.mem_calls_succ.mp hc with rfl | ⟨lam, -, c', hc', rfl⟩
    · exact Nat.zero_add _
    · have hlen := ih hc'
      change c'.vertex.1 + 1 + c'.passed.1 = n + 1
      omega

/-- `w'` is the suffix of `w` that is left when the first `k` variables are removed. -/
def IsSuffixFrom {n L : ℕ} (k : ℕ) (w' : OutStr n) (w : OutStr L) : Prop :=
  ∀ (i : Fin n) (hi : k + (i : ℕ) < L), w' i = w ⟨k + i, hi⟩

/-- Removing no variable leaves the string as it is. -/
private theorem isSuffixFrom_zero {n : ℕ} (w' w : OutStr n) : IsSuffixFrom 0 w' w ↔ w' = w := by
  have hidx (i : Fin n) (hi : 0 + (i : ℕ) < n) : (⟨0 + i, hi⟩ : Fin n) = i :=
    Fin.ext (Nat.zero_add _)
  constructor
  · intro h
    funext i
    rw [h i (by simp), hidx]
  · rintro rfl i hi
    rw [hidx]

/-- Removing `k + 1` variables is removing the first variable and then `k` more. -/
private theorem isSuffixFrom_succ {n L k : ℕ} {w' : OutStr n} {w : OutStr (L + 1)} :
    IsSuffixFrom (k + 1) w' w ↔ IsSuffixFrom k w' (Fin.tail w) := by
  have hidx (i : Fin n) (h₁ : k + 1 + (i : ℕ) < L + 1) (h₂ : k + (i : ℕ) < L) :
      w ⟨k + 1 + i, h₁⟩ = Fin.tail w ⟨k + i, h₂⟩ :=
    congrArg w (Fin.ext (by simp only [Fin.val_succ]; omega))
  exact ⟨fun h i hi => (h i (by omega)).trans (hidx i _ hi),
    fun h i hi => (h i (by omega)).trans (hidx i hi _).symm⟩

/-- The set passed to the root is `U`, and the root contributes to every string. -/
private theorem mem_iff_root {L : ℕ} (U : Finset (OutStr L)) (w' : OutStr L) :
    w' ∈ U ↔ ∃ w ∈ U, Vertex.Contributes (Fin.elim0 : Vertex 0) w ∧ IsSuffixFrom 0 w' w := by
  simp only [isSuffixFrom_zero]
  exact ⟨fun h => ⟨w', h, fun ℓ => ℓ.elim0, rfl⟩, fun ⟨_, hw, _, h⟩ => h ▸ hw⟩

/-- Proof of Lemma 10 (announced in Section 2.4.2): "the set passed to the vertex τ₁⋯τ_k
consists of the suffixes w_{k+1}⋯w_L of the strings w of U to which the vertex contributes".  For a
call `c`, `c.vertex.1` is the depth `k`, `c.vertex.2` the vertex, `c.passed.1` the length `L - k` of
the strings passed, and `c.passed.2` the set passed. -/
theorem Pruned.mem_passed_iff {L : ℕ} {encA encB : Leaf L → ℤ} {U : Finset (OutStr L)}
    {c : PrunedCall} (hc : c ∈ Pruned.calls L encA encB U) (w' : OutStr c.passed.1) :
    w' ∈ c.passed.2 ↔
      ∃ w ∈ U, Vertex.Contributes c.vertex.2 w ∧ IsSuffixFrom c.vertex.1 w' w := by
  induction L generalizing c with
  | zero =>
    obtain rfl := Multiset.mem_singleton.mp hc
    exact mem_iff_root U w'
  | succ n ih =>
    rcases Pruned.mem_calls_succ.mp hc with rfl | ⟨lam, -, c', hc', rfl⟩
    · exact mem_iff_root U w'
    · -- A vertex below the child `λ`: the induction hypothesis for `S_λ`, whose strings are the
      -- rests of the strings of `U` to whose first variable `λ` contributes.
      refine (ih hc' w').trans ⟨?_, ?_⟩
      · rintro ⟨_, hw₁, hτ, hsuffix⟩
        obtain ⟨w, hw, hz, rfl⟩ := mem_childSet.mp hw₁
        exact ⟨w, hw, Vertex.contributes_cons.mpr ⟨hz, hτ⟩, isSuffixFrom_succ.mpr hsuffix⟩
      · rintro ⟨w, hw, hτ, hsuffix⟩
        obtain ⟨hz, hτ'⟩ := Vertex.contributes_cons.mp hτ
        exact ⟨Fin.tail w, mem_childSet.mpr ⟨w, hw, hz, rfl⟩, hτ', isSuffixFrom_succ.mp hsuffix⟩

/-- **Lemma 10**, second claim.  "The leaves it visits are exactly those of Leaves(U)".  The
hypothesis `0 < L ∨ U.Nonempty` is explained at `lemma_10`. -/
theorem Lemma10.leaves_visited {L : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L))
    (h : 0 < L ∨ U.Nonempty) (τ : Leaf L) : Pruned.Visits encA encB U τ ↔ τ ∈ Leaves U :=
  -- A leaf is a vertex at depth `L`.
  (Pruned.called_iff encA encB U h le_rfl τ).trans
    (by simp only [mem_Leaves, Vertex.contributes_iff_leaf])

/-! ### Lemma 10, third claim: the total size of the sets passed -/

/-- The leaf `λ τ'` is in `Leaves(S)` if and only if `τ'` is in `Leaves(S_λ)`. -/
theorem mem_Leaves_succ {n : ℕ} {S : Finset (OutStr (n + 1))} {τ : Leaf (n + 1)} :
    τ ∈ Leaves S ↔ Fin.tail τ ∈ Leaves (childSet S (τ 0)) := by
  rw [mem_Leaves, mem_Leaves]
  constructor
  · rintro ⟨w, hw, hcon⟩
    obtain ⟨h0, h1⟩ := Leaf.contributes_succ.mp hcon
    exact ⟨Fin.tail w, mem_childSet.mpr ⟨w, hw, h0, rfl⟩, h1⟩
  · rintro ⟨w', hw', h1⟩
    obtain ⟨w, hw, h0, rfl⟩ := mem_childSet.mp hw'
    exact ⟨w, hw, Leaf.contributes_succ.mpr ⟨h0, h1⟩⟩

/-- `Leaves(S)` is the disjoint union, over the terms `λ`, of the leaves `λ τ'` with `τ'` in
`Leaves(S_λ)`. -/
theorem card_Leaves_succ {n : ℕ} (S : Finset (OutStr (n + 1))) :
    (Leaves S).card = ∑ lam, (Leaves (childSet S lam)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun τ : Leaf (n + 1) => τ 0) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun lam _ => ?_
  rw [← card_image_of_injective (Leaves (childSet S lam))
    (Fin.cons_right_injective (α := fun _ : Fin (n + 1) => Term) lam)]
  congr 1
  ext τ
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hτ, rfl⟩
    exact ⟨Fin.tail τ, mem_Leaves_succ.mp hτ, Fin.cons_self_tail τ⟩
  · rintro ⟨τ', hτ', rfl⟩
    refine ⟨mem_Leaves_succ.mpr ?_, Fin.cons_zero _ _⟩
    simpa using hτ'

/-- Different output strings have different private leaves. -/
theorem privateLeaf_injective {L : ℕ} : Function.Injective (privateLeaf (L := L)) :=
  have hterm : Function.Injective OutVar.privateTerm := by decide
  fun _ _ h => funext fun ℓ => hterm (congrFun h ℓ)

/-- The map of the proof of Lemma 10, at the root: an output string goes to the leaf that
picks `P_ij` where the string has `z_ij` and `P₀` where it has `z₀`.  The leaf contributes to the
string and determines it, so a set of output strings is no larger than its set of leaves. -/
theorem card_le_card_Leaves {n : ℕ} (S : Finset (OutStr n)) : S.card ≤ (Leaves S).card := by
  refine card_le_card_of_injOn privateLeaf (fun w hw => ?_) privateLeaf_injective.injOn
  exact mem_coe.mpr (mem_Leaves.mpr
    ⟨w, hw, fun _ => (Term.contributes_iff _ _).mpr (.inr rfl)⟩)

/-- The total size of the sets passed to the calls at depth `k` in a list of calls. -/
private def sizeAt (s : Multiset PrunedCall) (k : ℕ) : ℕ :=
  ((s.filter fun c => c.vertex.1 = k).map fun c => c.passed.2.card).sum

/-- The size at depth `k` of a list of calls with one more call. -/
private theorem sizeAt_cons (c : PrunedCall) (s : Multiset PrunedCall) (k : ℕ) :
    sizeAt (c ::ₘ s) k
      = (if c.vertex.1 = k then c.passed.2.card else 0) + sizeAt s k := by
  unfold sizeAt
  rw [Multiset.filter_cons]
  split_ifs <;> simp

/-- The size at depth `k` of the lists of calls of the ten children together. -/
private theorem sizeAt_bind (f : Term → Multiset PrunedCall) (k : ℕ) :
    sizeAt (univ.val.bind f) k = ∑ lam, sizeAt (f lam) k := by
  unfold sizeAt
  rw [Multiset.filter_bind, Multiset.map_bind, Multiset.sum_bind]
  rfl

/-- Seen from one level higher, the calls at depth `k` are at depth `k + 1`. -/
private theorem sizeAt_under_succ (lam : Term) (s : Multiset PrunedCall) (k : ℕ) :
    sizeAt (s.map (PrunedCall.under lam)) (k + 1) = sizeAt s k := by
  unfold sizeAt
  rw [Multiset.filter_map, Multiset.map_map]
  rw [Multiset.filter_congr (q := fun c => c.vertex.1 = k) (by simp [PrunedCall.under])]
  rfl

/-- Seen from one level higher, no call is at depth `0`. -/
private theorem sizeAt_under_zero (lam : Term) (s : Multiset PrunedCall) :
    sizeAt (s.map (PrunedCall.under lam)) 0 = 0 := by
  unfold sizeAt
  rw [Multiset.filter_map, Multiset.filter_eq_nil.mpr (by simp [PrunedCall.under])]
  rfl

/-- The total size of the sets passed is the sum, over the depths, of the sizes at each depth. -/
private theorem sum_sizeAt (s : Multiset PrunedCall) (N : ℕ) (h : ∀ c ∈ s, c.vertex.1 < N) :
    (s.map fun c => c.passed.2.card).sum = ∑ k ∈ range N, sizeAt s k := by
  induction s using Multiset.induction_on with
  | empty => simp [sizeAt]
  | cons c s ih =>
    simp only [sizeAt_cons, Multiset.map_cons, Multiset.sum_cons, sum_add_distrib]
    rw [ih fun c' hc' => h c' (Multiset.mem_cons_of_mem hc'), sum_ite_eq,
      if_pos (mem_range.mpr (h c (Multiset.mem_cons_self c s)))]

/-- End of the proof of Lemma 10: "the sets passed to the vertices at each of the L+1
depths have total size at most |Leaves(U)|." -/
theorem Pruned.sum_card_passed_le {L : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L)) (k : ℕ) :
    (((Pruned.calls L encA encB U).filter fun c => c.vertex.1 = k).map fun c => c.passed.2.card).sum
      ≤ (Leaves U).card := by
  -- The paper's injection (vertex, suffix) ↦ leaf, organised as an induction on `L`: the strings
  -- passed to the root inject into `Leaves(U)`, and the calls at depth `k + 1` are the calls at
  -- depth `k` of the children `λ`, whose leaves, with `λ` put in front, are pairwise disjoint parts
  -- of `Leaves(U)`.
  change sizeAt (Pruned.calls L encA encB U) k ≤ _
  induction L generalizing k with
  | zero =>
    have hcalls : Pruned.calls 0 encA encB U = ⟨⟨0, Fin.elim0⟩, ⟨0, U⟩⟩ ::ₘ 0 := rfl
    rw [hcalls, sizeAt_cons]
    split_ifs
    · simpa [sizeAt] using card_le_card_Leaves U
    · simp [sizeAt]
  | succ n ih =>
    rw [Pruned.calls_succ, sizeAt_cons, sizeAt_bind]
    cases k with
    | zero =>
      simp only [sizeAt_under_zero, sum_const_zero, if_true, add_zero]
      exact card_le_card_Leaves U
    | succ k =>
      simp only [sizeAt_under_succ]
      rw [if_neg (by simp), zero_add, card_Leaves_succ]
      refine sum_le_sum fun lam _ => ?_
      unfold Pruned.childCalls
      split_ifs
      · exact ih _ _ _ _
      · simp [sizeAt]

/-- **Lemma 10**, third claim.  "the sets passed to the calls it makes have total size at
most (L+1) |Leaves(U)|." -/
theorem Lemma10.total_size {L : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L)) :
    Pruned.totalSize encA encB U ≤ (L + 1) * (Leaves U).card := by
  have hdepth : ∀ c ∈ Pruned.calls L encA encB U, c.vertex.1 < L + 1 :=
    fun c hc => by have := Pruned.depth_add_length hc; omega
  rw [Pruned.totalSize, sum_sizeAt _ (L + 1) hdepth]
  calc ∑ k ∈ range (L + 1), sizeAt (Pruned.calls L encA encB U) k
      ≤ ∑ _k ∈ range (L + 1), (Leaves U).card :=
        sum_le_sum fun k _ => Pruned.sum_card_passed_le _ _ U k
    _ = (L + 1) * (Leaves U).card := by simp

/-- **Lemma 10**, its three claims together.  "Let a and b be input arrays, and let U be a
set of output strings of length L. Called at the root, Pruned(U) returns Mult(a, b) restricted to U.
The leaves it visits are exactly those of Leaves(U), and the sets passed to the calls it makes have
total size at most (L+1) |Leaves(U)|."

NOTE.  The hypothesis `0 < L ∨ U.Nonempty` of the second claim is not in the paper.  It excludes
only the case `L = 0`, `U = ∅`, in which the root is itself a leaf, so that the call at the root
visits it, while `Leaves(∅)` is empty.  In the paper `L ≥ m ≥ 1`, and `Pruned` is run only on
nonempty sets (Section 2.4.4). -/
theorem lemma_10 {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (U : Finset (OutStr L)) :
    Pruned L (encodingL a) (encodingR b) U = restrictTo U (Mult a b)
      ∧ (0 < L ∨ U.Nonempty →
          ∀ τ : Leaf L, Pruned.Visits (encodingL a) (encodingR b) U τ ↔ τ ∈ Leaves U)
      ∧ Pruned.totalSize (encodingL a) (encodingR b) U ≤ (L + 1) * (Leaves U).card :=
  ⟨Lemma10.values a b U, Lemma10.leaves_visited _ _ U, Lemma10.total_size _ _ U⟩

end ThreeSumApsp

end
end

section

/-!
# Section 2.4.3, first half: the orders of the leaves and equation (5)

A leaf that contributes to an output string with inner set `Q` is free at the `m` levels of `Q` and
fixed at the other levels.  Its order is `m` minus the number of levels at which it chooses `P₀`.

* One level.  A term contributes to `z` exactly if `z = z₀` or the term is the private term of `z`
  (`Term.contributes_iff`), so a leaf contributing to a string chooses `P₀` only at levels of the
  inner set (`P0Levels_subset`).  The numbers of terms of each kind that contribute to a variable,
  and of variables of each kind to which a term contributes, are read off the ten terms.
* Counts.  `10^m` leaves contribute to a string: ten terms for each level of `Q`
  (`card_filter_contributes`).  The other counts sort strings by the set of levels at which they
  have a letter of a given kind (`Finset.card_pi_places_card`, `Finset.card_places_card`): `α_d` of
  the leaves contributing to a string have order `d` (`sec2_card_contributing_of_order`), the whole
  tree has `β_d` leaves of order `d` (`card_filter_order_eq`), with `β₀ = M` (`beta_zero_eq_M`), and
  a leaf of order `d` contributes to `binom(L-m+d, d)` strings (`sec2_card_outStr_of_leaf`). Figure
  6 shows these numbers for `L = 6` and `m = 2` (`figure_6`).
* Equation (5): the quotient `β_d / β_{d-1}` comes from the recurrence of the binomial coefficients
  (`Equation5.ratio_nat`, `eq_5_ratio`); for `L = 19m` it is less than `1/2` (`eq_5_bound`); so
  `β_d ≤ 2^{-d} M` by induction on `d` (`eq_5`).
-/

public section

open Finset

namespace ThreeSumApsp

/-! ### One level: which terms contribute to which variables -/

/-- The private term of `z` is `P₀` exactly if `z = z₀`. -/
theorem OutVar.privateTerm_eq_P0_iff (z : OutVar) : z.privateTerm = Term.P0 ↔ z.IsInner := by
  cases z <;> simp [OutVar.IsInner, OutVar.privateTerm]

/-- One term is `P₀`. -/
private theorem card_term_P0 : (univ.filter fun lam : Term => lam = Term.P0).card = 1 := by decide

/-- Nine terms are different from `P₀`. -/
private theorem card_term_ne_P0 : (univ.filter fun lam : Term => ¬ lam = Term.P0).card = 9 := by
  decide

/-- Among the terms contributing to `z`, the number of those equal to `P₀`: one if `z = z₀`, none if
`z = z_ij`. -/
private theorem card_contributing_P0 (z : OutVar) :
    ((univ.filter fun lam : Term => lam.Contributes z).filter fun lam => lam = Term.P0).card
      = if z.IsInner then 1 else 0 := by
  decide +revert

/-- Among the terms contributing to `z`, the number of those different from `P₀`: nine if `z = z₀`,
one if `z = z_ij`. -/
private theorem card_contributing_ne_P0 (z : OutVar) :
    ((univ.filter fun lam : Term => lam.Contributes z).filter fun lam => ¬ lam = Term.P0).card
      = if z.IsInner then 9 else 1 := by
  decide +revert

/-- The number of terms contributing to `z`: ten if `z = z₀`, one if `z = z_ij`. -/
private theorem card_contributing_term (z : OutVar) :
    (univ.filter fun lam : Term => lam.Contributes z).card = if z.IsInner then 10 else 1 := by
  decide +revert

/-- Among the output variables to which `lam` contributes, exactly one is inner. -/
private theorem card_contributed_inner (lam : Term) :
    ((univ.filter fun z : OutVar => lam.Contributes z).filter fun z => z.IsInner).card = 1 := by
  decide +revert

/-- Among the output variables to which `lam` contributes, the number of outer ones: none if
`lam = P₀`, one if `lam = P_ij`. -/
private theorem card_contributed_outer (lam : Term) :
    ((univ.filter fun z : OutVar => lam.Contributes z).filter fun z => ¬ z.IsInner).card
      = if lam = Term.P0 then 0 else 1 := by
  decide +revert

/-! ### The order of a leaf -/

/-- Membership in the set of levels at which a leaf chooses `P₀`. -/
@[simp]
theorem mem_P0Levels {L : ℕ} {τ : Leaf L} {ℓ : Fin L} : ℓ ∈ P0Levels τ ↔ τ ℓ = Term.P0 := by
  simp [P0Levels]

/-- Membership in the inner set of an output string. -/
@[simp]
theorem mem_innerSetO {L : ℕ} {η : OutStr L} {ℓ : Fin L} : ℓ ∈ innerSetO η ↔ (η ℓ).IsInner := by
  simp [innerSetO]

/-- Section 2.4.3: "A leaf contributing to an output string chooses P₀ only at levels of the output
string's inner set". -/
theorem P0Levels_subset {L : ℕ} {τ : Leaf L} {w : OutStr L} (h : Leaf.Contributes τ w) :
    P0Levels τ ⊆ innerSetO w := by
  intro ℓ hℓ
  rw [mem_P0Levels] at hℓ
  rw [mem_innerSetO]
  rcases (Term.contributes_iff _ _).mp (h ℓ) with hinner | hprivate
  · exact hinner
  · exact (OutVar.privateTerm_eq_P0_iff _).mp (hprivate.symm.trans hℓ)

/-- Section 2.4.3: "so its order is at least 0." -/
theorem order_nonneg {L m : ℕ} {w : OutStr L} (hw : (innerSetO w).card = m) {τ : Leaf L}
    (h : Leaf.Contributes τ w) : 0 ≤ order m τ := by
  have hc := card_le_card (P0Levels_subset h)
  unfold order
  omega

/-- In the proof of Lemma 11: "every leaf of Leaves(U) has an order 0 ≤ d ≤ m".  The upper
bound holds for every leaf. -/
theorem order_le {L : ℕ} (m : ℕ) (τ : Leaf L) : order m τ ≤ m := by
  unfold order
  omega

/-- A leaf has order `d` exactly if it chooses `P₀` at `m - d` levels. -/
theorem order_eq_iff {L : ℕ} (m d : ℕ) (τ : Leaf L) :
    order m τ = d ↔ (P0Levels τ).card + d = m := by
  unfold order
  omega

/-! ### The counts -/

/-- Section 2.4.3: "A single output string has 10^m […] leaves contributing to it." -/
theorem card_filter_contributes {L m : ℕ} (w : OutStr L) (hw : (innerSetO w).card = m) :
    (univ.filter fun τ : Leaf L => Leaf.Contributes τ w).card = 10 ^ m := by
  -- Ten terms contribute to `z₀` and one to `z_ij`.
  simp only [Leaf.filter_contributes_eq_piFinset, Fintype.card_piFinset,
    card_contributing_term]
  rw [prod_ite, prod_const, prod_const_one, mul_one, ← hw]
  rfl

/-- Section 2.4.3: "exactly α_d := binom(m, d) 9^d leaves of order d contribute to an output
string".  As everywhere in Section 2.4.3, the output strings are those whose inner sets have exactly
m elements. -/
theorem sec2_card_contributing_of_order {L m : ℕ} (w : OutStr L) (hw : (innerSetO w).card = m)
    (d : ℕ) :
    (univ.filter fun τ : Leaf L => Leaf.Contributes τ w ∧ order m τ = d).card = alpha m d := by
  by_cases hd : d ≤ m
  · -- Sort the strings of terms that contribute to `w` level by level and have `P₀` at exactly
    -- `m - d` levels by the set `S` of these levels.
    have hcount := Finset.card_pi_places_card
      (fun ℓ => univ.filter fun lam : Term => lam.Contributes (w ℓ)) (fun lam => lam = Term.P0)
      (m - d)
    simp only [card_contributing_P0, card_contributing_ne_P0] at hcount
    -- Given `S`, there is no such string unless `S ⊆ Q`.  Then there are nine choices at each of
    -- the `|Q| - |S| = d` levels of `Q` outside `S`, and one choice at every other level.
    have hgiven : ∀ S ∈ powersetCard (m - d) (univ : Finset (Fin L)),
        (∏ ℓ, if ℓ ∈ S then (if (w ℓ).IsInner then 1 else 0) else (if (w ℓ).IsInner then 9 else 1))
          = if S ⊆ innerSetO w then 9 ^ d else 0 := by
      intro S hS
      have hQS := prod_ite_ite_subset (innerSetO w) S 9
      rw [hw, (mem_powersetCard.mp hS).2, Nat.sub_sub_self hd] at hQS
      rw [← hQS]
      exact prod_congr rfl fun ℓ _ => by simp
    -- There are `binom(m, m - d) = binom(m, d)` sets `S ⊆ Q`.
    rw [sum_congr rfl hgiven, sum_powersetCard_ite_subset, hw, Nat.choose_symm hd] at hcount
    -- These strings are the leaves of order `d` that contribute to `w`.
    rw [alpha, ← hcount]
    refine congrArg card (Finset.ext fun τ => ?_)
    simp only [mem_filter, mem_univ, true_and, order_eq_iff]
    exact and_congr Iff.rfl (by unfold P0Levels; omega)
  · -- No leaf has order more than `m`.
    rw [alpha, Nat.choose_eq_zero_of_lt (by omega), zero_mul, card_eq_zero]
    refine filter_eq_empty_iff.mpr fun τ _ h => ?_
    have hle := order_le m τ
    omega

/-- Section 2.4.3: "The total number of leaves of order d in the entire recursion tree is
β_d := binom(L, m-d) 9^{L-m+d}".

NOTE.  `d ≤ m` and `m ≤ L` are left implicit in the paper. -/
theorem card_filter_order_eq {L m : ℕ} (hmL : m ≤ L) (d : ℕ) (hd : d ≤ m) :
    (univ.filter fun τ : Leaf L => order m τ = d).card = beta L m d := by
  -- The leaves of order `d` are the strings of terms with `P₀` at exactly `m - d` levels.
  have hsort : (univ.filter fun τ : Leaf L => order m τ = d)
      = univ.filter fun τ : Leaf L => (univ.filter fun ℓ => τ ℓ = Term.P0).card = m - d := by
    ext τ
    simp only [mem_filter, mem_univ, true_and, order_eq_iff]
    unfold P0Levels
    omega
  rw [hsort, Finset.card_places_card (fun lam : Term => lam = Term.P0) (m - d), card_term_P0,
    card_term_ne_P0, one_pow, one_mul, Fintype.card_fin, beta,
    show L - (m - d) = L - m + d by omega]

/-- Section 2.4.3: "In particular, β₀ = binom(L, m) 9^{L-m}". -/
theorem beta_zero (L m : ℕ) : beta L m 0 = L.choose m * 9 ^ (L - m) := by
  simp [beta]

/-- Section 2.4.3: "β₀ = binom(L, m) 9^{L-m} = M". -/
theorem beta_zero_eq_M (L m : ℕ) : beta L m 0 = M L m := by
  rw [beta_zero, M, K, N0, ← pow_mul, mul_comm (L - m) 2, pow_mul]
  norm_num

/-- Section 2.4.3: "A leaf of order d contributes to binom(L-m+d, d) output strings, one for each
inner set of size m that contains the m-d levels at which it chooses P₀."  Only the number is
stated.  As everywhere in Section 2.4.3, the output strings are those whose inner sets have exactly
m elements.

NOTE.  `m ≤ L` is left implicit in the paper. -/
theorem sec2_card_outStr_of_leaf {L m : ℕ} (hmL : m ≤ L) (d : ℕ) (τ : Leaf L)
    (hτ : order m τ = d) :
    (univ.filter fun w : OutStr L => (innerSetO w).card = m ∧ Leaf.Contributes τ w).card
      = (L - m + d).choose d := by
  have hP0 : (P0Levels τ).card + d = m := (order_eq_iff m d τ).mp hτ
  -- Sort the output strings to which `τ` contributes level by level, with `z₀` at exactly `m`
  -- levels, by the set `S` of these levels, which is their inner set.
  have hcount := Finset.card_pi_places_card
    (fun ℓ => univ.filter fun z : OutVar => (τ ℓ).Contributes z) (fun z => z.IsInner) m
  simp only [card_contributed_inner, card_contributed_outer] at hcount
  -- Given `S`, there is one such string if `S` contains the levels at which `τ` chooses `P₀`, and
  -- none otherwise.
  have hgiven : ∀ S ∈ powersetCard m (univ : Finset (Fin L)),
      (∏ ℓ, if ℓ ∈ S then 1 else (if τ ℓ = Term.P0 then 0 else 1))
        = if P0Levels τ ⊆ S then 1 else 0 := by
    intro S _
    rw [← prod_ite_ite_superset]
    exact prod_congr rfl fun ℓ _ => by simp
  -- A set of `m` levels that contains these `m - d` levels is given by the `L - m` levels outside
  -- it, among the other `L - m + d` levels.
  rw [sum_congr rfl hgiven, ← card_filter,
    card_powersetCard_superset _ (by simpa using hmL), Fintype.card_fin,
    show L - (P0Levels τ).card = L - m + d by omega, Nat.choose_symm_add] at hcount
  rw [← hcount]
  refine congrArg card (Finset.ext fun w => ?_)
  simp only [mem_filter, mem_univ, true_and]
  exact and_comm

/-- `β_d` is positive when `m ≤ L`. -/
theorem beta_pos {L m : ℕ} (hmL : m ≤ L) (d : ℕ) : 0 < beta L m d :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)

/-- The equality in equation (5) without division: `β_d (L-m+d) = 9 (m-d+1) β_{d-1}` for
`1 ≤ d ≤ m ≤ L`. -/
theorem Equation5.ratio_nat {L m : ℕ} (hmL : m ≤ L) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ m) :
    beta L m d * (L - m + d) = 9 * (m - d + 1) * beta L m (d - 1) := by
  -- With `k = m - d` this is `binom(L, k) (L - k) = binom(L, k + 1) (k + 1)`, times a power of 9.
  have hchoose : L.choose (m - d + 1) * (m - d + 1) = L.choose (m - d) * (L - m + d) := by
    rw [Nat.choose_succ_right_eq, show L - (m - d) = L - m + d by omega]
  have hpow : 9 ^ (L - m + d) = 9 * 9 ^ (L - m + (d - 1)) := by
    rw [show L - m + d = L - m + (d - 1) + 1 by omega, pow_succ, mul_comm]
  rw [beta, beta, show m - (d - 1) = m - d + 1 by omega, hpow]
  calc L.choose (m - d) * (9 * 9 ^ (L - m + (d - 1))) * (L - m + d)
      = 9 * 9 ^ (L - m + (d - 1)) * (L.choose (m - d) * (L - m + d)) := by ring
    _ = 9 * 9 ^ (L - m + (d - 1)) * (L.choose (m - d + 1) * (m - d + 1)) := by rw [hchoose]
    _ = 9 * (m - d + 1) * (L.choose (m - d + 1) * 9 ^ (L - m + (d - 1))) := by ring

/-- Section 2.4.3, the equality in equation (5), for every `L ≥ m` (it is used again as equation (7)
in Section 4.3): "β_d / β_{d-1} = 9(m-d+1) / (L-m+d)" for `1 ≤ d ≤ m`.

NOTE.  The paper prints the equality under `L = 19m` in (5) and under `L ≥ 10m` in (7); here it is
stated for every `L ≥ m`. -/
theorem eq_5_ratio {L m : ℕ} (hmL : m ≤ L) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ m) :
    (beta L m d : ℚ) / (beta L m (d - 1) : ℚ)
      = 9 * ((m : ℚ) - (d : ℚ) + 1) / ((L : ℚ) - (m : ℚ) + (d : ℚ)) := by
  have hm : (m : ℚ) ≤ L := by exact_mod_cast hmL
  have hd0 : (1 : ℚ) ≤ d := by exact_mod_cast hd1
  have hbeta : (0 : ℚ) < beta L m (d - 1) := by exact_mod_cast beta_pos hmL (d - 1)
  have hnat := congrArg (Nat.cast : ℕ → ℚ) (Equation5.ratio_nat hmL d hd1 hd)
  push_cast [Nat.cast_sub hmL, Nat.cast_sub hd] at hnat
  rw [div_eq_div_iff hbeta.ne' (by linarith), hnat]

/-- Section 2.4.3, the inequalities in equation (5): "if L = 19m, then for 1 ≤ d ≤ m we have
β_d / β_{d-1} = 9(m-d+1)/(L-m+d) ≤ 9m/(18m+1) < 1/2". -/
theorem eq_5_bound (m d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ m) :
    (beta (19 * m) m d : ℚ) / (beta (19 * m) m (d - 1) : ℚ) ≤ 9 * (m : ℚ) / (18 * (m : ℚ) + 1)
      ∧ 9 * (m : ℚ) / (18 * (m : ℚ) + 1) < 1 / 2 := by
  have hm : (1 : ℚ) ≤ m := by exact_mod_cast hd1.trans hd
  have hd0 : (1 : ℚ) ≤ d := by exact_mod_cast hd1
  refine ⟨?_, ?_⟩
  · -- The numerator is at most `9m` and the denominator at least `18m + 1`, because `d ≥ 1`.
    rw [eq_5_ratio (by omega) d hd1 hd]
    push_cast
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- **Equation (5)**, conclusion: if `L = 19m` then "β_d ≤ 2^{-d} M", for `0 ≤ d ≤ m`.
The inequality is multiplied out. -/
theorem eq_5 (m d : ℕ) (hd : d ≤ m) : 2 ^ d * beta (19 * m) m d ≤ M (19 * m) m := by
  induction d with
  | zero => simp [beta_zero_eq_M]
  | succ d ih =>
    -- By the two inequalities of (5), `β_{d+1} < β_d / 2`.
    obtain ⟨hle, hlt⟩ := eq_5_bound m (d + 1) (by omega) hd
    rw [Nat.add_sub_cancel] at hle
    have hbeta : (0 : ℚ) < beta (19 * m) m d := by exact_mod_cast beta_pos (by omega) d
    have hhalf : 2 * beta (19 * m) m (d + 1) ≤ beta (19 * m) m d := by
      have hq := (div_lt_iff₀ hbeta).mp (hle.trans_lt hlt)
      exact_mod_cast (by linarith : (2 * beta (19 * m) m (d + 1) : ℚ) ≤ beta (19 * m) m d)
    calc 2 ^ (d + 1) * beta (19 * m) m (d + 1) = 2 ^ d * (2 * beta (19 * m) m (d + 1)) := by ring
      _ ≤ 2 ^ d * beta (19 * m) m d := Nat.mul_le_mul_left _ hhalf
      _ ≤ M (19 * m) m := ih (by omega)

/-- Figure 6, for `L = 6`, `m = 2` and the output string `w = z₁₃ z₀ z₂₁ z₃₃ z₀ z₁₂` of
Figure 4: its private leaf is `P₁₃ P₀ P₂₁ P₃₃ P₀ P₁₂`, and the numbers of the figure, evaluated:
`α₀ = 1`, `α₁ = 18`, `α₂ = 81`, `binom(5, 1) = 5` and `binom(6, 2) = 15` (the "1 output string" of
the private leaf, `binom(4, 0) = 1`, is left out).  That `α_d` leaves of order `d` contribute to
`w`, and that a leaf of order `d` contributes to `binom(L-m+d, d)` output strings, is stated in
general by `sec2_card_contributing_of_order` and `sec2_card_outStr_of_leaf`. -/
theorem figure_6 :
    privateLeaf (![.z 0 2, .z0, .z 1 0, .z 2 2, .z0, .z 0 1] : OutStr 6)
        = ![.P 0 2, .P0, .P 1 0, .P 2 2, .P0, .P 0 1]
      ∧ alpha 2 0 = 1 ∧ alpha 2 1 = 18 ∧ alpha 2 2 = 81
      ∧ (6 - 2 + 1).choose 1 = 5 ∧ (6 - 2 + 2).choose 2 = 15 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  funext ℓ
  fin_cases ℓ <;> rfl

end ThreeSumApsp

end
end

section

/-!
# Strings, vertices and the coefficients of the encoding

Section 2.3.1. The recursion `Full` works on arrays indexed by strings of variables. This file has
the counts that the later cost estimates use: `7^L` left strings and `7^L` right strings of length
`L`, `10^k` vertices at depth `k` of the recursion tree, and coefficients `φ_λ(s)` and `ψ_λ(t)` in
`{0, ±1}`. The first three follow from the sizes of the alphabets; the last is a finite check. So is
the sentence that each form has at most three nonzero coefficients (`card_support_phi_le`,
`card_support_psi_le`), which no later proof uses. The example in the caption of Figure 3 is
`figure_3`.
-/

public section

open Finset

namespace ThreeSumApsp

/-- Section 2.3.1: an array on the left strings of length `L` "has 7^L entries in total". -/
theorem card_leftStr (L : ℕ) : Fintype.card (LeftStr L) = 7 ^ L := by
  rw [Fintype.card_fun, card_leftVar, Fintype.card_fin]

/-- Section 2.3.1: an array on the right strings of length `L` has `7^L` entries. -/
theorem card_rightStr (L : ℕ) : Fintype.card (RightStr L) = 7 ^ L := by
  rw [Fintype.card_fun, card_rightVar, Fintype.card_fin]

/-- Section 2.3.1: "At depth k there are 10^k vertices"; in particular there are `10^L` leaves. -/
theorem card_vertex (k : ℕ) : Fintype.card (Vertex k) = 10 ^ k := by
  rw [Fintype.card_fun, card_term, Fintype.card_fin]

/-- Section 2.3.1: "φ_λ(s) ∈ {0, ±1}". -/
theorem abs_phi_le_one (lam : Term) (s : LeftVar) : |phi lam s| ≤ 1 := by
  decide +revert

/-- Section 2.3.1: `ψ_λ(t) ∈ {0, ±1}`. -/
theorem abs_psi_le_one (lam : Term) (t : RightVar) : |psi lam t| ≤ 1 := by
  decide +revert

/-- Section 2.3.1: "for each term λ, at most three of the seven values φ_λ(s) are nonzero". -/
theorem card_support_phi_le (lam : Term) : (univ.filter fun s => phi lam s ≠ 0).card ≤ 3 := by
  decide +revert

/-- Section 2.3.1: "and similarly for the seven values ψ_λ(t)". -/
theorem card_support_psi_le (lam : Term) : (univ.filter fun t => psi lam t ≠ 0).card ≤ 3 := by
  decide +revert

/-- A sum over the seven left variables, split into the `x` and the `p`. -/
private theorem sum_leftVar {A : Type*} [AddCommMonoid A] (f : LeftVar → A) :
    ∑ s, f s = ∑ i, f (.x i) + ∑ i, ∑ j, f (.p i j) := by
  rw [← LeftVar.equiv.symm.sum_comp f, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

/-- Figure 3: "For instance, A_{P₃₁} = a_{x₃} - a_{p₁₁} - a_{p₂₁} and
A_{P₀} = -a_{x₁} - a_{x₂} - a_{x₃}."  (Indices are counted from 0 in Lean.) -/
theorem figure_3 {L : ℕ} (a : LeftStr (L + 1) → ℤ) (u' : LeftStr L) :
    encodeStepL (.P 2 0) a u' = sliceAt a (.x 2) u' - sliceAt a (.p 0 0) u' - sliceAt a (.p 1 0) u'
      ∧ encodeStepL .P0 a u'
        = -sliceAt a (.x 0) u' - sliceAt a (.x 1) u' - sliceAt a (.x 2) u' := by
  constructor
  · simp [encodeStepL, sum_leftVar, phi, pHat, xForm, pForm, Fin.sum_univ_two, Pi.single_apply,
      sub_eq_add_neg, add_assoc]
  · simp [encodeStepL, sum_leftVar, phi, xForm, Fin.sum_univ_three, Pi.single_apply,
      sub_eq_add_neg]

end ThreeSumApsp

end
end

section

/-!
# Section 2.4.3, second half: Lemma 11

Few leaves contribute to a sparse set `U` of output strings.  From Section 2.4.3 on, `L = 19m`
(`N0_nineteen_mul`), and powers of 2 stand for powers of `D = 4^m`: `2^m = √D`
(`two_pow_eq_sqrt_D`), and the factor `2^{-m/9} = D^{-1/18}` is called `saving m`
(`saving_eq_D_rpow`).

* First inequality (`Lemma11.first_inequality`).  The leaves of `Leaves(U)` of order `d` number at
  most `|U| α_d`, charging each string for its leaves, and at most `β_d`, the number of all leaves
  of that order (`card_Leaves_filter_order_le`).  Sum the smaller bound over `0 ≤ d ≤ m`.
* Second inequality, for `L = 19m` (`Lemma11.second_inequality`).  Use `|U| α_d` for the orders
  `d ≤ m/9` and `β_d` for the others (`card_Leaves_le_split`).  The orders `d ≤ m/9` give
  `∑ α_d < 2^m · 2^{-m/9}` by the binomial theorem (`sum_alpha_small_orders_lt`); the orders
  `d > m/9` give `∑ β_d < 2 · 2^{-m/9} M` by equation (5) and a geometric series
  (`sum_beta_large_orders_lt`).
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-! ### The parameters from Section 2.4.3 on -/

/-- Section 2.4.3: "From now on, we fix L = 19m, so that N₀ = 3^{18m}". -/
theorem N0_nineteen_mul (m : ℕ) : N0 (19 * m) m = 3 ^ (18 * m) := by
  unfold N0
  congr 1
  omega

/-- `M` is positive when `m ≤ L`. -/
theorem M_pos {L m : ℕ} (hmL : m ≤ L) : 0 < M L m :=
  Nat.mul_pos (Nat.choose_pos hmL) (Nat.pow_pos (Nat.pow_pos (by decide)))

/-- `D = 4^m = 2^{2m}`. -/
private theorem D_eq_two_pow (m : ℕ) : (D m : ℝ) = (2 : ℝ) ^ (2 * m) := by
  rw [D, pow_mul]
  norm_num

/-- Section 2.4.3: "Recall that D = 4^m, so 2^m = √D". -/
theorem two_pow_eq_sqrt_D (m : ℕ) : (2 : ℝ) ^ m = Real.sqrt (D m) := by
  rw [D_eq_two_pow, pow_mul', Real.sqrt_sq (by positivity)]

/-- The factor `2^{-m/9}` of Sections 2.4.3 and 2.4.4, by which the costs of the algorithm of
Theorem 5 lie below `N²`. -/
noncomputable def saving (m : ℕ) : ℝ := (2 : ℝ) ^ (-(m : ℝ) / 9)

/-- `2^{-m/9}` is positive. -/
theorem saving_pos (m : ℕ) : 0 < saving m :=
  Real.rpow_pos_of_pos two_pos _

/-- `2^{-m/9} ≤ 1`. -/
theorem saving_le_one (m : ℕ) : saving m ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.cast_nonneg) (by norm_num))

/-- `2^{-m/9} · 2^{m/9} = 1`. -/
theorem saving_mul_two_rpow (m : ℕ) : saving m * (2 : ℝ) ^ ((m : ℝ) / 9) = 1 := by
  rw [saving, ← Real.rpow_add two_pos, show -(m : ℝ) / 9 + (m : ℝ) / 9 = 0 by ring, Real.rpow_zero]

/-- Section 2.4.3: "and 2^{-m/9} = D^{-1/18}." -/
theorem saving_eq_D_rpow (m : ℕ) : saving m = (D m : ℝ) ^ (-(1 / 18 : ℝ)) := by
  rw [saving, D_eq_two_pow, ← Real.rpow_natCast 2 (2 * m), ← Real.rpow_mul two_pos.le]
  congr 1
  push_cast
  ring

/-! ### The first inequality -/

/-- In the proof of Lemma 11: "We bound the number of leaves of order d in Leaves(U) in two
ways: by |U| α_d, charging each output string of U for its leaves of order d, and by β_d, the number
of all leaves of order d." Quoted again in Section 4.3: "At every order d, the pruned recursion of
Section 2.4 visits at most min{|U| α_d, β_d} leaves". -/
theorem card_Leaves_filter_order_le {L m : ℕ} (U : Finset (OutStr L))
    (hU : ∀ w ∈ U, (innerSetO w).card = m) (d : ℕ) :
    ((Leaves U).filter fun τ => order m τ = d).card ≤ min (U.card * alpha m d) (beta L m d) := by
  refine le_min ?_ ?_
  · -- Charge each output string of U for its leaves of order d.
    calc _ ≤ (U.biUnion fun w =>
            univ.filter fun τ : Leaf L => Leaf.Contributes τ w ∧ order m τ = d).card := by
          refine card_le_card fun τ hτ => ?_
          obtain ⟨hτU, hτd⟩ := mem_filter.mp hτ
          obtain ⟨w, hw, hc⟩ := mem_Leaves.mp hτU
          exact mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨mem_univ _, hc, hτd⟩⟩
      _ ≤ U.card * alpha m d :=
          card_biUnion_le_card_mul _ _ _ fun w hw =>
            (sec2_card_contributing_of_order w (hU w hw) d).le
  · -- There are only β_d leaves of order d in all.
    rcases U.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · simp [Leaves]
    have hmL : m ≤ L := by
      have h := card_le_univ (innerSetO w₀)
      rwa [hU w₀ hw₀, Fintype.card_fin] at h
    rcases le_or_gt d m with hd | hd
    · rw [← card_filter_order_eq hmL d hd]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    · -- No leaf has an order above m.
      have hempty : ((Leaves U).filter fun τ => order m τ = d) = ∅ := by
        refine filter_false_of_mem fun τ _ h => ?_
        have hle := order_le m τ
        omega
      rw [hempty]
      exact Nat.zero_le _

/-- **Lemma 11**, first inequality.  "For every set U of output strings whose inner sets have
exactly m elements, |Leaves(U)| ≤ ∑_{d=0}^{m} min{|U| α_d, β_d}". -/
theorem Lemma11.first_inequality {L m : ℕ} (U : Finset (OutStr L))
    (hU : ∀ w ∈ U, (innerSetO w).card = m) :
    (Leaves U).card ≤ ∑ d ∈ range (m + 1), min (U.card * alpha m d) (beta L m d) := by
  -- Every leaf of `Leaves(U)` has an order between 0 and m.
  have hord : ∀ τ ∈ Leaves U, 0 ≤ order m τ := by
    intro τ hτ
    obtain ⟨w, hw, hc⟩ := mem_Leaves.mp hτ
    exact order_nonneg (hU w hw) hc
  have hmaps : ∀ τ ∈ Leaves U, (order m τ).toNat ∈ range (m + 1) := by
    intro τ _
    have hle := order_le m τ
    rw [mem_range]
    omega
  -- Sum the smaller of the two bounds over the orders.
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_le_sum fun d _ => le_trans ?_ (card_Leaves_filter_order_le U hU d)
  refine card_le_card fun τ hτ => ?_
  obtain ⟨hτU, hτd⟩ := mem_filter.mp hτ
  have hnonneg := hord τ hτU
  exact mem_filter.mpr ⟨hτU, by omega⟩

/-! ### The second inequality -/

/-- Equation (5) over the reals: `β_d ≤ M 2^{-d}` for `0 ≤ d ≤ m` and `L = 19m`. -/
private theorem beta_le_M_mul (m d : ℕ) (hd : d ≤ m) :
    (beta (19 * m) m d : ℝ) ≤ (M (19 * m) m : ℝ) * (1 / 2 : ℝ) ^ d := by
  have h : (2 : ℝ) ^ d * (beta (19 * m) m d : ℝ) ≤ (M (19 * m) m : ℝ) := by
    exact_mod_cast eq_5 m d hd
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

/-- By (5), the orders `d ≥ a` contribute `∑ β_d ≤ M ∑_{d ≥ a} 2^{-d} < 2 · 2^{-a} M`. -/
private theorem sum_beta_lt_of_subset (m a : ℕ) (s : Finset ℕ) (hs : s ⊆ Ico a (m + 1)) :
    ((∑ d ∈ s, beta (19 * m) m d : ℕ) : ℝ) < 2 * (1 / 2 : ℝ) ^ a * (M (19 * m) m : ℝ) := by
  have hM : (0 : ℝ) < (M (19 * m) m : ℝ) := by exact_mod_cast M_pos (show m ≤ 19 * m by omega)
  push_cast
  calc ∑ d ∈ s, (beta (19 * m) m d : ℝ)
      ≤ ∑ d ∈ s, (M (19 * m) m : ℝ) * (1 / 2 : ℝ) ^ d :=
        sum_le_sum fun d hd =>
          beta_le_M_mul m d (by have := mem_Ico.mp (hs hd); omega)
    _ ≤ ∑ d ∈ Ico a (m + 1), (M (19 * m) m : ℝ) * (1 / 2 : ℝ) ^ d :=
        sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
    _ = (M (19 * m) m : ℝ) * ∑ d ∈ Ico a (m + 1), (1 / 2 : ℝ) ^ d := (mul_sum _ _ _).symm
    _ < (M (19 * m) m : ℝ) * (2 * (1 / 2 : ℝ) ^ a) :=
        mul_lt_mul_of_pos_left
          ((geom_sum_Ico_lt_of_lt_one (by norm_num) (by norm_num) a _).trans_eq (by ring)) hM
    _ = 2 * (1 / 2 : ℝ) ^ a * (M (19 * m) m : ℝ) := by ring

/-- In the proof of Lemma 11: "The orders d > m/9 contribute at most
∑_{d>m/9} β_d ≤ M ∑_{d>m/9} 2^{-d} < 2 · 2^{-m/9} M by (5)." -/
theorem sum_beta_large_orders_lt (m : ℕ) :
    ((∑ d ∈ (range (m + 1)).filter (fun d => m < 9 * d), beta (19 * m) m d : ℕ) : ℝ)
      < 2 * saving m * (M (19 * m) m : ℝ) := by
  -- The orders d > m/9 are the orders d ≥ ⌊m/9⌋ + 1.
  have hs : (range (m + 1)).filter (fun d => m < 9 * d) ⊆ Ico (m / 9 + 1) (m + 1) := by
    intro d hd
    obtain ⟨hdm, hd9⟩ := mem_filter.mp hd
    rw [mem_range] at hdm
    rw [mem_Ico]
    omega
  refine (sum_beta_lt_of_subset m (m / 9 + 1) _ hs).trans_le ?_
  have hpow : (1 / 2 : ℝ) ^ (m / 9 + 1) ≤ saving m := by
    have hfloor : (m : ℝ) ≤ 9 * ((m / 9 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m ≤ 9 * (m / 9 + 1))
    rw [show (1 / 2 : ℝ) ^ (m / 9 + 1) = (2 : ℝ) ^ (-((m / 9 + 1 : ℕ) : ℝ)) by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  -- Multiply `hpow` by `2` and by `M`.
  gcongr

/-- One term of the display in the proof of Lemma 11: `binom(m, d) 9^d = binom(m, d) 72^d 8^{-d}`,
which is at most `72^{m/9} binom(m, d) 8^{-d}` for `d ≤ m/9`.  The factor `1^{m-d}` makes the right
side a term of the expansion of `(1/8 + 1)^m`. -/
private theorem alpha_le (m d : ℕ) (hd : 9 * d ≤ m) :
    (alpha m d : ℝ)
      ≤ (72 : ℝ) ^ ((m : ℝ) / 9) * ((1 / 8 : ℝ) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) := by
  have hd' : (9 : ℝ) * d ≤ m := by exact_mod_cast hd
  have hpow : (72 : ℝ) ^ d ≤ (72 : ℝ) ^ ((m : ℝ) / 9) := by
    rw [← Real.rpow_natCast (72 : ℝ) d]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc (alpha m d : ℝ) = (72 : ℝ) ^ d * ((1 / 8 : ℝ) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) := by
        rw [alpha, one_pow, mul_one, ← mul_assoc, ← mul_pow]
        push_cast
        norm_num [mul_comm]
    _ ≤ _ := by gcongr

/-- The first two steps of the display in the proof of Lemma 11:
`∑_{d ≤ m/9} binom(m, d) 9^d ≤ 72^{m/9} ∑_{d=0}^{m} binom(m, d) 8^{-d} = 72^{m/9} (9/8)^m`. -/
private theorem sum_alpha_small_orders_le_aux (m : ℕ) :
    ((∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), alpha m d : ℕ) : ℝ)
      ≤ (72 : ℝ) ^ ((m : ℝ) / 9) * (9 / 8 : ℝ) ^ m := by
  push_cast
  calc ∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), (alpha m d : ℝ)
      ≤ ∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m),
          (72 : ℝ) ^ ((m : ℝ) / 9) * ((1 / 8 : ℝ) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) :=
        sum_le_sum fun d hd => alpha_le m d (mem_filter.mp hd).2
    _ ≤ ∑ d ∈ range (m + 1),
          (72 : ℝ) ^ ((m : ℝ) / 9) * ((1 / 8 : ℝ) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = (72 : ℝ) ^ ((m : ℝ) / 9) * (9 / 8 : ℝ) ^ m := by
        rw [← mul_sum, ← add_pow]
        norm_num

/-- The display in the proof of Lemma 11: "∑_{d ≤ m/9} binom(m, d) 9^d ≤ 72^{m/9}
∑_{d=0}^{m} binom(m, d) 8^{-d} = 72^{m/9} (9/8)^m = (72 · (9/8)^9)^{m/9} < 256^{m/9} = 2^m ·
2^{-m/9}".

NOTE.  The strict inequality needs `m ≥ 1`, which is fixed in Section 2.3.3; for `m = 0` both ends
are 1. -/
theorem sum_alpha_small_orders_lt (m : ℕ) (hm : 1 ≤ m) :
    ((∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), alpha m d : ℕ) : ℝ)
      < (2 : ℝ) ^ m * saving m := by
  have hm9 : (0 : ℝ) < (m : ℝ) / 9 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  refine (sum_alpha_small_orders_le_aux m).trans_lt ?_
  -- 72^{m/9} (9/8)^m = (72 · (9/8)^9)^{m/9}
  have hleft : (72 : ℝ) ^ ((m : ℝ) / 9) * (9 / 8 : ℝ) ^ m
      = (72 * (9 / 8 : ℝ) ^ 9) ^ ((m : ℝ) / 9) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (9 / 8 : ℝ) 9,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (9 / 8 : ℝ) m]
    congr 2
    push_cast
    ring
  -- 256^{m/9} = 2^m · 2^{-m/9}
  have hright : (256 : ℝ) ^ ((m : ℝ) / 9) = (2 : ℝ) ^ m * saving m := by
    rw [saving, show (256 : ℝ) = (2 : ℝ) ^ ((8 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  rw [hleft, ← hright]
  -- `72 · (9/8)^9 < 208 < 256`.
  exact Real.rpow_lt_rpow (by positivity) (by norm_num) hm9

/-- The bound of `sum_alpha_small_orders_lt` with `≤`, which also holds for `m = 0`. -/
private theorem sum_alpha_small_orders_le (m : ℕ) :
    ((∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), alpha m d : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ m * saving m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [alpha, saving]
  · exact (sum_alpha_small_orders_lt m hm).le

/-- In the proof of Lemma 11: "We use |U| α_d for the orders d ≤ m/9 and β_d for the orders
d > m/9". -/
private theorem card_Leaves_le_split {L m : ℕ} (U : Finset (OutStr L))
    (hU : ∀ w ∈ U, (innerSetO w).card = m) :
    (Leaves U).card
      ≤ U.card * ∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), alpha m d
        + ∑ d ∈ (range (m + 1)).filter (fun d => m < 9 * d), beta L m d := by
  refine (Lemma11.first_inequality U hU).trans ?_
  rw [← sum_filter_add_sum_filter_not (range (m + 1)) (fun d => 9 * d ≤ m), mul_sum]
  refine add_le_add (sum_le_sum fun d _ => min_le_left _ _) ?_
  rw [filter_congr fun d _ => (not_le (a := 9 * d) (b := m))]
  exact sum_le_sum fun d _ => min_le_right _ _

/-- **Lemma 11**, second inequality.
"and if L = 19m, then |Leaves(U)| ≤ 2^{-m/9} (2^m |U| + 2M)." -/
theorem Lemma11.second_inequality {m : ℕ} (U : Finset (OutStr (19 * m)))
    (hU : ∀ w ∈ U, (innerSetO w).card = m) :
    ((Leaves U).card : ℝ) ≤ saving m * ((2 : ℝ) ^ m * (U.card : ℝ) + 2 * (M (19 * m) m : ℝ)) := by
  have hsplit : ((Leaves U).card : ℝ)
      ≤ (U.card : ℝ) * ((∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), alpha m d : ℕ) : ℝ)
        + ((∑ d ∈ (range (m + 1)).filter (fun d => m < 9 * d), beta (19 * m) m d : ℕ) : ℝ) := by
    exact_mod_cast card_Leaves_le_split U hU
  have hsmall :=
    mul_le_mul_of_nonneg_left (sum_alpha_small_orders_le m) (Nat.cast_nonneg (α := ℝ) U.card)
  have hlarge := (sum_beta_large_orders_lt m).le
  calc ((Leaves U).card : ℝ) ≤ _ := hsplit
    _ ≤ (U.card : ℝ) * ((2 : ℝ) ^ m * saving m) + 2 * saving m * (M (19 * m) m : ℝ) :=
        add_le_add hsmall hlarge
    _ = _ := by ring

/-- **Lemma 11**, both inequalities together.  "For every set U of output strings whose inner
sets have exactly m elements, |Leaves(U)| ≤ ∑_{d=0}^{m} min{|U| α_d, β_d}, and if L = 19m,
then |Leaves(U)| ≤ 2^{-m/9} (2^m |U| + 2M)." -/
theorem lemma_11 {L m : ℕ} (U : Finset (OutStr L)) (hU : ∀ w ∈ U, (innerSetO w).card = m) :
    (Leaves U).card ≤ ∑ d ∈ range (m + 1), min (U.card * alpha m d) (beta L m d)
      ∧ (L = 19 * m →
          ((Leaves U).card : ℝ)
            ≤ (2 : ℝ) ^ (-(m : ℝ) / 9) * ((2 : ℝ) ^ m * (U.card : ℝ) + 2 * (M L m : ℝ))) := by
  refine ⟨Lemma11.first_inequality U hU, ?_⟩
  rintro rfl
  exact Lemma11.second_inequality U hU

end ThreeSumApsp

end
end

section

/-!
# Theorem 21(a): Convolution-3SUM reduces to Exact Triangle

[VW13, Theorem 4.3] in the form needed for Theorem 21(a): Convolution-3SUM on `N < t²`
numbers becomes `2t` instances of Exact Triangle on `t` vertices per part.  In instance `s` the
triangle `(a, b, c)` stands for the pair `i = at + b`, `j = ct + s - b` (`convTemplate`).  Every
solution is such a triangle (`exists_hasZeroTriangle`), and a zero triangle is a solution, because
an index out of range gives a weight so large that the sum is positive
(`convolution3SUM_of_isZeroTriangle`).  Together: `convolution3SUM_iff`, and with `t = ⌊√N⌋ + 1`,
`theorem_21a_convolution_to_exact`.
-/

@[expose] public section

namespace ThreeSumApsp

namespace Theorem21

/-- Instance `s` of the reduction from Convolution-3SUM.  The triangle `(a, b, c)` stands for the
pair `i = a t + b`, `j = c t + s - b`, for which `i + j = (a + c) t + s`: the edge `(a, b)` carries
`x_i`, the edge `(b, c)` carries `x_j`, and the edge `(a, c)` carries `-x_{i+j}`.  An edge whose
index is out of range gets the filler weight. -/
def convTemplate (t N s : ℕ) : TriangleTemplate t N where
  eAB a b := if h : a.val * t + b.val < N then some (false, ⟨a.val * t + b.val, h⟩) else none
  eBC b c :=
    if h : b.val ≤ c.val * t + s ∧ c.val * t + s - b.val < N then
      some (false, ⟨c.val * t + s - b.val, h.2⟩)
    else none
  eAC a c :=
    if h : (a.val + c.val) * t + s < N then some (true, ⟨(a.val + c.val) * t + s, h⟩) else none

/-- The weight of the edge `(a, b)`. -/
theorem convTemplate_AB {t N s : ℕ} {x : Fin N → ℤ} {fill : ℤ} (a b : Fin t) :
    templateWeight x fill ((convTemplate t N s).eAB a b)
      = if h : a.val * t + b.val < N then x ⟨a.val * t + b.val, h⟩ else fill := by
  simp only [convTemplate]
  split <;> rfl

/-- The weight of the edge `(b, c)`. -/
theorem convTemplate_BC {t N s : ℕ} {x : Fin N → ℤ} {fill : ℤ} (b c : Fin t) :
    templateWeight x fill ((convTemplate t N s).eBC b c)
      = if h : b.val ≤ c.val * t + s ∧ c.val * t + s - b.val < N then
          x ⟨c.val * t + s - b.val, h.2⟩ else fill := by
  simp only [convTemplate]
  split <;> rfl

/-- The weight of the edge `(a, c)`. -/
theorem convTemplate_AC {t N s : ℕ} {x : Fin N → ℤ} {fill : ℤ} (a c : Fin t) :
    templateWeight x fill ((convTemplate t N s).eAC a c)
      = if h : (a.val + c.val) * t + s < N then -x ⟨(a.val + c.val) * t + s, h⟩ else fill := by
  simp only [convTemplate]
  split <;> rfl

/-- A solution `(i, j)` is the triangle `(⌊i/t⌋, i mod t, ⌊j/t⌋)` of the instance
`s = (j mod t) + (i mod t)`. -/
private theorem exists_hasZeroTriangle {t N : ℕ} {x : Fin N → ℤ} {fill : ℤ} (hNt : N < t * t)
    {i j : Fin N} (hij : i.val + j.val < N) (h : x i + x j = x ⟨i.val + j.val, hij⟩) :
    ∃ s < 2 * t, ((convTemplate t N s).instantiate x fill).HasZeroTriangle := by
  have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hit := Nat.mod_lt i.val ht
  have hjt := Nat.mod_lt j.val ht
  have hj := Nat.div_add_mod' j.val t
  -- The three indices are `i`, `j` and `i + j`, so they are in range.
  have hAB : i.val / t * t + i.val % t = i.val := Nat.div_add_mod' i.val t
  have hBC : j.val / t * t + (j.val % t + i.val % t) - i.val % t = j.val := by omega
  have hAC : (i.val / t + j.val / t) * t + (j.val % t + i.val % t) = i.val + j.val := by
    rw [Nat.add_mul]
    omega
  refine ⟨j.val % t + i.val % t, by omega, ⟨i.val / t, Nat.div_lt_of_lt_mul (i.isLt.trans hNt)⟩,
    ⟨i.val % t, hit⟩, ⟨j.val / t, Nat.div_lt_of_lt_mul (j.isLt.trans hNt)⟩, ?_⟩
  simp only [TriangleInstance.IsZeroTriangle, TriangleInstance.S, TriangleTemplate.instantiate,
    convTemplate_AB, convTemplate_BC, convTemplate_AC]
  rw [dif_pos (hAB.trans_lt i.isLt), dif_pos ⟨by omega, hBC.trans_lt j.isLt⟩,
    dif_pos (hAC.trans_lt hij)]
  simp only [hAB, hBC, hAC, Fin.eta, h]
  ring

/-- With the filler `2U + 1`, every weight is at least `-U`. -/
private theorem neg_le_templateWeight {N : ℕ} {x : Fin N → ℤ} {U : ℤ} (hU : 0 ≤ U)
    (hx : ∀ i, |x i| ≤ U) (o : Option (Bool × Fin N)) : -U ≤ templateWeight x (2 * U + 1) o := by
  rcases o with _ | ⟨_ | _, i⟩ <;> simp only [templateWeight]
  · omega
  · exact (abs_le.mp (hx i)).1
  · exact neg_le_neg (abs_le.mp (hx i)).2

/-- A zero triangle of an instance with the filler `2U + 1` is a solution. -/
private theorem convolution3SUM_of_isZeroTriangle {t N s : ℕ} {x : Fin N → ℤ} {U : ℤ} (hU : 0 ≤ U)
    (hx : ∀ i, |x i| ≤ U) {a b c : Fin t}
    (h : ((convTemplate t N s).instantiate x (2 * U + 1)).IsZeroTriangle a b c) :
    Convolution3SUM x := by
  simp only [TriangleInstance.IsZeroTriangle, TriangleInstance.S, TriangleTemplate.instantiate] at h
  have hgeAB := neg_le_templateWeight hU hx ((convTemplate t N s).eAB a b)
  have hgeBC := neg_le_templateWeight hU hx ((convTemplate t N s).eBC b c)
  have hgeAC := neg_le_templateWeight hU hx ((convTemplate t N s).eAC a c)
  -- One filler `2U + 1` and two weights that are at least `-U` have a positive sum, so the three
  -- indices are in range.
  have hAB : a.val * t + b.val < N := by
    by_contra hout
    rw [convTemplate_AB, dif_neg hout] at h
    omega
  have hBC : b.val ≤ c.val * t + s ∧ c.val * t + s - b.val < N := by
    by_contra hout
    rw [convTemplate_BC, dif_neg hout] at h
    omega
  have hAC : (a.val + c.val) * t + s < N := by
    by_contra hout
    rw [convTemplate_AC, dif_neg hout] at h
    omega
  rw [convTemplate_AB, convTemplate_BC, convTemplate_AC, dif_pos hAB, dif_pos hBC, dif_pos hAC] at h
  -- The triangle stands for `i = at + b` and `j = ct + s - b`, and `i + j = (a + c)t + s`.
  have hsum : a.val * t + b.val + (c.val * t + s - b.val) = (a.val + c.val) * t + s := by
    rw [Nat.add_mul]
    omega
  refine ⟨⟨a.val * t + b.val, hAB⟩, ⟨c.val * t + s - b.val, hBC.2⟩, hsum ▸ hAC, ?_⟩
  simp only [hsum]
  -- `h` says `x_i + x_j - x_{i+j} = 0`.
  linarith [h]

/-- The reduction of [VW13, Theorem 4.3], for `N < t²` numbers of absolute value at most `U`: there
are `i`, `j` with `x_i + x_j = x_{i+j}` if and only if one of the instances `s < 2t`, with the
filler `2U + 1`, has a zero triangle. -/
theorem convolution3SUM_iff {t N : ℕ} {x : Fin N → ℤ} {U : ℤ} (hN : 1 ≤ N) (hNt : N < t * t)
    (hx : ∀ i, |x i| ≤ U) :
    Convolution3SUM x ↔
      ∃ s < 2 * t, ((convTemplate t N s).instantiate x (2 * U + 1)).HasZeroTriangle := by
  constructor
  · rintro ⟨i, j, hij, h⟩
    exact exists_hasZeroTriangle hNt hij h
  · rintro ⟨s, -, a, b, c, h⟩
    exact convolution3SUM_of_isZeroTriangle ((abs_nonneg _).trans (hx ⟨0, hN⟩)) hx h

end Theorem21

/-- The combinatorial content of [VW13, Theorem 4.3] in the form needed for **Theorem 21(a)**:
whether an array of `N` integers is a yes-instance of Convolution-3SUM is decided by asking `O(√N)`
times whether there is a zero triangle, each time in an instance with `O(√N)` vertices in each part
whose weights are entries of the array, up to sign, or a filler.  There are at most `2t` instances,
each with `t ≤ √N + 1` vertices in every part.  Each of their weights is a copy of some `±x_i`, at a
position `i` that does not depend on the numbers, or the filler `2U + 1`, where `U` bounds the
`|x_i|`. -/
theorem theorem_21a_convolution_to_exact (N : ℕ) (hN : 1 ≤ N) :
    ∃ (t : ℕ) (L : List (TriangleTemplate t N)),
      (t : ℝ) ≤ Real.sqrt N + 1 ∧
      L.length ≤ 2 * t ∧
      ∀ (x : Fin N → ℤ) (U : ℤ), (∀ i, |x i| ≤ U) →
        (Convolution3SUM x ↔ ∃ τ ∈ L, (τ.instantiate x (2 * U + 1)).HasZeroTriangle) := by
  refine ⟨Nat.sqrt N + 1,
    (List.range (2 * (Nat.sqrt N + 1))).map (Theorem21.convTemplate (Nat.sqrt N + 1) N), ?_,
    by rw [List.length_map, List.length_range], fun x U hx => ?_⟩
  · push_cast
    linarith [Real.nat_sqrt_le_real_sqrt (a := N)]
  · rw [Theorem21.convolution3SUM_iff hN (Nat.lt_succ_sqrt N) hx]
    simp only [List.mem_map, List.mem_range, exists_exists_and_eq_and]

end ThreeSumApsp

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


/-! # Exterior splitting of a many-index endpoint price table

Each mark has two endpoints. The gap of a coordinate is the price at its
first endpoint minus that at its second, holding the other marks fixed.
Splitting clips that gap at the midpoint of its range and preserves the
bounds on all other gaps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

abbrev CubeTable (r : ℕ) := (Fin r → Bool) → ℝ

namespace CubeTable

open Finset Function Set
noncomputable section
variable {r : ℕ}

def gap (N : CubeTable r) (i : Fin r) (x : Fin r → Bool) : ℝ :=
  N (update x i false) - N (update x i true)

def lower (N : CubeTable r) (i : Fin r) : ℝ :=
  univ.inf' univ_nonempty (gap N i)

def upper (N : CubeTable r) (i : Fin r) : ℝ :=
  univ.sup' univ_nonempty (gap N i)

def width (N : CubeTable r) (i : Fin r) : ℝ := upper N i - lower N i

def midpoint (N : CubeTable r) (i : Fin r) : ℝ := (upper N i + lower N i) / 2

theorem gap_mem (N : CubeTable r) (i : Fin r) (x : Fin r → Bool) :
    gap N i x ∈ Icc (lower N i) (upper N i) :=
  ⟨univ.inf'_le _ (mem_univ x), univ.le_sup' _ (mem_univ x)⟩

theorem lower_le_upper (N : CubeTable r) (i : Fin r) : lower N i ≤ upper N i :=
  let h := gap_mem N i (fun _ ↦ false)
  h.1.trans h.2

theorem lower_ge_of_forall (N : CubeTable r) (i : Fin r) {l : ℝ}
    (h : ∀ x, l ≤ gap N i x) : l ≤ lower N i :=
  Finset.le_inf' _ _ (fun x _ ↦ h x)

theorem upper_le_of_forall (N : CubeTable r) (i : Fin r) {u : ℝ}
    (h : ∀ x, gap N i x ≤ u) : upper N i ≤ u :=
  Finset.sup'_le _ _ (fun x _ ↦ h x)

theorem midpoint_mem (N : CubeTable r) (i : Fin r) : midpoint N i ∈ Icc (lower N i) (upper N i) := by
  unfold midpoint
  constructor <;> linarith [lower_le_upper N i]

theorem abs_gap_sub_gap_le_width (N : CubeTable r) (i : Fin r) (x y : Fin r → Bool) :
    |gap N i x - gap N i y| ≤ width N i := by
  have hx := gap_mem N i x
  have hy := gap_mem N i y
  rw [width, abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- The false child clips the first slice downward, and the true child clips
the second slice downward. -/
def child (N : CubeTable r) (i : Fin r) (b : Bool) : CubeTable r := fun x ↦
  if x i = b then min (N x) (N (update x i (!b)) + (if b then -midpoint N i else midpoint N i))
  else N x

abbrev plus (N : CubeTable r) (i : Fin r) := child N i false
abbrev minus (N : CubeTable r) (i : Fin r) := child N i true

theorem child_le (N : CubeTable r) (i : Fin r) (b : Bool) : child N i b ≤ N := by
  intro x
  unfold child
  split_ifs <;> first | exact min_le_left _ _ | rfl

theorem gap_plus (N : CubeTable r) (i : Fin r) (x : Fin r → Bool) :
    gap (plus N i) i x = min (gap N i x) (midpoint N i) := by
  simp [gap, plus, child, ← min_sub_sub_right]

theorem gap_minus (N : CubeTable r) (i : Fin r) (x : Fin r → Bool) :
    gap (minus N i) i x = max (gap N i x) (midpoint N i) := by
  simp [gap, minus, child, ← max_sub_sub_left]

private theorem gap_child_other_mem (N : CubeTable r) (i j : Fin r) (b : Bool)
    (hji : j ≠ i) (x : Fin r → Bool) :
    gap (child N i b) j x ∈ Icc (lower N j) (upper N j) := by
  have h := gap_mem N j x
  have h' := gap_mem N j (update x i (!b))
  simp only [gap, Set.mem_Icc] at h h'
  simp only [gap, child, update_of_ne hji.symm, update_comm hji]
  split_ifs <;> grind

theorem gap_child_mem (N : CubeTable r) (i j : Fin r) (b : Bool) (x : Fin r → Bool) :
    gap (child N i b) j x ∈ Icc (lower N j) (upper N j) := by
  by_cases hji : j = i
  · subst j
    have h := gap_mem N i x
    have hc := midpoint_mem N i
    cases b
    · rw [show child N i false = plus N i from rfl, gap_plus]
      exact ⟨le_min h.1 hc.1, (min_le_left _ _).trans h.2⟩
    · rw [show child N i true = minus N i from rfl, gap_minus]
      exact ⟨h.1.trans (le_max_left _ _), max_le h.2 hc.2⟩
  · exact gap_child_other_mem N i j b hji x

theorem lower_le_child (N : CubeTable r) (i j : Fin r) (b : Bool) :
    lower N j ≤ lower (child N i b) j :=
  lower_ge_of_forall _ _ (fun x ↦ (gap_child_mem N i j b x).1)

theorem upper_child_le (N : CubeTable r) (i j : Fin r) (b : Bool) :
    upper (child N i b) j ≤ upper N j :=
  upper_le_of_forall _ _ (fun x ↦ (gap_child_mem N i j b x).2)

theorem width_child_le (N : CubeTable r) (i j : Fin r) (b : Bool) :
    width (child N i b) j ≤ width N j :=
  sub_le_sub (upper_child_le N i j b) (lower_le_child N i j b)

/-- Halving the gap interval at the chosen mark. -/
theorem width_child (N : CubeTable r) (i : Fin r) (b : Bool) :
    width (child N i b) i ≤ width N i / 2 := by
  cases b
  · have h := upper_le_of_forall (plus N i) i (u := midpoint N i)
      (fun x ↦ by rw [gap_plus]; exact min_le_right _ _)
    dsimp [plus] at h
    unfold width
    linarith [lower_le_child N i i false, show 2 * midpoint N i = upper N i + lower N i by unfold midpoint; ring]
  · have h := lower_ge_of_forall (minus N i) i (l := midpoint N i)
      (fun x ↦ by rw [gap_minus]; exact le_max_right _ _)
    dsimp [minus] at h
    unfold width
    linarith [upper_child_le N i i true, show 2 * midpoint N i = upper N i + lower N i by unfold midpoint; ring]

end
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


/-! # Endpoint coupling costs after reducing all coordinate gap widths

A small width makes each one-coordinate change almost independent of the
other coordinates. Telescoping from the all-false corner approximates the
table by a sum of one-coordinate functions, whose mean depends only on the
one-coordinate marginals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace CubeTable

open Finset Function
noncomputable section

variable {r : ℕ}

/-- An endpoint probability law with prescribed probabilities at the second endpoint. -/
structure IsCoupling (w : CubeTable r) (t : Fin r → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1
  marginal : ∀ i, (∑ x, if x i then w x else 0) = t i

def cost (w N : CubeTable r) : ℝ := ∑ x, w x * N x

def independent (t : Fin r → ℝ) : CubeTable r :=
  fun x ↦ ∏ i, if x i then t i else 1 - t i

theorem independent_isCoupling {t : Fin r → ℝ} (ht : ∀ i, t i ∈ Set.Icc 0 1) :
    IsCoupling (independent t) t := by
  let p (i : Fin r) (b : Bool) := if b then t i else 1 - t i
  have htotal (i : Fin r) : ∑ b : Bool, p i b = 1 := by simp [p]
  constructor
  · intro x
    exact Finset.prod_nonneg (fun i _ ↦ by
      change 0 ≤ if x i then t i else 1 - t i
      split <;> first | exact (ht i).1 | exact sub_nonneg.mpr (ht i).2)
  · change (∑ x : Fin r → Bool, ∏ i, p i (x i)) = 1
    rw [← Fintype.prod_sum]
    simp only [htotal, Finset.prod_const_one]
  · intro i
    let q (j : Fin r) (b : Bool) := if j = i ∧ b = false then 0 else p j b
    have hq (x : Fin r → Bool) : (if x i then independent t x else 0) = ∏ j, q j (x j) := by
      cases hi : x i with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [q, hi])).symm
      | true =>
        simp only [↓reduceIte]
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j = i
        · subst j
          simp [q, p, hi]
        · simp [q, p, hj]
    simp only [hq, ← Fintype.prod_sum]
    have hj (j : Fin r) : (∑ b : Bool, q j b) = if j = i then t j else 1 := by
      by_cases h : j = i <;> simp [q, p, h]
    simp only [hj, Fintype.prod_ite_eq']

theorem cost_mono {w : CubeTable r} {t : Fin r → ℝ} (hw : IsCoupling w t)
    {N M : CubeTable r} (h : N ≤ M) : cost w N ≤ cost w M :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (hw.nonneg x)

/-- Additive approximation, normalized to agree with the price at the all-false corner. -/
def additiveApprox (N : CubeTable r) : CubeTable r := fun x ↦
  N (fun _ ↦ false) + ∑ i, if x i then -gap N i (fun _ ↦ false) else 0

theorem abs_sub_additiveApprox (N : CubeTable r) {ε : ℝ} (hε : 0 ≤ ε)
    (hwid : ∀ i, width N i ≤ ε) (x : Fin r → Bool) : |N x - additiveApprox N x| ≤ r * ε := by
  let o : Fin r → Bool := fun _ ↦ false
  let d (i : Fin r) := if x i then -gap N i o else 0
  have h (s : Finset (Fin r)) :
      |N (s.piecewise x o) - (N o + ∑ i ∈ s, d i)| ≤ s.card * ε := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let y := s.piecewise x o
      have hy : update y i false = y := update_eq_self_iff.mpr (by simp [y, hi, o])
      have hstep : |N (update y i (x i)) - N y - d i| ≤ ε := by
        cases hx : x i with
        | false => simpa [d, hx, hy] using hε
        | true =>
          have hb := (abs_gap_sub_gap_le_width N i o y).trans (hwid i)
          simp only [gap, hy] at hb
          simp only [d, hx, ↓reduceIte, sub_neg_eq_add, gap]
          convert hb using 2 <;> first | rfl | ring
      rw [piecewise_insert, sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      calc
        _ = |(N (update y i (x i)) - N y - d i) + (N y - (N o + ∑ j ∈ s, d j))| := by
          congr 1
          change N (update y i (x i)) - _ = _
          ring
        _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hstep ih).trans_eq (by ring))
  simpa [additiveApprox, o, d] using h univ

private theorem cost_additiveApprox {w : CubeTable r} {t : Fin r → ℝ}
    (hw : IsCoupling w t) (N : CubeTable r) :
    cost w (additiveApprox N) = N (fun _ ↦ false) + ∑ i, t i * (-gap N i (fun _ ↦ false)) := by
  simp only [cost, additiveApprox, mul_add, mul_sum, sum_add_distrib, ← sum_mul, hw.total, one_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hw.marginal i, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x i <;> simp [hx]

private theorem abs_cost_sub_of_uniform {w N M : CubeTable r} {t : Fin r → ℝ}
    (hw : IsCoupling w t) {d : ℝ} (h : ∀ x, |N x - M x| ≤ d) :
    |cost w N - cost w M| ≤ d := by
  simp only [cost, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, w x * d := Finset.sum_le_sum fun x _ ↦ by
      rw [abs_mul, abs_of_nonneg (hw.nonneg x)]
      exact mul_le_mul_of_nonneg_left (h x) (hw.nonneg x)
    _ = d := by rw [← sum_mul, hw.total, one_mul]

/-- Couplings with the same marginals differ in expected cost by at most
twice the additive approximation error. -/
theorem cost_le_cost_of_width {w π : CubeTable r} {t : Fin r → ℝ}
    (hw : IsCoupling w t) (hπ : IsCoupling π t) (N : CubeTable r)
    {ε : ℝ} (hε : 0 ≤ ε) (hwid : ∀ i, width N i ≤ ε) :
    cost w N ≤ cost π N + 2 * (r : ℝ) * ε := by
  have hA := abs_sub_additiveApprox N hε hwid
  have hwA := (abs_le.mp (abs_cost_sub_of_uniform hw hA)).2
  have hπA := (abs_le.mp (abs_cost_sub_of_uniform hπ hA)).1
  rw [cost_additiveApprox hw] at hwA
  rw [cost_additiveApprox hπ] at hπA
  linarith

end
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


/-!
# Shared-Rows Core Pure-Math Engines (`research/shared_rows/`)

1.
2.
3.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators

/-- Commuting actions `(x, k) · (u, v) = (F x u, O x k v)` of finite additive groups `X, K`
on finite word spaces `U, V` (allowing arbitrary stabilizers). -/
structure TransporterAction (X K U V : Type*) [AddCommGroup X] [AddCommGroup K] where
  F : X → U → U
  O : X → K → V → V
  F_zero : ∀ u, F 0 u = u
  F_add : ∀ x₁ x₂ u, F (x₁ + x₂) u = F x₁ (F x₂ u)
  O_zero : ∀ v, O 0 0 v = v
  O_add : ∀ x₁ x₂ k₁ k₂ v, O (x₁ + x₂) (k₁ + k₂) v = O x₁ k₁ (O x₂ k₂ v)

/-- A physical point carrying invariant coordinates `inv`, visible label `lbl`,
and moving word components `(u, v)`. -/
@[ext]
structure PhysPoint (Inv Lbl U V : Type*) where
  inv : Inv
  lbl : Lbl
  u : U
  v : V
deriving DecidableEq

/-- A prescribed tuple `(lblD, lblR, dx, dk)` with donor/receiver labels and proposed
transporter difference `(dx, dk)`. -/
@[ext]
structure TransporterTuple (Lbl X K : Type*) where
  lblD : Lbl
  lblR : Lbl
  dx : X
  dk : K
deriving DecidableEq

instance instFintypeTransporterTuple {Lbl X K : Type*} [Fintype Lbl] [Fintype X] [Fintype K] :
    Fintype (TransporterTuple Lbl X K) :=
  Fintype.ofEquiv (Lbl × Lbl × X × K)
    { toFun := fun ⟨l₁, l₂, x, k⟩ => ⟨l₁, l₂, x, k⟩
      invFun := fun ⟨l₁, l₂, x, k⟩ => ⟨l₁, l₂, x, k⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

section ChosenTransporters

set_option linter.unusedSectionVars false

variable {X K U V Inv Lbl : Type*}
variable [AddCommGroup X] [Fintype X] [DecidableEq X] [LinearOrder X]
variable [AddCommGroup K] [Fintype K] [DecidableEq K] [LinearOrder K]
variable [DecidableEq U] [LinearOrder U] [DecidableEq V] [LinearOrder V]
variable [DecidableEq Inv] [DecidableEq Lbl]
variable (A : TransporterAction X K U V)

lemma TransporterAction.F_neg_cancel (x : X) (u : U) : A.F (-x) (A.F x u) = u := by
  rw [← A.F_add, neg_add_cancel, A.F_zero]

lemma TransporterAction.O_neg_cancel (x : X) (k : K) (v : V) : A.O (-x) (-k) (A.O x k v) = v := by
  rw [← A.O_add, neg_add_cancel, neg_add_cancel, A.O_zero]

/-- The `F`-orbit of `u` as a finite set. -/
def fixedOrbit (u : U) : Finset U := Finset.univ.image (fun x : X => A.F x u)

lemma fixedOrbit_nonempty (u : U) : (fixedOrbit A u).Nonempty :=
  ⟨u, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, A.F_zero u⟩⟩

/-- Canonical fixed representative `a`: the least member of the `F`-orbit of `u`. -/
def canonA (u : U) : U := (fixedOrbit A u).min' (fixedOrbit_nonempty A u)

lemma canonX_fiber_nonempty (u : U) :
    (Finset.univ.filter (fun x : X => A.F x (canonA A u) = u)).Nonempty := by
  rcases Finset.mem_image.mp (Finset.min'_mem _ (fixedOrbit_nonempty A u)) with ⟨y, _, hy⟩
  exact ⟨-y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold canonA; rw [← hy, A.F_neg_cancel]⟩⟩

/-- Canonical fixed transporter `x`: the least `x : X` with `F x (canonA u) = u`. -/
def canonX (u : U) : X :=
  (Finset.univ.filter (fun x : X => A.F x (canonA A u) = u)).min' (canonX_fiber_nonempty A u)

lemma F_canonX_canonA (u : U) : A.F (canonX A u) (canonA A u) = u := by
  unfold canonX
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (canonX_fiber_nonempty A u))).2

/-- Pure `K`-orbit of `v' = O (-canonX u) 0 v`. -/
def pureOrbit (u : U) (v : V) : Finset V :=
  Finset.univ.image (fun k : K => A.O 0 k (A.O (-(canonX A u)) 0 v))

lemma pureOrbit_nonempty (u : U) (v : V) : (pureOrbit A u v).Nonempty :=
  ⟨A.O (-(canonX A u)) 0 v, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, A.O_zero _⟩⟩

/-- Canonical pure representative `b`: least member of the pure `K`-orbit of `O (-x) 0 v`. -/
def canonB (u : U) (v : V) : V := (pureOrbit A u v).min' (pureOrbit_nonempty A u v)

lemma canonK_fiber_nonempty (u : U) (v : V) :
    (Finset.univ.filter (fun k : K =>
      A.O 0 k (canonB A u v) = A.O (-(canonX A u)) 0 v)).Nonempty := by
  rcases Finset.mem_image.mp (Finset.min'_mem _ (pureOrbit_nonempty A u v)) with ⟨y, _, hy⟩
  refine ⟨-y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  unfold canonB; rw [← hy, ← A.O_add, add_zero, neg_add_cancel, A.O_zero]

/-- Canonical pure transporter `k`: least `k : K` with `O 0 k (canonB u v) = O (-x) 0 v`. -/
def canonK (u : U) (v : V) : K :=
  (Finset.univ.filter (fun k : K =>
    A.O 0 k (canonB A u v) = A.O (-(canonX A u)) 0 v)).min' (canonK_fiber_nonempty A u v)

lemma O_canonX_canonK_canonB (u : U) (v : V) :
    A.O (canonX A u) (canonK A u v) (canonB A u v) = v := by
  have hk : A.O 0 (canonK A u v) (canonB A u v) = A.O (-(canonX A u)) 0 v := by
    unfold canonK; exact (Finset.mem_filter.mp (Finset.min'_mem _ (canonK_fiber_nonempty A u v))).2
  calc A.O (canonX A u) (canonK A u v) (canonB A u v)
      = A.O (canonX A u + 0) (0 + canonK A u v) (canonB A u v) := by rw [add_zero, zero_add]
    _ = A.O (canonX A u) 0 (A.O 0 (canonK A u v) (canonB A u v)) := A.O_add _ _ _ _ _
    _ = A.O (canonX A u) 0 (A.O (-(canonX A u)) 0 v) := by rw [hk]
    _ = A.O (canonX A u + -(canonX A u)) (0 + 0) v := (A.O_add _ _ _ _ _).symm
    _ = v := by rw [add_neg_cancel, add_zero, A.O_zero]

/-- Canonical keys `(inv, a, b)` of a physical point. -/
def canonKey (p : PhysPoint Inv Lbl U V) : Inv × U × V :=
  (p.inv, canonA A p.u, canonB A p.u p.v)

/-- Same canonical keys `(inv, a, b)`. -/
def sameKey (D R : PhysPoint Inv Lbl U V) : Prop := canonKey A D = canonKey A R

instance (D R : PhysPoint Inv Lbl U V) : Decidable (sameKey A D R) :=
  inferInstanceAs (Decidable (canonKey A D = canonKey A R))

/-- An ordered foreign pair `(D, R)` sharing canonical keys with `D ≠ R`. -/
def isForeignPair (D R : PhysPoint Inv Lbl U V) : Prop := sameKey A D R ∧ D ≠ R

instance (D R : PhysPoint Inv Lbl U V) : Decidable (isForeignPair A D R) :=
  inferInstanceAs (Decidable (sameKey A D R ∧ D ≠ R))

/-- The fixed full permutation of a tuple `τ` applied to a donor point `D`. -/
def tupleMap (τ : TransporterTuple Lbl X K) (D : PhysPoint Inv Lbl U V) :
    PhysPoint Inv Lbl U V :=
  ⟨D.inv, τ.lblR, A.F τ.dx D.u, A.O τ.dx τ.dk D.v⟩

/-- Chosen-transporter acceptance predicate for tuple `τ` on ordered pair `(D, R)`:
excludes own description (`lblD = lblR ∧ dx = 0 ∧ dk = 0`), matches donor label,
applies `tupleMap`, and checks recorded transporter difference equals `(τ.dx, τ.dk)`. -/
def accepts (τ : TransporterTuple Lbl X K) (D R : PhysPoint Inv Lbl U V) : Prop :=
  ¬ (τ.lblD = τ.lblR ∧ τ.dx = 0 ∧ τ.dk = 0) ∧
  D.lbl = τ.lblD ∧ R = tupleMap A τ D ∧
  canonX A R.u - canonX A D.u = τ.dx ∧ canonK A R.u R.v - canonK A D.u D.v = τ.dk

instance (τ : TransporterTuple Lbl X K) (D R : PhysPoint Inv Lbl U V) :
    Decidable (accepts A τ D R) := by unfold accepts; infer_instance

/-- **Soundness & Zero Self-Loops**: every accepted pair `(D, R)` has the same canonical keys
and distinct endpoints (`D ≠ R`), even when words have nontrivial stabilizers. -/
theorem accepts_imp_isForeignPair {τ : TransporterTuple Lbl X K}
    {D R : PhysPoint Inv Lbl U V} (h : accepts A τ D R) : isForeignPair A D R := by
  rcases h with ⟨hnotown, hlblD, hR, hdx, hdk⟩
  have hinv : R.inv = D.inv := by rw [hR]; rfl
  have hu : R.u = A.F τ.dx D.u := by rw [hR]; rfl
  have hv : R.v = A.O τ.dx τ.dk D.v := by rw [hR]; rfl
  have ha : canonA A D.u = canonA A R.u := by
    have h1 : A.F (canonX A R.u) (canonA A R.u) = A.F (canonX A R.u) (canonA A D.u) := by
      calc A.F (canonX A R.u) (canonA A R.u) = R.u := F_canonX_canonA A R.u
        _ = A.F τ.dx D.u := hu
        _ = A.F (canonX A R.u - canonX A D.u) (A.F (canonX A D.u) (canonA A D.u)) := by
            rw [hdx, F_canonX_canonA]
        _ = A.F (canonX A R.u) (canonA A D.u) := by rw [← A.F_add, sub_add_cancel]
    simpa only [TransporterAction.F_neg_cancel] using (congrArg (A.F (-(canonX A R.u))) h1).symm
  have hb : canonB A D.u D.v = canonB A R.u R.v := by
    have h1 : A.O (canonX A R.u) (canonK A R.u R.v) (canonB A R.u R.v) =
        A.O (canonX A R.u) (canonK A R.u R.v) (canonB A D.u D.v) := by
      calc A.O (canonX A R.u) (canonK A R.u R.v) (canonB A R.u R.v)
          = R.v := O_canonX_canonK_canonB A R.u R.v
        _ = A.O τ.dx τ.dk D.v := hv
        _ = A.O (canonX A R.u - canonX A D.u) (canonK A R.u R.v - canonK A D.u D.v)
              (A.O (canonX A D.u) (canonK A D.u D.v) (canonB A D.u D.v)) := by
            rw [hdx, hdk, O_canonX_canonK_canonB]
        _ = A.O (canonX A R.u) (canonK A R.u R.v) (canonB A D.u D.v) := by
            rw [← A.O_add, sub_add_cancel, sub_add_cancel]
    simpa only [TransporterAction.O_neg_cancel] using
      (congrArg (A.O (-(canonX A R.u)) (-(canonK A R.u R.v))) h1).symm
  refine ⟨by show (D.inv, canonA A D.u, canonB A D.u D.v) = (R.inv, canonA A R.u, canonB A R.u R.v)
             rw [hinv, ha, hb], ?_⟩
  intro heq; subst heq; apply hnotown
  have hlblR : D.lbl = τ.lblR := by simpa [tupleMap] using congrArg PhysPoint.lbl hR
  exact ⟨hlblD.symm.trans hlblR, by rw [← hdx, sub_self], by rw [← hdk, sub_self]⟩

/-- The canonical tuple assigned to an ordered pair `(D, R)`. -/
def canonicalTuple (D R : PhysPoint Inv Lbl U V) : TransporterTuple Lbl X K :=
  ⟨D.lbl, R.lbl, canonX A R.u - canonX A D.u, canonK A R.u R.v - canonK A D.u D.v⟩

/-- **Exact Foreign-Pair Partition Theorem**: an ordered pair `(D, R)` is a foreign pair
with identical canonical keys if and only if there exists a UNIQUE tuple `τ` accepting `(D, R)`. -/
theorem isForeignPair_iff_existsUnique_accepts (D R : PhysPoint Inv Lbl U V) :
    isForeignPair A D R ↔ ∃! τ : TransporterTuple Lbl X K, accepts A τ D R := by
  constructor
  · rintro ⟨hkey, hne⟩
    have hinv : D.inv = R.inv := congrArg Prod.fst hkey
    have ha : canonA A D.u = canonA A R.u := congrArg (fun p => p.2.1) hkey
    have hb : canonB A D.u D.v = canonB A R.u R.v := congrArg (fun p => p.2.2) hkey
    refine ⟨canonicalTuple A D R, ⟨?_, rfl, ?_, rfl, rfl⟩, ?_⟩
    · rintro ⟨hlbl, hdx, hdk⟩
      have hx := sub_eq_zero.mp hdx; have hk := sub_eq_zero.mp hdk
      apply hne; ext
      · exact hinv
      · exact hlbl
      · rw [← F_canonX_canonA A D.u, ← F_canonX_canonA A R.u, hx, ha]
      · rw [← O_canonX_canonK_canonB A D.u D.v, ← O_canonX_canonK_canonB A R.u R.v, hx, hk, hb]
    · ext
      · exact hinv.symm
      · rfl
      · dsimp [tupleMap, canonicalTuple]
        calc R.u = A.F (canonX A R.u) (canonA A R.u) := (F_canonX_canonA A R.u).symm
          _ = A.F ((canonX A R.u - canonX A D.u) + canonX A D.u) (canonA A D.u) := by
              rw [sub_add_cancel, ha]
          _ = A.F (canonX A R.u - canonX A D.u) D.u := by rw [A.F_add, F_canonX_canonA]
      · dsimp [tupleMap, canonicalTuple]
        calc R.v = A.O (canonX A R.u) (canonK A R.u R.v) (canonB A R.u R.v) :=
              (O_canonX_canonK_canonB A R.u R.v).symm
          _ = A.O ((canonX A R.u - canonX A D.u) + canonX A D.u)
                ((canonK A R.u R.v - canonK A D.u D.v) + canonK A D.u D.v) (canonB A D.u D.v) := by
              rw [sub_add_cancel, sub_add_cancel, hb]
          _ = A.O (canonX A R.u - canonX A D.u) (canonK A R.u R.v - canonK A D.u D.v) D.v := by
              rw [A.O_add, O_canonX_canonK_canonB]
    · rintro τ ⟨_, hlblD, hR, hdx, hdk⟩
      have hlblR : R.lbl = τ.lblR := by rw [hR]; rfl
      ext <;> simp [canonicalTuple, hlblD, hlblR, hdx, hdk]
  · rintro ⟨τ, hτ, _⟩; exact accepts_imp_isForeignPair A hτ




end ChosenTransporters

/-- A directed edge/record `e` between two **distinct** vertices `a ≠ b` in `Fin V`,
equipped with a nonnegative integer cost table `cost : Fin Q → ℕ` on phase differences. -/
structure PhaseEdge (V Q : ℕ) where
  a : Fin V
  b : Fin V
  hne : a ≠ b
  cost : Fin Q → ℕ

section LinearPhaseObjective

set_option linter.unusedSectionVars false

variable {V Q E : ℕ} [NeZero Q]

/-- Linear phase objective `F(ξ) = ∑_e f_e(ξ a_e - ξ b_e)`. -/
def phaseObj (edges : Fin E → PhaseEdge V Q) (ξ : Fin V → Fin Q) : ℕ :=
  ∑ e : Fin E, (edges e).cost (ξ (edges e).a - ξ (edges e).b)

/-- Total table mass `∑_e ∑_{d : Fin Q} f_e(d)`. -/
def phaseTableSum (edges : Fin E → PhaseEdge V Q) : ℕ :=
  ∑ e : Fin E, ∑ d : Fin Q, (edges e).cost d

/-- Explicitly computable argmin over `Fin Q` (with `Q > 0`). -/
def argMinFin (g : Fin Q → ℕ) : Fin Q :=
  Fin.foldl Q (fun best c => if g c < g best then c else best) ⟨0, NeZero.pos Q⟩

private lemma argMinFin_le_aux (g : Fin Q → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ Q) (init : Fin Q),
      let res := Fin.foldl k (fun best (i : Fin k) =>
        let c : Fin Q := ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        if g c < g best then c else best) init
      g res ≤ g init ∧ ∀ (j : Fin k), g res ≤ g ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
  intro k; induction k with
  | zero => intro _ init; exact ⟨le_rfl, fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro hk init; rw [Fin.foldl_succ_last]
    have hprev := ih (Nat.le_of_succ_le hk) init
    set prev := Fin.foldl k (fun best (i : Fin k) =>
      let c : Fin Q := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩
      if g c < g best then c else best) init
    set lastC : Fin Q := ⟨k, hk⟩
    have h1 : g (if g lastC < g prev then lastC else prev) ≤ g prev := by
      split_ifs with hlt <;> omega
    have h2 : g (if g lastC < g prev then lastC else prev) ≤ g lastC := by
      split_ifs with hlt <;> omega
    refine ⟨le_trans h1 hprev.1, fun j => Fin.lastCases h2 (fun j0 => le_trans h1 (hprev.2 j0)) j⟩

lemma argMinFin_le (g : Fin Q → ℕ) (c : Fin Q) : g (argMinFin g) ≤ g c := by
  simpa [argMinFin] using (argMinFin_le_aux g Q le_rfl ⟨0, NeZero.pos Q⟩).2 c

lemma mul_argMinFin_le_sum (g : Fin Q → ℕ) : Q * g (argMinFin g) ≤ ∑ c : Fin Q, g c := by
  calc Q * g (argMinFin g) = ∑ _c : Fin Q, g (argMinFin g) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ c : Fin Q, g c := Finset.sum_le_sum fun c _ => argMinFin_le g c

/-- Incremental cost of assigning phase `c` to vertex `v`, summing over edges with `max a b = v`. -/
def stepCost (edges : Fin E → PhaseEdge V Q) (ξ : Fin V → Fin Q) (v : Fin V) (c : Fin Q) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e : Fin E => max (edges e).a (edges e).b = v),
    (edges e).cost (if (edges e).a = v then c - ξ (edges e).b else ξ (edges e).a - c)

/-- Explicitly computable greedy phase assignment over vertices `0, ..., k - 1`. -/
def greedyPhasePrefix (edges : Fin E → PhaseEdge V Q) : (k : ℕ) → k ≤ V → (Fin V → Fin Q)
  | 0, _ => fun _ => ⟨0, NeZero.pos Q⟩
  | k + 1, hk =>
    let ξprev := greedyPhasePrefix edges k (Nat.le_of_succ_le hk)
    Function.update ξprev ⟨k, hk⟩ (argMinFin (stepCost edges ξprev ⟨k, hk⟩))

/-- The greedy phase assignment on all `V` vertices. -/
def greedyPhase (edges : Fin E → PhaseEdge V Q) : Fin V → Fin Q :=
  greedyPhasePrefix edges V le_rfl

private lemma greedyPhasePrefix_eq_of_lt (edges : Fin E → PhaseEdge V Q) :
    ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ V) (hk₂ : k₂ ≤ V), k₁ ≤ k₂ → ∀ (u : Fin V), u.val < k₁ →
      greedyPhasePrefix edges k₂ hk₂ u = greedyPhasePrefix edges k₁ hk₁ u := by
  intro k₁ k₂ hk₁ hk₂ hle u hu
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · simp only [greedyPhasePrefix]
      have hne : u ≠ ⟨k₂, hk₂⟩ := fun h => by have : u.val = k₂ := congrArg Fin.val h; omega
      rw [Function.update_of_ne hne]; exact ih (Nat.le_of_succ_le hk₂) (Nat.lt_succ_iff.mp hlt)

private lemma sum_stepCost_eq (edges : Fin E → PhaseEdge V Q) (ξ : Fin V → Fin Q) (v : Fin V) :
    ∑ c : Fin Q, stepCost edges ξ v c =
      ∑ e ∈ Finset.univ.filter (fun e : Fin E => max (edges e).a (edges e).b = v),
        ∑ d : Fin Q, (edges e).cost d := by
  unfold stepCost; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs
  · exact Equiv.sum_comp (Equiv.subRight (ξ (edges e).b)) (edges e).cost
  · exact Equiv.sum_comp (Equiv.subLeft (ξ (edges e).a)) (edges e).cost

private lemma stepCost_greedy_eq (edges : Fin E → PhaseEdge V Q) (v : Fin V) :
    stepCost edges (greedyPhasePrefix edges v.val (Nat.le_of_lt v.isLt)) v (greedyPhase edges v) =
    ∑ e ∈ Finset.univ.filter (fun e : Fin E => max (edges e).a (edges e).b = v),
      (edges e).cost (greedyPhase edges (edges e).a - greedyPhase edges (edges e).b) := by
  unfold stepCost; refine Finset.sum_congr rfl fun e he => ?_
  have hmax : max (edges e).a (edges e).b = v := (Finset.mem_filter.mp he).2
  have hne : (edges e).a ≠ (edges e).b := (edges e).hne
  split_ifs with ha
  · have hb_lt : (edges e).b < v :=
      lt_of_le_of_ne (hmax ▸ le_max_right _ _) (fun h => hne (ha.trans h.symm))
    rw [ha, ← greedyPhasePrefix_eq_of_lt edges (Nat.le_of_lt v.isLt) le_rfl
      (Nat.le_of_lt v.isLt) (edges e).b hb_lt]; rfl
  · have hb : (edges e).b = v := by
      rcases max_choice (edges e).a (edges e).b with h | h
      · exact absurd (h ▸ hmax) ha
      · exact h ▸ hmax
    have ha_lt : (edges e).a < v := lt_of_le_of_ne (hmax ▸ le_max_left _ _) ha
    rw [hb, ← greedyPhasePrefix_eq_of_lt edges (Nat.le_of_lt v.isLt) le_rfl
      (Nat.le_of_lt v.isLt) (edges e).a ha_lt]; rfl

theorem greedyPhase_bound (edges : Fin E → PhaseEdge V Q) :
    Q * phaseObj edges (greedyPhase edges) ≤ phaseTableSum edges := by
  have hpartObj : phaseObj edges (greedyPhase edges) =
      ∑ v : Fin V, ∑ e ∈ Finset.univ.filter (fun e : Fin E => max (edges e).a (edges e).b = v),
        (edges e).cost (greedyPhase edges (edges e).a - greedyPhase edges (edges e).b) := by
    unfold phaseObj
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Fin E => max (edges e).a (edges e).b)
      (fun _ _ => Finset.mem_univ _)]
  have hpartSum : phaseTableSum edges =
      ∑ v : Fin V, ∑ e ∈ Finset.univ.filter (fun e : Fin E => max (edges e).a (edges e).b = v),
        ∑ d : Fin Q, (edges e).cost d := by
    unfold phaseTableSum
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Fin E => max (edges e).a (edges e).b)
      (fun _ _ => Finset.mem_univ _)]
  rw [hpartObj, hpartSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hat : greedyPhase edges v =
      argMinFin (stepCost edges (greedyPhasePrefix edges v.val (Nat.le_of_lt v.isLt)) v) := by
    change greedyPhasePrefix edges V le_rfl v = _
    rw [greedyPhasePrefix_eq_of_lt edges v.isLt le_rfl v.isLt v (Nat.lt_succ_self v.val)]
    simp only [greedyPhasePrefix, Fin.eta, Function.update_self]
  rw [← stepCost_greedy_eq edges v, hat, ← sum_stepCost_eq]
  exact mul_argMinFin_le_sum _




/-- Scale all edge costs in a family by a constant integer weight `w`. -/
def scaleEdges (w : ℕ) (edges : Fin E → PhaseEdge V Q) : Fin E → PhaseEdge V Q :=
  fun e => ⟨(edges e).a, (edges e).b, (edges e).hne, fun d => w * (edges e).cost d⟩


/-- Maximum power-of-two exponent across `m` simultaneous tests. -/
def multiTestMaxExp {m : ℕ} {E_b : Fin m → ℕ}
    (tests : (b : Fin m) → Fin (E_b b) → PhaseEdge V Q) : ℕ :=
  Finset.univ.sup (fun b : Fin m => Nat.clog 2 (phaseTableSum (tests b)))

/-- Power-of-two weight `D / D_b` for test `b` (or `0` if `T_b = 0`). -/
def multiTestWeight {m : ℕ} {E_b : Fin m → ℕ}
    (tests : (b : Fin m) → Fin (E_b b) → PhaseEdge V Q) (b : Fin m) : ℕ :=
  if phaseTableSum (tests b) = 0 then 0
  else 2 ^ (multiTestMaxExp tests - Nat.clog 2 (phaseTableSum (tests b)))

/-- Combined edge family across `m` tests weighted by `D / D_b`. -/
noncomputable def multiTestCombinedEdges {m : ℕ} {E_b : Fin m → ℕ}
    (tests : (b : Fin m) → Fin (E_b b) → PhaseEdge V Q) :
    Fin (Fintype.card ((b : Fin m) × Fin (E_b b))) → PhaseEdge V Q :=
  let eEquiv := (Fintype.equivFin ((b : Fin m) × Fin (E_b b))).symm
  fun idx => let ⟨b, e⟩ := eEquiv idx; scaleEdges (multiTestWeight tests b) (tests b) e



end LinearPhaseObjective

/-- - `pool[j]`, `slot[j]` with paired map `j ↦ (pool j, slot j)` injective.
- Point table `p = (b, a) ↦ (pointBin p, pointFullRow p, pointPhase p)`.
- Left emissions at `(bin, fullRow, leftMiddle b j)` for enabled `(b, j)`.
- Row-independent right decoder `decode : Bin → Mid → Option J` and functional suffix routing
  `route : Bin → Mid → Option FullRow` satisfying per-item soundness. -/
structure ThreeKeyProducer
    (Block Pool Slot J Bin FullRow Mid Read Phase M : Type*)
    [AddCommGroup M] [AddCommGroup Phase] where
  pool : J → Pool
  slot : J → Slot
  pool_slot_inj : Function.Injective (fun j => (pool j, slot j))
  pointBin : Block × Pool → Bin
  pointFullRow : Block × Pool → FullRow
  pointPhase : Block × Pool → Phase
  enabled : Block → J → Prop
  decEnabled : DecidablePred (fun bj : Block × J => enabled bj.1 bj.2)
  leftMiddle : Block → J → Mid
  decode : Bin → Mid → Option J
  route : Bin → Mid → Option FullRow
  decode_leftMiddle : ∀ b j, enabled b j →
    decode (pointBin (b, pool j)) (leftMiddle b j) = some j
  route_leftMiddle : ∀ b j, enabled b j →
    route (pointBin (b, pool j)) (leftMiddle b j) = some (pointFullRow (b, pool j))
  readBlock : Read → Block
  donorVal : Block → J → M
  rightScale : Read → J → Phase → M → M
  rightScale_zero : ∀ r j ph, rightScale r j ph 0 = 0
  rightScale_add : ∀ r j ph x y, rightScale r j ph (x + y) = rightScale r j ph x + rightScale r j ph y

section FiniteSummationGate

set_option linter.unusedSectionVars false

variable {Block Pool Slot J Bin FullRow Mid Read Phase M : Type*}
variable [Fintype Block] [DecidableEq Block] [Fintype Pool] [DecidableEq Pool]
variable [Fintype J] [DecidableEq J] [DecidableEq Bin] [DecidableEq FullRow]
variable [Fintype Mid] [DecidableEq Mid] [AddCommGroup Phase] [AddCommGroup M]
variable (P : ThreeKeyProducer Block Pool Slot J Bin FullRow Mid Read Phase M)

local instance (b : Block) (j : J) : Decidable (P.enabled b j) := P.decEnabled (b, j)

/-- Two points `p₁, p₂` belong to the same `(bin, fullRow)` run. -/
def sameRun (p₁ p₂ : Block × Pool) : Prop :=
  P.pointBin p₁ = P.pointBin p₂ ∧ P.pointFullRow p₁ = P.pointFullRow p₂

instance (p₁ p₂ : Block × Pool) : Decidable (sameRun P p₁ p₂) :=
  inferInstanceAs (Decidable (P.pointBin p₁ = P.pointBin p₂ ∧ P.pointFullRow p₁ = P.pointFullRow p₂))

/-- Sum of all enabled left emissions landing at `(bin, fullRow, mid)`. -/
def leftEntry (bin : Bin) (row : FullRow) (mid : Mid) : M :=
  ∑ bj ∈ Finset.univ.filter (fun bj : Block × J =>
      P.enabled bj.1 bj.2 ∧ P.pointBin (bj.1, P.pool bj.2) = bin ∧
      P.pointFullRow (bj.1, P.pool bj.2) = row ∧ P.leftMiddle bj.1 bj.2 = mid),
    P.donorVal bj.1 bj.2

/-- Raw product answer at query `(read, a)` with receiving point `p_R = (readBlock r, a)`. -/
def rawProductAnswer (r : Read) (a : Pool) : M :=
  let pR := (P.readBlock r, a)
  let bin := P.pointBin pR
  let row := P.pointFullRow pR
  let ph := P.pointPhase pR
  ∑ mid : Mid,
    if P.route bin mid = some row then
      match P.decode bin mid with
      | some j => P.rightScale r j ph (leftEntry P bin row mid)
      | none => 0
    else 0

/-- Contribution of a single donor occurrence `(b, j)` to query `(r, a)`. -/
def pairContrib (r : Read) (a : Pool) (b : Block) (j : J) : M :=
  P.rightScale r j (P.pointPhase (P.readBlock r, a)) (P.donorVal b j)






/-- Sum of foreign donor occurrences accepted by a chosen-transporter tuple `τ` for query `(r, a)`. -/
def foreignTupleSum {X K U V Inv Lbl : Type*}
    [AddCommGroup X] [Fintype X] [DecidableEq X] [LinearOrder X]
    [AddCommGroup K] [Fintype K] [DecidableEq K] [LinearOrder K]
    [DecidableEq U] [LinearOrder U] [DecidableEq V] [LinearOrder V]
    [DecidableEq Inv] [DecidableEq Lbl]
    (A : TransporterAction X K U V) (toPhys : Block × Pool → PhysPoint Inv Lbl U V)
    (τ : TransporterTuple Lbl X K) (r : Read) (a : Pool) : M :=
  ∑ bj ∈ Finset.univ.filter (fun bj : Block × J =>
      P.enabled bj.1 bj.2 ∧ accepts A τ (toPhys (bj.1, P.pool bj.2)) (toPhys (P.readBlock r, a))),
    pairContrib P r a bj.1 bj.2



end FiniteSummationGate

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
# Outward Integer Interval Arithmetic & Homogeneous Simplex-Ratio Enclosures (ModSrContactIval)

* **Part 1 (`SrIval`, `srTick = 10^14`)**:
  Computable outward integer interval arithmetic (`ofInt`, `ofDiv`, `neg`, `add`, `sub`, `mul`,
  `sq`, `div`, `divInt`, `mulInt`, `sqrt`, `span`, `posMax2`, `posMax3`, `minLo2`, `piHi`, `cut`)
  with exact soundness theorems against `SrIval.mem I x := (I.lo : ℝ) ≤ x * srTick ∧ x * srTick ≤ I.hi`.

* **Part 2 (`SrForm`)**:
  Homogeneous ternary forms represented as triangular lists of integer rows (`List (List ℤ)`),
  with exact ring operations (`formAdd`, `formSub`, `formSmul`, `formMul`), exact midpoint bisection
  (`shift01`, `swap01`, `swap02`, `cyc`, `split01..split02`), nonnegativity test, and
  convex-combination simplex-ratio enclosure `srBoundRatio` with `srBoundRatio_sound`.
-/

namespace APSPResearch
namespace Modular

open Classical

/-! ## Part 1: Outward Integer Interval Arithmetic (`SrIval`, `TICK = 10^14`) -/

def srTickNat : ℕ := 100000000000000
def srTick : ℤ := 100000000000000

lemma srTick_pos : (0 : ℤ) < srTick := by decide
lemma srTick_real_pos : (0 : ℝ) < (srTick : ℝ) := by norm_num [srTick]

/-- Floor division `⌊a / b⌋` for `b > 0` (`Int.ediv` coincides with floor division for `b > 0`). -/
def srFloorDiv (a b : ℤ) : ℤ := a / b

/-- Ceiling division `⌈a / b⌉` for `b > 0`. -/
def srCeilDiv (a b : ℤ) : ℤ := -((-a) / b)

lemma srFloorDiv_mul_le (a b : ℤ) (hb : 0 < b) :
    (srFloorDiv a b : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
  have h : a / b * b ≤ a := by
    have h1 := Int.mul_ediv_add_emod a b
    have h2 : 0 ≤ a % b := Int.emod_nonneg a (by omega)
    nlinarith
  exact_mod_cast h

lemma le_srCeilDiv_mul (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) ≤ (srCeilDiv a b : ℝ) * (b : ℝ) := by
  have h := srFloorDiv_mul_le (-a) b hb
  simp only [srCeilDiv, srFloorDiv, Int.cast_neg] at h ⊢
  linarith

/-- Outward integer interval `[lo / srTick, hi / srTick]`. -/
structure SrIval where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

namespace SrIval

def mem (I : SrIval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x * (srTick : ℝ) ∧ x * (srTick : ℝ) ≤ (I.hi : ℝ)

noncomputable def loVal (I : SrIval) : ℝ := (I.lo : ℝ) / (srTick : ℝ)
noncomputable def hiVal (I : SrIval) : ℝ := (I.hi : ℝ) / (srTick : ℝ)

lemma mem_iff_bounds (I : SrIval) (x : ℝ) :
    I.mem x ↔ I.loVal ≤ x ∧ x ≤ I.hiVal := by
  simp only [mem, loVal, hiVal, div_le_iff₀ srTick_real_pos, le_div_iff₀ srTick_real_pos]

lemma mem_loVal_le {I : SrIval} {x : ℝ} (h : I.mem x) : I.loVal ≤ x :=
  ((mem_iff_bounds I x).mp h).1

lemma mem_le_hiVal {I : SrIval} {x : ℝ} (h : I.mem x) : x ≤ I.hiVal :=
  ((mem_iff_bounds I x).mp h).2

lemma pos_of_lo_pos {I : SrIval} {x : ℝ} (hx : I.mem x) (hlo : 0 < I.lo) : 0 < x := by
  have h1 : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
  exact (mul_pos_iff_of_pos_right srTick_real_pos).mp (lt_of_lt_of_le h1 hx.1)

lemma nonneg_of_lo_nonneg {I : SrIval} {x : ℝ} (hx : I.mem x) (hlo : 0 ≤ I.lo) : 0 ≤ x := by
  have h1 : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
  exact nonneg_of_mul_nonneg_left (le_trans h1 hx.1) srTick_real_pos

lemma lt_one_of_hi_lt {I : SrIval} {x : ℝ} (hx : I.mem x) (hhi : I.hi < srTick) : x < 1 := by
  have h1 : (I.hi : ℝ) < (srTick : ℝ) := by exact_mod_cast hhi
  exact (mul_lt_mul_iff_left₀ srTick_real_pos).mp (by linarith [hx.2])

lemma neg_of_hi_neg {I : SrIval} {x : ℝ} (hx : I.mem x) (hhi : I.hi < 0) : x < 0 := by
  have h1 : (I.hi : ℝ) < 0 := by exact_mod_cast hhi
  nlinarith [hx.2, srTick_real_pos]

def ofInt (n : ℤ) : SrIval := ⟨n * srTick, n * srTick⟩
def zero : SrIval := ⟨0, 0⟩
def one : SrIval := ⟨srTick, srTick⟩
def half : SrIval := ⟨srTick / 2, srTick / 2⟩
def ofDiv (a b : ℤ) : SrIval := ⟨srFloorDiv (a * srTick) b, srCeilDiv (a * srTick) b⟩
def piHi : SrIval := ofDiv 22 7
def cut : SrIval := ofDiv 245 1000

lemma mem_ofInt (n : ℤ) : (ofInt n).mem (n : ℝ) := by simp [mem, ofInt]
lemma mem_zero : zero.mem 0 := by simp [mem, zero]
lemma mem_one : one.mem 1 := by simp [mem, one]
lemma mem_half : half.mem (1 / 2 : ℝ) := by simp only [mem, half, srTick]; norm_num

lemma mem_ofDiv {a b : ℤ} (hb : 0 < b) : (ofDiv a b).mem ((a : ℝ) / (b : ℝ)) := by
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  constructor
  · have h1 := srFloorDiv_mul_le (a * srTick) b hb
    rw [div_mul_eq_mul_div, le_div_iff₀ hbr]; push_cast at h1 ⊢; exact h1
  · have h2 := le_srCeilDiv_mul (a * srTick) b hb
    rw [div_mul_eq_mul_div, div_le_iff₀ hbr]; push_cast at h2 ⊢; exact h2

lemma pi_lt_22_div_7 : Real.pi < (22 : ℝ) / 7 := by linarith [Real.pi_lt_d4]
lemma mem_piHi : piHi.mem ((22 : ℝ) / 7) := by simpa [piHi] using mem_ofDiv (a := 22) (b := 7) (by decide)
lemma mem_cut : cut.mem ((245 : ℝ) / 1000) := by simpa [cut] using mem_ofDiv (a := 245) (b := 1000) (by decide)

def neg (I : SrIval) : SrIval := ⟨-I.hi, -I.lo⟩
def add (I J : SrIval) : SrIval := ⟨I.lo + J.lo, I.hi + J.hi⟩
def sub (I J : SrIval) : SrIval := ⟨I.lo - J.hi, I.hi - J.lo⟩
def lower (I : SrIval) : SrIval := ⟨I.lo, I.lo⟩
def upper (I : SrIval) : SrIval := ⟨I.hi, I.hi⟩
def span (I J : SrIval) : SrIval := ⟨min I.lo J.lo, max I.hi J.hi⟩

def mulInt (n : ℤ) (I : SrIval) : SrIval :=
  if 0 ≤ n then ⟨n * I.lo, n * I.hi⟩ else ⟨n * I.hi, n * I.lo⟩

def divInt (I : SrIval) (b : ℤ) : Option SrIval :=
  if 0 < b then some ⟨srFloorDiv I.lo b, srCeilDiv I.hi b⟩ else none

def mul (I J : SrIval) : SrIval :=
  if 0 ≤ I.lo ∧ 0 ≤ J.lo then
    ⟨srFloorDiv (I.lo * J.lo) srTick, srCeilDiv (I.hi * J.hi) srTick⟩
  else
    let p1 := I.lo * J.lo; let p2 := I.lo * J.hi
    let p3 := I.hi * J.lo; let p4 := I.hi * J.hi
    ⟨srFloorDiv (min (min p1 p2) (min p3 p4)) srTick,
     srCeilDiv (max (max p1 p2) (max p3 p4)) srTick⟩

def sq (I : SrIval) : SrIval :=
  if 0 ≤ I.lo then mul I I
  else if I.hi < 0 then mul (neg I) (neg I)
  else let m := max (-I.lo) I.hi; ⟨0, srCeilDiv (m * m) srTick⟩

def div (I J : SrIval) : Option SrIval :=
  if 0 < J.lo then
    let a := if 0 ≤ I.lo then J.hi else J.lo
    let d := if 0 ≤ I.hi then J.lo else J.hi
    some ⟨srFloorDiv (I.lo * srTick) a, srCeilDiv (I.hi * srTick) d⟩
  else none

def sqrt (I : SrIval) : Option SrIval :=
  if 0 ≤ I.lo ∧ I.lo ≤ I.hi then
    some ⟨(Nat.sqrt (I.lo.toNat * srTickNat) : ℤ), (Nat.sqrt (I.hi.toNat * srTickNat) + 1 : ℤ)⟩
  else none

def posMax2 (I J : SrIval) : SrIval := let m := max 0 (max I.hi J.hi); ⟨m, m⟩
def posMax3 (I J K : SrIval) : SrIval := let m := max 0 (max I.hi (max J.hi K.hi)); ⟨m, m⟩
def minLo2 (I J : SrIval) : SrIval := let m := min I.lo J.lo; ⟨m, m⟩

lemma mem_neg {I : SrIval} {x : ℝ} (h : I.mem x) : (neg I).mem (-x) := by
  simp only [mem, neg, Int.cast_neg, neg_mul]; exact ⟨by linarith [h.2], by linarith [h.1]⟩

lemma mem_add {I J : SrIval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (add I J).mem (x + y) := by
  simp only [mem, add, Int.cast_add, add_mul]; exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

lemma mem_sub {I J : SrIval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (sub I J).mem (x - y) := by
  simp only [mem, sub, Int.cast_sub, sub_mul]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

lemma mem_mulInt {n : ℤ} {I : SrIval} {x : ℝ} (hx : I.mem x) : (mulInt n I).mem ((n : ℝ) * x) := by
  unfold mulInt; split_ifs with hn
  · have hnr : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [mem, Int.cast_mul, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hnr, mul_le_mul_of_nonneg_left hx.2 hnr⟩
  · have hnr : (n : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hn)
    simp only [mem, Int.cast_mul, mul_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hnr, mul_le_mul_of_nonpos_left hx.1 hnr⟩

lemma mem_divInt {I J : SrIval} {b : ℤ} {x : ℝ} (hx : I.mem x)
    (hdiv : divInt I b = some J) : 0 < b ∧ J.mem (x / (b : ℝ)) := by
  unfold divInt at hdiv
  split_ifs at hdiv with hb
  · injection hdiv with hJ; subst hJ
    have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    refine ⟨hb, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ hbr]; exact (srFloorDiv_mul_le I.lo b hb).trans hx.1
    · rw [div_mul_eq_mul_div, div_le_iff₀ hbr]; exact hx.2.trans (le_srCeilDiv_mul I.hi b hb)

private lemma mul_bounds_four {a b c d x y : ℝ}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hlo : min (a * y) (b * y) ≤ x * y := by
    rcases le_total 0 y with hy | hy
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 hy)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 hy)
  have hhi : x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with hy | hy
    · exact (mul_le_mul_of_nonneg_right hx2 hy).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hx1 hy).trans (le_max_left _ _)
  have ha1 : min (a * c) (a * d) ≤ a * y := by
    rcases le_total 0 a with ha | ha
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 ha)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 ha)
  have hb1 : min (b * c) (b * d) ≤ b * y := by
    rcases le_total 0 b with hb | hb
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 hb)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 hb)
  have ha2 : a * y ≤ max (a * c) (a * d) := by
    rcases le_total 0 a with ha | ha
    · exact (mul_le_mul_of_nonneg_left hy2 ha).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hy1 ha).trans (le_max_left _ _)
  have hb2 : b * y ≤ max (b * c) (b * d) := by
    rcases le_total 0 b with hb | hb
    · exact (mul_le_mul_of_nonneg_left hy2 hb).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hy1 hb).trans (le_max_left _ _)
  exact ⟨(min_le_min ha1 hb1).trans hlo, hhi.trans (max_le_max ha2 hb2)⟩

lemma mem_mul {I J : SrIval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (mul I J).mem (x * y) := by
  have hT := srTick_real_pos
  unfold mul; split_ifs with hnn
  · have hI0 : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hnn.1
    have hJ0 : (0 : ℝ) ≤ (J.lo : ℝ) := by exact_mod_cast hnn.2
    have hlo := srFloorDiv_mul_le (I.lo * J.lo) srTick srTick_pos
    have hhi := le_srCeilDiv_mul (I.hi * J.hi) srTick srTick_pos
    have h1 := mul_le_mul hx.1 hy.1 hJ0 (hI0.trans hx.1)
    have h2 := mul_le_mul hx.2 hy.2 (hJ0.trans hy.1) (hI0.trans (hx.1.trans hx.2))
    push_cast at hlo hhi; constructor <;> nlinarith
  · obtain ⟨hb1, hb2⟩ := mul_bounds_four hx.1 hx.2 hy.1 hy.2
    have hlo := srFloorDiv_mul_le (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) srTick srTick_pos
    have hhi := le_srCeilDiv_mul (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) srTick srTick_pos
    push_cast at hlo hhi; constructor <;> nlinarith

lemma mem_sq {I : SrIval} {x : ℝ} (hx : I.mem x) : (sq I).mem (x ^ 2) := by
  rw [pow_two]; unfold sq; split_ifs with h1 h2
  · exact mem_mul hx hx
  · simpa [neg_mul_neg] using mem_mul (mem_neg hx) (mem_neg hx)
  · have hT := srTick_real_pos
    set m : ℤ := max (-I.lo) I.hi
    have habs : |x * (srTick : ℝ)| ≤ (m : ℝ) := by
      rw [abs_le]
      have hL : -(I.lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left (-I.lo) I.hi
      have hR : (I.hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right (-I.lo) I.hi
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsq : (x * (srTick : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x * (srTick : ℝ))]) habs
    have hhi := le_srCeilDiv_mul (m * m) srTick srTick_pos
    push_cast at hhi
    exact ⟨by simp only [Int.cast_zero]; exact mul_nonneg (mul_self_nonneg x) hT.le, by nlinarith⟩

lemma mem_div {I J K : SrIval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y)
    (hdiv : div I J = some K) : 0 < y ∧ K.mem (x / y) := by
  unfold div at hdiv
  by_cases hJ : 0 < J.lo
  · simp only [hJ, ↓reduceIte, Option.some.injEq] at hdiv
    subst hdiv
    have hypos : 0 < y := pos_of_lo_pos hy hJ
    have hT := srTick_real_pos
    have hJlo : (0 : ℝ) < (J.lo : ℝ) := by exact_mod_cast hJ
    have hJhi : 0 < J.hi := by exact_mod_cast (lt_of_lt_of_le hJlo (hy.1.trans hy.2))
    have hxy : (x / y * (srTick : ℝ)) * (y * (srTick : ℝ)) = (x * (srTick : ℝ)) * (srTick : ℝ) := by
      field_simp [hypos.ne']
    refine ⟨hypos, ?_, ?_⟩
    · set a : ℤ := if 0 ≤ I.lo then J.hi else J.lo
      have ha_pos : 0 < a := by dsimp [a]; split_ifs <;> assumption
      have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
      have hlo := srFloorDiv_mul_le (I.lo * srTick) a ha_pos; push_cast at hlo
      have h1 : (I.lo : ℝ) * (srTick : ℝ) ≤ (x / y * (srTick : ℝ)) * (a : ℝ) := by
        by_cases hI : 0 ≤ I.lo
        · have hx0 : 0 ≤ x / y * (srTick : ℝ) := by
            have := nonneg_of_lo_nonneg hx hI; positivity
          have hae : a = J.hi := ite_eq_left_iff.mpr fun h => absurd hI h; rw [hae]
          have hstep : (I.lo : ℝ) * (srTick : ℝ) ≤ (x / y * (srTick : ℝ)) * (y * (srTick : ℝ)) := by
            rw [hxy]; exact mul_le_mul_of_nonneg_right hx.1 hT.le
          exact hstep.trans (mul_le_mul_of_nonneg_left hy.2 hx0)
        · have hI0 : (I.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hI)
          have hae : a = J.lo := ite_eq_right_iff.mpr fun h => absurd h hI; rw [hae]
          have hm1 : (I.lo : ℝ) * (y * (srTick : ℝ)) ≤ (I.lo : ℝ) * (J.lo : ℝ) :=
            mul_le_mul_of_nonpos_left hy.1 hI0
          have hm2 : (I.lo : ℝ) * (J.lo : ℝ) ≤ (x * (srTick : ℝ)) * (J.lo : ℝ) :=
            mul_le_mul_of_nonneg_right hx.1 hJlo.le
          have hstep : (I.lo : ℝ) * (srTick : ℝ) * (y * (srTick : ℝ)) ≤
              (x / y * (srTick : ℝ)) * (y * (srTick : ℝ)) * (J.lo : ℝ) := by
            rw [hxy]; nlinarith [hm1, hm2, hT]
          nlinarith [mul_pos hypos hT]
      nlinarith
    · set d : ℤ := if 0 ≤ I.hi then J.lo else J.hi
      have hd_pos : 0 < d := by dsimp [d]; split_ifs <;> assumption
      have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hhi := le_srCeilDiv_mul (I.hi * srTick) d hd_pos; push_cast at hhi
      have h2 : (x / y * (srTick : ℝ)) * (d : ℝ) ≤ (I.hi : ℝ) * (srTick : ℝ) := by
        by_cases hI : 0 ≤ I.hi
        · have hI0 : (0 : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast hI
          have hde : d = J.lo := ite_eq_left_iff.mpr fun h => absurd hI h; rw [hde]
          have hstep : (x / y * (srTick : ℝ)) * (J.lo : ℝ) * (y * (srTick : ℝ)) ≤
              (I.hi : ℝ) * (srTick : ℝ) * (y * (srTick : ℝ)) := by
            have hl : (x / y * (srTick : ℝ)) * (J.lo : ℝ) * (y * (srTick : ℝ)) =
                (x * (srTick : ℝ)) * (srTick : ℝ) * (J.lo : ℝ) := by
              calc _ = ((x / y * (srTick : ℝ)) * (y * (srTick : ℝ))) * (J.lo : ℝ) := by ring
                _ = _ := by rw [hxy]
            rw [hl]
            have h1 := mul_le_mul_of_nonneg_right hx.2 (mul_pos hT hJlo).le
            have h2 := mul_le_mul_of_nonneg_left hy.1 (mul_nonneg hI0 hT.le)
            linarith
          nlinarith [mul_pos hypos hT]
        · have hI0 : (I.hi : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hI)
          have hde : d = J.hi := ite_eq_right_iff.mpr fun h => absurd h hI; rw [hde]
          have hxr : x / y * (srTick : ℝ) ≤ 0 := by
            have : x ≤ 0 := by nlinarith [hx.2, hI0, hT]
            exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg this hypos.le) hT.le
          calc (x / y * (srTick : ℝ)) * (J.hi : ℝ)
              ≤ (x / y * (srTick : ℝ)) * (y * (srTick : ℝ)) := mul_le_mul_of_nonpos_left hy.2 hxr
            _ = (x * (srTick : ℝ)) * (srTick : ℝ) := hxy
            _ ≤ (I.hi : ℝ) * (srTick : ℝ) := mul_le_mul_of_nonneg_right hx.2 hT.le
      nlinarith
  · simp [hJ] at hdiv

lemma mem_sqrt {I K : SrIval} {x : ℝ} (hx : I.mem x)
    (hsq : sqrt I = some K) : 0 ≤ x ∧ K.mem (Real.sqrt x) := by
  unfold sqrt at hsq
  by_cases hcond : 0 ≤ I.lo ∧ I.lo ≤ I.hi
  · simp only [hcond, and_self, ↓reduceIte, Option.some.injEq] at hsq
    subst hsq
    have hx0 : 0 ≤ x := nonneg_of_lo_nonneg hx hcond.1
    have hT := srTick_real_pos
    have hIlo_eq : (I.lo.toNat : ℤ) = I.lo := Int.toNat_of_nonneg hcond.1
    have hIhi_eq : (I.hi.toNat : ℤ) = I.hi := Int.toNat_of_nonneg (hcond.1.trans hcond.2)
    have hsqx : (Real.sqrt x * (srTick : ℝ)) ^ 2 = (x * (srTick : ℝ)) * (srTick : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hx0]; ring
    refine ⟨hx0, ?_, ?_⟩
    · have hz : ((Nat.sqrt (I.lo.toNat * srTickNat) : ℤ) * (Nat.sqrt (I.lo.toNat * srTickNat) : ℤ)) ≤
          I.lo * srTick := by
        rw [← hIlo_eq, show srTick = (srTickNat : ℤ) from rfl]
        exact_mod_cast Nat.sqrt_le (I.lo.toNat * srTickNat)
      have hreal : ((Nat.sqrt (I.lo.toNat * srTickNat) : ℤ) : ℝ) ^ 2 ≤ (I.lo : ℝ) * (srTick : ℝ) := by
        rw [pow_two]; exact_mod_cast hz
      have hle : ((Nat.sqrt (I.lo.toNat * srTickNat) : ℤ) : ℝ) ^ 2 ≤
          (Real.sqrt x * (srTick : ℝ)) ^ 2 := by
        rw [hsqx]; exact hreal.trans (mul_le_mul_of_nonneg_right hx.1 hT.le)
      exact le_of_sq_le_sq hle (by positivity)
    · have hz : I.hi * srTick <
          ((Nat.sqrt (I.hi.toNat * srTickNat) + 1 : ℕ) : ℤ) *
          ((Nat.sqrt (I.hi.toNat * srTickNat) + 1 : ℕ) : ℤ) := by
        rw [← hIhi_eq, show srTick = (srTickNat : ℤ) from rfl]
        exact_mod_cast Nat.lt_succ_sqrt (I.hi.toNat * srTickNat)
      have hreal : (I.hi : ℝ) * (srTick : ℝ) <
          (((Nat.sqrt (I.hi.toNat * srTickNat) + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by
        rw [pow_two]; exact_mod_cast hz
      have hle : (Real.sqrt x * (srTick : ℝ)) ^ 2 ≤
          (((Nat.sqrt (I.hi.toNat * srTickNat) + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by
        rw [hsqx]; exact (mul_le_mul_of_nonneg_right hx.2 hT.le).trans hreal.le
      exact le_of_sq_le_sq hle (by positivity)
  · simp [hcond] at hsq

lemma mem_span_Icc {I J : SrIval} {a b x : ℝ} (ha : I.mem a) (hb : J.mem b)
    (hx : x ∈ Set.Icc a b) : (span I J).mem x := by
  have hT := srTick_real_pos
  simp only [mem, span, Int.cast_min, Int.cast_max]
  exact ⟨(min_le_left _ _).trans (ha.1.trans (mul_le_mul_of_nonneg_right hx.1 hT.le)),
    ((mul_le_mul_of_nonneg_right hx.2 hT.le).trans hb.2).trans (le_max_right _ _)⟩

lemma mem_lower {I : SrIval} : (lower I).mem I.loVal := by
  simp [mem, lower, loVal, div_mul_cancel₀ _ srTick_real_pos.ne']

lemma mem_upper {I : SrIval} : (upper I).mem I.hiVal := by
  simp [mem, upper, hiVal, div_mul_cancel₀ _ srTick_real_pos.ne']

lemma posMax2_nonneg (I J : SrIval) : 0 ≤ (posMax2 I J).loVal := by
  simp only [posMax2, loVal]
  exact div_nonneg (by exact_mod_cast le_max_left (0 : ℤ) (max I.hi J.hi)) srTick_real_pos.le

lemma posMax2_ge_left {I J : SrIval} {x : ℝ} (hx : I.mem x) : x ≤ (posMax2 I J).loVal := by
  unfold loVal; rw [le_div_iff₀ srTick_real_pos]
  exact hx.2.trans (by exact_mod_cast (le_max_left I.hi J.hi).trans (le_max_right (0 : ℤ) _))

lemma posMax2_ge_right {I J : SrIval} {y : ℝ} (hy : J.mem y) : y ≤ (posMax2 I J).loVal := by
  unfold loVal; rw [le_div_iff₀ srTick_real_pos]
  exact hy.2.trans (by exact_mod_cast (le_max_right I.hi J.hi).trans (le_max_right (0 : ℤ) _))

lemma posMax3_nonneg (I J K : SrIval) : 0 ≤ (posMax3 I J K).loVal := by
  simp only [posMax3, loVal]
  exact div_nonneg (by exact_mod_cast le_max_left (0 : ℤ) (max I.hi (max J.hi K.hi))) srTick_real_pos.le

lemma posMax3_ge_0 {I J K : SrIval} {x : ℝ} (hx : I.mem x) : x ≤ (posMax3 I J K).loVal := by
  unfold loVal; rw [le_div_iff₀ srTick_real_pos]
  exact hx.2.trans (by exact_mod_cast (le_max_left I.hi _).trans (le_max_right (0 : ℤ) _))

lemma posMax3_ge_1 {I J K : SrIval} {y : ℝ} (hy : J.mem y) : y ≤ (posMax3 I J K).loVal := by
  unfold loVal; rw [le_div_iff₀ srTick_real_pos]
  exact hy.2.trans (by exact_mod_cast ((le_max_left J.hi K.hi).trans (le_max_right I.hi _)).trans (le_max_right (0 : ℤ) _))

lemma posMax3_ge_2 {I J K : SrIval} {z : ℝ} (hz : K.mem z) : z ≤ (posMax3 I J K).loVal := by
  unfold loVal; rw [le_div_iff₀ srTick_real_pos]
  exact hz.2.trans (by exact_mod_cast ((le_max_right J.hi K.hi).trans (le_max_right I.hi _)).trans (le_max_right (0 : ℤ) _))

lemma minLo2_le_left {I J : SrIval} {x : ℝ} (hx : I.mem x) : (minLo2 I J).loVal ≤ x := by
  unfold loVal; rw [div_le_iff₀ srTick_real_pos]
  exact (show ((minLo2 I J).lo : ℝ) ≤ (I.lo : ℝ) by exact_mod_cast min_le_left I.lo J.lo).trans hx.1

lemma minLo2_le_right {I J : SrIval} {y : ℝ} (hy : J.mem y) : (minLo2 I J).loVal ≤ y := by
  unfold loVal; rw [div_le_iff₀ srTick_real_pos]
  exact (show ((minLo2 I J).lo : ℝ) ≤ (J.lo : ℝ) by exact_mod_cast min_le_right I.lo J.lo).trans hy.1

end SrIval

/-! ## Part 2: Homogeneous Ternary Forms (`SrForm`) & Simplex-Ratio Enclosures -/

abbrev SrForm := List (List ℤ)







/-! ### Exact midpoint bisection (`shift01`, `swap01`, `swap02`, `cyc`, `split01..split02`) -/





































/-! ### Nonnegativity & Convex-Combination Simplex-Ratio Enclosure -/













end Modular
end APSPResearch

end
end

section

@[expose] public section


/-! # Pascal minors in the integral fermion pairing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Matrix Finset

/-- Minor on increasing lists of occupied modes, extended by zero when the
lists have different cardinalities. -/
noncomputable def stateMinor (f : ℕ → ℕ → ℤ) (I J : Finset ℕ) : ℤ :=
  if h : J.card = I.card then
    (Matrix.of fun i j : Fin I.card ↦ f (I.orderEmbOfFin rfl i) (J.orderEmbOfFin h j)).det
  else 0

/-- Exterior minor of the lower-triangular Pascal matrix. -/
noncomputable def pascalMinor := stateMinor (fun i j ↦ (i.choose j : ℤ))

/-- Sign contributed by interleaving the fermions and differentiating the
first field of each contracted pair. -/
def pairingSign (I : Finset ℕ) : ℤ := (-1) ^ (I.card.choose 2 + ∑ i ∈ I, i)

/-- Integral coefficient of the fully contracted fermion fields. -/
noncomputable def pairing (I J : Finset ℕ) : ℤ :=
  pairingSign I * stateMinor (fun i j ↦ ((i+j).choose i : ℤ)) I J

/-- The scalar product of two truncated Pascal rows is the symmetric
binomial coefficient of their indices. -/
theorem pascal_gram_entry {N i j : ℕ} (hi : i < N) :
    (∑ k ∈ range N, (i.choose k : ℤ) * (j.choose k : ℤ)) = ((i + j).choose i : ℤ) := by
  have hN : (∑ k ∈ range N, i.choose k * j.choose k) =
      ∑ k ∈ range (i+1), i.choose k * j.choose k := by
    symm
    apply sum_subset_zero_on_sdiff (range_mono hi) <;> simp_all [Nat.choose_eq_zero_of_lt]
  exact_mod_cast hN.trans (by
    rw [Nat.add_comm i j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro k hk
    rw [Nat.choose_symm (mem_range_succ_iff.mp hk), mul_comm])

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


/-! # Ranks of matrices with two independent blocks -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Compat shim: `Submodule.prodEquiv` is not in our Mathlib pin. -/
def submoduleProdEquiv {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (p : Submodule R M) (q : Submodule R N) :
    (p.prod q) ≃ₗ[R] p × q where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The rank of a rectangular block diagonal matrix is the sum of its block ranks. -/
theorem rank_fromBlocks_diagonal {F I J I' J' : Type*} [Field F] [Fintype J] [Fintype J']
    (A : Matrix I J F) (B : Matrix I' J' F) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow I I' F F
  let d := LinearEquiv.sumArrowLequivProdArrow J J' F F
  have h : (Matrix.fromBlocks A 0 0 B).mulVecLin =
      e.symm.toLinearMap ∘ₗ (A.mulVecLin.prodMap B.mulVecLin) ∘ₗ d.toLinearMap := by
    apply LinearMap.ext
    intro x
    ext (i | i) <;> simp [Matrix.fromBlocks_mulVec, e, d] <;> rfl
  rw [Matrix.rank, h, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, LinearEquiv.finrank_map_eq, LinearMap.range_prodMap,
    (submoduleProdEquiv _ _).finrank_eq, Module.finrank_prod]
  rfl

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


/-! # Rank of a Kronecker product

In tensor product bases the image of a Kronecker product is the tensor
product of the images. Over a field, the natural inclusion of this tensor
product into the ambient space is injective.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Kronecker

/-- Matrix rank is multiplicative for Kronecker products over every field. -/
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]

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
# Removing an additive catalyst from strict comparison

A one-unit gain in an ordered semiring can be amplified while reusing its
additive catalyst. Bounding the resulting multiplicative catalyst by a natural
number gives a uniform comparison of all positive powers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S] [IsOrderedAddMonoid S] [IsOrderedMonoid S]

omit [IsOrderedMonoid S] in
private theorem reuse_additive_catalyst {a b w : S} (h : a + w ≤ b + w) (n : ℕ) :
    (n : S) * a + w ≤ n * b + w := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ((n + 1 : ℕ) : S) * a + w = a + (n * a + w) := by push_cast; ring
      _ ≤ a + (n * b + w) := add_le_add_right ih _
      _ = n * b + (a + w) := by ring
      _ ≤ n * b + (b + w) := add_le_add_right h _
      _ = ((n + 1 : ℕ) : S) * b + w := by push_cast; ring

/-- A strict additive gain yields a single natural overhead for every power. -/
theorem powerComparison_of_additiveGain
    (hzero : ∀ z : S, 0 ≤ z) (hbound : ∀ z : S, ∃ n : ℕ, z ≤ (n : S))
    {x y : S} (hy : 1 ≤ y) (gain : ∃ s w : S, 1 + s * x + w ≤ s * y + w) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  obtain ⟨s, w, hgain⟩ := gain
  obtain ⟨j, hj⟩ := hbound w
  let J : S := (j : S) + 1
  have hJ : 1 ≤ J := by
    simpa only [J, zero_add] using add_le_add_left (hzero (j : S)) 1
  have hw : w ≤ J * y := calc
    w ≤ (j : S) := hj
    _ ≤ J := by simpa only [J, add_zero] using add_le_add_right (hzero 1) (j : S)
    _ = J * 1 := (mul_one _).symm
    _ ≤ J * y := mul_le_mul_right hy J
  obtain ⟨r, hr⟩ := hbound (J * x)
  let t : S := r * s + J
  have ht : 1 ≤ t := hJ.trans (by
    simpa only [t, zero_add] using add_le_add_left (hzero ((r : S) * s)) J)
  have hxy : t * x ≤ t * y := calc
    t * x = r * s * x + J * x := by dsimp [t]; ring
    _ ≤ r * s * x + r := add_le_add_right hr _
    _ = r * (1 + s * x) + 0 := by ring
    _ ≤ r * (1 + s * x) + w := add_le_add_right (hzero w) _
    _ ≤ r * (s * y) + w := reuse_additive_catalyst hgain r
    _ ≤ r * (s * y) + J * y := add_le_add_right hw _
    _ = t * y := by dsimp [t]; ring
  have hpow (n : ℕ) : t * x ^ n ≤ t * y ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        t * x ^ (n + 1) = (t * x ^ n) * x := by rw [pow_succ, mul_assoc]
        _ ≤ (t * y ^ n) * x := mul_le_mul_left ih x
        _ = (t * x) * y ^ n := by ring
        _ ≤ (t * y) * y ^ n := mul_le_mul_left hxy _
        _ = t * y ^ (n + 1) := by ring
  obtain ⟨c, hc⟩ := hbound t
  refine ⟨c + 1, Nat.succ_pos _, fun n _ => ?_⟩
  calc
    x ^ n = 1 * x ^ n := (one_mul _).symm
    _ ≤ t * x ^ n := mul_le_mul_left ht _
    _ ≤ t * y ^ n := hpow n
    _ ≤ (c : S) * y ^ n := mul_le_mul_left hc _
    _ ≤ (c + 1) • y ^ n := by
      simpa only [succ_nsmul, nsmul_eq_mul, add_zero] using
        add_le_add_right (hzero (y ^ n)) ((c : S) * y ^ n)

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
# Adjoining a reversed tensor comparison

To separate `x` from `y`, impose the comparison `y ≤ x` and allow tensor
multipliers and a common direct summand. A compression of a positive natural
number in this enlarged preorder is a trade giving a scalar gain in the
original restriction order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S]

/-- Compare after trading a multiple of `x` on the left for a multiple of `y`
on the right, retaining an arbitrary common summand. -/
def TradeLE (x y a b : S) : Prop := ∃ s w : S, a + s * x + w ≤ b + s * y + w

theorem TradeLE.of_le {x y a b : S} (h : a ≤ b) : TradeLE x y a b :=
  ⟨0, 0, by simpa using h⟩

theorem TradeLE.reversed (x y : S) : TradeLE x y y x :=
  ⟨1, 0, by simp [add_comm]⟩

variable [IsOrderedAddMonoid S]

theorem TradeLE.trans {x y a b c : S} (h : TradeLE x y a b) (g : TradeLE x y b c) :
    TradeLE x y a c := by
  obtain ⟨s, w, hs⟩ := h
  obtain ⟨t, v, ht⟩ := g
  refine ⟨s + t, w + v, ?_⟩
  calc
    _ = (a + s*x + w) + (t*x + v) := by ring
    _ ≤ (b + s*y + w) + (t*x + v) := add_le_add_left hs _
    _ = (s*y + w) + (b + t*x + v) := by ring
    _ ≤ (s*y + w) + (c + t*y + v) := add_le_add_right ht _
    _ = _ := by ring

theorem TradeLE.add {x y a b c d : S} (h : TradeLE x y a b) (g : TradeLE x y c d) :
    TradeLE x y (a + c) (b + d) := by
  obtain ⟨s, w, hs⟩ := h
  obtain ⟨t, v, ht⟩ := g
  refine ⟨s + t, w + v, ?_⟩
  calc
    _ = (a + s*x + w) + (c + t*x + v) := by ring
    _ ≤ (b + s*y + w) + (d + t*y + v) := add_le_add hs ht
    _ = _ := by ring

variable [IsOrderedMonoid S]

omit [IsOrderedAddMonoid S] in
theorem TradeLE.mul_left {x y a b : S} (z : S) (h : TradeLE x y a b) :
    TradeLE x y (z*a) (z*b) := by
  obtain ⟨s, w, hs⟩ := h
  refine ⟨z*s, z*w, ?_⟩
  calc
    _ = z * (a + s*x + w) := by ring
    _ ≤ z * (b + s*y + w) := mul_le_mul_right hs z
    _ = _ := by ring

/-- The enlarged preorder is installed only while extracting a separating state. -/
@[instance_reducible] def tradePreorder (x y : S) : Preorder S where
  le := TradeLE x y
  lt a b := TradeLE x y a b ∧ ¬ TradeLE x y b a
  le_refl a := TradeLE.of_le (le_refl a)
  le_trans _ _ _ := TradeLE.trans

/-- A compression in the enlarged preorder pays for all tensor powers in the
original order. -/
theorem powerComparison_of_tradeCompression (hzero : ∀ a : S, 0 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) {x y : S} (hy : 1 ≤ y)
    {D : S} {m : ℕ} (hm : 0 < m) (h : TradeLE x y (D + m) D) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  obtain ⟨s, w, hs⟩ := h
  have hm' : (1 : S) ≤ (m : S) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simpa using add_le_add_left (hzero (n : S)) (1 : S)
  apply powerComparison_of_additiveGain hzero hbound hy
  refine ⟨s, D + w, ?_⟩
  calc
    _ ≤ (m : S) + s*x + (D+w) := add_le_add_left (add_le_add_left hm' _) _
    _ = D + m + s*x + w := by ring
    _ ≤ D + s*y + w := hs
    _ = _ := by ring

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


namespace OAI

/-! Fixed points of continuous maps on compact convex sets of real-valued functions. -/

namespace MatrixMultiplication.AuxiliarySeparation

open Set
open scoped BigOperators

private def weightSimplex (J : Type*) [Fintype J] : Set (J → ℝ) :=
  {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}

private theorem weightSimplex_convex (J : Type*) [Fintype J] :
    Convex ℝ (weightSimplex J) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro j
    exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
    simpa using hab

private theorem weightSimplex_compact (J : Type*) [Fintype J] :
    IsCompact (weightSimplex J) := by
  have hc : IsClosed (weightSimplex J) := by
    change IsClosed ({w : J → ℝ | ∀ j, 0 ≤ w j} ∩ {w | ∑ j, w j = 1})
    have hn : IsClosed {w : J → ℝ | ∀ j, 0 ≤ w j} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        (continuous_apply j : Continuous (fun w : J → ℝ => w j))
    exact hn.inter
      (isClosed_eq (continuous_finsetSum _ fun _ _ => continuous_apply _) continuous_const)
  apply isCompact_Icc.of_isClosed_subset hc
  intro w hw
  constructor
  · exact hw.1
  · intro j
    calc
      w j ≤ ∑ k, w k := Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ j)
      _ = 1 := hw.2

/-- A finite continuous system of barycentric weights gives an approximate fixed point.
The approximation is measured on any prescribed finite set of coordinates. -/
theorem exists_approximate_fixedPoint_of_weights
    {I J : Type*} [Fintype J] [Nonempty J]
    {K : Set (I → ℝ)} (hK : Convex ℝ K) (f : C(K, K))
    (a : J → K) (w : J → C(K, ℝ))
    (hw0 : ∀ j x, 0 ≤ w j x) (hw1 : ∀ x, ∑ j, w j x = 1)
    (s : Finset I) (ε : ℝ)
    (hclose : ∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| ≤ ε) :
    ∃ x : K, ∀ i ∈ s, |(f x).val i - x.val i| ≤ ε := by
  classical
  let D := weightSimplex J
  let b : D → K := fun v =>
    ⟨∑ j, v.val j • (a j).val,
      hK.sum_mem (fun j _ => v.property.1 j) v.property.2 (fun j _ => (a j).property)⟩
  have hb : Continuous b := by
    apply Continuous.subtype_mk
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_subtype_val).smul continuous_const
  let q : K → D := fun x => ⟨fun j => w j x, (fun j => hw0 j x), hw1 x⟩
  have hq : Continuous q := by
    exact (continuous_pi fun j => (w j).continuous).subtype_mk _
  let g : C(D, D) := ⟨fun v => q (f (b v)), hq.comp (f.continuous.comp hb)⟩
  have hDne : D.Nonempty := by
    let j₀ : J := Classical.choice inferInstance
    refine ⟨Pi.single j₀ 1, ?_, ?_⟩
    · intro j
      by_cases h : j = j₀ <;> simp [h]
    · simp
  obtain ⟨v, hv⟩ := brouwer_fixed_point D (weightSimplex_convex J)
    (weightSimplex_compact J) hDne g
  let x := b v
  have hwv (j : J) : w j (f x) = v.val j := congrArg (fun t : D => t.val j) hv
  refine ⟨x, fun i hi => ?_⟩
  have hx : x.val i - (f x).val i = ∑ j, v.val j * ((a j).val i - (f x).val i) := by
    change (∑ j, v.val j • (a j).val) i - (f x).val i = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, v.property.2, one_mul]
  rw [abs_sub_comm, hx]
  calc
    |∑ j, v.val j * ((a j).val i - (f x).val i)|
        ≤ ∑ j, |v.val j * ((a j).val i - (f x).val i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, v.val j * |(a j).val i - (f x).val i| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul, abs_of_nonneg (v.property.1 j)]
    _ ≤ ∑ j, v.val j * ε := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : v.val j = 0
      · simp [hj]
      · exact mul_le_mul_of_nonneg_left
          (hclose (f x) j (by rwa [hwv]) i hi) (v.property.1 j)
    _ = ε := by rw [← Finset.sum_mul, v.property.2, one_mul]

theorem exists_finite_partition_weights {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (s : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ a : Fin n → K, ∃ w : Fin n → C(K, ℝ),
      (∀ x j, 0 ≤ w j x) ∧ (∀ x, ∑ j, w j x = 1) ∧
      (∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| < ε) := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U : K → Set K := fun a => {x | ∀ i ∈ s, |a.val i - x.val i| < ε}
  have hUo : ∀ a, IsOpen (U a) := by
    intro a
    have hUa : U a = ⋂ i ∈ s, {x : K | |a.val i - x.val i| < ε} := by
      ext x
      simp [U]
    rw [hUa]
    apply isOpen_biInter_finset
    intro i hi
    exact isOpen_lt (continuous_const.sub ((continuous_apply i).comp continuous_subtype_val)).abs continuous_const
  have hUc : (univ : Set K) ⊆ ⋃ a, U a := by
    intro x hx
    refine mem_iUnion.mpr ⟨x, ?_⟩
    intro i hi
    simpa using hε
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo hUc
  have htc : (univ : Set K) ⊆ ⋃ a : t, U a.val := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hat, hax⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨⟨a, hat⟩, hax⟩
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun a : t => U a.val) (fun a => hUo a.val) htc
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, (fun j => (e j).val), (fun j => w (e j)), ?_, ?_, ?_⟩
  · intro x j
    exact w.nonneg (e j) x
  · intro x
    change ∑ j, w (e j) x = 1
    calc
      ∑ j, w (e j) x = ∑ a : t, w a x := e.sum_comp (fun a => w a x)
      _ = 1 := by simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_univ x)
  · intro x j hj i hi
    exact hw (e j) (subset_closure hj) i hi


theorem exists_finite_partition_weights_nonempty {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (hne : K.Nonempty) (s : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : Fin n → K, ∃ w : Fin n → C(K, ℝ),
      (∀ x j, 0 ≤ w j x) ∧ (∀ x, ∑ j, w j x = 1) ∧
      (∀ x j, w j x ≠ 0 → ∀ i ∈ s, |(a j).val i - x.val i| < ε) := by
  obtain ⟨n, a, w, hw0, hw1, hwa⟩ := exists_finite_partition_weights hK s hε
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    obtain ⟨x, hx⟩ := hne
    simpa using hw1 ⟨x, hx⟩
  exact ⟨n, hn, a, w, hw0, hw1, hwa⟩

theorem compact_approx_limit {I : Type*} {K : Set (I → ℝ)}
    (hK : IsCompact K) (_hne : K.Nonempty) (f : K → (I → ℝ)) (hf : Continuous f)
    (happrox : ∀ s : Finset I, ∀ ε : ℝ, 0 < ε →
      ∃ x : K, ∀ i ∈ s, |f x i - x.val i| ≤ ε) :
    ∃ x : K, f x = x.val := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let C : (I × {ε : ℝ // 0 < ε}) → Set K :=
    fun p => {x | |f x p.1 - x.val p.1| ≤ p.2.val}
  have hclosed (p : I × {ε : ℝ // 0 < ε}) : IsClosed (C p) := by
    exact isClosed_le
      (((continuous_apply p.1).comp hf).sub
        ((continuous_apply p.1).comp continuous_subtype_val)).abs continuous_const
  have hfinite (s : Finset (I × {ε : ℝ // 0 < ε})) :
      (⋂ p ∈ s, C p).Nonempty := by
    let es : Finset ℝ := insert 1 (s.image fun p => p.2.val)
    have hes : es.Nonempty := ⟨1, by simp [es]⟩
    have he : 0 < es.min' hes := by
      rw [Finset.lt_min'_iff]
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · norm_num
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
        exact p.2.property
    obtain ⟨x, hx⟩ := happrox (s.image Prod.fst) (es.min' hes) he
    refine ⟨x, ?_⟩
    simp only [Set.mem_iInter]
    intro p hp
    exact (hx p.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)).trans
      (Finset.min'_le es p.2.val (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  refine ⟨x, funext fun i => ?_⟩
  have hzero : |f x i - x.val i| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    simpa only [C, Set.mem_ofPred_eq, zero_add] using
      (Set.mem_iInter.mp hx (i, ⟨ε, hε⟩))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))


/-- Schauder--Tychonoff for an arbitrary product of real lines. Compactness of the
set, rather than finite dimensionality of the ambient space, is the hypothesis. -/
theorem compact_convex_fixedPoint {I : Type*} {K : Set (I → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (f : C(K, K)) : ∃ x : K, f x = x := by
  have happrox : ∀ s : Finset I, ∀ ε : ℝ, 0 < ε →
      ∃ x : K, ∀ i ∈ s, |(f x).val i - x.val i| ≤ ε := by
    intro s ε hε
    obtain ⟨n, hn, a, w, hw0, hw1, hwa⟩ :=
      exists_finite_partition_weights_nonempty hKcompact hKne s hε
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact exists_approximate_fixedPoint_of_weights hKconvex f a w
      (fun j x => hw0 x j) hw1 s ε
      (fun x j hj i hi => (hwa x j hj i hi).le)
  obtain ⟨x, hx⟩ := compact_approx_limit hKcompact hKne
    (fun x => (f x).val) (continuous_subtype_val.comp f.continuous) happrox
  exact ⟨x, Subtype.ext hx⟩

/-- An unbundled form of the product-space fixed-point theorem. -/
theorem compact_convex_fixedPoint_of_continuous {I : Type*} {K : Set (I → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (f : K → K) (hf : Continuous f) : ∃ x : K, f x = x :=
  compact_convex_fixedPoint hKcompact hKconvex hKne ⟨f, hf⟩

end MatrixMultiplication.AuxiliarySeparation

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


namespace OAI

/-!
# Compact convex spaces of normalized additive states

These are the closed linear constraints in Appendix A. The nonemptiness of
this state space, and its instantiation by the tensor restriction semiring,
are separate statements.
-/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S] [Preorder S]

/-- Additive restriction-monotone states with a fixed detector inequality. -/
def normalizedStates (R : S → ℝ) (d : S) (k : ℝ) : Set (S → ℝ) :=
  {f | (∀ x, 0 ≤ f x ∧ f x ≤ R x) ∧ f 1 = 1 ∧
    (∀ x y, f (x + y) = f x + f y) ∧
    (∀ x y, x ≤ y → f x ≤ f y) ∧
    (∀ x, k * f x ≤ f (d * x))}

theorem normalizedStates_isClosed (R : S → ℝ) (d : S) (k : ℝ) :
    IsClosed (normalizedStates R d k) := by
  unfold normalizedStates
  have hb : IsClosed {f : S → ℝ | ∀ x, 0 ≤ f x ∧ f x ≤ R x} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro x
    exact (isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_le (continuous_apply x) continuous_const)
  have hn : IsClosed {f : S → ℝ | f 1 = 1} :=
    isClosed_eq (continuous_apply 1) continuous_const
  have ha : IsClosed {f : S → ℝ | ∀ x y, f (x + y) = f x + f y} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply (x + y))
        ((continuous_apply x).add (continuous_apply y))
  have hm : IsClosed {f : S → ℝ | ∀ x y, x ≤ y → f x ≤ f y} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_le (continuous_apply x) (continuous_apply y)
  have hd : IsClosed {f : S → ℝ | ∀ x, k * f x ≤ f (d * x)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_le (continuous_const.mul (continuous_apply x)) (continuous_apply (d * x))
  exact hb.inter (hn.inter (ha.inter (hm.inter hd)))

theorem normalizedStates_isCompact (R : S → ℝ) (d : S) (k : ℝ) :
    IsCompact (normalizedStates R d k) := by
  apply (isCompact_univ_pi (fun x => isCompact_Icc (a := (0 : ℝ)) (b := R x))).of_isClosed_subset
    (normalizedStates_isClosed R d k)
  intro f hf x _
  exact hf.1 x

theorem normalizedStates_convex (R : S → ℝ) (d : S) (k : ℝ) :
    Convex ℝ (normalizedStates R d k) := by
  intro f hf g hg a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change 0 ≤ a * f x + b * g x ∧ a * f x + b * g x ≤ R x
    constructor
    · exact add_nonneg (mul_nonneg ha (hf.1 x).1) (mul_nonneg hb (hg.1 x).1)
    · calc
        a * f x + b * g x ≤ a * R x + b * R x :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.1 x).2 ha)
            (mul_le_mul_of_nonneg_left (hg.1 x).2 hb)
        _ = R x := by rw [← add_mul, hab, one_mul]
  · change a * f 1 + b * g 1 = 1
    rw [hf.2.1, hg.2.1, mul_one, mul_one, hab]
  · intro x y
    change a * f (x + y) + b * g (x + y) =
      (a * f x + b * g x) + (a * f y + b * g y)
    rw [hf.2.2.1, hg.2.2.1]
    ring
  · intro x y hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.1 x y hxy) ha)
      (mul_le_mul_of_nonneg_left (hg.2.2.2.1 x y hxy) hb)
  · intro x
    change k * (a * f x + b * g x) ≤ a * f (d * x) + b * g (d * x)
    calc
      k * (a * f x + b * g x) = a * (k * f x) + b * (k * g x) := by ring
      _ ≤ a * f (d * x) + b * g (d * x) :=
        add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.2 x) ha)
          (mul_le_mul_of_nonneg_left (hg.2.2.2.2 x) hb)

theorem state_zero {R : S → ℝ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates R d k) : f 0 = 0 := by
  have h := hf.2.2.1 0 0
  rw [zero_add] at h
  linarith

theorem state_nat_mul {R : S → ℝ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates R d k) (n : ℕ) (x : S) :
    f ((n : S) * x) = (n : ℝ) * f x := by
  induction n with
  | zero => simp [state_zero hf]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hf.2.2.1, ih]
    push_cast
    ring

theorem state_one_le {R : S → ℝ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates R d k) {z : S} (hz : 1 ≤ z) : 1 ≤ f z := by
  simpa only [hf.2.1] using hf.2.2.2.1 1 z hz

/-- Translation followed by normalization preserves every state constraint.
The two order hypotheses are exactly those supplied by tensor multiplication
and the finite rank bound in the restriction semiring. -/
theorem state_rescale {R : S → ℕ} {d : S} {k : ℝ} {f : S → ℝ}
    (hf : f ∈ normalizedStates (fun x => (R x : ℝ)) d k) (z : S)
    (hz : 1 ≤ z)
    (hmulmono : ∀ x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ x : S, z * x ≤ (R x : S) * z) :
    (fun x => f (z * x) / f z) ∈ normalizedStates (fun x => (R x : ℝ)) d k := by
  have hfz : 0 < f z := lt_of_lt_of_le zero_lt_one (state_one_le hf hz)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨div_nonneg (hf.1 (z * x)).1 hfz.le, ?_⟩
    apply (div_le_iff₀ hfz).mpr
    have h := hf.2.2.2.1 (z * x) ((R x : S) * z) (hdom x)
    simpa only [state_nat_mul hf] using h
  · simp [mul_one, ne_of_gt hfz]
  · intro x y
    change f (z * (x + y)) / f z = f (z * x) / f z + f (z * y) / f z
    rw [mul_add, hf.2.2.1, add_div]
  · intro x y hxy
    exact div_le_div_of_nonneg_right (hf.2.2.2.1 _ _ (hmulmono x y hxy)) hfz.le
  · intro x
    have h := hf.2.2.2.2 (z * x)
    have hc : d * (z * x) = z * (d * x) := by ring
    rw [hc] at h
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h hfz.le

end MatrixMultiplication.AuxiliarySeparation

end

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


namespace OAI

/-! Multiplicative states obtained by normalizing translates of additive states. -/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S]

/-- Translate a state by multiplication, then normalize at the unit. -/
def normalizedTranslate (z : S) (f : S → ℝ) : S → ℝ :=
  fun x => f (z * x) / f z

theorem normalizedTranslate_continuousOn {K : Set (S → ℝ)} (z : S)
    (hz : ∀ f ∈ K, f z ≠ 0) :
    Continuous (fun f : K => normalizedTranslate z f.val) := by
  apply continuous_pi
  intro x
  exact ((continuous_apply (z * x)).comp continuous_subtype_val).div
    ((continuous_apply z).comp continuous_subtype_val) (fun f => hz f.val f.property)

def frozenConstraint (z : S) (c : ℝ) : Set (S → ℝ) :=
  {f | ∀ x, f (z * x) = c * f x}

def frozenSlice (C : Set (S → ℝ)) (z : S) (c : ℝ) : Set (S → ℝ) :=
  C ∩ frozenConstraint z c

theorem frozenConstraint_isClosed (z : S) (c : ℝ) :
    IsClosed (frozenConstraint z c) := by
  unfold frozenConstraint
  simp only [ofPred_forall]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_apply (z * x)) (continuous_const.mul (continuous_apply x))


theorem frozenSlice_isCompact {C : Set (S → ℝ)} (hC : IsCompact C) (z : S) (c : ℝ) :
    IsCompact (frozenSlice C z c) :=
  hC.inter_right (frozenConstraint_isClosed z c)

theorem frozenConstraint_convex (z : S) (c : ℝ) :
    Convex ℝ (frozenConstraint z c) := by
  intro f hf g hg a b _ _ _ x
  change a * f (z * x) + b * g (z * x) = c * (a * f x + b * g x)
  rw [hf x, hg x]
  ring

theorem frozenSlice_convex {C : Set (S → ℝ)} (hC : Convex ℝ C) (z : S) (c : ℝ) :
    Convex ℝ (frozenSlice C z c) :=
  hC.inter (frozenConstraint_convex z c)

theorem normalizedTranslate_mem_frozenConstraint {z w : S} {c : ℝ} {f : S → ℝ}
    (hf : f ∈ frozenConstraint z c) :
    normalizedTranslate w f ∈ frozenConstraint z c := by
  intro x
  change f (w * (z * x)) / f w = c * (f (w * x) / f w)
  rw [show w * (z * x) = z * (w * x) by ac_rfl, hf (w * x)]
  ring

theorem frozenSlice_mapsTo_normalizedTranslate {C : Set (S → ℝ)} {z w : S} {c : ℝ}
    (hC : MapsTo (normalizedTranslate w) C C) :
    MapsTo (normalizedTranslate w) (frozenSlice C z c) (frozenSlice C z c) := by
  intro f hf
  exact ⟨hC hf.1, normalizedTranslate_mem_frozenConstraint hf.2⟩

theorem frozenConstraint_value {z : S} {c : ℝ} {f : S → ℝ}
    (hf : f ∈ frozenConstraint z c) (hf1 : f 1 = 1) : f z = c := by
  simpa only [mul_one, hf1] using hf 1


theorem normalizedTranslate_eq_mem_frozenConstraint {z : S} {f : S → ℝ}
    (hfz : f z ≠ 0) (hf : normalizedTranslate z f = f) :
    f ∈ frozenConstraint z (f z) := by
  intro x
  have hx : f (z * x) / f z = f x := congrFun hf x
  exact (div_eq_iff hfz).mp hx |>.trans (mul_comm _ _)

theorem normalizedTranslate_eq_nonzero {z : S} {f : S → ℝ}
    (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) : f z ≠ 0 := by
  intro hfz
  have hx := congrFun hf 1
  simp [normalizedTranslate, hfz, hf1] at hx

theorem normalizedTranslate_eq_mem_frozenConstraint_of_normalized {z : S} {f : S → ℝ}
    (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) :
    f ∈ frozenConstraint z (f z) :=
  normalizedTranslate_eq_mem_frozenConstraint (normalizedTranslate_eq_nonzero hf1 hf) hf

theorem normalizedTranslate_eq_mem_frozenSlice {C : Set (S → ℝ)} {z : S} {f : S → ℝ}
    (hfC : f ∈ C) (hf1 : f 1 = 1) (hf : normalizedTranslate z f = f) :
    f ∈ frozenSlice C z (f z) :=
  ⟨hfC, normalizedTranslate_eq_mem_frozenConstraint_of_normalized hf1 hf⟩

/-- Every finite collection of multiplication identities holds throughout a
nonempty compact convex subset that remains invariant under all translates. -/
theorem exists_finite_multiplicative_slice {K : Set (S → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (hKnorm : ∀ f ∈ K, f 1 = 1)
    (hKnonzero : ∀ f ∈ K, ∀ z : S, z ≠ 0 → f z ≠ 0)
    (hKmap : ∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) K K)
    (t : Finset {z : S // z ≠ 0}) :
    ∃ C : Set (S → ℝ), C ⊆ K ∧ C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) C C) ∧
      ∀ f ∈ C, ∀ z ∈ t, ∀ x, f (z.val * x) = f z.val * f x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      exact ⟨K, Subset.rfl, hKne, hKcompact, hKconvex, hKmap, by simp⟩
  | @insert z t hzt ih =>
      obtain ⟨C, hCK, hCne, hCcompact, hCconvex, hCmap, hCt⟩ := ih
      let P : C → C := fun f =>
        ⟨normalizedTranslate z.val f.val, hCmap z.val z.property f.property⟩
      have hP : Continuous P := by
        apply Continuous.subtype_mk
        exact normalizedTranslate_continuousOn z.val
          (fun f hf => hKnonzero f (hCK hf) z.val z.property)
      obtain ⟨g, hg⟩ := compact_convex_fixedPoint_of_continuous
        hCcompact hCconvex hCne P hP
      have hg' : normalizedTranslate z.val g.val = g.val := congrArg Subtype.val hg
      let c : ℝ := g.val z.val
      let D := frozenSlice C z.val c
      have hDC : D ⊆ C := fun _ hf => hf.1
      have hDK : D ⊆ K := hDC.trans hCK
      refine ⟨D, hDK, ?_, frozenSlice_isCompact hCcompact z.val c,
        frozenSlice_convex hCconvex z.val c, ?_, ?_⟩
      · exact ⟨g.val, normalizedTranslate_eq_mem_frozenSlice g.property
          (hKnorm g.val (hCK g.property)) hg'⟩
      · intro w hw
        exact frozenSlice_mapsTo_normalizedTranslate (hCmap w hw)
      · intro f hf w hw x
        rcases Finset.mem_insert.mp hw with rfl | hwt
        · have hfc : f w.val = c := frozenConstraint_value hf.2 (hKnorm f (hDK hf))
          rw [hfc]
          exact hf.2 x
        · exact hCt f (hDC hf) w hwt x

/-- A compact convex normalized state space invariant under multiplication
translates contains a multiplicative state. Frozen eigenvalue slices preserve
convexity at each finite fixed-point step. -/
theorem exists_multiplicative_of_invariant_states {K : Set (S → ℝ)}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) (hKne : K.Nonempty)
    (hKnorm : ∀ f ∈ K, f 1 = 1) (hKzero : ∀ f ∈ K, f 0 = 0)
    (hKnonzero : ∀ f ∈ K, ∀ z : S, z ≠ 0 → f z ≠ 0)
    (hKmap : ∀ z : S, z ≠ 0 → MapsTo (normalizedTranslate z) K K) :
    ∃ f ∈ K, ∀ x y, f (x * y) = f x * f y := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKcompact
  let F : {z : S // z ≠ 0} → Set K :=
    fun z => {f | ∀ x, f.val (z.val * x) = f.val z.val * f.val x}
  have hFclosed (z : {z : S // z ≠ 0}) : IsClosed (F z) := by
    change IsClosed {f : K | ∀ x, f.val (z.val * x) = f.val z.val * f.val x}
    simp only [ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_eq ((continuous_apply (z.val * x)).comp continuous_subtype_val)
        (((continuous_apply z.val).comp continuous_subtype_val).mul
          ((continuous_apply x).comp continuous_subtype_val))
  have hFfinite (t : Finset {z : S // z ≠ 0}) : (⋂ z ∈ t, F z).Nonempty := by
    obtain ⟨C, hCK, hCne, _, _, _, hCt⟩ := exists_finite_multiplicative_slice
      hKcompact hKconvex hKne hKnorm hKnonzero hKmap t
    obtain ⟨f, hf⟩ := hCne
    refine ⟨⟨f, hCK hf⟩, ?_⟩
    simp only [mem_iInter]
    intro z hz
    exact hCt f hf z hz
  obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty hFclosed hFfinite
  refine ⟨f.val, f.property, fun x y => ?_⟩
  by_cases hx : x = 0
  · simp [hx, hKzero f.val f.property]
  · exact mem_iInter.mp hf ⟨x, hx⟩ y

/-- Appendix A.2 for a ranked restriction semiring: once the preliminary
normalized state set is nonempty, it contains a multiplicative state. -/
theorem normalizedStates_exists_multiplicative [Preorder S]
    (R : S → ℕ) (d : S) (k : ℝ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmulmono : ∀ z x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ z x : S, z * x ≤ (R x : S) * z)
    (hne : (normalizedStates (fun x => (R x : ℝ)) d k).Nonempty) :
    ∃ f ∈ normalizedStates (fun x => (R x : ℝ)) d k,
      ∀ x y, f (x * y) = f x * f y := by
  apply exists_multiplicative_of_invariant_states
    (normalizedStates_isCompact _ d k) (normalizedStates_convex _ d k) hne
  · exact fun _ hf => hf.2.1
  · exact fun _ hf => state_zero hf
  · intro f hf z hz
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (state_one_le hf (hunit z hz)))
  · intro z hz f hf
    exact state_rescale hf z (hunit z hz) (hmulmono z) (hdom z)

/-- The multiplicative state as a normalized monotone semiring homomorphism,
with the original rank bounds and detector inequality preserved. -/
theorem exists_monotone_semiringHom_of_normalizedStates [Preorder S]
    (R : S → ℕ) (d : S) (k : ℝ)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hmulmono : ∀ z x y : S, x ≤ y → z * x ≤ z * y)
    (hdom : ∀ z x : S, z * x ≤ (R x : S) * z)
    (hne : (normalizedStates (fun x => (R x : ℝ)) d k).Nonempty) :
    ∃ χ : S →+* ℝ, Monotone χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ R x) ∧ k ≤ χ d := by
  obtain ⟨f, hf, hfmul⟩ :=
    normalizedStates_exists_multiplicative R d k hunit hmulmono hdom hne
  let χ : S →+* ℝ :=
    { toFun := f
      map_zero' := state_zero hf
      map_one' := hf.2.1
      map_add' := hf.2.2.1
      map_mul' := hfmul }
  refine ⟨χ, ?_, hf.1, ?_⟩
  · intro x y hxy
    exact hf.2.2.2.1 x y hxy
  · simpa only [χ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      mul_one, hf.2.1] using hf.2.2.2.2 1

end MatrixMultiplication.AuxiliarySeparation

end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-!
# Descent of rational linear systems

A rational linear system which has a real solution also has a rational solution.
The proof applies a rational-linear projection from the reals onto the rationals.
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- A rational-linear functional on the reals taking `1` to `1`. -/
theorem exists_ratLinear_one :
    ∃ p : ℝ →ₗ[ℚ] ℚ, p 1 = 1 :=
  Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)

/-- A rational-linear projection from the reals to the rationals. -/
theorem exists_ratLinear_retraction :
    ∃ p : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, p (q : ℝ) = q := by
  obtain ⟨p, hp⟩ := exists_ratLinear_one
  refine ⟨p, fun q ↦ ?_⟩
  have h := p.map_smul q (1 : ℝ)
  simpa [hp] using h


end MatrixMultiplication.AuxiliarySeparation

end OAI

end
end

section

@[expose] public section


namespace OAI

/-!
# Clearing denominators in nonnegative rational families
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- Every natural multiple of a denominator clears its nonnegative rational. -/
theorem exists_nat_eq_mul_rat_of_den_dvd {q : ℚ} (hq : 0 ≤ q)
    {D : ℕ} (hD : q.den ∣ D) :
    ∃ c : ℕ, (D : ℚ) * q = (c : ℚ) := by
  obtain ⟨k, rfl⟩ := hD
  refine ⟨k * q.num.toNat, ?_⟩
  have hnum : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  push_cast
  rw [hnum]
  calc
    (q.den : ℚ) * k * q = k * ((q.den : ℚ) * q) := by ring
    _ = k * (q.num : ℚ) := by rw [Rat.den_mul_eq_num]

/-- A finite nonnegative rational family has a common positive denominator
which turns every coefficient into a natural number. -/
theorem exists_nat_mul_eq_nat {I : Type*} [Fintype I]
    (q : I → ℚ) (hq : ∀ i, 0 ≤ q i) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ, ∀ i, (D : ℚ) * q i = (c i : ℚ) := by
  classical
  let D : ℕ := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (q i).den_pos
  have hc : ∀ i, ∃ c : ℕ, (D : ℚ) * q i = (c : ℚ) := by
    intro i
    exact exists_nat_eq_mul_rat_of_den_dvd (hq i)
      (Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ i))
  choose c hc using hc
  exact ⟨D, hD, c, hc⟩

end MatrixMultiplication.AuxiliarySeparation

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


namespace OAI

/-!+# Rational nonnegative certificates

Finite rational linear systems with a nonnegative real solution have a
nonnegative rational solution. Affinely independent convex representations
allow a rational-linear projection to preserve the coefficients exactly.
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- Coordinatewise inclusion of rational vectors into real vectors. -/
def rationalVectorCast {J : Type*} (v : J → ℚ) : J → ℝ := fun j ↦ v j

@[simp] theorem rationalVectorCast_apply {J : Type*} (v : J → ℚ) (j : J) :
    rationalVectorCast v j = (v j : ℝ) := rfl

/-- In an affinely independent rational family, the coefficients of a real
convex representation of a rational point are rational. -/
theorem exists_rat_convex_weights_of_affineIndependent
    {I J : Type*} [Fintype I] (v : I → J → ℚ) (b : J → ℚ)
    (w : I → ℝ)
    (hpos : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (heq : ∑ i, w i • rationalVectorCast (v i) = rationalVectorCast b)
    (hind : AffineIndependent ℝ (fun i ↦ rationalVectorCast (v i))) :
    ∃ q : I → ℚ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      ∑ i, q i • v i = b := by
  classical
  obtain ⟨p, hp⟩ := exists_ratLinear_retraction
  have hpone : p 1 = 1 := by simpa using hp 1
  let q : I → ℚ := fun i ↦ p (w i)
  have hqsum : ∑ i, q i = 1 := by
    simpa only [q, map_sum, hpone] using congrArg p hsum
  have hqeq : ∑ i, q i • v i = b := by
    funext j
    have hj := congrFun heq j
    simp only [Finset.sum_apply, Pi.smul_apply, rationalVectorCast_apply,
      smul_eq_mul] at hj
    have hj' := congrArg p hj
    simp only [map_sum, hp] at hj'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    convert hj' using 1
    apply Finset.sum_congr rfl
    intro i _
    have hm := p.map_smul (v i j) (w i)
    simpa only [q, Rat.smul_def, smul_eq_mul, mul_comm] using hm.symm
  have hqsumReal : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hqsum
  have hqeqReal :
      ∑ i, (q i : ℝ) • rationalVectorCast (v i) = rationalVectorCast b := by
    funext j
    have hj := congrFun hqeq j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    simpa only [Finset.sum_apply, Pi.smul_apply, rationalVectorCast_apply,
      smul_eq_mul] using (show (∑ i, (q i : ℝ) * (v i j : ℝ)) = (b j : ℝ) by
        exact_mod_cast hj)
  have hqw : ∀ i, (q i : ℝ) = w i := by
    intro i
    exact hind.eq_of_sum_eq_sum (s := Finset.univ)
      (hqsumReal.trans hsum.symm) (hqeqReal.trans heq.symm) i (Finset.mem_univ i)
  refine ⟨q, ?_, hqsum, hqeq⟩
  intro i
  exact_mod_cast (hqw i ▸ hpos i : 0 ≤ (q i : ℝ))

/-- Taking the convex hull of rational vectors in real space does not create
new rational points. -/
theorem rationalVectorCast_mem_convexHull_descend
    {J : Type*} {s : Set (J → ℚ)} {b : J → ℚ}
    (h : rationalVectorCast b ∈ convexHull ℝ (rationalVectorCast '' s)) :
    b ∈ convexHull ℚ s := by
  classical
  obtain ⟨I, hI, z, w, hz, hind, hpos, hsum, heq⟩ :=
    eq_pos_convex_span_of_mem_convexHull h
  let : Fintype I := hI
  have hv : ∀ i, ∃ v ∈ s, rationalVectorCast v = z i := by
    intro i
    exact hz (Set.mem_range_self i)
  choose v hv hvc using hv
  obtain ⟨q, hqpos, hqsum, hqeq⟩ :=
    exists_rat_convex_weights_of_affineIndependent v b w (fun i ↦ (hpos i).le)
      hsum (by simpa only [hvc] using heq) (by simpa only [hvc] using hind)
  exact mem_convexHull_of_exists_fintype q v hqpos hqsum hv hqeq

/-- A rational point in the real cone generated by a finite rational family
already lies in the rational cone generated by that family. -/
theorem mem_rationalCone_of_nonneg_real_solution
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (x : I → ℝ) (hxpos : ∀ i, 0 ≤ x i)
    (hxeq : ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    b ∈ PointedCone.hull ℚ (Set.range A) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ i, x i)
  have hNpos : (0 : ℝ) < N :=
    (Finset.sum_nonneg fun i _ ↦ hxpos i).trans_lt hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hNrat : (N : ℚ) ≠ 0 := by exact_mod_cast hNne
  let scaled : J → ℚ := fun j ↦ b j / N
  let v : Option I → J → ℚ := fun i ↦ match i with
    | none => 0
    | some i => A i
  let w : Option I → ℝ := fun i ↦ match i with
    | none => 1 - (∑ i, x i) / N
    | some i => x i / N
  have hwpos : ∀ i, 0 ≤ w i := by
    intro i
    cases i with
    | none =>
      change 0 ≤ 1 - (∑ i, x i) / N
      exact sub_nonneg.mpr ((div_le_one hNpos).2 hN.le)
    | some i => exact div_nonneg (hxpos i) hNpos.le
  have hwsum : ∑ i, w i = 1 := by
    simp only [Fintype.sum_option, w, ← Finset.sum_div]
    ring
  have hweq : ∑ i, w i • rationalVectorCast (v i) = rationalVectorCast scaled := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_option, w, v, rationalVectorCast_apply, Pi.zero_apply,
      Rat.cast_zero, mul_zero, zero_add, scaled, Rat.cast_div, Rat.cast_natCast]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, hxeq]
  let s : Set (J → ℚ) := insert 0 (Set.range A)
  have hv : ∀ i, rationalVectorCast (v i) ∈ rationalVectorCast '' s := by
    intro i
    refine ⟨v i, ?_, rfl⟩
    cases i with
    | none => exact Set.mem_insert 0 _
    | some i => exact Set.mem_insert_of_mem 0 (Set.mem_range_self i)
  have hcReal : rationalVectorCast scaled ∈
      convexHull ℝ (rationalVectorCast '' s) :=
    mem_convexHull_of_exists_fintype w (fun i ↦ rationalVectorCast (v i))
      hwpos hwsum hv hweq
  have hcRat : scaled ∈ convexHull ℚ s :=
    rationalVectorCast_mem_convexHull_descend hcReal
  have hs : s ⊆ PointedCone.hull ℚ (Set.range A) := by
    intro a ha
    rcases ha with rfl | ha
    · exact Submodule.zero_mem _
    · exact PointedCone.subset_hull ha
  have hscaled : scaled ∈ PointedCone.hull ℚ (Set.range A) :=
    convexHull_min hs (PointedCone.convex _) hcRat
  have hscale : (N : ℚ) • scaled = b := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, scaled]
    field_simp
  rw [← hscale]
  exact PointedCone.smul_mem _ (Nat.cast_nonneg N) hscaled

/-- Nonnegative solvability of a finite rational linear system descends from
real coefficients to rational coefficients. The equation index type may be
infinite. -/
theorem exists_nonneg_rat_solution_of_real
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ q : I → ℚ, (∀ i, 0 ≤ q i) ∧ ∀ j, ∑ i, q i * A i j = b j := by
  obtain ⟨x, hxpos, hxeq⟩ := h
  have hb := mem_rationalCone_of_nonneg_real_solution A b x hxpos hxeq
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun {c : ℚ // 0 ≤ c}).1 hb
  refine ⟨fun i ↦ (q i : ℚ), fun i ↦ (q i).property, ?_⟩
  intro j
  have hj := congrFun hq j
  simpa only [Finset.sum_apply, Pi.smul_apply, ← Nonneg.coe_smul, smul_eq_mul] using hj

/-- Clearing denominators turns a nonnegative real solution of a rational
system into a positive integer multiple with natural coefficients. -/
theorem exists_nat_scaled_solution_of_nonneg_real
    {I J : Type*} [Fintype I] (A : I → J → ℚ) (b : J → ℚ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℚ) * A i j = (D : ℚ) * b j := by
  obtain ⟨q, hqpos, hqeq⟩ := exists_nonneg_rat_solution_of_real A b h
  obtain ⟨D, hDpos, c, hc⟩ := exists_nat_mul_eq_nat q hqpos
  refine ⟨D, hDpos, c, fun j ↦ ?_⟩
  calc
    ∑ i, (c i : ℚ) * A i j = ∑ i, ((D : ℚ) * q i) * A i j := by simp only [hc]
    _ = (D : ℚ) * ∑ i, q i * A i j := by rw [Finset.mul_sum]; simp only [mul_assoc]
    _ = (D : ℚ) * b j := by rw [hqeq]

/-- Integer form of finite cone certificate extraction. This is the form used
when the selected additive relations have integral coefficients. -/
theorem exists_nat_scaled_int_solution_of_nonneg_real
    {I J : Type*} [Fintype I] (A : I → J → ℤ) (b : J → ℤ)
    (h : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ∑ i, x i * (A i j : ℝ) = (b j : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = (D : ℤ) * b j := by
  obtain ⟨x, hxpos, hxeq⟩ := h
  obtain ⟨D, hDpos, c, hc⟩ :=
    exists_nat_scaled_solution_of_nonneg_real
      (fun i j ↦ (A i j : ℚ)) (fun j ↦ (b j : ℚ))
      ⟨x, hxpos, by simpa using hxeq⟩
  refine ⟨D, hDpos, c, fun j ↦ ?_⟩
  exact_mod_cast hc j

end MatrixMultiplication.AuxiliarySeparation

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


namespace OAI

/-!
# Independent generators for a finite conical combination

Every conical combination can be expressed using a linearly independent
subfamily of its original generators.
-/

namespace MatrixMultiplication.AuxiliarySeparation

variable {I E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem exists_positive_relation (A : I → E) (s : Finset I)
    (h : ¬ LinearIndependent ℝ (fun i : s ↦ A i)) :
    ∃ g : I → ℝ, (∑ i ∈ s, g i • A i) = 0 ∧ ∃ i ∈ s, 0 < g i := by
  classical
  obtain ⟨g, hg, i, hi, hgi⟩ :=
    (not_linearIndepOn_finset_iff (R := ℝ) (v := A)).mp h
  rcases lt_or_gt_of_ne hgi with hneg | hpos
  · refine ⟨fun j ↦ -g j, ?_, i, hi, neg_pos.mpr hneg⟩
    simp_rw [neg_smul, Finset.sum_neg_distrib, hg, neg_zero]
  · exact ⟨g, hg, i, hi, hpos⟩

private theorem exists_nonneg_representation_erase [DecidableEq I] (A : I → E) (s : Finset I)
    (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ¬ LinearIndependent ℝ (fun i : s ↦ A i)) :
    ∃ i ∈ s, ∃ v : I → ℝ, (∀ j ∈ s.erase i, 0 ≤ v j) ∧
      (∑ j ∈ s.erase i, v j • A j) = ∑ j ∈ s, w j • A j := by
  classical
  obtain ⟨g, hg, i, hi, hgi⟩ := exists_positive_relation A s h
  let p := s.filter fun i ↦ 0 < g i
  obtain ⟨i₀, hi₀, hmin⟩ :
      ∃ i₀ ∈ p, ∀ j ∈ p, w i₀ / g i₀ ≤ w j / g j := by
    apply p.exists_min_image
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have hi₀s : i₀ ∈ s := (Finset.mem_filter.mp hi₀).1
  have hgi₀ : 0 < g i₀ := (Finset.mem_filter.mp hi₀).2
  let v : I → ℝ := fun j ↦ w j - w i₀ / g i₀ * g j
  have hvi₀ : v i₀ = 0 := by simp [v, ne_of_gt hgi₀]
  refine ⟨i₀, hi₀s, v, ?_, ?_⟩
  · intro j hj
    have hjs : j ∈ s := Finset.mem_of_mem_erase hj
    dsimp [v]
    apply sub_nonneg.mpr
    by_cases hjp : j ∈ p
    · have hgj : 0 < g j := (Finset.mem_filter.mp hjp).2
      exact (le_div_iff₀ hgj).mp (hmin j hjp)
    · have hgj : g j ≤ 0 := by
        simpa only [p, Finset.mem_filter, hjs, true_and, not_lt] using hjp
      exact (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (hw i₀ hi₀s) hgi₀.le) hgj).trans (hw j hjs)
  · calc
      (∑ j ∈ s.erase i₀, v j • A j) = ∑ j ∈ s, v j • A j := by
        apply Finset.sum_erase
        rw [hvi₀, zero_smul]
      _ = ∑ j ∈ s, w j • A j := by
        simp only [v, sub_smul, mul_smul, Finset.sum_sub_distrib,
          ← Finset.smul_sum, hg, smul_zero, sub_zero]

/-- A nonnegative finite combination uses a linearly independent subfamily
after possibly changing its coefficients. -/
theorem exists_nonneg_representation_linearIndependent (A : I → E) (s : Finset I)
    (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ t : Finset I, t ⊆ s ∧ LinearIndependent ℝ (fun i : t ↦ A i) ∧
      ∃ v : I → ℝ, (∀ i ∈ t, 0 ≤ v i) ∧
        (∑ i ∈ t, v i • A i) = ∑ i ∈ s, w i • A i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases hs : LinearIndependent ℝ (fun i : s ↦ A i)
    · exact ⟨s, Finset.Subset.refl _, hs, w, hw, rfl⟩
    · obtain ⟨i, hi, v, hv, heq⟩ := exists_nonneg_representation_erase A s w hw hs
      obtain ⟨t, hts, ht, z, hz, hzeq⟩ := ih (s.erase i) (Finset.erase_ssubset hi) v hv
      exact ⟨t, hts.trans (Finset.erase_subset _ _), ht, z, hz, hzeq.trans heq⟩

/-- Every element of a finitely generated cone belongs to the cone generated
by some linearly independent subfamily of the given generators. -/
theorem exists_linearIndependent_subcone [Fintype I] (A : I → E) {x : E}
    (hx : x ∈ PointedCone.hull ℝ (Set.range A)) :
    ∃ s : Finset I, LinearIndependent ℝ (fun i : s ↦ A i) ∧
      x ∈ PointedCone.hull ℝ (Set.range (fun i : s ↦ A i)) := by
  classical
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun {c : ℝ // 0 ≤ c}).mp hx
  obtain ⟨s, _, hs, v, hv, heq⟩ :=
    exists_nonneg_representation_linearIndependent A Finset.univ
      (fun i ↦ (w i : ℝ)) (fun i _ ↦ (w i).property)
  refine ⟨s, hs, ?_⟩
  have hsum : (∑ i ∈ s, v i • A i) = x := by
    exact heq.trans (by simpa only [← Nonneg.coe_smul] using hw)
  rw [← hsum]
  apply Submodule.sum_mem
  intro i hi
  exact PointedCone.smul_mem _ (hv i hi)
    (PointedCone.subset_hull ⟨⟨i, hi⟩, rfl⟩)

end MatrixMultiplication.AuxiliarySeparation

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


namespace OAI

/-!
# Closed finitely generated cones
-/

open Topology

namespace MatrixMultiplication.AuxiliarySeparation

/-- A finite conic combination is a sum with nonnegative coefficients. -/
theorem mem_pointedCone_hull_range_iff {I E : Type*} [Fintype I]
    [AddCommGroup E] [Module ℝ E] (A : I → E) (x : E) :
    x ∈ PointedCone.hull ℝ (Set.range A) ↔
      ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • A i = x := by
  rw [PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i ↦ (c i : ℝ), fun i ↦ (c i).2, hc⟩
  · rintro ⟨c, hc, hcx⟩
    exact ⟨fun i ↦ ⟨c i, hc i⟩, hcx⟩

/-- The cone spanned by a finite linearly independent family is closed. -/
theorem isClosed_pointedCone_hull_range_of_linearIndependent
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : I → E) (hA : LinearIndependent ℝ A) :
    IsClosed (PointedCone.hull ℝ (Set.range A) : Set E) := by
  let f := Fintype.linearCombination ℝ A
  have hf : IsClosedEmbedding f :=
    LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr hA.fintypeLinearCombination_injective)
  have hnonneg : IsClosed {c : I → ℝ | ∀ i, 0 ≤ c i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i ↦ isClosed_le (continuous_const : Continuous fun _ : I → ℝ ↦ (0 : ℝ)) (continuous_apply i)
  have heq : (PointedCone.hull ℝ (Set.range A) : Set E) =
      f '' {c : I → ℝ | ∀ i, 0 ≤ c i} := by
    ext x
    change x ∈ PointedCone.hull ℝ (Set.range A) ↔ _
    rw [mem_pointedCone_hull_range_iff]
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    rfl
  rw [heq]
  exact hf.isClosedMap _ hnonneg

/-- A cone generated by a finite family of real vectors is closed. -/
theorem isClosed_pointedCone_hull_range
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : I → E) :
    IsClosed (PointedCone.hull ℝ (Set.range A) : Set E) := by
  classical
  let S := {s : Finset I // LinearIndependent ℝ (fun i : s ↦ A i)}
  have heq : (PointedCone.hull ℝ (Set.range A) : Set E) =
      ⋃ s : S, (PointedCone.hull ℝ (Set.range (fun i : s.1 ↦ A i)) : Set E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hx⟩ := exists_linearIndependent_subcone A hx
      exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hx⟩
    · intro hx
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
      apply Submodule.span_mono _ hs
      rintro _ ⟨i, rfl⟩
      exact ⟨i.1, rfl⟩
  rw [heq]
  exact isClosed_iUnion_of_finite fun s : S ↦
    isClosed_pointedCone_hull_range_of_linearIndependent _ s.2

end MatrixMultiplication.AuxiliarySeparation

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


namespace OAI

/-!
# Finite rational cone duality

A finite family of integral vectors admits a normalized nonnegative linear
functional whenever the negative normalizing vector has no positive integral
multiple in the monoid generated by the family.
-/

namespace MatrixMultiplication.AuxiliarySeparation

/-- Closed-cone separation followed by rational certificate extraction yields
a normalized nonnegative linear functional. -/
theorem exists_normalized_nonneg_linear_of_no_nat_certificate_of_isClosed
    {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (u : J → ℤ)
    (hclosed : IsClosed (PointedCone.hull ℝ
      (Set.range (fun i j ↦ (A i j : ℝ))) : Set (J → ℝ)))
    (hno : ¬ ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = -(D : ℤ) * u j) :
    ∃ L : (J → ℝ) →ₗ[ℝ] ℝ,
      L (fun j ↦ (u j : ℝ)) = 1 ∧
      ∀ i, 0 ≤ L (fun j ↦ (A i j : ℝ)) := by
  classical
  let C : ProperCone ℝ (J → ℝ) :=
    { toSubmodule := PointedCone.hull ℝ (Set.range (fun i j ↦ (A i j : ℝ)))
      isClosed' := hclosed }
  have houtside : -(fun j ↦ (u j : ℝ)) ∉ C := by
    intro hmem
    obtain ⟨x, hx⟩ :=
      (Submodule.mem_span_range_iff_exists_fun {c : ℝ // 0 ≤ c}).1 hmem
    have hreal : ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧
        ∀ j, ∑ i, x i * (A i j : ℝ) = ((-u j : ℤ) : ℝ) := by
      refine ⟨fun i ↦ (x i : ℝ), fun i ↦ (x i).property, fun j ↦ ?_⟩
      have hj := congrFun hx j
      simpa only [Finset.sum_apply, Pi.smul_apply, ← Nonneg.coe_smul,
        smul_eq_mul, Pi.neg_apply, Int.cast_neg] using hj
    obtain ⟨D, hD, c, hc⟩ :=
      exists_nat_scaled_int_solution_of_nonneg_real A (fun j ↦ -u j) hreal
    exact hno ⟨D, hD, c, fun j ↦ by simpa only [mul_neg, neg_mul] using hc j⟩
  obtain ⟨f, hf, hfu⟩ := C.hyperplane_separation_point houtside
  have hpos : 0 < f (fun j ↦ (u j : ℝ)) := by
    simpa only [map_neg, neg_neg, neg_lt_zero] using hfu
  refine ⟨(f (fun j ↦ (u j : ℝ)))⁻¹ • f.toLinearMap, ?_, fun i ↦ ?_⟩
  · simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
    exact inv_mul_cancel₀ hpos.ne'
  · change 0 ≤ (f (fun j ↦ (u j : ℝ)))⁻¹ * f (fun j ↦ (A i j : ℝ))
    exact mul_nonneg (inv_nonneg.mpr hpos.le)
      (hf _ (PointedCone.subset_hull (Set.mem_range_self i)))

/-- A finite integral cone either contains a positive integer multiple of the
negative normalizing vector, or admits a linear functional which is
nonnegative on the generators and takes value one on that vector. -/
theorem exists_normalized_nonneg_linear_of_no_nat_certificate
    {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℤ) (u : J → ℤ)
    (hno : ¬ ∃ D : ℕ, 0 < D ∧ ∃ c : I → ℕ,
      ∀ j, ∑ i, (c i : ℤ) * A i j = -(D : ℤ) * u j) :
    ∃ L : (J → ℝ) →ₗ[ℝ] ℝ,
      L (fun j ↦ (u j : ℝ)) = 1 ∧
      ∀ i, 0 ≤ L (fun j ↦ (A i j : ℝ)) :=
  exists_normalized_nonneg_linear_of_no_nat_certificate_of_isClosed A u
    (isClosed_pointedCone_hull_range _) hno

end MatrixMultiplication.AuxiliarySeparation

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


namespace OAI

/-!
# Catalysts from additive completion certificates

Equality in the Grothendieck additive group means equality after adding a
common element of the original semiring. This gives catalytic inequalities
without assuming additive cancellation.
-/

namespace MatrixMultiplication.AuxiliarySeparation

open Algebra

variable {S : Type*} [CommSemiring S] [Preorder S]

/-- A negative-unit certificate in the additive completion gives a catalytic
inequality in the original semiring, even when its addition is not cancellative. -/
theorem exists_catalyst_of_completion_eq
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    (m k : ℕ) (d X Y s : S) (hXY : X ≤ Y)
    (heq : -(m : ℤ) • GrothendieckAddGroup.of (1 : S) =
      GrothendieckAddGroup.of Y - GrothendieckAddGroup.of X +
        GrothendieckAddGroup.of (d * s) - k • GrothendieckAddGroup.of s) :
    ∃ D : S, D + (m : S) + d * s ≤ D + (k : S) * s := by
  let η : S →+ GrothendieckAddGroup S := GrothendieckAddGroup.of
  have hm : η (m : S) = m • η 1 := by
    rw [← nsmul_one m, map_nsmul]
  have hk : η ((k : S) * s) = k • η s := by
    rw [← nsmul_eq_mul, map_nsmul]
  have heq' : η ((m : S) + Y + d * s) = η (X + (k : S) * s) := by
    simp only [map_add, hm, hk]
    change -(m : ℤ) • η 1 = η Y - η X + η (d * s) - k • η s at heq
    simp only [neg_zsmul, natCast_zsmul] at heq
    calc
      m • η 1 + η Y + η (d * s) =
          m • η 1 + (η Y - η X + η (d * s) - k • η s) + η X + k • η s := by abel
      _ = m • η 1 + -(m • η 1) + η X + k • η s := by rw [← heq]
      _ = η X + k • η s := by abel
  obtain ⟨C, hC⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid S)).exists_of_eq heq'
  refine ⟨(C : S) + Y, ?_⟩
  calc
    ((C : S) + Y) + (m : S) + d * s = (C : S) + ((m : S) + Y + d * s) := by ac_rfl
    _ = (C : S) + (X + (k : S) * s) := hC
    _ ≤ (C : S) + (Y + (k : S) * s) :=
      hadd _ _ _ _ le_rfl (hadd _ _ _ _ hXY le_rfl)
    _ = ((C : S) + Y) + (k : S) * s := by ac_rfl

/-- A finite nonnegative integral combination of completion relations gives
one catalytic inequality. The catalyst absorbs the aggregate of the ordered
relations, and the resulting test element is the same combination of the
original test elements. -/
theorem exists_catalyst_of_completion_sum_eq
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    {I : Type*} [Fintype I] (m k : ℕ) (d : S)
    (n : I → ℕ) (X Y Z : I → S) (hXY : ∀ i, X i ≤ Y i)
    (heq : -(m : ℤ) • GrothendieckAddGroup.of (1 : S) =
      ∑ i, n i • (GrothendieckAddGroup.of (Y i) - GrothendieckAddGroup.of (X i) +
        GrothendieckAddGroup.of (d * Z i) - k • GrothendieckAddGroup.of (Z i))) :
    ∃ D : S, D + (m : S) + d * (∑ i, n i • Z i) ≤
      D + (k : S) * (∑ i, n i • Z i) := by
  classical
  have hnsmul (a b : S) (hab : a ≤ b) (l : ℕ) : l • a ≤ l • b := by
    induction l with
    | zero => simp
    | succ l ih => simpa only [succ_nsmul] using hadd _ _ _ _ ih hab
  have hsum (t : Finset I) : ∑ i ∈ t, n i • X i ≤ ∑ i ∈ t, n i • Y i := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simpa only [Finset.sum_insert hi] using
        hadd _ _ _ _ (hnsmul (X i) (Y i) (hXY i) (n i)) ih
  apply exists_catalyst_of_completion_eq hadd m k d
    (∑ i, n i • X i) (∑ i, n i • Y i) (∑ i, n i • Z i) (hsum Finset.univ)
  convert heq using 1
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    map_sum, map_nsmul, Finset.mul_sum, mul_smul_comm, ← smul_comm k]
  rw [Finset.smul_sum]

end MatrixMultiplication.AuxiliarySeparation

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


namespace OAI

/-!
# Extending a finite coordinate functional

A linear functional on a finite coordinate set determines a state on the
whole index type by evaluating coordinate indicators. Its value on any
finitely supported integral vector depends only on those finite coordinates.
-/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

/-- Extend a functional on a finite coordinate set by zero outside that set. -/
def finiteCoordinateState {S : Type*} (H : Finset S)
    (L : (H → ℝ) →ₗ[ℝ] ℝ) (x : S) : ℝ := by
  classical
  exact L (fun j : H ↦ if (j : S) = x then 1 else 0)

@[simp] theorem finiteCoordinateState_eq_zero_of_not_mem {S : Type*}
    (H : Finset S) (L : (H → ℝ) →ₗ[ℝ] ℝ) {x : S} (hx : x ∉ H) :
    finiteCoordinateState H L x = 0 := by
  classical
  unfold finiteCoordinateState
  have hz : (fun j : H ↦ if (j : S) = x then (1 : ℝ) else 0) = 0 := by
    funext j
    simp only [Pi.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    exact fun h ↦ hx (h ▸ j.property)
  rw [hz, map_zero]

/-- Evaluating a finitely supported integral vector against the extended
state agrees with restricting its coordinates and applying the functional. -/
theorem linearCombination_finiteCoordinateState {S : Type*}
    (H : Finset S) (L : (H → ℝ) →ₗ[ℝ] ℝ) (v : S →₀ ℤ) :
    Finsupp.linearCombination ℤ (finiteCoordinateState H L) v =
      L (fun j : H ↦ (v j : ℝ)) := by
  classical
  induction v using Finsupp.induction with
  | zero =>
    simp only [map_zero, Finsupp.zero_apply, Int.cast_zero]
    exact (L.map_zero).symm
  | single_add x n v _ _ ih =>
    rw [map_add, Finsupp.linearCombination_single, ih]
    have hsingle :
        (fun j : H ↦ ((Finsupp.single x n : S →₀ ℤ) j : ℝ)) =
          n • (fun j : H ↦ if (j : S) = x then (1 : ℝ) else 0) := by
      funext j
      by_cases hj : (j : S) = x
      · simp [hj]
      · simp [hj]
    have hadd :
        (fun j : H ↦ ((Finsupp.single x n + v) j : ℝ)) =
          (fun j : H ↦ ((Finsupp.single x n : S →₀ ℤ) j : ℝ)) +
            (fun j : H ↦ (v j : ℝ)) := by
      funext j
      simp
    rw [hadd, map_add, hsingle, map_zsmul]
    rfl

end MatrixMultiplication.AuxiliarySeparation

end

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


namespace OAI

/-!+# Finite obstructions to normalized additive states

The state equations are homogeneous integer inequalities, except for the
normalization at the unit. Their finite certificates are interpreted in the
additive group completion, preserving catalysts in the original semiring.
-/

noncomputable section

namespace MatrixMultiplication.AuxiliarySeparation

open Set

variable {S : Type*} [CommSemiring S] [Preorder S]

/-- The homogeneous inequalities defining a normalized additive state. Both
signs of the additive relation are included. -/
inductive StateConstraint (S : Type*) [Preorder S] where
  | lower (x : S)
  | upper (x : S)
  | addPos (x y : S)
  | addNeg (x y : S)
  | order (x y : S) (h : x ≤ y)
  | detector (x : S)

/-- Integer coefficient vector of a homogeneous state constraint. -/
def stateConstraintVector (R : S → ℕ) (d : S) (k : ℕ)
    (c : StateConstraint S) : S →₀ ℤ := by
  classical
  exact match c with
  | .lower x => Finsupp.single x 1
  | .upper x => Finsupp.single (1 : S) (R x : ℤ) - Finsupp.single x 1
  | .addPos x y => Finsupp.single (x + y) 1 - Finsupp.single x 1 - Finsupp.single y 1
  | .addNeg x y => -(Finsupp.single (x + y) 1 - Finsupp.single x 1 - Finsupp.single y 1)
  | .order x y _ => Finsupp.single y 1 - Finsupp.single x 1
  | .detector x => Finsupp.single (d * x) 1 - Finsupp.single x (k : ℤ)

/-- Evaluation of a finite integer coefficient vector on a real-valued function. -/
def statePairing (f : S → ℝ) : (S →₀ ℤ) →ₗ[ℤ] ℝ :=
  Finsupp.linearCombination ℤ f

omit [CommSemiring S] [Preorder S] in
theorem statePairing_apply (f : S → ℝ) (v : S →₀ ℤ) :
    statePairing f v = ∑ x ∈ v.support, (v x : ℝ) * f x := by
  simp [statePairing, Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]

omit [CommSemiring S] [Preorder S] in
@[simp] theorem statePairing_single (f : S → ℝ) (x : S) (n : ℤ) :
    statePairing f (Finsupp.single x n) = (n : ℝ) * f x := by
  simp [statePairing, zsmul_eq_mul]

omit [CommSemiring S] [Preorder S] in
theorem continuous_statePairing (v : S →₀ ℤ) :
    Continuous (fun f : S → ℝ ↦ statePairing f v) := by
  simp only [statePairing_apply]
  exact continuous_finsetSum _ fun x _ ↦ continuous_const.mul (continuous_apply x)

theorem normalizedStates_iff_stateConstraint (R : S → ℕ) (d : S) (k : ℕ)
    (f : S → ℝ) :
    f ∈ normalizedStates (fun x ↦ (R x : ℝ)) d k ↔
      f 1 = 1 ∧ ∀ c : StateConstraint S, 0 ≤ statePairing f (stateConstraintVector R d k c) := by
  classical
  constructor
  · intro hf
    refine ⟨hf.2.1, ?_⟩
    intro c
    cases c with
    | lower x => simpa [stateConstraintVector] using (hf.1 x).1
    | upper x =>
      simp only [stateConstraintVector, map_sub, statePairing_single, Int.cast_natCast,
        Int.cast_one, one_mul, hf.2.1, mul_one, sub_nonneg]
      exact (hf.1 x).2
    | addPos x y => simp [stateConstraintVector, hf.2.2.1]
    | addNeg x y => simp [stateConstraintVector, hf.2.2.1]
    | order x y h => simpa [stateConstraintVector, sub_nonneg] using hf.2.2.2.1 x y h
    | detector x => simpa [stateConstraintVector, sub_nonneg] using hf.2.2.2.2 x
  · rintro ⟨hn, hc⟩
    refine ⟨?_, hn, ?_, ?_, ?_⟩
    · intro x
      constructor
      · simpa [stateConstraintVector] using hc (.lower x)
      · simpa [stateConstraintVector, hn, sub_nonneg] using hc (.upper x)
    · intro x y
      have hp := hc (.addPos x y)
      have hm := hc (.addNeg x y)
      simp [stateConstraintVector] at hp hm
      linarith
    · intro x y hxy
      simpa [stateConstraintVector, sub_nonneg] using hc (.order x y hxy)
    · intro x
      simpa [stateConstraintVector, sub_nonneg] using hc (.detector x)

/-- The ordinary monotonicity difference in a state constraint. -/
def stateConstraintLower (c : StateConstraint S) : S :=
  match c with
  | .lower _ => 0
  | .upper x => x
  | .order x _ _ => x
  | _ => 0

def stateConstraintUpper (R : S → ℕ) (c : StateConstraint S) : S :=
  match c with
  | .lower x => x
  | .upper x => R x
  | .order _ y _ => y
  | _ => 0

/-- The multiplier of the distinguished detector difference. -/
def stateConstraintDetector (c : StateConstraint S) : S :=
  match c with
  | .detector x => x
  | _ => 0

theorem stateConstraintLower_le_upper (R : S → ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (c : StateConstraint S) :
    stateConstraintLower c ≤ stateConstraintUpper R c := by
  cases c with
  | lower x => exact hzero x
  | upper x => exact hbound x
  | order _ _ h => exact h
  | addPos _ _ => exact le_rfl
  | addNeg _ _ => exact le_rfl
  | detector _ => exact le_rfl

/-- Interpreting a constraint in the group completion separates its ordinary
order difference from its detector difference. -/
theorem stateConstraintVector_completion (R : S → ℕ) (d : S) (k : ℕ)
    (c : StateConstraint S) :
    Finsupp.linearCombination ℤ (Algebra.GrothendieckAddGroup.of (M := S))
        (stateConstraintVector R d k c) =
      Algebra.GrothendieckAddGroup.of (stateConstraintUpper R c) -
        Algebra.GrothendieckAddGroup.of (stateConstraintLower c) +
      Algebra.GrothendieckAddGroup.of (d * stateConstraintDetector c) -
        k • Algebra.GrothendieckAddGroup.of (stateConstraintDetector c) := by
  classical
  have hcast (n : ℕ) : Algebra.GrothendieckAddGroup.of (n : S) =
      n • Algebra.GrothendieckAddGroup.of (1 : S) := by
    rw [← nsmul_one, map_nsmul]
  cases c <;>
    simp [stateConstraintVector, stateConstraintLower, stateConstraintUpper,
      stateConstraintDetector, hcast, Nat.cast_smul_eq_nsmul, map_add] <;> abel

/-- In the absence of a catalytic obstruction, no positive multiple of the
negative unit is a natural combination of state-constraint vectors. -/
theorem no_stateConstraint_certificate (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    {I : Type*} [Fintype I] (cs : I → StateConstraint S) :
    ¬∃ m : ℕ, 0 < m ∧ ∃ n : I → ℕ,
      ∑ i, n i • stateConstraintVector R d k (cs i) =
        -(m : ℤ) • Finsupp.single (1 : S) (1 : ℤ) := by
  classical
  rintro ⟨m, hm, n, hn⟩
  have heq := congrArg
    (Finsupp.linearCombination ℤ (Algebra.GrothendieckAddGroup.of (M := S))) hn
  simp only [map_sum, map_nsmul, map_smul, Finsupp.linearCombination_single,
    one_smul, stateConstraintVector_completion] at heq
  obtain ⟨D, hD⟩ := exists_catalyst_of_completion_sum_eq hadd m k d n
    (fun i ↦ stateConstraintLower (cs i)) (fun i ↦ stateConstraintUpper R (cs i))
    (fun i ↦ stateConstraintDetector (cs i))
    (fun i ↦ stateConstraintLower_le_upper R hzero hbound (cs i)) heq.symm
  exact hno D _ m hm hD

/-- Every finite family of constraints supported on `H` has a normalized
solution that vanishes outside `H`, provided no positive catalyst exists. -/
theorem finite_stateConstraint_solution (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    {I : Type*} [Fintype I] (cs : I → StateConstraint S) (H : Finset S) (hOne : (1 : S) ∈ H)
    (hH : ∀ i, (stateConstraintVector R d k (cs i)).support ⊆ H) :
    ∃ f : S → ℝ, f 1 = 1 ∧
      (∀ i, 0 ≤ statePairing f (stateConstraintVector R d k (cs i))) ∧
      ∀ x ∉ H, f x = 0 := by
  classical
  let A : I → H → ℤ := fun i j ↦ stateConstraintVector R d k (cs i) j
  let u : H → ℤ := fun j ↦ (Finsupp.single (1 : S) (1 : ℤ)) j
  have hcert : ¬∃ m : ℕ, 0 < m ∧ ∃ n : I → ℕ,
      ∀ j, ∑ i, (n i : ℤ) * A i j = -(m : ℤ) * u j := by
    rintro ⟨m, hm, n, hn⟩
    apply no_stateConstraint_certificate R d k hzero hbound hadd hno cs
    refine ⟨m, hm, n, ?_⟩
    ext x
    by_cases hx : x ∈ H
    · have heq := hn ⟨x, hx⟩
      by_cases hx1 : (1 : S) = x <;>
        simpa [A, u, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.smul_apply, nsmul_eq_mul, zsmul_eq_mul, Finsupp.single_apply, hx1] using heq
    · have hz : ∀ i, stateConstraintVector R d k (cs i) x = 0 := by
        intro i
        apply Finsupp.notMem_support_iff.mp
        exact fun h ↦ hx (hH i h)
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
        hz, smul_zero, Finset.sum_const_zero]
      have hx1 : x ≠ 1 := by
        rintro rfl
        exact hx hOne
      simp [hx1]
  obtain ⟨L, hLu, hLA⟩ :=
    exists_normalized_nonneg_linear_of_no_nat_certificate A u hcert
  let f := finiteCoordinateState H L
  refine ⟨f, ?_, ?_, ?_⟩
  · have heq := linearCombination_finiteCoordinateState H L
      (Finsupp.single (1 : S) (1 : ℤ))
    simpa [f, u] using heq.trans hLu
  · intro i
    simpa only [statePairing, f, linearCombination_finiteCoordinateState, A] using hLA i
  · intro x hx
    exact finiteCoordinateState_eq_zero_of_not_mem H L hx

/-- A finite collection of state constraints can be solved while keeping all
coordinates in their rank intervals. -/
theorem bounded_finite_stateConstraint_solution (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s)
    (F : Finset (StateConstraint S)) :
    ∃ f : S → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ R x) ∧ f 1 = 1 ∧
      ∀ c ∈ F, 0 ≤ statePairing f (stateConstraintVector R d k c) := by
  classical
  let H : Finset S := insert 1 (F.biUnion fun c ↦ (stateConstraintVector R d k c).support)
  have hOne : (1 : S) ∈ H := Finset.mem_insert_self _ _
  let cs : F ⊕ (Bool × H) → StateConstraint S
    | .inl c => c
    | .inr (false, x) => .lower x
    | .inr (true, x) => .upper x
  have hH : ∀ i, (stateConstraintVector R d k (cs i)).support ⊆ H := by
    intro i a ha
    cases i with
    | inl c =>
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨c, c.property, ha⟩)
    | inr i =>
      rcases i with ⟨tag, x⟩
      by_contra hnot
      have ha1 : a ≠ 1 := by
        rintro rfl
        exact hnot hOne
      have hax : a ≠ (x : S) := by
        rintro rfl
        exact hnot x.property
      have ha0 := Finsupp.mem_support_iff.mp ha
      cases tag <;>
        simp [cs, stateConstraintVector, ha1, hax] at ha0
  obtain ⟨f, hf1, hfc, hfzero⟩ :=
    finite_stateConstraint_solution R d k hzero hbound hadd hno cs H hOne hH
  refine ⟨f, ?_, hf1, ?_⟩
  · intro x
    by_cases hx : x ∈ H
    · have hlo := hfc (.inr (false, ⟨x, hx⟩))
      have hhi := hfc (.inr (true, ⟨x, hx⟩))
      constructor
      · simpa [cs, stateConstraintVector] using hlo
      · simpa [cs, stateConstraintVector, hf1, sub_nonneg] using hhi
    · rw [hfzero x hx]
      exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · intro c hc
    exact hfc (.inl ⟨c, hc⟩)

/-- Absence of positive scalar-gain catalysts guarantees the existence of a
normalized additive monotone state satisfying the detector inequality. -/
theorem normalizedStates_nonempty_of_no_catalyst (R : S → ℕ) (d : S) (k : ℕ)
    (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c e : S, a ≤ b → c ≤ e → a + c ≤ b + e)
    (hno : ∀ (D s : S) (m : ℕ), 0 < m →
      ¬D + (m : S) + d * s ≤ D + (k : S) * s) :
    (normalizedStates (fun x ↦ (R x : ℝ)) d k).Nonempty := by
  let B : Set (S → ℝ) := {f | ∀ x, 0 ≤ f x ∧ f x ≤ R x}
  let K : Set (S → ℝ) := B ∩ {f | f 1 = 1}
  let t : StateConstraint S → Set (S → ℝ) :=
    fun c ↦ {f | 0 ≤ statePairing f (stateConstraintVector R d k c)}
  have hBcompact : IsCompact B :=
    isCompact_pi_infinite (fun x ↦ isCompact_Icc (a := (0 : ℝ)) (b := (R x : ℝ)))
  have hKcompact : IsCompact K :=
    hBcompact.inter_right (isClosed_eq (continuous_apply 1) continuous_const)
  have htclosed : ∀ c, IsClosed (t c) := fun c ↦
    isClosed_le continuous_const (continuous_statePairing (stateConstraintVector R d k c))
  have hfinite : ∀ F : Finset (StateConstraint S), (K ∩ ⋂ c ∈ F, t c).Nonempty := by
    intro F
    obtain ⟨f, hfb, hf1, hfc⟩ :=
      bounded_finite_stateConstraint_solution R d k hzero hbound hadd hno F
    refine ⟨f, ⟨hfb, hf1⟩, ?_⟩
    simp only [Set.mem_iInter]
    exact hfc
  obtain ⟨f, hfK, hft⟩ := hKcompact.inter_iInter_nonempty t htclosed hfinite
  refine ⟨f, (normalizedStates_iff_stateConstraint R d k f).mpr ?_⟩
  exact ⟨hfK.2, fun c ↦ Set.mem_iInter.mp hft c⟩

end MatrixMultiplication.AuxiliarySeparation

end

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
# Hub planner stage E: the averaging facts of the phase greedy (`ModSr2Hub2PlanQCoreEAvg`)

Prefix `sr2h2qcE`. Generic, selection-free.
* `sr2h2qcE_sum_obj`: `Q · Σ_ξ phaseObj ξ = Q^V · phaseTableSum` (every edge joins distinct
  vertices, so its difference is uniform);
* `sr2h2qcE_greedy_avg`: the greedy phases are at most the mean,
  `|Fin V → Fin Q| · phaseObj (greedyPhase) ≤ Σ_ξ phaseObj ξ`;
* `sr2h2qcE_three`: three nonnegative tests with means `C t`, combined with the exact weights
  `Π_{s ≠ t} D s` (`D t = c·C t` when `C t > 0`), are each at most `3 C t` at any point whose
  objective is at most the mean.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Avg

variable {V Q E : ℕ} [NeZero Q]

/-- One edge: `Q · Σ_ξ f(ξ a − ξ b) = Q^V · Σ_d f d` for `a ≠ b`. -/
theorem sr2h2qcE_sum_edge (a b : Fin V) (hab : a ≠ b) (f : Fin Q → ℕ) :
    Q * ∑ ξ : Fin V → Fin Q, f (ξ a - ξ b) = Q ^ V * ∑ d : Fin Q, f d := by
  classical
  have hshift : ∀ s : Fin Q, ∑ ξ : Fin V → Fin Q, f (ξ a - ξ b) =
      ∑ ξ : Fin V → Fin Q, f ((ξ + (Pi.single a s : Fin V → Fin Q)) a - (ξ + (Pi.single a s : Fin V → Fin Q)) b) := fun s =>
    (Fintype.sum_equiv (Equiv.addRight (Pi.single a s : Fin V → Fin Q)) _ _
      (fun _ => rfl)).symm
  have hinner : ∀ ξ : Fin V → Fin Q,
      ∑ s : Fin Q, f ((ξ + (Pi.single a s : Fin V → Fin Q)) a - (ξ + (Pi.single a s : Fin V → Fin Q)) b) = ∑ d : Fin Q, f d := by
    intro ξ
    have e : ∀ s : Fin Q, (ξ + (Pi.single a s : Fin V → Fin Q)) a - (ξ + (Pi.single a s : Fin V → Fin Q)) b = s + (ξ a - ξ b) := by
      intro s
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab.symm, add_zero]
      abel
    simp only [e]
    exact Fintype.sum_equiv (Equiv.addRight (ξ a - ξ b)) _ _ (fun _ => rfl)
  calc Q * ∑ ξ : Fin V → Fin Q, f (ξ a - ξ b)
      = ∑ _s : Fin Q, ∑ ξ : Fin V → Fin Q, f (ξ a - ξ b) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = ∑ s : Fin Q, ∑ ξ : Fin V → Fin Q,
          f ((ξ + (Pi.single a s : Fin V → Fin Q)) a - (ξ + (Pi.single a s : Fin V → Fin Q)) b) :=
        Finset.sum_congr rfl fun s _ => hshift s
    _ = ∑ ξ : Fin V → Fin Q, ∑ s : Fin Q,
          f ((ξ + (Pi.single a s : Fin V → Fin Q)) a - (ξ + (Pi.single a s : Fin V → Fin Q)) b) := Finset.sum_comm
    _ = ∑ _ξ : Fin V → Fin Q, ∑ d : Fin Q, f d := Finset.sum_congr rfl fun ξ _ => hinner ξ
    _ = Q ^ V * ∑ d : Fin Q, f d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]

/-- **The phase objective summed over all phases.** -/
theorem sr2h2qcE_sum_obj (edges : Fin E → PhaseEdge V Q) :
    Q * ∑ ξ : Fin V → Fin Q, phaseObj edges ξ = Q ^ V * phaseTableSum edges := by
  unfold phaseObj phaseTableSum
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ =>
    sr2h2qcE_sum_edge (edges e).a (edges e).b (edges e).hne (edges e).cost


end Avg

/-! ## Three tests with exact weights -/

/-- The exact weight of test `t`: `Π_{s ≠ t} D s`. -/
noncomputable def sr2h2qcEWt (D : Fin 3 → ℝ) (t : Fin 3) : ℝ := ∏ s ∈ univ.erase t, D s

theorem sr2h2qcE_wt_mul (D : Fin 3 → ℝ) (t : Fin 3) :
    sr2h2qcEWt D t * D t = ∏ s, D s := by
  unfold sr2h2qcEWt; rw [mul_comm]; exact Finset.mul_prod_erase _ _ (mem_univ t)

/-- **Each of three tests is at most `3×` its mean** at a point `x0` whose weighted objective is
at most the mean objective. -/
theorem sr2h2qcE_three {X : Type*} [Fintype X] (f : Fin 3 → X → ℝ) (C D : Fin 3 → ℝ) (c : ℝ)
    (x0 : X) (hf : ∀ t x, 0 ≤ f t x)
    (hmean : ∀ t, ∑ x, f t x = (Fintype.card X : ℝ) * C t) (hc : 0 < c)
    (hD : ∀ t, 0 < D t) (hCD : ∀ t, c * C t ≤ D t) (hCeq : ∀ t, 0 < C t → c * C t = D t)
    (hx0 : (Fintype.card X : ℝ) * ∑ t, sr2h2qcEWt D t * f t x0 ≤
      ∑ x, ∑ t, sr2h2qcEWt D t * f t x) :
    ∀ t, f t x0 ≤ 3 * C t := by
  have hX : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨x0⟩
  have hXr : (0 : ℝ) < Fintype.card X := by exact_mod_cast hX
  have hW : ∀ t, 0 < sr2h2qcEWt D t := fun t =>
    Finset.prod_pos fun s _ => hD s
  -- the mean objective
  have hR : ∑ x, ∑ t, sr2h2qcEWt D t * f t x ≤ (Fintype.card X : ℝ) * (3 * (∏ s, D s) / c) := by
    rw [Finset.sum_comm]
    have : ∀ t : Fin 3, ∑ x, sr2h2qcEWt D t * f t x ≤
        (Fintype.card X : ℝ) * ((∏ s, D s) / c) := by
      intro t
      rw [← Finset.mul_sum, hmean t]
      have h1 : sr2h2qcEWt D t * C t ≤ (∏ s, D s) / c := by
        rw [le_div_iff₀ hc, ← sr2h2qcE_wt_mul D t, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith [hCD t]) (hW t).le
      nlinarith [hXr, h1]
    calc ∑ t : Fin 3, ∑ x, sr2h2qcEWt D t * f t x
        ≤ ∑ _t : Fin 3, (Fintype.card X : ℝ) * ((∏ s, D s) / c) :=
          Finset.sum_le_sum fun t _ => this t
      _ = (Fintype.card X : ℝ) * (3 * (∏ s, D s) / c) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hobj : ∑ t, sr2h2qcEWt D t * f t x0 ≤ 3 * (∏ s, D s) / c :=
    le_of_mul_le_mul_left (hx0.trans hR) hXr
  intro t
  have hC0 : 0 ≤ C t := by
    have h := Finset.sum_nonneg fun x (_ : x ∈ (univ : Finset X)) => hf t x
    rw [hmean t] at h
    exact nonneg_of_mul_nonneg_right (by linarith) hXr
  rcases hC0.lt_or_eq with hCp | hCz
  · have hsingle : sr2h2qcEWt D t * f t x0 ≤ ∑ t', sr2h2qcEWt D t' * f t' x0 :=
      Finset.single_le_sum (f := fun t' => sr2h2qcEWt D t' * f t' x0)
        (fun t' _ => mul_nonneg (hW t').le (hf t' x0)) (mem_univ t)
    have h2 : sr2h2qcEWt D t * f t x0 ≤ sr2h2qcEWt D t * (3 * C t) := by
      have e : 3 * (∏ s, D s) / c = sr2h2qcEWt D t * (3 * C t) := by
        rw [← sr2h2qcE_wt_mul D t, ← hCeq t hCp]; field_simp
      linarith
    exact le_of_mul_le_mul_left h2 (hW t)
  · -- a zero mean: the test vanishes everywhere
    have hz : ∑ x, f t x = 0 := by rw [hmean t, ← hCz, mul_zero]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hf t x).1 hz x0 (mem_univ _)
    rw [this, ← hCz]; norm_num

end APSPResearch.Modular.SharedRows

end
end

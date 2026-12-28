module

public import Mathlib
public import Submission.M25
public meta import Submission.M3
public import Submission.M37
public import Submission.M39
public import Submission.M76
public meta import Submission.M8
public import Submission.M80
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Model.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Interpolation/FiniteOverlap.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Variational/Trial.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Pressure/TerminalVariational.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Variational/GaussianAverage.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Variational/HeatLogBCF.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Variational/CovarianceMatrix.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Pressure/FiniteTerminal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/MatrixMultiplication/Model.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WordDisk.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WordPicture.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WordPictureBase.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WordPictureAppend.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WordPictureExist.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WordPictureFold.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WordPictureLiteral.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/QuotientSum.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/DipoleChain.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/MappedCancellation.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/NormalCell.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PolygonTarget.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PolygonBoundaryList.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FrozenCancel.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FullWalkNormal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/BFSTree.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FiniteMassTransfer.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WalkCover.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ProtectedNormal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/ExteriorTarget.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WordPictureCell.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WordPictureMarked.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PolygonDiskProducer.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WordSubstitution.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/BoundaryLift.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/IndexedBoundaryPullback.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/BoundaryRotation.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PictureFillingAlgebra.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/OneFaceFilling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/OutsideComponentFilling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/EdgeEraseBoundary.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WordPicturePeel.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WordPictureFilling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/CellularFilling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PolygonFilling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/WordPictureArea.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/HSpaceFundamental.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/SquarePathFilling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/HSpacePathObstruction.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PathHomotopyTopology.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/IndexedWordPicture.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/IndexedPictureAppend.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/IndexedPictureExistence.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/IndexedPictureBasic.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


/-!
# R2c–R2f: the barycenter price test (Liu Appendix geo) and its tensor consequence

* `PriceTestOK` is the semantic content of the pinned verifier's `certify` (B.5): on the open
  simplex either the dense form or (`J ≥ 0` and some positive mass form) is nonnegative.
* `IncAxes` are the normalized axes `(l,w,r,m,d)` of `barycenter` (column rate one).
* `sharePrice` is the price of the six-group sharing pattern of `ModZhou` at an auxiliary `U`.
* `modSharePrice_le` (R2c+R2d, the geometry of Appendix geo): the test implies the price bound at
  every Zhou placement.
* `modIncRank_le` (R2f-M): asymptotic rank of the contracted sharing tensor at block size `m`.
* `modPrimaryPrice_ok` (R7, certificate): the primary price `2.19126953412552` (349 leaves).
-/

namespace APSPResearch
namespace Modular

open Classical

/-- Normalized incidence axes and a proposed price (Liu `barycenter(l,w,r,m,d)`). -/
structure IncAxes where
  l : ℚ
  w : ℚ
  r : ℚ
  m : ℚ
  d : ℚ
  price : ℚ

/-- `barycenter`'s and `polynomials`' assertions. -/
def IncAxes.Valid (a : IncAxes) : Prop :=
  0 < a.d ∧ a.d < min a.r a.m ∧ a.r ≤ a.l ∧ a.m ≤ a.w ∧ a.w ≤ min a.l 1 ∧
    max (a.l + a.w) (max (a.l + 1) (a.w + 1)) ≤ a.price

/-- Weights `(t,p,q) = ((r+m-d)/2, m/2, (r+d)/2)` of the price formula. -/
def IncAxes.t (a : IncAxes) : ℚ := (a.r + a.m - a.d) / 2
def IncAxes.p (a : IncAxes) : ℚ := a.m / 2
def IncAxes.q (a : IncAxes) : ℚ := (a.r + a.d) / 2

section Forms
variable (z₀ z₁ z₂ : ℝ)

def fZ : ℝ := z₀ + z₁ + z₂
def fDelta : ℝ := (fZ z₀ z₁ z₂ - z₀) * (fZ z₀ z₁ z₂ - z₁) * (fZ z₀ z₁ z₂ - z₂)
/-- Upper sides numerators `Sᵢ = zᵢ (Z - zᵢ) Z`. -/
def fS (zi : ℝ) : ℝ := zi * (fZ z₀ z₁ z₂ - zi) * fZ z₀ z₁ z₂
def fE : ℝ := 2 * z₀ * z₁ * z₂
def fT (zi : ℝ) : ℝ := 2 * fS z₀ z₁ z₂ zi - fE z₀ z₁ z₂
/-- `rᵢ = (z_j+z_k) Z - z_j z_k`. -/
def fR (zj zk : ℝ) : ℝ := (zj + zk) * fZ z₀ z₁ z₂ - zj * zk
def fR3 : ℝ := fR z₀ z₁ z₂ z₁ z₂ * fR z₀ z₁ z₂ z₂ z₀ * fR z₀ z₁ z₂ z₀ z₁

/-- The dense form `price·Δ - (S₀ + w S₁ + l S₂)`. -/
def fDense (a : IncAxes) : ℝ :=
  (a.price : ℝ) * fDelta z₀ z₁ z₂ -
    (fS z₀ z₁ z₂ z₀ + (a.w : ℝ) * fS z₀ z₁ z₂ z₁ + (a.l : ℝ) * fS z₀ z₁ z₂ z₂)

/-- `J = price·Δ - (S₀ + (w-p) S₁ + (l-q) S₂)`. -/
def fJ (a : IncAxes) : ℝ :=
  (a.price : ℝ) * fDelta z₀ z₁ z₂ -
    (fS z₀ z₁ z₂ z₀ + ((a.w : ℝ) - a.p) * fS z₀ z₁ z₂ z₁ + ((a.l : ℝ) - a.q) * fS z₀ z₁ z₂ z₂)

def fMass (a : IncAxes) (m₀ m₁ m₂ : ℝ) : ℝ :=
  let r3 := fR3 z₀ z₁ z₂
  let T₀ := fT z₀ z₁ z₂ z₀
  let T₁ := fT z₀ z₁ z₂ z₁
  let T₂ := fT z₀ z₁ z₂ z₂
  let E := fE z₀ z₁ z₂
  let r₀ := fR z₀ z₁ z₂ z₁ z₂
  let r₁ := fR z₀ z₁ z₂ z₂ z₀
  let r₂ := fR z₀ z₁ z₂ z₀ z₁
  let left := 4 * r3 * fJ z₀ z₁ z₂ a ^ 2
  let factor := (a.t : ℝ) ^ 2 * (m₁ * m₂) + (a.q : ℝ) ^ 2 * (m₂ * m₀) + (a.p : ℝ) ^ 2 * (m₀ * m₁)
  let right := m₁ * m₂ * (r3 * (T₀ ^ 2 + E ^ 2)) + m₂ * m₀ * (r3 * (T₁ ^ 2 + E ^ 2)) +
    m₀ * m₁ * (r3 * (T₂ ^ 2 + E ^ 2)) +
    m₀ ^ 2 * (z₁ * z₂ * T₁ * T₂ * r₁ * r₂) + m₁ ^ 2 * (z₂ * z₀ * T₂ * T₀ * r₂ * r₀) +
    m₂ ^ 2 * (z₀ * z₁ * T₀ * T₁ * r₀ * r₁)
  (m₀ + m₁ + m₂) * (m₀ * m₁ * m₂) * left - factor * right

end Forms

/-- **The barycenter price test** (Liu (B.5)), semantic form. -/
def PriceTestOK (a : IncAxes) : Prop :=
  ∀ z₀ z₁ z₂ : ℝ, 0 < z₀ → 0 < z₁ → 0 < z₂ →
    0 ≤ fDense z₀ z₁ z₂ a ∨
      (0 ≤ fJ z₀ z₁ z₂ a ∧ ∃ m₀ m₁ m₂ : ℝ, 0 < m₀ ∧ 0 < m₁ ∧ 0 < m₂ ∧ 0 ≤ fMass z₀ z₁ z₂ a m₀ m₁ m₂)

/-- Price of the six-group sharing pattern at axes `a` and auxiliary site `U`:
`{B,C}:1, {A,B}:w-m, {A,C}:l-r, {A,C,U}:r-d, {A,B,U}:m, {C,U}:d`. At `U = A` this is the dense
price `d(B,C) + w d(A,B) + l d(A,C)`. -/
noncomputable def sharePrice {X : Type} [MetricSpace X] (h : Finset X → ℝ) (A B C U : X)
    (a : IncAxes) : ℝ :=
  h {B, C} + ((a.w : ℝ) - a.m) * h {A, B} + ((a.l : ℝ) - a.r) * h {A, C} +
    ((a.r : ℝ) - a.d) * h {A, C, U} + (a.m : ℝ) * h {A, B, U} + (a.d : ℝ) * h {C, U}

set_option linter.unusedVariables false in
/-- **R2c+R2d: the spectral price bound** (Liu Appendix geo: tangent cones, flat triangles,
two-dimensional domain, chord estimate (B.1), variance bound (B.2)–(B.4), test (B.5)).
**Coarse: needs a second-level skeleton** (BH II.2.4 barycenters, II.3.6 first variation,
II.3.19 tangent cones, Minkowski additivity, (B.1)–(B.4)); est. 15–30k. -/
def modSharePrice_le.stmt (a : IncAxes) (ha : a.Valid) (hok : PriceTestOK a)
    {f : FiniteTensorClass ℂ →+* ℝ} (Z : ZhouPlacement f) (_ :
    ∃ U : Z.X, sharePrice Z.h Z.A Z.B Z.C U a ≤ a.price) :
    Prop := True

set_option linter.unusedVariables false in
/-- **R2c-1 barycenters** (BH II.2.4): in a complete CAT(0) space a positive weighted sum of
squared distances has a unique minimizer. -/
def modCat0_barycenter.stmt {X : Type} [MetricSpace X] [CompleteSpace X] [IsCAT0 X]
    (k : ℕ) (x : Fin k → X) (m : Fin k → ℝ) (hm : ∀ i, 0 < m i) (hk : 0 < k) (_ :
    ∃! O : X, ∀ Y : X, ∑ i, m i * dist O (x i) ^ 2 ≤ ∑ i, m i * dist Y (x i) ^ 2) :
    Prop := True

/-- Dimensions of the sharing pattern at block size `M`: `2^{⌊M·rate⌋}` per group. -/
def ShareDims.ofAxes (a : IncAxes) (M : ℕ) : ShareDims where
  BC := 2 ^ M
  AB := 2 ^ ⌊(M : ℚ) * (a.w - a.m)⌋₊
  AC := 2 ^ ⌊(M : ℚ) * (a.l - a.r)⌋₊
  ACU := 2 ^ ⌊(M : ℚ) * (a.r - a.d)⌋₊
  ABU := 2 ^ ⌊(M : ℚ) * a.m⌋₊
  CU := 2 ^ ⌊(M : ℚ) * a.d⌋₊


/-! ## The primary product (frontier §3) -/

/-- Primary axes from the root masks (`verify_single`): `L, W` and `R = M_o+P_o-ρ`,
`M = P_o+p_a+x_f`, `D = P_o-ρ-p_b`, with `M_f,P_f,M_o,P_o` from the prime-17 quotas. Exact. -/
def modPrimaryAxes : IncAxes where
  l := 116552109832077 / 100000000000000
  w := 75208403669617 / 100000000000000
  r := 4642230797559 / 4000000000000
  m := 8592389438127 / 20000000000000
  d := 12861487886033 / 50000000000000
  price := 219126953412552 / 100000000000000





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
All constants are integers (the parameters scaled by a common denominator `den`); a mass vector is an
integer triple `a` (real masses `a_i / da`).  `Par.Matches a den` says the integers are `den` times
the rational data of the axes `a`.
-/

namespace APSPResearch
namespace Modular
namespace Ck

open E

def z (i : ℕ) : E := var i
def Zs : E := add (add (z 0) (z 1)) (z 2)
def delta : E := mul (mul (sub Zs (z 0)) (sub Zs (z 1))) (sub Zs (z 2))
def S (i : ℕ) : E := mul (mul (z i) (sub Zs (z i))) Zs
def e2 : E := mul (mul (mul (const 2) (z 0)) (z 1)) (z 2)
def T (i : ℕ) : E := sub (mul (const 2) (S i)) e2
def Rr (j k : ℕ) : E := sub (mul (add (z j) (z k)) Zs) (mul (z j) (z k))
def r3 : E := mul (mul (Rr 1 2) (Rr 2 0)) (Rr 0 1)
def sq (x : E) : E := mul x x

/-- Integer data of one price test: parameters scaled by `den` (`c = den`). -/
structure Par where
  price : ℤ
  c : ℤ
  w : ℤ
  l : ℤ
  t : ℤ
  p : ℤ
  q : ℤ


def jE (P : Par) : E :=
  sub (mul (const P.price) delta)
    (add (add (mul (const P.c) (S 0)) (mul (const (P.w - P.p)) (S 1)))
      (mul (const (P.l - P.q)) (S 2)))

def pairE (i : ℕ) : E := mul r3 (add (sq (T i)) (sq e2))
def rI : ℕ → E
  | 0 => Rr 1 2
  | 1 => Rr 2 0
  | _ => Rr 0 1
def diagE (j k : ℕ) : E :=
  mul (mul (mul (mul (z j) (z k)) (mul (T j) (T k))) (rI j)) (rI k)





/-- The integers are `den` times the rational data of `a`. -/
structure Par.Matches (P : Par) (a : IncAxes) (den : ℤ) : Prop where
  price : (P.price : ℚ) = den * a.price
  c : (P.c : ℚ) = den
  w : (P.w : ℚ) = den * a.w
  l : (P.l : ℚ) = den * a.l
  t : (P.t : ℚ) = den * a.t
  p : (P.p : ℚ) = den * a.p
  q : (P.q : ℚ) = den * a.q



theorem jE_real {P : Par} {a : IncAxes} {den : ℤ} (hm : P.Matches a den) (σ : ℕ → ℝ) :
    (jE P).eval σ = den * fJ (σ 0) (σ 1) (σ 2) a := by
  have h1 : (P.price : ℝ) = den * a.price := by exact_mod_cast hm.price
  have h2 : (P.c : ℝ) = den := by exact_mod_cast hm.c
  have h3 : (P.w : ℝ) = den * a.w := by exact_mod_cast hm.w
  have h4 : (P.l : ℝ) = den * a.l := by exact_mod_cast hm.l
  have h5 : (P.p : ℝ) = den * a.p := by exact_mod_cast hm.p
  have h6 : (P.q : ℝ) = den * a.q := by exact_mod_cast hm.q
  simp only [jE, delta, S, Zs, z, E.eval, fJ, fDelta, fS, fZ, Int.cast_sub]
  rw [h1, h2, h3, h4, h5, h6]; ring


end Ck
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
# ModCk: leaf test, bisection tree and soundness for `PriceTestOK`

A certificate is a binary tree. A node `split a b` replaces the cone `V` by the two cones
`child V a b` (vertex `b` becomes `V_a + V_b`, the others are doubled) and `child V b a`.
A leaf of kind `0` is accepted when the dense form has nonnegative coefficients on the cone; a leaf of
kind `n+1` when the form `J` and the form of mass vector `n` do.  The coefficient test is the Kronecker
digit test of `ModCkKron`.
-/

namespace APSPResearch
namespace Modular
namespace Ck

open MvPolynomial

/-- Cone vertices `V v k` (vertex `v`, coordinate `k`), natural numbers. -/
abbrev Cone := ℕ → ℕ → ℕ

def Cone.root : Cone := fun v k => if v = k then 1 else 0


/-- Kernel test: every coefficient of `e(V^T u)` is `≥ 0`. -/
def leafOK (e : E) (V : Cone) : Bool :=
  match e.hdeg with
  | none => false
  | some d =>
    decide (d ≤ 12) &&
    (let bd := e.bnd (fun k => V 0 k + V 1 k + V 2 k)
     let W := Nat.log2 bd + 2
     let xs : ℕ → ℤ := fun k => (V 0 k : ℤ) * 2 ^ (13 * W) + (V 1 k : ℤ) * 2 ^ W + (V 2 k : ℤ)
     (e.evalZ xs + (biasN W 169 : ℤ)).toNat &&& biasN W 169 == biasN W 169)

/-- `z_k = Σ_v u_v V_{v k}`. -/
def zr (u : ℕ → ℝ) (V : Cone) (k : ℕ) : ℝ := u 0 * V 0 k + u 1 * V 1 k + u 2 * V 2 k

noncomputable def sig (V : Cone) (k : ℕ) : P3 :=
  C (V 0 k : ℤ) * X 0 + C (V 1 k : ℤ) * X 1 + C (V 2 k : ℤ) * X 2

theorem eval_ringHom {R : Type*} [CommRing R] (φ : P3 →+* R) (σ : ℕ → P3) (e : E) :
    φ (e.eval σ) = e.eval (fun k => φ (σ k)) := by
  induction e <;> simp_all [E.eval]

theorem sig_homog (V : Cone) (k : ℕ) : (sig V k).IsHomogeneous 1 := by
  unfold sig
  have h : ∀ (c : ℤ) (i : Fin 3), (C c * X i : P3).IsHomogeneous 1 := by
    intro c i
    have := (isHomogeneous_C (σ := Fin 3) (R := ℤ) c).mul (isHomogeneous_X ℤ i)
    simpa using this
  exact ((h _ 0).add (h _ 1)).add (h _ 2)

theorem l1_C_mul_X_le (c : ℤ) (i : Fin 3) : l1 (C c * X i : P3) ≤ c.natAbs := by
  have : (C c * X i : P3) = monomial (Finsupp.single i 1) c := by
    rw [X, C_mul_monomial]; simp
  rw [this]; exact l1_monomial_le _ _

theorem l1_sig_le (V : Cone) (k : ℕ) : l1 (sig V k) ≤ V 0 k + V 1 k + V 2 k := by
  unfold sig
  refine (l1_add_le _ _).trans (Nat.add_le_add ((l1_add_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
  · simpa using l1_C_mul_X_le (V 0 k : ℤ) 0
  · simpa using l1_C_mul_X_le (V 1 k : ℤ) 1
  · simpa using l1_C_mul_X_le (V 2 k : ℤ) 2

theorem nonneg_eval (G : P3) (hG : ∀ α, 0 ≤ G.coeff α) (u : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    0 ≤ aeval u G := by
  rw [aeval_def, eval₂_eq']
  apply Finset.sum_nonneg; intro α _
  apply mul_nonneg
  · simpa using (show (0 : ℝ) ≤ ((G.coeff α : ℤ) : ℝ) by exact_mod_cast hG α)
  · exact Finset.prod_nonneg (fun i _ => pow_nonneg (hu i) _)


end Ck
end Modular
end APSPResearch

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction

namespace SphericalPerceptronFreeEnergy

abbrev Time := unitInterval
abbrev BrownianPath := C(ℝ≥0, ℝ)

instance : MeasurableSpace BrownianPath := borel BrownianPath
instance : BorelSpace BrownianPath := ⟨rfl⟩

abbrev Spin (N : ℕ) := EuclideanSpace ℝ (Fin N)

def patternCount (α : ℝ) (N : ℕ) : ℕ := ⌊α * (N : ℝ)⌋₊
abbrev Patterns (α : ℝ) (N : ℕ) := Fin (patternCount α N) → Fin N → ℝ


def unitSphereLaw (N : ℕ) : Measure (Metric.sphere (0 : Spin N) 1) :=
  let s := (volume : Measure (Spin N)).toSphere
  (s Set.univ)⁻¹ • s

def sphereLaw (N : ℕ) : Measure (Spin N) :=
  (unitSphereLaw N).map fun x => Real.sqrt (N : ℝ) • x.val





structure Trial where
  toFun : Time → ℝ
  monotone : Monotone toFun
  measurable : Measurable toFun
  nonneg : ∀ t, 0 ≤ toFun t
  le_one : ∀ t, toFun t ≤ 1

instance : CoeFun Trial (fun _ => Time → ℝ) := ⟨Trial.toFun⟩

def timeLaw : Measure Time := Measure.comap Subtype.val volume

def tailIntegral (m : Trial) (t : Time) : ℝ :=
  ∫ s in Set.Ici t, m s ∂timeLaw

def entropy (m : Trial) : ℝ≥0∞ :=
  (∫⁻ t, (ENNReal.ofReal (tailIntegral m t))⁻¹ -
    (ENNReal.ofReal (1 - (t : ℝ)))⁻¹ ∂timeLaw) / 2

def brownianEval (t : ℝ≥0) (ω : BrownianPath) : ℝ := ω t

@[instance_reducible] def nullSigma (P : Measure BrownianPath) : MeasurableSpace BrownianPath :=
  MeasurableSpace.generateFrom {s | P s = 0}

@[instance_reducible] def usualBrownianSigma (P : Measure BrownianPath) (t : Time) :
    MeasurableSpace BrownianPath :=
  ⨅ s : {s : ℝ≥0 // (t : ℝ) < s},
    (⨆ r : {r : ℝ≥0 // r ≤ s.val},
      MeasurableSpace.comap (brownianEval r.val) (borel ℝ)) ⊔ nullSigma P


def controlCost (P : Measure BrownianPath) (m : Trial)
    (v : Time → BrownianPath → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (m t * v t ω ^ 2) ∂timeLaw ∂P

def controlPayoff (P : Measure BrownianPath) (f : ℝ →ᵇ ℝ) (m : Trial)
    (v : Time → BrownianPath → ℝ) : ℝ :=
  (∫ ω, f (brownianEval 1 ω + ∫ t, m t * v t ω ∂timeLaw) ∂P) -
    (controlCost P m v).toReal / 2



end SphericalPerceptronFreeEnergy

end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped InnerProductSpace
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]




abbrev FiniteOverlap (L : Type*) := ℕ → ℕ → L
abbrev FiniteBlock (L : Type*) (n : ℕ) := Fin n → Fin n → L

















def finitePointMeasure {S : Type*} [MeasurableSpace S] (n : ℕ) (x : Fin n → S) : Measure S :=
  ∑ i : Fin n, Measure.dirac (x i)

@[fun_prop] lemma finitePointMeasure_measurable {S : Type*} [MeasurableSpace S] (n : ℕ) :
    Measurable (finitePointMeasure (S := S) n) := by
  unfold finitePointMeasure
  fun_prop

def finitePoissonLaw {S : Type*} [MeasurableSpace S] (r : ℝ≥0) (ν : Measure S) :
    Measure (Measure S) :=
  Measure.sum fun n : ℕ =>
    poissonMeasure r {n} • (Measure.pi fun _ : Fin n => ν).map (finitePointMeasure n)

instance finitePoissonLaw_probability {S : Type*} [MeasurableSpace S]
    (r : ℝ≥0) (ν : Measure S) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (finitePoissonLaw r ν) := by
  constructor
  rw [finitePoissonLaw,Measure.sum_apply _ MeasurableSet.univ]
  have hmass (n : ℕ) : ((Measure.pi fun _ : Fin n => ν).map (finitePointMeasure n)) univ = 1 := by
    rw [Measure.map_apply (finitePointMeasure_measurable n) MeasurableSet.univ,
      preimage_univ,measure_univ]
  simp only [Measure.smul_apply,hmass,smul_eq_mul,mul_one]
  have hh := hasSum_one_poissonMeasure r
  simp_rw [poissonMeasure_singleton]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hh.summable,hh.tsum_eq]
  norm_num

def expNegENNReal (u : ℝ≥0∞) : ℝ := (EReal.exp (-(u : EReal))).toReal


lemma expNegENNReal_continuous : Continuous expNegENNReal := by
  have hc : Continuous (fun u : ℝ≥0∞ => EReal.exp (-(u : EReal))) := ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal.neg
  rw [continuous_iff_continuousAt]
  intro u
  apply (ENNReal.continuousAt_toReal ?_).comp hc.continuousAt
  apply ne_of_lt
  exact lt_of_le_of_lt (EReal.exp_le_one_iff.mpr
    (EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg u))) ENNReal.one_lt_top

end SphericalPerceptronFreeEnergy
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped InnerProductSpace
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

@[simp] theorem timeLaw_eq_volume : timeLaw = (volume : Measure Time) := rfl

instance : IsProbabilityMeasure timeLaw := by
  rw [timeLaw_eq_volume]
  infer_instance

instance : NullSingletonClass timeLaw := by
  rw [timeLaw_eq_volume]
  infer_instance


@[simp] theorem controlCost_zero (P : Measure BrownianPath) (m : Trial) :
    controlCost P m (fun _ _ => 0) = 0 := by
  simp [controlCost]

@[simp] theorem controlPayoff_zero (P : Measure BrownianPath) (f : ℝ →ᵇ ℝ) (m : Trial) :
    controlPayoff P f m (fun _ _ => 0) = ∫ ω, f (brownianEval 1 ω) ∂P := by
  simp [controlPayoff]









def oneTrial : Trial where
  toFun := fun _ => 1
  monotone := monotone_const
  measurable := measurable_const
  nonneg := fun _ => zero_le_one
  le_one := fun _ => le_rfl

@[simp] theorem oneTrial_apply (t : Time) : oneTrial t = 1 := rfl

@[simp] theorem tailIntegral_oneTrial (t : Time) :
    tailIntegral oneTrial t = 1 - (t : ℝ) := by
  simp [tailIntegral, Measure.real, ENNReal.toReal_ofReal, sub_nonneg.mpr t.2.2]

@[simp] theorem entropy_oneTrial : entropy oneTrial = 0 := by
  simp [entropy]

instance (N : ℕ) : IsProbabilityMeasure (unitSphereLaw (N + 1)) := by
  have : NeZero ((volume : Measure (Spin (N + 1))).toSphere) :=
    ⟨Measure.toSphere_ne_zero volume⟩
  unfold unitSphereLaw
  infer_instance

instance (N : ℕ) : IsProbabilityMeasure (sphereLaw (N + 1)) := by
  unfold sphereLaw
  exact Measure.isProbabilityMeasure_map (Continuous.aemeasurable (by fun_prop))













section ProductVariance
variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]




end ProductVariance

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Nonempty X]
  (μ : Measure X) [IsProbabilityMeasure μ]






end SphericalPerceptronFreeEnergy
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped InnerProductSpace
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]









@[instance_reducible] def rawBrownianSigma (s : ℝ≥0) : MeasurableSpace BrownianPath :=
  ⨆ r : {r : ℝ≥0 // r ≤ s},
    MeasurableSpace.comap (brownianEval r.val) (borel ℝ)



























end SphericalPerceptronFreeEnergy
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped InnerProductSpace
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]












lemma bounded_real_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (C : ℝ) (hC : ∀ᵐ ω ∂P, |Y ω| ≤ C) : Integrable Y P := by
  exact (integrable_const C).mono' hY.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hC)

lemma boundedContinuousFunction_integrable_comp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (f : ℝ →ᵇ ℝ) {X : Ω → ℝ}
    (hX : AEMeasurable X P) : Integrable (fun ω => f (X ω)) P := by
  exact bounded_real_integrable (f.continuous.measurable.comp_aemeasurable hX) ‖f‖
    (Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (X ω))




def gaussianAverage (s : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, f (x + z) ∂gaussianReal 0 s

lemma gaussianAverage_integrable (s : ℝ≥0) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    Integrable (fun z => f (x + z)) (gaussianReal 0 s) :=
  boundedContinuousFunction_integrable_comp f (by fun_prop)

lemma gaussianAverage_abs_le (s : ℝ≥0) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    |gaussianAverage s f x| ≤ ‖f‖ := by
  simpa [gaussianAverage, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := gaussianReal 0 s)
      (Filter.Eventually.of_forall fun z => f.norm_coe_le_norm (x+z))

lemma gaussianAverage_continuous (s : ℝ≥0) (f : ℝ →ᵇ ℝ) :
    Continuous (gaussianAverage s f) := by
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · intro x; exact (gaussianAverage_integrable s f x).aestronglyMeasurable
  · intro x; exact Filter.Eventually.of_forall fun z => f.norm_coe_le_norm (x+z)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun z => f.continuous.comp (continuous_id.add continuous_const)

def gaussianAverageBCF (s : ℝ≥0) (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨gaussianAverage s f, gaussianAverage_continuous s f⟩
    (2*‖f‖) (by
      intro x y
      change |gaussianAverage s f x - gaussianAverage s f y| ≤ 2 * ‖f‖
      exact (abs_sub _ _).trans (by linarith [gaussianAverage_abs_le s f x, gaussianAverage_abs_le s f y]))

@[simp] lemma gaussianAverageBCF_coe (s : ℝ≥0) (f : ℝ →ᵇ ℝ) :
    (gaussianAverageBCF s f : ℝ → ℝ) = gaussianAverage s f := rfl

@[simp] lemma gaussianAverage_zero (f : ℝ →ᵇ ℝ) (x : ℝ) :
    gaussianAverage 0 f x = f x := by simp [gaussianAverage]




lemma exp_bcf_bound (d : ℝ) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    |Real.exp (d * f x)| ≤ Real.exp (|d| * ‖f‖) := by
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    d * f x ≤ |d * f x| := le_abs_self _
    _ = |d| * |f x| := abs_mul _ _
    _ ≤ |d| * ‖f‖ := mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x) (abs_nonneg d)

def expBCF (d : ℝ) (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => Real.exp (d*f x), by fun_prop⟩
    (2 * Real.exp (|d| * ‖f‖)) (by
      intro x y; change |Real.exp (d * f x) - Real.exp (d * f y)| ≤ 2 * Real.exp (|d| * ‖f‖)
      exact (abs_sub _ _).trans (by linarith [exp_bcf_bound d f x, exp_bcf_bound d f y]))

@[simp] lemma expBCF_apply (d : ℝ) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    expBCF d f x = Real.exp (d * f x) := rfl

lemma gaussianAverage_exp_pos (s : ℝ≥0) (d : ℝ) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    0 < gaussianAverage s (expBCF d f) x := by
  apply integral_pos_iff_support_of_nonneg (fun z => (Real.exp_pos (d*f (x+z))).le)
    (gaussianAverage_integrable s (expBCF d f) x) |>.mpr
  simpa only [Function.support, expBCF_apply, ne_eq, Real.exp_ne_zero, not_false_eq_true,
    Set.ofPred_true, measure_univ] using (zero_lt_one : (0 : ℝ≥0∞) < 1)

lemma gaussianAverage_exp_bounds (s : ℝ≥0) (d : ℝ) (hd : 0 ≤ d) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    Real.exp (-d*‖f‖) ≤ gaussianAverage s (expBCF d f) x ∧
      gaussianAverage s (expBCF d f) x ≤ Real.exp (d*‖f‖) := by
  have hf : ∀ z, |f (x+z)| ≤ ‖f‖ := fun z => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (x+z)
  constructor
  · have hi := integral_mono (integrable_const (Real.exp (-d*‖f‖)))
      (gaussianAverage_integrable s (expBCF d f) x) (fun z =>
        Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hf z)).1]))
    simpa only [gaussianAverage, integral_const, probReal_univ, smul_eq_mul, one_mul] using hi
  · have hi := integral_mono (gaussianAverage_integrable s (expBCF d f) x)
      (integrable_const (Real.exp (d*‖f‖))) (fun z =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hf z)).2 hd))
    simpa only [gaussianAverage, integral_const, probReal_univ, smul_eq_mul, one_mul] using hi

def heatLog (s : ℝ≥0) (d : ℝ≥0) (f : ℝ →ᵇ ℝ) (x : ℝ) : ℝ :=
  if d = 0 then gaussianAverage s f x else (d : ℝ)⁻¹ * Real.log (gaussianAverage s (expBCF d f) x)

lemma heatLog_abs_le (s d : ℝ≥0) (f : ℝ →ᵇ ℝ) (x : ℝ) : |heatLog s d f x| ≤ ‖f‖ := by
  unfold heatLog
  split_ifs with hd
  · exact gaussianAverage_abs_le s f x
  have hd' : (0 : ℝ) < d := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hd)
  obtain ⟨hlo,hhi⟩ := gaussianAverage_exp_bounds s d d.coe_nonneg f x
  have hz := gaussianAverage_exp_pos s d f x
  have hl := Real.log_le_log (Real.exp_pos _) hlo
  have hu := Real.log_le_log hz hhi
  rw [Real.log_exp] at hl hu
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hd'.le),
    mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hd'.le), inv_mul_cancel₀ hd'.ne']

end SphericalPerceptronFreeEnergy
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped InnerProductSpace
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma heatLog_continuous (s d : ℝ≥0) (f : ℝ →ᵇ ℝ) : Continuous (heatLog s d f) := by
  change Continuous (fun x => heatLog s d f x)
  by_cases hd : d = 0
  · simpa [heatLog, hd] using gaussianAverage_continuous s f
  · have hh := (gaussianAverage_continuous s (expBCF d f)).log (fun x => (gaussianAverage_exp_pos s d f x).ne')
    simpa only [heatLog, hd, ↓reduceIte] using hh.const_mul (d : ℝ)⁻¹

def heatLogBCF (s d : ℝ≥0) (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨heatLog s d f, heatLog_continuous s d f⟩
    (2*‖f‖) (by
      intro x y; change |heatLog s d f x - heatLog s d f y| ≤ 2 * ‖f‖
      exact (abs_sub _ _).trans (by linarith [heatLog_abs_le s d f x, heatLog_abs_le s d f y]))

@[simp] lemma heatLogBCF_coe (s d : ℝ≥0) (f : ℝ →ᵇ ℝ) :
    (heatLogBCF s d f : ℝ → ℝ) = heatLog s d f := rfl




structure Jet3 where
  f : ℝ →ᵇ ℝ
  d1 : ℝ →ᵇ ℝ
  d2 : ℝ →ᵇ ℝ
  d3 : ℝ →ᵇ ℝ
  has1 : ∀ x, HasDerivAt (f : ℝ → ℝ) (d1 x) x
  has2 : ∀ x, HasDerivAt (d1 : ℝ → ℝ) (d2 x) x
  has3 : ∀ x, HasDerivAt (d2 : ℝ → ℝ) (d3 x) x






lemma inv_bcf_bound {g : ℝ →ᵇ ℝ} {c : ℝ} (hc : 0 < c) (hg : ∀ x, c ≤ g x) (x : ℝ) :
    |(g x)⁻¹| ≤ c⁻¹ := by
  rw [abs_of_pos (inv_pos.mpr (hc.trans_le (hg x)))]
  exact inv_anti₀ hc (hg x)

def invBCF (g : ℝ →ᵇ ℝ) (c : ℝ) (hc : 0 < c) (hg : ∀ x, c ≤ g x) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (g x)⁻¹, g.continuous.inv₀ (fun x => (hc.trans_le (hg x)).ne')⟩
    (2*c⁻¹) (by
      intro x y; change |(g x)⁻¹ - (g y)⁻¹| ≤ 2*c⁻¹
      exact (abs_sub _ _).trans (by linarith [inv_bcf_bound hc hg x, inv_bcf_bound hc hg y]))

@[simp] lemma invBCF_apply (g : ℝ →ᵇ ℝ) (c : ℝ) (hc : 0 < c) (hg : ∀ x, c ≤ g x) (x : ℝ) :
    invBCF g c hc hg x = (g x)⁻¹ := rfl














end SphericalPerceptronFreeEnergy
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace
open scoped Pointwise
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped RealInnerProductSpace MatrixOrder

abbrev CovarianceMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] := {C : Matrix ι ι ℝ // C.PosSemidef}

instance covarianceMatrixMeasurableSpace (ι : Type*) [Fintype ι] [DecidableEq ι] :
    MeasurableSpace (CovarianceMatrix ι) :=
  inferInstanceAs (MeasurableSpace {C : ι → ι → ℝ // Matrix.PosSemidef C})

instance covarianceMatrixBorelSpace (ι : Type*) [Fintype ι] [DecidableEq ι] :
    BorelSpace (CovarianceMatrix ι) :=
  inferInstanceAs (BorelSpace {C : ι → ι → ℝ // Matrix.PosSemidef C})





section GaussianRows
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]





end GaussianRows









open TopologicalSpace

abbrev CompactOverlap := Set.Icc (-1 : ℝ) 1
abbrev CompactJointOverlap := CompactOverlap × unitInterval
abbrev CompactArray (K : Type*) := ℕ → ℕ → K
abbrev CompactBlock (K : Type*) (n : ℕ) := Fin n → Fin n → K









open scoped Polynomial










end SphericalPerceptronFreeEnergy

end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace
open scoped Pointwise
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped RealInnerProductSpace MatrixOrder
open TopologicalSpace
open scoped Polynomial















open scoped ContDiff

def Jet3.ofCompactSmooth (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : Jet3 := by
  have h1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp h1).2
  have h3 : ContDiff ℝ ∞ (deriv (deriv (deriv f))) := (contDiff_infty_iff_deriv.mp h2).2
  exact {
    f := ofCompactSupport f hf.continuous hs
    d1 := ofCompactSupport (deriv f) h1.continuous hs.deriv
    d2 := ofCompactSupport (deriv (deriv f)) h2.continuous hs.deriv.deriv
    d3 := ofCompactSupport (deriv (deriv (deriv f))) h3.continuous hs.deriv.deriv.deriv
    has1 := fun x => (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt
    has2 := fun x => (h1.differentiable (by norm_num)).differentiableAt.hasDerivAt
    has3 := fun x => (h2.differentiable (by norm_num)).differentiableAt.hasDerivAt }

@[simp] lemma Jet3.ofCompactSmooth_apply (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (x : ℝ) : (Jet3.ofCompactSmooth f hf hs).f x = f x := rfl






abbrev RadialSpace (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

def radialNormalizer (n : ℕ) : ℝ := ((2*Real.pi)^(((n+1 : ℕ) : ℝ)/2))⁻¹

def canonicalRadialDensity (n : ℕ) (b : ℝ) (x : RadialSpace n) : ℝ :=
  radialNormalizer n * Real.exp (-(b/2)*‖x‖^2)

def canonicalRadialMass (n : ℕ) (b : ℝ) : Measure (RadialSpace n) :=
  volume.withDensity (fun x => ENNReal.ofReal (canonicalRadialDensity n b x))

lemma radialNormalizer_pos (n : ℕ) : 0 < radialNormalizer n := by
  unfold radialNormalizer
  positivity

lemma canonicalRadialDensity_pos (n : ℕ) (b : ℝ) (x : RadialSpace n) :
    0 < canonicalRadialDensity n b x := mul_pos (radialNormalizer_pos n) (Real.exp_pos _)

lemma canonicalRadialDensity_continuous (n : ℕ) (b : ℝ) :
    Continuous (canonicalRadialDensity n b) := by unfold canonicalRadialDensity; fun_prop

lemma integrable_exp_neg_norm_sq (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : RadialSpace n => Real.exp (-(b/2)*‖x‖^2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := ((b/2 : ℝ) : ℂ)) (by simpa using half_pos hb) 0 (0 : RadialSpace n)).re
  convert h using 1
  ext x
  simp only [zero_mul,add_zero,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_neg,
    ]
  exact (Complex.exp_ofReal_re _).symm

lemma canonicalRadialDensity_integrable (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (canonicalRadialDensity n b) :=
  (integrable_exp_neg_norm_sq n hb).const_mul _

lemma canonicalRadialDensity_integral (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ x, canonicalRadialDensity n b x) = b ^ (-((n+1 : ℕ) : ℝ)/2) := by
  simp only [canonicalRadialDensity]
  rw [integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos hb)]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [show Real.pi/(b/2) = (2*Real.pi)/b by ring,Real.div_rpow (by positivity) hb.le]
  unfold radialNormalizer
  rw [show -((n+1 : ℕ) : ℝ)/2 = -(((n+1 : ℕ) : ℝ)/2) by ring, Real.rpow_neg hb.le]
  field_simp

instance (n : ℕ) : IsProbabilityMeasure (canonicalRadialMass n 1) := by
  constructor
  rw [canonicalRadialMass,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal
      (canonicalRadialDensity_integrable n (by norm_num : (0:ℝ)<1))
      (Eventually.of_forall fun x => (canonicalRadialDensity_pos n 1 x).le),
    canonicalRadialDensity_integral n (by norm_num : (0:ℝ)<1)]
  simp



end SphericalPerceptronFreeEnergy

end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Arithmetic

inductive Gate (F Input Register : Type*) where
  | constant : F → Gate F Input Register
  | input : Input → Gate F Input Register
  | add : Register → Register → Gate F Input Register
  | sub : Register → Register → Gate F Input Register
  | mul : Register → Register → Gate F Input Register

namespace Gate

variable {F Input Register : Type*}

def cost : Gate F Input Register → ℕ
  | .constant _ => 0
  | .input _ => 0
  | .add _ _ => 1
  | .sub _ _ => 1
  | .mul _ _ => 1

def eval [Field F] (inputs : Input → F) (registers : Register → F) :
    Gate F Input Register → F
  | .constant z => z
  | .input i => inputs i
  | .add i j => registers i + registers j
  | .sub i j => registers i - registers j
  | .mul i j => registers i * registers j

abbrev eval.match_1 := @cost.match_1

end Gate

inductive Program (F Input : Type*) : ℕ → Type _ where
  | nil : Program F Input 0
  | step {r : ℕ} : Program F Input r → Gate F Input (Fin r) → Program F Input (r + 1)

namespace Program

variable {F Input : Type*}

def eval [Field F] : {r : ℕ} → Program F Input r → (Input → F) → Fin r → F
  | 0, .nil, _ => Fin.elim0
  | _ + 1, .step p g, inputs =>
    Fin.cases (g.eval inputs (p.eval inputs)) (p.eval inputs)

def cost : {r : ℕ} → Program F Input r → ℕ
  | 0, .nil => 0
  | _ + 1, .step p g => p.cost + g.cost

end Program

abbrev MatrixInput (a b c : ℕ) := (Fin a × Fin b) ⊕ (Fin b × Fin c)

def matrixInputs {F : Type*} {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) F) (B : Matrix (Fin b) (Fin c) F) :
    MatrixInput a b c → F
  | .inl (i, j) => A i j
  | .inr (j, k) => B j k

structure MatrixAlgorithm (F : Type*) (a b c : ℕ) where
  registers : ℕ
  program : Program F (MatrixInput a b c) registers
  output : Fin a → Fin c → Fin registers

namespace MatrixAlgorithm

variable {F : Type*} [Field F] {a b c : ℕ}

def eval (P : MatrixAlgorithm F a b c)
    (A : Matrix (Fin a) (Fin b) F) (B : Matrix (Fin b) (Fin c) F) :
    Matrix (Fin a) (Fin c) F :=
  fun i k => P.program.eval (matrixInputs A B) (P.output i k)

def Correct (P : MatrixAlgorithm F a b c) : Prop :=
  ∀ (A : Matrix (Fin a) (Fin b) F) (B : Matrix (Fin b) (Fin c) F), P.eval A B = A * B

def cost (P : MatrixAlgorithm F a b c) : ℕ := P.program.cost

end MatrixAlgorithm

/-- Positive slack, one uniform constant, and a correct program at every size. -/
def AdmissibleExponent (F : Type*) [Field F] (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∃ P : MatrixAlgorithm F n n n,
      P.Correct ∧ (P.cost : ℝ) ≤ C * (n : ℝ) ^ (τ + ε)

def omega (F : Type*) [Field F] : ℝ := sInf {τ : ℝ | AdmissibleExponent F τ}

/-- The inner dimension of an `n × n^k` by `n^k × n` multiplication. -/
def innerSize (n : ℕ) (k : ℝ) : ℕ := ⌈(n : ℝ) ^ k⌉₊




end MatrixMultiplication.Arithmetic

end

end OAI

end
end

section

@[expose] public section


/-!
# Shared-Row Exact Rational Rate Ledger: Moments and Data Structures
-/

namespace APSPResearch
namespace Modular

def srScale : ℕ := 1 <<< 82

def srPort : ℚ := 34 / 100

def srEps : ℚ := 1 / 1000000000

def srUp (num den : ℕ) : ℕ :=
  (num + den - 1) / den

def srBitLen (n : ℕ) : ℕ :=
  if n == 0 then 0 else Nat.log2 n + 1

def srLnTicksLoop (fuel i stepLo stepHi lo hi lower upper : ℕ) : ℕ × ℕ :=
  match fuel with
  | 0 => (2 * lower, 2 * upper + 1)
  | fuel' + 1 =>
    srLnTicksLoop fuel' (i + 2) stepLo stepHi
      (lo * stepLo / srScale) (srUp (hi * stepHi) srScale)
      (lower + lo / i) (upper + srUp hi i)

def srLnTicks (p q : ℕ) : ℕ × ℕ :=
  let lo0 := srScale * (p - q) / (p + q)
  let hi0 := srUp (srScale * (p - q)) (p + q)
  let stepLo := lo0 * lo0 / srScale
  let stepHi := srUp (hi0 * hi0) srScale
  srLnTicksLoop 32 1 stepLo stepHi lo0 hi0 0 0

def srLn2Lo : ℕ := 3351854093488004965279600
def srLn2Hi : ℕ := 3351854093488004965279667

theorem srLn2Lo_eq : srLn2Lo = (srLnTicks 2 1).1 := by decide +kernel
theorem srLn2Hi_eq : srLn2Hi = (srLnTicks 2 1).2 := by decide +kernel

/-- Lower bound on `log₂(v)` for positive rational `v` (`moments.lg`). -/
def srLg (v : ℚ) : ℚ :=
  let p0 := v.num.toNat
  let q0 := v.den
  let shift0 : ℤ := (srBitLen p0 : ℤ) - (srBitLen q0 : ℤ)
  let p1 := if shift0 < 0 then p0 <<< (-shift0).toNat else p0
  let q1 := if shift0 > 0 then q0 <<< shift0.toNat else q0
  let (shift, p2) := if p1 < q1 then (shift0 - 1, p1 * 2) else (shift0, p1)
  let lower := (srLnTicks p2 q1).1
  (shift : ℚ) + ((lower * srScale / srLn2Hi : ℕ) : ℚ) / (srScale : ℚ)

def srFactorLoop (fuel j x term total : ℕ) : ℕ :=
  match fuel with
  | 0 => srUp (srScale * srScale) total
  | fuel' + 1 =>
    let term' := (term * x) / (j * srScale)
    srFactorLoop fuel' (j + 1) x term' (total + term')

/-- Numerator of `srFactor t` over `srScale` (`moments.factor`). -/
def srFactorNum (t : ℚ) : ℕ :=
  let x : ℕ := (t.num.toNat * srLn2Lo) / t.den
  srFactorLoop 24 1 x srScale srScale

/-- Upper bound on `2^(-t)` for `0 ≤ t ≤ 1` (`moments.factor`). -/
def srFactor (t : ℚ) : ℚ :=
  (srFactorNum t : ℚ) / (srScale : ℚ)

def srEntropy (a b : ℚ) : ℚ :=
  a * srLg ((a + b) / a) + b * srLg ((a + b) / b)

/-- Uniform unlike permutations lower bound (`moments.chi`). -/
def srChi (m f t : ℚ) (shared : ℚ := 0) : ℚ :=
  if t == 0 then 0
  else
    let b := srFactor t
    let u := m + shared
    let r := b * (m - f) + shared
    let disc := r * r + 4 * b * u * f
    let radNat := Nat.sqrt ((srScale * srScale * disc.num.toNat) / disc.den)
    let denom := (radNat : ℚ) / (srScale : ℚ) + r
    let zRaw := (srScale : ℚ) * (2 * f) / denom
    let z := ((zRaw.num.toNat / zRaw.den : ℕ) : ℚ) / (srScale : ℚ)
    srEntropy u f + m * srLg (1 / (1 + b * z)) +
      (f + shared) * srLg (1 / (1 + z)) + f * srLg z

/-- Precomputed upper bounds on `(srFactor t)^k * srScale` for `k = 0..q`. -/
def srPowTable (q bNum : ℕ) : List ℕ :=
  let rec go (rem cur : ℕ) (acc : List ℕ) : List ℕ :=
    match rem with
    | 0 => acc.reverse
    | rem' + 1 => go rem' (srUp (cur * bNum) srScale) (cur :: acc)
  go (q + 1) srScale []

/-- Cycle polynomial coefficients for a uniform shift of a prime cycle (`moments.cycle`). -/
def srCycle (t : ℚ) (q : ℕ) : List ℚ :=
  let bPows := srPowTable q (srFactorNum t)
  let middle := (List.range (q - 1)).map fun j0 =>
    let j := j0 + 1
    let aMax := min j (q - j)
    let numSum := (List.range aMax).foldl (fun acc a0 =>
      let a := a0 + 1
      let runs := q * Nat.choose (j - 1) (a - 1) * Nat.choose (q - j - 1) (a - 1) / a
      let bPow := bPows.getD a srScale
      acc + runs * (srScale + (q - 1) * bPow)) 0
    (srUp numSum q : ℚ) / (srScale : ℚ)
  (1 : ℚ) :: (middle ++ [1])

/-- Prime-cycle lower bound (`moments.psi`). -/
def srPsi (m f t : ℚ) (q : ℕ) (z : ℚ) : ℚ :=
  let poly := (srCycle t q).reverse.foldl (fun acc a => z * acc + a) 0
  srEntropy m f + f * srLg z + ((m + f) / (q : ℚ)) * srLg (1 / poly)

/-- Free rate for prime `q` (`moments.free_rate`). -/
def srFreeRate (q : ℕ) : ℚ :=
  let pow2 := 1 <<< (q - 1)
  srLg (((q * pow2 : ℕ) : ℚ) / ((pow2 + q - 1 : ℕ) : ℚ)) / (q : ℚ)

def srMaskBits (q mask : ℕ) : List ℕ :=
  (List.range q).filter fun j => mask.testBit j

def srPopCount (q mask : ℕ) : ℕ :=
  (srMaskBits q mask).length

/-- SWAR popcount for up to 32-bit masks (`q ≤ 31`). -/
def srPopCount32 (x : ℕ) : ℕ :=
  let x := x - ((x >>> 1) &&& 0x55555555)
  let x := (x &&& 0x33333333) + ((x >>> 2) &&& 0x33333333)
  let x := (x + (x >>> 4)) &&& 0x0f0f0f0f
  let x := x + (x >>> 8)
  (x + (x >>> 16)) &&& 0x3f

/-- Multiply bit positions of `sBits` by `a (mod q)` to produce a `q`-bit mask. -/
def srScaleMask (q : ℕ) (sBits : List ℕ) (a : ℕ) : ℕ :=
  sBits.foldl (fun acc j => acc ||| (1 <<< ((a * j) % q))) 0

def srThetaLoop1B (q allMask notR uA : ℕ) (bp : List ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | b + 1, acc =>
    let u := ((uA <<< b) ||| (uA >>> (q - b))) &&& allMask
    let cnt := srPopCount32 (u &&& notR)
    srThetaLoop1B q allMask notR uA bp b (acc + bp.getD cnt 0)

def srThetaLoop1A (q allMask notR : ℕ) (sBits : List ℕ) (bp : List ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | a + 1, acc =>
    let uA := srScaleMask q sBits (a + 1)
    let acc' := srThetaLoop1B q allMask notR uA bp q acc
    srThetaLoop1A q allMask notR sBits bp a acc'

def srThetaLoop2B (q allMask notR uA : ℕ) (bp1 bp2 : List ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, acc1, acc2 => (acc1, acc2)
  | b + 1, acc1, acc2 =>
    let u := ((uA <<< b) ||| (uA >>> (q - b))) &&& allMask
    let cnt := srPopCount32 (u &&& notR)
    srThetaLoop2B q allMask notR uA bp1 bp2 b (acc1 + bp1.getD cnt 0) (acc2 + bp2.getD cnt 0)

def srThetaLoop2A (q allMask notR : ℕ) (sBits : List ℕ) (bp1 bp2 : List ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, acc1, acc2 => (acc1, acc2)
  | a + 1, acc1, acc2 =>
    let uA := srScaleMask q sBits (a + 1)
    let (acc1', acc2') := srThetaLoop2B q allMask notR uA bp1 bp2 q acc1 acc2
    srThetaLoop2A q allMask notR sBits bp1 bp2 a acc1' acc2'

/-- Evaluate `theta(q, r, s, joint, t)` numerators simultaneously for a list of `bPows`. -/
def srThetaNums (q r : ℕ) (sBits : List ℕ) (joint : Bool) (bPowsList : List (List ℕ)) : List ℕ :=
  let allMask := (1 <<< q) - 1
  let notR := allMask ^^^ r
  let totalCnt := if joint then q else q * (q - 1)
  match bPowsList with
  | [bp1] =>
    let s1 :=
      if joint then srThetaLoop1B q allMask notR (srScaleMask q sBits 1) bp1 q 0
      else srThetaLoop1A q allMask notR sBits bp1 (q - 1) 0
    [srUp s1 totalCnt]
  | [bp1, bp2] =>
    let (s1, s2) :=
      if joint then srThetaLoop2B q allMask notR (srScaleMask q sBits 1) bp1 bp2 q 0 0
      else srThetaLoop2A q allMask notR sBits bp1 bp2 (q - 1) 0 0
    [srUp s1 totalCnt, srUp s2 totalCnt]
  | _ =>
    let aList := if joint then [1] else (List.range (q - 1)).map (· + 1)
    let bList := List.range q
    let init := bPowsList.map fun _ => 0
    let sums := aList.foldl (fun accA a =>
      let uA := srScaleMask q sBits a
      bList.foldl (fun accB b =>
        let u := ((uA <<< b) ||| (uA >>> (q - b))) &&& allMask
        let cnt := srPopCount32 (u &&& notR)
        List.zipWith (fun s bp => s + bp.getD cnt 0) accB bPowsList) accA) init
    sums.map fun s => srUp s totalCnt

/-- Deduplicate a list of rationals preserving order. -/
def srDedupQ : List ℚ → List ℚ
  | [] => []
  | x :: xs => if xs.contains x then srDedupQ xs else x :: srDedupQ xs

structure SrMaskEval where
  q : ℕ
  mass : ℚ
  source : ℚ
  target : ℚ
  free : ℚ
  jointVals : List (ℚ × ℚ)
  sepVals : List (ℚ × ℚ)
  valid : Bool

def srValidPrime (q : ℕ) : Bool :=
  q == 11 || q == 13 || q == 17 || q == 19 || q == 23 || q == 29 || q == 31

def srValidCyclePrime (q : ℕ) : Bool :=
  q == 13 || q == 17 || q == 19 || q == 23 || q == 29 || q == 31

def srEvalMaskSection (q : ℕ) (sites : List (ℕ × ℚ))
    (scales : List (ℚ × List ℚ)) (powers : List ℚ) : SrMaskEval :=
  let distinctP := srDedupQ powers
  let maxMask := (1 <<< q) - 1
  let sitesOk := srValidPrime q && !sites.isEmpty &&
    sites.all fun (r, m) => 0 < r && r < maxMask && 0 < m
  let mass := sites.foldl (fun acc (_, m) => acc + m) 0
  let sitesBits := sites.map fun (r, m) => (r, m, srMaskBits q r)
  let source := sitesBits.foldl (fun acc (_, m, bs) => acc + m * (bs.length : ℚ)) 0
  let target := mass * (q : ℚ) - source
  let free := mass * (q : ℚ) * srFreeRate q
  let bPowsList := distinctP.map fun t => srPowTable q (srFactorNum t)
  let jointSums := sitesBits.foldl (fun acc (r, m, bs) =>
    let thNums := srThetaNums q r bs true bPowsList
    List.zipWith (fun s tn => s + m * srLg ((srScale : ℚ) / (tn : ℚ))) acc thNums)
    (distinctP.map fun _ => (0 : ℚ))
  let jointVals := List.zip distinctP jointSums
  let scalesForP := distinctP.map fun t =>
    match scales.find? fun (p, _) => p == t with
    | some (_, z) => z
    | none => []
  let scalesOk := scalesForP.all fun z =>
    z.length == sites.length && z.all fun zi => 0 < zi
  let sepSums := (sitesBits.zipIdx).foldl (fun acc ((r, m, _), i) =>
    let rowSums := sitesBits.zipIdx.foldl (fun rAcc ((_, n, sBs), j) =>
      let thNums := srThetaNums q r sBs false bPowsList
      List.zipWith (fun rs (tn, z) =>
        rs + n * (z.getD j 0) * ((tn : ℚ) / (srScale : ℚ))) rAcc (List.zip thNums scalesForP))
      (distinctP.map fun _ => (0 : ℚ))
    List.zipWith (fun s (rs, z) =>
      let zi := z.getD i 0
      if rs > 0 && zi > 0 then s + m * srLg (zi * mass / rs) else s)
      acc (List.zip rowSums scalesForP))
    (distinctP.map fun _ => (0 : ℚ))
  let sepVals := List.zip distinctP sepSums
  { q, mass, source, target, free, jointVals, sepVals, valid := sitesOk && scalesOk }

def srLookupQ (xs : List (ℚ × ℚ)) (k : ℚ) : ℚ :=
  match xs.find? fun (p, _) => p == k with
  | some (_, v) => v
  | none => 0

/-- Tuple class intercepts `(t, scale * value - penalty)` for `(SN, DN, SK, DK, DS, DD)`. -/
def srIntercepts (F O : SrMaskEval) (powers : List ℚ)
    (k y tag z xf vy vt rho : ℚ) (scale : ℚ := 1) : Option (List (ℚ × ℚ)) :=
  if powers.length != 6 || !(powers.all fun a => 0 < a && a ≤ 1) then none
  else
    let h := k - y - tag
    let flags : List (Bool × Bool × Bool) :=
      [ (false, false, false)
      , (false, false, true)
      , (true,  false, false)
      , (true,  false, true)
      , (false, true,  false)
      , (false, true,  true) ]
    let res := List.zipWith (fun a (kernel, newSrc, newTgt) =>
      let oj := srLookupQ O.jointVals a
      let os := srLookupQ O.sepVals a
      let fj := srLookupQ F.jointVals a
      let fs := srLookupQ F.sepVals a
      let v0 := min oj (if kernel then rho else rho + xf)
      let v1 := if newSrc || newTgt then
                  let tg := (if newSrc then vy else 0) + (if newTgt then vt else 0)
                  min os (tg + v0)
                else v0
      let v2 := if !kernel then v1 + (if newSrc then fs else fj) else v1
      let pen := (if kernel then z else h) + (if newSrc then y else 0) + (if newTgt then tag else 0)
      (a, scale * v2 - pen)) powers flags
    some res

/-- Row rate, two mass rates, and their excesses over the two name rates (`Lists`). -/
structure SrLists where
  R : ℚ
  A : ℚ
  B : ℚ
  X : ℚ
  G : ℚ
deriving DecidableEq, Repr

def SrLists.F (s : SrLists) : ℚ := s.R + s.A + s.B

def SrLists.transpose (s : SrLists) (y tag h : ℚ) : SrLists :=
  { R := s.R - tag - (h - s.G)
    A := s.B - y
    B := s.A
    X := h
    G := s.X }

/-- Dense rectangular product excess (`ledger.dense`). -/
def srDense (l w c : ℚ) : ℚ :=
  let num := max 0 (w * (l + c) - l * c)
  (num * num) / (4 * l * w * c)

def srDenseValid (l w c : ℚ) : Bool :=
  0 < w && w ≤ min l c

/-- Rectangular product exponent (`relations.rectangular`). -/
def srRectangular (r i j : ℚ) : ℚ :=
  let (a, b) := if r ≤ i then (r, i) else (i, r)
  let (w, c, l) :=
    if j ≤ a then (j, a, b)
    else if j ≤ b then (a, j, b)
    else (a, b, j)
  l + c + srDense l w c

def srMaxList (xs : List ℚ) : ℚ :=
  match xs with
  | [] => 0
  | x :: rest => rest.foldl max x

def srAllPos (xs : List ℚ) : Bool :=
  xs.all fun v => 0 < v

def srMix (x : ℚ) (left right : ℚ × ℚ) : Option ℚ :=
  let (a, b) := left
  let (c, d) := right
  if a ≤ x && x ≤ c && a < c then
    some (((c - x) * b + (x - a) * d) / (c - a))
  else none

structure SrProjection where
  r : ℚ
  y : ℚ
deriving DecidableEq, Repr

structure SrWord where
  k : ℚ
  m : ℚ
  f : ℚ
  o : ℚ
  proj : Option SrProjection := none
  order : Option ℚ := none
deriving DecidableEq, Repr

structure SrVertex where
  word : SrWord
  g : ℚ
  t : Option ℚ := none
  zs : Option ℚ := none
deriving DecidableEq, Repr

structure SrBranch where
  ell : ℚ
  bound : ℚ
  terminal : SrWord × SrWord
  vertices : List SrVertex
deriving DecidableEq, Repr

structure SrMaskSpec where
  prime : ℕ
  quotaF : List (ℕ × ℚ)
  quotaO : List (ℕ × ℚ)
  weights : List (ℚ × List ℚ × List ℚ)
deriving DecidableEq, Repr

structure SrMaskedInner where
  k : ℚ
  y : ℚ
  t : ℚ
  z : ℚ
  xf : ℚ
  vy : ℚ
  vt : ℚ
  w : ℚ
  rho : ℚ
  rhoW : ℚ
  b : ℚ
  g : ℚ
  terminalOrder : ℚ
  masks : SrMaskSpec
  terminal : SrWord × SrWord
deriving DecidableEq, Repr

structure SrVisibleInner where
  word : SrWord
  w : ℚ
  ell : ℚ
  terminal : SrWord × SrWord
deriving DecidableEq, Repr

structure SrSwapped where
  pivot : ℚ
  masked : SrMaskedInner × SrMaskedInner
  visible : SrVisibleInner × SrVisibleInner
deriving DecidableEq, Repr

structure SrInnerConfig where
  prime : ℕ
  slope : ℚ
  powers : List ℚ
deriving DecidableEq, Repr

structure SrSmallAnchor where
  x : ℚ
  w : ℚ
  d : ℚ
  k : ℚ
  y : ℚ
  t : ℚ
  z : ℚ
  xf : ℚ
  vy : ℚ
  vt : ℚ
  rho : ℚ
  rhoW : ℚ
  b : ℚ
  g : ℚ
  terminalOrder : ℚ
  masks : SrMaskSpec
  terminal : Option (SrWord × SrWord) := none
  swapped : Option SrSwapped := none
deriving DecidableEq, Repr

structure SrMiddleAnchor where
  x : ℚ
  w : ℚ
  d : ℚ
  prime : ℕ
  y : ℚ
  m : ℚ
  f : ℚ
  o : ℚ
  v : ℚ
  z : ℚ
  rho : ℚ
  rhoW : ℚ
  zh : ℚ
  branch : SrBranch
deriving DecidableEq, Repr

structure SrHighAnchor where
  x : ℚ
  w : ℚ
  d : ℚ
  k : ℚ
  m : ℚ
  f : ℚ
  h : ℚ
  S : ℚ
  inside : Option SrBranch := none
  outside : SrBranch
deriving DecidableEq, Repr

inductive SrFamilyKind where
  | small (powers : List ℚ) (slope : ℚ) (inner : Option SrInnerConfig)
      (a0 a1 : SrSmallAnchor)
  | middle (a0 a1 : SrMiddleAnchor)
  | grouped (a0 a1 : SrHighAnchor)
  | individual (a0 a1 : SrHighAnchor)
deriving DecidableEq, Repr

structure SrFamily where
  stop : ℚ
  kind : SrFamilyKind
deriving DecidableEq, Repr

structure SrPrimary where
  k : ℚ
  v : ℚ
  s : ℚ
  k0 : ℚ
  xf : ℚ
  pa : ℚ
  pb : ℚ
  rho : ℚ
  price : ℚ
  powers : List ℚ
  masks : SrMaskSpec
deriving DecidableEq, Repr

structure SrCert where
  cut : ℚ
  nu : ℚ
  p : ℚ
  target : ℚ
  start : ℚ
  primary : SrPrimary
  families : List SrFamily
deriving DecidableEq, Repr

namespace SrCert

def c (cert : SrCert) : ℚ := 1 - cert.cut
def J (cert : SrCert) : ℚ := cert.cut / cert.c
def H (cert : SrCert) : ℚ := 3 + cert.J - cert.nu

end SrCert

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Shared-Row Exact Rational Rate Ledger: Computable Checker & Price Call Extractor
-/

namespace APSPResearch
namespace Modular

/-! ## Exact computable checker (`RelationAudit`) -/

def srCheckArrays (budget base l w c b : ℚ) : Bool :=
  srAllPos [b, w, c - w, l - w, budget - base - max (l + w) (max (w + c) (l + c))]

def srPriceAxes (l w c r m d allowance : ℚ) : IncAxes :=
  let pr := allowance - srEps
  { l := l / c, w := w / c, r := r / c, m := m / c, d := d / c, price := pr / c }

def srCheckPrice (l w c r m d allowance : ℚ) : Bool :=
  let pr := allowance - srEps
  srAllPos [l, w, c, r, m, d, r - d, m - d, w - m] && l ≥ r && pr ≥ l + c

def srCheckProjected (word : SrWord) (k om l w c allowance : ℚ) : Bool :=
  match word.proj with
  | none => false
  | some pj =>
    let r := pj.r
    let y := pj.y
    let o := word.o
    r ≤ 1 &&
    srAllPos [r, r * om, y - r * om, k - y] &&
    srCheckPrice l w c (r * l) (r * o + y) (r * o) allowance

def srCheckListSetup (state : SrLists) (rate parent w k y tag : ℚ) (last : Bool) : Bool :=
  let R := state.R
  let A := state.A
  let B := state.B
  let X := state.X
  let G := state.G
  let I := A - X
  let J := B - G
  let F := state.F
  let orderOk := 0 ≤ X && X ≤ w && w ≤ parent && 0 ≤ G && G < w
  let stateOk := srAllPos [I, J, R, rate, w - rate - k, k, R - tag - w + G,
    B - w - y, A - w - X, B - w - G]
  let balOk := srAllPos [B + G - 2 * w - y, R - w + G - y - tag]
  let rect := srRectangular R I J
  let baseSetup : List ℚ :=
    [rect + w, R + I + w, R + J + w, R + A + w, R + B + w,
     R + A + 2 * k, R + B + 2 * k, R + B + k + y + tag, R + A + k + y + tag,
     R + B - w + 2 * k, R + B + G, 3 * k + 2 * y + 2 * tag, R + B + k + w, R + A + k + w]
  let extraSetup : List ℚ :=
    if last then [] else
      [R + J + w + k + y + tag, R + A + k + y + tag + w,
       R + B + k + y + tag + w, R + B - w + 2 * k + 2 * y + 2 * tag]
  let budget := F - rate
  orderOk && stateOk && balOk &&
    (budget - srMaxList (baseSetup ++ extraSetup) > 0) &&
    (budget - rect - w > 0) &&
    (budget - R - B - k - w > 0)

def srCheckListAxes (state : SrLists) (rate w k y tag z m o zeta a : ℚ) : Bool × ℚ × ℚ × ℚ :=
  let R := state.R
  let A := state.A
  let B := state.B
  let X := state.X
  let G := state.G
  let C := A - X
  let bins := B - w + zeta - k + z + tag + a * (m - o)
  let L := R - tag - zeta + a * (o - m) - z
  let W := w - G - zeta + a * o + k - z - tag
  let ok :=
    (bins + w + L + C == state.F - X - k) &&
    srCheckArrays (state.F - rate) (bins + w) L W C bins &&
    srAllPos [a, B - w + zeta - y - a * o]
  (ok, L, W, C)

def srCheckFourth (cert : SrCert) (x w source tag share cut g goal : ℚ) (word : SrWord) : Bool :=
  let H := cert.H
  let J := cert.J
  let nu := cert.nu
  let k := word.k
  let m := word.m
  let f := word.f
  let o := word.o
  let st : SrLists :=
    { R := 1 - x - tag - g, A := 1 + J - source - cut, B := 1 - nu + share, X := g, G := x + share }
  let setupListOk := srCheckListSetup st goal w w k k 0 true
  let X := x + share
  let T := 1 - x - tag - g
  let F := H - source - tag + share
  let A := 1 - nu + share
  let D := 1 + J - source
  let widthsPre := srAllPos [k, m, f, o, T - m]
  if !setupListOk || !widthsPre then false
  else
    let om := srChi (T - m) o 1
    let score := srChi m f 1 + om
    let widthsOk := srAllPos [score, T - score, w - X, A - w - k - f - o,
      1 - tag - g - w, T - w + X - k, A - k - 2 * w + X, D - cut - tag - 2 * w]
    let overheadBase : List ℚ :=
      [1 + A - tag + cut + 2 * k, 1 + D - tag + 2 * k, 2 + J + w + 2 * k,
       2 + cut + 2 * k, x + cut + g + 3 * k, 2 + J + w + k, 1 + D - tag + w + 2 * k,
       D + A - tag + w + 2 * k, 1 + D - g + 2 * w, F - w, 2 + J + 2 * k]
    let overheadExtra : List ℚ :=
      if tag != 0 then [2 + J + 2 * w, 2 + J + 2 * w - tag, 2 + J + w]
      else [1 + A + cut - x + w + 2 * k, 1 + A + cut + w + k]
    let setupOk := F - goal - srMaxList (overheadBase ++ overheadExtra) > 0
    let etas : List ℚ := if g == 0 then [0] else [0, g]
    let cornersOk := ([0, w - X] : List ℚ).all fun lam =>
      etas.all fun eta =>
        let a := 1 - lam / T
        let L := T - lam + a * (o - m)
        let W := w - X - lam + a * o + k
        let B := A - w + lam - k + a * (m - o)
        let C := D - cut - g + eta
        let reps := x + cut + g - eta
        let reqs := 1 + D - tag - lam
        let acctOk :=
          (reps + B + w + L + C == F - g - k) &&
          (reqs + A - w + lam == F - w) &&
          (reqs + 1 - nu - x == F - X - lam)
        let arrOk := srCheckArrays (F - goal) (reps + B + w) L W C B
        let termOk := srAllPos [a, A - w + lam - k - a * (f + o),
          w - k - goal, X + lam + a * score - k - goal]
        let prodOk :=
          if lam == 0 && word.proj.isSome then
            if eta == 0 then srCheckProjected word k om L W C (L + C + g + k - goal)
            else true
          else
            srDenseValid L W C && (g + k - srDense L W C - goal > 0)
        acctOk && arrOk && termOk && prodOk
    widthsOk && setupOk && cornersOk

def srCheckThird (cert : SrCert) (x w cap bound share cut ell g goal : ℚ) (word : SrWord) : Bool :=
  let H := cert.H
  let J := cert.J
  let nu := cert.nu
  let k := word.k
  let m := word.m
  let f := word.f
  let o := word.o
  let st : SrLists :=
    { R := 1 - x - g, A := 1 - nu + share, B := 1 + J - cap - cut, X := x + share, G := g }
  let setupListOk := srCheckListSetup st goal w w k k 0 false
  let F := H - cap + share
  let X := x + share
  let T := 1 - x - g
  let C := 1 - nu - x
  let D := 1 + J - cap - cut
  let widthsPre := srAllPos [k, m, f, o, T - m]
  if !setupListOk || !widthsPre then false
  else
    let om := srChi (T - m) o (1 / 2)
    let score := srChi m f (1 / 2) + om
    let widthsOk := srAllPos [D - w - k - o - f, w - g, T - w + g - k, D - 2 * w,
      C, T - 2 * score, 1 - x - w, bound - cap - k, score, D + x - 1,
      2 + J - cap - 2 * w - g, 2 + J - cap - k - 2 * w + X]
    let overhead : List ℚ :=
      [2 + J + k, 2 + J + 2 * k, 2 + J + w, 2 + J, 2 + J + w + k, 2 + J + w + T / 4,
       1 + C + cut + 2 * w, x + cut + g + 3 * k, F - w, 2 + J + w + 2 * k,
       2 + J - cap - k + 2 * w, 1 + C + cut + w, 2 + J + w + (1 - x) / 4,
       2 - nu + share + cut + w + 2 * k, 2 + J + 2 * w, 2 - nu + share + cut + 2 * k]
    let setupOk := F - goal - srMaxList overhead > 0
    let etas : List ℚ := if g == 0 then [0] else [0, g]
    let cornersOk := ([0, w - g] : List ℚ).all fun zeta =>
      let a := 1 - zeta / T
      let L := T - zeta + a * (o - m)
      let W := w - g - zeta + a * o + k
      let etaOk := etas.all fun eta =>
        let reps := x + cut + g - eta
        let addr := D - w + eta + zeta
        let B := addr + a * (m - o) - k
        (reps + B + w + L + C == F - X - k) &&
        (addr + 2 - nu + share + cut - eta - zeta == F - w) &&
        srCheckArrays (F - goal) (reps + B + w) L W C B &&
        srAllPos [a, addr - k - a * (f + o)]
      let prodOk :=
        if zeta == 0 && word.proj.isSome then
          srCheckProjected word k om L W C (L + C + X + k - goal)
        else
          srDenseValid L W C && (X + k - srDense L W C - goal > 0)
      let retOk := srAllPos [w - k - goal, (w + g + zeta) / 2 - ell + a * score - k - goal]
      etaOk && prodOk && retOk
    widthsOk && setupOk && cornersOk

def srCheckSecond (cert : SrCert) (x w goal k y tag z m o eta scaled : ℚ)
    (axesOpt : Option (ℚ × ℚ × ℚ)) : Bool × ℚ × ℚ :=
  let H := cert.H
  let nu := cert.nu
  let J := cert.J
  let st : SrLists := { R := 1 - x, A := 1 - nu, B := 1 + J, X := x, G := 0 }
  let setupListOk := if eta == 0 then srCheckListSetup st goal w w k y tag false else true
  let T := 1 - x - tag
  let C := 1 - nu - x
  let B := 1 + J - w + eta - k + z + tag + scaled * (m - o)
  let L := T - eta + scaled * (o - m) - z
  let W := w - eta + scaled * o + k - z - tag
  let ok :=
    setupListOk &&
    (x + B + w + L + C == H - x - k) &&
    srCheckArrays (H - goal) (x + B + w) L W C B &&
    srAllPos [scaled, w - x, k, y, T - w, 1 - nu - w - srPort,
      1 - tag - 2 * w, 1 + J - y - tag - 2 * w, w - k - goal] &&
    match axesOpt with
    | none => srDenseValid L W C && (x + k - srDense L W C - goal > 0)
    | some (R, M, D) => srCheckPrice L W C R M D (L + C + x + k - goal)
  (ok, L, W)

def srCheckMaskSetup (cert : SrCert) (x w goal k y tag z xf vy vt mf pf mo po upper : ℚ) : Bool :=
  let h := k - y - tag
  let f := k - y - tag - z
  let base := 2 + cert.J
  let terms : List ℚ :=
    [base + w + tag, base + k + y + tag, 2 * y + h + 2 * tag, 2 + w + y + tag,
     3 * y + h + 6 * tag, base + 2 * w + tag, 2 * (y + tag) + k, 2 + k + w + tag,
     base + k + w, base + k + y + tag + w, base + 2 * k + y + tag, base + w + (1 - x) / 4,
     x + 2 * (mf + pf) + y + f, x + mo + po + upper + xf + vy + vt, x + mo + po + z,
     x + mf + pf + f, x + 2 * (y + tag) + 2 * k, base - w + k + upper + vt,
     base + k + w + vy + vt, base + 2 * k + y + tag + upper, cert.H - w]
  cert.H - goal - srMaxList terms > 0

def srCheckVisibleLast (state : SrLists) (parent : ℚ) (word : SrWord) (rate w : ℚ) : Bool :=
  let k := word.k
  let m := word.m
  let f := word.f
  let o := word.o
  let R := state.R
  let B := state.B
  let G := state.G
  let X := state.X
  if !srCheckListSetup state rate parent w k k 0 true || !srAllPos [R - m, f, o, m] then false
  else
    let om := srChi (R - m) o 1
    let S := om + srChi m f 1
    let visOk := srAllPos [B - w - k - f - o, S, om]
    let zetasOk := ([0, w - G] : List ℚ).all fun zeta =>
      let a := 1 - zeta / R
      let (axOk, L, W, C) := srCheckListAxes state rate w k k 0 0 m o zeta a
      let prodOk :=
        if zeta == 0 && word.proj.isSome then
          srCheckProjected word k om L W C (L + C + X + k - rate)
        else
          srDenseValid L W C && (X + k - rate - srDense L W C > 0)
      axOk && prodOk && (G + zeta + a * S - k - rate > 0)
    visOk && zetasOk

def srCheckVisibleInner (state : SrLists) (parent : ℚ) (spec : SrVisibleInner) (rate : ℚ) : Bool :=
  let word := spec.word
  let w := spec.w
  let loss := spec.ell
  let k := word.k
  let m := word.m
  let f := word.f
  let o := word.o
  let R := state.R
  let B := state.B
  let G := state.G
  let X := state.X
  if !srCheckListSetup state rate parent w k k 0 false || !srAllPos [R - m, f, o, m] then false
  else
    let om := srChi (R - m) o (1 / 2)
    let S := om + srChi m f (1 / 2)
    let visOk := srAllPos [B - w - k - f - o, S, om, loss, w / 2 - loss]
    let zetasOk := ([0, w - G] : List ℚ).all fun zeta =>
      let a := 1 - zeta / R
      let (axOk, L, W, C) := srCheckListAxes state rate w k k 0 0 m o zeta a
      let prodOk :=
        if zeta == 0 && word.proj.isSome then
          srCheckProjected word k om L W C (L + C + X + k - rate)
        else
          srDenseValid L W C && (X + k - rate - srDense L W C > 0)
      axOk && prodOk && ((w + G + zeta) / 2 - loss + a * S - k - rate > 0)
    let t0Ok := srCheckVisibleLast (state.transpose k 0 G) w spec.terminal.1 ((w + G) / 2 - loss) w
    let t1Ok := srCheckVisibleLast (state.transpose k 0 w) w spec.terminal.2 ((w + w) / 2 - loss) w
    visOk && zetasOk && t0Ok && t1Ok

def srCheckMaskedInner (inner : SrInnerConfig) (state : SrLists) (parent : ℚ)
    (row : SrMaskedInner) (rate : ℚ) : Bool :=
  let k := row.k; let y := row.y; let tag := row.t; let z := row.z
  let xf := row.xf; let vy := row.vy; let vt := row.vt
  let w := row.w; let rho := row.rho; let rw := row.rhoW; let b := row.b; let top := row.g
  let gamma := inner.slope
  let powers := inner.powers
  let q := inner.prime
  let powOk := q == row.masks.prime && powers.length == 6 &&
    powers.all (fun p => gamma ≤ p && p ≤ 1) &&
    0 < gamma && gamma ≤ 1 && state.G < 2 * b && 2 * b < top && top ≤ w
  if !powOk || !srCheckListSetup state rate parent w k y tag false then false
  else
    let F := srEvalMaskSection q row.masks.quotaF
      (row.masks.weights.map fun (p, wf, _) => (p, wf)) powers
    let O := srEvalMaskSection q row.masks.quotaO
      (row.masks.weights.map fun (p, _, wo) => (p, wo)) powers
    let m := F.target; let f := F.source; let n := O.target; let o := O.source
    let h := k - y - tag - z
    let T := state.R - tag
    let R := n + o - rho
    let M := o + xf + vy
    let D := o - rho - vt
    let maskOk := F.valid && O.valid &&
      srAllPos [y, tag, z, rho, rw, xf, vy, vt, h, m, f, n, o, T - m - n,
        D, R - D, M - D, state.B - w - y - o - f, O.free - max rho rw]
    let endsOk := ([(0, rho), (w - state.G, rw)] : List (ℚ × ℚ)).all fun (zeta, r) =>
      let a := 1 - zeta / T
      let (axOk, L, W, C) := srCheckListAxes state rate w k y tag z m o zeta a
      let projOk := srAllPos [a * F.free - h, a * f - h, a * r - z, o - r - vt,
        h - a * xf, y - a * vy, tag - a * vt, L - a * (n + o - r), W - a * M]
      let prodOk :=
        if zeta == 0 then srCheckPrice L W C R M D (L + C + state.X + k - rate)
        else srDenseValid L W C && (state.X + k - rate - srDense L W C > 0)
      let intOk :=
        match srIntercepts F O powers k y tag z xf vy vt r a with
        | none => false
        | some ints => ints.all fun (t, ic) => 2 * (1 - t) * b + t * (state.G + zeta) + ic - rate > 0
      axOk && projOk && prodOk && intOk
    let checkTerm (g : ℚ) (term : SrWord) : Bool :=
      let u := term.order.getD row.terminalOrder
      srCheckVisibleLast (state.transpose y tag g) w term (2 * (1 - gamma) * b + gamma * g) u
    maskOk && endsOk && checkTerm state.G row.terminal.1 && checkTerm top row.terminal.2

def srCheckSmall (cert : SrCert) (powers : List ℚ) (slope : ℚ) (inner : Option SrInnerConfig)
    (row : SrSmallAnchor) : Bool :=
  let x := row.x; let w := row.w; let goal := row.d
  let k := row.k; let y := row.y; let tag := row.t; let z := row.z
  let xf := row.xf; let vy := row.vy; let vt := row.vt
  let rho := row.rho; let rw := row.rhoW; let b := row.b; let top := row.g; let u := row.terminalOrder
  let swapOk := row.swapped.isSome == inner.isSome
  let domOk := 2 * b < top && top ≤ u && u ≤ w && powers.length == 6 &&
    powers.all fun t => 0 < slope && slope ≤ t && t ≤ 1
  if !swapOk || !domOk then false
  else
    let F := srEvalMaskSection row.masks.prime row.masks.quotaF
      (row.masks.weights.map fun (p, wf, _) => (p, wf)) powers
    let O := srEvalMaskSection row.masks.prime row.masks.quotaO
      (row.masks.weights.map fun (p, _, wo) => (p, wo)) powers
    let m := F.target; let f := F.source; let n := O.target; let o := O.source
    let h := k - y - tag - z
    let T := 1 - x - tag
    let R := n + o - rho
    let M := o + xf + vy
    let D := o - rho - vt
    let widthsOk := F.valid && O.valid &&
      srAllPos [T - m - n, 1 + cert.J - w - y - f - o, T - w - k + z + tag,
        h, tag, z, rho, rw, xf, vy, vt, D, R - D, M - D,
        O.free - max rho rw, (9 / 100 : ℚ) - y, (4 / 100 : ℚ) - tag,
        b, top - 2 * b, u - x]
    let setupOk := srCheckMaskSetup cert x w goal k y tag z xf vy vt m f n o (max rho rw)
    let endsOk := ([(0, rho), (w, rw)] : List (ℚ × ℚ)).all fun (eta, r) =>
      let a := 1 - eta / T
      let axesOpt := if eta == 0 then some (R, M, D) else none
      let (secOk, L, W) := srCheckSecond cert x w goal k y tag z m o eta a axesOpt
      let projOk := srAllPos [a * F.free - h, a * f - h, a * r - z, o - r - vt,
        h - a * xf, y - a * vy, tag - a * vt, L - a * (n + o - r), W - a * M]
      let intOk :=
        match srIntercepts F O powers k y tag z xf vy vt r a with
        | none => false
        | some ints => ints.all fun (t, ic) => (2 - 2 * t) * b + t * eta + ic - goal > 0
      secOk && projOk && intOk
    let lowRetOk :=
      match inner, row.swapped, row.terminal with
      | some inn, some sw, _ =>
        let piv := sw.pivot
        let swSwitchOk := srAllPos [piv, top - piv, 1 + cert.J - 2 * w - y, 1 - x - w - y - tag]
        let inc : SrLists := { R := 1 - x, A := 1 - cert.nu, B := 1 + cert.J, X := x, G := 0 }
        let m0 := srCheckMaskedInner inn (inc.transpose y tag 0) w sw.masked.1 (2 * (1 - slope) * b)
        let m1 := srCheckMaskedInner inn (inc.transpose y tag piv) w sw.masked.2 (2 * (1 - slope) * b + slope * piv)
        let v0 := srCheckVisibleInner (inc.transpose y tag piv) w sw.visible.1 (2 * (1 - slope) * b + slope * piv)
        let v1 := srCheckVisibleInner (inc.transpose y tag top) w sw.visible.2 (2 * (1 - slope) * b + slope * top)
        swSwitchOk && m0 && m1 && v0 && v1
      | none, none, some (t0, t1) =>
        let chk (g : ℚ) (word : SrWord) : Bool :=
          let ord := word.order.getD u
          let due := 2 * (1 - slope) * b + slope * g
          x < ord && ord ≤ w && g ≤ ord && srCheckFourth cert x ord y tag 0 0 g due word
        chk 0 t0 && chk top t1
      | _, _, _ => false
    widthsOk && setupOk && endsOk && lowRetOk

def srCheckBranch (cert : SrCert) (x w goal : ℚ) (br : SrBranch)
    (cap share cut penalty : ℚ) (scoreFn : ℚ → SrVertex → Option ℚ) : Bool :=
  let ell := br.ell
  let bound := br.bound
  let brOk := srAllPos [cap, bound - cap, ell, w / 2 - ell, x - cut, w - x - share,
    1 + cert.J - 2 * w - bound - cut]
  let term0Ok := srCheckFourth cert x w bound 0 share cut 0 (w / 2 - ell) br.terminal.1
  let term1Ok := srCheckFourth cert x w bound 0 share cut w ((w + w) / 2 - ell) br.terminal.2
  let verts := br.vertices
  let top := (w + x + share) / 2
  if !brOk || !term0Ok || !term1Ok || verts.length < 2 then false
  else
    let gs := verts.map (·.g)
    let initVerts := verts.dropLast
    let slopesOpt := initVerts.map (·.t)
    let gsInc := (List.zip gs gs.tail).all fun (a, b) => a < b
    let gridOk :=
      gs.head? == some 0 && gs.getLast? == some top && gsInc &&
      slopesOpt.all (fun tOpt => match tOpt with | some t => 0 ≤ t && t ≤ 1 | none => false) &&
      (slopesOpt.getLast? == some (some 0))
    if !gridOk then false
    else
      let slopes := slopesOpt.map (·.getD 0)
      let feesOpt : List (Option ℚ) := List.zipWith (fun t v =>
        (scoreFn t v).map fun sc => goal + penalty - sc + srEps) slopes initVerts
      if feesOpt.any (·.isNone) then false
      else
        let fees := feesOpt.map (·.getD 0)
        let platOk := match fees.getLast? with | some fl => top - fl > 0 | none => false
        let vertsOk := (verts.zipIdx).all fun (v, i) =>
          let g := v.g
          let d1 := if i > 0 then
                      match fees[i - 1]?, slopes[i - 1]? with
                      | some fj, some sj => some (fj + sj * g)
                      | _, _ => none
                    else none
          let d2 := match fees[i]?, slopes[i]? with
                    | some fj, some sj => some (fj + sj * g)
                    | _, _ => none
          let due := match d1, d2 with
            | some a, some b => max a b
            | some a, none => a
            | none, some b => b
            | none, none => 0
          srCheckThird cert x w cap bound share cut ell g due v.word
        platOk && vertsOk

def srCheckMiddle (cert : SrCert) (row : SrMiddleAnchor) : Bool :=
  let x := row.x; let w := row.w; let goal := row.d
  let y := row.y; let m := row.m; let f := row.f; let o := row.o
  let v := row.v; let z := row.z; let rho := row.rho; let rw := row.rhoW; let zh := row.zh
  let q := row.prime
  let T := 1 - x; let k := y + z; let A := T - m + o; let r := max rho rw
  let cycOk := srValidCyclePrime q &&
    srAllPos [T - m, m, f, o, z, y, v, rho, rw, 1 + cert.J - w - y - o - f,
      T - w - y, y - v, o - rho, A * srFreeRate q - r, zh]
  if !cycOk then false
  else
    let setupOk := srCheckMaskSetup cert x w goal k y 0 z 0 v 0 m f (T - m) o r
    let ell := row.branch.ell
    let psiHalf := srPsi (T - m) o (1 / 2) q zh
    let chiMF := srChi m f (1 / 2)
    let chiTMO := srChi (T - m) o (1 / 2)
    let endsOk := ([(0, rho), (w, rw)] : List (ℚ × ℚ)).all fun (eta, r0) =>
      let a := 1 - eta / T
      let axesOpt := if eta == 0 then some (A - rho, o + v, o - rho) else none
      let (secOk, _, _) := srCheckSecond cert x w goal k y 0 z m o eta a axesOpt
      let paid := chiMF + min chiTMO (v + min r0 psiHalf)
      let distOk := srAllPos [a * r0 - z, y - a * v, paid,
        1 + cert.J - w + eta - y - a * (o + f), (w + eta) / 2 - ell + a * paid - k - goal]
      secOk && distOk
    let sameFn (t : ℚ) (vtx : SrVertex) : Option ℚ :=
      if t == 0 then some 0
      else match vtx.zs with
        | none => none
        | some zs =>
          if zs ≤ 0 then none
          else
            let own := srPsi (T - m) o t q zs
            if own ≤ 0 then none
            else some (min (min rho own) (t * w + (1 - w / T) * min rw own))
    setupOk && endsOk && srCheckBranch cert x w goal row.branch y 0 0 z sameFn

def srCheckHigh (cert : SrCert) (row : SrHighAnchor) (grouped : Bool) : Bool :=
  let x := row.x; let w := row.w; let goal := row.d
  let k := row.k; let m := row.m; let f := row.f; let h := row.h; let s := row.S
  let grpOk := (grouped && h > 0 && s > 0 && row.inside.isSome) ||
               (!grouped && h == 0 && s == 0 && row.inside.isNone)
  let T := 1 - x; let J := cert.J
  let widthsOk := srAllPos [k - h, m, f, 1 + J - w - k - f - s, T - m - w,
    1 - 2 * w - m, 1 + J - k - 2 * w - s, x - s, J - k + x - s]
  let secOk := ([0, w] : List ℚ).all fun eta =>
    (srCheckSecond cert x w goal k k 0 0 m 0 eta 1 none).1
  let setupTerms : List ℚ :=
    [2 + J + w, 2 + J + 2 * k + w, 2 + J + 2 * w, 2 + J + w + T / 4,
     2 + J + k + w, 2 + J + 2 * k, 2 + 2 * k + w, 3 * k + x, cert.H - w, 2 + J + 2 * k + s]
  let setupOk := cert.H - goal - srMaxList setupTerms > 0
  let inOk :=
    match row.inside with
    | none => !grouped
    | some ins => srCheckBranch cert x w goal ins k 0 0 h (fun t _ => some (srChi m s t))
  let outOk := srCheckBranch cert x w goal row.outside k h s k (fun t _ => some (srChi m f t s))
  grpOk && widthsOk && secOk && setupOk && inOk && outOk

def srCheckAnchorHdr (cert : SrCert) (x w goal : ℚ) (isSmall : Bool) : Bool :=
  srAllPos [cert.p - cert.c * w, w - x, goal - x / 2] &&
  x ≥ 0 && (x > 0 || isSmall)

/-- Anchor coordinates `(x0, w0, d0, x1, w1, d1)` of a family. -/
def srFamilyAnchors (fam : SrFamily) : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ :=
  match fam.kind with
  | .small _ _ _ a0 a1 => (a0.x, a0.w, a0.d, a1.x, a1.w, a1.d)
  | .middle a0 a1 => (a0.x, a0.w, a0.d, a1.x, a1.w, a1.d)
  | .grouped a0 a1 => (a0.x, a0.w, a0.d, a1.x, a1.w, a1.d)
  | .individual a0 a1 => (a0.x, a0.w, a0.d, a1.x, a1.w, a1.d)

/-- Check the two anchors of a family. -/
def srCheckFamilyAnchors (cert : SrCert) (fam : SrFamily) : Bool :=
  match fam.kind with
  | .small powers slope inner a0 a1 =>
    (a0.masks.prime == a1.masks.prime) &&
    srCheckAnchorHdr cert a0.x a0.w a0.d true && srCheckSmall cert powers slope inner a0 &&
    srCheckAnchorHdr cert a1.x a1.w a1.d true && srCheckSmall cert powers slope inner a1
  | .middle a0 a1 =>
    (a0.prime == a1.prime) &&
    srCheckAnchorHdr cert a0.x a0.w a0.d false && srCheckMiddle cert a0 &&
    srCheckAnchorHdr cert a1.x a1.w a1.d false && srCheckMiddle cert a1
  | .grouped a0 a1 =>
    srCheckAnchorHdr cert a0.x a0.w a0.d false && srCheckHigh cert a0 true &&
    srCheckAnchorHdr cert a1.x a1.w a1.d false && srCheckHigh cert a1 true
  | .individual a0 a1 =>
    srCheckAnchorHdr cert a0.x a0.w a0.d false && srCheckHigh cert a0 false &&
    srCheckAnchorHdr cert a1.x a1.w a1.d false && srCheckHigh cert a1 false

/-- Check one family and return its `(x, d)` anchor pair, max order `w`, and schedule points. -/
def srCheckFamily (cert : SrCert) (left : ℚ) (fam : SrFamily) :
    Bool × ℚ × ℚ × List (ℚ × ℚ) :=
  let right := fam.stop
  let (x0, w0, d0, x1, w1, d1) := srFamilyAnchors fam
  let ok := srCheckFamilyAnchors cert fam
  let spanOk := left < right
  match srMix left (x0, d0) (x1, d1), srMix right (x0, d0) (x1, d1) with
  | some dl, some dr => (ok && spanOk, right, max w0 w1, [(left, dl), (right, dr)])
  | _, _ => (false, right, max w0 w1, [])

/-- Schedule endpoints `(tail, maxOrder, points)` extracted without running moment checks. -/
def srScheduleEndpoints (cert : SrCert) : Option (ℚ × ℚ × List (ℚ × ℚ)) :=
  if cert.families.isEmpty then none
  else
    cert.families.foldl (fun acc fam =>
      match acc with
      | none => none
      | some (left, maxW, pts) =>
        let right := fam.stop
        let (x0, w0, d0, x1, w1, d1) := srFamilyAnchors fam
        if !(left < right) then none
        else match srMix left (x0, d0) (x1, d1), srMix right (x0, d0) (x1, d1) with
          | some dl, some dr => some (right, max maxW (max w0 w1), pts ++ [(left, dl), (right, dr)])
          | _, _ => none) (some (cert.start, 0, []))






/-! ## Exact `IncAxes` extraction (45 price calls) and list-state counter -/

def srMaskTargetSource (q : ℕ) (sites : List (ℕ × ℚ)) : ℚ × ℚ :=
  let mass := sites.foldl (fun acc (_, m) => acc + m) 0
  let src := sites.foldl (fun acc (r, m) => acc + m * (srPopCount q r : ℚ)) 0
  (mass * (q : ℚ) - src, src)

def srPrimaryIncAxes (cert : SrCert) : IncAxes :=
  let root := cert.primary
  let (m, _) := srMaskTargetSource root.masks.prime root.masks.quotaF
  let (n, o) := srMaskTargetSource root.masks.prime root.masks.quotaO
  let f := root.k - root.v - root.s - root.k0
  let L := 1 - root.s - m + o - root.k0
  let W := cert.p + o + root.v + f
  let R := n + o - root.rho
  let M := o + root.pa + root.xf
  let D := o - root.rho - root.pb
  srPriceAxes L W 1 R M D (root.price + srEps)

def srProjPriceCall (stage : ℕ) (word : SrWord) (l w c allowance : ℚ) : List (ℕ × IncAxes) :=
  match word.proj with
  | none => []
  | some pj =>
    [(stage, srPriceAxes l w c (pj.r * l) (pj.r * word.o + pj.y) (pj.r * word.o) allowance)]

def srFourthPriceCalls (cert : SrCert) (x w source tag share cut g goal : ℚ)
    (word : SrWord) : List (ℕ × IncAxes) :=
  let T := 1 - x - tag - g
  let L := T + (word.o - word.m)
  let W := w - (x + share) + word.o + word.k
  let C := 1 + cert.J - source - cut - g
  srProjPriceCall 4 word L W C (L + C + g + word.k - goal)

def srThirdPriceCalls (cert : SrCert) (x w _cap _bound share _cut _ell g goal : ℚ)
    (word : SrWord) : List (ℕ × IncAxes) :=
  let T := 1 - x - g
  let L := T + (word.o - word.m)
  let W := w - g + word.o + word.k
  let C := 1 - cert.nu - x
  srProjPriceCall 3 word L W C (L + C + (x + share) + word.k - goal)

def srVisiblePriceCalls (state : SrLists) (word : SrWord) (rate w : ℚ) (last : Bool) :
    List (ℕ × IncAxes) :=
  let L := state.R + (word.o - word.m)
  let W := w - state.G + word.o + word.k
  let C := state.A - state.X
  srProjPriceCall (if last then 4 else 3) word L W C (L + C + state.X + word.k - rate)

def srBranchPriceCalls (cert : SrCert) (x w goal : ℚ) (br : SrBranch)
    (cap share cut penalty : ℚ) (scoreFn : ℚ → SrVertex → Option ℚ) : List (ℕ × IncAxes) :=
  let t0 := srFourthPriceCalls cert x w br.bound 0 share cut 0 (w / 2 - br.ell) br.terminal.1
  let t1 := srFourthPriceCalls cert x w br.bound 0 share cut w ((w + w) / 2 - br.ell) br.terminal.2
  let initVerts := br.vertices.dropLast
  let slopes := initVerts.map fun v => v.t.getD 0
  let fees := List.zipWith (fun t v =>
    goal + penalty - (scoreFn t v).getD 0 + srEps) slopes initVerts
  let vCalls := (br.vertices.zipIdx).foldl (fun acc (v, i) =>
    let g := v.g
    let d1 := if i > 0 then
                match fees[i - 1]?, slopes[i - 1]? with
                | some fj, some sj => some (fj + sj * g)
                | _, _ => none
              else none
    let d2 := match fees[i]?, slopes[i]? with
              | some fj, some sj => some (fj + sj * g)
              | _, _ => none
    let due := match d1, d2 with
      | some a, some b => max a b
      | some a, none => a
      | none, some b => b
      | none, none => 0
    acc ++ srThirdPriceCalls cert x w cap br.bound share cut br.ell g due v.word) []
  t0 ++ t1 ++ vCalls

def srSmallPriceCalls (cert : SrCert) (slope : ℚ) (inner : Option SrInnerConfig)
    (row : SrSmallAnchor) : List (ℕ × IncAxes) :=
  let (m, _) := srMaskTargetSource row.masks.prime row.masks.quotaF
  let (n, o) := srMaskTargetSource row.masks.prime row.masks.quotaO
  let L := 1 - row.x - row.t + (o - m) - row.z
  let W := row.w + o + row.k - row.z - row.t
  let C := 1 - cert.nu - row.x
  let R := n + o - row.rho; let M := o + row.xf + row.vy; let D := o - row.rho - row.vt
  let sec := [(2, srPriceAxes L W C R M D (L + C + row.x + row.k - row.d))]
  let low :=
    match inner, row.swapped, row.terminal with
    | some _, some sw, _ =>
      let inc : SrLists := { R := 1 - row.x, A := 1 - cert.nu, B := 1 + cert.J, X := row.x, G := 0 }
      let mCall (g : ℚ) (mr : SrMaskedInner) : List (ℕ × IncAxes) :=
        let st := inc.transpose row.y row.t g
        let rate := 2 * (1 - slope) * row.b + slope * g
        let (mm, _) := srMaskTargetSource mr.masks.prime mr.masks.quotaF
        let (nn, oo) := srMaskTargetSource mr.masks.prime mr.masks.quotaO
        let Lm := st.R - mr.t + (oo - mm) - mr.z
        let Wm := mr.w - st.G + oo + mr.k - mr.z - mr.t
        let Cm := st.A - st.X
        let Rm := nn + oo - mr.rho; let Mm := oo + mr.xf + mr.vy; let Dm := oo - mr.rho - mr.vt
        let p0 := [(3, srPriceAxes Lm Wm Cm Rm Mm Dm (Lm + Cm + st.X + mr.k - rate))]
        let t0 := srVisiblePriceCalls (st.transpose mr.y mr.t st.G) mr.terminal.1
          (2 * (1 - (inner.map (·.slope)).getD 0) * mr.b + (inner.map (·.slope)).getD 0 * st.G)
          (mr.terminal.1.order.getD mr.terminalOrder) true
        let t1 := srVisiblePriceCalls (st.transpose mr.y mr.t mr.g) mr.terminal.2
          (2 * (1 - (inner.map (·.slope)).getD 0) * mr.b + (inner.map (·.slope)).getD 0 * mr.g)
          (mr.terminal.2.order.getD mr.terminalOrder) true
        p0 ++ t0 ++ t1
      let vCall (g : ℚ) (vr : SrVisibleInner) : List (ℕ × IncAxes) :=
        let st := inc.transpose row.y row.t g
        let rate := 2 * (1 - slope) * row.b + slope * g
        srVisiblePriceCalls st vr.word rate vr.w false ++
        srVisiblePriceCalls (st.transpose vr.word.k 0 st.G) vr.terminal.1 ((vr.w + st.G) / 2 - vr.ell) vr.w true ++
        srVisiblePriceCalls (st.transpose vr.word.k 0 vr.w) vr.terminal.2 ((vr.w + vr.w) / 2 - vr.ell) vr.w true
      mCall 0 sw.masked.1 ++ mCall sw.pivot sw.masked.2 ++
        vCall sw.pivot sw.visible.1 ++ vCall row.g sw.visible.2
    | none, none, some (t0, t1) =>
      srFourthPriceCalls cert row.x (t0.order.getD row.terminalOrder) row.y row.t 0 0 0
        (2 * (1 - slope) * row.b) t0 ++
      srFourthPriceCalls cert row.x (t1.order.getD row.terminalOrder) row.y row.t 0 0 row.g
        (2 * (1 - slope) * row.b + slope * row.g) t1
    | _, _, _ => []
  sec ++ low

def srMiddlePriceCalls (cert : SrCert) (row : SrMiddleAnchor) : List (ℕ × IncAxes) :=
  let T := 1 - row.x; let k := row.y + row.z; let A := T - row.m + row.o
  let L := T + (row.o - row.m) - row.z
  let W := row.w + row.o + k - row.z
  let C := 1 - cert.nu - row.x
  let sec := [(2, srPriceAxes L W C (A - row.rho) (row.o + row.v) (row.o - row.rho)
    (L + C + row.x + k - row.d))]
  let sameFn (t : ℚ) (vtx : SrVertex) : Option ℚ :=
    if t == 0 then some 0
    else vtx.zs.map fun zs =>
      let own := srPsi (T - row.m) row.o t row.prime zs
      min (min row.rho own) (t * row.w + (1 - row.w / T) * min row.rhoW own)
  sec ++ srBranchPriceCalls cert row.x row.w row.d row.branch row.y 0 0 row.z sameFn

def srHighPriceCalls (cert : SrCert) (row : SrHighAnchor) : List (ℕ × IncAxes) :=
  let ins := match row.inside with
    | none => []
    | some br => srBranchPriceCalls cert row.x row.w row.d br row.k 0 0 row.h
        (fun t _ => some (srChi row.m row.S t))
  ins ++ srBranchPriceCalls cert row.x row.w row.d row.outside row.k row.h row.S row.k
    (fun t _ => some (srChi row.m row.f t row.S))

/-- All 45 `(stage, IncAxes)` price calls in `cert` (1 primary + 44 non-primary). -/
def srPriceCalls (cert : SrCert) : List (ℕ × IncAxes) :=
  let famCalls := cert.families.foldl (fun acc fam =>
    let calls := match fam.kind with
      | .small _ slope inner a0 a1 =>
        srSmallPriceCalls cert slope inner a0 ++ srSmallPriceCalls cert slope inner a1
      | .middle a0 a1 =>
        srMiddlePriceCalls cert a0 ++ srMiddlePriceCalls cert a1
      | .grouped a0 a1 =>
        srHighPriceCalls cert a0 ++ srHighPriceCalls cert a1
      | .individual a0 a1 =>
        srHighPriceCalls cert a0 ++ srHighPriceCalls cert a1
    acc ++ calls) []
  (1, srPrimaryIncAxes cert) :: famCalls


end Modular
end APSPResearch

end
end

section

@[expose] public section


namespace APSPResearch
namespace Modular

def srContactPrimary : SrPrimary := {
  k := (21510718889 / 125000000000), v := (365979961 / 40000000000), s := (3099981 / 1000000000), k0 := (113706826051 / 1000000000000),
  xf := (45807039681 / 1000000000000), pa := (5452872867 / 1000000000000), pb := (154999 / 50000000), rho := (23546926913 / 200000000000),
  price := (109646949718001 / 50000000000000), powers := [(679759711377 / 1000000000000), (679759711377 / 1000000000000), (18756292247 / 40000000000), (18756292247 / 40000000000), (679759711377 / 1000000000000), (679759711377 / 1000000000000)],
  masks := { prime := 17, quotaF := [(1437, (1047360171 / 25000000000000)), (1643, (245316967 / 20000000000000)), (1335, (84715849 / 500000000000)), (1751, (10361311121 / 100000000000000)), (2973, (15929363057 / 100000000000000)), (7135, (74566819493 / 100000000000000)), (12271, (491176902447 / 100000000000000)), (14079, (242545511587 / 50000000000000)), (24063, (98853440967 / 20000000000000)), (24543, (244144045007 / 100000000000000)), (28671, (20648425261 / 100000000000000)), (32767, (213246860659 / 50000000000000))], quotaO := [(339, (2297666460331 / 50000000000000)), (295, (2482146521903 / 100000000000000)), (355, (269391204797 / 100000000000000)), (9919, (2464737869 / 100000000000000)), (1239, (46319342073 / 25000000000000))], weights := [((18756292247 / 40000000000), [(8070832581593 / 1000000000000), (1008821011749 / 125000000000), (4035407907621 / 500000000000), (8771283990309 / 1000000000000), (2192914659427 / 250000000000), (5645114097363 / 500000000000), (2458402121973 / 200000000000), (6146042588559 / 500000000000), (13390775447321 / 1000000000000), (13390796895519 / 1000000000000), (14597138813227 / 1000000000000), (15920299237677 / 1000000000000)], [(391641337391 / 100000000000), (1958201362527 / 500000000000), (783270554439 / 200000000000), (12199044660187 / 1000000000000), (1536159011821 / 250000000000)]), ((679759711377 / 1000000000000), [(10075393084947 / 500000000000), (10075393392967 / 500000000000), (20150786176243 / 1000000000000), (4554213751989 / 200000000000), (11385534628727 / 500000000000), (8260265469507 / 250000000000), (37467125695649 / 1000000000000), (37467125826447 / 1000000000000), (2659103129523 / 62500000000), (21272826341417 / 500000000000), (9677171219183 / 200000000000), (1721422449723 / 31250000000)], [(445930218393 / 62500000000), (7134888552611 / 1000000000000), (1426981916521 / 200000000000), (36941545108421 / 1000000000000), (13656014409597 / 1000000000000)])] } }

def srContactFam1 : SrFamily := { stop := (23 / 500), kind := .small [(131 / 200), (131 / 200), (23 / 50), (23 / 50), (131 / 200), (131 / 200)] (23 / 50) (some { prime := 17, slope := (1 / 2), powers := [(139 / 200), (139 / 200), (1 / 2), (1 / 2), (139 / 200), (139 / 200)] }) ({ x := 0, w := (76765996649 / 250000000000), d := (142738801659 / 1000000000000), k := (20540573117 / 125000000000), y := (8288851301 / 1000000000000), t := (4637411721 / 1000000000000), z := (110046070613 / 1000000000000), xf := (41352151301 / 1000000000000), vy := (138980099 / 25000000000), vt := (4637311721 / 1000000000000), rho := (112277572273 / 1000000000000), rhoW := (8424802333 / 50000000000), b := (1301 / 10000), g := (650503 / 2500000), terminalOrder := (76765996649 / 250000000000), masks := { prime := 17, quotaF := [(4399, (1 / 500000000)), (8783, (1 / 500000000)), (1335, (13721271 / 100000000000)), (8863, (1 / 500000000)), (29719, (116711371 / 500000000000)), (128944, (1 / 500000000)), (126952, (255331861 / 31250000000)), (130776, (3641184811 / 500000000000)), (130932, (6446188451 / 1000000000000)), (129012, (3001252943 / 1000000000000)), (131052, (1 / 500000000)), (131068, (1 / 500000000))], quotaO := [(139, (1293078277 / 50000000000)), (4119, (1 / 500000000)), (295, (11699301523 / 1000000000000)), (395, (1158576897 / 500000000000)), (2127, (14537094043 / 1000000000000)), (663, (19320780977 / 1000000000000))], weights := [((23 / 50), [(7453232762803 / 1000000000000), (931568634319 / 125000000000), (7453265623009 / 1000000000000), (4067611995071 / 500000000000), (2034014577551 / 250000000000), (1064428935703 / 100000000000), (11664642086107 / 1000000000000), (29161757923 / 2500000000), (159984840951 / 12500000000), (12798808865659 / 1000000000000), (2812306307561 / 200000000000), (15466232353647 / 1000000000000)], [(383780428831 / 125000000000), (3818258832289 / 1000000000000), (3818400022853 / 1000000000000), (3818376358313 / 1000000000000), (2376752083087 / 500000000000), (594194746251 / 125000000000)]), ((131 / 200), [(17177892129001 / 1000000000000), (4293688445281 / 250000000000), (4294600345101 / 250000000000), (19452745559513 / 1000000000000), (3891281685589 / 200000000000), (5719783923987 / 200000000000), (32638891990903 / 1000000000000), (32638917256083 / 1000000000000), (37351989208389 / 1000000000000), (18676028126539 / 500000000000), (42869121550217 / 1000000000000), (49314131805637 / 1000000000000)], [(1223215441591 / 250000000000), (6654914002203 / 1000000000000), (6655421923393 / 1000000000000), (3327719782813 / 500000000000), (4535019732697 / 500000000000), (4535002184089 / 500000000000)])] }, swapped := some { pivot := (13 / 100), masked := ({ k := (40954792219 / 250000000000), y := (4322936809 / 500000000000), t := (966617517 / 250000000000), z := (6863002249 / 62500000000), xf := (8294794493 / 200000000000), vy := (2806973273 / 500000000000), vt := (966567517 / 250000000000), w := (304794420619 / 1000000000000), rho := (24874659851 / 200000000000), rhoW := (79276381353 / 500000000000), b := (15801273559 / 125000000000), g := (15801423559 / 62500000000), terminalOrder := (65379062101 / 250000000000), masks := { prime := 17, quotaF := [(4399, (1 / 500000000)), (8783, (1 / 500000000)), (1335, (126630879 / 1000000000000)), (8863, (1 / 500000000)), (29719, (131405353 / 500000000000)), (128944, (1 / 500000000)), (126952, (5461108551 / 1000000000000)), (130776, (75297957 / 12500000000)), (130932, (6791437221 / 1000000000000)), (129012, (149173123 / 31250000000)), (131052, (1 / 500000000)), (131068, (439910899 / 1000000000000))], quotaO := [(139, (1 / 500000000)), (4119, (36077695107 / 1000000000000)), (295, (2130696047 / 100000000000)), (395, (6746861803 / 1000000000000)), (2127, (2742818387 / 500000000000)), (663, (1213157773 / 250000000000))], weights := [((1 / 2), [(1124909313621 / 125000000000), (449893255669 / 50000000000), (8999354381649 / 1000000000000), (1973996432359 / 200000000000), (987150694199 / 100000000000), (819156799711 / 62500000000), (14434017598757 / 1000000000000), (7217076407889 / 500000000000), (7959262970053 / 500000000000), (3183713007731 / 200000000000), (8791149281629 / 500000000000), (9721569319393 / 500000000000)], [(10571734419 / 3125000000), (4281748486831 / 1000000000000), (5352183973 / 1250000000), (2140849244039 / 500000000000), (2714230081533 / 500000000000), (33927701819 / 6250000000)]), ((139 / 200), [(4164061011757 / 200000000000), (10407004914519 / 500000000000), (20821363098503 / 1000000000000), (4734330449481 / 200000000000), (23676748680973 / 1000000000000), (8805809812873 / 250000000000), (40349223361209 / 1000000000000), (40349306482603 / 1000000000000), (46359578593207 / 1000000000000), (46359610114881 / 1000000000000), (53439098479629 / 1000000000000), (61740982230463 / 1000000000000)], [(269383505677 / 50000000000), (3725154936991 / 500000000000), (7450325841239 / 1000000000000), (931292295299 / 125000000000), (10338268432891 / 1000000000000), (2584568136867 / 250000000000)])] }, terminal := ({ k := (137410452029 / 1000000000000), m := (35915835873 / 125000000000), f := (2340050959793873 / 4984500000000000), o := (124046507873 / 1000000000000), order := some (263896693563 / 1000000000000) }, { k := (434693573 / 50000000000), m := (163894121333 / 500000000000), f := (6466096164701191 / 9969000000000000), o := (18997182299 / 250000000000) }) }, { k := (105884147029 / 1000000000000), y := (8714271099 / 1000000000000), t := (2321686799 / 500000000000), z := (57711012993 / 1000000000000), xf := (34815289339 / 1000000000000), vy := (5544467017 / 1000000000000), vt := (2321586799 / 500000000000), w := (76727024447 / 250000000000), rho := (52641757429 / 500000000000), rhoW := (151 / 1000), b := (76725824447 / 500000000000), g := (76726424447 / 250000000000), terminalOrder := (76726824447 / 250000000000), masks := { prime := 17, quotaF := [(4399, (1 / 500000000)), (8783, (1 / 500000000)), (1335, (1 / 500000000)), (8863, (1 / 500000000)), (29719, (1 / 500000000)), (128944, (1 / 500000000)), (126952, (5894178613 / 500000000000)), (130776, (8557568947 / 1000000000000)), (130932, (1433923871 / 250000000000)), (129012, (61682033 / 31250000000)), (131052, (1 / 500000000)), (131068, (1 / 500000000))], quotaO := [(139, (12935366077 / 1000000000000)), (4119, (1 / 500000000)), (295, (7994254013 / 1000000000000)), (395, (1417634669 / 200000000000)), (2127, (27444681 / 1953125000)), (663, (10201510407 / 500000000000))], weights := [((1 / 2), [(8840503231953 / 1000000000000), (8839421683223 / 1000000000000), (8840609326403 / 1000000000000), (4860204665553 / 500000000000), (4861146350059 / 500000000000), (1303344147953 / 100000000000), (7205422561897 / 500000000000), (72054423233 / 5000000000), (15960340887939 / 1000000000000), (15960362821999 / 1000000000000), (88531858349 / 5000000000), (19672817387551 / 1000000000000)], [(68007249903 / 20000000000), (2143176715141 / 500000000000), (2143278403453 / 500000000000), (2143266430951 / 500000000000), (338154418563 / 62500000000), (5410558159967 / 1000000000000)]), ((139 / 200), [(4071811772389 / 200000000000), (2035322633357 / 100000000000), (5090041181967 / 250000000000), (23204596172729 / 1000000000000), (23217991942107 / 1000000000000), (34943869264327 / 1000000000000), (40254599250303 / 1000000000000), (8050917240993 / 200000000000), (5816823664063 / 125000000000), (23267295673457 / 500000000000), (13495505647161 / 250000000000), (12560634010179 / 200000000000)], [(5425890026947 / 1000000000000), (7462389538839 / 1000000000000), (74630578343 / 10000000000), (1865767097139 / 250000000000), (160762509291 / 15625000000), (160761829763 / 15625000000)])] }, terminal := ({ k := (76726224447 / 500000000000), m := (238810084593 / 1000000000000), f := (29144206017319 / 62306250000000), o := (66704497857 / 1000000000000), order := some (76726224447 / 250000000000) }, { k := (1 / 500000), m := (125946929591 / 500000000000), f := (6383852457333799 / 9969000000000000), o := (1188487421 / 25000000000) }) }), visible := ({ word := { k := (92731811753 / 1000000000000), m := (173027009783 / 1000000000000), f := (169678638589 / 500000000000), o := (266222714767 / 1000000000000), proj := some { r := 1, y := (92731011753 / 1000000000000) } }, w := (147783948151 / 500000000000), ell := (1 / 1250000), terminal := ({ k := (147783948151 / 1000000000000), m := (11 / 50), f := (2524491959764187 / 4984500000000000), o := (9 / 200) }, { k := (1 / 5000000), m := (11 / 50), f := (6522240104845693 / 9969000000000000), o := (9 / 200) }) }, { word := { k := (7644723049 / 500000000000), m := (778890163 / 2500000000), f := (301978051159 / 500000000000), o := (3096886149 / 31250000000), proj := some { r := (391596629469 / 1000000000000), y := (15288646099 / 1000000000000) } }, w := (538151943 / 1953125000), ell := (1 / 1250000), terminal := ({ k := (538151943 / 3906250000), m := (11 / 50), f := (213942554243971 / 398760000000000), o := (9 / 200) }, { k := (1 / 5000000), m := (11 / 50), f := (6721960062559627 / 9969000000000000), o := (9 / 200) }) }) } }) ({ x := (23 / 500), w := (38036113253 / 125000000000), d := (164509640639 / 1000000000000), k := (17472333173 / 125000000000), y := (8047870301 / 1000000000000), t := (4284662753 / 1000000000000), z := (17846054027 / 200000000000), xf := (7643152439 / 200000000000), vy := (629805131 / 125000000000), vt := (4284562753 / 1000000000000), rho := (12930976347 / 125000000000), rhoW := (151 / 1000), b := (3479 / 25000), g := (695803 / 2500000), terminalOrder := (38036113253 / 125000000000), masks := { prime := 17, quotaF := [(4399, (1 / 500000000)), (8783, (1 / 500000000)), (1335, (41425419 / 500000000000)), (8863, (1 / 500000000)), (29719, (58443817 / 200000000000)), (128944, (1 / 500000000)), (126952, (6352920443 / 1000000000000)), (130776, (3475506173 / 500000000000)), (130932, (394128479 / 50000000000)), (129012, (2745044199 / 500000000000)), (131052, (1 / 500000000)), (131068, (700807837 / 1000000000000))], quotaO := [(139, (14250286191 / 500000000000)), (4119, (1 / 500000000)), (295, (5814368509 / 500000000000)), (395, (1 / 500000000)), (2127, (812461047 / 62500000000)), (663, (15618090193 / 1000000000000))], weights := [((23 / 50), [(7594031475683 / 1000000000000), (7592989085901 / 1000000000000), (7594119402089 / 1000000000000), (2065443655969 / 250000000000), (1032863906091 / 125000000000), (5349742344427 / 500000000000), (5841197787309 / 500000000000), (1460307879479 / 125000000000), (2554152477707 / 200000000000), (12770783948981 / 1000000000000), (6989047571569 / 500000000000), (1531506548357 / 100000000000)], [(1531818074473 / 500000000000), (954466007687 / 250000000000), (3818038667049 / 1000000000000), (3817971989071 / 1000000000000), (4762653928111 / 1000000000000), (2381351621591 / 500000000000)]), ((131 / 200), [(881800214603 / 50000000000), (17630576265811 / 1000000000000), (4409287242767 / 250000000000), (19881690355679 / 1000000000000), (3977333784859 / 200000000000), (14407303200369 / 500000000000), (32711630865511 / 1000000000000), (32711593825349 / 1000000000000), (37233381688401 / 1000000000000), (37233402585323 / 1000000000000), (42500708770761 / 1000000000000), (48612340069199 / 1000000000000)], [(2438841051653 / 500000000000), (103967766351 / 15625000000), (6654620920347 / 1000000000000), (207950818063 / 31250000000), (9095161513897 / 1000000000000), (568446105813 / 62500000000)])] }, swapped := some { pivot := (13 / 100), masked := ({ k := (153952958139 / 1000000000000), y := (3289258221 / 500000000000), t := (1481796343 / 500000000000), z := (102316193477 / 1000000000000), xf := (1101441871 / 31250000000), vy := (19331377 / 5000000000), vt := (1481696343 / 500000000000), w := (38035738253 / 125000000000), rho := (51538649989 / 500000000000), rhoW := (151804346717 / 1000000000000), b := (126572041383 / 1000000000000), g := (126573241383 / 500000000000), terminalOrder := (6546030549 / 25000000000), masks := { prime := 17, quotaF := [(4399, (1 / 500000000)), (8783, (1 / 500000000)), (1335, (1 / 500000000)), (8863, (1 / 500000000)), (29719, (1 / 500000000)), (128944, (47193769 / 200000000000)), (126952, (29957817 / 40000000000)), (130776, (767882277 / 1000000000000)), (130932, (3067905071 / 500000000000)), (129012, (419594123 / 100000000000)), (131052, (2607529059 / 250000000000)), (131068, (712365017 / 125000000000))], quotaO := [(139, (41875975349 / 1000000000000)), (4119, (306018419 / 62500000000)), (295, (2610337693 / 125000000000)), (395, (1 / 500000000)), (2127, (1 / 500000000)), (663, (1 / 500000000))], weights := [((1 / 2), [(655889118503 / 62500000000), (10491859297919 / 1000000000000), (1049408069159 / 100000000000), (11230358791667 / 1000000000000), (11233271698527 / 1000000000000), (553318026259 / 40000000000), (14848908611801 / 1000000000000), (14848923634667 / 1000000000000), (797853465709 / 50000000000), (15957070187203 / 1000000000000), (3433611782167 / 200000000000), (4621866488951 / 250000000000)], [(334143367893 / 100000000000), (4298604054737 / 1000000000000), (2149351037817 / 500000000000), (1074150406171 / 250000000000), (2769613166687 / 500000000000), (2768354079497 / 500000000000)]), ((139 / 200), [(5158884303397 / 200000000000), (5155998525367 / 200000000000), (12896609706367 / 500000000000), (28348026375667 / 1000000000000), (28367363198657 / 1000000000000), (37995519779299 / 1000000000000), (8398735016193 / 200000000000), (20996820568673 / 500000000000), (46521926313431 / 1000000000000), (11630464082147 / 250000000000), (10334202441201 / 200000000000), (28745599163213 / 500000000000)], [(1058597069291 / 200000000000), (7493038139637 / 1000000000000), (7492966183199 / 1000000000000), (233843919197 / 31250000000), (10644428220809 / 1000000000000), (2126094152401 / 200000000000)])] }, terminal := ({ k := (14604104587 / 125000000000), m := (288272167407 / 1000000000000), f := (2419804486366781 / 4984500000000000), o := (25245174639 / 200000000000), order := some (26653561831 / 100000000000) }, { k := (4347569597 / 500000000000), m := (164042857679 / 500000000000), f := (6461550027450901 / 9969000000000000), o := (19089874079 / 250000000000) }) }, { k := (18192033449 / 200000000000), y := (1638862971 / 200000000000), t := (609947301 / 200000000000), z := (48151643689 / 1000000000000), xf := (5887933733 / 200000000000), vy := (3539499341 / 1000000000000), vt := (609907301 / 200000000000), w := (38035738253 / 125000000000), rho := (5396064341 / 62500000000), rhoW := (151 / 1000), b := (38035138253 / 250000000000), g := (38035438253 / 125000000000), terminalOrder := (38035638253 / 125000000000), masks := { prime := 17, quotaF := [(4399, (1 / 500000000)), (8783, (1 / 500000000)), (1335, (4841841 / 100000000000)), (8863, (1 / 500000000)), (29719, (72370367 / 1000000000000)), (128944, (1016844003 / 1000000000000)), (126952, (383733143 / 100000000000)), (130776, (1828949719 / 500000000000)), (130932, (4803829561 / 1000000000000)), (129012, (285957647 / 125000000000)), (131052, (2192776697 / 1000000000000)), (131068, (3423437073 / 250000000000))], quotaO := [(139, (19377949883 / 500000000000)), (4119, (1 / 500000000)), (295, (10492765967 / 1000000000000)), (395, (1 / 500000000)), (2127, (7261841709 / 1000000000000)), (663, (1 / 500000000))], weights := [((1 / 2), [(205120290891 / 20000000000), (5127760996023 / 500000000000), (40062573771 / 3906250000), (11029126791179 / 1000000000000), (5514872219253 / 500000000000), (2748933093161 / 200000000000), (462501342873 / 31250000000), (7400053063333 / 500000000000), (398591663543 / 25000000000), (3985920697491 / 250000000000), (3356246407 / 195312500), (18527710901897 / 1000000000000)], [(417888017967 / 125000000000), (1073730048687 / 250000000000), (4296223841449 / 1000000000000), (2146860969579 / 500000000000), (5526080947313 / 1000000000000), (345292687503 / 62500000000)]), ((139 / 200), [(24817443828461 / 1000000000000), (12407756946743 / 500000000000), (248176770037 / 10000000000), (27508722682227 / 1000000000000), (3438849027639 / 125000000000), (3761354775259 / 100000000000), (5224089682337 / 125000000000), (10448192763847 / 250000000000), (1452518118351 / 31250000000), (46480558605413 / 1000000000000), (12937051229603 / 250000000000), (57654091628317 / 1000000000000)], [(5296421188527 / 1000000000000), (37414522603 / 5000000000), (7488963366399 / 1000000000000), (3738408535657 / 500000000000), (1060429357089 / 100000000000), (5298464806027 / 500000000000)])] }, terminal := ({ k := (8071484563 / 62500000000), m := (238810084593 / 1000000000000), f := (4933925395752859 / 9969000000000000), o := (66704497857 / 1000000000000), order := some (304285106023 / 1000000000000) }, { k := (1 / 500000), m := (125946929591 / 500000000000), f := (1282479085323623 / 1993800000000000), o := (1188487421 / 25000000000) }) }), visible := ({ word := { k := (90147905279 / 1000000000000), m := (168775573297 / 1000000000000), f := (102014300769 / 250000000000), o := (191387685621 / 1000000000000), proj := some { r := 1, y := (71628264493 / 1000000000000) } }, w := (38035863253 / 125000000000), ell := (1 / 1250000), terminal := ({ k := (32285863253 / 250000000000), m := (11 / 50), f := (5150293547239447 / 9969000000000000), o := (9 / 200) }, { k := (1 / 5000000), m := (11 / 50), f := (257508905460643 / 398760000000000), o := (9 / 200) }) }, { word := { k := (4978960977 / 250000000000), m := (272989699271 / 1000000000000), f := (70867227567 / 125000000000), o := (103887286729 / 1000000000000), proj := some { r := (498057307083 / 1000000000000), y := (4978760977 / 250000000000) } }, w := (303138748827 / 1000000000000), ell := (1 / 1250000), terminal := ({ k := (257138748827 / 2000000000000), m := (11 / 50), f := (10334925031769573 / 19938000000000000), o := (9 / 200) }, { k := (1 / 5000000), m := (11 / 50), f := (806146076951621 / 1246125000000000), o := (9 / 200) }) }) } }) }

def srContactFam2 : SrFamily := { stop := (2 / 25), kind := .small [(1 / 2), (1 / 2), (12 / 25), (12 / 25), (1 / 2), (1 / 2)] (12 / 25) (none) ({ x := (23 / 500), w := (301565650769 / 1000000000000), d := (164840964669 / 1000000000000), k := (1367216861 / 10000000000), y := (1517826757 / 1000000000000), t := (2920676681 / 1000000000000), z := (46685516397 / 500000000000), xf := (211214809 / 50000000000), vy := (345025447 / 1000000000000), vt := (2920176681 / 1000000000000), rho := (55741526683 / 500000000000), rhoW := (151 / 1000), b := (28217777711 / 200000000000), g := (28218377711 / 100000000000), terminalOrder := (145943171221 / 500000000000), masks := { prime := 17, quotaF := [(4399, (1 / 500000000)), (8783, (1 / 500000000)), (1335, (1 / 500000000)), (8863, (1 / 500000000)), (29719, (1 / 500000000)), (128944, (1 / 500000000)), (126952, (1167204489 / 500000000000)), (130776, (116585749 / 25000000000)), (130932, (2109189111 / 250000000000)), (129012, (2546156357 / 250000000000)), (131052, (1590089193 / 1000000000000)), (131068, (1 / 500000000))], quotaO := [(139, (1 / 500000000)), (4119, (4298925011 / 100000000000)), (295, (5659567503 / 250000000000)), (395, (2147476621 / 1000000000000)), (2127, (64823617 / 62500000000)), (663, (551058093 / 500000000000))], weights := [((12 / 25), [(858990451489 / 100000000000), (1073405575687 / 125000000000), (4294996007151 / 500000000000), (4658203537621 / 500000000000), (9319987853007 / 1000000000000), (478846367059 / 40000000000), (13039759530431 / 1000000000000), (6519873688767 / 500000000000), (7112669084997 / 500000000000), (14225333092547 / 1000000000000), (15544070071207 / 1000000000000), (2125671895183 / 125000000000)], [(1608356118013 / 500000000000), (4042788083529 / 1000000000000), (4042792918643 / 1000000000000), (808558454547 / 200000000000), (2544526019813 / 500000000000), (2544525030171 / 500000000000)]), ((1 / 2), [(1876841473241 / 200000000000), (9380947910983 / 1000000000000), (2346081388191 / 250000000000), (2042362633273 / 200000000000), (5108130355047 / 500000000000), (1657696643033 / 125000000000), (1812317866579 / 125000000000), (7249254929163 / 500000000000), (7938649744847 / 500000000000), (3969321442583 / 250000000000), (17418419681361 / 1000000000000), (9566961590661 / 500000000000)], [(3374722810951 / 1000000000000), (4280911961937 / 1000000000000), (2140459909923 / 500000000000), (4280925180701 / 1000000000000), (5439826098537 / 1000000000000), (5439827473997 / 1000000000000)])] }, terminal := some ({ k := (9676825417 / 62500000000), m := (81862612311 / 500000000000), f := (328803837631 / 1000000000000), o := (6521228279 / 31250000000), proj := some { r := 1, y := (9676700417 / 62500000000) }, order := some (301563650769 / 1000000000000) }, { k := (2425921333 / 250000000000), m := (287034546489 / 1000000000000), f := (303247912491 / 500000000000), o := (21447536811 / 250000000000), proj := some { r := (146738102951 / 1000000000000), y := (2425421333 / 250000000000) } }) }) ({ x := (2 / 25), w := (61978883633 / 200000000000), d := (90503515183 / 500000000000), k := (128884387797 / 1000000000000), y := (1067617637 / 500000000000), t := (773849779 / 200000000000), z := (87107163687 / 1000000000000), xf := (107569209 / 25000000000), vy := (209189213 / 500000000000), vt := (773749779 / 200000000000), rho := (28616819603 / 250000000000), rhoW := (151 / 1000), b := (147740784271 / 1000000000000), g := (147743784271 / 500000000000), terminalOrder := (307603634271 / 1000000000000), masks := { prime := 17, quotaF := [(4399, (1 / 500000000)), (8783, (1 / 500000000)), (1335, (650303 / 62500000000)), (8863, (1 / 500000000)), (29719, (16423303 / 62500000000)), (128944, (1 / 500000000)), (126952, (3243369851 / 500000000000)), (130776, (1560895033 / 250000000000)), (130932, (251068641 / 40000000000)), (129012, (3243205697 / 1000000000000)), (131052, (1 / 500000000)), (131068, (2434111529 / 1000000000000))], quotaO := [(139, (1 / 500000000)), (4119, (8108532251 / 500000000000)), (295, (676139451 / 50000000000)), (395, (743497011 / 62500000000)), (2127, (11904929899 / 1000000000000)), (663, (16043294419 / 1000000000000))], weights := [((12 / 25), [(1677053531451 / 200000000000), (4192127506041 / 500000000000), (8385467291821 / 1000000000000), (2284613039333 / 250000000000), (1142428789903 / 125000000000), (5947226891111 / 500000000000), (6503894970573 / 500000000000), (13007797753003 / 1000000000000), (7120495052633 / 500000000000), (14240995640081 / 1000000000000), (3902242479661 / 250000000000), (684962539719 / 40000000000)], [(1622911272919 / 500000000000), (2024665563597 / 500000000000), (809867911213 / 200000000000), (809867147637 / 200000000000), (632402126279 / 125000000000), (316200818049 / 62500000000)]), ((1 / 2), [(9149319526847 / 1000000000000), (4574049857543 / 500000000000), (114369775209 / 12500000000), (10007029343301 / 1000000000000), (5004091240339 / 500000000000), (6586238232967 / 500000000000), (7230716537743 / 500000000000), (2892286909311 / 200000000000), (15895646480733 / 1000000000000), (15895651727001 / 1000000000000), (17494046297937 / 1000000000000), (9636168049963 / 500000000000)], [(53227627841 / 15625000000), (428814701923 / 100000000000), (268009606573 / 62500000000), (4288152231 / 1000000000), (5406541471803 / 1000000000000), (2703267440097 / 500000000000)])] }, terminal := some ({ k := (156240002523 / 1000000000000), m := (74268437617 / 500000000000), f := (22199610603 / 62500000000), o := (337011347 / 1953125000), proj := some { r := 1, y := (132936476913 / 1000000000000) }, order := some (61978483633 / 200000000000) }, { k := (12108672337 / 1000000000000), m := (296567254173 / 1000000000000), f := (15114535287 / 25000000000), o := (8697785239 / 125000000000), proj := some { r := (7517176317 / 50000000000), y := (8140490343 / 1000000000000) } }) }) }

def srContactFam3 : SrFamily := { stop := (13 / 100), kind := .small [(1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 2), (1 / 2)] (1 / 2) (none) ({ x := (2 / 25), w := (152703552531 / 500000000000), d := (90922938031 / 500000000000), k := (123560629 / 1000000000), y := (147570421 / 100000000000), t := (3215085893 / 1000000000000), z := (80945035779 / 1000000000000), xf := (3 / 2500000), vy := (3 / 2500000), vt := (3214985893 / 1000000000000), rho := (22476691083 / 200000000000), rhoW := (151 / 1000), b := (75204078213 / 500000000000), g := (75204378213 / 250000000000), terminalOrder := (152703552531 / 500000000000), masks := { prime := 17, quotaF := [(4399, (1 / 500000000)), (8783, (1 / 500000000)), (1335, (1 / 500000000)), (8863, (1 / 500000000)), (29719, (1 / 500000000)), (128944, (1 / 500000000)), (126952, (3522775203 / 1000000000000)), (130776, (3426167173 / 1000000000000)), (130932, (1712319397 / 250000000000)), (129012, (2726881677 / 500000000000)), (131052, (125756851 / 20000000000)), (131068, (47355589 / 31250000000))], quotaO := [(139, (1 / 500000000)), (4119, (40051150011 / 1000000000000)), (295, (433659821 / 20000000000)), (395, (193344981 / 62500000000)), (2127, (941758227 / 500000000000)), (663, (558300411 / 500000000000))], weights := [((1 / 2), [(2421804717083 / 250000000000), (9684761048653 / 1000000000000), (9687208140899 / 1000000000000), (10491582260791 / 1000000000000), (2098979059439 / 200000000000), (13412065536793 / 1000000000000), (14581212928107 / 1000000000000), (14581209807157 / 1000000000000), (63493377223 / 4000000000), (3968336109679 / 250000000000), (4326065886449 / 250000000000), (9442041670963 / 500000000000)], [(843927678033 / 250000000000), (2140481752251 / 500000000000), (535119757187 / 125000000000), (856189427599 / 200000000000), (1087665931823 / 200000000000), (2719160225899 / 500000000000)])] }, terminal := some ({ k := (7716022197 / 50000000000), m := (126954045211 / 500000000000), f := (88361535877 / 200000000000), o := (92343971613 / 1000000000000) }, { k := (458979221 / 100000000000), m := (131770957689 / 500000000000), f := (614782475953 / 1000000000000), o := (2763993071 / 40000000000) }) }) ({ x := (13 / 100), w := (1597 / 5000), d := (101911208417 / 500000000000), k := (112803654233 / 1000000000000), y := (13812199 / 6250000000), t := (4959448173 / 1000000000000), z := (71190081847 / 1000000000000), xf := (3 / 2500000), vy := (3 / 2500000), vt := (4959348173 / 1000000000000), rho := (115314198683 / 1000000000000), rhoW := (151 / 1000), b := (159699 / 1000000), g := (399249 / 1250000), terminalOrder := (1597 / 5000), masks := { prime := 17, quotaF := [(4399, (1 / 500000000)), (8783, (1 / 500000000)), (1335, (169871461 / 1000000000000)), (8863, (1 / 500000000)), (29719, (254480339 / 1000000000000)), (128944, (1 / 500000000)), (126952, (6669472599 / 1000000000000)), (130776, (732654547 / 125000000000)), (130932, (4793513599 / 1000000000000)), (129012, (1070645543 / 1000000000000)), (131052, (1 / 500000000)), (131068, (5238630257 / 1000000000000))], quotaO := [(139, (4020114433 / 500000000000)), (4119, (1 / 500000000)), (295, (4880607339 / 1000000000000)), (395, (7437000547 / 1000000000000)), (2127, (6663970841 / 500000000000)), (663, (33229267619 / 1000000000000))], weights := [((1 / 2), [(2324380340221 / 250000000000), (581072649233 / 62500000000), (145274199473 / 15625000000), (10151461241387 / 1000000000000), (10151704396509 / 1000000000000), (3314459542307 / 250000000000), (14506268810757 / 1000000000000), (14506272339199 / 1000000000000), (15883515416903 / 1000000000000), (15883520838467 / 1000000000000), (17404154574367 / 1000000000000), (9540631439097 / 500000000000)], [(342457319577 / 100000000000), (1073939856761 / 250000000000), (4296080447991 / 1000000000000), (4296085173477 / 1000000000000), (21585496009 / 4000000000), (5396385729977 / 1000000000000)])] }, terminal := some ({ k := (15970016353 / 100000000000), m := (235058830711 / 1000000000000), f := (455028122973 / 1000000000000), o := (59750913497 / 1000000000000) }, { k := (1 / 1000000), m := (30488891729 / 125000000000), f := (636879426353 / 1000000000000), o := (37598773647 / 1000000000000) }) }) }

def srContactFam4 : SrFamily := { stop := (20471273 / 100000000), kind := .middle ({ x := (13 / 100), w := (301056836663 / 1000000000000), d := (50975659289 / 250000000000), prime := 17, y := (85528818331 / 1000000000000), m := (152005383613 / 1000000000000), f := (3196678135202011 / 9969000000000000), o := (295861719587 / 1000000000000), v := (42588959043 / 500000000000), z := (464991247 / 40000000000), rho := (3152962129 / 200000000000), rhoW := (7 / 100), zh := (425581460537 / 1000000000000), branch := { ell := (1 / 1000000), bound := (171422542567 / 1000000000000), terminal := ({ k := (301056836663 / 2000000000000), m := (11 / 50), f := (994589290011 / 2000000000000), o := (9 / 200) }, { k := (1 / 10000000), m := (11 / 50), f := (647822963337 / 1000000000000), o := (9 / 200) }), vertices := [{ word := { k := (21473406059 / 250000000000), m := (223516089157 / 1000000000000), f := (3427298643770581 / 9969000000000000), o := (186833929821 / 1000000000000), proj := some { r := 1, y := (7021585797 / 100000000000) } }, g := 0, t := some (97931172389 / 500000000000), zs := some (50634149147 / 125000000000) }, { word := { k := (5350736251 / 62500000000), m := (235497376541 / 1000000000000), f := (4389349573828381 / 9969000000000000), o := (90611517841 / 1000000000000), proj := some { r := (999127571233 / 1000000000000), y := (19023149857 / 500000000000) } }, g := (2 / 25), t := some (169354535687 / 1000000000000), zs := some (50634149147 / 125000000000) }, { word := { k := (85530660231 / 1000000000000), m := (4681629591 / 20000000000), f := (2156353583800781 / 4984500000000000), o := (98380711277 / 1000000000000), proj := some { r := (199809583317 / 200000000000), y := (4061729787 / 100000000000) } }, g := (93 / 1000), t := some (14590833977 / 125000000000), zs := some (50634149147 / 125000000000) }, { word := { k := (85528018331 / 1000000000000), m := (215091687187 / 1000000000000), f := (4663430712727507 / 9969000000000000), o := (3950121017 / 62500000000) }, g := (27 / 200), t := some 0 }, { word := { k := (171056836663 / 2000000000000), m := (6 / 25), f := (9390701630836181 / 19938000000000000), o := (3 / 50) }, g := (431056836663 / 2000000000000) }] } }) ({ x := (20471273 / 100000000), w := (1597 / 5000), d := (47746027889 / 200000000000), prime := 17, y := (17650899989 / 500000000000), m := (109030165933 / 500000000000), f := (46825305082117 / 99690000000000), o := (89349145361 / 500000000000), v := (17650699989 / 500000000000), z := (11662612777 / 500000000000), rho := (7681858563 / 250000000000), rhoW := (7 / 100), zh := (62263241 / 156250000), branch := { ell := (1 / 1000000), bound := (93498504529 / 1000000000000), terminal := ({ k := (1597 / 10000), m := (11 / 50), f := (4697799 / 10000000), o := (9 / 200) }, { k := (1 / 10000000), m := (11 / 50), f := (3147399 / 5000000), o := (9 / 200) }), vertices := [{ word := { k := (8908727 / 200000000), m := (47 / 200), f := (2516491641752159 / 4984500000000000), o := (99 / 1000), proj := some { r := (247464638889 / 250000000000), y := (40668466861 / 1000000000000) } }, g := 0, t := some (76861735291 / 250000000000), zs := some (350022961353 / 1000000000000) }, { word := { k := (58196604551 / 1000000000000), m := (234025499471 / 1000000000000), f := (2452562171343083 / 4984500000000000), o := (98172684057 / 1000000000000), proj := some { r := (999049085517 / 1000000000000), y := (19734859119 / 500000000000) } }, g := (47 / 500), t := some (19 / 100), zs := some (350022961353 / 1000000000000) }, { word := { k := (11468807 / 200000000), m := (202557394531 / 1000000000000), f := (2522947168408997 / 4984500000000000), o := (21226119949 / 250000000000), proj := some { r := (61380521251 / 62500000000), y := (17279454423 / 500000000000) } }, g := (29 / 250), t := some 0, zs := some (19348863677 / 62500000000) }, { word := { k := (11468647 / 200000000), m := (39471435761 / 200000000000), f := (5528648932702621 / 9969000000000000), o := (36479700913 / 1000000000000) }, g := (149 / 1000), t := some 0 }, { word := { k := (11468727 / 200000000), m := (6 / 25), f := (2647087535552159 / 4984500000000000), o := (3 / 50) }, g := (52411273 / 200000000) }] } }) }

def srContactFam5 : SrFamily := { stop := (28303221 / 100000000), kind := .grouped ({ x := (20471273 / 100000000), w := (1597 / 5000), d := (238730096423 / 1000000000000), k := (34464913259 / 1000000000000), m := (1512093291 / 7812500000), f := (4744130163636373 / 9969000000000000), h := (70037399 / 3125000000), S := (10834716039 / 62500000000), inside := some { ell := (1 / 1000000), bound := (93388118401 / 1000000000000), terminal := ({ k := (1597 / 10000), m := (11 / 50), f := (4697799 / 10000000), o := (9 / 200) }, { k := (1 / 10000000), m := (11 / 50), f := (3147399 / 5000000), o := (9 / 200) }), vertices := [{ word := { k := (44420404241 / 1000000000000), m := (58756093259 / 250000000000), f := (5042206822389931 / 9969000000000000), o := (99034695401 / 1000000000000), proj := some { r := (247464638889 / 250000000000), y := (40680660973 / 1000000000000) } }, g := 0, t := some (38751268787 / 125000000000) }, { word := { k := (29461477571 / 500000000000), m := (184512085143 / 1000000000000), f := (1117309127414137 / 2492250000000000), o := (142007348907 / 1000000000000), proj := some { r := (499998671339 / 500000000000), y := (13556078121 / 250000000000) } }, g := (17 / 200), t := some (30509259207 / 250000000000) }, { word := { k := (58340023863 / 1000000000000), m := (164545231003 / 1000000000000), f := (4392998436559303 / 9969000000000000), o := (150237794791 / 1000000000000), proj := some { r := 1, y := (56997906387 / 1000000000000) } }, g := (449 / 5000), t := some (43056719727 / 500000000000) }, { word := { k := (7268821787 / 125000000000), m := (83684213213 / 500000000000), f := (1115250877829137 / 2492250000000000), o := (143605589753 / 1000000000000), proj := some { r := 1, y := (6866747841 / 125000000000) } }, g := (23 / 250), t := some (1 / 1000000000000) }, { word := { k := (14531812977 / 250000000000), m := (108210326123 / 500000000000), f := (5325418683032557 / 9969000000000000), o := (2845929649 / 50000000000) }, g := (121 / 1000), t := some 0 }, { word := { k := (11468727 / 200000000), m := (6 / 25), f := (5302512013406029 / 9969000000000000), o := (3 / 50) }, g := (52411273 / 200000000) }] }, outside := { ell := (1 / 1000000), bound := (80857169801 / 1000000000000), terminal := ({ k := (1597 / 10000), m := (11 / 50), f := (3076199173 / 6250000000), o := (9 / 200) }, { k := (1 / 10000000), m := (11 / 50), f := (1018580887 / 1562500000), o := (9 / 200) }), vertices := [{ word := { k := (29637803891 / 1000000000000), m := (5297536387 / 20000000000), f := (348226586112919 / 996900000000000), o := (24235255179 / 250000000000), proj := some { r := (740825052773 / 1000000000000), y := (29635803547 / 1000000000000) } }, g := 0, t := some (73466539757 / 250000000000) }, { word := { k := (23196003271 / 500000000000), m := (204955585593 / 1000000000000), f := (755320325689411 / 2492250000000000), o := (126428623499 / 1000000000000), proj := some { r := (238266272111 / 250000000000), y := (23195003271 / 500000000000) } }, g := (1049 / 10000), t := some (3137778681 / 62500000000) }, { word := { k := (11551562511 / 250000000000), m := (7996004193 / 40000000000), f := (306892933108837 / 996900000000000), o := (121834760343 / 1000000000000), proj := some { r := (97645811477 / 100000000000), y := (11551062511 / 250000000000) } }, g := (543 / 5000), t := some (196606501 / 50000000000) }, { word := { k := (5767720389 / 125000000000), m := (57560437447 / 250000000000), f := (1786569718476719 / 4984500000000000), o := (71321445503 / 1000000000000) }, g := (1 / 8), t := some 0 }, { word := { k := (1153441279 / 25000000000), m := (6 / 25), f := (3686043919222333 / 9969000000000000), o := (3 / 50) }, g := (6831558721 / 25000000000) }] } }) ({ x := (28303221 / 100000000), w := (1597 / 5000), d := (58395148281 / 200000000000), k := (2914920133 / 250000000000), m := (96809742449 / 500000000000), f := (254601196696151 / 498450000000000), h := (47564541 / 8000000000), S := (5039472809 / 31250000000), inside := some { ell := (1 / 1000000), bound := (33728895921 / 1000000000000), terminal := ({ k := (1597 / 10000), m := (11 / 50), f := (4697799 / 10000000), o := (9 / 200) }, { k := (1 / 10000000), m := (11 / 50), f := (3147399 / 5000000), o := (9 / 200) }), vertices := [{ word := { k := (2193377943 / 500000000000), m := (15616093747 / 62500000000), f := (5984604145288411 / 9969000000000000), o := (67340792563 / 1000000000000), proj := some { r := (38013890951 / 250000000000), y := (2192377943 / 500000000000) } }, g := 0, t := some (337036768383 / 1000000000000) }, { word := { k := (22068965389 / 1000000000000), m := (243813377093 / 1000000000000), f := (1112402103689003 / 1993800000000000), o := (11506169643 / 125000000000), proj := some { r := (76222743107 / 125000000000), y := (22066965389 / 1000000000000) } }, g := (523 / 6250), t := some (232204301187 / 1000000000000) }, { word := { k := (21743879367 / 1000000000000), m := (121421487433 / 500000000000), f := (5583386081023087 / 9969000000000000), o := (45115119939 / 500000000000), proj := some { r := (610532775029 / 1000000000000), y := (21741879367 / 1000000000000) } }, g := (2127 / 25000), t := some (8347195863 / 50000000000) }, { word := { k := (1949785291 / 100000000000), m := (224676232613 / 1000000000000), f := (5699428645416649 / 9969000000000000), o := (80835924837 / 1000000000000), proj := some { r := (493558478127 / 1000000000000), y := (8063311693 / 500000000000) } }, g := (4927 / 50000), t := some (42874828353 / 1000000000000) }, { word := { k := (18834745847 / 1000000000000), m := (205679830287 / 1000000000000), f := (2982185008106597 / 4984500000000000), o := (10984501519 / 200000000000) }, g := (18 / 125), t := some 0 }, { word := { k := (3636779 / 200000000), m := (6 / 25), f := (1480060206630373 / 2492250000000000), o := (3 / 50) }, g := (60243221 / 200000000) }] }, outside := { ell := (1 / 1000000), bound := (5592175773 / 200000000000), terminal := ({ k := (1597 / 10000), m := (11 / 50), f := (3805803741 / 8000000000), o := (9 / 200) }, { k := (1 / 10000000), m := (11 / 50), f := (5083402941 / 8000000000), o := (9 / 200) }), vertices := [{ word := { k := (6502799 / 1000000000000), m := (126826125097 / 500000000000), f := (2165555444707103 / 4984500000000000), o := (76321418207 / 1000000000000), proj := some { r := (271839 / 2500000000), y := (2241591 / 500000000000) } }, g := 0, t := some (319064268711 / 1000000000000) }, { word := { k := (16300948333 / 1000000000000), m := (225814574639 / 1000000000000), f := (802536682162343 / 1993800000000000), o := (22992185003 / 250000000000), proj := some { r := (226182444661 / 500000000000), y := (4074737083 / 250000000000) } }, g := (217 / 2000), t := some (131794845793 / 1000000000000) }, { word := { k := (15945102249 / 1000000000000), m := (111851950383 / 500000000000), f := (4054261204865053 / 9969000000000000), o := (44076938747 / 500000000000), proj := some { r := (91550146507 / 200000000000), y := (15943102249 / 1000000000000) } }, g := (139 / 1250), t := some (114463381983 / 1000000000000) }, { word := { k := (1978919091 / 125000000000), m := (55731210993 / 250000000000), f := (813829462641767 / 1993800000000000), o := (86774387137 / 1000000000000), proj := some { r := (460289554521 / 1000000000000), y := (1978669091 / 125000000000) } }, g := (561 / 5000), t := some (23376006399 / 500000000000) }, { word := { k := (15326430989 / 1000000000000), m := (28576876079 / 125000000000), f := (2153312380866719 / 4984500000000000), o := (63457717089 / 1000000000000) }, g := (123 / 1000), t := some 0 }, { word := { k := (243377779 / 16000000000), m := (6 / 25), f := (1736897746597933 / 3987600000000000), o := (3 / 50) }, g := (4867022221 / 16000000000) }] } }) }

def srContactFam6 : SrFamily := { stop := (79 / 250), kind := .individual ({ x := (28303221 / 100000000), w := (1597 / 5000), d := (291968523543 / 1000000000000), k := (1833511781 / 200000000000), m := (135244399677 / 1000000000000), f := (1344900007255211 / 1993800000000000), h := 0, S := 0, inside := none, outside := { ell := (1 / 1000000), bound := (13803214809 / 500000000000), terminal := ({ k := (1597 / 10000), m := (11 / 50), f := (4697799 / 10000000), o := (9 / 200) }, { k := (1 / 10000000), m := (11 / 50), f := (3147399 / 5000000), o := (9 / 200) }), vertices := [{ word := { k := (763762931 / 200000000000), m := (239226363037 / 1000000000000), f := (5966418294455479 / 9969000000000000), o := (72225095649 / 1000000000000), proj := some { r := (24849862007 / 200000000000), y := (763362931 / 200000000000) } }, g := 0, t := some (11961683679 / 40000000000) }, { word := { k := (18438620713 / 1000000000000), m := (219566880957 / 1000000000000), f := (731284552314383 / 1246125000000000), o := (34627796563 / 500000000000), proj := some { r := (160520964237 / 250000000000), y := (2304577589 / 125000000000) } }, g := (539 / 5000), t := some (18917366583 / 500000000000) }, { word := { k := (913229047 / 50000000000), m := (216687217177 / 1000000000000), f := (2950939673943887 / 4984500000000000), o := (64253293309 / 1000000000000), proj := some { r := (55397775353 / 100000000000), y := (7463855511 / 500000000000) } }, g := (281 / 2500), t := some (2316451747 / 250000000000) }, { word := { k := (454622211 / 25000000000), m := (213144883507 / 1000000000000), f := (5993736480454747 / 9969000000000000), o := (13779677073 / 250000000000) }, g := (121 / 1000), t := some 0 }, { word := { k := (3636779 / 200000000), m := (6 / 25), f := (1189016957404211 / 1993800000000000), o := (3 / 50) }, g := (60243221 / 200000000) }] } }) ({ x := (79 / 250), w := (1597 / 5000), d := (158055146907 / 500000000000), k := (879007977 / 1000000000000), m := (65287831107 / 500000000000), f := (6807128600477287 / 9969000000000000), h := 0, S := 0, inside := none, outside := { ell := (1 / 1000000), bound := (3328075987 / 1000000000000), terminal := ({ k := (1597 / 10000), m := (11 / 50), f := (4697799 / 10000000), o := (9 / 200) }, { k := (1 / 10000000), m := (11 / 50), f := (3147399 / 5000000), o := (9 / 200) }), vertices := [{ word := { k := (1 / 1000000), m := (137941311989 / 500000000000), f := (6039400857945241 / 9969000000000000), o := (38505254967 / 500000000000) }, g := 0, t := some (63916953409 / 200000000000) }, { word := { k := (244881801 / 100000000000), m := (239305879217 / 1000000000000), f := (6259141368669043 / 9969000000000000), o := (26260154733 / 500000000000) }, g := (539 / 5000), t := some (23224161811 / 1000000000000) }, { word := { k := (1699 / 1000000), m := (51176170861 / 250000000000), f := (6323463545382931 / 9969000000000000), o := (11704476981 / 250000000000) }, g := (7 / 50), t := some 0 }, { word := { k := (17 / 10000), m := (6 / 25), f := (6192041300477287 / 9969000000000000), o := (3 / 50) }, g := (3177 / 10000) }] } }) }

def srContactCert : SrCert := {
  cut := (31 / 10000),
  nu := (153 / 25000),
  p := (31840987 / 100000000),
  target := (28536759 / 10000000),
  start := 0,
  primary := srContactPrimary,
  families := [srContactFam1, srContactFam2, srContactFam3, srContactFam4, srContactFam5, srContactFam6] }

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Shared-Row Exact Rational Rate Ledger: Kernel Certification & Soundness Projections
-/

namespace APSPResearch
namespace Modular

/-! ## General boolean-to-Prop unpacking lemmas -/















/-! ## Exact parameters and structural counts of `srContactCert` -/

def srContactMargin : ℚ := 8800000 / 10 ^ 15










/-- The 1 primary incidence price call for `ModSrContactGeom`. -/
def srPrimaryAxes : IncAxes := srPrimaryIncAxes srContactCert





/-! ## Kernel certification (`decide +kernel`) of all 6 families + primary -/












/-! ## Mathematical projection lemmas (`ℚ` and `ℝ`) for downstream modules -/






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
# Six-Cone Price Fan Lemma and Contact Certificate

Main exports:
* `srSixCone_priceTestOK`: General Six-Cone Theorem (coefficient-nonnegativity form).
* `srSixConeCheck`: Computable Kronecker-based boolean checker (degree 3 for `J`, degree 16 for `F`).
* `srSixConeCheck_sound`: `srSixConeCheck a v τ = true → PriceTestOK a`.
-/

namespace APSPResearch
namespace Modular

namespace SrPriceFan

open MvPolynomial Finset Ck

/-! ## Part A: Degree-16 Kronecker coefficient-nonnegativity test -/

def kpt16 (W : ℕ) : Fin 3 → ℤ := ![2 ^ (17 * W), 2 ^ W, 1]

noncomputable def alpha16 (d f : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (f / 17) + Finsupp.single 1 (f % 17) + Finsupp.single 2 (d - f / 17 - f % 17)

noncomputable def gc16 (d : ℕ) (G : P3) (f : ℕ) : ℤ :=
  if f / 17 + f % 17 ≤ d then G.coeff (alpha16 d f) else 0

theorem eq_alpha16 {d : ℕ} (hd : d ≤ 16) {α : Fin 3 →₀ ℕ} (hα : α 0 + α 1 + α 2 = d) :
    α = alpha16 d (17 * α 0 + α 1) := by
  have h0 : α 0 ≤ 16 := by omega
  have h1 : α 1 ≤ 16 := by omega
  have e0 : (17 * α 0 + α 1) / 17 = α 0 := by omega
  have e1 : (17 * α 0 + α 1) % 17 = α 1 := by omega
  ext i
  fin_cases i <;> simp [alpha16, e0, e1]
  omega

theorem eval_kpt16 (W d : ℕ) (hd : d ≤ 16) (G : P3) (hG : G.IsHomogeneous d) :
    eval (kpt16 W) G = ∑ f ∈ range 289, gc16 d G f * 2 ^ (W * f) := by
  classical
  rw [eval_eq']
  have hdeg : ∀ α ∈ G.support, α 0 + α 1 + α 2 = d := by
    intro α hα
    have := hG (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  have hprod : ∀ α ∈ G.support, ∏ i, kpt16 W i ^ α i = (2 : ℤ) ^ (W * (17 * α 0 + α 1)) := by
    intro α _
    simp only [Fin.prod_univ_three, kpt16]
    simp
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  rw [Finset.sum_congr rfl (fun α hα => by rw [hprod α hα])]
  have hmaps : ∀ α ∈ G.support, (fun α : Fin 3 →₀ ℕ => 17 * α 0 + α 1) α ∈ range 289 := by
    intro α hα; have := hdeg α hα; simp only [mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro f hf
  have key : ∀ α ∈ G.support, 17 * α 0 + α 1 = f → α = alpha16 d f ∧ f / 17 + f % 17 ≤ d := by
    intro α hα hφ
    have h := hdeg α hα
    subst hφ
    refine ⟨eq_alpha16 hd h, ?_⟩
    omega
  by_cases hc : f / 17 + f % 17 ≤ d
  · have hφ : 17 * (alpha16 d f) 0 + (alpha16 d f) 1 = f := by simp [alpha16]; omega
    rw [Finset.sum_eq_single (alpha16 d f)]
    · simp only [gc16, hc, ↓reduceIte]
      rw [hφ]
    · intro b hb hne
      simp only [mem_filter] at hb
      exact absurd (key b hb.1 hb.2).1 hne
    · intro hn
      by_cases h0 : G.coeff (alpha16 d f) = 0
      · simp [h0]
      · exfalso; apply hn
        simp only [mem_filter, mem_support_iff]
        exact ⟨h0, hφ⟩
  · have : (G.support.filter fun α : Fin 3 →₀ ℕ => 17 * α 0 + α 1 = f) = ∅ := by
      ext α; simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact absurd (key α h1 h2).2 hc
      · intro h; simp at h
    rw [this]; simp [gc16, hc]

theorem abs_gc16_le (d : ℕ) (G : P3) (f : ℕ) : (gc16 d G f).natAbs ≤ l1 G := by
  classical
  unfold gc16
  split_ifs
  · by_cases h : G.coeff (alpha16 d f) = 0
    · simp [h]
    · exact Finset.single_le_sum (f := fun m => (G.coeff m).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_support_iff.mpr h)
  · simp

theorem leaf_coeff_nonneg16 (W d : ℕ) (hW : 1 ≤ W) (hd : d ≤ 16) (G : P3) (hG : G.IsHomogeneous d)
    (hl : l1 G < 2 ^ (W - 1))
    (h : ((eval (kpt16 W) G + (biasN W 289 : ℤ)).toNat &&& biasN W 289) = biasN W 289) :
    ∀ α, 0 ≤ G.coeff α := by
  classical
  have hlt : ∀ f, |gc16 d G f| < 2 ^ (W - 1) := by
    intro f
    have := abs_gc16_le d G f
    have h2 : (gc16 d G f).natAbs < 2 ^ (W - 1) := lt_of_le_of_lt this hl
    rw [Int.abs_eq_natAbs]; exact_mod_cast h2
  have hy0 : ∀ f, 0 ≤ gc16 d G f + 2 ^ (W - 1) := by
    intro f; have := hlt f; rw [abs_lt] at this; linarith [this.1]
  let y : ℕ → ℕ := fun f => (gc16 d G f + 2 ^ (W - 1)).toNat
  have hy : ∀ f, (y f : ℤ) = gc16 d G f + 2 ^ (W - 1) := fun f => Int.toNat_of_nonneg (hy0 f)
  have hyW : ∀ f, y f < 2 ^ W := by
    intro f
    have := hlt f; rw [abs_lt] at this
    have h3 : (y f : ℤ) < 2 ^ W := by
      rw [hy]
      have : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; linarith [this]
    exact_mod_cast h3
  have hsum : (eval (kpt16 W) G + (biasN W 289 : ℤ)) = (Sdig W y 289 : ℤ) := by
    rw [eval_kpt16 W d hd G hG, biasN_eq W 289 hW]
    unfold Sdig
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro f _
    rw [hy]; ring
  have hY : (eval (kpt16 W) G + (biasN W 289 : ℤ)).toNat = Sdig W y 289 := by
    rw [hsum]; exact Int.toNat_natCast _
  rw [hY] at h
  have hd2 := digits_top W 289 hW y hyW _ rfl h
  intro α
  by_cases hα : G.coeff α = 0
  · simp [hα]
  have hsup : α ∈ G.support := mem_support_iff.mpr hα
  have hdeg : α 0 + α 1 + α 2 = d := by
    have := hG (mem_support_iff.mp hsup)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  have hf : 17 * α 0 + α 1 < 289 := by omega
  have h1 := hd2 _ hf
  have h3 : (2 : ℤ) ^ (W - 1) ≤ y (17 * α 0 + α 1) := by exact_mod_cast h1
  rw [hy] at h3
  have h4 : 0 ≤ gc16 d G (17 * α 0 + α 1) := by linarith
  have e0 : (17 * α 0 + α 1) / 17 = α 0 := by omega
  have e1 : (17 * α 0 + α 1) % 17 = α 1 := by omega
  have hc : (17 * α 0 + α 1) / 17 + (17 * α 0 + α 1) % 17 ≤ d := by omega
  simp only [gc16, hc, ↓reduceIte, ← eq_alpha16 hd hdeg] at h4
  exact h4

/-- Kernel test for degree `≤ 16` forms: every coefficient of `e(V^T u)` is `≥ 0`. -/
def leafOK16 (e : E) (V : Cone) : Bool :=
  match e.hdeg with
  | none => false
  | some d =>
    decide (d ≤ 16) &&
    (let bd := e.bnd (fun k => V 0 k + V 1 k + V 2 k)
     let W := Nat.log2 bd + 2
     let p1 : ℤ := 2 ^ W
     let p0 : ℤ := 2 ^ (17 * W)
     let x0 : ℤ := (V 0 0 : ℤ) * p0 + (V 1 0 : ℤ) * p1 + (V 2 0 : ℤ)
     let x1 : ℤ := (V 0 1 : ℤ) * p0 + (V 1 1 : ℤ) * p1 + (V 2 1 : ℤ)
     let x2 : ℤ := (V 0 2 : ℤ) * p0 + (V 1 2 : ℤ) * p1 + (V 2 2 : ℤ)
     let xs : ℕ → ℤ := fun k =>
       match k with
       | 0 => x0
       | 1 => x1
       | 2 => x2
       | n => (V 0 n : ℤ) * p0 + (V 1 n : ℤ) * p1 + (V 2 n : ℤ)
     let b := biasN W 289
     (e.evalZ xs + (b : ℤ)).toNat &&& b == b)

theorem leafOK16_coeff_nonneg (e : E) (V : Cone) (h : leafOK16 e V = true) :
    ∀ α, 0 ≤ (e.eval (sig V)).coeff α := by
  unfold leafOK16 at h
  rcases hd : e.hdeg with _ | d
  · simp [hd] at h
  rw [hd] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hd16, htest⟩ := h
  set bd := e.bnd (fun k => V 0 k + V 1 k + V 2 k) with hbd
  set W := Nat.log2 bd + 2 with hW
  have hl : l1 (e.eval (sig V)) < 2 ^ (W - 1) := by
    have h1 := eval_l1_le (sig V) (fun k => V 0 k + V 1 k + V 2 k) (l1_sig_le V) e
    have h2 : bd < 2 ^ (Nat.log2 bd + 1) := Nat.lt_log2_self
    have : W - 1 = Nat.log2 bd + 1 := by omega
    rw [this]; exact lt_of_le_of_lt h1 h2
  have hG := eval_homog (sig V) (sig_homog V) e d hd
  have hkron : eval (kpt16 W) (e.eval (sig V)) =
      e.evalZ (fun k => match k with
        | 0 => (V 0 0 : ℤ) * 2 ^ (17 * W) + (V 1 0 : ℤ) * 2 ^ W + (V 2 0 : ℤ)
        | 1 => (V 0 1 : ℤ) * 2 ^ (17 * W) + (V 1 1 : ℤ) * 2 ^ W + (V 2 1 : ℤ)
        | 2 => (V 0 2 : ℤ) * 2 ^ (17 * W) + (V 1 2 : ℤ) * 2 ^ W + (V 2 2 : ℤ)
        | n => (V 0 n : ℤ) * 2 ^ (17 * W) + (V 1 n : ℤ) * 2 ^ W + (V 2 n : ℤ)) := by
    rw [eval_ringHom (eval (kpt16 W)) (sig V) e, E.eval_int]
    congr 1
    funext k
    cases k with
    | zero => simp [sig, kpt16]
    | succ k =>
      cases k with
      | zero => simp [sig, kpt16]
      | succ k =>
        cases k with
        | zero => simp [sig, kpt16]
        | succ k => simp [sig, kpt16]
  exact leaf_coeff_nonneg16 W d (by omega) hd16 _ hG hl (by rw [hkron]; exact htest)

theorem leafOK_coeff_nonneg (e : E) (V : Cone) (h : leafOK e V = true) :
    ∀ α, 0 ≤ (e.eval (sig V)).coeff α := by
  unfold leafOK at h
  rcases hd : e.hdeg with _ | d
  · simp [hd] at h
  rw [hd] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hd12, htest⟩ := h
  set bd := e.bnd (fun k => V 0 k + V 1 k + V 2 k) with hbd
  set W := Nat.log2 bd + 2 with hW
  have hl : l1 (e.eval (sig V)) < 2 ^ (W - 1) := by
    have h1 := eval_l1_le (sig V) (fun k => V 0 k + V 1 k + V 2 k) (l1_sig_le V) e
    have h2 : bd < 2 ^ (Nat.log2 bd + 1) := Nat.lt_log2_self
    have : W - 1 = Nat.log2 bd + 1 := by omega
    rw [this]; exact lt_of_le_of_lt h1 h2
  have hG := eval_homog (sig V) (sig_homog V) e d hd
  have hkron : eval (kpt W) (e.eval (sig V)) =
      e.evalZ (fun k => (V 0 k : ℤ) * 2 ^ (13 * W) + (V 1 k : ℤ) * 2 ^ W + (V 2 k : ℤ)) := by
    rw [eval_ringHom (eval (kpt W)) (sig V) e, E.eval_int]
    congr 1; funext k; simp [sig, kpt]
  exact leaf_coeff_nonneg W d (by omega) hd12 _ hG hl (by rw [hkron]; exact htest)

/-! ## Part B: Variable-mass form `massFanE` (degree 16) -/

/-- The degree-16 mass form with linearly varying masses `m_r(z) = τ_r z_r`. -/
def massFanE (P : Par) (τ0 τ1 τ2 : ℤ) : E :=
  let m0 := E.mul (E.const τ0) (z 0)
  let m1 := E.mul (E.const τ1) (z 1)
  let m2 := E.mul (E.const τ2) (z 2)
  let m01 := E.mul m0 m1
  let m12 := E.mul m1 m2
  let m20 := E.mul m2 m0
  let sumM := E.add (E.add m0 m1) m2
  let prodM := E.mul m01 m2
  let factor := E.add (E.add (E.mul (E.const (P.t ^ 2)) m12) (E.mul (E.const (P.q ^ 2)) m20))
    (E.mul (E.const (P.p ^ 2)) m01)
  let right := E.add (E.add (E.add (E.add (E.add
    (E.mul m12 (pairE 0))
    (E.mul m20 (pairE 1)))
    (E.mul m01 (pairE 2)))
    (E.mul (sq m0) (diagE 1 2)))
    (E.mul (sq m1) (diagE 2 0)))
    (E.mul (sq m2) (diagE 0 1))
  E.sub (E.mul (E.mul sumM prodM) (E.mul (E.mul (E.const 4) r3) (sq (jE P))))
    (E.mul factor right)

theorem hdeg_massFanE (P : Par) (τ0 τ1 τ2 : ℤ) : (massFanE P τ0 τ1 τ2).hdeg = some 16 := by
  simp [massFanE, jE, pairE, diagE, rI, r3, Rr, Ck.sq, T, e2, delta, S, Zs, z, E.hdeg]

theorem massFanE_real {P : Par} {a : IncAxes} {den : ℤ} (hm : P.Matches a den)
    (hden : (den : ℝ) ≠ 0) (τ0 τ1 τ2 : ℤ) (σ : ℕ → ℝ) :
    (massFanE P τ0 τ1 τ2).eval σ =
      (den : ℝ) ^ 2 * fMass (σ 0) (σ 1) (σ 2) a (τ0 * σ 0) (τ1 * σ 1) (τ2 * σ 2) := by
  have h1 : (a.price : ℝ) = P.price / den := by
    have : (P.price : ℝ) = den * a.price := by exact_mod_cast hm.price
    field_simp; linarith
  have h3 : (a.w : ℝ) = P.w / den := by
    have : (P.w : ℝ) = den * a.w := by exact_mod_cast hm.w
    field_simp; linarith
  have h4 : (a.l : ℝ) = P.l / den := by
    have : (P.l : ℝ) = den * a.l := by exact_mod_cast hm.l
    field_simp; linarith
  have h5 : (a.p : ℝ) = P.p / den := by
    have : (P.p : ℝ) = den * a.p := by exact_mod_cast hm.p
    field_simp; linarith
  have h6 : (a.q : ℝ) = P.q / den := by
    have : (P.q : ℝ) = den * a.q := by exact_mod_cast hm.q
    field_simp; linarith
  have h7 : (a.t : ℝ) = P.t / den := by
    have : (P.t : ℝ) = den * a.t := by exact_mod_cast hm.t
    field_simp; linarith
  have h2 : (P.c : ℝ) = den := by exact_mod_cast hm.c
  simp only [massFanE, jE, pairE, diagE, rI, r3, Rr, Ck.sq, T, e2, delta, S, Zs, z, E.eval,
    fMass, fJ, fR3, fR, fT, fE, fS, fZ, fDelta, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
  rw [h1, h3, h4, h5, h6, h7, h2]
  field_simp

/-! ## Part C: Rational-to-integer scaling of `IncAxes` -/

/-- Common denominator of the six rational fields of `a`. -/
def srLcm (a : IncAxes) : ℕ :=
  Nat.lcm a.l.den (Nat.lcm a.w.den (Nat.lcm a.r.den (Nat.lcm a.m.den (Nat.lcm a.d.den a.price.den))))

theorem srLcm_pos (a : IncAxes) : 0 < srLcm a := by
  unfold srLcm
  exact Nat.lcm_pos a.l.den_pos (Nat.lcm_pos a.w.den_pos (Nat.lcm_pos a.r.den_pos
    (Nat.lcm_pos a.m.den_pos (Nat.lcm_pos a.d.den_pos a.price.den_pos))))

def scaleQ (d : ℕ) (q : ℚ) : ℤ := q.num * (d / q.den : ℕ)

theorem scaleQ_eq {d : ℕ} {q : ℚ} (hd : q.den ∣ d) : (scaleQ d q : ℚ) = (d : ℚ) * q := by
  unfold scaleQ
  have hpos : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hdiv : ((d / q.den : ℕ) : ℚ) = (d : ℚ) / q.den := Nat.cast_div hd hpos
  rw [Int.cast_mul, Int.cast_natCast, hdiv]
  calc (q.num : ℚ) * ((d : ℚ) / q.den) = (d : ℚ) * ((q.num : ℚ) / q.den) := by ring
    _ = (d : ℚ) * q := by rw [q.num_div_den]

/-- Integer parameters scaled by `2 * srLcm a`, automatically matching `a`. -/
def srPar (a : IncAxes) : Par :=
  let c := srLcm a
  let lZ := scaleQ c a.l
  let wZ := scaleQ c a.w
  let rZ := scaleQ c a.r
  let mZ := scaleQ c a.m
  let dZ := scaleQ c a.d
  let pZ := scaleQ c a.price
  { price := 2 * pZ
    c := 2 * (c : ℤ)
    w := 2 * wZ
    l := 2 * lZ
    t := rZ + mZ - dZ
    p := mZ
    q := rZ + dZ }

theorem srPar_matches (a : IncAxes) : (srPar a).Matches a (2 * (srLcm a : ℤ)) := by
  have hl : a.l.den ∣ srLcm a := Nat.dvd_lcm_left _ _
  have hw : a.w.den ∣ srLcm a :=
    dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
  have hr : a.r.den ∣ srLcm a :=
    dvd_trans (Nat.dvd_lcm_left _ _) (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))
  have hm : a.m.den ∣ srLcm a :=
    dvd_trans (Nat.dvd_lcm_left _ _)
      (dvd_trans (Nat.dvd_lcm_right _ _) (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)))
  have hd : a.d.den ∣ srLcm a :=
    dvd_trans (Nat.dvd_lcm_left _ _)
      (dvd_trans (Nat.dvd_lcm_right _ _)
        (dvd_trans (Nat.dvd_lcm_right _ _) (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))))
  have hp : a.price.den ∣ srLcm a :=
    dvd_trans (Nat.dvd_lcm_right _ _)
      (dvd_trans (Nat.dvd_lcm_right _ _)
        (dvd_trans (Nat.dvd_lcm_right _ _) (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))))
  have el := scaleQ_eq hl
  have ew := scaleQ_eq hw
  have er := scaleQ_eq hr
  have em := scaleQ_eq hm
  have ed := scaleQ_eq hd
  have ep := scaleQ_eq hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [srPar, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; rw [ep]; ring
  · simp only [srPar, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  · simp only [srPar, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; rw [ew]; ring
  · simp only [srPar, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; rw [el]; ring
  · simp only [srPar, IncAxes.t, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat,
      Int.cast_natCast]; rw [er, em, ed]; ring
  · simp only [srPar, IncAxes.p, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; rw [em]; ring
  · simp only [srPar, IncAxes.q, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_natCast]
    rw [er, ed]; ring

/-! ## Part D: Six-cone substitution and sorting lemma -/

/-- All 6 permutations `(i, j, k)` of `Fin 3`. -/
def srPerms : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

/-- The cone for permutation `(i, j, k)` and center `v`:
`z_i = v_i X`, `z_j = v_j (X + Y)`, `z_k = v_k (X + Y + Z)`. -/
def srCone (v : Fin 3 → ℕ) (i _j k : Fin 3) : Cone :=
  fun row col =>
    if h : col < 3 then
      let c : Fin 3 := ⟨col, h⟩
      if row = 0 then v c
      else if row = 1 then if c = i then 0 else v c
      else if row = 2 then if c = k then v c else 0
      else 0
    else 0

private theorem srCone_zr_of_order (v : Fin 3 → ℕ) (hv : ∀ r, 0 < v r)
    (z : Fin 3 → ℝ) (hz : ∀ r, 0 < z r)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : z i / v i ≤ z j / v j) (h2 : z j / v j ≤ z k / v k) :
    ∃ u : ℕ → ℝ, (∀ n, 0 ≤ u n) ∧
      zr u (srCone v i j k) 0 = z 0 ∧
      zr u (srCone v i j k) 1 = z 1 ∧
      zr u (srCone v i j k) 2 = z 2 := by
  let q : Fin 3 → ℝ := fun r => z r / (v r : ℝ)
  let u : ℕ → ℝ := fun n => if n = 0 then q i else if n = 1 then q j - q i else q k - q j
  have hvR : ∀ r : Fin 3, (0 : ℝ) < v r := fun r => by exact_mod_cast hv r
  have hu : ∀ n, 0 ≤ u n := by
    intro n; dsimp only [u]
    split_ifs
    · exact le_of_lt (div_pos (hz i) (hvR i))
    · linarith
    · linarith
  have hcol : ∀ r : Fin 3, zr u (srCone v i j k) r.1 = z r := by
    intro r
    have hvr : (v r : ℝ) ≠ 0 := (hvR r).ne'
    have hne : r = i ∨ r = j ∨ r = k := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases r <;>
        simp_all
    rcases hne with rfl | rfl | rfl
    · simp only [zr, srCone, r.isLt, ↓reduceDIte, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        hik, Nat.cast_zero, mul_zero, add_zero, u, q]
      field_simp
    · simp only [zr, srCone, r.isLt, ↓reduceDIte, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        hij.symm, hjk, Nat.cast_zero, mul_zero, add_zero, u, q]
      field_simp; ring
    · simp only [zr, srCone, r.isLt, ↓reduceDIte, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        hik.symm, u, q]
      field_simp; ring
  exact ⟨u, hu, hcol 0, hcol 1, hcol 2⟩

/-- Sorting lemma: every positive triple `z` lies in one of the 6 cones `srCone v i j k`. -/
theorem srSixCone_cover (v : Fin 3 → ℕ) (hv : ∀ r, 0 < v r)
    (z : Fin 3 → ℝ) (hz : ∀ r, 0 < z r) :
    ∃ p ∈ srPerms, ∃ u : ℕ → ℝ, (∀ n, 0 ≤ u n) ∧
      zr u (srCone v p.1 p.2.1 p.2.2) 0 = z 0 ∧
      zr u (srCone v p.1 p.2.1 p.2.2) 1 = z 1 ∧
      zr u (srCone v p.1 p.2.1 p.2.2) 2 = z 2 := by
  let q : Fin 3 → ℝ := fun r => z r / (v r : ℝ)
  rcases le_total (q 0) (q 1) with h01 | h10
  · rcases le_total (q 1) (q 2) with h12 | h21
    · exact ⟨(0, 1, 2), by decide,
        srCone_zr_of_order v hv z hz 0 1 2 (by decide) (by decide) (by decide) h01 h12⟩
    · rcases le_total (q 0) (q 2) with h02 | h20
      · exact ⟨(0, 2, 1), by decide,
          srCone_zr_of_order v hv z hz 0 2 1 (by decide) (by decide) (by decide) h02 h21⟩
      · exact ⟨(2, 0, 1), by decide,
          srCone_zr_of_order v hv z hz 2 0 1 (by decide) (by decide) (by decide) h20 h01⟩
  · rcases le_total (q 0) (q 2) with h02 | h20
    · exact ⟨(1, 0, 2), by decide,
        srCone_zr_of_order v hv z hz 1 0 2 (by decide) (by decide) (by decide) h10 h02⟩
    · rcases le_total (q 1) (q 2) with h12 | h21
      · exact ⟨(1, 2, 0), by decide,
          srCone_zr_of_order v hv z hz 1 2 0 (by decide) (by decide) (by decide) h12 h20⟩
      · exact ⟨(2, 1, 0), by decide,
          srCone_zr_of_order v hv z hz 2 1 0 (by decide) (by decide) (by decide) h21 h10⟩

end SrPriceFan

open SrPriceFan

/-- **The General Six-Cone Price Fan Theorem**:
If for all 6 permutations `p = (i, j, k)` of `Fin 3`, the substituted homogeneous polynomials
`J(z(X,Y,Z))` and `F(z(X,Y,Z); τ_r z_r)` have all nonnegative integer coefficients, then
`PriceTestOK a` holds. -/
theorem srSixCone_priceTestOK (a : IncAxes) (v τ : Fin 3 → ℕ)
    (hv : ∀ r, 0 < v r) (hτ : ∀ r, 0 < τ r)
    (hJ : ∀ p ∈ srPerms, ∀ α,
      0 ≤ ((Ck.jE (srPar a)).eval (Ck.sig (srCone v p.1 p.2.1 p.2.2))).coeff α)
    (hF : ∀ p ∈ srPerms, ∀ α,
      0 ≤ ((massFanE (srPar a) (τ 0) (τ 1) (τ 2)).eval
             (Ck.sig (srCone v p.1 p.2.1 p.2.2))).coeff α) :
    PriceTestOK a := by
  intro z0 z1 z2 hz0 hz1 hz2
  let z : Fin 3 → ℝ := ![z0, z1, z2]
  have hz : ∀ r : Fin 3, 0 < z r := by
    intro r; fin_cases r <;> simpa [z]
  obtain ⟨p, hp, u, hu, h0, h1, h2⟩ := srSixCone_cover v hv z hz
  simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  set V := srCone v p.1 p.2.1 p.2.2
  have hu3 : ∀ r : Fin 3, 0 ≤ (fun j : Fin 3 => u j) r := fun r => hu r
  have hsig : ∀ k, (MvPolynomial.aeval (fun j : Fin 3 => u j)) (Ck.sig V k) = Ck.zr u V k := by
    intro k; simp [Ck.sig, Ck.zr]; ring
  have hJ_nn : 0 ≤ (Ck.jE (srPar a)).eval (Ck.zr u V) := by
    have h1' := Ck.nonneg_eval _ (hJ p hp) (fun j : Fin 3 => u j) hu3
    have hmap := Ck.eval_ringHom (MvPolynomial.aeval (fun j : Fin 3 => u j)).toRingHom (Ck.sig V)
      (Ck.jE (srPar a))
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hsig] at hmap
    rw [← hmap]; exact h1'
  have hF_nn : 0 ≤ (massFanE (srPar a) (τ 0) (τ 1) (τ 2)).eval (Ck.zr u V) := by
    have h1' := Ck.nonneg_eval _ (hF p hp) (fun j : Fin 3 => u j) hu3
    have hmap := Ck.eval_ringHom (MvPolynomial.aeval (fun j : Fin 3 => u j)).toRingHom (Ck.sig V)
      (massFanE (srPar a) (τ 0) (τ 1) (τ 2))
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hsig] at hmap
    rw [← hmap]; exact h1'
  have hm := srPar_matches a
  have hden : (0 : ℝ) < (2 * (srLcm a : ℤ) : ℤ) := by
    have := srLcm_pos a
    exact_mod_cast (show 0 < 2 * (srLcm a : ℤ) by omega)
  rw [Ck.jE_real hm, h0, h1, h2] at hJ_nn
  rw [massFanE_real hm hden.ne', h0, h1, h2] at hF_nn
  right
  refine ⟨(mul_nonneg_iff_of_pos_left hden).mp hJ_nn,
    (τ 0 : ℝ) * z0, (τ 1 : ℝ) * z1, (τ 2 : ℝ) * z2, ?_, ?_, ?_, ?_⟩
  · exact mul_pos (by exact_mod_cast hτ 0) hz0
  · exact mul_pos (by exact_mod_cast hτ 1) hz1
  · exact mul_pos (by exact_mod_cast hτ 2) hz2
  · have hden2 : (0 : ℝ) < ((2 * (srLcm a : ℤ) : ℤ) : ℝ) ^ 2 := by positivity
    simpa [Int.cast_natCast] using (mul_nonneg_iff_of_pos_left hden2).mp hF_nn

/-! ## Part E: Computable six-cone checker and soundness -/

/-- Computable boolean checker for Astra's Six-Cone Price Fan condition. -/
def srSixConeCheck (a : IncAxes) (v τ : Fin 3 → ℕ) : Bool :=
  decide (0 < v 0) && decide (0 < v 1) && decide (0 < v 2) &&
  decide (0 < τ 0) && decide (0 < τ 1) && decide (0 < τ 2) &&
  let P := srPar a
  let eJ := Ck.jE P
  let eM := massFanE P (τ 0) (τ 1) (τ 2)
  srPerms.all fun p =>
    let V := srCone v p.1 p.2.1 p.2.2
    Ck.leafOK eJ V && leafOK16 eM V

theorem srSixConeCheck_sound (a : IncAxes) (v τ : Fin 3 → ℕ)
    (h : srSixConeCheck a v τ = true) : PriceTestOK a := by
  unfold srSixConeCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hτ0⟩, hτ1⟩, hτ2⟩, hcones⟩ := h
  refine srSixCone_priceTestOK a v τ ?_ ?_ ?_ ?_
  · intro r; fin_cases r <;> assumption
  · intro r; fin_cases r <;> assumption
  · intro p hp
    exact leafOK_coeff_nonneg _ _ (hcones p hp).1
  · intro p hp
    exact leafOK16_coeff_nonneg _ _ (hcones p hp).2

/-- Fast kernel-friendly 3-vector constructor on `Fin 3`. -/
def srVec3 (a b c : ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

structure SrPriceCall where
  stage : ℕ
  label : String
  axes : IncAxes
  v : Fin 3 → ℕ
  τ : Fin 3 → ℕ













end Modular
end APSPResearch

end
end

section

@[expose] public section


namespace OAI

section
section


/-! Algebraic van Kampen existence, with actual words and area-counted local
moves (not a finiteness or isoperimetric assumption). Free cancellation has
zero cost; each orientation of a listed relator disk has cost one. -/
noncomputable section
namespace HyperbolicObstruction.WordPictures

variable {A : Type*}
abbrev Word (A : Type*) := List (A × Bool)

inductive Move (R : Set (Word A)) : Word A → Word A → ℕ → Prop
  | free {u v} : FreeGroup.Red.Step u v → Move R u v 0
  | face (l r w) (h : w ∈ R) : Move R (l ++ w ++ r) (l ++ r) 1
  | reverseFace (l r w) (h : w ∈ R) :
      Move R (l ++ FreeGroup.invRev w ++ r) (l ++ r) 1

inductive Homotopy (R : Set (Word A)) : Word A → Word A → ℕ → Prop
  | refl (w) : Homotopy R w w 0
  | move {u v n} : Move R u v n → Homotopy R u v n
  | symm {u v n} : Homotopy R u v n → Homotopy R v u n
  | trans {u v w m n} : Homotopy R u v m → Homotopy R v w n → Homotopy R u w (m+n)

namespace Move
variable {R : Set (Word A)} {u v : Word A} {n : ℕ}
lemma contextual (h : Move R u v n) (l r : Word A) :
    Move R (l ++ u ++ r) (l ++ v ++ r) n := by
  cases h with
  | free h => exact free (h.append_left.append_right)
  | face l' r' w h => simpa only [List.append_assoc] using face (l++l') (r'++r) w h
  | reverseFace l' r' w h =>
      simpa only [List.append_assoc] using reverseFace (l++l') (r'++r) w h

lemma reverse (h : Move R u v n) : Move R (FreeGroup.invRev u) (FreeGroup.invRev v) n := by
  cases h with
  | free h => exact free h.invRev
  | face l r w h =>
    simpa only [FreeGroup.invRev_append,List.append_assoc] using
      reverseFace (FreeGroup.invRev r) (FreeGroup.invRev l) w h
  | reverseFace l r w h =>
    simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] using
      face (FreeGroup.invRev r) (FreeGroup.invRev l) w h
end Move

namespace Homotopy
variable {R : Set (Word A)} {u v w : Word A} {n : ℕ}
lemma contextual (h : Homotopy R u v n) (l r : Word A) :
    Homotopy R (l ++ u ++ r) (l ++ v ++ r) n := by
  induction h with
  | refl => exact refl _
  | move h => exact move (h.contextual l r)
  | symm h ih => exact ih.symm
  | trans h h' ih ih' => exact ih.trans ih'
lemma reverse (h : Homotopy R u v n) :
    Homotopy R (FreeGroup.invRev u) (FreeGroup.invRev v) n := by
  induction h with
  | refl => exact refl _
  | move h => exact move h.reverse
  | symm h ih => exact ih.symm
  | trans h h' ih ih' => exact ih.trans ih'

lemma of_reduction (h : FreeGroup.Red u v) : Homotopy R u v 0 := by
  induction h with
  | refl => exact refl _
  | tail h h' ih => simpa using ih.trans (move (.free h'))

/-- Equality in the free group uses only free folds, not a face relator. -/
lemma free (h : FreeGroup.mk u = FreeGroup.mk v) : Homotopy R u v 0 := by
  obtain ⟨z,hz,hz'⟩ := FreeGroup.Red.exact.mp h
  simpa using (of_reduction hz).trans (of_reduction hz').symm

lemma append {m : ℕ} (h : Homotopy R u v n) (h' : Homotopy R w [] m) :
    Homotopy R (u++w) v (n+m) := by
  have h1 : Homotopy R (u++w) (v++w) n := by
    simpa using h.contextual [] w
  have h2 : Homotopy R (v++w) v m := by
    simpa using h'.contextual v []
  exact h1.trans h2

lemma append_null {v : Word A} {m : ℕ} (h : Homotopy R u [] n)
    (h' : Homotopy R v [] m) : Homotopy R (u++v) [] (n+m) := h.append h'

lemma conjugate (h : Homotopy R u [] n) (q : Word A) :
    Homotopy R (q++u++FreeGroup.invRev q) [] n := by
  have h1 : Homotopy R (q++u++FreeGroup.invRev q) (q++FreeGroup.invRev q) n := by
    simpa using h.contextual q (FreeGroup.invRev q)
  have h2 : Homotopy R (q++FreeGroup.invRev q) [] 0 := free (by
    rw [← FreeGroup.mul_mk,← FreeGroup.inv_mk,← FreeGroup.one_eq_mk,mul_inv_cancel])
  simpa using h1.trans h2
end Homotopy

/-- Freely represented words admitting a finite disk construction. -/
def nullSubgroup (R : Set (Word A)) : Subgroup (FreeGroup A) where
  carrier g := ∃ w, FreeGroup.mk w = g ∧ ∃ n, Homotopy R w [] n
  one_mem' := ⟨[],rfl,0,.refl _⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl,m,hu⟩ ⟨v,rfl,n,hv⟩
    exact ⟨u++v,rfl,m+n,hu.append_null hv⟩
  inv_mem' := by
    rintro _ ⟨u,rfl,n,hu⟩
    exact ⟨FreeGroup.invRev u,rfl,n,by simpa using hu.reverse⟩

instance (R : Set (Word A)) : (nullSubgroup R).Normal where
  conj_mem := by
    rintro _ ⟨u,rfl,n,hu⟩ g
    obtain ⟨q,rfl⟩ := Quot.exists_rep g
    exact ⟨q++u++FreeGroup.invRev q,rfl,n,hu.conjugate q⟩

lemma relators_in_null (R : Set (Word A)) : FreeGroup.mk '' R ⊆ nullSubgroup R := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,rfl,1,by simpa using (Homotopy.move (Move.face [] [] w hw))⟩

/-- Null words in the ordinary presented group have a finite area-counted
word disk. No boundedness, reducedness or planarity premise is required. -/
theorem existence {R : Set (Word A)} (w : Word A)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    ∃ n, Homotopy R w [] n := by
  have hg := PresentedGroup.mk_eq_one_iff.mp h
  have hh := (Subgroup.normalClosure_le_normal (relators_in_null R)) hg
  obtain ⟨v,he,n,hv⟩ := hh
  exact ⟨n,by simpa using (Homotopy.free he.symm).trans hv⟩

lemma move_sound {R : Set (Word A)} {u v : Word A} {n : ℕ} (h : Move R u v n) :
    PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk u) =
      PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk v) := by
  let f := PresentedGroup.mk (FreeGroup.mk '' R)
  cases h with
  | free h => exact congrArg f (Quot.sound h)
  | face l r w h =>
    have hw : f (FreeGroup.mk w) = 1 := PresentedGroup.one_of_mem ⟨w,h,rfl⟩
    change f _ = f _
    simp only [← FreeGroup.mul_mk,map_mul,hw,mul_one]
  | reverseFace l r w h =>
    have hw : f (FreeGroup.mk w) = 1 := PresentedGroup.one_of_mem ⟨w,h,rfl⟩
    change f _ = f _
    simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk,map_mul,map_inv,hw,inv_one,mul_one]

lemma sound {R : Set (Word A)} {u v : Word A} {n : ℕ} (h : Homotopy R u v n) :
    PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk u) =
      PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk v) := by
  induction h with
  | refl => rfl
  | move h => exact move_sound h
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

end HyperbolicObstruction.WordPictures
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
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u
variable {A : Type u}

def invLetter (a : A × Bool) : A × Bool := (a.1,!a.2)
@[simp] lemma invLetter_invLetter (a : A × Bool) : invLetter (invLetter a) = a := by
  rcases a with ⟨a,b⟩; cases b <;> rfl

def SymmetricRelator (R : Set (Word A)) (w : Word A) : Prop :=
  w ∈ R ∨ FreeGroup.invRev w ∈ R

lemma symmetricRelator_inv {R : Set (Word A)} {w : Word A} (h : SymmetricRelator R w) :
    SymmetricRelator R (FreeGroup.invRev w) := by
  rcases h with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl h

/-- Finite, genuinely genus-zero van Kampen side-pairings, with a literal
outside word and enumerated indexed relator boundaries on every interior
face. There is no disk-existence or isoperimetric field. -/
structure WordPicture (R : Set (Word A)) (w : Word A) where
  Dart : Type
  [finite : Fintype Dart]
  [decEq : DecidableEq Dart]
  pairing : PictureMap Dart
  genusZero : pairing.GenusZero
  label : Dart → A × Bool
  paired : ∀ x, label (pairing.edge x) = invLetter (label x)
  outside : List Dart
  boundary : IsBoundary pairing.face outside
  word : outside.map label = w
  interior : ∀ x, x ∉ outside → ∃ xs : List Dart,
    IsBoundary pairing.face xs ∧ x ∈ xs ∧ SymmetricRelator R (xs.map label)
attribute [instance] WordPicture.finite WordPicture.decEq

namespace WordPicture
variable {R : Set (Word A)} {w : Word A} (P : WordPicture R w)

lemma respects : P.pairing.Respects P.label (fun _ => ()) invLetter :=
  ⟨fun _ => rfl,P.paired⟩

def mirror : WordPicture R (FreeGroup.invRev w) where
  Dart := P.Dart
  pairing := P.pairing.mirror
  genusZero := P.pairing.mirror_genusZero P.genusZero
  label := invLetter ∘ P.label
  paired := fun x => by
    change invLetter (P.label (P.pairing.edge x)) = invLetter (invLetter (P.label x))
    rw [P.paired]
  outside := P.outside.reverse
  boundary := P.boundary.reverse
  word := by
    simp only [List.map_reverse,List.map_map,← P.word,FreeGroup.invRev]
    rfl
  interior := by
    intro x hx
    have hx' : x ∉ P.outside := by simpa using hx
    obtain ⟨xs,hs,hm,hr⟩ := P.interior x hx'
    refine ⟨xs.reverse,hs.reverse,by simpa using hm,?_⟩
    convert symmetricRelator_inv hr using 1
    simp only [List.map_reverse,List.map_map,FreeGroup.invRev]
    rfl

/-- No faces are required to fill the empty word. -/
def empty (R : Set (Word A)) : WordPicture R [] where
  Dart := PEmpty
  pairing := {
    face := 1
    edge := 1
    edge_sq := one_mul _
    edge_ne := fun x => PEmpty.elim x }
  genusZero := by
    simp only [PictureMap.GenusZero,PictureMap.euler,PictureMap.vertex,
      cycles,defect,Fintype.card_pempty,one_mul,support_one,Finset.card_empty,
      cycleType_one,Multiset.card_zero,Nat.cast_zero,sub_zero,add_zero,Int.zero_ediv,
      zero_eq_mul]
    right
    norm_cast
    apply Nat.card_eq_zero.mpr
    exact Or.inl ⟨fun x => Quotient.inductionOn x (fun x => PEmpty.elim x)⟩
  label := PEmpty.elim
  paired := fun x => PEmpty.elim x
  outside := []
  boundary := ⟨by simp,fun _ h => False.elim (List.not_mem_nil h)⟩
  word := rfl
  interior := fun x => PEmpty.elim x

end WordPicture
end HyperbolicObstruction.WordPictures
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

lemma finRange_boundary (n : ℕ) : IsBoundary (finRotate n) (List.finRange n) := by
  refine ⟨List.nodup_finRange n,?_⟩
  intro x _
  let : NeZero n := x.neZero
  have hi : x.val < (List.finRange n).length := by simp
  have hh := List.formPerm_apply_getElem (List.finRange n) (List.nodup_finRange n) x.val hi
  simp only [List.length_finRange,List.getElem_finRange] at hh
  have he : (List.finRange n).formPerm x = ⟨(x.val+1)%n,Nat.mod_lt _ (NeZero.pos n)⟩ := hh
  rw [he,finRotate_apply]
  apply Fin.ext
  change (x.val + 1 % n) % n = (x.val + 1) % n
  exact Nat.add_mod_mod _ _ _

end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
namespace WordPicture

/-- The two sides of a genuine relator disk and its distinguished exterior.
Every side is separately indexed, even when its letter is repeated. -/
def polygon (hw : w ∈ R) (hne : w ≠ []) : WordPicture R w where
  Dart := Bool × Fin w.length
  pairing := PolygonSphere.pairing (finRotate w.length)
  genusZero := PolygonSphere.genusZero _
    (fun i j => (finRange_boundary _).sameCycle (List.mem_finRange i) (List.mem_finRange j))
    ⟨0,List.length_pos_iff.mpr hne⟩
  label := fun x => if x.1 then w[x.2.val] else invLetter w[x.2.val]
  paired := by
    rintro ⟨b,i⟩
    cases b <;> simp [PolygonSphere.pairing,PolygonSphere.flip,invLetter_invLetter]
  outside := (List.finRange w.length).map (fun i => (true,i))
  boundary := (finRange_boundary _).map (fun i => (true,i))
    (fun i j h => congrArg Prod.snd h) (fun _ => rfl)
  word := by
    simp only [List.map_map,Function.comp_def,ite_true]
    exact List.map_getElem_finRange w
  interior := by
    rintro ⟨b,i⟩ hx
    cases b with
    | true => exact False.elim (hx (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
    | false =>
      refine ⟨(List.finRange w.length).reverse.map (fun i => (false,i)),
        (finRange_boundary _).reverse.map (fun i => (false,i))
          (fun i j h => congrArg Prod.snd h) (fun _ => rfl),?_,?_⟩
      · exact List.mem_map.mpr ⟨i,by simp,rfl⟩
      · have he : List.map (fun x : Bool × Fin w.length => if x.1 then w[x.2.val] else invLetter w[x.2.val])
            ((List.finRange w.length).reverse.map (fun i => (false,i))) = FreeGroup.invRev w := by
          simp only [List.map_map,Function.comp_def,Bool.false_eq_true,ite_false,List.map_reverse]
          change ((List.finRange w.length).map (invLetter ∘ fun i => w[i.val])).reverse = _
          rw [← List.map_map,List.map_getElem_finRange]
          rfl
        rw [he]
        exact Or.inr (by simpa using hw)

lemma of_relator (hw : w ∈ R) : Nonempty (WordPicture R w) := by
  by_cases h : w = []
  · subst w; exact ⟨empty R⟩
  · exact ⟨polygon hw h⟩

/-- A freely canceling pair is the boundary of a single thickened edge,
with no interior cell. -/
def freePair (R : Set (Word A)) (a : A × Bool) : WordPicture R [a,invLetter a] where
  Dart := Bool
  pairing := {
    face := swap false true
    edge := swap false true
    edge_sq := swap_mul_self _ _
    edge_ne := by intro b; cases b <;> decide }
  genusZero := by
    let M : PictureMap Bool := {
      face := swap false true
      edge := swap false true
      edge_sq := swap_mul_self _ _
      edge_ne := by intro b; cases b <;> decide }
    change M.GenusZero
    have hc : ∀ x y, M.components x y := by
      intro x y
      cases x <;> cases y
      · exact M.components.refl' _
      · exact M.edge_le_components (SameCycle.rfl (f := M.edge) (x := false)).apply_right
      · exact M.edge_le_components (SameCycle.rfl (f := M.edge) (x := true)).apply_right
      · exact M.components.refl' _
    let : Subsingleton (Quotient M.components) := ⟨by
      intro x y
      induction x,y using Quotient.inductionOn₂ with
      | h x y => exact Quotient.sound (hc x y)⟩
    have hd : Nat.card (Quotient M.components) = 1 := Nat.card_unique
    change M.euler = 2 * (Nat.card (Quotient M.components) : ℤ)
    rw [hd]
    norm_num [M,PictureMap.euler,PictureMap.vertex,cycles,defect]
    rw [isSwap_iff_cycleType.mp (show (swap false true).IsSwap from ⟨false,true,by decide,rfl⟩)]
    norm_num
  label := fun b => if b then invLetter a else a
  paired := by
    intro b
    cases b <;> simp [invLetter_invLetter]
  outside := [false,true]
  boundary := ⟨by simp,fun _ _ => rfl⟩
  word := rfl
  interior := by intro b hb; cases b <;> exact False.elim (hb (by simp))

end WordPicture
end HyperbolicObstruction.WordPictures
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
namespace IsBoundary
variable {D : Type*} [DecidableEq D] {f : Perm D} {xs ys : List D}
lemma splice_nonempty (hx : IsBoundary f xs) (hy : IsBoundary f ys)
    (hxn : xs ≠ []) (hyn : ys ≠ []) (hd : ∀ x ∈ xs, x ∉ ys) :
    IsBoundary (f * swap (xs.getLast hxn) (ys.getLast hyn)) (xs++ys) := by
  obtain ⟨b,r,rfl⟩ := List.exists_cons_of_ne_nil hyn
  have h := splice_append (l := xs.dropLast) (a := xs.getLast hxn)
    (by simpa only [List.dropLast_append_getLast] using hx) hy
    (by simpa only [List.dropLast_append_getLast] using hd)
  simpa only [List.dropLast_append_getLast] using h
lemma splice_away (hx : IsBoundary f xs) {a b : D} (ha : a ∉ xs) (hb : b ∉ xs) :
    IsBoundary (f * swap a b) xs := by
  refine ⟨hx.nodup,?_⟩
  intro x hm
  have hxa : x ≠ a := fun h => ha (h ▸ hm)
  have hxb : x ≠ b := fun h => hb (h ▸ hm)
  rw [mul_apply,swap_apply_of_ne_of_ne hxa hxb]
  exact hx.turn x hm
end IsBoundary
end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {u v : Word A}
namespace WordPicture
variable (P : WordPicture R u) (Q : WordPicture R v)

/-- Literal concatenation by a genus-zero connected sum at exterior corners. -/
def appendNonempty (hp : P.outside ≠ []) (hq : Q.outside ≠ []) : WordPicture R (u++v) where
  Dart := P.Dart ⊕ Q.Dart
  pairing := (P.pairing.sum Q.pairing).splice
    (Sum.inl (P.outside.getLast hp)) (Sum.inr (Q.outside.getLast hq))
  genusZero := (P.pairing.sum Q.pairing).splice_genusZero
    (P.pairing.sum_genusZero Q.pairing P.genusZero Q.genusZero) _ _
    (P.pairing.sum_not_components Q.pairing _ _)
  label := Sum.elim P.label Q.label
  paired := by
    intro x; cases x with
    | inl x => exact P.paired x
    | inr x => exact Q.paired x
  outside := P.outside.map Sum.inl ++ Q.outside.map Sum.inr
  boundary := by
    have hp' : P.outside.map (Sum.inl (β := Q.Dart)) ≠ [] := by simpa using hp
    have hq' : Q.outside.map (Sum.inr (α := P.Dart)) ≠ [] := by simpa using hq
    have h := IsBoundary.splice_nonempty
      (P.boundary.map (g := (P.pairing.sum Q.pairing).face) (Sum.inl (β := Q.Dart)) Sum.inl_injective (fun _ => rfl))
      (Q.boundary.map (g := (P.pairing.sum Q.pairing).face) (Sum.inr (α := P.Dart)) Sum.inr_injective (fun _ => rfl))
      hp' hq' (by simp only [List.mem_map]; rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩; cases he)
    simpa only [List.getLast_map,PictureMap.splice] using h
  word := by simp only [List.map_append,List.map_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr,P.word,Q.word]
  interior := by
    intro z hz
    cases z with
    | inl x =>
      have hx : x ∉ P.outside := by intro hx; exact hz (List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
      obtain ⟨xs,hxs,hxm,hr⟩ := P.interior x hx
      have hdis : ∀ a ∈ xs, a ∉ P.outside := by
        intro a ha hoa
        exact hx (P.boundary.mem_of_sameCycle hoa (hxs.sameCycle ha hxm))
      refine ⟨xs.map Sum.inl,?_,List.mem_map.mpr ⟨x,hxm,rfl⟩,?_⟩
      · exact (hxs.map (Sum.inl (β := Q.Dart)) Sum.inl_injective (fun _ => rfl)).splice_away
          (by simp only [List.mem_map]; rintro ⟨y,hy,he⟩; exact hdis y hy (Sum.inl.inj he ▸ List.getLast_mem hp))
          (by simp)
      · simpa only [List.map_map,Function.comp_def,Sum.elim_inl] using hr
    | inr x =>
      have hx : x ∉ Q.outside := by intro hx; exact hz (List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
      obtain ⟨xs,hxs,hxm,hr⟩ := Q.interior x hx
      have hdis : ∀ a ∈ xs, a ∉ Q.outside := by
        intro a ha hoa
        exact hx (Q.boundary.mem_of_sameCycle hoa (hxs.sameCycle ha hxm))
      refine ⟨xs.map Sum.inr,?_,List.mem_map.mpr ⟨x,hxm,rfl⟩,?_⟩
      · exact (hxs.map (Sum.inr (α := P.Dart)) Sum.inr_injective (fun _ => rfl)).splice_away
          (by simp)
          (by simp only [List.mem_map]; rintro ⟨y,hy,he⟩; exact hdis y hy (Sum.inr.inj he ▸ List.getLast_mem hq))
      · simpa only [List.map_map,Function.comp_def,Sum.elim_inr] using hr

def append : WordPicture R (u++v) := by
  by_cases hp : P.outside = []
  · have hu : u = [] := by rw [← P.word,hp]; rfl
    simpa only [hu,List.nil_append] using Q
  by_cases hq : Q.outside = []
  · have hv : v = [] := by rw [← Q.word,hq]; rfl
    simpa only [hv,List.append_nil] using P
  exact P.appendNonempty Q hp hq
end WordPicture
end HyperbolicObstruction.WordPictures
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
namespace IsBoundary
variable {D : Type*} [DecidableEq D] {f : Perm D} {xs : List D}
lemma rotate (h : IsBoundary f xs) (n : ℕ) : IsBoundary f (xs.rotate n) := by
  refine ⟨by simpa using h.nodup,?_⟩
  intro x hx
  rw [List.formPerm_rotate _ h.nodup]
  exact h.turn x (List.mem_rotate.mp hx)
end IsBoundary
end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
namespace WordPicture
variable (P : WordPicture R w)

def rotate (n : ℕ) : WordPicture R (w.rotate n) where
  Dart := P.Dart
  pairing := P.pairing
  genusZero := P.genusZero
  label := P.label
  paired := P.paired
  outside := P.outside.rotate n
  boundary := P.boundary.rotate n
  word := by rw [List.map_rotate,P.word]
  interior := by intro x hx; exact P.interior x (by simpa using hx)

def conjugateLetter (a : A × Bool) : WordPicture R (a::(w++[invLetter a])) := by
  have P' := (P.append (freePair R (invLetter a))).rotate (w.length+1)
  have he : (w++[invLetter a,invLetter (invLetter a)]).rotate (w.length+1) =
      a::(w++[invLetter a]) := by
    rw [invLetter_invLetter]
    have hh := List.rotate_append_length_eq (w++[invLetter a]) [a]
    simpa only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] using hh
  rw [he] at P'
  exact P'

def conjugate (q : Word A) : WordPicture R (q++w++FreeGroup.invRev q) := by
  induction q with
  | nil => simpa using P
  | cons a q ih =>
    have h := ih.conjugateLetter a
    rw [FreeGroup.invRev_cons,show FreeGroup.invRev [a] = [invLetter a] from rfl]
    simpa only [List.cons_append,List.append_assoc] using h
end WordPicture

/-- Elements represented by actual finite genus-zero diagrams. The subgroup
and its normality are proved by gluing, reflecting and attaching a whisker. -/
def pictureSubgroup (R : Set (Word A)) : Subgroup (FreeGroup A) where
  carrier g := ∃ w, FreeGroup.mk w = g ∧ Nonempty (WordPicture R w)
  one_mem' := ⟨[],rfl,⟨WordPicture.empty R⟩⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl,⟨P⟩⟩ ⟨v,rfl,⟨Q⟩⟩
    exact ⟨u++v,rfl,⟨P.append Q⟩⟩
  inv_mem' := by
    rintro _ ⟨u,rfl,⟨P⟩⟩
    exact ⟨FreeGroup.invRev u,rfl,⟨P.mirror⟩⟩

instance (R : Set (Word A)) : (pictureSubgroup R).Normal where
  conj_mem := by
    rintro _ ⟨u,rfl,⟨P⟩⟩ g
    obtain ⟨q,rfl⟩ := Quot.exists_rep g
    exact ⟨q++u++FreeGroup.invRev q,rfl,⟨P.conjugate q⟩⟩

/-- Van Kampen realization at the freely represented boundary level: every
null element has an actual finite genus-zero side-pairing with only the
specified relator faces. The next literal-boundary step is free folding. -/
theorem picture_existence {R : Set (Word A)} (w : Word A)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    ∃ v, FreeGroup.mk v = FreeGroup.mk w ∧ Nonempty (WordPicture R v) := by
  apply (Subgroup.normalClosure_le_normal (N := pictureSubgroup R) ?_) (PresentedGroup.mk_eq_one_iff.mp h)
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨v,rfl,WordPicture.of_relator hv⟩

end HyperbolicObstruction.WordPictures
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
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
namespace WordPicture
variable (P : WordPicture R w)

/-- Free boundary cancellation lands in a new actual genus-zero diagram,
retaining every interior relator face, with all repeated side indices intact. -/
def foldAt {l r : List P.Dart} {a b : P.Dart} (he : P.outside = l++a::b::r)
    (hc : P.label a = invLetter (P.label b)) : WordPicture R ((l++r).map P.label) := by
  have hb : IsBoundary P.pairing.face (l++a::b::r) := he ▸ P.boundary
  have hab : a ≠ b := by
    have hn := (List.nodup_append.mp hb.nodup).2.1
    exact fun he => (List.nodup_cons.mp hn).1 (by simp [he])
  let M := P.pairing.boundaryFold hab hb.middle_next
  have hp := IsBoundary.middle_offpair hb.nodup
  refine {
    Dart := {x // OffPair a b x}
    pairing := M
    genusZero := P.pairing.boundaryFold_genusZero hab hb.middle_next P.genusZero
    label := P.label ∘ Subtype.val
    paired := (P.pairing.boundaryFold_respects hab hb.middle_next P.respects hc).2
    outside := (l++r).attachWith (OffPair a b) hp
    boundary := P.pairing.boundaryFold_boundary hb hab
    word := List.attachWith_map_val hp
    interior := ?_ }
  intro x hx
  have hxo : x.val ∉ P.outside := by
    intro hm
    have he' : x.val ∈ l++r := by
      rw [he] at hm
      simp only [List.mem_append,List.mem_cons] at hm ⊢
      rcases hm with hm | hm
      · exact Or.inl hm
      · rcases hm with ha | hb | hr
        · exact False.elim (x.property.1 ha)
        · exact False.elim (x.property.2 hb)
        · exact Or.inr hr
    exact hx ((List.mem_attachWith hp x).mpr he')
  obtain ⟨xs,hxs,hxm,hr⟩ := P.interior x.val hxo
  have hdis : ∀ y ∈ xs, y ∉ P.outside := by
    intro y hy hyo
    exact hxo (P.boundary.mem_of_sameCycle hyo (hxs.sameCycle hy hxm))
  have ha : a ∈ P.outside := by rw [he]; simp
  have hb' : b ∈ P.outside := by rw [he]; simp
  have hp' : ∀ y ∈ xs, OffPair a b y := by
    intro y hy
    exact ⟨fun he => hdis y hy (he ▸ ha),fun he => hdis y hy (he ▸ hb')⟩
  refine ⟨xs.attachWith (OffPair a b) hp',?_,(List.mem_attachWith hp' x).mpr hxm,?_⟩
  · apply hxs.lift hp' M.face
    intro y hy
    apply P.pairing.boundaryFold_other_face hab hb.middle_next
    intro hf
    exact hdis y hy (P.boundary.mem_of_sameCycle ha hf)
  · simpa only [Function.comp_def,List.attachWith_map_val] using hr

include P

lemma of_step {v : Word A} (h : FreeGroup.Red.Step w v) : Nonempty (WordPicture R v) := by
  cases h with
  | @not l r x b =>
    obtain ⟨ls,rs,he,hl,hrs⟩ := List.map_eq_append_iff.mp P.word
    obtain ⟨a,rs',hr,ha,hrs'⟩ := List.map_eq_cons_iff.mp hrs
    obtain ⟨b',rs'',hr',hb,hrs''⟩ := List.map_eq_cons_iff.mp hrs'
    have hout : P.outside = ls++a::b'::rs'' := by rw [he,hr,hr']
    have hc : P.label a = invLetter (P.label b') := by rw [ha,hb]; simp [invLetter]
    have H := P.foldAt hout hc
    have hw : (ls++rs'').map P.label = l++r := by rw [List.map_append,hl,hrs'']
    exact ⟨hw ▸ H⟩

lemma of_red {v : Word A} (h : FreeGroup.Red w v) : Nonempty (WordPicture R v) := by
  induction h with
  | refl => exact ⟨P⟩
  | tail h h' ih => obtain ⟨Q⟩ := ih; exact Q.of_step h'

end WordPicture


end HyperbolicObstruction.WordPictures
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
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w v : Word A}
namespace WordPicture

/-- Inserting a freely canceling pair is attaching a thickened edge at the
specified exterior corner, including the formerly empty exterior. -/
def insertAt (P : WordPicture R w) {l r : Word A} (he : w = l++r) (a : A × Bool) :
    WordPicture R (l++a::invLetter a::r) := by
  have P' := P.rotate l.length
  have he' : w.rotate l.length = r++l := by rw [he,List.rotate_append_length_eq]
  rw [he'] at P'
  have Q := (P'.append (freePair R a)).rotate r.length
  have he'' : ((r++l)++[a,invLetter a]).rotate r.length = l++a::invLetter a::r := by
    rw [List.append_assoc,List.rotate_append_length_eq]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  exact he'' ▸ Q

lemma of_reverse_step (P : WordPicture R v) (h : FreeGroup.Red.Step w v) :
    Nonempty (WordPicture R w) := by
  cases h with
  | @not l r x b => exact ⟨P.insertAt rfl (x,b)⟩

lemma of_reverse_red (h : FreeGroup.Red w v) :
    Nonempty (WordPicture R v) → Nonempty (WordPicture R w) := by
  induction h with
  | refl => exact id
  | tail h h' ih => rintro ⟨P⟩; exact ih (P.of_reverse_step h')

lemma of_free_eq (P : WordPicture R w) (he : FreeGroup.mk w = FreeGroup.mk v) :
    Nonempty (WordPicture R v) := by
  obtain ⟨z,hw,hv⟩ := FreeGroup.Red.exact.mp he
  exact of_reverse_red hv (P.of_red hw)

end WordPicture

/-- Literal van Kampen disk realization from the ordinary presented group.
All sides and relator boundaries are indexed; the map is genuinely finite
and genus zero. There is no disk realization, area bound, or planarity premise.
This producer handles arbitrary (not just reduced or nonempty) null words. -/
theorem literal_picture_existence {R : Set (Word A)} (w : Word A)
    (h : PresentedGroup.mk (FreeGroup.mk '' R) (FreeGroup.mk w) = 1) :
    Nonempty (WordPicture R w) := by
  obtain ⟨v,hv,⟨P⟩⟩ := picture_existence w h
  exact P.of_free_eq hv

end HyperbolicObstruction.WordPictures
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv
attribute [local instance] Classical.propDecidable
variable {D A : Type*}

/-- Exact class decomposition under an invariant predicate. -/
def quotientSplitEquiv (s : Setoid D) (P : D → Prop)
    (hP : ∀ {x y}, s x y → (P x ↔ P y)) :
    Quotient (s.comap (Subtype.val : Subtype P → D)) ⊕
      Quotient (s.comap (Subtype.val : {x : D // ¬ P x} → D)) ≃ Quotient s := by
  classical
  let qP : Quotient s → Prop := Quotient.lift P (fun _ _ h => propext (hP h))
  let e₁ := Equiv.subtypeQuotientEquivQuotientSubtype P (s₁ := s)
    (s₂ := s.comap Subtype.val) qP (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  let e₂ := Equiv.subtypeQuotientEquivQuotientSubtype (fun x => ¬ P x) (s₁ := s)
    (s₂ := s.comap Subtype.val) (fun q => ¬ qP q) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  exact (e₁.symm.sumCongr e₂.symm).trans (Equiv.sumCompl qP)

@[simp] lemma quotientSplitEquiv_inl (s : Setoid D) (P : D → Prop)
    (hP : ∀ {x y}, s x y → (P x ↔ P y)) (x : Subtype P) :
    quotientSplitEquiv s P hP (Sum.inl (Quotient.mk _ x)) = Quotient.mk s x.val := rfl

@[simp] lemma quotientSplitEquiv_inr (s : Setoid D) (P : D → Prop)
    (hP : ∀ {x y}, s x y → (P x ↔ P y)) (x : {x : D // ¬ P x}) :
    quotientSplitEquiv s P hP (Sum.inr (Quotient.mk _ x)) = Quotient.mk s x.val := rfl

variable [Fintype D] [AddCommMonoid A]

/-- Sum of a weight ONCE per actual equivalence class. -/
def classSum (s : Setoid D) (w : D → A) (hw : s ≤ Setoid.ker w) : A := by
  classical
  exact ∑ q : Quotient s, Quotient.lift w (fun _ _ h => hw h) q

/-- Restriction partitions the exact sum of class weights. -/
theorem classSum_split (s : Setoid D) (w : D → A) (hw : s ≤ Setoid.ker w)
    (P : D → Prop) (hP : ∀ {x y}, s x y → (P x ↔ P y)) :
    classSum s w hw =
      classSum (s.comap (Subtype.val : Subtype P → D)) (w ∘ Subtype.val) (fun _ _ h => hw h) +
      classSum (s.comap (Subtype.val : {x : D // ¬ P x} → D)) (w ∘ Subtype.val) (fun _ _ h => hw h) := by
  classical
  let e := quotientSplitEquiv s P hP
  let v : Quotient s → A := Quotient.lift w (fun _ _ h => hw h)
  let v₁ : Quotient (s.comap (Subtype.val : Subtype P → D)) → A :=
    Quotient.lift (w ∘ Subtype.val) (fun _ _ h => hw h)
  let v₂ : Quotient (s.comap (Subtype.val : {x : D // ¬ P x} → D)) → A :=
    Quotient.lift (w ∘ Subtype.val) (fun _ _ h => hw h)
  have he : ∀ x, Sum.elim v₁ v₂ x = v (e x) := by
    intro x
    cases x with
    | inl x => induction x using Quotient.inductionOn; rfl
    | inr x => induction x using Quotient.inductionOn; rfl
  have hh := Fintype.sum_equiv e (Sum.elim v₁ v₂) v he
  rw [Fintype.sum_sum_type] at hh
  exact hh.symm

end HyperbolicObstruction.PictureSwitch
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D A : Type*} [DecidableEq D] [Fintype D] [AddCommMonoid A]

/-- The total lifted cellular chain (or any additive face statistic). A face
is counted once, independent of its number of independently indexed sides. -/
def faceChain (f : Perm D) (w : D → A) (hw : ∀ x, w (f x) = w x) : A :=
  classSum (SameCycle.setoid f) w (sameCycle_le_of_apply (s := Setoid.ker w) (fun x => (hw x).symm))

omit [DecidableEq D] in
lemma faceChain_subtype (f : Perm D) (w : D → A) (hw : ∀ x, w (f x) = w x)
    (P : D → Prop) (hp : ∀ x, P (f x) ↔ P x) :
    faceChain (f.subtypePerm hp) (w ∘ Subtype.val) (fun x => hw x.val) =
      classSum ((SameCycle.setoid f).comap (Subtype.val : Subtype P → D)) (w ∘ Subtype.val)
        (fun _ _ h => (sameCycle_le_of_apply (s := Setoid.ker w) (fun x => (hw x).symm)) h) := by
  have hs : SameCycle.setoid (f.subtypePerm hp) =
      (SameCycle.setoid f).comap (Subtype.val : Subtype P → D) := by
    ext x y; exact sameCycle_subtypePerm_iff f hp x y
  unfold faceChain
  congr 1

omit [DecidableEq D] in
lemma faceChain_split (f : Perm D) (w : D → A) (hw : ∀ x, w (f x) = w x)
    (P : D → Prop) (hp : ∀ x, P (f x) ↔ P x) :
    faceChain f w hw =
      faceChain (f.subtypePerm hp) (w ∘ Subtype.val) (fun x => hw x.val) +
      faceChain (f.subtypePerm (p := fun x => ¬ P x) (fun x => not_congr (hp x)))
        (w ∘ Subtype.val) (fun x => hw x.val) := by
  classical
  convert classSum_split (SameCycle.setoid f) w
    (sameCycle_le_of_apply (s := Setoid.ker w) (fun x => (hw x).symm))
    P (invariant_of_sameCycle f hp) using 1
  · rfl
  · rw [faceChain_subtype]
    congr 1
    convert faceChain_subtype f w hw (fun x => ¬ P x) (fun x => not_congr (hp x)) using 1 <;> congr 1 <;> exact Subsingleton.elim _ _

namespace PictureMap
variable {I : Type*} [DecidableEq I] [Fintype I] {q : Perm I} {a b : I → D}

omit [DecidableEq D] [DecidableEq I] in
lemma OppositeFaces.faceChain_dipole {f : Perm D} (hF : OppositeFaces f q a b) (i₀ : I)
    (w : D → A) (hw : ∀ x, w (f x) = w x) :
    faceChain (f.subtypePerm hF.inDipole_face) (w ∘ Subtype.val) (fun x => hw x.val) =
      w (a i₀) + w (b i₀) := by
  classical
  rw [faceChain_subtype]
  let hs : (SameCycle.setoid f).comap (Subtype.val : {x // InDipole a b x} → D) ≤
      Setoid.ker (w ∘ Subtype.val) := fun _ _ h =>
    (sameCycle_le_of_apply (s := Setoid.ker w) (fun x => (hw x).symm)) h
  let v := Quotient.lift (w ∘ (Subtype.val : {x // InDipole a b x} → D)) (fun _ _ h => hs h)
  have hh := Fintype.sum_equiv (hF.dipoleClassesEquiv i₀)
    (fun t : Bool => if t then w (b i₀) else w (a i₀)) v (by intro t; cases t <;> rfl)
  rw [Fintype.sum_bool] at hh
  simp only [Bool.false_eq_true,ite_false,ite_true] at hh
  exact hh.symm.trans (add_comm _ _)

variable (M : PictureMap D)
omit [DecidableEq D] [DecidableEq I] in
/-- Cancellation preserves the exact signed chain in an arbitrary additive
coefficient group, not just its homology class or its unsigned face count. -/
theorem removeDipole_chain (hF : OppositeFaces M.face q a b) (hp : ∀ i, M.edge (a i) = b i)
    (i₀ : I) (w : D → A) (hw : ∀ x, w (M.face x) = w x)
    (hc : w (a i₀) + w (b i₀) = 0) :
    faceChain (M.removeDipole hF hp).face (w ∘ Subtype.val) (fun x => hw x.val) =
      faceChain M.face w hw := by
  have hh := faceChain_split M.face w hw (InDipole a b) hF.inDipole_face
  rw [hF.faceChain_dipole i₀ w hw,hc,zero_add] at hh
  exact hh.symm

end PictureMap
end HyperbolicObstruction.PictureSwitch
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D I L V A : Type*} [DecidableEq D] [Fintype D] [Fintype I]
  [AddCommMonoid A]
namespace PictureMap

/-- Two opposite
face occurrences sharing one indexed side are removed. The number of faces
falls by exactly two, genus zero is retained, the target map on every surviving
side is unchanged, and the exact lifted cellular chain is unchanged. -/
theorem cancel_mapped_dipole (M : PictureMap D) {q : Perm I} {a b : I → D}
    (hF : OppositeFaces M.face q a b) (i₀ : I) (hseed : M.edge (a i₀) = b i₀)
    {label : D → L} {start : L → V} {rev : L → L}
    (hM : M.Respects label start rev) (hG : M.GenusZero)
    (hinv : ∀ l, rev (rev l) = l) (hop : ∀ i, label (b i) = rev (label (a i)))
    (w : D → A) (hw : ∀ x, w (M.face x) = w x) (hchain : w (a i₀) + w (b i₀) = 0) :
    ∃ R : PictureMap {x : D // ¬ InDipole a b x},
      R.GenusZero ∧ R.Respects (label ∘ Subtype.val) start rev ∧
      (∀ x, (R.face x).val = M.face x.val) ∧
      cycles R.face = cycles M.face - 2 ∧
      ∃ hR : ∀ x, (w ∘ Subtype.val) (R.face x) = (w ∘ Subtype.val) x,
        faceChain R.face (w ∘ Subtype.val) hR = faceChain M.face w hw := by
  classical
  obtain ⟨N,hf,hn,hng,_,hp⟩ := M.isolate_dipole hF i₀ hseed hM hG hinv hop
  have hfn : OppositeFaces N.face q a b := by rw [hf]; exact hF
  have hwn : ∀ x, w (N.face x) = w x := by rw [hf]; exact hw
  let R := N.removeDipole hfn hp
  refine ⟨R,?_,?_,?_,?_,?_⟩
  · convert N.removeDipole_genusZero hfn hp hng using 1
  · exact N.restrict_respects hn _ _ _
  · intro x
    change N.face x.val = M.face x.val
    rw [hf]
  · convert N.removeDipole_faces hfn hp i₀ using 1
    rw [hf]
  · refine ⟨fun x => hwn x.val,?_⟩
    have hh := N.removeDipole_chain hfn hp i₀ w hwn hchain
    convert hh using 1
    simp only [hf]

end PictureMap
end HyperbolicObstruction.PictureSwitch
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k

/-- Oriented, individually indexed polygon boundaries in a target cell
complex. In a lifted target, `S` includes the lift of the cell. Opposite
orientations have disjoint side cycles; the same indexed side is retained
when reversing. These data contain no diagram or normal-form assertion. -/
structure CellTarget (S : Type v) (L : Type w) (V : Type z) (A : Type k)
    [AddCommMonoid A] where
  next : Perm S
  opposite : Perm S
  opposite_sq : opposite * opposite = 1
  reverse_next : ∀ s, opposite (next s) = next⁻¹ (opposite s)
  opposite_cycle : ∀ s, ¬ next.SameCycle s (opposite s)
  edge : S → L
  start : L → V
  rev : L → L
  rev_rev : ∀ l, rev (rev l) = l
  edge_opposite : ∀ s, edge (opposite s) = rev (edge s)
  next_start : ∀ s, start (edge (next s)) = start (rev (edge s))
  apex : V → Bool
  radial : ∀ s, apex (start (edge s)) = true → apex (start (rev (edge s))) = false
  weight : S → A
  weight_next : ∀ s, weight (next s) = weight s
  weight_opposite : ∀ s, weight s + weight (opposite s) = 0

variable {S : Type v} {L : Type w} {V : Type z} {A : Type k} [AddCommMonoid A]

/-- A finite genus-zero side pairing with actual indexed cellular face maps.
This describes a raw picture, without any reducedness or link bounds. -/
structure CellPicture (T : CellTarget S L V A) where
  Dart : Type u
  [finite : Fintype Dart]
  [decEq : DecidableEq Dart]
  pairing : PictureMap Dart
  index : Dart → S
  mapped : IndexedFaceMap pairing.face T.next index
  respects : pairing.Respects (T.edge ∘ index) T.start T.rev
  genusZero : pairing.GenusZero

attribute [instance] CellPicture.finite CellPicture.decEq

namespace CellPicture
variable {T : CellTarget S L V A} (P : CellPicture.{u} T)

def chain : A := faceChain P.pairing.face (T.weight ∘ P.index)
  (fun x => by change T.weight (P.index (P.pairing.face x)) = _; rw [P.mapped.commute,T.weight_next]; rfl)



/-- Retention maps leave every retained face and its individual side indices
unchanged. They may discard whole faces; switches only change side pairings. -/
structure Retains (Q : CellPicture.{u} T) where
  map : Q.Dart → P.Dart
  injective : Function.Injective map
  face : ∀ x, map (Q.pairing.face x) = P.pairing.face (map x)
  index : ∀ x, Q.index x = P.index (map x)


end CellPicture
end HyperbolicObstruction.PictureSwitch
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

namespace PolygonTarget
variable {C L V A : Type*} [AddCommGroup A]

/-- An actual finite closed edge boundary for each cell, with indexed sides.
The cell type may be infinite (as in the universal cover); every cell boundary
is finite. Orientation reversal is constructed, not postulated. -/
structure Boundary (C : Type*) (L : Type*) (V : Type*) where
  size : C → ℕ
  positive : ∀ c, 0 < size c
  label : (c : C) → Fin (size c) → L
  start : L → V
  rev : L → L
  inv : ∀ l, rev (rev l) = l
  closed : ∀ c i, start (label c (finRotate (size c) i)) = start (rev (label c i))

namespace Boundary
variable (B : Boundary C L V)
abbrev Side := Σ c : C, Bool × Fin (B.size c)

def next : Perm B.Side where
  toFun s := ⟨s.1,s.2.1,if s.2.1 then finRotate (B.size s.1) s.2.2 else (finRotate (B.size s.1))⁻¹ s.2.2⟩
  invFun s := ⟨s.1,s.2.1,if s.2.1 then (finRotate (B.size s.1))⁻¹ s.2.2 else finRotate (B.size s.1) s.2.2⟩
  left_inv := by rintro ⟨c,b,i⟩; cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Perm.inv_def,apply_symm_apply,symm_apply_apply]
  right_inv := by rintro ⟨c,b,i⟩; cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Perm.inv_def,apply_symm_apply,symm_apply_apply]

def opposite : Perm B.Side where
  toFun s := ⟨s.1,!s.2.1,s.2.2⟩
  invFun s := ⟨s.1,!s.2.1,s.2.2⟩
  left_inv := by rintro ⟨c,b,i⟩; cases b <;> rfl
  right_inv := by rintro ⟨c,b,i⟩; cases b <;> rfl

def sideLabel (s : B.Side) : L := if s.2.1 then B.label s.1 s.2.2 else B.rev (B.label s.1 s.2.2)

def weight (w : C → A) (s : B.Side) : A := if s.2.1 then w s.1 else -(w s.1)

lemma opposite_sq : B.opposite * B.opposite = 1 := by
  apply Equiv.ext
  rintro ⟨c,b,i⟩; cases b <;> rfl

lemma reverse_next (s : B.Side) : B.opposite (B.next s) = B.next⁻¹ (B.opposite s) := by
  rcases s with ⟨c,b,i⟩; cases b <;> rfl

lemma orientation_next (s : B.Side) : (B.next s).2.1 = s.2.1 := rfl

lemma orientation_cycle {s t : B.Side} (h : B.next.SameCycle s t) : s.2.1 = t.2.1 := by
  exact sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm Bool)) (j := fun s : B.Side => s.2.1) B.orientation_next h)

lemma opposite_cycle (s : B.Side) : ¬ B.next.SameCycle s (B.opposite s) := by
  intro h
  have hh := B.orientation_cycle h
  rcases s with ⟨c,b,i⟩; cases b <;> cases hh

lemma edge_opposite (s : B.Side) : B.sideLabel (B.opposite s) = B.rev (B.sideLabel s) := by
  rcases s with ⟨c,b,i⟩; cases b <;> simp [sideLabel,opposite,B.inv]

lemma next_start (s : B.Side) : B.start (B.sideLabel (B.next s)) = B.start (B.rev (B.sideLabel s)) := by
  rcases s with ⟨c,b,i⟩
  let : NeZero (B.size c) := ⟨Nat.ne_of_gt (B.positive c)⟩
  cases b with
  | false =>
    simpa [sideLabel,next,B.inv] using (B.closed c ((finRotate (B.size c))⁻¹ i)).symm
  | true => exact B.closed c i

lemma weight_next (w : C → A) (s : B.Side) : B.weight w (B.next s) = B.weight w s := rfl

lemma weight_opposite (w : C → A) (s : B.Side) : B.weight w s + B.weight w (B.opposite s) = 0 := by
  rcases s with ⟨c,b,i⟩; cases b <;> simp [weight,opposite]

/-- The exact indexed oriented cell target constructed from ordinary polygon
boundaries, suitable for `CellPicture.normalize`. -/
def target (w : C → A) (apex : V → Bool)
    (hr : ∀ l, apex (B.start l) = true → apex (B.start (B.rev l)) = false) :
    CellTarget B.Side L V A where
  next := B.next
  opposite := B.opposite
  opposite_sq := B.opposite_sq
  reverse_next := B.reverse_next
  opposite_cycle := B.opposite_cycle
  edge := B.sideLabel
  start := B.start
  rev := B.rev
  rev_rev := B.inv
  edge_opposite := B.edge_opposite
  next_start := B.next_start
  apex := apex
  radial := fun s => hr (B.sideLabel s)
  weight := B.weight w
  weight_next := B.weight_next w
  weight_opposite := B.weight_opposite w

end Boundary
end PolygonTarget

namespace CellTarget
variable {S L V A D : Type*} [AddCommMonoid A]
variable (T : CellTarget S L V A)

/-- For genuine closed target cell boundaries, vertex-map compatibility
follows from indexed face maps and the literal opposite-edge labels. -/
theorem respects_of_edge (M : PictureMap D) (j : D → S)
    (hj : IndexedFaceMap M.face T.next j)
    (he : ∀ x, T.edge (j (M.edge x)) = T.rev (T.edge (j x))) :
    M.Respects (T.edge ∘ j) T.start T.rev := by
  constructor
  · intro x
    change T.start (T.edge (j (M.face (M.edge x)))) = T.start (T.edge (j x))
    rw [hj.commute,T.next_start,he,T.rev_rev]
  · exact he

end CellTarget
end HyperbolicObstruction.PictureSwitch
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
namespace HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C L V : Type*} (B : PolygonTarget.Boundary C L V)

/-- The literal positive indexed attaching word, with no quotienting of
repeated labels or cyclic starting positions. -/
def positiveSides (c : C) : List B.Side :=
  (List.finRange (B.size c)).map (fun i => ⟨c,true,i⟩)

def attachingWord (c : C) : List L := List.ofFn (B.label c)

lemma positiveSides_boundary (c : C) : IsBoundary B.next (B.positiveSides c) := by
  change IsBoundary B.next ((List.finRange (B.size c)).map (fun i => (⟨c,true,i⟩ : B.Side)))
  apply (finRange_boundary (B.size c)).map (fun i : Fin (B.size c) => (⟨c,true,i⟩ : B.Side))
  · intro x y h
    exact Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2) |>.2
  · intro x
    rfl

lemma positiveSides_label (c : C) : (B.positiveSides c).map B.sideLabel = B.attachingWord c := by
  simp only [positiveSides,List.map_map,sideLabel,Function.comp_def,ite_true]
  exact List.ofFn_eq_map.symm


variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → L)
  (closed : ∀ i, B.start (word (finRotate ell i)) = B.start (B.rev (word i)))

/-- A single additional outside polygon, with a separate cell index. -/
def withOutside : PolygonTarget.Boundary (C ⊕ Unit) L V where
  size := Sum.elim B.size (fun _ => ell)
  positive := by rintro (c | c); exact B.positive c; exact hell
  label := fun c => match c with | .inl c => B.label c | .inr _ => word
  start := B.start
  rev := B.rev
  inv := B.inv
  closed := by rintro (c | c) i; exact B.closed c i; exact closed i

/-- `none` marks every genuine target cell, while the two exterior
orientations remain separately identifiable. -/
def outsideTag : (B.withOutside ell hell word closed).Side → Option Bool :=
  fun s => match s.1 with | .inl _ => none | .inr _ => some s.2.1

lemma positive_inside_tag (c : C) (s : (B.withOutside ell hell word closed).Side)
    (hs : s ∈ (B.withOutside ell hell word closed).positiveSides (.inl c)) :
    B.outsideTag ell hell word closed s = none ∧
    B.outsideTag ell hell word closed ((B.withOutside ell hell word closed).opposite s) = none := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  exact ⟨rfl,rfl⟩

lemma positive_outside_tag (s : (B.withOutside ell hell word closed).Side)
    (hs : s ∈ (B.withOutside ell hell word closed).positiveSides (.inr ())) :
    B.outsideTag ell hell word closed s = some true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  rfl

end HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

/-- Frozen dipole cancellation in a picture which also has arbitrary free
macro faces. It removes complete opposite frozen cells, preserves every
surviving frozen face, and preserves the exact elementary signed chain. -/
theorem cancel_frozen (B : FrozenTarget T) (hm : P.FrozenMapped B)
    (a : P.Dart) (ha : T.free (T.kind (P.index a)) = false)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a)) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Survives Q) ∧ Q.FrozenMapped B ∧
      Fintype.card Q.Dart < Fintype.card P.Dart ∧ Q.chain = P.chain := by
  let a' : P.FrozenDart := ⟨a,ha⟩
  let I := {x : P.FrozenDart // P.frozenFace.SameCycle a' x}
  obtain ⟨q,v,hF,hv,hmap⟩ := P.frozen_opposite_faces B hm a (P.pairing.edge a) ha hop
  let i₀ : I := ⟨a',SameCycle.rfl⟩
  obtain ⟨R,hRG,hRM,hRF,hRC,hRW,hRchain⟩ := P.pairing.cancel_mapped_dipole hF i₀ hv.symm
    P.respects P.genusZero T.rev_rev
    (fun i => by change T.label (P.index (v i)) = _; rw [hmap,T.opposite_label]; rfl)
    (fun _ : P.Dart => (0 : ℤ)) (fun _ => rfl) (by simp)
  let Q : WalkPicture.{u} T := {
    Dart := {x : P.Dart // ¬ PictureMap.InDipole (fun y : I => y.val.val) v x}
    pairing := R
    index := P.index ∘ Subtype.val
    closed := by
      intro x
      change T.front (P.index (R.face x).val) = T.back (P.index x.val)
      rw [hRF]
      exact P.closed x.val
    kind := by
      intro x
      change T.kind (P.index (R.face x).val) = T.kind (P.index x.val)
      rw [hRF]
      exact P.kind x.val
    paired := hRM.2
    genusZero := hRG }
  have hret : P.Survives Q :=
    ⟨Subtype.val,Subtype.val_injective,fun _ => rfl,fun x _ => hRF x⟩
  refine ⟨Q,⟨hret⟩,hret.frozenMapped P B hm,?_,?_⟩
  · exact Fintype.card_subtype_lt (x := a) (by
      intro hh
      exact hh (Or.inl ⟨i₀,rfl⟩))
  · change (∑ x : {x : P.Dart // ¬ PictureMap.InDipole (fun y : I => y.val.val) v x},
        T.weight (P.index x.val)) = ∑ x : P.Dart, T.weight (P.index x)
    apply PictureMap.sum_not_inDipole hF (T.weight ∘ P.index)
    intro i
    change T.weight (P.index i.val.val) + T.weight (P.index (v i)) = 0
    rw [hmap,← B.reverse_eq]
    exact B.opposite_weight _

end WalkPicture
end HyperbolicObstruction.PictureSwitch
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

/-- No adjacent sides are oppositely indexed pieces of the same target cell,
including both the free top occurrences and all genuine frozen cells. -/
def FullyReduced : Prop := ∀ a, P.index (P.pairing.edge a) ≠ T.opposite (P.index a)

/-- Simultaneous normal form for mixed macro walks and literal frozen cells.
Frozen dipoles may be exposed by top surgery or radial switches. The induction
therefore retests all these conditions, and preserves the full elementary
chain, rather than separately asserting that the operations commute. -/
theorem normalize_full (B : FrozenTarget T) (hm : P.FrozenMapped B)
    (apex : V → Bool)
    (hr : ∀ s, apex (T.start (T.label s)) = true →
      apex (T.start (T.rev (T.label s))) = false) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Survives Q) ∧ Q.FrozenMapped B ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective apex ∧
      Q.chain = P.chain := by
  classical
  have produce : ∀ n, ∀ P : WalkPicture.{u} T, Fintype.card P.Dart = n →
      P.FrozenMapped B →
      ∃ Q : WalkPicture.{u} T, Nonempty (P.Survives Q) ∧ Q.FrozenMapped B ∧
        Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective apex ∧
        Q.chain = P.chain := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hn hm
      obtain ⟨P',⟨hret⟩,hs,hnb,hred,hrad,hc⟩ := P.normalize_radial apex hr
      let hsur := hret.survives
      have hm' := hsur.frozenMapped P B hm
      by_cases hf : P'.FullyReduced
      · exact ⟨P',⟨hsur⟩,hm',hs,hnb,hf,hrad,hc⟩
      · obtain ⟨a,ha⟩ := not_forall.mp hf
        have hop : P'.index (P'.pairing.edge a) = T.opposite (P'.index a) := not_not.mp ha
        have hfree : T.free (T.kind (P'.index a)) = false := by
          cases hb : T.free (T.kind (P'.index a)) with
          | false => rfl
          | true => exact False.elim (hred a hb hop)
        obtain ⟨P₀,⟨hcan⟩,hm₀,hsmall,hchain⟩ := P'.cancel_frozen B hm' a hfree hop
        have hsmall' : Fintype.card P₀.Dart < n := by
          apply lt_of_lt_of_le hsmall
          rw [← hn]
          exact Fintype.card_le_of_injective _ hret.injective
        obtain ⟨Q,⟨hq⟩,hqm,hqs,hqb,hqr,hqd,hqc⟩ := ih _ hsmall' P₀ rfl hm₀
        exact ⟨Q,⟨Survives.trans P hsur (Survives.trans P' hcan hq)⟩,
          hqm,hqs,hqb,hqr,hqd,hqc.trans (hchain.trans hc)⟩
  exact produce (Fintype.card P.Dart) P rfl hm
end WalkPicture
end HyperbolicObstruction.PictureSwitch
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
attribute [local instance] Classical.propDecidable
variable {V : Type*}

lemma exists_distance_parent (G : SimpleGraph V) (hG : G.Connected)
    (root v : V) (hv : v ≠ root) :
    ∃ w, G.Adj v w ∧ G.dist root w + 1 = G.dist root v := by
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist v root
  cases p with
  | nil => exact (hv rfl).elim
  | @cons v w root h p =>
    refine ⟨w,h,?_⟩
    have hh := dist_le p
    have hd := h.diff_dist_adj (u := root)
    rw [G.dist_comm (u := w) (v := root)] at hh
    rw [G.dist_comm (u := v) (v := root)] at hp
    simp only [Walk.length_cons] at hp
    omega

variable [Fintype V]

/-- A literal shortest-path spanning tree of a finite connected graph.
Root distances are preserved exactly, not merely bounded by the number of
vertices. This is the radius-control input for the planar separator. -/
theorem exists_bfs_tree (G : SimpleGraph V) (hG : G.Connected) (root : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, T.dist root v = G.dist root v := by
  classical
  have : Nonempty V := ⟨root⟩
  let parent : V → V := fun v => if h : v = root then root else
    (exists_distance_parent G hG root v h).choose
  have hp : ∀ v, v ≠ root → G.Adj v (parent v) ∧
      G.dist root (parent v)+1 = G.dist root v := by
    intro v hv
    dsimp only [parent]
    rw [dif_neg hv]
    exact (exists_distance_parent G hG root v hv).choose_spec
  let T : SimpleGraph V := {
    Adj := fun v w => (v ≠ root ∧ parent v = w) ∨ (w ≠ root ∧ parent w = v)
    symm := ⟨by intro v w h; exact h.elim Or.inr Or.inl⟩
    loopless := ⟨by
      intro v h
      rcases h with ⟨hv,he⟩ | ⟨hv,he⟩ <;>
        exact (hp v hv).1.ne he.symm⟩ }
  have hle : T ≤ G := by
    intro v w h
    rcases h with ⟨hv,rfl⟩ | ⟨hw,rfl⟩
    · exact (hp v hv).1
    · exact (hp w hw).1.symm
  have hpaths : ∀ v, ∃ p : T.Walk v root, p.length = G.dist root v := by
    intro v
    generalize hn : G.dist root v = n
    induction n using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases hv : v = root
      · subst v
        exact ⟨.nil,by simpa only [Walk.length_nil,SimpleGraph.dist_self] using hn⟩
      · have hd := (hp v hv).2
        obtain ⟨p,hp'⟩ := ih (G.dist root (parent v)) (by omega) (parent v) rfl
        exact ⟨p.cons (Or.inl ⟨hv,rfl⟩),by simp only [Walk.length_cons,hp']; omega⟩
  have hconn : T.Connected := by
    apply Connected.mk
    intro v w
    exact (show T.Reachable v root from ⟨(hpaths v).choose⟩).trans
      (show T.Reachable w root from ⟨(hpaths w).choose⟩).symm
  have hcard : Nat.card T.edgeSet + 1 ≤ Nat.card V := by
    let E := (Finset.univ.erase root).image (fun v => s(v,parent v))
    have hsub : T.edgeFinset ⊆ E := by
      intro e he
      induction e using Sym2.inductionOn with
      | hf v w =>
        have hadj : T.Adj v w := by simpa using he
        rcases hadj with ⟨hv,rfl⟩ | ⟨hw,rfl⟩
        · exact Finset.mem_image.mpr ⟨v,Finset.mem_erase.mpr ⟨hv,Finset.mem_univ _⟩,rfl⟩
        · exact Finset.mem_image.mpr ⟨w,Finset.mem_erase.mpr ⟨hw,Finset.mem_univ _⟩,Sym2.eq_swap⟩
    have hh := (Finset.card_le_card hsub).trans (Finset.card_image_le (s := Finset.univ.erase root)
      (f := fun v => s(v,parent v)))
    have he : (Finset.univ.erase root).card + 1 = Fintype.card V := by
      have hh : 0 < Fintype.card V := Fintype.card_pos
      simp only [Finset.card_erase_of_mem (Finset.mem_univ root),Finset.card_univ]
      omega
    rw [edgeFinset_card] at hh
    simp only [Nat.card_eq_fintype_card]
    omega
  have hT : T.IsTree := by
    apply isTree_iff_connected_and_card.mpr
    exact ⟨hconn,Nat.le_antisymm hcard hconn.card_vert_le_card_edgeSet_add_one⟩
  refine ⟨T,hle,hT,?_⟩
  intro v
  apply le_antisymm
  · obtain ⟨p,hp'⟩ := hpaths v
    simpa only [T.dist_comm (u := v) (v := root),hp'] using dist_le p
  · exact (hconn root v).dist_anti hle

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
variable {A B : Type*} [Fintype A]

/-- Push a nonnegative mass along an actual finite map. -/
def pushMass (f : A → B) (weight : A → ℝ) (b : B) : ℝ :=
  ∑ a : A, if f a = b then weight a else 0

lemma pushMass_nonneg (f : A → B) (weight : A → ℝ) (hw : ∀ a, 0 ≤ weight a) :
    ∀ b, 0 ≤ pushMass f weight b := by
  classical
  intro b
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact hw a
  · exact le_rfl

lemma pushMass_total [Fintype B] (f : A → B) (weight : A → ℝ) :
    ∑ b : B, pushMass f weight b = ∑ a : A, weight a := by
  classical
  unfold pushMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [eq_comm]

lemma pushMass_sum (f : A → B) (weight : A → ℝ) (C : Finset B) :
    ∑ b ∈ C, pushMass f weight b =
      ∑ a ∈ Finset.univ.filter (fun a => f a ∈ C), weight a := by
  classical
  unfold pushMass
  rw [Finset.sum_comm,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  simp [eq_comm]

/-- If the image of a set lies in one dual component, its primal mass is
bounded by that component's pushed-forward mass, with no injectivity of
the assignment assumed or needed. -/
theorem mass_le_pushMass (f : A → B) (weight : A → ℝ) (hw : ∀ a, 0 ≤ weight a)
    (U : Finset A) (C : Finset B) (hUC : ∀ a ∈ U, f a ∈ C) :
    ∑ a ∈ U, weight a ≤ ∑ b ∈ C, pushMass f weight b := by
  classical
  rw [pushMass_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hUC a ha⟩
  · exact fun a _ _ => hw a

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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r q p
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]

/-- Literal voltage data for a regular cover of the indexed cell target.
`offset` is the position of a side's initial vertex relative to its cell lift.
These are local edge equations, not a chain-vanishing assumption. -/
structure WalkCellCover (T : WalkCellTarget S C W L V A) (G : Type q) [Group G] where
  voltage : L → G
  voltage_rev : ∀ l, voltage (T.rev l) = (voltage l)⁻¹
  offset : S → G
  offset_opposite : ∀ s, offset (T.opposite s) = offset s * voltage (T.label s)
  free_back : ∀ s t, T.free (T.kind s) = true → T.kind s = T.kind t →
    T.back s = T.back t → offset (T.opposite s) = offset (T.opposite t)

namespace WalkCellCover
variable {T : WalkCellTarget S C W L V A} {G : Type q} [Group G]
  (H : WalkCellCover T G) {B : Type p} [AddCommMonoid B]

lemma offset_opposite_opposite (s : S) : H.offset (T.opposite (T.opposite s)) = H.offset s := by
  rw [H.offset_opposite,H.offset_opposite,T.opposite_label,H.voltage_rev,mul_inv_cancel_right]

def target (weight : G → S → B)
    (hw : ∀ g s, T.free (T.kind s) = true → weight g s + weight g (T.opposite s) = 0) :
    WalkCellTarget (G × S) (G × C) (G × W) (G × L) (G × V) B where
  kind s := (s.1,T.kind s.2)
  free c := T.free c.2
  front s := (s.1 * H.offset s.2,T.front s.2)
  back s := (s.1 * H.offset (T.opposite s.2),T.back s.2)
  vertex x := (x.1,T.vertex x.2)
  label s := (s.1 * H.offset s.2,T.label s.2)
  start l := (l.1,T.start l.2)
  rev l := (l.1 * H.voltage l.2,T.rev l.2)
  rev_rev := by intro l; ext <;> simp [T.rev_rev,H.voltage_rev]
  front_label := by intro s; exact Prod.ext rfl (T.front_label s.2)
  back_label := by
    intro s; apply Prod.ext
    · exact (mul_assoc _ _ _).trans (congrArg (s.1 * ·) (H.offset_opposite s.2).symm)
    · exact T.back_label s.2
  opposite s := (s.1,T.opposite s.2)
  opposite_kind := by intro s; exact Prod.ext rfl (T.opposite_kind s.2)
  opposite_front := by intro s; exact Prod.ext rfl (T.opposite_front s.2)
  opposite_back := by
    intro s; exact Prod.ext (congrArg (s.1 * ·) (H.offset_opposite_opposite s.2)) (T.opposite_back s.2)
  opposite_label := by
    intro s; apply Prod.ext
    · exact (congrArg (s.1 * ·) (H.offset_opposite s.2)).trans (mul_assoc _ _ _).symm
    · exact T.opposite_label s.2
  loopless := by intro s hs he; exact T.loopless s.2 hs (congrArg Prod.snd he)
  simple := by
    intro s t hs hk hf hb
    exact Prod.ext (congrArg (fun q : G × C => q.1) hk)
      (T.simple s.2 t.2 hs (congrArg Prod.snd hk) (congrArg Prod.snd hf) (congrArg Prod.snd hb))
  weight s := weight s.1 s.2
  opposite_weight := by intro s hs; exact hw s.1 s.2 hs

variable (weight : G → S → B)
  (hw : ∀ g s, T.free (T.kind s) = true → weight g s + weight g (T.opposite s) = 0)

def frozenTarget (F : FrozenTarget T)
    (hw' : ∀ g s, weight g s + weight g (T.opposite s) = 0) :
    FrozenTarget (H.target weight hw) where
  next := Equiv.prodCongr (Equiv.refl G) F.next
  reverse := Equiv.prodCongr (Equiv.refl G) F.reverse
  reverse_eq := by intro s; exact Prod.ext rfl (F.reverse_eq s.2)
  reverse_sq := by
    apply Equiv.ext; intro s
    change (s.1,F.reverse (F.reverse s.2)) = (s.1,s.2)
    apply Prod.ext
    · rfl
    · exact Equiv.congr_fun F.reverse_sq s.2
  reverse_next := by intro s; exact Prod.ext rfl (F.reverse_next s.2)
  opposite_cycle := by
    intro s hh
    apply F.opposite_cycle s.2
    exact semiconj_perm_sameCycle (j := (Prod.snd : G × S → S)) (fun _ => rfl) hh
  opposite_weight := by
    intro s
    change weight s.1 s.2 + weight s.1 (F.reverse s.2) = 0
    rw [F.reverse_eq]; exact hw' s.1 s.2

variable (P : WalkPicture.{u} (H.target weight hw))

/-- Forget deck coordinates but not a single dart or face. -/
def forget : WalkPicture.{u} T where
  Dart := P.Dart
  pairing := P.pairing
  index x := (P.index x).2
  closed := by intro x; exact congrArg Prod.snd (P.closed x)
  kind := by intro x; exact congrArg Prod.snd (P.kind x)
  paired := by intro x; exact congrArg Prod.snd (P.paired x)
  genusZero := P.genusZero

lemma deck_face {a b : P.Dart} (hab : P.pairing.face.SameCycle a b) :
    (P.index a).1 = (P.index b).1 :=
  congrArg (fun q : G × C => q.1) (PictureMap.kind_cycle P.kind hab)

lemma forget_simple (hs : P.Simple) : (H.forget weight hw P).Simple := by
  intro a b ha hab he
  apply hs a b ha hab
  apply Prod.ext
  · change (P.index a).1 * H.offset (T.opposite (P.index a).2) =
      (P.index b).1 * H.offset (T.opposite (P.index b).2)
    rw [H.deck_face weight hw P hab]
    congr 1
    exact H.free_back _ _ ha (PictureMap.kind_cycle (H.forget weight hw P).kind hab) he
  · exact he

lemma forget_noBigon (hs : P.NoBigon) : (H.forget weight hw P).NoBigon := hs

lemma forget_fullyReduced (hs : P.FullyReduced) : (H.forget weight hw P).FullyReduced := by
  intro a he
  apply hs a
  apply Prod.ext
  · have hp := congrArg Prod.fst (P.paired a)
    change (P.index (P.pairing.edge a)).1 * H.offset (P.index (P.pairing.edge a)).2 =
      ((P.index a).1 * H.offset (P.index a).2) * H.voltage (T.label (P.index a).2) at hp
    change (P.index (P.pairing.edge a)).2 = T.opposite (P.index a).2 at he
    rw [he,H.offset_opposite,mul_assoc] at hp
    exact mul_right_cancel hp
  · exact he

lemma forget_radialInjective (apex : V → Bool)
    (hs : P.RadialInjective (apex ∘ Prod.snd)) :
    (H.forget weight hw P).RadialInjective apex := by
  intro a b ha hab he
  apply hs a b ha hab
  apply Prod.ext
  · have hv := sameCycle_le_of_apply
      (s := Setoid.ker (fun x : P.Dart => (H.target weight hw).start ((H.target weight hw).label (P.index x))))
      (fun x => (P.respects.1 x).symm) hab
    exact congrArg (fun q : G × V => q.1) hv
  · exact he

lemma forget_frozenMapped (F : FrozenTarget T)
    (hw' : ∀ g s, weight g s + weight g (T.opposite s) = 0)
    (hm : P.FrozenMapped (H.frozenTarget weight hw F hw')) :
    (H.forget weight hw P).FrozenMapped F := by
  constructor
  · intro x; exact congrArg Prod.snd (hm.commute x)
  · intro x y hxy he
    apply hm.injective hxy
    apply Prod.ext
    · exact H.deck_face weight hw P (semiconj_perm_sameCycle (j := (Subtype.val : P.FrozenDart → P.Dart)) (fun _ => rfl) hxy)
    · exact he

end WalkCellCover
end HyperbolicObstruction.PictureSwitch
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkPicture
variable {T : WalkCellTarget S C W L V A} (P : WalkPicture.{u} T)

/-- A protected indexed side has no oppositely indexed side anywhere in the
input. A single oriented exterior polygon satisfies this condition literally. -/
def Unopposed (keep : S → Prop) : Prop :=
  ∀ x y : P.Dart, keep (P.index x) → P.index y ≠ T.opposite (P.index x)

structure Preserves (keep : S → Prop) (Q : WalkPicture.{u} T) extends P.Survives Q where
  complete : ∀ x, keep (P.index x) → ∃ y, toSurvives.map y = x

variable {P}
def Preserves.trans {Q R : WalkPicture.{u} T} {keep : S → Prop}
    (hPQ : P.Preserves keep Q) (hQR : Q.Preserves keep R) : P.Preserves keep R := by
  refine ⟨Survives.trans P hPQ.toSurvives hQR.toSurvives,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := hPQ.complete x hx
  obtain ⟨z,hz⟩ := hQR.complete y (by rw [hPQ.index,hy]; exact hx)
  exact ⟨z,by change hPQ.map (hQR.map z) = x; rw [hz,hy]⟩

lemma Survives.unopposed {Q : WalkPicture.{u} T} {keep : S → Prop}
    (hPQ : P.Survives Q) (h : P.Unopposed keep) : Q.Unopposed keep := by
  intro x y hx hy
  apply h (hPQ.map x) (hPQ.map y)
  · rwa [← hPQ.index]
  · rw [← hPQ.index,← hPQ.index]
    exact hy

variable (P)
lemma cancel_frozen_protected (B : FrozenTarget T) (hm : P.FrozenMapped B)
    (keep : S → Prop) (hu : P.Unopposed keep)
    (a : P.Dart) (ha : T.free (T.kind (P.index a)) = false)
    (hop : P.index (P.pairing.edge a) = T.opposite (P.index a)) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Preserves keep Q) ∧ Q.FrozenMapped B ∧
      Fintype.card Q.Dart < Fintype.card P.Dart ∧ Q.chain = P.chain := by
  let a' : P.FrozenDart := ⟨a,ha⟩
  let I := {x : P.FrozenDart // P.frozenFace.SameCycle a' x}
  obtain ⟨q,v,hF,hv,hmap⟩ := P.frozen_opposite_faces B hm a (P.pairing.edge a) ha hop
  let i₀ : I := ⟨a',SameCycle.rfl⟩
  obtain ⟨R,hRG,hRM,hRF,hRC,hRW,hRchain⟩ := P.pairing.cancel_mapped_dipole hF i₀ hv.symm
    P.respects P.genusZero T.rev_rev
    (fun i => by change T.label (P.index (v i)) = _; rw [hmap,T.opposite_label]; rfl)
    (fun _ : P.Dart => (0 : ℤ)) (fun _ => rfl) (by simp)
  let Q : WalkPicture.{u} T := {
    Dart := {x : P.Dart // ¬ PictureMap.InDipole (fun y : I => y.val.val) v x}
    pairing := R
    index := P.index ∘ Subtype.val
    closed := by
      intro x
      change T.front (P.index (R.face x).val) = T.back (P.index x.val)
      rw [hRF]
      exact P.closed x.val
    kind := by
      intro x
      change T.kind (P.index (R.face x).val) = T.kind (P.index x.val)
      rw [hRF]
      exact P.kind x.val
    paired := hRM.2
    genusZero := hRG }
  have hret : P.Preserves keep Q := {
    map := Subtype.val
    injective := Subtype.val_injective
    index := fun _ => rfl
    face := fun x _ => hRF x
    complete := by
      intro x hx
      refine ⟨⟨x,?_⟩,rfl⟩
      rintro (⟨i,hi⟩ | ⟨i,hi⟩)
      · subst x
        exact hu i.val.val (v i) hx (hmap i)
      · subst x
        apply hu (v i) i.val.val hx
        rw [hmap,← B.reverse_eq,← B.reverse_eq]
        have h := congrArg (fun p : Perm S => p (P.index i.val.val)) B.reverse_sq
        exact h.symm }
  refine ⟨Q,⟨hret⟩,hret.toSurvives.frozenMapped P B hm,?_,?_⟩
  · exact Fintype.card_subtype_lt (x := a) (by
      intro hh
      exact hh (Or.inl ⟨i₀,rfl⟩))
  · change (∑ x : {x : P.Dart // ¬ PictureMap.InDipole (fun y : I => y.val.val) v x},
        T.weight (P.index x.val)) = ∑ x : P.Dart, T.weight (P.index x)
    apply PictureMap.sum_not_inDipole hF (T.weight ∘ P.index)
    intro i
    change T.weight (P.index i.val.val) + T.weight (P.index (v i)) = 0
    rw [hmap,← B.reverse_eq]
    exact B.opposite_weight _

/-- Relative mixed normal form. Every protected frozen side, with its exact
cyclic successor and index, survives. In particular the operation does not
turn an exterior null-word into a fictitious target relator. -/
theorem normalize_protected (B : FrozenTarget T) (hm : P.FrozenMapped B)
    (keep : S → Prop) (hk : ∀ s, keep s → T.free (T.kind s) = false)
    (hu : P.Unopposed keep) (apex : V → Bool)
    (hr : ∀ s, apex (T.start (T.label s)) = true →
      apex (T.start (T.rev (T.label s))) = false) :
    ∃ Q : WalkPicture.{u} T, Nonempty (P.Preserves keep Q) ∧ Q.FrozenMapped B ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective apex ∧
      Q.chain = P.chain := by
  have produce : ∀ n, ∀ P : WalkPicture.{u} T, Fintype.card P.Dart = n →
      P.FrozenMapped B → P.Unopposed keep →
      ∃ Q : WalkPicture.{u} T, Nonempty (P.Preserves keep Q) ∧ Q.FrozenMapped B ∧
        Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective apex ∧
        Q.chain = P.chain := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hn hm hu
      obtain ⟨P',⟨hret⟩,hs,hnb,hred,hrad,hc⟩ := P.normalize_radial apex hr
      let hsur : P.Preserves keep P' :=
        ⟨hret.survives,fun x hx => hret.complete x (hk _ hx)⟩
      have hm' := hsur.toSurvives.frozenMapped P B hm
      have hu' := hsur.toSurvives.unopposed hu
      by_cases hf : P'.FullyReduced
      · exact ⟨P',⟨hsur⟩,hm',hs,hnb,hf,hrad,hc⟩
      · obtain ⟨a,ha⟩ := not_forall.mp hf
        have hop : P'.index (P'.pairing.edge a) = T.opposite (P'.index a) := not_not.mp ha
        have hfree : T.free (T.kind (P'.index a)) = false := by
          cases hb : T.free (T.kind (P'.index a)) with
          | false => rfl
          | true => exact False.elim (hred a hb hop)
        obtain ⟨P₀,⟨hcan⟩,hm₀,hsmall,hchain⟩ := P'.cancel_frozen_protected B hm' keep hu' a hfree hop
        have hsmall' : Fintype.card P₀.Dart < n := by
          apply lt_of_lt_of_le hsmall
          rw [← hn]
          exact Fintype.card_le_of_injective _ hret.injective
        obtain ⟨Q,⟨hq⟩,hqm,hqs,hqb,hqr,hqd,hqc⟩ :=
          ih _ hsmall' P₀ rfl hm₀ (hcan.toSurvives.unopposed hu')
        exact ⟨Q,⟨hsur.trans (hcan.trans hq)⟩,hqm,hqs,hqb,hqr,hqd,hqc.trans (hchain.trans hc)⟩
  exact produce (Fintype.card P.Dart) P rfl hm hu

end WalkPicture
end HyperbolicObstruction.PictureSwitch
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A]
namespace WalkCellTarget
variable (T : WalkCellTarget S C W L V A)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → L)
  (closed : ∀ i, T.start (word (finRotate ell i)) = T.start (T.rev (word i)))

/-- The outside word is an arbitrary closed edge path, not an attaching word
of a cell of the target. Its second orientation is solely bookkeeping. -/
def exteriorBoundary : PolygonTarget.Boundary Unit L V where
  size := fun _ => ell
  positive := fun _ => hell
  label := fun _ => word
  start := T.start
  rev := T.rev
  inv := T.rev_rev
  closed := fun _ => closed

abbrev ExteriorSide := (T.exteriorBoundary ell hell word closed).Side

/-- Enlarge the indexing types by one protected exterior polygon. Only the
original target's free cone-walk cells may be split. All added side weights
are zero, so the chain is exactly the interior cellular chain. -/
def withExterior : WalkCellTarget (S ⊕ T.ExteriorSide ell hell word closed)
    (C ⊕ Unit) (W ⊕ V) L V A where
  kind := Sum.elim (Sum.inl ∘ T.kind) (fun _ => .inr ())
  free := Sum.elim T.free (fun _ => false)
  front := Sum.elim (Sum.inl ∘ T.front)
    (fun s => .inr (T.start ((T.exteriorBoundary ell hell word closed).sideLabel s)))
  back := Sum.elim (Sum.inl ∘ T.back)
    (fun s => .inr (T.start (T.rev ((T.exteriorBoundary ell hell word closed).sideLabel s))))
  vertex := Sum.elim T.vertex id
  label := Sum.elim T.label (T.exteriorBoundary ell hell word closed).sideLabel
  start := T.start
  rev := T.rev
  rev_rev := T.rev_rev
  front_label := by rintro (s | s); exact T.front_label s; rfl
  back_label := by rintro (s | s); exact T.back_label s; rfl
  opposite := Sum.map T.opposite (T.exteriorBoundary ell hell word closed).opposite
  opposite_kind := by rintro (s | s); exact congrArg Sum.inl (T.opposite_kind s); rfl
  opposite_front := by
    rintro (s | s)
    · exact congrArg Sum.inl (T.opposite_front s)
    · exact congrArg Sum.inr (congrArg T.start ((T.exteriorBoundary ell hell word closed).edge_opposite s))
  opposite_back := by
    rintro (s | s)
    · exact congrArg Sum.inl (T.opposite_back s)
    · dsimp only [Sum.map_inr,Sum.elim_inr]
      rw [(T.exteriorBoundary ell hell word closed).edge_opposite]
      exact congrArg Sum.inr (congrArg T.start (T.rev_rev _))
  opposite_label := by
    rintro (s | s)
    · exact T.opposite_label s
    · exact (T.exteriorBoundary ell hell word closed).edge_opposite s
  loopless := by
    rintro (s | s) h
    · exact Sum.inl_injective.ne (T.loopless s h)
    · cases h
  simple := by
    rintro (s | s) (t | t) h hk hf hb
    · exact congrArg Sum.inl (T.simple s t h (Sum.inl.inj hk) (Sum.inl.inj hf) (Sum.inl.inj hb))
    · cases hk
    · cases h
    · cases h
  weight := Sum.elim T.weight (fun _ => 0)
  opposite_weight := by
    rintro (s | s) h
    · exact T.opposite_weight s h
    · cases h

variable (B : FrozenTarget T)
def exteriorFrozen : FrozenTarget (T.withExterior ell hell word closed) where
  next := Equiv.sumCongr B.next (T.exteriorBoundary ell hell word closed).next
  reverse := Equiv.sumCongr B.reverse (T.exteriorBoundary ell hell word closed).opposite
  reverse_eq := by rintro (s | s); exact congrArg Sum.inl (B.reverse_eq s); rfl
  reverse_sq := by
    apply Equiv.ext
    rintro (s | s)
    · have h := congrArg (fun p : Perm S => p s) B.reverse_sq
      exact congrArg Sum.inl h
    · have h := congrArg (fun p : Perm (T.ExteriorSide ell hell word closed) => p s)
        (T.exteriorBoundary ell hell word closed).opposite_sq
      exact congrArg Sum.inr h
  reverse_next := by
    rintro (s | s)
    · exact congrArg Sum.inl (B.reverse_next s)
    · exact congrArg Sum.inr ((T.exteriorBoundary ell hell word closed).reverse_next s)
  opposite_cycle := by
    let F : S ⊕ T.ExteriorSide ell hell word closed → Quotient (SameCycle.setoid B.next) ⊕ Bool :=
      Sum.elim (Sum.inl ∘ Quotient.mk _) (fun s => .inr s.2.1)
    have hf : ∀ s, F ((Equiv.sumCongr B.next (T.exteriorBoundary ell hell word closed).next) s) = F s := by
      rintro (s | s)
      · exact congrArg Sum.inl (Quotient.sound (SameCycle.rfl (f := B.next) (x := s)).apply_left)
      · rfl
    rintro (s | ⟨a,b,i⟩) h
    · have he := sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Quotient (SameCycle.setoid B.next) ⊕ Bool))) hf h)
      exact B.opposite_cycle s (Quotient.exact (Sum.inl.inj he))
    · have he := sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Quotient (SameCycle.setoid B.next) ⊕ Bool))) hf h)
      cases b <;> cases (Sum.inr.inj he)
  opposite_weight := by
    rintro (s | s)
    · exact B.opposite_weight s
    · exact add_zero _

/-- Protect precisely the added exterior sides. -/
def isExterior : S ⊕ T.ExteriorSide ell hell word closed → Prop := Sum.elim (fun _ => False) (fun _ => True)

lemma exterior_frozen (s) (hs : T.isExterior ell hell word closed s) :
    (T.withExterior ell hell word closed).free ((T.withExterior ell hell word closed).kind s) = false := by
  rcases s with s | s
  · exact False.elim hs
  · rfl

lemma exterior_unopposed (P : WalkPicture.{u} (T.withExterior ell hell word closed))
    (hp : ∀ x s, P.index x = .inr s → s.2.1 = true) :
    P.Unopposed (T.isExterior ell hell word closed) := by
  intro x y hx he
  cases hxi : P.index x with
  | inl s => rw [hxi] at hx; exact hx
  | inr s =>
    have hs := hp x s hxi
    rw [hxi] at he
    change P.index y = .inr ((T.exteriorBoundary ell hell word closed).opposite s) at he
    have ht := hp y _ he
    change (!s.2.1) = true at ht
    rw [hs] at ht
    cases ht

/-- Normalization with the literal outside word preserved side-for-side. -/
theorem normalize_exterior (P : WalkPicture.{u} (T.withExterior ell hell word closed))
    (hm : P.FrozenMapped (T.exteriorFrozen ell hell word closed B))
    (hp : ∀ x s, P.index x = .inr s → s.2.1 = true)
    (apex : V → Bool)
    (hr : ∀ l, apex (T.start l) = true → apex (T.start (T.rev l)) = false) :
    ∃ Q : WalkPicture.{u} (T.withExterior ell hell word closed),
      Nonempty (P.Preserves (T.isExterior ell hell word closed) Q) ∧
      Q.FrozenMapped (T.exteriorFrozen ell hell word closed B) ∧
      Q.Simple ∧ Q.NoBigon ∧ Q.FullyReduced ∧ Q.RadialInjective apex ∧
      Q.chain = P.chain := by
  exact P.normalize_protected _ hm _ (T.exterior_frozen ell hell word closed)
    (T.exterior_unopposed ell hell word closed P hp) apex (fun s => hr _)

end WalkCellTarget
end HyperbolicObstruction.PictureSwitch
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {S L V B : Type*} [DecidableEq S] [AddCommMonoid B]
namespace CellTarget
variable (T : CellTarget S L V B)

omit [DecidableEq S] in
lemma opposite_inv_next (s : S) : T.opposite (T.next⁻¹ s) = T.next (T.opposite s) := by
  have h := semiconj_perm_inv T.reverse_next s
  simpa only [inv_inv] using h

lemma reverse_boundary {xs : List S} (h : IsBoundary T.next xs) :
    IsBoundary T.next (xs.reverse.map T.opposite) := by
  have hrev : IsBoundary T.next⁻¹ xs.reverse := by
    refine ⟨by simpa using h.nodup,?_⟩
    intro x hx
    rw [List.formPerm_reverse]
    have hx' : x ∈ xs := List.mem_reverse.mp hx
    have hy : xs.formPerm⁻¹ x ∈ xs := by
      apply List.mem_of_formPerm_apply_mem
      simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hx'
    apply T.next.injective
    rw [Perm.inv_def,Equiv.apply_symm_apply,h.turn _ hy,Perm.inv_def,Equiv.apply_symm_apply]
  exact hrev.map T.opposite T.opposite.injective T.opposite_inv_next

omit [DecidableEq S] in
lemma reverse_boundary_labels {xs : List S} :
    (xs.reverse.map T.opposite).map T.edge = (xs.map (T.rev ∘ T.edge)).reverse := by
  simp only [List.map_map,List.map_reverse,Function.comp_def,T.edge_opposite]

end CellTarget
end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A S V B : Type*} [DecidableEq S] [AddCommMonoid B]
variable (T : CellTarget S (A × Bool) V B) (hinv : T.rev = invLetter)
variable {R : Set (Word A)} {w : Word A}
include hinv
namespace WordPicture
variable (P : WordPicture R w)



end WordPicture


end HyperbolicObstruction.WordPictures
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
namespace HyperbolicObstruction.WordPictures
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A S V B K : Type*} [DecidableEq S] [AddCommMonoid B]
variable (T : CellTarget S (A × Bool) V B) (hinv : T.rev = invLetter)
variable {R : Set (Word A)} {w : Word A}
include hinv
namespace WordPicture
variable (P : WordPicture R w)

/-- Coherent indexing retains a distinguished face tag. In particular the
outside can only map to the positive exterior polygon; no opposite exterior
face or extra exterior face is silently introduced. -/
theorem cellular_index_tag (tag : S → K) (inside outside : K)
    (hR : ∀ r ∈ R, ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = r ∧
      (∀ y ∈ ys, tag y = inside ∧ tag (T.opposite y) = inside))
    (hw : ∃ ys : List S, IsBoundary T.next ys ∧ ys.map T.edge = w ∧
      (∀ y ∈ ys, tag y = outside)) :
    ∃ j : P.Dart → S, IndexedFaceMap P.pairing.face T.next j ∧
      (∀ x, T.edge (j x) = P.label x) ∧
      ∀ x, tag (j x) = if x ∈ P.outside then outside else inside := by
  let lab : P.Dart → K × (A × Bool) :=
    fun x => (if x ∈ P.outside then outside else inside, P.label x)
  let edge : S → K × (A × Bool) := fun s => (tag s,T.edge s)
  have hex : ∀ x : P.Dart, ∃ xs : List P.Dart, ∃ ys : List S,
      IsBoundary P.pairing.face xs ∧ x ∈ xs ∧ IsBoundary T.next ys ∧
        xs.map lab = ys.map edge := by
    intro x
    by_cases hx : x ∈ P.outside
    · obtain ⟨ys,hy,hyw,hyt⟩ := hw
      refine ⟨P.outside,ys,P.boundary,hx,hy,?_⟩
      have he1 : P.outside.map lab = P.outside.map (fun x => (outside,P.label x)) := by
        apply List.map_congr_left
        intro z hz
        simp only [lab,if_pos hz]
      have he2 : ys.map edge = ys.map (fun y => (outside,T.edge y)) := by
        apply List.map_congr_left
        intro z hz
        simp only [edge,hyt z hz]
      rw [he1,he2]
      change P.outside.map ((fun l => (outside,l)) ∘ P.label) =
        ys.map ((fun l => (outside,l)) ∘ T.edge)
      rw [← List.map_map,← List.map_map,P.word,hyw]
    · obtain ⟨xs,hxs,hxm,hr⟩ := P.interior x hx
      have hout : ∀ z ∈ xs, z ∉ P.outside := by
        intro z hz hzo
        exact hx (P.boundary.mem_of_sameCycle hzo (hxs.sameCycle hz hxm))
      have he1 : xs.map lab = xs.map (fun x => (inside,P.label x)) := by
        apply List.map_congr_left
        intro z hz
        simp only [lab,if_neg (hout z hz)]
      have present : ∀ ys : List S, IsBoundary T.next ys →
          ys.map T.edge = xs.map P.label → (∀ y ∈ ys, tag y = inside) →
          ∃ xs' ys', IsBoundary P.pairing.face xs' ∧ x ∈ xs' ∧ IsBoundary T.next ys' ∧
            xs'.map lab = ys'.map edge := by
        intro ys hys he htag
        refine ⟨xs,ys,hxs,hxm,hys,?_⟩
        have he2 : ys.map edge = ys.map (fun y => (inside,T.edge y)) := by
          apply List.map_congr_left
          intro z hz
          simp only [edge,htag z hz]
        rw [he1,he2]
        change xs.map ((fun l => (inside,l)) ∘ P.label) =
          ys.map ((fun l => (inside,l)) ∘ T.edge)
        rw [← List.map_map,← List.map_map,he]
      rcases hr with hr | hr
      · obtain ⟨ys,hys,hy,ht⟩ := hR _ hr
        exact present ys hys hy (fun y hy => (ht y hy).1)
      · obtain ⟨ys,hys,hy,ht⟩ := hR _ hr
        apply present (ys.reverse.map T.opposite) (T.reverse_boundary hys)
        · rw [T.reverse_boundary_labels,hinv]
          have he : (ys.map (invLetter ∘ T.edge)).reverse = FreeGroup.invRev (ys.map T.edge) := by
            simp only [FreeGroup.invRev,List.map_map,invLetter,Function.comp_def]
          rw [he,hy,FreeGroup.invRev_invRev]
        · intro y hy
          obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
          exact (ht z (List.mem_reverse.mp hz)).2
  obtain ⟨j,hj,hl⟩ := indexedFaceMap_exists _ _ lab edge hex
  exact ⟨j,hj,(fun x => congrArg Prod.snd (hl x)),(fun x => congrArg Prod.fst (hl x))⟩

end WordPicture
end HyperbolicObstruction.WordPictures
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
namespace HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
open HyperbolicObstruction.PictureSwitch HyperbolicObstruction.WordPictures Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C A V M : Type*} [AddCommGroup M]
variable (B : PolygonTarget.Boundary C (A × Bool) V)
variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → A × Bool)
  (closed : ∀ i, B.start (word (finRotate ell i)) = B.start (B.rev (word i)))
variable (weight : C → M) (apex : V → Bool)
  (radial : ∀ l, apex (B.start l) = true → apex (B.start (B.rev l)) = false)

abbrev outsideTarget := (B.withOutside ell hell word closed).target
  (Sum.elim weight (fun _ => 0)) apex radial

/-- Every nonempty literal null word produces an actual mapped genus-zero
cell picture with ONE distinguished exterior boundary. Every other face maps
with its own indexed enumeration to a genuine attaching polygon, in either
orientation. The exterior has positive orientation and coefficient zero. -/
theorem nullWord_picture (hinv : B.rev = invLetter)
    (h : PresentedGroup.mk (FreeGroup.mk '' Set.range B.attachingWord)
      (FreeGroup.mk (List.ofFn word)) = 1) :
    ∃ (Q : CellPicture.{0} (B.outsideTarget ell hell word closed weight apex radial))
      (xs : List Q.Dart), IsBoundary Q.pairing.face xs ∧
      xs.map ((B.outsideTarget ell hell word closed weight apex radial).edge ∘ Q.index) = List.ofFn word ∧
      ∀ x, B.outsideTag ell hell word closed (Q.index x) =
        if x ∈ xs then some true else none := by
  let : DecidableEq (C ⊕ Unit) := Classical.decEq _
  let T := B.outsideTarget ell hell word closed weight apex radial
  have ht : T.rev = invLetter := hinv
  obtain ⟨P⟩ := literal_picture_existence (List.ofFn word) h
  have hR : ∀ r ∈ Set.range B.attachingWord,
      ∃ ys : List (B.withOutside ell hell word closed).Side,
        IsBoundary T.next ys ∧ ys.map T.edge = r ∧
        (∀ y ∈ ys, B.outsideTag ell hell word closed y = none ∧
          B.outsideTag ell hell word closed (T.opposite y) = none) := by
    rintro r ⟨c,rfl⟩
    refine ⟨(B.withOutside ell hell word closed).positiveSides (.inl c),
      (B.withOutside ell hell word closed).positiveSides_boundary _,?_,?_⟩
    · exact (B.withOutside ell hell word closed).positiveSides_label _
    · exact B.positive_inside_tag ell hell word closed c
  have hw : ∃ ys : List (B.withOutside ell hell word closed).Side,
      IsBoundary T.next ys ∧ ys.map T.edge = List.ofFn word ∧
      (∀ y ∈ ys, B.outsideTag ell hell word closed y = some true) := by
    refine ⟨(B.withOutside ell hell word closed).positiveSides (.inr ()),
      (B.withOutside ell hell word closed).positiveSides_boundary _,?_,?_⟩
    · exact (B.withOutside ell hell word closed).positiveSides_label _
    · exact B.positive_outside_tag ell hell word closed
  obtain ⟨j,hj,hl,hmark⟩ := P.cellular_index_tag T ht
    (B.outsideTag ell hell word closed) none (some true) hR hw
  let Q : CellPicture T := {
    Dart := P.Dart
    pairing := P.pairing
    index := j
    mapped := hj
    respects := T.respects_of_edge P.pairing j hj (by
      intro x
      rw [hl,hl,ht]
      exact P.paired x)
    genusZero := P.genusZero }
  refine ⟨Q,P.outside,P.boundary,?_,hmark⟩
  have he : T.edge ∘ j = P.label := funext hl
  exact (congrArg (List.map · P.outside) he).trans P.word

end HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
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
namespace HyperbolicObstruction.WordPictures
variable {A B : Type*}
variable (c : A × Bool → Word B) (hc : ∀ e, c (e.1,!e.2) = FreeGroup.invRev (c e))

include hc

lemma substitute_reverse (z : Word A) :
    (FreeGroup.invRev z).flatMap c = FreeGroup.invRev (z.flatMap c) := by
  induction z with
  | nil => rfl
  | cons e z ih =>
    rw [FreeGroup.invRev_cons,List.flatMap_append,ih,List.flatMap_cons,FreeGroup.invRev_append]
    congr 1
    change c (e.1,!e.2) ++ [] = FreeGroup.invRev (c e)
    simpa only [List.append_nil] using hc e

lemma substitute_free_step {z t : Word A} (h : FreeGroup.Red.Step z t) :
    FreeGroup.mk (z.flatMap c) = FreeGroup.mk (t.flatMap c) := by
  cases h with
  | @not l r x b =>
    simp only [List.flatMap_append,List.flatMap_cons]
    rw [hc (x,b)]
    simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
    group

namespace Move
variable {R : Set (Word A)} {S : Set (Word B)} {C k : ℕ}
variable (hR : ∀ z ∈ R, ∃ a ≤ C, Homotopy S (z.flatMap c) [] a)
include hR

lemma substitute {z t : Word A} (h : Move R z t k) :
    ∃ a ≤ C * k, Homotopy S (z.flatMap c) (t.flatMap c) a := by
  cases h with
  | free h => exact ⟨0,by simp,Homotopy.free (substitute_free_step c hc h)⟩
  | face l r z hz =>
    obtain ⟨a,ha,hh⟩ := hR z hz
    refine ⟨a,by simpa using ha,?_⟩
    simpa only [List.flatMap_append,List.append_nil] using hh.contextual (l.flatMap c) (r.flatMap c)
  | reverseFace l r z hz =>
    obtain ⟨a,ha,hh⟩ := hR z hz
    refine ⟨a,by simpa using ha,?_⟩
    simpa only [List.flatMap_append,substitute_reverse c hc,FreeGroup.invRev_empty,List.append_nil] using
      hh.reverse.contextual (l.flatMap c) (r.flatMap c)
end Move

namespace Homotopy
variable {R : Set (Word A)} {S : Set (Word B)} {C k : ℕ}
variable (hR : ∀ z ∈ R, ∃ a ≤ C, Homotopy S (z.flatMap c) [] a)
include hR

/-- Quantitative substitution of proved literal relator disks. All contexts,
free folds, reverse relators and intermediate words are retained. -/
theorem substitute {z t : Word A} (h : Homotopy R z t k) :
    ∃ a ≤ C * k, Homotopy S (z.flatMap c) (t.flatMap c) a := by
  induction h with
  | refl => exact ⟨0,by simp,Homotopy.refl _⟩
  | move h => exact h.substitute c hc hR
  | symm h ih => obtain ⟨a,ha,hh⟩ := ih; exact ⟨a,ha,hh.symm⟩
  | trans h h' ih ih' =>
    obtain ⟨a,ha,hh⟩ := ih
    obtain ⟨b,hb,hh'⟩ := ih'
    exact ⟨a+b,by rw [Nat.mul_add]; exact Nat.add_le_add ha hb,hh.trans hh'⟩
end Homotopy
end HyperbolicObstruction.WordPictures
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

/-- A literal boundary can be pulled back through an injective survival map,
provided every one of its sides survives and its successor is retained. -/
lemma IsBoundary.pullback_surviving {D E : Type*} [DecidableEq D] [DecidableEq E]
    {p : Perm D} {q : Perm E} {xs : List D} (h : IsBoundary p xs)
    (j : E → D) (hj : Function.Injective j)
    (hcomplete : ∀ x ∈ xs, ∃ y, j y = x)
    (hface : ∀ y, j y ∈ xs → j (q y) = p (j y)) :
    ∃ ys : List E, IsBoundary q ys ∧ ys.map j = xs := by
  let k : {x : D // x ∈ xs} → E := fun x => Classical.choose (hcomplete x.val x.property)
  have hk : ∀ x, j (k x) = x.val := fun x => Classical.choose_spec (hcomplete x.val x.property)
  let ys := xs.attach.map k
  have he : ys.map j = xs := by
    dsimp only [ys]
    rw [List.map_map]
    have hc : j ∘ k = Subtype.val := funext hk
    rw [hc,List.attach_map_subtype_val]
  refine ⟨ys,⟨?_,?_⟩,he⟩
  · exact List.Nodup.of_map j (he ▸ h.nodup)
  · intro y hy
    have hx : j y ∈ xs := he ▸ List.mem_map_of_mem hy
    apply hj
    rw [hface y hx,h.turn _ hx,← he,formPerm_map_apply j hj]

namespace WalkPicture
universe u v w z k t r
variable {S : Type v} {C : Type w} {W : Type z} {L : Type k} {V : Type t}
  {A : Type r} [AddCommMonoid A] {T : WalkCellTarget S C W L V A}
  {P Q : WalkPicture.{u} T} {keep : S → Prop}

/-- Protected-boundary normalization retains the EXACT enumerated word, not
merely its conjugacy class or its image in the presented group. -/
theorem Preserves.boundary (hPQ : P.Preserves keep Q)
    (hk : ∀ s, keep s → T.free (T.kind s) = false)
    (xs : List P.Dart) (hx : IsBoundary P.pairing.face xs)
    (hs : ∀ x, keep (P.index x) ↔ x ∈ xs) :
    ∃ ys : List Q.Dart, IsBoundary Q.pairing.face ys ∧
      ys.map hPQ.map = xs ∧
      ys.map (T.label ∘ Q.index) = xs.map (T.label ∘ P.index) ∧
      ∀ y, keep (Q.index y) ↔ y ∈ ys := by
  obtain ⟨ys,hy,he⟩ := hx.pullback_surviving hPQ.map hPQ.injective
    (fun x hx => hPQ.complete x ((hs x).mpr hx)) (by
      intro y hy
      apply hPQ.face
      rw [hPQ.index]
      exact hk _ ((hs _).mpr hy))
  refine ⟨ys,hy,he,?_,?_⟩
  · rw [← he,List.map_map]
    apply List.map_congr_left
    intro y _
    exact congrArg T.label (hPQ.index y)
  · intro y
    rw [hPQ.index,hs,← he]
    exact List.mem_map_of_injective hPQ.injective

end WalkPicture
end HyperbolicObstruction.PictureSwitch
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

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D S : Type*} [DecidableEq D] [DecidableEq S]

/-- An indexed face map pulls back a complete target polygon to exactly one
source face, without any injectivity assumption on target letter labels. -/
theorem IndexedFaceMap.pullback_boundary {f : Perm D} {t : Perm S} {j : D → S}
    (h : IndexedFaceMap f t j) (a : D) {ys : List S}
    (ht : IsBoundary t ys) (ha : j a ∈ ys) :
    ∃ xs : List D, IsBoundary f xs ∧ a ∈ xs ∧ xs.map j = ys := by
  let p : D → Prop := fun x => f.SameCycle a x
  have hp : ∀ x, p (f x) ↔ p x := by
    intro x
    exact ⟨fun h => h.trans SameCycle.rfl.apply_right.symm,
      fun h => h.trans SameCycle.rfl.apply_right⟩
  let q := f.subtypePerm hp
  let jj : {x // p x} → S := fun x => j x.val
  have hj : Function.Injective jj := by
    intro x y he
    apply Subtype.ext
    exact h.injective (x.property.symm.trans y.property) he
  obtain ⟨zs,hzs,hzm⟩ := ht.pullback_surviving jj hj (by
    intro s hs
    obtain ⟨x,hx,he⟩ := h.orbit_surjective a (ht.sameCycle ha hs)
    exact ⟨⟨x,hx⟩,he⟩) (q := q) (by intro x _; exact h.commute x.val)
  refine ⟨zs.map Subtype.val,?_,?_,?_⟩
  · exact hzs.map Subtype.val Subtype.val_injective (fun _ => rfl)
  · have hm : j a ∈ zs.map jj := hzm.symm ▸ ha
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    have hxa : x.val = a := h.injective x.property.symm he
    exact hxa ▸ List.mem_map_of_mem (f := Subtype.val) hx
  · simpa only [List.map_map,jj,Function.comp_def] using hzm

end HyperbolicObstruction.PictureSwitch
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
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D]
lemma IsBoundary.rotate_append {p : Perm D} {l r : List D}
    (h : IsBoundary p (l++r)) : IsBoundary p (r++l) := by
  simpa only [List.rotate_append_length_eq] using h.rotate l.length

lemma IsBoundary.adjacent_rotate {p : Perm D} {xs : List D} (h : IsBoundary p xs)
    {a b : D} (ha : a ∈ xs) (hab : a ≠ b) (hp : p a = b) :
    ∃ k < xs.length, ∃ z, xs.rotate k = a::b::z := by
  obtain ⟨l,r,he⟩ := List.mem_iff_append.mp ha
  have hb : IsBoundary p ((a::r)++l) := (he ▸ h).rotate_append
  have hlen : r++l ≠ [] := by
    intro hn
    have hc := hb.turn a (by simp)
    rw [List.cons_append,hn,List.formPerm_singleton,one_apply,hp] at hc
    exact hab hc.symm
  obtain ⟨c,z,hz⟩ : ∃ c z, r++l = c::z := List.exists_cons_of_ne_nil hlen
  have hc := hb.turn a (by simp)
  rw [List.cons_append,hz,List.formPerm_apply_head _ _ _ (by simpa only [List.cons_append,hz] using hb.nodup),hp] at hc
  refine ⟨l.length,by simp [he],z,?_⟩
  rw [he,List.rotate_append_length_eq,List.cons_append,hz,hc]

end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures
namespace Homotopy
variable {A : Type*} {R : Set (Word A)} {u v : Word A} {k : ℕ}
/-- Moving the boundary basepoint is area-free for a null word; it is not
asserted that a cyclic shift represents the same free-group element. -/
lemma rotate_null (h : Homotopy R (v++u) [] k) : Homotopy R (u++v) [] k := by
  have hf : FreeGroup.mk (u++v) = FreeGroup.mk (u++(v++u)++FreeGroup.invRev u) := by
    simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
    group
  simpa only [Nat.zero_add] using (Homotopy.free hf).trans (h.conjugate u)
lemma unrotate_null {w : Word A} (i : ℕ) (hi : i ≤ w.length)
    (h : Homotopy R (w.rotate i) [] k) : Homotopy R w [] k := by
  rw [List.rotate_eq_drop_append_take hi] at h
  simpa only [List.take_append_drop] using h.rotate_null
end Homotopy

namespace WordPicture
open HyperbolicObstruction.PictureSwitch
variable {A : Type*} {R : Set (Word A)} {w : Word A}
variable (P : WordPicture R w)

lemma all_outside_rotate (h : ∀ x, x ∈ P.outside) (k : ℕ) :
    ∀ x, x ∈ (P.rotate k).outside := fun x => List.mem_rotate.mpr (h x)

lemma all_outside_fold {l r : List P.Dart} {a b : P.Dart}
    (he : P.outside = l++a::b::r) (hc : P.label a = invLetter (P.label b))
    (h : ∀ x, x ∈ P.outside) : ∀ x, x ∈ (P.foldAt he hc).outside := by
  intro x
  change x ∈ (l++r).attachWith (OffPair a b) _
  apply (List.mem_attachWith _ x).mpr
  have hx := h x.val
  rw [he] at hx
  simp only [List.mem_append,List.mem_cons] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl hx
  · rcases hx with ha | hb | hx
    · exact False.elim (x.property.1 ha)
    · exact False.elim (x.property.2 hb)
    · exact Or.inr hx

end WordPicture
end HyperbolicObstruction.WordPictures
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
namespace HyperbolicObstruction.WordPictures
variable {A : Type*} {R : Set (Word A)}
namespace SymmetricRelator
lemma filling {w : Word A} (h : SymmetricRelator R w) : Homotopy R w [] 1 := by
  rcases h with h | h
  · simpa using Homotopy.move (Move.face [] [] w h)
  · simpa using Homotopy.move (Move.reverseFace [] [] (FreeGroup.invRev w) h)
end SymmetricRelator
namespace Homotopy

/-- The paid step for peeling an actual adjacent relator: its first side is
paired to the first outside side. All other new boundary letters stay literal. -/
lemma peel {a b : A × Bool} {l r : Word A} {n : ℕ}
    (hp : b = invLetter a) (hr : Homotopy R (b::r) [] 1)
    (h : Homotopy R (r++l) [] n) : Homotopy R (a::l) [] (1+n) := by
  have h₁ : Homotopy R (a::l) (a::b::(r++l)) 1 := by
    simpa only [List.singleton_append,List.cons_append,List.nil_append] using
      (hr.contextual [a] l).symm
  have hf : FreeGroup.mk [a,b] = 1 := by
    rw [hp]
    change FreeGroup.mk ([a] ++ FreeGroup.invRev [a]) = 1
    rw [← FreeGroup.mul_mk,← FreeGroup.inv_mk,mul_inv_cancel]
  have h₂ : Homotopy R (a::b::(r++l)) (r++l) 0 := Homotopy.free (by
    change FreeGroup.mk ([a,b]++(r++l)) = _
    rw [← FreeGroup.mul_mk,hf,one_mul])
  simpa only [Nat.add_zero] using (h₁.trans h₂).trans h
end Homotopy
end HyperbolicObstruction.WordPictures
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

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)}

/-- Base case of planar extraction, proved from the combinatorial Euler
definition: a genus-zero picture with no interior darts has a zero-area
word filling. It is NOT postulated as a property of a picture. -/
theorem one_face_filling {w : Word A} (P : WordPicture R w) (hall : ∀ x, x ∈ P.outside) :
    Homotopy R w [] 0 := by
  by_cases he : P.outside = []
  · have hw : w = [] := by rw [← P.word,he]; rfl
    subst w
    exact .refl _
  obtain ⟨x,hx⟩ := P.pairing.single_face_leaf P.genusZero P.boundary hall he
  obtain ⟨i,hi,z,hz⟩ := P.boundary.adjacent_rotate (hall (P.pairing.edge x))
    (P.pairing.edge_ne x) hx
  let Q := P.rotate i
  have hq : Q.outside = []++P.pairing.edge x::x::z := hz
  have hc : Q.label (P.pairing.edge x) = invLetter (Q.label x) := P.paired x
  have H := one_face_filling (w := _) (Q.foldAt hq hc)
    (Q.all_outside_fold hq hc (P.all_outside_rotate hall i))
  have hword : w.rotate i = Q.label (P.pairing.edge x) :: Q.label x :: z.map Q.label :=
    Q.word.symm.trans (congrArg (List.map Q.label) hq)
  have hf : Homotopy R (w.rotate i) (z.map P.label) 0 := by
    rw [hword]
    apply Homotopy.free
    have hh : FreeGroup.mk [Q.label (P.pairing.edge x),Q.label x] = 1 := by
      rw [hc]
      change FreeGroup.mk (FreeGroup.invRev [Q.label x] ++ [Q.label x]) = 1
      rw [← FreeGroup.mul_mk,← FreeGroup.inv_mk,inv_mul_cancel]
    change FreeGroup.mk ([Q.label (P.pairing.edge x),Q.label x] ++ z.map Q.label) = _
    rw [← FreeGroup.mul_mk,hh,one_mul]
    rfl
  have hfill : Homotopy R (w.rotate i) [] 0 := by
    simpa only [List.nil_append,Nat.zero_add] using hf.trans H
  apply Homotopy.unrotate_null i _ hfill
  have heq : P.outside.length = w.length := by simpa using congrArg List.length P.word
  omega
termination_by Fintype.card P.Dart
decreasing_by
  have hc := card_offPair (P.pairing.edge_ne x)
  change Fintype.card {y : P.Dart // OffPair (P.pairing.edge x) x y} < Fintype.card P.Dart
  omega

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
variable (P : WordPicture R w)

/-- Components with no relator face are trees in genus zero even when the
whole picture has unrelated closed components. -/
theorem isolated_outside_filling
    (hclosed : ∀ x ∈ P.outside, P.pairing.edge x ∈ P.outside) :
    Homotopy R w [] 0 := by
  let p : P.Dart → Prop := fun x => x ∈ P.outside
  have hf : ∀ x, p (P.pairing.face x) ↔ p x := by
    intro x
    constructor
    · intro hx
      exact P.boundary.mem_of_sameCycle hx (SameCycle.rfl.apply_right.symm)
    · exact P.boundary.invariant
  have he : ∀ x, p (P.pairing.edge x) ↔ p x := by
    intro x
    constructor
    · intro hx
      simpa only [P.pairing.edge_edge] using hclosed _ hx
    · exact hclosed x
  let Q : WordPicture R w := {
    Dart := {x // p x}
    finite := @Subtype.fintype P.Dart p (fun x => Classical.propDecidable (p x)) P.finite
    pairing := P.pairing.restrict p hf he
    genusZero := P.pairing.restrict_genusZero p P.genusZero hf he
    label := fun x => P.label x.val
    paired := fun x => P.paired x.val
    outside := P.outside.attachWith p (fun _ hx => hx)
    boundary := P.boundary.lift (fun _ hx => hx) _ (fun _ _ => rfl)
    word := by
      rw [List.attachWith_map_val]
      exact P.word
    interior := fun x hx => False.elim (hx ((List.mem_attachWith _ x).mpr x.property)) }
  apply Q.one_face_filling
  intro x
  change x ∈ P.outside.attachWith p (fun _ hx => hx)
  exact (List.mem_attachWith _ x).mpr x.property

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]
namespace IsBoundary

lemma erase_head {f : Perm D} {a : D} {xs : List D} (h : IsBoundary f (a::xs)) :
    IsBoundary (bypass f a) xs := by
  refine ⟨h.nodup.of_cons,?_⟩
  intro x hx
  have ha : x ≠ a := fun he => (List.nodup_cons.mp h.nodup).1 (he ▸ hx)
  rw [← bypass_formPerm_head a xs h.nodup]
  rw [bypass_away _ _ _ ha,bypass_away _ _ _ ha,
    h.turn x (List.mem_cons_of_mem _ hx),h.turn a (by simp)]

lemma erase_at {f : Perm D} {a : D} {l r : List D} (h : IsBoundary f (l++a::r)) :
    IsBoundary (bypass f a) (l++r) := by
  have hh : IsBoundary f (a::(r++l)) := by
    simpa only [List.cons_append] using h.rotate_append
  exact hh.erase_head.rotate_append

/-- The two actual face cycles are spliced at the deleted paired sides. -/
lemma splice_heads {f : Perm D} {a b : D} {l r : List D}
    (hl : IsBoundary f (a::l)) (hr : IsBoundary f (b::r))
    (hd : ∀ x ∈ a::l, x ∉ b::r) :
    IsBoundary (f * swap a b) (a::(r++b::l)) := by
  have hl' : IsBoundary f (l++[a]) := by
    simpa using (hl.rotate_append (l := [a]) (r := l))
  have hr' : IsBoundary f (r++[b]) := by
    simpa using (hr.rotate_append (l := [b]) (r := r))
  obtain ⟨c,s,hs⟩ : ∃ c s, r++[b] = c::s := List.exists_cons_of_ne_nil (by simp)
  have hh := hl'.splice_append (hs ▸ hr') (by
    intro x hx hy
    apply hd x (by simpa only [List.mem_append,List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false,false_or,or_comm] using hx)
    rw [← hs] at hy
    simpa only [List.mem_append,List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false,false_or,or_comm] using hy)
  have hb : (c::s).getLast (by simp) = b := by simpa only [hs] using (List.getLast_append_singleton (a := b) r)
  rw [hb,← hs,List.append_assoc] at hh
  have hh' : IsBoundary (f*swap a b) (([a]++(r++[b]))++l) := hh.rotate_append
  simpa only [List.singleton_append,List.append_assoc,List.cons_append,List.nil_append] using hh'

omit [DecidableEq D] in
lemma splice_heads_offpair {a b : D} {l r : List D}
    (hn : (a::(r++b::l)).Nodup) : ∀ x ∈ r++l, OffPair a b x := by
  intro x hx
  have hh := List.nodup_cons.mp hn
  have hrl := List.nodup_append.mp hh.2
  refine ⟨?_,?_⟩
  · intro he
    apply hh.1
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (he ▸ hx)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (he ▸ hx))
  · intro he
    rcases List.mem_append.mp hx with hx | hx
    · exact hrl.2.2 x hx b (by simp) he
    · exact (List.nodup_cons.mp hrl.2.1).1 (he ▸ hx)

end IsBoundary
namespace PictureMap
variable (M : PictureMap D) {a : D} {l r : List D}


end PictureMap
end HyperbolicObstruction.PictureSwitch
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D]
namespace PictureMap
variable (M : PictureMap D) {a : D} {xs : List D}

lemma eraseEdge_other_boundary (h : IsBoundary M.face xs)
    (ha : a ∉ xs) (hb : M.edge a ∉ xs) :
    IsBoundary (M.eraseEdge a).face
      (xs.attachWith (OffPair a (M.edge a))
        (fun _ hx => ⟨fun he => ha (he ▸ hx), fun he => hb (he ▸ hx)⟩)) := by
  apply h.lift
  intro x hx
  have hxa : x ≠ a := fun he => ha (he ▸ hx)
  have hxb : x ≠ M.edge a := fun he => hb (he ▸ hx)
  have hfa : M.face x ≠ a := fun he => ha (he ▸ h.invariant hx)
  have hfb : M.face x ≠ M.edge a := fun he => hb (he ▸ h.invariant hx)
  change bypassPair (M.face*swap a (M.edge a)) a (M.edge a) x = M.face x
  rw [bypassPair,bypass_away _ _ _ hxb,bypass_away _ _ _ hxa]
  simp only [mul_apply,swap_apply_of_ne_of_ne hxa hxb,if_neg hfa,if_neg hfb]

end PictureMap
end HyperbolicObstruction.PictureSwitch

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)} {w : Word A}
variable (P : WordPicture R w)

/-- Peeling a genuine interior face adjacent to the outside deletes one
paired edge and retains every other indexed relator boundary and label. -/
def peelAt {a : P.Dart} {l r : List P.Dart} (he : P.outside = a::l)
    (hr : IsBoundary P.pairing.face (P.pairing.edge a::r))
    (hne : ¬ P.pairing.face.SameCycle a (P.pairing.edge a)) :
    WordPicture R ((r++l).map P.label) := by
  have hl : IsBoundary P.pairing.face (a::l) := he ▸ P.boundary
  have hs := hl.splice_heads hr (hl.disjoint hr (by simp) (by simp) hne)
  have hp := IsBoundary.splice_heads_offpair hs.nodup
  let M := P.pairing.eraseEdge a
  refine {
    Dart := {x // OffPair a (P.pairing.edge a) x}
    pairing := M
    genusZero := P.pairing.eraseEdge_genusZero a P.genusZero hne
    label := P.label ∘ Subtype.val
    paired := fun x => P.paired x.val
    outside := (r++l).attachWith (OffPair a (P.pairing.edge a)) hp
    boundary := ?_
    word := List.attachWith_map_val hp
    interior := ?_ }
  · apply hs.erase_head.erase_at.lift hp
    intro x hx
    rfl
  · intro x hx
    have hxrl : x.val ∉ r++l := fun h => hx ((List.mem_attachWith hp x).mpr h)
    have hxo : x.val ∉ P.outside := by
      rw [he]
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact x.property.1 h
      · exact hxrl (List.mem_append_right _ h)
    have hxi : x.val ∉ P.pairing.edge a::r := by
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact x.property.2 h
      · exact hxrl (List.mem_append_left _ h)
    obtain ⟨xs,hxs,hxm,hrel⟩ := P.interior x.val hxo
    have ha : a ∉ xs := by
      intro ha
      exact hxo (P.boundary.mem_of_sameCycle (by rw [he]; simp) (hxs.sameCycle ha hxm))
    have hb : P.pairing.edge a ∉ xs := by
      intro hb
      exact hxi (hr.mem_of_sameCycle (by simp) (hxs.sameCycle hb hxm))
    have hp' : ∀ y ∈ xs, OffPair a (P.pairing.edge a) y :=
      fun y hy => ⟨fun he => ha (he ▸ hy),fun he => hb (he ▸ hy)⟩
    refine ⟨xs.attachWith _ hp',P.pairing.eraseEdge_other_boundary hxs ha hb,
      (List.mem_attachWith hp' x).mpr hxm,?_⟩
    simpa only [Function.comp_def,List.attachWith_map_val] using hrel

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)}


end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch.CellPicture
open HyperbolicObstruction.WordPictures Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {S A V B : Type*} [DecidableEq S] [AddCommMonoid B]
variable {T : CellTarget S (A × Bool) V B}
variable (P : CellPicture.{0} T) (hinv : T.rev = invLetter)
variable {R : Set (Word A)} {w : Word A}



end HyperbolicObstruction.PictureSwitch.CellPicture
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
open HyperbolicObstruction.PictureSwitch HyperbolicObstruction.WordPictures Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C A V : Type*} [Fintype C] (B : PolygonTarget.Boundary C (A × Bool) V)
variable (hinv : B.rev = invLetter)

omit [Fintype C] in
include hinv in
/-- Both literal orientations of every included polygon are available as
one relator face; indexed positions are retained even for repeated labels. -/
lemma relator_boundary {R : Set (Word A)} (c : C) (hc : B.attachingWord c ∈ R)
    (b : Bool) (i : Fin (B.size c)) :
    ∃ ys : List B.Side, IsBoundary B.next ys ∧ (⟨c,b,i⟩ : B.Side) ∈ ys ∧
      SymmetricRelator R (ys.map B.sideLabel) := by
  cases b with
  | true =>
    refine ⟨B.positiveSides c,B.positiveSides_boundary c,?_,Or.inl ?_⟩
    · exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    · rwa [B.positiveSides_label]
  | false =>
    have hp := B.positiveSides_boundary c
    have hh : IsBoundary B.next ((B.positiveSides c).reverse.map B.opposite) := by
      apply hp.reverse.map B.opposite B.opposite.injective
      intro s
      simpa only [Perm.inv_def,Equiv.apply_symm_apply] using
        (congrArg B.next (B.reverse_next (B.next⁻¹ s))).symm
    refine ⟨(B.positiveSides c).reverse.map B.opposite,hh,?_,?_⟩
    · apply List.mem_map.mpr
      refine ⟨⟨c,true,i⟩,List.mem_reverse.mpr ?_,rfl⟩
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    · have he : ((B.positiveSides c).reverse.map B.opposite).map B.sideLabel =
          FreeGroup.invRev ((B.positiveSides c).map B.sideLabel) := by
        simp only [List.map_map,List.map_reverse,FreeGroup.invRev,Function.comp_def,
          B.edge_opposite,hinv,invLetter]
      rw [he,B.positiveSides_label]
      exact symmetricRelator_inv (Or.inl hc)

variable (ell : ℕ) (hell : 0 < ell) (word : Fin ell → A × Bool)
  (closed : ∀ i, B.start (word (finRotate ell i)) = B.start (B.rev (word i)))
variable {M : Type*} [AddCommGroup M] (weight : C → M) (apex : V → Bool)
  (radial : ∀ l, apex (B.start l) = true → apex (B.start (B.rev l)) = false)
variable (P : CellPicture.{0} (B.outsideTarget ell hell word closed weight apex radial))


end HyperbolicObstruction.PictureSwitch.PolygonTarget.Boundary
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {A : Type*} {R : Set (Word A)}

lemma cycles_positive {D : Type*} [DecidableEq D] [Fintype D] (p : Perm D) (a : D) :
    1 ≤ cycles p := by
  rw [cycles_eq_card_classes]
  let : Nonempty (Quotient (SameCycle.setoid p)) := ⟨Quotient.mk _ a⟩
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.card_pos.ne')

/-- The distinguished outside is not paid for: a nonempty literal boundary
has a filling costing at most the number of INTERIOR face cycles. -/
theorem filling_interior {w : Word A} (P : WordPicture R w) (ho : P.outside ≠ []) :
    ∃ n, Homotopy R w [] n ∧ n ≤ Fintype.card P.Dart / 2 ∧
      (n : ℤ) + 1 ≤ cycles P.pairing.face := by
  by_cases hc : ∀ x ∈ P.outside, P.pairing.edge x ∈ P.outside
  · refine ⟨0,P.isolated_outside_filling hc,Nat.zero_le _,?_⟩
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ho
    exact cycles_positive P.pairing.face a
  push Not at hc
  obtain ⟨a,hao,hai⟩ := hc
  obtain ⟨ol,orr,ho⟩ := List.mem_iff_append.mp hao
  let Q := P.rotate ol.length
  have hqo : Q.outside = a::(orr++ol) := by
    change P.outside.rotate ol.length = _
    rw [ho,List.rotate_append_length_eq,List.cons_append]
  have hqi : Q.pairing.edge a ∉ Q.outside := by
    change P.pairing.edge a ∉ P.outside.rotate ol.length
    simpa only [List.mem_rotate] using hai
  have hne : ¬ Q.pairing.face.SameCycle a (Q.pairing.edge a) := by
    intro hh
    have haQ : a ∈ Q.outside := hqo.symm ▸ List.mem_cons_self
    exact hqi (Q.boundary.mem_of_sameCycle haQ hh)
  obtain ⟨xs,hs,hm,hrel⟩ := Q.interior (Q.pairing.edge a) hqi
  obtain ⟨il,irr,hi⟩ := List.mem_iff_append.mp hm
  have hin : IsBoundary Q.pairing.face (Q.pairing.edge a::(irr++il)) := by
    simpa only [List.cons_append] using (hi ▸ hs).rotate_append
  have hface : Homotopy R ((Q.pairing.edge a::(irr++il)).map Q.label) [] 1 := by
    have hh := hrel.filling
    rw [hi,List.map_append] at hh
    simpa only [List.map_append,List.map_cons,List.cons_append] using hh.rotate_null
  let S := Q.peelAt hqo hin hne
  have hrem : ∃ n, Homotopy R (((irr++il) ++ (show List Q.Dart from orr++ol)).map Q.label) [] n ∧
      n ≤ Fintype.card S.Dart / 2 ∧ (n : ℤ) + 2 ≤ cycles P.pairing.face := by
    by_cases hz : S.outside = []
    · have hempty : (irr++il) ++ (show List Q.Dart from orr++ol) = [] := by
        have he := congrArg (List.map Subtype.val) hz
        simpa only [S,WordPicture.peelAt,List.map_attachWith,List.map_nil,List.attach_map_subtype_val] using he
      refine ⟨0,?_,Nat.zero_le _,?_⟩
      · rw [hempty,List.map_nil]; exact Homotopy.refl []
      · have hp := cycles_positive (Q.pairing.face * swap (show Q.Dart from a) (Q.pairing.edge a)) a
        have hm := cycles_merge_right Q.pairing.face hne
        change 0 + 2 ≤ cycles Q.pairing.face
        calc
          (0 : ℤ) + 2 = 1 + 1 := rfl
          _ ≤ cycles (Q.pairing.face * swap (show Q.Dart from a) (Q.pairing.edge a)) + 1 := by simpa only [add_comm] using add_le_add_right hp 1
          _ = cycles Q.pairing.face := hm
    · obtain ⟨n,hn,he,hf⟩ := filling_interior (w := _) S hz
      refine ⟨n,hn,he,?_⟩
      have hF := Q.pairing.eraseEdge_faces_le a hne
      change cycles S.pairing.face + 1 ≤ cycles P.pairing.face at hF
      omega
  obtain ⟨n,hn,he,hf⟩ := hrem
  refine ⟨1+n,?_,?_,?_⟩
  · have hword : w.rotate ol.length = Q.label a :: (orr ++ ol).map Q.label :=
      Q.word.symm.trans (congrArg (List.map Q.label) hqo)
    have hh : Homotopy R (w.rotate ol.length) [] (1+n) := by
      rw [hword]
      have hn' : Homotopy R ((irr++il).map Q.label ++ (orr++ol).map Q.label) [] n := by
        exact (List.map_append (f := Q.label) (l₁ := irr ++ il) (l₂ := orr ++ ol)) ▸ hn
      exact Homotopy.peel (Q.paired a) hface hn'
    apply Homotopy.unrotate_null ol.length _ hh
    have hl : P.outside.length = w.length := by simpa using congrArg List.length P.word
    simp only [ho,List.length_append,List.length_cons] at hl
    omega
  · have hD := card_offPair (Q.pairing.edge_ne a).symm
    simp only [← Nat.card_eq_fintype_card] at hD he ⊢
    change Nat.card {x : Q.Dart // OffPair a (Q.pairing.edge a) x} + 2 =
      Nat.card P.Dart at hD
    change n ≤ Nat.card {x : Q.Dart // OffPair a (Q.pairing.edge a) x} / 2 at he
    omega
  · omega
termination_by Fintype.card P.Dart
decreasing_by
  have hD := card_offPair (Q.pairing.edge_ne a).symm
  simp only [← Nat.card_eq_fintype_card] at hD ⊢
  change Nat.card {x : Q.Dart // OffPair a (Q.pairing.edge a) x} < Nat.card P.Dart
  change Nat.card {x : Q.Dart // OffPair a (Q.pairing.edge a) x} + 2 =
    Nat.card P.Dart at hD
  omega

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! The actual fundamental group of an H-space is abelian. The proof uses the
relative unit homotopies, not an assumed pi-2 comparison theorem. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.HSpaceFundamental
open Path.Homotopic
variable {X : Type*} [TopologicalSpace X] [HSpace X]
local notation "e" => (HSpace.e : X)
local notation "m" => (HSpace.hmul : C(X × X,X))

def combine (p q : FundamentalGroup X e) : FundamentalGroup X e :=
  ((Path.Homotopic.prod p q).map m).cast HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm

def combinePath (p q : Path e e) : Path e e :=
  ((p.prod q).map (HSpace.hmul : C(X × X,X)).continuous).cast HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm

lemma combine_refl_right (p : Path e e) :
    (combinePath p (Path.refl e)).Homotopic p := by
  refine ⟨{ toFun := fun tx => HSpace.hmulE (tx.1,p tx.2)
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    exact HSpace.hmulE.map_zero_left (p t)
  · intro t
    exact HSpace.hmulE.map_one_left (p t)
  · intro t s hs
    rcases hs with hs|hs
    · subst s
      exact ((congrArg (fun x => HSpace.hmulE (t, x)) p.source).trans
        ((HSpace.hmulE.prop t e (Set.mem_singleton e)).trans HSpace.hmul_e_e)).trans
        (combinePath p (Path.refl e)).source.symm
    · simp only [Set.mem_singleton_iff] at hs
      subst s
      exact ((congrArg (fun x => HSpace.hmulE (t, x)) p.target).trans
        ((HSpace.hmulE.prop t e (Set.mem_singleton e)).trans HSpace.hmul_e_e)).trans
        (combinePath p (Path.refl e)).target.symm

lemma combine_refl_left (p : Path e e) :
    (combinePath (Path.refl e) p).Homotopic p := by
  refine ⟨{ toFun := fun tx => HSpace.eHmul (tx.1,p tx.2)
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    exact HSpace.eHmul.map_zero_left (p t)
  · intro t
    exact HSpace.eHmul.map_one_left (p t)
  · intro t s hs
    rcases hs with hs|hs
    · subst s
      exact ((congrArg (fun x => HSpace.eHmul (t, x)) p.source).trans
        ((HSpace.eHmul.prop t e (Set.mem_singleton e)).trans HSpace.hmul_e_e)).trans
        (combinePath (Path.refl e) p).source.symm
    · simp only [Set.mem_singleton_iff] at hs
      subst s
      exact ((congrArg (fun x => HSpace.eHmul (t, x)) p.target).trans
        ((HSpace.eHmul.prop t e (Set.mem_singleton e)).trans HSpace.hmul_e_e)).trans
        (combinePath (Path.refl e) p).target.symm

lemma combine_one_right (p : FundamentalGroup X e) : combine p 1 = p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  exact Path.Homotopic.Quotient.eq.mpr (combine_refl_right p)
lemma combine_one_left (p : FundamentalGroup X e) : combine 1 p = p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  exact Path.Homotopic.Quotient.eq.mpr (combine_refl_left p)

lemma combine_interchange (a b c d : FundamentalGroup X e) :
    combine (a * b) (c * d) = combine a c * combine b d := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction b using Path.Homotopic.Quotient.ind with | mk b =>
  induction c using Path.Homotopic.Quotient.ind with | mk c =>
  induction d using Path.Homotopic.Quotient.ind with | mk d =>
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  simp only [Path.cast_coe,Path.map_coe,Function.comp_apply,
    Path.prod_coe,Path.trans_apply]
  split_ifs <;> rfl

/-- The group multiplication is the original fundamental-group multiplication. -/
@[instance_reducible] def commGroup : CommGroup (FundamentalGroup X e) :=
  EckmannHilton.commGroup
    (show EckmannHilton.IsUnital (@combine X _ _) 1 from
      { left_id := combine_one_left, right_id := combine_one_right }) combine_interchange


end HyperbolicObstruction.HSpaceFundamental
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section


/-! A literal square with prescribed boundary paths, constructed from a relative
path homotopy by an explicit compact quotient. -/
noncomputable section
open scoped Topology unitInterval
open Topology
namespace HyperbolicObstruction.SquarePathFilling

def low (s : I) : ℝ := max (2 * (s : ℝ) - 1) 0
def high (s : I) : ℝ := min (2 * (s : ℝ)) 1
lemma bounds (s : I) : 0 ≤ low s ∧ low s ≤ high s ∧ high s ≤ 1 := by
  have h0 := s.property.1
  have h1 := s.property.2
  unfold low high
  constructor
  · exact le_max_right _ _
  constructor
  · apply max_le <;> apply le_min <;> linarith
  · exact min_le_right _ _
lemma sum (s : I) : high s + low s = 2 * (s : ℝ) := by
  unfold high low
  by_cases h : (s : ℝ) ≤ 1/2
  · rw [min_eq_left (by linarith),max_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith),max_eq_left (by linarith)]; ring
lemma gap_pos {s : I} (h0 : (0 : ℝ) < s) (h1 : (s : ℝ) < 1) : low s < high s := by
  unfold high low
  apply max_lt <;> apply lt_min <;> linarith
lemma low_continuous : Continuous low := by unfold low; fun_prop
lemma high_continuous : Continuous high := by unfold high; fun_prop

/-- Horizontal parameter selects a broken boundary path; vertical parameter
runs from its common source to its common target. -/
def quotient : C(I × I,I × I) where
  toFun ts :=
    (⟨(1 - (ts.1 : ℝ)) * high ts.2 + (ts.1 : ℝ) * low ts.2, by
      have ht0 := ts.1.property.1
      have ht1 := ts.1.property.2
      have hb := bounds ts.2
      constructor <;> nlinarith⟩,
     ⟨(1 - (ts.1 : ℝ)) * low ts.2 + (ts.1 : ℝ) * high ts.2, by
      have ht0 := ts.1.property.1
      have ht1 := ts.1.property.2
      have hb := bounds ts.2
      constructor <;> nlinarith⟩)
  continuous_toFun := by
    apply Continuous.prodMk <;> apply Continuous.subtype_mk
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (high_continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul (low_continuous.comp continuous_snd))
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (low_continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul (high_continuous.comp continuous_snd))

lemma quotient_sum (t s : I) :
    ((quotient (t,s)).1 : ℝ) + ((quotient (t,s)).2 : ℝ) = 2 * (s : ℝ) := by
  change (1-(t:ℝ))*high s+(t:ℝ)*low s+((1-(t:ℝ))*low s+(t:ℝ)*high s) = _
  nlinarith [sum s]

lemma quotient_fiber {t s t' s' : I} (h : quotient (t,s) = quotient (t',s')) :
    s = s' ∧ (t = t' ∨ s = 0 ∨ s = 1) := by
  have hsum : 2 * (s : ℝ) = 2 * (s' : ℝ) := by
    rw [←quotient_sum t s,←quotient_sum t' s',h]
  have hs : s = s' := Subtype.ext (by linarith)
  refine ⟨hs,?_⟩
  subst s'
  by_cases h0 : s = 0
  · exact Or.inr (Or.inl h0)
  by_cases h1 : s = 1
  · exact Or.inr (Or.inr h1)
  left
  have h0' : (0 : ℝ) < s := lt_of_le_of_ne s.property.1 (by
    intro he; exact h0 (Subtype.ext he.symm))
  have h1' : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (by
    intro he; exact h1 (Subtype.ext he))
  have ht := congrArg (fun z : I × I => (z.2 : ℝ)) h
  change (1-(t:ℝ))*low s+(t:ℝ)*high s =
    (1-(t':ℝ))*low s+(t':ℝ)*high s at ht
  have hg := gap_pos h0' h1'
  apply Subtype.ext
  nlinarith

lemma quotient_surjective : Function.Surjective quotient := by
  rintro ⟨x,y⟩
  let s : I := ⟨((x : ℝ)+(y : ℝ))/2,by constructor <;>
    linarith [x.property.1,x.property.2,y.property.1,y.property.2]⟩
  have slo : low s ≤ (y : ℝ) := by
    dsimp [low,s]
    apply max_le <;> linarith [x.property.2,y.property.1]
  have shi : (y : ℝ) ≤ high s := by
    dsimp [high,s]
    apply le_min <;> linarith [x.property.1,y.property.2]
  by_cases hz : high s = low s
  · refine ⟨(0,s),?_⟩
    have hy : (y : ℝ) = low s := by linarith
    have hx : (x : ℝ) = low s := by
      have hh := sum s
      dsimp [s] at hh
      linarith
    apply Prod.ext <;> apply Subtype.ext <;> dsimp [quotient]
    · norm_num; linarith
    · norm_num; exact hy.symm
  · have hp : 0 < high s - low s := by
      have := (bounds s).2.1
      exact sub_pos.mpr (lt_of_le_of_ne this (Ne.symm hz))
    let t : I := ⟨((y : ℝ) - low s)/(high s - low s),by
      constructor
      · exact div_nonneg (sub_nonneg.mpr slo) hp.le
      · exact (div_le_one hp).mpr (by linarith)⟩
    have he : (t : ℝ) * (high s - low s) = (y : ℝ) - low s := by
      dsimp [t]
      exact div_mul_cancel₀ _ hp.ne'
    refine ⟨(t,s),?_⟩
    apply Prod.ext <;> apply Subtype.ext <;> dsimp [quotient]
    · have hh := sum s
      dsimp [s] at hh
      nlinarith
    · nlinarith

lemma quotient_isQuotientMap : IsQuotientMap quotient :=
  quotient.continuous.isClosedMap.isQuotientMap quotient.continuous quotient_surjective

variable {X : Type*} [TopologicalSpace X] {a b c d : X}
  {p : Path a b} {q : Path a c} {r : Path b d} {s : Path c d}

lemma homotopy_fiber (H : (p.trans r).Homotopy (q.trans s))
    {z z' : I × I} (h : quotient z = quotient z') : H z = H z' := by
  rcases z with ⟨t,v⟩
  rcases z' with ⟨t',v'⟩
  obtain ⟨rfl,hh⟩ := quotient_fiber h
  rcases hh with rfl|rfl|rfl <;> simp

/-- The actual square filling, with no extension assumption. -/
def fill (H : (p.trans r).Homotopy (q.trans s)) : C(I × I,X) where
  toFun z := H (quotient_surjective z).choose
  continuous_toFun := by
    apply quotient_isQuotientMap.continuous_iff.mpr
    have he : (fun z => H (quotient_surjective z).choose) ∘ quotient = H := by
      funext z
      exact homotopy_fiber H (quotient_surjective (quotient z)).choose_spec
    rw [he]
    exact H.continuous

lemma fill_quotient (H : (p.trans r).Homotopy (q.trans s)) (z : I × I) :
    fill H (quotient z) = H z :=
  homotopy_fiber H (quotient_surjective (quotient z)).choose_spec

def half (x : I) : I := ⟨(x:ℝ)/2,by constructor <;>
  linarith [x.property.1,x.property.2]⟩
def upper (x : I) : I := ⟨((x:ℝ)+1)/2,by constructor <;>
  linarith [x.property.1,x.property.2]⟩
lemma low_half (x : I) : low (half x) = 0 := by
  dsimp [low,half]; rw [max_eq_right (by linarith [x.property.2])]
lemma high_half (x : I) : high (half x) = (x:ℝ) := by
  dsimp [high,half]; rw [min_eq_left (by linarith [x.property.2])]; ring
lemma low_upper (x : I) : low (upper x) = (x:ℝ) := by
  dsimp [low,upper]; rw [max_eq_left (by linarith [x.property.1])]; ring
lemma high_upper (x : I) : high (upper x) = 1 := by
  dsimp [high,upper]; rw [min_eq_right (by linarith [x.property.1])]

lemma quotient_bottom (x : I) : quotient (0,half x) = (x,0) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [quotient,low_half,high_half]
lemma quotient_left (x : I) : quotient (1,half x) = (0,x) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [quotient,low_half,high_half]
lemma quotient_right (x : I) : quotient (0,upper x) = (1,x) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [quotient,low_upper,high_upper]
lemma quotient_top (x : I) : quotient (1,upper x) = (x,1) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [quotient,low_upper,high_upper]

lemma trans_half (p : Path a b) (r : Path b d) (x : I) :
    p.trans r (half x) = p x := by
  rw [←Path.extend_apply,Path.extend_trans_of_le_half p r (by
    change (x:ℝ)/2 ≤ 1/2; linarith [x.property.2])]
  have he : 2 * (half x : ℝ) = (x:ℝ) := by dsimp [half]; ring
  rw [he,Path.extend_apply]
lemma trans_upper (p : Path a b) (r : Path b d) (x : I) :
    p.trans r (upper x) = r x := by
  rw [←Path.extend_apply,Path.extend_trans_of_half_le p r (by
    change 1/2 ≤ ((x:ℝ)+1)/2; linarith [x.property.1])]
  have he : 2 * (upper x : ℝ) - 1 = (x:ℝ) := by dsimp [upper]; ring
  rw [he,Path.extend_apply]

@[simp] lemma fill_bottom (H : (p.trans r).Homotopy (q.trans s)) (x : I) :
    fill H (x,0) = p x := by
  rw [←quotient_bottom x,fill_quotient]
  simpa using trans_half p r x
@[simp] lemma fill_left (H : (p.trans r).Homotopy (q.trans s)) (x : I) :
    fill H (0,x) = q x := by
  rw [←quotient_left x,fill_quotient]
  simpa using trans_half q s x
@[simp] lemma fill_right (H : (p.trans r).Homotopy (q.trans s)) (x : I) :
    fill H (1,x) = r x := by
  rw [←quotient_right x,fill_quotient]
  simpa using trans_upper p r x
@[simp] lemma fill_top (H : (p.trans r).Homotopy (q.trans s)) (x : I) :
    fill H (x,1) = s x := by
  rw [←quotient_top x,fill_quotient]
  simpa using trans_upper q s x

end HyperbolicObstruction.SquarePathFilling
end
end

section

end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! The cellular obstruction and its exact change under edge corrections. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.HSpacePathObstruction
open Path.Homotopic
variable {Y : Type*} [TopologicalSpace Y] [HSpace Y]
local notation "e" => (HSpace.e : Y)
local notation "Q" => Path.Homotopic.Quotient.mk
local notation "m" => (HSpace.hmul : C(Y × Y,Y))

def pairToUnit {a b : Y} (p : Path a e) (q : Path b e) : Path (m (a,b)) e :=
  ((p.prod q).map (HSpace.hmul : C(Y × Y,Y)).continuous).cast rfl HSpace.hmul_e_e.symm


def loopClass (p : Path e e) : FundamentalGroup Y e := Q p


/-- Difference of two paths ending at the same basepoint. -/
def difference {a : Y} (p q : Path a e) : FundamentalGroup Y e := Q (p.symm.trans q)

lemma difference_eq_one_iff {a : Y} (p q : Path a e) :
    difference p q = 1 ↔ p.Homotopic q := by
  constructor
  · intro h
    have hh := congrArg (fun z => (Q p).trans z) h
    change (Q p).trans ((Q p).symm.trans (Q q)) = (Q p).trans (.refl e) at hh
    rw [←Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl] at hh
    exact Path.Homotopic.symm (Path.Homotopic.Quotient.eq.mp hh)
  · intro h
    change (Q p).symm.trans (Q q) = _
    rw [←Path.Homotopic.Quotient.eq.mpr h,Path.Homotopic.Quotient.symm_trans]
    rfl


variable {a b c d : Y}
/-- Obstruction for a face joining the products of its opposite pairs. -/
def obstruction (F : Path (m (a,b)) (m (c,d)))
    (pa : Path a e) (pb : Path b e) (pc : Path c e) (pd : Path d e) :
    FundamentalGroup Y e := difference (pairToUnit pa pb) (F.trans (pairToUnit pc pd))


/-- The face extends once the corrected obstruction is killed, with the actual
prescribed boundary paths retained. -/
lemma obstruction_vanishes_iff (F : Path (m (a,b)) (m (c,d)))
    (pa : Path a e) (pb : Path b e) (pc : Path c e) (pd : Path d e) :
    obstruction F pa pb pc pd = 1 ↔
      ((pairToUnit pa pb).trans (Path.refl e)).Homotopic (F.trans (pairToUnit pc pd)) := by
  rw [obstruction,difference_eq_one_iff]
  constructor
  · intro h
    exact (Path.Homotopic.trans_refl _).trans h
  · intro h
    exact (Path.Homotopic.trans_refl _).symm.trans h

end HyperbolicObstruction.HSpacePathObstruction
end

end OAI

end
end

section

@[expose] public section


namespace OAI

section


/-! The genuine compact-open path space realizes relative homotopies as paths.
This is the two-dimensional path-space interface used for cellular obstructions. -/
noncomputable section
open scoped Topology unitInterval
namespace HyperbolicObstruction.PathHomotopyTopology
variable {X : Type*} [TopologicalSpace X] {a b : X} {p q : Path a b}

def fromHomotopy (H : p.Homotopy q) : Path p q where
  toFun := H.eval
  continuous_toFun := Path.continuous_uncurry_iff.mp H.continuous
  source' := H.eval_zero
  target' := H.eval_one

def toHomotopy (P : Path p q) : p.Homotopy q where
  toFun tx := P tx.1 tx.2
  continuous_toFun := Path.continuous_uncurry_iff.mpr P.continuous
  map_zero_left x := by simp
  map_one_left x := by simp
  prop' t x hx := by
    rcases hx with hx|hx
    · subst x; simp
    · simp only [Set.mem_singleton_iff] at hx
      subst x; simp

@[simp] lemma fromHomotopy_apply (H : p.Homotopy q) (t s : I) :
    fromHomotopy H t s = H (t,s) := rfl
@[simp] lemma toHomotopy_apply (P : Path p q) (t s : I) :
    toHomotopy P (t,s) = P t s := rfl



end HyperbolicObstruction.PathHomotopyTopology
end
end

section

end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! Persistent cell identities on word pictures. Unlike a bare relator witness,
this marking remembers which actual cell each interior face uses. -/
noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*}
  {R : Set (Word E)} {w : Word E}
  (B : PolygonTarget.Boundary C (E × Bool) V) (P : WordPicture R w)

structure Indexing where
  index : P.Dart → Option B.Side
  outside : ∀ x, index x = none ↔ x ∈ P.outside
  commute : ∀ x, index (P.pairing.face x) = (index x).map B.next
  injective : ∀ {x y : P.Dart}, P.pairing.face.SameCycle x y →
    ∀ s, index x = some s → index y = some s → x = y
  label : ∀ x s, index x = some s → P.label x = B.sideLabel s

namespace Indexing
variable {B P} (I : Indexing B P)


lemma commute_inv (x : P.Dart) :
    I.index (P.pairing.face⁻¹ x) = (I.index x).map B.next.symm := by
  have hh := I.commute (P.pairing.face⁻¹ x)
  simp only [Perm.inv_def,Equiv.apply_symm_apply] at hh
  rw [hh,Option.map_map]
  simp only [Function.comp_def,Perm.inv_def,Equiv.symm_apply_apply]
  cases I.index (P.pairing.face.symm x) <;> rfl

lemma reverse_prev (s : B.Side) : B.opposite (B.next⁻¹ s) = B.next (B.opposite s) := by
  have hh := congrArg B.next (B.reverse_next (B.next⁻¹ s))
  simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hh.symm

def mirror (hrev : B.rev = invLetter) : Indexing B P.mirror where
  index x := (I.index x).map B.opposite
  outside x := by
    change P.Dart at x
    change (I.index x).map B.opposite = none ↔ x ∈ P.outside.reverse
    rw [Option.map_eq_none_iff,I.outside,List.mem_reverse]
  commute x := by
    change P.Dart at x
    change (I.index (P.pairing.face⁻¹ x)).map B.opposite = _
    rw [I.commute_inv,Option.map_map,Option.map_map]
    congr 1
    funext s
    exact reverse_prev s
  injective hxy s hx hy := by
    obtain ⟨a,ha,has⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨b,hb,hbs⟩ := Option.map_eq_some_iff.mp hy
    have he : a = b := B.opposite.injective (has.trans hbs.symm)
    exact I.injective (sameCycle_inv.mp hxy) a ha (he ▸ hb)
  label x s hx := by
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hx
    change invLetter (P.label x) = _
    rw [I.label x a ha,B.edge_opposite,hrev]

variable {A : Type*} [AddCommGroup A]

/-- Count one marked corner of every interior face. Exterior corners contribute
zero. This uses independent cell coefficients, not the word image. -/
def cornerWeight (weight : C → A) (s : Option B.Side) : A :=
  match s with
  | none => 0
  | some s => if s.2.2.val = 0 then B.weight weight s else 0

def chain (weight : C → A) : A := ∑ x : P.Dart, cornerWeight weight (I.index x)

lemma cornerWeight_opposite (weight : C → A) (s : Option B.Side) :
    cornerWeight weight (s.map B.opposite) = - cornerWeight weight s := by
  cases s with
  | none => exact (neg_zero).symm
  | some s =>
    rcases s with ⟨c,b,i⟩
    by_cases hi : i.val = 0 <;> cases b <;>
      simp [cornerWeight,PolygonTarget.Boundary.opposite,PolygonTarget.Boundary.weight,hi]

lemma mirror_chain (hrev : B.rev = invLetter) (weight : C → A) :
    (I.mirror hrev).chain weight = - I.chain weight := by
  change (∑ x : P.Dart, cornerWeight weight ((I.index x).map B.opposite)) = _
  simp only [cornerWeight_opposite,Finset.sum_neg_distrib,chain]

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*} {R : Set (Word E)} {u v : Word E}
  {B : PolygonTarget.Boundary C (E × Bool) V}
  {P : WordPicture R u} {Q : WordPicture R v}
namespace Indexing
variable (I : Indexing B P) (J : Indexing B Q)
  (hp : P.outside ≠ []) (hq : Q.outside ≠ [])

lemma append_left_boundary {x : P.Dart} (hx : x ∉ P.outside) :
    ∃ xs : List P.Dart, IsBoundary P.pairing.face xs ∧ x ∈ xs ∧
      IsBoundary (P.appendNonempty Q hp hq).pairing.face (xs.map Sum.inl) := by
  obtain ⟨xs,hs,hxm,_⟩ := P.interior x hx
  have hdis : ∀ a ∈ xs, a ∉ P.outside := by
    intro a ha hoa
    exact hx (P.boundary.mem_of_sameCycle hoa (hs.sameCycle ha hxm))
  refine ⟨xs,hs,hxm,?_⟩
  exact (hs.map (Sum.inl (β := Q.Dart)) Sum.inl_injective (fun _ => rfl)).splice_away
    (by simp only [List.mem_map]; rintro ⟨y,hy,he⟩
        exact hdis y hy (Sum.inl.inj he ▸ List.getLast_mem hp))
    (by simp)

lemma append_right_boundary {x : Q.Dart} (hx : x ∉ Q.outside) :
    ∃ xs : List Q.Dart, IsBoundary Q.pairing.face xs ∧ x ∈ xs ∧
      IsBoundary (P.appendNonempty Q hp hq).pairing.face (xs.map Sum.inr) := by
  obtain ⟨xs,hs,hxm,_⟩ := Q.interior x hx
  have hdis : ∀ a ∈ xs, a ∉ Q.outside := by
    intro a ha hoa
    exact hx (Q.boundary.mem_of_sameCycle hoa (hs.sameCycle ha hxm))
  refine ⟨xs,hs,hxm,?_⟩
  exact (hs.map (Sum.inr (α := P.Dart)) Sum.inr_injective (fun _ => rfl)).splice_away
    (by simp)
    (by simp only [List.mem_map]; rintro ⟨y,hy,he⟩
        exact hdis y hy (Sum.inr.inj he ▸ List.getLast_mem hq))

def appendNonempty : Indexing B (P.appendNonempty Q hp hq) where
  index := Sum.elim I.index J.index
  outside x := by
    change P.Dart ⊕ Q.Dart at x
    change Sum.elim I.index J.index x = none ↔
      x ∈ P.outside.map Sum.inl ++ Q.outside.map Sum.inr
    have hmem {α β : Type} (xs : List α) (ys : List β) (z : α ⊕ β) :
        Sum.elim (fun x => x ∈ xs) (fun y => y ∈ ys) z ↔
          z ∈ xs.map Sum.inl ++ ys.map Sum.inr := by
      cases z <;> simp
    cases x with
    | inl x => exact (I.outside x).trans (hmem P.outside Q.outside (.inl x))
    | inr x => exact (J.outside x).trans (hmem P.outside Q.outside (.inr x))
  commute x := by
    change P.Dart ⊕ Q.Dart at x
    let j := Sum.elim I.index J.index
    let a : P.Dart ⊕ Q.Dart := .inl (P.outside.getLast hp)
    let b : P.Dart ⊕ Q.Dart := .inr (Q.outside.getLast hq)
    have ha : j a = none := (I.outside _).mpr (List.getLast_mem hp)
    have hb : j b = none := (J.outside _).mpr (List.getLast_mem hq)
    have hs : j (swap a b x) = j x := by
      by_cases hxa : x = a
      · subst x; rw [swap_apply_left,ha,hb]
      by_cases hxb : x = b
      · subst x; rw [swap_apply_right,ha,hb]
      rw [swap_apply_of_ne_of_ne hxa hxb]
    have hc : ∀ z, j ((P.pairing.sum Q.pairing).face z) = (j z).map B.next := by
      intro z; cases z with
      | inl z => exact I.commute z
      | inr z => exact J.commute z
    exact (hc (swap a b x)).trans (congrArg (Option.map B.next) hs)
  injective := by
    intro x y hxy s hx hy
    change P.Dart ⊕ Q.Dart at x y
    cases x with
    | inl x =>
      have hxo : x ∉ P.outside := by
        intro h; have hh : some s = none := hx.symm.trans ((I.outside x).mpr h); cases hh
      obtain ⟨xs,hs,hxm,hms⟩ := append_left_boundary hp hq hxo
      obtain ⟨y',hy',he⟩ := List.mem_map.mp
        (hms.mem_of_sameCycle (List.mem_map.mpr ⟨x,hxm,rfl⟩) hxy)
      subst y
      exact congrArg Sum.inl (I.injective (hs.sameCycle hxm hy') s hx hy)
    | inr x =>
      have hxo : x ∉ Q.outside := by
        intro h; have hh : some s = none := hx.symm.trans ((J.outside x).mpr h); cases hh
      obtain ⟨xs,hs,hxm,hms⟩ := append_right_boundary hp hq hxo
      obtain ⟨y',hy',he⟩ := List.mem_map.mp
        (hms.mem_of_sameCycle (List.mem_map.mpr ⟨x,hxm,rfl⟩) hxy)
      subst y
      exact congrArg Sum.inr (J.injective (hs.sameCycle hxm hy') s hx hy)
  label x s hx := by
    cases x with
    | inl x => exact I.label x s hx
    | inr x => exact J.label x s hx

variable {A : Type*} [AddCommGroup A]
lemma append_chain (weight : C → A) :
    (I.appendNonempty J hp hq).chain weight = I.chain weight + J.chain weight := by
  change (∑ x : P.Dart ⊕ Q.Dart, cornerWeight weight (Sum.elim I.index J.index x)) = _
  rw [Fintype.sum_sum_type]
  rfl

end Indexing
end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! Literal nullword disks with chosen persistent cell identities. -/
noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V : Type*} {R : Set (Word E)} {w : Word E}

lemma outsideInvariant (P : WordPicture R w) (x : P.Dart) :
    P.pairing.face x ∈ P.outside ↔ x ∈ P.outside :=
  ⟨fun h => P.boundary.mem_of_sameCycle h SameCycle.rfl.apply_left,
    fun h => P.boundary.mem_of_sameCycle h SameCycle.rfl.apply_right⟩

abbrev InsideDart (P : WordPicture R w) := {x : P.Dart // x ∉ P.outside}
def insideFace (P : WordPicture R w) : Perm P.InsideDart :=
  P.pairing.face.subtypePerm (fun x => not_congr (P.outsideInvariant x))

variable {B : PolygonTarget.Boundary C (E × Bool) V} (P : WordPicture R w)

/-- Convert a coherent map on the genuine interior faces into a persistent
optional index on the entire diagram. -/
def Indexing.ofInterior (j : P.InsideDart → B.Side)
    (hj : IndexedFaceMap P.insideFace B.next j)
    (hl : ∀ x, P.label x.val = B.sideLabel (j x)) : Indexing B P where
  index x := if hx : x ∈ P.outside then none else some (j ⟨x,hx⟩)
  outside x := by by_cases hx : x ∈ P.outside <;> simp [hx]
  commute x := by
    by_cases hx : x ∈ P.outside
    · simp [hx,(P.outsideInvariant x).mpr hx]
    · have hf : P.pairing.face x ∉ P.outside := fun h => hx ((P.outsideInvariant x).mp h)
      simp only [dif_neg hx,dif_neg hf,Option.map_some]
      exact congrArg some (hj.commute ⟨x,hx⟩)
  injective := by
    intro x y hxy s hx hy
    by_cases hxo : x ∈ P.outside
    · simp [hxo] at hx
    by_cases hyo : y ∈ P.outside
    · simp [hyo] at hy
    simp only [dif_neg hxo,dif_neg hyo,Option.some.injEq] at hx hy
    exact congrArg Subtype.val (hj.injective (sameCycle_subtypePerm.mpr hxy) (hx.trans hy.symm))
  label x s hx := by
    by_cases hxo : x ∈ P.outside
    · simp [hxo] at hx
    simp only [dif_neg hxo,Option.some.injEq] at hx
    exact (hl ⟨x,hxo⟩).trans (congrArg B.sideLabel hx)

variable (B)
lemma indexing_exists (hrev : B.rev = invLetter)
    (P : WordPicture (Set.range B.attachingWord) w) : Nonempty (Indexing B P) := by
  let T := B.target (fun _ => (0 : ℤ)) (fun _ => false) (by intro l h; cases h)
  have hex : ∀ x : P.InsideDart, ∃ xs : List P.InsideDart, ∃ ys : List B.Side,
      IsBoundary P.insideFace xs ∧ x ∈ xs ∧ IsBoundary B.next ys ∧
        xs.map (P.label ∘ Subtype.val) = ys.map B.sideLabel := by
    intro x
    obtain ⟨xs,hs,hxm,hr⟩ := P.interior x.val x.property
    have hdis : ∀ a ∈ xs, a ∉ P.outside := by
      intro a ha hoa
      exact x.property (P.boundary.mem_of_sameCycle hoa (hs.sameCycle ha hxm))
    have hb : IsBoundary P.insideFace (xs.attachWith (fun a => a ∉ P.outside) hdis) :=
      hs.lift hdis P.insideFace (fun _ _ => rfl)
    have hm : x ∈ xs.attachWith (fun a => a ∉ P.outside) hdis :=
      (List.mem_attachWith hdis x).mpr hxm
    rcases hr with ⟨c,hc⟩ | ⟨c,hc⟩
    · refine ⟨_,B.positiveSides c,hb,hm,B.positiveSides_boundary c,?_⟩
      simpa only [Function.comp_def,List.attachWith_map_val,B.positiveSides_label] using hc.symm
    · refine ⟨_,(B.positiveSides c).reverse.map B.opposite,hb,hm,T.reverse_boundary (B.positiveSides_boundary c),?_⟩
      have hh := T.reverse_boundary_labels (xs := B.positiveSides c)
      change ((B.positiveSides c).reverse.map B.opposite).map B.sideLabel =
        ((B.positiveSides c).map (B.rev ∘ B.sideLabel)).reverse at hh
      rw [hh,hrev]
      have he : ((B.positiveSides c).map (invLetter ∘ B.sideLabel)).reverse =
          FreeGroup.invRev (B.attachingWord c) := by
        rw [← List.map_map,B.positiveSides_label]
        rfl
      rw [he,hc,FreeGroup.invRev_invRev]
      exact List.attachWith_map_val hdis
  obtain ⟨j,hj,hl⟩ := indexedFaceMap_exists P.insideFace B.next
    (P.label ∘ Subtype.val) B.sideLabel hex
  exact ⟨Indexing.ofInterior P j hj (fun x => (hl x).symm)⟩

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! Exact cell disks, free spurs and cyclic basepoint changes with persistent
cell-side identities. -/
noncomputable section

namespace HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V A : Type*} [AddCommGroup A]
  {R : Set (Word E)} {w : Word E} {B : PolygonTarget.Boundary C (E × Bool) V}

namespace Indexing

def empty (B : PolygonTarget.Boundary C (E × Bool) V) (R : Set (Word E)) :
    Indexing B (WordPicture.empty R) where
  index := PEmpty.elim
  outside := fun x => PEmpty.elim x
  commute := fun x => PEmpty.elim x
  injective := fun {x} => PEmpty.elim x
  label := fun x => PEmpty.elim x

lemma empty_chain (weight : C → A) : (empty B R).chain weight = 0 := by
  change (∑ x : PEmpty, cornerWeight (B := B) weight (PEmpty.elim x)) = 0
  exact Finset.sum_eq_zero (fun x _ => PEmpty.elim x)

def freePair (B : PolygonTarget.Boundary C (E × Bool) V) (R : Set (Word E)) (a : E × Bool) :
    Indexing B (WordPicture.freePair R a) where
  index _ := none
  outside x := by
    change Bool at x
    change (none : Option B.Side) = none ↔ x ∈ ([false,true] : List Bool)
    refine iff_of_true rfl ?_
    cases x with
    | false => exact List.mem_cons_self
    | true => exact List.mem_cons_of_mem _ List.mem_cons_self
  commute _ := rfl
  injective := by intros; contradiction
  label := by intros; contradiction

lemma freePair_chain (weight : C → A) (a : E × Bool) : (freePair B R a).chain weight = 0 := by
  simp [chain,freePair,cornerWeight]

def rotate {P : WordPicture R w} (I : Indexing B P) (k : ℕ) : Indexing B (P.rotate k) where
  index := I.index
  outside x := by
    change P.Dart at x
    exact (I.outside x).trans List.mem_rotate.symm
  commute := I.commute
  injective := I.injective
  label := I.label

end Indexing

variable (B) (hrev : B.rev = invLetter) (c : C)
/-- The literal indicated cell, not a reselected word-equivalent relator. -/
def cellDisk : WordPicture (Set.range B.attachingWord) (B.attachingWord c) where
  Dart := Bool × Fin (B.size c)
  pairing := PolygonSphere.pairing (finRotate (B.size c))
  genusZero := PolygonSphere.genusZero _
    (fun i j => (finRange_boundary _).sameCycle (List.mem_finRange i) (List.mem_finRange j))
    ⟨0,B.positive c⟩
  label x := if x.1 then B.label c x.2 else invLetter (B.label c x.2)
  paired := by
    rintro ⟨b,i⟩
    cases b <;> simp [PolygonSphere.pairing,PolygonSphere.flip,invLetter_invLetter]
  outside := (List.finRange (B.size c)).map (fun i => (true,i))
  boundary := (finRange_boundary _).map (fun i => (true,i))
    (fun i j h => congrArg Prod.snd h) (fun _ => rfl)
  word := by
    simp only [List.map_map,Function.comp_def,ite_true]
    exact List.ofFn_eq_map.symm
  interior := by
    rintro ⟨b,i⟩ hx
    cases b with
    | true => exact False.elim (hx (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
    | false =>
      refine ⟨(List.finRange (B.size c)).reverse.map (fun i => (false,i)),
        (finRange_boundary _).reverse.map (fun i => (false,i))
          (fun i j h => congrArg Prod.snd h) (fun _ => rfl),?_,?_⟩
      · exact List.mem_map.mpr ⟨i,by simp,rfl⟩
      · right
        refine ⟨c,?_⟩
        simp only [List.map_map,Function.comp_def,Bool.false_eq_true,ite_false,List.map_reverse]
        symm
        change FreeGroup.invRev (((List.finRange (B.size c)).map (invLetter ∘ B.label c)).reverse) = _
        rw [←List.map_map,←List.ofFn_eq_map]
        change FreeGroup.invRev (FreeGroup.invRev (B.attachingWord c)) = _
        exact FreeGroup.invRev_invRev

def cellDiskIndex : Indexing B (cellDisk B c) where
  index x := if x.1 then none else some ⟨c,false,x.2⟩
  outside x := by
    change Bool × Fin (B.size c) at x
    rcases x with ⟨b,i⟩
    have ht : (true,i) ∈ (List.finRange (B.size c)).map (fun j => (true,j)) :=
      List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    have hf : (false,i) ∉ (List.finRange (B.size c)).map (fun j => (true,j)) := by
      rintro h
      obtain ⟨j,_,he⟩ := List.mem_map.mp h
      have he := congrArg Prod.fst he
      cases he
    cases b with
    | false => exact iff_of_false (Option.some_ne_none _) hf
    | true => exact iff_of_true rfl ht
  commute x := by
    rcases x with ⟨b,i⟩
    cases b <;> rfl
  injective := by
    rintro ⟨b,i⟩ ⟨b',j⟩ hxy s hi hj
    cases b <;> cases b' <;> simp only [Bool.false_eq_true,ite_false,ite_true,Option.some.injEq,
      reduceCtorEq] at hi hj
    subst s
    have hij : i = j := by simpa using hj.symm
    exact congrArg (fun k => (false,k)) hij
  label x s hx := by
    rcases x with ⟨b,i⟩
    cases b with
    | true => contradiction
    | false =>
      simp only [Bool.false_eq_true,ite_false,Option.some.injEq] at hx
      subst s
      change invLetter (B.label c i) = B.rev (B.label c i)
      rw [hrev]

lemma cellDisk_chain (weight : C → A) :
    (cellDiskIndex B hrev c).chain weight = -weight c := by
  classical
  change (∑ x : Bool × Fin (B.size c), Indexing.cornerWeight weight
    (if x.1 then none else some ⟨c,false,x.2⟩)) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,Indexing.cornerWeight,
    PolygonTarget.Boundary.weight,Finset.sum_const_zero]
  have he : (∑ i : Fin (B.size c), if i.val = 0 then -weight c else 0) = -weight c := by
    have hh : ∀ i : Fin (B.size c), i.val = 0 ↔ i = ⟨0,B.positive c⟩ := fun i => by simp only [Fin.ext_iff]
    simp only [hh,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simpa only [zero_add] using he

end HyperbolicObstruction.WordPictures.WordPicture
end

end OAI

end
end

section

@[expose] public section


/-!
# Shared-rows ledger at 2.8532298: schema (W1, `ModSr2LedgerDef`)

* projections carry the menu string `extra` and their price witness `fan`;
* the grouped / individual anchors carry an optional nested `sec` (chunks `oi, of, yi, yf`);
* the four `turn` families have anchors with `base`, `knots` and per-segment `steps`, each step a
  `masked | visible | fixed | last` word (`Sr2SegWord`);
* grids may end in `"repeat"` (horizontal reuse), terminals are `formula | list`;
* exchange powers are a `(main, pure)` pair instead of a 6-entry class list.

The seven angular cap/edges price trees (the primary and six family anchors) are **not**
transcribed here; a sparse gate only names them (`Sr2Fan.capPrimary`, `Sr2Fan.capAnchor`). They are
replayed by W20/W24. Six-cone price witnesses `(center, tau)` are small and stay inline.

The numeric kernels (`srLg`, `srFactor`, `srChi`, `srEvalMaskSection`, `srDense`, …) are reused
unchanged from `ModSrLedgerDef`.
-/

namespace APSPResearch
namespace Modular

/-! ## Constants -/

def sr2Eps : ℚ := 1 / 1000000000

structure Sr2Lists where
  /-- Row rate `R`. -/
  R : ℚ
  /-- First mass rate `A` (left/column side). -/
  A : ℚ
  /-- Second mass rate `B` (right side). -/
  B : ℚ
  /-- Name rate paired with `A` (`X ≤ A`); at an anchor this is the exchange `x`. -/
  X : ℚ
  /-- Invariant-wire rate `G`; zero at an anchor. -/
  G : ℚ
deriving DecidableEq, Repr

/-- With `swap` the two sides are transposed. -/
def Sr2Lists.child (s : Sr2Lists) (source target g : ℚ) (swap : Bool := true)
    (share cut : ℚ := 0) : Sr2Lists :=
  let a := s.A + share
  let b := s.B - source - cut
  if swap then ⟨s.R - target + s.G - g, b, a, g, s.X + share⟩
  else ⟨s.R - target + s.G - g, a, b, s.X + share, g⟩

/-! ## Price witnesses -/

inductive Sr2Fan where
  /-- A six-cone (ordinary cone) certificate `(center, tau)`, both positive integer triples;
  checked by `srSixConeCheck` (W19). -/
  | sixCone (center tau : ℕ × ℕ × ℕ)
  /-- The angular cap/edges(+radial) tree of the primary product (`primary.fan`); replayed by
  W20/W24. -/
  | capPrimary
  /-- The angular cap/edges tree of family `fam` (1-based, as in the docs: `Fam1..Fam6`), anchor
  `side` (`0` = left anchor `a0`, `1` = right anchor `a1`); replayed by W20/W24. -/
  | capAnchor (fam side : ℕ)
  | absent
deriving DecidableEq, Repr

/-! ## Words -/

structure Sr2Projection where
  r : ℚ
  /-- Projected name rate `y` (`m_U = o + y`). -/
  y : ℚ
  /-- Menu string rate `extra` (`a0`; `d_U = o − extra`). -/
  extra : ℚ
  /-- Price witness of the sparse gate of this projected product. -/
  fan : Sr2Fan
deriving DecidableEq, Repr

structure Sr2Word where
  /-- Key (prefix) rate `k`. -/
  k : ℚ
  /-- Section rate `m` (the `R − m` complement is the free row part). -/
  m : ℚ
  /-- Second section rate `f`. -/
  f : ℚ
  /-- Output rate `o`. -/
  o : ℚ
  /-- Optional projected visible section with a menu string; makes the product sparse-capable. -/
  proj : Option Sr2Projection := none
  /-- Optional explicit order (`order`), used by masked terminals instead of `terminal_order`. -/
  order : Option ℚ := none
deriving DecidableEq, Repr

/-- A terminal after a visible product: either the ordinary `"formula"` layout or two explicit
words (left endpoint `g = G`, right endpoint `g = w`). -/
inductive Sr2Terminal where
  /-- `terminal: "formula"`: `k′=(w−g+ℓ)/2`, `m′=.22+(w−g)/16`, `o′=.04`, `f′=A−w−k′−o′−.001`. -/
  | formula
  /-- Two explicit endpoint words. -/
  | list (left right : Sr2Word)
deriving DecidableEq, Repr

/-! ## Affine (masked) layouts -/

structure Sr2Masks where
  /-- Sites `(mask r, mass m)`: a `q`-bit mask with `0 < r < 2^q − 1` and a positive rate. -/
  sites : List (ℕ × ℚ)
  /-- Tilts per exchange power: `(power, z)` with one positive tilt per site. -/
  weights : List (ℚ × List ℚ)
deriving DecidableEq, Repr

/-- At the root the labels are read from the
keys `k v s k0 xf pa pb` (so `y = v`, `t = s`, `z = k0`, `vy = pa`, `vt = pb`). -/
structure Sr2Affine where
  /-- Key rate `k` (charged in the main moment). -/
  k : ℚ
  /-- Common-frame name rate `y` (root key `v`). -/
  y : ℚ
  /-- Tag rate `t` (root key `s`). -/
  t : ℚ
  /-- Kernel rate `z` (root key `k0`), charged in the pure moment with `t`. -/
  z : ℚ
  /-- Extra fixed rate `xf` of the O-joint alternative `ρ + xf`. -/
  xf : ℚ
  /-- New-source rate `vy` (root key `pa`). -/
  vy : ℚ
  /-- New-target rate `vt` (root key `pb`). -/
  vt : ℚ
  /-- Kernel cap `ρ` of the O section. -/
  rho : ℚ
  prime : ℕ
  /-- The fixed section `F` (`quota.f`). -/
  F : Sr2Masks
  /-- The omitted section `O` (`quota.o`). -/
  O : Sr2Masks
  /-- Price witness of the affine product's sparse gate. -/
  fan : Sr2Fan
deriving DecidableEq, Repr

/-- The masked-branch configuration `inner` of a turn family. -/
structure Sr2Inner where
  /-- Field prime (must be 17). -/
  prime : ℕ
  /-- Slope `a` of the inner grid: `0 < a ≤ u` for both powers. -/
  slope : ℚ
  /-- Inner `(main, pure)` exchange powers. -/
  powers : ℚ × ℚ
deriving DecidableEq, Repr

/-! ## Turn segments -/

structure Sr2FixedWord where
  /-- Order `w` of the segment product. -/
  w : ℚ
  /-- Key rate `k`. -/
  k : ℚ
  /-- Section rate `m`. -/
  m : ℚ
  /-- Section rate `f`. -/
  f : ℚ
  /-- Tilt `u ∈ (0, 1]` of the fee line `d + k + u(g − G) − χ(m, f, u)`. -/
  tilt : ℚ
  /-- Middle grid point (`G < mid < top`). -/
  mid : ℚ
  /-- Top grid point (`top < w`). -/
  top : ℚ
  /-- The words at `G, mid, top` (three, or two when `rep`). -/
  last : List Sr2Word
  /-- `last` ended with `"repeat"`: the final word is reused for the top point. -/
  rep : Bool := false
deriving DecidableEq, Repr

/-- A `masked` segment word: an inner affine layout with an inner grid. -/
structure Sr2MaskedWord where
  /-- Order `w`. -/
  w : ℚ
  /-- The affine labels, masks and gate witness (`k y t z xf vy vt rho prime quota weights fan`). -/
  aff : Sr2Affine
  /-- Inner grid base `b` (`G < 2b < top`). -/
  b : ℚ
  /-- Inner grid top `g` (`top ≤ w`). -/
  top : ℚ
  /-- Default order of the two terminal words (`terminal_order`). -/
  terminalOrder : ℚ
  /-- Terminal words at `g = G` and `g = top`. -/
  terminal : Sr2Word × Sr2Word
deriving DecidableEq, Repr

/-- One endpoint word of a turn segment, by branch term. -/
inductive Sr2SegWord where
  /-- `last`: a single visible word of order `w`. -/
  | last (w : ℚ) (word : Sr2Word)
  /-- `visible`: a visible word with loss `ell`, followed by a terminal. -/
  | visible (w : ℚ) (word : Sr2Word) (ell : ℚ) (terminal : Sr2Terminal)
  /-- `fixed`: a fixed-only product with a tilt/mid/top grid. -/
  | fixed (word : Sr2FixedWord)
  /-- `masked`: an inner affine layout. -/
  | masked (word : Sr2MaskedWord)
deriving DecidableEq, Repr

/-- The term of a branch `side/term`. -/
inductive Sr2Term where
  | masked
  | visible
  | fixed
  | last
deriving DecidableEq, Repr

/-- A branch mode `same|swap / masked|visible|fixed|last`. -/
structure Sr2Mode where
  /-- `true` for `swap` (transpose the child), `false` for `same`. -/
  swap : Bool
  /-- Segment term. -/
  term : Sr2Term
deriving DecidableEq, Repr

structure Sr2TurnAnchor where
  /-- Exchange `x` of the anchor. -/
  x : ℚ
  /-- Anchor order `w` (`c·w < p`). -/
  w : ℚ
  /-- Anchor saving `d`. -/
  d : ℚ
  /-- The anchor's affine layout. -/
  aff : Sr2Affine
  /-- Turn line intercepts `(b_main, b_pure)`; the fee is `max_i (b_i + g·u_i)`. -/
  base : ℚ × ℚ
  /-- Knots `0 = g₀ < g₁ < …`; one segment per consecutive pair. -/
  knots : List ℚ
  /-- Per segment, the words at its left and right knot. -/
  steps : List (Sr2SegWord × Sr2SegWord)
deriving DecidableEq, Repr

/-! ## Grouped / individual anchors -/

/-- The nested section of a grouped/individual anchor (chunks `oi, of, yi, yf`). -/
structure Sr2Section where
  /-- Inner chunk output `oi` (`0` or `0 < oi < S`). -/
  oi : ℚ
  /-- Outer chunk output `of` (`0` or positive). -/
  of : ℚ
  /-- Inner chunk name rate `yi` (`0` or `0 < yi < h`). -/
  yi : ℚ
  /-- Outer chunk name rate `yf` (`0` or `0 < yf < k − h`). -/
  yf : ℚ
  /-- Price witness of the nested product's sparse gate. -/
  fan : Sr2Fan
deriving DecidableEq, Repr

/-- A grid vertex: a visible word at grid point `g` with slope `t` to the next vertex. -/
structure Sr2Vertex where
  /-- The visible word. -/
  word : Sr2Word
  /-- Grid point `g`. -/
  g : ℚ
  /-- Slope `t ∈ [0,1]` of the segment starting here (ignored on the last vertex; `0` if absent). -/
  t : ℚ := 0
deriving DecidableEq, Repr

structure Sr2Branch where
  /-- Loss `ℓ`. -/
  ell : ℚ
  /-- Cap `bound` on the key rate of the branch. -/
  bound : ℚ
  /-- Terminal after the capped end state. -/
  terminal : Sr2Terminal
  /-- Grid vertices, first at `g = 0`, last at `g = top` (or the repeat). -/
  vertices : List Sr2Vertex
  /-- `vertices` ended with `"repeat"`: the last vertex is reused at `g = top`. -/
  rep : Bool := false
deriving DecidableEq, Repr

structure Sr2HighAnchor where
  /-- Exchange `x`. -/
  x : ℚ
  /-- Order `w`. -/
  w : ℚ
  /-- Saving `d`. -/
  d : ℚ
  /-- Key rate `k`. -/
  k : ℚ
  /-- Section rate `m`. -/
  m : ℚ
  /-- Section rate `f`. -/
  f : ℚ
  /-- Group key rate `h` (`> 0` grouped, `= 0` individual). -/
  h : ℚ
  /-- Group size rate `S` (`> 0` grouped, `= 0` individual). -/
  S : ℚ
  /-- Optional nested section. -/
  sec : Option Sr2Section := none
  /-- `inside` grid (grouped only). -/
  inside : Option Sr2Branch := none
  /-- `outside` grid. -/
  outside : Sr2Branch
deriving DecidableEq, Repr

/-! ## Families, primary, certificate -/

inductive Sr2FamilyKind where
  /-- A turn family: `(main, pure)` powers, one mode per segment, the inner masked config and the
  two anchors. -/
  | turn (powers : ℚ × ℚ) (branches : List Sr2Mode) (inner : Sr2Inner) (a0 a1 : Sr2TurnAnchor)
  /-- A grouped family (inside and outside grids). -/
  | grouped (a0 a1 : Sr2HighAnchor)
  /-- An individual family (outside grid only). -/
  | individual (a0 a1 : Sr2HighAnchor)
deriving DecidableEq, Repr

/-- A family: the charged right end `until` (the stop) and its kind. -/
structure Sr2Family where
  /-- Charged right end of the family's exchange interval (`until`). -/
  stop : ℚ
  /-- Kind and anchors. -/
  kind : Sr2FamilyKind
deriving DecidableEq, Repr

/-- `(x, d)` of the two anchors of a family (interpolation data). -/
def Sr2FamilyKind.ends : Sr2FamilyKind → (ℚ × ℚ) × (ℚ × ℚ)
  | .turn _ _ _ a0 a1 => ((a0.x, a0.d), (a1.x, a1.d))
  | .grouped a0 a1 => ((a0.x, a0.d), (a1.x, a1.d))
  | .individual a0 a1 => ((a0.x, a0.d), (a1.x, a1.d))

/-- `(x, w)` of the two anchors of a family. -/
def Sr2FamilyKind.orders : Sr2FamilyKind → (ℚ × ℚ) × (ℚ × ℚ)
  | .turn _ _ _ a0 a1 => ((a0.x, a0.w), (a1.x, a1.w))
  | .grouped a0 a1 => ((a0.x, a0.w), (a1.x, a1.w))
  | .individual a0 a1 => ((a0.x, a0.w), (a1.x, a1.w))

/-- The primary (root) product. -/
structure Sr2Primary where
  /-- Root affine layout (labels from keys `k v s k0 xf pa pb`). -/
  aff : Sr2Affine
  /-- Root `(main u, pure v)` exchange powers. -/
  powers : ℚ × ℚ
  /-- Primary price (billed as `b + w + price`). -/
  price : ℚ
deriving DecidableEq, Repr

structure SrCert2 where
  /-- `cut = 1 − c`. -/
  cut : ℚ
  /-- `ν`. -/
  nu : ℚ
  /-- Outer order `p`. -/
  p : ℚ
  /-- Target exponent. -/
  target : ℚ
  /-- Start of the exchange schedule (`0`). -/
  start : ℚ
  /-- Root product. -/
  primary : Sr2Primary
  /-- The six families in schedule order. -/
  families : List Sr2Family
deriving DecidableEq, Repr

namespace SrCert2

/-- `c = 1 − cut`. -/
def c (C : SrCert2) : ℚ := 1 - C.cut
/-- `J = cut / c`. -/
def J (C : SrCert2) : ℚ := C.cut / C.c
/-- `H = 3 + J − ν`. -/
def H (C : SrCert2) : ℚ := 3 + C.J - C.nu

end SrCert2

/-- Root-label aliases (`v, s, k0, pa, pb`). -/
def Sr2Primary.v (P : Sr2Primary) : ℚ := P.aff.y
/-- Root tag `s`. -/
def Sr2Primary.s (P : Sr2Primary) : ℚ := P.aff.t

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
# Affine moments: multi-power `srThetaNums` columns (`ModSr2LayAffineKindMomTheta`)

`srThetaNums q r sBits joint L` evaluates one θ-numerator per power table in `L`, by three
different code paths (one table, two tables, a fold for three or more). Here all three are shown
to equal the column-wise formula `sr2lktS`:

* `sr2lkt_thetaNums_map`: `srThetaNums q r sBits joint (P.map g) =
  P.map (fun t => srUp (sr2lktS q r sBits joint (g t)) (sr2lktTot q joint))`;
* `sr2lkt_thetaNums_single`: the one-table head is `srUp (sr2lktS …) (sr2lktTot …)`.

So entry `k` of a multi-power evaluation is the single-power numerator of the `k`-th table,
which is what the section bounds (`sr2lkmThSep`, `sr2lkmThJoint`) use.
-/

namespace APSPResearch.Modular.SharedRows

open APSPResearch.Modular

/-- Exchange count at multiplier `a` and shift `b`, as computed inside `srThetaNums`. -/
def sr2lktCnt (q r : ℕ) (sBits : List ℕ) (a b : ℕ) : ℕ :=
  srPopCount32 (((((srScaleMask q sBits a) <<< b) ||| ((srScaleMask q sBits a) >>> (q - b))) &&&
    ((1 <<< q) - 1)) &&& (((1 <<< q) - 1) ^^^ r))

/-- Multipliers used: `[1]` (joint) or `1, …, q-1` (separated). -/
def sr2lktA (q : ℕ) (joint : Bool) : List ℕ :=
  if joint then [1] else (List.range (q - 1)).map (· + 1)

/-- Denominator `q` (joint) or `q(q-1)` (separated). -/
def sr2lktTot (q : ℕ) (joint : Bool) : ℕ :=
  if joint then q else q * (q - 1)

/-- Unrounded θ-numerator sum for one power table. -/
def sr2lktS (q r : ℕ) (sBits : List ℕ) (joint : Bool) (bp : List ℕ) : ℕ :=
  ((sr2lktA q joint).map fun a =>
    ((List.range q).map fun b => bp.getD (sr2lktCnt q r sBits a b) 0).sum).sum

theorem sr2lkt_loop1B (q allMask notR uA : ℕ) (bp : List ℕ) (n acc : ℕ) :
    srThetaLoop1B q allMask notR uA bp n acc =
      acc + ((List.range n).map fun b =>
        bp.getD (srPopCount32 ((((uA <<< b) ||| (uA >>> (q - b))) &&& allMask) &&& notR)) 0).sum := by
  induction n generalizing acc with
  | zero => simp [srThetaLoop1B]
  | succ n ih => rw [srThetaLoop1B, ih, List.sum_range_succ]; omega

theorem sr2lkt_loop2B (q allMask notR uA : ℕ) (bp1 bp2 : List ℕ) (n acc1 acc2 : ℕ) :
    srThetaLoop2B q allMask notR uA bp1 bp2 n acc1 acc2 =
      (acc1 + ((List.range n).map fun b =>
        bp1.getD (srPopCount32 ((((uA <<< b) ||| (uA >>> (q - b))) &&& allMask) &&& notR)) 0).sum,
       acc2 + ((List.range n).map fun b =>
        bp2.getD (srPopCount32 ((((uA <<< b) ||| (uA >>> (q - b))) &&& allMask) &&& notR)) 0).sum) := by
  induction n generalizing acc1 acc2 with
  | zero => simp [srThetaLoop2B]
  | succ n ih =>
    rw [srThetaLoop2B, ih, List.sum_range_succ, List.sum_range_succ]
    ext <;> simp only <;> omega

theorem sr2lkt_loop1A (q allMask notR : ℕ) (sBits bp : List ℕ) (n acc : ℕ) :
    srThetaLoop1A q allMask notR sBits bp n acc =
      acc + ((List.range n).map fun a =>
        ((List.range q).map fun b =>
          bp.getD (srPopCount32 (((((srScaleMask q sBits (a + 1)) <<< b) |||
            ((srScaleMask q sBits (a + 1)) >>> (q - b))) &&& allMask) &&& notR)) 0).sum).sum := by
  induction n generalizing acc with
  | zero => simp [srThetaLoop1A]
  | succ n ih => rw [srThetaLoop1A, ih, sr2lkt_loop1B, List.sum_range_succ]; omega

theorem sr2lkt_loop2A (q allMask notR : ℕ) (sBits bp1 bp2 : List ℕ) (n acc1 acc2 : ℕ) :
    srThetaLoop2A q allMask notR sBits bp1 bp2 n acc1 acc2 =
      (acc1 + ((List.range n).map fun a =>
        ((List.range q).map fun b =>
          bp1.getD (srPopCount32 (((((srScaleMask q sBits (a + 1)) <<< b) |||
            ((srScaleMask q sBits (a + 1)) >>> (q - b))) &&& allMask) &&& notR)) 0).sum).sum,
       acc2 + ((List.range n).map fun a =>
        ((List.range q).map fun b =>
          bp2.getD (srPopCount32 (((((srScaleMask q sBits (a + 1)) <<< b) |||
            ((srScaleMask q sBits (a + 1)) >>> (q - b))) &&& allMask) &&& notR)) 0).sum).sum) := by
  induction n generalizing acc1 acc2 with
  | zero => simp [srThetaLoop2A]
  | succ n ih =>
    rw [srThetaLoop2A]
    simp only [sr2lkt_loop2B]
    rw [ih, List.sum_range_succ, List.sum_range_succ]
    ext <;> simp only <;> omega

/-- `zipWith` of two maps over the same list. -/
theorem sr2lkt_zipWith_map {α β γ δ : Type*} (f : β → γ → δ) (P : List α) (F : α → β) (g : α → γ) :
    List.zipWith f (P.map F) (P.map g) = P.map fun t => f (F t) (g t) := by
  induction P with
  | nil => rfl
  | cons t P ih => simp [ih]

theorem sr2lkt_fold_inner {α : Type*} (P : List α) (g : α → List ℕ) (c : ℕ → ℕ) (bs : List ℕ)
    (F : α → ℕ) :
    bs.foldl (fun accB b => List.zipWith (fun s bp => s + bp.getD (c b) 0) accB (P.map g)) (P.map F) =
      P.map fun t => F t + (bs.map fun b => (g t).getD (c b) 0).sum := by
  induction bs generalizing F with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, sr2lkt_zipWith_map, ih]
    congr 1; funext t; simp [List.sum_cons]; omega

theorem sr2lkt_fold_outer {α : Type*} (P : List α) (g : α → List ℕ) (c : ℕ → ℕ → ℕ) (as bs : List ℕ)
    (F : α → ℕ) :
    as.foldl (fun accA a => bs.foldl (fun accB b =>
        List.zipWith (fun s bp => s + bp.getD (c a b) 0) accB (P.map g)) accA) (P.map F) =
      P.map fun t => F t + (as.map fun a => (bs.map fun b => (g t).getD (c a b) 0).sum).sum := by
  induction as generalizing F with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons, sr2lkt_fold_inner, ih]
    congr 1; funext t; simp [List.sum_cons]; omega

/-- The fold branch of `srThetaNums` (three or more tables) in column form. -/
theorem sr2lkt_fold_branch {α : Type*} (q r : ℕ) (sBits : List ℕ) (joint : Bool) (P : List α)
    (g : α → List ℕ) :
    (((if joint then [1] else (List.range (q - 1)).map (· + 1)).foldl (fun accA a =>
      (List.range q).foldl (fun accB b =>
        List.zipWith (fun s bp => s + bp.getD (sr2lktCnt q r sBits a b) 0) accB (P.map g)) accA)
      ((P.map g).map fun _ => 0)).map fun s => srUp s (if joint then q else q * (q - 1))) =
      P.map fun t => srUp (sr2lktS q r sBits joint (g t)) (sr2lktTot q joint) := by
  rw [List.map_map, show ((fun _ => (0 : ℕ)) ∘ g) = fun _ => 0 from rfl,
    sr2lkt_fold_outer, List.map_map]
  congr 1; funext t
  simp only [Function.comp, zero_add, sr2lktS, sr2lktA, sr2lktTot]

/-- **Column form of `srThetaNums`**: every evaluation path gives, per table, the rounded
column sum `srUp (sr2lktS …) (sr2lktTot …)`. -/
theorem sr2lkt_thetaNums_map {α : Type*} (q r : ℕ) (sBits : List ℕ) (joint : Bool) (P : List α)
    (g : α → List ℕ) :
    srThetaNums q r sBits joint (P.map g) =
      P.map fun t => srUp (sr2lktS q r sBits joint (g t)) (sr2lktTot q joint) := by
  rcases P with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, P⟩⟩⟩
  · rw [← sr2lkt_fold_branch]; rfl
  · cases joint
    · simp [srThetaNums, sr2lkt_loop1A, sr2lktS, sr2lktA, sr2lktTot, sr2lktCnt, List.map_map,
        Function.comp_def]
    · simp [srThetaNums, sr2lkt_loop1B, sr2lktS, sr2lktA, sr2lktTot, sr2lktCnt]
  · cases joint
    · simp [srThetaNums, sr2lkt_loop2A, sr2lktS, sr2lktA, sr2lktTot, sr2lktCnt, List.map_map,
        Function.comp_def]
    · simp [srThetaNums, sr2lkt_loop2B, sr2lktS, sr2lktA, sr2lktTot, sr2lktCnt]
  · rw [← sr2lkt_fold_branch]
    rfl

/-- One-table head: `(srThetaNums q r sBits joint [bp]).headD 0 = srUp (sr2lktS …) (sr2lktTot …)`. -/
theorem sr2lkt_thetaNums_single (q r : ℕ) (sBits : List ℕ) (joint : Bool) (bp : List ℕ) :
    (srThetaNums q r sBits joint [bp]).headD 0 = srUp (sr2lktS q r sBits joint bp) (sr2lktTot q joint) := by
  have h := sr2lkt_thetaNums_map q r sBits joint [()] (fun _ => bp)
  simp only [List.map_cons, List.map_nil] at h
  rw [h]; rfl

/-- Entry form: the multi-table evaluation is the single-table numerator, per table. -/
theorem sr2lkt_thetaNums_map_single {α : Type*} (q r : ℕ) (sBits : List ℕ) (joint : Bool)
    (P : List α) (g : α → List ℕ) :
    srThetaNums q r sBits joint (P.map g) =
      P.map fun t => (srThetaNums q r sBits joint [g t]).headD 0 := by
  rw [sr2lkt_thetaNums_map]; simp only [sr2lkt_thetaNums_single]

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
# Affine kind, `hBq`: block products as powers of `N` (`ModSr2LayAffineKindTestsBqPow`)

Prefix `sr2lbq`. Spec-free. With `ns_j` blocks of type `j`, `λ_j Lr ≤ ns_j bw ≤ λ_j Lr + bw`,
`Lr = (log₂ N + 1)(1 + q)`, `0 ≤ q ≤ 1`, `0 ≤ λ_j ≤ 1`, a per-block factor `2^{k_j} 2^{-bw g_j}`
multiplies to (`sr2lbq_pow`)

  `Π_j (2^{k_j} 2^{-bw g_j})^{ns_j} ≤ 2^{Dc} N^{-Σ_j λ_j g_j + e}`,

`e = sr2lbqEe k g bw q = 2 Σ_j k_j / bw + q Σ_j |g_j|` and the constant
`Dc = sr2lbqDc k g bw = Σ_j (bw |g_j| + k_j) + 2 Σ_j |g_j| + 4 Σ_j k_j / bw` (independent of `N`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The exponent error `2 Σ_j k_j / bw + q Σ_j |g_j|`. -/
def sr2lbqEe {ι : Type*} [Fintype ι] (k : ι → ℕ) (g : ι → ℚ) (bw : ℕ) (q : ℚ) : ℚ :=
  2 * (∑ j, (k j : ℚ)) / bw + q * ∑ j, |g j|

/-- The constant `Σ_j (bw |g_j| + k_j) + 2 Σ_j |g_j| + 4 Σ_j k_j / bw`. -/
def sr2lbqDc {ι : Type*} [Fintype ι] (k : ι → ℕ) (g : ι → ℚ) (bw : ℕ) : ℚ :=
  ∑ j, ((bw : ℚ) * |g j| + k j) + 2 * ∑ j, |g j| + 4 * (∑ j, (k j : ℚ)) / bw

/-- `2^{(log₂ N + 1) x} ≤ 2^{|x|} N^x`. -/
theorem sr2lbq_two_log2 {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    (2 : ℝ) ^ (((Nat.log2 N : ℝ) + 1) * x) ≤ (2 : ℝ) ^ |x| * (N : ℝ) ^ x := by
  have hN0 : N ≠ 0 := by omega
  have h1 : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.log2_self_le hN0
  have h2 : (N : ℝ) < ((2 ^ (Nat.log2 N + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.lt_log2_self
  push_cast at h1 h2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (2 : ℝ) ^ (((Nat.log2 N : ℝ) + 1) * x) = ((2 : ℝ) ^ (Nat.log2 N + 1)) ^ x := by
    rw [Real.rpow_mul (by norm_num)]; norm_cast
  rw [e]
  rcases le_total 0 x with hx | hx
  · have hb : (2 : ℝ) ^ (Nat.log2 N + 1) ≤ 2 * N := by rw [pow_succ]; linarith
    calc ((2 : ℝ) ^ (Nat.log2 N + 1)) ^ x ≤ (2 * (N : ℝ)) ^ x :=
          Real.rpow_le_rpow (by positivity) hb hx
      _ = (2 : ℝ) ^ x * (N : ℝ) ^ x := Real.mul_rpow (by norm_num) hNpos.le
      _ = _ := by rw [abs_of_nonneg hx]
  · calc ((2 : ℝ) ^ (Nat.log2 N + 1)) ^ x ≤ (N : ℝ) ^ x :=
          Real.rpow_le_rpow_of_nonpos hNpos h2.le hx
      _ ≤ (2 : ℝ) ^ |x| * (N : ℝ) ^ x := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ |x| := Real.one_le_rpow (by norm_num) (abs_nonneg x)
          have : (0 : ℝ) ≤ (N : ℝ) ^ x := by positivity
          nlinarith

section Pow

variable {ι : Type*} [Fintype ι]

/-- One type's exponent: `ns (k − bw g) ≤ Lr λ k / bw + k − Lr λ g + bw |g|`. -/
theorem sr2lbq_exp_one {ns k : ℕ} {g lam : ℚ} {bw : ℕ} (hbw : 0 < bw) {Lr : ℝ}
    (hlo : (lam : ℝ) * Lr ≤ ns * bw) (hhi : (ns : ℝ) * bw ≤ lam * Lr + bw) :
    (ns : ℝ) * ((k : ℝ) - bw * g) ≤
      Lr * ((lam : ℝ) * k / bw) + k - Lr * ((lam : ℝ) * g) + bw * |(g : ℝ)| := by
  have hb : (0 : ℝ) < bw := by exact_mod_cast hbw
  have hk : (ns : ℝ) * k ≤ Lr * ((lam : ℝ) * k / bw) + k := by
    have : (ns : ℝ) ≤ (lam : ℝ) * Lr / bw + 1 := by
      rw [div_add_one hb.ne', le_div_iff₀ hb]; linarith
    calc (ns : ℝ) * k ≤ ((lam : ℝ) * Lr / bw + 1) * k :=
          mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
      _ = _ := by field_simp; (try ring)
  have hg : -((ns : ℝ) * (bw * g)) ≤ -(Lr * ((lam : ℝ) * g)) + bw * |(g : ℝ)| := by
    rcases le_total 0 (g : ℝ) with h0 | h0
    · rw [abs_of_nonneg h0]
      have := mul_le_mul_of_nonneg_right hlo h0
      nlinarith
    · rw [abs_of_nonpos h0]
      have := mul_le_mul_of_nonneg_right hhi (neg_nonneg.2 h0)
      nlinarith
  nlinarith

/-- **Block products as powers of `N`.** -/
theorem sr2lbq_pow (ns k : ι → ℕ) (g lam : ι → ℚ) {bw : ℕ} (hbw : 0 < bw) {N : ℕ} (hN : 1 ≤ N)
    {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hlam0 : ∀ j, 0 ≤ lam j) (hlam1 : ∀ j, lam j ≤ 1)
    (hlo : ∀ j, (lam j : ℝ) * (((Nat.log2 N : ℝ) + 1) * (1 + q)) ≤ ns j * bw)
    (hhi : ∀ j, (ns j : ℝ) * bw ≤ lam j * (((Nat.log2 N : ℝ) + 1) * (1 + q)) + bw) :
    ∏ j, ((2 : ℝ) ^ k j * (2 : ℝ) ^ (-((bw : ℝ) * g j))) ^ ns j ≤
      (2 : ℝ) ^ ((sr2lbqDc k g bw : ℚ) : ℝ) *
        (N : ℝ) ^ (((-(∑ j, lam j * g j) + sr2lbqEe k g bw q : ℚ)) : ℝ) := by
  have hb : (0 : ℝ) < bw := by exact_mod_cast hbw
  set ℓ : ℝ := (Nat.log2 N : ℝ) + 1 with hℓ
  have hℓ0 : 0 ≤ ℓ := by positivity
  set Lr := ℓ * (1 + (q : ℝ)) with hLr
  -- factors as powers of two
  have hfac : ∀ j, ((2 : ℝ) ^ k j * (2 : ℝ) ^ (-((bw : ℝ) * g j))) ^ ns j =
      (2 : ℝ) ^ ((ns j : ℝ) * ((k j : ℝ) - bw * g j)) := by
    intro j
    rw [← Real.rpow_natCast (2 : ℝ) (k j), ← Real.rpow_add (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    (try ring_nf)
  simp_rw [hfac]
  rw [← Real.rpow_sum_of_pos (by norm_num)]
  -- the exponent
  set G : ℝ := ∑ j, |(g j : ℝ)| with hG
  set K' : ℝ := (∑ j, (k j : ℝ)) / bw with hK'
  set G1 : ℝ := ∑ j, (lam j : ℝ) * g j with hG1
  have hG0 : 0 ≤ G := sum_nonneg fun j _ => abs_nonneg _
  have hK0 : 0 ≤ K' := by positivity
  have hsum : ∑ j, (ns j : ℝ) * ((k j : ℝ) - bw * g j) ≤
      Lr * (∑ j, (lam j : ℝ) * k j / bw) + ∑ j, (k j : ℝ) - Lr * G1 + bw * G := by
    have := sum_le_sum fun j (_ : j ∈ univ) => sr2lbq_exp_one (k := k j) (g := g j) hbw (hlo j) (hhi j)
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at this
    simpa [hG1, hG] using this
  have hκ : ∑ j, (lam j : ℝ) * k j / bw ≤ K' := by
    rw [hK', sum_div]
    refine sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ hb.le
    have : (lam j : ℝ) ≤ 1 := by exact_mod_cast hlam1 j
    have : (0 : ℝ) ≤ k j := Nat.cast_nonneg _
    nlinarith
  have hκ0 : 0 ≤ ∑ j, (lam j : ℝ) * k j / bw :=
    sum_nonneg fun j _ => by
      have : (0 : ℝ) ≤ lam j := (by exact_mod_cast hlam0 j)
      positivity
  have hG1G : |G1| ≤ G := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    have h1 : |(lam j : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by exact_mod_cast hlam0 j)]; exact_mod_cast hlam1 j
    nlinarith [abs_nonneg (g j : ℝ)]
  have hq0' : (0 : ℝ) ≤ q := by exact_mod_cast hq0
  have hq1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  set e : ℝ := 2 * K' + q * G with he
  set x : ℝ := -G1 + e with hx
  have hLrx : Lr * (∑ j, (lam j : ℝ) * k j / bw) - Lr * G1 ≤ ℓ * x := by
    have a1 : (1 + (q : ℝ)) * (∑ j, (lam j : ℝ) * k j / bw) ≤ 2 * K' := by nlinarith
    have a2 : -((1 + (q : ℝ)) * G1) ≤ -G1 + q * G := by
      have := neg_abs_le G1
      nlinarith [abs_nonneg G1]
    have := mul_le_mul_of_nonneg_left (by linarith : (1 + (q : ℝ)) * (∑ j, (lam j : ℝ) * k j / bw)
      - (1 + (q : ℝ)) * G1 ≤ x) hℓ0
    rw [hLr]; nlinarith
  set Dk : ℝ := ∑ j, (k j : ℝ) + bw * G with hDk
  have hexp : ∑ j, (ns j : ℝ) * ((k j : ℝ) - bw * g j) ≤ ℓ * x + Dk := by linarith
  have hxabs : |x| ≤ 2 * G + 2 * K' := by
    rw [hx, he]
    have := abs_add_le (-G1) (2 * K' + q * G)
    rw [abs_neg] at this
    have : |2 * K' + (q : ℝ) * G| = 2 * K' + q * G := abs_of_nonneg (by positivity)
    nlinarith
  calc (2 : ℝ) ^ (∑ j, (ns j : ℝ) * ((k j : ℝ) - bw * g j))
      ≤ (2 : ℝ) ^ (Dk + ℓ * x) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (2 : ℝ) ^ Dk * (2 : ℝ) ^ (ℓ * x) := Real.rpow_add (by norm_num) _ _
    _ ≤ (2 : ℝ) ^ Dk * ((2 : ℝ) ^ |x| * (N : ℝ) ^ x) :=
        mul_le_mul_of_nonneg_left (sr2lbq_two_log2 hN x) (by positivity)
    _ ≤ (2 : ℝ) ^ Dk * ((2 : ℝ) ^ (2 * G + 2 * K') * (N : ℝ) ^ x) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hxabs
    _ = (2 : ℝ) ^ (Dk + (2 * G + 2 * K')) * (N : ℝ) ^ x := by
        rw [Real.rpow_add (by norm_num) Dk]; ring
    _ ≤ _ := by
        have hD : Dk + (2 * G + 2 * K') ≤ ((sr2lbqDc k g bw : ℚ) : ℝ) := by
          unfold sr2lbqDc
          push_cast
          rw [hDk, hG, hK', sum_add_distrib, ← mul_sum]
          have : (0 : ℝ) ≤ (∑ j, (k j : ℝ)) / bw := by positivity
          have : (4 * ∑ j, (k j : ℝ)) / bw = 4 * ((∑ j, (k j : ℝ)) / bw) := by ring
          linarith
        have hxe : x = (((-(∑ j, lam j * g j) + sr2lbqEe k g bw q : ℚ)) : ℝ) := by
          unfold sr2lbqEe; push_cast; rw [hx, he, hG1, hK', hG]; ring
        rw [← hxe]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hD) (by positivity)

end Pow

end APSPResearch.Modular.SharedRows

end
end

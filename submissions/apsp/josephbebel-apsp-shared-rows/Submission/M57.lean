module

public import Mathlib
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Finset.Preimage
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Submission.M13
public import Submission.M25
public meta import Submission.M3
public import Submission.M39
public import Submission.M40
public import Submission.M58
public import Submission.M59
public import Submission.M62
public import Submission.M63
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Cascade/PoissonLaplace.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Variational/StableLogIntensity.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Variational/StableLaplaceConstant.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Cascade/PoissonWeightedTotal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Sphere/SphereIsometryMap.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Variational/NormSquareBand.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Variational/HeatTilt.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Variational/BoundedC1.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Cascade/StableCascade.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Variational/StableMassKernel.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Variational/StableTotalBiasedLaw.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Variational/MarkedTotalBiasedLaw.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Cascade/WeightedTotalBiasedLaw.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Variational/FocusedShapeProbability.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Variational/ProductMarkLaw.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Variational/PiMarkLaw.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Sphere/SphereBridge.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Sphere/SphereHeat.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Probability/Perceptron/Sphere/GaussianPolar.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/AngularWidth.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/FlatLaw.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/PlacedDiagonal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/BinaryJointConvexity.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/DyadicSegment/GeodesicExtensionGrid.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/DyadicSegment/GeodesicExtensionTimes.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/GeodesicExtensionSegments.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/MetricLimitComplete.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


/-!
# R2e: the algebraic half of the barycenter test (Liu (B.3)–(B.5))

The variance bound `V` of (B.3) in
the upper-side coordinates `sᵢ = Sᵢ/Δ`, `ε = Σ sᵢ - 2 = E/Δ`, `tᵢ = 2sᵢ - ε = Tᵢ/Δ`,
`cᵢ = mᵢ/tᵢ`, `Ψ = ¼ t₀t₁t₂((Σc)² - 2Σc²)`, `V = Σ_cyc mᵢmⱼ s_k² - εΨ`.
-/

namespace APSPResearch
namespace Modular

section
variable (z₀ z₁ z₂ m₀ m₁ m₂ : ℝ)

/-- Upper sides `sᵢ = Sᵢ/Δ`. -/
noncomputable def fs (zi : ℝ) : ℝ := fS z₀ z₁ z₂ zi / fDelta z₀ z₁ z₂

/-- The variance bound `V` of (B.3). -/
noncomputable def fV : ℝ :=
  let s₀ := fs z₀ z₁ z₂ z₀
  let s₁ := fs z₀ z₁ z₂ z₁
  let s₂ := fs z₀ z₁ z₂ z₂
  let ε := s₀ + s₁ + s₂ - 2
  let t₀ := 2 * s₀ - ε
  let t₁ := 2 * s₁ - ε
  let t₂ := 2 * s₂ - ε
  let c₀ := m₀ / t₀
  let c₁ := m₁ / t₁
  let c₂ := m₂ / t₂
  let Ψ := t₀ * t₁ * t₂ * ((c₀ + c₁ + c₂) ^ 2 - 2 * (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2)) / 4
  m₀ * m₁ * s₂ ^ 2 + m₁ * m₂ * s₀ ^ 2 + m₂ * m₀ * s₁ ^ 2 - ε * Ψ

/-- Liu's `Q_m` of (B.4). -/
def fQ : ℝ :=
  let T₀ := fT z₀ z₁ z₂ z₀
  let T₁ := fT z₀ z₁ z₂ z₁
  let T₂ := fT z₀ z₁ z₂ z₂
  let E := fE z₀ z₁ z₂
  let r₀ := fR z₀ z₁ z₂ z₁ z₂
  let r₁ := fR z₀ z₁ z₂ z₂ z₀
  let r₂ := fR z₀ z₁ z₂ z₀ z₁
  fR3 z₀ z₁ z₂ * (m₁ * m₂ * (T₀ ^ 2 + E ^ 2) + m₂ * m₀ * (T₁ ^ 2 + E ^ 2) +
      m₀ * m₁ * (T₂ ^ 2 + E ^ 2)) +
    m₀ ^ 2 * (z₁ * z₂ * T₁ * T₂ * r₁ * r₂) + m₁ ^ 2 * (z₂ * z₀ * T₂ * T₀ * r₂ * r₀) +
    m₂ ^ 2 * (z₀ * z₁ * T₀ * T₁ * r₀ * r₁)

end

set_option linter.unusedVariables false in
/-- **R2e-1 (B.4)**: `4 R Δ² V = Q_m` on the open simplex (positive coordinates). -/
def modB4_identity.stmt (z₀ z₁ z₂ m₀ m₁ m₂ : ℝ) (h₀ : 0 < z₀) (h₁ : 0 < z₁) (h₂ : 0 < z₂) (_ :
    4 * fR3 z₀ z₁ z₂ * fDelta z₀ z₁ z₂ ^ 2 * fV z₀ z₁ z₂ m₀ m₁ m₂ = fQ z₀ z₁ z₂ m₀ m₁ m₂) :
    Prop := True

set_option linter.unusedVariables false in
/-- **R2e-2 (B.5), algebraic step**: with masses summing to one and a distance vector `r`
(`r = (d(A,U), d(C,U), d(B,U))`) whose weighted second moment is at most `V`, the test
`J ≥ 0`, mass form `≥ 0` gives `b·s + g·r ≤ price` (Cauchy–Schwarz, `R > 0`, (B.4)). -/
def modB5_alg.stmt (a : IncAxes) (z₀ z₁ z₂ m₀ m₁ m₂ r₀ r₁ r₂ : ℝ)
    (h₀ : 0 < z₀) (h₁ : 0 < z₁) (h₂ : 0 < z₂) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hm : m₀ + m₁ + m₂ = 1) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (ht : 0 ≤ a.t) (hp : 0 ≤ a.p) (hq : 0 ≤ a.q)
    (hR : m₀ * r₀ ^ 2 + m₁ * r₁ ^ 2 + m₂ * r₂ ^ 2 ≤ fV z₀ z₁ z₂ m₀ m₁ m₂)
    (hJ : 0 ≤ fJ z₀ z₁ z₂ a) (hF : 0 ≤ fMass z₀ z₁ z₂ a m₀ m₁ m₂) (_ :
    fs z₀ z₁ z₂ z₀ + ((a.w : ℝ) - a.p) * fs z₀ z₁ z₂ z₁ + ((a.l : ℝ) - a.q) * fs z₀ z₁ z₂ z₂ +
      (a.t : ℝ) * r₀ + (a.q : ℝ) * r₁ + (a.p : ℝ) * r₂ ≤ a.price) :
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


namespace APSPResearch
namespace Modular

theorem modPa_Tpos {z₀ z₁ z₂ : ℝ} (h₀ : 0 < z₀) (h₁ : 0 < z₁) (h₂ : 0 < z₂) :
    0 < fT z₀ z₁ z₂ z₀ ∧ 0 < fT z₀ z₁ z₂ z₁ ∧ 0 < fT z₀ z₁ z₂ z₂ := by
  unfold fT fS fE fZ
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_pos h₀ h₁, mul_pos h₁ h₂, mul_pos h₀ h₂,
    mul_pos (mul_pos h₀ h₁) h₂, mul_pos h₀ h₀, mul_pos h₁ h₁, mul_pos h₂ h₂,
    mul_pos (mul_pos h₀ h₀) h₁, mul_pos (mul_pos h₀ h₀) h₂, mul_pos (mul_pos h₁ h₁) h₀,
    mul_pos (mul_pos h₁ h₁) h₂, mul_pos (mul_pos h₂ h₂) h₀, mul_pos (mul_pos h₂ h₂) h₁]

set_option maxRecDepth 100000 in
theorem modB4_identity_done : stub_pi% @modB4_identity.stmt := by
  intro z₀ z₁ z₂ m₀ m₁ m₂ h₀ h₁ h₂
  obtain ⟨p₀, p₁, p₂⟩ := modPa_Tpos h₀ h₁ h₂
  have hD : fDelta z₀ z₁ z₂ ≠ 0 := by
    unfold fDelta fZ
    have : 0 < (z₀+z₁+z₂-z₀)*(z₀+z₁+z₂-z₁)*(z₀+z₁+z₂-z₂) := by
      apply mul_pos; apply mul_pos <;> linarith
      linarith
    exact this.ne'
  have hε : fs z₀ z₁ z₂ z₀ + fs z₀ z₁ z₂ z₁ + fs z₀ z₁ z₂ z₂ - 2 = fE z₀ z₁ z₂ / fDelta z₀ z₁ z₂ := by
    unfold fs; field_simp; unfold fS fDelta fE fZ; ring
  have ht : ∀ zi, 2 * fs z₀ z₁ z₂ zi - (fs z₀ z₁ z₂ z₀ + fs z₀ z₁ z₂ z₁ + fs z₀ z₁ z₂ z₂ - 2)
      = fT z₀ z₁ z₂ zi / fDelta z₀ z₁ z₂ := by
    intro zi; rw [hε]; unfold fs fT; field_simp
  unfold fV
  simp only [ht]
  simp only [hε]
  have hr0 : 0 < fR z₀ z₁ z₂ z₁ z₂ := by unfold fR fZ; nlinarith [mul_pos h₁ h₂, mul_pos h₀ h₁, mul_pos h₀ h₂]
  have hr1 : 0 < fR z₀ z₁ z₂ z₂ z₀ := by unfold fR fZ; nlinarith [mul_pos h₁ h₂, mul_pos h₀ h₁, mul_pos h₀ h₂]
  have hr2 : 0 < fR z₀ z₁ z₂ z₀ z₁ := by unfold fR fZ; nlinarith [mul_pos h₁ h₂, mul_pos h₀ h₁, mul_pos h₀ h₂]
  have hT0 : fT z₀ z₁ z₂ z₀ = 2 * z₀ * fR z₀ z₁ z₂ z₁ z₂ := by unfold fT fS fE fR fZ; ring
  have hT1 : fT z₀ z₁ z₂ z₁ = 2 * z₁ * fR z₀ z₁ z₂ z₂ z₀ := by unfold fT fS fE fR fZ; ring
  have hT2 : fT z₀ z₁ z₂ z₂ = 2 * z₂ * fR z₀ z₁ z₂ z₀ z₁ := by unfold fT fS fE fR fZ; ring
  have hE : fE z₀ z₁ z₂ = 2 * z₀ * z₁ * z₂ := rfl
  -- `Sᵢ = zᵢ rᵢ + z₀z₁z₂`: the only relation between the generalized atoms the identity needs, so the
  -- final `ring` runs over `zᵢ, rᵢ, mᵢ, D` and never expands `rᵢ` into the `zⱼ` (that expansion was 26 MB).
  have hS0 : fS z₀ z₁ z₂ z₀ = z₀ * fR z₀ z₁ z₂ z₁ z₂ + z₀ * z₁ * z₂ := by unfold fS fR fZ; ring
  have hS1 : fS z₀ z₁ z₂ z₁ = z₁ * fR z₀ z₁ z₂ z₂ z₀ + z₀ * z₁ * z₂ := by unfold fS fR fZ; ring
  have hS2 : fS z₀ z₁ z₂ z₂ = z₂ * fR z₀ z₁ z₂ z₀ z₁ + z₀ * z₁ * z₂ := by unfold fS fR fZ; ring
  unfold fQ fR3 fs
  simp only [hT0, hT1, hT2, hE]
  generalize hq0 : fR z₀ z₁ z₂ z₁ z₂ = r₀ at *
  generalize hq1 : fR z₀ z₁ z₂ z₂ z₀ = r₁ at *
  generalize hq2 : fR z₀ z₁ z₂ z₀ z₁ = r₂ at *
  generalize hdd : fDelta z₀ z₁ z₂ = D at *
  generalize hs0 : fS z₀ z₁ z₂ z₀ = S₀ at *
  generalize hs1 : fS z₀ z₁ z₂ z₁ = S₁ at *
  generalize hs2 : fS z₀ z₁ z₂ z₂ = S₂ at *
  subst hS0 hS1 hS2
  clear hq0 hq1 hq2 hdd hs0 hs1 hs2
  field_simp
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


namespace APSPResearch
namespace Modular

theorem modB5_alg_done : stub_pi% @modB5_alg.stmt := by
  intro a z₀ z₁ z₂ m₀ m₁ m₂ r₀ r₁ r₂ h₀ h₁ h₂ hm₀ hm₁ hm₂ hm hr₀ hr₁ hr₂ ht hp hq hR hJ hF
  have hΔ : 0 < fDelta z₀ z₁ z₂ := by
    unfold fDelta fZ
    apply mul_pos; apply mul_pos <;> linarith
    linarith
  have hRp : 0 < fR3 z₀ z₁ z₂ := by
    have k1 : 0 < fR z₀ z₁ z₂ z₁ z₂ := by
      unfold fR fZ; nlinarith [mul_pos h₁ h₂, mul_pos h₀ h₁, mul_pos h₀ h₂, mul_pos h₁ h₁, mul_pos h₂ h₂]
    have k2 : 0 < fR z₀ z₁ z₂ z₂ z₀ := by
      unfold fR fZ; nlinarith [mul_pos h₁ h₂, mul_pos h₀ h₁, mul_pos h₀ h₂, mul_pos h₀ h₀, mul_pos h₂ h₂]
    have k3 : 0 < fR z₀ z₁ z₂ z₀ z₁ := by
      unfold fR fZ; nlinarith [mul_pos h₁ h₂, mul_pos h₀ h₁, mul_pos h₀ h₂, mul_pos h₁ h₁, mul_pos h₀ h₀]
    exact mul_pos (mul_pos k1 k2) k3
  have hMeq : fMass z₀ z₁ z₂ a m₀ m₁ m₂ = (m₀ + m₁ + m₂) * (m₀ * m₁ * m₂) *
      (4 * fR3 z₀ z₁ z₂ * fJ z₀ z₁ z₂ a ^ 2) -
      ((a.t : ℝ) ^ 2 * (m₁ * m₂) + (a.q : ℝ) ^ 2 * (m₂ * m₀) + (a.p : ℝ) ^ 2 * (m₀ * m₁)) *
        fQ z₀ z₁ z₂ m₀ m₁ m₂ := by
    unfold fMass fQ
    simp only []
    ring
  have hB4 := modB4_identity_done z₀ z₁ z₂ m₀ m₁ m₂ h₀ h₁ h₂
  set V := fV z₀ z₁ z₂ m₀ m₁ m₂ with hV
  set Δ := fDelta z₀ z₁ z₂ with hΔdef
  set R := fR3 z₀ z₁ z₂ with hRdef
  set J := fJ z₀ z₁ z₂ a with hJdef
  set t : ℝ := (a.t : ℝ)
  set p : ℝ := (a.p : ℝ)
  set q : ℝ := (a.q : ℝ)
  have hF' : 0 ≤ (m₀ + m₁ + m₂) * (m₀ * m₁ * m₂) * (4 * R * J ^ 2) -
      (t ^ 2 * (m₁ * m₂) + q ^ 2 * (m₂ * m₀) + p ^ 2 * (m₀ * m₁)) *
        fQ z₀ z₁ z₂ m₀ m₁ m₂ := by
    rw [hMeq] at hF; exact hF
  rw [← hB4, hm] at hF'
  have hfac : 0 ≤ t ^ 2 * (m₁ * m₂) + q ^ 2 * (m₂ * m₀) + p ^ 2 * (m₀ * m₁) := by positivity
  -- Step A
  have hA : (t ^ 2 * (m₁ * m₂) + q ^ 2 * (m₂ * m₀) + p ^ 2 * (m₀ * m₁)) * (Δ ^ 2 * V) ≤
      (m₀ * m₁ * m₂) * J ^ 2 := by
    have h4R : 0 < 4 * R := by positivity
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon h4R]
  -- Step B
  set X := t * r₀ + q * r₁ + p * r₂ with hX
  have hB : (m₀ * m₁ * m₂) * X ^ 2 ≤
      (t ^ 2 * (m₁ * m₂) + q ^ 2 * (m₂ * m₀) + p ^ 2 * (m₀ * m₁)) *
        (m₀ * r₀ ^ 2 + m₁ * r₁ ^ 2 + m₂ * r₂ ^ 2) := by
    nlinarith [mul_nonneg hm₂.le (sq_nonneg (t * m₁ * r₁ - q * m₀ * r₀)),
      mul_nonneg hm₁.le (sq_nonneg (t * m₂ * r₂ - p * m₀ * r₀)),
      mul_nonneg hm₀.le (sq_nonneg (q * m₂ * r₂ - p * m₁ * r₁))]
  have hmpos : 0 < m₀ * m₁ * m₂ := by positivity
  have hC : X ^ 2 * Δ ^ 2 ≤ J ^ 2 := by
    have h1 : (m₀ * m₁ * m₂) * (X ^ 2 * Δ ^ 2) ≤ (m₀ * m₁ * m₂) * J ^ 2 := by
      calc (m₀ * m₁ * m₂) * (X ^ 2 * Δ ^ 2) = ((m₀ * m₁ * m₂) * X ^ 2) * Δ ^ 2 := by ring
        _ ≤ ((t ^ 2 * (m₁ * m₂) + q ^ 2 * (m₂ * m₀) + p ^ 2 * (m₀ * m₁)) * V) * Δ ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact hB.trans (mul_le_mul_of_nonneg_left hR hfac)
        _ = (t ^ 2 * (m₁ * m₂) + q ^ 2 * (m₂ * m₀) + p ^ 2 * (m₀ * m₁)) * (Δ ^ 2 * V) := by ring
        _ ≤ _ := hA
    exact le_of_mul_le_mul_left h1 hmpos
  have hXnn : 0 ≤ X := by positivity
  have hXJ : X * Δ ≤ J := by
    have : (X * Δ) ^ 2 ≤ J ^ 2 := by rw [mul_pow]; exact hC
    exact abs_le_of_sq_le_sq' this hJ |>.2
  have hΔne : fDelta z₀ z₁ z₂ ≠ 0 := hΔ.ne'
  have hs : fs z₀ z₁ z₂ z₀ + ((a.w : ℝ) - p) * fs z₀ z₁ z₂ z₁ + ((a.l : ℝ) - q) * fs z₀ z₁ z₂ z₂ =
      (a.price : ℝ) - J / Δ := by
    rw [hJdef, hΔdef]; unfold fJ fs; field_simp; ring
  have hXd : X ≤ J / Δ := by rw [le_div_iff₀ hΔ]; exact hXJ
  linarith [hs, hXd]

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
# R2c-1: weighted barycenters in a complete CAT(0) space (ModZb)

`modCat0_barycenter_done`: existence by the complete-space direct method
(`HyperbolicObstruction.strongly_convex_minimum`, OAISpec), uniqueness by the variance
inequality (`strongly_convex_variance`). Also: `IsCAT0` (midpoint CN) plus completeness gives
OAI's whole-segment `CATZero` (`HyperbolicObstruction.catZero_of_midpoints`).
-/

namespace APSPResearch
namespace Modular

open Classical
open OAI OAI.HyperbolicObstruction

/-- A chosen CN midpoint. -/
noncomputable def zbMid {X : Type} [MetricSpace X] [IsCAT0 X] (x y : X) : X :=
  (IsCAT0.midpoint x y).choose

theorem zbMid_spec {X : Type} [MetricSpace X] [IsCAT0 X] (x y : X) :
    dist x (zbMid x y) = dist x y / 2 ∧ dist (zbMid x y) y = dist x y / 2 ∧
      ∀ z : X, dist z (zbMid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  (IsCAT0.midpoint x y).choose_spec

/-- Complete midpoint-CN spaces are CAT(0) in OAI's whole-segment form. -/
theorem zb_catZero (X : Type) [MetricSpace X] [CompleteSpace X] [IsCAT0 X] : CATZero X :=
  HyperbolicObstruction.catZero_of_midpoints zbMid (fun x y => (zbMid_spec x y).1)
    (fun x y z => (zbMid_spec x y).2.2 z)

/-- The weighted squared-distance functional is strongly convex along midpoints. -/
theorem zb_weighted_mid {X : Type} [MetricSpace X] [IsCAT0 X] {k : ℕ} (x : Fin k → X)
    (m : Fin k → ℝ) (hm : ∀ i, 0 ≤ m i) (a b : X) :
    ∑ i, m i * dist (zbMid a b) (x i) ^ 2 ≤
      (∑ i, m i * dist a (x i) ^ 2 + ∑ i, m i * dist b (x i) ^ 2) / 2 -
        (∑ i, m i) * dist a b ^ 2 / 4 := by
  have h : ∀ i, m i * dist (zbMid a b) (x i) ^ 2 ≤
      (m i * dist a (x i) ^ 2 + m i * dist b (x i) ^ 2) / 2 - m i * dist a b ^ 2 / 4 := by
    intro i
    have := mul_le_mul_of_nonneg_left ((zbMid_spec a b).2.2 (x i)) (hm i)
    rw [dist_comm (x i), dist_comm (x i), dist_comm (x i)] at this
    linarith
  calc _ ≤ ∑ i, ((m i * dist a (x i) ^ 2 + m i * dist b (x i) ^ 2) / 2 - m i * dist a b ^ 2 / 4) :=
        Finset.sum_le_sum fun i _ => h i
    _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib,
          ← Finset.sum_mul]

/-- **R2c-1.** Unique weighted barycenter. -/
theorem modCat0_barycenter_done : stub_pi% @modCat0_barycenter.stmt := by
  intro X _ _ _ k x m hm hk
  have : Nonempty X := ⟨x ⟨0, hk⟩⟩
  set W := ∑ i, m i with hWdef
  have hW : 0 < W := Finset.sum_pos (fun i _ => hm i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let F : X → ℝ := fun z => (∑ i, m i * dist z (x i) ^ 2) / W
  have hF : Continuous F := by
    dsimp only [F]
    fun_prop
  have hb : BddBelow (Set.range F) := ⟨0, by
    rintro _ ⟨z, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _)) hW.le⟩
  have hc : ∀ a b, F (zbMid a b) ≤ (F a + F b) / 2 - dist a b ^ 2 / 4 := by
    intro a b
    have h := zb_weighted_mid x m (fun i => (hm i).le) a b
    dsimp only [F]
    rw [div_le_iff₀ hW]
    have : ((∑ i, m i * dist a (x i) ^ 2) / W + (∑ i, m i * dist b (x i) ^ 2) / W) / 2 * W =
        (∑ i, m i * dist a (x i) ^ 2 + ∑ i, m i * dist b (x i) ^ 2) / 2 := by
      field_simp
    rw [sub_mul, this]
    linarith
  obtain ⟨p, hp⟩ := HyperbolicObstruction.strongly_convex_minimum zbMid F hF hb hc
  have hv := HyperbolicObstruction.strongly_convex_variance zbMid (fun a b => (zbMid_spec a b).1)
    F hc p hp
  have hpF : ∀ Y, ∑ i, m i * dist p (x i) ^ 2 ≤ ∑ i, m i * dist Y (x i) ^ 2 := by
    intro Y
    have := hp Y
    dsimp only [F] at this
    exact (div_le_div_iff_of_pos_right hW).1 this
  refine ⟨p, hpF, fun q hq => ?_⟩
  have h1 := hv q
  have h2 : F q ≤ F p := div_le_div_of_nonneg_right (hq p) hW.le
  have : dist p q ^ 2 ≤ 0 := by linarith
  have : dist p q = 0 := by nlinarith [dist_nonneg (x := p) (y := q)]
  exact (dist_eq_zero.1 this).symm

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
# R2c+R2d second-level skeleton: `modSharePrice_le` from two parts (ModZb)

Indices follow Liu Appendix geo: `X₀ = A, X₁ = C, X₂ = B`; side `k` is opposite `X_k`, so
`s₀ ↔ d(B,C)`, `s₁ ↔ d(A,B)`, `s₂ ↔ d(A,C)`. Masses `mᵢ` sit at `Xᵢ`; `rᵢ = d(O,Xᵢ)`.

* `ZbChordExists` (geometry, open): at the `m`-barycenter `O` the logarithms `vᵢ ∈ T_O X` have
  `|vᵢ| = rᵢ`, cone sides `d_k ≤` the original sides, `Dᵢ = -(Gm)ᵢ ≥ 0` (first variation), and
  the chord estimate (B.1).
* `ZbVarianceAlg` (real algebra, open here): (B.1) ⇒ (B.2) ⇒ (B.3), `Σ mᵢrᵢ² ≤ V(z,m)` whenever
  the cone sides are below the upper sides `s(z)`.
* `modSharePrice_le_of_parts`: the two-dimensional domain (copositivity at `A,B,C`,
  the cotangent parametrization `zᵢ = cot θⱼ cot θ_k` of the upper sides), the dense branch,
  mass normalization, the half-perimeter reduction of `sharePrice` at `U = O`, and `modB5_alg`.
-/

namespace APSPResearch
namespace Modular

open Classical

/-! ## Statements of the two parts -/

/-- The third index of `{0,1,2}`. -/
def zbThird (i j : Fin 3) : Fin 3 := ⟨(3 - i.val - j.val) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- Liu's array `G_ij = (rᵢ² + rⱼ² - d_k²)/2`, `G_ii = rᵢ²`. -/
noncomputable def zbG (r d : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if i = j then r i ^ 2 else (r i ^ 2 + r j ^ 2 - d (zbThird i j) ^ 2) / 2

/-- `Dᵢ = -(Gm)ᵢ`. -/
noncomputable def zbD (m r d : Fin 3 → ℝ) (i : Fin 3) : ℝ := -∑ j, zbG r d i j * m j

/-- The data at the barycenter used by (B.2): first variation and the chord estimate (B.1). -/
def ZbChord (m r d : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ r i) ∧ (∀ k, 0 ≤ d k) ∧ (∀ i, 0 ≤ zbD m r d i) ∧
    ∀ i j : Fin 3, i ≠ j → ∀ wi wj : ℝ, 0 < wi → 0 < wj →
      ∃ p q : ℝ, 0 ≤ p ∧ p ≤ d j ∧ 0 ≤ q ∧ q ≤ d i ∧ p + q + d (zbThird i j) ≤ 2 ∧
        wi * (d j ^ 2 - 2 * zbD m r d i / m (zbThird i j)) +
            wj * (d i ^ 2 - 2 * zbD m r d j / m (zbThird i j)) ≤
          wi * p ^ 2 + wj * q ^ 2

/-- **R2c-G (geometry).** Barycenter, logarithms at it, first variation, tangent prices with
`h₀({o,v₀,v₁,v₂}) ≤ 1`, flat half-planes and the chord estimate (B.1). -/
def ZbChordExists : Prop :=
  ∀ {f : FiniteTensorClass ℂ →+* ℝ} (Z : ZhouPlacement f) (m : Fin 3 → ℝ), (∀ i, 0 < m i) →
    ∑ i, m i = 1 →
      ∃ O : Z.X, ∃ d : Fin 3 → ℝ,
        d 0 ≤ dist Z.B Z.C ∧ d 1 ≤ dist Z.A Z.B ∧ d 2 ≤ dist Z.A Z.C ∧
          ZbChord m ![dist O Z.A, dist O Z.C, dist O Z.B] d

/-- **R2c-V (algebra).** (B.1) ⇒ (B.2) ⇒ (B.3): `Σ mᵢrᵢ² ≤ V(z,m)` below the upper sides. -/
def ZbVarianceAlg : Prop :=
  ∀ (z m r d : Fin 3 → ℝ), (∀ i, 0 < z i) → (∀ i, 0 < m i) → ∑ i, m i = 1 →
    ZbChord m r d → (∀ k, d k ≤ fs (z 0) (z 1) (z 2) (z k)) →
      m 0 * r 0 ^ 2 + m 1 * r 1 ^ 2 + m 2 * r 2 ^ 2 ≤ fV (z 0) (z 1) (z 2) (m 0) (m 1) (m 2)

/-! ## Real facts of valid axes -/

structure ZbAxesFacts (a : IncAxes) : Prop where
  d_pos : (0 : ℝ) < a.d
  d_lt_r : (a.d : ℝ) < a.r
  d_lt_m : (a.d : ℝ) < a.m
  r_le_l : (a.r : ℝ) ≤ a.l
  m_le_w : (a.m : ℝ) ≤ a.w
  w_le_l : (a.w : ℝ) ≤ a.l
  w_le_one : (a.w : ℝ) ≤ 1
  lw : (a.l : ℝ) + a.w ≤ a.price
  l1 : (a.l : ℝ) + 1 ≤ a.price
  w1 : (a.w : ℝ) + 1 ≤ a.price

theorem zb_axes_facts (a : IncAxes) (ha : a.Valid) : ZbAxesFacts a := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
  rw [lt_min_iff] at h2
  rw [le_min_iff] at h5
  rw [max_le_iff, max_le_iff] at h6
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2.1, by exact_mod_cast h2.2,
    by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h5.1, by exact_mod_cast h5.2,
    by exact_mod_cast h6.1, by exact_mod_cast h6.2.1, by exact_mod_cast h6.2.2⟩

/-- The dense bound on the easy part of the domain. -/
theorem zb_dense_easy (a : IncAxes) (F : ZbAxesFacts a) (x y c : ℝ) (hx0 : 0 ≤ x)
    (hy0 : 0 ≤ y) (hc0 : 0 ≤ c) (hx1 : x ≤ 1) (hy1 : y ≤ 1) (hc1 : c ≤ 1)
    (h : x + y ≤ 1 ∨ x + c ≤ 1 ∨ y + c ≤ 1) :
    c + (a.w : ℝ) * x + (a.l : ℝ) * y ≤ a.price := by
  have hw0 : (0 : ℝ) ≤ a.w := by linarith [F.d_pos, F.d_lt_m, F.m_le_w]
  have hl0 : (0 : ℝ) ≤ a.l := by linarith [F.w_le_l]
  rcases h with h | h | h
  · nlinarith [F.w_le_l, F.l1, mul_le_mul_of_nonneg_right F.w_le_l hx0]
  · nlinarith [F.w_le_one, F.l1, mul_le_mul_of_nonneg_left hy1 hl0,
      mul_le_mul_of_nonneg_right F.w_le_one hx0]
  · rcases le_total (a.l : ℝ) 1 with hl | hl
    · nlinarith [F.w1, mul_le_mul_of_nonneg_right hl hy0, mul_le_mul_of_nonneg_left hx1 hw0]
    · nlinarith [F.lw, mul_le_mul_of_nonneg_right hl hc0, mul_le_mul_of_nonneg_left hx1 hw0]

/-! ## Copositivity in coordinates -/

section Copos
variable {X : Type} [MetricSpace X] {h : Finset X → ℝ} {A B C : X}

theorem zb_copos3 (P : PriceAxioms h A B C) (πA πB πC : ℝ) (hA : 0 ≤ πA) (hB : 0 ≤ πB)
    (hC : 0 ≤ πC) :
    4 * (πA * πB * dist A B + πA * πC * dist A C + πB * πC * dist B C) ≤
      (πA + πB + πC) ^ 2 := by
  set S := πA + πB + πC with hS
  rcases (show 0 ≤ S by positivity).eq_or_lt with h0 | h0
  · have : πA = 0 := by linarith
    have : πB = 0 := by linarith
    have : πC = 0 := by linarith
    subst_vars; simp only [mul_zero, zero_mul, zero_add, add_zero]; positivity
  have hc := P.copos ![πA / S, πB / S, πC / S] (fun i => by fin_cases i <;> simp <;> positivity)
    (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [← add_div, ← add_div, ← hS]; exact div_self h0.ne')
  rw [P.norm] at hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, dist_self, mul_zero, add_zero, zero_add] at hc
  rw [dist_comm B A, dist_comm C A, dist_comm C B] at hc
  have key : 4 * (πA * πB * dist A B + πA * πC * dist A C + πB * πC * dist B C) =
      S ^ 2 * (2 * (πA / S * (πB / S) * dist A B + πA / S * (πC / S) * dist A C +
        (πB / S * (πA / S) * dist A B + πB / S * (πC / S) * dist B C) +
        (πC / S * (πA / S) * dist A C + πC / S * (πB / S) * dist B C))) := by
    field_simp; ring
  rw [key]
  nlinarith [sq_nonneg S]

/-- At an antipodal pair the other two sides sum to at most one. -/
theorem zb_antipodal (x c : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (cop : ∀ e : ℝ, 0 < e → e < 1 →
      4 * ((1 - e) / 2 * e * x + (1 - e) / 2 * ((1 - e) / 2) * 1 + e * ((1 - e) / 2) * c) ≤ 1) :
    x + c ≤ 1 := by
  by_contra hlt
  push Not at hlt
  set u := x + c
  have h2 : 0 < 2 * u - 1 := by linarith
  set e := (u - 1) / (2 * u - 1)
  have he0 : 0 < e := div_pos (by linarith) h2
  have he1 : e < 1 := by rw [div_lt_one h2]; linarith
  have := cop e he0 he1
  have he' : e * (2 * u - 1) = u - 1 := by simp only [e]; exact div_mul_cancel₀ _ h2.ne'
  have key : 4 * ((1 - e) / 2 * e * x + (1 - e) / 2 * ((1 - e) / 2) * 1 + e * ((1 - e) / 2) * c)
      - 1 = e * (u - 1) := by
    simp only [u]; linear_combination (-e) * he'
  nlinarith

theorem zb_antipodal_AC (P : PriceAxioms h A B C) (h1 : dist A C = 1) :
    dist A B + dist B C ≤ 1 :=
  zb_antipodal _ _ dist_nonneg dist_nonneg fun e he0 he1 => by
    have := zb_copos3 P ((1 - e) / 2) e ((1 - e) / 2) (by linarith) he0.le (by linarith)
    rw [h1] at this
    nlinarith

theorem zb_antipodal_AB (P : PriceAxioms h A B C) (h1 : dist A B = 1) :
    dist A C + dist B C ≤ 1 :=
  zb_antipodal _ _ dist_nonneg dist_nonneg fun e he0 he1 => by
    have := zb_copos3 P ((1 - e) / 2) ((1 - e) / 2) e (by linarith) (by linarith) he0.le
    rw [h1] at this
    nlinarith

end Copos

/-! ## The cotangent parametrization of the upper sides -/

section Cot
variable (y₁ y₂ : ℝ)

/-- `y₀ = cot θ₀` from `cot θ₀ cot θ₁ + cot θ₁ cot θ₂ + cot θ₂ cot θ₀ = 1`. -/
noncomputable def zbY0 : ℝ := (1 - y₁ * y₂) / (y₁ + y₂)

theorem zb_fs_cot (h₁ : 0 < y₁) (h₂ : 0 < y₂) (h12 : y₁ * y₂ < 1) :
    let y₀ := zbY0 y₁ y₂
    fs (y₁ * y₂) (y₀ * y₂) (y₀ * y₁) (y₁ * y₂) = 1 / (1 + y₀ ^ 2) ∧
      fs (y₁ * y₂) (y₀ * y₂) (y₀ * y₁) (y₀ * y₂) = 1 / (1 + y₁ ^ 2) ∧
      fs (y₁ * y₂) (y₀ * y₂) (y₀ * y₁) (y₀ * y₁) = 1 / (1 + y₂ ^ 2) := by
  intro y₀
  have hs : 0 < y₁ + y₂ := by linarith
  have h0 : 0 < 1 - y₁ * y₂ := by linarith
  have hZ : y₁ * y₂ + y₀ * y₂ + y₀ * y₁ = 1 := by
    simp only [y₀, zbY0]; field_simp; ring
  have e0 : 1 - y₁ * y₂ = y₀ * (y₁ + y₂) := by simp only [y₀, zbY0]; field_simp
  have hy0 : 0 < y₀ := div_pos h0 hs
  unfold fs fS fDelta fZ
  rw [hZ]
  have a0 : 1 - y₁ * y₂ = y₀ * (y₁ + y₂) := e0
  have a1 : 1 - y₀ * y₂ = y₁ * (y₀ + y₂) := by linarith [hZ]
  have a2 : 1 - y₀ * y₁ = y₂ * (y₀ + y₁) := by linarith [hZ]
  rw [a0, a1, a2]
  have p1 : 0 < y₀ + y₂ := by linarith
  have p2 : 0 < y₀ + y₁ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    have : 1 + y₀ ^ 2 = (y₀ + y₁) * (y₀ + y₂) := by nlinarith [hZ]
    rw [this]; ring
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    have : 1 + y₁ ^ 2 = (y₀ + y₁) * (y₁ + y₂) := by nlinarith [hZ]
    rw [this]; ring
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    have : 1 + y₂ ^ 2 = (y₀ + y₂) * (y₁ + y₂) := by nlinarith [hZ]
    rw [this]; ring

/-- The circumcenter weights `πᵢ = yᵢ/(1+yᵢ²)` make the copositivity test tight. -/
theorem zb_circ (h₁ : 0 < y₁) (h₂ : 0 < y₂) :
    let y₀ := zbY0 y₁ y₂
    4 * (y₀ / (1 + y₀ ^ 2) * (y₁ / (1 + y₁ ^ 2)) * (1 / (1 + y₂ ^ 2)) +
        y₀ / (1 + y₀ ^ 2) * (y₂ / (1 + y₂ ^ 2)) * (1 / (1 + y₁ ^ 2)) +
        y₁ / (1 + y₁ ^ 2) * (y₂ / (1 + y₂ ^ 2)) * (1 / (1 + y₀ ^ 2))) =
      (y₀ / (1 + y₀ ^ 2) + y₁ / (1 + y₁ ^ 2) + y₂ / (1 + y₂ ^ 2)) ^ 2 := by
  intro y₀
  have hs : y₁ + y₂ ≠ 0 := by positivity
  have k : 1 + y₀ ^ 2 = (1 + y₁ ^ 2) * (1 + y₂ ^ 2) / (y₁ + y₂) ^ 2 := by
    simp only [y₀, zbY0]; field_simp; ring
  have hk : y₀ = (1 - y₁ * y₂) / (y₁ + y₂) := rfl
  rw [k, hk]
  field_simp
  ring

theorem zb_cot_inv (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < Real.sqrt ((1 - x) / x) ∧ 1 / (1 + Real.sqrt ((1 - x) / x) ^ 2) = x ∧
      Real.sqrt ((1 - x) / x) ^ 2 = (1 - x) / x := by
  have hq : 0 < (1 - x) / x := div_pos (by linarith) hx0
  have h2 := Real.sq_sqrt hq.le
  refine ⟨Real.sqrt_pos.2 hq, ?_, h2⟩
  rw [h2]; field_simp; ring

end Cot

/-- **The two-dimensional domain.** Off the easy part, copositivity puts `(d(B,C), d(A,B), d(A,C))`
below the upper sides of some point of the open simplex, with equality on the last two. -/
theorem zb_domain (x y c : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hxy : 1 < x + y)
    (cop : ∀ πA πB πC : ℝ, 0 ≤ πA → 0 ≤ πB → 0 ≤ πC →
      4 * (πA * πB * x + πA * πC * y + πB * πC * c) ≤ (πA + πB + πC) ^ 2) :
    ∃ z₀ z₁ z₂ : ℝ, 0 < z₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ fs z₀ z₁ z₂ z₁ = x ∧ fs z₀ z₁ z₂ z₂ = y ∧
      c ≤ fs z₀ z₁ z₂ z₀ := by
  obtain ⟨p₁, e₁, q₁⟩ := zb_cot_inv x hx0 hx1
  obtain ⟨p₂, e₂, q₂⟩ := zb_cot_inv y hy0 hy1
  set y₁ := Real.sqrt ((1 - x) / x)
  set y₂ := Real.sqrt ((1 - y) / y)
  have h12 : y₁ * y₂ < 1 := by
    have hsq : (y₁ * y₂) ^ 2 < 1 := by
      rw [mul_pow, q₁, q₂, div_mul_div_comm, div_lt_one (by positivity)]
      nlinarith
    nlinarith [mul_pos p₁ p₂]
  set y₀ := zbY0 y₁ y₂ with hy₀
  have p₀ : 0 < y₀ := div_pos (by linarith) (by linarith)
  obtain ⟨f₀, f₁, f₂⟩ := zb_fs_cot y₁ y₂ p₁ p₂ h12
  refine ⟨y₁ * y₂, y₀ * y₂, y₀ * y₁, by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · rw [f₁, e₁]
  · rw [f₂, e₂]
  · rw [f₀]
    have hc := zb_circ y₁ y₂ p₁ p₂
    simp only [] at hc
    rw [← hy₀, e₁, e₂] at hc
    have := cop (y₀ / (1 + y₀ ^ 2)) (y₂ / (1 + y₂ ^ 2)) (y₁ / (1 + y₁ ^ 2)) (by positivity)
      (by positivity) (by positivity)
    have hpos : 0 < y₁ / (1 + y₁ ^ 2) * (y₂ / (1 + y₂ ^ 2)) := by positivity
    have : y₁ / (1 + y₁ ^ 2) * (y₂ / (1 + y₂ ^ 2)) * c ≤
        y₁ / (1 + y₁ ^ 2) * (y₂ / (1 + y₂ ^ 2)) * (1 / (1 + y₀ ^ 2)) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

/-! ## The share price at `U = A` and at `U = O` -/

section Share
variable {X : Type} [MetricSpace X] {h : Finset X → ℝ} {A B C : X}

theorem zb_side_le_one (P : PriceAxioms h A B C) :
    dist A B ≤ 1 ∧ dist A C ≤ 1 ∧ dist B C ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [← P.pair, ← P.norm] <;> apply P.mono <;> intro u hu <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢ <;> tauto

theorem zb_share_at_A (P : PriceAxioms h A B C) (a : IncAxes) :
    sharePrice h A B C A a = dist B C + (a.w : ℝ) * dist A B + (a.l : ℝ) * dist A C := by
  unfold sharePrice
  have s1 : ({A, C, A} : Finset X) = {A, C} := by
    ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have s2 : ({A, B, A} : Finset X) = {A, B} := by
    ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [s1, s2]
  simp only [P.pair]
  rw [dist_comm C A]
  ring

theorem zb_share_at_O (P : PriceAxioms h A B C) (a : IncAxes) (F : ZbAxesFacts a) (O : X) :
    sharePrice h A B C O a ≤ dist B C + ((a.w : ℝ) - a.p) * dist A B +
      ((a.l : ℝ) - a.q) * dist A C + (a.t : ℝ) * dist O A + (a.q : ℝ) * dist O C +
        (a.p : ℝ) * dist O B := by
  unfold sharePrice
  have t1 := P.triple A C O
  have t2 := P.triple A B O
  simp only [P.pair]
  have c1 : (0 : ℝ) ≤ a.r - a.d := by linarith [F.d_lt_r]
  have c2 : (0 : ℝ) ≤ a.m := by linarith [F.d_lt_m, F.d_pos]
  rw [dist_comm C O, dist_comm A O] at t1
  rw [dist_comm B O, dist_comm A O] at t2
  have k1 := mul_le_mul_of_nonneg_left t1 c1
  have k2 := mul_le_mul_of_nonneg_left t2 c2
  have ep : (a.p : ℝ) = a.m / 2 := by simp [IncAxes.p]
  have eq : (a.q : ℝ) = (a.r + a.d) / 2 := by simp [IncAxes.q]
  have et : (a.t : ℝ) = (a.r + a.m - a.d) / 2 := by simp [IncAxes.t]
  rw [ep, eq, et, dist_comm C O]
  nlinarith

end Share

theorem zb_fMass_smul (z₀ z₁ z₂ : ℝ) (a : IncAxes) (κ m₀ m₁ m₂ : ℝ) :
    fMass z₀ z₁ z₂ a (κ * m₀) (κ * m₁) (κ * m₂) = κ ^ 4 * fMass z₀ z₁ z₂ a m₀ m₁ m₂ := by
  unfold fMass; simp only []; ring

theorem zb_fDelta_pos (z₀ z₁ z₂ : ℝ) (h₀ : 0 < z₀) (h₁ : 0 < z₁) (h₂ : 0 < z₂) :
    0 < fDelta z₀ z₁ z₂ := by
  have : fDelta z₀ z₁ z₂ = (z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁) := by unfold fDelta fZ; ring
  rw [this]; positivity

/-! ## The composition -/

/-- **`modSharePrice_le` from the geometric and the algebraic part.** -/
theorem modSharePrice_le_of_parts (hC : ZbChordExists) (hV : ZbVarianceAlg) :
    stub_pi% @modSharePrice_le.stmt := by
  intro a ha hok f Z
  have F := zb_axes_facts a ha
  have P := Z.axioms
  obtain ⟨hAB1, hAC1, hBC1⟩ := zb_side_le_one P
  have hw0 : (0 : ℝ) ≤ a.w := by linarith [F.d_pos, F.d_lt_m, F.m_le_w]
  have hl0 : (0 : ℝ) ≤ a.l := by linarith [F.w_le_l]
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
  rcases hok z₀ z₁ z₂ hz₀ hz₁ hz₂ with hD | ⟨hJ, m₀, m₁, m₂, hm₀, hm₁, hm₂, hM⟩
  · refine ⟨Z.A, ?_⟩
    rw [zb_share_at_A P, ← f₁, ← f₂]
    have key : fs z₀ z₁ z₂ z₀ + (a.w : ℝ) * fs z₀ z₁ z₂ z₁ + (a.l : ℝ) * fs z₀ z₁ z₂ z₂ =
        (fS z₀ z₁ z₂ z₀ + (a.w : ℝ) * fS z₀ z₁ z₂ z₁ + (a.l : ℝ) * fS z₀ z₁ z₂ z₂) /
          fDelta z₀ z₁ z₂ := by
      unfold fs; ring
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
    obtain ⟨O, d, hd₀, hd₁, hd₂, hch⟩ := hC Z ![m₀ / S, m₁ / S, m₂ / S]
      (fun i => by fin_cases i <;> simp <;> positivity)
      (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; exact hm)
    have hR := hV ![z₀, z₁, z₂] ![m₀ / S, m₁ / S, m₂ / S] ![dist O Z.A, dist O Z.C, dist O Z.B] d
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
      have : (0 : ℝ) ≤ a.t := by
        have : (a.t : ℝ) = (a.r + a.m - a.d) / 2 := by simp [IncAxes.t]
        rw [this]; linarith [F.d_lt_r, F.d_lt_m, F.d_pos]
      exact_mod_cast this
    have hp : (0 : ℚ) ≤ a.p := by
      have : (0 : ℝ) ≤ a.p := by
        have : (a.p : ℝ) = a.m / 2 := by simp [IncAxes.p]
        rw [this]; linarith [F.d_lt_m, F.d_pos]
      exact_mod_cast this
    have hq : (0 : ℚ) ≤ a.q := by
      have : (0 : ℝ) ≤ a.q := by
        have : (a.q : ℝ) = (a.r + a.d) / 2 := by simp [IncAxes.q]
        rw [this]; linarith [F.d_lt_r, F.d_pos]
      exact_mod_cast this
    have hB5 := modB5_alg_done a z₀ z₁ z₂ (m₀ / S) (m₁ / S) (m₂ / S) (dist O Z.A) (dist O Z.C)
      (dist O Z.B) hz₀ hz₁ hz₂ (by positivity) (by positivity) (by positivity) hm dist_nonneg
      dist_nonneg dist_nonneg ht hp hq hR hJ hF
    refine ⟨O, (zb_share_at_O P a F O).trans ?_⟩
    have hwp : (0 : ℝ) ≤ a.w - a.p := by
      have : (a.p : ℝ) = a.m / 2 := by simp [IncAxes.p]
      rw [this]; linarith [F.m_le_w, F.d_lt_m, F.d_pos]
    have hlq : (0 : ℝ) ≤ a.l - a.q := by
      have : (a.q : ℝ) = (a.r + a.d) / 2 := by simp [IncAxes.q]
      rw [this]; linarith [F.r_le_l, F.d_lt_r]
    rw [← f₁, ← f₂]
    linarith [hB5, f₀]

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
# R2c-V: the variance bound (Liu (B.2)–(B.3)) from the chord estimate (ModZb)

`zbVarianceAlg_done : ZbVarianceAlg`. Steps:
* `zb_corner`: the polygon maximum behind (B.2);
* `zb_lambda`: (B.1) with weights `tᵢ, tⱼ` gives `λ_k ≥ 0`;
* `zb_var_pos`/`zb_var_neg`: the identity (B.3) `V - R² = Σ (a_k E_k + β_k λ_k)` when all
  `β ≥ 0`, and the three-multiplier argument when some `c_k > cᵢ + cⱼ`;
* upper-side facts `0 < sᵢ < 1`, `ε = 2z₀z₁z₂/Δ > 0`.
-/

namespace APSPResearch
namespace Modular

/-- `min x δ · t ≤ x(2s - x)` on `[0,s]` when `t = 2s - ε`, `δ ≤ ε ≤ s`. -/
theorem zb_min_bound (s t ε δ x : ℝ) (hx0 : 0 ≤ x) (hxs : x ≤ s) (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε)
    (hεs : ε ≤ s) (ht : t = 2 * s - ε) : min x δ * t ≤ x * (2 * s - x) := by
  rcases le_total x δ with h | h
  · rw [min_eq_left h, ht]; nlinarith
  · rw [min_eq_right h, ht]; nlinarith

/-- The polygon bound of (B.2). -/
theorem zb_corner (si sj sk ε ti tj tk dk p q : ℝ) (hsi : 0 < si) (hsj : 0 < sj) (hsk : 0 < sk)
    (hsi1 : si ≤ 1) (hsj1 : sj ≤ 1) (hsk1 : sk ≤ 1) (hε : ε = si + sj + sk - 2) (hε0 : 0 < ε)
    (hti : ti = 2 * si - ε) (htj : tj = 2 * sj - ε) (htk : tk = 2 * sk - ε)
    (hdk0 : 0 ≤ dk) (hdk : dk ≤ sk) (hp0 : 0 ≤ p) (hp : p ≤ sj) (hq0 : 0 ≤ q) (hq : q ≤ si)
    (hpq : p + q + dk ≤ 2) :
    ti * p ^ 2 + tj * q ^ 2 ≤ ti * sj ^ 2 + tj * si ^ 2 - ti * tj * (ε - (sk ^ 2 - dk ^ 2) / tk) := by
  have hεi : ε ≤ si := by linarith
  have hεj : ε ≤ sj := by linarith
  have hεk : ε ≤ sk := by linarith
  have hti0 : 0 < ti := by linarith
  have htj0 : 0 < tj := by linarith
  have htk0 : 0 < tk := by linarith
  have htt : 0 < ti * tj := mul_pos hti0 htj0
  set ℓ := sk - dk with hℓ
  have hE : sk ^ 2 - dk ^ 2 = ℓ * (2 * sk - ℓ) := by rw [hℓ]; ring
  have hp2 : ti * p ^ 2 ≤ ti * sj ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hti0.le
  have hq2 : tj * q ^ 2 ≤ tj * si ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) htj0.le
  rcases le_total ε ℓ with hl | hl
  · have : ε ≤ (sk ^ 2 - dk ^ 2) / tk := by
      rw [le_div_iff₀ htk0, hE, htk]; nlinarith
    nlinarith
  · set δ := ε - ℓ with hδ
    have hδ0 : 0 ≤ δ := by linarith
    have h1 : ε - (sk ^ 2 - dk ^ 2) / tk ≤ δ := by
      have : ℓ ≤ (sk ^ 2 - dk ^ 2) / tk := by
        rw [le_div_iff₀ htk0, hE, htk]; nlinarith [hℓ]
      linarith
    have ha := zb_min_bound sj tj ε δ (sj - p) (by linarith) (by linarith) hδ0 (by linarith) hεj htj
    have hb := zb_min_bound si ti ε δ (si - q) (by linarith) (by linarith) hδ0 (by linarith) hεi hti
    have hsum : δ ≤ min (sj - p) δ + min (si - q) δ := by
      rcases le_total (sj - p) δ with h₁ | h₁ <;> rcases le_total (si - q) δ with h₂ | h₂
      · rw [min_eq_left h₁, min_eq_left h₂]; linarith
      · rw [min_eq_left h₁, min_eq_right h₂]; linarith
      · rw [min_eq_right h₁, min_eq_left h₂]; linarith
      · rw [min_eq_right h₁, min_eq_right h₂]; linarith
    have k1 := mul_le_mul_of_nonneg_left ha hti0.le
    have k2 := mul_le_mul_of_nonneg_left hb htj0.le
    have k3 := mul_le_mul_of_nonneg_left hsum htt.le
    have k4 := mul_le_mul_of_nonneg_left h1 htt.le
    nlinarith

/-- (B.1) with weights `tᵢ, tⱼ` gives `λ_k ≥ 0` (B.2). -/
theorem zb_lambda (si sj sk ε ti tj tk di dj dk Di Dj mk p q : ℝ) (hsi : 0 < si) (hsj : 0 < sj)
    (hsk : 0 < sk) (hsi1 : si ≤ 1) (hsj1 : sj ≤ 1) (hsk1 : sk ≤ 1) (hε : ε = si + sj + sk - 2)
    (hε0 : 0 < ε) (hti : ti = 2 * si - ε) (htj : tj = 2 * sj - ε) (htk : tk = 2 * sk - ε)
    (hmk : 0 < mk) (hdi : di ≤ si) (hdj : dj ≤ sj) (hdk0 : 0 ≤ dk) (hdk : dk ≤ sk)
    (hp0 : 0 ≤ p) (hp : p ≤ dj) (hq0 : 0 ≤ q) (hq : q ≤ di) (hpq : p + q + dk ≤ 2)
    (hB1 : ti * (dj ^ 2 - 2 * Di / mk) + tj * (di ^ 2 - 2 * Dj / mk) ≤ ti * p ^ 2 + tj * q ^ 2) :
    0 ≤ ti * Di + tj * Dj - mk * ti * tj *
      (ε - ((si ^ 2 - di ^ 2) / ti + (sj ^ 2 - dj ^ 2) / tj + (sk ^ 2 - dk ^ 2) / tk)) / 2 := by
  have hc := zb_corner si sj sk ε ti tj tk dk p q hsi hsj hsk hsi1 hsj1 hsk1 hε hε0 hti htj htk
    hdk0 hdk hp0 (hp.trans hdj) hq0 (hq.trans hdi) hpq
  have hti0 : 0 < ti := by linarith
  have htj0 : 0 < tj := by linarith
  have key : ti * tj * ((si ^ 2 - di ^ 2) / ti + (sj ^ 2 - dj ^ 2) / tj) =
      tj * (si ^ 2 - di ^ 2) + ti * (sj ^ 2 - dj ^ 2) := by
    field_simp
  have key2 : ti * (dj ^ 2 - 2 * Di / mk) + tj * (di ^ 2 - 2 * Dj / mk) =
      ti * dj ^ 2 + tj * di ^ 2 - 2 * (ti * Di + tj * Dj) / mk := by
    field_simp; ring
  rw [key2] at hB1
  have h3 : ti * tj * (ε - (sk ^ 2 - dk ^ 2) / tk) - (tj * (si ^ 2 - di ^ 2) + ti * (sj ^ 2 - dj ^ 2))
      ≤ 2 * (ti * Di + tj * Dj) / mk := by linarith
  have h4 : mk * (ti * tj * (ε - (sk ^ 2 - dk ^ 2) / tk) -
      (tj * (si ^ 2 - di ^ 2) + ti * (sj ^ 2 - dj ^ 2))) ≤ 2 * (ti * Di + tj * Dj) := by
    have := mul_le_mul_of_nonneg_left h3 hmk.le
    rwa [mul_div_cancel₀ _ hmk.ne'] at this
  have e : mk * ti * tj *
      (ε - ((si ^ 2 - di ^ 2) / ti + (sj ^ 2 - dj ^ 2) / tj + (sk ^ 2 - dk ^ 2) / tk)) =
      mk * (ti * tj * (ε - (sk ^ 2 - dk ^ 2) / tk) -
        ti * tj * ((si ^ 2 - di ^ 2) / ti + (sj ^ 2 - dj ^ 2) / tj)) := by ring
  rw [e, key]
  linarith

section Core
variable (s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε D₀ D₁ D₂ E₀ E₁ E₂ : ℝ)

/-- `R²` written through `D` and `E` (Σ m = 1). -/
def zbR2 : ℝ :=
  m₀ * m₁ * (s₂ ^ 2 - E₂) + m₁ * m₂ * (s₀ ^ 2 - E₀) + m₂ * m₀ * (s₁ ^ 2 - E₁) -
    (m₀ * D₀ + m₁ * D₁ + m₂ * D₂)

/-- `V` in free `t, ε`. -/
noncomputable def zbVt : ℝ :=
  m₀ * m₁ * s₂ ^ 2 + m₁ * m₂ * s₀ ^ 2 + m₂ * m₀ * s₁ ^ 2 -
    ε * (t₀ * t₁ * t₂ * ((m₀ / t₀ + m₁ / t₁ + m₂ / t₂) ^ 2 -
      2 * ((m₀ / t₀) ^ 2 + (m₁ / t₁) ^ 2 + (m₂ / t₂) ^ 2)) / 4)

/-- `σ = Σ E_l / t_l`. -/
noncomputable def zbSig : ℝ := E₀ / t₀ + E₁ / t₁ + E₂ / t₂

/-- `λ_k = tᵢDᵢ + tⱼDⱼ - ½ m_k tᵢtⱼ (ε - σ)`. -/
noncomputable def zbLam (ti tj Di Dj mk σ : ℝ) : ℝ := ti * Di + tj * Dj - mk * ti * tj * (ε - σ) / 2

/-- **(B.3)**, all `β ≥ 0`. -/
theorem zb_var_pos (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hl₀ : 0 ≤ zbLam ε t₁ t₂ D₁ D₂ m₀ (zbSig t₀ t₁ t₂ E₀ E₁ E₂))
    (hl₁ : 0 ≤ zbLam ε t₀ t₂ D₀ D₂ m₁ (zbSig t₀ t₁ t₂ E₀ E₁ E₂))
    (hl₂ : 0 ≤ zbLam ε t₀ t₁ D₀ D₁ m₂ (zbSig t₀ t₁ t₂ E₀ E₁ E₂))
    (hb₀ : 0 ≤ (m₀ / t₀ + m₁ / t₁ + m₂ / t₂) / 2 - m₀ / t₀)
    (hb₁ : 0 ≤ (m₀ / t₀ + m₁ / t₁ + m₂ / t₂) / 2 - m₁ / t₁)
    (hb₂ : 0 ≤ (m₀ / t₀ + m₁ / t₁ + m₂ / t₂) / 2 - m₂ / t₂) :
    zbR2 s₀ s₁ s₂ m₀ m₁ m₂ D₀ D₁ D₂ E₀ E₁ E₂ ≤ zbVt s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε := by
  set β₀ := (m₀ / t₀ + m₁ / t₁ + m₂ / t₂) / 2 - m₀ / t₀
  set β₁ := (m₀ / t₀ + m₁ / t₁ + m₂ / t₂) / 2 - m₁ / t₁
  set β₂ := (m₀ / t₀ + m₁ / t₁ + m₂ / t₂) / 2 - m₂ / t₂
  have key : zbVt s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε - zbR2 s₀ s₁ s₂ m₀ m₁ m₂ D₀ D₁ D₂ E₀ E₁ E₂ =
      t₁ * t₂ * β₀ ^ 2 * E₀ + t₀ * t₂ * β₁ ^ 2 * E₁ + t₀ * t₁ * β₂ ^ 2 * E₂ +
        β₀ * zbLam ε t₁ t₂ D₁ D₂ m₀ (zbSig t₀ t₁ t₂ E₀ E₁ E₂) +
        β₁ * zbLam ε t₀ t₂ D₀ D₂ m₁ (zbSig t₀ t₁ t₂ E₀ E₁ E₂) +
        β₂ * zbLam ε t₀ t₁ D₀ D₁ m₂ (zbSig t₀ t₁ t₂ E₀ E₁ E₂) := by
    simp only [zbVt, zbR2, zbLam, zbSig, β₀, β₁, β₂]
    field_simp
    ring
  have : 0 ≤ zbVt s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε - zbR2 s₀ s₁ s₂ m₀ m₁ m₂ D₀ D₁ D₂ E₀ E₁ E₂ := by
    rw [key]; positivity
  linarith

/-- **(B.3)**, the case `c₂ ≥ c₀ + c₁` (multipliers `c₁, c₀` on `λ₀, λ₁`). -/
theorem zb_var_neg (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hε : 0 < ε)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hD₂ : 0 ≤ D₂)
    (hl₀ : 0 ≤ zbLam ε t₁ t₂ D₁ D₂ m₀ (zbSig t₀ t₁ t₂ E₀ E₁ E₂))
    (hl₁ : 0 ≤ zbLam ε t₀ t₂ D₀ D₂ m₁ (zbSig t₀ t₁ t₂ E₀ E₁ E₂))
    (hc : m₀ / t₀ + m₁ / t₁ ≤ m₂ / t₂) :
    zbR2 s₀ s₁ s₂ m₀ m₁ m₂ D₀ D₁ D₂ E₀ E₁ E₂ ≤ zbVt s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε := by
  set c₀ := m₀ / t₀
  set c₁ := m₁ / t₁
  set c₂ := m₂ / t₂
  have hc₀ : 0 < c₀ := div_pos hm₀ ht₀
  have hc₁ : 0 < c₁ := div_pos hm₁ ht₁
  set σ := zbSig t₀ t₁ t₂ E₀ E₁ E₂
  -- the multiplier bound
  set B := m₀ * D₀ + m₁ * D₁ + m₂ * D₂ - m₀ * m₁ * t₂ * (ε - σ)
  have hB : 0 ≤ B := by
    have h1 : c₁ * zbLam ε t₁ t₂ D₁ D₂ m₀ σ + c₀ * zbLam ε t₀ t₂ D₀ D₂ m₁ σ =
        m₀ * D₀ + m₁ * D₁ + (c₀ + c₁) * t₂ * D₂ - m₀ * m₁ * t₂ * (ε - σ) := by
      simp only [zbLam, c₀, c₁]; field_simp; ring
    have h2 : (c₀ + c₁) * t₂ * D₂ ≤ m₂ * D₂ := by
      have : (c₀ + c₁) * t₂ ≤ m₂ := by
        have := mul_le_mul_of_nonneg_right hc ht₂.le
        simp only [c₂] at this; rwa [div_mul_cancel₀ _ ht₂.ne'] at this
      exact mul_le_mul_of_nonneg_right this hD₂
    have h3 : 0 ≤ c₁ * zbLam ε t₁ t₂ D₁ D₂ m₀ σ + c₀ * zbLam ε t₀ t₂ D₀ D₂ m₁ σ := by
      positivity
    simp only [B]; linarith
  have key : zbVt s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε - zbR2 s₀ s₁ s₂ m₀ m₁ m₂ D₀ D₁ D₂ E₀ E₁ E₂ =
      ε * (t₀ * t₁ * t₂ * ((c₀ + c₁ - c₂) / 2) ^ 2) + m₁ * t₂ * (c₂ - c₀) * E₀ +
        m₀ * t₂ * (c₂ - c₁) * E₁ + B := by
    simp only [zbVt, zbR2, zbSig, B, σ, c₀, c₁, c₂]
    field_simp
    ring
  have : 0 ≤ zbVt s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε - zbR2 s₀ s₁ s₂ m₀ m₁ m₂ D₀ D₁ D₂ E₀ E₁ E₂ := by
    rw [key]
    have : 0 ≤ c₂ - c₀ := by linarith
    have : 0 ≤ c₂ - c₁ := by linarith
    positivity
  linarith

end Core

/-! ## Upper sides and the assembly -/

theorem zb_upper (z₀ z₁ z₂ : ℝ) (h₀ : 0 < z₀) (h₁ : 0 < z₁) (h₂ : 0 < z₂) :
    0 < fs z₀ z₁ z₂ z₀ ∧ 0 < fs z₀ z₁ z₂ z₁ ∧ 0 < fs z₀ z₁ z₂ z₂ ∧ fs z₀ z₁ z₂ z₀ ≤ 1 ∧
      fs z₀ z₁ z₂ z₁ ≤ 1 ∧ fs z₀ z₁ z₂ z₂ ≤ 1 ∧
      0 < fs z₀ z₁ z₂ z₀ + fs z₀ z₁ z₂ z₁ + fs z₀ z₁ z₂ z₂ - 2 := by
  have hΔ : 0 < (z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁) := by positivity
  have e0 : fs z₀ z₁ z₂ z₀ = z₀ * (z₁ + z₂) * (z₀ + z₁ + z₂) / ((z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁)) := by
    unfold fs fS fDelta fZ; congr 1 <;> ring
  have e1 : fs z₀ z₁ z₂ z₁ = z₁ * (z₀ + z₂) * (z₀ + z₁ + z₂) / ((z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁)) := by
    unfold fs fS fDelta fZ; congr 1 <;> ring
  have e2 : fs z₀ z₁ z₂ z₂ = z₂ * (z₀ + z₁) * (z₀ + z₁ + z₂) / ((z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁)) := by
    unfold fs fS fDelta fZ; congr 1 <;> ring
  rw [e0, e1, e2]
  refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_le_one hΔ]; nlinarith [mul_pos h₁ h₂, mul_pos (mul_pos h₁ h₂) (add_pos h₁ h₂)]
  · rw [div_le_one hΔ]; nlinarith [mul_pos h₀ h₂, mul_pos (mul_pos h₀ h₂) (add_pos h₀ h₂)]
  · rw [div_le_one hΔ]; nlinarith [mul_pos h₀ h₁, mul_pos (mul_pos h₀ h₁) (add_pos h₀ h₁)]
  · have : z₀ * (z₁ + z₂) * (z₀ + z₁ + z₂) / ((z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁)) +
        z₁ * (z₀ + z₂) * (z₀ + z₁ + z₂) / ((z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁)) +
        z₂ * (z₀ + z₁) * (z₀ + z₁ + z₂) / ((z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁)) - 2 =
        2 * z₀ * z₁ * z₂ / ((z₁ + z₂) * (z₀ + z₂) * (z₀ + z₁)) := by
      field_simp; ring
    rw [this]; positivity

theorem zbG_self (r d : Fin 3 → ℝ) (i : Fin 3) : zbG r d i i = r i ^ 2 := if_pos rfl
theorem zbG_ne (r d : Fin 3 → ℝ) {i j : Fin 3} (h : i ≠ j) :
    zbG r d i j = (r i ^ 2 + r j ^ 2 - d (zbThird i j) ^ 2) / 2 := if_neg h

/-! ### Permutation lemmas over free variables

The assembly below uses (B.2)/(B.3) in the three rotations of the indices. These identities are proved
here once over free variables; at the use sites `ring` would see through the `set` variables
(`tᵢ = 2 sᵢ - ε`, `sᵢ = Sᵢ / Δ`, ...) and normalise far larger terms. -/

theorem zbLam_k0 {ε ti tj Di Dj mk a b c : ℝ}
    (h : 0 ≤ ti * Di + tj * Dj - mk * ti * tj * (ε - (a + b + c)) / 2) :
    0 ≤ zbLam ε ti tj Di Dj mk (c + a + b) := by
  unfold zbLam; rwa [show c + a + b = a + b + c by ring]

theorem zbLam_k1 {ε ti tj Di Dj mk a b c : ℝ}
    (h : 0 ≤ ti * Di + tj * Dj - mk * ti * tj * (ε - (a + b + c)) / 2) :
    0 ≤ zbLam ε ti tj Di Dj mk (a + c + b) := by
  unfold zbLam; rwa [show a + c + b = a + b + c by ring]

theorem zbLam_k2 {ε ti tj Di Dj mk a b c : ℝ}
    (h : 0 ≤ ti * Di + tj * Dj - mk * ti * tj * (ε - (a + b + c)) / 2) :
    0 ≤ zbLam ε ti tj Di Dj mk (a + b + c) := h

theorem zbLam_swap {ε ti tj Di Dj mk σ σ' : ℝ} (h : 0 ≤ zbLam ε ti tj Di Dj mk σ) (e : σ = σ') :
    0 ≤ zbLam ε tj ti Dj Di mk σ' := by
  subst e; unfold zbLam at h ⊢; linarith

theorem zbLam_congr {ε ti tj Di Dj mk σ σ' : ℝ} (h : 0 ≤ zbLam ε ti tj Di Dj mk σ) (e : σ = σ') :
    0 ≤ zbLam ε ti tj Di Dj mk σ' := e ▸ h

theorem zbSig_rot (t₀ t₁ t₂ E₀ E₁ E₂ : ℝ) :
    zbSig t₀ t₁ t₂ E₀ E₁ E₂ = zbSig t₁ t₂ t₀ E₁ E₂ E₀ := by unfold zbSig; ring

/-- (B.3) for the indices rotated by one gives (B.3). -/
theorem zb_rot_le {s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε D₀ D₁ D₂ E₀ E₁ E₂ : ℝ}
    (h : zbR2 s₁ s₂ s₀ m₁ m₂ m₀ D₁ D₂ D₀ E₁ E₂ E₀ ≤ zbVt s₁ s₂ s₀ m₁ m₂ m₀ t₁ t₂ t₀ ε) :
    zbR2 s₀ s₁ s₂ m₀ m₁ m₂ D₀ D₁ D₂ E₀ E₁ E₂ ≤ zbVt s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε := by
  have e1 : zbR2 s₁ s₂ s₀ m₁ m₂ m₀ D₁ D₂ D₀ E₁ E₂ E₀ = zbR2 s₀ s₁ s₂ m₀ m₁ m₂ D₀ D₁ D₂ E₀ E₁ E₂ := by
    unfold zbR2; ring
  have e2 : zbVt s₁ s₂ s₀ m₁ m₂ m₀ t₁ t₂ t₀ ε = zbVt s₀ s₁ s₂ m₀ m₁ m₂ t₀ t₁ t₂ ε := by
    unfold zbVt; ring
  rwa [e1, e2] at h

/-- **R2c-V proved.** -/
theorem zbVarianceAlg_done : ZbVarianceAlg := by
  intro z m r d hz hm hsum hch hds
  obtain ⟨hr, hd, hD, hB1⟩ := hch
  obtain ⟨ps₀, ps₁, ps₂, s₀1, s₁1, s₂1, hε0⟩ := zb_upper (z 0) (z 1) (z 2) (hz 0) (hz 1) (hz 2)
  have hd₀ := hds 0
  have hd₁ := hds 1
  have hd₂ := hds 2
  set s₀ := fs (z 0) (z 1) (z 2) (z 0) with hs₀
  set s₁ := fs (z 0) (z 1) (z 2) (z 1) with hs₁
  set s₂ := fs (z 0) (z 1) (z 2) (z 2) with hs₂
  set ε := s₀ + s₁ + s₂ - 2 with hε
  set t₀ := 2 * s₀ - ε with ht₀
  set t₁ := 2 * s₁ - ε with ht₁
  set t₂ := 2 * s₂ - ε with ht₂
  have pt₀ : 0 < t₀ := by linarith
  have pt₁ : 0 < t₁ := by linarith
  have pt₂ : 0 < t₂ := by linarith
  set D₀ := zbD m r d 0
  set D₁ := zbD m r d 1
  set D₂ := zbD m r d 2
  set E₀ := s₀ ^ 2 - d 0 ^ 2 with hE₀
  set E₁ := s₁ ^ 2 - d 1 ^ 2 with hE₁
  set E₂ := s₂ ^ 2 - d 2 ^ 2 with hE₂
  have nE₀ : 0 ≤ E₀ := by nlinarith [hd 0]
  have nE₁ : 0 ≤ E₁ := by nlinarith [hd 1]
  have nE₂ : 0 ≤ E₂ := by nlinarith [hd 2]
  set σ := zbSig t₀ t₁ t₂ E₀ E₁ E₂ with hσ
  -- λ₀ from the chord (1,2)
  obtain ⟨p, q, hp0, hp, hq0, hq, hpq, hb⟩ := hB1 1 2 (by decide) t₁ t₂ pt₁ pt₂
  have th : zbThird 1 2 = 0 := rfl
  rw [th] at hpq hb
  have l₀ := zb_lambda s₁ s₂ s₀ ε t₁ t₂ t₀ (d 1) (d 2) (d 0) D₁ D₂ (m 0) p q ps₁ ps₂ ps₀ s₁1
    s₂1 s₀1 (by ring) hε0 rfl rfl rfl (hm 0) hd₁ hd₂ (hd 0) hd₀ hp0 hp hq0 hq hpq hb
  have L₀ : 0 ≤ zbLam ε t₁ t₂ D₁ D₂ (m 0) σ := zbLam_k0 l₀
  obtain ⟨p, q, hp0, hp, hq0, hq, hpq, hb⟩ := hB1 0 2 (by decide) t₀ t₂ pt₀ pt₂
  have th : zbThird 0 2 = 1 := rfl
  rw [th] at hpq hb
  have l₁ := zb_lambda s₀ s₂ s₁ ε t₀ t₂ t₁ (d 0) (d 2) (d 1) D₀ D₂ (m 1) p q ps₀ ps₂ ps₁ s₀1
    s₂1 s₁1 (by ring) hε0 rfl rfl rfl (hm 1) hd₀ hd₂ (hd 1) hd₁ hp0 hp hq0 hq hpq hb
  have L₁ : 0 ≤ zbLam ε t₀ t₂ D₀ D₂ (m 1) σ := zbLam_k1 l₁
  obtain ⟨p, q, hp0, hp, hq0, hq, hpq, hb⟩ := hB1 0 1 (by decide) t₀ t₁ pt₀ pt₁
  have th : zbThird 0 1 = 2 := rfl
  rw [th] at hpq hb
  have l₂ := zb_lambda s₀ s₁ s₂ ε t₀ t₁ t₂ (d 0) (d 1) (d 2) D₀ D₁ (m 2) p q ps₀ ps₁ ps₂ s₀1
    s₁1 s₂1 (by ring) hε0 rfl rfl rfl (hm 2) hd₀ hd₁ (hd 2) hd₂ hp0 hp hq0 hq hpq hb
  have L₂ : 0 ≤ zbLam ε t₀ t₁ D₀ D₁ (m 2) σ := zbLam_k2 l₂
  -- R² through D and E
  have hR : m 0 * r 0 ^ 2 + m 1 * r 1 ^ 2 + m 2 * r 2 ^ 2 =
      zbR2 s₀ s₁ s₂ (m 0) (m 1) (m 2) D₀ D₁ D₂ E₀ E₁ E₂ := by
    have hs3 : m 0 + m 1 + m 2 = 1 := by simpa [Fin.sum_univ_three] using hsum
    simp only [zbR2, D₀, D₁, D₂, zbD, Fin.sum_univ_three, zbG_self,
      zbG_ne r d (show (0 : Fin 3) ≠ 1 by decide), zbG_ne r d (show (0 : Fin 3) ≠ 2 by decide),
      zbG_ne r d (show (1 : Fin 3) ≠ 0 by decide), zbG_ne r d (show (1 : Fin 3) ≠ 2 by decide),
      zbG_ne r d (show (2 : Fin 3) ≠ 0 by decide), zbG_ne r d (show (2 : Fin 3) ≠ 1 by decide)]
    have a1 : zbThird 0 1 = 2 := rfl
    have a2 : zbThird 0 2 = 1 := rfl
    have a3 : zbThird 1 0 = 2 := rfl
    have a4 : zbThird 1 2 = 0 := rfl
    have a5 : zbThird 2 0 = 1 := rfl
    have a6 : zbThird 2 1 = 0 := rfl
    rw [a1, a2, a3, a4, a5, a6]
    linear_combination (-(m 0 * r 0 ^ 2 + m 1 * r 1 ^ 2 + m 2 * r 2 ^ 2)) * hs3
  have hVe : fV (z 0) (z 1) (z 2) (m 0) (m 1) (m 2) = zbVt s₀ s₁ s₂ (m 0) (m 1) (m 2) t₀ t₁ t₂ ε := by
    simp only [fV, zbVt]
    first | rfl | ring
  rw [hR, hVe]
  have hσ1 : σ = zbSig t₁ t₂ t₀ E₁ E₂ E₀ := hσ.trans (zbSig_rot ..)
  have hσ2 : σ = zbSig t₂ t₀ t₁ E₂ E₀ E₁ := hσ1.trans (zbSig_rot ..)
  have hm₀ := hm 0
  have hm₁ := hm 1
  have hm₂ := hm 2
  have nD₀ := hD 0
  have nD₁ := hD 1
  have nD₂ := hD 2
  by_cases c₂ : m 2 / t₂ ≤ m 0 / t₀ + m 1 / t₁
  · by_cases c₁ : m 1 / t₁ ≤ m 0 / t₀ + m 2 / t₂
    · by_cases c₀ : m 0 / t₀ ≤ m 1 / t₁ + m 2 / t₂
      · exact zb_var_pos s₀ s₁ s₂ (m 0) (m 1) (m 2) t₀ t₁ t₂ ε D₀ D₁ D₂ E₀ E₁ E₂ pt₀ pt₁ pt₂
          nE₀ nE₁ nE₂ L₀ L₁ L₂ (by linarith) (by linarith) (by linarith)
      · -- `c₀` is the large one: rotate `(0,1,2) → (1,2,0)`
        exact zb_rot_le (zb_var_neg s₁ s₂ s₀ (m 1) (m 2) (m 0) t₁ t₂ t₀ ε D₁ D₂ D₀ E₁ E₂ E₀
          hm₁ hm₂ hm₀ pt₁ pt₂ pt₀ hε0 nE₁ nE₂ nD₀ (zbLam_swap L₁ hσ1) (zbLam_swap L₂ hσ1)
          (by linarith))
    · exact zb_rot_le (zb_rot_le (zb_var_neg s₂ s₀ s₁ (m 2) (m 0) (m 1) t₂ t₀ t₁ ε D₂ D₀ D₁ E₂ E₀ E₁
        hm₂ hm₀ hm₁ pt₂ pt₀ pt₁ hε0 nE₂ nE₀ nD₁ (zbLam_congr L₂ hσ2) (zbLam_swap L₀ hσ2)
        (by linarith)))
  · exact zb_var_neg s₀ s₁ s₂ (m 0) (m 1) (m 2) t₀ t₁ t₂ ε D₀ D₁ D₂ E₀ E₁ E₂ hm₀ hm₁ hm₂
      pt₀ pt₁ pt₂ hε0 nE₀ nE₁ nD₂ L₀ L₁ (by linarith)

/-- **`modSharePrice_le` from the geometric chord part alone.** -/
theorem modSharePrice_le_of_chord (hC : ZbChordExists) : stub_pi% @modSharePrice_le.stmt :=
  modSharePrice_le_of_parts hC zbVarianceAlg_done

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
# R2c-G, first part: weighted first variation and the Gram data at the barycenter (ModZb)

* `zb_wpairing_nonpos`: weighted first variation `Σ mᵢ ⟨z, yᵢ⟩_O ≤ 0` at a weighted
  squared-distance minimizer (the weighted form of OAI `tangentPairing_sum_nonpos_of_minimum`).
* `zbConeSides Z O`: the cone sides `d_k = d(log Xᵢ, log Xⱼ)` in `T_O X` (`X₀=A, X₁=C, X₂=B`).
* `ZbChordB1` (open): the chord estimate (B.1) for these sides at the barycenter.
* `zbChordExists_of_B1`: `ZbChordB1 → ZbChordExists`; with it
  `modSharePrice_le_of_B1 : ZbChordB1 → type_of% @modSharePrice_le`.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology
open OAI OAI.HyperbolicObstruction

/-- **Weighted first variation** at a weighted squared-distance minimizer. -/
theorem zb_wpairing_nonpos {X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι] (h : CATZero X)
    (o : X) (y : ι → X) (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hmin : ∀ x : X, ∑ i, m i * dist o (y i) ^ 2 ≤ ∑ i, m i * dist x (y i) ^ 2) (z : X) :
    ∑ i, m i * CATZero.tangentPairing h o z (y i) ≤ 0 := by
  set M := ∑ i, m i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hm i
  have hbound (a : ℝ) (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
      (∑ i, m i * CATZero.radialPairing h o z (y i) a 1) ≤ a * M * dist o z ^ 2 / 2 := by
    have he (i : ι) : dist (CATZero.segment h o z a) (y i) ^ 2 =
        a ^ 2 * dist o z ^ 2 + dist o (y i) ^ 2 -
          2 * a * CATZero.radialPairing h o z (y i) a 1 := by
      dsimp [CATZero.radialPairing]
      rw [(CATZero.segment_spec h o (y i)).2.1]
      field_simp [ha.1.ne']
      ring
    have hm' := hmin (CATZero.segment h o z a)
    simp_rw [he] at hm'
    have e : ∑ i, m i * (a ^ 2 * dist o z ^ 2 + dist o (y i) ^ 2 -
          2 * a * CATZero.radialPairing h o z (y i) a 1) =
        a ^ 2 * dist o z ^ 2 * M + ∑ i, m i * dist o (y i) ^ 2 -
          2 * a * ∑ i, m i * CATZero.radialPairing h o z (y i) a 1 := by
      simp only [M, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [e] at hm'
    apply (mul_le_mul_iff_of_pos_left ha.1).mp
    nlinarith
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have hlim := tendsto_finsetSum Finset.univ
    (fun i _ => (CATZero.radialPairing_endpoint_tendsto h o z (y i)).const_mul (m i))
  have hr : Tendsto (fun t : ℝ => t ^ 2 * M * dist o z ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((ht.pow 2).mul_const M).mul_const (dist o z ^ 2)).div_const 2
  apply le_of_tendsto_of_tendsto hlim hr
  filter_upwards [htp, ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t ht0 ht1
  exact hbound (t ^ 2) ⟨sq_pos_of_pos ht0, by nlinarith⟩

section Gram
variable {f : FiniteTensorClass ℂ →+* ℝ} (Z : ZhouPlacement f)

/-- The sites in Liu's order `X₀ = A, X₁ = C, X₂ = B`. -/
def zbSites : Fin 3 → Z.X := ![Z.A, Z.C, Z.B]

/-- The logarithms of the sites at `O`. -/
noncomputable def zbLog (O : Z.X) (i : Fin 3) : TangentCone (zb_catZero Z.X) O :=
  TangentCone.log (zb_catZero Z.X) O (zbSites Z i)

/-- Cone sides: `d_k = d(log Xᵢ, log Xⱼ)` for `{i,j,k} = {0,1,2}`. -/
noncomputable def zbConeSides (O : Z.X) : Fin 3 → ℝ :=
  ![dist (zbLog Z O 1) (zbLog Z O 2), dist (zbLog Z O 0) (zbLog Z O 2),
    dist (zbLog Z O 0) (zbLog Z O 1)]

/-- Distances from `O` to the sites. -/
noncomputable def zbRad (O : Z.X) : Fin 3 → ℝ := fun i => dist O (zbSites Z i)

theorem zbG_pairing (O : Z.X) (i j : Fin 3) :
    zbG (zbRad Z O) (zbConeSides Z O) i j =
      (TangentCone.coneData (zb_catZero Z.X) O).pairing (zbLog Z O i) (zbLog Z O j) := by
  have hn : ∀ k, (TangentCone.coneData (zb_catZero Z.X) O).normSq (zbLog Z O k) =
      zbRad Z O k ^ 2 := fun k => TangentCone.normSq_log _ _ _
  unfold ConeData.pairing
  rw [hn, hn]
  by_cases hij : i = j
  · subst hij; rw [zbG_self, dist_self]; ring
  · rw [zbG_ne _ _ hij]
    congr 2
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl |
      exact congrArg (· ^ 2) (dist_comm _ _)

end Gram

/-- **R2c-G2 (open): the chord estimate (B.1)** at the `m`-barycenter, for the cone sides. -/
def ZbChordB1 : Prop :=
  ∀ {f : FiniteTensorClass ℂ →+* ℝ} (Z : ZhouPlacement f) (m : Fin 3 → ℝ), (∀ i, 0 < m i) →
    ∑ i, m i = 1 → ∀ O : Z.X,
      (∀ Y : Z.X, ∑ i, m i * dist O (zbSites Z i) ^ 2 ≤ ∑ i, m i * dist Y (zbSites Z i) ^ 2) →
      ∀ i j : Fin 3, i ≠ j → ∀ wi wj : ℝ, 0 < wi → 0 < wj →
        ∃ p q : ℝ, 0 ≤ p ∧ p ≤ zbConeSides Z O j ∧ 0 ≤ q ∧ q ≤ zbConeSides Z O i ∧
          p + q + zbConeSides Z O (zbThird i j) ≤ 2 ∧
          wi * (zbConeSides Z O j ^ 2 -
              2 * zbD m (zbRad Z O) (zbConeSides Z O) i / m (zbThird i j)) +
            wj * (zbConeSides Z O i ^ 2 -
              2 * zbD m (zbRad Z O) (zbConeSides Z O) j / m (zbThird i j)) ≤
            wi * p ^ 2 + wj * q ^ 2

/-- **`ZbChordExists` from (B.1):** barycenter, first variation, `log` 1-Lipschitz. -/
theorem zbChordExists_of_B1 (hB : ZbChordB1) : ZbChordExists := by
  intro f Z m hm hsum
  have hk : 0 < Fintype.card (Fin 3) := by simp
  obtain ⟨O, hO, -⟩ := modCat0_barycenter_done 3 (zbSites Z) m hm (by norm_num)
  have hX := zb_catZero Z.X
  refine ⟨O, zbConeSides Z O, ?_, ?_, ?_, ?_⟩
  · exact (TangentCone.dist_log_le (zb_catZero Z.X) O Z.C Z.B).trans_eq (dist_comm _ _)
  · exact TangentCone.dist_log_le (zb_catZero Z.X) O Z.A Z.B
  · exact TangentCone.dist_log_le (zb_catZero Z.X) O Z.A Z.C
  have hr : (![dist O Z.A, dist O Z.C, dist O Z.B] : Fin 3 → ℝ) = zbRad Z O := by
    funext i; fin_cases i <;> rfl
  rw [hr]
  refine ⟨fun i => dist_nonneg, fun k => by fin_cases k <;> exact dist_nonneg, fun i => ?_,
    hB Z m hm hsum O hO⟩
  unfold zbD
  simp_rw [zbG_pairing]
  have := zb_wpairing_nonpos (zb_catZero Z.X) O (zbSites Z) m (fun i => (hm i).le) hO
    (zbSites Z i)
  simp_rw [← TangentCone.pairing_log] at this
  have e : ∑ j, (TangentCone.coneData (zb_catZero Z.X) O).pairing (zbLog Z O i) (zbLog Z O j) *
      m j = ∑ j, m j * (TangentCone.coneData (zb_catZero Z.X) O).pairing
        (TangentCone.log (zb_catZero Z.X) O (zbSites Z i))
        (TangentCone.log (zb_catZero Z.X) O (zbSites Z j)) :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e]
  linarith

/-- **`modSharePrice_le` from (B.1) alone.** -/
theorem modSharePrice_le_of_B1 (hB : ZbChordB1) : stub_pi% @modSharePrice_le.stmt :=
  modSharePrice_le_of_chord (zbChordExists_of_B1 hB)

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
# R2c-G2: the chord estimate (B.1) from a sector-and-chord statement (ModZb)

Liu's proof of (B.1) (Appendix geo, "One projection for all chord estimates"). Fix `i ≠ j`, take
`k` to be the third index, weights `wᵢ, wⱼ > 0` and `W = wᵢ + wⱼ`, and let `P` be the
`wⱼ/W`-point of the chord `[vᵢ, vⱼ]` in `T_O X`. Then:

* (sector) `o, vᵢ, vⱼ` span a flat sector, so `W⟨P,vₐ⟩ = wᵢ⟨vᵢ,vₐ⟩ + wⱼ⟨vⱼ,vₐ⟩` for `a = i, j`
  and `W²|P|² = |wᵢvᵢ + wⱼvⱼ|²`;
* (chord) the three logarithms at `P` lie in a flat half-plane. Their triangle has price at most 1,
  so its perimeter is at most 2. Its sides are `p ≤ d_j` and `q ≤ dᵢ`. Since the weighted mean is
  zero, `wᵢ d(P,vᵢ)² + wⱼ d(P,vⱼ)² + W d(P,v_k)² ≤ wᵢp² + wⱼq²`;
* first variation at `P`, which is a completed-cone point (`zb_wpairing_cone`, proved).

`ZbSectorChord` (open) packages the sector and the chord. `zbChordB1_of_sector` derives
(B.1) from it. The remaining step is pure algebra.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology
open OAI OAI.HyperbolicObstruction

/-- **Weighted first variation on the completed cone.** -/
theorem zb_wpairing_cone {X : Type*} [MetricSpace X] {ι : Type*} [Fintype ι] (h : CATZero X)
    (o : X) (y : ι → X) (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hmin : ∀ x : X, ∑ i, m i * dist o (y i) ^ 2 ≤ ∑ i, m i * dist x (y i) ^ 2)
    (v : TangentCone h o) :
    ∑ i, m i * (TangentCone.coneData h o).pairing v (TangentCone.log h o (y i)) ≤ 0 := by
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    apply isClosed_le _ continuous_const
    unfold ConeData.pairing ConeData.normSq
    fun_prop
  | ih p =>
    simp_rw [TangentCone.pairing_ray_log]
    have e : ∑ i, m i * ((p.weight : ℝ) * CATZero.tangentPairing h o p.point (y i)) =
        (p.weight : ℝ) * ∑ i, m i * CATZero.tangentPairing h o p.point (y i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos p.weight.coe_nonneg
      (zb_wpairing_nonpos h o y m hm hmin p.point)

/-! ## Index bookkeeping for `k = zbThird i j` -/

theorem zbThird_comm (i j : Fin 3) : zbThird j i = zbThird i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem zbThird_ne_left (i j : Fin 3) (h : i ≠ j) : zbThird i j ≠ i := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

theorem zbThird_ne_right (i j : Fin 3) (h : i ≠ j) : zbThird i j ≠ j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

theorem zbThird_left (i j : Fin 3) (h : i ≠ j) : zbThird i (zbThird i j) = j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

theorem zbThird_right (i j : Fin 3) (h : i ≠ j) : zbThird j (zbThird i j) = i := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

theorem zb_sum_three (i j : Fin 3) (h : i ≠ j) (F : Fin 3 → ℝ) :
    ∑ a, F a = F i + F j + F (zbThird i j) := by
  have hu : (Finset.univ : Finset (Fin 3)) = {i, j, zbThird i j} := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide
  rw [hu, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
  · simpa using (zbThird_ne_right i j h).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h, (zbThird_ne_left i j h).symm⟩

theorem zbG_comm (r d : Fin 3 → ℝ) (i j : Fin 3) : zbG r d i j = zbG r d j i := by
  by_cases h : i = j
  · subst h; rfl
  · rw [zbG_ne r d h, zbG_ne r d (Ne.symm h), zbThird_comm]; ring

/-! ## The open geometric statement and the algebra -/

/-- **R2c-G3 (open): sector and chord.** At the `m`-barycenter, for `i ≠ j` and `wᵢ, wⱼ > 0`,
some point `P` of the cone (the `wⱼ/W`-point of the chord `[vᵢ,vⱼ]`) satisfies the flat-sector
relations and the flat chord-triangle bound. -/
def ZbSectorChord : Prop :=
  ∀ {f : FiniteTensorClass ℂ →+* ℝ} (Z : ZhouPlacement f) (m : Fin 3 → ℝ), (∀ i, 0 < m i) →
    ∑ i, m i = 1 → ∀ O : Z.X,
      (∀ Y : Z.X, ∑ i, m i * dist O (zbSites Z i) ^ 2 ≤ ∑ i, m i * dist Y (zbSites Z i) ^ 2) →
      ∀ i j : Fin 3, i ≠ j → ∀ wi wj : ℝ, 0 < wi → 0 < wj →
        ∃ P : TangentCone (zb_catZero Z.X) O,
          (wi + wj) * (TangentCone.coneData (zb_catZero Z.X) O).pairing P (zbLog Z O i) =
              wi * zbRad Z O i ^ 2 + wj * zbG (zbRad Z O) (zbConeSides Z O) i j ∧
          (wi + wj) * (TangentCone.coneData (zb_catZero Z.X) O).pairing P (zbLog Z O j) =
              wi * zbG (zbRad Z O) (zbConeSides Z O) i j + wj * zbRad Z O j ^ 2 ∧
          (wi + wj) ^ 2 * (TangentCone.coneData (zb_catZero Z.X) O).normSq P =
              wi ^ 2 * zbRad Z O i ^ 2 + 2 * wi * wj * zbG (zbRad Z O) (zbConeSides Z O) i j +
                wj ^ 2 * zbRad Z O j ^ 2 ∧
          ∃ p q : ℝ, 0 ≤ p ∧ p ≤ zbConeSides Z O j ∧ 0 ≤ q ∧ q ≤ zbConeSides Z O i ∧
            p + q + zbConeSides Z O (zbThird i j) ≤ 2 ∧
            wi * dist P (zbLog Z O i) ^ 2 + wj * dist P (zbLog Z O j) ^ 2 +
                (wi + wj) * dist P (zbLog Z O (zbThird i j)) ^ 2 ≤ wi * p ^ 2 + wj * q ^ 2

/-- The algebra of (B.1). -/
theorem zb_B1_alg (wi wj mi mj mk ri rj rk di dj Gij Pi Pj Pk N p q : ℝ)
    (hwi : 0 < wi) (hwj : 0 < wj) (hmk : 0 < mk)
    (h1 : (wi + wj) * Pi = wi * ri ^ 2 + wj * Gij)
    (h2 : (wi + wj) * Pj = wi * Gij + wj * rj ^ 2)
    (h3 : (wi + wj) ^ 2 * N = wi ^ 2 * ri ^ 2 + 2 * wi * wj * Gij + wj ^ 2 * rj ^ 2)
    (hc : wi * (N + ri ^ 2 - 2 * Pi) + wj * (N + rj ^ 2 - 2 * Pj) +
      (wi + wj) * (N + rk ^ 2 - 2 * Pk) ≤ wi * p ^ 2 + wj * q ^ 2)
    (hfv : mi * Pi + mj * Pj + mk * Pk ≤ 0) :
    wi * (dj ^ 2 - 2 * -(mi * ri ^ 2 + mj * Gij + mk * ((ri ^ 2 + rk ^ 2 - dj ^ 2) / 2)) / mk) +
        wj * (di ^ 2 - 2 * -(mi * Gij + mj * rj ^ 2 + mk * ((rj ^ 2 + rk ^ 2 - di ^ 2) / 2)) / mk) ≤
      wi * p ^ 2 + wj * q ^ 2 := by
  set W := wi + wj with hW
  have hW0 : 0 < W := by linarith
  have k1 : wi * Pi + wj * Pj = W * N := by
    have : W * (wi * Pi + wj * Pj) = W * (W * N) := by
      have e : W * (wi * Pi + wj * Pj) = wi * (W * Pi) + wj * (W * Pj) := by ring
      rw [e, h1, h2]; nlinarith [h3]
    exact mul_left_cancel₀ hW0.ne' this
  have hc' : wi * ri ^ 2 + wj * rj ^ 2 + W * rk ^ 2 - 2 * W * Pk ≤ wi * p ^ 2 + wj * q ^ 2 := by
    nlinarith [k1]
  have hA : wi * (dj ^ 2 - 2 * -(mi * ri ^ 2 + mj * Gij + mk * ((ri ^ 2 + rk ^ 2 - dj ^ 2) / 2)) / mk) +
      wj * (di ^ 2 - 2 * -(mi * Gij + mj * rj ^ 2 + mk * ((rj ^ 2 + rk ^ 2 - di ^ 2) / 2)) / mk) =
      wi * ri ^ 2 + wj * rj ^ 2 + W * rk ^ 2 +
        2 / mk * (mi * (W * Pi) + mj * (W * Pj)) := by
    rw [h1, h2]; field_simp; ring
  have hC : 2 / mk * (mi * (W * Pi) + mj * (W * Pj)) ≤ -2 * W * Pk := by
    have : mi * (W * Pi) + mj * (W * Pj) ≤ W * (-(mk * Pk)) := by nlinarith
    calc 2 / mk * (mi * (W * Pi) + mj * (W * Pj)) ≤ 2 / mk * (W * (-(mk * Pk))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = -2 * W * Pk := by field_simp
  rw [hA]; linarith

/-- **(B.1) from the sector-and-chord statement.** -/
theorem zbChordB1_of_sector (hS : ZbSectorChord) : ZbChordB1 := by
  intro f Z m hm hsum O hO i j hij wi wj hwi hwj
  obtain ⟨P, h1, h2, h3, p, q, hp0, hp, hq0, hq, hpq, hc⟩ := hS Z m hm hsum O hO i j hij wi wj hwi hwj
  refine ⟨p, q, hp0, hp, hq0, hq, hpq, ?_⟩
  set k := zbThird i j with hk
  set C := TangentCone.coneData (zb_catZero Z.X) O
  set r := zbRad Z O
  set d := zbConeSides Z O
  have hn : ∀ a, C.normSq (zbLog Z O a) = r a ^ 2 := fun a => TangentCone.normSq_log _ _ _
  have hd : ∀ a, dist P (zbLog Z O a) ^ 2 =
      C.normSq P + r a ^ 2 - 2 * C.pairing P (zbLog Z O a) := by
    intro a; rw [← hn a]; unfold ConeData.pairing; ring
  rw [hd, hd, hd] at hc
  have hfv := zb_wpairing_cone (zb_catZero Z.X) O (zbSites Z) m (fun a => (hm a).le) hO P
  rw [zb_sum_three i j hij] at hfv
  have hDi : zbD m r d i = -(m i * r i ^ 2 + m j * zbG r d i j +
      m k * ((r i ^ 2 + r k ^ 2 - d j ^ 2) / 2)) := by
    unfold zbD
    rw [zb_sum_three i j hij, zbG_self, zbG_ne r d (zbThird_ne_left i j hij).symm,
      zbThird_left i j hij]
    ring
  have hDj : zbD m r d j = -(m i * zbG r d i j + m j * r j ^ 2 +
      m k * ((r j ^ 2 + r k ^ 2 - d i ^ 2) / 2)) := by
    unfold zbD
    rw [zb_sum_three i j hij, zbG_self, zbG_ne r d (zbThird_ne_right i j hij).symm,
      zbThird_right i j hij, zbG_comm r d j i]
    ring
  rw [hDi, hDj]
  exact zb_B1_alg wi wj (m i) (m j) (m k) (r i) (r j) (r k) (d i) (d j) (zbG r d i j)
    (C.pairing P (zbLog Z O i)) (C.pairing P (zbLog Z O j)) (C.pairing P (zbLog Z O k))
    (C.normSq P) p q hwi hwj (hm k) h1 h2 h3 hc (by simpa [zbLog] using hfv)

/-- **`modSharePrice_le` from the sector-and-chord statement.** -/
theorem modSharePrice_le_of_sector (hS : ZbSectorChord) : stub_pi% @modSharePrice_le.stmt :=
  modSharePrice_le_of_B1 (zbChordB1_of_sector hS)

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
# R2c-G3a: flat sectors in a CAT(0) Euclidean cone (ModZb)

`zb_sector`: in a CAT(0) space with a Euclidean cone structure (OAI `ConeData`), the
`λ`-point `P` of a geodesic `[x, y]` has the Euclidean pairings:
`⟨P,x⟩ = (1-λ)|x|² + λ⟨x,y⟩`, `⟨P,y⟩ = (1-λ)⟨x,y⟩ + λ|y|²`,
`|P|² = (1-λ)²|x|² + 2λ(1-λ)⟨x,y⟩ + λ²|y|²`.
The proof applies the CN inequality at the base points `s·x` for every `s ≥ 0`. The
`s`-coefficient gives `|P|² ≥` the Euclidean value, and `s = 0` gives `≤`.

So `ZbSectorChord` reduces to the open flat chord-triangle statement `ZbChordTri` at this
`P`. That statement needs tangent prices, the flat half-plane and the flat law.
-/

namespace APSPResearch
namespace Modular

open Classical
open OAI OAI.HyperbolicObstruction

theorem zb_affine_le (a b c e : ℝ) (h : ∀ s : ℝ, 0 ≤ s → a + s * b ≤ c + s * e) : b ≤ e := by
  by_contra hlt
  push Not at hlt
  have hbe : 0 < b - e := by linarith
  set s := (|c - a| + 1) / (b - e)
  have hs : 0 ≤ s := by positivity
  have := h s hs
  have k : s * (b - e) = |c - a| + 1 := div_mul_cancel₀ _ hbe.ne'
  have : c - a ≤ |c - a| := le_abs_self _
  nlinarith

theorem zb_sector {Y : Type*} [MetricSpace Y] (T : ConeData Y) (hT : CATZero Y) (x y : Y)
    (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    T.pairing (CATZero.segment hT x y l) x = (1 - l) * T.normSq x + l * T.pairing x y ∧
      T.pairing (CATZero.segment hT x y l) y = (1 - l) * T.pairing x y + l * T.normSq y ∧
      T.normSq (CATZero.segment hT x y l) =
        (1 - l) ^ 2 * T.normSq x + 2 * l * (1 - l) * T.pairing x y + l ^ 2 * T.normSq y := by
  set P := CATZero.segment hT x y l
  obtain ⟨g0, g1, gd⟩ := CATZero.segment_spec hT x y
  have hl : l ∈ Set.Icc (0 : ℝ) 1 := ⟨hl0, hl1⟩
  have hPx : dist P x = l * dist x y := by
    have := gd l hl 0 ⟨le_refl _, zero_le_one⟩
    rw [g0] at this; rw [this, sub_zero, abs_of_nonneg hl0]
  have hPy : dist P y = (1 - l) * dist x y := by
    have := gd l hl 1 ⟨zero_le_one, le_refl _⟩
    rw [g1] at this; rw [this, abs_of_nonpos (by linarith)]; ring
  set nx := T.normSq x
  set ny := T.normSq y
  set nP := T.normSq P
  set D := dist x y
  have hxy : D ^ 2 = nx + ny - 2 * T.pairing x y := by
    simp only [D, nx, ny, ConeData.pairing]; ring
  -- distances from `s • x`
  have dsP : ∀ s : ℝ, 0 ≤ s → dist (T.scale s x) P ^ 2 = (s ^ 2 - s) * nx + (1 - s) * nP + s * (l * D) ^ 2 := by
    intro s hs
    have := T.radial_metric s 1 hs zero_le_one x P
    rw [T.scale_one] at this
    rw [this, dist_comm x P, hPx]; simp only [nx, nP, ConeData.normSq]; ring
  have dsx : ∀ s : ℝ, 0 ≤ s → dist (T.scale s x) x ^ 2 = (s ^ 2 - s) * nx + (1 - s) * nx := by
    intro s hs
    have := T.radial_metric s 1 hs zero_le_one x x
    rw [T.scale_one] at this
    rw [this, dist_self]; simp only [nx, ConeData.normSq]; ring
  have dsy : ∀ s : ℝ, 0 ≤ s → dist (T.scale s x) y ^ 2 = (s ^ 2 - s) * nx + (1 - s) * ny + s * D ^ 2 := by
    intro s hs
    have := T.radial_metric s 1 hs zero_le_one x y
    rw [T.scale_one] at this
    rw [this]; simp only [nx, ny, ConeData.normSq]; ring
  have cn : ∀ s : ℝ, 0 ≤ s → nP + s * (-nx - nP + l ^ 2 * D ^ 2) ≤
      ((1 - l) * nx + l * ny - l * (1 - l) * D ^ 2) +
        s * (-(2 - l) * nx - l * ny + l * D ^ 2) := by
    intro s hs
    have := CATZero.segment_cn hT x y (T.scale s x) hl
    rw [dsP s hs, dsx s hs, dsy s hs] at this
    nlinarith
  have hge := zb_affine_le _ _ _ _ cn
  have hle := cn 0 le_rfl
  simp only [zero_mul, add_zero] at hle
  have hnP : nP = (1 - l) * nx + l * ny - l * (1 - l) * D ^ 2 := by linarith
  have pPx : T.pairing P x = (nP + nx - (l * D) ^ 2) / 2 := by
    have e := congrArg (· ^ 2) hPx
    simp only [ConeData.pairing, nP, nx]; linarith
  have pPy : T.pairing P y = (nP + ny - ((1 - l) * D) ^ 2) / 2 := by
    have e := congrArg (· ^ 2) hPy
    simp only [ConeData.pairing, nP, ny]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [pPx, hnP]; linear_combination (-l / 2) * hxy
  · rw [pPy, hnP]; linear_combination (-(1 - l) / 2) * hxy
  · rw [hnP]; linear_combination (-(l * (1 - l))) * hxy

/-- **R2c-G3b (open): the flat chord triangle (B.1).** Let `P` be the `wⱼ/W`-point of the
cone chord `[vᵢ,vⱼ]`. The three logarithms at `P` span a flat half-plane. Their triangle has
price at most 1 (`h₀({o,v₀,v₁,v₂}) ≤ 1`), so by the flat law its perimeter is at most 2. Its
sides are `p ≤ d_j` and `q ≤ dᵢ`, and the zero weighted mean gives the variance inequality. -/
def ZbChordTri : Prop :=
  ∀ {f : FiniteTensorClass ℂ →+* ℝ} (Z : ZhouPlacement f) (m : Fin 3 → ℝ), (∀ i, 0 < m i) →
    ∑ i, m i = 1 → ∀ O : Z.X,
      (∀ Y : Z.X, ∑ i, m i * dist O (zbSites Z i) ^ 2 ≤ ∑ i, m i * dist Y (zbSites Z i) ^ 2) →
      ∀ i j : Fin 3, i ≠ j → ∀ wi wj : ℝ, 0 < wi → 0 < wj →
        ∃ p q : ℝ, 0 ≤ p ∧ p ≤ zbConeSides Z O j ∧ 0 ≤ q ∧ q ≤ zbConeSides Z O i ∧
          p + q + zbConeSides Z O (zbThird i j) ≤ 2 ∧
          (let P := CATZero.segment (TangentCone.catZero (zb_catZero Z.X) O) (zbLog Z O i)
              (zbLog Z O j) (wj / (wi + wj))
           wi * dist P (zbLog Z O i) ^ 2 + wj * dist P (zbLog Z O j) ^ 2 +
              (wi + wj) * dist P (zbLog Z O (zbThird i j)) ^ 2 ≤ wi * p ^ 2 + wj * q ^ 2)

/-- **The sector-and-chord statement from the chord triangle.** -/
theorem zbSectorChord_of_tri (hT : ZbChordTri) : ZbSectorChord := by
  intro f Z m hm hsum O hO i j hij wi wj hwi hwj
  obtain ⟨p, q, hp0, hp, hq0, hq, hpq, hc⟩ := hT Z m hm hsum O hO i j hij wi wj hwi hwj
  set C := TangentCone.coneData (zb_catZero Z.X) O
  set W := wi + wj with hW
  have hW0 : 0 < W := by linarith
  set l := wj / W
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 := by rw [div_le_one hW0]; linarith
  have h1l : 1 - l = wi / W := by simp only [l]; field_simp; ring
  obtain ⟨s1, s2, s3⟩ := zb_sector C (TangentCone.catZero (zb_catZero Z.X) O) (zbLog Z O i)
    (zbLog Z O j) l hl0 hl1
  have hn : ∀ a, C.normSq (zbLog Z O a) = zbRad Z O a ^ 2 := fun a => TangentCone.normSq_log _ _ _
  have hG : C.pairing (zbLog Z O i) (zbLog Z O j) = zbG (zbRad Z O) (zbConeSides Z O) i j :=
    (zbG_pairing Z O i j).symm
  simp only [hn, hG, h1l] at s1 s2 s3
  refine ⟨_, ?_, ?_, ?_, p, q, hp0, hp, hq0, hq, hpq, hc⟩
  · rw [s1]; simp only [l]; field_simp
  · rw [s2]; simp only [l]; field_simp
  · rw [s3]; simp only [l]; field_simp

/-- **`modSharePrice_le` from the flat chord triangle alone.** -/
theorem modSharePrice_le_of_tri (hT : ZbChordTri) : stub_pi% @modSharePrice_le.stmt :=
  modSharePrice_le_of_sector (zbSectorChord_of_tri hT)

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
open Matrix
open scoped InnerProductSpace
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]


@[simp] lemma expNegENNReal_top : expNegENNReal ⊤ = 0 := by simp [expNegENNReal]






@[simp] lemma expNegENNReal_zero : expNegENNReal 0 = 1 := by simp [expNegENNReal]



lemma measureSum_measurable {S : Type*} [MeasurableSpace S] :
    Measurable (fun η : ℕ → Measure S => Measure.sum η) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.sum_apply _ hs]
  exact Measurable.tsum fun i => (Measure.measurable_coe hs).comp (measurable_pi_apply i)



def countablePoissonLaw {S : Type*} [MeasurableSpace S]
    (r : ℕ → ℝ≥0) (ν : ℕ → Measure S) : Measure (Measure S) :=
  (Measure.infinitePi fun i => finitePoissonLaw (r i) (ν i)).map Measure.sum

instance countablePoissonLaw_probability {S : Type*} [MeasurableSpace S]
    (r : ℕ → ℝ≥0) (ν : ℕ → Measure S) [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (countablePoissonLaw r ν) := by
  unfold countablePoissonLaw
  exact Measure.isProbabilityMeasure_map measureSum_measurable.aemeasurable





def laplaceTest {ι : Type*} [Fintype ι] (a : ι → ℝ≥0) : (ι → ℝ≥0∞) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => expNegENNReal (∑ i, (a i : ℝ≥0∞) * x i), by
      apply expNegENNReal_continuous.comp
      exact continuous_finsetSum _ fun i _ =>
        (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp (continuous_apply i)⟩

@[simp] lemma laplaceTest_zero {ι : Type*} [Fintype ι] :
    laplaceTest (0 : ι → ℝ≥0) = 1 := by
  ext x
  simp [laplaceTest]








def countablePoissonIntensity {S : Type*} [MeasurableSpace S]
    (r : ℕ → ℝ≥0) (ν : ℕ → Measure S) : Measure S :=
  Measure.sum fun i => (r i : ℝ≥0∞) • ν i


def finiteIntensityMarks {S : Type*} [MeasurableSpace S] [Nonempty S] (κ : Measure S) : Measure S :=
  if κ univ = 0 then Measure.dirac (Classical.choice ‹Nonempty S›) else (κ univ)⁻¹ • κ

instance finiteIntensityMarks_probability {S : Type*} [MeasurableSpace S] [Nonempty S]
    (κ : Measure S) [IsFiniteMeasure κ] : IsProbabilityMeasure (finiteIntensityMarks κ) := by
  by_cases hκ : κ univ = 0
  · simp only [finiteIntensityMarks,if_pos hκ]
    infer_instance
  · constructor
    simp [finiteIntensityMarks,hκ,ENNReal.inv_mul_cancel hκ (measure_ne_top _ _)]


def poissonRandomMeasureLaw {S : Type*} [MeasurableSpace S] [Nonempty S]
    (κ : Measure S) [SFinite κ] : Measure (Measure S) :=
  countablePoissonLaw (fun i => ((sfiniteSeq κ i) univ).toNNReal)
    (fun i => finiteIntensityMarks (sfiniteSeq κ i))

instance poissonRandomMeasureLaw_probability {S : Type*} [MeasurableSpace S] [Nonempty S]
    (κ : Measure S) [SFinite κ] : IsProbabilityMeasure (poissonRandomMeasureLaw κ) := by
  unfold poissonRandomMeasureLaw
  infer_instance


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



def stableLogIntensity (b : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (b * Real.exp (-b*x)))

instance stableLogIntensity_sigmaFinite (b : ℝ) : SigmaFinite (stableLogIntensity b) := by
  unfold stableLogIntensity
  infer_instance




def logMarkShift {S : Type*} (F : S → ℝ) (p : ℝ × S) : ℝ × S :=
  (p.1 + F p.2,p.2)



















def finiteMeasureCutKernel {S : Type*} [MeasurableSpace S] (n : ℕ) : Kernel (Measure S) S where
  toFun η := if η univ ≤ n then η else 0
  measurable' := measurable_id.piecewise
    (measurableSet_le (Measure.measurable_coe .univ) measurable_const) measurable_const

instance finiteMeasureCutKernel_finite {S : Type*} [MeasurableSpace S] (n : ℕ) :
    IsFiniteKernel (finiteMeasureCutKernel (S := S) n) := by
  refine ⟨n,by simp,fun η => ?_⟩
  change (if η univ ≤ n then η else 0) univ ≤ n
  split_ifs with h
  · exact h
  · simp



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










def stablePoissonTotal (η : Measure ℝ) : ℝ :=
  (∫⁻ x, ENNReal.ofReal (Real.exp x) ∂η).toReal

lemma stablePoissonTotal_measurable : Measurable stablePoissonTotal :=
  ENNReal.measurable_toReal.comp (Measure.measurable_lintegral (by fun_prop))




section Tilt
variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]















end Tilt




variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]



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
@[fun_prop] lemma measurable_measure_restrict {S : Type*} [MeasurableSpace S]
    {E : Set S} (hE : MeasurableSet E) : Measurable (fun η : Measure S => η.restrict E) := by
  apply Measure.measurable_of_measurable_coe
  intro t ht
  simp only [Measure.restrict_apply ht]
  exact Measure.measurable_coe (ht.inter hE)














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
section SphereInvariance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]





end SphereInvariance



section RotationCalculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]





variable [MeasurableSpace E] [BorelSpace E]










end RotationCalculus

local instance (N : ℕ) : IsFiniteMeasure (sphereLaw N) := by
  unfold sphereLaw unitSphereLaw
  infer_instance









def normalizedMeasure {S : Type*} [MeasurableSpace S] (μ : Measure S) : Measure S :=
  (μ univ)⁻¹ • μ

lemma measurable_measure_withDensity_fixed {S : Type*} [MeasurableSpace S]
    {f : S → ℝ≥0∞} (hf : Measurable f) : Measurable (fun μ : Measure S => μ.withDensity f) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [withDensity_apply _ hs,← lintegral_indicator hs]
  exact Measure.measurable_lintegral (hf.indicator hs)


lemma normalizedMeasure_measurable {S : Type*} [MeasurableSpace S] :
    Measurable (normalizedMeasure (S := S)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  change Measurable (fun μ : Measure S => (μ univ)⁻¹ * μ s)
  exact (Measure.measurable_coe MeasurableSet.univ).inv.mul (Measure.measurable_coe hs)








open Matrix
open scoped RealInnerProductSpace MatrixOrder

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




















section Polar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

lemma polar_lintegral (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) =
      ∫⁻ u : Metric.sphere (0:E) 1, ∫⁻ r : Ioi (0:ℝ),
        f ((r:ℝ) • (u:E)) ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) ∂μ.toSphere := by
  let h := homeomorphUnitSphereProd E
  let F : Metric.sphere (0:E) 1 × Ioi (0:ℝ) → ℝ≥0∞ :=
    fun p => f ((p.2:ℝ) • (p.1:E))
  have hF : Measurable F := hf.comp (measurable_snd.subtype_val.smul measurable_fst.subtype_val)
  calc
    _ = ∫⁻ x : ({(0:E)}ᶜ : Set E), f (x:E) ∂μ.comap Subtype.val := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl,
        restrict_compl_singleton]
    _ = ∫⁻ p, F p ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      convert (μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp hF) using 1
      apply lintegral_congr
      intro x
      change f (x:E) = f ((h x).2.val • (h x).1.val)
      have he := congrArg Subtype.val (h.symm_apply_apply x)
      exact congrArg f he.symm
    _ = _ := lintegral_prod _ hF.aemeasurable

lemma polar_lintegral_swap (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) =
      ∫⁻ r : Ioi (0:ℝ), ∫⁻ u : Metric.sphere (0:E) 1,
        f ((r:ℝ) • (u:E)) ∂μ.toSphere ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) := by
  rw [polar_lintegral μ f hf]
  exact lintegral_lintegral_swap
    (hf.comp (measurable_snd.subtype_val.smul measurable_fst.subtype_val)).aemeasurable

def normalizedAngular : Measure (Metric.sphere (0:E) 1) :=
  (μ.toSphere univ)⁻¹ • μ.toSphere

def haarRadiusMeasure : Measure (Ioi (0:ℝ)) :=
  μ.toSphere univ • Measure.volumeIoiPow (Module.finrank ℝ E - 1)

lemma angular_total_ne_zero : μ.toSphere univ ≠ 0 := by
  exact Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero μ)

lemma polar_lintegral_normalized (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) =
      ∫⁻ r : Ioi (0:ℝ), ∫⁻ u : Metric.sphere (0:E) 1,
        f ((r:ℝ) • (u:E)) ∂normalizedAngular μ ∂haarRadiusMeasure μ := by
  rw [haarRadiusMeasure,lintegral_smul_measure]
  simp only [normalizedAngular,lintegral_smul_measure,smul_eq_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (angular_total_ne_zero μ)),← mul_assoc,
    ENNReal.mul_inv_cancel (angular_total_ne_zero μ) (measure_ne_top _ _),one_mul]
  exact polar_lintegral_swap μ f hf


lemma polar_weighted_lintegral (f : E → ℝ≥0∞) (hf : Measurable f)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g ‖x‖ * f x ∂μ) =
      ∫⁻ r : Ioi (0:ℝ), g r * (∫⁻ u : Metric.sphere (0:E) 1,
        f ((r:ℝ) • (u:E)) ∂normalizedAngular μ) ∂haarRadiusMeasure μ := by
  rw [polar_lintegral_normalized μ (fun x => g ‖x‖ * f x) ((hg.comp measurable_norm).mul hf)]
  apply lintegral_congr
  intro r
  have hnorm (u : Metric.sphere (0:E) 1) : ‖(r:ℝ) • (u:E)‖ = (r:ℝ) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos r.property]; simp
  simp only [hnorm]
  exact lintegral_const_mul _ ((hf.comp (measurable_subtype_coe.const_smul (r:ℝ))))


end Polar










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






def heatTilt (s d : ℝ≥0) (f h : ℝ →ᵇ ℝ) (x : ℝ) : ℝ :=
  gaussianAverage s (expBCF d f * h) x / gaussianAverage s (expBCF d f) x









lemma heatTilt_const (s d : ℝ≥0) (f : ℝ →ᵇ ℝ) (a x : ℝ) :
    heatTilt s d f (BoundedContinuousFunction.const ℝ a) x = a := by
  unfold heatTilt gaussianAverage
  simp only [Pi.mul_apply,BoundedContinuousFunction.const_apply]
  rw [integral_mul_const]
  exact mul_div_cancel_left₀ a (gaussianAverage_exp_pos s d f x).ne'


lemma heatTilt_mono (s d : ℝ≥0) (f h k : ℝ →ᵇ ℝ)
    (hh : ∀ x, h x ≤ k x) (x : ℝ) : heatTilt s d f h x ≤ heatTilt s d f k x := by
  apply div_le_div_of_nonneg_right _ (gaussianAverage_exp_pos s d f x).le
  exact integral_mono (gaussianAverage_integrable s (expBCF d f*h) x)
    (gaussianAverage_integrable s (expBCF d f*k) x)
    (fun z => mul_le_mul_of_nonneg_left (hh _) (Real.exp_pos _).le)

lemma heatTilt_abs_le (s d : ℝ≥0) (f h : ℝ →ᵇ ℝ) (x : ℝ) :
    |heatTilt s d f h x| ≤ ‖h‖ := by
  rw [abs_le]
  constructor
  · have hh := heatTilt_mono s d f (BoundedContinuousFunction.const ℝ (-‖h‖)) h
      (fun y => (abs_le.mp (h.norm_coe_le_norm y)).1) x
    simpa only [heatTilt_const] using hh
  · have hh := heatTilt_mono s d f h (BoundedContinuousFunction.const ℝ ‖h‖)
      (fun y => (abs_le.mp (h.norm_coe_le_norm y)).2) x
    simpa only [heatTilt_const] using hh









lemma heatTilt_continuous (s d : ℝ≥0) (f h : ℝ →ᵇ ℝ) : Continuous (heatTilt s d f h) :=
  (gaussianAverage_continuous s (expBCF d f*h)).div
    (gaussianAverage_continuous s (expBCF d f)) (fun x => (gaussianAverage_exp_pos s d f x).ne')

def heatTiltBCF (s d : ℝ≥0) (f h : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨heatTilt s d f h,heatTilt_continuous s d f h⟩
    (2*‖h‖) (fun x y => by
      change |heatTilt s d f h x - heatTilt s d f h y| ≤ 2*‖h‖
      exact (abs_sub _ _).trans (by linarith [heatTilt_abs_le s d f h x,heatTilt_abs_le s d f h y]))

@[simp] lemma heatTiltBCF_apply (s d : ℝ≥0) (f h : ℝ →ᵇ ℝ) (x : ℝ) :
    heatTiltBCF s d f h x = heatTilt s d f h x := rfl





def shiftBCF (f : ℝ →ᵇ ℝ) (a : ℝ) : ℝ →ᵇ ℝ :=
  f.compContinuous ⟨fun x => x+a,by fun_prop⟩

@[simp] lemma shiftBCF_apply (f : ℝ →ᵇ ℝ) (a x : ℝ) : shiftBCF f a x = f (x+a) := rfl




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







structure HeatIntervalParam where
  duration : ℝ → ℝ
  rate : ℝ
  coefficient : ℝ≥0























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

def StableCascade : ℕ → MeasCat
  | 0 => MeasCat.of Unit
  | n+1 => MeasCat.of (Measure (ℝ×StableCascade n))

instance stableCascadeNonempty (n : ℕ) : Nonempty (StableCascade n) := by
  cases n with
  | zero => exact ⟨()⟩
  | succ n => exact ⟨(0 : Measure (ℝ×StableCascade n))⟩

def cascadeTotalE : (n : ℕ) → StableCascade n → ℝ≥0∞
  | 0, _ => 1
  | n+1, η => ∫⁻ p : ℝ×StableCascade n,
      ENNReal.ofReal (Real.exp p.1)*cascadeTotalE n p.2 ∂η


def cascadeTotal (n : ℕ) (η : StableCascade n) : ℝ := (cascadeTotalE n η).toReal


def cascadeLaw : (n : ℕ) → (Fin n → ℝ) → ProbabilityMeasure (StableCascade n)
  | 0, _ => ⟨Measure.dirac (),by exact Measure.dirac.isProbabilityMeasure⟩
  | n+1, z => ⟨poissonRandomMeasureLaw ((stableLogIntensity (z 0)).prod
      (cascadeLaw n (fun i => z i.succ) : Measure (StableCascade n))),by exact poissonRandomMeasureLaw_probability _⟩












attribute [fun_prop] stablePoissonTotal_measurable





def stableJumpMomentE (r : ℝ) (η : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (r*x)) ∂η

@[fun_prop] lemma stableJumpMomentE_measurable (r : ℝ) : Measurable (stableJumpMomentE r) :=
  Measure.measurable_lintegral (by fun_prop)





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
attribute [fun_prop] stablePoissonTotal_measurable

def stableMassKernel : Kernel (Measure ℝ) ℝ where
  toFun η := normalizedMeasure (η.withDensity (fun x => ENNReal.ofReal (Real.exp x)))
  measurable' := normalizedMeasure_measurable.comp (measurable_measure_withDensity_fixed (by fun_prop))

instance stableMassKernel_finite : IsFiniteKernel stableMassKernel := by
  refine ⟨1, by simp, ?_⟩
  intro η
  change (η.withDensity (fun x => ENNReal.ofReal (Real.exp x)) univ)⁻¹ *
    (η.withDensity (fun x => ENNReal.ofReal (Real.exp x)) univ) ≤ 1
  exact ENNReal.inv_mul_le_one _

def stableCountKernel : Kernel (Measure ℝ) ℝ :=
  stableMassKernel.withDensity (fun η x => ENNReal.ofReal (stablePoissonTotal η*Real.exp (-x)))

instance stableCountKernel_sFinite : IsSFiniteKernel stableCountKernel :=
  Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)





@[fun_prop] lemma measurable_fin_cons {A : Type*} [MeasurableSpace A] {n : ℕ}
    {f : A → ℝ} {g : A → Fin n → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => (Fin.cons (f a) (g a) : Fin (n+1) → ℝ)) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hf
  · simpa only [Fin.cons_succ,Function.comp_def] using (measurable_pi_apply j).comp hg




instance stableLogIntensity_noAtoms (b : ℝ) : NullSingletonClass (stableLogIntensity b) := by
  unfold stableLogIntensity
  infer_instance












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
attribute [fun_prop] stablePoissonTotal_measurable






















variable {S : Type*} [MeasurableSpace S]

def markedStableTotalE (η : Measure (ℝ × S)) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (Real.exp p.1) ∂η

@[fun_prop] lemma markedStableTotalE_measurable : Measurable (markedStableTotalE (S := S)) :=
  Measure.measurable_lintegral (by fun_prop)

def markedStableTotal (η : Measure (ℝ × S)) : ℝ := (markedStableTotalE η).toReal

@[fun_prop] lemma markedStableTotal_measurable : Measurable (markedStableTotal (S := S)) :=
  markedStableTotalE_measurable.ennreal_toReal



def markedStableMassKernel : Kernel (Measure (ℝ × S)) (ℝ × S) where
  toFun η := normalizedMeasure (η.withDensity (fun p => ENNReal.ofReal (Real.exp p.1)))
  measurable' := normalizedMeasure_measurable.comp (measurable_measure_withDensity_fixed (by fun_prop))

instance markedStableMassKernel_finite : IsFiniteKernel (markedStableMassKernel (S := S)) := by
  refine ⟨1, by simp, ?_⟩
  intro η
  change (η.withDensity (fun p => ENNReal.ofReal (Real.exp p.1)) univ)⁻¹ *
    (η.withDensity (fun p => ENNReal.ofReal (Real.exp p.1)) univ) ≤ 1
  exact ENNReal.inv_mul_le_one _

def markedStableCountKernel : Kernel (Measure (ℝ × S)) (ℝ × S) :=
  markedStableMassKernel.withDensity (fun η p => ENNReal.ofReal (markedStableTotal η*Real.exp (-p.1)))

instance markedStableCountKernel_sfinite : IsSFiniteKernel (markedStableCountKernel (S := S)) :=
  Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)





variable [Nonempty S]



def markedDistinctMoment : List (ℝ × (S → ℝ≥0∞)) → {m : ℕ} → Measure (ℝ × S) → (Fin m → ℝ) → ℝ≥0∞
  | [], _, _, _ => 1
  | rf::rs, _, η, z => ∫⁻ p, if ∃ i, z i = p.1 then 0 else
      ENNReal.ofReal (Real.exp (rf.1*p.1))*rf.2 p.2*
        markedDistinctMoment rs η (Fin.cons p.1 z) ∂markedStableCountKernel η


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
attribute [fun_prop] stablePoissonTotal_measurable
variable {S : Type*} [MeasurableSpace S]
variable [Nonempty S]














def markedBlockProbability : List (ℕ × (S → ℝ≥0∞)) → {m : ℕ} → Measure (ℝ × S) → (Fin m → ℝ) → ℝ≥0∞
  | [], _, _, _ => 1
  | nf::ns, _, η, z => ∫⁻ p, if ∃ i, z i = p.1 then 0 else
      (stableMassKernel (η.map Prod.fst) {p.1})^(nf.1-1)*nf.2 p.2*
        markedBlockProbability ns η (Fin.cons p.1 z) ∂markedStableMassKernel η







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
attribute [fun_prop] stablePoissonTotal_measurable
section MarkedStable
variable {S : Type*} [MeasurableSpace S]
variable [Nonempty S]






def centeredLogMark (ν : Measure S) (b : ℝ) (X : S → ℝ) : S → ℝ :=
  fun x => X x-Real.log (∫ y, Real.exp (b*X y) ∂ν)/b






end MarkedStable







@[reducible] def CascadeVisitShape : ℕ → Type
  | 0 => ℕ
  | n+1 => List (CascadeVisitShape n)

def cascadeVisitCount : (n : ℕ) → CascadeVisitShape n → ℕ
  | 0, r => r
  | n+1, ss => (ss.map (cascadeVisitCount n)).sum



def cascadeShapeProbability : (n : ℕ) → (Fin n → ℝ) → CascadeVisitShape n → StableCascade n → ℝ≥0∞
  | 0, _, _, _ => 1
  | n+1, z, ss, η => markedBlockProbability
      (ss.map (fun s => (cascadeVisitCount n s,cascadeShapeProbability n (fun i => z i.succ) s)))
      (η.map (logMarkShift (centeredLogMark (cascadeLaw n (fun i => z i.succ)) (z 0)
        (fun C => Real.log (cascadeTotal n C))))) (Fin.elim0 : Fin 0 → ℝ)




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




def focusedShapeProbability : (n : ℕ) → (Fin n → ℝ) → ℕ → CascadeVisitShape n → StableCascade n → ℝ≥0∞
  | n, z, 0, s, η => cascadeShapeProbability n z s η
  | 0, _, _+1, _, _ => 0
  | _+1, _, _+1, [], _ => 0
  | n+1, z, d+1, s::ss, η => markedBlockProbability
      ((cascadeVisitCount n s+1,focusedShapeProbability n (fun i => z i.succ) d s)::
        ss.map (fun s => (cascadeVisitCount n s,cascadeShapeProbability n (fun i => z i.succ) s)))
      (η.map (logMarkShift (centeredLogMark (cascadeLaw n (fun i => z i.succ)) (z 0)
        (fun C => Real.log (cascadeTotal n C))))) (Fin.elim0 : Fin 0 → ℝ)













@[reducible] def DecoratedCascade (S : Type) [MeasurableSpace S] : ℕ → MeasCat
  | 0 => MeasCat.of Unit
  | n+1 => MeasCat.of (Measure (ℝ×(S×DecoratedCascade S n)))

instance decoratedCascadeNonempty (S : Type) [MeasurableSpace S] (n : ℕ) :
    Nonempty (DecoratedCascade S n) := by
  cases n with
  | zero => exact ⟨()⟩
  | succ n => exact ⟨(0 : Measure (ℝ×(S×DecoratedCascade S n)))⟩

def decoratedCascadeLaw {S : Type} [MeasurableSpace S] [Nonempty S]
    (ν : ProbabilityMeasure S) : (n : ℕ) → (Fin n → ℝ) → ProbabilityMeasure (DecoratedCascade S n)
  | 0, _ => ⟨Measure.dirac (),by exact Measure.dirac.isProbabilityMeasure⟩
  | n+1, z => ⟨poissonRandomMeasureLaw ((stableLogIntensity (z 0)).prod
      ((ν : Measure S).prod (decoratedCascadeLaw ν n (fun i => z i.succ)))),
        by exact poissonRandomMeasureLaw_probability _⟩

def decoratedCascadeTransform {X S : Type} [MeasurableSpace X] [MeasurableSpace S]
    (step : X×S → X) : (n : ℕ) → (Fin n → X×S → ℝ) → X×DecoratedCascade S n → StableCascade n
  | 0, _, _ => ()
  | n+1, F, p => (markedStableCountKernel p.2).map (fun q : ℝ×(S×DecoratedCascade S n) =>
      (q.1+F 0 (p.1,q.2.1),decoratedCascadeTransform step n (fun i => F i.succ)
        (step (p.1,q.2.1),q.2.2)))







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
















def standardGaussianMark : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩




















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

def piMarkLaw {ι S : Type} [Fintype ι] [MeasurableSpace S]
    (ν : ι → ProbabilityMeasure S) : ProbabilityMeasure (ι → S) :=
  ⟨Measure.pi (fun i => (ν i : Measure S)),inferInstance⟩



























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















lemma canonicalRadialDensity_complete_square (n : ℕ) {b : ℝ} (hb : 0 < b)
    (z x : Spin (n+1)) :
    canonicalRadialDensity n b x * Real.exp (inner ℝ z x) =
      Real.exp (‖z‖^2/(2*b)) * canonicalRadialDensity n b (x - b⁻¹ • z) := by
  have he : -(b/2)*‖x‖^2 + inner ℝ z x = ‖z‖^2/(2*b) - (b/2)*‖x-b⁻¹ • z‖^2 := by
    rw [norm_sub_sq_real,inner_smul_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hb),mul_pow,real_inner_comm x z]
    field_simp
    ring
  unfold canonicalRadialDensity
  calc
    _ = radialNormalizer n * Real.exp (-(b/2)*‖x‖^2 + inner ℝ z x) := by rw [Real.exp_add]; ring
    _ = _ := by rw [he,Real.exp_sub,neg_mul,Real.exp_neg]; ring

lemma canonicalRadial_linear_integral (n : ℕ) {b : ℝ} (hb : 0 < b)
    (z : Spin (n+1)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (inner ℝ z x)) ∂canonicalRadialMass n b) =
      ENNReal.ofReal (Real.exp (-((n+1:ℕ):ℝ)*Real.log b/2 + ‖z‖^2/(2*b))) := by
  rw [canonicalRadialMass,lintegral_withDensity_eq_lintegral_mul _
    (canonicalRadialDensity_continuous n b).measurable.ennreal_ofReal (by fun_prop)]
  simp only [Pi.mul_apply,← ENNReal.ofReal_mul (canonicalRadialDensity_pos n b _).le,
    canonicalRadialDensity_complete_square n hb]
  simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (canonicalRadialDensity n b x)) (b⁻¹ • z)]
  rw [← ofReal_integral_eq_lintegral_ofReal (canonicalRadialDensity_integrable n hb)
    (Eventually.of_forall fun x => (canonicalRadialDensity_pos n b x).le),
    canonicalRadialDensity_integral n hb,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    Real.rpow_def_of_pos hb,← Real.exp_add]
  congr 2
  ring














def coordinateCascadeLaw (d k : ℕ) (z : Fin k → ℝ) (r : ℝ≥0) :
    Measure ((Fin d → ℝ) × DecoratedCascade (Fin d → ℝ) k) :=
  (Measure.pi (fun _ : Fin d => gaussianReal 0 r)).prod
    (decoratedCascadeLaw (piMarkLaw (fun _ : Fin d => standardGaussianMark)) k z)

instance coordinateCascadeLaw_probability (d k : ℕ) (z : Fin k → ℝ) (r : ℝ≥0) :
    IsProbabilityMeasure (coordinateCascadeLaw d k z r) := by
  unfold coordinateCascadeLaw
  infer_instance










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
open scoped Topology NNReal ENNReal
namespace SphericalPerceptronFreeEnergy






lemma integral_exp_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : E) (a : ℝ) : (∫ x, Real.exp (a*inner ℝ v x) ∂stdGaussian E)=
      Real.exp (a^2*‖v‖^2/2) := by
  have H := mgf_gaussianReal
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ v)) a
  simp only [integral_strongDual_stdGaussian,variance_dual_stdGaussian,innerSL_apply_norm,Real.coe_toNNReal (‖v‖^2) (sq_nonneg ‖v‖),zero_mul,zero_add] at H
  change (∫ x, Real.exp (a*inner ℝ v x) ∂stdGaussian E)=Real.exp (‖v‖^2*a^2/2) at H
  convert H using 1
  congr 1
  ring



end SphericalPerceptronFreeEnergy
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
namespace SphericalPerceptronFreeEnergy

lemma canonicalRadial_exp_integrable (n : ℕ) (z : Spin (n+1)) :
    Integrable (fun x => Real.exp (inner ℝ z x)) (canonicalRadialMass n 1) := by
  apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Eventually.of_forall fun x => (Real.exp_pos _).le)).mp
  rw [canonicalRadial_linear_integral n (by norm_num)]
  exact ENNReal.ofReal_ne_top

lemma canonicalRadial_exp_integral (n : ℕ) (z : Spin (n+1)) :
    (∫ x, Real.exp (inner ℝ z x) ∂canonicalRadialMass n 1)=Real.exp (‖z‖^2/2) := by
  have h := canonicalRadial_linear_integral n (b:=1) (by norm_num) z
  rw [←ofReal_integral_eq_lintegral_ofReal (canonicalRadial_exp_integrable n z)
    (Eventually.of_forall fun x => (Real.exp_pos _).le)] at h
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => (Real.exp_pos _).le) (Real.exp_pos _).le).mp
  simpa using h

lemma canonicalRadialMass_eq_stdGaussian (n : ℕ) :
    canonicalRadialMass n 1=stdGaussian (Spin (n+1)) := by
  apply Measure.ext_of_charFun
  funext z
  have hm : mgf (fun x => inner ℝ z x) (canonicalRadialMass n 1)=
      mgf (fun x => inner ℝ z x) (stdGaussian (Spin (n+1))) := by
    funext t
    change (∫ x, Real.exp (t*inner ℝ z x) ∂canonicalRadialMass n 1)=
      (∫ x, Real.exp (t*inner ℝ z x) ∂stdGaussian (Spin (n+1)))
    rw [integral_exp_inner_stdGaussian]
    have h := canonicalRadial_exp_integral n (t • z)
    simp only [real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
    exact h
  have hs : integrableExpSet (fun x => inner ℝ z x) (canonicalRadialMass n 1)=univ := by
    apply eq_univ_of_forall
    intro t
    change Integrable (fun x => Real.exp (t*inner ℝ z x)) _
    simpa only [real_inner_smul_left] using canonicalRadial_exp_integrable n (t • z)
  have h := eqOn_complexMGF_of_mgf hm (show (Complex.I:ℂ)∈{w | w.re∈interior
    (integrableExpSet (fun x => inner ℝ z x) (canonicalRadialMass n 1))} by simp [hs])
  simpa only [complexMGF,charFun_apply,real_inner_comm z, mul_comm Complex.I] using h

def gaussianRadialWeight (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (radialNormalizer n * Real.exp (-(1/2:ℝ)*r^2))

def gaussianRadiusLaw (n : ℕ) : Measure (Ioi (0:ℝ)) :=
  (haarRadiusMeasure (volume : Measure (Spin (n+1)))).withDensity
    (fun r => gaussianRadialWeight n r)

lemma stdGaussian_polar_lintegral (n : ℕ) (f : Spin (n+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂stdGaussian (Spin (n+1)))=
      ∫⁻ r : Ioi (0:ℝ), ∫⁻ u : Metric.sphere (0:Spin (n+1)) 1,
        f (r.val • u.val) ∂unitSphereLaw (n+1) ∂gaussianRadiusLaw n := by
  rw [←canonicalRadialMass_eq_stdGaussian,canonicalRadialMass,
    lintegral_withDensity_eq_lintegral_mul _
      (canonicalRadialDensity_continuous n 1).measurable.ennreal_ofReal hf]
  change (∫⁻ x, gaussianRadialWeight n ‖x‖ * f x)=_
  rw [polar_weighted_lintegral volume f hf (gaussianRadialWeight n) (by unfold gaussianRadialWeight; fun_prop)]
  rw [gaussianRadiusLaw,lintegral_withDensity_eq_lintegral_mul _ (by unfold gaussianRadialWeight; fun_prop)]
  · rfl
  · exact Measurable.lintegral_prod_right (hf.comp (measurable_fst.subtype_val.smul measurable_snd.subtype_val))

instance gaussianRadiusLaw_probability (n : ℕ) : IsProbabilityMeasure (gaussianRadiusLaw n) := by
  constructor
  have h := stdGaussian_polar_lintegral n (fun _ => 1) measurable_const
  simpa using h.symm



end SphericalPerceptronFreeEnergy
end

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


/-! # Gaussian and spherical forms of mean width -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace
section

section Coordinates
open SphericalPerceptronFreeEnergy


end Coordinates

open AffineBernstein
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "S" => sphere (0 : E) 1
local notation "σ₀" => Measure.toSphere (volume : Measure E)





/-- Translation adds a linear function to the support. Its Gaussian expectation vanishes. -/
theorem meanWidth_translate [DecidableEq E] (T : Finset E) (hT : T.Nonempty) (a : E) :
    meanWidth (T.image (· + a)) (hT.image _) = meanWidth T hT := by
  have heq (u : E) : support (T.image (· + a)) (hT.image _) u =
      support T hT u + ⟪u, a⟫ := by
    simp only [support, Finset.sup'_image, Function.comp_apply, inner_add_right,
      Finset.sup'_add]
  have hlin : (∫ u, ⟪u, a⟫ ∂stdGaussian E) = 0 := by
    simpa only [innerSL_apply_apply, real_inner_comm a] using
      integral_strongDual_stdGaussian (innerSL ℝ a)
  simp only [meanWidth, heq, integral_add (integrable_support T hT)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const a), hlin, add_zero]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Embedding the sites linearly and isometrically preserves their mean width,
including when the ambient dimension increases. -/
theorem meanWidth_linearIsometry [DecidableEq F] (i : E →ₗᵢ[ℝ] F)
    (T : Finset E) (hT : T.Nonempty) :
    meanWidth (T.image i) (hT.image _) = meanWidth T hT := by
  let p := ContinuousLinearMap.adjoint i.toContinuousLinearMap
  have hmap : (stdGaussian F).map p = stdGaussian E := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply, integral_map p.continuous.aemeasurable (by fun_prop)]
    simp only [p, ContinuousLinearMap.adjoint_inner_left]
    change charFun (stdGaussian F) (i t) = charFun (stdGaussian E) t
    simp [charFun_stdGaussian]
  have heq (u : F) : support (T.image i) (hT.image _) u = support T hT (p u) := by
    simp only [support, Finset.sup'_image, Function.comp_apply, p,
      ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
  have h := integral_map p.continuous.aemeasurable
    (f := support T hT) (μ := stdGaussian F) (by
      rw [hmap]
      exact (integrable_support T hT).aestronglyMeasurable)
  rw [hmap] at h
  simp only [meanWidth, heq, h]

/-- The support-integral mean width is invariant under affine isometric embeddings. -/
theorem meanWidth_affineIsometry [DecidableEq F] (i : E →ᵃⁱ[ℝ] F)
    (T : Finset E) (hT : T.Nonempty) :
    meanWidth (T.image i) (hT.image _) = meanWidth T hT := by
  have heq : T.image i = (T.image i.linearIsometry).image (· + i 0) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    simpa using i.map_vadd (0 : E) x
  rw [show meanWidth (T.image i) (hT.image _) =
      meanWidth ((T.image i.linearIsometry).image (· + i 0)) ((hT.image _).image _) by simp only [← heq],
    meanWidth_translate _ (hT.image _) _, meanWidth_linearIsometry i.linearIsometry T hT]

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


/-! # The flat diagonal law on an arbitrary convex Euclidean patch -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set
open scoped Classical RealInnerProductSpace
noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- On every convex Euclidean patch satisfying the diagonal price laws, the
price of a nonempty finite configuration equals its normalized Gaussian mean width. -/
theorem flatDiagonalLaw {C : Set E} {δ : Finset E → ℝ} (H : DiagonalPriceLawsOn C δ)
    (hC : Convex ℝ C) (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) :
    δ S = meanWidth S hS := by
  let K := convexHull ℝ (S : Set E)
  have hSK : (S : Set E) ⊆ K := subset_convexHull ℝ (S : Set E)
  have hKC : K ⊆ C := convexHull_min hSC hC
  obtain ⟨i, hrange, hint⟩ := exists_centered_affinePatch (convex_convexHull ℝ (S : Set E))
    (hS.to_set.mono hSK)
  let P := S.preimage i i.injective.injOn
  have himage : P.image i = S := by
    rw [Finset.image_preimage]
    exact Finset.filter_eq_self.mpr fun _ hx ↦ hrange (hSK hx)
  have h0K : (0 : (affineSpan ℝ K).direction) ∈ i ⁻¹' K := interior_subset hint
  have hup : (↑(insert 0 P) : Set (affineSpan ℝ K).direction) ⊆ i ⁻¹' C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hKC h0K
    · exact hSC (Finset.mem_preimage.mp hx)
  have hh := centeredFlatDiagonalLaw (H.comp_affineIsometry i) (hC.affine_preimage i.toAffineMap)
    (interior_mono (Set.preimage_mono hKC) hint) (insert 0 P) (Finset.mem_insert_self _ _) hup
  have hi : (insert 0 P).image i = insert (i 0) S := by rw [Finset.image_insert, himage]
  have hprice := H.jointlyConvex.price_insert_of_mem_convexHull hC
    (fun _ _ _ h _ ↦ H.monotone h) S hS hSC h0K
  calc
    δ S = δ ((insert 0 P).image i) := by rw [hi, hprice]
    _ = meanWidth (insert 0 P) (Finset.insert_nonempty _ _) := hh
    _ = meanWidth ((insert 0 P).image i) ((Finset.insert_nonempty _ _).image _) :=
      (meanWidth_affineIsometry i _ (Finset.insert_nonempty _ _)).symm
    _ = meanWidth S hS := by
      have hmem : (({i 0} : Finset E) : Set E) ⊆ K := by
        simp only [Finset.coe_singleton, Set.singleton_subset_iff]
        exact h0K
      simpa only [hi, Finset.union_singleton] using meanWidth_union_of_subset_convexHull hS hmem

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


/-! # The flat diagonal law for spectral placement prices

Synchronized geodesic convexity is the geometric input. Monotonicity,
intersecting submodularity, and the triangle semiperimeter upper bound follow
from the evaluations of the concrete tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open HyperbolicObstruction Set
open scoped Classical

section

theorem IntersectingSubmodular.image_of_monotone {A B : Type*} {δ : Finset B → ℝ}
    (h : IntersectingSubmodular δ) (hmono : Monotone δ) (f : A → B) :
    IntersectingSubmodular (fun S : Finset A ↦ δ (S.image f)) := by
  intro S T hST
  have hsub := Finset.image_inter_subset f S T
  have hi := h (A := S.image f) (B := T.image f) ((hST.image f).mono hsub)
  dsimp only
  rw [Finset.image_union]
  exact (add_le_add_right (hmono hsub) _).trans hi

namespace SpectralPlacementPrices

open SiteTensor

variable {K : Type*} {X : Type} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)
  (hX : CATZero X)

/-- Joint price convexity for the binary common diagonal along geodesics.
This is the specialization of the cited joint convexity theorem to a placed
diagonal tensor. -/
def JointlyConvexDiagonal : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (p q : I → X) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
    P.price (Raw.diagonal I K (Fin 2)) (fun i ↦ CATZero.segment hX (p i) (q i) t) ≤
      (1-t) * P.price (Raw.diagonal I K (Fin 2)) p + t * P.price (Raw.diagonal I K (Fin 2)) q

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Euclidean convex combinations in the patch follow the unique geodesics.
The price of their binary diagonal is therefore jointly convex. -/
theorem jointlyConvexPriceOn_chart (hjoint : P.JointlyConvexDiagonal hX) {C : Set E}
    (hc : Convex ℝ C) {e : E → X} (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y) :
    JointlyConvexPriceOn C (fun S ↦ P.diagonal (S.image e)) := by
  intro T hT hTC a b ha hb hab
  let : Nonempty T := hT.to_subtype
  have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hba : 1-b = a := by linarith
  have hcomb (p : T) : CATZero.segment hX (e p.val.1) (e p.val.2) b = e (a • p.val.1 + b • p.val.2) := by
    obtain ⟨hx,hy⟩ := hTC _ p.property
    rw [← hba, ← AffineMap.lineMap_apply_module]
    have hz := hc.lineMap_mem hx hy ht
    symm
    apply CATZero.eq_segment_of_dist hX ht
    · rw [he _ hx _ hz, he _ hx _ hy, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hb]
    · rw [he _ hz _ hy, he _ hx _ hy, dist_comm (AffineMap.lineMap _ _ _), dist_right_lineMap,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have h := hjoint (I := T) (fun p ↦ e p.val.1) (fun p ↦ e p.val.2) b ht
  simp only [hcomb, P.price_binaryDiagonal_eq, hba] at h
  have him (f : E × E → E) :
      Finset.univ.image (fun p : T ↦ e (f p.val)) = (T.image f).image e := by
    ext x
    simp
  simpa only [him (fun p ↦ a • p.1 + b • p.2), him Prod.fst, him Prod.snd] using h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


/-- The flat diagonal law for a genuine spectral price over any field, given
synchronized geodesic convexity of its placed binary diagonal. -/
theorem flatDiagonalLaw_chart (hjoint : P.JointlyConvexDiagonal hX)
    {C : Set E} (hc : Convex ℝ C) {e : E → X}
    (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) :
    P.diagonal (S.image e) = meanWidth S hS := by
  apply flatDiagonalLaw (C := C) (δ := fun T ↦ P.diagonal (T.image e)) _ hc S hS hSC
  exact ⟨fun _ _ h ↦ P.diagonal_mono (Finset.image_subset_image h),
    P.intersectingSubmodular.image_of_monotone P.diagonal_mono e,
    P.jointlyConvexPriceOn_chart hX hjoint hc he,
    fun a ha b hb ↦ by simpa [he a ha b hb] using P.diagonal_pair (e a) (e b),
    fun a ha b hb c hc ↦ by
      simpa [he a ha b hb, he b hb c hc, he c hc a ha] using
        P.diagonal_triangle_le_half_perimeter (e a) (e b) (e c)⟩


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


/-! # From normalized finite relocation to synchronized diagonal convexity

All three placements of a binary diagonal and all wires measuring the
individual motions are evaluated by one common normalized spectral point.
The finite alphabet may list the same metric site more than once.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open HyperbolicObstruction Set
open scoped Classical

section

/-- The synchronized diagonal case of finite many-index relocation. -/
def SiteTensor.RawDiagonalJointConvexity (K : Type*) [Field K] : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} J K → _ → Prop))
    (c : ℝ), 0 < c → ∀ (r : ℕ) [NeZero r] (a z b : Fin r → J) (t : ℝ),
    t ∈ Icc (0 : ℝ) 1 →
    (∀ i, SiteTensor.rawWireDistance φ c (z i) (a i) = t * SiteTensor.rawWireDistance φ c (a i) (b i)) →
    (∀ i, SiteTensor.rawWireDistance φ c (z i) (b i) = (1-t) * SiteTensor.rawWireDistance φ c (a i) (b i)) →
    SiteTensor.rawLogPrice φ c ((SiteTensor.Raw.diagonal (Fin r) K (Fin 2)).group z) ≤
      (1-t) * SiteTensor.rawLogPrice φ c ((SiteTensor.Raw.diagonal (Fin r) K (Fin 2)).group a) +
      t * SiteTensor.rawLogPrice φ c ((SiteTensor.Raw.diagonal (Fin r) K (Fin 2)).group b)

namespace SpectralPlacementPrices

open SiteTensor

variable {K : Type*} {X : Type} [Field K] [MetricSpace X]

/-- A common fraction of the endpoint distance at every mark gives the
synchronized bound. No ambient geodesic selection is needed. -/
theorem price_binaryDiagonal_le_of_fraction (P : SpectralPlacementPrices K X)
    (hraw : RawDiagonalJointConvexity K) {I : Type} [Fintype I] [Nonempty I] (p m q : I → X)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : ∀ i, dist (m i) (p i) = t * dist (p i) (q i))
    (hq : ∀ i, dist (m i) (q i) = (1-t) * dist (p i) (q i)) :
    P.price (Raw.diagonal I K (Fin 2)) m ≤
      (1-t) * P.price (Raw.diagonal I K (Fin 2)) p + t * P.price (Raw.diagonal I K (Fin 2)) q := by
  let r := Fintype.card I
  let : NeZero r := ⟨Fintype.card_ne_zero⟩
  let e : Fin r ≃ I := (Fintype.equivFin I).symm
  let points (v : Fin r × Fin 3) := ![p (e v.1), m (e v.1), q (e v.1)] v.2
  let atLabel (k : Fin 3) (j : Fin r) : Fin r × Fin 3 := (j, k)
  let T := Raw.diagonal (Fin r) K (Fin 2)
  have hrelabel (v : I → X) : P.price T (v ∘ e) = P.price (Raw.diagonal I K (Fin 2)) v := by
    rw [P.price_binaryDiagonal_eq, P.price_binaryDiagonal_eq,
      ← Finset.image_image, Finset.image_univ_equiv]
  rw [← hrelabel m, ← hrelabel p, ← hrelabel q]
  change P.price T (points ∘ atLabel 1) ≤
    (1-t) * P.price T (points ∘ atLabel 0) + t * P.price T (points ∘ atLabel 2)
  rcases P.zero_or_common_group_price points with hzero | ⟨φ, c, hc, hprice⟩
  · simp only [hzero, mul_zero, add_zero, le_refl]
  · have hd (x y : Fin r × Fin 3) : rawWireDistance φ c x y = dist (points x) (points y) :=
      (hprice (Raw.diagonal (Fin 2) K (Fin 2)) ![x,y]).symm.trans (P.wire _)
    simp only [hprice]
    apply hraw φ c hc r (atLabel 0) (atLabel 1) (atLabel 2) t ht
    · intro i
      rw [hd, hd]
      change dist (m (e i)) (p (e i)) = t * dist (p (e i)) (q (e i))
      exact hp (e i)
    · intro i
      rw [hd, hd]
      exact hq (e i)

/-- Normalized finite-site relocation gives synchronized geodesic convexity
for a placed binary diagonal with any nonempty finite index set. -/
theorem jointlyConvexDiagonal_of_raw (P : SpectralPlacementPrices K X) (hX : CATZero X)
    (hraw : RawDiagonalJointConvexity K) : P.JointlyConvexDiagonal hX := by
  intro I _ _ p q t ht
  apply P.price_binaryDiagonal_le_of_fraction hraw p _ q t ht
  · intro i
    rw [dist_comm]
    exact CATZero.segment_left hX _ _ ht
  · exact fun i ↦ CATZero.segment_right hX _ _ ht

end SpectralPlacementPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # Joint convexity of placed binary diagonals

The coupled relocation bound for general tensors specializes to the common
binary label. Its synchronized coupling gives the geodesic price inequality.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor
open Relocation

variable {J : Type} [Fintype J] [Nonempty J] {K : Type*} [Field K] {r : ℕ}

/-- Binary diagonal placement prices are bounded by every coupling of the
prescribed interval parameters. -/
theorem binaryDiagonal_coupled_relocation
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 < c)
    (a z b : Fin r → J) (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    rawLogPrice φ c ((Raw.diagonal (Fin r) K (Fin 2)).group z) ≤ CubeTable.cost π
      (fun e ↦ rawLogPrice φ c ((Raw.diagonal (Fin r) K (Fin 2)).group (cornerAt a b e))) :=
  rawLogPrice_coupled_relocation φ c hc.le _ a z b t ht hza hzb π hπ

/-- Synchronized placement convexity of the binary diagonal, over every field. -/
theorem rawDiagonalJointConvexity (K : Type*) [Field K] : RawDiagonalJointConvexity K := by
  intro J _ _ φ c hc r _ a z b t ht hza hzb
  let T := Raw.diagonal (Fin r) K (Fin 2)
  let M : CubeTable r := fun e ↦ rawLogPrice φ c (T.group (cornerAt a b e))
  have h := CubeTable.synchronized_of_forall_couplings (M := M) ht
    (binaryDiagonal_coupled_relocation φ c hc a z b (fun _ ↦ t) (fun _ ↦ ht) hza hzb)
  have h0 : cornerAt a b (fun _ ↦ false) = a := rfl
  have h1 : cornerAt a b (fun _ ↦ true) = b := rfl
  simpa only [M, h0, h1, T] using h


end SiteTensor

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


/-!
# ZbChordTri (T1): tangent-cone prices do not exceed the prices of the sites (ModZt)

`zt_logPrices`: for spectral placement prices `H` on a CAT(0) space `X` and a base point `o`,
there are spectral placement prices `H'` on the completed tangent cone `T_o X` such that
`H'.diagonal (log '' S) ≤ H.diagonal S` for every finite family of sites.

`H'` is OAI's metric blowup (`SpectralPlacementPrices.blowup`) along our own pointed
approximation `zt_pointed_approx`. That approximation is OAI's `tangentCone_pointed_approx`
with one change: it uses exact ray representatives at represented points, so the image of
`log x` stays within `o(scale)` of the geodesic germ `[o, x](scale)`. The price bound then
follows from synchronized convexity toward the collapsed placement at `o`
(`price_binaryDiagonal_le_of_fraction`, proved for every field by
`rawDiagonalJointConvexity`) and the transport bound `diagonal_transport`.
-/

namespace APSPResearch
namespace Modular

open Filter Topology UniformSpace
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped Classical

section Approx
variable {X : Type*} [MetricSpace X] (h : CATZero X) (o : X)

/-- A ray representative of a cone point at precision `n`, exact on represented points. -/
noncomputable def ztRep (p : TangentCone h o) (n : ℕ) : TangentRay h o :=
  if hp : ∃ r : TangentRay h o, (r : TangentCone h o) = p then hp.choose
  else (Completion.denseRange_coe.exists_dist_lt p
    (show 0 < TangentCone.shrink n / 4 by have := TangentCone.shrink_pos n; positivity)).choose

theorem ztRep_dist (p : TangentCone h o) (n : ℕ) :
    dist p (ztRep h o p n : TangentCone h o) < TangentCone.shrink n / 4 := by
  unfold ztRep
  split_ifs with hp
  · rw [hp.choose_spec, dist_self]; have := TangentCone.shrink_pos n; positivity
  · exact (Completion.denseRange_coe.exists_dist_lt p
      (show 0 < TangentCone.shrink n / 4 by have := TangentCone.shrink_pos n; positivity)).choose_spec

/-- At a represented point the representative does not depend on the precision. -/
theorem ztRep_log (x : X) (n : ℕ) :
    ztRep h o (TangentCone.log h o x) n =
      (⟨TangentRay.log h o x, rfl⟩ : ∃ r : TangentRay h o,
        (r : TangentCone h o) = TangentCone.log h o x).choose := by
  unfold ztRep
  rw [dif_pos ⟨TangentRay.log h o x, rfl⟩]

/-- A pointed approximation of the completed tangent cone that tracks geodesic germs. -/
theorem zt_pointed_approx :
    ∃ (scale : Finset (TangentCone h o) × ℕ → ℝ)
      (point : Finset (TangentCone h o) × ℕ → TangentCone h o → X),
      (∀ i, 0 < scale i) ∧ Tendsto scale atTop (𝓝[>] 0) ∧
      (∀ p q, Tendsto (fun i => dist (point i p) (point i q) / scale i) atTop
        (𝓝 (dist p q))) ∧
      ∀ x : X, Tendsto (fun i => dist (point i (TangentCone.log h o x))
        (CATZero.segment h o x (scale i)) / scale i) atTop (𝓝 0) := by
  classical
  let I := Finset (TangentCone h o) × ℕ
  have hx (i : I) : ∃ k : ℕ, i.2 ≤ k ∧ ∀ p ∈ i.1, ∀ q ∈ i.1,
      dist (TangentCone.approxDist h o (ztRep h o p i.2) (ztRep h o q i.2) k)
        (dist (ztRep h o p i.2) (ztRep h o q i.2)) < TangentCone.shrink i.2 / 2 := by
    have hev (p q : TangentCone h o) : ∀ᶠ k : ℕ in atTop,
        dist (TangentCone.approxDist h o (ztRep h o p i.2) (ztRep h o q i.2) k)
          (dist (ztRep h o p i.2) (ztRep h o q i.2)) < TangentCone.shrink i.2 / 2 :=
      (Metric.tendsto_nhds.mp (TangentCone.approxDist_tendsto h o _ _)) _
        (by have := TangentCone.shrink_pos i.2; positivity)
    exact ((eventually_ge_atTop i.2).and ((i.1.eventually_all).2
      (fun p _ => (i.1.eventually_all).2 (fun q _ => hev p q)))).exists
  choose k hk hdist using hx
  have hsnd : Tendsto (fun i : I => i.2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact (eventually_ge_atTop ((∅, n) : I)).mono fun _ hi => hi.2
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk hsnd
  refine ⟨fun i => TangentCone.shrink (k i),
    fun i p => TangentCone.atScale h o (TangentCone.shrink (k i)) (ztRep h o p i.2),
    fun i => TangentCone.shrink_pos _, TangentCone.shrink_tendsto.comp hkt, ?_, ?_⟩
  · intro p q
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hsmall := ((tendsto_nhds_of_tendsto_nhdsWithin TangentCone.shrink_tendsto).comp
      hsnd).eventually (gt_mem_nhds hε)
    filter_upwards [eventually_ge_atTop (({p, q}, 0) : I), hsmall] with i hi he
    have hp : p ∈ i.1 := hi.1 (by simp)
    have hq : q ∈ i.1 := hi.1 (by simp)
    have h1 := hdist i p hp q hq
    have hnear := dist_dist_dist_le p q (ztRep h o p i.2 : TangentCone h o)
      (ztRep h o q i.2 : TangentCone h o)
    rw [Completion.dist_eq] at hnear
    have hrp := ztRep_dist h o p i.2
    have hrq := ztRep_dist h o q i.2
    change dist (TangentCone.approxDist h o (ztRep h o p i.2) (ztRep h o q i.2) (k i))
      (dist p q) < ε
    have h2 : dist (dist (ztRep h o p i.2) (ztRep h o q i.2)) (dist p q) <
        TangentCone.shrink i.2 / 2 := by
      rw [dist_comm]; linarith
    calc _ ≤ _ := dist_triangle _ (dist (ztRep h o p i.2) (ztRep h o q i.2)) _
      _ < TangentCone.shrink i.2 / 2 + TangentCone.shrink i.2 / 2 := add_lt_add h1 h2
      _ = TangentCone.shrink i.2 := by ring
      _ < ε := he
  · intro x
    set R := (⟨TangentRay.log h o x, rfl⟩ : ∃ r : TangentRay h o,
        (r : TangentCone h o) = TangentCone.log h o x).choose with hR
    have hRs : (R : TangentCone h o) = TangentCone.log h o x :=
      (⟨TangentRay.log h o x, rfl⟩ : ∃ r : TangentRay h o,
        (r : TangentCone h o) = TangentCone.log h o x).choose_spec
    have hlim := (TangentCone.approxDist_tendsto h o R (TangentRay.log h o x)).comp hkt
    have h0 : dist R (TangentRay.log h o x) = 0 := by
      rw [← Completion.dist_eq, hRs]; exact dist_self _
    rw [h0] at hlim
    refine hlim.congr fun i => ?_
    simp only [Function.comp_apply, TangentCone.approxDist, ztRep_log]
    congr 2
    simp [TangentCone.atScale, TangentRay.log]

end Approx

section Prices

/-- **T1. Tangent prices.** The blown-up prices on the completed tangent cone do not exceed
the prices of the sites under `log`. -/
theorem zt_logPrices {K : Type*} [Field K] {X : Type} [MetricSpace X]
    (H : SpectralPlacementPrices K X) (hX : CATZero X) (o : X) :
    ∃ H' : SpectralPlacementPrices K (TangentCone hX o),
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → X),
        H'.diagonal (Finset.univ.image fun a => TangentCone.log hX o (x a)) ≤
          H.diagonal (Finset.univ.image x) := by
  obtain ⟨s, f, hs, hs0, hd, hlog⟩ := zt_pointed_approx hX o
  let u := Ultrafilter.of (atTop : Filter (Finset (TangentCone hX o) × ℕ))
  have hu : (u : Filter (Finset (TangentCone hX o) × ℕ)) ≤ atTop := Ultrafilter.of_le atTop
  have hd' : ∀ p q, Tendsto (fun i => dist (f i p) (f i q) / s i) (u : Filter _)
      (𝓝 (dist p q)) := fun p q => (hd p q).mono_left hu
  refine ⟨H.blowup u s hs f (TangentCone.vertex hX o) hd', ?_⟩
  intro ι _ _ x
  set D := SiteTensor.Raw.diagonal ι K (Fin 2)
  rw [← SpectralPlacementPrices.price_binaryDiagonal_eq,
    ← SpectralPlacementPrices.price_binaryDiagonal_eq]
  have hlim := SpectralPlacementPrices.tendsto_blowupFamily_price (fun _ => H) u s hs f
    (TangentCone.vertex hX o) hd' D (fun a => TangentCone.log hX o (x a))
  have hg : Tendsto (fun i => H.price D x + ∑ a, dist (f i (TangentCone.log hX o (x a)))
      (CATZero.segment hX o (x a) (s i)) / s i) (u : Filter _) (𝓝 (H.price D x + 0)) := by
    apply tendsto_const_nhds.add
    rw [show (0 : ℝ) = ∑ _a : ι, (0 : ℝ) by simp]
    exact tendsto_finset_sum _ fun a _ => (hlog (x a)).mono_left hu
  rw [add_zero] at hg
  refine le_of_tendsto_of_tendsto hlim hg ?_
  have hev : ∀ᶠ i in (atTop : Filter (Finset (TangentCone hX o) × ℕ)), s i ≤ 1 :=
    (tendsto_nhds_of_tendsto_nhdsWithin hs0).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hu hev] with i hi
  have hsi := hs i
  set seg := fun a => CATZero.segment hX o (x a) (s i)
  have hst : s i ∈ Set.Icc (0 : ℝ) 1 := ⟨hsi.le, hi⟩
  -- synchronized convexity toward the collapsed placement
  have hconv := SpectralPlacementPrices.price_binaryDiagonal_le_of_fraction H
    (SiteTensor.rawDiagonalJointConvexity K) (fun _ => o) seg x (s i) hst
    (fun a => by
      simp only [seg]; rw [dist_comm]; exact CATZero.segment_left hX o (x a) hst)
    (fun a => CATZero.segment_right hX o (x a) hst)
  rw [H.collapsed, mul_zero, zero_add] at hconv
  -- transport from the germs to the approximating points
  have htr := H.diagonal_transport (fun a => f i (TangentCone.log hX o (x a))) seg
  rw [← H.price_binaryDiagonal_eq, ← H.price_binaryDiagonal_eq, Real.dist_eq] at htr
  have htr' := (le_abs_self _).trans htr
  change H.price D (fun a => f i (TangentCone.log hX o (x a))) / s i ≤ _
  rw [div_le_iff₀ hsi, add_mul, Finset.sum_mul]
  have hsum : ∑ a, dist (f i (TangentCone.log hX o (x a))) (seg a) / s i * s i =
      ∑ a, dist (f i (TangentCone.log hX o (x a))) (seg a) :=
    Finset.sum_congr rfl fun a _ => div_mul_cancel₀ _ hsi.ne'
  rw [hsum]
  linarith

end Prices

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
# ZbChordTri (T3–T4): the flat half-plane of an axis and its parallel vector (ModZt)

Let `T` be a Euclidean cone structure on a CAT(0) space `W`, `c, d` opposite (`T.Opposite`)
and `x` in their parallel set (`T.Parallel c d x`, i.e. supplementary angles). Then OAI's exact
translation identities (`pairing_translates_same/opposite`) make the map
`(σ, r) ↦ translate_{c or d}(|σ|, r·x)` an isometry from a convex region of `ℂ` (the half-plane
spanned by the Gram data of `c, x`) onto its image (`zt_chart_dist`). This is the gluing of the
two flat sectors (T3).

On that chart OAI's flat diagonal law (`flatDiagonalLaw_chart`) holds for every spectral
placement price, because synchronized convexity holds for every field
(`rawDiagonalJointConvexity`). With `meanWidth_triangle` this gives (T4):

`zt_flat_triangle`: `H.diagonal {α·c, β·d, x}` equals the half-perimeter of that triangle.
-/

namespace APSPResearch
namespace Modular

open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped Classical

section Chart
variable {W : Type*} [MetricSpace W] (T : ConeData W) (hW : CATZero W)

/-- Points of the half-plane spanned by the axis `c, d` and the parallel vector `x`. -/
noncomputable def ztHP (c d x : W) (σ r : ℝ) : W :=
  if 0 ≤ σ then T.translate hW c σ (T.scale r x) else T.translate hW d (-σ) (T.scale r x)

variable {T hW}

theorem zt_pairing_HP {c d x : W} (hop : T.Opposite c d) (hx : T.Parallel c d x)
    {σ r σ' r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    T.pairing (ztHP T hW c d x σ r) (ztHP T hW c d x σ' r') =
      r * r' * T.normSq x + (σ * r' + σ' * r) * T.pairing c x + σ * σ' * T.normSq c := by
  have hpx : ∀ {s : ℝ}, 0 ≤ s → T.Parallel c d (T.scale s x) :=
    fun hs => T.parallel_scale hx hs
  have hxx : T.pairing (T.scale r x) (T.scale r' x) = r * r' * T.normSq x := by
    rw [T.pairing_scale hr hr', T.pairing_self]
  have hcx : ∀ {s : ℝ}, 0 ≤ s → T.pairing c (T.scale s x) = s * T.pairing c x :=
    fun hs => T.pairing_scale_right hs _ _
  have hdx' : T.pairing d x = -T.pairing c x := by unfold ConeData.Parallel at hx; linarith
  have hdx : ∀ {s : ℝ}, 0 ≤ s → T.pairing d (T.scale s x) = -(s * T.pairing c x) :=
    fun hs => by rw [T.pairing_scale_right hs, hdx']; ring
  have hop' := ConeData.Opposite.symm T hop
  have hnd : T.normSq d = T.normSq c := hop.1.symm
  unfold ztHP
  rcases le_or_gt 0 σ with hs | hs <;> rcases le_or_gt 0 σ' with hs' | hs'
  · rw [if_pos hs, if_pos hs', T.pairing_translates_same hW hop (hpx hr) (hpx hr') hs hs', hxx, hcx hr, hcx hr']
    ring
  · rw [if_pos hs, if_neg (not_le.mpr hs'),
      T.pairing_translates_opposite hW hop (hpx hr) (hpx hr') hs (by linarith), hxx,
      hcx hr, hcx hr']
    ring
  · rw [if_neg (not_le.mpr hs), if_pos hs',
      T.pairing_comm, T.pairing_translates_opposite hW hop (hpx hr') (hpx hr) hs'
      (by linarith), T.pairing_scale hr' hr, T.pairing_self, hcx hr, hcx hr']
    ring
  · rw [if_neg (not_le.mpr hs), if_neg (not_le.mpr hs'),
      T.pairing_translates_same hW hop' ((hpx hr).symm T) ((hpx hr').symm T)
      (by linarith) (by linarith), hxx, hdx hr, hdx hr', hnd]
    ring

theorem zt_dist_HP {c d x : W} (hop : T.Opposite c d) (hx : T.Parallel c d x)
    {σ r σ' r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    dist (ztHP T hW c d x σ r) (ztHP T hW c d x σ' r') ^ 2 =
      (r - r') ^ 2 * T.normSq x + 2 * (σ - σ') * (r - r') * T.pairing c x +
        (σ - σ') ^ 2 * T.normSq c := by
  rw [T.dist_sq, ← T.pairing_self, ← T.pairing_self, zt_pairing_HP hop hx hr hr',
    zt_pairing_HP hop hx hr hr, zt_pairing_HP hop hx hr' hr']
  ring

/-- Cauchy–Schwarz in a cone (the triangle inequality through the vertex). -/
theorem zt_pairing_sq_le (x y : W) : T.pairing x y ^ 2 ≤ T.normSq x * T.normSq y := by
  have h1 := dist_triangle x T.vertex y
  have h2 := abs_dist_sub_le x y T.vertex
  have hx := dist_nonneg (x := T.vertex) (y := x)
  have hy := dist_nonneg (x := T.vertex) (y := y)
  rw [dist_comm x T.vertex] at h1 h2
  rw [dist_comm y T.vertex] at h2
  have h2' := abs_le.mp h2
  unfold ConeData.pairing ConeData.normSq
  set a := dist T.vertex x
  set b := dist T.vertex y
  set e := dist x y
  have he := dist_nonneg (x := x) (y := y)
  have hlo : (a - b) ^ 2 ≤ e ^ 2 := by nlinarith
  have hhi : e ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  nlinarith [mul_nonneg hx hy]

end Chart

/-! ## The Euclidean model in `ℂ` -/

/-- The model of `σ·c + r·x` for Gram data `(nc, π, nx)`. -/
noncomputable def ztL (nc p nx σ r : ℝ) : ℂ :=
  ⟨σ * Real.sqrt nc + r * (p / Real.sqrt nc),
    r * Real.sqrt (nx - (p / Real.sqrt nc) ^ 2)⟩

theorem ztL_sub (nc p nx σ r σ' r' : ℝ) :
    ztL nc p nx σ r - ztL nc p nx σ' r' = ztL nc p nx (σ - σ') (r - r') := by
  apply Complex.ext <;> simp [ztL] <;> ring

theorem ztL_comb (nc p nx σ r σ' r' a b : ℝ) :
    a • ztL nc p nx σ r + b • ztL nc p nx σ' r' = ztL nc p nx (a * σ + b * σ') (a * r + b * r') := by
  apply Complex.ext <;> simp [ztL] <;> ring

theorem ztL_norm_sq {nc p nx : ℝ} (hc : 0 ≤ nc) (hx : 0 ≤ nx) (hcs : p ^ 2 ≤ nc * nx)
    (a b : ℝ) : ‖ztL nc p nx a b‖ ^ 2 = b ^ 2 * nx + 2 * a * b * p + a ^ 2 * nc := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [ztL]
  rcases eq_or_lt_of_le hc with h0 | hpos
  · subst h0
    have hp : p = 0 := by nlinarith [sq_nonneg p]
    subst hp
    simp only [Real.sqrt_zero, div_zero, mul_zero, add_zero, zero_add, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    rw [show b * Real.sqrt nx * (b * Real.sqrt nx) = b ^ 2 * (Real.sqrt nx) ^ 2 by ring,
      Real.sq_sqrt hx]
  · have hs := Real.sqrt_pos.mpr hpos
    have hss := Real.sq_sqrt hpos.le
    have hq : (p / Real.sqrt nc) ^ 2 ≤ nx := by
      rw [div_pow, hss, div_le_iff₀ hpos]; linarith
    have hr := Real.sq_sqrt (sub_nonneg.mpr hq)
    have hm : Real.sqrt nc * (p / Real.sqrt nc) = p := by field_simp
    have e1 : (a * Real.sqrt nc + b * (p / Real.sqrt nc)) *
        (a * Real.sqrt nc + b * (p / Real.sqrt nc)) =
        a ^ 2 * (Real.sqrt nc) ^ 2 + 2 * a * b * (Real.sqrt nc * (p / Real.sqrt nc)) +
          b ^ 2 * (p / Real.sqrt nc) ^ 2 := by ring
    have e2 : b * Real.sqrt (nx - (p / Real.sqrt nc) ^ 2) *
        (b * Real.sqrt (nx - (p / Real.sqrt nc) ^ 2)) =
        b ^ 2 * (Real.sqrt (nx - (p / Real.sqrt nc) ^ 2)) ^ 2 := by ring
    rw [e1, e2, hr, hss, hm]
    ring

section Flat
variable {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}

/-- **T3. Gluing.** The half-plane chart: an isometry from a convex subset of `ℂ`. -/
theorem zt_chart {c d x : W} (hop : T.Opposite c d) (hx : T.Parallel c d x) :
    ∃ (C : Set ℂ) (e : ℂ → W), Convex ℝ C ∧
      (∀ u ∈ C, ∀ v ∈ C, dist (e u) (e v) = dist u v) ∧
      ∀ σ r, 0 ≤ r → ztL (T.normSq c) (T.pairing c x) (T.normSq x) σ r ∈ C ∧
        e (ztL (T.normSq c) (T.pairing c x) (T.normSq x) σ r) = ztHP T hW c d x σ r := by
  set nc := T.normSq c
  set p := T.pairing c x
  set nx := T.normSq x
  have hcs : p ^ 2 ≤ nc * nx := zt_pairing_sq_le c x
  have hnc : 0 ≤ nc := T.normSq_nonneg c
  have hnx : 0 ≤ nx := T.normSq_nonneg x
  let C : Set ℂ := {u | ∃ σ r, 0 ≤ r ∧ ztL nc p nx σ r = u}
  let e : ℂ → W := fun u => if hu : ∃ σ r, 0 ≤ r ∧ ztL nc p nx σ r = u then
    ztHP T hW c d x hu.choose hu.choose_spec.choose else T.vertex
  -- both distances are the same quadratic form
  have key : ∀ σ r σ' r', 0 ≤ r → 0 ≤ r' →
      dist (ztHP T hW c d x σ r) (ztHP T hW c d x σ' r') =
        dist (ztL nc p nx σ r) (ztL nc p nx σ' r') := by
    intro σ r σ' r' hr hr'
    have h1 := zt_dist_HP (T := T) (hW := hW) hop hx (σ := σ) (σ' := σ') hr hr'
    have h2 := ztL_norm_sq hnc hnx hcs (σ - σ') (r - r')
    rw [← ztL_sub, ← dist_eq_norm] at h2
    have : dist (ztHP T hW c d x σ r) (ztHP T hW c d x σ' r') ^ 2 =
        dist (ztL nc p nx σ r) (ztL nc p nx σ' r') ^ 2 := by rw [h1, h2]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg (by norm_num)).mp this
  have he : ∀ σ r, 0 ≤ r → e (ztL nc p nx σ r) = ztHP T hW c d x σ r := by
    intro σ r hr
    have hu : ∃ σ' r', 0 ≤ r' ∧ ztL nc p nx σ' r' = ztL nc p nx σ r := ⟨σ, r, hr, rfl⟩
    simp only [e, dif_pos hu]
    apply dist_eq_zero.mp
    rw [key _ _ _ _ hu.choose_spec.choose_spec.1 hr, hu.choose_spec.choose_spec.2, dist_self]
  refine ⟨C, e, ?_, ?_, fun σ r hr => ⟨⟨σ, r, hr, rfl⟩, he σ r hr⟩⟩
  · rintro u ⟨σ, r, hr, rfl⟩ v ⟨σ', r', hr', rfl⟩ a b ha hb _
    exact ⟨a * σ + b * σ', a * r + b * r', by positivity, (ztL_comb ..).symm⟩
  · rintro u ⟨σ, r, hr, rfl⟩ v ⟨σ', r', hr', rfl⟩
    rw [he σ r hr, he σ' r' hr', key _ _ _ _ hr hr']

theorem zt_HP_axis_pos {c d x : W} {α : ℝ} (hα : 0 ≤ α) :
    ztHP T hW c d x α 0 = T.scale α c := by
  simp only [ztHP, if_pos hα, ConeData.translate, T.scale_zero]
  rw [T.add_comm, T.add_vertex]

theorem zt_HP_axis_neg {c d x : W} {β : ℝ} (hβ : 0 ≤ β) :
    ztHP T hW c d x (-β) 0 = T.scale β d := by
  rcases eq_or_lt_of_le hβ with h0 | hpos
  · subst h0
    rw [neg_zero, zt_HP_axis_pos le_rfl, T.scale_zero, T.scale_zero]
  · simp only [ztHP, if_neg (show ¬ (0 ≤ -β) by linarith), ConeData.translate, T.scale_zero,
      neg_neg]
    rw [T.add_comm, T.add_vertex]

theorem zt_HP_x {c d x : W} : ztHP T hW c d x 0 1 = x := by
  simp only [ztHP, if_pos le_rfl, ConeData.translate, T.scale_one, T.scale_zero]
  exact T.add_vertex hW x

/-- **T4. Flat law on the half-plane.** For every spectral placement price on `W`, the
triangle `α·c, β·d, x` has price equal to its half-perimeter. -/
theorem zt_flat_triangle (hW : CATZero W) {K : Type*} [Field K] (H : SpectralPlacementPrices K W)
    {c d x : W} (hop : T.Opposite c d) (hx : T.Parallel c d x) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    H.diagonal {T.scale α c, T.scale β d, x} =
      (dist (T.scale α c) (T.scale β d) + dist (T.scale β d) x + dist x (T.scale α c)) / 2 := by
  obtain ⟨C, e, hC, hiso, hmem⟩ := zt_chart (T := T) (hW := hW) hop hx
  set L := ztL (T.normSq c) (T.pairing c x) (T.normSq x)
  obtain ⟨h1, e1⟩ := hmem α 0 le_rfl
  obtain ⟨h2, e2⟩ := hmem (-β) 0 le_rfl
  obtain ⟨h3, e3⟩ := hmem 0 1 zero_le_one
  rw [zt_HP_axis_pos hα] at e1
  rw [zt_HP_axis_neg hβ] at e2
  rw [zt_HP_x] at e3
  have hjoint : H.JointlyConvexDiagonal hW :=
    H.jointlyConvexDiagonal_of_raw hW (SiteTensor.rawDiagonalJointConvexity K)
  have hS : ({L α 0, L (-β) 0, L 0 1} : Finset ℂ).Nonempty := Finset.insert_nonempty _ _
  have hSC : (({L α 0, L (-β) 0, L 0 1} : Finset ℂ) : Set ℂ) ⊆ C := by
    intro u hu
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hlaw := H.flatDiagonalLaw_chart hW hjoint hC hiso _ hS hSC
  rw [meanWidth_triangle] at hlaw
  have himg : ({L α 0, L (-β) 0, L 0 1} : Finset ℂ).image e =
      {T.scale α c, T.scale β d, x} := by
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, e1, e2, e3]
  rw [himg] at hlaw
  rw [hlaw, ← hiso _ h1 _ h2, ← hiso _ h2 _ h3, ← hiso _ h3 _ h1, e1, e2, e3]

end Flat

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
# ZbChordTri: the flat chord triangle (ModZt)

The route differs slightly from Liu's text. No hull invariance (`h{O,A,B,C} = 1`) and no
barycenter property of `O` is used. The bound `h₀{v₀,v₁,v₂} ≤ h{A,B,C} = 1` follows from
synchronized convexity toward the collapsed placement at `O` alone.

* **T1** (ModZtLog, `zt_logPrices`). The blowup prices on `T_o X` satisfy
  `H'.diagonal (log '' S) ≤ H.diagonal S`. It is applied twice: `X → T_O X`, then
  `T_O X → T_P(T_O X)`.
* **T2** (ModZtPar, `zt_parallel_bound`). At a differentiability point of
  `μ ↦ d(v_k, [vᵢ,vⱼ](μ))²`, the tangent triangle at `P` satisfies the reverse CN inequality.
  Hence `log v_k` lies in the parallel set of the opposite pair `log vᵢ, log vⱼ`.
* **T3/T4** (ModZtFlat, `zt_flat_triangle`). The OAI translation identities give an isometric
  half-plane chart, and OAI's flat diagonal law on it gives price = half-perimeter.
* **T5** (here, `zt_tri_all`). The function `μ ↦ d(v_k, [vᵢ,vⱼ](μ))²` is Lipschitz, so by
  Rademacher it is differentiable on a dense set. A compactness limit finishes the argument.
-/

namespace APSPResearch
namespace Modular

open Filter Topology MeasureTheory
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped Classical

theorem zt_image_fin3 {α : Type*} (g : Fin 3 → α) :
    Finset.univ.image g = {g 0, g 1, g 2} := by
  ext b
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

section Generic
variable {Y : Type} [MetricSpace Y] (hY : CATZero Y)

/-- The chord triangle at a differentiability point (T1–T4). -/
theorem zt_tri_diff (H1 : SpectralPlacementPrices ℂ Y) (vi vj vk : Y)
    (hp : H1.diagonal {vi, vj, vk} ≤ 1) {l f' : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : HasDerivAt (fun μ => dist vk (CATZero.segment hY vi vj μ) ^ 2) f' l) :
    ∃ p q : ℝ, 0 ≤ p ∧ p ≤ dist vi vk ∧ 0 ≤ q ∧ q ≤ dist vj vk ∧ p + q + dist vi vj ≤ 2 ∧
      (1 - l) * dist (CATZero.segment hY vi vj l) vi ^ 2 +
          l * dist (CATZero.segment hY vi vj l) vj ^ 2 +
          dist (CATZero.segment hY vi vj l) vk ^ 2 ≤ (1 - l) * p ^ 2 + l * q ^ 2 := by
  have hl : l ∈ Set.Icc (0 : ℝ) 1 := ⟨hl0.le, hl1.le⟩
  have h1l : 0 ≤ 1 - l := by linarith
  have hub := zt_parallel_bound hY vi vj vk hl0 hl1 hf
  set P := CATZero.segment hY vi vj l with hPdef
  obtain ⟨H2, hH2⟩ := zt_logPrices H1 hY P
  have hW := TangentCone.catZero hY P
  set T := TangentCone.coneData hY P
  set D := dist vi vj
  have hPi : dist P vi = l * D := by rw [dist_comm]; exact CATZero.segment_left hY vi vj hl
  have hPj : dist P vj = (1 - l) * D := CATZero.segment_right hY vi vj hl
  have hni : T.normSq (TangentCone.log hY P vi) = (l * D) ^ 2 := by
    rw [TangentCone.normSq_log, hPi]
  have hnj : T.normSq (TangentCone.log hY P vj) = ((1 - l) * D) ^ 2 := by
    rw [TangentCone.normSq_log, hPj]
  have hnk : T.normSq (TangentCone.log hY P vk) = dist P vk ^ 2 := TangentCone.normSq_log hY P vk
  have hij : dist (TangentCone.log hY P vi) (TangentCone.log hY P vj) = D := by
    have e := TangentCone.log_dist_on_segment hY vi vj (v := l) (s := 0) (u := 1) hl
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [(CATZero.segment_spec hY vi vj).1, (CATZero.segment_spec hY vi vj).2.1] at e
    exact e
  set li := TangentCone.log hY P vi
  set lj := TangentCone.log hY P vj
  set lk := TangentCone.log hY P vk
  set p := dist li lk
  set q := dist lj lk
  have hpi : T.pairing li lk = ((l * D) ^ 2 + dist P vk ^ 2 - p ^ 2) / 2 := by
    unfold ConeData.pairing; rw [hni, hnk]
  have hpj : T.pairing lj lk = (((1 - l) * D) ^ 2 + dist P vk ^ 2 - q ^ 2) / 2 := by
    unfold ConeData.pairing; rw [hnj, hnk]
  have hpij : T.pairing li lj = -(l * (1 - l) * D ^ 2) := by
    unfold ConeData.pairing; rw [hni, hnj, hij]; ring
  set c := T.scale (1 - l) li
  set d := T.scale l lj
  have hop : T.Opposite c d := by
    constructor
    · rw [T.normSq_scale h1l, T.normSq_scale hl0.le, hni, hnj]; ring
    · rw [T.pairing_scale h1l hl0.le, hpij, T.normSq_scale h1l, hni]; ring
  have hlo := T.opposite_pairing hW hop lk
  rw [T.pairing_scale_left h1l, T.pairing_scale_left hl0.le, hpi, hpj] at hlo
  have hpar : T.Parallel c d lk := by
    unfold ConeData.Parallel
    rw [T.pairing_scale_left h1l, T.pairing_scale_left hl0.le, hpi, hpj]
    nlinarith
  have hflat := zt_flat_triangle hW H2 hop hpar (α := 1 / (1 - l)) (β := 1 / l)
    (by positivity) (by positivity)
  have hα : T.scale (1 / (1 - l)) c = li := by
    rw [T.scale_mul (by positivity) h1l, show 1 / (1 - l) * (1 - l) = 1 by
      field_simp [show (1 - l) ≠ 0 by linarith], T.scale_one]
  have hβ : T.scale (1 / l) d = lj := by
    rw [T.scale_mul (by positivity) hl0.le, show 1 / l * l = 1 by field_simp, T.scale_one]
  rw [hα, hβ, hij, dist_comm lk li] at hflat
  have hH := hH2 ![vi, vj, vk]
  rw [zt_image_fin3, zt_image_fin3] at hH
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hH
  have hper : (D + q + p) / 2 ≤ 1 := by rw [← hflat]; exact hH.trans hp
  refine ⟨p, q, dist_nonneg, TangentCone.dist_log_le hY P vi vk, dist_nonneg,
    TangentCone.dist_log_le hY P vj vk, by linarith, ?_⟩
  rw [hPi, hPj]
  nlinarith

/-- **T5. The limit.** The chord triangle at every interior weight. -/
theorem zt_tri_all (H1 : SpectralPlacementPrices ℂ Y) (vi vj vk : Y)
    (hp : H1.diagonal {vi, vj, vk} ≤ 1) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    ∃ p q : ℝ, 0 ≤ p ∧ p ≤ dist vi vk ∧ 0 ≤ q ∧ q ≤ dist vj vk ∧ p + q + dist vi vj ≤ 2 ∧
      (1 - l) * dist (CATZero.segment hY vi vj l) vi ^ 2 +
          l * dist (CATZero.segment hY vi vj l) vj ^ 2 +
          dist (CATZero.segment hY vi vj l) vk ^ 2 ≤ (1 - l) * p ^ 2 + l * q ^ 2 := by
  set seg := CATZero.segment hY vi vj with hseg
  set D := dist vi vj
  have hsd : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ ν ∈ Set.Icc (0 : ℝ) 1,
      dist (seg μ) (seg ν) = |μ - ν| * D := (CATZero.segment_spec hY vi vj).2.2
  -- the clamped squared distance is Lipschitz
  let pr : ℝ → ℝ := fun μ => (Set.projIcc (0 : ℝ) 1 zero_le_one μ : ℝ)
  have hpr : ∀ μ, pr μ ∈ Set.Icc (0 : ℝ) 1 := fun μ => (Set.projIcc (0 : ℝ) 1 zero_le_one μ).2
  set R := dist vk vi + D
  let g : ℝ → ℝ := fun μ => dist vk (seg (pr μ)) ^ 2
  have hbd : ∀ μ, dist vk (seg (pr μ)) ≤ R := by
    intro μ
    have h0 := hsd (pr μ) (hpr μ) 0 ⟨le_rfl, zero_le_one⟩
    have h00 : seg 0 = vi := (CATZero.segment_spec hY vi vj).1
    rw [h00] at h0
    have ht := dist_triangle vk vi (seg (pr μ))
    have : |pr μ - 0| * D ≤ D := by
      rw [sub_zero, abs_of_nonneg (hpr μ).1]
      exact mul_le_of_le_one_left dist_nonneg (hpr μ).2
    rw [dist_comm vi] at ht
    simp only [R]; linarith
  have hlip : LipschitzWith (2 * R * D).toNNReal g := by
    apply LipschitzWith.of_dist_le'
    intro μ ν
    have hd := hsd (pr μ) (hpr μ) (pr ν) (hpr ν)
    have hp' := Set.abs_projIcc_sub_projIcc (a := (0 : ℝ)) (b := 1) (c := μ) (d := ν)
      zero_le_one
    have h1 := abs_dist_sub_le vk vk (seg (pr μ)) |>.trans_eq rfl
    have htri := abs_dist_sub_le (seg (pr μ)) (seg (pr ν)) vk
    rw [dist_comm (seg (pr μ)) vk, dist_comm (seg (pr ν)) vk, hd] at htri
    rw [Real.dist_eq, Real.dist_eq]
    simp only [g]
    have hb1 := hbd μ
    have hb2 := hbd ν
    have hD := dist_nonneg (x := vi) (y := vj)
    rw [sq_sub_sq, abs_mul]
    have hsum : |dist vk (seg (pr μ)) + dist vk (seg (pr ν))| ≤ 2 * R := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have hdiff : |dist vk (seg (pr μ)) - dist vk (seg (pr ν))| ≤ D * |μ - ν| := by
      calc _ ≤ |pr μ - pr ν| * D := htri
        _ ≤ |μ - ν| * D := mul_le_mul_of_nonneg_right hp' hD
        _ = D * |μ - ν| := mul_comm _ _
    calc _ ≤ (2 * R) * (D * |μ - ν|) :=
          mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
      _ = 2 * R * D * |μ - ν| := by ring
  have hae := hlip.ae_differentiableAt (μ := (volume : Measure ℝ))
  -- differentiability points accumulate at `l`
  have hpt : ∀ n : ℕ, ∃ μ, 0 < μ ∧ μ < 1 ∧ |μ - l| < 1 / (n + 1) ∧
      DifferentiableAt ℝ g μ := by
    intro n
    set δ := min (1 / ((n : ℝ) + 1)) (min l (1 - l))
    have hδ : 0 < δ := lt_min (by positivity) (lt_min hl0 (by linarith))
    have hvol : (volume : Measure ℝ) (Set.Ioo (l - δ) (l + δ)) ≠ 0 := by
      rw [Real.volume_Ioo]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
    obtain ⟨μ, hμ, hdμ⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
      (ae_restrict_of_ae hae)
    have h1 : δ ≤ 1 / ((n : ℝ) + 1) := min_le_left _ _
    have h2 : δ ≤ l := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : δ ≤ 1 - l := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨μ, by linarith [hμ.1], by linarith [hμ.2], ?_, hdμ⟩
    rw [abs_lt]; constructor <;> linarith [hμ.1, hμ.2]
  choose μ hμ0 hμ1 hμl hμd using hpt
  have hfd : ∀ n, HasDerivAt (fun ν => dist vk (seg ν) ^ 2) (deriv g (μ n)) (μ n) := by
    intro n
    apply (hμd n).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (hμ0 n) (hμ1 n)] with ν hν
    simp only [g, pr, Set.projIcc_of_mem zero_le_one ⟨hν.1.le, hν.2.le⟩]
  have hpq := fun n => zt_tri_diff hY H1 vi vj vk hp (hμ0 n) (hμ1 n) (hfd n)
  choose p q hp0 hp1 hq0 hq1 hpq2 hineq using hpq
  -- compactness of the polygon
  set Kp : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ z.1 ≤ dist vi vk ∧ 0 ≤ z.2 ∧ z.2 ≤ dist vj vk ∧
    z.1 + z.2 + D ≤ 2}
  have hKc : IsCompact Kp := by
    apply (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (dist vi vk, dist vj vk))).of_isClosed_subset
    · simp only [Kp, Set.setOf_and]
      refine (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const))))
    · rintro z ⟨h1, h2, h3, h4, _⟩
      exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
  obtain ⟨a, haK, φ, hφ, hlim⟩ := hKc.tendsto_subseq (x := fun n => (p n, q n))
    (fun n => ⟨hp0 n, hp1 n, hq0 n, hq1 n, hpq2 n⟩)
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := haK
  refine ⟨a.1, a.2, ha1, ha2, ha3, ha4, ha5, ?_⟩
  have hμt : Tendsto μ atTop (𝓝 l) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    calc |μ n - l| < 1 / (n + 1) := hμl n
      _ ≤ 1 / (N + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hn 1
      _ < ε := hN
  have hμφ := hμt.comp hφ.tendsto_atTop
  have hsegt : Tendsto (fun n => seg (μ (φ n))) atTop (𝓝 (seg l)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have : Tendsto (fun n => |μ (φ n) - l| * D) atTop (𝓝 (|l - l| * D)) :=
      ((continuous_abs.tendsto _).comp (hμφ.sub_const l)).mul_const D
    rw [sub_self, abs_zero, zero_mul] at this
    refine this.congr fun n => ?_
    exact (hsd _ ⟨(hμ0 _).le, (hμ1 _).le⟩ l ⟨hl0.le, hl1.le⟩).symm
  have hL : Tendsto (fun n => (1 - μ (φ n)) * dist (seg (μ (φ n))) vi ^ 2 +
      μ (φ n) * dist (seg (μ (φ n))) vj ^ 2 + dist (seg (μ (φ n))) vk ^ 2) atTop
      (𝓝 ((1 - l) * dist (seg l) vi ^ 2 + l * dist (seg l) vj ^ 2 + dist (seg l) vk ^ 2)) := by
    refine ((tendsto_const_nhds.sub hμφ).mul ((hsegt.dist tendsto_const_nhds).pow 2)).add
      (hμφ.mul ((hsegt.dist tendsto_const_nhds).pow 2)) |>.add
      ((hsegt.dist tendsto_const_nhds).pow 2)
  have hp1' : Tendsto (fun n => p (φ n)) atTop (𝓝 a.1) :=
    (continuous_fst.tendsto _).comp hlim
  have hq1' : Tendsto (fun n => q (φ n)) atTop (𝓝 a.2) :=
    (continuous_snd.tendsto _).comp hlim
  have hRt : Tendsto (fun n => (1 - μ (φ n)) * p (φ n) ^ 2 + μ (φ n) * q (φ n) ^ 2) atTop
      (𝓝 ((1 - l) * a.1 ^ 2 + l * a.2 ^ 2)) :=
    ((tendsto_const_nhds.sub hμφ).mul (hp1'.pow 2)).add (hμφ.mul (hq1'.pow 2))
  exact le_of_tendsto_of_tendsto' hL hRt fun n => hineq (φ n)

end Generic

/-! ## The Zhou placement -/

section Zhou
variable {f : FiniteTensorClass ℂ →+* ℝ} (Z : ZhouPlacement f)

theorem zt_sites_eq (i j : Fin 3) (hij : i ≠ j) :
    ({zbSites Z i, zbSites Z j, zbSites Z (zbThird i j)} : Finset Z.X) = {Z.A, Z.B, Z.C} := by
  fin_cases i <;> fin_cases j <;> simp [zbSites, zbThird] at hij ⊢ <;>
    ext w <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

theorem zt_coneSides (O : Z.X) (i j : Fin 3) (hij : i ≠ j) :
    zbConeSides Z O j = dist (zbLog Z O i) (zbLog Z O (zbThird i j)) ∧
      zbConeSides Z O i = dist (zbLog Z O j) (zbLog Z O (zbThird i j)) ∧
      zbConeSides Z O (zbThird i j) = dist (zbLog Z O i) (zbLog Z O j) := by
  fin_cases i <;> fin_cases j <;> simp [zbConeSides, zbThird] at hij ⊢ <;>
    (try exact dist_comm _ _) <;> refine ⟨?_, ?_⟩ <;> first | exact dist_comm _ _ | refine ⟨?_, ?_⟩ <;> exact dist_comm _ _

end Zhou

/-- **R2c-G3b. The flat chord triangle (B.1), proved.** -/
theorem zbChordTri_done : ZbChordTri := by
  intro f Z m hm hsum O hO i j hij wi wj hwi hwj
  have hX := zb_catZero Z.X
  obtain ⟨H1, hH1⟩ := zt_logPrices Z.Q (zb_catZero Z.X) O
  set k := zbThird i j
  have hp : H1.diagonal {zbLog Z O i, zbLog Z O j, zbLog Z O k} ≤ 1 := by
    have h := hH1 ![zbSites Z i, zbSites Z j, zbSites Z k]
    rw [zt_image_fin3, zt_image_fin3] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    refine h.trans (le_of_eq ?_)
    rw [zt_sites_eq Z i j hij, ← Z.hQ]
    exact Z.axioms.norm
  have hW : 0 < wi + wj := by linarith
  set l := wj / (wi + wj) with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := by rw [hl, div_lt_one hW]; linarith
  obtain ⟨p, q, hp0, hp1, hq0, hq1, hpq, hineq⟩ :=
    zt_tri_all (TangentCone.catZero (zb_catZero Z.X) O) H1 _ _ _ hp hl0 hl1
  obtain ⟨sj, si, sk⟩ := zt_coneSides Z O i j hij
  refine ⟨p, q, hp0, sj ▸ hp1, hq0, si ▸ hq1, sk ▸ hpq, ?_⟩
  show _ ≤ _
  have e1 : (wi + wj) * (1 - l) = wi := by rw [hl]; field_simp; ring
  have e2 : (wi + wj) * l = wj := by rw [hl]; field_simp
  set P := CATZero.segment (TangentCone.catZero (zb_catZero Z.X) O) (zbLog Z O i)
    (zbLog Z O j) l
  calc wi * dist P (zbLog Z O i) ^ 2 + wj * dist P (zbLog Z O j) ^ 2 +
        (wi + wj) * dist P (zbLog Z O k) ^ 2
      = (wi + wj) * ((1 - l) * dist P (zbLog Z O i) ^ 2 + l * dist P (zbLog Z O j) ^ 2 +
          dist P (zbLog Z O k) ^ 2) := by
        rw [show wi * dist P (zbLog Z O i) ^ 2 + wj * dist P (zbLog Z O j) ^ 2 +
            (wi + wj) * dist P (zbLog Z O k) ^ 2 =
            ((wi + wj) * (1 - l)) * dist P (zbLog Z O i) ^ 2 +
              ((wi + wj) * l) * dist P (zbLog Z O j) ^ 2 +
              (wi + wj) * dist P (zbLog Z O k) ^ 2 by rw [e1, e2]]
        ring
    _ ≤ (wi + wj) * ((1 - l) * p ^ 2 + l * q ^ 2) := mul_le_mul_of_nonneg_left hineq hW.le
    _ = ((wi + wj) * (1 - l)) * p ^ 2 + ((wi + wj) * l) * q ^ 2 := by ring
    _ = wi * p ^ 2 + wj * q ^ 2 := by rw [e1, e2]

/-- **`modSharePrice_le`, proved.** -/
theorem modSharePrice_le_done : stub_pi% @modSharePrice_le.stmt :=
  modSharePrice_le_of_tri zbChordTri_done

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
# Contact-Geometry Price Bound — Second Barycenter & IVT Core (ModSrContactGeom)

* **§1 (Comparison form & loss identities):**
  - `sr_sum_loss_eq`: `∑ Lᵢ = V(m) - ∑ mᵢ rᵢ²`.
  - `sr_zeroSum_radSq`: zero-sum radius-squared identity
    `q · r² = qᵀ U m + ∑ qᵢ yᵢ² - 2 ∑ βᵢ(q) (Lᵢ / Bᵢ)`.
  - `sr_secondBary_Pq`: identity (1a) `P_q = U(q, δ) - ∑ βᵢ(q) (Yᵢ - Y'ᵢ)`.
  - `sr_secondBary_sumK_eq`, `sr_secondBary_sumK_le`: identity `∑ Kᵢ - ∑ ξᵢ Lᵢ = P_m`
    (when `P_n = |p₀|²`) and inequality (1b) `∑ Kᵢ ≤ ∑ ξᵢ Lᵢ` (when `P_m ≤ 0`).

* **§2 (Barycenter continuity, radial stationarity, and IVT horizontal zero):**
  - `sr_radial_stationarity`: radial first variation `P_n = |p₀|²` in a Euclidean cone.
  - `sr_barycenter_dist_sq_le`, `sr_barycenter_continuousOn`: stability and continuity of the
    unique weighted barycenter in a CAT(0) space.
  - `sr_PH_endpoint_bounds`, `sr_ivt_horizontal`, `sr_z_lower_bound`: endpoint bounds at
    `v₋, v₊`, IVT zero `P_H(v*) = 0`, and lower bound `z = P_P / |p₀| ≥ √(R - (A C + b₋ C₁)/u)`.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology
open OAI OAI.HyperbolicObstruction

/-! ## §1. Comparison form, losses, and zero-sum radius-squared identity -/

section LossIdentities

/-- `βᵢ(u) = (1/2) ∑ uⱼ/tⱼ - uᵢ/tᵢ`. -/
noncomputable def srBeta (t u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (u 0 / t 0 + u 1 / t 1 + u 2 / t 2) / 2 - u i / t i

theorem srBeta_add_pair (t u : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (ht : t k ≠ 0) :
    t k * (srBeta t u i + srBeta t u j) = u k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [ne_eq, not_true_eq_false] at hij hik hjk <;>
    (simp only [srBeta, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at ht ⊢; field_simp; ring)


theorem srBeta_sub (t u v : Fin 3 → ℝ) (i : Fin 3) :
    srBeta t (fun j => u j - v j) i = srBeta t u i - srBeta t v i := by
  unfold srBeta; ring

/-- `yᵢ² = G / (4 tᵢ²) = e tⱼ t_k / (4 tᵢ)` where `G = e t₀ t₁ t₂`. -/
noncomputable def srYSq (t : Fin 3 → ℝ) (e : ℝ) (i : Fin 3) : ℝ :=
  e * t 0 * t 1 * t 2 / (4 * t i ^ 2)

/-- Off-diagonal entry `U_{ij} = s_k² - e t_k (2 - s_k)² / (tᵢ tⱼ)` (0 on diagonal). -/
noncomputable def srUEntry (s t : Fin 3 → ℝ) (e : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then 0
  else
    let k := zbThird i j
    s k ^ 2 - e * t k * (2 - s k) ^ 2 / (t i * t j)

/-- Bilinear form `U(a, b) = -aᵀ U b / 2`. -/
noncomputable def srUForm (s t : Fin 3 → ℝ) (e : ℝ) (a b : Fin 3 → ℝ) : ℝ :=
  -(∑ i : Fin 3, ∑ j : Fin 3, a i * srUEntry s t e i j * b j) / 2

theorem srUEntry_symm (s t : Fin 3 → ℝ) (e : ℝ) (i j : Fin 3) :
    srUEntry s t e i j = srUEntry s t e j i := by
  by_cases h : i = j
  · subst h; rfl
  · unfold srUEntry
    rw [ite_eq_right_iff.mpr (fun heq => absurd heq h),
      ite_eq_right_iff.mpr (fun heq => absurd heq (Ne.symm h)), zbThird_comm]
    ring

theorem srUForm_symm (s t : Fin 3 → ℝ) (e : ℝ) (a b : Fin 3 → ℝ) :
    srUForm s t e a b = srUForm s t e b a := by
  unfold srUForm
  congr 1; congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [srUEntry_symm]; ring

theorem srUForm_add_right (s t : Fin 3 → ℝ) (e : ℝ) (a b c : Fin 3 → ℝ) :
    srUForm s t e a (fun i => b i + c i) = srUForm s t e a b + srUForm s t e a c := by
  unfold srUForm
  have : ∀ i j, a i * srUEntry s t e i j * (b j + c j) =
      a i * srUEntry s t e i j * b j + a i * srUEntry s t e i j * c j := fun i j => by ring
  simp_rw [this, Finset.sum_add_distrib]; ring

theorem srUForm_smul_right (s t : Fin 3 → ℝ) (e : ℝ) (a b : Fin 3 → ℝ) (c : ℝ) :
    srUForm s t e a (fun i => c * b i) = c * srUForm s t e a b := by
  unfold srUForm
  have : ∀ i j, a i * srUEntry s t e i j * (c * b j) =
      c * (a i * srUEntry s t e i j * b j) := fun i j => by ring
  simp_rw [this, ← Finset.mul_sum]; ring

theorem srUForm_add_left (s t : Fin 3 → ℝ) (e : ℝ) (a b c : Fin 3 → ℝ) :
    srUForm s t e (fun i => a i + b i) c = srUForm s t e a c + srUForm s t e b c := by
  rw [srUForm_symm, srUForm_add_right, srUForm_symm s t e c a, srUForm_symm s t e c b]

theorem srUForm_smul_left (s t : Fin 3 → ℝ) (e : ℝ) (a b : Fin 3 → ℝ) (c : ℝ) :
    srUForm s t e (fun i => c * a i) b = c * srUForm s t e a b := by
  rw [srUForm_symm, srUForm_smul_right, srUForm_symm]

/-- `V(m) = mᵀ U m / 2 + ∑ mᵢ yᵢ²`. -/
noncomputable def srV (s t : Fin 3 → ℝ) (e : ℝ) (m : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, m i * srUEntry s t e i j * m j) / 2 +
    ∑ i : Fin 3, m i * srYSq t e i

theorem srV_eq_zbVt (s t : Fin 3 → ℝ) (e : ℝ) (m : Fin 3 → ℝ)
    (he : e = s 0 + s 1 + s 2 - 2)
    (ht0 : t 0 = 2 * s 0 - e) (ht1 : t 1 = 2 * s 1 - e) (ht2 : t 2 = 2 * s 2 - e)
    (hpt0 : t 0 ≠ 0) (hpt1 : t 1 ≠ 0) (hpt2 : t 2 ≠ 0)
    (hm : m 0 + m 1 + m 2 = 1) :
    srV s t e m = zbVt (s 0) (s 1) (s 2) (m 0) (m 1) (m 2) (t 0) (t 1) (t 2) e := by
  unfold srV zbVt srUEntry srYSq
  simp only [Fin.sum_univ_three, ↓reduceIte, Fin.isValue]
  have hne : ∀ (a b : Fin 3), a ≠ b → (if a = b then (0 : ℝ) else
      s (zbThird a b) ^ 2 - e * t (zbThird a b) * (2 - s (zbThird a b)) ^ 2 / (t a * t b)) =
      s (zbThird a b) ^ 2 - e * t (zbThird a b) * (2 - s (zbThird a b)) ^ 2 / (t a * t b) :=
    fun a b h => ite_eq_right_iff.mpr fun heq => absurd heq h
  simp only [hne 0 1 (by decide), hne 0 2 (by decide), hne 1 0 (by decide), hne 1 2 (by decide),
    hne 2 0 (by decide), hne 2 1 (by decide)]
  have a01 : zbThird 0 1 = 2 := rfl
  have a02 : zbThird 0 2 = 1 := rfl
  have a10 : zbThird 1 0 = 2 := rfl
  have a12 : zbThird 1 2 = 0 := rfl
  have a20 : zbThird 2 0 = 1 := rfl
  have a21 : zbThird 2 1 = 0 := rfl
  rw [a01, a02, a10, a12, a20, a21]
  have hs0 : 2 - s 0 = (t 1 + t 2) / 2 := by linarith
  have hs1 : 2 - s 1 = (t 0 + t 2) / 2 := by linarith
  have hs2 : 2 - s 2 = (t 0 + t 1) / 2 := by linarith
  have hm0 : m 0 = 1 - m 1 - m 2 := by linarith
  rw [hs0, hs1, hs2, hm0]
  field_simp
  ring

/-- Divided loss `Y_k = L_k / B_k = tᵢ tⱼ B_k E_k + λ_k`. -/
noncomputable def srDivLoss (t m D E : Fin 3 → ℝ) (e : ℝ) (k : Fin 3) : ℝ :=
  let σ := zbSig (t 0) (t 1) (t 2) (E 0) (E 1) (E 2)
  match k with
  | 0 => t 1 * t 2 * srBeta t m 0 * E 0 + zbLam e (t 1) (t 2) (D 1) (D 2) (m 0) σ
  | 1 => t 0 * t 2 * srBeta t m 1 * E 1 + zbLam e (t 0) (t 2) (D 0) (D 2) (m 1) σ
  | 2 => t 0 * t 1 * srBeta t m 2 * E 2 + zbLam e (t 0) (t 1) (D 0) (D 1) (m 2) σ

/-- Loss `L_k = B_k · (L_k / B_k)`. -/
noncomputable def srLoss (t m D E : Fin 3 → ℝ) (e : ℝ) (k : Fin 3) : ℝ :=
  srBeta t m k * srDivLoss t m D E e k

/-- `∑ L_k = V(m) - ∑ mᵢ rᵢ²`. -/
theorem sr_sum_loss_eq (s t m r d : Fin 3 → ℝ) (e : ℝ)
    (he : e = s 0 + s 1 + s 2 - 2)
    (ht0 : t 0 = 2 * s 0 - e) (ht1 : t 1 = 2 * s 1 - e) (ht2 : t 2 = 2 * s 2 - e)
    (hpt0 : t 0 ≠ 0) (hpt1 : t 1 ≠ 0) (hpt2 : t 2 ≠ 0)
    (hm : m 0 + m 1 + m 2 = 1) :
    let D := zbD m r d
    let E := fun k => s k ^ 2 - d k ^ 2
    ∑ k : Fin 3, srLoss t m D E e k = srV s t e m - ∑ i : Fin 3, m i * r i ^ 2 := by
  intro D E
  rw [srV_eq_zbVt s t e m he ht0 ht1 ht2 hpt0 hpt1 hpt2 hm]
  have hR : ∑ i : Fin 3, m i * r i ^ 2 =
      zbR2 (s 0) (s 1) (s 2) (m 0) (m 1) (m 2) (D 0) (D 1) (D 2) (E 0) (E 1) (E 2) := by
    simp only [zbR2, D, E, zbD, Fin.sum_univ_three, zbG_self,
      zbG_ne r d (show (0 : Fin 3) ≠ 1 by decide), zbG_ne r d (show (0 : Fin 3) ≠ 2 by decide),
      zbG_ne r d (show (1 : Fin 3) ≠ 0 by decide), zbG_ne r d (show (1 : Fin 3) ≠ 2 by decide),
      zbG_ne r d (show (2 : Fin 3) ≠ 0 by decide), zbG_ne r d (show (2 : Fin 3) ≠ 1 by decide)]
    have a01 : zbThird 0 1 = 2 := rfl
    have a02 : zbThird 0 2 = 1 := rfl
    have a10 : zbThird 1 0 = 2 := rfl
    have a12 : zbThird 1 2 = 0 := rfl
    have a20 : zbThird 2 0 = 1 := rfl
    have a21 : zbThird 2 1 = 0 := rfl
    rw [a01, a02, a10, a12, a20, a21]
    have hm0 : m 0 = 1 - m 1 - m 2 := by linarith
    rw [hm0]; ring
  rw [hR]
  simp only [Fin.sum_univ_three, srLoss, srDivLoss, srBeta, zbVt, zbR2, zbLam, zbSig]
  field_simp
  ring

theorem sr_zeroSum_radSq (s t m r d q : Fin 3 → ℝ) (e : ℝ)
    (he : e = s 0 + s 1 + s 2 - 2)
    (ht0 : t 0 = 2 * s 0 - e) (ht1 : t 1 = 2 * s 1 - e) (ht2 : t 2 = 2 * s 2 - e)
    (hpt0 : t 0 ≠ 0) (hpt1 : t 1 ≠ 0) (hpt2 : t 2 ≠ 0)
    (hm : m 0 + m 1 + m 2 = 1) (hq : q 0 + q 1 + q 2 = 0) :
    let D := zbD m r d
    let E := fun k => s k ^ 2 - d k ^ 2
    ∑ i : Fin 3, q i * r i ^ 2 =
      (∑ i : Fin 3, ∑ j : Fin 3, q i * srUEntry s t e i j * m j) +
        (∑ i : Fin 3, q i * srYSq t e i) -
        2 * ∑ k : Fin 3, srBeta t q k * srDivLoss t m D E e k := by
  intro D E
  have hD0 : D 0 = -(m 0 * r 0 ^ 2 + m 1 * ((r 0 ^ 2 + r 1 ^ 2 - (s 2 ^ 2 - E 2)) / 2) +
      m 2 * ((r 0 ^ 2 + r 2 ^ 2 - (s 1 ^ 2 - E 1)) / 2)) := by
    simp only [D, E, zbD, Fin.sum_univ_three, zbG_self,
      zbG_ne r d (show (0 : Fin 3) ≠ 1 by decide), zbG_ne r d (show (0 : Fin 3) ≠ 2 by decide)]
    have a01 : zbThird 0 1 = 2 := rfl
    have a02 : zbThird 0 2 = 1 := rfl
    rw [a01, a02]; ring
  have hD1 : D 1 = -(m 0 * ((r 1 ^ 2 + r 0 ^ 2 - (s 2 ^ 2 - E 2)) / 2) + m 1 * r 1 ^ 2 +
      m 2 * ((r 1 ^ 2 + r 2 ^ 2 - (s 0 ^ 2 - E 0)) / 2)) := by
    simp only [D, E, zbD, Fin.sum_univ_three, zbG_self,
      zbG_ne r d (show (1 : Fin 3) ≠ 0 by decide), zbG_ne r d (show (1 : Fin 3) ≠ 2 by decide)]
    have a10 : zbThird 1 0 = 2 := rfl
    have a12 : zbThird 1 2 = 0 := rfl
    rw [a10, a12]; ring
  have hD2 : D 2 = -(m 0 * ((r 2 ^ 2 + r 0 ^ 2 - (s 1 ^ 2 - E 1)) / 2) +
      m 1 * ((r 2 ^ 2 + r 1 ^ 2 - (s 0 ^ 2 - E 0)) / 2) + m 2 * r 2 ^ 2) := by
    simp only [D, E, zbD, Fin.sum_univ_three, zbG_self,
      zbG_ne r d (show (2 : Fin 3) ≠ 0 by decide), zbG_ne r d (show (2 : Fin 3) ≠ 1 by decide)]
    have a20 : zbThird 2 0 = 1 := rfl
    have a21 : zbThird 2 1 = 0 := rfl
    rw [a20, a21]; ring
  simp only [Fin.sum_univ_three, srUEntry, srYSq, srDivLoss, srBeta, zbLam, zbSig, ↓reduceIte,
    Fin.isValue]
  have hne : ∀ (a b : Fin 3), a ≠ b → (if a = b then (0 : ℝ) else
      s (zbThird a b) ^ 2 - e * t (zbThird a b) * (2 - s (zbThird a b)) ^ 2 / (t a * t b)) =
      s (zbThird a b) ^ 2 - e * t (zbThird a b) * (2 - s (zbThird a b)) ^ 2 / (t a * t b) :=
    fun a b h => ite_eq_right_iff.mpr fun heq => absurd heq h
  simp only [hne 0 1 (by decide), hne 0 2 (by decide), hne 1 0 (by decide), hne 1 2 (by decide),
    hne 2 0 (by decide), hne 2 1 (by decide)]
  have a01 : zbThird 0 1 = 2 := rfl
  have a02 : zbThird 0 2 = 1 := rfl
  have a10 : zbThird 1 0 = 2 := rfl
  have a12 : zbThird 1 2 = 0 := rfl
  have a20 : zbThird 2 0 = 1 := rfl
  have a21 : zbThird 2 1 = 0 := rfl
  rw [a01, a02, a10, a12, a20, a21, hD0, hD1, hD2]
  have hs0 : 2 - s 0 = (t 1 + t 2) / 2 := by linarith
  have hs1 : 2 - s 1 = (t 0 + t 2) / 2 := by linarith
  have hs2 : 2 - s 2 = (t 0 + t 1) / 2 := by linarith
  have hm0 : m 0 = 1 - m 1 - m 2 := by linarith
  have hq0 : q 0 = -q 1 - q 2 := by linarith
  rw [hs0, hs1, hs2, hm0, hq0]
  field_simp
  ring

theorem sr_secondBary_Pq (s t m n r r' d d' q : Fin 3 → ℝ) (e : ℝ) (P : Fin 3 → ℝ) (normSqP0 : ℝ)
    (he : e = s 0 + s 1 + s 2 - 2)
    (ht0 : t 0 = 2 * s 0 - e) (ht1 : t 1 = 2 * s 1 - e) (ht2 : t 2 = 2 * s 2 - e)
    (hpt0 : t 0 ≠ 0) (hpt1 : t 1 ≠ 0) (hpt2 : t 2 ≠ 0)
    (hm : m 0 + m 1 + m 2 = 1) (hn : n 0 + n 1 + n 2 = 1) (hq : q 0 + q 1 + q 2 = 0)
    (hr' : ∀ i, r' i ^ 2 = r i ^ 2 - 2 * P i + normSqP0) :
    let δ := fun i => n i - m i
    let Y := srDivLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e
    let Y' := srDivLoss t n (zbD n r' d') (fun k => s k ^ 2 - d' k ^ 2) e
    ∑ i : Fin 3, q i * P i =
      srUForm s t e q δ - ∑ k : Fin 3, srBeta t q k * (Y k - Y' k) := by
  intro δ Y Y'
  have h1 := sr_zeroSum_radSq s t m r d q e he ht0 ht1 ht2 hpt0 hpt1 hpt2 hm hq
  have h2 := sr_zeroSum_radSq s t n r' d' q e he ht0 ht1 ht2 hpt0 hpt1 hpt2 hn hq
  have hdiff : ∑ i : Fin 3, q i * r i ^ 2 - ∑ i : Fin 3, q i * r' i ^ 2 =
      2 * ∑ i : Fin 3, q i * P i := by
    have : ∀ i, q i * r i ^ 2 - q i * r' i ^ 2 = 2 * (q i * P i) - q i * normSqP0 := by
      intro i; rw [hr' i]; ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hq' : ∑ i : Fin 3, q i = 0 := by simpa [Fin.sum_univ_three] using hq
    rw [hq', zero_mul, sub_zero]
  have hU : (∑ i : Fin 3, ∑ j : Fin 3, q i * srUEntry s t e i j * m j) -
      (∑ i : Fin 3, ∑ j : Fin 3, q i * srUEntry s t e i j * n j) =
      2 * srUForm s t e q δ := by
    unfold srUForm
    have : ∀ i j, q i * srUEntry s t e i j * m j - q i * srUEntry s t e i j * n j =
        -(q i * srUEntry s t e i j * δ j) := by intro i j; simp only [δ]; ring
    simp_rw [← Finset.sum_sub_distrib, this, Finset.sum_neg_distrib]
    ring
  have hB : ∑ k : Fin 3, srBeta t q k * Y k - ∑ k : Fin 3, srBeta t q k * Y' k =
      ∑ k : Fin 3, srBeta t q k * (Y k - Y' k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  dsimp only [Y, Y'] at hB ⊢
  linarith [h1, h2, hdiff, hU, hB]

theorem sr_secondBary_sumK_eq (s t m n r r' d d' : Fin 3 → ℝ) (e : ℝ) (P : Fin 3 → ℝ)
    (normSqP0 : ℝ)
    (he : e = s 0 + s 1 + s 2 - 2)
    (ht0 : t 0 = 2 * s 0 - e) (ht1 : t 1 = 2 * s 1 - e) (ht2 : t 2 = 2 * s 2 - e)
    (hpt0 : t 0 ≠ 0) (hpt1 : t 1 ≠ 0) (hpt2 : t 2 ≠ 0)
    (hm : m 0 + m 1 + m 2 = 1) (hn : n 0 + n 1 + n 2 = 1)
    (hr' : ∀ i, r' i ^ 2 = r i ^ 2 - 2 * P i + normSqP0)
    (hPn : ∑ i : Fin 3, n i * P i = normSqP0) :
    let Y := srDivLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e
    let Y' := srDivLoss t n (zbD n r' d') (fun k => s k ^ 2 - d' k ^ 2) e
    ∑ k : Fin 3, srBeta t m k * Y' k - ∑ k : Fin 3, srBeta t n k * Y k =
      ∑ i : Fin 3, m i * P i := by
  intro Y Y'
  set δ : Fin 3 → ℝ := fun i => n i - m i
  have hδ : δ 0 + δ 1 + δ 2 = 0 := by simp only [δ]; linarith
  have hLm := sr_sum_loss_eq s t m r d e he ht0 ht1 ht2 hpt0 hpt1 hpt2 hm
  have hLn := sr_sum_loss_eq s t n r' d' e he ht0 ht1 ht2 hpt0 hpt1 hpt2 hn
  have hPδ := sr_secondBary_Pq s t m n r r' d d' δ e P normSqP0 he ht0 ht1 ht2 hpt0 hpt1 hpt2
    hm hn hδ hr'
  have hδr := sr_zeroSum_radSq s t m r d δ e he ht0 ht1 ht2 hpt0 hpt1 hpt2 hm hδ
  have hVnVm : srV s t e n - srV s t e m =
      (∑ i : Fin 3, ∑ j : Fin 3, δ i * srUEntry s t e i j * m j) -
        srUForm s t e δ δ + ∑ i : Fin 3, δ i * srYSq t e i := by
    unfold srV srUForm
    have hsym : ∑ i : Fin 3, ∑ j : Fin 3, m i * srUEntry s t e i j * δ j =
        ∑ i : Fin 3, ∑ j : Fin 3, δ i * srUEntry s t e i j * m j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [srUEntry_symm]; ring
    have hsplit : ∀ i j, n i * srUEntry s t e i j * n j - m i * srUEntry s t e i j * m j =
        δ i * srUEntry s t e i j * m j + m i * srUEntry s t e i j * δ j +
          δ i * srUEntry s t e i j * δ j := by
      intro i j; simp only [δ]; ring
    have hlin : ∀ i, n i * srYSq t e i - m i * srYSq t e i = δ i * srYSq t e i := by
      intro i; simp only [δ]; ring
    have hsub1 : (∑ i : Fin 3, ∑ j : Fin 3, n i * srUEntry s t e i j * n j) -
        (∑ i : Fin 3, ∑ j : Fin 3, m i * srUEntry s t e i j * m j) =
        2 * (∑ i : Fin 3, ∑ j : Fin 3, δ i * srUEntry s t e i j * m j) +
          (∑ i : Fin 3, ∑ j : Fin 3, δ i * srUEntry s t e i j * δ j) := by
      simp_rw [← Finset.sum_sub_distrib, hsplit, Finset.sum_add_distrib]
      linarith
    have hsub2 : ∑ i : Fin 3, n i * srYSq t e i - ∑ i : Fin 3, m i * srYSq t e i =
        ∑ i : Fin 3, δ i * srYSq t e i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => hlin i
    linarith
  have hrDiff : ∑ i : Fin 3, n i * r' i ^ 2 - ∑ i : Fin 3, m i * r i ^ 2 =
      ∑ i : Fin 3, δ i * r i ^ 2 - normSqP0 := by
    have h1 : ∀ i, n i * r' i ^ 2 = n i * r i ^ 2 - 2 * (n i * P i) + n i * normSqP0 := by
      intro i; rw [hr' i]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hn' : ∑ i : Fin 3, n i = 1 := by simpa [Fin.sum_univ_three] using hn
    rw [hn', one_mul, hPn]
    have h2 : ∑ i : Fin 3, n i * r i ^ 2 - ∑ i : Fin 3, m i * r i ^ 2 =
        ∑ i : Fin 3, δ i * r i ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [δ]; ring
    linarith
  have hβδ : ∀ k, srBeta t δ k = srBeta t n k - srBeta t m k := fun k => srBeta_sub t n m k
  have hS1 : ∑ k : Fin 3, srBeta t δ k * Y k =
      ∑ k : Fin 3, srBeta t n k * Y k - ∑ k : Fin 3, srBeta t m k * Y k := by
    simp_rw [hβδ, sub_mul, Finset.sum_sub_distrib]
  have hS2 : ∑ k : Fin 3, srBeta t δ k * (Y k - Y' k) =
      (∑ k : Fin 3, srBeta t n k * Y k - ∑ k : Fin 3, srBeta t m k * Y k) -
        (∑ k : Fin 3, srBeta t n k * Y' k - ∑ k : Fin 3, srBeta t m k * Y' k) := by
    simp_rw [hβδ, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  have hPm : ∑ i : Fin 3, m i * P i = normSqP0 - ∑ i : Fin 3, δ i * P i := by
    have : ∑ i : Fin 3, δ i * P i = ∑ i : Fin 3, n i * P i - ∑ i : Fin 3, m i * P i := by
      simp only [δ, sub_mul, Finset.sum_sub_distrib]
    linarith
  have hLm' : ∑ k : Fin 3, srBeta t m k * Y k = srV s t e m - ∑ i : Fin 3, m i * r i ^ 2 := hLm
  have hLn' : ∑ k : Fin 3, srBeta t n k * Y' k = srV s t e n - ∑ i : Fin 3, n i * r' i ^ 2 := hLn
  dsimp only [Y, Y', δ] at hPδ hδr hS1 hS2 hPm hLm' hLn' ⊢
  linarith

/-- **Inequality (1b)**: `∑ Kᵢ ≤ ∑ ξᵢ Lᵢ` whenever `P_m ≤ 0`. -/
theorem sr_secondBary_sumK_le (s t m n r r' d d' : Fin 3 → ℝ) (e : ℝ) (P : Fin 3 → ℝ)
    (normSqP0 : ℝ)
    (he : e = s 0 + s 1 + s 2 - 2)
    (ht0 : t 0 = 2 * s 0 - e) (ht1 : t 1 = 2 * s 1 - e) (ht2 : t 2 = 2 * s 2 - e)
    (hpt0 : t 0 ≠ 0) (hpt1 : t 1 ≠ 0) (hpt2 : t 2 ≠ 0)
    (hm : m 0 + m 1 + m 2 = 1) (hn : n 0 + n 1 + n 2 = 1)
    (hr' : ∀ i, r' i ^ 2 = r i ^ 2 - 2 * P i + normSqP0)
    (hPn : ∑ i : Fin 3, n i * P i = normSqP0)
    (hPm : ∑ i : Fin 3, m i * P i ≤ 0) :
    let Y := srDivLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e
    let Y' := srDivLoss t n (zbD n r' d') (fun k => s k ^ 2 - d' k ^ 2) e
    ∑ k : Fin 3, srBeta t m k * Y' k ≤ ∑ k : Fin 3, srBeta t n k * Y k := by
  have := sr_secondBary_sumK_eq s t m n r r' d d' e P normSqP0 he ht0 ht1 ht2 hpt0 hpt1 hpt2
    hm hn hr' hPn
  linarith

end LossIdentities

/-! ## §2. Barycenter continuity, radial stationarity, and IVT horizontal zero -/

section BarycenterIVT

/-- **Radial stationarity** (`P_n = |p₀|²`): at a weighted barycenter `p₀` of points `vᵢ`
in a Euclidean cone `(Y, T)` with `∑ nᵢ = 1`, we have `∑ nᵢ ⟨vᵢ, p₀⟩ = |p₀|²`. -/
theorem sr_radial_stationarity {Y : Type*} [MetricSpace Y] (T : ConeData Y)
    {k : ℕ} (v : Fin k → Y) (n : Fin k → ℝ) (hn : ∑ i, n i = 1) (p0 : Y)
    (hmin : ∀ y : Y, ∑ i, n i * dist p0 (v i) ^ 2 ≤ ∑ i, n i * dist y (v i) ^ 2) :
    ∑ i, n i * T.pairing (v i) p0 = T.normSq p0 := by
  have hquad : ∀ s : ℝ, 0 ≤ s →
      ∑ i, n i * dist (T.scale s p0) (v i) ^ 2 =
        s ^ 2 * T.normSq p0 - 2 * s * (∑ i, n i * T.pairing (v i) p0) +
          ∑ i, n i * T.normSq (v i) := by
    intro s hs
    have h1 : ∀ i, dist (T.scale s p0) (v i) ^ 2 =
        s ^ 2 * T.normSq p0 - 2 * s * T.pairing (v i) p0 + T.normSq (v i) := by
      intro i
      have hr := T.radial_metric s 1 hs zero_le_one p0 (v i)
      rw [T.scale_one] at hr
      rw [hr]
      unfold ConeData.pairing ConeData.normSq
      rw [dist_comm (v i) p0]
      ring
    simp_rw [h1, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e1 : ∑ i, n i * (s ^ 2 * T.normSq p0) = s ^ 2 * T.normSq p0 := by
      rw [← Finset.sum_mul, hn, one_mul]
    have e2 : ∑ i, n i * (2 * s * T.pairing (v i) p0) =
        2 * s * ∑ i, n i * T.pairing (v i) p0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]
  have hge : ∀ s : ℝ, 0 ≤ s →
      0 ≤ (s - 1) ^ 2 * T.normSq p0 + 2 * (s - 1) * (T.normSq p0 - ∑ i, n i * T.pairing (v i) p0) := by
    intro s hs
    have h1 := hmin (T.scale s p0)
    have h0 := hquad 1 zero_le_one
    rw [T.scale_one] at h0
    rw [h0, hquad s hs] at h1
    linarith
  set Δ := T.normSq p0 - ∑ i, n i * T.pairing (v i) p0
  by_contra hne
  have hΔ : Δ ≠ 0 := fun h => hne (by linarith)
  set M := T.normSq p0 + 1
  have hM : 0 < M := by have := T.normSq_nonneg p0; linarith
  rcases lt_or_gt_of_ne hΔ with hlt | hgt
  · set ε := min 1 (-Δ / M)
    have hε0 : 0 < ε := lt_min zero_lt_one (div_pos (by linarith) hM)
    have hεM : ε ≤ -Δ / M := min_le_right _ _
    have h1 := hge (1 + ε) (by linarith)
    simp only [add_sub_cancel_left] at h1
    have h2 : ε * M ≤ -Δ := by rwa [le_div_iff₀ hM] at hεM
    have h3 : ε * T.normSq p0 < -Δ := by nlinarith
    nlinarith
  · set ε := min (1 / 2) (Δ / M)
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hgt hM)
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hεM : ε ≤ Δ / M := min_le_right _ _
    have h1 := hge (1 - ε) (by linarith)
    have hs : (1 - ε) - 1 = -ε := by ring
    rw [hs] at h1
    have h2 : ε * M ≤ Δ := by rwa [le_div_iff₀ hM] at hεM
    have h3 : ε * T.normSq p0 < Δ := by nlinarith
    nlinarith

/-- **Barycenter stability** in a CAT(0) space: if `p, q` minimize `∑ wᵢ d(·, vᵢ)²` and
`∑ w'ᵢ d(·, vᵢ)²` respectively (with `∑ wᵢ = ∑ w'ᵢ = 1`, `wᵢ, w'ᵢ ≥ 0`), then
`dist p q ^ 2 ≤ ∑ (wᵢ - w'ᵢ) (dist q (vᵢ)² - dist p (vᵢ)²)`. -/
theorem sr_barycenter_dist_sq_le {Y : Type*} [MetricSpace Y] (hY : CATZero Y)
    {k : ℕ} (v : Fin k → Y) (w w' : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i)
    (hsw : ∑ i, w i = 1) (hsw' : ∑ i, w' i = 1)
    (p q : Y)
    (hp : ∀ y, ∑ i, w i * dist p (v i) ^ 2 ≤ ∑ i, w i * dist y (v i) ^ 2)
    (hq : ∀ y, ∑ i, w' i * dist q (v i) ^ 2 ≤ ∑ i, w' i * dist y (v i) ^ 2) :
    dist p q ^ 2 ≤
      ∑ i, (w i - w' i) * (dist q (v i) ^ 2 - dist p (v i) ^ 2) := by
  set m := CATZero.segment hY p q (1 / 2)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcn : ∀ i, dist m (v i) ^ 2 ≤ (dist p (v i) ^ 2 + dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4 := by
    intro i
    have := CATZero.segment_cn hY p q (v i) hhalf
    rw [dist_comm (v i) m, dist_comm (v i) p, dist_comm (v i) q] at this
    linarith
  have h1 : ∑ i, w i * dist p (v i) ^ 2 ≤
      (∑ i, w i * dist p (v i) ^ 2 + ∑ i, w i * dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4 := by
    calc ∑ i, w i * dist p (v i) ^ 2
        ≤ ∑ i, w i * dist m (v i) ^ 2 := hp m
      _ ≤ ∑ i, w i * ((dist p (v i) ^ 2 + dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcn i) (hw i)
      _ = (∑ i, w i * dist p (v i) ^ 2 + ∑ i, w i * dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4 := by
          have heq : ∀ i, w i * ((dist p (v i) ^ 2 + dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4) =
              (w i * dist p (v i) ^ 2 + w i * dist q (v i) ^ 2) / 2 - w i * (dist p q ^ 2 / 4) :=
            fun i => by ring
          simp_rw [heq, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
            ← Finset.sum_mul, hsw, one_mul]
  have h2 : ∑ i, w' i * dist q (v i) ^ 2 ≤
      (∑ i, w' i * dist p (v i) ^ 2 + ∑ i, w' i * dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4 := by
    calc ∑ i, w' i * dist q (v i) ^ 2
        ≤ ∑ i, w' i * dist m (v i) ^ 2 := hq m
      _ ≤ ∑ i, w' i * ((dist p (v i) ^ 2 + dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcn i) (hw' i)
      _ = (∑ i, w' i * dist p (v i) ^ 2 + ∑ i, w' i * dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4 := by
          have heq : ∀ i, w' i * ((dist p (v i) ^ 2 + dist q (v i) ^ 2) / 2 - dist p q ^ 2 / 4) =
              (w' i * dist p (v i) ^ 2 + w' i * dist q (v i) ^ 2) / 2 - w' i * (dist p q ^ 2 / 4) :=
            fun i => by ring
          simp_rw [heq, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
            ← Finset.sum_mul, hsw', one_mul]
  have h3 : ∑ i, (w i - w' i) * (dist q (v i) ^ 2 - dist p (v i) ^ 2) =
      (∑ i, w i * dist q (v i) ^ 2 - ∑ i, w i * dist p (v i) ^ 2) +
        (∑ i, w' i * dist p (v i) ^ 2 - ∑ i, w' i * dist q (v i) ^ 2) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  linarith

/-- **Continuity of the weighted barycenter** along a continuous family of weights on `S`. -/
theorem sr_barycenter_continuousOn {Y : Type*} [MetricSpace Y] (hY : CATZero Y)
    {k : ℕ} (v : Fin k → Y) (w : ℝ → Fin k → ℝ) (p : ℝ → Y) (S : Set ℝ)
    (hwc : ∀ i, ContinuousOn (fun t => w t i) S)
    (hw0 : ∀ t ∈ S, ∀ i, 0 ≤ w t i)
    (hsw : ∀ t ∈ S, ∑ i, w t i = 1)
    (hp : ∀ t ∈ S, ∀ y, ∑ i, w t i * dist (p t) (v i) ^ 2 ≤ ∑ i, w t i * dist y (v i) ^ 2) :
    ContinuousOn p S := by
  intro t0 ht0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_lt_one, fun t ht _ => ?_⟩
    have h1 := sr_barycenter_dist_sq_le hY v (w t) (w t0) (hw0 t ht) (hw0 t0 ht0)
      (hsw t ht) (hsw t0 ht0) (p t) (p t0) (hp t ht) (hp t0 ht0)
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1
    have : dist (p t) (p t0) = 0 := by nlinarith [dist_nonneg (x := p t) (y := p t0)]
    linarith
  have htri : ∀ t i, |dist (p t) (v i) ^ 2 - dist (p t0) (v i) ^ 2| ≤
      dist (p t) (p t0) ^ 2 + 2 * dist (p t) (p t0) * dist (p t0) (v i) := by
    intro t i
    have h1 := abs_dist_sub_le (p t) (p t0) (v i)
    have h2 : dist (p t) (v i) + dist (p t0) (v i) ≤ dist (p t) (p t0) + 2 * dist (p t0) (v i) := by
      linarith [dist_triangle (p t) (p t0) (v i)]
    rw [sq_sub_sq, abs_mul]
    have habs : |dist (p t) (v i) + dist (p t0) (v i)| = dist (p t) (v i) + dist (p t0) (v i) :=
      abs_of_nonneg (by positivity)
    rw [habs]
    calc (dist (p t) (v i) + dist (p t0) (v i)) * |dist (p t) (v i) - dist (p t0) (v i)|
        ≤ (dist (p t) (p t0) + 2 * dist (p t0) (v i)) * dist (p t) (p t0) :=
          mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      _ = dist (p t) (p t0) ^ 2 + 2 * dist (p t) (p t0) * dist (p t0) (v i) := by ring
  set S0 := ∑ i, dist (p t0) (v i)
  have hS0 : 0 ≤ S0 := Finset.sum_nonneg fun i _ => dist_nonneg
  set η := min (1 / (2 * (k : ℝ) + 2)) (ε / (4 * S0 + 2))
  have hη : 0 < η := lt_min (by positivity) (div_pos hε (by positivity))
  have hδi : ∀ i : Fin k, ∃ δ > 0, ∀ t ∈ S, dist t t0 < δ → |w t i - w t0 i| < η := by
    intro i
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp (hwc i t0 ht0) η hη
    exact ⟨δ, hδ, fun t ht hdt => by simpa [Real.dist_eq] using h ht hdt⟩
  choose δ hδpos hδspec using hδi
  set δmin := Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ δ
  have hδmin : 0 < δmin := (Finset.lt_inf'_iff _).mpr fun i _ => hδpos i
  refine ⟨δmin, hδmin, fun t ht hdt => ?_⟩
  have hwi : ∀ i, |w t i - w t0 i| < η := fun i =>
    hδspec i t ht (lt_of_lt_of_le hdt (Finset.inf'_le _ (Finset.mem_univ i)))
  have hstab := sr_barycenter_dist_sq_le hY v (w t0) (w t) (hw0 t0 ht0) (hw0 t ht)
    (hsw t0 ht0) (hsw t ht) (p t0) (p t) (hp t0 ht0) (hp t ht)
  rw [dist_comm (p t0) (p t)] at hstab
  set D := dist (p t) (p t0)
  have hD0 : 0 ≤ D := dist_nonneg
  have hsum_le : ∑ i, (w t0 i - w t i) * (dist (p t) (v i) ^ 2 - dist (p t0) (v i) ^ 2) ≤
      η * ((k : ℝ) * D ^ 2 + 2 * D * S0) := by
    calc ∑ i, (w t0 i - w t i) * (dist (p t) (v i) ^ 2 - dist (p t0) (v i) ^ 2)
        ≤ ∑ i, |w t0 i - w t i| * |dist (p t) (v i) ^ 2 - dist (p t0) (v i) ^ 2| :=
          Finset.sum_le_sum fun i _ => by rw [← abs_mul]; exact le_abs_self _
      _ ≤ ∑ i, η * (D ^ 2 + 2 * D * dist (p t0) (v i)) :=
          Finset.sum_le_sum fun i _ => by
            apply mul_le_mul _ (htri t i) (abs_nonneg _) hη.le
            rw [abs_sub_comm]; exact (hwi i).le
      _ = η * ((k : ℝ) * D ^ 2 + 2 * D * S0) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hηk : η * (k : ℝ) ≤ 1 / 2 := by
    have h1 : η ≤ 1 / (2 * (k : ℝ) + 2) := min_le_left _ _
    have hk1 : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
    have h2 : η * (2 * (k : ℝ) + 2) ≤ 1 := (le_div_iff₀ hk1).mp h1
    nlinarith
  have hηS : η * (4 * S0 + 2) ≤ ε := by
    have h1 : η ≤ ε / (4 * S0 + 2) := min_le_right _ _
    exact (le_div_iff₀ (by positivity)).mp h1
  have hDsq : D ^ 2 / 2 ≤ 2 * η * S0 * D := by nlinarith
  by_cases hDz : D = 0
  · linarith
  · have hDp : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDz)
    have hDle : D ≤ 4 * η * S0 := by nlinarith
    have : 4 * η * S0 < ε := by nlinarith
    linarith

/-- Standard horizontal vectors `H = (-1/2, 1, -1/2)` and `Z = (-1, 0, 1)`. -/
noncomputable def srHvec : Fin 3 → ℝ := ![-1 / 2, 1, -1 / 2]
def srZ : Fin 3 → ℝ := ![-1, 0, 1]

theorem srHvec_sum : srHvec 0 + srHvec 1 + srHvec 2 = 0 := by simp [srHvec]; ring
theorem srZ_sum : srZ 0 + srZ 1 + srZ 2 = 0 := by simp [srZ]






end BarycenterIVT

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
# Contact-Geometry Price Bound — Corner Test, Retained-Side, and Farkas (ModSrContactCorner)

* `srF_monoOn`, `srF_concaveOn`: monotonicity and concavity of
  `Fᵢ(x) = min(x, sᵢ) (2 sᵢ - min(x, sᵢ)) / (e tᵢ)` on `[0, ∞)`.
* `sr_corner_plus`, `sr_corner_minus`: 5-vertex corner test implying
  `∑ (1 - Wᵢ) Fᵢ(xᵢ) ≥ 1` on the polyhedron (4).
* `sr_retained_loss_id`, `sr_retained_side`: retained-side inequality (6) from (B.1) and (5).
* `sr_farkas_contradiction`: Farkas contradiction from `M Y ≥ b`, `B · Y ≤ C'`, `Y ≥ 0`.
-/

namespace APSPResearch
namespace Modular

open Classical

section CornerTest

/-- `F(x) = min(x, s) · (2 s - min(x, s)) / (e t)` on `[0, ∞)` (constant for `x ≥ s`). -/
noncomputable def srF (s e t x : ℝ) : ℝ :=
  min x s * (2 * s - min x s) / (e * t)

theorem srF_eq_of_le {s e t x : ℝ} (hxs : x ≤ s) :
    srF s e t x = x * (2 * s - x) / (e * t) := by
  simp only [srF, min_eq_left hxs]

theorem srF_eq_sq_sub (s e t x : ℝ) :
    srF s e t x = (s ^ 2 - max 0 (s - x) ^ 2) / (e * t) := by
  unfold srF
  rcases le_total x s with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

theorem srF_monoOn {s e t : ℝ} (he : 0 < e) (ht : 0 < t) :
    MonotoneOn (srF s e t) (Set.Ici 0) := by
  intro x _ y _ hxy
  rw [srF_eq_sq_sub, srF_eq_sq_sub]
  apply div_le_div_of_nonneg_right _ (mul_pos he ht).le
  have h1 : 0 ≤ max 0 (s - y) := le_max_left _ _
  have h2 : max 0 (s - y) ≤ max 0 (s - x) := max_le_max_left 0 (by linarith)
  nlinarith

theorem srF_concaveOn {s e t : ℝ} (he : 0 < e) (ht : 0 < t) :
    ConcaveOn ℝ (Set.Ici 0) (srF s e t) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, srF_eq_sq_sub]
  have het : 0 < e * t := mul_pos he ht
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ het.le
  set u := max 0 (s - x)
  set v := max 0 (s - y)
  have hu : 0 ≤ u := le_max_left _ _
  have hv : 0 ≤ v := le_max_left _ _
  have hcomb : max 0 (s - (a * x + b * y)) ≤ a * u + b * v := by
    apply max_le (by positivity)
    have h1 : s - x ≤ u := le_max_right _ _
    have h2 : s - y ≤ v := le_max_right _ _
    have hs : s = a * s + b * s := by rw [← add_mul, hab, one_mul]
    nlinarith
  have hsq : max 0 (s - (a * x + b * y)) ^ 2 ≤ (a * u + b * v) ^ 2 :=
    sq_le_sq' (by linarith [le_max_left (0 : ℝ) (s - (a * x + b * y))]) hcomb
  have hconv : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
    have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']; ring
    have hnn : 0 ≤ a * b * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))
    linarith
  have hs2 : a * s ^ 2 + b * s ^ 2 = s ^ 2 := by rw [← add_mul, hab, one_mul]
  linarith







theorem sr_retained_loss_id (t n D' E' : Fin 3 → ℝ) (e : ℝ)
    (ht0 : t 0 ≠ 0) (ht1 : t 1 ≠ 0) (ht2 : t 2 ≠ 0)
    (k i j : Fin 3) (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) :
    let N := srBeta t n
    let Y := srDivLoss t n D' E' e
    let G := e * t 0 * t 1 * t 2
    t i * (2 * D' i + n k * E' j) = G * N i + Y j + Y k - Y i - t i * n j * E' k := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [ne_eq, not_true_eq_false] at hki hkj hij <;>
    (simp only [srBeta, srDivLoss, zbLam, zbSig, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk];
      field_simp; ring)

theorem sr_retained_side (s t n D' E' d' W : Fin 3 → ℝ) (e p q : ℝ)
    (k i j : Fin 3) (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j)
    (he : 0 < e) (ht : ∀ a, 0 < t a) (hN : ∀ a, 0 < srBeta t n a)
    (_hW : ∀ a, W a < 1)
    (hE' : ∀ a, E' a = s a ^ 2 - d' a ^ 2)
    (hd'0 : ∀ a, 0 ≤ d' a) (hd's : ∀ a, d' a ≤ s a)
    (hp0 : 0 ≤ p) (hp : p ≤ d' j) (hq0 : 0 ≤ q) (hq : q ≤ d' i)
    (hlamk : 0 ≤ srDivLoss t n D' E' e k - t i * t j * srBeta t n k * E' k)
    (hB1 : ((1 - W j) / t j) * (d' j ^ 2 - 2 * D' i / n k) +
           ((1 - W i) / t i) * (d' i ^ 2 - 2 * D' j / n k) ≤
           ((1 - W j) / t j) * p ^ 2 + ((1 - W i) / t i) * q ^ 2)
    (h5 : 1 ≤ (1 - W i) * srF (s i) e (t i) (s i - q) +
              (1 - W j) * srF (s j) e (t j) (s j - p) +
              (1 - W k) * srF (s k) e (t k) (s k - d' k)) :
    let N := srBeta t n
    let Y := srDivLoss t n D' E' e
    let G := e * t 0 * t 1 * t 2
    G * (W i * N j + W j * N i) ≤
      max (2 - W i - W j) (((W i - W k) * N j + (W j - W k) * N i) / N k) * Y k +
        (W i - W j) * (Y j - Y i) := by
  intro N Y G
  have hti : 0 < t i := ht i
  have htj : 0 < t j := ht j
  have htk : 0 < t k := ht k
  have hNi : 0 < N i := hN i
  have hNj : 0 < N j := hN j
  have hNk : 0 < N k := hN k
  have hnk_eq : n k = t k * (N i + N j) := (srBeta_add_pair t n hij hki.symm hkj.symm htk.ne').symm
  have hni_eq : n i = t i * (N j + N k) := (srBeta_add_pair t n hkj.symm hij.symm hki hti.ne').symm
  have hnj_eq : n j = t j * (N i + N k) := (srBeta_add_pair t n hki.symm hij hkj htj.ne').symm
  have hnk : 0 < n k := by rw [hnk_eq]; positivity
  have hG_eq : G = e * t i * t j * t k := by
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp only [ne_eq, not_true_eq_false] at hki hkj hij <;>
      (simp only [G, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]; try ring)
  have hFi : srF (s i) e (t i) (s i - q) = (s i ^ 2 - q ^ 2) / (e * t i) := by
    rw [srF_eq_of_le (by linarith)]; ring
  have hFj : srF (s j) e (t j) (s j - p) = (s j ^ 2 - p ^ 2) / (e * t j) := by
    rw [srF_eq_of_le (by linarith)]; ring
  have hFk : srF (s k) e (t k) (s k - d' k) = E' k / (e * t k) := by
    rw [srF_eq_of_le (by linarith [hd'0 k]), hE' k]; ring
  rw [hFi, hFj, hFk] at h5
  have h5' : e * t i * t j * n k ≤
      (1 - W i) * t j * (n k * (s i ^ 2 - q ^ 2)) +
      (1 - W j) * t i * (n k * (s j ^ 2 - p ^ 2)) +
      (1 - W k) * n k * t i * t j * E' k / t k := by
    have hmul := mul_le_mul_of_nonneg_left h5 (show 0 ≤ e * t i * t j * n k by positivity)
    calc e * t i * t j * n k = e * t i * t j * n k * 1 := (mul_one _).symm
      _ ≤ _ := hmul
      _ = _ := by field_simp
  have hB1' : (1 - W i) * t j * (n k * (s i ^ 2 - q ^ 2)) +
      (1 - W j) * t i * (n k * (s j ^ 2 - p ^ 2)) ≤
      (1 - W i) * t j * (2 * D' j + n k * E' i) +
      (1 - W j) * t i * (2 * D' i + n k * E' j) := by
    have hmul := mul_le_mul_of_nonneg_left hB1 (show 0 ≤ t i * t j * n k by positivity)
    have hL : t i * t j * n k * (((1 - W j) / t j) * (d' j ^ 2 - 2 * D' i / n k) +
        ((1 - W i) / t i) * (d' i ^ 2 - 2 * D' j / n k)) =
        (1 - W j) * t i * (n k * d' j ^ 2 - 2 * D' i) +
        (1 - W i) * t j * (n k * d' i ^ 2 - 2 * D' j) := by field_simp
    have hR : t i * t j * n k * (((1 - W j) / t j) * p ^ 2 + ((1 - W i) / t i) * q ^ 2) =
        (1 - W j) * t i * (n k * p ^ 2) + (1 - W i) * t j * (n k * q ^ 2) := by field_simp
    rw [hL, hR] at hmul
    rw [hE' i, hE' j]
    linarith
  have hcomb : e * t i * t j * n k ≤
      (1 - W i) * (t j * (2 * D' j + n k * E' i)) +
      (1 - W j) * (t i * (2 * D' i + n k * E' j)) +
      (1 - W k) * n k * t i * t j * E' k / t k := by linarith
  have hid_i := sr_retained_loss_id t n D' E' e (ht 0).ne' (ht 1).ne' (ht 2).ne' k i j hki hkj hij
  have hid_j := sr_retained_loss_id t n D' E' e (ht 0).ne' (ht 1).ne' (ht 2).ne' k j i hkj hki hij.symm
  dsimp only [] at hid_i hid_j
  rw [hid_i, hid_j] at hcomb
  set A := 2 - W i - W j
  set B := ((W i - W k) * N j + (W j - W k) * N i) / N k
  set Z := t i * t j * N k * E' k
  have hsimp : G * (W i * N j + W j * N i) ≤
      A * (Y k - Z) + B * Z + (W i - W j) * (Y j - Y i) := by
    have h1 : e * t i * t j * n k = G * (N i + N j) := by rw [hnk_eq, hG_eq]; ring
    have h2 : (1 - W k) * n k * t i * t j * E' k / t k =
        (1 - W k) * (N i + N j) * t i * t j * E' k := by
      rw [hnk_eq]; field_simp
    have h3 : t i * n j * E' k = t i * t j * (N i + N k) * E' k := by rw [hnj_eq]; ring
    have h4 : t j * n i * E' k = t i * t j * (N j + N k) * E' k := by rw [hni_eq]; ring
    have hBZ : B * Z = t i * t j * E' k * ((W i - W k) * N j + (W j - W k) * N i) := by
      simp only [B, Z]; field_simp [hNk.ne']
    rw [h1, h2, h3, h4] at hcomb
    rw [hBZ]
    dsimp only [A, Z]
    have hdiff : (2 - W i - W j) * (Y k - t i * t j * N k * E' k) +
        t i * t j * E' k * ((W i - W k) * N j + (W j - W k) * N i) +
        (W i - W j) * (Y j - Y i) - G * (W i * N j + W j * N i) =
        (1 - W i) * (G * N j + Y i + Y k - Y j - t i * t j * (N j + N k) * E' k) +
        (1 - W j) * (G * N i + Y j + Y k - Y i - t i * t j * (N i + N k) * E' k) +
        (1 - W k) * (N i + N j) * t i * t j * E' k - G * (N i + N j) := by ring
    linarith only [hcomb, hdiff]
  have hZ0 : 0 ≤ Z := by
    have hEk0 : 0 ≤ E' k := by rw [hE' k]; nlinarith only [hd'0 k, hd's k]
    positivity
  have hZY : 0 ≤ Y k - Z := by linarith only [hlamk]
  have hmax : A * (Y k - Z) + B * Z ≤ max A B * Y k := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left A B) hZY
    have h2 := mul_le_mul_of_nonneg_right (le_max_right A B) hZ0
    linarith only [h1, h2]
  linarith only [hsimp, hmax]


end CornerTest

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
# Contact-Geometry Price Bound — Angular Relaxation, Integral Identity, & Assembly (ModSrContactGeom2)

* **§3a (Half-angle identity):**
  - `srAngle A B J`: angle opposite `A` in a triangle with sides `A, B, J`.
  - `sr_angle_sign`: `A ≤ B ↔ srAngle A B J ≤ srAngle B A J`.
  - `sr_half_angle_sin`:
    `sin (|θ₀ - θ₂| / 2) = (|A - B| / J) * √(1 - (J² - (A - B)²) / (4 A B))`.

* **§3b (Exact `arcsin` integral identity):**
  - `sr_arcsin_integral`: for every `c ≥ 0`,
    `∫ t in (0 : ℝ)..1, Real.arcsin (min 1 (c / √(1 - t²))) = (π / 2) * min c 1`.

* **§3c (Angular relaxation (3) and two linear inequalities (4)):**
  - `srPhi`: `φ = (z / π) ∫₀¹ (θ₀(t) - θ₂(t)) dt`.
  - `sr_angular_relaxation`: `sign(φ) = sign(y)` and `a₀ |y| ≤ q |φ| ≤ U_* a₀ |y|`.
  - `sr_two_linear_ineq`: from `Y ≥ |φ - ζ|` and (3), derive the two linear inequalities (4)
    in both cases `ζ ≥ -a₀ d_*` (`σ = +1`) and `ζ < -a₀ d_*` (`σ = -1`).

* **§3d (Joint hemisphere comparison → `ζ`, and contact-geometry cell contradiction):**
  - `sr_zeta_of_hemisphere_pair`: from `w₊(c₁) + w₋(c₂) ≤ 1` for all pairs of contacts,
    there exists a single `ζ` with `|φ(c) - ζ| ≤ 2 - (l₀(c) + l₁(c) + l₂(c))` for all `c`.
  - `sr_contact_cell_contradiction`: combines §2 (IVT zero), §3 (angular relaxation + (4)),
    and §4 (5-vertex corner test + retained-side inequality (6) + Farkas contradiction) to
    rule out a putative price violation on a contact cell.
-/

namespace APSPResearch
namespace Modular

open Classical MeasureTheory Set Filter Topology

/-! ## §3a. Half-angle identity -/

section HalfAngle

/-- Angle opposite side `A` in a triangle with sides `A, B, J`. -/
noncomputable def srAngle (A B J : ℝ) : ℝ :=
  Real.arccos ((B ^ 2 + J ^ 2 - A ^ 2) / (2 * B * J))

theorem srAngle_mem_Icc (A B J : ℝ) : srAngle A B J ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem srAngle_cos_mem (A B J : ℝ) (hA : 0 < A) (hB : 0 < B) (hJ : 0 < J)
    (htri1 : |A - B| ≤ J) (htri2 : J ≤ A + B) :
    (B ^ 2 + J ^ 2 - A ^ 2) / (2 * B * J) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hAB := abs_le.mp htri1
  have hden : 0 < 2 * B * J := by positivity
  constructor
  · rw [le_div_iff₀ hden]; nlinarith
  · rw [div_le_iff₀ hden]; nlinarith

theorem sr_angle_sign (A B J : ℝ) (hA : 0 < A) (hB : 0 < B) (hJ : 0 < J)
    (_htri1 : |A - B| ≤ J) (htri2 : J ≤ A + B) :
    (A ≤ B → srAngle A B J ≤ srAngle B A J) ∧
    (B ≤ A → srAngle B A J ≤ srAngle A B J) := by
  have hcos_diff :
      (B ^ 2 + J ^ 2 - A ^ 2) / (2 * B * J) - (A ^ 2 + J ^ 2 - B ^ 2) / (2 * A * J) =
        (B - A) * ((A + B) ^ 2 - J ^ 2) / (2 * A * B * J) := by
    field_simp; ring
  have hsq : 0 ≤ (A + B) ^ 2 - J ^ 2 := by nlinarith
  have hden : 0 < 2 * A * B * J := by positivity
  constructor
  · intro hAB
    apply Real.arccos_le_arccos
    have : 0 ≤ (B - A) * ((A + B) ^ 2 - J ^ 2) / (2 * A * B * J) :=
      div_nonneg (mul_nonneg (by linarith) hsq) hden.le
    linarith
  · intro hBA
    apply Real.arccos_le_arccos
    have : (B - A) * ((A + B) ^ 2 - J ^ 2) / (2 * A * B * J) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hsq) hden.le
    linarith

theorem sr_half_angle_sin (A B J : ℝ) (hA : 0 < A) (hB : 0 < B) (hJ : 0 < J)
    (htri1 : |A - B| ≤ J) (htri2 : J ≤ A + B) :
    Real.sin (|srAngle A B J - srAngle B A J| / 2) =
      (|A - B| / J) * Real.sqrt (1 - (J ^ 2 - (A - B) ^ 2) / (4 * A * B)) := by
  set θ0 := srAngle A B J
  set θ2 := srAngle B A J
  have hc0 : Real.cos θ0 = (B ^ 2 + J ^ 2 - A ^ 2) / (2 * B * J) :=
    Real.cos_arccos (srAngle_cos_mem A B J hA hB hJ htri1 htri2).1
      (srAngle_cos_mem A B J hA hB hJ htri1 htri2).2
  have htri1' : |B - A| ≤ J := by rwa [abs_sub_comm]
  have htri2' : J ≤ B + A := by linarith
  have hc2 : Real.cos θ2 = (A ^ 2 + J ^ 2 - B ^ 2) / (2 * A * J) :=
    Real.cos_arccos (srAngle_cos_mem B A J hB hA hJ htri1' htri2').1
      (srAngle_cos_mem B A J hB hA hJ htri1' htri2').2
  -- Heron discriminant `Δ = ((A + B)² - J²)(J² - (A - B)²) ≥ 0`
  set Δ := ((A + B) ^ 2 - J ^ 2) * (J ^ 2 - (A - B) ^ 2)
  have hAB := abs_le.mp htri1
  have hΔ : 0 ≤ Δ := mul_nonneg (by nlinarith) (by nlinarith)
  have hs0 : Real.sin θ0 = Real.sqrt Δ / (2 * B * J) := by
    have hnn : 0 ≤ Real.sin θ0 := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have hsq : Real.sin θ0 ^ 2 = (Real.sqrt Δ / (2 * B * J)) ^ 2 := by
      rw [Real.sin_sq, hc0, div_pow, div_pow, Real.sq_sqrt hΔ]
      simp only [Δ]; field_simp; ring
    exact (pow_left_inj₀ hnn (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
  have hs2 : Real.sin θ2 = Real.sqrt Δ / (2 * A * J) := by
    have hnn : 0 ≤ Real.sin θ2 := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have hsq : Real.sin θ2 ^ 2 = (Real.sqrt Δ / (2 * A * J)) ^ 2 := by
      rw [Real.sin_sq, hc2, div_pow, div_pow, Real.sq_sqrt hΔ]
      simp only [Δ]; field_simp; ring
    exact (pow_left_inj₀ hnn (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
  -- Both sides of the target are nonnegative, so compare their squares.
  have hdiff_le : |θ0 - θ2| ≤ Real.pi := by
    have h0 := srAngle_mem_Icc A B J
    have h2 := srAngle_mem_Icc B A J
    rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h2.1, h2.2]
  have hLHS_nn : 0 ≤ Real.sin (|θ0 - θ2| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [hdiff_le, Real.pi_pos])
  have hRHS_nn : 0 ≤ (|A - B| / J) * Real.sqrt (1 - (J ^ 2 - (A - B) ^ 2) / (4 * A * B)) := by
    positivity
  apply (pow_left_inj₀ hLHS_nn hRHS_nn (by norm_num : 2 ≠ 0)).mp
  have hsin_half : Real.sin (|θ0 - θ2| / 2) ^ 2 = (1 - Real.cos (θ0 - θ2)) / 2 := by
    have h1 := Real.cos_two_mul (|θ0 - θ2| / 2)
    have h2 : 2 * (|θ0 - θ2| / 2) = |θ0 - θ2| := by ring
    rw [h2, Real.cos_abs] at h1
    have h3 := Real.sin_sq_add_cos_sq (|θ0 - θ2| / 2)
    linarith
  have hrad : 0 ≤ 1 - (J ^ 2 - (A - B) ^ 2) / (4 * A * B) := by
    have : 1 - (J ^ 2 - (A - B) ^ 2) / (4 * A * B) = ((A + B) ^ 2 - J ^ 2) / (4 * A * B) := by
      field_simp; ring
    rw [this]; exact div_nonneg (by nlinarith) (by positivity)
  rw [hsin_half, Real.cos_sub, hc0, hc2, hs0, hs2, mul_pow, div_pow, sq_abs, Real.sq_sqrt hrad]
  have hss : Real.sqrt Δ / (2 * B * J) * (Real.sqrt Δ / (2 * A * J)) = Δ / (4 * A * B * J ^ 2) := by
    rw [div_mul_div_comm, ← sq, Real.sq_sqrt hΔ]; ring
  rw [hss]
  simp only [Δ]
  field_simp
  ring

end HalfAngle

/-! ## §3b. Exact `arcsin` integral identity -/

section ArcsinIntegral

/-- Antiderivative of `t ↦ arcsin (c / √(1 - t²))` on `[0, √(1 - c²)]` for `0 < c < 1`. -/
private noncomputable def srArcsinAntideriv (c t : ℝ) : ℝ :=
  t * Real.arcsin (c / Real.sqrt (1 - t ^ 2)) +
    c * Real.arcsin (t / Real.sqrt (1 - c ^ 2)) -
    Real.arcsin (c * t / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - t ^ 2)))

private theorem srArcsinAntideriv_hasDerivAt {c t : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (ht0 : 0 < t) (ht1 : t < Real.sqrt (1 - c ^ 2)) :
    HasDerivAt (srArcsinAntideriv c) (Real.arcsin (c / Real.sqrt (1 - t ^ 2))) t := by
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
  have hsc : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr h1c2
  have hct : t ^ 2 < 1 - c ^ 2 := by
    have := sq_lt_sq' (by linarith) ht1
    rwa [Real.sq_sqrt h1c2.le] at this
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have h1ct : 0 < 1 - c ^ 2 - t ^ 2 := by linarith
  have hst : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t2
  have hsct : 0 < Real.sqrt (1 - c ^ 2 - t ^ 2) := Real.sqrt_pos.mpr h1ct
  -- Derivative of `u(t) = √(1 - t²)` is `-t / √(1 - t²)`.
  have hdu : HasDerivAt (fun x => Real.sqrt (1 - x ^ 2)) (-t / Real.sqrt (1 - t ^ 2)) t := by
    have hinner : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (0 - 2 * t ^ (2 - 1)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
    have hsqrt := hinner.sqrt h1t2.ne'
    convert hsqrt using 1; ring
  -- Term 1: `t * arcsin (c / √(1 - t²))`
  have hd_q1 : HasDerivAt (fun x => c / Real.sqrt (1 - x ^ 2))
      (c * t / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))) t := by
    have hq := (hasDerivAt_const t c).div hdu hst.ne'
    refine hq.congr_deriv ?_
    rw [Real.sq_sqrt h1t2.le]; field_simp; ring
  have hq1_lt : c / Real.sqrt (1 - t ^ 2) < 1 := by
    rw [div_lt_one hst]
    have : c ^ 2 < 1 - t ^ 2 := by linarith
    calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc0.le).symm
      _ < Real.sqrt (1 - t ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) this
  have hq1_gt : -1 < c / Real.sqrt (1 - t ^ 2) := by
    have : 0 < c / Real.sqrt (1 - t ^ 2) := div_pos hc0 hst
    linarith
  have hd_a1 : HasDerivAt (fun x => Real.arcsin (c / Real.sqrt (1 - x ^ 2)))
      ((Real.sqrt (1 - (c / Real.sqrt (1 - t ^ 2)) ^ 2))⁻¹ *
        (c * t / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)))) t := by
    have h := (Real.hasDerivAt_arcsin hq1_gt.ne' hq1_lt.ne).comp t hd_q1
    simpa only [Function.comp_def, one_div] using h
  have hd_t1 : HasDerivAt (fun x => x * Real.arcsin (c / Real.sqrt (1 - x ^ 2)))
      (1 * Real.arcsin (c / Real.sqrt (1 - t ^ 2)) +
        t * ((Real.sqrt (1 - (c / Real.sqrt (1 - t ^ 2)) ^ 2))⁻¹ *
          (c * t / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))))) t :=
    (hasDerivAt_id t).mul hd_a1
  -- Term 2: `c * arcsin (t / √(1 - c²))`
  have hd_q2 : HasDerivAt (fun x => x / Real.sqrt (1 - c ^ 2)) (1 / Real.sqrt (1 - c ^ 2)) t :=
    (hasDerivAt_id t).div_const _
  have hq2_lt : t / Real.sqrt (1 - c ^ 2) < 1 := (div_lt_one hsc).mpr ht1
  have hq2_gt : -1 < t / Real.sqrt (1 - c ^ 2) := by
    have : 0 < t / Real.sqrt (1 - c ^ 2) := div_pos ht0 hsc
    linarith
  have hd_t2 : HasDerivAt (fun x => c * Real.arcsin (x / Real.sqrt (1 - c ^ 2)))
      (c * ((Real.sqrt (1 - (t / Real.sqrt (1 - c ^ 2)) ^ 2))⁻¹ *
        (1 / Real.sqrt (1 - c ^ 2)))) t := by
    simpa [Function.comp] using ((Real.hasDerivAt_arcsin hq2_gt.ne' hq2_lt.ne).comp t hd_q2).const_mul c
  -- Term 3: `arcsin (c * t / (√(1 - c²) * √(1 - t²)))`
  have hd_q3 : HasDerivAt (fun x => c * x / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - x ^ 2)))
      (c / (Real.sqrt (1 - c ^ 2) * (1 - t ^ 2) * Real.sqrt (1 - t ^ 2))) t := by
    have hnum : HasDerivAt (fun x => c * x) c t := by simpa using (hasDerivAt_id t).const_mul c
    have hden : HasDerivAt (fun x => Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - x ^ 2))
        (Real.sqrt (1 - c ^ 2) * (-t / Real.sqrt (1 - t ^ 2))) t := hdu.const_mul _
    have hq := hnum.div hden (mul_pos hsc hst).ne'
    refine hq.congr_deriv ?_
    rw [mul_pow, Real.sq_sqrt h1c2.le, Real.sq_sqrt h1t2.le]
    field_simp
    rw [Real.sq_sqrt h1c2.le, Real.sq_sqrt h1t2.le]; ring
  have hq3_lt : c * t / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - t ^ 2)) < 1 := by
    rw [div_lt_one (mul_pos hsc hst)]
    have hsq : (c * t) ^ 2 < (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - t ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h1c2.le, Real.sq_sqrt h1t2.le]; nlinarith
    nlinarith [mul_pos hc0 ht0, mul_pos hsc hst]
  have hq3_gt : -1 < c * t / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - t ^ 2)) := by
    have : 0 < c * t / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - t ^ 2)) :=
      div_pos (mul_pos hc0 ht0) (mul_pos hsc hst)
    linarith
  have hd_t3 : HasDerivAt (fun x => Real.arcsin (c * x / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - x ^ 2))))
      ((Real.sqrt (1 - (c * t / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - t ^ 2))) ^ 2))⁻¹ *
        (c / (Real.sqrt (1 - c ^ 2) * (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)))) t := by
    have h := (Real.hasDerivAt_arcsin hq3_gt.ne' hq3_lt.ne).comp t hd_q3
    simpa only [Function.comp_def, one_div] using h
  -- Simplify the three square roots in the denominators.
  have hs1 : Real.sqrt (1 - (c / Real.sqrt (1 - t ^ 2)) ^ 2) =
      Real.sqrt (1 - c ^ 2 - t ^ 2) / Real.sqrt (1 - t ^ 2) := by
    rw [← Real.sqrt_div h1ct.le, div_pow, Real.sq_sqrt h1t2.le]; congr 1; field_simp; ring
  have hs2 : Real.sqrt (1 - (t / Real.sqrt (1 - c ^ 2)) ^ 2) =
      Real.sqrt (1 - c ^ 2 - t ^ 2) / Real.sqrt (1 - c ^ 2) := by
    rw [← Real.sqrt_div h1ct.le, div_pow, Real.sq_sqrt h1c2.le]; congr 1; field_simp
  have hs3 : Real.sqrt (1 - (c * t / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - t ^ 2))) ^ 2) =
      Real.sqrt (1 - c ^ 2 - t ^ 2) / (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - t ^ 2)) := by
    rw [← Real.sqrt_mul h1c2.le, ← Real.sqrt_div h1ct.le, div_pow, mul_pow,
      Real.sq_sqrt (mul_pos h1c2 h1t2).le]
    congr 1; field_simp; ring
  refine ((hd_t1.add hd_t2).sub hd_t3).congr_deriv ?_
  rw [hs1, hs2, hs3]
  field_simp
  ring

theorem sr_arcsin_integral {c : ℝ} (hc : 0 ≤ c) :
    ∫ t in (0 : ℝ)..1, Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))) =
      (Real.pi / 2) * min c 1 := by
  rcases eq_or_lt_of_le hc with rfl | hc0
  · simp
  rcases le_or_gt 1 c with hc1 | hc1
  · -- `c ≥ 1`: on `(0, 1)`, `c / √(1 - t²) ≥ 1`, so integrand is `π / 2`.
    rw [min_eq_right hc1, mul_one]
    have hcongr : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))) = Real.pi / 2 := by
      intro t ht
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hst_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
      have hst_le : Real.sqrt (1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [ht.1])
      have hge1 : 1 ≤ c / Real.sqrt (1 - t ^ 2) := by
        rw [one_le_div hst_pos]; linarith
      rw [min_eq_left hge1, Real.arcsin_one]
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0 : ℝ) 1 →
        Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))) = Real.pi / 2 := by
      have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hne1] with t ht1 hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      exact hcongr t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]
    simp
  · -- `0 < c < 1`: split at `t0 = √(1 - c²) ∈ (0, 1)`.
    rw [min_eq_left hc1.le]
    set t0 := Real.sqrt (1 - c ^ 2)
    have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
    have ht0_pos : 0 < t0 := Real.sqrt_pos.mpr h1c2
    have ht0_lt1 : t0 < 1 := by
      calc t0 = Real.sqrt (1 - c ^ 2) := rfl
        _ < Real.sqrt 1 := Real.sqrt_lt_sqrt h1c2.le (by nlinarith)
        _ = 1 := Real.sqrt_one
    have heq1 : ∀ t ∈ Set.uIcc (0 : ℝ) t0,
        Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))) =
          Real.arcsin (c / Real.sqrt (1 - t ^ 2)) := by
      intro t ht
      rw [Set.uIcc_of_le ht0_pos.le] at ht
      have h1t : c ^ 2 ≤ 1 - t ^ 2 := by
        have : t ^ 2 ≤ 1 - c ^ 2 := by
          have := sq_le_sq' (by linarith [ht.1]) ht.2
          rwa [Real.sq_sqrt h1c2.le] at this
        linarith
      have hst : c ≤ Real.sqrt (1 - t ^ 2) := by
        calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc0.le).symm
          _ ≤ Real.sqrt (1 - t ^ 2) := Real.sqrt_le_sqrt h1t
      have hst_pos : 0 < Real.sqrt (1 - t ^ 2) := lt_of_lt_of_le hc0 hst
      rw [min_eq_right ((div_le_one hst_pos).mpr hst)]
    have hcont_f : ContinuousOn (fun t => Real.arcsin (c / Real.sqrt (1 - t ^ 2))) (Set.Icc 0 t0) := by
      apply ContinuousOn.comp Real.continuous_arcsin.continuousOn _ (fun _ _ => Set.mem_univ _)
      apply ContinuousOn.div continuousOn_const
      · exact ContinuousOn.sqrt (continuousOn_const.sub (continuousOn_pow 2))
      · intro t ht
        have : t ^ 2 ≤ 1 - c ^ 2 := by
          have := sq_le_sq' (by linarith [ht.1]) ht.2
          rwa [Real.sq_sqrt h1c2.le] at this
        exact (Real.sqrt_pos.mpr (by nlinarith)).ne'
    have hintble1 : IntervalIntegrable (fun t => Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))))
        volume 0 t0 :=
      (hcont_f.intervalIntegrable_of_Icc ht0_pos.le).congr (fun t ht =>
        (heq1 t (Set.uIoc_subset_uIcc ht)).symm)
    have hint1 : ∫ t in (0 : ℝ)..t0, Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))) =
        (t0 + c - 1) * (Real.pi / 2) := by
      rw [intervalIntegral.integral_congr heq1]
      have hcont_F : ContinuousOn (srArcsinAntideriv c) (Set.Icc 0 t0) := by
        unfold srArcsinAntideriv
        refine ((continuousOn_id.mul hcont_f).add ?_).sub ?_
        · exact continuousOn_const.mul (Real.continuous_arcsin.continuousOn.comp
            (continuousOn_id.div_const _) (fun _ _ => Set.mem_univ _))
        · apply Real.continuous_arcsin.continuousOn.comp _ (fun _ _ => Set.mem_univ _)
          apply ContinuousOn.div (continuousOn_const.mul continuousOn_id)
          · exact continuousOn_const.mul (ContinuousOn.sqrt (continuousOn_const.sub (continuousOn_pow 2)))
          · intro t ht
            have : t ^ 2 ≤ 1 - c ^ 2 := by
              have := sq_le_sq' (by linarith [ht.1]) ht.2
              rwa [Real.sq_sqrt h1c2.le] at this
            exact (mul_pos ht0_pos (Real.sqrt_pos.mpr (by nlinarith))).ne'
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0_pos.le hcont_F
        (fun t ht => srArcsinAntideriv_hasDerivAt hc0 hc1 ht.1 ht.2)
        (hcont_f.intervalIntegrable_of_Icc ht0_pos.le)
      rw [hftc]
      have hF0 : srArcsinAntideriv c 0 = 0 := by simp [srArcsinAntideriv]
      have hst0 : Real.sqrt (1 - t0 ^ 2) = c := by
        rw [Real.sq_sqrt h1c2.le, show 1 - (1 - c ^ 2) = c ^ 2 by ring, Real.sqrt_sq hc0.le]
      have hFt0 : srArcsinAntideriv c t0 = (t0 + c - 1) * (Real.pi / 2) := by
        simp only [srArcsinAntideriv, hst0]
        rw [div_self hc0.ne', div_self ht0_pos.ne',
          show c * t0 / (t0 * c) = 1 by field_simp [hc0.ne', ht0_pos.ne'], Real.arcsin_one]
        ring
      rw [hF0, hFt0, sub_zero]
    have hae2 : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc t0 1 →
        Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))) = Real.pi / 2 := by
      have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hne1] with t ht1 hmem
      rw [Set.uIoc_of_le ht0_lt1.le] at hmem
      have ht_lt1 : t < 1 := lt_of_le_of_ne hmem.2 ht1
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [hmem.1, ht0_pos, ht_lt1]
      have hst_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
      have hst_le : Real.sqrt (1 - t ^ 2) ≤ c := by
        have hsq : 1 - t ^ 2 ≤ c ^ 2 := by
          have : 1 - c ^ 2 ≤ t ^ 2 := by
            have := sq_le_sq' (by linarith [hmem.1, ht0_pos]) hmem.1.le
            rwa [Real.sq_sqrt h1c2.le] at this
          linarith
        calc Real.sqrt (1 - t ^ 2) ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hsq
          _ = c := Real.sqrt_sq hc0.le
      rw [min_eq_left ((one_le_div hst_pos).mpr hst_le), Real.arcsin_one]
    have hintble2 : IntervalIntegrable (fun t => Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))))
        volume t0 1 :=
      intervalIntegrable_const.congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hae2] with t ht h
        exact (h ht).symm)
    have hint2 : ∫ t in t0..1, Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))) =
        (1 - t0) * (Real.pi / 2) := by
      rw [intervalIntegral.integral_congr_ae hae2, intervalIntegral.integral_const]
      simp [smul_eq_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals hintble1 hintble2, hint1, hint2]
    ring

end ArcsinIntegral

/-! ## §3c. Angular relaxation (3) and two linear inequalities (4) -/

section AngularRelaxation

noncomputable def srPhi (l0 l1 l2 z : ℝ) : ℝ :=
  (z / Real.pi) *
    ∫ t in (0 : ℝ)..1,
      (srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
               (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
               (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
       srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
               (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
               (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)))

set_option maxHeartbeats 800000 in
theorem sr_angular_relaxation
    (l0 l1 l2 z S m_ : ℝ)
    (hz : 0 < z) (hzl1 : z ≤ l1) (hl1S : l1 ≤ S)
    (hm0 : m_ ≤ l0) (hm2 : m_ ≤ l2) (hSm : S < 2 * m_)
    (htri : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) - Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)| ≤
        Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ∧
      Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2) ≤
        Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4) + Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) :
    let I := Real.sqrt (1 - S ^ 2 / (4 * m_ ^ 2))
    let a0 := 2 * z * I / (Real.pi * S)
    let U_ := Real.pi / (2 * I ^ 2)
    let q := l1 / S
    let y := l0 - l2
    let φ := srPhi l0 l1 l2 z
    (0 ≤ y → 0 ≤ φ) ∧ (y ≤ 0 → φ ≤ 0) ∧
    a0 * |y| ≤ q * |φ| ∧ q * |φ| ≤ U_ * a0 * |y| := by
  intro I a0 U_ q y φ
  have hl1 : 0 < l1 := lt_of_lt_of_le hz hzl1
  have hS : 0 < S := lt_of_lt_of_le hl1 hl1S
  have hm : 0 < m_ := by linarith
  have hl0 : 0 < l0 := lt_of_lt_of_le hm hm0
  have hl2 : 0 < l2 := lt_of_lt_of_le hm hm2
  have hI2 : 0 < 1 - S ^ 2 / (4 * m_ ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have hI : 0 < I := Real.sqrt_pos.mpr hI2
  have hIsq : I ^ 2 = 1 - S ^ 2 / (4 * m_ ^ 2) := Real.sq_sqrt hI2.le
  set f : ℝ → ℝ := fun t =>
    srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)) -
    srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
            (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))
  -- Pointwise bounds on `t ∈ (0, 1)`.
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (0 ≤ y → 0 ≤ f t) ∧ (y ≤ 0 → f t ≤ 0) ∧
      2 * I * |y| / l1 ≤ |f t| ∧
      |f t| ≤ 2 * Real.arcsin (min 1 ((|y| / (I * l1)) / Real.sqrt (1 - t ^ 2))) := by
    intro t ht
    set At := Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)
    set Bt := Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)
    set Jt := Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2)
    have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
    have hzt : t ^ 2 * z ^ 2 ≤ t ^ 2 * l1 ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [hz, hzl1]) ht2_nn
    have hA2 : 0 < l0 ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith [hm0, hSm, hzl1, hl1S, hzt]
    have hB2 : 0 < l2 ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith [hm2, hSm, hzl1, hl1S, hzt]
    have hJ2 : 0 < l1 ^ 2 - t ^ 2 * z ^ 2 := by
      have : t ^ 2 * l1 ^ 2 < l1 ^ 2 := by nlinarith [sq_pos_of_pos hl1]
      linarith
    have hA : 0 < At := Real.sqrt_pos.mpr hA2
    have hB : 0 < Bt := Real.sqrt_pos.mpr hB2
    have hJ : 0 < Jt := Real.sqrt_pos.mpr hJ2
    obtain ⟨ht1, ht2'⟩ := htri t ht
    have hsign := sr_angle_sign At Bt Jt hA hB hJ ht1 ht2'
    have hA_le_l0 : At ≤ l0 := Real.sqrt_le_iff.mpr ⟨hl0.le, by nlinarith⟩
    have hB_le_l2 : Bt ≤ l2 := Real.sqrt_le_iff.mpr ⟨hl2.le, by nlinarith⟩
    have hJ_le_l1 : Jt ≤ l1 := Real.sqrt_le_iff.mpr ⟨hl1.le, by nlinarith⟩
    have hJ_ge : l1 * Real.sqrt (1 - t ^ 2) ≤ Jt := by
      have : l1 ^ 2 * (1 - t ^ 2) ≤ l1 ^ 2 - t ^ 2 * z ^ 2 := by linarith
      calc l1 * Real.sqrt (1 - t ^ 2) = Real.sqrt (l1 ^ 2 * (1 - t ^ 2)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl1.le]
        _ ≤ Jt := Real.sqrt_le_sqrt this
    have hA_ge_I : I * l0 ≤ At := by
      have : I ^ 2 * l0 ^ 2 ≤ l0 ^ 2 - t ^ 2 * z ^ 2 / 4 := by
        rw [hIsq]
        have h1 : S ^ 2 / (4 * m_ ^ 2) * l0 ^ 2 ≥ S ^ 2 / 4 := by
          have : m_ ^ 2 ≤ l0 ^ 2 := by nlinarith
          have : 1 ≤ l0 ^ 2 / m_ ^ 2 := (one_le_div (sq_pos_of_pos hm)).mpr this
          have hS2 : 0 ≤ S ^ 2 / 4 := by positivity
          have : S ^ 2 / (4 * m_ ^ 2) * l0 ^ 2 = (S ^ 2 / 4) * (l0 ^ 2 / m_ ^ 2) := by ring
          nlinarith
        nlinarith [hzl1, hl1S, ht2]
      calc I * l0 = Real.sqrt (I ^ 2 * l0 ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hI.le, Real.sqrt_sq hl0.le]
        _ ≤ At := Real.sqrt_le_sqrt this
    have hB_ge_I : I * l2 ≤ Bt := by
      have : I ^ 2 * l2 ^ 2 ≤ l2 ^ 2 - t ^ 2 * z ^ 2 / 4 := by
        rw [hIsq]
        have h1 : S ^ 2 / (4 * m_ ^ 2) * l2 ^ 2 ≥ S ^ 2 / 4 := by
          have : m_ ^ 2 ≤ l2 ^ 2 := by nlinarith
          have : 1 ≤ l2 ^ 2 / m_ ^ 2 := (one_le_div (sq_pos_of_pos hm)).mpr this
          have : S ^ 2 / (4 * m_ ^ 2) * l2 ^ 2 = (S ^ 2 / 4) * (l2 ^ 2 / m_ ^ 2) := by ring
          nlinarith [show (0 : ℝ) ≤ S ^ 2 / 4 by positivity]
        nlinarith [hzl1, hl1S, ht2]
      calc I * l2 = Real.sqrt (I ^ 2 * l2 ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hI.le, Real.sqrt_sq hl2.le]
        _ ≤ Bt := Real.sqrt_le_sqrt this
    -- `At - Bt = y * (l0 + l2) / (At + Bt)` so `|y| ≤ |At - Bt| ≤ |y| / I`.
    have hAB_id : (At - Bt) * (At + Bt) = y * (l0 + l2) := by
      have : At ^ 2 - Bt ^ 2 = l0 ^ 2 - l2 ^ 2 := by
        rw [Real.sq_sqrt hA2.le, Real.sq_sqrt hB2.le]; ring
      nlinarith
    have hAB_ge : |y| ≤ |At - Bt| := by
      have h1 : |At - Bt| * (At + Bt) = |y| * (l0 + l2) := by
        have := congrArg abs hAB_id
        rwa [abs_mul, abs_mul, abs_of_pos (add_pos hA hB), abs_of_pos (add_pos hl0 hl2)] at this
      nlinarith [abs_nonneg (At - Bt)]
    have hAB_le : |At - Bt| ≤ |y| / I := by
      rw [le_div_iff₀ hI]
      have h1 : |At - Bt| * (At + Bt) = |y| * (l0 + l2) := by
        have := congrArg abs hAB_id
        rwa [abs_mul, abs_mul, abs_of_pos (add_pos hA hB), abs_of_pos (add_pos hl0 hl2)] at this
      have h2 : I * (l0 + l2) ≤ At + Bt := by linarith
      have h3 : |At - Bt| * (I * (l0 + l2)) ≤ |y| * (l0 + l2) := by nlinarith [abs_nonneg (At - Bt)]
      nlinarith [add_pos hl0 hl2]
    -- `Jt² / (4 At Bt) ≤ S² / (4 m_²)`
    have hrad_ge : I ≤ Real.sqrt (1 - (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt)) := by
      have h4AB : 4 * m_ ^ 2 - t ^ 2 * z ^ 2 ≤ 4 * At * Bt := by
        have h1 : m_ ^ 2 - t ^ 2 * z ^ 2 / 4 ≤ l0 ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith
        have h2 : m_ ^ 2 - t ^ 2 * z ^ 2 / 4 ≤ l2 ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith
        have h3 : 0 < m_ ^ 2 - t ^ 2 * z ^ 2 / 4 := by nlinarith [hSm, hzl1, hl1S, ht2]
        have h4 : Real.sqrt (m_ ^ 2 - t ^ 2 * z ^ 2 / 4) ≤ At := Real.sqrt_le_sqrt h1
        have h5 : Real.sqrt (m_ ^ 2 - t ^ 2 * z ^ 2 / 4) ≤ Bt := Real.sqrt_le_sqrt h2
        have h6 : m_ ^ 2 - t ^ 2 * z ^ 2 / 4 ≤ At * Bt := by
          calc m_ ^ 2 - t ^ 2 * z ^ 2 / 4
              = Real.sqrt (m_ ^ 2 - t ^ 2 * z ^ 2 / 4) * Real.sqrt (m_ ^ 2 - t ^ 2 * z ^ 2 / 4) :=
                (Real.mul_self_sqrt h3.le).symm
            _ ≤ At * Bt := mul_le_mul h4 h5 (Real.sqrt_nonneg _) hA.le
        linarith
      have hJt2 : Jt ^ 2 ≤ S ^ 2 - t ^ 2 * z ^ 2 := by rw [Real.sq_sqrt hJ2.le]; nlinarith
      have hquot : Jt ^ 2 / (4 * At * Bt) ≤ S ^ 2 / (4 * m_ ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hgap : 0 ≤ (4 * m_ ^ 2 - S ^ 2) * (t ^ 2 * z ^ 2) :=
          mul_nonneg (by nlinarith [hSm, hS, hm]) (mul_nonneg ht2_nn (sq_nonneg z))
        have hstep : (S ^ 2 - t ^ 2 * z ^ 2) * (4 * m_ ^ 2) ≤ S ^ 2 * (4 * m_ ^ 2 - t ^ 2 * z ^ 2) := by
          linarith
        have h1 : Jt ^ 2 * (4 * m_ ^ 2) ≤ (S ^ 2 - t ^ 2 * z ^ 2) * (4 * m_ ^ 2) :=
          mul_le_mul_of_nonneg_right hJt2 (by positivity)
        have h2 : S ^ 2 * (4 * m_ ^ 2 - t ^ 2 * z ^ 2) ≤ S ^ 2 * (4 * At * Bt) :=
          mul_le_mul_of_nonneg_left h4AB (sq_nonneg S)
        linarith only [h1, hstep, h2]
      have hsub : 1 - S ^ 2 / (4 * m_ ^ 2) ≤ 1 - (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt) := by
        have : (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt) ≤ Jt ^ 2 / (4 * At * Bt) :=
          div_le_div_of_nonneg_right (by linarith only [sq_nonneg (At - Bt)]) (by positivity)
        linarith only [hquot, this]
      exact Real.sqrt_le_sqrt hsub
    have hhalf := sr_half_angle_sin At Bt Jt hA hB hJ ht1 ht2'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hy
      have hBA : Bt ≤ At := Real.sqrt_le_sqrt (by clear * - hl0 hl2 hy; nlinarith)
      have := hsign.2 hBA
      change 0 ≤ srAngle At Bt Jt - srAngle Bt At Jt
      linarith only [this]
    · intro hy
      have hAB : At ≤ Bt := Real.sqrt_le_sqrt (by clear * - hl0 hl2 hy; nlinarith)
      have := hsign.1 hAB
      change srAngle At Bt Jt - srAngle Bt At Jt ≤ 0
      linarith only [this]
    · -- Lower bound `|f t| ≥ 2 sin(|f t| / 2) ≥ 2 (|y| / l1) I`.
      change 2 * I * |y| / l1 ≤ |srAngle At Bt Jt - srAngle Bt At Jt|
      have hsin_le : Real.sin (|srAngle At Bt Jt - srAngle Bt At Jt| / 2) ≤
          |srAngle At Bt Jt - srAngle Bt At Jt| / 2 := Real.sin_le (by positivity)
      have hlb : (|y| / l1) * I ≤
          (|At - Bt| / Jt) * Real.sqrt (1 - (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt)) := by
        apply mul_le_mul _ hrad_ge hI.le (div_nonneg (abs_nonneg _) hJ.le)
        calc |y| / l1 ≤ |At - Bt| / l1 := div_le_div_of_nonneg_right hAB_ge hl1.le
          _ ≤ |At - Bt| / Jt := div_le_div_of_nonneg_left (abs_nonneg _) hJ hJ_le_l1
      have hmid : 2 * ((|y| / l1) * I) ≤ |srAngle At Bt Jt - srAngle Bt At Jt| := by
        linarith only [hhalf, hsin_le, hlb]
      have heq : 2 * I * |y| / l1 = 2 * ((|y| / l1) * I) := by ring
      linarith only [hmid, heq]
    · -- Upper bound `|f t| ≤ 2 arcsin (min 1 ((|y| / (I * l1)) / √(1 - t²)))`.
      change |srAngle At Bt Jt - srAngle Bt At Jt| ≤
        2 * Real.arcsin (min 1 ((|y| / (I * l1)) / Real.sqrt (1 - t ^ 2)))
      have hrad_le1 : Real.sqrt (1 - (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt)) ≤ 1 := by
        apply Real.sqrt_le_one.mpr
        have : 0 ≤ (Jt ^ 2 - (At - Bt) ^ 2) / (4 * At * Bt) := by
          apply div_nonneg _ (by positivity)
          have h1 := abs_le.mp ht1
          have h2 : (At - Bt) ^ 2 ≤ Jt ^ 2 := sq_le_sq' (by linarith only [h1.1]) h1.2
          linarith only [h2]
        linarith only [this]
      have hsin_ub1 : Real.sin (|srAngle At Bt Jt - srAngle Bt At Jt| / 2) ≤ 1 := Real.sin_le_one _
      have hsin_ub2 : Real.sin (|srAngle At Bt Jt - srAngle Bt At Jt| / 2) ≤
          (|y| / (I * l1)) / Real.sqrt (1 - t ^ 2) := by
        have h1 : Real.sin (|srAngle At Bt Jt - srAngle Bt At Jt| / 2) ≤ |At - Bt| / Jt := by
          rw [hhalf]; exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hJ.le) hrad_le1
        have hst : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by linarith only [ht2])
        calc Real.sin (|srAngle At Bt Jt - srAngle Bt At Jt| / 2) ≤ |At - Bt| / Jt := h1
          _ ≤ (|y| / I) / (l1 * Real.sqrt (1 - t ^ 2)) :=
              div_le_div₀ (by positivity) hAB_le (mul_pos hl1 hst) hJ_ge
          _ = (|y| / (I * l1)) / Real.sqrt (1 - t ^ 2) := by field_simp
      have hsin_min : Real.sin (|srAngle At Bt Jt - srAngle Bt At Jt| / 2) ≤
          min 1 ((|y| / (I * l1)) / Real.sqrt (1 - t ^ 2)) :=
        le_min hsin_ub1 hsin_ub2
      have hf_le_pi : |srAngle At Bt Jt - srAngle Bt At Jt| / 2 ≤ Real.pi / 2 := by
        have h0 := srAngle_mem_Icc At Bt Jt
        have h2 := srAngle_mem_Icc Bt At Jt
        have : |srAngle At Bt Jt - srAngle Bt At Jt| ≤ Real.pi := by
          rw [abs_le]; constructor <;> linarith only [h0.1, h0.2, h2.1, h2.2]
        linarith only [this]
      have harcsin : |srAngle At Bt Jt - srAngle Bt At Jt| / 2 ≤
          Real.arcsin (min 1 ((|y| / (I * l1)) / Real.sqrt (1 - t ^ 2))) := by
        have h1 := Real.arcsin_le_arcsin hsin_min
        rwa [Real.arcsin_sin (by linarith only [abs_nonneg (srAngle At Bt Jt - srAngle Bt At Jt), Real.pi_pos]) hf_le_pi] at h1
      linarith only [harcsin]
  have hmeas_f : Measurable f := by
    have h1 : Measurable (fun t : ℝ => srAngle (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
        (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) := by
      unfold srAngle; exact Real.continuous_arccos.measurable.comp (by fun_prop)
    have h2 : Measurable (fun t : ℝ => srAngle (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
        (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))) := by
      unfold srAngle; exact Real.continuous_arccos.measurable.comp (by fun_prop)
    exact h1.sub h2
  have hint_f : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' (integrableOn_const (C := Real.pi) (hs := measure_Ioc_lt_top.ne))
      hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    have h0 := srAngle_mem_Icc (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4))
      (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))
    have h2 := srAngle_mem_Icc (Real.sqrt (l2 ^ 2 - t ^ 2 * z ^ 2 / 4))
      (Real.sqrt (l0 ^ 2 - t ^ 2 * z ^ 2 / 4)) (Real.sqrt (l1 ^ 2 - t ^ 2 * z ^ 2))
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith only [h0.1, h0.2, h2.1, h2.2]
  have hae_Ioo : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioc (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 := by
    have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne1] with t ht1 hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
  have hae_Icc : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∈ Set.Ioo (0 : ℝ) 1 := by
    have hne0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (0 : ℝ) := by rw [ae_iff]; simp
    have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (hne0.and hne1)] with t ht h01
    exact ⟨lt_of_le_of_ne ht.1 h01.1.symm, lt_of_le_of_ne ht.2 h01.2⟩
  have hsign_pos : 0 ≤ y → 0 ≤ φ := by
    intro hy
    refine mul_nonneg (div_nonneg hz.le Real.pi_pos.le) ?_
    exact intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one (by
      filter_upwards [hae_Icc] with t ht; exact (hpt t ht).1 hy)
  have hsign_neg : y ≤ 0 → φ ≤ 0 := by
    intro hy
    refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg hz.le Real.pi_pos.le) ?_
    have hneg : 0 ≤ ∫ t in (0 : ℝ)..1, -f t :=
      intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one (by
        filter_upwards [hae_Icc] with t ht; exact neg_nonneg.mpr ((hpt t ht).2.1 hy))
    rw [intervalIntegral.integral_neg] at hneg
    linarith only [hneg]
  have habs_int : |∫ t in (0 : ℝ)..1, f t| = ∫ t in (0 : ℝ)..1, |f t| := by
    rcases le_total 0 y with hy | hy
    · have hge : 0 ≤ ∫ t in (0 : ℝ)..1, f t :=
        intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one (by
          filter_upwards [hae_Icc] with t ht; exact (hpt t ht).1 hy)
      rw [abs_of_nonneg hge]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hae_Ioo] with t hoo hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      exact (abs_of_nonneg ((hpt t (hoo hmem)).1 hy)).symm
    · have hneg : 0 ≤ ∫ t in (0 : ℝ)..1, -f t :=
        intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one (by
          filter_upwards [hae_Icc] with t ht; exact neg_nonneg.mpr ((hpt t ht).2.1 hy))
      rw [intervalIntegral.integral_neg] at hneg
      rw [abs_of_nonpos (by linarith only [hneg]), ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hae_Ioo] with t hoo hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      exact (abs_of_nonpos ((hpt t (hoo hmem)).2.1 hy)).symm
  have habs_phi : |φ| = (z / Real.pi) * ∫ t in (0 : ℝ)..1, |f t| := by
    show |z / Real.pi * ∫ t in (0 : ℝ)..1, f t| = (z / Real.pi) * ∫ t in (0 : ℝ)..1, |f t|
    rw [abs_mul, abs_of_pos (div_pos hz Real.pi_pos), habs_int]
  refine ⟨hsign_pos, hsign_neg, ?_, ?_⟩
  · have hlb_int : 2 * I * |y| / l1 ≤ ∫ t in (0 : ℝ)..1, |f t| := by
      have hc : ∫ t in (0 : ℝ)..1, (2 * I * |y| / l1) = 2 * I * |y| / l1 := by simp
      rw [← hc]
      apply intervalIntegral.integral_mono_ae_restrict zero_le_one intervalIntegrable_const hint_f.abs
      filter_upwards [hae_Icc] with t ht; exact (hpt t ht).2.2.1
    rw [habs_phi]
    have h1 : q * ((z / Real.pi) * (2 * I * |y| / l1)) ≤ q * ((z / Real.pi) * ∫ t in (0 : ℝ)..1, |f t|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlb_int (by positivity)) (by positivity)
    have h2 : q * ((z / Real.pi) * (2 * I * |y| / l1)) = a0 * |y| := by
      simp only [q, a0]; field_simp [hl1.ne', hS.ne', Real.pi_pos.ne']
    linarith only [h1, h2]
  · set c := |y| / (I * l1)
    have hc0 : 0 ≤ c := by positivity
    have hint_rhs : IntervalIntegrable (fun t => 2 * Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))))
        volume 0 1 := by
      refine IntervalIntegrable.const_mul ?_ 2
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine Integrable.mono' (integrableOn_const (C := Real.pi / 2) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
      · exact (Real.continuous_arcsin.measurable.comp
          (measurable_const.min (measurable_const.div
            (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2)))))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [Real.neg_pi_div_two_le_arcsin (min 1 (c / Real.sqrt (1 - t ^ 2)))],
               Real.arcsin_le_pi_div_two _⟩
    have hub_int : ∫ t in (0 : ℝ)..1, |f t| ≤ Real.pi * min c 1 := by
      have h1 : ∫ t in (0 : ℝ)..1, |f t| ≤
          ∫ t in (0 : ℝ)..1, 2 * Real.arcsin (min 1 (c / Real.sqrt (1 - t ^ 2))) := by
        apply intervalIntegral.integral_mono_ae_restrict zero_le_one hint_f.abs hint_rhs
        filter_upwards [hae_Icc] with t ht; exact (hpt t ht).2.2.2
      rw [intervalIntegral.integral_const_mul, sr_arcsin_integral hc0] at h1
      linarith only [h1]
    have hub_c : ∫ t in (0 : ℝ)..1, |f t| ≤ Real.pi * c :=
      hub_int.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) Real.pi_pos.le)
    rw [habs_phi]
    have h1 : q * ((z / Real.pi) * ∫ t in (0 : ℝ)..1, |f t|) ≤ q * ((z / Real.pi) * (Real.pi * c)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hub_c (by positivity)) (by positivity)
    have h2 : q * ((z / Real.pi) * (Real.pi * c)) = U_ * a0 * |y| := by
      simp only [q, c, U_, a0]; field_simp [hl1.ne', hS.ne', hI.ne', Real.pi_pos.ne']
    linarith only [h1, h2]


end AngularRelaxation

/-! ## §3d. Joint hemisphere comparison → `ζ` and cell contradiction -/

section HemisphereAndCell

theorem sr_zeta_of_hemisphere_pair {ι : Type*} [Nonempty ι]
    (l0 l1 l2 φ : ι → ℝ)
    (hpair : ∀ c1 c2 : ι,
      (l0 c1 + l1 c1 + l2 c1 + φ c1) / 4 + (l0 c2 + l1 c2 + l2 c2 - φ c2) / 4 ≤ 1) :
    ∃ ζ : ℝ, ∀ c : ι, |φ c - ζ| ≤ 2 - (l0 c + l1 c + l2 c) := by
  let S : Set ℝ := Set.range (fun c => φ c - (2 - (l0 c + l1 c + l2 c)))
  have hne : S.Nonempty := Set.range_nonempty _
  obtain ⟨c0⟩ := ‹Nonempty ι›
  have hbd : BddAbove S := by
    refine ⟨φ c0 + (2 - (l0 c0 + l1 c0 + l2 c0)), ?_⟩
    rintro _ ⟨c1, rfl⟩
    have := hpair c1 c0
    linarith
  refine ⟨sSup S, fun c => ?_⟩
  rw [abs_le]
  constructor
  · have hle : sSup S ≤ φ c + (2 - (l0 c + l1 c + l2 c)) := by
      apply csSup_le hne
      rintro _ ⟨c1, rfl⟩
      have := hpair c1 c
      linarith
    linarith
  · have hge : φ c - (2 - (l0 c + l1 c + l2 c)) ≤ sSup S :=
      le_csSup hbd ⟨c, rfl⟩
    linarith


end HemisphereAndCell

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
# Contact-Geometry Price Bound — 1D Gaussian Identity & 2D Orthant Probability (ModSrContactGauss1)
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology MeasureTheory ProbabilityTheory Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped RealInnerProductSpace ENNReal

section GaussianHemisphere1

theorem sr_int_x_exp_Ioi (c : ℝ) :
    ∫ x in Ioi c, x * Real.exp (-x ^ 2 / 2) = Real.exp (-c ^ 2 / 2) := by
  have hderiv : ∀ x ∈ Ici c, HasDerivAt (fun t => -Real.exp (-t ^ 2 / 2))
      (x * Real.exp (-x ^ 2 / 2)) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact ((hsq.neg).div_const 2).congr_deriv (by ring)
    exact ((h1.exp).neg).congr_deriv (by ring)
  have hlim : Tendsto (fun t : ℝ => -Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -t ^ 2 / 2) atTop atBot := by
      have ht : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
      exact Tendsto.congr (fun t => by dsimp; ring) (tendsto_neg_atTop_atBot.comp ht)
    simpa using (Real.tendsto_exp_atBot.comp h1).neg
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Ioi c) volume := by
    have hfull : Integrable (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) volume := by
      have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 1) (by norm_num)
      have h' : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Ioi 0) volume := by
        refine h.integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
        dsimp only; simp only [Real.rpow_one]; congr 1; ring
      rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from (Iic_union_Ioi).symm]
      refine IntegrableOn.union ?_ (h'.congr_fun (fun x hx => by dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi)
      have hneg : IntegrableOn (fun x : ℝ => (-x) * Real.exp (-(-x) ^ 2 / 2)) (Iio 0) volume := by
        simpa using h'.comp_neg
      rw [← integrableOn_congr_set_ae Iio_ae_eq_Iic]
      refine hneg.congr_fun (fun x hx => ?_) measurableSet_Iio
      dsimp only; rw [abs_of_neg hx, neg_sq]
    exact (hfull.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])).integrableOn
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  linarith

/-- `∫₀^∞ exp(-a y²) dy = √(π / a) / 2` for `a > 0`. -/
theorem sr_int_exp_neg_mul_sq_Ioi {a : ℝ} (_ha : 0 < a) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-a * y ^ 2) = Real.sqrt (Real.pi / a) / 2 := by
  have h1 := integral_gaussian_Ioi a
  simpa only [div_eq_mul_inv, mul_comm] using h1

/-- **1D Gaussian identity** (Tonelli proof): for every `c ≥ 0`,
`∫ x in Ioi c, (x - c) * exp (-x² / 2) = 2 * ∫ t in 0..1, ∫ x in Ioi (c / √(1 - t²)), gaussianPDFReal 0 1 x`. -/
theorem sr_gauss_1d_id {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in Ioi c, (x - c) * Real.exp (-x ^ 2 / 2) =
      2 * ∫ t in (0 : ℝ)..1, ∫ x in Ioi (c / Real.sqrt (1 - t ^ 2)), gaussianPDFReal 0 1 x := by
  have hgauss_Ioi : ∀ b : ℝ, ∫ x in Ioi b, gaussianPDFReal 0 1 x =
      (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Ioi b, Real.exp (-x ^ 2 / 2) := by
    intro b
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [one_div]
  have hint_exp : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 2)) volume := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only; congr 1; ring
  rcases eq_or_lt_of_le hc with rfl | hc0
  · simp only [sub_zero, zero_div]
    rw [sr_int_x_exp_Ioi 0]
    simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero]
    rw [hgauss_Ioi 0]
    have h0 : ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 2 := by
      have h := sr_int_exp_neg_mul_sq_Ioi (a := 1 / 2) (by norm_num)
      have heq : (fun y : ℝ => Real.exp (-(1 / 2) * y ^ 2)) = fun y : ℝ => Real.exp (-y ^ 2 / 2) := by
        funext y; congr 1; ring
      rw [heq] at h
      rw [h, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
    rw [h0, intervalIntegral.integral_const, sub_zero, one_smul]
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hpi.ne']
  · -- Step 1: LHS = exp(-c²/2) - c * ∫_{Ioi c} exp(-x²/2).
    have hLHS : ∫ x in Ioi c, (x - c) * Real.exp (-x ^ 2 / 2) =
        Real.exp (-c ^ 2 / 2) - c * ∫ x in Ioi c, Real.exp (-x ^ 2 / 2) := by
      have h1 : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Ioi c) volume := by
        have hfull : Integrable (fun x : ℝ => |x| * Real.exp (-x ^ 2 / 2)) volume := by
          have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 1) (by norm_num)
          have h' : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Ioi 0) volume := by
            refine h.integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
            dsimp only; simp only [Real.rpow_one]; congr 1; ring
          rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm]
          refine IntegrableOn.union ?_ (h'.congr_fun (fun x hx => by dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi)
          rw [← integrableOn_congr_set_ae Iio_ae_eq_Iic]
          exact (by simpa using h'.comp_neg : IntegrableOn (fun x : ℝ => (-x) * Real.exp (-(-x) ^ 2 / 2)) (Iio 0) volume).congr_fun
            (fun x hx => by dsimp only; rw [abs_of_neg hx, neg_sq]) measurableSet_Iio
        exact (hfull.mono' (by fun_prop) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])).integrableOn
      have h2 : IntegrableOn (fun x : ℝ => c * Real.exp (-x ^ 2 / 2)) (Ioi c) volume :=
        (hint_exp.const_mul c).integrableOn
      have hsub : (fun x : ℝ => (x - c) * Real.exp (-x ^ 2 / 2)) =
          fun x => x * Real.exp (-x ^ 2 / 2) - c * Real.exp (-x ^ 2 / 2) := by funext x; ring
      rw [hsub, integral_sub h1 h2, sr_int_x_exp_Ioi, integral_const_mul]
    -- Step 2: Tonelli on (0, 1) × (c, ∞) gives RHS = (2 / √(2π)) * ∫_{Ioi c} exp(-x²/2) √(1 - c²/x²).
    have hTon1 : ∫ t in (0 : ℝ)..1, ∫ x in Ioi (c / Real.sqrt (1 - t ^ 2)), gaussianPDFReal 0 1 x =
        (1 / Real.sqrt (2 * Real.pi)) *
          ∫ x in Ioi c, Real.exp (-x ^ 2 / 2) * Real.sqrt (1 - c ^ 2 / x ^ 2) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      simp_rw [hgauss_Ioi]
      rw [integral_const_mul]
      congr 1
      let F : ℝ × ℝ → ℝ := fun p =>
        if c / Real.sqrt (1 - p.1 ^ 2) < p.2 then Real.exp (-p.2 ^ 2 / 2) else 0
      have hF_meas : Measurable F := by
        apply Measurable.ite
        · exact measurableSet_lt (measurable_const.div
            (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_fst.pow_const 2))))
            measurable_snd
        · exact Real.continuous_exp.measurable.comp ((measurable_snd.pow_const 2).neg.div_const 2)
        · exact measurable_const
      have hF_int : Integrable F ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi c))) := by
        have hdom : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * Real.exp (-p.2 ^ 2 / 2))
            ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi c))) :=
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mul_prod hint_exp.integrableOn
        refine hdom.mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
        simp only [F, one_mul, Real.norm_eq_abs]
        split_ifs
        · rw [abs_of_pos (Real.exp_pos _)]
        · rw [abs_zero]; exact (Real.exp_pos _).le
      have hswap := integral_integral_swap (f := fun t x => F (t, x)) hF_int
      have hL : ∫ t in Ioo (0 : ℝ) 1, ∫ x in Ioi c, F (t, x) =
          ∫ t in Ioo (0 : ℝ) 1, ∫ x in Ioi (c / Real.sqrt (1 - t ^ 2)), Real.exp (-x ^ 2 / 2) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        have hst : Real.sqrt (1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [ht.1])
        have hsub : c ≤ c / Real.sqrt (1 - t ^ 2) :=
          le_div_iff₀ (Real.sqrt_pos.mpr h1t) |>.mpr (mul_le_of_le_one_right hc0.le hst)
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases hx : c / Real.sqrt (1 - t ^ 2) < x
        · simp [F, hx, lt_of_le_of_lt hsub hx]
        · simp [F, hx]
      have hR : ∫ x in Ioi c, ∫ t in Ioo (0 : ℝ) 1, F (t, x) =
          ∫ x in Ioi c, Real.exp (-x ^ 2 / 2) * Real.sqrt (1 - c ^ 2 / x ^ 2) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hx0 : 0 < x := lt_trans hc0 hx
        have hcx : 0 < 1 - c ^ 2 / x ^ 2 := by
          rw [sub_pos, div_lt_one (sq_pos_of_pos hx0)]; nlinarith [hx.out, hc0]
        set b := Real.sqrt (1 - c ^ 2 / x ^ 2)
        have hb0 : 0 < b := Real.sqrt_pos.mpr hcx
        have hb1 : b < 1 := by
          calc b = Real.sqrt (1 - c ^ 2 / x ^ 2) := rfl
            _ < Real.sqrt 1 := Real.sqrt_lt_sqrt hcx.le (by
                have : 0 < c ^ 2 / x ^ 2 := div_pos (sq_pos_of_pos hc0) (sq_pos_of_pos hx0)
                linarith)
            _ = 1 := Real.sqrt_one
        have heq : ∀ t ∈ Ioo (0 : ℝ) 1,
            F (t, x) = (Ioo (0 : ℝ) b).indicator (fun _ => Real.exp (-x ^ 2 / 2)) t := by
          intro t ht
          have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
          have hiff : c / Real.sqrt (1 - t ^ 2) < x ↔ t < b := by
            rw [div_lt_iff₀ (Real.sqrt_pos.mpr h1t)]
            constructor
            · intro h
              have hsq : c ^ 2 < x ^ 2 * (1 - t ^ 2) := by
                have := sq_lt_sq' (by nlinarith [hc0, hx0, Real.sqrt_pos.mpr h1t]) h
                rwa [mul_pow, Real.sq_sqrt h1t.le] at this
              have ht2 : t ^ 2 < 1 - c ^ 2 / x ^ 2 := by
                have hdiv : c ^ 2 / x ^ 2 < 1 - t ^ 2 := by
                  rw [div_lt_iff₀ (sq_pos_of_pos hx0)]; linarith
                linarith
              calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.1.le).symm
                _ < Real.sqrt (1 - c ^ 2 / x ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) ht2
            · intro h
              have ht2 : t ^ 2 < 1 - c ^ 2 / x ^ 2 := by
                have := sq_lt_sq' (by linarith [ht.1, hb0]) h
                rwa [Real.sq_sqrt hcx.le] at this
              have hsq : c ^ 2 < x ^ 2 * (1 - t ^ 2) := by
                have h1 : c ^ 2 / x ^ 2 < 1 - t ^ 2 := by linarith
                rwa [div_lt_iff₀ (sq_pos_of_pos hx0), mul_comm] at h1
              calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc0.le).symm
                _ < Real.sqrt (x ^ 2 * (1 - t ^ 2)) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
                _ = x * Real.sqrt (1 - t ^ 2) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx0.le]
          simp only [F, hiff, Set.indicator_apply, Set.mem_Ioo, ht.1, true_and]
        rw [setIntegral_congr_fun measurableSet_Ioo heq,
          setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_right.mpr (Ioo_subset_Ioo le_rfl hb1.le),
          setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
          sub_zero, smul_eq_mul, mul_comm]
      rw [← hL, hswap, hR]
    -- Step 3: Substitute `x = √(c² + y²)` on `(0, ∞)`.
    have hSub1 : ∫ x in Ioi c, Real.exp (-x ^ 2 / 2) * Real.sqrt (1 - c ^ 2 / x ^ 2) =
        ∫ y in Ioi (0 : ℝ), Real.exp (-(c ^ 2 + y ^ 2) / 2) * (y ^ 2 / (c ^ 2 + y ^ 2)) := by
      let g : ℝ → ℝ := fun y => Real.sqrt (c ^ 2 + y ^ 2)
      have hg_img : g '' Ioi (0 : ℝ) = Ioi c := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩
          calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc0.le).symm
            _ < Real.sqrt (c ^ 2 + y ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [hy.out])
        · intro hx
          refine ⟨Real.sqrt (x ^ 2 - c ^ 2), Real.sqrt_pos.mpr (by nlinarith [hx.out, hc0]), ?_⟩
          dsimp only [g]
          rw [Real.sq_sqrt (by nlinarith [hx.out, hc0] : 0 ≤ x ^ 2 - c ^ 2),
            add_sub_cancel, Real.sqrt_sq (lt_trans hc0 hx.out).le]
      have hg_inj : InjOn g (Ioi (0 : ℝ)) := fun y1 hy1 y2 hy2 heq => by
        have hsq := congrArg (· ^ 2) heq
        simp only [g, Real.sq_sqrt (by positivity : 0 ≤ c ^ 2 + y1 ^ 2),
          Real.sq_sqrt (by positivity : 0 ≤ c ^ 2 + y2 ^ 2)] at hsq
        nlinarith [hy1.out, hy2.out]
      have hg_deriv : ∀ y ∈ Ioi (0 : ℝ),
          HasDerivWithinAt g (y / Real.sqrt (c ^ 2 + y ^ 2)) (Ioi 0) y := fun y _ => by
        have h1 : HasDerivAt (fun t : ℝ => c ^ 2 + t ^ 2) (0 + 2 * y ^ (2 - 1)) y :=
          (hasDerivAt_const y (c ^ 2)).add (hasDerivAt_pow 2 y)
        have h2 := h1.sqrt (by positivity : c ^ 2 + y ^ 2 ≠ 0)
        refine h2.hasDerivWithinAt.congr_deriv ?_; ring
      rw [← hg_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hy0 : 0 < y := hy
      have hcy : 0 < c ^ 2 + y ^ 2 := by positivity
      have hsq : Real.sqrt (c ^ 2 + y ^ 2) ^ 2 = c ^ 2 + y ^ 2 := Real.sq_sqrt hcy.le
      have habs : |y / Real.sqrt (c ^ 2 + y ^ 2)| = y / Real.sqrt (c ^ 2 + y ^ 2) :=
        abs_of_pos (div_pos hy0 (Real.sqrt_pos.mpr hcy))
      have hrad : Real.sqrt (1 - c ^ 2 / Real.sqrt (c ^ 2 + y ^ 2) ^ 2) =
          y / Real.sqrt (c ^ 2 + y ^ 2) := by
        rw [hsq, show 1 - c ^ 2 / (c ^ 2 + y ^ 2) = y ^ 2 / (c ^ 2 + y ^ 2) by field_simp; ring,
          Real.sqrt_div (sq_nonneg y), Real.sqrt_sq hy0.le]
      dsimp only [g]
      rw [smul_eq_mul, habs, hrad, hsq]
      calc y / Real.sqrt (c ^ 2 + y ^ 2) *
            (Real.exp (-(c ^ 2 + y ^ 2) / 2) * (y / Real.sqrt (c ^ 2 + y ^ 2)))
          = Real.exp (-(c ^ 2 + y ^ 2) / 2) *
              ((y / Real.sqrt (c ^ 2 + y ^ 2)) * (y / Real.sqrt (c ^ 2 + y ^ 2))) := by ring
        _ = Real.exp (-(c ^ 2 + y ^ 2) / 2) * (y ^ 2 / (c ^ 2 + y ^ 2)) := by
            rw [div_mul_div_comm, ← sq, ← sq, hsq]
    -- Step 4: Evaluate the Laplace/Tonelli integral for `c² / (c² + y²)`.
    have hLap : ∫ y in Ioi (0 : ℝ), Real.exp (-(c ^ 2 + y ^ 2) / 2) * (c ^ 2 / (c ^ 2 + y ^ 2)) =
        c * Real.sqrt (Real.pi / 2) * ∫ u in Ioi c, Real.exp (-u ^ 2 / 2) := by
      let G : ℝ × ℝ → ℝ := fun p =>
        (c ^ 2 / 2) * Real.exp (-(1 + p.2) * (c ^ 2 + p.1 ^ 2) / 2)
      have hG_int : Integrable G ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        have h1 : IntegrableOn (fun y : ℝ => Real.exp (-y ^ 2 / 2)) (Ioi 0) volume := hint_exp.integrableOn
        have h2 : IntegrableOn (fun s : ℝ => (c ^ 2 / 2) * Real.exp (-(1 + s) * c ^ 2 / 2))
            (Ioi 0) volume := by
          have hexp : IntegrableOn (fun s : ℝ => Real.exp (-(c ^ 2 / 2) * s)) (Ioi 0) volume :=
            integrableOn_exp_mul_Ioi (by nlinarith [sq_pos_of_pos hc0] : -(c ^ 2 / 2) < 0) 0
          refine IntegrableOn.congr_fun (hexp.const_mul ((c ^ 2 / 2) * Real.exp (-c ^ 2 / 2)))
            (fun s _ => by rw [mul_assoc, ← Real.exp_add]; congr 2; ring) measurableSet_Ioi
        refine (h1.mul_prod h2).mono' (by unfold G; fun_prop) ?_
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
        simp only [G, Real.norm_eq_abs]
        rw [abs_of_pos (mul_pos (by positivity) (Real.exp_pos _))]
        have hle : -(1 + p.2) * (c ^ 2 + p.1 ^ 2) / 2 ≤ -p.1 ^ 2 / 2 + -(1 + p.2) * c ^ 2 / 2 := by
          have : 0 ≤ p.2 * p.1 ^ 2 / 2 := by have := hp.2.out; positivity
          linarith
        calc (c ^ 2 / 2) * Real.exp (-(1 + p.2) * (c ^ 2 + p.1 ^ 2) / 2)
            ≤ (c ^ 2 / 2) * Real.exp (-p.1 ^ 2 / 2 + -(1 + p.2) * c ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
          _ = Real.exp (-p.1 ^ 2 / 2) * ((c ^ 2 / 2) * Real.exp (-(1 + p.2) * c ^ 2 / 2)) := by
              rw [Real.exp_add]; ring
      have hswap := integral_integral_swap (f := fun y s => G (y, s)) hG_int
      have hL : ∫ y in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), G (y, s) =
          ∫ y in Ioi (0 : ℝ), Real.exp (-(c ^ 2 + y ^ 2) / 2) * (c ^ 2 / (c ^ 2 + y ^ 2)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
        have hcy : 0 < (c ^ 2 + y ^ 2) / 2 := by positivity
        have hint_s : ∫ s in Ioi (0 : ℝ), Real.exp (-((c ^ 2 + y ^ 2) / 2) * s) =
            ((c ^ 2 + y ^ 2) / 2)⁻¹ := by
          have h := integral_exp_neg_mul_rpow zero_lt_one (by positivity : (0 : ℝ) < (c ^ 2 + y ^ 2) / 2)
          simp only [Real.rpow_one, div_one] at h
          rw [h, Real.rpow_neg_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, mul_one]
        have hGeq : ∀ s : ℝ, G (y, s) =
            ((c ^ 2 / 2) * Real.exp (-(c ^ 2 + y ^ 2) / 2)) *
              Real.exp (-((c ^ 2 + y ^ 2) / 2) * s) := fun s => by
          simp only [G]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        simp_rw [hGeq]
        rw [integral_const_mul, hint_s]
        field_simp
      have hR : ∫ s in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), G (y, s) =
          c * Real.sqrt (Real.pi / 2) * ∫ u in Ioi c, Real.exp (-u ^ 2 / 2) := by
        have hinner : ∫ s in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), G (y, s) =
            ∫ s in Ioi (0 : ℝ),
              (c ^ 2 / 2) * Real.exp (-(1 + s) * c ^ 2 / 2) *
                (Real.sqrt (Real.pi / 2) / Real.sqrt (1 + s)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
          have h1s : 0 < 1 + s := by linarith [hs.out]
          have hGeq : ∀ y : ℝ, G (y, s) =
              ((c ^ 2 / 2) * Real.exp (-(1 + s) * c ^ 2 / 2)) *
                Real.exp (-((1 + s) / 2) * y ^ 2) := fun y => by
            simp only [G]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          simp_rw [hGeq]
          rw [integral_const_mul, sr_int_exp_neg_mul_sq_Ioi (by positivity)]
          congr 1
          have hsq : Real.sqrt (Real.pi / ((1 + s) / 2)) / 2 =
              Real.sqrt (Real.pi / 2) / Real.sqrt (1 + s) := by
            rw [show Real.pi / ((1 + s) / 2) = 4 * (Real.pi / 2) / (1 + s) by field_simp [h1s.ne']; ring,
              Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by norm_num]
            ring
          exact hsq
        rw [hinner]
        -- Substitute `u = c * √(1 + s)` on `s ∈ (0, ∞)`.
        let h : ℝ → ℝ := fun s => c * Real.sqrt (1 + s)
        have hh_img : h '' Ioi (0 : ℝ) = Ioi c := by
          ext u; constructor
          · rintro ⟨s, hs, rfl⟩
            have h1 : 1 < Real.sqrt (1 + s) :=
              calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                _ < Real.sqrt (1 + s) := Real.sqrt_lt_sqrt zero_le_one (by linarith [hs.out])
            show c < c * Real.sqrt (1 + s)
            nlinarith
          · intro hu
            refine ⟨u ^ 2 / c ^ 2 - 1, ?_, ?_⟩
            · rw [mem_Ioi, sub_pos, one_lt_div (sq_pos_of_pos hc0)]; nlinarith [hu.out, hc0]
            · simp only [h, add_sub_cancel, Real.sqrt_div (sq_nonneg u),
                Real.sqrt_sq (lt_trans hc0 hu).le, Real.sqrt_sq hc0.le]
              field_simp [hc0.ne']
        have hh_inj : InjOn h (Ioi (0 : ℝ)) := fun s1 hs1 s2 hs2 heq => by
          have h1 : Real.sqrt (1 + s1) = Real.sqrt (1 + s2) := mul_left_cancel₀ hc0.ne' heq
          have h2 := congrArg (· ^ 2) h1
          rw [Real.sq_sqrt (by linarith [hs1.out]), Real.sq_sqrt (by linarith [hs2.out])] at h2
          linarith
        have hh_deriv : ∀ s ∈ Ioi (0 : ℝ),
            HasDerivWithinAt h (c / (2 * Real.sqrt (1 + s))) (Ioi 0) s := fun s hs => by
          have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 s := (hasDerivAt_id s).const_add 1
          have h2 := (h1.sqrt (by linarith [hs.out] : 1 + s ≠ 0)).const_mul c
          refine h2.hasDerivWithinAt.congr_deriv ?_; ring
        rw [← hh_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hh_deriv hh_inj,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have h1s : 0 < 1 + s := by linarith [hs.out]
        have habs : |c / (2 * Real.sqrt (1 + s))| = c / (2 * Real.sqrt (1 + s)) :=
          abs_of_pos (div_pos hc0 (by positivity))
        simp only [h, smul_eq_mul, habs, mul_pow, Real.sq_sqrt h1s.le]
        have heq : -(c ^ 2 * (1 + s)) / 2 = -(1 + s) * c ^ 2 / 2 := by ring
        rw [heq]; ring
      rw [← hL, hswap, hR]
    -- Step 5: Combine Steps 1–4.
    have hSplit : ∫ y in Ioi (0 : ℝ), Real.exp (-(c ^ 2 + y ^ 2) / 2) * (y ^ 2 / (c ^ 2 + y ^ 2)) =
        Real.exp (-c ^ 2 / 2) * Real.sqrt (Real.pi / 2) -
          c * Real.sqrt (Real.pi / 2) * ∫ u in Ioi c, Real.exp (-u ^ 2 / 2) := by
      have hint1 : IntegrableOn (fun y : ℝ => Real.exp (-(c ^ 2 + y ^ 2) / 2)) (Ioi 0) volume := by
        refine (hint_exp.const_mul (Real.exp (-c ^ 2 / 2))).integrableOn.congr_fun
          (fun y _ => by dsimp only; rw [← Real.exp_add]; congr 1; ring) measurableSet_Ioi
      have hint2 : IntegrableOn (fun y : ℝ => Real.exp (-(c ^ 2 + y ^ 2) / 2) * (c ^ 2 / (c ^ 2 + y ^ 2)))
          (Ioi 0) volume := by
        refine hint1.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (by positivity))]
        exact mul_le_of_le_one_right (Real.exp_pos _).le
          ((div_le_one (by positivity)).mpr (by linarith [sq_nonneg y]))
      have heq : EqOn (fun y : ℝ => Real.exp (-(c ^ 2 + y ^ 2) / 2) * (y ^ 2 / (c ^ 2 + y ^ 2)))
          (fun y => Real.exp (-(c ^ 2 + y ^ 2) / 2) -
            Real.exp (-(c ^ 2 + y ^ 2) / 2) * (c ^ 2 / (c ^ 2 + y ^ 2))) (Ioi 0) := fun y _ => by
        have hcy : c ^ 2 + y ^ 2 ≠ 0 := by positivity
        field_simp [hcy]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hint1 hint2, hLap]
      congr 1
      have h0 : ∫ y in Ioi (0 : ℝ), Real.exp (-(c ^ 2 + y ^ 2) / 2) =
          Real.exp (-c ^ 2 / 2) * ∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2 / 2) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ => by rw [← Real.exp_add]; congr 1; ring
      rw [h0]
      have hg0 : ∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2 / 2) = Real.sqrt (Real.pi / 2) := by
        have h := sr_int_exp_neg_mul_sq_Ioi (a := 1 / 2) (by norm_num)
        have heq' : (fun y : ℝ => Real.exp (-(1 / 2) * y ^ 2)) = fun y => Real.exp (-y ^ 2 / 2) := by
          funext y; congr 1; ring
        rw [heq'] at h
        rw [h, show Real.pi / (1 / 2 : ℝ) = 4 * (Real.pi / 2) by ring,
          Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
        ring
      rw [hg0]
    rw [hLHS, hTon1, hSub1, hSplit]
    have hsqrt : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
      rw [show (2 : ℝ) * Real.pi = 4 * (Real.pi / 2) by ring,
        Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    rw [hsqrt]
    have hpos : Real.sqrt (Real.pi / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hpos]

/-- Extension of `sr_gauss_1d_id` to all `c : ℝ` for `max (x - c) 0 - max (-x - c) 0`. -/
theorem sr_gauss_1d_max_diff (c : ℝ) :
    Real.sqrt (2 * Real.pi) *
      ∫ x in Ioi (0 : ℝ), (max (x - c) 0 - max (-x - c) 0) ∂(gaussianReal 0 1) =
      2 * ∫ t in (0 : ℝ)..1, (gaussianReal 0 1 (Ioi (c / Real.sqrt (1 - t ^ 2)))).toReal := by
  have hmeas_Ioi : ∀ b : ℝ, (gaussianReal 0 1 (Ioi b)).toReal =
      ∫ x in Ioi b, gaussianPDFReal 0 1 x := fun b => by
    rw [gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ => gaussianPDFReal_nonneg 0 1 x)]
  simp_rw [hmeas_Ioi]
  have hLHS_eq : Real.sqrt (2 * Real.pi) *
      ∫ x in Ioi (0 : ℝ), (max (x - c) 0 - max (-x - c) 0) ∂(gaussianReal 0 1) =
      ∫ x in Ioi (0 : ℝ), (max (x - c) 0 - max (-x - c) 0) * Real.exp (-x ^ 2 / 2) := by
    rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul one_ne_zero,
      ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · simp only [Set.indicator_of_mem hx, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
      have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hpi]
    · simp [Set.indicator_of_notMem hx]
  rw [hLHS_eq]
  rcases le_or_gt 0 c with hc | hc
  · have heq : ∫ x in Ioi (0 : ℝ), (max (x - c) 0 - max (-x - c) 0) * Real.exp (-x ^ 2 / 2) =
        ∫ x in Ioi c, (x - c) * Real.exp (-x ^ 2 / 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Set.indicator_apply, mem_Ioi]
      by_cases hxc : c < x
      · have hx0 : 0 < x := lt_of_le_of_lt hc hxc
        simp [hx0, hxc, max_eq_left (by linarith : (0 : ℝ) ≤ x - c),
          max_eq_right (by linarith : -x - c ≤ 0)]
      · by_cases hx0 : 0 < x
        · simp [hx0, hxc, max_eq_right (by linarith : x - c ≤ 0),
            max_eq_right (by linarith : -x - c ≤ 0)]
        · simp [hx0, hxc]
    rw [heq, sr_gauss_1d_id hc]
  · set d := -c with hd
    have hd0 : 0 < d := by linarith
    have heq : ∫ x in Ioi (0 : ℝ), (max (x - c) 0 - max (-x - c) 0) * Real.exp (-x ^ 2 / 2) =
        2 - ∫ x in Ioi d, (x - d) * Real.exp (-x ^ 2 / 2) := by
      have hsub : ∀ x ∈ Ioi (0 : ℝ),
          (max (x - c) 0 - max (-x - c) 0) * Real.exp (-x ^ 2 / 2) =
            2 * (x * Real.exp (-x ^ 2 / 2)) -
              (Ioi d).indicator (fun t => (t - d) * Real.exp (-t ^ 2 / 2)) x := by
        intro x hx
        simp only [Set.indicator_apply, mem_Ioi]
        by_cases hxd : d < x
        · rw [ite_eq_left_iff.mpr (fun h => absurd hxd h), max_eq_left (by linarith [hx.out]), max_eq_right (by linarith)]; ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hxd), max_eq_left (by linarith [hx.out]), max_eq_left (by linarith)]; ring
      have hint1 : IntegrableOn (fun x : ℝ => 2 * (x * Real.exp (-x ^ 2 / 2))) (Ioi 0) volume := by
        have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 1) (by norm_num)
        refine (h.const_mul 2).integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
        simp only [Real.rpow_one]; ring_nf
      have hint2 : IntegrableOn ((Ioi d).indicator (fun t : ℝ => (t - d) * Real.exp (-t ^ 2 / 2)))
          (Ioi 0) volume := by
        have h1 : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2 / 2)) (Ioi d) volume := by
          have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 1) (by norm_num)
          exact (h.integrableOn.mono_set (Ioi_subset_Ioi hd0.le)).congr_fun
            (fun x _ => by simp only [Real.rpow_one]; congr 1; ring) measurableSet_Ioi
        have h2 : IntegrableOn (fun t : ℝ => d * Real.exp (-t ^ 2 / 2)) (Ioi d) volume :=
          ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
            (ae_of_all _ fun x => by congr 1; ring)).const_mul d |>.integrableOn
        have hsub' : IntegrableOn (fun t : ℝ => (t - d) * Real.exp (-t ^ 2 / 2)) (Ioi d) volume :=
          (h1.sub h2).congr_fun (fun t _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
        exact (hsub'.integrable_indicator measurableSet_Ioi).integrableOn
      rw [setIntegral_congr_fun measurableSet_Ioi hsub, integral_sub hint1 hint2,
        integral_const_mul, sr_int_x_exp_Ioi 0,
        setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Ioi_subset_Ioi hd0.le)]
      norm_num
    have hsym : ∀ b : ℝ, ∫ x in Ioi (-b), gaussianPDFReal 0 1 x =
        1 - ∫ x in Ioi b, gaussianPDFReal 0 1 x := by
      intro b
      have htot : ∫ x : ℝ, gaussianPDFReal 0 1 x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
      have hint_pdf : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
      have hsplit : ∫ x : ℝ, gaussianPDFReal 0 1 x =
          (∫ x in Iic b, gaussianPDFReal 0 1 x) + ∫ x in Ioi b, gaussianPDFReal 0 1 x := by
        rw [← integral_add_compl measurableSet_Iic hint_pdf, compl_Iic]
      have hneg : ∫ x in Iic b, gaussianPDFReal 0 1 x = ∫ x in Ioi (-b), gaussianPDFReal 0 1 x := by
        have h := integral_comp_neg_Ioi (c := -b) (f := gaussianPDFReal 0 1)
        simp only [neg_neg] at h
        rw [← h]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        simp only [gaussianPDFReal, sub_zero, neg_sq]
      linarith
    have hsym_t : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        ∫ x in Ioi (c / Real.sqrt (1 - t ^ 2)), gaussianPDFReal 0 1 x =
          1 - ∫ x in Ioi (d / Real.sqrt (1 - t ^ 2)), gaussianPDFReal 0 1 x := fun t _ => by
      rw [show c / Real.sqrt (1 - t ^ 2) = -(d / Real.sqrt (1 - t ^ 2)) by simp only [d]; ring]
      exact hsym _
    have hint_rhs : IntervalIntegrable
        (fun t => ∫ x in Ioi (d / Real.sqrt (1 - t ^ 2)), gaussianPDFReal 0 1 x) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
      · have hanti : Antitone (fun b : ℝ => (gaussianReal 0 1 (Ioi b)).toReal) :=
          fun a b hab => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ioi_subset_Ioi hab))
        have hmeas : Measurable (fun t : ℝ => (gaussianReal 0 1 (Ioi (d / Real.sqrt (1 - t ^ 2)))).toReal) :=
          hanti.measurable.comp (measurable_const.div
            (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2))))
        exact hmeas.aestronglyMeasurable.congr (ae_of_all _ fun t => hmeas_Ioi _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
        rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi
          (fun x _ => gaussianPDFReal_nonneg 0 1 x)), ← hmeas_Ioi]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    rw [heq, sr_gauss_1d_id hd0.le, intervalIntegral.integral_congr hsym_t,
      intervalIntegral.integral_sub intervalIntegrable_const hint_rhs,
      intervalIntegral.integral_const]
    simp; ring

/-- Standard 3D Gaussian mapped by two orthonormal directions is `gaussianReal 0 1 × gaussianReal 0 1`. -/
theorem sr_stdGaussian_map_ortho2 {e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin 3))).map (fun u => (⟪u, e₁⟫, ⟪u, e₂⟫)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (innerSL ℝ e₁).prod (innerSL ℝ e₂)
  have hL : (fun u : EuclideanSpace ℝ (Fin 3) => (⟪u, e₁⟫, ⟪u, e₂⟫)) = L := by
    ext u <;> simp [L, real_inner_comm]
  rw [hL]
  apply Measure.ext_of_charFunDual
  ext f
  set a := f (1, 0)
  set b := f (0, 1)
  have hf_eq : ∀ p : ℝ × ℝ, f p = a * p.1 + b * p.2 := fun p => by
    have : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul]; simp [a, b, mul_comm]
  have hfL : ∀ u : EuclideanSpace ℝ (Fin 3), f (L u) = ⟪a • e₁ + b • e₂, u⟫ := fun u => by
    rw [hf_eq (L u), inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp [L, real_inner_comm]
  rw [charFunDual_apply, integral_map L.continuous.aemeasurable (by fun_prop)]
  simp_rw [hfL]
  have hcf : ∫ x, Complex.exp ((⟪a • e₁ + b • e₂, x⟫ : ℂ) * Complex.I)
      ∂stdGaussian (EuclideanSpace ℝ (Fin 3)) =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin 3))) (a • e₁ + b • e₂) := by
    rw [charFun_apply]; congr 1; funext x; rw [real_inner_comm]
  rw [hcf, charFun_stdGaussian]
  have hnorm : ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, h1, h2, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, h12]
    ring
  rw [show ((‖a • e₁ + b • e₂‖ : ℂ) ^ 2) = ((‖a • e₁ + b • e₂‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    hnorm, charFunDual_apply]
  have hprod : ∫ p : ℝ × ℝ, Complex.exp ((f p : ℂ) * Complex.I)
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      (∫ x : ℝ, Complex.exp ((a * x : ℂ) * Complex.I) ∂gaussianReal 0 1) *
        (∫ y : ℝ, Complex.exp ((b * y : ℂ) * Complex.I) ∂gaussianReal 0 1) := by
    rw [← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only; rw [hf_eq p, ← Complex.exp_add]; push_cast; ring_nf
  rw [hprod]
  have h1d : ∀ c : ℝ, ∫ x : ℝ, Complex.exp ((c * x : ℂ) * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-(c ^ 2 / 2)) := fun c => by
    have h := charFun_gaussianReal (μ := 0) (v := 1) c
    rw [charFun_apply_real] at h
    simpa [mul_comm] using h
  rw [h1d a, h1d b, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **2D Gaussian orthant probability** (polar coordinates): for nonzero `v₁, v₂ ∈ ℝ³`,
`ℙ_{u ~ N(0,I₃)}(⟪u, v₁⟫ ≥ 0 ∧ ⟪u, v₂⟫ ≥ 0) = (π - arccos(⟪v₁, v₂⟫ / (‖v₁‖ ‖v₂‖))) / (2π)`. -/
theorem sr_gaussian_orthant_prob {v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    (h1 : v₁ ≠ 0) (h2 : v₂ ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin 3)) {u | 0 ≤ ⟪u, v₁⟫ ∧ 0 ≤ ⟪u, v₂⟫}).toReal =
      (Real.pi - Real.arccos (⟪v₁, v₂⟫ / (‖v₁‖ * ‖v₂‖))) / (2 * Real.pi) := by
  have hn1 : 0 < ‖v₁‖ := norm_pos_iff.mpr h1
  have hn2 : 0 < ‖v₂‖ := norm_pos_iff.mpr h2
  set e₁ := ‖v₁‖⁻¹ • v₁
  have he1 : ‖e₁‖ = 1 := by simp [e₁, norm_smul, inv_mul_cancel₀ hn1.ne']
  set u₂ := ‖v₂‖⁻¹ • v₂
  have hu2 : ‖u₂‖ = 1 := by simp [u₂, norm_smul, inv_mul_cancel₀ hn2.ne']
  set c := ⟪e₁, u₂⟫
  have hc_eq : c = ⟪v₁, v₂⟫ / (‖v₁‖ * ‖v₂‖) := by
    simp only [c, e₁, u₂, real_inner_smul_left, real_inner_smul_right]; field_simp
  rw [← hc_eq]
  have hc_abs : |c| ≤ 1 := by
    have := abs_real_inner_le_norm e₁ u₂; rwa [he1, hu2, mul_one] at this
  set θ := Real.arccos c
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg c
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi c
  have hcos : Real.cos θ = c := Real.cos_arccos (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2
  set w := u₂ - c • e₁
  have hw_perp : ⟪e₁, w⟫ = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he1]; ring
  have hw_norm : ‖w‖ = Real.sin θ := by
    have hsq : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
      rw [norm_sub_sq_real, hu2, norm_smul, he1, Real.norm_eq_abs, mul_one, sq_abs,
        real_inner_smul_right, show ⟪u₂, e₁⟫ = c from real_inner_comm _ _, Real.sin_sq, hcos]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi)
      (by norm_num : 2 ≠ 0)).mp hsq
  have hset : {u : EuclideanSpace ℝ (Fin 3) | 0 ≤ ⟪u, v₁⟫ ∧ 0 ≤ ⟪u, v₂⟫} =
      {u | 0 ≤ ⟪u, e₁⟫ ∧ 0 ≤ ⟪u, u₂⟫} := by
    ext u; simp only [Set.mem_setOf_eq, e₁, u₂, real_inner_smul_right,
      mul_nonneg_iff_of_pos_left (inv_pos.mpr hn1),
      mul_nonneg_iff_of_pos_left (inv_pos.mpr hn2)]
  rw [hset]
  by_cases hw0 : w = 0
  · have hsin0 : Real.sin θ = 0 := by rw [← hw_norm, hw0, norm_zero]
    have hc1 : c = 1 ∨ c = -1 := by
      have := Real.sin_sq_add_cos_sq θ; rw [hsin0, hcos] at this
      rcases sq_eq_one_iff.mp (by linarith : c ^ 2 = 1) with h | h <;> [left; right] <;> exact h
    have hu2_eq : u₂ = c • e₁ := sub_eq_zero.mp hw0
    have hmap1 : (stdGaussian (EuclideanSpace ℝ (Fin 3))).map (innerSL ℝ e₁) = gaussianReal 0 1 := by
      rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
      simp [he1]
    rcases hc1 with hc1 | hc1
    · simp only [θ, hc1, Real.arccos_one, sub_zero, hu2_eq, one_smul]
      rw [show Real.pi / (2 * Real.pi) = 1 / 2 by field_simp [Real.pi_pos.ne']]
      have : {u : EuclideanSpace ℝ (Fin 3) | 0 ≤ ⟪u, e₁⟫ ∧ 0 ≤ ⟪u, e₁⟫} =
          (innerSL ℝ e₁) ⁻¹' Ici 0 := by ext u; simp [real_inner_comm]
      rw [this, ← Measure.map_apply (innerSL ℝ e₁).continuous.measurable measurableSet_Ici, hmap1,
        gaussianReal_apply_eq_integral _ one_ne_zero,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun x _ => gaussianPDFReal_nonneg 0 1 x),
        ← setIntegral_congr_set Ioi_ae_eq_Ici]
      have h0 : ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 2 := by
        have h := sr_int_exp_neg_mul_sq_Ioi (a := 1 / 2) (by norm_num)
        rw [show (fun y : ℝ => Real.exp (-(1 / 2) * y ^ 2)) = fun y => Real.exp (-y ^ 2 / 2) from
          funext fun y => by congr 1; ring] at h
        rw [h, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
      have hpdf : ∫ x in Ioi (0 : ℝ), gaussianPDFReal 0 1 x =
          (1 / Real.sqrt (2 * Real.pi)) * ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
          simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, one_div]
      rw [hpdf, h0]; field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']
    · simp only [θ, hc1, Real.arccos_neg_one, sub_self, zero_div, hu2_eq, neg_smul, one_smul]
      have : {u : EuclideanSpace ℝ (Fin 3) | 0 ≤ ⟪u, e₁⟫ ∧ 0 ≤ ⟪u, -e₁⟫} =
          (innerSL ℝ e₁) ⁻¹' {0} := by
        ext u; simp only [Set.mem_setOf_eq, mem_preimage, mem_singleton_iff, inner_neg_right,
          innerSL_apply_apply, real_inner_comm e₁]; constructor
        · intro h; linarith
        · intro h; exact ⟨by linarith, by linarith⟩
      rw [this, ← Measure.map_apply (innerSL ℝ e₁).continuous.measurable (measurableSet_singleton 0),
        hmap1, gaussianReal_apply_eq_integral _ one_ne_zero,
        Measure.restrict_singleton, measure_singleton, zero_smul, integral_zero_measure,
        ENNReal.ofReal_zero, ENNReal.toReal_zero]
  · set e₂ := ‖w‖⁻¹ • w
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have he2 : ‖e₂‖ = 1 := by simp [e₂, norm_smul, inv_mul_cancel₀ hwn.ne']
    have hθlt : θ < Real.pi := by
      refine lt_of_le_of_ne hθpi fun h => ?_
      have : Real.sin θ = 0 := by rw [h, Real.sin_pi]
      linarith [hw_norm]
    have h12 : ⟪e₁, e₂⟫ = 0 := by simp [e₂, inner_smul_right, hw_perp]
    have hu2_eq : u₂ = Real.cos θ • e₁ + Real.sin θ • e₂ := by
      simp only [e₂, hw_norm, smul_smul, mul_inv_cancel₀ (hw_norm ▸ hwn).ne', one_smul, w, hcos]
      abel
    let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ Real.cos θ * p.1 + Real.sin θ * p.2}
    have hS_meas : MeasurableSet S :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const
          ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))
    have hpre : {u : EuclideanSpace ℝ (Fin 3) | 0 ≤ ⟪u, e₁⟫ ∧ 0 ≤ ⟪u, u₂⟫} =
        (fun u => (⟪u, e₁⟫, ⟪u, e₂⟫)) ⁻¹' S := by
      ext u; simp only [mem_ofPred_eq, mem_preimage, S, hu2_eq, inner_add_right,
        real_inner_smul_right]
    have hmap_meas : Measurable (fun u : EuclideanSpace ℝ (Fin 3) => (⟪u, e₁⟫, ⟪u, e₂⟫)) :=
      ((continuous_id.inner continuous_const).measurable).prodMk
        ((continuous_id.inner continuous_const).measurable)
    rw [hpre, ← Measure.map_apply hmap_meas hS_meas, sr_stdGaussian_map_ortho2 he1 he2 h12]
    -- Compute `((gaussianReal 0 1).prod (gaussianReal 0 1) S).toReal` in polar coordinates.
    have hprod_eq : (((gaussianReal 0 1).prod (gaussianReal 0 1)) S).toReal =
        ∫ p in S, (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
      change Measure.real ((gaussianReal 0 1).prod (gaussianReal 0 1)) S = _
      rw [← integral_indicator_one hS_meas, ← integral_indicator hS_meas]
      have hint_ind : Integrable (S.indicator (1 : ℝ × ℝ → ℝ))
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
        (integrable_const (1 : ℝ)).indicator hS_meas
      have hint_vol : Integrable (S.indicator (fun p : ℝ × ℝ =>
          (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))) (volume.prod volume) := by
        have h1d : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
        refine (h1d.mul_prod h1d).indicator hS_meas |>.congr (ae_of_all _ fun p => ?_)
        by_cases hp : p ∈ S
        · simp only [Set.indicator_of_mem hp, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
          have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
            rw [← mul_inv, ← sq, Real.sq_sqrt (by positivity)]
          calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.1 ^ 2 / 2) *
                ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.2 ^ 2 / 2))
              = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
                  (Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) := by ring
            _ = (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
                rw [hsq, ← Real.exp_add]; congr 2; ring
        · simp [Set.indicator_of_notMem hp]
      rw [integral_prod _ hint_ind, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        integral_prod _ hint_vol]
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only; rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_smul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hxy : (x, y) ∈ S
      · simp only [Set.indicator_of_mem hxy, Pi.one_apply, smul_eq_mul, mul_one,
          gaussianPDFReal, NNReal.coe_one, sub_zero]
        have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
          rw [← mul_inv, ← sq, Real.sq_sqrt (by positivity)]
        calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2))
            = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
                (Real.exp (-x ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) := by ring
          _ = (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
              rw [hsq, ← Real.exp_add]; congr 2; ring
      · simp [Set.indicator_of_notMem hxy]
    rw [hprod_eq, ← integral_indicator hS_meas, ← integral_comp_polarCoord_symm]
    have hpol : ∀ q : ℝ × ℝ, q ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi →
        q.1 • S.indicator (fun p => (2 * Real.pi)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))
          (polarCoord.symm q) =
          (q.1 * Real.exp (-q.1 ^ 2 / 2)) *
            ((Icc (θ - Real.pi / 2) (Real.pi / 2)).indicator (fun _ => (2 * Real.pi)⁻¹) q.2) := by
      intro q hq
      have hr : 0 < q.1 := hq.1
      have hα1 : -Real.pi < q.2 := hq.2.1
      have hα2 : q.2 < Real.pi := hq.2.2
      simp only [polarCoord_symm_apply, smul_eq_mul, Set.indicator_apply, S, mem_setOf_eq, mem_Icc]
      have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
        have := Real.cos_sq_add_sin_sq q.2; nlinarith
      have hcos_sub : Real.cos θ * (q.1 * Real.cos q.2) + Real.sin θ * (q.1 * Real.sin q.2) =
          q.1 * Real.cos (q.2 - θ) := by
        rw [Real.cos_sub]; ring
      have hiff : (0 ≤ q.1 * Real.cos q.2 ∧ 0 ≤ Real.cos θ * (q.1 * Real.cos q.2) +
          Real.sin θ * (q.1 * Real.sin q.2)) ↔ θ - Real.pi / 2 ≤ q.2 ∧ q.2 ≤ Real.pi / 2 := by
        rw [hcos_sub, mul_nonneg_iff_of_pos_left hr, mul_nonneg_iff_of_pos_left hr]
        constructor
        · rintro ⟨hc1, hc2⟩
          have h1' : -Real.pi / 2 ≤ q.2 ∧ q.2 ≤ Real.pi / 2 := by
            by_contra hcon; push Not at hcon
            rcases lt_or_ge q.2 (-Real.pi / 2) with hlt | hge
            · have : Real.cos q.2 < 0 := by
                rw [← Real.cos_neg]; exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
              linarith
            · have hgt : Real.pi / 2 < q.2 := hcon hge
              have : Real.cos q.2 < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
              linarith
          have h2' : θ - Real.pi / 2 ≤ q.2 := by
            by_contra hlt; push Not at hlt
            have : Real.cos (q.2 - θ) < 0 := by
              rw [← Real.cos_neg]
              exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [h1'.1, hθlt])
            linarith
          exact ⟨h2', h1'.2⟩
        · rintro ⟨hlo, hhi⟩
          exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, hhi⟩,
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩⟩
      by_cases hmem : θ - Real.pi / 2 ≤ q.2 ∧ q.2 ≤ Real.pi / 2
      · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hmem) h),
          ite_eq_left_iff.mpr (fun h => absurd hmem h), hsq]; ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hmem),
          ite_eq_right_iff.mpr (fun h => absurd h hmem), mul_zero, mul_zero]
    rw [polarCoord_target, setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpol,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      setIntegral_prod_mul (f := fun r => r * Real.exp (-r ^ 2 / 2))
        (g := (Icc (θ - Real.pi / 2) (Real.pi / 2)).indicator (fun _ => (2 * Real.pi)⁻¹)),
      sr_int_x_exp_Ioi 0,
      setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr (Icc_subset_Ioo (by linarith [hθ0, Real.pi_pos]) (by linarith [Real.pi_pos])),
      setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, one_mul]
    ring

end GaussianHemisphere1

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
# Contact-Geometry Price Bound — 3D Hemisphere Width Formulas & Limits (ModSrContactGauss2)
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology MeasureTheory ProbabilityTheory Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped RealInnerProductSpace ENNReal

section GaussianHemisphere2

noncomputable def srE0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- Positive-hemisphere Gaussian width integral `w₊(T)`. -/
noncomputable def srHalfWidthPos (T : Finset (EuclideanSpace ℝ (Fin 3)))
    (hT : T.Nonempty) : ℝ :=
  Real.sqrt (2 * Real.pi) *
    ∫ u in {u : EuclideanSpace ℝ (Fin 3) | 0 < u 0}, support T hT u ∂stdGaussian (EuclideanSpace ℝ (Fin 3))

/-- Negative-hemisphere Gaussian width integral `w₋(T)`. -/
noncomputable def srHalfWidthNeg (T : Finset (EuclideanSpace ℝ (Fin 3)))
    (hT : T.Nonempty) : ℝ :=
  Real.sqrt (2 * Real.pi) *
    ∫ u in {u : EuclideanSpace ℝ (Fin 3) | u 0 < 0}, support T hT u ∂stdGaussian (EuclideanSpace ℝ (Fin 3))

theorem sr_e0_norm : ‖srE0‖ = 1 := by simp [srE0]

theorem sr_inner_e0 (u : EuclideanSpace ℝ (Fin 3)) : ⟪u, srE0⟫ = u 0 := by
  simp [srE0, EuclideanSpace.inner_single_right]

theorem sr_measure_zero_coord0 :
    stdGaussian (EuclideanSpace ℝ (Fin 3)) {u | u 0 = 0} = 0 := by
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin 3))).map (innerSL ℝ srE0) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [sr_e0_norm]
  have hpre : {u : EuclideanSpace ℝ (Fin 3) | u 0 = 0} = (innerSL ℝ srE0) ⁻¹' {0} := by
    ext u; simp [real_inner_comm, sr_inner_e0]
  rw [hpre, ← Measure.map_apply (innerSL ℝ srE0).continuous.measurable (measurableSet_singleton 0),
    hmap, gaussianReal_apply_eq_integral _ one_ne_zero,
    Measure.restrict_singleton, measure_singleton, zero_smul, integral_zero_measure,
    ENNReal.ofReal_zero]

theorem sr_meas_coord0 : Measurable (fun u : EuclideanSpace ℝ (Fin 3) => u 0) :=
  (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable

/-- `w₊(T) + w₋(T) = (dist p₁ p₂ + dist p₀ p₂ + dist p₀ p₁) / 2`. -/
theorem sr_halfWidth_add (p0 p1 p2 : EuclideanSpace ℝ (Fin 3)) :
    srHalfWidthPos {p0, p1, p2} (Finset.insert_nonempty _ _) +
      srHalfWidthNeg {p0, p1, p2} (Finset.insert_nonempty _ _) =
      (dist p1 p2 + dist p0 p2 + dist p0 p1) / 2 := by
  set T : Finset (EuclideanSpace ℝ (Fin 3)) := {p0, p1, p2}
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  let P : Set (EuclideanSpace ℝ (Fin 3)) := {u | 0 < u 0}
  let N : Set (EuclideanSpace ℝ (Fin 3)) := {u | u 0 < 0}
  have hneg : MeasurableSet N := measurableSet_lt sr_meas_coord0 measurable_const
  have hdisj : Disjoint P N := Set.disjoint_left.mpr fun u hu1 hu2 => by linarith [hu1.out, hu2.out]
  have hunion : ((P ∪ N : Set (EuclideanSpace ℝ (Fin 3))) : Set _) =ᵐ[stdGaussian _] univ := by
    rw [ae_eq_univ, Set.compl_union]
    have hsub : Pᶜ ∩ Nᶜ ⊆ {u | u 0 = 0} := by
      rintro u ⟨h1, h2⟩; simp only [P, N, mem_compl_iff, mem_ofPred_eq, not_lt] at h1 h2
      show u 0 = 0; linarith
    exact measure_mono_null hsub sr_measure_zero_coord0
  have hint := integrable_support T hT
  unfold srHalfWidthPos srHalfWidthNeg
  rw [← mul_add, ← setIntegral_union hdisj hneg hint.integrableOn hint.integrableOn,
    setIntegral_congr_set hunion, setIntegral_univ]
  have hm := meanWidth_triangle p0 p1 p2
  unfold meanWidth at hm
  linarith [dist_comm p0 p1, dist_comm p1 p2, dist_comm p2 p0]

/-- Limit `meanWidth (insert (-M • e₀) T) - M → w₊(T)` as `M → ∞` (when `0 ∈ T`). -/
theorem sr_tendsto_halfWidthPos {T : Finset (EuclideanSpace ℝ (Fin 3))} (h0 : 0 ∈ T) :
    Tendsto (fun M : ℝ =>
      meanWidth (insert (-(M • srE0)) T) (Finset.insert_nonempty _ _) - M) atTop
      (𝓝 (srHalfWidthPos T ⟨0, h0⟩)) := by
  have hT : T.Nonempty := ⟨0, h0⟩
  have hpos : MeasurableSet {u : EuclideanSpace ℝ (Fin 3) | 0 < u 0} :=
    measurableSet_lt measurable_const sr_meas_coord0
  have heq : ∀ M : ℝ, 0 ≤ M →
      meanWidth (insert (-(M • srE0)) T) (Finset.insert_nonempty _ _) - M =
        Real.sqrt (2 * Real.pi) *
          ∫ u, (max (-M * u 0) (support T hT u) - max 0 (-M * u 0)) ∂stdGaussian _ := by
    intro M hM
    have hM_eq : M = meanWidth {0, -(M • srE0)} (Finset.insert_nonempty _ _) := by
      rw [meanWidth_pair, dist_zero_left, norm_neg, norm_smul, sr_e0_norm, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hM]
    conv_lhs => arg 2; rw [hM_eq]
    unfold meanWidth
    rw [← mul_sub, ← integral_sub (integrable_support _ _) (integrable_support _ _)]
    congr 1; refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [show support (insert (-(M • srE0)) T) (Finset.insert_nonempty _ _) u =
        max ⟪u, -(M • srE0)⟫ (support T hT u) by convert support_insert T hT (-(M • srE0)) u]
    simp only [support, Finset.sup'_insert (Finset.singleton_nonempty _),
      Finset.sup'_singleton, inner_zero_right, inner_neg_right, real_inner_smul_right, sr_inner_e0]
    ring_nf
  unfold srHalfWidthPos
  rw [← integral_indicator hpos]
  refine Filter.Tendsto.congr' ?_ (tendsto_const_nhds.mul
    (tendsto_integral_filter_of_dominated_convergence (support T hT)
      (F := fun M u => max (-M * u 0) (support T hT u) - max 0 (-M * u 0)) ?_ ?_
      (integrable_support T hT) ?_))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM; exact (heq M hM).symm
  · exact .of_forall fun M =>
      ((((IsGaussian.integrable_fun_id (μ := stdGaussian _)).inner_const (-(M • srE0)) |>.sup
          (integrable_support T hT)).sub ((integrable_const (0 : ℝ)).sup
          ((IsGaussian.integrable_fun_id (μ := stdGaussian _)).inner_const (-(M • srE0))))).aestronglyMeasurable.congr
          (ae_of_all _ fun u => by simp [inner_neg_right, real_inner_smul_right, sr_inner_e0]))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    refine ae_of_all _ fun u => ?_
    have hs := support_nonneg_of_zero_mem h0 u
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
      (max_le (hs.trans (le_max_right _ _)) (le_max_left _ _)))]
    rcases le_total 0 (-M * u 0) with h | h
    · rw [max_eq_right h]; exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
    · rw [max_eq_left h, max_eq_right (h.trans hs)]; linarith
  · have hae : ∀ᵐ u ∂stdGaussian (EuclideanSpace ℝ (Fin 3)), u 0 ≠ 0 := by
      rw [ae_iff]; simpa using sr_measure_zero_coord0
    filter_upwards [hae] with u hu
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · rw [Set.indicator_of_notMem (show u ∉ {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} by
        simp [not_lt.mpr hlt.le])]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (max 0 (support T hT u / (-u 0)))] with M hM
      have hM0 : 0 ≤ M := (le_max_left _ _).trans hM
      have hMu : support T hT u ≤ -M * u 0 := by
        have h1 := (le_max_right _ _).trans hM
        have h2 := (div_le_iff₀ (show 0 < -u 0 by linarith)).mp h1
        linarith
      rw [max_eq_left hMu, max_eq_right (by nlinarith), sub_self]
    · rw [Set.indicator_of_mem (show u ∈ {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} from hgt)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
      have hMu : -M * u 0 ≤ 0 := by nlinarith
      rw [max_eq_right (hMu.trans (support_nonneg_of_zero_mem h0 u)), max_eq_left hMu, sub_zero]

/-- Limit `meanWidth (insert (M • e₀) T) - M → w₋(T)` as `M → ∞` (when `0 ∈ T`). -/
theorem sr_tendsto_halfWidthNeg {T : Finset (EuclideanSpace ℝ (Fin 3))} (h0 : 0 ∈ T) :
    Tendsto (fun M : ℝ =>
      meanWidth (insert (M • srE0) T) (Finset.insert_nonempty _ _) - M) atTop
      (𝓝 (srHalfWidthNeg T ⟨0, h0⟩)) := by
  let negIso : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := LinearIsometryEquiv.neg ℝ
  have h0' : 0 ∈ T.image negIso := Finset.mem_image.mpr ⟨0, h0, map_zero _⟩
  have hlim := sr_tendsto_halfWidthPos h0'
  have heq : ∀ M : ℝ,
      meanWidth (insert (-(M • srE0)) (T.image negIso)) (Finset.insert_nonempty _ _) =
        meanWidth (insert (M • srE0) T) (Finset.insert_nonempty _ _) := fun M => by
    have h1 := meanWidth_linearIsometry negIso.toLinearIsometry (insert (M • srE0) T)
      (Finset.insert_nonempty _ _)
    simpa [negIso, Finset.image_insert] using h1
  have hW : srHalfWidthPos (T.image negIso) ⟨0, h0'⟩ = srHalfWidthNeg T ⟨0, h0⟩ := by
    unfold srHalfWidthPos srHalfWidthNeg
    congr 1
    have hmp : MeasurePreserving negIso (stdGaussian _) (stdGaussian _) :=
      ⟨negIso.continuous.measurable, stdGaussian_map negIso⟩
    have hpos : MeasurableSet {u : EuclideanSpace ℝ (Fin 3) | 0 < u 0} :=
      measurableSet_lt measurable_const sr_meas_coord0
    have hneg : MeasurableSet {u : EuclideanSpace ℝ (Fin 3) | u 0 < 0} :=
      measurableSet_lt sr_meas_coord0 measurable_const
    rw [← integral_indicator hpos, ← integral_indicator hneg,
      ← hmp.integral_comp negIso.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    have hmem : negIso u ∈ {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} ↔ u 0 < 0 := by
      simp [negIso]
    by_cases hu : u ∈ {v : EuclideanSpace ℝ (Fin 3) | v 0 < 0}
    · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu]
      have hne : (Finset.image (⇑negIso) T).Nonempty := Finset.Nonempty.image ⟨0, h0⟩ _
      have h1 : support (Finset.image (⇑negIso) T) ⟨0, h0'⟩ (negIso u) =
          (Finset.image (⇑negIso) T).sup' hne (fun x => ⟪negIso u, x⟫) := rfl
      rw [h1, Finset.sup'_image]; simp [support, negIso]
    · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu]
  rw [← hW]
  exact hlim.congr fun M => by rw [heq M]

/-- Coordinate split of `stdGaussian ℝ³` into `(u 0, (u 1, u 2))`. -/
theorem sr_stdGaussian_split3 :
    (stdGaussian (EuclideanSpace ℝ (Fin 3))).map (fun u => (u 0, (u 1, u 2))) =
      (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × (ℝ × ℝ) :=
    (EuclideanSpace.proj (0 : Fin 3)).prod
      ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3)))
  change (stdGaussian (EuclideanSpace ℝ (Fin 3))).map L = _
  apply Measure.ext_of_charFunDual
  ext f
  set a := f (1, (0, 0)); set b := f (0, (1, 0)); set c := f (0, (0, 1))
  have hf_eq : ∀ p : ℝ × (ℝ × ℝ), f p = a * p.1 + b * p.2.1 + c * p.2.2 := fun p => by
    have : p = p.1 • (1, (0, 0)) + p.2.1 • (0, (1, 0)) + p.2.2 • (0, (0, 1)) := by
      ext <;> simp
    rw [this, map_add, map_add, map_smul, map_smul, map_smul]; simp [a, b, c, mul_comm]
  set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]
  have hfL : ∀ u : EuclideanSpace ℝ (Fin 3), f (L u) = ⟪u, v⟫ := fun u => by
    rw [hf_eq (L u), EuclideanSpace.inner_eq_star_dotProduct]
    simp [L, v, Fin.sum_univ_three, dotProduct, mul_comm]
  rw [charFunDual_apply, integral_map L.continuous.aemeasurable (by fun_prop)]
  simp_rw [hfL]
  have hcf : ∫ x, Complex.exp ((⟪x, v⟫ : ℂ) * Complex.I) ∂stdGaussian (EuclideanSpace ℝ (Fin 3)) =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin 3))) v := by rw [charFun_apply]
  rw [hcf, charFun_stdGaussian]
  have hnorm : ‖v‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v, Fin.sum_univ_three]
  rw [show ((‖v‖ : ℂ) ^ 2) = ((‖v‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, hnorm, charFunDual_apply]
  have h1d : ∀ r : ℝ, ∫ x : ℝ, Complex.exp ((r * x : ℂ) * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-(r ^ 2 / 2)) := fun r => by
    have h := charFun_gaussianReal (μ := 0) (v := 1) r
    rw [charFun_apply_real] at h; simpa [mul_comm] using h
  have hprod : ∫ p : ℝ × (ℝ × ℝ), Complex.exp ((f p : ℂ) * Complex.I)
      ∂(gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (∫ x : ℝ, Complex.exp ((a * x : ℂ) * Complex.I) ∂gaussianReal 0 1) *
        ((∫ y : ℝ, Complex.exp ((b * y : ℂ) * Complex.I) ∂gaussianReal 0 1) *
         (∫ z : ℝ, Complex.exp ((c * z : ℂ) * Complex.I) ∂gaussianReal 0 1)) := by
    rw [← integral_prod_mul, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only; rw [hf_eq p, ← Complex.exp_add, ← Complex.exp_add]; push_cast; ring_nf
  rw [hprod, h1d a, h1d b, h1d c, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

set_option maxHeartbeats 1200000 in
/-- **3D hemisphere width difference formula**: for a triangle `{p₀, p₁, p₂} ⊆ ℝ³` with
first coordinates `(-z/2, 0, z/2)` (`z > 0`),
`w₊(T) - w₋(T) = srPhi (dist p₁ p₂) (dist p₀ p₂) (dist p₀ p₁) z / 2`. -/
theorem sr_halfWidth_sub (p0 p1 p2 : EuclideanSpace ℝ (Fin 3)) {z : ℝ} (hz : 0 < z)
    (hx0 : p0 0 = -z / 2) (hx1 : p1 0 = 0) (hx2 : p2 0 = z / 2) :
    srHalfWidthPos {p0, p1, p2} (Finset.insert_nonempty _ _) -
      srHalfWidthNeg {p0, p1, p2} (Finset.insert_nonempty _ _) =
      srPhi (dist p1 p2) (dist p0 p2) (dist p0 p1) z / 2 := by
  set T : Finset (EuclideanSpace ℝ (Fin 3)) := {p0, p1, p2}
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  set γ1 := gaussianReal 0 1
  set γ2 := γ1.prod γ1
  let split : EuclideanSpace ℝ (Fin 3) → ℝ × (ℝ × ℝ) := fun u => (u 0, (u 1, u 2))
  have hsplit_meas : Measurable split :=
    sr_meas_coord0.prodMk (((EuclideanSpace.proj (1 : Fin 3)).continuous.measurable).prodMk
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.measurable))
  have hmp : MeasurePreserving split (stdGaussian _) (γ1.prod γ2) :=
    ⟨hsplit_meas, sr_stdGaussian_split3⟩
  let aF : ℝ × ℝ → ℝ := fun q => q.1 * (p0 1 - p1 1) + q.2 * (p0 2 - p1 2)
  let bF : ℝ × ℝ → ℝ := fun q => q.1 * (p2 1 - p1 1) + q.2 * (p2 2 - p1 2)
  let cF : ℝ × ℝ → ℝ := fun q => q.1 * p1 1 + q.2 * p1 2
  let fF : ℝ → ℝ × ℝ → ℝ := fun x q =>
    cF q + max (-(z / 2) * x + aF q) (max 0 ((z / 2) * x + bF q))
  have hsup : ∀ u : EuclideanSpace ℝ (Fin 3), support T hT u = fF (u 0) (u 1, u 2) := by
    intro u
    simp only [support, T, Finset.sup'_insert (Finset.insert_nonempty _ _),
      Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      star_trivial, hx0, hx1, hx2, fF, aF, bF, cF]
    have e0 : -z / 2 * u 0 + p0 1 * u 1 + p0 2 * u 2 =
        (u 1 * p1 1 + u 2 * p1 2) + (-(z / 2) * u 0 + (u 1 * (p0 1 - p1 1) + u 2 * (p0 2 - p1 2))) := by ring
    have e1 : 0 * u 0 + p1 1 * u 1 + p1 2 * u 2 = (u 1 * p1 1 + u 2 * p1 2) + 0 := by ring
    have e2 : z / 2 * u 0 + p2 1 * u 1 + p2 2 * u 2 =
        (u 1 * p1 1 + u 2 * p1 2) + ((z / 2) * u 0 + (u 1 * (p2 1 - p1 1) + u 2 * (p2 2 - p1 2))) := by ring
    rw [e0, e1, e2, ← add_max, ← add_max]
  -- Rewrite `w₊ - w₋` as `√(2π) ∫ q ∂γ2, ∫ x in Ioi 0, (fF x q - fF (-x) q) ∂γ1`.
  have hdiff_eq : srHalfWidthPos T hT - srHalfWidthNeg T hT =
      Real.sqrt (2 * Real.pi) *
        ∫ q : ℝ × ℝ, (∫ x in Ioi (0 : ℝ), (fF x q - fF (-x) q) ∂γ1) ∂γ2 := by
    have hf_int : Integrable (fun p : ℝ × (ℝ × ℝ) => fF p.1 p.2) (γ1.prod γ2) := by
      rw [← sr_stdGaussian_split3]
      exact (integrable_map_measure (by unfold fF aF bF cF; fun_prop) hsplit_meas.aemeasurable).mpr
        ((integrable_support T hT).congr (ae_of_all _ fun u => hsup u))
    have hneg_map : γ1.map Neg.neg = γ1 := by
      have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (-1)
      simpa using h
    have hpos_eq : ∫ u in {u : EuclideanSpace ℝ (Fin 3) | 0 < u 0}, support T hT u ∂stdGaussian _ =
        ∫ q : ℝ × ℝ, (∫ x in Ioi (0 : ℝ), fF x q ∂γ1) ∂γ2 := by
      have h1 : ∫ u in {u : EuclideanSpace ℝ (Fin 3) | 0 < u 0}, support T hT u ∂stdGaussian _ =
          ∫ p in Ioi (0 : ℝ) ×ˢ univ, fF p.1 p.2 ∂(γ1.prod γ2) := by
        have hm : Measurable (fun p : ℝ × (ℝ × ℝ) => fF p.1 p.2) := by unfold fF aF bF cF; fun_prop
        rw [← sr_stdGaussian_split3, ← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ),
          integral_map hsplit_meas.aemeasurable (hm.indicator (measurableSet_Ioi.prod MeasurableSet.univ)).aestronglyMeasurable,
          ← integral_indicator (measurableSet_lt measurable_const sr_meas_coord0)]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        dsimp only
        by_cases hu : 0 < u 0
        · rw [Set.indicator_of_mem (show u ∈ {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} from hu),
            Set.indicator_of_mem (show split u ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hu, trivial⟩), hsup]
        · rw [Set.indicator_of_notMem (show u ∉ {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} from hu),
            Set.indicator_of_notMem (show split u ∉ Ioi (0 : ℝ) ×ˢ univ from fun h => hu h.1)]
      have hprod_int : Integrable (fun p : ℝ × (ℝ × ℝ) => fF p.1 p.2)
          ((γ1.restrict (Ioi (0 : ℝ))).prod γ2) := by
        rw [← Measure.restrict_univ (μ := γ2), Measure.prod_restrict]; exact hf_int.integrableOn
      rw [h1, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hprod_int]
    have hneg_eq : ∫ u in {u : EuclideanSpace ℝ (Fin 3) | u 0 < 0}, support T hT u ∂stdGaussian _ =
        ∫ q : ℝ × ℝ, (∫ x in Ioi (0 : ℝ), fF (-x) q ∂γ1) ∂γ2 := by
      have h1 : ∫ u in {u : EuclideanSpace ℝ (Fin 3) | u 0 < 0}, support T hT u ∂stdGaussian _ =
          ∫ p in Iio (0 : ℝ) ×ˢ univ, fF p.1 p.2 ∂(γ1.prod γ2) := by
        have hm : Measurable (fun p : ℝ × (ℝ × ℝ) => fF p.1 p.2) := by unfold fF aF bF cF; fun_prop
        rw [← sr_stdGaussian_split3, ← integral_indicator (measurableSet_Iio.prod MeasurableSet.univ),
          integral_map hsplit_meas.aemeasurable (hm.indicator (measurableSet_Iio.prod MeasurableSet.univ)).aestronglyMeasurable,
          ← integral_indicator (measurableSet_lt sr_meas_coord0 measurable_const)]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        dsimp only
        by_cases hu : u 0 < 0
        · rw [Set.indicator_of_mem (show u ∈ {v : EuclideanSpace ℝ (Fin 3) | v 0 < 0} from hu),
            Set.indicator_of_mem (show split u ∈ Iio (0 : ℝ) ×ˢ univ from ⟨hu, trivial⟩), hsup]
        · rw [Set.indicator_of_notMem (show u ∉ {v : EuclideanSpace ℝ (Fin 3) | v 0 < 0} from hu),
            Set.indicator_of_notMem (show split u ∉ Iio (0 : ℝ) ×ˢ univ from fun h => hu h.1)]
      have hprod_int : Integrable (fun p : ℝ × (ℝ × ℝ) => fF p.1 p.2)
          ((γ1.restrict (Iio (0 : ℝ))).prod γ2) := by
        rw [← Measure.restrict_univ (μ := γ2), Measure.prod_restrict]; exact hf_int.integrableOn
      rw [h1, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hprod_int]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      change ∫ x in Iio (0 : ℝ), fF x q ∂γ1 = ∫ x in Ioi (0 : ℝ), fF (-x) q ∂γ1
      have hm_q : Measurable (fun x : ℝ => fF x q) := by unfold fF; fun_prop
      conv_lhs => rw [← hneg_map]
      rw [← integral_indicator measurableSet_Iio,
        integral_map measurable_neg.aemeasurable (hm_q.indicator measurableSet_Iio).aestronglyMeasurable,
        ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem (show -x ∈ Iio (0 : ℝ) from neg_lt_zero.mpr hx),
          Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
      · rw [Set.indicator_of_notMem (show -x ∉ Iio (0 : ℝ) by simp; linarith),
          Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
    unfold srHalfWidthPos srHalfWidthNeg
    rw [← mul_sub, hpos_eq, hneg_eq, ← integral_sub]
    · congr 1; refine integral_congr_ae (ae_of_all _ fun q => ?_)
      have hbd : ∀ x : ℝ, |fF x q| ≤ (z / 2) * |x| + (|cF q| + |aF q| + |bF q|) := fun x => by
        simp only [fF]
        have h1 : |max (-(z / 2) * x + aF q) (max 0 ((z / 2) * x + bF q))| ≤
            (z / 2) * |x| + |aF q| + |bF q| := by
          rw [abs_le]; constructor
          · nlinarith [le_max_left (0 : ℝ) ((z / 2) * x + bF q),
              le_max_right (-(z / 2) * x + aF q) (max 0 ((z / 2) * x + bF q)),
              abs_nonneg x, abs_nonneg (aF q), abs_nonneg (bF q), hz]
          · exact max_le (by nlinarith [neg_abs_le x, le_abs_self x, le_abs_self (aF q), abs_nonneg (bF q)])
              (max_le (by positivity) (by nlinarith [neg_abs_le x, le_abs_self x, le_abs_self (bF q), abs_nonneg (aF q)]))
        linarith [abs_add_le (cF q) (max (-(z / 2) * x + aF q) (max 0 ((z / 2) * x + bF q)))]
      have hlin : Integrable (fun x : ℝ => |x|) γ1 := (IsGaussian.integrable_fun_id (μ := γ1)).abs
      have hfq : IntegrableOn (fun x => fF x q) (Ioi 0) γ1 :=
        ((hlin.const_mul (z / 2)).add (integrable_const (|cF q| + |aF q| + |bF q|))).integrableOn.mono'
          (by unfold fF; fun_prop) (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, Pi.add_apply] using hbd x)
      have hfq' : IntegrableOn (fun x => fF (-x) q) (Ioi 0) γ1 :=
        ((hlin.const_mul (z / 2)).add (integrable_const (|cF q| + |aF q| + |bF q|))).integrableOn.mono'
          (by unfold fF; fun_prop) (ae_of_all _ fun x => by
            simpa only [Real.norm_eq_abs, Pi.add_apply, abs_neg] using hbd (-x))
      exact (integral_sub hfq hfq').symm
    · have hp : Integrable (fun p : ℝ × (ℝ × ℝ) => fF p.1 p.2) ((γ1.restrict (Ioi (0 : ℝ))).prod γ2) := by
        rw [← Measure.restrict_univ (μ := γ2), Measure.prod_restrict]; exact hf_int.integrableOn
      exact hp.integral_prod_right
    · have hf_neg : Integrable (fun p : ℝ × (ℝ × ℝ) => fF (-p.1) p.2) (γ1.prod γ2) := by
        have hmp' : MeasurePreserving (Prod.map Neg.neg id) (γ1.prod γ2) (γ1.prod γ2) :=
          ⟨measurable_neg.prodMap measurable_id, by
            rw [← Measure.map_prod_map _ _ measurable_neg measurable_id, hneg_map, Measure.map_id]⟩
        exact hmp'.integrable_comp_of_integrable hf_int
      have hp : Integrable (fun p : ℝ × (ℝ × ℝ) => fF (-p.1) p.2) ((γ1.restrict (Ioi (0 : ℝ))).prod γ2) := by
        rw [← Measure.restrict_univ (μ := γ2), Measure.prod_restrict]; exact hf_neg.integrableOn
      exact hp.integral_prod_right
  -- For each fixed `q = (u₁, u₂)`, apply `sr_gauss_1d_max_diff`.
  let K : ℝ → ℝ × ℝ → ℝ := fun t q =>
    (γ1 {x | 0 ≤ Real.sqrt (1 - t ^ 2) * (z / 2) * x + bF q ∧
             0 ≤ Real.sqrt (1 - t ^ 2) * z * x + (bF q - aF q)}).toReal -
    (γ1 {x | 0 ≤ Real.sqrt (1 - t ^ 2) * (-z / 2) * x + aF q ∧
             0 ≤ Real.sqrt (1 - t ^ 2) * (-z) * x + (aF q - bF q)}).toReal
  have h1d_q : ∀ q : ℝ × ℝ,
      Real.sqrt (2 * Real.pi) * ∫ x in Ioi (0 : ℝ), (fF x q - fF (-x) q) ∂γ1 =
        z * ∫ t in (0 : ℝ)..1, K t q := by
    intro q
    set a := aF q; set b := bF q
    have hK_Ioi : ∀ (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
        (a + b ≤ 0 →
          K t q = (γ1 (Ioi ((-2 * b / z) / Real.sqrt (1 - t ^ 2)))).toReal -
                  (γ1 (Ioi ((-2 * a / z) / Real.sqrt (1 - t ^ 2)))).toReal) ∧
        (0 < a + b →
          K t q = 2 * (γ1 (Ioi (((a - b) / z) / Real.sqrt (1 - t ^ 2)))).toReal - 1) := by
      intro t ht
      have hst : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
      have hIoi_eq : ∀ r : ℝ, (γ1 (Ici r)).toReal = (γ1 (Ioi r)).toReal := fun r => by
        rw [gaussianReal_apply_eq_integral _ one_ne_zero, gaussianReal_apply_eq_integral _ one_ne_zero,
          setIntegral_congr_set Ioi_ae_eq_Ici]
      have hIic_eq : ∀ r : ℝ, (γ1 (Iic r)).toReal = 1 - (γ1 (Ioi r)).toReal := fun r => by
        have htot : (γ1 univ).toReal = 1 := by simp [γ1]
        have hsp : γ1 (Iic r) + γ1 (Ioi r) = γ1 univ := by
          rw [← measure_union (Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.out, h2.out])
            measurableSet_Ioi, Iic_union_Ioi]
        have := congrArg ENNReal.toReal hsp
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), htot] at this
        linarith
      have hsym_Iic : ∀ r : ℝ, (γ1 (Iic (-r))).toReal = (γ1 (Ioi r)).toReal := fun r => by
        rw [gaussianReal_apply_eq_integral _ one_ne_zero, gaussianReal_apply_eq_integral _ one_ne_zero]
        congr 1; congr 1
        have h := integral_comp_neg_Ioi (c := r) (f := gaussianPDFReal 0 1)
        rw [← h]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        simp only [gaussianPDFReal, sub_zero, neg_sq]
      constructor
      · intro hab
        have s1 : {x : ℝ | 0 ≤ Real.sqrt (1 - t ^ 2) * (z / 2) * x + b ∧
            0 ≤ Real.sqrt (1 - t ^ 2) * z * x + (b - a)} = Ici ((-2 * b / z) / Real.sqrt (1 - t ^ 2)) := by
          ext x; simp only [mem_ofPred_eq, mem_Ici, div_le_iff₀ hst]
          constructor
          · rintro ⟨h1, _⟩; rw [div_le_iff₀ hz]; linarith
          · intro h1; rw [div_le_iff₀ hz] at h1; exact ⟨by linarith, by linarith⟩
        have s2 : {x : ℝ | 0 ≤ Real.sqrt (1 - t ^ 2) * (-z / 2) * x + a ∧
            0 ≤ Real.sqrt (1 - t ^ 2) * (-z) * x + (a - b)} = Iic (-((-2 * a / z) / Real.sqrt (1 - t ^ 2))) := by
          ext x; simp only [mem_ofPred_eq, mem_Iic, ← neg_div, le_div_iff₀ hst]
          constructor
          · rintro ⟨h1, _⟩; rw [le_div_iff₀ hz]; linarith
          · intro h1; rw [le_div_iff₀ hz] at h1; exact ⟨by linarith, by linarith⟩
        simp only [K, a, b, s1, s2, hIoi_eq, hsym_Iic]
      · intro hab
        have s1 : {x : ℝ | 0 ≤ Real.sqrt (1 - t ^ 2) * (z / 2) * x + b ∧
            0 ≤ Real.sqrt (1 - t ^ 2) * z * x + (b - a)} = Ici (((a - b) / z) / Real.sqrt (1 - t ^ 2)) := by
          ext x; simp only [mem_ofPred_eq, mem_Ici, div_le_iff₀ hst]
          constructor
          · rintro ⟨_, h2⟩; rw [div_le_iff₀ hz]; linarith
          · intro h2; rw [div_le_iff₀ hz] at h2; exact ⟨by linarith, by linarith⟩
        have s2 : {x : ℝ | 0 ≤ Real.sqrt (1 - t ^ 2) * (-z / 2) * x + a ∧
            0 ≤ Real.sqrt (1 - t ^ 2) * (-z) * x + (a - b)} = Iic (((a - b) / z) / Real.sqrt (1 - t ^ 2)) := by
          ext x; simp only [mem_ofPred_eq, mem_Iic, le_div_iff₀ hst]
          constructor
          · rintro ⟨_, h2⟩; rw [le_div_iff₀ hz]; linarith
          · intro h2; rw [le_div_iff₀ hz] at h2; exact ⟨by linarith, by linarith⟩
        simp only [K, a, b, s1, s2, hIoi_eq, hIic_eq]; ring
    have hae_Ioo : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 := by
      have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1 : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hne1] with t ht1 hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem; exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
    rcases le_or_gt (a + b) 0 with hab | hab
    · have hfx : ∀ x : ℝ, fF x q - fF (-x) q =
          (z / 2) * (max (x - (-2 * b / z)) 0 - max (-x - (-2 * b / z)) 0) -
          (z / 2) * (max (x - (-2 * a / z)) 0 - max (-x - (-2 * a / z)) 0) := fun x => by
        have hf1 : ∀ y : ℝ, max (-(z / 2) * y + a) (max 0 ((z / 2) * y + b)) =
            (z / 2) * max (-y - (-2 * a / z)) 0 + (z / 2) * max (y - (-2 * b / z)) 0 := fun y => by
          have e1 : -(z / 2) * y + a = (z / 2) * (-y - (-2 * a / z)) := by field_simp [hz.ne']; ring
          have e2 : (z / 2) * y + b = (z / 2) * (y - (-2 * b / z)) := by field_simp [hz.ne']; ring
          rw [mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ z / 2),
            mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ z / 2), mul_zero, ← e1, ← e2]
          rcases le_total (-(z / 2) * y + a) 0 with h1 | h1 <;>
            rcases le_total ((z / 2) * y + b) 0 with h2 | h2
          · rw [max_eq_right h1, max_eq_right h2, max_eq_left h2, max_eq_right h1, add_zero]
          · rw [max_eq_right h1, max_eq_left h2, max_eq_right h2, max_eq_right (h1.trans h2), zero_add]
          · rw [max_eq_left h1, max_eq_right h2, max_eq_left h2, max_eq_left h1, add_zero]
          · have hz1 : -(z / 2) * y + a = 0 := by linarith
            have hz2 : (z / 2) * y + b = 0 := by linarith
            simp [hz1, hz2]
        simp only [fF, a, b, hf1]; ring
      have hint_m : ∀ r : ℝ, IntegrableOn (fun x : ℝ => max (x - r) 0 - max (-x - r) 0) (Ioi 0) γ1 := fun r => by
        have hlin : Integrable (fun x : ℝ => |x|) γ1 := (IsGaussian.integrable_fun_id (μ := γ1)).abs
        refine ((hlin.const_mul 2).add (integrable_const (2 * |r|))).integrableOn.mono'
          (by fun_prop) (ae_of_all _ fun x => ?_)
        simp only [Real.norm_eq_abs, Pi.add_apply]
        have b1 : max (x - r) 0 ≤ |x| + |r| := max_le (by linarith [le_abs_self x, neg_abs_le r]) (by positivity)
        have b2 : max (-x - r) 0 ≤ |x| + |r| := max_le (by linarith [neg_abs_le x, neg_abs_le r]) (by positivity)
        rw [abs_le]; constructor <;> linarith [le_max_right (x - r) 0, le_max_right (-x - r) 0]
      have hint_I : ∀ r : ℝ, IntervalIntegrable
          (fun t : ℝ => (γ1 (Ioi (r / Real.sqrt (1 - t ^ 2)))).toReal) volume 0 1 := fun r => by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
        · have hanti : Antitone (fun u : ℝ => (γ1 (Ioi u)).toReal) :=
            fun u1 u2 hu => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ioi_subset_Ioi hu))
          exact (hanti.measurable.comp (measurable_const.div
            (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2))))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => hfx x),
        integral_sub ((hint_m _).const_mul _) ((hint_m _).const_mul _),
        integral_const_mul, integral_const_mul,
        intervalIntegral.integral_congr_ae (hae_Ioo.mono fun t ht hmem => (hK_Ioi t (ht hmem)).1 hab),
        intervalIntegral.integral_sub (hint_I _) (hint_I _)]
      have h1 := sr_gauss_1d_max_diff (-2 * b / z)
      have h2 := sr_gauss_1d_max_diff (-2 * a / z)
      change √(2 * Real.pi) * (z / 2 * ∫ x in Ioi 0, (max (x - -2 * b / z) 0 - max (-x - -2 * b / z) 0) ∂gaussianReal 0 1 -
          z / 2 * ∫ x in Ioi 0, (max (x - -2 * a / z) 0 - max (-x - -2 * a / z) 0) ∂gaussianReal 0 1) =
        z * ((∫ t in (0 : ℝ)..1, ((gaussianReal 0 1) (Ioi (-2 * b / z / √(1 - t ^ 2)))).toReal) -
          ∫ t in (0 : ℝ)..1, ((gaussianReal 0 1) (Ioi (-2 * a / z / √(1 - t ^ 2)))).toReal)
      linear_combination (z / 2) * h1 - (z / 2) * h2
    · have hfx : ∀ x : ℝ, fF x q - fF (-x) q =
          -z * x + z * (max (x - (a - b) / z) 0 - max (-x - (a - b) / z) 0) := fun x => by
        have hf1 : ∀ y : ℝ, max (-(z / 2) * y + a) (max 0 ((z / 2) * y + b)) =
            (-(z / 2) * y + a) + z * max (y - (a - b) / z) 0 := fun y => by
          have e1 : z * (y - (a - b) / z) = ((z / 2) * y + b) - (-(z / 2) * y + a) := by
            field_simp [hz.ne']; ring
          rw [mul_max_of_nonneg _ _ hz.le, mul_zero, e1]
          rcases le_total (-(z / 2) * y + a) ((z / 2) * y + b) with h1 | h1
          · have h2 : 0 ≤ (z / 2) * y + b := by linarith
            rw [max_eq_right h2, max_eq_right h1, max_eq_left (by linarith)]; ring
          · have h2 : 0 ≤ -(z / 2) * y + a := by linarith
            rw [max_eq_left (max_le h2 h1), max_eq_right (by linarith)]; ring
        simp only [fF, a, b, hf1]; ring
      have hint_x : IntegrableOn (fun x : ℝ => -z * x) (Ioi 0) γ1 :=
        ((IsGaussian.integrable_fun_id (μ := γ1)).const_mul (-z)).integrableOn
      have hint_m : IntegrableOn (fun x : ℝ => z * (max (x - (a - b) / z) 0 - max (-x - (a - b) / z) 0))
          (Ioi 0) γ1 := by
        have hlin : Integrable (fun x : ℝ => |x|) γ1 := (IsGaussian.integrable_fun_id (μ := γ1)).abs
        refine (((hlin.const_mul 2).add (integrable_const (2 * |(a - b) / z|))).const_mul z).integrableOn.mono'
          (by fun_prop) (ae_of_all _ fun x => ?_)
        simp only [Real.norm_eq_abs, Pi.add_apply, abs_mul, abs_of_pos hz]
        apply mul_le_mul_of_nonneg_left _ hz.le
        have b1 : max (x - (a - b) / z) 0 ≤ |x| + |(a - b) / z| :=
          max_le (by linarith [le_abs_self x, neg_abs_le ((a - b) / z)]) (by positivity)
        have b2 : max (-x - (a - b) / z) 0 ≤ |x| + |(a - b) / z| :=
          max_le (by linarith [neg_abs_le x, neg_abs_le ((a - b) / z)]) (by positivity)
        rw [abs_le]; constructor <;> linarith [le_max_right (x - (a - b) / z) 0, le_max_right (-x - (a - b) / z) 0]
      have hix : Real.sqrt (2 * Real.pi) * ∫ x in Ioi (0 : ℝ), x ∂γ1 = 1 := by
        rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul one_ne_zero,
          ← integral_const_mul]
        have h1 : ∫ x : ℝ, Real.sqrt (2 * Real.pi) * (gaussianPDFReal 0 1 x • (Ioi (0 : ℝ)).indicator (fun y => y) x) =
            ∫ x : ℝ, (Ioi (0 : ℝ)).indicator (fun y => y * Real.exp (-y ^ 2 / 2)) x := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          by_cases hx : x ∈ Ioi (0 : ℝ)
          · simp only [Set.indicator_of_mem hx, smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
            have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hpi]
          · simp [Set.indicator_of_notMem hx]
        rw [h1, integral_indicator measurableSet_Ioi, sr_int_x_exp_Ioi 0]; norm_num
      have hint_I : IntervalIntegrable
          (fun t : ℝ => (γ1 (Ioi (((a - b) / z) / Real.sqrt (1 - t ^ 2)))).toReal) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
        · have hanti : Antitone (fun u : ℝ => (γ1 (Ioi u)).toReal) :=
            fun u1 u2 hu => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ioi_subset_Ioi hu))
          exact (hanti.measurable.comp (measurable_const.div
            (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2))))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => hfx x),
        integral_add hint_x hint_m, integral_const_mul, integral_const_mul,
        intervalIntegral.integral_congr_ae (hae_Ioo.mono fun t ht hmem => (hK_Ioi t (ht hmem)).2 hab),
        intervalIntegral.integral_sub (hint_I.const_mul 2) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      have h1 := sr_gauss_1d_max_diff ((a - b) / z)
      simp only [sub_zero, smul_eq_mul, one_mul]
      change √(2 * Real.pi) * (-z * ∫ x in Ioi 0, x ∂gaussianReal 0 1 +
          z * ∫ x in Ioi 0, (max (x - (a - b) / z) 0 - max (-x - (a - b) / z) 0) ∂gaussianReal 0 1) =
        z * (2 * (∫ t in (0 : ℝ)..1, ((gaussianReal 0 1) (Ioi ((a - b) / z / √(1 - t ^ 2)))).toReal) - 1)
      linear_combination (-z) * hix + z * h1
  -- Swap `∫ q ∂γ2` and `∫ t in 0..1` by Fubini, then apply `sr_gaussian_orthant_prob`.
  rw [hdiff_eq, ← integral_const_mul]
  simp_rw [h1d_q]
  rw [integral_const_mul]
  have hFub : ∫ q : ℝ × ℝ, (∫ t in (0 : ℝ)..1, K t q) ∂γ2 =
      ∫ t in (0 : ℝ)..1, (∫ q : ℝ × ℝ, K t q ∂γ2) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have hK_meas : Measurable (Function.uncurry K) := by
      let S1 : Set ((ℝ × (ℝ × ℝ)) × ℝ) :=
        {w | 0 ≤ Real.sqrt (1 - w.1.1 ^ 2) * (z / 2) * w.2 + bF w.1.2 ∧
             0 ≤ Real.sqrt (1 - w.1.1 ^ 2) * z * w.2 + (bF w.1.2 - aF w.1.2)}
      let S2 : Set ((ℝ × (ℝ × ℝ)) × ℝ) :=
        {w | 0 ≤ Real.sqrt (1 - w.1.1 ^ 2) * (-z / 2) * w.2 + aF w.1.2 ∧
             0 ≤ Real.sqrt (1 - w.1.1 ^ 2) * (-z) * w.2 + (aF w.1.2 - bF w.1.2)}
      have hS1 : MeasurableSet S1 := by
        change MeasurableSet ({w : (ℝ × (ℝ × ℝ)) × ℝ | 0 ≤ Real.sqrt (1 - w.1.1 ^ 2) * (z / 2) * w.2 + bF w.1.2} ∩
          {w | 0 ≤ Real.sqrt (1 - w.1.1 ^ 2) * z * w.2 + (bF w.1.2 - aF w.1.2)})
        exact (measurableSet_le measurable_const (by unfold bF; fun_prop)).inter
          (measurableSet_le measurable_const (by unfold aF bF; fun_prop))
      have hS2 : MeasurableSet S2 := by
        change MeasurableSet ({w : (ℝ × (ℝ × ℝ)) × ℝ | 0 ≤ Real.sqrt (1 - w.1.1 ^ 2) * (-z / 2) * w.2 + aF w.1.2} ∩
          {w | 0 ≤ Real.sqrt (1 - w.1.1 ^ 2) * (-z) * w.2 + (aF w.1.2 - bF w.1.2)})
        exact (measurableSet_le measurable_const (by unfold aF; fun_prop)).inter
          (measurableSet_le measurable_const (by unfold aF bF; fun_prop))
      have hm1 : Measurable (fun p : ℝ × (ℝ × ℝ) => (γ1 (Prod.mk p ⁻¹' S1)).toReal) :=
        (measurable_measure_prodMk_left hS1).ennreal_toReal
      have hm2 : Measurable (fun p : ℝ × (ℝ × ℝ) => (γ1 (Prod.mk p ⁻¹' S2)).toReal) :=
        (measurable_measure_prodMk_left hS2).ennreal_toReal
      exact hm1.sub hm2
    have hK_int : Integrable (Function.uncurry K) ((volume.restrict (Ioc (0 : ℝ) 1)).prod γ2) := by
      refine (integrable_const (2 : ℝ)).mono' hK_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      simp only [Function.uncurry, K, Real.norm_eq_abs]
      have b1 : (γ1 {x | 0 ≤ Real.sqrt (1 - p.1 ^ 2) * (z / 2) * x + bF p.2 ∧
          0 ≤ Real.sqrt (1 - p.1 ^ 2) * z * x + (bF p.2 - aF p.2)}).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := γ1))
      have b2 : (γ1 {x | 0 ≤ Real.sqrt (1 - p.1 ^ 2) * (-z / 2) * x + aF p.2 ∧
          0 ≤ Real.sqrt (1 - p.1 ^ 2) * (-z) * x + (aF p.2 - bF p.2)}).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := γ1))
      rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := γ1 {x | 0 ≤ Real.sqrt (1 - p.1 ^ 2) * (z / 2) * x + bF p.2 ∧
          0 ≤ Real.sqrt (1 - p.1 ^ 2) * z * x + (bF p.2 - aF p.2)}),
        ENNReal.toReal_nonneg (a := γ1 {x | 0 ≤ Real.sqrt (1 - p.1 ^ 2) * (-z / 2) * x + aF p.2 ∧
          0 ≤ Real.sqrt (1 - p.1 ^ 2) * (-z) * x + (aF p.2 - bF p.2)})]
    exact (integral_integral_swap hK_int).symm
  rw [hFub]
  -- Evaluate `∫ q, K t q ∂γ2` for `t ∈ (0, 1)` via `sr_gaussian_orthant_prob`.
  have hK_eval : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∫ q : ℝ × ℝ, K t q ∂γ2 =
        (srAngle (Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4))
                 (Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4))
                 (Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2)) -
         srAngle (Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4))
                 (Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4))
                 (Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2))) / (2 * Real.pi) := by
    intro t ht
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    set s := Real.sqrt (1 - t ^ 2)
    have hs0 : 0 < s := Real.sqrt_pos.mpr h1t
    have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
    let pt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun p => WithLp.toLp 2 ![s * p 0, p 1, p 2]
    set v21 := pt p2 - pt p1; set v20 := pt p2 - pt p0
    set v01 := pt p0 - pt p1; set v02 := pt p0 - pt p2
    have hnorm_v21 : ‖v21‖ = Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4) := by
      have hd : dist p1 p2 ^ 2 = (z / 2) ^ 2 + (p2 1 - p1 1) ^ 2 + (p2 2 - p1 2) ^ 2 := by
        rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, hx1, hx2]
      have hn : ‖v21‖ ^ 2 = dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [v21, pt, Fin.sum_univ_three, hx1, hx2]
        rw [hd]; linear_combination (z ^ 2 / 4) * hs2
      rw [← hn, Real.sqrt_sq (norm_nonneg _)]
    have hnorm_v01 : ‖v01‖ = Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4) := by
      have hd : dist p0 p1 ^ 2 = (z / 2) ^ 2 + (p0 1 - p1 1) ^ 2 + (p0 2 - p1 2) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, hx0, hx1]; ring
      have hn : ‖v01‖ ^ 2 = dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [v01, pt, Fin.sum_univ_three, hx0, hx1]
        rw [hd]; linear_combination (z ^ 2 / 4) * hs2
      rw [← hn, Real.sqrt_sq (norm_nonneg _)]
    have hnorm_v20 : ‖v20‖ = Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2) := by
      have hd : dist p0 p2 ^ 2 = z ^ 2 + (p2 1 - p0 1) ^ 2 + (p2 2 - p0 2) ^ 2 := by
        rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, hx0, hx2]; ring
      have hn : ‖v20‖ ^ 2 = dist p0 p2 ^ 2 - t ^ 2 * z ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [v20, pt, Fin.sum_univ_three, hx0, hx2]
        rw [hd]; linear_combination z ^ 2 * hs2
      rw [← hn, Real.sqrt_sq (norm_nonneg _)]
    have hv02_eq : v02 = -v20 := by simp [v02, v20]
    have hv21_ne : v21 ≠ 0 := fun h => by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
      simp [v21, pt, hx1, hx2] at this; rcases this with h | h <;> linarith
    have hv01_ne : v01 ≠ 0 := fun h => by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
      simp [v01, pt, hx0, hx1] at this; rcases this with h | h <;> linarith
    have hv20_ne : v20 ≠ 0 := fun h => by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
      simp [v20, pt, hx0, hx2] at this; nlinarith
    have hv02_ne : v02 ≠ 0 := by rw [hv02_eq]; exact neg_ne_zero.mpr hv20_ne
    have hprob : ∀ (w1 w2 : EuclideanSpace ℝ (Fin 3)),
        ∫ q : ℝ × ℝ, (γ1 {x | 0 ≤ x * w1 0 + q.1 * w1 1 + q.2 * w1 2 ∧
                              0 ≤ x * w2 0 + q.1 * w2 1 + q.2 * w2 2}).toReal ∂γ2 =
          (stdGaussian (EuclideanSpace ℝ (Fin 3)) {u | 0 ≤ ⟪u, w1⟫ ∧ 0 ≤ ⟪u, w2⟫}).toReal := by
      intro w1 w2
      let U : Set (ℝ × (ℝ × ℝ)) :=
        {p | 0 ≤ p.1 * w1 0 + p.2.1 * w1 1 + p.2.2 * w1 2 ∧
             0 ≤ p.1 * w2 0 + p.2.1 * w2 1 + p.2.2 * w2 2}
      have hU : MeasurableSet U := by
        change MeasurableSet ({p : ℝ × (ℝ × ℝ) | 0 ≤ p.1 * w1 0 + p.2.1 * w1 1 + p.2.2 * w1 2} ∩
          {p | 0 ≤ p.1 * w2 0 + p.2.1 * w2 1 + p.2.2 * w2 2})
        exact (measurableSet_le measurable_const (by fun_prop)).inter
          (measurableSet_le measurable_const (by fun_prop))
      have hpre : {u : EuclideanSpace ℝ (Fin 3) | 0 ≤ ⟪u, w1⟫ ∧ 0 ≤ ⟪u, w2⟫} = split ⁻¹' U := by
        ext u; simp only [mem_ofPred_eq, mem_preimage, U, split,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, star_trivial, mul_comm]
      rw [hpre, ← Measure.map_apply hsplit_meas hU, sr_stdGaussian_split3]
      change _ = Measure.real (γ1.prod γ2) U
      rw [← integral_indicator_one hU,
        integral_prod_symm (fun p : ℝ × (ℝ × ℝ) => U.indicator 1 p) ((integrable_const (1 : ℝ)).indicator hU)]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      have hUq : MeasurableSet {x : ℝ | (x, q) ∈ U} := hU.preimage (measurable_id.prodMk measurable_const)
      change _ = ∫ x : ℝ, U.indicator (1 : ℝ × (ℝ × ℝ) → ℝ) (x, q) ∂γ1
      have hind : (fun x : ℝ => U.indicator (1 : ℝ × (ℝ × ℝ) → ℝ) (x, q)) =
          {x : ℝ | (x, q) ∈ U}.indicator 1 := by
        funext x; by_cases hx : (x, q) ∈ U <;> simp [hx]
      rw [hind, integral_indicator_one hUq]; rfl
    have hK_sub : ∫ q : ℝ × ℝ, K t q ∂γ2 =
        (stdGaussian (EuclideanSpace ℝ (Fin 3)) {u | 0 ≤ ⟪u, v21⟫ ∧ 0 ≤ ⟪u, v20⟫}).toReal -
        (stdGaussian (EuclideanSpace ℝ (Fin 3)) {u | 0 ≤ ⟪u, v01⟫ ∧ 0 ≤ ⟪u, v02⟫}).toReal := by
      have hint1 : Integrable (fun q : ℝ × ℝ => (γ1 {x | 0 ≤ s * (z / 2) * x + bF q ∧
          0 ≤ s * z * x + (bF q - aF q)}).toReal) γ2 := by
        refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun q => ?_)
        · let S1 : Set ((ℝ × ℝ) × ℝ) := {w | 0 ≤ s * (z / 2) * w.2 + bF w.1 ∧ 0 ≤ s * z * w.2 + (bF w.1 - aF w.1)}
          have hS1 : MeasurableSet S1 := by
            change MeasurableSet ({w : (ℝ × ℝ) × ℝ | 0 ≤ s * (z / 2) * w.2 + bF w.1} ∩
              {w | 0 ≤ s * z * w.2 + (bF w.1 - aF w.1)})
            exact (measurableSet_le measurable_const (by unfold bF; fun_prop)).inter
              (measurableSet_le measurable_const (by unfold aF bF; fun_prop))
          exact (measurable_measure_prodMk_left hS1).ennreal_toReal.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := γ1))
      have hint2 : Integrable (fun q : ℝ × ℝ => (γ1 {x | 0 ≤ s * (-z / 2) * x + aF q ∧
          0 ≤ s * (-z) * x + (aF q - bF q)}).toReal) γ2 := by
        refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun q => ?_)
        · let S2 : Set ((ℝ × ℝ) × ℝ) := {w | 0 ≤ s * (-z / 2) * w.2 + aF w.1 ∧ 0 ≤ s * (-z) * w.2 + (aF w.1 - bF w.1)}
          have hS2 : MeasurableSet S2 := by
            change MeasurableSet ({w : (ℝ × ℝ) × ℝ | 0 ≤ s * (-z / 2) * w.2 + aF w.1} ∩
              {w | 0 ≤ s * (-z) * w.2 + (aF w.1 - bF w.1)})
            exact (measurableSet_le measurable_const (by unfold aF; fun_prop)).inter
              (measurableSet_le measurable_const (by unfold aF bF; fun_prop))
          exact (measurable_measure_prodMk_left hS2).ennreal_toReal.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := γ1))
      change ∫ q : ℝ × ℝ, ((γ1 {x | 0 ≤ s * (z / 2) * x + bF q ∧ 0 ≤ s * z * x + (bF q - aF q)}).toReal -
        (γ1 {x | 0 ≤ s * (-z / 2) * x + aF q ∧ 0 ≤ s * (-z) * x + (aF q - bF q)}).toReal) ∂γ2 = _
      rw [integral_sub hint1 hint2, ← hprob v21 v20, ← hprob v01 v02]
      congr 1 <;> refine integral_congr_ae (ae_of_all _ fun q => ?_) <;>
        (dsimp only; congr 2; ext x; simp only [mem_ofPred_eq, v21, v20, v01, v02, pt, aF, bF, hx0, hx1, hx2];
         simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
           Matrix.head_cons, Matrix.tail_cons]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩)
    rw [hK_sub, sr_gaussian_orthant_prob hv21_ne hv20_ne, sr_gaussian_orthant_prob hv01_ne hv02_ne]
    have hin1 : ⟪v21, v20⟫ = (‖v21‖ ^ 2 + ‖v20‖ ^ 2 - ‖v01‖ ^ 2) / 2 := by
      have : v21 - v20 = v01 := by simp [v21, v20, v01]
      have hsq := norm_sub_sq_real v21 v20; rw [this] at hsq; linarith
    have hin2 : ⟪v01, v02⟫ = (‖v01‖ ^ 2 + ‖v02‖ ^ 2 - ‖v21‖ ^ 2) / 2 := by
      have : v01 - v02 = v21 := by simp [v01, v02, v21]
      have hsq := norm_sub_sq_real v01 v02; rw [this] at hsq; linarith
    have hnv02 : ‖v02‖ = ‖v20‖ := by rw [hv02_eq, norm_neg]
    rw [hin1, hin2, hnv02, hnorm_v21, hnorm_v01, hnorm_v20]
    unfold srAngle
    have hdiv1 : (Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4) ^ 2 +
        Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2) ^ 2 -
        Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4) ^ 2) /
        (2 * Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4) *
          Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2)) =
        (Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4) ^ 2 +
        Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2) ^ 2 -
        Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4) ^ 2) / 2 /
        (Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4) *
          Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2)) := by ring
    have hdiv2 : (Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4) ^ 2 +
        Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2) ^ 2 -
        Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4) ^ 2) /
        (2 * Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4) *
          Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2)) =
        (Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4) ^ 2 +
        Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2) ^ 2 -
        Real.sqrt (dist p1 p2 ^ 2 - t ^ 2 * z ^ 2 / 4) ^ 2) / 2 /
        (Real.sqrt (dist p0 p1 ^ 2 - t ^ 2 * z ^ 2 / 4) *
          Real.sqrt (dist p0 p2 ^ 2 - t ^ 2 * z ^ 2)) := by ring
    rw [← hdiv1, ← hdiv2]; ring
  have hae_Ioo : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 := by
    have hne1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne1] with t ht1 hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem; exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
  rw [intervalIntegral.integral_congr_ae (hae_Ioo.mono fun t ht hmem => hK_eval t (ht hmem)),
    intervalIntegral.integral_div]
  unfold srPhi; ring


end GaussianHemisphere2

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


/-! # Dyadic subdivision by exact midpoints

At level `n` the chain has `2 ^ n` edges of equal length. Its total
length equals the distance between its endpoints, so every subchain
also realizes the distance between its endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace DyadicSegment

variable {X : Type*}

/-- The dyadic subdivision of the segment from `x` to `y` using `mid`.
The indices of level `n` range from zero to `2 ^ n`, inclusive. -/
def grid (mid : X → X → X) (x y : X) : ℕ → ℕ → X
  | 0, k => if k = 0 then x else y
  | n + 1, k => if k % 2 = 0 then grid mid x y n (k / 2)
    else mid (grid mid x y n (k / 2)) (grid mid x y n (k / 2 + 1))

theorem grid_even (mid : X → X → X) (x y : X) (n k : ℕ) :
    grid mid x y (n + 1) (2 * k) = grid mid x y n k := by
  simp [grid]

theorem grid_odd (mid : X → X → X) (x y : X) (n k : ℕ) :
    grid mid x y (n + 1) (2 * k + 1) =
      mid (grid mid x y n k) (grid mid x y n (k + 1)) := by
  simp [grid, show (2 * k + 1) / 2 = k by omega,
    show (2 * k + 1) % 2 = 1 by omega]

theorem grid_zero (mid : X → X → X) (x y : X) (n : ℕ) :
    grid mid x y n 0 = x := by
  induction n with
  | zero => simp [grid]
  | succ n ih => simpa using (grid_even mid x y n 0).trans ih

theorem grid_last (mid : X → X → X) (x y : X) (n : ℕ) :
    grid mid x y n (2 ^ n) = y := by
  induction n with
  | zero => simp [grid]
  | succ n ih => rwa [pow_succ', grid_even]

variable [MetricSpace X]

theorem grid_adjacent (mid : X → X → X)
    (hm : ∀ a b, dist a (mid a b) = dist a b / 2 ∧ dist (mid a b) b = dist a b / 2)
    (x y : X) (n k : ℕ) (hk : k < 2 ^ n) :
    dist (grid mid x y n k) (grid mid x y n (k + 1)) = dist x y / 2 ^ n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, grid]
  | succ n ih =>
    rw [pow_succ'] at hk
    let j := k / 2
    have hj : j < 2 ^ n := by dsimp [j]; omega
    have cases : k = 2 * j ∨ k = 2 * j + 1 := by dsimp [j]; omega
    have half : dist x y / 2 ^ n / 2 = dist x y / 2 ^ (n + 1) := by
      rw [pow_succ, div_div]
    rcases cases with he | ho
    · rw [he, grid_even, grid_odd, (hm _ _).1, ih _ hj, half]
    · rw [ho, show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
        grid_odd, grid_even, (hm _ _).2, ih _ hj, half]

private theorem chain_dist_le (p : ℕ → X) (N : ℕ) (δ : ℝ)
    (h : ∀ k < N, dist (p k) (p (k + 1)) ≤ δ) (k l : ℕ) (hkl : k ≤ l) (hl : l ≤ N) :
    dist (p k) (p l) ≤ ((l : ℝ) - k) * δ := by
  induction l, hkl using Nat.le_induction with
  | base => simp
  | succ l hkl ih =>
    have h₁ := ih (by omega)
    have h₂ := h l (by omega)
    have h₃ := dist_triangle (p k) (p l) (p (l + 1))
    push_cast
    linarith

/-- Distances within one dyadic subdivision have the exact linear formula. -/
theorem grid_dist (mid : X → X → X)
    (hm : ∀ a b, dist a (mid a b) = dist a b / 2 ∧ dist (mid a b) b = dist a b / 2)
    (x y : X) (n k l : ℕ) (hkl : k ≤ l) (hl : l ≤ 2 ^ n) :
    dist (grid mid x y n k) (grid mid x y n l) = ((l : ℝ) - k) / 2 ^ n * dist x y := by
  let p := grid mid x y n
  let N := 2 ^ n
  let δ := dist x y / 2 ^ n
  have bound := chain_dist_le p N δ (fun i hi => (grid_adjacent mid hm x y n i hi).le)
  have full : (N : ℝ) * δ = dist x y := by
    dsimp [N, δ]
    push_cast
    field_simp
  have ends : dist (p 0) (p N) = dist x y := by
    simp only [p, N, grid_zero, grid_last]
  have h₁ := bound 0 k (Nat.zero_le _) (hkl.trans hl)
  have h₂ := bound l N hl le_rfl
  have h₃ := dist_triangle (p 0) (p k) (p N)
  have h₄ := dist_triangle (p k) (p l) (p N)
  rw [ends] at h₃
  simp only [Nat.cast_zero, sub_zero] at h₁
  change dist (p k) (p l) = _
  rw [show ((l : ℝ) - k) / 2 ^ n * dist x y = ((l : ℝ) - k) * δ by dsimp [δ]; ring]
  exact le_antisymm (bound k l hkl hl) (by linarith)

end DyadicSegment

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


/-! # Dyadic times for iterated midpoint segments

Rounding a nonnegative time down to the grid of mesh `2⁻ⁿ` gives nested
adjacent cells and converges to the original time.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Topology

namespace DyadicSegment

/-- The grid index immediately to the left of a nonnegative time. -/
def index (n : ℕ) (t : ℝ) : ℕ := ⌊(2 : ℝ) ^ n * t⌋₊

@[simp] theorem index_zero (n : ℕ) : index n 0 = 0 := by simp [index]

@[simp] theorem index_one (n : ℕ) : index n 1 = 2 ^ n := by
  simp only [index, mul_one]
  exact_mod_cast Nat.floor_natCast (R := ℝ) (2 ^ n)

theorem index_mono (n : ℕ) : Monotone (index n) :=
  fun _ _ h ↦ Nat.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))

theorem index_le (n : ℕ) {t : ℝ} (ht : t ≤ 1) : index n t ≤ 2 ^ n := by
  simpa using index_mono n ht

theorem index_refine (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    index (n + 1) t = 2 * index n t ∨ index (n + 1) t = 2 * index n t + 1 := by
  have hfloor : (index n t : ℝ) ≤ 2 ^ n * t := Nat.floor_le (by positivity)
  have hsucc : 2 ^ n * t < (index n t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 2 * index n t ≤ index (n + 1) t := by
    apply Nat.le_floor
    push_cast
    rw [pow_succ]
    linarith
  have hhi : index (n + 1) t < 2 * index n t + 2 := by
    apply (Nat.floor_lt (by positivity)).2
    push_cast
    rw [pow_succ]
    linarith
  omega

theorem tendsto_index_div {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (index n t : ℝ) / 2 ^ n) atTop (𝓝 t) := by
  have hmesh : Tendsto (fun n : ℕ ↦ 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hmesh) tendsto_const_nhds
  · intro n
    have h := Nat.lt_floor_add_one ((2 : ℝ) ^ n * t)
    change (2 : ℝ) ^ n * t < (index n t : ℝ) + 1 at h
    change t - 1 / 2 ^ n ≤ (index n t : ℝ) / 2 ^ n
    rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    linarith
  · intro n
    apply (div_le_iff₀ (by positivity)).2
    rw [mul_comm]
    exact Nat.floor_le (by positivity)

end DyadicSegment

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


/-! Exact midpoints generate a constant-speed segment by successive dyadic subdivision. -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Topology DyadicSegment

/-- In a complete metric space, exact midpoints suffice to join every two points by a
constant-speed geodesic. This also applies when more than one midpoint is available. -/
theorem isGeodesic_of_exactMidpoints {X : Type*} [MetricSpace X] [CompleteSpace X]
    (mid : X → X → X)
    (hm : ∀ a b, dist a (mid a b) = dist a b / 2 ∧ dist (mid a b) b = dist a b / 2) :
    HyperbolicObstruction.IsGeodesic X := by
  intro x y
  let : Nonempty X := ⟨x⟩
  let p (t : ℝ) (n : ℕ) := grid mid x y n (index n t)
  let γ (t : ℝ) := limUnder atTop (p t)
  have hlim (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Tendsto (p t) atTop (𝓝 (γ t)) := by
    apply CauchySeq.tendsto_limUnder
    apply cauchySeq_of_le_geometric_two (C := dist x y)
    intro n
    change dist (grid mid x y n (index n t)) (grid mid x y (n + 1) (index (n + 1) t)) ≤ _
    rw [← grid_even mid x y n (index n t)]
    rcases index_refine n ht.1 with he | ho
    · rw [he, dist_self]
      positivity
    · have h := index_le (n + 1) ht.2
      rw [ho] at h ⊢
      rw [grid_dist mid hm x y (n + 1) _ _ (by omega) h]
      push_cast
      rw [pow_succ]
      apply le_of_eq
      ring
  have hdist {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (hst : s ≤ t) : dist (γ s) (γ t) = (t - s) * dist x y := by
    apply tendsto_nhds_unique ((hlim s hs).dist (hlim t ht))
    apply (((tendsto_index_div ht.1).sub (tendsto_index_div hs.1)).mul_const (dist x y)).congr'
    apply Eventually.of_forall
    intro n
    dsimp only [p]
    rw [grid_dist mid hm x y n _ _ (index_mono n hst) (index_le n ht.2), sub_div]
  refine ⟨γ, ?_, ?_, ?_⟩
  · apply tendsto_nhds_unique (hlim 0 (by constructor <;> norm_num))
    simp [p, grid_zero]
  · apply tendsto_nhds_unique (hlim 1 (by constructor <;> norm_num))
    simp [p, grid_last]
  · intro s hs t ht
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hdist hs ht hst
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hdist ht hs hts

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


/-! # Completeness of the countable pointed ultralimit

A Cauchy sequence in a cofinal ultralimit converges by following increasingly
long finite lists of representatives on an ultrafilter-large set of indices.
The factor spaces need only be metric spaces.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Topology HyperbolicObstruction MetricLimit

/-- The separated metric ultralimit along any ultrafilter on the naturals
finer than the tail filter is complete. -/
theorem completeSpace_metricLimit {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {o : ∀ n, X n} :
    CompleteSpace (Space (U := U) (X := X) (o := o)) := by
  classical
  let b (j : ℕ) : ℝ := 1 / (j + 1)
  have hb (j : ℕ) : 0 < b j := by dsimp [b]; positivity
  apply Metric.complete_of_convergent_controlled_sequences b hb
  intro q hq
  choose r hr using fun j ↦ SeparationQuotient.surjective_mk (q j)
  have hd (i j : ℕ) (hij : i ≤ j) :
      ∀ᶠ n in (U : Filter ℕ), dist ((r i).val n) ((r j).val n) ≤ 2 * b i := by
    have h := tendsto_point_dist (r i) (r j)
    change Tendsto _ _ (𝓝 (dist (SeparationQuotient.mk (r i)) (SeparationQuotient.mk (r j)))) at h
    rw [hr, hr] at h
    exact (h.eventually_lt_const (by linarith [hq i i j le_rfl hij, hb i])).mono
      (fun _ ↦ le_of_lt)
  let Good (n k : ℕ) : Prop := ∀ i ∈ Finset.range (k+1), ∀ j ∈ Finset.range (k+1),
    i ≤ j → dist ((r i).val n) ((r j).val n) ≤ 2 * b i
  have hevent (k : ℕ) : ∀ᶠ n in (U : Filter ℕ), Good n k := by
    apply (Finset.eventually_all _).2
    intro i _
    apply (Finset.eventually_all _).2
    intro j _
    by_cases hij : i ≤ j
    · exact (hd i j hij).mono (fun _ hn _ ↦ hn)
    · exact Eventually.of_forall (fun _ h ↦ (hij h).elim)
  let diag (n : ℕ) := Nat.findGreatest (Good n) n
  have hg (n : ℕ) : Good n (diag n) := by
    apply Nat.findGreatest_spec (Nat.zero_le _)
    simp [Good, mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (hb 0).le]
  have hdiag (i : ℕ) : ∀ᶠ n in (U : Filter ℕ), i ≤ diag n := by
    filter_upwards [hU (eventually_ge_atTop i), hevent i] with n hin hgood
    exact Nat.le_findGreatest hin hgood
  obtain ⟨R, hR⟩ := (r 0).bound
  let x : Bounded U X o := ⟨fun n ↦ (r (diag n)).val n, R + 2 * b 0, fun n ↦
    (dist_triangle _ ((r 0).val n) _).trans (add_le_add (hR n)
      (hg n 0 (by simp) (diag n) (by simp) (Nat.zero_le _)))⟩
  have hclose (i : ℕ) : dist (q i) (point x) ≤ 2 * b i := by
    rw [← hr i]
    apply le_of_tendsto (tendsto_point_dist (r i) x)
    filter_upwards [hdiag i] with n hn
    exact hg n i (Finset.mem_range.mpr (by omega)) (diag n) (by simp) hn
  refine ⟨point x, Metric.tendsto_nhds.mpr (fun ε hε ↦ ?_)⟩
  have hlim : Tendsto (fun n ↦ 2 * b n) atTop (𝓝 0) := by
    simpa [b] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  exact (hlim.eventually_lt_const hε).mono (fun i hi ↦ (hclose i).trans_lt hi)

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
# W16(d) nested kind: existence of a row-bounded omitted table (`ModSr2LayNestedKindZbOm`)

Prefix `sr2lnkzo`.
`P` is a finite set of local choices (the omitted permutations of one block type), `K` the
number of chunk values, and `x π π' ∈ [0, s]` a pair factor (`θ^{o(π, π')}`) whose donor rows
have mean at most `M`: `Σ_{π'} x π π' ≤ |P| M`. If `K M ≤ s`, some table `om : Fin K → P` has
**every** row bounded:
`Σ_{a' ≠ a} x (om a) (om a') ≤ s (log₂ K + 2)` (`sr2lnkzo_rows`).

Proof: the potential `f om = Σ_a 2^{row_a(om)/s}` has mean at most `K e` over uniform tables,
since `2^y ≤ 1 + y` on `[0, 1]` and the receivers of a row are independent given `om a`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Averaging: some point is at most the mean. -/
theorem sr2lnkzo_exists_le_mean {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ x, (Fintype.card α : ℝ) * f x ≤ ∑ y, f y := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hlt : ∑ _y : α, (∑ y, f y) < ∑ y : α, (Fintype.card α : ℝ) * f y :=
    sum_lt_sum_of_nonempty univ_nonempty fun x _ => hcon x
  rw [sum_const, nsmul_eq_mul, ← mul_sum, card_univ] at hlt
  exact lt_irrefl _ hlt

/-- `2^y ≤ 1 + y` on `[0, 1]`. -/
theorem sr2lnkzo_two_rpow_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : (2 : ℝ) ^ y ≤ 1 + y := by
  have := Real.geom_mean_le_arith_mean2_weighted (w₁ := y) (w₂ := 1 - y) (p₁ := 2) (p₂ := 1)
    h0 (by linarith) (by norm_num) (by norm_num) (by ring)
  rw [Real.one_rpow, mul_one] at this; linarith

/-- The sum over tables with `om a = π0` of a product over the other rows factorizes. -/
theorem sr2lnkzo_sum_fix {P : Type*} [Fintype P] [DecidableEq P] {K : ℕ} (a : Fin K) (π0 : P)
    (g : P → ℝ) :
    ∑ om : Fin K → P, (if om a = π0 then (1 : ℝ) else 0) * ∏ a' ∈ univ.erase a, g (om a') =
      (∑ π, g π) ^ (K - 1) := by
  have h : ∀ om : Fin K → P, (if om a = π0 then (1 : ℝ) else 0) * ∏ a' ∈ univ.erase a, g (om a') =
      ∏ a', (if a' = a then (if om a' = π0 then (1 : ℝ) else 0) else g (om a')) := by
    intro om
    rw [← mul_prod_erase univ _ (mem_univ a)]
    simp only [ite_true]
    congr 1
    refine prod_congr rfl fun a' ha' => ?_
    simp [ne_of_mem_erase ha']
  simp only [h]
  rw [← Fintype.prod_sum (fun a' π => if a' = a then (if π = π0 then (1 : ℝ) else 0) else g π)]
  rw [← mul_prod_erase univ _ (mem_univ a)]
  simp only [ite_true, sum_ite_eq', mem_univ, one_mul]
  have e : ∀ a' ∈ univ.erase a,
      (∑ π, if a' = a then (if π = π0 then (1 : ℝ) else 0) else g π) = ∑ π, g π :=
    fun a' ha' => by simp [ne_of_mem_erase ha']
  rw [prod_congr rfl e, prod_const, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]

/-- **Row-bounded tables exist** (option (A)), with sub-rows `i : ι` (`x i` the pair factor of
sub-row `i`; e.g. the inner chunk of an outside donor). -/
theorem sr2lnkzo_rows {P ι : Type*} [Fintype P] [Nonempty P] [DecidableEq P] [Fintype ι] {K : ℕ}
    (x : ι → P → P → ℝ) {M s : ℝ} (hs : 0 < s) (hx0 : ∀ i π π', 0 ≤ x i π π')
    (hxs : ∀ i π π', x i π π' ≤ s) (hM : ∀ i π, ∑ π', x i π π' ≤ Fintype.card P * M)
    (hKM : K * M ≤ s) :
    ∃ om : Fin K → P, ∀ a i, ∑ a' ∈ univ.erase a, x i (om a) (om a') ≤
      s * (Real.logb 2 (K * Fintype.card ι) + 2) := by
  classical
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; exact ⟨fun a => a.elim0, fun a => a.elim0⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ => Classical.arbitrary P, fun _ i => (IsEmpty.false i).elim⟩
  set g : ι → P → P → ℝ := fun i π π' => (2 : ℝ) ^ (x i π π' / s)
  set f : (Fin K → P) → ℝ := fun om =>
    ∑ ai : Fin K × ι, ∏ a' ∈ univ.erase ai.1, g ai.2 (om ai.1) (om a')
  have hcP : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  have hM0 : 0 ≤ M := by
    obtain ⟨i⟩ := hι
    have := hM i (Classical.arbitrary P)
    have h0 : 0 ≤ ∑ π', x i (Classical.arbitrary P) π' := sum_nonneg fun _ _ => hx0 _ _ _
    nlinarith
  -- one receiver sum
  have hg : ∀ i π0, ∑ π, g i π0 π ≤ Fintype.card P * (1 + M / s) := by
    intro i π0
    calc ∑ π, g i π0 π ≤ ∑ π, (1 + x i π0 π / s) := sum_le_sum fun π _ =>
          sr2lnkzo_two_rpow_le (div_nonneg (hx0 _ _ _) hs.le) ((div_le_one hs).2 (hxs _ _ _))
      _ = Fintype.card P + (∑ π, x i π0 π) / s := by
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sum_div]
      _ ≤ Fintype.card P + Fintype.card P * M / s := by
          gcongr; exact hM i π0
      _ = _ := by ring
  have hg0 : ∀ i π π', 0 ≤ g i π π' := fun _ _ _ => by positivity
  -- the mean of the potential
  have hsum : ∑ om, f om ≤ (K * Fintype.card ι) *
      (Fintype.card P * (Fintype.card P * (1 + M / s)) ^ (K - 1)) := by
    simp only [f]
    rw [sum_comm]
    calc ∑ ai : Fin K × ι, ∑ om : Fin K → P, ∏ a' ∈ univ.erase ai.1, g ai.2 (om ai.1) (om a')
        = ∑ ai : Fin K × ι, ∑ π0, (∑ π, g ai.2 π0 π) ^ (K - 1) := by
          refine sum_congr rfl fun ai _ => ?_
          rw [← sum_congr rfl fun π0 _ => sr2lnkzo_sum_fix ai.1 π0 (g ai.2 π0), sum_comm]
          refine sum_congr rfl fun om _ => ?_
          rw [sum_eq_single (om ai.1)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · simp
      _ ≤ ∑ _ai : Fin K × ι, ∑ _π0 : P, (Fintype.card P * (1 + M / s)) ^ (K - 1) := by
          exact sum_le_sum fun ai _ => sum_le_sum fun π0 _ =>
            pow_le_pow_left₀ (sum_nonneg fun _ _ => hg0 _ _ _) (hg ai.2 π0) _
      _ = _ := by simp [sum_const, card_univ]
  obtain ⟨om, hom⟩ := sr2lnkzo_exists_le_mean f
  refine ⟨om, fun a i => ?_⟩
  have hcard : (Fintype.card (Fin K → P) : ℝ) = (Fintype.card P : ℝ) ^ K := by
    simp
  rw [hcard] at hom
  have hKι : (1 : ℝ) ≤ K * Fintype.card ι := by
    have : 1 ≤ K * Fintype.card ι := Nat.mul_pos hK Fintype.card_pos
    exact_mod_cast this
  -- `f om ≤ K |ι| e`
  have hKe : f om ≤ (K * Fintype.card ι) * Real.exp 1 := by
    have h1 : (Fintype.card P : ℝ) ^ K * f om ≤
        (Fintype.card P : ℝ) ^ K * ((K * Fintype.card ι) * (1 + M / s) ^ (K - 1)) := by
      refine hom.trans (hsum.trans (le_of_eq ?_))
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      simp only [Nat.add_sub_cancel, mul_pow, pow_succ]; ring
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc (1 + M / s) ^ (K - 1) ≤ (Real.exp (M / s)) ^ (K - 1) := by
          gcongr; linarith [Real.add_one_le_exp (M / s)]
      _ = Real.exp ((K - 1 : ℕ) * (M / s)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.2 ?_
          rw [mul_div_assoc', div_le_one hs]
          have : ((K - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
          nlinarith
  -- one row of the potential
  have hrow : (2 : ℝ) ^ ((∑ a' ∈ univ.erase a, x i (om a) (om a')) / s) ≤ f om := by
    rw [sum_div, Real.rpow_sum_of_pos (by norm_num)]
    exact single_le_sum (f := fun b : Fin K × ι => ∏ a' ∈ univ.erase b.1, g b.2 (om b.1) (om a'))
      (fun b _ => prod_nonneg fun _ _ => hg0 _ _ _) (mem_univ (a, i))
  have hlog : (∑ a' ∈ univ.erase a, x i (om a) (om a')) / s ≤
      Real.logb 2 (K * Fintype.card ι) + 2 := by
    have h4 : (2 : ℝ) ^ ((∑ a' ∈ univ.erase a, x i (om a) (om a')) / s) ≤
        2 ^ (Real.logb 2 (K * Fintype.card ι) + 2) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      refine hrow.trans (hKe.trans ?_)
      have := Real.exp_one_lt_d9
      norm_num; nlinarith
    exact (Real.rpow_le_rpow_left_iff (by norm_num)).1 h4
  rwa [div_le_iff₀ hs, mul_comm] at hlog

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
# Part W (binary-search variant): contiguity of a chunk of a sorted list (`ModSr2Hub2PlanQCoreFRamWBsZCh`)

Prefix `sr2h2qcfwbs`. A chunk `(l.drop a).take b` of a strictly increasing list contains every entry of `l` between its first and its last entry.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfwbsChunk_contig {l : List ℕ} (hs : l.Pairwise (· < ·)) (a b : ℕ)
    (hne : (l.drop a).take b ≠ []) {j : ℕ} (hj : j ∈ l)
    (hlo : ((l.drop a).take b).getD 0 0 ≤ j)
    (hhi : j ≤ ((l.drop a).take b).getD (((l.drop a).take b).length - 1) 0) :
    j ∈ (l.drop a).take b := by
  have hp := List.pairwise_iff_getElem.1 hs
  have hlen : ((l.drop a).take b).length = min b (l.length - a) := by simp
  have hpos : 0 < ((l.drop a).take b).length := List.length_pos_of_ne_nil hne
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp at hne
    · exact h
  have hal : a < l.length := by
    by_contra h; apply hne; simp [List.drop_eq_nil_of_le (by omega : l.length ≤ a)]
  have ge : ∀ u (hu : u < ((l.drop a).take b).length),
      ((l.drop a).take b)[u] = l[a + u]'(by simp at hu; omega) := by
    intro u hu; simp [List.getElem_take, List.getElem_drop]
  obtain ⟨p, hpl, rfl⟩ := List.getElem_of_mem hj
  have h0 : ((l.drop a).take b).getD 0 0 = l[a] := by
    rw [List.getD_eq_getElem _ _ hpos, ge 0 hpos]; simp
  have h1 : ((l.drop a).take b).getD (((l.drop a).take b).length - 1) 0 =
      l[a + (((l.drop a).take b).length - 1)]'(by simp at hpos hlen ⊢; omega) := by
    rw [List.getD_eq_getElem _ _ (by omega), ge _ (by omega)]
  rw [h0] at hlo
  rw [h1] at hhi
  have hpa : a ≤ p := by
    by_contra h
    have := hp p a hpl hal (by omega)
    omega
  have hpb : p ≤ a + (((l.drop a).take b).length - 1) := by
    by_contra h
    have := hp (a + (((l.drop a).take b).length - 1)) p (by simp at hpos hlen ⊢; omega) hpl
      (by omega)
    omega
  refine List.mem_iff_getElem.2 ⟨p - a, by omega, ?_⟩
  rw [ge _ (by omega)]
  congr 1; omega

end APSPResearch.Modular.SharedRows

end
end

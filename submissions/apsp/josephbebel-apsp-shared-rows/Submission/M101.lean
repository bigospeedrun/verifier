module

public import Submission.M103
public import Submission.M74
public import Submission.M75
public import Submission.M78
public import Submission.M98
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Curvature.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


/-! # Curvature of geodesic spectral spaces from the integral crossing identity -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open HyperbolicObstruction

variable {K X : Type*} [Field K] [MetricSpace X]

/-- The two rank bounds for the shifted crossing suffice for the whole CAT(0)
comparison in any geodesic space carrying spectral prices over the field. -/
theorem SpectralPlacementPrices.catZero_of_asymptoticFactorizations
    (P : SpectralPlacementPrices K X) (g : IsGeodesic X)
    (hc : ShiftedCrossing.AsymptoticFactorizations K) : CATZero X := by
  apply P.catZero_of_shiftedCost g P.sectorBusemann _
    (fun _ _ _ _ Q ↦ hc.shiftedCrossingCost Q)
  exact fun o ↦ (Book.blowupSpectralPrices CurvatureBlowup.ultrafilter CurvatureBlowup.scale_pos o
    P).sectorBusemann

/-- Entrywise stabilization of the integral fermion identity gives CAT(0) in
every characteristic, via integral matrix factorizations on the two cuts. -/
theorem SpectralPlacementPrices.catZero_of_truncatedIdentity
    (P : SpectralPlacementPrices K X) (g : IsGeodesic X)
    (hc : Fermion.TruncatedIdentity) : CATZero X :=
  P.catZero_of_asymptoticFactorizations g (Fermion.asymptoticFactorizations_of_truncated hc K)

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-!
# Minimal CAT(0) bridge (`ModZbCatZero`)

Re-exports `Fermion.truncatedIdentity` and `SpectralPlacementPrices.catZero` directly from
`Curvature` and `WickIdentity`, avoiding `OAISpec.LinearAlgebra.SpectralBooks.Theorem` (which
pulls in `SectorEquality` and ~390 unneeded OAISpec modules).
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.HyperbolicObstruction

namespace Fermion

/-- Integral shifted crossing identity on every finite state entry. -/
theorem truncatedIdentity : TruncatedIdentity :=
  truncatedIdentity_of_laurent laurentCrossingIdentity

end Fermion

universe u
variable {K : Type*} [Field K] {X : Type u} [MetricSpace X]

/-- The squared midpoint inequality and its whole-segment CAT(0) consequence
hold in any geodesic spectral space over an arbitrary field. -/
theorem SpectralPlacementPrices.catZero (P : SpectralPlacementPrices K X) (g : IsGeodesic X) :
    CATZero X :=
  P.catZero_of_truncatedIdentity g Fermion.truncatedIdentity

end SpectralBooks
end LinearAlgebra
end OAI

end
end

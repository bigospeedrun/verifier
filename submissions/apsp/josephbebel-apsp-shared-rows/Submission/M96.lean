module

public import Mathlib
public import Submission.M88
public import Submission.M89
public import Submission.M92
public import Submission.M94
public import Submission.M95
public import Submission.M97
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/VoltageGraphHomotopy.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/VoltageTriangleHomotopy.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/VoltageEdgeAgreement.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/VoltageEdgeCorrection.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


namespace OAI

/-! A coherent contraction of the actual lifted one-skeleton. The negative
orientation uses spatial reversal of the SAME square, not another choice. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

omit [Fintype V] [LinearOrder V] [TopologicalSpace G] [DiscreteTopology G] in
lemma value_reverse_mul {a b : V} (h : {a,b} ∈ K.faces) (g : G) :
    (g * v.value a b) * v.value b a = g := by
  rw [mul_assoc,v.reverse h,mul_inv_cancel,mul_one]

variable [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)
def vertexTrack (a : V) (g : G) : Path (v.vertexLift a g) z := by
  classical
  exact if h : v.vertexLift a g = z then (Path.refl z).cast h rfl
  else (PathConnectedSpace.joined (v.vertexLift a g) z).some


def rawEdgeHomotopy {a b : V} (h : {a,b} ∈ K.faces) (g : G) : C(I × I,v.TotalSpace) :=
  EdgeContraction.contraction (v.edgeLift h g) (v.vertexTrack z a g)
    (v.vertexTrack z b (g * v.value a b))

def edgeHomotopy {a b : V} (h : {a,b} ∈ K.faces) (g : G) : C(I × I,v.TotalSpace) :=
  if a = b then (v.vertexTrack z a g).toContinuousMap.comp (⟨Prod.fst,continuous_fst⟩ : C(I × I,I))
  else if a < b then v.rawEdgeHomotopy z h g
  else (v.rawEdgeHomotopy z (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h)
    (g*v.value a b)).comp ⟨fun ts => (ts.1,unitInterval.symm ts.2),by fun_prop⟩

lemma edgeHomotopy_initial {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.edgeHomotopy z h g (0,s) = v.edgeLift h g s := by
  unfold edgeHomotopy
  split_ifs with hab hlt
  · subst b
    change v.vertexTrack z a g 0 = _
    rw [Path.source]
    exact (v.edgeLift_self a g s).symm
  · exact EdgeContraction.contraction_initial _ _ _ s
  · change v.rawEdgeHomotopy z _ _ (0,unitInterval.symm s) = _
    rw [rawEdgeHomotopy,EdgeContraction.contraction_initial,v.edgeLift_reverse,unitInterval.symm_symm]

lemma edgeHomotopy_final {a b : V} (h : {a,b} ∈ K.faces) (g : G) (s : I) :
    v.edgeHomotopy z h g (1,s) = z := by
  unfold edgeHomotopy
  split_ifs
  · exact Path.target _
  · exact EdgeContraction.contraction_final _ _ _ s
  · exact EdgeContraction.contraction_final _ _ _ (unitInterval.symm s)

lemma edgeHomotopy_left {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.edgeHomotopy z h g (t,0) = v.vertexTrack z a g t := by
  unfold edgeHomotopy
  split_ifs
  · rfl
  · exact EdgeContraction.contraction_left _ _ _ t
  · change v.rawEdgeHomotopy z _ _ (t,unitInterval.symm 0) = _
    rw [unitInterval.symm_zero,rawEdgeHomotopy,EdgeContraction.contraction_right,v.value_reverse_mul h]

lemma edgeHomotopy_right {a b : V} (h : {a,b} ∈ K.faces) (g : G) (t : I) :
    v.edgeHomotopy z h g (t,1) = v.vertexTrack z b (g*v.value a b) t := by
  unfold edgeHomotopy
  split_ifs with hab hlt
  · subst b
    change v.vertexTrack z a g t = v.vertexTrack z a (g*v.value a a) t
    rw [v.self a,mul_one]
  · exact EdgeContraction.contraction_right _ _ _ t
  · change v.rawEdgeHomotopy z _ _ (t,unitInterval.symm 1) = _
    rw [unitInterval.symm_one,rawEdgeHomotopy,EdgeContraction.contraction_left]


end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! Extend the SAME coherent lifted graph contraction over each actual closed
triangle. Its terminal map is based along all three sides. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare SquareBoundaryExtension TriangleHomotopyExtension
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)
  [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)

omit [Fintype V] [LinearOrder V] [TopologicalSpace G] [DiscreteTopology G]
    [SimplyConnectedSpace v.TotalSpace] in
lemma triangle_voltage {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G) :
    (g*v.value a b)*v.value b c = g*v.value a c := by
  rw [mul_assoc,v.triangle a b c h]

variable {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G)
def triangleSides : SquareBoundaryExtension.Data (X := v.TotalSpace) where
  side q := if q.1 = 0 then
      if q.2 then v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b)
      else v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g
    else if q.2 then (v.vertexTrack z c (g*v.value a c)).toContinuousMap.comp ⟨Prod.fst,continuous_fst⟩
      else v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g
  corner t i j := by
    cases i <;> cases j <;> dsimp [endpoint]
    · rw [v.edgeHomotopy_left,v.edgeHomotopy_left]
    · rw [v.edgeHomotopy_right]
    · rw [v.edgeHomotopy_left,v.edgeHomotopy_right]
    · rw [v.edgeHomotopy_right,v.triangle_voltage h]

lemma triangleSides_initial (q : Fin 2 × Bool) (w : Fin 2 → I)
    (hw : w q.1 = endpoint q.2) :
    (v.triangleSides z h g).side q (0,w (other q.1)) = v.triangleLift h g (quotient (pairCube w)) := by
  rcases q with ⟨i,j⟩
  fin_cases i <;> cases j <;> dsimp [triangleSides,other,pairCube,endpoint] at hw ⊢
  · change v.edgeHomotopy z _ g (0,w 1) = v.triangleLift h g (quotient (w 0,w 1))
    rw [v.edgeHomotopy_initial,hw,v.triangleLift_left]
  · change v.edgeHomotopy z _ (g*v.value a b) (0,w 1) = v.triangleLift h g (quotient (w 0,w 1))
    rw [v.edgeHomotopy_initial,hw,v.triangleLift_right]
  · change v.edgeHomotopy z _ g (0,w 0) = v.triangleLift h g (quotient (w 0,w 1))
    rw [v.edgeHomotopy_initial,hw,v.triangleLift_bottom]
  · rw [Path.source]
    change v.vertexLift c (g*v.value a c) = v.triangleLift h g (quotient (w 0,w 1))
    rw [hw,quotient_one,←quotient_one (1:I),v.triangleLift_right,Path.target,v.triangle_voltage h]

lemma triangleSides_top (t s : I) :
    (v.triangleSides z h g).side (1,true) (t,s) = (v.triangleSides z h g).side (1,true) (t,0) := rfl

def triangleHomotopy : C(I × Triangle,v.TotalSpace) :=
  TriangleHomotopyExtension.extend (v.triangleLift h g) (v.triangleSides z h g)
    (v.triangleSides_initial z h g) (v.triangleSides_top z h g)

lemma triangleHomotopy_bottom (t s : I) :
    v.triangleHomotopy z h g (t,quotient (s,0)) =
    v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {a,b} ∈ K.faces) g (t,s) :=
  TriangleHomotopyExtension.extend_bottom _ _ _ _ t s
lemma triangleHomotopy_left (t s : I) :
    v.triangleHomotopy z h g (t,quotient (0,s)) =
    v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {a,c} ∈ K.faces) g (t,s) :=
  TriangleHomotopyExtension.extend_left _ _ _ _ t s
lemma triangleHomotopy_right (t s : I) :
    v.triangleHomotopy z h g (t,quotient (1,s)) =
    v.edgeHomotopy z (edge_of_subset K h (by simp) (by simp) : {b,c} ∈ K.faces) (g*v.value a b) (t,s) :=
  TriangleHomotopyExtension.extend_right _ _ _ _ t s

def basedTriangle : C(Triangle,v.TotalSpace) := (v.triangleHomotopy z h g).comp ⟨fun w => (1,w),by fun_prop⟩
lemma basedTriangle_bottom (s : I) : v.basedTriangle z h g (quotient (s,0)) = z := by
  change v.triangleHomotopy z h g (1,_) = _
  rw [v.triangleHomotopy_bottom,v.edgeHomotopy_final]
lemma basedTriangle_left (s : I) : v.basedTriangle z h g (quotient (0,s)) = z := by
  change v.triangleHomotopy z h g (1,_) = _
  rw [v.triangleHomotopy_left,v.edgeHomotopy_final]
lemma basedTriangle_right (s : I) : v.basedTriangle z h g (quotient (1,s)) = z := by
  change v.triangleHomotopy z h g (1,_) = _
  rw [v.triangleHomotopy_right,v.edgeHomotopy_final]

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! Gluing of edge data is proved from the literal lifted coordinates. No
agreement of independent choices on intersecting edges is assumed. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)


variable {X : Type*}
structure EdgeData where
  vertex : V → G → I → X
  edge : ∀ {a b : V}, {a,b} ∈ K.faces → G → I → I → X
  left : ∀ {a b : V} (h : {a,b} ∈ K.faces) g t, edge h g t 0 = vertex a g t
  right : ∀ {a b : V} (h : {a,b} ∈ K.faces) g t, edge h g t 1 = vertex b (g*v.value a b) t
  collapsed : ∀ a g t s, edge (edge_self K a) g t s = vertex a g t
  reversed : ∀ {a b : V} (h : {a,b} ∈ K.faces) g t s,
    edge (show {b,a} ∈ K.faces by simpa [Finset.pair_comm] using h) (g*v.value a b) t s =
      edge h g t (unitInterval.symm s)

namespace EdgeData
variable {v} (H : v.EdgeData (X := X))

end EdgeData

variable [LinearOrder V] [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)


end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! Choose representatives of a directed pi2-cochain with LITERAL spatial
reversal, so corrected edge prisms agree as maps, not merely as classes. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open HSpacePathObstruction
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G) (z : v.TotalSpace)
local notation "e" => Path.refl z
abbrev LoopClass := FundamentalGroup (Path z z) e


variable (L : G → V → V → v.LoopClass z)
  (hs : ∀ g a, L g a a = 1)
  (hr : ∀ {a b}, {a,b} ∈ K.faces → ∀ g, L (g*v.value a b) b a = (L g a b)⁻¹)








end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end
end

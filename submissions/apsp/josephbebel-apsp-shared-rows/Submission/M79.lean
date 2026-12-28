module

public import Mathlib
public import Submission.M39
public import Submission.M58
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Book/BookBlowup.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/CycleDecomposition.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/MacroWalk.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


/-!
# Pointed blow-ups with placement prices

A transport-controlled price on a finite list of sites descends to the pointed
metric ultralimit. Its value is the limit for every bounded representative
of a placement, so one can use the explicit page and geodesic representatives.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open HyperbolicObstruction Filter
open scoped Topology Classical

variable {X : Type*} [MetricSpace X]

/-- Blow-up at `o` along positive scales `s n`, with distances divided by `s n`. -/
abbrev Blowup (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X) :=
  MetricLimit.Space (U := ω) (X := fun n ↦ MetricScale.Space (s n)⁻¹ (inv_pos.mpr (hs n)) X)
    (o := fun _ ↦ ⟨o⟩)


/-- Bounded representatives in the rescaled spaces. -/
abbrev BlowupSection (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X) :=
  MetricLimit.Bounded ω (fun n ↦ MetricScale.Space (s n)⁻¹ (inv_pos.mpr (hs n)) X) (fun _ ↦ ⟨o⟩)

variable (ω : Ultrafilter ℕ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (o : X)

noncomputable def representative (b : Blowup ω hs o) : BlowupSection ω hs o :=
  (SeparationQuotient.surjective_mk b).choose

theorem representative_point (b : Blowup ω hs o) :
    MetricLimit.point (representative ω hs o b) = b :=
  (SeparationQuotient.surjective_mk b).choose_spec

theorem section_dist_tendsto (p q : BlowupSection ω hs o) :
    Tendsto (fun n ↦ dist (p.val n).val (q.val n).val / s n) (ω : Filter ℕ)
      (𝓝 (dist (MetricLimit.point p) (MetricLimit.point q))) := by
  simpa only [div_eq_inv_mul, ← MetricScale.dist_eq] using MetricLimit.tendsto_point_dist p q

private abbrev Stage (n : ℕ) (X : Type*) := MetricScale.Space (s n)⁻¹ (inv_pos.mpr (hs n)) X






/-- The spectral prices on the complete list of sites of the pointed blow-up,
obtained from the field's original spectral prices at each rescaling. -/
noncomputable def blowupSpectralPrices {K : Type*} [Field K] (H : SpectralPlacementPrices K X) :
    SpectralPlacementPrices K (Blowup ω hs o) :=
  H.blowup ω s hs (fun n b ↦ ((representative ω hs o b).val n).val)
    (MetricLimit.point (⟨fun _ ↦ ⟨o⟩, 0, fun _ ↦ by simp⟩ : BlowupSection ω hs o))
    (fun p q ↦ by simpa only [representative_point] using
      section_dist_tendsto ω hs o (representative ω hs o p) (representative ω hs o q))




end Book

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.ConeWalks
open SimpleGraph
variable {V A : Type*} {G : SimpleGraph V} [AddCommGroup A]

def chain (c : G.Dart → A) {u v : V} (p : G.Walk u v) : A := (p.darts.map c).sum
@[simp] lemma chain_nil (c : G.Dart → A) (u : V) : chain c (.nil : G.Walk u u) = 0 := rfl
@[simp] lemma chain_cons (c : G.Dart → A) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    chain c (.cons h p) = c ⟨(u,v),h⟩ + chain c p := rfl
@[simp] lemma chain_append (c : G.Dart → A) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    chain c (p.append q) = chain c p + chain c q := by simp [chain]

/-- A simple loop with its actual base vertex and edge traversals. -/
abbrev Circuit (G : SimpleGraph V) := Σ a : V, {p : G.Walk a a // p.IsCycle}
def perimeter (cs : List (Circuit G)) : ℕ := (cs.map (fun c => c.2.val.length)).sum
def total (c : G.Dart → A) (cs : List (Circuit G)) : A := (cs.map (fun q => chain c q.2.val)).sum
@[simp] lemma perimeter_nil : perimeter ([] : List (Circuit G)) = 0 := rfl
@[simp] lemma perimeter_cons (q : Circuit G) (cs : List (Circuit G)) :
    perimeter (q::cs) = q.2.val.length + perimeter cs := rfl
@[simp] lemma total_nil (c : G.Dart → A) : total c [] = 0 := rfl
@[simp] lemma total_cons (c : G.Dart → A) (q : Circuit G) (cs : List (Circuit G)) :
    total c (q::cs) = chain c q.2.val + total c cs := rfl




end HyperbolicObstruction.ConeWalks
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
namespace HyperbolicObstruction.MacroGraph

def graph : SimpleGraph Vertex where
  Adj := Adjacent
  symm := ⟨fun _ _ => adjacent_symm⟩
  loopless := ⟨fun _ adjacent => adjacent_ne adjacent rfl⟩

/-- The actual vertex-simple macro polygon obtained from a library cycle. -/
def ofCycle {u : Vertex} (p : graph.Walk u u) (hp : p.IsCycle) : Polygon where
  n := p.length
  vertex i := p.getVert i.val
  next := finRotate p.length
  injective := by
    intro i j h
    apply Fin.ext
    exact hp.getVert_injOn' (by simpa using Nat.le_sub_one_of_lt i.isLt)
      (by simpa using Nat.le_sub_one_of_lt j.isLt) h
  adjacent := by
    intro i
    have : NeZero p.length := ⟨by have := hp.three_le_length; omega⟩
    have hone : ((1 : Fin p.length) : ℕ) = 1 := by
      change 1 % p.length = 1
      exact Nat.mod_eq_of_lt (by have := hp.three_le_length; omega)
    have h := p.adj_getVert_succ i.isLt
    change Adjacent (p.getVert i.val) (p.getVert (i.val + 1)) at h
    change Adjacent (p.getVert i.val) (p.getVert (finRotate p.length i).val)
    rw [finRotate_apply,Fin.val_add]
    by_cases hi : i.val + 1 < p.length
    · simpa only [hone,
        Nat.mod_eq_of_lt hi] using h
    · have he : i.val + 1 = p.length := by omega
      simpa only [hone,
        he,Nat.mod_self,SimpleGraph.Walk.getVert_length,SimpleGraph.Walk.getVert_zero] using h
  no_backtrack := by
    intro i he
    have : NeZero p.length := ⟨by have := hp.three_le_length; omega⟩
    simp only [finRotate_apply] at he
    have hval := congrArg Fin.val he
    have h3 := hp.three_le_length
    have hone : ((1 : Fin p.length) : ℕ) = 1 := by
      change 1 % p.length = 1
      exact Nat.mod_eq_of_lt (by omega)
    simp only [Fin.val_add,hone] at hval
    by_cases h1 : i.val + 1 < p.length
    · rw [Nat.mod_eq_of_lt h1] at hval
      by_cases h2 : i.val + 2 < p.length
      · rw [show i.val + 1 + 1 = i.val + 2 by omega, Nat.mod_eq_of_lt h2] at hval
        omega
      · rw [show i.val + 1 + 1 = p.length by omega, Nat.mod_self] at hval
        omega
    · rw [show i.val + 1 = p.length by omega, Nat.mod_self] at hval
      simp only [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < p.length by omega)] at hval
      omega

theorem cycle_perimeter {u : Vertex} (p : graph.Walk u u) (hp : p.IsCycle) :
    p.length ≤ 15 := (ofCycle p hp).perimeter_le



end HyperbolicObstruction.MacroGraph
end
end

section

end
end

end OAI

end
end

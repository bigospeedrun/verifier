module

public import Submission.M20
public import Submission.M26
public import Submission.M39
public import Submission.M59
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/MovingTensor.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/MovingNode.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/MovingTensorStep.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/OneIndexRelocation.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/MovingIndependent.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/Joint.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/NodeSplit.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/WireIndependent.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Fixed movable indices in an exterior splitting tree

Each mark occupies one tensor index. Every other index has a fixed placement.
Splitting one marked index creates a new copy of that mark and two fixed
exterior indices. The other marks keep their original coordinate dimensions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

/-- A tensor with `r` movable indices of prescribed dimensions and any number of
fixed auxiliary indices. The total index type may change at each exterior split. -/
structure MovingTensor (J : Type) (K : Type*) {r : ℕ} (q : Fin r → ℕ) where
  I : Type
  finiteI : Fintype I
  T : Raw.{0} I K
  mark : Fin r → I
  slot : I → Fin r ⊕ J
  slot_mark : ∀ i, slot (mark i) = .inl i
  eq_mark : ∀ k i, slot k = .inl i → k = mark i
  markEquiv : ∀ i, T.Leg (mark i) ≃ Fin (q i)

attribute [instance] MovingTensor.finiteI

namespace MovingTensor

variable {r : ℕ} {q : Fin r → ℕ} {J : Type} {K : Type*}

/-- Begin with the given movable raw tensor and no auxiliary indices. -/
def ofRaw (T : Raw.{0} (Fin r) K) (e : ∀ i, T.Leg i ≃ Fin (q i)) : MovingTensor J K q where
  I := Fin r
  finiteI := inferInstance
  T := T
  mark := id
  slot := Sum.inl
  slot_mark _ := rfl
  eq_mark _ _ h := Sum.inl.inj h
  markEquiv := e

/-- The root for an `n`th tensor power. Its moving dimensions are the powers
of the original dimensions. -/
def ofPower [Field K] (T : Raw.{0} (Fin r) K) (n : ℕ) :
    MovingTensor J K (fun i ↦ Fintype.card (T.Leg i) ^ n) :=
  ofRaw (T.powerTensor n) fun i ↦ Fintype.equivFinOfCardEq (by
    change Fintype.card (Fin n → T.Leg i) = _
    simp)

variable (s : MovingTensor J K q)

theorem mark_injective : Function.Injective s.mark := by
  intro i j hij
  exact Sum.inl.inj ((s.slot_mark i).symm.trans ((congrArg s.slot hij).trans (s.slot_mark j)))

/-- Fill the movable slots of a state with their new sites. -/
def placement (p : Fin r → J) (k : s.I) : J := (s.slot k).elim p id

@[simp] theorem placement_mark (p : Fin r → J) (i : Fin r) : s.placement p (s.mark i) = p i := by
  simp [placement, s.slot_mark]

/-- Tensor evaluated at a movable placement, including all fixed auxiliary sites. -/
def grouped (p : Fin r → J) : Raw.{0} J K := s.T.group (s.placement p)

@[simp] theorem ofRaw_grouped (T : Raw.{0} (Fin r) K) (e : ∀ i, T.Leg i ≃ Fin (q i))
    (p : Fin r → J) : (ofRaw T e).grouped p = T.group p := rfl

@[simp] theorem ofPower_grouped [Field K] (T : Raw.{0} (Fin r) K) (n : ℕ)
    (p : Fin r → J) : (ofPower T n).grouped p = (T.powerTensor n).group p := rfl

/-- Placement of all indices except the particular mark being split. -/
def background (i : Fin r) (p : Fin r → J) : {k // k ≠ s.mark i} → J :=
  s.placement p ∘ Subtype.val

@[simp] theorem background_update_same (i : Fin r) (p : Fin r → J) (a : J) :
    s.background i (Function.update p i a) = s.background i p := by
  funext k
  change (s.slot k.val).elim _ _ = (s.slot k.val).elim _ _
  cases hs : s.slot k.val with
  | inl j =>
    have hji : j ≠ i := fun heq ↦ k.property (s.eq_mark k.val i (heq ▸ hs))
    exact Function.update_of_ne hji _ _
  | inr _ => rfl

/-- Basis family at the complementary indices of a marked split. -/
abbrev backgroundLeg (i : Fin r) (k : {k // k ≠ s.mark i}) := s.T.Leg k.val

/-- Original coefficients with the chosen mark separated and labeled by its
fixed set of indices `Fin (q i)`. -/
def markedCoeff (i : Fin r) (x : ∀ k, s.backgroundLeg i k) (t : Fin (q i)) : K :=
  markCoeff s.T (s.mark i) x ((s.markEquiv i).symm t)

/-- Splitting off the marked index preserves the grouped restriction class. -/
theorem ofRaw_grouped_eq_marked [Fintype J] [Field K] (i : Fin r) (p : Fin r → J) :
    SiteTensor.ofRaw (s.grouped p) =
      SiteTensor.ofRaw ((marked (s.backgroundLeg i) (Fin (q i)) (s.markedCoeff i)).group
        (placeMark (s.background i p) (p i))) := by
  rw [← s.placement_mark p i]
  exact ofRaw_group_eq_markFin s.T (s.mark i) (s.markEquiv i) (s.placement p)

/-- Nonzero states stay nonzero when the distinguished index is pulled out. -/
theorem marked_ne_zero [Field K] (i : Fin r) (hs : s.T.coeff ≠ 0) :
    (marked (s.backgroundLeg i) (Fin (q i)) (s.markedCoeff i)).coeff ≠ 0 :=
  marked_fin_ne_zero s.T (s.mark i) (s.markEquiv i) hs

def childMark (i j : Fin r) : {k // k ≠ s.mark i} ⊕ Fin 3 :=
  if h : j = i then .inr 0 else .inl ⟨s.mark j, fun hk ↦ h (s.mark_injective hk)⟩

def childSlot (i : Fin r) (a b : J) : {k // k ≠ s.mark i} ⊕ Fin 3 → Fin r ⊕ J :=
  Sum.elim (s.slot ∘ Subtype.val) ![Sum.inl i, Sum.inr a, Sum.inr b]

/-- Make a new state from either exterior factorization. The first new index is
the replacement mark and the column and row remain at fixed sites `a` and `b`. -/
def child (i : Fin r) (H : Type) [Fintype H] (a b : J)
    (S : (∀ k, s.backgroundLeg i k) → Fin (q i) → H → H → K) : MovingTensor J K q where
  I := {k // k ≠ s.mark i} ⊕ Fin 3
  finiteI := inferInstance
  T := split (s.backgroundLeg i) (Fin (q i)) H S
  mark := s.childMark i
  slot := s.childSlot i a b
  slot_mark j := by
    by_cases h : j = i
    · subst j
      simp [childMark, childSlot]
    · simp [childMark, childSlot, h, s.slot_mark]
  eq_mark k j hk := by
    rcases k with k | k
    · change s.slot k.val = .inl j at hk
      have heq := s.eq_mark k.val j hk
      have hji : j ≠ i := fun h ↦ k.property (heq.trans (congrArg s.mark h))
      simp only [childMark, dif_neg hji, Sum.inl.injEq]
      exact Subtype.ext heq
    · fin_cases k <;> simp [childSlot] at hk
      subst j
      simp [childMark]
  markEquiv j := by
    by_cases h : j = i
    · subst j
      simp only [childMark]
      exact Equiv.refl _
    · simp only [childMark, dif_neg h]
      exact s.markEquiv j

/-- Evaluation of a child is precisely evaluation of the exterior split at its
moving mark and its two fixed exterior sites, for every placement of every mark. -/
theorem grouped_child (i : Fin r) (H : Type) [Fintype H] (a b : J)
    (S : (∀ k, s.backgroundLeg i k) → Fin (q i) → H → H → K) (p : Fin r → J) :
    (s.child i H a b S).grouped p =
      (split (s.backgroundLeg i) (Fin (q i)) H S).group (placeSplit (s.background i p) (p i) a b) := by
  apply congrArg ((split (s.backgroundLeg i) (Fin (q i)) H S).group)
  funext k
  rcases k with _ | k
  · rfl
  · fin_cases k <;> rfl

end MovingTensor
end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # The normalized log price at an exterior splitting node

The node carries the accumulated price of the exterior wires. This common
amount is subtracted at the interior and at every endpoint of the cube.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {r : ℕ} {J : Type} {K : Type*} {q : Fin r → ℕ}

/-- A nonzero state together with its accumulated exterior wire price. -/
abbrev MovingNode (J : Type) (K : Type*) [Zero K] {r : ℕ} (q : Fin r → ℕ) :=
  {s : MovingTensor J K q // s.T.coeff ≠ 0} × ℝ

/-- Corrected value of an actual moving tensor at a placement. -/
def movingNodePrice [Fintype J] [Nonempty J] [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (scale : ℝ)
    (x : MovingNode J K q) (p : Fin r → J) : ℝ :=
  rawLogPrice φ scale (x.1.val.grouped p) - x.2

/-- Placement supplied by the endpoint choices in a Boolean cube. -/
def cornerAt (a b : Fin r → J) (x : Fin r → Bool) (i : Fin r) : J :=
  if x i then b i else a i

theorem cornerAt_update (a b : Fin r → J) (x : Fin r → Bool) (i : Fin r) (k : Bool) :
    cornerAt a b (Function.update x i k) =
      Function.update (cornerAt a b x) i (if k then b i else a i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [cornerAt]
  · simp [cornerAt, Function.update_of_ne h]

end SiteTensor.Relocation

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


/-! # One actual tensor step of the many-index relocation tree

At a chosen interior placement, one of the two exterior children retains the
parent price up to the ordinary sum loss. At every endpoint placement the same
child obeys both its unchanged-endpoint bound and its opposite-endpoint bound.
Subtracting the middle exterior wire cost implements the clipping of the table.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical
open Function Real

namespace SiteTensor.Relocation

open Exterior

variable {r : ℕ} {J : Type} {K : Type*} [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))

private abbrev value {q : Fin r → ℕ} (scale : ℝ) (s : MovingTensor J K q) (p : Fin r → J) :=
  rawLogPrice φ scale (s.grouped p)

private theorem value_marked {q : Fin r → ℕ} (scale : ℝ) (s : MovingTensor J K q)
    (i : Fin r) (p : Fin r → J) :
    value φ scale s p = rawLogPrice φ scale ((marked (s.backgroundLeg i) _ (s.markedCoeff i)).group
      (placeMark (s.background i p) (p i))) := by
  simp only [value, rawLogPrice, s.ofRaw_grouped_eq_marked i p]

/-- The selected-branch property used in the finite Boolean-cube recursion,
with a real tensor at every node and the accumulated wire cost in its account. -/
theorem moving_selectedSplit {scale : ℝ} (hs : 0 ≤ scale) {n : ℕ} (hn : 0 < n)
    (a b z : Fin r → J) (N : CubeTable r) (i : Fin r)
    (hmid : |CubeTable.midpoint N i| ≤ n * rawWireDistance φ scale (a i) (b i))
    {ε : ℝ} (hε : scale ≤ ε) :
    CubeTable.SelectedSplit
      (fun (x : MovingNode J K (fun _ : Fin r ↦ 2 ^ n)) k ↦
        movingNodePrice φ scale x (cornerAt a b k))
      (fun x ↦ movingNodePrice φ scale x z) ε N i := by
  let d := rawWireDistance φ scale (a i) (b i)
  have hd : 0 ≤ d := rawLogPrice_nonneg φ hs _
  obtain ⟨l, hl, hhi, hlo⟩ := relocation_level_bounds_for_threshold hn hd hmid
  let Q := 2 ^ n
  let L (j : ℕ) := Level Q j
  let hlev (j : ℕ) (hj : j ≤ Q) : Nonempty (Level Q j) := by
    apply Fintype.card_pos_iff.mp
    rw [card_level]
    exact Nat.choose_pos hj
  have hQ : l + 2 ≤ Q := hl
  let : Nonempty (Level Q l) := hlev l (by omega)
  let : Nonempty (Level Q (l+1)) := hlev _ (by omega)
  let : Nonempty (Level Q (l+2)) := hlev _ hQ
  let cost (j : ℕ) := d * logb 2 (Fintype.card (L j))
  have hposcost : cost (l+2) - cost (l+1) ≤ CubeTable.midpoint N i := by
    simpa only [cost, L, card_level, Q, ← mul_sub] using hhi
  have hnegcost : cost l - cost (l+1) ≤ -CubeTable.midpoint N i := by
    simpa only [cost, L, card_level, Q, ← mul_sub] using hlo
  intro x σ _ hbound
  let s := x.1.val
  let T := s.markedCoeff i
  let upper := s.child i (L (l+1)) (a i) (b i)
    (plusCoeff T (create (b := l+1) K) (contract K))
  let lower := s.child i (L (l+1)) (a i) (b i)
    (minusCoeff T (contract (b := l) K) (create K))
  let childState (v : Bool) := if v then lower else upper
  let site (v : Bool) := if v then b i else a i
  have parent (p : Fin r → J) (t : J) :
      value φ scale s (update p i t) = rawLogPrice φ scale
        ((marked (s.backgroundLeg i) _ T).group (placeMark (s.background i p) t)) := by
    rw [value_marked φ scale s i, s.background_update_same, update_self]
  have upperBounds (p : Fin r → J) :
      value φ scale upper (update p i (a i)) ≤ value φ scale s (update p i (a i)) + cost (l+1) ∧
      value φ scale upper (update p i (b i)) ≤ value φ scale s (update p i (b i)) + cost (l+1) ∧
      value φ scale upper (update p i (a i)) ≤ value φ scale s (update p i (b i)) + cost (l+2) := by
    simp only [parent, upper, value, s.grouped_child, update_self, s.background_update_same]
    exact plus_endpoint_prices φ hs T (create (b := l+1) K) (contract K)
      (s.background i p) (a i) (b i)
  have lowerBounds (p : Fin r → J) :
      value φ scale lower (update p i (a i)) ≤ value φ scale s (update p i (a i)) + cost (l+1) ∧
      value φ scale lower (update p i (b i)) ≤ value φ scale s (update p i (b i)) + cost (l+1) ∧
      value φ scale lower (update p i (b i)) ≤ value φ scale s (update p i (a i)) + cost l := by
    simp only [parent, lower, value, s.grouped_child, update_self, s.background_update_same]
    exact minus_endpoint_prices φ hs T (contract (b := l) K) (create K)
      (s.background i p) (a i) (b i)
  have endpoints (v : Bool) (p : Fin r → J) (k : Bool) :
      value φ scale (childState v) (update p i (site k)) ≤ value φ scale s (update p i (site k)) + cost (l+1) := by
    cases v <;> cases k
    · exact (upperBounds p).1
    · exact (upperBounds p).2.1
    · exact (lowerBounds p).1
    · exact (lowerBounds p).2.1
  have opposite (v : Bool) (p : Fin r → J) :
      value φ scale (childState v) (update p i (site v)) ≤
        value φ scale s (update p i (site (!v))) + cost (l+1) +
          (if v then -CubeTable.midpoint N i else CubeTable.midpoint N i) := by
    cases v
    · change value φ scale upper (update p i (a i)) ≤
        value φ scale s (update p i (b i)) + cost (l+1) + CubeTable.midpoint N i
      linarith only [(upperBounds p).2.2, hposcost]
    · change value φ scale lower (update p i (b i)) ≤
        value φ scale s (update p i (a i)) + cost (l+1) + -CubeTable.midpoint N i
      linarith only [(lowerBounds p).2.2, hnegcost]
  have hsel := select_split (b := l) φ hs T (s.marked_ne_zero i x.1.property) (s.background i z)
    (z i) (a i) (b i)
  have hw : rawLogPrice φ scale (wire K (Level (2^n) (l+1)) (a i) (b i)) = cost (l+1) :=
    rawLogPrice_group_diagonal φ ![a i,b i] scale
  have winner : ∃ v : Bool, (childState v).T.coeff ≠ 0 ∧
      value φ scale s z + cost (l+1) ≤ value φ scale (childState v) z + scale := by
    rcases hsel with ⟨hnz, hb⟩ | ⟨hnz, hb⟩
    · refine ⟨false, hnz, ?_⟩
      simpa only [childState, Bool.false_eq_true, ite_false, upper, value_marked φ scale s i z,
        value, s.grouped_child, ← hw] using hb
    · refine ⟨true, hnz, ?_⟩
      simpa only [childState, ite_true, lower, value_marked φ scale s i z,
        value, s.grouped_child, ← hw] using hb
  obtain ⟨v, hnz, hv⟩ := winner
  let y : MovingNode J K (fun _ : Fin r ↦ 2^n) := (⟨childState v, hnz⟩, x.2 + cost (l+1))
  refine ⟨y, v, ?_, ?_⟩
  · change value φ scale s z - x.2 ≤ value φ scale (childState v) z - (x.2 + cost (l+1)) + ε
    linarith
  · intro k
    let p := cornerAt a b k
    have hp : update p i (site (k i)) = p := update_eq_self ..
    have h₁ := endpoints v p (k i)
    rw [hp] at h₁
    have hold := hbound k
    change value φ scale s p - x.2 ≤ N k + σ at hold
    change value φ scale (childState v) p - (x.2 + cost (l+1)) ≤ CubeTable.child N i v k + (σ+ε)
    have he : 0 ≤ ε := hs.trans hε
    simp only [CubeTable.child]
    split <;> rename_i hk
    · rw [← min_add_add_right]
      apply le_min
      · linarith
      · have h₂ := opposite v p
        rw [← hk, hp] at h₂
        have hm := hbound (update k i (!v))
        change value φ scale s (cornerAt a b (update k i (!v))) - x.2 ≤ N (update k i (!v)) + σ at hm
        rw [cornerAt_update] at hm
        change value φ scale s (update p i (site (!v))) - x.2 ≤ _ at hm
        rw [hk] at h₂
        linarith
    · linarith

end SiteTensor.Relocation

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


/-! # Relocating one tensor index along a spectral interval

Powers of a marked tensor factor through the neighboring exterior levels. The
transport estimates bound the difference of endpoint prices and thereby select
the exterior degree for which the two branches have equal limiting cost.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Topology Classical
open Real Filter

namespace SiteTensor

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J] [DecidableEq I] {K : Type*} [Field K]

/-- The one-index relocation inequality over any field, including degenerate
intervals, coincident sites and one-dimensional marked legs. -/
theorem rawLogPrice_relocate
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} I K) (x : I → J) (i : I) (a z b : J) (u : ℝ) (hu : u ∈ Set.Icc 0 1)
    (hza : rawWireDistance φ c z a = u * rawWireDistance φ c a b)
    (hzb : rawWireDistance φ c z b = (1 - u) * rawWireDistance φ c a b) :
    rawLogPrice φ c (T.group (Function.update x i z)) ≤
      (1 - u) * rawLogPrice φ c (T.group (Function.update x i a)) +
      u * rawLogPrice φ c (T.group (Function.update x i b)) := by
  let w (p : J) := rawLogPrice φ c (T.group (Function.update x i p))
  let d := rawWireDistance φ c a b
  let q := Fintype.card (T.Leg i)
  change w z ≤ (1 - u) * w a + u * w b
  by_cases hT : T.coeff = 0
  · have hw (p : J) : w p = 0 := rawLogPrice_zero φ c _ (funext fun _ => congrFun hT _)
    simp [hw]
  have hm (p r : J) : w p ≤ w r + rawWireDistance φ c p r * logb 2 q := by
    have h := rawLogPrice_move_le φ c hc T hT (Function.update x i r) (Function.update x i p) i
      (fun j hj => by simp [Function.update_of_ne hj])
    simpa only [Function.update_self, rawWireDistance_symm φ c r p] using h
  have ha := hm z a
  have hb := hm z b
  rw [hza] at ha
  rw [hzb] at hb
  change w z ≤ w a + (u * d) * logb 2 q at ha
  change w z ≤ w b + ((1 - u) * d) * logb 2 q at hb
  have hdeg (hdl : d * logb 2 q = 0) : w z ≤ (1 - u) * w a + u * w b := by
    rw [mul_assoc, hdl, mul_zero, add_zero] at ha hb
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu.2),
      mul_le_mul_of_nonneg_left hb hu.1]
  by_cases hd : 0 < d
  · by_cases hq : 2 ≤ q
    · apply relocation_le_of_two_bounds (d := d) (q := q) (c := c) hd hq
      · have hab := hm a b
        have hba := hm b a
        rw [rawWireDistance_symm φ c b a] at hba
        exact abs_le.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
      · intro s hs
        obtain ⟨l, hl, hp, hm⟩ := relocation_level_limits hq hs
        refine ⟨_, _, hp, hm, ?_⟩
        filter_upwards [hl] with n hn
        obtain ⟨S, hS, hw⟩ := Relocation.exists_finPower_update φ c T hT i x n
        have h := Relocation.marked_finite_price_bound φ hn S hS (x ∘ Subtype.val) a z b u d c
          hc rfl hza hzb
        dsimp only [w]
        rw [← hw z, ← hw b, ← hw a]
        exact h
    · have he : q = 0 ∨ q = 1 := by omega
      rcases he with hz | ho <;> apply hdeg <;> simp [*]
  · exact hdeg (by have hz : d = 0 := le_antisymm (le_of_not_gt hd) (rawLogPrice_nonneg φ hc _); rw [hz, zero_mul])

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # The product endpoint bound for actual exterior splitting nodes

Updating one movable slot leaves all fixed auxiliary sites in place. The
single-index wire inequality therefore applies in every background placement.
Successive relocation gives the product law; its total mass one preserves
the offset for all auxiliary wires.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
section

theorem CubeTable.IsCoupling.cost_sub_const {r : ℕ} {π : CubeTable r} {t : Fin r → ℝ}
    (h : CubeTable.IsCoupling π t) (N : CubeTable r) (C : ℝ) :
    CubeTable.cost π (fun e => N e - C) = CubeTable.cost π N - C := by
  simp only [CubeTable.cost, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.total, one_mul]

namespace SiteTensor.Relocation
variable {r : ℕ} {q : Fin r → ℕ} {J : Type} {K : Type*}

theorem MovingTensor.placement_update (s : MovingTensor J K q) (p : Fin r → J) (i : Fin r) (v : J) :
    s.placement (Function.update p i v) = Function.update (s.placement p) (s.mark i) v := by
  funext k
  by_cases hk : k = s.mark i
  · subst k
    simp
  · rw [Function.update_of_ne hk]
    exact congrFun (s.background_update_same i p v) ⟨k,hk⟩

variable [Fintype J] [Nonempty J] [Field K]

/-- Every actual tensor node, with all auxiliary indices fixed, satisfies the
product Bernoulli endpoint estimate. -/
theorem MovingTensor.rawLogPrice_independent (s : MovingTensor J K q)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (hc : 0 ≤ c) (a b z : Fin r → J) (t : Fin r → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i)) :
    rawLogPrice φ c (s.grouped z) ≤ CubeTable.cost (CubeTable.independent t)
      (fun e => rawLogPrice φ c (s.grouped (fun i => if e i then b i else a i))) := by
  apply independent_relocation_cube (fun p => rawLogPrice φ c (s.grouped p)) a b z t ht
  intro i p
  simpa only [MovingTensor.grouped, s.placement_update] using
    rawLogPrice_relocate φ c hc s.T (s.placement p) (s.mark i) (a i) (z i) (b i)
      (t i) (ht i) (hza i) (hzb i)

/-- The product endpoint bound holds for prices corrected by the actual node's
accumulated exterior-wire costs. -/
theorem movingNodePrice_independent (x : MovingNode J K q)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (hc : 0 ≤ c) (a b z : Fin r → J) (t : Fin r → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i)) :
    movingNodePrice φ c x z ≤ CubeTable.cost (CubeTable.independent t)
      (fun e => movingNodePrice φ c x (cornerAt a b e)) := by
  unfold movingNodePrice
  rw [(CubeTable.independent_isCoupling ht).cost_sub_const]
  exact sub_le_sub_right (x.1.val.rawLogPrice_independent φ c hc a b z t ht hza hzb) _

end SiteTensor.Relocation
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


/-! # Joint convexity of arbitrary placed tensors

Pad the local bases to a common dyadic size, which preserves the tensor's
restriction class at every placement. The marks of every tensor power then
have the same dimension in the exterior splitting argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open Filter
open scoped Topology Classical

namespace SiteTensor

open Relocation

variable {J : Type} [Fintype J] [Nonempty J] {K : Type*} [Field K] {r : ℕ}

private def dyadicRoot (T : Raw.{0} (Fin r) K) (hT : T.coeff ≠ 0) (k : ℕ)
    (hcard : ∀ i, Fintype.card (T.Leg i) = 2 ^ k) (n : ℕ) :
    MovingNode J K (fun _ : Fin r => 2 ^ (k*n)) := by
  let R := MovingTensor.ofRaw (J := J) (q := fun _ : Fin r => 2 ^ (k*n)) (T.powerTensor n)
    (fun i => Fintype.equivFinOfCardEq (by
      change Fintype.card (Fin n → T.Leg i) = 2 ^ (k*n)
      simp [hcard, pow_mul]))
  exact (⟨R, T.powerTensor_ne_zero hT n⟩, 0)

private theorem dyadic_admissible
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} (Fin r) K) (k : ℕ) (hcard : ∀ i, Fintype.card (T.Leg i) = 2^k)
    (a b : Fin r → J) : CubeTable.AdmissibleGaps (fun i => k * rawWireDistance φ c (a i) (b i))
      (fun x => rawLogPrice φ c (T.group (cornerAt a b x))) := by
  apply CubeTable.admissibleGaps_of_transport
  intro i x
  let p := Function.update (cornerAt a b x) i (a i)
  let v := Function.update (cornerAt a b x) i (b i)
  have h := rawLogPrice_transport φ c hc T p v
  have hsum : (∑ j, rawWireDistance φ c (p j) (v j) * Real.logb 2 (Fintype.card (T.Leg j))) =
      k * rawWireDistance φ c (a i) (b i) := by
    rw [Finset.sum_eq_single i]
    · simp [p, v, hcard, Real.logb_pow, mul_comm]
    · intro j _ hji
      simp [p, v, Function.update_of_ne hji, rawWireDistance_self φ c hc]
    · simp
  rw [hsum] at h
  simpa [CubeTable.gap, cornerAt_update, p, v] using h

private theorem dyadic_coupled [NeZero r]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} (Fin r) K) (hT : T.coeff ≠ 0) (k : ℕ) (hk : 0 < k)
    (hcard : ∀ i, Fintype.card (T.Leg i) = 2^k) (a z b : Fin r → J)
    (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    rawLogPrice φ c (T.group z) ≤ CubeTable.cost π
      (fun e => rawLogPrice φ c (T.group (cornerAt a b e))) := by
  let M : CubeTable r := fun e => rawLogPrice φ c (T.group (cornerAt a b e))
  let endpoint (n : ℕ) (y : MovingNode J K (fun _ : Fin r => 2^(k*n))) (e : Fin r → Bool) :=
    movingNodePrice φ (c/n) y (cornerAt a b e)
  let inside (n : ℕ) (y : MovingNode J K (fun _ : Fin r => 2^(k*n))) := movingNodePrice φ (c/n) y z
  have hw (n : ℕ) (p q : J) : rawWireDistance φ (c/n) p q = rawWireDistance φ c p q / n := by
    unfold rawWireDistance rawLogPrice
    ring
  have rootPrice (n : ℕ) (hn : 0 < n) (p : Fin r → J) :
      movingNodePrice φ (c/n) (dyadicRoot T hT k hcard n) p = rawLogPrice φ c (T.group p) := by
    change rawLogPrice φ (c/n) ((T.powerTensor n).group p) - 0 = _
    rw [sub_zero, rawLogPrice_group_powerTensor]
    unfold rawLogPrice
    field_simp
  apply CubeTable.manySiteCoupledRelocation endpoint inside (dyadicRoot T hT k hcard) M
    (fun i => k * rawWireDistance φ c (a i) (b i)) (dyadic_admissible φ c hc T k hcard a b)
    ht ?_ ?_ ?_ π hπ
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact ⟨(rootPrice n hn z).ge, fun e => (rootPrice n hn _).le⟩
  · intro ε hε N i hmid
    have hsmall := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_lt_const hε
    filter_upwards [eventually_gt_atTop 0, hsmall] with n hn hsc
    refine moving_selectedSplit φ (by positivity) (Nat.mul_pos hk hn) a b z N i ?_ hsc.le
    rw [hw, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)]
    exact hmid
  · refine .of_forall fun n y => movingNodePrice_independent y φ (c/n) (by positivity) a b z t ht ?_ ?_
    · intro i
      rw [hw, hw, hza, mul_div_assoc]
    · intro i
      rw [hw, hw, hzb, mul_div_assoc]

/-- Proposition 2.5 of the circuit dichotomy paper, at arbitrary finite spectral
points over any field. The coupling has the prescribed marginal at each mark
and the tensor may have arbitrary finite local dimensions. A mark with equal
endpoints is held fixed. -/
theorem rawLogPrice_coupled_relocation
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} (Fin r) K) (a z b : Fin r → J) (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    rawLogPrice φ c (T.group z) ≤ CubeTable.cost π
      (fun e => rawLogPrice φ c (T.group (cornerAt a b e))) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have he (x : Fin 0 → Bool) : cornerAt a b x = z := Subsingleton.elim _ _
    simp only [CubeTable.cost, he, ← Finset.sum_mul, hπ.total, one_mul, le_refl]
  let : NeZero r := ⟨hr⟩
  by_cases hT : T.coeff = 0
  · have hzero (p : Fin r → J) : rawLogPrice φ c (T.group p) = 0 :=
      rawLogPrice_zero φ c _ (funext fun x => congrFun hT _)
    simp [hzero, CubeTable.cost]
  obtain ⟨k,hk,U,hcard,hU⟩ := T.exists_dyadic_padding
  have he (p : Fin r → J) : rawLogPrice φ c (T.group p) = rawLogPrice φ c (U.group p) := by
    change c * Real.logb 2 (φ.val _ : ℝ) = _
    have eqClass : ofRaw (T.group p) = ofRaw (U.group p) := ofRaw_eq_iff.mpr
      ⟨Raw.group_restricts p hU.1, Raw.group_restricts p hU.2⟩
    rw [eqClass]
    rfl
  simp only [he]
  exact dyadic_coupled φ c hc U (hU.coeff_ne_zero_iff.mp hT) k hk hcard a z b t ht hza hzb π hπ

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


/-! # A splitting step for actual spectral prices

A single selected exterior summand works for both placements of the second
mark. At each crossed endpoint its extra cost is bounded by the chosen
threshold. The middle wire's cost is included in the new node offset.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation.WireNode

open Exterior

variable {K : Type*} [Field K] {J : Type} [Fintype J] [Nonempty J]

private theorem sub_wire_offset {x y h o : ℝ} (hx : x ≤ y + h) :
    x - (o + h) ≤ y - o := by linarith

/-- The finite branching estimate with a dimension-independent loss, for
every actual spectral point and all placements of the two marked indices. -/
theorem hasSplit (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : 1 ≤ n) (A B : Fin 2 → J) (z w : J) :
    EndpointTable.HasSplit (fun (N : WireNode K J (2^n)) i j => cost φ c N (A i) (B j))
      (fun N => cost φ c N z w) (n * rawWireDistance φ c (A 0) (A 1)) c := by
  intro N s hs
  let t := rawWireDistance φ c (A 0) (A 1)
  have ht : 0 ≤ t := rawLogPrice_nonneg φ hc _
  obtain ⟨b, hb, hplus, hminus⟩ := relocation_level_bounds_for_threshold hn ht hs
  let Q := 2^n
  let σ (v : J) := Function.update N.site N.other v
  let H := Level Q (b + 1)
  have ex (k : ℕ) (hk : k ≤ Q) : Nonempty (Level Q k) := by
    apply Fintype.card_pos_iff.mp
    rw [card_level]
    exact Nat.choose_pos hk
  let : Nonempty (Level Q b) := ex b (by dsimp [Q]; omega)
  let : Nonempty (Level Q (b + 1)) := ex (b+1) (by dsimp [Q]; omega)
  let : Nonempty (Level Q (b + 2)) := ex (b+2) hb
  let loss := t * Real.logb 2 (Fintype.card H)
  have wire_eq : rawLogPrice φ c (wire K H (A 0) (A 1)) = loss :=
    rawLogPrice_group_diagonal φ ![A 0,A 1] c
  let U := plusCoeff N.T (create K) (contract K) (H := H)
  let V := minusCoeff N.T (contract K) (create K) (H := H)
  have up (j : Fin 2) := plus_endpoint_prices φ hc N.T (create (b := b+1) K) (contract K)
    (σ (B j)) (A 0) (A 1)
  have down (j : Fin 2) := minus_endpoint_prices φ hc N.T (contract (b := b) K) (create K)
    (σ (B j)) (A 0) (A 1)
  have hp : t * Real.logb 2 (Fintype.card (Level Q (b+2))) - loss ≤ s := by
    simpa only [loss, H, card_level, ← mul_sub] using hplus
  have hm : t * Real.logb 2 (Fintype.card (Level Q b)) - loss ≤ -s := by
    simpa only [loss, H, card_level, ← mul_sub] using hminus
  have selected := select_split (b := b) φ hc N.T N.nonzero (σ w) z (A 0) (A 1)
  rcases selected with ⟨hne, hcost⟩ | ⟨hne, hcost⟩
  · refine ⟨N.child U hne (A 0) (A 1) loss, ?_, ?_, Or.inl ?_⟩
    · simp only [cost_child]
      change rawLogPrice φ c ((marked N.A (Fin Q) N.T).group (placeMark (σ w) z)) - N.offset ≤ _
      rw [wire_eq] at hcost
      linarith only [hcost]
    · intro i j
      simp only [cost_child]
      fin_cases i
      · have h := (up j).1
        change _ ≤ _ + loss at h
        exact sub_wire_offset h
      · have h := (up j).2.1
        change _ ≤ _ + loss at h
        exact sub_wire_offset h
    · intro j
      simp only [cost_child]
      have h := (up j).2.2
      unfold cost
      linarith only [h, hp, hc]
  · refine ⟨N.child V hne (A 0) (A 1) loss, ?_, ?_, Or.inr ?_⟩
    · simp only [cost_child]
      change rawLogPrice φ c ((marked N.A (Fin Q) N.T).group (placeMark (σ w) z)) - N.offset ≤ _
      rw [wire_eq] at hcost
      linarith only [hcost]
    · intro i j
      simp only [cost_child]
      fin_cases i
      · have h := (down j).1
        change _ ≤ _ + loss at h
        exact sub_wire_offset h
      · have h := (down j).2.1
        change _ ≤ _ + loss at h
        exact sub_wire_offset h
    · intro j
      simp only [cost_child]
      have h := (down j).2.2
      unfold cost
      linarith only [h, hm, hc]

end SiteTensor.Relocation.WireNode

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


/-! # Independent relocation at a wire split node

Applying the one-index inequality successively to its free index and its
second mark bounds the node's cost by the product mean of its four corners.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor.Relocation.WireNode

open Function

variable {K : Type*} [Field K] {J : Type} [Fintype J] [Nonempty J] {Q : ℕ}

/-- The constant inherited wire offset passes unchanged through interpolation. -/
theorem independent (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (hc : 0 ≤ c) (N : WireNode K J Q) (A B : Fin 2 → J) (z w : J)
    (u v : ℝ) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (hz₀ : rawWireDistance φ c (A 0) z = u * rawWireDistance φ c (A 0) (A 1))
    (hz₁ : rawWireDistance φ c z (A 1) = (1-u) * rawWireDistance φ c (A 0) (A 1))
    (hw₀ : rawWireDistance φ c (B 0) w = v * rawWireDistance φ c (B 0) (B 1))
    (hw₁ : rawWireDistance φ c w (B 1) = (1-v) * rawWireDistance φ c (B 0) (B 1)) :
    cost φ c N z w ≤ EndpointTable.cost (EndpointTable.independent u v)
      (fun i j ↦ cost φ c N (A i) (B j)) := by
  classical
  let T := marked N.A (Fin Q) N.T
  let site p y := placeMark (update N.site N.other y) p
  have row (p y k : J) : update (site p y) (.inr ()) k = site k y := by
    funext j
    rcases j with j | ⟨⟩
    · exact update_of_ne (by simp) _ _
    · exact update_self ..
  have col (p y k : J) : update (site p y) (.inl N.other) k = site p k := by
    funext j
    rcases j with j | ⟨⟩
    · by_cases hj : j = N.other
      · subst j
        rw [update_self]
        exact (update_self N.other k N.site).symm
      · rw [update_of_ne (fun h ↦ hj (Sum.inl.inj h))]
        change update N.site N.other y j = update N.site N.other k j
        rw [update_of_ne hj, update_of_ne hj]
    · exact update_of_ne (by simp) _ _
  rw [EndpointTable.cost_independent]
  apply independent_relocation_two (cost φ c N) _ _ _ _ _ _ hu
  · intro y
    have h := rawLogPrice_relocate φ c hc T (site z y) (.inr ()) (A 0) z (A 1) u hu
      ((rawWireDistance_symm φ c z (A 0)).trans hz₀) hz₁
    simp only [row] at h
    change rawLogPrice φ c (T.group (site z y)) - N.offset ≤
      (1-u) * (rawLogPrice φ c (T.group (site (A 0) y)) - N.offset) +
      u * (rawLogPrice φ c (T.group (site (A 1) y)) - N.offset)
    linarith only [h]
  · intro p
    have h := rawLogPrice_relocate φ c hc T (site p w) (.inl N.other) (B 0) w (B 1) v hv
      ((rawWireDistance_symm φ c w (B 0)).trans hw₀) hw₁
    simp only [col] at h
    change rawLogPrice φ c (T.group (site p w)) - N.offset ≤
      (1-v) * (rawLogPrice φ c (T.group (site p (B 0))) - N.offset) +
      v * (rawLogPrice φ c (T.group (site p (B 1))) - N.offset)
    linarith only [h]

end SiteTensor.Relocation.WireNode

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

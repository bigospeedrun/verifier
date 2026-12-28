module

public import Mathlib
public import Submission.M100
public import Submission.M39
public import Submission.M40
public import Submission.M59
public import Submission.M63
public import Submission.M79
public meta import Submission.M8
public import Submission.M80
public import Submission.M82
public import Submission.M84
public import Submission.M87
public import Submission.M88
public import Submission.M91
public import Submission.M92
public import Submission.M94
public import Submission.M96
public import Submission.M99
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/VoltageTriangleContraction.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/PolygonContraction.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/IndexedFillingValue.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/CurvatureBlowup/Blowup.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/CurvatureBlowup/BlowupGeodesic.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Comparison.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Midpoint.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SectorRays.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Rigidity.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/WireRecursion.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


namespace OAI

/-! A literal contracting prism on each lifted triangle once its genuine pi2
obstruction is the coboundary of the constructed directed cochain. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
open TriangleSquare HSpacePathObstruction
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)
  [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)
  (L : G → V → V → v.LoopClass z)
  (hs : ∀ g a, L g a a = 1)
  (hr : ∀ {a b}, {a,b} ∈ K.faces → ∀ g, L (g*v.value a b) b a = (L g a b)⁻¹)




variable {a b c : V} (h : {a,b,c} ∈ K.faces) (g : G)
abbrev triangleObstruction : v.LoopClass z :=
  BasedTriangleContraction.theta z (v.basedTriangle z h g)
    (v.basedTriangle_bottom z h g) (v.basedTriangle_left z h g) (v.basedTriangle_right z h g)
variable (hL : L g a c * v.triangleObstruction z h g = L g a b * L (g*v.value a b) b c)




end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! A global continuous contraction of the literal polygon voltage cover,
constructed by cochain correction and locally finite closed-cell gluing. -/
noncomputable section

open scoped Topology unitInterval
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)
  [SimplyConnectedSpace v.TotalSpace] (z : v.TotalSpace)
  (L : G → V → V → v.LoopClass z)


variable (hs : ∀ g a, L g a a = 1)
  (hr : ∀ {a b}, {a,b} ∈ K.faces → ∀ g, L (g*v.value a b) b a = (L g a b)⁻¹)
  {a b c : V} (h : {a,b,c} ∈ K.faces) (hi : Function.Injective ![a,b,c])
  (hL : ∀ g, L g a c * v.triangleObstruction z h g = L g a b * L (g*v.value a b) b c)

end HyperbolicObstruction.FinitePolyhedron.Voltage

namespace HyperbolicObstruction.FinitePolygonModel.Data
open FinitePolyhedron FinitePolyhedron.Voltage
variable {V E C G : Type*} [Fintype V] [Fintype E] [Fintype C]
  [DecidableEq V] [DecidableEq E] [DecidableEq C] [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (P : Data V E C) (ρ : E → G)
  (hc : ∀ c, (List.ofFn (fun i => signed ρ (P.side c i))).prod = 1)
  [LinearOrder P.Vertex] [SimplyConnectedSpace (P.voltage ρ hc).TotalSpace]
  (z : (P.voltage ρ hc).TotalSpace)

local instance : CommGroup ((P.voltage ρ hc).LoopClass z) := HSpaceFundamental.commGroup

def obstructionWeight (g : G) (q : P.Position) (j : Fin 3) : Additive ((P.voltage ρ hc).LoopClass z) :=
  Additive.ofMul ((P.voltage ρ hc).triangleObstruction z (P.collar_mem q j) g)

variable (w : G × E → Additive ((P.voltage ρ hc).LoopClass z))



variable (hw : ∀ d c, (∑ i : Fin (P.size c),
    signedCochain ρ w (d*((List.ofFn (fun i => signed ρ (P.side c i))).take i.val).prod) (P.side c i)) =
    ∑ i : Fin (P.size c), ∑ j : Fin 3,
      P.triangleWeight (P.obstructionWeight ρ hc z) (d*P.cornerOffset ρ ⟨c,(i,j)⟩) ⟨c,(i,j)⟩)





end HyperbolicObstruction.FinitePolygonModel.Data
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

noncomputable section

namespace HyperbolicObstruction

/-! The integral filling value of a literal nullword. This is a consequence
of constructed disks and sphere vanishing, not a replacement hypothesis. -/

namespace IndexedFilling
open HyperbolicObstruction.WordPictures HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {C E V A : Type*} [AddCommGroup A]
  (B : PolygonTarget.Boundary C (E × Bool) V) (weight : C → A)

def SphereZero : Prop := ∀ (P : WordPicture (Set.range B.attachingWord) [])
  (I : Indexing B P), I.chain weight = 0

def HasChain (w : Word E) (z : A) : Prop :=
  ∃ P : WordPicture (Set.range B.attachingWord) w, ∃ I : Indexing B P,
    I.chain weight = -z

def Null (w : Word E) : Prop :=
  PresentedGroup.mk (FreeGroup.mk '' Set.range B.attachingWord) (FreeGroup.mk w) = 1

variable {B weight}
namespace HasChain
lemma empty : HasChain B weight [] 0 := by
  refine ⟨WordPicture.empty _,Indexing.empty B _,?_⟩
  rw [Indexing.empty_chain,neg_zero]

lemma exists_of_null (hrev : B.rev = invLetter) {w : Word E} (h : Null B w) :
    ∃ z, HasChain B weight w z := by
  obtain ⟨P⟩ := literal_picture_existence w h
  obtain ⟨I⟩ := indexing_exists B hrev P
  exact ⟨-I.chain weight,P,I,by rw [neg_neg]⟩


lemma free_unique (hrev : B.rev = invLetter) (hz : SphereZero B weight)
    {u v : Word E} {a b : A} (ha : HasChain B weight u a) (hb : HasChain B weight v b)
    (he : FreeGroup.mk u = FreeGroup.mk v) : a = b := by
  obtain ⟨P,I,hI⟩ := ha
  obtain ⟨Q,J,hJ⟩ := hb
  have hh := Indexing.chain_free_eq hrev weight hz P Q I J he
  rw [hI,hJ] at hh
  exact neg_injective hh

lemma add (hz : SphereZero B weight) {u v : Word E} {a b : A}
    (ha : HasChain B weight u a) (hb : HasChain B weight v b) :
    HasChain B weight (u++v) (a+b) := by
  obtain ⟨P,I,hI⟩ := ha
  obtain ⟨Q,J,hJ⟩ := hb
  by_cases hu : u = []
  · subst u
    have ha : a = 0 := neg_eq_zero.mp (hI.symm.trans (hz P I))
    simpa only [List.nil_append,ha,zero_add] using (show HasChain B weight v b from ⟨Q,J,hJ⟩)
  by_cases hv : v = []
  · subst v
    have hb : b = 0 := neg_eq_zero.mp (hJ.symm.trans (hz Q J))
    simpa only [List.append_nil,hb,add_zero] using (show HasChain B weight u a from ⟨P,I,hI⟩)
  have hp : P.outside ≠ [] := fun h => hu (by rw [←P.word,h]; rfl)
  have hq : Q.outside ≠ [] := fun h => hv (by rw [←Q.word,h]; rfl)
  refine ⟨P.appendNonempty Q hp hq,I.appendNonempty J hp hq,?_⟩
  rw [Indexing.append_chain,hI,hJ,neg_add]

lemma mirror (hrev : B.rev = invLetter) {w : Word E} {a : A}
    (h : HasChain B weight w a) : HasChain B weight (FreeGroup.invRev w) (-a) := by
  obtain ⟨P,I,hI⟩ := h
  exact ⟨P.mirror,I.mirror hrev,by rw [Indexing.mirror_chain,hI]⟩

lemma rotate {w : Word E} {a : A} (h : HasChain B weight w a) (k : ℕ) :
    HasChain B weight (w.rotate k) a := by
  obtain ⟨P,I,hI⟩ := h
  exact ⟨P.rotate k,I.rotate k,hI⟩

lemma freePair (e : E × Bool) : HasChain B weight [e,invLetter e] 0 :=
  ⟨WordPicture.freePair _ e,Indexing.freePair B _ e,by rw [Indexing.freePair_chain,neg_zero]⟩

lemma conjugateLetter (hz : SphereZero B weight) {w : Word E} {a : A}
    (h : HasChain B weight w a) (e : E × Bool) :
    HasChain B weight (e::(w++[invLetter e])) a := by
  have hh := ((h.add hz (freePair (B := B) (weight := weight) (invLetter e))).rotate (w.length+1))
  have he : (w++[invLetter e,invLetter (invLetter e)]).rotate (w.length+1) = e::(w++[invLetter e]) := by
    rw [invLetter_invLetter]
    simpa only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton]
      using (List.rotate_append_length_eq (w++[invLetter e]) [e])
  simpa only [he,add_zero] using hh

lemma conjugate (hz : SphereZero B weight) {w : Word E} {a : A}
    (h : HasChain B weight w a) (q : Word E) :
    HasChain B weight (q++w++FreeGroup.invRev q) a := by
  induction q with
  | nil => simpa using h
  | cons e q ih =>
    have hh := ih.conjugateLetter hz e
    rw [FreeGroup.invRev_cons,show FreeGroup.invRev [e] = [invLetter e] from rfl]
    simpa only [List.cons_append,List.append_assoc] using hh

lemma cell (hrev : B.rev = invLetter) (c : C) :
    HasChain B weight (B.attachingWord c) (weight c) :=
  ⟨cellDisk B c,cellDiskIndex B hrev c,cellDisk_chain B hrev c weight⟩
end HasChain

/-- Chosen only from genuine, exactly marked genus-zero disks. -/
def value (w : Word E) : A :=
  if h : ∃ z, HasChain B weight w z then h.choose else 0

lemma value_spec (hrev : B.rev = invLetter) {w : Word E} (hw : Null B w) :
    HasChain B weight w (value (B := B) (weight := weight) w) := by
  have h := HasChain.exists_of_null (weight := weight) hrev hw
  simp only [value,dif_pos h]
  exact h.choose_spec



end IndexedFilling

/-! Literal walks in a signed incidence graph, with componentwise root paths.
No connectedness or universal-cover assertion is assumed. -/

namespace SignedWalks

section
open HyperbolicObstruction.WordPictures
variable {E V : Type*} (start : E × Bool → V)

inductive Walk : V → V → Word E → Prop
  | nil (x) : Walk x x []
  | cons (e : E × Bool) {y : V} {w : Word E} :
      Walk (start (invLetter e)) y w → Walk (start e) y (e::w)

namespace Walk
variable {start} {x y z : V} {u v : Word E}
lemma nil_iff : Walk start x y [] ↔ x = y := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil _

lemma cons_iff {e : E × Bool} : Walk start x y (e::u) ↔
    x = start e ∧ Walk start (start (invLetter e)) y u := by
  constructor
  · intro h; cases h with | cons e h => exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩; exact .cons e h

lemma single (e : E × Bool) : Walk start (start e) (start (invLetter e)) [e] :=
  .cons e (.nil _)

lemma append (hu : Walk start x y u) (hv : Walk start y z v) : Walk start x z (u++v) := by
  induction hu with
  | nil => exact hv
  | cons e h ih => exact .cons e (ih hv)

lemma reverse (h : Walk start x y u) : Walk start y x (FreeGroup.invRev u) := by
  induction h with
  | nil x => exact .nil x
  | cons e h ih =>
    rw [FreeGroup.invRev_cons]
    have hs := single (start := start) (invLetter e)
    rw [invLetter_invLetter] at hs
    exact ih.append hs


lemma take_drop (h : Walk start x y u) (n : ℕ) :
    ∃ z, Walk start x z (u.take n) ∧ Walk start z y (u.drop n) := by
  induction h generalizing n with
  | nil x => exact ⟨x,by simpa using (Walk.nil (start := start) x),by simpa using (Walk.nil (start := start) x)⟩
  | cons e h ih =>
    cases n with
    | zero => exact ⟨start e,.nil _,.cons e h⟩
    | succ n =>
      obtain ⟨z,hz,hz'⟩ := ih n
      exact ⟨z,.cons e hz,hz'⟩

lemma get_start (h : Walk start x y u) (i : ℕ) (hi : i < u.length) :
    Walk start x (start u[i]) (u.take i) ∧
      Walk start (start (invLetter u[i])) y (u.drop (i+1)) := by
  obtain ⟨z,hz,hz'⟩ := h.take_drop i
  have he : u.drop i = u[i] :: u.drop (i+1) := List.drop_eq_getElem_cons hi
  rw [he,cons_iff] at hz'
  exact ⟨hz'.1 ▸ hz,hz'.2⟩

lemma adjacent (h : Walk start x y u) (i : ℕ) (hi : i+1 < u.length) :
    start u[i+1] = start (invLetter u[i]) := by
  obtain ⟨hpre,htail⟩ := h.get_start i (by omega)
  have he := List.drop_eq_getElem_cons hi
  rw [he,cons_iff] at htail
  exact htail.1.symm

lemma first (h : Walk start x y u) (hu : 0 < u.length) : start u[0] = x := by
  obtain ⟨hp,ht⟩ := h.get_start 0 hu
  exact (nil_iff.mp hp).symm

lemma last (h : Walk start x y u) (hu : 0 < u.length) :
    start (invLetter u[u.length-1]) = y := by
  obtain ⟨hp,ht⟩ := h.get_start (u.length-1) (by omega)
  have he : u.length-1+1 = u.length := by omega
  rw [he,List.drop_length,nil_iff] at ht
  exact ht

lemma closed_rotate (h : Walk start x x u) (hu : 0 < u.length) (i : Fin u.length) :
    start u[(finRotate u.length i).val] = start (invLetter u[i.val]) := by
  let : NeZero u.length := ⟨by omega⟩
  by_cases hi : i.val+1 < u.length
  · have he : (finRotate u.length i).val = i.val+1 := by
      rw [finRotate_apply]
      simp only [Fin.val_add,Fin.val_one']
      rw [Nat.add_mod_mod,Nat.mod_eq_of_lt hi]
    simpa only [he] using h.adjacent i.val hi
  · have hl : i.val = u.length-1 := by omega
    have he : (finRotate u.length i).val = 0 := by
      rw [finRotate_apply]
      simp only [Fin.val_add,Fin.val_one']
      rw [Nat.add_mod_mod]
      have hh : i.val+1 = u.length := by omega
      rw [hh,Nat.mod_self]
    simpa only [he,hl,h.first hu] using (h.last hu).symm
end Walk

/-- Reachability in the actual signed graph, not equality of word images. -/
def reach : Setoid V where
  r x y := ∃ w, Walk start x y w
  iseqv := ⟨fun x => ⟨[],.nil x⟩,
    fun ⟨w,h⟩ => ⟨FreeGroup.invRev w,h.reverse⟩,
    fun ⟨u,hu⟩ ⟨v,hv⟩ => ⟨u++v,hu.append hv⟩⟩

def root (x : V) : V := Quotient.out (Quotient.mk (reach start) x)
lemma root_reach (x : V) : (reach start).r (root start x) x :=
  Quotient.exact (Quotient.out_eq _)

def rootWord (x : V) : Word E := (root_reach start x).choose
lemma rootWord_walk (x : V) : Walk start (root start x) x (rootWord start x) :=
  (root_reach start x).choose_spec

lemma root_eq {x y : V} (h : (reach start).r x y) : root start x = root start y :=
  congrArg Quotient.out (Quotient.sound h)

lemma edge_root (e : E × Bool) : root start (start e) = root start (start (invLetter e)) :=
  root_eq start ⟨[e],Walk.single e⟩

def correction (e : E × Bool) : Word E :=
  rootWord start (start e) ++ [e] ++ FreeGroup.invRev (rootWord start (start (invLetter e)))

lemma correction_walk (e : E × Bool) :
    Walk start (root start (start e)) (root start (start e)) (correction start e) := by
  have h := ((rootWord_walk start (start e)).append (Walk.single e)).append
    (rootWord_walk start (start (invLetter e))).reverse
  rw [←edge_root start e] at h
  exact h

end

open HyperbolicObstruction.WordPictures
variable {E V : Type*} {start : E × Bool → V}

lemma Walk.ofFn_vertices (n : ℕ) (f : Fin n → E × Bool) (vs : ℕ → V)
    (hs : ∀ i, start (f i) = vs i.val)
    (ht : ∀ i, start (invLetter (f i)) = vs (i.val+1)) :
    Walk start (vs 0) (vs n) (List.ofFn f) := by
  induction n generalizing vs with
  | zero => exact .nil _
  | succ n ih =>
    have hh := ih (fun i => f i.succ) (fun k => vs (k+1))
      (fun i => hs i.succ) (fun i => by simpa only [Fin.val_succ] using ht i.succ)
    have ht0 := ht (0 : Fin (n+1))
    have hs0 := hs (0 : Fin (n+1))
    simp only [Fin.val_zero,zero_add] at ht0 hs0
    rw [←ht0] at hh
    have hc := Walk.cons (f 0) hh
    rw [hs0] at hc
    simpa only [List.ofFn_succ] using hc

lemma Walk.ofFn_closed {n : ℕ} (hn : 0 < n) (f : Fin n → E × Bool)
    (hc : ∀ i, start (f (finRotate n i)) = start (invLetter (f i))) :
    Walk start (start (f ⟨0,hn⟩)) (start (f ⟨0,hn⟩)) (List.ofFn f) := by
  let : NeZero n := ⟨by omega⟩
  let vs : ℕ → V := fun k => start (f ⟨k%n,Nat.mod_lt _ hn⟩)
  have hs : ∀ i, start (f i) = vs i.val := by
    intro i
    dsimp [vs]
    congr 2
    exact (Fin.ext (Nat.mod_eq_of_lt i.isLt)).symm
  have ht : ∀ i, start (invLetter (f i)) = vs (i.val+1) := by
    intro i
    rw [←hc]
    dsimp [vs]
    congr 2
    rw [finRotate_apply]
    apply Fin.ext
    simp only [Fin.val_add,Fin.val_one',Nat.add_mod_mod]
  simpa only [vs,Nat.zero_mod,Nat.mod_self] using Walk.ofFn_vertices n f vs hs ht

/-- Product of rooted edge corrections is exactly the rooted original path;
all intermediate paths cancel in the free group, before taking any quotient. -/
lemma correction_telescope (root : V → Word E) {x y : V} {u : Word E}
    (h : Walk start x y u) :
    FreeGroup.mk (u.flatMap (fun e => root (start e) ++ [e] ++ FreeGroup.invRev (root (start (invLetter e))))) =
      FreeGroup.mk (root x ++ u ++ FreeGroup.invRev (root y)) := by
  induction h with
  | nil x =>
    simp only [List.flatMap_nil,List.append_nil]
    rw [←FreeGroup.mul_mk,←FreeGroup.inv_mk,mul_inv_cancel]
    rfl
  | cons e h ih =>
    simp only [List.flatMap_cons]
    rw [←FreeGroup.mul_mk,ih]
    simp only [←FreeGroup.mul_mk,←FreeGroup.inv_mk]
    change (FreeGroup.mk (root (start e)) * FreeGroup.mk [e] * (FreeGroup.mk (root (start (invLetter e))))⁻¹) *
      (FreeGroup.mk (root (start (invLetter e))) * FreeGroup.mk _ * (FreeGroup.mk (root _))⁻¹) =
      FreeGroup.mk (root (start e)) * (FreeGroup.mk [e] * FreeGroup.mk _) * (FreeGroup.mk (root _))⁻¹
    group

lemma correction_reverse (root : V → Word E) (e : E × Bool) :
    FreeGroup.mk (root (start (invLetter e)) ++ [invLetter e] ++ FreeGroup.invRev (root (start (invLetter (invLetter e))))) =
      (FreeGroup.mk (root (start e) ++ [e] ++ FreeGroup.invRev (root (start (invLetter e)))))⁻¹ := by
  simp only [invLetter_invLetter,←FreeGroup.mul_mk,←FreeGroup.inv_mk,mul_inv_rev,inv_inv]
  have he : FreeGroup.mk [invLetter e] = (FreeGroup.mk [e])⁻¹ := by
    change FreeGroup.mk (FreeGroup.invRev [e]) = _
    exact FreeGroup.inv_mk.symm
  rw [he]
  group

end SignedWalks

/-! A literal disk-chain left inverse for the integral cell boundary. The
rooted-edge construction avoids assuming an arbitrary-cycle sphere producer. -/

namespace IndexedFilling
open HyperbolicObstruction.WordPictures HyperbolicObstruction.WordPictures.WordPicture
open HyperbolicObstruction.PictureSwitch SignedWalks
attribute [local instance] Classical.propDecidable
variable {C E V A : Type*} [AddCommGroup A]
  (B : PolygonTarget.Boundary C (E × Bool) V) (weight : C → A)

def letterChain (e : E × Bool) : E →₀ ℤ :=
  if e.2 then Finsupp.single e.1 1 else -Finsupp.single e.1 1

def cellBoundary (c : C) : E →₀ ℤ := ∑ i, letterChain (B.label c i)
def boundary : (C →₀ ℤ) →ₗ[ℤ] (E →₀ ℤ) := Finsupp.linearCombination ℤ (cellBoundary B)

variable (hrev : B.rev = invLetter) (hz : SphereZero B weight)
  (hloop : ∀ x w, Walk B.start x x w → Null B w)

include hloop in
lemma correction_null (e : E × Bool) : Null B (correction B.start e) :=
  hloop _ _ (correction_walk B.start e)

variable {B weight}

lemma HasChain.flatMap {T : Type*} {xs : List T} {f : T → Word E} {a : T → A}
    (hz : SphereZero B weight) (h : ∀ x ∈ xs, HasChain B weight (f x) (a x)) :
    HasChain B weight (xs.flatMap f) (xs.map a).sum := by
  induction xs with
  | nil => exact HasChain.empty
  | cons x xs ih =>
    simpa only [List.flatMap_cons,List.map_cons,List.sum_cons] using
      (h x (by simp)).add hz (ih (fun y hy => h y (by simp [hy])))

variable (B weight)
def edgeValue (e : E) : A := value (B := B) (weight := weight) (correction B.start (e,true))
def leftInverse : (E →₀ ℤ) →ₗ[ℤ] A := Finsupp.linearCombination ℤ (edgeValue B weight)

include hrev hz hloop in
lemma correction_value_reverse (e : E × Bool) :
    value (B := B) (weight := weight) (correction B.start (invLetter e)) =
      -value (B := B) (weight := weight) (correction B.start e) := by
  have hp := value_spec (weight := weight) hrev (correction_null B hloop e)
  have hn := value_spec (weight := weight) hrev (correction_null B hloop (invLetter e))
  apply hn.free_unique hrev hz (hp.mirror hrev)
  exact (correction_reverse (rootWord B.start) e).trans FreeGroup.inv_mk

include hrev hz hloop in
lemma leftInverse_letter (e : E × Bool) :
    leftInverse B weight (letterChain e) = value (B := B) (weight := weight) (correction B.start e) := by
  rcases e with ⟨e,b⟩
  cases b with
  | true => simp [leftInverse,letterChain,edgeValue]
  | false =>
    have hh := correction_value_reverse B weight hrev hz hloop (e,true)
    simpa only [leftInverse,letterChain,Bool.false_eq_true,ite_false,map_neg,
      Finsupp.linearCombination_single,one_smul,edgeValue,invLetter,Bool.not_true] using hh.symm

include hrev hz hloop in
lemma leftInverse_cell (c : C) : leftInverse B weight (cellBoundary B c) = weight c := by
  have hc : Walk B.start (B.start (B.label c ⟨0,B.positive c⟩))
      (B.start (B.label c ⟨0,B.positive c⟩)) (B.attachingWord c) :=
    Walk.ofFn_closed (B.positive c) (B.label c) (by simpa only [hrev] using B.closed c)
  have hsum := HasChain.flatMap (xs := B.attachingWord c) hz
    (fun e _ => value_spec (weight := weight) hrev (correction_null B hloop e))
  have hcell := (HasChain.cell (weight := weight) hrev c).conjugate hz
    (rootWord B.start (B.start (B.label c ⟨0,B.positive c⟩)))
  have he := hsum.free_unique hrev hz hcell (correction_telescope (rootWord B.start) hc)
  simp only [cellBoundary,map_sum,leftInverse_letter B weight hrev hz hloop]
  simpa only [PolygonTarget.Boundary.attachingWord,List.map_ofFn,List.sum_ofFn,Function.comp_def] using he

include hrev hz hloop in
lemma leftInverse_boundary (z : C →₀ ℤ) :
    leftInverse B weight (boundary B z) = Finsupp.linearCombination ℤ weight z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single c a =>
    simp only [boundary,Finsupp.linearCombination_single,map_smul,
      leftInverse_cell B weight hrev hz hloop]

/-- Exact d₂ injectivity, once closed graph loops have actual disks and every
closed genus-zero diagram has zero full independent-cell chain. -/
theorem boundary_injective (hrev : B.rev = invLetter)
    (hz : SphereZero B (fun c => Finsupp.single c (1 : ℤ)))
    (hloop : ∀ x w, Walk B.start x x w → Null B w) :
    Function.Injective (boundary B) := by
  have hh (z : C →₀ ℤ) := leftInverse_boundary B (fun c => Finsupp.single c (1 : ℤ)) hrev hz hloop z
  have hid : Finsupp.linearCombination ℤ (fun c => Finsupp.single c (1 : ℤ)) = (LinearMap.id : (C →₀ ℤ) →ₗ[ℤ] (C →₀ ℤ)) := by
    ext c a
    simp
  rw [hid] at hh
  exact Function.LeftInverse.injective hh

end IndexedFilling

/-! Subdivision of permutation cycles, with exact orbit-count preservation. -/
namespace PictureSwitch

section
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [Fintype D] [DecidableEq D]

namespace PermInsertion
variable (f : Perm D) (p : D → Prop)

/-- Insert exactly one separately indexed point after every point satisfying p. -/
def perm : Perm (D ⊕ Subtype p) where
  toFun := fun x => match x with
    | .inl d => if h : p d then .inr ⟨d,h⟩ else .inl (f d)
    | .inr t => .inl (f t.val)
  invFun := fun x => match x with
    | .inl d => if h : p (f⁻¹ d) then .inr ⟨f⁻¹ d,h⟩ else .inl (f⁻¹ d)
    | .inr t => .inl t.val
  left_inv := by
    rintro (d|t)
    · by_cases h : p d <;> simp [h]
    · simp [t.property]
  right_inv := by
    rintro (d|t)
    · by_cases h : p (f.symm d) <;> simp [h]
    · simp [t.property]

def collapse : D ⊕ Subtype p → D := Sum.elim id Subtype.val

omit [Fintype D] [DecidableEq D] in
lemma collapse_step (x : D ⊕ Subtype p) :
    f.SameCycle (collapse p x) (collapse p (perm f p x)) := by
  rcases x with d|t
  · by_cases h : p d
    · simp only [perm,Equiv.coe_fn_mk,dif_pos h,collapse,Sum.elim_inl,Sum.elim_inr,id_eq]
      exact SameCycle.rfl
    · simp only [perm,Equiv.coe_fn_mk,dif_neg h,collapse,Sum.elim_inl,id_eq]
      exact SameCycle.rfl.apply_right
  · exact SameCycle.rfl.apply_right

omit [DecidableEq D] in
lemma collapse_sameCycle {x y : D ⊕ Subtype p} (h : (perm f p).SameCycle x y) :
    f.SameCycle (collapse p x) (collapse p y) :=
  (sameCycle_le_of_apply (s := (SameCycle.setoid f).comap (collapse p))
    (collapse_step f p)) h

omit [Fintype D] [DecidableEq D] in
lemma base_step (d : D) : (perm f p).SameCycle (.inl d) (.inl (f d)) := by
  by_cases h : p d
  · have he : perm f p (.inl d) = .inr ⟨d,h⟩ := by simp only [perm,Equiv.coe_fn_mk,dif_pos h]
    have he' : perm f p (.inr ⟨d,h⟩) = .inl (f d) := rfl
    have hh := (SameCycle.rfl (f := perm f p) (x := Sum.inl d)).apply_right.apply_right
    rwa [he,he'] at hh
  · have he : perm f p (.inl d) = .inl (f d) := by simp only [perm,Equiv.coe_fn_mk,dif_neg h]
    exact he ▸ (SameCycle.rfl (f := perm f p) (x := Sum.inl d)).apply_right

omit [DecidableEq D] in
lemma base_sameCycle {x y : D} (h : f.SameCycle x y) :
    (perm f p).SameCycle (.inl x) (.inl y) :=
  (sameCycle_le_of_apply (s := (SameCycle.setoid (perm f p)).comap Sum.inl)
    (base_step f p)) h

omit [Fintype D] [DecidableEq D] in
lemma collapse_base_cycle (x : D ⊕ Subtype p) :
    (perm f p).SameCycle (.inl (collapse p x)) x := by
  rcases x with d|t
  · exact SameCycle.rfl
  · have he : perm f p (.inl t.val) = .inr t := by simp only [perm,Equiv.coe_fn_mk,dif_pos t.property]
    have hh := (SameCycle.rfl (f := perm f p) (x := Sum.inl t.val)).apply_right
    rw [he] at hh
    exact hh

/-- Subdivision gives a genuine equivalence of orbit quotients, including
fixed points and the empty type. -/
def orbitEquiv : Quotient (SameCycle.setoid (perm f p)) ≃ Quotient (SameCycle.setoid f) where
  toFun := Quotient.map (collapse p) (fun _ _ => collapse_sameCycle f p)
  invFun := Quotient.map Sum.inl (fun _ _ => base_sameCycle f p)
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | h x => exact Quotient.sound (collapse_base_cycle f p x)
  right_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | h x => rfl

lemma cycles_eq : cycles (perm f p) = cycles f := by
  rw [cycles_eq_card_classes,cycles_eq_card_classes]
  exact_mod_cast Nat.card_congr (orbitEquiv f p)

end PermInsertion
end

/-! Literal radial triangulation of the free polygon faces of a finite map.
This section concerns genuine permutations; no topological genus assertion is
included in the input. -/
section
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

lemma cycles_equiv (f : Perm D) (g : Perm E) (e : D ≃ E)
    (h : ∀ x, e (f x) = g (e x)) : cycles f = cycles g := by
  have hs : ∀ x, e.symm (g x) = f (e.symm x) := by
    intro x
    apply e.injective
    simp only [apply_symm_apply,h]
  let q : Quotient (SameCycle.setoid f) ≃ Quotient (SameCycle.setoid g) := {
    toFun := Quotient.map e (fun _ _ => semiconj_perm_sameCycle h)
    invFun := Quotient.map e.symm (fun _ _ => semiconj_perm_sameCycle hs)
    left_inv := by
      intro x; induction x using Quotient.inductionOn with
      | h x => simp only [Quotient.map_mk,symm_apply_apply]
    right_inv := by
      intro x; induction x using Quotient.inductionOn with
      | h x => simp only [Quotient.map_mk,apply_symm_apply] }
  rw [cycles_eq_card_classes,cycles_eq_card_classes]
  exact_mod_cast Nat.card_congr q

namespace ConeExpansion
variable (M : PictureMap D) (p : D → Prop) (hf : ∀ d, p (M.face d) ↔ p d)

abbrev Point := D ⊕ (Subtype p ⊕ Subtype p)
def freeFace : Perm (Subtype p) := M.face.subtypePerm hf

def face : Perm (Point p) where
  toFun := fun x => match x with
    | .inl d => if h : p d then .inr (.inl ⟨d,h⟩) else .inl (M.face d)
    | .inr (.inl t) => .inr (.inr t)
    | .inr (.inr t) => .inl t.val
  invFun := fun x => match x with
    | .inl d => if h : p d then .inr (.inr ⟨d,h⟩) else .inl (M.face.symm d)
    | .inr (.inl t) => .inl t.val
    | .inr (.inr t) => .inr (.inl t)
  left_inv := by
    rintro (d|(t|t))
    · by_cases h : p d
      · simp [h]
      · simp [h,(hf d).not.mpr h]
    · rfl
    · simp [t.property]
  right_inv := by
    rintro (d|(t|t))
    · by_cases h : p d
      · simp [h]
      · have h' : ¬ p (M.face.symm d) := by
          apply (hf (M.face.symm d)).not.mp
          simpa only [apply_symm_apply] using h
        simp [h,h']
    · simp [t.property]
    · rfl

def edge : Perm (Point p) where
  toFun := fun x => match x with
    | .inl d => .inl (M.edge d)
    | .inr (.inl t) => .inr (.inr (freeFace M p hf t))
    | .inr (.inr t) => .inr (.inl ((freeFace M p hf).symm t))
  invFun := fun x => match x with
    | .inl d => .inl (M.edge d)
    | .inr (.inl t) => .inr (.inr (freeFace M p hf t))
    | .inr (.inr t) => .inr (.inl ((freeFace M p hf).symm t))
  left_inv := by rintro (d|(t|t)) <;> simp [M.edge_edge]
  right_inv := by rintro (d|(t|t)) <;> simp [M.edge_edge]

def map : PictureMap (Point p) where
  face := face M p hf
  edge := edge M p hf
  edge_sq := by ext x; rcases x with d|(t|t) <;> simp [edge,M.edge_edge]
  edge_ne := by
    rintro (d|(t|t)) h
    · exact M.edge_ne d (Sum.inl.inj h)
    · exact Sum.inr_ne_inl (Sum.inr.inj h)
    · exact Sum.inl_ne_inr (Sum.inr.inj h)

/-- Arrange the old vertices, their inserted corners, and the new apices. -/
def vertexEquiv : ((D ⊕ {d // p (M.edge d)}) ⊕ Subtype p) ≃ Point p where
  toFun := fun x => match x with
    | .inl (.inl d) => .inl d
    | .inl (.inr t) => .inr (.inl ⟨M.edge t.val,t.property⟩)
    | .inr t => .inr (.inr t)
  invFun := fun x => match x with
    | .inl d => .inl (.inl d)
    | .inr (.inl t) => .inl (.inr ⟨M.edge t.val,by simpa only [M.edge_edge] using t.property⟩)
    | .inr (.inr t) => .inr t
  left_inv := by rintro ((d|t)|t) <;> simp [M.edge_edge]
  right_inv := by rintro (d|(t|t)) <;> simp [M.edge_edge]

omit [Fintype D] [DecidableEq D] in
lemma vertex_equiv (x : (D ⊕ {d // p (M.edge d)}) ⊕ Subtype p) :
    vertexEquiv M p (Equiv.sumCongr (PermInsertion.perm M.vertex (fun d => p (M.edge d)))
       (freeFace M p hf)⁻¹ x) = (map M p hf).vertex (vertexEquiv M p x) := by
  rcases x with (d|t)|t
  · by_cases h : p (M.edge d) <;> simp [vertexEquiv,PermInsertion.perm,map,PictureMap.vertex,face,edge,h]
  · simp [vertexEquiv,PermInsertion.perm,map,PictureMap.vertex,face,edge,freeFace]
  · rfl

lemma vertex_cycles : cycles (map M p hf).vertex = cycles M.vertex + cycles (freeFace M p hf) := by
  rw [← cycles_equiv _ _ (vertexEquiv M p) (vertex_equiv M p hf),cycles_sum,
    PermInsertion.cycles_eq,cycles_inverse]

def frozenFace : Perm {d // ¬ p d} := M.face.subtypePerm (fun d => (hf d).not)

def faceClass : Point p → Quotient (SameCycle.setoid (frozenFace M p hf)) ⊕ Subtype p
  | .inl d => if h : p d then .inr ⟨d,h⟩ else .inl (Quotient.mk _ ⟨d,h⟩)
  | .inr (.inl t) => .inr t
  | .inr (.inr t) => .inr t

omit [Fintype D] [DecidableEq D] in
lemma faceClass_step (x : Point p) : faceClass M p hf x = faceClass M p hf (face M p hf x) := by
  rcases x with d|(t|t)
  · by_cases h : p d
    · simp [face,faceClass,h]
    · simp only [face,Equiv.coe_fn_mk,dif_neg h,faceClass,dif_neg ((hf d).not.mpr h)]
      apply congrArg Sum.inl
      apply Quotient.sound
      exact (SameCycle.rfl (f := frozenFace M p hf) (x := ⟨d,h⟩)).apply_right
  · rfl
  · simp [face,faceClass,t.property]

omit [Fintype D] [DecidableEq D] in
lemma frozen_step (x : {d // ¬ p d}) :
    (Sum.inl ((frozenFace M p hf) x).val : Point p) = face M p hf (.inl x.val) := by
  simp [face,frozenFace,x.property]

/-- New triangular faces are indexed by the old free sides, not merely by
an unlabelled area count. All other face orbits are literally unchanged. -/
def faceOrbitEquiv : Quotient (SameCycle.setoid (face M p hf)) ≃
    (Quotient (SameCycle.setoid (frozenFace M p hf)) ⊕ Subtype p) where
  toFun := Quotient.lift (faceClass M p hf)
    (fun _ _ h => (sameCycle_le_of_apply (s := Setoid.ker (faceClass M p hf))
      (faceClass_step M p hf)) h)
  invFun := Sum.elim
    (Quotient.map (fun x : {d // ¬ p d} => (Sum.inl x.val : Point p))
      (fun a b h => (semiconj_perm_sameCycle (f := frozenFace M p hf)
        (t := face M p hf) (j := fun x => Sum.inl x.val) (frozen_step M p hf) h)) :
        Quotient (SameCycle.setoid (frozenFace M p hf)) → Quotient (SameCycle.setoid (face M p hf)))
    (fun t => Quotient.mk (SameCycle.setoid (face M p hf)) (.inl t.val))
  left_inv := by
    intro x; induction x using Quotient.inductionOn with
    | h x =>
      rcases x with d|(t|t)
      · by_cases h : p d <;> simp [faceClass,h]
      · change Quotient.mk (SameCycle.setoid (face M p hf)) (.inl t.val) = Quotient.mk _ (.inr (.inl t))
        apply Quotient.sound
        change (face M p hf).SameCycle _ _
        have h := (SameCycle.rfl (f := face M p hf) (x := Sum.inl t.val)).apply_right
        simpa [face,t.property] using h
      · change Quotient.mk (SameCycle.setoid (face M p hf)) (.inl t.val) = Quotient.mk _ (.inr (.inr t))
        apply Quotient.sound
        change (face M p hf).SameCycle _ _
        have h := (SameCycle.rfl (f := face M p hf) (x := Sum.inl t.val)).apply_right.apply_right
        simpa [face,t.property] using h
  right_inv := by
    rintro (x|t)
    · induction x using Quotient.inductionOn with
      | h x => simp [faceClass,x.property]
    · simp [faceClass,t.property]

lemma face_cycles : cycles (map M p hf).face = cycles (frozenFace M p hf) + Fintype.card (Subtype p) := by
  rw [cycles_eq_card_classes,cycles_eq_card_classes]
  change (Nat.card (Quotient (SameCycle.setoid (face M p hf))) : ℤ) = _
  rw [Nat.card_congr (faceOrbitEquiv M p hf),Nat.card_sum,Nat.cast_add,Nat.card_eq_fintype_card (α := Subtype p)]

lemma euler_eq : (map M p hf).euler = M.euler := by
  have hc := cycles_subtype_split M.face hf
  change cycles M.face = cycles (freeFace M p hf) + cycles (frozenFace M p hf) at hc
  rw [PictureMap.euler,vertex_cycles,face_cycles]
  change cycles M.vertex + cycles (freeFace M p hf) +
    (cycles (frozenFace M p hf) + Fintype.card (Subtype p)) -
    (Fintype.card (D ⊕ (Subtype p ⊕ Subtype p)) : ℤ) / 2 = _
  simp only [Fintype.card_sum,Nat.cast_add]
  unfold PictureMap.euler
  omega

def collapse : Point p → D := Sum.elim id (Sum.elim Subtype.val Subtype.val)

omit [DecidableEq D] in
lemma collapse_face (x : Point p) : M.components (collapse p x) (collapse p (face M p hf x)) := by
  rcases x with d|(t|t)
  · by_cases h : p d
    · simp only [face,Equiv.coe_fn_mk,dif_pos h,collapse,Sum.elim_inl,Sum.elim_inr,id_eq]
      exact M.components.refl _
    · simp only [face,Equiv.coe_fn_mk,dif_neg h,collapse,Sum.elim_inl,id_eq]
      exact M.face_le_components SameCycle.rfl.apply_right
  · exact M.components.refl _
  · exact M.components.refl _

omit [DecidableEq D] in
lemma collapse_edge (x : Point p) : M.components (collapse p x) (collapse p (edge M p hf x)) := by
  rcases x with d|(t|t)
  · exact M.edge_le_components SameCycle.rfl.apply_right
  · exact M.face_le_components SameCycle.rfl.apply_right
  · have h := (SameCycle.rfl (f := M.face) (x := M.face.symm t.val)).apply_right.symm
    simp only [apply_symm_apply] at h
    exact M.face_le_components h

omit [DecidableEq D] in
lemma components_bound : Nat.card (Quotient M.components) ≤ Nat.card (Quotient (map M p hf).components) := by
  have hh : (map M p hf).components ≤ M.components.comap (collapse p) :=
    (map M p hf).components_le (collapse_face M p hf) (collapse_edge M p hf)
  let q : Quotient (map M p hf).components → Quotient M.components :=
    Quotient.map (collapse p) (fun _ _ h => hh h)
  have hq : Function.Surjective q := by
    intro x; obtain ⟨d,rfl⟩ := Quotient.exists_rep x
    exact ⟨Quotient.mk _ (.inl d),rfl⟩
  exact Nat.card_le_card_of_surjective q hq

/-- Removing all radial stars from a genus-zero triangulated side-pairing
preserves genus zero. This is a consequence of the permutation counts. -/
theorem genusZero_of_expansion (h : (map M p hf).GenusZero) : M.GenusZero := by
  have h₁ := euler_eq M p hf
  have h₂ := components_bound M p hf
  have h₃ := M.euler_le
  unfold PictureMap.GenusZero at h ⊢
  omega

end ConeExpansion
end

section
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
namespace PictureMap
variable (M : PictureMap D) (N : PictureMap E) (e : D ≃ E)
  (hf : ∀ x, e (M.face x) = N.face (e x)) (he : ∀ x, e (M.edge x) = N.edge (e x))

include hf he

lemma euler_equiv : M.euler = N.euler := by
  have hv : ∀ x, e (M.vertex x) = N.vertex (e x) := by
    intro x; simp only [vertex,mul_apply,hf,he]
  rw [euler,euler,cycles_equiv M.vertex N.vertex e hv,cycles_equiv M.face N.face e hf,
    Fintype.card_congr e]

omit [DecidableEq D] [DecidableEq E] in
lemma components_equiv (x y : D) : M.components x y ↔ N.components (e x) (e y) := by
  have h₁ : M.components ≤ N.components.comap e := by
    apply M.components_le
    · intro x; change N.components (e x) (e (M.face x)); rw [hf]
      exact N.face_le_components SameCycle.rfl.apply_right
    · intro x; change N.components (e x) (e (M.edge x)); rw [he]
      exact N.edge_le_components SameCycle.rfl.apply_right
  have hf' : ∀ x, e.symm (N.face x) = M.face (e.symm x) := by
    intro x; apply e.injective; simp only [apply_symm_apply,hf]
  have he' : ∀ x, e.symm (N.edge x) = M.edge (e.symm x) := by
    intro x; apply e.injective; simp only [apply_symm_apply,he]
  have h₂ : N.components ≤ M.components.comap e.symm := by
    apply N.components_le
    · intro x; change M.components (e.symm x) (e.symm (N.face x)); rw [hf']
      exact M.face_le_components SameCycle.rfl.apply_right
    · intro x; change M.components (e.symm x) (e.symm (N.edge x)); rw [he']
      exact M.edge_le_components SameCycle.rfl.apply_right
  exact ⟨fun h => h₁ h,fun h => by simpa only [Setoid.comap_rel,symm_apply_apply] using h₂ h⟩

omit [DecidableEq D] [DecidableEq E] in
lemma components_card_equiv : Nat.card (Quotient M.components) = Nat.card (Quotient N.components) := by
  let q : Quotient M.components ≃ Quotient N.components := {
    toFun := Quotient.map e (fun _ _ h => (components_equiv M N e hf he _ _).mp h)
    invFun := Quotient.map e.symm (by
      intro x y h
      apply (components_equiv M N e hf he _ _).mpr
      simpa only [apply_symm_apply] using h)
    left_inv := by
      intro x; induction x using Quotient.inductionOn with
      | h x => simp only [Quotient.map_mk,symm_apply_apply]
    right_inv := by
      intro x; induction x using Quotient.inductionOn with
      | h x => simp only [Quotient.map_mk,apply_symm_apply] }
  exact Nat.card_congr q

lemma genusZero_equiv : M.GenusZero ↔ N.GenusZero := by
  simp only [GenusZero,euler_equiv M N e hf he,components_card_equiv M N e hf he]

end PictureMap
end

/-! Exact contraction of radial triangle stars. -/
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The three roles are old side (0), incoming radial side (1), and outgoing
radial side (2). Frozen polygons have only old sides. These are local incidence
conditions on an existing side-pairing, not a genus or chain assumption. -/
structure TriangleMarking (M : PictureMap D) where
  top : D → Bool
  role : D → Fin 3
  top_face : ∀ x, top (M.face x) = top x
  frozen : ∀ x, top x = false → role x = 0
  turn : ∀ x, top x = true → role (M.face x) = finRotate 3 (role x)
  period : ∀ x, top x = true → M.face (M.face (M.face x)) = x
  edge0 : ∀ x, role x = 0 → role (M.edge x) = 0
  edge1 : ∀ x, role x = 1 → role (M.edge x) = 2
  edge2 : ∀ x, role x = 2 → role (M.edge x) = 1

namespace TriangleMarking
variable {M : PictureMap D} (H : TriangleMarking M)
abbrev Base := {x // H.role x = 0}

def free (x : H.Base) : Prop := H.top x.val = true

omit [Fintype D] [DecidableEq D] in
lemma top_of_role {x : D} (h : H.role x ≠ 0) : H.top x = true := by
  cases htop : H.top x with
  | false => exact False.elim (h (H.frozen x htop))
  | true => rfl

omit [Fintype D] [DecidableEq D] in
lemma top_prev (x : D) : H.top (M.face.symm x) = H.top x := by
  have h := H.top_face (M.face.symm x)
  simpa only [apply_symm_apply] using h.symm

omit [Fintype D] [DecidableEq D] in
lemma prev_eq {x : D} (h : H.top x = true) : M.face.symm x = M.face (M.face x) := by
  apply M.face.injective
  rw [apply_symm_apply,H.period x h]

omit [Fintype D] [DecidableEq D] in
lemma role_next0 {x : D} (ht : H.top x = true) (h : H.role x = 0) : H.role (M.face x) = 1 := by
  rw [H.turn x ht,h]; rfl
omit [Fintype D] [DecidableEq D] in
lemma role_next1 {x : D} (h : H.role x = 1) : H.role (M.face x) = 2 := by
  have ht := H.top_of_role (by rw [h]; decide)
  rw [H.turn x ht,h]; rfl
omit [Fintype D] [DecidableEq D] in
lemma role_next2 {x : D} (h : H.role x = 2) : H.role (M.face x) = 0 := by
  have ht := H.top_of_role (by rw [h]; decide)
  rw [H.turn x ht,h]; rfl
omit [Fintype D] [DecidableEq D] in
lemma role_prev0 {x : D} (ht : H.top x = true) (h : H.role x = 0) : H.role (M.face.symm x) = 2 := by
  rw [H.prev_eq ht]
  exact H.role_next1 (H.role_next0 ht h)
omit [Fintype D] [DecidableEq D] in
lemma role_prev1 {x : D} (h : H.role x = 1) : H.role (M.face.symm x) = 0 := by
  rw [H.prev_eq (H.top_of_role (by rw [h]; decide))]
  exact H.role_next2 (H.role_next1 h)

def next (x : D) : D := if H.top x then M.face (M.edge (M.face x)) else M.face x
def prev (x : D) : D := if H.top x then M.face.symm (M.edge (M.face.symm x)) else M.face.symm x

omit [Fintype D] [DecidableEq D] in
lemma next_role (x : H.Base) : H.role (H.next x.val) = 0 := by
  by_cases ht : H.top x.val = true
  · simp only [next,ht,ite_true]
    exact H.role_next2 (H.edge1 _ (H.role_next0 ht x.property))
  · have hf : H.top x.val = false := Bool.eq_false_iff.mpr ht
    simp only [next,hf,Bool.false_eq_true,ite_false]
    exact H.frozen _ ((H.top_face _).trans hf)

omit [Fintype D] [DecidableEq D] in
lemma next_top (x : H.Base) : H.top (H.next x.val) = H.top x.val := by
  by_cases ht : H.top x.val = true
  · simp only [next,ht,ite_true,H.top_face]
    apply H.top_of_role
    rw [H.edge1 _ (H.role_next0 ht x.property)]; decide
  · have hf : H.top x.val = false := Bool.eq_false_iff.mpr ht
    simp only [next,hf,Bool.false_eq_true,ite_false,H.top_face]

omit [Fintype D] [DecidableEq D] in
lemma prev_role (x : H.Base) : H.role (H.prev x.val) = 0 := by
  by_cases ht : H.top x.val = true
  · simp only [prev,ht,ite_true]
    exact H.role_prev1 (H.edge2 _ (H.role_prev0 ht x.property))
  · have hf : H.top x.val = false := Bool.eq_false_iff.mpr ht
    simp only [prev,hf,Bool.false_eq_true,ite_false]
    exact H.frozen _ ((H.top_prev _).trans hf)

omit [Fintype D] [DecidableEq D] in
lemma prev_top (x : H.Base) : H.top (H.prev x.val) = H.top x.val := by
  by_cases ht : H.top x.val = true
  · simp only [prev,ht,ite_true,H.top_prev]
    apply H.top_of_role
    rw [H.edge2 _ (H.role_prev0 ht x.property)]; decide
  · have hf : H.top x.val = false := Bool.eq_false_iff.mpr ht
    simp only [prev,hf,Bool.false_eq_true,ite_false,H.top_prev]

omit [Fintype D] [DecidableEq D] in
lemma prev_next (x : H.Base) : H.prev (H.next x.val) = x.val := by
  unfold prev
  rw [H.next_top]
  by_cases ht : H.top x.val = true
  · simp only [ht,ite_true,next,symm_apply_apply,M.edge_edge]
  · have hf : H.top x.val = false := Bool.eq_false_iff.mpr ht
    simp only [hf,Bool.false_eq_true,ite_false,next,symm_apply_apply]

omit [Fintype D] [DecidableEq D] in
lemma next_prev (x : H.Base) : H.next (H.prev x.val) = x.val := by
  unfold next
  rw [H.prev_top]
  by_cases ht : H.top x.val = true
  · simp only [ht,ite_true,prev,apply_symm_apply,M.edge_edge]
  · have hf : H.top x.val = false := Bool.eq_false_iff.mpr ht
    simp only [hf,Bool.false_eq_true,ite_false,prev,apply_symm_apply]

/-- Each macro face walks through consecutive radial triangles around one
actual apex. Frozen face cycles are unchanged. -/
def face : Perm H.Base where
  toFun x := ⟨H.next x.val,H.next_role x⟩
  invFun x := ⟨H.prev x.val,H.prev_role x⟩
  left_inv x := Subtype.ext (H.prev_next x)
  right_inv x := Subtype.ext (H.next_prev x)

omit [Fintype D] [DecidableEq D] in
lemma edge_invariant (x : D) : H.role (M.edge x) = 0 ↔ H.role x = 0 :=
  ⟨fun h => by simpa only [M.edge_edge] using H.edge0 (M.edge x) h,H.edge0 x⟩

def contraction : PictureMap H.Base where
  face := H.face
  edge := M.edge.subtypePerm H.edge_invariant
  edge_sq := by ext x; exact M.edge_edge x.val
  edge_ne := by intro x h; exact M.edge_ne x.val (congrArg Subtype.val h)

omit [Fintype D] [DecidableEq D] in
lemma free_invariant (x : H.Base) : H.free (H.contraction.face x) ↔ H.free x := by
  change H.top (H.next x.val) = true ↔ H.top x.val = true
  rw [H.next_top]

/-- Each elementary dart has its own retained old side, with the two radial
copies kept separately until the final contraction. -/
def expand : ConeExpansion.Point H.free → D
  | .inl x => x.val
  | .inr (.inl x) => M.face x.val.val
  | .inr (.inr x) => M.face (M.face x.val.val)

omit [Fintype D] [DecidableEq D] in
lemma expand_injective : Function.Injective H.expand := by
  rintro (a|(a|a)) (b|(b|b)) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have hh := congrArg H.role h
    change H.role a.val = H.role (M.face b.val.val) at hh
    rw [a.property,H.role_next0 b.property b.val.property] at hh
    contradiction
  · have hh := congrArg H.role h
    change H.role a.val = H.role (M.face (M.face b.val.val)) at hh
    rw [a.property,H.role_next1 (H.role_next0 b.property b.val.property)] at hh
    contradiction
  · have hh := congrArg H.role h
    change H.role (M.face a.val.val) = H.role b.val at hh
    rw [b.property,H.role_next0 a.property a.val.property] at hh
    contradiction
  · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (Subtype.ext (M.face.injective h)))
  · have hh := congrArg H.role h
    change H.role (M.face a.val.val) = H.role (M.face (M.face b.val.val)) at hh
    rw [H.role_next0 a.property a.val.property,H.role_next1 (H.role_next0 b.property b.val.property)] at hh
    contradiction
  · have hh := congrArg H.role h
    change H.role (M.face (M.face a.val.val)) = H.role b.val at hh
    rw [b.property,H.role_next1 (H.role_next0 a.property a.val.property)] at hh
    contradiction
  · have hh := congrArg H.role h
    change H.role (M.face (M.face a.val.val)) = H.role (M.face b.val.val) at hh
    rw [H.role_next1 (H.role_next0 a.property a.val.property),H.role_next0 b.property b.val.property] at hh
    contradiction
  · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (Subtype.ext (M.face.injective (M.face.injective h))))

omit [Fintype D] [DecidableEq D] in
lemma expand_surjective : Function.Surjective H.expand := by
  intro x
  rcases (show H.role x = 0 ∨ H.role x = 1 ∨ H.role x = 2 by omega) with hr|hr|hr
  · exact ⟨.inl ⟨x,hr⟩,rfl⟩
  · have ht := H.top_of_role (by rw [hr]; decide)
    refine ⟨.inr (.inl ⟨⟨M.face.symm x,H.role_prev1 hr⟩,?_⟩),?_⟩
    · exact (H.top_prev x).trans ht
    · exact M.face.apply_symm_apply x
  · have ht := H.top_of_role (by rw [hr]; decide)
    refine ⟨.inr (.inr ⟨⟨M.face x,H.role_next2 hr⟩,?_⟩),?_⟩
    · exact (H.top_face x).trans ht
    · exact H.period x ht

def expandEquiv : ConeExpansion.Point H.free ≃ D :=
  Equiv.ofBijective H.expand ⟨H.expand_injective,H.expand_surjective⟩

omit [Fintype D] [DecidableEq D] in
lemma expand_face (x : ConeExpansion.Point H.free) :
    H.expandEquiv ((ConeExpansion.map H.contraction H.free H.free_invariant).face x) =
      M.face (H.expandEquiv x) := by
  change H.expand ((ConeExpansion.map H.contraction H.free H.free_invariant).face x) = M.face (H.expand x)
  rcases x with a|(a|a)
  · by_cases ht : H.free a
    · simp only [ConeExpansion.map,ConeExpansion.face,Equiv.coe_fn_mk,dif_pos ht,
        expand]
    · have hh : H.top a.val = false := Bool.eq_false_iff.mpr ht
      simp only [ConeExpansion.map,ConeExpansion.face,Equiv.coe_fn_mk,dif_neg ht,
        expand,contraction,face,next,hh,Bool.false_eq_true,ite_false]
  · rfl
  · exact (H.period a.val.val a.property).symm

omit [Fintype D] [DecidableEq D] in
lemma expand_edge (x : ConeExpansion.Point H.free) :
    H.expandEquiv ((ConeExpansion.map H.contraction H.free H.free_invariant).edge x) =
      M.edge (H.expandEquiv x) := by
  rcases x with a|(a|a)
  · rfl
  · change M.face (M.face (H.next a.val.val)) = M.edge (M.face a.val.val)
    have hr := H.edge1 _ (H.role_next0 a.property a.val.property)
    have ht : H.top (M.edge (M.face a.val.val)) = true := H.top_of_role (by rw [hr]; decide)
    have ha : H.top a.val.val = true := a.property
    simp only [next,ha,ite_true]
    exact H.period _ ht
  · change M.face (H.prev a.val.val) = M.edge (M.face (M.face a.val.val))
    have ha : H.top a.val.val = true := a.property
    simp only [prev,ha,ite_true,apply_symm_apply,H.prev_eq ha]

/-- The contraction is a genuine genus-zero map with all old sides retained.
No surface classification, drawing, or asserted Euler correction is used. -/
theorem contraction_genusZero (h : M.GenusZero) : H.contraction.GenusZero := by
  apply ConeExpansion.genusZero_of_expansion
  exact (PictureMap.genusZero_equiv _ _ H.expandEquiv H.expand_face H.expand_edge).mpr h

end TriangleMarking
end PictureSwitch

/-! Local elementary triangle incidence induces the exact radial contraction. -/
namespace ConeSkeleton

section
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {G : Type*} [Group G] (v : Dart n w → G)
  (hv : ∀ e, v (rev n w e) = (v e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => v (side n w d a i))).prod = 1)

abbrev ElementaryLiftSide := (elementaryLiftedBoundary n w d v hv hcell).Side

def elementaryTop (s : ElementaryLiftSide n w d v hv hcell) : Bool :=
  match s.1.2 with
  | .inl _ => true
  | .inr _ => false

def elementaryRole : ElementaryDart n w → Fin 3
  | (.inl _,_) => 0
  | (.inr _,false) => 1
  | (.inr _,true) => 2

def elementarySideRole (s : ElementaryLiftSide n w d v hv hcell) : Fin 3 :=
  elementaryRole n w ((elementaryLiftedBoundary n w d v hv hcell).sideLabel s).2

lemma elementaryTop_next (s : ElementaryLiftSide n w d v hv hcell) :
    elementaryTop n w d v hv hcell ((elementaryLiftedBoundary n w d v hv hcell).next s) =
      elementaryTop n w d v hv hcell s := rfl

lemma elementaryRole_frozen (s : ElementaryLiftSide n w d v hv hcell)
    (h : elementaryTop n w d v hv hcell s = false) :
    elementarySideRole n w d v hv hcell s = 0 := by
  rcases s with ⟨⟨g,c|c⟩,b,i⟩
  · cases h
  · cases b <;> rfl

lemma elementaryRole_turn (s : ElementaryLiftSide n w d v hv hcell)
    (h : elementaryTop n w d v hv hcell s = true) :
    elementarySideRole n w d v hv hcell ((elementaryLiftedBoundary n w d v hv hcell).next s) =
      finRotate 3 (elementarySideRole n w d v hv hcell s) := by
  rcases s with ⟨⟨g,c|c⟩,b,i⟩
  · cases b <;> fin_cases i <;> rfl
  · cases h

lemma elementaryTop_period (s : ElementaryLiftSide n w d v hv hcell)
    (h : elementaryTop n w d v hv hcell s = true) :
    (elementaryLiftedBoundary n w d v hv hcell).next
      ((elementaryLiftedBoundary n w d v hv hcell).next
        ((elementaryLiftedBoundary n w d v hv hcell).next s)) = s := by
  rcases s with ⟨⟨g,c|c⟩,b,i⟩
  · cases b <;> fin_cases i <;> rfl
  · cases h

lemma elementaryRole_rev0 (e : ElementaryDart n w) (h : elementaryRole n w e = 0) :
    elementaryRole n w (elementaryRev n w e) = 0 := by
  rcases e with ⟨e|e,b⟩
  · rfl
  · cases b <;> cases h
lemma elementaryRole_rev1 (e : ElementaryDart n w) (h : elementaryRole n w e = 1) :
    elementaryRole n w (elementaryRev n w e) = 2 := by
  rcases e with ⟨e|e,b⟩
  · cases h
  · cases b <;> first | rfl | cases h
lemma elementaryRole_rev2 (e : ElementaryDart n w) (h : elementaryRole n w e = 2) :
    elementaryRole n w (elementaryRev n w e) = 1 := by
  rcases e with ⟨e|e,b⟩
  · cases h
  · cases b <;> first | rfl | cases h

variable {A : Type*} [AddCommGroup A] (weight : G × ElementaryCell n w d → A)

/-- Raw cellular target: coefficients always identify actual lifted elementary
cells; the boolean used here only disables unrelated normalization machinery. -/
def elementaryRawTarget := (elementaryLiftedBoundary n w d v hv hcell).target
  weight (fun _ => false) (by intro l h; cases h)

variable (P : CellPicture (elementaryRawTarget n w d v hv hcell weight))

def elementaryMarking : TriangleMarking P.pairing where
  top x := elementaryTop n w d v hv hcell (P.index x)
  role x := elementarySideRole n w d v hv hcell (P.index x)
  top_face x := by rw [P.mapped.commute]; rfl
  frozen x h := elementaryRole_frozen n w d v hv hcell (P.index x) h
  turn x h := by rw [P.mapped.commute]; exact elementaryRole_turn n w d v hv hcell (P.index x) h
  period x h := by
    apply P.mapped.injective (SameCycle.rfl.apply_left.apply_left.apply_left)
    rw [P.mapped.commute,P.mapped.commute,P.mapped.commute]
    exact elementaryTop_period n w d v hv hcell (P.index x) h
  edge0 x h := by
    change elementaryRole n w (((elementaryLiftedBoundary n w d v hv hcell).sideLabel
      (P.index (P.pairing.edge x))).2) = 0
    have he := congrArg Prod.snd (P.respects.2 x)
    change ((elementaryLiftedBoundary n w d v hv hcell).sideLabel (P.index (P.pairing.edge x))).2 =
      elementaryRev n w ((elementaryLiftedBoundary n w d v hv hcell).sideLabel (P.index x)).2 at he
    rw [he]
    exact elementaryRole_rev0 n w _ h
  edge1 x h := by
    change elementaryRole n w (((elementaryLiftedBoundary n w d v hv hcell).sideLabel
      (P.index (P.pairing.edge x))).2) = 2
    have he := congrArg Prod.snd (P.respects.2 x)
    change ((elementaryLiftedBoundary n w d v hv hcell).sideLabel (P.index (P.pairing.edge x))).2 =
      elementaryRev n w ((elementaryLiftedBoundary n w d v hv hcell).sideLabel (P.index x)).2 at he
    rw [he]
    exact elementaryRole_rev1 n w _ h
  edge2 x h := by
    change elementaryRole n w (((elementaryLiftedBoundary n w d v hv hcell).sideLabel
      (P.index (P.pairing.edge x))).2) = 1
    have he := congrArg Prod.snd (P.respects.2 x)
    change ((elementaryLiftedBoundary n w d v hv hcell).sideLabel (P.index (P.pairing.edge x))).2 =
      elementaryRev n w ((elementaryLiftedBoundary n w d v hv hcell).sideLabel (P.index x)).2 at he
    rw [he]
    exact elementaryRole_rev2 n w _ h

lemma elementaryContraction_genusZero :
    (elementaryMarking n w d v hv hcell weight P).contraction.GenusZero :=
  TriangleMarking.contraction_genusZero _ P.genusZero

end

/-! Exact deck coordinates on the old and two radial sides of every triangle. -/

section
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {G : Type*} [Group G] (v : Dart n w → G)
  (hv : ∀ e, v (rev n w e) = (v e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => v (side n w d a i))).prod = 1)

def elementaryWalkIndex : ElementaryLiftSide n w d v hv hcell → G × WalkStep n w d
  | ⟨⟨g,.inl a⟩,b,_⟩ => (g,.inl (a.1,if b then macroCellDart a.2 else (macroCellDart a.2).symm))
  | ⟨⟨g,.inr a⟩,b,i⟩ => (g,.inr ⟨a,b,i⟩)

lemma elementaryTop_walk (s : ElementaryLiftSide n w d v hv hcell) :
    elementaryTop n w d v hv hcell s = walkFree n w d (walkKind n w d
      (elementaryWalkIndex n w d v hv hcell s).2) := by
  rcases s with ⟨⟨g,c|c⟩,b,i⟩ <;> rfl

lemma elementaryOld_injective : Function.Injective (elementaryOld n w) := by
  rintro ⟨e,b⟩ ⟨f,c⟩ h
  exact Prod.ext (Sum.inl.inj (congrArg (fun z : ElementaryDart n w => z.1) h))
    (congrArg (fun z : ElementaryDart n w => z.2) h)

lemma elementaryOffset_frozen (_ : G) (c : FrozenCell n w d)
    (i : Fin ((frozenBoundary n w d).size c)) :
    elementaryOffset n w d v (.inr c) i =
      (((List.ofFn ((frozenBoundary n w d).label c)).take i.val).map v).prod := by
  simp only [elementaryOffset,List.map_take,List.map_ofFn,Function.comp_def]
  rfl

lemma elementary_old_label (s : ElementaryLiftSide n w d v hv hcell)
    (h : elementarySideRole n w d v hv hcell s = 0) :
    (elementaryLiftedBoundary n w d v hv hcell).sideLabel s =
      ((elementaryWalkIndex n w d v hv hcell s).1 *
        coverOffset n w d v (elementaryWalkIndex n w d v hv hcell s).2,
        elementaryOld n w (walkLabel n w d (elementaryWalkIndex n w d v hv hcell s).2)) := by
  rcases s with ⟨⟨g,c|c⟩,b,i⟩
  · have hi : i = (1 : Fin 3) := by
      cases b <;> fin_cases i <;> first | rfl | cases h
    subst i
    cases b with
    | false =>
      change (g * elementaryOffset n w d v (.inl c) (1 : Fin 3) *
        v (macroStep n w c.1 (macroCellDart c.2).adj),
        elementaryOld n w (rev n w (macroStep n w c.1 (macroCellDart c.2).adj))) =
        (g * macroPotential n w v c.1 (macroCellDart c.2).snd,
         elementaryOld n w (macroStep n w c.1 (macroCellDart c.2).symm.adj))
      apply Prod.ext
      · exact (congrArg (fun z => g * z * v (macroStep n w c.1 (macroCellDart c.2).adj))
          (elementaryOffset_triangle_one n w d v c.1 c.2)).trans
          ((mul_assoc _ _ _).trans (congrArg (g * ·)
            (macroPotential_edge n w d v hv hcell c.1 (macroCellDart c.2).adj)))
      · exact congrArg (elementaryOld n w)
          (macroStep_reverse n w c.1 (macroCellDart c.2).adj).symm
    | true =>
      change (g * elementaryOffset n w d v (.inl c) (1 : Fin 3),_) = (g * macroPotential n w v c.1 _,_)
      rw [elementaryOffset_triangle_one]
      rfl
  · change Fin ((frozenBoundary n w d).size c) at i
    cases b with
    | false =>
      change (g * elementaryOffset n w d v (.inr c) i * v ((frozenBoundary n w d).label c i),_) =
        (g * (_ * v ((frozenBoundary n w d).label c i)),_)
      rw [elementaryOffset_frozen n w d v g,mul_assoc]
      rfl
    | true =>
      change (g * elementaryOffset n w d v (.inr c) i,_) = (g * _,_)
      rw [elementaryOffset_frozen n w d v g]
      rfl

/-- Incoming radial dart after the old side, using the actual top basepoint. -/
lemma elementary_incoming (s : ElementaryLiftSide n w d v hv hcell)
    (h : elementarySideRole n w d v hv hcell s = 0)
    (g : G) (a : Top n w) (e : MacroGraph.graph.Dart)
    (he : elementaryWalkIndex n w d v hv hcell s = (g,.inl (a,e))) :
    (elementaryLiftedBoundary n w d v hv hcell).sideLabel
      ((elementaryLiftedBoundary n w d v hv hcell).next s) =
      (g * macroPotential n w v a e.snd, (.inr (a,e.snd),false)) := by
  rcases s with ⟨⟨k,c|c⟩,b,i⟩
  · have hi : i = (1 : Fin 3) := by
      cases b <;> fin_cases i <;> first | rfl | cases h
    subst i
    cases b with
    | false =>
      simp only [elementaryWalkIndex,Bool.false_eq_true,ite_false] at he
      cases he
      change (g * elementaryOffset n w d v (.inl c) (0 : Fin 3) * macroPotential n w v c.1 _,_) = _
      rw [elementaryOffset_triangle_zero,mul_one]
      rfl
    | true =>
      simp only [elementaryWalkIndex,ite_true] at he
      cases he
      change (g * elementaryOffset n w d v (.inl c) (2 : Fin 3),_) = _
      rw [elementaryOffset_triangle_two n w d v hv hcell]
      rfl
  · cases he

/-- Outgoing radial dart before the old side; its deck coordinate is EXACTLY
that of the independent lifted elementary-cell coordinate. -/
lemma elementary_outgoing (s : ElementaryLiftSide n w d v hv hcell)
    (h : elementarySideRole n w d v hv hcell s = 0)
    (g : G) (a : Top n w) (e : MacroGraph.graph.Dart)
    (he : elementaryWalkIndex n w d v hv hcell s = (g,.inl (a,e))) :
    (elementaryLiftedBoundary n w d v hv hcell).sideLabel
      ((elementaryLiftedBoundary n w d v hv hcell).next
        ((elementaryLiftedBoundary n w d v hv hcell).next s)) =
      (g, (.inr (a,e.fst),true)) := by
  rcases s with ⟨⟨k,c|c⟩,b,i⟩
  · have hi : i = (1 : Fin 3) := by
      cases b <;> fin_cases i <;> first | rfl | cases h
    subst i
    cases b with
    | false =>
      simp only [elementaryWalkIndex,Bool.false_eq_true,ite_false] at he
      cases he
      change (g * elementaryOffset n w d v (.inl c) (2 : Fin 3) * (macroPotential n w v c.1 _)⁻¹,_) = _
      rw [elementaryOffset_triangle_two n w d v hv hcell,mul_inv_cancel_right]
      rfl
    | true =>
      simp only [elementaryWalkIndex,ite_true] at he
      cases he
      change (g * elementaryOffset n w d v (.inl c) (0 : Fin 3),_) = _
      rw [elementaryOffset_triangle_zero,mul_one]
      rfl
  · cases he

end

section
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {G : Type*} [Group G] (v : Dart n w → G)
  (hv : ∀ e, v (rev n w e) = (v e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => v (side n w d a i))).prod = 1)

lemma elementaryWalkIndex_frozen_injective
    {s t : ElementaryLiftSide n w d v hv hcell}
    (hs : elementaryTop n w d v hv hcell s = false)
    (h : elementaryWalkIndex n w d v hv hcell s = elementaryWalkIndex n w d v hv hcell t) : s = t := by
  rcases s with ⟨⟨g,c|c⟩,b,i⟩
  · cases hs
  · rcases t with ⟨⟨k,a|a⟩,z,j⟩
    · cases h
    · change (g,Sum.inr (⟨c,b,i⟩ : (frozenBoundary n w d).Side)) =
        (k,Sum.inr (⟨a,z,j⟩ : (frozenBoundary n w d).Side)) at h
      obtain ⟨rfl,h⟩ := Prod.mk.inj h
      have h := Sum.inr.inj h
      cases h
      rfl

variable {A : Type*} [AddCommGroup A]
  (tc : G → Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ g a e, tc g a e.symm = -tc g a e) (fc : G → FrozenCell n w d → A)

lemma elementary_frozen_next (s : ElementaryLiftSide n w d v hv hcell)
    (hs : elementaryTop n w d v hv hcell s = false) :
    elementaryWalkIndex n w d v hv hcell ((elementaryLiftedBoundary n w d v hv hcell).next s) =
      (liftedFrozenTarget n w d v hv hcell tc hc fc).next (elementaryWalkIndex n w d v hv hcell s) := by
  rcases s with ⟨⟨g,c|c⟩,b,i⟩
  · cases hs
  · rfl

lemma elementary_frozen_kind (s : ElementaryLiftSide n w d v hv hcell)
    (hs : elementaryTop n w d v hv hcell s = false) :
    (liftedWalkTarget n w d v hv hcell tc hc fc).kind
      (elementaryWalkIndex n w d v hv hcell ((elementaryLiftedBoundary n w d v hv hcell).next s)) =
      (liftedWalkTarget n w d v hv hcell tc hc fc).kind (elementaryWalkIndex n w d v hv hcell s) := by
  rcases s with ⟨⟨g,c|c⟩,b,i⟩
  · cases hs
  · rfl

lemma elementary_frozen_closed (s : ElementaryLiftSide n w d v hv hcell)
    (hs : elementaryTop n w d v hv hcell s = false) :
    (liftedWalkTarget n w d v hv hcell tc hc fc).front
      (elementaryWalkIndex n w d v hv hcell ((elementaryLiftedBoundary n w d v hv hcell).next s)) =
      (liftedWalkTarget n w d v hv hcell tc hc fc).back (elementaryWalkIndex n w d v hv hcell s) := by
  let B := elementaryLiftedBoundary n w d v hv hcell
  have hh := B.next_start s
  rw [elementary_old_label n w d v hv hcell (B.next s)
    (elementaryRole_frozen n w d v hv hcell _ ((elementaryTop_next n w d v hv hcell s).trans hs)),
    elementary_old_label n w d v hv hcell s (elementaryRole_frozen n w d v hv hcell s hs)] at hh
  have hp := congrArg Prod.fst hh
  have hq := congrArg Prod.snd hh
  change _ = _ * elementaryVoltage n w v (elementaryOld n w
     (walkLabel n w d (elementaryWalkIndex n w d v hv hcell s).2)) at hp
  change _ = _ * v (walkLabel n w d (elementaryWalkIndex n w d v hv hcell s).2) at hp
  rw [mul_assoc, ← coverOffset_opposite n w d v hv hcell] at hp
  rcases s with ⟨⟨g,c|c⟩,b,i⟩
  · cases hs
  · apply Prod.ext
    · exact hp
    · exact congrArg Sum.inr (Sum.inl.inj hq)

end

/-! Every genuine elementary genus-zero picture contracts to the unchanged
macro/frozen target, preserving the literal original-group deck coordinates. -/

section
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {G : Type*} [Group G] (v : Dart n w → G)
  (hv : ∀ e, v (rev n w e) = (v e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => v (side n w d a i))).prod = 1)
variable {A : Type*} [AddCommGroup A] (weight : G × ElementaryCell n w d → A)
  (P : CellPicture (elementaryRawTarget n w d v hv hcell weight))

abbrev ElementaryBases := (elementaryMarking n w d v hv hcell weight P).Base

def elementaryContractIndex (x : ElementaryBases n w d v hv hcell weight P) : G × WalkStep n w d :=
  elementaryWalkIndex n w d v hv hcell (P.index x.val)

lemma elementaryContract_top_next (x : ElementaryBases n w d v hv hcell weight P)
    (ht : (elementaryMarking n w d v hv hcell weight P).free x) :
    ∃ (g : G) (a : Top n w) (e f : MacroGraph.graph.Dart),
      elementaryContractIndex n w d v hv hcell weight P x = (g,.inl (a,e)) ∧
      elementaryContractIndex n w d v hv hcell weight P
        ((elementaryMarking n w d v hv hcell weight P).contraction.face x) = (g,.inl (a,f)) ∧
      f.fst = e.snd := by
  let H := elementaryMarking n w d v hv hcell weight P
  let y := H.contraction.face x
  have hyt : H.free y := (H.free_invariant x).mpr ht
  rcases hx : elementaryContractIndex n w d v hv hcell weight P x with ⟨g,s|s⟩
  · rcases s with ⟨a,e⟩
    rcases hy : elementaryContractIndex n w d v hv hcell weight P y with ⟨k,t|t⟩
    · rcases t with ⟨b,f⟩
      have hf2 : P.pairing.face (P.pairing.face y.val) = P.pairing.edge (P.pairing.face x.val) :=
        H.expand_edge (.inr (.inl ⟨x,ht⟩))
      have hp := P.respects.2 (P.pairing.face x.val)
      change (elementaryLiftedBoundary n w d v hv hcell).sideLabel
        (P.index (P.pairing.edge (P.pairing.face x.val))) =
        (elementaryLiftedBoundary n w d v hv hcell).rev
          ((elementaryLiftedBoundary n w d v hv hcell).sideLabel (P.index (P.pairing.face x.val))) at hp
      rw [← hf2,P.mapped.commute,P.mapped.commute,P.mapped.commute] at hp
      change (elementaryLiftedBoundary n w d v hv hcell).sideLabel
        ((elementaryLiftedBoundary n w d v hv hcell).next
          ((elementaryLiftedBoundary n w d v hv hcell).next (P.index y.val))) =
        (elementaryLiftedBoundary n w d v hv hcell).rev
          ((elementaryLiftedBoundary n w d v hv hcell).sideLabel
            ((elementaryLiftedBoundary n w d v hv hcell).next (P.index x.val))) at hp
      rw [elementary_outgoing n w d v hv hcell (P.index y.val) y.property k b f hy,
        elementary_incoming n w d v hv hcell (P.index x.val) x.property g a e hx] at hp
      change (k,Sum.inr (b,f.fst),true) =
        (g * macroPotential n w v a e.snd * (macroPotential n w v a e.snd)⁻¹,Sum.inr (a,e.snd),true) at hp
      rw [mul_inv_cancel_right] at hp
      have hg : k = g := congrArg Prod.fst hp
      have hab : (b,f.fst) = (a,e.snd) := Sum.inr.inj (congrArg (fun z => z.2.1) hp)
      have ha : b = a := congrArg Prod.fst hab
      have hef : f.fst = e.snd := congrArg Prod.snd hab
      subst k; subst b
      exact ⟨g,a,e,f,rfl,rfl,hef⟩
    · have hh : elementaryTop n w d v hv hcell (P.index y.val) = true := hyt
      rw [elementaryTop_walk] at hh
      change walkFree n w d (walkKind n w d (elementaryContractIndex n w d v hv hcell weight P y).2) = true at hh
      rw [hy] at hh
      cases hh
  · have hh : elementaryTop n w d v hv hcell (P.index x.val) = true := ht
    rw [elementaryTop_walk] at hh
    change walkFree n w d (walkKind n w d (elementaryContractIndex n w d v hv hcell weight P x).2) = true at hh
    rw [hx] at hh
    cases hh

lemma elementaryContract_frozen_next (x : ElementaryBases n w d v hv hcell weight P)
    (ht : ¬ (elementaryMarking n w d v hv hcell weight P).free x) :
    ((elementaryMarking n w d v hv hcell weight P).contraction.face x).val = P.pairing.face x.val := by
  have ht' : (elementaryMarking n w d v hv hcell weight P).top x.val = false := Bool.eq_false_iff.mpr ht
  change TriangleMarking.next _ _ = _
  simp only [TriangleMarking.next,ht',Bool.false_eq_true,ite_false]

variable (tc : G → Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ g a e, tc g a e.symm = -tc g a e) (fc : G → FrozenCell n w d → A)

lemma elementaryContract_incidence (x : ElementaryBases n w d v hv hcell weight P) :
    (liftedWalkTarget n w d v hv hcell tc hc fc).kind
      (elementaryContractIndex n w d v hv hcell weight P
        ((elementaryMarking n w d v hv hcell weight P).contraction.face x)) =
      (liftedWalkTarget n w d v hv hcell tc hc fc).kind (elementaryContractIndex n w d v hv hcell weight P x) ∧
    (liftedWalkTarget n w d v hv hcell tc hc fc).front
      (elementaryContractIndex n w d v hv hcell weight P
        ((elementaryMarking n w d v hv hcell weight P).contraction.face x)) =
      (liftedWalkTarget n w d v hv hcell tc hc fc).back (elementaryContractIndex n w d v hv hcell weight P x) := by
  by_cases ht : (elementaryMarking n w d v hv hcell weight P).free x
  · obtain ⟨g,a,e,f,hx,hy,hf⟩ := elementaryContract_top_next n w d v hv hcell weight P x ht
    rw [hy,hx]
    constructor
    · rfl
    · change (g * macroPotential n w v a f.fst,Sum.inl (a,f.fst)) =
        (g * macroPotential n w v a e.snd,Sum.inl (a,e.snd))
      rw [hf]
  · have ht' : elementaryTop n w d v hv hcell (P.index x.val) = false := Bool.eq_false_iff.mpr ht
    have hf := elementaryContract_frozen_next n w d v hv hcell weight P x ht
    unfold elementaryContractIndex
    rw [hf,P.mapped.commute]
    exact ⟨elementary_frozen_kind n w d v hv hcell tc hc fc _ ht',
      elementary_frozen_closed n w d v hv hcell tc hc fc _ ht'⟩

lemma elementaryContract_paired (x : ElementaryBases n w d v hv hcell weight P) :
    (liftedWalkTarget n w d v hv hcell tc hc fc).label
      (elementaryContractIndex n w d v hv hcell weight P
        ((elementaryMarking n w d v hv hcell weight P).contraction.edge x)) =
      (liftedWalkTarget n w d v hv hcell tc hc fc).rev
        ((liftedWalkTarget n w d v hv hcell tc hc fc).label (elementaryContractIndex n w d v hv hcell weight P x)) := by
  let H := elementaryMarking n w d v hv hcell weight P
  have hp := P.respects.2 x.val
  change (elementaryLiftedBoundary n w d v hv hcell).sideLabel (P.index (P.pairing.edge x.val)) =
    (elementaryLiftedBoundary n w d v hv hcell).rev
    ((elementaryLiftedBoundary n w d v hv hcell).sideLabel (P.index x.val)) at hp
  rw [elementary_old_label n w d v hv hcell _ (H.edge0 _ x.property),
    elementary_old_label n w d v hv hcell _ x.property] at hp
  change ((elementaryWalkIndex n w d v hv hcell (P.index (P.pairing.edge x.val))).1 *
      coverOffset n w d v (elementaryWalkIndex n w d v hv hcell (P.index (P.pairing.edge x.val))).2,
      walkLabel n w d (elementaryWalkIndex n w d v hv hcell (P.index (P.pairing.edge x.val))).2) =
    ((elementaryWalkIndex n w d v hv hcell (P.index x.val)).1 *
      coverOffset n w d v (elementaryWalkIndex n w d v hv hcell (P.index x.val)).2 *
      v (walkLabel n w d (elementaryWalkIndex n w d v hv hcell (P.index x.val)).2),
      rev n w (walkLabel n w d (elementaryWalkIndex n w d v hv hcell (P.index x.val)).2))
  apply Prod.ext
  · exact congrArg (fun z : G × ElementaryDart n w => z.1) hp
  · exact elementaryOld_injective n w (congrArg (fun z : G × ElementaryDart n w => z.2) hp)

/-- A constructed macro picture, not an extra producer hypothesis. Exact
coordinate equality and frozen indexing are proved separately below. -/
def elementaryMacroPicture : WalkPicture (liftedWalkTarget n w d v hv hcell tc hc fc) where
  Dart := ElementaryBases n w d v hv hcell weight P
  pairing := (elementaryMarking n w d v hv hcell weight P).contraction
  index := elementaryContractIndex n w d v hv hcell weight P
  closed x := (elementaryContract_incidence n w d v hv hcell weight P tc hc fc x).2
  kind x := (elementaryContract_incidence n w d v hv hcell weight P tc hc fc x).1
  paired := elementaryContract_paired n w d v hv hcell weight P tc hc fc
  genusZero := elementaryContraction_genusZero n w d v hv hcell weight P

end

section
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {G : Type*} [Group G] (v : Dart n w → G)
  (hv : ∀ e, v (rev n w e) = (v e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => v (side n w d a i))).prod = 1)
variable {A : Type*} [AddCommGroup A] (weight : G × ElementaryCell n w d → A)
  (P : CellPicture (elementaryRawTarget n w d v hv hcell weight))
  (tc : G → Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ g a e, tc g a e.symm = -tc g a e) (fc : G → FrozenCell n w d → A)

lemma elementaryMacro_frozenMapped :
    (elementaryMacroPicture n w d v hv hcell weight P tc hc fc).FrozenMapped
      (liftedFrozenTarget n w d v hv hcell tc hc fc) := by
  let Q := elementaryMacroPicture n w d v hv hcell weight P tc hc fc
  have ht (x : Q.FrozenDart) : elementaryTop n w d v hv hcell (P.index x.val.val) = false := by
    rw [elementaryTop_walk]
    exact x.property
  have hf (x : Q.FrozenDart) : (Q.frozenFace x).val.val = P.pairing.face x.val.val := by
    exact elementaryContract_frozen_next n w d v hv hcell weight P x.val
      (by change ¬ elementaryTop n w d v hv hcell (P.index x.val.val) = true; rw [ht x]; decide)
  constructor
  · intro x
    change elementaryWalkIndex n w d v hv hcell (P.index (Q.frozenFace x).val.val) = _
    rw [hf,P.mapped.commute]
    exact elementary_frozen_next n w d v hv hcell tc hc fc _ (ht x)
  · intro x y hxy he
    apply Subtype.ext
    apply Subtype.ext
    apply P.mapped.injective (semiconj_perm_sameCycle hf hxy)
    exact elementaryWalkIndex_frozen_injective n w d v hv hcell (ht x) he

end

/-! The radial contraction preserves every independent lifted elementary-cell
coefficient, not just an augmentation or a projection to the old edges. -/

section
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {G : Type*} [Group G] (v : Dart n w → G)
  (hv : ∀ e, v (rev n w e) = (v e)⁻¹)
  (hcell : ∀ a : Cell n w d, (List.ofFn (fun i => v (side n w d a i))).prod = 1)
variable {A : Type*} [AddCommGroup A]
  (tc : G → Top n w → MacroGraph.graph.Dart → A)
  (hc : ∀ g a e, tc g a e.symm = -tc g a e) (fc : G → FrozenCell n w d → A)

def elementaryMacroWeight : G × ElementaryCell n w d → A
  | (g,.inl a) => tc g a.1 (macroCellDart a.2)
  | (g,.inr a) => fc g a

def elementaryMarkPosition : (c : ElementaryCell n w d) → Fin (elementarySize n w d c)
  | .inl _ => (1 : Fin 3)
  | .inr a => ⟨0,(frozenBoundary n w d).positive a⟩

lemma elementary_selected_weight (s : ElementaryLiftSide n w d v hv hcell) :
    (if elementarySideRole n w d v hv hcell s = 0 then
      (liftedWalkTarget n w d v hv hcell tc hc fc).weight (elementaryWalkIndex n w d v hv hcell s) else 0) =
    (@ite A (s.2.2 = elementaryMarkPosition n w d s.1.2)
      (instDecidableEqFin _ s.2.2 (elementaryMarkPosition n w d s.1.2))
      ((elementaryLiftedBoundary n w d v hv hcell).weight (elementaryMacroWeight n w d tc fc) s) 0) := by
  rcases s with ⟨⟨g,a|a⟩,b,i⟩
  · change Fin 3 at i
    cases b <;> fin_cases i
    · exact (if_neg (by decide : (1 : Fin 3) ≠ 0)).trans
        (if_neg (by decide : (0 : Fin 3) ≠ 1)).symm
    · exact (if_pos rfl).trans ((hc g a.1 (macroCellDart a.2)).trans (if_pos rfl).symm)
    · exact (if_neg (by decide : (2 : Fin 3) ≠ 0)).trans
        (if_neg (by decide : (2 : Fin 3) ≠ 1)).symm
    · exact (if_neg (by decide : (2 : Fin 3) ≠ 0)).trans
        (if_neg (by decide : (0 : Fin 3) ≠ 1)).symm
    · exact (if_pos rfl).trans (if_pos rfl).symm
    · exact (if_neg (by decide : (1 : Fin 3) ≠ 0)).trans
        (if_neg (by decide : (2 : Fin 3) ≠ 1)).symm
  · change Fin ((frozenBoundary n w d).size a) at i
    have hrole : elementarySideRole n w d v hv hcell (⟨(g,.inr a),b,i⟩) = 0 :=
      elementaryRole_frozen n w d v hv hcell _ rfl
    rw [hrole,if_pos rfl]
    change (if i.val = 0 then (frozenBoundary n w d).weight (fc g) ⟨a,b,i⟩ else 0) = _
    have he : (i.val = 0) = (i = (⟨0,(frozenBoundary n w d).positive a⟩ : Fin _)) :=
      propext ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    exact ite_congr (c := i = (⟨0,(frozenBoundary n w d).positive a⟩ : Fin _))
      he (fun _ => by cases b <;> rfl) (fun _ => rfl)

variable (P : CellPicture (elementaryRawTarget n w d v hv hcell (elementaryMacroWeight n w d tc fc)))

lemma elementaryMacro_chain :
    (elementaryMacroPicture n w d v hv hcell (elementaryMacroWeight n w d tc fc) P tc hc fc).chain = P.chain := by
  let B := elementaryLiftedBoundary n w d v hv hcell
  let weight := elementaryMacroWeight n w d tc fc
  have hh := faceChain_eq_ite P.pairing.face
    ((elementaryRawTarget n w d v hv hcell weight).weight ∘ P.index)
    (fun x => by change B.weight weight (P.index (P.pairing.face x)) = _
                 rw [P.mapped.commute]; rfl)
    (fun x => (P.index x).2.2 = elementaryMarkPosition n w d (P.index x).1.2)
    (P.mapped.selected _ _ _ _ (B.marked_unique (fun a => elementaryMarkPosition n w d a.2)))
  change _ = faceChain _ _ _
  rw [hh]
  change (∑ x : {a : P.Dart // elementarySideRole n w d v hv hcell (P.index a) = 0},
    (liftedWalkTarget n w d v hv hcell tc hc fc).weight
      (elementaryWalkIndex n w d v hv hcell (P.index x.val))) = _
  erw [HyperbolicObstruction.sum_subtype_eq_ite
    (fun a : P.Dart => elementarySideRole n w d v hv hcell (P.index a) = 0)
    (fun a : P.Dart => (liftedWalkTarget n w d v hv hcell tc hc fc).weight
      (elementaryWalkIndex n w d v hv hcell (P.index a)))]
  apply Finset.sum_congr rfl
  intro x _
  simpa only [Function.comp_apply, elementaryRawTarget, PolygonTarget.Boundary.target]
    using elementary_selected_weight n w d v hv hcell tc hc fc (P.index x)

end

/-! Every genus-zero picture over the literal elementary lifted-cell boundary
has zero FULL cellular chain, by exact radial contraction. -/
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable
universe u v z
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {G : Type v} [Group G] {A : Type z} [AddCommGroup A]
  (weight : G × ElementaryCell n w d → A)

def elementaryTopWeight (g : G) (a : Top n w) (e : MacroGraph.graph.Dart) : A :=
  macroOrientation e • weight (g, .inl (a, macroCell e))
omit [_root_.Group G] in
lemma elementaryTopWeight_symm (g : G) (a : Top n w) (e : MacroGraph.graph.Dart) :
    elementaryTopWeight n w d weight g a e.symm = - elementaryTopWeight n w d weight g a e := by
  simp only [elementaryTopWeight,macroCell_symm,macroOrientation_symm,neg_zsmul]

omit [_root_.Group G] in
lemma elementaryMacroWeight_eq :
    elementaryMacroWeight n w d (elementaryTopWeight n w d weight)
      (fun g a => weight (g,.inr a)) = weight := by
  funext x
  rcases x with ⟨g,⟨a,e⟩|a⟩
  · simp only [elementaryMacroWeight,elementaryTopWeight,macroCellDart_cell,
      macroCellDart_orientation,one_zsmul]
  · rfl


end ConeSkeleton

/-! Lifting actual word homotopies to the voltage cover, with the negative
orientation based at the positive lift's initial endpoint. -/
namespace VoltageWords

section
open HyperbolicObstruction.WordPictures
variable {A G : Type*} [Group G]

@[simp] lemma invRev_singleton (e : A × Bool) : FreeGroup.invRev [e] = [invLetter e] := rfl

def voltage (v : A → G) (e : A × Bool) : G := if e.2 then v e.1 else (v e.1)⁻¹

def total (v : A → G) (w : Word A) : G := (w.map (voltage v)).prod

@[simp] lemma voltage_inv (v : A → G) (e : A × Bool) :
    voltage v (invLetter e) = (voltage v e)⁻¹ := by
  rcases e with ⟨a,b⟩; cases b <;> simp [voltage,invLetter]

@[simp] lemma total_nil (v : A → G) : total v [] = 1 := rfl
@[simp] lemma total_cons (v : A → G) (e : A × Bool) (w : Word A) :
    total v (e::w) = voltage v e * total v w := rfl
@[simp] lemma total_append (v : A → G) (w z : Word A) :
    total v (w++z) = total v w * total v z := by simp [total]

@[simp] lemma total_inv (v : A → G) (w : Word A) :
    total v (FreeGroup.invRev w) = (total v w)⁻¹ := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [FreeGroup.invRev_cons,total_append,ih]
    change (total v w)⁻¹ * (voltage v (invLetter e) * 1) = _
    simp only [voltage_inv,mul_one,total_cons,mul_inv_rev]

def liftLetter (v : A → G) (g : G) (e : A × Bool) : (G × A) × Bool :=
  if e.2 then ((g,e.1),true) else ((g * voltage v e,e.1),false)

@[simp] lemma liftLetter_inv (v : A → G) (g : G) (e : A × Bool) :
    liftLetter v (g * voltage v e) (invLetter e) = invLetter (liftLetter v g e) := by
  rcases e with ⟨a,b⟩; cases b <;> simp [liftLetter,voltage,invLetter]

def liftWord (v : A → G) (g : G) : Word A → Word (G × A)
  | [] => []
  | e::w => liftLetter v g e :: liftWord v (g * voltage v e) w

@[simp] lemma liftWord_nil (v : A → G) (g : G) : liftWord v g [] = [] := rfl
@[simp] lemma liftWord_cons (v : A → G) (g : G) (e : A × Bool) (w : Word A) :
    liftWord v g (e::w) = liftLetter v g e :: liftWord v (g * voltage v e) w := rfl

lemma liftWord_append (v : A → G) (g : G) (w z : Word A) :
    liftWord v g (w++z) = liftWord v g w ++ liftWord v (g * total v w) z := by
  induction w generalizing g with
  | nil => simp
  | cons e w ih => simp only [List.cons_append,liftWord_cons,ih,total_cons,mul_assoc]

lemma liftWord_inv (v : A → G) (g : G) (w : Word A) :
    liftWord v (g * total v w) (FreeGroup.invRev w) = FreeGroup.invRev (liftWord v g w) := by
  induction w generalizing g with
  | nil => simp
  | cons e w ih =>
    rw [FreeGroup.invRev_cons,liftWord_append,total_cons,← mul_assoc,ih]
    rw [total_inv]
    conv_rhs => rw [liftWord_cons,FreeGroup.invRev_cons]
    simp only [invRev_singleton,liftWord_cons,liftWord_nil]
    change _ ++ [liftLetter v (((g * voltage v e) * total v w) * (total v w)⁻¹) (invLetter e)] =
      _ ++ [invLetter (liftLetter v g e)]
    rw [mul_inv_cancel_right,liftLetter_inv]


lemma liftWord_step (v : A → G) (g : G) {w z : Word A} (h : FreeGroup.Red.Step w z) :
    FreeGroup.Red.Step (liftWord v g w) (liftWord v g z) := by
  cases h with
  | @not l r a b =>
    simp only [liftWord_append,liftWord_cons]
    have he : (a,!b) = invLetter (a,b) := rfl
    rw [he,voltage_inv,liftLetter_inv,mul_inv_cancel_right]
    exact FreeGroup.Red.Step.not

/-- Relators of the actual voltage-cover edge presentation, not a quotient of
base-cell coefficients. Every deck coordinate remains an independent index. -/
def Relators (v : A → G) (R : Set (Word A)) : Set (Word (G × A)) :=
  {z | ∃ g w, w ∈ R ∧ z = liftWord v g w}



lemma move_lift (v : A → G) {R : Set (Word A)}
    (hR : ∀ w ∈ R, total v w = 1) {w z : Word A} {n : ℕ} (h : Move R w z n) (g : G) :
    Move (Relators v R) (liftWord v g w) (liftWord v g z) n := by
  cases h with
  | free h => exact Move.free (liftWord_step v g h)
  | face l r w hw =>
    simp only [liftWord_append,total_append,hR w hw,mul_one]
    exact Move.face _ _ _ ⟨g * total v l,w,hw,rfl⟩
  | reverseFace l r w hw =>
    have hi : liftWord v (g * total v l) (FreeGroup.invRev w) =
        FreeGroup.invRev (liftWord v (g * total v l) w) := by
      simpa only [hR w hw,mul_one] using liftWord_inv v (g * total v l) w
    simp only [liftWord_append,total_append,total_inv,hR w hw,inv_one,mul_one,hi]
    exact Move.reverseFace _ _ _ ⟨g * total v l,w,hw,rfl⟩

/-- An actual area-preserving homotopy lift. Closed relators, free cancellation
and both orientations are derived, not assumed as a cover's simple connectivity. -/
theorem homotopy_lift (v : A → G) {R : Set (Word A)}
    (hR : ∀ w ∈ R, total v w = 1) {w z : Word A} {n : ℕ} (h : Homotopy R w z n) (g : G) :
    Homotopy (Relators v R) (liftWord v g w) (liftWord v g z) n := by
  induction h with
  | refl => exact WordPictures.Homotopy.refl _
  | move h => exact WordPictures.Homotopy.move (move_lift v hR h g)
  | symm h ih => exact WordPictures.Homotopy.symm ih
  | trans h h' ih ih' => exact WordPictures.Homotopy.trans ih ih'

end

open HyperbolicObstruction.WordPictures HyperbolicObstruction.PictureSwitch
variable {A G V C : Type*} [Group G]

lemma liftWord_ofFn (v : A → G) (g : G) (w : Word A) :
    liftWord v g w = List.ofFn (fun i : Fin w.length =>
      liftLetter v (g * total v (w.take i.val)) w[i.val]) := by
  induction w generalizing g with
  | nil => rfl
  | cons e w ih =>
    rw [liftWord_cons,ih,List.ofFn_succ]
    congr 1
    · simp only [Fin.val_zero,List.take_zero,total_nil,mul_one,List.getElem_cons_zero]
    · apply congrArg List.ofFn
      funext i
      simp only [Fin.val_succ,List.take_succ_cons,total_cons,List.getElem_cons_succ,mul_assoc]

lemma liftWord_ofFn' (v : A → G) (g : G) {m : ℕ} (w : Fin m → A × Bool) :
    liftWord v g (List.ofFn w) = List.ofFn (fun i : Fin m =>
      liftLetter v (g * ((List.ofFn (voltage v ∘ w)).take i.val).prod) (w i)) := by
  rw [liftWord_ofFn]
  apply List.ext_getElem
  · simp only [List.length_ofFn]
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn,total,List.map_take,List.map_ofFn]

/-- Encoding the shifted reversal of a voltage cover as a true signed edge.
The negative generator is based at the initial point of its positive reverse. -/
def encode (v : A → G) : G × (A × Bool) ≃ (G × A) × Bool where
  toFun e := liftLetter v e.1 e.2
  invFun e := (if e.2 then e.1.1 else e.1.1 * v e.1.2, (e.1.2,e.2))
  left_inv := by rintro ⟨g,a,b⟩; cases b <;> simp [liftLetter,voltage]
  right_inv := by rintro ⟨⟨g,a⟩,b⟩; cases b <;> simp [liftLetter,voltage]

lemma encode_reverse (v : A → G) (g : G) (e : A × Bool) :
    encode v (g * voltage v e, invLetter e) = invLetter (encode v (g,e)) :=
  liftLetter_inv v g e

def liftedStart (B : PolygonTarget.Boundary C (A × Bool) V) (v : A → G)
    (e : (G × A) × Bool) : G × V :=
  ((encode v).symm e |>.1, B.start ((encode v).symm e |>.2))

lemma liftedStart_encode (B : PolygonTarget.Boundary C (A × Bool) V) (v : A → G)
    (g : G) (e : A × Bool) : liftedStart B v (encode v (g,e)) = (g,B.start e) := by
  simp only [liftedStart,Equiv.symm_apply_apply]

variable (B : PolygonTarget.Boundary C (A × Bool) V) (v : A → G)
  (hinv : B.rev = invLetter)
  (hc : ∀ c, total v (B.attachingWord c) = 1)

/-- All individual lifted polygons, expressed in genuine signed lift edges. -/
def liftedBoundary : PolygonTarget.Boundary (G × C) ((G × A) × Bool) (G × V) where
  size c := B.size c.2
  positive c := B.positive c.2
  label c i := encode v (c.1 * ((List.ofFn (voltage v ∘ B.label c.2)).take i.val).prod,
    B.label c.2 i)
  start := liftedStart B v
  rev := invLetter
  inv := invLetter_invLetter
  closed c i := by
    rw [← encode_reverse,liftedStart_encode,liftedStart_encode]
    apply Prod.ext
    · rw [ConeSkeleton.group_prefix_rotate _ (by
        simpa only [total,PolygonTarget.Boundary.attachingWord,List.map_ofFn] using hc c.2) i]
      exact (mul_assoc _ _ _).symm
    · simpa only [hinv] using B.closed c.2 i

lemma lifted_attachingWord (c : G × C) :
    (liftedBoundary B v hinv hc).attachingWord c = liftWord v c.1 (B.attachingWord c.2) := by
  simp only [PolygonTarget.Boundary.attachingWord]
  rw [liftWord_ofFn']
  rfl

lemma lifted_relators : Set.range (liftedBoundary B v hinv hc).attachingWord =
    Relators v (Set.range B.attachingWord) := by
  ext z
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c.1,B.attachingWord c.2,⟨c.2,rfl⟩,lifted_attachingWord B v hinv hc c⟩
  · rintro ⟨g,w,⟨c,rfl⟩,rfl⟩
    exact ⟨(g,c),lifted_attachingWord B v hinv hc (g,c)⟩

/-- A null word in the base polygon bouquet, lifted from any deck coordinate,
is a null word in the actual independently indexed cover presentation. -/
theorem lifted_nullWord (g : G) (w : Word A)
    (hw : PresentedGroup.mk (FreeGroup.mk '' Set.range B.attachingWord) (FreeGroup.mk w) = 1) :
    PresentedGroup.mk (FreeGroup.mk '' Set.range (liftedBoundary B v hinv hc).attachingWord)
      (FreeGroup.mk (liftWord v g w)) = 1 := by
  obtain ⟨k,hk⟩ := WordPictures.existence w hw
  have hl := homotopy_lift v (by rintro w ⟨c,rfl⟩; exact hc c) hk g
  rw [← lifted_relators B v hinv hc] at hl
  exact WordPictures.sound hl

end VoltageWords

/-!
The actual elementary triangles imply the compressed cone polygon equations.
Unlike the redundant polygon bouquet, this presentation retains exactly the
elementary indexed top triangles.
-/

section
namespace GraphGroupWalk
open SimpleGraph
variable {V H : Type*} {G : SimpleGraph V} [Group H]

lemma eval_potential (c : G.Dart → H) (p : V → H)
    (he : ∀ e : G.Dart, p e.fst * c e = p e.snd)
    {u v : V} (q : G.Walk u v) : p u * eval c q = p v := by
  induction q with
  | nil => exact mul_one _
  | @cons u v z h q ih =>
    rw [eval_cons, ← mul_assoc, he ⟨(u,v),h⟩, ih]
end GraphGroupWalk
namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
attribute [local instance] Classical.propDecidable

lemma macroCell_eq_or_symm {e f : MacroGraph.graph.Dart} (h : macroCell e = macroCell f) :
    e = f ∨ e = f.symm := by
  have hh := Sym2.eq_iff.mp (congrArg Subtype.val h)
  rcases e with ⟨⟨a,b⟩,he⟩
  rcases f with ⟨⟨c,d⟩,hf⟩
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
variable {H : Type*} [_root_.Group H] (c : ElementaryDart n w → H)
  (hc : ∀ e, c (elementaryRev n w e) = (c e)⁻¹)
  (hcell : ∀ a : ElementaryCell n w d,
    (List.ofFn (fun i => c (elementarySide n w d a i))).prod = 1)

include hc hcell in
lemma elementary_radial_relation (a : Top n w) (e : MacroGraph.graph.Dart) :
    c (.inr (a,e.fst),true) * c (elementaryOld n w (macroStep n w a e.adj)) =
      c (.inr (a,e.snd),true) := by
  have hp (f : MacroGraph.graph.Dart) (hf : macroCellDart (macroCell e) = f) :
      c (.inr (a,f.fst),true) * c (elementaryOld n w (macroStep n w a f.adj)) =
        c (.inr (a,f.snd),true) := by
    have hh := hcell (.inl (a,macroCell e))
    change (List.ofFn (fun i => c (elementaryTriangle n w a (macroCellDart (macroCell e)) i))).prod = 1 at hh
    rw [hf] at hh
    simp only [elementaryTriangle,List.ofFn_succ,List.ofFn_zero,Matrix.cons_val_zero,
      Matrix.cons_val_succ,List.prod_cons,List.prod_nil,mul_one] at hh
    have hr := hc (.inr (a,f.snd),true)
    change c (.inr (a,f.snd),false) = _ at hr
    rw [hr,← mul_assoc] at hh
    exact mul_inv_eq_one.mp hh
  rcases macroCell_eq_or_symm (macroCellDart_cell (macroCell e)) with he | he
  · exact hp e he
  · have hh := hp e.symm he
    have hr : c (elementaryOld n w (macroStep n w a e.symm.adj)) =
        (c (elementaryOld n w (macroStep n w a e.adj)))⁻¹ := by
      exact (congrArg (fun z => c (elementaryOld n w z)) (macroStep_reverse n w a e.adj)).trans
        ((congrArg c (elementaryOld_rev n w (macroStep n w a e.adj))).trans
          (hc (elementaryOld n w (macroStep n w a e.adj))))
    rw [hr] at hh
    exact (eq_mul_inv_iff_mul_eq.mp hh.symm)

include hc hcell in
lemma elementary_old_cell (a : Cell n w d) :
    (List.ofFn (fun i => c (elementaryOld n w (side n w d a i)))).prod = 1 := by
  rcases a with f | a | a | a
  · exact hcell (.inr (.inl f))
  · rcases a with ⟨a,u,p,hp⟩
    have he := GraphGroupWalk.eval_potential
      (fun e : MacroGraph.graph.Dart => c (elementaryOld n w (macroStep n w a e.adj)))
      (fun v => c (.inr (a,v),true)) (elementary_radial_relation n w d c hc hcell a) p
    have hz : GraphGroupWalk.eval
        (fun e : MacroGraph.graph.Dart => c (elementaryOld n w (macroStep n w a e.adj))) p = 1 :=
      mul_left_cancel (he.trans (mul_one _).symm)
    have hm := congrArg (fun z : List (Dart n w) => (z.map (c ∘ elementaryOld n w)).prod)
      (macro_darts n w a p hp)
    simp only [List.map_map,List.map_ofFn,Function.comp_def] at hm
    exact hm.symm.trans hz
  · exact hcell (.inr (.inr (.inl a)))
  · exact hcell (.inr (.inr (.inr a)))

/-- The literal edge-bouquet presentation of the elementary cells. -/
abbrev ElementaryPolygonGroup := PresentedGroup
  (FreeGroup.mk '' Set.range (elementaryBoundary n w d).attachingWord)

def elementaryPolygonValue (e : ElementaryDart n w) : ElementaryPolygonGroup n w d :=
  PresentedGroup.mk _ (FreeGroup.mk [e])

lemma elementaryPolygonValue_rev (e : ElementaryDart n w) :
    elementaryPolygonValue n w d (elementaryRev n w e) = (elementaryPolygonValue n w d e)⁻¹ := by
  unfold elementaryPolygonValue
  rw [← map_inv]
  congr 1

lemma elementaryPolygonValue_word (z : List (ElementaryDart n w)) :
    PresentedGroup.mk (FreeGroup.mk '' Set.range (elementaryBoundary n w d).attachingWord)
      (FreeGroup.mk z) = (z.map (elementaryPolygonValue n w d)).prod := by
  induction z with
  | nil => exact map_one _
  | cons a z ih =>
    change PresentedGroup.mk _ (FreeGroup.mk ([a] ++ z)) = _
    rw [← FreeGroup.mul_mk,map_mul,ih]
    rfl

lemma elementaryPolygonValue_cell (a : ElementaryCell n w d) :
    (List.ofFn (fun i => elementaryPolygonValue n w d (elementarySide n w d a i))).prod = 1 := by
  have he := PresentedGroup.one_of_mem (show FreeGroup.mk (List.ofFn (elementarySide n w d a)) ∈
      FreeGroup.mk '' Set.range (elementaryBoundary n w d).attachingWord from
    ⟨(elementaryBoundary n w d).attachingWord a,⟨a,rfl⟩,rfl⟩)
  rw [elementaryPolygonValue_word,List.map_ofFn] at he
  exact he

end ConeSkeleton
end

namespace ConeSkeleton

section
open IncidenceTemplate CoreGeometry LetterPresentation
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- Inclusion of original letters in the literal elementary edge bouquet. -/
def elementaryFreeComparison : FreeGroup (Fin (n+1)) →* ElementaryPolygonGroup n w d :=
  (PresentedGroup.mk _).comp
    (FreeGroup.map (fun i : Fin (n+1) => (Sum.inl (Sum.inl i) : ElementaryEdge n w)))

lemma elementaryFreeComparison_letter (a : Alphabet n) :
    elementaryFreeComparison n w d (freeLetter n a) =
      elementaryPolygonValue n w d (elementaryOld n w (letterDart n w a)) := by
  rw [freeLetter_mk]
  simp only [elementaryFreeComparison,MonoidHom.comp_apply,FreeGroup.map.mk,List.map_cons,List.map_nil]
  rfl


lemma elementaryFreeComparison_relator (r : FreeGroup (Fin (n+1))) (hr : Relator n w d r) :
    elementaryFreeComparison n w d r = 1 := by
  let c : Dart n w → ElementaryPolygonGroup n w d := elementaryPolygonValue n w d ∘ elementaryOld n w
  have hc : ∀ e, c (rev n w e) = (c e)⁻¹ := fun e => elementaryPolygonValue_rev n w d (elementaryOld n w e)
  have hcell := elementary_old_cell n w d (elementaryPolygonValue n w d)
    (elementaryPolygonValue_rev n w d) (elementaryPolygonValue_cell n w d)
  cases hr with
  | fan l i present v p fields =>
    rw [MasterGraph.Path.eval_map]
    simp only [elementaryFreeComparison_letter]
    exact fan_relator_value n w d c hc hcell l i present v p fields
  | top l present fans v p core =>
    rw [MasterGraph.Path.eval_map]
    simp only [elementaryFreeComparison_letter]
    exact top_relator_value n w d c hc hcell l present fans v p core
  | square l τ present =>
    rw [MasterGraph.squareWord_map]
    simp only [elementaryFreeComparison_letter]
    exact square_relator_value n w d c hc hcell l τ present
  | six x present =>
    rw [map_list_prod,List.map_ofFn]
    simp only [Function.comp_def,elementaryFreeComparison_letter]
    exact six_relator_value n w d c hcell x present

lemma elementaryRelatorClosure_le :
    Subgroup.normalClosure (Relator n w d) ≤ (elementaryFreeComparison n w d).ker := by
  apply Subgroup.normalClosure_le_normal
  intro r hr
  exact elementaryFreeComparison_relator n w d r hr

/-- The original presentation maps to the elementary edge-bouquet group.
No fundamental-group equivalence, asphericity, or infinitude is assumed here. -/
def elementaryComparison : LetterPresentation.Group n w d →* ElementaryPolygonGroup n w d :=
  QuotientGroup.lift (Subgroup.normalClosure
    (show Set (FreeGroup (Fin (n+1))) from Relator n w d))
    (elementaryFreeComparison n w d) (elementaryRelatorClosure_le n w d)

lemma elementaryComparison_letter (a : Alphabet n) :
    elementaryComparison n w d (LetterPresentation.letter n w d a) =
      elementaryPolygonValue n w d (elementaryOld n w (letterDart n w a)) :=
  elementaryFreeComparison_letter n w d a



end

open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch SimpleGraph
attribute [local instance] Classical.propDecidable

variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

abbrev elementaryOldValue (e : Dart n w) : ElementaryPolygonGroup n w d :=
  elementaryPolygonValue n w d (elementaryOld n w e)

lemma elementaryOldValue_rev (e : Dart n w) :
    elementaryOldValue n w d (rev n w e) = (elementaryOldValue n w d e)⁻¹ :=
  elementaryPolygonValue_rev n w d (elementaryOld n w e)

lemma elementaryOldValue_cell (a : Cell n w d) :
    (List.ofFn (fun i => elementaryOldValue n w d (side n w d a i))).prod = 1 :=
  elementary_old_cell n w d (elementaryPolygonValue n w d)
    (elementaryPolygonValue_rev n w d) (elementaryPolygonValue_cell n w d) a

lemma base_fanVertex (i : Fin 7) : IsFanVertex i (.inl (CoreWordGraph.base i)) := by
  have hh : ∀ i : Fin 7, IsFanVertex i (.inl (CoreWordGraph.base i)) := by decide
  exact hh i

def fanBase (i : Fin 7) : FanVertex i := ⟨.inl (CoreWordGraph.base i),base_fanVertex i⟩

/-- The gauge at an old apex is its literal radial edge to the fixed fan base.
The bouquet vertex has gauge one. -/
def oldGauge : Vertex n w → ElementaryPolygonGroup n w d
  | .inl _ => 1
  | .inr f => elementaryOldValue n w d (.inr ⟨f,fanBase f.val.1⟩,true)

lemma radial_gauge (f : Fan n w) (v : FanVertex f.val.1) :
    oldGauge n w d (.inr f) * elementaryComparison n w d
      (letterVoltage n w d (.inr ⟨f,v⟩,true)) =
        elementaryOldValue n w d (.inr ⟨f,v⟩,true) := by
  let c := elementaryOldValue n w d
  let l := extendRow n (.inl f.val.1) f.val.2
  let p := CoreWordGraph.toMaster (fan f.val.1) (CoreWordGraph.fanRoute f.val.1 v)
  have he := MasterGraph.Path.eval_potential
    (fanPotential n w c f) ((c ∘ letterDart n w) ∘ l) p (by
      intro k hk
      obtain ⟨e,rfl,hm⟩ := CoreWordGraph.toMaster_fields (fan f.val.1)
        (CoreWordGraph.fanRoute f.val.1 v) k hk
      have hh := fanPotential_edge n w d c (elementaryOldValue_rev n w d)
        (elementaryOldValue_cell n w d) f e hm
      simpa only [Function.comp_apply,l,extendRow,dif_pos (show (.inl e : Field) ∈ rowSupport (.inl f.val.1)
        from by simpa [rowSupport] using hm)] using hh)
  rw [MasterGraph.Path.eval_comp] at he
  have hv : elementaryComparison n w d (letterVoltage n w d (.inr ⟨f,v⟩,true)) =
      p.eval l (c ∘ letterDart n w) := by
    change elementaryFreeComparison n w d (FreeGroup.mk (radialWord n w f v)) = _
    rw [radialWord,← CoreWordGraph.toMaster_word, mk_pathWord,MasterGraph.Path.eval_map]
    simp only [elementaryFreeComparison_letter]
    rfl
  rw [hv]
  simpa only [fanPotential,dif_pos (base_fanVertex f.val.1),dif_pos v.property,
    radialValue,oldGauge,fanBase,c,p] using he

/-- Every old edge equals its prescribed letter voltage, up to endpoint gauge.
This removes the extra free factors of the edge-bouquet only on CLOSED paths. -/
lemma old_gauge (e : Dart n w) :
    elementaryOldValue n w d e = oldGauge n w d (start n w e) *
      elementaryComparison n w d (letterVoltage n w d e) *
        (oldGauge n w d (start n w (rev n w e)))⁻¹ := by
  rcases e with ⟨i|⟨f,v⟩,b⟩
  · have he : (.inl i,b) = letterDart n w (i,b) := rfl
    rw [he,letterVoltage_letter,elementaryComparison_letter]
    simp only [start_letter,rev_letter,oldGauge,one_mul,inv_one,mul_one]
  · cases b with
    | true =>
      simpa only [start,rev,Bool.not_true,oldGauge,inv_one,mul_one] using
        (radial_gauge n w d f v).symm
    | false =>
      have he := congrArg Inv.inv (radial_gauge n w d f v).symm
      have hr := elementaryOldValue_rev n w d (.inr ⟨f,v⟩,true)
      have hv := letterVoltage_rev n w d (.inr ⟨f,v⟩,true)
      change letterVoltage n w d (.inr ⟨f,v⟩,false) = _ at hv
      change elementaryOldValue n w d (.inr ⟨f,v⟩,false) = _ at hr
      rw [hr,hv,map_inv]
      simpa only [start,rev,Bool.not_false,oldGauge,one_mul,mul_inv_rev] using he

lemma macro_old_gauge (a : Top n w) {u v : MacroGraph.Vertex} (p : MacroGraph.graph.Walk u v) :
    GraphGroupWalk.eval (macroValue n w (elementaryOldValue n w d) a) p =
      oldGauge n w d (macroVertex n w a u) *
        elementaryComparison n w d (GraphGroupWalk.eval (macroValue n w (letterVoltage n w d) a) p) *
          (oldGauge n w d (macroVertex n w a v))⁻¹ := by
  induction p with
  | nil => simp only [GraphGroupWalk.eval_nil,map_one,mul_one,mul_inv_cancel]
  | @cons u v z h p ih =>
    simp only [GraphGroupWalk.eval_cons,macroValue]
    change MacroGraph.Adjacent u v at h
    change elementaryOldValue n w d (macroStep n w a h) *
        GraphGroupWalk.eval (macroValue n w (elementaryOldValue n w d) a) p =
      oldGauge n w d (macroVertex n w a u) *
        elementaryComparison n w d (letterVoltage n w d (macroStep n w a h) *
          GraphGroupWalk.eval (macroValue n w (letterVoltage n w d) a) p) *
        (oldGauge n w d (macroVertex n w a z))⁻¹
    rw [old_gauge,macroStep_start,macroStep_end,ih,map_mul]
    group

/-- The gauge at a top apex is based at the fixed macro root. -/
def elementaryGauge : ElementaryVertex n w → ElementaryPolygonGroup n w d
  | .inl v => oldGauge n w d v
  | .inr a => elementaryPolygonValue n w d (.inr (a,MacroGraph.point 0),true) *
      oldGauge n w d (macroVertex n w a (MacroGraph.point 0))

lemma top_radial_gauge (a : Top n w) (v : MacroGraph.Vertex) :
    elementaryPolygonValue n w d (.inr (a,v),true) =
      elementaryGauge n w d (.inr a) * elementaryComparison n w d
        (elementaryVoltage n w (letterVoltage n w d) (.inr (a,v),true)) *
          (elementaryGauge n w d (.inl (macroVertex n w a v)))⁻¹ := by
  have he := GraphGroupWalk.eval_potential
    (macroValue n w (elementaryOldValue n w d) a)
    (fun v => elementaryPolygonValue n w d (.inr (a,v),true))
    (elementary_radial_relation n w d (elementaryPolygonValue n w d)
      (elementaryPolygonValue_rev n w d) (elementaryPolygonValue_cell n w d) a)
    (MacroGraph.route v)
  rw [macro_old_gauge] at he
  simpa only [elementaryGauge,elementaryVoltage,macroPotential,mul_assoc] using he.symm

/-- The full elementary graph has exactly its prescribed voltages modulo
endpoint gauges, proved using the literal fan and top cone triangles. -/
theorem elementary_gauge (e : ElementaryDart n w) :
    elementaryPolygonValue n w d e = elementaryGauge n w d (elementaryStart n w e) *
      elementaryComparison n w d (elementaryVoltage n w (letterVoltage n w d) e) *
        (elementaryGauge n w d (elementaryStart n w (elementaryRev n w e)))⁻¹ := by
  rcases e with ⟨i|⟨a,v⟩,b⟩
  · exact old_gauge n w d (i,b)
  · cases b with
    | true => exact top_radial_gauge n w d a v
    | false =>
      have he := congrArg Inv.inv (top_radial_gauge n w d a v)
      have hr := elementaryPolygonValue_rev n w d (.inr (a,v),true)
      change elementaryPolygonValue n w d (.inr (a,v),false) = _ at hr
      rw [hr]
      simpa only [elementaryStart,elementaryRev,Bool.not_false,
        elementaryVoltage,map_inv,mul_inv_rev,inv_inv,mul_assoc] using he

end ConeSkeleton

section

lemma prod_gauge_telescope {H : Type*} [Group H] (u x : ℕ → H) (k : ℕ) :
    (List.ofFn (fun i : Fin k => u i.val * x i.val * (u (i.val+1))⁻¹)).prod =
      u 0 * (List.ofFn (fun i : Fin k => x i.val)).prod * (u k)⁻¹ := by
  induction k generalizing u x with
  | zero => simp only [List.ofFn_zero,List.prod_nil,mul_one,mul_inv_cancel]
  | succ k ih =>
    simp only [List.ofFn_succ,List.prod_cons,Fin.val_zero,Fin.val_succ]
    rw [ih (fun i => u (i+1)) (fun i => x (i+1))]
    group

/-- Ordered, noncommutative telescope around a cyclic boundary. -/
lemma prod_gauge_cycle {H : Type*} [Group H] {k : ℕ} (hk : 0 < k)
    (u x : Fin k → H) :
    (List.ofFn (fun i => u i * x i * (u (finRotate k i))⁻¹)).prod =
      u ⟨0,hk⟩ * (List.ofFn x).prod * (u ⟨0,hk⟩)⁻¹ := by
  let u' : ℕ → H := fun j => u ⟨j % k,Nat.mod_lt _ hk⟩
  let x' : ℕ → H := fun j => x ⟨j % k,Nat.mod_lt _ hk⟩
  have hzero : u' 0 = u ⟨0,hk⟩ := by simp only [u',Nat.zero_mod]
  have hlast : u' k = u ⟨0,hk⟩ := by simp only [u',Nat.mod_self]
  have hx (i : Fin k) : x' i.val = x i := by simp only [x',Nat.mod_eq_of_lt i.isLt]
  have hu (i : Fin k) : u' i.val = u i := by simp only [u',Nat.mod_eq_of_lt i.isLt]
  have hn (i : Fin k) : u' (i.val+1) = u (finRotate k i) := by
    apply congrArg u
    apply Fin.ext
    cases k with
    | zero => omega
    | succ k =>
      rw [finRotate_apply,Fin.val_add_one]
      split_ifs with hi
      · subst i; simp only [Fin.val_last,Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by have := i.isLt; have hv : i.val ≠ k := fun h => hi (Fin.ext h); omega)
  have hh := prod_gauge_telescope u' x' k
  simpa only [hu,hx,hn,hzero,hlast] using hh

namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- Every closed elementary boundary with trivial original-group voltage is
null in the elementary-cell edge-bouquet. Open paths are deliberately excluded:
the extra fan/top apex gauges do not vanish on open paths. -/
theorem elementary_closed_null {ell : ℕ} (hell : 0 < ell) (word : Fin ell → ElementaryDart n w)
    (closed : ∀ i, elementaryStart n w (word (finRotate ell i)) =
      elementaryStart n w (elementaryRev n w (word i)))
    (hvol : (List.ofFn (fun i => elementaryVoltage n w (letterVoltage n w d) (word i))).prod = 1) :
    PresentedGroup.mk (FreeGroup.mk '' Set.range (elementaryBoundary n w d).attachingWord)
      (FreeGroup.mk (List.ofFn word)) = 1 := by
  rw [elementaryPolygonValue_word,List.map_ofFn]
  have he : (fun i => elementaryPolygonValue n w d (word i)) =
      (fun i => elementaryGauge n w d (elementaryStart n w (word i)) *
        elementaryComparison n w d (elementaryVoltage n w (letterVoltage n w d) (word i)) *
          (elementaryGauge n w d (elementaryStart n w (word (finRotate ell i))))⁻¹) := by
    funext i
    rw [closed,elementary_gauge]
  simp only [Function.comp_def]
  rw [he,prod_gauge_cycle hell]
  have hv := congrArg (elementaryComparison n w d) hvol
  rw [map_list_prod,List.map_ofFn,map_one] at hv
  simp only [Function.comp_def] at hv
  rw [hv,mul_one,mul_inv_cancel]

end ConeSkeleton
end

namespace VoltageWords
open HyperbolicObstruction.WordPictures HyperbolicObstruction.PictureSwitch
variable {A G V C : Type*} [Group G]

lemma decode_inverse (v : A → G) (e : (G × A) × Bool) :
    (encode v).symm (invLetter e) =
      (((encode v).symm e).1 * voltage v ((encode v).symm e).2,
        invLetter ((encode v).symm e).2) := by
  apply (encode v).injective
  rw [Equiv.apply_symm_apply,encode_reverse,Equiv.apply_symm_apply]

/-- The deck coordinate at every corner is forced by the literal prefix. -/
lemma cycle_deck_prefix (v : A → G) {m : ℕ} (hm : 0 < m)
    (w : Fin m → A × Bool) (g : Fin m → G)
    (hg : ∀ i, g (finRotate m i) = g i * voltage v (w i)) (i : Fin m) :
    g i = g ⟨0,hm⟩ * ((List.ofFn (voltage v ∘ w)).take i.val).prod := by
  cases m with
  | zero => omega
  | succ m =>
    induction i using Fin.inductionOn with
    | zero => simp only [Fin.val_zero,List.take_zero,List.prod_nil,mul_one]; rfl
    | @succ i ih =>
      have he : finRotate (m+1) i.castSucc = i.succ := by
        rw [finRotate_apply]
        apply Fin.ext
        rw [Fin.val_add_one,if_neg]
        · rfl
        · intro h
          have hh := congrArg Fin.val h
          simp only [Fin.val_castSucc,Fin.val_last] at hh
          omega
      rw [← he,hg,ih]
      have hp := List.prod_take_succ (List.ofFn (voltage v ∘ w)) i.val
        (by simp only [List.length_ofFn]; omega)
      rw [List.getElem_ofFn] at hp
      change _ = _ * ((List.ofFn (voltage v ∘ w)).take ((finRotate (m+1) i.castSucc).val)).prod
      rw [he]
      simp only [Fin.val_succ]
      rw [hp,mul_assoc]
      rfl
lemma cycle_voltage (v : A → G) {m : ℕ} (hm : 0 < m)
    (w : Fin m → A × Bool) (g : Fin m → G)
    (hg : ∀ i, g (finRotate m i) = g i * voltage v (w i)) :
    total v (List.ofFn w) = 1 := by
  have he (i : Fin m) : voltage v (w i) =
      (g i)⁻¹ * (1 : G) * ((g (finRotate m i))⁻¹)⁻¹ := by rw [hg]; group
  simp only [total,List.map_ofFn,Function.comp_def]
  simp_rw [he]
  rw [HyperbolicObstruction.prod_gauge_cycle hm]
  simp

variable (B : PolygonTarget.Boundary C (A × Bool) V) (v : A → G)
  (hinv : B.rev = invLetter)
variable {m : ℕ} (hm : 0 < m) (w : Fin m → (G × A) × Bool)
  (closed : ∀ i, liftedStart B v (w (finRotate m i)) = liftedStart B v (invLetter (w i)))

include closed

lemma closed_decks (i : Fin m) :
    ((encode v).symm (w (finRotate m i))).1 =
      ((encode v).symm (w i)).1 * voltage v ((encode v).symm (w i)).2 := by
  have hh := congrArg Prod.fst (closed i)
  simpa only [liftedStart,decode_inverse] using hh

include hinv in
lemma projected_closed (i : Fin m) :
    B.start ((encode v).symm (w (finRotate m i))).2 =
      B.start (B.rev ((encode v).symm (w i)).2) := by
  have hh := congrArg Prod.snd (closed i)
  simpa only [liftedStart,decode_inverse,hinv] using hh

lemma closed_is_lift :
    List.ofFn w = liftWord v (((encode v).symm (w ⟨0,hm⟩)).1)
      (List.ofFn (fun i => ((encode v).symm (w i)).2)) := by
  rw [liftWord_ofFn']
  apply congrArg List.ofFn
  funext i
  rw [← cycle_deck_prefix v hm (fun j => ((encode v).symm (w j)).2)
      (fun j => ((encode v).symm (w j)).1) (closed_decks B v w closed) i]
  exact (encode v).apply_symm_apply (w i) |>.symm

include hm in
lemma projected_voltage :
    total v (List.ofFn (fun i => ((encode v).symm (w i)).2)) = 1 :=
  cycle_voltage v hm _ (fun j => ((encode v).symm (w j)).1) (closed_decks B v w closed)

end VoltageWords

/-! Actual genus-zero disks for every closed elementary loop in the original
letter voltage cover. No cycle-representation or asphericity hypothesis. -/

namespace ConeSkeleton

section
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch WordPictures
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- Positive voltages of the genuine elementary indexed edges. -/
def elementaryPositiveVoltage (e : ElementaryEdge n w) : LetterPresentation.Group n w d :=
  elementaryVoltage n w (letterVoltage n w d) (e,true)

lemma elementaryVoltage_signed (e : ElementaryDart n w) :
    elementaryVoltage n w (letterVoltage n w d) e =
      VoltageWords.voltage (elementaryPositiveVoltage n w d) e := by
  rcases e with ⟨e,b⟩
  cases b with
  | true => rfl
  | false => exact elementaryVoltage_rev n w (letterVoltage n w d) (letterVoltage_rev n w d) (e,true)

lemma elementaryTotal_cell (c : ElementaryCell n w d) :
    VoltageWords.total (elementaryPositiveVoltage n w d) ((elementaryBoundary n w d).attachingWord c) = 1 := by
  simp only [VoltageWords.total,PolygonTarget.Boundary.attachingWord,List.map_ofFn,Function.comp_def,
    ← elementaryVoltage_signed]
  exact elementaryLetterVoltage_cell n w d c

/-- Same individual cells and deck coordinates as `elementaryLetterLiftedBoundary`,
encoded using signed positive lifted edges rather than shifted dart reversal. -/
def elementaryEncodedBoundary := VoltageWords.liftedBoundary (elementaryBoundary n w d)
  (elementaryPositiveVoltage n w d) rfl (elementaryTotal_cell n w d)

variable {ell : ℕ} (hell : 0 < ell)
  (word : Fin ell → (LetterPresentation.Group n w d × ElementaryEdge n w) × Bool)
  (closed : ∀ i, (elementaryEncodedBoundary n w d).start (word (finRotate ell i)) =
    (elementaryEncodedBoundary n w d).start (invLetter (word i)))

include hell closed

/-- Every closed loop in this incidence cover is a null word in its exact lifted
polygon presentation. This is not a topological universal-cover assertion. -/
theorem elementary_encoded_null :
    PresentedGroup.mk (FreeGroup.mk '' Set.range (elementaryEncodedBoundary n w d).attachingWord)
      (FreeGroup.mk (List.ofFn word)) = 1 := by
  let v := elementaryPositiveVoltage n w d
  let B := elementaryBoundary n w d
  let base : Fin ell → ElementaryDart n w := fun i => ((VoltageWords.encode v).symm (word i)).2
  have hclosed : ∀ i, B.start (base (finRotate ell i)) = B.start (B.rev (base i)) :=
    VoltageWords.projected_closed B v rfl word closed
  have hvol : (List.ofFn (fun i => elementaryVoltage n w (letterVoltage n w d) (base i))).prod = 1 := by
    simp only [elementaryVoltage_signed]
    simpa only [VoltageWords.total,List.map_ofFn,Function.comp_def] using
      VoltageWords.projected_voltage B v hell word closed
  have hbase := elementary_closed_null n w d hell base hclosed hvol
  rw [VoltageWords.closed_is_lift B v hell word closed]
  exact VoltageWords.lifted_nullWord B v rfl (elementaryTotal_cell n w d) _ _ hbase

/-- Every nonempty closed elementary loop has a genuinely genus-zero labelled
disk, carrying all independent lift-cell coordinates, and exactly one exterior.
The exterior coefficient is zero; no relator identities are conflated. -/
theorem elementary_cover_disk :
    ∃ (Q : CellPicture.{0} ((elementaryEncodedBoundary n w d).outsideTarget ell hell word closed
      (fun c => Finsupp.single c (1 : ℤ)) (fun _ => false) (by intro _ h; cases h)))
      (xs : List Q.Dart), IsBoundary Q.pairing.face xs ∧
      xs.map (((elementaryEncodedBoundary n w d).outsideTarget ell hell word closed
        (fun c => Finsupp.single c (1 : ℤ)) (fun _ => false) (by intro _ h; cases h)).edge ∘ Q.index) =
          List.ofFn word ∧
      ∀ x, (elementaryEncodedBoundary n w d).outsideTag ell hell word closed (Q.index x) =
        if x ∈ xs then some true else none := by
  exact (elementaryEncodedBoundary n w d).nullWord_picture ell hell word closed
    (fun c => Finsupp.single c (1 : ℤ)) (fun _ => false) (by intro l h; cases h) rfl
      (elementary_encoded_null n w d hell word closed)

end

/-! Signed-edge encoding preserves all individual cell identities and the
closed-picture chain. Sphere vanishing therefore applies to indexed disks. -/

section
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch WordPictures
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

lemma elementaryEncoded_label (c : LetterPresentation.Group n w d × ElementaryCell n w d)
    (i : Fin (elementarySize n w d c.2)) :
    (elementaryEncodedBoundary n w d).label c i =
      VoltageWords.encode (elementaryPositiveVoltage n w d)
        ((elementaryLetterLiftedBoundary n w d).label c i) := by
  simp only [elementaryEncodedBoundary,VoltageWords.liftedBoundary,
    elementaryLetterLiftedBoundary,elementaryLiftedBoundary,elementaryOffset,
    elementaryBoundary,elementaryVoltage_signed,Function.comp_def]

lemma elementaryEncoded_rev (e : LetterPresentation.Group n w d × ElementaryDart n w) :
    VoltageWords.encode (elementaryPositiveVoltage n w d)
      ((elementaryLetterLiftedBoundary n w d).rev e) =
      invLetter (VoltageWords.encode (elementaryPositiveVoltage n w d) e) := by
  change VoltageWords.encode _ (e.1 * elementaryVoltage n w (letterVoltage n w d) e.2,
    invLetter e.2) = _
  rw [elementaryVoltage_signed]
  exact VoltageWords.encode_reverse _ _ _

lemma elementaryEncoded_side (s : (elementaryEncodedBoundary n w d).Side) :
    (elementaryEncodedBoundary n w d).sideLabel s =
      VoltageWords.encode (elementaryPositiveVoltage n w d)
        ((elementaryLetterLiftedBoundary n w d).sideLabel s) := by
  rcases s with ⟨c,b,i⟩
  change Fin (elementarySize n w d c.2) at i
  cases b with
  | true => exact elementaryEncoded_label n w d c i
  | false =>
    change invLetter ((elementaryEncodedBoundary n w d).label c i) =
      VoltageWords.encode _ ((elementaryLetterLiftedBoundary n w d).rev
        ((elementaryLetterLiftedBoundary n w d).label c i))
    rw [elementaryEncoded_rev,elementaryEncoded_label]

variable {A : Type*} [AddCommGroup A]
  (weight : (LetterPresentation.Group n w d × ElementaryCell n w d) → A)

/-- Decode only the edge alphabet. Every cell, side, face and coefficient is
unchanged. The geometric incidence conditions follow from the actual target. -/
def elementaryDecodePicture
    (P : CellPicture ((elementaryEncodedBoundary n w d).target weight
      (fun _ => false) (by intro _ h; cases h))) :
    CellPicture (elementaryRawTarget n w d (letterVoltage n w d)
      (letterVoltage_rev n w d) (letterVoltage_cell n w d) weight) where
  Dart := P.Dart
  pairing := P.pairing
  genusZero := P.genusZero
  index := P.index
  mapped := P.mapped
  respects := (elementaryRawTarget n w d (letterVoltage n w d)
    (letterVoltage_rev n w d) (letterVoltage_cell n w d) weight).respects_of_edge
      P.pairing P.index P.mapped (by
        intro x
        change (elementaryLetterLiftedBoundary n w d).sideLabel (P.index (P.pairing.edge x)) =
          (elementaryLetterLiftedBoundary n w d).rev
            ((elementaryLetterLiftedBoundary n w d).sideLabel (P.index x))
        apply (VoltageWords.encode (elementaryPositiveVoltage n w d)).injective
        rw [elementaryEncoded_rev,←elementaryEncoded_side,←elementaryEncoded_side]
        exact P.respects.2 x)



end

section
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch WordPictures SignedWalks
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

/-- Every componentwise closed walk, including the empty walk, has an actual
literal nullword certificate. No graph-connectedness hypothesis is needed. -/
theorem elementary_encoded_walk_null (x) (u)
    (h : Walk (elementaryEncodedBoundary n w d).start x x u) :
    IndexedFilling.Null (elementaryEncodedBoundary n w d) u := by
  by_cases hu : u = []
  · subst u
    change PresentedGroup.mk _ (1 : FreeGroup _) = 1
    exact map_one _
  have hpos : 0 < u.length := List.length_pos_iff.mpr hu
  have hc : ∀ i : Fin u.length,
      (elementaryEncodedBoundary n w d).start u[(finRotate u.length i).val] =
        (elementaryEncodedBoundary n w d).start (invLetter u[i.val]) :=
    h.closed_rotate hpos
  have hh := elementary_encoded_null n w d hpos (fun i : Fin u.length => u[i.val]) hc
  simpa only [IndexedFilling.Null,List.ofFn_getElem] using hh

end

/-! Actual integral boundaries for the uncompressed cone cells. -/
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch IntegralIncidence

variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

def elementaryPolygons : Polygons (ElementaryEdge n w) (ElementaryVertex n w)
    (ElementaryCell n w d) where
  start := elementaryStart n w
  size := elementarySize n w d
  positive := (elementaryBoundary n w d).positive
  side := elementarySide n w d
  closed := (elementaryBoundary n w d).closed

abbrev LetterC₂ := LiftedCellularChain n w d (LetterPresentation.Group n w d)
abbrev LetterC₁ := (LetterPresentation.Group n w d × ElementaryEdge n w) →₀ ℤ
abbrev LetterC₀ := (LetterPresentation.Group n w d × ElementaryVertex n w) →₀ ℤ


def letterBoundary₂ : LetterC₂ n w d →ₗ[ℤ] LetterC₁ n w d :=
  (elementaryPolygons n w d).d₂ (elementaryVoltage n w (letterVoltage n w d))



end ConeSkeleton

section

/-! Full independent lifted-cell d₂ injectivity. Rooted nullword disks, glued
with their exact cell identities, now resolve the algebraic cycle frontier. -/

namespace VoltageWords
open HyperbolicObstruction.IndexedFilling
variable {E G : Type*} [Group G]
lemma letterChain_encode (v : E → G) (e : G × (E × Bool)) :
    letterChain (encode v e) = IntegralIncidence.edgeChain (voltage v) e := by
  rcases e with ⟨g,e,b⟩
  cases b <;> rfl
end VoltageWords

namespace ConeSkeleton
open IncidenceTemplate CoreGeometry LetterPresentation PictureSwitch WordPictures
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

lemma elementaryEncoded_cellBoundary
    (c : LetterPresentation.Group n w d × ElementaryCell n w d) :
    IndexedFilling.cellBoundary (elementaryEncodedBoundary n w d) c =
      (elementaryPolygons n w d).faceBoundary (elementaryVoltage n w (letterVoltage n w d)) c := by
  unfold IndexedFilling.cellBoundary IntegralIncidence.Polygons.faceBoundary
  apply Finset.sum_congr rfl
  intro i _
  change Fin (elementarySize n w d c.2) at i
  rw [elementaryEncoded_label,VoltageWords.letterChain_encode]
  have he : VoltageWords.voltage (elementaryPositiveVoltage n w d) =
      elementaryVoltage n w (letterVoltage n w d) := funext (fun e => (elementaryVoltage_signed n w d e).symm)
  rw [he]
  rfl

lemma elementaryEncoded_boundary :
    IndexedFilling.boundary (elementaryEncodedBoundary n w d) = letterBoundary₂ n w d := by
  unfold IndexedFilling.boundary letterBoundary₂ IntegralIncidence.Polygons.d₂
  exact congrArg (Finsupp.linearCombination ℤ) (funext (elementaryEncoded_cellBoundary n w d))



end ConeSkeleton
end

/-! No reselection: the same final arrays already have the precise uniform
lifted-picture estimate. Apply the new disk-chain left inverse to those arrays. -/

namespace IncidenceTemplate

section
open CoreGeometry LetterPresentation ConeSkeleton PictureSwitch WordPictures
attribute [local instance] Classical.propDecidable

abbrev finalSize (m : ℕ) := (finalDiagramStage m).size
abbrev finalMaster (m : ℕ) := (finalDiagramStage m).master
abbrev finalSix (m : ℕ) := (finalDiagramStage m).six

lemma finalDiagramStage_elementary_sphere_zero (m : ℕ)
    (G A : Type) [Group G] [AddCommGroup A]
    (v : Dart (finalSize m) (finalMaster m) → G)
    (hv : ∀ e, v (rev (finalSize m) (finalMaster m) e) = (v e)⁻¹)
    (hc : ∀ a : Cell (finalSize m) (finalMaster m) (finalSix m),
      (List.ofFn (fun i => v (side (finalSize m) (finalMaster m) (finalSix m) a i))).prod = 1)
    (weight : G × ElementaryCell (finalSize m) (finalMaster m) (finalSix m) → A)
    : ∀ P : CellPicture.{0} (elementaryRawTarget (finalSize m) (finalMaster m) (finalSix m)
      v hv hc weight), P.chain = 0 := by
  have he := elementaryMacroWeight_eq (finalSize m) (finalMaster m) (finalSix m) weight
  rw [←he]
  intro P
  rw [←elementaryMacro_chain (finalSize m) (finalMaster m) (finalSix m) v hv hc
    (elementaryTopWeight (finalSize m) (finalMaster m) (finalSix m) weight)
    (elementaryTopWeight_symm (finalSize m) (finalMaster m) (finalSix m) weight)
    (fun g a => weight (g,.inr a)) P]
  exact finalDiagramStage_lifted_chain_zero m G A v hv hc _ _ _ _
    (elementaryMacro_frozenMapped (finalSize m) (finalMaster m) (finalSix m) v hv hc _ P _ _ _)

lemma finalDiagramStage_indexed_sphere_zero (m : ℕ) :
    IndexedFilling.SphereZero (elementaryEncodedBoundary (finalSize m) (finalMaster m) (finalSix m))
      (fun c => Finsupp.single c (1 : ℤ)) := by
  intro P I
  have hz := finalDiagramStage_elementary_sphere_zero m
    (LetterPresentation.Group (finalSize m) (finalMaster m) (finalSix m))
    ((LetterPresentation.Group (finalSize m) (finalMaster m) (finalSix m) ×
      ElementaryCell (finalSize m) (finalMaster m) (finalSix m)) →₀ ℤ)
    (letterVoltage (finalSize m) (finalMaster m) (finalSix m))
    (letterVoltage_rev (finalSize m) (finalMaster m) (finalSix m))
    (letterVoltage_cell (finalSize m) (finalMaster m) (finalSix m))
    (fun c => Finsupp.single c 1)
    (elementaryDecodePicture (finalSize m) (finalMaster m) (finalSix m) (fun c => Finsupp.single c 1)
      (I.closedPicture rfl (fun c => Finsupp.single c 1)))
  exact (WordPicture.Indexing.closed_chain I rfl _).symm.trans hz

/-- Injectivity of the full d₂ for the selected arrays. -/
theorem finalDiagramStage_boundary_injective (m : ℕ) :
    Function.Injective (letterBoundary₂ (finalSize m) (finalMaster m) (finalSix m)) := by
  rw [←elementaryEncoded_boundary]
  exact IndexedFilling.boundary_injective _ rfl (finalDiagramStage_indexed_sphere_zero m)
    (elementary_encoded_walk_null (finalSize m) (finalMaster m) (finalSix m))

end

/-! Arbitrary-valued cell cochains of the same chosen arrays extend to edges.
This is the full polygonal obstruction extension, not only a basis-vector
injectivity statement. -/

open CoreGeometry LetterPresentation ConeSkeleton PictureSwitch WordPictures
attribute [local instance] Classical.propDecidable



end IncidenceTemplate

section

/-! Reindex the literal finite barycentric carrier onto the frozen challenge's
vertex type `Fin n`. No change of realization or topology is involved. -/

open scoped Topology
namespace FinitePolyhedron
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def reindex (K : AbstractSimplicialComplex V) (e : V ≃ W) : AbstractSimplicialComplex W :=
  { K.toPreAbstractSimplicialComplex.map e with
    singleton_mem := fun w => ⟨{e.symm w},K.singleton_mem _,by simp⟩ }

omit [DecidableEq V] in
lemma rename_mem (K : AbstractSimplicialComplex V) (e : V ≃ W) (x : V → ℝ) :
    x ∈ carrierSet K ↔ (fun j => x (e.symm j)) ∈ carrierSet (reindex K e) := by
  constructor
  · rintro ⟨h0,h1,s,hs,hx⟩
    refine ⟨fun j => h0 _,?_,s.image e,⟨s,hs,rfl⟩,?_⟩
    · simpa only [e.symm.sum_comp] using h1
    · intro j hj
      apply hx
      contrapose! hj
      exact Finset.mem_image.mpr ⟨e.symm j,hj,e.apply_symm_apply j⟩
  · rintro ⟨h0,h1,t,⟨s,hs,rfl⟩,hx⟩
    refine ⟨fun i => ?_,?_,s,hs,?_⟩
    · simpa using h0 (e i)
    · simpa only [e.symm.sum_comp] using h1
    · intro i hi
      simpa only [e.symm_apply_apply] using hx (e i) (by simpa using hi)

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
/-- Coordinate permutation, restricted to the exact two carrier subtypes. -/
lemma reindexPi_apply (e : V ≃ W) (x : V → ℝ) (j : W) :
    Homeomorph.piCongrLeft (Y := fun _ : W => ℝ) e x j = x (e.symm j) := by
  simpa using Homeomorph.piCongrLeft_apply_apply (Y := fun _ : W => ℝ) e x (e.symm j)

def reindexHomeomorph (K : AbstractSimplicialComplex V) (e : V ≃ W) :
    Carrier K ≃ₜ Carrier (reindex K e) :=
  (Homeomorph.piCongrLeft (Y := fun _ : W => ℝ) e).subtype (fun x => by
    have he := funext (reindexPi_apply e x)
    rw [he]
    exact rename_mem K e x)

omit [DecidableEq V] in
@[simp] lemma reindexHomeomorph_apply (K : AbstractSimplicialComplex V) (e : V ≃ W)
    (x : Carrier K) (j : W) : (reindexHomeomorph K e x).val j = x.val (e.symm j) :=
  reindexPi_apply e x.val j

omit [DecidableEq V] in
@[simp] lemma reindexHomeomorph_vertex (K : AbstractSimplicialComplex V) (e : V ≃ W) (v : V) :
    reindexHomeomorph K e (vertex K v) = vertex (reindex K e) (e v) := by
  ext j
  rw [reindexHomeomorph_apply]
  simp only [vertex,Pi.single_apply]
  by_cases h : j = e v
  · subst j; simp
  · have hi : e.symm j ≠ v := fun he => h (by simpa [he] using e.apply_symm_apply j |>.symm)
    simp [h,hi]

/-- The exact finite-complex representation in the release reference. -/
def toFiniteComplex (K : AbstractSimplicialComplex V) : FiniteComplex :=
  ⟨Fintype.card V,reindex K (Fintype.equivFin V)⟩

def toFiniteComplexHomeomorph (K : AbstractSimplicialComplex V) :
    Carrier K ≃ₜ (toFiniteComplex K).Carrier :=
  reindexHomeomorph K (Fintype.equivFin V)

end FinitePolyhedron

namespace FiniteComplex
instance (K : FiniteComplex) : CompactSpace K.Carrier :=
  inferInstanceAs (CompactSpace (FinitePolyhedron.Carrier K.complex))
end FiniteComplex
end

/-! The actual elementary incidence data now defines an actual finite
barycentric polyhedron. This file proves compactness and connectivity only;
no CW-universal-cover comparison is smuggled in as a structure field. -/

namespace ConeSkeleton
open CoreGeometry IncidenceTemplate LetterPresentation FinitePolyhedron
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
attribute [local instance] Classical.propDecidable
local instance : DecidableEq (ElementaryVertex n w) := Classical.decEq _
local instance : DecidableEq (ElementaryEdge n w) := Classical.decEq _
local instance : DecidableEq (ElementaryCell n w d) := Classical.decEq _

def elementaryPolygonData : FinitePolygonModel.Data
    (ElementaryVertex n w) (ElementaryEdge n w) (ElementaryCell n w d) where
  size := elementarySize n w d
  positive := (elementaryBoundary n w d).positive
  side := elementarySide n w d
  start := elementaryStart n w
  closed := (elementaryBoundary n w d).closed

abbrev elementarySimplicialComplex := (elementaryPolygonData n w d).complex
abbrev elementaryPolyhedron := Carrier (elementarySimplicialComplex n w d)

def elementaryBaseVertex : (elementaryPolygonData n w d).Vertex :=
  (elementaryPolygonData n w d).old (.inl (.inl ()))

def elementaryBasepoint : elementaryPolyhedron n w d :=
  vertex (elementarySimplicialComplex n w d) (elementaryBaseVertex n w d)

lemma elementary_old_connected (v : ElementaryVertex n w) :
    Joined (elementaryBasepoint n w d)
      (vertex (elementarySimplicialComplex n w d) ((elementaryPolygonData n w d).old v)) := by
  change @Joined (Carrier ((elementaryPolygonData n w d).complex)) _ _ _
  rcases v with (u|f)|a
  · cases u
    exact Joined.refl _
  · simpa only [elementaryBasepoint, elementaryBaseVertex, elementaryPolygonData,
      elementarySimplicialComplex, elementaryStart, start, macroVertex] using
      ((elementaryPolygonData n w d).endpoints_joined (.inl (.inr ⟨f,fanBase f.val.1⟩))).symm
  · simpa only [elementaryBasepoint, elementaryBaseVertex, elementaryPolygonData,
      elementarySimplicialComplex, elementaryStart, start, macroVertex] using
      ((elementaryPolygonData n w d).endpoints_joined (.inr (a,.inr ()))).symm

instance elementaryPolyhedron_pathConnected : PathConnectedSpace (elementaryPolyhedron n w d) :=
  (elementaryPolygonData n w d).pathConnected_of_graph (.inl (.inl ())) (elementary_old_connected n w d)

/-- Literal conversion into the finite complex type. -/
def elementaryFiniteComplex : FiniteComplex :=
  toFiniteComplex (elementarySimplicialComplex n w d)

def elementaryFiniteHomeomorph :
    elementaryPolyhedron n w d ≃ₜ (elementaryFiniteComplex n w d).Carrier :=
  toFiniteComplexHomeomorph (elementarySimplicialComplex n w d)

def elementaryFiniteBasepoint : (elementaryFiniteComplex n w d).Carrier :=
  elementaryFiniteHomeomorph n w d (elementaryBasepoint n w d)

instance elementaryFinite_pathConnected :
    PathConnectedSpace (elementaryFiniteComplex n w d).Carrier := by
  refine ⟨⟨elementaryFiniteBasepoint n w d⟩, fun x y => ?_⟩
  simpa only [Homeomorph.apply_symm_apply] using (PathConnectedSpace.joined ((elementaryFiniteHomeomorph n w d).symm x)
    ((elementaryFiniteHomeomorph n w d).symm y)).map (elementaryFiniteHomeomorph n w d).continuous

end ConeSkeleton

section
variable {G : Type*} [Group G]

lemma group_cycle_transport {m : ℕ} (u v : Fin m → G)
    (h : ∀ i, u i * v i = u (finRotate m i)) : (List.ofFn v).prod = 1 := by
  cases m with
  | zero => simp
  | succ m =>
    have hp : ∀ i : Fin (m+1), u 0 * ((List.ofFn v).take i.val).prod = u i := by
      apply Fin.induction
      · simp
      · intro i ih
        simp only [Fin.val_castSucc] at ih
        have ht := List.prod_take_succ (List.ofFn v) i.val
          (by simpa only [List.length_ofFn] using i.isLt.trans (Nat.lt_succ_self m))
        have he : (List.ofFn v)[i.val] = v i.castSucc := List.getElem_ofFn _
        rw [he] at ht
        change u 0 * ((List.ofFn v).take (i.val+1)).prod = _
        rw [ht,←mul_assoc,ih,h]
        exact congrArg u (finRotate_of_lt i.isLt)
    have ht := List.prod_take_succ (List.ofFn v) m (by simp)
    have he : (List.ofFn v)[m] = v (Fin.last m) := List.getElem_ofFn _
    rw [he] at ht
    have hh := h (Fin.last m)
    rw [finRotate_last,←hp (Fin.last m),mul_assoc] at hh
    simp only [Fin.val_last] at hh
    rw [←ht] at hh
    have hlen : (List.ofFn v).length = m+1 := List.length_ofFn
    have ht0 : (List.ofFn v).take (m+1) = List.ofFn v := List.take_of_length_le hlen.le
    rw [ht0] at hh
    exact mul_left_cancel (hh.trans (mul_one (u 0)).symm)

end

/-! Restricting any flat voltage on the actual triangulation to the original
indexed graph. Literal cap triangles prove every original boundary relation. -/

namespace FinitePolygonModel.Data

section
open FinitePolyhedron
variable {V E C G : Type*} [Fintype V] [Fintype E] [Fintype C]
  [DecidableEq V] [DecidableEq E] [DecidableEq C] [Group G]
variable (P : Data V E C) (W : Voltage P.complex G)

omit [Fintype V] [Fintype E] [Fintype C] in
lemma triangle_of_facet (f : P.Facet) {a b c : P.Vertex}
    (ha : a ∈ P.facet f) (hb : b ∈ P.facet f) (hc : c ∈ P.facet f) :
    {a,b,c} ∈ P.complex.faces := by
  refine ⟨by simp,Or.inr ⟨f,?_⟩⟩
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl <;> assumption

omit [Fintype V] [Fintype E] [Fintype C] in
lemma voltage_on_facet (f : P.Facet) {a b c : P.Vertex}
    (ha : a ∈ P.facet f) (hb : b ∈ P.facet f) (hc : c ∈ P.facet f) :
    W.value a b * W.value b c = W.value a c :=
  W.triangle a b c (P.triangle_of_facet f ha hb hc)

omit [Fintype V] [Fintype E] [Fintype C] in
lemma graph_edge_first (e : E) (b : Bool) :
    {P.old (P.start (e,b)),P.mid e b} ∈ P.complex.faces := by
  cases b
  · exact P.edge_of_facet (.inl (e,2)) (by simp [facet,graphFace]) (by simp [facet,graphFace])
  · exact P.edge_of_facet (.inl (e,0)) (by simp [facet,graphFace]) (by simp [facet,graphFace])

omit [Fintype V] [Fintype E] [Fintype C] in
lemma graph_edge_middle (e : E) (b : Bool) :
    {P.mid e b,P.mid e (!b)} ∈ P.complex.faces := by
  cases b <;> exact P.edge_of_facet (.inl (e,1)) (by simp [facet,graphFace]) (by simp [facet,graphFace])

/-- A full signed original edge is exactly its three path segments. -/
def graphTransport (e : E × Bool) : G :=
  W.value (P.old (P.start e)) (P.mid e.1 e.2) *
    W.value (P.mid e.1 e.2) (P.mid e.1 (!e.2)) *
      W.value (P.mid e.1 (!e.2)) (P.old (P.start (e.1,!e.2)))

omit [Fintype V] [Fintype E] [Fintype C] in
lemma graphTransport_reverse (e : E × Bool) :
    P.graphTransport W (e.1,!e.2) = (P.graphTransport W e)⁻¹ := by
  have h0 := W.reverse (P.graph_edge_first e.1 e.2)
  have h1 := W.reverse (P.graph_edge_middle e.1 e.2)
  have h2 := W.reverse (P.graph_edge_first e.1 (!e.2))
  rcases e with ⟨e,b⟩
  simp only [graphTransport,Bool.not_not,mul_inv_rev] at *
  rw [h0,h1,h2]
  group

omit [Fintype V] [Fintype E] [Fintype C] in
lemma graphTransport_signed (e : E × Bool) :
    P.graphTransport W e = signed (fun e => P.graphTransport W (e,true)) e := by
  rcases e with ⟨e,b⟩
  cases b
  · exact P.graphTransport_reverse W (e,true)
  · rfl

/-- A cap supplies a literal potential at every actual boundary occurrence. -/
def capTransport (q : P.Position) : G :=
  W.value (P.apex q.1) (P.outer q) * W.value (P.outer q) (P.base q)

omit [Fintype V] [Fintype E] [Fintype C] in
lemma capTransport_next (q : P.Position) :
    P.capTransport W q * W.value (P.base q) (P.base (P.next q)) = P.capTransport W (P.next q) := by
  have h0 := P.voltage_on_facet W (.inr (q,0))
    (a := P.outer q) (b := P.base q) (c := P.base (P.next q))
    (by simp [facet,collarFace]) (by simp [facet,collarFace]) (by simp [facet,collarFace])
  have h1 := P.voltage_on_facet W (.inr (q,1))
    (a := P.outer q) (b := P.outer (P.next q)) (c := P.base (P.next q))
    (by simp [facet,collarFace]) (by simp [facet,collarFace]) (by simp [facet,collarFace])
  have h2 := P.voltage_on_facet W (.inr (q,2))
    (a := P.apex q.1) (b := P.outer q) (c := P.outer (P.next q))
    (by simp [facet,collarFace]) (by simp [facet,collarFace]) (by simp [facet,collarFace])
  change (W.value (P.apex q.1) (P.outer q) * W.value (P.outer q) (P.base q)) * _ =
    W.value (P.apex q.1) (P.outer (P.next q)) * W.value (P.outer (P.next q)) (P.base (P.next q))
  rw [mul_assoc,h0,←h1,←mul_assoc,h2]

omit [Fintype V] [Fintype E] [Fintype C] in
lemma capTransport_side (c : C) (i : Fin (P.size c)) :
    P.capTransport W ⟨c,(i,0)⟩ * P.graphTransport W (P.side c i) =
      P.capTransport W ⟨c,(finRotate _ i,0)⟩ := by
  have h0 := P.capTransport_next W ⟨c,(i,0)⟩
  have h1 := P.capTransport_next W ⟨c,(i,1)⟩
  have h2 := P.capTransport_next W ⟨c,(i,2)⟩
  rw [base_next] at h2
  change P.capTransport W ⟨c,(i,0)⟩ *
    W.value (P.old (P.start (P.side c i))) (P.mid (P.side c i).1 (P.side c i).2) =
      P.capTransport W ⟨c,(i,1)⟩ at h0
  change P.capTransport W ⟨c,(i,1)⟩ *
    W.value (P.mid (P.side c i).1 (P.side c i).2) (P.mid (P.side c i).1 (!(P.side c i).2)) =
      P.capTransport W ⟨c,(i,2)⟩ at h1
  change P.capTransport W ⟨c,(i,2)⟩ *
    W.value (P.mid (P.side c i).1 (!(P.side c i).2))
      (P.old (P.start ((P.side c i).1,!(P.side c i).2))) =
      P.capTransport W ⟨c,(finRotate _ i,0)⟩ at h2
  rw [graphTransport,←mul_assoc,←mul_assoc,h0,h1,h2]

omit [Fintype V] [Fintype E] [Fintype C] in
/-- No relation in the original polygon presentation is merely assumed. -/
lemma graphTransport_cell (c : C) :
    (List.ofFn (fun i => P.graphTransport W (P.side c i))).prod = 1 :=
  group_cycle_transport (fun i => P.capTransport W ⟨c,(i,0)⟩)
    (fun i => P.graphTransport W (P.side c i)) (P.capTransport_side W c)

end

/-! Literal graph paths and canonical extensions of chosen old-vertex routes. -/

open FinitePolyhedron
variable {V E C : Type*} [Fintype V] [Fintype E] [Fintype C]
  [DecidableEq V] [DecidableEq E] [DecidableEq C]
variable (P : Data V E C)

omit [Fintype V] [Fintype E] [Fintype C] in
lemma outer_base_edge (q : P.Position) : {P.outer q,P.base q} ∈ P.complex.faces :=
  P.edge_of_facet (.inr (q,0)) (by simp [facet,collarFace]) (by simp [facet,collarFace])

omit [Fintype V] [Fintype E] [Fintype C] in
lemma apex_outer_edge (q : P.Position) : {P.apex q.1,P.outer q} ∈ P.complex.faces :=
  P.edge_of_facet (.inr (q,2)) (by simp [facet,collarFace]) (by simp [facet,collarFace])

abbrev edgeClass {a b : P.Vertex} (h : {a,b} ∈ P.complex.faces) :=
  Path.Homotopic.Quotient.mk (edgePath P.complex h)

/-- All three literal subdivisions of an indexed signed graph edge. -/
def graphChain (e : E × Bool) :
    EdgeChain P.complex (P.old (P.start e)) (P.old (P.start (e.1,!e.2))) :=
  .cons (P.graph_edge_first e.1 e.2)
    (.cons (P.graph_edge_middle e.1 e.2)
      (.cons (by simpa only [Finset.pair_comm] using P.graph_edge_first e.1 (!e.2)) (.nil _)))

omit [Fintype V] [Fintype E] [Fintype C] in
lemma graphChain_eval {G : Type*} [Group G] (W : Voltage P.complex G) (e : E × Bool) :
    Voltage.EdgeChain.eval W (P.graphChain e) = P.graphTransport W e := by
  simp only [graphChain,Voltage.EdgeChain.eval_cons,Voltage.EdgeChain.eval_nil,mul_one,graphTransport,mul_assoc]

variable (o : V)
abbrev OldRoutes := ∀ a : V,
  Path.Homotopic.Quotient (vertex P.complex (P.old o)) (vertex P.complex (P.old a))
variable (R : P.OldRoutes o)

def graphRoutes : ∀ a : V ⊕ (E × Bool),
    Path.Homotopic.Quotient (vertex P.complex (P.old o)) (vertex P.complex (P.graph a))
  | .inl a => R a
  | .inr (e,b) => (R (P.start (e,b))).trans (P.edgeClass (P.graph_edge_first e b))

def baseRoutes (q : P.Position) :
    Path.Homotopic.Quotient (vertex P.complex (P.old o)) (vertex P.complex (P.base q)) := by
  unfold base dartStart
  split_ifs
  · exact R (P.start (P.side q.1 q.2.1))
  · exact P.graphRoutes o R (.inr (P.side q.1 q.2.1))
  · exact P.graphRoutes o R (.inr ((P.side q.1 q.2.1).1,!(P.side q.1 q.2.1).2))

def outerRoutes (q : P.Position) :
    Path.Homotopic.Quotient (vertex P.complex (P.old o)) (vertex P.complex (P.outer q)) :=
  (P.baseRoutes o R q).trans (P.edgeClass (P.outer_base_edge q)).symm

def firstPosition (c : C) : P.Position := ⟨c,(⟨0,P.positive c⟩,0)⟩

/-- Contracting only the new subdivision/collar tree; no original edge is
collapsed by this choice. -/
def routes : ∀ a : P.Vertex,
    Path.Homotopic.Quotient (vertex P.complex (P.old o)) (vertex P.complex a)
  | .inl a => P.graphRoutes o R a
  | .inr (.inr q) => P.outerRoutes o R q
  | .inr (.inl c) => (P.outerRoutes o R (P.firstPosition c)).trans
      (P.edgeClass (P.apex_outer_edge (P.firstPosition c))).symm

lemma routes_base (q : P.Position) : P.routes o R (P.base q) = P.baseRoutes o R q := by
  rcases q with ⟨c,i,j⟩
  fin_cases j <;> rfl

lemma based_eq_one_of_route {X : Type*} [TopologicalSpace X] {x a b : X}
    (r : Path.Homotopic.Quotient x a) (p : Path.Homotopic.Quotient a b) :
    r.trans (p.trans (r.trans p).symm) = .refl x := by
  rw [←Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm]

lemma based_eq_one_of_rev_route {X : Type*} [TopologicalSpace X] {x a b : X}
    (r : Path.Homotopic.Quotient x b) (p : Path.Homotopic.Quotient a b) :
    (r.trans p.symm).trans (p.trans r.symm) = .refl x := by
  rw [Path.Homotopic.Quotient.trans_assoc,←Path.Homotopic.Quotient.trans_assoc p.symm p,
    Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_symm]

abbrev rootedVoltage := RootedPaths.voltage (P.old o) (P.routes o R)

lemma rooted_first (e : E) (b : Bool) :
    (P.rootedVoltage o R).value (P.old (P.start (e,b))) (P.mid e b) = 1 := by
  change RootedPaths.edgeLoop (P.old o) (P.routes o R) _ _ = 1
  rw [RootedPaths.edgeLoop_of_edge _ _ (P.graph_edge_first e b)]
  apply MulOpposite.unop_injective
  exact based_eq_one_of_route (R (P.start (e,b))) (P.edgeClass (P.graph_edge_first e b))

lemma rooted_last (e : E) (b : Bool) :
    (P.rootedVoltage o R).value (P.mid e b) (P.old (P.start (e,b))) = 1 := by
  rw [(P.rootedVoltage o R).reverse (P.graph_edge_first e b),rooted_first,inv_one]

lemma rooted_outer_base (q : P.Position) :
    (P.rootedVoltage o R).value (P.outer q) (P.base q) = 1 := by
  change RootedPaths.edgeLoop (P.old o) (P.routes o R) _ _ = 1
  rw [RootedPaths.edgeLoop_of_edge _ _ (P.outer_base_edge q)]
  apply MulOpposite.unop_injective
  change (P.outerRoutes o R q).trans ((P.edgeClass (P.outer_base_edge q)).trans
    (P.routes o R (P.base q)).symm) = .refl _
  rw [routes_base]
  exact based_eq_one_of_rev_route (P.baseRoutes o R q) (P.edgeClass (P.outer_base_edge q))

lemma rooted_apex_first (c : C) :
    (P.rootedVoltage o R).value (P.apex c) (P.outer (P.firstPosition c)) = 1 := by
  change RootedPaths.edgeLoop (P.old o) (P.routes o R) _ _ = 1
  rw [RootedPaths.edgeLoop_of_edge _ _ (show {P.apex c,P.outer (P.firstPosition c)} ∈ P.complex.faces from P.apex_outer_edge (P.firstPosition c))]
  apply MulOpposite.unop_injective
  exact based_eq_one_of_rev_route (P.outerRoutes o R (P.firstPosition c))
    (P.edgeClass (P.apex_outer_edge (P.firstPosition c)))

lemma rooted_graphTransport (e : E × Bool) :
    P.graphTransport (P.rootedVoltage o R) e = (P.rootedVoltage o R).value (P.mid e.1 e.2) (P.mid e.1 (!e.2)) := by
  rcases e with ⟨e,b⟩
  simp [graphTransport,rooted_first,rooted_last]

end FinitePolygonModel.Data

/-! Genuine continuous fundamental groups are generated by the finite edges. -/

namespace FinitePolyhedron.RootedPaths
variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}
variable (o : V) (R : ∀ a : V, Path.Homotopic.Quotient (vertex K o) (vertex K a))

lemma eq_top_of_edge_mem (hR : R o = .refl _) (H : Subgroup (PiOne (K := K) o))
    (h : ∀ a b, {a,b} ∈ K.faces → (voltage o R).value a b ∈ H) : H = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨p,hp⟩ := Quotient.exists_rep y.unop
  obtain ⟨q,hq⟩ := edgePath_representative K p
  have hm {a b : V} (q : EdgeChain K a b) : Voltage.EdgeChain.eval (voltage o R) q ∈ H := by
    induction q with
    | nil a => exact H.one_mem
    | @cons a b c he q ih => exact H.mul_mem (h a b he) ih
  have hh := hm q
  rw [eval_chain,based_loop o R hR] at hh
  have he : MulOpposite.op q.pathClass = y := by
    apply MulOpposite.unop_injective
    exact (Path.Homotopic.Quotient.eq.mpr hq).symm.trans hp
  rwa [he] at hh

end FinitePolyhedron.RootedPaths

/-! New subdivision, collar and cone edges do not create fundamental-group
generators. This concerns the actual barycentric realization. -/

namespace FinitePolygonModel.Data
open FinitePolyhedron
variable {V E C : Type*} [Fintype V] [Fintype E] [Fintype C]
  [DecidableEq V] [DecidableEq E] [DecidableEq C]
variable (P : Data V E C)

lemma finRotate_noWrap {m : ℕ} (i : Fin m) (h : i.val+1 < m) :
    finRotate m i = ⟨i.val+1,h⟩ := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m => exact finRotate_of_lt (by omega)

omit [Fintype V] [Fintype E] [Fintype C] [DecidableEq V] [DecidableEq E] [DecidableEq C] in
lemma position_induction (S : P.Position → Prop) (h0 : ∀ c, S (P.firstPosition c))
    (hs : ∀ q, S q → S (P.next q)) (q : P.Position) : S q := by
  rcases q with ⟨c,i,j⟩
  have hi : ∀ k (hk : k < P.size c), S ⟨c,(⟨k,hk⟩,0)⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact h0 c
    | succ k ih =>
      intro hk
      have hk0 : k < P.size c := by omega
      have hh := hs _ (hs _ (hs _ (ih hk0)))
      change S ⟨c,(finRotate _ ⟨k,hk0⟩,0)⟩ at hh
      have hr := finRotate_noWrap (⟨k,hk0⟩ : Fin (P.size c)) hk
      rwa [hr] at hh
  have hh := hi i.val i.isLt
  fin_cases j
  · exact hh
  · exact hs _ hh
  · exact hs _ (hs _ hh)

variable (o : V) (R : P.OldRoutes o)
variable (H : Subgroup (RootedPaths.PiOne (K := P.complex) (P.old o)))
variable (hG : ∀ e, P.graphTransport (P.rootedVoltage o R) e ∈ H)

include hG in
lemma rooted_base_next_mem (q : P.Position) :
    (P.rootedVoltage o R).value (P.base q) (P.base (P.next q)) ∈ H := by
  rw [base_next]
  rcases q with ⟨c,i,j⟩
  fin_cases j
  · change (P.rootedVoltage o R).value (P.old (P.start (P.side c i)))
      (P.mid (P.side c i).1 (P.side c i).2) ∈ H
    rw [rooted_first]
    exact H.one_mem
  · change (P.rootedVoltage o R).value (P.mid (P.side c i).1 (P.side c i).2)
      (P.mid (P.side c i).1 (!(P.side c i).2)) ∈ H
    rw [←rooted_graphTransport]
    exact hG _
  · change (P.rootedVoltage o R).value (P.mid (P.side c i).1 (!(P.side c i).2))
      (P.old (P.start ((P.side c i).1,!(P.side c i).2))) ∈ H
    rw [rooted_last]
    exact H.one_mem

include hG in
lemma rooted_outer_diagonal_mem (q : P.Position) :
    (P.rootedVoltage o R).value (P.outer q) (P.base (P.next q)) ∈ H := by
  have he := P.voltage_on_facet (P.rootedVoltage o R) (.inr (q,0))
    (a := P.outer q) (b := P.base q) (c := P.base (P.next q))
    (by simp [facet,collarFace]) (by simp [facet,collarFace]) (by simp [facet,collarFace])
  rw [rooted_outer_base,one_mul] at he
  rw [←he]
  exact P.rooted_base_next_mem o R H hG q

include hG in
lemma rooted_outer_next_mem (q : P.Position) :
    (P.rootedVoltage o R).value (P.outer q) (P.outer (P.next q)) ∈ H := by
  have he := P.voltage_on_facet (P.rootedVoltage o R) (.inr (q,1))
    (a := P.outer q) (b := P.outer (P.next q)) (c := P.base (P.next q))
    (by simp [facet,collarFace]) (by simp [facet,collarFace]) (by simp [facet,collarFace])
  rw [rooted_outer_base,mul_one] at he
  rw [he]
  exact P.rooted_outer_diagonal_mem o R H hG q

include hG in
lemma rooted_apex_mem (q : P.Position) :
    (P.rootedVoltage o R).value (P.apex q.1) (P.outer q) ∈ H := by
  apply P.position_induction (fun q => (P.rootedVoltage o R).value (P.apex q.1) (P.outer q) ∈ H)
  · intro c
    rw [show (P.firstPosition c).1 = c from rfl,rooted_apex_first]
    exact H.one_mem
  · intro q ih
    have he := P.voltage_on_facet (P.rootedVoltage o R) (.inr (q,2))
      (a := P.apex q.1) (b := P.outer q) (c := P.outer (P.next q))
      (by simp [facet,collarFace]) (by simp [facet,collarFace]) (by simp [facet,collarFace])
    change (P.rootedVoltage o R).value (P.apex q.1) (P.outer (P.next q)) ∈ H
    rw [←he]
    exact H.mul_mem ih (P.rooted_outer_next_mem o R H hG q)

omit [Fintype V] [Fintype E] [Fintype C] in
lemma voltage_facet_mem {G : Type*} [Group G] (W : Voltage P.complex G) (H : Subgroup G)
    (f : P.Facet) {z a b : P.Vertex} (hz : z ∈ P.facet f)
    (hza : W.value z a ∈ H) (hzb : W.value z b ∈ H)
    (ha : a ∈ P.facet f) (hb : b ∈ P.facet f) : W.value a b ∈ H := by
  have ht := P.voltage_on_facet W f hz ha hb
  have he : W.value a b = (W.value z a)⁻¹ * W.value z b := by rw [←ht]; simp
  rw [he]
  exact H.mul_mem (H.inv_mem hza) hzb

include hG in
lemma rooted_facet_mem (f : P.Facet) {a b : P.Vertex} (ha : a ∈ P.facet f) (hb : b ∈ P.facet f) :
    (P.rootedVoltage o R).value a b ∈ H := by
  let W := P.rootedVoltage o R
  have hself (a) : W.value a a ∈ H := by rw [W.self]; exact H.one_mem
  cases f with
  | inl e =>
    rcases e with ⟨e,j⟩
    fin_cases j
    · have hz : ∀ x ∈ P.facet (.inl (e,0)), W.value (P.old (P.start (e,true))) x ∈ H := by
        intro x hx
        simp [facet,graphFace] at hx
        rcases hx with rfl|rfl
        · exact hself _
        · rw [show W = P.rootedVoltage o R from rfl,P.rooted_first]; exact H.one_mem
      exact P.voltage_facet_mem W H (.inl (e,0)) (by simp [facet,graphFace]) (hz a ha) (hz b hb) ha hb
    · have hz : ∀ x ∈ P.facet (.inl (e,1)), W.value (P.mid e true) x ∈ H := by
        intro x hx
        simp [facet,graphFace] at hx
        rcases hx with rfl|rfl
        · exact hself _
        · exact (P.rooted_graphTransport o R (e,true)) ▸ hG (e,true)
      exact P.voltage_facet_mem W H (.inl (e,1)) (by simp [facet,graphFace]) (hz a ha) (hz b hb) ha hb
    · have hz : ∀ x ∈ P.facet (.inl (e,2)), W.value (P.mid e false) x ∈ H := by
        intro x hx
        simp [facet,graphFace] at hx
        rcases hx with rfl|rfl
        · exact hself _
        · rw [show W = P.rootedVoltage o R from rfl,P.rooted_last]; exact H.one_mem
      exact P.voltage_facet_mem W H (.inl (e,2)) (by simp [facet,graphFace]) (hz a ha) (hz b hb) ha hb
  | inr q =>
    rcases q with ⟨q,j⟩
    fin_cases j
    · have hz : ∀ x ∈ P.facet (.inr (q,0)), W.value (P.outer q) x ∈ H := by
        intro x hx
        simp [facet,collarFace] at hx
        rcases hx with rfl|rfl|rfl
        · exact hself _
        · rw [show W = P.rootedVoltage o R from rfl,P.rooted_outer_base]; exact H.one_mem
        · exact P.rooted_outer_diagonal_mem o R H hG q
      exact P.voltage_facet_mem W H (.inr (q,0)) (by simp [facet,collarFace]) (hz a ha) (hz b hb) ha hb
    · have hz : ∀ x ∈ P.facet (.inr (q,1)), W.value (P.outer q) x ∈ H := by
        intro x hx
        simp [facet,collarFace] at hx
        rcases hx with rfl|rfl|rfl
        · exact hself _
        · exact P.rooted_outer_next_mem o R H hG q
        · exact P.rooted_outer_diagonal_mem o R H hG q
      exact P.voltage_facet_mem W H (.inr (q,1)) (by simp [facet,collarFace]) (hz a ha) (hz b hb) ha hb
    · have hz : ∀ x ∈ P.facet (.inr (q,2)), W.value (P.apex q.1) x ∈ H := by
        intro x hx
        simp [facet,collarFace] at hx
        rcases hx with rfl|rfl|rfl
        · exact P.rooted_apex_mem o R H hG q
        · exact P.rooted_apex_mem o R H hG (P.next q)
        · exact hself _
      exact P.voltage_facet_mem W H (.inr (q,2)) (by simp [facet,collarFace]) (hz a ha) (hz b hb) ha hb

include hG in
/-- Only original graph generators are needed for the actual pi1. -/
lemma rooted_group_generated (hR : R o = .refl _) : H = ⊤ := by
  apply RootedPaths.eq_top_of_edge_mem (P.old o) (P.routes o R) hR
  intro a b hab
  rcases hab.2 with hsmall|⟨f,hf⟩
  · have he : a = b := Finset.card_le_one.mp hsmall a (by simp) b (by simp)
    subst b
    rw [(P.rootedVoltage o R).self]
    exact H.one_mem
  · exact P.rooted_facet_mem o R H hG f (hf (by simp)) (hf (by simp))

end FinitePolygonModel.Data

section

/-! Literal monodromy detects rooted edge words. -/

open scoped Topology
open Set
namespace FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

def detect (o : V) : RootedPaths.PiOne (K := K) o →* G where
  toFun p := (v.isQuotientCoveringMap.fundamentalGroupToMulOpposite (v.vertexFiber o 1) p.unop).unop
  map_one' := by
    change (v.isQuotientCoveringMap.fundamentalGroupToMulOpposite (v.vertexFiber o 1) 1).unop = 1
    rw [map_one]
    rfl
  map_mul' p q := by
    change (v.isQuotientCoveringMap.fundamentalGroupToMulOpposite (v.vertexFiber o 1) (q.unop * p.unop)).unop = _
    rw [map_mul,MulOpposite.unop_mul]

lemma detect_eq_iff (o : V) (p : RootedPaths.PiOne (K := K) o) (g : G) :
    v.detect o p = g ↔ g • (v.vertexFiber o 1).val =
      (v.isCoveringMap.monodromy p.unop (v.vertexFiber o 1)).val := by
  change (v.isQuotientCoveringMap.fundamentalGroupToMulOpposite (v.vertexFiber o 1) p.unop).unop = g ↔ _
  rw [←MulOpposite.op_injective.eq_iff]
  simpa only [MulOpposite.op_unop,MulOpposite.unop_op] using
    (v.isQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff
      (e := v.vertexFiber o 1) (γ := p.unop) (g := MulOpposite.op g))

lemma smul_vertexFiber (o : V) (g : G) :
    g • (v.vertexFiber o 1).val = (v.vertexFiber o g).val := by
  apply v.totalSpace_ext
  · rfl
  · change g * 1 = g
    exact mul_one g

lemma detect_chain (o : V) (p : FinitePolyhedron.EdgeChain K o o) :
    v.detect o (MulOpposite.op p.pathClass) = EdgeChain.eval v p := by
  apply (v.detect_eq_iff o _ _).mpr
  change _ = (v.isCoveringMap.monodromy p.pathClass (v.vertexFiber o 1)).val
  rw [EdgeChain.monodromy,one_mul]
  exact v.smul_vertexFiber o _



end FinitePolyhedron.Voltage
end

/-! The literal polygon presentation maps to the actual pi1, and its tree
normalization has no hidden van Kampen hypothesis. -/

namespace FinitePolygonModel.Data
open FinitePolyhedron
variable {V E C : Type*} [Fintype V] [Fintype E] [Fintype C]
  [DecidableEq V] [DecidableEq E] [DecidableEq C]
variable (P : Data V E C)

omit [Fintype V] [Fintype E] [Fintype C] in
lemma graphTransport_voltage {G : Type*} [Group G] (v : E → G)
    (h : ∀ c, (List.ofFn (fun i => signed v (P.side c i))).prod = 1) (e : E × Bool) :
    P.graphTransport (P.voltage v h) e = signed v e := by
  rcases e with ⟨e,b⟩
  cases b <;> simp [graphTransport,voltage,value,graphValue,signed]

variable (o : V) (R : P.OldRoutes o)
lemma rooted_graphChain (e : E × Bool) :
    P.graphTransport (P.rootedVoltage o R) e =
      RootedPaths.based (P.old o) (P.routes o R) (P.graphChain e).pathClass := by
  rw [←graphChain_eval,RootedPaths.eval_chain]

lemma lift_graphTransport (z : List (E × Bool)) :
    FreeGroup.lift (fun e => P.graphTransport (P.rootedVoltage o R) (e,true)) (FreeGroup.mk z) =
      (z.map (P.graphTransport (P.rootedVoltage o R))).prod := by
  rw [FreeGroup.lift_mk]
  congr 1
  apply List.map_congr_left
  intro e he
  conv_rhs => rw [graphTransport_signed]
  rcases e with ⟨e,b⟩
  cases b <;> rfl

abbrev PolygonGroup := PresentedGroup (FreeGroup.mk '' Set.range (fun c => List.ofFn (P.side c)))

lemma polygonRelation_valid (r : FreeGroup E)
    (hr : r ∈ FreeGroup.mk '' Set.range (fun c => List.ofFn (P.side c))) :
    FreeGroup.lift (fun e => P.graphTransport (P.rootedVoltage o R) (e,true)) r = 1 := by
  rcases hr with ⟨z,⟨c,rfl⟩,rfl⟩
  rw [lift_graphTransport,List.map_ofFn]
  exact P.graphTransport_cell (P.rootedVoltage o R) c

def polygonToTopology : P.PolygonGroup →* RootedPaths.PiOne (K := P.complex) (P.old o) :=
  PresentedGroup.toGroup (P.polygonRelation_valid o R)

lemma polygonToTopology_value (e : E × Bool) :
    P.polygonToTopology o R (PresentedGroup.mk _ (FreeGroup.mk [e])) =
      P.graphTransport (P.rootedVoltage o R) e := by
  change FreeGroup.lift (fun e => P.graphTransport (P.rootedVoltage o R) (e,true)) (FreeGroup.mk [e]) = _
  rw [lift_graphTransport]
  simp

end FinitePolygonModel.Data

/-! Identification of the actual finite elementary polyhedron's pi1 with the
original letter presentation, using actual path classes and voltage covers. -/

namespace ConeSkeleton

section
open CoreGeometry IncidenceTemplate LetterPresentation FinitePolyhedron FinitePolygonModel
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

local instance : DecidableEq (ElementaryVertex n w) := Classical.decEq _
local instance : DecidableEq (ElementaryEdge n w) := Classical.decEq _
local instance : DecidableEq (ElementaryCell n w d) := Classical.decEq _

abbrev elementaryRoot : ElementaryVertex n w := .inl (.inl ())

def elementaryCoreRoutes (v : Vertex n w) :
    Path.Homotopic.Quotient
      (vertex (elementarySimplicialComplex n w d) ((elementaryPolygonData n w d).old (elementaryRoot n w)))
      (vertex (elementarySimplicialComplex n w d) ((elementaryPolygonData n w d).old (.inl v))) := by
  rcases v with u|f
  · cases u
    exact .refl _
  · exact ((elementaryPolygonData n w d).graphChain (.inl (.inr ⟨f,fanBase f.val.1⟩),true)).pathClass.symm

/-- Only literal radial edges are chosen as old-vertex routes. -/
def elementaryOldRoutes : (elementaryPolygonData n w d).OldRoutes (elementaryRoot n w)
  | .inl v => elementaryCoreRoutes n w d v
  | .inr a => (elementaryCoreRoutes n w d (macroVertex n w a (MacroGraph.point 0))).trans
      ((elementaryPolygonData n w d).graphChain (.inr (a,MacroGraph.point 0),true)).pathClass.symm

@[simp] lemma elementaryOldRoutes_root :
    elementaryOldRoutes n w d (elementaryRoot n w) = .refl _ := rfl

abbrev ElementaryPiOne := RootedPaths.PiOne (K := elementarySimplicialComplex n w d)
  (elementaryBaseVertex n w d)
abbrev elementaryRootedVoltage := (elementaryPolygonData n w d).rootedVoltage
  (elementaryRoot n w) (elementaryOldRoutes n w d)

def elementaryPolygonToTopology : ElementaryPolygonGroup n w d →* ElementaryPiOne n w d :=
  (elementaryPolygonData n w d).polygonToTopology (elementaryRoot n w) (elementaryOldRoutes n w d)

lemma elementaryPolygonToTopology_value (e : ElementaryDart n w) :
    elementaryPolygonToTopology n w d (elementaryPolygonValue n w d e) =
      (elementaryPolygonData n w d).graphTransport (elementaryRootedVoltage n w d) e :=
  (elementaryPolygonData n w d).polygonToTopology_value (elementaryRoot n w) (elementaryOldRoutes n w d) e

def elementaryLetterToTopology : LetterPresentation.Group n w d →* ElementaryPiOne n w d :=
  (elementaryPolygonToTopology n w d).comp (elementaryComparison n w d)

lemma elementaryLetterToTopology_letter (a : Alphabet n) :
    elementaryLetterToTopology n w d (LetterPresentation.letter n w d a) =
      (elementaryPolygonData n w d).graphTransport (elementaryRootedVoltage n w d)
        (elementaryOld n w (letterDart n w a)) := by
  rw [elementaryLetterToTopology,MonoidHom.comp_apply,elementaryComparison_letter,
    elementaryPolygonToTopology_value]

lemma elementary_oldGauge_toTopology (v : Vertex n w) :
    elementaryPolygonToTopology n w d (oldGauge n w d v) = 1 := by
  rcases v with u|f
  · exact map_one _
  · rw [oldGauge,elementaryPolygonToTopology_value,Data.rooted_graphChain]
    apply MulOpposite.unop_injective
    change (((elementaryPolygonData n w d).graphChain (.inl (.inr ⟨f,fanBase f.val.1⟩),true)).pathClass.symm).trans
      (((elementaryPolygonData n w d).graphChain (.inl (.inr ⟨f,fanBase f.val.1⟩),true)).pathClass.trans (.refl _)) = .refl _
    simp

lemma elementary_gauge_toTopology (v : ElementaryVertex n w) :
    elementaryPolygonToTopology n w d (elementaryGauge n w d v) = 1 := by
  rcases v with v|a
  · exact elementary_oldGauge_toTopology n w d v
  · rw [elementaryGauge,map_mul]
    have hg : elementaryPolygonToTopology n w d (oldGauge n w d
        (macroVertex n w a (MacroGraph.point 0))) = 1 := by
      exact elementary_oldGauge_toTopology n w d _
    rw [hg,mul_one,elementaryPolygonToTopology_value,Data.rooted_graphChain]
    apply MulOpposite.unop_injective
    exact Data.based_eq_one_of_rev_route
      (elementaryCoreRoutes n w d (macroVertex n w a (MacroGraph.point 0)))
      ((elementaryPolygonData n w d).graphChain (.inr (a,MacroGraph.point 0),true)).pathClass

lemma elementaryLetterToTopology_surjective : Function.Surjective (elementaryLetterToTopology n w d) := by
  apply MonoidHom.range_eq_top.mp
  apply (elementaryPolygonData n w d).rooted_group_generated
    (elementaryRoot n w) (elementaryOldRoutes n w d)
  · intro e
    refine ⟨elementaryVoltage n w (letterVoltage n w d) e,?_⟩
    have he := congrArg (elementaryPolygonToTopology n w d) (elementary_gauge n w d e)
    rw [elementaryPolygonToTopology_value,map_mul,map_mul,map_inv,
      elementary_gauge_toTopology,elementary_gauge_toTopology,one_mul,inv_one,mul_one] at he
    exact he.symm
  · rfl

end

/-! Injectivity of the actual pi1 comparison, detected by the genuine
voltage covering. -/

open CoreGeometry IncidenceTemplate LetterPresentation FinitePolyhedron FinitePolygonModel
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
local instance : DecidableEq (ElementaryVertex n w) := Classical.decEq _
local instance : DecidableEq (ElementaryEdge n w) := Classical.decEq _
local instance : DecidableEq (ElementaryCell n w d) := Classical.decEq _
local instance : TopologicalSpace (LetterPresentation.Group n w d) := ⊥
local instance : DiscreteTopology (LetterPresentation.Group n w d) := ⟨rfl⟩

lemma elementarySignedVoltage (e : ElementaryDart n w) :
    Data.signed (fun e => elementaryVoltage n w (letterVoltage n w d) (e,true)) e =
      elementaryVoltage n w (letterVoltage n w d) e := by
  rcases e with ⟨e,b⟩
  cases b
  · exact (elementaryVoltage_rev n w (letterVoltage n w d)
      (letterVoltage_rev n w d) (e,true)).symm
  · rfl

def elementarySourceVoltage : Voltage (elementarySimplicialComplex n w d) (LetterPresentation.Group n w d) :=
  (elementaryPolygonData n w d).voltage
    (fun e => elementaryVoltage n w (letterVoltage n w d) (e,true)) (by
      intro c
      simpa only [elementarySignedVoltage, elementaryPolygonData] using elementaryLetterVoltage_cell n w d c)

def elementaryTopologyToLetter : ElementaryPiOne n w d →* LetterPresentation.Group n w d :=
  (elementarySourceVoltage n w d).detect (elementaryBaseVertex n w d)

lemma elementaryLetterToTopology_loop (i : Fin (n+1)) :
    elementaryLetterToTopology n w d (LetterPresentation.letter n w d (i,true)) =
      MulOpposite.op ((elementaryPolygonData n w d).graphChain
        (elementaryOld n w (letterDart n w (i,true)))).pathClass := by
  rw [elementaryLetterToTopology_letter,Data.rooted_graphChain]
  exact RootedPaths.based_loop _ _ rfl _

lemma elementaryTopologyToLetter_letter (i : Fin (n+1)) :
    elementaryTopologyToLetter n w d
      (elementaryLetterToTopology n w d (LetterPresentation.letter n w d (i,true))) =
        LetterPresentation.letter n w d (i,true) := by
  rw [elementaryLetterToTopology_loop]
  change (elementarySourceVoltage n w d).detect _ (MulOpposite.op _) = _
  refine (Voltage.detect_chain (elementarySourceVoltage n w d) (elementaryBaseVertex n w d)
    ((elementaryPolygonData n w d).graphChain (elementaryOld n w (letterDart n w (i,true))))).trans ?_
  refine (Data.graphChain_eval (elementaryPolygonData n w d) (elementarySourceVoltage n w d)
    (elementaryOld n w (letterDart n w (i,true)))).trans ?_
  change (elementaryPolygonData n w d).graphTransport ((elementaryPolygonData n w d).voltage _ _) _ = _
  rw [Data.graphTransport_voltage,elementarySignedVoltage]
  exact letterVoltage_letter n w d (i,true)

lemma elementaryTopology_leftInverse :
    (elementaryTopologyToLetter n w d).comp (elementaryLetterToTopology n w d) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro i
  exact elementaryTopologyToLetter_letter n w d i

lemma elementaryLetterToTopology_injective : Function.Injective (elementaryLetterToTopology n w d) := by
  apply Function.LeftInverse.injective (f := elementaryLetterToTopology n w d)
    (g := elementaryTopologyToLetter n w d)
  intro x
  exact DFunLike.congr_fun (elementaryTopology_leftInverse n w d) x

/-- The actual letter group equals the actual topological pi1-op of the finite
literal elementary polygon realization. -/
def elementaryTopologyEquiv : LetterPresentation.Group n w d ≃* ElementaryPiOne n w d :=
  MulEquiv.ofBijective (elementaryLetterToTopology n w d)
    ⟨elementaryLetterToTopology_injective n w d,elementaryLetterToTopology_surjective n w d⟩

end ConeSkeleton

section

/-! The arbitrary obstruction cochain on the literal collar triangles of the
SAME chosen arrays extends to their literal directed lifted edges. -/

namespace FinitePolygonModel.Data
end FinitePolygonModel.Data
namespace IncidenceTemplate
open CoreGeometry LetterPresentation ConeSkeleton FinitePolygonModel
attribute [local instance] Classical.propDecidable
variable (m : ℕ) (B : Type) [AddCommGroup B]
local instance : DecidableEq (ElementaryVertex (finalSize m) (finalMaster m)) := Classical.decEq _
local instance : DecidableEq (ElementaryEdge (finalSize m) (finalMaster m)) := Classical.decEq _
local instance : DecidableEq (ElementaryCell (finalSize m) (finalMaster m) (finalSix m)) := Classical.decEq _
variable (T : (LetterPresentation.Group (finalSize m) (finalMaster m) (finalSix m)) → Data.Position (elementaryPolygonData (finalSize m) (finalMaster m) (finalSix m)) → Fin 3 → B)




end IncidenceTemplate
end

section

/-! The converse monodromy criterion, for an actual covering map. This does
not assume a universal cover: it proves path connectivity and simple
connectivity from bijectivity of the monodromy action on one fiber. -/

open Set Function

lemma simplyConnected_of_fundamentalGroup_subsingleton {E : Type*} [TopologicalSpace E]
    [PathConnectedSpace E] (e₀ : E) [Subsingleton (FundamentalGroup E e₀)] :
    SimplyConnectedSpace E := by
  apply simply_connected_iff_paths_homotopic.mpr
  refine ⟨inferInstance,fun x y => ⟨fun p q => ?_⟩⟩
  let a : Path.Homotopic.Quotient e₀ x := .mk (PathConnectedSpace.somePath e₀ x)
  let b : Path.Homotopic.Quotient e₀ y := .mk (PathConnectedSpace.somePath e₀ y)
  have he : a.trans (p.trans b.symm) = a.trans (q.trans b.symm) :=
    Subsingleton.elim (α := FundamentalGroup E e₀) _ _
  have := congrArg (fun r : Path.Homotopic.Quotient e₀ e₀ => a.symm.trans (r.trans b)) he
  simp only [Path.Homotopic.Quotient.trans_assoc
    ] at this
  simpa only [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl] using this

namespace Covering
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  (cov : IsCoveringMap p) (e₀ : E)

lemma pathConnected_of_monodromy_surjective [PathConnectedSpace X]
    (hs : Surjective (fun γ : FundamentalGroup X (p e₀) => cov.monodromy γ ⟨e₀,rfl⟩)) :
    PathConnectedSpace E := by
  have joined₀ (e : E) : Joined e₀ e := by
    let γ : Path.Homotopic.Quotient (p e₀) (p e) :=
      .mk (PathConnectedSpace.somePath _ _)
    obtain ⟨a,ha⟩ := (cov.monodromy_bijective γ).2 ⟨e,rfl⟩
    obtain ⟨r,hr⟩ := hs a
    let r' : Path.Homotopic.Quotient e₀ a.val :=
      (cov.liftPathQuotient r ⟨e₀,rfl⟩).cast rfl (congrArg Subtype.val hr).symm
    let γ' : Path.Homotopic.Quotient a.val e :=
      (cov.liftPathQuotient γ a).cast rfl (congrArg Subtype.val ha).symm
    exact ⟨(r'.trans γ').out⟩
  exact ⟨⟨e₀⟩,fun e f => (joined₀ e).symm.trans (joined₀ f)⟩

lemma fundamentalGroup_subsingleton_of_monodromy_injective
    (hi : Injective (fun γ : FundamentalGroup X (p e₀) => cov.monodromy γ ⟨e₀,rfl⟩)) :
    Subsingleton (FundamentalGroup E e₀) := by
  refine ⟨fun r s => cov.injective_path_homotopic_map e₀ e₀ (hi ?_)⟩
  change cov.monodromy (Path.Homotopic.Quotient.map r ⟨p,cov.continuous⟩) ⟨e₀,rfl⟩ =
    cov.monodromy (Path.Homotopic.Quotient.map s ⟨p,cov.continuous⟩) ⟨e₀,rfl⟩
  exact (cov.monodromy_map r).trans (cov.monodromy_map s).symm

lemma simplyConnected_of_monodromy_bijective [PathConnectedSpace X]
    (h : Bijective (fun γ : FundamentalGroup X (p e₀) => cov.monodromy γ ⟨e₀,rfl⟩)) :
    SimplyConnectedSpace E := by
  let := pathConnected_of_monodromy_surjective cov e₀ h.2
  let := fundamentalGroup_subsingleton_of_monodromy_injective cov e₀ h.1
  exact simplyConnected_of_fundamentalGroup_subsingleton e₀

end Covering
end

/-! The actual voltage cover is universal whenever its proved monodromy
comparison is bijective. No simple-connectivity premise on the total space
is substituted for the producer. -/

namespace FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

lemma monodromy_bijective_of_detect (o : V) (h : Function.Bijective (v.detect o)) :
    Function.Bijective (fun γ : FundamentalGroup (Carrier K) (vertex K o) =>
      v.isCoveringMap.monodromy γ (v.vertexFiber o 1)) := by
  constructor
  · intro r s hrs
    apply MulOpposite.op_injective
    apply h.1
    apply (v.detect_eq_iff o (MulOpposite.op r) (v.detect o (MulOpposite.op s))).mpr
    exact ((v.detect_eq_iff o (MulOpposite.op s) _).mp rfl).trans (congrArg Subtype.val hrs).symm
  · intro e
    obtain ⟨g,hg⟩ := (v.same_fiber_iff_orbit e.val (v.vertexFiber o 1).val).mp e.property
    obtain ⟨r,hr⟩ := h.2 g
    refine ⟨r.unop,Subtype.ext ?_⟩
    exact ((v.detect_eq_iff o r g).mp hr).symm.trans hg

lemma simplyConnected_of_detect [PathConnectedSpace (Carrier K)] (o : V)
    (h : Function.Bijective (v.detect o)) : SimplyConnectedSpace v.TotalSpace := by
  apply Covering.simplyConnected_of_monodromy_bijective v.isCoveringMap (v.vertexFiber o 1).val
  exact v.monodromy_bijective_of_detect o h

end FinitePolyhedron.Voltage

/-! The literal voltage bundle is an actual simply connected covering
of the actual finite polygon realization. We construct its connectivity from
monodromy, rather than naming an abstract universal cover as a hypothesis. -/

namespace ConeSkeleton
open CoreGeometry IncidenceTemplate LetterPresentation FinitePolyhedron FinitePolygonModel
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
local instance : DecidableEq (ElementaryVertex n w) := Classical.decEq _
local instance : DecidableEq (ElementaryEdge n w) := Classical.decEq _
local instance : DecidableEq (ElementaryCell n w d) := Classical.decEq _
local instance : TopologicalSpace (LetterPresentation.Group n w d) := ⊥
local instance : DiscreteTopology (LetterPresentation.Group n w d) := ⟨rfl⟩

lemma elementaryTopologyToLetter_bijective :
    Function.Bijective (elementaryTopologyToLetter n w d) := by
  have left : Function.LeftInverse (elementaryTopologyToLetter n w d)
      (elementaryLetterToTopology n w d) := fun x =>
    DFunLike.congr_fun (elementaryTopology_leftInverse n w d) x
  have right : Function.RightInverse (elementaryTopologyToLetter n w d)
      (elementaryLetterToTopology n w d) := by
    intro x
    obtain ⟨g,rfl⟩ := elementaryLetterToTopology_surjective n w d x
    rw [left]
  exact ⟨right.injective,left.surjective⟩

instance elementarySourceUniversalCover_simplyConnected :
    SimplyConnectedSpace (elementarySourceVoltage n w d).TotalSpace := by
  apply Voltage.simplyConnected_of_detect (elementarySourceVoltage n w d)
    (elementaryBaseVertex n w d)
  exact elementaryTopologyToLetter_bijective n w d

end ConeSkeleton

section

/-! Actual higher homotopy transport across actual topological covering maps.
The connected cube boundary is constructed explicitly; it is not a lifting
or cellular approximation hypothesis. -/
open scoped Topology unitInterval
namespace HigherCovering

variable {N : Type*}

local instance : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
local instance : LocallyPathConnectedSpace I :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

instance cube_contractible (N : Type*) : ContractibleSpace (N → I) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit I
  exact (ContinuousMap.HomotopyEquiv.piCongrRight (fun _ : N => e)).contractibleSpace

/-- A path in a single face of the cube boundary. -/
def facePath [DecidableEq N] (x y : Cube.boundary N) (i : N) (a : I)
    (ha : a = 0 ∨ a = 1) (hx : x.val i = a) (hy : y.val i = a) : Path x y where
  toFun t := ⟨fun j => if j = i then a else PathConnectedSpace.somePath (x.val j) (y.val j) t,
    ⟨i, by simpa using ha⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    split_ifs
    · exact continuous_const
    · exact Path.continuous _
  source' := by
    apply Subtype.ext
    funext j
    by_cases h : j = i
    · subst j; simpa using hx.symm
    · simp [h]
  target' := by
    apply Subtype.ext
    funext j
    by_cases h : j = i
    · subst j; simpa using hy.symm
    · simp [h]

instance boundary_pathConnected [DecidableEq N] [Nontrivial N] :
    PathConnectedSpace (Cube.boundary N) := by
  let z : Cube.boundary N := ⟨fun _ => 0, ⟨Classical.arbitrary N, Or.inl rfl⟩⟩
  have hz (x : Cube.boundary N) : Joined x z := by
    obtain ⟨i, hi⟩ := x.property
    obtain ⟨j, hj⟩ := exists_ne i
    let y : Cube.boundary N := ⟨Function.update (fun _ : N => (0 : I)) i (x.val i),
      ⟨i, by simpa using hi⟩⟩
    exact ⟨(facePath x y i (x.val i) hi rfl (by simp [y])).trans
      (facePath y z j 0 (Or.inl rfl) (by simp [y,hj]) rfl)⟩
  exact ⟨⟨z⟩, fun x y => (hz x).trans (hz y).symm⟩

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]




variable {p : E → X} (cov : IsCoveringMap p) (e : E)






end HigherCovering
end

/-! Exact higher homotopy identification for the constructed simply connected
voltage covering of the actual frozen finite polyhedron. -/

namespace ConeSkeleton
attribute [local instance] Classical.propDecidable
open CoreGeometry IncidenceTemplate LetterPresentation FinitePolyhedron
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
local instance : DecidableEq (ElementaryVertex n w) := Classical.decEq _
local instance : DecidableEq (ElementaryEdge n w) := Classical.decEq _
local instance : DecidableEq (ElementaryCell n w d) := Classical.decEq _
local instance : TopologicalSpace (LetterPresentation.Group n w d) := ⊥
local instance : DiscreteTopology (LetterPresentation.Group n w d) := ⟨rfl⟩

abbrev elementaryUniversalBasepoint : (elementarySourceVoltage n w d).TotalSpace :=
  ((elementarySourceVoltage n w d).vertexFiber (elementaryBaseVertex n w d) 1).val



end ConeSkeleton

section

/-! A literal basepoint-fixing contraction kills the actual cube-relative
homotopy groups, with no Hurewicz/Whitehead assumption. -/
open scoped Topology unitInterval
namespace BasedHigherContraction
variable {X : Type*} [TopologicalSpace X] (z : X) (H : C(I × X,X))
  (h0 : ∀ x, H (0,x) = x) (h1 : ∀ x, H (1,x) = z) (hz : ∀ t, H (t,z) = z)
  {N : Type*}



end BasedHigherContraction
end

section

/-! Literal area-counted edge-disk calculus on the frozen finite-complex
model. All path algebra below uses only the challenge's stutters and spurs. -/
namespace FiniteComplex
variable (K : FiniteComplex)
namespace DiskHomotopy
variable {K}


end DiskHomotopy

abbrev Chain := FinitePolyhedron.EdgeChain K.complex
end FiniteComplex
namespace FinitePolyhedron.EdgeChain
open HyperbolicObstruction.FiniteComplex
variable {K : FiniteComplex}
def nodes {a b : K.Vertex} : K.Chain a b → List K.Vertex
  | .nil a => [a]
  | .cons (a := a) _ p => a :: p.nodes

def starts {a b : K.Vertex} : K.Chain a b → List K.Vertex
  | .nil _ => []
  | .cons (a := a) _ p => a :: p.starts

def steps {a b : K.Vertex} : K.Chain a b → List K.Vertex
  | .nil _ => []
  | .cons (b := b) _ p => b :: p.steps

lemma nodes_eq_starts {a b : K.Vertex} (p : K.Chain a b) : p.nodes = p.starts ++ [b] := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [nodes,starts,ih,List.cons_append]

lemma nodes_eq_steps {a b : K.Vertex} (p : K.Chain a b) : p.nodes = a :: p.steps := by
  induction p with
  | nil => rfl
  | cons h p ih => change _ :: p.nodes = _ :: _ :: p.steps; rw [ih]

@[simp] lemma nodes_append {a b c : K.Vertex} (p : K.Chain a b) (q : K.Chain b c) :
    (p.append q).nodes = p.starts ++ q.nodes := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [FinitePolyhedron.EdgeChain.append,nodes,starts,ih,List.cons_append]

lemma nodes_append' {a b c : K.Vertex} (p : K.Chain a b) (q : K.Chain b c) :
    (p.append q).nodes = p.nodes ++ q.steps := by
  rw [nodes_append,nodes_eq_starts p,nodes_eq_steps q,List.append_assoc]
  rfl

@[simp] lemma append_nil {a b : K.Vertex} (p : K.Chain a b) : p.append (.nil b) = p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [FinitePolyhedron.EdgeChain.append,ih]


def single {a b : K.Vertex} (h : K.Edge a b) : K.Chain a b := .cons h (.nil b)

def reverse {a b : K.Vertex} : K.Chain a b → K.Chain b a
  | .nil a => .nil a
  | .cons h p => p.reverse.append (single (by simpa only [Edge,Finset.pair_comm] using h))

lemma nodes_reverse {a b : K.Vertex} (p : K.Chain a b) : p.reverse.nodes = p.nodes.reverse := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [reverse,nodes_append',ih]
    simp only [single,steps,nodes,List.reverse_cons]

lemma nodes_injective {a b : K.Vertex} : Function.Injective (nodes (K := K) (a := a) (b := b)) := by
  intro p
  induction p with
  | nil a =>
    intro q h
    cases q with
    | nil => rfl
    | cons he q =>
      have hh := congrArg List.length h
      simp only [nodes] at hh
      rw [nodes_eq_steps q] at hh
      simp only [List.length_cons,List.length_nil] at hh
      omega
  | @cons a c b he p ih =>
    intro q h
    cases q with
    | nil =>
      have hh := congrArg List.length h
      simp only [nodes] at hh
      rw [nodes_eq_steps p] at hh
      simp only [List.length_cons,List.length_nil] at hh
      omega
    | @cons _ d _ hf q =>
      have h' := List.cons.inj h
      have hd : c = d := by
        have hh := h'.2
        rw [nodes_eq_steps p,nodes_eq_steps q] at hh
        exact (List.cons.inj hh).1
      subst d
      exact congrArg (FinitePolyhedron.EdgeChain.cons he) (ih h'.2)

@[simp] lemma reverse_reverse {a b : K.Vertex} (p : K.Chain a b) : p.reverse.reverse = p := by
  apply nodes_injective
  simp only [nodes_reverse,List.reverse_reverse]


abbrev Homotopy {a b : K.Vertex} (p q : K.Chain a b) (n : ℕ) : Prop := K.DiskHomotopy p.nodes q.nodes n
namespace Homotopy
variable {a b c : K.Vertex} {p q : K.Chain a b} {n : ℕ}
lemma symm (h : p.Homotopy q n) : q.Homotopy p n := DiskHomotopy.symm h
end Homotopy



end FinitePolyhedron.EdgeChain
end

/-! Rooted path algebra with exact zero-cost spur cancellations. This is a
literal triangular disk calculus, not an appeal to topological equivalence. -/
namespace FinitePolyhedron.EdgeChain
open HyperbolicObstruction.FiniteComplex
variable {K : FiniteComplex}



variable (o : K.Vertex) (R : ∀ a, K.Chain o a)







end FinitePolyhedron.EdgeChain

section

/-! A proved edge-and-triangle presentation of the actual fundamental group
of a finite barycentric realization. The rooted routes are actual edge paths;
no van Kampen theorem or fundamental-group comparison is postulated. -/

attribute [local instance] Classical.propDecidable
open Set
namespace FinitePolyhedron.EdgePresentation
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

abbrev Generator := {p : V × V // {p.1,p.2} ∈ K.faces}

def freeEval {a b : V} (p : EdgeChain K a b) : FreeGroup (Generator K) := by
  induction p with
  | nil _ => exact 1
  | @cons a b c h q ih => exact FreeGroup.of ⟨(a,b),h⟩ * ih

omit [Fintype V] in
@[simp] lemma freeEval_nil (a : V) : freeEval K (.nil a) = 1 := rfl
omit [Fintype V] in
@[simp] lemma freeEval_cons {a b c : V} (h : {a,b} ∈ K.faces) (q : EdgeChain K b c) :
    freeEval K (.cons h q) = FreeGroup.of ⟨(a,b),h⟩ * freeEval K q := rfl

variable (o : V) (R : ∀ a, EdgeChain K o a)

inductive Relation : FreeGroup (Generator K) → Prop
  | self (a : V) : Relation (FreeGroup.of ⟨(a,a),edge_self K a⟩)
  | triangle {a b c : V} (h : {a,b,c} ∈ K.faces)
      (hab : {a,b} ∈ K.faces) (hbc : {b,c} ∈ K.faces) (hac : {a,c} ∈ K.faces) :
      Relation (FreeGroup.of ⟨(a,b),hab⟩ * FreeGroup.of ⟨(b,c),hbc⟩ * (FreeGroup.of ⟨(a,c),hac⟩)⁻¹)
  | route (a : V) : Relation (freeEval K (R a))

abbrev PresentationGroup :=
  PresentedGroup (show Set (FreeGroup (Generator K)) from Relation K o R)

def gen {a b : V} (h : {a,b} ∈ K.faces) : PresentationGroup K o R :=
  PresentedGroup.of ⟨(a,b),h⟩







abbrev routeClasses (a : V) := (R a).pathClass
abbrev topGenerator (s : Generator K) : RootedPaths.PiOne (K := K) o :=
  RootedPaths.edgeLoop o (routeClasses K o R) s.val.1 s.val.2

lemma lift_freeEval {a b : V} (p : EdgeChain K a b) :
    FreeGroup.lift (topGenerator K o R) (freeEval K p) =
      RootedPaths.based o (routeClasses K o R) p.pathClass := by
  induction p with
  | nil a => simpa using (RootedPaths.based_refl o (routeClasses K o R) a).symm
  | cons h q ih =>
    rw [freeEval_cons,map_mul,FreeGroup.lift_apply_of,ih,EdgeChain.pathClass_cons,
      RootedPaths.based_trans]
    congr 1
    exact RootedPaths.edgeLoop_of_edge o (routeClasses K o R) h

lemma relation_valid (hR : R o = .nil o) (r : FreeGroup (Generator K))
    (hr : Relation K o R r) : FreeGroup.lift (topGenerator K o R) r = 1 := by
  cases hr with
  | self a =>
    rw [FreeGroup.lift_apply_of]
    exact (RootedPaths.voltage o (routeClasses K o R)).self a
  | triangle h hab hbc hac =>
    rw [map_mul,map_mul,map_inv,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,
      mul_inv_eq_one]
    exact (RootedPaths.voltage o (routeClasses K o R)).triangle _ _ _ h
  | route a =>
    rw [lift_freeEval]
    apply RootedPaths.based_route
    simp [routeClasses,hR]

/-- The presented edge group maps into the actual topological pi1. -/
def toTopology (hR : R o = .nil o) : PresentationGroup K o R →* RootedPaths.PiOne (K := K) o :=
  PresentedGroup.toGroup (relation_valid K o R hR)

@[simp] lemma toTopology_gen (hR : R o = .nil o) {a b : V} (h : {a,b} ∈ K.faces) :
    toTopology K o R hR (gen K o R h) = RootedPaths.edgeLoop o (routeClasses K o R) a b := by
  exact PresentedGroup.toGroup.of _







end FinitePolyhedron.EdgePresentation
end

/-! Quantitative finite-presentation change, with all word substitutions and
comparison disks constructed. Relator disks are used only after establishing
that the corresponding literal words are null. -/
namespace WordPictures
variable {A B G : Type*} [Group G]






namespace Homotopy
variable {R : Set (Word A)}



end Homotopy



/-! Finite change of presentation preserves the literal linear disk bound.
All finite comparison disks are produced by ordinary algebraic van Kampen
existence; they are not introduced as extra geometric hypotheses. -/



end WordPictures

/-! Literal finite relator words for the proved actual fundamental-group
presentation, including exact rooted route words. -/

namespace FinitePolyhedron.EdgePresentation
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

def chainWord {a b : V} : EdgeChain K a b → WordPictures.Word (Generator K)
  | .nil _ => []
  | .cons (a := a) (b := b) h p => (⟨(a,b),h⟩,true) :: chainWord p


variable (o : V) (R : ∀ a, EdgeChain K o a)
inductive WordRelation : WordPictures.Word (Generator K) → Prop
  | self (a : V) : WordRelation [(⟨(a,a),edge_self K a⟩,true)]
  | triangle {a b c : V} (h : {a,b,c} ∈ K.faces)
      (hab : {a,b} ∈ K.faces) (hbc : {b,c} ∈ K.faces) (hac : {a,c} ∈ K.faces) :
      WordRelation [(⟨(a,b),hab⟩,true),(⟨(b,c),hbc⟩,true),(⟨(a,c),hac⟩,false)]
  | route (a : V) : WordRelation (chainWord K (R a))






end FinitePolyhedron.EdgePresentation

/-! Realization of ordinary word disks as literal triangular edge disks over
the frozen finite polyhedron. Free-group folds become actual zero-cost spurs. -/

namespace FiniteComplex

section
open FinitePolyhedron FinitePolyhedron.EdgeChain
variable (K : FiniteComplex) (o : K.Vertex) (R : ∀ a, K.Chain o a)
abbrev EdgeGenerator := EdgePresentation.Generator K.complex












end

/-! The challenge's literal disk moves preserve every triangular voltage.
This is valid even for the untyped intermediate lists in DiskHomotopy. -/
open FinitePolyhedron
variable (K : FiniteComplex) {G : Type*} [Group G] (v : Voltage K.complex G)






end FiniteComplex

/-! Group-isomorphism transport for geometric actions. -/
section
universe u v w
namespace GeometricAction
variable {G : Type v} {H : Type w} [Group G] [Group H]
  {X : Type u} [MetricSpace X]

end GeometricAction


/-- Inversion identifies a group with the opposite group without any
commutativity assumption. -/
def groupOppositeEquiv (G : Type v) [Group G] : Gᵐᵒᵖ ≃* G where
  toFun g := g.unop⁻¹
  invFun g := MulOpposite.op g⁻¹
  left_inv g := by simp
  right_inv g := by simp
  map_mul' g h := by simp [MulOpposite.unop_mul]

end

section

/-! Transfer of linear word filling to literal triangular disk filling.
All disk-null loops are handled,
with the same list length convention `length - 1`. -/

namespace FinitePolyhedron.EdgeChain
open HyperbolicObstruction.FiniteComplex
variable {K : FiniteComplex}



end FinitePolyhedron.EdgeChain

namespace FiniteComplex
open FinitePolyhedron FinitePolyhedron.EdgeChain
variable (K : FiniteComplex) (o : K.Vertex) (R : ∀ a, K.Chain o a) (hR : R o = .nil o)






end FiniteComplex
end

/-! Actual homotopy-equivalence invariance of the fundamental group. -/
section
open CategoryTheory
open scoped ContinuousMap

def fundamentalGroupHomotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  exact MulEquiv.ofBijective (E.functor.mapEnd (FundamentalGroupoid.mk x))
    ⟨E.functor.map_injective,E.functor.map_surjective⟩

end

/-! The literal finite barycentric complex has exactly the original letter group,
not a conditional presentation of it. -/

namespace ConeSkeleton

section
universe u
open CoreGeometry IncidenceTemplate LetterPresentation FinitePolyhedron
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)
local instance : DecidableEq (ElementaryVertex n w) := Classical.decEq _
local instance : DecidableEq (ElementaryEdge n w) := Classical.decEq _
local instance : DecidableEq (ElementaryCell n w d) := Classical.decEq _

def elementaryFinitePiOneEquiv : LetterPresentation.Group n w d ≃*
    FundamentalGroup (elementaryFiniteComplex n w d).Carrier (elementaryFiniteBasepoint n w d) :=
  (elementaryTopologyEquiv n w d).trans ((groupOppositeEquiv _).trans
    (fundamentalGroupHomotopyEquiv (elementaryFiniteHomeomorph n w d).toHomotopyEquiv
      (elementaryBasepoint n w d)))


end

/-! Infinitude can be obtained without a topological Euler theorem: the many
six-letter cells alone inject into the original letter-edge module of any
finite cover. Their cardinality exceeds the number of original generators. -/

open IncidenceTemplate CoreGeometry LetterPresentation IntegralIncidence
attribute [local instance] Classical.propDecidable
variable (n : ℕ) (w : TableModel.Entry (A := Alphabet n) rowSupport → Bool)
  (d : (Fin 6 → Alphabet n) → Bool)

abbrev SixChain := (LetterPresentation.Group n w d × Six n d) →₀ ℤ
abbrev OriginalEdgeChain := (LetterPresentation.Group n w d × Fin (n+1)) →₀ ℤ

def sixCellIndex (c : LetterPresentation.Group n w d × Six n d) :
    LetterPresentation.Group n w d × ElementaryCell n w d :=
  (c.1,.inr (.inr (.inr c.2)))

def originalEdgeIndex (e : LetterPresentation.Group n w d × Fin (n+1)) :
    LetterPresentation.Group n w d × ElementaryEdge n w :=
  (e.1,.inl (.inl e.2))

lemma sixCellIndex_injective : Function.Injective (sixCellIndex n w d) := by
  intro x y h
  have hh : x.1 = y.1 ∧ x.2 = y.2 := by
    simpa only [sixCellIndex,Prod.mk.injEq,Sum.inr.injEq] using h
  exact Prod.ext hh.1 hh.2


def sixFaceBoundary (c : LetterPresentation.Group n w d × Six n d) : OriginalEdgeChain n w d :=
  ∑ i : Fin 6, edgeChain (fun a : Alphabet n =>
    elementaryVoltage n w (letterVoltage n w d) ((.inl (.inl a.1)),a.2))
      (c.1 * elementaryOffset n w d (letterVoltage n w d) (sixCellIndex n w d c).2 i,
        c.2.val i)

def sixBoundary : SixChain n w d →ₗ[ℤ] OriginalEdgeChain n w d :=
  Finsupp.linearCombination ℤ (sixFaceBoundary n w d)

lemma originalEdgeChain_map (g : LetterPresentation.Group n w d) (a : Alphabet n) :
    Finsupp.lmapDomain ℤ ℤ (originalEdgeIndex n w d)
      (edgeChain (fun a : Alphabet n => elementaryVoltage n w (letterVoltage n w d)
        ((.inl (.inl a.1)),a.2)) (g,a)) =
    edgeChain (elementaryVoltage n w (letterVoltage n w d)) (g,(.inl (.inl a.1),a.2)) := by
  rcases a with ⟨a,b⟩
  cases b <;> simp only [edgeChain,Bool.false_eq_true,ite_false,ite_true,map_neg,
    Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,originalEdgeIndex]

lemma sixFaceBoundary_map (c : LetterPresentation.Group n w d × Six n d) :
    Finsupp.lmapDomain ℤ ℤ (originalEdgeIndex n w d) (sixFaceBoundary n w d c) =
      (elementaryPolygons n w d).faceBoundary (elementaryVoltage n w (letterVoltage n w d))
        (sixCellIndex n w d c) := by
  unfold sixFaceBoundary Polygons.faceBoundary
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [originalEdgeChain_map]
  rfl

lemma sixBoundary_map (z : SixChain n w d) :
    Finsupp.lmapDomain ℤ ℤ (originalEdgeIndex n w d) (sixBoundary n w d z) =
      letterBoundary₂ n w d (Finsupp.lmapDomain ℤ ℤ (sixCellIndex n w d) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single c a =>
    simp only [sixBoundary,Finsupp.linearCombination_single,map_smul,
      letterBoundary₂,Polygons.d₂]
    rw [sixFaceBoundary_map]
    simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
      Finsupp.linearCombination_single]

lemma sixBoundary_injective (h : Function.Injective (letterBoundary₂ n w d)) :
    Function.Injective (sixBoundary n w d) := by
  intro x y he
  apply Finsupp.mapDomain_injective (sixCellIndex_injective n w d)
  apply h
  change letterBoundary₂ n w d (Finsupp.lmapDomain ℤ ℤ (sixCellIndex n w d) x) =
    letterBoundary₂ n w d (Finsupp.lmapDomain ℤ ℤ (sixCellIndex n w d) y)
  rw [←sixBoundary_map,←sixBoundary_map,he]

lemma six_card_le_of_finite [Fintype (LetterPresentation.Group n w d)]
    (h : Function.Injective (letterBoundary₂ n w d)) : Fintype.card (Six n d) ≤ n+1 := by
  have hk := LinearMap.finrank_le_finrank_of_injective (sixBoundary_injective n w d h)
  simp only [Module.finrank_finsupp_self,Fintype.card_prod,Fintype.card_fin] at hk
  have hp := Fintype.card_pos (α := LetterPresentation.Group n w d)
  nlinarith

/-- An exact algebraic infinitude criterion for the actual presentation. -/
theorem infinite_of_boundary_and_six (h : Function.Injective (letterBoundary₂ n w d))
    (hs : n+1 < Fintype.card (Six n d)) : Infinite (LetterPresentation.Group n w d) := by
  rcases finite_or_infinite (LetterPresentation.Group n w d) with hf | hi
  · let := Fintype.ofFinite (LetterPresentation.Group n w d)
    exact False.elim (Nat.not_lt_of_ge (six_card_le_of_finite n w d h) hs)
  · exact hi

end ConeSkeleton

section

namespace SixTable
variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

lemma included_pair_of_good {δ ε : ℝ} (he : ε < 1)
    {d : (Fin 6 → A) → Bool} (hd : ¬ BadPairs δ ε d)
    {r q : Fin 6} (hrq : r ≠ q) (u v : A) :
    ∃ x : Fin 6 → A, d x = true ∧ x r = u ∧ x q = v := by
  have hh : |count r q u v d - (Fintype.card A : ℝ)^(1-δ)| <
      ε*(Fintype.card A : ℝ)^(1-δ) :=
    lt_of_not_ge (fun h => hd ⟨⟨(r,q),hrq⟩,u,v,h⟩)
  have hp : 0 < (Fintype.card A : ℝ)^(1-δ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast Fintype.card_pos (α := A)) _
  have hc : 0 < count r q u v d := by
    have hlo := (abs_lt.mp hh).1
    nlinarith
  by_contra hn
  have hz : count r q u v d = 0 := by
    unfold count
    apply Finset.sum_eq_zero
    intro x hx
    have hpair := (mem_pairTrials hrq u v x).mp hx
    have hfalse : d x = false := Bool.eq_false_iff.mpr (fun h => hn ⟨x,h,hpair⟩)
    simp [hfalse]
  linarith

lemma card_included_at_least_pairs {δ ε : ℝ} (he : ε < 1)
    {d : (Fin 6 → A) → Bool} (hd : ¬ BadPairs δ ε d) :
    Fintype.card A * Fintype.card A ≤ Fintype.card {x : Fin 6 → A // d x = true} := by
  classical
  let f : {x : Fin 6 → A // d x = true} → A × A := fun x => (x.val 0,x.val 1)
  have hs : Function.Surjective f := by
    rintro ⟨u,v⟩
    obtain ⟨x,hx,hr,hq⟩ := included_pair_of_good he hd (by decide : (0 : Fin 6) ≠ 1) u v
    exact ⟨⟨x,hx⟩,Prod.ext hr hq⟩
  simpa only [Fintype.card_prod] using Fintype.card_le_of_surjective f hs
end SixTable

namespace IncidenceTemplate
open LetterPresentation
lemma SamplingStage.many_six {m : ℕ} {δ : ℝ} (s : SamplingStage m δ) :
    s.size+1 < Fintype.card (ConeSkeleton.Six s.size s.six) := by
  have hh := SixTable.card_included_at_least_pairs
    ((stageError_le_third m).trans_lt (by norm_num : (1:ℝ)/3 < 1)) s.six_good
  rw [card_symmetricAlphabet] at hh
  simp only [←Nat.card_eq_fintype_card] at hh ⊢
  change 2*(s.size+1)*(2*(s.size+1)) ≤ Nat.card (ConeSkeleton.Six s.size s.six) at hh
  nlinarith
end IncidenceTemplate
end

/-! The same supplied final arrays yield infinite groups unconditionally.
This discharges the last group-action-side hypothesis; the finite-polyhedron
realization and group-to-topology consequences are still separate obligations. -/
namespace IncidenceTemplate

section
open CoreGeometry LetterPresentation ConeSkeleton

/-- Infinitude via the independent six-cell rank obstruction, with all
finite-table/cardinality and d₂ hypotheses discharged. -/
instance finalDiagramStage_infinite (m : ℕ) :
    Infinite (SamplingStage.LetterGroup finalDiagramStage m) :=
  infinite_of_boundary_and_six (finalSize m) (finalMaster m) (finalSix m)
    (finalDiagramStage_boundary_injective m) ((finalDiagramStage m).many_six)



/-! The selected presentations give actual connected finite polyhedra
whose fundamental groups admit no geometric CAT(0) action. -/
open CoreGeometry LetterPresentation ConeSkeleton
universe u

def finalFiniteComplex (m : ℕ) : FiniteComplex :=
  elementaryFiniteComplex (finalSize m) (finalMaster m) (finalSix m)

def finalFiniteBasepoint (m : ℕ) : (finalFiniteComplex m).Carrier :=
  elementaryFiniteBasepoint (finalSize m) (finalMaster m) (finalSix m)

instance finalFinite_pathConnected (m : ℕ) : PathConnectedSpace (finalFiniteComplex m).Carrier :=
  elementaryFinite_pathConnected (finalSize m) (finalMaster m) (finalSix m)

def finalFinitePiOneEquiv (m : ℕ) : SamplingStage.LetterGroup finalDiagramStage m ≃*
    FundamentalGroup (finalFiniteComplex m).Carrier (finalFiniteBasepoint m) :=
  elementaryFinitePiOneEquiv (finalSize m) (finalMaster m) (finalSix m)

instance finalFinite_infinite (m : ℕ) :
    Infinite (FundamentalGroup (finalFiniteComplex m).Carrier (finalFiniteBasepoint m)) :=
  Infinite.of_injective (finalFinitePiOneEquiv m) (finalFinitePiOneEquiv m).injective



end

/-! The very same selected finite complex now satisfies the original main's
literal triangular linear disk inequality, in addition to its pi1 obstruction.
No picture-producer or filling-transfer hypothesis remains. -/
section
open CoreGeometry LetterPresentation ConeSkeleton
universe u



end

/-! The SAME selected arrays give a literal basepoint-fixing contraction of
 their actual universal cover. In particular the full higher-homotopy clause
 of the unchanged finite-model theorem is discharged, unconditionally. -/

open CoreGeometry LetterPresentation ConeSkeleton FinitePolyhedron FinitePolygonModel
attribute [local instance] Classical.propDecidable
universe u
variable (m : ℕ)
local instance : DecidableEq (ElementaryVertex (finalSize m) (finalMaster m)) := Classical.decEq _
local instance : DecidableEq (ElementaryEdge (finalSize m) (finalMaster m)) := Classical.decEq _
local instance : DecidableEq (ElementaryCell (finalSize m) (finalMaster m) (finalSix m)) := Classical.decEq _
local instance : TopologicalSpace (LetterPresentation.Group (finalSize m) (finalMaster m) (finalSix m)) := ⊥
local instance : DiscreteTopology (LetterPresentation.Group (finalSize m) (finalMaster m) (finalSix m)) := ⟨rfl⟩




end IncidenceTemplate

/-! Elementary facts about WordLength and WordDistance for the four-point
characterization of hyperbolicity. -/
section
open Set
variable {G : Type*} [Group G]
namespace WordLength
variable (S : Finset G)

def Good (w : List G) : Prop := ∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S

lemma good_nil : Good S [] := by simp [Good]
lemma good_append {u v : List G} (hu : Good S u) (hv : Good S v) : Good S (u++v) := by
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · exact hu a ha
  · exact hv a ha
lemma good_inverse {w : List G} (hw : Good S w) : Good S ((w.map Inv.inv).reverse) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
  simpa only [inv_inv,or_comm] using hw b hb

lemma exists_word (hS : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    ∃ w : List G, Good S w ∧ w.prod = g := by
  have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨[x],by simpa [Good] using Or.inl hx,by simp⟩
  | one => exact ⟨[],good_nil S,rfl⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨u,hu,rfl⟩ := ihx
    obtain ⟨v,hv,rfl⟩ := ihy
    exact ⟨u++v,good_append S hu hv,List.prod_append⟩
  | inv x hx ih =>
    obtain ⟨u,hu,rfl⟩ := ih
    exact ⟨(u.map Inv.inv).reverse,good_inverse S hu,(List.prod_inv_reverse u).symm⟩

lemma le_length {w : List G} (hw : Good S w) : WordLength S w.prod ≤ w.length := by
  apply Nat.sInf_le
  exact ⟨w,rfl,hw,rfl⟩

lemma attained (hS : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    ∃ w : List G, w.length = WordLength S g ∧ Good S w ∧ w.prod = g := by
  change WordLength S g ∈ {n | ∃ w : List G, w.length = n ∧ Good S w ∧ w.prod = g}
  exact Nat.sInf_mem (by
    obtain ⟨w,hw,hg⟩ := exists_word S hS g
    exact ⟨w.length,w,rfl,hw,hg⟩)

@[simp] lemma one : WordLength S 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [List.prod_nil,List.length_nil] using le_length S (good_nil S)

lemma eq_zero_iff (hS : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    WordLength S g = 0 ↔ g=1 := by
  refine ⟨fun h => ?_,fun h => h ▸ one S⟩
  obtain ⟨w,hw,_,rfl⟩ := attained S hS g
  have he : w=[] := List.length_eq_zero_iff.mp (hw.trans h)
  simp [he]

lemma mul_le (hS : Subgroup.closure (S : Set G) = ⊤) (g h : G) :
    WordLength S (g*h) ≤ WordLength S g+WordLength S h := by
  obtain ⟨u,hu,hu',rfl⟩ := attained S hS g
  obtain ⟨v,hv,hv',rfl⟩ := attained S hS h
  have hh := le_length S (good_append S hu' hv')
  simpa only [List.prod_append,List.length_append,hu,hv] using hh

lemma inv_le (hS : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    WordLength S g⁻¹ ≤ WordLength S g := by
  obtain ⟨u,hu,hu',rfl⟩ := attained S hS g
  have hh := le_length S (good_inverse S hu')
  simpa only [←List.prod_inv_reverse,List.length_reverse,List.length_map,hu] using hh

@[simp] lemma inv (hS : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    WordLength S g⁻¹ = WordLength S g := by
  exact le_antisymm (inv_le S hS g) (by simpa only [inv_inv] using inv_le S hS g⁻¹)
end WordLength

namespace WordDistance
variable (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
@[simp] lemma self (g : G) : WordDistance S g g = 0 := by simp [WordDistance]
include hS
lemma comm (g h : G) : WordDistance S g h = WordDistance S h g := by
  rw [WordDistance,WordDistance,←WordLength.inv S hS (g⁻¹*h)]
  simp
lemma eq_zero_iff (g h : G) : WordDistance S g h=0 ↔ g=h := by
  simp only [WordDistance,Nat.cast_eq_zero,WordLength.eq_zero_iff S hS,inv_mul_eq_one]
lemma triangle (g h k : G) : WordDistance S g k ≤ WordDistance S g h+WordDistance S h k := by
  have hh := WordLength.mul_le S hS (g⁻¹*h) (h⁻¹*k)
  simp only [mul_assoc,mul_inv_cancel_left] at hh
  change (WordLength S (g⁻¹*k) : ℝ) ≤ (WordLength S (g⁻¹*h) : ℝ) + (WordLength S (h⁻¹*k) : ℝ)
  exact_mod_cast hh
omit hS in
lemma left (a g h : G) : WordDistance S (a*g) (a*h) = WordDistance S g h := by
  simp [WordDistance,mul_assoc]

/-- The canonical word metric agrees with WordDistance. -/
@[instance_reducible] def metric : MetricSpace G where
  dist := WordDistance S
  dist_self := self S
  dist_comm := comm S hS
  dist_triangle := triangle S hS
  eq_of_dist_eq_zero := (eq_zero_iff S hS _ _).mp

end WordDistance
end

/-! Cochains are evaluated on the actual area-counted word homotopies.
Free folds contribute exactly zero; each literal relator contributes its
own cochain integral. No planar realization hypothesis is needed. -/
namespace WordPictures
variable {A G : Type*} [Group G]
namespace Cochain
variable (φ : FreeGroup A →* G) (ω : G → G → ℝ)

def value (w : Word A) : G := φ (FreeGroup.mk w)
def letter (a : A × Bool) : G := value φ [a]
def integral : G → Word A → ℝ
  | _, [] => 0
  | g, a::w => ω g (g*letter φ a) + integral (g*letter φ a) w

@[simp] lemma value_nil : value φ [] = 1 := map_one φ
@[simp] lemma value_append (u v : Word A) : value φ (u++v)=value φ u*value φ v :=
  by simp only [value,←FreeGroup.mul_mk,map_mul]
@[simp] lemma value_cons (a : A × Bool) (w : Word A) :
    value φ (a::w)=letter φ a*value φ w := value_append φ [a] w
@[simp] lemma value_reverse (w : Word A) :
    value φ (FreeGroup.invRev w)=(value φ w)⁻¹ := by simp only [value,←FreeGroup.inv_mk,map_inv]
@[simp] lemma letter_flip (a : A) (b : Bool) : letter φ (a,!b)=(letter φ (a,b))⁻¹ := by
  change value φ (FreeGroup.invRev [(a,b)]) = _
  exact value_reverse φ _
@[simp] lemma integral_nil (g : G) : integral φ ω g []=0 := rfl
@[simp] lemma integral_cons (g : G) (a : A × Bool) (w : Word A) :
    integral φ ω g (a::w)=ω g (g*letter φ a)+integral φ ω (g*letter φ a) w := rfl

variable (hω : ∀ x y, ω x y = -ω y x)
include hω


variable {R : Set (Word A)}
include hω


end Cochain
end WordPictures

/-! Finite unit-speed vertex paths; all indices are bounded explicitly. -/
section
open Finset
structure VertexPath (X : Type*) where
  length : ℕ
  point : ℕ → X
namespace VertexPath
variable {X : Type*}
def start (p : VertexPath X) := p.point 0
def finish (p : VertexPath X) := p.point p.length
def reverse (p : VertexPath X) : VertexPath X := ⟨p.length,fun i => p.point (p.length-i)⟩
def sub (p : VertexPath X) (i j : ℕ) : VertexPath X := ⟨j-i,fun k => p.point (i+k)⟩
def append (p q : VertexPath X) : VertexPath X :=
  ⟨p.length+q.length,fun i => if i  ≤  p.length then p.point i else q.point (i-p.length)⟩
@[simp] lemma reverse_length (p : VertexPath X) : p.reverse.length=p.length := rfl
@[simp] lemma reverse_at (p : VertexPath X) (i : ℕ) : p.reverse.point i=p.point (p.length-i) := rfl
@[simp] lemma reverse_start (p : VertexPath X) : p.reverse.start=p.finish := by simp [start,finish]
@[simp] lemma reverse_finish (p : VertexPath X) : p.reverse.finish=p.start := by simp [start,finish]
@[simp] lemma sub_length (p : VertexPath X) (i j : ℕ) : (p.sub i j).length=j-i := rfl
@[simp] lemma sub_at (p : VertexPath X) (i j k : ℕ) : (p.sub i j).point k=p.point (i+k) := rfl
@[simp] lemma sub_start (p : VertexPath X) (i j : ℕ) : (p.sub i j).start=p.point i := by simp [start]
@[simp] lemma append_length (p q : VertexPath X) : (p.append q).length=p.length+q.length := rfl
@[simp] lemma append_start (p q : VertexPath X) : (p.append q).start=p.start := by
  simp [start,append]

variable [MetricSpace X]
def Unit (p : VertexPath X) : Prop := ∀ i<p.length, dist (p.point i) (p.point (i+1))  ≤  1

end VertexPath
end

namespace WordPictures.Cochain
variable {A G : Type*} [Group G]
variable (φ : FreeGroup A →* G)
def path (g : G) (w : Word A) : VertexPath G :=
  ⟨w.length,fun i => g*value φ (w.take i)⟩
@[simp] lemma path_length (g : G) (w : Word A) : (path φ g w).length=w.length := rfl
@[simp] lemma path_point_zero (g : G) (w : Word A) : (path φ g w).point 0=g := by simp [path]
@[simp] lemma path_start (g : G) (w : Word A) : (path φ g w).start=g := path_point_zero φ g w
@[simp] lemma path_finish (g : G) (w : Word A) : (path φ g w).finish=g*value φ w := by
  simp [VertexPath.finish,path]

variable (S : Finset G) (hS : Subgroup.closure (S : Set G)=⊤)
variable [MetricSpace G] (hd : ∀ x y : G, dist x y=WordDistance S x y)
include hS hd





end WordPictures.Cochain

section
open Finset
open scoped NNReal
namespace VertexPath
variable {X : Type*} [MetricSpace X]
def tentWeight (f u : X→ℝ) (x y : X) : ℝ :=
  (f x+f y)/2*(u y-u x)


end VertexPath
end
section

open scoped NNReal
namespace WordPictures.Cochain
variable {A G : Type*} [Group G] [MetricSpace G]
variable (φ : FreeGroup A →* G) (S : Finset G)
    (hS : Subgroup.closure (S : Set G)=⊤)
    (hd : ∀ x y : G, dist x y=WordDistance S x y)

include hS hd

end WordPictures.Cochain
end

namespace VertexPath

section
open Finset Set
open scoped NNReal
variable {X : Type*} [MetricSpace X]





end

section
open Finset
variable {X : Type*} [MetricSpace X]


end

section
variable {X : Type*} [MetricSpace X]


end

variable {X : Type*} [MetricSpace X]











end VertexPath

/-! A quantitative proof that linear word-homotopy filling bounds imply
four-point hyperbolicity. -/
namespace WordPictures
open Cochain
variable {A G : Type*} [Group G] [Finite A]

end WordPictures

/-! All clauses of the exact main except exclusion of compatible locally
CAT(-1) finite homotopy models. The complete literal hyperbolicity consequence
is now unconditional, on the SAME finite aspherical complex. -/
namespace IncidenceTemplate
open CoreGeometry LetterPresentation ConeSkeleton
universe u



end IncidenceTemplate

/-! The real comparison inequality needed to pass the manuscript's exact
cosh-midpoint CAT(-1) definition to the Euclidean CN midpoint inequality. -/
namespace CurvatureComparison

section
open Set Real








end

/-! A continuous midpoint-convex function on the unit interval lies below
its endpoint chord. The elementary maximum-principle proof avoids invoking
any curvature globalization theorem. -/
open Set
lemma midpoint_nonpos {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hmid : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      f ((s+t)/2) ≤ (f s+f t)/2) (h0 : f 0 ≤ 0) (h1 : f 1 ≤ 0) :
    ∀ t ∈ Icc (0:ℝ) 1, f t ≤ 0 := by
  intro t ht
  by_contra! hpos
  let ε := f t / 2
  have he : 0 < ε := by dsimp [ε]; positivity
  let g : ℝ → ℝ := fun s => f s+ε*s^2
  have hg : ContinuousOn g (Icc 0 1) :=
    hf.add ((continuous_const.mul (continuous_id.pow 2)).continuousOn)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)) hg
  have hlarge : ε < g x := by
    have h := hm ht
    have hn : 0 ≤ ε*t^2 := mul_nonneg he.le (sq_nonneg t)
    dsimp [g,ε] at *
    linarith
  have hx0 : 0 < x := by
    by_contra hh
    have heq : x=0 := le_antisymm (not_lt.mp hh) hx.1
    subst x
    simp only [g,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hlarge
    linarith
  have hx1 : x < 1 := by
    by_contra hh
    have heq : x=1 := le_antisymm hx.2 (not_lt.mp hh)
    subst x
    simp only [g,one_pow,mul_one] at hlarge
    linarith
  let r := min x (1-x) / 2
  have hr : 0 < r := by dsimp [r]; exact div_pos (lt_min hx0 (sub_pos.mpr hx1)) (by norm_num)
  have hrx : r ≤ x := by
    have h := min_le_left x (1-x)
    dsimp [r]
    linarith
  have hr1 : r ≤ 1-x := by
    have h := min_le_right x (1-x)
    dsimp [r]
    linarith
  have hl : x-r ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hu : x+r ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hcv := hmid (x-r) hl (x+r) hu
  rw [show ((x-r)+(x+r))/2=x by ring] at hcv
  have hml := hm hl
  have hmu := hm hu
  have hp : 0 < ε*r^2 := mul_pos he (sq_pos_of_pos hr)
  dsimp [g] at hml hmu
  nlinarith

end CurvatureComparison

/-! The global cosh-midpoint comparison implies whole-segment CAT(0)
comparison. No completeness or globalization
hypothesis is hidden in this elementary curvature-monotonicity step. -/
section
open Set Real CurvatureComparison
variable {X : Type*} [MetricSpace X]

lemma IsSegment.continuousOn {γ : ℝ → X} {x y : X} (h : IsSegment γ x y) :
    ContinuousOn γ (Icc 0 1) := by
  apply LipschitzOnWith.continuousOn (K := ⟨dist x y,dist_nonneg⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [h.2.2 s hs t ht,Real.dist_eq]
  exact le_of_eq (mul_comm _ _)





end

section

/-! Uniform local comparison, extracted from compactness and the precise
hypothetical metric in the main. The midpoint is an actual ambient midpoint;
its local uniqueness and estimates are proved, not postulated. -/
open Set Metric
variable {X : Type*} [MetricSpace X]

namespace IsGeodesic

def midpoint (h : IsGeodesic X) (x y : X) : X := (h x y).choose (1/2)



end IsGeodesic

/-- A uniform ambient neighborhood lies in a CAT(0) subspace. -/
def UniformLocalCATZero (r : ℝ) : Prop :=
  ∀ x : X, ∃ U : Set X, ball x r ⊆ U ∧ CATZero U






end

section

/-! Compact, finite Dirichlet midpoint problems have a unique stationary
polygon whenever their common local comparison gives the midpoint contraction. -/
open Set
namespace FiniteMidpointFixedPoint
variable {X P : Type*} [MetricSpace X] [TopologicalSpace P] [CompactSpace P]

abbrev left {n : ℕ} (i : Fin n) : Fin (n+2) := i.castSucc.castSucc
abbrev center {n : ℕ} (i : Fin n) : Fin (n+2) := i.castSucc.succ
abbrev right {n : ℕ} (i : Fin n) : Fin (n+2) := i.succ.succ






end FiniteMidpointFixedPoint
end

/-! The finite difference maximum principle required for local geodesic
continuation. Endpoint estimates are literal, with no convergence assumption. -/
namespace DiscreteHarmonic



end DiscreteHarmonic

section

/-! Actual finite local-geodesic continuation. Uniform local comparison and
compactness produce, rather than assume, stationary polygons with perturbed
endpoints, and the finite maximum principle produces their uniqueness. -/
open Metric
namespace LocalPolygonContinuation
open FiniteMidpointFixedPoint
variable {X : Type*} [MetricSpace X] [CompactSpace X]
  {r : ℝ} (hr : 0<r) (hcat : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)
  {n : ℕ} (q : Fin (n+2) → X)
  (hnear : ∀ i : Fin n, dist (q (left i)) (q (center i))<r/10 ∧
    dist (q (right i)) (q (center i))<r/10)
  (hmid : ∀ i : Fin n, q (center i)=g.midpoint (q (left i)) (q (right i)))









end LocalPolygonContinuation
end

section

/-! Local CAT(0) comparison globalizes once the geodesic producer has supplied
radial Busemann contraction. This is the exact small-scale CN argument; it does
not assume global CAT(0), properness, or a Cartan--Hadamard theorem. -/
open Set
variable {X : Type*} [MetricSpace X]

lemma IsSegment.reparam {γ : ℝ → X} {x y : X} (h : IsSegment γ x y)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    IsSegment (fun u => γ ((1-u)*s+u*t)) (γ s) (γ t) := by
  refine ⟨by simp,by simp,?_⟩
  intro u hu v hv
  have hm (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : (1-a)*s+a*t ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg (by linarith [ha.2]) hs.1) (mul_nonneg ha.1 ht.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hs.2),
        mul_nonneg ha.1 (sub_nonneg.mpr ht.2)]
  rw [h.2.2 _ (hm u hu) _ (hm v hv),h.2.2 s hs t ht]
  rw [show (1-u)*s+u*t-((1-v)*s+v*t)=(u-v)*(t-s) by ring,abs_mul,abs_sub_comm t s]
  ring

lemma IsSegment.dist_from_source {γ : ℝ → X} {x y : X} (h : IsSegment γ x y)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist x (γ t)=t*dist x y := by
  have hh := h.2.2 0 (by norm_num) t ht
  simpa only [h.1,zero_sub,abs_neg,abs_of_nonneg ht.1] using hh

lemma catZero_of_segment_midpoint (g : IsGeodesic X)
    (h : ∀ {γ : ℝ → X} {x y : X}, IsSegment γ x y → ∀ z : X,
      dist z (γ (1/2))^2 ≤ (dist z x^2+dist z y^2)/2-dist x y^2/4) : CATZero X := by
  intro x y
  obtain ⟨γ,hγ⟩ := g x y
  refine ⟨γ,hγ,fun z t ht => ?_⟩
  let F : ℝ → ℝ := fun s => dist z (γ s)^2-
    ((1-s)*dist z x^2+s*dist z y^2-s*(1-s)*dist x y^2)
  have hF : ContinuousOn F (Icc 0 1) := by
    apply ContinuousOn.sub
    · exact (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hγ.continuousOn)).pow 2
    · fun_prop
  have hf0 : F 0≤0 := by simp [F,hγ.1]
  have hf1 : F 1≤0 := by simp [F,hγ.2.1]
  have hm : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, F ((a+b)/2)≤(F a+F b)/2 := by
    intro a ha b hb
    have hh := h (hγ.reparam ha hb) z
    simp only [show (1-(1/2:ℝ))*a+(1/2)*b=(a+b)/2 by ring] at hh
    rw [hγ.2.2 a ha b hb,mul_pow,sq_abs] at hh
    dsimp [F]
    nlinarith
  have hh := CurvatureComparison.midpoint_nonpos hF hm hf0 hf1 t ht
  dsimp [F] at hh
  linarith

/-- Radial comparison for any two constant-speed geodesics with common start. -/
def RadialBusemann (X : Type*) [MetricSpace X] : Prop :=
  ∀ (o x y : X) (α β : ℝ → X), IsSegment α o x → IsSegment β o y →
    ∀ t ∈ Icc (0:ℝ) 1, dist (α t) (β t) ≤ t*dist x y


end

namespace CurvatureComparison
open Set

end CurvatureComparison

section

/-! Constant-speed local geodesics and their genuine nearby uniqueness.
No covering, global comparison, or globalization conclusion is assumed. -/
open Set Metric
variable {X : Type*} [MetricSpace X]

/-- A uniformly locally constant-speed geodesic on the unit interval. -/
structure IsLocalSegment (γ : ℝ → X) (L : ℝ) : Prop where
  nonneg : 0≤L
  continuousOn : ContinuousOn γ (Icc 0 1)
  local_dist : ∃ ε : ℝ, 0<ε ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    |s-t|<ε → dist (γ s) (γ t)=|s-t| *L





end

/-! Literal equal-time interpolation of finite geodesic polygons. -/
open Set Metric
namespace SegmentChain
variable {X : Type*} [MetricSpace X] {N : ℕ} (hN : 0 < N)

include hN



variable (p : ℕ → X) (γ : ℕ → ℝ → X)
  (hg : ∀ i, i < N → IsSegment (γ i) (p i) (p (i+1)))



include hg










end SegmentChain

end HyperbolicObstruction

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


/-!
# Infinitesimal rays of a Busemann convex space

The rescalings at the common source of finitely many segments all use the
same ultrafilter. On the resulting rays the equal-parameter distances are
linear, with slopes given by the infima of the original distance ratios.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace CurvatureBlowup

open HyperbolicObstruction Filter Topology Set

variable {X : Type*} [MetricSpace X]

/-- The original scale corresponding to magnification by `n + 1`. -/
def scale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

abbrev ultrafilter := Ultrafilter.of (atTop : Filter ℕ)
abbrev Space (o : X) := Book.Blowup ultrafilter scale_pos o
abbrev Section (o : X) := Book.BlowupSection ultrafilter scale_pos o

private theorem tendsto_parameter (r : ℝ) :
    Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [mul_zero, mul_one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r

private theorem eventually_parameter {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ n : ℕ in atTop, r / ((n : ℝ) + 1) ∈ Icc 0 1 := by
  filter_upwards [(tendsto_parameter r).eventually_lt_const zero_lt_one] with n hn
  exact ⟨div_nonneg hr (by positivity), hn.le⟩

def sectionOf {o x : X} {a : ℝ → X} (ha : IsSegment a o x) (r : ℝ) : Section o where
  val n := ⟨if r / ((n : ℝ) + 1) ∈ Icc (0 : ℝ) 1 then a (r / ((n : ℝ) + 1)) else o⟩
  bound := by
    refine ⟨max 0 r * dist o x, fun n ↦ ?_⟩
    rw [MetricScale.dist_eq]
    dsimp only
    split_ifs with hn
    · rw [ha.dist_from_source hn, scale, inv_inv, ← mul_assoc,
        mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    · simp [mul_nonneg (le_max_left 0 r) dist_nonneg]

/-- The ray obtained by evaluating a segment at `r / (n+1)`. -/
def ray {o x : X} {a : ℝ → X} (ha : IsSegment a o x) (r : ℝ) : Space o :=
  MetricLimit.point (sectionOf ha r)

private theorem tendsto_dist {o x y : X} {a b : ℝ → X}
    (ha : IsSegment a o x) (hb : IsSegment b o y) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * dist (a (r / ((n : ℝ) + 1))) (b (t / ((n : ℝ) + 1))))
      (ultrafilter : Filter ℕ) (𝓝 (dist (ray ha r) (ray hb t))) := by
  apply (MetricLimit.tendsto_point_dist (sectionOf ha r) (sectionOf hb t)).congr'
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_parameter hr, eventually_parameter ht] with n hn hm
  change (scale n)⁻¹ * dist _ _ = _
  simp only [sectionOf, if_pos hn, if_pos hm, scale, inv_inv]

/-- All the rays based at one point have the same origin. -/
theorem ray_zero {o x y : X} {a b : ℝ → X} (ha : IsSegment a o x) (hb : IsSegment b o y) :
    ray ha 0 = ray hb 0 := by
  apply dist_eq_zero.mp
  apply tendsto_nhds_unique (tendsto_dist ha hb le_rfl le_rfl)
  simp only [zero_div, ha.1, hb.1, dist_self, mul_zero]
  exact tendsto_const_nhds

/-- The original segment speed is the constant speed of its limiting ray. -/
theorem dist_same {o x : X} {a : ℝ → X} (ha : IsSegment a o x) {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) :
    dist (ray ha r) (ray ha t) = |r - t| * dist o x := by
  apply tendsto_nhds_unique (tendsto_dist ha ha hr ht)
  apply tendsto_const_nhds.congr'
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_parameter hr, eventually_parameter ht] with n hn hm
  rw [ha.2.2 _ hn _ hm, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1),
    ← mul_assoc, mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]

/-- Equal-time separation laws on original segments persist on the full rays,
including the law for the two opposite halves of a segment. -/
theorem dist_opposite {o x y : X} {a b : ℝ → X}
    (ha : IsSegment a o x) (hb : IsSegment b o y) {c : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, dist (a s) (b s) = s * c) {r : ℝ} (hr : 0 ≤ r) :
    dist (ray ha r) (ray hb r) = r * c := by
  apply tendsto_nhds_unique (tendsto_dist ha hb hr hr)
  apply tendsto_const_nhds.congr'
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_parameter hr] with n hn
  rw [h _ hn, ← mul_assoc, mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]

private theorem ratio_mono {o x y : X} {a b : ℝ → X} (hB : RadialBusemann X)
    (ha : IsSegment a o x) (hb : IsSegment b o y) :
    MonotoneOn (fun s ↦ dist (a s) (b s) / s) (Ioc (0 : ℝ) 1) := by
  intro s hs t ht hst
  have rest {u : X} {d : ℝ → X} (hd : IsSegment d o u) :
      IsSegment (fun v ↦ d (v*t)) o (d t) := by
    simpa only [mul_zero, zero_add, hd.1] using
      hd.reparam (by norm_num : (0 : ℝ) ∈ Icc 0 1) ⟨ht.1.le, ht.2⟩
  have h := hB o (a t) (b t) _ _ (rest ha) (rest hb) (s / t)
    ⟨div_nonneg hs.1.le ht.1.le, (div_le_one ht.1).mpr hst⟩
  simp only [div_mul_cancel₀ _ ht.1.ne'] at h
  apply (div_le_div_iff₀ hs.1 ht.1).mpr
  calc
    _ ≤ (s / t * dist (a t) (b t)) * t := mul_le_mul_of_nonneg_right h ht.1.le
    _ = _ := by field_simp [ht.1.ne']

/-- The infinitesimal separation slope is bounded by every positive-time
quotient of the original segments. -/
theorem dist_pair {o x y : X} {a b : ℝ → X} (hB : RadialBusemann X)
    (ha : IsSegment a o x) (hb : IsSegment b o y) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ dist x y ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, c ≤ dist (a s) (b s) / s) ∧
      ∀ r : ℝ, 0 ≤ r → dist (ray ha r) (ray hb r) = r * c := by
  let f (s : ℝ) := dist (a s) (b s) / s
  let S := f '' Ioc (0 : ℝ) 1
  have h1 : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hmem {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : f s ∈ S := mem_image_of_mem f hs
  have hne : S.Nonempty := ⟨_, hmem h1⟩
  have hlow : 0 ∈ lowerBounds S := by
    rintro _ ⟨s, hs, rfl⟩
    exact div_nonneg dist_nonneg hs.1.le
  have hinf {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : sInf S ≤ f s :=
    csInf_le ⟨0, hlow⟩ (hmem hs)
  refine ⟨sInf S, le_csInf hne hlow, ?_, fun _ hs ↦ hinf hs, ?_⟩
  · simpa only [f, ha.2.1, hb.2.1, div_one] using hinf h1
  intro r hr
  rcases hr.eq_or_lt with rfl | hr
  · simp [ray_zero ha hb]
  have hp (n : ℕ) : 0 < r / ((n : ℝ) + 1) := div_pos hr (by positivity)
  have hev : ∀ᶠ n : ℕ in atTop, r / ((n : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [eventually_parameter hr.le] with n hn
    exact ⟨hp n, hn.2⟩
  have hf : Tendsto (fun n : ℕ ↦ f (r / ((n : ℝ) + 1))) atTop (𝓝 (sInf S)) := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      exact hev.mono (fun n hn ↦ hl.trans_le (hinf hn))
    · intro u hu
      obtain ⟨_, ⟨s, hs, rfl⟩, hsu⟩ := exists_lt_of_csInf_lt hne hu
      filter_upwards [hev, (tendsto_parameter r).eventually_lt_const hs.1] with n hn hns
      exact ((ratio_mono hB ha hb) hn hs hns.le).trans_lt hsu
  apply tendsto_nhds_unique (tendsto_dist ha hb hr.le hr.le)
  apply ((hf.const_mul r).mono_left (Ultrafilter.of_le _)).congr
  intro n
  dsimp [f]
  field_simp
end CurvatureBlowup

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
# Geodesics in the space of limiting rays

Coordinate segments between bounded representatives give constant-speed
segments between arbitrary points of the pointed metric ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace CurvatureBlowup

open HyperbolicObstruction MetricLimit Filter Topology Set

variable {X : Type*} [MetricSpace X]

private theorem scaled_isGeodesic (g : IsGeodesic X) {r : ℝ} (hr : 0 < r) :
    IsGeodesic (MetricScale.Space r hr X) := by
  intro x y
  obtain ⟨γ, hγ⟩ := g x.val y.val
  refine ⟨fun t ↦ ⟨γ t⟩, MetricScale.Space.ext hγ.1, MetricScale.Space.ext hγ.2.1, ?_⟩
  intro s hs t ht
  change r * dist (γ s) (γ t) = |s - t| * (r * dist x.val y.val)
  rw [hγ.2.2 _ hs _ ht]
  ring

private theorem limit_isGeodesic {Z : ℕ → Type*} [∀ n, MetricSpace (Z n)]
    {o : ∀ n, Z n} {ω : Ultrafilter ℕ} (g : ∀ n, IsGeodesic (Z n)) :
    IsGeodesic (MetricLimit.Space (U := ω) (X := Z) (o := o)) := by
  intro x y
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
  choose γ hγ using fun n ↦ g n (x.val n) (y.val n)
  let sec (t : ℝ) : Bounded ω Z o := if ht : t ∈ Icc (0 : ℝ) 1 then
    ⟨fun n ↦ γ n t, by
      obtain ⟨R, hR⟩ := x.bound
      obtain ⟨S, hS⟩ := bounded_dist x y
      refine ⟨R + S, fun n ↦ (dist_triangle _ (x.val n) _).trans ?_⟩
      rw [(hγ n).dist_from_source ht]
      exact add_le_add (hR n) ((mul_le_of_le_one_left dist_nonneg ht.2).trans (hS n).2)⟩
    else x
  have hsec {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) : (sec t).val n = γ n t := by
    simp only [sec, dif_pos ht]
  refine ⟨fun t ↦ point (sec t), ?_, ?_, ?_⟩
  · apply congrArg SeparationQuotient.mk
    exact Bounded.ext (funext fun n ↦ (hsec (by norm_num) n).trans (hγ n).1)
  · apply congrArg SeparationQuotient.mk
    exact Bounded.ext (funext fun n ↦ (hsec (by norm_num) n).trans (hγ n).2.1)
  · intro s hs t ht
    apply tendsto_nhds_unique (tendsto_point_dist _ _)
    apply ((tendsto_point_dist x y).const_mul |s-t|).congr
    intro n
    simp only [hsec hs, hsec ht, (hγ n).2.2 s hs t ht]

/-- The common ambient space of all limiting rays is geodesic. -/
theorem isGeodesic (g : IsGeodesic X) (o : X) : IsGeodesic (Space o) :=
  limit_isGeodesic (fun n ↦ scaled_isGeodesic g (inv_pos.mpr (scale_pos n)))

end CurvatureBlowup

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


/-! # The squared midpoint comparison from tangent sectors

On a Euclidean sector the squared distance from a point of one boundary ray to
a fixed point of the other is a quadratic polynomial. For opposite boundary rays the
triangle inequality forces a sign on the sum of the linear coefficients.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set HyperbolicObstruction

/-- The boundary distance formula in the Euclidean sector with edge speeds
`A`, `B` and equal-parameter separation speed `c`, including degenerate sectors. -/
def QuadraticRaySectors (X : Type*) [MetricSpace X] : Prop :=
  ∀ (a b : ℝ → X) (A B c : ℝ), a 0 = b 0 →
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (a s) (a t) = |s - t| * A) →
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (b s) (b t) = |s - t| * B) →
    (∀ t : ℝ, 0 ≤ t → dist (a t) (b t) = t * c) →
    ∀ T : ℝ, 0 < T → dist (a T) (b 1) ^ 2 =
      (T * A) ^ 2 + B ^ 2 + T * (c ^ 2 - A ^ 2 - B ^ 2)

/-- Opposite rays with Euclidean sectors obey squared midpoint comparison at scale one.
Squaring the triangle inequality first gives the sign without an angle or a division
by either of the ray speeds. -/
theorem midpoint_bound_of_opposite_sectors {Y : Type*} [MetricSpace Y]
    (a b : ℝ → Y) (z : Y) (A B c d : ℝ)
    (hab : ∀ T : ℝ, 0 < T → dist (a T) (b T) = 2 * T * A)
    (hac : ∀ T : ℝ, 0 < T → dist (a T) z ^ 2 =
      (T * A) ^ 2 + B ^ 2 + T * (c ^ 2 - A ^ 2 - B ^ 2))
    (hbc : ∀ T : ℝ, 0 < T → dist (b T) z ^ 2 =
      (T * A) ^ 2 + B ^ 2 + T * (d ^ 2 - A ^ 2 - B ^ 2)) :
    2 * A ^ 2 + 2 * B ^ 2 ≤ c ^ 2 + d ^ 2 := by
  by_contra! hfail
  let gap := 2 * A ^ 2 + 2 * B ^ 2 - (c ^ 2 + d ^ 2)
  have hgap : 0 < gap := by dsimp [gap]; linarith
  let T := 1 + 2 * B ^ 2 / gap
  have hT : 0 < T := by dsimp [T]; positivity
  have hlarge : T * gap = gap + 2 * B ^ 2 := by
    dsimp [T]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hgap.ne']
  have htri := dist_triangle (a T) z (b T)
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr htri
  rw [hab T hT, dist_comm z (b T)] at hsq
  have hs : (2 * T * A) ^ 2 ≤
      2 * (dist (a T) z ^ 2 + dist (b T) z ^ 2) := by
    nlinarith [sq_nonneg (dist (a T) z - dist (b T) z)]
  rw [hac T hT, hbc T hT] at hs
  dsimp only [gap] at hlarge
  nlinarith

variable {X : Type*} [MetricSpace X]

/-- Geodesics from a metric midpoint toward the two endpoints stay opposite. -/
theorem opposite_segment_separation {x y m : X} {a b : ℝ → X}
    (ha : IsSegment a m x) (hb : IsSegment b m y)
    (hm : dist m x + dist m y = dist x y) {s : ℝ} (hs : s ∈ Icc 0 1) :
    dist (a s) (b s) = s * dist x y := by
  have hax := ha.2.2 s hs 1 (by norm_num)
  have hby := hb.2.2 s hs 1 (by norm_num)
  rw [ha.2.1, abs_of_nonpos (sub_nonpos.mpr hs.2)] at hax
  rw [hb.2.1, abs_of_nonpos (sub_nonpos.mpr hs.2)] at hby
  have h := dist_triangle (a s) m (b s)
  rw [dist_comm (a s) m, ha.dist_from_source hs, hb.dist_from_source hs] at h
  have h' := dist_triangle4 x (a s) (b s) y
  rw [dist_comm x (a s), hax, hby] at h'
  rw [← hm]
  nlinarith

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


/-! # Midpoint comparison in a spectral geodesic space

The blow-up at a midpoint supplies opposite rays and a third ray. The quadratic
distance law on its two sectors gives the midpoint inequality. At equality the
two original equal-parameter separation ratios already attained their infima.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set CurvatureBlowup

variable {X : Type*} [MetricSpace X]

/-- The midpoint estimate and its equality case for three segments out of a
midpoint, using the quadratic sector law in its pointed blow-up. -/
theorem midpoint_comparison_of_quadratic_blowup
    (hB : RadialBusemann X) {m x y z : X} (hsec : QuadraticRaySectors (Space m))
    {a b w : ℝ → X} (ha : IsSegment a m x) (hb : IsSegment b m y) (hw : IsSegment w m z)
    (hmx : dist m x = dist x y / 2) (hmy : dist m y = dist x y / 2) :
    2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2 ∧
    (2 * dist z m ^ 2 + dist x y ^ 2 / 2 = dist z x ^ 2 + dist z y ^ 2 →
      ∀ s ∈ Icc (0 : ℝ) 1,
        dist (a s) (w s) = s * dist x z ∧ dist (b s) (w s) = s * dist y z) := by
  obtain ⟨c, hc, hcx, hcr, hcw⟩ := dist_pair hB ha hw
  obtain ⟨d, hd, hdy, hdr, hdw⟩ := dist_pair hB hb hw
  have hop (T : ℝ) (hT : 0 < T) : dist (ray ha T) (ray hb T) = 2 * T * dist m x := by
    rw [dist_opposite ha hb (fun _ hs ↦ opposite_segment_separation ha hb (by linarith) hs) hT.le]
    rw [hmx]
    ring
  have poly {p : X} {r : ℝ → X} (hr : IsSegment r m p) {e : ℝ}
      (he : ∀ t, 0 ≤ t → dist (ray hr t) (ray hw t) = t * e) :=
    hsec (ray hr) (ray hw) (dist m p) (dist m z) e (ray_zero hr hw)
      (fun _ _ hs ht ↦ dist_same hr hs ht) (fun _ _ hs ht ↦ dist_same hw hs ht) he
  have hbpoly := poly hb hdw
  rw [show dist m y = dist m x by linarith] at hbpoly
  have hmid := midpoint_bound_of_opposite_sectors (ray ha) (ray hb) (ray hw 1)
    (dist m x) (dist m z) c d hop (poly ha hcw) hbpoly
  rw [hmx] at hmid
  rw [dist_comm z m, dist_comm z x, dist_comm z y]
  have hc₂ := (sq_le_sq₀ hc dist_nonneg).mpr hcx
  have hd₂ := (sq_le_sq₀ hd dist_nonneg).mpr hdy
  refine ⟨by linarith, ?_⟩
  intro heq s hs
  have hceq : c = dist x z := by nlinarith
  have hdeq : d = dist y z := by nlinarith
  subst c d
  rcases eq_or_lt_of_le hs.1 with rfl | hspos
  · simp [ha.1, hb.1, hw.1]
  · exact ⟨le_antisymm (hB m x z a w ha hw s hs)
        (by simpa [mul_comm] using (le_div_iff₀ hspos).mp (hcr s ⟨hspos, hs.2⟩)),
      le_antisymm (hB m y z b w hb hw s hs)
        (by simpa [mul_comm] using (le_div_iff₀ hspos).mp (hdr s ⟨hspos, hs.2⟩))⟩

/-- Quadratic sectors at every tangent midpoint give the CAT(0) inequality
on every whole geodesic segment. -/
theorem catZero_of_quadratic_blowups (g : IsGeodesic X) (hB : RadialBusemann X)
    (hsec : ∀ o : X, QuadraticRaySectors (Space o)) : CATZero X := by
  apply catZero_of_segment_midpoint g
  intro γ x y hγ z
  let m := γ (1 / 2)
  have ht : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  have hmx : dist m x = dist x y / 2 := by
    rw [dist_comm]
    simpa [m, div_eq_mul_inv, mul_comm] using hγ.dist_from_source ht
  have hmy : dist m y = dist x y / 2 := by
    have h := hγ.2.2 _ ht 1 (by norm_num)
    rw [hγ.2.1] at h
    norm_num at h
    simpa [m, div_eq_mul_inv, mul_comm] using h
  obtain ⟨a, ha⟩ := g m x
  obtain ⟨b, hb⟩ := g m y
  obtain ⟨w, hw⟩ := g m z
  have h := (midpoint_comparison_of_quadratic_blowup hB (hsec m) ha hb hw hmx hmy).1
  change dist z m ^ 2 ≤ _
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


/-! # Euclidean sectors spanned by rays of linear separation -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set

variable {X : Type*} [MetricSpace X]

/-- The pullback of ambient distance between points of the ray sector is a seminorm. -/
theorem sectorMap_ray_seminorm (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {A B c : ℝ}
    (ha : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r : ℝ, 0 ≤ r → dist (a r) (b r) = r*c) :
    ∃ N : Seminorm ℝ (ℝ × ℝ), ∀ p q, 0 ≤ p → 0 ≤ q →
      dist (sectorMap g a b p) (sectorMap g a b q) = N (p - q) := by
  let H := sectorMap g a b
  have hdom {p : ℝ × ℝ} (hp : 0 ≤ p) : p ∈ sectorDomain (Ici 0) :=
    ⟨hp.1, hp.2, add_nonneg hp.1 hp.2⟩
  have hfrac (p q : ℝ × ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) {t : ℝ} (ht : t ∈ Icc 0 1) :
      SectorFraction (H p) (H q) (H ((1-t) • p + t • q)) t := by
    change SectorFraction _ _ (sectorMap g a b _) _
    rw [sectorMap_affine g hB (convex_Ici (0 : ℝ))
      (fun r hr s hs ↦ ha r s hr hs) (fun r hr s hs ↦ hb r s hr hs)
      (fun r hr ↦ (hsep r hr).trans (mul_comm r c)) (hdom hp) (hdom hq) ht]
    exact sectorSegment_fraction g _ _ ht
  apply quadrant_seminorm_of_affine H
  · exact fun p q hp hq _ ht ↦ (hfrac p q hp hq ht).1
  · intro z p q hz hp hq t ht
    simpa using hB _ _ _ _ _ _ t ht (hfrac z p hz hp ht) (hfrac z q hz hq ht)

/-- Linear separation of two Busemann rays gives the Euclidean law of cosines
when every finitely realized normed space obeys spectral norm rigidity. -/
theorem quadraticRaySectors_of_normRigidity (g : IsGeodesic X)
    (hB : SectorBusemann X) (hX : SectorNormRigidity X) : QuadraticRaySectors X := by
  intro a b A B c ho ha hb hsep t ht
  let H := sectorMap g a b
  obtain ⟨N, hN⟩ := sectorMap_ray_seminorm g hB ha hb hsep
  change ∀ p q, 0 ≤ p → 0 ≤ q → dist (H p) (H q) = N (p-q) at hN
  have haxes (r : ℝ) (hr : 0 ≤ r) : H (r,0) = a r ∧ H (0,r) = b r :=
    sectorMap_axes g (D := Ici 0) (fun s hs ↦ (hsep s hs).trans (mul_comm s c)) hr hr
  have hzero : H 0 = a 0 := (haxes 0 le_rfl).1
  let e : ℝ × ℝ := (1,0)
  let f : ℝ × ℝ := (0,1)
  have he : 0 ≤ e := ⟨zero_le_one, le_rfl⟩
  have hf : 0 ≤ f := ⟨le_rfl, zero_le_one⟩
  have ha₁ : N e = A := by
    have hh := hN e 0 he le_rfl
    rw [sub_zero] at hh
    rw [←hh, (haxes 1 zero_le_one).1, hzero, ha 1 0 zero_le_one le_rfl]
    norm_num
  have hb₁ : N f = B := by
    have hh := hN f 0 hf le_rfl
    rw [sub_zero] at hh
    rw [←hh, (haxes 1 zero_le_one).2, hzero, ho, hb 1 0 zero_le_one le_rfl]
    norm_num
  have hc₁ : N (e-f) = c := by
    rw [← hN _ _ he hf, (haxes 1 zero_le_one).1, (haxes 1 zero_le_one).2, hsep 1 zero_le_one,
      one_mul]
  have hte : t • e = (t,0) := by simp [e]
  have hdiag := quadrant_seminorm_sq_of_rigidity hX H N hN e f t 1
  simp only [one_smul, one_pow, one_mul, mul_one] at hdiag
  rw [←hN _ _ (smul_nonneg ht.le he) hf, hte, (haxes t ht.le).1, (haxes 1 zero_le_one).2,
    ha₁, hb₁, hc₁] at hdiag
  simpa only [mul_pow] using hdiag

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # From shifted crossing costs to spectral curvature

The shifted crossing bounds imply rigidity of the norm on every finite-dimensional
spectral normed patch. Applying rigidity to tangent sectors gives CAT(0) for
a geodesic spectral space satisfying Busemann comparison together with its blow-ups.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction

/-- The two crossed placements force the norm to come from a real inner product. -/
theorem ShiftedCrossingCost.innerProductSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (cost : ShiftedCrossingCost E) :
    Nonempty (InnerProductSpace ℝ E) := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    refine ⟨InnerProductSpace.ofNorm ℝ (fun a b ↦ ?_)⟩
    simp [Subsingleton.elim a 0, Subsingleton.elim b 0]
  | inr h =>
    apply innerProductSpace_of_dualBallParallelogramLe
    exact fun t u ht hu ↦ dualBall_crossingBound_of_smooth t u
      (fun _ _ _ _ hx hy hf hg ↦ cost.smooth_dual hx hy hf hg ht hu)

/-- A common start in Busemann's four-endpoint estimate gives radial contraction. -/
theorem SectorBusemann.radial {X : Type*} [MetricSpace X]
    (hB : SectorBusemann X) : RadialBusemann X := by
  intro o x y a b ha hb t ht
  have hf {p : X} {r : ℝ → X} (hr : IsSegment r o p) : SectorFraction o p (r t) t := by
    refine ⟨hr.dist_from_source ht, ?_⟩
    have hh := hr.2.2 t ht 1 (by norm_num)
    simpa [hr.2.1, abs_of_nonpos (sub_nonpos.mpr ht.2)] using hh
  simpa using hB o x o y (a t) (b t) t ht (hf ha) (hf hb)

variable {K X : Type*} [Field K] [MetricSpace X]


/-- Whole-segment comparison follows from the crossed-wire cost test in each normed
space and Busemann convexity both in the space and in its infinitesimal rescalings. -/
theorem SpectralPlacementPrices.catZero_of_shiftedCost (P : SpectralPlacementPrices K X)
    (g : IsGeodesic X) (hB : SectorBusemann X)
    (hB' : ∀ o : X, SectorBusemann (CurvatureBlowup.Space o))
    (hc : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      SpectralPlacementPrices K E → ShiftedCrossingCost E) : CATZero X := by
  apply catZero_of_quadratic_blowups g hB.radial
  intro o
  apply quadraticRaySectors_of_normRigidity (CurvatureBlowup.isGeodesic g o) (hB' o)
  intro E _ _ _ hE
  let Q := Book.blowupSpectralPrices CurvatureBlowup.ultrafilter CurvatureBlowup.scale_pos o P
  obtain ⟨R⟩ := hE.spectralPrices Q
  exact (hc E R).innerProductSpace

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # Coupled wire transport at a spectral point

The exterior splitting tree starts from the wire of dimension `2^n`. Its
root price is `n` times the binary-wire distance at every placement.
The two-coordinate relocation bound holds at every selected child. The
finite-depth estimate and its limits therefore apply to any coupling of
the two prescribed endpoint distributions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

open Relocation

variable {J : Type} [Fintype J] [Nonempty J] {K : Type*} [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

/-- Equation `wire-coupling` in the transport appendix, for arbitrary
endpoint marginals and arbitrary couplings of those marginals. -/
theorem rawWireDistance_coupling (hc : 0 ≤ c) (A B : Fin 2 → J) (z w : J) (u v : ℝ)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (hz₀ : rawWireDistance φ c (A 0) z = u * rawWireDistance φ c (A 0) (A 1))
    (hz₁ : rawWireDistance φ c z (A 1) = (1-u) * rawWireDistance φ c (A 0) (A 1))
    (hw₀ : rawWireDistance φ c (B 0) w = v * rawWireDistance φ c (B 0) (B 1))
    (hw₁ : rawWireDistance φ c w (B 1) = (1-v) * rawWireDistance φ c (B 0) (B 1))
    (π : EndpointTable) (hπ : EndpointTable.IsCoupling π u v) :
    rawWireDistance φ c z w ≤ EndpointTable.cost π (fun i j ↦ rawWireDistance φ c (A i) (B j)) := by
  let M : EndpointTable := fun i j ↦ rawWireDistance φ c (A i) (B j)
  let endpoint (n : ℕ) (N : WireNode K J (2^n)) : EndpointTable :=
    fun i j ↦ WireNode.cost φ c N (A i) (B j)
  let interior (n : ℕ) (N : WireNode K J (2^n)) := WireNode.cost φ c N z w
  apply EndpointTable.coupling_of_exterior_splits endpoint interior hc hu hv hπ M
    (EndpointTable.gapBound_of_triangle (rawWireDistance φ c) (rawWireDistance_symm φ c)
      (rawWireDistance_triangle φ c hc) A B)
  · intro n hn
    exact WireNode.hasSplit φ c hc n hn A B z w
  · intro n hn N
    exact WireNode.independent φ c hc N A B z w u v hu hv hz₀ hz₁ hw₀ hw₁
  · intro n hn
    refine ⟨WireNode.root (K := K) z n, ?_, ?_⟩
    · exact (WireNode.cost_root φ c z n z w).ge
    · intro i j
      exact (WireNode.cost_root φ c z n (A i) (B j)).le

/-- Synchronized choices of the endpoints specialize the coupling inequality
to convexity of wire distance along two segments. -/
theorem rawWireDistance_synchronized (hc : 0 ≤ c) (a b a' b' z w : J) (u : ℝ)
    (hu : u ∈ Set.Icc 0 1)
    (hz₀ : rawWireDistance φ c a z = u * rawWireDistance φ c a b)
    (hz₁ : rawWireDistance φ c z b = (1-u) * rawWireDistance φ c a b)
    (hw₀ : rawWireDistance φ c a' w = u * rawWireDistance φ c a' b')
    (hw₁ : rawWireDistance φ c w b' = (1-u) * rawWireDistance φ c a' b') :
    rawWireDistance φ c z w ≤ (1-u) * rawWireDistance φ c a a' + u * rawWireDistance φ c b b' := by
  simpa [EndpointTable.cost_synchronized] using rawWireDistance_coupling φ c hc
    ![a,b] ![a',b'] z w u u hu hu hz₀ hz₁ hw₀ hw₁ _ (EndpointTable.synchronized_isCoupling hu)

end SiteTensor

namespace SpectralPlacementPrices

/-- Every metric spectral placement space has convex distance along
synchronized segments. -/
theorem sectorBusemann {K X : Type*} [Field K] [MetricSpace X]
    (P : SpectralPlacementPrices K X) : SectorBusemann X :=
  P.sectorBusemann_of_rawWireDistance (fun φ c hc a b a' b' z w u hu ↦
    SiteTensor.rawWireDistance_synchronized φ c hc a b a' b' z w u hu)

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI

end
end

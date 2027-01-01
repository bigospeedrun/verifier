module

public import Mathlib
public import Submission.M92
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FinitePolyhedronDeck.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/EdgeChain.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/FinitePolyhedronMonodromy.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


namespace OAI

/-! The literal voltage cover has a free transitive deck action. This supplies
an actual quotient covering to Mathlib's monodromy theorems. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

def coordinate (e : v.TotalSpace) : G := e.snd

lemma totalSpace_ext {e f : v.TotalSpace} (h₁ : e.proj = f.proj)
    (h₂ : v.coordinate e = v.coordinate f) : e = f := by
  cases e with | mk a g =>
  cases f with | mk b h =>
  dsimp at h₁
  subst b
  congr

instance deckAction : MulAction G v.TotalSpace where
  smul g e := ⟨e.proj,g * v.coordinate e⟩
  one_smul e := v.totalSpace_ext rfl (one_mul (v.coordinate e))
  mul_smul g h e := v.totalSpace_ext rfl (mul_assoc g h (v.coordinate e))

@[simp] lemma deck_proj (g : G) (e : v.TotalSpace) : v.proj (g • e) = v.proj e := rfl
@[simp] lemma deck_coordinate (g : G) (e : v.TotalSpace) :
    v.coordinate (g • e) = g * v.coordinate e := rfl

lemma chart_deck (i : V) (g : G) (e : v.TotalSpace) :
    v.core.localTriv i (g • e) = ((v.core.localTriv i e).1,g * (v.core.localTriv i e).2) := by
  change (e.proj,(g * v.coordinate e) * v.value _ i) =
    (e.proj,g * (v.coordinate e * v.value _ i))
  rw [mul_assoc]
  rfl

instance deckContinuous : ContinuousConstSMul G v.TotalSpace where
  continuous_const_smul g := by
    apply continuous_iff_continuousAt.mpr
    intro e
    let i := v.core.indexAt e.proj
    let t := v.core.localTriv i
    have he : e.proj ∈ t.baseSet := v.core.mem_baseSet_at e.proj
    apply t.continuousAt_of_comp_left
    · exact v.core.continuous_proj.continuousAt
    · exact he
    · have ht : ContinuousAt t e := t.continuousAt (t.mem_source.mpr he)
      have hg : Continuous (fun a : G => g * a) := continuous_of_discreteTopology
      have hc := ht.fst.prodMk (hg.continuousAt.comp ht.snd)
      convert hc using 1
      funext z
      exact v.chart_deck i g z

lemma same_fiber_iff_orbit (e f : v.TotalSpace) :
    v.proj e = v.proj f ↔ e ∈ MulAction.orbit G f := by
  constructor
  · intro he
    refine ⟨v.coordinate e * (v.coordinate f)⁻¹,?_⟩
    apply v.totalSpace_ext
    · exact he.symm
    · rw [deck_coordinate,mul_assoc,inv_mul_cancel,mul_one]
  · rintro ⟨g,rfl⟩
    rfl

lemma disjoint_deck_neighborhood (e : v.TotalSpace) :
    ∃ U ∈ 𝓝 e, ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1 := by
  let t := v.core.localTriv (v.core.indexAt e.proj)
  have he : e ∈ t.source := t.mem_source.mpr (v.core.mem_baseSet_at e.proj)
  let U : Set v.TotalSpace := t.source ∩ (fun z => (t z).2) ⁻¹' {(t e).2}
  have hopen : IsOpen U := t.continuousOn.snd.isOpen_inter_preimage t.open_source (isOpen_discrete _)
  refine ⟨U,hopen.mem_nhds ⟨he,rfl⟩,?_⟩
  intro g hg
  obtain ⟨z,⟨y,hy,rfl⟩,hz⟩ := hg
  have hy' : (t y).2 = (t e).2 := hy.2
  have hz' : (t (g • y)).2 = (t e).2 := hz.2
  rw [chart_deck] at hz'
  change g * (t y).2 = (t e).2 at hz'
  rw [hy'] at hz'
  exact mul_right_cancel (hz'.trans (one_mul _).symm)

lemma isQuotientCoveringMap : IsQuotientCoveringMap v.proj G where
  toIsQuotientMap := v.isCoveringMap.isQuotientMap v.proj_surjective
  continuous_const_smul g := continuous_const_smul g
  apply_eq_iff_mem_orbit := v.same_fiber_iff_orbit _ _
  disjoint := v.disjoint_deck_neighborhood

end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end
end

section

@[expose] public section


namespace OAI

noncomputable section

open Set
namespace HyperbolicObstruction.FinitePolyhedron
variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

namespace EdgeChain
variable {K}
def append {a b c : V} : EdgeChain K a b → EdgeChain K b c → EdgeChain K a c
  | .nil _, q => q
  | .cons h p, q => .cons h (append p q)

def path {a b : V} : EdgeChain K a b → Path (vertex K a) (vertex K b)
  | .nil _ => .refl _
  | .cons h p => (edgePath K h).trans p.path

abbrev pathClass {a b : V} (p : EdgeChain K a b) :
    Path.Homotopic.Quotient (vertex K a) (vertex K b) := .mk p.path

@[simp] lemma pathClass_nil (a : V) : pathClass (.nil a : EdgeChain K a a) = .refl _ := rfl
@[simp] lemma pathClass_cons {a b c : V} (h : {a,b} ∈ K.faces) (p : EdgeChain K b c) :
    pathClass (.cons h p) = (Path.Homotopic.Quotient.mk (edgePath K h)).trans p.pathClass := rfl

@[simp] lemma pathClass_append {a b c : V} (p : EdgeChain K a b) (q : EdgeChain K b c) :
    (p.append q).pathClass = p.pathClass.trans q.pathClass := by
  induction p with
  | nil _ => simp [append]
  | cons h p ih => simp only [append,pathClass_cons,ih,Path.Homotopic.Quotient.trans_assoc]
end EdgeChain

/-- Normal form with one radial segment at each endpoint. -/
def EdgeTame {x y : Carrier K} (p : Path.Homotopic.Quotient x y) : Prop :=
  ∃ (a b : V) (ha : x ∈ openStar K a) (hb : y ∈ openStar K b) (c : EdgeChain K a b),
    p = (Path.Homotopic.Quotient.mk (starPath K a x ha)).symm.trans
      (c.pathClass.trans (Path.Homotopic.Quotient.mk (starPath K b y hb)))

lemma edgeTame_of_star {x y : Carrier K} (v : V) (p : Path x y)
    (hp : ∀ t, p t ∈ openStar K v) : EdgeTame K (.mk p) := by
  have hx : x ∈ openStar K v := p.source ▸ hp 0
  have hy : y ∈ openStar K v := p.target ▸ hp 1
  refine ⟨v,v,hx,hy,.nil v,?_⟩
  simp only [EdgeChain.pathClass_nil,Path.Homotopic.Quotient.refl_trans,
    ←Path.Homotopic.Quotient.mk_symm,←Path.Homotopic.Quotient.mk_trans]
  apply Path.Homotopic.Quotient.eq.mpr
  apply homotopic_in_star K v p _ hp
  intro t
  have ht := mem_range_self (f := (starPath K v x hx).symm.trans (starPath K v y hy)) t
  rw [Path.trans_range] at ht
  rcases ht with ⟨u,heq⟩|⟨u,heq⟩
  · rw [←heq]; exact starPath_mem K v x hx (unitInterval.symm u)
  · rw [←heq]; exact starPath_mem K v y hy u

lemma edgeTame_refl (x : Carrier K) : EdgeTame K (.refl x) := by
  obtain ⟨v,hv⟩ := exists_positive K x
  exact edgeTame_of_star K v (.refl x) (fun _ => hv)

lemma edgeTame_trans {x y z : Carrier K} {p : Path.Homotopic.Quotient x y}
    {q : Path.Homotopic.Quotient y z} (hp : EdgeTame K p) (hq : EdgeTame K q) :
    EdgeTame K (p.trans q) := by
  obtain ⟨a,b,ha,hb,c,rfl⟩ := hp
  obtain ⟨d,e,hd,he,f,rfl⟩ := hq
  refine ⟨a,e,ha,he,c.append (.cons (commonStar_edge K y hb hd) f),?_⟩
  have hbridge := Path.Homotopic.Quotient.eq.mpr (radial_bridge K y hb hd)
  change (Path.Homotopic.Quotient.mk (starPath K b y hb)).trans
    (Path.Homotopic.Quotient.mk (starPath K d y hd)).symm = _ at hbridge
  simp only [EdgeChain.pathClass_append,EdgeChain.pathClass_cons,
    Path.Homotopic.Quotient.trans_assoc]
  rw [←hbridge]
  simp only [Path.Homotopic.Quotient.trans_assoc]

theorem all_paths_edgeTame {x y : Carrier K} (p : Path x y) : EdgeTame K (.mk p) :=
  PathLocalToGlobal.of_open_cover (fun _ _ => EdgeTame K) (openStar K)
    (openStar_isOpen K) (exists_positive K) (edgeTame_refl K)
    (fun hp hq => edgeTame_trans K hp hq)
    (fun index {_ _} path hypothesis => edgeTame_of_star K index path hypothesis) p

lemma vertex_in_openStar {a b : V} (h : vertex K a ∈ openStar K b) : a = b := by
  by_contra hn
  have he : b ≠ a := Ne.symm hn
  change 0 < (vertex K a).val b at h
  simp [vertex,he] at h

@[simp] lemma starPath_self (a : V) (h : vertex K a ∈ openStar K a) :
    starPath K a (vertex K a) h = Path.refl (vertex K a) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  exact AffineMap.lineMap_same_apply _ _

/-- Every actual continuous path between vertices has a finite edge-chain
representative, with the same endpoints and in its actual homotopy class. -/
theorem edgePath_representative {a b : V} (p : Path (vertex K a) (vertex K b)) :
    ∃ c : EdgeChain K a b, p.Homotopic c.path := by
  obtain ⟨x,y,hx,hy,c,hc⟩ := all_paths_edgeTame K p
  have ha := vertex_in_openStar K hx
  have hb := vertex_in_openStar K hy
  subst x; subst y
  refine ⟨c,Path.Homotopic.Quotient.eq.mp ?_⟩
  have hr : (Path.Homotopic.Quotient.refl (vertex K a)).symm = .refl _ := rfl
  simpa only [starPath_self, Path.Homotopic.Quotient.mk_refl, hr,
    Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_refl] using hc

end HyperbolicObstruction.FinitePolyhedron
end

end OAI

end
end

section

@[expose] public section


namespace OAI

/-! Actual path-homotopy invariance of edge voltages, obtained from the
constructed covering and its literal charts. -/
noncomputable section

open scoped Topology
open Set
namespace HyperbolicObstruction.FinitePolyhedron.Voltage
variable {V : Type*} [Fintype V] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {G : Type*} [Group G]
  [TopologicalSpace G] [DiscreteTopology G] (v : Voltage K G)

def inChart (a : V) (x : Carrier K) (g : G) : v.TotalSpace :=
  (v.core.localTriv a).toOpenPartialHomeomorph.symm (x,g)

@[simp] lemma inChart_proj (a : V) (x : Carrier K) (g : G) :
    v.proj (v.inChart a x g) = x := rfl

@[simp] lemma inChart_coordinate (a : V) (x : Carrier K) (g : G) :
    v.coordinate (v.inChart a x g) = g * v.value a (v.core.indexAt x) := rfl

def chartFiber (a : V) (x : Carrier K) (g : G) : v.proj ⁻¹' {x} :=
  ⟨v.inChart a x g,rfl⟩

def vertexFiber (a : V) (g : G) : v.proj ⁻¹' {vertex K a} :=
  ⟨⟨vertex K a,g⟩,rfl⟩

lemma indexAt_vertex (a : V) : v.core.indexAt (vertex K a) = a :=
  (vertex_in_openStar K (v.core.mem_baseSet_at (vertex K a))).symm

@[simp] lemma chartFiber_vertex (a : V) (g : G) :
    v.chartFiber a (vertex K a) g = v.vertexFiber a g := by
  apply Subtype.ext
  apply v.totalSpace_ext
  · rfl
  · change g * v.value a (v.core.indexAt (vertex K a)) = g
    rw [indexAt_vertex,v.self,mul_one]

lemma chartFiber_change (x : Carrier K) {a b : V}
    (ha : x ∈ openStar K a) (hb : x ∈ openStar K b) (g : G) :
    v.chartFiber b x (g * v.value a b) = v.chartFiber a x g := by
  apply Subtype.ext
  apply v.totalSpace_ext
  · rfl
  change (g * v.value a b) * v.value b (v.core.indexAt x) = g * v.value a (v.core.indexAt x)
  rw [mul_assoc,v.triangle a b _ (triangle_of_positive K x ha hb (v.core.mem_baseSet_at x))]

def liftInChart {x y : Carrier K} (a : V) (p : Path x y)
    (hp : ∀ t, p t ∈ openStar K a) (g : G) :
    Path (v.inChart a x g) (v.inChart a y g) where
  toFun t := v.inChart a (p t) g
  continuous_toFun := (v.core.localTriv a).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    (p.continuous.prodMk continuous_const) (fun t => (v.core.localTriv a).mem_target.mpr (hp t))
  source' := by rw [p.source]
  target' := by rw [p.target]

lemma monodromy_inChart {x y : Carrier K} (a : V) (p : Path x y)
    (hp : ∀ t, p t ∈ openStar K a) (g : G) :
    v.isCoveringMap.monodromy (.mk p) (v.chartFiber a x g) = v.chartFiber a y g := by
  apply v.isCoveringMap.monodromy_eq_of_map_eq (.mk (v.liftInChart a p hp g))
  rfl

lemma monodromy_starPath (a : V) (x : Carrier K) (hx : x ∈ openStar K a) (g : G) :
    v.isCoveringMap.monodromy (.mk (starPath K a x hx)) (v.vertexFiber a g) =
      v.chartFiber a x g := by
  simpa only [chartFiber_vertex] using v.monodromy_inChart a (starPath K a x hx)
    (starPath_mem K a x hx) g

lemma monodromy_symm {x y : Carrier K} (p : Path.Homotopic.Quotient x y)
    (e : v.proj ⁻¹' {x}) :
    v.isCoveringMap.monodromy p.symm (v.isCoveringMap.monodromy p e) = e := by
  rw [←v.isCoveringMap.monodromy_trans_apply,Path.Homotopic.Quotient.trans_symm,
    v.isCoveringMap.monodromy_refl]
  rfl

/-- The midpoint lies in both endpoint stars, even for a collapsed edge. -/
def edgeMid {a b : V} (h : {a,b} ∈ K.faces) : Carrier K :=
  edgePath K h ⟨1/2,by norm_num,by norm_num⟩

lemma edgeMid_left {a b : V} (h : {a,b} ∈ K.faces) :
    edgeMid h ∈ openStar K a := by
  change 0 < (AffineMap.lineMap (vertex K a).val (vertex K b).val (1/2 : ℝ)) a
  rw [AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have ha : (vertex K a).val a = 1 := by simp [vertex]
  rw [ha]
  have hb := (vertex K b).property.1 a
  linarith

lemma edgeMid_right {a b : V} (h : {a,b} ∈ K.faces) :
    edgeMid h ∈ openStar K b := by
  change 0 < (AffineMap.lineMap (vertex K a).val (vertex K b).val (1/2 : ℝ)) b
  rw [AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hb : (vertex K b).val b = 1 := by simp [vertex]
  rw [hb]
  have ha := (vertex K a).property.1 b
  linarith

lemma monodromy_edge {a b : V} (h : {a,b} ∈ K.faces) (g : G) :
    v.isCoveringMap.monodromy (.mk (edgePath K h)) (v.vertexFiber a g) =
      v.vertexFiber b (g * v.value a b) := by
  let x : Carrier K := edgeMid h
  have ha : x ∈ openStar K a := edgeMid_left h
  have hb : x ∈ openStar K b := edgeMid_right h
  have hh := Path.Homotopic.Quotient.eq.mpr (radial_bridge K x ha hb)
  rw [←hh,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    v.isCoveringMap.monodromy_trans_apply,v.monodromy_starPath]
  rw [←v.chartFiber_change x ha hb g]
  rw [←v.monodromy_starPath b x hb (g * v.value a b),v.monodromy_symm]

namespace EdgeChain
variable {v} {a b : V}
def eval (v : Voltage K G) {a b : V} (p : FinitePolyhedron.EdgeChain K a b) : G := by
  induction p with
  | nil _ => exact 1
  | @cons a b c h q ih => exact v.value a b * ih

omit [Fintype V] [TopologicalSpace G] [DiscreteTopology G] in
@[simp] lemma eval_nil (a : V) : eval v (.nil a) = 1 := rfl
omit [Fintype V] [TopologicalSpace G] [DiscreteTopology G] in
@[simp] lemma eval_cons {a b c : V} (h : {a,b} ∈ K.faces) (q : FinitePolyhedron.EdgeChain K b c) :
    eval v (.cons h q) = v.value a b * eval v q := rfl

lemma monodromy (q : FinitePolyhedron.EdgeChain K a b) (g : G) :
    v.isCoveringMap.monodromy q.pathClass (v.vertexFiber a g) =
      v.vertexFiber b (g * eval v q) := by
  induction q generalizing g with
  | nil a => simp [FinitePolyhedron.EdgeChain.pathClass_nil,v.isCoveringMap.monodromy_refl]
  | cons h q ih =>
    rw [FinitePolyhedron.EdgeChain.pathClass_cons,v.isCoveringMap.monodromy_trans_apply,
      v.monodromy_edge,ih,eval_cons,mul_assoc]
end EdgeChain


end HyperbolicObstruction.FinitePolyhedron.Voltage
end

end OAI

end
end

module

public import Mathlib
public import Submission.M40
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/GraphGroupWalk.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/GraphWordFilling.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/Geometry/HyperbolicGroups/GraphSubstitution.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

@[expose] public section


namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.GraphGroupWalk
open SimpleGraph
variable {V H : Type*} {G : SimpleGraph V} [Group H]

def eval (c : G.Dart → H) {u v : V} (p : G.Walk u v) : H := (p.darts.map c).prod
@[simp] lemma eval_nil (c : G.Dart → H) (u : V) : eval c (.nil : G.Walk u u) = 1 := rfl
@[simp] lemma eval_cons (c : G.Dart → H) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    eval c (.cons h p) = c ⟨(u,v),h⟩ * eval c p := rfl
@[simp] lemma eval_append (c : G.Dart → H) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    eval c (p.append q) = eval c p * eval c q := by simp [eval]

lemma short_loop_eval (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    {u v : V} (h : G.Adj u v) (p : G.Walk v u) (hp : p.length + 1 < 3) :
    eval c (.cons h p) = 1 := by
  cases p with
  | nil => exact (h.ne rfl).elim
  | @cons v w u h' p =>
    have hp0 : p.length = 0 := by simp only [Walk.length_cons] at hp; omega
    have hn := Walk.length_eq_zero_iff.mp hp0
    cases hn
    have hh := hc ⟨(u,v),h⟩
    simp only [eval_cons,eval_nil,mul_one]
    rw [show c ⟨(v,u),h'⟩ = (c ⟨(u,v),h⟩)⁻¹ from hh,mul_inv_cancel]

/-- Noncommutative loop erasure. Killing all elementary cycles suffices;
commutativity, a commutator relation, or graph connectedness is not assumed. -/
theorem reduce_to_path (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    (hcycle : ∀ (u : V) (p : G.Walk u u), p.IsCycle → eval c p = 1)
    {u v : V} (p : G.Walk u v) :
    ∃ q : G.Walk u v, q.IsPath ∧ eval c p = eval c q := by
  classical
  induction p with
  | nil => exact ⟨.nil,Walk.IsPath.nil,rfl⟩
  | @cons u v w h p ih =>
    obtain ⟨q,hq,he⟩ := ih
    by_cases hu : u ∈ q.support
    · let a := q.takeUntil u hu
      let b := q.dropUntil u hu
      have hab : a.append b = q := q.take_spec hu
      have ha : a.IsPath := hq.takeUntil hu
      have hb : b.IsPath := hq.dropUntil hu
      have heab : eval c a * eval c b = eval c q := by rw [← eval_append,hab]
      have hz : eval c (Walk.cons h a) = 1 := by
        by_cases hlen : 3 ≤ a.length + 1
        · apply hcycle
          apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
          exact ⟨by simpa using ha,hlen⟩
        · exact short_loop_eval c hc h a (by omega)
      refine ⟨b,hb,?_⟩
      rw [eval_cons,he,← heab,← mul_assoc]
      change eval c (Walk.cons h a) * eval c b = eval c b
      rw [hz,one_mul]
    · exact ⟨.cons h q,hq.cons hu,by simp only [eval_cons,he]⟩

theorem closed_eval_one (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    (hcycle : ∀ (u : V) (p : G.Walk u u), p.IsCycle → eval c p = 1)
    {u : V} (p : G.Walk u u) : eval c p = 1 := by
  obtain ⟨q,hq,he⟩ := reduce_to_path c hc hcycle p
  have hn := Walk.isPath_iff_nil.mp hq
  cases hn
  exact he

lemma eval_reverse (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    {u v : V} (p : G.Walk u v) : eval c p.reverse = (eval c p)⁻¹ := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [Walk.reverse_cons,eval_append,ih]
    simp only [eval_cons,eval_nil,mul_one,mul_inv_rev]
    rw [show c ⟨(v,u),h.symm⟩ = (c ⟨(u,v),h⟩)⁻¹ from hc ⟨(u,v),h⟩]

/-- Route potentials under elementary-cycle relations. Only the chosen
routes, not a spanning-tree axiom, are needed. -/
theorem route_edge (c : G.Dart → H) (hc : ∀ d, c d.symm = (c d)⁻¹)
    (hcycle : ∀ (u : V) (p : G.Walk u u), p.IsCycle → eval c p = 1)
    {r u v : V} (p : G.Walk r u) (q : G.Walk r v) (h : G.Adj u v) :
    eval c p * c ⟨(u,v),h⟩ = eval c q := by
  have hz := closed_eval_one c hc hcycle (p.append ((Walk.cons h Walk.nil).append q.reverse))
  simp only [eval_append,eval_cons,eval_nil,mul_one,eval_reverse c hc] at hz
  exact mul_inv_eq_one.mp (by simpa only [mul_assoc] using hz)

end HyperbolicObstruction.GraphGroupWalk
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
namespace HyperbolicObstruction.GraphWordFilling
open SimpleGraph WordPictures
variable {V A : Type*} {G : SimpleGraph V}

def word (r : G.Dart → A × Bool) {u v : V} (p : G.Walk u v) : Word A := p.darts.map r
@[simp] lemma word_nil (r : G.Dart → A × Bool) (v : V) : word r (.nil : G.Walk v v) = [] := rfl
@[simp] lemma word_cons (r : G.Dart → A × Bool) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    word r (.cons h p) = r ⟨(u,v),h⟩ :: word r p := rfl
@[simp] lemma word_append (r : G.Dart → A × Bool) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : word r (p.append q) = word r p ++ word r q := by
  simp [word]
@[simp] lemma word_length (r : G.Dart → A × Bool) {u v : V} (p : G.Walk u v) :
    (word r p).length = p.length := by simp [word]

lemma short_filling (r : G.Dart → A × Bool)
    (hr : ∀ e, r e.symm = ((r e).1,!(r e).2)) (R : Set (Word A))
    {u v : V} (h : G.Adj u v) (p : G.Walk v u) (hp : p.length + 1 < 3) :
    Homotopy R (word r (.cons h p)) [] 0 := by
  apply Homotopy.free
  have hv : ∀ e : G.Dart, FreeGroup.mk [r e.symm] = (FreeGroup.mk [r e])⁻¹ := by
    intro e
    rw [hr]
    rfl
  have hh := GraphGroupWalk.short_loop_eval (fun e => FreeGroup.mk [r e]) hv h p hp
  have he {a b : V} (q : G.Walk a b) :
      FreeGroup.mk (word r q) = GraphGroupWalk.eval (fun e => FreeGroup.mk [r e]) q := by
    induction q with
    | nil => rfl
    | cons h q ih =>
      change FreeGroup.mk ([r ⟨_,h⟩] ++ word r q) = _
      rw [← FreeGroup.mul_mk,ih]
      rfl
  exact (he _).trans hh

/-- Quantitative noncommutative loop erasure. Each deleted elementary cycle
costs one, and each backtrack costs zero. The residual path pays for its own
length; no relator injection or distinct-letter assumption is needed. -/
theorem path_filling (r : G.Dart → A × Bool)
    (hr : ∀ e, r e.symm = ((r e).1,!(r e).2)) (R : Set (Word A))
    (hR : ∀ (u : V) (p : G.Walk u u), p.IsCycle → word r p ∈ R)
    {u v : V} (p : G.Walk u v) :
    ∃ (q : G.Walk u v) (a : ℕ), q.IsPath ∧
      Homotopy R (word r p) (word r q) a ∧ a + q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨.nil,0,Walk.IsPath.nil,WordPictures.Homotopy.refl _,by simp⟩
  | @cons u v w h p ih =>
    obtain ⟨q,a,hq,he,ha⟩ := ih
    have he' : Homotopy R (word r (.cons h p)) (word r (.cons h q)) a := by
      simpa only [List.nil_append,List.append_nil,List.singleton_append,word_cons] using
        he.contextual [r ⟨(u,v),h⟩] []
    by_cases hu : u ∈ q.support
    · let s := q.takeUntil u hu
      let t := q.dropUntil u hu
      have hst : s.append t = q := q.take_spec hu
      have hs : s.IsPath := hq.takeUntil hu
      have ht : t.IsPath := hq.dropUntil hu
      have hlen : s.length + t.length = q.length := by rw [← Walk.length_append,hst]
      obtain ⟨k,hk,hklen⟩ : ∃ k, Homotopy R (word r (.cons h s)) [] k ∧ k ≤ s.length + 1 := by
        by_cases hl : 3 ≤ s.length + 1
        · have hc : (Walk.cons h s).IsCycle :=
            Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hs,hl⟩
          refine ⟨1,?_,by omega⟩
          simpa only [List.nil_append,List.append_nil] using
            (Homotopy.move (Move.face [] [] _ (hR _ _ hc)))
        · exact ⟨0,short_filling r hr R h s (by omega),by omega⟩
      have hkt : Homotopy R (word r (.cons h q)) (word r t) k := by
        have hh := hk.contextual [] (word r t)
        simpa only [List.nil_append,← word_append,Walk.cons_append,hst] using hh
      refine ⟨t,a+k,ht,he'.trans hkt,?_⟩
      simp only [Walk.length_cons]
      omega
    · refine ⟨.cons h q,a,hq.cons hu,he',?_⟩
      simp only [Walk.length_cons]
      omega

/-- A closed graph walk of length L
has a disk derivation over its simple cycles using at most L relator disks. -/
theorem closed_filling (r : G.Dart → A × Bool)
    (hr : ∀ e, r e.symm = ((r e).1,!(r e).2)) (R : Set (Word A))
    (hR : ∀ (u : V) (p : G.Walk u u), p.IsCycle → word r p ∈ R)
    {u : V} (p : G.Walk u u) :
    ∃ a ≤ p.length, Homotopy R (word r p) [] a := by
  obtain ⟨q,a,hq,hh,ha⟩ := path_filling r hr R hR p
  have hn := Walk.isPath_iff_nil.mp hq
  cases hn
  exact ⟨a,by simpa using ha,hh⟩

end HyperbolicObstruction.GraphWordFilling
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
namespace HyperbolicObstruction.GraphWordFilling
open SimpleGraph
variable {V W A : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

lemma word_reverse (r : G.Dart → A × Bool)
    (hr : ∀ e, r e.symm = ((r e).1,!(r e).2)) {u v : V} (p : G.Walk u v) :
    word r p.reverse = FreeGroup.invRev (word r p) := by
  simp only [word,Walk.darts_reverse,List.map_reverse,List.map_map,FreeGroup.invRev]
  congr 1
  apply List.map_congr_left
  intro e he
  exact hr e

/-- Replace each oriented edge by a prescribed genuine edge-path. Endpoints
are enforced in the type, thereby preserving closedness exactly. -/
def expand (f : V → W) (r : ∀ {u v}, G.Adj u v → H.Walk (f u) (f v)) :
    {u v : V} → G.Walk u v → H.Walk (f u) (f v)
  | _,_,.nil => .nil
  | _,_,.cons h p => (r h).append (expand f r p)

lemma expand_length (f : V → W) (r : ∀ {u v}, G.Adj u v → H.Walk (f u) (f v))
    (L : ℕ) (hr : ∀ {u v} (h : G.Adj u v), (r h).length ≤ L)
    {u v : V} (p : G.Walk u v) : (expand f r p).length ≤ L * p.length := by
  induction p with
  | nil => simp [expand]
  | cons h p ih =>
    simp only [expand,Walk.length_append,Walk.length_cons,Nat.mul_add,Nat.mul_one]
    exact (Nat.add_le_add (hr h) ih).trans_eq (Nat.add_comm _ _)

lemma expand_word (f : V → W) (r : ∀ {u v}, G.Adj u v → H.Walk (f u) (f v))
    (l : H.Dart → A × Bool) {u v : V} (p : G.Walk u v) :
    word l (expand f r p) = p.darts.flatMap (fun e => word l (r e.adj)) := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [expand,word_append,ih,Walk.darts_cons,List.flatMap_cons]

end HyperbolicObstruction.GraphWordFilling
end
end

section

end
end

end OAI

end
end

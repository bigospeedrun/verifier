import Submission.M33
import Submission.M4
import Submission.M89
import Submission.M90
import Submission.M93
import Submission.M94
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierL2_Build_IPairsBase` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, pairs: forward rules with register equations

`IPR lim σ r e z`: `e` is safe in `σ`, has value `z` and reads only live cells; `ICR` the same for
tests. The statement rules hand the next state over as register and memory equations, so no
nested `Function.update` term builds up.
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

set_option linter.unusedSectionVars false

/-- Safe, with value `z`, reading live cells. -/
def IPR (lim : Limits) (σ : State) (r : Set ℤ) (e : Expr) (z : ℤ) : Prop :=
  e.Safe lim σ ∧ e.val σ = z ∧ OracleNativeExpressionReads σ r e

/-- A test that is safe, holds iff `t`, and reads only live cells. -/
def ICR (lim : Limits) (σ : State) (r : Set ℤ) (c : Cond) (t : Prop) : Prop :=
  c.Safe lim σ ∧ (c.Holds σ ↔ t) ∧ OracleNativeConditionReads σ r c

section Rules

variable {lim : Limits} {σ : State} {r : Set ℤ}

theorem IPR.var {x : ℕ} {z : ℤ} (h : σ.loc x = z) : IPR lim σ r (v x) z :=
  ⟨trivial,h,trivial⟩

theorem IPR.const {n : ℕ} (h : (n : ℤ) ≤ lim.word) : IPR lim σ r (k n) n :=
  ⟨h,rfl,trivial⟩

theorem IPR.add {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : |za+zb| ≤ lim.word) : IPR lim σ r (a +' b) (za+zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1,by simp only [Op.eval,a2,b2]; exact h⟩,by simp only [Expr.val,Op.eval,a2,b2],⟨a3,b3⟩⟩

theorem IPR.sub {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : |za-zb| ≤ lim.word) : IPR lim σ r (a -' b) (za-zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1,by simp only [Op.eval,a2,b2]; exact h⟩,by simp only [Expr.val,Op.eval,a2,b2],⟨a3,b3⟩⟩

theorem IPR.mul {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : |za*zb| ≤ lim.word) : IPR lim σ r (a *' b) (za*zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1,by simp only [Op.eval,a2,b2]; exact h⟩,by simp only [Expr.val,Op.eval,a2,b2],⟨a3,b3⟩⟩

theorem IPR.load {a : Expr} {z : ℕ} {w : ℤ} (ha : IPR lim σ r a z) (hz : z < lim.space)
    (hm : σ.mem z = w) (hl : (z : ℤ) ∈ r) : IPR lim σ r (M a) w := by
  obtain ⟨a1,a2,a3⟩ := ha
  refine ⟨⟨a1,?_⟩,?_,⟨a3,?_⟩⟩
  · rw [a2]; exact ⟨by positivity,by exact_mod_cast hz⟩
  · simp only [Expr.val,a2,Int.toNat_natCast,hm]
  · rw [a2]; exact hl

theorem IPR.mono {e : Expr} {z : ℤ} {r' : Set ℤ} (h : IPR lim σ r e z) (hr : r ⊆ r') :
    IPR lim σ r' e z :=
  ⟨h.1,h.2.1,h.2.2.mono hr⟩

theorem IPR.eq {e : Expr} {z z' : ℤ} (h : IPR lim σ r e z) (he : z = z') : IPR lim σ r e z' :=
  he ▸ h

/-- Natural-number forms. -/
theorem IPR.addN {a b : Expr} {za zb : ℕ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : ((za+zb : ℕ) : ℤ) ≤ lim.word) : IPR lim σ r (a +' b) ((za+zb : ℕ) : ℤ) := by
  have := IPR.add ha hb (by rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h)
  push_cast; exact this

theorem IPR.mulN {a b : Expr} {za zb : ℕ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : ((za*zb : ℕ) : ℤ) ≤ lim.word) : IPR lim σ r (a *' b) ((za*zb : ℕ) : ℤ) := by
  have := IPR.mul ha hb (by rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h)
  push_cast; exact this

theorem IPR.subN {a b : Expr} {za zb : ℕ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (hle : zb ≤ za) (h : (za : ℤ) ≤ lim.word) : IPR lim σ r (a -' b) ((za-zb : ℕ) : ℤ) := by
  have := IPR.sub ha hb (by rw [abs_of_nonneg (by omega)]; omega)
  rw [Nat.cast_sub hle]; exact this

theorem ICR.lt {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb) :
    ICR lim σ r (a <' b) (za < zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1⟩,by simp only [Cond.Holds,a2,b2],⟨a3,b3⟩⟩

theorem ICR.eq {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb) :
    ICR lim σ r (a =' b) (za = zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1⟩,by simp only [Cond.Holds,a2,b2],⟨a3,b3⟩⟩

theorem IPR.args {es : List Expr} {zs : List ℤ} (h : List.Forall₂ (IPR lim σ r) es zs) :
    (∀ e ∈ es, e.Safe lim σ) ∧ es.map (·.val σ) = zs ∧
      ∀ e ∈ es, OracleNativeExpressionReads σ r e := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨a1,a2,a3⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro e he; simp only [List.mem_cons] at he; rcases he with rfl|he; exact h.1; exact a1 e he
    · simp only [List.map_cons,h.2.1,a2]
    · intro e he; simp only [List.mem_cons] at he; rcases he with rfl|he; exact h.2.2; exact a3 e he

end Rules

section Stmts

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := e ; s`. -/
theorem IEnds.setI {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {z : ℤ} (he : IPR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      IEnds lim P d s σ' r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThen z he.1 he.2.1 he.2.2 hT
    (h _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl)

/-- `x := e` (last statement). -/
theorem IEnds.setLP {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop}
    {z : ℤ} (he : IPR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      Q σ' r) :
    IEnds lim P d (.set x e) σ r T Q := by
  refine IEnds.set he.1 he.2.2 hT ?_
  rw [he.2.1]
  exact h _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl

/-- `mem[a] := e ; s`. -/
theorem IEnds.storeI {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {b : ℕ} {z : ℤ} (ha : IPR lim σ r a (b : ℤ)) (he : IPR lim σ r e z)
    (hb : b < lim.space) (hT : a.cost+e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc = σ.loc → σ'.mem b = z → (∀ y, y ≠ b → σ'.mem y = σ.mem y) →
      IEnds lim P d s σ' (insert (b : ℤ) r) (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.storeThen b z ha.1 ha.2.1 he.1 he.2.1 hb ha.2.2 he.2.2 hT
    (h _ rfl (by simp) (fun y hy => by simp [Function.update_apply,hy]))

/-- `mem[a] := e` (last statement). -/
theorem IEnds.storeLP {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr}
    {Q : State → Set ℤ → Prop} {b : ℕ} {z : ℤ} (ha : IPR lim σ r a (b : ℤ)) (he : IPR lim σ r e z)
    (hb : b < lim.space) (hT : a.cost+e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc = σ.loc → σ'.mem b = z → (∀ y, y ≠ b → σ'.mem y = σ.mem y) →
      Q σ' (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q := by
  refine IEnds.store ha.1 he.1 ?_ ha.2.2 he.2.2 hT ?_
  · rw [ha.2.1]; exact ⟨Int.natCast_nonneg b,by exact_mod_cast hb⟩
  · rw [ha.2.1,he.2.1,Int.toNat_natCast]
    exact h _ rfl (by simp) (fun y hy => by simp [Function.update_apply,hy])

/-- `x := p(args) ; s`. -/
theorem IEnds.callI {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt}
    {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R) (hargs : List.Forall₂ (IPR lim σ r) args vals)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → ∀ σ' : State, σ'.loc x = ret →
      (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = μ' →
      IEnds lim P d s σ' r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q := by
  have ha := IPR.args hargs
  exact IEnds.callThen hp ha.1 ha.2.1 ha.2.2 hd hT (fun ret μ' r' hR =>
    h ret μ' r' hR _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl)

/-- `if c then s₁ else s₂ ; s`, both branches with the same postcondition. -/
theorem IEnds.iteI {σ : State} {r : Set ℤ} {T : ℕ} {c : Cond} {s₁ s₂ s : Stmt} {t : Prop}
    {Q Q₁ : State → Set ℤ → Prop} (T₁ : ℕ) (hc : ICR lim σ r c t)
    (h₁ : t → IEnds lim P d s₁ σ r T₁ Q₁) (h₂ : ¬ t → IEnds lim P d s₂ σ r T₁ Q₁)
    (hT : c.cost+1+T₁ ≤ T)
    (h : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s σ' r' (T-(c.cost+1+T₁)) Q) :
    IEnds lim P d (.ite c s₁ s₂ ;; s) σ r T Q := by
  refine IEnds.seq (c.cost+1+T₁) (IEnds.ite hc.1 hc.2.2 (fun h' => ?_) (fun h' => ?_) (by omega)) h hT
  · exact (h₁ (hc.2.1.mp h')).mono (by omega) (fun _ _ h => h)
  · exact (h₂ (fun ht => h' (hc.2.1.mpr ht))).mono (by omega) (fun _ _ h => h)

/-- `if c then s₁ else s₂` (last statement). -/
theorem IEnds.iteL {σ : State} {r : Set ℤ} {T : ℕ} {c : Cond} {s₁ s₂ : Stmt} {t : Prop}
    {Q : State → Set ℤ → Prop} (hc : ICR lim σ r c t)
    (h₁ : t → IEnds lim P d s₁ σ r (T-(c.cost+1)) Q) (h₂ : ¬ t → IEnds lim P d s₂ σ r (T-(c.cost+1)) Q)
    (hT : c.cost+1 ≤ T) :
    IEnds lim P d (.ite c s₁ s₂) σ r T Q :=
  IEnds.ite hc.1 hc.2.2 (fun h' => h₁ (hc.2.1.mp h')) (fun h' => h₂ (fun ht => h' (hc.2.1.mpr ht))) hT

/-- A statement followed by more. -/
theorem IEnds.thenI {σ : State} {r : Set ℤ} {T : ℕ} {s₁ s : Stmt} {Q Q₁ : State → Set ℤ → Prop}
    (T₁ : ℕ) (h₁ : IEnds lim P d s₁ σ r T₁ Q₁) (hT : T₁ ≤ T)
    (h : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s σ' r' (T-T₁) Q) :
    IEnds lim P d (s₁ ;; s) σ r T Q :=
  IEnds.seq T₁ h₁ h hT

end Stmts

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IPairsProcs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, pairs: the leaf procedures

`emod` (bridge), division, bit decoding, complement columns, signs and one key code.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- One binary digit: `v mod 2^(b+1) = v mod 2^b + 2^b·bit_b(v)`. -/
theorem l2wp_bitStep (v b : ℕ) : v%2^(b+1) = v%2^b+2^b*l2wpBit v b := by
  rw [Nat.mod_pow_succ]
  unfold l2wpBit
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (v/2^b) with h|h <;> simp [h]

/-- Time side conditions. -/
macro "l2t" : tactic => `(tactic| first
  | omega
  | (simp only [Expr.cost,Cond.cost,l2wpDivTime,l2wpBitsTime,l2wpColsTime,l2wpSignsTime,
      l2wpKeyTime] at *; done)
  | (simp only [Expr.cost,Cond.cost,l2wpDivTime,l2wpBitsTime,l2wpColsTime,l2wpSignsTime,
      l2wpKeyTime] at *; omega))

/-- The descending prefix filter of the complement columns, one column further. -/
theorem l2wp_colsStep (m W j : ℕ) (hj : j < W) :
    ((List.range W).reverse.take (j+1)).filter (fun c => !m.testBit c) =
      ((List.range W).reverse.take j).filter (fun c => !m.testBit c) ++
        (if m.testBit (W-1-j) then [] else [W-1-j]) := by
  rw [List.take_succ,List.filter_append]
  congr 1
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simp only [List.getElem_reverse,List.getElem_range,List.length_range,Option.toList_some]
  rw [show W-1-j = W-1-j from rfl]
  by_cases h : m.testBit (W-1-j) <;> simp [h,List.filter_cons]

theorem l2wp_colsLen (m W j : ℕ) :
    (((List.range W).reverse.take j).filter (fun c => !m.testBit c)).length ≤ min j W := by
  refine (List.length_filter_le _ _).trans ?_
  simp

/-- The layout equations of a configuration. -/
theorem L2wpCfg.lay (c : L2wpCfg) : c.A1 = c.pw+c.LP ∧ c.A2 = c.A1+3*c.G.k ∧
    c.B2 = c.A2+3*c.G.k ∧ c.MB = c.B2+2*c.G.k ∧ c.CB = c.MB+2*c.G.W ∧ c.pt = c.CB+c.G.k+c.G.W ∧
    c.S = 4+4*c.G.k ∧ c.rc = c.pt+c.G.n*c.G.n*c.S ∧ c.E = c.rc+6 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem L2wpCfg.sk_le (c : L2wpCfg) (sd : Bool) : c.sk sd ≤ c.G.k := by
  cases sd <;> simp [L2wpCfg.sk]

theorem L2wpCfg.sW_le (c : L2wpCfg) (sd : Bool) : c.sW sd ≤ c.G.W := by
  cases sd <;> simp [L2wpCfg.sW]

section Procs

variable {lim : Limits} {P : Program} {d : ℕ}

/-- (part) `emod` as an initialized run. -/
theorem l2wp_emod_imeets {p : ℕ} (hP : P[p]? = some emodBody) {μ : ℕ → ℤ} {r : Set ℤ}
    {xv : ℤ} {Mo V fr : ℕ} (F : Emod.Pre lim Mo V fr) (hx : |xv| ≤ (V : ℤ)) :
    IMeets lim P p d [xv,(Mo : ℤ),(fr : ℤ)] μ r (emodTime xv.natAbs Mo)
      (fun ret μ' r' => ret = xv%(Mo : ℤ) ∧ Kept μ μ' fr ∧ r ⊆ r') := by
  exact emod_imeets hP F hx

/-- (part) Division over the powers table. -/
theorem l2wp_div_imeets {p : ℕ} (hP : P[p]? = some l2wpDivBody) {μ : ℕ → ℤ} {r : Set ℤ}
    {a m pw L : ℕ} (hm : 1 ≤ m) (ha : a < m*2^L)
    (hpw : ∀ b < L, μ (pw+b) = ((2^b : ℕ) : ℤ) ∧ ((pw+b : ℕ) : ℤ) ∈ r)
    (hroom : pw+L ≤ lim.space) (hsp : (lim.space : ℤ) ≤ lim.word)
    (hw : ((m*2^L : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(m : ℤ),(pw : ℤ),(L : ℤ)] μ r (l2wpDivTime L)
      (fun ret μ' r' => ret = ((a/m : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  refine IMeets.of_body hP ?_
  have h2L : 2^L ≤ m*2^L := Nat.le_mul_of_pos_left _ hm
  have h1L : 1 ≤ 2^L := Nat.one_le_two_pow
  have hwL : ∀ z : ℕ, z ≤ m*2^L → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hLs : (L : ℤ) ≤ lim.word := by
    have : ((L : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show L ≤ lim.space by omega)
    omega
  have hpws : ∀ z : ℕ, z ≤ pw+L → (z : ℤ) ≤ lim.word := fun z hz => by
    have : ((z : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show z ≤ lim.space by omega)
    omega
  set σ0 : State := ⟨frame [(a : ℤ),(m : ℤ),(pw : ℤ),(L : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = a := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = m := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = pw := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = L := by simp [hσ0,frame]
  unfold l2wpDivBody
  refine IEnds.setI (IPR.const (n := 0) (hwL 0 (by omega))) (by l2t)
    fun σ1 a1 o1 n1 => ?_
  refine IEnds.setI (IPR.var (r := r) (lim := lim) (z := (a : ℤ)) (by rw [o1 0 (by omega)]; exact f0))
    (by l2t) fun σ2 a2 o2 n2 => ?_
  have g : ∀ y < 4, σ2.loc y = σ0.loc y := fun y hy => by
    rw [o2 y (by omega),o1 y (by omega)]
  refine IEnds.thenI (L*(1+30+7)+1+5) (IEnds.for (i := 6) (hi := v 3) (b := 30) (n := L)
    (Q := fun σ' r' => σ'.mem = μ ∧ r' = r ∧ σ'.loc 4 = ((a/m : ℕ) : ℤ))
    (fun j σ' r' => σ'.mem = μ ∧ r' = r ∧ (∀ y < 4, σ'.loc y = σ0.loc y) ∧ ∃ q : ℕ,
      σ'.loc 4 = q ∧ m*q ≤ a ∧ σ'.loc 5 = ((a-m*q : ℕ) : ℤ) ∧ a < m*q+m*2^(L-j)) ?_ ?_ ?_ ?_
    hLs (by l2t)) (by l2t) ?_
  · refine ⟨by simp [n2,n1,hσ0],rfl,fun y hy => by simp [Function.update_apply,
      show y ≠ 6 by omega,g y hy],0,?_,by simp,?_,by simpa using ha⟩
    · simp [Function.update_apply,o2 4 (by omega),a1]
    · simp [Function.update_apply,a2]
  · rintro j σ' r' hj hc ⟨hm',rfl,hy,q,h4,hq,h5,hlt⟩
    have l1 : σ'.loc 1 = m := by rw [hy 1 (by omega),f1]
    have l2 : σ'.loc 2 = pw := by rw [hy 2 (by omega),f2]
    have l3 : σ'.loc 3 = L := by rw [hy 3 (by omega),f3]
    set bb := L-1-j with hbb
    have hb : bb < L := by omega
    have hpow : 2^(L-j) = 2*2^bb := by
      rw [show L-j = bb+1 by omega,pow_succ]; ring
    have hmb : m*2^bb ≤ m*2^L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have mkL : ∀ σx : State, σx.loc 2 = pw → σx.loc 3 = L → σx.loc 6 = j → σx.mem = μ →
        IPR lim σx r' (M (v 2 +' (v 3 -' k 1 -' v 6))) ((2^bb : ℕ) : ℤ) := by
      intro σx x2 x3 x6 xm
      have e1 := IPR.subN (r := r') (IPR.var (lim := lim) (σ := σx) x3)
        (IPR.const (n := 1) (hwL 1 (by omega))) (by omega) hLs
      have e2 := IPR.subN e1 (IPR.var (lim := lim) (σ := σx) (r := r') x6) (by omega)
        (le_trans (by exact_mod_cast Nat.sub_le L 1) hLs)
      have eA := IPR.addN (IPR.var x2) e2 (hpws _ (by omega))
      exact IPR.load eA (by omega) (by rw [xm]; exact (hpw bb hb).1) (hpw bb hb).2
    have e7 : IPR lim σ' r' (v 1 *' M (v 2 +' (v 3 -' k 1 -' v 6))) ((m*2^bb : ℕ) : ℤ) :=
      IPR.mulN (IPR.var l1) (mkL σ' l2 l3 hc hm') (hwL _ hmb)
    refine IEnds.setI e7 (by l2t) fun σa b7 ob nb => ?_
    have b5 : σa.loc 5 = ((a-m*q : ℕ) : ℤ) := by rw [ob 5 (by omega),h5]
    have b4 : σa.loc 4 = q := by rw [ob 4 (by omega),h4]
    have hc' : σa.loc 6 = j := by rw [ob 6 (by omega),hc]
    refine IEnds.iteL (ICR.lt (IPR.var (r := r') (lim := lim) b5) (IPR.var b7)) ?_ ?_
      (by l2t)
    · intro hlt'
      have hlt'' : a-m*q < m*2^bb := by exact_mod_cast hlt'
      refine IEnds.skip ⟨hc',by simp [nb,hm'],rfl,fun y hy4 => ?_,q,?_,hq,?_,?_⟩
      · simp only [Function.update_apply,show y ≠ 6 by omega,ite_false]
        rw [ob y (by omega),hy y hy4]
      · simp [Function.update_apply,b4]
      · simp [Function.update_apply,b5]
      · rw [show L-(j+1) = bb by omega]; omega
    · intro hge
      have hge' : m*2^bb ≤ a-m*q := by
        have : ¬ ((a-m*q : ℕ) : ℤ) < ((m*2^bb : ℕ) : ℤ) := hge
        exact_mod_cast not_lt.mp this
      have hq' : m*(q+2^bb) ≤ a := by rw [Nat.mul_add]; omega
      refine IEnds.setI (IPR.subN (IPR.var (r := r') (lim := lim) b5) (IPR.var b7) hge'
        (hwL _ (by omega))) (by l2t) fun σb c5 oc nc => ?_
      have c4 : σb.loc 4 = q := by rw [oc 4 (by omega),b4]
      have eq4 : IPR lim σb r' (v 4 +' M (v 2 +' (v 3 -' k 1 -' v 6))) (((q+2^bb : ℕ)) : ℤ) :=
        IPR.addN (IPR.var c4) (mkL σb (by rw [oc 2 (by omega),ob 2 (by omega),l2])
          (by rw [oc 3 (by omega),ob 3 (by omega),l3]) (by rw [oc 6 (by omega),hc'])
          (by rw [nc,nb,hm'])) (hwL _ (by
            have : 2^bb*1 ≤ 2^bb*m := Nat.mul_le_mul_left _ hm
            nlinarith))
      refine IEnds.setLP eq4 (by l2t) fun σc d4 od nd => ?_
      refine ⟨by rw [od 6 (by omega),oc 6 (by omega),hc'],by simp [nd,nc,nb,hm'],rfl,
        fun y hy4 => ?_,q+2^bb,?_,hq',?_,?_⟩
      · simp only [Function.update_apply,show y ≠ 6 by omega,ite_false]
        rw [od y (by omega),oc y (by omega),ob y (by omega),hy y hy4]
      · simp [Function.update_apply,d4]
      · simp only [Function.update_apply,show (5 : ℕ) ≠ 6 by omega,ite_false]
        rw [od 5 (by omega),c5]
        congr 1
        rw [Nat.mul_add]; omega
      · have : m*2^(L-j) = m*2^bb+m*2^bb := by rw [hpow]; ring
        rw [show L-(j+1) = bb by omega,Nat.mul_add]; omega
  · rintro σ' r' hc ⟨hm',rfl,hy,q,h4,hq,h5,hlt⟩
    refine ⟨hm',rfl,?_⟩
    rw [h4]
    have hlt' : a < m*q+m := by simpa using hlt
    have hd : a/m = q := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
    rw [hd]
  · rintro j σ' r' - - ⟨-,-,hy,-⟩
    exact ⟨trivial,by simp [Expr.val,hy 3 (by omega),f3],trivial⟩
  · rintro σ' r' ⟨hm',rfl,h4⟩
    exact IEnds.setLP (IPR.var h4) (by l2t)
      fun σx x0 ox nx => ⟨x0,by rw [nx,hm'],rfl⟩

/-- (part) The bits of `val < 2^L`. -/
theorem l2wp_bits_imeets {p : ℕ} (hP : P[p]? = some l2wpBitsBody) {μ : ℕ → ℤ} {r : Set ℤ}
    {val L pw dst : ℕ} (hv : val < 2^L)
    (hpw : ∀ b < L, μ (pw+b) = ((2^b : ℕ) : ℤ) ∧ ((pw+b : ℕ) : ℤ) ∈ r)
    (hroom : pw+L ≤ lim.space) (hdst : dst+L ≤ lim.space) (hsep : pw+L ≤ dst ∨ dst+L ≤ pw)
    (hsp : (lim.space : ℤ) ≤ lim.word) (hw : ((2^L : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(val : ℤ),(L : ℤ),(pw : ℤ),(dst : ℤ)] μ r (l2wpBitsTime L)
      (fun _ μ' r' => (∀ b < L, μ' (dst+b) = (l2wpBit val b : ℤ)) ∧
        (∀ z, Outside dst L z → μ' z = μ z) ∧ r ⊆ r' ∧ ∀ b < L, ((dst+b : ℕ) : ℤ) ∈ r') := by
  refine IMeets.of_body hP ?_
  have hwL : ∀ z : ℕ, z ≤ 2^L → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hsps : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : ((z : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hLs : (L : ℤ) ≤ lim.word := hsps L (by omega)
  have h1L : 1 ≤ 2^L := Nat.one_le_two_pow
  set σ0 : State := ⟨frame [(val : ℤ),(L : ℤ),(pw : ℤ),(dst : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = val := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = L := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = pw := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = dst := by simp [hσ0,frame]
  unfold l2wpBitsBody
  refine IEnds.setI (IPR.var (r := r) (lim := lim) (z := (val : ℤ)) f0) (by l2t)
    fun σ1 a1 o1 n1 => ?_
  refine IEnds.thenI (L*(1+25+7)+1+5) (IEnds.for (i := 5) (hi := v 1) (b := 25) (n := L)
    (Q := fun σ' r' => (∀ b < L, σ'.mem (dst+b) = (l2wpBit val b : ℤ) ∧ ((dst+b : ℕ) : ℤ) ∈ r') ∧
      (∀ z, Outside dst L z → σ'.mem z = μ z) ∧ r ⊆ r')
    (fun j σ' r' => (∀ y < 4, σ'.loc y = σ0.loc y) ∧ σ'.loc 4 = ((val%2^(L-j) : ℕ) : ℤ) ∧
      (∀ b < L, L-j ≤ b → σ'.mem (dst+b) = (l2wpBit val b : ℤ) ∧ ((dst+b : ℕ) : ℤ) ∈ r') ∧
      (∀ z, Outside dst L z → σ'.mem z = μ z) ∧ r ⊆ r') ?_ ?_ ?_ ?_ hLs (by l2t))
    (by l2t) ?_
  · refine ⟨fun y hy4 => ?_,?_,fun b hb hb' => by omega,fun z _ => by simp [n1,hσ0],subset_rfl⟩
    · simp only [Function.update_apply,show y ≠ 5 by omega,ite_false]; rw [o1 y (by omega)]
    · simp only [Function.update_apply,show (4 : ℕ) ≠ 5 by omega,ite_false,a1,Nat.sub_zero]
      rw [Nat.mod_eq_of_lt hv]
  · rintro j σ' r' hj hc ⟨hy,h4,hmem,hout,hsub⟩
    have l1 : σ'.loc 1 = L := by rw [hy 1 (by omega),f1]
    have l2 : σ'.loc 2 = pw := by rw [hy 2 (by omega),f2]
    have l3 : σ'.loc 3 = dst := by rw [hy 3 (by omega),f3]
    set bb := L-1-j with hbb
    have hb : bb < L := by omega
    have hLj : L-j = bb+1 := by omega
    have hLj' : L-(j+1) = bb := by omega
    have e6 := IPR.subN (IPR.subN (r := r') (IPR.var (lim := lim) (σ := σ') l1)
      (IPR.const (n := 1) (hwL 1 h1L)) (by omega) hLs) (IPR.var (lim := lim) (σ := σ') (r := r') hc)
      (by omega) (hsps _ (by omega))
    rw [← hbb] at e6
    refine IEnds.setI e6 (by l2t) fun σa b6 ob nb => ?_
    have a2 : σa.loc 2 = pw := by rw [ob 2 (by omega),l2]
    have a3 : σa.loc 3 = dst := by rw [ob 3 (by omega),l3]
    have hpwv : σa.mem (pw+bb) = ((2^bb : ℕ) : ℤ) := by
      rw [nb,hout _ (by unfold Outside; omega)]; exact (hpw bb hb).1
    have mkP : ∀ σx : State, σx.loc 2 = pw → σx.loc 6 = bb → σx.mem (pw+bb) = ((2^bb : ℕ) : ℤ) →
        IPR lim σx r' (M (v 2 +' v 6)) ((2^bb : ℕ) : ℤ) := fun σx x2 x6 xm =>
      IPR.load (IPR.addN (IPR.var x2) (IPR.var x6) (hsps _ (by omega))) (by omega) xm
        (hsub (hpw bb hb).2)
    have rest : σa.loc 4 = ((val%2^(bb+1) : ℕ) : ℤ) := by rw [ob 4 (by omega),h4,hLj]
    have hstep := l2wp_bitStep val bb
    have hmb : val%2^bb < 2^bb := Nat.mod_lt _ (by positivity)
    have hbit1 : l2wpBit val bb ≤ 1 := by unfold l2wpBit; split <;> omega
    have eA : IPR lim σa r' (v 3 +' v 6) ((dst+bb : ℕ) : ℤ) :=
      IPR.addN (IPR.var a3) (IPR.var b6) (hsps _ (by omega))
    refine IEnds.iteL (ICR.lt (IPR.var (r := r') (lim := lim) rest) (mkP σa a2 b6 hpwv)) ?_ ?_
      (by l2t)
    · intro hlt
      have hlt' : val%2^(bb+1) < 2^bb := by exact_mod_cast hlt
      have hbit : l2wpBit val bb = 0 := by
        rcases Nat.eq_zero_or_pos (l2wpBit val bb) with h|h
        · exact h
        · exfalso; rw [hstep] at hlt'
          have := Nat.mul_le_mul_left (2^bb) (show 1 ≤ l2wpBit val bb from h)
          rw [Nat.mul_one] at this; omega
      refine IEnds.storeLP eA (IPR.const (n := 0) (hwL 0 (by omega))) (by omega)
        (by l2t) fun σb ol hb1 hb2 => ?_
      refine ⟨by rw [ol,ob 5 (by omega),hc],fun y hy4 => ?_,?_,fun b' hb' hb'' => ?_,
        fun z hz => ?_,hsub.trans ((Set.subset_insert _ _))⟩
      · simp only [Function.update_apply,show y ≠ 5 by omega,if_false,ol]
        rw [ob y (by omega),hy y hy4]
      · simp only [Function.update_apply,show (4 : ℕ) ≠ 5 by omega,if_false,ol,rest,hLj']
        rw [hstep,hbit]; simp
      · by_cases he : b' = bb
        · subst he; rw [hb1,hbit]; exact ⟨rfl,Set.mem_insert _ _⟩
        · rw [hb2 _ (by omega),nb]
          obtain ⟨m1,m2⟩ := hmem b' hb' (by omega)
          exact ⟨m1,Set.mem_insert_of_mem _ m2⟩
      · rw [hb2 _ (by unfold Outside at hz; omega),nb]; exact hout z hz
    · intro hge
      have hge' : 2^bb ≤ val%2^(bb+1) := by exact_mod_cast not_lt.mp hge
      have hbit : l2wpBit val bb = 1 := by
        rcases Nat.eq_zero_or_pos (l2wpBit val bb) with h|h
        · exfalso; rw [hstep,h] at hge'; omega
        · omega
      refine IEnds.storeI eA (IPR.const (n := 1) (hwL 1 h1L)) (by omega)
        (by l2t) fun σb ol hb1 hb2 => ?_
      have rest' : σb.loc 4 = ((val%2^(bb+1) : ℕ) : ℤ) := by rw [ol,rest]
      have hpwv' : σb.mem (pw+bb) = ((2^bb : ℕ) : ℤ) := by rw [hb2 _ (by omega),hpwv]
      refine IEnds.setLP (IPR.subN (IPR.var (r := insert ((dst+bb : ℕ) : ℤ) r') (lim := lim) rest')
        ((mkP σb (by rw [ol,a2]) (by rw [ol,b6]) hpwv').mono (Set.subset_insert _ _)) hge'
        (hwL _ (by have := Nat.mod_lt val (show 0 < 2^(bb+1) by positivity)
                   have : 2^(bb+1) ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (by omega)
                   omega)))
        (by l2t) fun σc d4 od nd => ?_
      refine ⟨by rw [od 5 (by omega),ol,ob 5 (by omega),hc],fun y hy4 => ?_,?_,
        fun b' hb' hb'' => ?_,fun z hz => ?_,hsub.trans ((Set.subset_insert _ _))⟩
      · simp only [Function.update_apply,show y ≠ 5 by omega,ite_false]
        rw [od y (by omega),ol,ob y (by omega),hy y hy4]
      · simp only [Function.update_apply,show (4 : ℕ) ≠ 5 by omega,if_false,d4,hLj']
        rw [hstep,hbit]; congr 1; omega
      · by_cases he : b' = bb
        · subst he; rw [nd,hb1,hbit]; exact ⟨rfl,Set.mem_insert _ _⟩
        · rw [nd,hb2 _ (by omega),nb]
          obtain ⟨m1,m2⟩ := hmem b' hb' (by omega)
          exact ⟨m1,Set.mem_insert_of_mem _ m2⟩
      · rw [nd,hb2 _ (by unfold Outside at hz; omega),nb]; exact hout z hz
  · rintro σ' r' hc ⟨hy,h4,hmem,hout,hsub⟩
    exact ⟨fun b hb => hmem b hb (by omega),hout,hsub⟩
  · rintro j σ' r' - - ⟨hy,-⟩
    exact ⟨trivial,by simp [Expr.val,hy 1 (by omega),f1],trivial⟩
  · rintro σ' r' ⟨hmem,hout,hsub⟩
    exact IEnds.setLP (IPR.const (n := 0) (hwL 0 (by omega))) (by l2t)
      fun σx x0 ox nx => ⟨fun b hb => by rw [nx]; exact (hmem b hb).1,fun z hz => by rw [nx]; exact hout z hz,
        hsub,fun b hb => (hmem b hb).2⟩

/-- (part) The complement columns of a bit array, descending. -/
theorem l2wp_cols_imeets {p : ℕ} (hP : P[p]? = some l2wpColsBody) {μ : ℕ → ℤ} {r : Set ℤ}
    {mb W cb : ℕ} (m : ℕ)
    (hmb : ∀ c < W, μ (mb+c) = (l2wpBit m c : ℤ) ∧ ((mb+c : ℕ) : ℤ) ∈ r)
    (hroom : mb+W ≤ lim.space) (hcb : cb+W ≤ lim.space) (hsep : mb+W ≤ cb ∨ cb+W ≤ mb)
    (hsp : (lim.space : ℤ) ≤ lim.word) (hc : (2 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(mb : ℤ),(W : ℤ),(cb : ℤ)] μ r (l2wpColsTime W)
      (fun ret μ' r' =>
        ret = (((List.range W).reverse.filter fun c => !m.testBit c).length : ℤ) ∧
        (∀ t (ht : t < ((List.range W).reverse.filter fun c => !m.testBit c).length),
          μ' (cb+t) = (((List.range W).reverse.filter fun c => !m.testBit c)[t] : ℤ)) ∧
        (∀ z, Outside cb ((List.range W).reverse.filter fun c => !m.testBit c).length z →
          μ' z = μ z) ∧ r ⊆ r' ∧
        ∀ t < ((List.range W).reverse.filter fun c => !m.testBit c).length,
          ((cb+t : ℕ) : ℤ) ∈ r') := by
  refine IMeets.of_body hP ?_
  set CP : ℕ → List ℕ := fun j => ((List.range W).reverse.take j).filter (fun c => !m.testBit c)
    with hCP
  have hLW : ((List.range W).reverse.filter fun c => !m.testBit c) = CP W := by
    simp only [hCP,List.take_of_length_le (show (List.range W).reverse.length ≤ W by simp)]
  rw [hLW]
  have hsps : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : ((z : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hWs : W ≤ lim.space := by omega
  have hlen : ∀ j, (CP j).length ≤ min j W := fun j => l2wp_colsLen m W j
  set σ0 : State := ⟨frame [(mb : ℤ),(W : ℤ),(cb : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = mb := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = W := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = cb := by simp [hσ0,frame]
  unfold l2wpColsBody
  refine IEnds.setI (IPR.const (r := r) (σ := σ0) (n := 0) (hsps 0 (by omega))) (by l2t)
    fun σ1 a1 o1 n1 => ?_
  refine IEnds.thenI (W*(1+25+7)+1+5) (IEnds.for (i := 4) (hi := v 1) (b := 25) (n := W)
    (Q := fun σ' r' => σ'.loc 3 = (CP W).length ∧
      (∀ t < (CP W).length, σ'.mem (cb+t) = ((CP W).getD t 0 : ℤ) ∧ ((cb+t : ℕ) : ℤ) ∈ r') ∧
      (∀ z, Outside cb (CP W).length z → σ'.mem z = μ z) ∧ r ⊆ r')
    (fun j σ' r' => (∀ y < 3, σ'.loc y = σ0.loc y) ∧ σ'.loc 3 = (CP j).length ∧
      (∀ t < (CP j).length, σ'.mem (cb+t) = ((CP j).getD t 0 : ℤ) ∧ ((cb+t : ℕ) : ℤ) ∈ r') ∧
      (∀ z, Outside cb (CP j).length z → σ'.mem z = μ z) ∧ r ⊆ r') ?_ ?_ ?_ ?_
    (hsps W hWs) (by l2t)) (by l2t) ?_
  · refine ⟨fun y hy4 => ?_,?_,fun t ht => by simp [hCP] at ht,fun z _ => by simp [n1,hσ0],
      subset_rfl⟩
    · simp only [Function.update_apply,show y ≠ 4 by omega,ite_false]; rw [o1 y (by omega)]
    · simp only [Function.update_apply,show (3 : ℕ) ≠ 4 by omega,ite_false,a1]
      simp [hCP]
  · rintro j σ' r' hj hc ⟨hy,h3,hmem,hout,hsub⟩
    have l0 : σ'.loc 0 = mb := by rw [hy 0 (by omega),f0]
    have l1 : σ'.loc 1 = W := by rw [hy 1 (by omega),f1]
    have l2 : σ'.loc 2 = cb := by rw [hy 2 (by omega),f2]
    have hlj := hlen j
    have e5 := IPR.subN (IPR.subN (r := r') (IPR.var (lim := lim) (σ := σ') l1)
      (IPR.const (n := 1) (hsps 1 (by omega))) (by omega) (hsps W hWs))
      (IPR.var (lim := lim) (σ := σ') (r := r') hc) (by omega) (hsps _ (by omega))
    rw [show W-1-j = W-1-j from rfl] at e5
    refine IEnds.setI e5 (by l2t) fun σa b5 ob nb => ?_
    have hc' : σa.loc 4 = j := by rw [ob 4 (by omega),hc]
    have hcell : σa.mem (mb+(W-1-j)) = (l2wpBit m (W-1-j) : ℤ) := by
      rw [nb,hout _ (by unfold Outside; omega)]; exact (hmb _ (by omega)).1
    have eM : IPR lim σa r' (M (v 0 +' v 5)) (l2wpBit m (W-1-j) : ℤ) :=
      IPR.load (IPR.addN (IPR.var (by rw [ob 0 (by omega),l0])) (IPR.var b5) (hsps _ (by omega)))
        (by omega) hcell (hsub (hmb _ (by omega)).2)
    have hstep := l2wp_colsStep m W j hj
    refine IEnds.iteL (ICR.eq eM (IPR.const (n := 0) (hsps 0 (by omega)))) ?_ ?_ (by l2t)
    · intro h0
      have hb : m.testBit (W-1-j) = false := by
        unfold l2wpBit at h0; split at h0 <;> simp_all
      have hCPs : CP (j+1) = CP j ++ [W-1-j] := by simp only [hCP] at hstep ⊢; rw [hstep,hb]; rfl
      have b3 : σa.loc 3 = (CP j).length := by rw [ob 3 (by omega),h3]
      refine IEnds.storeI (b := cb+(CP j).length)
        (IPR.addN (IPR.var (by rw [ob 2 (by omega),l2])) (IPR.var b3) (hsps _ (by omega)))
        (IPR.var b5) (by omega) (by l2t) fun σb ol hb1 hb2 => ?_
      have c3 : σb.loc 3 = (CP j).length := by rw [ol,b3]
      refine IEnds.setLP (IPR.addN (IPR.var c3) (IPR.const (n := 1) (hsps 1 (by omega)))
        (hsps _ (by omega))) (by l2t) fun σc d3 od nd => ?_
      refine ⟨by rw [od 4 (by omega),ol,hc'],fun y hy4 => ?_,?_,fun t ht => ?_,fun z hz => ?_,
        hsub.trans (Set.subset_insert _ _)⟩
      · simp only [Function.update_apply,show y ≠ 4 by omega,ite_false]
        rw [od y (by omega),ol,ob y (by omega),hy y hy4]
      · simp only [Function.update_apply,show (3 : ℕ) ≠ 4 by omega,ite_false,d3,hCPs,
          List.length_append,List.length_singleton]
      · rw [hCPs,List.length_append,List.length_singleton] at ht
        rw [nd,hCPs]
        by_cases he : t = (CP j).length
        · subst he
          rw [hb1]
          refine ⟨?_,Set.mem_insert _ _⟩
          simp
        · rw [hb2 _ (by omega),nb]
          obtain ⟨m1,m2⟩ := hmem t (by omega)
          refine ⟨?_,Set.mem_insert_of_mem _ m2⟩
          rw [m1,List.getD_append _ _ _ _ (by omega)]
      · rw [hCPs,List.length_append,List.length_singleton] at hz
        rw [nd,hb2 _ (by unfold Outside at hz; omega),nb]
        exact hout z (by unfold Outside at hz ⊢; omega)
    · intro h0
      have hb : m.testBit (W-1-j) = true := by
        unfold l2wpBit at h0; split at h0 <;> simp_all
      have hCPs : CP (j+1) = CP j := by simp only [hCP] at hstep ⊢; rw [hstep,hb]; simp
      refine IEnds.skip ⟨by rw [hc'],fun y hy4 => ?_,?_,fun t ht => ?_,fun z hz => ?_,hsub⟩
      · simp only [Function.update_apply,show y ≠ 4 by omega,ite_false]
        rw [ob y (by omega),hy y hy4]
      · simp only [Function.update_apply,show (3 : ℕ) ≠ 4 by omega,ite_false,hCPs]
        rw [ob 3 (by omega),h3]
      · rw [hCPs] at ht ⊢; simp only; rw [nb]; exact hmem t ht
      · rw [hCPs] at hz; simp only; rw [nb]; exact hout z hz
  · rintro σ' r' hc ⟨-,h3,hmem,hout,hsub⟩
    exact ⟨h3,hmem,hout,hsub⟩
  · rintro j σ' r' - - ⟨hy,-⟩
    exact ⟨trivial,by simp [Expr.val,hy 1 (by omega),f1],trivial⟩
  · rintro σ' r' ⟨h3,hmem,hout,hsub⟩
    exact IEnds.setLP (IPR.var h3) (by l2t) fun σx x0 ox nx => ⟨x0,
      fun t ht => by rw [nx,(hmem t ht).1,List.getD_eq_getElem],
      fun z hz => by rw [nx]; exact hout z hz,hsub,fun t ht => (hmem t ht).2⟩

/-- The sign procedure on explicit addresses. -/
theorem l2wp_signs_gen {p : ℕ} (hP : P[p]? = some l2wpSignsBody) {μ : ℕ → ℤ} {r : Set ℤ}
    {xi W kk cbA bbA d1 d2 : ℕ} (gg : ℕ → ℕ → ℕ) (cl bb : ℕ → ℕ)
    (hG : ∀ i < kk, ∀ c < W, μ (xi+i*W+c) = (gg i c : ℤ) ∧ gg i c ≤ 1 ∧
      ((xi+i*W+c : ℕ) : ℤ) ∈ r)
    (hcl : ∀ j < kk, μ (cbA+j) = (cl j : ℤ) ∧ cl j < W ∧ ((cbA+j : ℕ) : ℤ) ∈ r)
    (hbb : ∀ i < kk, μ (bbA+i) = (bb i : ℤ) ∧ bb i ≤ 1 ∧ ((bbA+i : ℕ) : ℤ) ∈ r)
    (hD : ∀ y, (d1 ≤ y ∧ y < d1+kk) ∨ (d2 ≤ y ∧ y < d2+kk) →
      (y < xi ∨ xi+kk*W ≤ y) ∧ (y < cbA ∨ cbA+kk ≤ y) ∧ (y < bbA ∨ bbA+kk ≤ y))
    (hdd : d1 = d2 ∨ d1+kk ≤ d2 ∨ d2+kk ≤ d1)
    (hxs : xi+kk*W ≤ lim.space) (hd1 : d1+kk ≤ lim.space) (hd2 : d2+kk ≤ lim.space)
    (hcs : cbA+kk ≤ lim.space) (hbs : bbA+kk ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h2 : (2 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(xi : ℤ),(W : ℤ),(kk : ℤ),(cbA : ℤ),(bbA : ℤ),(d1 : ℤ),(d2 : ℤ)] μ r
      (l2wpSignsTime kk) (fun _ μ' r' =>
        (∀ j < kk, μ' (d1+j) = (((∑ i ∈ Finset.range kk, gg i (cl j)*bb i)%2 : ℕ) : ℤ) ∧
          μ' (d2+j) = (((∑ i ∈ Finset.range kk, gg i (cl j)*bb i)%2 : ℕ) : ℤ)) ∧
        (∀ y, ¬ ((d1 ≤ y ∧ y < d1+kk) ∨ (d2 ≤ y ∧ y < d2+kk)) → μ' y = μ y) ∧ r ⊆ r' ∧
        ∀ j < kk, ((d1+j : ℕ) : ℤ) ∈ r' ∧ ((d2+j : ℕ) : ℤ) ∈ r') := by
  refine IMeets.of_body hP ?_
  have hsps : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : ((z : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hwk : ∀ z : ℕ, z ≤ 2 → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ 2 := by exact_mod_cast hz
    omega
  set s : ℕ → ℕ → ℕ := fun j i => (∑ t ∈ Finset.range i, gg t (cl j)*bb t)%2 with hs
  have hs1 : ∀ j i, s j i ≤ 1 := fun j i => by simp only [hs]; omega
  have hsucc : ∀ j i, s j (i+1) = (s j i+gg i (cl j)*bb i)%2 := fun j i => by
    simp only [hs,Finset.sum_range_succ]; omega
  have hxiW : ∀ i < kk, ∀ c < W, xi+i*W+c < xi+kk*W := fun i hi c hc => by
    have : (i+1)*W ≤ kk*W := Nat.mul_le_mul_right _ hi
    nlinarith
  set Dst : ℕ → Prop := fun y => (d1 ≤ y ∧ y < d1+kk) ∨ (d2 ≤ y ∧ y < d2+kk) with hDst
  set σ0 : State := ⟨frame [(xi : ℤ),(W : ℤ),(kk : ℤ),(cbA : ℤ),(bbA : ℤ),(d1 : ℤ),(d2 : ℤ)],μ⟩
    with hσ0
  have f0 : σ0.loc 0 = xi := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = W := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = kk := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = cbA := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = bbA := by simp [hσ0,frame]
  have f5 : σ0.loc 5 = d1 := by simp [hσ0,frame]
  have f6 : σ0.loc 6 = d2 := by simp [hσ0,frame]
  unfold l2wpSignsBody
  have htime : 30*kk*kk+33*kk+6+2 ≤ l2wpSignsTime kk := by unfold l2wpSignsTime; nlinarith
  refine IEnds.thenI (30*kk*kk+33*kk+6) (IEnds.for (i := 7) (hi := v 2) (b := 30*kk+25)
    (n := kk)
    (Q := fun σ' r' => (∀ j < kk, σ'.mem (d1+j) = (s j kk : ℤ) ∧ σ'.mem (d2+j) = (s j kk : ℤ) ∧
        ((d1+j : ℕ) : ℤ) ∈ r' ∧ ((d2+j : ℕ) : ℤ) ∈ r') ∧
      (∀ y, ¬ Dst y → σ'.mem y = μ y) ∧ r ⊆ r')
    (fun j σ' r' => (∀ y < 7, σ'.loc y = σ0.loc y) ∧
      (∀ j' < j, σ'.mem (d1+j') = (s j' kk : ℤ) ∧ σ'.mem (d2+j') = (s j' kk : ℤ) ∧
        ((d1+j' : ℕ) : ℤ) ∈ r' ∧ ((d2+j' : ℕ) : ℤ) ∈ r') ∧
      (∀ y, ¬ Dst y → σ'.mem y = μ y) ∧ r ⊆ r') ?_ ?_ ?_ ?_ (hsps kk (by omega))
    (by simp only [Expr.cost]; nlinarith)) (by omega) ?_
  · refine ⟨fun y hy => ?_,fun j' hj' => by omega,fun y _ => rfl,subset_rfl⟩
    simp only [Function.update_apply,show y ≠ 7 by omega,ite_false]
  · rintro j σ' r' hj hc ⟨hy,hdone,hout,hsub⟩
    have l : ∀ y < 7, σ'.loc y = σ0.loc y := hy
    have hcj := hcl j hj
    have hcm : σ'.mem (cbA+j) = (cl j : ℤ) := by
      rw [hout _ (fun h => by have := (hD _ h).2.1; omega)]; exact hcj.1
    have e10 : IPR lim σ' r' (M (v 3 +' v 7)) (cl j : ℤ) :=
      IPR.load (IPR.addN (IPR.var (by rw [l 3 (by omega),f3])) (IPR.var hc) (hsps _ (by omega)))
        (by omega) hcm (hsub hcj.2.2)
    refine IEnds.setI e10 (by simp only [Expr.cost,Cond.cost]; omega) fun σa a10 oa na => ?_
    refine IEnds.setI (IPR.const (r := r') (σ := σa) (n := 0) (hwk 0 (by omega)))
      (by simp only [Expr.cost,Cond.cost]; omega) fun σb b8 ob nb => ?_
    have lb : ∀ y < 7, σb.loc y = σ0.loc y := fun y hy' => by
      rw [ob y (by omega),oa y (by omega),l y hy']
    have lb7 : σb.loc 7 = j := by rw [ob 7 (by omega),oa 7 (by omega),hc]
    have lb10 : σb.loc 10 = cl j := by rw [ob 10 (by omega),a10]
    have mb : σb.mem = σ'.mem := by rw [nb,na]
    refine IEnds.thenI (30*kk+6) (IEnds.for (i := 9) (hi := v 2) (b := 22) (n := kk)
      (Q := fun σ'' r'' => (∀ y < 7, σ''.loc y = σ0.loc y) ∧ σ''.loc 7 = j ∧
        σ''.loc 8 = (s j kk : ℤ) ∧ σ''.mem = σ'.mem ∧ r'' = r')
      (fun i σ'' r'' => (∀ y < 7, σ''.loc y = σ0.loc y) ∧ σ''.loc 7 = j ∧ σ''.loc 10 = cl j ∧
        σ''.loc 8 = (s j i : ℤ) ∧ σ''.mem = σ'.mem ∧ r'' = r') ?_ ?_ ?_ ?_ (hsps kk (by omega))
      (by simp only [Expr.cost,Cond.cost]; omega)) (by simp only [Expr.cost,Cond.cost]; omega) ?_
    · refine ⟨fun y hy' => ?_,?_,?_,?_,mb,rfl⟩
      · simp only [Function.update_apply,show y ≠ 9 by omega,ite_false]; exact lb y hy'
      · simp only [Function.update_apply,show (7 : ℕ) ≠ 9 by omega,ite_false]; exact lb7
      · simp only [Function.update_apply,show (10 : ℕ) ≠ 9 by omega,ite_false]; exact lb10
      · simp only [Function.update_apply,show (8 : ℕ) ≠ 9 by omega,ite_false,b8]
        simp [hs]
    · rintro i σ'' r'' hi hci ⟨ly,l7,l10,l8,lm,hr⟩
      subst r''
      obtain ⟨g1,g2,g3⟩ := hG i hi (cl j) hcj.2.1
      obtain ⟨c1,c2,c3⟩ := hbb i hi
      have hgm : σ''.mem (xi+i*W+cl j) = (gg i (cl j) : ℤ) := by
        rw [lm,hout _ (fun h => by have := (hD _ h).1; have := hxiW i hi _ hcj.2.1; omega)]
        exact g1
      have hbm : σ''.mem (bbA+i) = (bb i : ℤ) := by
        rw [lm,hout _ (fun h => by have := (hD _ h).2.2; omega)]; exact c1
      have hgb : gg i (cl j)*bb i ≤ 1 := by nlinarith
      have hiW : i*W ≤ kk*W := Nat.mul_le_mul_right _ hi.le
      have eA : IPR lim σ'' r' (v 0 +' v 9 *' v 1 +' v 10) ((xi+i*W+cl j : ℕ) : ℤ) :=
        IPR.addN (IPR.addN (IPR.var (by rw [ly 0 (by omega),f0]))
          (IPR.mulN (IPR.var hci) (IPR.var (by rw [ly 1 (by omega),f1])) (hsps _ (by omega)))
          (hsps _ (by omega))) (IPR.var l10) (hsps _ (by have := hxiW i hi _ hcj.2.1; omega))
      have eP : IPR lim σ'' r' (M (v 0 +' v 9 *' v 1 +' v 10) *' M (v 4 +' v 9))
          ((gg i (cl j)*bb i : ℕ) : ℤ) :=
        IPR.mulN (IPR.load eA (by have := hxiW i hi _ hcj.2.1; omega) hgm (hsub g3))
          (IPR.load (IPR.addN (IPR.var (by rw [ly 4 (by omega),f4])) (IPR.var hci)
            (hsps _ (by omega))) (by omega) hbm (hsub c3)) (hwk _ (by omega))
      refine IEnds.iteL (ICR.lt (IPR.const (n := 0) (hwk 0 (by omega))) eP) ?_ ?_
        (by simp only [Cond.cost,Expr.cost]; omega)
      · intro hpos
        have hpos' : gg i (cl j)*bb i = 1 := by
          have : 0 < gg i (cl j)*bb i := by exact_mod_cast hpos
          omega
        have hsj := hs1 j i
        refine IEnds.setLP (IPR.subN (IPR.const (n := 1) (hwk 1 (by omega))) (IPR.var l8)
          hsj (hwk 1 (by omega))) (by simp only [Expr.cost,Cond.cost]; omega) fun σc c8 oc nc => ?_
        refine ⟨by rw [oc 9 (by omega),hci],fun y hy' => ?_,?_,?_,?_,by rw [nc,lm],rfl⟩
        · simp only [Function.update_apply,show y ≠ 9 by omega,ite_false]
          rw [oc y (by omega),ly y hy']
        · simp only [Function.update_apply,show (7 : ℕ) ≠ 9 by omega,ite_false]
          rw [oc 7 (by omega),l7]
        · simp only [Function.update_apply,show (10 : ℕ) ≠ 9 by omega,ite_false]
          rw [oc 10 (by omega),l10]
        · simp only [Function.update_apply,show (8 : ℕ) ≠ 9 by omega,ite_false,c8]
          rw [hsucc,hpos']; congr 1; omega
      · intro hz
        have hz' : gg i (cl j)*bb i = 0 := by
          have : ¬ (0 : ℤ) < ((gg i (cl j)*bb i : ℕ) : ℤ) := hz
          omega
        refine IEnds.skip ⟨hci,fun y hy' => ?_,?_,?_,?_,lm,rfl⟩
        · simp only [Function.update_apply,show y ≠ 9 by omega,ite_false]; exact ly y hy'
        · simp only [Function.update_apply,show (7 : ℕ) ≠ 9 by omega,ite_false]; exact l7
        · simp only [Function.update_apply,show (10 : ℕ) ≠ 9 by omega,ite_false]; exact l10
        · simp only [Function.update_apply,show (8 : ℕ) ≠ 9 by omega,ite_false,l8]
          rw [hsucc,hz']; congr 1; have := hs1 j i; omega
    · rintro σ'' r'' - ⟨ly,l7,-,l8,lm,rfl⟩
      exact ⟨ly,l7,l8,lm,rfl⟩
    · rintro i σ'' r'' - - ⟨ly,-⟩
      exact ⟨trivial,by simp [Expr.val,ly 2 (by omega),f2],trivial⟩
    · rintro σc rc ⟨ly,l7,l8,lm,hr⟩
      subst rc
      have l5 : σc.loc 5 = ((d1 : ℕ) : ℤ) := by rw [ly 5 (by omega),f5]
      have l6 : σc.loc 6 = ((d2 : ℕ) : ℤ) := by rw [ly 6 (by omega),f6]
      have hDj1 : Dst (d1+j) := Or.inl ⟨by omega,by omega⟩
      have hDj2 : Dst (d2+j) := Or.inr ⟨by omega,by omega⟩
      refine IEnds.storeI (b := d1+j) (IPR.addN (IPR.var l5)
        (IPR.var l7) (hsps _ (by omega))) (IPR.var l8) (by omega)
        (by simp only [Expr.cost,Cond.cost]; omega) fun σd od d1m d1o => ?_
      have l6' : σd.loc 6 = ((d2 : ℕ) : ℤ) := by rw [od,l6]
      have l7' : σd.loc 7 = ((j : ℕ) : ℤ) := by rw [od,l7]
      have l8' : σd.loc 8 = ((s j kk : ℕ) : ℤ) := by rw [od,l8]
      refine IEnds.storeLP (b := d2+j) (IPR.addN (IPR.var l6')
        (IPR.var l7') (hsps _ (by omega))) (IPR.var l8') (by omega)
        (by simp only [Expr.cost,Cond.cost]; omega) fun σe oe d2m d2o => ?_
      have hne : ∀ j' < j, d1+j ≠ d1+j' ∧ d1+j ≠ d2+j' ∧ d2+j ≠ d1+j' ∧ d2+j ≠ d2+j' :=
        fun j' hj' => by rcases hdd with h|h|h <;> refine ⟨?_,?_,?_,?_⟩ <;> omega
      refine ⟨by rw [oe,od,l7],fun y hy' => ?_,fun j' hj' => ?_,fun y hy' => ?_,
        hsub.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))⟩
      · simp only [Function.update_apply,show y ≠ 7 by omega,ite_false]
        rw [oe,od,ly y hy']
      · by_cases he : j' = j
        · subst he
          have hv2 : σe.mem (d2+j') = (s j' kk : ℤ) := d2m
          have hv1 : σe.mem (d1+j') = (s j' kk : ℤ) := by
            by_cases h12 : d1 = d2
            · rw [h12]; exact hv2
            · rw [d2o _ (by omega),d1m]
          exact ⟨hv1,hv2,Set.mem_insert_of_mem _ (Set.mem_insert _ _),Set.mem_insert _ _⟩
        · have hj'' : j' < j := by omega
          obtain ⟨n1,n2,n3,n4⟩ := hne j' hj''
          obtain ⟨m1,m2,m3,m4⟩ := hdone j' hj''
          refine ⟨?_,?_,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ m3),
            Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ m4)⟩
          · rw [d2o _ (Ne.symm n3),d1o _ (Ne.symm n1),lm]; exact m1
          · rw [d2o _ (Ne.symm n4),d1o _ (Ne.symm n2),lm]; exact m2
      · have a1 : y ≠ d1+j := fun h => hy' (h ▸ hDj1)
        have a2 : y ≠ d2+j := fun h => hy' (h ▸ hDj2)
        rw [d2o _ a2,d1o _ a1,lm]; exact hout y hy'
  · rintro σ' r' - ⟨-,hdone,hout,hsub⟩
    exact ⟨hdone,hout,hsub⟩
  · rintro j σ' r' - - ⟨hy,-⟩
    exact ⟨trivial,by simp [Expr.val,hy 2 (by omega),f2],trivial⟩
  · rintro σ' r' ⟨hdone,hout,hsub⟩
    refine IEnds.setLP (IPR.const (n := 0) (hwk 0 (by omega))) (by simp only [Expr.cost,Cond.cost]; omega)
      fun σx _ _ nx => ⟨fun j hj => ?_,fun y hy => by rw [nx]; exact hout y hy,
      hsub,fun j hj => ⟨(hdone j hj).2.2.1,(hdone j hj).2.2.2⟩⟩
    rw [nx]; exact ⟨(hdone j hj).1,(hdone j hj).2.1⟩

/-- (part) The signs of side `sd`: columns of `sd`, second labels of `!sd`. -/
theorem l2wp_signs_imeets {p : ℕ} (hP : P[p]? = some l2wpSignsBody) (c : L2wpCfg) (ok : c.Ok lim)
    {μ : ℕ → ℤ} {r : Set ℤ} (hM : c.Mem μ r) (sd : Bool) (cl bb : ℕ → ℕ)
    (hcl : ∀ j < c.G.k, μ (c.CB+c.sk sd+j) = (cl j : ℤ) ∧ cl j < c.G.W ∧
      ((c.CB+c.sk sd+j : ℕ) : ℤ) ∈ r)
    (hbb : ∀ i < c.G.k, μ (c.B2+c.sk (!sd)+i) = (bb i : ℤ) ∧ bb i ≤ 1 ∧
      ((c.B2+c.sk (!sd)+i : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d (c.sgnVals sd) μ r (l2wpSignsTime c.G.k) (fun _ μ' r' =>
      (∀ j < c.G.k,
        μ' (c.A2+c.sk sd+j) = (((∑ i ∈ Finset.range c.G.k, c.G.g i (cl j)*bb i)%2 : ℕ) : ℤ) ∧
        (sd = false →
          μ' (c.A2+2*c.G.k+j) = (((∑ i ∈ Finset.range c.G.k, c.G.g i (cl j)*bb i)%2 : ℕ) : ℤ))) ∧
      (∀ y, ¬ c.SgnW sd y → μ' y = μ y) ∧ r ⊆ r' ∧ ∀ y, c.SgnW sd y → (y : ℤ) ∈ r') := by
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := c.lay
  have hsk := c.sk_le sd
  have hsk' := c.sk_le (!sd)
  have hroom := ok.room
  have hxi := ok.xi
  have hkW := ok.kW
  have hd2 : c.A2+c.G.k ≤ c.A2+(if sd then c.G.k else 2*c.G.k) ∧
      c.A2+(if sd then c.G.k else 2*c.G.k) ≤ c.A2+2*c.G.k := by split <;> omega
  have hrc : c.pt ≤ c.rc := by omega
  have hmain := l2wp_signs_gen (p := p) (d := d) hP (μ := μ) (r := r) (xi := c.xi) (W := c.G.W)
    (kk := c.G.k) (cbA := c.CB+c.sk sd) (bbA := c.B2+c.sk (!sd)) (d1 := c.A2+c.sk sd)
    (d2 := c.A2+(if sd then c.G.k else 2*c.G.k)) c.G.g cl bb
    (fun i hi j hj => ⟨(hM.2.1 i hi j hj).1,ok.g i j,(hM.2.1 i hi j hj).2⟩) hcl hbb
    (fun y hy => by omega) (by cases sd <;> simp [L2wpCfg.sk] <;> omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) ok.sp (by have := ok.big; omega)
  refine hmain.mono le_rfl fun _ μ' r' ⟨h1,h2,h3,h4⟩ => ⟨fun j hj => ⟨(h1 j hj).1,fun hs => ?_⟩,
    fun y hy => h2 y ?_,h3,fun y hy => ?_⟩
  · subst hs; simpa using (h1 j hj).2
  · intro hy'; apply hy
    cases sd <;> simp only [L2wpCfg.SgnW,L2wpCfg.sk,Bool.false_eq_true,if_false,if_true,
      Bool.not_true,Bool.not_false,true_and,false_and,or_false] at hy' ⊢ <;> omega
  · cases sd
    · simp only [L2wpCfg.SgnW,L2wpCfg.sk,Bool.false_eq_true,if_false,true_and] at hy
      rcases hy with hy|hy
      · have := (h4 (y-c.A2) (by omega)).1
        simp only [L2wpCfg.sk,Bool.false_eq_true,if_false] at this
        rwa [show c.A2+0+(y-c.A2) = y by omega] at this
      · have := (h4 (y-(c.A2+2*c.G.k)) (by omega)).2
        simp only [Bool.false_eq_true,if_false] at this
        rwa [show c.A2+2*c.G.k+(y-(c.A2+2*c.G.k)) = y by omega] at this
    · simp only [L2wpCfg.SgnW,L2wpCfg.sk,if_true,Bool.true_eq_false,false_and,or_false] at hy
      have := (h4 (y-(c.A2+c.G.k)) (by omega)).1
      simp only [L2wpCfg.sk,if_true] at this
      rwa [show c.A2+c.G.k+(y-(c.A2+c.G.k)) = y by omega] at this

/-- The window test. -/
theorem l2wp_inside_iends {σ : State} {r : Set ℤ} {T : ℕ} {te : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {u st kk Win : ℕ} (hte : IPR lim σ r te (u : ℤ))
    (h6 : σ.loc 6 = st) (h2 : σ.loc 2 = kk) (h3 : σ.loc 3 = Win) (hu : u < kk) (hst : st < kk)
    (hw : ((2*kk : ℕ) : ℤ) ≤ lim.word) (hT : 2*te.cost+12 ≤ T)
    (hin : (u+kk-st)%kk < Win → IEnds lim P d s σ r (T-(2*te.cost+12)) Q)
    (hout : ¬ (u+kk-st)%kk < Win → Q σ r) :
    IEnds lim P d (l2wpInside te s) σ r T Q := by
  unfold l2wpInside
  have hwk : ∀ z : ℕ, z ≤ 2*kk → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hw
  refine IEnds.iteL (ICR.lt hte (IPR.var h6)) (fun hlt => ?_) (fun hge => ?_)
    (by simp only [Cond.cost,Expr.cost]; omega)
  · have hlt' : u < st := by exact_mod_cast hlt
    have hm : (u+kk-st)%kk = u+kk-st := Nat.mod_eq_of_lt (by omega)
    refine IEnds.iteL (ICR.lt (IPR.subN (IPR.addN hte (IPR.var h2) (hwk _ (by omega)))
      (IPR.var h6) (by omega) (hwk _ (by omega))) (IPR.var h3)) (fun hin' => ?_)
      (fun hout' => IEnds.skip (hout ?_)) (by simp only [Cond.cost,Expr.cost]; omega)
    · have : u+kk-st < Win := by exact_mod_cast hin'
      exact (hin (by rw [hm]; exact this)).mono (by simp only [Cond.cost,Expr.cost]; omega)
        (fun _ _ h => h)
    · rw [hm]; intro h; exact hout' (by exact_mod_cast h)
  · have hge' : st ≤ u := by have := not_lt.mp hge; exact_mod_cast this
    have hm : (u+kk-st)%kk = u-st := by
      rw [show u+kk-st = (u-st)+kk by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    refine IEnds.iteL (ICR.lt (IPR.subN hte (IPR.var h6) hge' (hwk _ (by omega))) (IPR.var h3))
      (fun hin' => ?_) (fun hout' => IEnds.skip (hout ?_))
      (by simp only [Cond.cost,Expr.cost]; omega)
    · have : u-st < Win := by exact_mod_cast hin'
      exact (hin (by rw [hm]; exact this)).mono (by simp only [Cond.cost,Expr.cost]; omega)
        (fun _ _ h => h)
    · rw [hm]; intro h; exact hout' (by exact_mod_cast h)

/-- One digit of a key code. -/
theorem l2wp_dig_iends {σ : State} {r : Set ℤ} {T : ℕ} {F S : ℕ → ℕ} {kk Win st t : ℕ}
    (opp : Bool) (h2 : σ.loc 2 = kk) (h3 : σ.loc 3 = Win)
    (h5 : σ.loc 5 = ((if opp then 1 else 0 : ℕ) : ℤ)) (h6 : σ.loc 6 = st)
    (h9 : σ.loc 9 = t) (h10 : σ.loc 10 = F t) (h11 : σ.loc 11 = S t)
    (h12 : σ.loc 12 = ((F t+2*S t : ℕ) : ℤ)) (ht : t < 2*kk) (hst : st < kk)
    (hw : ((2*kk : ℕ) : ℤ) ≤ lim.word) (hS : S t ≤ 1) (h4 : (4 : ℤ) ≤ lim.word) (hT : 40 ≤ T) :
    IEnds lim P d (.ite (v 9 <' v 2)
      (.ite (v 5 =' k 0) (l2wpInside (v 9) (.set 12 (v 10))) .skip)
      (.ite (v 5 =' k 1) (l2wpInside (v 9 -' v 2) (.set 12 (k 2 *' v 11))) .skip)) σ r T
      (fun σ' r' => σ'.loc 12 = (l2wpDig F S kk Win opp st t : ℤ) ∧
        (∀ y, y ≠ 12 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) := by
  have hstm : st%kk = st := Nat.mod_eq_of_lt hst
  have hwk : ∀ z : ℕ, z ≤ 4 → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ 4 := by exact_mod_cast hz
    omega
  have hwk2 : ∀ z : ℕ, z ≤ 2*kk → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hw
  refine IEnds.iteL (ICR.lt (IPR.var h9) (IPR.var h2)) (fun hlt => ?_) (fun hge => ?_)
    (by simp only [Cond.cost,Expr.cost]; omega)
  · have hlt' : t < kk := by exact_mod_cast hlt
    refine IEnds.iteL (ICR.eq (IPR.var h5) (IPR.const (n := 0) (hwk 0 (by omega))))
      (fun he => ?_) (fun hne => ?_) (by simp only [Cond.cost,Expr.cost]; omega)
    · have hopp : opp = false := by cases opp <;> simp_all
      subst hopp
      refine l2wp_inside_iends (IPR.var h9) h6 h2 h3 hlt' hst hw
        (by simp only [Cond.cost,Expr.cost]; omega) (fun hin => ?_)
        (fun hout => ⟨?_,fun y _ => rfl,rfl,rfl⟩)
      · refine IEnds.setLP (IPR.var h10) (by simp only [Cond.cost,Expr.cost]; omega)
          fun σ' a o n => ⟨?_,o,n,rfl⟩
        rw [a]; simp [l2wpDig,hlt',hstm,hin]
      · rw [h12]; simp [l2wpDig,hlt',hstm,hout]
    · have hopp : opp = true := by cases opp <;> simp_all
      subst hopp
      refine IEnds.skip ⟨?_,fun y _ => rfl,rfl,rfl⟩
      rw [h12]; simp [l2wpDig,hlt']
  · have hge' : kk ≤ t := by have := not_lt.mp hge; exact_mod_cast this
    refine IEnds.iteL (ICR.eq (IPR.var h5) (IPR.const (n := 1) (hwk 1 (by omega))))
      (fun he => ?_) (fun hne => ?_) (by simp only [Cond.cost,Expr.cost]; omega)
    · have hopp : opp = true := by cases opp <;> simp_all
      subst hopp
      refine l2wp_inside_iends (u := t-kk) (IPR.subN (IPR.var h9) (IPR.var h2) hge'
        (hwk2 _ (by omega))) h6 h2 h3 (by omega) hst hw
        (by simp only [Cond.cost,Expr.cost]; omega) (fun hin => ?_)
        (fun hout => ⟨?_,fun y _ => rfl,rfl,rfl⟩)
      · refine IEnds.setLP (IPR.mulN (IPR.const (n := 2) (hwk 2 (by omega))) (IPR.var h11)
          (hwk _ (by omega))) (by simp only [Cond.cost,Expr.cost]; omega)
          fun σ' a o n => ⟨?_,o,n,rfl⟩
        rw [a]; simp [l2wpDig,show ¬ t < kk by omega,hstm,hin]
      · rw [h12]; simp [l2wpDig,show ¬ t < kk by omega,hstm,hout]
    · have hopp : opp = false := by cases opp <;> simp_all
      subst hopp
      refine IEnds.skip ⟨?_,fun y _ => rfl,rfl,rfl⟩
      rw [h12]; simp [l2wpDig,show ¬ t < kk by omega]

set_option maxHeartbeats 1000000 in
/-- (part) One key code by Horner's rule. -/
theorem l2wp_key_imeets {p : ℕ} (hP : P[p]? = some l2wpKeyBody) {μ : ℕ → ℤ} {r : Set ℤ}
    {A1 A2 kk Win st : ℕ} (sd opp : Bool) (F S : ℕ → ℕ)
    (hF : ∀ t < 2*kk, μ (A1+(if sd then kk else 0)+t) = (F t : ℤ) ∧ F t ≤ 1 ∧
      ((A1+(if sd then kk else 0)+t : ℕ) : ℤ) ∈ r)
    (hS : ∀ t < 2*kk, μ (A2+(if sd then kk else 0)+t) = (S t : ℤ) ∧ S t ≤ 1 ∧
      ((A2+(if sd then kk else 0)+t : ℕ) : ℤ) ∈ r)
    (hst : st < kk) (hroom : A1+3*kk ≤ lim.space ∧ A2+3*kk ≤ lim.space)
    (hsp : (lim.space : ℤ) ≤ lim.word) (hw : ((4^(2*kk) : ℕ) : ℤ) ≤ lim.word)
    (hc : (4 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(A1 : ℤ),(A2 : ℤ),(kk : ℤ),(Win : ℤ),(if sd then 1 else 0),
        (if opp then 1 else 0),(st : ℤ)] μ r (l2wpKeyTime kk)
      (fun ret μ' r' => ret = (l2wpKeyOf F S kk Win opp st : ℤ) ∧ μ' = μ ∧ r' = r) := by
  refine IMeets.of_body hP ?_
  have h4w : (4 : ℤ) ≤ lim.word := hc
  set sdn : ℕ := if sd then 1 else 0 with hsdn
  set opn : ℕ := if opp then 1 else 0 with hopn
  have hsk : (if sd then kk else 0) = sdn*kk := by cases sd <;> simp [hsdn]
  have hsdn1 : sdn ≤ 1 := by cases sd <;> simp [hsdn]
  have hsdk : sdn*kk ≤ kk := by cases sd <;> simp [hsdn]
  set dig : ℕ → ℕ := fun t => l2wpDig F S kk Win opp st t with hdig
  set acc : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, dig (2*kk-j+i)*4^i with hacc
  have hdig3 : ∀ t < 2*kk, dig t ≤ 3 := fun t ht => by
    have := (hF t ht).2.1; have := (hS t ht).2.1
    simp only [hdig,l2wpDig]; split_ifs <;> omega
  have hacc_succ : ∀ j < 2*kk, acc (j+1) = 4*acc j+dig (2*kk-1-j) := by
    intro j hj
    simp only [hacc]
    rw [Finset.sum_range_succ',Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show 2*kk-(j+1)+(i+1) = 2*kk-j+i by omega,pow_succ]; ring
    · simp [show 2*kk-(j+1) = 2*kk-1-j by omega]
  have hacc_lt : ∀ j ≤ 2*kk, acc j < 4^j := by
    intro j
    induction j with
    | zero => intro _; simp [hacc]
    | succ j ih =>
      intro hj
      rw [hacc_succ j (by omega),pow_succ]
      have := ih (by omega); have := hdig3 (2*kk-1-j) (by omega)
      omega
  have hacc_fin : acc (2*kk) = l2wpKeyOf F S kk Win opp st := by
    simp [hacc,hdig,l2wpKeyOf]
  have h4m : ∀ j ≤ 2*kk, 4^j ≤ 4^(2*kk) := fun j hj => Nat.pow_le_pow_right (by norm_num) hj
  have hsps : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : ((z : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hwk : ∀ z : ℕ, z ≤ 4 → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ 4 := by exact_mod_cast hz
    omega
  have hkw : ∀ z : ℕ, z ≤ 4^(2*kk) → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hw
  have h2k : ((2*kk : ℕ) : ℤ) ≤ lim.word := hsps _ (by omega)
  set σ0 : State := ⟨frame [(A1 : ℤ),(A2 : ℤ),(kk : ℤ),(Win : ℤ),(if sd then 1 else 0),
    (if opp then 1 else 0),(st : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = A1 := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = A2 := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = kk := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = Win := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = ((sdn : ℕ) : ℤ) := by cases sd <;> simp [hσ0,frame,hsdn]
  have f5 : σ0.loc 5 = ((opn : ℕ) : ℤ) := by cases opp <;> simp [hσ0,frame,hopn]
  have f6 : σ0.loc 6 = st := by simp [hσ0,frame]
  unfold l2wpKeyBody
  refine IEnds.setI (IPR.const (r := r) (σ := σ0) (n := 0) (hwk 0 (by omega)))
    (by simp only [Expr.cost,l2wpKeyTime]; omega) fun σ1 a1 o1 n1 => ?_
  have htime : 2*kk*(3+80+7)+3+5+4 ≤ l2wpKeyTime kk := by unfold l2wpKeyTime; omega
  refine IEnds.thenI (2*kk*(3+80+7)+3+5) (IEnds.for (i := 8) (hi := k 2 *' v 2) (b := 80)
    (n := 2*kk)
    (Q := fun σ' r' => σ'.loc 7 = (acc (2*kk) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
    (fun j σ' r' => (∀ y < 7, σ'.loc y = σ0.loc y) ∧ σ'.loc 7 = (acc j : ℤ) ∧ σ'.mem = μ ∧
      r' = r) ?_ ?_ ?_ ?_ h2k (by simp only [Expr.cost]; omega))
    (by simp only [Expr.cost]; omega) ?_
  · refine ⟨fun y hy => ?_,?_,by simp [n1,hσ0],rfl⟩
    · simp only [Function.update_apply,show y ≠ 8 by omega,ite_false]; rw [o1 y (by omega)]
    · simp only [Function.update_apply,show (7 : ℕ) ≠ 8 by omega,ite_false,a1]; simp [hacc]
  · rintro j σ' r' hj hcj ⟨hy,h7,hm,hr⟩
    subst r'
    have l : ∀ y < 7, σ'.loc y = σ0.loc y := hy
    have l2 : σ'.loc 2 = kk := by rw [l 2 (by omega),f2]
    set t := 2*kk-1-j with ht
    have htk : t < 2*kk := by omega
    have e9 := IPR.subN (IPR.subN (r := r) (IPR.mulN (IPR.const (n := 2) (hwk 2 (by omega)))
      (IPR.var (lim := lim) (σ := σ') l2) h2k) (IPR.const (n := 1) (hwk 1 (by omega)))
      (by omega) h2k) (IPR.var (lim := lim) (σ := σ') (r := r) hcj) (by omega)
      (hsps _ (by omega))
    rw [← ht] at e9
    refine IEnds.setI e9 (by simp only [Expr.cost]; omega) fun σa a9 oa na => ?_
    have la : ∀ y < 7, σa.loc y = σ0.loc y := fun y hy' => by rw [oa y (by omega),l y hy']
    obtain ⟨F1,F2,F3⟩ := hF t htk
    obtain ⟨S1,S2,S3⟩ := hS t htk
    have eF : IPR lim σa r (M (v 0 +' v 4 *' v 2 +' v 9)) (F t : ℤ) := by
      refine IPR.load (z := A1+sdn*kk+t) (IPR.addN (IPR.addN (IPR.var (by rw [la 0 (by omega),f0]))
        (IPR.mulN (IPR.var (by rw [la 4 (by omega),f4])) (IPR.var (by rw [la 2 (by omega),f2]))
        (hsps _ (by omega))) (hsps _ (by omega))) (IPR.var a9) (hsps _ (by omega)))
        (by omega) (by rw [na,hm,← hsk]; exact F1) (by rw [← hsk]; exact F3)
    refine IEnds.setI eF (by simp only [Expr.cost]; omega) fun σb b10 ob nb => ?_
    have lb : ∀ y < 7, σb.loc y = σ0.loc y := fun y hy' => by rw [ob y (by omega),la y hy']
    have eS : IPR lim σb r (M (v 1 +' v 4 *' v 2 +' v 9)) (S t : ℤ) := by
      refine IPR.load (z := A2+sdn*kk+t) (IPR.addN (IPR.addN (IPR.var (by rw [lb 1 (by omega),f1]))
        (IPR.mulN (IPR.var (by rw [lb 4 (by omega),f4])) (IPR.var (by rw [lb 2 (by omega),f2]))
        (hsps _ (by omega))) (hsps _ (by omega))) (IPR.var (by rw [ob 9 (by omega),a9]))
        (hsps _ (by omega))) (by omega) (by rw [nb,na,hm,← hsk]; exact S1)
        (by rw [← hsk]; exact S3)
    refine IEnds.setI eS (by simp only [Expr.cost]; omega) fun σc c11 oc nc => ?_
    have lc : ∀ y < 7, σc.loc y = σ0.loc y := fun y hy' => by rw [oc y (by omega),lb y hy']
    have c10 : σc.loc 10 = F t := by rw [oc 10 (by omega),b10]
    refine IEnds.setI (IPR.addN (IPR.var c10) (IPR.mulN (IPR.const (n := 2) (hwk 2 (by omega)))
      (IPR.var c11) (hwk _ (by omega))) (hwk _ (by omega))) (by simp only [Expr.cost]; omega)
      fun σd d12 od nd => ?_
    have ld : ∀ y < 7, σd.loc y = σ0.loc y := fun y hy' => by rw [od y (by omega),lc y hy']
    refine IEnds.thenI 40 (l2wp_dig_iends (F := F) (S := S) (Win := Win) opp
      (by rw [ld 2 (by omega),f2]) (by rw [ld 3 (by omega),f3]) (by rw [ld 5 (by omega),f5])
      (by rw [ld 6 (by omega),f6]) (by rw [od 9 (by omega),oc 9 (by omega),ob 9 (by omega),a9])
      (by rw [od 10 (by omega),c10]) (by rw [od 11 (by omega),c11]) d12 htk hst h2k S2
      h4w le_rfl) (by simp only [Expr.cost]; omega) fun σe re ⟨e12,oe,ne,hre⟩ => ?_
    subst re
    have le7 : σe.loc 7 = (acc j : ℤ) := by
      rw [oe 7 (by omega),od 7 (by omega),oc 7 (by omega),ob 7 (by omega),oa 7 (by omega),h7]
    have hnext := hacc_succ j hj
    have hlt := hacc_lt (j+1) (by omega)
    have hval : 4*acc j+l2wpDig F S kk Win opp st t < 4^(2*kk) := by
      have := h4m (j+1) (by omega)
      have e : acc (j+1) = 4*acc j+l2wpDig F S kk Win opp st t := hnext
      omega
    refine IEnds.setLP (IPR.addN (IPR.mulN (IPR.const (n := 4) (hwk 4 le_rfl)) (IPR.var le7)
      (hkw _ (by omega))) (IPR.var e12) (hkw _ (by omega)))
      (by simp only [Expr.cost]; omega) fun σf f7 of nf => ?_
    refine ⟨by rw [of 8 (by omega),oe 8 (by omega),od 8 (by omega),oc 8 (by omega),
      ob 8 (by omega),oa 8 (by omega),hcj],fun y hy' => ?_,?_,by rw [nf,ne,nd,nc,nb,na,hm],rfl⟩
    · simp only [Function.update_apply,show y ≠ 8 by omega,ite_false]
      rw [of y (by omega),oe y (by omega),ld y hy']
    · simp only [Function.update_apply,show (7 : ℕ) ≠ 8 by omega,ite_false,f7]
      rw [hnext]
  · rintro σ' r' - ⟨-,h7,hm,hr⟩
    exact ⟨h7,hm,hr⟩
  · rintro j σ' r' - - ⟨hy,-⟩
    have h := IPR.mulN (r := r') (IPR.const (σ := σ') (n := 2) (hwk 2 (by omega)))
      (IPR.var (lim := lim) (by rw [hy 2 (by omega),f2])) h2k
    exact ⟨h.1,h.2.1,h.2.2⟩
  · rintro σ' r' ⟨h7,hm,hr⟩
    exact IEnds.setLP (IPR.var h7) (by simp only [Expr.cost]; omega)
      fun σx x0 _ nx => ⟨by rw [x0,hacc_fin],by rw [nx,hm],hr⟩

end Procs

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IPairsPre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, pairs: the entry prelude

The entry reads the setup record and the pass context and computes the layout registers
`3 … 33` (`l2wpRegs`). The register file is carried as one `L2wpRegsAt` statement (a `∀`), so
`omega` never sees the register equations.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The entry registers `0 … 33`. -/
def l2wpRegs (c : L2wpCfg) (rr lay stop s Mm a L : ℕ) : List ℕ :=
  [0,rr,c.pw,lay,stop,c.srt,c.xi,c.Bc,c.G.n,c.ab,s,c.p,Mm,c.G.W,c.G.k,a,c.G.side,c.G.K2,
    c.G.K4,c.G.width,c.G.Win,L,c.LP,c.pw,c.A1,c.A2,c.B2,c.MB,c.CB,c.pt,c.S,c.G.n*c.G.n,c.rc,c.E]

/-- Registers `1 … m-1` hold `vals`. -/
def L2wpRegsAt (vals : List ℕ) (m : ℕ) (loc : ℕ → ℤ) : Prop :=
  ∀ y, 1 ≤ y → y < m → loc y = ((vals.getD y 0 : ℕ) : ℤ)

theorem L2wpRegsAt.step {vals : List ℕ} {m : ℕ} {loc loc' : ℕ → ℤ} (h : L2wpRegsAt vals m loc)
    (hx : loc' m = ((vals.getD m 0 : ℕ) : ℤ)) (ho : ∀ y, y ≠ m → loc' y = loc y) :
    L2wpRegsAt vals (m+1) loc' := by
  intro y h1 h2
  by_cases hy : y = m
  · subst hy; exact hx
  · rw [ho y hy]; exact h y h1 (by omega)

theorem L2wpRegsAt.mono {vals : List ℕ} {m m' : ℕ} {loc : ℕ → ℤ} (h : L2wpRegsAt vals m loc)
    (hm : m' ≤ m) : L2wpRegsAt vals m' loc := fun y h1 h2 => h y h1 (by omega)

theorem L2wpRegsAt.frame {vals : List ℕ} {m : ℕ} {loc loc' : ℕ → ℤ} (h : L2wpRegsAt vals m loc)
    (ho : ∀ y, y < m → loc' y = loc y) : L2wpRegsAt vals m loc' := fun y h1 h2 => by
  rw [ho y h2]; exact h y h1 h2

theorem L2wpRegsAt.reg {vals : List ℕ} {m : ℕ} {loc : ℕ → ℤ} (h : L2wpRegsAt vals m loc)
    (y : ℕ) (h1 : 1 ≤ y) (h2 : y < m) {w : ℕ} (hw : vals.getD y 0 = w) : loc y = (w : ℤ) := by
  rw [h y h1 h2, hw]

section Rules

variable {lim : Limits} {P : Program} {d : ℕ}

theorem L2wpRegsAt.ipr {vals : List ℕ} {m : ℕ} {σ : State} {r : Set ℤ}
    (h : L2wpRegsAt vals m σ.loc) (y : ℕ) (h1 : 1 ≤ y) (h2 : y < m) {w : ℕ}
    (hw : vals.getD y 0 = w) : IPR lim σ r (v y) (w : ℤ) :=
  IPR.var (h.reg y h1 h2 hw)

/-- `m := e ; rest` extends the register file. -/
theorem l2wp_setR {vals : List ℕ} {m : ℕ} {σ : State} {r : Set ℤ} {rest : Stmt}
    {Q : State → Set ℤ → Prop} {T : ℕ} {e : Expr} {w : ℕ} (hR : L2wpRegsAt vals m σ.loc)
    (he : IPR lim σ r e (w : ℤ)) (hv : vals.getD m 0 = w) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, L2wpRegsAt vals (m+1) σ'.loc → σ'.mem = σ.mem →
      IEnds lim P d rest σ' r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set m e ;; rest) σ r T Q :=
  IEnds.setI he hT fun σ' a o n => h σ' (hR.step (by rw [a,hv]) o) n

/-- `m := call p args ; rest` extends the register file. -/
theorem l2wp_callR {vals : List ℕ} {m : ℕ} {σ : State} {r : Set ℤ} {rest : Stmt}
    {Q : State → Set ℤ → Prop} {T p T' : ℕ} {args : List Expr} {vs : List ℤ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {w : ℕ} (hR : L2wpRegsAt vals m σ.loc)
    (hp : IMeets lim P p (d+1) vs σ.mem r T' R)
    (hRet : ∀ ret μ' r', R ret μ' r' → ret = (w : ℤ) ∧ μ' = σ.mem ∧ r ⊆ r')
    (hargs : List.Forall₂ (IPR lim σ r) args vs) (hd : d < lim.depth) (hv : vals.getD m 0 = w)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ (σ' : State) (r' : Set ℤ), L2wpRegsAt vals (m+1) σ'.loc → σ'.mem = σ.mem → r ⊆ r' →
      IEnds lim P d rest σ' r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args m ;; rest) σ r T Q :=
  IEnds.callI hp hargs hd hT fun ret μ' r' hR' σ' a o n => by
    obtain ⟨h1,h2,h3⟩ := hRet _ _ _ hR'
    exact h σ' r' (hR.step (by rw [a,h1,hv]) o) (by rw [n,h2]) h3

/-! ## Bridges for the layout primitives -/

theorem l2wp_clog_imeets {p s q B : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[p]? = some pcClog4Body)
    (hB : (B : ℤ) ≤ lim.word) (hB4 : 4^Nat.clog 4 (s*q) ≤ B) (hB1 : 4 ≤ B) :
    IMeets lim P p d [(s : ℤ),q] μ r (12*Nat.clog 4 (s*q)+20)
      (fun ret μ' r' => ret = (Nat.clog 4 (s*q) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(s : ℤ),q] μ (12*Nat.clog 4 (s*q)+20)
      (fun ret μ' => ret = (Nat.clog 4 (s*q) : ℤ) ∧ μ' = μ) :=
    ⟨_,hP,pcClog4_ends hB hB4 hB1⟩
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
  intro body out t hb he
  rw [hP,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p b h; simp at h) pcLayout_noHeap.1 r
  exact ⟨r',h,h.keeps⟩

theorem l2wp_ceil_imeets {p M T B : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[p]? = some pcCeilBody)
    (hB : (B : ℤ) ≤ lim.word) (hT : ∀ j, j < T ↔ 1000*j < 10107*M)
    (hBT : 1000*T+1000 ≤ B) (hBN : 10107*M ≤ B) (hB1 : 10107 ≤ B) :
    IMeets lim P p d [(M : ℤ)] μ r (10*T+20)
      (fun ret μ' r' => ret = (T : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(M : ℤ)] μ (10*T+20) (fun ret μ' => ret = (T : ℤ) ∧ μ' = μ) :=
    ⟨_,hP,pcCeil_ends hB hT hBT hBN hB1⟩
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
  intro body out t hb he
  rw [hP,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p b h; simp at h) pcLayout_noHeap.2.1 r
  exact ⟨r',h,h.keeps⟩

theorem l2wp_pow2_imeets {p e B : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[p]? = some pcPow2Body)
    (hB : (B : ℤ) ≤ lim.word) (hBe : 2^e ≤ B) (hB2 : 2 ≤ B) :
    IMeets lim P p d [(e : ℤ)] μ r (12*e+20)
      (fun ret μ' r' => ret = ((2^e : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(e : ℤ)] μ (12*e+20)
      (fun ret μ' => ret = ((2^e : ℕ) : ℤ) ∧ μ' = μ) :=
    ⟨_,hP,pcPow2_ends hB hBe hB2⟩
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
  intro body out t hb he
  rw [hP,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p b h; simp at h) pcLayout_noHeap.2.2.1 r
  exact ⟨r',h,h.keeps⟩

theorem l2wp_log_imeets {p n B : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[p]? = some pcLogBody)
    (hn : 0 < n) (hB : (B : ℤ) ≤ lim.word) (hBn : 2*n+2 ≤ B) :
    IMeets lim P p d [(n : ℤ)] μ r (14*(Nat.log 2 n+1)+20)
      (fun ret μ' r' => ret = ((Nat.log 2 n+1 : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(n : ℤ)] μ (14*(Nat.log 2 n+1)+20)
      (fun ret μ' => ret = ((Nat.log 2 n+1 : ℕ) : ℤ) ∧ μ' = μ) :=
    ⟨_,hP,pcLog_ends hn hB hBn⟩
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
  intro body out t hb he
  rw [hP,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p b h; simp at h) pcLayout_noHeap.2.2.2.1 r
  exact ⟨r',h,h.keeps⟩

/-! ## The loads -/

set_option maxHeartbeats 1000000 in
/-- Registers `3 … 11`: the record and the pass context. -/
theorem l2wp_pre_loads {c : L2wpCfg} {rr lay stop s Mm a L : ℕ} {σ : State} {r0 : Set ℤ}
    {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ}
    (hR : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 3 σ.loc)
    (m1 : σ.mem (rr+1) = c.srt) (m2 : σ.mem (rr+2) = c.xi) (m3 : σ.mem (rr+3) = lay)
    (m4 : σ.mem (rr+4) = c.Bc) (m10 : σ.mem (lay+10) = stop) (c0 : σ.mem stop = c.G.n)
    (c2 : σ.mem (stop+2) = c.ab) (c5 : σ.mem (stop+5) = s) (c6 : σ.mem (stop+6) = c.p)
    (l1 : ((rr+1 : ℕ) : ℤ) ∈ r0) (l2 : ((rr+2 : ℕ) : ℤ) ∈ r0) (l3 : ((rr+3 : ℕ) : ℤ) ∈ r0)
    (l4 : ((rr+4 : ℕ) : ℤ) ∈ r0) (l10 : ((lay+10 : ℕ) : ℤ) ∈ r0) (k0 : ((stop : ℕ) : ℤ) ∈ r0)
    (k2 : ((stop+2 : ℕ) : ℤ) ∈ r0) (k5 : ((stop+5 : ℕ) : ℤ) ∈ r0) (k6 : ((stop+6 : ℕ) : ℤ) ∈ r0)
    (hs1 : rr+4 < lim.space) (hs2 : lay+10 < lim.space) (hs3 : stop+6 < lim.space)
    (hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word) (hT : 45 ≤ T)
    (h : ∀ σ' : State, L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 12 σ'.loc → σ'.mem = σ.mem →
      IEnds lim P d rest σ' r0 (T-45) Q) :
    IEnds lim P d (.set 3 (M (v 1 +' k 3)) ;; .set 4 (M (v 3 +' k 10)) ;; .set 5 (M (v 1 +' k 1)) ;;
      .set 6 (M (v 1 +' k 2)) ;; .set 7 (M (v 1 +' k 4)) ;; .set 8 (M (v 4)) ;;
      .set 9 (M (v 4 +' k 2)) ;; .set 10 (M (v 4 +' k 5)) ;; .set 11 (M (v 4 +' k 6)) ;; rest)
      σ r0 T Q := by
  have hc (n : ℕ) (hn : n ≤ 10) : (n : ℤ) ≤ lim.word := hw n (by omega)
  refine l2wp_setR hR (IPR.load (IPR.addN (hR.ipr 1 (by decide) (by decide) (w := rr) rfl)
    (IPR.const (hc 3 (by norm_num))) (hw _ (by omega))) (by omega) m3 l3) rfl
    (by simp only [Expr.cost]; omega) fun σ1 R1 n1 => ?_
  refine l2wp_setR (w := stop) R1 (IPR.load (IPR.addN (R1.ipr 3 (by decide) (by decide) (w := lay) rfl)
    (IPR.const (hc 10 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n1,m10]) l10) rfl
    (by simp only [Expr.cost]; omega) fun σ2 R2 n2 => ?_
  refine l2wp_setR (w := c.srt) R2 (IPR.load (IPR.addN (R2.ipr 1 (by decide) (by decide) (w := rr) rfl)
    (IPR.const (hc 1 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n2,n1,m1]) l1) rfl
    (by simp only [Expr.cost]; omega) fun σ3 R3 n3 => ?_
  refine l2wp_setR (w := c.xi) R3 (IPR.load (IPR.addN (R3.ipr 1 (by decide) (by decide) (w := rr) rfl)
    (IPR.const (hc 2 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n3,n2,n1,m2]) l2) rfl
    (by simp only [Expr.cost]; omega) fun σ4 R4 n4 => ?_
  refine l2wp_setR (w := c.Bc) R4 (IPR.load (IPR.addN (R4.ipr 1 (by decide) (by decide) (w := rr) rfl)
    (IPR.const (hc 4 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n4,n3,n2,n1,m4]) l4)
    rfl (by simp only [Expr.cost]; omega) fun σ5 R5 n5 => ?_
  refine l2wp_setR (w := c.G.n) R5 (IPR.load (R5.ipr 4 (by decide) (by decide) (w := stop) rfl) (by omega)
    (by rw [n5,n4,n3,n2,n1,c0]) k0) rfl (by simp only [Expr.cost]; omega) fun σ6 R6 n6 => ?_
  refine l2wp_setR (w := c.ab) R6 (IPR.load (IPR.addN (R6.ipr 4 (by decide) (by decide) (w := stop) rfl)
    (IPR.const (hc 2 (by norm_num))) (hw _ (by omega))) (by omega)
    (by rw [n6,n5,n4,n3,n2,n1,c2]) k2) rfl (by simp only [Expr.cost]; omega) fun σ7 R7 n7 => ?_
  refine l2wp_setR (w := s) R7 (IPR.load (IPR.addN (R7.ipr 4 (by decide) (by decide) (w := stop) rfl)
    (IPR.const (hc 5 (by norm_num))) (hw _ (by omega))) (by omega)
    (by rw [n7,n6,n5,n4,n3,n2,n1,c5]) k5) rfl (by simp only [Expr.cost]; omega) fun σ8 R8 n8 => ?_
  refine l2wp_setR (w := c.p) R8 (IPR.load (IPR.addN (R8.ipr 4 (by decide) (by decide) (w := stop) rfl)
    (IPR.const (hc 6 (by norm_num))) (hw _ (by omega))) (by omega)
    (by rw [n8,n7,n6,n5,n4,n3,n2,n1,c6]) k6) rfl (by simp only [Expr.cost]; omega)
    fun σ9 R9 n9 => ?_
  refine (h σ9 R9 (by rw [n9,n8,n7,n6,n5,n4,n3,n2,n1])).mono (by simp only [Expr.cost]; omega)
    (fun _ _ h => h)

/-- Cost arithmetic of straight-line code. -/
macro "pcost" : tactic => `(tactic| (simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,
  List.sum_cons,List.sum_nil,Nat.reduceAdd,Nat.reduceMul]; omega))

set_option maxHeartbeats 4000000 in
/-- Registers `12 … 21`: `M`, `W`, `k`, `a`, `side`, `2^k`, `4^k`, `width`, `l2Win`, `log₂ n+1`. -/
theorem l2wp_pre_calls {b : ℕ} (hInst : Installed P b (l2wipLib b)) (hd : d < lim.depth)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) {fr srt xi rr lay stop : ℕ}
    (ok : (l2wpCfgOf x hp fr srt xi).Ok lim) (hwN : (((2*x.n)^132 : ℕ) : ℤ) ≤ lim.word)
    {σ : State} {r0 : Set ℤ} {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ}
    (hR : L2wpRegsAt (l2wpRegs (l2wpCfgOf x hp fr srt xi) rr lay stop x.s (mid x hp) (l2wpA x)
      (Nat.log 2 x.n+1)) 12 σ.loc)
    (hT : 400*(pcW x hp+l2wpLP x hp+10) ≤ T)
    (h : ∀ (σ' : State) (r' : Set ℤ), L2wpRegsAt (l2wpRegs (l2wpCfgOf x hp fr srt xi) rr lay stop
      x.s (mid x hp) (l2wpA x) (Nat.log 2 x.n+1)) 22 σ'.loc → σ'.mem = σ.mem → r0 ⊆ r' →
      IEnds lim P d rest σ' r' (T-400*(pcW x hp+l2wpLP x hp+10)) Q) :
    IEnds lim P d (.call (b+1) [v 10,v 11] 12 ;; .call (b+2) [v 12] 13 ;; .set 14 (v 13 -' v 12) ;;
      .call (b+1) [k 1,v 11] 15 ;; .call (b+3) [v 15] 16 ;; .call (b+3) [v 14] 17 ;;
      .set 18 (v 17 *' v 17) ;; .set 19 (v 7 *' v 18) ;; .set 20 (k 0) ;;
      .while (k 25 *' v 20 +' k 25 <' k 36 *' v 12 +' k 25) (.set 20 (v 20 +' k 1)) ;;
      .call (b+4) [v 8] 21 ;; rest) σ r0 T Q := by
  obtain ⟨-,hClog,hCeil,hPow,hLog,-⟩ := l2wipLib_get hInst
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := (l2wpCfgOf x hp fr srt xi).lay
  have hroom := ok.room
  have hsp := ok.sp
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy => by
    have : ((y : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hy
    omega
  obtain ⟨hMid,hWM,hMW,h4M,h2W4,hsp2n,-,-⟩ := pcLayout_size x hp hn hs hFit
  obtain ⟨hTiff,-,-⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  have hWT := (hTiff (pcW x hp)).not.mp (lt_irrefl _)
  obtain ⟨hside0,hsidep,hpside,hside4⟩ := oracleUnitSide_bounds hp
  have hNB1 : 2^20*(2*x.n) ≤ (2*x.n)^132 := by
    calc 2^20*(2*x.n) ≤ (2*x.n)^20*(2*x.n) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 20)
      _ = (2*x.n)^21 := by ring
      _ ≤ (2*x.n)^132 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hNB4 : (2*x.n)^4 ≤ (2*x.n)^132 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hwN' : ∀ y : ℕ, y ≤ (2*x.n)^132 → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hwN
  have hgW : (l2wpCfgOf x hp fr srt xi).G.W = pcW x hp := rfl
  have hgk : (l2wpCfgOf x hp fr srt xi).G.k = outer x hp := rfl
  have hgn : (l2wpCfgOf x hp fr srt xi).G.n = x.n := rfl
  have hgL : (l2wpCfgOf x hp fr srt xi).LP = l2wpLP x hp := rfl
  have hWk : pcW x hp = mid x hp+outer x hp := rfl
  have hA4 : 4^l2wpA x = oracleUnitSide x.p*oracleUnitSide x.p := by
    show 4^l2wpA x = 2^l2wpA x*2^l2wpA x
    rw [← mul_pow]; norm_num
  have hpsp : x.p ≤ x.s*x.p := Nat.le_mul_of_pos_left _ (by omega)
  have hLP : l2wpLP x hp = pcW x hp+l2wpA x+(Nat.log 2 x.n+1) := rfl
  have hAM : l2wpA x ≤ mid x hp := by
    show Nat.clog 4 x.p ≤ Nat.clog 4 (x.s*x.p)
    exact Nat.clog_mono_right 4 hpsp
  have hmidE : Nat.clog 4 (x.s*x.p) = mid x hp := rfl
  have hclog1 : Nat.clog 4 (1*x.p) = l2wpA x := by rw [Nat.one_mul]; rfl
  have hmid4 : mid x hp < 4^mid x hp := Nat.lt_pow_self (by norm_num)
  have hWin : l2Win x hp = (36*mid x hp+24)/25 := rfl
  have hWink : l2Win x hp ≤ outer x hp := by omega
  have hlogn : Nat.log 2 x.n < x.n := Nat.log_lt_self 2 hn.ne'
  have h2k : 2^outer x hp ≤ 2^pcW x hp := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hK2 := ok.K2
  have hK4 := ok.K4
  have hwd := ok.width
  have hBc1 := ok.Bc1
  have hwide : ∀ y : ℕ, y ≤ (l2wpCfgOf x hp fr srt xi).G.width → (y : ℤ) ≤ lim.word := by
    intro y hy
    have h1 : 1 ≤ 2^(l2wpCfgOf x hp fr srt xi).LP := Nat.one_le_two_pow
    have h2 : (l2wpCfgOf x hp fr srt xi).G.width ≤
        ((l2wpCfgOf x hp fr srt xi).G.width+(l2wpCfgOf x hp fr srt xi).G.side)*
          2^(l2wpCfgOf x hp fr srt xi).LP :=
      le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ h1)
    exact le_trans (by exact_mod_cast hy.trans h2) ok.wDiv
  have hK4w : (l2wpCfgOf x hp fr srt xi).G.K4 ≤ (l2wpCfgOf x hp fr srt xi).G.width := by
    rw [hwd]; exact Nat.le_mul_of_pos_left _ hBc1
  -- `M`
  refine l2wp_callR (w := mid x hp) hR (l2wp_clog_imeets (d := d+1) hClog hwN
    (by rw [hmidE]; omega) (by omega)) (fun _ _ _ h => h)
    (.cons (hR.ipr 10 (by decide) (by decide) (w := x.s) rfl)
      (.cons (hR.ipr 11 (by decide) (by decide) (w := x.p) rfl) .nil)) hd rfl (by pcost)
    fun σ1 r1 R1 n1 s1 => ?_
  -- `W`
  refine l2wp_callR (w := pcW x hp) R1 (l2wp_ceil_imeets (d := d+1) hCeil hwN hTiff
    (by omega) (by omega) (by omega)) (fun _ _ _ h => h)
    (.cons (R1.ipr 12 (by decide) (by decide) (w := mid x hp) rfl) .nil) hd rfl (by pcost)
    fun σ2 r2 R2 n2 s2 => ?_
  -- `k`
  refine l2wp_setR (w := outer x hp) R2 (IPR.eq (IPR.subN (R2.ipr 13 (by decide) (by decide)
    (w := pcW x hp) rfl) (R2.ipr 12 (by decide) (by decide) (w := mid x hp) rfl) hMW
    (hw _ (by omega))) (by rw [hWk,Nat.add_sub_cancel_left])) rfl (by pcost) fun σ3 R3 n3 => ?_
  -- `a`
  refine l2wp_callR (w := l2wpA x) R3 (l2wp_clog_imeets (d := d+1) (s := 1) (q := x.p) hClog hwN
    (by rw [hclog1,hA4]; omega) (by omega)) (fun _ _ _ h => ⟨by rw [h.1,hclog1],h.2⟩)
    (.cons (IPR.const (n := 1) (hw 1 (by omega)))
      (.cons (R3.ipr 11 (by decide) (by decide) (w := x.p) rfl) .nil)) hd rfl (by pcost)
    fun σ4 r4 R4 n4 s4 => ?_
  -- `side`
  refine l2wp_callR (w := oracleUnitSide x.p) R4 (l2wp_pow2_imeets (d := d+1) (e := l2wpA x) hPow
    hwN (by show oracleUnitSide x.p ≤ _; omega) (by omega)) (fun _ _ _ h => h)
    (.cons (R4.ipr 15 (by decide) (by decide) (w := l2wpA x) rfl) .nil) hd rfl (by pcost)
    fun σ5 r5 R5 n5 s5 => ?_
  -- `2^k`
  refine l2wp_callR (w := 2^outer x hp) R5 (l2wp_pow2_imeets (d := d+1) (e := outer x hp) hPow
    hwN (by omega) (by omega)) (fun _ _ _ h => h)
    (.cons (R5.ipr 14 (by decide) (by decide) (w := outer x hp) rfl) .nil) hd rfl (by pcost)
    fun σ6 r6 R6 n6 s6 => ?_
  -- `4^k`, `width`
  refine l2wp_setR (w := (l2wpCfgOf x hp fr srt xi).G.K4) R6 (IPR.eq (IPR.mulN
    (R6.ipr 17 (by decide) (by decide) (w := (l2wpCfgOf x hp fr srt xi).G.K2) rfl)
    (R6.ipr 17 (by decide) (by decide) (w := (l2wpCfgOf x hp fr srt xi).G.K2) rfl)
    (hwide _ (by rw [← hK4]; exact hK4w))) (by rw [hK4])) rfl (by pcost) fun σ7 R7 n7 => ?_
  refine l2wp_setR (w := (l2wpCfgOf x hp fr srt xi).G.width) R7 (IPR.eq (IPR.mulN
    (R7.ipr 7 (by decide) (by decide) (w := (l2wpCfgOf x hp fr srt xi).Bc) rfl)
    (R7.ipr 18 (by decide) (by decide) (w := (l2wpCfgOf x hp fr srt xi).G.K4) rfl)
    (hwide _ (by rw [hwd]))) (by rw [hwd])) rfl (by pcost) fun σ8 R8 n8 => ?_
  -- `l2Win`
  refine IEnds.setI (IPR.const (n := 0) (hw 0 (by omega))) (by pcost) fun σ9 a9 o9 n9 => ?_
  have R9 : L2wpRegsAt (l2wpRegs (l2wpCfgOf x hp fr srt xi) rr lay stop x.s (mid x hp) (l2wpA x)
      (Nat.log 2 x.n+1)) 20 σ9.loc := R8.frame fun y hy => o9 y (by omega)
  have h25 : ((25 : ℕ) : ℤ) ≤ lim.word := hwN' 25 (by omega)
  have h36 : ((36 : ℕ) : ℤ) ≤ lim.word := hwN' 36 (by omega)
  refine IEnds.thenI (16*l2Win x hp+12) ((IEnds.while (lim := lim) (P := P) (d := d)
    (Q := fun σ' r' => L2wpRegsAt (l2wpRegs (l2wpCfgOf x hp fr srt xi) rr lay stop x.s (mid x hp)
      (l2wpA x) (Nat.log 2 x.n+1)) 21 σ'.loc ∧ σ'.mem = σ.mem ∧ r' = r6)
    (fun j σ' r' => L2wpRegsAt (l2wpRegs (l2wpCfgOf x hp fr srt xi) rr lay stop x.s (mid x hp)
      (l2wpA x) (Nat.log 2 x.n+1)) 20 σ'.loc ∧ σ'.loc 20 = ((j : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r6)
    (l2Win x hp) 4 ⟨R9,by rw [a9],by rw [n9,n8,n7,n6,n5,n4,n3,n2,n1],rfl⟩ ?_ ?_).mono
    (by pcost) (fun _ _ h => h)) (by pcost) ?_
  · rintro j σw rw' hj ⟨Rw,lw,mw,hr6⟩
    have hc := ICR.lt (σ := σw) (r := rw') (lim := lim)
      (IPR.addN (IPR.mulN (IPR.const (n := 25) h25) (IPR.var lw) (hwN' _ (by omega)))
        (IPR.const (n := 25) h25) (hwN' _ (by omega)))
      (IPR.addN (IPR.mulN (IPR.const (n := 36) h36)
        (Rw.ipr 12 (by decide) (by decide) (w := mid x hp) rfl) (hwN' _ (by omega)))
        (IPR.const (n := 25) h25) (hwN' _ (by omega)))
    refine ⟨hc.1,hc.2.1.mpr (by push_cast; omega),hc.2.2,?_⟩
    refine IEnds.setLP (IPR.addN (IPR.var lw) (IPR.const (n := 1) (hw 1 (by omega)))
      (hwN' _ (by omega))) (by pcost) fun σb ab ob nb => ?_
    exact ⟨Rw.frame fun y hy => ob y (by omega),by rw [ab],by rw [nb,mw],hr6⟩
  · rintro σw rw' ⟨Rw,lw,mw,hr6⟩
    have hc := ICR.lt (σ := σw) (r := rw') (lim := lim)
      (IPR.addN (IPR.mulN (IPR.const (n := 25) h25) (IPR.var lw) (hwN' _ (by omega)))
        (IPR.const (n := 25) h25) (hwN' _ (by omega)))
      (IPR.addN (IPR.mulN (IPR.const (n := 36) h36)
        (Rw.ipr 12 (by decide) (by decide) (w := mid x hp) rfl) (hwN' _ (by omega)))
        (IPR.const (n := 25) h25) (hwN' _ (by omega)))
    refine ⟨hc.1,fun hh => ?_,hc.2.2,Rw.step (by rw [lw]; rfl) (fun _ _ => rfl),mw,hr6⟩
    have := hc.2.1.mp hh
    push_cast at this
    omega
  rintro σw rw' ⟨Rw,mw,rfl⟩
  -- `log₂ n+1`
  refine l2wp_callR (w := Nat.log 2 x.n+1) Rw (l2wp_log_imeets (d := d+1) hLog hn hwN (by omega))
    (fun _ _ _ h => h) (.cons (Rw.ipr 8 (by decide) (by decide) (w := x.n) rfl) .nil) hd rfl
    (by pcost) fun σ10 r10 R10 n10 s10 => ?_
  refine (h σ10 r10 R10 (by rw [n10,mw])
    ((((s1.trans s2).trans s4).trans s5).trans (s6.trans s10))).mono (by pcost) (fun _ _ h => h)

set_option maxHeartbeats 2000000 in
/-- Registers `22 … 33`: `LP`, `pw` and the scratch layout. -/
theorem l2wp_pre_arith {c : L2wpCfg} {rr lay stop s Mm a L : ℕ} {σ : State} {r0 : Set ℤ}
    {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ}
    (hR : L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 22 σ.loc)
    (hLP : c.LP = c.G.W+a+L) (hE : c.E ≤ lim.space)
    (hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word) (hT : 100 ≤ T)
    (h : ∀ σ' : State, L2wpRegsAt (l2wpRegs c rr lay stop s Mm a L) 34 σ'.loc → σ'.mem = σ.mem →
      IEnds lim P d rest σ' r0 (T-100) Q) :
    IEnds lim P d (.set 22 (v 13 +' v 15 +' v 21) ;; .set 23 (v 2) ;; .set 24 (v 23 +' v 22) ;;
      .set 25 (v 24 +' k 3 *' v 14) ;; .set 26 (v 25 +' k 3 *' v 14) ;;
      .set 27 (v 26 +' k 2 *' v 14) ;; .set 28 (v 27 +' k 2 *' v 13) ;;
      .set 29 (v 28 +' v 14 +' v 13) ;; .set 30 (k 4 +' k 4 *' v 14) ;; .set 31 (v 8 *' v 8) ;;
      .set 32 (v 29 +' v 31 *' v 30) ;; .set 33 (v 32 +' k 6) ;; rest) σ r0 T Q := by
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := c.lay
  have hnS : c.G.n*c.G.n ≤ c.G.n*c.G.n*c.S := Nat.le_mul_of_pos_right _ (by omega)
  have hc (n : ℕ) (hn : n ≤ 6) : (n : ℤ) ≤ lim.word := by
    have := hw 0 (by omega); have : (0 : ℤ) ≤ lim.word := by exact_mod_cast this
    have h6 : ((6 : ℕ) : ℤ) ≤ lim.word := hw 6 (by omega)
    have : (n : ℤ) ≤ 6 := by exact_mod_cast hn
    push_cast at h6; omega
  refine l2wp_setR (w := c.LP) hR (IPR.eq (IPR.addN (IPR.addN
    (hR.ipr 13 (by decide) (by decide) (w := c.G.W) rfl)
    (hR.ipr 15 (by decide) (by decide) (w := a) rfl) (hw _ (by omega)))
    (hR.ipr 21 (by decide) (by decide) (w := L) rfl) (hw _ (by omega))) (by rw [hLP])) rfl
    (by pcost) fun σ1 R1 n1 => ?_
  refine l2wp_setR (w := c.pw) R1 (R1.ipr 2 (by decide) (by decide) (w := c.pw) rfl) rfl
    (by pcost) fun σ2 R2 n2 => ?_
  refine l2wp_setR (w := c.A1) R2 (IPR.addN (R2.ipr 23 (by decide) (by decide) (w := c.pw) rfl)
    (R2.ipr 22 (by decide) (by decide) (w := c.LP) rfl) (hw _ (by omega))) rfl
    (by pcost) fun σ3 R3 n3 => ?_
  refine l2wp_setR (w := c.A2) R3 (IPR.addN (R3.ipr 24 (by decide) (by decide) (w := c.A1) rfl)
    (IPR.mulN (IPR.const (hc 3 (by norm_num))) (R3.ipr 14 (by decide) (by decide) (w := c.G.k) rfl)
      (hw _ (by omega))) (hw _ (by omega))) rfl (by pcost) fun σ4 R4 n4 => ?_
  refine l2wp_setR (w := c.B2) R4 (IPR.addN (R4.ipr 25 (by decide) (by decide) (w := c.A2) rfl)
    (IPR.mulN (IPR.const (hc 3 (by norm_num))) (R4.ipr 14 (by decide) (by decide) (w := c.G.k) rfl)
      (hw _ (by omega))) (hw _ (by omega))) rfl (by pcost) fun σ5 R5 n5 => ?_
  refine l2wp_setR (w := c.MB) R5 (IPR.addN (R5.ipr 26 (by decide) (by decide) (w := c.B2) rfl)
    (IPR.mulN (IPR.const (hc 2 (by norm_num))) (R5.ipr 14 (by decide) (by decide) (w := c.G.k) rfl)
      (hw _ (by omega))) (hw _ (by omega))) rfl (by pcost) fun σ6 R6 n6 => ?_
  refine l2wp_setR (w := c.CB) R6 (IPR.addN (R6.ipr 27 (by decide) (by decide) (w := c.MB) rfl)
    (IPR.mulN (IPR.const (hc 2 (by norm_num))) (R6.ipr 13 (by decide) (by decide) (w := c.G.W) rfl)
      (hw _ (by omega))) (hw _ (by omega))) rfl (by pcost) fun σ7 R7 n7 => ?_
  refine l2wp_setR (w := c.pt) R7 (IPR.addN (IPR.addN
    (R7.ipr 28 (by decide) (by decide) (w := c.CB) rfl)
    (R7.ipr 14 (by decide) (by decide) (w := c.G.k) rfl) (hw _ (by omega)))
    (R7.ipr 13 (by decide) (by decide) (w := c.G.W) rfl) (hw _ (by omega))) rfl
    (by pcost) fun σ8 R8 n8 => ?_
  refine l2wp_setR (w := c.S) R8 (IPR.addN (IPR.const (hc 4 (by norm_num)))
    (IPR.mulN (IPR.const (hc 4 (by norm_num))) (R8.ipr 14 (by decide) (by decide) (w := c.G.k) rfl)
      (hw _ (by omega))) (hw _ (by omega))) rfl (by pcost) fun σ9 R9 n9 => ?_
  refine l2wp_setR (w := c.G.n*c.G.n) R9 (IPR.mulN
    (R9.ipr 8 (by decide) (by decide) (w := c.G.n) rfl)
    (R9.ipr 8 (by decide) (by decide) (w := c.G.n) rfl) (hw _ (by omega))) rfl
    (by pcost) fun σ10 R10 n10 => ?_
  refine l2wp_setR (w := c.rc) R10 (IPR.addN (R10.ipr 29 (by decide) (by decide) (w := c.pt) rfl)
    (IPR.mulN (R10.ipr 31 (by decide) (by decide) (w := c.G.n*c.G.n) rfl)
      (R10.ipr 30 (by decide) (by decide) (w := c.S) rfl) (hw _ (by omega))) (hw _ (by omega)))
    rfl (by pcost) fun σ11 R11 n11 => ?_
  refine l2wp_setR (w := c.E) R11 (IPR.addN (R11.ipr 32 (by decide) (by decide) (w := c.rc) rfl)
    (IPR.const (hc 6 (by norm_num))) (hw _ (by omega))) rfl (by pcost) fun σ12 R12 n12 => ?_
  exact (h σ12 R12 (by rw [n12,n11,n10,n9,n8,n7,n6,n5,n4,n3,n2,n1])).mono (by pcost)
    (fun _ _ h => h)

end Rules

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitListsMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the arithmetic of the request and offset words

* `l2Active` has period `copies`, so the ragged prefix of `Q·copies+c` (`c < copies`) is
  `2·(Q·S+pre c)` with `S = Σ_{i<copies} active i` and `pre c = Σ_{i<c} active i`
  (`l2we_target_eq`): the lists stage keeps one table of `copies+1` prefix words.
* `l2weIdx R C d a b = F a+G b` for `a < R^d`, `b < C^d`, where `F` and `G` are the radix spreads
  `F a = (a%R)·C+RC·F(a/R)`, `G b = b%C+RC·G(b/C)` (`l2we_idx_eq`); the stage fills the tables
  `F[qR+r] = r·C+RC·F[q]` without a division.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The periodic ragged target -/

section Target

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}

/-- `S`: the active lengths of one period. -/
def l2weS1 (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) : ℕ :=
  ∑ i ∈ Finset.range (l2Copies x hp plan), l2Active x hp plan i

/-- The prefix table of one period. -/
def l2wePre (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) (c : ℕ) : ℕ :=
  ∑ i ∈ Finset.range c, l2Active x hp plan i

theorem l2we_active_mod (j : ℕ) :
    l2Active x hp plan j = l2Active x hp plan (j%l2Copies x hp plan) := by
  unfold l2Active
  simp only [Nat.mod_mod]

theorem l2we_sum_period (Q r : ℕ) (hr : r ≤ l2Copies x hp plan) :
    ∑ i ∈ Finset.range (Q*l2Copies x hp plan+r), l2Active x hp plan i =
      Q*l2weS1 x hp plan+l2wePre x hp plan r := by
  set c := l2Copies x hp plan
  have hper (q i : ℕ) (hi : i < c) : l2Active x hp plan (q*c+i) = l2Active x hp plan i := by
    rw [l2we_active_mod (q*c+i),l2we_active_mod i]
    congr 1
    rw [Nat.mul_comm,Nat.mul_add_mod]
  induction Q with
  | zero => simp [l2wePre]
  | succ Q ih =>
    have e : (Q+1)*c+r = (Q*c+r)+c := by ring
    rw [e,Finset.sum_range_add,ih]
    have : ∑ i ∈ Finset.range c, l2Active x hp plan (Q*c+r+i) =
        ∑ i ∈ Finset.range c, l2Active x hp plan (Q*c+(r+i)) := by
      apply Finset.sum_congr rfl; intro i _; rw [Nat.add_assoc]
    rw [this]
    -- the window `[Q*c+r, Q*c+r+c)` is one period, rotated by `r`
    have hrot : ∑ i ∈ Finset.range c, l2Active x hp plan (Q*c+(r+i)) = l2weS1 x hp plan := by
      have hsplit : ∑ i ∈ Finset.range c, l2Active x hp plan (Q*c+(r+i)) =
          ∑ i ∈ Finset.range (c-r), l2Active x hp plan (Q*c+(r+i))+
            ∑ i ∈ Finset.range r, l2Active x hp plan (Q*c+(r+(c-r+i))) := by
        rw [← Finset.sum_range_add, Nat.sub_add_cancel hr]
      have h1 : ∑ i ∈ Finset.range (c-r), l2Active x hp plan (Q*c+(r+i)) =
          ∑ i ∈ Finset.range (c-r), l2Active x hp plan (r+i) := by
        apply Finset.sum_congr rfl; intro i hi
        rw [Finset.mem_range] at hi
        exact hper Q (r+i) (by omega)
      have h2 : ∑ i ∈ Finset.range r, l2Active x hp plan (Q*c+(r+(c-r+i))) =
          ∑ i ∈ Finset.range r, l2Active x hp plan i := by
        apply Finset.sum_congr rfl; intro i hi
        rw [Finset.mem_range] at hi
        rw [show Q*c+(r+(c-r+i)) = (Q+1)*c+i by
          have : r+(c-r+i) = c+i := by omega
          rw [this]; ring]
        exact hper (Q+1) i (by omega)
      have hs := Finset.sum_range_add (fun i => l2Active x hp plan i) r (c-r)
      rw [Nat.add_sub_cancel' hr] at hs
      rw [hsplit,h1,h2,l2weS1,hs]
      ring
    rw [hrot,l2wePre]
    ring

/-- The ragged target of `Q·copies+c` (`c < copies`). -/
theorem l2we_target_eq (Q c : ℕ) (hc : c < l2Copies x hp plan) (side : Bool) (deg : ℕ) :
    selectorLowRaggedTarget (l2Active x hp plan) (Q*l2Copies x hp plan+c) side deg =
      2*(Q*l2weS1 x hp plan+l2wePre x hp plan c)+(if side then l2Active x hp plan c else 0)+deg := by
  unfold selectorLowRaggedTarget selectorLowRaggedPrefix
  rw [l2we_sum_period Q c hc.le]
  have : l2Active x hp plan (Q*l2Copies x hp plan+c) = l2Active x hp plan c := by
    rw [l2we_active_mod (Q*l2Copies x hp plan+c),l2we_active_mod c,Nat.mul_comm,Nat.mul_add_mod]
  rw [this]

/-- The ragged size: `width = 2·slabWidth·S`. -/
theorem l2we_packed_eq : l2Packed x hp plan = 2*(slabWidth x hp*l2weS1 x hp plan) := by
  unfold l2Packed selectorLowRaggedPrefix l2Jobs
  have h := l2we_sum_period (x := x) (hp := hp) (plan := plan) (slabWidth x hp) 0 (Nat.zero_le _)
  rw [add_zero] at h
  rw [h]
  simp [l2wePre]

end Target

/-! ## The radix spreads -/

/-- `F a = Σ_s (a/R^s%R)·C·(RC)^s`, recursively. -/
def l2weSpreadA (R C : ℕ) : ℕ → ℕ
  | a => if h : 0 < a ∧ 1 < R then (a%R)*C+R*C*l2weSpreadA R C (a/R) else if 1 < R then 0 else a*C
termination_by a => a
decreasing_by exact Nat.div_lt_self h.1 h.2

/-- `G b = Σ_s (b/C^s%C)·(RC)^s`, recursively. -/
def l2weSpreadB (R C : ℕ) : ℕ → ℕ
  | b => if h : 0 < b ∧ 1 < C then b%C+R*C*l2weSpreadB R C (b/C) else if 1 < C then 0 else b
termination_by b => b
decreasing_by exact Nat.div_lt_self h.1 h.2

theorem l2we_spreadA_eq (R C : ℕ) (hR : 1 < R) (d a : ℕ) (ha : a < R^d) :
    l2weSpreadA R C a = ∑ s ∈ Finset.range d, (a/R^s%R)*C*(R*C)^s := by
  induction d generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    subst this
    rw [l2weSpreadA]; simp [hR]
  | succ d ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero,Nat.div_one,mul_one]
    have hq : a/R < R^d := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at ha; exact ha
    have hs : ∑ s ∈ Finset.range d, a/R^(s+1)%R*C*(R*C)^(s+1) =
        R*C*∑ s ∈ Finset.range d, (a/R)/R^s%R*C*(R*C)^s := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
      rw [pow_succ',Nat.div_div_eq_div_mul]; ring
    rw [hs,← ih (a/R) hq]
    rcases Nat.eq_zero_or_pos a with h0|h0
    · subst h0; rw [l2weSpreadA]; simp [hR]
      rw [l2weSpreadA]; simp
    · rw [l2weSpreadA]; simp [h0,hR]; ring

theorem l2we_spreadB_eq (R C : ℕ) (hC : 1 < C) (d b : ℕ) (hb : b < C^d) :
    l2weSpreadB R C b = ∑ s ∈ Finset.range d, (b/C^s%C)*(R*C)^s := by
  induction d generalizing b with
  | zero =>
    have : b = 0 := by simpa using hb
    subst this
    rw [l2weSpreadB]; simp [hC]
  | succ d ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero,Nat.div_one,mul_one]
    have hq : b/C < C^d := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at hb; exact hb
    have hs : ∑ s ∈ Finset.range d, b/C^(s+1)%C*(R*C)^(s+1) =
        R*C*∑ s ∈ Finset.range d, (b/C)/C^s%C*(R*C)^s := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
      rw [pow_succ',Nat.div_div_eq_div_mul]; ring
    rw [hs,← ih (b/C) hq]
    rcases Nat.eq_zero_or_pos b with h0|h0
    · subst h0; rw [l2weSpreadB]; simp [hC]
      rw [l2weSpreadB]; simp
    · rw [l2weSpreadB]; simp [h0,hC]; ring

theorem l2we_idx_eq (R C d a b : ℕ) (hR : 1 < R) (hC : 1 < C) (ha : a < R^d) (hb : b < C^d) :
    l2weIdx R C d a b = l2weSpreadA R C a+l2weSpreadB R C b := by
  rw [l2we_spreadA_eq R C hR d a ha,l2we_spreadB_eq R C hC d b hb,l2weIdx,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro s _; ring

/-- The table recursion used by the stage, for `r < R`. -/
theorem l2we_spreadA_step (R C q r : ℕ) (hR : 1 < R) (hr : r < R) :
    l2weSpreadA R C (q*R+r) = r*C+R*C*l2weSpreadA R C q := by
  have hq : (q*R+r)/R = q := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hr]; simp
  have hm : (q*R+r)%R = r := by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
  rcases Nat.eq_zero_or_pos (q*R+r) with h0|h0
  · have hq0 : q = 0 := by
      rcases Nat.eq_zero_or_pos q with h|h
      · exact h
      · have : 0 < q*R := Nat.mul_pos h (by omega)
        omega
    have hr0 : r = 0 := by omega
    subst hq0 hr0
    have h0 : l2weSpreadA R C 0 = 0 := by rw [l2weSpreadA]; simp [hR]
    simp [h0]
  · rw [l2weSpreadA]; simp [h0,hR,hq,hm]

theorem l2we_spreadB_step (R C q r : ℕ) (hC : 1 < C) (hr : r < C) :
    l2weSpreadB R C (q*C+r) = r+R*C*l2weSpreadB R C q := by
  have hq : (q*C+r)/C = q := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hr]; simp
  have hm : (q*C+r)%C = r := by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
  rcases Nat.eq_zero_or_pos (q*C+r) with h0|h0
  · have hq0 : q = 0 := by
      rcases Nat.eq_zero_or_pos q with h|h
      · exact h
      · have : 0 < q*C := Nat.mul_pos h (by omega)
        omega
    have hr0 : r = 0 := by omega
    subst hq0 hr0
    have h0 : l2weSpreadB R C 0 = 0 := by rw [l2weSpreadB]; simp [hC]
    simp [h0]
  · rw [l2weSpreadB]; simp [h0,hC,hq,hm]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitGeo` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit: the depth geometry procedure

`l2weGeoBody` (frame `[w, d, out]`, library `[geo, log2]`) writes at `out` the four words
`[l2weSpan d, w-2-log₂(scale^d), l2weRel d, scale^d]` of a job of depth `d` (`l2weRel d` is the
offset of the output trace from the arena start). One loop over the depth keeps the powers
`K^j, L^j, Rt^j, O^j, S^j`, the three trace spaces, the three visit fuels and the output trace
offset (`K = rank`, `L = rows·inner`, `Rt = inner·cols`, `O = rows·cols`, `S = scale`); the tail
adds up the arena fields.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp

noncomputable section

/-! ## The constants of the action -/

private theorem l2we_c_aux (L V K3 w : ℤ) (hL : 1 ≤ L) (hV : 0 ≤ V) (hK : 0 ≤ K3)
    (h : L*(V+1)+K3+3 ≤ w) : V+1 ≤ w := by
  have : V+1 ≤ L*(V+1) := le_mul_of_one_le_left (by linarith) hL
  linarith

def l2weK : ℕ := l2wAction.rank
def l2weL : ℕ := l2wAction.rows*l2wAction.inner
def l2weRt : ℕ := l2wAction.inner*l2wAction.cols
def l2weO : ℕ := l2wAction.rows*l2wAction.cols
def l2weS : ℕ := l2wAction.formula.scale.toNat

/-- The output trace offset from the arena start. -/
def l2weRel (d : ℕ) : ℕ :=
  (l2weArena 0 d).outputWork+selectorTraceOffset (l2wAction.rows*l2wAction.cols) l2wAction.rank d

/-- The loop values after `j` rounds (registers `3 … 14`). -/
def l2weGV (j : ℕ) : List ℤ :=
  [((l2weK^j : ℕ) : ℤ),((l2weL^j : ℕ) : ℤ),((l2weRt^j : ℕ) : ℤ),((l2weO^j : ℕ) : ℤ),
    (selectorTraceSpace l2weK l2weL j : ℤ),(selectorTraceSpace l2weK l2weRt j : ℤ),
    (selectorTraceSpace l2weO l2weK j : ℤ),(SelectorBuildTask.visitFuel l2weK l2weL j : ℤ),
    (SelectorBuildTask.visitFuel l2weK l2weRt j : ℤ),(SelectorBuildTask.visitFuel l2weO l2weK j : ℤ),
    ((l2weS^j : ℕ) : ℤ),(selectorTraceOffset l2weO l2weK j : ℤ)]

/-! ## The program -/

def l2weGeoRound : Stmt :=
  .set 14 (k l2weK *' v 9) ;;
  .set 3 (v 3 *' k l2weK) ;;
  .set 4 (v 4 *' k l2weL) ;;
  .set 5 (v 5 *' k l2weRt) ;;
  .set 6 (v 6 *' k l2weO) ;;
  .set 7 (k l2weL *' v 7 +' v 3) ;;
  .set 8 (k l2weRt *' v 8 +' v 3) ;;
  .set 9 (k l2weK *' v 9 +' v 6) ;;
  .set 10 (k l2weL *' (v 10 +' k 1) +' v 3 +' k 3) ;;
  .set 11 (k l2weRt *' (v 11 +' k 1) +' v 3 +' k 3) ;;
  .set 12 (k l2weK *' (v 12 +' k 1) +' v 6 +' k 3) ;;
  .set 13 (v 13 *' k l2weS)

/-- The reserve factors `6·(1+2b)`. -/
def l2weG1 : ℕ := 6*(1+2*l2weL)
def l2weG2 : ℕ := 6*(1+2*l2weRt)
def l2weG3 : ℕ := 6*(1+2*l2weK)

/-- The constant part of `outputWork` (arena at `0`): coefficients and metadata. -/
def l2weC0 : ℕ := 2+l2weK*l2weL+l2weK*l2weRt+l2weO*l2weK+51

/-- The constant part of the end: `6` records, the widths, and `1` for the span. -/
def l2weC1 : ℕ := 6+(l2weL+l2weRt+l2weO+l2weK)+1

def l2weGeoBody (pLog : ℕ) : Stmt :=
  .set 3 (k 1) ;; .set 4 (k 1) ;; .set 5 (k 1) ;; .set 6 (k 1) ;;
  .set 7 (k 1) ;; .set 8 (k 1) ;; .set 9 (k 1) ;;
  .set 10 (k 1) ;; .set 11 (k 1) ;; .set 12 (k 1) ;;
  .set 13 (k 1) ;; .set 14 (k 0) ;;
  Stmt.for 15 (v 1) l2weGeoRound ;;
  .set 16 (k l2weC0 +' v 4 +' v 5 +' v 7 +' v 8 +' v 3) ;;
  .set 17 (v 16 +' v 9 +' k 15 *' v 1 +' k l2weC1 +' k l2weG1 *' v 10 +'
    k l2weG2 *' v 11 +' k l2weG3 *' v 12) ;;
  .call pLog [v 13] 18 ;;
  .store (v 2) (v 17) ;;
  .store (v 2 +' k 1) (v 0 -' k 2 -' v 18) ;;
  .store (v 2 +' k 2) (v 16 +' v 14) ;;
  .store (v 2 +' k 3) (v 13) ;;
  .set 0 (k 0)

def l2weGeoTime (d : ℕ) : ℕ := 120*d+log2Time (l2weDiv d)+200

/-! ## The arithmetic -/

theorem l2we_K_pos : 1 ≤ l2weK := by
  obtain ⟨t,-,h1,h2,-,-,h5,-,-⟩ := l2wAction_spec
  have : 1 ≤ l2wAction.rows*l2wAction.inner := by
    rw [h1,h2]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact this.trans h5

theorem l2we_pos : 1 ≤ l2weL ∧ 1 ≤ l2weRt ∧ 1 ≤ l2weO ∧ 1 ≤ l2weS := by
  obtain ⟨t,-,h1,h2,h3,-⟩ := l2wAction_spec
  have hs := l2wAction.formula.scale_pos
  refine ⟨?_,?_,?_,?_⟩
  · unfold l2weL; rw [h1,h2]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · unfold l2weRt; rw [h2,h3]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · unfold l2weO; rw [h1,h3]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · unfold l2weS; omega

theorem l2we_ts_mono (a b : ℕ) (hb : 1 ≤ b) : Monotone (selectorTraceSpace a b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [selectorTraceSpace]
  exact (Nat.le_mul_of_pos_left _ hb).trans (Nat.le_add_right _ _)

theorem l2we_vf_mono (a b : ℕ) (hb : 1 ≤ b) : Monotone (SelectorBuildTask.visitFuel a b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [SelectorBuildTask.visitFuel]
  have := Nat.le_mul_of_pos_left (SelectorBuildTask.visitFuel a b n+1) hb
  omega

theorem l2we_pow_le_ts (a b n : ℕ) : a^n ≤ selectorTraceSpace a b n := by
  cases n with
  | zero => simp [selectorTraceSpace]
  | succ n => rw [selectorTraceSpace]; omega

/-- The end of the arena at `0`, written out. -/
theorem l2we_span_eq (d : ℕ) :
    l2weSpan d = l2weC0+l2weL^d+l2weRt^d+selectorTraceSpace l2weK l2weL d+
      selectorTraceSpace l2weK l2weRt d+l2weK^d+selectorTraceSpace l2weO l2weK d+15*d+l2weC1+
      6*(1+2*l2weL)*SelectorBuildTask.visitFuel l2weK l2weL d+
      6*(1+2*l2weRt)*SelectorBuildTask.visitFuel l2weK l2weRt d+
      6*(1+2*l2weK)*SelectorBuildTask.visitFuel l2weO l2weK d := by
  simp only [l2weSpan,l2weArena,SelectorTileArena.endAddress,SelectorTileArena.records,
    SelectorTileArena.stack,SelectorTileArena.offset,SelectorTileArena.space,
    SelectorTileArena.power,SelectorTileArena.outputWork,SelectorTileArena.products,
    SelectorTileArena.rightWork,SelectorTileArena.leftWork,SelectorTileArena.rightInput,
    SelectorTileArena.leftInput,SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,
    SelectorTileArena.outCoef,SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,
    SelectorTileArena.reserve,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,
    SelectorTileArena.outWidth,l2weC0,l2weC1,l2weK,l2weL,l2weRt,l2weO]
  ring

theorem l2we_rel_eq (d : ℕ) :
    l2weRel d = l2weC0+l2weL^d+l2weRt^d+selectorTraceSpace l2weK l2weL d+
      selectorTraceSpace l2weK l2weRt d+l2weK^d+selectorTraceOffset l2weO l2weK d := by
  simp only [l2weRel,l2weArena,SelectorTileArena.outputWork,SelectorTileArena.products,
    SelectorTileArena.rightWork,SelectorTileArena.leftWork,SelectorTileArena.rightInput,
    SelectorTileArena.leftInput,SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,
    SelectorTileArena.outCoef,SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,
    SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,
    SelectorTileArena.outWidth,l2weC0,l2weK,l2weL,l2weRt,l2weO]
  try ring

/-- Every loop value after `j ≤ d` rounds, and every intermediate of a round, is at most the
span. -/
theorem l2we_vals_le {j d : ℕ} (hj : j ≤ d) :
    l2weK^j ≤ l2weSpan d ∧ l2weL^j ≤ l2weSpan d ∧ l2weRt^j ≤ l2weSpan d ∧ l2weO^j ≤ l2weSpan d ∧
    selectorTraceSpace l2weK l2weL j ≤ l2weSpan d ∧
    selectorTraceSpace l2weK l2weRt j ≤ l2weSpan d ∧
    selectorTraceSpace l2weO l2weK j ≤ l2weSpan d ∧
    SelectorBuildTask.visitFuel l2weK l2weL j ≤ l2weSpan d ∧
    SelectorBuildTask.visitFuel l2weK l2weRt j ≤ l2weSpan d ∧
    SelectorBuildTask.visitFuel l2weO l2weK j ≤ l2weSpan d := by
  obtain ⟨hL,hR,hO,-⟩ := l2we_pos
  have hK := l2we_K_pos
  have e := l2we_span_eq d
  have p1 : l2weK^j ≤ l2weK^d := Nat.pow_le_pow_right hK hj
  have p2 : l2weL^j ≤ l2weL^d := Nat.pow_le_pow_right hL hj
  have p3 : l2weRt^j ≤ l2weRt^d := Nat.pow_le_pow_right hR hj
  have p4 : l2weO^j ≤ l2weO^d := Nat.pow_le_pow_right hO hj
  have t1 := l2we_ts_mono l2weK l2weL hL hj
  have t2 := l2we_ts_mono l2weK l2weRt hR hj
  have t3 := l2we_ts_mono l2weO l2weK hK hj
  have f1 := l2we_vf_mono l2weK l2weL hL hj
  have f2 := l2we_vf_mono l2weK l2weRt hR hj
  have f3 := l2we_vf_mono l2weO l2weK hK hj
  have o3 := l2we_pow_le_ts l2weO l2weK d
  have g1 : SelectorBuildTask.visitFuel l2weK l2weL d ≤
      6*(1+2*l2weL)*SelectorBuildTask.visitFuel l2weK l2weL d := Nat.le_mul_of_pos_left _ (by omega)
  have g2 : SelectorBuildTask.visitFuel l2weK l2weRt d ≤
      6*(1+2*l2weRt)*SelectorBuildTask.visitFuel l2weK l2weRt d := Nat.le_mul_of_pos_left _ (by omega)
  have g3 : SelectorBuildTask.visitFuel l2weO l2weK d ≤
      6*(1+2*l2weK)*SelectorBuildTask.visitFuel l2weO l2weK d := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega


/-! ## One round -/

set_option maxHeartbeats 4000000 in
theorem l2weGeoRound_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    (a0 a1 a2 j x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : ℤ)
    (K L R O S : ℤ) (hK : K = l2weK) (hL : L = l2weL) (hR : R = l2weRt) (hO : O = l2weO)
    (hS : S = l2weS)
    (cK : K ≤ lim.word) (cL : L ≤ lim.word) (cR : R ≤ lim.word) (cO : O ≤ lim.word)
    (cS : S ≤ lim.word) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (h5 : 0 ≤ x5) (h6 : 0 ≤ x6)
    (h7 : 0 ≤ x7) (h8 : 0 ≤ x8) (h9 : 0 ≤ x9) (h10 : 0 ≤ x10) (h11 : 0 ≤ x11) (h12 : 0 ≤ x12)
    (h13 : 0 ≤ x13) (nK : 0 ≤ K) (nL : 0 ≤ L) (nR : 0 ≤ R) (nO : 0 ≤ O) (nS : 0 ≤ S)
    (b14 : K*x9 ≤ lim.word) (b3 : x3*K ≤ lim.word) (b4 : x4*L ≤ lim.word) (b5 : x5*R ≤ lim.word)
    (b6 : x6*O ≤ lim.word) (b7 : L*x7+x3*K ≤ lim.word) (b8 : R*x8+x3*K ≤ lim.word)
    (b9 : K*x9+x6*O ≤ lim.word) (b10 : L*(x10+1)+x3*K+3 ≤ lim.word)
    (b11 : R*(x11+1)+x3*K+3 ≤ lim.word) (b12 : K*(x12+1)+x6*O+3 ≤ lim.word)
    (c10 : x10+1 ≤ lim.word) (c11 : x11+1 ≤ lim.word) (c12 : x12+1 ≤ lim.word)
    (b13 : x13*S ≤ lim.word) (n3 : 0 ≤ x3*K) (n6 : 0 ≤ x6*O) (n7 : 0 ≤ L*x7) (n8 : 0 ≤ R*x8)
    (n9 : 0 ≤ K*x9) (n10 : 0 ≤ L*(x10+1)) (n11 : 0 ≤ R*(x11+1)) (n12 : 0 ≤ K*(x12+1))
    (n4 : 0 ≤ x4*L) (n5 : 0 ≤ x5*R) (n13 : 0 ≤ x13*S) (hw3 : 3 ≤ lim.word) :
    Ends lim P d l2weGeoRound ⟨frame [a0,a1,a2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,j],μ⟩ 72
      fun σ' => σ' = ⟨frame [a0,a1,a2,x3*K,x4*L,x5*R,x6*O,L*x7+x3*K,R*x8+x3*K,K*x9+x6*O,
        L*(x10+1)+x3*K+3,R*(x11+1)+x3*K+3,K*(x12+1)+x6*O+3,x13*S,K*x9,j],μ⟩ := by
  subst hK hL hR hO hS
  unfold l2weGeoRound
  light_set ((l2weK : ℤ)*x9)
  light_set (x3*(l2weK : ℤ))
  light_set (x4*(l2weL : ℤ))
  light_set (x5*(l2weRt : ℤ))
  light_set (x6*(l2weO : ℤ))
  light_set ((l2weL : ℤ)*x7+x3*l2weK)
  light_set ((l2weRt : ℤ)*x8+x3*l2weK)
  light_set ((l2weK : ℤ)*x9+x6*l2weO)
  light_set ((l2weL : ℤ)*(x10+1)+x3*l2weK+3)
  light_set ((l2weRt : ℤ)*(x11+1)+x3*l2weK+3)
  light_set ((l2weK : ℤ)*(x12+1)+x6*l2weO+3)
  light_set (x13*(l2weS : ℤ))
  simp [setLocal]


/-! ## The procedure -/

/-- The state before round `j`. -/
def l2weGeoState (w n out : ℕ) (μ : ℕ → ℤ) (j : ℕ) : State :=
  ⟨frame [(w : ℤ),(n : ℤ),(out : ℤ),((l2weK^j : ℕ) : ℤ),((l2weL^j : ℕ) : ℤ),((l2weRt^j : ℕ) : ℤ),
    ((l2weO^j : ℕ) : ℤ),(selectorTraceSpace l2weK l2weL j : ℤ),
    (selectorTraceSpace l2weK l2weRt j : ℤ),(selectorTraceSpace l2weO l2weK j : ℤ),
    (SelectorBuildTask.visitFuel l2weK l2weL j : ℤ),(SelectorBuildTask.visitFuel l2weK l2weRt j : ℤ),
    (SelectorBuildTask.visitFuel l2weO l2weK j : ℤ),((l2weS^j : ℕ) : ℤ),
    (selectorTraceOffset l2weO l2weK j : ℤ),(j : ℤ)],μ⟩

set_option maxHeartbeats 8000000 in
theorem l2weGeo_meets {lim : Limits} {P : Program} {d entry pLog w n out : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (l2weGeoBody pLog)) (hLog : P[pLog]? = some log2Body)
    (hW : ((w+2*l2weDiv n+2*l2weSpan n+4 : ℕ) : ℤ) ≤ lim.word)
    (hDst : out+4 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P entry d [(w : ℤ),(n : ℤ),(out : ℤ)] μ (l2weGeoTime n) fun _ μ' =>
      μ' out = (l2weSpan n : ℤ) ∧ μ' (out+1) = (w : ℤ)-2-(Nat.log 2 (l2weDiv n) : ℕ) ∧
      μ' (out+2) = (l2weRel n : ℤ) ∧ μ' (out+3) = (l2weDiv n : ℤ) ∧ SameOutside μ μ' out 4 := by
  apply Meets.of_body hentry
  obtain ⟨pL,pR,pO,pS⟩ := l2we_pos
  have pK := l2we_K_pos
  have eSp := l2we_span_eq n
  have hspan : (l2weSpan n : ℤ) ≤ lim.word := by push_cast at hW; omega
  have hdiv : (l2weDiv n : ℤ) ≤ lim.word := by push_cast at hW; omega
  have hw' : (w : ℤ) ≤ lim.word := by push_cast at hW; omega
  have nS : n ≤ l2weSpan n := by omega
  have cK : l2weK ≤ l2weSpan n := by unfold l2weC1 at eSp; omega
  have cL : l2weL ≤ l2weSpan n := by unfold l2weC1 at eSp; omega
  have cR : l2weRt ≤ l2weSpan n := by unfold l2weC1 at eSp; omega
  have cO : l2weO ≤ l2weSpan n := by unfold l2weC1 at eSp; omega
  have toZ {a : ℕ} (h : a ≤ l2weSpan n) : (a : ℤ) ≤ lim.word :=
    (by exact_mod_cast h : (a : ℤ) ≤ l2weSpan n).trans hspan
  unfold l2weGeoBody l2weGeoTime
  light_set 1
  light_set 1
  light_set 1
  light_set 1
  light_set 1
  light_set 1
  light_set 1
  light_set 1
  light_set 1
  light_set 1
  light_set 1
  light_set 0
  refine Ends.pieceThen (T₁ := n*(1+72+7)+1+5)
    (Ends.for (Q := fun σ => σ = l2weGeoState w n out μ n) (fun j σ => σ = l2weGeoState w n out μ j)
      n 72 ?_ ?_ ?_ ?_ (toZ nS) le_rfl) ?_ (by light_time)
  · simp [l2weGeoState,update_frame_setLocal,setLocal,selectorTraceSpace,
      SelectorBuildTask.visitFuel,selectorTraceOffset]
  · intro j σ hj _ h
    subst h
    have hj1 : j+1 ≤ n := hj
    obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩ := l2we_vals_le hj1
    have cS : l2weS ≤ l2weDiv n := by
      unfold l2weDiv
      calc l2weS = l2weS^1 := (pow_one _).symm
        _ ≤ l2weS^n := Nat.pow_le_pow_right pS (by omega)
    have dS : l2weS^(j+1) ≤ l2weDiv n := Nat.pow_le_pow_right pS hj1
    have hcS : (l2weS : ℤ) ≤ lim.word := (by exact_mod_cast cS : (l2weS : ℤ) ≤ l2weDiv n).trans hdiv
    have hdS : ((l2weS^j : ℕ) : ℤ)*l2weS ≤ lim.word :=
      (by rw [← Nat.cast_mul,← pow_succ]; exact_mod_cast dS : ((l2weS^j : ℕ) : ℤ)*l2weS ≤ l2weDiv n).trans hdiv
    have z1 {a b : ℕ} (h : a*b ≤ l2weSpan n) : ((a : ℤ)*(b : ℤ)) ≤ lim.word := by
      rw [← Nat.cast_mul]; exact toZ h
    have tsS (a b m : ℕ) : selectorTraceSpace a b (m+1) = b*selectorTraceSpace a b m+a^(m+1) := rfl
    have vfS (a b m : ℕ) : SelectorBuildTask.visitFuel a b (m+1) =
        b*(SelectorBuildTask.visitFuel a b m+1)+a^(m+1)+3 := rfl
    have b14 : (l2weK : ℤ)*(selectorTraceSpace l2weO l2weK j : ℤ) ≤ lim.word :=
      z1 (by have := tsS l2weO l2weK j; omega)
    have b3 : ((l2weK^j : ℕ) : ℤ)*l2weK ≤ lim.word := z1 (by rw [← pow_succ]; exact v1)
    have b4 : ((l2weL^j : ℕ) : ℤ)*l2weL ≤ lim.word := z1 (by rw [← pow_succ]; exact v2)
    have b5 : ((l2weRt^j : ℕ) : ℤ)*l2weRt ≤ lim.word := z1 (by rw [← pow_succ]; exact v3)
    have b6 : ((l2weO^j : ℕ) : ℤ)*l2weO ≤ lim.word := z1 (by rw [← pow_succ]; exact v4)
    have e3 : ((l2weK^j : ℕ) : ℤ)*l2weK = ((l2weK^(j+1) : ℕ) : ℤ) := by push_cast; ring
    have e6 : ((l2weO^j : ℕ) : ℤ)*l2weO = ((l2weO^(j+1) : ℕ) : ℤ) := by push_cast; ring
    have b7 : (l2weL : ℤ)*(selectorTraceSpace l2weK l2weL j : ℤ)+((l2weK^j : ℕ) : ℤ)*l2weK ≤ lim.word := by
      rw [e3]; have := toZ v5; rw [tsS] at this; push_cast at this ⊢; exact this
    have b8 : (l2weRt : ℤ)*(selectorTraceSpace l2weK l2weRt j : ℤ)+((l2weK^j : ℕ) : ℤ)*l2weK ≤ lim.word := by
      rw [e3]; have := toZ v6; rw [tsS] at this; push_cast at this ⊢; exact this
    have b9 : (l2weK : ℤ)*(selectorTraceSpace l2weO l2weK j : ℤ)+((l2weO^j : ℕ) : ℤ)*l2weO ≤ lim.word := by
      rw [e6]; have := toZ v7; rw [tsS] at this; push_cast at this ⊢; exact this
    have b10 : (l2weL : ℤ)*((SelectorBuildTask.visitFuel l2weK l2weL j : ℤ)+1)+((l2weK^j : ℕ) : ℤ)*l2weK+3 ≤
        lim.word := by
      rw [e3]; have := toZ v8; rw [vfS] at this; push_cast at this ⊢; exact this
    have b11 : (l2weRt : ℤ)*((SelectorBuildTask.visitFuel l2weK l2weRt j : ℤ)+1)+((l2weK^j : ℕ) : ℤ)*l2weK+3 ≤
        lim.word := by
      rw [e3]; have := toZ v9; rw [vfS] at this; push_cast at this ⊢; exact this
    have b12 : (l2weK : ℤ)*((SelectorBuildTask.visitFuel l2weO l2weK j : ℤ)+1)+((l2weO^j : ℕ) : ℤ)*l2weO+3 ≤
        lim.word := by
      rw [e6]; have := toZ v10; rw [vfS] at this; push_cast at this ⊢; exact this
    have m10 := l2we_vf_mono l2weK l2weL pL (Nat.le_succ j)
    have m11 := l2we_vf_mono l2weK l2weRt pR (Nat.le_succ j)
    have m12 := l2we_vf_mono l2weO l2weK pK (Nat.le_succ j)
    have c10 : (SelectorBuildTask.visitFuel l2weK l2weL j : ℤ)+1 ≤ lim.word := by
      have := toZ v8; rw [vfS] at this; push_cast at this
      exact l2we_c_aux _ _ _ _ (by exact_mod_cast pL) (Int.natCast_nonneg _) (pow_nonneg (Int.natCast_nonneg _) _) this
    have c11 : (SelectorBuildTask.visitFuel l2weK l2weRt j : ℤ)+1 ≤ lim.word := by
      have := toZ v9; rw [vfS] at this; push_cast at this
      exact l2we_c_aux _ _ _ _ (by exact_mod_cast pR) (Int.natCast_nonneg _) (pow_nonneg (Int.natCast_nonneg _) _) this
    have c12 : (SelectorBuildTask.visitFuel l2weO l2weK j : ℤ)+1 ≤ lim.word := by
      have := toZ v10; rw [vfS] at this; push_cast at this
      exact l2we_c_aux _ _ _ _ (by exact_mod_cast pK) (Int.natCast_nonneg _) (pow_nonneg (Int.natCast_nonneg _) _) this
    refine (l2weGeoRound_ends (lim := lim) (P := P) (d := d) (μ := μ) (w : ℤ) (n : ℤ) (out : ℤ) (j : ℤ)
      _ _ _ _ _ _ _ _ _ _ _ _ (l2weK : ℤ) (l2weL : ℤ) (l2weRt : ℤ) (l2weO : ℤ) (l2weS : ℤ) rfl rfl rfl
      rfl rfl (toZ cK) (toZ cL) (toZ cR) (toZ cO) hcS (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) b14 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
      c10 c11 c12 hdS (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by omega)).mono le_rfl ?_
    intro σ' h
    subst h
    refine ⟨by simp,?_⟩
    simp only [l2weGeoState,update_frame_setLocal,setLocal]
    congr 1
  · intro σ _ h; exact h
  · intro j σ _ _ h; subst h; light_side [l2weGeoState]
  intro σ h
  subst h
  have eRel := l2we_rel_eq n
  have hRel : l2weRel n ≤ l2weSpan n := by
    have := l2we_pow_le_ts l2weO l2weK n
    have : selectorTraceOffset l2weO l2weK n ≤ selectorTraceSpace l2weO l2weK n := by
      cases n with
      | zero => simp [selectorTraceOffset]
      | succ m => simp only [selectorTraceOffset,selectorTraceSpace]; omega
    omega
  have hRZ := toZ hRel
  have hDiv : l2weS^n = l2weDiv n := rfl
  have hlog : Nat.log 2 (l2weDiv n) ≤ l2weDiv n := (Nat.log_lt_self 2 (by unfold l2weDiv; positivity)).le
  unfold l2weGeoState
  have hC0 : (l2weC0 : ℤ) ≤ lim.word := toZ (by omega)
  have hC1 : (l2weC1 : ℤ) ≤ lim.word := toZ (by omega)
  have f1 : 1 ≤ SelectorBuildTask.visitFuel l2weK l2weL n := by
    have := l2we_vf_mono l2weK l2weL pL (Nat.zero_le n); simpa [SelectorBuildTask.visitFuel] using this
  have f2 : 1 ≤ SelectorBuildTask.visitFuel l2weK l2weRt n := by
    have := l2we_vf_mono l2weK l2weRt pR (Nat.zero_le n); simpa [SelectorBuildTask.visitFuel] using this
  have f3 : 1 ≤ SelectorBuildTask.visitFuel l2weO l2weK n := by
    have := l2we_vf_mono l2weO l2weK pK (Nat.zero_le n); simpa [SelectorBuildTask.visitFuel] using this
  have g1 : 6*(1+2*l2weL) ≤ 6*(1+2*l2weL)*SelectorBuildTask.visitFuel l2weK l2weL n :=
    Nat.le_mul_of_pos_right _ f1
  have g2 : 6*(1+2*l2weRt) ≤ 6*(1+2*l2weRt)*SelectorBuildTask.visitFuel l2weK l2weRt n :=
    Nat.le_mul_of_pos_right _ f2
  have g3 : 6*(1+2*l2weK) ≤ 6*(1+2*l2weK)*SelectorBuildTask.visitFuel l2weO l2weK n :=
    Nat.le_mul_of_pos_right _ f3
  have hg1 : (l2weG1 : ℤ) ≤ lim.word := toZ (by unfold l2weG1; omega)
  have hg2 : (l2weG2 : ℤ) ≤ lim.word := toZ (by unfold l2weG2; omega)
  have hg3 : (l2weG3 : ℤ) ≤ lim.word := toZ (by unfold l2weG3; omega)
  have eSpZ : (l2weSpan n : ℤ) = (l2weC0 : ℤ)+((l2weL^n : ℕ) : ℤ)+((l2weRt^n : ℕ) : ℤ)+
      (selectorTraceSpace l2weK l2weL n : ℤ)+(selectorTraceSpace l2weK l2weRt n : ℤ)+((l2weK^n : ℕ) : ℤ)+
      (selectorTraceSpace l2weO l2weK n : ℤ)+15*(n : ℤ)+(l2weC1 : ℤ)+
      (l2weG1 : ℤ)*(SelectorBuildTask.visitFuel l2weK l2weL n : ℤ)+
      (l2weG2 : ℤ)*(SelectorBuildTask.visitFuel l2weK l2weRt n : ℤ)+
      (l2weG3 : ℤ)*(SelectorBuildTask.visitFuel l2weO l2weK n : ℤ) := by
    rw [eSp]; unfold l2weG1 l2weG2 l2weG3; push_cast; ring
  have eRelZ : (l2weRel n : ℤ) = (l2weC0 : ℤ)+((l2weL^n : ℕ) : ℤ)+((l2weRt^n : ℕ) : ℤ)+
      (selectorTraceSpace l2weK l2weL n : ℤ)+(selectorTraceSpace l2weK l2weRt n : ℤ)+((l2weK^n : ℕ) : ℤ)+
      (selectorTraceOffset l2weO l2weK n : ℤ) := by
    rw [eRel]; push_cast; ring
  have q1 : 0 ≤ (l2weG1 : ℤ)*(SelectorBuildTask.visitFuel l2weK l2weL n : ℤ) := by positivity
  have q2 : 0 ≤ (l2weG2 : ℤ)*(SelectorBuildTask.visitFuel l2weK l2weRt n : ℤ) := by positivity
  have q3 : 0 ≤ (l2weG3 : ℤ)*(SelectorBuildTask.visitFuel l2weO l2weK n : ℤ) := by positivity
  push_cast at eSpZ eRelZ
  have z1 : (0 : ℤ) ≤ (l2weL : ℤ)^n := by positivity
  have z2 : (0 : ℤ) ≤ (l2weRt : ℤ)^n := by positivity
  have z3 : (0 : ℤ) ≤ (l2weK : ℤ)^n := by positivity
  have z4 : (0 : ℤ) ≤ (l2weS : ℤ)^n := by positivity
  have z5 : (0 : ℤ) ≤ (l2weO : ℤ)^n := by positivity
  have hDivZ : ((l2weDiv n : ℕ) : ℤ) = (l2weS : ℤ)^n := by rw [← hDiv]; push_cast; rfl
  light_set ((l2weRel n : ℤ)-(selectorTraceOffset l2weO l2weK n : ℤ)) using eRelZ
  light_set (l2weSpan n : ℤ) using eSpZ,eRelZ
  light_call (log2_meets (d := d+1) (x := l2weS^n) hLog μ (by rw [hDiv]; push_cast at hW ⊢; omega))
    using hDiv with r μ' ⟨rfl,rfl⟩
  light_store out (l2weSpan n : ℤ) using hDiv
  light_store (out+1) ((w : ℤ)-2-(Nat.log 2 (l2weDiv n) : ℕ)) using hDiv
  light_store (out+2) (l2weRel n : ℤ) using hDiv
  light_store (out+3) (l2weDiv n : ℤ) using hDiv
  light_set 0 using hDiv
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [Function.update_of_ne (show out ≠ out+1 by omega),Function.update_of_ne (show out ≠ out+2 by omega),
      Function.update_of_ne (show out ≠ out+3 by omega)]
  · simp [Function.update_of_ne (show out+1 ≠ out+2 by omega),Function.update_of_ne (show out+1 ≠ out+3 by omega)]
  · simp [Function.update_of_ne (show out+2 ≠ out+3 by omega)]
  · simp
  · intro z hz
    unfold Outside at hz
    simp [show z ≠ out by omega,show z ≠ out+1 by omega,show z ≠ out+2 by omega,show z ≠ out+3 by omega]

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2weGeo_meets

end

/-! ### merged from `FrontierL2_Build_EmitListsJob` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the per-job list writer

`l2wejBody` (frame `[req, off, ob, rp, nr, cp, nc, run, side, nn, runs, S, lengths, pre]`) writes
the request and offset lists of one job (`R = rows`, `C = cols`, `RC = R·C`):

```
off[0] := ob ; (q, r) := (0, 1)
for g < nc-1: off[g+1] := ob+r+RC·(off[q]-ob) ; odometer_C(q, r)            -- row 0: ob+G b
(q, r) := (0, 1)
for f < nr-1: fa := r·C+RC·(off[q·nc]-ob) ; an := (f+1)·nc                  -- fa = F (f+1)
  for b < nc: off[an+b] := fa+off[b] ; odometer_R(q, r)
for a < nr: row := M(rp+a) ; an := a·nc
  for b < nc: t := cp+3b ; c1 := M(t+1)
    req[an+b] := 2·((((M t)·nn+row)·runs+run)·S+pre[c1])+side·lengths[c1]+M(t+2)
```
No division: `F (qR+r) = r·C+RC·F q` and `G (qC+r) = r+RC·G q` (`l2we_spreadA_step`), and
`F q = off[q·nc]-ob`, `G q = off[q]-ob` were written before (`q < g+1`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def l2weRw : ℕ := l2wAction.rows
def l2weCl : ℕ := l2wAction.cols

theorem l2we_RC : 2 ≤ l2weRw ∧ 2 ≤ l2weCl ∧ l2weO = l2weRw*l2weCl := by
  obtain ⟨t,ht,h1,-,h3,-⟩ := l2wAction_spec
  refine ⟨?_,?_,rfl⟩
  · show 2 ≤ l2wAction.rows
    rw [h1]
    calc 2 ≤ 2^11 := by norm_num
      _ ≤ (2^11)^t := Nat.le_self_pow (by omega) _
  · show 2 ≤ l2wAction.cols
    rw [h3]
    calc 2 ≤ 2^110 := by norm_num
      _ ≤ (2^110)^t := Nat.le_self_pow (by omega) _

theorem l2we_spreadA_zero (R C : ℕ) (hR : 1 < R) : l2weSpreadA R C 0 = 0 := by
  rw [l2weSpreadA]; simp [hR]

theorem l2we_spreadB_zero (R C : ℕ) (hC : 1 < C) : l2weSpreadB R C 0 = 0 := by
  rw [l2weSpreadB]; simp [hC]

theorem l2we_odo (C n : ℕ) (hC : 0 < C) :
    (n%C+1 = C → (n+1)%C = 0 ∧ (n+1)/C = n/C+1) ∧
    (n%C+1 ≠ C → (n+1)%C = n%C+1 ∧ (n+1)/C = n/C) := by
  have h1 := Nat.div_add_mod n C
  have h2 := Nat.mod_lt n hC
  constructor
  · intro h
    have := (Nat.div_mod_unique hC (a := n+1) (d := n/C+1) (c := 0)).mpr
      ⟨by rw [Nat.mul_add,Nat.mul_one]; omega,hC⟩
    exact ⟨this.2,this.1⟩
  · intro h
    have := (Nat.div_mod_unique hC (a := n+1) (d := n/C) (c := n%C+1)).mpr ⟨by omega,by omega⟩
    exact ⟨this.2,this.1⟩

theorem l2we_dm (a b n : ℕ) (hb : b < n) : (a*n+b)/n = a ∧ (a*n+b)%n = b := by
  have hn : 0 < n := by omega
  have := (Nat.div_mod_unique hn (a := a*n+b) (d := a) (c := b)).mpr ⟨by ring,hb⟩
  exact this

/-! ## Code -/

/-- The odometer of radix `Rad` on `(q, r) = (v 14, v 15)`. -/
def l2wejOdo (Rad : ℕ) : Stmt :=
  .set 15 (v 15 +' k 1) ;; .ite (v 15 =' k Rad) (.set 15 (k 0) ;; .set 14 (v 14 +' k 1)) .skip

def l2wejG : Stmt :=
  .store (v 1 +' v 16 +' k 1) (v 2 +' v 15 +' k l2weO *' (M (v 1 +' v 14) -' v 2)) ;; l2wejOdo l2weCl

def l2wejFIn : Stmt := .store (v 1 +' v 19 +' v 20) (v 18 +' M (v 1 +' v 20))

def l2wejF : Stmt :=
  .set 18 (v 15 *' k l2weCl +' k l2weO *' (M (v 1 +' v 14 *' v 6) -' v 2)) ;;
  .set 19 ((v 17 +' k 1) *' v 6) ;;
  Stmt.for 20 (v 6) l2wejFIn ;;
  l2wejOdo l2weRw

def l2wejREntry : Stmt :=
  .set 23 (v 5 +' k 3 *' v 20) ;;
  .set 24 (M (v 23 +' k 1)) ;;
  .store (v 0 +' v 19 +' v 20)
    (k 2 *' ((((M (v 23) *' v 9 +' v 22) *' v 10 +' v 7) *' v 11) +' M (v 13 +' v 24)) +'
      v 8 *' M (v 12 +' v 24) +' M (v 23 +' k 2))

def l2wejRRow : Stmt :=
  .set 22 (M (v 3 +' v 21)) ;; .set 19 (v 21 *' v 6) ;; Stmt.for 20 (v 6) l2wejREntry

def l2wejBody : Stmt :=
  .store (v 1) (v 2) ;; .set 14 (k 0) ;; .set 15 (k 1) ;; Stmt.for 16 (v 6 -' k 1) l2wejG ;;
  .set 14 (k 0) ;; .set 15 (k 1) ;; Stmt.for 17 (v 4 -' k 1) l2wejF ;;
  Stmt.for 21 (v 4) l2wejRRow ;; .set 0 (k 0)

def l2wejTime (nr nc : ℕ) : ℕ := 100*(nr*nc)+120*nr+60*nc+100

/-! ## The configuration -/

structure L2wejCfg where
  req : ℕ
  off : ℕ
  ob : ℕ
  rp : ℕ
  nr : ℕ
  cp : ℕ
  nc : ℕ
  run : ℕ
  side : ℕ
  nn : ℕ
  runs : ℕ
  S : ℕ
  lengths : ℕ
  pre : ℕ
  rowv : ℕ → ℕ
  c0 : ℕ → ℕ
  c1 : ℕ → ℕ
  c2 : ℕ → ℕ
  preV : ℕ → ℕ
  act : ℕ → ℕ

namespace L2wejCfg

variable (c : L2wejCfg)

def vals : List ℤ :=
  [(c.req : ℤ),(c.off : ℤ),(c.ob : ℤ),(c.rp : ℤ),(c.nr : ℤ),(c.cp : ℤ),(c.nc : ℤ),(c.run : ℤ),
    (c.side : ℤ),(c.nn : ℤ),(c.runs : ℤ),(c.S : ℤ),(c.lengths : ℤ),(c.pre : ℤ)]

def Regs (σ : State) : Prop :=
  σ.loc 0 = c.req ∧ σ.loc 1 = c.off ∧ σ.loc 2 = c.ob ∧ σ.loc 3 = c.rp ∧ σ.loc 4 = c.nr ∧
  σ.loc 5 = c.cp ∧ σ.loc 6 = c.nc ∧ σ.loc 7 = c.run ∧ σ.loc 8 = c.side ∧ σ.loc 9 = c.nn ∧
  σ.loc 10 = c.runs ∧ σ.loc 11 = c.S ∧ σ.loc 12 = c.lengths ∧ σ.loc 13 = c.pre

theorem Regs.of {c : L2wejCfg} {σ σ' : State} (h : c.Regs σ) (hl : ∀ y < 14, σ'.loc y = σ.loc y) :
    c.Regs σ' := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  exact ⟨by rw [hl 0 (by omega)]; exact h0,by rw [hl 1 (by omega)]; exact h1,
    by rw [hl 2 (by omega)]; exact h2,by rw [hl 3 (by omega)]; exact h3,
    by rw [hl 4 (by omega)]; exact h4,by rw [hl 5 (by omega)]; exact h5,
    by rw [hl 6 (by omega)]; exact h6,by rw [hl 7 (by omega)]; exact h7,
    by rw [hl 8 (by omega)]; exact h8,by rw [hl 9 (by omega)]; exact h9,
    by rw [hl 10 (by omega)]; exact h10,by rw [hl 11 (by omega)]; exact h11,
    by rw [hl 12 (by omega)]; exact h12,by rw [hl 13 (by omega)]; exact h13⟩

theorem Regs.upd {c : L2wejCfg} {σ : State} (h : c.Regs σ) {y : ℕ} (hy : 14 ≤ y) (z : ℤ) :
    c.Regs { σ with loc := Function.update σ.loc y z } :=
  h.of fun i hi => by simp only [Function.update_apply]; rw [if_neg (show ¬ i = y by omega)]

theorem regs_frame : c.Regs ⟨frame c.vals,μ⟩ := by
  simp [Regs,vals,frame]

def offV (a b : ℕ) : ℕ := c.ob+l2weSpreadA l2weRw l2weCl a+l2weSpreadB l2weRw l2weCl b

def Q (a b : ℕ) : ℕ := (c.c0 b*c.nn+c.rowv a)*c.runs+c.run

def reqV (a b : ℕ) : ℕ := 2*(c.Q a b*c.S+c.preV (c.c1 b))+c.side*c.act (c.c1 b)+c.c2 b

def memO (μ : ℕ → ℤ) (n z : ℕ) : ℤ :=
  if c.off ≤ z ∧ z < c.off+n then (c.offV ((z-c.off)/c.nc) ((z-c.off)%c.nc) : ℤ) else μ z

def memR (μ : ℕ → ℤ) (n z : ℕ) : ℤ :=
  if c.req ≤ z ∧ z < c.req+n then (c.reqV ((z-c.req)/c.nc) ((z-c.req)%c.nc) : ℤ)
  else c.memO μ (c.nr*c.nc) z

theorem memO_at (μ : ℕ → ℤ) {n t : ℕ} (ht : t < n) :
    c.memO μ n (c.off+t) = (c.offV (t/c.nc) (t%c.nc) : ℤ) := by
  simp [memO,ht]

theorem memO_succ (μ : ℕ → ℤ) (n : ℕ) :
    Function.update (c.memO μ n) (c.off+n) (c.offV (n/c.nc) (n%c.nc) : ℤ) = c.memO μ (n+1) := by
  funext z
  by_cases h : z = c.off+n
  · subst h; simp [memO]
  · rw [Function.update_of_ne h]
    unfold memO
    split_ifs <;> first | rfl | omega

theorem memR_at (μ : ℕ → ℤ) {n t : ℕ} (ht : t < n) :
    c.memR μ n (c.req+t) = (c.reqV (t/c.nc) (t%c.nc) : ℤ) := by
  simp [memR,ht]

theorem memR_succ (μ : ℕ → ℤ) (n : ℕ) :
    Function.update (c.memR μ n) (c.req+n) (c.reqV (n/c.nc) (n%c.nc) : ℤ) = c.memR μ (n+1) := by
  funext z
  by_cases h : z = c.req+n
  · subst h; simp [memR]
  · rw [Function.update_of_ne h]
    unfold memR
    split_ifs <;> first | rfl | omega

theorem memR_zero (μ : ℕ → ℤ) : c.memR μ 0 = c.memO μ (c.nr*c.nc) := by
  funext z; simp [memR]

theorem memO_zero (μ : ℕ → ℤ) : c.memO μ 0 = μ := by
  funext z; simp [memO]

structure Ok (lim : Limits) (μ : ℕ → ℤ) (live : Set ℤ) : Prop where
  nr0 : 0 < c.nr
  nc0 : 0 < c.nc
  runs1 : 1 ≤ c.runs
  sw : (lim.space : ℤ) ≤ lim.word
  wO : (l2weO : ℤ) ≤ lim.word
  wOff : ∀ a < c.nr, ∀ b < c.nc, (c.offV a b : ℤ) ≤ lim.word
  wQ : ∀ a < c.nr, ∀ b < c.nc, (c.Q a b : ℤ) ≤ lim.word
  wReq : ∀ a < c.nr, ∀ b < c.nc, (c.reqV a b : ℤ) ≤ lim.word
  spReq : c.req+c.nr*c.nc ≤ lim.space
  spOff : c.off+c.nr*c.nc ≤ lim.space
  rows : ∀ a < c.nr, μ (c.rp+a) = c.rowv a ∧ ((c.rp+a : ℕ) : ℤ) ∈ live ∧ c.rp+a < c.req ∧
    c.rp+a < c.off
  cols : ∀ b < c.nc, μ (c.cp+3*b) = c.c0 b ∧ μ (c.cp+3*b+1) = c.c1 b ∧ μ (c.cp+3*b+2) = c.c2 b ∧
    ((c.cp+3*b : ℕ) : ℤ) ∈ live ∧ ((c.cp+3*b+1 : ℕ) : ℤ) ∈ live ∧ ((c.cp+3*b+2 : ℕ) : ℤ) ∈ live ∧
    c.cp+3*b+2 < c.req ∧ c.cp+3*b+2 < c.off
  pres : ∀ b < c.nc, μ (c.pre+c.c1 b) = c.preV (c.c1 b) ∧ μ (c.lengths+c.c1 b) = c.act (c.c1 b) ∧
    ((c.pre+c.c1 b : ℕ) : ℤ) ∈ live ∧ ((c.lengths+c.c1 b : ℕ) : ℤ) ∈ live ∧
    c.pre+c.c1 b < c.req ∧ c.pre+c.c1 b < c.off ∧ c.lengths+c.c1 b < c.req ∧
    c.lengths+c.c1 b < c.off

variable {c}

theorem memR_below (μ : ℕ → ℤ) {n z : ℕ} (h1 : z < c.req) (h2 : z < c.off) :
    c.memR μ n z = μ z := by
  unfold memR memO
  split_ifs <;> first | omega | rfl

end L2wejCfg

/-! ## Rounds -/

section Rounds

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2we_wle {x y : ℕ} (h : x ≤ y) (hy : (y : ℤ) ≤ lim.word) : (x : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast h) hy

theorem l2wejOdo_iends {σ : State} {r : Set ℤ} {Rad m : ℕ} (hRad : 0 < Rad)
    (hw : ((m+1 : ℕ) : ℤ) ≤ lim.word) (hRw : (Rad : ℤ) ≤ lim.word)
    (h14 : σ.loc 14 = ((m/Rad : ℕ) : ℤ)) (h15 : σ.loc 15 = ((m%Rad : ℕ) : ℤ)) :
    IEnds lim P d (l2wejOdo Rad) σ r 16 fun σ' r' =>
      σ'.loc 14 = (((m+1)/Rad : ℕ) : ℤ) ∧ σ'.loc 15 = (((m+1)%Rad : ℕ) : ℤ) ∧
      (∀ y, y ≠ 14 → y ≠ 15 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  unfold l2wejOdo
  obtain ⟨o1,o2⟩ := l2we_odo Rad m hRad
  have hq : m/Rad ≤ m := Nat.div_le_self _ _
  have hmod := Nat.mod_lt m hRad
  have h1w : ((1 : ℕ) : ℤ) ≤ lim.word := l2we_wle (by omega) hw
  have h0w : ((0 : ℕ) : ℤ) ≤ lim.word := l2we_wle (by omega) hw
  refine IEnds.setG (ESR.addN (ESR.var h15) (ESR.const h1w) (l2we_wle (by omega) hRw))
    (by simp [Expr.cost]) fun σ1 a1 a2 a3 => ?_
  refine IEnds.l2vsIteEq (ESR.var a1) (ESR.const hRw) (fun he => ?_) (fun he => ?_)
    (by simp [Expr.cost])
  · have he' : m%Rad+1 = Rad := by exact_mod_cast he
    obtain ⟨e1,e2⟩ := o1 he'
    refine IEnds.setG (ESR.const h0w) (by simp [Expr.cost]) fun σ2 b1 b2 b3 => ?_
    have g14 : σ2.loc 14 = ((m/Rad : ℕ) : ℤ) := by rw [b2 14 (by omega),a2 14 (by omega)]; exact h14
    refine IEnds.l2vsSetL (ESR.addN (ESR.var g14) (ESR.const h1w) (l2we_wle (by omega) hw))
      (by simp [Expr.cost]) fun σ3 c1 c2 c3 => ?_
    refine ⟨by rw [c1,e2],by rw [c2 15 (by omega),b1,e1],fun y hy1 hy2 => ?_,by rw [c3,b3,a3],rfl⟩
    rw [c2 y hy1,b2 y hy2,a2 y hy2]
  · have he' : m%Rad+1 ≠ Rad := by intro h; apply he; exact_mod_cast h
    obtain ⟨e1,e2⟩ := o2 he'
    refine IEnds.skip ⟨by rw [a2 14 (by omega),h14,e2],by rw [a1,e1],fun y hy1 hy2 => a2 y hy2,a3,rfl⟩

theorem l2we_memUpd {m m' : ℕ → ℤ} {b : ℕ} {z : ℤ} (h1 : m' b = z) (h2 : ∀ y, y ≠ b → m' y = m y) :
    m' = Function.update m b z := by
  funext y
  by_cases hy : y = b
  · subst hy; simp [h1]
  · rw [Function.update_of_ne hy,h2 y hy]

/-! ### Row 0 -/

def L2wejCfg.IG (c : L2wejCfg) (μ : ℕ → ℤ) (live : Set ℤ) (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  c.Regs σ ∧ σ.loc 14 = (((j+1)/l2weCl : ℕ) : ℤ) ∧ σ.loc 15 = (((j+1)%l2weCl : ℕ) : ℤ) ∧
  σ.mem = c.memO μ (j+1) ∧ live ⊆ r ∧ ∀ t < j+1, ((c.off+t : ℕ) : ℤ) ∈ r

theorem l2wejG_iends {c : L2wejCfg} {μ : ℕ → ℤ} {live : Set ℤ} (ok : c.Ok lim μ live)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < c.nc-1) (h16 : σ.loc 16 = (j : ℤ))
    (hI : c.IG μ live j σ r) :
    IEnds lim P d l2wejG σ r 40 fun σ' r' =>
      σ'.loc 16 = j ∧ c.IG μ live (j+1) { σ' with loc := Function.update σ'.loc 16 ((j : ℤ)+1) } r' := by
  obtain ⟨hR,h14,h15,hm,hl,hw⟩ := hI
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩ := hR
  obtain ⟨hR2,hC2,hO⟩ := l2we_RC
  have nr0 := ok.nr0
  have hjn : j+1 < c.nc := by omega
  have hNC : c.nc ≤ c.nr*c.nc := Nat.le_mul_of_pos_left _ nr0
  have hsp := ok.spOff
  have hsw := ok.sw
  set q := (j+1)/l2weCl with hq
  set rr := (j+1)%l2weCl with hrr
  have hqlt : q < j+1 := Nat.div_lt_self (by omega) (by omega)
  have hdm : q*l2weCl+rr = j+1 := by rw [hq,hrr]; exact Nat.div_add_mod' (j+1) l2weCl
  have hrrC : rr < l2weCl := Nat.mod_lt _ (by omega)
  have hqdm := l2we_dm 0 q c.nc (by omega)
  simp only [Nat.zero_mul,Nat.zero_add] at hqdm
  have hjdm := l2we_dm 0 (j+1) c.nc hjn
  simp only [Nat.zero_mul,Nat.zero_add] at hjdm
  have vq : c.offV 0 q = c.ob+l2weSpreadB l2weRw l2weCl q := by
    simp [L2wejCfg.offV,l2we_spreadA_zero _ _ hR2]
  have vj : c.offV 0 (j+1) = c.ob+(rr+l2weO*l2weSpreadB l2weRw l2weCl q) := by
    rw [L2wejCfg.offV,l2we_spreadA_zero _ _ hR2,← hdm,l2we_spreadB_step _ _ _ _ hC2 hrrC,hO]; ring
  have hW : (c.offV 0 (j+1) : ℤ) ≤ lim.word := ok.wOff 0 nr0 (j+1) hjn
  have hOq : l2weO*l2weSpreadB l2weRw l2weCl q ≤ c.offV 0 (j+1) := by rw [vj]; omega
  have hsq : l2weSpreadB l2weRw l2weCl q ≤ l2weO*l2weSpreadB l2weRw l2weCl q :=
    Nat.le_mul_of_pos_left _ (by rw [hO]; positivity)
  have wsp : ((c.off+j+1 : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by omega) hsw
  have eA : ESR lim σ r (v 1 +' v 16 +' k 1) ((c.off+j+1 : ℕ) : ℤ) :=
    ESR.addN (ESR.addN (ESR.var g1) (ESR.var h16) (l2we_wle (by omega) wsp)) (ESR.const (l2we_wle (by omega) wsp)) wsp
  have eL : ESR lim σ r (M (v 1 +' v 14)) ((c.offV 0 q : ℕ) : ℤ) :=
    ESR.load (ESR.addN (ESR.var g1) (ESR.var h14) (l2we_wle (by omega) wsp)) (by omega)
      (by rw [hm,c.memO_at μ hqlt,hqdm.1,hqdm.2]) (hw q hqlt)
  have hsub : c.offV 0 q-c.ob = l2weSpreadB l2weRw l2weCl q := by rw [vq]; omega
  have eS := ESR.subN eL (ESR.var g2) (by rw [vq]; omega) (l2we_wle (by rw [vq,vj]; omega) hW)
  rw [hsub] at eS
  have eM := ESR.mulN (ESR.const ok.wO) eS (l2we_wle hOq hW)
  have eV := ESR.addN (ESR.addN (ESR.var g2) (ESR.var h15) (l2we_wle (by rw [vj]; omega) hW)) eM
    (l2we_wle (by rw [vj]; omega) hW)
  have hval : c.ob+rr+l2weO*l2weSpreadB l2weRw l2weCl q = c.offV ((j+1)/c.nc) ((j+1)%c.nc) := by
    rw [hjdm.1,hjdm.2,vj]; ring
  rw [hval] at eV
  refine IEnds.storeG (b := c.off+(j+1)) (by rw [← Nat.add_assoc]; exact eA) eV (by omega)
    (by simp [Expr.cost]) fun σ1 a1 a2 a3 => ?_
  have hm1 : σ1.mem = c.memO μ (j+1+1) := by
    rw [← c.memO_succ,l2we_memUpd a2 a3,hm]
  have g14 : σ1.loc 14 = (((j+1)/l2weCl : ℕ) : ℤ) := by rw [a1]; exact h14
  have g15 : σ1.loc 15 = (((j+1)%l2weCl : ℕ) : ℤ) := by rw [a1]; exact h15
  refine (l2wejOdo_iends (m := j+1) (by omega) (l2we_wle (y := lim.space) (by omega) hsw)
    (l2we_wle (by rw [hO]; exact Nat.le_mul_of_pos_left _ (by omega)) ok.wO) g14 g15).mono
    (by simp [Expr.cost]) ?_
  rintro σ2 r2 ⟨b14,b15,bl,bm,rfl⟩
  have hR1 : c.Regs σ2 := (show c.Regs σ from ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩).of
    fun y hy => by rw [bl y (by omega) (by omega),a1]
  refine ⟨by rw [bl 16 (by omega) (by omega),a1]; exact h16,hR1.upd (by omega) _,?_,?_,?_,?_,?_⟩
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact b14
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact b15
  · show σ2.mem = _; rw [bm,hm1]
  · exact hl.trans (Set.subset_insert _ _)
  · intro t ht
    by_cases h : t = j+1
    · subst h; rw [← Nat.add_assoc]; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hw t (by omega))

/-! ### Rows `1 … nr-1` -/

def L2wejCfg.IFi (c : L2wejCfg) (μ : ℕ → ℤ) (live : Set ℤ) (j : ℕ) (x14 x15 : ℤ) (b : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  c.Regs σ ∧ σ.loc 14 = x14 ∧ σ.loc 15 = x15 ∧ σ.loc 17 = j ∧
  σ.loc 18 = (l2weSpreadA l2weRw l2weCl (j+1) : ℤ) ∧ σ.loc 19 = (((j+1)*c.nc : ℕ) : ℤ) ∧
  σ.mem = c.memO μ ((j+1)*c.nc+b) ∧ live ⊆ r ∧ ∀ t < (j+1)*c.nc+b, ((c.off+t : ℕ) : ℤ) ∈ r

theorem l2wejFIn_iends {c : L2wejCfg} {μ : ℕ → ℤ} {live : Set ℤ} (ok : c.Ok lim μ live)
    {j b : ℕ} {x14 x15 : ℤ} {σ : State} {r : Set ℤ} (hj : j < c.nr-1) (hb : b < c.nc)
    (h20 : σ.loc 20 = (b : ℤ)) (hI : c.IFi μ live j x14 x15 b σ r) :
    IEnds lim P d l2wejFIn σ r 12 fun σ' r' =>
      σ'.loc 20 = b ∧ c.IFi μ live j x14 x15 (b+1)
        { σ' with loc := Function.update σ'.loc 20 ((b : ℤ)+1) } r' := by
  obtain ⟨hR,h14,h15,h17,h18,h19,hm,hl,hw⟩ := hI
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩ := hR
  obtain ⟨hR2,hC2,hO⟩ := l2we_RC
  have hsp := ok.spOff
  have hsw := ok.sw
  have e2 : (j+2)*c.nc = (j+1)*c.nc+c.nc := by ring
  have e3 : (j+2)*c.nc ≤ c.nr*c.nc := Nat.mul_le_mul_right _ (by omega)
  have e1 : c.nc ≤ (j+1)*c.nc := Nat.le_mul_of_pos_left _ (by omega)
  have hbdm := l2we_dm 0 b c.nc hb
  simp only [Nat.zero_mul,Nat.zero_add] at hbdm
  have hndm := l2we_dm (j+1) b c.nc hb
  have vb : c.offV 0 b = c.ob+l2weSpreadB l2weRw l2weCl b := by
    simp [L2wejCfg.offV,l2we_spreadA_zero _ _ hR2]
  have hW : (c.offV (j+1) b : ℤ) ≤ lim.word := ok.wOff (j+1) (by omega) b hb
  have wsp : ((c.off+(j+1)*c.nc+b : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by omega) hsw
  have eA : ESR lim σ r (v 1 +' v 19 +' v 20) ((c.off+(j+1)*c.nc+b : ℕ) : ℤ) :=
    ESR.addN (ESR.addN (ESR.var g1) (ESR.var h19) (l2we_wle (by omega) wsp)) (ESR.var h20) wsp
  have eL : ESR lim σ r (M (v 1 +' v 20)) ((c.offV 0 b : ℕ) : ℤ) :=
    ESR.load (ESR.addN (ESR.var g1) (ESR.var h20) (l2we_wle (by omega) wsp)) (by omega)
      (by rw [hm,c.memO_at μ (show b < (j+1)*c.nc+b by omega),hbdm.1,hbdm.2]) (hw b (by omega))
  have eV := ESR.addN (ESR.var h18) eL (l2we_wle (by simp only [L2wejCfg.offV] at vb ⊢; omega) hW)
  have hval : l2weSpreadA l2weRw l2weCl (j+1)+c.offV 0 b =
      c.offV (((j+1)*c.nc+b)/c.nc) (((j+1)*c.nc+b)%c.nc) := by
    rw [hndm.1,hndm.2,vb,L2wejCfg.offV]; ring
  rw [hval] at eV
  refine IEnds.l2vsStoreL (b := c.off+((j+1)*c.nc+b)) (by rw [← Nat.add_assoc]; exact eA) eV
    (by omega) (by simp [Expr.cost]) fun σ1 a1 a2 a3 => ?_
  have hm1 : σ1.mem = c.memO μ ((j+1)*c.nc+b+1) := by
    rw [← c.memO_succ,l2we_memUpd a2 a3,hm]
  refine ⟨by rw [a1]; exact h20,?_⟩
  have hR1 : c.Regs σ1 := (show c.Regs σ from ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩).of
    fun y hy => by rw [a1]
  refine ⟨hR1.upd (by omega) _,?_,?_,?_,?_,?_,?_,hl.trans (Set.subset_insert _ _),?_⟩
  · simp only [Function.update_apply]; rw [if_neg (by omega),a1]; exact h14
  · simp only [Function.update_apply]; rw [if_neg (by omega),a1]; exact h15
  · simp only [Function.update_apply]; rw [if_neg (by omega),a1]; exact h17
  · simp only [Function.update_apply]; rw [if_neg (by omega),a1]; exact h18
  · simp only [Function.update_apply]; rw [if_neg (by omega),a1]; exact h19
  · show σ1.mem = _; rw [hm1]; rfl
  · intro t ht
    by_cases h : t = (j+1)*c.nc+b
    · subst h; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hw t (by omega))

def L2wejCfg.IF (c : L2wejCfg) (μ : ℕ → ℤ) (live : Set ℤ) (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  c.Regs σ ∧ σ.loc 14 = (((j+1)/l2weRw : ℕ) : ℤ) ∧ σ.loc 15 = (((j+1)%l2weRw : ℕ) : ℤ) ∧
  σ.mem = c.memO μ ((j+1)*c.nc) ∧ live ⊆ r ∧ ∀ t < (j+1)*c.nc, ((c.off+t : ℕ) : ℤ) ∈ r

set_option maxHeartbeats 1000000 in
theorem l2wejF_iends {c : L2wejCfg} {μ : ℕ → ℤ} {live : Set ℤ} (ok : c.Ok lim μ live)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < c.nr-1) (h17 : σ.loc 17 = (j : ℤ))
    (hI : c.IF μ live j σ r) :
    IEnds lim P d l2wejF σ r (20*c.nc+50) fun σ' r' =>
      σ'.loc 17 = j ∧ c.IF μ live (j+1) { σ' with loc := Function.update σ'.loc 17 ((j : ℤ)+1) } r' := by
  obtain ⟨hR,h14,h15,hm,hl,hw⟩ := hI
  have hR0 := hR
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩ := hR
  obtain ⟨hR2,hC2,hO⟩ := l2we_RC
  have nc0 := ok.nc0
  have hsp := ok.spOff
  have hsw := ok.sw
  set q := (j+1)/l2weRw with hq
  set rr := (j+1)%l2weRw with hrr
  have hqlt : q < j+1 := Nat.div_lt_self (by omega) (by omega)
  have hdm : q*l2weRw+rr = j+1 := by rw [hq,hrr]; exact Nat.div_add_mod' (j+1) l2weRw
  have hrrR : rr < l2weRw := Nat.mod_lt _ (by omega)
  have hqn : q*c.nc < (j+1)*c.nc := Nat.mul_lt_mul_of_pos_right hqlt nc0
  have e3 : (j+2)*c.nc ≤ c.nr*c.nc := Nat.mul_le_mul_right _ (by omega)
  have e2 : (j+2)*c.nc = (j+1)*c.nc+c.nc := by ring
  have hqdm := l2we_dm q 0 c.nc nc0
  simp only [Nat.add_zero] at hqdm
  have vq : c.offV q 0 = c.ob+l2weSpreadA l2weRw l2weCl q := by
    simp [L2wejCfg.offV,l2we_spreadB_zero _ _ hC2]
  have vj : c.offV (j+1) 0 = c.ob+(rr*l2weCl+l2weO*l2weSpreadA l2weRw l2weCl q) := by
    rw [L2wejCfg.offV,l2we_spreadB_zero _ _ hC2,← hdm,l2we_spreadA_step _ _ _ _ hR2 hrrR,hO]; ring
  have hFj : l2weSpreadA l2weRw l2weCl (j+1) = rr*l2weCl+l2weO*l2weSpreadA l2weRw l2weCl q := by
    rw [← hdm,l2we_spreadA_step _ _ _ _ hR2 hrrR,hO]
  have hW : (c.offV (j+1) 0 : ℤ) ≤ lim.word := ok.wOff (j+1) (by omega) 0 nc0
  have hsq : l2weSpreadA l2weRw l2weCl q ≤ l2weO*l2weSpreadA l2weRw l2weCl q :=
    Nat.le_mul_of_pos_left _ (by rw [hO]; positivity)
  have wsp : ((c.off+c.nr*c.nc : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by omega) hsw
  have hNN : c.nr ≤ c.nr*c.nc := Nat.le_mul_of_pos_right _ nc0
  have hj2 : j+2 ≤ (j+2)*c.nc := Nat.le_mul_of_pos_right _ nc0
  have wC : (l2weCl : ℤ) ≤ lim.word := l2we_wle (by rw [hO]; exact Nat.le_mul_of_pos_left _ (by omega)) ok.wO
  have hsub : c.offV q 0-c.ob = l2weSpreadA l2weRw l2weCl q := by rw [vq]; omega
  have hqw : q*c.nc ≤ c.nr*c.nc := Nat.mul_le_mul_right _ (by omega)
  have eS := ESR.subN (ESR.load (σ := σ) (r := r) (ESR.addN (ESR.var g1) (ESR.mulN (ESR.var h14) (ESR.var g6)
          (l2we_wle (by omega) wsp)) (l2we_wle (by omega) wsp)) (by omega)
          (by rw [hm,c.memO_at μ hqn,hqdm.1,hqdm.2]) (hw _ hqn))
        (ESR.var g2) (by rw [vq]; omega) (l2we_wle (by rw [vq,vj]; omega) hW)
  rw [hsub] at eS
  have hrC : rr*l2weCl ≤ c.offV (j+1) 0 := by rw [vj]; omega
  have hOq : l2weO*l2weSpreadA l2weRw l2weCl q ≤ c.offV (j+1) 0 := by rw [vj]; omega
  have eF := ESR.addN (ESR.mulN (ESR.var h15) (ESR.const wC) (l2we_wle hrC hW))
    (ESR.mulN (ESR.const ok.wO) eS (l2we_wle hOq hW)) (l2we_wle (by rw [vj]; omega) hW)
  have hval : rr*l2weCl+l2weO*l2weSpreadA l2weRw l2weCl q = l2weSpreadA l2weRw l2weCl (j+1) := by
    rw [hFj]
  rw [hval] at eF
  refine IEnds.setG eF (by simp [Expr.cost]) fun σ1 a1 a2 a3 => ?_
  have hR1 : c.Regs σ1 := hR0.of fun y hy => a2 y (by omega)
  have hR1c := hR1
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13⟩ := hR1
  have f17 : σ1.loc 17 = (j : ℤ) := by rw [a2 17 (by omega)]; exact h17
  have eN := ESR.mulN (ESR.addN (σ := σ1) (r := r) (ESR.var f17) (ESR.const (n := 1) (l2we_wle (by omega) wsp))
    (l2we_wle (by omega) wsp)) (ESR.var f6) (l2we_wle (y := c.off+c.nr*c.nc) (by
      have : (j+1)*c.nc ≤ c.nr*c.nc := Nat.mul_le_mul_right _ (by omega)
      omega) wsp)
  refine IEnds.setG eN (by simp [Expr.cost]) fun σ2 b1 b2 b3 => ?_
  have hR2' : c.Regs σ2 := hR1c.of fun y hy => b2 y (by omega)
  have fg6 : σ2.loc 6 = (c.nc : ℤ) := hR2'.2.2.2.2.2.2.1
  refine IEnds.seq (20*c.nc+6) (Q₁ := fun σ r => c.IFi μ live j (((j+1)/l2weRw : ℕ) : ℤ)
      (((j+1)%l2weRw : ℕ) : ℤ) c.nc σ r)
    (IEnds.for (c.IFi μ live j (((j+1)/l2weRw : ℕ) : ℤ) (((j+1)%l2weRw : ℕ) : ℤ)) c.nc 12 ?_
      (fun b σ r hb h20 hI => l2wejFIn_iends ok hj hb h20 hI) (fun σ r _ h => h)
      (fun b σ r _ _ hI => ⟨trivial,by simp only [Expr.val]; exact hI.1.2.2.2.2.2.2.1,trivial⟩)
      (l2we_wle (y := c.off+c.nr*c.nc) (by
        have : c.nc ≤ c.nr*c.nc := Nat.le_mul_of_pos_left _ ok.nr0
        omega) wsp) (by simp [Expr.cost]; ring_nf; omega)) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨hR2'.upd (by omega) _,?_,?_,?_,?_,?_,?_,hl,?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega),b2 14 (by omega),a2 14 (by omega)]; exact h14
    · simp only [Function.update_apply]; rw [if_neg (by omega),b2 15 (by omega),a2 15 (by omega)]; exact h15
    · simp only [Function.update_apply]; rw [if_neg (by omega),b2 17 (by omega)]; exact f17
    · simp only [Function.update_apply]; rw [if_neg (by omega),b2 18 (by omega),a1]
    · simp only [Function.update_apply]; rw [if_neg (by omega),b1]
    · show σ2.mem = _; rw [b3,a3,hm]; rfl
    · intro t ht; exact hw t (by omega)
  · rintro σ3 r3 ⟨i0,i14,i15,i17,-,-,im,il,iw⟩
    refine (l2wejOdo_iends (m := j+1) (by omega) (l2we_wle (y := lim.space) (by
        omega) hsw)
      (l2we_wle (by rw [hO]; exact Nat.le_mul_of_pos_right _ (by omega)) ok.wO) i14 i15).mono
      (by simp only [Expr.cost]; omega) ?_
    rintro σ4 r4 ⟨k14,k15,kl,km,rfl⟩
    have hR4 : c.Regs σ4 := i0.of fun y hy => kl y (by omega) (by omega)
    refine ⟨by rw [kl 17 (by omega) (by omega)]; exact i17,hR4.upd (by omega) _,?_,?_,?_,il,?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact k14
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact k15
    · show σ4.mem = _; rw [km,im,← e2]
    · intro t ht; exact iw t (by rw [← e2]; exact ht)

/-! ### Requests -/

def L2wejCfg.IRe (c : L2wejCfg) (μ : ℕ → ℤ) (live : Set ℤ) (a b : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  c.Regs σ ∧ σ.loc 21 = a ∧ σ.loc 22 = (c.rowv a : ℤ) ∧ σ.loc 19 = ((a*c.nc : ℕ) : ℤ) ∧
  σ.mem = c.memR μ (a*c.nc+b) ∧ live ⊆ r ∧ (∀ t < c.nr*c.nc, ((c.off+t : ℕ) : ℤ) ∈ r) ∧
  ∀ t < a*c.nc+b, ((c.req+t : ℕ) : ℤ) ∈ r

set_option maxHeartbeats 1000000 in
theorem l2wejREntry_iends {c : L2wejCfg} {μ : ℕ → ℤ} {live : Set ℤ} (ok : c.Ok lim μ live)
    {a b : ℕ} {σ : State} {r : Set ℤ} (ha : a < c.nr) (hb : b < c.nc)
    (h20 : σ.loc 20 = (b : ℤ)) (hI : c.IRe μ live a b σ r) :
    IEnds lim P d l2wejREntry σ r 50 fun σ' r' =>
      σ'.loc 20 = b ∧ c.IRe μ live a (b+1) { σ' with loc := Function.update σ'.loc 20 ((b : ℤ)+1) } r' := by
  obtain ⟨hR,h21,h22,h19,hm,hl,ho,hw⟩ := hI
  have hR0 := hR
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩ := hR
  obtain ⟨hR2,hC2,hO⟩ := l2we_RC
  have hsw := ok.sw
  have hsp := ok.spReq
  have hO4 : 4 ≤ l2weO := by rw [hO]; exact le_trans (by norm_num) (Nat.mul_le_mul hR2 hC2)
  have e3 : (a+1)*c.nc ≤ c.nr*c.nc := Nat.mul_le_mul_right _ (by omega)
  have e2 : (a+1)*c.nc = a*c.nc+c.nc := by ring
  obtain ⟨m0,m1,m2,l0,l1,l2,sp,sp'⟩ := ok.cols b hb
  obtain ⟨p0,p1,pl0,pl1,pq0,po0,pq1,po1⟩ := ok.pres b hb
  have hNN1 : 1 ≤ c.nr*c.nc := Nat.mul_pos ok.nr0 ok.nc0
  have ps0 : c.pre+c.c1 b < lim.space := by omega
  have ps1 : c.lengths+c.c1 b < lim.space := by omega
  have wsp : ((c.cp+3*b+2 : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by omega) hsw
  have hmR (z : ℕ) (h1 : z < c.req) (h2 : z < c.off) : σ.mem z = μ z := by
    rw [hm]; exact c.memR_below μ h1 h2
  have eT : ESR lim σ r (v 5 +' k 3 *' v 20) ((c.cp+3*b : ℕ) : ℤ) :=
    ESR.addN (ESR.var g5) (ESR.mulN (ESR.const (l2we_wle (y := l2weO) (by omega) ok.wO))
      (ESR.var h20) (l2we_wle (by omega) wsp)) (l2we_wle (by omega) wsp)
  refine IEnds.setG eT (by simp [Expr.cost]) fun σ1 a1 a2 a3 => ?_
  have hR1 : c.Regs σ1 := hR0.of fun y hy => a2 y (by omega)
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13⟩ := hR1
  have e1 : ESR lim σ1 r (M (v 23 +' k 1)) (c.c1 b : ℤ) :=
    ESR.load (ESR.addN (ESR.var a1) (ESR.const (l2we_wle (by omega) wsp)) (l2we_wle (by omega) wsp))
      (by omega) (by rw [a3,hmR _ (by omega) (by omega),m1]) (hl l1)
  refine IEnds.setG e1 (by simp [Expr.cost]) fun σ2 b1 b2 b3 => ?_
  have k23 : σ2.loc 23 = ((c.cp+3*b : ℕ) : ℤ) := by rw [b2 23 (by omega)]; exact a1
  have k22 : σ2.loc 22 = (c.rowv a : ℤ) := by rw [b2 22 (by omega),a2 22 (by omega)]; exact h22
  have k19 : σ2.loc 19 = ((a*c.nc : ℕ) : ℤ) := by rw [b2 19 (by omega),a2 19 (by omega)]; exact h19
  have k20 : σ2.loc 20 = (b : ℤ) := by rw [b2 20 (by omega),a2 20 (by omega)]; exact h20
  have k21 : σ2.loc 21 = (a : ℤ) := by rw [b2 21 (by omega),a2 21 (by omega)]; exact h21
  have hR2' : c.Regs σ2 := hR0.of fun y hy => by rw [b2 y (by omega),a2 y (by omega)]
  obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13⟩ := hR2'
  have hmem2 : σ2.mem = σ.mem := by rw [b3,a3]
  have hm2 (z : ℕ) (h1 : z < c.req) (h2 : z < c.off) : σ2.mem z = μ z := by rw [hmem2]; exact hmR z h1 h2
  -- the value
  have wR : (c.reqV a b : ℤ) ≤ lim.word := ok.wReq a ha b hb
  have wQ : (c.Q a b : ℤ) ≤ lim.word := ok.wQ a ha b hb
  have runs1 := ok.runs1
  have q1 : c.c0 b*c.nn+c.rowv a ≤ (c.c0 b*c.nn+c.rowv a)*c.runs := Nat.le_mul_of_pos_right _ runs1
  have hQ : c.Q a b = (c.c0 b*c.nn+c.rowv a)*c.runs+c.run := rfl
  have hRv : c.reqV a b = 2*(c.Q a b*c.S+c.preV (c.c1 b))+c.side*c.act (c.c1 b)+c.c2 b := rfl
  have x1 : ESR lim σ2 r (M (v 23)) (c.c0 b : ℤ) :=
    ESR.load (ESR.var k23) (by omega) (by rw [hm2 _ (by omega) (by omega),m0]) (hl l0)
  have x5 := ESR.addN (ESR.mulN (ESR.addN (ESR.mulN x1 (ESR.var n9) (l2we_wle (by omega) wQ))
    (ESR.var k22) (l2we_wle (by omega) wQ)) (ESR.var n10) (l2we_wle (by omega) wQ)) (ESR.var n7)
    (l2we_wle (by omega) wQ)
  have x7 : ESR lim σ2 r (M (v 13 +' v 24)) (c.preV (c.c1 b) : ℤ) :=
    ESR.load (ESR.addN (ESR.var n13) (ESR.var b1) (l2we_wle (y := lim.space) (by omega) hsw))
      ps0 (by rw [hm2 _ (by omega) (by omega),p0]) (hl pl0)
  have x10 : ESR lim σ2 r (M (v 12 +' v 24)) (c.act (c.c1 b) : ℤ) :=
    ESR.load (ESR.addN (ESR.var n12) (ESR.var b1) (l2we_wle (y := lim.space) (by omega) hsw))
      ps1 (by rw [hm2 _ (by omega) (by omega),p1]) (hl pl1)
  have x13 : ESR lim σ2 r (M (v 23 +' k 2)) (c.c2 b : ℤ) :=
    ESR.load (ESR.addN (ESR.var k23) (ESR.const (l2we_wle (by omega) wsp)) (l2we_wle (by omega) wsp))
      (by omega) (by rw [hm2 _ (by omega) (by omega),m2]) (hl l2)
  have x6 := ESR.mulN x5 (ESR.var n11) (l2we_wle (by rw [hRv,← hQ]; omega) wR)
  have x8 := ESR.addN x6 x7 (l2we_wle (by rw [hRv,← hQ]; omega) wR)
  have x9 := ESR.mulN (ESR.const (n := 2) (l2we_wle (y := l2weO) (by omega) ok.wO)) x8
    (l2we_wle (by rw [hRv,← hQ]; omega) wR)
  have x11 := ESR.mulN (ESR.var n8) x10 (l2we_wle (by rw [hRv]; omega) wR)
  have x14 := ESR.addN (ESR.addN x9 x11 (l2we_wle (by rw [hRv,← hQ]; omega) wR)) x13
    (l2we_wle (by rw [hRv,← hQ]) wR)
  have hab := l2we_dm a b c.nc hb
  have hval : 2*(((c.c0 b*c.nn+c.rowv a)*c.runs+c.run)*c.S+c.preV (c.c1 b))+c.side*c.act (c.c1 b)+c.c2 b =
      c.reqV ((a*c.nc+b)/c.nc) ((a*c.nc+b)%c.nc) := by rw [hab.1,hab.2]; rfl
  rw [hval] at x14
  have wsq : ((c.req+(a*c.nc+b) : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by omega) hsw
  have eA : ESR lim σ2 r (v 0 +' v 19 +' v 20) ((c.req+(a*c.nc+b) : ℕ) : ℤ) := by
    rw [← Nat.add_assoc]
    exact ESR.addN (ESR.addN (ESR.var n0) (ESR.var k19) (l2we_wle (by omega) wsq)) (ESR.var k20)
      (l2we_wle (by omega) wsq)
  refine IEnds.l2vsStoreL eA x14 (by omega) (by simp [Expr.cost]) fun σ3 c1 c2 c3 => ?_
  have hm3 : σ3.mem = c.memR μ (a*c.nc+b+1) := by
    rw [← c.memR_succ,l2we_memUpd c2 c3,hmem2,hm]
  refine ⟨by rw [c1]; exact k20,?_⟩
  have hR3 : c.Regs σ3 := (show c.Regs σ2 from ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13⟩).of
    fun y hy => by rw [c1]
  refine ⟨hR3.upd (by omega) _,?_,?_,?_,?_,hl.trans (Set.subset_insert _ _),
    fun t ht => Set.mem_insert_of_mem _ (ho t ht),?_⟩
  · simp only [Function.update_apply]; rw [if_neg (by omega),c1]; exact k21
  · simp only [Function.update_apply]; rw [if_neg (by omega),c1]; exact k22
  · simp only [Function.update_apply]; rw [if_neg (by omega),c1]; exact k19
  · show σ3.mem = _; rw [hm3]; rfl
  · intro t ht
    by_cases h : t = a*c.nc+b
    · subst h; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hw t (by omega))

def L2wejCfg.IR (c : L2wejCfg) (μ : ℕ → ℤ) (live : Set ℤ) (a : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  c.Regs σ ∧ σ.mem = c.memR μ (a*c.nc) ∧ live ⊆ r ∧ (∀ t < c.nr*c.nc, ((c.off+t : ℕ) : ℤ) ∈ r) ∧
  ∀ t < a*c.nc, ((c.req+t : ℕ) : ℤ) ∈ r

set_option maxHeartbeats 1000000 in
theorem l2wejRRow_iends {c : L2wejCfg} {μ : ℕ → ℤ} {live : Set ℤ} (ok : c.Ok lim μ live)
    {a : ℕ} {σ : State} {r : Set ℤ} (ha : a < c.nr) (h21 : σ.loc 21 = (a : ℤ))
    (hI : c.IR μ live a σ r) :
    IEnds lim P d l2wejRRow σ r (58*c.nc+20) fun σ' r' =>
      σ'.loc 21 = a ∧ c.IR μ live (a+1) { σ' with loc := Function.update σ'.loc 21 ((a : ℤ)+1) } r' := by
  obtain ⟨hR,hm,hl,ho,hw⟩ := hI
  have hR0 := hR
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩ := hR
  have hsw := ok.sw
  have nc0 := ok.nc0
  have e3 : (a+1)*c.nc ≤ c.nr*c.nc := Nat.mul_le_mul_right _ (by omega)
  have e2 : (a+1)*c.nc = a*c.nc+c.nc := by ring
  have hNN : c.nc ≤ c.nr*c.nc := Nat.le_mul_of_pos_left _ ok.nr0
  obtain ⟨m0,l0,s0,s0'⟩ := ok.rows a ha
  have hNN1 : 1 ≤ c.nr*c.nc := Nat.mul_pos ok.nr0 ok.nc0
  have wsp : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
  have eRow : ESR lim σ r (M (v 3 +' v 21)) (c.rowv a : ℤ) :=
    ESR.load (ESR.addN (ESR.var g3) (ESR.var h21) (l2we_wle (y := lim.space) (by have := ok.spReq; omega) wsp)) (by have := ok.spReq; omega)
      (by rw [hm,c.memR_below μ s0 s0',m0]) (hl l0)
  refine IEnds.setG eRow (by simp [Expr.cost]) fun σ1 a1 a2 a3 => ?_
  have hR1 : c.Regs σ1 := hR0.of fun y hy => a2 y (by omega)
  have f21 : σ1.loc 21 = (a : ℤ) := by rw [a2 21 (by omega)]; exact h21
  have f6 : σ1.loc 6 = (c.nc : ℤ) := hR1.2.2.2.2.2.2.1
  have eN := ESR.mulN (σ := σ1) (r := r) (ESR.var f21) (ESR.var f6)
    (l2we_wle (y := lim.space) (show a*c.nc ≤ lim.space by
      have := ok.spReq; have : a*c.nc ≤ (a+1)*c.nc := Nat.mul_le_mul_right _ (by omega); omega) hsw)
  refine IEnds.setG eN (by simp [Expr.cost]) fun σ2 b1 b2 b3 => ?_
  have hR2 : c.Regs σ2 := hR1.of fun y hy => b2 y (by omega)
  refine IEnds.for (c.IRe μ live a) c.nc 50 ?_
    (fun b σ r hb h20 hI => l2wejREntry_iends ok ha hb h20 hI) ?_
    (fun b σ r _ _ hI => ⟨trivial,by simp only [Expr.val]; exact hI.1.2.2.2.2.2.2.1,trivial⟩)
    (l2we_wle (y := lim.space) (by have := ok.spReq; omega) hsw)
    (by simp only [Expr.cost]; omega)
  · refine ⟨hR2.upd (by omega) _,?_,?_,?_,?_,hl,ho,?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega),b2 21 (by omega)]; exact f21
    · simp only [Function.update_apply]; rw [if_neg (by omega),b2 22 (by omega),a1]
    · simp only [Function.update_apply]; rw [if_neg (by omega),b1]
    · show σ2.mem = _; rw [b3,a3,hm]; rfl
    · intro t ht; exact hw t (by omega)
  · rintro σ3 r3 - ⟨i0,i21,-,-,im,il,io,iw⟩
    refine ⟨i21,i0.upd (by omega) _,?_,il,io,?_⟩
    · show σ3.mem = _; rw [im,e2]
    · intro t ht; exact iw t (by omega)

set_option maxHeartbeats 2000000 in
theorem l2wej_iends {c : L2wejCfg} {μ : ℕ → ℤ} {live : Set ℤ} (ok : c.Ok lim μ live) :
    IEnds lim P d l2wejBody ⟨frame c.vals,μ⟩ live (l2wejTime c.nr c.nc) fun σ' r' =>
      σ'.mem = c.memR μ (c.nr*c.nc) ∧ live ⊆ r' ∧
      ∀ t < c.nr*c.nc, ((c.req+t : ℕ) : ℤ) ∈ r' ∧ ((c.off+t : ℕ) : ℤ) ∈ r' := by
  have hR0 : c.Regs ⟨frame c.vals,μ⟩ := c.regs_frame
  have hR := hR0
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩ := hR
  obtain ⟨hR2,hC2,hO⟩ := l2we_RC
  have nr0 := ok.nr0
  have nc0 := ok.nc0
  have hsw := ok.sw
  have hNN : c.nc ≤ c.nr*c.nc := Nat.le_mul_of_pos_left _ nr0
  have hNR : c.nr ≤ c.nr*c.nc := Nat.le_mul_of_pos_right _ nc0
  have hsp := ok.spOff
  have wsp : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
  have E1 : (c.nr-1)*(20*c.nc+60)+20*c.nc+60 = 20*(c.nr*c.nc)+60*c.nr := by
    have h : c.nr = (c.nr-1)+1 := by omega
    conv_rhs => rw [h]
    ring
  have E2 : c.nr*(58*c.nc+28) = 58*(c.nr*c.nc)+28*c.nr := by ring
  have E3 : (c.nc-1)*50+50 = 50*c.nc := by
    have h : c.nc = (c.nc-1)+1 := by omega
    conv_rhs => rw [h]
    ring
  have hb0 : (c.offV 0 0 : ℤ) = c.ob := by
    simp [L2wejCfg.offV,l2we_spreadA_zero _ _ hR2,l2we_spreadB_zero _ _ hC2]
  unfold l2wejBody l2wejTime
  have w0 : ((0 : ℕ) : ℤ) ≤ lim.word := l2we_wle (by omega) wsp
  have w1 : ((1 : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by omega) wsp
  refine IEnds.storeG (b := c.off) (ESR.var g1) (ESR.var g2) (by omega) (by simp [Expr.cost])
    fun σ1 a1 a2 a3 => ?_
  have hm1 : σ1.mem = c.memO μ 1 := by
    rw [← Nat.zero_add 1,← c.memO_succ,c.memO_zero,Nat.add_zero,Nat.zero_div,Nat.zero_mod,hb0]
    exact l2we_memUpd a2 a3
  refine IEnds.setG (ESR.const w0) (by simp [Expr.cost]) fun σ2 b1 b2 b3 => ?_
  refine IEnds.setG (ESR.const w1) (by simp [Expr.cost]) fun σ3 c1 c2 c3 => ?_
  have hR3 : c.Regs σ3 := hR0.of fun y hy => by rw [c2 y (by omega),b2 y (by omega),a1]
  have e14 : σ3.loc 14 = (((0+1)/l2weCl : ℕ) : ℤ) := by
    rw [c2 14 (by omega),b1,Nat.div_eq_of_lt (by omega)]
  have e15 : σ3.loc 15 = (((0+1)%l2weCl : ℕ) : ℤ) := by
    rw [c1,Nat.mod_eq_of_lt (by omega)]
  have hn1 : ((c.nc-1 : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by omega) wsp
  refine IEnds.seq ((c.nc-1)*50+8) (Q₁ := fun σ r => c.IG μ live (c.nc-1) σ r)
    (IEnds.for (c.IG μ live) (c.nc-1) 40 ?_ (fun j σ r hj h16 hI => l2wejG_iends ok hj h16 hI)
      (fun σ r _ h => h)
      (fun j σ r _ _ hI => ESR.subN (ESR.var hI.1.2.2.2.2.2.2.1) (ESR.const w1) (by omega) (l2we_wle (y := lim.space) (by omega) wsp))
      hn1 (le_of_eq (by simp only [Expr.cost]))) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨hR3.upd (by omega) _,?_,?_,?_,Set.subset_insert _ _,?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact e14
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact e15
    · show σ3.mem = _; rw [c3,b3,hm1]
    · intro t ht; rw [show t = 0 by omega,Nat.add_zero]; exact Set.mem_insert _ _
  rintro σ4 r4 ⟨i0,-,-,im,il,iw⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ c.nc)] at im iw
  refine IEnds.setG (ESR.const w0) (by simp only [Expr.cost]; omega) fun σ5 b1 b2 b3 => ?_
  refine IEnds.setG (ESR.const w1) (by simp only [Expr.cost]; omega) fun σ6 c1 c2 c3 => ?_
  have hR6 : c.Regs σ6 := i0.of fun y hy => by rw [c2 y (by omega),b2 y (by omega)]
  have f14 : σ6.loc 14 = (((0+1)/l2weRw : ℕ) : ℤ) := by
    rw [c2 14 (by omega),b1,Nat.div_eq_of_lt (by omega)]
  have f15 : σ6.loc 15 = (((0+1)%l2weRw : ℕ) : ℤ) := by
    rw [c1,Nat.mod_eq_of_lt (by omega)]
  have hr1 : ((c.nr-1 : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by omega) wsp
  refine IEnds.seq ((c.nr-1)*(20*c.nc+60)+8) (Q₁ := fun σ r => c.IF μ live (c.nr-1) σ r)
    (IEnds.for (c.IF μ live) (c.nr-1) (20*c.nc+50) ?_ (fun j σ r hj h17 hI => l2wejF_iends ok hj h17 hI)
      (fun σ r _ h => h)
      (fun j σ r _ _ hI => ESR.subN (ESR.var hI.1.2.2.2.2.1) (ESR.const w1) (by omega) (l2we_wle (y := lim.space) (by omega) wsp))
      hr1 (le_of_eq (by simp only [Expr.cost]; ring))) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨hR6.upd (by omega) _,?_,?_,?_,il,?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact f14
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact f15
    · show σ6.mem = _; rw [c3,b3,im,Nat.zero_add,Nat.one_mul]
    · intro t ht; exact iw t (by omega)
  rintro σ7 r7 ⟨j0,-,-,jm,jl,jw⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ c.nr)] at jm jw
  refine IEnds.seq (c.nr*(58*c.nc+28)+6) (Q₁ := fun σ r => c.IR μ live c.nr σ r)
    (IEnds.for (c.IR μ live) c.nr (58*c.nc+20) ?_ (fun a σ r ha h21 hI => l2wejRRow_iends ok ha h21 hI)
      (fun σ r _ h => h)
      (fun a σ r _ _ hI => ⟨trivial,by simp only [Expr.val]; exact hI.1.2.2.2.2.1,trivial⟩)
      (l2we_wle (y := lim.space) (by omega) wsp) (le_of_eq (by simp only [Expr.cost]; ring))) ?_
    (by simp only [Expr.cost]; omega)
  · refine ⟨j0.upd (by omega) _,?_,jl,jw,fun t ht => by simp at ht⟩
    show σ7.mem = _; rw [jm,Nat.zero_mul,c.memR_zero]
  rintro σ8 r8 ⟨k0,km,kl,ko,kw⟩
  refine IEnds.l2vsSetL (ESR.const w0) (by simp only [Expr.cost]; omega) fun σ9 d1 d2 d3 => ?_
  exact ⟨by rw [d3,km],kl,fun t ht => ⟨kw t ht,ko t ht⟩⟩

/-- The per-job writer as a procedure. -/
theorem l2wej_imeets {lim : Limits} {P : Program} {d entry : ℕ} (hentry : P[entry]? = some l2wejBody)
    {c : L2wejCfg} {μ : ℕ → ℤ} {live : Set ℤ} (ok : c.Ok lim μ live) :
    IMeets lim P entry d c.vals μ live (l2wejTime c.nr c.nc) fun _ μ' live' =>
      μ' = c.memR μ (c.nr*c.nc) ∧ live ⊆ live' ∧
      ∀ t < c.nr*c.nc, ((c.req+t : ℕ) : ℤ) ∈ live' ∧ ((c.off+t : ℕ) : ℤ) ∈ live' :=
  IMeets.of_body hentry (l2wej_iends ok)

end Rounds

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2wej_imeets

end

/-! ### merged from `FrontierL2_Build_EmitLists` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the stage `L2WEPanels → L2WELists` (skeleton)

## Library (installed at `b`)

`[l2welBody b, l2weGeoBody (b+3), l2wejBody, log2Body, pcClog4Body, pcCeilBody]`

## Code (frame `[0, r, fr]`)

The record at `r` is `[fr₀, pr, bt, lay, B, lt, src, w]`, the plan record at `pr` is
`[_, tab, t, lay, B]`, and the plan rows at `tab+8j` are `[rp, nr, cp, nc, depth, gp, 0, 0]`.

* **Prelude** (`l2welPre`). It sets these registers:
  * `3 pr`, `4 lay`, `5 src`, `6 w`, `7 tab`, `8 t`, `9 stop`, `10 hdr`, `11 lengths`, `12 copies`;
  * `13 n`, `14 nn = n·n`;
  * `15 M = clog₄(s·p)` and `16 W = pcW` (via the library), `17 k = W-M`, `18 runs = 2W+1`;
  * `19 slab = hi-lo` (pass context words 10 and 9).

  It writes the period prefix table `pre[0 … copies]` at `fr` (`pre[c+1] = pre[c]+lengths[c]`),
  then sets `21 S = pre[copies]` and `22 width = 2·slab·S`.
* **Count pass**: `23 Σ = Σ_j nr_j·nc_j`.
* **Layout**:
  * `26 G = fr+copies+1` (4 geo words), `27 src'' = G+4`, `28 cur = src''+4t`;
  * `29 base = 128+2Σ+width`, `30 P0 = base+11t+k·width`, `31 acc = 0`.
* **Walk** (`l2welRound`, `i < t`, `j = t-1-i`). For each job:
  1. Load the plan row, then `cnt = nr·nc`.
  2. Call `geo [w, depth, G]`.
  3. Compute `st = P0+acc+cnt+6+bits` and `ob = st+rel`.
  4. Call `job [cur, cur+cnt, ob, rp, nr, cp, nc, run, side, nn, runs, S, lengths, fr]`.
  5. Write `src''[j] = [src[j].0, src[j].1, cur, cur+cnt]`.
  6. Update `acc += cnt+6+bits+span` and `cur += 2cnt`.
* **Record** at `r' = cur`: `[r'+8, pr, bt, lay, B, lt, src'', w]`, then return `r'`.

## Parts

* `l2welPre_iends`: the prelude, count pass and layout (registers and the prefix table).
* `L2welInv` / `l2welRound_iends`: the walk invariant and one round (**walk**).
* `l2welRec_iends`: the record.
* `frontierL2WE_lists_done`: the stage glue — time, cells, words, the `l2weReq`/`l2weOff`
  identities (`l2we_target_eq`, `l2we_idx_eq`, `c₁ < copies`), and the allocation facts
  (**glue**).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Code -/

def l2welPre (b : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 3)) ;; .set 5 (M (v 1 +' k 6)) ;;
  .set 6 (M (v 1 +' k 7)) ;; .set 7 (M (v 3 +' k 1)) ;; .set 8 (M (v 3 +' k 2)) ;;
  .set 9 (M (v 4 +' k 10)) ;; .set 10 (M (v 4 +' k 1)) ;; .set 11 (M (v 4 +' k 9)) ;;
  .set 12 (M (v 10 +' k 1)) ;; .set 13 (M (v 9)) ;; .set 14 (v 13 *' v 13) ;;
  .call (b+4) [M (v 9 +' k 5),M (v 9 +' k 6)] 15 ;;
  .call (b+5) [v 15] 16 ;;
  .set 17 (v 16 -' v 15) ;;
  .set 18 (k 2 *' v 16 +' k 1) ;;
  .set 19 (M (v 9 +' k 10) -' M (v 9 +' k 9)) ;;
  .store (v 2) (k 0) ;;
  Stmt.for 20 (v 12) (.store (v 2 +' v 20 +' k 1) (M (v 2 +' v 20) +' M (v 11 +' v 20))) ;;
  .set 21 (M (v 2 +' v 12)) ;;
  .set 22 (k 2 *' v 19 *' v 21) ;;
  .set 23 (k 0) ;;
  Stmt.for 24 (v 8) (.set 25 (v 7 +' k 8 *' v 24) ;;
    .set 23 (v 23 +' M (v 25 +' k 1) *' M (v 25 +' k 3))) ;;
  .set 26 (v 2 +' v 12 +' k 1) ;;
  .set 27 (v 26 +' k 4) ;;
  .set 28 (v 27 +' k 4 *' v 8) ;;
  .set 29 (k 128 +' k 2 *' v 23 +' v 22) ;;
  .set 30 (v 29 +' k 11 *' v 8 +' v 17 *' v 22) ;;
  .set 31 (k 0)

def l2welRound (b : ℕ) : Stmt :=
  .set 33 (v 8 -' k 1 -' v 32) ;;
  .set 25 (v 7 +' k 8 *' v 33) ;;
  .set 34 (M (v 25)) ;; .set 35 (M (v 25 +' k 1)) ;; .set 36 (M (v 25 +' k 2)) ;;
  .set 37 (M (v 25 +' k 3)) ;; .set 38 (M (v 25 +' k 4)) ;; .set 39 (M (v 25 +' k 5)) ;;
  .set 40 (v 35 *' v 37) ;;
  .call (b+1) [v 6,v 38,v 26] 41 ;;
  .set 42 (v 30 +' v 31 +' v 40 +' k 6 +' M (v 26 +' k 1)) ;;
  .set 43 (v 42 +' M (v 26 +' k 2)) ;;
  .call (b+2) [v 28,v 28 +' v 40,v 43,v 34,v 35,v 36,v 37,M (v 39 +' k 4),M (v 39 +' k 5),
    v 14,v 18,v 21,v 11,v 2] 41 ;;
  .set 44 (v 27 +' k 4 *' v 33) ;;
  .set 45 (v 5 +' k 4 *' v 33) ;;
  .store (v 44) (M (v 45)) ;;
  .store (v 44 +' k 1) (M (v 45 +' k 1)) ;;
  .store (v 44 +' k 2) (v 28) ;;
  .store (v 44 +' k 3) (v 28 +' v 40) ;;
  .set 31 (v 31 +' v 40 +' k 6 +' M (v 26 +' k 1) +' M (v 26)) ;;
  .set 28 (v 28 +' k 2 *' v 40)

def l2welRec : Stmt :=
  .store (v 28) (v 28 +' k 8) ;; .store (v 28 +' k 1) (v 3) ;; .store (v 28 +' k 2) (M (v 1 +' k 2)) ;;
  .store (v 28 +' k 3) (v 4) ;; .store (v 28 +' k 4) (M (v 1 +' k 4)) ;;
  .store (v 28 +' k 5) (M (v 1 +' k 5)) ;; .store (v 28 +' k 6) (v 27) ;; .store (v 28 +' k 7) (v 6) ;;
  .set 0 (v 28)

def l2welBody (b : ℕ) : Stmt :=
  l2welPre b ;; Stmt.for 32 (v 8) (l2welRound b) ;; l2welRec

def l2welLib (b : ℕ) : Program :=
  [l2welBody b,l2weGeoBody (b+3),l2wejBody,log2Body,pcClog4Body,pcCeilBody]

/-! ## The configuration of a run -/

/-- The scalars of a run (`D` the plan, `w` the word width). -/
structure L2welCfg (M k : ℕ) where
  r : ℕ
  fr : ℕ
  pr : ℕ
  lay : ℕ
  src : ℕ
  w : ℕ
  tab : ℕ
  stop : ℕ
  hdr : ℕ
  lengths : ℕ
  copies : ℕ
  n : ℕ
  runs : ℕ
  slab : ℕ
  S : ℕ
  D : List (L2WJob M k)

namespace L2welCfg

variable {M k : ℕ} (c : L2welCfg M k)

def t : ℕ := c.D.length
def width : ℕ := 2*c.slab*c.S
def sigma : ℕ := (c.D.map l2weCnt).sum
def G : ℕ := c.fr+c.copies+1
def src2 : ℕ := c.G+4
def L : ℕ := c.src2+4*c.t
def base : ℕ := 128+2*c.sigma+c.width
def P0 : ℕ := c.base+11*c.t+k*c.width

/-- The fresh lists of job `j` (jobs are walked from the last one). -/
def reqPtr (j : ℕ) : ℕ := c.L+2*((c.D.drop (j+1)).map l2weCnt).sum
def offPtr (j : ℕ) : ℕ := c.reqPtr j+((c.D.map l2weCnt).getD j 0)

/-- The registers `3 … 31` after the prelude (`acc = 0`, `cur = L`). -/
def Regs (σ : State) : Prop :=
  σ.loc 1 = c.r ∧ σ.loc 2 = c.fr ∧ σ.loc 3 = c.pr ∧ σ.loc 4 = c.lay ∧ σ.loc 5 = c.src ∧
  σ.loc 6 = c.w ∧ σ.loc 7 = c.tab ∧ σ.loc 8 = c.t ∧ σ.loc 11 = c.lengths ∧
  σ.loc 14 = (c.n*c.n : ℕ) ∧ σ.loc 17 = k ∧ σ.loc 18 = c.runs ∧ σ.loc 21 = c.S ∧
  σ.loc 22 = c.width ∧ σ.loc 26 = c.G ∧ σ.loc 27 = c.src2 ∧ σ.loc 29 = c.base ∧ σ.loc 30 = c.P0

end L2welCfg

/-! ## The walk -/

/-- (walk) The invariant before round `i`: jobs `t-i … t-1` are done. `μ0, live0` are the
memory and live set after the prelude (prefix table written). -/
def L2welInv {M k : ℕ} (c : L2welCfg M k) (w : ℕ) (μ0 : ℕ → ℤ) (live0 : Set ℤ)
    (off : ℕ → ℕ → ℤ) (req : ℕ → ℕ → ℤ) (i : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  c.Regs σ ∧
  σ.loc 28 = (c.L+2*((c.D.drop (c.t-i)).map l2weCnt).sum : ℕ) ∧
  σ.loc 31 = (((c.D.drop (c.t-i)).map (l2weBlk w)).sum : ℕ) ∧
  live0 ⊆ r ∧
  (∀ z, z < c.G ∨ c.L+2*((c.D.drop (c.t-i)).map l2weCnt).sum ≤ z →
    (z < c.src2 ∨ c.L ≤ z) → σ.mem z = μ0 z) ∧
  ∀ j, c.t-i ≤ j → ∀ hj : j < c.t,
    Seg σ.mem (c.src2+4*j) [μ0 (c.src+4*j),μ0 (c.src+4*j+1),(c.reqPtr j : ℤ),(c.offPtr j : ℤ)] ∧
    oracleLightDenseSpan r (c.src2+4*j) 4 ∧
    oracleLightDenseSpan r (c.reqPtr j) (l2weCnt c.D[j]) ∧
    oracleLightDenseSpan r (c.offPtr j) (l2weCnt c.D[j]) ∧
    ∀ e < l2weCnt c.D[j], σ.mem (c.reqPtr j+e) = req j e ∧ σ.mem (c.offPtr j+e) = off j e

/- (walk, to state and prove) `l2welRound_iends`: one round of the walk, under the facts of the plan and the prefix table at `μ0`
(stated by the walk agent: plan rows, groups and `src` rows live and below `fr`; the prefix
table `pre[c] = Σ_{i<c} lengths[i]` at `fr`; the word bounds; the bits `w-2-log₂ div ≥ 0`).
The values are `req j e = l2wej`'s request of entry `e` of job `j` and `off j e =
ob_j+spreadA (e/nc)+spreadB (e%nc)` with `ob_j = l2weSt w width D j D[j]+l2weRel depth`. -/

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitListsGeo` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the geometry procedure as an initialized call

`l2weGeo_imeets`: `l2weGeo_meets` with the live set: the four output cells `out … out+3` are live
afterwards. The run is split into the prefix (through the `log₂` call, which reads no heap and does not
write register 2) and the four stores.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Right-nested sequences of a list of statements. -/
def l2wsq : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: t :: l => s ;; l2wsq (t :: l)

theorem l2wsq_split {lim : Limits} {P : Program} {d : ℕ} :
    ∀ (l1 l2 : List Stmt) {σ σ' : State} {t : ℕ}, l1 ≠ [] → l2 ≠ [] →
      Exec lim P d (l2wsq (l1 ++ l2)) σ σ' t →
      ∃ σm t1 t2, t = t1+t2 ∧ Exec lim P d (l2wsq l1) σ σm t1 ∧ Exec lim P d (l2wsq l2) σm σ' t2 := by
  intro l1
  induction l1 with
  | nil => intro l2 σ σ' t h; exact absurd rfl h
  | cons s l1 ih =>
    intro l2 σ σ' t _ hl2 he
    cases l1 with
    | nil =>
      obtain ⟨u, l2', rfl⟩ := List.exists_cons_of_ne_nil hl2
      have he' : Exec lim P d (s ;; l2wsq (u :: l2')) σ σ' t := he
      cases he' with
      | seq h1 h2 => exact ⟨_, _, _, rfl, h1, h2⟩
    | cons u l1' =>
      have he' : Exec lim P d (s ;; l2wsq (u :: (l1' ++ l2))) σ σ' t := by
        simpa [l2wsq] using he
      cases he' with
      | seq h1 h2 =>
        obtain ⟨σm, t1, t2, g0, g1, g2⟩ := ih l2 (σ := _) (σ' := σ') (t := _) (List.cons_ne_nil u l1') hl2
          (by simpa using h2)
        subst g0
        exact ⟨σm, _, t2, by ring, Exec.seq h1 g1, g2⟩



theorem l2wsq_join {lim : Limits} {P : Program} {d : ℕ} :
    ∀ (l1 l2 : List Stmt) {σ σm σ' : State} {t1 t2 : ℕ} {r r1 r2 : Set ℤ}, l1 ≠ [] → l2 ≠ [] →
      OracleNativeInitializedExec lim P d (l2wsq l1) σ σm t1 r r1 →
      OracleNativeInitializedExec lim P d (l2wsq l2) σm σ' t2 r1 r2 →
      OracleNativeInitializedExec lim P d (l2wsq (l1 ++ l2)) σ σ' (t1+t2) r r2 := by
  intro l1
  induction l1 with
  | nil => intro l2 σ σm σ' t1 t2 r r1 r2 h; exact absurd rfl h
  | cons s l1 ih =>
    intro l2 σ σm σ' t1 t2 r r1 r2 _ hl2 i1 i2
    cases l1 with
    | nil =>
      obtain ⟨u, l2', rfl⟩ := List.exists_cons_of_ne_nil hl2
      exact OracleNativeInitializedExec.seq (s₂ := l2wsq (u :: l2')) i1 i2
    | cons u l1' =>
      have i1' : OracleNativeInitializedExec lim P d (s ;; l2wsq (u :: l1')) σ σm t1 r r1 := i1
      cases i1' with
      | seq g1 g2 =>
        have := ih l2 (List.cons_ne_nil u l1') hl2 g2 i2
        have e : l2wsq ((s :: u :: l1') ++ l2) = (s ;; l2wsq (u :: (l1' ++ l2))) := by
          simp [l2wsq]
        rw [e]
        have := OracleNativeInitializedExec.seq g1 (by simpa using this)
        simpa [Nat.add_assoc] using this

/-- Registers that a statement never assigns. -/
def l2wNoSet (x : ℕ) : Stmt → Bool
  | .skip => true
  | .set y _ => y != x
  | .store _ _ => true
  | .seq a b => l2wNoSet x a && l2wNoSet x b
  | .ite _ a b => l2wNoSet x a && l2wNoSet x b
  | .while _ a => l2wNoSet x a
  | .call _ _ y => y != x

theorem l2w_exec_noSet {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {x : ℕ}
    (he : Exec lim P d s σ σ' t) (h : l2wNoSet x s = true) : σ'.loc x = σ.loc x := by
  induction he with
  | skip => rfl
  | set hs =>
    simp only [l2wNoSet, bne_iff_ne, ne_eq] at h
    simp [Function.update_apply, Ne.symm h]
  | store => rfl
  | seq _ _ ih1 ih2 =>
    simp only [l2wNoSet, Bool.and_eq_true] at h
    rw [ih2 h.2, ih1 h.1]
  | iteTrue _ _ _ ih => simp only [l2wNoSet, Bool.and_eq_true] at h; exact ih h.1
  | iteFalse _ _ _ ih => simp only [l2wNoSet, Bool.and_eq_true] at h; exact ih h.2
  | whileFalse => rfl
  | whileTrue _ _ _ _ ih1 ih2 =>
    simp only [l2wNoSet] at h
    rw [ih2 h, ih1 h]
  | call _ _ _ _ _ =>
    simp only [l2wNoSet, bne_iff_ne, ne_eq] at h
    simp [Function.update_apply, Ne.symm h]

def l2weGeoL1 (pLog : ℕ) : List Stmt :=
  [.set 3 (k 1), .set 4 (k 1), .set 5 (k 1), .set 6 (k 1), .set 7 (k 1), .set 8 (k 1), .set 9 (k 1),
   .set 10 (k 1), .set 11 (k 1), .set 12 (k 1), .set 13 (k 1), .set 14 (k 0),
   Stmt.for 15 (v 1) l2weGeoRound,
   .set 16 (k l2weC0 +' v 4 +' v 5 +' v 7 +' v 8 +' v 3),
   .set 17 (v 16 +' v 9 +' k 15 *' v 1 +' k l2weC1 +' k l2weG1 *' v 10 +'
    k l2weG2 *' v 11 +' k l2weG3 *' v 12),
   .call pLog [v 13] 18]

def l2weGeoL2 : List Stmt :=
  [.store (v 2) (v 17), .store (v 2 +' k 1) (v 0 -' k 2 -' v 18),
   .store (v 2 +' k 2) (v 16 +' v 14), .store (v 2 +' k 3) (v 13), .set 0 (k 0)]

theorem l2weGeoBody_eq (pLog : ℕ) : l2weGeoBody pLog = l2wsq (l2weGeoL1 pLog ++ l2weGeoL2) := rfl


theorem l2weGeoL1_noHeap (pLog : ℕ) :
    oracleNativeNoHeapReads (fun q => q == pLog) (l2wsq (l2weGeoL1 pLog)) = true := by
  simp [l2weGeoL1, l2wsq, oracleNativeNoHeapReads, oracleNativeRegisterExpr, l2weGeoRound,
    oracleNativeRegisterCond, Stmt.for]

theorem l2weGeoL1_noSet (pLog : ℕ) : l2wNoSet 2 (l2wsq (l2weGeoL1 pLog)) = true := by
  simp [l2weGeoL1, l2wsq, l2wNoSet, l2weGeoRound, Stmt.for]

theorem l2weGeo_live {lim : Limits} {P : Program} {d pLog t : ℕ} {σ0 out : State} {r : Set ℤ}
    (hLog : P[pLog]? = some log2Body)
    (he : Exec lim P d (l2weGeoBody pLog) σ0 out t) :
    ∃ r', OracleNativeInitializedExec lim P d (l2weGeoBody pLog) σ0 out t r r' ∧ r ⊆ r' ∧
      ∀ i : ℕ, i < 4 → σ0.loc 2+(i:ℤ) ∈ r' := by
  rw [l2weGeoBody_eq] at he ⊢
  obtain ⟨σm, t1, t2, rfl, e1, e2⟩ := l2wsq_split (l2weGeoL1 pLog) l2weGeoL2 (by simp [l2weGeoL1])
    (by simp [l2weGeoL2]) he
  have h2m : σm.loc 2 = σ0.loc 2 := l2w_exec_noSet e1 (l2weGeoL1_noSet pLog)
  obtain ⟨r1, I1⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun q => q == pLog) e1
    (by
      intro p body hp hb
      have : p = pLog := by simpa using hp
      subst this
      rw [hLog, Option.some.injEq] at hb
      subst hb
      rfl) (l2weGeoL1_noHeap pLog) r
  have e2' : Exec lim P d (.store (v 2) (v 17) ;; .store (v 2 +' k 1) (v 0 -' k 2 -' v 18) ;;
      .store (v 2 +' k 2) (v 16 +' v 14) ;; .store (v 2 +' k 3) (v 13) ;; .set 0 (k 0)) σm out t2 := e2
  cases e2' with
  | seq a1 b1 =>
  cases a1 with
  | store ha1 he1 hA1 =>
  cases b1 with
  | seq a2 b2 =>
  cases a2 with
  | store ha2 he2 hA2 =>
  cases b2 with
  | seq a3 b3 =>
  cases a3 with
  | store ha3 he3 hA3 =>
  cases b3 with
  | seq a4 b4 =>
  cases a4 with
  | store ha4 he4 hA4 =>
  cases b4 with
  | set hs0 =>
  have rg : ∀ e : Expr, oracleNativeRegisterExpr e = true → ∀ (σ : State) (r : Set ℤ),
      OracleNativeExpressionReads σ r e := fun e h σ r => oracleNativeRegisterExpr_reads h σ r
  have tailI : OracleNativeInitializedExec lim P d (l2wsq l2weGeoL2) σm _ _ r1 _ :=
    OracleNativeInitializedExec.seq (.store ha1 he1 hA1 (rg _ rfl _ _) (rg _ rfl _ _))
      (.seq (.store ha2 he2 hA2 (rg _ rfl _ _) (rg _ rfl _ _))
      (.seq (.store ha3 he3 hA3 (rg _ rfl _ _) (rg _ rfl _ _))
      (.seq (.store ha4 he4 hA4 (rg _ rfl _ _) (rg _ rfl _ _)) (.set hs0 (rg _ rfl _ _)))))
  refine ⟨_, l2wsq_join (l2weGeoL1 pLog) l2weGeoL2 (by simp [l2weGeoL1]) (by simp [l2weGeoL2]) I1
    tailI, ?_, ?_⟩
  · refine I1.keeps.trans ?_
    intro z hz
    simp only [Set.mem_insert_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr hz)))
  · intro i hi
    have hv : ∀ j : ℕ, (v 2 +' k j).val σm = σ0.loc 2 + j := by
      intro j; simp [Expr.val, Op.eval, h2m]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [Expr.val, Op.eval, h2m]


theorem l2weGeo_imeets {lim : Limits} {P : Program} {d entry pLog w n out : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hentry : P[entry]? = some (l2weGeoBody pLog)) (hLog : P[pLog]? = some log2Body)
    (hW : ((w+2*l2weDiv n+2*l2weSpan n+4 : ℕ) : ℤ) ≤ lim.word)
    (hDst : out+4 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    IMeets lim P entry d [(w : ℤ),(n : ℤ),(out : ℤ)] μ r (l2weGeoTime n) fun _ μ' r' =>
      (μ' out = (l2weSpan n : ℤ) ∧ μ' (out+1) = (w : ℤ)-2-(Nat.log 2 (l2weDiv n) : ℕ) ∧
      μ' (out+2) = (l2weRel n : ℤ) ∧ μ' (out+3) = (l2weDiv n : ℤ) ∧ SameOutside μ μ' out 4) ∧
      (r ⊆ r' ∧ ∀ i : ℕ, i < 4 → ((out+i : ℕ) : ℤ) ∈ r') := by
  refine IMeets.of_meets (Rl := fun _ r' => r ⊆ r' ∧ ∀ i : ℕ, i < 4 → ((out+i : ℕ) : ℤ) ∈ r')
    (l2weGeo_meets hentry hLog hW hDst hsw hd) ?_
  intro body o t hb he
  rw [hentry, Option.some.injEq] at hb
  subst hb
  obtain ⟨r', hI, hr, hl⟩ := l2weGeo_live hLog he
  refine ⟨r', hI, hr, fun i hi => ?_⟩
  have := hl i hi
  simpa [frame] using this

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2weGeo_imeets

end

/-! ### merged from `FrontierL2_Build_EmitListsPreLoops` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the two loops of the prelude

* `l2welPfx_iends`: the prefix table `pre[c+1] = pre[c]+lengths[c]` at `fr`;
* `l2welCnt_iends`: the count pass `Σ_j nr_j·nc_j`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section Loops

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem l2welPfx_iends {σ : State} {r : Set ℤ} {act : ℕ → ℕ} {fr lengths copies : ℕ}
    (h2 : σ.loc 2 = fr) (h11 : σ.loc 11 = lengths) (h12 : σ.loc 12 = copies)
    (m0 : σ.mem fr = 0) (l0 : (fr : ℤ) ∈ r)
    (hlen : ∀ i < copies, σ.mem (lengths+i) = act i)
    (llen : ∀ i < copies, ((lengths+i : ℕ) : ℤ) ∈ r) (hlt : lengths+copies ≤ fr)
    (hsp : fr+copies+1 ≤ lim.space) (hS : ∑ i ∈ Finset.range copies, act i ≤ lim.space) (hA : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 20 (v 12)
        (.store (v 2 +' v 20 +' k 1) (M (v 2 +' v 20) +' M (v 11 +' v 20)))) σ r (50*copies+20)
      fun σ' r' => (∀ y, y ≠ 20 → σ'.loc y = σ.loc y) ∧
        (∀ i ≤ copies, σ'.mem (fr+i) = ((∑ j ∈ Finset.range i, act j : ℕ) : ℤ)) ∧
        (∀ z, (z < fr ∨ fr+copies+1 ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
        ∀ i ≤ copies, ((fr+i : ℕ) : ℤ) ∈ r' := by
  have hcw : (copies : ℤ) ≤ lim.word := hA _ (by omega)
  refine IEnds.for (fun j σ' r' => (∀ y, y ≠ 20 → σ'.loc y = σ.loc y) ∧
      (∀ i ≤ j, σ'.mem (fr+i) = ((∑ t ∈ Finset.range i, act t : ℕ) : ℤ)) ∧
      (∀ z, (z < fr ∨ fr+j+1 ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
      ∀ i ≤ j, ((fr+i : ℕ) : ℤ) ∈ r') copies 40 ?_ ?_ ?_ ?_ hcw (by simp only [Expr.cost]; omega)
  · refine ⟨fun y hy => by simp [Function.update_apply, hy], fun i hi => ?_, fun z hz => ?_, le_rfl, fun i hi => ?_⟩
    · obtain rfl : i = 0 := by omega
      simpa using m0
    · rfl
    · obtain rfl : i = 0 := by omega
      simpa using l0
  · rintro j σ1 r1 hj h20 ⟨i1, i2, i3, i4, i5⟩
    have g2 : σ1.loc 2 = fr := by rw [i1 2 (by omega)]; exact h2
    have g11 : σ1.loc 11 = lengths := by rw [i1 11 (by omega)]; exact h11
    have e0 : σ1.mem (fr+j) = ((∑ t ∈ Finset.range j, act t : ℕ) : ℤ) := i2 j le_rfl
    have e1 : σ1.mem (lengths+j) = act j := by
      rw [i3 _ (Or.inl (by omega))]; exact hlen j hj
    have hfa : ESR lim σ1 r1 (v 2 +' v 20 +' k 1) ((fr+j+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.addN (ESR.var g2) (ESR.var h20) (hA _ (by omega))) (ESR.const (hA _ (by omega)))
        (hA _ (by omega))
    have hfj : ESR lim σ1 r1 (v 2 +' v 20) ((fr+j : ℕ) : ℤ) :=
      ESR.addN (ESR.var g2) (ESR.var h20) (hA _ (by omega))
    have hlj : ESR lim σ1 r1 (v 11 +' v 20) ((lengths+j : ℕ) : ℤ) :=
      ESR.addN (ESR.var g11) (ESR.var h20) (hA _ (by omega))
    have hsj : ∑ t ∈ Finset.range j, act t + act j ≤ lim.space := by
      rw [← Finset.sum_range_succ]
      exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))) hS
    have hv : ESR lim σ1 r1 (M (v 2 +' v 20) +' M (v 11 +' v 20))
        ((∑ t ∈ Finset.range j, act t + act j : ℕ) : ℤ) :=
      ESR.addN (ESR.load hfj (by omega) e0 (i5 j le_rfl))
        (ESR.load hlj (by omega) e1 (i4 (llen j hj))) (hA _ (by omega))
    refine IEnds.l2vsStoreL (b := fr+j+1) hfa hv (by omega) (by simp only [Expr.cost]; omega)
      fun σ2 s1 s2 s3 => ?_
    refine ⟨by rw [s1]; exact h20, fun y hy => by simp [Function.update_apply, hy, s1, i1 y], ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hij : i = j+1
      · subst hij; show σ2.mem (fr+j+1) = _; rw [s2, Finset.sum_range_succ]
      · show σ2.mem (fr+i) = _; rw [s3 _ (by omega)]; exact i2 i (by omega)
    · intro z hz
      show σ2.mem z = _; rw [s3 z (by omega)]; exact i3 z (by omega)
    · exact i4.trans (Set.subset_insert _ _)
    · intro i hi
      by_cases hij : i = j+1
      · subst hij; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (i5 i (by omega))
  · rintro σ1 r1 - hI
    exact hI
  · rintro j σ1 r1 hj - ⟨i1, -⟩
    have : σ1.loc 12 = copies := by rw [i1 12 (by omega)]; exact h12
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩

set_option maxHeartbeats 4000000 in
theorem l2welCnt_iends {σ : State} {r : Set ℤ} {nr nc : ℕ → ℕ} {tab t : ℕ}
    (h7 : σ.loc 7 = tab) (h8 : σ.loc 8 = t) (h23 : σ.loc 23 = 0)
    (hrow : ∀ j < t, σ.mem (tab+8*j+1) = nr j ∧ σ.mem (tab+8*j+3) = nc j)
    (lrow : ∀ j < t, ((tab+8*j+1 : ℕ) : ℤ) ∈ r ∧ ((tab+8*j+3 : ℕ) : ℤ) ∈ r)
    (hsp : tab+8*t+4 ≤ lim.space) (hS : ∑ j ∈ Finset.range t, nr j*nc j ≤ lim.space)
    (hA : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 24 (v 8) (.set 25 (v 7 +' k 8 *' v 24) ;;
        .set 23 (v 23 +' M (v 25 +' k 1) *' M (v 25 +' k 3)))) σ r (50*t+20)
      fun σ' r' => σ'.loc 23 = ((∑ j ∈ Finset.range t, nr j*nc j : ℕ) : ℤ) ∧
        (∀ y, y ≠ 23 → y ≠ 24 → y ≠ 25 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have htw : (t : ℤ) ≤ lim.word := hA _ (by omega)
  refine IEnds.for (fun j σ' r' => σ'.loc 23 = ((∑ q ∈ Finset.range j, nr q*nc q : ℕ) : ℤ) ∧
      (∀ y, y ≠ 23 → y ≠ 24 → y ≠ 25 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) t 40
    ?_ ?_ ?_ ?_ htw (by simp only [Expr.cost]; omega)
  · refine ⟨by simpa using h23, fun y h1 h2 h3 => by simp [Function.update_apply, h2], rfl, rfl⟩
  · rintro j σ1 r1 hj h24 ⟨i1, i2, i3, i4⟩
    subst i4
    have g7 : σ1.loc 7 = tab := by rw [i2 7 (by omega) (by omega) (by omega)]; exact h7
    have hsj : ∑ q ∈ Finset.range j, nr q*nc q + nr j*nc j ≤ lim.space := by
      rw [← Finset.sum_range_succ]
      exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))) hS
    have hnn : j*8 ≤ 8*t := by omega
    have e25 : ESR lim σ1 r1 (v 7 +' k 8 *' v 24) ((tab+8*j : ℕ) : ℤ) :=
      ESR.addN (ESR.var g7) (ESR.mulN (ESR.const (hA _ (by omega))) (ESR.var h24) (hA _ (by omega)))
        (hA _ (by omega))
    refine IEnds.setG e25 (by simp only [Expr.cost]; omega) fun σ2 a2 o2 n2 => ?_
    have g25 : σ2.loc 25 = ((tab+8*j : ℕ) : ℤ) := a2
    have g23 : σ2.loc 23 = ((∑ q ∈ Finset.range j, nr q*nc q : ℕ) : ℤ) := by
      rw [o2 23 (by omega)]; exact i1
    obtain ⟨m1, m3⟩ := hrow j hj
    obtain ⟨l1, l3⟩ := lrow j hj
    have e1 : ESR lim σ2 r1 (v 25 +' k 1) ((tab+8*j+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.var g25) (ESR.const (hA _ (by omega))) (hA _ (by omega))
    have e3 : ESR lim σ2 r1 (v 25 +' k 3) ((tab+8*j+3 : ℕ) : ℤ) :=
      ESR.addN (ESR.var g25) (ESR.const (hA _ (by omega))) (hA _ (by omega))
    have ev : ESR lim σ2 r1 (v 23 +' M (v 25 +' k 1) *' M (v 25 +' k 3))
        ((∑ q ∈ Finset.range j, nr q*nc q + nr j*nc j : ℕ) : ℤ) :=
      ESR.addN (ESR.var g23) (ESR.mulN (ESR.load e1 (by omega) (by rw [n2, i3]; exact m1) l1)
        (ESR.load e3 (by omega) (by rw [n2, i3]; exact m3) l3) (hA _ (by omega))) (hA _ (by omega))
    refine IEnds.l2vsSetL ev (by simp only [Expr.cost]; omega) fun σ3 a3 o3 n3 => ?_
    have k24 : σ3.loc 24 = j := by rw [o3 24 (by omega), o2 24 (by omega)]; exact h24
    refine ⟨k24, ?_, fun y h1 h2 h3 => ?_, ?_, rfl⟩
    · simp only [Function.update_apply, if_neg (show (23 : ℕ) ≠ 24 by omega)]
      rw [a3, Finset.sum_range_succ]
    · simp only [Function.update_apply, if_neg h2]
      rw [o3 y h1, o2 y h3]; exact i2 y h1 h2 h3
    · show σ3.mem = σ.mem
      rw [n3, n2, i3]
  · rintro σ1 r1 - ⟨i1, i2, i3, i4⟩
    exact ⟨i1, i2, i3, i4⟩
  · rintro j σ1 r1 hj - ⟨i1, i2, i3, i4⟩
    have : σ1.loc 8 = t := by rw [i2 8 (by omega) (by omega) (by omega)]; exact h8
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
end Loops

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitListsPre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the prelude

`l2welPre_iends`: from the frame `[0, r, fr]`, the prelude sets the registers `3 … 31`
(`L2welCfg.Regs`, `cur = L`, `acc = 0`) and writes the prefix table `pre[0 … copies]` at `fr`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Rows and columns of the plan rows, as functions of the job index. -/
def l2welNr {Mm k : ℕ} (D : List (L2WJob Mm k)) (j : ℕ) : ℕ := (D.map fun J => J.rows.length).getD j 0
def l2welNc {Mm k : ℕ} (D : List (L2WJob Mm k)) (j : ℕ) : ℕ := (D.map fun J => J.cols.length).getD j 0

theorem l2wel_sum_cnt {Mm k : ℕ} (D : List (L2WJob Mm k)) :
    ∑ j ∈ Finset.range D.length, l2welNr D j*l2welNc D j = (D.map l2weCnt).sum := by
  induction D with
  | nil => simp
  | cons J D ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih]
    simp only [l2welNr, l2welNc, List.map_cons, List.getD_cons_succ, List.getD_cons_zero, l2weCnt]
    ring

/-- The facts the prelude reads. -/
structure L2welIn (lim : Limits) {Mm k : ℕ} (c : L2welCfg Mm k) (σ : State) (r : Set ℤ) (act : ℕ → ℕ)
    (s p lo K : ℕ) : Prop where
  h1 : σ.loc 1 = c.r
  h2 : σ.loc 2 = c.fr
  m1 : σ.mem (c.r+1) = c.pr
  m3 : σ.mem (c.r+3) = c.lay
  m6 : σ.mem (c.r+6) = c.src
  m7 : σ.mem (c.r+7) = c.w
  mt1 : σ.mem (c.pr+1) = c.tab
  mt2 : σ.mem (c.pr+2) = c.t
  ml1 : σ.mem (c.lay+1) = c.hdr
  ml9 : σ.mem (c.lay+9) = c.lengths
  ml10 : σ.mem (c.lay+10) = c.stop
  mh1 : σ.mem (c.hdr+1) = c.copies
  ms0 : σ.mem c.stop = c.n
  ms5 : σ.mem (c.stop+5) = s
  ms6 : σ.mem (c.stop+6) = p
  ms9 : σ.mem (c.stop+9) = lo
  ms10 : σ.mem (c.stop+10) = ((lo+c.slab : ℕ) : ℤ)
  hlen : ∀ i < c.copies, σ.mem (c.lengths+i) = act i
  hrow : ∀ j < c.t, σ.mem (c.tab+8*j+1) = l2welNr c.D j ∧ σ.mem (c.tab+8*j+3) = l2welNc c.D j
  lr1 : ((c.r+1 : ℕ) : ℤ) ∈ r
  lr3 : ((c.r+3 : ℕ) : ℤ) ∈ r
  lr6 : ((c.r+6 : ℕ) : ℤ) ∈ r
  lr7 : ((c.r+7 : ℕ) : ℤ) ∈ r
  lpr1 : ((c.pr+1 : ℕ) : ℤ) ∈ r
  lpr2 : ((c.pr+2 : ℕ) : ℤ) ∈ r
  ll1 : ((c.lay+1 : ℕ) : ℤ) ∈ r
  ll9 : ((c.lay+9 : ℕ) : ℤ) ∈ r
  ll10 : ((c.lay+10 : ℕ) : ℤ) ∈ r
  lh1 : ((c.hdr+1 : ℕ) : ℤ) ∈ r
  ls0 : (c.stop : ℤ) ∈ r
  ls5 : ((c.stop+5 : ℕ) : ℤ) ∈ r
  ls6 : ((c.stop+6 : ℕ) : ℤ) ∈ r
  ls9 : ((c.stop+9 : ℕ) : ℤ) ∈ r
  ls10 : ((c.stop+10 : ℕ) : ℤ) ∈ r
  llen : ∀ i < c.copies, ((c.lengths+i : ℕ) : ℤ) ∈ r
  lrow : ∀ j < c.t, ((c.tab+8*j+1 : ℕ) : ℤ) ∈ r ∧ ((c.tab+8*j+3 : ℕ) : ℤ) ∈ r
  hr8 : c.r+8 ≤ c.fr
  hpr : c.pr+3 ≤ c.fr
  hlay : c.lay+11 ≤ c.fr
  hhdr : c.hdr+2 ≤ c.fr
  hstop : c.stop+11 ≤ c.fr
  hlt : c.lengths+c.copies ≤ c.fr
  htab : c.tab+8*c.t ≤ c.fr
  hS : c.S = ∑ i ∈ Finset.range c.copies, act i
  hM : Mm = Nat.clog 4 (s*p)
  hM4 : 4^Mm ≤ 2*c.n
  hK : ∀ j, j < K ↔ 1000*j < 10107*Mm
  hMK : Mm ≤ K
  hk : k = K-Mm
  hruns : c.runs = 2*K+1
  hsp : c.P0+c.L+c.n*c.n+2*c.n+c.runs+10107*Mm+1000*K+20000+(∑ i ∈ Finset.range c.copies, act i) ≤
    lim.space
  hlo : lo+c.slab ≤ lim.space
  hslab2 : 2*c.slab ≤ lim.space
  hA : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word

/-- The prelude time. -/
def l2welPreTime {Mm k : ℕ} (c : L2welCfg Mm k) (K : ℕ) : ℕ :=
  12*Mm+10*K+60*c.copies+60*c.t+1000

/-- The output of the prelude. -/
def L2welPreOut {Mm k : ℕ} (c : L2welCfg Mm k) (act : ℕ → ℕ) (σ0 σ' : State) (r r' : Set ℤ) : Prop :=
  c.Regs σ' ∧ σ'.loc 28 = (c.L : ℤ) ∧ σ'.loc 31 = 0 ∧
  (∀ i ≤ c.copies, σ'.mem (c.fr+i) = ((∑ j ∈ Finset.range i, act j : ℕ) : ℤ)) ∧
  (∀ z, (z < c.fr ∨ c.fr+c.copies+1 ≤ z) → σ'.mem z = σ0.mem z) ∧ r ⊆ r' ∧
  ∀ i ≤ c.copies, ((c.fr+i : ℕ) : ℤ) ∈ r'

set_option maxHeartbeats 32000000 in
theorem l2welPre_iends {lim : Limits} {P : Program} {d b : ℕ} {σ : State} {r : Set ℤ}
    {Mm k : ℕ} (c : L2welCfg Mm k) {act : ℕ → ℕ} {s p lo K : ℕ}
    (hb4 : P[b+4]? = some pcClog4Body) (hb5 : P[b+5]? = some pcCeilBody) (hd : d < lim.depth)
    (I : L2welIn lim c σ r act s p lo K) :
    IEnds lim P d (l2welPre b) σ r (l2welPreTime c K) (fun σ' r' => L2welPreOut c act σ σ' r r') := by
  obtain ⟨h1,h2,m1,m3,m6,m7,mt1,mt2,ml1,ml9,ml10,mh1,ms0,ms5,ms6,ms9,ms10,hlen,hrow,lr1,lr3,lr6,lr7,
    lpr1,lpr2,ll1,ll9,ll10,lh1,ls0,ls5,ls6,ls9,ls10,llen,lrow,hr8,hpr,hlay,hhdr,hstop,hlt,htab,hS,
    hM,hM4,hK,hMK,hk,hruns,hsp,hlo',hslab2,hA⟩ := I
  have hL : c.L = c.fr+c.copies+1+4+4*c.t := rfl
  have hG : c.G = c.fr+c.copies+1 := rfl
  have hS2 : c.src2 = c.G+4 := rfl
  have hw : c.width = 2*c.slab*c.S := rfl
  have hP0 : c.P0 = c.base+11*c.t+k*c.width := rfl
  have hbase : c.base = 128+2*c.sigma+c.width := rfl
  have hW : ∀ z, z ≤ lim.space → (z : ℤ) ≤ lim.word := hA
  have hLs : c.L ≤ lim.space := by omega
  have hfrL : c.fr ≤ c.L := by omega
  unfold l2welPre l2welPreTime
  -- the registers 3 … 14
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.r : ℤ)) (by simp [h1]))
    (ESR.const (hW 1 (by omega))) (hW _ (by omega))) (by omega) m1 lr1)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.r : ℤ)) (by simp [Function.update_apply, h1]))
    (ESR.const (hW 3 (by omega))) (hW _ (by omega))) (by omega) m3 lr3)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.r : ℤ)) (by simp [Function.update_apply, h1]))
    (ESR.const (hW 6 (by omega))) (hW _ (by omega))) (by omega) m6 lr6)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.r : ℤ)) (by simp [Function.update_apply, h1]))
    (ESR.const (hW 7 (by omega))) (hW _ (by omega))) (by omega) m7 lr7)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.pr : ℤ)) (by simp [Function.update_apply]))
    (ESR.const (hW 1 (by omega))) (hW _ (by omega))) (by omega) mt1 lpr1)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.pr : ℤ)) (by simp [Function.update_apply]))
    (ESR.const (hW 2 (by omega))) (hW _ (by omega))) (by omega) mt2 lpr2)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.lay : ℤ)) (by simp [Function.update_apply]))
    (ESR.const (hW 10 (by omega))) (hW _ (by omega))) (by omega) ml10 ll10)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.lay : ℤ)) (by simp [Function.update_apply]))
    (ESR.const (hW 1 (by omega))) (hW _ (by omega))) (by omega) ml1 ll1)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.lay : ℤ)) (by simp [Function.update_apply]))
    (ESR.const (hW 9 (by omega))) (hW _ (by omega))) (by omega) ml9 ll9)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.addN (ESR.var (z := (c.hdr : ℤ)) (by simp [Function.update_apply]))
    (ESR.const (hW 1 (by omega))) (hW _ (by omega))) (by omega) mh1 lh1)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.load (ESR.var (z := (c.stop : ℤ)) (by simp [Function.update_apply]))
    (by omega) ms0 ls0) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  refine IEnds.setE (ESR.mulN (ESR.var (z := (c.n : ℤ)) (by simp [Function.update_apply]))
    (ESR.var (z := (c.n : ℤ)) (by simp [Function.update_apply])) (hW _ (by omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  -- M = clog₄ (s p)
  have hclog := l2_clog_imeets (P := P) (d := d+1) (μ := σ.mem) (r := r) (s := s) (q := p)
    (B := 2*c.n+4) hb4 (hW _ (by omega)) (by rw [← hM]; omega) (by omega)
  rw [← hM] at hclog
  refine IEnds.callG hclog (.cons (ESR.load (ESR.addN (ESR.var (z := (c.stop : ℤ))
      (by simp [Function.update_apply])) (ESR.const (hW 5 (by omega))) (hW _ (by omega)))
      (by omega) ms5 ls5)
    (.cons (ESR.load (ESR.addN (ESR.var (z := (c.stop : ℤ)) (by simp [Function.update_apply]))
      (ESR.const (hW 6 (by omega))) (hW _ (by omega))) (by omega) ms6 ls6) .nil)) hd
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
    fun ret μ1 r1 ⟨e1, e2, e3⟩ σ1 a1 o1 n1 => ?_
  subst e2
  have g1 : σ1.loc 15 = Mm := by rw [a1, e1]
  have hm1 : σ1.mem = σ.mem := n1
  have hceil := l2wbk_ceil_imeets (P := P) (d := d+1) (p := b+5) (M := Mm) (T := K)
    (B := 10107*Mm+1000*K+20000) (μ := σ1.mem) (r := r1) hb5 (hW _ (by omega)) hK (by omega)
    (by omega) (by omega)
  refine IEnds.callG hceil (.cons (ESR.var g1) .nil) hd
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
    fun ret' μ2 r2 ⟨f1, f2, f3⟩ σ2 b1 o2 n2 => ?_
  subst f2
  have g16 : σ2.loc 16 = K := by rw [b1, f1]
  have hm2 : σ2.mem = σ.mem := by rw [n2, hm1]
  have rr : r ⊆ r2 := e3.trans f3
  have gl : ∀ y, y ≠ 15 → y ≠ 16 → σ2.loc y = σ.loc y ∨ y ∈ ([3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ) :=
    fun y h15 h16 => by
      by_cases hy : y ∈ ([3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ)
      · exact Or.inr hy
      · left; rw [o2 y h16, o1 y h15]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
        simp [Function.update_apply, hy]
  have fr1 : σ2.loc 1 = c.r := by
    rw [o2 1 (by omega), o1 1 (by omega)]; simp [Function.update_apply, h1]
  have fr2 : σ2.loc 2 = c.fr := by
    rw [o2 2 (by omega), o1 2 (by omega)]; simp [Function.update_apply, h2]
  have fr3 : σ2.loc 3 = c.pr := by
    rw [o2 3 (by omega), o1 3 (by omega)]; simp [Function.update_apply]
  have fr4 : σ2.loc 4 = c.lay := by
    rw [o2 4 (by omega), o1 4 (by omega)]; simp [Function.update_apply]
  have fr5 : σ2.loc 5 = c.src := by
    rw [o2 5 (by omega), o1 5 (by omega)]; simp [Function.update_apply]
  have fr6 : σ2.loc 6 = c.w := by
    rw [o2 6 (by omega), o1 6 (by omega)]; simp [Function.update_apply]
  have fr7 : σ2.loc 7 = c.tab := by
    rw [o2 7 (by omega), o1 7 (by omega)]; simp [Function.update_apply]
  have fr8 : σ2.loc 8 = c.t := by
    rw [o2 8 (by omega), o1 8 (by omega)]; simp [Function.update_apply]
  have fr9 : σ2.loc 9 = c.stop := by
    rw [o2 9 (by omega), o1 9 (by omega)]; simp [Function.update_apply]
  have fr10 : σ2.loc 10 = c.hdr := by
    rw [o2 10 (by omega), o1 10 (by omega)]; simp [Function.update_apply]
  have fr11 : σ2.loc 11 = c.lengths := by
    rw [o2 11 (by omega), o1 11 (by omega)]; simp [Function.update_apply]
  have fr12 : σ2.loc 12 = c.copies := by
    rw [o2 12 (by omega), o1 12 (by omega)]; simp [Function.update_apply]
  have fr13 : σ2.loc 13 = c.n := by
    rw [o2 13 (by omega), o1 13 (by omega)]; simp [Function.update_apply]
  have fr14 : σ2.loc 14 = ((c.n*c.n : ℕ) : ℤ) := by
    rw [o2 14 (by omega), o1 14 (by omega)]; simp [Function.update_apply]
  have fr15 : σ2.loc 15 = Mm := by rw [o2 15 (by omega)]; exact g1
  have hsm : σ2.mem = σ.mem := hm2
  clear gl
  have fr16 : σ2.loc 16 = K := g16
  -- 17 k, 18 runs, 19 slab
  refine IEnds.setE (r := r2) (z := ((k : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · rw [hk]
    exact ESR.subN (ESR.var (z := (K : ℤ)) (by simp [fr16])) (ESR.var (z := (Mm : ℤ)) (by simp [fr15]))
      hMK (hW _ (by omega))
  refine IEnds.setE (r := r2) (z := ((c.runs : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · rw [hruns]
    exact ESR.addN (ESR.mulN (ESR.const (hW 2 (by omega)))
      (ESR.var (z := (K : ℤ)) (by simp [Function.update_apply, fr16])) (hW _ (by omega)))
      (ESR.const (hW 1 (by omega))) (hW _ (by omega))
  have hlo : lo ≤ lo+c.slab := Nat.le_add_right _ _

  refine IEnds.setE (r := r2) (z := ((c.slab : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · have e := Nat.add_sub_cancel_left (n := lo) (m := c.slab)
    rw [← e]
    exact ESR.subN
      (ESR.load (ESR.addN (ESR.var (z := (c.stop : ℤ)) (by simp [Function.update_apply, fr9]))
        (ESR.const (hW 10 (by omega))) (hW _ (by omega))) (by omega) (by show σ2.mem _ = _; rw [hsm]; exact ms10)
        (rr ls10))
      (ESR.load (ESR.addN (ESR.var (z := (c.stop : ℤ)) (by simp [Function.update_apply, fr9]))
        (ESR.const (hW 9 (by omega))) (hW _ (by omega))) (by omega) (by show σ2.mem _ = _; rw [hsm]; exact ms9)
        (rr ls9)) hlo (hW _ (by omega))
  -- pre[0] := 0
  refine IEnds.storeG (b := c.fr) (z := ((0 : ℕ) : ℤ)) (ESR.var (z := (c.fr : ℤ))
      (by simp [Function.update_apply, fr2])) (ESR.const (hW 0 (by omega))) (by omega)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ3 a3 m3' o3' => ?_
  have s2 : σ3.loc 2 = c.fr := by rw [a3]; simp [Function.update_apply, fr2]
  have s11 : σ3.loc 11 = c.lengths := by rw [a3]; simp [Function.update_apply, fr11]
  have s12 : σ3.loc 12 = c.copies := by rw [a3]; simp [Function.update_apply, fr12]
  have hmem3 : ∀ z, z ≠ c.fr → σ3.mem z = σ.mem z := fun z hz => by
    rw [o3' z hz]; exact congrFun hsm z
  have hS' : ∑ i ∈ Finset.range c.copies, act i ≤ lim.space := by omega
  refine IEnds.seq (50*c.copies+20) (l2welPfx_iends (act := act) (fr := c.fr) (lengths := c.lengths)
    (copies := c.copies) s2 s11 s12 (by rw [m3']; rfl) (Set.mem_insert _ _)
    (fun i hi => by rw [hmem3 _ (by omega)]; exact hlen i hi)
    (fun i hi => Set.mem_insert_of_mem _ (rr (llen i hi))) hlt (by omega) hS' hA) ?_
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  rintro σ4 r4 ⟨q1, q2, q3, q4, q5⟩
  have rr4 : r ⊆ r4 := rr.trans ((Set.subset_insert _ _).trans q4)
  have hmem4' : ∀ z, (z < c.fr ∨ c.fr+c.copies+1 ≤ z) → σ4.mem z = σ.mem z := fun z hz => by
    rw [q3 z hz, hmem3 z (by omega)]
  have hmem4 : ∀ z, z < c.fr → σ4.mem z = σ.mem z := fun z hz => hmem4' z (Or.inl hz)
  have g1 : σ4.loc 1 = c.r := by rw [q1 1 (by omega), a3]; simp [Function.update_apply, fr1]
  have g2 : σ4.loc 2 = c.fr := by rw [q1 2 (by omega), a3]; simp [Function.update_apply, fr2]
  have g3 : σ4.loc 3 = c.pr := by rw [q1 3 (by omega), a3]; simp [Function.update_apply, fr3]
  have g4 : σ4.loc 4 = c.lay := by rw [q1 4 (by omega), a3]; simp [Function.update_apply, fr4]
  have g5 : σ4.loc 5 = c.src := by rw [q1 5 (by omega), a3]; simp [Function.update_apply, fr5]
  have g6 : σ4.loc 6 = c.w := by rw [q1 6 (by omega), a3]; simp [Function.update_apply, fr6]
  have g7 : σ4.loc 7 = c.tab := by rw [q1 7 (by omega), a3]; simp [Function.update_apply, fr7]
  have g8 : σ4.loc 8 = c.t := by rw [q1 8 (by omega), a3]; simp [Function.update_apply, fr8]
  have g11 : σ4.loc 11 = c.lengths := by rw [q1 11 (by omega), a3]; simp [Function.update_apply, fr11]
  have g12 : σ4.loc 12 = c.copies := by rw [q1 12 (by omega), a3]; simp [Function.update_apply, fr12]
  have g14 : σ4.loc 14 = ((c.n*c.n : ℕ) : ℤ) := by
    rw [q1 14 (by omega), a3]; simp [Function.update_apply, fr14]
  have g17 : σ4.loc 17 = k := by rw [q1 17 (by omega), a3]; simp [Function.update_apply]
  have g18 : σ4.loc 18 = c.runs := by rw [q1 18 (by omega), a3]; simp [Function.update_apply]
  have g19 : σ4.loc 19 = c.slab := by rw [q1 19 (by omega), a3]; simp [Function.update_apply]
  clear q1 a3 o3' m3' hmem3 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 fr13 fr14 fr15 fr16
    s2 s11 s12 o2 o1 n1 n2 hm1 hm2 hsm
  have hSS : ((∑ j ∈ Finset.range c.copies, act j : ℕ) : ℤ) = ((c.S : ℕ) : ℤ) := by rw [hS]
  -- 21 S, 22 width, 23 σ := 0
  refine IEnds.setE (r := r4) (z := ((c.S : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · exact ESR.load (ESR.addN (ESR.var (z := (c.fr : ℤ)) g2) (ESR.var (z := (c.copies : ℤ)) g12)
      (hW _ (by omega))) (by omega) (by rw [← hSS]; exact q2 _ le_rfl) (q5 _ le_rfl)
  refine IEnds.setE (r := r4) (z := ((c.width : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · exact ESR.mulN (ESR.mulN (ESR.const (hW 2 (by omega)))
      (ESR.var (z := (c.slab : ℤ)) (by simp [Function.update_apply, g19])) (hW _ (by omega)))
      (ESR.var (z := (c.S : ℤ)) (by simp [Function.update_apply])) (hW _ (by omega))
  refine IEnds.setE (r := r4) (z := ((0 : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · exact ESR.const (hW 0 (by omega))
  have hsum : ∑ j ∈ Finset.range c.t, l2welNr c.D j * l2welNc c.D j = c.sigma := l2wel_sum_cnt c.D
  have hsig : c.sigma ≤ lim.space := by omega
  refine IEnds.seq (50*c.t+20) (l2welCnt_iends (nr := l2welNr c.D) (nc := l2welNc c.D) (tab := c.tab)
    (t := c.t) (by simp [Function.update_apply, g7]) (by simp [Function.update_apply, g8])
    (by simp [Function.update_apply]) (fun j hj => ?_) (fun j hj => ?_) (by omega)
    (by rw [hsum]; exact hsig) hA) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  · obtain ⟨a, b⟩ := hrow j hj
    exact ⟨by show σ4.mem _ = _; rw [hmem4 _ (by omega)]; exact a,
      by show σ4.mem _ = _; rw [hmem4 _ (by omega)]; exact b⟩
  · exact ⟨rr4 (lrow j hj).1, rr4 (lrow j hj).2⟩
  rintro σ5 r5 ⟨cn1, cn2, cn3, cn4⟩
  subst cn4
  rw [hsum] at cn1
  have f1 : σ5.loc 1 = c.r := by rw [cn2 1 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g1]
  have f2 : σ5.loc 2 = c.fr := by rw [cn2 2 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g2]
  have f3 : σ5.loc 3 = c.pr := by rw [cn2 3 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g3]
  have f4 : σ5.loc 4 = c.lay := by rw [cn2 4 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g4]
  have f5 : σ5.loc 5 = c.src := by rw [cn2 5 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g5]
  have f6 : σ5.loc 6 = c.w := by rw [cn2 6 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g6]
  have f7 : σ5.loc 7 = c.tab := by rw [cn2 7 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g7]
  have f8 : σ5.loc 8 = c.t := by rw [cn2 8 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g8]
  have f11 : σ5.loc 11 = c.lengths := by rw [cn2 11 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g11]
  have f12 : σ5.loc 12 = c.copies := by rw [cn2 12 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g12]
  have f14 : σ5.loc 14 = ((c.n*c.n : ℕ) : ℤ) := by rw [cn2 14 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g14]
  have f17 : σ5.loc 17 = k := by rw [cn2 17 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g17]
  have f18 : σ5.loc 18 = c.runs := by rw [cn2 18 (by omega) (by omega) (by omega)]; simp [Function.update_apply, g18]
  have f21 : σ5.loc 21 = c.S := by rw [cn2 21 (by omega) (by omega) (by omega)]; simp [Function.update_apply]
  have f22 : σ5.loc 22 = c.width := by rw [cn2 22 (by omega) (by omega) (by omega)]; simp [Function.update_apply]
  have f23 : σ5.loc 23 = c.sigma := cn1
  have hm5 : σ5.mem = σ4.mem := cn3
  -- 26 … 31
  refine IEnds.setE (r := r5) (z := ((c.G : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · exact ESR.addN (ESR.addN (ESR.var (z := (c.fr : ℤ)) f2) (ESR.var (z := (c.copies : ℤ)) f12)
      (hW _ (by omega))) (ESR.const (hW 1 (by omega))) (hW _ (by omega))
  refine IEnds.setE (r := r5) (z := ((c.src2 : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · exact ESR.addN (ESR.var (z := (c.G : ℤ)) (by simp [Function.update_apply]))
      (ESR.const (hW 4 (by omega))) (hW _ (by omega))
  refine IEnds.setE (r := r5) (z := ((c.L : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · exact ESR.addN (ESR.var (z := (c.src2 : ℤ)) (by simp [Function.update_apply]))
      (ESR.mulN (ESR.const (hW 4 (by omega))) (ESR.var (z := (c.t : ℤ)) (by simp [Function.update_apply, f8]))
        (hW _ (by omega))) (hW _ (by omega))
  refine IEnds.setE (r := r5) (z := ((c.base : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · exact ESR.addN (ESR.addN (ESR.const (hW 128 (by omega)))
      (ESR.mulN (ESR.const (hW 2 (by omega))) (ESR.var (z := (c.sigma : ℤ)) (by simp [Function.update_apply, f23]))
        (hW _ (by omega))) (hW _ (by omega)))
      (ESR.var (z := (c.width : ℤ)) (by simp [Function.update_apply, f22])) (hW _ (by omega))
  refine IEnds.setE (r := r5) (z := ((c.P0 : ℕ) : ℤ)) ?_ (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · exact ESR.addN (ESR.addN (ESR.var (z := (c.base : ℤ)) (by simp [Function.update_apply]))
      (ESR.mulN (ESR.const (hW 11 (by omega))) (ESR.var (z := (c.t : ℤ)) (by simp [Function.update_apply, f8]))
        (hW _ (by omega))) (hW _ (by omega)))
      (ESR.mulN (ESR.var (z := (k : ℤ)) (by simp [Function.update_apply, f17]))
        (ESR.var (z := (c.width : ℤ)) (by simp [Function.update_apply, f22])) (hW _ (by omega)))
      (hW _ (by omega))
  refine IEnds.l2vsSetL (ESR.const (n := 0) (hW 0 (by omega))) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun σ' a o n => ?_
  have hmf : σ'.mem = σ4.mem := by
    have : σ'.mem = σ5.mem := n
    rw [this, hm5]
  refine ⟨⟨(by rw [o 1 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 2 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 3 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 4 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 5 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 6 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 7 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 8 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 11 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 14 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]),
    (by rw [o 17 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 18 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 21 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 22 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 26 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 27 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 29 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), (by rw [o 30 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22])⟩,
    (by rw [o 28 (by omega)]; simp [Function.update_apply, f1, f2, f3, f4, f5, f6, f7, f8, f11, f14, f17, f18, f21, f22]), by rw [a]; rfl, fun i hi => by rw [hmf]; exact q2 i hi, fun z hz => by rw [hmf]; exact hmem4' z hz,
    rr4.trans (le_refl _), fun i hi => q5 i hi⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2welPre_iends

end

/-! ### merged from `FrontierL2_Build_EmitListsWalk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the walk (sub-skeleton)

The walk `for 32 < t: l2welRound b` visits job `j = t-1-i` in round `i`. Its inputs are the
per-job data `L2welData` (row/column/group pointers and the words they point at) and the walk facts
`L2welWF` (all at addresses `< fr`, so the prelude keeps them). For job `j`:

* `cnt = nrF j·ncF j`, `cur = reqPtr j = L+2·Σ_{i>j} cnt_i`, `acc = accF w j = Σ_{i>j} blk_i`;
* the arena start `stF w j = P0+acc+cnt+6+bits` and `obF w j = stF w j+l2weRel depth`;
* the per-job writer is called on `jcfg w E j` (`L2wejCfg`), so the lists are
  `reqF w E j e = reqV (e/nc) (e%nc)` and `offF w E j e = offV (e/nc) (e%nc)`.

## Parts

* `l2welRound_iends` (native, L): one round, `L2welInv i → L2welInv (i+1)`.
* `l2welWalk_iends` (native, M): the loop (`IEnds.forVar`, `j = t-1-i`).
* `l2welRec_iends` (native, S): the record at `cur = L+2σ`.
* `l2welBody_iends` (native, M): prelude ⋙ walk ⋙ record, from the three above and
  `l2welPre_iends`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The per-job data that the walk reads (functions of the job index `j`; `pre`, `act` of the copy
index). `side` is `0/1`. -/
structure L2welData where
  rp : ℕ → ℕ
  cp : ℕ → ℕ
  gp : ℕ → ℕ
  rowv : ℕ → ℕ → ℕ
  c0 : ℕ → ℕ → ℕ
  c1 : ℕ → ℕ → ℕ
  c2 : ℕ → ℕ → ℕ
  run : ℕ → ℕ
  side : ℕ → ℕ
  pre : ℕ → ℕ
  act : ℕ → ℕ

namespace L2welCfg

variable {Mm k : ℕ} (c : L2welCfg Mm k)

def nrF (j : ℕ) : ℕ := l2welNr c.D j
def ncF (j : ℕ) : ℕ := l2welNc c.D j
def depF (j : ℕ) : ℕ := (c.D.map (·.depth)).getD j 0

/-- The blocks of the jobs after `j` (allocated before it). -/
def accF (w j : ℕ) : ℕ := ((c.D.drop (j+1)).map (l2weBlk w)).sum

/-- The arena start of job `j` and the output trace base `ob`. -/
def stF (w j : ℕ) : ℕ := c.P0+c.accF w j+c.nrF j*c.ncF j+6+l2weBits w (c.depF j)
def obF (w j : ℕ) : ℕ := c.stF w j+l2weRel (c.depF j)

/-- The configuration of the per-job writer for job `j`. -/
def jcfg (w : ℕ) (E : L2welData) (j : ℕ) : L2wejCfg where
  req := c.reqPtr j
  off := c.offPtr j
  ob := c.obF w j
  rp := E.rp j
  nr := c.nrF j
  cp := E.cp j
  nc := c.ncF j
  run := E.run j
  side := E.side j
  nn := c.n*c.n
  runs := c.runs
  S := c.S
  lengths := c.lengths
  pre := c.fr
  rowv := E.rowv j
  c0 := E.c0 j
  c1 := E.c1 j
  c2 := E.c2 j
  preV := E.pre
  act := E.act

/-- The request and offset words of entry `e` of job `j`. -/
def reqF (w : ℕ) (E : L2welData) (j e : ℕ) : ℤ := ((c.jcfg w E j).reqV (e/c.ncF j) (e%c.ncF j) : ℤ)
def offF (w : ℕ) (E : L2welData) (j e : ℕ) : ℤ := ((c.jcfg w E j).offV (e/c.ncF j) (e%c.ncF j) : ℤ)

end L2welCfg

/-- (walk) The facts the walk reads, at memory `μ` and live set `live`: everything lies below `fr`
(so the prelude, which writes `[fr, fr+copies]`, keeps it). -/
structure L2welWF (lim : Limits) {Mm k : ℕ} (c : L2welCfg Mm k) (E : L2welData) (μ : ℕ → ℤ)
    (live : Set ℤ) : Prop where
  row : ∀ j < c.t, μ (c.tab+8*j) = E.rp j ∧ μ (c.tab+8*j+1) = c.nrF j ∧ μ (c.tab+8*j+2) = E.cp j ∧
    μ (c.tab+8*j+3) = c.ncF j ∧ μ (c.tab+8*j+4) = c.depF j ∧ μ (c.tab+8*j+5) = E.gp j
  rowL : ∀ j < c.t, ∀ q < 6, ((c.tab+8*j+q : ℕ) : ℤ) ∈ live
  htab : c.tab+8*c.t ≤ c.fr
  grp : ∀ j < c.t, μ (E.gp j+4) = E.run j ∧ μ (E.gp j+5) = E.side j ∧
    ((E.gp j+4 : ℕ) : ℤ) ∈ live ∧ ((E.gp j+5 : ℕ) : ℤ) ∈ live ∧ E.gp j+6 ≤ c.fr
  srcL : ∀ j < c.t, ((c.src+4*j : ℕ) : ℤ) ∈ live ∧ ((c.src+4*j+1 : ℕ) : ℤ) ∈ live
  hsrc : c.src+4*c.t ≤ c.fr
  rows : ∀ j < c.t, ∀ a < c.nrF j, μ (E.rp j+a) = E.rowv j a ∧ ((E.rp j+a : ℕ) : ℤ) ∈ live ∧
    E.rp j+a < c.fr
  cols : ∀ j < c.t, ∀ b < c.ncF j, μ (E.cp j+3*b) = E.c0 j b ∧ μ (E.cp j+3*b+1) = E.c1 j b ∧
    μ (E.cp j+3*b+2) = E.c2 j b ∧ ((E.cp j+3*b : ℕ) : ℤ) ∈ live ∧ ((E.cp j+3*b+1 : ℕ) : ℤ) ∈ live ∧
    ((E.cp j+3*b+2 : ℕ) : ℤ) ∈ live ∧ E.cp j+3*b+2 < c.fr
  c1lt : ∀ j < c.t, ∀ b < c.ncF j, E.c1 j b < c.copies
  lens : ∀ q < c.copies, μ (c.lengths+q) = E.act q ∧ ((c.lengths+q : ℕ) : ℤ) ∈ live
  hlen : c.lengths+c.copies ≤ c.fr
  pos : ∀ j < c.t, 0 < c.nrF j ∧ 0 < c.ncF j
  runs1 : 1 ≤ c.runs
  sw : (lim.space : ℤ) ≤ lim.word
  wO : (l2weO : ℤ) ≤ lim.word
  bits : ∀ j < c.t, Nat.log 2 (l2weDiv (c.depF j))+2 ≤ c.w
  wGeo : ∀ j < c.t, ((c.w+2*l2weDiv (c.depF j)+2*l2weSpan (c.depF j)+4 : ℕ) : ℤ) ≤ lim.word
  wTop : ((c.P0+(c.D.map (l2weBlk c.w)).sum : ℕ) : ℤ) ≤ lim.word
  wOff : ∀ j < c.t, ∀ a < c.nrF j, ∀ b < c.ncF j, ((c.jcfg c.w E j).offV a b : ℤ) ≤ lim.word
  wQ : ∀ j < c.t, ∀ a < c.nrF j, ∀ b < c.ncF j, ((c.jcfg c.w E j).Q a b : ℤ) ≤ lim.word
  wReq : ∀ j < c.t, ∀ a < c.nrF j, ∀ b < c.ncF j, ((c.jcfg c.w E j).reqV a b : ℤ) ≤ lim.word
  hsp : c.L+2*c.sigma+8 ≤ lim.space

/-! ## Times -/

/-- The steps of round `j` (job `j`). -/
def l2welRoundTime {Mm k : ℕ} (c : L2welCfg Mm k) (j : ℕ) : ℕ :=
  l2weGeoTime (c.depF j)+l2wejTime (c.nrF j) (c.ncF j)+400

/-- The steps of the walk. -/
def l2welWalkTime {Mm k : ℕ} (c : L2welCfg Mm k) : ℕ :=
  ∑ j ∈ Finset.range c.t, (l2welRoundTime c j+8)+6

/-- The steps of the body. -/
def l2welBodyTime {Mm k : ℕ} (c : L2welCfg Mm k) (K : ℕ) : ℕ :=
  l2welPreTime c K+l2welWalkTime c+100

/-- The walk time as a sum over the jobs. -/
def l2welDTime {Mm k : ℕ} (D : List (L2WJob Mm k)) : ℕ :=
  (D.map fun J => l2weGeoTime J.depth+l2wejTime J.rows.length J.cols.length+408).sum

/-! ## The output of the body -/

/-- After the body (from `σ0`, live set `r0`): the record at `L+2σ`, the memory below `fr` kept,
the fresh `src` rows and the lists. -/
def L2welBodyOut {Mm k : ℕ} (c : L2welCfg Mm k) (E : L2welData) (σ0 : State) (r0 : Set ℤ)
    (σ' : State) (r' : Set ℤ) : Prop :=
  σ'.loc 0 = ((c.L+2*c.sigma : ℕ) : ℤ) ∧
  Seg σ'.mem (c.L+2*c.sigma) [((c.L+2*c.sigma+8 : ℕ) : ℤ),(c.pr : ℤ),σ0.mem (c.r+2),(c.lay : ℤ),
    σ0.mem (c.r+4),σ0.mem (c.r+5),(c.src2 : ℤ),(c.w : ℤ)] ∧
  oracleLightDenseSpan r' (c.L+2*c.sigma) 8 ∧
  (∀ z < c.fr, σ'.mem z = σ0.mem z) ∧ r0 ⊆ r' ∧
  ∀ j < c.t,
    Seg σ'.mem (c.src2+4*j) [σ0.mem (c.src+4*j),σ0.mem (c.src+4*j+1),(c.reqPtr j : ℤ),(c.offPtr j : ℤ)] ∧
    oracleLightDenseSpan r' (c.src2+4*j) 4 ∧
    oracleLightDenseSpan r' (c.reqPtr j) (c.nrF j*c.ncF j) ∧
    oracleLightDenseSpan r' (c.offPtr j) (c.nrF j*c.ncF j) ∧
    ∀ e < c.nrF j*c.ncF j, σ'.mem (c.reqPtr j+e) = c.reqF c.w E j e ∧
      σ'.mem (c.offPtr j+e) = c.offF c.w E j e

/-! ## The parts -/

/-- (round, native L) One round of the walk: job `j = t-1-i`. -/
theorem l2welRound_iends {lim : Limits} {P : Program} {d b : ℕ} {Mm k : ℕ} (c : L2welCfg Mm k)
    (E : L2welData) {μ0 : ℕ → ℤ} {live0 : Set ℤ}
    (hb1 : P[b+1]? = some (l2weGeoBody (b+3))) (hb2 : P[b+2]? = some l2wejBody)
    (hb3 : P[b+3]? = some log2Body) (hd : d+1 < lim.depth) (F : L2welWF lim c E μ0 live0)
    (hpre : ∀ q < c.copies, μ0 (c.fr+q) = E.pre q ∧ ((c.fr+q : ℕ) : ℤ) ∈ live0)
    {i : ℕ} (hi : i < c.t) {σ : State} {r : Set ℤ} (h32 : σ.loc 32 = i)
    (hI : L2welInv c c.w μ0 live0 (c.offF c.w E) (c.reqF c.w E) i σ r) :
    IEnds lim P d (l2welRound b) σ r (l2welRoundTime c (c.t-1-i)) fun σ' r' =>
      σ'.loc 32 = i ∧ L2welInv c c.w μ0 live0 (c.offF c.w E) (c.reqF c.w E) (i+1) σ' r' := by
  sorry

/-- (walk, native M) The loop, from `L2welInv 0` to `L2welInv t`. -/
theorem l2welWalk_iends {lim : Limits} {P : Program} {d b : ℕ} {Mm k : ℕ} (c : L2welCfg Mm k)
    (E : L2welData) {μ0 : ℕ → ℤ} {live0 : Set ℤ}
    (hb1 : P[b+1]? = some (l2weGeoBody (b+3))) (hb2 : P[b+2]? = some l2wejBody)
    (hb3 : P[b+3]? = some log2Body) (hd : d+1 < lim.depth) (F : L2welWF lim c E μ0 live0)
    (hpre : ∀ q < c.copies, μ0 (c.fr+q) = E.pre q ∧ ((c.fr+q : ℕ) : ℤ) ∈ live0)
    {σ : State} {r : Set ℤ} (hI : L2welInv c c.w μ0 live0 (c.offF c.w E) (c.reqF c.w E) 0 σ r) :
    IEnds lim P d (Stmt.for 32 (v 8) (l2welRound b)) σ r (l2welWalkTime c) fun σ' r' =>
      L2welInv c c.w μ0 live0 (c.offF c.w E) (c.reqF c.w E) c.t σ' r' := by
  sorry

/-- (record, native S) The record `[r'+8, pr, bt, lay, B, lt, src'', w]` at `r' = cur`. -/
theorem l2welRec_iends {lim : Limits} {P : Program} {d : ℕ} {Mm k : ℕ} (c : L2welCfg Mm k)
    {σ : State} {r : Set ℤ} {bt B lt : ℤ} (hR : c.Regs σ) (h28 : σ.loc 28 = ((c.L+2*c.sigma : ℕ) : ℤ))
    (m2 : σ.mem (c.r+2) = bt) (m4 : σ.mem (c.r+4) = B) (m5 : σ.mem (c.r+5) = lt)
    (l2 : ((c.r+2 : ℕ) : ℤ) ∈ r) (l4 : ((c.r+4 : ℕ) : ℤ) ∈ r) (l5 : ((c.r+5 : ℕ) : ℤ) ∈ r)
    (hr : c.r+8 ≤ c.fr) (hfr : c.fr ≤ c.L) (hsp : c.L+2*c.sigma+8 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hww : (c.w : ℤ) ≤ lim.word) :
    IEnds lim P d l2welRec σ r 100 fun σ' r' =>
      σ'.loc 0 = ((c.L+2*c.sigma : ℕ) : ℤ) ∧
      Seg σ'.mem (c.L+2*c.sigma) [((c.L+2*c.sigma+8 : ℕ) : ℤ),(c.pr : ℤ),bt,(c.lay : ℤ),B,lt,
        (c.src2 : ℤ),(c.w : ℤ)] ∧
      oracleLightDenseSpan r' (c.L+2*c.sigma) 8 ∧
      (∀ z, (z < c.L+2*c.sigma ∨ c.L+2*c.sigma+8 ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' := by
  sorry

/-- (body, native M) The prelude, the walk and the record. -/
theorem l2welBody_iends {lim : Limits} {P : Program} {d b : ℕ} {σ : State} {r : Set ℤ}
    {Mm k : ℕ} (c : L2welCfg Mm k) (E : L2welData) {s p lo K : ℕ}
    (hb1 : P[b+1]? = some (l2weGeoBody (b+3))) (hb2 : P[b+2]? = some l2wejBody)
    (hb3 : P[b+3]? = some log2Body) (hb4 : P[b+4]? = some pcClog4Body)
    (hb5 : P[b+5]? = some pcCeilBody) (hd : d+1 < lim.depth)
    (I : L2welIn lim c σ r E.act s p lo K) (F : L2welWF lim c E σ.mem r)
    (hpre : ∀ q ≤ c.copies, E.pre q = ∑ i ∈ Finset.range q, E.act i)
    (l2 : ((c.r+2 : ℕ) : ℤ) ∈ r) (l4 : ((c.r+4 : ℕ) : ℤ) ∈ r) (l5 : ((c.r+5 : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (l2welBody b) σ r (l2welBodyTime c K) (L2welBodyOut c E σ r) := by
  sorry

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitListsGlue` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the stage glue (sub-skeleton)

`frontierL2WE_lists_of` proves `type_of% @frontierL2WE_lists` from the parts below (the body
`l2welBody_iends` of `FrontierL2_Build_EmitListsWalk.lean` and the four glue parts).

## Need

`w = l2weWid pars`; word `4·(2^w)²+4·2^w+16` (as `frontierL2WE_tiles`), cells `64·2^w` (every
allocated or addressed quantity, `P0 ≤ hi < 2^(w-1)` by `l2et_hi_done`, is below `2^w`), depth `3`
(body → geo → log₂).

## Parts

* `l2wel_decode` (glue, L): from the unpacked `L2WEPanels` and the need, the configuration `c`, the
  data `E`, `L2welIn` (prelude facts, with `K = pcW`), `L2welWF` (walk facts: plan rows, groups,
  lengths, word bounds via `l2et_hi_done`, bits `log₂(scale^d)+2 ≤ w`, `c₁ < copies` from
  `L2WPlanGood` clause 2), and the identities `reqF = l2weReq` (`l2we_target_eq`,
  `l2we_packed_eq`) and `offF = l2weOff` (`l2we_idx_eq`, `l2we_rel_eq`).
* `l2wel_post` (glue, M): the body output gives `L2WELists` (kept data transported, the fresh `src''`
  with `L2WEAlloc`/`L2WEApart`).
* `l2wel_clockFits` (math, M): the body time fits `h2Clock` (`Σ cnt ≤ outer·l2Packed`
  (`l2w_entries_le`, `l2w_entriesFits_done`), geo time and overhead per job via `hPanel`,
  `copies ≤ …`).
* `l2welNeed_poly` (math, S): `PolyNeedN l2welNeed`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The need of the lists stage. -/
def l2welNeed (pars : List ℕ) : Need :=
  ⟨4*(2^l2weWid pars)^2+4*2^l2weWid pars+16,64*2^l2weWid pars,3⟩

/-- `L2WEPanels` with its witnesses named. -/
def L2welPanelsAt (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
    (r fr pr bt lt src r₀ : ℕ) (D : List (L2WJob (mid x hp) (outer x hp)))
    (aPtr bPtr reqPtr offPtr : ℕ → ℕ) : Prop :=
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  Seg mem r [(fr : ℤ),(pr : ℤ),(bt : ℤ),(gh.lay : ℤ),
      ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(lt : ℤ),(src : ℤ),
      (l2weWid (foldedScratchOracleTask.pars x) : ℤ)] ∧
  oracleLightDenseSpan live r 8 ∧ r+8 ≤ fr ∧ r₀ ≤ r ∧
  L2WEKept x hp hn source plan gh.lay D mem live pr bt lt r₀ ∧
  L2WEAlloc D mem live src r₀ r aPtr bPtr reqPtr offPtr ∧ L2WEBPtr D mem bt bPtr ∧
  L2WEApart D src aPtr reqPtr offPtr ∧ L2WEAAt x hp hn source plan D mem aPtr

/-- The identities of the lists. -/
def L2welIds (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (c : L2welCfg (mid x hp) (outer x hp)) (E : L2welData) (D : List (L2WJob (mid x hp) (outer x hp))) :
    Prop :=
  ∀ j (hj : j < D.length), ∀ e < l2weCnt D[j],
    c.reqF c.w E j e = l2weReq x hp plan D[j] e ∧
    c.offF c.w E j e = l2weOff x hp (l2weWid (foldedScratchOracleTask.pars x)) (l2Packed x hp plan) D j D[j] e

/-! ## The parts -/

/-- (decode, glue L) The configuration, the data, the prelude and walk facts, and the identities. -/
theorem l2wel_decode {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr pr bt lt src r₀ d : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    {aPtr bPtr reqPtr offPtr : ℕ → ℕ}
    (hP : L2welPanelsAt ps lim x hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr
      offPtr)
    (hOk : (l2welNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    ∃ (c : L2welCfg (mid x hp) (outer x hp)) (E : L2welData) (s p lo K : ℕ),
      c.r = r ∧ c.fr = fr ∧ c.pr = pr ∧ c.lay = gh.lay ∧ c.src = src ∧ c.D = D ∧
      c.w = l2weWid (foldedScratchOracleTask.pars x) ∧ c.copies = l2Copies x hp plan ∧
      K ≤ 11*mid x hp+1 ∧
      L2welIn lim c ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live E.act s p lo K ∧ L2welWF lim c E mem live ∧
      (∀ q ≤ c.copies, E.pre q = ∑ i ∈ Finset.range q, E.act i) ∧
      ((r+2 : ℕ) : ℤ) ∈ live ∧ ((r+4 : ℕ) : ℤ) ∈ live ∧ ((r+5 : ℕ) : ℤ) ∈ live ∧
      c.L+2*c.sigma+8 ≤ fr+(l2welNeed (foldedScratchOracleTask.pars x)).cells ∧
      L2welIds x hp plan c E D := by
  sorry

/-- (post, glue M) The output of the body gives `L2WELists`. -/
theorem l2wel_post {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr pr bt lt src r₀ : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    {aPtr bPtr reqPtr offPtr : ℕ → ℕ}
    (hP : L2welPanelsAt ps lim x hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr
      offPtr)
    (c : L2welCfg (mid x hp) (outer x hp)) (E : L2welData) (hr : c.r = r) (hfr : c.fr = fr)
    (hpr : c.pr = pr) (hlay : c.lay = gh.lay) (hsrc : c.src = src) (hD : c.D = D)
    (hw : c.w = l2weWid (foldedScratchOracleTask.pars x)) (hid : L2welIds x hp plan c E D)
    {σ' : State} {live' : Set ℤ}
    (hOut : L2welBodyOut c E ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live σ' live') :
    L2WELists ps lim x hp hn source plan gh σ'.mem live' (c.L+2*c.sigma) (c.L+2*c.sigma+8) := by
  sorry

/-- (clock, math M) The body time fits the H2 clock. -/
theorem l2wel_clockFits (pairC : ℕ) (hPanel : L2WPanelFits pairC) : ∃ (Kc Nc : ℕ) (g : List ℕ → ℕ),
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp)
      (D : List (L2WJob (mid x hp) (outer x hp))), PlanGood x hp plan pairC →
      L2WPlanOut x hp hn source plan D →
      12*mid x hp+10*(11*mid x hp+1)+60*l2Copies x hp plan+60*D.length+1200+l2welDTime D ≤
        h2Clock Kc Nc g (foldedScratchOracleTask.pars x) := by
  sorry

/-- (need, math S) -/
theorem l2welNeed_poly : PolyNeedN l2welNeed := by
  sorry

/-! ## Composition (proved) -/

theorem l2welBodyTime_le {Mm k : ℕ} (c : L2welCfg Mm k) (K : ℕ) :
    l2welBodyTime c K ≤ 12*Mm+10*K+60*c.copies+60*c.t+1200+l2welDTime c.D := by
  have h : ∑ j ∈ Finset.range c.t, (l2welRoundTime c j+8) = l2welDTime c.D := by
    unfold l2welDTime l2welRoundTime L2welCfg.t L2welCfg.depF L2welCfg.nrF L2welCfg.ncF l2welNr l2welNc
    generalize c.D = D
    induction D with
    | nil => simp
    | cons J D ih =>
      rw [List.length_cons,Finset.sum_range_succ']
      simp only [List.map_cons,List.getD_cons_succ,List.getD_cons_zero,List.sum_cons]
      rw [← ih]
      ring
  unfold l2welBodyTime l2welWalkTime l2welPreTime
  omega

theorem l2welPanels_unpack {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : L2WEPanels ps lim x hp hn source plan gh mem live r fr) :
    ∃ (pr bt lt src r₀ : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))) (aPtr bPtr reqPtr offPtr : ℕ → ℕ),
      L2welPanelsAt ps lim x hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr
        offPtr := by
  obtain ⟨h1,h2,pr,bt,lt,src,r₀,D,aPtr,bPtr,reqPtr,offPtr,h3⟩ := h
  exact ⟨pr,bt,lt,src,r₀,D,aPtr,bPtr,reqPtr,offPtr,h1,h2,h3⟩

theorem l2welLib_get {P : Program} {base : ℕ} (h : Installed P base (l2welLib base)) :
    P[base+0]? = some (l2welBody base) ∧ P[base+1]? = some (l2weGeoBody (base+3)) ∧
    P[base+2]? = some l2wejBody ∧ P[base+3]? = some log2Body ∧ P[base+4]? = some pcClog4Body ∧
    P[base+5]? = some pcCeilBody :=
  ⟨h 0 (by simp [l2welLib]),h 1 (by simp [l2welLib]),h 2 (by simp [l2welLib]),
    h 3 (by simp [l2welLib]),h 4 (by simp [l2welLib]),h 5 (by simp [l2welLib])⟩

set_option maxHeartbeats 4000000 in
/-- (composition) `frontierL2WE_lists` from the parts. -/
theorem frontierL2WE_lists_of (hBody : type_of% @l2welBody_iends)
    (hDec : type_of% @l2wel_decode) (hPost : type_of% @l2wel_post)
    (hClk : type_of% @l2wel_clockFits) (hNeed : type_of% @l2welNeed_poly) :
    type_of% @frontierL2WE_lists := by
  intro ps hPanel
  obtain ⟨Kc,Nc,g,hC⟩ := hClk ps.pairC hPanel
  refine ⟨{
    lib := l2welLib
    entry := 0
    K := Kc
    N := Nc
    g := g
    need := l2welNeed
    need_poly := hNeed
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hb0,hb1,hb2,hb3,hb4,hb5⟩ := l2welLib_get hInst
  obtain ⟨pr,bt,lt,src,r₀,D,aPtr,bPtr,reqPtr,offPtr,hP⟩ := l2welPanels_unpack hPre
  obtain ⟨c,E,s,p,lo,K,cr,cfr,cpr,clay,csrc,cD,cw,ccop,hK,I,F,hpre,l2,l4,l5,hcells,hid⟩ :=
    hDec hP hOk
  have hd : d+1 < lim.depth := by have := hOk.depth; simp only [l2welNeed] at this; omega
  have hR := hBody (P := P) (d := d) (b := base) (σ := ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩) (r := live)
    c E hb1 hb2 hb3 hb4 hb5 hd I F hpre (by rw [cr]; exact l2) (by rw [cr]; exact l4)
    (by rw [cr]; exact l5)
  obtain ⟨σ',t,live',hExec,ht,hOut⟩ := hR
  have hPG : PlanGood x hp plan ps.pairC := hP.1.1.2.2.1
  have hPO : L2WPlanOut x hp hn source plan D := by
    obtain ⟨-,-,-,-,-,-,⟨-,-,-,hPan,-⟩,-⟩ := hP
    rcases hPan with h0|⟨inst,hW,hG,-⟩
    · exact Or.inl h0
    · exact Or.inr ⟨inst,hW,hG⟩
  have hTime := hC x hp hn source plan D hPG hPO
  have hBT := l2welBodyTime_le c K
  have ht' : c.t = D.length := by rw [L2welCfg.t,cD]
  have hDT : l2welDTime c.D = l2welDTime D := by rw [cD]
  rw [ccop,ht',hDT] at hBT
  obtain ⟨o0,oseg,ospan,olow,olive,ojobs⟩ := hOut
  have hLfr : c.fr ≤ c.L := by unfold L2welCfg.L L2welCfg.src2 L2welCfg.G; omega
  refine ⟨_,by simpa using hb0,σ',t,live',c.L+2*c.sigma,c.L+2*c.sigma+8,?_,hExec,o0,by omega,
    by omega,by omega,?_,?_,?_,?_⟩
  · have : t ≤ 12*mid x hp+10*(11*mid x hp+1)+60*l2Copies x hp plan+60*D.length+1200+l2welDTime D := by
      omega
    exact this.trans hTime
  · simpa using oseg 0 (by simp)
  · have := ospan 0 (le_refl _) (by norm_num); simpa using this
  · intro z hz; rw [olow z (by omega)]
  · exact hPost hP c E cr cfr cpr clay csrc cD cw hid ⟨o0,oseg,ospan,olow,olive,ojobs⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitListsWalkFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: list and register facts of the walk
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## Lists -/

theorem l2wel_getD_map {α : Type*} (D : List α) (f : α → ℕ) (j : ℕ) (hj : j < D.length) :
    (D.map f).getD j 0 = f D[j] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

theorem l2wel_drop_sum {α : Type*} (D : List α) (f : α → ℕ) (j : ℕ) (hj : j < D.length) :
    ((D.drop j).map f).sum = f D[j]+((D.drop (j+1)).map f).sum := by
  rw [List.drop_eq_getElem_cons hj,List.map_cons,List.sum_cons]

theorem l2wel_drop_le {α : Type*} (D : List α) (f : α → ℕ) (j : ℕ) :
    ((D.drop j).map f).sum ≤ (D.map f).sum := by
  exact ((List.drop_sublist j D).map f).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem l2wel_drop_mono {α : Type*} (D : List α) (f : α → ℕ) {i j : ℕ} (h : i ≤ j) :
    ((D.drop j).map f).sum ≤ ((D.drop i).map f).sum := by
  obtain ⟨e,rfl⟩ : ∃ e, j = i+e := ⟨j-i,by omega⟩
  rw [← List.drop_drop]
  exact l2wel_drop_le _ f e

theorem l2wel_len_le {M k : ℕ} (D : List (L2WJob M k)) (h : ∀ J ∈ D, 1 ≤ l2weCnt J) :
    D.length ≤ (D.map l2weCnt).sum := by
  induction D with
  | nil => simp
  | cons J D ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have h1 := h J (by simp)
    have h2 := ih (fun J' hJ' => h J' (by simp [hJ']))
    omega

namespace L2welCfg

variable {Mm k : ℕ} (c : L2welCfg Mm k)

theorem cnt_eq (j : ℕ) (hj : j < c.t) : l2weCnt c.D[j] = c.nrF j*c.ncF j := by
  unfold nrF ncF l2welNr l2welNc
  rw [l2wel_getD_map _ _ _ hj,l2wel_getD_map _ _ _ hj]
  rfl

theorem cntD_eq (j : ℕ) (hj : j < c.t) : (c.D.map l2weCnt).getD j 0 = c.nrF j*c.ncF j := by
  rw [l2wel_getD_map _ _ _ hj]; exact c.cnt_eq j hj

theorem dep_eq (j : ℕ) (hj : j < c.t) : c.D[j].depth = c.depF j := by
  unfold depF; rw [l2wel_getD_map _ _ _ hj]

theorem blk_eq (w j : ℕ) (hj : j < c.t) :
    l2weBlk w c.D[j] = c.nrF j*c.ncF j+6+l2weBits w (c.depF j)+l2weSpan (c.depF j) := by
  unfold l2weBlk; rw [c.cnt_eq j hj,c.dep_eq j hj]

theorem offPtr_eq (j : ℕ) (hj : j < c.t) : c.offPtr j = c.reqPtr j+c.nrF j*c.ncF j := by
  unfold offPtr; rw [c.cntD_eq j hj]

theorem cnt_drop (j : ℕ) (hj : j < c.t) :
    ((c.D.drop j).map l2weCnt).sum = c.nrF j*c.ncF j+((c.D.drop (j+1)).map l2weCnt).sum := by
  rw [l2wel_drop_sum _ _ _ hj,c.cnt_eq j hj]

theorem blk_drop (w j : ℕ) (hj : j < c.t) :
    ((c.D.drop j).map (l2weBlk w)).sum =
      c.nrF j*c.ncF j+6+l2weBits w (c.depF j)+l2weSpan (c.depF j)+c.accF w j := by
  rw [l2wel_drop_sum _ _ _ hj,c.blk_eq w j hj]; rfl

/-- The fresh lists of job `j` end where those of job `j-1` start. -/
theorem reqPtr_end (j : ℕ) (hj : j < c.t) :
    c.reqPtr j+2*(c.nrF j*c.ncF j) = c.L+2*((c.D.drop j).map l2weCnt).sum := by
  unfold reqPtr; rw [c.cnt_drop j hj]; ring

theorem reqPtr_le (j : ℕ) (hj : j < c.t) : c.reqPtr j+2*(c.nrF j*c.ncF j) ≤ c.L+2*c.sigma := by
  rw [c.reqPtr_end j hj]
  have := l2wel_drop_le c.D l2weCnt j
  unfold sigma; omega

theorem reqPtr_ge (j : ℕ) : c.L ≤ c.reqPtr j := by unfold reqPtr; omega

theorem reqPtr_lt {i j : ℕ} (hij : i < j) (hj : j < c.t) :
    c.reqPtr j+2*(c.nrF j*c.ncF j) ≤ c.reqPtr i := by
  rw [c.reqPtr_end j hj]
  unfold reqPtr
  have := l2wel_drop_mono c.D l2weCnt (show i+1 ≤ j by omega)
  omega

theorem acc_le (w j : ℕ) (hj : j < c.t) :
    c.accF w j+(c.nrF j*c.ncF j+6+l2weBits w (c.depF j)+l2weSpan (c.depF j)) ≤ (c.D.map (l2weBlk w)).sum := by
  have h1 := c.blk_drop w j hj
  have h2 := l2wel_drop_le c.D (l2weBlk w) j
  omega

theorem cnt_le_sigma (j : ℕ) (hj : j < c.t) : c.nrF j*c.ncF j ≤ c.sigma := by
  have h1 := c.cnt_drop j hj
  have h2 := l2wel_drop_le c.D l2weCnt j
  unfold sigma; omega

theorem t_le_sigma (h : ∀ j < c.t, 0 < c.nrF j ∧ 0 < c.ncF j) : c.t ≤ c.sigma := by
  unfold sigma t
  have : ∀ J ∈ c.D, 1 ≤ l2weCnt J := by
    intro J hJ
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hJ
    rw [c.cnt_eq j hj]
    obtain ⟨a,b⟩ := h j hj
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  clear h
  exact l2wel_len_le c.D this

theorem L_eq : c.L = c.fr+c.copies+5+4*c.t := by unfold L src2 G; omega

end L2welCfg

/-! ## Registers -/

/-- The registers of the walk: `Regs`, `cur` and `acc`. -/
def L2welRg {Mm k : ℕ} (c : L2welCfg Mm k) (cur acc : ℕ) (σ : State) : Prop :=
  c.Regs σ ∧ σ.loc 28 = (cur : ℤ) ∧ σ.loc 31 = (acc : ℤ)

theorem L2welCfg.Regs.of {Mm k : ℕ} {c : L2welCfg Mm k} {σ σ' : State} (h : c.Regs σ)
    (hl : ∀ y, y < 31 → y ≠ 9 → y ≠ 10 → y ≠ 12 → y ≠ 13 → y ≠ 15 → y ≠ 16 → y ≠ 19 → y ≠ 20 →
      y ≠ 23 → y ≠ 24 → y ≠ 25 → y ≠ 28 → σ'.loc y = σ.loc y) : c.Regs σ' := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h11,h14,h17,h18,h21,h22,h26,h27,h29,h30⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hl 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1
  · rw [hl 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2
  · rw [hl 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3
  · rw [hl 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h4
  · rw [hl 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h5
  · rw [hl 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h6
  · rw [hl 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h7
  · rw [hl 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h8
  · rw [hl 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h11
  · rw [hl 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14
  · rw [hl 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h17
  · rw [hl 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h18
  · rw [hl 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h21
  · rw [hl 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h22
  · rw [hl 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h26
  · rw [hl 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h27
  · rw [hl 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h29
  · rw [hl 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h30

/-- Setting a register `x ≥ 32` or `x = 25` keeps `Regs`, `cur` and `acc`. -/
theorem L2welRg.upd {Mm k : ℕ} {c : L2welCfg Mm k} {cur acc : ℕ} {σ σ' : State} {x : ℕ}
    (h : L2welRg c cur acc σ) (hx : x = 25 ∨ 32 ≤ x) (hl : ∀ y, y ≠ x → σ'.loc y = σ.loc y) :
    L2welRg c cur acc σ' := by
  obtain ⟨hR,h28,h31⟩ := h
  refine ⟨hR.of fun y hy _ _ _ _ _ _ _ _ _ _ h25 _ => hl y (by omega),?_,?_⟩
  · rw [hl 28 (by omega)]; exact h28
  · rw [hl 31 (by omega)]; exact h31

theorem L2welRg.loc {Mm k : ℕ} {c : L2welCfg Mm k} {cur acc : ℕ} {σ σ' : State}
    (h : L2welRg c cur acc σ) (hl : σ'.loc = σ.loc) : L2welRg c cur acc σ' := by
  obtain ⟨hR,h28,h31⟩ := h
  exact ⟨hR.of fun y _ _ _ _ _ _ _ _ _ _ _ _ _ => by rw [hl],by rw [hl]; exact h28,by rw [hl]; exact h31⟩

/-- `L2welInv` ignores register `32`. -/
theorem L2welInv.upd32 {Mm k : ℕ} {c : L2welCfg Mm k} {w : ℕ} {μ0 : ℕ → ℤ} {live0 : Set ℤ}
    {off req : ℕ → ℕ → ℤ} {i : ℕ} {σ : State} {r : Set ℤ} (z : ℤ)
    (h : L2welInv c w μ0 live0 off req i σ r) :
    L2welInv c w μ0 live0 off req i { σ with loc := Function.update σ.loc 32 z } r := by
  obtain ⟨hR,h28,h31,rest⟩ := h
  refine ⟨hR.of fun y hy _ _ _ _ _ _ _ _ _ _ _ _ => by simp [Function.update_apply,show y ≠ 32 by omega],
    by simp [Function.update_apply,h28],by simp [Function.update_apply,h31],rest⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitTilesMeta` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: generic arena words

The 51 packed metadata words of any fitting arena lie in `[-end, end]`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2et_chain (p : SelectorTileArena) :
    p.start ≤ p.leftCoef ∧ p.leftCoef ≤ p.rightCoef ∧ p.rightCoef ≤ p.outCoef ∧
    p.outCoef ≤ p.metadata.start ∧ p.metadata.start ≤ p.leftInput ∧
    p.leftInput ≤ p.rightInput ∧ p.rightInput ≤ p.leftWork ∧ p.leftWork ≤ p.rightWork ∧
    p.rightWork ≤ p.products ∧ p.products ≤ p.outputWork ∧ p.outputWork ≤ p.power ∧
    p.power ≤ p.space ∧ p.space ≤ p.offset ∧ p.offset ≤ p.stack ∧ p.stack ≤ p.records ∧
    p.records ≤ p.endAddress := by
  simp only [SelectorTileArena.leftCoef,SelectorTileArena.rightCoef,SelectorTileArena.outCoef,
    SelectorTileArena.metadata,SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit,
    SelectorTileArena.rightInput,SelectorTileArena.leftWork,SelectorTileArena.rightWork,
    SelectorTileArena.products,SelectorTileArena.outputWork,SelectorTileArena.power,
    SelectorTileArena.space,SelectorTileArena.offset,SelectorTileArena.stack,
    SelectorTileArena.records,SelectorTileArena.endAddress]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem l2et_traceOffset_le (a b n : ℕ) : selectorTraceOffset a b n ≤ selectorTraceSpace a b n := by
  cases n with
  | zero => simp [selectorTraceOffset]
  | succ n => simp only [selectorTraceOffset,selectorTraceSpace]; omega


set_option maxHeartbeats 2000000 in
/-- Every packed metadata word lies in `[-end, end]`. -/
theorem l2et_meta_bound {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    ∀ z ∈ p.packedMetadata h, -(p.endAddress : ℤ) ≤ z ∧ z ≤ p.endAddress := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := l2et_chain p
  have eL : (p.leftPhase h).outputStart ≤ p.rightWork := by
    change p.leftWork+selectorTraceOffset p.rank p.leftWidth p.depth ≤
      p.leftWork+selectorTraceSpace p.rank p.leftWidth p.depth
    have := l2et_traceOffset_le p.rank p.leftWidth p.depth; omega
  have eR : (p.rightPhase h).outputStart ≤ p.products := by
    change p.rightWork+selectorTraceOffset p.rank p.rightWidth p.depth ≤
      p.rightWork+selectorTraceSpace p.rank p.rightWidth p.depth
    have := l2et_traceOffset_le p.rank p.rightWidth p.depth; omega
  have hPow : p.products+p.rank^p.depth = p.outputWork := rfl
  have hWid : p.leftWidth+p.rightWidth+p.outWidth+p.rank ≤ p.endAddress := by
    unfold SelectorTileArena.endAddress; omega
  have hDep : p.depth ≤ p.space := by unfold SelectorTileArena.space; omega
  have hRec : p.stack+6 ≤ p.records := by unfold SelectorTileArena.records; omega
  have hZ : p.zero = p.start := rfl
  have hT : p.temp = p.start+1 := rfl
  have hLC : p.leftCoef = p.start+2 := rfl
  have hMS : p.leftInput = p.metadata.start+51 := rfl
  have cL : (p.leftConfig h).temp = (p.temp : ℤ) ∧ (p.leftConfig h).depth = p.depth ∧
      (p.leftConfig h).stack = (p.stack : ℤ) ∧ (p.leftConfig h).space = (p.space : ℤ) ∧
      (p.leftConfig h).offset = (p.offset : ℤ) ∧ (p.leftConfig h).coefficient = (p.leftCoef : ℤ) ∧
      (p.leftConfig h).zero = (p.zero : ℤ) ∧ (p.leftConfig h).power = (p.power : ℤ) ∧
      (p.leftConfig h).records = (p.records : ℤ) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have cR : (p.rightConfig h).temp = (p.temp : ℤ) ∧ (p.rightConfig h).depth = p.depth ∧
      (p.rightConfig h).stack = (p.stack : ℤ) ∧ (p.rightConfig h).space = (p.space : ℤ) ∧
      (p.rightConfig h).offset = (p.offset : ℤ) ∧ (p.rightConfig h).coefficient = (p.rightCoef : ℤ) ∧
      (p.rightConfig h).zero = (p.zero : ℤ) ∧ (p.rightConfig h).power = (p.power : ℤ) ∧
      (p.rightConfig h).records = (p.records : ℤ) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have cO : (p.outputConfig h).temp = (p.temp : ℤ) ∧ (p.outputConfig h).depth = p.depth ∧
      (p.outputConfig h).stack = (p.stack : ℤ) ∧ (p.outputConfig h).space = (p.space : ℤ) ∧
      (p.outputConfig h).offset = (p.offset : ℤ) ∧ (p.outputConfig h).coefficient = (p.outCoef : ℤ) ∧
      (p.outputConfig h).zero = (p.zero : ℤ) ∧ (p.outputConfig h).power = (p.power : ℤ) ∧
      (p.outputConfig h).records = (p.records : ℤ) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hJ : (p.rank : ℤ)^p.depth ≤ p.endAddress := by exact_mod_cast (show p.rank^p.depth ≤ p.endAddress by omega)
  have hJ0 : (0 : ℤ) ≤ (p.rank : ℤ)^p.depth := by positivity
  obtain ⟨l1,l2,l3,l4,l5,l6,l7,l8,l9⟩ := cL
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8,r9⟩ := cR
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8,o9⟩ := cO
  simp only [SelectorTileArena.packedMetadata,SelectorTileArena.leftHeader,SelectorTileArena.rightHeader,
    SelectorTileArena.productsHeader,SelectorTileArena.outputHeader,
    SelectorGeneratorConfig.descriptorWithPointer,SelectorGeneratorConfig.descriptor,
    selectorProductDescriptorWords,List.forall_mem_append,List.forall_mem_cons,
    l1,l2,l3,l4,l5,l6,l7,l8,l9,r1,r2,r3,r4,r5,r6,r7,r8,r9,o1,o2,o3,o4,o5,o6,o7,o8,o9,
    SelectorTileMetadataLayout.leftPointer,SelectorTileMetadataLayout.rightPointer,
    SelectorTileMetadataLayout.outputPointer,and_true]
  repeat' apply And.intro
  all_goals (try rw [o1]); all_goals (try rw [o2]); all_goals (try rw [o3]); all_goals (try rw [o4])
  all_goals (try rw [o5]); all_goals (try rw [o6]); all_goals (try rw [o7]); all_goals (try rw [o8])
  all_goals (try rw [o9]); all_goals (try rw [r6]); all_goals (try rw [l6])
  all_goals (try intro x hx; simp at hx)
  all_goals push_cast
  all_goals omega

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2et_meta_bound

end

/-! ### merged from `FrontierL2_Build_EmitTilesCells` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: the cells and words of one placed job

For `J = l2etJob h` (ids `P`, scatter descriptor `P+c`, division table `P+c+6`, arena at
`st = P+c+6+bits`), every read, prepared, descriptor and data cell is in the descriptor row, in
`[P, P+c+6)`, an offsets cell `ofs+tgt i`, or the arena; and every descriptor word is signed.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Cells

variable {w d nr nc c R stage ofs P bits : ℕ} {A B : ℕ → ℕ → ℤ} {tgt : ℕ → ℕ}

theorem l2et_rowWords_length (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) :
    (l2etJob h).rowWords.length = 11 := rfl

theorem l2et_arena_ranges (st d : ℕ) :
    let p := l2weArena st d
    p.start = st ∧ p.leftCoef = st+2 ∧ p.leftInput = p.metadata.start+51 ∧
      p.rightInput = p.leftInput+p.leftWidth^d ∧ p.leftWork = p.rightInput+p.rightWidth^d ∧
      p.leftWork ≤ p.endAddress ∧ st+2 ≤ p.metadata.start := by
  intro p
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := l2et_chain p
  refine ⟨rfl,rfl,rfl,rfl,rfl,by omega,?_⟩
  have : p.start ≤ p.leftCoef := h0
  have e : p.leftCoef = st+2 := rfl
  omega

/-- Read cells of the placed job. -/
theorem l2et_readCell (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) (row z : ℤ)
    (hz : (l2etJob h).ReadCell row z) :
    (row ≤ z ∧ z < row+11) ∨ ((P : ℤ) ≤ z ∧ z < (P : ℤ)+c+6) ∨ (∃ i < c, z = (ofs : ℤ)+(tgt i : ℤ)) ∨
      (((P+c+6+bits : ℕ) : ℤ) ≤ z ∧ z < ((l2weArena (P+c+6+bits) d).leftWork : ℤ)) := by
  obtain ⟨hMeta,hL,hR,hO,hIL,hIR⟩ := (l2etJob h).p.prepared_input_ranges (l2etJob h).h
  have hs : (l2etJob h).p.start = P+c+6+bits := rfl
  have hlw : (l2etJob h).p.leftWork = (l2weArena (P+c+6+bits) d).leftWork := rfl
  have hA (x : ℕ) (hx : (l2etJob h).p.start ≤ x ∧ x < (l2etJob h).p.leftWork) :
      (((P+c+6+bits : ℕ) : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) < ((l2weArena (P+c+6+bits) d).leftWork : ℤ)) := by
    rw [hs,hlw] at hx; exact ⟨by exact_mod_cast hx.1,by exact_mod_cast hx.2⟩
  cases hz with
  | descriptor i =>
    have hi : i.val < 11 := i.isLt.trans_le (l2et_rowWords_length h).le
    left; omega
  | metadata i => right; right; right; have := hA _ (hMeta i); push_cast at this ⊢; exact this
  | coefL i j => right; right; right; have := hA _ (hL i j); push_cast at this ⊢; exact this
  | coefR i j => right; right; right; have := hA _ (hR i j); push_cast at this ⊢; exact this
  | coefO i j => right; right; right; have := hA _ (hO i j); push_cast at this ⊢; exact this
  | inputL x hx => right; right; right; exact hA x (hIL x hx)
  | inputR x hx => right; right; right; exact hA x (hIR x hx)
  | ids j hj =>
    change j < c at hj
    right; left; change (P : ℤ) ≤ (P : ℤ)+(j : ℤ) ∧ (P : ℤ)+(j : ℤ) < (P : ℤ)+c+6; omega
  | offsets j hj =>
    change j < c at hj
    right; right; left; exact ⟨j,hj,rfl⟩
  | scatter k =>
    have := k.isLt
    right; left; change (P : ℤ) ≤ ((P+c : ℕ) : ℤ)+(k.val : ℤ) ∧ ((P+c : ℕ) : ℤ)+(k.val : ℤ) < (P : ℤ)+c+6
    push_cast; omega

/-- Prepared cells of the placed job. -/
theorem l2et_prepCell (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) (row z : ℕ)
    (hz : z ∈ h2PreparedCells (l2etJob h) row) :
    (row ≤ z ∧ z < row+11) ∨ (P ≤ z ∧ z < P+c+6) ∨ (∃ i < c, z = ofs+tgt i) ∨
      (P+c+6+bits ≤ z ∧ z < (l2weArena (P+c+6+bits) d).leftWork) := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges (P+c+6+bits) d
  have eE : (l2etJob h).p.endAddress = (l2weArena (P+c+6+bits) d).endAddress := rfl
  have eMS : (l2etJob h).p.metadata.start = (l2weArena (P+c+6+bits) d).metadata.start := rfl
  have eLC : (l2etJob h).p.leftCoef = (l2weArena (P+c+6+bits) d).leftCoef := rfl
  have eLI : (l2etJob h).p.leftInput = (l2weArena (P+c+6+bits) d).leftInput := rfl
  have eRI : (l2etJob h).p.rightInput = (l2weArena (P+c+6+bits) d).rightInput := rfl
  have eLW : (l2etJob h).p.leftWork = (l2weArena (P+c+6+bits) d).leftWork := rfl
  have eLD : (l2etJob h).p.leftWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD : (l2etJob h).p.rightWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have eLD' : (l2weArena (P+c+6+bits) d).leftWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD' : (l2weArena (P+c+6+bits) d).rightWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have hML := (l2etJob h).p.packedMetadata_length (l2etJob h).h
  have hCE := (l2etJob h).p.coefficientWords_end (l2etJob h).F
  have hp : (l2etJob h).p = l2weArena (P+c+6+bits) d := rfl
  have hdesc : (l2etJob h).scatter.desc.toNat = P+c := by
    change (((P+c : ℕ) : ℤ)).toNat = P+c; simp
  have hsw : (l2etJob h).scatterWords.length = 6 := rfl
  have hrw := l2et_rowWords_length h
  simp only [h2PreparedCells,Set.mem_union,Set.mem_setOf_eq,hML,hrw,hdesc,hsw] at hz
  rcases hz with ((((((hz|hz)|hz)|hz)|hz)|hz)|hz)
  · left; omega
  · right; right; right; omega
  · right; right; right; omega
  · right; left; omega
  · right; right; right; omega
  · right; right; right; omega
  · obtain ⟨j,hj,hj'|hj'⟩ := hz
    · change j < c at hj
      change z = ((P : ℤ)+(j : ℤ)).toNat at hj'
      right; left; omega
    · change j < c at hj
      change z = ((ofs : ℤ)+(tgt j : ℤ)).toNat at hj'
      right; right; left; exact ⟨j,hj,by omega⟩

/-- Descriptor cells of the placed job. -/
theorem l2et_descCell (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) (row z : ℕ)
    (hz : z ∈ h2QDescCells (l2etJob h) row) :
    (row ≤ z ∧ z < row+11) ∨ (P+c ≤ z ∧ z < P+c+6) ∨
      (P+c+6+bits ≤ z ∧ z < (l2weArena (P+c+6+bits) d).leftInput) := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges (P+c+6+bits) d
  have eE : (l2etJob h).p.endAddress = (l2weArena (P+c+6+bits) d).endAddress := rfl
  have eMS : (l2etJob h).p.metadata.start = (l2weArena (P+c+6+bits) d).metadata.start := rfl
  have eLC : (l2etJob h).p.leftCoef = (l2weArena (P+c+6+bits) d).leftCoef := rfl
  have eLI : (l2etJob h).p.leftInput = (l2weArena (P+c+6+bits) d).leftInput := rfl
  have eRI : (l2etJob h).p.rightInput = (l2weArena (P+c+6+bits) d).rightInput := rfl
  have eLW : (l2etJob h).p.leftWork = (l2weArena (P+c+6+bits) d).leftWork := rfl
  have eLD : (l2etJob h).p.leftWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD : (l2etJob h).p.rightWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have eLD' : (l2weArena (P+c+6+bits) d).leftWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD' : (l2weArena (P+c+6+bits) d).rightWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have hML := (l2etJob h).p.packedMetadata_length (l2etJob h).h
  have hCE := (l2etJob h).p.coefficientWords_end (l2etJob h).F
  have hp : (l2etJob h).p = l2weArena (P+c+6+bits) d := rfl
  have hdesc : (l2etJob h).scatter.desc.toNat = P+c := by
    change (((P+c : ℕ) : ℤ)).toNat = P+c; simp
  have hsw : (l2etJob h).scatterWords.length = 6 := rfl
  have hrw := l2et_rowWords_length h
  simp only [h2QDescCells,Set.mem_union,Set.mem_setOf_eq,hML,hrw,hdesc,hsw] at hz
  rcases hz with (((hz|hz)|hz)|hz)
  · left; omega
  · right; right; omega
  · right; right; omega
  · right; left; omega

/-- Data cells of the placed job. -/
theorem l2et_dataCell (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) (z : ℕ)
    (hz : z ∈ h2QDataCells (l2etJob h)) :
    ((l2weArena (P+c+6+bits) d).leftInput ≤ z ∧ z < (l2weArena (P+c+6+bits) d).leftWork) ∨
      (P ≤ z ∧ z < P+c) ∨ (∃ i < c, z = ofs+tgt i) := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges (P+c+6+bits) d
  have eE : (l2etJob h).p.endAddress = (l2weArena (P+c+6+bits) d).endAddress := rfl
  have eMS : (l2etJob h).p.metadata.start = (l2weArena (P+c+6+bits) d).metadata.start := rfl
  have eLC : (l2etJob h).p.leftCoef = (l2weArena (P+c+6+bits) d).leftCoef := rfl
  have eLI : (l2etJob h).p.leftInput = (l2weArena (P+c+6+bits) d).leftInput := rfl
  have eRI : (l2etJob h).p.rightInput = (l2weArena (P+c+6+bits) d).rightInput := rfl
  have eLW : (l2etJob h).p.leftWork = (l2weArena (P+c+6+bits) d).leftWork := rfl
  have eLD : (l2etJob h).p.leftWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD : (l2etJob h).p.rightWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have eLD' : (l2weArena (P+c+6+bits) d).leftWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD' : (l2weArena (P+c+6+bits) d).rightWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have hp : (l2etJob h).p = l2weArena (P+c+6+bits) d := rfl
  simp only [h2QDataCells,Set.mem_union,Set.mem_setOf_eq] at hz
  rcases hz with ((hz|hz)|hz)
  · left; omega
  · left; omega
  · obtain ⟨j,hj,hj'|hj'⟩ := hz
    · change j < c at hj
      change z = ((P : ℤ)+(j : ℤ)).toNat at hj'
      right; left; omega
    · change j < c at hj
      change z = ((ofs : ℤ)+(tgt j : ℤ)).toNat at hj'
      right; right; exact ⟨j,hj,by omega⟩

/-- The job cells (`h2JobCells` clause) of the placed job. -/
theorem l2et_jobCell (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) (row z : ℤ)
    (hz : (l2etJob h).ReadCell row z ∨
      (((l2etJob h).p.start : ℤ) ≤ z ∧ z ≤ (l2etJob h).p.endAddress) ∨
      ((l2etJob h).b.state ≤ z ∧ 128 ≤ z ∧ z < (l2etJob h).b.results+(l2etJob h).b.count) ∨
      ((l2etJob h).d.table ≤ z ∧ z < (l2etJob h).d.table+(l2etJob h).d.bits) ∨
      (∃ i < (l2etJob h).b.count, z = (l2etJob h).b.source i)) :
    (row ≤ z ∧ z < row+11) ∨ ((128 : ℤ) ≤ z ∧ z < (R : ℤ)+2*c) ∨ (∃ i < c, z = (ofs : ℤ)+(tgt i : ℤ)) ∨
      ((P : ℤ) ≤ z ∧ z ≤ ((l2weArena (P+c+6+bits) d).endAddress : ℤ)) := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges (P+c+6+bits) d
  have eE : (l2etJob h).p.endAddress = (l2weArena (P+c+6+bits) d).endAddress := rfl
  have eMS : (l2etJob h).p.metadata.start = (l2weArena (P+c+6+bits) d).metadata.start := rfl
  have eLC : (l2etJob h).p.leftCoef = (l2weArena (P+c+6+bits) d).leftCoef := rfl
  have eLI : (l2etJob h).p.leftInput = (l2weArena (P+c+6+bits) d).leftInput := rfl
  have eRI : (l2etJob h).p.rightInput = (l2weArena (P+c+6+bits) d).rightInput := rfl
  have eLW : (l2etJob h).p.leftWork = (l2weArena (P+c+6+bits) d).leftWork := rfl
  have eLD : (l2etJob h).p.leftWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD : (l2etJob h).p.rightWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have eLD' : (l2weArena (P+c+6+bits) d).leftWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD' : (l2weArena (P+c+6+bits) d).rightWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have r5' : ((l2weArena (P+c+6+bits) d).leftWork : ℤ) ≤ (l2weArena (P+c+6+bits) d).endAddress := by
    exact_mod_cast r5
  rcases hz with hz|hz|hz|hz|hz
  · rcases l2et_readCell h row z hz with hz|hz|hz|hz
    · left; exact hz
    · right; right; right; push_cast at hz ⊢; omega
    · right; right; left; exact hz
    · right; right; right; push_cast at hz ⊢; omega
  · right; right; right
    change ((P+c+6+bits : ℕ) : ℤ) ≤ z ∧ _ at hz
    push_cast at hz; omega
  · right; left
    change (65 : ℤ) ≤ z ∧ 128 ≤ z ∧ z < ((R+c : ℕ) : ℤ)+(c : ℤ) at hz
    push_cast at hz; omega
  · right; right; right
    change ((P+c+6 : ℕ) : ℤ) ≤ z ∧ z < ((P+c+6 : ℕ) : ℤ)+(bits : ℤ) at hz
    push_cast at hz ⊢
    have : ((P+c+6+bits : ℕ) : ℤ) ≤ (l2weArena (P+c+6+bits) d).endAddress := by
      exact_mod_cast (l2weArena (P+c+6+bits) d).start_le_endAddress
    push_cast at this
    omega
  · right; right; right
    obtain ⟨i,-,rfl⟩ := hz
    obtain ⟨s1,s2⟩ := l2et_src_bounds (P+c+6+bits) d nc i
    obtain ⟨-,-,-,-,-,h6,-⟩ := l2et_arena_chain (P+c+6+bits) d
    change (P : ℤ) ≤ ((l2etSrc (P+c+6+bits) d nc i : ℕ) : ℤ) ∧
      ((l2etSrc (P+c+6+bits) d nc i : ℕ) : ℤ) ≤ ((l2weArena (P+c+6+bits) d).endAddress : ℤ)
    constructor
    · have : P ≤ (l2weArena (P+c+6+bits) d).outputWork := by omega
      exact_mod_cast this.trans s1
    · exact_mod_cast s2.le


theorem l2et_coefWords (st d : ℕ) :
    (l2weArena st d).coefficientWords l2wAction.formula = l2wAction.words := rfl

/-- The shape scalars of the arena are below its end. -/
theorem l2et_shape_le (st d : ℕ) :
    let p := l2weArena st d
    p.depth ≤ p.endAddress ∧ p.rows ≤ p.endAddress ∧ p.inner ≤ p.endAddress ∧
      p.cols ≤ p.endAddress ∧ p.rank ≤ p.endAddress := by
  intro p
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := l2et_chain p
  have hWid : p.leftWidth+p.rightWidth+p.outWidth+p.rank ≤ p.endAddress := by
    unfold SelectorTileArena.endAddress; omega
  have hDep : p.depth ≤ p.space := by unfold SelectorTileArena.space; omega
  have e1 : p.rows ≤ p.leftWidth := Nat.le_mul_of_pos_right _ l2wAction_inner_pos
  have e2 : p.inner ≤ p.rightWidth := Nat.le_mul_of_pos_right _ l2wAction_cols_pos
  have e3 : p.cols ≤ p.rightWidth := Nat.le_mul_of_pos_left _ l2wAction_inner_pos
  refine ⟨by omega,by omega,by omega,by omega,by omega⟩

/-- The descriptor words of the placed job are signed. -/
theorem l2et_descWords (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt)
    (hDiv : l2weDiv d < 2^(w-1)) (hCoef : ∀ z ∈ l2wAction.words, h2QSigned w z) :
    ∀ z ∈ h2QDescWords (l2etJob h), h2QSigned w z := by
  obtain ⟨e1,e2⟩ := h.endN
  obtain ⟨a,b,e,f⟩ := h.lin
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges (P+c+6+bits) d
  have eE : (l2etJob h).p.endAddress = (l2weArena (P+c+6+bits) d).endAddress := rfl
  have eMS : (l2etJob h).p.metadata.start = (l2weArena (P+c+6+bits) d).metadata.start := rfl
  have eLC : (l2etJob h).p.leftCoef = (l2weArena (P+c+6+bits) d).leftCoef := rfl
  have eLI : (l2etJob h).p.leftInput = (l2weArena (P+c+6+bits) d).leftInput := rfl
  have eRI : (l2etJob h).p.rightInput = (l2weArena (P+c+6+bits) d).rightInput := rfl
  have eLW : (l2etJob h).p.leftWork = (l2weArena (P+c+6+bits) d).leftWork := rfl
  have eLD : (l2etJob h).p.leftWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD : (l2etJob h).p.rightWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have eLD' : (l2weArena (P+c+6+bits) d).leftWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD' : (l2weArena (P+c+6+bits) d).rightWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have hE : ((l2weArena (P+c+6+bits) d).endAddress : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast e2
  have hD : ((l2weDiv d : ℕ) : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast hDiv
  have hP0 : (0 : ℤ) < (2 : ℤ)^(w-1) := by positivity
  have hms : (l2weArena (P+c+6+bits) d).metadata.start ≤ (l2weArena (P+c+6+bits) d).endAddress := by
    omega
  intro z hz
  simp only [h2QDescWords,List.mem_append] at hz
  rcases hz with ((hz|hz)|hz)|hz
  · change z ∈ [((l2weArena (P+c+6+bits) d).metadata.start : ℤ),(P : ℤ),(ofs : ℤ),0,(R : ℤ),
      ((R+c : ℕ) : ℤ),(c : ℤ),((l2weDiv d : ℕ) : ℤ),(bits : ℤ),((P+c+6 : ℕ) : ℤ),((P+c : ℕ) : ℤ)+6] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      refine ⟨?_,?_⟩ <;> push_cast <;> omega
  · have := l2et_meta_bound (l2etJob h).p (l2etJob h).h z hz
    change -(((l2weArena (P+c+6+bits) d).endAddress : ℕ) : ℤ) ≤ z ∧ z ≤ _ at this
    exact ⟨by omega,by omega⟩
  · change z ∈ (l2weArena (P+c+6+bits) d).coefficientWords l2wAction.formula at hz
    rw [l2et_coefWords] at hz
    exact hCoef z hz
  · change z ∈ [(P : ℤ),((R+c : ℕ) : ℤ),(stage : ℤ),-(c : ℤ),-1,1] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨?_,?_⟩ <;> push_cast <;> omega

/-- The spec words of the placed job are signed. -/
theorem l2et_specWords (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt)
    (hDiv : l2weDiv d < 2^(w-1)) (row : ℕ) (hRow : row < 2^(w-1)) :
    ∀ z ∈ h2QSpecWords (l2etJob h) row 0, h2QSigned w z := by
  obtain ⟨e1,e2⟩ := h.endN
  obtain ⟨a,b,e,f⟩ := h.lin
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges (P+c+6+bits) d
  have eE : (l2etJob h).p.endAddress = (l2weArena (P+c+6+bits) d).endAddress := rfl
  have eMS : (l2etJob h).p.metadata.start = (l2weArena (P+c+6+bits) d).metadata.start := rfl
  have eLC : (l2etJob h).p.leftCoef = (l2weArena (P+c+6+bits) d).leftCoef := rfl
  have eLI : (l2etJob h).p.leftInput = (l2weArena (P+c+6+bits) d).leftInput := rfl
  have eRI : (l2etJob h).p.rightInput = (l2weArena (P+c+6+bits) d).rightInput := rfl
  have eLW : (l2etJob h).p.leftWork = (l2weArena (P+c+6+bits) d).leftWork := rfl
  have eLD : (l2etJob h).p.leftWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD : (l2etJob h).p.rightWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have eLD' : (l2weArena (P+c+6+bits) d).leftWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD' : (l2weArena (P+c+6+bits) d).rightWidth^(l2weArena (P+c+6+bits) d).depth =
    (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  obtain ⟨s1,s2,s3,s4,s5⟩ := l2et_shape_le (P+c+6+bits) d
  have hE : ((l2weArena (P+c+6+bits) d).endAddress : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast e2
  have hD : ((l2weDiv d : ℕ) : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast hDiv
  have hR : ((row : ℕ) : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast hRow
  have hP0 : (0 : ℤ) < (2 : ℤ)^(w-1) := by positivity
  have hms : (l2weArena (P+c+6+bits) d).metadata.start ≤ (l2weArena (P+c+6+bits) d).endAddress := by
    omega
  intro z hz
  change z ∈ [(row : ℤ),((l2weArena (P+c+6+bits) d).metadata.start : ℤ),(P : ℤ),(ofs : ℤ),0,(R : ℤ),
      ((R+c : ℕ) : ℤ),(c : ℤ),((l2weDiv d : ℕ) : ℤ),(bits : ℤ),((P+c+6 : ℕ) : ℤ),((P+c : ℕ) : ℤ)] ++
    [((l2weArena (P+c+6+bits) d).start : ℤ),((l2weArena (P+c+6+bits) d).depth : ℤ),
      ((l2weArena (P+c+6+bits) d).rows : ℤ),((l2weArena (P+c+6+bits) d).inner : ℤ),
      ((l2weArena (P+c+6+bits) d).cols : ℤ),((l2weArena (P+c+6+bits) d).rank : ℤ),((0 : ℕ) : ℤ),
      (stage : ℤ)] at hz
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    refine ⟨?_,?_⟩ <;> push_cast <;> omega

end Cells

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2et_jobCell
#print axioms APSPResearch.Frontier.l2et_specWords
#print axioms APSPResearch.Frontier.l2et_descWords

end

/-! ### merged from `FrontierL2_Build_EmitTilesData` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: one memory for all the data cells

The data cells of a job (both packed operands, the ids and the offsets) are indexed by
`L2ETCellT J`. If the cell addresses of all the jobs are injective, one memory (`Classical.choice`
over the address preimage) satisfies every job's `H2QDataReady`, and each of its words is `0` or a
cell value.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The data cells of a job. -/
abbrev L2ETCellT {w : ℕ} (J : SelectorTileScheduledJob w) : Type :=
  (Fin J.p.depth → Fin J.p.leftWidth) ⊕ (Fin J.p.depth → Fin J.p.rightWidth) ⊕
    Fin J.b.count ⊕ Fin J.b.count

/-- The address of a data cell. -/
def l2etAddr {w : ℕ} {J : SelectorTileScheduledJob w} : L2ETCellT J → ℕ
  | .inl u => J.p.leftInput+(finFunctionFinEquiv u).val
  | .inr (.inl u) => J.p.rightInput+(finFunctionFinEquiv u).val
  | .inr (.inr (.inl i)) => (J.ids+i.val).toNat
  | .inr (.inr (.inr i)) => (J.offsets+J.request i.val).toNat

/-- The value of a data cell. -/
def l2etCV {w : ℕ} {J : SelectorTileScheduledJob w} : L2ETCellT J → ℤ
  | .inl u => selectorTraceReadMatrices J.A J.B (Sum.inl u)
  | .inr (.inl u) => selectorTraceReadMatrices J.A J.B (Sum.inr u)
  | .inr (.inr (.inl i)) => J.request i.val
  | .inr (.inr (.inr i)) => J.offset i.val

open Classical in
/-- The memory of all data cells. -/
def l2etMu {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (a : ℕ) : ℤ :=
  if h : ∃ s : (Σ j : Fin total, L2ETCellT (jobs j)), l2etAddr s.2 = a then l2etCV (Classical.choose h).2
  else 0

theorem l2etMu_addr {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (hInj : ∀ s s' : (Σ j : Fin total, L2ETCellT (jobs j)), l2etAddr s.2 = l2etAddr s'.2 → s = s')
    (s : Σ j : Fin total, L2ETCellT (jobs j)) :
    l2etMu (total := total) jobs (l2etAddr s.2) = l2etCV s.2 := by
  have h : ∃ s' : (Σ j : Fin total, L2ETCellT (jobs j)), l2etAddr s'.2 = l2etAddr s.2 := ⟨s,rfl⟩
  unfold l2etMu
  rw [dif_pos h]
  rw [hInj _ _ (Classical.choose_spec h)]

theorem l2etMu_cases {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (a : ℕ) :
    l2etMu (total := total) jobs a = 0 ∨
      ∃ s : (Σ j : Fin total, L2ETCellT (jobs j)), l2etMu (total := total) jobs a = l2etCV s.2 := by
  unfold l2etMu
  split_ifs with h
  · exact Or.inr ⟨_,rfl⟩
  · exact Or.inl rfl

theorem l2etMu_ready {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (hInj : ∀ s s' : (Σ j : Fin total, L2ETCellT (jobs j)), l2etAddr s.2 = l2etAddr s'.2 → s = s')
    (j : ℕ) (hj : j < total) : H2QDataReady (jobs j) (l2etMu (total := total) jobs) := by
  have hM := l2etMu_addr jobs hInj
  refine ⟨fun u => hM ⟨⟨j,hj⟩,.inl u⟩,fun u => hM ⟨⟨j,hj⟩,.inr (.inl u)⟩,
    fun i hi => hM ⟨⟨j,hj⟩,.inr (.inr (.inl ⟨i,hi⟩))⟩,fun i hi => hM ⟨⟨j,hj⟩,.inr (.inr (.inr ⟨i,hi⟩))⟩⟩

/-! ## The data cells of a placed job -/

section Placed

variable {w d nr nc c R stage ofs P bits : ℕ} {A B : ℕ → ℕ → ℤ} {tgt : ℕ → ℕ}

theorem l2et_cellAddr (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) {J : SelectorTileScheduledJob w}
    (hJ : J = l2etJob h) (q : L2ETCellT J) :
    ((l2weArena (P+c+6+bits) d).leftInput ≤ l2etAddr q ∧
        l2etAddr q < (l2weArena (P+c+6+bits) d).leftWork) ∨
      (∃ i < c, l2etAddr q = P+i) ∨ (∃ i < c, l2etAddr q = ofs+tgt i) := by
  subst hJ
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges (P+c+6+bits) d
  rcases q with u | u | i | i
  · have hu : (finFunctionFinEquiv u).val < (l2weArena (P+c+6+bits) d).leftWidth^d := (finFunctionFinEquiv u).isLt
    left
    show (l2weArena (P+c+6+bits) d).leftInput ≤ (l2weArena (P+c+6+bits) d).leftInput+(finFunctionFinEquiv u).val ∧
      (l2weArena (P+c+6+bits) d).leftInput+(finFunctionFinEquiv u).val < (l2weArena (P+c+6+bits) d).leftWork
    omega
  · have hu : (finFunctionFinEquiv u).val < (l2weArena (P+c+6+bits) d).rightWidth^d := (finFunctionFinEquiv u).isLt
    left
    show (l2weArena (P+c+6+bits) d).leftInput ≤ (l2weArena (P+c+6+bits) d).rightInput+(finFunctionFinEquiv u).val ∧
      (l2weArena (P+c+6+bits) d).rightInput+(finFunctionFinEquiv u).val < (l2weArena (P+c+6+bits) d).leftWork
    omega
  · right; left
    exact ⟨i.val,i.isLt,by show ((P : ℤ)+(i.val : ℤ)).toNat = P+i.val; omega⟩
  · right; right
    exact ⟨i.val,i.isLt,by show ((ofs : ℤ)+(tgt i.val : ℤ)).toNat = ofs+tgt i.val; omega⟩

theorem l2et_cellInj (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) {J : SelectorTileScheduledJob w}
    (hJ : J = l2etJob h) (htgt : ∀ i < c, ∀ i' < c, tgt i = tgt i' → i = i') (q q' : L2ETCellT J)
    (he : l2etAddr q = l2etAddr q') : q = q' := by
  subst hJ
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges (P+c+6+bits) d
  obtain ⟨a,b,e,f⟩ := h.lin
  have hT := h.tgtLt
  have eL : (l2etJob h).p.leftInput = (l2weArena (P+c+6+bits) d).leftInput := rfl
  have eR : (l2etJob h).p.rightInput = (l2weArena (P+c+6+bits) d).rightInput := rfl
  have eI : (l2etJob h).ids = (P : ℤ) := rfl
  have eO : (l2etJob h).offsets = (ofs : ℤ) := rfl
  have eQ : ∀ i, (l2etJob h).request i = (tgt i : ℤ) := fun _ => rfl
  have eC : (l2etJob h).b.count = c := rfl
  have eLD : (l2etJob h).p.leftWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).leftWidth^d := rfl
  have eRD : (l2etJob h).p.rightWidth^(l2etJob h).p.depth = (l2weArena (P+c+6+bits) d).rightWidth^d := rfl
  have bL (u : Fin (l2etJob h).p.depth → Fin (l2etJob h).p.leftWidth) :
      (finFunctionFinEquiv u).val < (l2weArena (P+c+6+bits) d).leftWidth^d := (finFunctionFinEquiv u).isLt
  have bR (u : Fin (l2etJob h).p.depth → Fin (l2etJob h).p.rightWidth) :
      (finFunctionFinEquiv u).val < (l2weArena (P+c+6+bits) d).rightWidth^d := (finFunctionFinEquiv u).isLt
  rcases q with u | u | i | i <;> rcases q' with u' | u' | i' | i' <;>
    simp only [l2etAddr,eL,eR,eI,eO,eQ] at he
  · exact congrArg Sum.inl (finFunctionFinEquiv.injective (Fin.ext (by omega)))
  · exfalso; have := bL u; have := bR u'; omega
  · exfalso; have := bL u; have := i'.isLt; omega
  · exfalso; have := bL u; have := hT _ i'.isLt; omega
  · exfalso; have := bR u; have := bL u'; omega
  · exact congrArg (fun t => Sum.inr (Sum.inl t)) (finFunctionFinEquiv.injective (Fin.ext (by omega)))
  · exfalso; have := bR u; have := i'.isLt; omega
  · exfalso; have := bR u; have := hT _ i'.isLt; omega
  · exfalso; have := i.isLt; have := bL u'; omega
  · exfalso; have := i.isLt; have := bR u'; omega
  · exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inl t))) (Fin.ext (by omega))
  · exfalso; have := i.isLt; have := hT _ i'.isLt; omega
  · exfalso; have := hT _ i.isLt; have := bL u'; omega
  · exfalso; have := hT _ i.isLt; have := bR u'; omega
  · exfalso; have := hT _ i.isLt; have := i'.isLt; omega
  · exact congrArg (fun t => Sum.inr (Sum.inr (Sum.inr t)))
      (Fin.ext (htgt _ i.isLt _ i'.isLt (by omega)))

/-- The cell values are signed. -/
theorem l2et_cellVal (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) {J : SelectorTileScheduledJob w}
    (hJ : J = l2etJob h) (hA : ∀ r k, h2QSigned w (A r k)) (hB : ∀ k v, h2QSigned w (B k v))
    (q : L2ETCellT J) : h2QSigned w (l2etCV q) := by
  subst hJ
  obtain ⟨a,b,e,f⟩ := h.lin
  obtain ⟨e1,e2⟩ := h.endN
  rcases q with u | u | i | i
  · exact hA _ _
  · exact hB _ _
  · have := h.tgtLt i.val i.isLt
    change -(2 : ℤ)^(w-1) ≤ ((tgt i.val : ℕ) : ℤ) ∧ ((tgt i.val : ℕ) : ℤ) < (2 : ℤ)^(w-1)
    have h2 : tgt i.val < 2^(w-1) := by omega
    have h3 : ((tgt i.val : ℕ) : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast h2
    have h4 : (0 : ℤ) ≤ (2 : ℤ)^(w-1) := by positivity
    omega
  · obtain ⟨s1,s2⟩ := l2et_src_arena h i.val
    change -(2 : ℤ)^(w-1) ≤ ((l2etSrc (P+c+6+bits) d nc i.val : ℕ) : ℤ) ∧
      ((l2etSrc (P+c+6+bits) d nc i.val : ℕ) : ℤ) < (2 : ℤ)^(w-1)
    have h3 : ((l2etSrc (P+c+6+bits) d nc i.val : ℕ) : ℤ) < (2 : ℤ)^(w-1) := by exact_mod_cast s2
    have h4 : (0 : ℤ) ≤ (2 : ℤ)^(w-1) := by positivity
    omega

end Placed

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2etMu_ready
#print axioms APSPResearch.Frontier.l2et_cellInj
#print axioms APSPResearch.Frontier.l2et_cellVal

end

/-! ### merged from `FrontierL2_Build_EmitTilesOk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: `l2et_ok`

The arithmetic of the explicit placement: the prefix sums `l2weR` and `l2weP` (reverse order)
place job `j`'s request/result arrays below the stage and its block `[P j, P j+blk j)` below `hi`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2et_take_add {α : Type*} (D : List α) (f : α → ℕ) (j : ℕ) (hj : j < D.length) :
    ((D.take j).map f).sum+f D[j] = ((D.take (j+1)).map f).sum := by
  rw [List.take_add_one,List.map_append,List.sum_append,List.getElem?_eq_getElem hj]
  simp

theorem l2et_take_drop {α : Type*} (D : List α) (f : α → ℕ) (j : ℕ) :
    ((D.take j).map f).sum+((D.drop j).map f).sum = (D.map f).sum := by
  rw [← List.sum_append,← List.map_append,List.take_append_drop]

theorem l2et_take_le {α : Type*} (D : List α) (f : α → ℕ) (j : ℕ) :
    ((D.take j).map f).sum ≤ (D.map f).sum := by
  have := l2et_take_drop D f j; omega

/-- The block of job `j` ends below `hi`. -/
theorem l2et_block_le {M k : ℕ} (w width : ℕ) (D : List (L2WJob M k)) (j : Fin D.length) :
    l2weP w width D j+l2weBlk w D[j] ≤ l2weHi w width D := by
  unfold l2weP l2weHi
  have h1 : ((D.take j).map (l2weBlk w)).sum+l2weBlk w D[j] = ((D.take (j+1)).map (l2weBlk w)).sum :=
    l2et_take_add D (l2weBlk w) j j.2
  have h2 := l2et_take_drop D (l2weBlk w) (j+1)
  omega

/-- The request/result arrays of job `j` end below the stage. -/
theorem l2et_req_le {M k : ℕ} (D : List (L2WJob M k)) (j : Fin D.length) :
    l2weR D j+2*l2weCnt D[j] ≤ l2weStage D := by
  unfold l2weR l2weStage
  have h1 : ((D.take j).map l2weCnt).sum+l2weCnt D[j] = ((D.take (j+1)).map l2weCnt).sum :=
    l2et_take_add D l2weCnt j j.2
  have h2 := l2et_take_le D l2weCnt (j+1)
  omega

/-- The read bits fit the word. -/
theorem l2et_div (w d : ℕ) :
    l2weBits w d = 0 ∨ l2weDiv d*2^(l2weBits w d) < 2^(w-1) := by
  unfold l2weBits
  by_cases h : Nat.log 2 (l2weDiv d) < w-2
  · right
    have hd : l2weDiv d < 2^(Nat.log 2 (l2weDiv d)+1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hp : 0 < 2^(w-2-Nat.log 2 (l2weDiv d)) := by positivity
    have he : 2^(Nat.log 2 (l2weDiv d)+1)*2^(w-2-Nat.log 2 (l2weDiv d)) = 2^(w-1) := by
      rw [← pow_add]; congr 1; omega
    rw [← he]; exact Nat.mul_lt_mul_of_pos_right hd hp
  · left; omega

theorem l2et_ok_done : type_of% @l2et_ok := by
  intro x _ hp plan D Aof Bof hStart hTgt hVal hHi j
  set w := l2weWid (foldedScratchOracleTask.pars x)
  set W := l2Packed x hp plan
  have hw := l2weWid_ge (foldedScratchOracleTask.pars x)
  have hs := hStart j
  have hmod : D[j].grp.start%outer x hp = D[j].grp.start := Nat.mod_eq_of_lt hs
  have hsW : D[j].grp.start*W+W ≤ outer x hp*W := by
    have := Nat.mul_le_mul_right W (show D[j].grp.start+1 ≤ outer x hp by omega)
    rw [Nat.add_mul,Nat.one_mul] at this; exact this
  have hReq := l2et_req_le D j
  have hBlk := l2et_block_le w W D j
  have hPk : l2weBank W D+outer x hp*W ≤ l2weP w W D j := by unfold l2weP; omega
  have hBank : l2weStage D+W ≤ l2weBank W D := by unfold l2weBank l2weBase; omega
  have hR : 128 ≤ l2weR D j := by unfold l2weR; omega
  have hE := l2we_arena_end (l2weP w W D j+l2weCnt D[j]+6+l2weBits w D[j].depth) D[j].depth
  have hB : l2weBlk w D[j] = l2weCnt D[j]+6+l2weBits w D[j].depth+((l2weArena 0 D[j].depth).endAddress+1) :=
    rfl
  have hS : 0 ≤ l2weSpan 0 := Nat.zero_le _
  unfold l2etOk
  rw [hmod]
  refine ⟨by omega,rfl,hR,hReq,by omega,by omega,?_,?_,l2et_div w D[j].depth,hVal j⟩
  · intro i hi
    have := hTgt j i hi
    omega
  · have hlt : (l2weArena (l2weP w W D j+l2weCnt D[j]+6+l2weBits w D[j].depth) D[j].depth).endAddress <
        2^(w-1) := by omega
    exact_mod_cast hlt

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2et_ok_done

end

/-! ### merged from `FrontierL2_Build_EmitTilesCount` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: `l2et_outer0` and `l2et_count`

Exact cover of a good plan: a slot `e` decodes (no junk) to a request `ρ_e` and a start `s_e`
with `D[e.1].grp.start = s_e`. The bank cell `s_e·width+target(ρ_e)` determines `(ρ_e, s_e)`, hence
(by uniqueness of the cover) the slot. Every `(m/width, m%width)` with `m < outer·width` is hit
(every `t < width` is a ragged target, `l2wm_reqOf_self`). So the slots biject with
`Fin (outer·width)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## outer0 -/

theorem l2et_outer0_done : type_of% @l2et_outer0 := by
  intro x _ hp plan hP h0
  have hM : mid x hp = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ ((mid x hp : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    have h2 : ((2*mid x hp : ℕ) : ℝ) ≤ (⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ : ℝ) := by
      calc ((2*mid x hp : ℕ) : ℝ) = 2*((mid x hp : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ) := by nlinarith
        _ ≤ _ := Nat.le_ceil _
    have h3 : 2*mid x hp ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by exact_mod_cast h2
    have h4 : outer x hp = ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊-mid x hp := rfl
    omega
  have hs : x.s = 0 := by
    have hc : Nat.clog 4 (x.s*x.p) = 0 := hM
    by_contra hs0
    have : 1 < x.s*x.p := by
      have : 1 ≤ x.s := Nat.one_le_iff_ne_zero.mpr hs0
      nlinarith
    have := (Nat.clog_pos (by norm_num : 1 < 4) this)
    omega
  have hLen : x.len = 0 := by
    change (x.n+x.s-1)/x.s*(x.n*x.n) = 0
    rw [hs]; simp
  have hJobs : l2Jobs x hp plan = 0 := by
    change slabWidth x hp*l2Copies x hp plan = 0
    simp [slabWidth,hLen]
  unfold l2Packed
  rw [hJobs]
  simp [selectorLowRaggedPrefix]

/-! ## count -/

/-- Every position below the ragged prefix is a target. -/
theorem l2et_target_surj (len : ℕ → ℕ) (J : ℕ) :
    ∀ m < selectorLowRaggedPrefix len J, ∃ j < J, ∃ side : Bool, ∃ d < len j,
      selectorLowRaggedTarget len j side d = m := by
  induction J with
  | zero => intro m hm; simp [selectorLowRaggedPrefix] at hm
  | succ J ih =>
    intro m hm
    rw [selectorLowRaggedPrefix_succ] at hm
    by_cases h1 : m < selectorLowRaggedPrefix len J
    · obtain ⟨j,hj,side,d,hd,he⟩ := ih m h1
      exact ⟨j,by omega,side,d,hd,he⟩
    · by_cases h2 : m < selectorLowRaggedPrefix len J+len J
      · exact ⟨J,by omega,false,m-selectorLowRaggedPrefix len J,by omega,by
          simp [selectorLowRaggedTarget]; omega⟩
      · exact ⟨J,by omega,true,m-selectorLowRaggedPrefix len J-len J,by omega,by
          simp [selectorLowRaggedTarget]; omega⟩

theorem l2et_target_lt {len : ℕ → ℕ} {J j : ℕ} (hj : j < J) (side : Bool) {d : ℕ} (hd : d < len j) :
    selectorLowRaggedTarget len j side d < selectorLowRaggedPrefix len J :=
  (selectorLowRaggedTarget_lt_end len j side hd).trans_le (selectorLowRaggedPrefix_mono len (by omega))

section Count

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))}

/-- The target of entry `a·|cols|+b` is that of the slot's request. -/
theorem l2et_tgt_slot (J : L2WJob (mid x hp) (outer x hp)) (a : Fin J.rows.length)
    (b : Fin J.cols.length) :
    l2etTgt x hp plan J (a.val*J.cols.length+b.val) =
      selectorLowRaggedTarget (l2Active x hp plan) (l2wReqOf x hp plan J.grp J.rows[a] J.cols[b]).1
        (l2wReqOf x hp plan J.grp J.rows[a] J.cols[b]).2.1 (l2wReqOf x hp plan J.grp J.rows[a] J.cols[b]).2.2 := by
  have hc : 0 < J.cols.length := Nat.zero_lt_of_lt b.2
  have h1 : (a.val*J.cols.length+b.val)/J.cols.length = a.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hc,Nat.div_eq_of_lt b.2,Nat.zero_add]
  have h2 : (a.val*J.cols.length+b.val)%J.cols.length = b.val := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b.2]
  unfold l2etTgt
  simp only [h1,h2,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem a.2,List.getElem?_eq_getElem b.2,
    Option.getD_some]
  rfl

theorem l2et_divmod_eq {W a b t t' : ℕ} (ht : t < W) (ht' : t' < W) (h : a*W+t = b*W+t') : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have : (a+1)*W ≤ b*W := Nat.mul_le_mul_right _ hab
    nlinarith
  · exact hab
  · have : (b+1)*W ≤ a*W := Nat.mul_le_mul_right _ hab
    nlinarith

theorem l2et_entry_split (n i : ℕ) : i = (i/n)*n+i%n := (Nat.div_add_mod' i n).symm

variable (hD : L2WPlanGood x hp hn source plan hW D)
include hD

/-- The request of a slot. -/
def l2etRho (e : L2WSlot x hp D) : L2Req x hp plan := Classical.choose (hD.2.1 e)

/-- The start of a slot. -/
def l2etS (e : L2WSlot x hp D) : Fin (outer x hp) := Classical.choose (Classical.choose_spec (hD.2.1 e))

theorem l2et_slot_spec (e : L2WSlot x hp D) :
    (l2etRho hD e).1 = l2wReqOf x hp plan D[e.1].grp D[e.1].rows[e.2.1] D[e.1].cols[e.2.2] ∧
    D[e.1].grp = l2wGroupOf x hp hn source plan hW (l2etRho hD e) (l2etS hD e) ∧
    D[e.1].rows[e.2.1] = (l2etRho hD e).pair ∧ D[e.1].cols[e.2.2] = (l2etRho hD e).col :=
  Classical.choose_spec (Classical.choose_spec (hD.2.1 e))

theorem l2et_slot_start (e : L2WSlot x hp D) : D[e.1].grp.start = (l2etS hD e).val := by
  rw [(l2et_slot_spec hD e).2.1]; rfl

/-- The bank code `start·width+target` of a slot. -/
def l2etCode (e : L2WSlot x hp D) : ℕ :=
  (l2etS hD e).val*l2Packed x hp plan+
    selectorLowRaggedTarget (l2Active x hp plan) (l2etRho hD e).1.1 (l2etRho hD e).1.2.1 (l2etRho hD e).1.2.2

theorem l2et_rho_tgt_lt (e : L2WSlot x hp D) :
    selectorLowRaggedTarget (l2Active x hp plan) (l2etRho hD e).1.1 (l2etRho hD e).1.2.1
      (l2etRho hD e).1.2.2 < l2Packed x hp plan :=
  l2et_target_lt (l2etRho hD e).2.1 _ (l2etRho hD e).2.2

theorem l2et_code_lt (e : L2WSlot x hp D) : l2etCode hD e < outer x hp*l2Packed x hp plan := by
  have h1 := l2et_rho_tgt_lt hD e
  have h2 := (l2etS hD e).2
  unfold l2etCode
  calc _ < (l2etS hD e).val*l2Packed x hp plan+l2Packed x hp plan := by omega
    _ = ((l2etS hD e).val+1)*l2Packed x hp plan := by ring
    _ ≤ outer x hp*l2Packed x hp plan := Nat.mul_le_mul_right _ h2

theorem l2et_code_inj {e e' : L2WSlot x hp D} (h : l2etCode hD e = l2etCode hD e') : e = e' := by
  have h1 := l2et_rho_tgt_lt hD e
  have h1' := l2et_rho_tgt_lt hD e'
  unfold l2etCode at h
  have hs : (l2etS hD e).val = (l2etS hD e').val := by
    exact l2et_divmod_eq h1 h1' h
  have ht : selectorLowRaggedTarget (l2Active x hp plan) (l2etRho hD e).1.1 (l2etRho hD e).1.2.1
      (l2etRho hD e).1.2.2 = selectorLowRaggedTarget (l2Active x hp plan) (l2etRho hD e').1.1
      (l2etRho hD e').1.2.1 (l2etRho hD e').1.2.2 := by
    rw [hs] at h; omega
  obtain ⟨hj,hside,hd⟩ := selectorLowRaggedTarget_inj _ (l2etRho hD e).2.2 (l2etRho hD e').2.2 ht
  have hρ : l2etRho hD e = l2etRho hD e' := Subtype.ext (Prod.ext hj (Prod.ext hside hd))
  have hS : l2etS hD e = l2etS hD e' := Fin.ext hs
  obtain ⟨-,g,r,c⟩ := l2et_slot_spec hD e
  obtain ⟨-,g',r',c'⟩ := l2et_slot_spec hD e'
  rw [hρ,hS] at g
  rw [hρ] at r c
  exact (hD.1 (l2etRho hD e') (l2etS hD e')).unique ⟨g,r,c⟩ ⟨g',r',c'⟩

theorem l2et_code_surj (m : ℕ) (hm : m < outer x hp*l2Packed x hp plan) :
    ∃ e : L2WSlot x hp D, l2etCode hD e = m := by
  have hW0 : 0 < l2Packed x hp plan := by
    rcases Nat.eq_zero_or_pos (l2Packed x hp plan) with h | h
    · rw [h] at hm; simp at hm
    · exact h
  have hs : m/l2Packed x hp plan < outer x hp := by
    rw [Nat.div_lt_iff_lt_mul hW0]; exact hm
  obtain ⟨j,hj,side,d,hd,ht⟩ := l2et_target_surj (l2Active x hp plan) (l2Jobs x hp plan)
    (m%l2Packed x hp plan) (Nat.mod_lt _ hW0)
  let ρ : L2Req x hp plan := ⟨(j,side,d),hj,hd⟩
  let s : Fin (outer x hp) := ⟨m/l2Packed x hp plan,hs⟩
  obtain ⟨e,⟨g,r,c⟩,-⟩ := hD.1 ρ s
  refine ⟨e,?_⟩
  obtain ⟨q,g',-,-⟩ := l2et_slot_spec hD e
  have hq : (l2etRho hD e).1 = ρ.1 := by
    rw [q,g,r,c]; exact l2wm_reqOf_self hW ρ s
  have hS : (l2etS hD e).val = s.val := by
    rw [← l2et_slot_start hD e,g]; rfl
  unfold l2etCode
  rw [hS,hq]
  change m/l2Packed x hp plan*l2Packed x hp plan+selectorLowRaggedTarget _ j side d = m
  rw [ht]
  exact Nat.div_add_mod' m _

end Count

theorem l2et_sum_fin {α : Type*} (D : List α) (f : α → ℕ) :
    (D.map f).sum = ∑ j : Fin D.length, f D[j] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

/-- The slot of entry `i` of job `j`. -/
def l2etSlotOf {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : List (L2WJob (mid x hp) (outer x hp))}
    (j : Fin D.length) (i : ℕ) (hi : i < l2weCnt D[j]) : L2WSlot x hp D :=
  ⟨j,⟨i/D[j].cols.length,by
      unfold l2weCnt at hi
      have hc : 0 < D[j].cols.length := Nat.pos_of_ne_zero (by rintro h; rw [h] at hi; simp at hi)
      exact (Nat.div_lt_iff_lt_mul hc).mpr hi⟩,
    ⟨i%D[j].cols.length,Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      unfold l2weCnt at hi; rintro h; rw [h] at hi; simp at hi))⟩⟩

theorem l2et_count_done : type_of% @l2et_count := by
  intro x _ hp hn source plan _ hW D hD
  have hTgtE (j : Fin D.length) (i : ℕ) (hi : i < l2weCnt D[j]) :
      D[j].grp.start*l2Packed x hp plan+l2etTgt x hp plan D[j] i = l2etCode hD (l2etSlotOf j i hi) := by
    have hs := l2et_slot_start hD (l2etSlotOf j i hi)
    have hq := (l2et_slot_spec hD (l2etSlotOf j i hi)).1
    have ht := l2et_tgt_slot (plan := plan) D[j] (l2etSlotOf j i hi).2.1 (l2etSlotOf j i hi).2.2
    have hi' : (l2etSlotOf j i hi).2.1.val*D[j].cols.length+(l2etSlotOf j i hi).2.2.val = i :=
      (l2et_entry_split D[j].cols.length i).symm
    rw [hi'] at ht
    change D[j].grp.start = _ at hs
    unfold l2etCode
    change D[j].grp.start*_+_ = _
    rw [hs,ht]
    change _ = _+selectorLowRaggedTarget _ (l2etRho hD (l2etSlotOf j i hi)).1.1 _ _
    rw [hq]
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · -- the count
    let f : L2WSlot x hp D → Fin (outer x hp*l2Packed x hp plan) := fun e => ⟨l2etCode hD e,l2et_code_lt hD e⟩
    have hbij : Function.Bijective f :=
      ⟨fun e e' h => l2et_code_inj hD (congrArg Fin.val h),
        fun m => by obtain ⟨e,he⟩ := l2et_code_surj hD m.val m.2; exact ⟨e,Fin.ext he⟩⟩
    have hcard := Fintype.card_of_bijective hbij
    rw [Fintype.card_fin] at hcard
    rw [← hcard,l2et_sum_fin]
    simp only [L2WSlot,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,l2weCnt]
  · intro j
    obtain ⟨-,hr,-,hc,-⟩ := hD.2.2.1 j
    let e : L2WSlot x hp D := ⟨j,⟨0,hr⟩,⟨0,hc⟩⟩
    rw [l2et_slot_start hD e]
    exact (l2etS hD e).2
  · intro j i hi
    have h := hTgtE j i hi
    have h1 := l2et_code_lt hD (l2etSlotOf j i hi)
    have h2 := l2et_rho_tgt_lt hD (l2etSlotOf j i hi)
    unfold l2etCode at h h1
    have hs := l2et_slot_start hD (l2etSlotOf j i hi)
    change D[j].grp.start = _ at hs
    rw [hs] at h
    omega
  · intro j j' i hi i' hi' h
    rw [hTgtE j i hi,hTgtE j' i' hi'] at h
    have he := l2et_code_inj hD h
    have h1 := congrArg (fun e : L2WSlot x hp D => e.1) he
    simp only [l2etSlotOf] at h1
    subst h1
    have h2 := congrArg (fun e : L2WSlot x hp D => e.2.1.val) he
    have h3 := congrArg (fun e : L2WSlot x hp D => e.2.2.val) he
    simp only [l2etSlotOf] at h2 h3
    refine ⟨rfl,?_⟩
    calc i = i/D[j].cols.length*D[j].cols.length+i%D[j].cols.length := l2et_entry_split _ _
      _ = i'/D[j].cols.length*D[j].cols.length+i'%D[j].cols.length := by rw [h2,h3]
      _ = i' := (l2et_entry_split _ _).symm

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2et_count_done
#print axioms APSPResearch.Frontier.l2et_outer0_done

end

/-! ### merged from `FrontierL2_Build_EmitTilesWords` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: `l2et_words` and `l2et_realize`

The placed jobs carry their fields explicitly, so the spec words and the request words are `rfl`.
The offset word is the trace address of the output entry: its base-`R·C` digits are
`(a_s·C+b_s)` with `a_s`, `b_s` the digits of `a = t/|cols|`, `b = t%|cols|`
(`l2et_digit`: truncating below `R^d` does not change the low digits).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix

noncomputable section

theorem l2etTiles_jobs {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    {w width : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))} {Aof Bof : ℕ → ℕ → ℕ → ℤ}
    {junk : SelectorTileScheduledJob w} {spec : ℕ} (j : Fin D.length)
    (h : l2etOk x hp plan w width D j D[j] (Aof j) (Bof j)) :
    (l2etTiles x hp plan w width D Aof Bof junk spec).jobs j = l2etJob h := by
  simp only [l2etTiles]
  rw [dif_pos j.2]
  exact dif_pos h

/-- Truncation below `R^d` keeps the digits below `d`. -/
theorem l2et_digit (a R d s : ℕ) (hs : s < d) : a%R^d/R^s%R = a/R^s%R := by
  obtain ⟨e,rfl⟩ : ∃ e, d = s+1+e := ⟨d-s-1,by omega⟩
  have hp : R^(s+1+e) = R^s*(R*R^e) := by ring
  rw [hp,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]

theorem l2et_src_eq (st d nc t : ℕ) :
    l2etSrc st d nc t = (l2weArena st d).outputWork+
      selectorTraceOffset (l2wAction.rows*l2wAction.cols) l2wAction.rank d+
      l2weIdx l2wAction.rows l2wAction.cols d (t/nc) (t%nc) := by
  unfold l2etSrc selectorTraceAddress l2weIdx
  congr 1
  rw [finFunctionFinEquiv_apply,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [finProdFinEquiv_apply_val]
  unfold l2etRow l2etCol
  rw [finFunctionFinEquiv_symm_apply_val,finFunctionFinEquiv_symm_apply_val]
  simp only
  rw [l2et_digit _ _ _ _ s.2,l2et_digit _ _ _ _ s.2]
  ring

/-- (words) -/
theorem l2et_words_done : type_of% @l2et_words := by
  intro x _ hp plan w D Aof Bof junk spec hOk T j
  have hJ : T.jobs j = l2etJob (hOk j) := l2etTiles_jobs j (hOk j)
  refine ⟨?_,fun i hi => ⟨?_,?_⟩⟩
  · rw [hJ]; rfl
  · rw [hJ]; rfl
  · rw [hJ]
    change ((l2etSrc _ _ _ i : ℕ) : ℤ) = _
    rw [l2et_src_eq]
    rfl

/-- (realize) -/
theorem l2et_realize_done : type_of% @l2et_realize := by
  intro x _ hp hn source plan _ hW D hD junk spec hOk T
  refine ⟨rfl,fun j => ?_⟩
  have hJ : T.jobs j = l2etJob (hOk j) := l2etTiles_jobs j (hOk j)
  obtain ⟨-,-,hR,-,hC⟩ := hD.2.2.1 j
  rw [hJ]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun a b ha hb => ⟨?_,?_,?_⟩,fun u c => ?_,fun c v => ?_⟩
  · change (finFunctionFinEquiv (finFunctionFinEquiv.symm _)).val = a
    refine (congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply _)).trans ?_
    change (a*D[j].cols.length+b)/D[j].cols.length%l2wAction.rows^D[j].depth = a
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hb,Nat.zero_add,
      Nat.mod_eq_of_lt (by omega)]
  · change (finFunctionFinEquiv (finFunctionFinEquiv.symm _)).val = b
    refine (congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply _)).trans ?_
    change (a*D[j].cols.length+b)%D[j].cols.length%l2wAction.cols^D[j].depth = b
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt (by omega)]
  · change (l2weStage D : ℤ)+(l2etTgt x hp plan D[j] (a*D[j].cols.length+b) : ℤ) = _
    rw [l2et_tgt_slot (plan := plan) D[j] ⟨a,ha⟩ ⟨b,hb⟩]
    rfl
  · change l2etA x hp hn source plan hW D j _ _ = _
    unfold l2etA
    rw [dif_pos j.2]
    rfl
  · change l2etB x hp hn source plan hW D j _ _ = _
    unfold l2etB
    rw [dif_pos j.2]
    rfl

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2et_words_done
#print axioms APSPResearch.Frontier.l2et_realize_done

end

/-! ### merged from `FrontierL2_Build_EmitTilesLay` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: `l2et_layout`

Global facts about the explicit placement. The descriptor rows are at `[base, bank)`, the offsets
bank at `[bank, bank+k·W)`, and job `j`'s block at `[P j, P j+blk j)`. Blocks come in reverse job
order, so for `i < j` we have `P j+blk j ≤ P i`. Every cell is either a request/result cell in
`[128, stage)` or lies in `[base, hi)`; the tracked cells `[stage, base)` are untouched.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2et_take_mono {α : Type*} (D : List α) (f : α → ℕ) {a b : ℕ} (hab : a ≤ b) :
    ((D.take a).map f).sum ≤ ((D.take b).map f).sum := by
  have := l2et_take_le (D.take b) f a
  rwa [List.take_take,min_eq_left hab] at this

/-- Blocks come in reverse job order. -/
theorem l2et_P_order {M k : ℕ} (w width : ℕ) (D : List (L2WJob M k)) (i j : Fin D.length)
    (hij : i.val < j.val) : l2weP w width D j+l2weBlk w D[j] ≤ l2weP w width D i := by
  unfold l2weP
  have h1 := l2et_take_drop D (l2weBlk w) (i+1)
  have h2 := l2et_take_drop D (l2weBlk w) j
  have h3 := l2et_take_drop D (l2weBlk w) (j+1)
  have h4 : ((D.take j).map (l2weBlk w)).sum+l2weBlk w D[j] = ((D.take (j+1)).map (l2weBlk w)).sum :=
    l2et_take_add D (l2weBlk w) j j.2
  have h5 := l2et_take_mono D (l2weBlk w) (show i.val+1 ≤ j.val by omega)
  omega

theorem l2et_end_eq {M k : ℕ} (w width : ℕ) (D : List (L2WJob M k)) (j : Fin D.length) :
    (l2weArena (l2weP w width D j+l2weCnt D[j]+6+l2weBits w D[j].depth) D[j].depth).endAddress+1 =
      l2weP w width D j+l2weBlk w D[j] := by
  rw [l2we_arena_end]; unfold l2weBlk l2weSpan; omega

theorem l2et_not_tracked {z : ℤ} {stage W : ℕ} (h : z < stage ∨ (stage : ℤ)+W ≤ z) :
    z ∉ h2Tracked (stage : ℤ) W := by
  rintro ⟨c,hc,rfl⟩; omega

theorem l2et_natAbs_le_sum : ∀ (l : List ℤ) (z : ℤ), z ∈ l → z.natAbs ≤ (l.map Int.natAbs).sum
  | [],z,h => by simp at h
  | a :: l,z,h => by
    simp only [List.mem_cons] at h
    simp only [List.map_cons,List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := l2et_natAbs_le_sum l z h; omega

/-- The coefficient words are signed. -/
theorem l2et_coef_signed (pars : List ℕ) : ∀ z ∈ l2wAction.words, h2QSigned (l2weWid pars) z := by
  intro z hz
  have h := Nat.lt_pow_succ_log_self (b := 2) (by decide)
    (l2wAction.rank+l2wAction.formula.scale.toNat+(l2wAction.words.map Int.natAbs).sum+2)
  have hz' := l2et_natAbs_le_sum _ z hz
  have hA : z.natAbs < 2^l2weAct := by unfold l2weAct; omega
  have hw' : l2weAct+1 ≤ l2weWid pars := by
    unfold l2weWid h2WMax l2weW
    nlinarith [Nat.zero_le (Nat.log 2 (parN pars)),Nat.zero_le l2weAct]
  have hw : l2weAct ≤ l2weWid pars-1 := by omega
  have h2 : 2^l2weAct ≤ 2^(l2weWid pars-1) := Nat.pow_le_pow_right (by decide) hw
  have h3 : (z.natAbs : ℤ) < (2 : ℤ)^(l2weWid pars-1) := by exact_mod_cast hA.trans_le h2
  constructor <;> omega

theorem l2et_cellAddr' {w d nr nc c R stage ofs P bits : ℕ} {A B : ℕ → ℕ → ℤ} {tgt : ℕ → ℕ}
    (h : L2ETOk w d nr nc c R stage ofs P bits A B tgt) {J : SelectorTileScheduledJob w}
    (hJ : J = l2etJob h) (q : L2ETCellT J) (a : ℕ) (ha : l2etAddr q = a) :
    ((l2weArena (P+c+6+bits) d).leftInput ≤ a ∧ a < (l2weArena (P+c+6+bits) d).leftWork) ∨
      (∃ i < c, a = P+i) ∨ (∃ i < c, a = ofs+tgt i) := by
  subst ha; exact l2et_cellAddr h hJ q

/-- The hypotheses of `l2et_layout`, bundled. -/
structure L2ETCtx (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (D : List (L2WJob (mid x hp) (outer x hp))) (Aof Bof : ℕ → ℕ → ℕ → ℤ) : Prop where
  ok : ∀ j : Fin D.length, l2etOk x hp plan (l2weWid (foldedScratchOracleTask.pars x))
    (l2Packed x hp plan) D j D[j] (Aof j) (Bof j)
  cnt : (D.map l2weCnt).sum = outer x hp*l2Packed x hp plan
  wid : l2Packed x hp plan ≤ (D.map l2weCnt).sum
  start : ∀ j : Fin D.length, D[j].grp.start < outer x hp
  tgt : ∀ j : Fin D.length, ∀ i < l2weCnt D[j], l2etTgt x hp plan D[j] i < l2Packed x hp plan
  inj : ∀ j j' : Fin D.length, ∀ i < l2weCnt D[j], ∀ i' < l2weCnt D[j'],
    D[j].grp.start*l2Packed x hp plan+l2etTgt x hp plan D[j] i =
      D[j'].grp.start*l2Packed x hp plan+l2etTgt x hp plan D[j'] i' → j = j' ∧ i = i'
  signed : ∀ j : Fin D.length, (∀ r c, h2QSigned (l2weWid (foldedScratchOracleTask.pars x)) (Aof j r c)) ∧
    (∀ c v, h2QSigned (l2weWid (foldedScratchOracleTask.pars x)) (Bof j c v))
  hi : l2weHi (l2weWid (foldedScratchOracleTask.pars x)) (l2Packed x hp plan) D+l2weSpan 0+200 ≤
    2^(l2weWid (foldedScratchOracleTask.pars x)-1)
  div : ∀ j : Fin D.length, l2weDiv D[j].depth < 2^(l2weWid (foldedScratchOracleTask.pars x)-1)

section Ctx

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))} {Aof Bof : ℕ → ℕ → ℕ → ℤ}
  {junk : SelectorTileScheduledJob (l2weWid (foldedScratchOracleTask.pars x))} {spec : ℕ}
  (H : L2ETCtx x hp plan D Aof Bof)

local notation "𝕨" => l2weWid (foldedScratchOracleTask.pars x)
local notation "𝕎" => l2Packed x hp plan
local notation "𝕋" => l2etTiles x hp plan (l2weWid (foldedScratchOracleTask.pars x)) (l2Packed x hp plan)
  D Aof Bof junk spec

include H

theorem L2ETCtx.job (j : Fin D.length) : (𝕋).jobs j = l2etJob (H.ok j) := l2etTiles_jobs j (H.ok j)

/-- The per-job placement facts. -/
theorem L2ETCtx.jf (j : Fin D.length) :
    128 ≤ l2weR D j ∧ l2weR D j+2*l2weCnt D[j] ≤ l2weStage D ∧
    l2weBase 𝕎 D+11*j.val+11 ≤ l2weBank 𝕎 D ∧
    (∀ i < l2weCnt D[j], l2weBank 𝕎 D ≤ l2weBank 𝕎 D+D[j].grp.start%outer x hp*𝕎+l2etTgt x hp plan D[j] i ∧
      l2weBank 𝕎 D+D[j].grp.start%outer x hp*𝕎+l2etTgt x hp plan D[j] i < l2weBank 𝕎 D+outer x hp*𝕎) ∧
    l2weBank 𝕎 D+outer x hp*𝕎 ≤ l2weP 𝕨 𝕎 D j ∧
    (l2weArena (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth) D[j].depth).endAddress+1 =
      l2weP 𝕨 𝕎 D j+l2weBlk 𝕨 D[j] ∧
    l2weP 𝕨 𝕎 D j+l2weBlk 𝕨 D[j] ≤ l2weHi 𝕨 𝕎 D := by
  have hk := H.ok j
  unfold l2etOk at hk
  have hs := H.start j
  have hmod : D[j].grp.start%outer x hp = D[j].grp.start := Nat.mod_eq_of_lt hs
  refine ⟨hk.r128,hk.rs,?_,?_,?_,l2et_end_eq _ _ D j,l2et_block_le _ _ D j⟩
  · unfold l2weBank; have := j.2; omega
  · intro i hi
    have ht := H.tgt j i hi
    rw [hmod]
    have : D[j].grp.start*𝕎+𝕎 ≤ outer x hp*𝕎 := by
      have := Nat.mul_le_mul_right 𝕎 (show D[j].grp.start+1 ≤ outer x hp by omega)
      rw [Nat.add_mul,Nat.one_mul] at this; exact this
    omega
  · unfold l2weP; omega

theorem L2ETCtx.glob :
    128 ≤ l2weStage D ∧ l2weStage D+𝕎 = l2weBase 𝕎 D ∧ l2weBase 𝕎 D+11*D.length = l2weBank 𝕎 D ∧
      l2weBank 𝕎 D+outer x hp*𝕎 ≤ l2weHi 𝕨 𝕎 D ∧ l2weHi 𝕨 𝕎 D+l2weSpan 0+200 ≤ 2^(𝕨-1) ∧
      400 ≤ 𝕨 := by
  refine ⟨by unfold l2weStage; omega,rfl,rfl,by unfold l2weHi; omega,H.hi,
    l2weWid_ge (foldedScratchOracleTask.pars x)⟩

/-- Read cells of job `j` are in `[base, P j+blk j)`. -/
theorem L2ETCtx.readZone (j : Fin D.length) (z : ℤ)
    (hz : ((𝕋).jobs j).ReadCell (((l2weBase 𝕎 D : ℕ) : ℤ)+11*(j.val : ℤ)) z) :
    ((l2weBase 𝕎 D : ℕ) : ℤ) ≤ z ∧ z < ((l2weP 𝕨 𝕎 D j+l2weBlk 𝕨 D[j] : ℕ) : ℤ) := by
  rw [H.job j] at hz
  have hk := H.ok j
  unfold l2etOk at hk
  obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf j
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := H.glob
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges
    (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth) D[j].depth
  rcases l2et_readCell hk _ z hz with hz|hz|⟨i,hi,rfl⟩|hz
  · push_cast at hz ⊢; omega
  · push_cast at hz ⊢; omega
  · have := f4 i hi; omega
  · push_cast at hz ⊢; omega

/-- Job cells are request/result cells below the stage, or in `[base, hi)`. -/
theorem L2ETCtx.jobZone (z : ℤ) (hz : z ∈ h2JobCells (𝕋).jobs (𝕋).total (𝕋).base) :
    ((128 : ℤ) ≤ z ∧ z < l2weStage D) ∨ (((l2weBase 𝕎 D : ℕ) : ℤ) ≤ z ∧ z < l2weHi 𝕨 𝕎 D) := by
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := H.glob
  rcases hz with ⟨h1,h2⟩ | ⟨j,hj,hz⟩
  · right
    change ((l2weBase 𝕎 D : ℕ) : ℤ) ≤ z at h1
    change z < ((l2weBase 𝕎 D : ℕ) : ℤ)+11*((D.length : ℕ) : ℤ) at h2
    constructor <;> omega
  · obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    rw [H.job jf] at hz
    have hk := H.ok jf
    unfold l2etOk at hk
    obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf jf
    rcases l2et_jobCell hk _ z hz with hz|hz|⟨i,hi,rfl⟩|hz
    · right
      have hTB : (((𝕋).base : ℕ) : ℤ) = ((l2weBase 𝕎 D : ℕ) : ℤ) := rfl
      push_cast at hz ⊢; omega
    · left; push_cast at hz ⊢; omega
    · right; have := f4 i hi; omega
    · right; push_cast at hz ⊢; omega

/-- Prepared cells are in `[base, hi)`. -/
theorem L2ETCtx.prepZone (j : Fin D.length) (z : ℕ)
    (hz : z ∈ h2PreparedCells ((𝕋).jobs j) (l2weBase 𝕎 D+11*j.val)) :
    l2weBase 𝕎 D ≤ z ∧ z < l2weHi 𝕨 𝕎 D := by
  rw [H.job j] at hz
  have hk := H.ok j
  unfold l2etOk at hk
  obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf j
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := H.glob
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges
    (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth) D[j].depth
  rcases l2et_prepCell hk _ z hz with hz|hz|⟨i,hi,rfl⟩|hz
  · omega
  · omega
  · have := f4 i hi; omega
  · omega

/-- The block facts of two jobs: equal, or blocks disjoint. -/
theorem L2ETCtx.order (i j : Fin D.length) (hij : i ≠ j) :
    l2weP 𝕨 𝕎 D i+l2weBlk 𝕨 D[i] ≤ l2weP 𝕨 𝕎 D j ∨ l2weP 𝕨 𝕎 D j+l2weBlk 𝕨 D[j] ≤ l2weP 𝕨 𝕎 D i := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact Or.inr (l2et_P_order _ _ D i j h)
  · exact Or.inl (l2et_P_order _ _ D j i h)

theorem L2ETCtx.descDisj (i j : Fin D.length) (hij : i ≠ j) :
    Disjoint (h2QDescCells ((𝕋).jobs i) (l2weBase 𝕎 D+11*i.val))
      (h2QDescCells ((𝕋).jobs j) (l2weBase 𝕎 D+11*j.val)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rw [H.job i] at hz1
  rw [H.job j] at hz2
  have hki := H.ok i
  unfold l2etOk at hki
  have hkj := H.ok j
  unfold l2etOk at hkj
  have A1 := l2et_descCell hki _ z hz1
  have A2 := l2et_descCell hkj _ z hz2
  obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf i
  obtain ⟨f1',f2',f3',f4',f5',f6',f7'⟩ := H.jf j
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges
    (l2weP 𝕨 𝕎 D i+l2weCnt D[i]+6+l2weBits 𝕨 D[i].depth) D[i].depth
  obtain ⟨r0',r1',r2',r3',r4',r5',r6'⟩ := l2et_arena_ranges
    (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth) D[j].depth
  have hne := Fin.val_ne_of_ne hij
  have ho := H.order i j hij
  rcases A1 with A1|A1|A1 <;> rcases A2 with A2|A2|A2 <;> omega

theorem L2ETCtx.descData (i j : Fin D.length) :
    Disjoint (h2QDescCells ((𝕋).jobs i) (l2weBase 𝕎 D+11*i.val)) (h2QDataCells ((𝕋).jobs j)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rw [H.job i] at hz1
  rw [H.job j] at hz2
  have hki := H.ok i
  unfold l2etOk at hki
  have hkj := H.ok j
  unfold l2etOk at hkj
  have A1 := l2et_descCell hki _ z hz1
  have A2 := l2et_dataCell hkj z hz2
  obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf i
  obtain ⟨f1',f2',f3',f4',f5',f6',f7'⟩ := H.jf j
  obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges
    (l2weP 𝕨 𝕎 D i+l2weCnt D[i]+6+l2weBits 𝕨 D[i].depth) D[i].depth
  obtain ⟨r0',r1',r2',r3',r4',r5',r6'⟩ := l2et_arena_ranges
    (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth) D[j].depth
  by_cases hij : i = j
  · subst hij
    rcases A2 with A2|A2|⟨t,ht,rfl⟩
    · rcases A1 with A1|A1|A1 <;> omega
    · rcases A1 with A1|A1|A1 <;> omega
    · have := f4' t ht; rcases A1 with A1|A1|A1 <;> omega
  · have ho := H.order i j hij
    rcases A2 with A2|A2|⟨t,ht,rfl⟩
    · rcases A1 with A1|A1|A1 <;> omega
    · rcases A1 with A1|A1|A1 <;> omega
    · have := f4' t ht; rcases A1 with A1|A1|A1 <;> omega

/-- The data cells of all jobs have distinct addresses. -/
theorem L2ETCtx.cellInj :
    ∀ s s' : (Σ j : Fin D.length, L2ETCellT ((𝕋).jobs j)), l2etAddr s.2 = l2etAddr s'.2 → s = s' := by
  rintro ⟨j,q⟩ ⟨j',q'⟩ he
  have hkj := H.ok j
  unfold l2etOk at hkj
  have hkj' := H.ok j'
  unfold l2etOk at hkj'
  obtain ⟨a,ha,ha'⟩ : ∃ a, l2etAddr q = a ∧ l2etAddr q' = a := ⟨_,he,rfl⟩
  have Cj := l2et_cellAddr' hkj (H.job j) q a ha
  have Cj' := l2et_cellAddr' hkj' (H.job j') q' a ha'
  have hjj : j = j' := by
    by_contra hne
    have ho := H.order j j' hne
    obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf j
    obtain ⟨f1',f2',f3',f4',f5',f6',f7'⟩ := H.jf j'
    obtain ⟨r0,r1,r2,r3,r4,r5,r6⟩ := l2et_arena_ranges
      (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth) D[j].depth
    obtain ⟨r0',r1',r2',r3',r4',r5',r6'⟩ := l2et_arena_ranges
      (l2weP 𝕨 𝕎 D j'+l2weCnt D[j']+6+l2weBits 𝕨 D[j'].depth) D[j'].depth
    rcases Cj with C|⟨t,ht,C⟩|⟨t,ht,C⟩ <;> rcases Cj' with C'|⟨t',ht',C'⟩|⟨t',ht',C'⟩
    · omega
    · omega
    · have := f4' t' ht'; omega
    · omega
    · omega
    · have := f4' t' ht'; omega
    · have := f4 t ht; omega
    · have := f4 t ht; omega
    -- both offsets
    have hm := Nat.mod_eq_of_lt (H.start j)
    have hm' := Nat.mod_eq_of_lt (H.start j')
    rw [hm] at C
    rw [hm'] at C'
    exact hne (H.inj j j' t ht t' ht' (by omega)).1
  subst hjj
  have htgt : ∀ i < l2weCnt D[j], ∀ i' < l2weCnt D[j],
      l2etTgt x hp plan D[j] i = l2etTgt x hp plan D[j] i' → i = i' :=
    fun i hi i' hi' h => (H.inj j j i hi i' hi' (by rw [h])).2
  rw [l2et_cellInj hkj (H.job j) htgt q q' he]

theorem L2ETCtx.muSigned (a : ℕ) : h2QSigned 𝕨 (l2etMu (total := D.length) (𝕋).jobs a) := by
  rcases l2etMu_cases (total := D.length) (𝕋).jobs a with h | ⟨⟨j,q⟩,h⟩
  · rw [h]; constructor <;> simp
  · rw [h]
    have hkj := H.ok j
    unfold l2etOk at hkj
    exact l2et_cellVal hkj (H.job j) (H.signed j).1 (H.signed j).2 q

/-- (code-level layout) -/
theorem L2ETCtx.lay : L2WLay l2weW 𝕋 x hp plan := by
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := H.glob
  have hg2 : ((l2weStage D : ℕ) : ℤ)+((𝕎 : ℕ) : ℤ) = ((l2weBase 𝕎 D : ℕ) : ℤ) := by exact_mod_cast g2
  refine ⟨by show 12 ≤ 𝕨; omega,le_rfl,?_,rfl,g1,?_,?_,?_,?_,?_,?_,?_⟩
  · show l2wWLow (foldedScratchOracleTask.pars x) ≤ l2weWid (foldedScratchOracleTask.pars x)
    unfold l2wWLow l2weWid h2WMax l2weW
    nlinarith [Nat.zero_le (Nat.log 2 (parN (foldedScratchOracleTask.pars x))),Nat.zero_le l2weAct]
  · show ((l2weStage D : ℕ) : ℤ)+((𝕎 : ℕ) : ℤ) < (2 : ℤ)^(𝕨-1)
    have : l2weStage D+𝕎 < 2^(𝕨-1) := by omega
    exact_mod_cast this
  · intro z hz
    rcases H.jobZone z hz with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨a,l2et_not_tracked (stage := l2weStage D) (W := 𝕎) (Or.inl b)⟩
    · exact ⟨by omega,l2et_not_tracked (stage := l2weStage D) (W := 𝕎) (Or.inr (by omega))⟩
  · intro j hj z hz
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    have := H.prepZone jf z hz
    refine ⟨by omega,l2et_not_tracked (stage := l2weStage D) (W := 𝕎) (Or.inr ?_)⟩
    exact_mod_cast (show l2weStage D+𝕎 ≤ z by omega)
  · intro j hj i hi
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    rw [H.job jf] at hi ⊢
    exact ⟨l2etTgt x hp plan D[jf] i,H.tgt jf i hi,rfl⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · show (81 : ℤ) ≤ ((l2weBase 𝕎 D : ℕ) : ℤ)
      exact_mod_cast (show 81 ≤ l2weBase 𝕎 D by omega)
    · show ((l2weBase 𝕎 D : ℕ) : ℤ)+11*((D.length : ℕ) : ℤ) < (2 : ℤ)^(𝕨-1)
      exact_mod_cast (show l2weBase 𝕎 D+11*D.length < 2^(𝕨-1) by omega)
    · intro j hj z hz
      obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
      have := H.readZone jf z hz
      omega
    · intro i j hij hj hc z hz
      obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
      obtain ⟨jf',rfl⟩ : ∃ jf' : Fin D.length, jf'.val = i := ⟨⟨i,hij.trans hj⟩,rfl⟩
      have hR := H.readZone jf z hz
      have ho := l2et_P_order 𝕨 𝕎 D jf' jf hij
      rw [H.job jf']
      have hki := H.ok jf'
      unfold l2etOk at hki
      refine ⟨l2etBatch_caller hki z (Or.inr (Or.inr ⟨?_,?_⟩)),?_⟩
      · omega
      · push_cast at hR ⊢; omega
      · intro k hk
        change k < l2weCnt D[jf'] at hk
        have := H.tgt jf' k hk
        change z ≠ ((l2weStage D : ℕ) : ℤ)+((l2etTgt x hp plan D[jf'] k : ℕ) : ℤ)
        omega
    · rintro z ⟨c,hc,rfl⟩
      show (81 : ℤ) ≤ ((l2weStage D : ℕ) : ℤ)+(c : ℤ)
      omega
    · intro j hj hc z hz
      obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
      obtain ⟨c',hc',rfl⟩ := hz
      change c' < 𝕎 at hc'
      obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf jf
      rw [H.job jf]
      have hk := H.ok jf
      unfold l2etOk at hk
      exact l2etBatch_caller hk (((l2weStage D : ℕ) : ℤ)+(c' : ℤ)) (Or.inr (Or.inr ⟨by omega,by
        push_cast; omega⟩))
  · show l2weHi 𝕨 𝕎 D-128 ≤ ∑ j ∈ Finset.range D.length, l2wJobCells ((𝕋).jobs j)
    rw [Finset.sum_range]
    have hterm : ∀ j : Fin D.length, l2wJobCells ((𝕋).jobs j) = l2weBlk 𝕨 D[j]+4*l2weCnt D[j]+33 := by
      intro j
      rw [H.job j]
      have hE := l2we_arena_end (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth) D[j].depth
      show (l2weArena (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth) D[j].depth).endAddress+1-
        (l2weP 𝕨 𝕎 D j+l2weCnt D[j]+6+l2weBits 𝕨 D[j].depth)+l2weBits 𝕨 D[j].depth+5*l2weCnt D[j]+39 = _
      unfold l2weBlk l2weSpan
      omega
    rw [Finset.sum_congr rfl (fun j _ => hterm j),Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      ← l2et_sum_fin D (l2weBlk 𝕨),← l2et_sum_fin D l2weCnt]
    have hc := H.cnt
    have hw := H.wid
    unfold l2weHi l2weBank l2weBase l2weStage
    omega
  · intro j hj
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    rw [H.job jf]
    show l2weBits 𝕨 D[jf].depth ≤ 𝕨
    unfold l2weBits; omega

/-- (pure tile facts) -/
theorem L2ETCtx.pure {lim : Limits}
    (hword : 4*((2^𝕨 : ℕ) : ℤ)^2+4*(2^𝕨 : ℕ)+16 ≤ lim.word) : H2QTilePure l2wMenu 𝕋 lim := by
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := H.glob
  have hge := l2we_hi_ge 𝕨 𝕎 D
  refine ⟨le_refl 128,hge,by show 1 < 𝕨; omega,by show l2weHi 𝕨 𝕎 D ≤ 2^(𝕨-1); omega,hword,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj z hz
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    rw [H.job jf] at hz
    have hk := H.ok jf
    unfold l2etOk at hk
    obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf jf
    exact l2et_specWords hk (H.div jf) _ (by show l2weBase 𝕎 D+11*jf.val < 2^(𝕨-1); omega) z hz
  · intro j hj
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    refine ⟨l2wAction,rfl,?_⟩
    rw [H.job jf]
    exact l2et_coefWords _ _
  · intro j hj z hz
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    have := H.prepZone jf z hz
    exact ⟨by show 128 ≤ z; omega,by show z < l2weHi 𝕨 𝕎 D; omega⟩
  · intro z hz
    have hS : ((l2weStage D : ℕ) : ℤ) ≤ ((l2weHi 𝕨 𝕎 D : ℕ) : ℤ) := by
      exact_mod_cast (show l2weStage D ≤ l2weHi 𝕨 𝕎 D by omega)
    have hB : ((l2weBase 𝕎 D : ℕ) : ℤ) ≥ 128 := by exact_mod_cast (show 128 ≤ l2weBase 𝕎 D by omega)
    show ((128 : ℕ) : ℤ) ≤ z ∧ z < ((l2weHi 𝕨 𝕎 D : ℕ) : ℤ)
    rcases H.jobZone z hz with ⟨a,b⟩|⟨a,b⟩ <;> constructor <;> push_cast <;> omega
  · intro i hi j hj hij
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    obtain ⟨jf',rfl⟩ : ∃ jf' : Fin D.length, jf'.val = i := ⟨⟨i,hi⟩,rfl⟩
    exact H.descDisj jf' jf (fun h => hij (congrArg Fin.val h))
  · intro i hi j hj
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    obtain ⟨jf',rfl⟩ : ∃ jf' : Fin D.length, jf'.val = i := ⟨⟨i,hi⟩,rfl⟩
    exact H.descData jf' jf
  · intro j hj z hz
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    rw [H.job jf] at hz
    have hk := H.ok jf
    unfold l2etOk at hk
    exact l2et_descWords hk (H.div jf) (l2et_coef_signed _) z hz
  · exact ⟨l2etMu (total := D.length) (𝕋).jobs,fun j hj => l2etMu_ready (𝕋).jobs H.cellInj j hj,
      fun a _ _ => H.muSigned a⟩
  · show l2weBase 𝕎 D < 2^(𝕨-1); omega
  · show l2weStage D ≤ 2^(𝕨-1); omega
  · intro j hj z h1 h2
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin D.length, jf.val = j := ⟨⟨j,hj⟩,rfl⟩
    obtain ⟨f1,f2,f3,f4,f5,f6,f7⟩ := H.jf jf
    change z < l2weBase 𝕎 D+11*jf.val+11 at h2
    rw [H.job jf]
    refine ⟨Or.inl ?_,Or.inl ?_⟩
    · show z < l2weP 𝕨 𝕎 D jf+l2weCnt D[jf]+6+l2weBits 𝕨 D[jf].depth+2
      omega
    · show (z : ℤ) < ((l2weP 𝕨 𝕎 D jf+l2weCnt D[jf] : ℕ) : ℤ)
      exact_mod_cast (show z < l2weP 𝕨 𝕎 D jf+l2weCnt D[jf] by omega)

end Ctx

/-- (layout) -/
theorem l2et_layout_done : type_of% @l2et_layout := by
  intro x _ hp plan D Aof Bof junk spec lim hOk hCnt hWid hStart hTgt hInj hSigned hHi hDiv hword T
  have H : L2ETCtx x hp plan D Aof Bof := ⟨hOk,hCnt,hWid,hStart,hTgt,hInj,hSigned,hHi,hDiv⟩
  exact ⟨H.lay (junk := junk) (spec := spec),H.pure (junk := junk) (spec := spec) hword,fun j _ => rfl⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2et_layout_done

end

/-! ### merged from `FrontierL2_Build_WMathSigned` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 writer, math part `signed`

`frontierL2W_signed` as first stated had no hypothesis tying `mid = clog₄(s·p)` to `n`: the word width
`l2wWLow` only depends on `n`, while the ragged values are only bounded by
`12^{M+k}·2^{M+k}·2^k·2^{2M}`. The docstring's proof uses `(s·p)^4 ≤ n`, the guard
`oracleLightPhysicalTrialFits 4 n s p` of `InputFacts` (available in `l2wEmitted_densed` as
`hLaid.1.1.guard.2`). The stub now carries that guard; `frontierL2W_signed_done` proves it. -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

/-- The bound of `physicalFullFoldRunFactors_channel_abs_le` at the L2 geometry. -/
theorem l2wm_read_abs_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (j : ℕ) (side : Bool) (i : ℕ) :
    |l2Read x hp hn source plan j side i| ≤
      (12 : ℤ)^(mid x hp+outer x hp)*((2 : ℤ)^(mid x hp+outer x hp)*2^(outer x hp))*
        2^(2*mid x hp) := by
  unfold l2Read
  by_cases hj : j%l2Copies x hp plan < l2Copies x hp plan
  · by_cases he : j/l2Copies x hp plan < slabWidth x hp
    · rw [dif_pos hj, dif_pos he]
      exact oracleLightPhysicalLowEndpointFactors_coeff_abs_le x hp hn source plan true
        ⟨j/l2Copies x hp plan,he⟩ ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hj⟩).2.1
        ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hj⟩).2.2 side
        ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hj⟩).1.val i
    · rw [dif_pos hj, dif_neg he, abs_zero]; positivity
  · rw [dif_neg hj, abs_zero]; positivity

/-- `M ≤ log₂ n/8+1` from `(s·p)^4 ≤ n`. -/
theorem l2wm_mid_le {x : OracleInst} (hp : 0 < x.p) (hFit : (x.s*x.p)^4 ≤ x.n) :
    mid x hp ≤ Nat.log 2 x.n/8+1 := by
  set L := Nat.log 2 x.n
  have hsp : x.s*x.p ≤ 4^(L/8+1) := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp (calc
    _ ≤ x.n := hFit
    _ ≤ 2^(L+1) := (Nat.lt_pow_succ_log_self (by decide) x.n).le
    _ ≤ 2^(2*(L/8+1)*4) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (4^(L/8+1))^4 := by simp only [pow_mul]; rfl)
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mpr hsp

theorem l2wm_mid_outer_le (x : OracleInst) (hp : 0 < x.p) :
    mid x hp+outer x hp ≤ 11*mid x hp := by
  have h : ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ ≤ 11*mid x hp := by
    apply Nat.ceil_le.mpr
    push_cast
    have : (0 : ℝ) ≤ (mid x hp : ℝ) := Nat.cast_nonneg _
    nlinarith
  show mid x hp+(⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊-mid x hp) ≤ 11*mid x hp
  omega

/-- (corrected `signed`) With the guard `(s·p)^4 ≤ n`, every ragged value fits `l2wWLow`. -/
theorem frontierL2W_signed_fit {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {pairC : ℕ} (_hGood : PlanGood x hp plan pairC)
    (hFit : (x.s*x.p)^4 ≤ x.n) {w : ℕ}
    (hw : l2wWLow (foldedScratchOracleTask.pars x) ≤ w) :
    ∀ c < l2Packed x hp plan, h2QSigned w (l2RaggedValue x hp hn source plan c) := by
  intro c _
  classical
  set M := mid x hp
  set k := outer x hp
  set L := Nat.log 2 x.n
  have hpn : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hw' : 9*(L+2)+64 ≤ w := by
    have := hw; unfold l2wWLow at this; rw [hpn] at this; exact this
  have hM := l2wm_mid_le hp hFit
  have hT := l2wm_mid_outer_le x hp
  -- the exponent
  have hE : 6*(M+k)+2*M < w-1 := by
    have : 8*(L/8) ≤ L := Nat.mul_div_le L 8
    omega
  -- the bound
  have hB : (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M) < (2 : ℤ)^(w-1) := by
    have h12 : (12 : ℤ)^(M+k) ≤ 2^(4*(M+k)) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hk : (2 : ℤ)^k ≤ 2^(M+k) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M)
        ≤ 2^(4*(M+k))*(2^(M+k)*2^(M+k))*2^(2*M) := by gcongr
      _ = 2^(6*(M+k)+2*M) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ < 2^(w-1) := pow_lt_pow_right₀ (by norm_num) hE
  -- the value is a single read or zero
  have hval : |l2RaggedValue x hp hn source plan c| ≤
      (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M) := by
    by_cases hex : ∃ j side i, j < l2Jobs x hp plan ∧ i < l2Active x hp plan j ∧
        selectorLowRaggedTarget (l2Active x hp plan) j side i = c
    · obtain ⟨j,side,i,hj,hi,rfl⟩ := hex
      rw [l2RaggedValue_target x hp hn source plan hj side hi]
      exact l2wm_read_abs_le x hp hn source plan j side i
    · have h0 : l2RaggedValue x hp hn source plan c = 0 := by
        unfold l2RaggedValue
        refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun side _ =>
          Finset.sum_eq_zero fun i hi => ?_
        rw [ite_eq_right_iff.2]
        intro h
        exact (hex ⟨j,side,i,Finset.mem_range.1 hj,Finset.mem_range.1 hi,h⟩).elim
      rw [h0,abs_zero]; positivity
  have := abs_le.1 (hval.trans hB.le)
  exact ⟨this.1,lt_of_le_of_lt (le_abs_self _) (hval.trans_lt hB)⟩

theorem frontierL2W_signed_done : type_of% @APSPResearch.Frontier.frontierL2W_signed :=
  fun hGood hFit _ hw => frontierL2W_signed_fit hGood hFit hw

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2W_signed_done

end

/-! ### merged from `FrontierL2_Build_EmitTilesHi` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: `l2et_hi`

The region `[128, hi)` of the explicit placement, with the junk arena, fits below `2^(w-1)`:
the arena of depth `d` spans at most `(4·rank)^(d+5)` cells, the depth is at most `2·mid+2`, and
the ragged width and the job count are polynomial in `n`, while `w = l2weW·(log₂ n+2)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2eh_choose_sum_le (m N : ℕ) : ∑ k ∈ Finset.range m, N.choose k ≤ 2^N := by
  calc ∑ k ∈ Finset.range m, N.choose k ≤ ∑ k ∈ Finset.range ((N+1)+m), N.choose k :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ = ∑ k ∈ Finset.range (N+1), N.choose k := by
        have h0 : ∑ i ∈ Finset.range m, N.choose (N+1+i) = 0 :=
          Finset.sum_eq_zero (fun i _ => Nat.choose_eq_zero_of_lt (by omega))
        rw [Finset.sum_range_add, h0, add_zero]
    _ = 2^N := Nat.sum_range_choose N

theorem l2eh_trace_le {a b Q : ℕ} (ha : a ≤ Q) (hb : b ≤ Q) (n : ℕ) :
    selectorTraceSpace a b n ≤ (2*Q)^n := by
  induction n with
  | zero => simp [selectorTraceSpace]
  | succ n ih =>
    have h1 : b*selectorTraceSpace a b n ≤ Q*(2*Q)^n := Nat.mul_le_mul hb ih
    have h2 : a^(n+1) ≤ Q*(2*Q)^n := by
      rw [pow_succ']
      exact Nat.mul_le_mul ha ((Nat.pow_le_pow_left ha n).trans (Nat.pow_le_pow_left (by omega) n))
    simp only [selectorTraceSpace]
    calc _ ≤ Q*(2*Q)^n+Q*(2*Q)^n := Nat.add_le_add h1 h2
      _ = (2*Q)^(n+1) := by ring

theorem l2eh_visit_le {a b Q : ℕ} (ha : a ≤ Q) (hb : b ≤ Q) (hQ : 1 ≤ Q) (n : ℕ) :
    SelectorBuildTask.visitFuel a b n ≤ (4*Q)^(n+1) := by
  induction n with
  | zero => simp [SelectorBuildTask.visitFuel]; omega
  | succ n ih =>
    simp only [SelectorBuildTask.visitFuel]
    have hX4 : 4*Q ≤ (4*Q)^(n+1) := Nat.le_self_pow (by omega) _
    have h1 : b*(SelectorBuildTask.visitFuel a b n+1) ≤ Q*(2*(4*Q)^(n+1)) :=
      Nat.mul_le_mul hb (by omega)
    have h1' : Q*(2*(4*Q)^(n+1)) = 2*(Q*(4*Q)^(n+1)) := by ring
    have h2 : a^(n+1) ≤ (4*Q)^(n+1) :=
      (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_left (by omega) _)
    have h3 : (4*Q)^(n+1+1) = 4*(Q*(4*Q)^(n+1)) := by rw [pow_succ]; ring
    have h4 : (4*Q)^(n+1) ≤ Q*(4*Q)^(n+1) := Nat.le_mul_of_pos_left _ hQ
    rw [h3]
    omega

theorem l2eh_arena_le (st R I C Q d : ℕ) (hQ : 1 ≤ Q) (h1 : R*I ≤ Q) (h2 : I*C ≤ Q)
    (h3 : R*C ≤ Q) :
    (SelectorTileArena.mk st R I C Q d).endAddress+1 ≤ st+(4*Q)^(d+5) := by
  simp only [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
    SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
    SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
    SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
    SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,SelectorTileArena.reserve,
    SelectorTileArena.outWidth,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth]
  have hX4 : 4*Q ≤ (4*Q)^(d+1) := Nat.le_self_pow (by omega) _
  have hpw : ∀ a ≤ Q, a^d ≤ (4*Q)^(d+1) := fun a ha =>
    (Nat.pow_le_pow_left (show a ≤ 4*Q by omega) d).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hS : ∀ a ≤ Q, ∀ b ≤ Q, selectorTraceSpace a b d ≤ (4*Q)^(d+1) := fun a ha b hb =>
    (l2eh_trace_le ha hb d).trans
      ((Nat.pow_le_pow_left (by omega) d).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hXQ : (4*Q)^(d+1) ≤ Q*(4*Q)^(d+1) := Nat.le_mul_of_pos_left _ hQ
  have hV : ∀ a ≤ Q, ∀ b ≤ Q, 6*(1+2*b)*SelectorBuildTask.visitFuel a b d ≤ 18*(Q*(4*Q)^(d+1)) :=
    fun a ha b hb => by
      have := l2eh_visit_le ha hb hQ d
      calc 6*(1+2*b)*SelectorBuildTask.visitFuel a b d ≤ 6*(1+2*Q)*(4*Q)^(d+1) :=
            Nat.mul_le_mul (by omega) this
        _ = 6*(4*Q)^(d+1)+12*(Q*(4*Q)^(d+1)) := by ring
        _ ≤ _ := by omega
  have hd : d ≤ (4*Q)^(d+1) :=
    (Nat.lt_two_pow_self (n := d)).le.trans
      ((Nat.pow_le_pow_left (by omega) d).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hQQ : Q*Q ≤ Q*(4*Q)^(d+1) := Nat.mul_le_mul_left Q (by omega)
  have p1 : Q*(R*I) ≤ Q*Q := Nat.mul_le_mul_left Q h1
  have p2 : Q*(I*C) ≤ Q*Q := Nat.mul_le_mul_left Q h2
  have p3 : R*C*Q ≤ Q*Q := Nat.mul_le_mul_right Q h3
  have e1 := hpw (R*I) h1
  have e2 := hpw (I*C) h2
  have e3 := hpw Q le_rfl
  have s1 := hS Q le_rfl (R*I) h1
  have s2 := hS Q le_rfl (I*C) h2
  have s3 := hS (R*C) h3 Q le_rfl
  have v1 := hV Q le_rfl (R*I) h1
  have v2 := hV Q le_rfl (I*C) h2
  have v3 := hV (R*C) h3 Q le_rfl
  have hfin : 256*(Q*(4*Q)^(d+1)) ≤ (4*Q)^(d+5) := by
    have e : (4*Q)^(d+5) = (4*Q)^4*(4*Q)^(d+1) := by
      rw [← pow_add]; congr 1; omega
    have hq4 : Q ≤ Q^4 := Nat.le_self_pow (by norm_num) Q
    have e4 : (4*Q)^4 = 256*Q^4 := by ring
    rw [e, e4]
    calc 256*(Q*(4*Q)^(d+1)) = (256*Q)*(4*Q)^(d+1) := by ring
      _ ≤ (256*Q^4)*(4*Q)^(d+1) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem l2eh_act : l2wAction.rank < 2^l2weAct ∧ l2wAction.formula.scale.toNat < 2^l2weAct := by
  have h : l2wAction.rank+l2wAction.formula.scale.toNat+(l2wAction.words.map Int.natAbs).sum+2 <
      2^(Nat.log 2 (l2wAction.rank+l2wAction.formula.scale.toNat+
        (l2wAction.words.map Int.natAbs).sum+2)+1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  unfold l2weAct
  constructor <;> omega

theorem l2eh_span_le (d : ℕ) : l2weSpan d ≤ 2^((l2weAct+2)*(d+5)) := by
  obtain ⟨t, ht, hR, hI, hC, -, h1, h2, h3⟩ := l2wAction_spec
  have hQ : 1 ≤ l2wAction.rank := by
    have : 0 < l2wAction.rows*l2wAction.inner := by rw [hR, hI]; positivity
    omega
  have hA := l2eh_act.1
  have hE := l2eh_arena_le 0 l2wAction.rows l2wAction.inner l2wAction.cols l2wAction.rank d hQ h1 h2 h3
  have h4 : 2^(l2weAct+2) = 4*2^l2weAct := by ring
  calc l2weSpan d ≤ 0+(4*l2wAction.rank)^(d+5) := hE
    _ ≤ (2^(l2weAct+2))^(d+5) := by
        rw [zero_add]; exact Nat.pow_le_pow_left (by omega) _
    _ = _ := by rw [← pow_mul]

theorem l2eh_depth_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} [NeZero (outer x hp)]
    (hW : l2Win x hp ≤ outer x hp) (g : L2WGroup (mid x hp) (outer x hp)) :
    l2wDepth x hp hW g ≤ 2*mid x hp+2 := by
  obtain ⟨t, ht, -, hI, -⟩ := l2wAction_spec
  have hI2 : 1 < l2wAction.inner := by rw [hI]; exact Nat.one_lt_pow ht.ne' (by norm_num)
  have hsum : l2wInner x hp hW g ≤ 2^(l2Win x hp) := by
    unfold l2wInner
    rw [Fin.sum_univ_eq_sum_range (fun j => (l2Win x hp).choose j)]
    exact l2eh_choose_sum_le _ _
  have hc : Nat.clog l2wAction.inner (l2wInner x hp hW g) ≤ l2Win x hp :=
    (Nat.clog_le_iff_le_pow hI2).mpr (hsum.trans (Nat.pow_le_pow_left hI2 _))
  have hW2 : l2Win x hp ≤ 2*mid x hp+1 := by unfold l2Win; omega
  unfold l2wDepth
  omega

theorem l2eh_packed_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp} {pairC : ℕ}
    (hFit : (x.s*x.p)^4 ≤ x.n) (hGood : PlanGood x hp plan pairC) :
    l2Packed x hp plan ≤ 2^(4*Nat.log 2 x.n+16) := by
  have hM := l2wm_mid_le hp hFit
  have hT := l2wm_mid_outer_le x hp
  have hAct (j : ℕ) : l2Active x hp plan j ≤ selectorLowFullFoldCutoff (mid x hp) := by
    unfold l2Active; omega
  have hSum : l2Packed x hp plan ≤ 2*(l2Jobs x hp plan*selectorLowFullFoldCutoff (mid x hp)) := by
    unfold l2Packed selectorLowRaggedPrefix
    have := Finset.sum_le_sum (s := Finset.range (l2Jobs x hp plan)) (fun j _ => hAct j)
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at this
    omega
  have hcop : l2Copies x hp plan ≤ 2^(4*mid x hp) := by
    unfold l2Copies selectorLowChannelCardPrefix
    rw [lowRunSite_card]
    have h1 := l2eh_choose_sum_le (selectorLowFullFoldCutoff (mid x hp)) (2*mid x hp)
    have h2 : plan.shiftsL.length*plan.shiftsR.length ≤ 2^mid x hp*2^mid x hp :=
      Nat.mul_le_mul hGood.1 hGood.2.1
    calc _ ≤ 2^(2*mid x hp)*(2^mid x hp*2^mid x hp) := Nat.mul_le_mul h1 h2
      _ = 2^(4*mid x hp) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hMp := Nat.lt_two_pow_self (n := mid x hp)
  have hcut : selectorLowFullFoldCutoff (mid x hp) ≤ 2^(mid x hp) :=
    (selectorLowFullFoldCutoff_le _).trans (by omega)
  have hruns : runs x hp ≤ 2^(mid x hp+5) := by
    have : 2^(mid x hp+5) = 32*2^(mid x hp) := by ring
    show 2*(mid x hp+outer x hp)+1 ≤ _
    omega
  have hs : x.s ≤ x.n := by
    have h1 : x.s ≤ x.s*x.p := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne x.p))
    have h2 : x.s*x.p ≤ (x.s*x.p)^4 := Nat.le_self_pow (by norm_num) _
    omega
  have hn2 : x.n < 2^(Nat.log 2 x.n+1) := Nat.lt_pow_succ_log_self (by decide) x.n
  have hlen : x.len ≤ 2^(3*Nat.log 2 x.n+4) := by
    have e : 2^(Nat.log 2 x.n+2) = 2*2^(Nat.log 2 x.n+1) := by ring
    have hq : (x.n+x.s-1)/x.s ≤ 2^(Nat.log 2 x.n+2) := (Nat.div_le_self _ _).trans (by omega)
    have hnn : x.n*x.n ≤ 2^(Nat.log 2 x.n+1)*2^(Nat.log 2 x.n+1) := Nat.mul_le_mul hn2.le hn2.le
    show (x.n+x.s-1)/x.s*(x.n*x.n) ≤ _
    calc _ ≤ 2^(Nat.log 2 x.n+2)*(2^(Nat.log 2 x.n+1)*2^(Nat.log 2 x.n+1)) := Nat.mul_le_mul hq hnn
      _ = 2^(3*Nat.log 2 x.n+4) := by rw [← pow_add, ← pow_add]; congr 1; omega
  calc l2Packed x hp plan
      ≤ 2*(x.len*runs x hp*l2Copies x hp plan*selectorLowFullFoldCutoff (mid x hp)) := hSum
    _ ≤ 2*(2^(3*Nat.log 2 x.n+4)*2^(mid x hp+5)*2^(4*mid x hp)*2^(mid x hp)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hlen hruns) hcop) hcut)
    _ = 2^(1+(3*Nat.log 2 x.n+4)+(mid x hp+5)+4*mid x hp+mid x hp) := by ring
    _ ≤ 2^(4*Nat.log 2 x.n+16) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem l2eh_len_le {M k : ℕ} (D : List (L2WJob M k)) (h : ∀ J ∈ D, 1 ≤ l2weCnt J) :
    D.length ≤ (D.map l2weCnt).sum := by
  induction D with
  | nil => simp
  | cons J D ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := h J (by simp)
    have h2 := ih (fun J' hJ' => h J' (by simp [hJ']))
    omega

theorem l2eh_blk_le {M k : ℕ} (w S : ℕ) (D : List (L2WJob M k)) (h : ∀ J ∈ D, l2weSpan J.depth ≤ S) :
    (D.map (l2weBlk w)).sum ≤ (D.map l2weCnt).sum+D.length*(6+w+S) := by
  induction D with
  | nil => simp
  | cons J D ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := h J (by simp)
    have h2 := ih (fun J' hJ' => h J' (by simp [hJ']))
    have h3 : l2weBits w J.depth ≤ w := by unfold l2weBits; omega
    have h4 : (D.length+1)*(6+w+S) = D.length*(6+w+S)+(6+w+S) := by ring
    have h5 : l2weBlk w J = l2weCnt J+6+l2weBits w J.depth+l2weSpan J.depth := rfl
    rw [h4, h5]
    omega

theorem l2et_hi_done : type_of% @APSPResearch.Frontier.l2et_hi := by
  intro x _ hp hn source plan pairC hP hFit hGood D hD w
  have hw : w = 200*Nat.log 2 x.n+400+64*(l2weAct*Nat.log 2 x.n)+128*l2weAct := by
    show l2weW*(Nat.log 2 x.n+2) = _
    unfold l2weW; ring
  have hM := l2wm_mid_le hp hFit
  have hAct := l2eh_act
  obtain ⟨G, hGd⟩ : ∃ G, G = 2^(5*Nat.log 2 x.n+21) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = 2^((l2weAct+2)*(Nat.log 2 x.n+9)) := ⟨_, rfl⟩
  have hZ : (l2weAct+2)*(Nat.log 2 x.n+9) =
      l2weAct*Nat.log 2 x.n+9*l2weAct+2*Nat.log 2 x.n+18 := by ring
  have hspan : ∀ d ≤ Nat.log 2 x.n+4, l2weSpan d ≤ Y := fun d hd => by
    rw [hYd]
    exact (l2eh_span_le d).trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega)))
  have hwY : w ≤ Y := by
    have hA2 := Nat.lt_two_pow_self (n := l2weAct)
    have hL2 := Nat.lt_two_pow_self (n := Nat.log 2 x.n)
    have e1 : 2^(l2weAct+8) = 256*2^l2weAct := by ring
    have e2 : 2^(Nat.log 2 x.n+1) = 2*2^(Nat.log 2 x.n) := by ring
    have hwE : w = (200+64*l2weAct)*(Nat.log 2 x.n+2) := by rw [hw]; ring
    calc w = (200+64*l2weAct)*(Nat.log 2 x.n+2) := hwE
      _ ≤ 2^(l2weAct+8)*2^(Nat.log 2 x.n+1) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2^(l2weAct+8+(Nat.log 2 x.n+1)) := by rw [← pow_add]
      _ ≤ Y := by rw [hYd]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hG1 : 1 ≤ G := by rw [hGd]; exact Nat.one_le_two_pow
  have hY1 : 1 ≤ Y := by rw [hYd]; exact Nat.one_le_two_pow
  have hGY : G ≤ G*Y := Nat.le_mul_of_pos_right _ hY1
  have hYG : Y ≤ G*Y := Nat.le_mul_of_pos_left _ hG1
  have hfin : ∀ c, c ≤ 512*(G*Y) → c ≤ 2^(w-1) := fun c hc => hc.trans (by
    rw [hGd, hYd, show (512 : ℕ) = 2^9 by norm_num, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega))
  have hs0 := hspan 0 (by omega)
  rcases hD with ⟨h0, rfl⟩ | ⟨_, hW, hG⟩
  · have hP0 := l2et_outer0_done (plan := plan) hP h0
    refine ⟨?_, fun j => j.elim0⟩
    unfold l2weHi l2weBank l2weBase l2weStage
    simp only [List.map_nil, List.sum_nil, List.length_nil, hP0]
    apply hfin
    omega
  · have hcnt := (l2et_count_done hG).1
    have hmem : ∀ J ∈ D, J.depth ≤ Nat.log 2 x.n+4 ∧ 1 ≤ l2weCnt J := by
      intro J hJ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hJ
      have hs : D[i].depth = l2wDepth x hp hW D[i].grp ∧ 0 < D[i].rows.length ∧ _ ∧
          0 < D[i].cols.length ∧ _ := hG.2.2.1 ⟨i, hi⟩
      have := l2eh_depth_le hW D[i].grp
      refine ⟨by omega, ?_⟩
      unfold l2weCnt; exact Nat.mul_pos hs.2.1 hs.2.2.2.1
    have hlen := l2eh_len_le D (fun J hJ => (hmem J hJ).2)
    have hblk := l2eh_blk_le w Y D (fun J hJ => hspan _ (hmem J hJ).1)
    have hpk := l2eh_packed_le hFit hGood
    have hT := l2wm_mid_outer_le x hp
    have hout : outer x hp ≤ 2^(Nat.log 2 x.n+5) := by
      have hMp := Nat.lt_two_pow_self (n := mid x hp)
      have e : 2^(mid x hp+4) = 16*2^(mid x hp) := by ring
      have : outer x hp ≤ 2^(mid x hp+4) := by omega
      exact this.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hK : outer x hp*l2Packed x hp plan ≤ G := by
      rw [hGd]
      refine (Nat.mul_le_mul hout hpk).trans ?_
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpkG : l2Packed x hp plan ≤ G := by
      rw [hGd]; exact hpk.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hDY : D.length*(6+w+Y) ≤ 6*G+2*(G*Y) := by
      have hDG : D.length ≤ G := by omega
      calc D.length*(6+w+Y) ≤ G*(6+2*Y) := Nat.mul_le_mul hDG (by omega)
        _ = 6*G+2*(G*Y) := by ring
    refine ⟨?_, ?_⟩
    · unfold l2weHi l2weBank l2weBase l2weStage
      apply hfin
      omega
    · intro j
      have hd := (hmem D[j] (List.getElem_mem _)).1
      have e : l2weAct*(Nat.log 2 x.n+4) = l2weAct*Nat.log 2 x.n+4*l2weAct := by ring
      have hAd : l2weAct*D[j].depth ≤ l2weAct*(Nat.log 2 x.n+4) := Nat.mul_le_mul_left _ hd
      unfold l2weDiv
      calc l2wAction.formula.scale.toNat^D[j].depth ≤ (2^l2weAct)^D[j].depth :=
            Nat.pow_le_pow_left hAct.2.le _
        _ = 2^(l2weAct*D[j].depth) := by rw [← pow_mul]
        _ < 2^(w-1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2et_hi_done

end

/-! ### merged from `FrontierL2_Build_EmitTilesDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: the composition from the proved parts

`frontierL2WE_tiles` from every proved part, with the value bound `l2et_value` as the one
remaining hypothesis (its proof is `l2et_value_done`, in `FrontierL2_Build_EmitTilesValue*`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (composition, proved parts) -/
theorem frontierL2WE_tiles_of_value (l2et_value : type_of% @APSPResearch.Frontier.l2et_value) :
    type_of% @APSPResearch.Frontier.frontierL2WE_tiles := by
  intro x _ hp hn source plan pairC D hP hFit hGood hD lim hword spec _hspec
  obtain ⟨hHi,hDiv⟩ := l2et_hi_done hP hFit hGood hD
  have hw3 : 3 ≤ l2weWid (foldedScratchOracleTask.pars x) := by
    have := l2weWid_ge (foldedScratchOracleTask.pars x); omega
  have hge := l2we_hi_ge (l2weWid (foldedScratchOracleTask.pars x)) (l2Packed x hp plan) D
  have hJ := l2et_junkOk hw3 (by omega)
  rcases hD with ⟨h0,rfl⟩ | ⟨inst,hW,hDg⟩
  · have hWid0 := l2et_outer0_done (plan := plan) hP h0
    obtain ⟨hLay,hPure,hLeft⟩ := l2et_layout_done (x := x) (hp := hp) (plan := plan) (D := [])
      (Aof := fun _ _ _ => 0) (Bof := fun _ _ _ => 0) (junk := l2etJunk hJ) (spec := spec) (lim := lim)
      (fun j => j.elim0) (by rw [h0, Nat.zero_mul]; rfl) (by rw [hWid0]; exact Nat.zero_le _) (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) (fun j => j.elim0) hHi (fun j => j.elim0) hword
    exact ⟨l2etTiles x hp plan _ _ [] (fun _ _ _ => 0) (fun _ _ _ => 0) (l2etJunk hJ) spec,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,Or.inl ⟨h0,rfl⟩,hLay,hPure,hLeft,fun j => j.elim0⟩
  · obtain ⟨hCnt,hStart,hTgt,hInj⟩ := l2et_count_done hDg
    have hV := l2et_value hP hFit hGood hDg
    have hOk := l2et_ok_done hStart hTgt (fun j => (hV j).1) hHi
    have hk : 1 ≤ outer x hp := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    obtain ⟨hLay,hPure,hLeft⟩ := l2et_layout_done (junk := l2etJunk hJ) (spec := spec) (lim := lim)
      hOk hCnt (by rw [hCnt]; exact Nat.le_mul_of_pos_left _ hk) hStart hTgt hInj
      (fun j => ⟨(hV j).2.1,(hV j).2.2⟩) hHi hDiv hword
    exact ⟨l2etTiles x hp plan _ _ D (l2etA x hp hn source plan hW D) (l2etB x hp hn source plan hW D)
      (l2etJunk hJ) spec,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,Or.inr ⟨inst,hW,hDg,l2et_realize_done hDg hOk⟩,
      hLay,hPure,hLeft,l2et_words_done hOk⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WE_tiles_of_value

end

/-! ### merged from `FrontierL2_Build_EmitTilesValueSum` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: the product bound and the arithmetic of the value part

`ev_val_bound`: a product of a panel `A` with entries of absolute value at most `1`, vanishing
from column `m` on, and a panel `B` with entries at most `Bb`, is at most `m·Bb`.
`ev_arith`: the exponent budget `11(M+k)+2+d·act < w`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix

noncomputable section

theorem ev_val_bound (d nc : ℕ) (A B : ℕ → ℕ → ℤ) (m : ℕ) (Bb : ℤ)
    (hA : ∀ r c, |A r c| ≤ 1) (hA0 : ∀ r c, m ≤ c → A r c = 0) (hB : ∀ c v, |B c v| ≤ Bb) (t : ℕ) :
    |l2etVal d nc A B t| ≤ m*Bb := by
  have hB0 : 0 ≤ Bb := (abs_nonneg _).trans (hB 0 0)
  unfold l2etVal
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ c : Fin d → Fin l2wAction.inner,
        (if (finFunctionFinEquiv c).val < m then Bb else 0) := by
        apply Finset.sum_le_sum
        intro c _
        split_ifs with h
        · rw [abs_mul]
          calc _ ≤ 1 * Bb := mul_le_mul (hA _ _) (hB _ _) (abs_nonneg _) zero_le_one
            _ = Bb := one_mul _
        · have : A (finFunctionFinEquiv (l2etRow d nc t)).val (finFunctionFinEquiv c).val = 0 :=
            hA0 _ _ (not_lt.mp h)
          have e : l2etMA d A (l2etRow d nc t) c = 0 := this
          change |l2etMA d A (l2etRow d nc t) c * _| ≤ 0
          rw [e]; simp
    _ = ∑ i : Fin (l2wAction.inner^d), (if i.val < m then Bb else 0) :=
        Fintype.sum_equiv finFunctionFinEquiv _ _ (fun c => rfl)
    _ = ∑ i ∈ Finset.range (l2wAction.inner^d), (if i < m then Bb else 0) :=
        Fin.sum_univ_eq_sum_range (fun i => if i < m then Bb else 0) _
    _ ≤ m*Bb := by
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hB0
        have : (Finset.range (l2wAction.inner^d)).filter (fun i => i < m) ⊆ Finset.range m := by
          intro i hi
          simpa using (Finset.mem_filter.mp hi).2
        exact_mod_cast (Finset.card_le_card this).trans (by simp)

theorem ev_arith (M k L d act w : ℕ) (hM : M ≤ L/8+1) (hMk : M+k ≤ 11*M) (hd : d ≤ k+1)
    (hw : w = (200+64*act)*(L+2)) : 11*(M+k)+2+d*act < w := by
  have h1 : (k+1)*act ≤ 64*((L+2)*act) := by
    have : k+1 ≤ 64*(L+2) := by omega
    calc (k+1)*act ≤ (64*(L+2))*act := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have h2 : d*act ≤ (k+1)*act := Nat.mul_le_mul_right _ hd
  have h3 : w = 200*(L+2)+64*((L+2)*act) := by rw [hw]; ring
  omega

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.ev_val_bound
#print axioms APSPResearch.Frontier.ev_arith

end

/-! ### merged from `FrontierL2_Build_EmitTilesValue` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: the value part

`l2et_value_done : type_of% @l2et_value`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

theorem ev_inner_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hW : l2Win x hp ≤ outer x hp}
    (g : L2WGroup (mid x hp) (outer x hp)) : l2wInner x hp hW g ≤ 2^outer x hp := by
  unfold l2wInner
  rw [Fin.sum_univ_eq_sum_range (fun j => (l2Win x hp).choose j)]
  calc _ ≤ ∑ j ∈ Finset.range (l2Win x hp+1), (l2Win x hp).choose j := by
        apply Finset.sum_le_sum_of_ne_zero
        intro j _ hj
        have : j ≤ l2Win x hp := by
          by_contra h
          exact hj (Nat.choose_eq_zero_of_lt (not_le.mp h))
        simpa using Nat.lt_succ_of_le this
    _ = 2^l2Win x hp := Nat.sum_range_choose _
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hW

theorem ev_inner_ge : 2 ≤ l2wAction.inner := by
  obtain ⟨t,ht,-,h,-⟩ := l2wAction_spec
  rw [h]
  calc 2 ≤ 2^10 := by norm_num
    _ ≤ (2^10)^t := Nat.le_self_pow (by omega) _

theorem ev_depth_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hW : l2Win x hp ≤ outer x hp}
    (g : L2WGroup (mid x hp) (outer x hp)) : l2wDepth x hp hW g ≤ outer x hp+1 := by
  unfold l2wDepth
  have : Nat.clog l2wAction.inner (l2wInner x hp hW g) ≤ outer x hp := by
    rw [Nat.clog_le_iff_le_pow (by have := ev_inner_ge; omega)]
    exact (ev_inner_le g).trans (Nat.pow_le_pow_left ev_inner_ge _)
  omega

theorem ev_log_scale (d : ℕ) : Nat.log 2 (l2weDiv d) ≤ d*l2weAct := by
  have hs : l2wAction.formula.scale.toNat < 2^l2weAct := by
    unfold l2weAct
    refine lt_of_le_of_lt ?_ (Nat.lt_pow_succ_log_self (by norm_num) _)
    omega
  have hne : l2weDiv d ≠ 0 := (l2weDiv_pos d).ne'
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [l2weDiv]
  · have : l2weDiv d < 2^(d*l2weAct) := by
      unfold l2weDiv
      rw [mul_comm, pow_mul]
      exact Nat.pow_lt_pow_left hs hd.ne'
    exact (Nat.log_lt_of_lt_pow hne this).le

theorem ev_A_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
    (J : L2WJob (mid x hp) (outer x hp)) (r c : ℕ) :
    |l2wAEntry x hp hn source plan hW J r c| ≤ 1 ∧
      (l2wInner x hp hW J.grp ≤ c → l2wAEntry x hp hn source plan hW J r c = 0) := by
  unfold l2wAEntry
  constructor
  · split_ifs with h
    · unfold selectorLowGroupedDegreeSelector lowWindowSelectorRow
      split_ifs <;> simp
    · simp
  · intro hc
    rw [dite_eq_right_iff.mpr (fun h => absurd h.2 (not_lt.mpr hc))]

theorem ev_pow_bound (M k : ℕ) :
    (2 : ℤ)^k*(4^(k+k)*((12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M))) ≤ 2^(11*(M+k)) := by
  have h4 : (4 : ℤ)^(k+k) = 2^(2*(k+k)) := by rw [pow_mul]; norm_num
  have h12 : (12 : ℤ)^(M+k) ≤ 2^(4*(M+k)) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc (2 : ℤ)^k*(4^(k+k)*((12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M)))
      ≤ 2^k*(2^(2*(k+k))*(2^(4*(M+k))*((2 : ℤ)^(M+k)*2^k)*2^(2*M))) := by
        rw [h4]; gcongr
    _ = 2^(k+(2*(k+k)+(4*(M+k)+((M+k)+k)+2*M))) := by ring
    _ ≤ 2^(11*(M+k)) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem l2et_value_done : type_of% @l2et_value := by
  intro x _ hp hn source plan pairC hP hFit hGood _ hW D hD w j
  have hM := l2wm_mid_le hp hFit
  have hT := l2wm_mid_outer_le x hp
  have hw : w = (200+64*l2weAct)*(Nat.log 2 x.n+2) := rfl
  obtain ⟨hdep,-,-,-,-⟩ := hD.2.2.1 j
  have hd : D[j].depth ≤ outer x hp+1 := hdep ▸ ev_depth_le _
  have hlog := ev_log_scale D[j].depth
  have hAr := ev_arith (mid x hp) (outer x hp) (Nat.log 2 x.n) D[j].depth l2weAct w hM (by omega) hd hw
  obtain ⟨E, hE⟩ : ∃ E, E = 11*(mid x hp+outer x hp) := ⟨_, rfl⟩
  rw [← hE] at hAr
  have hBB1 : ∀ c v, |l2etB x hp hn source plan hW D j c v| ≤ 4^(outer x hp+outer x hp)*evCompB x hp := by
    intro c v
    have := ev_bentry_abs_le (hn := hn) (source := source) (plan := plan) (hW := hW) D[j] c v
    simpa [l2etB] using this
  have hP0 : (0 : ℤ) ≤ 4^(outer x hp+outer x hp)*evCompB x hp := by
    unfold evCompB evRawB; positivity
  have hpow := ev_pow_bound (mid x hp) (outer x hp)
  rw [← hE] at hpow
  have hk1 : (1 : ℤ) ≤ 2^(outer x hp) := one_le_pow₀ (by norm_num)
  have hBB2 : (4 : ℤ)^(outer x hp+outer x hp)*evCompB x hp ≤ 2^E := by
    refine le_trans ?_ hpow
    unfold evCompB evRawB
    nlinarith [hP0, hk1, show (0 : ℤ) ≤ 4^(outer x hp+outer x hp)*((12 : ℤ)^(mid x hp+outer x hp)*((2 : ℤ)^(mid x hp+outer x hp)*2^(outer x hp))*2^(2*mid x hp)) from by positivity]
  have hBB : ∀ c v, |l2etB x hp hn source plan hW D j c v| ≤ 2^E := fun c v => (hBB1 c v).trans hBB2
  have hAA : ∀ r c, |l2etA x hp hn source plan hW D j r c| ≤ 1 ∧
      (l2wInner x hp hW D[j].grp ≤ c → l2etA x hp hn source plan hW D j r c = 0) := by
    intro r c
    have := ev_A_le (hn := hn) (source := source) (plan := plan) (hW := hW) D[j] r c
    simpa [l2etA] using this
  have hSig : ∀ z : ℤ, |z| ≤ 2^E → h2QSigned w z := by
    intro z hz
    have h1 : (2 : ℤ)^E ≤ 2^(w-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℤ)^E < 2^(w-1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    obtain ⟨a,b⟩ := abs_le.mp hz
    exact ⟨by linarith,by linarith⟩
  refine ⟨?_,fun r c => hSig _ ?_,fun c v => hSig _ (hBB c v)⟩
  · intro t _
    have hv := ev_val_bound D[j].depth D[j].cols.length (l2etA x hp hn source plan hW D j)
      (l2etB x hp hn source plan hW D j) (l2wInner x hp hW D[j].grp)
      (4^(outer x hp+outer x hp)*evCompB x hp) (fun r c => (hAA r c).1) (fun r c => (hAA r c).2)
      hBB1 t
    have hm : (l2wInner x hp hW D[j].grp : ℤ) ≤ 2^(outer x hp) := by exact_mod_cast ev_inner_le _
    have h1 : |l2etVal D[j].depth D[j].cols.length (l2etA x hp hn source plan hW D j)
        (l2etB x hp hn source plan hW D j) t| ≤ 2^E :=
      hv.trans ((mul_le_mul_of_nonneg_right hm hP0).trans hpow)
    have hbits : E < l2weBits w D[j].depth := by unfold l2weBits; omega
    have h2 : (2 : ℤ)^E < 2^(l2weBits w D[j].depth) := pow_lt_pow_right₀ (by norm_num) hbits
    have h3 := h1.trans_lt h2
    rw [Int.abs_eq_natAbs] at h3
    exact_mod_cast h3
  · exact (hAA r c).1.trans (one_le_pow₀ (by norm_num))

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2et_value_done

end

/-! ### merged from `FrontierL2_Build_EmitTilesFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The low tile construction

`frontierL2WE_tiles`, from the tile parts and the entry value bound.
-/

namespace APSPResearch
namespace Frontier

theorem frontierL2WE_tiles_done : type_of% @frontierL2WE_tiles :=
  frontierL2WE_tiles_of_value l2et_value_done

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitListsDecMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists decode: arithmetic

* `l2wel_big`: `40000·(2n)² ≤ 2^w`.
* `l2wel_idx_lt`: `l2weIdx R C d a b < (RC)^d`; `l2wel_rel_idx_lt`: `rel d+i < span d` for
  `i < (RC)^d`.
* `l2wel_slot`: a slot of a good plan has `Q < slabWidth`, `c₁ < copies`, `c₂ < active c₁`.
* `l2wel_req_lt`: the request word is below `2·slab·S`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem l2wel_big (x : OracleInst) (hn : 0 < x.n) :
    40000*(2*x.n)^2 ≤ 2^l2weWid (foldedScratchOracleTask.pars x) := by
  have hw : l2weWid (foldedScratchOracleTask.pars x) = l2weW*(Nat.log 2 x.n+2) := rfl
  have hW : 200 ≤ l2weW := by unfold l2weW; omega
  have h1 : x.n < 2^(Nat.log 2 x.n+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2*x.n ≤ 2^(Nat.log 2 x.n+2) := by rw [pow_succ]; omega
  calc 40000*(2*x.n)^2 ≤ 2^16*(2^(Nat.log 2 x.n+2))^2 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h2 2)
    _ = 2^(2*Nat.log 2 x.n+20) := by rw [← pow_mul,← pow_add]; ring_nf
    _ ≤ 2^l2weWid (foldedScratchOracleTask.pars x) := by
        apply Nat.pow_le_pow_right (by norm_num)
        rw [hw]; nlinarith

theorem l2wel_idx_lt (R C d a b : ℕ) (hR : 0 < R) (hC : 0 < C) : l2weIdx R C d a b < (R*C)^d := by
  induction d with
  | zero => simp [l2weIdx]
  | succ d ih =>
    unfold l2weIdx at ih ⊢
    rw [Finset.sum_range_succ,pow_succ]
    have h1 : a/R^d%R < R := Nat.mod_lt _ hR
    have h2 : b/C^d%C < C := Nat.mod_lt _ hC
    have h3 : (a/R^d%R)*C+b/C^d%C+1 ≤ R*C := by
      have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this; omega
    have h4 : ((a/R^d%R)*C+b/C^d%C)*(R*C)^d+(R*C)^d ≤ (R*C)^d*(R*C) := by
      have := Nat.mul_le_mul_right ((R*C)^d) h3
      rw [Nat.add_mul,one_mul,mul_comm (R*C)] at this; exact this
    omega

theorem l2wel_rel_idx_lt (d i : ℕ) (hi : i < (l2wAction.rows*l2wAction.cols)^d) :
    l2weRel d+i < l2weSpan d := by
  obtain ⟨-,-,-,-,-,-,h7⟩ := l2et_arena_chain 0 d
  have h := selectorTraceAddress_mem (l2wAction.rows*l2wAction.cols) l2wAction.rank d
    (l2weArena 0 d).outputWork ⟨i,hi⟩
  unfold selectorTraceAddress at h
  unfold l2weRel l2weSpan
  have e1 : (l2weArena 0 d).rows*(l2weArena 0 d).cols = l2wAction.rows*l2wAction.cols := rfl
  have e2 : (l2weArena 0 d).rank = l2wAction.rank := rfl
  have e3 : (l2weArena 0 d).depth = d := rfl
  rw [e1,e2,e3] at h7
  simp only at h
  omega

section Slot

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}

theorem l2wel_slot {D : List (L2WJob (mid x hp) (outer x hp))}
    (hD : L2WPlanGood x hp hn source plan hW D) (j : ℕ) (hj : j < D.length) (a : ℕ)
    (ha : a < D[j].rows.length) (b : ℕ) (hb : b < D[j].cols.length) :
    ((D[j].cols[b].1*(x.n*x.n)+D[j].rows[a])*runs x hp+D[j].grp.run) < slabWidth x hp ∧
      D[j].cols[b].2.1 < l2Copies x hp plan ∧
      D[j].cols[b].2.2 < l2Active x hp plan D[j].cols[b].2.1 := by
  obtain ⟨ρ,s,h1,-,-,h4⟩ := hD.2.1 ⟨⟨j,hj⟩,(⟨a,ha⟩,⟨b,hb⟩)⟩
  simp only [Fin.getElem_fin] at h1 h4
  obtain ⟨hJ,hA⟩ := ρ.2
  have e1 : ρ.1.1 = ((D[j].cols[b].1*(x.n*x.n)+D[j].rows[a])*runs x hp+D[j].grp.run)*
      l2Copies x hp plan+D[j].cols[b].2.1 := by rw [h1]; rfl
  have e2 : D[j].cols[b].2.1 = ρ.1.1%l2Copies x hp plan := by rw [h4]; rfl
  have e3 : D[j].cols[b].2.2 = ρ.1.2.2 := by rw [h4]; rfl
  have hJ' : ρ.1.1 < slabWidth x hp*l2Copies x hp plan := hJ
  have hc : 0 < l2Copies x hp plan := by
    rcases Nat.eq_zero_or_pos (l2Copies x hp plan) with h|h
    · rw [h] at hJ'; simp at hJ'
    · exact h
  have hc1 : D[j].cols[b].2.1 < l2Copies x hp plan := by rw [e2]; exact Nat.mod_lt _ hc
  refine ⟨?_,hc1,?_⟩
  · by_contra hQ
    rw [not_lt] at hQ
    have : slabWidth x hp*l2Copies x hp plan ≤
        ((D[j].cols[b].1*(x.n*x.n)+D[j].rows[a])*runs x hp+D[j].grp.run)*l2Copies x hp plan :=
      Nat.mul_le_mul_right _ hQ
    omega
  · rw [e3,e2,← l2we_active_mod]; exact hA

end Slot

theorem l2wel_req_lt (Q S slab pre act c2 side : ℕ) (hQ : Q < slab) (hc2 : c2 < act) (hs : side ≤ 1)
    (hS : pre+act ≤ S) : 2*(Q*S+pre)+side*act+c2 < 2*slab*S := by
  have h1 : (Q+1)*S ≤ slab*S := Nat.mul_le_mul_right _ hQ
  have h2 : side*act ≤ act := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h|h <;> simp [h]
  nlinarith

theorem l2wel_pre_act (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) {c : ℕ}
    (hc : c < l2Copies x hp plan) :
    l2wePre x hp plan c+l2Active x hp plan c ≤ l2weS1 x hp plan := by
  unfold l2wePre l2weS1
  rw [← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hc)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitListsDecWords` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists decode: the word bounds of the walk

`l2wel_words`: from `hi+200 ≤ 2^(w-1)`, the divisors below `2^(w-1)` and the slot facts, the
fields `bits`, `wGeo`, `wTop`, `wOff`, `wQ`, `wReq` of `L2welWF`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem l2wel_log_bits {w d : ℕ} (hw : 2 ≤ w) (h : l2weDiv d < 2^(w-1)) :
    Nat.log 2 (l2weDiv d)+2 ≤ w := by
  have hpos := l2weDiv_pos d
  have := Nat.log_lt_of_lt_pow (by omega) h
  omega

set_option maxHeartbeats 4000000 in
theorem l2wel_words {lim : Limits} {Mm kk : ℕ} (c : L2welCfg Mm kk) (E : L2welData)
    (hw2 : 2 ≤ c.w)
    (hHi : c.P0+(c.D.map (l2weBlk c.w)).sum+200 ≤ 2^(c.w-1))
    (hDiv : ∀ j < c.t, l2weDiv (c.depF j) < 2^(c.w-1))
    (hword : ((4*(2^c.w)^2+4*2^c.w+16 : ℕ) : ℤ) ≤ lim.word)
    (hslabW : (c.slab : ℤ) ≤ lim.word)
    (hRC : ∀ j < c.t, c.nrF j ≤ l2wAction.rows^(c.depF j) ∧ c.ncF j ≤ l2wAction.cols^(c.depF j))
    (hslot : ∀ j < c.t, ∀ a < c.nrF j, ∀ b < c.ncF j, (c.jcfg c.w E j).Q a b < c.slab ∧
      E.c1 j b < c.copies ∧ E.c2 j b < E.act (E.c1 j b))
    (hside : ∀ j < c.t, E.side j ≤ 1)
    (hpa : ∀ q < c.copies, E.pre q+E.act q ≤ c.S) :
    (∀ j < c.t, Nat.log 2 (l2weDiv (c.depF j))+2 ≤ c.w) ∧
    (∀ j < c.t, ((c.w+2*l2weDiv (c.depF j)+2*l2weSpan (c.depF j)+4 : ℕ) : ℤ) ≤ lim.word) ∧
    ((c.P0+(c.D.map (l2weBlk c.w)).sum : ℕ) : ℤ) ≤ lim.word ∧
    (∀ j < c.t, ∀ a < c.nrF j, ∀ b < c.ncF j, ((c.jcfg c.w E j).offV a b : ℤ) ≤ lim.word) ∧
    (∀ j < c.t, ∀ a < c.nrF j, ∀ b < c.ncF j, ((c.jcfg c.w E j).Q a b : ℤ) ≤ lim.word) ∧
    (∀ j < c.t, ∀ a < c.nrF j, ∀ b < c.ncF j, ((c.jcfg c.w E j).reqV a b : ℤ) ≤ lim.word) := by
  have hp1 : 2^(c.w-1) ≤ 2^c.w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsq : 2^c.w ≤ (2^c.w)^2 := Nat.le_self_pow (by norm_num) _
  have hwlt : c.w < 2^c.w := Nat.lt_two_pow_self
  have W {z : ℕ} (h : z ≤ 4*(2^c.w)^2+4*2^c.w+16) : (z : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast h) hword
  have hP0w : c.width ≤ c.P0 := by unfold L2welCfg.P0 L2welCfg.base; omega
  obtain ⟨hR,hC,hO⟩ := l2we_RC
  refine ⟨fun j hj => l2wel_log_bits hw2 (hDiv j hj),fun j hj => ?_,W (by omega),
    fun j hj a ha b hb => ?_,fun j hj a ha b hb => ?_,fun j hj a ha b hb => ?_⟩
  · have := c.acc_le c.w j hj
    have := hDiv j hj
    exact W (by omega)
  · -- the offset word
    have hacc := c.acc_le c.w j hj
    obtain ⟨hr,hc⟩ := hRC j hj
    have hidx := l2we_idx_eq l2weRw l2weCl (c.depF j) a b (by omega) (by omega)
      (lt_of_lt_of_le ha hr) (lt_of_lt_of_le hb hc)
    have hlt := l2wel_idx_lt l2weRw l2weCl (c.depF j) a b (by omega) (by omega)
    have hin := l2wel_rel_idx_lt (c.depF j) _ hlt
    have e : (c.jcfg c.w E j).offV a b = c.stF c.w j+(l2weRel (c.depF j)+
        l2weIdx l2weRw l2weCl (c.depF j) a b) := by
      unfold L2wejCfg.offV; rw [hidx]; show c.obF c.w j+_+_ = _; unfold L2welCfg.obF; ring
    rw [e]
    unfold L2welCfg.stF at ⊢
    exact W (by omega)
  · obtain ⟨hq,-,-⟩ := hslot j hj a ha b hb
    exact le_trans (by exact_mod_cast hq.le) hslabW
  · obtain ⟨hq,h1,h2⟩ := hslot j hj a ha b hb
    have hlt := l2wel_req_lt _ c.S c.slab _ _ _ _ hq h2 (hside j hj) (hpa _ h1)
    have hwd : c.width = 2*c.slab*c.S := rfl
    have : (c.jcfg c.w E j).reqV a b < c.width := by
      rw [hwd]; exact hlt
    exact W (by omega)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BankAllocDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: the allocation part `L2WBAlloc`

Library `[l2wbAllocBody (base+1) c, fillBody]` with `c = l2wAction.inner*l2wAction.cols`; the run
is `l2wbAlloc_iends` (FrontierL2_Build_BankAlloc).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The panel base `inner·cols`. -/
def l2wbC : ℕ := l2wAction.inner*l2wAction.cols

theorem l2wbC_ge : 2 ≤ l2wbC := by
  obtain ⟨t,ht,-,hi,hc,-⟩ := l2wAction_spec
  unfold l2wbC
  rw [hi,hc,← mul_pow]
  calc 2 ≤ 2^10*2^110 := by norm_num
    _ = (2^10*2^110)^1 := (pow_one _).symm
    _ ≤ (2^10*2^110)^t := Nat.pow_le_pow_right (by norm_num) ht

theorem l2wbPtr_eq {M k : ℕ} (D : List (L2WJob M k)) (bt j : ℕ) :
    l2wbPtr D bt j = l2wbAPtr l2wbC (D.map L2WJob.depth) bt j := by
  have e : (l2wbSize : L2WJob M k → ℕ) = fun J => l2wbC^J.depth := funext fun _ => rfl
  simp [l2wbPtr,l2wbAPtr,List.map_take,e,Function.comp_def]

theorem l2wbEnd_eq {M k : ℕ} (D : List (L2WJob M k)) (bt : ℕ) :
    l2wbEnd D bt = l2wbAPtr l2wbC (D.map L2WJob.depth) bt (D.map L2WJob.depth).length := by
  have e : (l2wbSize : L2WJob M k → ℕ) = fun J => l2wbC^J.depth := funext fun _ => rfl
  simp [l2wbEnd,l2wbAPtr,e,Function.comp_def]
  rw [List.take_of_length_le (by simp)]

theorem l2wb_alloc_time_le {M k : ℕ} (D : List (L2WJob M k)) :
    l2wbAllocTime l2wbC (D.map L2WJob.depth) ≤ 103*((D.map l2wPanelWork).sum+1) := by
  have key : ((D.map L2WJob.depth).map fun t => 48+12*t+13*l2wbC^t).sum ≤
      73*(D.map l2wPanelWork).sum := by
    induction D with
    | nil => simp
    | cons J D ih =>
      simp only [List.map_cons,List.sum_cons] at ih ⊢
      have h1 : J.depth < l2wbC^J.depth := Nat.lt_pow_self (by have := l2wbC_ge; omega)
      have h2 : l2wbC^J.depth ≤ l2wPanelWork J := by
        unfold l2wPanelWork l2wbC; omega
      omega
  unfold l2wbAllocTime
  omega

/-- The library. -/
def l2wbAllocLib (base : ℕ) : Program := [l2wbAllocBody (base+1) l2wbC, fillBody]

set_option maxHeartbeats 4000000 in
theorem frontierL2WB_alloc_done : Nonempty L2WBAlloc := by
  refine ⟨{ lib := l2wbAllocLib, entry := 0, C := 103, depth := 1, word := l2wbC+8, spec := ?_ }⟩
  intro base P hInst lim d M k D mem live lay B r fr bt hPlan hfb hdep hsp hsw hw
  have hb0 : P[base+0]? = some (l2wbAllocBody (base+1) l2wbC) := by
    rw [hInst 0 (by simp [l2wbAllocLib])]; simp [l2wbAllocLib]
  have hb1 : P[base+1]? = some fillBody := by
    rw [hInst 1 (by simp [l2wbAllocLib])]; simp [l2wbAllocLib]
  obtain ⟨tab,hSeg,hSpR,hrt,htf,hSpT,hJ⟩ := hPlan
  have hm1 : mem (r+1) = (tab : ℤ) := by simpa using hSeg 1 (by simp)
  have hm2 : mem (r+2) = ((D.map L2WJob.depth).length : ℤ) := by
    simpa using hSeg 2 (by simp)
  have hl1 : ((r+1 : ℕ) : ℤ) ∈ live := by
    have := hSpR 1 (by norm_num) (by norm_num); push_cast; exact this
  have hl2 : ((r+2 : ℕ) : ℤ) ∈ live := by
    have := hSpR 2 (by norm_num) (by norm_num); push_cast; exact this
  have hds : ∀ j (h : j < (D.map L2WJob.depth).length),
      mem (tab+8*j+4) = ((D.map L2WJob.depth)[j] : ℤ) ∧ ((tab+8*j+4 : ℕ) : ℤ) ∈ live := by
    intro j h
    rw [List.length_map] at h
    obtain ⟨rp,cp,gp,hS,-⟩ := hJ ⟨j,h⟩
    refine ⟨?_,?_⟩
    · have := hS 4 (by simp)
      simpa [Nat.add_assoc] using this
    · have := hSpT (8*j+4) (by omega) (by push_cast; omega)
      push_cast; simpa [add_assoc] using this
  have hc := l2wbC_ge
  have hcw : (l2wbC : ℤ) ≤ lim.word := by
    have : ((l2wbC+8 : ℕ) : ℤ) ≤ lim.word := hw
    push_cast at this; omega
  have h8 : (8 : ℤ) ≤ lim.word := by
    have : ((l2wbC+8 : ℕ) : ℤ) ≤ lim.word := hw
    push_cast at this; omega
  have hspace : bt+(D.map L2WJob.depth).length+((D.map L2WJob.depth).map (l2wbC^·)).sum ≤
      lim.space := by
    have := l2wbEnd_eq D bt
    unfold l2wbAPtr at this
    rw [List.take_length] at this
    omega
  have key := l2wbAlloc_iends (P := P) (d := d) (D.map L2WJob.depth) hb1 (by omega) hsw hc hcw h8
    hm1 hm2 hl1 hl2 hds (by omega) (by simp; omega) hspace
  refine IMeets.of_body hb0 (key.mono (l2wb_alloc_time_le D) ?_)
  rintro σ' live' ⟨h0,hL,hF,hT⟩
  refine ⟨by rw [h0,l2wbEnd_eq],hL,⟨?_,fun j => ?_⟩,fun j i hi => ?_,fun z hz => ?_⟩
  · intro i h1 h2
    have := (hT i.toNat (by simp; omega)).2.1
    rw [show ((bt+i.toNat : ℕ) : ℤ) = (bt : ℤ)+i by omega] at this
    exact this
  · obtain ⟨t1,-,t3,-⟩ := hT j.val (by simp)
    refine ⟨by rw [t1,l2wbPtr_eq],?_⟩
    rw [l2wbPtr_eq]
    simpa [l2wbSize,l2wbC] using t3
  · obtain ⟨-,-,-,t4⟩ := hT j.val (by simp)
    rw [l2wbPtr_eq]
    exact t4 i (by simpa [l2wbSize,l2wbC] using hi)
  · refine hF z ?_
    rw [← l2wbEnd_eq]
    exact hz

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitPlaceLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit place: the `src` loop

Round `j < t` of the place stage. It writes the `src` row `[aP j, bP j, cur, cur+cnt]` at
`fr+4j` and zeroes the two lists `[cur, cur+2cnt)` with `fill`. Here `cnt = nr·nc` comes from
the plan row `tab+8j`, `aP j = M(at+j)` (the A-panel table), and `bP j = M(bt+j)`.
The registers used are `2 fr, 4 bt, 7 tab, 11 at, 12 cur`, with `13` as the counter.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def l2wepRound (pFill : ℕ) : Stmt :=
  .set 14 (v 7 +' k 8 *' v 13) ;;
  .set 15 (M (v 14 +' k 1) *' M (v 14 +' k 3)) ;;
  .set 16 (v 2 +' k 4 *' v 13) ;;
  .store (v 16) (M (v 11 +' v 13)) ;;
  .store (v 16 +' k 1) (M (v 4 +' v 13)) ;;
  .store (v 16 +' k 2) (v 12) ;;
  .store (v 16 +' k 3) (v 12 +' v 15) ;;
  .call pFill [v 12,k 2 *' v 15,k 0] 17 ;;
  .set 12 (v 12 +' k 2 *' v 15)

/-- The values of a run of the loop. -/
structure L2wepCfg where
  fr : ℕ
  bt : ℕ
  tab : ℕ
  apt : ℕ
  E : ℕ
  t : ℕ
  nr : ℕ → ℕ
  nc : ℕ → ℕ
  aP : ℕ → ℕ
  bP : ℕ → ℕ

namespace L2wepCfg

variable (c : L2wepCfg)

def cnt (j : ℕ) : ℕ := c.nr j*c.nc j

def cur (j : ℕ) : ℕ := c.E+2*∑ i ∈ Finset.range j, c.cnt i

def row (i : ℕ) : List ℕ := [c.aP i,c.bP i,c.cur i,c.cur i+c.cnt i]

def memP (μ : ℕ → ℤ) (j z : ℕ) : ℤ :=
  if c.fr ≤ z ∧ z < c.fr+4*j then ((c.row ((z-c.fr)/4)).getD ((z-c.fr)%4) 0 : ℤ)
  else if c.E ≤ z ∧ z < c.cur j then 0 else μ z

theorem cur_succ (j : ℕ) : c.cur (j+1) = c.cur j+2*c.cnt j := by
  simp [cur,Finset.sum_range_succ]; ring

theorem cur_mono {i j : ℕ} (h : i ≤ j) : c.cur i ≤ c.cur j := by
  unfold cur
  have := Finset.sum_le_sum_of_subset (f := c.cnt) (Finset.range_mono h)
  omega

/-- The facts of a run. -/
structure Ok (lim : Limits) (μ : ℕ → ℤ) (live : Set ℤ) : Prop where
  rows : ∀ j < c.t, μ (c.tab+8*j+1) = c.nr j ∧ μ (c.tab+8*j+3) = c.nc j ∧
    ((c.tab+8*j+1 : ℕ) : ℤ) ∈ live ∧ ((c.tab+8*j+3 : ℕ) : ℤ) ∈ live ∧ c.tab+8*j+3 < c.fr
  aps : ∀ j < c.t, μ (c.apt+j) = c.aP j ∧ ((c.apt+j : ℕ) : ℤ) ∈ live
  bps : ∀ j < c.t, μ (c.bt+j) = c.bP j ∧ ((c.bt+j : ℕ) : ℤ) ∈ live ∧ c.bt+j < c.fr
  lay1 : c.fr+4*c.t ≤ c.apt
  lay2 : c.apt+c.t ≤ c.E
  sp : c.cur c.t ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  wP : ∀ j < c.t, c.aP j ≤ lim.space ∧ c.bP j ≤ lim.space
  w8 : (8 : ℤ) ≤ lim.word

/-- The registers of the loop. -/
def Regs (σ : State) : Prop :=
  σ.loc 2 = c.fr ∧ σ.loc 4 = c.bt ∧ σ.loc 7 = c.tab ∧ σ.loc 11 = c.apt

theorem Regs.of {c : L2wepCfg} {σ σ' : State} (h : c.Regs σ)
    (hl : ∀ y, y = 2 ∨ y = 4 ∨ y = 7 ∨ y = 11 → σ'.loc y = σ.loc y) : c.Regs σ' := by
  obtain ⟨h2,h4,h7,h11⟩ := h
  exact ⟨by rw [hl 2 (by omega)]; exact h2,by rw [hl 4 (by omega)]; exact h4,
    by rw [hl 7 (by omega)]; exact h7,by rw [hl 11 (by omega)]; exact h11⟩

/-- The invariant before round `j`. -/
def Inv (μ : ℕ → ℤ) (live : Set ℤ) (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  c.Regs σ ∧ σ.loc 12 = c.cur j ∧ σ.mem = c.memP μ j ∧ live ⊆ r ∧
  (∀ z, (c.fr ≤ z ∧ z < c.fr+4*j) ∨ (c.E ≤ z ∧ z < c.cur j) → (z : ℤ) ∈ r)

end L2wepCfg

def l2wepTime (cnt : ℕ) : ℕ := 26*cnt+80

section Round

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 12000000 in
theorem l2wepRound_iends {pFill : ℕ} (hFill : P[pFill]? = some fillBody) (hd : d < lim.depth)
    {c : L2wepCfg} {μ : ℕ → ℤ} {live : Set ℤ} (ok : c.Ok lim μ live)
    {j : ℕ} {σ : State} {r : Set ℤ} (hj : j < c.t) (h13 : σ.loc 13 = (j : ℤ))
    (hI : c.Inv μ live j σ r) :
    IEnds lim P d (l2wepRound pFill) σ r (l2wepTime (c.cnt j)) fun σ' r' =>
      σ'.loc 13 = j ∧ (∀ y < 12, σ'.loc y = σ.loc y) ∧
        c.Inv μ live (j+1) { σ' with loc := Function.update σ'.loc 13 ((j : ℤ)+1) } r' := by
  obtain ⟨hR,h12,hm,hl,hw⟩ := hI
  have hR0 := hR
  obtain ⟨g2,g4,g7,g11⟩ := hR
  obtain ⟨m1,m3,l1,l3,s3⟩ := ok.rows j hj
  obtain ⟨ma,la⟩ := ok.aps j hj
  obtain ⟨mb,lb,sb⟩ := ok.bps j hj
  obtain ⟨wa,wb⟩ := ok.wP j hj
  have lay1 := ok.lay1
  have lay2 := ok.lay2
  have hsp := ok.sp
  have hsw := ok.sw
  have hcj : c.cur (j+1) ≤ c.cur c.t := c.cur_mono (by omega)
  have hcs := c.cur_succ j
  have hE : c.E ≤ c.cur j := by have := c.cur_mono (Nat.zero_le j); simpa [L2wepCfg.cur] using this
  have hcnt : c.cnt j = c.nr j*c.nc j := rfl
  have wsp : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
  have hj4 : 4*j+4 ≤ 4*c.t := by omega
  -- reads outside the written parts
  have hmR (z : ℕ) (hz : z < c.fr ∨ (c.fr+4*c.t ≤ z ∧ z < c.E)) : σ.mem z = μ z := by
    rw [hm]; unfold L2wepCfg.memP; split_ifs <;> first | rfl | omega
  have e14 : ESR lim σ r (v 7 +' k 8 *' v 13) ((c.tab+8*j : ℕ) : ℤ) :=
    ESR.addN (ESR.var g7) (ESR.mulN (ESR.const (by omega)) (ESR.var h13) (l2we_wle (y := lim.space) (by omega) wsp))
      (l2we_wle (y := lim.space) (by omega) wsp)
  refine IEnds.setG e14 (by simp only [Expr.cost,l2wepTime]; omega) fun σ1 a1 a2 a3 => ?_
  have hmem1 : σ1.mem = σ.mem := a3
  have hcw : ((c.nr j*c.nc j : ℕ) : ℤ) ≤ lim.word := l2we_wle (y := lim.space) (by
    have : 2*c.cnt j ≤ c.cur (j+1) := by omega
    rw [hcnt] at this; omega) wsp
  have hnr : c.nr j ≤ lim.space ∨ c.nc j = 0 := by
    rcases Nat.eq_zero_or_pos (c.nc j) with h|h
    · exact Or.inr h
    · left; have : c.nr j ≤ c.nr j*c.nc j := Nat.le_mul_of_pos_right _ h
      have : 2*c.cnt j ≤ c.cur (j+1) := by omega
      rw [hcnt] at this; omega
  have hnc : c.nc j ≤ lim.space ∨ c.nr j = 0 := by
    rcases Nat.eq_zero_or_pos (c.nr j) with h|h
    · exact Or.inr h
    · left; have : c.nc j ≤ c.nr j*c.nc j := Nat.le_mul_of_pos_left _ h
      have : 2*c.cnt j ≤ c.cur (j+1) := by omega
      rw [hcnt] at this; omega
  -- the counts: if a factor is `0` the bound of the other is not needed
  have eNR : ESR lim σ1 r (M (v 14 +' k 1)) (c.nr j : ℤ) :=
    ESR.load (ESR.addN (ESR.var a1) (ESR.const (by omega)) (l2we_wle (y := lim.space) (by omega) wsp))
      (by omega) (by rw [hmem1,hmR _ (Or.inl (by omega)),m1]) (hl l1)
  have eNC : ESR lim σ1 r (M (v 14 +' k 3)) (c.nc j : ℤ) :=
    ESR.load (ESR.addN (ESR.var a1) (ESR.const (by omega)) (l2we_wle (y := lim.space) (by omega) wsp))
      (by omega) (by rw [hmem1,hmR _ (Or.inl (by omega)),m3]) (hl l3)
  have e15 : ESR lim σ1 r (M (v 14 +' k 1) *' M (v 14 +' k 3)) ((c.nr j*c.nc j : ℕ) : ℤ) := by
    have := ESR.mul eNR eNC (by rw [abs_of_nonneg (by positivity)]; push_cast at hcw; exact hcw)
    push_cast; exact this
  refine IEnds.setG e15 (by simp only [Expr.cost,l2wepTime]; omega) fun σ2 b1 b2 b3 => ?_
  have hR2 : c.Regs σ2 := hR0.of fun y hy => by rw [b2 y (by omega),a2 y (by omega)]
  obtain ⟨n2,n4,n7,n11⟩ := hR2
  have k12 : σ2.loc 12 = (c.cur j : ℤ) := by rw [b2 12 (by omega),a2 12 (by omega)]; exact h12
  have k13 : σ2.loc 13 = (j : ℤ) := by rw [b2 13 (by omega),a2 13 (by omega)]; exact h13
  have hmem2 : σ2.mem = σ.mem := by rw [b3,a3]
  have e16 : ESR lim σ2 r (v 2 +' k 4 *' v 13) ((c.fr+4*j : ℕ) : ℤ) :=
    ESR.addN (ESR.var n2) (ESR.mulN (ESR.const (by omega)) (ESR.var k13) (l2we_wle (y := lim.space) (by omega) wsp))
      (l2we_wle (y := lim.space) (by omega) wsp)
  refine IEnds.setG e16 (by simp only [Expr.cost,l2wepTime]; omega) fun σ3 c1 c2 c3 => ?_
  have q12 : σ3.loc 12 = (c.cur j : ℤ) := by rw [c2 12 (by omega)]; exact k12
  have q13 : σ3.loc 13 = (j : ℤ) := by rw [c2 13 (by omega)]; exact k13
  have q15 : σ3.loc 15 = ((c.nr j*c.nc j : ℕ) : ℤ) := by rw [c2 15 (by omega)]; exact b1
  have q4 : σ3.loc 4 = (c.bt : ℤ) := by rw [c2 4 (by omega)]; exact n4
  have q11 : σ3.loc 11 = (c.apt : ℤ) := by rw [c2 11 (by omega)]; exact n11
  have hmem3 : σ3.mem = σ.mem := by rw [c3,hmem2]
  -- the four stores
  have eA : ESR lim σ3 r (M (v 11 +' v 13)) (c.aP j : ℤ) :=
    ESR.load (ESR.addN (ESR.var q11) (ESR.var q13) (l2we_wle (y := lim.space) (by omega) wsp))
      (by omega) (by rw [hmem3,hmR _ (Or.inr (by omega)),ma]) (hl la)
  refine IEnds.storeG (b := c.fr+4*j) (ESR.var c1) eA (by omega) (by simp only [Expr.cost,l2wepTime]; omega)
    fun σ4 d1 d2 d3 => ?_
  have eB : ESR lim σ4 (insert ((c.fr+4*j : ℕ) : ℤ) r) (M (v 4 +' v 13)) (c.bP j : ℤ) :=
    ESR.load (ESR.addN (ESR.var (by rw [d1]; exact q4)) (ESR.var (by rw [d1]; exact q13))
      (l2we_wle (y := lim.space) (by omega) wsp)) (by omega)
      (by rw [d3 _ (by omega),hmem3,hmR _ (Or.inl sb),mb]) (Set.mem_insert_of_mem _ (hl lb))
  refine IEnds.storeG (b := c.fr+4*j+1) (ESR.addN (ESR.var (by rw [d1]; exact c1)) (ESR.const (by omega))
      (l2we_wle (y := lim.space) (by omega) wsp)) eB (by omega) (by simp only [Expr.cost,l2wepTime]; omega)
    fun σ5 f1 f2 f3 => ?_
  have r12 : σ5.loc 12 = (c.cur j : ℤ) := by rw [f1,d1]; exact q12
  have r15 : σ5.loc 15 = ((c.nr j*c.nc j : ℕ) : ℤ) := by rw [f1,d1]; exact q15
  have r16 : σ5.loc 16 = ((c.fr+4*j : ℕ) : ℤ) := by rw [f1,d1]; exact c1
  refine IEnds.storeG (b := c.fr+4*j+2) (ESR.addN (ESR.var r16) (ESR.const (by omega))
      (l2we_wle (y := lim.space) (by omega) wsp)) (ESR.var r12) (by omega) (by simp only [Expr.cost,l2wepTime]; omega)
    fun σ6 g1 g2' g3 => ?_
  have s12 : σ6.loc 12 = (c.cur j : ℤ) := by rw [g1]; exact r12
  have s15 : σ6.loc 15 = ((c.nr j*c.nc j : ℕ) : ℤ) := by rw [g1]; exact r15
  have s16 : σ6.loc 16 = ((c.fr+4*j : ℕ) : ℤ) := by rw [g1]; exact r16
  refine IEnds.storeG (b := c.fr+4*j+3) (ESR.addN (ESR.var s16) (ESR.const (by omega))
      (l2we_wle (y := lim.space) (by omega) wsp))
    (ESR.addN (ESR.var s12) (ESR.var s15) (l2we_wle (y := lim.space) (by rw [← hcnt]; omega) wsp))
    (by omega) (by simp only [Expr.cost,l2wepTime]; omega) fun σ7 h1 h2 h3 => ?_
  have t12 : σ7.loc 12 = (c.cur j : ℤ) := by rw [h1]; exact s12
  have t15 : σ7.loc 15 = ((c.nr j*c.nc j : ℕ) : ℤ) := by rw [h1]; exact s15
  -- the fill
  have eL := ESR.mulN (σ := σ7) (r := insert ((c.fr+4*j+3 : ℕ) : ℤ) (insert ((c.fr+4*j+2 : ℕ) : ℤ)
      (insert ((c.fr+4*j+1 : ℕ) : ℤ) (insert ((c.fr+4*j : ℕ) : ℤ) r))))
    (ESR.const (n := 2) (by omega)) (ESR.var t15) (l2we_wle (y := lim.space) (by rw [← hcnt]; omega) wsp)
  refine IEnds.callG (x := 17) (fill_imeets (d := d+1) (dst := c.cur j) (n := 2*(c.nr j*c.nc j))
    (x := 0) hFill hsw (by rw [← hcnt]; omega))
    (List.Forall₂.cons (ESR.var t12) (List.Forall₂.cons (by push_cast at eL ⊢; exact eL)
      (List.Forall₂.cons (ESR.const (n := 0) (by omega)) List.Forall₂.nil))) hd
    (by simp only [Expr.cost,fillTime,l2wepTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; rw [← hcnt]; omega) ?_
  rintro - μ8 r8 ⟨z8,s8,l8,sp8⟩ σ8 i1 i2 i3
  have u12 : σ8.loc 12 = (c.cur j : ℤ) := by rw [i2 12 (by omega),h1]; exact s12
  have u15 : σ8.loc 15 = ((c.nr j*c.nc j : ℕ) : ℤ) := by rw [i2 15 (by omega),h1]; exact s15
  have eC := ESR.addN (σ := σ8) (r := r8) (ESR.var u12) (ESR.mulN (ESR.const (n := 2) (by omega))
    (ESR.var u15) (l2we_wle (y := lim.space) (by rw [← hcnt]; omega) wsp))
    (l2we_wle (y := lim.space) (by rw [← hcnt]; omega) wsp)
  refine IEnds.l2vsSetL eC (by simp only [Expr.cost,l2wepTime,fillTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; rw [← hcnt]; omega)
    fun σ9 j1 j2 j3 => ?_
  have hloc (y : ℕ) (hy : y ≠ 12) (h14 : y ≠ 14) (h15 : y ≠ 15) (h16 : y ≠ 16) (h17 : y ≠ 17) :
      σ9.loc y = σ.loc y := by
    rw [j2 y hy,i2 y h17,h1,g1,f1,d1,c2 y h16,b2 y h15,a2 y h14]
  refine ⟨by rw [hloc 13 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h13,
    fun y hy => hloc y (by omega) (by omega) (by omega) (by omega) (by omega),?_,?_,?_,?_,?_⟩
  · exact (show c.Regs σ from ⟨g2,g4,g7,g11⟩).of fun y hy => by
      simp only [Function.update_apply]; rw [if_neg (by omega)]
      exact hloc y (by omega) (by omega) (by omega) (by omega) (by omega)
  · simp only [Function.update_apply]; rw [if_neg (by omega),j1,hcs,hcnt]
  · -- the memory
    show σ9.mem = _
    rw [j3,i3]
    funext z
    have hz8 := s8 z
    simp only [Outside] at hz8
    by_cases hA : c.cur j ≤ z ∧ z < c.cur j+2*(c.nr j*c.nc j)
    · rw [show z = c.cur j+(z-c.cur j) by clear * - hA; omega,z8 _ (by clear * - hA; omega),← show z = c.cur j+(z-c.cur j) by clear * - hA; omega]
      unfold L2wepCfg.memP; clear * - hA hcs hcnt hE lay1 lay2 hj4 hj hcj
      split_ifs <;> first | rfl | omega
    · rw [hz8 (by clear * - hA; omega)]
      by_cases h3' : z = c.fr+4*j+3
      · subst h3'; rw [h2]
        unfold L2wepCfg.memP; rw [if_pos (by omega)]
        have e1 : (c.fr+4*j+3-c.fr)/4 = j := by omega
        have e2 : (c.fr+4*j+3-c.fr)%4 = 3 := by omega
        rw [e1,e2]; simp [L2wepCfg.row,hcnt]
      rw [h3 _ h3']
      by_cases h2' : z = c.fr+4*j+2
      · subst h2'; rw [g2']
        unfold L2wepCfg.memP; rw [if_pos (by omega)]
        have e1 : (c.fr+4*j+2-c.fr)/4 = j := by omega
        have e2 : (c.fr+4*j+2-c.fr)%4 = 2 := by omega
        rw [e1,e2]; simp [L2wepCfg.row]
      rw [g3 _ h2']
      by_cases h1' : z = c.fr+4*j+1
      · subst h1'; rw [f2]
        unfold L2wepCfg.memP; rw [if_pos (by omega)]
        have e1 : (c.fr+4*j+1-c.fr)/4 = j := by omega
        have e2 : (c.fr+4*j+1-c.fr)%4 = 1 := by omega
        rw [e1,e2]; simp [L2wepCfg.row]
      rw [f3 _ h1']
      by_cases h0' : z = c.fr+4*j
      · subst h0'; rw [d2]
        unfold L2wepCfg.memP; rw [if_pos (by omega)]
        have e1 : (c.fr+4*j-c.fr)/4 = j := by omega
        have e2 : (c.fr+4*j-c.fr)%4 = 0 := by omega
        rw [e1,e2]; simp [L2wepCfg.row]
      rw [d3 _ h0',hmem3,hm]
      unfold L2wepCfg.memP
      rw [hcs,hcnt]
      clear * - hA h3' h2' h1' h0' hcs hcnt hE lay1 lay2 hj4 hj hcj
      split_ifs <;> first | rfl | omega
  · intro z hz
    apply l8
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (hl hz))))
  · intro z hz
    rw [hcs,hcnt] at hz
    by_cases hA : c.cur j ≤ z ∧ z < c.cur j+2*(c.nr j*c.nc j)
    · have := sp8 ((z : ℤ)-c.cur j) (by omega) (by push_cast; omega)
      rw [show ((c.cur j : ℕ) : ℤ)+((z : ℤ)-c.cur j) = z by ring] at this; exact this
    · apply l8
      simp only [Set.mem_insert_iff]
      by_cases h3' : z = c.fr+4*j+3
      · left; rw [h3']
      by_cases h2' : z = c.fr+4*j+2
      · right; left; rw [h2']
      by_cases h1' : z = c.fr+4*j+1
      · right; right; left; rw [h1']
      by_cases h0' : z = c.fr+4*j
      · right; right; right; left; rw [h0']
      right; right; right; right
      exact hw z (by clear * - hz hA h3' h2' h1' h0' hE lay1 lay2 hj4 hcs hcnt; omega)

end Round

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitPlaceBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit place: the stage body

`l2wepBody b` from the frame `[0, r, fr]`, with the record `[fr₀, pr, bt, lay, B, lt]` at `r`.

* `w = l2weW·(log₂ n+2)` (`n = M(M(lay+10))`).
* `alloc [pr, apt]` with `apt = fr+4t` writes the A-panel table at `apt` and the zeroed panels
  `(rows·inner)^depth` after it, and returns `E`.
* The loop `l2wepRound` writes `src = fr`.
* The record `[r'+8, pr, bt, lay, B, lt, fr, w]` goes at `r' = cur t`.

Library at `b`: `[l2wepBody b, l2wbAllocBody (b+2) l2weL, fillBody, log2Body]`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def l2wepRec : Stmt :=
  .store (v 12) (v 12 +' k 8) ;; .store (v 12 +' k 1) (v 3) ;; .store (v 12 +' k 2) (v 4) ;;
  .store (v 12 +' k 3) (v 5) ;; .store (v 12 +' k 4) (M (v 1 +' k 4)) ;;
  .store (v 12 +' k 5) (M (v 1 +' k 5)) ;; .store (v 12 +' k 6) (v 2) ;;
  .store (v 12 +' k 7) (v 10) ;;
  .set 0 (v 12)

def l2wepBody (b : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 1 +' k 3)) ;;
  .set 6 (M (v 3 +' k 2)) ;; .set 7 (M (v 3 +' k 1)) ;;
  .set 8 (M (v 5 +' k 10)) ;; .set 8 (M (v 8)) ;;
  .call (b+3) [v 8] 9 ;;
  .set 10 (k l2weW *' (v 9 +' k 2)) ;;
  .set 11 (v 2 +' k 4 *' v 6) ;;
  .call (b+1) [v 3,v 11] 12 ;;
  Stmt.for 13 (v 6) (l2wepRound (b+2)) ;; l2wepRec

def l2wepLib (b : ℕ) : Program := [l2wepBody b,l2wbAllocBody (b+2) l2weL,fillBody,log2Body]

theorem l2wepLib_get {P : Program} {b : ℕ} (h : Installed P b (l2wepLib b)) :
    P[b]? = some (l2wepBody b) ∧ P[b+1]? = some (l2wbAllocBody (b+2) l2weL) ∧
      P[b+2]? = some fillBody ∧ P[b+3]? = some log2Body := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [l2wepLib] using h 0 (by simp [l2wepLib])
  · simpa [l2wepLib] using h 1 (by simp [l2wepLib])
  · simpa [l2wepLib] using h 2 (by simp [l2wepLib])
  · simpa [l2wepLib] using h 3 (by simp [l2wepLib])

/-- The width `w` of the stage. -/
def l2wepW (n : ℕ) : ℕ := l2weW*(Nat.log 2 n+2)

theorem l2weL_ge : 2 ≤ l2weL := by
  obtain ⟨t,ht,h1,h2,-⟩ := l2wAction_spec
  unfold l2weL
  rw [h1,h2,← mul_pow]
  calc 2 ≤ 2^11*2^10 := by norm_num
    _ = (2^11*2^10)^1 := (pow_one _).symm
    _ ≤ (2^11*2^10)^t := Nat.pow_le_pow_right (by norm_num) ht

section Rec

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem l2wepRec_iends {σ : State} {r : Set ℤ} {top rr fr pr bt lay B lt w : ℕ}
    (h12 : σ.loc 12 = top) (h1 : σ.loc 1 = rr) (h2 : σ.loc 2 = fr) (h3 : σ.loc 3 = pr)
    (h4 : σ.loc 4 = bt) (h5 : σ.loc 5 = lay) (h10 : σ.loc 10 = w)
    (m4 : σ.mem (rr+4) = B) (m5 : σ.mem (rr+5) = lt) (l4 : ((rr+4 : ℕ) : ℤ) ∈ r)
    (l5 : ((rr+5 : ℕ) : ℤ) ∈ r) (hr : rr+6 ≤ top)
    (hsp : top+8 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d l2wepRec σ r 80 fun σ' r' =>
      σ'.loc 0 = top ∧
      σ'.mem = (fun z => if top ≤ z ∧ z < top+8 then
        (([top+8,pr,bt,lay,B,lt,fr,w] : List ℕ).getD (z-top) 0 : ℤ) else σ.mem z) ∧
      r ⊆ r' ∧ ∀ i < 8, ((top+i : ℕ) : ℤ) ∈ r' := by
  have wsp : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
  have W (x : ℕ) (hx : x ≤ lim.space) : (x : ℤ) ≤ lim.word := l2we_wle hx wsp
  have A (i : ℕ) (hi : i < 8) (σ' : State) (hl : σ'.loc 12 = top) (r' : Set ℤ) :
      ESR lim σ' r' (v 12 +' k i) ((top+i : ℕ) : ℤ) :=
    ESR.addN (ESR.var hl) (ESR.const (W i (by omega))) (W _ (by omega))
  unfold l2wepRec
  refine IEnds.storeG (b := top) (ESR.var h12) (ESR.addN (ESR.var h12) (ESR.const (W 8 (by omega)))
    (W _ (by omega))) (by omega) (by simp [Expr.cost]) fun σ1 a1 a2 a3 => ?_
  refine IEnds.storeG (b := top+1) (A 1 (by omega) σ1 (by rw [a1]; exact h12 : State.loc _ 12 = (top : ℤ)) _)
    (ESR.var (by rw [a1]; exact h3 : State.loc _ 3 = (pr : ℤ))) (by omega) (by simp [Expr.cost]) fun σ2 b1 b2 b3 => ?_
  refine IEnds.storeG (b := top+2) (A 2 (by omega) σ2 (by rw [b1,a1]; exact h12 : State.loc _ 12 = (top : ℤ)) _)
    (ESR.var (by rw [b1,a1]; exact h4 : State.loc _ 4 = (bt : ℤ))) (by omega) (by simp [Expr.cost]) fun σ3 c1 c2 c3 => ?_
  refine IEnds.storeG (b := top+3) (A 3 (by omega) σ3 (by rw [c1,b1,a1]; exact h12 : State.loc _ 12 = (top : ℤ)) _)
    (ESR.var (by rw [c1,b1,a1]; exact h5 : State.loc _ 5 = (lay : ℤ))) (by omega) (by simp [Expr.cost]) fun σ4 d1 d2 d3 => ?_
  have eB : ESR lim σ4 (insert ((top+3 : ℕ) : ℤ) (insert ((top+2 : ℕ) : ℤ) (insert ((top+1 : ℕ) : ℤ)
      (insert (top : ℤ) r)))) (M (v 1 +' k 4)) (B : ℤ) :=
    ESR.load (ESR.addN (ESR.var (by rw [d1,c1,b1,a1]; exact h1 : State.loc _ 1 = (rr : ℤ))) (ESR.const (W 4 (by omega)))
      (W _ (by omega))) (by omega)
      (by rw [d3 _ (by omega),c3 _ (by omega),b3 _ (by omega),a3 _ (by omega)]; exact m4)
      (by simp only [Set.mem_insert_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr l4))))
  refine IEnds.storeG (b := top+4) (A 4 (by omega) σ4 (by rw [d1,c1,b1,a1]; exact h12 : State.loc _ 12 = (top : ℤ)) _)
    eB (by omega) (by simp [Expr.cost]) fun σ5 e1 e2 e3 => ?_
  have eL : ESR lim σ5 (insert ((top+4 : ℕ) : ℤ) (insert ((top+3 : ℕ) : ℤ) (insert ((top+2 : ℕ) : ℤ)
      (insert ((top+1 : ℕ) : ℤ) (insert (top : ℤ) r))))) (M (v 1 +' k 5)) (lt : ℤ) :=
    ESR.load (ESR.addN (ESR.var (by rw [e1,d1,c1,b1,a1]; exact h1 : State.loc _ 1 = (rr : ℤ))) (ESR.const (W 5 (by omega)))
      (W _ (by omega))) (by omega)
      (by rw [e3 _ (by omega),d3 _ (by omega),c3 _ (by omega),b3 _ (by omega),a3 _ (by omega)]; exact m5)
      (by simp only [Set.mem_insert_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr l5)))))
  refine IEnds.storeG (b := top+5) (A 5 (by omega) σ5 (by rw [e1,d1,c1,b1,a1]; exact h12 : State.loc _ 12 = (top : ℤ)) _)
    eL (by omega) (by simp [Expr.cost]) fun σ6 f1 f2 f3 => ?_
  refine IEnds.storeG (b := top+6) (A 6 (by omega) σ6 (by rw [f1,e1,d1,c1,b1,a1]; exact h12 : State.loc _ 12 = (top : ℤ)) _)
    (ESR.var (by rw [f1,e1,d1,c1,b1,a1]; exact h2 : State.loc _ 2 = (fr : ℤ))) (by omega) (by simp [Expr.cost]) fun σ7 g1 g2 g3 => ?_
  refine IEnds.storeG (b := top+7) (A 7 (by omega) σ7 (by rw [g1,f1,e1,d1,c1,b1,a1]; exact h12 : State.loc _ 12 = (top : ℤ)) _)
    (ESR.var (by rw [g1,f1,e1,d1,c1,b1,a1]; exact h10 : State.loc _ 10 = (w : ℤ))) (by omega) (by simp [Expr.cost])
    fun σ8 i1 i2 i3 => ?_
  refine IEnds.l2vsSetL (ESR.var (by rw [i1,g1,f1,e1,d1,c1,b1,a1]; exact h12 : State.loc _ 12 = (top : ℤ))) (by simp [Expr.cost])
    fun σ9 j1 j2 j3 => ?_
  refine ⟨j1,?_,fun z hz => by simp only [Set.mem_insert_iff]; tauto,fun i hi => ?_⟩
  · rw [j3]
    funext z
    by_cases h7 : z = top+7
    · subst h7; rw [i2]; simp
    rw [i3 _ h7]
    by_cases h6 : z = top+6
    · subst h6; rw [g2]; simp
    rw [g3 _ h6]
    by_cases h5' : z = top+5
    · subst h5'; rw [f2]; simp
    rw [f3 _ h5']
    by_cases h4' : z = top+4
    · subst h4'; rw [e2]; simp
    rw [e3 _ h4']
    by_cases h3' : z = top+3
    · subst h3'; rw [d2]; simp
    rw [d3 _ h3']
    by_cases h2' : z = top+2
    · subst h2'; rw [c2]; simp
    rw [c3 _ h2']
    by_cases h1' : z = top+1
    · subst h1'; rw [b2]; simp
    rw [b3 _ h1']
    by_cases h0' : z = top
    · subst h0'; rw [a2]; simp
    rw [a3 _ h0']
    rw [if_neg (by omega)]
  · simp only [Set.mem_insert_iff]
    interval_cases i <;> simp

end Rec

section Run

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The `src` loop of the stage as a configuration. -/
def l2wepCfg (fr bt tab : ℕ) (ds : List ℕ) (nr nc bP : ℕ → ℕ) : L2wepCfg :=
  { fr := fr, bt := bt, tab := tab, apt := fr+4*ds.length,
    E := l2wbAPtr l2weL ds (fr+4*ds.length) ds.length, t := ds.length, nr := nr, nc := nc,
    aP := fun j => l2wbAPtr l2weL ds (fr+4*ds.length) j, bP := bP }

/-- The time of the body. -/
def l2wepTimeOf (n : ℕ) (ds : List ℕ) (nr nc : ℕ → ℕ) : ℕ :=
  200+log2Time n+l2wbAllocTime l2weL ds+
    ((∑ j ∈ Finset.range ds.length, (1+l2wepTime (nr j*nc j)+7))+1+5)+80

set_option maxHeartbeats 16000000 in
theorem l2wepBody_iends {b : ℕ} (hL : Installed P b (l2wepLib b)) {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr pr bt lay B lt tab stop n : ℕ} {ds : List ℕ} {nr nc bP : ℕ → ℕ}
    (m1 : mem (r+1) = pr) (m2 : mem (r+2) = bt) (m3 : mem (r+3) = lay) (m4 : mem (r+4) = B)
    (m5 : mem (r+5) = lt) (lr : ∀ i < 6, ((r+i : ℕ) : ℤ) ∈ live)
    (p1 : mem (pr+1) = tab) (p2 : mem (pr+2) = ds.length)
    (lp1 : ((pr+1 : ℕ) : ℤ) ∈ live) (lp2 : ((pr+2 : ℕ) : ℤ) ∈ live)
    (s0 : mem (lay+10) = stop) (s1 : mem stop = n)
    (ls0 : ((lay+10 : ℕ) : ℤ) ∈ live) (ls1 : (stop : ℤ) ∈ live)
    (rows : ∀ j < ds.length, mem (tab+8*j+1) = nr j ∧ mem (tab+8*j+3) = nc j ∧
      ((tab+8*j+1 : ℕ) : ℤ) ∈ live ∧ ((tab+8*j+3 : ℕ) : ℤ) ∈ live)
    (dps : ∀ j (h : j < ds.length), mem (tab+8*j+4) = (ds[j] : ℤ) ∧ ((tab+8*j+4 : ℕ) : ℤ) ∈ live)
    (bps : ∀ j < ds.length, mem (bt+j) = bP j ∧ ((bt+j : ℕ) : ℤ) ∈ live ∧ bt+j < fr)
    (bf1 : r+6 ≤ fr) (bf2 : pr+3 ≤ fr) (bf3 : tab+8*ds.length ≤ fr) (bf4 : lay+11 ≤ fr)
    (bf5 : stop < fr)
    (sp : (l2wepCfg fr bt tab ds nr nc bP).cur ds.length+8 ≤ lim.space)
    (sw : (lim.space : ℤ) ≤ lim.word)
    (wn : ((2*n+2 : ℕ) : ℤ) ≤ lim.word) (wW : ((l2wepW n : ℕ) : ℤ) ≤ lim.word)
    (wL : ((l2weL+8 : ℕ) : ℤ) ≤ lim.word)
    (wB : ∀ j < ds.length, bP j ≤ lim.space)
    (dp : d+1 < lim.depth) :
    IEnds lim P d (l2wepBody b) ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live (l2wepTimeOf n ds nr nc)
      fun σ' live' => σ'.loc 0 = ((l2wepCfg fr bt tab ds nr nc bP).cur ds.length : ℤ) ∧ live ⊆ live' ∧
        ∃ μA : ℕ → ℤ,
          (∀ z, (z < fr+4*ds.length ∨ (l2wepCfg fr bt tab ds nr nc bP).E ≤ z) → μA z = mem z) ∧
          (∀ j (h : j < ds.length),
            oracleLightDenseSpan live' (l2wbAPtr l2weL ds (fr+4*ds.length) j) (l2weL^ds[j]) ∧
            ∀ q < l2weL^ds[j], μA (l2wbAPtr l2weL ds (fr+4*ds.length) j+q) = 0) ∧
          σ'.mem = (fun z => if (l2wepCfg fr bt tab ds nr nc bP).cur ds.length ≤ z ∧
              z < (l2wepCfg fr bt tab ds nr nc bP).cur ds.length+8 then
            (([(l2wepCfg fr bt tab ds nr nc bP).cur ds.length+8,pr,bt,lay,B,lt,fr,l2wepW n] : List ℕ).getD
              (z-(l2wepCfg fr bt tab ds nr nc bP).cur ds.length) 0 : ℤ)
            else (l2wepCfg fr bt tab ds nr nc bP).memP μA ds.length z) ∧
          (∀ z, (fr ≤ z ∧ z < fr+4*ds.length) ∨
            ((l2wepCfg fr bt tab ds nr nc bP).E ≤ z ∧ z < (l2wepCfg fr bt tab ds nr nc bP).cur ds.length) →
            (z : ℤ) ∈ live') ∧
          ∀ i < 8, (((l2wepCfg fr bt tab ds nr nc bP).cur ds.length+i : ℕ) : ℤ) ∈ live' := by
  obtain ⟨hb0,hb1,hb2,hb3⟩ := l2wepLib_get hL
  set c := l2wepCfg fr bt tab ds nr nc bP with hc
  have hct : c.t = ds.length := rfl
  have hcf : c.fr = fr := rfl
  have hcA : c.apt = fr+4*ds.length := rfl
  have hcE : c.E = l2wbAPtr l2weL ds (fr+4*ds.length) ds.length := rfl
  have hE0 : l2wbAPtr l2weL ds (fr+4*ds.length) 0 = fr+4*ds.length+ds.length := by simp [l2wbAPtr]
  have hEle : fr+4*ds.length+ds.length ≤ c.E := by
    rw [hcE,← hE0]; exact l2wbAPtr_mono _ _ _ (Nat.zero_le _)
  have hc0 : c.cur 0 = c.E := by simp [L2wepCfg.cur]
  have hEt : c.E ≤ c.cur ds.length := by rw [← hc0]; exact c.cur_mono (Nat.zero_le _)
  have hEeq : c.E = fr+4*ds.length+ds.length+(ds.map (l2weL^·)).sum := by
    rw [hcE]; unfold l2wbAPtr; rw [List.take_length]
  have W (x : ℕ) (hx : x ≤ lim.space) : (x : ℤ) ≤ lim.word := l2we_wle hx sw
  have hWw : (l2weW : ℤ) ≤ lim.word := l2we_wle (Nat.le_mul_of_pos_right _ (by omega)) wW
  have hW1 : 1 ≤ l2weW := by unfold l2weW; omega
  have hLw : ((Nat.log 2 n+2 : ℕ) : ℤ) ≤ lim.word := l2we_wle (Nat.le_mul_of_pos_left _ hW1) wW
  have h8 : (8 : ℤ) ≤ lim.word := by push_cast at wL; omega
  have hLc : (l2weL : ℤ) ≤ lim.word := by push_cast at wL; omega
  have f1 : (⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ : State).loc 1 = (r : ℤ) := by simp [frame]
  unfold l2wepBody l2wepTimeOf
  -- the prelude
  refine IEnds.setG (ESR.load (ESR.addN (ESR.var f1) (ESR.const (W 1 (by omega))) (W _ (by omega)))
    (by omega) (show mem (r+1) = pr from m1) (lr 1 (by omega))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ1 g1 g1' g1m => ?_
  refine IEnds.setG (ESR.load (ESR.addN (ESR.var (by rw [g1' 1 (by omega)]; exact f1))
      (ESR.const (W 2 (by omega))) (W _ (by omega)))
    (by omega) (show σ1.mem (r+2) = (bt : ℤ) by rw [g1m]; exact m2) (lr 2 (by omega))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ2 g2 g2' g2m => ?_
  refine IEnds.setG (ESR.load (ESR.addN (ESR.var (by rw [g2' 1 (by omega),g1' 1 (by omega)]; exact f1))
      (ESR.const (W 3 (by omega))) (W _ (by omega)))
    (by omega) (show σ2.mem (r+3) = (lay : ℤ) by rw [g2m,g1m]; exact m3) (lr 3 (by omega))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ3 g3 g3' g3m => ?_
  have q3 : σ3.loc 3 = (pr : ℤ) := by rw [g3' 3 (by omega),g2' 3 (by omega)]; exact g1
  refine IEnds.setG (ESR.load (ESR.addN (ESR.var q3) (ESR.const (W 2 (by omega))) (W _ (by omega)))
    (by omega) (show σ3.mem (pr+2) = (ds.length : ℤ) by rw [g3m,g2m,g1m]; exact p2) lp2) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ4 g4 g4' g4m => ?_
  refine IEnds.setG (ESR.load (ESR.addN (ESR.var (by rw [g4' 3 (by omega)]; exact q3))
      (ESR.const (W 1 (by omega))) (W _ (by omega)))
    (by omega) (show σ4.mem (pr+1) = (tab : ℤ) by rw [g4m,g3m,g2m,g1m]; exact p1) lp1) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ5 g5 g5' g5m => ?_
  have q5 : σ5.loc 5 = (lay : ℤ) := by rw [g5' 5 (by omega),g4' 5 (by omega)]; exact g3
  refine IEnds.setG (ESR.load (ESR.addN (ESR.var q5) (ESR.const (W 10 (by omega))) (W _ (by omega)))
    (by omega) (show σ5.mem (lay+10) = (stop : ℤ) by rw [g5m,g4m,g3m,g2m,g1m]; exact s0) ls0) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ6 g6 g6' g6m => ?_
  refine IEnds.setG (ESR.load (ESR.var g6) (by omega) (show σ6.mem stop = (n : ℤ) by rw [g6m,g5m,g4m,g3m,g2m,g1m]; exact s1) ls1)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ7 g7 g7' g7m => ?_
  have hm7 : σ7.mem = mem := by rw [g7m,g6m,g5m,g4m,g3m,g2m,g1m]
  refine IEnds.callG (x := 9) (l2wbv_log2_imeets (d := d+1) (μ := σ7.mem) (r := live) hb3 wn)
    (List.Forall₂.cons (ESR.var g7) List.Forall₂.nil) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  rintro ret8 μ8 L8 ⟨e8,rfl,hL8⟩ σ8 g8 g8' g8m
  refine IEnds.setG (ESR.mulN (ESR.const hWw) (ESR.addN (ESR.var (by rw [g8]; exact e8 : σ8.loc 9 = ((Nat.log 2 n : ℕ) : ℤ)))
      (ESR.const (by omega)) hLw) wW) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ9 g9 g9' g9m => ?_
  have q6 : σ9.loc 6 = (ds.length : ℤ) := by
    rw [g9' 6 (by omega),g8' 6 (by omega),g7' 6 (by omega),g6' 6 (by omega),g5' 6 (by omega)]; exact g4
  have q2 : σ9.loc 2 = (fr : ℤ) := by
    rw [g9' 2 (by omega),g8' 2 (by omega),g7' 2 (by omega),g6' 2 (by omega),g5' 2 (by omega),
      g4' 2 (by omega),g3' 2 (by omega),g2' 2 (by omega),g1' 2 (by omega)]; simp [frame]
  refine IEnds.setG (ESR.addN (ESR.var q2) (ESR.mulN (ESR.const (W 4 (by omega))) (ESR.var q6)
      (W _ (by omega))) (W _ (by omega))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ10 g10 g10' g10m => ?_
  have hm10 : σ10.mem = mem := by rw [g10m,g9m,g8m,hm7]
  have q3' : σ10.loc 3 = (pr : ℤ) := by
    rw [g10' 3 (by omega),g9' 3 (by omega),g8' 3 (by omega),g7' 3 (by omega),g6' 3 (by omega),
      g5' 3 (by omega),g4' 3 (by omega)]; exact q3
  -- the allocation
  have hAl := l2wbAlloc_iends (P := P) (d := d+1) (mem := σ10.mem) (live := L8) (r := pr)
    (bt := fr+4*ds.length) (tab := tab) ds hb2 (by omega) sw l2weL_ge hLc h8
    (by rw [hm10]; exact p1) (by rw [hm10]; exact p2) (hL8 lp1) (hL8 lp2)
    (fun j h => ⟨by rw [hm10]; exact (dps j h).1,hL8 (dps j h).2⟩) (by omega) (by omega)
    (by have := hEeq; omega)
  refine IEnds.callG (x := 12) (IMeets.of_body hb1 hAl (R := fun ret μ' live' =>
      ret = (l2wbAPtr l2weL ds (fr+4*ds.length) ds.length : ℤ) ∧ L8 ⊆ live' ∧
      (∀ z, (z < fr+4*ds.length ∨ l2wbAPtr l2weL ds (fr+4*ds.length) ds.length ≤ z) → μ' z = σ10.mem z) ∧
      ∀ j (h : j < ds.length), μ' (fr+4*ds.length+j) = (l2wbAPtr l2weL ds (fr+4*ds.length) j : ℤ) ∧
        ((fr+4*ds.length+j : ℕ) : ℤ) ∈ live' ∧
        oracleLightDenseSpan live' (l2wbAPtr l2weL ds (fr+4*ds.length) j) (l2weL^ds[j]) ∧
        ∀ q < l2weL^ds[j], μ' (l2wbAPtr l2weL ds (fr+4*ds.length) j+q) = 0))
    (List.Forall₂.cons (ESR.var q3') (List.Forall₂.cons (ESR.var g10) List.Forall₂.nil)) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  rintro retA μA LA ⟨eA,hLA,hkA,hjA⟩ σA gA gA' gAm
  rw [hm10] at hkA
  -- registers after the allocation
  have rA : ∀ y, y ≠ 12 → y ≠ 11 → y ≠ 10 → y ≠ 9 → y ≠ 8 → y ≠ 7 → y ≠ 6 → y ≠ 5 → y ≠ 4 → y ≠ 3 →
      σA.loc y = (⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ : State).loc y := by
    intro y a12 a11 a10 a9 a8 a7 a6 a5 a4 a3
    rw [gA' y a12,g10' y a11,g9' y a10,g8' y a9,g7' y a8,g6' y a8,g5' y a7,g4' y a6,g3' y a5,
      g2' y a4,g1' y a3]
  have rA1 : σA.loc 1 = (r : ℤ) := by rw [rA 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)]; exact f1
  have rA2 : σA.loc 2 = (fr : ℤ) := by rw [gA' 2 (by omega),g10' 2 (by omega)]; exact q2
  have rA3 : σA.loc 3 = (pr : ℤ) := by rw [gA' 3 (by omega)]; exact q3'
  have rA4 : σA.loc 4 = (bt : ℤ) := by
    rw [gA' 4 (by omega),g10' 4 (by omega),g9' 4 (by omega),g8' 4 (by omega),g7' 4 (by omega),
      g6' 4 (by omega),g5' 4 (by omega),g4' 4 (by omega),g3' 4 (by omega)]; exact g2
  have rA5 : σA.loc 5 = (lay : ℤ) := by
    rw [gA' 5 (by omega),g10' 5 (by omega),g9' 5 (by omega),g8' 5 (by omega),g7' 5 (by omega),
      g6' 5 (by omega)]; exact q5
  have rA6 : σA.loc 6 = (ds.length : ℤ) := by rw [gA' 6 (by omega),g10' 6 (by omega)]; exact q6
  have rA7 : σA.loc 7 = (tab : ℤ) := by
    rw [gA' 7 (by omega),g10' 7 (by omega),g9' 7 (by omega),g8' 7 (by omega),g7' 7 (by omega),
      g6' 7 (by omega)]; exact g5
  have rA10 : σA.loc 10 = (l2wepW n : ℤ) := by
    rw [gA' 10 (by omega),g10' 10 (by omega),g9]; rfl
  have rA11 : σA.loc 11 = ((fr+4*ds.length : ℕ) : ℤ) := by rw [gA' 11 (by omega)]; exact g10
  have rA12 : σA.loc 12 = (c.E : ℤ) := by rw [gA,eA,hcE]
  have hlA : live ⊆ LA := hL8.trans hLA
  -- the loop
  have ok : c.Ok lim μA LA := by
    refine ⟨fun j hj => ?_,fun j hj => ?_,fun j hj => ?_,le_rfl,by rw [hcA]; omega,
      by rw [hct]; omega,sw,fun j hj => ⟨?_,wB j hj⟩,by omega⟩
    · rw [hct] at hj
      obtain ⟨a1,a2,a3,a4⟩ := rows j hj
      show μA (tab+8*j+1) = (nr j : ℤ) ∧ μA (tab+8*j+3) = (nc j : ℤ) ∧ ((tab+8*j+1 : ℕ) : ℤ) ∈ LA ∧
        ((tab+8*j+3 : ℕ) : ℤ) ∈ LA ∧ tab+8*j+3 < fr
      exact ⟨by rw [hkA (tab+8*j+1) (Or.inl (by omega))]; exact a1,
        by rw [hkA (tab+8*j+3) (Or.inl (by omega))]; exact a2,hlA a3,hlA a4,by omega⟩
    · obtain ⟨a1,a2,-,-⟩ := hjA j hj
      exact ⟨a1,a2⟩
    · rw [hct] at hj
      obtain ⟨a1,a2,a3⟩ := bps j hj
      show μA (bt+j) = (bP j : ℤ) ∧ ((bt+j : ℕ) : ℤ) ∈ LA ∧ bt+j < fr
      exact ⟨by rw [hkA (bt+j) (Or.inl (by omega))]; exact a1,hlA a2,a3⟩
    · rw [hct] at hj
      have := l2wbAPtr_mono l2weL ds (fr+4*ds.length) (Nat.le_of_lt hj)
      show l2wbAPtr l2weL ds (fr+4*ds.length) j ≤ lim.space
      rw [hcE] at hEt; omega
  refine IEnds.seq (Q₁ := fun σ r => c.Inv μA LA c.t σ r ∧ ∀ y < 12, σ.loc y = σA.loc y)
    ((∑ j ∈ Finset.range ds.length, (1+l2wepTime (nr j*nc j)+7))+1+5) ?_ ?_ (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  · refine IEnds.forVar (fun j σ r => c.Inv μA LA j σ r ∧ ∀ y < 12, σ.loc y = σA.loc y) ds.length
      (fun j => l2wepTime (nr j*nc j)) ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,le_rfl,fun z hz => by omega⟩,?_⟩ ?_
      (fun σ r h h' => h') ?_ (W _ (by omega)) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    · show Function.update σA.loc 13 0 2 = _; rw [Function.update_of_ne (by omega)]; exact rA2
    · show Function.update σA.loc 13 0 4 = _; rw [Function.update_of_ne (by omega)]; exact rA4
    · show Function.update σA.loc 13 0 7 = _; rw [Function.update_of_ne (by omega)]; exact rA7
    · show Function.update σA.loc 13 0 11 = _; rw [Function.update_of_ne (by omega)]; exact rA11
    · show Function.update σA.loc 13 0 12 = _; rw [Function.update_of_ne (by omega),hc0]; exact rA12
    · show σA.mem = _
      rw [gAm]; funext z; unfold L2wepCfg.memP; split_ifs <;> first | omega | rfl
    · intro y hy; show Function.update σA.loc 13 0 y = _; rw [Function.update_of_ne (by omega)]
    · intro j σ r hj h13 hI
      refine (l2wepRound_iends hb2 (by omega) ok hj h13 hI.1).mono le_rfl ?_
      rintro σ' r' ⟨x1,x2,x3⟩
      refine ⟨x1,x3,fun y hy => ?_⟩
      show Function.update σ'.loc 13 _ y = _
      rw [Function.update_of_ne (by omega),x2 y hy,hI.2 y hy]
    · intro j σ r hj h13 hI
      exact ESR.var (by rw [hI.2 6 (by omega)]; exact rA6)
  rintro σL rL ⟨⟨hReg,h12,hmem,hLL,hspan⟩,hy⟩
  have hmL : ∀ z < fr, σL.mem z = mem z := fun z hz => by
    rw [hmem]; unfold L2wepCfg.memP
    rw [if_neg (by omega),if_neg (by omega),hkA z (Or.inl (by omega))]
  refine (l2wepRec_iends (top := c.cur c.t) (rr := r) (fr := fr) (pr := pr) (bt := bt) (lay := lay)
    (B := B) (lt := lt) (w := l2wepW n) h12 (by rw [hy 1 (by omega)]; exact rA1)
    (by rw [hy 2 (by omega)]; exact rA2) (by rw [hy 3 (by omega)]; exact rA3)
    (by rw [hy 4 (by omega)]; exact rA4) (by rw [hy 5 (by omega)]; exact rA5)
    (by rw [hy 10 (by omega)]; exact rA10) (by rw [hmL (r+4) (by omega)]; exact m4)
    (by rw [hmL (r+5) (by omega)]; exact m5) (hLL (hlA (lr 4 (by omega)))) (hLL (hlA (lr 5 (by omega))))
    (by rw [hct]; omega) (by rw [hct]; omega) sw).mono (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  rintro σ' r' ⟨o1,o2,o3,o4⟩
  refine ⟨o1,fun z hz => o3 (hLL (hlA hz)),μA,fun z hz => hkA z (by rw [hcE] at hz; exact hz),
    fun j h => ⟨fun i h1 h2 => o3 (hLL ((hjA j h).2.2.1 i h1 h2)),(hjA j h).2.2.2⟩,?_,
    fun z hz => o3 (hspan z hz),o4⟩
  rw [o2,hmem,hct]

end Run

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_WPanelFits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, panel fit (4/4 a): `k·l2Packed` fits (`l2w_entriesFits`)

`l2Width_main` with one more logarithm: `k ≤ 10·L`, so `k·l2WidthMax ≤ 540·(pairC+1)·u·L^5·#ch`
and the polylog costs `n^{6·10⁻¹⁴}`. Off the regular set the clock is `k·l2WidthMax` itself.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 2000000 in
theorem l2wp_entries_main (pairC : ℕ) : ∃ C N : ℕ, ∀ pars, h2Regular N pars →
    (⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars)*l2WidthMax pairC pars ≤ C*(h2Env pars+1) := by
  let ψ := binomialEntropy 1 (8024864471460624/10^17 : ℝ)
  let b := fullFoldWitnessBlockExponent
  let ε₁ : ℝ := 1/10^14
  let A : ℝ := 2*(2/ε₁+1)
  let K : ℝ := 540*((pairC : ℝ)+1)*2*A^6*8
  have hψ0 : 0 ≤ ψ := lowEntropy_nonneg
  have hψ1 : ψ ≤ 1 := lowEntropy_le_one
  have hε₁ : 0 < ε₁ := by norm_num [ε₁]
  have hA : 0 ≤ A := by positivity
  have hK : 0 ≤ K := by positivity
  refine ⟨⌈K⌉₊,2,fun pars hReg => ?_⟩
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  set n := parN pars with hn
  set s := parS pars with hsdef
  set p := parP pars with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨_,hsHi,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hsHi hs1 hsn
  have hb : 0 ≤ b := by unfold b fullFoldWitnessBlockExponent; positivity
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hpn : p ≤ n := by
    have h1 : (p : ℝ) ≤ n := hpb.trans (by
      calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = n := Real.rpow_one _)
    exact_mod_cast h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hφ : 0 ≤ h2Phase pars := by
    unfold h2Phase
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ p by omega))
  have hpφ : (p : ℝ) = (n : ℝ)^(h2Phase pars) := by
    unfold h2Phase
    exact (Real.rpow_logb hn0 hn1R.ne' hp0).symm
  set φ := h2Phase pars with hφdef
  set M := h2Mid pars with hMdef
  set u := (n+s-1)/s*(n*n) with hudef
  set ℓ := Nat.log 2 n with hℓ
  set L := ℓ+M+1 with hLdef
  set chan := lowChannelCount M with hchandef
  have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hM4 : 4^M ≤ 4*(s*p) := four_pow_clog_le _ hsp
  have hMl : M ≤ ℓ+1 := by
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^M < 4^(ℓ+2) := by
      calc 4^M ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  -- the natural bound (as in `l2WidthMax_le_env`)
  have hruns : 2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1 ≤ 27*L := by
    have := outer_le M; omega
  have hw : selectorLowFullFoldCutoff M ≤ L := (selectorLowFullFoldCutoff_le M).trans (by omega)
  have hlog : (ℓ+1)^2 ≤ L^2 := Nat.pow_le_pow_left (by omega) 2
  have hW0 : l2WidthMax pairC pars ≤ 54*(pairC+1)*(u*(L^4*chan)) := by
    unfold l2WidthMax h2WidthMax
    change 2*(u*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1)*(chan*(pairC*(ℓ+1)^2)))*
      selectorLowFullFoldCutoff M ≤ _
    calc 2*(u*(2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1)*(chan*(pairC*(ℓ+1)^2)))*
          selectorLowFullFoldCutoff M ≤ 2*(u*(27*L)*(chan*(pairC*L^2)))*L := by gcongr
      _ = 54*pairC*(u*(L^4*chan)) := by ring
      _ ≤ 54*(pairC+1)*(u*(L^4*chan)) := by gcongr; omega
  have hkL : ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M ≤ 10*L := by
    have := outer_le M; omega
  have hW : (⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars ≤
      540*(pairC+1)*(u*(L^5*chan)) := by
    calc (⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars ≤
          (10*L)*(54*(pairC+1)*(u*(L^4*chan))) := Nat.mul_le_mul hkL hW0
      _ = _ := by ring
  -- real bounds on the three factors
  have hu : (u : ℝ) ≤ 2*(n : ℝ)^(3-b) := by
    have h := selectorWitnessBlockMajorRequests_le hn1
    have he : u = walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n := by
      rw [hudef]; unfold walshNativeBlockCount; rw [hs]; ring
    rw [he]; exact h
  have hL : (L : ℝ) ≤ A*(n : ℝ)^ε₁ := by
    have h := natLog_succ_le_rpow hn1 hε₁
    have h2 : (L : ℝ) ≤ 2*(((ℓ : ℕ) : ℝ)+1) := by
      have : L ≤ 2*(ℓ+1) := by omega
      exact_mod_cast this
    calc _ ≤ 2*(((ℓ : ℕ) : ℝ)+1) := h2
      _ ≤ 2*((2/ε₁+1)*(n : ℝ)^ε₁) := by gcongr
      _ = _ := by ring
  have hVol : ((2 : ℝ)^(2*M))^ψ ≤ 8*(n : ℝ)^((b+φ)*ψ) := by
    have h1 : (2 : ℝ)^(2*M) ≤ 8*(n : ℝ)^(b+φ) := by
      have e1 : (2 : ℝ)^(2*M) = ((4^M : ℕ) : ℝ) := by push_cast; rw [pow_mul]; norm_num
      have h4 : ((4^M : ℕ) : ℝ) ≤ 4*((s : ℝ)*(p : ℝ)) := by exact_mod_cast hM4
      rw [e1]
      calc _ ≤ 4*((s : ℝ)*(p : ℝ)) := h4
        _ ≤ 4*((2*(n : ℝ)^b)*(n : ℝ)^φ) := by rw [hpφ]; gcongr
        _ = 8*(n : ℝ)^(b+φ) := by rw [Real.rpow_add hn0]; ring
    have h8 : (8 : ℝ)^ψ ≤ 8 := by
      calc (8 : ℝ)^ψ ≤ (8 : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hψ1
        _ = 8 := Real.rpow_one _
    calc ((2 : ℝ)^(2*M))^ψ ≤ (8*(n : ℝ)^(b+φ))^ψ := Real.rpow_le_rpow (by positivity) h1 hψ0
      _ = (8 : ℝ)^ψ*(n : ℝ)^((b+φ)*ψ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hn0.le]
      _ ≤ 8*(n : ℝ)^((b+φ)*ψ) := by gcongr
  have hChan : (chan : ℝ) ≤ (L : ℝ)*(8*(n : ℝ)^((b+φ)*ψ)) := by
    have h := lowChannelCount_le M
    have hw' : (selectorLowFullFoldCutoff M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hw
    calc _ ≤ _ := h
      _ ≤ _ := by gcongr
  -- assemble
  let X := 3-b+(b+φ)*ψ+6*ε₁
  have hReal : (((⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars : ℕ) : ℝ) ≤ K*(n : ℝ)^X := by
    have hW' : (((⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars : ℕ) : ℝ) ≤
        540*((pairC : ℝ)+1)*((u : ℝ)*((L : ℝ)^5*(chan : ℝ))) := by
      exact_mod_cast hW
    have hL4 : (L : ℝ)^5 ≤ (A*(n : ℝ)^ε₁)^5 := pow_le_pow_left₀ (by positivity) hL 5
    calc _ ≤ 540*((pairC : ℝ)+1)*((u : ℝ)*((L : ℝ)^5*(chan : ℝ))) := hW'
      _ ≤ 540*((pairC : ℝ)+1)*((2*(n : ℝ)^(3-b))*((A*(n : ℝ)^ε₁)^5*
            ((A*(n : ℝ)^ε₁)*(8*(n : ℝ)^((b+φ)*ψ))))) := by
          gcongr
          exact hChan.trans (by gcongr)
      _ = K*(n : ℝ)^X := by
          have e2 : (n : ℝ)^X = (n : ℝ)^(3-b)*(((n : ℝ)^ε₁)^(5+1)*(n : ℝ)^((b+φ)*ψ)) := by
            rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_add hn0,← Real.rpow_add hn0]
            congr 1
            simp only [X]; push_cast; ring
          rw [e2]
          simp only [K]
          ring
  have hExp : X ≤ savedHighSparsePerTrialReadExponent φ+h2EnvSlack := by
    have h := savedHighSparseIncidenceExponent_le_read φ ψ (1/10^13) hφ
      lowEntropy_le_readBudget le_rfl
    simp only [savedHighSparseIncidenceExponent] at h
    simp only [X,ε₁,h2EnvSlack,b]
    norm_num at h ⊢
    linarith
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+h2EnvSlack) := by
      positivity
    linarith
  have hfin : (((⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars : ℕ) : ℝ) ≤
      (⌈K⌉₊ : ℝ)*((h2Env pars : ℝ)+1) := by
    have h1 : (((⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M)*l2WidthMax pairC pars : ℕ) : ℝ) ≤
        K*(h2Env pars : ℝ) :=
      hReal.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hnR hExp).trans hEnv) hK)
    have h2 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
    have h0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := by positivity
    nlinarith
  exact_mod_cast hfin

/-- The off-regular clock of the entries. -/
def l2wpEntriesClock (pairC : ℕ) (pars : List ℕ) : ℕ :=
  (⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars)*l2WidthMax pairC pars

theorem l2w_entriesFits_done : type_of% @l2w_entriesFits := by
  intro pairC
  obtain ⟨C,N,hC⟩ := l2wp_entries_main pairC
  refine ⟨C,N,l2wpEntriesClock pairC,fun x _ hp plan hG => ?_⟩
  have hP := frontierL2P_packed_done pairC x hp plan hG
  have hle : outer x hp*l2Packed x hp plan ≤ l2wpEntriesClock pairC (foldedScratchOracleTask.pars x) :=
    Nat.mul_le_mul_left _ hP
  unfold h2Clock
  split_ifs with hR
  · simpa using hle.trans (hC _ hR)
  · exact hle.trans (Nat.le_add_left _ _)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2w_entriesFits_done

end

-- ported by pkg/scripts/port.py

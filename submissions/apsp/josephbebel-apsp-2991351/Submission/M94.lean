import Submission.M39
import Submission.M4
import Submission.M41
import Submission.M43
import Submission.M64
import Submission.M75
import Submission.M76
import Submission.M8
import Submission.M85
import Submission.M88
import Submission.M89
import Submission.M90
import Submission.M93

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierL2_Build_IBucketsBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: the prelude, the round loop and the record
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section Body

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.setG {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {z : ℤ} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      IEnds lim P d s σ' r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setE he hT (h _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl)

theorem IEnds.storeG {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {b : ℕ} {z : ℤ} (ha : ESR lim σ r a (b : ℤ)) (he : ESR lim σ r e z)
    (hb : b < lim.space) (hT : a.cost+e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc = σ.loc → σ'.mem b = z → (∀ y, y ≠ b → σ'.mem y = σ.mem y) →
      IEnds lim P d s σ' (insert (b : ℤ) r) (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.storeThen b z ha.1 ha.2.1 he.1 he.2.1 hb ha.2.2 he.2.2 hT
    (h _ rfl (by simp) (fun y hy => by simp [Function.update_apply,hy]))

theorem IEnds.callG {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt}
    {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R) (hargs : List.Forall₂ (ESR lim σ r) args vals)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → ∀ σ' : State, σ'.loc x = ret →
      (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = μ' →
      IEnds lim P d s σ' r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q := by
  have ha := ESR.args hargs
  exact IEnds.callThen hp ha.1 ha.2.1 ha.2.2 hd hT (fun ret μ' r' hR =>
    h ret μ' r' hR _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl)

/-- The prelude time. -/
def l2wbkPreTime (c : L2wbkCfg) (K : ℕ) : ℕ := 12*c.M+10*K+14*c.b+18*c.T+400

set_option maxHeartbeats 16000000 in
theorem l2wbkPre_iends {base : ℕ} {σ : State} {r : Set ℤ} (c : L2wbkCfg) {s p K : ℕ}
    (hb1 : P[base+1]? = some pcClog4Body) (hb2 : P[base+2]? = some pcCeilBody)
    (hd : d < lim.depth) (ok : c.Ok lim) (h1 : σ.loc 1 = c.r) (h2 : σ.loc 2 = c.fr)
    (m3 : σ.mem (c.r+3) = c.lay) (m10 : σ.mem (c.lay+10) = c.stop) (m0 : σ.mem c.stop = c.n)
    (m5 : σ.mem (c.stop+5) = s) (m6 : σ.mem (c.stop+6) = p) (mpt : σ.mem (c.r+5) = c.pt)
    (l3 : ((c.r+3 : ℕ) : ℤ) ∈ r) (l10 : ((c.lay+10 : ℕ) : ℤ) ∈ r) (l0 : (c.stop : ℤ) ∈ r)
    (l5 : ((c.stop+5 : ℕ) : ℤ) ∈ r) (l6 : ((c.stop+6 : ℕ) : ℤ) ∈ r)
    (lpt : ((c.r+5 : ℕ) : ℤ) ∈ r)
    (hrf : c.r+6 ≤ c.fr) (hlay : c.lay+11 ≤ c.fr) (hstop : c.stop+7 ≤ c.fr)
    (hM : c.M = Nat.clog 4 (s*p)) (hM4 : 4^c.M ≤ 2*c.n) (hK : ∀ j, j < K ↔ 1000*j < 10107*c.M)
    (hKle : K ≤ 11*c.M+1) (hk : c.k = K-c.M) (hb : c.b = Nat.clog 2 (2*c.n))
    (hW : ∀ z, z ≤ 2^20*(c.n+1)^2 → (z : ℤ) ≤ lim.word) :
    IEnds lim P d (l2wbkPre base) σ r (l2wbkPreTime c K) (fun σ' r' =>
      c.Regs σ' ∧ (∀ i < c.T, σ'.mem (c.fr+i) = ((2^i : ℕ) : ℤ)) ∧
      OracleWalshInitializedRange r' c.fr c.T ∧ (∀ z, z < c.fr → σ'.mem z = σ.mem z) ∧ r ⊆ r') := by
  obtain ⟨hbt,hdg,hP0,hZ,htop,hroom,hsw,hS,hT,hN⟩ := c.lay_facts ok
  have hn1 := ok.n1
  have hbig := ok.big
  have hA : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz => c.word_le ok hz
  have hfrs : c.fr+c.T ≤ lim.space := by omega
  have hMn : c.M ≤ 2*c.n := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans hM4
  have hMK : c.M ≤ K := by
    rcases Nat.eq_zero_or_pos c.M with h0|h0
    · omega
    · have := (hK (c.M-1)).mpr (by omega); omega
  have hbn : c.b ≤ 2*c.n := by
    rw [hb]; exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hb1' := ok.b1
  have hnn : c.n ≤ c.n*c.n := Nat.le_mul_of_pos_right _ (by omega)
  have hP : 2^20*(c.n+1)^2 = 2^20*(c.n*c.n)+2^21*c.n+2^20 := by ring
  have hW' : ∀ z, z ≤ 2^20*(c.n*c.n)+2^21*c.n+2^20 → (z : ℤ) ≤ lim.word := fun z hz =>
    hW z (by rw [hP]; exact hz)
  have hWn : ∀ z, z ≤ 2^20*(c.n*c.n) → (z : ℤ) ≤ lim.word := fun z hz => hW' z (by omega)
  have h16 : 16*c.b < c.T := by omega
  unfold l2wbkPre l2wbkPreTime
  -- lay
  refine IEnds.setG (ESR.load (ESR.addN (ESR.var h1) (ESR.const (hW' 3 (by omega))) (hA _ (by omega)))
    (by omega) m3 l3) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ1 a1 o1 n1 => ?_
  -- stop
  refine IEnds.setG (ESR.load (w := ((c.stop : ℕ) : ℤ)) (ESR.addN (ESR.var a1)
    (ESR.const (hW' 10 (by omega))) (hA _ (by omega))) (by omega) (by rw [n1]; exact m10) l10) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ2 a2 o2 n2 => ?_
  -- n
  refine IEnds.setG (ESR.load (w := ((c.n : ℕ) : ℤ)) (ESR.var a2) (by omega) (by rw [n2,n1]; exact m0) l0)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ3 a3 o3 n3 => ?_
  -- N
  have e4 : ESR lim σ3 r (v 5 *' v 5) ((c.N : ℕ) : ℤ) :=
    ESR.mulN (ESR.var a3) (ESR.var a3) (hWn _ (by omega))
  refine IEnds.setG e4 (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ4 a4 o4 n4 => ?_
  -- pt
  have b4_1 : σ4.loc 1 = c.r := by rw [o4 1 (by omega),o3 1 (by omega),o2 1 (by omega),o1 1 (by omega)]; exact h1
  refine IEnds.setG (ESR.load (w := ((c.pt : ℕ) : ℤ)) (ESR.addN (ESR.var b4_1)
    (ESR.const (hW' 5 (by omega))) (hA _ (by omega))) (by omega) (by rw [n4,n3,n2,n1]; exact mpt) lpt) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ5 a5 o5 n5 => ?_
  -- M
  have b5_4 : σ5.loc 4 = c.stop := by rw [o5 4 (by omega),o4 4 (by omega),o3 4 (by omega)]; exact a2
  have hσ5m : σ5.mem = σ.mem := by rw [n5,n4,n3,n2,n1]
  have hs5 : ESR lim σ5 r (M (v 4 +' k 5)) (s : ℤ) :=
    ESR.load (ESR.addN (ESR.var b5_4) (ESR.const (hW' 5 (by omega))) (hA _ (by omega))) (by omega)
      (by rw [hσ5m]; exact m5) l5
  have hp5 : ESR lim σ5 r (M (v 4 +' k 6)) (p : ℤ) :=
    ESR.load (ESR.addN (ESR.var b5_4) (ESR.const (hW' 6 (by omega))) (hA _ (by omega))) (by omega)
      (by rw [hσ5m]; exact m6) l6
  have hclog := l2_clog_imeets (P := P) (d := d+1) (μ := σ5.mem) (r := r) (s := s) (q := p)
    (B := 2*c.n+4) hb1 (hW' _ (by omega)) (by rw [← hM]; omega) (by omega)
  rw [← hM] at hclog
  refine IEnds.callG (x := 8) hclog (.cons hs5 (.cons hp5 .nil)) hd
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
    fun ret μ' r6 ⟨e1,e2,e3⟩ σ6 a6 o6 n6 => ?_
  rw [e1] at a6
  -- K
  refine IEnds.callG (x := 9) (l2wbk_ceil_imeets (M := c.M) (T := K) (B := 10107*c.M+1000*K+20000)
    hb2 (hW' _ (by omega)) hK (by omega) (by omega) (by omega)) (.cons (ESR.var a6) .nil) hd
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,← hM]; omega)
    fun ret' μ'' r7 ⟨f1,f2,f3⟩ σ7 a7 o7 n7 => ?_
  rw [f1] at a7
  -- k
  have b7_8 : σ7.loc 8 = c.M := by rw [o7 8 (by omega)]; exact a6
  have e8 : ESR lim σ7 r7 (v 9 -' v 8) ((c.k : ℕ) : ℤ) := by
    rw [hk]; exact ESR.subN (ESR.var a7) (ESR.var b7_8) hMK (hW' _ (by omega))
  refine IEnds.setG e8 (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ8 a8 o8 n8 => ?_
  -- S
  have e9 : ESR lim σ8 r7 (k 4 +' k 4 *' v 9) ((c.S : ℕ) : ℤ) :=
    ESR.addN (ESR.const (hW' 4 (by omega))) (ESR.mulN (ESR.const (hW' 4 (by omega))) (ESR.var a8)
      (hW' _ (by omega))) (hW' _ (by omega))
  refine IEnds.setG e9 (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ9 a9 o9 n9 => ?_
  refine IEnds.setG (ESR.const (hW' 1 (by omega)) : ESR lim σ9 r7 (k 1) ((1 : ℕ) : ℤ))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ10 a10 o10 n10 => ?_
  refine IEnds.setG (ESR.const (hW' 0 (by omega)) : ESR lim σ10 r7 (k 0) ((0 : ℕ) : ℤ))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ11 a11 o11 n11 => ?_
  -- b
  have b11_5 : σ11.loc 5 = c.n := by
    rw [o11 5 (by omega),o10 5 (by omega),o9 5 (by omega),o8 5 (by omega),o7 5 (by omega),
      o6 5 (by omega),o5 5 (by omega),o4 5 (by omega)]; exact a3
  have b11_11 : σ11.loc 11 = 1 := by rw [o11 11 (by omega)]; simpa using a10
  have b11_12 : σ11.loc 12 = 0 := by simpa using a11
  refine IEnds.seq (Nat.clog 2 (2*c.n)*14+6) (l2wbk_double_iends hn1 b11_5 b11_11 b11_12
    (hW' _ (by omega))) ?_ (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; rw [← hb]; omega)
  rintro σ12 r12 ⟨a12a,a12,o12,n12,hr12⟩
  rw [hr12]
  rw [← hb] at a12
  -- T
  have e13 : ESR lim σ12 r7 (k 80 *' v 12) ((c.T : ℕ) : ℤ) :=
    ESR.mulN (ESR.const (hW' 80 (by omega))) (ESR.var a12) (hW' _ (by omega))
  refine IEnds.setG e13 (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ13 a13 o13 n13 => ?_
  -- bt
  have b13_2 : σ13.loc 2 = c.fr := by
    rw [o13 2 (by omega),o12 2 (by omega) (by omega),o11 2 (by omega),o10 2 (by omega),
      o9 2 (by omega),o8 2 (by omega),o7 2 (by omega),o6 2 (by omega),o5 2 (by omega),
      o4 2 (by omega),o3 2 (by omega),o2 2 (by omega),o1 2 (by omega)]; exact h2
  refine IEnds.setG (ESR.addN (ESR.var b13_2) (ESR.var a13) (hA _ (by omega)) :
    ESR lim σ13 r7 (v 2 +' v 13) ((c.bt : ℕ) : ℤ)) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ14 a14 o14 n14 => ?_
  -- dig
  have b14_9 : σ14.loc 9 = c.k := by
    rw [o14 9 (by omega),o13 9 (by omega),o12 9 (by omega) (by omega),o11 9 (by omega),
      o10 9 (by omega),o9 9 (by omega)]; exact a8
  refine IEnds.setG (ESR.addN (ESR.var a14) (ESR.mulN (ESR.const (hW' 12 (by omega))) (ESR.var b14_9)
    (hA _ (by omega))) (hA _ (by omega)) : ESR lim σ14 r7 (v 26 +' k 12 *' v 9) ((c.dig : ℕ) : ℤ))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ15 a15 o15 n15 => ?_
  -- P0
  have b15_6 : σ15.loc 6 = c.N := by
    rw [o15 6 (by omega),o14 6 (by omega),o13 6 (by omega),o12 6 (by omega) (by omega),
      o11 6 (by omega),o10 6 (by omega),o9 6 (by omega),o8 6 (by omega),o7 6 (by omega),
      o6 6 (by omega),o5 6 (by omega)]; exact a4
  have b15_13 : σ15.loc 13 = c.T := by rw [o15 13 (by omega),o14 13 (by omega)]; exact a13
  refine IEnds.setG (ESR.addN (ESR.var a15) (ESR.mulN (ESR.var b15_6) (ESR.var b15_13)
    (hA _ (by omega))) (hA _ (by omega)) : ESR lim σ15 r7 (v 27 +' v 6 *' v 13) ((c.P0 : ℕ) : ℤ))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ16 a16 o16 n16 => ?_
  -- Z
  have b16_6 : σ16.loc 6 = c.N := by rw [o16 6 (by omega)]; exact b15_6
  refine IEnds.setG (ESR.addN (ESR.mulN (ESR.const (hW' 3 (by omega))) (ESR.var b16_6)
    (hWn _ (by omega))) (ESR.const (hW' 4 (by omega))) (hWn _ (by omega)) :
    ESR lim σ16 r7 (k 3 *' v 6 +' k 4) ((c.Z : ℕ) : ℤ)) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ17 a17 o17 n17 => ?_
  refine IEnds.setG (ESR.const (hW' 1 (by omega)) : ESR lim σ17 r7 (k 1) ((1 : ℕ) : ℤ))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ18 a18 o18 n18 => ?_
  -- powers
  have b18_2 : σ18.loc 2 = c.fr := by
    rw [o18 2 (by omega),o17 2 (by omega),o16 2 (by omega),o15 2 (by omega),o14 2 (by omega)]
    exact b13_2
  have b18_13 : σ18.loc 13 = c.T := by
    rw [o18 13 (by omega),o17 13 (by omega),o16 13 (by omega)]; exact b15_13
  refine IEnds.seq (c.T*18+6) (l2wbk_powers_iends b18_2 b18_13 (by simpa using a18) ok.pow hfrs hsw)
    ?_ (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rintro σ19 r19 ⟨o19,p19,m19,l19,s19⟩
  -- R
  have b19_2 : σ19.loc 2 = c.fr := by rw [o19 2 (by omega) (by omega)]; exact b18_2
  have b19_12 : σ19.loc 12 = c.b := by
    rw [o19 12 (by omega) (by omega),o18 12 (by omega),o17 12 (by omega),o16 12 (by omega),
      o15 12 (by omega),o14 12 (by omega),o13 12 (by omega)]; exact a12
  have eR : ESR lim σ19 r19 (M (v 2 +' k 16 *' v 12)) ((c.R : ℕ) : ℤ) := by
    refine ESR.load (ESR.addN (ESR.var b19_2) (ESR.mulN (ESR.const (hW' 16 (by omega)))
      (ESR.var b19_12) (hA _ (by omega))) (hA _ (by omega))) (by omega) (p19 _ h16) ?_
    have := l19 ((16*c.b : ℕ) : ℤ) (by positivity) (by exact_mod_cast h16)
    push_cast at this ⊢; exact this
  refine IEnds.set eR.1 eR.2.2 (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  rw [eR.2.1]
  have hmemT : ∀ z, z < c.fr → σ19.mem z = σ.mem z := by
    intro z hz
    rw [m19 z (Or.inl hz),n18,n17,n16,n15,n14,n13,n12,n11,n10,n9,n8,n7,f2,n6,e2,hσ5m]
  refine ⟨?_,fun i hi => p19 i hi,l19,hmemT,e3.trans (f3.trans s19)⟩
  -- the registers
  have L : ∀ y, y ≠ 16 → y ≠ 14 → y ≠ 15 →
      ({ σ19 with loc := Function.update σ19.loc 16 ((c.R : ℕ) : ℤ) } : State).loc y = σ18.loc y :=
    fun y h1 h2 h3 => by
      show Function.update σ19.loc 16 _ y = _
      rw [Function.update_of_ne h1]; exact o19 y h2 h3
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [L 1 (by omega) (by omega) (by omega),o18 1 (by omega),o17 1 (by omega),o16 1 (by omega),
      o15 1 (by omega),o14 1 (by omega),o13 1 (by omega),o12 1 (by omega) (by omega),
      o11 1 (by omega),o10 1 (by omega),o9 1 (by omega),o8 1 (by omega),o7 1 (by omega),
      o6 1 (by omega),o5 1 (by omega)]; exact b4_1
  · rw [L 2 (by omega) (by omega) (by omega)]; exact b18_2
  · rw [L 3 (by omega) (by omega) (by omega),o18 3 (by omega),o17 3 (by omega),o16 3 (by omega),
      o15 3 (by omega),o14 3 (by omega),o13 3 (by omega),o12 3 (by omega) (by omega),
      o11 3 (by omega),o10 3 (by omega),o9 3 (by omega),o8 3 (by omega),o7 3 (by omega),
      o6 3 (by omega),o5 3 (by omega),o4 3 (by omega),o3 3 (by omega),o2 3 (by omega)]; exact a1
  · rw [L 4 (by omega) (by omega) (by omega),o18 4 (by omega),o17 4 (by omega),o16 4 (by omega),
      o15 4 (by omega),o14 4 (by omega),o13 4 (by omega),o12 4 (by omega) (by omega),
      o11 4 (by omega),o10 4 (by omega),o9 4 (by omega),o8 4 (by omega),o7 4 (by omega),
      o6 4 (by omega)]; exact b5_4
  · rw [L 5 (by omega) (by omega) (by omega),o18 5 (by omega),o17 5 (by omega),o16 5 (by omega),
      o15 5 (by omega),o14 5 (by omega),o13 5 (by omega),o12 5 (by omega) (by omega)]; exact b11_5
  · rw [L 6 (by omega) (by omega) (by omega),o18 6 (by omega),o17 6 (by omega)]; exact b16_6
  · rw [L 7 (by omega) (by omega) (by omega),o18 7 (by omega),o17 7 (by omega),o16 7 (by omega),
      o15 7 (by omega),o14 7 (by omega),o13 7 (by omega),o12 7 (by omega) (by omega),
      o11 7 (by omega),o10 7 (by omega),o9 7 (by omega),o8 7 (by omega),o7 7 (by omega),
      o6 7 (by omega)]; exact a5
  · rw [L 8 (by omega) (by omega) (by omega),o18 8 (by omega),o17 8 (by omega),o16 8 (by omega),
      o15 8 (by omega),o14 8 (by omega),o13 8 (by omega),o12 8 (by omega) (by omega),
      o11 8 (by omega),o10 8 (by omega),o9 8 (by omega),o8 8 (by omega)]; exact b7_8
  · rw [L 9 (by omega) (by omega) (by omega),o18 9 (by omega),o17 9 (by omega),o16 9 (by omega),
      o15 9 (by omega)]; exact b14_9
  · rw [L 10 (by omega) (by omega) (by omega),o18 10 (by omega),o17 10 (by omega),o16 10 (by omega),
      o15 10 (by omega),o14 10 (by omega),o13 10 (by omega),o12 10 (by omega) (by omega),
      o11 10 (by omega),o10 10 (by omega)]; exact a9
  · rw [L 12 (by omega) (by omega) (by omega),o18 12 (by omega),o17 12 (by omega),o16 12 (by omega),
      o15 12 (by omega),o14 12 (by omega),o13 12 (by omega)]; exact a12
  · rw [L 13 (by omega) (by omega) (by omega),o18 13 (by omega),o17 13 (by omega),
      o16 13 (by omega)]; exact b15_13
  · simp
  · rw [L 21 (by omega) (by omega) (by omega),o18 21 (by omega),o17 21 (by omega)]; exact a16
  · rw [L 22 (by omega) (by omega) (by omega),o18 22 (by omega)]; exact a17
  · rw [L 26 (by omega) (by omega) (by omega),o18 26 (by omega),o17 26 (by omega),o16 26 (by omega),
      o15 26 (by omega)]; exact a14
  · rw [L 27 (by omega) (by omega) (by omega),o18 27 (by omega),o17 27 (by omega),
      o16 27 (by omega)]; exact a15

/-- The record: `[top+8, srt, xi, lay, B, pt, ct, bt]` at `top`. -/
def l2wbkRec (c : L2wbkCfg) (μ0 : ℕ → ℤ) : List ℤ :=
  [((c.top+8 : ℕ) : ℤ),μ0 (c.r+1),μ0 (c.r+2),(c.lay : ℤ),μ0 (c.r+4),(c.pt : ℤ),μ0 (c.r+6),
    (c.bt : ℤ)]

set_option maxHeartbeats 16000000 in
theorem l2wbkPost_iends {σ : State} {r : Set ℤ} (c : L2wbkCfg) (μ0 : ℕ → ℤ) (ok : c.Ok lim)
    (hR : c.Regs σ) (hmem : ∀ z < c.fr, σ.mem z = μ0 z) (lr : ∀ i < 7, ((c.r+i : ℕ) : ℤ) ∈ r)
    (hrf : c.r+7 ≤ c.fr) :
    IEnds lim P d l2wbkPost σ r 200 (fun σ' r' =>
      σ'.loc 0 = c.top ∧ (∀ z < c.top, σ'.mem z = σ.mem z) ∧ Seg σ'.mem c.top (l2wbkRec c μ0) ∧
      (∀ i < 8, ((c.top+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r') := by
  obtain ⟨hbt,hdg,hP0,hZ,htop,hroom,hsw,hS,hT,hN⟩ := c.lay_facts ok
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g12,g13,g16,g21,g22,g26,g27⟩ := hR
  have hbig := ok.big
  have hA : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz => c.word_le ok hz
  have hfrT : c.fr ≤ c.top := by omega
  have hk4 : 4*c.k ≤ c.top := by
    have : 4*c.k ≤ 4*c.k*c.Z := Nat.le_mul_of_pos_right _ (by omega)
    omega
  unfold l2wbkPost
  have eTop : ESR lim σ r (v 21 +' k 4 *' v 9 *' v 22) ((c.top : ℕ) : ℤ) :=
    ESR.addN (ESR.var g21) (ESR.mulN (ESR.mulN (ESR.const (hA 4 (by omega))) (ESR.var g9)
      (hA _ (by omega))) (ESR.var g22) (hA _ (by omega))) (hA _ (by omega))
  refine IEnds.setG eTop (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σa aa oa na => ?_
  have hadr : ∀ (σ' : State) (r' : Set ℤ), σ'.loc 28 = c.top → ∀ i ≤ 8,
      ESR lim σ' r' (v 28 +' k i) ((c.top+i : ℕ) : ℤ) := fun σ' r' h i hi =>
    ESR.addN (ESR.var h) (ESR.const (hA i (by omega))) (hA _ (by omega))
  have hld : ∀ (σ' : State) (r' : Set ℤ), σ'.loc 1 = c.r → (∀ z < c.fr, σ'.mem z = μ0 z) →
      r ⊆ r' → ∀ i < 7, ESR lim σ' r' (M (v 1 +' k i)) (μ0 (c.r+i)) := fun σ' r' h1 hm hr i hi =>
    ESR.load (ESR.addN (ESR.var h1) (ESR.const (hA i (by omega))) (hA _ (by omega))) (by omega)
      (hm _ (by omega)) (hr (lr i hi))
  have la1 : σa.loc 1 = c.r := by rw [oa 1 (by omega)]; exact g1
  have la3 : σa.loc 3 = c.lay := by rw [oa 3 (by omega)]; exact g3
  have la7 : σa.loc 7 = c.pt := by rw [oa 7 (by omega)]; exact g7
  have la26 : σa.loc 26 = c.bt := by rw [oa 26 (by omega)]; exact g26
  have hma : ∀ z < c.fr, σa.mem z = μ0 z := fun z hz => by rw [na]; exact hmem z hz
  -- the stores
  have hT0 : ESR lim σa r (v 28 +' k 8) ((c.top+8 : ℕ) : ℤ) := hadr σa r aa 8 le_rfl
  refine IEnds.storeG (ESR.var aa) hT0 (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ0 q0 w0 e0 => ?_
  have hR1 : r ⊆ insert ((c.top : ℕ) : ℤ) r := Set.subset_insert _ _
  refine IEnds.storeG (hadr σ0 _ (by rw [q0]; exact aa) 1 (by omega))
    (hld σ0 _ (by rw [q0]; exact la1) (fun z hz => by rw [e0 z (by omega)]; exact hma z hz) hR1 1
      (by omega)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ1 q1 w1 e1 => ?_
  refine IEnds.storeG (hadr σ1 _ (by rw [q1,q0]; exact aa) 2 (by omega))
    (hld σ1 _ (by rw [q1,q0]; exact la1)
      (fun z hz => by rw [e1 z (by omega),e0 z (by omega)]; exact hma z hz)
      (hR1.trans (Set.subset_insert _ _)) 2 (by omega)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ2 q2 w2 e2 => ?_
  refine IEnds.storeG (hadr σ2 _ (by rw [q2,q1,q0]; exact aa) 3 (by omega))
    (ESR.var (z := ((c.lay : ℕ) : ℤ)) (by rw [q2,q1,q0]; exact la3)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ3 q3 w3 e3 => ?_
  refine IEnds.storeG (hadr σ3 _ (by rw [q3,q2,q1,q0]; exact aa) 4 (by omega))
    (hld σ3 _ (by rw [q3,q2,q1,q0]; exact la1)
      (fun z hz => by rw [e3 z (by omega),e2 z (by omega),e1 z (by omega),e0 z (by omega)]
                      exact hma z hz)
      (hR1.trans ((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans
        (Set.subset_insert _ _)))) 4 (by omega)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ4 q4 w4 e4 => ?_
  refine IEnds.storeG (hadr σ4 _ (by rw [q4,q3,q2,q1,q0]; exact aa) 5 (by omega))
    (ESR.var (z := ((c.pt : ℕ) : ℤ)) (by rw [q4,q3,q2,q1,q0]; exact la7)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ5 q5 w5 e5 => ?_
  refine IEnds.storeG (hadr σ5 _ (by rw [q5,q4,q3,q2,q1,q0]; exact aa) 6 (by omega))
    (hld σ5 _ (by rw [q5,q4,q3,q2,q1,q0]; exact la1)
      (fun z hz => by
        rw [e5 z (by omega),e4 z (by omega),e3 z (by omega),e2 z (by omega),e1 z (by omega),
          e0 z (by omega)]
        exact hma z hz)
      (hR1.trans ((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans
        ((Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans
          (Set.subset_insert _ _)))))) 6 (by omega)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ6 q6 w6 e6 => ?_
  refine IEnds.storeG (hadr σ6 _ (by rw [q6,q5,q4,q3,q2,q1,q0]; exact aa) 7 (by omega))
    (ESR.var (z := ((c.bt : ℕ) : ℤ)) (by rw [q6,q5,q4,q3,q2,q1,q0]; exact la26)) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ7 q7 w7 e7 => ?_
  have l28 : σ7.loc 28 = c.top := by rw [q7,q6,q5,q4,q3,q2,q1,q0]; exact aa
  refine IEnds.set (ESR.var (r := insert ((c.top+7 : ℕ) : ℤ) (insert ((c.top+6 : ℕ) : ℤ)
    (insert ((c.top+5 : ℕ) : ℤ) (insert ((c.top+4 : ℕ) : ℤ) (insert ((c.top+3 : ℕ) : ℤ)
    (insert ((c.top+2 : ℕ) : ℤ) (insert ((c.top+1 : ℕ) : ℤ) (insert ((c.top : ℕ) : ℤ) r))))))))
    (lim := lim) l28).1 trivial (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  have hE : ∀ z, (z < c.top ∨ c.top+8 ≤ z) → σ7.mem z = σa.mem z := fun z hz => by
    rw [e7 z (by omega),e6 z (by omega),e5 z (by omega),e4 z (by omega),e3 z (by omega),
      e2 z (by omega),e1 z (by omega),e0 z (by omega)]
  refine ⟨by simp [Expr.val,l28],fun z hz => by rw [hE z (Or.inl hz),na],fun i hi => ?_,
    fun i hi => ?_,?_⟩
  · simp only [l2wbkRec,List.length_cons,List.length_nil] at hi
    change σ7.mem _ = _
    interval_cases i
    · rw [e7 _ (by omega),e6 _ (by omega),e5 _ (by omega),e4 _ (by omega),e3 _ (by omega),
        e2 _ (by omega),e1 _ (by omega)]; simpa [l2wbkRec] using w0
    · rw [e7 _ (by omega),e6 _ (by omega),e5 _ (by omega),e4 _ (by omega),e3 _ (by omega),
        e2 _ (by omega)]; simpa [l2wbkRec] using w1
    · rw [e7 _ (by omega),e6 _ (by omega),e5 _ (by omega),e4 _ (by omega),e3 _ (by omega)]
      simpa [l2wbkRec] using w2
    · rw [e7 _ (by omega),e6 _ (by omega),e5 _ (by omega),e4 _ (by omega)]
      simpa [l2wbkRec] using w3
    · rw [e7 _ (by omega),e6 _ (by omega),e5 _ (by omega)]; simpa [l2wbkRec] using w4
    · rw [e7 _ (by omega),e6 _ (by omega)]; simpa [l2wbkRec] using w5
    · rw [e7 _ (by omega)]; simpa [l2wbkRec] using w6
    · simpa [l2wbkRec] using w7
  · interval_cases i <;> simp
  · intro z hz
    simp only [Set.mem_insert_iff]
    right; right; right; right; right; right; right; right; exact hz

/-- The time of the body. -/
def l2wbkTime (c : L2wbkCfg) (K : ℕ) : ℕ :=
  l2wbkPreTime c K+(4*c.k*(l2wbkRoundTime c+10)+8)+200

set_option maxHeartbeats 16000000 in
theorem l2wbkBody_iends {base : ℕ} {σ : State} {r : Set ℤ} (c : L2wbkCfg) {s p K : ℕ}
    (hlib : Installed P base (l2wbkLib base))
    (hd : d+1 < lim.depth) (ok : c.Ok lim) (tab : c.TabOk σ.mem r)
    (h1 : σ.loc 1 = c.r) (h2 : σ.loc 2 = c.fr)
    (m3 : σ.mem (c.r+3) = c.lay) (m10 : σ.mem (c.lay+10) = c.stop) (m0 : σ.mem c.stop = c.n)
    (m5 : σ.mem (c.stop+5) = s) (m6 : σ.mem (c.stop+6) = p) (mpt : σ.mem (c.r+5) = c.pt)
    (lr : ∀ i < 7, ((c.r+i : ℕ) : ℤ) ∈ r) (l10 : ((c.lay+10 : ℕ) : ℤ) ∈ r)
    (l0 : (c.stop : ℤ) ∈ r) (l5 : ((c.stop+5 : ℕ) : ℤ) ∈ r) (l6 : ((c.stop+6 : ℕ) : ℤ) ∈ r)
    (hrf : c.r+7 ≤ c.fr) (hlay : c.lay+11 ≤ c.fr) (hstop : c.stop+7 ≤ c.fr)
    (hM : c.M = Nat.clog 4 (s*p)) (hM4 : 4^c.M ≤ 2*c.n) (hK : ∀ j, j < K ↔ 1000*j < 10107*c.M)
    (hKle : K ≤ 11*c.M+1) (hk : c.k = K-c.M) (hb : c.b = Nat.clog 2 (2*c.n))
    (hW : ∀ z, z ≤ 2^20*(c.n+1)^2 → (z : ℤ) ≤ lim.word) :
    IEnds lim P d (l2wbkBody base) σ r (l2wbkTime c K) (fun σ' r' =>
      σ'.loc 0 = c.top ∧ (∀ z < c.fr, σ'.mem z = σ.mem z) ∧ Seg σ'.mem c.top (l2wbkRec c σ.mem) ∧
      (∀ i < 8, ((c.top+i : ℕ) : ℤ) ∈ r') ∧ (∀ τ < 4*c.k, L2wbkHdrOk c σ.mem τ σ'.mem r') ∧
      r ⊆ r') := by
  obtain ⟨-,hb1,hb2,hb3,hb4,hb5,hb6⟩ := l2wbkLib_get hlib
  obtain ⟨hbt,hdg,hP0,hZ,htop,hroom,hsw,hS,hT,hN⟩ := c.lay_facts ok
  have hN1 : 1 ≤ c.N := by have := ok.n1; rw [hN]; exact Nat.mul_pos this this
  unfold l2wbkBody l2wbkTime
  refine IEnds.seq _ (l2wbkPre_iends c hb1 hb2 (by omega) ok h1 h2 m3 m10 m0 m5 m6 mpt
    (lr 3 (by omega)) l10 l0 l5 l6 (lr 5 (by omega)) (by omega) hlay hstop hM hM4 hK hKle hk hb hW)
    ?_ (by omega)
  rintro σP rP ⟨hR,hpow,hpowL,hmemP,hrP⟩
  refine IEnds.seq (Q₁ := fun σ' r' => σ'.loc 17 = ((4*c.k : ℕ) : ℤ) ∧
    L2wbkTauInv c σ.mem r σP (4*c.k) σ' r') (4*c.k*(l2wbkRoundTime c+10)+8) ?_ ?_ (by omega)
  · refine IEnds.forVar (L2wbkTauInv c σ.mem r σP) (4*c.k) (fun _ => l2wbkRoundTime c) ?_ ?_
      (fun σ' r' h hI => ⟨h,hI⟩) ?_ (c.word_le ok (by
        have : 4*c.k ≤ 4*c.k*c.Z := Nat.le_mul_of_pos_right _ (by omega)
        omega)) ?_
    · refine ⟨hR.update (by decide) _,fun y hy => Function.update_of_ne (by omega) _ _,hpow,hpowL,
        fun z hz => hmemP z hz,hrP,fun τ' h => absurd h (Nat.not_lt_zero _)⟩
    · intro j σ' r' hj h17 hI
      exact l2wbkRound_iends ok tab hj hb3 hb4 hb5 hb6 hd h17 hI
    · rintro j σ' r' hj h17 ⟨hR',-⟩
      have := ESR.mulN (r := r') (ESR.const (c.word_le ok (by omega)) : ESR lim σ' r' (k 4) ((4 : ℕ) : ℤ))
        (ESR.var hR'.2.2.2.2.2.2.2.2.1) (c.word_le ok (by
          have : 4*c.k ≤ 4*c.k*c.Z := Nat.le_mul_of_pos_right _ (by omega)
          omega))
      exact ⟨this.1,this.2.1,this.2.2⟩
    · simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Expr.cost]
      have : 4*c.k*(1+1+1+l2wbkRoundTime c+7) = 4*c.k*(l2wbkRoundTime c+10) := by ring
      omega
  rintro σL rL ⟨-,hRL,-,-,-,hmemL,hliveL,hhdr⟩
  refine (l2wbkPost_iends (d := d) c σ.mem ok hRL hmemL (fun i hi => hliveL (lr i hi)) hrf).mono
    (by omega) ?_
  rintro σF rF ⟨f0,f1,f2,f3,f4⟩
  refine ⟨f0,fun z hz => by rw [f1 z (by omega)]; exact hmemL z hz,f2,f3,fun τ hτ => ?_,
    hliveL.trans f4⟩
  have hτZ : (τ+1)*c.Z ≤ 4*c.k*c.Z := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at hτZ
  have hpp : c.perm τ = c.P0+τ*c.Z := rfl
  exact (hhdr τ hτ).transport hN1 (fun i hi => f1 _ (by omega)) (fun z h1 h2 => f1 z (by omega)) f4

end Body

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRootsGlue` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots: the glue `frontierL2WBV_roots_of`

The driver `l2wbrDriver` reads `s, p` from the pass context. It computes `M = clog₄(s·p)` and
`k = ⌈10.107·M⌉-M`, copies the raw table into stage `0` at `e+1`, then runs the `M` Yates stages.
Stage `t` sits at `cur t` with `cur (t+1) = cur t+size t+1`. The free cell before the last stage
becomes the header `rb`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## Resources -/

/-- The word: the stage values `8^M·(p+1)²·16^{M+k}` and the `clog`/`ceil` constants. -/
def l2wbrWord (pars : List ℕ) : ℕ :=
  8^(l2wbrMid pars)*((parP pars+1)^2*16^(l2wbrMid pars+l2wbrOut pars))+4^(l2wbrMid pars)+
    10107*l2wbrMid pars+1000*(l2wbrMid pars+l2wbrOut pars)+21000

/-- The scratch: stage `0` and the later stages (at most half of it), with one free cell each. -/
def l2wbrScratch (pars : List ℕ) : ℕ :=
  2*(12^(l2wbrMid pars+l2wbrOut pars)*(2*l2wbrMid pars+1))+l2wbrMid pars+4

theorem l2wbr_get_le (pars : List ℕ) (i : ℕ) : (pars[i]?.getD 0)+1 ≤ (pars.map (·+1)).prod := by
  induction pars generalizing i with
  | nil => simp
  | cons a ps ih =>
    have hpos : 0 < (ps.map (·+1)).prod := List.prod_pos (by simp)
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.prod_cons]
      exact Nat.le_mul_of_pos_right _ hpos
    | succ i =>
      simp only [List.getElem?_cons_succ, List.map_cons, List.prod_cons]
      have := ih i
      nlinarith

theorem l2wbr_clog_le (m : ℕ) : 4^(Nat.clog 4 m) ≤ 4*m+1 := by
  rcases Nat.lt_or_ge 1 m with h|h
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 4) h
    have hc : 0 < Nat.clog 4 m := Nat.clog_pos (by norm_num) h
    have e : 4^(Nat.clog 4 m) = 4*4^(Nat.clog 4 m).pred := by
      rw [← pow_succ',Nat.pred_eq_sub_one,Nat.sub_add_cancel hc]
    rw [e]
    have := Nat.mul_le_mul_left 4 h1.le
    omega
  · rw [Nat.clog_of_right_le_one h]; simp

theorem l2wbrOut_le (pars : List ℕ) : l2wbrOut pars ≤ 10*l2wbrMid pars := by
  obtain ⟨-,h2,-⟩ := pcCeil_facts (l2wbrMid pars) _ rfl
  unfold l2wbrOut; omega

theorem l2wbr_A_le (pars : List ℕ) : 4^(l2wbrMid pars) ≤ 5*(pars.map (·+1)).prod^2 := by
  have h := l2wbr_clog_le (parS pars*parP pars)
  have hs := l2wbr_get_le pars 2
  have hp := l2wbr_get_le pars 3
  change parS pars+1 ≤ _ at hs
  change parP pars+1 ≤ _ at hp
  have hQ : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (l2wbr_get_le pars 0)
  unfold l2wbrMid
  generalize (pars.map (·+1)).prod = Q at hs hp hQ
  generalize 4^(Nat.clog 4 (parS pars*parP pars)) = A at h
  have : parS pars*parP pars ≤ Q*Q := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem l2wbr_pow_bounds (M k : ℕ) (hk : k ≤ 10*M) :
    8^M ≤ (4^M)^2 ∧ 16^(M+k) ≤ (4^M)^22 ∧ 12^(M+k) ≤ (4^M)^22 ∧ M ≤ 4^M := by
  have e2 : (4^M)^2 = 16^M := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have e22 : (4^M)^22 = 16^(11*M) := by
    rw [← pow_mul,show (16 : ℕ) = 4^2 by norm_num,← pow_mul]; ring_nf
  have h16 : 16^(M+k) ≤ (4^M)^22 := by
    rw [e22]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨?_,h16,le_trans (Nat.pow_le_pow_left (by norm_num) _) h16,
    (Nat.lt_pow_self (by norm_num : 1 < 4)).le⟩
  rw [e2]; exact Nat.pow_le_pow_left (by norm_num) _

theorem l2wbrWord_poly : ∃ s k : ℕ, ∀ pars, l2wbrWord pars ≤ polyBound s k pars := by
  refine ⟨57,50,fun pars => ?_⟩
  have hA := l2wbr_A_le pars
  have hk := l2wbrOut_le pars
  obtain ⟨h8,h16,-,hM⟩ := l2wbr_pow_bounds (l2wbrMid pars) (l2wbrOut pars) hk
  have hp := l2wbr_get_le pars 3
  change parP pars+1 ≤ _ at hp
  have hQ : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (l2wbr_get_le pars 0)
  unfold l2wbrWord polyBound
  generalize (pars.map (·+1)).prod = Q at hA hp hQ ⊢
  generalize 4^(l2wbrMid pars) = A at hA h8 h16 hM ⊢
  have e1 : 8^(l2wbrMid pars)*((parP pars+1)^2*16^(l2wbrMid pars+l2wbrOut pars)) ≤
      A^2*(Q^2*A^22) := Nat.mul_le_mul h8 (Nat.mul_le_mul (Nat.pow_le_pow_left hp 2) h16)
  have e2 : A^2*(Q^2*A^22) ≤ 5^24*Q^50 := by
    calc A^2*(Q^2*A^22) = A^24*Q^2 := by ring
      _ ≤ (5*Q^2)^24*Q^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA 24)
      _ = 5^24*Q^50 := by ring
  have e5 : Q^2 ≤ Q^50 := Nat.pow_le_pow_right hQ (by norm_num)
  have e6 : 1 ≤ Q^50 := Nat.one_le_pow _ _ hQ
  have n1 : (5 : ℕ)^24 = 59604644775390625 := by norm_num
  have n2 : (2 : ℕ)^57 = 144115188075855872 := by norm_num
  rw [n1] at e2
  rw [n2]
  omega

theorem l2wbrScratch_poly : ∃ s k : ℕ, ∀ pars, l2wbrScratch pars ≤ polyBound s k pars := by
  refine ⟨60,46,fun pars => ?_⟩
  have hA := l2wbr_A_le pars
  have hk := l2wbrOut_le pars
  obtain ⟨-,-,h12,hM⟩ := l2wbr_pow_bounds (l2wbrMid pars) (l2wbrOut pars) hk
  have hA1 : 1 ≤ 4^(l2wbrMid pars) := Nat.one_le_pow _ _ (by norm_num)
  have hQ : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (l2wbr_get_le pars 0)
  unfold l2wbrScratch polyBound
  generalize (pars.map (·+1)).prod = Q at hA hQ ⊢
  generalize 4^(l2wbrMid pars) = A at hA h12 hM hA1 ⊢
  have e1 : 12^(l2wbrMid pars+l2wbrOut pars)*(2*l2wbrMid pars+1) ≤ A^22*(3*A) :=
    Nat.mul_le_mul h12 (by omega)
  have e2 : A^22*(3*A) ≤ 3*5^23*Q^46 := by
    calc A^22*(3*A) = 3*A^23 := by ring
      _ ≤ 3*(5*Q^2)^23 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 23)
      _ = 3*5^23*Q^46 := by ring
  have e5 : Q^2 ≤ Q^46 := Nat.pow_le_pow_right hQ (by norm_num)
  have e6 : 1 ≤ Q^46 := Nat.one_le_pow _ _ hQ
  have n1 : (5 : ℕ)^23 = 11920928955078125 := by norm_num
  have n2 : (2 : ℕ)^60 = 1152921504606846976 := by norm_num
  rw [n1] at e2
  rw [n2]
  omega

/-! ## Power loops -/

section Rules

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `for i < hi : a := a·c` from `a = 1`, on an arbitrary state. -/
theorem l2wbr_pow_iends {σ : State} {r : Set ℤ} {i a c t : ℕ} {hi : Expr} (hia : i ≠ a)
    (hc : 1 ≤ c) (ha : σ.loc a = 1)
    (hhi : ∀ σ' : State, σ'.mem = σ.mem → (∀ y, y ≠ a → y ≠ i → σ'.loc y = σ.loc y) →
      hi.Safe lim σ' ∧ hi.val σ' = t ∧ OracleNativeExpressionReads σ' r hi)
    (hw : ((c^t : ℕ) : ℤ) ≤ lim.word) (htw : (t : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for i hi (.set a (v a *' k c))) σ r (t*(hi.cost+11)+hi.cost+5) fun σ' r' =>
      σ'.loc a = ((c^t : ℕ) : ℤ) ∧ σ'.loc i = t ∧ (∀ y, y ≠ a → y ≠ i → σ'.loc y = σ.loc y) ∧
        σ'.mem = σ.mem ∧ r' = r := by
  have hpow : ∀ u ≤ t, ((c^u : ℕ) : ℤ) ≤ lim.word := fun u hu =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right hc hu) hw
  refine IEnds.for (fun u σ' r' => σ'.loc a = ((c^u : ℕ) : ℤ) ∧
      (∀ y, y ≠ a → y ≠ i → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) t 4
    ⟨by dsimp only; rw [Function.update_of_ne hia.symm,ha]; simp,fun y h1 h2 => by simp [h2],rfl,rfl⟩ ?_ ?_ ?_ htw
    (le_of_eq (by ring))
  · rintro u σ' r' hu hloc ⟨a7,aloc,amem,rfl⟩
    refine IEnds.set ⟨trivial,?_,?_⟩ ⟨trivial,trivial⟩ (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
      ⟨?_,?_,?_,?_,rfl⟩
    · have := hpow 1 (by omega); simpa using this
    · simp only [Expr.val,Op.eval,a7]
      rw [abs_of_nonneg (by positivity)]
      have := hpow (u+1) hu
      push_cast at this ⊢; rw [pow_succ] at this; exact this
    · simp [Function.update_apply,hia,hloc]
    · dsimp only; rw [Function.update_of_ne hia.symm]; simp [Expr.val,Op.eval,a7,pow_succ]
    · intro y h1 h2
      simp [Function.update_apply,h1,h2,aloc y h1 h2]
    · simp [amem]
  · rintro σ' r' hloc ⟨a7,aloc,amem,rfl⟩
    exact ⟨a7,hloc,aloc,amem,rfl⟩
  · rintro u σ' r' hu hloc ⟨a7,aloc,amem,rfl⟩
    exact hhi σ' amem aloc

theorem ESR.l2wbrTo {σ : State} {r : Set ℤ} {e : Expr} {z z' : ℤ} (h : ESR lim σ r e z)
    (hz : z = z') : ESR lim σ r e z' := hz ▸ h

/-- `x := e` as the last statement, on an arbitrary state. -/
theorem IEnds.l2wbrSetJ {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop}
    {z : ℤ} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem → Q σ' r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.set he.1 he.2.2 hT (h _ (by simp [he.2.1]) (fun y hy => by simp [Function.update_apply,hy]) rfl)

end Rules

/-! ## The stage layout -/

/-- Where stage `t` starts: one free cell before each stage. -/
def l2wbrCur (e K M D : ℕ) : ℕ → ℕ
  | 0 => e+1
  | t+1 => l2wbrCur e K M D t+l2wbrSize K M D t+1

theorem l2wbrCur_eq (e K M D t : ℕ) :
    l2wbrCur e K M D t = e+1+(∑ s ∈ Finset.range t, l2wbrSize K M D s)+t := by
  induction t with
  | zero => simp [l2wbrCur]
  | succ t ih => simp only [l2wbrCur,ih,Finset.sum_range_succ]; omega

theorem l2wbrCur_top (e K M D t : ℕ) (ht : t ≤ M) :
    l2wbrCur e K M D t+l2wbrSize K M D t ≤
      e+1+l2wbrSize K M D 0+(∑ s ∈ Finset.range M, l2wbrSize K M D (s+1))+t := by
  rw [l2wbrCur_eq]
  have h1 : (∑ s ∈ Finset.range t, l2wbrSize K M D s)+l2wbrSize K M D t =
      (∑ s ∈ Finset.range t, l2wbrSize K M D (s+1))+l2wbrSize K M D 0 := by
    rw [← Finset.sum_range_succ,Finset.sum_range_succ']
  have h2 : (∑ s ∈ Finset.range t, l2wbrSize K M D (s+1)) ≤
      ∑ s ∈ Finset.range M, l2wbrSize K M D (s+1) :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr ht)
  omega

theorem l2wbrCur_bot (e K M D t : ℕ) :
    e+1+l2wbrSize K M D 0 ≤ l2wbrCur e K M D t+l2wbrSize K M D t := by
  rcases t with _|t
  · simp [l2wbrCur]
  · rw [l2wbrCur_eq]
    have : l2wbrSize K M D 0 ≤ ∑ s ∈ Finset.range (t+1), l2wbrSize K M D s :=
      Finset.single_le_sum (f := fun s => l2wbrSize K M D s) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    omega

theorem l2wbr_size_split (K M D t : ℕ) (ht : t < M) :
    12*(K*12^(M-t-1))*4^t*D = l2wbrSize K M D t ∧
      K*12^(M-t-1)*4^(t+1)*D = l2wbrSize K M D (t+1) ∧
      K*12^(M-t)*2^t*2^t*D = l2wbrSize K M D t := by
  have e1 : 12^(M-t) = 12*12^(M-t-1) := by rw [← pow_succ']; congr 1; omega
  have e2 : M-(t+1) = M-t-1 := by omega
  have e3 : (4 : ℕ)^t = 2^t*2^t := by rw [← mul_pow]; norm_num
  unfold l2wbrSize
  refine ⟨by rw [e1]; ring,by rw [e2],by rw [e3]; ring⟩

theorem l2wbr_sum_lin (n a c : ℕ) (f : ℕ → ℕ) :
    ∑ t ∈ Finset.range n, (a+c*(f t+1)) = n*(a+c)+c*∑ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]; ring

/-! ## The stage loop -/

/-- The time of round `t` (`sz` is the size of stage `t+1`). -/
def l2wbrRoundT (Cs M sz : ℕ) : ℕ := 20*M+200+Cs*(sz+1)

/-- The time of the stage loop. -/
def l2wbrLoopT (Cs K M D : ℕ) : ℕ :=
  M*(20*M+210+Cs)+Cs*(∑ s ∈ Finset.range M, l2wbrSize K M D (s+1))+10

/-- The invariant of the stage loop after `t` rounds. -/
def L2WBRLoopInv (σ0 : State) (r0 : Set ℤ) (right : Bool) (rawN : ℕ → ℤ) (e K M D t : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  (∀ y < 13, σ.loc y = σ0.loc y) ∧ σ.loc 14 = ((l2wbrCur e K M D t : ℕ) : ℤ) ∧
    σ.loc 15 = ((K*12^(M-t) : ℕ) : ℤ) ∧ σ.loc 16 = ((2^t : ℕ) : ℤ) ∧ r0 ⊆ r ∧
    (∀ z, (z < e+1 ∨ l2wbrCur e K M D t+l2wbrSize K M D t ≤ z) → σ.mem z = σ0.mem z) ∧
    (∀ j < l2wbrSize K M D t, σ.mem (l2wbrCur e K M D t+j) = l2wbrV right rawN D t j) ∧
    oracleLightDenseSpan r ((l2wbrCur e K M D t : ℕ) : ℤ) (l2wbrSize K M D t)

section Loop

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 32000000 in
theorem l2wbr_loop_iends (Cs : L2WBRStage) {pS : ℕ} (hIS : Installed P pS (Cs.lib pS))
    {σ : State} {r : Set ℤ} (right : Bool) (rawN : ℕ → ℤ) (e K M D : ℕ)
    (hd : d+1+Cs.depth ≤ lim.depth) (hK : 1 ≤ K) (hD : 1 ≤ D)
    (hsp : e+1+l2wbrSize K M D 0+(∑ s ∈ Finset.range M, l2wbrSize K M D (s+1))+M+1 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h64 : 64 ≤ lim.word)
    (hV : ∀ t < M, ∀ i < l2wbrSize K M D t, 8*|l2wbrV right rawN D t i| ≤ lim.word)
    (l5 : σ.loc 5 = M) (l7 : σ.loc 7 = D) (l8 : σ.loc 8 = K) (l11 : σ.loc 11 = if right then 1 else 0)
    (l14 : σ.loc 14 = ((e+1 : ℕ) : ℤ)) (l15 : σ.loc 15 = ((K*12^M : ℕ) : ℤ)) (l16 : σ.loc 16 = 1)
    (m0 : ∀ j < l2wbrSize K M D 0, σ.mem (e+1+j) = l2wbrV right rawN D 0 j)
    (s0 : oracleLightDenseSpan r ((e+1 : ℕ) : ℤ) (l2wbrSize K M D 0)) :
    IEnds lim P d (Stmt.for 17 (v 5)
      (.set 18 (k 1) ;; Stmt.for 19 (v 5 -' v 17 -' k 1) (.set 18 (v 18 *' k 12)) ;;
       .set 18 (v 8 *' v 18) ;;
       .set 20 (v 14 +' v 15 *' v 16 *' v 16 *' v 7 +' k 1) ;;
       .call (pS+Cs.entry) [v 14, v 20, v 18, v 16, v 7, v 11] 13 ;;
       .set 14 (v 20) ;; .set 15 (v 18) ;; .set 16 (v 16 +' v 16))) σ r (l2wbrLoopT Cs.C K M D)
      (L2WBRLoopInv σ r right rawN e K M D M) := by
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hTop : ∀ t ≤ M, l2wbrCur e K M D t+l2wbrSize K M D t+1 ≤ lim.space := fun t ht => by
    have := l2wbrCur_top e K M D t ht; omega
  refine IEnds.forVar (L2WBRLoopInv σ r right rawN e K M D) M
    (fun t => l2wbrRoundT Cs.C M (l2wbrSize K M D (t+1))) ?_ ?_ (fun σ' r' _ h => h) ?_
    (hW _ (by omega)) ?_
  · -- start
    refine ⟨fun y hy => by simp [Function.update_apply,show y ≠ 17 by omega],?_,?_,?_,le_rfl,
      fun z _ => rfl,?_,?_⟩
    · simp [Function.update_apply,l14,l2wbrCur]
    · simp [Function.update_apply,l15]
    · simp [Function.update_apply,l16]
    · intro j hj; simpa [l2wbrCur] using m0 j hj
    · simpa [l2wbrCur] using s0
  · -- a round
    rintro t τ r' ht h17 ⟨i1,i14,i15,i16,ir,ifr,idat,ispan⟩
    have t5 : τ.loc 5 = ((M : ℕ) : ℤ) := (i1 5 (by omega)).trans l5
    have t7 : τ.loc 7 = ((D : ℕ) : ℤ) := (i1 7 (by omega)).trans l7
    have t8 : τ.loc 8 = ((K : ℕ) : ℤ) := (i1 8 (by omega)).trans l8
    have t11 : τ.loc 11 = if right then 1 else 0 := (i1 11 (by omega)).trans l11
    obtain ⟨z1,z2,z3⟩ := l2wbr_size_split K M D t ht
    have hT1 := hTop t ht.le
    have hT2 := hTop (t+1) ht
    have hcur1 : l2wbrCur e K M D (t+1) = l2wbrCur e K M D t+l2wbrSize K M D t+1 := rfl
    have hcur0 : e+1 ≤ l2wbrCur e K M D t := by rw [l2wbrCur_eq]; omega
    have hpos4 : 1 ≤ 4^(t+1) := Nat.one_le_pow _ _ (by norm_num)
    have hpos2 : 1 ≤ 2^t := Nat.one_le_pow _ _ (by norm_num)
    have hH' : K*12^(M-t-1) ≤ l2wbrSize K M D (t+1) := by
      rw [← z2]
      calc K*12^(M-t-1) ≤ K*12^(M-t-1)*4^(t+1) := Nat.le_mul_of_pos_right _ hpos4
        _ ≤ K*12^(M-t-1)*4^(t+1)*D := Nat.le_mul_of_pos_right _ hD
    have h12 : 12^(M-t-1) ≤ K*12^(M-t-1) := Nat.le_mul_of_pos_left _ hK
    have hP1 : K*12^(M-t)*2^t ≤ K*12^(M-t)*2^t*2^t := Nat.le_mul_of_pos_right _ hpos2
    have hP2 : K*12^(M-t)*2^t*2^t ≤ l2wbrSize K M D t := by
      rw [← z3]; exact Nat.le_mul_of_pos_right _ hD
    have hP0 : K*12^(M-t) ≤ K*12^(M-t)*2^t := Nat.le_mul_of_pos_right _ hpos2
    have hDs : D ≤ l2wbrSize K M D t := by
      rw [← z3]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega)
        (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num)))
    have hts : 2^t ≤ l2wbrSize K M D t := by
      rw [← z3]
      calc 2^t ≤ K*12^(M-t)*2^t := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.pow_pos (by norm_num)))
        _ ≤ _ := hP1.trans (Nat.le_mul_of_pos_right _ hD)
    have hts1 : 2^t+2^t ≤ l2wbrSize K M D (t+1) := by
      rw [← z2]
      calc 2^t+2^t = 2^(t+1) := by rw [pow_succ]; ring
        _ ≤ 4^(t+1) := Nat.pow_le_pow_left (by norm_num) _
        _ ≤ K*12^(M-t-1)*4^(t+1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.pow_pos (by norm_num)))
        _ ≤ _ := Nat.le_mul_of_pos_right _ hD
    unfold l2wbrRoundT
    -- `18 := 1`
    refine IEnds.setG (x := 18) (ESR.const (n := 1) (hW 1 (by omega))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
      fun τ1 a1 o1 n1 => ?_
    -- `18 := 12^(M-t-1)`
    have hpw := l2wbr_pow_iends (lim := lim) (P := P) (d := d) (σ := τ1) (r := r') (i := 19) (a := 18)
      (c := 12) (t := M-t-1) (hi := v 5 -' v 17 -' k 1) (by norm_num) (by norm_num)
      (by rw [a1]; simp) (fun τ' hm ho => by
        have e5 : τ'.loc 5 = ((M : ℕ) : ℤ) := (ho 5 (by omega) (by omega)).trans ((o1 5 (by omega)).trans t5)
        have e17 : τ'.loc 17 = ((t : ℕ) : ℤ) :=
          (ho 17 (by omega) (by omega)).trans ((o1 17 (by omega)).trans h17)
        have := ESR.subN (ESR.subN (ESR.var (lim := lim) (r := r') e5) (ESR.var e17) ht.le
          (hW M (by omega))) (ESR.const (n := 1) (hW 1 (by omega))) (by omega) (hW _ (by omega))
        exact ⟨this.1,this.2.1,this.2.2⟩)
      (hW _ (by omega)) (hW _ (by omega))
    refine IEnds.seq _ hpw ?_ (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    rintro τ2 r2 ⟨b18,b19,bo,bm,hr2⟩
    subst r2
    -- `18 := K·12^(M-t-1)`
    have e8 : τ2.loc 8 = ((K : ℕ) : ℤ) := (bo 8 (by omega) (by omega)).trans ((o1 8 (by omega)).trans t8)
    refine IEnds.setG (x := 18) (ESR.mulN (ESR.var e8) (ESR.var b18) (hW _ (by omega)))
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun τ3 a3 o3 n3 => ?_
    -- `20 := cur+size+1`
    have e14 : τ3.loc 14 = ((l2wbrCur e K M D t : ℕ) : ℤ) :=
      (o3 14 (by omega)).trans ((bo 14 (by omega) (by omega)).trans ((o1 14 (by omega)).trans i14))
    have e15 : τ3.loc 15 = ((K*12^(M-t) : ℕ) : ℤ) :=
      (o3 15 (by omega)).trans ((bo 15 (by omega) (by omega)).trans ((o1 15 (by omega)).trans i15))
    have e16 : τ3.loc 16 = ((2^t : ℕ) : ℤ) :=
      (o3 16 (by omega)).trans ((bo 16 (by omega) (by omega)).trans ((o1 16 (by omega)).trans i16))
    have e7 : τ3.loc 7 = ((D : ℕ) : ℤ) :=
      (o3 7 (by omega)).trans ((bo 7 (by omega) (by omega)).trans ((o1 7 (by omega)).trans t7))
    have hnext0 : ESR lim τ3 r' (v 14 +' v 15 *' v 16 *' v 16 *' v 7 +' k 1)
        ((l2wbrCur e K M D t+K*12^(M-t)*2^t*2^t*D+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.addN (ESR.var e14) (ESR.mulN (ESR.mulN (ESR.mulN (ESR.var e15) (ESR.var e16)
        (hW _ (by omega))) (ESR.var e16) (hW _ (by omega))) (ESR.var e7) (hW _ (by omega)))
        (hW _ (by omega))) (ESR.const (n := 1) (hW 1 (by omega))) (hW _ (by omega))
    have hnext : ESR lim τ3 r' (v 14 +' v 15 *' v 16 *' v 16 *' v 7 +' k 1)
        ((l2wbrCur e K M D (t+1) : ℕ) : ℤ) := hnext0.l2wbrTo (by rw [z3,hcur1])
    refine IEnds.setG (x := 20) hnext (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun τ4 a4 o4 n4 => ?_
    -- the stage
    have hm4 : τ4.mem = τ.mem := by rw [n4,n3,bm,n1]
    have hst := Cs.spec pS P hIS lim (d+1) τ4.mem r' right t (K*12^(M-t-1)) D
      (l2wbrCur e K M D t) (l2wbrCur e K M D (t+1)) (l2wbrV right rawN D t)
      (fun j hj => by rw [z1] at hj; rw [hm4]; exact idat j hj)
      (by
        have : (12 : ℤ)*((K*12^(M-t-1) : ℕ) : ℤ)*4^t*((D : ℕ) : ℤ) = ((l2wbrSize K M D t : ℕ) : ℤ) := by
          rw [← z1]; push_cast; ring
        rw [this]; exact ispan)
      (fun j hj => by rw [z1] at hj; exact hV t ht j hj)
      (by rw [z1,hcur1]; omega) (by rw [z2]; omega) hD (by omega) hsw h64
    rw [z2] at hst
    refine IEnds.callG (x := 13) hst
      (.cons (ESR.var ((o4 14 (by omega)).trans e14)) (.cons (ESR.var a4)
        (.cons (ESR.var ((o4 18 (by omega)).trans a3)) (.cons (ESR.var ((o4 16 (by omega)).trans e16))
        (.cons (ESR.var ((o4 7 (by omega)).trans e7)) (.cons (ESR.var ((o4 11 (by omega)).trans
          ((o3 11 (by omega)).trans ((bo 11 (by omega) (by omega)).trans ((o1 11 (by omega)).trans t11)))))
        .nil))))))
      (by omega) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
      fun ret μ' r'' ⟨hL,hF,hS,hDat⟩ τ5 a5 o5 n5 => ?_
    -- `14 := next ; 15 := H' ; 16 := 2P`
    refine IEnds.setG (x := 14) (ESR.var ((o5 20 (by omega)).trans a4))
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun τ6 a6 o6 n6 => ?_
    refine IEnds.setG (x := 15) (ESR.var ((o6 18 (by omega)).trans ((o5 18 (by omega)).trans
      ((o4 18 (by omega)).trans a3)))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun τ7 a7 o7 n7 => ?_
    have f16 : τ7.loc 16 = ((2^t : ℕ) : ℤ) :=
      (o7 16 (by omega)).trans ((o6 16 (by omega)).trans ((o5 16 (by omega)).trans ((o4 16 (by omega)).trans e16)))
    refine IEnds.l2wbrSetJ (x := 16) (ESR.addN (ESR.var f16) (ESR.var f16) (hW _ (by omega)))
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun τ8 a8 o8 n8 => ?_
    have hloc8 : ∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → y ≠ 18 → y ≠ 19 → y ≠ 20 →
        τ8.loc y = τ.loc y := fun y y13 y14 y15 y16 y18 y19 y20 => by
      rw [o8 y y16,o7 y y15,o6 y y14,o5 y y13,o4 y y20,o3 y y18,bo y y18 y19,o1 y y18]
    have hmem8 : τ8.mem = μ' := by rw [n8,n7,n6,n5]
    refine ⟨by rw [hloc8 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h17,
      fun y hy => ?_,?_,?_,?_,ir.trans hL,fun z hz => ?_,fun j hj => ?_,?_⟩
    · simp only [Function.update_apply,show y ≠ 17 by omega,ite_false]
      rw [hloc8 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact i1 y hy
    · simp only [Function.update_apply,show (14 : ℕ) ≠ 17 by omega,ite_false]
      rw [o8 14 (by omega),o7 14 (by omega),a6]
    · simp only [Function.update_apply,show (15 : ℕ) ≠ 17 by omega,ite_false]
      rw [o8 15 (by omega),a7,show M-(t+1) = M-t-1 by omega]
    · simp only [Function.update_apply,show (16 : ℕ) ≠ 17 by omega,ite_false]
      rw [a8,pow_succ]; push_cast; ring
    · show τ8.mem z = σ.mem z
      rw [hmem8]
      rcases hz with hz|hz
      · rw [hF z (Or.inl (by omega)),hm4]; exact ifr z (Or.inl hz)
      · rw [hF z (Or.inr (by omega)),hm4]; exact ifr z (Or.inr (by omega))
    · show τ8.mem _ = _
      rw [hmem8]; exact hDat j hj
    · have : ((K*12^(M-t-1) : ℕ) : ℤ)*4^(t+1)*((D : ℕ) : ℤ) = ((l2wbrSize K M D (t+1) : ℕ) : ℤ) := by
        rw [← z2]; push_cast; ring
      rw [← this]; exact hS
  · -- the bound
    rintro t τ r' ht h17 ⟨i1,-⟩
    have := ESR.var (lim := lim) (r := r') ((i1 5 (by omega)).trans l5)
    exact ⟨this.1,this.2.1,this.2.2⟩
  · -- the time
    have e1 : ∑ t ∈ Finset.range M, ((v 5).cost+l2wbrRoundT Cs.C M (l2wbrSize K M D (t+1))+7) =
        ∑ t ∈ Finset.range M, ((208+20*M)+Cs.C*(l2wbrSize K M D (t+1)+1)) :=
      Finset.sum_congr rfl fun t _ => by simp only [Expr.cost,l2wbrRoundT]; ring
    rw [e1,l2wbr_sum_lin]
    simp only [Expr.cost,l2wbrLoopT]
    have : M*(208+20*M+Cs.C) ≤ M*(20*M+210+Cs.C) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- `11 := (w = 1)`. -/
theorem l2wbr_side_iends {σ : State} {r : Set ℤ} {w : ℤ} (hw2 : σ.loc 2 = w) (h1 : (1 : ℤ) ≤ lim.word) :
    IEnds lim P d (.ite (v 2 =' k 1) (.set 11 (k 1)) (.set 11 (k 0))) σ r 6
      (fun σ' r' => σ'.loc 11 = (if decide (w = 1) = true then 1 else 0) ∧
        (∀ y, y ≠ 11 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) := by
  have e1 : ESR lim σ r (k 1) ((1 : ℕ) : ℤ) := ESR.const (by simpa using h1)
  have e0 : ESR lim σ r (k 0) ((0 : ℕ) : ℤ) := ESR.const (by simp; omega)
  have ew : ESR lim σ r (v 2) w := ESR.var hw2
  refine IEnds.ite ⟨ew.1,e1.1⟩ ⟨ew.2.2,e1.2.2⟩ (fun h => ?_) (fun h => ?_) (by simp [Cond.cost,Expr.cost])
  · have hw : w = 1 := by
      have : Cond.Holds σ (v 2 =' k 1) ↔ w = 1 := by
        simp only [Cond.Holds,ew.2.1,e1.2.1]; simp
      exact this.mp h
    refine IEnds.set e1.1 e1.2.2 (by simp [Cond.cost,Expr.cost]) ⟨by simp [Expr.val,hw],
      fun y hy => by simp [Function.update_apply,hy],rfl,rfl⟩
  · have hw : w ≠ 1 := by
      have : Cond.Holds σ (v 2 =' k 1) ↔ w = 1 := by
        simp only [Cond.Holds,ew.2.1,e1.2.1]; simp
      exact fun h' => h (this.mpr h')
    refine IEnds.set e0.1 e0.2.2 (by simp [Cond.cost,Expr.cost]) ⟨by simp [Expr.val,hw],
      fun y hy => by simp [Function.update_apply,hy],rfl,rfl⟩

end Loop

/-! ## Index bounds -/

theorem l2wbr_digits_lt (k : ℕ) (f : Fin k → ℕ) (hf : ∀ j, f j < 12) :
    ∑ j : Fin k, f j*12^j.val < 12^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih (fun j => f j.castSucc) (fun j => hf _)
    simp only [Fin.val_castSucc,Fin.val_last] at this ⊢
    have h := Nat.mul_le_mul_right (12^k) (show f (Fin.last k) ≤ 11 by have := hf (Fin.last k); omega)
    rw [pow_succ]
    omega

theorem l2wbr_outerIdx_lt {k : ℕ} (o : LowRunOuterLetters k) : l2wbvOuterIdx o < 12^k := by
  unfold l2wbvOuterIdx
  refine l2wbr_digits_lt k (fun j => 3*(o (.inl j)).val+(o (.inr j)).val) fun j => ?_
  have h1 : (o (.inl j)).val < 4 := (o (.inl j)).isLt
  have h2 : (o (.inr j)).val < 3 := (o (.inr j)).isLt
  omega

theorem l2wbr_geom (n : ℕ) : (∑ j ∈ Finset.range n, 2^j)+1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,pow_succ]; omega

theorem l2wbr_chMask_lt {M : ℕ} (ch : Finset (LowRunSite M)) : l2wbvChMask ch < 4^M := by
  unfold l2wbvChMask
  have h1 : ∑ i ∈ ch, 2^l2wbvSiteBit i ≤ ∑ i : LowRunSite M, 2^l2wbvSiteBit i :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 : ∑ i : LowRunSite M, 2^l2wbvSiteBit i =
      (∑ j ∈ Finset.range M, 2^j)+2^M*∑ j ∈ Finset.range M, 2^j := by
    rw [Fintype.sum_sum_type]
    simp only [l2wbvSiteBit,Sum.elim_inl,Sum.elim_inr,pow_add,Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun j => 2^j),Fin.sum_univ_eq_sum_range (fun j => 2^M*2^j)]
  have h3 := l2wbr_geom M
  have h4 : (4 : ℕ)^M = 2^M*2^M := by rw [← mul_pow]; norm_num
  rw [h4]
  generalize ∑ j ∈ Finset.range M, 2^j = S at h2 h3
  rw [← h3] at h4 ⊢
  nlinarith

/-! ## The glue -/

/-- The roots library: driver, `clog₄`, `ceil`, copy, stage. -/
def l2wbrLib (Cc : L2WBRCopy) (Cs : L2WBRStage) (base : ℕ) : Program :=
  [l2wbrDriver (base+1) (base+2) (base+3+Cc.entry) (base+3+(Cc.lib (base+3)).length+Cs.entry),
    pcClog4Body,pcCeilBody] ++ Cc.lib (base+3) ++ Cs.lib (base+3+(Cc.lib (base+3)).length)

theorem l2wbrLib_installed (Cc : L2WBRCopy) (Cs : L2WBRStage) {P : Program} {base : ℕ}
    (h : Installed P base (l2wbrLib Cc Cs base)) :
    P[base+0]? = some (l2wbrDriver (base+1) (base+2) (base+3+Cc.entry)
      (base+3+(Cc.lib (base+3)).length+Cs.entry)) ∧
    P[base+1]? = some pcClog4Body ∧ P[base+2]? = some pcCeilBody ∧
    Installed P (base+3) (Cc.lib (base+3)) ∧
    Installed P (base+3+(Cc.lib (base+3)).length) (Cs.lib (base+3+(Cc.lib (base+3)).length)) := by
  refine ⟨by rw [h 0 (by simp [l2wbrLib])]; simp [l2wbrLib],
    by rw [h 1 (by simp [l2wbrLib])]; simp [l2wbrLib],
    by rw [h 2 (by simp [l2wbrLib])]; simp [l2wbrLib],?_,?_⟩
  · intro i hi
    have := h (3+i) (by simp [l2wbrLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,l2wbrLib,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_cons,List.length_nil]
    rw [show 3+i-(0+1+1+1) = i by omega,List.getElem?_append_left hi]
  · intro i hi
    have := h (3+(Cc.lib (base+3)).length+i) (by simp [l2wbrLib] at hi ⊢; omega)
    rw [show base+(3+(Cc.lib (base+3)).length+i) = base+3+(Cc.lib (base+3)).length+i by omega] at this
    rw [this,l2wbrLib,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_cons,List.length_nil]
    congr 1
    omega

set_option maxHeartbeats 64000000 in
/-- (glue) The roots procedure from copy and stage. -/
theorem frontierL2WBV_roots_of_done : type_of% @frontierL2WBV_roots_of := by
  intro ps hC hS
  obtain ⟨Cc⟩ := hC
  obtain ⟨Cs⟩ := hS
  refine ⟨{
    lib := l2wbrLib Cc Cs
    entry := 0
    C := 3000+2*Cc.C+2*Cs.C
    depth := Cc.depth+Cs.depth+1
    scratch := l2wbrScratch
    scratch_poly := l2wbrScratch_poly
    word := l2wbrWord
    word_poly := l2wbrWord_poly
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp source plan gh mem live tb e w hLaid hlay htbe hspan hrawB hDep hSp
    hsw hWd
  obtain ⟨hb0,hb1,hb2,hIC,hIS⟩ := l2wbrLib_installed Cc Cs hInst
  have hDep' : d+(Cc.depth+Cs.depth+1) ≤ lim.depth := hDep
  have hd : d < lim.depth := by omega
  have hSp' : e+(2*(12^(mid x hp+outer x hp)*(2*mid x hp+1))+mid x hp+4) ≤ lim.space := hSp
  have hWd' : ((8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp))+4^(mid x hp)+10107*mid x hp+
      1000*(mid x hp+outer x hp)+21000 : ℕ) : ℤ) ≤ lim.word := hWd
  have hWw : (l2wbrWord (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := hWd
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have h21 : ((21000 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_left 21000 _) hWd'
  have hWc : ∀ z ≤ 21000, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) h21
  have hpcW : pcW x hp = mid x hp+outer x hp := rfl
  have hRL : l2wbvRootLine x hp = 12^(mid x hp+outer x hp)*(2*(mid x hp+outer x hp)+1) := rfl
  have hN : 12^(outer x hp)*12^(mid x hp) = 12^(mid x hp+outer x hp) := by rw [pow_add,mul_comm]
  have hk10 : outer x hp ≤ 10*mid x hp := l2wbrOut_le (foldedScratchOracleTask.pars x)
  -- the context
  obtain ⟨hIn,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,-⟩ := hLaid
  have cx : ∀ i (hi : i < 14), mem (gh.stop+i) = (passContext x hp gh.fr₀ gh.stop)[i]'(by
      simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi) := fun i hi => hCtx i _
  have c5 : mem (gh.stop+5) = (x.s : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 5 (by norm_num)
  have c6 : mem (gh.stop+6) = (x.p : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 6 (by norm_num)
  have lc : ∀ i < 14, ((gh.stop+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCtxL i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have l10 : ((gh.lay+10 : ℕ) : ℤ) ∈ live := by
    have := hLayL 10 (by norm_num) (by norm_num); push_cast; exact this
  -- sizes
  have hND : 12^(outer x hp)*12^(mid x hp)*(2*mid x hp+1) ≤ l2wbvRootLine x hp := by
    rw [hN,hRL]; exact Nat.mul_le_mul_left _ (by omega)
  have hM12 : mid x hp ≤ 12^(mid x hp+outer x hp) :=
    le_trans (Nat.lt_pow_self (by norm_num : 1 < 12)).le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hMM : mid x hp*mid x hp ≤ l2wbvRootLine x hp := by
    rw [hRL]; exact Nat.mul_le_mul hM12 (by omega)
  have hR1 : 1 ≤ l2wbvRootLine x hp := l2wbvRootLine_pos x hp
  have hMR : mid x hp ≤ l2wbvRootLine x hp := by
    rw [hRL]; exact le_trans hM12 (Nat.le_mul_of_pos_right _ (by omega))
  have hsz0 : l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) 0 =
      12^(outer x hp)*12^(mid x hp)*(2*mid x hp+1) := by simp [l2wbrSize]
  have hsizes := l2wbr_sizes (12^(outer x hp)) (mid x hp) (2*mid x hp+1)
  rw [hsz0] at hsizes
  have hNpos : 1 ≤ 12^(outer x hp)*12^(mid x hp) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hNle : 12^(outer x hp)*12^(mid x hp) ≤ 12^(outer x hp)*12^(mid x hp)*(2*mid x hp+1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hDle : 2*mid x hp+1 ≤ 12^(outer x hp)*12^(mid x hp)*(2*mid x hp+1) :=
    Nat.le_mul_of_pos_left _ hNpos
  have hKle : 12^(outer x hp) ≤ 12^(outer x hp)*12^(mid x hp) :=
    Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by norm_num))
  have hPle : 12^(mid x hp) ≤ 12^(outer x hp)*12^(mid x hp) :=
    Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by norm_num))
  have hstop : gh.stop+14 ≤ gh.lay := hStopLay
  have h4M : 4^(mid x hp) ≤ l2wbrWord (foldedScratchOracleTask.pars x) := by
    show _ ≤ 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp))+4^(mid x hp)+10107*mid x hp+
      1000*(mid x hp+outer x hp)+21000
    omega
  -- the time
  have hTot : 300+12*mid x hp+10*pcW x hp+12*outer x hp+12*mid x hp+
      Cc.C*(12^(outer x hp)*12^(mid x hp)*(2*mid x hp+1)+1)+
      l2wbrLoopT Cs.C (12^(outer x hp)) (mid x hp) (2*mid x hp+1) ≤
      (3000+2*Cc.C+2*Cs.C)*l2wbvRootLine x hp := by
    unfold l2wbrLoopT
    have e1 : (3000+2*Cc.C+2*Cs.C)*l2wbvRootLine x hp = 3000*l2wbvRootLine x hp+
        Cc.C*(2*l2wbvRootLine x hp)+Cs.C*(2*l2wbvRootLine x hp) := by ring
    have e2 : mid x hp*(20*mid x hp+210+Cs.C)+Cs.C*(∑ s ∈ Finset.range (mid x hp),
        l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (s+1)) =
        20*(mid x hp*mid x hp)+210*mid x hp+Cs.C*(mid x hp+∑ s ∈ Finset.range (mid x hp),
        l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (s+1)) := by ring
    have f1 : Cc.C*(12^(outer x hp)*12^(mid x hp)*(2*mid x hp+1)+1) ≤ Cc.C*(2*l2wbvRootLine x hp) :=
      Nat.mul_le_mul_left _ (by omega)
    have f2 : Cs.C*(mid x hp+∑ s ∈ Finset.range (mid x hp),
        l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (s+1)) ≤ Cs.C*(2*l2wbvRootLine x hp) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [e1,e2]
    omega
  have hWn : 1000*(mid x hp+outer x hp)+10107*mid x hp+21000 ≤ 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+
      outer x hp))+4^(mid x hp)+10107*mid x hp+1000*(mid x hp+outer x hp)+21000 := by
    linarith [Nat.zero_le (8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp))), Nat.zero_le (4^(mid x hp))]
  have hWb : ∀ z ≤ 1000*(mid x hp+outer x hp)+10107*mid x hp+21000, (z : ℤ) ≤ lim.word :=
    fun z hz => le_trans (by exact_mod_cast hz.trans hWn) hWd'
  have hclogM : Nat.clog 4 (x.s*x.p) = mid x hp := rfl
  have hsc : 2*(12^(outer x hp)*12^(mid x hp)*(2*mid x hp+1)) ≤
      2*(12^(mid x hp+outer x hp)*(2*mid x hp+1)) := by rw [hN]
  have he1 : e+1+12^(outer x hp)*12^(mid x hp)*(2*mid x hp+1) ≤ lim.space := by omega
  have hlaye : gh.lay+11 ≤ e := by
    have : 1 ≤ 12^(mid x hp+outer x hp) := Nat.one_le_pow _ _ (by norm_num)
    omega
  refine IMeets.of_body hb0 ?_
  unfold l2wbrDriver
  have f0 : (⟨frame [(gh.lay : ℤ),(tb : ℤ),w,(e : ℤ)],mem⟩ : State).loc 0 = ((gh.lay : ℕ) : ℤ) := by
    simp [frame]
  have f1 : (⟨frame [(gh.lay : ℤ),(tb : ℤ),w,(e : ℤ)],mem⟩ : State).loc 1 = ((tb : ℕ) : ℤ) := by
    simp [frame]
  have f2 : (⟨frame [(gh.lay : ℤ),(tb : ℤ),w,(e : ℤ)],mem⟩ : State).loc 2 = w := by simp [frame]
  have f3 : (⟨frame [(gh.lay : ℤ),(tb : ℤ),w,(e : ℤ)],mem⟩ : State).loc 3 = ((e : ℕ) : ℤ) := by
    simp [frame]
  -- `4 := stop`
  refine IEnds.setG (x := 4) (ESR.load (ESR.addN (ESR.var f0) (ESR.const (n := 10) (hWc 10 (by norm_num)))
    (hW _ (by omega))) (by omega) (by exact h10) l10)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ1 a1 o1 n1 => ?_
  -- `5 := M`
  have hclog := l2_clog_imeets (lim := lim) (P := P) (d := d+1) (μ := σ1.mem) (r := live) (s := x.s)
    (q := x.p) (B := l2wbrWord (foldedScratchOracleTask.pars x)) hb1 hWw h4M
    (by show 4 ≤ 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp))+4^(mid x hp)+10107*mid x hp+
      1000*(mid x hp+outer x hp)+21000; omega)
  refine IEnds.callG (x := 5) hclog
    (.cons (ESR.load (ESR.addN (ESR.var a1) (ESR.const (n := 5) (hWc 5 (by norm_num))) (hW _ (by omega)))
      (by omega) (by rw [n1]; exact c5) (lc 5 (by norm_num)))
    (.cons (ESR.load (ESR.addN (ESR.var a1) (ESR.const (n := 6) (hWc 6 (by norm_num))) (hW _ (by omega)))
      (by omega) (by rw [n1]; exact c6) (lc 6 (by norm_num))) .nil)) hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun ret μ' r1 ⟨c1,c2,c3⟩ σ2 a2 o2 n2 => ?_
  have a2' : σ2.loc 5 = ((mid x hp : ℕ) : ℤ) := a2.trans c1
  -- `6 := T`
  obtain ⟨hTiff,hT11,hMT⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  have hceil := l2wbk_ceil_imeets (lim := lim) (P := P) (d := d+1) (μ := σ2.mem) (r := r1) (M := mid x hp)
    (T := pcW x hp) (B := l2wbrWord (foldedScratchOracleTask.pars x)) hb2 hWw hTiff
    (by show _ ≤ 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp))+4^(mid x hp)+10107*mid x hp+
      1000*(mid x hp+outer x hp)+21000; omega)
    (by show _ ≤ 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp))+4^(mid x hp)+10107*mid x hp+
      1000*(mid x hp+outer x hp)+21000; omega)
    (by show _ ≤ 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp))+4^(mid x hp)+10107*mid x hp+
      1000*(mid x hp+outer x hp)+21000; omega)
  refine IEnds.callG (x := 6) hceil (.cons (ESR.var a2') .nil) hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun ret' μ'' r2 ⟨g1,g2,g3⟩ σ3 a3 o3 n3 => ?_
  have a3' : σ3.loc 6 = ((pcW x hp : ℕ) : ℤ) := a3.trans g1
  have hm3 : σ3.mem = mem := by rw [n3,g2,n2,c2,n1]
  -- `6 := k`
  refine IEnds.setG (x := 6) ((ESR.subN (ESR.var a3') (ESR.var ((o3 5 (by omega)).trans a2')) hMT
      (hWb _ (by omega))).l2wbrTo (z' := ((outer x hp : ℕ) : ℤ)) (by rw [hpcW,Nat.add_sub_cancel_left]))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ4 a4 o4 n4 => ?_
  have a45 : σ4.loc 5 = ((mid x hp : ℕ) : ℤ) := (o4 5 (by omega)).trans ((o3 5 (by omega)).trans a2')
  -- `7 := D`
  refine IEnds.setG (x := 7) ((ESR.addN (ESR.addN (ESR.var a45) (ESR.var a45) (hWb _ (by omega)))
      (ESR.const (n := 1) (hWc 1 (by norm_num))) (hWb _ (by omega))).l2wbrTo
      (z' := ((2*mid x hp+1 : ℕ) : ℤ)) (by congr 1; ring))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ5 a5 o5 n5 => ?_
  -- `8 := 12^k`
  refine IEnds.setG (x := 8) (ESR.const (n := 1) (hWc 1 (by norm_num)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ6 a6 o6 n6 => ?_
  have a66 : σ6.loc 6 = ((outer x hp : ℕ) : ℤ) := (o6 6 (by omega)).trans ((o5 6 (by omega)).trans a4)
  refine IEnds.seq _ (l2wbr_pow_iends (lim := lim) (P := P) (d := d) (r := r2) (i := 9) (a := 8) (c := 12)
    (t := outer x hp) (hi := v 6) (by norm_num) (by norm_num) (by rw [a6]; simp)
    (fun τ hm ho => (ESR.var (lim := lim) (r := r2) ((ho 6 (by omega) (by omega)).trans a66)))
    (hW _ (by omega)) (hWb _ (by omega))) ?_
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rintro σ7 r7 ⟨b8,b9,bo7,bm7,hr7⟩
  subst r7
  -- `10 := 12^M`
  refine IEnds.setG (x := 10) (ESR.const (n := 1) (hWc 1 (by norm_num)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ8 a8 o8 n8 => ?_
  have a85 : σ8.loc 5 = ((mid x hp : ℕ) : ℤ) :=
    (o8 5 (by omega)).trans ((bo7 5 (by omega) (by omega)).trans ((o6 5 (by omega)).trans
      ((o5 5 (by omega)).trans a45)))
  refine IEnds.seq _ (l2wbr_pow_iends (lim := lim) (P := P) (d := d) (r := r2) (i := 9) (a := 10) (c := 12)
    (t := mid x hp) (hi := v 5) (by norm_num) (by norm_num) (by rw [a8]; simp)
    (fun τ hm ho => (ESR.var (lim := lim) (r := r2) ((ho 5 (by omega) (by omega)).trans a85)))
    (hW _ (by omega)) (hWb _ (by omega))) ?_
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rintro σ9 r9 ⟨b10,b9',bo9,bm9,hr9⟩
  subst r9
  -- `11 := (w = 1)`
  have a92 : σ9.loc 2 = w := by
    rw [bo9 2 (by omega) (by omega),o8 2 (by omega),bo7 2 (by omega) (by omega),o6 2 (by omega),
      o5 2 (by omega),o4 2 (by omega),o3 2 (by omega),o2 2 (by omega),o1 2 (by omega)]
    exact f2
  refine IEnds.seq 6 (l2wbr_side_iends (lim := lim) (P := P) (d := d) (r := r2) a92 (hWc 1 (by norm_num)))
    ?_ (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rintro σ10 r10 ⟨s11,so10,sm10,hr10⟩
  subst r10
  -- `12 := N`
  have a108 : σ10.loc 8 = ((12^(outer x hp) : ℕ) : ℤ) := by
    rw [so10 8 (by omega),bo9 8 (by omega) (by omega),o8 8 (by omega)]; exact b8
  have a1010 : σ10.loc 10 = ((12^(mid x hp) : ℕ) : ℤ) := by rw [so10 10 (by omega)]; exact b10
  refine IEnds.setG (x := 12) (ESR.mulN (ESR.var a108) (ESR.var a1010) (hW _ (by omega)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ11 a11 o11 n11 => ?_
  -- registers at `σ11`
  have hm11 : σ11.mem = mem := by rw [n11,sm10,bm9,n8,bm7,n6,n5,n4,hm3]
  have r1' : σ11.loc 1 = ((tb : ℕ) : ℤ) := by
    rw [o11 1 (by omega),so10 1 (by omega),bo9 1 (by omega) (by omega),o8 1 (by omega),
      bo7 1 (by omega) (by omega),o6 1 (by omega),o5 1 (by omega),o4 1 (by omega),o3 1 (by omega),
      o2 1 (by omega),o1 1 (by omega)]; exact f1
  have r3' : σ11.loc 3 = ((e : ℕ) : ℤ) := by
    rw [o11 3 (by omega),so10 3 (by omega),bo9 3 (by omega) (by omega),o8 3 (by omega),
      bo7 3 (by omega) (by omega),o6 3 (by omega),o5 3 (by omega),o4 3 (by omega),o3 3 (by omega),
      o2 3 (by omega),o1 3 (by omega)]; exact f3
  have r5' : σ11.loc 5 = (((mid x hp) : ℕ) : ℤ) :=
    (o11 5 (by omega)).trans ((so10 5 (by omega)).trans ((bo9 5 (by omega) (by omega)).trans a85))
  have r7' : σ11.loc 7 = (((2*mid x hp+1) : ℕ) : ℤ) := by
    rw [o11 7 (by omega),so10 7 (by omega),bo9 7 (by omega) (by omega),o8 7 (by omega),
      bo7 7 (by omega) (by omega),o6 7 (by omega)]; exact a5
  have r8' : σ11.loc 8 = (((12^(outer x hp)) : ℕ) : ℤ) := (o11 8 (by omega)).trans a108
  have r11' : σ11.loc 11 = if decide (w = 1) = true then 1 else 0 := (o11 11 (by omega)).trans s11
  -- the copy
  have hNz : (12 : ℤ)^(outer x hp)*12^(mid x hp) = 12^(mid x hp+outer x hp) := by rw [pow_add,mul_comm]
  have hsrc : oracleLightDenseSpan r2 ((tb+1 : ℕ) : ℤ) ((12^(outer x hp)*12^(mid x hp) : ℕ) : ℤ) := by
    intro i h0 hi
    have := hspan (i+1) (by omega) (by push_cast at hi ⊢; linarith [hNz])
    rw [show ((tb+1 : ℕ) : ℤ)+i = (tb : ℤ)+(i+1) by push_cast; ring]
    exact g3 (c3 this)
  have hcopy := Cc.spec (base+3) P hIC lim (d+1) σ11.mem r2 (tb+1) (e+1) (12^(outer x hp)*12^(mid x hp))
    (2*mid x hp+1) hsrc (by omega) (by omega) (by omega) (by omega) hsw (hWc 1 (by norm_num))
  refine IEnds.callG (x := 13) hcopy
    (.cons (ESR.addN (ESR.var r1') (ESR.const (n := 1) (hWc 1 (by norm_num))) (hW _ (by omega)))
    (.cons (ESR.addN (ESR.var r3') (ESR.const (n := 1) (hWc 1 (by norm_num))) (hW _ (by omega)))
    (.cons (ESR.var a11) (.cons (ESR.var r7') .nil)))) hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun ret3 μc rc ⟨hrc,hfc,hsc',hvc⟩ σ12 a12 o12 n12 => ?_
  -- `14 := e+1 ; 15 := N ; 16 := 1`
  refine IEnds.setG (x := 14) (ESR.addN (ESR.var ((o12 3 (by omega)).trans r3'))
    (ESR.const (n := 1) (hWc 1 (by norm_num))) (hW _ (by omega))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ13 a13 o13 n13 => ?_
  refine IEnds.setG (x := 15) (ESR.var ((o13 12 (by omega)).trans ((o12 12 (by omega)).trans a11)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ14 a14 o14 n14 => ?_
  refine IEnds.setG (x := 16) (ESR.const (n := 1) (hWc 1 (by norm_num))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ15 a15 o15 n15 => ?_
  have hreg : ∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → σ15.loc y = σ11.loc y :=
    fun y h13 h14 h15 h16 => (o15 y h16).trans ((o14 y h15).trans ((o13 y h14).trans (o12 y h13)))
  have hm15 : σ15.mem = μc := by rw [n15,n14,n13,n12]
  -- the loop
  have hrawB' : ∀ c < (12^(outer x hp))*12^(mid x hp), |(fun c => mem (tb+1+c)) c| ≤ ((l2wbvRawBound x hp : ℕ) : ℤ) :=
    fun c hc => hrawB c (by omega)
  have hWp : 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp)) ≤ 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+
      outer x hp))+4^(mid x hp)+10107*mid x hp+1000*(mid x hp+outer x hp)+21000 := by
    linarith [Nat.zero_le (4^(mid x hp))]
  have hV : ∀ t < mid x hp, ∀ i < l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) t,
      8*|l2wbrV (decide (w = 1)) (fun c => mem (tb+1+c)) (2*mid x hp+1) t i| ≤ lim.word := by
    intro t ht i hi
    have hb := l2wbrV_bound (decide (w = 1)) (fun c => mem (tb+1+c)) (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (l2wbvRawBound x hp)
      hrawB' t ht.le i hi
    have h8 : 8*(8^t*l2wbvRawBound x hp) ≤ 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp)) := by
      rw [← mul_assoc,← pow_succ']; exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ht) le_rfl
    calc 8*|l2wbrV (decide (w = 1)) (fun c => mem (tb+1+c)) (2*mid x hp+1) t i|
        ≤ 8*((8^t*l2wbvRawBound x hp : ℕ) : ℤ) := by linarith
      _ = ((8*(8^t*l2wbvRawBound x hp) : ℕ) : ℤ) := by push_cast; ring
      _ ≤ lim.word := le_trans (by exact_mod_cast h8.trans hWp) hWd'
  have hsz0z : ((l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) 0 : ℕ) : ℤ) =
      ((12^(outer x hp)*12^(mid x hp) : ℕ) : ℤ)*(((2*mid x hp+1) : ℕ) : ℤ) := by rw [hsz0]; push_cast; ring
  refine IEnds.seq _ (l2wbr_loop_iends (lim := lim) (P := P) (d := d) Cs hIS (σ := σ15) (r := rc)
    (decide (w = 1)) (fun c => mem (tb+1+c)) e (12^(outer x hp)) (mid x hp) (2*mid x hp+1)
    (by omega) (Nat.one_le_pow _ _ (by norm_num)) (by omega) (by rw [hsz0]; omega) hsw (hWc 64 (by norm_num)) hV
    ((hreg 5 (by omega) (by omega) (by omega) (by omega)).trans r5')
    ((hreg 7 (by omega) (by omega) (by omega) (by omega)).trans r7')
    ((hreg 8 (by omega) (by omega) (by omega) (by omega)).trans r8')
    ((hreg 11 (by omega) (by omega) (by omega) (by omega)).trans r11')
    ((o15 14 (by omega)).trans ((o14 14 (by omega)).trans a13))
    ((o15 15 (by omega)).trans a14)
    (a15.trans (by simp))
    (fun j hj => by
      rw [hm15,hvc j (by rw [hsz0] at hj; exact hj),hm11]; simp [l2wbrV])
    (by rw [hsz0z]; exact hsc')) ?_ (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rintro σL rL ⟨iR,i14,i15,i16,irs,ifr,idat,ispan⟩
  have hcb := l2wbrCur_bot e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)
  have hct := l2wbrCur_top e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) le_rfl
  have hc1 : e+1 ≤ l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) := by have := l2wbrCur_eq e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp); omega
  have hsM : l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) = 12^(outer x hp)*4^(mid x hp)*(2*mid x hp+1) := by simp [l2wbrSize]
  have hsz : (12^(outer x hp))*12^((mid x hp)-(mid x hp))*2^(mid x hp)*2^(mid x hp)*(2*mid x hp+1) = l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) := by
    unfold l2wbrSize; rw [show (4:ℕ)^(mid x hp) = 2^(mid x hp)*2^(mid x hp) by rw [← mul_pow]; norm_num]; ring
  have hp2 : (12^(outer x hp))*12^((mid x hp)-(mid x hp))*2^(mid x hp)*2^(mid x hp) ≤ l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) := hsz ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hp1 : (12^(outer x hp))*12^((mid x hp)-(mid x hp))*2^(mid x hp) ≤ l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_two_pow)) hp2
  have hSMs : l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)+l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) ≤ lim.space := by rw [hsz0] at hct; omega
  have l7L : σL.loc 7 = (((2*mid x hp+1) : ℕ) : ℤ) :=
    (iR 7 (by norm_num)).trans ((hreg 7 (by omega) (by omega) (by omega) (by omega)).trans r7')
  have hval : ESR lim σL rL (v 14 +' v 15 *' v 16 *' v 16 *' v 7) (((l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)+l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)) : ℕ) : ℤ) :=
    (ESR.addN (ESR.var i14) (ESR.mulN (ESR.mulN (ESR.mulN (ESR.var i15) (ESR.var i16)
      (hW _ (by omega))) (ESR.var i16) (hW _ (by omega))) (ESR.var l7L) (hW _ (by omega)))
      (hW _ (by omega))).l2wbrTo (by rw [hsz])
  have hadr : ESR lim σL rL (v 14 -' k 1) (((l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)-1) : ℕ) : ℤ) :=
    ESR.subN (ESR.var i14) (ESR.const (n := 1) (hWc 1 (by norm_num))) (by omega) (hW _ (by omega))
  refine IEnds.storeG hadr hval (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σS hlS hmS hoS => ?_
  refine IEnds.l2wbrSetJ (x := 0) (ESR.subN (ESR.var (by rw [hlS]; exact i14))
    (ESR.const (n := 1) (hWc 1 (by norm_num))) (by omega) (hW _ (by omega))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σF aF oF nF => ?_
  refine ⟨l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)-1,l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)+l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp),aF,by omega,by omega,?_,?_,?_,?_⟩
  · show _ ≤ e+(2*(12^(mid x hp+outer x hp)*(2*mid x hp+1))+mid x hp+4)
    rw [hsz0] at hct; omega
  · exact fun z hz => Set.mem_insert_of_mem _ (irs (hrc (g3 (c3 hz))))
  · intro z hz
    rw [nF,hoS z (by omega),ifr z (by omega),hm15,hfc z (by rw [hsz0] at hcb; omega),hm11]
  · intro raw hraw
    have hRS : l2wbvRootsSize x hp = l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) := hsM.symm
    refine ⟨by rw [hRS]; omega,by rw [nF,hmS],?_,?_⟩
    · intro i h0 hi
      rw [hRS] at hi
      rcases eq_or_lt_of_le h0 with h|h
      · subst h; simp
      · apply Set.mem_insert_of_mem
        have := ispan (i-1) (by omega) (by omega)
        rwa [show (((l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) : ℕ) : ℤ))+(i-1) = ((((l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)-1) : ℕ) : ℤ))+i by
          push_cast [Nat.cast_sub (show 1 ≤ l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) by omega)]; ring] at this
    · intro ch o deg hdeg
      have h1 : l2wbvOuterIdx o*4^(mid x hp)+l2wbvChMask ch+1 ≤ 12^(outer x hp)*4^(mid x hp) := by
        have ha := Nat.mul_le_mul (Nat.succ_le_of_lt (l2wbr_outerIdx_lt o)) (le_refl (4^(mid x hp)))
        have hb := l2wbr_chMask_lt ch
        rw [Nat.succ_mul] at ha; omega
      have h2 := Nat.mul_le_mul h1 (le_refl (2*mid x hp+1))
      rw [Nat.add_mul,one_mul] at h2
      have hidx : (l2wbvOuterIdx o*4^(mid x hp)+l2wbvChMask ch)*(2*mid x hp+1)+deg < l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) := by rw [hsM]; omega
      rw [show ∀ q, l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)-1+1+q = l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)+q from fun q => by omega,nF,hoS _ (by omega),idat _ hidx]
      exact l2wbr_final (decide (w = 1)) raw (fun c => mem (tb+1+c)) (fun a => hraw a) ch o deg hdeg

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBV_roots_of_done

end

/-! ### merged from `FrontierL2_Build_BKVecRawBandsFwhtRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw bands: the stage bridge and the stage loop of the in-place transform
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- One butterfly stage as an `IMeets`, keeping the live set. -/
theorem l2wbv_stage_imeets
    {lim : Limits} {P : Program} {d p pBlock base width blocks Bd : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (he : P[p]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody)
    (hdepth : d < lim.depth) (hw : 0 < width) (hbs : 0 < blocks)
    (hregion : base+blocks*(2*width) ≤ lim.space) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hword : (2 : ℤ)*Bd ≤ lim.word)
    (hinput : ∀ i < blocks*(2*width), |μ (base+i)| ≤ (Bd : ℤ))
    (hr : OracleWalshInitializedRange r (base : ℤ) ((blocks*(2*width) : ℕ) : ℤ)) :
    IMeets lim P p d [(base : ℤ),(width : ℤ),(blocks : ℤ)] μ r (walshButterflyStageTime width blocks)
      (fun _ μ' r' =>
        ((∀ b < blocks, ∀ j < width,
          μ' (base+b*(2*width)+j) = μ (base+b*(2*width)+j)+μ (base+b*(2*width)+width+j) ∧
          μ' (base+b*(2*width)+width+j) = μ (base+b*(2*width)+j)-μ (base+b*(2*width)+width+j)) ∧
        (∀ i < blocks*(2*width), |μ' (base+i)| ≤ ((2*Bd : ℕ) : ℤ)) ∧
        SameOutside μ μ' base (blocks*(2*width))) ∧ r' = r) := by
  have hM := strideStage_meets (d := d) he hb hdepth hw hbs hregion hspace hword hinput
  refine (IMeets.of_meets (Rl := fun _ r' => r' = r) hM ?_).mono le_rfl (fun _ _ _ h => h)
  intro body out t hbody hex
  rw [he,Option.some.injEq] at hbody
  subst hbody
  refine ⟨r,oracleWalshButterflyStage_initialized hb hex (by simp [frame]) ?_,rfl⟩
  simpa [frame] using hr

/-- The stage loop of the in-place transform. Frame: `1 = bt`, `5 = k`, `7 = C`, `8 = width`. -/
def l2wbvFwhtLoop (pStage : ℕ) : Stmt :=
  Stmt.for 10 (v 5)
    (.set 11 (k 1) ;; Stmt.for 12 (v 5 -' v 10 -' k 1) (.set 11 (v 11 *' k 2)) ;;
     .set 13 (v 7 *' v 11) ;;
     .call pStage [v 1 +' k 1,v 8,v 13] 14 ;;
     .set 8 (v 8 +' v 8))

/-- The invariant of the stage loop after `j` stages. -/
def L2wbvFwhtInv (mem0 : ℕ → ℤ) (r0 : Set ℤ) (bt kk S C : ℕ) (inp : ℕ → ℕ → ℕ → ℤ) (j : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  r = r0 ∧ σ.loc 1 = bt ∧ σ.loc 5 = kk ∧ σ.loc 7 = C ∧ σ.loc 8 = ((2^j*S : ℕ) : ℤ) ∧
  FwhtSem (bt+1) kk S C inp j σ.mem ∧ (∀ i < C*2^kk*S, |σ.mem (bt+1+i)| ≤ ((2^j : ℕ) : ℤ)) ∧
  ∀ z, (z < bt+1 ∨ bt+1+C*2^kk*S ≤ z) → σ.mem z = mem0 z

theorem l2wbv_fwht_round {lim : Limits} {P : Program} {d pStage pBlock : ℕ}
    (hs : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody) (hd : d+2 < lim.depth)
    {mem0 : ℕ → ℤ} {r0 : Set ℤ} (bt kk S C : ℕ) (inp : ℕ → ℕ → ℕ → ℤ) (hS : 0 < S) (hC : 0 < C)
    (hrange : OracleWalshInitializedRange r0 ((bt+1 : ℕ) : ℤ) ((C*2^kk*S : ℕ) : ℤ))
    (hreg : bt+1+C*2^kk*S ≤ lim.space) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hTw : ((C*2^kk*S : ℕ) : ℤ) ≤ lim.word) (h2k : ((2^kk : ℕ) : ℤ) ≤ lim.word)
    (j : ℕ) (σ : State) (r : Set ℤ) (hj : j < kk) (hσ : σ.loc 10 = j)
    (hI : L2wbvFwhtInv mem0 r0 bt kk S C inp j σ r) :
    IEnds lim P d (.set 11 (k 1) ;; Stmt.for 12 (v 5 -' v 10 -' k 1) (.set 11 (v 11 *' k 2)) ;;
     .set 13 (v 7 *' v 11) ;;
     .call pStage [v 1 +' k 1,v 8,v 13] 14 ;;
     .set 8 (v 8 +' v 8)) σ r (74*(C*2^kk*S)+30*kk+200) fun σ' r' =>
      σ'.loc 10 = j ∧ L2wbvFwhtInv mem0 r0 bt kk S C inp (j+1)
        { σ' with loc := Function.update σ'.loc 10 ((j : ℤ)+1) } r' := by
  obtain ⟨hr,l1,l5,l7,l8,hsem,hbd,hfr⟩ := hI
  have hrange' : OracleWalshInitializedRange r ((bt+1 : ℕ) : ℤ) ((C*2^kk*S : ℕ) : ℤ) := by
    rw [hr]; exact hrange
  set Tsz := C*2^kk*S with hTsz
  have hTpos : 0 < Tsz := by positivity
  have hW : ∀ z ≤ Tsz, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hTw
  have h2pos : 0 < 2^kk := by positivity
  have hk2 : kk < 2^kk := Nat.lt_two_pow_self
  have h2T : 2^kk ≤ Tsz := by
    rw [hTsz]; calc 2^kk = 1*2^kk*1 := by ring
      _ ≤ C*2^kk*S := Nat.mul_le_mul (Nat.mul_le_mul hC le_rfl) hS
  have hCT : C ≤ Tsz := by
    rw [hTsz]; calc C = C*1*1 := by ring
      _ ≤ C*2^kk*S := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.one_le_two_pow)) hS
  have hkj : kk-j-1+1+j = kk := by omega
  have e2 : 2^(kk-j-1)*2^(j+1) = 2^kk := by rw [← pow_add]; congr 1; omega
  have hblk : C*2^(kk-j-1)*(2*(2^j*S)) = Tsz := by
    rw [hTsz, ← e2]; ring
  -- `11 := 1`
  refine IEnds.setG (x := 11) (ESR.const (n := 1) (hW 1 hTpos)) (by simp [Expr.cost] <;> omega)
    fun σ1 a1 o1 n1 => ?_
  have h5 : σ1.loc 5 = kk := (o1 5 (by omega)).trans l5
  have h10 : σ1.loc 10 = j := (o1 10 (by omega)).trans hσ
  refine IEnds.seq _ (l2wbr_pow_iends (lim := lim) (P := P) (d := d) (r := r) (i := 12) (a := 11) (c := 2)
    (t := kk-j-1) (hi := v 5 -' v 10 -' k 1) (by norm_num) (by norm_num) a1
    (fun τ hm ho => ESR.subN (ESR.subN (ESR.var ((ho 5 (by omega) (by omega)).trans h5))
        (ESR.var ((ho 10 (by omega) (by omega)).trans h10)) (by omega) (hW _ (by omega)))
      (ESR.const (n := 1) (hW 1 hTpos)) (by omega) (hW _ (by omega)))
    (hW _ (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h2T)) (hW _ (by omega))) ?_
    (by simp [Expr.cost] <;> omega)
  rintro σ2 r2 ⟨b11,b12,bo,bm,hr2⟩
  subst hr2
  have m2 : σ2.mem = σ.mem := by rw [bm,n1]
  have hCb : C*2^(kk-j-1) ≤ Tsz := by
    rw [← hblk]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hSj : 2^j*S ≤ Tsz := by
    rw [← hblk]
    calc 2^j*S ≤ 2*(2^j*S) := by omega
      _ ≤ C*2^(kk-j-1)*(2*(2^j*S)) := Nat.le_mul_of_pos_left _ (by positivity)
  have l1' : σ2.loc 1 = bt := (bo 1 (by omega) (by omega)).trans ((o1 1 (by omega)).trans l1)
  have l7' : σ2.loc 7 = C := (bo 7 (by omega) (by omega)).trans ((o1 7 (by omega)).trans l7)
  have l8' : σ2.loc 8 = ((2^j*S : ℕ) : ℤ) := (bo 8 (by omega) (by omega)).trans ((o1 8 (by omega)).trans l8)
  -- `13 := C·2^(k-j-1)`
  refine IEnds.setG (x := 13) (ESR.mulN (ESR.var l7') (ESR.var b11) (hW _ hCb))
    (by simp [Expr.cost] <;> omega) fun σ3 a3 o3 n3 => ?_
  have m3 : σ3.mem = σ.mem := by rw [n3,m2]
  have l1'' : σ3.loc 1 = bt := (o3 1 (by omega)).trans l1'
  have l8'' : σ3.loc 8 = ((2^j*S : ℕ) : ℤ) := (o3 8 (by omega)).trans l8'
  -- the stage
  have hbd' : ∀ i < C*2^(kk-j-1)*(2*(2^j*S)), |σ3.mem (bt+1+i)| ≤ ((2^j : ℕ) : ℤ) := by
    intro i hi; rw [hblk] at hi; rw [m3]; exact hbd i hi
  have hrg' : OracleWalshInitializedRange r2 ((bt+1 : ℕ) : ℤ) ((C*2^(kk-j-1)*(2*(2^j*S)) : ℕ) : ℤ) := by
    rw [hblk]; exact hrange'
  have h2j : (2 : ℤ)*((2^j : ℕ) : ℤ) ≤ lim.word := by
    have : 2*2^j ≤ 2^kk := by
      calc 2*2^j = 2^(j+1) := by ring
        _ ≤ 2^kk := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := le_trans (by exact_mod_cast this : ((2*2^j : ℕ) : ℤ) ≤ ((2^kk : ℕ) : ℤ)) h2k
    push_cast at this; exact this
  have hbw : ((bt+1 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : bt+1 ≤ lim.space)) hspace
  have hStT : walshButterflyStageTime (2^j*S) (C*2^(kk-j-1)) ≤ 74*Tsz+25 := by
    unfold walshButterflyStageTime
    have e : C*2^(kk-j-1)*(48*(2^j*S)+50)+25 = 24*(C*2^(kk-j-1)*(2*(2^j*S)))+50*(C*2^(kk-j-1))+25 := by ring
    rw [e,hblk]; omega
  have hpk : (kk-j-1) ≤ kk := by omega
  have hSt := l2wbv_stage_imeets (lim := lim) (P := P) (d := d+1) (p := pStage) (pBlock := pBlock)
    (base := bt+1) (width := 2^j*S) (blocks := C*2^(kk-j-1)) (Bd := 2^j) (μ := σ3.mem) (r := r2)
    hs hb (by omega) (by positivity) (by positivity) (by rw [hblk]; exact hreg) hspace h2j hbd' hrg'
  refine IEnds.callG (x := 14) hSt
    (.cons (ESR.addN (ESR.var l1'') (ESR.const (n := 1) (hW 1 hTpos)) hbw)
      (.cons (ESR.var l8'') (.cons (ESR.var a3) .nil))) (by omega)
    (by simp [Expr.cost] <;> omega) ?_
  rintro _ μ' r' ⟨⟨hpairs,hbound,hsame⟩,hr'⟩ σ4 a4 o4 n4
  subst hr'
  have l8a : σ4.loc 8 = ((2^j*S : ℕ) : ℤ) := (o4 8 (by omega)).trans l8''
  have hwd : ((2^j*S+2^j*S : ℕ) : ℤ) ≤ lim.word := hW _ (by
    have : 2*(2^j*S) ≤ Tsz := by rw [← hblk]; exact Nat.le_mul_of_pos_left _ (by positivity)
    omega)
  refine IEnds.l2wbrSetJ (x := 8) (ESR.addN (ESR.var l8a) (ESR.var l8a) hwd)
    (by simp [Expr.cost] <;> omega) fun σ5 a5 o5 n5 => ?_
  have m5 : σ5.mem = μ' := n5.trans n4
  have g10 : σ5.loc 10 = j :=
    (o5 10 (by omega)).trans ((o4 10 (by omega)).trans ((o3 10 (by omega)).trans ((bo 10 (by omega) (by omega)).trans h10)))
  have g1 : σ5.loc 1 = bt := (o5 1 (by omega)).trans ((o4 1 (by omega)).trans l1'')
  have g5 : σ5.loc 5 = kk :=
    (o5 5 (by omega)).trans ((o4 5 (by omega)).trans ((o3 5 (by omega)).trans ((bo 5 (by omega) (by omega)).trans h5)))
  have g7 : σ5.loc 7 = C :=
    (o5 7 (by omega)).trans ((o4 7 (by omega)).trans ((o3 7 (by omega)).trans l7'))
  refine ⟨g10,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact hr
  · simpa [Function.update_of_ne] using g1
  · simpa [Function.update_of_ne] using g5
  · simpa [Function.update_of_ne] using g7
  · simp only [Function.update_of_ne (by omega : (8 : ℕ) ≠ 10)]
    rw [a5]; push_cast; ring
  · show FwhtSem (bt+1) kk S C inp (j+1) σ5.mem
    rw [m5]
    refine fwhtSem_step (mem := σ.mem) hj hS hsem ?_
    intro b hb jj hjj
    have := hpairs b (by simpa [hblk] using hb) jj (by simpa using hjj)
    rw [m3] at this
    exact this
  · intro i hi
    show |σ5.mem (bt+1+i)| ≤ _
    rw [m5]
    have := hbound i (by rw [hblk]; exact hi)
    simpa [pow_succ, mul_comm] using this
  · intro z hz
    show σ5.mem z = mem0 z
    rw [m5, hsame z (by rw [hblk]; exact hz), m3]
    exact hfr z hz

theorem l2wbv_fwht_loop {lim : Limits} {P : Program} {d pStage pBlock : ℕ}
    (hs : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody) (hd : d+2 < lim.depth)
    {σ : State} {r : Set ℤ} (bt kk S C : ℕ) (inp : ℕ → ℕ → ℕ → ℤ) (hS : 0 < S) (hC : 0 < C)
    (l1 : σ.loc 1 = bt) (l5 : σ.loc 5 = kk) (l7 : σ.loc 7 = C) (l8 : σ.loc 8 = S)
    (hsem : FwhtSem (bt+1) kk S C inp 0 σ.mem)
    (hbd : ∀ i < C*2^kk*S, |σ.mem (bt+1+i)| ≤ 1)
    (hrange : OracleWalshInitializedRange r ((bt+1 : ℕ) : ℤ) ((C*2^kk*S : ℕ) : ℤ))
    (hreg : bt+1+C*2^kk*S ≤ lim.space) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hTw : ((C*2^kk*S : ℕ) : ℤ) ≤ lim.word) (h2k : ((2^kk : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (l2wbvFwhtLoop pStage) σ r
      (kk*(1+(74*(C*2^kk*S)+30*kk+200)+7)+1+5) fun σ' r' =>
      FwhtSem (bt+1) kk S C inp kk σ'.mem ∧ (∀ i < C*2^kk*S, |σ'.mem (bt+1+i)| ≤ ((2^kk : ℕ) : ℤ)) ∧
      (∀ z, (z < bt+1 ∨ bt+1+C*2^kk*S ≤ z) → σ'.mem z = σ.mem z) ∧ r' = r := by
  have hk2 : kk < 2^kk := Nat.lt_two_pow_self
  have h2T : 2^kk ≤ C*2^kk*S := by
    calc 2^kk = 1*2^kk*1 := by ring
      _ ≤ C*2^kk*S := Nat.mul_le_mul (Nat.mul_le_mul hC le_rfl) hS
  have hkw : (kk : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hk2.le) h2k
  unfold l2wbvFwhtLoop
  refine IEnds.for (L2wbvFwhtInv σ.mem r bt kk S C inp) kk (74*(C*2^kk*S)+30*kk+200) ?_ ?_ ?_ ?_ hkw
    (by simp [Expr.cost])
  · refine ⟨rfl,?_,?_,?_,?_,hsem,?_,fun z _ => rfl⟩
    · simpa [Function.update_of_ne] using l1
    · simpa [Function.update_of_ne] using l5
    · simpa [Function.update_of_ne] using l7
    · simpa [Function.update_of_ne] using l8
    · intro i hi; simpa using hbd i hi
  · intro j σj rj hj hσ hI
    exact l2wbv_fwht_round hs hb hd bt kk S C inp hS hC hrange hreg hspace hTw h2k j σj rj hj hσ hI
  · intro σ' r' _ hI
    obtain ⟨hr,-,-,-,-,hsem',hbd',hfr⟩ := hI
    exact ⟨hsem',hbd',hfr,hr⟩
  · intro j σj rj hj hσ hI
    obtain ⟨-,-,l5',-⟩ := hI
    exact ESR.var l5'

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandFwhtRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the in-place Walsh stage loop at an arbitrary base `g`

A copy of `l2wbv_fwht_loop` (FrontierL2_Build_BKVecRawBandsFwhtRun) with the table at `g`
itself (no `+1`), so that `g = 0` is allowed.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- The stage loop of the in-place transform. Frame: `1 = g`, `5 = k`, `7 = C`, `8 = width`. -/
def h2q3k1abFLoop (pStage : ℕ) : Stmt :=
  Stmt.for 10 (v 5)
    (.set 11 (k 1) ;; Stmt.for 12 (v 5 -' v 10 -' k 1) (.set 11 (v 11 *' k 2)) ;;
     .set 13 (v 7 *' v 11) ;;
     .call pStage [v 1,v 8,v 13] 14 ;;
     .set 8 (v 8 +' v 8))

/-- The invariant of the stage loop after `j` stages. -/
def H2q3k1abFInv (mem0 : ℕ → ℤ) (r0 : Set ℤ) (g kk S C : ℕ) (inp : ℕ → ℕ → ℕ → ℤ) (j : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  r = r0 ∧ σ.loc 1 = g ∧ σ.loc 5 = kk ∧ σ.loc 7 = C ∧ σ.loc 8 = ((2^j*S : ℕ) : ℤ) ∧
  FwhtSem (g) kk S C inp j σ.mem ∧ (∀ i < C*2^kk*S, |σ.mem (g+i)| ≤ ((2^j : ℕ) : ℤ)) ∧
  ∀ z, (z < g ∨ g+C*2^kk*S ≤ z) → σ.mem z = mem0 z

theorem h2q3k1ab_fround {lim : Limits} {P : Program} {d pStage pBlock : ℕ}
    (hs : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody) (hd : d+2 < lim.depth)
    {mem0 : ℕ → ℤ} {r0 : Set ℤ} (g kk S C : ℕ) (inp : ℕ → ℕ → ℕ → ℤ) (hS : 0 < S) (hC : 0 < C)
    (hrange : OracleWalshInitializedRange r0 ((g : ℕ) : ℤ) ((C*2^kk*S : ℕ) : ℤ))
    (hreg : g+C*2^kk*S ≤ lim.space) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hTw : ((C*2^kk*S : ℕ) : ℤ) ≤ lim.word) (h2k : ((2^kk : ℕ) : ℤ) ≤ lim.word)
    (j : ℕ) (σ : State) (r : Set ℤ) (hj : j < kk) (hσ : σ.loc 10 = j)
    (hI : H2q3k1abFInv mem0 r0 g kk S C inp j σ r) :
    IEnds lim P d (.set 11 (k 1) ;; Stmt.for 12 (v 5 -' v 10 -' k 1) (.set 11 (v 11 *' k 2)) ;;
     .set 13 (v 7 *' v 11) ;;
     .call pStage [v 1,v 8,v 13] 14 ;;
     .set 8 (v 8 +' v 8)) σ r (74*(C*2^kk*S)+30*kk+200) fun σ' r' =>
      σ'.loc 10 = j ∧ H2q3k1abFInv mem0 r0 g kk S C inp (j+1)
        { σ' with loc := Function.update σ'.loc 10 ((j : ℤ)+1) } r' := by
  obtain ⟨hr,l1,l5,l7,l8,hsem,hbd,hfr⟩ := hI
  have hrange' : OracleWalshInitializedRange r ((g : ℕ) : ℤ) ((C*2^kk*S : ℕ) : ℤ) := by
    rw [hr]; exact hrange
  set Tsz := C*2^kk*S with hTsz
  have hTpos : 0 < Tsz := by positivity
  have hW : ∀ z ≤ Tsz, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hTw
  have h2pos : 0 < 2^kk := by positivity
  have hk2 : kk < 2^kk := Nat.lt_two_pow_self
  have h2T : 2^kk ≤ Tsz := by
    rw [hTsz]; calc 2^kk = 1*2^kk*1 := by ring
      _ ≤ C*2^kk*S := Nat.mul_le_mul (Nat.mul_le_mul hC le_rfl) hS
  have hCT : C ≤ Tsz := by
    rw [hTsz]; calc C = C*1*1 := by ring
      _ ≤ C*2^kk*S := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.one_le_two_pow)) hS
  have hkj : kk-j-1+1+j = kk := by omega
  have e2 : 2^(kk-j-1)*2^(j+1) = 2^kk := by rw [← pow_add]; congr 1; omega
  have hblk : C*2^(kk-j-1)*(2*(2^j*S)) = Tsz := by
    rw [hTsz, ← e2]; ring
  -- `11 := 1`
  refine IEnds.setG (x := 11) (ESR.const (n := 1) (hW 1 hTpos)) (by simp [Expr.cost] <;> omega)
    fun σ1 a1 o1 n1 => ?_
  have h5 : σ1.loc 5 = kk := (o1 5 (by omega)).trans l5
  have h10 : σ1.loc 10 = j := (o1 10 (by omega)).trans hσ
  refine IEnds.seq _ (l2wbr_pow_iends (lim := lim) (P := P) (d := d) (r := r) (i := 12) (a := 11) (c := 2)
    (t := kk-j-1) (hi := v 5 -' v 10 -' k 1) (by norm_num) (by norm_num) a1
    (fun τ hm ho => ESR.subN (ESR.subN (ESR.var ((ho 5 (by omega) (by omega)).trans h5))
        (ESR.var ((ho 10 (by omega) (by omega)).trans h10)) (by omega) (hW _ (by omega)))
      (ESR.const (n := 1) (hW 1 hTpos)) (by omega) (hW _ (by omega)))
    (hW _ (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h2T)) (hW _ (by omega))) ?_
    (by simp [Expr.cost] <;> omega)
  rintro σ2 r2 ⟨b11,b12,bo,bm,hr2⟩
  subst hr2
  have m2 : σ2.mem = σ.mem := by rw [bm,n1]
  have hCb : C*2^(kk-j-1) ≤ Tsz := by
    rw [← hblk]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hSj : 2^j*S ≤ Tsz := by
    rw [← hblk]
    calc 2^j*S ≤ 2*(2^j*S) := by omega
      _ ≤ C*2^(kk-j-1)*(2*(2^j*S)) := Nat.le_mul_of_pos_left _ (by positivity)
  have l1' : σ2.loc 1 = g := (bo 1 (by omega) (by omega)).trans ((o1 1 (by omega)).trans l1)
  have l7' : σ2.loc 7 = C := (bo 7 (by omega) (by omega)).trans ((o1 7 (by omega)).trans l7)
  have l8' : σ2.loc 8 = ((2^j*S : ℕ) : ℤ) := (bo 8 (by omega) (by omega)).trans ((o1 8 (by omega)).trans l8)
  -- `13 := C·2^(k-j-1)`
  refine IEnds.setG (x := 13) (ESR.mulN (ESR.var l7') (ESR.var b11) (hW _ hCb))
    (by simp [Expr.cost] <;> omega) fun σ3 a3 o3 n3 => ?_
  have m3 : σ3.mem = σ.mem := by rw [n3,m2]
  have l1'' : σ3.loc 1 = g := (o3 1 (by omega)).trans l1'
  have l8'' : σ3.loc 8 = ((2^j*S : ℕ) : ℤ) := (o3 8 (by omega)).trans l8'
  -- the stage
  have hbd' : ∀ i < C*2^(kk-j-1)*(2*(2^j*S)), |σ3.mem (g+i)| ≤ ((2^j : ℕ) : ℤ) := by
    intro i hi; rw [hblk] at hi; rw [m3]; exact hbd i hi
  have hrg' : OracleWalshInitializedRange r2 ((g : ℕ) : ℤ) ((C*2^(kk-j-1)*(2*(2^j*S)) : ℕ) : ℤ) := by
    rw [hblk]; exact hrange'
  have h2j : (2 : ℤ)*((2^j : ℕ) : ℤ) ≤ lim.word := by
    have : 2*2^j ≤ 2^kk := by
      calc 2*2^j = 2^(j+1) := by ring
        _ ≤ 2^kk := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := le_trans (by exact_mod_cast this : ((2*2^j : ℕ) : ℤ) ≤ ((2^kk : ℕ) : ℤ)) h2k
    push_cast at this; exact this
  have hbw : ((g : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : g ≤ lim.space)) hspace
  have hStT : walshButterflyStageTime (2^j*S) (C*2^(kk-j-1)) ≤ 74*Tsz+25 := by
    unfold walshButterflyStageTime
    have e : C*2^(kk-j-1)*(48*(2^j*S)+50)+25 = 24*(C*2^(kk-j-1)*(2*(2^j*S)))+50*(C*2^(kk-j-1))+25 := by ring
    rw [e,hblk]; omega
  have hpk : (kk-j-1) ≤ kk := by omega
  have hSt := l2wbv_stage_imeets (lim := lim) (P := P) (d := d+1) (p := pStage) (pBlock := pBlock)
    (base := g) (width := 2^j*S) (blocks := C*2^(kk-j-1)) (Bd := 2^j) (μ := σ3.mem) (r := r2)
    hs hb (by omega) (by positivity) (by positivity) (by rw [hblk]; exact hreg) hspace h2j hbd' hrg'
  refine IEnds.callG (x := 14) hSt
    (.cons (ESR.var l1'')
      (.cons (ESR.var l8'') (.cons (ESR.var a3) .nil))) (by omega)
    (by simp [Expr.cost] <;> omega) ?_
  rintro _ μ' r' ⟨⟨hpairs,hbound,hsame⟩,hr'⟩ σ4 a4 o4 n4
  subst hr'
  have l8a : σ4.loc 8 = ((2^j*S : ℕ) : ℤ) := (o4 8 (by omega)).trans l8''
  have hwd : ((2^j*S+2^j*S : ℕ) : ℤ) ≤ lim.word := hW _ (by
    have : 2*(2^j*S) ≤ Tsz := by rw [← hblk]; exact Nat.le_mul_of_pos_left _ (by positivity)
    omega)
  refine IEnds.l2wbrSetJ (x := 8) (ESR.addN (ESR.var l8a) (ESR.var l8a) hwd)
    (by simp [Expr.cost] <;> omega) fun σ5 a5 o5 n5 => ?_
  have m5 : σ5.mem = μ' := n5.trans n4
  have g10 : σ5.loc 10 = j :=
    (o5 10 (by omega)).trans ((o4 10 (by omega)).trans ((o3 10 (by omega)).trans ((bo 10 (by omega) (by omega)).trans h10)))
  have g1 : σ5.loc 1 = g := (o5 1 (by omega)).trans ((o4 1 (by omega)).trans l1'')
  have g5 : σ5.loc 5 = kk :=
    (o5 5 (by omega)).trans ((o4 5 (by omega)).trans ((o3 5 (by omega)).trans ((bo 5 (by omega) (by omega)).trans h5)))
  have g7 : σ5.loc 7 = C :=
    (o5 7 (by omega)).trans ((o4 7 (by omega)).trans ((o3 7 (by omega)).trans l7'))
  refine ⟨g10,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact hr
  · simpa [Function.update_of_ne] using g1
  · simpa [Function.update_of_ne] using g5
  · simpa [Function.update_of_ne] using g7
  · simp only [Function.update_of_ne (by omega : (8 : ℕ) ≠ 10)]
    rw [a5]; push_cast; ring
  · show FwhtSem (g) kk S C inp (j+1) σ5.mem
    rw [m5]
    refine fwhtSem_step (mem := σ.mem) hj hS hsem ?_
    intro b hb jj hjj
    have := hpairs b (by simpa [hblk] using hb) jj (by simpa using hjj)
    rw [m3] at this
    exact this
  · intro i hi
    show |σ5.mem (g+i)| ≤ _
    rw [m5]
    have := hbound i (by rw [hblk]; exact hi)
    simpa [pow_succ, mul_comm] using this
  · intro z hz
    show σ5.mem z = mem0 z
    rw [m5, hsame z (by rw [hblk]; exact hz), m3]
    exact hfr z hz

theorem h2q3k1ab_floop {lim : Limits} {P : Program} {d pStage pBlock : ℕ}
    (hs : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hb : P[pBlock]? = some walshButterflyBlockBody) (hd : d+2 < lim.depth)
    {σ : State} {r : Set ℤ} (g kk S C : ℕ) (inp : ℕ → ℕ → ℕ → ℤ) (hS : 0 < S) (hC : 0 < C)
    (l1 : σ.loc 1 = g) (l5 : σ.loc 5 = kk) (l7 : σ.loc 7 = C) (l8 : σ.loc 8 = S)
    (hsem : FwhtSem (g) kk S C inp 0 σ.mem)
    (hbd : ∀ i < C*2^kk*S, |σ.mem (g+i)| ≤ 1)
    (hrange : OracleWalshInitializedRange r ((g : ℕ) : ℤ) ((C*2^kk*S : ℕ) : ℤ))
    (hreg : g+C*2^kk*S ≤ lim.space) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hTw : ((C*2^kk*S : ℕ) : ℤ) ≤ lim.word) (h2k : ((2^kk : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3k1abFLoop pStage) σ r
      (kk*(1+(74*(C*2^kk*S)+30*kk+200)+7)+1+5) fun σ' r' =>
      FwhtSem (g) kk S C inp kk σ'.mem ∧ (∀ i < C*2^kk*S, |σ'.mem (g+i)| ≤ ((2^kk : ℕ) : ℤ)) ∧
      (∀ z, (z < g ∨ g+C*2^kk*S ≤ z) → σ'.mem z = σ.mem z) ∧ r' = r := by
  have hk2 : kk < 2^kk := Nat.lt_two_pow_self
  have h2T : 2^kk ≤ C*2^kk*S := by
    calc 2^kk = 1*2^kk*1 := by ring
      _ ≤ C*2^kk*S := Nat.mul_le_mul (Nat.mul_le_mul hC le_rfl) hS
  have hkw : (kk : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hk2.le) h2k
  unfold h2q3k1abFLoop
  refine IEnds.for (H2q3k1abFInv σ.mem r g kk S C inp) kk (74*(C*2^kk*S)+30*kk+200) ?_ ?_ ?_ ?_ hkw
    (by simp [Expr.cost])
  · refine ⟨rfl,?_,?_,?_,?_,hsem,?_,fun z _ => rfl⟩
    · simpa [Function.update_of_ne] using l1
    · simpa [Function.update_of_ne] using l5
    · simpa [Function.update_of_ne] using l7
    · simpa [Function.update_of_ne] using l8
    · intro i hi; simpa using hbd i hi
  · intro j σj rj hj hσ hI
    exact h2q3k1ab_fround hs hb hd g kk S C inp hS hC hrange hreg hspace hTw h2k j σj rj hj hσ hI
  · intro σ' r' _ hI
    obtain ⟨hr,-,-,-,-,hsem',hbd',hfr⟩ := hI
    exact ⟨hsem',hbd',hfr,hr⟩
  · intro j σj rj hj hσ hI
    obtain ⟨-,-,l5',-⟩ := hI
    exact ESR.var l5'


end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_WPanelBasic` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, panel fit (1/4): shape facts, `l2w_entries_le`, `l2w_panel_crude`

* the action shape `(2^{11t}, 2^{10t}, 2^{110t})` gives `ι ≤ ρ`, `ρ ≤ κ`, `ρ·ι ≤ κ` at every depth;
* `1 ≤ inner(g) ≤ 2^W`, `a.inner^d ≤ a.inner·inner(g)` and `d ≤ W+1`;
* exact cover injects the slots into `(ragged slot, start)` pairs (`l2w_entries_le_done`);
* every job has a slot and costs at most `2·Q^{W+1}+2·entries` (`l2w_panel_crude_done`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open Classical

noncomputable section

/-! ## The action shape -/

theorem l2wp_shape : ∃ t : ℕ, 0 < t ∧ l2wAction.rows = 2^(11*t) ∧ l2wAction.inner = 2^(10*t) ∧
    l2wAction.cols = 2^(110*t) := by
  obtain ⟨t,ht,h1,h2,h3,-⟩ := l2wAction_spec
  exact ⟨t,ht,by rw [h1,← pow_mul],by rw [h2,← pow_mul],by rw [h3,← pow_mul]⟩

theorem l2wp_inner_two : 2 ≤ l2wAction.inner := by
  obtain ⟨t,ht,-,h,-⟩ := l2wp_shape
  rw [h]
  calc 2 = 2^1 := by norm_num
    _ ≤ 2^(10*t) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem l2wp_inner_le_rows (d : ℕ) : l2wAction.inner^d ≤ l2wAction.rows^d := by
  obtain ⟨t,-,h1,h2,-⟩ := l2wp_shape
  rw [h1,h2]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (by omega)) _

theorem l2wp_rows_le_cols (d : ℕ) : l2wAction.rows^d ≤ l2wAction.cols^d := by
  obtain ⟨t,-,h1,-,h3⟩ := l2wp_shape
  rw [h1,h3]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (by omega)) _

theorem l2wp_rows_inner_le_cols (d : ℕ) :
    l2wAction.rows^d*l2wAction.inner^d ≤ l2wAction.cols^d := by
  obtain ⟨t,-,h1,h2,h3⟩ := l2wp_shape
  rw [h1,h2,h3,← mul_pow,← pow_add]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (by omega)) _

theorem l2wp_cols_pos (d : ℕ) : 1 ≤ l2wAction.cols^d := by
  obtain ⟨t,-,-,-,h3⟩ := l2wp_shape
  rw [h3]; exact Nat.one_le_pow _ _ (by positivity)

theorem l2wp_rows_pos (d : ℕ) : 1 ≤ l2wAction.rows^d := by
  obtain ⟨t,-,h1,-,-⟩ := l2wp_shape
  rw [h1]; exact Nat.one_le_pow _ _ (by positivity)

/-! ## Inner dimension and depth -/

set_option linter.unusedSectionVars false

section Depth

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} [NeZero (outer x hp)]
  {hW : l2Win x hp ≤ outer x hp}

theorem l2wp_inner_eq (g : L2WGroup (mid x hp) (outer x hp)) :
    l2wInner x hp hW g = ∑ j ∈ Finset.range (l2wCapOf x hp g.rem+1), (l2Win x hp).choose j := by
  unfold l2wInner
  exact Fin.sum_univ_eq_sum_range (fun j => (l2Win x hp).choose j) _

theorem l2wp_inner_pos (g : L2WGroup (mid x hp) (outer x hp)) : 1 ≤ l2wInner x hp hW g := by
  rw [l2wp_inner_eq]
  calc 1 = (l2Win x hp).choose 0 := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun j => (l2Win x hp).choose j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.succ_pos _))

theorem l2wp_inner_le (g : L2WGroup (mid x hp) (outer x hp)) :
    l2wInner x hp hW g ≤ 2^(l2Win x hp) := by
  rw [l2wp_inner_eq,← binaryBallVolume_eq_sum_choose]
  calc binaryBallVolume (l2Win x hp) (l2wCapOf x hp g.rem)
      ≤ (Finset.univ : Finset (Fin (l2Win x hp) → ZMod 2)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = 2^(l2Win x hp) := by simp

/-- `a.inner^d ≤ a.inner·inner(g)` (both for the minimal power and for its `max 1`). -/
theorem l2wp_innerPow_le (g : L2WGroup (mid x hp) (outer x hp)) :
    l2wAction.inner^(l2wDepth x hp hW g) ≤ l2wAction.inner*l2wInner x hp hW g := by
  have hb := l2wp_inner_two
  have hI := l2wp_inner_pos (hW := hW) g
  have hc : l2wAction.inner^(Nat.clog l2wAction.inner (l2wInner x hp hW g)) ≤
      l2wAction.inner*l2wInner x hp hW g := by
    rcases Nat.lt_or_ge 1 (l2wInner x hp hW g) with h1|h1
    · have h := Nat.pow_pred_clog_lt_self (by omega : 1 < l2wAction.inner) h1
      have hpos : 0 < Nat.clog l2wAction.inner (l2wInner x hp hW g) :=
        Nat.clog_pos (by omega) h1
      obtain ⟨c,hc⟩ : ∃ c, Nat.clog l2wAction.inner (l2wInner x hp hW g) = c+1 :=
        ⟨_,(Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hc] at h ⊢
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ h.le
    · have : Nat.clog l2wAction.inner (l2wInner x hp hW g) = 0 := Nat.clog_of_right_le_one h1 _
      rw [this, pow_zero]
      nlinarith
  unfold l2wDepth
  rcases Nat.le_total 1 (Nat.clog l2wAction.inner (l2wInner x hp hW g)) with h|h
  · rw [max_eq_right h]; exact hc
  · rw [max_eq_left h, pow_one]; nlinarith

theorem l2wp_depth_le (g : L2WGroup (mid x hp) (outer x hp)) :
    l2wDepth x hp hW g ≤ l2Win x hp+1 := by
  have hc : Nat.clog l2wAction.inner (l2wInner x hp hW g) ≤ l2Win x hp := by
    apply Nat.clog_le_of_le_pow
    calc l2wInner x hp hW g ≤ 2^(l2Win x hp) := l2wp_inner_le g
      _ ≤ _ := Nat.pow_le_pow_left l2wp_inner_two _
  unfold l2wDepth
  omega

end Depth

/-! ## Plans as sums over jobs -/

theorem l2wp_sum_map {α : Type*} (D : List α) (f : α → ℕ) :
    (D.map f).sum = ∑ j : Fin D.length, f D[j] := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

section Parts

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))}

theorem l2wp_entries_eq (D : List (L2WJob (mid x hp) (outer x hp))) :
    l2wEntries D = Fintype.card (L2WSlot x hp D) := by
  unfold l2wEntries L2WSlot
  rw [l2wp_sum_map, Fintype.card_sigma]
  simp

/-- The ragged target of a request lies below `l2Packed`. -/
theorem l2wp_target_lt (ρ : L2Req x hp plan) :
    selectorLowRaggedTarget (l2Active x hp plan) ρ.1.1 ρ.1.2.1 ρ.1.2.2 < l2Packed x hp plan :=
  (selectorLowRaggedTarget_lt_end _ _ _ ρ.2.2).trans_le
    (selectorLowRaggedPrefix_mono _ (Nat.succ_le_of_lt ρ.2.1))

theorem l2wp_entries_le (h : L2WPlanGood x hp hn source plan hW D) :
    l2wEntries D ≤ outer x hp*l2Packed x hp plan := by
  obtain ⟨hCov,hJunk,-,-⟩ := h
  rw [l2wp_entries_eq]
  choose ρ s hρ using hJunk
  let f : L2WSlot x hp D → Fin (l2Packed x hp plan) × Fin (outer x hp) := fun e =>
    (⟨_,l2wp_target_lt (ρ e)⟩,s e)
  have hf : Function.Injective f := by
    intro e e' hee
    simp only [f,Prod.mk.injEq,Fin.mk.injEq] at hee
    obtain ⟨h1,h2⟩ := hee
    obtain ⟨hi,hs,hd⟩ := selectorLowRaggedTarget_inj _ (ρ e).2.2 (ρ e').2.2 h1
    have hρρ : ρ e = ρ e' := Subtype.ext (Prod.ext hi (Prod.ext hs hd))
    obtain ⟨-,he1,he2,he3⟩ := hρ e
    obtain ⟨-,he1',he2',he3'⟩ := hρ e'
    obtain ⟨u,-,hu⟩ := hCov (ρ e) (s e)
    have a := hu e ⟨he1,he2,he3⟩
    have b := hu e' ⟨by rw [hρρ,h2]; exact he1',by rw [hρρ]; exact he2',by rw [hρρ]; exact he3'⟩
    rw [a,b]
  have := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod,Fintype.card_fin,mul_comm] using this

theorem l2w_entries_le_done : type_of% @l2w_entries_le := by
  intro x _ hp hn source plan _ hW D h
  exact l2wp_entries_le h

/-- Every job has a slot. -/
theorem l2wp_job_entries (h : L2WPlanGood x hp hn source plan hW D) (j : Fin D.length) :
    1 ≤ D[j].rows.length*D[j].cols.length := by
  obtain ⟨-,-,hS,-⟩ := h
  obtain ⟨-,h1,-,h2,-⟩ := hS j
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

theorem l2wp_job_le_entries (j : Fin D.length) :
    D[j].rows.length*D[j].cols.length ≤ l2wEntries D := by
  unfold l2wEntries
  rw [l2wp_sum_map]
  exact Finset.single_le_sum (f := fun j : Fin D.length => D[j].rows.length*D[j].cols.length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem l2wp_panel_crude (h : L2WPlanGood x hp hn source plan hW D) :
    (D.map l2wPanelWork).sum ≤ l2wEntries D*
      (2*(l2wAction.rows*l2wAction.inner*l2wAction.cols)^(l2Win x hp+1)+2*l2wEntries D) := by
  set Q := l2wAction.rows*l2wAction.inner*l2wAction.cols
  set E := l2wEntries D
  have hQ1 : 1 ≤ Q := by
    have := l2wp_rows_pos 1; have := l2wp_cols_pos 1; have := l2wp_inner_two
    simp only [pow_one] at *
    exact Nat.one_le_iff_ne_zero.mpr (by simp only [Q]; positivity)
  have hRI : l2wAction.rows*l2wAction.inner ≤ Q := Nat.le_mul_of_pos_right _ (by
    have := l2wp_cols_pos 1; simp only [pow_one] at this; omega)
  have hIC : l2wAction.inner*l2wAction.cols ≤ Q := by
    have := l2wp_rows_pos 1; simp only [pow_one] at this
    simp only [Q, mul_assoc]; exact Nat.le_mul_of_pos_left _ this
  have hjob : ∀ j : Fin D.length, l2wPanelWork D[j] ≤
      D[j].rows.length*D[j].cols.length*(2*Q^(l2Win x hp+1)+2*E) := by
    intro j
    have hd : D[j].depth ≤ l2Win x hp+1 := by
      rw [(h.2.2.1 j).1]; exact l2wp_depth_le _
    have h1 := l2wp_job_entries h j
    have h2 := l2wp_job_le_entries (D := D) j
    have hr : D[j].rows.length ≤ E := by
      calc D[j].rows.length ≤ D[j].rows.length*D[j].cols.length :=
            Nat.le_mul_of_pos_right _ (by rcases Nat.eq_zero_or_pos D[j].cols.length with h0|h0
                                          · rw [h0] at h1; simp at h1
                                          · exact h0)
        _ ≤ E := h2
    have hc : D[j].cols.length ≤ E := by
      calc D[j].cols.length ≤ D[j].rows.length*D[j].cols.length :=
            Nat.le_mul_of_pos_left _ (by rcases Nat.eq_zero_or_pos D[j].rows.length with h0|h0
                                         · rw [h0] at h1; simp at h1
                                         · exact h0)
        _ ≤ E := h2
    have hp1 : (l2wAction.rows*l2wAction.inner)^D[j].depth ≤ Q^(l2Win x hp+1) :=
      (Nat.pow_le_pow_left hRI _).trans (Nat.pow_le_pow_right hQ1 hd)
    have hp2 : (l2wAction.inner*l2wAction.cols)^D[j].depth ≤ Q^(l2Win x hp+1) :=
      (Nat.pow_le_pow_left hIC _).trans (Nat.pow_le_pow_right hQ1 hd)
    unfold l2wPanelWork
    calc _ ≤ 2*Q^(l2Win x hp+1)+2*E := by omega
      _ = 1*(2*Q^(l2Win x hp+1)+2*E) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  rw [l2wp_sum_map]
  calc _ ≤ ∑ j : Fin D.length, D[j].rows.length*D[j].cols.length*(2*Q^(l2Win x hp+1)+2*E) :=
        Finset.sum_le_sum fun j _ => hjob j
    _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        unfold E l2wEntries
        rw [l2wp_sum_map]

theorem l2w_panel_crude_done : type_of% @l2w_panel_crude := by
  intro x _ hp hn source plan _ hW D h
  exact l2wp_panel_crude h

end Parts

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2w_entries_le_done
#print axioms APSPResearch.Frontier.l2w_panel_crude_done

end

/-! ### merged from `FrontierL2_Build_WPanelGrid` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, panel fit (2/4): the grid of a group and `l2w_grid_le`

* requests can be assembled from a slab, a pair, a run, a copy rank, a side and a degree
  (`l2wp_mk`); with slab invariance (`l2wGroupOf_congr`) this makes the groups rectangles:
  every row of a group meets every column of it in a slot (`l2wp_product`), and every group has
  all `⌈n/s⌉` slabs among its columns (`l2wp_slabs_le_cols`);
* a slot is determined by its group, row and column (`l2wp_slot_unique`), so row lists are
  `nodup`, and the jobs with a partial column chunk have disjoint rows;
* per group: `Σ work ≤ 4·entries + 2κ·R + 2ι·C + 2ικ ≤ 8·a.inner·(entries+C·I)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open Classical

noncomputable section

set_option linter.unusedSectionVars false

/-! ## Assembling requests -/

section Req

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2wp_q_eq (ρ : L2Req x hp plan) : ρ.q = ρ.1.1/l2Copies x hp plan/runs x hp := by
  simp only [L2Req.q,L2Req.endpoint,finProdFinEquiv_symm_apply,Fin.coe_divNat]

theorem l2wp_run_eq (ρ : L2Req x hp plan) : ρ.run = ρ.1.1/l2Copies x hp plan%runs x hp := by
  simp only [L2Req.run,L2Req.endpoint,finProdFinEquiv_symm_apply,Fin.coe_modNat]

theorem l2wp_q_lt (ρ : L2Req x hp plan) : ρ.q < (x.n+x.s-1)/x.s*(x.n*x.n) :=
  ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).1.isLt

theorem l2wp_run_lt (ρ : L2Req x hp plan) : ρ.run < runs x hp :=
  ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).2.isLt

theorem l2wp_pair_eq (ρ : L2Req x hp plan) : ρ.pair = ρ.q%(x.n*x.n) := rfl

theorem l2wp_col_eq (ρ : L2Req x hp plan) :
    ρ.col = (ρ.q/(x.n*x.n),ρ.1.1%l2Copies x hp plan,ρ.1.2.2) := rfl

theorem l2wp_active_mod (j : ℕ) : l2Active x hp plan j = l2Active x hp plan (j%l2Copies x hp plan) := by
  simp only [l2Active,Nat.mod_mod]

/-- A request from its coordinates. -/
theorem l2wp_mk (sl pr ru cr : ℕ) (sd : Bool) (dg : ℕ) (hsl : sl < (x.n+x.s-1)/x.s)
    (hpr : pr < x.n*x.n) (hru : ru < runs x hp) (hcr : cr < l2Copies x hp plan)
    (hdg : dg < l2Active x hp plan cr) :
    ∃ ρ : L2Req x hp plan, ρ.q = sl*(x.n*x.n)+pr ∧ ρ.run = ru ∧
      ρ.1.1%l2Copies x hp plan = cr ∧ ρ.1.2.1 = sd ∧ ρ.1.2.2 = dg := by
  set cp := l2Copies x hp plan
  set R := runs x hp
  set N2 := x.n*x.n
  set X := (sl*N2+pr)*R+ru
  have hcp : 0 < cp := by omega
  have hdiv : (X*cp+cr)/cp = X := by
    rw [add_comm,Nat.add_mul_div_right _ _ hcp,Nat.div_eq_of_lt hcr,zero_add]
  have hmod : (X*cp+cr)%cp = cr := by
    rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hcr]
  have hR : 0 < R := Nat.succ_pos _
  have hXd : X/R = sl*N2+pr := by
    simp only [X]; rw [add_comm,Nat.add_mul_div_right _ _ hR,Nat.div_eq_of_lt hru,zero_add]
  have hXm : X%R = ru := by
    simp only [X]; rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hru]
  have hXlt : X < x.len*R := by
    have h1 : sl*N2+pr+1 ≤ x.len := by
      change sl*N2+pr+1 ≤ (x.n+x.s-1)/x.s*N2
      have : (sl+1)*N2 ≤ (x.n+x.s-1)/x.s*N2 := Nat.mul_le_mul_right _ hsl
      rw [Nat.add_mul,one_mul] at this
      linarith
    have : (sl*N2+pr+1)*R ≤ x.len*R := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul,one_mul] at this
    simp only [X]; linarith
  have hj : X*cp+cr < l2Jobs x hp plan := by
    change X*cp+cr < x.len*R*cp
    have : (X+1)*cp ≤ x.len*R*cp := Nat.mul_le_mul_right _ hXlt
    rw [Nat.add_mul,one_mul] at this
    linarith
  have hd : dg < l2Active x hp plan (X*cp+cr) := by
    rw [l2wp_active_mod,hmod]; exact hdg
  have key : ∀ ρ : L2Req x hp plan, ρ.1 = (X*cp+cr,sd,dg) →
      ρ.q = sl*(x.n*x.n)+pr ∧ ρ.run = ru ∧ ρ.1.1%l2Copies x hp plan = cr ∧ ρ.1.2.1 = sd ∧
        ρ.1.2.2 = dg := by
    intro ρ hρ
    rw [l2wp_q_eq,l2wp_run_eq,hρ]
    exact ⟨by rw [hdiv,hXd],by rw [hdiv,hXm],hmod,rfl,rfl⟩
  exact ⟨⟨(X*cp+cr,sd,dg),hj,hd⟩,key _ rfl⟩

variable [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)

/-- The group congruence with the opposite axis and the remaining budget in place of the copy. -/
theorem l2wp_groupOf_congr {ρ ρ' : L2Req x hp plan} (h : ρ.q%(x.n*x.n) = ρ'.q%(x.n*x.n))
    (hr : ρ.run = ρ'.run) (hs : ρ.1.2.1 = ρ'.1.2.1) (ho : l2Opp x hp plan ρ = l2Opp x hp plan ρ')
    (hm : l2Rem x hp plan ρ = l2Rem x hp plan ρ') (s : Fin (outer x hp)) :
    l2wGroupOf x hp hn source plan hW ρ s = l2wGroupOf x hp hn source plan hW ρ' s := by
  have hg := l2wGeom_congr (hn := hn) (source := source) h
  have hl := l2Labels_congr (hn := hn) (source := source) h hs
  have hi : l2Inside x hp plan hW ρ s = l2Inside x hp plan hW ρ' s := by
    funext i; simp only [l2Inside,ho]
  simp only [l2wGroupOf,hg,hs,ho,hm,hl]
  have hk : ∀ (P Q : Fin (outer x hp) ⊕ Fin (outer x hp) → Prop) [DecidablePred P] [DecidablePred Q],
      P = Q → lowWindowMixedGroupAnchor P (lowWindowMixedGroupKey P (l2Labels x hp hn source plan ρ')) =
        lowWindowMixedGroupAnchor Q (lowWindowMixedGroupKey Q (l2Labels x hp hn source plan ρ')) := by
    intro P Q _ _ hPQ
    subst hPQ
    congr
  rw [hk _ _ hi]
  congr 1

theorem l2wp_N2_pos (h : 0 < x.n) : 0 < x.n*x.n := Nat.mul_pos h h

/-- Rows and columns of two requests of one group combine to a request of that group. -/
theorem l2wp_mix {ρ1 ρ2 : L2Req x hp plan} {s : Fin (outer x hp)}
    (h : l2wGroupOf x hp hn source plan hW ρ1 s = l2wGroupOf x hp hn source plan hW ρ2 s) :
    ∃ ρ3 : L2Req x hp plan, l2wGroupOf x hp hn source plan hW ρ3 s =
      l2wGroupOf x hp hn source plan hW ρ1 s ∧ ρ3.pair = ρ1.pair ∧ ρ3.col = ρ2.col := by
  have hN := l2wp_N2_pos hn
  have hsl : ρ2.q/(x.n*x.n) < (x.n+x.s-1)/x.s := (Nat.div_lt_iff_lt_mul hN).2 (l2wp_q_lt ρ2)
  obtain ⟨ρ3,hq,hr,hc,hs,hd⟩ := l2wp_mk (plan := plan) (ρ2.q/(x.n*x.n)) (ρ1.q%(x.n*x.n)) ρ1.run
    (ρ2.1.1%l2Copies x hp plan) ρ2.1.2.1 ρ2.1.2.2 hsl (Nat.mod_lt _ hN) (l2wp_run_lt ρ1)
    ρ2.mod_lt (by rw [← l2wp_active_mod]; exact ρ2.2.2)
  have hs12 : ρ1.1.2.1 = ρ2.1.2.1 := congrArg L2WGroup.side h
  have ho12 : l2Opp x hp plan ρ1 = l2Opp x hp plan ρ2 := congrArg L2WGroup.opp h
  have hm12 : l2Rem x hp plan ρ1 = l2Rem x hp plan ρ2 := congrArg L2WGroup.rem h
  have hq3 : ρ3.q%(x.n*x.n) = ρ1.q%(x.n*x.n) := by
    rw [hq,add_comm,Nat.add_mul_mod_self_right,Nat.mod_mod]
  refine ⟨ρ3,?_,?_,?_⟩
  · apply l2wp_groupOf_congr hW hq3 hr (hs.trans hs12.symm)
    · rw [l2Opp_congr hs hc,ho12]
    · rw [l2Rem_congr hs hc,hm12]
  · rw [l2wp_pair_eq,l2wp_pair_eq,hq3]
  · rw [l2wp_col_eq,l2wp_col_eq,hq,hc,hd,add_comm,Nat.add_mul_div_right _ _ hN,
      Nat.div_eq_of_lt (Nat.mod_lt _ hN),zero_add]

/-- Every slab: the request of another slab, same group. -/
theorem l2wp_slab (ρ : L2Req x hp plan) (s : Fin (outer x hp)) {sl : ℕ} (hsl : sl < (x.n+x.s-1)/x.s) :
    ∃ ρ' : L2Req x hp plan, l2wGroupOf x hp hn source plan hW ρ' s =
      l2wGroupOf x hp hn source plan hW ρ s ∧ ρ'.col = (sl,ρ.col.2) := by
  have hN := l2wp_N2_pos hn
  obtain ⟨ρ3,hq,hr,hc,hs,hd⟩ := l2wp_mk (plan := plan) sl (ρ.q%(x.n*x.n)) ρ.run
    (ρ.1.1%l2Copies x hp plan) ρ.1.2.1 ρ.1.2.2 hsl (Nat.mod_lt _ hN) (l2wp_run_lt ρ)
    ρ.mod_lt (by rw [← l2wp_active_mod]; exact ρ.2.2)
  have hq3 : ρ3.q%(x.n*x.n) = ρ.q%(x.n*x.n) := by
    rw [hq,add_comm,Nat.add_mul_mod_self_right,Nat.mod_mod]
  refine ⟨ρ3,l2wGroupOf_congr hW hq3 hr hs hc s,?_⟩
  rw [l2wp_col_eq,l2wp_col_eq,hq,hc,hd,add_comm,Nat.add_mul_div_right _ _ hN,
    Nat.div_eq_of_lt (Nat.mod_lt _ hN),zero_add]

end Req

/-! ## Slots of a good plan -/

section Slots

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))}

/-- A slot is determined by its group, row and column. -/
theorem l2wp_slot_unique (h : L2WPlanGood x hp hn source plan hW D) (e e' : L2WSlot x hp D)
    (hg : D[e.1].grp = D[e'.1].grp) (hr : D[e.1].rows[e.2.1] = D[e'.1].rows[e'.2.1])
    (hc : D[e.1].cols[e.2.2] = D[e'.1].cols[e'.2.2]) : e = e' := by
  obtain ⟨ρ,s,-,h1,h2,h3⟩ := h.2.1 e
  obtain ⟨u,-,hu⟩ := h.1 ρ s
  rw [hu e ⟨h1,h2,h3⟩,hu e' ⟨hg.symm.trans h1,hr.symm.trans h2,hc.symm.trans h3⟩]

theorem l2wp_same_job (h : L2WPlanGood x hp hn source plan hW D) (i j : Fin D.length)
    (hg : D[i].grp = D[j].grp) (hr : D[i].rows = D[j].rows) (hc : D[i].cols = D[j].cols) : i = j := by
  have hri := (h.2.2.1 i).2.1
  have hci := (h.2.2.1 i).2.2.2.1
  have hrj := (h.2.2.1 j).2.1
  have hcj := (h.2.2.1 j).2.2.2.1
  have := l2wp_slot_unique h ⟨i,⟨0,hri⟩,⟨0,hci⟩⟩ ⟨j,⟨0,hrj⟩,⟨0,hcj⟩⟩ hg
    (List.getElem_of_eq hr _) (List.getElem_of_eq hc _)
  exact congrArg Sigma.fst this

theorem l2wp_rows_nodup (h : L2WPlanGood x hp hn source plan hW D) (j : Fin D.length) :
    D[j].rows.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro a a' haa
  have hcj := (h.2.2.1 j).2.2.2.1
  have := l2wp_slot_unique h ⟨j,a,⟨0,hcj⟩⟩ ⟨j,a',⟨0,hcj⟩⟩ rfl haa rfl
  simp only [Sigma.mk.inj_iff,heq_eq_eq,Prod.mk.injEq,true_and] at this
  exact this.1

theorem l2wp_cols_nodup (h : L2WPlanGood x hp hn source plan hW D) (j : Fin D.length) :
    D[j].cols.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro b b' hbb
  have hrj := (h.2.2.1 j).2.1
  have := l2wp_slot_unique h ⟨j,⟨0,hrj⟩,b⟩ ⟨j,⟨0,hrj⟩,b'⟩ rfl rfl hbb
  simp only [Sigma.mk.inj_iff,heq_eq_eq,Prod.mk.injEq,true_and] at this
  exact this

theorem l2wp_mem_rows {g : L2WGroup (mid x hp) (outer x hp)} {r : ℕ} :
    r ∈ l2wGroupRows D g ↔ ∃ j : Fin D.length, D[j].grp = g ∧ r ∈ D[j].rows := by
  simp only [l2wGroupRows,List.mem_toFinset,List.mem_flatMap,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨J,⟨hJ,hg⟩,hr⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hJ
    exact ⟨⟨i,hi⟩,hg,hr⟩
  · rintro ⟨j,hg,hr⟩
    exact ⟨D[j],⟨List.getElem_mem _,hg⟩,hr⟩

theorem l2wp_mem_cols {g : L2WGroup (mid x hp) (outer x hp)} {c : ℕ × ℕ × ℕ} :
    c ∈ l2wGroupCols D g ↔ ∃ j : Fin D.length, D[j].grp = g ∧ c ∈ D[j].cols := by
  simp only [l2wGroupCols,List.mem_toFinset,List.mem_flatMap,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨J,⟨hJ,hg⟩,hc⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hJ
    exact ⟨⟨i,hi⟩,hg,hc⟩
  · rintro ⟨j,hg,hc⟩
    exact ⟨D[j],⟨List.getElem_mem _,hg⟩,hc⟩

theorem l2wp_mem_groups {g : L2WGroup (mid x hp) (outer x hp)} :
    g ∈ l2wGroupsOf D ↔ ∃ j : Fin D.length, D[j].grp = g := by
  simp only [l2wGroupsOf,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨J,hJ,hg⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hJ
    exact ⟨⟨i,hi⟩,hg⟩
  · rintro ⟨j,hg⟩
    exact ⟨D[j],List.getElem_mem _,hg⟩

/-- (product) Every row of a group meets every column of it in a slot. -/
theorem l2wp_product (h : L2WPlanGood x hp hn source plan hW D) {g : L2WGroup (mid x hp) (outer x hp)}
    {r : ℕ} {c : ℕ × ℕ × ℕ} (hr : r ∈ l2wGroupRows D g) (hc : c ∈ l2wGroupCols D g) :
    ∃ e : L2WSlot x hp D, D[e.1].grp = g ∧ D[e.1].rows[e.2.1] = r ∧ D[e.1].cols[e.2.2] = c := by
  obtain ⟨i,hgi,hri⟩ := l2wp_mem_rows.mp hr
  obtain ⟨j,hgj,hcj⟩ := l2wp_mem_cols.mp hc
  obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp hri
  obtain ⟨b,hb,rfl⟩ := List.mem_iff_getElem.mp hcj
  obtain ⟨ρ1,s1,-,g1,r1,-⟩ := h.2.1 ⟨i,⟨a,ha⟩,⟨0,(h.2.2.1 i).2.2.2.1⟩⟩
  obtain ⟨ρ2,s2,-,g2,-,c2⟩ := h.2.1 ⟨j,⟨0,(h.2.2.1 j).2.1⟩,⟨b,hb⟩⟩
  have h12 := g1.symm.trans (hgi.trans (hgj.symm.trans g2))
  have hs : s1 = s2 := Fin.ext (congrArg L2WGroup.start h12)
  subst hs
  obtain ⟨ρ3,g3,p3,c3⟩ := l2wp_mix hW h12
  obtain ⟨e,⟨ge,re,ce⟩,-⟩ := h.1 ρ3 s1
  exact ⟨e,ge.trans (g3.trans (g1.symm.trans hgi)),re.trans (p3.trans r1.symm),
    ce.trans (c3.trans c2.symm)⟩

/-- Every group has all slabs among its columns. -/
theorem l2wp_slabs_le_cols (h : L2WPlanGood x hp hn source plan hW D)
    {g : L2WGroup (mid x hp) (outer x hp)} (hg : g ∈ l2wGroupsOf D) :
    (x.n+x.s-1)/x.s ≤ (l2wGroupCols D g).card := by
  obtain ⟨j,hgj⟩ := l2wp_mem_groups.mp hg
  obtain ⟨ρ,s,-,g1,-,-⟩ := h.2.1 ⟨j,⟨0,(h.2.2.1 j).2.1⟩,⟨0,(h.2.2.1 j).2.2.2.1⟩⟩
  calc (x.n+x.s-1)/x.s = ((Finset.range ((x.n+x.s-1)/x.s)).image fun sl => (sl,ρ.col.2)).card := by
        rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1),Finset.card_range]
    _ ≤ _ := Finset.card_le_card (by
        intro c hc
        obtain ⟨sl,hsl,rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨ρ',g',c'⟩ := l2wp_slab hW ρ s (Finset.mem_range.mp hsl)
        obtain ⟨e',⟨ge,-,ce⟩,-⟩ := h.1 ρ' s
        refine l2wp_mem_cols.mpr ⟨e'.1,ge.trans (g'.trans (g1.symm.trans hgj)),?_⟩
        rw [← c',← ce]
        exact List.getElem_mem _)

/-! ## The grid bound -/

/-- Pairwise disjoint row lists of a group fill at most its rows. -/
theorem l2wp_rows_sum_le (h : L2WPlanGood x hp hn source plan hW D) (g : L2WGroup (mid x hp) (outer x hp))
    (P : Finset (Fin D.length)) (hP : ∀ j ∈ P, D[j].grp = g)
    (hdis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → D[i].rows.Disjoint D[j].rows) :
    ∑ j ∈ P, D[j].rows.length ≤ (l2wGroupRows D g).card := by
  calc ∑ j ∈ P, D[j].rows.length = ∑ j ∈ P, D[j].rows.toFinset.card :=
        Finset.sum_congr rfl fun j _ => (List.toFinset_card_of_nodup (l2wp_rows_nodup h j)).symm
    _ = (P.biUnion fun j => D[j].rows.toFinset).card := by
        rw [Finset.card_biUnion]
        intro i hi j hj hij
        rw [Function.onFun,Finset.disjoint_left]
        intro r hr1 hr2
        exact hdis i hi j hj hij (List.mem_toFinset.mp hr1) (List.mem_toFinset.mp hr2)
    _ ≤ _ := by
        apply Finset.card_le_card
        intro r hr
        obtain ⟨j,hj,hr⟩ := Finset.mem_biUnion.mp hr
        exact l2wp_mem_rows.mpr ⟨j,hP j hj,List.mem_toFinset.mp hr⟩

theorem l2wp_cols_sum_le (h : L2WPlanGood x hp hn source plan hW D) (g : L2WGroup (mid x hp) (outer x hp))
    (P : Finset (Fin D.length)) (hP : ∀ j ∈ P, D[j].grp = g)
    (hdis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → D[i].cols.Disjoint D[j].cols) :
    ∑ j ∈ P, D[j].cols.length ≤ (l2wGroupCols D g).card := by
  calc ∑ j ∈ P, D[j].cols.length = ∑ j ∈ P, D[j].cols.toFinset.card :=
        Finset.sum_congr rfl fun j _ => (List.toFinset_card_of_nodup (l2wp_cols_nodup h j)).symm
    _ = (P.biUnion fun j => D[j].cols.toFinset).card := by
        rw [Finset.card_biUnion]
        intro i hi j hj hij
        rw [Function.onFun,Finset.disjoint_left]
        intro r hr1 hr2
        exact hdis i hi j hj hij (List.mem_toFinset.mp hr1) (List.mem_toFinset.mp hr2)
    _ ≤ _ := by
        apply Finset.card_le_card
        intro r hr
        obtain ⟨j,hj,hr⟩ := Finset.mem_biUnion.mp hr
        exact l2wp_mem_cols.mpr ⟨j,hP j hj,List.mem_toFinset.mp hr⟩

/-- Per-job arithmetic of the grid bound. -/
theorem l2wp_job_arith {ρ ι κ a b : ℕ} (hιρ : ι ≤ ρ) (hρκ : ρ ≤ κ) (ha : a ≤ ρ) (hb : b ≤ κ)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) :
    ρ*ι+ι*κ+a+b ≤ 4*(a*b)+(if b < κ then 2*κ*a else 0)+(if a < ρ then 2*ι*b else 0)+
      (if a < ρ ∧ b < κ then 2*ι*κ else 0) := by
  have hab : a+b ≤ 2*(a*b) := by nlinarith
  have h1 : ρ*ι ≤ κ*ι := Nat.mul_le_mul_right _ hρκ
  have h2 : ι*κ ≤ ρ*κ := Nat.mul_le_mul_right _ hιρ
  have h3 : κ*ι ≤ κ*ρ := Nat.mul_le_mul_left _ hιρ
  by_cases ca : a < ρ <;> by_cases cb : b < κ <;> simp only [ca,cb,and_self,and_true,and_false,
    ite_true,ite_false]
  · nlinarith
  · obtain rfl : b = κ := by omega
    nlinarith
  · obtain rfl : a = ρ := by omega
    nlinarith
  · obtain rfl : a = ρ := by omega
    obtain rfl : b = κ := by omega
    nlinarith

/-- The grid bound of one group. -/
theorem l2wp_group_le (h : L2WPlanGood x hp hn source plan hW D) (g : L2WGroup (mid x hp) (outer x hp))
    (hWide : l2wAction.cols^(l2wDepth x hp hW g) ≤ (l2wGroupCols D g).card) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin D.length => D[j].grp = g), l2wPanelWork D[j] ≤
      8*l2wAction.inner*(∑ j ∈ Finset.univ.filter (fun j : Fin D.length => D[j].grp = g),
        D[j].rows.length*D[j].cols.length+(l2wGroupCols D g).card*l2wInner x hp hW g) := by
  set J := Finset.univ.filter (fun j : Fin D.length => D[j].grp = g) with hJ
  set d := l2wDepth x hp hW g
  set ρ := l2wAction.rows^d
  set ι := l2wAction.inner^d
  set κ := l2wAction.cols^d
  set A := l2wAction.inner
  set I := l2wInner x hp hW g
  set R := (l2wGroupRows D g).card
  set C := (l2wGroupCols D g).card
  set E := ∑ j ∈ J, D[j].rows.length*D[j].cols.length
  have hgJ : ∀ j ∈ J, D[j].grp = g := fun j hj => (Finset.mem_filter.mp hj).2
  have hdep : ∀ j ∈ J, D[j].depth = d := fun j hj => by
    rw [(h.2.2.1 j).1,hgJ j hj]
  have hιρ : ι ≤ ρ := l2wp_inner_le_rows d
  have hρκ : ρ ≤ κ := l2wp_rows_le_cols d
  have hjob : ∀ j ∈ J, l2wPanelWork D[j] ≤ 4*(D[j].rows.length*D[j].cols.length)+
      (if D[j].cols.length < κ then 2*κ*D[j].rows.length else 0)+
      (if D[j].rows.length < ρ then 2*ι*D[j].cols.length else 0)+
      (if D[j].rows.length < ρ ∧ D[j].cols.length < κ then 2*ι*κ else 0) := by
    intro j hj
    obtain ⟨-,ha1,ha,hb1,hb⟩ := h.2.2.1 j
    rw [hdep j hj] at ha hb
    unfold l2wPanelWork
    rw [hdep j hj,mul_pow,mul_pow]
    exact l2wp_job_arith hιρ hρκ ha hb ha1 hb1
  have hpart : ∀ i ∈ J, ∀ j ∈ J,
      (D[i].cols.length < κ → D[j].cols.length < κ → D[i].cols = D[j].cols) ∧
      (D[i].rows.length < ρ → D[j].rows.length < ρ → D[i].rows = D[j].rows) := by
    intro i hi j hj
    obtain ⟨-,-,hr,hc⟩ := h.2.2.2 i j ((hgJ i hi).trans (hgJ j hj).symm)
    rw [hdep i hi,hdep j hj] at hr hc
    exact ⟨hc,hr⟩
  have hS1 : ∑ j ∈ J, (if D[j].cols.length < κ then 2*κ*D[j].rows.length else 0) ≤ 2*κ*R := by
    rw [← Finset.sum_filter,← Finset.mul_sum]
    apply Nat.mul_le_mul_left
    apply l2wp_rows_sum_le h g _ (fun j hj => hgJ j (Finset.mem_filter.mp hj).1)
    intro i hi j hj hij
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    have hc := (hpart i hi j hj).1 hi' hj'
    rcases (h.2.2.2 i j ((hgJ i hi).trans (hgJ j hj).symm)).1 with hr|hr
    · exact absurd (l2wp_same_job h i j ((hgJ i hi).trans (hgJ j hj).symm) hr hc) hij
    · exact hr
  have hS2 : ∑ j ∈ J, (if D[j].rows.length < ρ then 2*ι*D[j].cols.length else 0) ≤ 2*ι*C := by
    rw [← Finset.sum_filter,← Finset.mul_sum]
    apply Nat.mul_le_mul_left
    apply l2wp_cols_sum_le h g _ (fun j hj => hgJ j (Finset.mem_filter.mp hj).1)
    intro i hi j hj hij
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    have hr := (hpart i hi j hj).2 hi' hj'
    rcases (h.2.2.2 i j ((hgJ i hi).trans (hgJ j hj).symm)).2.1 with hc|hc
    · exact absurd (l2wp_same_job h i j ((hgJ i hi).trans (hgJ j hj).symm) hr hc) hij
    · exact hc
  have hS3 : ∑ j ∈ J, (if D[j].rows.length < ρ ∧ D[j].cols.length < κ then 2*ι*κ else 0) ≤
      2*ι*κ := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    have : (J.filter fun j => D[j].rows.length < ρ ∧ D[j].cols.length < κ).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      obtain ⟨hi,hi1,hi2⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj,hj1,hj2⟩ := Finset.mem_filter.mp hj
      exact l2wp_same_job h i j ((hgJ i hi).trans (hgJ j hj).symm) ((hpart i hi j hj).2 hi1 hj1)
        ((hpart i hi j hj).1 hi2 hj2)
    calc _ ≤ 1*(2*ι*κ) := Nat.mul_le_mul_right _ this
      _ = _ := one_mul _
  have hRC : R*C ≤ E := by
    have hE : E = (J.sigma fun j => (Finset.univ :
        Finset (Fin D[j].rows.length × Fin D[j].cols.length))).card := by
      rw [Finset.card_sigma]
      simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,E]
    rw [hE,← Finset.card_product]
    apply Finset.card_le_card_of_surjOn
      (fun e : L2WSlot x hp D => (D[e.1].rows[e.2.1],D[e.1].cols[e.2.2]))
    rintro ⟨r,c⟩ hrc
    obtain ⟨hr,hc⟩ := Finset.mem_product.mp hrc
    obtain ⟨e,hg,he1,he2⟩ := l2wp_product h hr hc
    refine ⟨e,?_,?_⟩
    · simp only [Finset.coe_sigma,Set.mem_sigma_iff,Finset.mem_coe,Finset.mem_univ,and_true]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
    · simp only [he1,he2]
  have hι : ι ≤ A*I := l2wp_innerPow_le g
  have hA : 1 ≤ A := le_trans (by norm_num) l2wp_inner_two
  have hI : 1 ≤ I := l2wp_inner_pos g
  have hκC : κ ≤ C := hWide
  have hsum : ∑ j ∈ J, l2wPanelWork D[j] ≤ 4*E+2*κ*R+2*ι*C+2*ι*κ := by
    calc ∑ j ∈ J, l2wPanelWork D[j] ≤ ∑ j ∈ J, (4*(D[j].rows.length*D[j].cols.length)+
          (if D[j].cols.length < κ then 2*κ*D[j].rows.length else 0)+
          (if D[j].rows.length < ρ then 2*ι*D[j].cols.length else 0)+
          (if D[j].rows.length < ρ ∧ D[j].cols.length < κ then 2*ι*κ else 0)) :=
          Finset.sum_le_sum hjob
      _ = 4*E+∑ j ∈ J, (if D[j].cols.length < κ then 2*κ*D[j].rows.length else 0)+
          ∑ j ∈ J, (if D[j].rows.length < ρ then 2*ι*D[j].cols.length else 0)+
          ∑ j ∈ J, (if D[j].rows.length < ρ ∧ D[j].cols.length < κ then 2*ι*κ else 0) := by
          rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ _ := by linarith [hS1,hS2,hS3]
  have h1 : κ*R ≤ R*C := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hκC
  have h2 : ι*C ≤ A*I*C := Nat.mul_le_mul_right _ hι
  have h3 : ι*κ ≤ A*I*C := Nat.mul_le_mul hι hκC
  have h4 : E ≤ A*E := Nat.le_mul_of_pos_left _ hA
  have e8 : 8*A*(E+C*I) = 8*(A*E)+8*(A*I*C) := by ring
  calc ∑ j ∈ J, l2wPanelWork D[j] ≤ 4*E+2*κ*R+2*ι*C+2*ι*κ := hsum
    _ ≤ 8*A*(E+C*I) := by
        have k1 : 2*κ*R ≤ 2*E := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (h1.trans hRC)
        have k2 : 2*ι*C ≤ 2*(A*I*C) := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 h2
        have k3 : 2*ι*κ ≤ 2*(A*I*C) := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 h3
        rw [e8]; omega

theorem l2wp_grid_le (h : L2WPlanGood x hp hn source plan hW D)
    (hWide : ∀ g ∈ l2wGroupsOf D, l2wAction.cols^(l2wDepth x hp hW g) ≤ (l2wGroupCols D g).card) :
    (D.map l2wPanelWork).sum ≤ 8*l2wAction.inner*(l2wEntries D+
      ∑ g ∈ l2wGroupsOf D, (l2wGroupCols D g).card*l2wInner x hp hW g) := by
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin D.length)), D[j].grp ∈ l2wGroupsOf D :=
    fun j _ => l2wp_mem_groups.mpr ⟨j,rfl⟩
  have hE : l2wEntries D = ∑ g ∈ l2wGroupsOf D, ∑ j ∈ Finset.univ.filter
      (fun j : Fin D.length => D[j].grp = g), D[j].rows.length*D[j].cols.length := by
    unfold l2wEntries
    rw [l2wp_sum_map,Finset.sum_fiberwise_of_maps_to hmaps]
  rw [l2wp_sum_map,← Finset.sum_fiberwise_of_maps_to hmaps,hE,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun g hg => l2wp_group_le h g (hWide g hg)

theorem l2w_grid_le_done : type_of% @l2w_grid_le := by
  intro x _ hp hn source plan _ hW D h hWide
  exact l2wp_grid_le h hWide

end Slots

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2w_grid_le_done

end

/-! ### merged from `FrontierL2_Build_BKDirMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, bank keys, dir: the bounds

* every word of a column key of a good plan is below `l2bkKmax` (`l2bk_key_lt`);
* `l2bkKmax ≤ 40·l2wBankWork` as soon as there is a request (`l2bk_kmax_le_work`): the key code
  `< 16^k` is paid by `12^{M+k}·good` (`good ≥ (81/1024)·C(M+k,M) ≥ 2^M/13`);
* `l2bkKmax` is polynomial under `PlanGood` (`l2bk_kmax_poly`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The band count of `l2wBankWork`. -/
def l2bkBands (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  x.n*oracleUnitSide x.p/selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))+1

/-- A bound on every word of a column key. -/
def l2bkKmax (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) : ℕ :=
  l2bkBands x hp+2^(mid x hp+outer x hp)+runs x hp+mid x hp+outer x hp+16^(outer x hp)+
    (x.n+x.s-1)/x.s+l2Copies x hp plan+selectorLowFullFoldCutoff (mid x hp)+2

section Key

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2bk_geom_lt (ρ : L2Req x hp plan) :
    (l2wGeom x hp hn source plan ρ).1 < l2bkBands x hp ∧
      (l2wGeom x hp hn source plan ρ).2.1 < l2bkBands x hp := by
  unfold l2wGeom l2bkBands
  dsimp only
  exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (Fin.isLt _).le),
    Nat.lt_succ_of_le (Nat.div_le_div_right (Fin.isLt _).le)⟩

theorem l2bk_col_lt (ρ : L2Req x hp plan) :
    ρ.col.1 < (x.n+x.s-1)/x.s ∧ ρ.col.2.1 < l2Copies x hp plan ∧
      ρ.col.2.2 < selectorLowFullFoldCutoff (mid x hp) := by
  refine ⟨?_,ρ.mod_lt,?_⟩
  · have h := l2wp_q_lt ρ
    change ρ.q/(x.n*x.n) < _
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
  · have h := ρ.2.2
    change ρ.1.2.2 < _
    unfold l2Active at h
    omega

theorem l2bk_two_le_kmax : 2 ≤ l2bkKmax x hp plan := by
  unfold l2bkKmax; exact Nat.le_add_left _ _

theorem l2bk_key_lt [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (D : List (L2WJob (mid x hp) (outer x hp))) (hG : L2WPlanGood x hp hn source plan hW D)
    (j : Fin D.length) (v : ℕ) (hv : v < D[j].cols.length) :
    ∀ z ∈ l2wbColKey D[j] v, 0 ≤ z ∧ z < l2bkKmax x hp plan := by
  have hr0 : 0 < D[j].rows.length := (hG.2.2.1 j).2.1
  obtain ⟨ρ,s,-,e2,-,e4⟩ := hG.2.1 ⟨j,(⟨0,hr0⟩,⟨v,hv⟩)⟩
  dsimp only at e2 e4
  simp only [Fin.getElem_fin] at e2 e4
  have hK := l2bk_two_le_kmax (x := x) (hp := hp) (plan := plan)
  obtain ⟨g1,g2⟩ := l2bk_geom_lt (hn := hn) (source := source) ρ
  obtain ⟨c1,c2,c3⟩ := l2bk_col_lt ρ
  have hrun := l2wp_run_lt ρ
  have hm1 := siteMask_lt' (l2wGroupOf x hp hn source plan hW ρ s).blockL
  have hm2 := siteMask_lt' (l2wGroupOf x hp hn source plan hW ρ s).blockR
  have hkc := l2wKeyCode_lt' (l2wGroupOf x hp hn source plan hW ρ s).key
  have h16 : 4^(outer x hp+outer x hp) = 16^(outer x hp) := by
    rw [← two_mul,pow_mul]; norm_num
  rw [h16] at hkc
  have hrem : l2Rem x hp plan ρ ≤ mid x hp := by
    unfold l2Rem; have := Nat.div_le_self (mid x hp) 2; omega
  have hs := s.isLt
  unfold l2wbColKey
  have hv' : v < D[j.val].cols.length := hv
  simp only [Fin.getElem_fin]
  rw [List.getD_eq_getElem _ _ hv',e2,e4]
  have hKdef : l2bkKmax x hp plan = l2bkBands x hp+2^(mid x hp+outer x hp)+runs x hp+mid x hp+
      outer x hp+16^(outer x hp)+(x.n+x.s-1)/x.s+l2Copies x hp plan+
      selectorLowFullFoldCutoff (mid x hp)+2 := rfl
  intro z hz
  simp only [l2wGroupWords,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
    or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals (try constructor) <;> (try positivity)
  all_goals (try (split_ifs <;> omega))
  all_goals (simp only [l2wGroupOf] at * ; push_cast; omega)

end Key

/-! ## The work bound -/

theorem l2bk_four_pow_le {M K : ℕ} (hK : K ≤ 10*M+1) : 4^K ≤ 2*3^K*24^M := by
  obtain ⟨J,hJ⟩ : ∃ J, K+J = 10*M+1 := ⟨10*M+1-K,by omega⟩
  have h1 : 4^K*3^J ≤ 4^K*4^J := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) J)
  have h2 : 4^K*4^J = 4*(4^10)^M := by rw [← pow_add,hJ,← pow_mul,pow_succ]; ring
  have h3 : (4^10)^M ≤ (3^10*24)^M := Nat.pow_le_pow_left (by norm_num) M
  have h4 : 2*3^K*24^M*3^J = 6*(3^10*24)^M := by
    rw [mul_pow,← pow_mul]
    have : 3^K*3^J = 3*3^(10*M) := by rw [← pow_add,hJ,pow_succ]; ring
    calc 2*3^K*24^M*3^J = 2*(3^K*3^J)*24^M := by ring
      _ = _ := by rw [this]; ring
  have h5 : 4^K*3^J ≤ 2*3^K*24^M*3^J := by omega
  exact Nat.le_of_mul_le_mul_right h5 (by positivity)

theorem l2bk_two_pow_le_choose (M : ℕ) : 2^M ≤ (2*M).choose M := by
  rcases Nat.eq_zero_or_pos M with rfl|hM
  · simp
  have h := Nat.four_pow_le_two_mul_self_mul_centralBinom M hM
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h2 : 2*M ≤ 2^M := by
    have := Nat.lt_two_pow_self (n := M-1)
    have e : 2^M = 2*2^(M-1) := by rw [← pow_succ']; congr 1; omega
    omega
  have h4 : 4^M = 2^M*2^M := by rw [← mul_pow]; norm_num
  rw [h4] at h
  have := Nat.mul_le_mul_right ((2*M).choose M) h2
  exact Nat.le_of_mul_le_mul_left (h.trans this) (by positivity)

theorem l2bk_outer_bounds (x : OracleInst) (hp : 0 < x.p) :
    mid x hp ≤ outer x hp ∧ outer x hp ≤ 10*mid x hp+1 := by
  have hc := l2wb_ceil_le (mid x hp)
  have hl := Nat.le_ceil ((10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ))
  have h2 : 2*mid x hp ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
    have : ((2*mid x hp : ℕ) : ℝ) ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
      push_cast
      have : (0 : ℝ) ≤ mid x hp := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  change mid x hp ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊-mid x hp ∧
    ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊-mid x hp ≤ 10*mid x hp+1
  omega

theorem l2bk_copies_eq (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) :
    l2Copies x hp plan = lowChannelCount (mid x hp)*(plan.shiftsL.length*plan.shiftsR.length) := by
  unfold l2Copies selectorLowChannelCardPrefix lowChannelCount
  congr 2
  simp [LowRunSite,two_mul]

theorem l2bk_good_pos (M k : ℕ) :
    1 ≤ (selectorPhysicalGoodCatalog M k).card ∧
      (M+k).choose M ≤ 13*(selectorPhysicalGoodCatalog M k).card := by
  have h := selectorPhysicalGoodCatalog_density M k
  have hc : 1 ≤ (M+k).choose M := Nat.choose_pos (by omega)
  have hcR : (1 : ℝ) ≤ ((M+k).choose M : ℕ) := by exact_mod_cast hc
  constructor
  · have : (0 : ℝ) < (selectorPhysicalGoodCatalog M k).card := by linarith
    exact_mod_cast this
  · have : (((M+k).choose M : ℕ) : ℝ) ≤ 13*((selectorPhysicalGoodCatalog M k).card : ℝ) := by linarith
    exact_mod_cast this

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp} in
/-- (work) With a request, every key word bound is paid by the bank work. -/
theorem l2bk_kmax_le_work (ρ : L2Req x hp plan) : l2bkKmax x hp plan ≤ 40*l2wBankWork x hp plan := by
  have hW0 : (l2bkBands x hp)^2*((x.n+x.s-1)/x.s)*runs x hp*(plan.shiftsL.length*plan.shiftsR.length)*2*
      (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card^2*
      (12^(mid x hp+outer x hp)*(2*(mid x hp+outer x hp)+1)) ≤ l2wBankWork x hp plan := by
    unfold l2wBankWork l2bkBands
    dsimp only
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  set M := mid x hp with hM
  set K := outer x hp with hKd
  set good := (selectorPhysicalGoodCatalog M K).card with hgood
  set sh := plan.shiftsL.length*plan.shiftsR.length with hsh
  set bands := l2bkBands x hp with hbands
  set slabs := (x.n+x.s-1)/x.s with hslabs
  set cells := bands^2*slabs*runs x hp*sh*2*good^2 with hcells
  set root := 12^(M+K)*(2*(M+K)+1) with hroot
  have hW : cells*root ≤ l2wBankWork x hp plan := hW0
  obtain ⟨hg1,hg13⟩ := l2bk_good_pos M K
  have hsl : 1 ≤ slabs := by
    have := l2wp_q_lt ρ
    rcases Nat.eq_zero_or_pos slabs with h|h
    · rw [← hslabs,h] at this; simp at this
    · exact h
  have hcp := ρ.copies_pos
  have hsh1 : 1 ≤ sh := by
    rw [l2bk_copies_eq] at hcp
    rcases Nat.eq_zero_or_pos sh with h|h
    · rw [← hsh,h] at hcp; simp at hcp
    · exact h
  have hb1 : 1 ≤ bands := by show 1 ≤ l2bkBands x hp; unfold l2bkBands; exact Nat.le_add_left _ _
  have hruns : runs x hp = 2*(M+K)+1 := rfl
  -- cells dominate each factor
  have hb2 : bands ≤ bands^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hb1
  have hg2 : good ≤ good^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hg1
  have hcellsGe : bands*slabs*sh*good ≤ cells := by
    rw [hcells]
    have : bands*slabs*sh*good*1 ≤ bands^2*slabs*(runs x hp)*sh*2*good^2 := by
      have hr : 1 ≤ runs x hp := by omega
      calc bands*slabs*sh*good*1 ≤ bands^2*slabs*sh*good^2*(runs x hp*2) := by
            apply Nat.mul_le_mul
            · apply Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb2 le_rfl) le_rfl) hg2
            · omega
        _ = _ := by ring
    simpa using this
  have hp1 : 1 ≤ bands*slabs*sh*good := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb1 hsl) hsh1) hg1
  have hc1 : 1 ≤ cells := hp1.trans hcellsGe
  have hbandsC : bands ≤ cells := by
    have : bands*1*1*1 ≤ bands*slabs*sh*good := by gcongr <;> omega
    omega
  have hslabsC : slabs ≤ cells := by
    have : 1*slabs*1*1 ≤ bands*slabs*sh*good := by gcongr <;> omega
    omega
  have hshC : sh ≤ cells := by
    have : 1*1*sh*1 ≤ bands*slabs*sh*good := by gcongr <;> omega
    omega
  have hgoodC : good ≤ cells := by
    have : 1*1*1*good ≤ bands*slabs*sh*good := by gcongr <;> omega
    omega
  have h12 : 12^(M+K) ≤ root := by rw [hroot]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hrunsR : runs x hp ≤ root := by
    rw [hroot,hruns]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hr1 : 1 ≤ root := le_trans (Nat.one_le_pow _ _ (by norm_num)) h12
  have hCR : cells ≤ cells*root := Nat.le_mul_of_pos_right _ hr1
  have hRC : root ≤ cells*root := Nat.le_mul_of_pos_left _ hc1
  have h2 : 2^(M+K) ≤ 12^(M+K) := Nat.pow_le_pow_left (by norm_num) _
  have hMK : M+K < 2^(M+K) := Nat.lt_two_pow_self
  -- the key code
  obtain ⟨hMK1,hMK2⟩ := l2bk_outer_bounds x hp
  have h16 : 16^K ≤ 26*root*cells := by
    have a1 := l2bk_four_pow_le hMK2
    have a2 := l2bk_two_pow_le_choose M
    have a3 : (2*M).choose M ≤ (M+K).choose M := Nat.choose_le_choose M (by omega)
    have e1 : 16^K = 4^K*4^K := by rw [← mul_pow]; norm_num
    have e2 : 12^(M+K) = 12^M*(3^K*4^K) := by rw [pow_add,← mul_pow]; norm_num
    have e3 : 24^M = 12^M*2^M := by rw [← mul_pow]; norm_num
    have b1 : 16^K ≤ 2*12^(M+K)*2^M := by
      rw [e1,e2]
      calc 4^K*4^K ≤ (2*3^K*24^M)*4^K := Nat.mul_le_mul_right _ a1
        _ = 2*(12^M*(3^K*4^K))*2^M := by rw [e3]; ring
    have b2 : 2^M ≤ 13*good := (a2.trans a3).trans hg13
    calc 16^K ≤ 2*12^(M+K)*2^M := b1
      _ ≤ 2*12^(M+K)*(13*good) := Nat.mul_le_mul_left _ b2
      _ = 26*12^(M+K)*good := by ring
      _ ≤ 26*root*cells := Nat.mul_le_mul (Nat.mul_le_mul_left _ h12) hgoodC
  have hcopies : l2Copies x hp plan ≤ root*cells := by
    rw [l2bk_copies_eq]
    have := l2wb_channelCount_le M
    have h4 : 4^M ≤ 12^(M+K) := (Nat.pow_le_pow_left (by norm_num) M).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact Nat.mul_le_mul (this.trans (h4.trans h12)) hshC
  have hcut := l2wb_cutoff_le M
  have e : l2bkKmax x hp plan = bands+2^(M+K)+runs x hp+M+K+16^K+slabs+l2Copies x hp plan+
      selectorLowFullFoldCutoff M+2 := rfl
  have hrc : root*cells = cells*root := Nat.mul_comm _ _
  have h26 : 26*root*cells = 26*(cells*root) := by ring
  rw [e]
  omega

/-! ## The polynomial bound -/

theorem l2bk_kmax_poly (pairC : ℕ) : ∃ s k : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (plan : Plan x hp), PlanGood x hp plan pairC →
    l2bkKmax x hp plan ≤ polyBound s k (foldedScratchOracleTask.pars x) := by
  refine ⟨pairC+46,20,fun x _ hp plan hG => ?_⟩
  have hpb : polyBound (pairC+46) 20 (foldedScratchOracleTask.pars x) =
      2^(pairC+46)*((x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))))^20 := by
    unfold polyBound; rw [l2wb_pars_prod]
  rw [hpb]
  generalize hP : (x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))) = P
  set M := mid x hp with hM
  set K := outer x hp with hKd
  have h4 := l2wb_pow_mid_le x hp
  rw [← hM] at h4
  have hP' : P = ((x.n+1)*(x.s+1))*((x.U+1)*(x.p+1)) := by rw [← hP]; ring
  have hP'' : P = ((x.n+1)*(x.p+1))*((x.U+1)*(x.s+1)) := by rw [← hP]; ring
  have hP3 : P = ((x.s+1)*(x.p+1))*((x.U+1)*(x.n+1)) := by rw [← hP]; ring
  have hns : (x.n+1)*(x.s+1) ≤ P := by
    rw [hP']; exact Nat.le_mul_of_pos_right ((x.n+1)*(x.s+1)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have hnp : (x.n+1)*(x.p+1) ≤ P := by
    rw [hP'']; exact Nat.le_mul_of_pos_right ((x.n+1)*(x.p+1)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have hsp : (x.s+1)*(x.p+1) ≤ P := by
    rw [hP3]; exact Nat.le_mul_of_pos_right ((x.s+1)*(x.p+1)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have hPn : x.n+1 ≤ P := le_trans (Nat.le_mul_of_pos_right (x.n+1) (Nat.succ_pos x.s)) hns
  have hP1 : 1 ≤ P := le_trans (by omega) hPn
  have hPs : x.n+x.s ≤ P := le_trans (by rw [Nat.mul_add,Nat.add_mul,Nat.add_mul]; omega) hns
  have hPnp : x.n*x.p+1 ≤ P := le_trans (by rw [Nat.mul_add,Nat.add_mul,Nat.add_mul]; omega) hnp
  have hPsp : 4*(x.s*x.p)+1 ≤ 4*P := by
    have : x.s*x.p+1 ≤ P := le_trans (by rw [Nat.mul_add,Nat.add_mul,Nat.add_mul]; omega) hsp
    omega
  set A := 4*P with hA
  have hA1 : 1 ≤ A := by omega
  have h4A : 4^M ≤ A := h4.trans hPsp
  obtain ⟨-,hK10⟩ := l2bk_outer_bounds x hp
  have hpow (a : ℕ) (ha : a ≤ 20) : A^a ≤ A^20 := Nat.pow_le_pow_right hA1 ha
  have hMA : M < A := (Nat.lt_pow_self (by norm_num : 1 < 4)).trans_le h4A
  -- each term
  have tb : l2bkBands x hp ≤ A := by
    unfold l2bkBands
    have := (oracleUnitSide_bounds hp).2.1
    have : x.n*oracleUnitSide x.p ≤ x.n*x.p := Nat.mul_le_mul_left _ this
    have := Nat.div_le_self (x.n*oracleUnitSide x.p)
      (selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)))
    omega
  have t2 : 2^(M+K) ≤ 4*A^6 := by
    have : 2^(M+K) ≤ 2^(12*M+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : 2^(12*M+2) = 4*(4^M)^6 := by
      rw [show 12*M+2 = 2+2*(6*M) by ring,pow_add,pow_mul,pow_mul,← pow_mul,
        show 6*M = M*6 by ring,pow_mul]; norm_num
    rw [e] at this
    exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4A 6))
  have tr : runs x hp ≤ 3*2^(M+K) := by
    have : M+K < 2^(M+K) := Nat.lt_two_pow_self
    show 2*(M+K)+1 ≤ _; omega
  have t16 : 16^K ≤ 16*A^20 := by
    have : 16^K ≤ 16^(10*M+1) := Nat.pow_le_pow_right (by norm_num) hK10
    have e : 16^(10*M+1) = 16*(4^M)^20 := by
      rw [pow_succ,show (16 : ℕ) = 4^2 by norm_num,← pow_mul,← pow_mul]; ring
    rw [e] at this
    exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4A 20))
  have tsl : (x.n+x.s-1)/x.s ≤ A := by
    have := Nat.div_le_self (x.n+x.s-1) x.s; omega
  have tc : l2Copies x hp plan ≤ 2^pairC*A^3 := by
    rw [l2bk_copies_eq]
    have hch := l2wb_channelCount_le M
    have hsh := hG.2.2.1
    have hlg : (Nat.log 2 x.n+1)^2 ≤ A^2 :=
      Nat.pow_le_pow_left ((l2wb_log_le x.n).trans (by omega)) 2
    have hpc : pairC ≤ 2^pairC := Nat.lt_two_pow_self.le
    calc lowChannelCount M*(plan.shiftsL.length*plan.shiftsR.length)
        ≤ A*(pairC*(Nat.log 2 x.n+1)^2) := Nat.mul_le_mul (hch.trans h4A) hsh
      _ ≤ A*(2^pairC*A^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hpc hlg)
      _ = 2^pairC*A^3 := by ring
  have tcut : selectorLowFullFoldCutoff M ≤ 3*A := by have := l2wb_cutoff_le M; omega
  have hpc1 : 1 ≤ 2^pairC := Nat.one_le_two_pow
  have hA6 := hpow 6 (by norm_num)
  have hA3 := hpow 3 (by norm_num)
  have hA1' := hpow 1 (by norm_num)
  rw [pow_one] at hA1'
  have hAP : A^20 = 4^20*P^20 := by rw [hA,mul_pow]
  have e : l2bkKmax x hp plan = l2bkBands x hp+2^(M+K)+runs x hp+M+K+16^K+(x.n+x.s-1)/x.s+
      l2Copies x hp plan+selectorLowFullFoldCutoff M+2 := rfl
  have hfin : l2bkKmax x hp plan ≤ 64*(2^pairC*A^20) := by
    rw [e]
    have : 2^pairC*A^3 ≤ 2^pairC*A^20 := Nat.mul_le_mul_left _ hA3
    have : A^20 ≤ 2^pairC*A^20 := Nat.le_mul_of_pos_left _ (by positivity)
    have : 1 ≤ A^20 := Nat.one_le_pow _ _ (by omega)
    omega
  calc l2bkKmax x hp plan ≤ 64*(2^pairC*A^20) := hfin
    _ = 2^(pairC+46)*P^20 := by
      rw [hAP,pow_add]; norm_num; ring

/-! ## The dedup scan: new entries and ranks -/

/-- The number of places `b < n` that start a run of `c` (`b = 0` or `c b ≠ c (b-1)`). -/
def l2bkNew (c : ℕ → ℕ) (n : ℕ) : ℕ := Nat.count (fun b => b = 0 ∨ c b ≠ c (b-1)) n

theorem l2bkNew_succ (c : ℕ → ℕ) (n : ℕ) :
    l2bkNew c (n+1) = l2bkNew c n+(if n = 0 ∨ c n ≠ c (n-1) then 1 else 0) := by
  unfold l2bkNew
  rw [Nat.count_succ]

theorem l2bkNew_mono (c : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : l2bkNew c a ≤ l2bkNew c b :=
  Nat.count_monotone _ h

theorem l2bkNew_one (c : ℕ → ℕ) : l2bkNew c 1 = 1 := by
  rw [l2bkNew_succ]; simp [l2bkNew]

theorem l2bkNew_pos (c : ℕ → ℕ) {n : ℕ} (h : 0 < n) : 1 ≤ l2bkNew c n :=
  (l2bkNew_one c).symm.le.trans (l2bkNew_mono c h)

/-- On a monotone stretch, two places have the same value iff they have the same count. -/
theorem l2bkNew_eq_iff (c : ℕ → ℕ) {a a' : ℕ} (haa : a ≤ a')
    (hmono : ∀ b b', a ≤ b → b ≤ b' → b' ≤ a' → c b ≤ c b') :
    l2bkNew c (a'+1) = l2bkNew c (a+1) ↔ c a' = c a := by
  induction a' with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ a' ih =>
    rcases Nat.eq_or_lt_of_le haa with rfl|hlt
    · simp
    have ih' := ih (by omega) (fun b b' h1 h2 h3 => hmono b b' h1 h2 (by omega))
    rw [l2bkNew_succ c (a'+1)]
    simp only [Nat.add_sub_cancel,Nat.succ_ne_zero,false_or]
    by_cases hc : c (a'+1) = c a'
    · rw [if_neg (not_not.mpr hc),Nat.add_zero,ih',hc]
    · rw [if_pos hc]
      have h1 := l2bkNew_mono c (show a+1 ≤ a'+1 by omega)
      have h2 : c a ≤ c a' := hmono a a' le_rfl (by omega) (by omega)
      have h3 : c a' ≤ c (a'+1) := hmono a' (a'+1) (by omega) (by omega) le_rfl
      constructor
      · intro h; omega
      · intro h; omega

/-! ## Mixed-radix codes are injective on digits below the base -/

theorem l2bk_sum_digits_inj {nb : ℕ} : ∀ (p : ℕ) (a b : ℕ → ℕ), (∀ t < p, a t < nb) → (∀ t < p, b t < nb) →
    ∑ t ∈ Finset.range p, a t*nb^t = ∑ t ∈ Finset.range p, b t*nb^t → ∀ t < p, a t = b t := by
  intro p
  induction p with
  | zero => intro a b _ _ _ t ht; omega
  | succ p ih =>
    intro a b ha hb h t ht
    rw [Finset.sum_range_succ',Finset.sum_range_succ'] at h
    simp only [pow_succ,pow_zero,mul_one] at h
    have e1 : ∀ c : ℕ → ℕ, ∑ i ∈ Finset.range p, c (i+1)*(nb^i*nb) = nb*∑ i ∈ Finset.range p, c (i+1)*nb^i := by
      intro c; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1,e1] at h
    have ha0 := ha 0 (by omega)
    have hb0 := hb 0 (by omega)
    have h0 : a 0 = b 0 := by
      have := congrArg (· % nb) h
      simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt ha0,Nat.mod_eq_of_lt hb0] at this
      exact this
    rcases t with _|t
    · exact h0
    · have hpos : 0 < nb := by omega
      rw [h0] at h
      have h' := Nat.add_right_cancel h
      have h'' := Nat.eq_of_mul_eq_mul_left hpos h'
      exact ih (fun i => a (i+1)) (fun i => b (i+1)) (fun i hi => ha _ (by omega))
        (fun i hi => hb _ (by omega)) h'' t (by omega)

theorem l2bkCode_inj {dig : ℕ → ℕ → ℕ} {nb p i i' : ℕ} (hi : ∀ t < p, dig i t < nb)
    (hi' : ∀ t < p, dig i' t < nb)
    (h : l2bkCode (fun i t => if t < p then dig i t else 0) nb p i =
      l2bkCode (fun i t => if t < p then dig i t else 0) nb p i') :
    ∀ t < p, dig i t = dig i' t := by
  intro t ht
  have := l2bk_sum_digits_inj p (fun t => if t < p then dig i t else 0)
    (fun t => if t < p then dig i' t else 0) (fun t h => by simp only [if_pos h]; exact hi t h)
    (fun t h => by simp only [if_pos h]; exact hi' t h) h t ht
  simpa [ht] using this

theorem l2bk_pairwise_mono {π : List ℕ} {f : ℕ → ℕ} (h : (π.map f).Pairwise (· ≤ ·)) {a b : ℕ}
    (hab : a ≤ b) (hb : b < π.length) : f (π.getD a 0) ≤ f (π.getD b 0) := by
  rcases Nat.eq_or_lt_of_le hab with rfl|hlt
  · exact le_rfl
  rw [List.pairwise_iff_getElem] at h
  have := h a b (by simp; omega) (by simpa using hb) hlt
  simp only [List.getElem_map] at this
  rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ hb]
  exact this

/-! ## Counting -/

theorem l2bk_cols_le_work {M k : ℕ} (J : L2WJob M k) : J.cols.length ≤ l2wPanelWork J := by
  unfold l2wPanelWork; omega

theorem l2bk_one_le_work {M k : ℕ} (J : L2WJob M k) : 1 ≤ l2wPanelWork J := by
  unfold l2wPanelWork
  obtain ⟨t,-,hr,hi,-⟩ := l2wAction_spec
  have : 1 ≤ (l2wAction.rows*l2wAction.inner)^J.depth := Nat.one_le_pow _ _ (by rw [hr,hi]; positivity)
  omega

theorem l2bk_sum_le {M k : ℕ} (D : List (L2WJob M k)) :
    D.length+(D.map fun J => J.cols.length).sum ≤ 2*(D.map l2wPanelWork).sum := by
  induction D with
  | nil => simp
  | cons J D ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have := l2bk_cols_le_work J
    have := l2bk_one_le_work J
    omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawBandsSrcWords` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw bands: the band source (part Src), word and scratch
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The scratch: three header words, the table, and the leaf's slack. -/
def l2wbvSrcScratch (pars : List ℕ) : ℕ :=
  3+16^(l2wbrMid pars+l2wbrOut pars)+6*parP pars+16

/-- The word: `n²p²·16^{M+k}` and the constants. -/
def l2wbvSrcWord (pars : List ℕ) : ℕ :=
  2*(parN pars+1)^2*(parP pars+1)^2*16^(l2wbrMid pars+l2wbrOut pars)+21000+
    11107*(l2wbrMid pars+l2wbrOut pars)

theorem l2wbvSrcWord_poly : ∃ s k : ℕ, ∀ pars, l2wbvSrcWord pars ≤ polyBound s k pars := by
  refine ⟨60,50,fun pars => ?_⟩
  have hA := l2wbr_A_le pars
  have hk := l2wbrOut_le pars
  obtain ⟨-,h16,-,hM⟩ := l2wbr_pow_bounds (l2wbrMid pars) (l2wbrOut pars) hk
  have hn := l2wbr_get_le pars 0
  have hp := l2wbr_get_le pars 3
  change parN pars+1 ≤ _ at hn
  change parP pars+1 ≤ _ at hp
  have hQ : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) hn
  unfold l2wbvSrcWord polyBound
  generalize (pars.map (·+1)).prod = Q at hA hn hp hQ ⊢
  generalize 4^(l2wbrMid pars) = A at hA h16 hM ⊢
  have hL : l2wbrMid pars+l2wbrOut pars ≤ 11*A := by omega
  have e1 : 2*(parN pars+1)^2*(parP pars+1)^2*16^(l2wbrMid pars+l2wbrOut pars) ≤ 2*Q^2*Q^2*A^22 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn 2))
      (Nat.pow_le_pow_left hp 2)) h16
  have e2 : 2*Q^2*Q^2*A^22 ≤ 2*5^22*Q^48 := by
    calc 2*Q^2*Q^2*A^22 = 2*Q^4*A^22 := by ring
      _ ≤ 2*Q^4*(5*Q^2)^22 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 22)
      _ = 2*5^22*Q^48 := by ring
  have e3 : 11107*(l2wbrMid pars+l2wbrOut pars) ≤ 610885*Q^2 := by omega
  have e5 : Q^2 ≤ Q^50 := Nat.pow_le_pow_right hQ (by norm_num)
  have e7 : Q^48 ≤ Q^50 := Nat.pow_le_pow_right hQ (by norm_num)
  have e6 : 1 ≤ Q^50 := Nat.one_le_pow _ _ hQ
  have n1 : (5 : ℕ)^22 = 2384185791015625 := by norm_num
  have n2 : (2 : ℕ)^60 = 1152921504606846976 := by norm_num
  rw [n1] at e2
  rw [n2]
  nlinarith

theorem l2wbvSrcScratch_poly : ∃ s k : ℕ, ∀ pars, l2wbvSrcScratch pars ≤ polyBound s k pars := by
  refine ⟨60,50,fun pars => ?_⟩
  have hA := l2wbr_A_le pars
  have hk := l2wbrOut_le pars
  obtain ⟨-,h16,-,hM⟩ := l2wbr_pow_bounds (l2wbrMid pars) (l2wbrOut pars) hk
  have hp := l2wbr_get_le pars 3
  change parP pars+1 ≤ _ at hp
  have hQ : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (l2wbr_get_le pars 0)
  unfold l2wbvSrcScratch polyBound
  generalize (pars.map (·+1)).prod = Q at hA hp hQ ⊢
  generalize 4^(l2wbrMid pars) = A at hA h16 hM ⊢
  have e2 : A^22 ≤ 5^22*Q^44 := by
    calc A^22 ≤ (5*Q^2)^22 := Nat.pow_le_pow_left hA 22
      _ = 5^22*Q^44 := by ring
  have e5 : Q ≤ Q^50 := by simpa using Nat.pow_le_pow_right hQ (by norm_num : 1 ≤ 50)
  have e7 : Q^44 ≤ Q^50 := Nat.pow_le_pow_right hQ (by norm_num)
  have e6 : 1 ≤ Q^50 := Nat.one_le_pow _ _ hQ
  have n1 : (5 : ℕ)^22 = 2384185791015625 := by norm_num
  have n2 : (2 : ℕ)^60 = 1152921504606846976 := by norm_num
  rw [n1] at e2
  rw [n2]
  nlinarith

theorem src_word_le (n p F : ℕ) (hF : 1 ≤ F) :
    n ≤ 2*(n+1)^2*(p+1)^2*F ∧ p ≤ 2*(n+1)^2*(p+1)^2*F ∧ n*n ≤ 2*(n+1)^2*(p+1)^2*F ∧
    F ≤ 2*(n+1)^2*(p+1)^2*F ∧ n*F ≤ 2*(n+1)^2*(p+1)^2*F ∧
    (n+1)*(F+1) ≤ 2*(n+1)^2*(p+1)^2*F ∧ 4*p+1 ≤ 2*(n+1)^2*(p+1)^2*F := by
  have hN : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hP : 1 ≤ (p+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hNP : 1 ≤ (n+1)^2*(p+1)^2 := Nat.mul_pos hN hP
  have e : 2*(n+1)^2*(p+1)^2*F = 2*((n+1)^2*(p+1)^2)*F := by ring
  rw [e]
  have hNPF : (n+1)^2*(p+1)^2 ≤ (n+1)^2*(p+1)^2*F := Nat.le_mul_of_pos_right _ hF
  have h1 : (n+1)^2 ≤ (n+1)^2*(p+1)^2 := Nat.le_mul_of_pos_right _ hP
  have h2 : (p+1)^2 ≤ (n+1)^2*(p+1)^2 := Nat.le_mul_of_pos_left _ hN
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK1bFmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`: sub-skeleton (formats and specifications)

F1b is the legacy seeded capped dictionary, relocated: seed, sweep, then a copy of the last arena
layer to `dst`. Each of the two legacy halves is a relocatable sub-part. Its prover chooses the
library (legacy bodies, all parametric, plus a short ABI adapter). The adapter reads `S`,
`count` and `offT` from `r₀`, builds its tables in the fixed header and calls the legacy entry.
The top body `h2q3k1bBody` is fixed here.

| sub-part | ABI | spec | legacy |
|---|---|---|---|
| K1b-a `seed` | `[r₀, oc, side, w]` | `H2Q3K1bSeedSpec` | `selectorHighDictionarySeedPhysicalPipeline_meets` (`selectorHighDictionarySeedPoweredBody`), its `_initialized` chain (OracleLightHighDictionarySeedBuffers.lean:265) |
| K1b-b `sweep` | `[r₀, side, w]` | `H2Q3K1bSweepSpec` | `selectorHighPreparedDictionarySchedule_meets`, `oracleLightHighSeededCappedDictionary_initialized` (its sweep half) |
| K1b-c `top` | `[r₀, oc, side, dst, w]` | `H2Q3KDictSpec` | `selectorHighDictionaryPhysicalRankedOutput` and the transport stubs |

**Workspace** `[w, w+h2Q3KColWs D)`. The header `[w, h2q3k1bArena w S)` (`16·(S+8)²` cells) holds
the sub-parts' small tables: place tables, powers, tapes, keys, the limit tables (`2·S²`) and
the context pair. Each sub-part lays out its own header, and both may reuse it. The arena
`[arena, arena+count·(S+1))` follows. Above it, `[arena+count·(S+1), w+ColWs)` is free scratch:
the sweep's rows, marks, maps and expanded (`12·count`), the seed's records, digits and map
(`(S+8)·12^L ≤ (S+8)·count`, `selectorHighDictionaryRawRows_le_cappedCount`), and the reader
scratch `h2Q3KReadWs L`. All of it fits in `64(count+1)(S+8)²`.

**Reader interface.** The seed calls the reader at `A.oper` once per raw row (`12^L ≤ count`).
The legacy seed lemmas take the reader in `Meets` form plus a per-`Exec` initialized form. The
per-`Exec` form asks for initialization on **every** memory, but `H2Q3KOperOK` only gives a
run on memories that agree with the context below `top`. So the scatter loop of the seed
(`selectorHighDictionarySeedScatterBody` / `walshWeightedReadJobBody`) is re-proved in `IEnds`
form, threading `H2Q3KOperOK` (the hint `h2Q3K1b_seed_scatter` in the plan). The reader-free legacy
procedures (raw rows, records, map, sweep) go through `IMeets.of_meets` (legacy `_meets` with
legacy `_initialized`).

**Frames.** Both sub-specs frame everything outside the workspace. A sub-part proves this with
`h2Q3K_imeets_restrict` (restricted to `w+ColWs`) for its reader-free calls and with the reader's
scratch bound (`H2Q3KOperOK`, now framed above as well) for the reader calls.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The sub-part addresses of F1b (`oper` is the reader of F1a). -/
structure H2Q3K1bAddr where
  seed : ℕ
  sweep : ℕ
  oper : ℕ

/-- The arena of the dictionary workspace at `w` (after a header of `16·(S+8)²` cells). -/
def h2q3k1bArena (w S : ℕ) : ℕ := w+16*(S+8)^2

/-- The raw operand of side `right` (the legacy `raw`). -/
def h2q3k1bRaw {L : ℕ} (right : Bool) (operand : WalshOperandWords L → ℤ) :
    ((i : Fin (L+L)) → Fin (selectorHighDictionaryRawRadix (selectorHighDictionaryHalfNormal L (!right) i))) →
      ℤ :=
  operand ∘ selectorHighDictionaryPhysicalRawWord right

open Classical in
/-- The transported ranking (over `Fin sites`). -/
def h2q3k1bRank {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (e : D.I ≃ Fin (h2QSites x hp)) :
    {base // AlignedBaseWithinCaps (h2Q3KTSites D e) D.cap base} ≃ Fin (h2Q3KTCount D e) :=
  alignedCappedBaseOffsetRank (h2Q3KTSites D e) D.cap (alignedBlockOffsets _) rfl

/-- (K1b-a) The seed at `A.seed`: arena layer `0` holds the stage-`0` values of the raw operand
over the transported sites; nothing outside the workspace changes. -/
def H2Q3K1bSeedSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1bAddr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3KObj x hp) (right : Bool)
    (operand : WalshOperandWords (mid x hp+outer x hp) → ℤ) (B : ℕ) (oc ctx fuel w : ℕ)
    (run : ℤ), o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+20 ≤ lim.depth →
    Seg mem oc [(ctx : ℤ),run] → oracleLightDenseSpan live oc 2 → o.fr₀ ≤ oc →
    H2Q3KOperOK lim P A.oper (mid x hp+outer x hp) right run ctx (oc+h2Q3KColWs o.D) fuel operand
      mem live →
    |run| ≤ lim.word → (ctx : ℤ) ≤ lim.word →
    (∀ u, |operand u| ≤ B) → (((B+1)*16^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word →
    oc+h2Q3KColWs o.D ≤ w → w+h2Q3KColWs o.D ≤ lim.space → ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.seed d [(o.r₀ : ℤ),(oc : ℤ),(if right then 1 else 0),(w : ℤ)] mem live
      (c*((o.D.count+1)*((h2QSites x hp+1)^4+fuel)))
      (fun _ μ' r' => (∀ y, (y < w ∨ w+h2Q3KColWs o.D ≤ y) → μ' y = mem y) ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' (h2q3k1bArena w (h2QSites x hp)) (h2Q3KTCount o.D o.e) ∧
        ∀ j : Fin (h2Q3KTCount o.D o.e), μ' (h2q3k1bArena w (h2QSites x hp)+j.val) =
          selectorHighDictionaryStageValue (h2Q3KTSites o.D o.e) o.D.cap
            (selectorHighDictionaryHalfNormal (mid x hp+outer x hp) (!right))
            (h2q3k1bRaw right operand) 0 ((h2q3k1bRank o.D o.e).symm j))

/-- (K1b-b) The sweep at `A.sweep`: from the stage-`0` arena layer to the canonical values in
layer `S`. It reads only the static tables (below `fr₀`, through `r₀`) and the arena. -/
def H2Q3K1bSweepSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1bAddr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (right : Bool)
    (operand : WalshOperandWords (mid x hp+outer x hp) → ℤ) (B w : ℕ),
    o.Rec Q ps lim hn source plan b hb mem₀ live₀ → Std lim → d+20 ≤ lim.depth →
    (∀ u, |operand u| ≤ B) → (((B+1)*16^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word →
    o.fr₀ ≤ w → w+h2Q3KColWs o.D ≤ lim.space → ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word →
    (∀ y < w, mem y = mem₀ y) → live₀ ⊆ live →
    oracleLightDenseSpan live (h2q3k1bArena w (h2QSites x hp)) (h2Q3KTCount o.D o.e) →
    (∀ j : Fin (h2Q3KTCount o.D o.e), mem (h2q3k1bArena w (h2QSites x hp)+j.val) =
      selectorHighDictionaryStageValue (h2Q3KTSites o.D o.e) o.D.cap
        (selectorHighDictionaryHalfNormal (mid x hp+outer x hp) (!right))
        (h2q3k1bRaw right operand) 0 ((h2q3k1bRank o.D o.e).symm j)) →
    IMeets lim P A.sweep d [(o.r₀ : ℤ),(if right then 1 else 0),(w : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => (∀ y, (y < w ∨ w+h2Q3KColWs o.D ≤ y) → μ' y = mem y) ∧ live ⊆ r' ∧
        oracleLightDenseSpan r'
          (h2q3k1bArena w (h2QSites x hp)+h2Q3KTCount o.D o.e*h2QSites x hp) (h2Q3KTCount o.D o.e) ∧
        ∀ j : Fin (h2Q3KTCount o.D o.e),
          μ' (h2q3k1bArena w (h2QSites x hp)+h2Q3KTCount o.D o.e*h2QSites x hp+j.val) =
            selectorHighDictionaryCanonicalValue
              (selectorHighDictionaryHalfNormal (mid x hp+outer x hp) (!right))
              (h2q3k1bRaw right operand) Finset.univ ((h2q3k1bRank o.D o.e).symm j).val)

/-- The F1b top body (locals `0 r₀, 1 oc, 2 side, 3 dst, 4 w`): seed, sweep, then
`dst+j := arena[count·S+j]` for `j < count`. -/
def h2q3k1bBody (pSeed pSweep : ℕ) : Stmt :=
  .call pSeed [v 0, v 1, v 2, v 4] 5 ;;
  .call pSweep [v 0, v 2, v 4] 5 ;;
  .set 5 (M (v 0 +' k 1)) ;; .set 5 (M (v 5 +' k 2)) ;; .set 5 (M (v 5 +' k 0)) ;;
  .set 6 (M (v 0 +' k 6)) ;;
  .set 7 ((v 4 +' (k 16 *' ((v 5 +' k 8) *' (v 5 +' k 8)))) +' (v 6 *' v 5)) ;;
  .for 8 (v 6) (.store (v 3 +' v 8) (M (v 7 +' v 8))) ;;
  .set 0 (k 0)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK1bParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`: the stubs and the composition

| stub | size | template | notes |
|---|---|---|---|
| `h2Q3K1b_seed` | L | SelectorHighDictionarySeedPhysicalPipeline.lean, SelectorHighDictionarySeedBacking.lean, OracleLightHighDictionarySeedBuffers.lean:265 (initialized), `selectorHighDictionaryRawDescriptor_digits` | adapter body (read `S`, `count`, `[ctx, run]`; header layout; one call). Split it: (a1) reader-free legacy procedures by `IMeets.of_meets`; (a2) the scatter/read loop in `IEnds` form with `H2Q3KOperOK`. Use `backing = [(0, w)]` for the lower frame. |
| `h2Q3K1b_sweep` | M | SelectorHighPreparedDictionarySchedule.lean:22, OracleLightHighSeededCappedDictionaryInitialization.lean (sweep half), `powTable_meets` | adapter body: `p2`, `p4`, `powers` tables, the limit-table space and the context pair `[rows, marks]` in the header; `cut = L`, `firstNormal = !right`, so `normal = selectorHighDictionaryHalfNormal L (!right)`; `offsets = offT`; `V = 4^S`; run under `h2Q3KLim lim (w+ColWs)` and apply `h2Q3K_imeets_restrict`. |
| `h2Q3K1b_top` | M | `h2q3k1c*` (FrontierH2_Q3_DictBankK1cMain), `selectorHighDictionaryPhysicalRankedOutput` | two calls and one copy loop. Values: `h2q3k1b_dictVal` (proved below), `h2Q3KT_count`, `h2Q3KT_leaf`. Clock: `12^L ≤ count`. |

`h2Q3K_k1b_dict_of_parts : type_of% @h2Q3K_k1b_dict` is proved here.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (K1b-a, L) The seed sub-part. -/
theorem h2Q3K1b_seed (Q : H2MDictReq) (ps : PlanStage) : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1bAddr 1 (fun A _ => A.seed) (fun _ _ => True)
      (H2Q3K1bSeedSpec Q ps c)) := by
  sorry

/-- (K1b-b, M) The sweep sub-part. -/
theorem h2Q3K1b_sweep (Q : H2MDictReq) (ps : PlanStage) : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1bAddr 1 (fun A _ => A.sweep) (fun _ _ => True)
      (H2Q3K1bSweepSpec Q ps c)) := by
  sorry

/-- (K1b-c, M) The top body meets the dictionary specification. -/
theorem h2Q3K1b_top (Q : H2MDictReq) (ps : PlanStage) (cs cw : ℕ) : ∃ c : ℕ,
    ∀ (A : H2Q3KAddr) (A1 : H2Q3K1bAddr) (P : Program), A1.oper = A.oper →
    P[A.dict]? = some (h2q3k1bBody A1.seed A1.sweep) →
    H2Q3K1bSeedSpec Q ps cs A1 P → H2Q3K1bSweepSpec Q ps cw A1 P → H2Q3KDictSpec Q ps c A P := by
  sorry

/-! ## Proved pieces -/

/-- (proved) The dictionary value at a leaf over `D.I` is the value over `Fin sites`
(`e ∘ position = finSumFinEquiv`). -/
theorem h2q3k1b_dictVal {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (e : D.I ≃ Fin (h2QSites x hp)) (hpos : ∀ i, e (D.position i) = finSumFinEquiv i)
    (right : Bool) (operand : WalshOperandWords (mid x hp+outer x hp) → ℤ)
    (w : Fin (h2QSites x hp) → Option (Bool × Bool)) :
    h2Q3KDictVal D right operand (w ∘ e) = h2Q3KTDictVal right operand w := by
  have h : (w ∘ e) ∘ D.position = w ∘ finSumFinEquiv := by
    funext i; simp [Function.comp, hpos i]
  unfold h2Q3KDictVal h2Q3KTDictVal
  rw [h]
  cases right <;> rfl

/-- (proved) The F1b part from the three stubs. -/
def h2q3k1bPart (Q : H2MDictReq) (ps : PlanStage) (cs cw c : ℕ)
    (sS : H2Q3KSub H2Q3K1bAddr 1 (fun A _ => A.seed) (fun _ _ => True) (H2Q3K1bSeedSpec Q ps cs))
    (sW : H2Q3KSub H2Q3K1bAddr 1 (fun A _ => A.sweep) (fun _ _ => True)
      (H2Q3K1bSweepSpec Q ps cw))
    (hTop : ∀ (A : H2Q3KAddr) (A1 : H2Q3K1bAddr) (P : Program), A1.oper = A.oper →
      P[A.dict]? = some (h2q3k1bBody A1.seed A1.sweep) →
      H2Q3K1bSeedSpec Q ps cs A1 P → H2Q3K1bSweepSpec Q ps cw A1 P → H2Q3KDictSpec Q ps c A P) :
    H2Q3KPart 1 (fun A _ => A.dict) (fun _ _ => True) (H2Q3KDictSpec Q ps c) :=
  let base := fun A : H2Q3KAddr => A.dict-(sS.len+sW.len)
  let A1 := fun A : H2Q3KAddr =>
    (⟨base A+sS.ent 0, base A+sS.len+sW.ent 0, A.oper⟩ : H2Q3K1bAddr)
  { lib := fun A => sS.lib (A1 A) ++ sW.lib (A1 A) ++ [h2q3k1bBody (A1 A).seed (A1 A).sweep]
    len := sS.len+sW.len+1
    hlen := fun A => by simp [sS.hlen, sW.hlen]; omega
    ent := ![sS.len+sW.len]
    spec := fun A P b hown hinst _ => by
      have hA : A.dict = b+(sS.len+sW.len) := by simpa using hown 0
      have hb : base A = b := by simp only [base]; omega
      obtain ⟨h12, h3⟩ := h2Q3K_installed_append hinst
      obtain ⟨h1, h2⟩ := h2Q3K_installed_append h12
      rw [sS.hlen] at h2
      rw [List.length_append, sS.hlen, sW.hlen] at h3
      have gS := sS.spec (A1 A) P b (fun i => by fin_cases i; simp [A1, hb]) h1 trivial
      have gW := sW.spec (A1 A) P (b+sS.len) (fun i => by fin_cases i; simp [A1, hb]) h2 trivial
      have hT : P[A.dict]? = some (h2q3k1bBody (A1 A).seed (A1 A).sweep) := by
        rw [hA]; simpa [Nat.add_assoc] using h3 0 (by simp)
      exact hTop A (A1 A) P rfl hT gS gW }

/-- (F1b, proved from the parts) -/
theorem h2Q3K_k1b_dict_of_parts : type_of% @h2Q3K_k1b_dict := by
  intro Q ps
  obtain ⟨cs, ⟨sS⟩⟩ := h2Q3K1b_seed Q ps
  obtain ⟨cw, ⟨sW⟩⟩ := h2Q3K1b_sweep Q ps
  obtain ⟨c, hTop⟩ := h2Q3K1b_top Q ps cs cw
  exact ⟨c, ⟨h2q3k1bPart Q ps cs cw c sS sW hTop⟩⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecSortMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec, sort: the pure part

* the digits `l2vsDig` of a key: the raw cell words (bands, masks, run, side, slab) and
  `copy rank % sh`; two keys have the same cell iff they have the same digits (`l2vs_cell_iff`);
* the mixed-radix code of the digits is injective (`l2vs_code_iff`);
* the bounds that the directory gives (`l2vs_dir_bounds`): key words in `[0, Kmax)`,
  `m ≤ Σ #cols`, `m ≤ Kmax^13`, and `Kmax ≤ 40·bankWork` as soon as `m > 0`;
* the bucket facts of the break list of a monotone function on `[0, m)` (`l2vs_brk`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The raw word offset of digit `t` (`t < 6`: words `0 … 5`; `6, 7`: words `10, 11`). -/
def l2vsOff (t : ℕ) : ℕ := if t < 6 then t else t+4

/-- Digit `t < 8` of key `i`: the raw words, and `copy rank % sh` last. -/
def l2vsDig (sh : ℕ) (μ : ℕ → ℤ) (dk i t : ℕ) : ℕ :=
  if t < 7 then (μ (dk+15*i+l2vsOff t)).toNat else (μ (dk+15*i+11)).toNat % sh

theorem l2vs_cell_eq {sh : ℕ} {μ : ℕ → ℤ} {dk i : ℕ} (hi : ∀ t < 12, 0 ≤ μ (dk+15*i+t)) :
    l2wbvCellAt sh μ dk i = [(l2vsDig sh μ dk i 0 : ℤ),(l2vsDig sh μ dk i 1 : ℤ),
      (l2vsDig sh μ dk i 2 : ℤ),(l2vsDig sh μ dk i 3 : ℤ),(l2vsDig sh μ dk i 6 : ℤ),
      (l2vsDig sh μ dk i 4 : ℤ),(l2vsDig sh μ dk i 7 : ℤ),(l2vsDig sh μ dk i 5 : ℤ)] := by
  have d (t : ℕ) (ht : t < 7) : (l2vsDig sh μ dk i t : ℤ) = μ (dk+15*i+l2vsOff t) := by
    simp only [l2vsDig,if_pos ht]
    exact Int.toNat_of_nonneg (hi _ (by unfold l2vsOff; split_ifs <;> omega))
  have d7 : (l2vsDig sh μ dk i 7 : ℤ) = μ (dk+15*i+11) % (sh : ℤ) := by
    simp only [l2vsDig]
    rw [if_neg (by norm_num),Int.natCast_mod,Int.toNat_of_nonneg (hi 11 (by norm_num))]
  rw [d 0 (by norm_num),d 1 (by norm_num),d 2 (by norm_num),d 3 (by norm_num),d 6 (by norm_num),
    d 4 (by norm_num),d7,d 5 (by norm_num)]
  simp [l2vsOff,l2wbvCellAt]

theorem l2vs_cell_iff {sh : ℕ} {μ : ℕ → ℤ} {dk i i' : ℕ}
    (hi : ∀ t < 12, 0 ≤ μ (dk+15*i+t)) (hi' : ∀ t < 12, 0 ≤ μ (dk+15*i'+t)) :
    l2wbvCellAt sh μ dk i = l2wbvCellAt sh μ dk i' ↔
      ∀ t < 8, l2vsDig sh μ dk i t = l2vsDig sh μ dk i' t := by
  rw [l2vs_cell_eq hi,l2vs_cell_eq hi']
  simp only [List.cons.injEq,Nat.cast_inj,and_true]
  constructor
  · rintro ⟨h0,h1,h2,h3,h6,h4,h7,h5⟩ t ht
    interval_cases t <;> assumption
  · intro h
    exact ⟨h 0 (by norm_num),h 1 (by norm_num),h 2 (by norm_num),h 3 (by norm_num),h 6 (by norm_num),
      h 4 (by norm_num),h 7 (by norm_num),h 5 (by norm_num)⟩

/-- The code of the digits (as sorted by the radix sort with `8` passes). -/
theorem l2vs_code_iff {dig : ℕ → ℕ → ℕ} {nb i i' : ℕ} (hi : ∀ t < 8, dig i t < nb)
    (hi' : ∀ t < 8, dig i' t < nb) :
    l2bkCode (fun i t => if t < 8 then dig i t else 0) nb 8 i =
      l2bkCode (fun i t => if t < 8 then dig i t else 0) nb 8 i' ↔ ∀ t < 8, dig i t = dig i' t := by
  constructor
  · exact l2bkCode_inj hi hi'
  · intro h
    unfold l2bkCode
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t < 8 := Finset.mem_range.mp ht
    simp only [ht',h t ht',↓reduceIte]

/-- `(t+1) % sh` from `t % sh`, also for `sh = 0`. -/
theorem l2vs_mod_succ (t sh : ℕ) : (t+1) % sh = if t % sh+1 = sh then 0 else t % sh+1 := by
  rcases Nat.eq_zero_or_pos sh with rfl|hsh
  · simp
  have hd := Nat.div_add_mod t sh
  have hl := Nat.mod_lt t hsh
  have e : t+1 = (t % sh+1)+sh*(t/sh) := by omega
  rw [e,Nat.add_mul_mod_self_left]
  split_ifs with h
  · rw [h,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-! ## The directory bounds -/

section Dir

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2vs_key_len {M k : ℕ} (J : L2WJob M k) (v : ℕ) : (l2wbColKey J v).length = 13 := by
  simp [l2wbColKey,l2wGroupWords]

theorem l2vs_dir_bounds {D : List (L2WJob (mid x hp) (outer x hp))}
    (hOut : L2WPlanOut x hp hn source plan D) {mem : ℕ → ℤ} {m dk : ℕ}
    (hWit : ∀ i < m, ∃ (jw : Fin D.length) (vw : ℕ), vw < D[jw].cols.length ∧
      Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]))
    (hUniq : ∀ i < m, ∀ i' < m, ∀ (jw jw' : Fin D.length) (vw vw' : ℕ),
      Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) →
      Seg mem (dk+15*i') (l2wbColKey D[jw'] vw' ++ [(jw'.val : ℤ),(vw' : ℤ)]) →
      l2wbColKey D[jw] vw = l2wbColKey D[jw'] vw' → i = i') :
    (∀ i < m, ∀ t < 13, 0 ≤ mem (dk+15*i+t) ∧ mem (dk+15*i+t) < l2bkKmax x hp plan) ∧
    m ≤ (D.map fun J => J.cols.length).sum ∧ m ≤ (l2bkKmax x hp plan)^13 ∧
    (0 < m → l2bkKmax x hp plan ≤ 40*l2wBankWork x hp plan) := by
  set K := l2bkKmax x hp plan with hK
  -- the words of key `i`
  have hword : ∀ i < m, ∀ (jw : Fin D.length) (vw : ℕ), vw < D[jw].cols.length →
      Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) →
      ∀ t (ht : t < 13), mem (dk+15*i+t) = (l2wbColKey D[jw] vw)[t]'(by rw [l2vs_key_len]; exact ht) ∧
        0 ≤ mem (dk+15*i+t) ∧ mem (dk+15*i+t) < K := by
    intro i hi jw vw hv hs t ht
    have hl := l2vs_key_len D[jw] vw
    have h1 : mem (dk+15*i+t) = (l2wbColKey D[jw] vw)[t]'(by omega) := by
      rw [hs t (by rw [List.length_append,hl]; simp; omega),List.getElem_append_left]
    refine ⟨h1,?_⟩
    rcases hOut with ⟨_,rfl⟩|⟨_,hW,hG⟩
    · exact jw.elim0
    · have := l2bk_key_lt hW D hG jw vw hv _ (List.getElem_mem (by rw [hl]; exact ht))
      rw [h1]; exact this
  refine ⟨fun i hi t ht => ?_,?_,?_,fun hm => ?_⟩
  · obtain ⟨jw,vw,hv,hs⟩ := hWit i hi
    exact (hword i hi jw vw hv hs t ht).2
  · -- an injection into the columns
    choose jw vw hv hs using hWit
    let g : Fin m → (Σ j : Fin D.length, Fin D[j].cols.length) := fun i =>
      ⟨jw i.val i.isLt,⟨vw i.val i.isLt,hv i.val i.isLt⟩⟩
    have hg : Function.Injective g := by
      intro a b hab
      have h1 : jw a.val a.isLt = jw b.val b.isLt := congrArg Sigma.fst hab
      have h2 : vw a.val a.isLt = vw b.val b.isLt :=
        congrArg (fun z : (Σ j : Fin D.length, Fin D[j].cols.length) => (z.2 : ℕ)) hab
      apply Fin.ext
      exact hUniq a.val a.isLt b.val b.isLt _ _ _ _ (hs _ a.isLt) (hs _ b.isLt) (by rw [h1,h2])
    have := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_fin,Fintype.card_sigma] at this
    exact this.trans_eq (Fin.sum_univ_fun_getElem D (fun J => J.cols.length))
  · -- an injection into the words
    choose jw vw hv hs using hWit
    have hK1 : ∀ i (hi : i < m) (t : Fin 13), (mem (dk+15*i+t.val)).toNat < K := fun i hi t => by
      have := (hword i hi _ _ (hv i hi) (hs i hi) t.val t.isLt).2
      omega
    let g : Fin m → (Fin 13 → Fin K) := fun i t => ⟨(mem (dk+15*i.val+t.val)).toNat,hK1 i.val i.isLt t⟩
    have hg : Function.Injective g := by
      intro a b hab
      apply Fin.ext
      have hw : ∀ t < 13, mem (dk+15*a.val+t) = mem (dk+15*b.val+t) := by
        intro t ht
        have := congrArg (fun z => (z ⟨t,ht⟩ : ℕ)) hab
        simp only [g] at this
        have ha := (hword a.val a.isLt _ _ (hv _ a.isLt) (hs _ a.isLt) t ht).2.1
        have hb := (hword b.val b.isLt _ _ (hv _ b.isLt) (hs _ b.isLt) t ht).2.1
        omega
      refine hUniq a.val a.isLt b.val b.isLt _ _ _ _ (hs _ a.isLt) (hs _ b.isLt) ?_
      apply List.ext_getElem (by rw [l2vs_key_len,l2vs_key_len])
      intro t h1 h2
      rw [l2vs_key_len] at h1
      rw [← (hword a.val a.isLt _ _ (hv _ a.isLt) (hs _ a.isLt) t h1).1,
        ← (hword b.val b.isLt _ _ (hv _ b.isLt) (hs _ b.isLt) t h1).1]
      exact hw t h1
    have := Fintype.card_le_of_injective g hg
    simpa using this
  · obtain ⟨jw,vw,hv,-⟩ := hWit 0 hm
    rcases hOut with ⟨_,rfl⟩|⟨_,hW,hG⟩
    · exact jw.elim0
    · have hr0 : 0 < D[jw].rows.length := (hG.2.2.1 jw).2.1
      obtain ⟨ρ,-⟩ := hG.2.1 ⟨jw,(⟨0,hr0⟩,⟨vw,hv⟩)⟩
      exact l2bk_kmax_le_work ρ

end Dir

/-! ## The buckets of a monotone function -/

/-- The break list of `f` on `[0, m)` (empty for `m = 0`). -/
def l2vsBrk (f : ℕ → ℕ) (m : ℕ) : List ℕ := if m = 0 then [] else l2wBrk f (m-1)

theorem l2vs_brk {f : ℕ → ℕ} {m : ℕ} (hmono : ∀ i j, i ≤ j → j < m → f i ≤ f j) :
    l2wOff (l2vsBrk f m) m 0 = 0 ∧ l2wOff (l2vsBrk f m) m (l2vsBrk f m).length = m ∧
    (l2vsBrk f m).length ≤ m ∧
    (∀ s < (l2vsBrk f m).length, l2wOff (l2vsBrk f m) m s < l2wOff (l2vsBrk f m) m (s+1)) ∧
    (∀ s < (l2vsBrk f m).length, ∀ t, l2wOff (l2vsBrk f m) m s ≤ t →
      t < l2wOff (l2vsBrk f m) m (s+1) → f t = f (l2wOff (l2vsBrk f m) m s)) ∧
    (∀ s < (l2vsBrk f m).length, ∀ s' < (l2vsBrk f m).length,
      f (l2wOff (l2vsBrk f m) m s) = f (l2wOff (l2vsBrk f m) m s') → s = s') := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · simp [l2vsBrk,l2wOff]
  have hL : l2vsBrk f m = l2wBrk f (m-1) := if_neg (by omega)
  rw [hL]
  obtain ⟨a1,a2,a3,a4⟩ := l2wBrk_facts (f := f) hm
  refine ⟨a1,a2,by have := l2wBrk_length_le (f := f) (m-1); omega,a3,a4,fun s hs s' hs' h => ?_⟩
  by_contra hne
  exact l2wBrk_distinct hm hmono hs hs' hne h

/-- The offsets are below `m`. -/
theorem l2vs_off_le {f : ℕ → ℕ} {m : ℕ} (hmono : ∀ i j, i ≤ j → j < m → f i ≤ f j) :
    ∀ s ≤ (l2vsBrk f m).length, l2wOff (l2vsBrk f m) m s ≤ m := by
  obtain ⟨-,a2,-,a4,-⟩ := l2vs_brk hmono
  intro s hs
  have : ∀ j, s+j = (l2vsBrk f m).length → l2wOff (l2vsBrk f m) m s ≤ m := by
    intro j
    induction j generalizing s with
    | zero => intro h; rw [Nat.add_zero] at h; rw [h,a2]
    | succ j ih =>
      intro h
      have := a4 s (by omega)
      have := ih (s+1) (by omega) (by omega)
      omega
  exact this _ (Nat.add_sub_cancel' hs)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecSortCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec, sort: the code and its loops

`l2vsBody pR` from `[r, lay, d₁, e]` (registers: `4 sh, 5 m, 6 dk, 7 kt, 8 ord, 9 cnt, 10 nb,
11 max, 12/13 loop counters, 14/15 bases, 16 mt, 17 sb, 18 ns, 19 temp, 20 flag`):

* `sh = M(M(lay+1)+4)` (header word `T` of B1), `m = M(d₁+1)`, `dk = M(d₁+2)`;
* layout `so = e | kt = e+4 (8m) | ord = kt+8m (2m) | cnt = ord+2m (nb+1) | mt = cnt+nb+1 (nb) |
  sb = mt+nb (m+1)`, `f = sb+m+1`;
* the digits of every key into `kt` (raw words `0 … 5, 10, 11`) and their maximum (`l2vsKey`);
  `nb = max+1`; the table `mt[t] = t % sh` (`l2vsTabStep`); digit 7 `:= mt[digit 7]` (`l2vsFix`);
* the word radix sort of the keys (8 passes, `l2bkRadixBody`) into `ord`;
* the breaks of the sorted digit vectors into `sb` (`l2vsScan`), and the record `[f, ns, ord, sb]`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Code -/

/-- `L19 := src; mem[dst] := L19; L11 := max L11 L19`. -/
def l2vsPut (src dst : Expr) : Stmt :=
  .set 19 src ;; .store dst (v 19) ;; .ite (v 11 <' v 19) (.set 11 (v 19)) .skip

/-- The digits of key `v 13`: raw words `0 … 5`, then `10, 11`. -/
def l2vsKey : Stmt :=
  .set 14 (v 6 +' k 15 *' v 13) ;;
  .set 15 (v 7 +' k 8 *' v 13) ;;
  Stmt.for 12 (k 6) (l2vsPut (M (v 14 +' v 12)) (v 15 +' v 12)) ;;
  Stmt.for 12 (k 2) (l2vsPut (M (v 14 +' k 10 +' v 12)) (v 15 +' k 6 +' v 12))

/-- Table entry `v 12`: `mt[t] := cur; cur := (cur+1) mod sh`. -/
def l2vsTabStep : Stmt :=
  .store (v 16 +' v 12) (v 18) ;; .set 18 (v 18 +' k 1) ;; .ite (v 18 =' v 4) (.set 18 (k 0)) .skip

/-- Digit 7 of key `v 13`: `kt[8i+7] := mt[kt[8i+7]]`. -/
def l2vsFix : Stmt :=
  .set 15 (v 7 +' k 8 *' v 13) ;; .store (v 15 +' k 7) (M (v 16 +' M (v 15 +' k 7)))

/-- Compare digit `v 12` of the records at `v 14` and `v 15`. -/
def l2vsCmp : Stmt := .ite (M (v 14 +' v 12) =' M (v 15 +' v 12)) .skip (.set 20 (k 1))

/-- Scan step `v 13`: a break at `j+1` if the digits of `π(j+1)` and `π j` differ. -/
def l2vsScanStep : Stmt :=
  .set 14 (v 7 +' k 8 *' M (v 8 +' v 13 +' k 1)) ;;
  .set 15 (v 7 +' k 8 *' M (v 8 +' v 13)) ;;
  .set 20 (k 0) ;;
  Stmt.for 12 (k 8) l2vsCmp ;;
  .ite (v 20 =' k 0) .skip (.store (v 17 +' v 18) (v 13 +' k 1) ;; .set 18 (v 18 +' k 1))

/-- The break scan: the bucket starts at `sb`, their number in `v 18`, then `m`. -/
def l2vsScan : Stmt :=
  .ite (v 5 =' k 0) (.store (v 17) (k 0) ;; .set 18 (k 0))
    (.store (v 17) (k 0) ;; .set 18 (k 1) ;; Stmt.for 13 (v 5 -' k 1) l2vsScanStep ;;
      .store (v 17 +' v 18) (v 5))

/-- The prelude: `sh, m, dk`, the layout and `max := 0`. -/
def l2vsPre : Stmt :=
  .set 4 (M (M (v 1 +' k 1) +' k 4)) ;;
  .set 5 (M (v 2 +' k 1)) ;;
  .set 6 (M (v 2 +' k 2)) ;;
  .set 7 (v 3 +' k 4) ;;
  .set 8 (v 7 +' k 8 *' v 5) ;;
  .set 9 (v 8 +' k 2 *' v 5) ;;
  .set 11 (k 0)

/-- The middle: `nb`, `mt`, `sb`, `cur := 0`. -/
def l2vsMid : Stmt :=
  .set 10 (v 11 +' k 1) ;;
  .set 16 (v 9 +' v 10 +' k 1) ;;
  .set 17 (v 16 +' v 10) ;;
  .set 18 (k 0)

/-- The record `[f, ns, ord, sb]` at `e`. -/
def l2vsRec : Stmt :=
  .store (v 3) (v 17 +' v 5 +' k 1) ;;
  .store (v 3 +' k 1) (v 18) ;;
  .store (v 3 +' k 2) (v 8) ;;
  .store (v 3 +' k 3) (v 17) ;;
  .set 0 (v 3)

def l2vsBody (pR : ℕ) : Stmt :=
  l2vsPre ;;
  Stmt.for 13 (v 5) l2vsKey ;;
  l2vsMid ;;
  Stmt.for 12 (v 10) l2vsTabStep ;;
  Stmt.for 13 (v 5) l2vsFix ;;
  .call pR [v 5, v 7, k 8, v 9, v 10, v 8] 21 ;;
  l2vsScan ;;
  l2vsRec

def l2vsLib (base : ℕ) : Program :=
  [l2vsBody (base+1),l2bkRadixBody 8 (base+2) (base+3),countSortBody,copyBody]

theorem l2vsLib_get {P : Program} {base : ℕ} (h : Installed P base (l2vsLib base)) :
    P[base]? = some (l2vsBody (base+1)) ∧ P[base+1]? = some (l2bkRadixBody 8 (base+2) (base+3)) ∧
      P[base+2]? = some countSortBody ∧ P[base+3]? = some copyBody := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [l2vsLib] using h 0 (by simp [l2vsLib])
  · simpa [l2vsLib] using h 1 (by simp [l2vsLib])
  · simpa [l2vsLib] using h 2 (by simp [l2vsLib])
  · simpa [l2vsLib] using h 3 (by simp [l2vsLib])

/-! ## Rules -/

section Rules

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.l2vsIteLt {σ : State} {r : Set ℤ} {T : ℕ} {a b : Expr} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} {za zb : ℤ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h₁ : za < zb → IEnds lim P d s₁ σ r (T-(a.cost+b.cost+2)) Q)
    (h₂ : ¬ za < zb → IEnds lim P d s₂ σ r (T-(a.cost+b.cost+2)) Q) (hT : a.cost+b.cost+2 ≤ T) :
    IEnds lim P d (.ite (a <' b) s₁ s₂) σ r T Q := by
  refine IEnds.ite ⟨ha.1,hb.1⟩ ⟨ha.2.2,hb.2.2⟩ (fun hc => ?_) (fun hc => ?_) (by simp only [Cond.cost]; omega)
  · have : za < zb := by have := hc; simp only [Cond.Holds] at this; rw [ha.2.1,hb.2.1] at this; exact this
    simpa only [Cond.cost] using h₁ this
  · have : ¬ za < zb := by
      intro h; apply hc; simp only [Cond.Holds]; rw [ha.2.1,hb.2.1]; exact h
    simpa only [Cond.cost] using h₂ this

theorem IEnds.l2vsIteEq {σ : State} {r : Set ℤ} {T : ℕ} {a b : Expr} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} {za zb : ℤ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h₁ : za = zb → IEnds lim P d s₁ σ r (T-(a.cost+b.cost+2)) Q)
    (h₂ : ¬ za = zb → IEnds lim P d s₂ σ r (T-(a.cost+b.cost+2)) Q) (hT : a.cost+b.cost+2 ≤ T) :
    IEnds lim P d (.ite (a =' b) s₁ s₂) σ r T Q := by
  refine IEnds.ite ⟨ha.1,hb.1⟩ ⟨ha.2.2,hb.2.2⟩ (fun hc => ?_) (fun hc => ?_) (by simp only [Cond.cost]; omega)
  · have : za = zb := by have := hc; simp only [Cond.Holds] at this; rw [ha.2.1,hb.2.1] at this; exact this
    simpa only [Cond.cost] using h₁ this
  · have : ¬ za = zb := by
      intro h; apply hc; simp only [Cond.Holds]; rw [ha.2.1,hb.2.1]; exact h
    simpa only [Cond.cost] using h₂ this

/-- A last `x := e`. -/
theorem IEnds.l2vsSetL {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop} {z : ℤ}
    (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem → Q σ' r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.set he.1 he.2.2 hT (h _ (by simp [he.2.1]) (fun y hy => by simp [Function.update_apply,hy]) rfl)

/-- A last `mem[a] := e`. -/
theorem IEnds.l2vsStoreL {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {Q : State → Set ℤ → Prop}
    {b : ℕ} {z : ℤ} (ha : ESR lim σ r a (b : ℤ)) (he : ESR lim σ r e z) (hb : b < lim.space)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc = σ.loc → σ'.mem b = z → (∀ y, y ≠ b → σ'.mem y = σ.mem y) →
      Q σ' (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q := by
  refine IEnds.store ha.1 he.1 ?_ ha.2.2 he.2.2 hT ?_
  · rw [ha.2.1]; exact ⟨Int.natCast_nonneg b,by exact_mod_cast hb⟩
  · rw [ha.2.1,he.2.1,Int.toNat_natCast]
    exact h _ rfl (by simp) (fun y hy => by simp [Function.update_apply,hy])

/-- Sequencing with a named middle predicate. -/
theorem IEnds.l2vsSeq {σ : State} {r : Set ℤ} {T T₁ : ℕ} {s₁ s₂ : Stmt} {Q Q₁ : State → Set ℤ → Prop}
    (h₁ : IEnds lim P d s₁ σ r T₁ Q₁) (h₂ : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s₂ σ' r' (T-T₁) Q)
    (hT : T₁ ≤ T) : IEnds lim P d (s₁ ;; s₂) σ r T Q :=
  IEnds.seq T₁ h₁ h₂ hT

end Rules

/-! ## The put loops -/

section Put

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2vsPut_iends {σ : State} {r : Set ℤ} {src dst : Expr} {w : ℤ} {b : ℕ}
    (hs : ESR lim σ r src w)
    (hd : ∀ σ' : State, (∀ y, y ≠ 19 → σ'.loc y = σ.loc y) → σ'.mem = σ.mem → ESR lim σ' r dst b)
    (hb : b < lim.space) :
    IEnds lim P d (l2vsPut src dst) σ r (src.cost+dst.cost+9) fun σ' r' =>
      σ'.mem = Function.update σ.mem b w ∧ r' = insert (b : ℤ) r ∧ σ'.loc 11 = max (σ.loc 11) w ∧
        ∀ y, y ≠ 11 → y ≠ 19 → σ'.loc y = σ.loc y := by
  unfold l2vsPut
  refine IEnds.setG hs (by omega) fun σ1 h19 hl1 hm1 => ?_
  have hd1 := hd σ1 hl1 hm1
  refine IEnds.storeG hd1 (ESR.var h19) hb (by simp only [Expr.cost]; omega) fun σ2 hl2 hm2 ho2 => ?_
  have h11 : σ2.loc 11 = σ.loc 11 := by rw [hl2]; exact hl1 11 (by omega)
  have h19' : σ2.loc 19 = w := by rw [hl2]; exact h19
  have hmem : σ2.mem = Function.update σ.mem b w := by
    funext y; by_cases hy : y = b
    · subst hy; simp [hm2]
    · simp [Function.update_apply,hy,ho2 y hy,hm1]
  refine IEnds.l2vsIteLt (ESR.var h11) (ESR.var h19') (fun hlt => ?_) (fun hlt => ?_)
    (by simp only [Expr.cost]; omega)
  · refine IEnds.l2vsSetL (ESR.var h19') (by simp only [Expr.cost]; omega) fun σ3 h3 hl3 hm3 => ?_
    refine ⟨hm3.trans hmem,rfl,?_,fun y hy1 hy2 => ?_⟩
    · rw [h3,max_eq_right hlt.le]
    · rw [hl3 y hy1,hl2]; exact hl1 y hy2
  · refine IEnds.skip ⟨hmem,rfl,?_,fun y hy1 hy2 => ?_⟩
    · rw [h11,max_eq_left (not_lt.mp hlt)]
    · rw [hl2]; exact hl1 y hy2

/-- The put loop `for 12 < n: put src dst`, writing `w t` to `b0+t`. -/
theorem l2vsPuts_iends {σ : State} {r : Set ℤ} {n b0 A : ℕ} {src dst : Expr} (w : ℕ → ℤ)
    (hn : (n : ℤ) ≤ lim.word) (hb : b0+n ≤ lim.space) (hA : A ≤ b0)
    (hs : ∀ (t : ℕ) (σ' : State) (r' : Set ℤ), t < n → σ'.loc 12 = t →
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 19 → σ'.loc y = σ.loc y) → (∀ z < A, σ'.mem z = σ.mem z) →
      r ⊆ r' → ESR lim σ' r' src (w t) ∧ ESR lim σ' r' dst ((b0+t : ℕ) : ℤ))
    (hsc : src.cost ≤ 8) (hdc : dst.cost ≤ 8) :
    IEnds lim P d (Stmt.for 12 (k n) (l2vsPut src dst)) σ r (33*n+6) fun σ' r' =>
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (∀ t < n, σ'.mem (b0+t) = w t) ∧ (∀ z, (z < b0 ∨ b0+n ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ (∀ t < n, ((b0+t : ℕ) : ℤ) ∈ r') ∧ σ.loc 11 ≤ σ'.loc 11 ∧
      (∀ t < n, w t ≤ σ'.loc 11) ∧ (∀ K : ℤ, σ.loc 11 ≤ K → (∀ t < n, w t ≤ K) → σ'.loc 11 ≤ K) := by
  refine IEnds.for (fun t σ' r' =>
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (∀ t' < t, σ'.mem (b0+t') = w t') ∧ (∀ z, (z < b0 ∨ b0+t ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ (∀ t' < t, ((b0+t' : ℕ) : ℤ) ∈ r') ∧ σ.loc 11 ≤ σ'.loc 11 ∧
      (∀ t' < t, w t' ≤ σ'.loc 11) ∧ (∀ K : ℤ, σ.loc 11 ≤ K → (∀ t' < t, w t' ≤ K) → σ'.loc 11 ≤ K))
    n (src.cost+dst.cost+9) ?_ ?_ ?_ ?_ hn ?_
  · refine ⟨fun y h1 h2 h3 => by simp [Function.update_apply,h2],fun t ht => absurd ht (by omega),
      fun z _ => rfl,subset_rfl,fun t ht => absurd ht (by omega),by simp [Function.update_apply],
      fun t ht => absurd ht (by omega),fun K hK _ => by simpa [Function.update_apply] using hK⟩
  · rintro t σ1 r1 ht h12 ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
    have hmA : ∀ z < A, σ1.mem z = σ.mem z := fun z hz => i3 z (Or.inl (by omega))
    obtain ⟨hS,-⟩ := hs t σ1 r1 ht h12 i1 hmA i4
    refine (l2vsPut_iends (b := b0+t) hS (fun σ' hl hm => (hs t σ' r1 ht (by rw [hl 12 (by omega)]; exact h12)
      (fun y a1 a2 a3 => by rw [hl y a3]; exact i1 y a1 a2 a3) (fun z hz => by rw [hm]; exact hmA z hz) i4).2)
      (by omega)).mono le_rfl ?_
    rintro σ2 r2 ⟨m2,rfl,l11,lo⟩
    have h12' : σ2.loc 12 = t := by rw [lo 12 (by omega) (by omega)]; exact h12
    refine ⟨h12',fun y a1 a2 a3 => ?_,fun t' ht' => ?_,fun z hz => ?_,?_,fun t' ht' => ?_,?_,fun t' ht' => ?_,
      fun K hK hw => ?_⟩
    · simp only [Function.update_apply,if_neg a2]; rw [lo y a1 a3]; exact i1 y a1 a2 a3
    · simp only; rw [m2]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h|rfl
      · rw [Function.update_of_ne (by omega)]; exact i2 t' h
      · simp
    · simp only; rw [m2,Function.update_of_ne (by omega)]; exact i3 z (by omega)
    · exact i4.trans (Set.subset_insert _ _)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h|rfl
      · exact Set.mem_insert_of_mem _ (i5 t' h)
      · exact Set.mem_insert _ _
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 12 by omega)]; rw [l11]
      exact i6.trans (le_max_left _ _)
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 12 by omega)]; rw [l11]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h|rfl
      · exact (i7 t' h).trans (le_max_left _ _)
      · exact le_max_right _ _
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 12 by omega)]; rw [l11]
      exact max_le (i8 K hK fun t' h => hw t' (by omega)) (hw t (by omega))
  · rintro σ' r' - ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
    exact ⟨i1,i2,i3,i4,i5,i6,i7,i8⟩
  · intro t σ' r' _ _ _
    exact ⟨hn,rfl,trivial⟩
  · simp only [Expr.cost]; nlinarith

end Put

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the code

The gate tables of a cell. Per good block `Q` (mask `m`, bits `qb`), the table `G` of the regional
translation test over the `2^M` addresses is built by enumerating the subsets `y ⊆ Q` of the `W`
sites (`gtab`), then every gate is `G[h] = 1 ∧ ∀ t < ti, G[h ⊕ S_ti ⊕ S_t] = 0` (`gate`).

Library (relative to `base`): `0 top, 1 outer, 2 gtab, 3 gate, 4 img, 5 ok, 6 sub, 7 xor3,
8 bits, 9 pw, 10 div`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `[dst, n]`: `mem[dst+i] := 2^i` for `i ≤ n`. -/
def l2gPwBody : Stmt :=
  .store (v 0) (k 1) ;;
  Stmt.for 2 (v 1) (.store (v 0 +' v 2 +' k 1) (M (v 0 +' v 2) +' M (v 0 +' v 2)))

/-- `[v, pw, dst, n]`: `mem[dst+i] := bit i of v` for `i < n` (`v < 2^n`). -/
def l2gBitsBody : Stmt :=
  Stmt.for 4 (v 3) (
    .set 5 (v 3 -' v 4 -' k 1) ;;
    .set 6 (M (v 1 +' v 5)) ;;
    .ite (v 0 <' v 6) (.store (v 2 +' v 5) (k 0))
      (.store (v 2 +' v 5) (k 1) ;; .set 0 (v 0 -' v 6)))

/-- `[pw, a, b, c, n] ↦ Σ_{i<n} (a_i ⊕ b_i ⊕ c_i) 2^i`. -/
def l2gXorBody : Stmt :=
  .set 6 (k 0) ;;
  Stmt.for 5 (v 4) (
    .set 7 (M (v 1 +' v 5) +' M (v 2 +' v 5) +' M (v 3 +' v 5)) ;;
    .ite (v 7 <' k 2) .skip (.set 7 (v 7 -' k 2)) ;;
    .set 6 (v 6 +' v 7 *' M (v 0 +' v 5))) ;;
  .set 0 (v 6)

/-- `[pw, yb, g1, M, W] ↦ Σ_{i<M} (⊕_q yb_q Γ_{iq}) 2^i`. -/
def l2gImgBody : Stmt :=
  .set 7 (k 0) ;;
  Stmt.for 5 (v 3) (
    .set 8 (k 0) ;;
    Stmt.for 6 (v 4) (
      .set 9 (M (v 1 +' v 6) *' M (v 2 +' v 5 *' v 4 +' v 6)) ;;
      .set 8 (v 8 +' v 9 -' k 2 *' v 8 *' v 9)) ;;
    .set 7 (v 7 +' v 8 *' M (v 0 +' v 5))) ;;
  .set 0 (v 7)

/-- `[yb, rb, rc, W, cp] ↦ [∀ r < rc, Σ_q yb_q rb_{rW+q} ≤ mem[cp+3r]]`. -/
def l2gOkBody : Stmt :=
  .set 8 (k 1) ;;
  Stmt.for 5 (v 2) (
    .set 7 (k 0) ;;
    Stmt.for 6 (v 3) (.set 7 (v 7 +' M (v 0 +' v 6) *' M (v 1 +' v 5 *' v 3 +' v 6))) ;;
    .ite (M (v 4 +' k 3 *' v 5) <' v 7) (.set 8 (k 0)) .skip) ;;
  .set 0 (v 8)

/-- `[yb, qb, W] ↦ [∀ q < W, yb_q ≤ qb_q]`. -/
def l2gSubBody : Stmt :=
  .set 3 (k 1) ;;
  Stmt.for 4 (v 2) (.ite (M (v 1 +' v 4) <' M (v 0 +' v 4)) (.set 3 (k 0)) .skip) ;;
  .set 0 (v 3)

/-- `[pw, qb, yb, g1, rb, rc, cp, G, M, W]`: zero `G` and set `G[img y] := 1` for good `y ⊆ Q`. -/
def l2gTabBody (pBits pSub pOk pImg : ℕ) : Stmt :=
  Stmt.for 10 (M (v 0 +' v 8)) (.store (v 7 +' v 10) (k 0)) ;;
  Stmt.for 10 (M (v 0 +' v 9)) (
    .call pBits [v 10, v 0, v 2, v 9] 11 ;;
    .call pSub [v 2, v 1, v 9] 11 ;;
    .ite (v 11 =' k 1) (
      .call pOk [v 2, v 4, v 5, v 9, v 6] 11 ;;
      .ite (v 11 =' k 1)
        (.call pImg [v 0, v 2, v 3, v 8, v 9] 12 ;; .store (v 7 +' v 12) (k 1)) .skip)
      .skip)

/-- `[pw, G, sp, ti, outp, hb, sib, stb, M]`: `mem[outp+h] := G[h] ∧ ∀ t<ti, ¬G[h⊕S_ti⊕S_t]`. -/
def l2gGateBody (pBits pXor : ℕ) : Stmt :=
  .call pBits [M (v 2 +' v 3), v 0, v 6, v 8] 13 ;;
  Stmt.for 9 (M (v 0 +' v 8)) (
    .call pBits [v 9, v 0, v 5, v 8] 13 ;;
    .set 11 (M (v 1 +' v 9)) ;;
    Stmt.for 10 (v 3) (
      .call pBits [M (v 2 +' v 10), v 0, v 7, v 8] 13 ;;
      .call pXor [v 0, v 5, v 6, v 7, v 8] 12 ;;
      .ite (M (v 1 +' v 12) =' k 1) (.set 11 (k 0)) .skip) ;;
    .store (v 4 +' v 9) (v 11))

/-- `[pw, sc, B, qb, yb, g1, rb, rc, cp, G, M, W, sp, ti, outp, hb, sib, stb]`. -/
def l2gOuterBody (pBits pTab pGate : ℕ) : Stmt :=
  Stmt.for 18 (v 2) (
    .call pBits [M (v 1 +' v 18), v 0, v 3, v 11] 19 ;;
    .call pTab [v 0, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11] 19 ;;
    .call pGate [v 0, v 9, v 12, v 13, v 14 +' v 18 *' M (v 0 +' v 10), v 15, v 16, v 17, v 10] 19)

/-- `[lay, g1, sc, B, w, i, j, g] ↦ gt`. -/
def l2gTopBody (pOuter pBits pPw pDiv : ℕ) : Stmt :=
  .set 8 (M (v 0 +' k 10)) ;;
  .set 9 (M (v 8 +' k 12)) ;;
  .set 10 (M (v 0 +' k 1)) ;;
  .set 11 (M (v 10 +' k 3)) ;;
  .call pDiv [v 11, k 2] 11 ;;
  .call pDiv [k 10107 *' v 11 +' k 999, k 1000] 12 ;;
  .set 13 (M (v 9 +' k 4)) ;;
  .set 14 (M (v 9 +' k 5)) ;;
  .ite (v 4 =' k 1)
    (.set 15 (M (v 9 +' k 3)) ;; .set 16 (v 6) ;; .set 17 (v 14 +' k 2))
    (.set 15 (M (v 9 +' k 2)) ;; .set 16 (v 5) ;; .set 17 (v 14 +' k 1)) ;;
  .set 18 (v 7) ;;
  .call pPw [v 18, v 12] 29 ;;
  .set 19 (v 18 +' v 12 +' k 1) ;;
  .set 20 (v 19 +' v 12) ;;
  .set 21 (v 20 +' v 12) ;;
  .set 22 (v 21 +' v 11) ;;
  .set 23 (v 22 +' v 11) ;;
  .set 24 (v 23 +' v 11) ;;
  .set 25 (v 24 +' v 13 *' v 12) ;;
  .set 26 (v 25 +' M (v 18 +' v 11)) ;;
  .set 27 (v 26 +' k 1) ;;
  Stmt.for 28 (v 13) (.call pBits [M (v 14 +' k 3 *' v 28), v 18, v 24 +' v 28 *' v 12, v 12] 29) ;;
  .call pOuter [v 18, v 2, v 3, v 19, v 20, v 1, v 24, v 13, v 17, v 25, v 11, v 12, v 15, v 16, v 27,
    v 21, v 22, v 23] 29 ;;
  .set 29 (v 27 +' v 3 *' M (v 18 +' v 11)) ;;
  .store (v 26) (v 29) ;;
  .set 0 (v 26)

/-- The library at `base`. -/
def l2gLib (base : ℕ) : Program :=
  [l2gTopBody (base+1) (base+8) (base+9) (base+10),
   l2gOuterBody (base+8) (base+2) (base+3),
   l2gTabBody (base+8) (base+6) (base+5) (base+4),
   l2gGateBody (base+8) (base+7),
   l2gImgBody, l2gOkBody, l2gSubBody, l2gXorBody, l2gBitsBody, l2gPwBody, l2wbvDivBody]

theorem l2gLib_get {P : Program} {base : ℕ} (h : Installed P base (l2gLib base)) :
    P[base]? = some (l2gTopBody (base+1) (base+8) (base+9) (base+10)) ∧
    P[base+1]? = some (l2gOuterBody (base+8) (base+2) (base+3)) ∧
    P[base+2]? = some (l2gTabBody (base+8) (base+6) (base+5) (base+4)) ∧
    P[base+3]? = some (l2gGateBody (base+8) (base+7)) ∧
    P[base+4]? = some l2gImgBody ∧ P[base+5]? = some l2gOkBody ∧ P[base+6]? = some l2gSubBody ∧
    P[base+7]? = some l2gXorBody ∧ P[base+8]? = some l2gBitsBody ∧ P[base+9]? = some l2gPwBody ∧
    P[base+10]? = some l2wbvDivBody := by
  have c (i : ℕ) (hi : i < 11) : P[base+i]? = (l2gLib base)[i]? := h i (by simpa [l2gLib] using hi)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [l2gLib] using c 0 (by omega)
  all_goals first
    | simpa [l2gLib] using c 1 (by omega) | simpa [l2gLib] using c 2 (by omega)
    | simpa [l2gLib] using c 3 (by omega) | simpa [l2gLib] using c 4 (by omega)
    | simpa [l2gLib] using c 5 (by omega) | simpa [l2gLib] using c 6 (by omega)
    | simpa [l2gLib] using c 7 (by omega) | simpa [l2gLib] using c 8 (by omega)
    | simpa [l2gLib] using c 9 (by omega) | simpa [l2gLib] using c 10 (by omega)


/-! ## Memory predicates -/

/-- `mem[p+t] = f t` and live, for `t < n`. -/
def GRd (μ : ℕ → ℤ) (r : Set ℤ) (p n : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ t < n, μ (p+t) = f t ∧ ((p+t : ℕ) : ℤ) ∈ r

/-- The words `p … p+n-1` were written with `f`, everything else is kept. -/
def GWr (μ μ' : ℕ → ℤ) (r r' : Set ℤ) (p n : ℕ) (f : ℕ → ℤ) : Prop :=
  (∀ t < n, μ' (p+t) = f t) ∧ (∀ z, (z < p ∨ p+n ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
    ∀ t < n, ((p+t : ℕ) : ℤ) ∈ r'

theorem GWr.rd {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {p n : ℕ} {f : ℕ → ℤ} (h : GWr μ μ' r r' p n f) :
    GRd μ' r' p n f := fun t ht => ⟨h.1 t ht,h.2.2.2 t ht⟩

/-- Reading an array that is disjoint from a write. -/
theorem GRd.of_wr {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {p n q m : ℕ} {f g : ℕ → ℤ}
    (h : GRd μ r q m g) (hw : GWr μ μ' r r' p n f) (hd : q+m ≤ p ∨ p+n ≤ q) : GRd μ' r' q m g :=
  fun t ht => ⟨by rw [hw.2.1 _ (by omega)]; exact (h t ht).1,hw.2.2.1 (h t ht).2⟩

theorem GRd.mono {μ : ℕ → ℤ} {r r' : Set ℤ} {p n m : ℕ} {f : ℕ → ℤ} (h : GRd μ r p n f)
    (hr : r ⊆ r') (hm : m ≤ n) : GRd μ r' p m f := fun t ht => ⟨(h t (by omega)).1,hr (h t (by omega)).2⟩

theorem GWr.trans {μ μ' μ'' : ℕ → ℤ} {r r' r'' : Set ℤ} {p n : ℕ} {f : ℕ → ℤ}
    (h : GWr μ μ' r r' p n f) (h' : GWr μ' μ'' r' r'' p n f) : GWr μ μ'' r r'' p n f :=
  ⟨h'.1,fun z hz => (h'.2.1 z hz).trans (h.2.1 z hz),h.2.2.1.trans h'.2.2.1,h'.2.2.2⟩

/-- Extending a written range downward by one word. -/
theorem GWr.cons {μ μ2 μ3 : ℕ → ℤ} {r r2 : Set ℤ} {p m : ℕ} {f f' : ℕ → ℤ} {b : ℤ}
    (h : GWr μ μ2 r r2 (p+1) m f) (hb : μ3 p = b) (ho : ∀ z, z ≠ p → μ3 z = μ2 z)
    (hf0 : f' 0 = b) (hfs : ∀ t < m, f' (t+1) = f t) :
    GWr μ μ3 r (insert (p : ℤ) r2) p (m+1) f' := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨fun t ht => ?_,fun z hz => ?_,h3.trans (Set.subset_insert _ _),fun t ht => ?_⟩
  · rcases t with _ | t
    · simpa [hf0] using hb
    · rw [hfs t (by omega),ho _ (by omega),show p+(t+1) = p+1+t by omega]; exact h1 t (by omega)
  · rw [ho z (by omega)]; exact h2 z (by omega)
  · rcases t with _ | t
    · simp
    · exact Set.mem_insert_of_mem _ (by simpa [show p+(t+1) = p+1+t by omega] using h4 t (by omega))

/-- One step of the bit extraction by comparison. -/
theorem l2g_bit_step (v ii : ℕ) :
    (v % 2^(ii+1) < 2^ii ↔ v / 2^ii % 2 = 0) ∧ (v / 2^ii % 2 = 0 → v % 2^(ii+1) = v % 2^ii) ∧
    (v / 2^ii % 2 = 1 → v % 2^(ii+1) - 2^ii = v % 2^ii) := by
  have h := Nat.mod_pow_succ (x := v) (b := 2) (k := ii)
  have h1 : v / 2^ii % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h2 : v % 2^ii < 2^ii := Nat.mod_lt _ (by positivity)
  have hw : 0 < 2^ii := by positivity
  generalize v / 2^ii % 2 = b at *
  generalize v % 2^ii = c at *
  generalize v % 2^(ii+1) = u at *
  generalize 2^ii = w at *
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> simp at h <;> omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesBits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the bits of a number `[nv, pw, dst, n] ↦ (bit_i nv)_{i<n}`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The bit `i` of `nv`. -/
def l2gBit (nv i : ℕ) : ℕ := nv / 2^i % 2

theorem l2gBits_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2gBitsBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {nv pw dst n : ℕ} (hv : nv < 2^n)
    (hpw : GRd μ r pw n (fun t => ((2^t : ℕ) : ℤ))) (hpws : pw+n ≤ lim.space)
    (hdst : dst+n ≤ lim.space) (hdis : dst+n ≤ pw ∨ pw+n ≤ dst)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^n : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(nv : ℤ),(pw : ℤ),(dst : ℤ),(n : ℤ)] μ r (32*n+6)
      fun _ μ' r' => GWr μ μ' r r' dst n (fun t => ((l2gBit nv t : ℕ) : ℤ)) := by
  refine IMeets.of_body hP ?_
  unfold l2gBitsBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hWn : ∀ z : ℕ, z ≤ 2^n → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hnn : n ≤ 2^n := (Nat.lt_two_pow_self).le
  set σ0 : State := ⟨frame [(nv : ℤ),(pw : ℤ),(dst : ℤ),(n : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = nv := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = pw := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = dst := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = n := by simp [hσ0,frame]
  refine IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = ((nv % 2^(n-j) : ℕ) : ℤ) ∧ σ'.loc 1 = pw ∧
      σ'.loc 2 = dst ∧ σ'.loc 3 = n ∧
      GWr μ σ'.mem r r' (dst+(n-j)) j (fun t => ((l2gBit nv (n-j+t) : ℕ) : ℤ))) n (fun _ => 24)
    ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨?_,by simpa using f1,by simpa using f2,by simpa using f3,fun t ht => absurd ht (by omega),
      fun z _ => rfl,subset_rfl,fun t ht => absurd ht (by omega)⟩
    simp [f0, Nat.mod_eq_of_lt hv]
  · rintro j σ2 r2 hj h4 ⟨i0,i1,i2,i3,hgw⟩
    obtain ⟨ii,hii⟩ : ∃ ii, ii = n-j-1 := ⟨_,rfl⟩
    have hnj : n-j = ii+1 := by omega
    rw [hnj] at i0 hgw
    have hpw2 : GRd σ2.mem r2 pw n (fun t => ((2^t : ℕ) : ℤ)) :=
      GRd.of_wr hpw (show GWr μ σ2.mem r r2 (dst+(ii+1)) j _ from hgw) (by omega)
    have hp6 := hpw2 ii (by omega)
    obtain ⟨b1,b2,b3⟩ := l2g_bit_step nv ii
    have hmod : nv % 2^(ii+1) < 2^(ii+1) := Nat.mod_lt _ (by positivity)
    have hp2 : 2^(ii+1) ≤ 2^n := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine IEnds.setG (x := 5) (z := ((ii : ℕ) : ℤ)) ?_ (by simp only [Expr.cost]; omega) fun σ3 h5 hl3 hm3 => ?_
    · rw [hii]
      exact ESR.subN (ESR.subN (ESR.var i3) (ESR.var h4) (by omega) (hW _ (by omega)))
        (ESR.const (n := 1) (by have := hWn 1 Nat.one_le_two_pow; exact this)) (by omega) (hWn _ (by omega))
    have j0 : σ3.loc 0 = ((nv % 2^(ii+1) : ℕ) : ℤ) := by rw [hl3 0 (by omega)]; exact i0
    have j1 : σ3.loc 1 = pw := by rw [hl3 1 (by omega)]; exact i1
    have j2 : σ3.loc 2 = dst := by rw [hl3 2 (by omega)]; exact i2
    have j3 : σ3.loc 3 = n := by rw [hl3 3 (by omega)]; exact i3
    have j4 : σ3.loc 4 = j := by rw [hl3 4 (by omega)]; exact h4
    have hm3' : σ3.mem = σ2.mem := hm3
    refine IEnds.setG (x := 6) (z := ((2^ii : ℕ) : ℤ)) ?_ (by simp only [Expr.cost]; omega) fun σ4 h6 hl4 hm4 => ?_
    · exact ESR.load (ESR.addN (ESR.var j1) (ESR.var h5) (hW _ (by omega))) (by omega)
        (by rw [hm3']; exact hp6.1) hp6.2
    have k0 : σ4.loc 0 = ((nv % 2^(ii+1) : ℕ) : ℤ) := by rw [hl4 0 (by omega)]; exact j0
    have k1 : σ4.loc 1 = pw := by rw [hl4 1 (by omega)]; exact j1
    have k2 : σ4.loc 2 = dst := by rw [hl4 2 (by omega)]; exact j2
    have k3 : σ4.loc 3 = n := by rw [hl4 3 (by omega)]; exact j3
    have k4 : σ4.loc 4 = j := by rw [hl4 4 (by omega)]; exact j4
    have k5 : σ4.loc 5 = ii := by rw [hl4 5 (by omega)]; exact h5
    have hm4' : σ4.mem = σ2.mem := hm4.trans hm3'
    have hgw' : GWr μ σ4.mem r r2 (dst+ii+1) j (fun t => ((l2gBit nv (ii+1+t) : ℕ) : ℤ)) := by
      rw [hm4', show dst+ii+1 = dst+(ii+1) by omega]; exact hgw
    have hnj1 : n-(j+1) = ii := by omega
    have key : ∀ (σf : State) (rf : Set ℤ) (bv : ℕ), σf.loc 4 = j → σf.loc 0 = ((nv % 2^ii : ℕ) : ℤ) →
        σf.loc 1 = pw → σf.loc 2 = dst → σf.loc 3 = n → l2gBit nv ii = bv →
        σf.mem (dst+ii) = bv → (∀ z, z ≠ dst+ii → σf.mem z = σ4.mem z) →
        rf = insert ((dst+ii : ℕ) : ℤ) r2 →
        σf.loc 4 = j ∧ (Function.update σf.loc 4 ((j : ℤ)+1) 0 = ((nv % 2^(n-(j+1)) : ℕ) : ℤ) ∧
          Function.update σf.loc 4 ((j : ℤ)+1) 1 = pw ∧ Function.update σf.loc 4 ((j : ℤ)+1) 2 = dst ∧
          Function.update σf.loc 4 ((j : ℤ)+1) 3 = n ∧
          GWr μ σf.mem r rf (dst+(n-(j+1))) (j+1) (fun t => ((l2gBit nv (n-(j+1)+t) : ℕ) : ℤ))) := by
      intro σf rf bv q4 q0 q1 q2 q3 hb hm ho hr
      subst hr
      rw [hnj1]
      refine ⟨q4,?_,?_,?_,?_,?_⟩
      · simpa [Function.update_apply] using q0
      · simpa [Function.update_apply] using q1
      · simpa [Function.update_apply] using q2
      · simpa [Function.update_apply] using q3
      · refine GWr.cons (b := (bv : ℤ)) hgw' hm ho ?_ ?_
        · simp [← hb]
        · intro t ht; simp only [show ii+(t+1) = ii+1+t by omega]
    refine IEnds.l2vsIteLt (ESR.var k0) (ESR.var (by rw [h6]) : ESR lim σ4 r2 (v 6) ((2^ii : ℕ) : ℤ))
      (fun hlt => ?_) (fun hlt => ?_) (by simp only [Expr.cost]; omega)
    · have hlt' : nv % 2^(ii+1) < 2^ii := by exact_mod_cast hlt
      have hb0 : l2gBit nv ii = 0 := b1.mp hlt'
      refine IEnds.l2vsStoreL (b := dst+ii) (ESR.addN (ESR.var k2) (ESR.var k5) (hW _ (by omega)))
        (ESR.const (n := 0) (by omega)) (by omega) (by simp only [Expr.cost]; omega) ?_
      intro σf hlf hmf hof
      refine key σf _ 0 (by rw [hlf]; exact k4) (by rw [hlf, k0, b2 hb0]) (by rw [hlf]; exact k1) (by rw [hlf]; exact k2)
        (by rw [hlf]; exact k3) hb0 (by simpa using hmf) hof rfl
    · have hlt' : ¬ nv % 2^(ii+1) < 2^ii := by exact_mod_cast hlt
      have hb1 : l2gBit nv ii = 1 := by
        have := (not_congr b1).mp hlt'
        have h2 : nv / 2^ii % 2 < 2 := Nat.mod_lt _ (by norm_num)
        unfold l2gBit; omega
      refine IEnds.storeG (b := dst+ii) (ESR.addN (ESR.var k2) (ESR.var k5) (hW _ (by omega)))
        (ESR.const (n := 1) (hWn 1 Nat.one_le_two_pow)) (by omega) (by simp only [Expr.cost]; omega) fun σf hlf hmf hof => ?_
      have f4 : σf.loc 4 = j := by rw [hlf]; exact k4
      have f0 : σf.loc 0 = ((nv % 2^(ii+1) : ℕ) : ℤ) := by rw [hlf]; exact k0
      have f6 : σf.loc 6 = ((2^ii : ℕ) : ℤ) := by rw [hlf]; exact h6
      refine IEnds.l2vsSetL (x := 0) (e := v 0 -' v 6) (z := ((nv % 2^ii : ℕ) : ℤ)) ?_ (by simp only [Expr.cost]; omega) ?_
      · have := ESR.subN (lim := lim) (σ := σf) (r := insert ((dst+ii : ℕ) : ℤ) r2) (a := v 0) (b := v 6)
          (ESR.var f0) (ESR.var f6) (by omega) (hWn _ (by omega))
        have e : nv % 2^(ii+1) - 2^ii = nv % 2^ii := b3 hb1
        rw [e] at this; exact this
      · intro σg hg0 hlg hmg
        refine key σg _ 1 (by rw [hlg 4 (by omega)]; exact f4) hg0 (by rw [hlg 1 (by omega), hlf]; exact k1)
          (by rw [hlg 2 (by omega), hlf]; exact k2) (by rw [hlg 3 (by omega), hlf]; exact k3) hb1
          (by rw [hmg]; simpa using hmf) (fun z hz => by rw [hmg, hof z hz]) rfl
  · rintro σ' r' hl ⟨i0,i1,i2,i3,hgw⟩
    simpa using hgw
  · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,hgw⟩
    exact ⟨trivial,by simpa using i3,trivial⟩
  · exact hWn _ hnn
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesOk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the regional cap test `[yb, rb, rc, W, cp] ↦ [∀ r < rc, Σ_q yb_q rb_{rW+q} ≤ cap_r]`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The count of region `r` over the first `j` sites. -/
def l2gDot (fy rbf : ℕ → ℕ) (W r j : ℕ) : ℕ := ∑ q ∈ Finset.range j, fy q * rbf (r*W+q)

theorem l2gDot_le {fy rbf : ℕ → ℕ} (hy : ∀ q, fy q ≤ 1) (hr : ∀ i, rbf i ≤ 1) (W r j : ℕ) :
    l2gDot fy rbf W r j ≤ j := by
  induction j with
  | zero => simp [l2gDot]
  | succ j ih =>
    have : l2gDot fy rbf W r (j+1) = l2gDot fy rbf W r j + fy j * rbf (r*W+j) := by
      simp [l2gDot, Finset.sum_range_succ]
    rw [this]
    have := hy j; have := hr (r*W+j)
    have : fy j * rbf (r*W+j) ≤ 1 := by nlinarith
    omega

set_option maxHeartbeats 8000000 in
theorem l2gOk_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2gOkBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {yb rb rc W cp : ℕ} {fy rbf fcap : ℕ → ℕ}
    (hy : GRd μ r yb W (fun t => ((fy t : ℕ) : ℤ))) (hrb : GRd μ r rb (rc*W) (fun t => ((rbf t : ℕ) : ℤ)))
    (hcap : ∀ i < rc, μ (cp+3*i) = ((fcap i : ℕ) : ℤ) ∧ ((cp+3*i : ℕ) : ℤ) ∈ r)
    (hy1 : ∀ q, fy q ≤ 1) (hr1 : ∀ i, rbf i ≤ 1)
    (hys : yb+W ≤ lim.space) (hrbs : rb+rc*W ≤ lim.space) (hcps : cp+3*rc ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h3 : (3 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(yb : ℤ),(rb : ℤ),(rc : ℤ),(W : ℤ),(cp : ℤ)] μ r (rc*(24*W+27)+10)
      fun ret μ' r' => ret = (if ∀ i < rc, l2gDot fy rbf W i W ≤ fcap i then 1 else 0) ∧ μ' = μ ∧ r' = r := by
  refine IMeets.of_body hP ?_
  unfold l2gOkBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hk : ∀ m : ℕ, m ≤ 3 → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) h3
  set σ0 : State := ⟨frame [(yb : ℤ),(rb : ℤ),(rc : ℤ),(W : ℤ),(cp : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = yb := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = rb := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = rc := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = W := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = cp := by simp [hσ0,frame]
  refine IEnds.setG (x := 8) (z := 1) (ESR.const (n := 1) (hk 1 (by omega))) (by simp only [Expr.cost]; omega)
    fun σ1 h8 hl1 hm1 => ?_
  have g0 : σ1.loc 0 = yb := by rw [hl1 0 (by omega)]; exact f0
  have g1 : σ1.loc 1 = rb := by rw [hl1 1 (by omega)]; exact f1
  have g2 : σ1.loc 2 = rc := by rw [hl1 2 (by omega)]; exact f2
  have g3 : σ1.loc 3 = W := by rw [hl1 3 (by omega)]; exact f3
  have g4 : σ1.loc 4 = cp := by rw [hl1 4 (by omega)]; exact f4
  have hm1' : σ1.mem = μ := hm1
  clear hl1 hm1 f0 f1 f2 f3 f4
  refine IEnds.l2vsSeq (T₁ := rc*(24*W+27)+6) (Q₁ := fun σ' r' => σ'.loc 0 = yb ∧ σ'.loc 1 = rb ∧ σ'.loc 2 = rc ∧
      σ'.loc 3 = W ∧ σ'.loc 4 = cp ∧
      σ'.loc 8 = (if ∀ i < rc, l2gDot fy rbf W i W ≤ fcap i then 1 else 0) ∧ σ'.mem = μ ∧ r' = r)
    (IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = yb ∧ σ'.loc 1 = rb ∧ σ'.loc 2 = rc ∧
      σ'.loc 3 = W ∧ σ'.loc 4 = cp ∧
      σ'.loc 8 = (if ∀ i < j, l2gDot fy rbf W i W ≤ fcap i then 1 else 0) ∧ σ'.mem = μ ∧ r' = r)
      rc (fun _ => 24*W+19) ?_ ?_ ?_ ?_ ?_ ?_) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨by simpa using g0,by simpa using g1,by simpa using g2,by simpa using g3,by simpa using g4,?_,hm1',rfl⟩
    simp [h8]
  · rintro j σ2 r2 hj h5 ⟨i0,i1,i2,i3,i4,i8,im,hr⟩
    subst hr
    have hjrc : j < rc := hj
    have hWs : W ≤ lim.space ∨ W = 0 := by
      rcases Nat.eq_zero_or_pos W with h | h
      · exact Or.inr h
      · left; nlinarith
    have hcj := hcap j hjrc
    refine IEnds.setG (x := 7) (z := 0) (ESR.const (n := 0) (hk 0 (by omega))) (by simp only [Expr.cost]; omega)
      fun σ3 h7 hl3 hm3 => ?_
    have j0 : σ3.loc 0 = yb := by rw [hl3 0 (by omega)]; exact i0
    have j1 : σ3.loc 1 = rb := by rw [hl3 1 (by omega)]; exact i1
    have j2 : σ3.loc 2 = rc := by rw [hl3 2 (by omega)]; exact i2
    have j3 : σ3.loc 3 = W := by rw [hl3 3 (by omega)]; exact i3
    have j4 : σ3.loc 4 = cp := by rw [hl3 4 (by omega)]; exact i4
    have j5 : σ3.loc 5 = j := by rw [hl3 5 (by omega)]; exact h5
    have j8 : σ3.loc 8 = (if ∀ i < j, l2gDot fy rbf W i W ≤ fcap i then 1 else 0) := by
      rw [hl3 8 (by omega)]; exact i8
    have jm : σ3.mem = μ := hm3.trans im
    clear hl3 hm3 i0 i1 i2 i3 i4 i8 im h5
    refine IEnds.l2vsSeq (T₁ := 24*W+6) (Q₁ := fun σ' r' => σ'.loc 0 = yb ∧ σ'.loc 1 = rb ∧ σ'.loc 2 = rc ∧
        σ'.loc 3 = W ∧ σ'.loc 4 = cp ∧ σ'.loc 5 = j ∧
        σ'.loc 7 = ((l2gDot fy rbf W j W : ℕ) : ℤ) ∧
        σ'.loc 8 = (if ∀ i < j, l2gDot fy rbf W i W ≤ fcap i then 1 else 0) ∧ σ'.mem = μ ∧ r' = r2)
      (IEnds.forVar (I := fun q σ' r' => σ'.loc 0 = yb ∧ σ'.loc 1 = rb ∧ σ'.loc 2 = rc ∧
        σ'.loc 3 = W ∧ σ'.loc 4 = cp ∧ σ'.loc 5 = j ∧
        σ'.loc 7 = ((l2gDot fy rbf W j q : ℕ) : ℤ) ∧
        σ'.loc 8 = (if ∀ i < j, l2gDot fy rbf W i W ≤ fcap i then 1 else 0) ∧ σ'.mem = μ ∧ r' = r2)
        W (fun _ => 16) ?_ ?_ ?_ ?_ ?_ ?_) ?_ (by simp only [Expr.cost]; omega)
    · refine ⟨by simpa using j0,by simpa using j1,by simpa using j2,by simpa using j3,by simpa using j4,
        by simpa using j5,?_,by simpa using j8,jm,rfl⟩
      simp [l2gDot,h7]
    · rintro q σ5 r5 hq h6 ⟨i0,i1,i2,i3,i4,i5,i7,i8,im,hr⟩
      subst hr
      have hqW : q < W := hq
      have hjW : j*W+W ≤ rc*W := by nlinarith
      have hy' := hy q hqW
      have hr' := hrb (j*W+q) (by omega)
      have hdl := l2gDot_le hy1 hr1 W j q
      have hprod : fy q * rbf (j*W+q) ≤ 1 := by nlinarith [hy1 q, hr1 (j*W+q)]
      have lA : ESR lim σ5 r5 (M (v 0 +' v 6)) ((fy q : ℕ) : ℤ) :=
        ESR.load (ESR.addN (ESR.var i0) (ESR.var h6) (hW _ (by omega))) (by omega) (by rw [im]; exact hy'.1) hy'.2
      have addr : ESR lim σ5 r5 (v 1 +' v 5 *' v 3 +' v 6) ((rb+j*W+q : ℕ) : ℤ) :=
        ESR.addN (ESR.addN (ESR.var i1) (ESR.mulN (ESR.var i5) (ESR.var i3) (hW _ (by omega))) (hW _ (by omega)))
          (ESR.var h6) (hW _ (by omega))
      have lR : ESR lim σ5 r5 (M (v 1 +' v 5 *' v 3 +' v 6)) ((rbf (j*W+q) : ℕ) : ℤ) :=
        ESR.load addr (by omega) (by rw [im, Nat.add_assoc]; exact hr'.1) (by rw [Nat.add_assoc]; exact hr'.2)
      have hP : ESR lim σ5 r5 (M (v 0 +' v 6) *' M (v 1 +' v 5 *' v 3 +' v 6)) ((fy q * rbf (j*W+q) : ℕ) : ℤ) :=
        ESR.mulN lA lR (le_trans (by exact_mod_cast hprod) (hk 1 (by omega)))
      have hsum : l2gDot fy rbf W j (q+1) = l2gDot fy rbf W j q + fy q * rbf (j*W+q) := by
        simp [l2gDot, Finset.sum_range_succ]
      refine IEnds.l2vsSetL (x := 7) (e := v 7 +' M (v 0 +' v 6) *' M (v 1 +' v 5 *' v 3 +' v 6))
        (z := ((l2gDot fy rbf W j (q+1) : ℕ) : ℤ)) ?_ (by simp only [Expr.cost]; omega) fun σ6 h7' hl6 hm6 => ?_
      · rw [hsum]
        exact ESR.addN (ESR.var i7) hP (hW _ (by omega))
      · refine ⟨by rw [hl6 6 (by omega)]; exact h6,?_,?_,?_,?_,?_,?_,?_,?_,hm6.trans im,rfl⟩
        · simp [Function.update_apply, hl6 0 (by omega), i0]
        · simp [Function.update_apply, hl6 1 (by omega), i1]
        · simp [Function.update_apply, hl6 2 (by omega), i2]
        · simp [Function.update_apply, hl6 3 (by omega), i3]
        · simp [Function.update_apply, hl6 4 (by omega), i4]
        · simp [Function.update_apply, hl6 5 (by omega), i5]
        · simp [Function.update_apply, h7']
        · simp [Function.update_apply, hl6 8 (by omega), i8]
    · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i5,i7,i8,im,hr⟩
      exact ⟨i0,i1,i2,i3,i4,i5,i7,i8,im,hr⟩
    · rintro q σ' r' hq hl ⟨i0,i1,i2,i3,i4,i5,i7,i8,im,hr⟩
      exact ⟨trivial,by simpa using i3,trivial⟩
    · rcases hWs with h | h
      · exact hW W h
      · subst h; simpa using hk 0 (by omega)
    · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
    · rintro σ4 r4 ⟨k0,k1,k2,k3,k4,k5,k7,k8,km,hr⟩
      subst hr
      have hsplit : (∀ i < j+1, l2gDot fy rbf W i W ≤ fcap i) ↔
          ((∀ i < j, l2gDot fy rbf W i W ≤ fcap i) ∧ l2gDot fy rbf W j W ≤ fcap j) := by
        constructor
        · intro h; exact ⟨fun t ht => h t (by omega),h j (by omega)⟩
        · rintro ⟨h,h'⟩ t ht
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h1 | rfl
          · exact h t h1
          · exact h'
      have lC : ESR lim σ4 r4 (M (v 4 +' k 3 *' v 5)) ((fcap j : ℕ) : ℤ) :=
        ESR.load (ESR.addN (ESR.var k4) (ESR.mulN (ESR.const (n := 3) (hk 3 le_rfl)) (ESR.var k5) (hW _ (by omega)))
          (hW _ (by omega))) (by omega) (by rw [km]; exact hcj.1) hcj.2
      refine IEnds.l2vsIteLt lC (ESR.var k7) (fun hlt => ?_) (fun hlt => ?_) (by simp only [Expr.cost]; omega)
      · have hlt' : fcap j < l2gDot fy rbf W j W := by exact_mod_cast hlt
        refine IEnds.l2vsSetL (x := 8) (e := k 0) (z := 0) (ESR.const (n := 0) (hk 0 (by omega)))
          (by simp only [Expr.cost]; omega) fun σ7 h8' hl7 hm7 => ?_
        refine ⟨by rw [hl7 5 (by omega)]; exact k5,?_,?_,?_,?_,?_,?_,hm7.trans km,rfl⟩
        · simp [Function.update_apply, hl7 0 (by omega), k0]
        · simp [Function.update_apply, hl7 1 (by omega), k1]
        · simp [Function.update_apply, hl7 2 (by omega), k2]
        · simp [Function.update_apply, hl7 3 (by omega), k3]
        · simp [Function.update_apply, hl7 4 (by omega), k4]
        · have : ¬ ∀ i < j+1, l2gDot fy rbf W i W ≤ fcap i := fun h => by have := h j (by omega); omega
          simp only [Function.update_apply, show ¬ (8 : ℕ) = 5 by omega, ite_false, h8', this]
      · have hlt' : ¬ fcap j < l2gDot fy rbf W j W := by exact_mod_cast hlt
        refine IEnds.skip ⟨k5,?_,?_,?_,?_,?_,?_,km,rfl⟩
        · simpa [Function.update_apply] using k0
        · simpa [Function.update_apply] using k1
        · simpa [Function.update_apply] using k2
        · simpa [Function.update_apply] using k3
        · simpa [Function.update_apply] using k4
        · simp only [Function.update_apply, show ¬ (8 : ℕ) = 5 by omega, ite_false, k8, hsplit]
          have : l2gDot fy rbf W j W ≤ fcap j := by omega
          simp [this]
  · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i8,im,hr⟩
    exact ⟨i0,i1,i2,i3,i4,i8,im,hr⟩
  · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,i4,i8,im,hr⟩
    exact ⟨trivial,by simpa using i2,trivial⟩
  · exact hW rc (by nlinarith [Nat.zero_le W, Nat.zero_le rc, show W ≥ 0 from Nat.zero_le W]) |> fun h => h
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; nlinarith
  · rintro σ' r' ⟨i0,i1,i2,i3,i4,i8,im,hr⟩
    refine IEnds.l2vsSetL (x := 0) (e := v 8) (z := (if ∀ i < rc, l2gDot fy rbf W i W ≤ fcap i then 1 else 0))
      (ESR.var i8) (by simp only [Expr.cost]; omega) fun σf hf hlf hmf => ?_
    exact ⟨hf,hmf.trans im,hr⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesImg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the image `[pw, yb, g1, M, W] ↦ Σ_{i<M} (Σ_q yb_q Γ_{iq} mod 2) 2^i`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The partial image over the first `j` rows. -/
def l2gImgSum (fy fg : ℕ → ℕ) (W j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, (l2gDot fy fg W i W % 2) * 2^i

theorem l2gImgSum_lt (fy fg : ℕ → ℕ) (W j : ℕ) : l2gImgSum fy fg W j < 2^j := by
  induction j with
  | zero => simp [l2gImgSum]
  | succ j ih =>
    have : l2gImgSum fy fg W (j+1) = l2gImgSum fy fg W j + (l2gDot fy fg W j W % 2) * 2^j := by
      simp [l2gImgSum, Finset.sum_range_succ]
    rw [this, pow_succ]
    have : l2gDot fy fg W j W % 2 ≤ 1 := by omega
    nlinarith

theorem l2gImgSum_le {fy fg : ℕ → ℕ} {W j M : ℕ} (hj : j+1 ≤ M) :
    l2gImgSum fy fg W j + (l2gDot fy fg W j W % 2) * 2^j ≤ 2^M ∧ (l2gDot fy fg W j W % 2) * 2^j ≤ 2^M := by
  have h1 := l2gImgSum_lt fy fg W j
  have h2 : 2^(j+1) ≤ 2^M := Nat.pow_le_pow_right (by norm_num) hj
  rw [pow_succ] at h2
  have h3 : l2gDot fy fg W j W % 2 ≤ 1 := by omega
  have h4 : (l2gDot fy fg W j W % 2) * 2^j ≤ 2^j := by nlinarith [Nat.zero_le (2^j)]
  constructor <;> omega

theorem l2g_tog (D g : ℕ) (hg : g ≤ 1) :
    D % 2 + g - 2*(D%2)*g = (D+g) % 2 ∧ 2*(D%2)*g ≤ D%2+g := by
  have h : D % 2 = 0 ∨ D % 2 = 1 := by omega
  interval_cases g <;> rcases h with h | h <;> omega

set_option maxHeartbeats 8000000 in
theorem l2gImg_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2gImgBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {pw yb g1 mM W : ℕ} {fy fg : ℕ → ℕ}
    (hpw : GRd μ r pw mM (fun t => ((2^t : ℕ) : ℤ)))
    (hy : GRd μ r yb W (fun t => ((fy t : ℕ) : ℤ))) (hg : GRd μ r g1 (mM*W) (fun t => ((fg t : ℕ) : ℤ)))
    (hy1 : ∀ q, fy q ≤ 1) (hg1 : ∀ i, fg i ≤ 1)
    (hpws : pw+mM ≤ lim.space) (hys : yb+W ≤ lim.space) (hgs : g1+mM*W ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^mM : ℕ) : ℤ) ≤ lim.word) (h2 : (2 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(pw : ℤ),(yb : ℤ),(g1 : ℤ),(mM : ℤ),(W : ℤ)] μ r (mM*(32*W+25)+10)
      fun ret μ' r' => ret = ((l2gImgSum fy fg W mM : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r := by
  refine IMeets.of_body hP ?_
  unfold l2gImgBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hWn : ∀ z : ℕ, z ≤ 2^mM → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hMM : mM ≤ 2^mM := (Nat.lt_two_pow_self).le
  have hk : ∀ m : ℕ, m ≤ 2 → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) h2
  set σ0 : State := ⟨frame [(pw : ℤ),(yb : ℤ),(g1 : ℤ),(mM : ℤ),(W : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = pw := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = yb := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = g1 := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = mM := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = W := by simp [hσ0,frame]
  refine IEnds.setG (x := 7) (z := 0) (ESR.const (n := 0) (hk 0 (by omega))) (by simp only [Expr.cost]; omega)
    fun σ1 h7 hl1 hm1 => ?_
  have g0' : σ1.loc 0 = pw := by rw [hl1 0 (by omega)]; exact f0
  have g1' : σ1.loc 1 = yb := by rw [hl1 1 (by omega)]; exact f1
  have g2' : σ1.loc 2 = g1 := by rw [hl1 2 (by omega)]; exact f2
  have g3' : σ1.loc 3 = mM := by rw [hl1 3 (by omega)]; exact f3
  have g4' : σ1.loc 4 = W := by rw [hl1 4 (by omega)]; exact f4
  have hm1' : σ1.mem = μ := hm1
  clear hl1 hm1 f0 f1 f2 f3 f4
  refine IEnds.l2vsSeq (T₁ := mM*(32*W+25)+6) (Q₁ := fun σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = yb ∧ σ'.loc 2 = g1 ∧
      σ'.loc 3 = mM ∧ σ'.loc 4 = W ∧ σ'.loc 7 = ((l2gImgSum fy fg W mM : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
    (IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = yb ∧ σ'.loc 2 = g1 ∧
      σ'.loc 3 = mM ∧ σ'.loc 4 = W ∧ σ'.loc 7 = ((l2gImgSum fy fg W j : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
      mM (fun _ => 32*W+17) ?_ ?_ ?_ ?_ ?_ ?_) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨by simpa using g0',by simpa using g1',by simpa using g2',by simpa using g3',by simpa using g4',?_,hm1',rfl⟩
    simp [h7, l2gImgSum]
  · rintro j σ2 r2 hj h5 ⟨i0,i1,i2,i3,i4,i7,im,hr⟩
    subst hr
    have hjM : j < mM := hj
    have hjW : j*W+W ≤ mM*W := by nlinarith
    refine IEnds.setG (x := 8) (z := 0) (ESR.const (n := 0) (hk 0 (by omega))) (by simp only [Expr.cost]; omega)
      fun σ3 h8 hl3 hm3 => ?_
    have j0 : σ3.loc 0 = pw := by rw [hl3 0 (by omega)]; exact i0
    have j1 : σ3.loc 1 = yb := by rw [hl3 1 (by omega)]; exact i1
    have j2 : σ3.loc 2 = g1 := by rw [hl3 2 (by omega)]; exact i2
    have j3 : σ3.loc 3 = mM := by rw [hl3 3 (by omega)]; exact i3
    have j4 : σ3.loc 4 = W := by rw [hl3 4 (by omega)]; exact i4
    have j5 : σ3.loc 5 = j := by rw [hl3 5 (by omega)]; exact h5
    have j7 : σ3.loc 7 = ((l2gImgSum fy fg W j : ℕ) : ℤ) := by rw [hl3 7 (by omega)]; exact i7
    have jm : σ3.mem = μ := hm3.trans im
    clear hl3 hm3 i0 i1 i2 i3 i4 i7 im h5
    refine IEnds.l2vsSeq (T₁ := 32*W+6) (Q₁ := fun σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = yb ∧ σ'.loc 2 = g1 ∧
        σ'.loc 3 = mM ∧ σ'.loc 4 = W ∧ σ'.loc 5 = j ∧ σ'.loc 7 = ((l2gImgSum fy fg W j : ℕ) : ℤ) ∧
        σ'.loc 8 = ((l2gDot fy fg W j W % 2 : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r2)
      (IEnds.forVar (I := fun q σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = yb ∧ σ'.loc 2 = g1 ∧
        σ'.loc 3 = mM ∧ σ'.loc 4 = W ∧ σ'.loc 5 = j ∧ σ'.loc 7 = ((l2gImgSum fy fg W j : ℕ) : ℤ) ∧
        σ'.loc 8 = ((l2gDot fy fg W j q % 2 : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r2)
        W (fun _ => 24) ?_ ?_ ?_ ?_ ?_ ?_) ?_ (by simp only [Expr.cost]; omega)
    · refine ⟨by simpa using j0,by simpa using j1,by simpa using j2,by simpa using j3,by simpa using j4,
        by simpa using j5,by simpa using j7,?_,jm,rfl⟩
      simp [l2gDot,h8]
    · rintro q σ5 r5 hq h6 ⟨i0,i1,i2,i3,i4,i5,i7,i8,im,hr⟩
      subst hr
      have hqW : q < W := hq
      have hy' := hy q hqW
      have hr' := hg (j*W+q) (by omega)
      have hdl := l2gDot_le hy1 hg1 W j q
      have hprod : fy q * fg (j*W+q) ≤ 1 := by nlinarith [hy1 q, hg1 (j*W+q)]
      have lA : ESR lim σ5 r5 (M (v 1 +' v 6)) ((fy q : ℕ) : ℤ) :=
        ESR.load (ESR.addN (ESR.var i1) (ESR.var h6) (hW _ (by omega))) (by omega) (by rw [im]; exact hy'.1) hy'.2
      have addr : ESR lim σ5 r5 (v 2 +' v 5 *' v 4 +' v 6) ((g1+j*W+q : ℕ) : ℤ) :=
        ESR.addN (ESR.addN (ESR.var i2) (ESR.mulN (ESR.var i5) (ESR.var i4) (hW _ (by omega))) (hW _ (by omega)))
          (ESR.var h6) (hW _ (by omega))
      have lR : ESR lim σ5 r5 (M (v 2 +' v 5 *' v 4 +' v 6)) ((fg (j*W+q) : ℕ) : ℤ) :=
        ESR.load addr (by omega) (by rw [im, Nat.add_assoc]; exact hr'.1) (by rw [Nat.add_assoc]; exact hr'.2)
      have hP : ESR lim σ5 r5 (M (v 1 +' v 6) *' M (v 2 +' v 5 *' v 4 +' v 6)) ((fy q * fg (j*W+q) : ℕ) : ℤ) :=
        ESR.mulN lA lR (le_trans (by exact_mod_cast hprod) (hk 1 (by omega)))
      have hsum : l2gDot fy fg W j (q+1) = l2gDot fy fg W j q + fy q * fg (j*W+q) := by
        simp [l2gDot, Finset.sum_range_succ]
      obtain ⟨tg1,tg2⟩ := l2g_tog (l2gDot fy fg W j q) (fy q * fg (j*W+q)) hprod
      refine IEnds.setG (x := 9) (z := ((fy q * fg (j*W+q) : ℕ) : ℤ)) hP (by simp only [Expr.cost]; omega)
        fun σ6 h9 hl6 hm6 => ?_
      have k8 : σ6.loc 8 = ((l2gDot fy fg W j q % 2 : ℕ) : ℤ) := by rw [hl6 8 (by omega)]; exact i8
      have hsub : ESR lim σ6 r5 (v 8 +' v 9 -' k 2 *' v 8 *' v 9)
          ((l2gDot fy fg W j q % 2 + fy q * fg (j*W+q) - 2*(l2gDot fy fg W j q % 2)*(fy q * fg (j*W+q)) : ℕ) : ℤ) :=
        ESR.subN (ESR.addN (ESR.var k8) (ESR.var h9) (hk 2 (by omega) |> fun _ => hW _ (by omega)))
          (ESR.mulN (ESR.mulN (ESR.const (n := 2) (hk 2 le_rfl)) (ESR.var k8) (hW _ (by omega))) (ESR.var h9)
            (hW _ (by omega))) tg2 (hW _ (by omega))
      refine IEnds.l2vsSetL (x := 8) (e := v 8 +' v 9 -' k 2 *' v 8 *' v 9)
        (z := ((l2gDot fy fg W j (q+1) % 2 : ℕ) : ℤ)) ?_ (by simp only [Expr.cost]; omega) fun σ7 h8' hl7 hm7 => ?_
      · rw [hsum, ← tg1] at *; exact hsub
      · refine ⟨by rw [hl7 6 (by omega), hl6 6 (by omega)]; exact h6,?_,?_,?_,?_,?_,?_,?_,?_,(hm7.trans hm6).trans im,rfl⟩
        · simp [Function.update_apply, hl7 0 (by omega), hl6 0 (by omega), i0]
        · simp [Function.update_apply, hl7 1 (by omega), hl6 1 (by omega), i1]
        · simp [Function.update_apply, hl7 2 (by omega), hl6 2 (by omega), i2]
        · simp [Function.update_apply, hl7 3 (by omega), hl6 3 (by omega), i3]
        · simp [Function.update_apply, hl7 4 (by omega), hl6 4 (by omega), i4]
        · simp [Function.update_apply, hl7 5 (by omega), hl6 5 (by omega), i5]
        · simp [Function.update_apply, hl7 7 (by omega), hl6 7 (by omega), i7]
        · simp [Function.update_apply, h8']
    · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i5,i7,i8,im,hr⟩
      exact ⟨i0,i1,i2,i3,i4,i5,i7,i8,im,hr⟩
    · rintro q σ' r' hq hl ⟨i0,i1,i2,i3,i4,i5,i7,i8,im,hr⟩
      exact ⟨trivial,by simpa using i4,trivial⟩
    · have : W ≤ lim.space := by omega
      exact hW W this
    · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
    · rintro σ4 r4 ⟨k0,k1,k2,k3,k4,k5,k7,k8,km,hr⟩
      subst hr
      obtain ⟨le1,le2⟩ := l2gImgSum_le (fy := fy) (fg := fg) (W := W) (j := j) (M := mM) hjM
      have hp := hpw j hjM
      have hmul : ESR lim σ4 r4 (v 8 *' M (v 0 +' v 5)) (((l2gDot fy fg W j W % 2) * 2^j : ℕ) : ℤ) :=
        ESR.mulN (ESR.var k8) (ESR.load (ESR.addN (ESR.var k0) (ESR.var k5) (hW _ (by omega))) (by omega)
          (by rw [km]; exact hp.1) hp.2) (hWn _ le2)
      refine IEnds.l2vsSetL (x := 7) (e := v 7 +' v 8 *' M (v 0 +' v 5))
        (z := ((l2gImgSum fy fg W (j+1) : ℕ) : ℤ)) ?_ (by simp only [Expr.cost]; omega) fun σ5 h7' hl5 hm5 => ?_
      · have := ESR.addN (ESR.var k7) hmul (hWn _ le1)
        have hs : l2gImgSum fy fg W (j+1) = l2gImgSum fy fg W j + (l2gDot fy fg W j W % 2) * 2^j := by
          simp [l2gImgSum, Finset.sum_range_succ]
        rw [hs]; exact this
      · refine ⟨by rw [hl5 5 (by omega)]; exact k5,?_,?_,?_,?_,?_,?_,hm5.trans km,rfl⟩
        · simp [Function.update_apply, hl5 0 (by omega), k0]
        · simp [Function.update_apply, hl5 1 (by omega), k1]
        · simp [Function.update_apply, hl5 2 (by omega), k2]
        · simp [Function.update_apply, hl5 3 (by omega), k3]
        · simp [Function.update_apply, hl5 4 (by omega), k4]
        · simp [Function.update_apply, h7']
  · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i7,im,hr⟩
    exact ⟨i0,i1,i2,i3,i4,i7,im,hr⟩
  · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,i4,i7,im,hr⟩
    exact ⟨trivial,by simpa using i3,trivial⟩
  · exact hWn _ hMM
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; nlinarith
  · rintro σ' r' ⟨i0,i1,i2,i3,i4,i7,im,hr⟩
    refine IEnds.l2vsSetL (x := 0) (e := v 7) (z := ((l2gImgSum fy fg W mM : ℕ) : ℤ))
      (ESR.var i7) (by simp only [Expr.cost]; omega) fun σf hf hlf hmf => ?_
    exact ⟨hf,hmf.trans im,hr⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesSub` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the subset test `[yb, qb, W] ↦ [∀ q < W, yb_q ≤ qb_q]`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2gSub_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2gSubBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {yb qb W : ℕ} {fy fq : ℕ → ℕ}
    (hy : GRd μ r yb W (fun t => ((fy t : ℕ) : ℤ))) (hq : GRd μ r qb W (fun t => ((fq t : ℕ) : ℤ)))
    (hys : yb+W ≤ lim.space) (hqs : qb+W ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h2 : (2 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(yb : ℤ),(qb : ℤ),(W : ℤ)] μ r (20*W+10)
      fun ret μ' r' => ret = (if ∀ t < W, fy t ≤ fq t then 1 else 0) ∧ μ' = μ ∧ r' = r := by
  refine IMeets.of_body hP ?_
  unfold l2gSubBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hWn : (W : ℤ) ≤ lim.word := hW W (by omega)
  have hk : ∀ m : ℕ, m ≤ 2 → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) h2
  set σ0 : State := ⟨frame [(yb : ℤ),(qb : ℤ),(W : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = yb := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = qb := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = W := by simp [hσ0,frame]
  refine IEnds.setG (x := 3) (z := 1) (ESR.const (n := 1) (hk 1 (by omega))) (by simp only [Expr.cost]; omega)
    fun σ1 h3 hl1 hm1 => ?_
  have g0 : σ1.loc 0 = yb := by rw [hl1 0 (by omega)]; exact f0
  have g1 : σ1.loc 1 = qb := by rw [hl1 1 (by omega)]; exact f1
  have g2 : σ1.loc 2 = W := by rw [hl1 2 (by omega)]; exact f2
  have hm1' : σ1.mem = μ := hm1
  refine IEnds.l2vsSeq (T₁ := 20*W+6) (Q₁ := fun σ' r' => σ'.loc 0 = yb ∧ σ'.loc 1 = qb ∧ σ'.loc 2 = W ∧
      σ'.loc 3 = (if ∀ t < W, fy t ≤ fq t then 1 else 0) ∧ σ'.mem = μ ∧ r' = r)
    (IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = yb ∧ σ'.loc 1 = qb ∧ σ'.loc 2 = W ∧
      σ'.loc 3 = (if ∀ t < j, fy t ≤ fq t then 1 else 0) ∧ σ'.mem = μ ∧ r' = r)
      W (fun _ => 12) ?_ ?_ ?_ ?_ ?_ ?_) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨by simpa using g0,by simpa using g1,by simpa using g2,?_,hm1',rfl⟩
    simp [h3]
  · rintro j σ2 r2 hj h4 ⟨i0,i1,i2,i3,im,hr⟩
    subst hr
    have a1 := hy j hj
    have a2 := hq j hj
    have lY : ESR lim σ2 r2 (M (v 0 +' v 4)) ((fy j : ℕ) : ℤ) :=
      ESR.load (ESR.addN (ESR.var i0) (ESR.var h4) (hW _ (by omega))) (by omega) (by rw [im]; exact a1.1) a1.2
    have lQ : ESR lim σ2 r2 (M (v 1 +' v 4)) ((fq j : ℕ) : ℤ) :=
      ESR.load (ESR.addN (ESR.var i1) (ESR.var h4) (hW _ (by omega))) (by omega) (by rw [im]; exact a2.1) a2.2
    have hsplit : (∀ t < j+1, fy t ≤ fq t) ↔ ((∀ t < j, fy t ≤ fq t) ∧ fy j ≤ fq j) := by
      constructor
      · intro h; exact ⟨fun t ht => h t (by omega),h j (by omega)⟩
      · rintro ⟨h,h'⟩ t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h1 | rfl
        · exact h t h1
        · exact h'
    refine IEnds.l2vsIteLt lQ lY (fun hlt => ?_) (fun hlt => ?_) (by simp only [Expr.cost]; omega)
    · have hlt' : fq j < fy j := by exact_mod_cast hlt
      refine IEnds.l2vsSetL (x := 3) (e := k 0) (z := 0) (ESR.const (n := 0) (hk 0 (by omega)))
        (by simp only [Expr.cost]; omega) fun σ3 h3' hl3 hm3 => ?_
      refine ⟨by rw [hl3 4 (by omega)]; exact h4,?_,?_,?_,?_,hm3.trans im,rfl⟩
      · simp [Function.update_apply, hl3 0 (by omega), i0]
      · simp [Function.update_apply, hl3 1 (by omega), i1]
      · simp [Function.update_apply, hl3 2 (by omega), i2]
      · have : ¬ ∀ t < j+1, fy t ≤ fq t := fun h => by have := h j (by omega); omega
        simp only [Function.update_apply, show ¬ (3 : ℕ) = 4 by omega, ite_false, h3', this]
    · have hlt' : ¬ fq j < fy j := by exact_mod_cast hlt
      refine IEnds.skip ⟨h4,?_,?_,?_,?_,im,rfl⟩
      · simpa [Function.update_apply] using i0
      · simpa [Function.update_apply] using i1
      · simpa [Function.update_apply] using i2
      · simp only [Function.update_apply]
        simp only [show ¬ (3 : ℕ) = 4 by omega, ite_false, i3, hsplit]
        have : fy j ≤ fq j := by omega
        simp [this]
  · rintro σ' r' hl ⟨i0,i1,i2,i3,im,hr⟩
    exact ⟨i0,i1,i2,i3,im,hr⟩
  · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,im,hr⟩
    exact ⟨trivial,by simpa using i2,trivial⟩
  · exact hWn
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  · rintro σ' r' ⟨i0,i1,i2,i3,im,hr⟩
    refine IEnds.l2vsSetL (x := 0) (e := v 3) (z := (if ∀ t < W, fy t ≤ fq t then 1 else 0)) (ESR.var i3)
      (by simp only [Expr.cost]; omega) fun σf hf hlf hmf => ?_
    exact ⟨hf,hmf.trans im,hr⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesXor` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the xor of three bit arrays `[pw, a, b, c, n] ↦ x ^^^ y ^^^ z`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2gBit_lt (w i : ℕ) : l2gBit w i < 2 := Nat.mod_lt _ (by norm_num)

theorem l2gBit_xor (a b i : ℕ) : l2gBit (a ^^^ b) i = (l2gBit a i + l2gBit b i) % 2 := by
  have h := Nat.testBit_xor a b i
  simp only [Nat.testBit_eq_decide_div_mod_eq] at h
  have ha := l2gBit_lt a i
  have hb := l2gBit_lt b i
  have hc := l2gBit_lt (a ^^^ b) i
  unfold l2gBit at *
  generalize a / 2^i % 2 = x at *
  generalize b / 2^i % 2 = y at *
  generalize (a ^^^ b) / 2^i % 2 = z at *
  have hx : x = 0 ∨ x = 1 := by omega
  have hy : y = 0 ∨ y = 1 := by omega
  have hz : z = 0 ∨ z = 1 := by omega
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp at h ⊢

theorem l2g_sum_bits (n w : ℕ) : ∑ i ∈ Finset.range n, l2gBit w i * 2^i = w % 2^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]
    unfold l2gBit
    rw [Nat.mul_comm]

theorem l2g_xor3_sum {n x y z : ℕ} (hx : x < 2^n) (hy : y < 2^n) (hz : z < 2^n) :
    ∑ i ∈ Finset.range n, ((l2gBit x i + l2gBit y i + l2gBit z i) % 2) * 2^i = x ^^^ y ^^^ z := by
  have h := l2g_sum_bits n (x ^^^ y ^^^ z)
  rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx hy) hz)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [l2gBit_xor, l2gBit_xor]
  have := l2gBit_lt x i; have := l2gBit_lt y i
  congr 1; omega

/-- The partial sums of the xor. -/
def l2gXorSum (x y z j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, ((l2gBit x i + l2gBit y i + l2gBit z i) % 2) * 2^i

theorem l2gXorSum_lt (x y z j : ℕ) : l2gXorSum x y z j < 2^j := by
  induction j with
  | zero => simp [l2gXorSum]
  | succ j ih =>
    have : l2gXorSum x y z (j+1) = l2gXorSum x y z j + ((l2gBit x j + l2gBit y j + l2gBit z j) % 2) * 2^j := by
      simp [l2gXorSum, Finset.sum_range_succ]
    rw [this, pow_succ]
    have : (l2gBit x j + l2gBit y j + l2gBit z j) % 2 ≤ 1 := by omega
    nlinarith

theorem l2gXorSum_le {x y z j n : ℕ} (hj : j+1 ≤ n) :
    l2gXorSum x y z j + ((l2gBit x j + l2gBit y j + l2gBit z j) % 2) * 2^j ≤ 2^n ∧
    ((l2gBit x j + l2gBit y j + l2gBit z j) % 2) * 2^j ≤ 2^n := by
  have h1 := l2gXorSum_lt x y z j
  have h2 : 2^(j+1) ≤ 2^n := Nat.pow_le_pow_right (by norm_num) hj
  rw [pow_succ] at h2
  have h3 : (l2gBit x j + l2gBit y j + l2gBit z j) % 2 ≤ 1 := by omega
  have h4 : ((l2gBit x j + l2gBit y j + l2gBit z j) % 2) * 2^j ≤ 2^j := by nlinarith [Nat.zero_le (2^j)]
  constructor <;> omega

theorem l2gXor_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2gXorBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {pw a b c n x y z : ℕ} (hx : x < 2^n) (hy : y < 2^n) (hz : z < 2^n)
    (hpw : GRd μ r pw n (fun t => ((2^t : ℕ) : ℤ)))
    (ha : GRd μ r a n (fun t => ((l2gBit x t : ℕ) : ℤ))) (hb : GRd μ r b n (fun t => ((l2gBit y t : ℕ) : ℤ)))
    (hc : GRd μ r c n (fun t => ((l2gBit z t : ℕ) : ℤ)))
    (hpws : pw+n ≤ lim.space) (has : a+n ≤ lim.space) (hbs : b+n ≤ lim.space) (hcs : c+n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^n : ℕ) : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(pw : ℤ),(a : ℤ),(b : ℤ),(c : ℤ),(n : ℤ)] μ r (42*n+12)
      fun ret μ' r' => ret = ((x ^^^ y ^^^ z : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r := by
  refine IMeets.of_body hP ?_
  unfold l2gXorBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hWn : ∀ z : ℕ, z ≤ 2^n → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hnn : n ≤ 2^n := (Nat.lt_two_pow_self).le
  have hk : ∀ m : ℕ, m ≤ 4 → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) h4
  set σ0 : State := ⟨frame [(pw : ℤ),(a : ℤ),(b : ℤ),(c : ℤ),(n : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = pw := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = a := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = b := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = c := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = n := by simp [hσ0,frame]
  refine IEnds.setG (x := 6) (z := 0) (ESR.const (n := 0) (hk 0 (by omega))) (by simp only [Expr.cost]; omega)
    fun σ1 h6 hl1 hm1 => ?_
  have g0 : σ1.loc 0 = pw := by rw [hl1 0 (by omega)]; exact f0
  have g1 : σ1.loc 1 = a := by rw [hl1 1 (by omega)]; exact f1
  have g2 : σ1.loc 2 = b := by rw [hl1 2 (by omega)]; exact f2
  have g3 : σ1.loc 3 = c := by rw [hl1 3 (by omega)]; exact f3
  have g4 : σ1.loc 4 = n := by rw [hl1 4 (by omega)]; exact f4
  have hm1' : σ1.mem = μ := hm1
  refine IEnds.l2vsSeq (T₁ := 42*n+6) (Q₁ := fun σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = a ∧ σ'.loc 2 = b ∧
      σ'.loc 3 = c ∧ σ'.loc 4 = n ∧ σ'.loc 6 = ((l2gXorSum x y z n : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
    (IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = a ∧ σ'.loc 2 = b ∧
      σ'.loc 3 = c ∧ σ'.loc 4 = n ∧ σ'.loc 6 = ((l2gXorSum x y z j : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
      n (fun _ => 34) ?_ ?_ ?_ ?_ ?_ ?_) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨by simpa using g0,by simpa using g1,by simpa using g2,by simpa using g3,by simpa using g4,?_,hm1',rfl⟩
    simp [l2gXorSum,h6]
  · rintro j σ2 r2 hj h5 ⟨i0,i1,i2,i3,i4,i6,im,rfl⟩
    have hjn : j < n := hj
    have hp2 : 2^j ≤ 2^n := Nat.pow_le_pow_right (by norm_num) hjn.le
    have hSl := l2gXorSum_lt x y z j
    have hSs : l2gXorSum x y z (j+1) = l2gXorSum x y z j + ((l2gBit x j + l2gBit y j + l2gBit z j) % 2) * 2^j := by
      simp [l2gXorSum, Finset.sum_range_succ]
    have hp2' : 2^(j+1) ≤ 2^n := Nat.pow_le_pow_right (by norm_num) hjn
    rw [pow_succ] at hp2'
    have r1 := hpw j hjn; have r2' := ha j hjn; have r3 := hb j hjn; have r4 := hc j hjn
    have bx := l2gBit_lt x j; have by' := l2gBit_lt y j; have bz := l2gBit_lt z j
    have lA : ESR lim σ2 r2 (M (v 1 +' v 5)) ((l2gBit x j : ℕ) : ℤ) :=
      ESR.load (ESR.addN (ESR.var i1) (ESR.var h5) (hW _ (by omega))) (by omega) (by rw [im]; exact r2'.1) r2'.2
    have lB : ESR lim σ2 r2 (M (v 2 +' v 5)) ((l2gBit y j : ℕ) : ℤ) :=
      ESR.load (ESR.addN (ESR.var i2) (ESR.var h5) (hW _ (by omega))) (by omega) (by rw [im]; exact r3.1) r3.2
    have lC : ESR lim σ2 r2 (M (v 3 +' v 5)) ((l2gBit z j : ℕ) : ℤ) :=
      ESR.load (ESR.addN (ESR.var i3) (ESR.var h5) (hW _ (by omega))) (by omega) (by rw [im]; exact r4.1) r4.2
    refine IEnds.setG (x := 7) (z := ((l2gBit x j + l2gBit y j + l2gBit z j : ℕ) : ℤ))
      (ESR.addN (ESR.addN lA lB (hk _ (by omega))) lC (hk _ (by omega))) (by simp only [Expr.cost]; omega)
      fun σ3 h7 hl3 hm3 => ?_
    have j0 : σ3.loc 0 = pw := by rw [hl3 0 (by omega)]; exact i0
    have j1 : σ3.loc 1 = a := by rw [hl3 1 (by omega)]; exact i1
    have j2 : σ3.loc 2 = b := by rw [hl3 2 (by omega)]; exact i2
    have j3 : σ3.loc 3 = c := by rw [hl3 3 (by omega)]; exact i3
    have j4 : σ3.loc 4 = n := by rw [hl3 4 (by omega)]; exact i4
    have j5 : σ3.loc 5 = j := by rw [hl3 5 (by omega)]; exact h5
    have j6 : σ3.loc 6 = ((l2gXorSum x y z j : ℕ) : ℤ) := by rw [hl3 6 (by omega)]; exact i6
    have jm : σ3.mem = μ := hm3.trans im
    refine IEnds.l2vsSeq (T₁ := 8) (Q₁ := fun σ' r' => σ'.loc 7 = (((l2gBit x j + l2gBit y j + l2gBit z j) % 2 : ℕ) : ℤ) ∧
        (∀ y, y ≠ 7 → σ'.loc y = σ3.loc y) ∧ σ'.mem = σ3.mem ∧ r' = r2)
      (IEnds.l2vsIteLt (ESR.var h7) (ESR.const (n := 2) (hk 2 (by omega))) (fun hlt => ?_) (fun hlt => ?_)
        (by simp only [Expr.cost]; omega)) ?_ (by simp only [Expr.cost]; omega)
    · have hlt' : l2gBit x j + l2gBit y j + l2gBit z j < 2 := by exact_mod_cast hlt
      refine IEnds.skip ⟨?_,fun y _ => rfl,rfl,rfl⟩
      rw [h7]; congr 1; omega
    · have hlt' : ¬ l2gBit x j + l2gBit y j + l2gBit z j < 2 := by exact_mod_cast hlt
      refine IEnds.l2vsSetL (x := 7) (e := v 7 -' k 2)
        (z := (((l2gBit x j + l2gBit y j + l2gBit z j) % 2 : ℕ) : ℤ))
        (by
          have := ESR.subN (lim := lim) (σ := σ3) (r := r2) (a := v 7) (b := k 2) (ESR.var h7)
            (ESR.const (n := 2) (hk 2 (by omega))) (by omega) (hk _ (by omega))
          convert this using 2; omega)
        (by simp only [Expr.cost]; omega) fun σ' h7' hl' hm' => ⟨h7',hl',hm',rfl⟩
    · rintro σ4 r4' ⟨k7,kl,kmem,hr⟩
      subst r4'
      have k5 : σ4.loc 5 = j := by rw [kl 5 (by omega)]; exact j5
      have k6 : σ4.loc 6 = ((l2gXorSum x y z j : ℕ) : ℤ) := by rw [kl 6 (by omega)]; exact j6
      have k0 : σ4.loc 0 = pw := by rw [kl 0 (by omega)]; exact j0
      have k1 : σ4.loc 1 = a := by rw [kl 1 (by omega)]; exact j1
      have k2 : σ4.loc 2 = b := by rw [kl 2 (by omega)]; exact j2
      have k3 : σ4.loc 3 = c := by rw [kl 3 (by omega)]; exact j3
      have k4 : σ4.loc 4 = n := by rw [kl 4 (by omega)]; exact j4
      have km : σ4.mem = μ := kmem.trans jm
      clear j0 j1 j2 j3 j4 j5 j6 kl hl3 hm3 kmem i0 i1 i2 i3 i4 i6 h5 h7
      obtain ⟨le1,le2⟩ := l2gXorSum_le (x := x) (y := y) (z := z) (j := j) (n := n) hjn
      have hmul : ESR lim σ4 r2 (v 7 *' M (v 0 +' v 5)) ((((l2gBit x j + l2gBit y j + l2gBit z j) % 2) * 2^j : ℕ) : ℤ) :=
        ESR.mulN (ESR.var k7) (ESR.load (ESR.addN (ESR.var k0) (ESR.var k5) (hW _ (by omega))) (by omega)
          (by rw [km]; exact r1.1) r1.2) (hWn _ le2)
      refine IEnds.l2vsSetL (x := 6) (e := v 6 +' v 7 *' M (v 0 +' v 5))
        (z := ((l2gXorSum x y z (j+1) : ℕ) : ℤ)) ?_ (by simp only [Expr.cost]; omega) fun σ5 h6' hl5 hm5 => ?_
      · have := ESR.addN (ESR.var k6) hmul (hWn _ le1)
        rw [hSs]; exact this
      · refine ⟨by rw [hl5 5 (by omega)]; exact k5,?_,?_,?_,?_,?_,?_,hm5.trans km,rfl⟩
        · simp [Function.update_apply, hl5 0 (by omega), k0]
        · simp [Function.update_apply, hl5 1 (by omega), k1]
        · simp [Function.update_apply, hl5 2 (by omega), k2]
        · simp [Function.update_apply, hl5 3 (by omega), k3]
        · simp [Function.update_apply, hl5 4 (by omega), k4]
        · simp [Function.update_apply, h6']
  · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i6,im,rfl⟩
    exact ⟨i0,i1,i2,i3,i4,i6,im,rfl⟩
  · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,i4,i6,im,rfl⟩
    exact ⟨trivial,by simpa using i4,trivial⟩
  · exact hWn _ hnn
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  · rintro σ' r' ⟨i0,i1,i2,i3,i4,i6,im,rfl⟩
    refine IEnds.l2vsSetL (x := 0) (e := v 6) (z := ((l2gXorSum x y z n : ℕ) : ℤ)) (ESR.var i6)
      (by simp only [Expr.cost]; omega) fun σf hf hlf hmf => ?_
    refine ⟨?_,hmf.trans im,rfl⟩
    rw [hf]
    have := l2g_xor3_sum hx hy hz
    simp only [l2gXorSum, this]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesTab` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the table of a block `gtab`

`[pw, qb, yb, g1, rb, rc, cp, G, M, W]`: zero `G[0 … 2^M)` and set `G[img y] := 1` for every
`y < 2^W` with `y ⊆ Q` (`qb`) whose regional counts meet the caps.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- `[a, a+la)` and `[b, b+lb)` are disjoint. -/
def L2GDj (a la b lb : ℕ) : Prop := a+la ≤ b ∨ b+lb ≤ a

/-- A subset `y ⊆ Q` of the block whose regional counts meet the caps. -/
def l2gGood (fq rbf fcap : ℕ → ℕ) (W rc y : ℕ) : Prop :=
  (∀ t < W, l2gBit y t ≤ fq t) ∧ ∀ i < rc, l2gDot (l2gBit y) rbf W i W ≤ fcap i

open Classical in
/-- The table after the first `y` subsets. -/
def l2gTabUpTo (fq fg rbf fcap : ℕ → ℕ) (W rc mM y a : ℕ) : ℕ :=
  if ∃ y' < y, l2gGood fq rbf fcap W rc y' ∧ l2gImgSum (l2gBit y') fg W mM = a then 1 else 0

open Classical in
theorem l2gTabUpTo_succ (fq fg rbf fcap : ℕ → ℕ) (W rc mM y a : ℕ) :
    l2gTabUpTo fq fg rbf fcap W rc mM (y+1) a =
      if l2gGood fq rbf fcap W rc y ∧ l2gImgSum (l2gBit y) fg W mM = a then 1
      else l2gTabUpTo fq fg rbf fcap W rc mM y a := by
  unfold l2gTabUpTo
  by_cases h : l2gGood fq rbf fcap W rc y ∧ l2gImgSum (l2gBit y) fg W mM = a
  · rw [if_pos h, if_pos ⟨y,by omega,h⟩]
  · rw [if_neg h]
    have : (∃ y' < y+1, l2gGood fq rbf fcap W rc y' ∧ l2gImgSum (l2gBit y') fg W mM = a) ↔
        ∃ y' < y, l2gGood fq rbf fcap W rc y' ∧ l2gImgSum (l2gBit y') fg W mM = a := by
      constructor
      · rintro ⟨y',hy',hg⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy' with h1 | rfl
        · exact ⟨y',h1,hg⟩
        · exact absurd hg h
      · rintro ⟨y',hy',hg⟩; exact ⟨y',by omega,hg⟩
    simp only [this]

/-- The inputs of `gtab`. -/
structure L2GTabIn (μ : ℕ → ℤ) (r : Set ℤ) (lim : Limits) (pw qb yb g1 rb rc cp G mM W : ℕ)
    (fq fg rbf fcap : ℕ → ℕ) : Prop where
  hpw : GRd μ r pw (W+1) (fun t => ((2^t : ℕ) : ℤ))
  hqb : GRd μ r qb W (fun t => ((fq t : ℕ) : ℤ))
  hg : GRd μ r g1 (mM*W) (fun t => ((fg t : ℕ) : ℤ))
  hrb : GRd μ r rb (rc*W) (fun t => ((rbf t : ℕ) : ℤ))
  hcap : ∀ i < rc, μ (cp+3*i) = ((fcap i : ℕ) : ℤ) ∧ ((cp+3*i : ℕ) : ℤ) ∈ r
  hq1 : ∀ q, fq q ≤ 1
  hg1 : ∀ i, fg i ≤ 1
  hr1 : ∀ i, rbf i ≤ 1
  hMW : mM ≤ W
  sY : yb+W ≤ lim.space
  sG : G+2^mM ≤ lim.space
  sPw : pw+(W+1) ≤ lim.space
  sQ : qb+W ≤ lim.space
  sG1 : g1+mM*W ≤ lim.space
  sRb : rb+rc*W ≤ lim.space
  sCp : cp+3*rc ≤ lim.space
  dYPw : L2GDj yb W pw (W+1)
  dYQ : L2GDj yb W qb W
  dYG1 : L2GDj yb W g1 (mM*W)
  dYRb : L2GDj yb W rb (rc*W)
  dYCp : L2GDj yb W cp (3*rc)
  dYG : L2GDj yb W G (2^mM)
  dGPw : L2GDj G (2^mM) pw (W+1)
  dGQ : L2GDj G (2^mM) qb W
  dGG1 : L2GDj G (2^mM) g1 (mM*W)
  dGRb : L2GDj G (2^mM) rb (rc*W)
  dGCp : L2GDj G (2^mM) cp (3*rc)

/-- The time of `gtab`. -/
def l2gTabTime (mM W rc : ℕ) : ℕ :=
  16*2^mM + 2^W*(52*W+74+rc*(24*W+27)+mM*(32*W+25)+11) + 30

/-- The result of `gtab`: the table is written, the scratch band `yb` is spoiled. -/
def L2GTabOut (μ μ' : ℕ → ℤ) (r r' : Set ℤ) (yb G W mM : ℕ) (T : ℕ → ℕ) : Prop :=
  (∀ a < 2^mM, μ' (G+a) = ((T a : ℕ) : ℤ) ∧ ((G+a : ℕ) : ℤ) ∈ r') ∧
  (∀ z, (z < G ∨ G+2^mM ≤ z) → (z < yb ∨ yb+W ≤ z) → μ' z = μ z) ∧ r ⊆ r'

theorem L2GTabOut.rd {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {yb G W mM X lx : ℕ} {T : ℕ → ℕ} {f : ℕ → ℤ}
    (h : L2GTabOut μ μ' r r' yb G W mM T) (hX : GRd μ r X lx f) (dG : L2GDj G (2^mM) X lx)
    (dY : L2GDj yb W X lx) : GRd μ' r' X lx f := fun t ht =>
  ⟨by rw [h.2.1 _ (by unfold L2GDj at dG; omega) (by unfold L2GDj at dY; omega)]; exact (hX t ht).1,
    h.2.2 (hX t ht).2⟩

theorem L2GTabOut.yb {μ μ1 μ2 : ℕ → ℤ} {r r1 r2 : Set ℤ} {yb G W mM : ℕ} {T : ℕ → ℕ} {f : ℕ → ℤ}
    (h : L2GTabOut μ μ1 r r1 yb G W mM T) (hw : GWr μ1 μ2 r1 r2 yb W f) (dYG : L2GDj yb W G (2^mM)) :
    L2GTabOut μ μ2 r r2 yb G W mM T := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun a ha => ⟨?_,hw.2.2.1 (h1 a ha).2⟩,fun z hz1 hz2 => ?_,h3.trans hw.2.2.1⟩
  · rw [hw.2.1 _ (by unfold L2GDj at dYG; omega)]; exact (h1 a ha).1
  · rw [hw.2.1 z (by omega)]; exact h2 z hz1 hz2

theorem L2GTabOut.put {μ μ1 μ2 : ℕ → ℤ} {r r1 r2 : Set ℤ} {yb G W mM a0 : ℕ} {T : ℕ → ℕ}
    (h : L2GTabOut μ μ1 r r1 yb G W mM T) (ha : a0 < 2^mM) (hm : μ2 (G+a0) = 1)
    (ho : ∀ z, z ≠ G+a0 → μ2 z = μ1 z) (hr : r2 = insert ((G+a0 : ℕ) : ℤ) r1) :
    L2GTabOut μ μ2 r r2 yb G W mM (fun a => if a = a0 then 1 else T a) := by
  obtain ⟨h1,h2,h3⟩ := h
  subst hr
  refine ⟨fun a ha' => ?_,fun z hz1 hz2 => ?_,h3.trans (Set.subset_insert _ _)⟩
  · by_cases haa : a = a0
    · subst haa; simp [hm]
    · rw [ho _ (by omega)]
      exact ⟨by simpa [haa] using (h1 a ha').1,Set.mem_insert_of_mem _ (h1 a ha').2⟩
  · rw [ho z (by omega)]; exact h2 z hz1 hz2

theorem GWr.snoc {μ μ2 μ3 : ℕ → ℤ} {r r2 : Set ℤ} {p m : ℕ} {f : ℕ → ℤ}
    (h : GWr μ μ2 r r2 p m f) (hb : μ3 (p+m) = f m) (ho : ∀ z, z ≠ p+m → μ3 z = μ2 z) :
    GWr μ μ3 r (insert ((p+m : ℕ) : ℤ) r2) p (m+1) f := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨fun t ht => ?_,fun z hz => ?_,h3.trans (Set.subset_insert _ _),fun t ht => ?_⟩
  · by_cases htm : t = m
    · subst htm; exact hb
    · rw [ho _ (by omega)]; exact h1 t (by omega)
  · rw [ho z (by omega)]; exact h2 z (by omega)
  · by_cases htm : t = m
    · subst htm; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (h4 t (by omega))

theorem l2gTab_imeets {lim : Limits} {P : Program} {d p pB pS pO pI : ℕ}
    (hP : P[p]? = some (l2gTabBody pB pS pO pI)) (hB : P[pB]? = some l2gBitsBody)
    (hS : P[pS]? = some l2gSubBody) (hO : P[pO]? = some l2gOkBody) (hI : P[pI]? = some l2gImgBody)
    (hd : d < lim.depth) {μ : ℕ → ℤ} {r : Set ℤ} {pw qb yb g1 rb rc cp G mM W : ℕ}
    {fq fg rbf fcap : ℕ → ℕ} (hin : L2GTabIn μ r lim pw qb yb g1 rb rc cp G mM W fq fg rbf fcap)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^W : ℕ) : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(pw : ℤ),(qb : ℤ),(yb : ℤ),(g1 : ℤ),(rb : ℤ),(rc : ℤ),(cp : ℤ),(G : ℤ),(mM : ℤ),(W : ℤ)]
      μ r (l2gTabTime mM W rc)
      fun _ μ' r' => L2GTabOut μ μ' r r' yb G W mM (l2gTabUpTo fq fg rbf fcap W rc mM (2^W)) := by
  refine IMeets.of_body hP ?_
  unfold l2gTabBody
  obtain ⟨hpw,hqb,hg,hrb,hcap,hq1,hg1,hr1,hMW,sY,sG,sPw,sQ,sG1,sRb,sCp,dYPw,dYQ,dYG1,dYRb,dYCp,dYG,dGPw,dGQ,dGG1,dGRb,dGCp⟩ := hin
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hW2 : ∀ z : ℕ, z ≤ 2^W → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hMW2 : 2^mM ≤ 2^W := Nat.pow_le_pow_right (by norm_num) hMW
  have hk : ∀ m : ℕ, m ≤ 4 → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) h4
  set σ0 : State := ⟨frame [(pw : ℤ),(qb : ℤ),(yb : ℤ),(g1 : ℤ),(rb : ℤ),(rc : ℤ),(cp : ℤ),(G : ℤ),(mM : ℤ),(W : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = pw := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = qb := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = yb := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = g1 := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = rb := by simp [hσ0,frame]
  have f5 : σ0.loc 5 = rc := by simp [hσ0,frame]
  have f6 : σ0.loc 6 = cp := by simp [hσ0,frame]
  have f7 : σ0.loc 7 = G := by simp [hσ0,frame]
  have f8 : σ0.loc 8 = mM := by simp [hσ0,frame]
  have f9 : σ0.loc 9 = W := by simp [hσ0,frame]
  refine IEnds.l2vsSeq (T₁ := 16*2^mM+9) (Q₁ := fun σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = qb ∧ σ'.loc 2 = yb ∧
      σ'.loc 3 = g1 ∧ σ'.loc 4 = rb ∧ σ'.loc 5 = rc ∧ σ'.loc 6 = cp ∧ σ'.loc 7 = G ∧ σ'.loc 8 = mM ∧
      σ'.loc 9 = W ∧ GWr μ σ'.mem r r' G (2^mM) (fun _ => 0))
    (IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = qb ∧ σ'.loc 2 = yb ∧
      σ'.loc 3 = g1 ∧ σ'.loc 4 = rb ∧ σ'.loc 5 = rc ∧ σ'.loc 6 = cp ∧ σ'.loc 7 = G ∧ σ'.loc 8 = mM ∧
      σ'.loc 9 = W ∧ GWr μ σ'.mem r r' G j (fun _ => 0))
      (2^mM) (fun _ => 5) ?_ ?_ ?_ ?_ ?_ ?_) ?_ (by unfold l2gTabTime; omega)
  · refine ⟨by simpa using f0,by simpa using f1,by simpa using f2,by simpa using f3,by simpa using f4,
      by simpa using f5,by simpa using f6,by simpa using f7,by simpa using f8,by simpa using f9,
      fun t ht => absurd ht (by omega),fun z _ => rfl,subset_rfl,fun t ht => absurd ht (by omega)⟩
  · rintro j σ2 r2 hj h10 ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,hgw⟩
    have hjG : j < 2^mM := hj
    refine IEnds.l2vsStoreL (b := G+j) (ESR.addN (ESR.var i7) (ESR.var h10) (hW _ (by omega)))
      (ESR.const (n := 0) (hk 0 (by omega))) (by omega) (by simp only [Expr.cost]; omega) ?_
    intro σ3 hl3 hm3 ho3
    refine ⟨by rw [hl3]; exact h10,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [Function.update_apply, hl3, i0]
    · simpa [Function.update_apply, hl3, i1]
    · simpa [Function.update_apply, hl3, i2]
    · simpa [Function.update_apply, hl3, i3]
    · simpa [Function.update_apply, hl3, i4]
    · simpa [Function.update_apply, hl3, i5]
    · simpa [Function.update_apply, hl3, i6]
    · simpa [Function.update_apply, hl3, i7]
    · simpa [Function.update_apply, hl3, i8]
    · simpa [Function.update_apply, hl3, i9]
    · exact GWr.snoc hgw (by simpa using hm3) (fun z hz => ho3 z hz)
  · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,hgw⟩
    exact ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,hgw⟩
  · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,hgw⟩
    have hp := hpw (mM) (by omega)
    have hp2 : GRd σ'.mem r' pw (W+1) (fun t => ((2^t : ℕ) : ℤ)) :=
      GRd.of_wr hpw hgw (by unfold L2GDj at dGPw; omega)
    exact ESR.load (ESR.addN (ESR.var i0) (ESR.var i8) (hW _ (by omega))) (by omega)
      ((hp2 mM (by omega)).1) ((hp2 mM (by omega)).2)
  · exact hW2 _ hMW2
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  · rintro σ1 r1 ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,hgw⟩
    have hout0 : L2GTabOut μ σ1.mem r r1 yb G W mM (l2gTabUpTo fq fg rbf fcap W rc mM 0) := by
      refine ⟨fun a ha => ⟨?_,hgw.2.2.2 a ha⟩,fun z hz1 hz2 => hgw.2.1 z (by omega),hgw.2.2.1⟩
      rw [hgw.1 a ha]; simp [l2gTabUpTo]
    clear hgw
    refine IEnds.forVar (I := fun y σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = qb ∧ σ'.loc 2 = yb ∧
      σ'.loc 3 = g1 ∧ σ'.loc 4 = rb ∧ σ'.loc 5 = rc ∧ σ'.loc 6 = cp ∧ σ'.loc 7 = G ∧ σ'.loc 8 = mM ∧
      σ'.loc 9 = W ∧ L2GTabOut μ σ'.mem r r' yb G W mM (l2gTabUpTo fq fg rbf fcap W rc mM y))
      (2^W) (fun _ => 52*W+74+rc*(24*W+27)+mM*(32*W+25)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨by simpa using i0,by simpa using i1,by simpa using i2,by simpa using i3,by simpa using i4,
        by simpa using i5,by simpa using i6,by simpa using i7,by simpa using i8,by simpa using i9,hout0⟩
    · rintro y σ2 r2 hy h10 ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,hout⟩
      have hyW : y < 2^W := hy
      have rPw := hout.rd hpw (by unfold L2GDj at dGPw ⊢; omega) (by unfold L2GDj at dYPw ⊢; omega)
      have rQ := hout.rd hqb (by unfold L2GDj at dGQ ⊢; omega) (by unfold L2GDj at dYQ ⊢; omega)
      have rG1 := hout.rd hg (by unfold L2GDj at dGG1 ⊢; omega) (by unfold L2GDj at dYG1 ⊢; omega)
      have rRb := hout.rd hrb (by unfold L2GDj at dGRb ⊢; omega) (by unfold L2GDj at dYRb ⊢; omega)
      have rCp : ∀ i < rc, σ2.mem (cp+3*i) = ((fcap i : ℕ) : ℤ) ∧ ((cp+3*i : ℕ) : ℤ) ∈ r2 := fun i hi =>
        ⟨by rw [hout.2.1 _ (by unfold L2GDj at dGCp; omega) (by unfold L2GDj at dYCp; omega)]; exact (hcap i hi).1,
          hout.2.2 (hcap i hi).2⟩
      refine IEnds.callG (x := 11) (T' := 32*W+6)
        (R := fun _ μ' r' => GWr σ2.mem μ' r2 r' yb W (fun t => ((l2gBit y t : ℕ) : ℤ)))
        (l2gBits_imeets hB hyW (rPw.mono subset_rfl (by omega)) (by omega) sY (by unfold L2GDj at dYPw; omega) hsw
          (hW2 _ le_rfl))
        (.cons (ESR.var h10) (.cons (ESR.var i0) (.cons (ESR.var i2) (.cons (ESR.var i9) .nil)))) hd
        (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
      intro ret μ1 r1 hR σ3 h11 hl3 hm3
      have hout1 : L2GTabOut μ σ3.mem r r1 yb G W mM (l2gTabUpTo fq fg rbf fcap W rc mM y) := by
        rw [hm3]; exact hout.yb hR (by unfold L2GDj at dYG ⊢; omega)
      have hyrd : GRd σ3.mem r1 yb W (fun t => ((l2gBit y t : ℕ) : ℤ)) := by rw [hm3]; exact hR.rd
      have k0 : σ3.loc 0 = pw := by rw [hl3 0 (by omega)]; exact i0
      have k1 : σ3.loc 1 = qb := by rw [hl3 1 (by omega)]; exact i1
      have k2 : σ3.loc 2 = yb := by rw [hl3 2 (by omega)]; exact i2
      have k3 : σ3.loc 3 = g1 := by rw [hl3 3 (by omega)]; exact i3
      have k4 : σ3.loc 4 = rb := by rw [hl3 4 (by omega)]; exact i4
      have k5 : σ3.loc 5 = rc := by rw [hl3 5 (by omega)]; exact i5
      have k6 : σ3.loc 6 = cp := by rw [hl3 6 (by omega)]; exact i6
      have k7 : σ3.loc 7 = G := by rw [hl3 7 (by omega)]; exact i7
      have k8 : σ3.loc 8 = mM := by rw [hl3 8 (by omega)]; exact i8
      have k9 : σ3.loc 9 = W := by rw [hl3 9 (by omega)]; exact i9
      have k10 : σ3.loc 10 = y := by rw [hl3 10 (by omega)]; exact h10
      clear hl3 hm3 i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 h10 hR hout rPw rQ rG1 rRb rCp
      have qQ := hout1.rd hqb (by unfold L2GDj at dGQ ⊢; omega) (by unfold L2GDj at dYQ ⊢; omega)
      have qG1 := hout1.rd hg (by unfold L2GDj at dGG1 ⊢; omega) (by unfold L2GDj at dYG1 ⊢; omega)
      have qRb := hout1.rd hrb (by unfold L2GDj at dGRb ⊢; omega) (by unfold L2GDj at dYRb ⊢; omega)
      have qPw := hout1.rd hpw (by unfold L2GDj at dGPw ⊢; omega) (by unfold L2GDj at dYPw ⊢; omega)
      have qCp : ∀ i < rc, σ3.mem (cp+3*i) = ((fcap i : ℕ) : ℤ) ∧ ((cp+3*i : ℕ) : ℤ) ∈ r1 := fun i hi =>
        ⟨by rw [hout1.2.1 _ (by unfold L2GDj at dGCp; omega) (by unfold L2GDj at dYCp; omega)]; exact (hcap i hi).1,
          hout1.2.2 (hcap i hi).2⟩
      refine IEnds.callG (x := 11) (T' := 20*W+10)
        (R := fun ret μ' r' => ret = (if ∀ t < W, l2gBit y t ≤ fq t then 1 else 0) ∧ μ' = σ3.mem ∧ r' = r1)
        (l2gSub_imeets hS hyrd qQ sY sQ hsw (hk 2 (by omega)))
        (.cons (ESR.var k2) (.cons (ESR.var k1) (.cons (ESR.var k9) .nil))) hd
        (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
      intro ret2 μ2 r2' ⟨hret2,hμ2,hr2'⟩ σ4 h11' hl4 hm4
      subst hr2'
      have hm4' : σ4.mem = σ3.mem := hm4.trans hμ2
      have m0 : σ4.loc 0 = pw := by rw [hl4 0 (by omega)]; exact k0
      have m1 : σ4.loc 1 = qb := by rw [hl4 1 (by omega)]; exact k1
      have m2 : σ4.loc 2 = yb := by rw [hl4 2 (by omega)]; exact k2
      have m3 : σ4.loc 3 = g1 := by rw [hl4 3 (by omega)]; exact k3
      have m4 : σ4.loc 4 = rb := by rw [hl4 4 (by omega)]; exact k4
      have m5 : σ4.loc 5 = rc := by rw [hl4 5 (by omega)]; exact k5
      have m6 : σ4.loc 6 = cp := by rw [hl4 6 (by omega)]; exact k6
      have m7 : σ4.loc 7 = G := by rw [hl4 7 (by omega)]; exact k7
      have m8 : σ4.loc 8 = mM := by rw [hl4 8 (by omega)]; exact k8
      have m9 : σ4.loc 9 = W := by rw [hl4 9 (by omega)]; exact k9
      have m10 : σ4.loc 10 = y := by rw [hl4 10 (by omega)]; exact k10
      clear hl4 hm4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 hμ2
      have fin : ∀ (σf : State) (rf : Set ℤ), σf.loc 0 = pw → σf.loc 1 = qb → σf.loc 2 = yb → σf.loc 3 = g1 →
          σf.loc 4 = rb → σf.loc 5 = rc → σf.loc 6 = cp → σf.loc 7 = G → σf.loc 8 = mM → σf.loc 9 = W →
          σf.loc 10 = y →
          L2GTabOut μ σf.mem r rf yb G W mM (l2gTabUpTo fq fg rbf fcap W rc mM (y+1)) →
          σf.loc 10 = y ∧ (Function.update σf.loc 10 ((y : ℤ)+1) 0 = pw ∧ Function.update σf.loc 10 ((y : ℤ)+1) 1 = qb ∧
            Function.update σf.loc 10 ((y : ℤ)+1) 2 = yb ∧ Function.update σf.loc 10 ((y : ℤ)+1) 3 = g1 ∧
            Function.update σf.loc 10 ((y : ℤ)+1) 4 = rb ∧ Function.update σf.loc 10 ((y : ℤ)+1) 5 = rc ∧
            Function.update σf.loc 10 ((y : ℤ)+1) 6 = cp ∧ Function.update σf.loc 10 ((y : ℤ)+1) 7 = G ∧
            Function.update σf.loc 10 ((y : ℤ)+1) 8 = mM ∧ Function.update σf.loc 10 ((y : ℤ)+1) 9 = W ∧
            L2GTabOut μ σf.mem r rf yb G W mM (l2gTabUpTo fq fg rbf fcap W rc mM (y+1))) := by
        intro σf rf a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ho
        refine ⟨a10,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,ho⟩ <;> simpa [Function.update_apply]
      refine IEnds.l2vsIteEq (ESR.var h11') (ESR.const (n := 1) (hk 1 (by omega))) (fun heq => ?_) (fun hne => ?_)
        (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
      · have hsubset : ∀ t < W, l2gBit y t ≤ fq t := by
          by_contra hc
          rw [hret2, if_neg hc] at heq
          simp at heq
        have hy1' : ∀ q, l2gBit y q ≤ 1 := fun q => by have := l2gBit_lt y q; omega
        refine IEnds.callG (x := 11) (T' := rc*(24*W+27)+10)
          (R := fun ret μ' r' => ret = (if ∀ i < rc, l2gDot (l2gBit y) rbf W i W ≤ fcap i then 1 else 0) ∧
            μ' = σ3.mem ∧ r' = r2')
          (by rw [hm4']; exact l2gOk_imeets hO hyrd qRb qCp hy1' hr1 sY sRb sCp hsw (hk 3 (by omega)))
          (.cons (ESR.var m2) (.cons (ESR.var m4) (.cons (ESR.var m5) (.cons (ESR.var m9)
            (.cons (ESR.var m6) .nil))))) hd
          (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
        intro ret3 μ3 r3 ⟨hret3,hμ3,hr3⟩ σ5 h11'' hl5 hm5
        obtain rfl := hr3.symm
        have hm5' : σ5.mem = σ3.mem := hm5.trans hμ3
        have n0 : σ5.loc 0 = pw := by rw [hl5 0 (by omega)]; exact m0
        have n1 : σ5.loc 1 = qb := by rw [hl5 1 (by omega)]; exact m1
        have n2 : σ5.loc 2 = yb := by rw [hl5 2 (by omega)]; exact m2
        have n3 : σ5.loc 3 = g1 := by rw [hl5 3 (by omega)]; exact m3
        have n4 : σ5.loc 4 = rb := by rw [hl5 4 (by omega)]; exact m4
        have n5 : σ5.loc 5 = rc := by rw [hl5 5 (by omega)]; exact m5
        have n6 : σ5.loc 6 = cp := by rw [hl5 6 (by omega)]; exact m6
        have n7 : σ5.loc 7 = G := by rw [hl5 7 (by omega)]; exact m7
        have n8 : σ5.loc 8 = mM := by rw [hl5 8 (by omega)]; exact m8
        have n9 : σ5.loc 9 = W := by rw [hl5 9 (by omega)]; exact m9
        have n10 : σ5.loc 10 = y := by rw [hl5 10 (by omega)]; exact m10
        clear hl5 hm5 hμ3 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10
        refine IEnds.l2vsIteEq (ESR.var h11'') (ESR.const (n := 1) (hk 1 (by omega))) (fun heq3 => ?_)
          (fun hne3 => ?_) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
        · have hcaps : ∀ i < rc, l2gDot (l2gBit y) rbf W i W ≤ fcap i := by
            by_contra hc
            rw [hret3, if_neg hc] at heq3
            simp at heq3
          have hgood : l2gGood fq rbf fcap W rc y := ⟨hsubset,hcaps⟩
          have hMW' : mM ≤ W+1 := by omega
          refine IEnds.callG (x := 12) (T' := mM*(32*W+25)+10)
            (R := fun ret μ' r' => ret = ((l2gImgSum (l2gBit y) fg W mM : ℕ) : ℤ) ∧ μ' = σ3.mem ∧ r' = r2')
            (by rw [hm5']; exact l2gImg_imeets hI (qPw.mono subset_rfl (by omega)) hyrd qG1 hy1' hg1 (by omega) sY sG1 hsw (hW2 _ hMW2) (hk 2 (by omega)))
            (.cons (ESR.var n0) (.cons (ESR.var n2) (.cons (ESR.var n3) (.cons (ESR.var n8)
              (.cons (ESR.var n9) .nil))))) hd
            (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
          intro ret4 μ4 r4 ⟨hret4,hμ4,hr4⟩ σ6 h12 hl6 hm6
          obtain rfl := hr4.symm
          have hm6' : σ6.mem = σ3.mem := hm6.trans hμ4
          have hlt : l2gImgSum (l2gBit y) fg W mM < 2^mM := l2gImgSum_lt _ _ _ _
          have o7 : σ6.loc 7 = G := by rw [hl6 7 (by omega)]; exact n7
          refine IEnds.l2vsStoreL (b := G+l2gImgSum (l2gBit y) fg W mM) (e := k 1) (z := ((1 : ℕ) : ℤ))
            (a := v 7 +' v 12)
            (by rw [hret4] at h12; exact ESR.addN (ESR.var o7) (ESR.var h12) (hW _ (by omega)))
            (ESR.const (n := 1) (hk 1 (by omega))) (by omega) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
          intro σ7 hl7 hm7 ho7
          have hsame : (fun a => if a = l2gImgSum (l2gBit y) fg W mM then 1 else l2gTabUpTo fq fg rbf fcap W rc mM y a) =
              l2gTabUpTo fq fg rbf fcap W rc mM (y+1) := by
            funext a
            rw [l2gTabUpTo_succ]
            by_cases haa : a = l2gImgSum (l2gBit y) fg W mM
            · simp [haa, hgood]
            · have : ¬ (l2gGood fq rbf fcap W rc y ∧ l2gImgSum (l2gBit y) fg W mM = a) := fun h => haa h.2.symm
              rw [if_neg haa, if_neg this]
          have hbase : L2GTabOut μ σ6.mem r r2' yb G W mM (l2gTabUpTo fq fg rbf fcap W rc mM y) := by
            rw [hm6']; exact hout1
          have hput := L2GTabOut.put (a0 := l2gImgSum (l2gBit y) fg W mM) hbase hlt (by simpa using hm7) ho7 rfl
          rw [hsame] at hput
          exact fin σ7 _ (by rw [hl7, hl6 0 (by omega)]; exact n0) (by rw [hl7, hl6 1 (by omega)]; exact n1)
            (by rw [hl7, hl6 2 (by omega)]; exact n2) (by rw [hl7, hl6 3 (by omega)]; exact n3)
            (by rw [hl7, hl6 4 (by omega)]; exact n4) (by rw [hl7, hl6 5 (by omega)]; exact n5)
            (by rw [hl7, hl6 6 (by omega)]; exact n6) (by rw [hl7, hl6 7 (by omega)]; exact n7)
            (by rw [hl7, hl6 8 (by omega)]; exact n8) (by rw [hl7, hl6 9 (by omega)]; exact n9)
            (by rw [hl7, hl6 10 (by omega)]; exact n10) hput
        · have hng : ¬ l2gGood fq rbf fcap W rc y := by
            intro hg'
            apply hne3
            rw [hret3, if_pos hg'.2]; rfl
          have hsame : l2gTabUpTo fq fg rbf fcap W rc mM (y+1) = l2gTabUpTo fq fg rbf fcap W rc mM y := by
            funext a; rw [l2gTabUpTo_succ, if_neg (fun h => hng h.1)]
          refine IEnds.skip ?_
          exact fin σ5 r2' n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 (by rw [hsame, hm5']; exact hout1)
      · have hng : ¬ l2gGood fq rbf fcap W rc y := by
          intro hg'
          apply hne
          rw [hret2, if_pos hg'.1]; rfl
        have hsame : l2gTabUpTo fq fg rbf fcap W rc mM (y+1) = l2gTabUpTo fq fg rbf fcap W rc mM y := by
          funext a; rw [l2gTabUpTo_succ, if_neg (fun h => hng h.1)]
        refine IEnds.skip ?_
        exact fin σ4 r2' m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 (by rw [hsame, hm4']; exact hout1)
    · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,hout⟩
      exact hout
    · rintro y σ' r' hy hl ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,i9,hout⟩
      have hp2 := hout.rd hpw (by unfold L2GDj at dGPw ⊢; omega) (by unfold L2GDj at dYPw ⊢; omega)
      exact ESR.load (ESR.addN (ESR.var i0) (ESR.var i9) (hW _ (by omega))) (by omega)
        ((hp2 W (by omega)).1) ((hp2 W (by omega)).2)
    · exact hW2 _ le_rfl
    · unfold l2gTabTime
      simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
      generalize 52*W+74+rc*(24*W+27)+mM*(32*W+25) = X
      have e : 1+1+1+1+X+7 = X+11 := by omega
      rw [e]; omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesGate` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the gate scan `gate`

`[pw, G, sp, ti, outp, hb, sib, stb, M]`: for every `h < 2^M`,
`mem[outp+h] := [G[h] = 1 ∧ ∀ t < ti, G[h ^^^ S_ti ^^^ S_t] = 0]`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Classical in
/-- The gate of the address `h`. -/
def l2gGateVal (T S : ℕ → ℕ) (ti h : ℕ) : ℕ :=
  if T h = 1 ∧ ∀ t < ti, T (h ^^^ S ti ^^^ S t) = 0 then 1 else 0

/-- The frame of the scan after `k` outputs: everything but the output prefix and the three scratch
bands is kept. -/
def L2GGFr (μ mem : ℕ → ℤ) (outp k hb sib stb m : ℕ) : Prop :=
  ∀ z, (z < outp ∨ outp+k ≤ z) → (z < hb ∨ hb+m ≤ z) → (z < sib ∨ sib+m ≤ z) →
    (z < stb ∨ stb+m ≤ z) → mem z = μ z

/-- The time of `gate`. -/
def l2gGateTime (m ti : ℕ) : ℕ := 32*m+30+2^m*(32*m+39+ti*(74*m+59))

/-- The inputs of `gate`. -/
structure L2GGateIn (μ : ℕ → ℤ) (r : Set ℤ) (lim : Limits) (pw G sp ti outp hb sib stb m : ℕ)
    (T S : ℕ → ℕ) : Prop where
  hpw : GRd μ r pw (m+1) (fun t => ((2^t : ℕ) : ℤ))
  hT : GRd μ r G (2^m) (fun a => ((T a : ℕ) : ℤ))
  hS : GRd μ r sp (ti+1) (fun t => ((S t : ℕ) : ℤ))
  hT1 : ∀ a, T a ≤ 1
  hSlt : ∀ t, S t < 2^m
  sPw : pw+(m+1) ≤ lim.space
  sG : G+2^m ≤ lim.space
  sSp : sp+(ti+1) ≤ lim.space
  sOut : outp+2^m ≤ lim.space
  sHb : hb+m ≤ lim.space
  sSib : sib+m ≤ lim.space
  sStb : stb+m ≤ lim.space
  dOPw : L2GDj outp (2^m) pw (m+1)
  dOG : L2GDj outp (2^m) G (2^m)
  dOSp : L2GDj outp (2^m) sp (ti+1)
  dHPw : L2GDj hb m pw (m+1)
  dHG : L2GDj hb m G (2^m)
  dHSp : L2GDj hb m sp (ti+1)
  dSPw : L2GDj sib m pw (m+1)
  dSG : L2GDj sib m G (2^m)
  dSSp : L2GDj sib m sp (ti+1)
  dTPw : L2GDj stb m pw (m+1)
  dTG : L2GDj stb m G (2^m)
  dTSp : L2GDj stb m sp (ti+1)
  dOH : L2GDj outp (2^m) hb m
  dOS : L2GDj outp (2^m) sib m
  dOT : L2GDj outp (2^m) stb m
  dHS : L2GDj hb m sib m
  dHT : L2GDj hb m stb m
  dST : L2GDj sib m stb m

theorem L2GGFr.rd {μ mem : ℕ → ℤ} {outp k hb sib stb m X lx : ℕ} {r r' : Set ℤ} {f : ℕ → ℤ}
    (h : L2GGFr μ mem outp k hb sib stb m) (hk : k ≤ 2^m) (hX : GRd μ r X lx f) (hr : r ⊆ r')
    (d1 : L2GDj outp (2^m) X lx) (d2 : L2GDj hb m X lx) (d3 : L2GDj sib m X lx) (d4 : L2GDj stb m X lx) :
    GRd mem r' X lx f := fun t ht =>
  ⟨by rw [h _ (by unfold L2GDj at d1; omega) (by unfold L2GDj at d2; omega) (by unfold L2GDj at d3; omega)
        (by unfold L2GDj at d4; omega)]; exact (hX t ht).1,hr (hX t ht).2⟩

theorem L2GGFr.band {μ mem mem' : ℕ → ℤ} {outp k hb sib stb m b : ℕ}
    (h : L2GGFr μ mem outp k hb sib stb m) (hw : ∀ z, (z < b ∨ b+m ≤ z) → mem' z = mem z)
    (hbs : ∀ z, (z < hb ∨ hb+m ≤ z) → (z < sib ∨ sib+m ≤ z) → (z < stb ∨ stb+m ≤ z) → (z < b ∨ b+m ≤ z)) :
    L2GGFr μ mem' outp k hb sib stb m := fun z h1 h2 h3 h4 => by
  rw [hw z (hbs z h2 h3 h4)]; exact h z h1 h2 h3 h4

theorem L2GGFr.put {μ mem mem' : ℕ → ℤ} {outp k hb sib stb m : ℕ}
    (h : L2GGFr μ mem outp k hb sib stb m) (ho : ∀ z, z ≠ outp+k → mem' z = mem z) :
    L2GGFr μ mem' outp (k+1) hb sib stb m := fun z h1 h2 h3 h4 => by
  rw [ho z (by omega)]; exact h z (by omega) h2 h3 h4

theorem GRd.frm {μ mem : ℕ → ℤ} {r r' : Set ℤ} {X lx : ℕ} {f : ℕ → ℤ} (h : GRd μ r X lx f)
    (hm : ∀ t < lx, mem (X+t) = μ (X+t)) (hr : r ⊆ r') : GRd mem r' X lx f :=
  fun t ht => ⟨by rw [hm t ht]; exact (h t ht).1,hr (h t ht).2⟩

/-- The registers of the gate scan. -/
def L2GGLoc (σ : State) (pw G sp ti outp hb sib stb m h : ℕ) : Prop :=
  σ.loc 0 = pw ∧ σ.loc 1 = G ∧ σ.loc 2 = sp ∧ σ.loc 3 = ti ∧ σ.loc 4 = outp ∧ σ.loc 5 = hb ∧
    σ.loc 6 = sib ∧ σ.loc 7 = stb ∧ σ.loc 8 = m ∧ σ.loc 9 = h

/-- The inner scan loop of `gate`. -/
def l2gGateInner (pB pX : ℕ) : Stmt :=
  Stmt.for 10 (v 3) (
      .call pB [M (v 2 +' v 10), v 0, v 7, v 8] 13 ;;
      .call pX [v 0, v 5, v 6, v 7, v 8] 12 ;;
      .ite (M (v 1 +' v 12) =' k 1) (.set 11 (k 0)) .skip)

open Classical in
/-- The accumulator after `t` shifts. -/
def l2gAcc (T S : ℕ → ℕ) (ti h t : ℕ) : ℕ :=
  if T h = 1 ∧ ∀ t' < t, T (h ^^^ S ti ^^^ S t') = 0 then 1 else 0

theorem l2gAcc_zero {T S : ℕ → ℕ} {ti h : ℕ} (hT : T h ≤ 1) : l2gAcc T S ti h 0 = T h := by
  unfold l2gAcc
  by_cases hc : T h = 1
  · rw [if_pos ⟨hc,fun t' ht' => absurd ht' (by omega)⟩,hc]
  · rw [if_neg (fun h' => hc h'.1)]; omega

theorem l2gAcc_succ_zero {T S : ℕ → ℕ} {ti h t : ℕ} (hx : T (h ^^^ S ti ^^^ S t) = 0) :
    l2gAcc T S ti h (t+1) = l2gAcc T S ti h t := by
  unfold l2gAcc
  by_cases hc : T h = 1 ∧ ∀ t' < t, T (h ^^^ S ti ^^^ S t') = 0
  · rw [if_pos hc,if_pos ⟨hc.1,fun t' ht' => by
      by_cases e : t' = t
      · subst e; exact hx
      · exact hc.2 t' (by omega)⟩]
  · rw [if_neg hc,if_neg (fun h' => hc ⟨h'.1,fun t' ht' => h'.2 t' (by omega)⟩)]

theorem l2gAcc_succ_one {T S : ℕ → ℕ} {ti h t : ℕ} (hx : T (h ^^^ S ti ^^^ S t) = 1) :
    l2gAcc T S ti h (t+1) = 0 := by
  unfold l2gAcc
  rw [if_neg (fun h' => by have := h'.2 t (by omega); omega)]

set_option maxHeartbeats 8000000 in
theorem l2gGateInner_ends {lim : Limits} {P : Program} {d pB pX : ℕ} (hB : P[pB]? = some l2gBitsBody)
    (hX : P[pX]? = some l2gXorBody) (hd : d < lim.depth) {σ : State} {r : Set ℤ}
    {pw G sp ti outp hb sib stb m h : ℕ} {T S : ℕ → ℕ}
    (hl : L2GGLoc σ pw G sp ti outp hb sib stb m h) (h11 : σ.loc 11 = ((l2gAcc T S ti h 0 : ℕ) : ℤ))
    (hpw : GRd σ.mem r pw (m+1) (fun t => ((2^t : ℕ) : ℤ)))
    (hT : GRd σ.mem r G (2^m) (fun a => ((T a : ℕ) : ℤ)))
    (hS : GRd σ.mem r sp (ti+1) (fun t => ((S t : ℕ) : ℤ)))
    (hHb : GRd σ.mem r hb m (fun t => ((l2gBit h t : ℕ) : ℤ)))
    (hSib : GRd σ.mem r sib m (fun t => ((l2gBit (S ti) t : ℕ) : ℤ)))
    (hh : h < 2^m) (hT1 : ∀ a, T a ≤ 1) (hSlt : ∀ t, S t < 2^m)
    (sPw : pw+(m+1) ≤ lim.space) (sG : G+2^m ≤ lim.space) (sSp : sp+(ti+1) ≤ lim.space)
    (sHb : hb+m ≤ lim.space) (sSib : sib+m ≤ lim.space) (sStb : stb+m ≤ lim.space)
    (dTPw : L2GDj stb m pw (m+1)) (dTG : L2GDj stb m G (2^m)) (dTSp : L2GDj stb m sp (ti+1))
    (dHT : L2GDj hb m stb m) (dST : L2GDj sib m stb m)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^m : ℕ) : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word) :
    IEnds lim P d (l2gGateInner pB pX) σ r (ti*(74*m+59)+6) fun σ' r' =>
      L2GGLoc σ' pw G sp ti outp hb sib stb m h ∧ σ'.loc 11 = ((l2gGateVal T S ti h : ℕ) : ℤ) ∧
        (∀ z, (z < stb ∨ stb+m ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' := by
  unfold l2gGateInner
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hk : ∀ n : ℕ, n ≤ 4 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) h4
  have hm2 : m ≤ 2^m := (Nat.lt_two_pow_self).le
  have e1 : pw+m ≤ stb ∨ stb+m ≤ pw := by unfold L2GDj at dTPw; omega
  have e2 : hb+m ≤ stb ∨ stb+m ≤ hb := dHT
  have e3 : sib+m ≤ stb ∨ stb+m ≤ sib := dST
  have vfin : ∀ (σ' : State) (r' : Set ℤ) (t : ℕ), L2GGLoc σ' pw G sp ti outp hb sib stb m h → σ'.loc 10 = t →
      σ'.loc 11 = ((l2gAcc T S ti h (t+1) : ℕ) : ℤ) → (∀ z, (z < stb ∨ stb+m ≤ z) → σ'.mem z = σ.mem z) →
      r ⊆ r' →
      σ'.loc 10 = t ∧ (L2GGLoc { σ' with loc := Function.update σ'.loc 10 ((t : ℤ)+1) } pw G sp ti outp hb sib stb m h ∧
        { σ' with loc := Function.update σ'.loc 10 ((t : ℤ)+1) }.loc 11 = ((l2gAcc T S ti h (t+1) : ℕ) : ℤ) ∧
        (∀ z, (z < stb ∨ stb+m ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r') := by
    intro σ' r' t ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ a10 a11 hf hr
    refine ⟨a10,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,hf,hr⟩ <;> simpa [Function.update_apply]
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9⟩ := hl
  refine IEnds.forVar (I := fun t σ' r' => L2GGLoc σ' pw G sp ti outp hb sib stb m h ∧
    σ'.loc 11 = ((l2gAcc T S ti h t : ℕ) : ℤ) ∧ (∀ z, (z < stb ∨ stb+m ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r')
    ti (fun _ => 74*m+51) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,fun z _ => rfl,subset_rfl⟩
    · simpa using c0
    · simpa using c1
    · simpa using c2
    · simpa using c3
    · simpa using c4
    · simpa using c5
    · simpa using c6
    · simpa using c7
    · simpa using c8
    · simpa using c9
    · simpa using h11
  · rintro t σ2 r2 ht h10 ⟨⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩,a11,hf,hr⟩
    have htt : t < ti := ht
    have rd : ∀ {X lx : ℕ} {f : ℕ → ℤ}, GRd σ.mem r X lx f → (X+lx ≤ stb ∨ stb+m ≤ X) →
        GRd σ2.mem r2 X lx f := fun hX hdd =>
      GRd.frm hX (fun t' ht' => by rw [hf _ (by omega)]) hr
    have rPw := rd hpw (by unfold L2GDj at dTPw; omega)
    have rG := rd hT (by unfold L2GDj at dTG; omega)
    have rSp := rd hS (by unfold L2GDj at dTSp; omega)
    have rHb := rd hHb e2
    have rSib := rd hSib e3
    have hSt := rSp t (by omega)
    refine IEnds.callG (x := 13) (T' := 32*m+6)
      (R := fun _ μ' r' => GWr σ2.mem μ' r2 r' stb m (fun t' => ((l2gBit (S t) t' : ℕ) : ℤ)))
      (l2gBits_imeets hB (hSlt t) (rPw.mono subset_rfl (by omega)) (by omega) sStb e1.symm hsw hw)
      (.cons (ESR.load (ESR.addN (ESR.var a2) (ESR.var h10) (hW _ (by omega))) (by omega) hSt.1 hSt.2)
        (.cons (ESR.var a0) (.cons (ESR.var a7) (.cons (ESR.var a8) .nil)))) hd
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    intro ret μ3 r3 hR σ3 h13 hl3 hm3
    have k0 : σ3.loc 0 = pw := by rw [hl3 0 (by omega)]; exact a0
    have k1 : σ3.loc 1 = G := by rw [hl3 1 (by omega)]; exact a1
    have k2 : σ3.loc 2 = sp := by rw [hl3 2 (by omega)]; exact a2
    have k3 : σ3.loc 3 = ti := by rw [hl3 3 (by omega)]; exact a3
    have k4 : σ3.loc 4 = outp := by rw [hl3 4 (by omega)]; exact a4
    have k5 : σ3.loc 5 = hb := by rw [hl3 5 (by omega)]; exact a5
    have k6 : σ3.loc 6 = sib := by rw [hl3 6 (by omega)]; exact a6
    have k7 : σ3.loc 7 = stb := by rw [hl3 7 (by omega)]; exact a7
    have k8 : σ3.loc 8 = m := by rw [hl3 8 (by omega)]; exact a8
    have k9 : σ3.loc 9 = h := by rw [hl3 9 (by omega)]; exact a9
    have k10 : σ3.loc 10 = t := by rw [hl3 10 (by omega)]; exact h10
    have k11 : σ3.loc 11 = ((l2gAcc T S ti h t : ℕ) : ℤ) := by rw [hl3 11 (by omega)]; exact a11
    have q0 := GRd.of_wr rPw hR (by unfold L2GDj at dTPw; omega)
    have q5 := GRd.of_wr rHb hR (by unfold L2GDj at dHT; omega)
    have q6 := GRd.of_wr rSib hR (by unfold L2GDj at dST; omega)
    have q1 := GRd.of_wr rG hR (by unfold L2GDj at dTG; omega)
    have q7 := hR.rd
    rw [← hm3] at q0 q5 q6 q1 q7
    have hf3 : ∀ z, (z < stb ∨ stb+m ≤ z) → σ3.mem z = σ.mem z := fun z hz => by
      rw [hm3, hR.2.1 z (by omega)]; exact hf z hz
    have hr3 : r ⊆ r3 := hr.trans hR.2.2.1
    clear hl3 hm3 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 h10 hf hr rPw rG rSp rHb rSib hSt hR h13
    have hx1 : h ^^^ S ti < 2^m := Nat.xor_lt_two_pow hh (hSlt ti)
    refine IEnds.callG (x := 12) (T' := 42*m+12)
      (R := fun ret μ' r' => ret = ((h ^^^ S ti ^^^ S t : ℕ) : ℤ) ∧ μ' = σ3.mem ∧ r' = r3)
      (l2gXor_imeets hX hh (hSlt ti) (hSlt t) (q0.mono subset_rfl (by omega)) q5 q6 q7 (by omega) (by omega)
        (by omega) (by omega) hsw hw h4)
      (.cons (ESR.var k0) (.cons (ESR.var k5) (.cons (ESR.var k6) (.cons (ESR.var k7)
        (.cons (ESR.var k8) .nil))))) hd
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    intro ret2 μ4 r4 ⟨hret,hμ4,hr4⟩ σ4 h12 hl4 hm4
    obtain rfl := hr4.symm
    have hm4' : σ4.mem = σ3.mem := hm4.trans hμ4
    have m1 : σ4.loc 1 = G := by rw [hl4 1 (by omega)]; exact k1
    have m0 : σ4.loc 0 = pw := by rw [hl4 0 (by omega)]; exact k0
    have m2 : σ4.loc 2 = sp := by rw [hl4 2 (by omega)]; exact k2
    have m3 : σ4.loc 3 = ti := by rw [hl4 3 (by omega)]; exact k3
    have m4 : σ4.loc 4 = outp := by rw [hl4 4 (by omega)]; exact k4
    have m5 : σ4.loc 5 = hb := by rw [hl4 5 (by omega)]; exact k5
    have m6 : σ4.loc 6 = sib := by rw [hl4 6 (by omega)]; exact k6
    have m7 : σ4.loc 7 = stb := by rw [hl4 7 (by omega)]; exact k7
    have m8 : σ4.loc 8 = m := by rw [hl4 8 (by omega)]; exact k8
    have m9 : σ4.loc 9 = h := by rw [hl4 9 (by omega)]; exact k9
    have m10 : σ4.loc 10 = t := by rw [hl4 10 (by omega)]; exact k10
    have m11 : σ4.loc 11 = ((l2gAcc T S ti h t : ℕ) : ℤ) := by rw [hl4 11 (by omega)]; exact k11
    have hx2 : h ^^^ S ti ^^^ S t < 2^m := Nat.xor_lt_two_pow hx1 (hSlt t)
    have hGx := q1 (h ^^^ S ti ^^^ S t) hx2
    rw [← hm4'] at hGx
    have hf4 : ∀ z, (z < stb ∨ stb+m ≤ z) → σ4.mem z = σ.mem z := fun z hz => by rw [hm4']; exact hf3 z hz
    clear hl4 hm4 hμ4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 q0 q5 q6 q1 q7 hf3
    have hacc : ∀ t', T t' = 1 ∨ T t' = 0 := fun t' => by have := hT1 t'; omega
    refine IEnds.l2vsIteEq (ESR.load (ESR.addN (ESR.var m1) (ESR.var (show σ4.loc 12 = ((h ^^^ S ti ^^^ S t : ℕ) : ℤ) by rw [h12, hret]))
      (hW _ (by omega))) (by omega) hGx.1 hGx.2) (ESR.const (n := 1) (hk 1 (by omega)))
      (fun heq => ?_) (fun hne => ?_) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
    · have hx1' : T (h ^^^ S ti ^^^ S t) = 1 := by
        have h0 : ((T (h ^^^ S ti ^^^ S t) : ℕ) : ℤ) = ((1 : ℕ) : ℤ) := heq
        exact_mod_cast h0
      refine IEnds.l2vsSetL (z := 0) (ESR.const (n := 0) (hk 0 (by omega))) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
      intro σ5 h11n hl5 hm5
      exact vfin σ5 r3 t ⟨by rw [hl5 0 (by omega)]; exact m0,by rw [hl5 1 (by omega)]; exact m1,
        by rw [hl5 2 (by omega)]; exact m2,by rw [hl5 3 (by omega)]; exact m3,
        by rw [hl5 4 (by omega)]; exact m4,by rw [hl5 5 (by omega)]; exact m5,
        by rw [hl5 6 (by omega)]; exact m6,by rw [hl5 7 (by omega)]; exact m7,
        by rw [hl5 8 (by omega)]; exact m8,by rw [hl5 9 (by omega)]; exact m9⟩
        (by rw [hl5 10 (by omega)]; exact m10) (by rw [h11n, l2gAcc_succ_one hx1']; rfl)
        (fun z hz => by rw [hm5]; exact hf4 z hz) hr3
    · have hx0 : T (h ^^^ S ti ^^^ S t) = 0 := by
        have := hT1 (h ^^^ S ti ^^^ S t); have : T (h ^^^ S ti ^^^ S t) ≠ 1 := fun h' => hne (by show ((T (h ^^^ S ti ^^^ S t) : ℕ) : ℤ) = ((1 : ℕ) : ℤ); rw [h'])
        omega
      refine IEnds.skip (vfin σ4 r3 t ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9⟩ m10
        (by rw [m11, l2gAcc_succ_zero hx0]) hf4 hr3)
  · rintro σ' r' hl ⟨hlc,h11',hf',hr'⟩
    exact ⟨hlc,h11',hf',hr'⟩
  · rintro t σ' r' ht hl ⟨⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩,_⟩
    exact ESR.var a3
  · have : ti ≤ lim.space := by omega
    exact hW _ this
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact le_of_eq (by ring)

theorem l2gGate_imeets {lim : Limits} {P : Program} {d p pB pX : ℕ}
    (hP : P[p]? = some (l2gGateBody pB pX)) (hB : P[pB]? = some l2gBitsBody)
    (hX : P[pX]? = some l2gXorBody) (hd : d < lim.depth) {μ : ℕ → ℤ} {r : Set ℤ}
    {pw G sp ti outp hb sib stb m : ℕ} {T S : ℕ → ℕ}
    (hin : L2GGateIn μ r lim pw G sp ti outp hb sib stb m T S)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^m : ℕ) : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(pw : ℤ),(G : ℤ),(sp : ℤ),(ti : ℤ),(outp : ℤ),(hb : ℤ),(sib : ℤ),(stb : ℤ),(m : ℤ)]
      μ r (l2gGateTime m ti)
      fun _ μ' r' => (∀ h < 2^m, μ' (outp+h) = ((l2gGateVal T S ti h : ℕ) : ℤ) ∧ ((outp+h : ℕ) : ℤ) ∈ r') ∧
        L2GGFr μ μ' outp (2^m) hb sib stb m ∧ r ⊆ r' := by
  refine IMeets.of_body hP ?_
  unfold l2gGateBody
  obtain ⟨hpw,hT,hS,hT1,hSlt,sPw,sG,sSp,sOut,sHb,sSib,sStb,dOPw,dOG,dOSp,dHPw,dHG,dHSp,dSPw,dSG,dSSp,dTPw,dTG,dTSp,
    dOH,dOS,dOT,dHS,dHT,dST⟩ := hin
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hW2 : ∀ z : ℕ, z ≤ 2^m → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hk : ∀ n : ℕ, n ≤ 4 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) h4
  have hm2 : m ≤ 2^m := (Nat.lt_two_pow_self).le
  set σ0 : State := ⟨frame [(pw : ℤ),(G : ℤ),(sp : ℤ),(ti : ℤ),(outp : ℤ),(hb : ℤ),(sib : ℤ),(stb : ℤ),(m : ℤ)],μ⟩
    with hσ0
  have f0 : σ0.loc 0 = pw := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = G := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = sp := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = ti := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = outp := by simp [hσ0,frame]
  have f5 : σ0.loc 5 = hb := by simp [hσ0,frame]
  have f6 : σ0.loc 6 = sib := by simp [hσ0,frame]
  have f7 : σ0.loc 7 = stb := by simp [hσ0,frame]
  have f8 : σ0.loc 8 = m := by simp [hσ0,frame]
  have hSti := hS ti (by omega)
  refine IEnds.callG (x := 13) (T' := 32*m+6)
    (R := fun _ μ' r' => GWr μ μ' r r' sib m (fun t => ((l2gBit (S ti) t : ℕ) : ℤ)))
    (l2gBits_imeets hB (hSlt ti) (hpw.mono subset_rfl (by omega)) (by omega) sSib
      (by unfold L2GDj at dSPw; omega) hsw hw)
    (.cons (ESR.load (ESR.addN (ESR.var f2) (ESR.var f3) (hW _ (by omega))) (by omega) hSti.1 hSti.2)
      (.cons (ESR.var f0) (.cons (ESR.var f6) (.cons (ESR.var f8) .nil)))) hd
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,l2gGateTime]; omega) ?_
  intro ret μ1 r1 hR σ1 h13 hl1 hm1
  have g0 : σ1.loc 0 = pw := by rw [hl1 0 (by omega)]; exact f0
  have g1 : σ1.loc 1 = G := by rw [hl1 1 (by omega)]; exact f1
  have g2 : σ1.loc 2 = sp := by rw [hl1 2 (by omega)]; exact f2
  have g3 : σ1.loc 3 = ti := by rw [hl1 3 (by omega)]; exact f3
  have g4 : σ1.loc 4 = outp := by rw [hl1 4 (by omega)]; exact f4
  have g5 : σ1.loc 5 = hb := by rw [hl1 5 (by omega)]; exact f5
  have g6 : σ1.loc 6 = sib := by rw [hl1 6 (by omega)]; exact f6
  have g7 : σ1.loc 7 = stb := by rw [hl1 7 (by omega)]; exact f7
  have g8 : σ1.loc 8 = m := by rw [hl1 8 (by omega)]; exact f8
  have hrd1 : GRd σ1.mem r1 sib m (fun t => ((l2gBit (S ti) t : ℕ) : ℤ)) := by rw [hm1]; exact hR.rd
  have hfr1 : L2GGFr μ σ1.mem outp 0 hb sib stb m := fun z h1 h2 h3 h4 => by
    rw [hm1, hR.2.1 z (by omega)]
  have hr1 : r ⊆ r1 := hR.2.2.1
  clear hl1 hm1 hR f0 f1 f2 f3 f4 f5 f6 f7 f8 h13
  have hm0 : ∀ z, (z < outp ∨ outp+0 ≤ z) → z < hb ∨ hb+m ≤ z → z < sib ∨ sib+m ≤ z → z < stb ∨ stb+m ≤ z →
    σ1.mem z = μ z := hfr1
  refine IEnds.forVar (I := fun h σ' r' => σ'.loc 0 = pw ∧ σ'.loc 1 = G ∧ σ'.loc 2 = sp ∧ σ'.loc 3 = ti ∧
      σ'.loc 4 = outp ∧ σ'.loc 5 = hb ∧ σ'.loc 6 = sib ∧ σ'.loc 7 = stb ∧ σ'.loc 8 = m ∧
      L2GGFr μ σ'.mem outp h hb sib stb m ∧ r ⊆ r' ∧
      GRd σ'.mem r' sib m (fun t => ((l2gBit (S ti) t : ℕ) : ℤ)) ∧
      ∀ h' < h, σ'.mem (outp+h') = ((l2gGateVal T S ti h' : ℕ) : ℤ) ∧ ((outp+h' : ℕ) : ℤ) ∈ r')
    (2^m) (fun _ => 32*m+28+ti*(74*m+59)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨by simpa using g0,by simpa using g1,by simpa using g2,by simpa using g3,by simpa using g4,
      by simpa using g5,by simpa using g6,by simpa using g7,by simpa using g8,hfr1,hr1,hrd1,
      fun h' hh' => absurd hh' (by omega)⟩
  · rintro h σ2 r2 hh a9 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,hfr,hr,hsb,hout⟩
    have hh' : h < 2^m := hh
    have rPw := L2GGFr.rd hfr hh'.le hpw hr dOPw dHPw dSPw dTPw
    have rG := L2GGFr.rd hfr hh'.le hT hr dOG dHG dSG dTG
    have rSp := L2GGFr.rd hfr hh'.le hS hr dOSp dHSp dSSp dTSp
    refine IEnds.callG (x := 13) (T' := 32*m+6)
      (R := fun _ μ' r' => GWr σ2.mem μ' r2 r' hb m (fun t => ((l2gBit h t : ℕ) : ℤ)))
      (l2gBits_imeets hB hh' (rPw.mono subset_rfl (by omega)) (by omega) sHb
        (by unfold L2GDj at dHPw; omega) hsw hw)
      (.cons (ESR.var a9) (.cons (ESR.var a0) (.cons (ESR.var a5) (.cons (ESR.var a8) .nil)))) hd
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    intro ret μ1 r1 hR σ3 h13 hl3 hm3
    have k0 : σ3.loc 0 = pw := by rw [hl3 0 (by omega)]; exact a0
    have k1 : σ3.loc 1 = G := by rw [hl3 1 (by omega)]; exact a1
    have k2 : σ3.loc 2 = sp := by rw [hl3 2 (by omega)]; exact a2
    have k3 : σ3.loc 3 = ti := by rw [hl3 3 (by omega)]; exact a3
    have k4 : σ3.loc 4 = outp := by rw [hl3 4 (by omega)]; exact a4
    have k5 : σ3.loc 5 = hb := by rw [hl3 5 (by omega)]; exact a5
    have k6 : σ3.loc 6 = sib := by rw [hl3 6 (by omega)]; exact a6
    have k7 : σ3.loc 7 = stb := by rw [hl3 7 (by omega)]; exact a7
    have k8 : σ3.loc 8 = m := by rw [hl3 8 (by omega)]; exact a8
    have k9 : σ3.loc 9 = h := by rw [hl3 9 (by omega)]; exact a9
    have qPw : GRd σ3.mem r1 pw (m+1) (fun t => ((2^t : ℕ) : ℤ)) := by
      rw [hm3]; exact GRd.of_wr rPw hR (by unfold L2GDj at dHPw; omega)
    have qG : GRd σ3.mem r1 G (2^m) (fun a => ((T a : ℕ) : ℤ)) := by
      rw [hm3]; exact GRd.of_wr rG hR (by unfold L2GDj at dHG; omega)
    have qSp : GRd σ3.mem r1 sp (ti+1) (fun t => ((S t : ℕ) : ℤ)) := by
      rw [hm3]; exact GRd.of_wr rSp hR (by unfold L2GDj at dHSp; omega)
    have qSib : GRd σ3.mem r1 sib m (fun t => ((l2gBit (S ti) t : ℕ) : ℤ)) := by
      rw [hm3]; exact GRd.of_wr hsb hR (by unfold L2GDj at dHS; omega)
    have qHb : GRd σ3.mem r1 hb m (fun t => ((l2gBit h t : ℕ) : ℤ)) := by rw [hm3]; exact hR.rd
    have hr21 : r2 ⊆ r1 := hR.2.2.1
    have hmu : ∀ z, (z < hb ∨ hb+m ≤ z) → σ3.mem z = σ2.mem z := fun z hz => by
      rw [hm3]; exact hR.2.1 z (by omega)
    clear hl3 hm3 h13 hR a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 rPw rG rSp
    have hTh := qG h hh'
    refine IEnds.setG (x := 11) (z := ((T h : ℕ) : ℤ))
      (ESR.load (ESR.addN (ESR.var k1) (ESR.var k9) (hW _ (by omega))) (by omega) hTh.1 hTh.2)
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    intro σ4 h11 hl4 hm4
    have m0 : σ4.loc 0 = pw := by rw [hl4 0 (by omega)]; exact k0
    have m1 : σ4.loc 1 = G := by rw [hl4 1 (by omega)]; exact k1
    have m2 : σ4.loc 2 = sp := by rw [hl4 2 (by omega)]; exact k2
    have m3 : σ4.loc 3 = ti := by rw [hl4 3 (by omega)]; exact k3
    have m4 : σ4.loc 4 = outp := by rw [hl4 4 (by omega)]; exact k4
    have m5 : σ4.loc 5 = hb := by rw [hl4 5 (by omega)]; exact k5
    have m6 : σ4.loc 6 = sib := by rw [hl4 6 (by omega)]; exact k6
    have m7 : σ4.loc 7 = stb := by rw [hl4 7 (by omega)]; exact k7
    have m8 : σ4.loc 8 = m := by rw [hl4 8 (by omega)]; exact k8
    have m9 : σ4.loc 9 = h := by rw [hl4 9 (by omega)]; exact k9
    have hmem4 : σ4.mem = σ3.mem := hm4
    clear hl4 hm4 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
    refine IEnds.l2vsSeq (T₁ := ti*(74*m+59)+6)
      (Q₁ := fun σ' r' => L2GGLoc σ' pw G sp ti outp hb sib stb m h ∧
        σ'.loc 11 = ((l2gGateVal T S ti h : ℕ) : ℤ) ∧
        (∀ z, (z < stb ∨ stb+m ≤ z) → σ'.mem z = σ4.mem z) ∧ r1 ⊆ r')
      (l2gGateInner_ends hB hX hd ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,m9⟩ (by rw [h11, l2gAcc_zero (hT1 h)])
        (by rw [hmem4]; exact qPw) (by rw [hmem4]; exact qG) (by rw [hmem4]; exact qSp)
        (by rw [hmem4]; exact qHb) (by rw [hmem4]; exact qSib) hh' hT1 hSlt (by omega) (by omega) (by omega)
        sHb sSib sStb dTPw dTG dTSp dHT dST hsw hw h4) ?_
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
    rintro σ5 r5 ⟨⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9⟩,n11,hf5,hr15⟩
    refine IEnds.l2vsStoreL (b := outp+h) (ESR.addN (ESR.var n4) (ESR.var n9) (hW _ (by omega)))
      (ESR.var n11) (by omega) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    intro σ6 hl6 hm6 ho6
    have hmem : ∀ z, z ≠ outp+h → (z < hb ∨ hb+m ≤ z) → (z < stb ∨ stb+m ≤ z) → σ6.mem z = σ2.mem z :=
      fun z hz1 hz2 hz3 => by
        rw [ho6 z hz1, hf5 z hz3, hmem4, hmu z hz2]
    have hr2' : r2 ⊆ insert ((outp+h : ℕ) : ℤ) r5 := fun x hx => Or.inr (hr15 (hr21 hx))
    refine ⟨by rw [hl6]; exact n9,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [Function.update_apply, hl6, n0]
    · simpa [Function.update_apply, hl6, n1]
    · simpa [Function.update_apply, hl6, n2]
    · simpa [Function.update_apply, hl6, n3]
    · simpa [Function.update_apply, hl6, n4]
    · simpa [Function.update_apply, hl6, n5]
    · simpa [Function.update_apply, hl6, n6]
    · simpa [Function.update_apply, hl6, n7]
    · simpa [Function.update_apply, hl6, n8]
    · intro z h1 h2 h3 h4
      show σ6.mem z = μ z
      rw [hmem z (by omega) h2 h4]; exact hfr z (by omega) h2 h3 h4
    · exact hr.trans (hr21.trans (hr15.trans (Set.subset_insert _ _)))
    · intro t ht
      refine ⟨?_,hr2' (hsb t ht).2⟩
      show σ6.mem (sib+t) = _
      rw [hmem _ (by unfold L2GDj at dOS; omega) (by unfold L2GDj at dHS; omega)
        (by unfold L2GDj at dST; omega)]
      exact (hsb t ht).1
    · intro h'' hh''
      by_cases he : h'' = h
      · subst he
        refine ⟨by simpa using hm6,Set.mem_insert _ _⟩
      · have hlt : h'' < h := by omega
        refine ⟨?_,hr2' (hout h'' hlt).2⟩
        show σ6.mem (outp+h'') = _
        rw [hmem _ (by omega) (by unfold L2GDj at dOH; omega) (by unfold L2GDj at dOT; omega)]
        exact (hout h'' hlt).1
  · rintro σ' r' hl ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,hfr,hr,hsb,hout⟩
    exact ⟨hout,hfr,hr⟩
  · rintro j σ' r' hj hl ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,hfr,hr,hsb,hout⟩
    have rPw := L2GGFr.rd hfr hj hpw hr dOPw dHPw dSPw dTPw
    exact ESR.load (ESR.addN (ESR.var a0) (ESR.var a8) (hW _ (by omega))) (by omega)
      (rPw m (by omega)).1 (rPw m (by omega)).2
  · exact hw
  · unfold l2gGateTime
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,Finset.sum_const,
      Finset.card_range,smul_eq_mul]
    rw [show 1+1+1+1+(32*m+28+ti*(74*m+59))+7 = 32*m+39+ti*(74*m+59) by omega]
    generalize 2^m * (32*m+39+ti*(74*m+59)) = Y
    omega


end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesOuter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the outer loop `outer`

For every block `ρ < B` of the sorted catalog: bits of its mask, the table `gtab`, the scan `gate`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- A final call. -/
theorem IEnds.l2gCallL {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T p x : ℕ}
    {args : List Expr} {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    {Q : State → Set ℤ → Prop} (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (hargs : List.Forall₂ (ESR lim σ r) args vals) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → Q ⟨Function.update σ.loc x ret, μ'⟩ r') :
    IEnds lim P d (.call p args x) σ r T Q :=
  have ha := ESR.args hargs
  IEnds.call hp ha.1 ha.2.1 ha.2.2 hd hT h

/-- `b` equals `a` off the set `S`. -/
def L2GPres (a b : ℕ → ℤ) (S : ℕ → Prop) : Prop := ∀ z, ¬ S z → b z = a z

theorem L2GPres.refl (a : ℕ → ℤ) (S : ℕ → Prop) : L2GPres a a S := fun _ _ => rfl

theorem L2GPres.trans {a b c : ℕ → ℤ} {S1 S2 S : ℕ → Prop} (h1 : L2GPres a b S1) (h2 : L2GPres b c S2)
    (hS : ∀ z, S1 z ∨ S2 z → S z) : L2GPres a c S := fun z hz =>
  (h2 z (fun h => hz (hS z (Or.inr h)))).trans (h1 z (fun h => hz (hS z (Or.inl h))))

theorem L2GPres.mono {a b : ℕ → ℤ} {S S' : ℕ → Prop} (h : L2GPres a b S) (hS : ∀ z, S z → S' z) :
    L2GPres a b S' := fun z hz => h z (fun h' => hz (hS z h'))

theorem L2GPres.rd {a b : ℕ → ℤ} {S : ℕ → Prop} {r r' : Set ℤ} {X lx : ℕ} {f : ℕ → ℤ}
    (h : L2GPres a b S) (hX : GRd a r X lx f) (hS : ∀ t < lx, ¬ S (X+t)) (hr : r ⊆ r') :
    GRd b r' X lx f := fun t ht => ⟨by rw [h _ (hS t ht)]; exact (hX t ht).1,hr (hX t ht).2⟩

theorem L2GPres.of_wr {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {p n : ℕ} {f : ℕ → ℤ} (h : GWr μ μ' r r' p n f) :
    L2GPres μ μ' (fun z => p ≤ z ∧ z < p+n) := fun z hz => h.2.1 z (by omega)

theorem l2gTabUpTo_le (fq fg rbf fcap : ℕ → ℕ) (W rc mM y a : ℕ) :
    l2gTabUpTo fq fg rbf fcap W rc mM y a ≤ 1 := by
  unfold l2gTabUpTo; split_ifs <;> omega

/-- Everything the outer loop touches after `k` outputs. -/
def L2GTch (qb yb G hb sib stb outp W mM k : ℕ) (z : ℕ) : Prop :=
  (qb ≤ z ∧ z < qb+W) ∨ (yb ≤ z ∧ z < yb+W) ∨ (G ≤ z ∧ z < G+2^mM) ∨ (hb ≤ z ∧ z < hb+mM) ∨
  (sib ≤ z ∧ z < sib+mM) ∨ (stb ≤ z ∧ z < stb+mM) ∨ (outp ≤ z ∧ z < outp+k)

/-- The locals of the outer loop. -/
def l2gOVals (pw sc B qb yb g1 rb rc cp G mM W sp ti outp hb sib stb : ℕ) : List ℤ :=
  [(pw : ℤ),(sc : ℤ),(B : ℤ),(qb : ℤ),(yb : ℤ),(g1 : ℤ),(rb : ℤ),(rc : ℤ),(cp : ℤ),(G : ℤ),(mM : ℤ),(W : ℤ),
    (sp : ℤ),(ti : ℤ),(outp : ℤ),(hb : ℤ),(sib : ℤ),(stb : ℤ)]

/-- The time of `outer`. -/
def l2gOuterTime (mM W rc ti B : ℕ) : ℕ :=
  B*(l2gTabTime mM W rc + l2gGateTime mM ti + 32*W + 68) + 6


set_option maxHeartbeats 16000000 in
theorem l2gOuter_imeets {lim : Limits} {P : Program} {d p pB pT pG pS pO pI pX : ℕ}
    (hP : P[p]? = some (l2gOuterBody pB pT pG)) (hB : P[pB]? = some l2gBitsBody)
    (hT : P[pT]? = some (l2gTabBody pB pS pO pI)) (hS : P[pS]? = some l2gSubBody)
    (hO : P[pO]? = some l2gOkBody) (hI : P[pI]? = some l2gImgBody)
    (hG : P[pG]? = some (l2gGateBody pB pX)) (hX : P[pX]? = some l2gXorBody)
    (hd : d+1 < lim.depth) {μ : ℕ → ℤ} {r : Set ℤ}
    {pw sc B qb yb g1 rb rc cp G mM W sp ti outp hb sib stb : ℕ} {fsc fg rbf fcap S : ℕ → ℕ}
    (hpw : GRd μ r pw (W+1) (fun t => ((2^t : ℕ) : ℤ)))
    (hsc : GRd μ r sc B (fun t => ((fsc t : ℕ) : ℤ))) (hsc2 : ∀ t, fsc t < 2^W)
    (hg : GRd μ r g1 (mM*W) (fun t => ((fg t : ℕ) : ℤ)))
    (hrb : GRd μ r rb (rc*W) (fun t => ((rbf t : ℕ) : ℤ)))
    (hcap : ∀ i < rc, μ (cp+3*i) = ((fcap i : ℕ) : ℤ) ∧ ((cp+3*i : ℕ) : ℤ) ∈ r)
    (hsp : GRd μ r sp (ti+1) (fun t => ((S t : ℕ) : ℤ)))
    (hg1 : ∀ i, fg i ≤ 1) (hr1 : ∀ i, rbf i ≤ 1) (hMW : mM ≤ W) (hSlt : ∀ t, S t < 2^mM)
    (l1 : sc+B ≤ pw) (l2 : g1+mM*W ≤ pw) (l3 : cp+3*rc ≤ pw) (l4 : sp+(ti+1) ≤ pw)
    (c1 : pw+(W+1) ≤ qb) (c2 : qb+W ≤ yb) (c3 : yb+W ≤ hb) (c4 : hb+mM ≤ sib) (c5 : sib+mM ≤ stb)
    (c6 : stb+mM ≤ rb) (c7 : rb+rc*W ≤ G) (c8 : G+2^mM ≤ outp) (c9 : outp+B*2^mM ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^W : ℕ) : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word) :
    IMeets lim P p d (l2gOVals pw sc B qb yb g1 rb rc cp G mM W sp ti outp hb sib stb) μ r
      (l2gOuterTime mM W rc ti B)
      fun _ μ' r' => (∀ ρ < B, ∀ h < 2^mM,
          μ' (outp+ρ*2^mM+h) = ((l2gGateVal (l2gTabUpTo (l2gBit (fsc ρ)) fg rbf fcap W rc mM (2^W)) S ti h : ℕ) : ℤ) ∧
            ((outp+ρ*2^mM+h : ℕ) : ℤ) ∈ r') ∧
        L2GPres μ μ' (L2GTch qb yb G hb sib stb outp W mM (B*2^mM)) ∧ r ⊆ r' := by
  refine IMeets.of_body hP ?_
  unfold l2gOuterBody
  have hd0 : d < lim.depth := by omega
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hMW2 : 2^mM ≤ 2^W := Nat.pow_le_pow_right (by norm_num) hMW
  have hw2 : ((2^mM : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hMW2) hw
  have hk : ∀ n : ℕ, n ≤ 4 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) h4
  have hlt : W < 2^W := Nat.lt_two_pow_self
  have hlt2 : mM < 2^mM := Nat.lt_two_pow_self
  have hB1 : B ≤ B*2^mM := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  refine IEnds.forVar (I := fun ρ σ' r' => (∀ i, i < 18 → σ'.loc i = (l2gOVals pw sc B qb yb g1 rb rc cp G mM W
        sp ti outp hb sib stb).getD i 0) ∧
      L2GPres μ σ'.mem (L2GTch qb yb G hb sib stb outp W mM (ρ*2^mM)) ∧ r ⊆ r' ∧
      ∀ ρ' < ρ, ∀ h < 2^mM,
        σ'.mem (outp+ρ'*2^mM+h) = ((l2gGateVal (l2gTabUpTo (l2gBit (fsc ρ')) fg rbf fcap W rc mM (2^W)) S ti h : ℕ) : ℤ) ∧
          ((outp+ρ'*2^mM+h : ℕ) : ℤ) ∈ r')
    B (fun _ => l2gTabTime mM W rc + l2gGateTime mM ti + 32*W+60) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun i hi => ?_,?_,subset_rfl,fun ρ' hρ' => absurd hρ' (by omega)⟩
    · have hne : i ≠ 18 := by omega
      simp only [Function.update_apply, hne, if_false]
      rfl
    · exact L2GPres.refl _ _
  · rintro ρ σ2 r2 hρ h18 ⟨hv,pres,hr,hout⟩
    have hρB : ρ < B := hρ
    have hρ1 : ρ*2^mM + 2^mM ≤ B*2^mM := by
      have := Nat.mul_le_mul_right (2^mM) (show ρ+1 ≤ B by omega)
      rw [Nat.add_mul] at this; simpa using this
    have hv1 : σ2.loc 1 = sc := by simpa [l2gOVals] using hv 1 (by norm_num)
    have hv0 : σ2.loc 0 = pw := by simpa [l2gOVals] using hv 0 (by norm_num)
    have hv3 : σ2.loc 3 = qb := by simpa [l2gOVals] using hv 3 (by norm_num)
    have hv11 : σ2.loc 11 = W := by simpa [l2gOVals] using hv 11 (by norm_num)
    have rdb : ∀ {X lx : ℕ} {f : ℕ → ℤ}, GRd μ r X lx f → (∀ t < lx, ¬ L2GTch qb yb G hb sib stb outp W mM (ρ*2^mM) (X+t)) →
        GRd σ2.mem r2 X lx f := fun hX hS => pres.rd hX hS hr
    have rPw : GRd σ2.mem r2 pw (W+1) (fun t => ((2^t : ℕ) : ℤ)) := rdb hpw (fun t ht => by unfold L2GTch; omega)
    have rSc : GRd σ2.mem r2 sc B (fun t => ((fsc t : ℕ) : ℤ)) := rdb hsc (fun t ht => by unfold L2GTch; omega)
    have rG1 : GRd σ2.mem r2 g1 (mM*W) (fun t => ((fg t : ℕ) : ℤ)) := rdb hg (fun t ht => by unfold L2GTch; omega)
    have rRb : GRd σ2.mem r2 rb (rc*W) (fun t => ((rbf t : ℕ) : ℤ)) := rdb hrb (fun t ht => by unfold L2GTch; omega)
    have rSp : GRd σ2.mem r2 sp (ti+1) (fun t => ((S t : ℕ) : ℤ)) := rdb hsp (fun t ht => by unfold L2GTch; omega)
    have rCp : ∀ i < rc, σ2.mem (cp+3*i) = ((fcap i : ℕ) : ℤ) ∧ ((cp+3*i : ℕ) : ℤ) ∈ r2 := fun i hi =>
      ⟨by rw [pres _ (by unfold L2GTch; omega)]; exact (hcap i hi).1,hr (hcap i hi).2⟩
    have hsc_ρ := rSc ρ hρB
    refine IEnds.callG (x := 19) (T' := 32*W+6)
      (R := fun _ μ' r' => GWr σ2.mem μ' r2 r' qb W (fun t => ((l2gBit (fsc ρ) t : ℕ) : ℤ)))
      (l2gBits_imeets hB (hsc2 ρ) (rPw.mono subset_rfl (by omega)) (by omega) (by omega) (by omega) hsw hw)
      (.cons (ESR.load (ESR.addN (ESR.var hv1) (ESR.var h18) (hW _ (by omega))) (by omega) hsc_ρ.1 hsc_ρ.2)
        (.cons (ESR.var hv0) (.cons (ESR.var hv3) (.cons (ESR.var hv11) .nil)))) hd0
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    intro ret μ1 r1 hR σ3 h19 hl3 hm3
    have hv3' : ∀ i, i < 18 → σ3.loc i = (l2gOVals pw sc B qb yb g1 rb rc cp G mM W sp ti outp hb sib stb).getD i 0 :=
      fun i hi => by rw [hl3 i (by omega)]; exact hv i hi
    have hrr1 : r2 ⊆ r1 := hR.2.2.1
    have h18' : σ3.loc 18 = ρ := by rw [hl3 18 (by omega)]; exact h18
    have pS1 : L2GPres σ2.mem σ3.mem (L2GTch qb yb G hb sib stb (outp+ρ*2^mM) W mM (2^mM)) := by
      rw [hm3]; exact (L2GPres.of_wr hR).mono (fun z hz => by unfold L2GTch; omega)
    have rQ : GRd σ3.mem r1 qb W (fun t => ((l2gBit (fsc ρ) t : ℕ) : ℤ)) := by rw [hm3]; exact hR.rd
    have sS := fun {X lx : ℕ} {f : ℕ → ℤ} (hX : GRd σ2.mem r2 X lx f) (hS : ∀ t < lx, ¬ L2GTch qb yb G hb sib stb (outp+ρ*2^mM) W mM (2^mM) (X+t)) (hr' : r2 ⊆ r1) => pS1.rd hX hS hr'
    have q0 : GRd σ3.mem r1 pw (W+1) (fun t => ((2^t : ℕ) : ℤ)) := pS1.rd rPw (fun t ht => by unfold L2GTch; omega) hrr1
    have q1 : GRd σ3.mem r1 g1 (mM*W) (fun t => ((fg t : ℕ) : ℤ)) := pS1.rd rG1 (fun t ht => by unfold L2GTch; omega) hrr1
    have q2 : GRd σ3.mem r1 rb (rc*W) (fun t => ((rbf t : ℕ) : ℤ)) := pS1.rd rRb (fun t ht => by unfold L2GTch; omega) hrr1
    have q3 : ∀ i < rc, σ3.mem (cp+3*i) = ((fcap i : ℕ) : ℤ) ∧ ((cp+3*i : ℕ) : ℤ) ∈ r1 := fun i hi =>
      ⟨by rw [pS1 _ (by unfold L2GTch; omega)]; exact (rCp i hi).1,hrr1 (rCp i hi).2⟩
    have hvv : ∀ i, i < 18 → ∀ x : ℤ, (l2gOVals pw sc B qb yb g1 rb rc cp G mM W sp ti outp hb sib stb).getD i 0 = x → σ3.loc i = x :=
      fun i hi x hx => by rw [hv3' i hi, hx]
    have v0 : σ3.loc 0 = pw := hvv 0 (by norm_num) _ (by simp [l2gOVals])
    have v3 : σ3.loc 3 = qb := hvv 3 (by norm_num) _ (by simp [l2gOVals])
    have v4 : σ3.loc 4 = yb := hvv 4 (by norm_num) _ (by simp [l2gOVals])
    have v5 : σ3.loc 5 = g1 := hvv 5 (by norm_num) _ (by simp [l2gOVals])
    have v6 : σ3.loc 6 = rb := hvv 6 (by norm_num) _ (by simp [l2gOVals])
    have v7 : σ3.loc 7 = rc := hvv 7 (by norm_num) _ (by simp [l2gOVals])
    have v8 : σ3.loc 8 = cp := hvv 8 (by norm_num) _ (by simp [l2gOVals])
    have v9 : σ3.loc 9 = G := hvv 9 (by norm_num) _ (by simp [l2gOVals])
    have v10 : σ3.loc 10 = mM := hvv 10 (by norm_num) _ (by simp [l2gOVals])
    have v11 : σ3.loc 11 = W := hvv 11 (by norm_num) _ (by simp [l2gOVals])
    have hTabIn : L2GTabIn σ3.mem r1 lim pw qb yb g1 rb rc cp G mM W (l2gBit (fsc ρ)) fg rbf fcap :=
      ⟨q0,rQ,q1,q2,q3,fun q => by have := l2gBit_lt (fsc ρ) q; omega,hg1,hr1,hMW,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,
        by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,
        by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega⟩
    refine IEnds.callG (x := 19) (T' := l2gTabTime mM W rc)
      (R := fun _ μ' r' => L2GTabOut σ3.mem μ' r1 r' yb G W mM
        (l2gTabUpTo (l2gBit (fsc ρ)) fg rbf fcap W rc mM (2^W)))
      (l2gTab_imeets hT hB hS hO hI hd hTabIn hsw hw h4)
      (.cons (ESR.var v0) (.cons (ESR.var v3) (.cons (ESR.var v4) (.cons (ESR.var v5) (.cons (ESR.var v6)
        (.cons (ESR.var v7) (.cons (ESR.var v8) (.cons (ESR.var v9) (.cons (ESR.var v10)
          (.cons (ESR.var v11) .nil)))))))))) hd0
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    intro ret2 μ2 r2' hTab σ4 h19' hl4 hm4
    have hTab' : L2GTabOut σ3.mem σ4.mem r1 r2' yb G W mM
        (l2gTabUpTo (l2gBit (fsc ρ)) fg rbf fcap W rc mM (2^W)) := by rw [hm4]; exact hTab
    have hrr2 : r1 ⊆ r2' := hTab'.2.2
    have pS2 : L2GPres σ2.mem σ4.mem (L2GTch qb yb G hb sib stb (outp+ρ*2^mM) W mM (2^mM)) :=
      pS1.trans (S2 := fun z => (G ≤ z ∧ z < G+2^mM) ∨ (yb ≤ z ∧ z < yb+W))
        (fun z (hz : ¬ ((G ≤ z ∧ z < G+2^mM) ∨ (yb ≤ z ∧ z < yb+W))) => hTab'.2.1 z (by omega) (by omega))
        (fun z hz => by simp only [L2GTch] at hz ⊢; omega)
    have hv4 : ∀ i, i < 18 → σ4.loc i = (l2gOVals pw sc B qb yb g1 rb rc cp G mM W sp ti outp hb sib stb).getD i 0 :=
      fun i hi => by rw [hl4 i (by omega)]; exact hv3' i hi
    have hvv4 : ∀ i, i < 18 → ∀ x : ℤ, (l2gOVals pw sc B qb yb g1 rb rc cp G mM W sp ti outp hb sib stb).getD i 0 = x →
        σ4.loc i = x := fun i hi x hx => by rw [hv4 i hi, hx]
    have w0 : σ4.loc 0 = pw := hvv4 0 (by norm_num) _ (by simp [l2gOVals])
    have w9 : σ4.loc 9 = G := hvv4 9 (by norm_num) _ (by simp [l2gOVals])
    have w10 : σ4.loc 10 = mM := hvv4 10 (by norm_num) _ (by simp [l2gOVals])
    have w12 : σ4.loc 12 = sp := hvv4 12 (by norm_num) _ (by simp [l2gOVals])
    have w13 : σ4.loc 13 = ti := hvv4 13 (by norm_num) _ (by simp [l2gOVals])
    have w14 : σ4.loc 14 = outp := hvv4 14 (by norm_num) _ (by simp [l2gOVals])
    have w15 : σ4.loc 15 = hb := hvv4 15 (by norm_num) _ (by simp [l2gOVals])
    have w16 : σ4.loc 16 = sib := hvv4 16 (by norm_num) _ (by simp [l2gOVals])
    have w17 : σ4.loc 17 = stb := hvv4 17 (by norm_num) _ (by simp [l2gOVals])
    have w18 : σ4.loc 18 = ρ := by rw [hl4 18 (by omega)]; exact h18'
    have hrr12 : r2 ⊆ r2' := hrr1.trans hrr2
    have r4Pw : GRd σ4.mem r2' pw (W+1) (fun t => ((2^t : ℕ) : ℤ)) :=
      pS2.rd rPw (fun t ht => by unfold L2GTch; omega) hrr12
    have r4Sp : GRd σ4.mem r2' sp (ti+1) (fun t => ((S t : ℕ) : ℤ)) :=
      pS2.rd rSp (fun t ht => by unfold L2GTch; omega) hrr12
    have pwM := r4Pw mM (by omega)
    have hGin : L2GGateIn σ4.mem r2' lim pw G sp ti (outp+ρ*2^mM) hb sib stb mM
        (l2gTabUpTo (l2gBit (fsc ρ)) fg rbf fcap W rc mM (2^W)) S :=
      ⟨r4Pw.mono subset_rfl (by omega),fun a ha => hTab'.1 a ha,r4Sp,l2gTabUpTo_le _ _ _ _ _ _ _ _,hSlt,
        by omega,by omega,by omega,by omega,by omega,by omega,by omega,
        by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,
        by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,
        by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,
        by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,by unfold L2GDj; omega,
        by unfold L2GDj; omega,by unfold L2GDj; omega⟩
    refine IEnds.l2gCallL (x := 19) (T' := l2gGateTime mM ti)
      (R := fun _ μ' r' => (∀ h < 2^mM, μ' (outp+ρ*2^mM+h) = ((l2gGateVal
          (l2gTabUpTo (l2gBit (fsc ρ)) fg rbf fcap W rc mM (2^W)) S ti h : ℕ) : ℤ) ∧
            ((outp+ρ*2^mM+h : ℕ) : ℤ) ∈ r') ∧
        L2GGFr σ4.mem μ' (outp+ρ*2^mM) (2^mM) hb sib stb mM ∧ r2' ⊆ r')
      (l2gGate_imeets hG hB hX (by omega) hGin hsw hw2 h4)
      (.cons (ESR.var w0) (.cons (ESR.var w9) (.cons (ESR.var w12) (.cons (ESR.var w13)
        (.cons (ESR.addN (ESR.var w14) (ESR.mulN (ESR.var w18)
          (ESR.load (ESR.addN (ESR.var w0) (ESR.var w10) (hW _ (by omega))) (by omega) pwM.1 pwM.2)
          (hW _ (by omega))) (hW _ (by omega)))
        (.cons (ESR.var w15) (.cons (ESR.var w16) (.cons (ESR.var w17) (.cons (ESR.var w10) .nil))))))))) hd0
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    rintro ret3 μ3 r3 ⟨hgt,hfr,hrr3⟩
    have pS3 : L2GPres σ2.mem μ3 (L2GTch qb yb G hb sib stb (outp+ρ*2^mM) W mM (2^mM)) :=
      pS2.trans (S2 := L2GTch qb yb G hb sib stb (outp+ρ*2^mM) W mM (2^mM))
        (fun z hz => hfr z (by unfold L2GTch at hz; omega) (by unfold L2GTch at hz; omega)
          (by unfold L2GTch at hz; omega) (by unfold L2GTch at hz; omega)) (fun z hz => hz.elim id id)
    have hrr3' : r2 ⊆ r3 := hrr12.trans hrr3
    have e1 : (ρ+1)*2^mM = ρ*2^mM+2^mM := by ring
    refine ⟨by simp [Function.update_apply, w18],?_,?_,?_,?_⟩
    · intro i hi
      show Function.update (Function.update σ4.loc 19 ret3) 18 ((ρ:ℤ)+1) i = _
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega)]
      exact hv4 i hi
    · show L2GPres μ μ3 _
      refine pres.trans pS3 (fun z hz => ?_)
      rw [e1]; unfold L2GTch at hz ⊢; omega
    · exact hr.trans hrr3'
    · intro ρ' hρ' h hh
      by_cases he : ρ' = ρ
      · subst he
        exact hgt h hh
      · have hlt : ρ' < ρ := by omega
        have hρ2 : ρ'*2^mM + 2^mM ≤ ρ*2^mM := by
          have := Nat.mul_le_mul_right (2^mM) (show ρ'+1 ≤ ρ by omega)
          rw [Nat.add_mul] at this; simpa using this
        refine ⟨?_,hrr3' (hout ρ' hlt h hh).2⟩
        show μ3 _ = _
        rw [pS3 _ (by unfold L2GTch; omega)]
        exact (hout ρ' hlt h hh).1
  · rintro σ' r' hl ⟨hv,pres,hr,hout⟩
    exact ⟨hout,pres,hr⟩
  · rintro j σ' r' hj hl ⟨hv,pres,hr,hout⟩
    have hv2 : σ'.loc 2 = B := by simpa [l2gOVals] using hv 2 (by norm_num)
    exact ESR.var hv2
  · have : B ≤ lim.space := by omega
    exact hW _ this
  · unfold l2gOuterTime
    simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact le_of_eq (by ring)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesPw` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the power table `[dst, n] ↦ (2^i)_{i ≤ n}`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2gPw_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2gPwBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {dst n : ℕ} (hsp : dst+n+1 ≤ lim.space)
    (hw : ((2^(n+1) : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IMeets lim P p d [(dst : ℤ),(n : ℤ)] μ r (23*n+9)
      fun _ μ' r' => GWr μ μ' r r' dst (n+1) (fun t => ((2^t : ℕ) : ℤ)) := by
  refine IMeets.of_body hP ?_
  unfold l2gPwBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hWn : ∀ z : ℕ, z ≤ 2^(n+1) → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hpos : ∀ t ≤ n, 2^t ≤ 2^(n+1) := fun t ht => Nat.pow_le_pow_right (by norm_num) (by omega)
  set σ0 : State := ⟨frame [(dst : ℤ),(n : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = dst := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = n := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = 0 := by simp [hσ0,frame]
  refine IEnds.storeG (b := dst) (ESR.var f0) (ESR.const (n := 1) (hWn 1 (Nat.one_le_two_pow)))
    (by omega) (by simp only [Expr.cost]; omega) fun σ1 hl1 hm1 ho1 => ?_
  have g0 : σ1.loc 0 = dst := by rw [hl1]; exact f0
  have g1 : σ1.loc 1 = n := by rw [hl1]; exact f1
  have g2 : σ1.loc 2 = 0 := by rw [hl1]; exact f2
  refine IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = dst ∧ σ'.loc 1 = n ∧
      GWr μ σ'.mem r r' dst (j+1) (fun t => ((2^t : ℕ) : ℤ))) n (fun _ => 15) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simpa using g0,by simpa using g1,fun t ht => ?_,fun z hz => ?_,?_,fun t ht => ?_⟩
    · have : t = 0 := by omega
      subst this; simpa using hm1
    · rw [ho1 z (by omega)]
    · exact Set.subset_insert _ _
    · have : t = 0 := by omega
      subst this; simp
  · rintro j σ2 r2 hj h2 ⟨i0,i1,i2,i3,i4,i5⟩
    have hrd : GRd σ2.mem r2 dst (j+1) (fun t => ((2^t : ℕ) : ℤ)) :=
      GWr.rd (show GWr μ σ2.mem r r2 dst (j+1) _ from ⟨i2,i3,i4,i5⟩)
    have hj0 := hrd j (by omega)
    have hjj : ((dst+j : ℕ) : ℤ) ∈ r2 := hj0.2
    have a1 : ESR lim σ2 r2 (v 0 +' v 2 +' k 1) ((dst+j+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.addN (ESR.var i0) (ESR.var h2) (hW _ (by omega))) (ESR.const (n := 1) (by omega)) (hW _ (by omega))
    have ld : ESR lim σ2 r2 (M (v 0 +' v 2)) ((2^j : ℕ) : ℤ) :=
      ESR.load (ESR.addN (ESR.var i0) (ESR.var h2) (hW _ (by omega))) (by omega) (by rw [hj0.1]) hjj
    have e1 : ESR lim σ2 r2 (M (v 0 +' v 2) +' M (v 0 +' v 2)) ((2^j+2^j : ℕ) : ℤ) :=
      ESR.addN ld ld (hWn _ (by have := hpos (j+1) (by omega); rw [pow_succ] at this; omega))
    refine IEnds.l2vsStoreL (b := dst+j+1) a1 e1 (by omega) (by simp only [Expr.cost]; omega) ?_
    intro σ3 hl3 hm3 ho3
    have hp2 : 2^j+2^j = 2^(j+1) := by rw [pow_succ]; ring
    refine ⟨by rw [hl3]; exact h2,by rw [hl3]; exact i0,by rw [hl3]; exact i1,?_,?_,?_,?_⟩
    · intro t ht
      by_cases htj : t < j+1
      · rw [ho3 _ (by omega)]; exact (hrd t htj).1
      · have : t = j+1 := by omega
        subst this; show σ3.mem (dst+j+1) = _; rw [hm3, hp2]
    · intro z hz
      rw [ho3 z (by omega)]; exact i3 z (by omega)
    · exact i4.trans (Set.subset_insert _ _)
    · intro t ht
      by_cases htj : t < j+1
      · exact Set.mem_insert_of_mem _ (i5 t htj)
      · have : t = j+1 := by omega
        subst this; exact Set.mem_insert _ _
  · rintro σ' r' hl ⟨i0,i1,i2⟩
    exact i2
  · rintro j σ' r' hj hl ⟨i0,i1,i2⟩
    exact ⟨trivial,by simpa using i1,trivial⟩
  · exact le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))) hw
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesTop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the top procedure `top`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem ESR.l2gTo {lim : Limits} {σ : State} {r : Set ℤ} {e : Expr} {z z' : ℤ} (h : ESR lim σ r e z)
    (hz : z = z') : ESR lim σ r e z' := hz ▸ h

theorem l2gState_eq {σ σ' : State} {x : ℕ} {z : ℤ} {m : ℕ → ℤ} (h1 : σ'.loc x = z)
    (h2 : ∀ y, y ≠ x → σ'.loc y = σ.loc y) (h3 : σ'.mem = m) :
    σ' = ⟨Function.update σ.loc x z, m⟩ := by
  cases σ'
  simp only at h1 h2 h3
  subst h3
  congr 1
  funext y
  by_cases hy : y = x
  · subst hy; simpa using h1
  · rw [Function.update_of_ne hy]; exact h2 y hy

/-- `x := e` followed by the rest, with the explicit new state. -/
theorem IEnds.l2gSetS {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr}
    {s : Stmt} {Q : State → Set ℤ → Prop} {z : ℤ} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x z, σ.mem⟩ r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setG he hT fun σ' h1 h2 h3 => by rw [l2gState_eq h1 h2 h3]; exact h

/-- A call followed by the rest, with the explicit new state. -/
theorem IEnds.l2gCallS {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T p x : ℕ}
    {args : List Expr} {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt}
    {Q : State → Set ℤ → Prop} (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (hargs : List.Forall₂ (ESR lim σ r) args vals) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc x ret, μ'⟩ r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q :=
  IEnds.callG hp hargs hd hT fun ret μ' r' hR σ' h1 h2 h3 => by
    rw [l2gState_eq h1 h2 h3]; exact h ret μ' r' hR

/-- A last `x := e`, with the explicit new state. -/
theorem IEnds.l2gSetL {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr}
    {Q : State → Set ℤ → Prop} {z : ℤ} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : Q ⟨Function.update σ.loc x z, σ.mem⟩ r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.l2vsSetL he hT fun σ' h1 h2 h3 => by rw [l2gState_eq h1 h2 h3]; exact h

/-- The side selection of `top`. -/
theorem IEnds.l2gTopSel {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} {w : ℤ} {i j fb rp lp rpp sp ti co : ℕ}
    (h4 : σ.loc 4 = w) (h5 : σ.loc 5 = i) (h6 : σ.loc 6 = j) (h9 : σ.loc 9 = fb) (h14 : σ.loc 14 = rp)
    (hlp : σ.mem (fb+2) = lp ∧ ((fb+2 : ℕ) : ℤ) ∈ r) (hrpp : σ.mem (fb+3) = rpp ∧ ((fb+3 : ℕ) : ℤ) ∈ r)
    (hsel : (w = 1 ∧ sp = rpp ∧ ti = j ∧ co = 2) ∨ (w ≠ 1 ∧ sp = lp ∧ ti = i ∧ co = 1))
    (hsp : fb+3 < lim.space) (hwd : rp+2 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hk : ∀ n : ℕ, n ≤ 4 → (n : ℤ) ≤ lim.word)
    (hT : 60 ≤ T)
    (h : IEnds lim P d s ⟨Function.update (Function.update (Function.update σ.loc 15 sp) 16 ti) 17
      ((rp+co : ℕ) : ℤ),σ.mem⟩ r (T-60) Q) :
    IEnds lim P d (.ite (v 4 =' k 1)
      (.set 15 (M (v 9 +' k 3)) ;; .set 16 (v 6) ;; .set 17 (v 14 +' k 2))
      (.set 15 (M (v 9 +' k 2)) ;; .set 16 (v 5) ;; .set 17 (v 14 +' k 1)) ;; s) σ r T Q := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  refine IEnds.l2vsSeq (T₁ := 60) (Q₁ := fun σ' r' => σ' = ⟨Function.update (Function.update
    (Function.update σ.loc 15 sp) 16 ti) 17 ((rp+co : ℕ) : ℤ),σ.mem⟩ ∧ r' = r) ?_ ?_ hT
  · refine IEnds.l2vsIteEq (ESR.var h4) (ESR.const (n := 1) (hk 1 (by omega))) (fun heq => ?_) (fun hne => ?_)
      (by simp only [Expr.cost]; omega)
    · have heq' : w = 1 := by simpa using heq
      rcases hsel with ⟨_,hs1,hs2,hs3⟩ | ⟨hne,_⟩
      · subst hs1 hs2 hs3
        refine IEnds.l2gSetS (z := (sp : ℤ))
          (ESR.load (ESR.addN (ESR.var h9) (ESR.const (n := 3) (hk 3 (by omega))) (hW _ (by omega)))
            (by omega) hrpp.1 hrpp.2) (by simp only [Expr.cost]; omega) ?_
        refine IEnds.l2gSetS (z := (ti : ℤ)) (ESR.var (by simpa [Function.update_apply] using h6))
          (by simp only [Expr.cost]; omega) ?_
        refine IEnds.l2gSetL (z := ((rp+2 : ℕ) : ℤ))
          (ESR.addN (ESR.var (by simpa [Function.update_apply] using h14)) (ESR.const (n := 2) (hk 2 (by omega)))
            (hW _ (by omega))) (by simp only [Expr.cost]; omega) ?_
        exact ⟨rfl,rfl⟩
      · exact absurd heq' hne
    · have hne' : w ≠ 1 := by
        intro h1; apply hne; rw [h1]; rfl
      rcases hsel with ⟨h1,_⟩ | ⟨_,hs1,hs2,hs3⟩
      · exact absurd h1 hne'
      · subst hs1 hs2 hs3
        refine IEnds.l2gSetS (z := (sp : ℤ))
          (ESR.load (ESR.addN (ESR.var h9) (ESR.const (n := 2) (hk 2 (by omega))) (hW _ (by omega)))
            (by omega) hlp.1 hlp.2) (by simp only [Expr.cost]; omega) ?_
        refine IEnds.l2gSetS (z := (ti : ℤ)) (ESR.var (by simpa [Function.update_apply] using h5))
          (by simp only [Expr.cost]; omega) ?_
        refine IEnds.l2gSetL (z := ((rp+1 : ℕ) : ℤ))
          (ESR.addN (ESR.var (by simpa [Function.update_apply] using h14)) (ESR.const (n := 1) (hk 1 (by omega)))
            (hW _ (by omega))) (by simp only [Expr.cost]; omega) ?_
        exact ⟨rfl,rfl⟩
  · rintro σ' r' ⟨rfl,rfl⟩
    exact h

theorem GWr.ext' {a b c : ℕ → ℤ} {r1 r2 r3 : Set ℤ} {p n m : ℕ} {F : ℕ → ℤ}
    (h1 : GWr a b r1 r2 p n F) (h2 : GWr b c r2 r3 (p+n) m (fun t => F (n+t))) :
    GWr a c r1 r3 p (n+m) F := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    by_cases h : t < n
    · rw [h2.2.1 _ (Or.inl (by omega))]; exact h1.1 t h
    · have := h2.1 (t-n) (by omega)
      simpa [show n+(t-n) = t by omega, show p+n+(t-n) = p+t by omega] using this
  · intro z hz; rw [h2.2.1 _ (by omega)]; exact h1.2.1 _ (by omega)
  · exact h1.2.2.1.trans h2.2.2.1
  · intro t ht
    by_cases h : t < n
    · exact h2.2.2.1 (h1.2.2.2 t h)
    · have := h2.2.2.2 (t-n) (by omega)
      simpa [show p+n+(t-n) = p+t by omega] using this

theorem GWr.congr {a b : ℕ → ℤ} {r1 r2 : Set ℤ} {p n : ℕ} {F F' : ℕ → ℤ}
    (h : GWr a b r1 r2 p n F) (hF : ∀ t < n, F t = F' t) : GWr a b r1 r2 p n F' :=
  ⟨fun t ht => (h.1 t ht).trans (hF t ht),h.2.1,h.2.2.1,h.2.2.2⟩

set_option maxHeartbeats 8000000 in
theorem l2gTopLoop {lim : Limits} {P : Program} {d pB T : ℕ} (hB : P[pB]? = some l2gBitsBody)
    (hd : d < lim.depth) {σ : State} {r : Set ℤ} {rc W g rb rp : ℕ} {mask : ℕ → ℕ}
    (s12 : σ.loc 12 = W) (s13 : σ.loc 13 = rc) (s14 : σ.loc 14 = rp) (s18 : σ.loc 18 = g)
    (s24 : σ.loc 24 = rb)
    (hmask : ∀ q < rc, σ.mem (rp+3*q) = ((mask q : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ r)
    (hmask2 : ∀ q, mask q < 2^W) (hrcw : (rc : ℤ) ≤ lim.word)
    (hpw : GRd σ.mem r g W (fun t => ((2^t : ℕ) : ℤ)))
    (l1 : rp+3*rc ≤ rb) (l2 : g+W ≤ rb) (l3 : rb+rc*W ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^W : ℕ) : ℤ) ≤ lim.word) (h3 : (3:ℤ) ≤ lim.word)
    (hT : rc*(32*W+29)+6 ≤ T) :
    IEnds lim P d (Stmt.for 28 (v 13)
        (Stmt.call pB [Light.M (v 14 +' (k 3 *' v 28)), v 18, v 24 +' v 28 *' v 12, v 12] 29))
      σ r T (fun σ' r' => (∀ x, x ≠ 28 → x ≠ 29 → σ'.loc x = σ.loc x) ∧
        GWr σ.mem σ'.mem r r' rb (rc*W) (fun t => ((l2gBit (mask (t/W)) (t%W) : ℕ) : ℤ))) := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  refine IEnds.forVar (I := fun j σ' r' => (∀ x, x ≠ 28 → x ≠ 29 → σ'.loc x = σ.loc x) ∧
    GWr σ.mem σ'.mem r r' rb (j*W) (fun t => ((l2gBit (mask (t/W)) (t%W) : ℕ) : ℤ))) rc (fun _ => 32*W+21)
    ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x h1 _ => by simp [Function.update_apply, h1],fun t ht => absurd ht (by omega),
      fun z _ => rfl,subset_rfl,fun t ht => absurd ht (by omega)⟩
  · rintro j σ2 r2 hj h4 ⟨i1,i2⟩
    have hjW : j*W+W ≤ rc*W := by
      have := Nat.mul_le_mul_right W (show j+1 ≤ rc by omega)
      rw [Nat.add_mul] at this; omega
    have e12 : σ2.loc 12 = W := by rw [i1 12 (by omega) (by omega)]; exact s12
    have e14 : σ2.loc 14 = rp := by rw [i1 14 (by omega) (by omega)]; exact s14
    have e18 : σ2.loc 18 = g := by rw [i1 18 (by omega) (by omega)]; exact s18
    have e24 : σ2.loc 24 = rb := by rw [i1 24 (by omega) (by omega)]; exact s24
    have hm := hmask j hj
    have hm2 : σ2.mem (rp+3*j) = ((mask j : ℕ) : ℤ) := by
      rw [i2.2.1 _ (Or.inl (by omega))]; exact hm.1
    have hpw2 : GRd σ2.mem r2 g W (fun t => ((2^t : ℕ) : ℤ)) := GRd.of_wr hpw i2 (Or.inl (by omega))
    have h3' : ((3 : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast h3
    have hA : ESR lim σ2 r2 (Light.M (v 14 +' (k 3 *' v 28))) ((mask j : ℕ) : ℤ) :=
      ESR.load (ESR.addN (za := rp) (zb := 3*j) (ESR.var e14)
        (ESR.mulN (za := 3) (zb := j) (ESR.const h3') (ESR.var h4) (hW _ (by omega))) (hW _ (by omega)))
        (by omega) hm2 (i2.2.2.1 hm.2)
    have hB2 : ESR lim σ2 r2 (v 24 +' v 28 *' v 12) ((rb+j*W : ℕ) : ℤ) :=
      ESR.addN (za := rb) (zb := j*W) (ESR.var e24) (ESR.mulN (za := j) (zb := W) (ESR.var h4) (ESR.var e12)
        (hW _ (by omega))) (hW _ (by omega))
    refine IEnds.l2gCallL (x := 29) (vals := [((mask j : ℕ) : ℤ),(g : ℤ),((rb+j*W : ℕ) : ℤ),(W : ℤ)])
      (T' := 32*W+6) (R := fun _ μ' r' => GWr σ2.mem μ' r2 r' (rb+j*W) W (fun t => ((l2gBit (mask j) t : ℕ) : ℤ)))
      (l2gBits_imeets hB (hmask2 j) hpw2 (by omega) (by omega) (Or.inr (by omega)) hsw hw)
      (.cons hA (.cons (ESR.var e18) (.cons hB2 (.cons (ESR.var e12) .nil)))) hd
      (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
    intro ret μ' r' hR
    refine ⟨by simp [h4],fun x hx1 hx2 => by simp [Function.update_apply, hx1, hx2, i1 x hx1 hx2],?_⟩
    have hR' : GWr σ2.mem μ' r2 r' (rb+j*W) W (fun t => ((fun t => ((l2gBit (mask (t/W)) (t%W) : ℕ) : ℤ)) (j*W+t))) :=
      hR.congr (fun t ht => by
        have hW0 : 0 < W := by omega
        have h1 : (j*W+t)/W = j := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW0, Nat.div_eq_of_lt ht]; simp
        have h2 : (j*W+t)%W = t := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
        simp only [h1,h2])
    rw [show (j+1)*W = j*W+W by ring]
    exact GWr.ext' i2 hR'
  · intro σ2 r2 h4 ⟨i1,i2⟩
    exact ⟨i1,by simpa using i2⟩
  · intro j σ2 r2 hj h4 ⟨i1,i2⟩
    exact ESR.var (lim := lim) (r := r2) (by rw [i1 13 (by omega) (by omega)]; exact s13)
  · exact hrcw
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have e : rc*((v 13).cost + (32*W+21) + 7) = rc*(32*W+29) := by simp only [Expr.cost]; congr 1; omega
    rw [e]; simp only [Expr.cost]; omega

/-- The position of the gate table word. -/
def l2gGt (g M W rc : ℕ) : ℕ := g+(W+1)+W+W+M+M+M+rc*W+2^M

/-- The time of `top`. -/
def l2gTopTime (M W rc ti B : ℕ) : ℕ :=
  600 + 14*M + 14*W + 23*W + rc*(32*W+60) + l2gOuterTime M W rc ti B

macro "l2gtm" : tactic => `(tactic| (simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,l2gTopTime,l2wbvDivTime]; omega))

set_option hygiene false in
macro "l2greg " n:num : tactic => `(tactic| first
  | (rw [hl2 $n (by omega) (by omega)]; simp [hσ0,frame])
  | simp [hσ0,frame])

set_option hygiene false in
macro "l2greg2 " n:num : tactic => `(tactic| first
  | (simp only [Function.update_apply]; rw [if_neg (by omega)]; rw [hl2 $n (by omega) (by omega)]; simp [hσ0,frame])
  | (simp only [Function.update_apply]; rw [if_neg (by omega)]; simp [hσ0,frame]))

set_option maxHeartbeats 16000000 in
theorem l2gTop_imeets {lim : Limits} {P : Program} {d p pOut pB pT pS pO pI pG pX pPw pDiv : ℕ}
    (hP : P[p]? = some (l2gTopBody pOut pB pPw pDiv)) (hOut : P[pOut]? = some (l2gOuterBody pB pT pG))
    (hB : P[pB]? = some l2gBitsBody) (hT : P[pT]? = some (l2gTabBody pB pS pO pI))
    (hS : P[pS]? = some l2gSubBody) (hO : P[pO]? = some l2gOkBody) (hI : P[pI]? = some l2gImgBody)
    (hG : P[pG]? = some (l2gGateBody pB pX)) (hX : P[pX]? = some l2gXorBody)
    (hPw : P[pPw]? = some l2gPwBody) (hDiv : P[pDiv]? = some l2wbvDivBody)
    (hd : d+2 < lim.depth) {μ : ℕ → ℤ} {r : Set ℤ} {lay g1 sc B g : ℕ} {w : ℤ} {i j : ℕ}
    {M W rc stop fb hdr rp lp rpp sp ti co : ℕ} {mask capL capR fcap : ℕ → ℕ}
    {SL SR S fsc fg : ℕ → ℕ}
    (hstop : μ (lay+10) = stop ∧ ((lay+10 : ℕ) : ℤ) ∈ r)
    (hfb : μ (stop+12) = fb ∧ ((stop+12 : ℕ) : ℤ) ∈ r)
    (hhdr : μ (lay+1) = hdr ∧ ((lay+1 : ℕ) : ℤ) ∈ r)
    (hsites : μ (hdr+3) = ((2*M : ℕ) : ℤ) ∧ ((hdr+3 : ℕ) : ℤ) ∈ r)
    (hrc : μ (fb+4) = rc ∧ ((fb+4 : ℕ) : ℤ) ∈ r) (hrp : μ (fb+5) = rp ∧ ((fb+5 : ℕ) : ℤ) ∈ r)
    (hlp : μ (fb+2) = lp ∧ ((fb+2 : ℕ) : ℤ) ∈ r) (hrpp : μ (fb+3) = rpp ∧ ((fb+3 : ℕ) : ℤ) ∈ r)
    (hmask : ∀ q < rc, μ (rp+3*q) = ((mask q : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ r)
    (hmask2 : ∀ q, mask q < 2^W)
    (hcap : ∀ q < rc, μ (rp+3*q+co) = ((fcap q : ℕ) : ℤ) ∧ ((rp+3*q+co : ℕ) : ℤ) ∈ r)
    (hsel : (w = 1 ∧ sp = rpp ∧ ti = j ∧ co = 2) ∨ (w ≠ 1 ∧ sp = lp ∧ ti = i ∧ co = 1))
    (hSp : GRd μ r sp (ti+1) (fun t => ((S t : ℕ) : ℤ))) (hSlt : ∀ t, S t < 2^M)
    (hsc : GRd μ r sc B (fun t => ((fsc t : ℕ) : ℤ))) (hsc2 : ∀ t, fsc t < 2^W)
    (hg : GRd μ r g1 (M*W) (fun t => ((fg t : ℕ) : ℤ))) (hg1 : ∀ t, fg t ≤ 1)
    (hrcw : (rc : ℤ) ≤ lim.word) (hMW : M ≤ W) (hWdef : W = (10107*M+999)/1000)
    (l1 : lay+11 ≤ g) (l2 : sc+B ≤ g) (l3 : g1+M*W ≤ g) (l4 : rp+3*rc+2 ≤ g) (l5 : sp+(ti+1) ≤ g)
    (l6 : stop+13 ≤ g) (l7 : hdr+4 ≤ g) (l8 : fb+6 ≤ g) (l9 : rp+3 ≤ g)
    (hspace : l2gGt g M W rc+1+B*2^M ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word) (h4 : (4 : ℤ) ≤ lim.word)
    (hw2 : ((10107*M+20000 : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(lay : ℤ),(g1 : ℤ),(sc : ℤ),(B : ℤ),w,(i : ℤ),(j : ℤ),(g : ℤ)] μ r
      (l2gTopTime M W rc ti B)
      fun ret μ' r' => ret = ((l2gGt g M W rc : ℕ) : ℤ) ∧
        (∀ ρ < B, ∀ h < 2^M, μ' (l2gGt g M W rc+1+ρ*2^M+h) = ((l2gGateVal
          (l2gTabUpTo (l2gBit (fsc ρ)) fg (fun t => l2gBit (mask (t/W)) (t%W)) fcap W rc M (2^W)) S ti h : ℕ) : ℤ) ∧
          ((l2gGt g M W rc+1+ρ*2^M+h : ℕ) : ℤ) ∈ r') ∧
        μ' (l2gGt g M W rc) = ((l2gGt g M W rc+1+B*2^M : ℕ) : ℤ) ∧ ((l2gGt g M W rc : ℕ) : ℤ) ∈ r' ∧
        (∀ z, (z < g ∨ l2gGt g M W rc+1+B*2^M ≤ z) → μ' z = μ z) ∧ r ⊆ r' := by
  refine IMeets.of_body hP ?_
  unfold l2gTopBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hk : ∀ n : ℕ, n ≤ 20000 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast (by omega : n ≤ 10107*M+20000)) hw2
  have hd0 : d < lim.depth := by omega
  have h2M : 0 < 2^M := Nat.two_pow_pos _
  have h2W : 0 < 2^W := Nat.two_pow_pos _
  have h3 : (3 : ℤ) ≤ lim.word := by have := hk 3 (by omega); exact_mod_cast this
  have hk' : ∀ n : ℕ, n ≤ 4 → (n : ℤ) ≤ lim.word := fun n hn => hk n (by omega)
  have hW' : ∀ z : ℕ, z ≤ 10107*M+20000 → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw2
  have hsp' : g+(W+1)+W+W+M+M+M+rc*W+2^M+1+B*2^M ≤ lim.space := by unfold l2gGt at hspace; exact hspace
  have hgs : g ≤ lim.space := by
    have t1 : g + (W + 1) + W + W + M + M + M ≤ lim.space := by
      have := Nat.le_add_right (g + (W + 1) + W + W + M + M + M) (rc * W + 2 ^ M + 1 + B * 2 ^ M)
      omega
    omega
  set σ0 : State := ⟨frame [(lay : ℤ),(g1 : ℤ),(sc : ℤ),(B : ℤ),w,(i : ℤ),(j : ℤ),(g : ℤ)],μ⟩ with hσ0
  refine IEnds.l2gSetS (z := (stop : ℤ))
    (ESR.load (ESR.addN (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 10) (hk 10 (by omega))) (hW _ (by omega)))
      (show lay+10 < lim.space by omega) hstop.1 hstop.2) (by l2gtm) ?_
  have lv : ∀ (σ : State) (x : ℕ) (a : ℤ), σ.loc x = a → σ.loc x = a := fun _ _ _ h => h
  refine IEnds.l2gSetS (z := (fb : ℤ))
    (ESR.load (ESR.addN (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 12) (hk 12 (by omega)))
      (hW _ (by omega))) (show stop+12 < lim.space by omega) hfb.1 hfb.2)
    (by l2gtm) ?_
  refine IEnds.l2gSetS (z := (hdr : ℤ))
    (ESR.load (ESR.addN (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 1) (hk 1 (by omega)))
      (hW _ (by omega))) (show lay+1 < lim.space by omega) hhdr.1 hhdr.2)
    (by l2gtm) ?_
  refine IEnds.l2gSetS (z := ((2*M : ℕ) : ℤ))
    (ESR.load (ESR.addN (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 3) (hk 3 (by omega)))
      (hW _ (by omega))) (show hdr+3 < lim.space by omega) hsites.1 hsites.2)
    (by l2gtm) ?_
  refine IEnds.l2gCallS (x := 11) (T' := l2wbvDivTime (2*M/2)) (vals := [((2*M : ℕ) : ℤ),((2 : ℕ) : ℤ)])
    (R := fun ret μ' r' => ret = ((2*M/2 : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) ?hp ?hargs hd0 ?hT ?cont
  case hp => exact l2wbv_div_imeets hDiv (by omega)
  case hargs => exact .cons (ESR.var (by simp [hσ0,frame])) (.cons (ESR.const (n := 2) (hk 2 (by omega))) .nil)
  case hT => l2gtm
  case cont =>
  rintro ret μ1 r1 ⟨hret,hm1,hr1⟩
  subst μ1
  subst r1
  have hret' : ret = (M : ℤ) := by rw [hret]; congr 1; omega
  subst hret'
  refine IEnds.l2gCallS (x := 12) (T' := l2wbvDivTime ((10107*M+999)/1000))
    (vals := [((10107*M+999 : ℕ) : ℤ),((1000 : ℕ) : ℤ)])
    (R := fun ret μ' r' => ret = (((10107*M+999)/1000 : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) ?hp ?hargs hd0 ?hT ?cont
  case hp => exact l2wbv_div_imeets hDiv (by omega)
  case hargs =>
    exact .cons (ESR.addN (ESR.mulN (zb := M) (ESR.const (n := 10107) (hk 10107 (by omega)))
        (ESR.var (by simp [hσ0,frame])) (hW' _ (by omega))) (ESR.const (n := 999) (hk 999 (by omega)))
        (hW' _ (by omega)))
      (.cons (ESR.const (n := 1000) (hk 1000 (by omega))) .nil)
  case hT => l2gtm
  case cont =>
  rintro ret μ1 r1 ⟨hret,hm1,hr1⟩
  subst μ1
  subst r1
  have hret' : ret = (W : ℤ) := by rw [hret, hWdef]
  subst hret'
  refine IEnds.l2gSetS (z := (rc : ℤ)) ?he13 (by l2gtm) ?_
  case he13 =>
    exact ESR.load (ESR.addN (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 4) (hk 4 (by omega)))
      (hW _ (by omega))) (show fb+4 < lim.space by omega) hrc.1 hrc.2
  refine IEnds.l2gSetS (z := (rp : ℤ)) ?he14 (by l2gtm) ?_
  case he14 =>
    exact ESR.load (ESR.addN (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 5) (hk 5 (by omega)))
      (hW _ (by omega))) (show fb+5 < lim.space by omega) hrp.1 hrp.2
  refine IEnds.l2gTopSel (w := w) (i := i) (j := j) (fb := fb) (rp := rp) (lp := lp) (rpp := rpp) (sp := sp)
    (ti := ti) (co := co) ?h4 ?h5 ?h6 ?h9 ?h14 ⟨hlp.1,hlp.2⟩ ⟨hrpp.1,hrpp.2⟩ hsel (by omega) (by omega) hsw hk' ?hT ?cont
  case h4 => simp [hσ0,frame]
  case h5 => simp [hσ0,frame]
  case h6 => simp [hσ0,frame]
  case h9 => simp [hσ0,frame]
  case h14 => simp [hσ0,frame]
  case hT => l2gtm
  case cont =>
  have hgw : g ≤ lim.space := hgs
  refine IEnds.l2gSetS (z := (g : ℤ)) (ESR.var (by simp [hσ0,frame])) (by l2gtm) ?_
  refine IEnds.l2gCallS (x := 29) (T' := 23*W+9) (vals := [(g : ℤ),(W : ℤ)])
    (R := fun _ μ' r' => GWr μ μ' r r' g (W+1) (fun t => ((2^t : ℕ) : ℤ))) ?hp ?hargs hd0 ?hT ?cont
  case hp => exact l2gPw_imeets hPw (by omega) hw hsw
  case hargs => exact .cons (ESR.var (by simp [hσ0,frame])) (.cons (ESR.var (by simp [hσ0,frame])) .nil)
  case hT => l2gtm
  case cont =>
  rintro ret μ1 r1 hR
  obtain ⟨qb,hqb⟩ : ∃ qb, qb = g+W+1 := ⟨_,rfl⟩
  obtain ⟨yb,hyb⟩ : ∃ yb, yb = qb+W := ⟨_,rfl⟩
  obtain ⟨hb,hhb⟩ : ∃ hb, hb = yb+W := ⟨_,rfl⟩
  obtain ⟨sib,hsib⟩ : ∃ sib, sib = hb+M := ⟨_,rfl⟩
  obtain ⟨stb,hstb⟩ : ∃ stb, stb = sib+M := ⟨_,rfl⟩
  obtain ⟨rb,hrb⟩ : ∃ rb, rb = stb+M := ⟨_,rfl⟩
  obtain ⟨G,hGe⟩ : ∃ G, G = rb+rc*W := ⟨_,rfl⟩
  have hpwM := hR.1 M (by omega)
  have hpwM' := hR.2.2.2 M (by omega)
  refine IEnds.l2gSetS (z := (qb : ℤ)) (ESR.l2gTo (ESR.addN (za := g+W) (zb := 1) (ESR.addN (za := g) (zb := W) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (ESR.const (n := 1) (hk 1 (by omega))) (hW _ (by omega))) (by rw [hqb])) (by l2gtm) ?_
  refine IEnds.l2gSetS (z := (yb : ℤ)) (ESR.l2gTo (ESR.addN (za := qb) (zb := W) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hyb])) (by l2gtm) ?_
  refine IEnds.l2gSetS (z := (hb : ℤ)) (ESR.l2gTo (ESR.addN (za := yb) (zb := W) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hhb])) (by l2gtm) ?_
  refine IEnds.l2gSetS (z := (sib : ℤ)) (ESR.l2gTo (ESR.addN (za := hb) (zb := M) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hsib])) (by l2gtm) ?_
  refine IEnds.l2gSetS (z := (stb : ℤ)) (ESR.l2gTo (ESR.addN (za := sib) (zb := M) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hstb])) (by l2gtm) ?_
  refine IEnds.l2gSetS (z := (rb : ℤ)) (ESR.l2gTo (ESR.addN (za := stb) (zb := M) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hrb])) (by l2gtm) ?_
  refine IEnds.l2gSetS (z := (G : ℤ)) (ESR.l2gTo (ESR.addN (za := rb) (zb := rc*W) (ESR.var (by simp [hσ0,frame]))
    (ESR.mulN (za := rc) (zb := W) (ESR.var (by simp [hσ0,frame])) (ESR.var (by simp [hσ0,frame])) (hW _ (by omega)))
    (hW _ (by omega))) (by rw [hGe])) (by l2gtm) ?_
  have hGt : G + 2^M = l2gGt g M W rc := by unfold l2gGt; omega
  refine IEnds.l2gSetS (z := ((l2gGt g M W rc : ℕ) : ℤ)) (ESR.l2gTo (ESR.addN (za := G) (zb := 2^M) (ESR.var (by simp [hσ0,frame]))
    (ESR.load (ESR.addN (za := g) (zb := M) (ESR.var (by simp [hσ0,frame])) (ESR.var (by simp [hσ0,frame])) (hW _ (by omega)))
      (show g+M < lim.space by omega) hpwM (by simpa using hpwM')) (hW _ (by omega))) (by rw [hGt])) (by l2gtm) ?_
  refine IEnds.l2gSetS (z := ((l2gGt g M W rc + 1 : ℕ) : ℤ)) (ESR.l2gTo (ESR.addN (za := l2gGt g M W rc) (zb := 1)
    (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 1) (hk 1 (by omega))) (hW _ (by omega))) rfl) (by l2gtm) ?_
  have hco : co ≤ 2 := by rcases hsel with ⟨_,_,_,h⟩ | ⟨_,_,_,h⟩ <;> omega
  have hloopT : rc*(32*W+29) ≤ rc*(32*W+60) := Nat.mul_le_mul_left _ (by omega)
  have hrc1 : ∀ z, z < g → μ1 z = μ z := fun z hz => hR.2.1 z (Or.inl hz)
  refine IEnds.l2vsSeq (T₁ := rc*(32*W+29)+6)
    (l2gTopLoop (pB := pB) (g := g) (rb := rb) (rp := rp) (mask := mask) (W := W) (rc := rc) hB hd0
      ?s12 ?s13 ?s14 ?s18 ?s24 ?hm hmask2 hrcw ?hpw ?l1 ?l2 ?l3 hsw ?hw h3 le_rfl) ?_ (by l2gtm)
  case s12 => simp [hσ0,frame]
  case s13 => simp [hσ0,frame]
  case s14 => simp [hσ0,frame]
  case s18 => simp [hσ0,frame]
  case s24 => simp [hσ0,frame]
  case hm =>
    intro q hq
    exact ⟨by simp only []; rw [hrc1 _ (by omega)]; exact (hmask q hq).1,hR.2.2.1 (hmask q hq).2⟩
  case hpw => exact (hR.rd).mono subset_rfl (by omega)
  case l1 => omega
  case l2 => omega
  case l3 => omega
  case hw => exact le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ W)) hw
  rintro σ' r' ⟨hl2,hgw2⟩
  replace hgw2 : GWr μ1 σ'.mem r1 r' rb (rc*W) (fun t => ((l2gBit (mask (t/W)) (t%W) : ℕ) : ℤ)) := hgw2
  have hfr : ∀ z, z < g → σ'.mem z = μ z := fun z hz => by
    rw [hgw2.2.1 z (Or.inl (by omega)), hrc1 z hz]
  have hsub : r ⊆ r' := hR.2.2.1.trans hgw2.2.2.1
  have hmv : ∀ (q m : ℕ) (f : ℕ → ℤ), GRd μ r q m f → q+m ≤ g → GRd σ'.mem r' q m f :=
    fun q m f h hq t ht => ⟨by rw [hfr _ (by omega)]; exact (h t ht).1, hsub (h t ht).2⟩
  have hpwL : GRd σ'.mem r' g (W+1) (fun t => ((2^t : ℕ) : ℤ)) :=
    GRd.of_wr (hR.rd) hgw2 (Or.inl (by omega))
  have hrbL : GRd σ'.mem r' rb (rc*W) (fun t => ((l2gBit (mask (t/W)) (t%W) : ℕ) : ℤ)) := hgw2.rd
  have hcapL : ∀ i < rc, σ'.mem (rp+co+3*i) = ((fcap i : ℕ) : ℤ) ∧ ((rp+co+3*i : ℕ) : ℤ) ∈ r' := by
    intro i hi
    have := hcap i hi
    rw [show rp+co+3*i = rp+3*i+co by omega, hfr _ (by omega)]
    exact ⟨this.1, hsub this.2⟩
  have hr1 : ∀ i, (fun t => l2gBit (mask (t/W)) (t%W)) i ≤ 1 := fun i => by
    have := Nat.mod_lt (mask (i/W)/2^(i%W)) (show 0 < 2 by norm_num)
    simp only [l2gBit]; omega
  refine IEnds.l2gCallS (x := 29) (vals := l2gOVals g sc B qb yb g1 rb rc (rp+co) G M W sp ti
      (l2gGt g M W rc+1) hb sib stb) (T' := l2gOuterTime M W rc ti B)
    (l2gOuter_imeets (pB := pB) (pT := pT) (pG := pG) (pS := pS) (pO := pO) (pI := pI) (pX := pX)
      (qb := qb) (yb := yb) (hb := hb) (sib := sib) (stb := stb) (G := G) (rb := rb) (rc := rc) (cp := rp+co)
      (outp := l2gGt g M W rc+1) (mM := M) (W := W) (sp := sp) (ti := ti) (sc := sc) (B := B) (g1 := g1)
      (fsc := fsc) (fg := fg) (rbf := fun t => l2gBit (mask (t/W)) (t%W)) (fcap := fcap) (S := S)
      hOut hB hT hS hO hI hG hX (by omega) hpwL (hmv _ _ _ hsc (by omega)) hsc2 (hmv _ _ _ hg (by omega))
      hrbL hcapL (hmv _ _ _ hSp (by omega)) hg1 hr1 hMW hSlt (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hsw (le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ W)) hw) h4)
    ?hargs hd0 ?hT ?cont
  case hargs =>
    refine .cons (ESR.var (by l2greg 18)) (.cons (ESR.var (by l2greg 2)) (.cons (ESR.var (by l2greg 3))
      (.cons (ESR.var (by l2greg 19)) (.cons (ESR.var (by l2greg 20)) (.cons (ESR.var (by l2greg 1))
      (.cons (ESR.var (by l2greg 24)) (.cons (ESR.var (by l2greg 13)) (.cons (ESR.var (by l2greg 17))
      (.cons (ESR.var (by l2greg 25)) (.cons (ESR.var (by l2greg 11)) (.cons (ESR.var (by l2greg 12))
      (.cons (ESR.var (by l2greg 15)) (.cons (ESR.var (by l2greg 16)) (.cons (ESR.var (by l2greg 27))
      (.cons (ESR.var (by l2greg 21)) (.cons (ESR.var (by l2greg 22)) (.cons (ESR.var (by l2greg 23)) .nil)))))))))))))))))
  case hT => l2gtm
  case cont =>
  rintro ret μ3 r3 ⟨hout,hpres,hsub3⟩
  have hgtd : l2gGt g M W rc = G + 2^M := hGt.symm
  have hM3 : μ3 (g+M) = ((2^M : ℕ) : ℤ) ∧ ((g+M : ℕ) : ℤ) ∈ r3 := by
    have h1 := hpwL M (by omega)
    refine ⟨?_,hsub3 h1.2⟩
    rw [hpres (g+M) (by simp only [L2GTch]; omega)]; exact h1.1
  refine IEnds.l2gSetS (z := ((l2gGt g M W rc+1+B*2^M : ℕ) : ℤ)) (ESR.addN (za := l2gGt g M W rc+1) (zb := B*2^M)
    (ESR.var (by l2greg2 27)) (ESR.mulN (za := B) (zb := 2^M) (ESR.var (by l2greg2 3))
      (ESR.load (ESR.addN (za := g) (zb := M) (ESR.var (by l2greg2 18)) (ESR.var (by l2greg2 11)) (hW _ (by omega)))
        (show g+M < lim.space by omega) hM3.1 hM3.2) (hW _ (by omega))) (hW _ (by omega))) (by l2gtm) ?_
  refine IEnds.l2vsSeq (T₁ := 3) (Q₁ := fun σ'' r'' => σ''.loc 26 = ((l2gGt g M W rc : ℕ) : ℤ) ∧
      σ''.mem (l2gGt g M W rc) = ((l2gGt g M W rc+1+B*2^M : ℕ) : ℤ) ∧
      (∀ y, y ≠ l2gGt g M W rc → σ''.mem y = μ3 y) ∧ r'' = insert ((l2gGt g M W rc : ℕ) : ℤ) r3)
    (IEnds.l2vsStoreL (b := l2gGt g M W rc) (z := ((l2gGt g M W rc+1+B*2^M : ℕ) : ℤ))
      (ESR.var (by l2greg2 26)) (ESR.var (by simp)) (by omega) (by simp only [Expr.cost]; omega) ?_) ?_ (by l2gtm)
  · intro σ'' hl hm hy
    refine ⟨?_,hm,hy,rfl⟩
    rw [hl]; l2greg2 26
  · rintro σ'' r'' ⟨h26,hm,hy,rfl⟩
    refine IEnds.l2gSetL (z := ((l2gGt g M W rc : ℕ) : ℤ)) (ESR.var h26) (by l2gtm) ?_
    have hnt : ∀ z, (z < g ∨ l2gGt g M W rc+1+B*2^M ≤ z) → ¬ L2GTch qb yb G hb sib stb (l2gGt g M W rc+1) W M (B*2^M) z := by
      intro z hz; simp only [L2GTch]; omega
    refine ⟨by simp,fun ρ hρ h hh => ?_,by simpa using hm,by simp,fun z hz => ?_,?_⟩
    · have hne : l2gGt g M W rc+1+ρ*2^M+h ≠ l2gGt g M W rc := by omega
      obtain ⟨o1,o2⟩ := hout ρ hρ h hh
      exact ⟨by simp only []; rw [hy _ hne]; exact o1,Set.mem_insert_of_mem _ o2⟩
    · have hne : z ≠ l2gGt g M W rc := by omega
      simp only []
      rw [hy z hne, hpres z (hnt z hz), hgw2.2.1 z (by omega), hR.2.1 z (by omega)]
    · exact fun x hx => Set.mem_insert_of_mem _ (hsub3 (hsub hx))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesLay` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the layout facts read by `top`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The cells of the plan that `top` reads. -/
structure L2GLay (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (plan : Plan x hp) (mem : ℕ → ℤ) (live : Set ℤ) (lay : ℕ) where
  stop : ℕ
  fb : ℕ
  hdr : ℕ
  lp : ℕ
  rpp : ℕ
  rc : ℕ
  rp : ℕ
  hstop : mem (lay+10) = stop ∧ ((lay+10 : ℕ) : ℤ) ∈ live
  hfb : mem (stop+12) = fb ∧ ((stop+12 : ℕ) : ℤ) ∈ live
  hhdr : mem (lay+1) = hdr ∧ ((lay+1 : ℕ) : ℤ) ∈ live
  hsites : mem (hdr+3) = ((2*mid x hp : ℕ) : ℤ) ∧ ((hdr+3 : ℕ) : ℤ) ∈ live
  hrc : mem (fb+4) = rc ∧ ((fb+4 : ℕ) : ℤ) ∈ live
  hrp : mem (fb+5) = rp ∧ ((fb+5 : ℕ) : ℤ) ∈ live
  hlp : mem (fb+2) = lp ∧ ((fb+2 : ℕ) : ℤ) ∈ live
  hrpp : mem (fb+3) = rpp ∧ ((fb+3 : ℕ) : ℤ) ∈ live
  hreg : plan.regions = Finset.range rc
  hrcC : rc ≤ ps.pairC
  hmask : ∀ q < rc, mem (rp+3*q) = ((siteMask (plan.sites q) : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ live
  hcL : ∀ q < rc, mem (rp+3*q+1) = ((plan.capL q : ℕ) : ℤ) ∧ ((rp+3*q+1 : ℕ) : ℤ) ∈ live
  hcR : ∀ q < rc, mem (rp+3*q+2) = ((plan.capR q : ℕ) : ℤ) ∧ ((rp+3*q+2 : ℕ) : ℤ) ∈ live
  hSL : ∀ t < plan.shiftsL.length, mem (lp+t) = ((shiftRank (mid x hp) (plan.shiftsL.getD t 0) : ℕ) : ℤ) ∧
    ((lp+t : ℕ) : ℤ) ∈ live
  hSR : ∀ t < plan.shiftsR.length, mem (rpp+t) = ((shiftRank (mid x hp) (plan.shiftsR.getD t 0) : ℕ) : ℤ) ∧
    ((rpp+t : ℕ) : ℤ) ∈ live
  b1 : stop+14 ≤ lay
  b2 : hdr+7 ≤ lay+1
  b3 : fb+6 ≤ stop
  b4 : lp+plan.shiftsL.length ≤ stop
  b5 : rpp+plan.shiftsR.length ≤ stop
  b6 : rp+3*rc ≤ stop

theorem l2gLay_of_laid {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    (h : L2LaidAt ps lim x hp source plan gh mem live gh.lay) :
    Nonempty (L2GLay ps lim x hp plan mem live gh.lay) := by
  obtain ⟨hIn,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,hs1,hs2,hs3,hRag,hZero,hL⟩ := h
  obtain ⟨hIF,⟨lp,rpp,rc,rp,hSeg,hL1,hR1,hreg,hRegs,p1,p2,p3,p4,hSpan⟩,hGood,hfbstop⟩ := hIn
  have hlay : ∀ i < 11, ((gh.lay+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hLayL i (by positivity) (by exact_mod_cast hi); simpa using this
  have hctx : mem (gh.stop+12) = (freeBase x hp gh.fr₀ : ℤ) := by
    have := hCtx 12 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    rw [this]; simp [passContext,slabArgVals,foldedScratchOracleTask]
  have hctxL : ((gh.stop+12 : ℕ) : ℤ) ∈ live := by
    have := hCtxL 12 (by norm_num) (by norm_num); simpa using this
  have hspan : ∀ i, i < gh.stop - freeBase x hp gh.fr₀ → ((freeBase x hp gh.fr₀ + i : ℕ) : ℤ) ∈ live := by
    intro i hi
    have := hSpan i (by positivity) (by exact_mod_cast (by simpa using hi : i < ((gh.stop - freeBase x hp gh.fr₀ : ℕ) : ℤ).toNat))
    simpa using this
  have hb3 : freeBase x hp gh.fr₀ + 6 ≤ gh.stop := by omega
  have hlv : ∀ i, freeBase x hp gh.fr₀ + i < gh.stop → ((freeBase x hp gh.fr₀ + i : ℕ) : ℤ) ∈ live :=
    fun i hi => hspan i (by omega)
  dsimp only [L2BLayout] at hL
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14⟩ := hL
  have hsit : mem (hdr+3) = ((2*mid x hp : ℕ) : ℤ) := by
    have := a6 3 (by simp [oracleLightLowWorkspaceHeader])
    rw [this]; simp [oracleLightLowWorkspaceHeader, LowRunSite]; omega
  have hsitL : ((hdr+3 : ℕ) : ℤ) ∈ live := by
    have := a7 3 (by norm_num) (by norm_num); simpa using this
  have sg : ∀ i, (hi : i < 6) → mem (freeBase x hp gh.fr₀ + i) = (([plan.shiftsL.length,plan.shiftsR.length,lp,rpp,rc,rp] : List ℕ).getD i 0 : ℕ) := by
    intro i hi
    have := hSeg i (by simpa using hi)
    rw [this]; interval_cases i <;> simp
  have hlz : ∀ z, freeBase x hp gh.fr₀ ≤ z → z < gh.stop → ((z : ℕ) : ℤ) ∈ live := fun z h1 h2 => by
    have := hlv (z - freeBase x hp gh.fr₀) (by omega)
    rwa [show freeBase x hp gh.fr₀ + (z - freeBase x hp gh.fr₀) = z by omega] at this
  refine ⟨⟨gh.stop,freeBase x hp gh.fr₀,hdr,lp,rpp,rc,rp,⟨h10,?_⟩,⟨hctx,hctxL⟩,⟨h1,?_⟩,⟨hsit,hsitL⟩,
    ⟨by simpa using sg 4 (by norm_num),hlv 4 (by omega)⟩,⟨by simpa using sg 5 (by norm_num),hlv 5 (by omega)⟩,
    ⟨by simpa using sg 2 (by norm_num),hlv 2 (by omega)⟩,⟨by simpa using sg 3 (by norm_num),hlv 3 (by omega)⟩,
    hreg,?_,?_,?_,?_,?_,?_,hStopLay,a11,hb3,by omega,by omega,by omega⟩⟩
  · simpa using hlay 10 (by norm_num)
  · simpa using hlay 1 (by norm_num)
  · simpa [hreg] using hGood.2.2.2.2.2.1
  · intro q hq
    have := hRegs q (by simpa [hreg] using hq) 0 (by simp)
    exact ⟨by simpa using this,hlz _ (by omega) (by omega)⟩
  · intro q hq
    have := hRegs q (by simpa [hreg] using hq) 1 (by simp)
    exact ⟨by simpa using this,hlz _ (by omega) (by omega)⟩
  · intro q hq
    have := hRegs q (by simpa [hreg] using hq) 2 (by simp)
    exact ⟨by simpa using this,hlz _ (by omega) (by omega)⟩
  · intro t ht
    have := hL1 ⟨t,ht⟩
    exact ⟨by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] using this,hlz _ (by omega) (by omega)⟩
  · intro t ht
    have := hR1 ⟨t,ht⟩
    exact ⟨by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] using this,hlz _ (by omega) (by omega)⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the number-level bit calculus
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

open scoped Matrix BigOperators

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2gBit_eq_testBit (n i : ℕ) : l2gBit n i = if n.testBit i then 1 else 0 := by
  have h : n.testBit i = decide (n / 2^i % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  unfold l2gBit
  have hl := Nat.mod_lt (n / 2^i) (show 0 < 2 by norm_num)
  by_cases hb : n / 2^i % 2 = 1
  · rw [h]; simp [hb]
  · rw [h]; simp [hb]; omega

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem dec_add (a b : ZMod 2) : decide (a+b = 1) = (decide (a = 1) ^^ decide (b = 1)) := by
  revert a b; decide

theorem testBit_shiftRank {n : ℕ} (v : Fin n → ZMod 2) (j : Fin n) :
    (shiftRank n v).testBit j.val = decide (v j = 1) := by
  have h := walshWordIndex_testBit (n := n) (fun j => walshBitEquiv.symm (v j)) j
  unfold shiftRank
  rw [h]
  rfl

theorem l2gBit_shiftRank {n : ℕ} (v : Fin n → ZMod 2) (j : Fin n) :
    l2gBit (shiftRank n v) j.val = (v j).val := by
  rw [l2gBit_eq_testBit, testBit_shiftRank]
  rcases zmod2_cases (v j) with hv | hv <;> (simp [hv]; try rfl)

theorem shiftRank_lt {n : ℕ} (v : Fin n → ZMod 2) : shiftRank n v < 2^n :=
  (walshWordIndex n _).isLt

theorem shiftRank_inj {n : ℕ} {u v : Fin n → ZMod 2} (h : shiftRank n u = shiftRank n v) : u = v := by
  funext j
  have h1 := l2gBit_shiftRank u j
  have h2 := l2gBit_shiftRank v j
  rw [h] at h1
  exact ZMod.val_injective 2 (h1.symm.trans h2)

theorem shiftRank_add {n : ℕ} (u v : Fin n → ZMod 2) :
    shiftRank n (u+v) = shiftRank n u ^^^ shiftRank n v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < n
  · have e1 := testBit_shiftRank (u+v) ⟨i,hi⟩
    have e2 := testBit_shiftRank u ⟨i,hi⟩
    have e3 := testBit_shiftRank v ⟨i,hi⟩
    simp only [Pi.add_apply] at e1
    rw [e1,e2,e3]
    exact dec_add _ _
  · have h1 : shiftRank n (u+v) < 2^i :=
      lt_of_lt_of_le (shiftRank_lt _) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : shiftRank n u < 2^i :=
      lt_of_lt_of_le (shiftRank_lt _) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h3 : shiftRank n v < 2^i :=
      lt_of_lt_of_le (shiftRank_lt _) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2, Nat.testBit_lt_two_pow h3]
    rfl

theorem l2g_digit_sum_lt (f : ℕ → ℕ) (hf : ∀ i, f i < 2) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * 2^i < 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := Nat.mul_le_mul_right (2^n) (show f n ≤ 1 by have := hf n; omega)
    omega

theorem l2g_digits (f : ℕ → ℕ) (hf : ∀ i, f i < 2) (n j : ℕ) (hj : j < n) :
    l2gBit (∑ i ∈ Finset.range n, f i * 2^i) j = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hS := l2g_digit_sum_lt f hf n
    set S := ∑ i ∈ Finset.range n, f i * 2^i with hSdef
    by_cases hjn : j = n
    · subst hjn
      unfold l2gBit
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hS, zero_add]
      exact Nat.mod_eq_of_lt (hf _)
    · have hj' : j < n := by omega
      rw [← ih hj']
      unfold l2gBit
      obtain ⟨t,ht⟩ : ∃ t, n = j+t+1 := ⟨n-j-1,by omega⟩
      have e : f n * 2^n = (f n * 2^(t+1)) * 2^j := by
        rw [ht]; ring
      rw [e, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
      have hc : (f n * 2^(t+1)) % 2 = 0 := by
        rw [pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ _
      omega

theorem l2g_eq_of_bits {a b n : ℕ} (ha : a < 2^n) (hb : b < 2^n) (h : ∀ i < n, l2gBit a i = l2gBit b i) :
    a = b := by
  rw [← Nat.mod_eq_of_lt ha, ← Nat.mod_eq_of_lt hb, ← l2g_sum_bits, ← l2g_sum_bits]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem l2gDot_mod {M k : ℕ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (fg : ℕ → ℕ)
    (hfg : ∀ (i : Fin M) (q : Fin (M+k)), fg (i.val*(M+k)+q.val) = (Γ i q).val) (y : ℕ)
    (yv : Fin (M+k) → ZMod 2) (hy : ∀ q : Fin (M+k), yv q = (l2gBit y q.val : ZMod 2)) (i : Fin M) :
    l2gDot (l2gBit y) fg (M+k) i.val (M+k) % 2 = ((Γ *ᵥ yv) i).val := by
  have e1 : (Γ *ᵥ yv) i = ((∑ q : Fin (M+k), l2gBit y q.val * (Γ i q).val : ℕ) : ZMod 2) := by
    simp only [Matrix.mulVec, dotProduct, hy]
    push_cast
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ZMod.natCast_zmod_val, mul_comm]
  rw [e1, ZMod.val_natCast]
  congr 1
  unfold l2gDot
  rw [← Fin.sum_univ_eq_sum_range (fun q => l2gBit y q * fg (i.val*(M+k)+q)) (M+k)]
  exact Finset.sum_congr rfl fun q _ => by rw [hfg i q]

theorem l2gImgSum_eq {M k : ℕ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (fg : ℕ → ℕ)
    (hfg : ∀ (i : Fin M) (q : Fin (M+k)), fg (i.val*(M+k)+q.val) = (Γ i q).val) (y : ℕ)
    (yv : Fin (M+k) → ZMod 2) (hy : ∀ q : Fin (M+k), yv q = (l2gBit y q.val : ZMod 2)) :
    l2gImgSum (l2gBit y) fg (M+k) M = shiftRank M (Γ *ᵥ yv) := by
  have hlt : ∀ i, (l2gDot (l2gBit y) fg (M+k) i (M+k) % 2) < 2 := fun i => Nat.mod_lt _ (by norm_num)
  unfold l2gImgSum
  refine l2g_eq_of_bits (l2g_digit_sum_lt _ hlt M) (shiftRank_lt _) fun j hj => ?_
  rw [l2g_digits _ hlt M j hj]
  have := l2gBit_shiftRank (Γ *ᵥ yv) ⟨j,hj⟩
  rw [this]
  exact l2gDot_mod Γ fg hfg y yv hy ⟨j,hj⟩

theorem siteMask_eq_wi {N : ℕ} (s : Finset (Fin N)) :
    siteMask s = (walshWordIndex N (fun i => decide (i ∈ s))).val := by
  unfold siteMask walshWordIndex
  simp only [Equiv.trans_apply, finFunctionFinEquiv_apply]
  have : ∀ i : Fin N, (((Equiv.refl (Fin N)).arrowCongr finTwoEquiv.symm (fun i => decide (i ∈ s)) i : Fin 2) : ℕ) *
      2^i.val = if i ∈ s then 2^i.val else 0 := by
    intro i; by_cases h : i ∈ s <;> simp [h, Equiv.arrowCongr, finTwoEquiv]
  rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.sum_filter]
  congr 1; ext; simp

theorem l2gBit_siteMask {N : ℕ} (s : Finset (Fin N)) (q : Fin N) :
    l2gBit (siteMask s) q.val = if q ∈ s then 1 else 0 := by
  rw [siteMask_eq_wi, l2gBit_eq_testBit, walshWordIndex_testBit]
  by_cases h : q ∈ s <;> simp [h]

theorem l2gBit_goodMask {M k : ℕ} (Q : WalshBandBlock M k) (q : Fin (M+k)) :
    l2gBit (selectorPhysicalGoodMask Q) q.val = if q ∈ Q.val then 1 else 0 := by
  have : selectorPhysicalGoodMask Q = siteMask Q.val := by
    rw [siteMask_eq_wi]; rfl
  rw [this, l2gBit_siteMask]

theorem l2gDot_card {W : ℕ} (fy rbf : ℕ → ℕ) (s : Finset (Fin W)) (r : ℕ)
    (hr : ∀ q : Fin W, rbf (r*W+q.val) = if q ∈ s then 1 else 0) (hfy : ∀ q, fy q ≤ 1) :
    l2gDot fy rbf W r W = (s.filter (fun i : Fin W => fy i.val ≠ 0)).card := by
  unfold l2gDot
  rw [← Fin.sum_univ_eq_sum_range (fun q => fy q * rbf (r*W+q)) W, Finset.card_filter]
  have h1 : ∀ i : Fin W, fy i.val * rbf (r*W+i.val) = if i ∈ s then (if fy i.val ≠ 0 then 1 else 0) else 0 := by
    intro i
    rw [hr i]
    have := hfy i.val
    by_cases hi : i ∈ s <;> by_cases hf : fy i.val = 0 <;> simp [hi, hf] <;> omega
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_ite_mem]
  simp

/-- The vector of an address of the retained coordinates. -/
def l2gVec {M k : ℕ} (Q : WalshBandBlock M k) (x : Fin M → ZMod 2) : Fin (M+k) → ZMod 2 :=
  Sum.elim x (0 : Fin k → ZMod 2) ∘ (binaryLocatorIndex M k Q).symm

theorem l2gVec_supp {M k : ℕ} (Q : WalshBandBlock M k) (x : Fin M → ZMod 2) (i : Fin (M+k))
    (h : l2gVec Q x i ≠ 0) : i ∈ Q.val := by
  unfold l2gVec at h
  simp only [Function.comp_apply] at h
  rcases hc : (binaryLocatorIndex M k Q).symm i with j | j
  · have : i = binaryLocatorIndex M k Q (.inl j) := by rw [← hc]; simp
    rw [this]; exact binaryLocatorIndex_left M k Q j
  · rw [hc] at h; simp at h

theorem l2gTab_iff {M k : ℕ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (hgood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (rc : ℕ) (sites : ℕ → Finset (Fin (M+k))) (cap : ℕ → ℕ) (fq fg rbf fcap : ℕ → ℕ)
    (hfq : ∀ q : Fin (M+k), fq q.val = if q ∈ Q.val then 1 else 0)
    (hfg : ∀ (i : Fin M) (q : Fin (M+k)), fg (i.val*(M+k)+q.val) = (Γ i q).val)
    (hrbf : ∀ r < rc, ∀ q : Fin (M+k), rbf (r*(M+k)+q.val) = if q ∈ sites r then 1 else 0)
    (hcap : ∀ r < rc, fcap r = cap r) (addr shift : Fin M → ZMod 2) :
    l2gTabUpTo fq fg rbf fcap (M+k) rc M (2^(M+k)) (shiftRank M (addr+shift)) =
      if walshRegionalTranslationGood Γ Q (Finset.range rc) sites cap addr shift = true then 1 else 0 := by
  classical
  set e := binaryLocatorIndex M k Q with he
  have hcount : ∀ (x : Fin M → ZMod 2) (y : ℕ) (yv : Fin (M+k) → ZMod 2),
      (∀ q : Fin (M+k), yv q = (l2gBit y q.val : ZMod 2)) → ∀ r < rc,
      l2gDot (l2gBit y) rbf (M+k) r (M+k) = ((sites r).filter (fun i => yv i ≠ 0)).card := by
    intro x y yv hy r hr
    rw [l2gDot_card (l2gBit y) rbf (sites r) r (hrbf r hr) (fun q => by have := l2gBit_lt y q; omega)]
    congr 1
    refine Finset.filter_congr fun i _ => ?_
    rw [hy i]
    have := l2gBit_lt y i.val
    generalize l2gBit y i.val = b at this ⊢
    interval_cases b <;> decide
  have key : (∃ y < 2^(M+k), l2gGood fq rbf fcap (M+k) rc y ∧
      l2gImgSum (l2gBit y) fg (M+k) M = shiftRank M (addr+shift)) ↔
      walshRegionalTranslationGood Γ Q (Finset.range rc) sites cap addr shift = true := by
    constructor
    · rintro ⟨y,hy,⟨hsub,hcaps⟩,himg⟩
      set yv : Fin (M+k) → ZMod 2 := fun q => (l2gBit y q.val : ZMod 2) with hyvdef
      have himg' : Γ *ᵥ yv = addr+shift :=
        shiftRank_inj (by rw [← l2gImgSum_eq Γ fg hfg y yv (fun _ => rfl)]; exact himg)
      set x : Fin M → ZMod 2 := fun j => yv (e (.inl j)) with hx
      have hvec : yv = l2gVec Q x := by
        funext i
        unfold l2gVec
        simp only [Function.comp_apply]
        rcases hc : e.symm i with j | j
        · have : i = e (.inl j) := by rw [← hc]; simp
          simp only [Sum.elim_inl, hx]
          rw [this]
        · have hnot : i ∉ Q.val := by
            have : i = e (.inr j) := by rw [← hc]; simp
            rw [this, he]; exact binaryLocatorIndex_right M k Q j
          have h0 := hsub i.val i.2
          rw [hfq i, if_neg hnot] at h0
          have : l2gBit y i.val = 0 := by omega
          simp only [Sum.elim_inr, Pi.zero_apply, hyvdef, this]
          simp
      have hdec : decodeBinaryAddress e Γ 0 (addr+shift) = some x := by
        rw [← himg', hvec]; exact decodeBinaryAddress_correct e Γ hgood 0 x
      unfold walshRegionalTranslationGood
      simp only [← he]
      rw [hdec]
      simp only [Option.map_some, Option.getD_some, decide_eq_true_eq]
      intro r hr
      have hr' : r < rc := Finset.mem_range.mp hr
      have := hcaps r hr'
      rw [hcount x y yv (fun _ => rfl) r hr',hcap r hr'] at this
      rw [hvec] at this
      exact this
    · intro hacc
      obtain ⟨x0,hx0⟩ := (goodRestriction_address_bijective e Γ hgood 0).2 (addr+shift)
      have hdec : decodeBinaryAddress e Γ 0 (addr+shift) = some x0 := by
        rw [← hx0]; exact decodeBinaryAddress_correct e Γ hgood 0 x0
      unfold walshRegionalTranslationGood at hacc
      simp only [← he] at hacc
      rw [hdec] at hacc
      simp only [Option.map_some, Option.getD_some, decide_eq_true_eq] at hacc
      set v := l2gVec Q x0 with hv
      refine ⟨shiftRank (M+k) v,shiftRank_lt _,⟨?_,?_⟩,?_⟩
      · intro t ht
        have hb := l2gBit_shiftRank v ⟨t,ht⟩
        simp only at hb
        rw [hb, hfq ⟨t,ht⟩]
        by_cases hq : (⟨t,ht⟩ : Fin (M+k)) ∈ Q.val
        · rw [if_pos hq]
          have := (v ⟨t,ht⟩).val_lt
          omega
        · rw [if_neg hq]
          have : v ⟨t,ht⟩ = 0 := by
            by_contra hne; exact hq (l2gVec_supp Q x0 _ hne)
          rw [this]; simp
      · intro r hr
        have hyv : ∀ q : Fin (M+k), v q = (l2gBit (shiftRank (M+k) v) q.val : ZMod 2) := fun q => by
          rw [l2gBit_shiftRank, ZMod.natCast_zmod_val]
        rw [hcount x0 _ v hyv r hr, hcap r hr]
        exact hacc r (Finset.mem_range.mpr hr)
      · have hyv : ∀ q : Fin (M+k), v q = (l2gBit (shiftRank (M+k) v) q.val : ZMod 2) := fun q => by
          rw [l2gBit_shiftRank, ZMod.natCast_zmod_val]
        rw [l2gImgSum_eq Γ fg hfg _ v hyv]
        congr 1
  unfold l2gTabUpTo
  by_cases hacc : walshRegionalTranslationGood Γ Q (Finset.range rc) sites cap addr shift = true
  · rw [if_pos hacc, if_pos (key.mpr hacc)]
  · rw [if_neg hacc, if_neg (fun h => hacc (key.mp h))]

theorem l2gGate_eq {M k : ℕ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Q : WalshBandBlock M k)
    (hgood : goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (rc : ℕ) (sites : ℕ → Finset (Fin (M+k))) (cap : ℕ → ℕ) (fq fg rbf fcap : ℕ → ℕ)
    (hfq : ∀ q : Fin (M+k), fq q.val = if q ∈ Q.val then 1 else 0)
    (hfg : ∀ (i : Fin M) (q : Fin (M+k)), fg (i.val*(M+k)+q.val) = (Γ i q).val)
    (hrbf : ∀ r < rc, ∀ q : Fin (M+k), rbf (r*(M+k)+q.val) = if q ∈ sites r then 1 else 0)
    (hcap : ∀ r < rc, fcap r = cap r) (shifts : List (Fin M → ZMod 2)) (ti : ℕ)
    (hti : ti < shifts.length) (h : Fin M → Bool) :
    l2gGateVal (l2gTabUpTo fq fg rbf fcap (M+k) rc M (2^(M+k))) (fun t => shiftRank M (shifts.getD t 0)) ti
        (walshWordIndex M h).val =
      if decide (routeTranslation shifts (fun q shift => walshRegionalTranslationGood Γ Q (Finset.range rc)
        sites cap (walshVectorEquiv M q) shift) ((walshMiddleShift (shifts.getD ti 0)).symm h) = some ti) = true
      then 1 else 0 := by
  classical
  set T := l2gTabUpTo fq fg rbf fcap (M+k) rc M (2^(M+k)) with hT
  set s : ℕ → Fin M → ZMod 2 := fun t => shifts.getD t 0 with hs
  set q := (walshMiddleShift (s ti)).symm h with hq
  have hvq : walshVectorEquiv M q + s ti = walshVectorEquiv M h := by
    rw [walshMiddleShift_address, hq, Equiv.apply_symm_apply]
  have hWI : (walshWordIndex M h).val = shiftRank M (walshVectorEquiv M h) := by
    unfold shiftRank
    congr 3
    funext j
    simp [walshVectorEquiv]
  have hTv : ∀ t, T (shiftRank M (walshVectorEquiv M q + s t)) =
      if walshRegionalTranslationGood Γ Q (Finset.range rc) sites cap (walshVectorEquiv M q) (s t) = true
      then 1 else 0 := fun t => l2gTab_iff Γ Q hgood rc sites cap fq fg rbf fcap hfq hfg hrbf hcap _ _
  have hTle : ∀ a, T a ≤ 1 := fun a => l2gTabUpTo_le _ _ _ _ _ _ _ _ a
  have hxor : ∀ t, shiftRank M (walshVectorEquiv M q + s t) =
      (walshWordIndex M h).val ^^^ shiftRank M (s ti) ^^^ shiftRank M (s t) := by
    intro t
    rw [shiftRank_add, hWI, ← hvq, shiftRank_add, Nat.xor_assoc (shiftRank M (walshVectorEquiv M q)),
      Nat.xor_self, Nat.xor_zero]
  have hget : ∀ j (hj : j < shifts.length), shifts[j] = s j := fun j hj => by
    simp [hs, hj]
  have hiff : ((T (walshWordIndex M h).val = 1 ∧ ∀ t < ti,
      T ((walshWordIndex M h).val ^^^ shiftRank M (s ti) ^^^ shiftRank M (s t)) = 0)) ↔
      routeTranslation shifts (fun q shift => walshRegionalTranslationGood Γ Q (Finset.range rc)
        sites cap (walshVectorEquiv M q) shift) q = some ti := by
    unfold routeTranslation
    rw [List.findIdx?_eq_some_iff_getElem]
    have hti' : T (walshWordIndex M h).val = if walshRegionalTranslationGood Γ Q (Finset.range rc) sites cap
        (walshVectorEquiv M q) (s ti) = true then 1 else 0 := by
      rw [← hTv ti, hvq, hWI]
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨hti,?_,fun j hj hacc => ?_⟩
      · rw [hget ti hti]
        by_contra hn
        rw [if_neg hn] at hti'
        omega
      · rw [hget j (by omega)] at hacc
        have := hTv j
        rw [hxor j, if_pos hacc] at this
        have := h2 j hj
        omega
    · rintro ⟨_,h1,h2⟩
      rw [hget ti hti] at h1
      refine ⟨by rw [hti',if_pos h1],fun t ht => ?_⟩
      have hn := h2 t ht
      rw [hget t (by omega)] at hn
      have := hTv t
      rw [hxor t, if_neg hn] at this
      exact this
  unfold l2gGateVal
  by_cases hc : T (walshWordIndex M h).val = 1 ∧ ∀ t < ti,
      T ((walshWordIndex M h).val ^^^ shiftRank M (s ti) ^^^ shiftRank M (s t)) = 0
  · rw [if_pos hc, if_pos (decide_eq_true_eq.mpr (hiff.mp hc))]
  · rw [if_neg hc, if_neg (fun h' => hc (hiff.mpr (decide_eq_true_eq.mp h')))]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesAux` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: arithmetic facts of the parameters
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2g_ceil (m : ℕ) : ⌈(10107/1000 : ℝ)*((m : ℕ) : ℝ)⌉₊ = (10107*m+999)/1000 := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    have h1 : 1000*((10107*m+999)/1000) + 999 ≥ 10107*m+999 - 0 := by omega
    have h2 : 10107*m ≤ 1000*((10107*m+999)/1000) := by omega
    have : ((10107*m : ℕ) : ℝ) ≤ ((1000*((10107*m+999)/1000) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this
    linarith
  · have h := Nat.le_ceil ((10107/1000 : ℝ)*((m : ℕ) : ℝ))
    have h' : (10107*m : ℝ) ≤ 1000*(⌈(10107/1000 : ℝ)*((m : ℕ) : ℝ)⌉₊ : ℝ) := by linarith
    have h'' : 10107*m ≤ 1000*⌈(10107/1000 : ℝ)*((m : ℕ) : ℝ)⌉₊ := by exact_mod_cast h'
    omega

theorem l2g_pcW_eq (x : OracleInst) (hp : 0 < x.p) :
    mid x hp+outer x hp = (10107*mid x hp+999)/1000 := by
  have h := l2g_ceil (mid x hp)
  have hle : mid x hp ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
    have h1 := Nat.le_ceil ((10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ))
    have h2 : ((mid x hp : ℕ) : ℝ) ≤ (10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((mid x hp : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    exact_mod_cast h2.trans h1
  have : outer x hp = ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ - mid x hp := rfl
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesCore` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the table of `top` is the gate table
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open scoped Matrix BigOperators

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2g_div_mod (W r q : ℕ) (hq : q < W) : (r*W+q)/W = r ∧ (r*W+q)%W = q := by
  have hW0 : 0 < W := by omega
  refine ⟨?_,?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW0, Nat.div_eq_of_lt hq]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

theorem l2g_good (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (Q : WalshBandBlock (mid x hp) (outer x hp)) (hQ : Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) :
    goodRestriction (binaryLocatorIndex (mid x hp) (outer x hp) Q) (pcΓ x hp).1 = true := by
  have h : binaryLocatorGood (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ) Q = true :=
    (Finset.mem_filter.mp hQ).2
  have hGood := (binaryLocatorGood_iff_index (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ)
    Q (binaryLocatorIndex (mid x hp) (outer x hp) Q)
    (binaryLocatorIndex_left _ _ Q) (binaryLocatorIndex_right _ _ Q)).mp h
  exact (Bool.and_eq_true_iff.mp hGood).1

theorem l2gTable_math (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (side : Bool) (ti rc : ℕ) (hreg : plan.regions = Finset.range rc)
    (hti : ti < (if side then plan.shiftsR else plan.shiftsL).length)
    (fsc : ℕ → ℕ) (hfsc : ∀ ρ, fsc ρ = (l2wSorted x hp)[ρ]?.getD 0)
    (fg : ℕ → ℕ) (hfg : ∀ (i : Fin (mid x hp)) (q : Fin (pcW x hp)), fg (i.val*pcW x hp+q.val) = ((pcΓ x hp).1 i q).val)
    (fcap : ℕ → ℕ) (hcap : ∀ r < rc, fcap r = (if side then plan.capR else plan.capL) r)
    (mask : ℕ → ℕ) (hmask : ∀ r, mask r = siteMask (plan.sites r))
    (S : ℕ → ℕ) (hS : ∀ t, S t = shiftRank (mid x hp) ((if side then plan.shiftsR else plan.shiftsL).getD t 0))
    (Q : WalshBandBlock (mid x hp) (outer x hp)) (hQ : Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
    (ρ : ℕ) (hρ : (l2wSorted x hp)[ρ]? = some (selectorPhysicalGoodMask Q)) (h : Fin (mid x hp) → Bool) :
    l2gGateVal (l2gTabUpTo (l2gBit (fsc ρ)) fg (fun t => l2gBit (mask (t/pcW x hp)) (t%pcW x hp)) fcap
      (pcW x hp) rc (mid x hp) (2^pcW x hp)) S ti (l2wbvWI h) =
      if l2wbvGate x hp plan side ti Q h then 1 else 0 := by
  have hSfun : S = fun t => shiftRank (mid x hp) ((if side then plan.shiftsR else plan.shiftsL).getD t 0) :=
    funext hS
  subst hSfun
  have key := l2gGate_eq (M := mid x hp) (k := outer x hp) (pcΓ x hp).1 Q (l2g_good x hp Q hQ) rc plan.sites
    (if side then plan.capR else plan.capL) (l2gBit (fsc ρ)) fg (fun t => l2gBit (mask (t/pcW x hp)) (t%pcW x hp)) fcap
    ?hfq hfg ?hrbf hcap (if side then plan.shiftsR else plan.shiftsL) ti hti h
  · unfold l2wbvGate
    rw [hreg]
    simpa [l2wbvWI] using key
  case hfq =>
    intro q
    have : fsc ρ = selectorPhysicalGoodMask Q := by rw [hfsc, hρ]; rfl
    rw [this]; exact l2gBit_goodMask Q q
  case hrbf =>
    intro r hr q
    obtain ⟨e1,e2⟩ := l2g_div_mod (mid x hp+outer x hp) r q.val q.isLt
    simp only [e1,e2,hmask]
    exact l2gBit_siteMask (plan.sites r) q

/-- The flattened locator matrix. -/
def l2gFg (x : OracleInst) (hp : 0 < x.p) (t : ℕ) : ℕ :=
  if h : t < mid x hp*pcW x hp then
    ((pcΓ x hp).1 ⟨t/pcW x hp,Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)⟩ ⟨t%pcW x hp,Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos (pcW x hp) with h0|h0
      · rw [h0] at h; simp at h
      · exact h0)⟩).val
  else 0

theorem l2gFg_eq (x : OracleInst) (hp : 0 < x.p) (i : Fin (mid x hp)) (q : Fin (pcW x hp)) :
    l2gFg x hp (i.val*pcW x hp+q.val) = ((pcΓ x hp).1 i q).val := by
  have hlt : i.val*pcW x hp+q.val < mid x hp*pcW x hp := by
    have := i.isLt; have := q.isLt; nlinarith
  obtain ⟨e1,e2⟩ := l2g_div_mod (pcW x hp) i.val q.val q.isLt
  unfold l2gFg
  rw [dif_pos hlt]
  congr 2 <;> apply Fin.ext <;> simp [e1,e2]

theorem l2gFg_le (x : OracleInst) (hp : 0 < x.p) (t : ℕ) : l2gFg x hp t ≤ 1 := by
  unfold l2gFg
  split_ifs
  · exact Nat.le_of_lt_succ (ZMod.val_lt _)
  · omega

theorem l2g_sorted_lt (x : OracleInst) (hp : 0 < x.p) (t : ℕ) :
    (l2wSorted x hp)[t]?.getD 0 < 2^pcW x hp := by
  cases h : (l2wSorted x hp)[t]? with
  | none => simp
  | some m =>
    have hm : m ∈ l2wSorted x hp := List.mem_of_getElem? h
    unfold l2wSorted at hm
    rw [Finset.mem_sort] at hm
    obtain ⟨Q,_,rfl⟩ := Finset.mem_map.mp hm
    exact (walshWordIndex (mid x hp+outer x hp) _).isLt

theorem l2g_siteMask_lt (x : OracleInst) (hp : 0 < x.p) (s : Finset (Fin (pcW x hp))) :
    siteMask s < 2^pcW x hp := by
  rw [siteMask_eq_wi]; exact (walshWordIndex _ _).isLt

theorem l2g_shiftRank_lt (M : ℕ) (v : Fin M → ZMod 2) : shiftRank M v < 2^M :=
  (walshWordIndex M _).isLt

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesSpec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: `top` meets the gate-table specification
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open scoped Matrix BigOperators

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2g_span {live : Set ℤ} {a n t : ℕ} (h : oracleLightDenseSpan live (a : ℤ) (n : ℤ)) (ht : t < n) :
    ((a+t : ℕ) : ℤ) ∈ live := by
  simpa using h t (by positivity) (by exact_mod_cast ht)

set_option maxHeartbeats 16000000 in
theorem l2gCore {ps : PlanStage} {lim : Limits} {d : ℕ} {P : Program} {base : ℕ}
    (hI : Installed P base (l2gLib base)) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    {g1 sc top g : ℕ} {w : ℤ} {i j : ℕ}
    (hLaid : L2LaidAt ps lim x hp source plan gh mem live gh.lay) (hg : gh.lay+11 ≤ g)
    (hG1 : L2WGamma1At x hp mem live g1 top) (hSo : L2WSortedAt x hp mem live sc top) (htop : top ≤ g)
    (hi : i < plan.shiftsL.length) (hj : j < plan.shiftsR.length)
    (hd : d+2 < lim.depth) (Sc : ℕ)
    (hSc : l2gGt g (mid x hp) (pcW x hp) ps.pairC+1+pcB x hp*2^mid x hp ≤ g+Sc)
    (hsp : g+Sc ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw : ((2^(pcW x hp+1) : ℕ) : ℤ) ≤ lim.word) (hw4 : (4 : ℤ) ≤ lim.word)
    (hw2 : ((10107*mid x hp+20000 : ℕ) : ℤ) ≤ lim.word) (hrcw : (ps.pairC : ℤ) ≤ lim.word) :
    ∃ rc ≤ ps.pairC, IMeets lim P base d
      [(gh.lay : ℤ),(g1 : ℤ),(sc : ℤ),(pcB x hp : ℤ),w,(i : ℤ),(j : ℤ),(g : ℤ)]
      mem live (l2gTopTime (mid x hp) (pcW x hp) rc (if w = 1 then j else i) (pcB x hp))
      fun ret μ' live' => ∃ gt f : ℕ, ret = (gt : ℤ) ∧ g ≤ gt ∧ gt ≤ f ∧ f ≤ g+Sc ∧ live ⊆ live' ∧
        (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVGateTabAt x hp plan (decide (w = 1)) (if w = 1 then j else i) μ' live' gt f := by
  obtain ⟨L⟩ := l2gLay_of_laid hLaid
  obtain ⟨hP,hOut,hT,hGt,hI4,hO,hS,hX,hB,hPw,hDiv⟩ := l2gLib_get hI
  refine ⟨L.rc,L.hrcC,?_⟩
  have hM := L.b1
  obtain ⟨side,hside⟩ : ∃ s : Bool, s = decide (w = 1) := ⟨_,rfl⟩
  rw [← hside]
  obtain ⟨ti,hti⟩ : ∃ t : ℕ, t = if w = 1 then j else i := ⟨_,rfl⟩
  rw [← hti]
  obtain ⟨S,hSd⟩ : ∃ S : ℕ → ℕ, ∀ t, S t = shiftRank (mid x hp)
    ((if side then plan.shiftsR else plan.shiftsL).getD t 0) := ⟨_,fun _ => rfl⟩
  obtain ⟨fcap,hfcap⟩ : ∃ f : ℕ → ℕ, ∀ q, f q = (if side then plan.capR else plan.capL) q := ⟨_,fun _ => rfl⟩
  obtain ⟨fsc,hfsc⟩ : ∃ f : ℕ → ℕ, ∀ t, f t = (l2wSorted x hp)[t]?.getD 0 := ⟨_,fun _ => rfl⟩
  obtain ⟨mask,hmaskd⟩ : ∃ f : ℕ → ℕ, ∀ q, f q = siteMask (plan.sites q) := ⟨_,fun _ => rfl⟩
  have hti_lt : ti < (if side then plan.shiftsR else plan.shiftsL).length := by
    by_cases hw1 : w = 1
    · have e1 : side = true := by rw [hside]; simp [hw1]
      have e2 : ti = j := by rw [hti]; simp [hw1]
      rw [e1,e2]; simpa using hj
    · have e1 : side = false := by rw [hside]; simp [hw1]
      have e2 : ti = i := by rw [hti]; simp [hw1]
      rw [e1,e2]; simpa using hi
  obtain ⟨sp,co,hsel,hSp,hcapf,hl5,hco⟩ : ∃ sp co : ℕ,
      ((w = 1 ∧ sp = L.rpp ∧ ti = j ∧ co = 2) ∨ (w ≠ 1 ∧ sp = L.lp ∧ ti = i ∧ co = 1)) ∧
      GRd mem live sp (ti+1) (fun t => ((S t : ℕ) : ℤ)) ∧
      (∀ q < L.rc, mem (L.rp+3*q+co) = ((fcap q : ℕ) : ℤ) ∧ ((L.rp+3*q+co : ℕ) : ℤ) ∈ live) ∧
      sp+(ti+1) ≤ L.stop ∧ co ≤ 2 := by
    by_cases hw1 : w = 1
    · have e1 : side = true := by rw [hside]; simp [hw1]
      have e2 : ti = j := by rw [hti]; simp [hw1]
      refine ⟨L.rpp,2,Or.inl ⟨hw1,rfl,e2,rfl⟩,?_,?_,?_,le_rfl.trans (by norm_num)⟩
      · intro t ht
        have := L.hSR t (by omega)
        simp only [e1,if_true,hSd]
        exact this
      · intro q hq
        have := L.hcR q hq
        simp only [e1,if_true,hfcap]
        exact this
      · have := L.b5; omega
    · have e1 : side = false := by rw [hside]; simp [hw1]
      have e2 : ti = i := by rw [hti]; simp [hw1]
      refine ⟨L.lp,1,Or.inr ⟨hw1,rfl,e2,rfl⟩,?_,?_,?_,by norm_num⟩
      · intro t ht
        have := L.hSL t (by omega)
        simp only [e1,Bool.false_eq_true,if_false,hSd]
        exact this
      · intro q hq
        have := L.hcL q hq
        simp only [e1,Bool.false_eq_true,if_false,hfcap]
        exact this
      · have := L.b4; omega
  have hspace : l2gGt g (mid x hp) (pcW x hp) L.rc+1+pcB x hp*2^mid x hp ≤ lim.space := by
    have h1 : L.rc*pcW x hp ≤ ps.pairC*pcW x hp := Nat.mul_le_mul_right _ L.hrcC
    unfold l2gGt at hSc ⊢
    omega
  have hg1 : ∀ t, l2gFg x hp t ≤ 1 := l2gFg_le x hp
  have htop := l2gTop_imeets (lim := lim) (P := P) (d := d) (p := base) hP hOut hB hT hS hO hI4 hGt hX hPw hDiv hd
    (μ := mem) (r := live) (lay := gh.lay) (g1 := g1) (sc := sc) (B := pcB x hp) (g := g) (w := w) (i := i) (j := j)
    (M := mid x hp) (W := pcW x hp) (rc := L.rc) (stop := L.stop) (fb := L.fb) (hdr := L.hdr) (rp := L.rp)
    (lp := L.lp) (rpp := L.rpp) (sp := sp) (ti := ti) (co := co) (mask := mask) (capL := fun _ => 0)
    (capR := fun _ => 0) (fcap := fcap) (SL := fun _ => 0) (SR := fun _ => 0) (S := S) (fsc := fsc)
    (fg := l2gFg x hp) L.hstop L.hfb L.hhdr L.hsites L.hrc L.hrp L.hlp L.hrpp
    (fun q hq => by rw [hmaskd]; exact L.hmask q hq) (fun q => by rw [hmaskd]; exact l2g_siteMask_lt x hp _)
    (fun q hq => by have := hcapf q hq; exact this) hsel hSp (fun t => by rw [hSd]; exact l2g_shiftRank_lt _ _)
    ?hsc ?hsc2 ?hg hg1 (le_trans (by exact_mod_cast L.hrcC) hrcw) (Nat.le_add_right _ _)
    (l2g_pcW_eq x hp) (by omega) (by have := hSo.2.2.1; omega) (by have := hG1.2.1; omega)
    (by have := L.b6; omega) (by omega) (by omega) (by have := L.b2; omega) (by have := L.b3; omega) (by have := L.b6; omega)
    hspace hsw hw hw4 hw2
  case hsc =>
    intro t ht
    have := hSo.2.1 t ht
    refine ⟨by show mem (sc+t) = ((fsc t : ℕ) : ℤ); rw [hfsc]; exact this,?_⟩
    have h2 := hSo.2.2.2
    simpa using h2 t (by positivity) (by exact_mod_cast ht)
  case hsc2 => intro t; rw [hfsc]; exact l2g_sorted_lt x hp t
  case hg =>
    intro t ht
    have hW0 : 0 < pcW x hp := by
      rcases Nat.eq_zero_or_pos (pcW x hp) with h0|h0
      · rw [h0] at ht; simp at ht
      · exact h0
    have hi' : t/pcW x hp < mid x hp := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
    have hq' : t%pcW x hp < pcW x hp := Nat.mod_lt _ hW0
    have e : (t/pcW x hp)*pcW x hp + t%pcW x hp = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t _
    have h1 := hG1.1 ⟨t/pcW x hp,hi'⟩ ⟨t%pcW x hp,hq'⟩
    have h2 := l2gFg_eq x hp ⟨t/pcW x hp,hi'⟩ ⟨t%pcW x hp,hq'⟩
    rw [e] at h2
    refine ⟨?_,?_⟩
    · show mem (g1+t) = ((l2gFg x hp t : ℕ) : ℤ)
      rw [h2]
      have h1' := h1
      simp only [Nat.add_assoc, e] at h1'
      simpa using h1'
    · have h3 := l2g_span (a := g1) (n := mid x hp*pcW x hp) hG1.2.2 ht
      exact h3
  refine htop.mono le_rfl ?_
  rintro ret μ' r' ⟨hret,hgate,hmgt,hgtl,hfr,hsub⟩
  have hf : l2gGt g (mid x hp) (pcW x hp) L.rc+1+pcB x hp*2^mid x hp ≤ g+Sc := by
    have h1 : L.rc*pcW x hp ≤ ps.pairC*pcW x hp := Nat.mul_le_mul_right _ L.hrcC
    unfold l2gGt at hSc ⊢
    omega
  have hg0 : g ≤ l2gGt g (mid x hp) (pcW x hp) L.rc := by have := Nat.two_pow_pos (mid x hp); unfold l2gGt; omega
  have hidx : ∀ n < pcB x hp*2^mid x hp, ∃ ρ < pcB x hp, ∃ h < 2^mid x hp, n = ρ*2^mid x hp+h := by
    intro n hn
    have hpos : 0 < 2^mid x hp := Nat.two_pow_pos _
    refine ⟨n/2^mid x hp,Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hn),n%2^mid x hp,Nat.mod_lt _ hpos,?_⟩
    rw [Nat.mul_comm]; exact (Nat.div_add_mod n _).symm
  refine ⟨l2gGt g (mid x hp) (pcW x hp) L.rc,l2gGt g (mid x hp) (pcW x hp) L.rc+1+pcB x hp*2^mid x hp,hret,hg0,by omega,hf,hsub,hfr,le_rfl,hmgt,?_,?_,?_⟩
  · intro z hz0 hz1
    lift z to ℕ using hz0
    have hz1' : z < 1 + pcB x hp*2^mid x hp := by exact_mod_cast hz1
    rcases z with _ | n
    · simpa using hgtl
    · obtain ⟨ρ,hρ,h,hh,hn⟩ := hidx n (by omega)
      have := (hgate ρ hρ h hh).2
      have e : ((l2gGt g (mid x hp) (pcW x hp) L.rc : ℕ) : ℤ) + ((n+1 : ℕ) : ℤ) =
          ((l2gGt g (mid x hp) (pcW x hp) L.rc+1+ρ*2^mid x hp+h : ℕ) : ℤ) := by
        rw [hn]; push_cast; ring
      rw [e]; exact this
  · intro c hc
    obtain ⟨ρ,hρ,h,hh,hn⟩ := hidx c hc
    have := (hgate ρ hρ h hh).1
    rw [hn, show l2gGt g (mid x hp) (pcW x hp) L.rc+1+(ρ*2^mid x hp+h) = l2gGt g (mid x hp) (pcW x hp) L.rc+1+ρ*2^mid x hp+h by omega, this]
    unfold l2gGateVal
    split_ifs <;> simp
  · intro Q hQ ρ hρ hsorted h
    have hh := (hgate ρ hρ (l2wbvWI h) (walshWordIndex _ h).isLt).1
    rw [show l2gGt g (mid x hp) (pcW x hp) L.rc+1+(ρ*2^mid x hp+l2wbvWI h) = l2gGt g (mid x hp) (pcW x hp) L.rc+1+ρ*2^mid x hp+l2wbvWI h by omega, hh]
    rw [l2gTable_math x hp plan side ti L.rc L.hreg hti_lt fsc hfsc (l2gFg x hp) (l2gFg_eq x hp) fcap
      (fun r _ => hfcap r) mask hmaskd S hSd Q hQ ρ hsorted h]
    split_ifs <;> simp

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawGatesClock` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw gates: the clock of `top`
-/

namespace APSPResearch
namespace Frontier

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2g_sq (W : ℕ) : (W+1)*(W+1) ≤ 4*3^W := by
  induction W with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · norm_num
    · rw [pow_succ]; nlinarith

theorem l2g_tab_le (M W rc c0 : ℕ) (hM : M ≤ W) (hrc : rc ≤ c0) (hm : 2^M ≤ 2^W) :
    l2gTabTime M W rc ≤ 300*(1+c0)*(2^W*((W+1)*(W+1))) := by
  unfold l2gTabTime
  have ha : 1 ≤ 2^W := Nat.one_le_two_pow
  generalize 2^M = m at hm ⊢
  generalize 2^W = a at hm ha ⊢
  obtain ⟨P,hP⟩ : ∃ P, P = (W+1)*(W+1) := ⟨_,rfl⟩
  rw [← hP]
  have hu : W+1 ≤ P := by rw [hP]; nlinarith
  have hP1 : 1 ≤ P := by omega
  have hq : W*(32*W+25) ≤ 57*P := by rw [hP]; nlinarith
  have hrcq : rc*(24*W+27) ≤ c0*(51*P) := Nat.mul_le_mul hrc (by omega)
  have hMq : M*(32*W+25) ≤ 57*P := (Nat.mul_le_mul_right _ hM).trans hq
  have hin : 52*W+74+rc*(24*W+27)+M*(32*W+25)+11 ≤ (52+85+57)*P + c0*(51*P) := by omega
  have h4 : a*(52*W+74+rc*(24*W+27)+M*(32*W+25)+11) ≤ a*((52+85+57)*P + c0*(51*P)) := Nat.mul_le_mul_left _ hin
  have e : a*((52+85+57)*P + c0*(51*P)) = 194*(a*P) + 51*c0*(a*P) := by ring
  have h1 : m*16 ≤ 16*(a*P) := by nlinarith
  have h5 : 30 ≤ 30*(a*P) := by nlinarith
  nlinarith

theorem l2g_gate_le (M W ti : ℕ) (hM : M ≤ W) (hti : ti ≤ 2^M) (h2 : 2^M*2^M ≤ 2^W) :
    l2gGateTime M ti ≤ 300*(2^W*((W+1)*(W+1))) := by
  unfold l2gGateTime
  have ha : 1 ≤ 2^W := Nat.one_le_two_pow
  have hmm : 2^M*ti ≤ 2^W := (Nat.mul_le_mul_left _ hti).trans h2
  generalize 2^M = m at hti h2 hmm ⊢
  generalize 2^W = a at h2 hmm ha ⊢
  have hm : m ≤ a := by
    rcases Nat.eq_zero_or_pos m with rfl|h
    · omega
    · nlinarith
  obtain ⟨P,hP⟩ : ∃ P, P = (W+1)*(W+1) := ⟨_,rfl⟩
  rw [← hP]
  have hu : W+1 ≤ P := by rw [hP]; nlinarith
  have hP1 : 1 ≤ P := by omega
  have e1 : m*(32*M+39+ti*(74*M+59)) = m*(32*M+39) + (m*ti)*(74*M+59) := by ring
  rw [e1]
  have h3 : m*(32*M+39) ≤ a*(71*P) := Nat.mul_le_mul hm (by omega)
  have h4 : (m*ti)*(74*M+59) ≤ a*(133*P) := Nat.mul_le_mul hmm (by omega)
  have h7 : 62*P ≤ 62*(a*P) := by nlinarith
  have e2 : a*(71*P) = 71*(a*P) := by ring
  have e3 : a*(133*P) = 133*(a*P) := by ring
  omega

theorem l2g_clock (M W rc ti B c0 : ℕ) (hM2 : 2*M ≤ W) (hrc : rc ≤ c0) (hti : ti ≤ 2^M) (hB : B ≤ 2^W) :
    l2gTopTime M W rc ti B ≤ 6000*(1+c0)*(12^W*(2*W+1)) := by
  have hMW : M ≤ W := by omega
  have h2 : 2^M*2^M ≤ 2^W := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm : 2^M ≤ 2^W := Nat.pow_le_pow_right (by norm_num) hMW
  have ht := l2g_tab_le M W rc c0 hMW hrc hm
  have hg := l2g_gate_le M W ti hMW hti h2
  have h12 : 12^W = 2^W*2^W*3^W := by
    rw [show (12:ℕ) = 4*3 by norm_num, mul_pow, show (4:ℕ) = 2*2 by norm_num, mul_pow]
  have hsq := l2g_sq W
  unfold l2gTopTime l2gOuterTime
  rw [h12]
  have ha : 1 ≤ 2^W := Nat.one_le_two_pow
  generalize 2^W = a at *
  generalize 3^W = t3 at *
  obtain ⟨P,hP⟩ : ∃ P, P = (W+1)*(W+1) := ⟨_,rfl⟩
  rw [← hP] at ht hg hsq
  have hu : W+1 ≤ P := by rw [hP]; nlinarith
  have hP1 : 1 ≤ P := by omega
  have haP : P ≤ a*P := by nlinarith
  have hin : l2gTabTime M W rc + l2gGateTime M ti + 32*W+68 ≤ 700*(1+c0)*(a*P) := by nlinarith
  have hB2 : B*(l2gTabTime M W rc + l2gGateTime M ti + 32*W+68) ≤ a*(700*(1+c0)*(a*P)) :=
    Nat.mul_le_mul hB hin
  have hrcq : rc*(32*W+60) ≤ c0*(92*P) := Nat.mul_le_mul hrc (by omega)
  have haa : 1 ≤ a*a := by nlinarith
  have hrest : 600+14*M+14*W+23*W+rc*(32*W+60)+6 ≤ 700*(1+c0)*(a*a*P) := by nlinarith
  have hfin : a*(700*(1+c0)*(a*P)) = 700*(1+c0)*(a*a*P) := by ring
  have hPt : a*a*P ≤ 4*(a*a*t3) := by nlinarith
  have hw : 1 ≤ 2*W+1 := by omega
  have h12le : a*a*t3 ≤ a*a*t3*(2*W+1) := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `OracleLightHighZetaRangeInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- The actual lower-bound call on the canonical mask offsets returns a
cut in the range needed for the following initialized offset read. -/
theorem oracleLightHighZetaCanonicalCut {lim : Limits} {P : Program}
    {d t lookup pStep levels blocks offsets powers : ℕ} {μ : ℕ → ℤ} {b : State}
    (size : Fin blocks → ℕ) (rank : Fin (∑ j,size j))
    (hl : P[lookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hDepth : d < lim.depth)
    (hOffsets : offsets+(blocks+1) ≤ lim.space)
    (hPowers : powers+levels ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word)
    (hBits : blocks+1 < 2^levels) (hFit : ((blocks+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hLevels : (levels : ℤ) ≤ lim.word)
    (hSize : ((∑ j,size j : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hCells : ∀ i : Fin (blocks+1), μ (offsets+i.val) = ((alignedBlockOffsets size).get i : ℤ))
    (h : Exec lim P d (selectorMaskLookupBody pStep)
      ⟨frame [levels,blocks+1,offsets,(rank.val : ℤ)+1,powers],μ⟩ b t) :
    1 ≤ b.loc 0 ∧ b.loc 0 ≤ (blocks : ℤ)+1 := by
  let table := alignedBlockOffsets size
  let key := alignedBlockDecode table rfl rank
  let code := key.1
  let start := table.get code.castSucc
  have hInterval : start ≤ rank.val ∧ rank.val < table.get code.succ := by
    unfold start code key alignedBlockDecode
    dsimp only
    exact (alignedFindBlock ..).property
  have hMono : Monotone table.get := Fin.monotone_iff_le_succ.mpr (by
    intro i
    change (alignedBlockOffsets size).get i.castSucc ≤ (alignedBlockOffsets size).get i.succ
    rw [alignedBlockOffsets_succ]
    omega)
  have hCode := code.isLt
  have hRank := rank.isLt
  have hTarget : |(rank.val : ℤ)+1| ≤ lim.word := by
    rw [abs_of_nonneg (by positivity)]
    omega
  have hSearch (j : ℕ) (hj : j < blocks+1) :
      |μ (offsets+j)| ≤ lim.word ∧
        (μ (offsets+j) < (rank.val : ℤ)+1 ↔ j < code.val+1) := by
    let i : Fin (blocks+1) := ⟨j,hj⟩
    have hGet := hCells i
    change μ (offsets+j) = (table.get i : ℤ) at hGet
    rw [hGet]
    constructor
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact (Nat.cast_le.mpr (alignedBlockOffsets_le_total size i)).trans hSize
    · constructor
      · intro ht
        by_contra hn
        have hNext : code.succ ≤ i := by
          change code.val+1 ≤ j
          omega
        have hHi := hMono hNext
        omega
      · intro ht
        have hi : i ≤ code.castSucc := by
          change j ≤ code.val
          omega
        have hLo := hMono hi
        change table.get i ≤ start at hLo
        omega
  have hRun := selectorMaskLookup_meets (d := d) hl hs (by omega : code.val+1 ≤ blocks+1)
    hBits hLevels hFit hOffsets hPowers hPow hSearch hTarget hSpace hOne hDepth
  exact oracleLightHighZetaCut_of_meets hl (by omega)
    (hRun.mono le_rfl (fun _ _ hr => hr.1)) h

/-- The active offset read addresses use the actual canonical child
mask ranks produced from the decoded parent tape. -/
theorem oracleLightHighZetaCanonicalChildCodes {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program}
    {d t entry pChild pKey pCompact pPair pPack src mask digits keys : ℕ} {μ : ℕ → ℤ} {b : State}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (parent : {base // AlignedBaseWithinCaps sites cap base}) (coord : Fin n)
    (he : P[entry]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d+3 < lim.depth) (hSrc : src+n ≤ lim.space) (hMask : mask+n ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word) (hDigits : digits+n+1 ≤ lim.space)
    (hSep : Apart mask n digits (n+1)) (hMaskSrc : Apart mask n src n)
    (hDigitsSrc : Apart digits (n+1) src n) (hKeysSrc : Apart keys 8 src n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hRaw : ∀ i : Fin n, μ (src+i.val) = selectorHighAnchorLetterCode (parent.val i))
    (h : Exec lim P d (selectorHighZetaChildKeysBody pChild)
      ⟨frame [n,src,mask,digits,keys,coord.val],μ⟩ b t) :
    ∀ i : ℤ, 0 ≤ i → i < 4 →
      0 ≤ b.mem ((keys : ℤ)+2*i).toNat ∧
        b.mem ((keys : ℤ)+2*i).toNat < 2^Fintype.card (Fin n) := by
  let code (label : Fin 4) := (alignedCappedBaseOffsetKey sites cap
    ⟨Function.update parent.val coord (some (highZetaLabel label)),
      alignedBaseWithinCaps_update sites cap _ parent.property coord (highZetaLabel label)⟩).1
  have hSpec := selectorHighZetaChildKeys_meets sites cap parent coord he hChild hKey hCompact hPair hPack
    hDepth hSrc hMask hKeys hSpace hSmall hMaskCap hLabelCap hDigits hSep hMaskSrc hDigitsSrc
    hKeysSrc hKeysMask hKeysDigits hRaw
  exact oracleLightHighZetaChildCodes_of_meets code he
    (hSpec.mono le_rfl (fun _ _ hr j => (hr.2.1 j).1)) h

end APSPResearch

end

/-! ### merged from `OracleLightHighCappedRankedLinksInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem highZetaReadyAddrNe {base len i slot : ℕ} (h : Outside base len slot)
    (hi : i < len) : base+i ≠ slot := by
  unfold Outside at h
  omega

set_option maxHeartbeats 1000000 in
open Classical in
/-- Actual dense-row execution with canonical numeric premises. The
only incoming ready cells are the offset and power/place tables. -/
theorem oracleLightHighCappedRankedLinks_initialized {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d t pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src zeroCell dst V : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n) (row : Fin (∑ code, alignedMaskBlockSize sites cap code))
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+5 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst 5 keys 8)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hTotal : (∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let blocks : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let key := alignedCappedBaseOffsetKey sites cap (ranking.symm row)
    let args : List ℤ := [n,row.val,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,
      maskTape,labelTape,decoded,mask,digits,keys,coord.val,src,zeroCell,dst]
    key.1.val ≤ V → key.2.val ≤ V → key.1.val < 2^bits → key.2.val < 2^bits →
    oracleLightDenseSpan ready (offsets : ℤ) ((blocks+1 : ℕ) : ℤ) →
    oracleLightDenseSpan ready (powers : ℤ) levels → oracleLightDenseSpan ready (powers : ℤ) bits →
    oracleLightDenseSpan ready (p2 : ℤ) n → oracleLightDenseSpan ready (p4 : ℤ) n →
    Exec lim P d (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow)
      ⟨frame args,μ⟩ out t ready final ∧ oracleLightDenseSpan final (dst : ℤ) 5 := by
  intro blocks ranking key args hC hL hCB hLB hOffsetReady hSearchReady hPowReady h2Ready h4Ready h
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hFr : fr ≤ lim.space := (Nat.le_add_right fr _).trans hFree
  have hCoord := coord.isLt
  have hKeyEq : key = alignedBlockDecode (alignedBlockOffsets _) rfl row :=
    selectorHighZetaRankedParentKey sites cap row
  let edited := Function.update μ slot (key.1.val : ℤ)
  have hSourceCut : ((∑ code, alignedMaskBlockSize sites cap code : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr hTotal).trans hSpace
  have hLocate := selectorHighZetaBlockLocate_meets (d := d+1)
    (alignedMaskBlockSize sites cap) row hl hLookup hs (by omega) (by omega)
    hPowers hSlot hSpace (by omega) hBinary hFit hLevels hSourceCut hPowSearch hOffsets
  have hPow' : Seg edited powers (powList 2 bits) := hPow.congr (by
    intro i hi
    rw [length_powList] at hi
    exact Function.update_of_ne (highZetaReadyAddrNe hSlotPow hi) (key.1.val : ℤ) μ)
  have hData2' (i) (hi : i < n) : edited (p2+i) = ((2^i : ℕ) : ℤ) :=
    (Function.update_of_ne (highZetaReadyAddrNe hSlotP2 hi) (key.1.val : ℤ) μ).trans (hData2 i hi)
  have hData4' (i) (hi : i < n) : edited (p4+i) = ((4^i : ℕ) : ℤ) :=
    (Function.update_of_ne (highZetaReadyAddrNe hSlotP4 hi) (key.1.val : ℤ) μ).trans (hData4 i hi)
  have hDecodeSpec := selectorHighZetaDecodeKey_meets (d := d+1) sites cap (ranking.symm row) hd
    hDecode hDigit hDiv hm hq hMerge (by omega) hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word
    hPlace4Word hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit
    hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask
    hDecodedMask hDecodedLabels hData2' hData4' hC hL hCB hLB
  obtain ⟨final,hTrack,hSpan⟩ := oracleLightHighZetaRankedLinks_initialized hl hLookup hs
    hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren hChild hCompact hPair hKey hPack hLinks hRankLookup h
    (by simpa [frame,args,Nat.cast_add] using hOffsetReady)
    (by simpa [frame,args] using hSearchReady)
    (by
      intro i hi hj
      change i < (levels : ℤ) at hj
      change 0 < μ ((powers : ℤ)+i).toNat
      have hEq : ((powers : ℤ)+i).toNat = powers+i.toNat := by omega
      rw [hEq,hPowSearch _ (by omega)]
      positivity)
    (by simpa [frame,args] using hPowReady)
    (by simpa [frame,args] using h2Ready)
    (by simpa [frame,args] using h4Ready)
    (by simp [frame,args,hCoord])
    (by
      intro i j hi hI hj hJ
      change ((keys : ℤ)+2*i).toNat ≠ ((dst : ℤ)+j).toNat
      intro hEq
      unfold Apart at hDstKeys
      omega)
    (by
      intro state cost hRun
      exact oracleLightHighZetaCanonicalCut (d := d+2) (alignedMaskBlockSize sites cap) row hLookup hs
        (by omega) (by omega) hPowers hSpace (by omega) hBinary hFit hLevels
        hSourceCut hPowSearch hOffsets (by simpa [frame,args,Nat.cast_add] using hRun))
    (by
      intro located locateTime hLocated decodedState decodeTime hDecodedRun observed observedTime hObserved
      obtain ⟨program,hh,reference,spent,hRef,hTime,hResult⟩ := hLocate
      rw [hl,Option.some.injEq] at hh
      subst program
      have hEq := (oracleNativeExec_unique hRef (by simpa [frame,args,blocks,Nat.cast_pow] using hLocated)).1
      subst located
      rw [← hKeyEq] at hResult
      obtain ⟨hPos,hMaskOut,hKeep⟩ := hResult
      have hMem : reference.mem = edited := by
        funext x
        by_cases he : x = slot
        · subst x
          rw [hMaskOut]; exact (Function.update_self slot _ μ).symm
        · exact (hKeep x he).trans (Function.update_of_ne he _ μ).symm
      obtain ⟨program,hh',reference',spent',hRef',hTime',hResult'⟩ := hDecodeSpec
      rw [hd,Option.some.injEq] at hh'
      subst program
      have hEq' := (oracleNativeExec_unique hRef'
        (by simpa [frame,args,hPos,hMaskOut,hMem] using hDecodedRun)).1
      subst decodedState
      intro i hi hj
      exact oracleLightHighZetaCanonicalChildCodes (d := d+2) sites cap (ranking.symm row) coord
        hChildren hChild hKey hCompact hPair hPack (by omega) (by omega) hMask hKeys hSpace hSmall
        hMaskCap hLabelCap hDigits hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits
        hResult'.2.1 (by simpa [frame,args] using hObserved) i hi hj)
  exact ⟨final,hTrack,by simpa [frame,args] using hSpan⟩

end APSPResearch

end

/-! ### merged from `OracleLightHighCappedRankedSweepInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem highCappedSubApart {a width offset width' b len : ℕ}
    (h : Apart a width b len) (ha : offset+width' ≤ width) :
    Apart (a+offset) width' b len := by
  unfold Apart at *
  omega

private theorem highCappedOffsetOutside {a width b len i : ℕ}
    (h : Apart a width b len) (hi : i < len) : Outside a width (b+i) := by
  unfold Apart Outside at *
  omega

set_option maxHeartbeats 1200000 in
open Classical in
/-- Track the actual all-row worker from initialized static tables.
The row decoder and child key scratch may start uninitialized. -/
theorem oracleLightHighCappedRankedSweep_initialized {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d t pRow pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src zeroCell dst V : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n)
    (hRow : P[pRow]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+6 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : dst+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr)
    (hZero : zeroCell < lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8) (hDstRaw : Apart dst (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart dst (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let blocks : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let args := selectorHighZetaRankedSweepArgs n count levels blocks offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys coord.val src zeroCell dst
    let scratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    (∀ x, scratch x → Outside offsets (blocks+1) x ∨ fr ≤ x) →
    Apart dst (5*count) powers bits → Apart dst (5*count) p2 n → Apart dst (5*count) p4 n →
    Apart dst (5*count) offsets (blocks+1) →
    (∀ x, x < fr → (¬ Outside powers bits x ∨ ¬ Outside p2 n x ∨ ¬ Outside p4 n x) → ¬ scratch x) →
    (∀ x, x < fr → ¬ Outside powers levels x → ¬ scratch x) →
    powers+levels ≤ fr → Apart dst (5*count) powers levels →
    (∀ j : Fin count, let key := alignedCappedBaseOffsetKey sites cap (ranking.symm j)
      key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits) →
    oracleLightDenseSpan ready (offsets : ℤ) ((blocks+1 : ℕ) : ℤ) →
    oracleLightDenseSpan ready (powers : ℤ) levels → oracleLightDenseSpan ready (powers : ℤ) bits →
    oracleLightDenseSpan ready (p2 : ℤ) n → oracleLightDenseSpan ready (p4 : ℤ) n →
    Exec lim P d (selectorHighZetaRankedSweepBody pRow) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaRankedSweepBody pRow)
      ⟨frame args,μ⟩ out t ready final ∧ oracleLightDenseSpan final (dst : ℤ) (5*count) ∧
      ∀ x, Outside dst (5*count) x → ¬ scratch x → out.mem x = μ x := by
  intro count blocks ranking args scratch hScratchOff hDstPow hDstP2 hDstP4 hDstOffsets hScratchPow
    hScratchSearch hSearchFit hDstSearch hKeyFit hOffsetReady hSearchReady hPowReady h2Ready h4Ready h
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hFr : fr ≤ lim.space := (Nat.le_add_right fr _).trans hFree
  change offsets+(blocks+1) ≤ fr at hOff
  change dst+5*count ≤ fr at hDst
  let stable (mem : ℕ → ℤ) := ∀ x, Outside dst (5*count) x → ¬ scratch x → mem x = μ x
  obtain ⟨final,hTracked,hSpan,hStable⟩ := oracleLightHighZetaRankedSweep_initialized stable hRow h
    (by intro x hx hs; rfl) (by
      intro before after fuel live hStable hLive hNonneg hBound hLoc hRun
      have hI : before.loc 21 < count := by
        simpa [args,frame,selectorHighZetaRankedSweepArgs] using hBound
      let k := (before.loc 21).toNat
      have hk : k < count := by dsimp [k]; omega
      let row : Fin count := ⟨k,hk⟩
      let links := dst+5*k
      have hMul : 5*k+5 ≤ 5*count := by omega
      have hLinkAddr : links+5 ≤ lim.space := by dsimp [links]; omega
      have hKD : Apart links 5 keys 8 := highCappedSubApart hDstKeys hMul
      have hRD : Apart links 5 decoded n := highCappedSubApart hDstRaw hMul
      have hOD : Apart links 5 offsets blocks := highCappedSubApart hDstOff hMul
      have hRead (a len i : ℕ) (hApart : Apart dst (5*count) a len)
          (hi : i < len) (hClean : ¬ scratch (a+i)) : before.mem (a+i) = μ (a+i) :=
        hStable _ (highCappedOffsetOutside hApart hi) hClean
      have hSearch (i : ℕ) (hi : i < levels) : before.mem (powers+i) = ((2^i : ℕ) : ℤ) :=
        (hRead powers levels i hDstSearch hi (hScratchSearch _ (by omega)
          (by unfold Outside; omega))).trans (hPowSearch i hi)
      have hOffsets' (i : Fin (blocks+1)) :
          before.mem (offsets+i.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get i : ℤ) := by
        have hi := i.isLt
        have hClean : ¬ scratch (offsets+i.val) := by
          intro hS
          rcases hScratchOff _ hS with hOutside | hAbove
          · unfold Outside at hOutside
            omega
          · omega
        exact (hRead offsets (blocks+1) i.val hDstOffsets hi hClean).trans (hOffsets i)
      have hPow' : Seg before.mem powers (powList 2 bits) := hPow.congr (by
        intro i hi
        rw [length_powList] at hi
        exact hRead powers bits i hDstPow hi (hScratchPow _ (by omega)
          (Or.inl (by unfold Outside; omega))))
      have hData2' (i : ℕ) (hi : i < n) : before.mem (p2+i) = ((2^i : ℕ) : ℤ) :=
        (hRead p2 n i hDstP2 hi (hScratchPow _ (by omega)
          (Or.inr (Or.inl (by unfold Outside; omega))))).trans (hData2 i hi)
      have hData4' (i : ℕ) (hi : i < n) : before.mem (p4+i) = ((4^i : ℕ) : ℤ) :=
        (hRead p4 n i hDstP4 hi (hScratchPow _ (by omega)
          (Or.inr (Or.inr (by unfold Outside; omega))))).trans (hData4 i hi)
      obtain ⟨hC,hL,hCB,hLB⟩ := hKeyFit row
      have hExec : Exec lim P (d+1) (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow)
          ⟨frame [n,row.val,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,maskTape,labelTape,decoded,
            mask,digits,keys,coord.val,src,zeroCell,links],before.mem⟩ after fuel := by
        have hFrozen (i : ℕ) (h21 : i ≠ 21) (h22 : i ≠ 22) : before.loc i = (frame args) i :=
          hLoc i h21 h22
        have hkZ : (k : ℤ) = before.loc 21 := Int.toNat_of_nonneg hNonneg
        simp [frame,args,selectorHighZetaRankedSweepArgs,Expr.val,Op.eval,links,row,hFrozen,
          Nat.cast_add,Nat.cast_mul,hkZ,blocks] at hRun ⊢
        exact hRun
      obtain ⟨rowReady,hRowTrack,hSpanRow⟩ := oracleLightHighCappedRankedLinks_initialized sites cap
        coord row hl hLookup hs hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren hChild
        hKey hCompact hPair hPack hLinks hRankLookup (by omega) hSlot hPowers hLevels hBinary hFit
        hSearch hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word hRadixWord hPow'
        hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers hLabelsPowers
        hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels hData2' hData4'
        hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw
        hKeysRaw hKeysMask hKeysDigits hKD hOff (by omega) hOffsets' hC hL hCB hLB
        (fun i hi hj => hLive (hOffsetReady i hi hj))
        (fun i hi hj => hLive (hSearchReady i hi hj)) (fun i hi hj => hLive (hPowReady i hi hj))
        (fun i hi hj => hLive (h2Ready i hi hj)) (fun i hi hj => hLive (h4Ready i hi hj)) hExec
      have hSpec := selectorHighCappedRankedLinks_meets (d := d+1) sites cap coord row hRow hl hLookup hs
        hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren hChild hKey hCompact hPair hPack
        hLinks hRankLookup (by omega) hSlot hPowers hLevels hBinary hFit hSearch hPlaces2 hPlaces4
        hRadix2 hRadix4 hPlace2Word hPlace4Word hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit
        hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4
        hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels hData2' hData4' hSlotPow hSlotP2
        hSlotP4 hMask hDigits hKeys hLinkAddr hZero hSmall hMaskCap hLabelCap hSep hMaskRaw
        hDigitsRaw hKeysRaw hKeysMask hKeysDigits hKD hRD hOff hOD hMaskOff hDigitsOff hKeysOff
        hRawOff hMaskTapeOff hLabelTapeOff hSlotOff hSrc hOffsets' hC hL hCB hLB
      obtain ⟨code,hCode,ref,spent,hRef,hTime,hPost⟩ := hSpec
      rw [hRow,Option.some.injEq] at hCode
      subst code
      obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hExec hRef
      have hFrozen (i : ℕ) (h21 : i ≠ 21) (h22 : i ≠ 22) : before.loc i = (frame args) i :=
        hLoc i h21 h22
      have hkZ : (k : ℤ) = before.loc 21 := Int.toNat_of_nonneg hNonneg
      refine ⟨rowReady,?_,?_,?_⟩
      · simpa [frame,args,selectorHighZetaRankedSweepArgs,Expr.val,Op.eval,links,row,hFrozen,
          Nat.cast_add,Nat.cast_mul,hkZ,blocks] using hRowTrack
      · simpa [frame,args,selectorHighZetaRankedSweepArgs,links,Nat.cast_add,Nat.cast_mul,hkZ] using hSpanRow
      · intro x hO hS
        have hx : x < fr := not_le.mp (fun h => hS (Or.inl h))
        have hsl : x ≠ slot := fun h => hS (Or.inr (Or.inl h))
        have hmt : Outside maskTape n x := Classical.byContradiction (fun h => hS (Or.inr (Or.inr (Or.inl h))))
        have hlt : Outside labelTape n x := Classical.byContradiction
          (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        have hD : Outside decoded n x := Classical.byContradiction
          (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        have hM : Outside mask n x := Classical.byContradiction
          (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        have hL : Outside digits (n+1) x := Classical.byContradiction
          (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
        have hK : Outside keys 8 x := Classical.byContradiction
          (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
        have hO' : Outside links 5 x := by unfold Outside at *; dsimp [links]; omega
        exact (hPost.2.2 x hx hsl hmt hlt hD hM hL hK hO').trans (hStable x hO hS))
  exact ⟨final,hTracked,by simpa [frame,args,selectorHighZetaRankedSweepArgs] using hSpan,hStable⟩

end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK4Store` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' `bank` fill, F4 `store`: the part
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k4_store_spec : ∀ (A : H2Q3KAddr) (P : Program) (base : ℕ),
    (∀ i : Fin 1, (fun (A : H2Q3KAddr) (_ : Fin 1) => A.store) A i = base + (![0] : Fin 1 → ℕ) i) →
    Installed P base [selectorHighZetaColumnStoreBody] → True →
    H2Q3KStoreSpec 35 A P := by
  intro A P base hown hinst _ lim d count src dst jobs col μ ready hS hcol hj hsrc hdst hap hw hlive
  have hA : A.store = base := by simpa using hown 0
  have hP : P[A.store]? = some selectorHighZetaColumnStoreBody := by
    rw [hA]; simpa using hinst 0 (by simp)
  have hSp := hS.1
  have hOne : 1 ≤ lim.word := by have := hS.2; omega
  have hOne' : (0 : ℤ) ≤ lim.word := by omega
  by_cases h0 : count = 0
  · subst h0
    refine IMeets.of_body hP ?_
    unfold selectorHighZetaColumnStoreBody
    refine IEnds.seq 6 (IEnds.for (lim := lim) (P := P) (d := d) (i := 4) (hi := v 0)
      (body := Stmt.store (v 2 +' (v 4 *' v 3)) (M (v 1 +' v 4)))
      (σ := ⟨frame [((0 : ℕ) : ℤ),(src : ℤ),((dst+col : ℕ) : ℤ),(jobs : ℤ)], μ⟩) (r := ready)
      (Q := fun σ' r' => σ'.mem = μ ∧ r' = ready ∧ σ'.loc 0 = 0)
      (fun j σ r => σ.mem = μ ∧ r = ready ∧ σ.loc 0 = 0) 0 0 ⟨rfl, rfl, by simp [frame]⟩
      (by intro j σ r hj; omega) (fun σ r _ h => h)
      (by
        rintro j σ r hj hc ⟨h1, h2, h3⟩
        have : j = 0 := by omega
        subst this
        refine ⟨trivial, ?_, trivial⟩
        simp [Expr.val, h3]) (by simpa using hOne') (by simp [Expr.cost])) ?_ (by omega)
    rintro σ r ⟨h1, h2, -⟩
    refine IEnds.set (by simpa using hOne') trivial (by simp) ?_
    subst h2
    refine ⟨le_rfl, by simp, ?_, fun z _ => ?_⟩
    · simp
    · simp [h1]
  have hM := selectorHighZetaColumnStore_meets (d := d) (col := col) hP hSp hOne hcol hj hsrc hdst
    (by have := Nat.le_mul_of_pos_left jobs (Nat.pos_of_ne_zero h0); omega) hap hw
  have h := IMeets.of_meets (r := ready) (Rl := fun _ r' => ready ⊆ r' ∧
      ∀ i : Fin count, ((dst+i.val*jobs+col : ℕ) : ℤ) ∈ r') hM (by
    intro body out t hb he
    rw [hP, Option.some.injEq] at hb
    subst hb
    obtain ⟨final, hI, hc⟩ := selectorHighZetaColumnStore_initialized he hlive
    exact ⟨final, hI, hI.keeps, hc⟩)
  refine h.mono ?_ ?_
  · unfold selectorHighZetaColumnStoreTime; omega
  · rintro _ μ' r' ⟨⟨_, h1, h2⟩, h3, h4⟩
    exact ⟨h3, h1, fun i hi => h4 ⟨i, hi⟩, h2⟩

def h2q3k4Part : H2Q3KPart 1 (fun A _ => A.store) (fun _ _ => True) (H2Q3KStoreSpec 35) where
  lib _ := [selectorHighZetaColumnStoreBody]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := h2q3k4_store_spec

/-- (F4, S) -/
theorem h2Q3K_k4_store_done : type_of% @h2Q3K_k4_store := ⟨35, ⟨h2q3k4Part⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3K_k4_store_done

end

-- ported by pkg/scripts/port.py

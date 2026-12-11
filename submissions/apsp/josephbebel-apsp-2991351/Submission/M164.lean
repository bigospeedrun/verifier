import Submission.M131
import Submission.M136
import Submission.M145
import Submission.M158
import Submission.M4
import Submission.M92
import Submission.M96
import Submission.M98

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY3Defs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y3: the layout, the slot predicates and the frame lemmas of the driver
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {F₀ L₀ : ℕ}

/-- The layout: header at `fr₀`, the literal tables, `polTab`, `entTab`, the scratch, the record. -/
def h2q3opx3Lt (o : H2Q3OPObj C x hp) : ℕ := o.fr₀+3
def h2q3opx3Pol (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) : ℕ :=
  h2q3opx3Lt o+(h2Q3OPLits R).length
def h2q3opx3Ent (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) : ℕ :=
  h2q3opx3Pol R o+o.T*o.NC*o.F*2
def h2q3opx3Ws (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) : ℕ :=
  h2q3opx3Ent R o+o.T*o.NC
def h2q3opx3Rec (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) : ℕ :=
  h2q3opx3Ws R o+(o.F*(o.L+1)+4)

theorem h2q3opx3_rec_le (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) :
    h2q3opx3Rec R o+6 ≤ o.fr₀+h2Q3OPCells R o := by
  unfold h2q3opx3Rec h2q3opx3Ws h2q3opx3Ent h2q3opx3Pol h2q3opx3Lt h2Q3OPCells
  have : o.T*o.NC*(2*o.F+1) = o.T*o.NC*o.F*2+o.T*o.NC := by ring
  omega

/-- What one `(τ, code)` call leaves. -/
def H2Q3OPSlot (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (polTab entTab : ℕ) (τ : Fin o.T) (code : ℕ) : Prop :=
  oracleLightDenseSpan live (polTab+(τ.val*o.NC+code)*o.F*2) (o.F*2) ∧
  oracleLightDenseSpan live (entTab+τ.val*o.NC+code) 1 ∧
  mem (entTab+τ.val*o.NC+code) = (o.ent R τ (h2Q3ClsOf (o.G.fam τ) code) : ℤ) ∧
  ∀ f : Fin o.F, Seg mem (polTab+((τ.val*o.NC+code)*o.F+f.val)*2)
    [((o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f).1.val : ℤ),
      ((o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f).2.val : ℤ)]

/-- The slots below the linear index `k` are done. -/
def H2Q3OPDone (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (polTab entTab k : ℕ) : Prop :=
  ∀ (τ : Fin o.T) (code : ℕ), code < o.NC → τ.val*o.NC+code < k →
    H2Q3OPSlot R o mem live polTab entTab τ code

theorem h2q3opx3_done_zero (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (polTab entTab : ℕ) : H2Q3OPDone R o mem live polTab entTab 0 :=
  fun τ code _ h => absurd h (by omega)

theorem h2q3opx3_idx_unique {a b c d N : ℕ} (h : a*N+b = c*N+d) (hb : b < N) (hd : d < N) :
    a = c ∧ b = d := by
  have h1 : (a*N+b)/N = a := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb]; simp
  have h2 : (c*N+d)/N = c := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd]; simp
  have : a = c := by rw [← h1, ← h2, h]
  subst this
  exact ⟨rfl, by omega⟩

theorem h2q3opx3_rec_frame {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} (o : H2Q3OPObj C x hp)
    (h : o.Rec Q ps lim hn source plan b hb mem live)
    (hSame : ∀ z < o.fr₀, mem' z = mem z) (hLive : live ⊆ live') :
    o.Rec Q ps lim hn source plan b hb mem' live' := by
  obtain ⟨r1, r2, r3, r4⟩ := h
  exact ⟨r1.congr fun i hi => hSame _ (by simp at hi; omega), h2q3_dense_mono hLive r2, r3,
    h2q3s7c_base_frame r4 (fun z hz => hSame z (by omega)) hLive le_rfl⟩

/-- One more slot. -/
theorem h2q3opx3_done_step (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {polTab entTab ws : ℕ} (τ : Fin o.T) (j : ℕ) (hj : j < o.NC)
    (hF : 0 < o.F) (hpe : polTab+o.T*o.NC*o.F*2 ≤ ws) (hew : entTab+o.T*o.NC ≤ ws)
    (hep : polTab+o.T*o.NC*o.F*2 ≤ entTab)
    (h : H2Q3OPDone R o mem live polTab entTab (τ.val*o.NC+j))
    (hK : SameOn (fun y => (y < ws ∨ ws+o.F*(o.L+1)+4 ≤ y) ∧
      (y < polTab+(τ.val*o.NC+j)*o.F*2 ∨ polTab+(τ.val*o.NC+j+1)*o.F*2 ≤ y) ∧
      y ≠ entTab+τ.val*o.NC+j) mem mem')
    (hl : live ⊆ live') (hs : H2Q3OPSlot R o mem' live' polTab entTab τ j) :
    H2Q3OPDone R o mem' live' polTab entTab (τ.val*o.NC+j+1) := by
  intro τ' c hc hlt
  by_cases heq : τ'.val*o.NC+c = τ.val*o.NC+j
  · obtain ⟨h1, h2⟩ := h2q3opx3_idx_unique heq hc hj
    have : τ' = τ := Fin.ext h1
    subst this; subst h2
    exact hs
  · have hlt' : τ'.val*o.NC+c < τ.val*o.NC+j := by omega
    obtain ⟨s1, s2, s3, s4⟩ := h τ' c hc hlt'
    have hT : τ'.val*o.NC+c < o.T*o.NC := h2q3_idx_lt τ'.isLt hc
    have e1 : ((τ'.val*o.NC+c)*o.F+o.F)*2 ≤ ((τ.val*o.NC+j)*o.F)*2 := by
      have := Nat.mul_le_mul_right o.F (show τ'.val*o.NC+c+1 ≤ τ.val*o.NC+j by omega)
      nlinarith
    have e2 : (τ.val*o.NC+j+1) ≤ o.T*o.NC := h2q3_idx_lt τ.isLt hj
    have e3 : ((τ.val*o.NC+j)*o.F+o.F)*2 ≤ o.T*o.NC*o.F*2 := by
      have := Nat.mul_le_mul_right o.F e2
      nlinarith
    have e4 : (τ.val*o.NC+j+1)*o.F*2 = ((τ.val*o.NC+j)*o.F+o.F)*2 := by ring
    refine ⟨h2q3_dense_mono hl s1, h2q3_dense_mono hl s2, ?_, fun f => ?_⟩
    · rw [hK _ ⟨by omega, by omega, by omega⟩]; exact s3
    · have hf := f.isLt
      refine (s4 f).congr fun i hi => ?_
      simp at hi
      have : ((τ'.val*o.NC+c)*o.F+f.val)*2+2 ≤ ((τ'.val*o.NC+c)*o.F+o.F)*2 := by omega
      refine hK _ ⟨?_, ?_, ?_⟩ <;> omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Geo` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2/Y3: the cells of the record that the procedures read
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}

/-- The reads of the record, the geometry header and the unit table. -/
theorem h2q3opx2_reads (o : H2Q3OPObj C x hp) (h : o.Rec Q ps lim hn source plan b hb mem live) :
    ∃ geo unitTab : ℕ,
      mem (o.r₀+1) = o.rd ∧ mem (o.r₀+2) = o.cat ∧ mem (o.r₀+3) = o.sh ∧ mem (o.r₀+4) = o.pre ∧
      (∀ i < 5, ((o.r₀+i : ℕ) : ℤ) ∈ live) ∧
      mem (o.rd+3) = geo ∧ ((o.rd+3 : ℕ) : ℤ) ∈ live ∧ o.rd+4 ≤ o.r₀ ∧
      mem geo = o.F ∧ mem (geo+1) = o.T ∧ mem (geo+2) = o.L ∧ mem (geo+3) = o.nmax ∧
      mem (geo+6) = unitTab ∧ (∀ i < 7, ((geo+i : ℕ) : ℤ) ∈ live) ∧ geo+7 ≤ o.r₀ ∧
      unitTab+o.T*o.F*(o.L+2) ≤ o.r₀ ∧
      (∀ (τ : Fin o.T) (f : Fin o.F), mem (unitTab+(τ.val*o.F+f.val)*(o.L+2)) =
        (((o.G.fam τ).U f).h : ℤ) ∧ ((unitTab+(τ.val*o.F+f.val)*(o.L+2) : ℕ) : ℤ) ∈ live) := by
  have hRec := h
  obtain ⟨hs, hd, hr5, hBase⟩ := h
  obtain ⟨hfr, hDic, hLn, -, -⟩ := hBase
  obtain ⟨-, hNat, -, -, -⟩ := hDic
  obtain ⟨ra, fra, dsc, geo, e, n1, n2, n3, n4, n5, n6, n7⟩ := hNat
  obtain ⟨L', nmax', partTab, pickTab, unitTab, g1, g2, g3, g4, -, -, g7, -, g9, -, g11, -, g13, g14⟩ := n7
  have hT : 0 < o.T := (h2q3opx_atoms o hRec).2.2.1
  have hL : L' = o.L := ((g4 ⟨0, hT⟩).1).symm.trans (hLn ⟨0, hT⟩).1
  have hN : nmax' = o.nmax := ((g4 ⟨0, hT⟩).2).symm.trans (hLn ⟨0, hT⟩).2
  subst hL hN
  have hget : ∀ (m : ℕ → ℤ) (a : ℕ) (l : List ℤ) (i : ℕ) (hi : i < l.length), Seg m a l → m (a+i) = l[i] :=
    fun m a l i hi h => h i hi
  refine ⟨geo, unitTab, hs 1 (by simp), hs 2 (by simp), hs 3 (by simp), hs 4 (by simp), fun i hi => ?_,
    n1 3 (by simp), n2 3 (by norm_num) (by norm_num), by omega, hget _ _ _ 0 (by simp) g1,
    hget _ _ _ 1 (by simp) g1, hget _ _ _ 2 (by simp) g1, hget _ _ _ 3 (by simp) g1,
    hget _ _ _ 6 (by simp) g1, fun i hi => ?_, by omega, by omega, fun τ f => ?_⟩
  · have := hd i (by omega) (by omega); simpa using this
  · have := g2 i (by omega) (by omega); simpa using this
  · have hlt : (τ.val*o.F+f.val)*(o.L+2) < o.T*o.F*(o.L+2) :=
      h2q3_idx_lt (h2q3_idx_lt τ.isLt f.isLt) (by omega : 0 < o.L+2)
    refine ⟨?_, ?_⟩
    · have := (hget _ _ _ 0 (by simp) (g7 τ f))
      simpa using this
    · have := g14 ((τ.val*o.F+f.val)*(o.L+2) : ℕ) (by positivity) (by exact_mod_cast hlt)
      simpa using this
end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY3Rd` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y3: the reads of the driver
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- Reads: `3 rd`, `4 cat`, `5 sh`, `6 pre`, `7 geo`, `8 F`, `9 T`, `10 L`, `11 nmax`, `12 B`,
`13 N`. -/
def h2q3opx3Rd : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 1 +' k 3)) ;;
  .set 6 (M (v 1 +' k 4)) ;; .set 7 (M (v 3 +' k 3)) ;; .set 8 (M (v 7)) ;;
  .set 9 (M (v 7 +' k 1)) ;; .set 10 (M (v 7 +' k 2)) ;; .set 11 (M (v 7 +' k 3)) ;;
  .set 12 (v 11 +' k 1) ;; .set 13 (v 8 *' (v 10 +' k 1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3opx3Rd_run {σ : State} {r : Set ℤ} {r₀ rd cat sh pre geo F T L nmax : ℕ}
    (hS : Std lim) (h1 : σ.loc 1 = r₀)
    (a1 : σ.mem (r₀+1) = rd) (a2 : σ.mem (r₀+2) = cat) (a3 : σ.mem (r₀+3) = sh)
    (a4 : σ.mem (r₀+4) = pre) (l1 : ((r₀+1 : ℕ) : ℤ) ∈ r) (l2 : ((r₀+2 : ℕ) : ℤ) ∈ r)
    (l3 : ((r₀+3 : ℕ) : ℤ) ∈ r) (l4 : ((r₀+4 : ℕ) : ℤ) ∈ r)
    (b1 : σ.mem (rd+3) = geo) (m1 : ((rd+3 : ℕ) : ℤ) ∈ r)
    (c0 : σ.mem geo = F) (c1 : σ.mem (geo+1) = T) (c2 : σ.mem (geo+2) = L)
    (c3 : σ.mem (geo+3) = nmax) (n0 : (geo : ℤ) ∈ r) (n1 : ((geo+1 : ℕ) : ℤ) ∈ r)
    (n2 : ((geo+2 : ℕ) : ℤ) ∈ r) (n3 : ((geo+3 : ℕ) : ℤ) ∈ r)
    (hs1 : r₀+4 < lim.space) (hs2 : rd+3 < lim.space) (hs3 : geo+3 < lim.space)
    (hB : nmax+1 ≤ lim.space) (hF : 0 < F) (hN : F*(L+1) ≤ lim.space) :
    IEnds lim P d h2q3opx3Rd σ r 300 fun σ' r' =>
      (∀ x, x < 3 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 3 = rd ∧
      σ'.loc 4 = cat ∧ σ'.loc 5 = sh ∧ σ'.loc 6 = pre ∧ σ'.loc 7 = geo ∧ σ'.loc 8 = F ∧
      σ'.loc 9 = T ∧ σ'.loc 10 = L ∧ σ'.loc 11 = nmax ∧ σ'.loc 12 = ((nmax+1 : ℕ) : ℤ) ∧
      σ'.loc 13 = ((F*(L+1) : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3opx3Rd
  have hNn : (0 : ℤ) ≤ ((F*(L+1) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hNn2 : (0 : ℤ) ≤ (F : ℤ)*((L : ℤ)+1) := by positivity
  have hL1 : L+1 ≤ F*(L+1) := Nat.le_mul_of_pos_left _ hF
  have hNz : ((F*(L+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hN) hw
  have hNz' : (F : ℤ)*((L : ℤ)+1) ≤ lim.word := by push_cast at hNz; exact hNz
  have hLz : (L : ℤ)+1 ≤ lim.word := le_trans (by exact_mod_cast hL1) hNz
  refine IEnds.ngkSetV (rd : ℤ) (by rw [ngk_ldval (A := r₀) h1]; exact a1)
    (by ngk_side [h1]) (by ngk_side [h1, l1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (cat : ℤ) (by rw [ngk_ldval (A := r₀) (by simp [Function.update_apply, h1])]; exact a2)
    (by ngk_side [h1]) (by ngk_side [h1, l2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (sh : ℤ) (by rw [ngk_ldval (A := r₀) (by simp [Function.update_apply, h1])]; exact a3)
    (by ngk_side [h1]) (by ngk_side [h1, l3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (pre : ℤ) (by rw [ngk_ldval (A := r₀) (by simp [Function.update_apply, h1])]; exact a4)
    (by ngk_side [h1]) (by ngk_side [h1, l4]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (geo : ℤ) (by rw [ngk_ldval (A := rd) (by simp [Function.update_apply])]; exact b1)
    (by ngk_side []) (by ngk_side [m1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (F : ℤ) (by rw [ngk_ldval0 (A := geo) (by simp [Function.update_apply])]; exact c0)
    (by ngk_side []) (by ngk_side [n0]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (T : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact c1)
    (by ngk_side []) (by ngk_side [n1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (L : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact c2)
    (by ngk_side []) (by ngk_side [n2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (nmax : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact c3)
    (by ngk_side []) (by ngk_side [n3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((nmax+1 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply])
    (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetLV ((F*(L+1) : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply])
    (by ngk_side [hNz', hLz, hNn]) (by ngk_side []) (by ngk_side []) ?_
  refine ⟨fun x hx => ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  all_goals simp [Function.update_apply]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY3Lay` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y3: the layout and the header of the driver
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- Layout (`15 pol`, `16 lt`, `17 polTab`, `18 entTab`, `19 ws`, `20 rec`) and the header
`[NC, polTab, entTab]` at `pol`. -/
def h2q3opx3Lay (len : ℕ) : Stmt :=
  .set 15 (v 2) ;; .set 16 (v 2 +' k 3) ;; .set 17 (v 16 +' k len) ;;
  .set 18 (v 17 +' (((v 9 *' v 14) *' v 8) *' k 2)) ;; .set 19 (v 18 +' (v 9 *' v 14)) ;;
  .set 20 (v 19 +' (v 13 +' k 4)) ;;
  .store (v 15) (v 14) ;; .store (v 15 +' k 1) (v 17) ;; .store (v 15 +' k 2) (v 18)

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3opx3Lay_run {σ : State} {r : Set ℤ} {fr₀ len T F N NC : ℕ} (hS : Std lim)
    (h2 : σ.loc 2 = fr₀) (h8 : σ.loc 8 = F) (h9 : σ.loc 9 = T) (h13 : σ.loc 13 = N)
    (h14 : σ.loc 14 = NC)
    (hsp : fr₀+3+len+T*NC*F*2+T*NC+(N+4)+6 ≤ lim.space) (hlen : len ≤ lim.space) :
    IEnds lim P d (h2q3opx3Lay len) σ r 400 fun σ' r' =>
      (∀ x, (x < 15 ∨ 20 < x) → σ'.loc x = σ.loc x) ∧ σ'.loc 15 = fr₀ ∧ σ'.loc 16 = ((fr₀+3 : ℕ) : ℤ) ∧
      σ'.loc 17 = ((fr₀+3+len : ℕ) : ℤ) ∧ σ'.loc 18 = ((fr₀+3+len+T*NC*F*2 : ℕ) : ℤ) ∧
      σ'.loc 19 = ((fr₀+3+len+T*NC*F*2+T*NC : ℕ) : ℤ) ∧
      σ'.loc 20 = ((fr₀+3+len+T*NC*F*2+T*NC+(N+4) : ℕ) : ℤ) ∧
      σ'.mem = Function.update (Function.update (Function.update σ.mem fr₀ NC) (fr₀+1)
        ((fr₀+3+len : ℕ) : ℤ)) (fr₀+2) ((fr₀+3+len+T*NC*F*2 : ℕ) : ℤ) ∧
      r' = insert ((fr₀+2 : ℕ) : ℤ) (insert ((fr₀+1 : ℕ) : ℤ) (insert (fr₀ : ℤ) r)) := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3opx3Lay
  have c1 : T*NC ≤ lim.space := by omega
  have c2 : T*NC*F ≤ lim.space := by omega
  have c3 : T*NC*F*2 ≤ lim.space := by omega
  have b1 : (T:ℤ)*NC ≤ lim.word := le_trans (by exact_mod_cast c1) hw
  have b2 : (T:ℤ)*NC*F ≤ lim.word := le_trans (by exact_mod_cast c2) hw
  have b3 : (T:ℤ)*NC*F*2 ≤ lim.word := le_trans (by exact_mod_cast c3) hw
  have n1 : (0:ℤ) ≤ (T:ℤ)*NC := by positivity
  have n2 : (0:ℤ) ≤ (T:ℤ)*NC*F := by positivity
  have n3 : (0:ℤ) ≤ (T:ℤ)*NC*F*2 := by positivity
  have s1 : ((fr₀+3+len+T*NC*F*2+T*NC+(N+4)+6 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp) hw
  push_cast at s1
  refine IEnds.ngkSetV (fr₀ : ℤ) (by simp [Expr.val, h2]) (by ngk_side [h2]) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((fr₀+3 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h2])
    (by ngk_side [h2]) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((fr₀+3+len : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h2])
    (by ngk_side [h2]) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((fr₀+3+len+T*NC*F*2 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h2, h8, h9, h14])
    (by ngk_side [h2, h8, h9, h14]) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((fr₀+3+len+T*NC*F*2+T*NC : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h2, h8, h9, h14])
    (by ngk_side [h2, h8, h9, h14]) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((fr₀+3+len+T*NC*F*2+T*NC+(N+4) : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h2, h8, h9, h13, h14])
    (by ngk_side [h2, h8, h9, h13, h14]) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkStoreV fr₀ (NC : ℤ) (by simp [Expr.val, Function.update_apply]) (by simp [Expr.val, Function.update_apply, h14])
    (by ngk_side []) (by ngk_side []) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkStoreV (fr₀+1) ((fr₀+3+len : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply]) (by simp [Expr.val, Function.update_apply])
    (by ngk_side []) (by ngk_side []) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkStoreLV (fr₀+2) ((fr₀+3+len+T*NC*F*2 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply]) (by simp [Expr.val, Function.update_apply])
    (by ngk_side []) (by ngk_side []) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  all_goals simp [Function.update_apply]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY3Fin` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y3: the record of the driver
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The record `[rec+6, rd, cat, sh, pre, pol]` at `rec` (`20`), returned in `0`. -/
def h2q3opx3Fin : Stmt :=
  .store (v 20) (v 20 +' k 6) ;; .store (v 20 +' k 1) (v 3) ;; .store (v 20 +' k 2) (v 4) ;;
  .store (v 20 +' k 3) (v 5) ;; .store (v 20 +' k 4) (v 6) ;; .store (v 20 +' k 5) (v 15) ;;
  .set 0 (v 20)

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3opx3Fin_run {σ : State} {r : Set ℤ} {rc rd cat sh pre pol : ℕ} (hS : Std lim)
    (h20 : σ.loc 20 = rc) (h3 : σ.loc 3 = rd) (h4 : σ.loc 4 = cat) (h5 : σ.loc 5 = sh)
    (h6 : σ.loc 6 = pre) (h15 : σ.loc 15 = pol) (hsp : rc+6 ≤ lim.space) :
    IEnds lim P d h2q3opx3Fin σ r 200 fun σ' r' =>
      σ'.loc 0 = rc ∧ (∀ y, (y < rc ∨ rc+6 ≤ y) → σ'.mem y = σ.mem y) ∧
      Seg σ'.mem rc [((rc+6 : ℕ) : ℤ),(rd : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(pol : ℤ)] ∧
      r ⊆ r' ∧ ∀ i < 6, ((rc+i : ℕ) : ℤ) ∈ r' := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3opx3Fin
  have s1 : ((rc+6 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp) hw
  push_cast at s1
  refine IEnds.ngkStoreV rc ((rc+6 : ℕ) : ℤ) (by simp [Expr.val, h20]) (by simp [Expr.val, Op.eval, h20])
    (by ngk_side [h20]) (by ngk_side [h20]) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkStoreV (rc+1) (rd : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h20]) (by simp [Expr.val, Function.update_apply, h3])
    (by ngk_side [h20]) (by ngk_side []) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkStoreV (rc+2) (cat : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h20]) (by simp [Expr.val, Function.update_apply, h4])
    (by ngk_side [h20]) (by ngk_side []) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkStoreV (rc+3) (sh : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h20]) (by simp [Expr.val, Function.update_apply, h5])
    (by ngk_side [h20]) (by ngk_side []) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkStoreV (rc+4) (pre : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h20]) (by simp [Expr.val, Function.update_apply, h6])
    (by ngk_side [h20]) (by ngk_side []) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkStoreV (rc+5) (pol : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h20]) (by simp [Expr.val, Function.update_apply, h15])
    (by ngk_side [h20]) (by ngk_side []) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetLV (rc : ℤ) (by simp [Expr.val, Function.update_apply, h20]) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine ⟨by simp, fun y hy => ?_, fun i hi => ?_, ?_, fun i hi => ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · have hi6 : i < 6 := by simpa using hi
    interval_cases i <;> simp [Function.update_apply]
  · intro z hz
    simp only [Set.mem_insert_iff]
    tauto
  · simp only [Set.mem_insert_iff]
    interval_cases i <;> simp

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY3Post` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y3: the postcondition from the slots, the header and the record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- All the slots are dense. -/
theorem h2q3opx3_dense_pol (o : H2Q3OPObj C x hp) {mem : ℕ → ℤ} {live : Set ℤ} {polTab entTab : ℕ}
    (hF : 0 < o.F) (hNC : 0 < o.NC) (h : H2Q3OPDone R o mem live polTab entTab (o.T*o.NC)) :
    oracleLightDenseSpan live polTab (o.T*o.NC*o.F*2) ∧ oracleLightDenseSpan live entTab (o.T*o.NC) := by
  have hslot : ∀ q, q < o.T*o.NC → ∃ τ : Fin o.T, ∃ code, code < o.NC ∧ q = τ.val*o.NC+code := by
    intro q hq
    refine ⟨⟨q/o.NC, (Nat.div_lt_iff_lt_mul hNC).mpr hq⟩, q%o.NC, Nat.mod_lt _ hNC, ?_⟩
    simp only
    rw [Nat.mul_comm]; exact (Nat.div_add_mod q o.NC).symm
  constructor
  · intro i h0 hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : n < o.T*o.NC*o.F*2 := by exact_mod_cast hi
    have hF2 : 0 < o.F*2 := by omega
    have hq : n/(o.F*2) < o.T*o.NC := by
      rw [Nat.div_lt_iff_lt_mul hF2]; nlinarith
    obtain ⟨τ, code, hc, hq'⟩ := hslot _ hq
    have h1 := (h τ code hc (by omega)).1
    have e := Nat.div_add_mod n (o.F*2)
    have hm := Nat.mod_lt n hF2
    have h2 := h1 ((n%(o.F*2) : ℕ) : ℤ) (by positivity) (by push_cast; exact_mod_cast hm)
    have key : (τ.val*o.NC+code)*o.F*2 + n%(o.F*2) = n := by
      rw [← hq']; nlinarith [e]
    have key' : (((τ.val*o.NC+code)*o.F*2 + n%(o.F*2) : ℕ) : ℤ) = n := by exact_mod_cast key
    push_cast at key'
    have : (polTab : ℤ) + n = polTab + (τ.val*o.NC+code)*o.F*2 + ((n%(o.F*2) : ℕ) : ℤ) := by
      push_cast; linarith
    rw [this]; exact h2
  · intro i h0 hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : n < o.T*o.NC := by exact_mod_cast hi
    obtain ⟨τ, code, hc, hq'⟩ := hslot _ hn
    have h1 := (h τ code hc (by omega)).2.1 0 (le_refl _) (by norm_num)
    have : (entTab : ℤ) + n = entTab + (τ.val : ℤ)*o.NC+code + 0 := by
      push_cast [hq']; ring
    rw [this]; exact h1

variable {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}

/-- The postcondition of the stage. -/
theorem h2q3opx3_post (o : H2Q3OPObj C x hp) (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    {polTab entTab rc : ℕ} (hSame : ∀ z < o.fr₀, mem' z = mem z) (hLive : live ⊆ live')
    (hhdr : Seg mem' o.fr₀ [(o.NC : ℤ),(polTab : ℤ),(entTab : ℤ)])
    (hhl : oracleLightDenseSpan live' o.fr₀ 3) (hlay1 : o.fr₀+3 ≤ polTab)
    (hlay2 : polTab+o.T*o.NC*o.F*2 ≤ entTab) (hlay3 : entTab+o.T*o.NC ≤ rc)
    (hDone : H2Q3OPDone R o mem' live' polTab entTab (o.T*o.NC))
    (hrec : Seg mem' rc [((rc+6 : ℕ) : ℤ),(o.rd : ℤ),(o.cat : ℤ),(o.sh : ℤ),(o.pre : ℤ),(o.fr₀ : ℤ)])
    (hrl : oracleLightDenseSpan live' rc 6) :
    H2Q3OPPost C Q ps R lim hn source plan b hb o mem' live' rc (rc+6) := by
  obtain ⟨hF, -, hT, -, -, hpow, -⟩ := h2q3opx_atoms o hRec
  have hNC : 0 < o.NC := by omega
  obtain ⟨hd1, hd2⟩ := h2q3opx3_dense_pol (R := R) o hF hNC hDone
  obtain ⟨-, -, hr5, hBase⟩ := hRec
  have hr₀ : o.r₀ ≤ o.fr₀ := by omega
  refine ⟨o.fr₀, hrec, hrl, le_rfl, ?_, polTab, entTab, hhdr, hhl, by omega, ?_, by omega,
    hd1, by omega, hd2, ?_⟩
  · exact h2q3s7c_base_frame hBase (fun z hz => hSame z (by omega)) hLive (by omega)
  · intro τ
    have hL := hBase.2.2.1 τ
    unfold h2Q3NC H2Q3OPObj.NC
    rw [hL.1, hL.2]
  · intro τ c hv
    have hL := hBase.2.2.1 τ
    have hcode : h2Q3ClsCode (o.G.fam τ) c < o.NC := by
      have := h2q3s7c_clsCode_lt (o.G.fam τ) c
      unfold H2Q3OPObj.NC; rw [hL.1, hL.2] at this; exact this
    have hs := hDone τ _ hcode (h2q3_idx_lt τ.isLt hcode)
    unfold H2Q3OPSlot at hs
    rw [h2Q3S_clsOf_code_done] at hs
    exact ⟨hs.2.2.1, hs.2.2.2⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY3Word` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2/Y3: the word bound gives the sizes the procedures use
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
  {mem : ℕ → ℤ} {live : Set ℤ}

theorem h2q3opx3_word_nc (o : H2Q3OPObj C x hp) (hRec : o.Rec Q ps lim hn source plan b hb mem live) :
    o.NC*(o.NC+1) ≤ h2Q3OPWord R x hp ∧ o.NC*(o.nmax+1) ≤ h2Q3OPWord R x hp ∧
    o.T*o.NC*(o.NC+1) ≤ h2Q3OPWord R x hp := by
  obtain ⟨hF, -, hT, -, hcap, hpow, -⟩ := h2q3opx_atoms o hRec
  have h1 : (x.n+h2QSites x hp+2)^2 ≤ h2Q3OPWord R x hp := by
    unfold h2Q3OPWord
    have : 1 ≤ h2Q3OPS R+R.Gr+2 := by omega
    nlinarith [Nat.zero_le (((h2Q3OPLits R).map Int.natAbs).sum), Nat.zero_le (R.dflt.1.val+R.dflt.2.val),
      Nat.zero_le ((x.n+h2QSites x hp+2)^2)]
  have hNC : o.NC ≤ x.n+h2QSites x hp+1 := le_trans (Nat.le_mul_of_pos_left _ hT) hcap
  have h2 : (o.NC+1)*(o.NC+1) ≤ (x.n+h2QSites x hp+2)^2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le o.NC, Nat.zero_le o.T]

theorem h2q3opx3_word_lits (o : H2Q3OPObj C x hp) :
    ∀ v ∈ h2Q3OPLits R, v.natAbs ≤ h2Q3OPWord R x hp := by
  intro v hv
  unfold h2Q3OPWord
  have : v.natAbs ≤ ((h2Q3OPLits R).map Int.natAbs).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hv)
  omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY3Prow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y3: the inner loop `prow` over the class codes of one partition
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- `prow(r₀, lt, polTab, entTab, τ, ws, NC)`: `pcls` for every code `< NC` (counter `7`, result `8`). -/
def h2q3opx3ProwBody (A : H2Q3OPAddr) : Stmt :=
  Stmt.for 7 (v 6) (.call A.pcls [v 0, v 1, v 2, v 3, v 4, v 7, v 5] 8)

theorem h2q3opx3_frame_ge (l : List ℤ) (x : ℕ) (h : l.length ≤ x) : frame l x = 0 := by
  unfold frame
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-- The cells that the slots, the scratch and the record leave alone. -/
def h2q3opx3Prot (polTab entTab ws pe tnc wend : ℕ) (y : ℕ) : Prop :=
  y < polTab ∨ (pe ≤ y ∧ y < entTab) ∨ (entTab+tnc ≤ y ∧ y < ws) ∨ wend ≤ y

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}
  {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem h2q3opx3_prow_meets (A : H2Q3OPAddr) {c2 pr : ℕ} (hcls : H2Q3OPClsSpec C Q ps R c2 A P)
    (hP : P[pr]? = some (h2q3opx3ProwBody A)) (o : H2Q3OPObj C x hp) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (lt polTab entTab ws : ℕ) (τ : Fin o.T)
    (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    (hlits : Seg mem lt (h2Q3OPLits R)) (hld : oracleLightDenseSpan live lt (h2Q3OPLits R).length)
    (hfl : o.fr₀ ≤ lt) (hlp : lt+(h2Q3OPLits R).length ≤ polTab) (hfp : o.fr₀ ≤ polTab)
    (hpe : polTab+o.T*o.NC*o.F*2 ≤ entTab) (hew : entTab+o.T*o.NC ≤ ws)
    (hsp : ws+o.F*(o.L+1)+4 ≤ lim.space) (hS : Std lim) (hd : d+5 ≤ lim.depth)
    (hw : ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word) (hNC : 0 < o.NC)
    (hdone : H2Q3OPDone R o mem live polTab entTab (τ.val*o.NC))
    (hNw : (o.NC : ℤ) ≤ lim.word) :
    IMeets lim P pr d [(o.r₀ : ℤ),(lt : ℤ),(polTab : ℤ),(entTab : ℤ),(τ.val : ℤ),(ws : ℤ),(o.NC : ℤ)]
      mem live (o.NC*(c2*h2Q3OPClsW o R.Gr+20)+10)
      (fun _ μ' r' => H2Q3OPDone R o μ' r' polTab entTab (τ.val*o.NC+o.NC) ∧ live ⊆ r' ∧
        ∀ y, h2q3opx3Prot polTab entTab ws (polTab+o.T*o.NC*o.F*2) (o.T*o.NC)
          (ws+o.F*(o.L+1)+4) y → μ' y = mem y) := by
  refine IMeets.of_body hP ?_
  unfold h2q3opx3ProwBody
  have hF0 : 0 < o.F := (h2q3opx_atoms o hRec).1
  have hw0 := hS.const_le
  have hspw := hS.space_le
  have hKP : ∀ j, j < o.NC → ∀ y, h2q3opx3Prot polTab entTab ws (polTab+o.T*o.NC*o.F*2) (o.T*o.NC)
      (ws+o.F*(o.L+1)+4) y → ((y < ws ∨ ws+o.F*(o.L+1)+4 ≤ y) ∧
      (y < polTab+(τ.val*o.NC+j)*o.F*2 ∨ polTab+(τ.val*o.NC+j+1)*o.F*2 ≤ y) ∧
      y ≠ entTab+τ.val*o.NC+j) := by
    intro j hj y hy
    have e2 : (τ.val*o.NC+j+1) ≤ o.T*o.NC := h2q3_idx_lt τ.isLt hj
    have e3 : (τ.val*o.NC+j+1)*o.F*2 ≤ o.T*o.NC*o.F*2 := by
      have := Nat.mul_le_mul_right (o.F*2) e2
      nlinarith
    have e5 : τ.val*o.NC+j < o.T*o.NC := by omega
    unfold h2q3opx3Prot at hy
    refine ⟨by omega, by omega, by omega⟩
  refine IEnds.for (i := 7) (hi := v 6)
    (fun j σ r' => (∀ x, x ≠ 8 → σ.loc x = frame [(o.r₀ : ℤ),(lt : ℤ),(polTab : ℤ),(entTab : ℤ),
        (τ.val : ℤ),(ws : ℤ),(o.NC : ℤ),(j : ℤ)] x) ∧
      H2Q3OPDone R o σ.mem r' polTab entTab (τ.val*o.NC+j) ∧ live ⊆ r' ∧
      ∀ y, h2q3opx3Prot polTab entTab ws (polTab+o.T*o.NC*o.F*2) (o.T*o.NC)
        (ws+o.F*(o.L+1)+4) y → σ.mem y = mem y) o.NC (c2*h2Q3OPClsW o R.Gr+9) ?_ ?_ ?_ ?_ hNw
    (by simp [Expr.cost]; nlinarith)
  · refine ⟨fun x hx => ?_, by simpa using hdone, subset_rfl, fun y _ => rfl⟩
    rw [update_frame_setLocal]
    simp [setLocal]
  · rintro j σ r' hj hl ⟨h1, h2, h3, h4⟩
    have hprot : ∀ y, y < polTab → σ.mem y = mem y := fun y hy => h4 y (Or.inl hy)
    have hRec' : o.Rec Q ps lim hn source plan b hb σ.mem r' :=
      h2q3opx3_rec_frame o hRec (fun z hz => hprot z (by omega)) h3
    have hlits' : Seg σ.mem lt (h2Q3OPLits R) := hlits.congr fun i hi => hprot _ (by omega)
    have hcall := hcls lim (d+1) o hn source plan b hb σ.mem r' lt polTab entTab ws τ j hRec' hlits'
      (h2q3_dense_mono h3 hld) hj hfl hfp (by omega) (by omega) hlp (by omega) hew (by omega) hpe hsp hS (by omega) hw
    refine IEnds.call (args := [v 0, v 1, v 2, v 3, v 4, v 7, v 5]) (vals := [(o.r₀ : ℤ),(lt : ℤ),
      (polTab : ℤ),(entTab : ℤ),(τ.val : ℤ),(j : ℤ),(ws : ℤ)]) hcall (fun e he => ?_) ?_
      (fun e he => ?_) (by omega) (by simp [Expr.cost]; omega) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · simp [Expr.val, h1 0 (by omega), h1 1 (by omega), h1 2 (by omega), h1 3 (by omega),
        h1 4 (by omega), h1 5 (by omega), hl, frame]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · rintro ret μ' r'' ⟨hK, hlv, s1, s2, s3, s4⟩
      refine ⟨by simp [Function.update_apply, hl], fun x hx => ?_, ?_, h3.trans hlv, fun y hy => ?_⟩
      · by_cases h7 : x = 7
        · subst h7; simp [frame]
        · simp only [Function.update_apply, if_neg h7, if_neg hx]
          rw [h1 x hx]
          rcases Nat.lt_or_ge x 8 with hlt | hge
          · interval_cases x <;> simp [frame] at h7 ⊢
          · rw [h2q3opx3_frame_ge _ x (by simp; omega), h2q3opx3_frame_ge _ x (by simp; omega)]
      · exact h2q3opx3_done_step R o τ j hj hF0 (by omega) hew hpe h2 hK hlv ⟨s1, s2, s3, s4⟩
      · show μ' y = mem y
        rw [hK y (hKP j hj y hy)]; exact h4 y hy
  · rintro σ r' hl ⟨h1, h2, h3, h4⟩
    exact ⟨by simpa using h2, h3, h4⟩
  · rintro j σ r' hj hl ⟨h1, h2, h3, h4⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, h1 6 (by omega), frame]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY3Pre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y3: the prefix of the driver (reads, `ppow`, layout, `plits`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The driver body. -/
def h2q3opx3Body (A : H2Q3OPAddr) (len : ℕ) : Stmt :=
  h2q3opx3Rd ;; .call (A.driver+1) [v 12, v 13] 14 ;; h2q3opx3Lay len ;; .call A.lits [v 16] 21 ;;
  Stmt.for 22 (v 9) (.call (A.driver+2) [v 1, v 16, v 17, v 18, v 22, v 19, v 14] 23) ;;
  h2q3opx3Fin

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}
  {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The state entering the loop. -/
structure H2Q3OPMid (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (σ : State) (r' : Set ℤ) : Prop where
  l1 : σ.loc 1 = o.r₀
  l3 : σ.loc 3 = o.rd
  l4 : σ.loc 4 = o.cat
  l5 : σ.loc 5 = o.sh
  l6 : σ.loc 6 = o.pre
  l9 : σ.loc 9 = o.T
  l14 : σ.loc 14 = o.NC
  l15 : σ.loc 15 = o.fr₀
  l16 : σ.loc 16 = h2q3opx3Lt o
  l17 : σ.loc 17 = h2q3opx3Pol R o
  l18 : σ.loc 18 = h2q3opx3Ent R o
  l19 : σ.loc 19 = h2q3opx3Ws R o
  l20 : σ.loc 20 = h2q3opx3Rec R o
  below : ∀ z < o.fr₀, σ.mem z = mem z
  hdr : Seg σ.mem o.fr₀ [(o.NC : ℤ),(h2q3opx3Pol R o : ℤ),(h2q3opx3Ent R o : ℤ)]
  hdrl : oracleLightDenseSpan r' o.fr₀ 3
  lits : Seg σ.mem (h2q3opx3Lt o) (h2Q3OPLits R)
  litsl : oracleLightDenseSpan r' (h2q3opx3Lt o) (h2Q3OPLits R).length
  sub : live ⊆ r'
  keep : ∀ y, h2q3opx3Pol R o ≤ y → σ.mem y = mem y

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY3Pre2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y3: the prefix of the driver, proof
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}
  {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

set_option maxHeartbeats 4000000 in
theorem h2q3opx3_pre {A : H2Q3OPAddr} {c1 : ℕ} (hlits : H2Q3OPLitsSpec c1 (h2Q3OPLits R) A P)
    (hpow : P[A.driver+1]? = some h2q3opx2PowBody) (o : H2Q3OPObj C x hp) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    (hS : Std lim) (hd : d+8 ≤ lim.depth) (hsp : o.fr₀+h2Q3OPCells R o ≤ lim.space)
    (hw : ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word) {REST : Stmt} {T5 : ℕ}
    {Qf : State → Set ℤ → Prop}
    (hrest : ∀ (σ : State) (r' : Set ℤ), H2Q3OPMid R o mem live σ r' →
      IEnds lim P d REST σ r' T5 Qf) :
    IEnds lim P d (h2q3opx3Rd ;; .call (A.driver+1) [v 12, v 13] 14 ;; h2q3opx3Lay (h2Q3OPLits R).length ;;
      .call A.lits [v 16] 21 ;; REST) ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)], mem⟩ live
      (c1*((h2Q3OPLits R).length+1)+14*(o.F*(o.L+1))+1200+T5) Qf := by
  obtain ⟨hF, -, hT, -, hcap, hpow', -⟩ := h2q3opx_atoms o hRec
  obtain ⟨geo, ut, a1, a2, a3, a4, al, b1, bl, b2, c0, c1', c2, c3, c6, cl, c7, c8, hU⟩ :=
    h2q3opx2_reads o hRec
  have hNC : 0 < o.NC := by omega
  obtain ⟨w1, w2, w3⟩ := h2q3opx3_word_nc (R := R) o hRec
  have hcells := h2q3opx3_rec_le R o
  have hC := hsp
  unfold h2Q3OPCells at hC
  have hwd : ∀ n : ℕ, n ≤ h2Q3OPWord R x hp → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hw
  have hsw := hS.space_le
  have hspz : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hsw
  have hr5 := hRec.2.2.1
  have hTN : o.NC ≤ o.T*o.NC := Nat.le_mul_of_pos_left _ hT
  have hTN2 : o.T*o.NC ≤ o.T*o.NC*(2*o.F+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hNCsp : o.NC ≤ lim.space := by omega
  have hnm : o.nmax+1 ≤ lim.space := by omega
  -- reads
  refine IEnds.seq 300 (h2q3opx3Rd_run (lim := lim) (P := P) (d := d)
    (σ := ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)], mem⟩) (r := live) hS (by simp [frame]) a1 a2 a3 a4
    (al 1 (by norm_num)) (al 2 (by norm_num)) (al 3 (by norm_num)) (al 4 (by norm_num)) b1 bl c0 c1' c2 c3
    (by simpa using cl 0 (by norm_num)) (cl 1 (by norm_num)) (cl 2 (by norm_num)) (cl 3 (by norm_num))
    (by omega) (by omega) (by omega) hnm hF (by omega)) ?_ (by omega)
  rintro σ1 r1 ⟨hl012, hm1, rfl, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩
  have hNCw : (o.NC : ℤ) ≤ lim.word := hwd _ (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) w1)
  have hBw : ((o.nmax+1 : ℕ) : ℤ) ≤ lim.word := hspz _ hnm
  have hNw : ((o.F*(o.L+1) : ℕ) : ℤ) ≤ lim.word := hspz _ (by omega)
  have hpm := h2q3opx2_pow_meets (lim := lim) (P := P) (d := d+1) hpow hS (o.nmax+1) (o.F*(o.L+1))
    σ1.mem r1 (by exact_mod_cast hNCw) (by omega) hBw hNw
  refine IEnds.seq (14*(o.F*(o.L+1))+40+2+2) (IEnds.call (args := [v 12, v 13])
    (vals := [((o.nmax+1 : ℕ) : ℤ),((o.F*(o.L+1) : ℕ) : ℤ)]) (T' := 14*(o.F*(o.L+1))+40)
    (R := fun ret μ' r' => ret = ((o.nmax+1)^(o.F*(o.L+1)) : ℕ) ∧ μ' = σ1.mem ∧ r1 ⊆ r')
    (Q := fun σ' r' => σ' = ⟨Function.update σ1.loc 14 (o.NC : ℤ), σ1.mem⟩ ∧ r1 ⊆ r') hpm
    (fun e he => ?_) ?_ (fun e he => ?_) (by omega) (by simp [Expr.cost]; omega)
    (fun ret μ' r' ⟨h1, h2, h3⟩ => ⟨by rw [h1, h2]; rfl, h3⟩)) ?_ (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl <;> trivial
  · simp [Expr.val, l12, l13]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl <;> trivial
  rintro σ2 r2 ⟨rfl, hr2⟩
  have e : o.T*o.NC*(2*o.F+1) = o.T*o.NC*o.F*2+o.T*o.NC := by ring
  have hlay := h2q3opx3Lay_run (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update σ1.loc 14 (o.NC : ℤ), σ1.mem⟩) (r := r2) (fr₀ := o.fr₀)
    (len := (h2Q3OPLits R).length) (T := o.T) (F := o.F) (N := o.F*(o.L+1)) (NC := o.NC) hS
    (by simp [Function.update_apply, hl012 2 (by norm_num), frame]) (by simp [Function.update_apply, l8])
    (by simp [Function.update_apply, l9]) (by simp [Function.update_apply, l13])
    (by simp [Function.update_apply]) (by omega) (by omega)
  refine IEnds.seq 400 hlay ?_ (by omega)
  rintro σ3 r3 ⟨k1, k15, k16, k17, k18, k19, k20, kmem, krl⟩
  have g : ∀ x, x < 15 → x ≠ 14 → σ3.loc x = σ1.loc x := by
    intro x hx hx14; rw [k1 x (Or.inl hx)]; simp [Function.update_apply, hx14]
  have hlm := hlits lim (d+1) σ3.mem r3 (o.fr₀+3) (by omega) hS (by omega)
    (fun v hv => hwd _ (h2q3opx3_word_lits o v hv))
  refine IEnds.seq (c1*((h2Q3OPLits R).length+1)+3) (IEnds.call (args := [v 16])
    (vals := [((o.fr₀+3 : ℕ) : ℤ)]) (T' := c1*((h2Q3OPLits R).length+1))
    (R := fun _ μ' r' => SameOutside σ3.mem μ' (o.fr₀+3) (h2Q3OPLits R).length ∧ r3 ⊆ r' ∧
      oracleLightDenseSpan r' (o.fr₀+3) (h2Q3OPLits R).length ∧ Seg μ' (o.fr₀+3) (h2Q3OPLits R))
    (Q := fun σ' r' => ∃ ret μ', (SameOutside σ3.mem μ' (o.fr₀+3) (h2Q3OPLits R).length ∧ r3 ⊆ r' ∧
      oracleLightDenseSpan r' (o.fr₀+3) (h2Q3OPLits R).length ∧ Seg μ' (o.fr₀+3) (h2Q3OPLits R)) ∧
      σ' = ⟨Function.update σ3.loc 21 ret, μ'⟩) hlm
    (fun e he => ?_) ?_ (fun e he => ?_) (by omega) (by simp [Expr.cost]; omega)
    (fun ret μ' r' h => ⟨ret, μ', h, rfl⟩)) ?_ (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl <;> trivial
  · simp [Expr.val, k16]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl <;> trivial
  rintro σ4 r4 ⟨ret, μ', ⟨hsame, hr34, hdl, hseg⟩, rfl⟩
  refine (hrest _ _ ?_).mono (by omega) (fun _ _ h => h)
  have hloc : ∀ x, x ≠ 21 → (⟨Function.update σ3.loc 21 ret, μ'⟩ : State).loc x = σ3.loc x := by
    intro x hx; simp [Function.update_apply, hx]
  have hm1' : σ1.mem = mem := by rw [hm1]
  have hbel : ∀ z, z < o.fr₀ → μ' z = mem z := by
    intro z hz
    rw [hsame z (Or.inl (by omega)), kmem]
    simp only [Function.update_apply]
    split_ifs <;> first | omega | exact congrFun hm1 z
  have hhd : ∀ i, i < 3 → μ' (o.fr₀+i) = σ3.mem (o.fr₀+i) := fun i hi =>
    hsame _ (Or.inl (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbel, ?_, ?_, hseg, hdl, ?_, ?_⟩
  · rw [hloc 1 (by omega), g 1 (by omega) (by omega), hl012 1 (by omega)]; simp [frame]
  · rw [hloc 3 (by omega), g 3 (by omega) (by omega)]; exact l3
  · rw [hloc 4 (by omega), g 4 (by omega) (by omega)]; exact l4
  · rw [hloc 5 (by omega), g 5 (by omega) (by omega)]; exact l5
  · rw [hloc 6 (by omega), g 6 (by omega) (by omega)]; exact l6
  · rw [hloc 9 (by omega), g 9 (by omega) (by omega)]; exact l9
  · rw [hloc 14 (by omega), k1 14 (by omega)]; simp
  · rw [hloc 15 (by omega)]; exact k15
  · rw [hloc 16 (by omega)]; simpa [h2q3opx3Lt] using k16
  · rw [hloc 17 (by omega)]; simpa [h2q3opx3Pol, h2q3opx3Lt] using k17
  · rw [hloc 18 (by omega)]; simpa [h2q3opx3Ent, h2q3opx3Pol, h2q3opx3Lt] using k18
  · rw [hloc 19 (by omega)]; simpa [h2q3opx3Ws, h2q3opx3Ent, h2q3opx3Pol, h2q3opx3Lt] using k19
  · rw [hloc 20 (by omega)]; simp only [h2q3opx3Rec, h2q3opx3Ws, h2q3opx3Ent, h2q3opx3Pol, h2q3opx3Lt]; simpa using k20
  · intro i hi
    have hi3 : i < 3 := by simpa using hi
    show μ' (o.fr₀+i) = _
    rw [hhd i hi3, kmem]
    interval_cases i <;> simp [Function.update_apply, h2q3opx3Pol, h2q3opx3Ent, h2q3opx3Lt] <;> rfl
  · intro i h0 hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn3 : n < 3 := by exact_mod_cast hi
    apply hr34
    rw [krl]
    interval_cases n <;> simp
  · intro z hz
    apply hr34
    rw [krl]
    simp [hr2 hz]
  · intro y hy
    unfold h2q3opx3Pol h2q3opx3Lt at hy
    show μ' y = _
    rw [hsame y (Or.inr hy), kmem]
    simp only [Function.update_apply]
    split_ifs <;> first | omega | exact congrFun hm1 y

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY3Tail` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y3: the loop over the partitions and the record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}
  {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The loop over `τ`: `prow` for every partition. -/
theorem h2q3opx3_loop {A : H2Q3OPAddr} {c2 : ℕ} (hcls : H2Q3OPClsSpec C Q ps R c2 A P)
    (hprow : P[A.driver+2]? = some (h2q3opx3ProwBody A)) (o : H2Q3OPObj C x hp) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    (hS : Std lim) (hd : d+8 ≤ lim.depth) (hsp : o.fr₀+h2Q3OPCells R o ≤ lim.space)
    (hw : ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word) (σ : State) (r' : Set ℤ)
    (hmid : H2Q3OPMid R o mem live σ r') :
    IEnds lim P d (Stmt.for 22 (v 9) (.call (A.driver+2) [v 1, v 16, v 17, v 18, v 22, v 19, v 14] 23))
      σ r' (o.T*(o.NC*(c2*h2Q3OPClsW o R.Gr+20)+30)+10)
      fun σ' r'' => (∀ x, x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧
        H2Q3OPDone R o σ'.mem r'' (h2q3opx3Pol R o) (h2q3opx3Ent R o) (o.T*o.NC) ∧ r' ⊆ r'' ∧
        ∀ y, h2q3opx3Prot (h2q3opx3Pol R o) (h2q3opx3Ent R o) (h2q3opx3Ws R o)
          (h2q3opx3Pol R o+o.T*o.NC*o.F*2) (o.T*o.NC) (h2q3opx3Ws R o+o.F*(o.L+1)+4) y →
          σ'.mem y = σ.mem y := by
  obtain ⟨hF, -, hT, -, hcap, hpow, -⟩ := h2q3opx_atoms o hRec
  have hNC : 0 < o.NC := by omega
  have hcells := h2q3opx3_rec_le R o
  have hsw := hS.space_le
  obtain ⟨w1, w2, w3⟩ := h2q3opx3_word_nc (R := R) o hRec
  have hNw : (o.NC : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by nlinarith [w1] : o.NC ≤ h2Q3OPWord R x hp)) hw
  have hrec6 : h2q3opx3Ws R o+o.F*(o.L+1)+4 ≤ lim.space := by
    unfold h2q3opx3Rec at hcells; omega
  have hTW : o.T ≤ h2Q3OPWord R x hp :=
    le_trans (le_trans (Nat.le_mul_of_pos_right _ hNC) (Nat.le_mul_of_pos_right _ (by omega))) w3
  refine IEnds.for (i := 22) (hi := v 9)
    (fun j σ' r'' => (∀ x, x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧ σ'.loc 22 = j ∧
      H2Q3OPDone R o σ'.mem r'' (h2q3opx3Pol R o) (h2q3opx3Ent R o) (j*o.NC) ∧ r' ⊆ r'' ∧
      ∀ y, h2q3opx3Prot (h2q3opx3Pol R o) (h2q3opx3Ent R o) (h2q3opx3Ws R o)
        (h2q3opx3Pol R o+o.T*o.NC*o.F*2) (o.T*o.NC) (h2q3opx3Ws R o+o.F*(o.L+1)+4) y →
        σ'.mem y = σ.mem y) o.T (o.NC*(c2*h2Q3OPClsW o R.Gr+20)+19) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x h22 h23 => by simp [Function.update_apply, h22], by simp, by simpa using h2q3opx3_done_zero R o σ.mem r' _ _, subset_rfl, fun y _ => rfl⟩
  · rintro j σ' r'' hj hl ⟨h1, h22, h3, h4, h5⟩
    have hbel : ∀ z, z < o.fr₀ → σ'.mem z = mem z := fun z hz =>
      (h5 z (Or.inl (by unfold h2q3opx3Pol h2q3opx3Lt; omega))).trans (hmid.below z hz)
    have hRec' : o.Rec Q ps lim hn source plan b hb σ'.mem r'' :=
      h2q3opx3_rec_frame o hRec hbel (hmid.sub.trans h4)
    have hlits' : Seg σ'.mem (h2q3opx3Lt o) (h2Q3OPLits R) := hmid.lits.congr fun i hi =>
      h5 _ (Or.inl (by unfold h2q3opx3Pol h2q3opx3Lt; omega))
    have hld := h2q3_dense_mono h4 hmid.litsl
    have hpm := h2q3opx3_prow_meets (d := d+1) A hcls hprow o hn source plan b hb σ'.mem r''
      (h2q3opx3Lt o) (h2q3opx3Pol R o) (h2q3opx3Ent R o) (h2q3opx3Ws R o) ⟨j, hj⟩ hRec' hlits' hld
      (by unfold h2q3opx3Lt; omega) (by unfold h2q3opx3Pol; omega) (by unfold h2q3opx3Pol h2q3opx3Lt; omega)
      (by unfold h2q3opx3Ent; omega) (by unfold h2q3opx3Ws; omega) hrec6 hS (by omega) hw hNC h3 hNw
    refine IEnds.call (args := [v 1, v 16, v 17, v 18, v 22, v 19, v 14])
      (vals := [(o.r₀ : ℤ),(h2q3opx3Lt o : ℤ),(h2q3opx3Pol R o : ℤ),(h2q3opx3Ent R o : ℤ),(j : ℤ),
        (h2q3opx3Ws R o : ℤ),(o.NC : ℤ)]) hpm (fun e he => ?_) ?_ (fun e he => ?_) (by omega)
      (by simp [Expr.cost]; omega) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · have e1 := h1 1 (by omega) (by omega)
      have e16 := h1 16 (by omega) (by omega)
      have e17 := h1 17 (by omega) (by omega)
      have e18 := h1 18 (by omega) (by omega)
      have e19 := h1 19 (by omega) (by omega)
      have e14 := h1 14 (by omega) (by omega)
      simp [Expr.val, e1, e16, e17, e18, e19, e14, h22, hmid.l1, hmid.l16, hmid.l17, hmid.l18,
        hmid.l19, hmid.l14]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · rintro ret μ' r''' ⟨hdn, hl3, hpr⟩
      refine ⟨by simpa [Function.update_apply] using h22, fun x h22' h23' => ?_, by simp, ?_, h4.trans hl3, fun y hy => ?_⟩
      · simp [Function.update_apply, h22', h23']
        exact h1 x h22' h23'
      · show H2Q3OPDone R o μ' r''' _ _ _
        have e : (j+1)*o.NC = j*o.NC+o.NC := by ring
        rw [e]; exact hdn
      · show μ' y = _
        rw [hpr y hy]; exact h5 y hy
  · rintro σ' r'' hl ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, by simpa using h3, h4, h5⟩
  · rintro j σ' r'' hj hl ⟨h1, h2, h3, h4, h5⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, h1 9 (by omega) (by omega), hmid.l9]
  · exact le_trans (by exact_mod_cast (hTW)) hw
  · simp [Expr.cost]; nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY3Rest` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y3: the loop followed by the record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}
  {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The result of the driver. -/
def H2Q3OPFinal (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (R : H2Q3OPRule C F₀ L₀)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (o : H2Q3OPObj C x hp) (mem : ℕ → ℤ) (σ : State) (r : Set ℤ) : Prop :=
  ∃ rc : ℕ, σ.loc 0 = rc ∧ o.fr₀ ≤ rc ∧ rc+6 ≤ o.fr₀+h2Q3OPCells R o ∧
    σ.mem rc = ((rc+6 : ℕ) : ℤ) ∧ (rc : ℤ) ∈ r ∧ (∀ z < o.fr₀, σ.mem z = mem z) ∧
    H2Q3OPPost C Q ps R lim hn source plan b hb o σ.mem r rc (rc+6)

theorem h2q3opx3_done_mono (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {polTab entTab k : ℕ} (h : H2Q3OPDone R o mem live polTab entTab k)
    (hNC : 0 < o.NC) (hF : 0 < o.F) (hk : k ≤ o.T*o.NC)
    (hs : ∀ y, y < polTab+k*o.F*2 → mem' y = mem y) (he : ∀ y, y < entTab+k → entTab ≤ y → mem' y = mem y)
    (hl : live ⊆ live') : H2Q3OPDone R o mem' live' polTab entTab k := by
  intro τ code hc hlt
  obtain ⟨s1, s2, s3, s4⟩ := h τ code hc hlt
  have e1 : ((τ.val*o.NC+code)*o.F+o.F)*2 ≤ k*o.F*2 := by
    have := Nat.mul_le_mul_right o.F (show τ.val*o.NC+code+1 ≤ k by omega)
    nlinarith
  refine ⟨h2q3_dense_mono hl s1, h2q3_dense_mono hl s2, ?_, fun f => ?_⟩
  · rw [he _ (by omega) (by omega)]; exact s3
  · refine (s4 f).congr fun i hi => hs _ ?_
    have hf := f.isLt
    simp at hi
    have : ((τ.val*o.NC+code)*o.F+f.val)*2+2 ≤ ((τ.val*o.NC+code)*o.F+o.F)*2 := by omega
    omega

theorem h2q3opx3_rest {A : H2Q3OPAddr} {c2 : ℕ} (hcls : H2Q3OPClsSpec C Q ps R c2 A P)
    (hprow : P[A.driver+2]? = some (h2q3opx3ProwBody A)) (o : H2Q3OPObj C x hp) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    (hS : Std lim) (hd : d+8 ≤ lim.depth) (hsp : o.fr₀+h2Q3OPCells R o ≤ lim.space)
    (hw : ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word) (σ : State) (r' : Set ℤ)
    (hmid : H2Q3OPMid R o mem live σ r') :
    IEnds lim P d (Stmt.for 22 (v 9) (.call (A.driver+2) [v 1, v 16, v 17, v 18, v 22, v 19, v 14] 23) ;;
      h2q3opx3Fin) σ r' (o.T*(o.NC*(c2*h2Q3OPClsW o R.Gr+20)+30)+300)
      (H2Q3OPFinal C Q ps R lim hn source plan b hb o mem) := by
  have hcells := h2q3opx3_rec_le R o
  obtain ⟨hF, -, hT, -, hcap, hpow, -⟩ := h2q3opx_atoms o hRec
  have hNC : 0 < o.NC := by omega
  refine IEnds.seq (o.T*(o.NC*(c2*h2Q3OPClsW o R.Gr+20)+30)+10)
    (h2q3opx3_loop hcls hprow o hn source plan b hb mem live hRec hS hd hsp hw σ r' hmid) ?_ (by omega)
  rintro σ1 r1 ⟨hl1, hdone, hsub, hprot⟩
  have hfin := h2q3opx3Fin_run (lim := lim) (P := P) (d := d) (σ := σ1) (r := r1)
    (rc := h2q3opx3Rec R o) (rd := o.rd) (cat := o.cat) (sh := o.sh) (pre := o.pre) (pol := o.fr₀) hS
    (by rw [hl1 20 (by omega) (by omega)]; exact hmid.l20) (by rw [hl1 3 (by omega) (by omega)]; exact hmid.l3)
    (by rw [hl1 4 (by omega) (by omega)]; exact hmid.l4) (by rw [hl1 5 (by omega) (by omega)]; exact hmid.l5)
    (by rw [hl1 6 (by omega) (by omega)]; exact hmid.l6) (by rw [hl1 15 (by omega) (by omega)]; exact hmid.l15)
    (by omega)
  refine (hfin.mono (by omega) ?_)
  rintro σ2 r2 ⟨f0, fsame, fseg, fsub, flive⟩
  have hbel : ∀ z, z < o.fr₀ → σ2.mem z = mem z := fun z hz =>
    (fsame z (Or.inl (by unfold h2q3opx3Rec h2q3opx3Ws h2q3opx3Ent h2q3opx3Pol h2q3opx3Lt; omega))).trans
    ((hprot z (Or.inl (by unfold h2q3opx3Pol h2q3opx3Lt; omega))).trans (hmid.below z hz))
  refine ⟨h2q3opx3Rec R o, f0, ?_, hcells, ?_, ?_, hbel, ?_⟩
  · unfold h2q3opx3Rec h2q3opx3Ws h2q3opx3Ent h2q3opx3Pol h2q3opx3Lt; omega
  · have := fseg 0 (by simp); simpa using this
  · have := flive 0 (by norm_num); simpa using this
  · have hrc : h2q3opx3Ent R o+o.T*o.NC ≤ h2q3opx3Rec R o := by
      unfold h2q3opx3Rec h2q3opx3Ws; omega
    refine h2q3opx3_post (R := R) o hRec (polTab := h2q3opx3Pol R o) (entTab := h2q3opx3Ent R o)
      (rc := h2q3opx3Rec R o) hbel (hmid.sub.trans (hsub.trans fsub)) ?_
      (h2q3_dense_mono (hsub.trans fsub) hmid.hdrl) (by unfold h2q3opx3Pol h2q3opx3Lt; omega)
      (by unfold h2q3opx3Ent; omega) (by unfold h2q3opx3Ent h2q3opx3Pol h2q3opx3Lt at *; omega) ?_ fseg ?_
    · intro i hi
      have hi3 : i < 3 := by simpa using hi
      rw [fsame _ (Or.inl (by unfold h2q3opx3Rec h2q3opx3Ws h2q3opx3Ent h2q3opx3Pol h2q3opx3Lt; omega)),
        hprot _ (Or.inl (by unfold h2q3opx3Pol h2q3opx3Lt; omega))]
      exact hmid.hdr i hi
    · refine h2q3opx3_done_mono R o hdone hNC hF le_rfl (fun y hy => ?_) (fun y hy _ => ?_) fsub
      · exact fsame y (Or.inl (by
          have hEd : h2q3opx3Ent R o = h2q3opx3Pol R o+o.T*o.NC*o.F*2 := rfl
          omega))
      · exact fsame y (Or.inl (by omega))
    · intro i h0 hi
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have := flive n (by exact_mod_cast hi)
      simpa using this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY3Done` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y3: the driver (`h2q3op_y3_driver_done`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

theorem h2q3opx3_time (T NC K len N c1 c2 : ℕ) (hT : 1 ≤ T) (hNC : 1 ≤ NC) :
    c1*(len+1)+14*N+1200+(T*(NC*(c2*K+20)+30)+300) ≤
      (c1+c2+1600)*(T*NC*(K+1)+len+N+1+1) := by
  have h1 : 1 ≤ T*NC := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : T ≤ T*NC := Nat.le_mul_of_pos_right _ hNC
  have h3 : T*NC*(c2*K) ≤ c2*(T*NC*(K+1)) := by nlinarith [Nat.zero_le (c2*(T*NC))]
  nlinarith [Nat.zero_le (c1*(len+1)), Nat.zero_le (T*NC*K), Nat.zero_le (c1*(T*NC*(K+1))),
    Nat.zero_le (c2*len), Nat.zero_le (c1*N), Nat.zero_le (c2*N), Nat.zero_le (c1*len), Nat.zero_le (c2*(T*NC*(K+1))),
    Nat.zero_le (c1+c2)]

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}

/-- The driver part. -/
def h2q3opx3Part (c1 c2 : ℕ) :
    H2Q3OPPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3OPLitsSpec c1 (h2Q3OPLits R) A P ∧ H2Q3OPClsSpec C Q ps R c2 A P)
      (H2Q3OPDriverSpec C Q ps R (c1+c2+1600)) where
  lib A := [h2q3opx3Body A (h2Q3OPLits R).length, h2q3opx2PowBody, h2q3opx3ProwBody A]
  len := 3
  hlen _ := rfl
  ent _ := 0
  spec A P base h hI hNeed := by
    obtain ⟨hlits, hcls⟩ := hNeed
    have hb : A.driver = base := by simpa using h 0
    have hP0 : P[A.driver]? = some (h2q3opx3Body A (h2Q3OPLits R).length) := by
      rw [hb]; simpa using hI 0 (by simp)
    have hP1 : P[A.driver+1]? = some h2q3opx2PowBody := by
      rw [hb]; simpa using hI 1 (by simp)
    have hP2 : P[A.driver+2]? = some (h2q3opx3ProwBody A) := by
      rw [hb]; simpa using hI 2 (by simp)
    intro lim d x _ hp hn source plan b hb' mem live o hRec hS hd hsp hw
    refine ⟨_, hP0, ?_⟩
    have hmain := h2q3opx3_pre (R := R) hlits hP1 o hn source plan b hb' mem live hRec hS hd hsp hw
      (REST := Stmt.for 22 (v 9) (.call (A.driver+2) [v 1, v 16, v 17, v 18, v 22, v 19, v 14] 23) ;;
        h2q3opx3Fin)
      (T5 := o.T*(o.NC*(c2*h2Q3OPClsW o R.Gr+20)+30)+300) (Qf := H2Q3OPFinal C Q ps R lim hn source plan b hb' o mem)
      (fun σ r' hmid => h2q3opx3_rest hcls hP2 o hn source plan b hb' mem live hRec hS hd hsp hw σ r' hmid)
    obtain ⟨hF, -, hT, -, hcap, hpow, -⟩ := h2q3opx_atoms o hRec
    obtain ⟨σ', t, r', hexec, ht, rc, h0, hrc1, hrc2, hrc3, hrc4, hrc5, hrc6⟩ := hmain
    refine ⟨σ', t, r', rc, ?_, hexec, h0, hrc1, hrc2, hrc3, hrc4, hrc5, hrc6⟩
    refine le_trans ht ?_
    have := h2q3opx3_time o.T o.NC (h2Q3OPClsW o R.Gr) (h2Q3OPLits R).length (o.F*(o.L+1)) c1 c2 hT
      (by omega)
    unfold h2Q3OPWork
    refine le_trans this (Nat.mul_le_mul_left _ ?_)
    nlinarith

theorem h2q3op_y3_driver_done : type_of% @h2q3op_y3_driver :=
  fun C Q ps F₀ L₀ R c1 c2 => ⟨c1+c2+1600, ⟨h2q3opx3Part c1 c2⟩⟩

end

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3op_y3_driver_done

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the arithmetic of the key
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- One counting step: `min j (a/h) + [(j+1)h ≤ a] = min (j+1) (a/h)`. -/
theorem h2q3opx2_count_step (j a h : ℕ) (hh : 0 < h) :
    min j (a/h) + (if (j+1)*h ≤ a then 1 else 0) = min (j+1) (a/h) := by
  have : (j+1)*h ≤ a ↔ j+1 ≤ a/h := (Nat.le_div_iff_mul_le hh).symm
  by_cases hc : (j+1)*h ≤ a
  · have := this.mp hc
    rw [if_pos hc]; omega
  · have := mt this.mpr hc
    rw [if_neg hc]; omega

/-- The key term at flat position `i`. -/
def h2q3opx2Term (Gr L : ℕ) (dg : ℕ → ℕ) (gh : ℕ → ℕ) (i : ℕ) : ℕ :=
  min Gr (dg i*Gr/gh (i/(L+1)))*(Gr+1)^i

/-- The key prefix sum. -/
def h2q3opx2KeyPre (Gr L : ℕ) (dg : ℕ → ℕ) (gh : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, h2q3opx2Term Gr L dg gh i

theorem h2q3opx2_key_lt (Gr L : ℕ) (dg : ℕ → ℕ) (gh : ℕ → ℕ) (m : ℕ) :
    h2q3opx2KeyPre Gr L dg gh m < (Gr+1)^m := by
  induction m with
  | zero => simp [h2q3opx2KeyPre]
  | succ m ih =>
    have e : h2q3opx2KeyPre Gr L dg gh (m+1) = h2q3opx2KeyPre Gr L dg gh m + h2q3opx2Term Gr L dg gh m :=
      Finset.sum_range_succ _ _
    have : min Gr (dg m*Gr/gh (m/(L+1))) ≤ Gr := min_le_left _ _
    have h2 := Nat.mul_le_mul_right ((Gr+1)^m) this
    rw [e, pow_succ]
    unfold h2q3opx2Term
    nlinarith

theorem h2q3opx2_sum_fin (F L : ℕ) (g : ℕ → ℕ) :
    ∑ f : Fin F, ∑ d : Fin (L+1), g (f.val*(L+1)+d.val) = ∑ i ∈ Finset.range (F*(L+1)), g i := by
  induction F with
  | zero => simp
  | succ F ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun d => g (F*(L+1)+d)) (L+1)

/-- The grid cell is the key prefix sum. -/
theorem h2q3opx2_key_eq {F : ℕ} (Gr : ℕ) (fam : Mix.UnitFam F) (c : fam.Cls) :
    h2Q3OPKey Gr fam c = h2q3opx2KeyPre Gr fam.L
      (fun i => if h : i/(fam.L+1) < F then (c ⟨i/(fam.L+1),h⟩ ⟨i%(fam.L+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : ℕ) else 0)
      (fun f => if h : f < F then (fam.U ⟨f,h⟩).h else 0) (F*(fam.L+1)) := by
  unfold h2Q3OPKey h2q3opx2KeyPre
  rw [← h2q3opx2_sum_fin]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun d _ => ?_
  unfold h2q3opx2Term
  have h1 : (f.val*(fam.L+1)+d.val)/(fam.L+1) = f.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt d.isLt]; simp
  have h2 : (f.val*(fam.L+1)+d.val)%(fam.L+1) = d.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.isLt]
  have hf : f.val < F := f.isLt
  have e1 : (if h : (f.val*(fam.L+1)+d.val)/(fam.L+1) < F then
      (c ⟨(f.val*(fam.L+1)+d.val)/(fam.L+1),h⟩ ⟨(f.val*(fam.L+1)+d.val)%(fam.L+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : ℕ) else 0)
      = (c f d : ℕ) := by
    rw [dif_pos (by rw [h1]; exact hf)]
    have key : ∀ (a : Fin F) (b : Fin (fam.L+1)), a = f → b = d → (c a b : ℕ) = c f d := by
      rintro _ _ rfl rfl; rfl
    exact key _ _ (Fin.ext h1) (Fin.ext h2)
  beta_reduce
  rw [e1]
  simp only [h1, dif_pos hf, Fin.eta]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Lits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: indexing the literal tables
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3opx2_flatMap_get {α β : Type} (g : α → List β) (m : ℕ) (hg : ∀ a, (g a).length = m) :
    ∀ (l : List α) (i j : ℕ) (hi : i < l.length) (hj : j < m),
      ∃ h : i*m+j < (l.flatMap g).length, (l.flatMap g)[i*m+j] = (g l[i])[j]'(by rw [hg]; exact hj)
  | [], i, j, hi, hj => by simp at hi
  | a :: l, i, j, hi, hj => by
    cases i with
    | zero =>
      have hlen : j < (g a).length := by rw [hg]; exact hj
      refine ⟨by simp only [List.flatMap_cons, List.length_append]; omega, ?_⟩
      simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left hlen]
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      obtain ⟨h, e⟩ := h2q3opx2_flatMap_get g m hg l i j hi' hj
      have hl : (g a).length = m := hg a
      have hsub : (i+1)*m+j = (g a).length + (i*m+j) := by rw [hl]; ring
      refine ⟨by simp only [List.flatMap_cons, List.length_append]; omega, ?_⟩
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by omega)]
      simp only [hsub]
      simpa [hl] using e

variable {C : MixCert} {F₀ L₀ : ℕ}

theorem h2q3opx2_lits_sel (R : H2Q3OPRule C F₀ L₀) (k : ℕ) (hk : k < h2Q3OPS R) (f : Fin F₀) (e : Fin 2) :
    ∃ h : (k*F₀+f.val)*2+e.val < (h2Q3OPLits R).length,
      (h2Q3OPLits R)[(k*F₀+f.val)*2+e.val] =
        (if e.val = 0 then ((R.selT k f).1.val : ℤ) else ((R.selT k f).2.val : ℤ)) := by
  set g : ℕ → List ℤ := fun k => (List.finRange F₀).flatMap fun f =>
    [((R.selT k f).1.val : ℤ),((R.selT k f).2.val : ℤ)] with hg
  have hin : ∀ k, (g k).length = 2*F₀ := by
    intro k; simp [hg, List.length_flatMap]; ring
  have hrk : k < (List.range (h2Q3OPS R)).length := by simpa using hk
  have hj : f.val*2+e.val < 2*F₀ := by have := f.isLt; have := e.isLt; omega
  obtain ⟨h1, e1⟩ := h2q3opx2_flatMap_get g (2*F₀) hin (List.range (h2Q3OPS R)) k (f.val*2+e.val) hrk hj
  have hrf : f.val < (List.finRange F₀).length := by simpa using f.isLt
  obtain ⟨h2, e2⟩ := h2q3opx2_flatMap_get (fun f : Fin F₀ => [((R.selT k f).1.val : ℤ),((R.selT k f).2.val : ℤ)])
    2 (fun _ => rfl) (List.finRange F₀) f.val e.val hrf e.isLt
  have idx : (k*F₀+f.val)*2+e.val = k*(2*F₀)+(f.val*2+e.val) := by ring
  have hlen : (k*F₀+f.val)*2+e.val < ((List.range (h2Q3OPS R)).flatMap g).length := by rw [idx]; exact h1
  refine ⟨by unfold h2Q3OPLits; rw [List.length_append]; exact Nat.lt_add_right _ hlen, ?_⟩
  unfold h2Q3OPLits
  rw [List.getElem_append_left hlen]
  simp only [idx]
  rw [e1]
  simp only [List.getElem_range, List.getElem_finRange]
  simp only [hg]
  rw [e2]
  have hf : (List.finRange F₀)[f.val] = f := by simp [List.getElem_finRange]
  fin_cases e
  · simp [hf]
  · simp
    rw [hf]

theorem h2q3opx2_lits_ent (R : H2Q3OPRule C F₀ L₀) (k : ℕ) (hk : k < h2Q3OPS R) :
    ∃ h : 2*F₀*h2Q3OPS R+k < (h2Q3OPLits R).length,
      (h2Q3OPLits R)[2*F₀*h2Q3OPS R+k] = (R.entT k : ℤ) := by
  have hl : ((List.range (h2Q3OPS R)).flatMap (fun k => (List.finRange F₀).flatMap fun f =>
      [((R.selT k f).1.val : ℤ),((R.selT k f).2.val : ℤ)])).length = 2*F₀*h2Q3OPS R := by
    simp [List.length_flatMap]; ring
  refine ⟨by unfold h2Q3OPLits; simp only [List.length_append, hl, List.length_map, List.length_range]; omega, ?_⟩
  unfold h2Q3OPLits
  rw [List.getElem_append_right (by omega)]
  simp [hl]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Q` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the quotient digit `min Gr (a/h)` by counting
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- `q := min Gr (a/h)` with `h` in `19`, `a` in `21`, `q` in `22`, counter `23`. -/
def h2q3opx2QBody (Gr : ℕ) : Stmt :=
  .set 22 (k 0) ;; .ite (k 0 <' v 19) (Stmt.for 23 (k Gr)
    (.ite (v 21 <' (v 23 +' k 1) *' v 19) .skip (.set 22 (v 22 +' k 1)))) .skip

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3opx2_q_ends {σ : State} {r : Set ℤ} {Gr h a : ℕ} (hS : Std lim)
    (h19 : σ.loc 19 = h) (h21 : σ.loc 21 = a) (hG : (Gr:ℤ) ≤ lim.word)
    (hGh : ((Gr+1)*h : ℕ) ≤ lim.word) :
    IEnds lim P d (h2q3opx2QBody Gr) σ r (30*Gr+60)
      (fun σ' r' => σ'.loc 22 = ((min Gr (a/h) : ℕ) : ℤ) ∧
        (∀ x, x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r) := by
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hG
  refine IEnds.hset (z := 0) ⟨by simpa using hw0, rfl, trivial⟩ (by simp [Expr.cost]) (by omega) ?_
  set σ1 : State := { σ with loc := Function.update σ.loc 22 0 } with hσ1
  have l19 : σ1.loc 19 = h := by simp [hσ1, Function.update_apply, h19]
  have l22 : σ1.loc 22 = 0 := by simp [hσ1]
  refine IEnds.hiteLt (T := 30*Gr+60-12) (za := 0) (zb := h) (ESR.const (n := 0) (by simpa using hw0))
    (ESR.var l19) (fun hc => ?_) (fun hc => ?_) (by simp [Expr.cost])
  · have hh : 0 < h := by exact_mod_cast hc
    refine IEnds.mono (IEnds.for (i := 23) (hi := k Gr) (σ := σ1) (r := r) (lim := lim) (P := P) (d := d) (T := 28*Gr+6)
      (Q := fun σ' r' => σ'.loc 22 = ((min Gr (a/h) : ℕ) : ℤ) ∧
        (∀ x, x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r)
      (fun j σ' r' => σ'.loc 22 = ((min j (a/h) : ℕ) : ℤ) ∧
        (∀ x, x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r) Gr 20 ?_ ?_ ?_ ?_ hG (by simp [Expr.cost]; omega))
      (by simp [Expr.cost]; omega) (fun σ' r' hh' => hh')
    · refine ⟨by simp [hσ1], fun x h1 h2 => by simp [hσ1, Function.update_apply, h1, h2], rfl, rfl⟩
    · rintro j σ2 r2 hj hl ⟨i22, io, im, ir⟩
      have a19 : σ2.loc 19 = h := by rw [io 19 (by omega) (by omega), h19]
      have a21 : σ2.loc 21 = a := by rw [io 21 (by omega) (by omega), h21]
      have a23 : σ2.loc 23 = j := hl
      have hjh : (j+1)*h ≤ (Gr+1)*h := Nat.mul_le_mul_right _ (by omega)
      have hjw : (((j+1)*h : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.mpr hjh) hGh
      have ea : ESR lim σ2 r2 (v 21) a := ESR.var (by simpa using a21)
      have eb : ESR lim σ2 r2 ((v 23 +' k 1) *' v 19) (((j+1)*h : ℕ) : ℤ) :=
        ESR.mulN (ESR.addN (ESR.var (by simpa using a23)) (ESR.const (n := 1) (by omega))
          (by have : (((j+1 : ℕ)) : ℤ) ≤ ((Gr+1)*h : ℕ) := by exact_mod_cast (by nlinarith : j+1 ≤ (Gr+1)*h)
              exact le_trans this hGh)) (ESR.var a19) hjw
      refine IEnds.hiteLt (T := 20) ea eb (fun hc2 => ?_) (fun hc2 => ?_) (by simp [Expr.cost])
      · refine IEnds.skip ?_
        have hc2' : a < (j+1)*h := by exact_mod_cast hc2
        have : min (j+1) (a/h) = min j (a/h) := by
          have : ¬ (j+1 ≤ a/h) := fun h' => by have := (Nat.le_div_iff_mul_le hh).mp h'; omega
          omega
        refine ⟨a23, ?_, fun x h1 h2 => ?_, im, ir⟩
        · simpa [Function.update_apply, this] using i22
        · simp [Function.update_apply, h2, io x h1 h2]
      · have hc2' : ¬ a < (j+1)*h := by exact_mod_cast hc2
        have hstep := h2q3opx2_count_step j a h hh
        rw [if_pos (by omega)] at hstep
        have e22 : ESR lim σ2 r2 (v 22 +' k 1) (((min j (a/h) + 1 : ℕ)) : ℤ) :=
          ESR.addN (ESR.var (by rw [i22])) (ESR.const (n := 1) (by omega))
            (by have : min j (a/h) + 1 ≤ Gr + 1 := by
                  have := min_le_left j (a/h); omega
                have : min j (a/h) + 1 ≤ (Gr+1)*h := by nlinarith
                exact le_trans (Nat.cast_le.mpr this) hGh)
        refine IEnds.hset_last e22 (by simp [Expr.cost]) ?_
        refine ⟨by simp [Function.update_apply, a23], ?_, fun x h1 h2 => ?_, im, ir⟩
        · simp [Function.update_apply, a23, hstep]
        · simp [Function.update_apply, h1, h2, io x h1 h2]
    · rintro σ2 r2 h23 ⟨i22, io, im, ir⟩
      exact ⟨i22, io, im, ir⟩
    · rintro j σ2 r2 hj hl ⟨i22, io, im, ir⟩
      exact ⟨by simpa using hG, by simp [Expr.val, hl], trivial⟩
  · refine IEnds.mono (IEnds.skip (Q := fun σ' r' => σ'.loc 22 = ((min Gr (a/h) : ℕ) : ℤ) ∧
        (∀ x, x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r) ?_) (Nat.zero_le _) (fun _ _ h => h)
    have hh : h = 0 := by
      have : ¬ (0:ℤ) < h := hc
      omega
    subst hh
    refine ⟨by simp [hσ1], fun x h1 h2 => by simp [hσ1, Function.update_apply, h1], rfl, rfl⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Row` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: one row of the key (the digits of one unit)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The body of one digit: `a = dg·Gr`, `q = min Gr (a/h)`, `key += q·pw`, `pw *= Gr+1`.
Registers: `6` ws, `10` L, `16` key, `17` pw, `18` f, `19` h, `20` e. -/
def h2q3opx2DBody (Gr : ℕ) : Stmt :=
  .set 21 (M (((v 6 +' k 4) +' (v 18 *' (v 10 +' k 1))) +' v 20) *' k Gr) ;; h2q3opx2QBody Gr ;;
  .set 16 (v 16 +' v 22 *' v 17) ;; .set 17 (v 17 *' k (Gr+1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.eset {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {z : ℤ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThen z he.1 he.2.1 he.2.2 hT h

theorem h2q3opx2_dbody {σ : State} {r : Set ℤ} {Gr h a key pw ws L f e : ℕ} (hS : Std lim)
    (l6 : σ.loc 6 = ws) (l10 : σ.loc 10 = L) (l16 : σ.loc 16 = key) (l17 : σ.loc 17 = pw)
    (l18 : σ.loc 18 = f) (l19 : σ.loc 19 = h) (l20 : σ.loc 20 = e)
    (hae : ws+4+(f*(L+1)+e) < lim.space) (hm : σ.mem (ws+4+(f*(L+1)+e)) = a) (hl : ((ws+4+(f*(L+1)+e) : ℕ) : ℤ) ∈ r)
    (hG : (Gr:ℤ) ≤ lim.word) (hG1 : ((Gr+1 : ℕ) : ℤ) ≤ lim.word) (hGh : (((Gr+1)*h : ℕ) : ℤ) ≤ lim.word)
    (haG : ((a*Gr : ℕ) : ℤ) ≤ lim.word) (hpw : ((pw*(Gr+1) : ℕ) : ℤ) ≤ lim.word)
    (hk : ((key+min Gr (a*Gr/h)*pw : ℕ) : ℤ) ≤ lim.word) (hL : ((L+1 : ℕ) : ℤ) ≤ lim.word)
    (hfL : ((f*(L+1) : ℕ) : ℤ) ≤ lim.word) (hws : ((ws+4 : ℕ) : ℤ) ≤ lim.word)
    (hws2 : ((ws+4+f*(L+1) : ℕ) : ℤ) ≤ lim.word) (hspw : (lim.space : ℤ) ≤ lim.word)
    (hqp : ((min Gr (a*Gr/h)*pw : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3opx2DBody Gr) σ r (30*Gr+120)
      (fun σ' r' => σ'.loc 16 = ((key+min Gr (a*Gr/h)*pw : ℕ) : ℤ) ∧ σ'.loc 17 = ((pw*(Gr+1) : ℕ) : ℤ) ∧
        (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 21 → x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r) := by
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hG
  have e6 : ESR lim σ r (v 6 +' k 4) ((ws+4 : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by simpa using l6)) (ESR.const (n := 4) (by omega)) hws
  have e18 : ESR lim σ r (v 18 *' (v 10 +' k 1)) ((f*(L+1) : ℕ) : ℤ) :=
    ESR.mulN (ESR.var (by simpa using l18)) (ESR.addN (ESR.var (by simpa using l10)) (ESR.const (n := 1) (by omega)) hL) hfL
  have e3 : ESR lim σ r (((v 6 +' k 4) +' (v 18 *' (v 10 +' k 1))) +' v 20) ((ws+4+f*(L+1)+e : ℕ) : ℤ) :=
    ESR.addN (ESR.addN e6 e18 hws2) (ESR.var (by simpa using l20)) (by
      have : ws+4+f*(L+1)+e ≤ lim.space := by omega
      exact le_trans (Nat.cast_le.mpr this) hspw)
  have eld : ESR lim σ r (M (((v 6 +' k 4) +' (v 18 *' (v 10 +' k 1))) +' v 20)) (a : ℤ) :=
    ESR.load e3 (by omega) (by rw [show ws+4+f*(L+1)+e = ws+4+(f*(L+1)+e) by ring]; exact hm)
      (by rw [show ws+4+f*(L+1)+e = ws+4+(f*(L+1)+e) by ring]; exact hl)
  have e21 : ESR lim σ r (M (((v 6 +' k 4) +' (v 18 *' (v 10 +' k 1))) +' v 20) *' k Gr) ((a*Gr : ℕ) : ℤ) := by
    have := ESR.mulN (a := M (((v 6 +' k 4) +' (v 18 *' (v 10 +' k 1))) +' v 20)) (b := k Gr) (za := a) (zb := Gr)
      (by simpa using eld) (ESR.const (by exact_mod_cast hG)) haG
    simpa using this
  refine IEnds.eset e21 (by simp [Expr.cost]) ?_
  set σ1 : State := { σ with loc := Function.update σ.loc 21 ((a*Gr : ℕ) : ℤ) } with hσ1
  have m19 : σ1.loc 19 = h := by simp [hσ1, Function.update_apply, l19]
  have m21 : σ1.loc 21 = ((a*Gr : ℕ) : ℤ) := by simp [hσ1]
  refine IEnds.seq (30*Gr+60) (IEnds.mono (h2q3opx2_q_ends (lim := lim) (P := P) (d := d) (σ := σ1) (r := r)
    (Gr := Gr) (h := h) (a := a*Gr) hS m19 m21 hG hGh) (by omega) (fun _ _ h => h)) ?_ (by simp [Expr.cost])
  rintro σ2 r2 ⟨q22, io, im, ir⟩
  have n16 : σ2.loc 16 = key := by rw [io 16 (by omega) (by omega)]; simp [hσ1, Function.update_apply, l16]
  have n17 : σ2.loc 17 = pw := by rw [io 17 (by omega) (by omega)]; simp [hσ1, Function.update_apply, l17]
  have e16 : ESR lim σ2 r2 (v 16 +' v 22 *' v 17) ((key+min Gr (a*Gr/h)*pw : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by simpa using n16)) (ESR.mulN (ESR.var (by simpa using q22)) (ESR.var (by simpa using n17)) hqp) hk
  refine IEnds.eset e16 (by simp [Expr.cost]) ?_
  set σ3 : State := { σ2 with loc := Function.update σ2.loc 16 ((key+min Gr (a*Gr/h)*pw : ℕ) : ℤ) } with hσ3
  have n17' : σ3.loc 17 = pw := by simp [hσ3, Function.update_apply, n17]
  have e17 : ESR lim σ3 r2 (v 17 *' k (Gr+1)) ((pw*(Gr+1) : ℕ) : ℤ) :=
    ESR.mulN (ESR.var (by simpa using n17')) (ESR.const hG1) hpw
  refine IEnds.hset_last e17 (by simp [Expr.cost]) ?_
  refine ⟨by simp [hσ3, Function.update_apply], by simp, fun x h1 h2 h3 h4 h5 => ?_, ?_, ir⟩
  · simp only [hσ3, Function.update_apply, if_neg h1, if_neg h2]
    rw [io x h4 h5]; simp [hσ1, Function.update_apply, h3]
  · simp [hσ3, hσ1, im]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Rows` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the key over all digits
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The row `f`: set `19 := h_f` then the digits of the row. -/
def h2q3opx2RBody (Gr : ℕ) : Stmt :=
  .set 19 (M (v 12 +' (v 4 *' v 9 +' v 18) *' (v 10 +' k 2))) ;;
  Stmt.for 20 (v 10 +' k 1) (h2q3opx2DBody Gr)

/-- The key program. -/
def h2q3opx2KBody (Gr : ℕ) : Stmt :=
  .set 16 (k 0) ;; .set 17 (k 1) ;; Stmt.for 18 (v 9) (h2q3opx2RBody Gr)

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The data of the digits and the heads. -/
structure H2Q3OPKeyEnv (lim : Limits) (Gr F L ws : ℕ) (dg gh : ℕ → ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (Bg : ℕ) : Prop where
  hdig : ∀ i < F*(L+1), μ (ws+4+i) = dg i ∧ ((ws+4+i : ℕ) : ℤ) ∈ r
  hsp : ws+4+F*(L+1) ≤ lim.space
  sp : lim.space ≤ Bg
  bw : (Bg : ℤ) ≤ lim.word
  pw : (Gr+1)^(F*(L+1)) ≤ Bg
  g1 : Gr+1 ≤ Bg
  dgG : ∀ i < F*(L+1), dg i*Gr ≤ Bg
  ghG : ∀ f < F, (Gr+1)*gh f ≤ Bg
  L1 : L+1 ≤ Bg
  L2 : L+2 ≤ Bg

theorem h2q3opx2_rbody {σ : State} {r : Set ℤ} {Gr F L ws f h : ℕ} {dg gh : ℕ → ℕ} {Bg : ℕ} (hS : Std lim)
    (env : H2Q3OPKeyEnv lim Gr F L ws dg gh σ.mem r Bg) (hf : f < F)
    (l6 : σ.loc 6 = ws) (l10 : σ.loc 10 = L) (l16 : σ.loc 16 = h2q3opx2KeyPre Gr L dg gh (f*(L+1)))
    (l17 : σ.loc 17 = ((Gr+1)^(f*(L+1)) : ℕ)) (l18 : σ.loc 18 = f) (l19 : σ.loc 19 = gh f) :
    IEnds lim P d (Stmt.for 20 (v 10 +' k 1) (h2q3opx2DBody Gr)) σ r ((L+1)*(30*Gr+140)+20)
      (fun σ' r' => σ'.loc 16 = ((h2q3opx2KeyPre Gr L dg gh (f*(L+1)+(L+1)) : ℕ) : ℤ) ∧
        σ'.loc 17 = (((Gr+1)^(f*(L+1)+(L+1)) : ℕ) : ℤ) ∧
        (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧
        σ'.mem = σ.mem ∧ r' = r) := by
  have hB : ∀ z : ℕ, z ≤ Bg → (z : ℤ) ≤ lim.word := fun z hz => le_trans (Nat.cast_le.mpr hz) env.bw
  have hN : (f+1)*(L+1) ≤ F*(L+1) := Nat.mul_le_mul_right _ hf
  refine IEnds.for (i := 20) (hi := v 10 +' k 1) (σ := σ) (r := r) (lim := lim) (P := P) (d := d)
    (fun e σ' r' => σ'.loc 16 = ((h2q3opx2KeyPre Gr L dg gh (f*(L+1)+e) : ℕ) : ℤ) ∧
      σ'.loc 17 = (((Gr+1)^(f*(L+1)+e) : ℕ) : ℤ) ∧
      (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧
      σ'.mem = σ.mem ∧ r' = r) (L+1) (30*Gr+130) ?_ ?_ ?_ ?_ (hB _ env.L1) (by simp [Expr.cost]; nlinarith [Nat.zero_le (L+1)])
  · exact ⟨by simpa using l16, by simpa using l17, fun x h1 h2 h3 h4 h5 h6 => by simp [Function.update_apply, h3], rfl, rfl⟩
  · rintro e σ2 r2 he hl ⟨i16, i17, io, im, ir⟩
    have a6 : σ2.loc 6 = ws := by rw [io 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l6]
    have a10 : σ2.loc 10 = L := by rw [io 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l10]
    have a18 : σ2.loc 18 = f := by rw [io 18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l18]
    have a19 : σ2.loc 19 = gh f := by rw [io 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l19]
    have hi : f*(L+1)+e < F*(L+1) := by nlinarith
    obtain ⟨hdm, hdl⟩ := env.hdig _ hi
    have hq := h2q3opx2_key_lt Gr L dg gh (f*(L+1)+e+1)
    have hpw1 : (Gr+1)^(f*(L+1)+e+1) ≤ Bg :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) env.pw
    have hstep : h2q3opx2KeyPre Gr L dg gh (f*(L+1)+e+1) =
        h2q3opx2KeyPre Gr L dg gh (f*(L+1)+e) + min Gr (dg (f*(L+1)+e)*Gr/gh f)*(Gr+1)^(f*(L+1)+e) := by
      unfold h2q3opx2KeyPre
      rw [Finset.sum_range_succ]
      unfold h2q3opx2Term
      have : (f*(L+1)+e)/(L+1) = f := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (by omega)]; simp
      rw [this]
    have hFs : ws+4+F*(L+1) ≤ lim.space := env.hsp
    have hsB : lim.space ≤ Bg := env.sp
    have p1 : f*(L+1) ≤ Bg := by omega
    have p2 : ws+4 ≤ Bg := by omega
    have p3 : ws+4+f*(L+1) ≤ Bg := by omega
    have hkB : h2q3opx2KeyPre Gr L dg gh (f*(L+1)+e) + min Gr (dg (f*(L+1)+e)*Gr/gh f)*(Gr+1)^(f*(L+1)+e) ≤ Bg := by
      rw [← hstep]; exact le_trans hq.le hpw1
    have hdb := h2q3opx2_dbody (lim := lim) (P := P) (d := d) (σ := σ2) (r := r2) (Gr := Gr) (h := gh f)
      (a := dg (f*(L+1)+e)) (key := h2q3opx2KeyPre Gr L dg gh (f*(L+1)+e)) (pw := (Gr+1)^(f*(L+1)+e))
      (ws := ws) (L := L) (f := f) (e := e) hS a6 a10 (by rw [i16]) (by rw [i17]) a18 a19 hl
      (lt_of_lt_of_le (Nat.add_lt_add_left hi _ : ws+4+(f*(L+1)+e) < ws+4+F*(L+1)) env.hsp) (by rw [im]; exact hdm) (by rw [ir]; exact hdl) (hB _ (by have := env.g1; omega)) (hB _ env.g1)
      (hB _ (env.ghG f hf)) (hB _ (env.dgG _ hi)) (hB _ (by rw [← pow_succ]; exact hpw1))
      (hB _ (by rw [← hstep]; exact le_trans hq.le hpw1)) (hB _ env.L1) (hB _ p1)
      (hB _ p2) (hB _ p3) (hB _ env.sp)
      (hB _ (by omega))
    refine hdb.mono (by omega) ?_
    rintro σ3 r3 ⟨j16, j17, jo, jm, jr⟩
    have e1 : f*(L+1)+(e+1) = f*(L+1)+e+1 := by ring
    have o20 : σ3.loc 20 = e := by rw [jo 20 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hl
    refine ⟨o20, ?_, ?_, fun x h1 h2 h3 h4 h5 h6 => ?_, by simpa using jm.trans im, jr.trans ir⟩
    · simp only [Function.update_apply, if_neg (by omega : (16:ℕ) ≠ 20)]
      rw [j16, e1, hstep]
    · simp only [Function.update_apply, if_neg (by omega : (17:ℕ) ≠ 20)]
      rw [j17, e1, pow_succ]
    · simp only [Function.update_apply, if_neg h3]
      rw [jo x h1 h2 h4 h5 h6]
      exact io x h1 h2 h3 h4 h5 h6
  · rintro σ2 r2 hl ⟨i16, i17, io, im, ir⟩
    exact ⟨i16, i17, fun x h1 h2 h3 h4 h5 h6 => io x h1 h2 h3 h4 h5 h6, im, ir⟩
  · rintro e σ2 r2 he hl ⟨i16, i17, io, im, ir⟩
    have a10 : σ2.loc 10 = L := by rw [io 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l10]
    refine ESR.addN (ESR.var (by simpa using a10)) (ESR.const (n := 1) (hB _ (by have := env.L1; omega))) (hB _ env.L1)
      |>.mono (by rw [ir]) |> fun h => ⟨h.1, by simpa using h.2.1, h.2.2⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Key` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the key over all units
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3opx2_kbody {σ : State} {r : Set ℤ} {Gr F L ws τ ut : ℕ} {dg gh : ℕ → ℕ} {Bg : ℕ} (hS : Std lim)
    (env : H2Q3OPKeyEnv lim Gr F L ws dg gh σ.mem r Bg)
    (hu : ∀ f < F, ut+(τ*F+f)*(L+2) < lim.space ∧ σ.mem (ut+(τ*F+f)*(L+2)) = gh f ∧
      ((ut+(τ*F+f)*(L+2) : ℕ) : ℤ) ∈ r)
    (l4 : σ.loc 4 = τ) (l6 : σ.loc 6 = ws) (l9 : σ.loc 9 = F) (l10 : σ.loc 10 = L) (l12 : σ.loc 12 = ut) :
    IEnds lim P d (h2q3opx2KBody Gr) σ r (F*((L+1)*(30*Gr+140)+100)+100)
      (fun σ' r' => σ'.loc 16 = ((h2q3opx2KeyPre Gr L dg gh (F*(L+1)) : ℕ) : ℤ) ∧
        (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧
        σ'.mem = σ.mem ∧ r' = r) := by
  have hB : ∀ z : ℕ, z ≤ Bg → (z : ℤ) ≤ lim.word := fun z hz => le_trans (Nat.cast_le.mpr hz) env.bw
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) env.bw
  have hL1 := env.L1
  have hg1 := env.g1
  have hsp := env.sp
  unfold h2q3opx2KBody
  refine IEnds.hset (z := 0) ⟨by simpa using hw0, rfl, trivial⟩ (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := 1) ⟨by simpa using hB 1 (by omega), rfl, trivial⟩ (by simp [Expr.cost]) (by omega) ?_
  set σ1 : State := { loc := Function.update (Function.update σ.loc 16 0) 17 1, mem := σ.mem } with hσ1
  have hFB : F ≤ Bg := by
    have : F ≤ F*(L+1) := Nat.le_mul_of_pos_right _ (by omega)
    have := env.hsp; omega
  refine IEnds.mono (IEnds.for (i := 18) (hi := v 9) (σ := σ1) (r := r) (lim := lim) (P := P) (d := d) (T := F*((L+1)*(30*Gr+140)+68)+6)
    (Q := fun σ' r' => σ'.loc 16 = ((h2q3opx2KeyPre Gr L dg gh (F*(L+1)) : ℕ) : ℤ) ∧
      (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧
      σ'.mem = σ.mem ∧ r' = r)
    (fun f σ' r' => σ'.loc 16 = ((h2q3opx2KeyPre Gr L dg gh (f*(L+1)) : ℕ) : ℤ) ∧
      σ'.loc 17 = (((Gr+1)^(f*(L+1)) : ℕ) : ℤ) ∧
      (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧
      σ'.mem = σ.mem ∧ r' = r) F ((L+1)*(30*Gr+140)+60) ?_ ?_ ?_ ?_ (hB _ hFB) (by simp [Expr.cost]; nlinarith [Nat.zero_le F]))
    (by have : F*((L+1)*(30*Gr+140)+68) ≤ F*((L+1)*(30*Gr+140)+100) := Nat.mul_le_mul_left _ (by omega)
        omega) (fun σ' r' h => h)
  · exact ⟨by simp [hσ1, Function.update_apply, h2q3opx2KeyPre], by simp [hσ1], fun x h1 h2 h3 h4 h5 h6 h7 h8 => by simp [hσ1, Function.update_apply, h1, h2, h3], rfl, rfl⟩
  · rintro f σ2 r2 hf hl ⟨i16, i17, io, im, ir⟩
    have a4 : σ2.loc 4 = τ := by rw [io 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l4]
    have a6 : σ2.loc 6 = ws := by rw [io 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l6]
    have a9 : σ2.loc 9 = F := by rw [io 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l9]
    have a10 : σ2.loc 10 = L := by rw [io 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l10]
    have a12 : σ2.loc 12 = ut := by rw [io 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l12]
    obtain ⟨hu1, hu2, hu3⟩ := hu f hf
    have hA1 : τ*F+f ≤ (τ*F+f)*(L+2) := Nat.le_mul_of_pos_right _ (by omega)
    have q1 : τ*F ≤ Bg := by omega
    have q2 : τ*F+f ≤ Bg := by omega
    have q3 : (τ*F+f)*(L+2) ≤ Bg := by omega
    have q4 : ut+(τ*F+f)*(L+2) ≤ Bg := by omega
    have eaddr : ESR lim σ2 r2 (v 12 +' (v 4 *' v 9 +' v 18) *' (v 10 +' k 2)) ((ut+(τ*F+f)*(L+2) : ℕ) : ℤ) :=
      ESR.addN (ESR.var (by simpa using a12)) (ESR.mulN (ESR.addN (ESR.mulN (ESR.var (by simpa using a4))
        (ESR.var (by simpa using a9)) (hB _ q1)) (ESR.var (by simpa using hl)) (hB _ q2))
        (ESR.addN (ESR.var (by simpa using a10)) (ESR.const (n := 2) (hB _ (by have := env.L2; omega))) (hB _ env.L2)) (hB _ q3)) (hB _ q4)
    have eld : ESR lim σ2 r2 (M (v 12 +' (v 4 *' v 9 +' v 18) *' (v 10 +' k 2))) (gh f : ℤ) :=
      ESR.load eaddr hu1 (by rw [im]; exact hu2) (by rw [ir]; exact hu3)
    refine IEnds.eset eld (by simp [Expr.cost]) ?_
    set σ3 : State := { σ2 with loc := Function.update σ2.loc 19 (gh f : ℤ) } with hσ3
    have hrb := h2q3opx2_rbody (lim := lim) (P := P) (d := d) (σ := σ3) (r := r2) (Gr := Gr) (F := F) (L := L) (ws := ws)
      (f := f) (h := 0) (dg := dg) (gh := gh) (Bg := Bg) hS (by rw [show σ3.mem = σ.mem from im, ir]; exact env) hf
      (by simp [hσ3, Function.update_apply, a6]) (by simp [hσ3, Function.update_apply, a10])
      (by simp [hσ3, Function.update_apply, i16]) (by simp [hσ3, Function.update_apply, i17]) (by simp [hσ3, Function.update_apply, hl]) (by simp [hσ3])
    refine IEnds.mono hrb (by simp [Expr.cost]) ?_
    rintro σ4 r4 ⟨j16, j17, jo, jm, jr⟩
    have e1 : f*(L+1)+(L+1) = (f+1)*(L+1) := by ring
    rw [e1] at j16 j17
    have o18 : σ4.loc 18 = f := by
      rw [jo 18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simpa [hσ3, Function.update_apply] using hl
    refine ⟨o18, j16, j17, fun x h1 h2 h3 h4 h5 h6 h7 h8 => ?_, ?_, ?_⟩
    · simp only [Function.update_apply, if_neg h3]
      rw [jo x h1 h2 h5 h6 h7 h8]; simp only [hσ3, Function.update_apply, if_neg h4]; exact io x h1 h2 h3 h4 h5 h6 h7 h8
    · rw [jm]; exact im
    · rw [jr]; exact ir
  · rintro σ2 r2 hl ⟨i16, i17, io, im, ir⟩
    exact ⟨i16, io, im, ir⟩
  · rintro f σ2 r2 hf hl ⟨i16, i17, io, im, ir⟩
    have a9 : σ2.loc 9 = F := by rw [io 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l9]
    exact ⟨trivial, by simp [Expr.val, a9], trivial⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Copy` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the loop storing `n` pairs
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- Store the pair `(E1, E2)` at `pb+2f` (`pb` in register `26`, `f` in `18`). -/
def h2q3opx2PBody (E1 E2 : Expr) : Stmt :=
  .store (v 26 +' v 18 *' k 2) E1 ;; .store ((v 26 +' v 18 *' k 2) +' k 1) E2

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3opx2_ploop {σ : State} {r : Set ℤ} {pb n : ℕ} {hi E1 E2 : Expr} {z1 z2 : ℕ → ℤ}
    (hS : Std lim) (l26 : σ.loc 26 = pb) (hsp : pb+2*n ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hhi : ∀ j ≤ n, ∀ σ' : State, σ'.loc 18 = j → (∀ x, x ≠ 18 → σ'.loc x = σ.loc x) →
      ∀ r' : Set ℤ, hi.Safe lim σ' ∧ hi.val σ' = n ∧ OracleNativeExpressionReads σ' r' hi)
    (hcost : hi.cost ≤ 10 ∧ E1.cost ≤ 30 ∧ E2.cost ≤ 30)
    (hE : ∀ j < n, ∀ (σ' : State) (r' : Set ℤ), σ'.loc 18 = j → (∀ x, x ≠ 18 → σ'.loc x = σ.loc x) →
      (∀ y, (y < pb ∨ pb+2*n ≤ y) → σ'.mem y = σ.mem y) → r ⊆ r' →
      ESR lim σ' r' E1 (z1 j) ∧ ESR lim σ' r' E2 (z2 j)) :
    IEnds lim P d (Stmt.for 18 hi (h2q3opx2PBody E1 E2)) σ r (n*100+100)
      (fun σ' r' => (∀ x, x ≠ 18 → σ'.loc x = σ.loc x) ∧
        (∀ y, (y < pb ∨ pb+2*n ≤ y) → σ'.mem y = σ.mem y) ∧
        (∀ j < n, σ'.mem (pb+2*j) = z1 j ∧ σ'.mem (pb+2*j+1) = z2 j) ∧ r ⊆ r' ∧
        ∀ i < 2*n, ((pb+i : ℕ) : ℤ) ∈ r') := by
  obtain ⟨hc1, hc2, hc3⟩ := hcost
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hw
  have hB : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (Nat.cast_le.mpr hz) hw
  refine IEnds.mono (IEnds.for (i := 18) (hi := hi) (σ := σ) (r := r) (lim := lim) (P := P) (d := d)
    (T := n*(hi.cost+80+7)+hi.cost+5)
    (Q := fun σ' r' => (∀ x, x ≠ 18 → σ'.loc x = σ.loc x) ∧
        (∀ y, (y < pb ∨ pb+2*n ≤ y) → σ'.mem y = σ.mem y) ∧
        (∀ j < n, σ'.mem (pb+2*j) = z1 j ∧ σ'.mem (pb+2*j+1) = z2 j) ∧ r ⊆ r' ∧
        ∀ i < 2*n, ((pb+i : ℕ) : ℤ) ∈ r')
    (fun j σ' r' => (∀ x, x ≠ 18 → σ'.loc x = σ.loc x) ∧
        (∀ y, (y < pb ∨ pb+2*j ≤ y) → σ'.mem y = σ.mem y) ∧
        (∀ i < j, σ'.mem (pb+2*i) = z1 i ∧ σ'.mem (pb+2*i+1) = z2 i) ∧ r ⊆ r' ∧
        ∀ i < 2*j, ((pb+i : ℕ) : ℤ) ∈ r') n 80 ?_ ?_ ?_ ?_ (hB _ (by omega)) le_rfl)
    (by have := Nat.mul_le_mul_left n (show hi.cost+80+7 ≤ 97 by omega); omega) (fun σ' r' h => h)
  · exact ⟨fun x h1 => by simp [Function.update_apply, h1], fun y _ => rfl, fun i hi => by omega, subset_rfl, fun i hi => by omega⟩
  · rintro j σ2 r2 hj hl ⟨io, im, iv, ir, ic⟩
    have a26 : σ2.loc 26 = pb := by rw [io 26 (by omega), l26]
    have jj : pb+j*2 = pb+2*j := by ring
    have hA1 : ESR lim σ2 r2 (v 26 +' v 18 *' k 2) ((pb+2*j : ℕ) : ℤ) := by
      rw [← jj]; exact
      ESR.addN (ESR.var (by simpa using a26)) (ESR.mulN (ESR.var (by simpa using hl)) (ESR.const (n := 2) (hB _ (by omega)))
        (hB _ (by omega))) (hB _ (by omega))
    have hA2 : ESR lim σ2 r2 ((v 26 +' v 18 *' k 2) +' k 1) ((pb+2*j+1 : ℕ) : ℤ) :=
      ESR.addN hA1 (ESR.const (n := 1) (hB _ (by omega))) (hB _ (by omega))
    obtain ⟨e1, e2⟩ := hE j hj σ2 r2 hl io (fun y hy => by rw [im y (by omega)]) ir
    unfold h2q3opx2PBody
    refine IEnds.storeThen (pb+2*j) (z1 j) hA1.1 hA1.2.1 e1.1 e1.2.1 (by omega) hA1.2.2 e1.2.2 (by simp [Expr.cost]; omega) ?_
    set σ3 : State := { σ2 with mem := Function.update σ2.mem (pb+2*j) (z1 j) } with hσ3
    obtain ⟨-, e2'⟩ := hE j hj σ3 (insert ((pb+2*j : ℕ) : ℤ) r2) hl (fun x hx => io x hx)
      (fun y hy => by simp only [hσ3, Function.update_apply]; rw [if_neg (by omega)]; exact im y (by omega))
      (fun z hz => Set.mem_insert_of_mem _ (ir hz))
    have hA2' : ESR lim σ3 (insert ((pb+2*j : ℕ) : ℤ) r2) ((v 26 +' v 18 *' k 2) +' k 1) ((pb+2*j+1 : ℕ) : ℤ) := by
      have g1 : ESR lim σ3 (insert ((pb+2*j : ℕ) : ℤ) r2) (v 26 +' v 18 *' k 2) ((pb+j*2 : ℕ) : ℤ) :=
        ESR.addN (ESR.var (by simpa [hσ3] using a26)) (ESR.mulN (ESR.var (by simpa [hσ3] using hl)) (ESR.const (n := 2) (hB _ (by omega)))
          (hB _ (by omega))) (hB _ (by omega))
      rw [jj] at g1
      exact ESR.addN g1 (ESR.const (n := 1) (hB _ (by omega))) (hB _ (by omega))
    have hA1' : ESR lim σ3 (insert ((pb+2*j : ℕ) : ℤ) r2) (v 26 +' v 18 *' k 2) ((pb+2*j : ℕ) : ℤ) := by
      have g1 : ESR lim σ3 (insert ((pb+2*j : ℕ) : ℤ) r2) (v 26 +' v 18 *' k 2) ((pb+j*2 : ℕ) : ℤ) :=
        ESR.addN (ESR.var (by simpa [hσ3] using a26)) (ESR.mulN (ESR.var (by simpa [hσ3] using hl)) (ESR.const (n := 2) (hB _ (by omega)))
          (hB _ (by omega))) (hB _ (by omega))
      rw [jj] at g1; exact g1
    refine IEnds.hstore_last hA2' e2' (by omega) (by simp [Expr.cost]; omega) ?_
    have m1 : ∀ y, y ≠ pb+2*j → y ≠ pb+2*j+1 →
        (Function.update (Function.update σ2.mem (pb+2*j) (z1 j)) (pb+2*j+1) (z2 j)) y = σ2.mem y := by
      intro y h1 h2; simp [Function.update_apply, h1, h2]
    refine ⟨hl, fun x hx => by simp [hσ3, Function.update_apply, hx, io x hx], fun y hy => ?_, fun i hi => ?_, ?_, ?_⟩
    · show (Function.update (Function.update σ2.mem (pb+2*j) (z1 j)) (pb+2*j+1) (z2 j)) y = σ.mem y
      rw [m1 y (by omega) (by omega)]; exact im y (by omega)
    · show (Function.update (Function.update σ2.mem (pb+2*j) (z1 j)) (pb+2*j+1) (z2 j)) (pb+2*i) = z1 i ∧ (Function.update (Function.update σ2.mem (pb+2*j) (z1 j)) (pb+2*j+1) (z2 j)) (pb+2*i+1) = z2 i
      by_cases h1 : i = j
      · subst h1; simp
      · have := iv i (by omega)
        simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact this
    · exact ir.trans (fun z hz => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz))
    · intro i hi
      by_cases h1 : i < 2*j
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (ic i h1))
      · have : i = 2*j ∨ i = 2*j+1 := by omega
        rcases this with rfl | rfl
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Set.mem_insert _ _
  · rintro σ2 r2 _ h; exact h
  · rintro j σ2 r2 hj hl ⟨io, im, iv, ir, ic⟩
    exact hhi j hj σ2 hl io r2

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Tail` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the tails (set `pb`, copy `n` pairs, store the entry)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- `pb = polTab+(τ·NC+code)·F·2` in `v 2, v 4, v 13, v 5, v 9`. -/
def h2q3opx2PbE : Expr := v 2 +' ((v 4 *' v 13 +' v 5) *' v 9) *' k 2
/-- The entry cell `entTab+τ·NC+code`. -/
def h2q3opx2EntE : Expr := v 3 +' v 4 *' v 13 +' v 5

/-- The tail: `pb`, the pair loop, the entry. -/
def h2q3opx2Tail (E1 E2 E3 : Expr) : Stmt :=
  .set 26 h2q3opx2PbE ;; Stmt.for 18 (v 9) (h2q3opx2PBody E1 E2) ;; .store h2q3opx2EntE E3

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3opx2_tail {σ : State} {r : Set ℤ} {polTab entTab τ code NC n : ℕ} {E1 E2 E3 : Expr}
    {z1 z2 : ℕ → ℤ} {ev : ℤ} (hS : Std lim)
    (l2 : σ.loc 2 = polTab) (l3 : σ.loc 3 = entTab) (l4 : σ.loc 4 = τ) (l5 : σ.loc 5 = code)
    (l9 : σ.loc 9 = n) (l13 : σ.loc 13 = NC)
    (hsp : polTab+((τ*NC+code)*n+n)*2 ≤ lim.space) (hent : entTab+τ*NC+code < lim.space)
    (hdis : polTab+((τ*NC+code)*n+n)*2 ≤ entTab+τ*NC+code)
    (hcost : E1.cost ≤ 30 ∧ E2.cost ≤ 30 ∧ E3.cost ≤ 30)
    (hE : ∀ j < n, ∀ (σ' : State) (r' : Set ℤ), σ'.loc 18 = j → (∀ x, x ≠ 18 → x ≠ 26 → σ'.loc x = σ.loc x) →
      (∀ y, (y < polTab+(τ*NC+code)*n*2 ∨ polTab+(τ*NC+code)*n*2+2*n ≤ y) → σ'.mem y = σ.mem y) →
      r ⊆ r' → ESR lim σ' r' E1 (z1 j) ∧ ESR lim σ' r' E2 (z2 j))
    (hE3 : ∀ (σ' : State) (r' : Set ℤ), (∀ x, x ≠ 18 → x ≠ 26 → σ'.loc x = σ.loc x) →
      (∀ y, (y < polTab+(τ*NC+code)*n*2 ∨ polTab+(τ*NC+code)*n*2+2*n ≤ y) → σ'.mem y = σ.mem y) →
      r ⊆ r' → ESR lim σ' r' E3 ev) :
    IEnds lim P d (h2q3opx2Tail E1 E2 E3) σ r (n*100+300)
      (fun σ' r' =>
        (∀ y, (y < polTab+(τ*NC+code)*n*2 ∨ polTab+(τ*NC+code)*n*2+2*n ≤ y) →
          y ≠ entTab+τ*NC+code → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
        (∀ j < n, σ'.mem (polTab+(τ*NC+code)*n*2+2*j) = z1 j ∧
          σ'.mem (polTab+(τ*NC+code)*n*2+2*j+1) = z2 j) ∧
        (∀ i < 2*n, ((polTab+(τ*NC+code)*n*2+i : ℕ) : ℤ) ∈ r') ∧
        σ'.mem (entTab+τ*NC+code) = ev ∧ ((entTab+τ*NC+code : ℕ) : ℤ) ∈ r') := by
  obtain ⟨hc1, hc2, hc3⟩ := hcost
  have hw := hS.space_le
  have hB : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (Nat.cast_le.mpr hz) hw
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hw
  have p1 : τ*NC ≤ lim.space := by omega
  have p2 : τ*NC+code ≤ lim.space := by omega
  have p3 : (τ*NC+code)*n ≤ lim.space := by omega
  have p4 : (τ*NC+code)*n*2 ≤ lim.space := by omega
  have p5 : polTab+(τ*NC+code)*n*2 ≤ lim.space := by omega
  have ePb : ESR lim σ r h2q3opx2PbE ((polTab+(τ*NC+code)*n*2 : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by simpa using l2)) (ESR.mulN (ESR.mulN (ESR.addN (ESR.mulN (ESR.var (by simpa using l4))
      (ESR.var (by simpa using l13)) (hB _ p1)) (ESR.var (by simpa using l5)) (hB _ p2))
      (ESR.var (by simpa using l9)) (hB _ p3)) (ESR.const (n := 2) (by have := hS.const_le; omega)) (hB _ p4)) (hB _ p5)
  unfold h2q3opx2Tail
  refine IEnds.eset ePb (by simp [h2q3opx2PbE, Expr.cost]) ?_
  set σ1 : State := { σ with loc := Function.update σ.loc 26 ((polTab+(τ*NC+code)*n*2 : ℕ) : ℤ) } with hσ1
  have m1 : ∀ x, x ≠ 26 → σ1.loc x = σ.loc x := fun x hx => by simp [hσ1, Function.update_apply, hx]
  have hm1 : σ1.mem = σ.mem := rfl
  refine IEnds.seq (n*100+100) (h2q3opx2_ploop (σ := σ1) (pb := polTab+(τ*NC+code)*n*2) (n := n) (hi := v 9)
    (E1 := E1) (E2 := E2) (z1 := z1) (z2 := z2) hS (by simp [hσ1]) (by omega) hw
    ?_ ⟨by simp [Expr.cost], hc1, hc2⟩ ?_) ?_ (by simp [h2q3opx2PbE, Expr.cost])
  · intro j hj σ' hl ho r'
    have h9 : σ'.loc 9 = n := by rw [ho 9 (by omega), m1 9 (by omega)]; exact l9
    exact ESR.var (lim := lim) (r := r') h9 |> fun h => ⟨h.1, by simpa using h.2.1, h.2.2⟩
  · intro j hj σ' r' hl ho hm hr
    exact hE j hj σ' r' hl (fun x h1 h2 => by rw [ho x h1, m1 x h2]) hm hr
  · rintro σ2 r2 ⟨io, im, iv, ir, ic⟩
    have a3 : σ2.loc 3 = entTab := by rw [io 3 (by omega), m1 3 (by omega)]; exact l3
    have a4 : σ2.loc 4 = τ := by rw [io 4 (by omega), m1 4 (by omega)]; exact l4
    have a5 : σ2.loc 5 = code := by rw [io 5 (by omega), m1 5 (by omega)]; exact l5
    have a13 : σ2.loc 13 = NC := by rw [io 13 (by omega), m1 13 (by omega)]; exact l13
    have q1 : τ*NC ≤ lim.space := by omega
    have eEnt : ESR lim σ2 r2 h2q3opx2EntE ((entTab+τ*NC+code : ℕ) : ℤ) :=
      ESR.addN (ESR.addN (ESR.var (by simpa using a3)) (ESR.mulN (ESR.var (by simpa using a4))
        (ESR.var (by simpa using a13)) (hB _ q1)) (hB _ (by omega))) (ESR.var (by simpa using a5)) (hB _ (by omega))
    have e3 := hE3 σ2 r2 (fun x h1 h2 => by rw [io x h1, m1 x h2]) im ir
    refine IEnds.hstore_last eEnt e3 hent (by simp [h2q3opx2EntE, h2q3opx2PbE, Expr.cost]; omega) ?_
    refine ⟨fun y hy hne => ?_, ir.trans (Set.subset_insert _ _), fun j hj => ?_, fun i hi => Set.mem_insert_of_mem _ (ic i hi), by simp,
      Set.mem_insert _ _⟩
    · simp only [Function.update_apply]
      rw [if_neg hne]; exact im y hy
    · obtain ⟨u1, u2⟩ := iv j hj
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega)]
      exact ⟨u1, u2⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Mprep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the match prefix (header stores, `cdig`, the key)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The header stores `ws+1 := F`, `ws+2 := L`, `ws+3 := nmax`, the digits at `ws+4`, then `rest`. -/
def h2q3opx2Dig (A : H2Q3OPAddr) (rest : Stmt) : Stmt :=
  .store (v 6 +' k 1) (v 9) ;; .store (v 6 +' k 2) (v 10) ;; .store (v 6 +' k 3) (v 11) ;;
  .call (A.pcls+2) [v 6, v 4, v 5, v 6 +' k 4] 14 ;; rest

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The digits `code/(nmax+1)^i % (nmax+1)` at `ws+4+i`. -/
theorem h2q3opx2_dig {A : H2Q3OPAddr} {σ : State} {r : Set ℤ} {ws τ code F L nmax T5 : ℕ}
    {Qf : State → Set ℤ → Prop} (hP : P[A.pcls+2]? = some h2q3ns2Body) (hS : Std lim)
    (l4 : σ.loc 4 = τ) (l5 : σ.loc 5 = code) (l6 : σ.loc 6 = ws) (l9 : σ.loc 9 = F)
    (l10 : σ.loc 10 = L) (l11 : σ.loc 11 = nmax) (hd : d < lim.depth)
    (hsp : ws+4+F*(L+1) ≤ lim.space) (hF : 0 < F)
    (hcode : code < (nmax+1)^(F*(L+1)))
    (hBN : (((nmax+1)^(F*(L+1))*(nmax+1) : ℕ) : ℤ) ≤ lim.word)
    {rest : Stmt}
    (hrest : ∀ (σ' : State) (r' : Set ℤ), (∀ x, x ≠ 14 → σ'.loc x = σ.loc x) →
      (∀ y, (y < ws ∨ ws+F*(L+1)+4 ≤ y) → σ'.mem y = σ.mem y) → r ⊆ r' →
      (∀ i < F*(L+1), ((ws+4+i : ℕ) : ℤ) ∈ r' ∧ σ'.mem (ws+4+i) = ((code / (nmax+1)^i % (nmax+1) : ℕ) : ℤ)) →
      IEnds lim P d rest σ' r' T5 Qf) :
    IEnds lim P d (h2q3opx2Dig A rest) σ r (200*((F*(L+1)+1)*(nmax+2))+T5+200) Qf := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hspz : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (Nat.cast_le.mpr hz) hw
  have hN1 : 1 ≤ F*(L+1) := Nat.mul_pos hF (Nat.succ_pos _) 
  have hFw := hspz F (by nlinarith)
  have hLw := hspz L (by nlinarith)
  have hNC1 : 1 ≤ (nmax+1)^(F*(L+1)) := Nat.one_le_pow _ _ (by omega)
  have hnmw : ((nmax : ℕ) : ℤ)+1 ≤ lim.word := by
    have : nmax+1 ≤ (nmax+1)^(F*(L+1))*(nmax+1) := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : ((nmax+1 : ℕ) : ℤ) ≤ (((nmax+1)^(F*(L+1))*(nmax+1) : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h2 ⊢; omega
  have hsp4 : ws+4 ≤ lim.space := by omega
  have hws4 := hspz _ hsp4
  have hcall : ∀ (σ3 : State) (r3 : Set ℤ), σ3.loc = σ.loc → σ3.mem (ws+1) = F → σ3.mem (ws+2) = L →
      σ3.mem (ws+3) = nmax → (∀ y, y ≠ ws+1 → y ≠ ws+2 → y ≠ ws+3 → σ3.mem y = σ.mem y) →
      r ⊆ r3 → ((ws+1 : ℕ) : ℤ) ∈ r3 → ((ws+2 : ℕ) : ℤ) ∈ r3 → ((ws+3 : ℕ) : ℤ) ∈ r3 →
      IEnds lim P d (.call (A.pcls+2) [v 6, v 4, v 5, v 6 +' k 4] 14 ;; rest) σ3 r3
        (200*((F*(L+1)+1)*(nmax+2))+T5+100) Qf := by
    intro σ3 r3 hl m1 m2 m3 hm hr h1 h2 h3
    have hl4 : σ3.loc 4 = τ := by rw [hl]; exact l4
    have hl5 : σ3.loc 5 = code := by rw [hl]; exact l5
    have hl6 : σ3.loc 6 = ws := by rw [hl]; exact l6
    have e4 : ESR lim σ3 r3 (v 6 +' k 4) ((ws+4 : ℕ) : ℤ) :=
      ESR.addN (ESR.var (by simpa using hl6)) (ESR.const (n := 4) (by omega)) hws4
    refine IEnds.seq (200*((F*(L+1)+1)*(nmax+2))+10) (IEnds.call (args := [v 6, v 4, v 5, v 6 +' k 4])
      (vals := [(ws : ℤ),(τ : ℤ),(code : ℤ),((ws+4 : ℕ) : ℤ)]) (T' := 200*((F*(L+1)+1)*(nmax+2)))
      (R := fun _ μ' r' => (∀ z, (z < ws+4 ∨ ws+4+F*(L+1) ≤ z) → μ' z = σ3.mem z) ∧ r3 ⊆ r' ∧
        (∀ i < F*(L+1), ((ws+4+i : ℕ) : ℤ) ∈ r') ∧
        ∀ i < F*(L+1), μ' (ws+4+i) = ((code / (nmax+1)^i % (nmax+1) : ℕ) : ℤ))
      (Q := fun σ' r' => ∃ ret μ', ((∀ z, (z < ws+4 ∨ ws+4+F*(L+1) ≤ z) → μ' z = σ3.mem z) ∧ r3 ⊆ r' ∧
        (∀ i < F*(L+1), ((ws+4+i : ℕ) : ℤ) ∈ r') ∧
        ∀ i < F*(L+1), μ' (ws+4+i) = ((code / (nmax+1)^i % (nmax+1) : ℕ) : ℤ)) ∧
        σ' = ⟨Function.update σ3.loc 14 ret, μ'⟩)
      (h2q3ns2_run (addr := A.pcls+2) hP hS m1 m2 m3 h1 h2 h3 (by omega) hsp hcode hBN)
      (fun e he => ?_) ?_ (fun e he => ?_) hd (by simp [Expr.cost]; omega)
      (fun ret μ' r' h => ⟨ret, μ', h, rfl⟩)) ?_ (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · trivial
      · trivial
      · trivial
      · exact e4.1
    · simp [Expr.val, Op.eval, hl4, hl5, hl6]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · trivial
      · trivial
      · trivial
      · exact e4.2.2
    · rintro σ' r' ⟨ret, μ', ⟨k1, k2, k3, k4⟩, rfl⟩
      refine (hrest _ r' (fun x hx => ?_) (fun y hy => ?_) (hr.trans k2) (fun i hi => ⟨k3 i hi, k4 i hi⟩)).mono
        (by omega) (fun _ _ h => h)
      · simp [Function.update_apply, hx, hl]
      · simp only
        rw [k1 y (by omega), hm y (by omega) (by omega) (by omega)]
  unfold h2q3opx2Dig
  refine IEnds.ngkStoreV (ws+1) (F:ℤ) (by simp [Expr.val, Op.eval, l6]) (by simp [Expr.val, l9])
    (by ngk_side [l6]) (by ngk_side [l9]) (by omega) (by ngk_side [l6]) (by ngk_side [l9]) (by simp [Expr.cost]; try omega) ?_
  refine IEnds.ngkStoreV (ws+2) (L:ℤ) (by simp [Expr.val, Op.eval, l6]) (by simp [Expr.val, l10])
    (by ngk_side [l6]) (by ngk_side [l10]) (by omega) (by ngk_side [l6]) (by ngk_side [l10]) (by simp [Expr.cost]; try omega) ?_
  refine IEnds.ngkStoreV (ws+3) (nmax:ℤ) (by simp [Expr.val, Op.eval, l6]) (by simp [Expr.val, l11])
    (by ngk_side [l6]) (by ngk_side [l11]) (by omega) (by ngk_side [l6]) (by ngk_side [l11]) (by simp [Expr.cost]; try omega) ?_
  refine IEnds.mono (hcall _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by simp [Expr.cost]; try omega) (fun _ _ h => h)
  · simp
  · simp
  · simp
  · intro y h1 h2 h3; simp [Function.update_apply, h1, h2, h3]
  · intro z hz; simp [hz]
  · simp
  · simp
  · simp

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Ld` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the literal loads of the match tail
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The cell `lt+(key·F₀+f)·2`. -/
def h2q3opx2A1 (F₀ : ℕ) : Expr := v 1 +' (v 16 *' k F₀ +' v 18) *' k 2
def h2q3opx2E1 (F₀ : ℕ) : Expr := M (h2q3opx2A1 F₀)
def h2q3opx2E2 (F₀ : ℕ) : Expr := M (h2q3opx2A1 F₀ +' k 1)
/-- The entry literal `lt+2F₀S+key`. -/
def h2q3opx2E3 (F₀ S : ℕ) : Expr := M (v 1 +' k (2*F₀*S) +' v 16)

section

variable {lim : Limits}

theorem h2q3opx2_esr12 {σ : State} {r : Set ℤ} {lt key F j S : ℕ} {z1 z2 : ℤ} (hS : Std lim)
    (l1 : σ.loc 1 = lt) (l16 : σ.loc 16 = key) (l18 : σ.loc 18 = j) (hk : key < S) (hj : j < F)
    (hsp : lt+2*F*S ≤ lim.space)
    (m1 : σ.mem (lt+(key*F+j)*2) = z1) (m2 : σ.mem (lt+(key*F+j)*2+1) = z2)
    (r1 : ((lt+(key*F+j)*2 : ℕ) : ℤ) ∈ r) (r2 : ((lt+(key*F+j)*2+1 : ℕ) : ℤ) ∈ r) :
    ESR lim σ r (h2q3opx2E1 F) z1 ∧ ESR lim σ r (h2q3opx2E2 F) z2 := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hB : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (Nat.cast_le.mpr hz) hw
  have h1 : (key+1)*F ≤ S*F := Nat.mul_le_mul_right _ hk
  have h2 : key*F+j < S*F := by nlinarith
  have h3 : 2*F*S = (S*F)*2 := by ring
  have hFs : F ≤ lim.space := by nlinarith
  have q1 : key*F ≤ lim.space := by nlinarith
  have q2 : key*F+j ≤ lim.space := by omega
  have q3 : (key*F+j)*2 ≤ lim.space := by omega
  have eA : ESR lim σ r (h2q3opx2A1 F) ((lt+(key*F+j)*2 : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by simpa using l1)) (ESR.mulN (ESR.addN (ESR.mulN (ESR.var (by simpa using l16))
      (ESR.const (n := F) (hB _ hFs)) (hB _ q1)) (ESR.var (by simpa using l18)) (hB _ q2))
      (ESR.const (n := 2) (by omega)) (hB _ q3)) (hB _ (by omega))
  have eA1 : ESR lim σ r (h2q3opx2A1 F +' k 1) ((lt+(key*F+j)*2+1 : ℕ) : ℤ) :=
    ESR.addN eA (ESR.const (n := 1) (by omega)) (hB _ (by omega))
  exact ⟨ESR.load eA (by omega) m1 r1, ESR.load eA1 (by omega) m2 r2⟩

theorem h2q3opx2_esr3 {σ : State} {r : Set ℤ} {lt key F S : ℕ} {ev : ℤ} (hS : Std lim)
    (l1 : σ.loc 1 = lt) (l16 : σ.loc 16 = key) (hk : key < S)
    (hsp : lt+2*F*S+S ≤ lim.space) (hF : 2*F*S ≤ lim.space)
    (m : σ.mem (lt+2*F*S+key) = ev) (r1 : ((lt+2*F*S+key : ℕ) : ℤ) ∈ r) :
    ESR lim σ r (h2q3opx2E3 F S) ev := by
  have hw := hS.space_le
  have hB : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (Nat.cast_le.mpr hz) hw
  exact ESR.load (ESR.addN (ESR.addN (ESR.var (by simpa using l1)) (ESR.const (n := 2*F*S) (hB _ hF))
    (hB _ (by omega))) (ESR.var (by simpa using l16)) (hB _ (by omega))) (by omega) m r1

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Match` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the match branch (digits, key, copy from the literal tables)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The output of a tail. -/
def H2Q3OPOut (ws N F pb ent : ℕ) (m0 : ℕ → ℤ) (r0 : Set ℤ) (z1 z2 : ℕ → ℤ) (ev : ℤ)
    (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  (∀ y, (y < ws ∨ ws+N+4 ≤ y) → (y < pb ∨ pb+2*F ≤ y) → y ≠ ent → μ' y = m0 y) ∧ r0 ⊆ r' ∧
  (∀ j < F, μ' (pb+2*j) = z1 j ∧ μ' (pb+2*j+1) = z2 j) ∧
  (∀ i < 2*F, ((pb+i : ℕ) : ℤ) ∈ r') ∧ μ' ent = ev ∧ ((ent : ℕ) : ℤ) ∈ r'

/-- The match branch. -/
def h2q3opx2Match (A : H2Q3OPAddr) (Gr F S : ℕ) : Stmt :=
  h2q3opx2Dig A (h2q3opx2KBody Gr ;; h2q3opx2Tail (h2q3opx2E1 F) (h2q3opx2E2 F) (h2q3opx2E3 F S))

theorem h2q3opx2_hb (lt key F j S : ℕ) (hk : key < S) (hj : j < F) :
    lt+(key*F+j)*2+1 < lt+2*F*S := by
  have : (key+1)*F ≤ S*F := Nat.mul_le_mul_right _ hk
  nlinarith

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3opx2_match {A : H2Q3OPAddr} {σ : State} {r : Set ℤ}
    {lt polTab entTab τ code NC ws F L nmax ut Gr S : ℕ} {gh : ℕ → ℕ} {z1 z2 : ℕ → ℕ → ℤ} {ev : ℕ → ℤ}
    (hP : P[A.pcls+2]? = some h2q3ns2Body) (hS : Std lim) (hd : d < lim.depth)
    (l1 : σ.loc 1 = lt) (l2 : σ.loc 2 = polTab) (l3 : σ.loc 3 = entTab) (l4 : σ.loc 4 = τ)
    (l5 : σ.loc 5 = code) (l6 : σ.loc 6 = ws) (l9 : σ.loc 9 = F) (l10 : σ.loc 10 = L)
    (l11 : σ.loc 11 = nmax) (l12 : σ.loc 12 = ut) (l13 : σ.loc 13 = NC)
    (hSdef : S = (Gr+1)^(F*(L+1))) (hF : 0 < F) (hspace : ws+4+F*(L+1) ≤ lim.space)
    (hcode : code < (nmax+1)^(F*(L+1)))
    (hBN : (((nmax+1)^(F*(L+1))*(nmax+1) : ℕ) : ℤ) ≤ lim.word)
    (hpwW : (S : ℤ) ≤ lim.word) (hGW : ((Gr+1 : ℕ) : ℤ) ≤ lim.word)
    (hnG : ((nmax*Gr : ℕ) : ℤ) ≤ lim.word) (hGn : (((Gr+1)*nmax : ℕ) : ℤ) ≤ lim.word)
    (hghn : ∀ f < F, gh f ≤ nmax)
    (hu : ∀ f < F, ut+(τ*F+f)*(L+2) < ws ∧ σ.mem (ut+(τ*F+f)*(L+2)) = gh f ∧
      ((ut+(τ*F+f)*(L+2) : ℕ) : ℤ) ∈ r)
    (hlay : lt+2*F*S+S ≤ polTab) (hpolws : polTab ≤ ws)
    (hlit : ∀ k < S, (∀ j < F, σ.mem (lt+(k*F+j)*2) = z1 k j ∧ ((lt+(k*F+j)*2 : ℕ) : ℤ) ∈ r ∧
        σ.mem (lt+(k*F+j)*2+1) = z2 k j ∧ ((lt+(k*F+j)*2+1 : ℕ) : ℤ) ∈ r) ∧
      σ.mem (lt+2*F*S+k) = ev k ∧ ((lt+2*F*S+k : ℕ) : ℤ) ∈ r)
    (hsp1 : polTab+((τ*NC+code)*F+F)*2 ≤ lim.space) (hent : entTab+τ*NC+code < lim.space)
    (hdis : polTab+((τ*NC+code)*F+F)*2 ≤ entTab+τ*NC+code) (hsp2 : lt+2*F*S+S ≤ lim.space)
    (hFS : 2*F*S ≤ lim.space) :
    IEnds lim P d (h2q3opx2Match A Gr F S) σ r
      (200*((F*(L+1)+1)*(nmax+2))+(F*((L+1)*(30*Gr+140)+100)+100+(F*100+300))+200)
      (fun σ' r' => ∃ key, key = h2q3opx2KeyPre Gr L (fun i => code/(nmax+1)^i%(nmax+1)) gh (F*(L+1)) ∧
        key < S ∧ H2Q3OPOut ws (F*(L+1)) F (polTab+(τ*NC+code)*F*2) (entTab+τ*NC+code) σ.mem r
          (z1 key) (z2 key) (ev key) σ'.mem r') := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hN1 : 1 ≤ F*(L+1) := Nat.mul_pos hF (Nat.succ_pos _)
  have hS1 : 1 ≤ S := by rw [hSdef]; exact Nat.one_le_pow _ _ (by omega)
  unfold h2q3opx2Match
  refine IEnds.mono (h2q3opx2_dig hP hS l4 l5 l6 l9 l10 l11 hd hspace hF hcode hBN
    (T5 := F*((L+1)*(30*Gr+140)+100)+100+(F*100+300)) ?_) le_rfl (fun _ _ h => h)
  intro σ' r' hl hm hr hdg
  have a1 : σ'.loc 1 = lt := by rw [hl 1 (by omega), l1]
  have a2 : σ'.loc 2 = polTab := by rw [hl 2 (by omega), l2]
  have a3 : σ'.loc 3 = entTab := by rw [hl 3 (by omega), l3]
  have a4 : σ'.loc 4 = τ := by rw [hl 4 (by omega), l4]
  have a5 : σ'.loc 5 = code := by rw [hl 5 (by omega), l5]
  have a6 : σ'.loc 6 = ws := by rw [hl 6 (by omega), l6]
  have a9 : σ'.loc 9 = F := by rw [hl 9 (by omega), l9]
  have a10 : σ'.loc 10 = L := by rw [hl 10 (by omega), l10]
  have a12 : σ'.loc 12 = ut := by rw [hl 12 (by omega), l12]
  have a13 : σ'.loc 13 = NC := by rw [hl 13 (by omega), l13]
  have hwz : (0:ℤ) ≤ lim.word := by omega
  have hBg : ∀ z : ℕ, (z : ℤ) ≤ lim.word → z ≤ lim.word.toNat := fun z h => by omega
  have hdgle : ∀ i, code/(nmax+1)^i%(nmax+1)*Gr ≤ nmax*Gr := fun i =>
    Nat.mul_le_mul_right Gr (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos nmax)))
  have hghle : ∀ f < F, (Gr+1)*gh f ≤ (Gr+1)*nmax := fun f hf => Nat.mul_le_mul_left _ (hghn f hf)
  have hLN : L+1 ≤ F*(L+1) := Nat.le_mul_of_pos_left _ hF
  have hL1 : L+1 ≤ lim.space := by omega
  have env : H2Q3OPKeyEnv lim Gr F L ws (fun i => code/(nmax+1)^i%(nmax+1)) gh σ'.mem r' lim.word.toNat :=
    { hdig := fun i hi => ⟨(hdg i hi).2, (hdg i hi).1⟩
      hsp := hspace
      sp := hBg _ hw
      bw := by omega
      pw := by rw [← hSdef]; exact hBg _ hpwW
      g1 := hBg _ hGW
      dgG := fun i hi => hBg _ (le_trans (Nat.cast_le.mpr (hdgle i)) hnG)
      ghG := fun f hf => hBg _ (le_trans (Nat.cast_le.mpr (hghle f hf)) hGn)
      L1 := hBg _ (le_trans (Nat.cast_le.mpr hL1) hw)
      L2 := hBg _ (le_trans (Nat.cast_le.mpr (by omega : L+2 ≤ lim.space)) hw) }
  have hu' : ∀ f < F, ut+(τ*F+f)*(L+2) < lim.space ∧ σ'.mem (ut+(τ*F+f)*(L+2)) = gh f ∧
      ((ut+(τ*F+f)*(L+2) : ℕ) : ℤ) ∈ r' := fun f hf => by
    obtain ⟨u1, u2, u3⟩ := hu f hf
    exact ⟨by omega, by rw [hm _ (Or.inl u1), u2], hr u3⟩
  refine IEnds.seq (F*((L+1)*(30*Gr+140)+100)+100) (h2q3opx2_kbody (σ := σ') (r := r')
    (dg := fun i => code/(nmax+1)^i%(nmax+1)) (gh := gh) (Bg := lim.word.toNat) hS env hu' a4 a6 a9 a10 a12) ?_ (by omega)
  rintro σ4 r4 ⟨k16, ko, km, rfl⟩
  have b1 : σ4.loc 1 = lt := by rw [ko 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a1]
  have b2 : σ4.loc 2 = polTab := by rw [ko 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a2]
  have b3 : σ4.loc 3 = entTab := by rw [ko 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a3]
  have b4 : σ4.loc 4 = τ := by rw [ko 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a4]
  have b5 : σ4.loc 5 = code := by rw [ko 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a5]
  have b9 : σ4.loc 9 = F := by rw [ko 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a9]
  have b13 : σ4.loc 13 = NC := by rw [ko 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a13]
  have hk : h2q3opx2KeyPre Gr L (fun i => code/(nmax+1)^i%(nmax+1)) gh (F*(L+1)) < S := by
    rw [hSdef]; exact h2q3opx2_key_lt _ _ _ _ _
  obtain ⟨key, hkey⟩ : ∃ key, key = h2q3opx2KeyPre Gr L (fun i => code/(nmax+1)^i%(nmax+1)) gh (F*(L+1)) := ⟨_, rfl⟩
  rw [← hkey] at hk
  have k16' : σ4.loc 16 = key := by rw [k16, hkey]
  have hb : ∀ j < F, lt+(key*F+j)*2+1 < lt+2*F*S := by
    intro j hj
    exact h2q3opx2_hb lt key F j S hk hj
  have hlk := hlit key hk
  refine IEnds.mono (h2q3opx2_tail (σ := σ4) (r := r4) (polTab := polTab) (entTab := entTab) (τ := τ) (code := code)
    (NC := NC) (n := F) (z1 := z1 key) (z2 := z2 key) (ev := ev key) hS b2 b3 b4 b5 b9 b13 hsp1 hent hdis
    ⟨by simp [h2q3opx2E1, h2q3opx2A1, Expr.cost], by simp [h2q3opx2E2, h2q3opx2A1, Expr.cost],
      by simp [h2q3opx2E3, Expr.cost]⟩ ?_ ?_) (by omega) ?_
  · intro j hj σ'' r'' h18 hloc hmem hr''
    have c1 : σ''.loc 1 = lt := by rw [hloc 1 (by omega) (by omega), b1]
    have c16 : σ''.loc 16 = key := by rw [hloc 16 (by omega) (by omega), k16']
    have hbj := hb j hj
    obtain ⟨q1, q2, q3, q4⟩ := hlk.1 j hj
    have hpb : polTab ≤ polTab+(τ*NC+code)*F*2 := by omega
    exact h2q3opx2_esr12 (σ := σ'') (r := r'') (S := S) hS c1 c16 h18 hk hj (by omega)
      (by rw [hmem _ (Or.inl (by omega)), km, hm _ (Or.inl (by omega))]; exact q1)
      (by rw [hmem _ (Or.inl (by omega)), km, hm _ (Or.inl (by omega))]; exact q3)
      (hr''  (hr q2)) (hr'' (hr q4))
  · intro σ'' r'' hloc hmem hr''
    have c1 : σ''.loc 1 = lt := by rw [hloc 1 (by omega) (by omega), b1]
    have c16 : σ''.loc 16 = key := by rw [hloc 16 (by omega) (by omega), k16']
    obtain ⟨q1, q2⟩ := hlk.2
    exact h2q3opx2_esr3 (σ := σ'') (r := r'') hS c1 c16 hk hsp2 hFS
      (by rw [hmem _ (Or.inl (by omega)), km, hm _ (Or.inl (by omega))]; exact q1) (hr'' (hr q2))
  · rintro σ'' r'' ⟨t1, t2, t3, t4, t5, t6⟩
    refine ⟨key, hkey, hk, fun y h1 h2 h3 => ?_, hr.trans t2, t3, t4, t5, t6⟩
    rw [t1 y h2 h3, km, hm y h1]
end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Rd` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the reads of `pcls`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- Reads: `7 rd`, `8 geo`, `9 F`, `10 L`, `11 nmax`, `12 ut`, `15 nmax+1`, `24 F(L+1)`. -/
def h2q3opx2Rd : Stmt :=
  .set 7 (M (v 0 +' k 1)) ;; .set 8 (M (v 7 +' k 3)) ;; .set 9 (M (v 8)) ;;
  .set 10 (M (v 8 +' k 2)) ;; .set 11 (M (v 8 +' k 3)) ;; .set 12 (M (v 8 +' k 6)) ;;
  .set 15 (v 11 +' k 1) ;; .set 24 (v 9 *' (v 10 +' k 1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3opx2Rd_run {σ : State} {r : Set ℤ} {r₀ rd geo F L nmax ut : ℕ}
    (hS : Std lim) (h0 : σ.loc 0 = r₀)
    (a1 : σ.mem (r₀+1) = rd) (l1 : ((r₀+1 : ℕ) : ℤ) ∈ r)
    (b1 : σ.mem (rd+3) = geo) (m1 : ((rd+3 : ℕ) : ℤ) ∈ r)
    (c0 : σ.mem geo = F) (c2 : σ.mem (geo+2) = L) (c3 : σ.mem (geo+3) = nmax)
    (c6 : σ.mem (geo+6) = ut) (n0 : (geo : ℤ) ∈ r) (n2 : ((geo+2 : ℕ) : ℤ) ∈ r)
    (n3 : ((geo+3 : ℕ) : ℤ) ∈ r) (n6 : ((geo+6 : ℕ) : ℤ) ∈ r)
    (hs1 : r₀+1 < lim.space) (hs2 : rd+3 < lim.space) (hs3 : geo+6 < lim.space)
    (hB : nmax+1 ≤ lim.space) (hF : 0 < F) (hN : F*(L+1) ≤ lim.space) :
    IEnds lim P d h2q3opx2Rd σ r 300 fun σ' r' =>
      (∀ x, x < 7 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 9 = F ∧
      σ'.loc 10 = L ∧ σ'.loc 11 = nmax ∧ σ'.loc 12 = ut ∧ σ'.loc 15 = ((nmax+1 : ℕ) : ℤ) ∧
      σ'.loc 24 = ((F*(L+1) : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3opx2Rd
  have hNn : (0 : ℤ) ≤ ((F*(L+1) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hNn2 : (0 : ℤ) ≤ (F : ℤ)*((L : ℤ)+1) := by positivity
  have hL1 : L+1 ≤ F*(L+1) := Nat.le_mul_of_pos_left _ hF
  have hNz : ((F*(L+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hN) hw
  have hNz' : (F : ℤ)*((L : ℤ)+1) ≤ lim.word := by push_cast at hNz; exact hNz
  have hLz : (L : ℤ)+1 ≤ lim.word := le_trans (by exact_mod_cast hL1) hNz
  refine IEnds.ngkSetV (rd : ℤ) (by rw [ngk_ldval (A := r₀) h0]; exact a1)
    (by ngk_side [h0]) (by ngk_side [h0, l1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (geo : ℤ) (by rw [ngk_ldval (A := rd) (by simp [Function.update_apply])]; exact b1)
    (by ngk_side []) (by ngk_side [m1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (F : ℤ) (by rw [ngk_ldval0 (A := geo) (by simp [Function.update_apply])]; exact c0)
    (by ngk_side []) (by ngk_side [n0]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (L : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact c2)
    (by ngk_side []) (by ngk_side [n2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (nmax : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact c3)
    (by ngk_side []) (by ngk_side [n3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (ut : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact c6)
    (by ngk_side []) (by ngk_side [n6]) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((nmax+1 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply])
    (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetLV ((F*(L+1) : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply])
    (by ngk_side [hNz', hLz, hNn]) (by ngk_side []) (by ngk_side []) ?_
  refine ⟨fun x hx => ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  all_goals simp [Function.update_apply]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Post` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the postcondition of `pcls` and the tails' outputs
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {F₀ L₀ : ℕ}

/-- The result of one `pcls` call (the postcondition of `H2Q3OPClsSpec`). -/
def H2Q3OPClsPost (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (polTab entTab ws : ℕ) (τ : Fin o.T) (code : ℕ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  SameOn (fun y => (y < ws ∨ ws+o.F*(o.L+1)+4 ≤ y) ∧
    (y < polTab+(τ.val*o.NC+code)*o.F*2 ∨ polTab+(τ.val*o.NC+code+1)*o.F*2 ≤ y) ∧
    y ≠ entTab+τ.val*o.NC+code) mem μ' ∧ live ⊆ r' ∧
  oracleLightDenseSpan r' (polTab+(τ.val*o.NC+code)*o.F*2) (o.F*2) ∧
  oracleLightDenseSpan r' (entTab+τ.val*o.NC+code) 1 ∧
  μ' (entTab+τ.val*o.NC+code) = (o.ent R τ (h2Q3ClsOf (o.G.fam τ) code) : ℤ) ∧
  ∀ f : Fin o.F, Seg μ' (polTab+((τ.val*o.NC+code)*o.F+f.val)*2)
    [((o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f).1.val : ℤ),
      ((o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f).2.val : ℤ)]

theorem h2q3opx2_post_of_out (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (polTab entTab ws : ℕ) (τ : Fin o.T) (code : ℕ) (μ' : ℕ → ℤ) (r' r0 : Set ℤ)
    (z1 z2 : ℕ → ℤ) (ev : ℤ) (hl : live ⊆ r0)
    (hOut : H2Q3OPOut ws (o.F*(o.L+1)) o.F (polTab+(τ.val*o.NC+code)*o.F*2)
      (entTab+τ.val*o.NC+code) mem r0 z1 z2 ev μ' r')
    (hz : ∀ f : Fin o.F, z1 f.val = ((o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f).1.val : ℤ) ∧
      z2 f.val = ((o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f).2.val : ℤ))
    (hev : ev = (o.ent R τ (h2Q3ClsOf (o.G.fam τ) code) : ℤ)) :
    H2Q3OPClsPost R o mem live polTab entTab ws τ code μ' r' := by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hOut
  refine ⟨fun y ⟨h1, h2, h3⟩ => ?_, hl.trans t2, ?_, ?_, by rw [t5, hev], fun f => ?_⟩
  · refine t1 y h1 ?_ h3
    have : (τ.val*o.NC+code+1)*o.F*2 = (τ.val*o.NC+code)*o.F*2+2*o.F := by ring
    omega
  · intro i h0 hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have := t4 n (by omega)
    simpa using this
  · intro i h0 hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : n = 0 := by omega
    subst hn
    simpa using t6
  · intro i hi
    have hf := f.isLt
    obtain ⟨u1, u2⟩ := t3 f.val hf
    obtain ⟨v1, v2⟩ := hz f
    have e : polTab+((τ.val*o.NC+code)*o.F+f.val)*2 = polTab+(τ.val*o.NC+code)*o.F*2+2*f.val := by ring
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp only [e, add_zero, List.getElem_cons_zero]; rw [u1, v1]
    · simp only [e, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [show polTab+(τ.val*o.NC+code)*o.F*2+2*f.val+1 = polTab+(τ.val*o.NC+code)*o.F*2+2*f.val+1 from rfl, u2, v2]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Cls` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the key of a class code, the literal length
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

theorem h2q3opx2_keypre_congr (Gr L L' m m' : ℕ) (dg dg' gh gh' : ℕ → ℕ) (hL : L = L') (hm : m = m')
    (hdg : ∀ i < m, dg i = dg' i) (hgh : ∀ i < m, gh (i/(L+1)) = gh' (i/(L+1))) :
    h2q3opx2KeyPre Gr L dg gh m = h2q3opx2KeyPre Gr L' dg' gh' m' := by
  subst hL hm
  unfold h2q3opx2KeyPre
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  unfold h2q3opx2Term
  rw [hdg i this, hgh i this]

theorem h2q3opx2_key_cls {F : ℕ} (Gr : ℕ) (fam : Mix.UnitFam F) (L nmax : ℕ) (hL : fam.L = L)
    (hN : fam.nmax = nmax) (code : ℕ) (gh : ℕ → ℕ) (hgh : ∀ f (hf : f < F), gh f = (fam.U ⟨f, hf⟩).h) :
    h2Q3OPKey Gr fam (h2Q3ClsOf fam code) =
      h2q3opx2KeyPre Gr L (fun i => code/(nmax+1)^i%(nmax+1)) gh (F*(L+1)) := by
  rw [h2q3opx2_key_eq]
  refine h2q3opx2_keypre_congr _ _ _ _ _ _ _ _ _ hL (by rw [hL]) (fun i hi => ?_) (fun i hi => ?_)
  · have hlt : i/(fam.L+1) < F := by
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]; exact hi
    simp only [dif_pos hlt]
    unfold h2Q3ClsOf
    have : (i/(fam.L+1))*(fam.L+1) + i%(fam.L+1) = i := Nat.div_add_mod' i _
    simp only [this, hN]
  · have hlt : i/(fam.L+1) < F := by
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]; exact hi
    simp only [dif_pos hlt]
    exact (hgh _ hlt).symm

theorem h2q3opx2_lits_len {C : MixCert} {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) :
    (h2Q3OPLits R).length = 2*F₀*h2Q3OPS R+h2Q3OPS R := by
  unfold h2Q3OPLits
  simp [List.length_flatMap]
  ring

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Wd` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the word bound consequences
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

theorem h2q3opx2_wd (X S Gr m E : ℕ) (hX : 2 ≤ X) (hm : m ≤ X) (hE : X^2*(S+Gr+2) ≤ E) :
    S ≤ E ∧ Gr+1 ≤ E ∧ m*Gr ≤ E ∧ (Gr+1)*m ≤ E := by
  have h1 : X ≤ X^2 := by nlinarith
  have h2 : X^2*(S+Gr+2) = X^2*S+X^2*Gr+X^2*2 := by ring
  have h3 : S ≤ X^2*S := Nat.le_mul_of_pos_left _ (by nlinarith)
  have h4 : Gr ≤ X^2*Gr := Nat.le_mul_of_pos_left _ (by nlinarith)
  have h5 : m*Gr ≤ X^2*Gr := Nat.mul_le_mul_right _ (le_trans hm h1)
  have h6 : (Gr+1)*m ≤ (Gr+1)*X^2 := Nat.mul_le_mul_left _ (le_trans hm h1)
  have h7 : (Gr+1)*X^2 = X^2*Gr+X^2 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (X^2*S), Nat.zero_le (X^2*Gr), Nat.zero_le (X^2)]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Mbr` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the match branch for the objects of the stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}

set_option maxHeartbeats 1600000 in
theorem h2q3opx2_mbr {A : H2Q3OPAddr} (hP : P[A.pcls+2]? = some h2q3ns2Body) (hS : Std lim)
    (hd : d < lim.depth) (o : H2Q3OPObj C x hp) (R : H2Q3OPRule C o.F o.L)
    {mem : ℕ → ℤ} {live : Set ℤ} (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    {lt polTab entTab ws ut : ℕ} (τ : Fin o.T) {code : ℕ}
    (hlits : Seg mem lt (h2Q3OPLits R)) (hld : oracleLightDenseSpan live lt (h2Q3OPLits R).length)
    (hcode : code < o.NC) (hfl : o.fr₀ ≤ lt) (hlp : lt+(h2Q3OPLits R).length ≤ polTab)
    (hpw : polTab+o.T*o.NC*o.F*2 ≤ ws) (hpe : polTab+o.T*o.NC*o.F*2 ≤ entTab)
    (hew : entTab+o.T*o.NC ≤ ws) (hlw : lt+(h2Q3OPLits R).length ≤ ws)
    (hsp : ws+o.F*(o.L+1)+4 ≤ lim.space) (hw : ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word)
    (hutab : ut+o.T*o.F*(o.L+2) ≤ o.r₀)
    (hU : ∀ (τ : Fin o.T) (f : Fin o.F), mem (ut+(τ.val*o.F+f.val)*(o.L+2)) =
        (((o.G.fam τ).U f).h : ℤ) ∧ ((ut+(τ.val*o.F+f.val)*(o.L+2) : ℕ) : ℤ) ∈ live)
    {σ : State} {r : Set ℤ} (hσm : σ.mem = mem) (hr : live ⊆ r)
    (l1 : σ.loc 1 = lt) (l2 : σ.loc 2 = polTab) (l3 : σ.loc 3 = entTab) (l4 : σ.loc 4 = τ.val)
    (l5 : σ.loc 5 = code) (l6 : σ.loc 6 = ws) (l9 : σ.loc 9 = o.F) (l10 : σ.loc 10 = o.L)
    (l11 : σ.loc 11 = o.nmax) (l12 : σ.loc 12 = ut) (l13 : σ.loc 13 = o.NC) :
    IEnds lim P d (h2q3opx2Match A R.Gr o.F (h2Q3OPS R)) σ r
      (200*((o.F*(o.L+1)+1)*(o.nmax+2))+(o.F*((o.L+1)*(30*R.Gr+140)+100)+100+(o.F*100+300))+200)
      (fun σ' r' => H2Q3OPClsPost R o mem live polTab entTab ws τ code σ'.mem r') := by
  obtain ⟨hF, hFs, hT, hLs, hcap, hpow, -⟩ := h2q3opx_atoms o hRec
  obtain ⟨w1, w2, w3⟩ := h2q3opx3_word_nc (R := R) o hRec
  have hr5 := hRec.2.2.1
  obtain ⟨-, -, hLn, -, -⟩ := hRec.2.2.2
  have hlen := h2q3opx2_lits_len R
  have hS1 : 1 ≤ h2Q3OPS R := Nat.one_le_pow _ _ (by have := R.hGr; omega)
  have hwE : ∀ n : ℕ, n ≤ h2Q3OPWord R x hp → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hw
  have hspz : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hS.space_le
  have hX : x.n+h2QSites x hp+2 ≤ x.n+h2QSites x hp+2 := le_rfl
  have hE : (x.n+h2QSites x hp+2)^2*(h2Q3OPS R+R.Gr+2) ≤ h2Q3OPWord R x hp := by
    unfold h2Q3OPWord; omega
  have hnm : o.nmax ≤ x.n+h2QSites x hp+2 := by
    have : o.T*o.NC ≥ o.NC := Nat.le_mul_of_pos_left _ hT
    omega
  obtain ⟨q1, q2, q3, q4⟩ := h2q3opx2_wd (x.n+h2QSites x hp+2) (h2Q3OPS R) R.Gr o.nmax _ (by omega) hnm hE
  have hTNC : τ.val*o.NC+code < o.T*o.NC := h2q3_idx_lt τ.isLt hcode
  have hTNF : ((τ.val*o.NC+code)*o.F+o.F)*2 ≤ o.T*o.NC*o.F*2 := by
    have := Nat.mul_le_mul_right o.F (show τ.val*o.NC+code+1 ≤ o.T*o.NC by omega)
    linarith only [this]
  have hfam := hLn τ
  have hliveL : ∀ i < (h2Q3OPLits R).length, ((lt+i : ℕ) : ℤ) ∈ r := fun i hi => hr (by
    have := hld i (Int.natCast_nonneg i) (by exact_mod_cast hi)
    push_cast; exact this)
  have hgetL : ∀ i (hi : i < (h2Q3OPLits R).length), mem (lt+i) = (h2Q3OPLits R)[i] := fun i hi => hlits i hi
  let gh : ℕ → ℕ := fun f => if h : f < o.F then (((o.G.fam τ).U ⟨f,h⟩).h) else 0
  let z1 : ℕ → ℕ → ℤ := fun k j => if h : j < o.F then ((R.selT k ⟨j,h⟩).1.val : ℤ) else 0
  let z2 : ℕ → ℕ → ℤ := fun k j => if h : j < o.F then ((R.selT k ⟨j,h⟩).2.val : ℤ) else 0
  have hmain := h2q3opx2_match (A := A) (σ := σ) (r := r) (lt := lt) (polTab := polTab) (entTab := entTab)
    (τ := τ.val) (code := code) (NC := o.NC) (ws := ws) (F := o.F) (L := o.L) (nmax := o.nmax) (ut := ut)
    (Gr := R.Gr) (S := h2Q3OPS R) (gh := gh) (z1 := z1) (z2 := z2) (ev := fun k => (R.entT k : ℤ))
    hP hS hd l1 l2 l3 l4 l5 l6 l9 l10 l11 l12 l13 rfl hF (by omega) hcode (hwE _ w2) (hwE _ q1) (hwE _ q2)
    (hwE _ q3) (hwE _ q4) ?_ ?_ (by omega) (by omega) ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine IEnds.mono hmain le_rfl ?_
    rintro σ' r' ⟨key, hkey, hk, hout⟩
    rw [hσm] at hout
    have hkc : h2Q3OPKey R.Gr (o.G.fam τ) (h2Q3ClsOf (o.G.fam τ) code) = key := by
      rw [hkey]
      exact h2q3opx2_key_cls R.Gr (o.G.fam τ) o.L o.nmax hfam.1 hfam.2 code gh (fun f hf => by simp [gh, hf])
    refine h2q3opx2_post_of_out R o mem live polTab entTab ws τ code σ'.mem r' r (z1 key) (z2 key) (R.entT key : ℤ) hr
      hout (fun f => ?_) ?_
    · have hsel : o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f = R.selT key f := by
        unfold H2Q3OPObj.sel h2Q3OPSel
        rw [dif_pos ⟨rfl, hfam.1⟩, hkc]; rfl
      rw [hsel]
      simp [z1, z2, f.isLt]
    · unfold H2Q3OPObj.ent h2Q3OPEnt
      rw [if_pos ⟨rfl, hfam.1⟩, hkc]
  · intro f hf
    simp only [gh, dif_pos hf]
    exact le_trans ((o.G.fam τ).U ⟨f, hf⟩).hh (le_trans ((o.G.fam τ).hn ⟨f, hf⟩) hfam.2.le)
  · intro f hf
    obtain ⟨u1, u2⟩ := hU τ ⟨f, hf⟩
    have hidx : (τ.val*o.F+f)*(o.L+2) < o.T*o.F*(o.L+2) :=
      h2q3_idx_lt (h2q3_idx_lt τ.isLt hf) (by omega : 0 < o.L+2)
    refine ⟨by omega, ?_, hr u2⟩
    rw [hσm, u1]; simp [gh, hf]
  · intro k hk
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain ⟨h0, e0⟩ := h2q3opx2_lits_sel R k hk ⟨j, hj⟩ ⟨0, by norm_num⟩
      obtain ⟨h1, e1⟩ := h2q3opx2_lits_sel R k hk ⟨j, hj⟩ ⟨1, by norm_num⟩
      have h0' : (k*o.F+j)*2 < (h2Q3OPLits R).length := by simpa using h0
      have h1' : (k*o.F+j)*2+1 < (h2Q3OPLits R).length := by simpa using h1
      have e0' : (h2Q3OPLits R)[(k*o.F+j)*2]'h0' = ((R.selT k ⟨j, hj⟩).1.val : ℤ) := by simpa using e0
      have e1' : (h2Q3OPLits R)[(k*o.F+j)*2+1]'h1' = ((R.selT k ⟨j, hj⟩).2.val : ℤ) := by simpa using e1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hσm, hgetL _ h0', e0']; simp [z1, hj]
      · exact hliveL _ h0'
      · rw [hσm, Nat.add_assoc lt, hgetL _ h1', e1']; simp [z2, hj]
      · exact hliveL _ h1'
    · obtain ⟨h0, e0⟩ := h2q3opx2_lits_ent R k hk
      refine ⟨?_, ?_⟩
      · rw [hσm, Nat.add_assoc lt, hgetL _ h0, e0]
      · rw [Nat.add_assoc lt]; exact hliveL _ h0

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Dbr` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the default branch and the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The default branch. -/
def h2q3opx2Dflt (a b : ℕ) : Stmt := h2q3opx2Tail (k a) (k b) (k 0)

/-- The body of `pcls`. -/
def h2q3opx2Body (A : H2Q3OPAddr) (Gr F₀ L₀ S a b : ℕ) : Stmt :=
  h2q3opx2Rd ;; .call (A.pcls+1) [v 15, v 24] 13 ;;
  .ite (v 9 =' k F₀) (.ite (v 10 =' k L₀) (h2q3opx2Match A Gr F₀ S) (h2q3opx2Dflt a b))
    (h2q3opx2Dflt a b)

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
  {F₀ L₀ : ℕ}

theorem h2q3opx2_dbr (hS : Std lim) (o : H2Q3OPObj C x hp) (R : H2Q3OPRule C F₀ L₀)
    {mem : ℕ → ℤ} {live : Set ℤ} (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    {polTab entTab ws : ℕ} (τ : Fin o.T) {code : ℕ}
    (hcode : code < o.NC) (hpw : polTab+o.T*o.NC*o.F*2 ≤ ws) (hpe : polTab+o.T*o.NC*o.F*2 ≤ entTab)
    (hew : entTab+o.T*o.NC ≤ ws) (hsp : ws+o.F*(o.L+1)+4 ≤ lim.space)
    (hw : ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word) (hnm : ¬ (o.F = F₀ ∧ o.L = L₀))
    {σ : State} {r : Set ℤ} (hσm : σ.mem = mem) (hr : live ⊆ r)
    (l2 : σ.loc 2 = polTab) (l3 : σ.loc 3 = entTab) (l4 : σ.loc 4 = τ.val)
    (l5 : σ.loc 5 = code) (l9 : σ.loc 9 = o.F) (l13 : σ.loc 13 = o.NC) :
    IEnds lim P d (h2q3opx2Dflt R.dflt.1.val R.dflt.2.val) σ r (o.F*100+300)
      (fun σ' r' => H2Q3OPClsPost R o mem live polTab entTab ws τ code σ'.mem r') := by
  obtain ⟨hF, hFs, hT, hLs, hcap, hpow, -⟩ := h2q3opx_atoms o hRec
  obtain ⟨-, -, hLn, -, -⟩ := hRec.2.2.2
  have hfam := hLn τ
  have hspz : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hS.space_le
  have hwE : ∀ n : ℕ, n ≤ h2Q3OPWord R x hp → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hw
  have hda : R.dflt.1.val ≤ h2Q3OPWord R x hp := by unfold h2Q3OPWord; omega
  have hdb : R.dflt.2.val ≤ h2Q3OPWord R x hp := by unfold h2Q3OPWord; omega
  have hTNC : τ.val*o.NC+code < o.T*o.NC := h2q3_idx_lt τ.isLt hcode
  have hTNF : ((τ.val*o.NC+code)*o.F+o.F)*2 ≤ o.T*o.NC*o.F*2 := by
    have := Nat.mul_le_mul_right o.F (show τ.val*o.NC+code+1 ≤ o.T*o.NC by omega)
    nlinarith
  have hc1 := hS.const_le
  unfold h2q3opx2Dflt
  refine IEnds.mono (h2q3opx2_tail (σ := σ) (r := r) (polTab := polTab) (entTab := entTab) (τ := τ.val)
    (code := code) (NC := o.NC) (n := o.F) (z1 := fun _ => ((R.dflt.1.val : ℕ) : ℤ))
    (z2 := fun _ => ((R.dflt.2.val : ℕ) : ℤ)) (ev := ((0 : ℕ) : ℤ)) hS l2 l3 l4 l5 l9 l13
    (by omega) (by omega) (by omega) ⟨by simp [Expr.cost], by simp [Expr.cost], by simp [Expr.cost]⟩
    (fun j hj σ' r' _ _ _ _ => ⟨ESR.const (hwE _ hda), ESR.const (hwE _ hdb)⟩)
    (fun σ' r' _ _ _ => ESR.const (by omega))) le_rfl ?_
  rintro σ' r' ⟨t1, t2, t3, t4, t5, t6⟩
  have hfs : ∀ f : Fin o.F, ¬ (o.F = F₀ ∧ (o.G.fam τ).L = L₀) := fun f h => hnm ⟨h.1, hfam.1.symm.trans h.2⟩
  refine h2q3opx2_post_of_out R o mem live polTab entTab ws τ code σ'.mem r' r (fun _ => ((R.dflt.1.val : ℕ) : ℤ))
    (fun _ => ((R.dflt.2.val : ℕ) : ℤ)) ((0 : ℕ) : ℤ) hr
    ⟨fun y _ h2 h3 => by rw [t1 y h2 h3, hσm], t2, t3, t4, t5, t6⟩ (fun f => ?_) ?_
  · have : o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f = R.dflt := by
      unfold H2Q3OPObj.sel h2Q3OPSel
      rw [dif_neg (hfs f)]
    rw [this]; exact ⟨rfl, rfl⟩
  · unfold H2Q3OPObj.ent h2Q3OPEnt
    rw [if_neg (fun h => hnm ⟨h.1, hfam.1.symm.trans h.2⟩)]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Time` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the time bound
-/

namespace APSPResearch
namespace Frontier

theorem h2q3opx2_time (F L nmax Gr : ℕ) (hF : 1 ≤ F) :
    300+(14*(F*(L+1))+44)+(200*((F*(L+1)+1)*(nmax+2))+(F*((L+1)*(30*Gr+140)+100)+100+(F*100+300))+200+20) ≤
      1000*((F*(L+1)+1)*(nmax+2)*(Gr+2)+2*F+2) := by
  obtain ⟨N, hN⟩ : ∃ N, N = F*(L+1) := ⟨_, rfl⟩
  have h1 : F*((L+1)*(30*Gr+140)+100) = N*(30*Gr+140)+100*F := by rw [hN]; ring
  have hNF : F ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_right _ (by omega)
  rw [h1, ← hN]
  have h2 : (N+1)*(nmax+2) ≥ N+1 := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨K, hK⟩ : ∃ K, K = (N+1)*(nmax+2) := ⟨_, rfl⟩
  rw [← hK] at h2 ⊢
  have h3 : K*(Gr+2) ≥ K*2 := Nat.mul_le_mul_left _ (by omega)
  have h4 : N*(30*Gr+140) ≤ 70*(K*(Gr+2)) := by nlinarith
  nlinarith

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Run` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the run of the body of `pcls`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
  {F₀ L₀ : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3opx2_run {A : H2Q3OPAddr} (R : H2Q3OPRule C F₀ L₀)
    (hpow : P[A.pcls+1]? = some h2q3opx2PowBody) (hns : P[A.pcls+2]? = some h2q3ns2Body)
    (hS : Std lim) (hd : d+4 ≤ lim.depth) (o : H2Q3OPObj C x hp)
    {mem : ℕ → ℤ} {live : Set ℤ} (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    {lt polTab entTab ws : ℕ} (τ : Fin o.T) {code : ℕ}
    (hlits : Seg mem lt (h2Q3OPLits R)) (hld : oracleLightDenseSpan live lt (h2Q3OPLits R).length)
    (hcode : code < o.NC) (hfl : o.fr₀ ≤ lt) (hlp : lt+(h2Q3OPLits R).length ≤ polTab)
    (hpw : polTab+o.T*o.NC*o.F*2 ≤ ws) (hpe : polTab+o.T*o.NC*o.F*2 ≤ entTab)
    (hew : entTab+o.T*o.NC ≤ ws) (hlw : lt+(h2Q3OPLits R).length ≤ ws)
    (hsp : ws+o.F*(o.L+1)+4 ≤ lim.space) (hw : ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3opx2Body A R.Gr F₀ L₀ (h2Q3OPS R) R.dflt.1.val R.dflt.2.val)
      ⟨frame [(o.r₀ : ℤ),(lt : ℤ),(polTab : ℤ),(entTab : ℤ),(τ.val : ℤ),(code : ℤ),(ws : ℤ)], mem⟩ live
      (300+(14*(o.F*(o.L+1))+44)+(200*((o.F*(o.L+1)+1)*(o.nmax+2))+
        (o.F*((o.L+1)*(30*R.Gr+140)+100)+100+(o.F*100+300))+200+20))
      (fun σ' r' => H2Q3OPClsPost R o mem live polTab entTab ws τ code σ'.mem r') := by
  obtain ⟨hF, hFs, hT, hLs, hcap, hpowle, -⟩ := h2q3opx_atoms o hRec
  obtain ⟨geo, ut, a1, a2, a3, a4, al, b1, bl, b2, c0, c1', c2, c3, c6, cl, c7, c8, hU⟩ :=
    h2q3opx2_reads o hRec
  obtain ⟨w1, w2, w3⟩ := h2q3opx3_word_nc (R := R) o hRec
  have hr5 := hRec.2.2.1
  have hlen := h2q3opx2_lits_len R
  have hsw := hS.space_le
  have hspz : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hsw
  have hwE : ∀ n : ℕ, n ≤ h2Q3OPWord R x hp → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hw
  have hTN : o.NC ≤ o.T*o.NC := Nat.le_mul_of_pos_left _ hT
  have hNCsp : o.NC ≤ lim.space := by omega
  have hnm : o.nmax+1 ≤ lim.space := by omega
  have hLN : o.L+1 ≤ o.F*(o.L+1) := Nat.le_mul_of_pos_left _ hF
  unfold h2q3opx2Body
  refine IEnds.seq 300 (h2q3opx2Rd_run (lim := lim) (P := P) (d := d)
    (σ := ⟨frame [(o.r₀ : ℤ),(lt : ℤ),(polTab : ℤ),(entTab : ℤ),(τ.val : ℤ),(code : ℤ),(ws : ℤ)], mem⟩)
    (r := live) hS (by simp [frame]) a1 (al 1 (by norm_num)) b1 bl c0 c2 c3 c6
    (by simpa using cl 0 (by norm_num)) (cl 2 (by norm_num)) (cl 3 (by norm_num)) (cl 6 (by norm_num))
    (by omega) (by omega) (by omega) hnm hF (by omega)) ?_ (by omega)
  rintro σ1 r1 ⟨hl, hm1, rfl, l9, l10, l11, l12, l15, l24⟩
  have hBw : ((o.nmax+1 : ℕ) : ℤ) ≤ lim.word := hspz _ hnm
  have hNw : ((o.F*(o.L+1) : ℕ) : ℤ) ≤ lim.word := hspz _ (by omega)
  have hNCw : (o.NC : ℤ) ≤ lim.word := hwE _ (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) w1)
  have hpm := h2q3opx2_pow_meets (lim := lim) (P := P) (d := d+1) hpow hS (o.nmax+1) (o.F*(o.L+1))
    σ1.mem r1 (by exact_mod_cast hNCw) (by omega) hBw hNw
  refine IEnds.seq (14*(o.F*(o.L+1))+44) (IEnds.call (args := [v 15, v 24])
    (vals := [((o.nmax+1 : ℕ) : ℤ),((o.F*(o.L+1) : ℕ) : ℤ)]) (T' := 14*(o.F*(o.L+1))+40)
    (R := fun ret μ' r' => ret = ((o.nmax+1)^(o.F*(o.L+1)) : ℕ) ∧ μ' = σ1.mem ∧ r1 ⊆ r')
    (Q := fun σ' r' => σ' = ⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ ∧ r1 ⊆ r') hpm
    (fun e he => ?_) ?_ (fun e he => ?_) (by omega) (by simp [Expr.cost]; omega)
    (fun ret μ' r' h => by
      obtain ⟨h1, h2, h3⟩ := h
      subst h2
      refine ⟨?_, h3⟩
      have : ret = (o.NC : ℤ) := by rw [h1]; rfl
      rw [this])) ?_ (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl <;> trivial
  · simp [Expr.val, l15, l24]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl <;> trivial
  rintro σ2 r2 ⟨rfl, hr2⟩
  have hS1 : 1 ≤ h2Q3OPS R := Nat.one_le_pow _ _ (by have := R.hGr; omega)
  have m9 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 9 = o.F := by simp [Function.update_apply, l9]
  have m10 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 10 = o.L := by simp [Function.update_apply, l10]
  have m1 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 1 = lt := by
    simp [Function.update_apply, hl 1 (by norm_num), frame]
  have m2 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 2 = polTab := by
    simp [Function.update_apply, hl 2 (by norm_num), frame]
  have m3 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 3 = entTab := by
    simp [Function.update_apply, hl 3 (by norm_num), frame]
  have m4 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 4 = τ.val := by
    simp [Function.update_apply, hl 4 (by norm_num), frame]
  have m5 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 5 = code := by
    simp [Function.update_apply, hl 5 (by norm_num), frame]
  have m6 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 6 = ws := by
    simp [Function.update_apply, hl 6 (by norm_num), frame]
  have m11 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 11 = o.nmax := by simp [Function.update_apply, l11]
  have m12 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 12 = ut := by simp [Function.update_apply, l12]
  have m13 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 13 = o.NC := by simp
  have hF0 : F₀ ≤ lim.space := by
    have := Nat.mul_le_mul_left (2*F₀) hS1
    omega
  have eF : ESR lim (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State) r2 (v 9) o.F := ESR.var m9
  have eK : ESR lim (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State) r2 (k F₀) F₀ := ESR.const (hspz _ hF0)
  refine IEnds.ite ⟨eF.1, eK.1⟩ ⟨eF.2.2, eK.2.2⟩ (fun hc => ?_) (fun hc => ?_) (by simp [Expr.cost, Cond.cost]; omega)
  · simp only [Cond.Holds] at hc
    rw [eF.2.1, eK.2.1] at hc
    have hFF : o.F = F₀ := by exact_mod_cast hc
    subst hFF
    have hS1 : 1 ≤ h2Q3OPS R := Nat.one_le_pow _ _ (by have := R.hGr; omega)
    have hL0 : L₀ ≤ lim.space := by
      have h1 : o.F*(L₀+1) < (R.Gr+1)^(o.F*(L₀+1)) := Nat.lt_pow_self (by have := R.hGr; omega)
      have h2 : h2Q3OPS R = (R.Gr+1)^(o.F*(L₀+1)) := rfl
      have h3 : L₀+1 ≤ o.F*(L₀+1) := Nat.le_mul_of_pos_left _ hF
      omega
    have eL : ESR lim (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State) r2 (v 10) o.L := ESR.var m10
    have eK2 : ESR lim (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State) r2 (k L₀) L₀ := ESR.const (hspz _ hL0)
    refine IEnds.ite ⟨eL.1, eK2.1⟩ ⟨eL.2.2, eK2.2.2⟩ (fun hc2 => ?_) (fun hc2 => ?_) (by simp [Expr.cost, Cond.cost]; omega)
    · simp only [Cond.Holds] at hc2
      rw [eL.2.1, eK2.2.1] at hc2
      have hLL : o.L = L₀ := by exact_mod_cast hc2
      subst hLL
      refine IEnds.mono (h2q3opx2_mbr (A := A) hns hS (by omega) o R hRec τ hlits hld hcode hfl hlp hpw hpe hew hlw hsp hw
        c8 hU (σ := ⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩) (r := r2) hm1 hr2 m1 m2 m3 m4 m5 m6 m9 m10 m11 m12 m13)
        (by simp [Expr.cost, Cond.cost]; omega) (fun _ _ h => h)
    · simp only [Cond.Holds] at hc2
      rw [eL.2.1, eK2.2.1] at hc2
      refine IEnds.mono (h2q3opx2_dbr hS o R hRec τ hcode hpw hpe hew hsp hw (fun h => hc2 (by exact_mod_cast h.2))
        (σ := ⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩) (r := r2) hm1 hr2 m2 m3 m4 m5 m9 m13)
        (by simp [Expr.cost, Cond.cost]; omega) (fun _ _ h => h)
  · simp only [Cond.Holds] at hc
    rw [eF.2.1, eK.2.1] at hc
    refine IEnds.mono (h2q3opx2_dbr hS o R hRec τ hcode hpw hpe hew hsp hw (fun h => hc (by exact_mod_cast h.1))
      (σ := ⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩) (r := r2) hm1 hr2 m2 m3 m4 m5 m9 m13)
      (by simp [Expr.cost, Cond.cost]; omega) (fun _ _ h => h)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Done` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the part `pcls` (`h2q3op_y2_pcls_done`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ}

/-- The `pcls` part: `[body, ppow, cdig]`. -/
def h2q3opx2Part (R : H2Q3OPRule C F₀ L₀) :
    H2Q3OPPart 1 (fun A _ => A.pcls) (fun _ _ => True) (H2Q3OPClsSpec C Q ps R 1000) where
  lib A := [h2q3opx2Body A R.Gr F₀ L₀ (h2Q3OPS R) R.dflt.1.val R.dflt.2.val, h2q3opx2PowBody, h2q3ns2Body]
  len := 3
  hlen _ := rfl
  ent _ := 0
  spec A P base h hI _ := by
    have hb : A.pcls = base := by simpa using h 0
    have hP0 : P[A.pcls]? = some (h2q3opx2Body A R.Gr F₀ L₀ (h2Q3OPS R) R.dflt.1.val R.dflt.2.val) := by
      rw [hb]; simpa using hI 0 (by simp)
    have hP1 : P[A.pcls+1]? = some h2q3opx2PowBody := by
      rw [hb]; simpa using hI 1 (by simp)
    have hP2 : P[A.pcls+2]? = some h2q3ns2Body := by
      rw [hb]; simpa using hI 2 (by simp)
    intro lim d x _ hp o hn source plan b hb' mem live lt polTab entTab ws τ code hRec
      hlits hld hcode hfl hfp hpw hfe hlp hle hew hlw hpe hsp hS hd hw
    refine IMeets.of_body hP0 ?_
    have hrun := h2q3opx2_run R hP1 hP2 hS hd o hRec τ hlits hld hcode hfl hlp hpw hpe hew hlw hsp hw
    obtain ⟨hF, -⟩ := h2q3opx_atoms o hRec
    exact IEnds.mono hrun (h2q3opx2_time o.F o.L o.nmax R.Gr hF) (fun σ' r' h => h)

end

theorem h2q3op_y2_pcls_done : type_of% @h2q3op_y2_pcls :=
  fun C Q ps F₀ L₀ R => ⟨1000, ⟨h2q3opx2Part R⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3op_y2_pcls_done

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2Arith` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the subset test on `n`-bit masks (pure arithmetic)

`bitsSub n a b`: every bit `< n` of `a` is `≤` the same bit of `b`. The program doubles `a`, `b`
modulo `2^n` (top bit first); the top bit of `c` is `2^n ≤ c+c`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Every bit below `n` of `a` is at most the bit of `b`. -/
def osx2Sub (n a b : ℕ) : Prop := ∀ i < n, (a/2^i)%2 ≤ (b/2^i)%2

/-- The same, for the bits `≥ n-j`. -/
def osx2SubUp (n j a b : ℕ) : Prop := ∀ i, n-j ≤ i → i < n → (a/2^i)%2 ≤ (b/2^i)%2

theorem osx2SubUp_zero (n a b : ℕ) : osx2SubUp n 0 a b := fun i h1 h2 => by omega

theorem osx2SubUp_full (n a b : ℕ) : osx2SubUp n n a b ↔ osx2Sub n a b := by
  unfold osx2SubUp osx2Sub
  constructor
  · intro h i hi; exact h i (by omega) hi
  · intro h i _ hi; exact h i hi

/-- The doubled residue and its top bit. -/
theorem osx2_dbl (a n j : ℕ) (hj : j < n) :
    (a*2^j % 2^n)+(a*2^j % 2^n) = (a*2^(j+1) % 2^n) + (if 2^n ≤ (a*2^j % 2^n)+(a*2^j % 2^n) then 2^n else 0) ∧
    (2^n ≤ (a*2^j % 2^n)+(a*2^j % 2^n) ↔ (a / 2^(n-1-j)) % 2 = 1) := by
  have hM : 0 < 2^n := by positivity
  have hc : a*2^j % 2^n < 2^n := Nat.mod_lt _ hM
  have hmod : (a*2^(j+1) % 2^n) = ((a*2^j % 2^n)+(a*2^j % 2^n)) % 2^n := by
    rw [show a*2^(j+1) = a*2^j + a*2^j by ring, Nat.add_mod]
  have hbit : (a*2^j % 2^n) / 2^(n-1) = (a / 2^(n-1-j)) % 2 := by
    have h2 : 2^n = 2^(n-1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [h2, Nat.mod_mul_right_div_self]
    congr 1
    have h3 : 2^(n-1) = 2^(n-1-j) * 2^j := by rw [← pow_add]; congr 1; omega
    rw [h3, Nat.mul_div_mul_right _ _ (by positivity)]
  have h2 : 2^n = 2^(n-1) * 2 := by rw [← pow_succ]; congr 1; omega
  have hP : 0 < 2^(n-1) := by positivity
  have hdiv : (a*2^j % 2^n) / 2^(n-1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul hP]; omega
  have hiff : 2^n ≤ (a*2^j % 2^n)+(a*2^j % 2^n) ↔ (a / 2^(n-1-j)) % 2 = 1 := by
    rw [← hbit]
    constructor
    · intro h
      have : 1 ≤ (a*2^j % 2^n) / 2^(n-1) := by
        rw [Nat.le_div_iff_mul_le hP]; omega
      omega
    · intro h
      have := (Nat.le_div_iff_mul_le hP).1 (by omega : 1 ≤ (a*2^j % 2^n) / 2^(n-1))
      omega
  refine ⟨?_, hiff⟩
  generalize a*2^j % 2^n = c at *
  by_cases h : 2^n ≤ c+c
  · rw [if_pos h, hmod, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [if_neg h, hmod, Nat.mod_eq_of_lt (by omega)]; rfl

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX2Sub` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: the inline subset test loop

Registers `10 a, 11 b, 12 P2 = 2^n, 13 n, 14 i (counter), 15 ta, 16 tb, 17 ok, 18 ba, 19 bb`;
the caller sets `10..13` and `17 := 1`; after `n` iterations `17` is `1` iff `osx2Sub n a b`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def osx2SubBody : List Sm :=
  [.set 15 (v 10 +' v 10), .set 16 (v 11 +' v 11), .set 18 (k 0), .set 19 (k 0),
   .cset (.lt (v 12) (v 15 +' k 1)) 18 (k 1), .cset (.lt (v 12) (v 16 +' k 1)) 19 (k 1),
   .cset (.lt (v 19) (v 18)) 17 (k 0), .set 10 (v 15 -' (v 18 *' v 12)),
   .set 11 (v 16 -' (v 19 *' v 12))]

open Classical in
/-- The result of the subset test. -/
def osx2SubB (n a b : ℕ) : ℕ := if osx2Sub n a b then 1 else 0

theorem osx2SubUp_succ (n j a b : ℕ) (hj : j < n) :
    osx2SubUp n (j+1) a b ↔ osx2SubUp n j a b ∧ (a/2^(n-1-j))%2 ≤ (b/2^(n-1-j))%2 := by
  unfold osx2SubUp
  constructor
  · intro h
    exact ⟨fun i h1 h2 => h i (by omega) h2, h _ (by omega) (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi hin
    by_cases e : i = n-1-j
    · subst e; exact h2
    · exact h1 i (by omega) hin

section

variable {lim : Limits} {P : Program} {d : ℕ}

open Classical in
theorem osx2_sub_iter (E : SmEnv) (n a b : ℕ) (ha : a < 2^n) (hb : b < 2^n) (s0 : SlSt)
    (h10 : s0.ρ 10 = a) (h11 : s0.ρ 11 = b) (h12 : s0.ρ 12 = 2^n) (h13 : s0.ρ 13 = n)
    (h17 : s0.ρ 17 = 1) :
    ∀ j ≤ n, ∀ s, s = smIter E osx2SubBody 14 s0 j →
      (s.ρ 10 = a*2^j % 2^n ∧ s.ρ 11 = b*2^j % 2^n ∧ s.ρ 12 = 2^n ∧ s.ρ 13 = n ∧ s.ρ 14 = j ∧
      s.ρ 17 = (if osx2SubUp n j a b then 1 else 0) ∧ s.μ = s0.μ ∧ s.r = s0.r) ∧
      (∀ x, x < 10 → s.ρ x = s0.ρ x) ∧ (∀ x, 20 ≤ x → s.ρ x = s0.ρ x) := by
  intro j
  induction j with
  | zero =>
    intro _ s hs
    subst hs
    simp [smIter, osx2SubUp_zero, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, h10, h11, h12, h13, h17,
      Function.update_apply]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> (intro h; omega)
  | succ j ih =>
    intro hj s hs
    obtain ⟨⟨h0, h1, h2, h3, h4, h7, hm, hr⟩, hlo, hhi⟩ := ih (by omega) _ rfl
    subst hs
    simp only [smIter]
    generalize smIter E osx2SubBody 14 s0 j = s' at *
    have fr : ∀ x, (x < 10 ∨ 20 ≤ x) → (smRun E osx2SubBody s').ρ x = s'.ρ x := fun x hx =>
      smRun_ρ_ne E _ s' (by
        intro a ha
        simp only [osx2SubBody, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Sm.dest] <;> omega)
    obtain ⟨da, ta⟩ := osx2_dbl a n j (by omega)
    obtain ⟨db, tb⟩ := osx2_dbl b n j (by omega)
    have hs := osx2SubUp_succ n j a b (by omega)
    have hx : (a / 2^(n-1-j)) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hy : (b / 2^(n-1-j)) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
    rotate_left
    · simp only [Function.update_apply]; rw [if_neg (by omega), fr x (Or.inl hx), hlo x hx]
    · simp only [Function.update_apply]; rw [if_neg (by omega), fr x (Or.inr hx), hhi x hx]
    generalize a*2^j % 2^n = c at *
    generalize a*2^(j+1) % 2^n = c' at *
    generalize b*2^j % 2^n = e at *
    generalize b*2^(j+1) % 2^n = e' at *
    generalize (a / 2^(n-1-j)) % 2 = x at *
    generalize (b / 2^(n-1-j)) % 2 = y at *
    by_cases ca : 2^n ≤ c+c <;> by_cases cb : 2^n ≤ e+e <;> by_cases hU : osx2SubUp n j a b <;>
      by_cases hV : osx2SubUp n (j+1) a b
    all_goals (try simp only [ca, cb, if_true, if_false] at da db ta tb)
    all_goals (try simp only [hU, hV, true_and, false_and] at hs)
    all_goals (try simp only [true_iff, false_iff, iff_true, iff_false, not_le, not_lt,
      not_true_eq_false, not_false_eq_true] at ta tb hs)
    all_goals
      simp [smRun, osx2SubBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h1, h2, h3, h4, h7,
        hm, hr, ca, cb, hU, hV]
    all_goals (try omega)

theorem osx2_sub_ok (E : SmEnv) (B n a b j : ℕ) (hj : j < n) (hnB : 2^n*2+1 ≤ B) (s : SlSt)
    (h10 : s.ρ 10 = a*2^j % 2^n) (h11 : s.ρ 11 = b*2^j % 2^n) (h12 : s.ρ 12 = 2^n) :
    smOk E lim P d B osx2SubBody s := by
  have hc : a*2^j % 2^n < 2^n := Nat.mod_lt _ (by positivity)
  have he : b*2^j % 2^n < 2^n := Nat.mod_lt _ (by positivity)
  generalize a*2^j % 2^n = c at *
  generalize b*2^j % 2^n = e at *
  by_cases ca : 2^n ≤ c+c <;> by_cases cb : 2^n ≤ e+e
  all_goals
    simp [smOk, osx2SubBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, h10, h11,
      h12, ca, cb]
  all_goals (try omega)

theorem osx2_sub_cost (E : SmEnv) (s : SlSt) : smCost E osx2SubBody s = 46 := by
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, osx2SubBody]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5Fmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5 (`sreq`): the leaf procedures and their specifications

Status: skeleton (see `FrontierH2_Q3_OwnerShellsX5Parts`).

`sreq` is a library of eleven procedures. Each leaf is specified by an `OS5Fn`: guard `hyp`,
result `O`, memory `M`, live set `R`, clock `T` (the proof uses `c*T`).

| proc | args | does |
|---|---|---|
| row | `sites,row,qw,f,out` | one pass over partition row: writes `[priv, n, 2^n]` at `out`, returns `n` |
| sub | `n,a,b,pw` | `1` iff `a ⊆ b` bitwise (`n` doubling steps) |
| find | `ptr,len,stride,n,pw,priv` | first `i<len` with mask word `ptr+i*stride ⊆ priv` (else `len`); calls sub |
| eq | `a,b,m` | `1` iff `m` words agree |
| scan | `ptr,len,stride,z,m` | first `i<len` whose first `m` words agree with those at `z`; calls eq |
| dec | `n,pw,m,dv,dst,dummy` | writes `dv` at `dst+j` for every set bit `j<n` of `m` (else `0` at `dummy`) |
| fill | `dst,len,v` | `mem[dst..dst+len) := v-1` (`stm1`) |
| sha | `n,pw,L,path,priv,dst,dummy` | `d ≤ L`: `dec` of the shell mask `d` |
| pre | `L,cat,z,g,pre` | `t ≤ L`: prefix index at depth `t` (`scan`, gated by `g`) |
| unit | `sites,row,qw,f,ws,cat,L,nmax,sh,pre` | the unit: row, find, gating, fill, sha, pre |
| req | `r₀,z,cat,sh,pre,ws` | the request: headers, loop over units |
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

/-- A leaf: guard, result, memory, live set, clock. -/
structure OS5Fn where
  hyp : Limits → ℕ → List ℕ → (ℕ → ℤ) → Set ℤ → Prop
  O : List ℕ → (ℕ → ℤ) → ℕ
  M : List ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  R : List ℕ → Set ℤ → Set ℤ
  T : List ℕ → ℕ

/-- The call `p(args)` meets the leaf `F` with constant `c`. -/
def OS5Fn.Spec (F : OS5Fn) (c : ℕ) (P : Program) (p : ℕ) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (args : List ℕ) (μ : ℕ → ℤ) (r r0 : Set ℤ), Std lim →
    F.hyp lim d args μ r → r ⊆ r0 →
    IMeets lim P p d (args.map fun z : ℕ => (z : ℤ)) μ r0 (c*F.T args)
      (fun ret μ' r' => ret = ((F.O args μ : ℕ) : ℤ) ∧ μ' = F.M args μ ∧ F.R args r ⊆ r')

/-- Argument `i`. -/
def osx5A (args : List ℕ) (i : ℕ) : ℕ := args.getD i 0

/-- `m` cells at `a`: below the space, live, nonnegative and at most `bd`. -/
def osx5Rd (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) (a m bd : ℕ) : Prop :=
  ∀ i < m, a+i < lim.space ∧ ((a+i : ℕ) : ℤ) ∈ r ∧ 0 ≤ μ (a+i) ∧ μ (a+i) ≤ bd

/-- Bit `j` of `m`. -/
def osx5Bit (m j : ℕ) : Prop := (m / 2^j) % 2 = 1

/-- Every bit below `n` of `a` is at most that of `b`. -/
def osx5Sub (n a b : ℕ) : Prop := ∀ i < n, (a/2^i)%2 ≤ (b/2^i)%2

/-- First index `< len` with the property, else `len`. -/
def osx5First (len : ℕ) (p : ℕ → Prop) : ℕ :=
  if h : ∃ i, i < len ∧ p i then Nat.find h else len

/-- The row pass after `i` sites: `(n, priv mask)`. -/
def osx5Row (μ : ℕ → ℤ) (row qw f : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | i+1 =>
    if μ (row+i) = (f : ℤ) then
      ((osx5Row μ row qw f i).1+1,
        (osx5Row μ row qw f i).2 + (if μ (qw+i) = 0 then 2^(osx5Row μ row qw f i).1 else 0))
    else osx5Row μ row qw f i

/-- The `row` memory: `[priv, n, 2^n]` at `out`. -/
def osx5RowMem (μ : ℕ → ℤ) (sites row qw f out : ℕ) : ℕ → ℤ := fun y =>
  if y = out then (((osx5Row μ row qw f sites).2 : ℕ) : ℤ)
  else if y = out+1 then (((osx5Row μ row qw f sites).1 : ℕ) : ℤ)
  else if y = out+2 then ((2^(osx5Row μ row qw f sites).1 : ℕ) : ℤ) else μ y

def osx5RowFn : OS5Fn where
  hyp lim d a μ r := osx5A a 4+3 ≤ lim.space ∧
    osx5Rd lim μ r (osx5A a 1) (osx5A a 0) (osx5A a 0+4) ∧
    osx5Rd lim μ r (osx5A a 2) (osx5A a 0) (osx5A a 0+4) ∧ osx5A a 3 ≤ osx5A a 0+4 ∧
    ((2^osx5A a 0*2+osx5A a 0+16 : ℕ) : ℤ) ≤ lim.word
  O a μ := (osx5Row μ (osx5A a 1) (osx5A a 2) (osx5A a 3) (osx5A a 0)).1
  M a μ := osx5RowMem μ (osx5A a 0) (osx5A a 1) (osx5A a 2) (osx5A a 3) (osx5A a 4)
  R a r := r ∪ m3cells (osx5A a 4) 3
  T a := osx5A a 0+1

def osx5SubFn : OS5Fn where
  hyp lim d a μ r := osx5A a 3 = 2^osx5A a 0 ∧ osx5A a 1 < 2^osx5A a 0 ∧
    osx5A a 2 < 2^osx5A a 0 ∧ ((2^osx5A a 0*2+osx5A a 0+16 : ℕ) : ℤ) ≤ lim.word
  O a μ := if osx5Sub (osx5A a 0) (osx5A a 1) (osx5A a 2) then 1 else 0
  M a μ := μ
  R a r := r
  T a := osx5A a 0+1

/-- The first index of catalog `L` whose mask lies in `priv`. -/
def osx5FindIdx (μ : ℕ → ℤ) (ptr len stride n priv : ℕ) : ℕ :=
  osx5First len fun i => osx5Sub n (μ (ptr+i*stride)).toNat priv

def osx5FindFn : OS5Fn where
  hyp lim d a μ r := d+1 ≤ lim.depth ∧ osx5A a 4 = 2^osx5A a 3 ∧ osx5A a 5 < 2^osx5A a 3 ∧
    (∀ i < osx5A a 1, osx5Rd lim μ r (osx5A a 0+i*osx5A a 2) 1 (2^osx5A a 3-1)) ∧
    ((2^osx5A a 3*2+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word ∧ ((osx5A a 1 : ℕ) : ℤ) ≤ lim.word
  O a μ := osx5FindIdx μ (osx5A a 0) (osx5A a 1) (osx5A a 2) (osx5A a 3) (osx5A a 5)
  M a μ := μ
  R a r := r
  T a := (osx5A a 1+1)*(osx5A a 3+2)

def osx5EqFn : OS5Fn where
  hyp lim d a μ r := osx5Rd lim μ r (osx5A a 0) (osx5A a 2) lim.word.toNat ∧
    osx5Rd lim μ r (osx5A a 1) (osx5A a 2) lim.word.toNat
  O a μ := if ∀ k < osx5A a 2, μ (osx5A a 0+k) = μ (osx5A a 1+k) then 1 else 0
  M a μ := μ
  R a r := r
  T a := osx5A a 2+1

/-- The first entry of the catalog at `ptr` whose first `m` words agree with those at `z`. -/
def osx5ScanIdx (μ : ℕ → ℤ) (ptr len stride z m : ℕ) : ℕ :=
  osx5First len fun i => ∀ k < m, μ (ptr+i*stride+k) = μ (z+k)

def osx5ScanFn : OS5Fn where
  hyp lim d a μ r := d+1 ≤ lim.depth ∧ ((osx5A a 1 : ℕ) : ℤ) ≤ lim.word ∧
    (∀ i < osx5A a 1, osx5Rd lim μ r (osx5A a 0+i*osx5A a 2) (osx5A a 4) lim.word.toNat ∧
      osx5A a 0+i*osx5A a 2 ≤ lim.word.toNat) ∧
    osx5Rd lim μ r (osx5A a 3) (osx5A a 4) lim.word.toNat
  O a μ := osx5ScanIdx μ (osx5A a 0) (osx5A a 1) (osx5A a 2) (osx5A a 3) (osx5A a 4)
  M a μ := μ
  R a r := r
  T a := (osx5A a 1+1)*(osx5A a 4+2)

/-- `dec`: `dv` at every set bit, `0` at `dummy` if some bit is clear. -/
def osx5DecMem (μ : ℕ → ℤ) (n m dv dst dummy : ℕ) : ℕ → ℤ := fun y =>
  if ∃ j < n, y = dst+j ∧ osx5Bit m j then (dv : ℤ)
  else if y = dummy ∧ ∃ j < n, ¬ osx5Bit m j then 0 else μ y

def osx5DecFn : OS5Fn where
  hyp lim d a μ r := osx5A a 1 = 2^osx5A a 0 ∧ osx5A a 2 < 2^osx5A a 0 ∧
    osx5A a 4+osx5A a 0 ≤ lim.space ∧ osx5A a 5 < lim.space ∧
    (osx5A a 5 < osx5A a 4 ∨ osx5A a 4+osx5A a 0 ≤ osx5A a 5) ∧ osx5A a 3 ≤ lim.word.toNat ∧
    ((2^osx5A a 0*2+osx5A a 0+16 : ℕ) : ℤ) ≤ lim.word
  O a μ := 0
  M a μ := osx5DecMem μ (osx5A a 0) (osx5A a 2) (osx5A a 3) (osx5A a 4) (osx5A a 5)
  R a r := r
  T a := osx5A a 0+1

def osx5FillFn : OS5Fn where
  hyp lim d a μ r := osx5A a 0+osx5A a 1 ≤ lim.space ∧ osx5A a 2 ≤ lim.word.toNat
  O a μ := osx5A a 0
  M a μ := fun y => if osx5A a 0 ≤ y ∧ y < osx5A a 0+osx5A a 1 then ((osx5A a 2 : ℕ) : ℤ)-1 else μ y
  R a r := r ∪ m3cells (osx5A a 0) (osx5A a 1)
  T a := osx5A a 1+1

/-- The shell mask `d` of the path words at `path`: levels at words `L-d`. -/
def osx5ShMask (μ : ℕ → ℤ) (L path priv d : ℕ) : ℕ :=
  if d < L then (μ (path+(L-d-1))).toNat - (μ (path+(L-d))).toNat else priv - (μ path).toNat

/-- The memory after the first `e` shell decodings. -/
def osx5ShMem (μ0 : ℕ → ℤ) (n L path priv dst dummy : ℕ) : ℕ → (ℕ → ℤ)
  | 0 => μ0
  | e+1 => osx5DecMem (osx5ShMem μ0 n L path priv dst dummy e) n (osx5ShMask μ0 L path priv e) e dst
      dummy

def osx5ShaFn : OS5Fn where
  hyp lim d a μ r := d+1 ≤ lim.depth ∧ osx5A a 1 = 2^osx5A a 0 ∧ osx5A a 4 < 2^osx5A a 0 ∧
    osx5Rd lim μ r (osx5A a 3) (osx5A a 2+1) (2^osx5A a 0-1) ∧
    osx5A a 5+osx5A a 0 ≤ lim.space ∧ osx5A a 6 < lim.space ∧
    (osx5A a 6 < osx5A a 5 ∨ osx5A a 5+osx5A a 0 ≤ osx5A a 6) ∧
    (∀ j < osx5A a 2+1, osx5A a 3+j < osx5A a 5 ∨ osx5A a 5+osx5A a 0 ≤ osx5A a 3+j) ∧
    (∀ j < osx5A a 2+1, osx5A a 3+j ≠ osx5A a 6) ∧ osx5A a 2 ≤ lim.word.toNat ∧
    (∀ e < osx5A a 2, μ (osx5A a 3+(osx5A a 2-e)) ≤ μ (osx5A a 3+(osx5A a 2-e-1))) ∧
    μ (osx5A a 3) ≤ ((osx5A a 4 : ℕ) : ℤ) ∧
    ((2^osx5A a 0*2+osx5A a 0+osx5A a 2+16 : ℕ) : ℤ) ≤ lim.word
  O a μ := 0
  M a μ := osx5ShMem μ (osx5A a 0) (osx5A a 2) (osx5A a 3) (osx5A a 4) (osx5A a 5) (osx5A a 6)
    (osx5A a 2+1)
  R a r := r
  T a := (osx5A a 2+1)*(osx5A a 0+3)+1

/-- Disjoint cell ranges. -/
def osx5Disj (a la b lb : ℕ) : Prop := a+la ≤ b ∨ b+lb ≤ a

/-- Pointer and length of catalog level `t` at the index `cat`. -/
def osx5Ptr (μ : ℕ → ℤ) (cat t : ℕ) : ℕ := (μ (cat+2*t)).toNat
def osx5Len (μ : ℕ → ℤ) (cat t : ℕ) : ℕ := (μ (cat+2*t+1)).toNat

/-- The prefix index at depth `t` (`-1` if none or ungated). -/
def osx5PreVal (μ : ℕ → ℤ) (L cat z g t : ℕ) : ℤ :=
  if osx5ScanIdx μ (osx5Ptr μ cat t) (g*osx5Len μ cat t) (L+2) (z+(L-t)) (t+1) =
    g*osx5Len μ cat t then -1
  else ((osx5ScanIdx μ (osx5Ptr μ cat t) (g*osx5Len μ cat t) (L+2) (z+(L-t)) (t+1) : ℕ) : ℤ)

/-- Catalog facts read by the prefix scans of a unit with `n` sites. -/
def osx5CatOk (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) (L cat n : ℕ) : Prop :=
  osx5Rd lim μ r cat (2*(L+1)) lim.word.toNat ∧ ∀ t ≤ L,
    osx5Len μ cat t ≤ (n+2)^t*2^n ∧ (∀ i < osx5Len μ cat t,
      osx5Rd lim μ r (osx5Ptr μ cat t+i*(L+2)) (L+2) (2^n-1))

/-- `pre(L, cat, z, g, pre, n)`: the prefix indices of the path words at `z` (gated by `g`). -/
def osx5PreFn : OS5Fn where
  hyp lim d a μ r := d+2 ≤ lim.depth ∧ osx5A a 3 ≤ 1 ∧ osx5CatOk lim μ r (osx5A a 0) (osx5A a 1)
      (osx5A a 5) ∧ osx5Rd lim μ r (osx5A a 2) (osx5A a 0+1) (2^osx5A a 5-1) ∧
    osx5A a 4+osx5A a 0+1 ≤ lim.space ∧
    (∀ t ≤ osx5A a 0, osx5Disj (osx5A a 4) (osx5A a 0+1) (osx5A a 1) (2*(osx5A a 0+1)) ∧
      osx5Disj (osx5A a 4) (osx5A a 0+1) (osx5Ptr μ (osx5A a 1) t)
        (osx5Len μ (osx5A a 1) t*(osx5A a 0+2)) ∧
      osx5Disj (osx5A a 4) (osx5A a 0+1) (osx5A a 2) (osx5A a 0+1)) ∧
    ((2^osx5A a 5*2+osx5A a 5+osx5A a 0+16 : ℕ) : ℤ) ≤ lim.word
  O a μ := 0
  M a μ := fun y => if osx5A a 4 ≤ y ∧ y < osx5A a 4+osx5A a 0+1 then
    osx5PreVal μ (osx5A a 0) (osx5A a 1) (osx5A a 2) (osx5A a 3) (y-osx5A a 4) else μ y
  R a r := r ∪ m3cells (osx5A a 4) (osx5A a 0+1)
  T a := (osx5A a 0+1)*(((osx5A a 5+2)^osx5A a 0*2^osx5A a 5+1)*(osx5A a 0+4)+4)

/-- Catalog level `L` entries have nested masks: the path words are monotone. -/
def osx5CatMono (μ : ℕ → ℤ) (cat L : ℕ) : Prop :=
  ∀ i < osx5Len μ cat L, ∀ e < L,
    μ (osx5Ptr μ cat L+i*(L+2)+(L-e)) ≤ μ (osx5Ptr μ cat L+i*(L+2)+(L-e-1))

/-- The memory after `unit(n, ws, cat, L, nmax, sh, pre)`. -/
def osx5UnitMem (μ : ℕ → ℤ) (n ws cat L nmax sh pre : ℕ) : ℕ → ℤ :=
  let priv := (μ ws).toNat
  let pw := (μ (ws+2)).toNat
  let ptr := osx5Ptr μ cat L
  let len := osx5Len μ cat L
  let idx := osx5FindIdx μ ptr len (L+2) n priv
  let fd := decide (idx < len)
  let path := if fd then ptr+idx*(L+2) else ws+3
  let priv' := if fd then priv else 0
  let g := if fd then 1 else 0
  let μ1 := osx5FillFn.M [ws+3, L+2, 1] μ
  let μ2 := osx5FillFn.M [sh, nmax, 0] μ1
  let μ3 := osx5ShaFn.M [n, pw, L, path, priv', sh, ws+L+5] μ2
  osx5PreFn.M [L, cat, path, g, pre, n] μ3

/-- `unit(n, ws, cat, L, nmax, sh, pre)`: after `row` (`[priv, n, 2^n]` at `ws`), the shells
and prefix indices of one unit (`sh`: `nmax` cells, `pre`: `L+1` cells). -/
def osx5UnitFn : OS5Fn where
  hyp lim d a μ r := d+3 ≤ lim.depth ∧ osx5A a 0 ≤ osx5A a 4 ∧
    osx5Rd lim μ r (osx5A a 1) 3 (2^osx5A a 0) ∧ μ (osx5A a 1+2) = ((2^osx5A a 0 : ℕ) : ℤ) ∧
    μ (osx5A a 1) < 2^osx5A a 0 ∧ osx5A a 1+osx5A a 3+6 ≤ lim.space ∧
    osx5A a 5+osx5A a 4 ≤ lim.space ∧ osx5A a 6+osx5A a 3+1 ≤ lim.space ∧
    osx5CatOk lim μ r (osx5A a 3) (osx5A a 2) (osx5A a 0) ∧
    osx5CatMono μ (osx5A a 2) (osx5A a 3) ∧
    osx5Disj (osx5A a 1) (osx5A a 3+6) (osx5A a 5) (osx5A a 4) ∧
    osx5Disj (osx5A a 1) (osx5A a 3+6) (osx5A a 6) (osx5A a 3+1) ∧
    osx5Disj (osx5A a 5) (osx5A a 4) (osx5A a 6) (osx5A a 3+1) ∧
    (∀ t ≤ osx5A a 3, osx5Disj (osx5A a 1) (osx5A a 3+6) (osx5A a 2) (2*(osx5A a 3+1)) ∧
      osx5Disj (osx5A a 5) (osx5A a 4) (osx5A a 2) (2*(osx5A a 3+1)) ∧
      osx5Disj (osx5A a 6) (osx5A a 3+1) (osx5A a 2) (2*(osx5A a 3+1)) ∧
      osx5Disj (osx5A a 1) (osx5A a 3+6) (osx5Ptr μ (osx5A a 2) t)
        (osx5Len μ (osx5A a 2) t*(osx5A a 3+2)) ∧
      osx5Disj (osx5A a 5) (osx5A a 4) (osx5Ptr μ (osx5A a 2) t)
        (osx5Len μ (osx5A a 2) t*(osx5A a 3+2)) ∧
      osx5Disj (osx5A a 6) (osx5A a 3+1) (osx5Ptr μ (osx5A a 2) t)
        (osx5Len μ (osx5A a 2) t*(osx5A a 3+2))) ∧
    ((2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word
  O a μ := 0
  M a μ := osx5UnitMem μ (osx5A a 0) (osx5A a 1) (osx5A a 2) (osx5A a 3) (osx5A a 4) (osx5A a 5)
    (osx5A a 6)
  R a r := r ∪ m3cells (osx5A a 1+3) (osx5A a 3+2) ∪ m3cells (osx5A a 5) (osx5A a 4) ∪
    m3cells (osx5A a 6) (osx5A a 3+1)
  T a := h2Q3OSReqW (osx5A a 0) (osx5A a 3)+osx5A a 4+osx5A a 3+2

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5Parts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! STATUS (X5 agent): proved leaves (`*_done`): row (X5Row), sub (X5Sub), eq (X5Eq), fill (X5Fill),
dec (X5Dec), find (X5Find), scan (X5Scan), sha (X5ShaSpec), pre (X5PreSpec), unit (X5UnitDone, with the
distinctness hypothesis `b1..b4` pairwise distinct); generic call env in X5Call. Remaining: req and
the generic assembly (X5Final). Word hyps of dec/sha/unit are value-only; sha and unit carry the
monotonicity hyps (`osx5CatMono` for unit). -/
/-!
# shells X5 (`sreq`): leaf stubs and the assembly

Library slots (relative to `A.sreq`): `0 req, 1 unit, 2 find, 3 sub, 4 scan, 5 eq, 6 dec,
7 fill, 8 sha, 9 pre, 10 row`. Call depth: `req(d) → unit(d+1) → pre(d+2) → scan(d+3) → eq(d+4)`.

Leaves (each in `FrontierH2_Q3_OwnerShellsX5*.lean`, prefix `osx5_`): `row`, `sub`, `eq`, `dec`,
`fill` (straight loops), `find`, `scan`, `sha` (loop calling one leaf), `pre`, `unit`, `req` (the
math bridge to `H2Q3OSReqSpec`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5_row : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5RowFn.Spec c P p := by
  sorry

theorem osx5_sub : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5SubFn.Spec c P p := by
  sorry

theorem osx5_eq : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5EqFn.Spec c P p := by
  sorry

theorem osx5_dec : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5DecFn.Spec c P p := by
  sorry

theorem osx5_fill : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5FillFn.Spec c P p := by
  sorry

theorem osx5_find (c1 : ℕ) : ∃ (s : ℕ → Stmt) (c : ℕ), ∀ P p b, P[p]? = some (s b) →
    osx5SubFn.Spec c1 P b → osx5FindFn.Spec c P p := by
  sorry

theorem osx5_scan (c1 : ℕ) : ∃ (s : ℕ → Stmt) (c : ℕ), ∀ P p b, P[p]? = some (s b) →
    osx5EqFn.Spec c1 P b → osx5ScanFn.Spec c P p := by
  sorry

theorem osx5_sha (c1 : ℕ) : ∃ (s : ℕ → Stmt) (c : ℕ), ∀ P p b, P[p]? = some (s b) →
    osx5DecFn.Spec c1 P b → osx5ShaFn.Spec c P p := by
  sorry

theorem osx5_pre (c1 : ℕ) : ∃ (s : ℕ → Stmt) (c : ℕ), ∀ P p b, P[p]? = some (s b) →
    osx5ScanFn.Spec c1 P b → osx5PreFn.Spec c P p := by
  sorry

theorem osx5_unit (c1 c2 c3 c4 : ℕ) : ∃ (s : ℕ → ℕ → ℕ → ℕ → Stmt) (c : ℕ),
    ∀ P p b1 b2 b3 b4, P[p]? = some (s b1 b2 b3 b4) →
      (b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4) → osx5FindFn.Spec c1 P b1 →
      osx5FillFn.Spec c2 P b2 → osx5ShaFn.Spec c3 P b3 → osx5PreFn.Spec c4 P b4 →
      osx5UnitFn.Spec c P p := by
  sorry

theorem osx5_req (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (c1 c2 : ℕ) :
    ∃ (s : ℕ → ℕ → Stmt) (c : ℕ), ∀ (A : H2Q3OSAddr) P b1 b2, P[A.sreq]? = some (s b1 b2) →
      b1 ≠ b2 → osx5RowFn.Spec c1 P b1 → osx5UnitFn.Spec c2 P b2 → H2Q3OSReqSpec C Q ps c A P := by
  sorry

theorem h2q3os_x5_sreq_of_parts : type_of% @h2q3os_x5_sreq := by
  intro C Q ps
  obtain ⟨sSub, cSub, hSub⟩ := osx5_sub
  obtain ⟨sEq, cEq, hEq⟩ := osx5_eq
  obtain ⟨sDec, cDec, hDec⟩ := osx5_dec
  obtain ⟨sFill, cFill, hFill⟩ := osx5_fill
  obtain ⟨sRow, cRow, hRow⟩ := osx5_row
  obtain ⟨sFind, cFind, hFind⟩ := osx5_find cSub
  obtain ⟨sScan, cScan, hScan⟩ := osx5_scan cEq
  obtain ⟨sSha, cSha, hSha⟩ := osx5_sha cDec
  obtain ⟨sPre, cPre, hPre⟩ := osx5_pre cScan
  obtain ⟨sUnit, cUnit, hUnit⟩ := osx5_unit cFind cFill cSha cPre
  obtain ⟨sReq, cReq, hReq⟩ := osx5_req C Q ps cRow cUnit
  refine ⟨cReq, ⟨⟨fun A => [sReq (A.sreq+10) (A.sreq+1), sUnit (A.sreq+2) (A.sreq+7) (A.sreq+8)
    (A.sreq+9), sFind (A.sreq+3), sSub, sScan (A.sreq+5), sEq, sDec, sFill, sSha (A.sreq+6),
    sPre (A.sreq+4), sRow], 11, fun A => rfl, fun _ => 0, ?_⟩⟩⟩
  intro A P base hown hinst _
  have hA : A.sreq = base := by simpa using hown 0
  subst hA
  have g0 : P[A.sreq]? = some (sReq (A.sreq+10) (A.sreq+1)) := by simpa using hinst 0 (by simp)
  have g1 : P[A.sreq+1]? = some (sUnit (A.sreq+2) (A.sreq+7) (A.sreq+8) (A.sreq+9)) := by
    simpa using hinst 1 (by simp)
  have g2 : P[A.sreq+2]? = some (sFind (A.sreq+3)) := by simpa using hinst 2 (by simp)
  have g3 : P[A.sreq+3]? = some sSub := by simpa using hinst 3 (by simp)
  have g4 : P[A.sreq+4]? = some (sScan (A.sreq+5)) := by simpa using hinst 4 (by simp)
  have g5 : P[A.sreq+5]? = some sEq := by simpa using hinst 5 (by simp)
  have g6 : P[A.sreq+6]? = some sDec := by simpa using hinst 6 (by simp)
  have g7 : P[A.sreq+7]? = some sFill := by simpa using hinst 7 (by simp)
  have g8 : P[A.sreq+8]? = some (sSha (A.sreq+6)) := by simpa using hinst 8 (by simp)
  have g9 : P[A.sreq+9]? = some (sPre (A.sreq+4)) := by simpa using hinst 9 (by simp)
  have g10 : P[A.sreq+10]? = some sRow := by simpa using hinst 10 (by simp)
  have hs : osx5SubFn.Spec cSub P (A.sreq+3) := hSub P _ g3
  have he : osx5EqFn.Spec cEq P (A.sreq+5) := hEq P _ g5
  have hd : osx5DecFn.Spec cDec P (A.sreq+6) := hDec P _ g6
  have hf : osx5FillFn.Spec cFill P (A.sreq+7) := hFill P _ g7
  have hr : osx5RowFn.Spec cRow P (A.sreq+10) := hRow P _ g10
  have hfi : osx5FindFn.Spec cFind P (A.sreq+2) := hFind P _ _ g2 hs
  have hsc : osx5ScanFn.Spec cScan P (A.sreq+4) := hScan P _ _ g4 he
  have hsh : osx5ShaFn.Spec cSha P (A.sreq+8) := hSha P _ _ g8 hd
  have hp : osx5PreFn.Spec cPre P (A.sreq+9) := hPre P _ _ g9 hsc
  have hu : osx5UnitFn.Spec cUnit P (A.sreq+1) := hUnit P _ _ _ _ _ g1 (by omega) hfi hf hsh hp
  exact hReq A P _ _ g0 (by omega) hr hu

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5Final` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the generic assembly

`osx5_sreq_final`: `h2q3os_x5_sreq` from the eleven leaf statements (each is `type_of%` of the
Parts stub, so the `*_done` theorems plug in).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5_sreq_final (osx5_row : type_of% @osx5_row) (osx5_sub : type_of% @osx5_sub)
    (osx5_eq : type_of% @osx5_eq) (osx5_dec : type_of% @osx5_dec)
    (osx5_fill : type_of% @osx5_fill) (osx5_find : type_of% @osx5_find)
    (osx5_scan : type_of% @osx5_scan) (osx5_sha : type_of% @osx5_sha)
    (osx5_pre : type_of% @osx5_pre) (osx5_unit : type_of% @osx5_unit)
    (osx5_req : type_of% @osx5_req) : type_of% @h2q3os_x5_sreq := by
  intro C Q ps
  obtain ⟨sSub, cSub, hSub⟩ := osx5_sub
  obtain ⟨sEq, cEq, hEq⟩ := osx5_eq
  obtain ⟨sDec, cDec, hDec⟩ := osx5_dec
  obtain ⟨sFill, cFill, hFill⟩ := osx5_fill
  obtain ⟨sRow, cRow, hRow⟩ := osx5_row
  obtain ⟨sFind, cFind, hFind⟩ := osx5_find cSub
  obtain ⟨sScan, cScan, hScan⟩ := osx5_scan cEq
  obtain ⟨sSha, cSha, hSha⟩ := osx5_sha cDec
  obtain ⟨sPre, cPre, hPre⟩ := osx5_pre cScan
  obtain ⟨sUnit, cUnit, hUnit⟩ := osx5_unit cFind cFill cSha cPre
  obtain ⟨sReq, cReq, hReq⟩ := osx5_req C Q ps cRow cUnit
  refine ⟨cReq, ⟨⟨fun A => [sReq (A.sreq+10) (A.sreq+1), sUnit (A.sreq+2) (A.sreq+7) (A.sreq+8)
    (A.sreq+9), sFind (A.sreq+3), sSub, sScan (A.sreq+5), sEq, sDec, sFill, sSha (A.sreq+6),
    sPre (A.sreq+4), sRow], 11, fun A => rfl, fun _ => 0, ?_⟩⟩⟩
  intro A P base hown hinst _
  have hA : A.sreq = base := by simpa using hown 0
  subst hA
  have g0 : P[A.sreq]? = some (sReq (A.sreq+10) (A.sreq+1)) := by simpa using hinst 0 (by simp)
  have g1 : P[A.sreq+1]? = some (sUnit (A.sreq+2) (A.sreq+7) (A.sreq+8) (A.sreq+9)) := by
    simpa using hinst 1 (by simp)
  have g2 : P[A.sreq+2]? = some (sFind (A.sreq+3)) := by simpa using hinst 2 (by simp)
  have g3 : P[A.sreq+3]? = some sSub := by simpa using hinst 3 (by simp)
  have g4 : P[A.sreq+4]? = some (sScan (A.sreq+5)) := by simpa using hinst 4 (by simp)
  have g5 : P[A.sreq+5]? = some sEq := by simpa using hinst 5 (by simp)
  have g6 : P[A.sreq+6]? = some sDec := by simpa using hinst 6 (by simp)
  have g7 : P[A.sreq+7]? = some sFill := by simpa using hinst 7 (by simp)
  have g8 : P[A.sreq+8]? = some (sSha (A.sreq+6)) := by simpa using hinst 8 (by simp)
  have g9 : P[A.sreq+9]? = some (sPre (A.sreq+4)) := by simpa using hinst 9 (by simp)
  have g10 : P[A.sreq+10]? = some sRow := by simpa using hinst 10 (by simp)
  have hs : osx5SubFn.Spec cSub P (A.sreq+3) := hSub P _ g3
  have he : osx5EqFn.Spec cEq P (A.sreq+5) := hEq P _ g5
  have hd : osx5DecFn.Spec cDec P (A.sreq+6) := hDec P _ g6
  have hf : osx5FillFn.Spec cFill P (A.sreq+7) := hFill P _ g7
  have hr : osx5RowFn.Spec cRow P (A.sreq+10) := hRow P _ g10
  have hfi : osx5FindFn.Spec cFind P (A.sreq+2) := hFind P _ _ g2 hs
  have hsc : osx5ScanFn.Spec cScan P (A.sreq+4) := hScan P _ _ g4 he
  have hsh : osx5ShaFn.Spec cSha P (A.sreq+8) := hSha P _ _ g8 hd
  have hp : osx5PreFn.Spec cPre P (A.sreq+9) := hPre P _ _ g9 hsc
  have hu : osx5UnitFn.Spec cUnit P (A.sreq+1) := hUnit P _ _ _ _ _ g1 (by omega) hfi hf hsh hp
  exact hReq A P _ _ g0 (by omega) hr hu


end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5Row` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `row` leaf

Registers `0 sites, 1 row, 2 qw, 3 f, 4 out, 5 n, 6 pw, 7 priv, 8 a, 9 flag, 10 letter, 11 zero,
12 i`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def osx5E0 : SmEnv := ⟨fun _ _ _ => 0, fun _ _ μ => μ, fun _ _ r => r, fun _ _ => 0⟩

def osx5RowPre : List Sm := [.set 5 (k 0), .set 6 (k 1), .set 7 (k 0)]

def osx5RowBody : List Sm :=
  [.ld 8 (v 1 +' v 12), .ld 10 (v 2 +' v 12), .set 9 (k 0), .cset (.eq (v 8) (v 3)) 9 (k 1),
   .set 11 (k 0), .cset (.eq (v 10) (k 0)) 11 (k 1),
   .set 7 (v 7 +' ((v 9 *' v 11) *' v 6)), .set 5 (v 5 +' v 9), .set 6 (v 6 +' (v 9 *' v 6))]

def osx5RowPost : List Sm :=
  [.st (v 4) (v 7), .st (v 4 +' k 1) (v 5), .st (v 4 +' k 2) (v 6), .set 0 (v 5)]

def osx5RowS : Stmt :=
  smStmt osx5RowPre ;; (Stmt.for 12 (v 0) (smStmt osx5RowBody) ;; smStmt osx5RowPost)

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Row-pass state facts. -/
def osx5RowI (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = osx5A a 1 ∧ s.ρ 2 = osx5A a 2 ∧ s.ρ 3 = osx5A a 3 ∧
  s.ρ 4 = osx5A a 4 ∧ s.ρ 12 = j ∧
  s.ρ 5 = (osx5Row μ (osx5A a 1) (osx5A a 2) (osx5A a 3) j).1 ∧
  s.ρ 7 = (osx5Row μ (osx5A a 1) (osx5A a 2) (osx5A a 3) j).2 ∧
  s.ρ 6 = 2^(osx5Row μ (osx5A a 1) (osx5A a 2) (osx5A a 3) j).1 ∧ s.μ = μ ∧ s.r = r0

theorem osx5Row_le (μ : ℕ → ℤ) (row qw f : ℕ) : ∀ j,
    (osx5Row μ row qw f j).1 ≤ j ∧ (osx5Row μ row qw f j).2 < 2^(osx5Row μ row qw f j).1
  | 0 => by simp [osx5Row]
  | j+1 => by
    obtain ⟨h1, h2⟩ := osx5Row_le μ row qw f j
    simp only [osx5Row]
    split_ifs with h3 h4 <;> first | omega | (constructor <;> [omega; (rw [pow_succ]; omega)])

theorem osx5_row_iter (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hrd1 : ∀ i < osx5A a 0, 0 ≤ μ (osx5A a 1+i))
    (hrd2 : ∀ i < osx5A a 0, 0 ≤ μ (osx5A a 2+i)) :
    ∀ j ≤ osx5A a 0, osx5RowI a μ r0
      (smIter osx5E0 osx5RowBody 12 (smRun osx5E0 osx5RowPre (m3init a μ r0)) j) j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, osx5RowPre, osx5RowI, m3init, Sm.step, slEv, osx5Row, Function.update_apply, osx5A]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h12, h5, h7, h6, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter osx5E0 osx5RowBody 12 (smRun osx5E0 osx5RowPre (m3init a μ r0)) j = s at *
    have e1 := hrd1 j (by omega)
    have e2 := hrd2 j (by omega)
    have ex : (μ (osx5A a 1+j)).toNat = osx5A a 3 ↔ μ (osx5A a 1+j) = (osx5A a 3 : ℤ) := by omega
    have ey : (μ (osx5A a 2+j)).toNat = 0 ↔ μ (osx5A a 2+j) = 0 := by omega
    have ele : μ (osx5A a 2+j) ≤ 0 ↔ μ (osx5A a 2+j) = 0 := by omega
    simp only [osx5RowI, smRun, osx5RowBody, Sm.step, slEv, Cn.b, h0, h1, h2, h3, h4, h12, h5, h6,
      h7, hm, hr, osx5Row, Function.update_apply, ex, ey]
    by_cases hx : μ (osx5A a 1+j) = (osx5A a 3 : ℤ) <;> by_cases hy : μ (osx5A a 2+j) = 0 <;>
      simp [hx, hy, ex, ey, pow_succ, ele, h0, h1, h2, h3, h4, h5, h6, h7, Function.update_apply] <;> omega

theorem osx5_row_cost (s : SlSt) : smCost osx5E0 osx5RowBody s ≤ 150 := by
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, osx5RowBody]

theorem osx5_row_cost2 (s : SlSt) : smCost osx5E0 osx5RowPre s ≤ 150 := by
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, osx5RowPre]

theorem osx5_row_cost3 (s : SlSt) : smCost osx5E0 osx5RowPost s ≤ 150 := by
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, osx5RowPost]

theorem osx5_row_body_ok (a : List ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (r0 : Set ℤ) (hr : r ⊆ r0) (B : ℕ)
    (hB : 100 ≤ B) (hsp : osx5A a 4+3 ≤ lim.space) (hsB : lim.space ≤ B)
    (hw : 2^osx5A a 0*2+osx5A a 0+16 ≤ B)
    (hrd1 : osx5Rd lim μ r (osx5A a 1) (osx5A a 0) (osx5A a 0+4))
    (hrd2 : osx5Rd lim μ r (osx5A a 2) (osx5A a 0) (osx5A a 0+4)) (j : ℕ) (hj : j < osx5A a 0)
    (s : SlSt) (hI : osx5RowI a μ r0 s j) :
    smOk osx5E0 lim P d B osx5RowBody s := by
  obtain ⟨h0, h1, h2, h3, h4, h12, h5, h7, h6, hm, hr0⟩ := hI
  obtain ⟨e1a, e1b, e1c, e1d⟩ := hrd1 j hj
  obtain ⟨e2a, e2b, e2c, e2d⟩ := hrd2 j hj
  obtain ⟨hn1, hn2⟩ := osx5Row_le μ (osx5A a 1) (osx5A a 2) (osx5A a 3) j
  have hp : 2^(osx5Row μ (osx5A a 1) (osx5A a 2) (osx5A a 3) j).1*2 ≤ 2^osx5A a 0 := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have ex : (μ (osx5A a 1+j)).toNat = osx5A a 3 ↔ μ (osx5A a 1+j) = (osx5A a 3 : ℤ) := by omega
  have ey : (μ (osx5A a 2+j)).toNat = 0 ↔ μ (osx5A a 2+j) = 0 := by omega
  have ele : μ (osx5A a 2+j) ≤ 0 ↔ μ (osx5A a 2+j) = 0 := by omega
  generalize 2^(osx5Row μ (osx5A a 1) (osx5A a 2) (osx5A a 3) j).1 = pw at *
  generalize 2^osx5A a 0 = tw at *
  by_cases hx : μ (osx5A a 1+j) = (osx5A a 3 : ℤ) <;> by_cases hy : μ (osx5A a 2+j) = 0 <;>
    simp [smOk, osx5RowBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, h0, h1, h2, h3, h4, h5, h6,
      h7, h12, hm, hr0, hx, hy, ex, ey, ele, Function.update_apply] <;>
    (repeat' apply And.intro) <;>
    (first | omega | exact hr (by exact_mod_cast e1b) | exact hr (by exact_mod_cast e2b) |
      exact e1a | exact e2a)

theorem osx5_row_spec {p : ℕ} (hp : P[p]? = some osx5RowS) : osx5RowFn.Spec 500 P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hsp, hrd1, hrd2, hf, hw⟩ := hyp
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hB100 : 100 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  have hw' : 2^osx5A a 0*2+osx5A a 0+16 ≤ B := by omega
  have hnB : ((osx5A a 0 : ℕ) : ℤ) ≤ lim.word := by
    have : osx5A a 0 ≤ B := by omega
    exact le_trans (by exact_mod_cast this) hBw
  have hrd1' : ∀ i < osx5A a 0, 0 ≤ μ (osx5A a 1+i) := fun i hi => (hrd1 i hi).2.2.1
  have hrd2' : ∀ i < osx5A a 0, 0 ≤ μ (osx5A a 2+i) := fun i hi => (hrd2 i hi).2.2.1
  have hit := osx5_row_iter a μ r0 hrd1' hrd2'
  have hmain := m3proc3_imeets (d := d) osx5E0 hBw osx5RowPre osx5RowPost osx5RowBody 12 (v 0)
    (osx5A a 0) a μ r0 hp ?_ (by simp [osx5RowBody, Sm.dest]) ?_ ?_ ?_ hnB
  rotate_left
  · simp [smOk, osx5RowPre, Sm.ok, slRok, m3init]; omega
  · intro j hj
    obtain ⟨h0, -⟩ := hit j hj
    exact ⟨trivial, h0⟩
  · intro j hj
    exact osx5_row_body_ok a μ r r0 hr B hB100 hsp hsB hw' hrd1 hrd2 j hj _ (hit j hj.le)
  · obtain ⟨h0, h1, h2, h3, h4, h12, h5, h7, h6, hm, hr0⟩ := hit _ le_rfl
    simp [smOk, osx5RowPost, Sm.ok, Sm.step, slRok, slEv, h4, h5, h6, h7, hm, hr0]
    omega
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 0), ((v 0).cost+smCost osx5E0 osx5RowBody
        (smIter osx5E0 osx5RowBody 12 (smRun osx5E0 osx5RowPre (m3init a μ r0)) j)+7) ≤ 158 := by
      intro j _
      have := osx5_row_cost (smIter osx5E0 osx5RowBody 12 (smRun osx5E0 osx5RowPre (m3init a μ r0)) j)
      simp only [Expr.cost] at *
      omega
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    have := osx5_row_cost2 (m3init a μ r0)
    have := osx5_row_cost3 (smIter osx5E0 osx5RowBody 12 (smRun osx5E0 osx5RowPre (m3init a μ r0)) (osx5A a 0))
    simp only [osx5RowFn, Expr.cost] at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨g0, g1, g2, g3, g4, g12, g5, g7, g6, gm, gr⟩ := hit _ le_rfl
    simp only [m3fin, osx5RowPost, smRun, Sm.step, slEv, Function.update_apply, g4, g5, g6, g7, gm,
      gr] at h1 h2 h3
    refine ⟨by simpa [osx5RowFn] using h1, ?_, ?_⟩
    · rw [h2]; funext y; simp only [osx5RowMem, Function.update_apply, osx5RowFn, osx5A]
      split_ifs <;> first | rfl | omega
    · intro z hz
      rcases hz with hz | hz
      · exact h3 (by simp [hr hz])
      · simp only [osx5RowFn, m3cells, Set.mem_ofPred_eq] at hz
        generalize osx5A a 4 = o at *
        have : z = (o : ℤ) ∨ z = (o : ℤ)+1 ∨ z = (o : ℤ)+2 := by omega
        rcases this with rfl | rfl | rfl <;> exact h3 (by simp)

theorem osx5_row_done : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5RowFn.Spec c P p :=
  ⟨osx5RowS, 500, fun P p hp => osx5_row_spec hp⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5Eq` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `eq` leaf

`eq(a, b, m)`: `1` iff the `m` words at `a` and `b` agree. Registers `0 a, 1 b, 2 m, 3 flag,
4 i, 5 x, 6 y`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def osx5EqPre : List Sm := [.set 3 (k 1)]
def osx5EqBody : List Sm :=
  [.ld 5 (v 0 +' v 4), .ld 6 (v 1 +' v 4), .cset (.lt (v 5) (v 6)) 3 (k 0),
   .cset (.lt (v 6) (v 5)) 3 (k 0)]
def osx5EqPost : List Sm := [.set 0 (v 3)]
def osx5EqS : Stmt :=
  smStmt osx5EqPre ;; (Stmt.for 4 (v 2) (smStmt osx5EqBody) ;; smStmt osx5EqPost)

/-- The flag after `j` words. -/
def osx5EqUp (μ : ℕ → ℤ) (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => if μ (a+j) = μ (b+j) then osx5EqUp μ a b j else 0

open Classical in
theorem osx5EqUp_eq (μ : ℕ → ℤ) (a b : ℕ) : ∀ j, osx5EqUp μ a b j =
    if ∀ k < j, μ (a+k) = μ (b+k) then 1 else 0
  | 0 => by simp [osx5EqUp]
  | j+1 => by
    rw [osx5EqUp, osx5EqUp_eq μ a b j]
    by_cases h1 : μ (a+j) = μ (b+j)
    · by_cases h2 : ∀ k < j, μ (a+k) = μ (b+k)
      · have : ∀ k < j+1, μ (a+k) = μ (b+k) := fun k hk => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
          · exact h2 k h
          · exact h1
        rw [if_pos h1, if_pos h2, if_pos this]
      · have : ¬ ∀ k < j+1, μ (a+k) = μ (b+k) := fun h => h2 fun k hk => h k (by omega)
        rw [if_pos h1, if_neg h2, if_neg this]
    · have : ¬ ∀ k < j+1, μ (a+k) = μ (b+k) := fun h => h1 (h j (by omega))
      rw [if_neg h1, if_neg this]

theorem osx5EqUp_le (μ : ℕ → ℤ) (a b : ℕ) : ∀ j, osx5EqUp μ a b j ≤ 1
  | 0 => by simp [osx5EqUp]
  | j+1 => by
    have := osx5EqUp_le μ a b j
    simp only [osx5EqUp]; split_ifs <;> omega

def osx5EqI (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = osx5A a 1 ∧ s.ρ 2 = osx5A a 2 ∧ s.ρ 4 = j ∧
  s.ρ 3 = osx5EqUp μ (osx5A a 0) (osx5A a 1) j ∧ s.μ = μ ∧ s.r = r0

theorem osx5_eq_iter (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hm : osx5A a 2 ≤ osx5A a 2)
    (hrd1 : ∀ i < osx5A a 2, 0 ≤ μ (osx5A a 0+i)) (hrd2 : ∀ i < osx5A a 2, 0 ≤ μ (osx5A a 1+i)) :
    ∀ j ≤ osx5A a 2, osx5EqI a μ r0
      (smIter osx5E0 osx5EqBody 4 (smRun osx5E0 osx5EqPre (m3init a μ r0)) j) j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, osx5EqPre, osx5EqI, m3init, Sm.step, slEv, osx5EqUp, Function.update_apply,
      osx5A]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h4, h3, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter osx5E0 osx5EqBody 4 (smRun osx5E0 osx5EqPre (m3init a μ r0)) j = s at *
    have e1 := hrd1 j (by omega)
    have e2 := hrd2 j (by omega)
    have l1 : (μ (osx5A a 0+j)).toNat < (μ (osx5A a 1+j)).toNat ↔ μ (osx5A a 0+j) < μ (osx5A a 1+j) := by
      omega
    have l2 : (μ (osx5A a 1+j)).toNat < (μ (osx5A a 0+j)).toNat ↔ μ (osx5A a 1+j) < μ (osx5A a 0+j) := by
      omega
    simp only [osx5EqI, smRun, osx5EqBody, Sm.step, slEv, Cn.b, h0, h1, h2, h3, h4, hm, hr,
      osx5EqUp, Function.update_apply, l1, l2]
    by_cases hx : μ (osx5A a 0+j) < μ (osx5A a 1+j) <;>
      by_cases hy : μ (osx5A a 1+j) < μ (osx5A a 0+j) <;>
      by_cases hz : μ (osx5A a 0+j) = μ (osx5A a 1+j) <;>
      simp [hx, hy, hz, Function.update_apply, l1, l2] <;> omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_eq_body_ok (a : List ℕ) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) (B : ℕ)
    (hB : 100 ≤ B) (hsB : lim.space ≤ B)
    (hrd1 : osx5Rd lim μ r (osx5A a 0) (osx5A a 2) lim.word.toNat)
    (hrd2 : osx5Rd lim μ r (osx5A a 1) (osx5A a 2) lim.word.toNat) (j : ℕ) (hj : j < osx5A a 2)
    (s : SlSt) (hI : osx5EqI a μ r0 s j) : smOk osx5E0 lim P d B osx5EqBody s := by
  obtain ⟨h0, h1, h2, h4, h3, hm, hr0⟩ := hI
  obtain ⟨e1a, e1b, e1c, e1d⟩ := hrd1 j hj
  obtain ⟨e2a, e2b, e2c, e2d⟩ := hrd2 j hj
  have l1 : (μ (osx5A a 0+j)).toNat < (μ (osx5A a 1+j)).toNat ↔ μ (osx5A a 0+j) < μ (osx5A a 1+j) := by
    omega
  have l2 : (μ (osx5A a 1+j)).toNat < (μ (osx5A a 0+j)).toNat ↔ μ (osx5A a 1+j) < μ (osx5A a 0+j) := by
    omega
  simp [smOk, osx5EqBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, h0, h1, h2, h3, h4, hm, hr0,
    Function.update_apply]
  (repeat' apply And.intro) <;>
    (first | omega | exact hr (by exact_mod_cast e1b) | exact hr (by exact_mod_cast e2b) |
      exact e1a | exact e2a | exact e1c | exact e2c)

open Classical in
theorem osx5_eq_spec {p : ℕ} (hp : P[p]? = some osx5EqS) : osx5EqFn.Spec 100 P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hrd1, hrd2⟩ := hyp
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hB100 : 100 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  have hm : osx5A a 2 ≤ B := by
    rcases Nat.eq_zero_or_pos (osx5A a 2) with h | h
    · omega
    · have := (hrd1 (osx5A a 2-1) (by omega)).1; omega
  have hnB : ((osx5A a 2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hm) hBw
  have hrd1' : ∀ i < osx5A a 2, 0 ≤ μ (osx5A a 0+i) := fun i hi => (hrd1 i hi).2.2.1
  have hrd2' : ∀ i < osx5A a 2, 0 ≤ μ (osx5A a 1+i) := fun i hi => (hrd2 i hi).2.2.1
  have hit := osx5_eq_iter a μ r0 le_rfl hrd1' hrd2'
  have hmain := m3proc3_imeets (d := d) osx5E0 hBw osx5EqPre osx5EqPost osx5EqBody 4 (v 2)
    (osx5A a 2) a μ r0 hp ?_ (by simp [osx5EqBody, Sm.dest]) ?_ ?_ ?_ hnB
  rotate_left
  · simp [smOk, osx5EqPre, Sm.ok, slRok, m3init]; omega
  · intro j hj
    obtain ⟨h0, h1, h2, -⟩ := hit j hj
    exact ⟨trivial, h2⟩
  · intro j hj
    exact osx5_eq_body_ok a μ r r0 hr B hB100 hsB hrd1 hrd2 j hj _ (hit j hj.le)
  · simp [smOk, osx5EqPost, Sm.ok, slRok]
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 2), ((v 2).cost+smCost osx5E0 osx5EqBody
        (smIter osx5E0 osx5EqBody 4 (smRun osx5E0 osx5EqPre (m3init a μ r0)) j)+7) ≤ 60 := by
      intro j _
      simp [smCost, Sm.cost, Expr.cost, Cn.cost, osx5EqBody]
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    have c1 : smCost osx5E0 osx5EqPre (m3init a μ r0) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5EqPre]
    have c2 : smCost osx5E0 osx5EqPost (smIter osx5E0 osx5EqBody 4 (smRun osx5E0 osx5EqPre (m3init a μ r0)) (osx5A a 2)) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5EqPost]
    simp only [osx5EqFn, Expr.cost] at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨g0, g1, g2, g4, g3, gm, gr⟩ := hit _ le_rfl
    simp only [m3fin, osx5EqPost, smRun, Sm.step, slEv, Function.update_apply, g3, gm, gr] at h1 h2 h3
    refine ⟨?_, by simp only [osx5EqFn]; exact h2, ?_⟩
    · rw [h1]
      simp only [osx5EqFn, ite_true]
      rw [osx5EqUp_eq]
    · simp only [osx5EqFn]; refine hr.trans ?_; exact h3

theorem osx5_eq_done : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5EqFn.Spec c P p :=
  ⟨osx5EqS, 100, fun P p hp => osx5_eq_spec hp⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5Dec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `dec` leaf

`dec(n, pw, m, dv, dst, dummy)`: top bit first (`m` doubled modulo `2^n`): bit `n-1-j` set means
`mem[dst+n-1-j] := dv`, otherwise `mem[dummy] := 0`. Registers `0 n, 1 pw, 2 c, 3 dv, 4 dst,
5 dummy, 6 c+c, 7 b, 8 addr, 9 val, 10 j`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

def osx5DecBody : List Sm :=
  [.set 6 (v 2 +' v 2), .set 7 (k 0), .cset (.lt (v 1) (v 6 +' k 1)) 7 (k 1),
   .set 2 (v 6 -' (v 7 *' v 1)),
   .set 8 ((v 7 *' ((v 4 +' v 0) -' (v 10 +' k 1))) +' ((k 1 -' v 7) *' v 5)),
   .set 9 (v 7 *' v 3), .st (v 8) (v 9)]
def osx5DecPost : List Sm := [.set 0 (k 0)]
def osx5DecS : Stmt :=
  smStmt [] ;; (Stmt.for 10 (v 0) (smStmt osx5DecBody) ;; smStmt osx5DecPost)

/-- The memory after `j` decodings (stepwise). -/
def osx5DecMemJ (μ : ℕ → ℤ) (n m dv dst dummy : ℕ) : ℕ → (ℕ → ℤ)
  | 0 => μ
  | j+1 => Function.update (osx5DecMemJ μ n m dv dst dummy j)
      (if osx5Bit m (n-1-j) then dst+(n-1-j) else dummy) (if osx5Bit m (n-1-j) then (dv : ℤ) else 0)

theorem osx5DecMemJ_closed (μ : ℕ → ℤ) (n m dv dst dummy : ℕ) (hd : dummy < dst ∨ dst+n ≤ dummy) :
    ∀ j ≤ n, osx5DecMemJ μ n m dv dst dummy j = fun y =>
      if ∃ i < j, y = dst+(n-1-i) ∧ osx5Bit m (n-1-i) then (dv : ℤ)
      else if y = dummy ∧ ∃ i < j, ¬ osx5Bit m (n-1-i) then 0 else μ y := by
  intro j
  induction j with
  | zero => intro _; funext y; simp [osx5DecMemJ]
  | succ j ih =>
    intro hj
    rw [osx5DecMemJ, ih (by omega)]
    funext y
    by_cases hb : osx5Bit m (n-1-j)
    · simp only [hb, if_true, Function.update_apply]
      by_cases hy : y = dst+(n-1-j)
      · subst hy
        rw [if_pos rfl, if_pos ⟨j, by omega, rfl, hb⟩]
      · rw [if_neg hy]
        have e1 : (∃ i < j+1, y = dst+(n-1-i) ∧ osx5Bit m (n-1-i)) ↔
            ∃ i < j, y = dst+(n-1-i) ∧ osx5Bit m (n-1-i) := by
          constructor
          · rintro ⟨i, hi, h1, h2⟩
            exact ⟨i, by rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl; exact h; exact absurd h1 hy, h1, h2⟩
          · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
        have e2 : (∃ i < j+1, ¬ osx5Bit m (n-1-i)) ↔ ∃ i < j, ¬ osx5Bit m (n-1-i) := by
          constructor
          · rintro ⟨i, hi, h⟩
            exact ⟨i, by rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl; exact h'; exact absurd hb h, h⟩
          · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
        simp only [e1, e2]
    · simp only [hb, if_false, Function.update_apply]
      by_cases hy : y = dummy
      · subst hy
        rw [if_pos rfl]
        have : ¬ ∃ i < j+1, y = dst+(n-1-i) ∧ osx5Bit m (n-1-i) := by
          rintro ⟨i, hi, h, -⟩; omega
        rw [if_neg this, if_pos ⟨rfl, j, by omega, hb⟩]
      · rw [if_neg hy]
        have e1 : (∃ i < j+1, y = dst+(n-1-i) ∧ osx5Bit m (n-1-i)) ↔
            ∃ i < j, y = dst+(n-1-i) ∧ osx5Bit m (n-1-i) := by
          constructor
          · rintro ⟨i, hi, h1, h2⟩
            exact ⟨i, by rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl; exact h; exact absurd h2 hb, h1, h2⟩
          · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
        have e2 : (y = dummy ∧ ∃ i < j+1, ¬ osx5Bit m (n-1-i)) ↔ (y = dummy ∧ ∃ i < j, ¬ osx5Bit m (n-1-i)) :=
          by simp [hy]
        simp only [e1, e2]

theorem osx5DecMemJ_full (μ : ℕ → ℤ) (n m dv dst dummy : ℕ) (hd : dummy < dst ∨ dst+n ≤ dummy) :
    osx5DecMemJ μ n m dv dst dummy n = osx5DecMem μ n m dv dst dummy := by
  rw [osx5DecMemJ_closed μ n m dv dst dummy hd n le_rfl]
  funext y
  unfold osx5DecMem
  have e1 : (∃ i < n, y = dst+(n-1-i) ∧ osx5Bit m (n-1-i)) ↔
      ∃ j < n, y = dst+j ∧ osx5Bit m j := by
    constructor
    · rintro ⟨i, hi, h1, h2⟩; exact ⟨n-1-i, by omega, h1, h2⟩
    · rintro ⟨j, hj, h1, h2⟩; exact ⟨n-1-j, by omega, by rw [show n-1-(n-1-j) = j by omega]; exact h1,
        by rw [show n-1-(n-1-j) = j by omega]; exact h2⟩
  have e2 : (∃ i < n, ¬ osx5Bit m (n-1-i)) ↔ ∃ j < n, ¬ osx5Bit m j := by
    constructor
    · rintro ⟨i, hi, h⟩; exact ⟨n-1-i, by omega, h⟩
    · rintro ⟨j, hj, h⟩; exact ⟨n-1-j, by omega, by rw [show n-1-(n-1-j) = j by omega]; exact h⟩
  simp only [e1, e2]

def osx5DecI (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = 2^osx5A a 0 ∧ s.ρ 3 = osx5A a 3 ∧ s.ρ 4 = osx5A a 4 ∧
  s.ρ 5 = osx5A a 5 ∧ s.ρ 10 = j ∧ s.ρ 2 = osx5A a 2*2^j % 2^osx5A a 0 ∧
  s.μ = osx5DecMemJ μ (osx5A a 0) (osx5A a 2) (osx5A a 3) (osx5A a 4) (osx5A a 5) j ∧ r0 ⊆ s.r

theorem osx5_dec_iter (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hpw : osx5A a 1 = 2^osx5A a 0)
    (hm : osx5A a 2 < 2^osx5A a 0) :
    ∀ j ≤ osx5A a 0, osx5DecI a μ r0
      (smIter osx5E0 osx5DecBody 10 (smRun osx5E0 [] (m3init a μ r0)) j) j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, osx5DecI, m3init, osx5DecMemJ]
    simp [Function.update_apply]
    refine ⟨rfl, hpw, rfl, rfl, rfl, ?_⟩
    exact (Nat.mod_eq_of_lt hm).symm
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h3, h4, h5, h10, h2, hm', hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter osx5E0 osx5DecBody 10 (smRun osx5E0 [] (m3init a μ r0)) j = s at *
    obtain ⟨hd1, hd2⟩ := osx2_dbl (osx5A a 2) (osx5A a 0) j (by omega)
    rw [← h2] at hd1 hd2
    have hbit : osx5Bit (osx5A a 2) (osx5A a 0-1-j) ↔ 2^osx5A a 0 ≤ s.ρ 2+s.ρ 2 := by
      unfold osx5Bit; rw [hd2]
    have hlt : s.ρ 1 < s.ρ 2 + s.ρ 2 + 1 ↔ 2^osx5A a 0 ≤ s.ρ 2 + s.ρ 2 := by rw [h1]; omega
    have hcl : s.ρ 2 + s.ρ 2 < 2^osx5A a 0 * 2 := by
      have := Nat.mod_lt (osx5A a 2 * 2^j) (show 0 < 2^osx5A a 0 by positivity); omega
    by_cases hb : 2^osx5A a 0 ≤ s.ρ 2 + s.ρ 2
    · have hb' := hbit.2 hb
      rw [if_pos hb] at hd1
      simp [osx5DecI, smRun, osx5DecBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h1, h3,
        h4, h5, h10, hr, hlt, hb, hb', osx5DecMemJ, hm']
      have e : osx5A a 4 + osx5A a 0 - (j+1) = osx5A a 4 + (osx5A a 0 - 1 - j) := by omega
      rw [e]
      refine ⟨?_, rfl, fun z hz => Set.mem_insert_of_mem _ (hr hz)⟩
      generalize 2^osx5A a 0 = N at *
      generalize osx5A a 2 * 2^(j+1) % N = X at *
      omega
    · have hb' : ¬ osx5Bit (osx5A a 2) (osx5A a 0-1-j) := fun h => hb (hbit.1 h)
      rw [if_neg hb] at hd1
      simp [osx5DecI, smRun, osx5DecBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h1, h3,
        h4, h5, h10, hr, hlt, hb, hb', osx5DecMemJ, hm']
      refine ⟨by omega, fun z hz => Set.mem_insert_of_mem _ (hr hz)⟩

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_dec_body_ok (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (B : ℕ) (hB : 100 ≤ B)
    (hsB : lim.space ≤ B) (hpw : osx5A a 1 = 2^osx5A a 0) (hm : osx5A a 2 < 2^osx5A a 0)
    (hsp : osx5A a 4+osx5A a 0 ≤ lim.space) (hdsp : osx5A a 5 < lim.space)
    (hdv : osx5A a 3 ≤ B) (hw : 2^osx5A a 0*2+osx5A a 0+16 ≤ B) (j : ℕ)
    (hj : j < osx5A a 0) (s : SlSt) (hI : osx5DecI a μ r0 s j) :
    smOk osx5E0 lim P d B osx5DecBody s := by
  obtain ⟨h0, h1, h3, h4, h5, h10, h2, hm', hr⟩ := hI
  have hlt : s.ρ 1 < s.ρ 2 + s.ρ 2 + 1 ↔ 2^osx5A a 0 ≤ s.ρ 2 + s.ρ 2 := by rw [h1]; omega
  have hcl : s.ρ 2 + s.ρ 2 < 2^osx5A a 0 * 2 := by
    have := Nat.mod_lt (osx5A a 2 * 2^j) (show 0 < 2^osx5A a 0 by positivity); omega
  generalize 2^osx5A a 0 = N at *
  by_cases hb : N ≤ s.ρ 2 + s.ρ 2
  · simp [smOk, osx5DecBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, h0, h1,
      h3, h4, h5, h10, hlt, hb]
    (repeat' apply And.intro) <;> omega
  · simp [smOk, osx5DecBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, h0, h1,
      h3, h4, h5, h10, hlt, hb]
    (repeat' apply And.intro) <;> omega

theorem osx5_dec_spec {p : ℕ} (hp : P[p]? = some osx5DecS) : osx5DecFn.Spec 150 P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hpw, hm, hsp, hdsp, hdis, hdv, hw⟩ := hyp
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hB100 : 100 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  have hw' : 2^osx5A a 0*2+osx5A a 0+16 ≤ B := by omega
  have hnB : ((osx5A a 0 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : osx5A a 0 ≤ B)) hBw
  have hit := osx5_dec_iter a μ r0 hpw hm
  have hmain := m3proc3_imeets (d := d) osx5E0 hBw [] osx5DecPost osx5DecBody 10 (v 0)
    (osx5A a 0) a μ r0 hp trivial (by simp [osx5DecBody, Sm.dest]) ?_ ?_ ?_ hnB
  rotate_left
  · intro j hj
    obtain ⟨h0, -⟩ := hit j hj
    exact ⟨trivial, h0⟩
  · intro j hj
    exact osx5_dec_body_ok a μ r0 B hB100 hsB hpw hm hsp hdsp hdv hw' j hj _ (hit j hj.le)
  · simp [smOk, osx5DecPost, Sm.ok, slRok]
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 0), ((v 0).cost+smCost osx5E0 osx5DecBody
        (smIter osx5E0 osx5DecBody 10 (smRun osx5E0 [] (m3init a μ r0)) j)+7) ≤ 140 := by
      intro j _
      simp [smCost, Sm.cost, Expr.cost, Cn.cost, osx5DecBody]
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    have c2 : smCost osx5E0 osx5DecPost (smIter osx5E0 osx5DecBody 10 (smRun osx5E0 [] (m3init a μ r0)) (osx5A a 0)) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5DecPost]
    simp only [osx5DecFn, Expr.cost, smCost] at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨g0, g1, g3, g4, g5, g10, g2, gm, gr⟩ := hit _ le_rfl
    simp only [m3fin, osx5DecPost, smRun, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    simp only [smRun] at gm gr
    refine ⟨?_, ?_, ?_⟩
    · simp only [osx5DecFn]; rw [h1]; simp
    · simp only [osx5DecFn]; rw [h2, gm]
      exact osx5DecMemJ_full _ _ _ _ _ _ hdis
    · simp only [osx5DecFn]; exact hr.trans (gr.trans h3)

theorem osx5_dec_done : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5DecFn.Spec c P p :=
  ⟨osx5DecS, 150, fun P p hp => osx5_dec_spec hp⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5Fill` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `fill` leaf

`fill(dst, len, v)`: `mem[dst+i] := v-1` for `i < len` (`stm1`). Registers `0 dst, 1 len, 2 v, 3 i`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def osx5FillBody : List Sm := [.stm1 (v 0 +' v 3) (v 2)]
def osx5FillS : Stmt := smStmt [] ;; (Stmt.for 3 (v 1) (smStmt osx5FillBody) ;; smStmt [])

def osx5FillMemJ (μ : ℕ → ℤ) (dst j v : ℕ) : ℕ → ℤ :=
  fun y => if dst ≤ y ∧ y < dst+j then (v : ℤ)-1 else μ y

def osx5FillI (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = osx5A a 1 ∧ s.ρ 2 = osx5A a 2 ∧ s.ρ 3 = j ∧
  s.μ = osx5FillMemJ μ (osx5A a 0) j (osx5A a 2) ∧ r0 ⊆ s.r ∧ m3cells (osx5A a 0) j ⊆ s.r

theorem osx5_fill_iter (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ osx5A a 1, osx5FillI a μ r0
      (smIter osx5E0 osx5FillBody 3 (smRun osx5E0 [] (m3init a μ r0)) j) j := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨by simp [smIter, smRun, m3init, osx5A], by simp [smIter, smRun, m3init, osx5A],
      by simp [smIter, smRun, m3init, osx5A], by simp [smIter, smRun, m3init], ?_, ?_, ?_⟩
    · funext z; simp [smIter, smRun, m3init, osx5FillMemJ]
    · simp [smIter, smRun, m3init]
    · intro z hz; simp only [m3cells, Set.mem_ofPred_eq] at hz; omega
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, hm, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter osx5E0 osx5FillBody 3 (smRun osx5E0 [] (m3init a μ r0)) j = s at *
    simp only [osx5FillI, smRun, osx5FillBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3]
    refine ⟨by simp, by simp, by simp, by simp, ?_, fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
    · funext z
      rw [hm]
      by_cases hz : z = osx5A a 0+j
      · subst hz; simp [osx5FillMemJ]
      · rw [Function.update_of_ne hz]; simp only [osx5FillMemJ]
        by_cases h3 : osx5A a 0 ≤ z ∧ z < osx5A a 0+(j+1)
        · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((osx5A a 0+j : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_fill_spec {p : ℕ} (hp : P[p]? = some osx5FillS) : osx5FillFn.Spec 30 P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hsp, hv⟩ := hyp
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hB100 : 100 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  have hnB : ((osx5A a 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : osx5A a 1 ≤ B)) hBw
  have hit := osx5_fill_iter a μ r0
  have hmain := m3proc3_imeets (d := d) osx5E0 hBw [] [] osx5FillBody 3 (v 1)
    (osx5A a 1) a μ r0 hp trivial (by simp [osx5FillBody, Sm.dest]) ?_ ?_ trivial hnB
  rotate_left
  · intro j hj
    obtain ⟨h0, h1, h2, h3, -⟩ := hit j hj
    exact ⟨trivial, h1⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, hm, hr0, hc⟩ := hit j hj.le
    generalize smIter osx5E0 osx5FillBody 3 (smRun osx5E0 [] (m3init a μ r0)) j = s at *
    simp only [smOk, osx5FillBody, Sm.ok, Sm.step, slRok, slEv, h0, h3, h2, and_true]
    (repeat' apply And.intro) <;> first | trivial | omega
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 1), ((v 1).cost+smCost osx5E0 osx5FillBody
        (smIter osx5E0 osx5FillBody 3 (smRun osx5E0 [] (m3init a μ r0)) j)+7) ≤ 15 := by
      intro j _
      simp [smCost, Sm.cost, Expr.cost, osx5FillBody]
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    simp only [osx5FillFn, Expr.cost, smCost] at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨g0, g1, g2, g3, gm, hr0', gc⟩ := hit _ le_rfl
    simp only [m3fin, smRun] at h1 h2 h3 g0 g1 g2 g3 gm hr0' gc
    refine ⟨by simp only [osx5FillFn]; rw [h1]; simp [g0], ?_, ?_⟩
    · simp only [osx5FillFn]; rw [h2, gm]; rfl
    · intro z hz
      rcases hz with hz | hz
      · exact h3 (hr0' (hr hz))
      · exact h3 (gc hz)

theorem osx5_fill_done : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5FillFn.Spec c P p :=
  ⟨osx5FillS, 30, fun P p hp => osx5_fill_spec hp⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5Call` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: calls to leaves

`osx5Env fn cs`: the `SmEnv` of a procedure whose callee at address `p` meets `fn p` with
constant `cs p`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def osx5Env (fn : ℕ → OS5Fn) (cs : ℕ → ℕ) : SmEnv :=
  ⟨fun p v μ => (fn p).O v μ, fun p v μ => (fn p).M v μ, fun p v r => (fn p).R v r,
    fun p v => cs p * (fn p).T v⟩

section

variable {lim : Limits} {P : Program} {d B : ℕ} {fn : ℕ → OS5Fn} {cs : ℕ → ℕ}

theorem osx5_step_call (b x : ℕ) (es : List Expr) (s : SlSt) :
    Sm.step (osx5Env fn cs) (.call b es x) s =
      ⟨Function.update s.ρ x ((fn b).O (es.map (slEv s.ρ)) s.μ), (fn b).M (es.map (slEv s.ρ)) s.μ,
        (fn b).R (es.map (slEv s.ρ)) s.r⟩ := by
  simp [Sm.step, osx5Env]

theorem osx5_cost_call (b x : ℕ) (es : List Expr) (s : SlSt) :
    Sm.cost (osx5Env fn cs) (.call b es x) s =
      (es.map Expr.cost).sum+2+cs b * (fn b).T (es.map (slEv s.ρ)) := by
  simp [Sm.cost, osx5Env]

theorem osx5_ok_call (b x : ℕ) (es : List Expr) (hF : (fn b).Spec (cs b) P b) (hstd : Std lim)
    (hdep : d < lim.depth) (s : SlSt) (hes : ∀ e ∈ es, slRok s.ρ B e)
    (hy : (fn b).hyp lim (d+1) (es.map (slEv s.ρ)) s.μ s.r)
    (hRs : s.r ⊆ (fn b).R (es.map (slEv s.ρ)) s.r) :
    Sm.ok (osx5Env fn cs) lim P d B (.call b es x) s := by
  refine ⟨hes, hdep, hRs, fun r0 hr0 => ?_⟩
  exact hF lim (d+1) _ s.μ s.r r0 hstd hy hr0

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5Sub` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `sub` leaf

`sub(n, a, b, pw)`: moves the arguments to the registers of the X2 subset-test loop
(`osx2SubBody`, registers `10..19`), runs it `n` times, returns the flag `17`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def osx5SubPre : List Sm := [.set 10 (v 1), .set 11 (v 2), .set 12 (v 3), .set 13 (v 0), .set 17 (k 1)]
def osx5SubPost : List Sm := [.set 0 (v 17)]
def osx5SubS : Stmt :=
  smStmt osx5SubPre ;; (Stmt.for 14 (v 0) (smStmt osx2SubBody) ;; smStmt osx5SubPost)

section

variable {lim : Limits} {P : Program} {d : ℕ}

open Classical in
theorem osx5_sub_spec {p : ℕ} (hp : P[p]? = some osx5SubS) : osx5SubFn.Spec 100 P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hpw, ha, hb, hw⟩ := hyp
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hw' : 2^osx5A a 0*2+osx5A a 0+16 ≤ B := by omega
  have hnB : ((osx5A a 0 : ℕ) : ℤ) ≤ lim.word := by
    have : osx5A a 0 ≤ B := by omega
    exact le_trans (by exact_mod_cast this) hBw
  have hpre : ∀ s0 : SlSt, s0 = smRun osx5E0 osx5SubPre (m3init a μ r0) →
      s0.ρ 0 = osx5A a 0 ∧ s0.ρ 10 = osx5A a 1 ∧ s0.ρ 11 = osx5A a 2 ∧ s0.ρ 12 = 2^osx5A a 0 ∧ s0.ρ 13 = osx5A a 0 ∧
      s0.ρ 17 = 1 ∧ s0.μ = μ ∧ s0.r = r0 := by
    intro s0 hs0
    subst hs0
    simp [smRun, osx5SubPre, Sm.step, slEv, m3init, Function.update_apply]
    exact ⟨rfl, rfl, rfl, hpw, rfl⟩
  set s0 := smRun osx5E0 osx5SubPre (m3init a μ r0) with hs0
  obtain ⟨q0, q10, q11, q12, q13, q17, qm, qr⟩ := hpre s0 rfl
  have hit := fun j hj => osx2_sub_iter osx5E0 (osx5A a 0) (osx5A a 1) (osx5A a 2) ha hb s0
    q10 q11 q12 q13 q17 j hj _ rfl
  have hmain := m3proc3_imeets (d := d) osx5E0 hBw osx5SubPre osx5SubPost osx2SubBody 14 (v 0)
    (osx5A a 0) a μ r0 hp ?_ (by simp [osx2SubBody, Sm.dest]) ?_ ?_ ?_ hnB
  rotate_left
  · simp [smOk, osx5SubPre, Sm.ok, slRok, m3init]; omega
  · intro j hj
    exact ⟨trivial, by simp only [slEv]; rw [(hit j hj).2.1 0 (by norm_num)]; exact q0⟩
  · intro j hj
    have hh := (hit j hj.le).1
    exact osx2_sub_ok osx5E0 B (osx5A a 0) (osx5A a 1) (osx5A a 2) j hj (by omega) _ hh.1 hh.2.1
      hh.2.2.1
  · simp [smOk, osx5SubPost, Sm.ok, slRok]
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 0), ((v 0).cost+smCost osx5E0 osx2SubBody
        (smIter osx5E0 osx2SubBody 14 (smRun osx5E0 osx5SubPre (m3init a μ r0)) j)+7) ≤ 54 := by
      intro j _
      have := osx2_sub_cost osx5E0 (smIter osx5E0 osx2SubBody 14 (smRun osx5E0 osx5SubPre (m3init a μ r0)) j)
      simp only [Expr.cost] at *
      omega
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    have c1 : smCost osx5E0 osx5SubPre (m3init a μ r0) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5SubPre]
    have c2 : smCost osx5E0 osx5SubPost (smIter osx5E0 osx2SubBody 14 (smRun osx5E0 osx5SubPre (m3init a μ r0)) (osx5A a 0)) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5SubPost]
    simp only [osx5SubFn, Expr.cost] at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨⟨g0, g1, g2, g3, g14, g17, gm, gr⟩, -, -⟩ := hit _ le_rfl
    simp only [m3fin, osx5SubPost, smRun, Sm.step, slEv, Function.update_apply, g17, gm, gr] at h1 h2 h3
    refine ⟨?_, by simp only [osx5SubFn]; rw [h2, gm, qm], ?_⟩
    · rw [h1]
      simp only [osx5SubFn, ite_true]
      rw [g17]
      have := osx2SubUp_full (osx5A a 0) (osx5A a 1) (osx5A a 2)
      unfold osx2Sub at this
      exact congrArg (fun x : ℕ => (x : ℤ)) (if_congr this rfl rfl)
    · simp only [osx5SubFn]; refine hr.trans ?_; rw [← qr, ← gr]; exact h3

theorem osx5_sub_done : ∃ (s : Stmt) (c : ℕ), ∀ P p, P[p]? = some s → osx5SubFn.Spec c P p :=
  ⟨osx5SubS, 100, fun P p hp => osx5_sub_spec hp⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5Find` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `find` leaf

`find(ptr, len, stride, n, pw, priv)`: first `i < len` whose mask word `ptr+i*stride` is a
subset of `priv` (calls `sub`), else `len`. Registers `0..5` arguments, `6 i, 7 a, 8 x, 9 found,
10 idx, 11 t`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

/-- First index below `j` with the property, else `len`. -/
def osx5FirstS (len : ℕ) (p : ℕ → Prop) (j : ℕ) : ℕ :=
  if h : ∃ i, i < j ∧ p i then Nat.find h else len

theorem osx5First_eq (len : ℕ) (p : ℕ → Prop) : osx5First len p = osx5FirstS len p len := rfl

theorem osx5FirstS_succ (len : ℕ) (p : ℕ → Prop) (j : ℕ) :
    osx5FirstS len p (j+1) =
      if (∃ i, i < j ∧ p i) then osx5FirstS len p j else if p j then j else len := by
  unfold osx5FirstS
  by_cases h : ∃ i, i < j ∧ p i
  · have h' : ∃ i, i < j+1 ∧ p i := by obtain ⟨i, hi, hp⟩ := h; exact ⟨i, by omega, hp⟩
    rw [dif_pos h', dif_pos h, if_pos h]
    rw [Nat.find_eq_iff]
    have hf := (Nat.find_spec h).1
    refine ⟨⟨by omega, (Nat.find_spec h).2⟩, fun m hm => ?_⟩
    rintro ⟨-, hp⟩
    exact Nat.find_min h hm ⟨by omega, hp⟩
  · rw [if_neg h]
    by_cases hj : p j
    · have h' : ∃ i, i < j+1 ∧ p i := ⟨j, by omega, hj⟩
      rw [dif_pos h', if_pos hj, Nat.find_eq_iff]
      refine ⟨⟨by omega, hj⟩, fun m hm => ?_⟩
      rintro ⟨-, hp⟩
      exact h ⟨m, hm, hp⟩
    · have h' : ¬ ∃ i, i < j+1 ∧ p i := by
        rintro ⟨i, hi, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
        · exact h ⟨i, h1, hp⟩
        · exact hj hp
      rw [dif_neg h', if_neg hj]

theorem osx5FirstS_zero (len : ℕ) (p : ℕ → Prop) : osx5FirstS len p 0 = len := by
  unfold osx5FirstS; rw [dif_neg]; rintro ⟨i, hi, -⟩; omega

@[simp] theorem osx5A_c0 (x : ℕ) (l : List ℕ) : osx5A (x::l) 0 = x := rfl
@[simp] theorem osx5A_cs (x : ℕ) (l : List ℕ) (i : ℕ) : osx5A (x::l) (i+1) = osx5A l i := rfl

def osx5FindPre : List Sm := [.set 9 (k 0), .set 10 (v 1)]
def osx5FindBody (b : ℕ) : List Sm :=
  [.ld 7 (v 0 +' (v 6 *' v 2)), .call b [v 3, v 7, v 5, v 4] 8, .set 11 (v 8 *' (k 1 -' v 9)),
   .cset (.eq (v 11) (k 1)) 10 (v 6), .set 9 (v 9 +' v 11)]
def osx5FindPost : List Sm := [.set 0 (v 10)]
def osx5FindS (b : ℕ) : Stmt :=
  smStmt osx5FindPre ;; (Stmt.for 6 (v 1) (smStmt (osx5FindBody b)) ;; smStmt osx5FindPost)

def osx5FindEnv (c1 b : ℕ) : SmEnv := osx5Env (fun _ => osx5SubFn) (fun _ => c1)

/-- The property of entry `i`. -/
def osx5FindP (μ : ℕ → ℤ) (a : List ℕ) (i : ℕ) : Prop :=
  osx5Sub (osx5A a 3) (μ (osx5A a 0+i*osx5A a 2)).toNat (osx5A a 5)

def osx5FindI (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = osx5A a 1 ∧ s.ρ 2 = osx5A a 2 ∧ s.ρ 3 = osx5A a 3 ∧
  s.ρ 4 = osx5A a 4 ∧ s.ρ 5 = osx5A a 5 ∧ s.ρ 6 = j ∧
  s.ρ 9 = (if ∃ i, i < j ∧ osx5FindP μ a i then 1 else 0) ∧
  s.ρ 10 = osx5FirstS (osx5A a 1) (osx5FindP μ a) j ∧ s.μ = μ ∧ s.r = r0

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_find_iter (c1 b : ℕ) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ osx5A a 1, osx5FindI a μ r0
      (smIter (osx5FindEnv c1 b) (osx5FindBody b) 6 (smRun (osx5FindEnv c1 b) osx5FindPre (m3init a μ r0)) j) j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, osx5FindPre, osx5FindI, m3init, Sm.step, slEv, Function.update_apply,
      osx5FirstS_zero, osx5A]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter (osx5FindEnv c1 b) (osx5FindBody b) 6 (smRun (osx5FindEnv c1 b) osx5FindPre (m3init a μ r0)) j = s at *
    have hex : (∃ i ≤ j, osx5FindP μ a i) ↔ (∃ i, i < j ∧ osx5FindP μ a i) ∨ osx5FindP μ a j := by
      constructor
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with h' | rfl
        · exact Or.inl ⟨i, h', h⟩
        · exact Or.inr h
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, by omega, h⟩
        · exact ⟨j, le_rfl, h⟩
    have hpj' : osx5Sub (osx5A a 3) (μ (osx5A a 0+j*osx5A a 2)).toNat (osx5A a 5) ↔ osx5FindP μ a j :=
      Iff.rfl
    simp only [osx5FindI, osx5FirstS_succ]
    by_cases hfd : ∃ i, i < j ∧ osx5FindP μ a i <;> by_cases hpj : osx5FindP μ a j <;>
    simp [smRun, osx5FindBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, hm,
      hr, osx5FindEnv, osx5Env, osx5SubFn, Cn.b, hfd, hpj, hpj', h9, h10, hex] <;>
    first | done | (rw [osx5FirstS, dif_neg hfd])

theorem osx5_find_body_ok (c1 b : ℕ) (hF : osx5SubFn.Spec c1 P b) (hstd : Std lim)
    (a : List ℕ) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) (B : ℕ) (hB : B = lim.word.toNat)
    (hdep : d < lim.depth) (hpw : osx5A a 4 = 2^osx5A a 3) (hpr : osx5A a 5 < 2^osx5A a 3)
    (hrd : ∀ i < osx5A a 1, osx5Rd lim μ r (osx5A a 0+i*osx5A a 2) 1 (2^osx5A a 3-1))
    (hw : ((2^osx5A a 3*2+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word) (j : ℕ) (hj : j < osx5A a 1)
    (s : SlSt) (hI : osx5FindI a μ r0 s j) :
    smOk (osx5FindEnv c1 b) lim P d B (osx5FindBody b) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm, hr0⟩ := hI
  obtain ⟨e1, e2, e3, e4⟩ := hrd j hj 0 (by omega)
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have h9' : s.ρ 9 ≤ 1 := by rw [h9]; split_ifs <;> omega
  simp only [add_zero] at e1 e2 e3 e4
  have hA : (μ (osx5A a 0+j*osx5A a 2)).toNat < 2^osx5A a 3 := by
    have : 0 < 2^osx5A a 3 := by positivity
    omega
  simp only [smOk, osx5FindBody]
  refine ⟨?_, ?_, ?_⟩
  · simp [Sm.ok, slRok, slEv, h0, h6, h2, hm, hr0]
    refine ⟨by omega, e1, hr (by exact_mod_cast e2), e3⟩
  · have hst : Sm.step (osx5FindEnv c1 b) (Sm.ld 7 (Expr.op Op.add (v 0) (Expr.op Op.mul (v 6) (v 2)))) s =
        ⟨Function.update s.ρ 7 (μ (osx5A a 0+j*osx5A a 2)).toNat, μ, r0⟩ := by
      simp [Sm.step, slEv, h0, h6, h2, hm, hr0]
    rw [hst]
    refine osx5_ok_call (fn := fun _ => osx5SubFn) (cs := fun _ => c1) b 8 _ hF hstd0 hdep _ ?_ ?_ ?_
    · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> simp [slRok]
    · simp [osx5SubFn, slEv, Function.update_apply, h3, h4, h5, hpw]
      have e4' : μ (osx5A a 0+j*osx5A a 2) ≤ (2^osx5A a 3 : ℤ) - 1 := by
        have := e4
        rw [Nat.cast_sub Nat.one_le_two_pow] at this
        push_cast at this
        exact this
      refine ⟨by linarith, hpr, by exact_mod_cast hw⟩
    · simp [osx5SubFn]
  · have hst : Sm.step (osx5FindEnv c1 b) (Sm.ld 7 (Expr.op Op.add (v 0) (Expr.op Op.mul (v 6) (v 2)))) s =
        ⟨Function.update s.ρ 7 (μ (osx5A a 0+j*osx5A a 2)).toNat, μ, r0⟩ := by
      simp [Sm.step, slEv, h0, h6, h2, hm, hr0]
    rw [hst]
    have hc := osx5_step_call (fn := fun _ => osx5SubFn) (cs := fun _ => c1) b 8
      [v 3, v 7, v 5, v 4] ⟨Function.update s.ρ 7 (μ (osx5A a 0+j*osx5A a 2)).toNat, μ, r0⟩
    have hc' : Sm.step (osx5FindEnv c1 b) (Sm.call b [v 3, v 7, v 5, v 4] 8)
        ⟨Function.update s.ρ 7 (μ (osx5A a 0+j*osx5A a 2)).toNat, μ, r0⟩ = _ := hc
    rw [hc']
    have hB1 : 1 ≤ B := by omega
    rcases (show s.ρ 9 = 0 ∨ s.ρ 9 = 1 by omega) with h | h <;>
    by_cases hs : osx5Sub (s.ρ 3) (μ (osx5A a 0 + j * osx5A a 2)).toNat (s.ρ 5) <;>
    simp [smOk, Sm.ok, Sm.step, slRok, slEv, osx5SubFn, Function.update_apply, Cn.ok, Cn.b, h, hs, hB1]
    all_goals omega

theorem osx5_find_spec (c1 b : ℕ) {p : ℕ} (hF : osx5SubFn.Spec c1 P b)
    (hp : P[p]? = some (osx5FindS b)) : osx5FindFn.Spec (c1+150) P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hdep, hpw, hpr, hrd, hw, hlen⟩ := hyp
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hlenB : osx5A a 1 ≤ B := by omega
  have hit := osx5_find_iter c1 b a μ r0
  have hmain := m3proc3_imeets (d := d) (osx5FindEnv c1 b) hBw osx5FindPre osx5FindPost
    (osx5FindBody b) 6 (v 1) (osx5A a 1) a μ r0 hp ?_ (by simp [osx5FindBody, Sm.dest]) ?_ ?_ ?_ hlen
  rotate_left
  · simp [smOk, osx5FindPre, Sm.ok, slRok, m3init]
  · intro j hj
    obtain ⟨-, h1, -⟩ := hit j hj
    exact ⟨trivial, h1⟩
  · intro j hj
    exact osx5_find_body_ok c1 b hF hstd0 a μ r r0 hr B hBdef (by omega) hpw hpr hrd hw j hj _
      (hit j hj.le)
  · simp [smOk, osx5FindPost, Sm.ok, slRok]
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 1), ((v 1).cost+smCost (osx5FindEnv c1 b) (osx5FindBody b)
        (smIter (osx5FindEnv c1 b) (osx5FindBody b) 6 (smRun (osx5FindEnv c1 b) osx5FindPre (m3init a μ r0)) j)+7)
        ≤ 80 + c1*(osx5A a 3+1) := by
      intro j hj
      have hI := hit j (by simp at hj; omega)
      generalize smIter (osx5FindEnv c1 b) (osx5FindBody b) 6 (smRun (osx5FindEnv c1 b) osx5FindPre (m3init a μ r0)) j = s at *
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm, hr0⟩ := hI
      have hcg : ∀ s' : SlSt, Sm.cost (osx5FindEnv c1 b) (Sm.call b [v 3, v 7, v 5, v 4] 8) s' =
          4+2+c1*(s'.ρ 3+1) := by
        intro s'
        unfold osx5FindEnv
        rw [osx5_cost_call (fn := fun _ => osx5SubFn) (cs := fun _ => c1) b 8 [v 3, v 7, v 5, v 4] s']
        simp [osx5SubFn, slEv, Expr.cost]
      simp only [smCost, osx5FindBody]
      rw [hcg]
      simp [Sm.cost, Expr.cost, Cn.cost, Sm.step, Function.update_apply, h3]
      nlinarith
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    have c1' : smCost (osx5FindEnv c1 b) osx5FindPre (m3init a μ r0) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5FindPre]
    have c2 : smCost (osx5FindEnv c1 b) osx5FindPost (smIter (osx5FindEnv c1 b) (osx5FindBody b) 6 (smRun (osx5FindEnv c1 b) osx5FindPre (m3init a μ r0)) (osx5A a 1)) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5FindPost]
    simp only [osx5FindFn, Expr.cost] at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g9, g10, gm, gr⟩ := hit _ le_rfl
    simp only [m3fin, osx5FindPost, smRun, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · simp only [osx5FindFn, osx5FindIdx]; rw [h1]; simp [g10]; rfl
    · simp only [osx5FindFn]; rw [h2]; simpa using gm
    · simp only [osx5FindFn]; refine hr.trans ?_; simpa [gr] using h3

theorem osx5_find_done (c1 : ℕ) : ∃ (s : ℕ → Stmt) (c : ℕ), ∀ P p b, P[p]? = some (s b) →
    osx5SubFn.Spec c1 P b → osx5FindFn.Spec c P p :=
  ⟨osx5FindS, c1+150, fun P p b hp hF => osx5_find_spec c1 b hF hp⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5Scan` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `scan` leaf

`scan(ptr, len, stride, z, m)`: first `i < len` whose first `m` words agree with those at `z`
(calls `eq`), else `len`. Registers as `find`: `6 i, 7 addr, 8 x, 9 found, 10 idx, 11 t`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

def osx5ScanPre : List Sm := [.set 9 (k 0), .set 10 (v 1)]
def osx5ScanBody (b : ℕ) : List Sm :=
  [.set 7 (v 0 +' (v 6 *' v 2)), .call b [v 7, v 3, v 4] 8, .set 11 (v 8 *' (k 1 -' v 9)),
   .cset (.eq (v 11) (k 1)) 10 (v 6), .set 9 (v 9 +' v 11)]
def osx5ScanPost : List Sm := [.set 0 (v 10)]
def osx5ScanS (b : ℕ) : Stmt :=
  smStmt osx5ScanPre ;; (Stmt.for 6 (v 1) (smStmt (osx5ScanBody b)) ;; smStmt osx5ScanPost)

def osx5ScanEnv (c1 b : ℕ) : SmEnv := osx5Env (fun _ => osx5EqFn) (fun _ => c1)

/-- The property of entry `i`. -/
def osx5ScanP (μ : ℕ → ℤ) (a : List ℕ) (i : ℕ) : Prop :=
  ∀ k < osx5A a 4, μ (osx5A a 0+i*osx5A a 2+k) = μ (osx5A a 3+k)

def osx5ScanI (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = osx5A a 1 ∧ s.ρ 2 = osx5A a 2 ∧ s.ρ 3 = osx5A a 3 ∧
  s.ρ 4 = osx5A a 4 ∧ s.ρ 5 = osx5A a 5 ∧ s.ρ 6 = j ∧
  s.ρ 9 = (if ∃ i, i < j ∧ osx5ScanP μ a i then 1 else 0) ∧
  s.ρ 10 = osx5FirstS (osx5A a 1) (osx5ScanP μ a) j ∧ s.μ = μ ∧ s.r = r0

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_scan_iter (c1 b : ℕ) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ osx5A a 1, osx5ScanI a μ r0
      (smIter (osx5ScanEnv c1 b) (osx5ScanBody b) 6 (smRun (osx5ScanEnv c1 b) osx5ScanPre (m3init a μ r0)) j) j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, osx5ScanPre, osx5ScanI, m3init, Sm.step, slEv, Function.update_apply,
      osx5FirstS_zero, osx5A]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter (osx5ScanEnv c1 b) (osx5ScanBody b) 6 (smRun (osx5ScanEnv c1 b) osx5ScanPre (m3init a μ r0)) j = s at *
    have hex : (∃ i ≤ j, osx5ScanP μ a i) ↔ (∃ i, i < j ∧ osx5ScanP μ a i) ∨ osx5ScanP μ a j := by
      constructor
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with h' | rfl
        · exact Or.inl ⟨i, h', h⟩
        · exact Or.inr h
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, by omega, h⟩
        · exact ⟨j, le_rfl, h⟩
    have hpj' : (∀ k < osx5A a 4, μ (osx5A a 0+j*osx5A a 2+k) = μ (osx5A a 3+k)) ↔ osx5ScanP μ a j :=
      Iff.rfl
    simp only [osx5ScanI, osx5FirstS_succ]
    by_cases hfd : ∃ i, i < j ∧ osx5ScanP μ a i <;> by_cases hpj : osx5ScanP μ a j <;>
    simp [smRun, osx5ScanBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, hm,
      hr, osx5ScanEnv, osx5Env, osx5EqFn, Cn.b, hfd, hpj, hpj', h9, h10, hex] <;>
    first | done | (rw [osx5FirstS, dif_neg hfd])

theorem osx5Rd_mono {lim : Limits} {μ : ℕ → ℤ} {r r0 : Set ℤ} {a m bd : ℕ} (hr : r ⊆ r0)
    (h : osx5Rd lim μ r a m bd) : osx5Rd lim μ r0 a m bd :=
  fun i hi => ⟨(h i hi).1, hr (h i hi).2.1, (h i hi).2.2⟩

theorem osx5_scan_body_ok (c1 b : ℕ) (hF : osx5EqFn.Spec c1 P b) (hstd : Std lim)
    (a : List ℕ) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) (B : ℕ) (hB : B = lim.word.toNat)
    (hdep : d < lim.depth)
    (hrdA : ∀ i < osx5A a 1, osx5Rd lim μ r (osx5A a 0+i*osx5A a 2) (osx5A a 4) lim.word.toNat ∧
      osx5A a 0+i*osx5A a 2 ≤ lim.word.toNat)
    (hrdZ : osx5Rd lim μ r (osx5A a 3) (osx5A a 4) lim.word.toNat) (j : ℕ) (hj : j < osx5A a 1)
    (s : SlSt) (hI : osx5ScanI a μ r0 s j) :
    smOk (osx5ScanEnv c1 b) lim P d B (osx5ScanBody b) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm, hr0⟩ := hI
  obtain ⟨hA1, hA2⟩ := hrdA j hj
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have h9' : s.ρ 9 ≤ 1 := by rw [h9]; split_ifs <;> omega
  have hmul : j*osx5A a 2 ≤ osx5A a 0+j*osx5A a 2 := by omega
  have hst : Sm.step (osx5ScanEnv c1 b) (Sm.set 7 (Expr.op Op.add (v 0) (Expr.op Op.mul (v 6) (v 2)))) s =
      ⟨Function.update s.ρ 7 (osx5A a 0+j*osx5A a 2), μ, r0⟩ := by
    simp [Sm.step, slEv, h0, h6, h2, hm, hr0]
  simp only [smOk, osx5ScanBody]
  refine ⟨?_, ?_, ?_⟩
  · simp [Sm.ok, slRok, slEv, h0, h6, h2]
    refine ⟨by omega, by omega⟩
  · rw [hst]
    refine osx5_ok_call (fn := fun _ => osx5EqFn) (cs := fun _ => c1) b 8 _ hF hstd0 hdep _ ?_ ?_ ?_
    · intro e he; simp at he; rcases he with rfl | rfl | rfl <;> simp [slRok]
    · simp only [osx5EqFn, List.map_cons, List.map_nil, slEv, Function.update_apply]
      simp [h3, h4]
      exact ⟨osx5Rd_mono hr hA1, osx5Rd_mono hr hrdZ⟩
    · simp [osx5EqFn]
  · rw [hst]
    have hc' : Sm.step (osx5ScanEnv c1 b) (Sm.call b [v 7, v 3, v 4] 8)
        ⟨Function.update s.ρ 7 (osx5A a 0+j*osx5A a 2), μ, r0⟩ = _ := osx5_step_call (fn := fun _ => osx5EqFn) (cs := fun _ => c1) b 8 _ _
    rw [hc']
    have hB1 : 1 ≤ B := by omega
    by_cases hs : ∀ k < osx5A a 4, μ (osx5A a 0+j*osx5A a 2+k) = μ (osx5A a 3+k)
    · have hW : (if ∀ k < osx5A a 4, μ (osx5A a 0+j*osx5A a 2+k) = μ (osx5A a 3+k) then 1 else 0 : ℕ) = 1 :=
        if_pos hs
      rcases (show s.ρ 9 = 0 ∨ s.ρ 9 = 1 by omega) with h | h <;>
      simp [smOk, Sm.ok, Sm.step, slRok, slEv, osx5EqFn, Function.update_apply, Cn.ok, Cn.b, h, hW, hB1,
        h4, h3, eq_true_intro hs] <;> (split_ifs <;> first | omega | simp_all)
    · have hW : (if ∀ k < osx5A a 4, μ (osx5A a 0+j*osx5A a 2+k) = μ (osx5A a 3+k) then 1 else 0 : ℕ) = 0 :=
        if_neg hs
      rcases (show s.ρ 9 = 0 ∨ s.ρ 9 = 1 by omega) with h | h <;>
      simp [smOk, Sm.ok, Sm.step, slRok, slEv, osx5EqFn, Function.update_apply, Cn.ok, Cn.b, h, hW, hB1,
        h4, h3, eq_false hs] <;> (split_ifs <;> first | omega | simp_all)

theorem osx5_scan_spec (c1 b : ℕ) {p : ℕ} (hF : osx5EqFn.Spec c1 P b)
    (hp : P[p]? = some (osx5ScanS b)) : osx5ScanFn.Spec (c1+150) P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hdep, hlen, hrdA, hrdZ⟩ := hyp
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hlenB : osx5A a 1 ≤ B := by omega
  have hit := osx5_scan_iter c1 b a μ r0
  have hmain := m3proc3_imeets (d := d) (osx5ScanEnv c1 b) hBw osx5ScanPre osx5ScanPost
    (osx5ScanBody b) 6 (v 1) (osx5A a 1) a μ r0 hp ?_ (by simp [osx5ScanBody, Sm.dest]) ?_ ?_ ?_ hlen
  rotate_left
  · simp [smOk, osx5ScanPre, Sm.ok, slRok, m3init]
  · intro j hj
    obtain ⟨-, h1, -⟩ := hit j hj
    exact ⟨trivial, h1⟩
  · intro j hj
    exact osx5_scan_body_ok c1 b hF hstd0 a μ r r0 hr B hBdef (by omega) hrdA hrdZ j hj _
      (hit j hj.le)
  · simp [smOk, osx5ScanPost, Sm.ok, slRok]
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 1), ((v 1).cost+smCost (osx5ScanEnv c1 b) (osx5ScanBody b)
        (smIter (osx5ScanEnv c1 b) (osx5ScanBody b) 6 (smRun (osx5ScanEnv c1 b) osx5ScanPre (m3init a μ r0)) j)+7)
        ≤ 80 + c1*(osx5A a 4+1) := by
      intro j hj
      have hI := hit j (by simp at hj; omega)
      generalize smIter (osx5ScanEnv c1 b) (osx5ScanBody b) 6 (smRun (osx5ScanEnv c1 b) osx5ScanPre (m3init a μ r0)) j = s at *
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, hm, hr0⟩ := hI
      have hcg : ∀ s' : SlSt, Sm.cost (osx5ScanEnv c1 b) (Sm.call b [v 7, v 3, v 4] 8) s' =
          3+2+c1*(s'.ρ 4+1) := by
        intro s'
        unfold osx5ScanEnv
        rw [osx5_cost_call (fn := fun _ => osx5EqFn) (cs := fun _ => c1) b 8 [v 7, v 3, v 4] s']
        simp [osx5EqFn, slEv, Expr.cost]
      simp only [smCost, osx5ScanBody]
      rw [hcg]
      simp [Sm.cost, Expr.cost, Cn.cost, Sm.step, Function.update_apply, h4]
      nlinarith
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    have c1' : smCost (osx5ScanEnv c1 b) osx5ScanPre (m3init a μ r0) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5ScanPre]
    have c2 : smCost (osx5ScanEnv c1 b) osx5ScanPost (smIter (osx5ScanEnv c1 b) (osx5ScanBody b) 6 (smRun (osx5ScanEnv c1 b) osx5ScanPre (m3init a μ r0)) (osx5A a 1)) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5ScanPost]
    simp only [osx5ScanFn, Expr.cost] at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g9, g10, gm, gr⟩ := hit _ le_rfl
    simp only [m3fin, osx5ScanPost, smRun, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · simp only [osx5ScanFn, osx5ScanIdx]; rw [h1]; simp [g10]; rfl
    · simp only [osx5ScanFn]; rw [h2]; simpa using gm
    · simp only [osx5ScanFn]; refine hr.trans ?_; simpa [gr] using h3

theorem osx5_scan_done (c1 : ℕ) : ∃ (s : ℕ → Stmt) (c : ℕ), ∀ P p b, P[p]? = some (s b) →
    osx5EqFn.Spec c1 P b → osx5ScanFn.Spec c P p :=
  ⟨osx5ScanS, c1+150, fun P p b hp hF => osx5_scan_spec c1 b hF hp⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5Pre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `pre` leaf (program, memory and facts)

`pre(L, cat, z, g, pre, n)`: registers `0..5` arguments, `6 t, 7 addr, 8 ptr, 9 len, 10 g*len,
11 z', 12 m, 13 scan result, 14 stored value`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

def osx5PreB6 : List Sm :=
  [.set 7 (v 1 +' (v 6 *' k 2)), .ld 8 (v 7), .ld 9 (v 7 +' k 1), .set 10 (v 3 *' v 9),
   .set 11 (v 2 +' (v 0 -' v 6)), .set 12 (v 6 +' k 1)]
def osx5PreCall (b : ℕ) : Sm := .call b [v 8, v 10, v 0 +' k 2, v 11, v 12] 13
def osx5PreB3 : List Sm :=
  [.set 14 (k 0), .cset (.lt (v 13) (v 10)) 14 (v 13 +' k 1), .stm1 (v 4 +' v 6) (v 14)]
def osx5PreBody (b : ℕ) : List Sm := osx5PreB6 ++ osx5PreCall b :: osx5PreB3
def osx5PrePost : List Sm := [.set 0 (k 0)]
def osx5PreS (b : ℕ) : Stmt :=
  smStmt [] ;; (Stmt.for 6 (v 0 +' k 1) (smStmt (osx5PreBody b)) ;; smStmt osx5PrePost)

def osx5PreEnv (c1 b : ℕ) : SmEnv := osx5Env (fun _ => osx5ScanFn) (fun _ => c1)

def osx5PreMemJ (μ : ℕ → ℤ) (L cat z g pre j : ℕ) : ℕ → ℤ := fun y =>
  if pre ≤ y ∧ y < pre+j then osx5PreVal μ L cat z g (y-pre) else μ y

theorem osx5First_le (len : ℕ) (p : ℕ → Prop) : osx5First len p ≤ len := by
  unfold osx5First
  split_ifs with h
  · exact le_of_lt (Nat.find_spec h).1 |>.trans' (le_refl _) |> fun x => x
  · exact le_rfl

theorem osx5ScanIdx_le (μ : ℕ → ℤ) (ptr len stride z m : ℕ) : osx5ScanIdx μ ptr len stride z m ≤ len :=
  osx5First_le _ _

theorem osx5First_congr (len : ℕ) (p q : ℕ → Prop) (h : ∀ i < len, p i ↔ q i) :
    osx5First len p = osx5First len q := by
  have : (fun i => i < len ∧ p i) = fun i => i < len ∧ q i := by
    funext i; apply propext; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h i h1).1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h i h1).2 h2⟩
  unfold osx5First
  by_cases hq : ∃ i, i < len ∧ q i
  · have hp : ∃ i, i < len ∧ p i := by
      obtain ⟨i, h1, h2⟩ := hq; exact ⟨i, h1, (h i h1).2 h2⟩
    rw [dif_pos hp, dif_pos hq]
    simp only [this]
  · have hp : ¬ ∃ i, i < len ∧ p i := by
      rintro ⟨i, h1, h2⟩; exact hq ⟨i, h1, (h i h1).1 h2⟩
    rw [dif_neg hp, dif_neg hq]

theorem osx5ScanIdx_congr (μ μ' : ℕ → ℤ) (ptr len stride z m : ℕ) (hm : m ≤ stride)
    (h1 : ∀ i < len, ∀ k < m, μ' (ptr+i*stride+k) = μ (ptr+i*stride+k))
    (h2 : ∀ k < m, μ' (z+k) = μ (z+k)) :
    osx5ScanIdx μ' ptr len stride z m = osx5ScanIdx μ ptr len stride z m := by
  unfold osx5ScanIdx
  refine osx5First_congr _ _ _ fun i hi => ?_
  constructor <;> intro h k hk
  · rw [← h1 i hi k hk, ← h2 k hk]; exact h k hk
  · rw [h1 i hi k hk, h2 k hk]; exact h k hk

theorem osx5Rd_xfer {lim : Limits} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {a m m' bd bd' : ℕ}
    (h : osx5Rd lim μ r a m bd) (hm : m' ≤ m) (hbd : bd ≤ bd') (hμ : ∀ i < m', μ' (a+i) = μ (a+i))
    (hr : r ⊆ r') : osx5Rd lim μ' r' a m' bd' := by
  intro i hi
  obtain ⟨e1, e2, e3, e4⟩ := h i (by omega)
  rw [hμ i hi]
  exact ⟨e1, hr e2, e3, le_trans e4 (by exact_mod_cast hbd)⟩

theorem osx5Rd_shift {lim : Limits} {μ : ℕ → ℤ} {r : Set ℤ} {a m m' c bd : ℕ}
    (h : osx5Rd lim μ r a m bd) (hm : c+m' ≤ m) : osx5Rd lim μ r (a+c) m' bd := by
  intro i hi
  have := h (c+i) (by omega)
  rwa [← add_assoc] at this

theorem osx5_entry_lt (ptr len stride i k : ℕ) (hi : i < len) (hk : k < stride) :
    ptr+i*stride+k < ptr+len*stride := by
  have : (i+1)*stride ≤ len*stride := Nat.mul_le_mul_right _ hi
  nlinarith

structure osx5PreH (lim : Limits) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) : Prop where
  g1 : osx5A a 3 ≤ 1
  cat : osx5Rd lim μ r0 (osx5A a 1) (2*(osx5A a 0+1)) lim.word.toNat
  len : ∀ t ≤ osx5A a 0, osx5Len μ (osx5A a 1) t ≤ (osx5A a 5+2)^t*2^osx5A a 5
  ent : ∀ t ≤ osx5A a 0, ∀ i < osx5Len μ (osx5A a 1) t,
    osx5Rd lim μ r0 (osx5Ptr μ (osx5A a 1) t+i*(osx5A a 0+2)) (osx5A a 0+2) (2^osx5A a 5-1)
  zr : osx5Rd lim μ r0 (osx5A a 2) (osx5A a 0+1) (2^osx5A a 5-1)
  prsp : osx5A a 4+osx5A a 0+1 ≤ lim.space
  d1 : osx5Disj (osx5A a 4) (osx5A a 0+1) (osx5A a 1) (2*(osx5A a 0+1))
  d2 : ∀ t ≤ osx5A a 0, osx5Disj (osx5A a 4) (osx5A a 0+1) (osx5Ptr μ (osx5A a 1) t)
    (osx5Len μ (osx5A a 1) t*(osx5A a 0+2))
  d3 : osx5Disj (osx5A a 4) (osx5A a 0+1) (osx5A a 2) (osx5A a 0+1)

def osx5PreI (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = osx5A a 1 ∧ s.ρ 2 = osx5A a 2 ∧ s.ρ 3 = osx5A a 3 ∧
  s.ρ 4 = osx5A a 4 ∧ s.ρ 5 = osx5A a 5 ∧ s.ρ 6 = j ∧
  s.μ = osx5PreMemJ μ (osx5A a 0) (osx5A a 1) (osx5A a 2) (osx5A a 3) (osx5A a 4) j ∧
  r0 ⊆ s.r ∧ m3cells (osx5A a 4) j ⊆ s.r

theorem osx5_pre_cells {lim : Limits} (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : osx5PreH lim a μ r0)
    (j : ℕ) (hj : j ≤ osx5A a 0+1) (M : ℕ → ℤ)
    (hM : M = osx5PreMemJ μ (osx5A a 0) (osx5A a 1) (osx5A a 2) (osx5A a 3) (osx5A a 4) j) :
    (∀ i < 2*(osx5A a 0+1), M (osx5A a 1+i) = μ (osx5A a 1+i)) ∧
    (∀ t ≤ osx5A a 0, ∀ i < osx5Len μ (osx5A a 1) t, ∀ k < osx5A a 0+2,
      M (osx5Ptr μ (osx5A a 1) t+i*(osx5A a 0+2)+k) = μ (osx5Ptr μ (osx5A a 1) t+i*(osx5A a 0+2)+k)) ∧
    (∀ k < osx5A a 0+1, M (osx5A a 2+k) = μ (osx5A a 2+k)) := by
  have key : ∀ y, (osx5A a 4+(osx5A a 0+1) ≤ y ∨ y < osx5A a 4) → M y = μ y := by
    intro y hy; rw [hM]; simp only [osx5PreMemJ]; rw [if_neg (by omega)]
  refine ⟨fun i hi => key _ ?_, fun t ht i hi k hk => key _ ?_, fun k hk => key _ ?_⟩
  · rcases H.d1 with h | h <;> omega
  · have := osx5_entry_lt (osx5Ptr μ (osx5A a 1) t) _ (osx5A a 0+2) i k hi hk
    rcases H.d2 t ht with h | h <;> omega
  · rcases H.d3 with h | h <;> omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5PreIter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `pre` leaf (loop invariant)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5_pre_memstep (μ M : ℕ → ℤ) (L cat z g pre j : ℕ) (hm : M = osx5PreMemJ μ L cat z g pre j)
    (v : ℤ) (hv : v = osx5PreVal μ L cat z g j) :
    Function.update M (pre+j) v = osx5PreMemJ μ L cat z g pre (j+1) := by
  funext y
  subst hm hv
  simp only [osx5PreMemJ, Function.update_apply]
  by_cases hy : y = pre+j
  · subst hy; simp
  · rw [if_neg hy]
    by_cases h : pre ≤ y ∧ y < pre+j
    · rw [if_pos h, if_pos ⟨h.1, by omega⟩]
    · rw [if_neg h, if_neg (by omega)]

theorem osx5_pre_rstep (pre j : ℕ) (r0 R : Set ℤ) (hr : r0 ⊆ R) (hc : m3cells pre j ⊆ R) :
    m3cells pre (j+1) ⊆ insert ((pre+j : ℕ) : ℤ) R := by
  intro z hz
  simp only [m3cells, Set.mem_ofPred_eq] at hz
  by_cases h : z = ((pre+j : ℕ) : ℤ)
  · subst h; exact Set.mem_insert _ _
  · refine Set.mem_insert_of_mem _ (hc ?_)
    simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

section

variable {lim : Limits}

theorem osx5_pre_iter (c1 b : ℕ) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : osx5PreH lim a μ r0) :
    ∀ j ≤ osx5A a 0+1, osx5PreI a μ r0
      (smIter (osx5PreEnv c1 b) (osx5PreBody b) 6 (smRun (osx5PreEnv c1 b) [] (m3init a μ r0)) j) j := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨by simp [smIter, smRun, m3init, osx5A], by simp [smIter, smRun, m3init, osx5A],
      by simp [smIter, smRun, m3init, osx5A], by simp [smIter, smRun, m3init, osx5A],
      by simp [smIter, smRun, m3init, osx5A], by simp [smIter, smRun, m3init, osx5A],
      by simp [smIter, smRun, m3init], ?_, ?_, ?_⟩
    · funext z; simp [smIter, smRun, m3init, osx5PreMemJ]
    · simp [smIter, smRun, m3init]
    · intro z hz; simp only [m3cells, Set.mem_ofPred_eq] at hz; omega
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, hm, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter (osx5PreEnv c1 b) (osx5PreBody b) 6 (smRun (osx5PreEnv c1 b) [] (m3init a μ r0)) j = s at *
    obtain ⟨hcat, hent, hz⟩ := osx5_pre_cells a μ r0 H j (by omega) s.μ hm
    have hA1 := hcat (j*2) (by omega)
    have hA2 : s.μ (osx5A a 1+j*2+1) = μ (osx5A a 1+j*2+1) := by
      have := hcat (j*2+1) (by omega); rwa [← add_assoc] at this
    have hP : osx5Ptr μ (osx5A a 1) j = (μ (osx5A a 1+j*2)).toNat := by
      simp [osx5Ptr, Nat.mul_comm]
    have hLn : osx5Len μ (osx5A a 1) j = (μ (osx5A a 1+j*2+1)).toNat := by
      simp [osx5Len, Nat.mul_comm, add_assoc]
    have hg := H.g1
    have hlen : osx5A a 3 * osx5Len μ (osx5A a 1) j ≤ osx5Len μ (osx5A a 1) j := by
      rcases (by omega : osx5A a 3 = 0 ∨ osx5A a 3 = 1) with h | h <;> simp [h]
    have hsc : osx5ScanIdx s.μ (osx5Ptr μ (osx5A a 1) j) (osx5A a 3 * osx5Len μ (osx5A a 1) j)
        (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1) =
        osx5ScanIdx μ (osx5Ptr μ (osx5A a 1) j) (osx5A a 3 * osx5Len μ (osx5A a 1) j)
        (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1) :=
      osx5ScanIdx_congr _ _ _ _ _ _ _ (by omega)
        (fun i hi k hk => hent j (by omega) i (by omega) k (by omega))
        (fun k hk => by
          have := hz (osx5A a 0-j+k) (by omega); rwa [← add_assoc] at this)
    rw [hP, hLn] at hsc
    have hPV : osx5PreVal μ (osx5A a 0) (osx5A a 1) (osx5A a 2) (osx5A a 3) j =
        if osx5ScanIdx μ (μ (osx5A a 1+j*2)).toNat (osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat)
          (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1) = osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat
        then -1 else ((osx5ScanIdx μ (μ (osx5A a 1+j*2)).toNat
          (osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat)
          (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1) : ℕ) : ℤ) := by
      simp only [osx5PreVal, hP, hLn]
    have hxle := osx5ScanIdx_le μ (μ (osx5A a 1+j*2)).toNat (osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat)
          (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1)
    have hxl : (osx5ScanIdx μ (μ (osx5A a 1+j*2)).toNat (osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat)
          (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1) < osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat) ↔
        ¬ (osx5ScanIdx μ (μ (osx5A a 1+j*2)).toNat (osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat)
          (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1) = osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat) :=
      ⟨fun h => h.ne, fun h => lt_of_le_of_ne hxle h⟩
    by_cases hx : osx5ScanIdx μ (μ (osx5A a 1+j*2)).toNat (osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat)
          (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1) = osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat <;>
    simp [osx5PreI, smRun, osx5PreBody, osx5PreB6, osx5PreCall, osx5PreB3, Sm.step, slEv, Cn.b,
      Function.update_apply, h0, h1, h2, h3, h4, h5, h6, osx5PreEnv, osx5Env, osx5ScanFn, hA1, hA2, hsc, hx, hxl]
    all_goals refine ⟨?_, fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
    all_goals first
      | (rw [hm]; exact osx5_pre_memstep _ _ _ _ _ _ _ _ rfl _ (by rw [hPV]; simp [hx]))
      | exact osx5_pre_rstep _ _ _ _ hr hc

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5Sha` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `sha` leaf (program and loop invariant)

`sha(n, pw, L, path, priv, dst, dummy)`: for `e ≤ L`, `dec` of the shell mask `e`. Registers
`0..6` arguments, `7 e, 8 addr, 9 addr', 10 x1, 11 x2, 12 mask, 13 result`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

def osx5ShaBody (b : ℕ) : List Sm :=
  [.set 8 (v 3 +' (v 2 -' v 7)), .set 9 (v 8), .cset (.lt (v 7) (v 2)) 9 (v 8 -' k 1),
   .ld 10 (v 9), .cset (.eq (v 7) (v 2)) 10 (v 4), .ld 11 (v 8), .set 12 (v 10 -' v 11),
   .call b [v 0, v 1, v 12, v 7, v 5, v 6] 13]
def osx5ShaB7 : List Sm :=
  [.set 8 (v 3 +' (v 2 -' v 7)), .set 9 (v 8), .cset (.lt (v 7) (v 2)) 9 (v 8 -' k 1),
   .ld 10 (v 9), .cset (.eq (v 7) (v 2)) 10 (v 4), .ld 11 (v 8), .set 12 (v 10 -' v 11)]
def osx5ShaPost : List Sm := [.set 0 (k 0)]
def osx5ShaS (b : ℕ) : Stmt :=
  smStmt [] ;; (Stmt.for 7 (v 2 +' k 1) (smStmt (osx5ShaBody b)) ;; smStmt osx5ShaPost)

def osx5ShaEnv (c1 b : ℕ) : SmEnv := osx5Env (fun _ => osx5DecFn) (fun _ => c1)

theorem osx5DecMem_other (μ : ℕ → ℤ) (n m dv dst dummy y : ℕ) (h1 : y < dst ∨ dst+n ≤ y)
    (h2 : y ≠ dummy) : osx5DecMem μ n m dv dst dummy y = μ y := by
  unfold osx5DecMem
  rw [if_neg (by rintro ⟨j, hj, h, -⟩; omega), if_neg (by rintro ⟨h, -⟩; exact h2 h)]

theorem osx5ShMem_other (μ0 : ℕ → ℤ) (n L path priv dst dummy : ℕ)
    (hd1 : ∀ j < L+1, path+j < dst ∨ dst+n ≤ path+j) (hd2 : ∀ j < L+1, path+j ≠ dummy) :
    ∀ e, ∀ i ≤ L, osx5ShMem μ0 n L path priv dst dummy e (path+i) = μ0 (path+i) := by
  intro e
  induction e with
  | zero => intro i _; rfl
  | succ e ih =>
    intro i hi
    simp only [osx5ShMem]
    rw [osx5DecMem_other _ _ _ _ _ _ _ (hd1 i (by omega)) (hd2 i (by omega))]
    exact ih i hi

def osx5ShaI (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = osx5A a 1 ∧ s.ρ 2 = osx5A a 2 ∧ s.ρ 3 = osx5A a 3 ∧
  s.ρ 4 = osx5A a 4 ∧ s.ρ 5 = osx5A a 5 ∧ s.ρ 6 = osx5A a 6 ∧ s.ρ 7 = j ∧
  s.μ = osx5ShMem μ (osx5A a 0) (osx5A a 2) (osx5A a 3) (osx5A a 4) (osx5A a 5) (osx5A a 6) j ∧
  s.r = r0

/-- The facts on the path cells used by the body. -/
structure osx5ShaH (lim : Limits) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) : Prop where
  rd : osx5Rd lim μ r0 (osx5A a 3) (osx5A a 2+1) (2^osx5A a 0-1)
  mono : ∀ e < osx5A a 2, μ (osx5A a 3+(osx5A a 2-e)) ≤ μ (osx5A a 3+(osx5A a 2-e-1))
  mono0 : μ (osx5A a 3) ≤ ((osx5A a 4 : ℕ) : ℤ)
  d1 : ∀ j < osx5A a 2+1, osx5A a 3+j < osx5A a 5 ∨ osx5A a 5+osx5A a 0 ≤ osx5A a 3+j
  d2 : ∀ j < osx5A a 2+1, osx5A a 3+j ≠ osx5A a 6
  pr : osx5A a 4 < 2^osx5A a 0

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_sha_iter (c1 b : ℕ) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (H : osx5ShaH lim a μ r0) :
    ∀ j ≤ osx5A a 2+1, osx5ShaI a μ r0
      (smIter (osx5ShaEnv c1 b) (osx5ShaBody b) 7 (smRun (osx5ShaEnv c1 b) [] (m3init a μ r0)) j) j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, osx5ShaI, m3init, osx5ShMem, osx5A]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter (osx5ShaEnv c1 b) (osx5ShaBody b) 7 (smRun (osx5ShaEnv c1 b) [] (m3init a μ r0)) j = s at *
    have hp : ∀ i ≤ osx5A a 2, s.μ (osx5A a 3+i) = μ (osx5A a 3+i) := by
      intro i hi; rw [hm]; exact osx5ShMem_other _ _ _ _ _ _ _ H.d1 H.d2 j i hi
    have hjL : j ≤ osx5A a 2 := by omega
    by_cases hjl : j < osx5A a 2
    · have e1 : osx5A a 3+(osx5A a 2-j)-1 = osx5A a 3+(osx5A a 2-j-1) := by omega
      have hne : j ≠ osx5A a 2 := by omega
      have hA := hp (osx5A a 2-j) (by omega)
      have hB := hp (osx5A a 2-j-1) (by omega)
      simp [osx5ShaI, smRun, osx5ShaBody, Sm.step, slEv, Function.update_apply, Cn.b, h0, h1, h2, h3, h4, h5, h6, h7, hr, hjl, hne, osx5ShaEnv, osx5Env, osx5DecFn, e1]
      rw [hA, hB, osx5ShMem, osx5ShMask, if_pos hjl, ← hm]
    · have hje : j = osx5A a 2 := by omega
      have hA := hp (osx5A a 2-j) (by omega)
      simp [osx5ShaI, smRun, osx5ShaBody, Sm.step, slEv, Function.update_apply, Cn.b, h0, h1, h2, h3, h4, h5, h6, h7, hr, hjl, hje, osx5ShaEnv, osx5Env, osx5DecFn]
      have hA' : s.μ (osx5A a 3) = μ (osx5A a 3) := by simpa using hp 0 (by omega)
      rw [hje] at hm
      rw [hA', osx5ShMem, osx5ShMask, if_neg (lt_irrefl _), ← hm]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ShaSpec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `sha` leaf (body obligations and spec)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5_smOk_append (E : SmEnv) (lim : Limits) (P : Program) (d B : ℕ) (l1 l2 : List Sm) (s : SlSt) :
    smOk E lim P d B (l1 ++ l2) s ↔ smOk E lim P d B l1 s ∧ smOk E lim P d B l2 (smRun E l1 s) := by
  induction l1 generalizing s with
  | nil => simp [smOk, smRun]
  | cons a l ih => simp only [List.cons_append, smOk, smRun, ih, and_assoc]

theorem osx5ShMask_lt (lim : Limits) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : osx5ShaH lim a μ r0)
    (j : ℕ) (hj : j ≤ osx5A a 2) :
    osx5ShMask μ (osx5A a 2) (osx5A a 3) (osx5A a 4) j < 2^osx5A a 0 := by
  have hp0 : 0 < 2^osx5A a 0 := by positivity
  unfold osx5ShMask
  split_ifs with h
  · obtain ⟨-, -, h3, h4⟩ := H.rd (osx5A a 2-j-1) (by omega)
    have e : osx5A a 3+(osx5A a 2-j-1) = osx5A a 3+(osx5A a 2-j-1) := rfl
    omega
  · have := H.pr; omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_sha_pre7 (c1 b : ℕ) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : osx5ShaH lim a μ r0)
    (B : ℕ) (hB1 : 1 ≤ B) (hsB : lim.space ≤ B) (hbd : 2^osx5A a 0 ≤ B) (j : ℕ) (hjL : j ≤ osx5A a 2) (s : SlSt)
    (h0 : s.ρ 0 = osx5A a 0) (h1 : s.ρ 1 = osx5A a 1) (h2 : s.ρ 2 = osx5A a 2)
    (h3 : s.ρ 3 = osx5A a 3) (h4 : s.ρ 4 = osx5A a 4) (h5 : s.ρ 5 = osx5A a 5)
    (h6 : s.ρ 6 = osx5A a 6) (h7 : s.ρ 7 = j) (hr : s.r = r0)
    (hp : ∀ i ≤ osx5A a 2, s.μ (osx5A a 3+i) = μ (osx5A a 3+i)) :
    smOk (osx5ShaEnv c1 b) lim P d B osx5ShaB7 s ∧
      (smRun (osx5ShaEnv c1 b) osx5ShaB7 s).ρ 0 = osx5A a 0 ∧
      (smRun (osx5ShaEnv c1 b) osx5ShaB7 s).ρ 1 = osx5A a 1 ∧
      (smRun (osx5ShaEnv c1 b) osx5ShaB7 s).ρ 5 = osx5A a 5 ∧
      (smRun (osx5ShaEnv c1 b) osx5ShaB7 s).ρ 6 = osx5A a 6 ∧
      (smRun (osx5ShaEnv c1 b) osx5ShaB7 s).ρ 7 = j ∧
      (smRun (osx5ShaEnv c1 b) osx5ShaB7 s).ρ 12 =
        osx5ShMask μ (osx5A a 2) (osx5A a 3) (osx5A a 4) j ∧
      (smRun (osx5ShaEnv c1 b) osx5ShaB7 s).μ = s.μ ∧ (smRun (osx5ShaEnv c1 b) osx5ShaB7 s).r = s.r := by
  have hR := H.rd
  have hspc : ∀ i ≤ osx5A a 2, osx5A a 3+i < lim.space ∧ ((osx5A a 3+i : ℕ) : ℤ) ∈ r0 ∧
      0 ≤ μ (osx5A a 3+i) ∧ μ (osx5A a 3+i) ≤ (B : ℤ) := fun i hi => by
    obtain ⟨e1, e2, e3, e4⟩ := hR i (by omega)
    refine ⟨e1, e2, e3, le_trans e4 ?_⟩
    exact_mod_cast (by omega : 2^osx5A a 0-1 ≤ B)
  by_cases hjl : j < osx5A a 2
  · have hne : j ≠ osx5A a 2 := by omega
    have e1 : osx5A a 3+(osx5A a 2-j)-1 = osx5A a 3+(osx5A a 2-j-1) := by omega
    have hA := hp (osx5A a 2-j) (by omega)
    have hB := hp (osx5A a 2-j-1) (by omega)
    obtain ⟨sa1, sa2, sa3, sa4⟩ := hspc (osx5A a 2-j) (by omega)
    obtain ⟨sb1, sb2, sb3, sb4⟩ := hspc (osx5A a 2-j-1) (by omega)
    have hmo := H.mono j hjl
    simp [smOk, smRun, osx5ShaB7, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, Cn.b, Cn.ok,
      h0, h1, h2, h3, h4, h5, h6, h7, hr, hjl, hne, e1, hA, hB, osx5ShMask, sa1, sa2, sa3, sb1, sb2, sb3]
    have em : ((osx5A a 3 : ℕ) : ℤ) + (((osx5A a 2-j : ℕ) : ℤ) - 1) = ((osx5A a 3+(osx5A a 2-j-1) : ℕ) : ℤ) := by
      push_cast; omega
    rw [em]
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨hB1, by omega, by omega⟩, sb2, by exact_mod_cast sa2, hmo, ?_⟩
    linarith
  · have hje : j = osx5A a 2 := by omega
    have hA : s.μ (osx5A a 3) = μ (osx5A a 3) := by simpa using hp 0 (by omega)
    obtain ⟨sa1, sa2, sa3, sa4⟩ := hspc 0 (by omega)
    simp only [add_zero] at sa1 sa2 sa3 sa4
    have hmo := H.mono0
    have hpr := H.pr
    simp [smOk, smRun, osx5ShaB7, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, Cn.b, Cn.ok,
      h0, h1, h2, h3, h4, h5, h6, h7, hr, hjl, hje, hA, osx5ShMask]
    refine ⟨by omega, ⟨sa1, sa2, sa3⟩, hmo, ?_⟩
    omega

theorem osx5_sha_body_ok (c1 b : ℕ) (hF : osx5DecFn.Spec c1 P b) (hstd : Std lim)
    (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : osx5ShaH lim a μ r0) (B : ℕ) (hB : B = lim.word.toNat)
    (hdep : d < lim.depth) (hpw : osx5A a 1 = 2^osx5A a 0)
    (hsp : osx5A a 5+osx5A a 0 ≤ lim.space) (hdsp : osx5A a 6 < lim.space)
    (hdis : osx5A a 6 < osx5A a 5 ∨ osx5A a 5+osx5A a 0 ≤ osx5A a 6) (hLB : osx5A a 2 ≤ B)
    (hw : ((2^osx5A a 0*2+osx5A a 0+16 : ℕ) : ℤ) ≤ lim.word)
    (j : ℕ) (hj : j ≤ osx5A a 2) (s : SlSt) (hI : osx5ShaI a μ r0 s j) :
    smOk (osx5ShaEnv c1 b) lim P d B (osx5ShaBody b) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hm, hr⟩ := hI
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hp : ∀ i ≤ osx5A a 2, s.μ (osx5A a 3+i) = μ (osx5A a 3+i) := by
    intro i hi; rw [hm]; exact osx5ShMem_other _ _ _ _ _ _ _ H.d1 H.d2 j i hi
  have hw' : 2^osx5A a 0*2+osx5A a 0+16 ≤ B := by omega
  have hbd : 2^osx5A a 0 ≤ B := by omega
  obtain ⟨hok7, g0, g1, g5, g6, g7, g12, gm, gr⟩ := osx5_sha_pre7 (d := d) c1 b a μ r0 H B
    (by omega) (by omega) hbd j hj s h0 h1 h2 h3 h4 h5 h6 h7 hr hp
  have hbody : osx5ShaBody b = osx5ShaB7 ++ [Sm.call b [v 0, v 1, v 12, v 7, v 5, v 6] 13] := rfl
  rw [hbody, osx5_smOk_append]
  refine ⟨hok7, ?_⟩
  generalize smRun (osx5ShaEnv c1 b) osx5ShaB7 s = s7 at *
  simp only [smOk]
  refine ⟨?_, trivial⟩
  have hmk := osx5ShMask_lt lim a μ r0 H j hj
  refine osx5_ok_call (fn := fun _ => osx5DecFn) (cs := fun _ => c1) b 13 _ hF hstd0 hdep s7 ?_ ?_ ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok]
  · simp only [osx5DecFn, List.map_cons, List.map_nil, slEv, g0, g1, g5, g6, g7, g12, hpw]
    refine ⟨rfl, hmk, hsp, hdsp, hdis, by simp only [osx5A_c0, osx5A_cs]; omega, hw⟩
  · simp [osx5DecFn]

theorem osx5_sha_spec (c1 b : ℕ) {p : ℕ} (hF : osx5DecFn.Spec c1 P b)
    (hp : P[p]? = some (osx5ShaS b)) : osx5ShaFn.Spec (c1+150) P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hdep, hpw, hpr, hrd, hsp, hdsp, hdis, hd1, hd2, hLw, hmono, hmono0, hw⟩ := hyp
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hnB : ((osx5A a 2+1 : ℕ) : ℤ) ≤ lim.word := by
    have : osx5A a 2+1 ≤ B := by
      have : (osx5A a 2+1 : ℤ) ≤ lim.word := by
        have := (show (0:ℤ) ≤ 2^osx5A a 0*2 from by positivity); push_cast at hw; omega
      omega
    exact_mod_cast le_trans (by exact_mod_cast this) hBw
  have H : osx5ShaH lim a μ r0 := ⟨fun i hi => ⟨(hrd i hi).1, hr (hrd i hi).2.1, (hrd i hi).2.2⟩,
    hmono, hmono0, hd1, hd2, hpr⟩
  have hit := osx5_sha_iter (lim := lim) c1 b a μ r0 H
  have hw' : ((2^osx5A a 0*2+osx5A a 0+16 : ℕ) : ℤ) ≤ lim.word := by
    push_cast at hw ⊢; omega
  have hmain := m3proc3_imeets (d := d) (osx5ShaEnv c1 b) hBw [] osx5ShaPost (osx5ShaBody b) 7
    (v 2 +' k 1) (osx5A a 2+1) a μ r0 hp trivial (by simp [osx5ShaBody, Sm.dest]) ?_ ?_ ?_ hnB
  rotate_left
  · intro j hj
    obtain ⟨-, -, h2, -⟩ := hit j hj
    simp only [slRok, slEv, h2]
    refine ⟨⟨trivial, by omega, ?_⟩, trivial⟩
    have : ((osx5A a 2+1 : ℕ) : ℤ) ≤ lim.word := hnB
    omega
  · intro j hj
    exact osx5_sha_body_ok c1 b hF hstd0 a μ r0 H B hBdef (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) j (by omega) _ (hit j (by omega))
  · simp [smOk, osx5ShaPost, Sm.ok, slRok]
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 2+1), ((v 2 +' k 1).cost+smCost (osx5ShaEnv c1 b) (osx5ShaBody b)
        (smIter (osx5ShaEnv c1 b) (osx5ShaBody b) 7 (smRun (osx5ShaEnv c1 b) [] (m3init a μ r0)) j)+7)
        ≤ 100 + c1*(osx5A a 0+1) := by
      intro j hj
      have hI := hit j (by simp at hj; omega)
      generalize smIter (osx5ShaEnv c1 b) (osx5ShaBody b) 7 (smRun (osx5ShaEnv c1 b) [] (m3init a μ r0)) j = s at *
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hm, hr0⟩ := hI
      have hcg : ∀ s' : SlSt, Sm.cost (osx5ShaEnv c1 b) (Sm.call b [v 0, v 1, v 12, v 7, v 5, v 6] 13) s' =
          6+2+c1*(s'.ρ 0+1) := by
        intro s'
        unfold osx5ShaEnv
        rw [osx5_cost_call (fn := fun _ => osx5DecFn) (cs := fun _ => c1) b 13 _ s']
        simp [osx5DecFn, slEv, Expr.cost]
      simp only [smCost, osx5ShaBody]
      rw [hcg]
      by_cases c : s.ρ 7 < s.ρ 2 <;> by_cases c' : s.ρ 7 = s.ρ 2 <;>
      simp [Sm.cost, Expr.cost, Cn.cost, Sm.step, slEv, Cn.b, Function.update_apply, h0, c, c']
      all_goals omega
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    have c2 : smCost (osx5ShaEnv c1 b) osx5ShaPost (smIter (osx5ShaEnv c1 b) (osx5ShaBody b) 7
        (smRun (osx5ShaEnv c1 b) [] (m3init a μ r0)) (osx5A a 2+1)) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5ShaPost]
    simp only [osx5ShaFn, Expr.cost, smCost] at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, gm, gr⟩ := hit _ le_rfl
    simp only [m3fin, osx5ShaPost, smRun, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    simp only [smRun] at gm gr
    refine ⟨?_, ?_, ?_⟩
    · simp only [osx5ShaFn]; rw [h1]; simp
    · simp only [osx5ShaFn]; rw [h2, gm]
    · simp only [osx5ShaFn]; exact hr.trans (gr ▸ h3)

theorem osx5_sha_done (c1 : ℕ) : ∃ (s : ℕ → Stmt) (c : ℕ), ∀ P p b, P[p]? = some (s b) →
    osx5DecFn.Spec c1 P b → osx5ShaFn.Spec c P p :=
  ⟨osx5ShaS, c1+150, fun P p b hp hF => osx5_sha_spec c1 b hF hp⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5PreOk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `pre` leaf (body obligations)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_pre_six (c1 b : ℕ) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : osx5PreH lim a μ r0)
    (B : ℕ) (hB : B = lim.word.toNat) (hB1 : 1 ≤ B) (hsB : lim.space ≤ B) (j : ℕ)
    (hjL : j ≤ osx5A a 0) (s : SlSt)
    (h0 : s.ρ 0 = osx5A a 0) (h1 : s.ρ 1 = osx5A a 1) (h2 : s.ρ 2 = osx5A a 2)
    (h3 : s.ρ 3 = osx5A a 3) (h4 : s.ρ 4 = osx5A a 4) (h6 : s.ρ 6 = j) (hr : r0 ⊆ s.r)
    (hA1 : s.μ (osx5A a 1+j*2) = μ (osx5A a 1+j*2))
    (hA2 : s.μ (osx5A a 1+j*2+1) = μ (osx5A a 1+j*2+1)) :
    smOk (osx5PreEnv c1 b) lim P d B osx5PreB6 s ∧
      (smRun (osx5PreEnv c1 b) osx5PreB6 s).ρ 0 = osx5A a 0 ∧
      (smRun (osx5PreEnv c1 b) osx5PreB6 s).ρ 4 = osx5A a 4 ∧
      (smRun (osx5PreEnv c1 b) osx5PreB6 s).ρ 6 = j ∧
      (smRun (osx5PreEnv c1 b) osx5PreB6 s).ρ 8 = (μ (osx5A a 1+j*2)).toNat ∧
      (smRun (osx5PreEnv c1 b) osx5PreB6 s).ρ 10 = osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat ∧
      (smRun (osx5PreEnv c1 b) osx5PreB6 s).ρ 11 = osx5A a 2+(osx5A a 0-j) ∧
      (smRun (osx5PreEnv c1 b) osx5PreB6 s).ρ 12 = j+1 ∧
      (smRun (osx5PreEnv c1 b) osx5PreB6 s).μ = s.μ ∧ (smRun (osx5PreEnv c1 b) osx5PreB6 s).r = s.r := by
  obtain ⟨c1a, c1b, c1c, c1d⟩ := H.cat (j*2) (by omega)
  obtain ⟨c2a, c2b, c2c, c2d⟩ := H.cat (j*2+1) (by omega)
  have hlenB : (μ (osx5A a 1+j*2+1)).toNat ≤ B := by
    rw [← add_assoc] at c2d; omega
  have hg := H.g1
  have hgl : osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat ≤ B := by
    rcases (by omega : osx5A a 3 = 0 ∨ osx5A a 3 = 1) with h | h <;> simp [h] <;> omega
  obtain ⟨z1, z2, z3, z4⟩ := H.zr (osx5A a 0) (by omega)
  have hsp := H.prsp
  simp only [← add_assoc] at c1a c1b c1c c2a c2b c2c
  have m1 : ((osx5A a 1+j*2 : ℕ) : ℤ) ∈ s.r := hr c1b
  have m2 : ((osx5A a 1+j*2+1 : ℕ) : ℤ) ∈ s.r := hr c2b
  simp [smOk, smRun, osx5PreB6, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h1, h2, h3,
    h4, h6, hA1, hA2, m1, m2, c1a, c2a, c1c, c2c]
  refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by push_cast at m1; exact m1,
    ⟨⟨hB1, by omega⟩, by push_cast at m2; exact m2⟩, hgl, ⟨⟨by omega, by omega⟩, by omega⟩, hB1,
    by omega⟩

theorem osx5_pre_body_ok (c1 b : ℕ) (hF : osx5ScanFn.Spec c1 P b) (hstd : Std lim)
    (a : List ℕ) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hrr : r ⊆ r0) (H : osx5PreH lim a μ r0)
    (B : ℕ) (hB : B = lim.word.toNat) (hdep : d+2 ≤ lim.depth) (hbd : 2^osx5A a 5-1 ≤ B)
    (j : ℕ) (hj : j ≤ osx5A a 0) (s : SlSt) (hI : osx5PreI a μ r0 s j) :
    smOk (osx5PreEnv c1 b) lim P d B (osx5PreBody b) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hm, hr, hc⟩ := hI
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  have hB1 : 1 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  obtain ⟨hcat, hent, hz⟩ := osx5_pre_cells a μ r0 H j (by omega) s.μ hm
  have hA1 := hcat (j*2) (by omega)
  have hA2 : s.μ (osx5A a 1+j*2+1) = μ (osx5A a 1+j*2+1) := by
    have := hcat (j*2+1) (by omega); rwa [← add_assoc] at this
  have hP : osx5Ptr μ (osx5A a 1) j = (μ (osx5A a 1+j*2)).toNat := by
    simp [osx5Ptr, Nat.mul_comm]
  have hLn : osx5Len μ (osx5A a 1) j = (μ (osx5A a 1+j*2+1)).toNat := by
    simp [osx5Len, Nat.mul_comm, add_assoc]
  obtain ⟨ok6, g0, g4, g6, g8, g10, g11, g12, gm, gr⟩ := osx5_pre_six (d := d) c1 b a μ r0 H B hB
    hB1 hsB j hj s h0 h1 h2 h3 h4 h6 hr hA1 hA2
  have hLsp : osx5A a 0+2 ≤ B := by
    obtain ⟨q1, -⟩ := H.cat (2*osx5A a 0+1) (by omega)
    have := H.prsp; have := H.d1
    rcases H.d1 with h | h <;> omega
  have hgl : osx5A a 3 ≤ 1 := H.g1
  have hlen : osx5A a 3*osx5Len μ (osx5A a 1) j ≤ osx5Len μ (osx5A a 1) j := by
    rcases (by omega : osx5A a 3 = 0 ∨ osx5A a 3 = 1) with h | h <;> simp [h]
  have hbody : osx5PreBody b = osx5PreB6 ++ osx5PreCall b :: osx5PreB3 := rfl
  rw [hbody, osx5_smOk_append]
  refine ⟨ok6, ?_⟩
  generalize smRun (osx5PreEnv c1 b) osx5PreB6 s = s6 at *
  have hc' : Sm.step (osx5PreEnv c1 b) (Sm.call b [v 8, v 10, v 0 +' k 2, v 11, v 12] 13) s6 = _ :=
    osx5_step_call (fn := fun _ => osx5ScanFn) (cs := fun _ => c1) b 13 _ s6
  simp only [smOk, osx5PreCall]
  refine ⟨?_, ?_⟩
  · refine osx5_ok_call (fn := fun _ => osx5ScanFn) (cs := fun _ => c1) b 13 _ hF hstd0
      (by omega) s6 ?_ ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [slRok, slEv, g0] <;> omega
    · simp only [osx5ScanFn, List.map_cons, List.map_nil, slEv, g0, g8, g10, g11, g12, gm, gr, osx5A_c0, osx5A_cs]
      rw [← hP, ← hLn]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · have hlenB : osx5Len μ (osx5A a 1) j ≤ B := by
          rw [hLn]
          obtain ⟨-, -, -, e4⟩ := H.cat (j*2+1) (by omega)
          rw [← add_assoc] at e4; omega
        have : ((B : ℕ) : ℤ) ≤ lim.word := by omega
        exact_mod_cast le_trans (by exact_mod_cast le_trans hlen hlenB) this
      · intro i hi
        have hi' : i < osx5Len μ (osx5A a 1) j := by omega
        have hE := H.ent j hj i hi'
        refine ⟨osx5Rd_xfer hE (by omega) (by omega) (fun k hk => hent j hj i hi' k (by omega)) hr, ?_⟩
        have := (hE 0 (by omega)).1
        omega
      · have hZ := osx5Rd_shift H.zr (c := osx5A a 0-j) (m' := j+1) (by omega)
        exact osx5Rd_xfer hZ le_rfl (by omega) (fun k hk => by
          have := hz (osx5A a 0-j+k) (by omega); rwa [← add_assoc] at this) hr
    · simp [osx5ScanFn]
  · rw [hc']
    have hlenB : osx5Len μ (osx5A a 1) j ≤ B := by
      rw [hLn]
      obtain ⟨-, -, -, e4⟩ := H.cat (j*2+1) (by omega)
      rw [← add_assoc] at e4; omega
    have hpre : osx5A a 4+j < lim.space := by have := H.prsp; omega
    simp only [osx5ScanFn, List.map_cons, List.map_nil, slEv, g0, g8, g10, g11, g12, gm, gr,
      osx5A_c0, osx5A_cs, hP, hLn]
    have hX := osx5ScanIdx_le s.μ (μ (osx5A a 1+j*2)).toNat
      (osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat) (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1)
    generalize osx5ScanIdx s.μ (μ (osx5A a 1+j*2)).toNat
      (osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat) (osx5A a 0+2) (osx5A a 2+(osx5A a 0-j)) (j+1) = X at *
    rw [hLn] at hlen
    by_cases hx : X < osx5A a 3*(μ (osx5A a 1+j*2+1)).toNat <;>
    simp [smOk, osx5PreB3, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, Cn.ok, Cn.b, g4, g6,
      g10, hx]
    all_goals rw [hLn] at hlenB
    all_goals ((repeat' apply And.intro) <;> omega)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5PreCost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `pre` leaf (cost of one iteration)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5_smCost_append (E : SmEnv) (l1 l2 : List Sm) (s : SlSt) :
    smCost E (l1 ++ l2) s = smCost E l1 s + smCost E l2 (smRun E l1 s) := by
  induction l1 generalizing s with
  | nil => simp [smCost, smRun]
  | cons a l ih => simp only [List.cons_append, smCost, smRun, ih, add_assoc]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_pre_iter_cost (c1 b : ℕ) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : osx5PreH lim a μ r0)
    {P : Program} {d : ℕ} (hstd : Std lim)
    (B : ℕ) (hB : B = lim.word.toNat)
    (j : ℕ) (hj : j ≤ osx5A a 0) (s : SlSt) (hI : osx5PreI a μ r0 s j) :
    smCost (osx5PreEnv c1 b) (osx5PreBody b) s ≤
      120 + c1*(((osx5A a 5+2)^osx5A a 0*2^osx5A a 5+1)*(osx5A a 0+4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hm, hr, hc⟩ := hI
  obtain ⟨hs1, hs2⟩ := hstd
  have hB1 : 1 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  obtain ⟨hcat, hent, hz⟩ := osx5_pre_cells a μ r0 H j (by omega) s.μ hm
  have hA1 := hcat (j*2) (by omega)
  have hA2 : s.μ (osx5A a 1+j*2+1) = μ (osx5A a 1+j*2+1) := by
    have := hcat (j*2+1) (by omega); rwa [← add_assoc] at this
  have hLn : osx5Len μ (osx5A a 1) j = (μ (osx5A a 1+j*2+1)).toNat := by
    simp [osx5Len, Nat.mul_comm, add_assoc]
  obtain ⟨-, g0, g4, g6, g8, g10, g11, g12, gm, gr⟩ := osx5_pre_six (d := d) (P := P) c1 b a μ r0 H B hB
    hB1 hsB j hj s h0 h1 h2 h3 h4 h6 hr hA1 hA2
  have hg := H.g1
  have hlen : osx5A a 3*osx5Len μ (osx5A a 1) j ≤ osx5Len μ (osx5A a 1) j := by
    rcases (by omega : osx5A a 3 = 0 ∨ osx5A a 3 = 1) with h | h <;> simp [h]
  have hlW : osx5Len μ (osx5A a 1) j ≤ (osx5A a 5+2)^osx5A a 0*2^osx5A a 5 :=
    le_trans (H.len j hj) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj))
  have hbody : osx5PreBody b = osx5PreB6 ++ osx5PreCall b :: osx5PreB3 := rfl
  rw [hbody, osx5_smCost_append]
  have hcg : ∀ s' : SlSt, Sm.cost (osx5PreEnv c1 b) (osx5PreCall b) s' =
      7+2+c1*((s'.ρ 10+1)*(s'.ρ 12+2)) := by
    intro s'
    unfold osx5PreEnv osx5PreCall
    rw [osx5_cost_call (fn := fun _ => osx5ScanFn) (cs := fun _ => c1) b 13 _ s']
    simp [osx5ScanFn, slEv, Expr.cost]
  generalize smRun (osx5PreEnv c1 b) osx5PreB6 s = s6 at *
  simp only [smCost]
  rw [hcg, g10, g12, ← hLn]
  have h6' : smCost (osx5PreEnv c1 b) osx5PreB6 s ≤ 60 := by
    simp [smCost, Sm.cost, Expr.cost, osx5PreB6]
  have h3' : ∀ s'' : SlSt, smCost (osx5PreEnv c1 b) osx5PreB3 s'' ≤ 40 := by
    intro s''; simp [smCost, Sm.cost, Expr.cost, Cn.cost, osx5PreB3]
  have := h3' (Sm.step (osx5PreEnv c1 b) (osx5PreCall b) s6)
  have hT : (osx5A a 3*osx5Len μ (osx5A a 1) j+1)*(j+1+2) ≤
      (((osx5A a 5+2)^osx5A a 0*2^osx5A a 5+1)*(osx5A a 0+4)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have := Nat.mul_le_mul_left c1 hT
  linarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5PreSpec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `pre` leaf (spec)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx5_pre_spec (c1 b : ℕ) {p : ℕ} (hF : osx5ScanFn.Spec c1 P b)
    (hp : P[p]? = some (osx5PreS b)) : osx5PreFn.Spec (c1+200) P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hdep, hg, ⟨hcat, hcl⟩, hzr, hsp, hdis, hw⟩ := hyp
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have hd0 := hdis 0 (by omega)
  have H : osx5PreH lim a μ r0 :=
    ⟨hg, osx5Rd_mono hr hcat, fun t ht => (hcl t ht).1,
      fun t ht i hi => osx5Rd_mono hr ((hcl t ht).2 i hi), osx5Rd_mono hr hzr, hsp, hd0.1,
      fun t ht => (hdis t ht).2.1, hd0.2.2⟩
  have hwB : 2^osx5A a 5*2+osx5A a 5+osx5A a 0+16 ≤ B := by
    have hBz : ((B : ℕ) : ℤ) = lim.word := by rw [hBdef]; exact Int.toNat_of_nonneg (by omega)
    have : ((2^osx5A a 5*2+osx5A a 5+osx5A a 0+16 : ℕ) : ℤ) ≤ (B : ℤ) := by rw [hBz]; exact hw
    exact_mod_cast this
  have hbd : 2^osx5A a 5-1 ≤ B := by omega
  have hnB : ((osx5A a 0+1 : ℕ) : ℤ) ≤ lim.word := by
    have : osx5A a 0+1 ≤ B := by omega
    exact le_trans (by exact_mod_cast this) hBw
  have hit := osx5_pre_iter (lim := lim) c1 b a μ r0 H
  have hmain := m3proc3_imeets (d := d) (osx5PreEnv c1 b) hBw [] osx5PrePost (osx5PreBody b) 6
    (v 0 +' k 1) (osx5A a 0+1) a μ r0 hp trivial (by simp [osx5PreBody, osx5PreB6, osx5PreCall, osx5PreB3, Sm.dest]) ?_ ?_ ?_ hnB
  rotate_left
  · intro j hj
    obtain ⟨h0, -⟩ := hit j hj
    simp only [slRok, slEv, h0]
    refine ⟨⟨trivial, by omega, ?_⟩, trivial⟩
    omega
  · intro j hj
    exact osx5_pre_body_ok c1 b hF hstd0 a μ r r0 hr H B hBdef hdep hbd j (by omega) _
      (hit j (by omega))
  · simp [smOk, osx5PrePost, Sm.ok, slRok]
  refine hmain.mono ?_ ?_
  · have hs : ∀ j ∈ Finset.range (osx5A a 0+1), ((v 0 +' k 1).cost+smCost (osx5PreEnv c1 b) (osx5PreBody b)
        (smIter (osx5PreEnv c1 b) (osx5PreBody b) 6 (smRun (osx5PreEnv c1 b) [] (m3init a μ r0)) j)+7)
        ≤ 130 + c1*(((osx5A a 5+2)^osx5A a 0*2^osx5A a 5+1)*(osx5A a 0+4)) := by
      intro j hj
      have hj' : j ≤ osx5A a 0 := by simp at hj; omega
      have := osx5_pre_iter_cost (d := d) (P := P) c1 b a μ r0 H hstd0 B hBdef j hj' _ (hit j (by omega))
      simp only [Expr.cost]
      omega
    have hsum := Finset.sum_le_sum hs
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    unfold m3cost
    have c2 : smCost (osx5PreEnv c1 b) osx5PrePost (smIter (osx5PreEnv c1 b) (osx5PreBody b) 6
        (smRun (osx5PreEnv c1 b) [] (m3init a μ r0)) (osx5A a 0+1)) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5PrePost]
    simp only [osx5PreFn, Expr.cost, smCost] at *
    have hX : 4 ≤ ((osx5A a 5+2)^osx5A a 0*2^osx5A a 5+1)*(osx5A a 0+4) := by
      nlinarith [Nat.zero_le ((osx5A a 5+2)^osx5A a 0*2^osx5A a 5)]
    generalize ((osx5A a 5+2)^osx5A a 0*2^osx5A a 5+1)*(osx5A a 0+4) = X at *
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, gm, gr, gc⟩ := hit _ le_rfl
    simp only [m3fin, osx5PrePost, smRun, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    simp only [smRun] at gm gr gc
    refine ⟨?_, ?_, ?_⟩
    · simp only [osx5PreFn]; rw [h1]; simp
    · simp only [osx5PreFn]; rw [h2, gm]; rfl
    · simp only [osx5PreFn]
      intro z hz
      rcases hz with hz | hz
      · exact h3 (gr (hr hz))
      · exact h3 (gc hz)

theorem osx5_pre_done (c1 : ℕ) : ∃ (s : ℕ → Stmt) (c : ℕ), ∀ P p b, P[p]? = some (s b) →
    osx5ScanFn.Spec c1 P b → osx5PreFn.Spec c P p :=
  ⟨osx5PreS, c1+200, fun P p b hp hF => osx5_pre_spec c1 b hF hp⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5Unit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `unit` leaf (program, environment, memory frame)

`unit(n, ws, cat, L, nmax, sh, pre)`; registers `0..6` arguments, `7 priv, 8 pw, 9 ptr, 10 len,
11 idx, 12 g, 13 path, 14 priv', 15 call result`. A straight-line block, run with a zero-length
loop.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

def osx5UPre (b1 b2 b3 b4 : ℕ) : List Sm :=
  [.ld 7 (v 1), .ld 8 (v 1 +' k 2), .ld 9 (v 2 +' (v 3 *' k 2)),
   .ld 10 (v 2 +' (v 3 *' k 2) +' k 1),
   .call b1 [v 9, v 10, v 3 +' k 2, v 0, v 8, v 7] 11,
   .set 12 (k 0), .cset (.lt (v 11) (v 10)) 12 (k 1),
   .set 13 (v 1 +' k 3), .cset (.lt (v 11) (v 10)) 13 (v 9 +' (v 11 *' (v 3 +' k 2))),
   .set 14 (v 12 *' v 7),
   .call b2 [v 1 +' k 3, v 3 +' k 2, k 1] 15, .call b2 [v 5, v 4, k 0] 15,
   .call b3 [v 0, v 8, v 3, v 13, v 14, v 5, v 1 +' v 3 +' k 5] 15,
   .call b4 [v 3, v 2, v 13, v 12, v 6, v 0] 15]
def osx5UPost : List Sm := [.set 0 (k 0)]
def osx5UnitS (b1 b2 b3 b4 : ℕ) : Stmt :=
  smStmt (osx5UPre b1 b2 b3 b4) ;; (Stmt.for 16 (k 0) (smStmt []) ;; smStmt osx5UPost)

def osx5UFn (b1 b2 b3 b4 : ℕ) (p : ℕ) : OS5Fn :=
  if p = b1 then osx5FindFn else if p = b2 then osx5FillFn else if p = b3 then osx5ShaFn
  else osx5PreFn
def osx5UCs (c1 c2 c3 c4 b1 b2 b3 b4 : ℕ) (p : ℕ) : ℕ :=
  if p = b1 then c1 else if p = b2 then c2 else if p = b3 then c3 else c4
def osx5UEnv (c1 c2 c3 c4 b1 b2 b3 b4 : ℕ) : SmEnv :=
  osx5Env (osx5UFn b1 b2 b3 b4) (osx5UCs c1 c2 c3 c4 b1 b2 b3 b4)

section
variable (b1 b2 b3 b4 : ℕ) (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
include hd

theorem osx5UFn_1 : osx5UFn b1 b2 b3 b4 b1 = osx5FindFn := by simp [osx5UFn]
theorem osx5UFn_2 : osx5UFn b1 b2 b3 b4 b2 = osx5FillFn := by
  obtain ⟨h12, -⟩ := hd; simp [osx5UFn, Ne.symm h12]
theorem osx5UFn_3 : osx5UFn b1 b2 b3 b4 b3 = osx5ShaFn := by
  obtain ⟨h12, h13, h14, h23, -⟩ := hd; simp [osx5UFn, Ne.symm h13, Ne.symm h23]
theorem osx5UFn_4 : osx5UFn b1 b2 b3 b4 b4 = osx5PreFn := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hd
  simp [osx5UFn, Ne.symm h14, Ne.symm h24, Ne.symm h34]
theorem osx5UCs_1 (c1 c2 c3 c4 : ℕ) : osx5UCs c1 c2 c3 c4 b1 b2 b3 b4 b1 = c1 := by simp [osx5UCs]
theorem osx5UCs_2 (c1 c2 c3 c4 : ℕ) : osx5UCs c1 c2 c3 c4 b1 b2 b3 b4 b2 = c2 := by
  obtain ⟨h12, -⟩ := hd; simp [osx5UCs, Ne.symm h12]
theorem osx5UCs_3 (c1 c2 c3 c4 : ℕ) : osx5UCs c1 c2 c3 c4 b1 b2 b3 b4 b3 = c3 := by
  obtain ⟨h12, h13, h14, h23, -⟩ := hd; simp [osx5UCs, Ne.symm h13, Ne.symm h23]
theorem osx5UCs_4 (c1 c2 c3 c4 : ℕ) : osx5UCs c1 c2 c3 c4 b1 b2 b3 b4 b4 = c4 := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hd
  simp [osx5UCs, Ne.symm h14, Ne.symm h24, Ne.symm h34]
end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5UnitCall` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `unit` leaf (calls)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

section

variable {lim : Limits} {P : Program} {d B : ℕ} {c1 c2 c3 c4 b1 b2 b3 b4 : ℕ}

theorem osx5U_step (F : OS5Fn) (b x : ℕ) (es : List Expr) (s : SlSt)
    (hfn : osx5UFn b1 b2 b3 b4 b = F) :
    Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) (.call b es x) s =
      ⟨Function.update s.ρ x (F.O (es.map (slEv s.ρ)) s.μ), F.M (es.map (slEv s.ρ)) s.μ,
        F.R (es.map (slEv s.ρ)) s.r⟩ := by
  have := osx5_step_call (fn := osx5UFn b1 b2 b3 b4) (cs := osx5UCs c1 c2 c3 c4 b1 b2 b3 b4) b x es s
  rw [hfn] at this
  exact this

theorem osx5U_cost (F : OS5Fn) (c b x : ℕ) (es : List Expr) (s : SlSt)
    (hfn : osx5UFn b1 b2 b3 b4 b = F) (hcs : osx5UCs c1 c2 c3 c4 b1 b2 b3 b4 b = c) :
    Sm.cost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) (.call b es x) s =
      (es.map Expr.cost).sum+2+c * F.T (es.map (slEv s.ρ)) := by
  have := osx5_cost_call (fn := osx5UFn b1 b2 b3 b4) (cs := osx5UCs c1 c2 c3 c4 b1 b2 b3 b4) b x es s
  rw [hfn, hcs] at this
  exact this

theorem osx5U_ok (F : OS5Fn) (c b x : ℕ) (es : List Expr) (s : SlSt)
    (hfn : osx5UFn b1 b2 b3 b4 b = F) (hcs : osx5UCs c1 c2 c3 c4 b1 b2 b3 b4 b = c)
    (hF : F.Spec c P b) (hstd : Std lim) (hdep : d < lim.depth)
    (hes : ∀ e ∈ es, slRok s.ρ B e) (hy : F.hyp lim (d+1) (es.map (slEv s.ρ)) s.μ s.r)
    (hRs : s.r ⊆ F.R (es.map (slEv s.ρ)) s.r) :
    Sm.ok (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B (.call b es x) s := by
  have := osx5_ok_call (lim := lim) (P := P) (d := d) (B := B) (fn := osx5UFn b1 b2 b3 b4)
    (cs := osx5UCs c1 c2 c3 c4 b1 b2 b3 b4) b x es (by rw [hfn, hcs]; exact hF) hstd hdep s hes
    (by rw [hfn]; exact hy) (by rw [hfn]; exact hRs)
  exact this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5UnitMem` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `unit` leaf (the three memories and their frame)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

def osx5UM1 (μ : ℕ → ℤ) (ws L : ℕ) : ℕ → ℤ := osx5FillFn.M [ws+3, L+2, 1] μ
def osx5UM2 (μ : ℕ → ℤ) (ws L sh nmax : ℕ) : ℕ → ℤ := osx5FillFn.M [sh, nmax, 0] (osx5UM1 μ ws L)
def osx5UM3 (μ : ℕ → ℤ) (n pw ws L path pv sh nmax : ℕ) : ℕ → ℤ :=
  osx5ShaFn.M [n, pw, L, path, pv, sh, ws+L+5] (osx5UM2 μ ws L sh nmax)

theorem osx5UM1_apply (μ : ℕ → ℤ) (ws L y : ℕ) :
    osx5UM1 μ ws L y = if ws+3 ≤ y ∧ y < ws+3+(L+2) then 0 else μ y := by
  simp [osx5UM1, osx5FillFn, osx5A]

theorem osx5UM2_apply (μ : ℕ → ℤ) (ws L sh nmax y : ℕ) :
    osx5UM2 μ ws L sh nmax y = if sh ≤ y ∧ y < sh+nmax then -1 else osx5UM1 μ ws L y := by
  simp [osx5UM2, osx5FillFn, osx5A]

theorem osx5UM3_eq (μ : ℕ → ℤ) (n pw ws L path pv sh nmax : ℕ) :
    osx5UM3 μ n pw ws L path pv sh nmax =
      osx5ShMem (osx5UM2 μ ws L sh nmax) n L path pv sh (ws+L+5) (L+1) := by
  simp [osx5UM3, osx5ShaFn, osx5A]

theorem osx5ShMem_out (μ0 : ℕ → ℤ) (n L path priv dst dummy : ℕ) (y : ℕ)
    (h1 : y < dst ∨ dst+n ≤ y) (h2 : y ≠ dummy) :
    ∀ e, osx5ShMem μ0 n L path priv dst dummy e y = μ0 y := by
  intro e
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [osx5ShMem]
    rw [osx5DecMem_other _ _ _ _ _ _ _ h1 h2]
    exact ih

section

variable (μ : ℕ → ℤ) (n pw ws L path pv sh nmax : ℕ) (hnn : n ≤ nmax)
  (hd12 : osx5Disj ws (L+6) sh nmax)

include hnn hd12

theorem osx5UM_frame (y : ℕ) (hy1 : y < ws ∨ ws+L+6 ≤ y) (hy2 : y < sh ∨ sh+nmax ≤ y) :
    osx5UM2 μ ws L sh nmax y = μ y ∧ osx5UM3 μ n pw ws L path pv sh nmax y = μ y := by
  have e2 : osx5UM2 μ ws L sh nmax y = μ y := by
    rw [osx5UM2_apply, osx5UM1_apply, if_neg (by omega), if_neg (by omega)]
  refine ⟨e2, ?_⟩
  rw [osx5UM3_eq, osx5ShMem_out _ _ _ _ _ _ _ _ (by omega) (by omega), e2]

theorem osx5UM_ws (i : ℕ) (hi : i < 3) :
    osx5UM2 μ ws L sh nmax (ws+i) = μ (ws+i) ∧ osx5UM3 μ n pw ws L path pv sh nmax (ws+i) = μ (ws+i) := by
  have hd := hd12; unfold osx5Disj at hd
  have e2 : osx5UM2 μ ws L sh nmax (ws+i) = μ (ws+i) := by
    rw [osx5UM2_apply, osx5UM1_apply, if_neg (by omega), if_neg (by omega)]
  refine ⟨e2, ?_⟩
  rw [osx5UM3_eq, osx5ShMem_out _ _ _ _ _ _ _ _ (by omega) (by omega), e2]

theorem osx5UM_new (j : ℕ) (hj : j < L+2) :
    osx5UM2 μ ws L sh nmax (ws+3+j) = 0 := by
  have hd := hd12; unfold osx5Disj at hd
  rw [osx5UM2_apply, osx5UM1_apply, if_neg (by omega), if_pos (by omega)]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5UnitData` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `unit` leaf (data of one unit)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5First_spec (len : ℕ) (p : ℕ → Prop) (h : osx5First len p < len) : p (osx5First len p) := by
  unfold osx5First at h ⊢
  by_cases hx : ∃ i, i < len ∧ p i
  · rw [dif_pos hx]; exact (Nat.find_spec hx).2
  · rw [dif_neg hx] at h; omega

theorem osx5Sub_le (n a b : ℕ) (ha : a < 2^n) (hb : b < 2^n) (h : osx5Sub n a b) : a ≤ b := by
  induction n generalizing a b with
  | zero => simp at ha hb; omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    have hh : osx5Sub n (a/2) (b/2) := by
      intro i hi
      have := h (i+1) (by omega)
      simpa [Nat.div_div_eq_div_mul, pow_succ, mul_comm] using this
    have := ih (a/2) (b/2) (by rw [pow_succ] at ha; omega) (by rw [pow_succ] at hb; omega) hh
    simp at h0
    omega

def osx5UIdx (a : List ℕ) (μ : ℕ → ℤ) : ℕ :=
  osx5FindIdx μ (osx5Ptr μ (osx5A a 2) (osx5A a 3)) (osx5Len μ (osx5A a 2) (osx5A a 3))
    (osx5A a 3+2) (osx5A a 0) (μ (osx5A a 1)).toNat
def osx5UPath (a : List ℕ) (μ : ℕ → ℤ) : ℕ :=
  if osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3) then
    osx5Ptr μ (osx5A a 2) (osx5A a 3)+osx5UIdx a μ*(osx5A a 3+2) else osx5A a 1+3
def osx5UPv (a : List ℕ) (μ : ℕ → ℤ) : ℕ :=
  if osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3) then (μ (osx5A a 1)).toNat else 0
def osx5UG (a : List ℕ) (μ : ℕ → ℤ) : ℕ :=
  if osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3) then 1 else 0

theorem osx5UnitMem_eq (a : List ℕ) (μ : ℕ → ℤ) :
    osx5UnitFn.M a μ = osx5PreFn.M [osx5A a 3, osx5A a 2, osx5UPath a μ, osx5UG a μ, osx5A a 6,
      osx5A a 0] (osx5UM3 μ (osx5A a 0) (μ (osx5A a 1+2)).toNat (osx5A a 1) (osx5A a 3)
        (osx5UPath a μ) (osx5UPv a μ) (osx5A a 5) (osx5A a 4)) := by
  simp only [osx5UnitFn, osx5UnitMem, osx5UM3, osx5UM2, osx5UM1, osx5UPath, osx5UPv, osx5UG, osx5UIdx]
  by_cases h : osx5FindIdx μ (osx5Ptr μ (osx5A a 2) (osx5A a 3)) (osx5Len μ (osx5A a 2) (osx5A a 3))
    (osx5A a 3+2) (osx5A a 0) (μ (osx5A a 1)).toNat < osx5Len μ (osx5A a 2) (osx5A a 3) <;>
  simp [h, osx5A]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5UnitFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `unit` leaf (hypotheses bundle and path cells)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

/-- The unit's guard, as used by the proofs. -/
structure osx5UH (lim : Limits) (a : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) : Prop where
  nn : osx5A a 0 ≤ osx5A a 4
  ws3 : osx5Rd lim μ r0 (osx5A a 1) 3 (2^osx5A a 0)
  pw : μ (osx5A a 1+2) = ((2^osx5A a 0 : ℕ) : ℤ)
  pv : μ (osx5A a 1) < 2^osx5A a 0
  sp1 : osx5A a 1+osx5A a 3+6 ≤ lim.space
  sp2 : osx5A a 5+osx5A a 4 ≤ lim.space
  sp3 : osx5A a 6+osx5A a 3+1 ≤ lim.space
  cat : osx5CatOk lim μ r0 (osx5A a 3) (osx5A a 2) (osx5A a 0)
  mono : osx5CatMono μ (osx5A a 2) (osx5A a 3)
  d12 : osx5Disj (osx5A a 1) (osx5A a 3+6) (osx5A a 5) (osx5A a 4)
  d13 : osx5Disj (osx5A a 1) (osx5A a 3+6) (osx5A a 6) (osx5A a 3+1)
  d23 : osx5Disj (osx5A a 5) (osx5A a 4) (osx5A a 6) (osx5A a 3+1)
  dt : ∀ t ≤ osx5A a 3, osx5Disj (osx5A a 1) (osx5A a 3+6) (osx5A a 2) (2*(osx5A a 3+1)) ∧
      osx5Disj (osx5A a 5) (osx5A a 4) (osx5A a 2) (2*(osx5A a 3+1)) ∧
      osx5Disj (osx5A a 6) (osx5A a 3+1) (osx5A a 2) (2*(osx5A a 3+1)) ∧
      osx5Disj (osx5A a 1) (osx5A a 3+6) (osx5Ptr μ (osx5A a 2) t)
        (osx5Len μ (osx5A a 2) t*(osx5A a 3+2)) ∧
      osx5Disj (osx5A a 5) (osx5A a 4) (osx5Ptr μ (osx5A a 2) t)
        (osx5Len μ (osx5A a 2) t*(osx5A a 3+2)) ∧
      osx5Disj (osx5A a 6) (osx5A a 3+1) (osx5Ptr μ (osx5A a 2) t)
        (osx5Len μ (osx5A a 2) t*(osx5A a 3+2))

/-- Outside the two scratch areas. -/
def osx5UOut (a : List ℕ) (y : ℕ) : Prop :=
  (y < osx5A a 1 ∨ osx5A a 1+osx5A a 3+6 ≤ y) ∧ (y < osx5A a 5 ∨ osx5A a 5+osx5A a 4 ≤ y)

section

variable {lim : Limits} {a : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem osx5U_out_cat (H : osx5UH lim a μ r0) (i : ℕ) (hi : i < 2*(osx5A a 3+1)) :
    osx5UOut a (osx5A a 2+i) := by
  obtain ⟨e1, e2, -⟩ := H.dt 0 (by omega)
  unfold osx5Disj at e1 e2
  unfold osx5UOut; constructor <;> omega

theorem osx5U_out_ent (H : osx5UH lim a μ r0) (t : ℕ) (ht : t ≤ osx5A a 3) (i : ℕ)
    (hi : i < osx5Len μ (osx5A a 2) t) (k : ℕ) (hk : k < osx5A a 3+2) :
    osx5UOut a (osx5Ptr μ (osx5A a 2) t+i*(osx5A a 3+2)+k) := by
  obtain ⟨-, -, -, e1, e2, -⟩ := H.dt t ht
  have := osx5_entry_lt (osx5Ptr μ (osx5A a 2) t) _ (osx5A a 3+2) i k hi hk
  unfold osx5Disj at e1 e2
  unfold osx5UOut; constructor <;> omega

theorem osx5U_cat_same (H : osx5UH lim a μ r0) (i : ℕ) (hi : i < 2*(osx5A a 3+1)) :
    osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4) (osx5A a 2+i) = μ (osx5A a 2+i) ∧
    ∀ pw path pv, osx5UM3 μ (osx5A a 0) pw (osx5A a 1) (osx5A a 3) path pv (osx5A a 5) (osx5A a 4)
      (osx5A a 2+i) = μ (osx5A a 2+i) := by
  obtain ⟨o1, o2⟩ := osx5U_out_cat H i hi
  exact ⟨(osx5UM_frame μ (osx5A a 0) 0 (osx5A a 1) (osx5A a 3) 0 0 (osx5A a 5) (osx5A a 4) H.nn H.d12 _ o1 o2).1,
    fun pw path pv => (osx5UM_frame μ (osx5A a 0) pw (osx5A a 1) (osx5A a 3) path pv (osx5A a 5) (osx5A a 4) H.nn H.d12 _ o1 o2).2⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5UnitPath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `unit` leaf (the path and its private mask)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

def osx5UR2 (r : Set ℤ) (ws L sh nmax : ℕ) : Set ℤ :=
  (r ∪ m3cells (ws+3) (L+2)) ∪ m3cells sh nmax

section

variable {lim : Limits} {a : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem osx5U_path_disj (H : osx5UH lim a μ r0) (j : ℕ) (hj : j < osx5A a 3+1) :
    (osx5UPath a μ+j < osx5A a 5 ∨ osx5A a 5+osx5A a 0 ≤ osx5UPath a μ+j) ∧
      osx5UPath a μ+j ≠ osx5A a 1+osx5A a 3+5 := by
  have hd := H.d12; have hnn := H.nn
  unfold osx5Disj at hd
  by_cases hfd : osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3)
  · obtain ⟨o1, o2⟩ := osx5U_out_ent H (osx5A a 3) le_rfl _ hfd j (by omega)
    simp only [osx5UPath, if_pos hfd, ← add_assoc]
    omega
  · simp only [osx5UPath, if_neg hfd]
    omega

theorem osx5U_path_rd (H : osx5UH lim a μ r0) :
    osx5Rd lim (osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4))
      (osx5UR2 r0 (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)) (osx5UPath a μ) (osx5A a 3+1)
      (2^osx5A a 0-1) := by
  by_cases hfd : osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3)
  · simp only [osx5UPath, if_pos hfd]
    refine osx5Rd_xfer ((H.cat.2 (osx5A a 3) le_rfl).2 _ hfd) (by omega) le_rfl (fun i hi => ?_)
      (fun z hz => Or.inl (Or.inl hz))
    obtain ⟨o1, o2⟩ := osx5U_out_ent H (osx5A a 3) le_rfl _ hfd i (by omega)
    exact (osx5UM_frame μ (osx5A a 0) 0 (osx5A a 1) (osx5A a 3) 0 0 (osx5A a 5) (osx5A a 4) H.nn
      H.d12 _ o1 o2).1
  · simp only [osx5UPath, if_neg hfd]
    intro i hi
    have := H.sp1
    have hz := osx5UM_new μ (osx5A a 0) (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)
      H.nn H.d12 i (by omega)
    refine ⟨by omega, Or.inl (Or.inr ?_), by rw [hz], by rw [hz]; positivity⟩
    simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega

theorem osx5U_pv_lt (H : osx5UH lim a μ r0) : osx5UPv a μ < 2^osx5A a 0 := by
  by_cases hfd : osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3)
  · simp only [osx5UPv, if_pos hfd]
    have := H.pv
    obtain ⟨-, -, h0, -⟩ := H.ws3 0 (by omega)
    simp only [add_zero] at h0
    have h2 : (0:ℤ) < 2^osx5A a 0 := by positivity
    have hc : ((2^osx5A a 0 : ℕ) : ℤ) = (2:ℤ)^osx5A a 0 := by push_cast; rfl
    omega
  · simp only [osx5UPv, if_neg hfd]; positivity

theorem osx5U_path_mono (H : osx5UH lim a μ r0) :
    (∀ e < osx5A a 3, osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)
        (osx5UPath a μ+(osx5A a 3-e)) ≤
      osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4) (osx5UPath a μ+(osx5A a 3-e-1))) ∧
    osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4) (osx5UPath a μ) ≤
      ((osx5UPv a μ : ℕ) : ℤ) := by
  by_cases hfd : osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3)
  · have hfr : ∀ k < osx5A a 3+2, osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)
        (osx5Ptr μ (osx5A a 2) (osx5A a 3)+osx5UIdx a μ*(osx5A a 3+2)+k) =
        μ (osx5Ptr μ (osx5A a 2) (osx5A a 3)+osx5UIdx a μ*(osx5A a 3+2)+k) := by
      intro k hk
      obtain ⟨o1, o2⟩ := osx5U_out_ent H (osx5A a 3) le_rfl _ hfd k hk
      exact (osx5UM_frame μ (osx5A a 0) 0 (osx5A a 1) (osx5A a 3) 0 0 (osx5A a 5) (osx5A a 4) H.nn
        H.d12 _ o1 o2).1
    simp only [osx5UPath, osx5UPv, if_pos hfd]
    refine ⟨fun e he => ?_, ?_⟩
    · rw [hfr _ (by omega), hfr _ (by omega)]
      exact H.mono _ hfd e he
    · have h0 := hfr 0 (by omega)
      simp only [add_zero] at h0
      rw [h0]
      have hsp : osx5Sub (osx5A a 0)
          (μ (osx5Ptr μ (osx5A a 2) (osx5A a 3)+osx5UIdx a μ*(osx5A a 3+2))).toNat (μ (osx5A a 1)).toNat :=
        osx5First_spec _ _ hfd
      obtain ⟨-, -, c0, c1⟩ := (H.cat.2 (osx5A a 3) le_rfl).2 _ hfd 0 (by omega)
      obtain ⟨-, -, w0, -⟩ := H.ws3 0 (by omega)
      simp only [add_zero] at c0 c1 w0
      have hpv := H.pv
      have h2 : (0:ℤ) < 2^osx5A a 0 := by positivity
      have hc : ((2^osx5A a 0 : ℕ) : ℤ) = (2:ℤ)^osx5A a 0 := by push_cast; rfl
      have hle := osx5Sub_le _ _ _ (by omega) (by omega) hsp
      omega
  · simp only [osx5UPath, osx5UPv, if_neg hfd]
    have := fun j (hj : j < osx5A a 3+2) => osx5UM_new μ (osx5A a 0) (osx5A a 1) (osx5A a 3) (osx5A a 5)
      (osx5A a 4) H.nn H.d12 j hj
    refine ⟨fun e he => ?_, ?_⟩
    · rw [this _ (by omega), this _ (by omega)]
    · have := this 0 (by omega)
      simp only [add_zero] at this
      rw [this]; simp

theorem osx5U_sha_hyp (H : osx5UH lim a μ r0) (d : ℕ) (hstd : Std lim)
    (hdep : d+3 ≤ lim.depth)
    (hw : ((2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word) :
    osx5ShaFn.hyp lim (d+1) [osx5A a 0, (μ (osx5A a 1+2)).toNat, osx5A a 3, osx5UPath a μ,
      osx5UPv a μ, osx5A a 5, osx5A a 1+osx5A a 3+5]
      (osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4))
      (osx5UR2 r0 (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)) := by
  obtain ⟨hs1, hs2⟩ := hstd
  have := H.sp1; have := H.sp2; have := H.nn
  have hd := H.d12; unfold osx5Disj at hd
  obtain ⟨hm1, hm2⟩ := osx5U_path_mono H
  simp only [osx5ShaFn, osx5A_c0, osx5A_cs]
  refine ⟨by omega, by rw [H.pw]; exact Int.toNat_natCast _, osx5U_pv_lt H, osx5U_path_rd H, by omega, by omega, by omega,
    fun j hj => (osx5U_path_disj H j hj).1, fun j hj => (osx5U_path_disj H j hj).2, by omega, hm1, hm2, ?_⟩
  have : (2^osx5A a 0*2+osx5A a 0+osx5A a 3+16 : ℕ) ≤ 2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 := by omega
  exact le_trans (by exact_mod_cast this) hw

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5UnitPre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `unit` leaf (the hypotheses of the `pre` call)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

section

variable {lim : Limits} {a : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}

/-- The memory after `sha`, for the unit. -/
abbrev osx5UM3a (a : List ℕ) (μ : ℕ → ℤ) : ℕ → ℤ :=
  osx5UM3 μ (osx5A a 0) (μ (osx5A a 1+2)).toNat (osx5A a 1) (osx5A a 3) (osx5UPath a μ)
    (osx5UPv a μ) (osx5A a 5) (osx5A a 4)

theorem osx5U_path3 (H : osx5UH lim a μ r0) (j : ℕ) (hj : j < osx5A a 3+1) :
    osx5UM3a a μ (osx5UPath a μ+j) = osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)
      (osx5UPath a μ+j) := by
  unfold osx5UM3a
  rw [osx5UM3_eq]
  exact osx5ShMem_other _ _ _ _ _ _ _ (fun j hj => (osx5U_path_disj H j hj).1)
    (fun j hj => (osx5U_path_disj H j hj).2) _ j (by omega)

theorem osx5U_ptr3 (H : osx5UH lim a μ r0) (t : ℕ) (ht : t ≤ osx5A a 3) :
    osx5Ptr (osx5UM3a a μ) (osx5A a 2) t = osx5Ptr μ (osx5A a 2) t ∧
    osx5Len (osx5UM3a a μ) (osx5A a 2) t = osx5Len μ (osx5A a 2) t := by
  have h0 := (osx5U_cat_same H (2*t) (by omega)).2 (μ (osx5A a 1+2)).toNat (osx5UPath a μ) (osx5UPv a μ)
  have h1 := (osx5U_cat_same H (2*t+1) (by omega)).2 (μ (osx5A a 1+2)).toNat (osx5UPath a μ) (osx5UPv a μ)
  simp only [osx5Ptr, osx5Len, osx5UM3a]
  rw [h0, add_assoc, h1]
  exact ⟨rfl, rfl⟩

theorem osx5U_pre_hyp (H : osx5UH lim a μ r0) (d : ℕ) (hstd : Std lim)
    (hdep : d+3 ≤ lim.depth)
    (hw : ((2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word) :
    osx5PreFn.hyp lim (d+1) [osx5A a 3, osx5A a 2, osx5UPath a μ, osx5UG a μ, osx5A a 6, osx5A a 0]
      (osx5UM3a a μ) (osx5UR2 r0 (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)) := by
  obtain ⟨hs1, hs2⟩ := hstd
  have := H.sp1; have := H.sp3; have := H.nn
  have hsub : r0 ⊆ osx5UR2 r0 (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4) :=
    fun z hz => Or.inl (Or.inl hz)
  simp only [osx5PreFn, osx5A_c0, osx5A_cs]
  refine ⟨by omega, ?_, ⟨?_, ?_⟩, ?_, by omega, ?_, ?_⟩
  · unfold osx5UG; split_ifs <;> omega
  · refine osx5Rd_xfer H.cat.1 le_rfl le_rfl (fun i hi => ?_) hsub
    exact ((osx5U_cat_same H i hi).2 _ _ _)
  · intro t ht
    obtain ⟨e1, e2⟩ := osx5U_ptr3 H t ht
    rw [e1, e2]
    refine ⟨(H.cat.2 t ht).1, fun i hi => ?_⟩
    refine osx5Rd_xfer ((H.cat.2 t ht).2 i hi) le_rfl le_rfl (fun k hk => ?_) hsub
    obtain ⟨o1, o2⟩ := osx5U_out_ent H t ht i hi k (by omega)
    exact (osx5UM_frame μ (osx5A a 0) _ (osx5A a 1) (osx5A a 3) (osx5UPath a μ) (osx5UPv a μ)
      (osx5A a 5) (osx5A a 4) H.nn H.d12 _ o1 o2).2
  · refine osx5Rd_xfer (osx5U_path_rd H) le_rfl le_rfl (fun i hi => ?_) le_rfl
    exact osx5U_path3 H i hi
  · intro t ht
    obtain ⟨e1, e2⟩ := osx5U_ptr3 H t ht
    obtain ⟨-, -, f3, -, -, f6⟩ := H.dt t ht
    refine ⟨?_, by rw [e1, e2]; exact f6, ?_⟩
    · exact f3
    · have hd := H.d13; unfold osx5Disj at hd ⊢
      by_cases hfd : osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3)
      · simp only [osx5UPath, if_pos hfd]
        have := (H.dt (osx5A a 3) le_rfl).2.2.2.2.2
        unfold osx5Disj at this
        have hm : (osx5UIdx a μ+1)*(osx5A a 3+2) ≤ osx5Len μ (osx5A a 2) (osx5A a 3)*(osx5A a 3+2) :=
          Nat.mul_le_mul_right _ hfd
        rw [Nat.succ_mul] at hm
        omega
      · simp only [osx5UPath, if_neg hfd]; omega
  · have : (2^osx5A a 0*2+osx5A a 0+osx5A a 3+16 : ℕ) ≤ 2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 := by omega
    exact le_trans (by exact_mod_cast this) hw

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5UnitSt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `unit` leaf (register stages)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

def osx5US1 : List Sm :=
  [.ld 7 (v 1), .ld 8 (v 1 +' k 2), .ld 9 (v 2 +' (v 3 *' k 2)),
   .ld 10 (v 2 +' (v 3 *' k 2) +' k 1)]
def osx5US2 : List Sm :=
  [.set 12 (k 0), .cset (.lt (v 11) (v 10)) 12 (k 1),
   .set 13 (v 1 +' k 3), .cset (.lt (v 11) (v 10)) 13 (v 9 +' (v 11 *' (v 3 +' k 2))),
   .set 14 (v 12 *' v 7)]

/-- Registers after the loads. -/
def osx5UR1 (a : List ℕ) (μ : ℕ → ℤ) (s : SlSt) : Prop :=
  s.ρ 0 = osx5A a 0 ∧ s.ρ 1 = osx5A a 1 ∧ s.ρ 2 = osx5A a 2 ∧ s.ρ 3 = osx5A a 3 ∧
  s.ρ 4 = osx5A a 4 ∧ s.ρ 5 = osx5A a 5 ∧ s.ρ 6 = osx5A a 6 ∧ s.ρ 7 = (μ (osx5A a 1)).toNat ∧
  s.ρ 8 = (μ (osx5A a 1+2)).toNat ∧ s.ρ 9 = (μ (osx5A a 2+osx5A a 3*2)).toNat ∧
  s.ρ 10 = (μ (osx5A a 2+osx5A a 3*2+1)).toNat
def osx5UR2' (a : List ℕ) (μ : ℕ → ℤ) (s : SlSt) : Prop :=
  osx5UR1 a μ s ∧ s.ρ 11 = osx5UIdx a μ
def osx5UR3 (a : List ℕ) (μ : ℕ → ℤ) (s : SlSt) : Prop :=
  osx5UR2' a μ s ∧ s.ρ 12 = osx5UG a μ ∧ s.ρ 13 = osx5UPath a μ ∧ s.ρ 14 = osx5UPv a μ

theorem osx5UPtr_eq (μ : ℕ → ℤ) (cat L : ℕ) : osx5Ptr μ cat L = (μ (cat+L*2)).toNat := by
  simp [osx5Ptr, Nat.mul_comm]
theorem osx5ULen_eq (μ : ℕ → ℤ) (cat L : ℕ) : osx5Len μ cat L = (μ (cat+L*2+1)).toNat := by
  simp [osx5Len, Nat.mul_comm, add_assoc]

section

variable {lim : Limits} {P : Program} {d B : ℕ} {c1 c2 c3 c4 b1 b2 b3 b4 : ℕ}
  {a : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem osx5U_stage1 (H : osx5UH lim a μ r0) (hB : B = lim.word.toNat) (hstd : Std lim)
    (s : SlSt) (h0 : s.ρ 0 = osx5A a 0) (h1 : s.ρ 1 = osx5A a 1) (h2 : s.ρ 2 = osx5A a 2)
    (h3 : s.ρ 3 = osx5A a 3) (h4 : s.ρ 4 = osx5A a 4) (h5 : s.ρ 5 = osx5A a 5)
    (h6 : s.ρ 6 = osx5A a 6) (hm : s.μ = μ) (hr : s.r = r0) :
    smOk (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B osx5US1 s ∧
      osx5UR1 a μ (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US1 s) ∧
      (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US1 s).μ = μ ∧
      (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US1 s).r = r0 := by
  obtain ⟨hs1, hs2⟩ := hstd
  have hsp := H.sp1
  obtain ⟨w0a, w0b, w0c, -⟩ := H.ws3 0 (by omega)
  obtain ⟨w2a, w2b, w2c, -⟩ := H.ws3 2 (by omega)
  obtain ⟨q1a, q1b, q1c, q1d⟩ := H.cat.1 (osx5A a 3*2) (by omega)
  obtain ⟨q2a, q2b, q2c, q2d⟩ := H.cat.1 (osx5A a 3*2+1) (by omega)
  simp only [← add_assoc] at q2a q2b q2c
  simp only [add_zero] at w0a w0b w0c
  have e1 : ((osx5A a 1+2 : ℕ) : ℤ) = ((osx5A a 1 : ℕ) : ℤ) + 2 := by push_cast; rfl
  subst hm hr
  simp [smOk, smRun, osx5US1, osx5UR1, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h1,
    h2, h3, h4, h5, h6]
  push_cast at w2b q1b q2b
  refine ⟨⟨by omega, w0b, w0c⟩, ⟨⟨by omega, by omega⟩, by omega, w2b, w2c⟩,
    ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, q1b, q1c⟩,
    ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega⟩, by omega, q2b, q2c⟩

theorem osx5U_call1 (H : osx5UH lim a μ r0) (hB : B = lim.word.toNat) (hstd : Std lim)
    (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
    (hF : osx5FindFn.Spec c1 P b1) (hdep : d+3 ≤ lim.depth)
    (hw : ((2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word)
    (s : SlSt) (hR : osx5UR1 a μ s) (hm : s.μ = μ) (hr : s.r = r0) :
    Sm.ok (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B
      (.call b1 [v 9, v 10, v 3 +' k 2, v 0, v 8, v 7] 11) s ∧
    osx5UR2' a μ (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b1 [v 9, v 10, v 3 +' k 2, v 0, v 8, v 7] 11) s) ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b1 [v 9, v 10, v 3 +' k 2, v 0, v 8, v 7] 11) s).μ = μ ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b1 [v 9, v 10, v 3 +' k 2, v 0, v 8, v 7] 11) s).r = r0 := by
  obtain ⟨hs1, hs2⟩ := hstd
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hR
  have hsp := H.sp1
  have hnn := H.nn
  rw [osx5U_step osx5FindFn b1 11 _ s (osx5UFn_1 b1 b2 b3 b4 hd)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine osx5U_ok osx5FindFn c1 b1 11 _ s (osx5UFn_1 b1 b2 b3 b4 hd) (osx5UCs_1 b1 b2 b3 b4 hd c1 c2 c3 c4)
      hF ⟨hs1, hs2⟩ (by omega) ?_ ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok, slEv, g3] <;> omega
    · simp only [osx5FindFn, List.map_cons, List.map_nil, slEv, g0, g3, g7, g8, g9, g10, hm, hr,
        osx5A_c0, osx5A_cs]
      obtain ⟨-, -, w0c, -⟩ := H.ws3 0 (by omega)
      simp only [add_zero] at w0c
      obtain ⟨-, -, -, q2d⟩ := H.cat.1 (osx5A a 3*2+1) (by omega)
      simp only [← add_assoc] at q2d
      have hpv := H.pv
      have hc : ((2^osx5A a 0 : ℕ) : ℤ) = (2:ℤ)^osx5A a 0 := by push_cast; rfl
      refine ⟨by omega, by rw [H.pw]; exact Int.toNat_natCast _, by omega, fun i hi => ?_,
        le_trans (by exact_mod_cast (by omega : 2^osx5A a 0*2+osx5A a 0+16 ≤
          2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16)) hw, by omega⟩
      have := (H.cat.2 (osx5A a 3) le_rfl).2 i (by rw [osx5ULen_eq]; exact hi)
      rw [osx5UPtr_eq] at this
      exact osx5Rd_xfer this (by omega) le_rfl (fun _ _ => rfl) (fun z hz => hz)
    · simp [osx5FindFn]
  · simp only [osx5UR2', osx5UR1, osx5FindFn, List.map_cons, List.map_nil, slEv, g0, g3, g7, g8, g9, g10,
      hm, osx5A_c0, osx5A_cs, Function.update_apply]
    simp [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, osx5UIdx, osx5UPtr_eq, osx5ULen_eq]
  · simp [hm, osx5FindFn]
  · simp [hr, osx5FindFn]

theorem osx5U_stage2 (H : osx5UH lim a μ r0) (hB : B = lim.word.toNat) (hstd : Std lim)
    (hw : ((2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word)
    (s : SlSt) (hR : osx5UR2' a μ s) :
    smOk (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B osx5US2 s ∧
      osx5UR3 a μ (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US2 s) ∧
      (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US2 s).μ = s.μ ∧
      (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US2 s).r = s.r := by
  obtain ⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩ := hR
  obtain ⟨hs1, hs2⟩ := hstd
  have hsp := H.sp1
  have hlen := osx5ULen_eq μ (osx5A a 2) (osx5A a 3)
  have hptr := osx5UPtr_eq μ (osx5A a 2) (osx5A a 3)
  have hbd : 2^osx5A a 0 ≤ B := by
    have hBz : ((B : ℕ) : ℤ) = lim.word := by rw [hB]; exact Int.toNat_of_nonneg (by omega)
    have : ((2^osx5A a 0 : ℕ) : ℤ) ≤ (B : ℤ) := by
      rw [hBz]; refine le_trans (by exact_mod_cast (by omega : 2^osx5A a 0 ≤ 2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16)) hw
    exact_mod_cast this
  have hpvl := osx5U_pv_lt H
  by_cases hfd : osx5UIdx a μ < osx5Len μ (osx5A a 2) (osx5A a 3)
  · obtain ⟨-, -, -, -⟩ := (H.cat.2 (osx5A a 3) le_rfl).2 _ hfd 0 (by omega)
    obtain ⟨c0, -⟩ := (H.cat.2 (osx5A a 3) le_rfl).2 _ hfd 0 (by omega)
    have hm : (osx5UIdx a μ)*(osx5A a 3+2) ≤ osx5Ptr μ (osx5A a 2) (osx5A a 3)+osx5UIdx a μ*(osx5A a 3+2) :=
      Nat.le_add_left _ _
    simp only [osx5UPv, if_pos hfd] at hpvl
    have hfd' := hfd
    rw [hlen] at hfd'
    simp [smOk, smRun, osx5US2, osx5UR3, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply,
      g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, hlen, hptr, hfd, hfd', osx5UG, osx5UPath, osx5UPv, osx5UR2', osx5UR1]
    simp only [add_zero] at c0
    rw [hptr] at c0
    have hc : ((2^osx5A a 0 : ℕ) : ℤ) = (2:ℤ)^osx5A a 0 := by push_cast; rfl
    have hpv := H.pv
    have hbz : ((2^osx5A a 0 : ℕ) : ℤ) ≤ (B : ℤ) := by exact_mod_cast hbd
    refine ⟨by omega, ⟨by omega, by omega⟩, ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩
  · have hfd' := hfd
    rw [hlen] at hfd'
    simp [smOk, smRun, osx5US2, osx5UR3, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply,
      g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, hlen, hptr, hfd, hfd', osx5UG, osx5UPath, osx5UPv, osx5UR2', osx5UR1]
    exact ⟨by omega, by omega⟩

theorem osx5U_fill1 (H : osx5UH lim a μ r0) (hB : B = lim.word.toNat) (hstd : Std lim)
    (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
    (hF : osx5FillFn.Spec c2 P b2) (hdep : d+3 ≤ lim.depth)
    (s : SlSt) (hR : osx5UR3 a μ s) :
    Sm.ok (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B
      (.call b2 [v 1 +' k 3, v 3 +' k 2, k 1] 15) s ∧
    osx5UR3 a μ (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b2 [v 1 +' k 3, v 3 +' k 2, k 1] 15) s) ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b2 [v 1 +' k 3, v 3 +' k 2, k 1] 15) s).μ = osx5FillFn.M [osx5A a 1+3, osx5A a 3+2, 1] s.μ ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b2 [v 1 +' k 3, v 3 +' k 2, k 1] 15) s).r = s.r ∪ m3cells (osx5A a 1+3) (osx5A a 3+2) := by
  obtain ⟨hs1, hs2⟩ := hstd
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩, g12, g13, g14⟩ := hR
  have hsp := H.sp1
  have hB1 : 1 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  rw [osx5U_step osx5FillFn b2 15 _ s (osx5UFn_2 b1 b2 b3 b4 hd)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine osx5U_ok osx5FillFn c2 b2 15 _ s (osx5UFn_2 b1 b2 b3 b4 hd) (osx5UCs_2 b1 b2 b3 b4 hd c1 c2 c3 c4)
      hF ⟨hs1, hs2⟩ (by omega) ?_ ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl <;> simp [slRok, slEv, g1, g3] <;> omega
    · simp only [osx5FillFn, List.map_cons, List.map_nil, slEv, g1, g3, osx5A_c0, osx5A_cs]
      refine ⟨by omega, by omega⟩
    · simp [osx5FillFn]
  · simp only [osx5UR3, osx5UR2', osx5UR1, Function.update_apply]
    simp [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14]
  · simp [slEv, g1, g3, osx5A_c0, osx5A_cs]
  · simp [slEv, g1, g3, osx5FillFn, osx5A]

theorem osx5U_fill2 (H : osx5UH lim a μ r0) (hB : B = lim.word.toNat) (hstd : Std lim)
    (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
    (hF : osx5FillFn.Spec c2 P b2) (hdep : d+3 ≤ lim.depth)
    (s : SlSt) (hR : osx5UR3 a μ s) :
    Sm.ok (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B
      (.call b2 [v 5, v 4, k 0] 15) s ∧
    osx5UR3 a μ (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b2 [v 5, v 4, k 0] 15) s) ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b2 [v 5, v 4, k 0] 15) s).μ = osx5FillFn.M [osx5A a 5, osx5A a 4, 0] s.μ ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b2 [v 5, v 4, k 0] 15) s).r = s.r ∪ m3cells (osx5A a 5) (osx5A a 4) := by
  obtain ⟨hs1, hs2⟩ := hstd
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩, g12, g13, g14⟩ := hR
  have hsp := H.sp2
  have hB1 : 1 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  rw [osx5U_step osx5FillFn b2 15 _ s (osx5UFn_2 b1 b2 b3 b4 hd)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine osx5U_ok osx5FillFn c2 b2 15 _ s (osx5UFn_2 b1 b2 b3 b4 hd) (osx5UCs_2 b1 b2 b3 b4 hd c1 c2 c3 c4)
      hF ⟨hs1, hs2⟩ (by omega) ?_ ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl <;> simp [slRok, slEv, g1, g3] <;> omega
    · simp only [osx5FillFn, List.map_cons, List.map_nil, slEv, g4, g5, osx5A_c0, osx5A_cs]
      refine ⟨by omega, by omega⟩
    · simp [osx5FillFn]
  · simp only [osx5UR3, osx5UR2', osx5UR1, Function.update_apply]
    simp [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14]
  · simp [slEv, g4, g5, osx5A_c0, osx5A_cs]
  · simp [slEv, g4, g5, osx5FillFn, osx5A]

theorem osx5U_sha (H : osx5UH lim a μ r0) (hB : B = lim.word.toNat) (hstd : Std lim)
    (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
    (hF : osx5ShaFn.Spec c3 P b3) (hdep : d+3 ≤ lim.depth)
    (hw : ((2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word)
    (s : SlSt) (hR : osx5UR3 a μ s)
    (hm : s.μ = osx5UM2 μ (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4))
    (hr : s.r = osx5UR2 r0 (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)) :
    Sm.ok (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B
      (.call b3 [v 0, v 8, v 3, v 13, v 14, v 5, v 1 +' v 3 +' k 5] 15) s ∧
    osx5UR3 a μ (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b3 [v 0, v 8, v 3, v 13, v 14, v 5, v 1 +' v 3 +' k 5] 15) s) ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b3 [v 0, v 8, v 3, v 13, v 14, v 5, v 1 +' v 3 +' k 5] 15) s).μ = osx5UM3a a μ ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b3 [v 0, v 8, v 3, v 13, v 14, v 5, v 1 +' v 3 +' k 5] 15) s).r = s.r := by
  obtain ⟨hs1, hs2⟩ := hstd
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩, g12, g13, g14⟩ := hR
  have hsp := H.sp1
  have hB1 : 1 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  rw [osx5U_step osx5ShaFn b3 15 _ s (osx5UFn_3 b1 b2 b3 b4 hd)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine osx5U_ok osx5ShaFn c3 b3 15 _ s (osx5UFn_3 b1 b2 b3 b4 hd) (osx5UCs_3 b1 b2 b3 b4 hd c1 c2 c3 c4)
      hF ⟨hs1, hs2⟩ (by omega) ?_ ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok, slEv, g1, g3] <;> omega
    · simp only [List.map_cons, List.map_nil, slEv, g0, g1, g3, g5, g8, g13, g14, hm, hr]
      exact osx5U_sha_hyp H d ⟨hs1, hs2⟩ hdep hw
    · simp [osx5ShaFn]
  · simp only [osx5UR3, osx5UR2', osx5UR1, Function.update_apply]
    simp [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14]
  · simp [slEv, g0, g1, g3, g5, g8, g13, g14, osx5ShaFn, osx5A, hm, osx5UM3a, osx5UM3]
  · simp [osx5ShaFn]

theorem osx5U_pre (H : osx5UH lim a μ r0) (hB : B = lim.word.toNat) (hstd : Std lim)
    (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
    (hF : osx5PreFn.Spec c4 P b4) (hdep : d+3 ≤ lim.depth)
    (hw : ((2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word)
    (s : SlSt) (hR : osx5UR3 a μ s) (hm : s.μ = osx5UM3a a μ)
    (hr : s.r = osx5UR2 r0 (osx5A a 1) (osx5A a 3) (osx5A a 5) (osx5A a 4)) :
    Sm.ok (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B
      (.call b4 [v 3, v 2, v 13, v 12, v 6, v 0] 15) s ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b4 [v 3, v 2, v 13, v 12, v 6, v 0] 15) s).μ = osx5UnitFn.M a μ ∧
    (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
      (.call b4 [v 3, v 2, v 13, v 12, v 6, v 0] 15) s).r = s.r ∪ m3cells (osx5A a 6) (osx5A a 3+1) := by
  obtain ⟨hs1, hs2⟩ := hstd
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩, g12, g13, g14⟩ := hR
  have hB1 : 1 ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  rw [osx5U_step osx5PreFn b4 15 _ s (osx5UFn_4 b1 b2 b3 b4 hd)]
  refine ⟨?_, ?_, ?_⟩
  · refine osx5U_ok osx5PreFn c4 b4 15 _ s (osx5UFn_4 b1 b2 b3 b4 hd) (osx5UCs_4 b1 b2 b3 b4 hd c1 c2 c3 c4)
      hF ⟨hs1, hs2⟩ (by omega) ?_ ?_ ?_
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok]
    · simp only [List.map_cons, List.map_nil, slEv, g0, g2, g3, g6, g12, g13, hm, hr]
      exact osx5U_pre_hyp H d ⟨hs1, hs2⟩ hdep hw
    · simp [osx5PreFn]
  · simp only [List.map_cons, List.map_nil, slEv, g0, g2, g3, g6, g12, g13, hm]
    rw [osx5UnitMem_eq]
  · simp [osx5PreFn, hr, slEv, g3, g6, osx5A]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5UnitCost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `unit` leaf (costs of the calls)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

section

variable {c1 c2 c3 c4 b1 b2 b3 b4 : ℕ}
  (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
  {a : List ℕ} {μ : ℕ → ℤ} (s : SlSt)
include hd

theorem osx5U_cost1 (hR : osx5UR1 a μ s) : Sm.cost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
    (.call b1 [v 9, v 10, v 3 +' k 2, v 0, v 8, v 7] 11) s ≤
      10+c1*(((μ (osx5A a 2+osx5A a 3*2+1)).toNat+1)*(osx5A a 0+2)) := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hR
  rw [osx5U_cost osx5FindFn c1 b1 11 _ s (osx5UFn_1 b1 b2 b3 b4 hd) (osx5UCs_1 b1 b2 b3 b4 hd c1 c2 c3 c4)]
  simp [osx5FindFn, slEv, Expr.cost, g0, g3, g8, g10, osx5A_c0, osx5A_cs, osx5A]

theorem osx5U_cost2a (hR : osx5UR3 a μ s) : Sm.cost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
    (.call b2 [v 1 +' k 3, v 3 +' k 2, k 1] 15) s ≤ 10+c2*(osx5A a 3+2+1) := by
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩, g12, g13, g14⟩ := hR
  rw [osx5U_cost osx5FillFn c2 b2 15 _ s (osx5UFn_2 b1 b2 b3 b4 hd) (osx5UCs_2 b1 b2 b3 b4 hd c1 c2 c3 c4)]
  simp [osx5FillFn, slEv, Expr.cost, g1, g3, osx5A]

theorem osx5U_cost2b (hR : osx5UR3 a μ s) : Sm.cost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
    (.call b2 [v 5, v 4, k 0] 15) s ≤ 10+c2*(osx5A a 4+1) := by
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩, g12, g13, g14⟩ := hR
  rw [osx5U_cost osx5FillFn c2 b2 15 _ s (osx5UFn_2 b1 b2 b3 b4 hd) (osx5UCs_2 b1 b2 b3 b4 hd c1 c2 c3 c4)]
  simp [osx5FillFn, slEv, Expr.cost, g4, g5, osx5A]

theorem osx5U_cost3 (hR : osx5UR3 a μ s) : Sm.cost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
    (.call b3 [v 0, v 8, v 3, v 13, v 14, v 5, v 1 +' v 3 +' k 5] 15) s ≤
      20+c3*((osx5A a 3+1)*(osx5A a 0+3)+1) := by
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩, g12, g13, g14⟩ := hR
  rw [osx5U_cost osx5ShaFn c3 b3 15 _ s (osx5UFn_3 b1 b2 b3 b4 hd) (osx5UCs_3 b1 b2 b3 b4 hd c1 c2 c3 c4)]
  simp [osx5ShaFn, slEv, Expr.cost, g0, g3, osx5A]

theorem osx5U_cost4 (hR : osx5UR3 a μ s) : Sm.cost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4)
    (.call b4 [v 3, v 2, v 13, v 12, v 6, v 0] 15) s ≤
      10+c4*((osx5A a 3+1)*(((osx5A a 0+2)^osx5A a 3*2^osx5A a 0+1)*(osx5A a 3+4)+4)) := by
  obtain ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, g11⟩, g12, g13, g14⟩ := hR
  rw [osx5U_cost osx5PreFn c4 b4 15 _ s (osx5UFn_4 b1 b2 b3 b4 hd) (osx5UCs_4 b1 b2 b3 b4 hd c1 c2 c3 c4)]
  simp [osx5PreFn, slEv, Expr.cost, g0, g3, osx5A]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5UnitRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `unit` leaf (the run of the block)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

section

variable {lim : Limits} {P : Program} {d B : ℕ} {c1 c2 c3 c4 b1 b2 b3 b4 : ℕ}
  {a : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}

theorem osx5_unit_run (H : osx5UH lim a μ r0) (hB : B = lim.word.toNat) (hstd : Std lim)
    (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
    (h1 : osx5FindFn.Spec c1 P b1) (h2 : osx5FillFn.Spec c2 P b2) (h3 : osx5ShaFn.Spec c3 P b3)
    (h4 : osx5PreFn.Spec c4 P b4) (hdep : d+3 ≤ lim.depth)
    (hw : ((2^osx5A a 0*2+osx5A a 0+osx5A a 4+osx5A a 3+16 : ℕ) : ℤ) ≤ lim.word) :
    smOk (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) lim P d B (osx5UPre b1 b2 b3 b4) (m3init a μ r0) ∧
    smCost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) (osx5UPre b1 b2 b3 b4) (m3init a μ r0) ≤
      (30+(10+c1*(((μ (osx5A a 2+osx5A a 3*2+1)).toNat+1)*(osx5A a 0+2)))+40
        +(10+c2*(osx5A a 3+2+1))+(10+c2*(osx5A a 4+1))+(20+c3*((osx5A a 3+1)*(osx5A a 0+3)+1))
        +(10+c4*((osx5A a 3+1)*(((osx5A a 0+2)^osx5A a 3*2^osx5A a 0+1)*(osx5A a 3+4)+4)))) ∧
    (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) (osx5UPre b1 b2 b3 b4) (m3init a μ r0)).μ =
      osx5UnitFn.M a μ ∧
    (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) (osx5UPre b1 b2 b3 b4) (m3init a μ r0)).r =
      ((r0 ∪ m3cells (osx5A a 1+3) (osx5A a 3+2)) ∪ m3cells (osx5A a 5) (osx5A a 4)) ∪
        m3cells (osx5A a 6) (osx5A a 3+1) := by
  have hP : osx5UPre b1 b2 b3 b4 = osx5US1 ++ (Sm.call b1 [v 9, v 10, v 3 +' k 2, v 0, v 8, v 7] 11 ::
      (osx5US2 ++ (Sm.call b2 [v 1 +' k 3, v 3 +' k 2, k 1] 15 :: Sm.call b2 [v 5, v 4, k 0] 15 ::
        Sm.call b3 [v 0, v 8, v 3, v 13, v 14, v 5, v 1 +' v 3 +' k 5] 15 ::
        [Sm.call b4 [v 3, v 2, v 13, v 12, v 6, v 0] 15]))) := rfl
  rw [hP]
  obtain ⟨ok1, R1, m1, r1⟩ := osx5U_stage1 (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (b1 := b1)
    (b2 := b2) (b3 := b3) (b4 := b4) (P := P) (d := d) H hB hstd (m3init a μ r0) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl
  obtain ⟨okc1, R2, m2, r2⟩ := osx5U_call1 (c2 := c2) (c3 := c3) (c4 := c4) (P := P) (d := d) H hB hstd hd h1 hdep hw _ R1 m1 r1
  obtain ⟨ok2, R3, m3, r3⟩ := osx5U_stage2 (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (b1 := b1)
    (b2 := b2) (b3 := b3) (b4 := b4) (P := P) (d := d) H hB hstd hw _ R2
  obtain ⟨okf1, R4, m4, r4⟩ := osx5U_fill1 (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (P := P) (d := d) (B := B) H hB hstd hd h2 hdep _ R3
  obtain ⟨okf2, R5, m5, r5⟩ := osx5U_fill2 (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (P := P) (d := d) (B := B) H hB hstd hd h2 hdep _ R4
  obtain ⟨oksh, R6, m6, r6⟩ := osx5U_sha (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (P := P) (d := d) (B := B) H hB hstd hd h3 hdep hw _ R5 (by rw [m5, m4, m3, m2]; rfl) (by rw [r5, r4, r3, r2]; rfl)
  obtain ⟨okpre, m7, r7⟩ := osx5U_pre (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) (P := P) (d := d) (B := B) H hB hstd hd h4 hdep hw _ R6 m6 (by rw [r6, r5, r4, r3, r2]; rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [osx5_smOk_append]
    refine ⟨ok1, okc1, ?_⟩
    rw [osx5_smOk_append]
    exact ⟨ok2, okf1, okf2, oksh, okpre, trivial⟩
  · rw [osx5_smCost_append]
    simp only [smCost]
    rw [osx5_smCost_append]
    simp only [smCost]
    have e1 : smCost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US1 (m3init a μ r0) ≤ 30 := by
      simp [smCost, Sm.cost, Expr.cost, osx5US1]
    have e2 : ∀ s : SlSt, smCost (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US2 s ≤ 40 := by
      intro s; simp [smCost, Sm.cost, Expr.cost, Cn.cost, osx5US2]
    have k1 := osx5U_cost1 (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) hd _ R1
    have k2 := osx5U_cost2a (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) hd _ R3
    have k3 := osx5U_cost2b (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) hd _ R4
    have k4 := osx5U_cost3 (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) hd _ R5
    have k5 := osx5U_cost4 (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4) hd _ R6
    have e3 := e2 (Sm.step (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) (Sm.call b1 [v 9, v 10, Expr.op Op.add (v 3) (k 2), v 0, v 8, v 7] 11) (smRun (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) osx5US1 (m3init a μ r0)))
    omega
  · rw [smRun_append]; simp only [smRun]; rw [smRun_append]; simp only [smRun]
    exact m7
  · rw [smRun_append]; simp only [smRun]; rw [smRun_append]; simp only [smRun]
    rw [r7, r6, r5, r4, r3, r2]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5UnitDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: the `unit` leaf (spec)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5U_w1 (L n A len : ℕ) (hA : 1 ≤ A) (hl : len ≤ A) :
    (len+1)*(n+2) ≤ (L+3)^3*((n+2)^2*A) := by
  have hq : 2 ≤ n+2 := by omega
  have h1 : (len+1)*(n+2) ≤ 2*(A*(n+2)) := by nlinarith
  have h2 : 2*(A*(n+2)) ≤ (n+2)*(A*(n+2)) := Nat.mul_le_mul_right _ hq
  have h3 : (n+2)*(A*(n+2)) = (n+2)^2*A := by ring
  have h4 : (n+2)^2*A ≤ (L+3)^3*((n+2)^2*A) := Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem osx5U_w2 (L n A : ℕ) (hA : 1 ≤ A) : (L+1)*(n+3)+1 ≤ (L+3)^3*((n+2)^2*A) := by
  have hq : n+3 ≤ (n+2)^2 := by nlinarith
  have h1 : (L+1)*(n+3)+1 ≤ (L+3)*(n+3) := by nlinarith
  have h2 : (L+3)*(n+3) ≤ (L+3)*(n+2)^2 := Nat.mul_le_mul_left _ hq
  have h3 : (L+3)*(n+2)^2 ≤ (L+3)*(n+2)^2*((L+3)^2*A) := Nat.le_mul_of_pos_right _ (by positivity)
  have h4 : (L+3)*(n+2)^2*((L+3)^2*A) = (L+3)^3*((n+2)^2*A) := by ring
  omega

theorem osx5U_w3 (L n A : ℕ) (hA : 1 ≤ A) :
    (L+1)*((A+1)*(L+4)+4) ≤ (L+3)^3*((n+2)^2*A) := by
  have h1 : (A+1)*(L+4)+4 ≤ A*(2*(L+4)+4) := by nlinarith
  have h2 : (L+1)*((A+1)*(L+4)+4) ≤ (L+1)*(A*(2*(L+4)+4)) := Nat.mul_le_mul_left _ h1
  have h3 : (L+1)*(A*(2*(L+4)+4)) = A*((L+1)*(2*L+12)) := by ring
  have h4 : (L+1)*(2*L+12) ≤ (L+3)^3 := by
    have e : (L+3)^3 = L*L*L + 9*(L*L) + 27*L + 27 := by ring
    rw [e]; nlinarith [Nat.zero_le (L*L*L), Nat.zero_le (L*L)]
  have h5 : A*((L+1)*(2*L+12)) ≤ A*(L+3)^3 := Nat.mul_le_mul_left _ h4
  have h6 : A*(L+3)^3 ≤ (L+3)^3*((n+2)^2*A) := by
    have : 1 ≤ (n+2)^2 := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.zero_le ((L+3)^3*A)]
  omega

theorem osx5U_arith (c1 c2 c3 c4 n L nmax len : ℕ) (hl : len ≤ (n+2)^L*2^n) :
    30+(10+c1*((len+1)*(n+2)))+40+(10+c2*(L+2+1))+(10+c2*(nmax+1))+(20+c3*((L+1)*(n+3)+1))
      +(10+c4*((L+1)*(((n+2)^L*2^n+1)*(L+4)+4))) + 36 ≤
    (c1+2*c2+c3+c4+300)*(h2Q3OSReqW n L+nmax+L+2) := by
  have hA0 : 0 < (n+2)^L*2^n := by positivity
  have hA : 1 ≤ (n+2)^L*2^n := hA0
  have hW : h2Q3OSReqW n L = (L+3)^3*((n+2)^2*((n+2)^L*2^n)) := by
    unfold h2Q3OSReqW; ring
  have hWp : 1 ≤ h2Q3OSReqW n L := by
    have : 0 < (L+3)^3*((n+2)^2*((n+2)^L*2^n)) := by positivity
    omega
  have x1 := osx5U_w1 L n _ len hA hl
  have x2 := osx5U_w2 L n _ hA
  have x3 := osx5U_w3 L n _ hA
  rw [← hW] at x1 x2 x3
  have k1 := Nat.mul_le_mul_left c1 (x1.trans (by omega : h2Q3OSReqW n L ≤ h2Q3OSReqW n L+nmax+L+2))
  have k2 := Nat.mul_le_mul_left c2 (by omega : L+2+1 ≤ h2Q3OSReqW n L+nmax+L+2)
  have k3 := Nat.mul_le_mul_left c2 (by omega : nmax+1 ≤ h2Q3OSReqW n L+nmax+L+2)
  have k4 := Nat.mul_le_mul_left c3 (x2.trans (by omega : h2Q3OSReqW n L ≤ h2Q3OSReqW n L+nmax+L+2))
  have k5 := Nat.mul_le_mul_left c4 (x3.trans (by omega : h2Q3OSReqW n L ≤ h2Q3OSReqW n L+nmax+L+2))
  have e : (c1+2*c2+c3+c4+300)*(h2Q3OSReqW n L+nmax+L+2) = c1*(h2Q3OSReqW n L+nmax+L+2)
      + c2*(h2Q3OSReqW n L+nmax+L+2) + c2*(h2Q3OSReqW n L+nmax+L+2) + c3*(h2Q3OSReqW n L+nmax+L+2)
      + c4*(h2Q3OSReqW n L+nmax+L+2) + 300*(h2Q3OSReqW n L+nmax+L+2) := by ring
  rw [e]
  omega

theorem osx5CatOk_mono {lim : Limits} {μ : ℕ → ℤ} {r r0 : Set ℤ} {L cat n : ℕ} (hr : r ⊆ r0)
    (h : osx5CatOk lim μ r L cat n) : osx5CatOk lim μ r0 L cat n :=
  ⟨osx5Rd_mono hr h.1, fun t ht => ⟨(h.2 t ht).1, fun i hi => osx5Rd_mono hr ((h.2 t ht).2 i hi)⟩⟩

section

variable {P : Program}

theorem osx5_unit_spec (c1 c2 c3 c4 b1 b2 b3 b4 : ℕ)
    (hd : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4)
    (h1 : osx5FindFn.Spec c1 P b1) (h2 : osx5FillFn.Spec c2 P b2) (h3 : osx5ShaFn.Spec c3 P b3)
    (h4 : osx5PreFn.Spec c4 P b4) {p : ℕ} (hp : P[p]? = some (osx5UnitS b1 b2 b3 b4)) :
    osx5UnitFn.Spec (c1+2*c2+c3+c4+300) P p := by
  intro lim d a μ r r0 hstd hyp hr
  obtain ⟨hdep, hnn, hws, hpw, hpv, hsp1, hsp2, hsp3, hcat, hcm, hd12, hd13, hd23, hdt, hw⟩ := hyp
  have hstd0 := hstd
  obtain ⟨hs1, hs2⟩ := hstd
  set B := lim.word.toNat with hBdef
  have hBw : ((B : ℕ) : ℤ) ≤ lim.word := by omega
  have H : osx5UH lim a μ r0 := ⟨hnn, osx5Rd_mono hr hws, hpw, hpv, hsp1, hsp2, hsp3,
    osx5CatOk_mono hr hcat, hcm, hd12, hd13, hd23, hdt⟩
  obtain ⟨okp, cst, hmem, hrr⟩ := osx5_unit_run (P := P) (d := d) (B := B) (c1 := c1) (c2 := c2)
    (c3 := c3) (c4 := c4) H hBdef hstd0 hd h1 h2 h3 h4 hdep hw
  have hmain := m3proc3_imeets (d := d) (osx5UEnv c1 c2 c3 c4 b1 b2 b3 b4) hBw
    (osx5UPre b1 b2 b3 b4) osx5UPost [] 16 (k 0) 0 a μ r0 hp okp (by simp) ?_ ?_ ?_ (by simp; omega)
  rotate_left
  · intro j hj
    have : j = 0 := by omega
    subst this
    simp [smIter, slRok, slEv]
  · intro j hj; exact absurd hj (by omega)
  · simp [smOk, smIter, osx5UPost, Sm.ok, slRok]
  refine hmain.mono ?_ ?_
  · have hlen : osx5Len μ (osx5A a 2) (osx5A a 3) ≤ (osx5A a 0+2)^osx5A a 3*2^osx5A a 0 :=
      H.cat.2 (osx5A a 3) le_rfl |>.1
    rw [osx5ULen_eq] at hlen
    have := osx5U_arith c1 c2 c3 c4 (osx5A a 0) (osx5A a 3) (osx5A a 4) _ hlen
    unfold m3cost
    simp only [smIter, Finset.range_zero, Finset.sum_empty, osx5UnitFn, Expr.cost]
    simp only [smCost, Sm.cost, Expr.cost, osx5UPost]
    omega
  · rintro ret μ' r' ⟨e1, e2, e3⟩
    simp only [m3fin, osx5UPost, smIter, smRun, Sm.step, slEv, Function.update_apply] at e1 e2 e3
    refine ⟨?_, ?_, ?_⟩
    · simp only [osx5UnitFn]; rw [e1]; simp
    · simp only [osx5UnitFn] at e2 ⊢; rw [e2]; exact hmem
    · simp only [osx5UnitFn]
      refine fun z hz => e3 ?_
      rw [hrr]
      rcases hz with ((hz | hz) | hz) | hz
      · exact Or.inl (Or.inl (Or.inl (hr hz)))
      all_goals simp_all

theorem osx5_unit_done (c1 c2 c3 c4 : ℕ) : ∃ (s : ℕ → ℕ → ℕ → ℕ → Stmt) (c : ℕ),
    ∀ P p b1 b2 b3 b4, P[p]? = some (s b1 b2 b3 b4) →
      (b1 ≠ b2 ∧ b1 ≠ b3 ∧ b1 ≠ b4 ∧ b2 ≠ b3 ∧ b2 ≠ b4 ∧ b3 ≠ b4) → osx5FindFn.Spec c1 P b1 →
      osx5FillFn.Spec c2 P b2 → osx5ShaFn.Spec c3 P b3 → osx5PreFn.Spec c4 P b4 →
      osx5UnitFn.Spec c P p :=
  ⟨osx5UnitS, c1+2*c2+c3+c4+300, fun P p b1 b2 b3 b4 hp hd h1 h2 h3 h4 =>
    osx5_unit_spec c1 c2 c3 c4 b1 b2 b3 b4 hd h1 h2 h3 h4 hp⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqRow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the row pass computes the unit size and the private mask
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

/-- The private mask of the sites `l` (`j`-th site private iff its letter is `0`). -/
def osx5rPM (μ : ℕ → ℤ) (qw : ℕ) (l : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range l.length, if μ (qw+l.getD j 0) = 0 then 2^j else 0

theorem osx5r_row_eq (μ : ℕ → ℤ) (row qw f : ℕ) : ∀ m,
    osx5Row μ row qw f m = ((h2MUnitSites m (fun i => μ (row+i)) f).length,
      osx5rPM μ qw (h2MUnitSites m (fun i => μ (row+i)) f))
  | 0 => by simp [osx5Row, h2MUnitSites, osx5rPM]
  | m+1 => by
    have ih := osx5r_row_eq μ row qw f m
    have hs : h2MUnitSites (m+1) (fun i => μ (row+i)) f =
        h2MUnitSites m (fun i => μ (row+i)) f ++ (if μ (row+m) = (f : ℤ) then [m] else []) := by
      unfold h2MUnitSites
      rw [List.range_succ, List.filter_append]
      by_cases h : μ (row+m) = (f : ℤ) <;> simp [h]
    simp only [osx5Row, ih]
    rw [hs]
    by_cases h : μ (row+m) = (f : ℤ)
    · simp only [h, ite_true, List.append_nil]
      simp only [osx5rPM, List.length_append, List.length_singleton]
      refine Prod.ext rfl ?_
      show _ + _ = _
      rw [Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [List.getD_append _ _ _ _ hj]
      · rw [List.getD_append_right _ _ _ _ (le_refl _)]
        simp
    · simp [h]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX5ReqDec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the shell decoding `osx5ShMem` marks every shell
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5r_decmem_hit (μ : ℕ → ℤ) (n m dv dst dummy j : ℕ) (hj : j < n) (hb : osx5Bit m j) :
    osx5DecMem μ n m dv dst dummy (dst+j) = (dv : ℤ) := by
  unfold osx5DecMem
  rw [if_pos ⟨j, hj, rfl, hb⟩]

theorem osx5r_decmem_miss (μ : ℕ → ℤ) (n m dv dst dummy j : ℕ) (hj : j < n) (hb : ¬ osx5Bit m j)
    (hd : dummy ≠ dst+j) : osx5DecMem μ n m dv dst dummy (dst+j) = μ (dst+j) := by
  unfold osx5DecMem
  rw [if_neg, if_neg]
  · rintro ⟨h, -⟩; exact hd h.symm
  · rintro ⟨j', hj', h, hb'⟩
    have : j' = j := by omega
    subst this; exact hb hb'

theorem osx5r_decmem_out (μ : ℕ → ℤ) (n m dv dst dummy y : ℕ) (h1 : ∀ j < n, y ≠ dst+j)
    (h2 : y ≠ dummy) : osx5DecMem μ n m dv dst dummy y = μ y := by
  unfold osx5DecMem
  rw [if_neg, if_neg]
  · rintro ⟨h, -⟩; exact h2 h
  · rintro ⟨j', hj', h, -⟩; exact h1 j' hj' h

/-- Cell `dst+j` after `e` decodings: the first level whose mask has bit `j`, if any. -/
theorem osx5r_shmem_val (μ0 : ℕ → ℤ) (n L path priv dst dummy j E : ℕ) (hj : j < n)
    (hd : dummy ≠ dst+j)
    (hdis : ∀ d d', d < E → d' < E → osx5Bit (osx5ShMask μ0 L path priv d) j →
      osx5Bit (osx5ShMask μ0 L path priv d') j → d = d') :
    ∀ e, e ≤ E → (∀ d < e, osx5Bit (osx5ShMask μ0 L path priv d) j →
        osx5ShMem μ0 n L path priv dst dummy e (dst+j) = (d : ℤ)) ∧
      ((∀ d < e, ¬ osx5Bit (osx5ShMask μ0 L path priv d) j) →
        osx5ShMem μ0 n L path priv dst dummy e (dst+j) = μ0 (dst+j))
  | 0, _ => ⟨fun d hd' => absurd hd' (by omega), fun _ => rfl⟩
  | e+1, hE => by
    have ih := osx5r_shmem_val μ0 n L path priv dst dummy j E hj hd hdis e (by omega)
    by_cases hb : osx5Bit (osx5ShMask μ0 L path priv e) j
    · refine ⟨fun d hde hbd => ?_, fun h => absurd hb (h e (by omega))⟩
      have : d = e := hdis d e (by omega) (by omega) hbd hb
      subst this
      show osx5DecMem _ _ _ _ _ _ _ = _
      exact osx5r_decmem_hit _ _ _ _ _ _ _ hj hb
    · have hst : osx5ShMem μ0 n L path priv dst dummy (e+1) (dst+j) =
          osx5ShMem μ0 n L path priv dst dummy e (dst+j) :=
        osx5r_decmem_miss _ _ _ _ _ _ _ hj hb hd
      refine ⟨fun d hde hbd => ?_, fun h => ?_⟩
      · rw [hst]
        have : d < e := by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hde with h | h
          · exact h
          · subst h; exact absurd hbd hb
        exact ih.1 d this hbd
      · rw [hst]
        exact ih.2 fun d hde => h d (by omega)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6Facts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the reads of the a2 record

The cells the driver reads (`r₀ → ra → ctx` for the request count, `dsc` for the site count,
`geo` for the header), the partition rows and the unit words.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}

/-- The cells that the driver reads. -/
structure OSX6Facts (o : H2Q3OSObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (ra ctx dsc geo pt ut : ℕ) : Prop where
  m1 : mem (o.r₀+1) = ra
  m2 : mem (o.r₀+2) = dsc
  m3 : mem (o.r₀+3) = geo
  rl : ∀ i < 4, ((o.r₀+i : ℕ) : ℤ) ∈ live
  rfr : o.r₀+4 ≤ o.fr₀
  a1 : mem (ra+1) = ctx
  al : ((ra+1 : ℕ) : ℤ) ∈ live
  c9 : ((ctx+9 : ℕ) : ℤ) ∈ live
  c10 : ((ctx+10 : ℕ) : ℤ) ∈ live
  cR : mem (ctx+10)-mem (ctx+9) = (h2QReqs x hp : ℤ)
  d0 : mem dsc = (h2QSites x hp : ℤ)
  dl : (dsc : ℤ) ∈ live
  g0 : mem geo = o.F
  g1 : mem (geo+1) = o.T
  g2 : mem (geo+2) = o.L
  g3 : mem (geo+3) = o.nmax
  g4 : mem (geo+4) = pt
  g6 : mem (geo+6) = ut
  gl : ∀ i < 7, ((geo+i : ℕ) : ℤ) ∈ live
  lt1 : ra+1 < o.r₀
  lt2 : ctx+10 < o.r₀
  lt3 : dsc < o.r₀
  lt4 : geo+6 < o.r₀
  rowF : ∀ (τ : Fin o.T) (i : Fin (h2QSites x hp)), ∃ f : Fin o.F,
    mem (pt+τ.val*h2QSites x hp+i.val) = (f.val : ℤ)
  rowN : ∀ (τ : Fin o.T) (f : Fin o.F),
    (h2MUnitSites (h2QSites x hp) (fun i => mem (pt+τ.val*h2QSites x hp+i)) f.val).length =
      (o.U τ f).n
  ptb : pt+o.T*h2QSites x hp ≤ o.r₀
  ptd : oracleLightDenseSpan live pt (o.T*h2QSites x hp)
  utb : ut+o.T*o.F*(o.L+2) ≤ o.r₀
  unitSeg : ∀ (τ : Fin o.T) (f : Fin o.F), Seg mem (ut+(τ.val*o.F+f.val)*(o.L+2))
    (((o.U τ f).h : ℤ) :: (List.range ((o.U τ f).L+1)).map fun t => (((o.U τ f).sizes t : ℕ) : ℤ))
  unitD : ∀ (τ : Fin o.T) (f : Fin o.F),
    oracleLightDenseSpan live (ut+(τ.val*o.F+f.val)*(o.L+2)) (o.L+2)

theorem osx6_facts (o : H2Q3OSObj C x hp) (h : o.Rec Q ps lim hn source plan b hb mem live) :
    ∃ ra ctx dsc geo pt ut : ℕ, OSX6Facts o mem live ra ctx dsc geo pt ut := by
  have hRec := h
  obtain ⟨⟨hF, hNat, hCap, -, -⟩, hLn⟩ := h
  obtain ⟨ra, fra, dsc, geo, e, hSeg0, hD0, hfra, hr4, hDictAt, hDNat, hGeo⟩ := hNat
  obtain ⟨ctx, cSeg, cSpan, c14, cOk, hbk, hbf, -⟩ := hDictAt
  obtain ⟨F0, stop, hIn⟩ := cOk
  obtain ⟨-, -, hStop, hCSeg, hCSpan, -⟩ := hIn
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, dSeg, dDense, hd9, -⟩ := hDNat
  obtain ⟨L', nmax', partTab, pickTab, unitTab, g1, g2, g3, g4, g5, g6, g7, -, g9, g10, -, -, g13, g14⟩ := hGeo
  have hT : 0 < o.T := (h2q3osx_atoms o hRec).2.2.1
  have hL : L' = o.L := ((g4 ⟨0, hT⟩).1).symm.trans (hLn ⟨0, hT⟩).1
  have hN : nmax' = o.nmax := ((g4 ⟨0, hT⟩).2).symm.trans (hLn ⟨0, hT⟩).2
  subst hL hN
  have hget : ∀ (m : ℕ → ℤ) (a : ℕ) (l : List ℤ) (i : ℕ) (hi : i < l.length), Seg m a l → m (a+i) = l[i] :=
    fun m a l i hi h => h i hi
  have sl : ∀ (a n : ℕ) (hs : oracleLightDenseSpan live a n) (i : ℕ), i < n →
      ((a+i : ℕ) : ℤ) ∈ live := fun a n hs i hi => by
    have := hs i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have cx : ∀ i (hi : i < 14), mem (ctx+i) = (passContext x hp F0 stop)[i]'(by
      simpa [passContext, slabArgVals, foldedScratchOracleTask] using hi) := fun i hi => hCSeg i _
  have cl : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCSpan i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have c9 : mem (ctx+9) = (loBase x F0 : ℤ) := by
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 9 (by norm_num)
  have c10 : mem (ctx+10) = (hiBase x hp F0 : ℤ) := by
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 10 (by norm_num)
  have hw : mem (ctx+10)-mem (ctx+9) = (h2QReqs x hp : ℤ) := by
    rw [c9, c10]; simp only [hiBase, slabWidth, h2QReqs]; push_cast; ring
  have hbfr : ra+6 ≤ fra := by omega
  have hunit : ∀ (τ : Fin o.T) (f : Fin o.F), (o.U τ f).L = o.L := fun τ f =>
    ((o.G.fam τ).hL f).trans (hLn τ).1
  refine ⟨ra, ctx, dsc, geo, partTab, unitTab, ?_⟩
  refine ⟨hSeg0 1 (by simp), hSeg0 2 (by simp), hSeg0 3 (by simp), fun i hi => ?_, hr4,
    cSeg 1 (by simp), sl _ 6 cSpan 1 (by norm_num), cl 9 (by norm_num), cl 10 (by norm_num), hw,
    ?_, ?_, hget _ _ _ 0 (by simp) g1, hget _ _ _ 1 (by simp) g1, hget _ _ _ 2 (by simp) g1,
    hget _ _ _ 3 (by simp) g1, hget _ _ _ 4 (by simp) g1, hget _ _ _ 6 (by simp) g1,
    fun i hi => ?_, by omega, by omega, by omega, by omega, ?_, ?_, g9, g10, g13, ?_, ?_⟩
  · have := hD0 i (by omega) (by omega); simpa using this
  · simpa using dSeg 0 (by simp)
  · simpa using sl _ 9 dDense 0 (by norm_num)
  · have := g2 i (by omega) (by omega); simpa using this
  · exact g5
  · exact fun τ f => (g6 τ f).1
  · intro τ f
    have := g7 τ f
    rw [hunit τ f]; exact this
  · intro τ f i h0 hi
    have hlt' : τ.val*o.F+f.val < o.T*o.F := h2q3_idx_lt τ.isLt f.isLt
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hm : m < o.L+2 := by exact_mod_cast hi
    have e1 : (τ.val*o.F+f.val+1)*(o.L+2) ≤ o.T*o.F*(o.L+2) := by
      have := Nat.mul_le_mul_right (o.L+2) (show τ.val*o.F+f.val+1 ≤ o.T*o.F from hlt')
      exact this
    have := g14 (((τ.val*o.F+f.val)*(o.L+2)+m : ℕ) : ℤ) (by positivity) (by
      have : (τ.val*o.F+f.val)*(o.L+2)+m < o.T*o.F*(o.L+2) := by nlinarith
      exact_mod_cast this)
    simpa [add_assoc] using this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6Zero` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the zeroing loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- `zero(a, s, n)`: `mem[a+j·s] := 0` for `j < n`. -/
def osx6ZBody : Stmt := Stmt.for 3 (v 2) (.store (v 0 +' v 3 *' v 1) (k 0))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx6_z_meets {p : ℕ} (hp : P[p]? = some osx6ZBody) (hS : Std lim) (a s n : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (hsp : a+n*s+1 ≤ lim.space) (hn : n ≤ lim.space) :
    IMeets lim P p d [(a : ℤ),(s : ℤ),(n : ℤ)] μ r (16*n+10)
      (fun _ μ' r' => (∀ y, (∀ j < n, y ≠ a+j*s) → μ' y = μ y) ∧ (∀ j < n, μ' (a+j*s) = 0) ∧
        r ⊆ r' ∧ ∀ j < n, ((a+j*s : ℕ) : ℤ) ∈ r') := by
  have hw := hS.space_le
  have hc := hS.const_le
  refine IMeets.of_body hp ?_
  unfold osx6ZBody
  have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hn) hw
  refine IEnds.mono (IEnds.for (i := 3) (hi := v 2) (σ := ⟨frame [(a : ℤ),(s : ℤ),(n : ℤ)], μ⟩)
    (r := r) (lim := lim) (P := P) (d := d) (T := n*(1+7+7)+1+5)
    (Q := fun σ' r' => (∀ y, (∀ j < n, y ≠ a+j*s) → σ'.mem y = μ y) ∧ (∀ j < n, σ'.mem (a+j*s) = 0) ∧
        r ⊆ r' ∧ ∀ j < n, ((a+j*s : ℕ) : ℤ) ∈ r')
    (fun j σ' r' => σ'.loc 0 = a ∧ σ'.loc 1 = s ∧ σ'.loc 2 = n ∧
        (∀ y, (∀ i < j, y ≠ a+i*s) → σ'.mem y = μ y) ∧ (∀ i < j, σ'.mem (a+i*s) = 0) ∧ r ⊆ r' ∧
        ∀ i < j, ((a+i*s : ℕ) : ℤ) ∈ r') n 7 ?_ ?_ ?_ ?_ hnw (by simp [Expr.cost])) ?_ ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], fun y _ => rfl, fun i hi => by omega,
      subset_rfl, fun i hi => by omega⟩
  · rintro j σ r' hj hl ⟨l0, l1, l2, im, iz, ir, ic⟩
    have hjs : j*s ≤ n*s := Nat.mul_le_mul_right _ hj.le
    have hb : a+j*s < lim.space := by omega
    have hjw : (j*s : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : j*s ≤ lim.space)) hw
    have haw : ((a+j*s : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hb.le) hw
    refine IEnds.ngkStoreLV (a+j*s) 0 (by simp [Expr.val, Op.eval, l0, l1, hl]) (by simp [Expr.val])
      (by ngk_side [l0, l1, hl]) (by ngk_side []) hb (by ngk_side []) (by ngk_side []) (by simp [Expr.cost]) ?_
    refine ⟨by simpa using hl, l0, l1, l2, fun y hy => ?_, fun i hi => ?_, ?_, fun i hi => ?_⟩
    · show Function.update σ.mem (a+j*s) 0 y = μ y
      rw [Function.update_of_ne (hy j (by omega))]
      exact im y (fun i hi => hy i (by omega))
    · show Function.update σ.mem (a+j*s) 0 (a+i*s) = 0
      by_cases h : a+i*s = a+j*s
      · rw [h]; simp
      · rw [Function.update_of_ne h]; exact iz i (by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
          · exact h1
          · exact absurd (by rw [h1]) h)
    · exact ir.trans (Set.subset_insert _ _)
    · by_cases h : i < j
      · exact Set.mem_insert_of_mem _ (ic i h)
      · have : i = j := by omega
        subst this; exact Set.mem_insert _ _
  · rintro σ r' hl ⟨l0, l1, l2, im, iz, ir, ic⟩
    exact ⟨fun y hy => im y hy, iz, ir, ic⟩
  · rintro j σ r' hj hl ⟨l0, l1, l2, im, iz, ir, ic⟩
    exact ⟨trivial, by simp [Expr.val, l2, hl], trivial⟩
  · simp [Expr.cost]; omega
  · exact fun _ _ h => h

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6Cnt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the counting loops (unit sizes from the partition rows)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- `cr(cat, pt, τ, S, F, L1)`: for `i < S`, `c := mem[pt+τS+i]`, `mem[cat+(τF+c)·L1] += 1`. -/
def osx6CrBody : Stmt := Stmt.for 6 (v 3)
  (.set 7 (M (v 1 +' (v 2 *' v 3 +' v 6))) ;;
   .set 8 (v 0 +' ((v 2 *' v 4 +' v 7) *' v 5)) ;;
   .store (v 8) (M (v 8) +' k 1))

/-- The number of `i < j` with `c i = k`. -/
def osx6Cnt (c : ℕ → ℕ) (j k : ℕ) : ℕ := (List.range j).countP (fun i => decide (c i = k))

theorem osx6Cnt_succ (c : ℕ → ℕ) (j k : ℕ) :
    osx6Cnt c (j+1) k = osx6Cnt c j k + if c j = k then 1 else 0 := by
  unfold osx6Cnt
  rw [List.range_succ, List.countP_append]
  by_cases h : c j = k <;> simp [h]

theorem osx6Cnt_le (c : ℕ → ℕ) (j k : ℕ) : osx6Cnt c j k ≤ j := by
  induction j with
  | zero => simp [osx6Cnt]
  | succ j ih => rw [osx6Cnt_succ]; split_ifs <;> omega

theorem osx6_cell_inj {cat τ F L1 k k' : ℕ} (hL : 1 ≤ L1) (hk : k < F) (hk' : k' < F)
    (h : cat+(τ*F+k)*L1 = cat+(τ*F+k')*L1) : k = k' := by
  have : (τ*F+k)*L1 = (τ*F+k')*L1 := by omega
  have := Nat.eq_of_mul_eq_mul_right hL this
  omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx6_cr_meets {p : ℕ} (hp : P[p]? = some osx6CrBody) (hS : Std lim)
    (cat pt τ S F L1 : ℕ) (c : ℕ → ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (hL1 : 1 ≤ L1)
    (hsp : cat+(τ*F+F)*L1 ≤ lim.space) (hdisj : pt+τ*S+S ≤ cat) (hS1 : S+1 ≤ lim.space)
    (hrow : ∀ i < S, μ (pt+τ*S+i) = (c i : ℤ) ∧ c i < F ∧ ((pt+τ*S+i : ℕ) : ℤ) ∈ r)
    (hz : ∀ k < F, μ (cat+(τ*F+k)*L1) = 0)
    (hlv : ∀ k < F, ((cat+(τ*F+k)*L1 : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(cat : ℤ),(pt : ℤ),(τ : ℤ),(S : ℤ),(F : ℤ),(L1 : ℤ)] μ r (40*S+10)
      (fun _ μ' r' => (∀ y, (∀ k < F, y ≠ cat+(τ*F+k)*L1) → μ' y = μ y) ∧
        (∀ k < F, μ' (cat+(τ*F+k)*L1) = (osx6Cnt c S k : ℤ)) ∧ r ⊆ r') := by
  have hw := hS.space_le
  refine IMeets.of_body hp ?_
  unfold osx6CrBody
  have hB : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hw
  have hSw : (S : ℤ) ≤ lim.word := hB S (by omega)
  have hcatsp : cat ≤ lim.space := by omega
  have hFF : τ*F+F ≤ (τ*F+F)*L1 := Nat.le_mul_of_pos_right _ hL1
  have hcl : ∀ k, k < F → (τ*F+k)*L1+1 ≤ (τ*F+F)*L1 := fun k hk => by
    have : (τ*F+k+1)*L1 ≤ (τ*F+F)*L1 := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  refine IEnds.mono (IEnds.for (i := 6) (hi := v 3) (lim := lim) (P := P) (d := d)
    (σ := ⟨frame [(cat : ℤ),(pt : ℤ),(τ : ℤ),(S : ℤ),(F : ℤ),(L1 : ℤ)], μ⟩) (r := r)
    (T := S*(1+30+7)+1+5)
    (Q := fun σ' r' => (∀ y, (∀ k < F, y ≠ cat+(τ*F+k)*L1) → σ'.mem y = μ y) ∧
        (∀ k < F, σ'.mem (cat+(τ*F+k)*L1) = (osx6Cnt c S k : ℤ)) ∧ r ⊆ r')
    (fun j σ' r' => σ'.loc 0 = cat ∧ σ'.loc 1 = pt ∧ σ'.loc 2 = τ ∧ σ'.loc 3 = S ∧ σ'.loc 4 = F ∧
        σ'.loc 5 = L1 ∧ (∀ y, (∀ k < F, y ≠ cat+(τ*F+k)*L1) → σ'.mem y = μ y) ∧
        (∀ k < F, σ'.mem (cat+(τ*F+k)*L1) = (osx6Cnt c j k : ℤ)) ∧ r ⊆ r') S 30 ?_ ?_ ?_ ?_ hSw
    (by simp [Expr.cost])) ?_ ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      by simp [frame], fun y _ => rfl, fun k hk => ?_, subset_rfl⟩
    simp [osx6Cnt, hz k hk]
  · rintro j σ r' hj hl ⟨l0, l1, l2, l3, l4, l5, im, ic, ir⟩
    obtain ⟨hr1, hr2, hr3⟩ := hrow j hj
    have hpj : pt+(τ*S+j) < lim.space := by omega
    have hcj := hcl (c j) hr2
    have hmj : σ.mem (pt+(τ*S+j)) = (c j : ℤ) := by
      rw [im _ (fun k hk => by have := hcl k hk; omega)]
      rw [← Nat.add_assoc]; exact hr1
    have e1 : ESR lim σ r' (M (v 1 +' (v 2 *' v 3 +' v 6))) (c j) :=
      ESR.load (z := pt+(τ*S+j))
        (ESR.addN (ESR.var l1) (ESR.addN (ESR.mulN (ESR.var l2) (ESR.var l3) (hB _ (by omega)))
          (ESR.var hl) (hB _ (by omega))) (hB _ (by omega))) hpj hmj
        (ir (by rw [← Nat.add_assoc]; exact hr3))
    refine IEnds.setThen (c j : ℤ) e1.1 e1.2.1 e1.2.2 (by simp [Expr.cost]) ?_
    set σ1 : State := { σ with loc := Function.update σ.loc 7 (c j : ℤ) } with hσ1
    have m0 : σ1.loc 0 = cat := by simp [hσ1, Function.update_apply, l0]
    have m2 : σ1.loc 2 = τ := by simp [hσ1, Function.update_apply, l2]
    have m4 : σ1.loc 4 = F := by simp [hσ1, Function.update_apply, l4]
    have m5 : σ1.loc 5 = L1 := by simp [hσ1, Function.update_apply, l5]
    have m7 : σ1.loc 7 = c j := by simp [hσ1]
    have e2 : ESR lim σ1 r' (v 0 +' ((v 2 *' v 4 +' v 7) *' v 5))
        ((cat+(τ*F+c j)*L1 : ℕ) : ℤ) :=
      ESR.addN (ESR.var m0) (ESR.mulN (ESR.addN (ESR.mulN (ESR.var m2) (ESR.var m4)
        (hB _ (by omega))) (ESR.var m7) (hB _ (by omega))) (ESR.var m5) (hB _ (by omega)))
        (hB _ (by omega))
    refine IEnds.setThen _ e2.1 e2.2.1 e2.2.2 (by simp [Expr.cost]) ?_
    set σ2 : State := { σ1 with loc := Function.update σ1.loc 8 ((cat+(τ*F+c j)*L1 : ℕ) : ℤ) }
      with hσ2
    have n8 : σ2.loc 8 = ((cat+(τ*F+c j)*L1 : ℕ) : ℤ) := by simp [hσ2]
    have hcc : σ2.mem (cat+(τ*F+c j)*L1) = (osx6Cnt c j (c j) : ℤ) := ic _ hr2
    have e3 : ESR lim σ2 r' (M (v 8) +' k 1) ((osx6Cnt c j (c j)+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.load (ESR.var n8) (by omega) hcc (ir (hlv _ hr2)))
        (ESR.const (by have := osx6Cnt_le c j (c j); have := hB 1 (by omega); simpa using this))
        (hB _ (by have := osx6Cnt_le c j (c j); omega))
    refine IEnds.hstore_last (ESR.var n8) e3 (by omega) (by simp [Expr.cost]) ?_
    have hmem : ∀ y, (Function.update σ2.mem (cat+(τ*F+c j)*L1) ((osx6Cnt c j (c j)+1 : ℕ) : ℤ)) y =
        if y = cat+(τ*F+c j)*L1 then ((osx6Cnt c j (c j)+1 : ℕ) : ℤ) else σ.mem y := by
      intro y; simp [Function.update_apply, hσ2, hσ1]
    refine ⟨by simpa [hσ2, hσ1] using hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hσ2, hσ1, Function.update_apply] using l0
    · simpa [hσ2, hσ1, Function.update_apply] using l1
    · simpa [hσ2, hσ1, Function.update_apply] using l2
    · simpa [hσ2, hσ1, Function.update_apply] using l3
    · simpa [hσ2, hσ1, Function.update_apply] using l4
    · simpa [hσ2, hσ1, Function.update_apply] using l5
    · intro y hy
      show (Function.update σ2.mem (cat+(τ*F+c j)*L1) _) y = μ y
      rw [hmem, if_neg (hy _ hr2)]
      exact im y hy
    · intro k hk
      show (Function.update σ2.mem (cat+(τ*F+c j)*L1) _) (cat+(τ*F+k)*L1) = _
      rw [hmem, osx6Cnt_succ]
      by_cases h : k = c j
      · subst h; simp
      · rw [if_neg (fun h' => h (osx6_cell_inj hL1 hk hr2 h')), if_neg (Ne.symm h)]
        have := ic k hk
        simpa [hσ2, hσ1] using this
    · exact ir.trans (Set.subset_insert _ _)
  · rintro σ r' hl ⟨l0, l1, l2, l3, l4, l5, im, ic, ir⟩
    exact ⟨im, ic, ir⟩
  · rintro j σ r' hj hl ⟨l0, l1, l2, l3, l4, l5, im, ic, ir⟩
    exact ⟨trivial, by simp [Expr.val, l3, hl], trivial⟩
  · simp [Expr.cost]; omega
  · exact fun _ _ h => h

theorem osx6_idx_unique {a b c d N : ℕ} (h : a*N+b = c*N+d) (hb : b < N) (hd : d < N) :
    a = c ∧ b = d := by
  have h1 : (a*N+b)/N = a := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb]; simp
  have h2 : (c*N+d)/N = c := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd]; simp
  have : a = c := by rw [← h1, ← h2, h]
  subst this
  exact ⟨rfl, by omega⟩

theorem osx6_cell_inj2 {cat τ τ' F L1 k k' : ℕ} (hL : 1 ≤ L1) (hk : k < F) (hk' : k' < F)
    (h : cat+(τ*F+k)*L1 = cat+(τ'*F+k')*L1) : τ = τ' ∧ k = k' := by
  have : (τ*F+k)*L1 = (τ'*F+k')*L1 := by omega
  exact osx6_idx_unique (Nat.eq_of_mul_eq_mul_right hL this) hk hk'

/-- `cn(cat, pt, T, S, F, L1)`: `cr` for every `τ < T`. -/
def osx6CnBody (cr : ℕ) : Stmt := Stmt.for 6 (v 2) (.call cr [v 0, v 1, v 6, v 3, v 4, v 5] 7)

theorem osx6_cn_meets {p cr : ℕ} (hp : P[p]? = some (osx6CnBody cr))
    (hcr : P[cr]? = some osx6CrBody) (hS : Std lim) (hd : d+1 < lim.depth)
    (cat pt T S F L1 : ℕ) (c : ℕ → ℕ → ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (hL1 : 1 ≤ L1)
    (hsp : cat+T*F*L1 ≤ lim.space) (hdisj : pt+T*S ≤ cat) (hS1 : S+1 ≤ lim.space)
    (hTw : T ≤ lim.space)
    (hrow : ∀ τ < T, ∀ i < S, μ (pt+τ*S+i) = (c τ i : ℤ) ∧ c τ i < F ∧
      ((pt+τ*S+i : ℕ) : ℤ) ∈ r)
    (hz : ∀ τ < T, ∀ k < F, μ (cat+(τ*F+k)*L1) = 0)
    (hlv : ∀ τ < T, ∀ k < F, ((cat+(τ*F+k)*L1 : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(cat : ℤ),(pt : ℤ),(T : ℤ),(S : ℤ),(F : ℤ),(L1 : ℤ)] μ r
      (T*(40*S+30)+10)
      (fun _ μ' r' => (∀ y, (∀ τ < T, ∀ k < F, y ≠ cat+(τ*F+k)*L1) → μ' y = μ y) ∧
        (∀ τ < T, ∀ k < F, μ' (cat+(τ*F+k)*L1) = (osx6Cnt (c τ) S k : ℤ)) ∧ r ⊆ r') := by
  have hw := hS.space_le
  refine IMeets.of_body hp ?_
  unfold osx6CnBody
  have hB : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hw
  have hTw' : (T : ℤ) ≤ lim.word := hB T hTw
  refine IEnds.mono (IEnds.for (i := 6) (hi := v 2) (lim := lim) (P := P) (d := d)
    (σ := ⟨frame [(cat : ℤ),(pt : ℤ),(T : ℤ),(S : ℤ),(F : ℤ),(L1 : ℤ)], μ⟩) (r := r)
    (T := T*(1+(40*S+20)+7)+1+5)
    (Q := fun σ' r' => (∀ y, (∀ τ < T, ∀ k < F, y ≠ cat+(τ*F+k)*L1) → σ'.mem y = μ y) ∧
        (∀ τ < T, ∀ k < F, σ'.mem (cat+(τ*F+k)*L1) = (osx6Cnt (c τ) S k : ℤ)) ∧ r ⊆ r')
    (fun j σ' r' => σ'.loc 0 = cat ∧ σ'.loc 1 = pt ∧ σ'.loc 2 = T ∧ σ'.loc 3 = S ∧ σ'.loc 4 = F ∧
        σ'.loc 5 = L1 ∧ (∀ y, (∀ τ < j, ∀ k < F, y ≠ cat+(τ*F+k)*L1) → σ'.mem y = μ y) ∧
        (∀ τ < j, ∀ k < F, σ'.mem (cat+(τ*F+k)*L1) = (osx6Cnt (c τ) S k : ℤ)) ∧ r ⊆ r')
    T (40*S+20) ?_ ?_ ?_ ?_ hTw' (by simp [Expr.cost])) ?_ ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      by simp [frame], fun y _ => rfl, fun τ hτ => by omega, subset_rfl⟩
  · rintro j σ r' hj hl ⟨l0, l1, l2, l3, l4, l5, im, ic, ir⟩
    have hjF : j*F+F ≤ T*F := by nlinarith
    have hjL : (j*F+F)*L1 ≤ T*F*L1 := Nat.mul_le_mul_right _ hjF
    have hjS : j*S+S ≤ T*S := by nlinarith
    have hnot : ∀ y, y < cat → ∀ τ < j, ∀ k < F, y ≠ cat+(τ*F+k)*L1 := fun y hy τ _ k _ => by omega
    have hpm := osx6_cr_meets (d := d+1) hcr hS cat pt j S F L1 (c j) σ.mem r' hL1
      (by omega) (by omega) hS1
      (fun i hi => by
        obtain ⟨a1, a2, a3⟩ := hrow j hj i hi
        exact ⟨by rw [im _ (hnot _ (by omega))]; exact a1, a2, ir a3⟩)
      (fun k hk => by
        rw [im _ (fun τ hτ k' hk' h => by
          have := (osx6_cell_inj2 hL1 hk hk' h).1; omega)]
        exact hz j hj k hk)
      (fun k hk => ir (hlv j hj k hk))
    refine IEnds.call (args := [v 0, v 1, v 6, v 3, v 4, v 5])
      (vals := [(cat : ℤ),(pt : ℤ),(j : ℤ),(S : ℤ),(F : ℤ),(L1 : ℤ)]) hpm (fun e he => ?_) ?_
      (fun e he => ?_) (by omega) (by simp [Expr.cost]; omega) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · simp [Expr.val, l0, l1, hl, l3, l4, l5]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · rintro ret μ' r'' ⟨a1, a2, a3⟩
      refine ⟨by simpa [Function.update_apply] using hl, by simpa [Function.update_apply] using l0,
        by simpa [Function.update_apply] using l1, by simpa [Function.update_apply] using l2,
        by simpa [Function.update_apply] using l3, by simpa [Function.update_apply] using l4,
        by simpa [Function.update_apply] using l5, fun y hy => ?_, fun τ hτ k hk => ?_, ir.trans a3⟩
      · show μ' y = μ y
        rw [a1 y (fun k hk => hy j (by omega) k hk)]
        exact im y (fun τ hτ => hy τ (by omega))
      · show μ' _ = _
        by_cases h : τ = j
        · subst h; exact a2 k hk
        · have hτj : τ < j := by omega
          rw [a1 _ (fun k' hk' h' => h (osx6_cell_inj2 hL1 hk hk' h').1)]
          exact ic τ hτj k hk
  · rintro σ r' hl ⟨l0, l1, l2, l3, l4, l5, im, ic, ir⟩
    exact ⟨fun y hy => im y hy, ic, ir⟩
  · rintro j σ r' hj hl ⟨l0, l1, l2, l3, l4, l5, im, ic, ir⟩
    exact ⟨trivial, by simp [Expr.val, l2, hl], trivial⟩
  · simp [Expr.cost]; nlinarith
  · exact fun _ _ h => h

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsX6UDef` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the unit loop, definitions and sums over the linear unit index
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- A unit quantity at the linear index `j = τ·F+f` (`0` beyond). -/
def osx6W (o : H2Q3OSObj C x hp) (g : UnitSpec → ℕ) (j : ℕ) : ℕ :=
  if h : j < o.T*o.F then
    g (o.U ⟨j / o.F, (Nat.div_lt_iff_lt_mul (by
      rcases Nat.eq_zero_or_pos o.F with h0 | h0
      · rw [h0] at h; simp at h
      · exact h0)).mpr h⟩ ⟨j % o.F, Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos o.F with h0 | h0
      · rw [h0] at h; simp at h
      · exact h0)⟩)
  else 0

theorem osx6W_pair (o : H2Q3OSObj C x hp) (g : UnitSpec → ℕ) (τ : Fin o.T) (f : Fin o.F) :
    osx6W o g (τ.val*o.F+f.val) = g (o.U τ f) := by
  have hF : 0 < o.F := f.pos
  have hlt : τ.val*o.F+f.val < o.T*o.F := h2q3_idx_lt τ.isLt f.isLt
  unfold osx6W
  rw [dif_pos hlt]
  have h1 : (τ.val*o.F+f.val)/o.F = τ.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hF, Nat.div_eq_of_lt f.isLt]; simp
  have h2 : (τ.val*o.F+f.val)%o.F = f.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt f.isLt
  congr 2
  · exact Fin.ext h1
  · exact Fin.ext h2

theorem osx6_decomp (o : H2Q3OSObj C x hp) {k : ℕ} (hk : k < o.T*o.F) :
    ∃ (τ : Fin o.T) (f : Fin o.F), τ.val*o.F+f.val = k := by
  have hF : 0 < o.F := by
    rcases Nat.eq_zero_or_pos o.F with h0 | h0
    · rw [h0] at hk; simp at hk
    · exact h0
  refine ⟨⟨k/o.F, (Nat.div_lt_iff_lt_mul hF).mpr hk⟩, ⟨k%o.F, Nat.mod_lt _ hF⟩, ?_⟩
  simp only
  rw [Nat.mul_comm]; exact Nat.div_add_mod k o.F

theorem osx6W_sum (o : H2Q3OSObj C x hp) (g : UnitSpec → ℕ) :
    ∑ j ∈ Finset.range (o.T*o.F), osx6W o g j = ∑ τ : Fin o.T, ∑ f : Fin o.F, g (o.U τ f) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => osx6W o g j) (o.T*o.F)]
  rw [← Fintype.sum_prod_type' (fun (τ : Fin o.T) (f : Fin o.F) => g (o.U τ f))]
  refine Fintype.sum_equiv (finProdFinEquiv (m := o.T) (n := o.F)).symm
    (fun j : Fin (o.T*o.F) => osx6W o g j.val) (fun p : Fin o.T × Fin o.F => g (o.U p.1 p.2)) ?_
  intro j
  have hj := j.isLt
  have e := osx6W_pair o g (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  have e2 : ((finProdFinEquiv.symm j).1.val*o.F+(finProdFinEquiv.symm j).2.val) = j.val := by
    simp only [finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
    rw [Nat.mul_comm]; exact Nat.div_add_mod j.val o.F
  rw [e2] at e
  exact e

/-- The cells of the catalogs of the first `k` units. -/
def osx6Pre (o : H2Q3OSObj C x hp) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, osx6W o h2Q3OSCatCellsU j

theorem osx6Pre_succ (o : H2Q3OSObj C x hp) (τ : Fin o.T) (f : Fin o.F) :
    osx6Pre o (τ.val*o.F+f.val+1) = osx6Pre o (τ.val*o.F+f.val) + h2Q3OSCatCellsU (o.U τ f) := by
  unfold osx6Pre
  rw [Finset.sum_range_succ, osx6W_pair]

theorem osx6Pre_total (o : H2Q3OSObj C x hp) :
    osx6Pre o (o.T*o.F) = ∑ τ : Fin o.T, ∑ f : Fin o.F, h2Q3OSCatCellsU (o.U τ f) :=
  osx6W_sum o _

theorem osx6Pre_mono (o : H2Q3OSObj C x hp) {j k : ℕ} (h : j ≤ k) : osx6Pre o j ≤ osx6Pre o k := by
  unfold osx6Pre
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- The catalogs of the units below `k` are written, in `[cat+T·F·(L+1)·2, e)`. -/
def OSX6Done (o : H2Q3OSObj C x hp) (μ : ℕ → ℤ) (r : Set ℤ) (cat e k : ℕ) : Prop :=
  ∀ (τ : Fin o.T) (f : Fin o.F), τ.val*o.F+f.val < k →
    oracleLightDenseSpan r (cat+(τ.val*o.F+f.val)*((o.L+1)*2)) ((o.L+1)*2) ∧
    ∀ t : Fin (o.L+1), ∃ ptr : ℕ,
    Seg μ (cat+((τ.val*o.F+f.val)*(o.L+1)+t.val)*2)
      [(ptr : ℤ),((((o.U τ f).catalog t.val).length : ℕ) : ℤ)] ∧
    Seg μ ptr (((o.U τ f).catalog t.val).flatMap (h2Q3HistWords o.L)) ∧
    cat+o.T*o.F*(o.L+1)*2 ≤ ptr ∧ ptr+(o.L+2)*((o.U τ f).catalog t.val).length ≤ e ∧
    oracleLightDenseSpan r ptr ((o.L+2)*((o.U τ f).catalog t.val).length)

/-- The invariant of the unit loop after `k` units. -/
structure OSX6Inv (o : H2Q3OSObj C x hp) (μin μ : ℕ → ℤ) (live r : Set ℤ) (cat e k : ℕ) : Prop where
  below : ∀ y < o.fr₀, μ y = μin y
  cnt : ∀ (τ : Fin o.T) (f : Fin o.F), k ≤ τ.val*o.F+f.val →
    μ (cat+(τ.val*o.F+f.val)*((o.L+1)*2)) = (((o.U τ f).n : ℕ) : ℤ)
  done : OSX6Done o μ r cat e k
  elo : cat+o.T*o.F*((o.L+1)*2) ≤ e
  ehi : e ≤ cat+o.T*o.F*((o.L+1)*2)+osx6Pre o k
  live : live ⊆ r

end

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

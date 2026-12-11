import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Nat.Log
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Zify
import Submission.M100
import Submission.M128
import Submission.M137
import Submission.M141
import Submission.M145
import Submission.M39
import Submission.M4
import Submission.M63
import Submission.M85
import Submission.M86
import Submission.M88
import Submission.M91
import Submission.M92
import Submission.M96
import Submission.M98
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_OwnersSelK5Slot` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the procedure `slot`

`slot(u0, qa0, sb, dsc, kp, ws, F, cw, qs)` tests one key slot at `kp` (width `2F`): it returns `1`
iff for every unit `f < F` the key word at `kp+2f` is not `-1` and `utest` (at the absolute entry
`au`) accepts. The per-unit `utest` calls are an abstract hypothesis `hU` (instantiated by the
row from `H2Q3NUtestSpec`). Registers: `0 u0, 1 qa0, 2 sb, 3 dsc, 4 kp, 5 ws, 6 F, 7 cw, 8 qs`;
`9 f, 10 ok, 11 kpf, 12 x, 13 bf, 14 pf, 15 sl, 16 len, 17 om, 18 res`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The per-unit part of `slot`: the loads and the `utest` call. -/
def nsrSlotCall (au : ℕ) : Stmt :=
  .set 13 (M (v 2 +' v 9)) ;; (.set 14 (M ((v 3 +' k 2) +' (v 9 +' v 9))) ;;
  (.set 17 (M ((v 3 +' k 3) +' (v 9 +' v 9))) ;;
  (.set 15 (M ((v 13 +' v 14) +' v 14)) ;; (.set 16 (M (((v 13 +' v 14) +' v 14) +' k 1)) ;;
  (.call au [v 0 +' (v 9 *' v 7), v 1 +' (v 9 *' v 8), v 15, v 16, v 17, v 11, v 5] 18 ;;
  .ite (v 18 =' k 0) (.set 10 (k 0)) .skip)))))

/-- One iteration. -/
def nsrSlotIter (au : ℕ) : Stmt :=
  .set 11 ((v 4 +' v 9) +' v 9) ;; (.set 12 (M (v 11)) ;;
  .ite (v 12 <' k 0) (.set 10 (k 0)) (nsrSlotCall au))

/-- The procedure. -/
def nsrSlotBody (au : ℕ) : Stmt :=
  .set 10 (k 1) ;; (Stmt.for 9 (v 6) (nsrSlotIter au) ;; .set 0 (v 10))

open Classical in
/-- The running conjunction of the unit tests, as a word. -/
def nsrOk (PC : ℕ → Prop) (j : ℕ) : ℤ := if ∀ i < j, PC i then 1 else 0

open Classical in
theorem nsrOk_succ (PC : ℕ → Prop) (j : ℕ) :
    nsrOk PC (j+1) = if nsrOk PC j = 1 ∧ PC j then 1 else 0 := by
  unfold nsrOk
  by_cases h : ∀ i < j, PC i
  · by_cases hj : PC j
    · have : ∀ i < j+1, PC i := fun i hi => by
        by_cases e : i = j
        · subst e; exact hj
        · exact h i (by omega)
      rw [if_pos this, if_pos h, if_pos ⟨rfl, hj⟩]
    · have : ¬ ∀ i < j+1, PC i := fun h' => hj (h' j (by omega))
      rw [if_neg this, if_pos h, if_neg (fun hh => hj hh.2)]
  · have : ¬ ∀ i < j+1, PC i := fun h' => h fun i hi => h' i (by omega)
    rw [if_neg this, if_neg h, if_neg (fun hh => by simp at hh)]

theorem nsrOk_01 (PC : ℕ → Prop) (j : ℕ) : nsrOk PC j = 0 ∨ nsrOk PC j = 1 := by
  unfold nsrOk; split_ifs <;> simp

/-- A readable memory cell: value, in range, live, and outside the scratch. -/
def NsrLd (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) (ws W a : ℕ) (w : ℤ) : Prop :=
  μ a = w ∧ a < lim.space ∧ (a : ℤ) ∈ r ∧ Outside ws W a

/-- The loop invariant of `slot`. -/
def NsrInv (lim : Limits) (vals : List ℤ) (μ : ℕ → ℤ) (r : Set ℤ) (ws W : ℕ) (PC : ℕ → Prop)
    (j : ℕ) (σ : State) (r1 : Set ℤ) : Prop :=
  (∀ i, i < 9 → σ.loc i = frame vals i) ∧ σ.loc 10 = nsrOk PC j ∧
    SameOutside μ σ.mem ws W ∧ r ⊆ r1

/-- The hypotheses of `slot`. -/
structure NsrSlotH (lim : Limits) (P : Program) (d au : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (u0 qa0 sb dsc kp ws F cw qs W : ℕ) (x : ℕ → ℤ) (bF pF slF lenF : ℕ → ℕ) (omF : ℕ → ℤ)
    (Pf : ℕ → Prop) (Tu : ℕ → ℕ) : Prop where
  std : Std lim
  hd : d < lim.depth
  hx : ∀ f < F, NsrLd lim μ r ws W (kp+f+f) (x f)
  hld : ∀ f < F, 0 ≤ x f → NsrLd lim μ r ws W (sb+f) (bF f) ∧
    NsrLd lim μ r ws W (dsc+2+(f+f)) (pF f) ∧ NsrLd lim μ r ws W (dsc+3+(f+f)) (omF f) ∧
    NsrLd lim μ r ws W (bF f+pF f+pF f) (slF f) ∧ NsrLd lim μ r ws W (bF f+pF f+pF f+1) (lenF f)
  hsz : u0+F*cw ≤ lim.space ∧ qa0+F*qs ≤ lim.space ∧ F ≤ lim.space ∧ sb+F ≤ lim.space ∧
    dsc+3+(F+F) ≤ lim.space
  hU : ∀ f < F, 0 ≤ x f → ∀ (μ' : ℕ → ℤ) (r' : Set ℤ), SameOutside μ μ' ws W → r ⊆ r' →
    IMeets lim P au (d+1) [((u0+f*cw : ℕ) : ℤ), ((qa0+f*qs : ℕ) : ℤ), (slF f : ℤ), (lenF f : ℤ),
      omF f, ((kp+f+f : ℕ) : ℤ), (ws : ℤ)] μ' r' (Tu f)
      (fun ret μ'' r'' => (ret = 1 ↔ Pf f) ∧ (ret = 0 ∨ ret = 1) ∧ SameOutside μ' μ'' ws W ∧
        r' ⊆ r'')

theorem nsr_post {lim : Limits} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {ws W : ℕ}
    {PC : ℕ → Prop} {j : ℕ} {σ' : State} {r' : Set ℤ} (h9 : σ'.loc 9 = j)
    (ha : ∀ i, i < 9 → σ'.loc i = frame vals i) (h10 : σ'.loc 10 = nsrOk PC (j+1))
    (hm : SameOutside μ σ'.mem ws W) (hr : r ⊆ r') :
    σ'.loc 9 = j ∧ NsrInv lim vals μ r ws W PC (j+1)
      { σ' with loc := Function.update σ'.loc 9 ((j : ℤ)+1) } r' := by
  refine ⟨h9, fun i hi => ?_, ?_, hm, hr⟩
  · simp only [Function.update_apply, if_neg (by omega : i ≠ 9)]; exact ha i hi
  · simp only [Function.update_apply, if_neg (by omega : (10:ℕ) ≠ 9)]; exact h10

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5Loop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: a generic loop of calls

`nsr_callloop`: `for fv < n: ret := as(args)` where every call writes outside `Out j`, leaves a
persistent fact `Q j` about its own block, and the facts of the earlier iterations are stable
under the later writes. Used for `ctxloop` (contexts of all units) and `qloop` (query data).
The argument expressions are register-only (`IPR` for every live set).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The loop invariant of a call loop. -/
def NsrCLInv (lim : Limits) (K : ℕ) (σ0 : State) (Fr : ℕ → ℕ → Prop) (Q : ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (r : Set ℤ) (j : ℕ) (σ : State) (r1 : Set ℤ) : Prop :=
  (∀ i, i < K → σ.loc i = σ0.loc i) ∧ SameOn (Fr j) σ0.mem σ.mem ∧ r ⊆ r1 ∧
    ∀ f < j, Q f σ.mem r1

theorem nsr_callloop {lim : Limits} {P : Program} {d as fv rr bnd K n : ℕ} {σ : State} {r : Set ℤ}
    {args : List Expr} {vs : ℕ → List ℤ} {Tj : ℕ → ℕ} {Fr Out : ℕ → ℕ → Prop}
    {Q : ℕ → (ℕ → ℤ) → Set ℤ → Prop} {T : ℕ} {Qf : State → Set ℤ → Prop}
    (hd : d < lim.depth) (hfv : K ≤ fv) (hrr : K ≤ rr) (hne : fv ≠ rr) (hbK : bnd < K) (hn : (n : ℤ) ≤ lim.word)
    (hbn : σ.loc bnd = n)
    (hargs : ∀ (j : ℕ) (σ' : State) (r1 : Set ℤ), j < n → (∀ i, i < K → σ'.loc i = σ.loc i) →
      σ'.loc fv = (j : ℤ) → List.Forall₂ (IPR lim σ' r1) args (vs j))
    (hFr : ∀ j < n, ∀ b, Fr (j+1) b → Fr j b ∧ Out j b)
    (hC : ∀ j < n, ∀ (μ' : ℕ → ℤ) (r' : Set ℤ), SameOn (Fr j) σ.mem μ' → r ⊆ r' →
      IMeets lim P as (d+1) (vs j) μ' r' (Tj j)
        (fun _ μ'' r'' => SameOn (Out j) μ' μ'' ∧ r' ⊆ r'' ∧ Q j μ'' r''))
    (hstab : ∀ f j, f < j → j < n → ∀ (μ1 μ2 : ℕ → ℤ) (r1 r2 : Set ℤ), Q f μ1 r1 →
      SameOn (Out j) μ1 μ2 → r1 ⊆ r2 → Q f μ2 r2)
    (hdone : ∀ σ' r', σ'.loc fv = (n : ℤ) → NsrCLInv lim K σ Fr Q r n σ' r' → Qf σ' r')
    (hT : (∑ j ∈ Finset.range n, (1+((args.map Expr.cost).sum+2+Tj j)+7))+1+5 ≤ T) :
    IEnds lim P d (Stmt.for fv (v bnd) (.call as args rr)) σ r T Qf := by
  refine IEnds.forVar (NsrCLInv lim K σ Fr Q r) n (fun j => (args.map Expr.cost).sum+2+Tj j)
    ?_ ?_ ?_ ?_ hn (by simp [Expr.cost]; omega)
  · refine ⟨fun i hi => ?_, fun b _ => rfl, subset_rfl, fun f hf => absurd hf (by omega)⟩
    simp only [Function.update_apply, if_neg (by omega : i ≠ fv)]
  · intro j σ' r1 hj hl hI
    obtain ⟨hreg, hso, hr, hQ⟩ := hI
    have ha := hargs j σ' r1 hj hreg hl
    have hso0 : SameOn (Fr j) σ.mem σ'.mem := hso
    have hp' := hC j hj σ'.mem r1 hso0 hr
    have haa := IPR.args ha
    refine IEnds.call hp' haa.1 haa.2.1 haa.2.2 hd (le_refl _) fun ret μ' r' hR => ?_
    obtain ⟨hs, hrr', hq⟩ := hR
    refine ⟨?_, fun i hi => ?_, ?_, hr.trans hrr', fun f hf => ?_⟩
    · show (Function.update σ'.loc rr ret) fv = _
      rw [Function.update_of_ne (by omega : fv ≠ rr)]; exact hl
    · simp only [Function.update_apply, if_neg (by omega : i ≠ fv), if_neg (by omega : i ≠ rr)]
      exact hreg i hi
    · intro b hb
      obtain ⟨h1, h2⟩ := hFr j hj b hb
      exact (hs b h2).trans (hso b h1)
    · by_cases hfj : f = j
      · subst hfj; exact hq
      · exact hstab f j (by omega) hj σ'.mem μ' r1 r' (hQ f (by omega)) hs hrr'
  · intro σ' r' hl hI; exact hdone σ' r' hl hI
  · intro j σ' r' hj hl hI
    have := hI.1 bnd hbK
    exact IPR.var (by rw [this, hbn])

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5Rec2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the procedure `rec` (one route record)

`rec(g, smpT, rp, dg, us, sc, qa0, qs, ws, a)`: reads `F, L, NC` from the globals `g`, the
record `[tag, entry, keys, dsc, kp0]` at `rp`, `τ, code` from the descriptor; computes
`cw = 3L+14` and the sample base `sb = smpT+(τ·NC+code)·F`; calls `cdig`, `ctxloop` and
`keyloop` (abstract postconditions) with the output buffer `bf = ws+4qs+8 = ws+h2Q3NUtestWs sites`
(register 21), copies the `cnt` result cells to `a` and returns `cnt`.
Registers `0..9` the arguments, `10 F, 11 L, 12 NC, 13 keys, 14 dsc, 15 kp0, 16 τ, 17 code,
18 cw, 19 sb, 20 call result`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5 Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp

noncomputable section

def nsrRecPre : List Sm :=
  [.ld 10 (v 0 +' k 1), .ld 11 (v 0 +' k 2), .ld 12 (v 0 +' k 4),
   .ld 13 (v 2 +' k 2), .ld 14 (v 2 +' k 3), .ld 15 (v 2 +' k 4),
   .ld 16 (v 14), .ld 17 (v 14 +' k 1),
   .set 18 ((v 11 *' k 3) +' k 14),
   .set 19 (v 1 +' (((v 16 *' v 12) +' v 17) *' v 10)),
   .set 21 (v 8 +' ((v 7 *' k 4) +' k 8))]

def nsrRecBody (acd acx akl : ℕ) : Stmt :=
  smStmt nsrRecPre ;;
  (.call acd [v 0, v 16, v 17, v 3] 20 ;;
  (.call acx [v 0, v 16, v 17, v 3, v 4, v 5, v 10, v 18] 20 ;;
  (.call akl [v 4, v 6, v 19, v 14, v 15, v 8, v 10, v 18, v 7, v 13, v 21] 20 ;;
  (h2q3sCopy 21 9 20 22 ;;
  .set 0 (v 20)))))

/-- A cell read at the start: value, in range, live. -/
def NsrLd0 (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) (b : ℕ) (w : ℕ) : Prop :=
  μ b = (w : ℤ) ∧ b < lim.space ∧ (b : ℤ) ∈ r

/-- The dummy call environment (the prefix has no calls). -/
def nsrEnv0 : SmEnv := ⟨fun _ _ _ => 0, fun _ _ μ => μ, fun _ _ r => r, fun _ _ => 0⟩

theorem nsr_frame_nat (l : List ℕ) (i : ℕ) : frame (l.map (fun z : ℕ => (z : ℤ))) i = ((l.getD i 0 : ℕ) : ℤ) := by
  simp [frame, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp

theorem nsr_rec_meets {lim : Limits} {P : Program} {d acd acx akl pr : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {g smpT rp dg us sc qa0 qs ws a F L NC keys dsc kp0 τ code : ℕ} {Tcd Tcx Tkl T : ℕ}
    {Pcd Pcx : (ℕ → ℤ) → Set ℤ → Prop} {Pkl : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hS : Std lim) (hd : d < lim.depth) (hP : P[pr]? = some (nsrRecBody acd acx akl))
    (lF : NsrLd0 lim μ r (g+1) F) (lL : NsrLd0 lim μ r (g+2) L) (lN : NsrLd0 lim μ r (g+4) NC)
    (lk : NsrLd0 lim μ r (rp+2) keys) (lD : NsrLd0 lim μ r (rp+3) dsc) (lP : NsrLd0 lim μ r (rp+4) kp0)
    (lt : NsrLd0 lim μ r dsc τ) (lc : NsrLd0 lim μ r (dsc+1) code)
    (hL : 3*L+14 ≤ lim.space) (hsb : smpT+(τ*NC+code)*F ≤ lim.space)
    (hτ : τ*NC+code ≤ lim.space) (hτ2 : τ*NC ≤ lim.space)
    (hargs : g ≤ lim.space ∧ smpT ≤ lim.space ∧ rp ≤ lim.space)
    (hcd : ∀ r1, r ⊆ r1 → IMeets lim P acd (d+1) [(g : ℤ), τ, code, dg] μ r1 Tcd
      (fun _ μ1 r2 => Pcd μ1 r2))
    (hcx : ∀ μ1 r1, Pcd μ1 r1 → IMeets lim P acx (d+1)
      [(g : ℤ), τ, code, dg, us, sc, F, ((3*L+14 : ℕ) : ℤ)] μ1 r1 Tcx (fun _ μ2 r2 => Pcx μ2 r2))
    (hkl : ∀ μ2 r2, Pcx μ2 r2 → IMeets lim P akl (d+1)
      [(us : ℤ), qa0, ((smpT+(τ*NC+code)*F : ℕ) : ℤ), dsc, kp0, ws, F, ((3*L+14 : ℕ) : ℤ), qs, keys,
        ((ws+(qs*4+8) : ℕ) : ℤ)]
      μ2 r2 Tkl Pkl)
    (hbf : ws+(qs*4+8) ≤ lim.space)
    (hbr : ∀ ret μ2 r2, Pkl ret μ2 r2 → ∃ cnt : ℕ, ret = (cnt : ℤ) ∧ cnt ≤ keys ∧ a+cnt ≤ ws+(qs*4+8) ∧
      ws+(qs*4+8)+cnt ≤ lim.space ∧ ∀ j < cnt, ((ws+(qs*4+8)+j : ℕ) : ℤ) ∈ r2)
    (hT : Tcd+Tcx+Tkl+40*keys+300 ≤ T) :
    IMeets lim P pr d [(g : ℤ), smpT, rp, dg, us, sc, qa0, qs, ws, a] μ r T
      (fun ret μ' r' => ∃ (μ2 : ℕ → ℤ) (r2 : Set ℤ) (cnt : ℕ), Pkl ret μ2 r2 ∧ ret = (cnt : ℤ) ∧
        (∀ j < cnt, μ' (a+j) = μ2 (ws+(qs*4+8)+j)) ∧ (∀ z, (z < a ∨ a+cnt ≤ z) → μ' z = μ2 z) ∧
        r2 ⊆ r' ∧ ∀ j < cnt, ((a+j : ℕ) : ℤ) ∈ r') := by
  have hsw := hS.space_le
  have hc100 := hS.const_le
  set B : ℕ := lim.word.toNat with hBdef
  have hB : (B : ℤ) = lim.word := by rw [hBdef, Int.toNat_of_nonneg (by omega)]
  set vl : List ℕ := [g, smpT, rp, dg, us, sc, qa0, qs, ws, a] with hvl
  set s0 : SlSt := ⟨fun i => vl.getD i 0, μ, r⟩ with hs0
  have hfr : (⟨frame (vl.map (fun z : ℕ => (z : ℤ))), μ⟩ : State) = s0.σ := by
    simp only [SlSt.σ, State.mk.injEq, and_true]
    exact ⟨funext fun i => nsr_frame_nat vl i, rfl⟩
  have hB' : ∀ y : ℕ, y ≤ lim.space → y ≤ B := fun y hy => by omega
  have rF : (g : ℤ)+1 ∈ r := by exact_mod_cast lF.2.2
  have rL : (g : ℤ)+2 ∈ r := by exact_mod_cast lL.2.2
  have rN : (g : ℤ)+4 ∈ r := by exact_mod_cast lN.2.2
  have rk : (rp : ℤ)+2 ∈ r := by exact_mod_cast lk.2.2
  have rD : (rp : ℤ)+3 ∈ r := by exact_mod_cast lD.2.2
  have rP : (rp : ℤ)+4 ∈ r := by exact_mod_cast lP.2.2
  have rt : (dsc : ℤ) ∈ r := by exact_mod_cast lt.2.2
  have rc : (dsc : ℤ)+1 ∈ r := by exact_mod_cast lc.2.2
  have hok : smOk nsrEnv0 lim P d B nsrRecPre s0 := by
    simp [smOk, Sm.ok, nsrRecPre, Sm.step, slEv, slRok, hs0, hvl, Function.update_apply,
      lF.1, lL.1, lN.1, lk.1, lD.1, lP.1, lt.1, lc.1, Int.toNat_natCast, rF, rL, rN, rk, rD, rP, rt, rc]
    have := lF.2.1; have := lL.2.1; have := lN.2.1; have := lk.2.1; have := lD.2.1
    have := lP.2.1; have := lt.2.1; have := lc.2.1
    have hsb' : (τ*NC+code)*F ≤ lim.space := le_trans (Nat.le_add_left _ _) hsb
    and_intros <;> first | omega | (apply hB'; omega)

  have hall : ∀ y, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy => le_trans (by exact_mod_cast hy) hsw
  refine IMeets.of_body hP ?_
  have hvv : [(g : ℤ), smpT, rp, dg, us, sc, qa0, qs, ws, a] = vl.map (fun z : ℕ => (z : ℤ)) := by
    simp [hvl]
  rw [hvv, hfr]
  unfold nsrRecBody
  have hcost : smCost nsrEnv0 nsrRecPre s0 ≤ 200 := by
    simp [smCost, Sm.cost, nsrRecPre, Expr.cost, Sm.step]
  refine IEnds.thenI (smCost nsrEnv0 nsrRecPre s0)
    (smIEnds nsrEnv0 (by rw [hB]) nsrRecPre s0 r subset_rfl hok) (by omega) ?_
  rintro σ1 r1 ⟨hσ1, hr1⟩
  set s1 := smRun nsrEnv0 nsrRecPre s0 with hs1
  have L1 : ∀ i, σ1.loc i = ((s1.ρ i : ℕ) : ℤ) := fun i => by rw [hσ1]; rfl
  have hm1 : σ1.mem = μ := by
    rw [hσ1]; simp [SlSt.σ, hs1, smRun, nsrRecPre, Sm.step, hs0]
  have hrr : r ⊆ r1 := by
    have : s1.r = r := by simp [hs1, smRun, nsrRecPre, Sm.step, hs0]
    rw [← this]; exact hr1
  have SP : ∀ {i v : ℕ}, (s1.ρ i = v) → σ1.loc i = (v : ℤ) := fun h => by rw [L1, h]
  have g0 : s1.ρ 0 = g := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g1 : s1.ρ 1 = smpT := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g3 : s1.ρ 3 = dg := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g4 : s1.ρ 4 = us := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g5 : s1.ρ 5 = sc := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g6 : s1.ρ 6 = qa0 := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g7 : s1.ρ 7 = qs := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g8 : s1.ρ 8 = ws := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g9 : s1.ρ 9 = a := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g10 : s1.ρ 10 = F := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lF.1, Int.toNat_natCast]
  have g13 : s1.ρ 13 = keys := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lk.1, Int.toNat_natCast]
  have g14 : s1.ρ 14 = dsc := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lD.1, Int.toNat_natCast]
  have g15 : s1.ρ 15 = kp0 := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lP.1, Int.toNat_natCast]
  have g16 : s1.ρ 16 = τ := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lD.1, lt.1, Int.toNat_natCast]
  have g17 : s1.ρ 17 = code := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lD.1, lc.1, Int.toNat_natCast]
  have g18 : s1.ρ 18 = 3*L+14 := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lL.1, Int.toNat_natCast]
    ring
  have g21 : s1.ρ 21 = ws+(qs*4+8) := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lL.1, lF.1, Int.toNat_natCast]
  have g19 : s1.ρ 19 = smpT+(τ*NC+code)*F := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lD.1, lt.1, lc.1, lN.1, lF.1,
      Int.toNat_natCast]
  have V : ∀ (σk : State), (∀ i, i ≠ 20 → σk.loc i = σ1.loc i) → ∀ {i v : ℕ}, s1.ρ i = v → i ≠ 20 →
      σk.loc i = (v : ℤ) := fun σk h i v hv hi => by rw [h i hi]; exact SP hv
  have hcd1 : IMeets lim P acd (d+1) [(g : ℤ), τ, code, dg] σ1.mem r1 Tcd (fun _ μ1 r2 => Pcd μ1 r2) := by
    rw [hm1]; exact hcd r1 hrr
  refine IEnds.callI hcd1 (.cons (IPR.var (SP g0)) (.cons (IPR.var (SP g16)) (.cons (IPR.var (SP g17))
    (.cons (IPR.var (SP g3)) .nil)))) hd (by simp [Expr.cost]; omega)
    fun ret μ1 r2 hR σ2 h2 hoth2 hm2 => ?_
  have V2 : ∀ {i v : ℕ}, s1.ρ i = v → i ≠ 20 → σ2.loc i = (v : ℤ) := fun h hi => V σ2 hoth2 h hi
  have hcx1 : IMeets lim P acx (d+1) [(g : ℤ), τ, code, dg, us, sc, F, ((3*L+14 : ℕ) : ℤ)] σ2.mem r2 Tcx
      (fun _ μ2 r3 => Pcx μ2 r3) := by rw [hm2]; exact hcx μ1 r2 hR
  refine IEnds.callI hcx1 (.cons (IPR.var (V2 g0 (by omega))) (.cons (IPR.var (V2 g16 (by omega)))
    (.cons (IPR.var (V2 g17 (by omega))) (.cons (IPR.var (V2 g3 (by omega))) (.cons (IPR.var (V2 g4 (by omega)))
    (.cons (IPR.var (V2 g5 (by omega))) (.cons (IPR.var (V2 g10 (by omega))) (.cons (IPR.var (V2 g18 (by omega)))
    .nil))))))))
    hd (by simp [Expr.cost]; omega) fun ret' μ2 r3 hR2 σ3 h3 hoth3 hm3 => ?_
  have V3 : ∀ {i v : ℕ}, s1.ρ i = v → i ≠ 20 → σ3.loc i = (v : ℤ) := fun h hi =>
    V σ3 (fun i hi => (hoth3 i hi).trans (hoth2 i hi)) h hi
  have hkl1 : IMeets lim P akl (d+1)
      [(us : ℤ), qa0, ((smpT+(τ*NC+code)*F : ℕ) : ℤ), dsc, kp0, ws, F, ((3*L+14 : ℕ) : ℤ), qs, keys,
        ((ws+(qs*4+8) : ℕ) : ℤ)]
      σ3.mem r3 Tkl Pkl := by rw [hm3]; exact hkl μ2 r3 hR2
  refine IEnds.callI hkl1 (.cons (IPR.var (V3 g4 (by omega))) (.cons (IPR.var (V3 g6 (by omega)))
    (.cons (IPR.var (V3 g19 (by omega))) (.cons (IPR.var (V3 g14 (by omega))) (.cons (IPR.var (V3 g15 (by omega)))
    (.cons (IPR.var (V3 g8 (by omega))) (.cons (IPR.var (V3 g10 (by omega))) (.cons (IPR.var (V3 g18 (by omega)))
    (.cons (IPR.var (V3 g7 (by omega))) (.cons (IPR.var (V3 g13 (by omega))) (.cons (IPR.var (V3 g21 (by omega)))
    .nil))))))))))) hd (by simp [Expr.cost]; omega) fun ret'' μ3 r4 hR3 σ4 h4 hoth4 hm4 => ?_
  obtain ⟨cnt, hret, hck, hac, hbc, hlv⟩ := hbr ret'' μ3 r4 hR3
  have V4 : ∀ {i v : ℕ}, s1.ρ i = v → i ≠ 20 → σ4.loc i = (v : ℤ) := fun h hi =>
    V σ4 (fun i hi => (hoth4 i hi).trans ((hoth3 i hi).trans (hoth2 i hi))) h hi
  have l20 : σ4.loc 20 = (cnt : ℤ) := by rw [h4, hret]
  have hcp := h2q3s_copy (lim := lim) (P := P) (d := d+0) (σ := σ4) (r := r4) (sr := 21) (dr := 9)
    (nr := 20) (jr := 22) (S := ws+(qs*4+8)) (D := a) (n := cnt) hS (V4 g21 (by omega))
    (V4 g9 (by omega)) l20 (by omega) (by omega) (by omega)
    (fun j hj => ⟨by omega, hlv j hj⟩) (Or.inr (by omega)) (by omega)
  refine IEnds.thenI (40*cnt+20) hcp (by simp [Expr.cost]; omega) ?_
  rintro σ5 r5 ⟨hl5, hmem5, hout5, hr5, hlv5⟩
  refine IEnds.setL (IPR.var ((hl5 20 (by omega)).trans l20)) (by simp [Expr.cost] <;> omega)
    fun σ6 h6 hoth6 hm6 => ?_
  rw [h6]
  refine ⟨μ3, r4, cnt, hret ▸ hR3, rfl, ?_, ?_, ?_, ?_⟩
  · intro j hj; rw [hm6, hmem5 j hj, hm4]
  · intro z hz; rw [hm6, hout5 z hz, hm4]
  · exact hr5
  · intro j hj; exact hlv5 j hj

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5RowLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the record loop (definitions)

`for t < len`: read the record number `s = M[rPtr+t]`, `rp = grp+5s`; call `rec` (abstract
postcondition `Rt`: the selected list of record `t`, at the current list pointer `a`); write
`[a, cnt]` at `aPtr+2t`; `a := a+cnt`. Registers: `0 g, 1 smpT, 2 grp, 3 dg, 4 us, 5 sc, 6 qa0,
7 qs, 8 ws, 9 aPtr, 10 a, 11 rPtr, 12 len`, `13 t, 14 s, 15 rp, 16 cnt, 17 ta`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

def nsrRowIter (ar : ℕ) : Stmt :=
  .set 14 (M (v 11 +' v 13)) ;; (.set 15 (v 2 +' (v 14 *' k 5)) ;;
  (.call ar [v 0, v 1, v 15, v 3, v 4, v 5, v 6, v 7, v 8, v 10] 16 ;;
  (.set 17 (v 9 +' (v 13 +' v 13)) ;;
  (.store (v 17) (v 10) ;; (.store (v 17 +' k 1) (v 16) ;; .set 10 (v 10 +' v 16))))))

def nsrRowBody (ar : ℕ) : Stmt := Stmt.for 13 (v 12) (nsrRowIter ar)

/-- The list offset of record `t`. -/
def nsrOff (a0 : ℕ) (cs : List ℕ) (t : ℕ) : ℕ := a0 + (cs.take t).sum

/-- The unchanged region of the row loop. -/
def NsrR0 (aPtr len a0 hiC w WS : ℕ) (b : ℕ) : Prop :=
  Outside aPtr (2*len) b ∧ Outside a0 (hiC-a0) b ∧ Outside w WS b

/-- The hypotheses of the record loop. -/
structure NsrRowH (lim : Limits) (P : Program) (d ar : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (g smpT grp dg us sc qa0 qs ws aPtr a0 rPtr len w WS hiC : ℕ) (sT kc Tr : ℕ → ℕ)
    (Rt : ℕ → ℕ → ℕ → (ℕ → ℤ) → Set ℤ → Prop) : Prop where
  std : Std lim
  hd : d < lim.depth
  hsz : aPtr+2*len ≤ lim.space ∧ rPtr+len ≤ lim.space ∧ len ≤ lim.space ∧ hiC ≤ lim.space
  hord : aPtr+2*len ≤ a0 ∧ a0+(∑ t ∈ Finset.range len, kc t) ≤ hiC ∧ hiC ≤ w
  hrp : ∀ t < len, grp+sT t*5 ≤ lim.space
  hs : ∀ t < len, μ (rPtr+t) = (sT t : ℤ) ∧ rPtr+t < lim.space ∧ ((rPtr+t : ℕ) : ℤ) ∈ r ∧
    NsrR0 aPtr len a0 hiC w WS (rPtr+t)
  hrec : ∀ t < len, ∀ a1 : ℕ, a0 ≤ a1 → a1+kc t ≤ hiC → ∀ (μ' : ℕ → ℤ) (r' : Set ℤ),
    SameOn (NsrR0 aPtr len a0 hiC w WS) μ μ' → r ⊆ r' →
    IMeets lim P ar (d+1) [(g : ℤ), smpT, ((grp+sT t*5 : ℕ) : ℤ), dg, us, sc, qa0, qs, ws, a1] μ' r'
      (Tr t) (fun ret μ'' r'' => ∃ cnt : ℕ, ret = (cnt : ℤ) ∧ cnt ≤ kc t ∧ Rt t a1 cnt μ'' r'' ∧
        SameOn (fun b => Outside w WS b ∧ Outside a1 cnt b) μ' μ'' ∧ r' ⊆ r'')
  hstab : ∀ t a1 cnt (μ1 μ2 : ℕ → ℤ) (r1 r2 : Set ℤ), Rt t a1 cnt μ1 r1 →
    SameOn (fun b => ¬ Outside a1 cnt b) μ1 μ2 → r1 ⊆ r2 → Rt t a1 cnt μ2 r2

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5RowIter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: one iteration of the record loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The loop invariant of the record loop. -/
def NsrRowInv (lim : Limits) (vals : List ℤ) (μ : ℕ → ℤ) (r : Set ℤ)
    (aPtr len a0 hiC w WS : ℕ) (kc : ℕ → ℕ) (Rt : ℕ → ℕ → ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (j : ℕ) (σ : State) (r1 : Set ℤ) : Prop :=
  (∀ i, i < 13 → i ≠ 10 → σ.loc i = frame vals i) ∧
  ∃ cs : List ℕ, cs.length = j ∧ σ.loc 10 = ((a0+cs.sum : ℕ) : ℤ) ∧
    (∀ t < j, cs.getD t 0 ≤ kc t) ∧ cs.sum ≤ ∑ t ∈ Finset.range j, kc t ∧
    SameOn (NsrR0 aPtr len a0 hiC w WS) μ σ.mem ∧ r ⊆ r1 ∧
    ∀ t < j, σ.mem (aPtr+2*t) = (nsrOff a0 cs t : ℤ) ∧ σ.mem (aPtr+2*t+1) = (cs.getD t 0 : ℤ) ∧
      ((aPtr+2*t : ℕ) : ℤ) ∈ r1 ∧ ((aPtr+2*t+1 : ℕ) : ℤ) ∈ r1 ∧
      Rt t (nsrOff a0 cs t) (cs.getD t 0) σ.mem r1

theorem nsr_off_append (a0 : ℕ) (cs : List ℕ) (c t : ℕ) (ht : t ≤ cs.length) :
    nsrOff a0 (cs ++ [c]) t = nsrOff a0 cs t := by
  unfold nsrOff; rw [List.take_append_of_le_length ht]

theorem nsr_getD_append (cs : List ℕ) (c t : ℕ) (ht : t < cs.length) :
    (cs ++ [c]).getD t 0 = cs.getD t 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left ht]

theorem nsr_getD_last (cs : List ℕ) (c : ℕ) : (cs ++ [c]).getD cs.length 0 = c := by
  simp [List.getD_eq_getElem?_getD]

theorem nsr_off_le (a0 : ℕ) (cs : List ℕ) (t : ℕ) (ht : t < cs.length) :
    nsrOff a0 cs t + cs.getD t 0 ≤ a0 + cs.sum := by
  unfold nsrOff
  have h1 : (cs.take (t+1)).sum = (cs.take t).sum + cs.getD t 0 := by
    rw [List.sum_take_succ _ _ ht]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  have h2 : (cs.take (t+1)).sum ≤ cs.sum := by
    conv_rhs => rw [← List.take_append_drop (t+1) cs]
    rw [List.sum_append]; omega
  omega

theorem nsr_off_len (a0 : ℕ) (cs : List ℕ) : nsrOff a0 cs cs.length = a0 + cs.sum := by
  simp [nsrOff]

theorem nsr_row_iter {lim : Limits} {P : Program} {d ar : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {g smpT grp dg us sc qa0 qs ws aPtr a0 rPtr len w WS hiC : ℕ} {sT kc Tr : ℕ → ℕ}
    {Rt : ℕ → ℕ → ℕ → (ℕ → ℤ) → Set ℤ → Prop}
    (H : NsrRowH lim P d ar μ r g smpT grp dg us sc qa0 qs ws aPtr a0 rPtr len w WS hiC sT kc Tr Rt)
    {vals : List ℤ} (hvals : vals = [(g : ℤ), smpT, grp, dg, us, sc, qa0, qs, ws, aPtr, a0, rPtr, len])
    {j : ℕ} (hjl : j < len) {σ : State} {r1 : Set ℤ} (hj : σ.loc 13 = j)
    (hI : NsrRowInv lim vals μ r aPtr len a0 hiC w WS kc Rt j σ r1) :
    IEnds lim P d (nsrRowIter ar) σ r1 (Tr j+150) fun σ' r' =>
      σ'.loc 13 = j ∧ NsrRowInv lim vals μ r aPtr len a0 hiC w WS kc Rt (j+1)
        { σ' with loc := Function.update σ'.loc 13 ((j : ℤ)+1) } r' := by
  obtain ⟨hreg, cs, hcl, h10, hcs, hsum, hso, hr, htab⟩ := hI
  have hS := H.std
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  obtain ⟨hA, hR, hL, hHi⟩ := H.hsz
  obtain ⟨ho1, ho2, ho3⟩ := H.hord
  have lv : ∀ (i : ℕ) (hi : i < 13) (hi' : i ≠ 10) (z : ℤ), frame vals i = z → σ.loc i = z :=
    fun i hi hi' z hz => by rw [hreg i hi hi', hz]
  have l2 := lv 2 (by omega) (by omega) grp (by rw [hvals]; simp [frame])
  have l11 := lv 11 (by omega) (by omega) rPtr (by rw [hvals]; simp [frame])
  have l9 := lv 9 (by omega) (by omega) aPtr (by rw [hvals]; simp [frame])
  obtain ⟨hm0, hz0, hl0, hR0⟩ := H.hs j hjl
  have hmj : σ.mem (rPtr+j) = (sT j : ℤ) := (hso _ hR0).trans hm0
  unfold nsrRowIter
  have e14 : IPR lim σ r1 (M (v 11 +' v 13)) (sT j : ℤ) :=
    IPR.load (IPR.addN (IPR.var l11) (IPR.var hj) (cS _ (by omega))) hz0 hmj (hr hl0)
  refine IEnds.setI e14 (by simp [Expr.cost]) fun σ1 h14 hoth1 hm1 => ?_
  have hrp := H.hrp j hjl
  have e15 : IPR lim σ1 r1 (v 2 +' (v 14 *' k 5)) ((grp+sT j*5 : ℕ) : ℤ) :=
    IPR.addN (IPR.var (by rw [hoth1 2 (by omega)]; exact l2))
      (IPR.mulN (IPR.var h14) (IPR.const (n := 5) (by omega)) (cS _ (by omega))) (cS _ (by omega))
  refine IEnds.setI e15 (by simp [Expr.cost]) fun σ2 h15 hoth2 hm2 => ?_
  have kk2 : ∀ y, y ≤ 13 → σ2.loc y = σ.loc y := fun y hy => by
    rw [hoth2 y (by omega), hoth1 y (by omega)]
  have lc2 : ∀ (i : ℕ) (hi : i < 13) (hi' : i ≠ 10) (z : ℤ), frame vals i = z → σ2.loc i = z :=
    fun i hi hi' z hz => by rw [kk2 i (by omega)]; exact lv i hi hi' z hz
  have l10 : σ2.loc 10 = ((a0+cs.sum : ℕ) : ℤ) := by rw [kk2 10 (by omega)]; exact h10
  have hm2' : σ2.mem = σ.mem := by rw [hm2, hm1]
  have hsj : ∑ t ∈ Finset.range (j+1), kc t ≤ ∑ t ∈ Finset.range len, kc t :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rw [Finset.sum_range_succ] at hsj
  have hak : a0+cs.sum+kc j ≤ hiC := by omega
  have hp := H.hrec j hjl (a0+cs.sum) (by omega) hak σ2.mem r1 (by rw [hm2']; exact hso) hr
  have hargs : List.Forall₂ (IPR lim σ2 r1) [v 0, v 1, v 15, v 3, v 4, v 5, v 6, v 7, v 8, v 10]
      [(g : ℤ), smpT, ((grp+sT j*5 : ℕ) : ℤ), dg, us, sc, qa0, qs, ws, ((a0+cs.sum : ℕ) : ℤ)] :=
    .cons (IPR.var (lc2 0 (by omega) (by omega) g (by rw [hvals]; simp [frame])))
    (.cons (IPR.var (lc2 1 (by omega) (by omega) smpT (by rw [hvals]; simp [frame])))
    (.cons (IPR.var h15)
    (.cons (IPR.var (lc2 3 (by omega) (by omega) dg (by rw [hvals]; simp [frame])))
    (.cons (IPR.var (lc2 4 (by omega) (by omega) us (by rw [hvals]; simp [frame])))
    (.cons (IPR.var (lc2 5 (by omega) (by omega) sc (by rw [hvals]; simp [frame])))
    (.cons (IPR.var (lc2 6 (by omega) (by omega) qa0 (by rw [hvals]; simp [frame])))
    (.cons (IPR.var (lc2 7 (by omega) (by omega) qs (by rw [hvals]; simp [frame])))
    (.cons (IPR.var (lc2 8 (by omega) (by omega) ws (by rw [hvals]; simp [frame])))
    (.cons (IPR.var l10) .nil)))))))))
  refine IEnds.callI hp hargs H.hd (by simp [Expr.cost]; omega)
    fun ret μ' r' hR σ3 h16 hoth3 hm3 => ?_
  obtain ⟨cnt, hret, hcnt, hRt, hsm, hrr⟩ := hR
  have kk3 : ∀ y, y ≤ 13 → σ3.loc y = σ.loc y := fun y hy => by
    rw [hoth3 y (by omega)]; exact kk2 y hy
  have l10' : σ3.loc 10 = ((a0+cs.sum : ℕ) : ℤ) := by rw [hoth3 10 (by omega)]; exact l10
  have l16 : σ3.loc 16 = (cnt : ℤ) := by rw [h16, hret]
  have l9' : σ3.loc 9 = aPtr := by rw [kk3 9 (by omega)]; exact l9
  have l13' : σ3.loc 13 = j := by rw [kk3 13 (by omega)]; exact hj
  have hta : IPR lim σ3 r' (v 9 +' (v 13 +' v 13)) ((aPtr+(j+j) : ℕ) : ℤ) :=
    IPR.addN (IPR.var l9') (IPR.addN (IPR.var l13') (IPR.var l13') (cS _ (by omega)))
      (cS _ (by omega))
  refine IEnds.setI hta (by simp [Expr.cost] <;> omega) fun σ4 h17 hoth4 hm4 => ?_
  have l10'' : σ4.loc 10 = ((a0+cs.sum : ℕ) : ℤ) := by rw [hoth4 10 (by omega)]; exact l10'
  have l16' : σ4.loc 16 = (cnt : ℤ) := by rw [hoth4 16 (by omega)]; exact l16
  have hlt1 : aPtr+(j+j) < lim.space := by omega
  refine IEnds.storeI (IPR.var h17) (IPR.var l10'') hlt1 (by simp [Expr.cost] <;> omega) fun σ5 h5l h5 h5o => ?_
  have hta5 : IPR lim σ5 (insert ((aPtr+(j+j) : ℕ) : ℤ) r') (v 17 +' k 1) ((aPtr+(j+j)+1 : ℕ) : ℤ) :=
    IPR.addN (IPR.var (by rw [h5l]; exact h17)) (IPR.const (n := 1) (by omega)) (cS _ (by omega))
  have hlt2 : aPtr+(j+j)+1 < lim.space := by omega
  have he6 : IPR lim σ5 (insert ((aPtr+(j+j) : ℕ) : ℤ) r') (v 16) (cnt : ℤ) :=
    IPR.var (by rw [h5l]; exact l16')
  refine IEnds.storeI hta5 he6 hlt2 (by simp [Expr.cost] <;> omega)
    fun σ6 h6l h6 h6o => ?_
  have a10 : IPR lim σ6 (insert ((aPtr+(j+j)+1 : ℕ) : ℤ) (insert ((aPtr+(j+j) : ℕ) : ℤ) r'))
      (v 10 +' v 16) ((a0+cs.sum+cnt : ℕ) : ℤ) :=
    IPR.addN (IPR.var (by rw [h6l, h5l]; exact l10'')) (IPR.var (by rw [h6l, h5l]; exact l16'))
      (cS _ (by omega))
  refine IEnds.setL a10 (by simp [Expr.cost] <;> omega) fun σ7 h7 hoth7 hm7 => ?_
  have hmem7 : ∀ b, b ≠ aPtr+(j+j)+1 → b ≠ aPtr+(j+j) → σ7.mem b = μ' b := fun b h1 h2 => by
    rw [hm7, h6o b h1, h5o b h2, hm4, hm3]
  have hmu : ∀ b, Outside w WS b → Outside (a0+cs.sum) cnt b → μ' b = σ.mem b := fun b h1 h2 =>
    (hsm b ⟨h1, h2⟩).trans (by rw [hm2'])
  have loc7 : ∀ y, y ≠ 10 → y ≠ 17 → σ7.loc y = σ3.loc y := fun y h1 h2 => by
    rw [hoth7 y h1, h6l, h5l, hoth4 y h2]
  have hl7 : σ7.loc 13 = j := by rw [loc7 13 (by omega) (by omega)]; exact l13'
  have hsub : r1 ⊆ insert ((aPtr+(j+j)+1 : ℕ) : ℤ) (insert ((aPtr+(j+j) : ℕ) : ℤ) r') :=
    hrr.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
  have hsub' : r' ⊆ insert ((aPtr+(j+j)+1 : ℕ) : ℤ) (insert ((aPtr+(j+j) : ℕ) : ℤ) r') :=
    (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  refine ⟨hl7, fun i hi hi' => ?_, cs ++ [cnt], by simp [hcl], ?_, ?_, ?_, ?_, hr.trans hsub, ?_⟩
  · simp only [Function.update_apply, if_neg (by omega : i ≠ 13)]
    rw [loc7 i hi' (by omega), kk3 i (by omega)]; exact hreg i hi hi'
  · simp only [Function.update_apply, if_neg (by omega : (10:ℕ) ≠ 13)]
    rw [h7]; simp; ring
  · intro t ht
    by_cases htj : t < j
    · rw [nsr_getD_append cs cnt t (by omega)]; exact hcs t htj
    · have : t = j := by omega
      subst this; rw [← hcl, nsr_getD_last]; rw [hcl]; exact hcnt
  · simp [Finset.sum_range_succ]; omega
  · intro b hb
    simp only []
    have hb1 : b ≠ aPtr+(j+j)+1 := by rcases hb.1 with h | h <;> omega
    have hb2 : b ≠ aPtr+(j+j) := by rcases hb.1 with h | h <;> omega
    rw [hmem7 b hb1 hb2]
    have hb3 : Outside (a0+cs.sum) cnt b := by
      rcases hb.2.1 with h | h
      · left; omega
      · right; omega
    rw [hmu b hb.2.2 hb3]; exact hso b hb
  · intro t ht
    by_cases htj : t < j
    · obtain ⟨e1, e2, e3, e4, e5⟩ := htab t htj
      have hoff : nsrOff a0 (cs ++ [cnt]) t = nsrOff a0 cs t := nsr_off_append a0 cs cnt t (by omega)
      have hg : (cs ++ [cnt]).getD t 0 = cs.getD t 0 := nsr_getD_append cs cnt t (by omega)
      rw [hoff, hg]
      have b1 : aPtr+2*t ≠ aPtr+(j+j)+1 := by omega
      have b2 : aPtr+2*t ≠ aPtr+(j+j) := by omega
      have b3 : aPtr+2*t+1 ≠ aPtr+(j+j)+1 := by omega
      have b4 : aPtr+2*t+1 ≠ aPtr+(j+j) := by omega
      refine ⟨?_, ?_, hsub ?_, hsub ?_, ?_⟩
      · show σ7.mem (aPtr+2*t) = _
        rw [hmem7 _ b1 b2, hmu _ (Or.inl (by omega)) (Or.inl (by omega))]; exact e1
      · show σ7.mem (aPtr+2*t+1) = _
        rw [hmem7 _ b3 b4, hmu _ (Or.inl (by omega)) (Or.inl (by omega))]; exact e2
      · exact e3
      · exact e4
      · refine H.hstab t (nsrOff a0 cs t) (cs.getD t 0) σ.mem σ7.mem r1 _ e5 ?_ hsub
        intro b hb
        have hb' : ¬ (b < nsrOff a0 cs t ∨ nsrOff a0 cs t + cs.getD t 0 ≤ b) := hb
        push_neg at hb'
        have hle := nsr_off_le a0 cs t (by omega)
        have hge : a0 ≤ nsrOff a0 cs t := by unfold nsrOff; omega
        show σ7.mem b = σ.mem b
        rw [hmem7 b (by omega) (by omega), hmu b (Or.inl (by omega)) (Or.inl (by omega))]
    · have htj' : t = j := by omega
      subst htj'
      have hoffj : nsrOff a0 (cs ++ [cnt]) t = a0+cs.sum := by
        rw [nsr_off_append a0 cs cnt t (by omega), ← hcl, nsr_off_len]
      have hgj : (cs ++ [cnt]).getD t 0 = cnt := by rw [← hcl]; exact nsr_getD_last cs cnt
      have et : aPtr+2*t = aPtr+(t+t) := by ring
      rw [hoffj, hgj]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · show σ7.mem (aPtr+2*t) = _
        rw [hm7, h6o _ (by omega), et, h5]
      · show σ7.mem (aPtr+2*t+1) = _
        rw [hm7, show aPtr+2*t+1 = aPtr+(t+t)+1 by ring, h6]
      · rw [et]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rw [show aPtr+2*t+1 = aPtr+(t+t)+1 by ring]; exact Set.mem_insert _ _
      · refine H.hstab t (a0+cs.sum) cnt μ' σ7.mem r' _ hRt ?_ hsub'
        intro b hb
        have hb' : ¬ (b < a0+cs.sum ∨ a0+cs.sum+cnt ≤ b) := hb
        push_neg at hb'
        show σ7.mem b = μ' b
        exact hmem7 b (by omega) (by omega)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5RowRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the record loop as an `IEnds`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The record loop appends the selected lists and writes the slot table. -/
theorem nsr_row_loop {lim : Limits} {P : Program} {d ar : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {g smpT grp dg us sc qa0 qs ws aPtr a0 rPtr len w WS hiC : ℕ} {sT kc Tr : ℕ → ℕ}
    {Rt : ℕ → ℕ → ℕ → (ℕ → ℤ) → Set ℤ → Prop}
    (H : NsrRowH lim P d ar μ r g smpT grp dg us sc qa0 qs ws aPtr a0 rPtr len w WS hiC sT kc Tr Rt)
    {vals : List ℤ} (hvals : vals = [(g : ℤ), smpT, grp, dg, us, sc, qa0, qs, ws, aPtr, a0, rPtr, len])
    {σ : State} (hσ : ∀ i, i < 13 → σ.loc i = frame vals i) (hm : σ.mem = μ)
    {T : ℕ} (hT : (∑ j ∈ Finset.range len, (1+(Tr j+150)+7))+1+5 ≤ T) :
    IEnds lim P d (nsrRowBody ar) σ r T fun σ' r' =>
      NsrRowInv lim vals μ r aPtr len a0 hiC w WS kc Rt len σ' r' := by
  have hS := H.std
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hlen : (len : ℤ) ≤ lim.word := cS len H.hsz.2.2.1
  unfold nsrRowBody
  refine IEnds.forVar (NsrRowInv lim vals μ r aPtr len a0 hiC w WS kc Rt) len (fun j => Tr j+150)
    ?_ ?_ ?_ ?_ hlen (by simp [Expr.cost]; omega)
  · refine ⟨fun i hi hi' => ?_, [], rfl, ?_, fun t ht => absurd ht (by omega), by simp,
      fun b _ => by rw [hm], subset_rfl, fun t ht => absurd ht (by omega)⟩
    · simp only [Function.update_apply, if_neg (by omega : i ≠ 13)]; exact hσ i hi
    · simp only [Function.update_apply, if_neg (by omega : (10:ℕ) ≠ 13)]
      rw [hσ 10 (by omega), hvals]; simp [frame]
  · intro j σ' r' hj hl hI
    exact nsr_row_iter H hvals hj hl hI
  · intro σ' r' _ hI; exact hI
  · intro j σ' r' hj hl hI
    have := hI.1 12 (by omega) (by omega)
    exact IPR.var (by rw [this, hvals]; simp [frame])

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5Head` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the procedures `rows` and `row`

`rows(g, smpT, grp, dg, us, sc, qa0, qs, ws, aPtr, a, rPtr, len)`: the record loop, returns `a'`.
`row(r1, g, z, aPtr, a, w)`: loads the layout (`r0, rOff, grp, rd, dd, sites, smpT, F, L`, the
record list of `z`), computes the workspace layout, calls `qloop`, then `rows`.
Workspace order: the unit query data `[w, dg)` (`qa0 = w`, `qs = 2·sites` each), the digits
`[dg, us)`, the contexts `[us, sc)`, the `ctx` scratch `[sc, ws)`, the `utest` scratch from `ws`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5 Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp

noncomputable section

def nsrRowsBody (ar : ℕ) : Stmt := nsrRowBody ar ;; .set 0 (v 10)

/-- The result of the record loop: the list end, the lists and the slot table. -/
def NsrRowPost (μ : ℕ → ℤ) (r : Set ℤ) (aPtr len a0 hiC w WS : ℕ) (kc : ℕ → ℕ)
    (Rt : ℕ → ℕ → ℕ → (ℕ → ℤ) → Set ℤ → Prop) (ret : ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  ∃ cs : List ℕ, cs.length = len ∧ ret = ((a0+cs.sum : ℕ) : ℤ) ∧ (∀ t < len, cs.getD t 0 ≤ kc t) ∧
    cs.sum ≤ ∑ t ∈ Finset.range len, kc t ∧ SameOn (NsrR0 aPtr len a0 hiC w WS) μ μ' ∧ r ⊆ r' ∧
    ∀ t < len, μ' (aPtr+2*t) = (nsrOff a0 cs t : ℤ) ∧ μ' (aPtr+2*t+1) = (cs.getD t 0 : ℤ) ∧
      ((aPtr+2*t : ℕ) : ℤ) ∈ r' ∧ ((aPtr+2*t+1 : ℕ) : ℤ) ∈ r' ∧
      Rt t (nsrOff a0 cs t) (cs.getD t 0) μ' r'

/-- `rows` returns the list end. -/
theorem nsr_rows_meets {lim : Limits} {P : Program} {d ar pb : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {g smpT grp dg us sc qa0 qs ws aPtr a0 rPtr len w WS hiC : ℕ} {sT kc Tr : ℕ → ℕ}
    {Rt : ℕ → ℕ → ℕ → (ℕ → ℤ) → Set ℤ → Prop}
    (H : NsrRowH lim P d ar μ r g smpT grp dg us sc qa0 qs ws aPtr a0 rPtr len w WS hiC sT kc Tr Rt)
    (hP : P[pb]? = some (nsrRowsBody ar))
    {T : ℕ} (hT : (∑ j ∈ Finset.range len, (1+(Tr j+150)+7))+1+5+5 ≤ T) :
    IMeets lim P pb d [(g : ℤ), smpT, grp, dg, us, sc, qa0, qs, ws, aPtr, a0, rPtr, len] μ r T
      (NsrRowPost μ r aPtr len a0 hiC w WS kc Rt) := by
  refine IMeets.of_body hP ?_
  unfold nsrRowsBody
  refine IEnds.thenI ((∑ j ∈ Finset.range len, (1+(Tr j+150)+7))+1+5)
    (Q₁ := fun σ' r' => NsrRowInv lim [(g : ℤ), smpT, grp, dg, us, sc, qa0, qs, ws, aPtr, a0, rPtr, len]
      μ r aPtr len a0 hiC w WS kc Rt len σ' r')
    (nsr_row_loop H rfl (fun i hi => rfl) rfl (by omega)) (by omega) ?_
  rintro σ2 r2 ⟨hreg, cs, hcl, h10, hcs, hsum, hso, hr, htab⟩
  refine IEnds.setL (IPR.var h10) (by simp [Expr.cost]; omega) fun σ3 h3 hoth3 hm3 => ?_
  refine ⟨cs, hcl, h3, hcs, hsum, ?_, hr, ?_⟩
  · rw [hm3]; exact hso
  · rw [hm3]; exact htab

def nsrRowPre : List Sm :=
  [.ld 6 (v 0 +' k 1), .ld 7 (v 0 +' k 4), .ld 8 (v 0 +' k 5),
   .ld 9 (v 6 +' k 1), .ld 10 (v 9 +' k 2), .ld 11 (v 10),
   .ld 12 (v 6 +' k 6), .ld 13 (v 1 +' k 1), .ld 14 (v 1 +' k 2),
   .ld 15 (v 7 +' (v 2 +' v 2)), .ld 16 ((v 7 +' (v 2 +' v 2)) +' k 1),
   .set 17 (v 11 +' v 11), .set 18 (v 5 +' (v 13 *' v 17)),
   .set 19 (v 18 +' (v 13 *' (v 14 +' k 1))),
   .set 20 ((v 14 *' k 3) +' k 14), .set 21 (v 19 +' (v 13 *' v 20)),
   .set 22 (v 21 +' ((v 11 +' v 14) +' k 8))]

def nsrRowBodyA (aq ab : ℕ) : Stmt :=
  smStmt nsrRowPre ;;
  (.call aq [v 0, v 2, v 5, v 17, v 13] 23 ;;
  (.call ab [v 1, v 12, v 8, v 18, v 19, v 21, v 5, v 17, v 22, v 3, v 4, v 15, v 16] 23 ;;
  .set 0 (v 23)))

theorem nsr_row_meets {lim : Limits} {P : Program} {d aq ab pa : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {r1 g z aPtr a w r0 rOff grp rd dd sites smpT F L rPtr len : ℕ} {Tq TB T : ℕ}
    {Pq : (ℕ → ℤ) → Set ℤ → Prop} {Pb : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hS : Std lim) (hd : d < lim.depth) (hP : P[pa]? = some (nsrRowBodyA aq ab))
    (l1 : NsrLd0 lim μ r (r1+1) r0) (l2 : NsrLd0 lim μ r (r1+4) rOff) (l3 : NsrLd0 lim μ r (r1+5) grp)
    (l4 : NsrLd0 lim μ r (r0+1) rd) (l5 : NsrLd0 lim μ r (rd+2) dd) (l6 : NsrLd0 lim μ r dd sites)
    (l7 : NsrLd0 lim μ r (r0+6) smpT) (l8 : NsrLd0 lim μ r (g+1) F) (l9 : NsrLd0 lim μ r (g+2) L)
    (l10 : NsrLd0 lim μ r (rOff+(z+z)) rPtr) (l11 : NsrLd0 lim μ r (rOff+(z+z)+1) len)
    (hss : sites+sites ≤ lim.space) (hLs : L*3+14 ≤ lim.space)
    (hws : w + F*(sites+sites) + F*(L+1) + F*(L*3+14) + ((sites+L)+8) ≤ lim.space)
    (hq : ∀ r1', r ⊆ r1' → IMeets lim P aq (d+1) [(r1 : ℤ), z, w, ((sites+sites : ℕ) : ℤ), F] μ r1' Tq
      (fun _ μ1 r2 => Pq μ1 r2))
    (hB : ∀ μ1 r2, Pq μ1 r2 → IMeets lim P ab (d+1)
      [(g : ℤ), smpT, grp, ((w + F*(sites+sites) : ℕ) : ℤ), ((w + F*(sites+sites) + F*(L+1) : ℕ) : ℤ),
       ((w + F*(sites+sites) + F*(L+1) + F*(L*3+14) : ℕ) : ℤ), w, ((sites+sites : ℕ) : ℤ),
       ((w + F*(sites+sites) + F*(L+1) + F*(L*3+14) + ((sites+L)+8) : ℕ) : ℤ), aPtr, a, rPtr, len]
      μ1 r2 TB Pb)
    (hT : Tq+TB+300 ≤ T) :
    IMeets lim P pa d [(r1 : ℤ), g, z, aPtr, a, w] μ r T (fun ret μ' r' => Pb ret μ' r') := by
  have hsw := hS.space_le
  have hc100 := hS.const_le
  set B : ℕ := lim.word.toNat with hBdef
  have hB' : (B : ℤ) = lim.word := by rw [hBdef, Int.toNat_of_nonneg (by omega)]
  set vl : List ℕ := [r1, g, z, aPtr, a, w] with hvl
  set s0 : SlSt := ⟨fun i => vl.getD i 0, μ, r⟩ with hs0
  have hfr : (⟨frame (vl.map (fun z : ℕ => (z : ℤ))), μ⟩ : State) = s0.σ := by
    simp only [SlSt.σ, State.mk.injEq, and_true]
    exact ⟨funext fun i => nsr_frame_nat vl i, rfl⟩
  have hBy : ∀ y : ℕ, y ≤ lim.space → y ≤ B := fun y hy => by omega
  have m1 : (r1 : ℤ)+1 ∈ r := by exact_mod_cast l1.2.2
  have m2 : (r1 : ℤ)+4 ∈ r := by exact_mod_cast l2.2.2
  have m3 : (r1 : ℤ)+5 ∈ r := by exact_mod_cast l3.2.2
  have m4 : (r0 : ℤ)+1 ∈ r := by exact_mod_cast l4.2.2
  have m5 : (rd : ℤ)+2 ∈ r := by exact_mod_cast l5.2.2
  have m6 : (dd : ℤ) ∈ r := by exact_mod_cast l6.2.2
  have m7 : (r0 : ℤ)+6 ∈ r := by exact_mod_cast l7.2.2
  have m8 : (g : ℤ)+1 ∈ r := by exact_mod_cast l8.2.2
  have m9 : (g : ℤ)+2 ∈ r := by exact_mod_cast l9.2.2
  have m10 : (rOff : ℤ)+((z : ℤ)+z) ∈ r := by have := l10.2.2; push_cast at this; exact this
  have m11 : (rOff : ℤ)+((z : ℤ)+z)+1 ∈ r := by have := l11.2.2; push_cast at this; exact this
  have hok : smOk nsrEnv0 lim P d B nsrRowPre s0 := by
    simp [smOk, Sm.ok, nsrRowPre, Sm.step, slEv, slRok, hs0, hvl, Function.update_apply,
      l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast,
      m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11]
    have := l1.2.1; have := l2.2.1; have := l3.2.1; have := l4.2.1; have := l5.2.1; have := l6.2.1
    have := l7.2.1; have := l8.2.1; have := l9.2.1; have := l10.2.1; have := l11.2.1
    and_intros <;> first | omega | (apply hBy; omega)
  have hall : ∀ y, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy => le_trans (by exact_mod_cast hy) hsw
  refine IMeets.of_body hP ?_
  have hvv : [(r1 : ℤ), g, z, aPtr, a, w] = vl.map (fun z : ℕ => (z : ℤ)) := by simp [hvl]
  rw [hvv, hfr]
  unfold nsrRowBodyA
  have hcost : smCost nsrEnv0 nsrRowPre s0 ≤ 250 := by
    simp [smCost, Sm.cost, nsrRowPre, Expr.cost, Sm.step]
  refine IEnds.thenI (smCost nsrEnv0 nsrRowPre s0)
    (smIEnds nsrEnv0 (by rw [hB']) nsrRowPre s0 r subset_rfl hok) (by omega) ?_
  rintro σ1 r1' ⟨hσ1, hr1⟩
  set s1 := smRun nsrEnv0 nsrRowPre s0 with hs1
  have L1 : ∀ i, σ1.loc i = ((s1.ρ i : ℕ) : ℤ) := fun i => by rw [hσ1]; rfl
  have hm1 : σ1.mem = μ := by
    rw [hσ1]; simp [SlSt.σ, hs1, smRun, nsrRowPre, Sm.step, hs0]
  have hrr : r ⊆ r1' := by
    have : s1.r = r := by simp [hs1, smRun, nsrRowPre, Sm.step, hs0]
    rw [← this]; exact hr1
  have SP : ∀ {i v : ℕ}, (s1.ρ i = v) → σ1.loc i = (v : ℤ) := fun h => by rw [L1, h]
  have g0 : s1.ρ 0 = r1 := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g1 : s1.ρ 1 = g := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g2 : s1.ρ 2 = z := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g3 : s1.ρ 3 = aPtr := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g4 : s1.ρ 4 = a := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g5 : s1.ρ 5 = w := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g8 : s1.ρ 8 = grp := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g12 : s1.ρ 12 = smpT := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g13 : s1.ρ 13 = F := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g15 : s1.ρ 15 = rPtr := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g16 : s1.ρ 16 = len := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g17 : s1.ρ 17 = sites+sites := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g18 : s1.ρ 18 = w + F*(sites+sites) := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g19 : s1.ρ 19 = w + F*(sites+sites) + F*(L+1) := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g21 : s1.ρ 21 = w + F*(sites+sites) + F*(L+1) + F*(L*3+14) := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g22 : s1.ρ 22 = w + F*(sites+sites) + F*(L+1) + F*(L*3+14) + ((sites+L)+8) := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have V : ∀ (σk : State), (∀ i, i ≠ 23 → σk.loc i = σ1.loc i) → ∀ {i v : ℕ}, s1.ρ i = v → i ≠ 23 →
      σk.loc i = (v : ℤ) := fun σk h i v hv hi => by rw [h i hi]; exact SP hv
  have hq1 : IMeets lim P aq (d+1) [(r1 : ℤ), z, w, ((sites+sites : ℕ) : ℤ), F] σ1.mem r1'
      Tq (fun _ μ1 r2 => Pq μ1 r2) := by rw [hm1]; exact hq r1' hrr
  refine IEnds.callI hq1 (.cons (IPR.var (SP g0)) (.cons (IPR.var (SP g2)) (.cons (IPR.var (SP g5))
    (.cons (IPR.var (SP g17)) (.cons (IPR.var (SP g13)) .nil))))) hd (by simp [Expr.cost]; omega)
    fun ret μ1 r2 hR σ2 h2 hoth2 hm2 => ?_
  have V2 : ∀ {i v : ℕ}, s1.ρ i = v → i ≠ 23 → σ2.loc i = (v : ℤ) := fun h hi => V σ2 hoth2 h hi
  have hB1 : IMeets lim P ab (d+1)
      [(g : ℤ), smpT, grp, ((w + F*(sites+sites) : ℕ) : ℤ), ((w + F*(sites+sites) + F*(L+1) : ℕ) : ℤ),
       ((w + F*(sites+sites) + F*(L+1) + F*(L*3+14) : ℕ) : ℤ), w, ((sites+sites : ℕ) : ℤ),
       ((w + F*(sites+sites) + F*(L+1) + F*(L*3+14) + ((sites+L)+8) : ℕ) : ℤ), aPtr, a, rPtr, len]
      σ2.mem r2 TB Pb := by rw [hm2]; exact hB μ1 r2 hR
  refine IEnds.callI hB1 (.cons (IPR.var (V2 g1 (by omega))) (.cons (IPR.var (V2 g12 (by omega)))
    (.cons (IPR.var (V2 g8 (by omega))) (.cons (IPR.var (V2 g18 (by omega)))
    (.cons (IPR.var (V2 g19 (by omega))) (.cons (IPR.var (V2 g21 (by omega)))
    (.cons (IPR.var (V2 g5 (by omega))) (.cons (IPR.var (V2 g17 (by omega)))
    (.cons (IPR.var (V2 g22 (by omega))) (.cons (IPR.var (V2 g3 (by omega)))
    (.cons (IPR.var (V2 g4 (by omega))) (.cons (IPR.var (V2 g15 (by omega)))
    (.cons (IPR.var (V2 g16 (by omega))) .nil)))))))))))))
    hd (by simp [Expr.cost]; omega) fun ret' μ2 r3 hR2 σ3 h3 hoth3 hm3 => ?_
  refine IEnds.setL (IPR.var h3) (by simp [Expr.cost]; omega) fun σ4 h4 hoth4 hm4 => ?_
  rw [h4, hm4, hm3]
  exact hR2

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5Ctx` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the procedure `ctxloop`

`ctxloop(g, τ, code, dg, us, sc, F, cw)`: for every unit `f < F` call the samples `ctx`
(absolute entry `ac`) with `u = us+f*cw` and scratch `sc`. The `ctx` calls are the abstract
hypothesis `hC` (instantiated by the row from `H2Q3SClassSpec`). Each call writes only its own
block and `[sc, sc+W)`, and leaves a fact `Qc f` (the context at its block) that persists.
Registers: `0..7` the arguments, `8` the loop variable, `9` the call result.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

def nsrCtxArgs : List Expr := [v 0, v 1, v 2, v 8, v 4 +' (v 8 *' v 7), v 5, v 3]

def nsrCtxBody (ac : ℕ) : Stmt :=
  Stmt.for 8 (v 6) (.call ac nsrCtxArgs 9) ;; .set 0 (k 0)

/-- `ctxloop` meets its specification. -/
theorem nsr_ctxloop_meets {lim : Limits} {P : Program} {d ac pc : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {g τ code dg us sc F cw W : ℕ} {Tc : ℕ → ℕ} {Qc : ℕ → (ℕ → ℤ) → Set ℤ → Prop} {T : ℕ}
    (hS : Std lim) (hd : d < lim.depth) (hP : P[pc]? = some (nsrCtxBody ac))
    (hg : g ≤ lim.space) (hτ : τ ≤ lim.space) (hcode : (code : ℤ) ≤ lim.word) (hdg : dg ≤ lim.space)
    (hsc : sc ≤ lim.space) (hsz : us+F*cw ≤ lim.space) (hF : F ≤ lim.space) (hcw : cw ≤ lim.space)
    (hC : ∀ f < F, ∀ (μ' : ℕ → ℤ) (r' : Set ℤ),
      SameOn (fun b => Outside us (f*cw) b ∧ Outside sc W b) μ μ' → r ⊆ r' →
      IMeets lim P ac (d+1) [(g : ℤ), τ, code, f, ((us+f*cw : ℕ) : ℤ), sc, dg] μ' r' (Tc f)
        (fun _ μ'' r'' => SameOn (fun b => Outside (us+f*cw) cw b ∧ Outside sc W b) μ' μ'' ∧
          r' ⊆ r'' ∧ Qc f μ'' r''))
    (hstab : ∀ f j, f < j → j < F → ∀ (μ1 μ2 : ℕ → ℤ) (r1 r2 : Set ℤ), Qc f μ1 r1 →
      SameOn (fun b => Outside (us+j*cw) cw b ∧ Outside sc W b) μ1 μ2 → r1 ⊆ r2 → Qc f μ2 r2)
    (hT : (∑ f ∈ Finset.range F, (Tc f+40))+20 ≤ T) :
    IMeets lim P pc d [(g : ℤ), τ, code, dg, us, sc, F, cw] μ r T
      (fun _ μ' r' => SameOn (fun b => Outside us (F*cw) b ∧ Outside sc W b) μ μ' ∧ r ⊆ r' ∧
        ∀ f < F, Qc f μ' r') := by
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  set vals : List ℤ := [(g : ℤ), τ, code, dg, us, sc, F, cw] with hvals
  refine IMeets.of_body hP ?_
  unfold nsrCtxBody
  refine IEnds.thenI (∑ f ∈ Finset.range F, (Tc f+40)+10)
    (Q₁ := fun σ' r' => σ'.loc 8 = (F : ℤ) ∧ NsrCLInv lim 8 ⟨frame vals, μ⟩
      (fun j b => Outside us (j*cw) b ∧ Outside sc W b)
      (fun f μ'' r'' => Qc f μ'' r'') r F σ' r') ?_ (by omega) ?_
  · refine nsr_callloop (d := d) (as := ac) (fv := 8) (rr := 9) (bnd := 6) (K := 8) (n := F)
      (vs := fun j => [(g : ℤ), τ, code, j, ((us+j*cw : ℕ) : ℤ), sc, dg])
      (Tj := Tc) (Q := Qc) (Fr := fun j b => Outside us (j*cw) b ∧ Outside sc W b) (Out := fun j b => Outside (us+j*cw) cw b ∧ Outside sc W b)
      hd (by omega) (by omega) (by omega) (by omega) (cS F hF) (by simp [vals, frame]) ?_ ?_ ?_ ?_ ?_ ?_
    · intro j σ' r1 hj hreg hl
      have lq : ∀ i, i < 8 → ∀ z : ℤ, frame vals i = z → σ'.loc i = z := fun i hi z hz => by
        rw [hreg i hi]; exact hz
      have hjc : j*cw ≤ F*cw := Nat.mul_le_mul_right _ hj.le
      have e5 : IPR lim σ' r1 (v 4 +' (v 8 *' v 7)) ((us+j*cw : ℕ) : ℤ) :=
        IPR.addN (IPR.var (lq 4 (by omega) us (by simp [vals, frame])))
          (IPR.mulN (IPR.var hl) (IPR.var (lq 7 (by omega) cw (by simp [vals, frame])))
            (cS _ (by nlinarith))) (cS _ (by omega))
      exact .cons (IPR.var (lq 0 (by omega) g (by simp [vals, frame])))
        (.cons (IPR.var (lq 1 (by omega) τ (by simp [vals, frame])))
        (.cons (IPR.var (lq 2 (by omega) code (by simp [vals, frame])))
        (.cons (IPR.var hl) (.cons e5
        (.cons (IPR.var (lq 5 (by omega) sc (by simp [vals, frame])))
        (.cons (IPR.var (lq 3 (by omega) dg (by simp [vals, frame]))) .nil))))))
    · intro j hj b hb
      obtain ⟨h1, h2⟩ := hb
      refine ⟨⟨?_, h2⟩, ⟨?_, h2⟩⟩
      · rcases h1 with h | h
        · left; nlinarith
        · right; nlinarith
      · rcases h1 with h | h
        · left; nlinarith
        · right; nlinarith
    · exact fun j hj μ' r' h hr => hC j hj μ' r' h hr
    · exact fun f j hfj hj => hstab f j hfj hj
    · intro σ' r' hl hI; exact ⟨hl, hI⟩
    · have hc : (nsrCtxArgs.map Expr.cost).sum ≤ 30 := by simp [nsrCtxArgs, Expr.cost]
      have : ∑ j ∈ Finset.range F, (1+((nsrCtxArgs.map Expr.cost).sum+2+Tc j)+7) ≤
          ∑ j ∈ Finset.range F, (Tc j+40) :=
        Finset.sum_le_sum fun j _ => by omega
      simp [Expr.cost]; omega
  · intro σ2 r2 ⟨h8, hI⟩
    refine IEnds.setL (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]; omega) fun σ3 h3 hoth3 hm3 => ?_
    obtain ⟨hreg, hso, hr, hq⟩ := hI
    rw [hm3]
    exact ⟨hso, hr, hq⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5Qloop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the procedure `qloop`

`qloop(r1, z, qa0, qs, F)`: for every unit `f < F` call `qunit(r1, z, f, qa0+f*qs)` (absolute
entry `aq`, abstract hypothesis `hQ`, instantiated from `H2Q3NQunitSpec`). Each call writes its
own block `[qa0+f*qs, +qs)` and leaves a persistent fact `Qq f`.
Registers: `0..4` the arguments, `5` the loop variable, `6` the call result.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

def nsrQArgs : List Expr := [v 0, v 1, v 5, v 2 +' (v 5 *' v 3)]

def nsrQBody (aq : ℕ) : Stmt :=
  Stmt.for 5 (v 4) (.call aq nsrQArgs 6) ;; .set 0 (k 0)

/-- `qloop` meets its specification. -/
theorem nsr_qloop_meets {lim : Limits} {P : Program} {d aq pq : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {r1 z qa0 qs F : ℕ} {Tq : ℕ → ℕ} {Qq : ℕ → (ℕ → ℤ) → Set ℤ → Prop} {T : ℕ}
    (hS : Std lim) (hd : d < lim.depth) (hP : P[pq]? = some (nsrQBody aq))
    (hr1 : r1 ≤ lim.space) (hz : z ≤ lim.space) (hsz : qa0+F*qs ≤ lim.space)
    (hF : F ≤ lim.space) (hqs : qs ≤ lim.space)
    (hQ : ∀ f < F, ∀ (μ' : ℕ → ℤ) (r' : Set ℤ),
      SameOn (fun b => Outside qa0 (f*qs) b) μ μ' → r ⊆ r' →
      IMeets lim P aq (d+1) [(r1 : ℤ), z, f, ((qa0+f*qs : ℕ) : ℤ)] μ' r' (Tq f)
        (fun _ μ'' r'' => SameOn (fun b => Outside (qa0+f*qs) qs b) μ' μ'' ∧
          r' ⊆ r'' ∧ Qq f μ'' r''))
    (hstab : ∀ f j, f < j → j < F → ∀ (μ1 μ2 : ℕ → ℤ) (r1 r2 : Set ℤ), Qq f μ1 r1 →
      SameOn (fun b => Outside (qa0+j*qs) qs b) μ1 μ2 → r1 ⊆ r2 → Qq f μ2 r2)
    (hT : (∑ f ∈ Finset.range F, (Tq f+40))+20 ≤ T) :
    IMeets lim P pq d [(r1 : ℤ), z, qa0, qs, F] μ r T
      (fun _ μ' r' => SameOn (fun b => Outside qa0 (F*qs) b) μ μ' ∧ r ⊆ r' ∧
        ∀ f < F, Qq f μ' r') := by
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  set vals : List ℤ := [(r1 : ℤ), z, qa0, qs, F] with hvals
  refine IMeets.of_body hP ?_
  unfold nsrQBody
  refine IEnds.thenI (∑ f ∈ Finset.range F, (Tq f+40)+10)
    (Q₁ := fun σ' r' => σ'.loc 5 = (F : ℤ) ∧ NsrCLInv lim 5 ⟨frame vals, μ⟩
      (fun j b => Outside qa0 (j*qs) b) (fun f μ'' r'' => Qq f μ'' r'') r F σ' r') ?_ (by omega) ?_
  · refine nsr_callloop (d := d) (as := aq) (fv := 5) (rr := 6) (bnd := 4) (K := 5) (n := F)
      (vs := fun j => [(r1 : ℤ), z, j, ((qa0+j*qs : ℕ) : ℤ)])
      (Tj := Tq) (Q := Qq) (Fr := fun j b => Outside qa0 (j*qs) b)
      (Out := fun j b => Outside (qa0+j*qs) qs b)
      hd (by omega) (by omega) (by omega) (by omega) (cS F hF) (by simp [vals, frame]) ?_ ?_ ?_ ?_ ?_ ?_
    · intro j σ' r1' hj hreg hl
      have lq : ∀ i, i < 5 → ∀ z : ℤ, frame vals i = z → σ'.loc i = z := fun i hi z hz => by
        rw [hreg i hi]; exact hz
      have hjc : j*qs ≤ F*qs := Nat.mul_le_mul_right _ hj.le
      have e5 : IPR lim σ' r1' (v 2 +' (v 5 *' v 3)) ((qa0+j*qs : ℕ) : ℤ) :=
        IPR.addN (IPR.var (lq 2 (by omega) qa0 (by simp [vals, frame])))
          (IPR.mulN (IPR.var hl) (IPR.var (lq 3 (by omega) qs (by simp [vals, frame])))
            (cS _ (by omega))) (cS _ (by omega))
      exact .cons (IPR.var (lq 0 (by omega) r1 (by simp [vals, frame])))
        (.cons (IPR.var (lq 1 (by omega) z (by simp [vals, frame])))
        (.cons (IPR.var hl) (.cons e5 .nil)))
    · intro j hj b hb
      refine ⟨?_, ?_⟩
      · rcases hb with h | h
        · left; nlinarith
        · right; nlinarith
      · rcases hb with h | h
        · left; nlinarith
        · right; nlinarith
    · exact fun j hj μ' r' h hr => hQ j hj μ' r' h hr
    · exact fun f j hfj hj => hstab f j hfj hj
    · intro σ' r' hl hI; exact ⟨hl, hI⟩
    · have hc : (nsrQArgs.map Expr.cost).sum ≤ 30 := by simp [nsrQArgs, Expr.cost]
      have : ∑ j ∈ Finset.range F, (1+((nsrQArgs.map Expr.cost).sum+2+Tq j)+7) ≤
          ∑ j ∈ Finset.range F, (Tq j+40) :=
        Finset.sum_le_sum fun j _ => by omega
      simp [Expr.cost]; omega
  · intro σ2 r2 ⟨h8, hI⟩
    refine IEnds.setL (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]; omega) fun σ3 h3 hoth3 hm3 => ?_
    obtain ⟨hreg, hso, hr, hq⟩ := hI
    rw [hm3]
    exact ⟨hso, hr, hq⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5Kl` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the key loop `keyloop`

`keyloop(u0, qa0, sb, dsc, kp0, ws, F, cw, qs, keys, lo)`: for every `k < keys` call `slot` (absolute
entry `as`) at `kp0+k*2F`; if it returns `1`, append `k` at `lo+cnt`. Returns `cnt`. The `slot` calls
are the abstract hypothesis `hS`. Registers: `0..10` the arguments, `11 k, 12 cnt, 13 kp, 14 res`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

def nsrKlIter (as : ℕ) : Stmt :=
  .set 13 (v 4 +' (v 11 *' (v 6 +' v 6))) ;;
  (.call as [v 0, v 1, v 2, v 3, v 13, v 5, v 6, v 7, v 8] 14 ;;
  .ite (v 14 =' k 1) (.store (v 10 +' v 12) (v 11) ;; .set 12 (v 12 +' k 1)) .skip)

def nsrKlBody (as : ℕ) : Stmt :=
  .set 12 (k 0) ;; (Stmt.for 11 (v 9) (nsrKlIter as) ;; .set 0 (v 12))

open Classical in
/-- The slots that pass, among the first `t`. -/
def nsrSel (Pk : ℕ → Prop) (t : ℕ) : List ℕ := (List.range t).filter (fun k => decide (Pk k))

open Classical in
theorem nsrSel_succ (Pk : ℕ → Prop) (t : ℕ) :
    nsrSel Pk (t+1) = nsrSel Pk t ++ (if Pk t then [t] else []) := by
  unfold nsrSel
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : Pk t <;> simp [h]

theorem nsrSel_len_le (Pk : ℕ → Prop) (t : ℕ) : (nsrSel Pk t).length ≤ t := by
  unfold nsrSel
  exact (List.length_filter_le _ _).trans (by simp)

/-- The hypotheses of `keyloop`. -/
structure NsrKlH (lim : Limits) (P : Program) (d as : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (u0 qa0 sb dsc kp0 ws F cw qs keys lo W : ℕ) (Pk : ℕ → Prop) (Ts : ℕ → ℕ) : Prop where
  std : Std lim
  hd : d < lim.depth
  hsz : lo+keys ≤ lim.space ∧ kp0+keys*(F+F) ≤ lim.space ∧ keys ≤ lim.space ∧ F+F ≤ lim.space
  hdisj : lo+keys ≤ ws ∨ ws+W ≤ lo
  hS : ∀ k < keys, ∀ (μ' : ℕ → ℤ) (r' : Set ℤ),
    SameOn (fun b => Outside ws W b ∧ Outside lo keys b) μ μ' → r ⊆ r' →
    IMeets lim P as (d+1) [(u0 : ℤ), qa0, sb, dsc, ((kp0+k*(F+F) : ℕ) : ℤ), ws, F, cw, qs] μ' r'
      (Ts k) (fun ret μ'' r'' => (ret = 1 ↔ Pk k) ∧ (ret = 0 ∨ ret = 1) ∧
        SameOutside μ' μ'' ws W ∧ r' ⊆ r'')

/-- The loop invariant. -/
def NsrKlInv (lim : Limits) (vals : List ℤ) (μ : ℕ → ℤ) (r : Set ℤ) (ws W lo : ℕ)
    (Pk : ℕ → Prop) (j : ℕ) (σ : State) (r1 : Set ℤ) : Prop :=
  (∀ i, i < 11 → σ.loc i = frame vals i) ∧ σ.loc 12 = ((nsrSel Pk j).length : ℤ) ∧
    (∀ (c : ℕ) (h : c < (nsrSel Pk j).length), σ.mem (lo+c) = (((nsrSel Pk j)[c] : ℕ) : ℤ)) ∧
    SameOn (fun b => Outside ws W b ∧ Outside lo (nsrSel Pk j).length b) μ σ.mem ∧ r ⊆ r1 ∧
    ∀ c < (nsrSel Pk j).length, ((lo+c : ℕ) : ℤ) ∈ r1

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5KlIter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: one iteration of `keyloop`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_kl_post {lim : Limits} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {ws W lo : ℕ}
    {Pk : ℕ → Prop} {j : ℕ} {σ' : State} {r' : Set ℤ} (h11 : σ'.loc 11 = j)
    (ha : ∀ i, i < 11 → σ'.loc i = frame vals i) (h12 : σ'.loc 12 = ((nsrSel Pk (j+1)).length : ℤ))
    (hm : ∀ (c : ℕ) (h : c < (nsrSel Pk (j+1)).length),
      σ'.mem (lo+c) = (((nsrSel Pk (j+1))[c] : ℕ) : ℤ))
    (hso : SameOn (fun b => Outside ws W b ∧ Outside lo (nsrSel Pk (j+1)).length b) μ σ'.mem)
    (hr : r ⊆ r') (hl : ∀ c < (nsrSel Pk (j+1)).length, ((lo+c : ℕ) : ℤ) ∈ r') :
    σ'.loc 11 = j ∧ NsrKlInv lim vals μ r ws W lo Pk (j+1)
      { σ' with loc := Function.update σ'.loc 11 ((j : ℤ)+1) } r' := by
  refine ⟨h11, fun i hi => ?_, ?_, hm, hso, hr, hl⟩
  · simp only [Function.update_apply, if_neg (by omega : i ≠ 11)]; exact ha i hi
  · simp only [Function.update_apply, if_neg (by omega : (12:ℕ) ≠ 11)]; exact h12

theorem nsr_kl_iter {lim : Limits} {P : Program} {d as : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {u0 qa0 sb dsc kp0 ws F cw qs keys lo W : ℕ} {Pk : ℕ → Prop} {Ts : ℕ → ℕ}
    (H : NsrKlH lim P d as μ r u0 qa0 sb dsc kp0 ws F cw qs keys lo W Pk Ts)
    {vals : List ℤ} (hvals : vals = [(u0 : ℤ), qa0, sb, dsc, kp0, ws, F, cw, qs, keys, lo])
    {j : ℕ} (hjk : j < keys) {σ : State} {r1 : Set ℤ} (hj : σ.loc 11 = j)
    (hI : NsrKlInv lim vals μ r ws W lo Pk j σ r1) :
    IEnds lim P d (nsrKlIter as) σ r1 (Ts j+100) fun σ' r' =>
      σ'.loc 11 = j ∧ NsrKlInv lim vals μ r ws W lo Pk (j+1)
        { σ' with loc := Function.update σ'.loc 11 ((j : ℤ)+1) } r' := by
  obtain ⟨hargs, h12, hmem, hso, hr, hlive⟩ := hI
  have hS := H.std
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  obtain ⟨hlo, hkp, hkeys, hFF⟩ := H.hsz
  have gl : ∀ i, i < 11 → σ.loc i = frame vals i := hargs
  have lv : ∀ (i : ℕ) (hi : i < 9) (z : ℤ), frame vals i = z → σ.loc i = z := fun i hi z hz => by
    rw [gl i (by omega), hz]
  have hjF : j*(F+F) ≤ keys*(F+F) := Nat.mul_le_mul_right _ hjk.le
  have hjF2 : j*(F+F) + kp0 ≤ lim.space := by omega
  unfold nsrKlIter
  have l4 := lv 4 (by omega) kp0 (by rw [hvals]; simp [frame])
  have l6 := lv 6 (by omega) F (by rw [hvals]; simp [frame])
  have e13 : IPR lim σ r1 (v 4 +' (v 11 *' (v 6 +' v 6))) ((kp0+j*(F+F) : ℕ) : ℤ) :=
    IPR.addN (IPR.var l4) (IPR.mulN (IPR.var hj) (IPR.addN (IPR.var l6) (IPR.var l6) (cS _ (by omega)))
      (cS _ (by omega))) (cS _ (by omega))
  refine IEnds.setI e13 (by simp [Expr.cost]) fun σ1 h13 hoth1 hm1 => ?_
  have hk1 : ∀ i, i < 13 → σ1.loc i = σ.loc i := fun i hi => hoth1 i (by omega)
  have lq : ∀ i, i < 9 → ∀ z : ℤ, frame vals i = z → σ1.loc i = z := fun i hi z hz => by
    rw [hk1 i (by omega)]; exact lv i hi z hz
  have hargs1 : List.Forall₂ (IPR lim σ1 r1) [v 0, v 1, v 2, v 3, v 13, v 5, v 6, v 7, v 8]
      [(u0 : ℤ), qa0, sb, dsc, ((kp0+j*(F+F) : ℕ) : ℤ), ws, F, cw, qs] :=
    .cons (IPR.var (lq 0 (by omega) u0 (by rw [hvals]; simp [frame])))
      (.cons (IPR.var (lq 1 (by omega) qa0 (by rw [hvals]; simp [frame])))
      (.cons (IPR.var (lq 2 (by omega) sb (by rw [hvals]; simp [frame])))
      (.cons (IPR.var (lq 3 (by omega) dsc (by rw [hvals]; simp [frame])))
      (.cons (IPR.var h13)
      (.cons (IPR.var (lq 5 (by omega) ws (by rw [hvals]; simp [frame])))
      (.cons (IPR.var (lq 6 (by omega) F (by rw [hvals]; simp [frame])))
      (.cons (IPR.var (lq 7 (by omega) cw (by rw [hvals]; simp [frame])))
      (.cons (IPR.var (lq 8 (by omega) qs (by rw [hvals]; simp [frame]))) .nil))))))))
  have hso1 : SameOn (fun b => Outside ws W b ∧ Outside lo keys b) μ σ1.mem := by
    intro b hb
    rw [hm1]
    refine hso b ⟨hb.1, ?_⟩
    have := nsrSel_len_le Pk j
    rcases hb.2 with h | h
    · exact Or.inl h
    · right; omega
  have hp1 := H.hS j hjk σ1.mem r1 hso1 hr
  have hlen := nsrSel_len_le Pk j
  have hk0 : (0 : ℤ) ≤ lim.word := by omega
  refine IEnds.callI hp1 hargs1 H.hd (by simp [Expr.cost]; omega)
    fun ret μ' r' hR σ2 h2 hoth2 hm2 => ?_
  obtain ⟨hret, hr01, hso2, hrr⟩ := hR
  have hk2 : ∀ i, i < 13 → σ2.loc i = σ.loc i := fun i hi => by
    rw [hoth2 i (by omega)]; exact hk1 i (by omega)
  have ha2 : ∀ i, i < 11 → σ2.loc i = frame vals i := fun i hi => by rw [hk2 i (by omega)]; exact gl i hi
  have l12 : σ2.loc 12 = ((nsrSel Pk j).length : ℤ) := by rw [hk2 12 (by omega)]; exact h12
  have lm2 : ∀ b, Outside ws W b → σ2.mem b = σ1.mem b := fun b hb => by rw [hm2]; exact hso2 b hb
  have hmem2 : ∀ (c : ℕ) (h : c < (nsrSel Pk j).length), σ2.mem (lo+c) =
      (((nsrSel Pk j)[c] : ℕ) : ℤ) := fun c hc => by
    have hout : Outside ws W (lo+c) := by
      rcases H.hdisj with h | h
      · left; omega
      · right; omega
    rw [lm2 _ hout, hm1]; exact hmem c hc
  have hso2' : SameOn (fun b => Outside ws W b ∧ Outside lo (nsrSel Pk j).length b) μ σ2.mem := by
    intro b hb
    rw [lm2 _ hb.1, hm1]; exact hso b hb
  refine IEnds.iteL (t := ret = ((1 : ℕ) : ℤ)) (ICR.eq (IPR.var h2)
    (IPR.const (n := 1) (by omega))) (fun ht => ?_) (fun ht => ?_)
    (by simp [Cond.cost, Expr.cost]; omega)
  · have hP : Pk j := hret.mp (by simpa using ht)
    have hlt : lo + (nsrSel Pk j).length < lim.space := by omega
    have a1 : IPR lim σ2 r' (v 10 +' v 12) ((lo + (nsrSel Pk j).length : ℕ) : ℤ) :=
      IPR.addN (IPR.var (by rw [ha2 10 (by omega), hvals]; simp [frame]))
        (IPR.var l12) (cS _ (by omega))
    have a2 : IPR lim σ2 r' (v 11) (j : ℤ) := IPR.var (by rw [hk2 11 (by omega)]; exact hj)
    refine IEnds.storeI a1 a2 hlt (by simp [Expr.cost]; omega) fun σ3 h3loc h3 h3o => ?_
    have a3 : IPR lim σ3 (insert ((lo + (nsrSel Pk j).length : ℕ) : ℤ) r') (v 12 +' k 1)
        (((nsrSel Pk j).length + 1 : ℕ) : ℤ) :=
      IPR.addN (IPR.var (by rw [h3loc]; exact l12)) (IPR.const (n := 1) (by omega)) (cS _ (by omega))
    refine IEnds.setL a3 (by simp [Expr.cost]; omega) fun σ4 h4 hoth4 hm4 => ?_
    have e1 := nsrSel_succ Pk j
    rw [if_pos hP] at e1
    have hl1 : (nsrSel Pk (j+1)).length = (nsrSel Pk j).length + 1 := by rw [e1]; simp
    refine nsr_kl_post (by rw [hoth4 11 (by omega), h3loc]; rw [hk2 11 (by omega)]; exact hj)
      (fun i hi => by rw [hoth4 i (by omega), h3loc]; exact ha2 i hi) ?_ ?_ ?_ ?_ ?_
    · rw [h4, hl1]
    · intro c hc
      have hc' : c < (nsrSel Pk j).length + 1 := by omega
      rw [hm4]
      by_cases hcl : c < (nsrSel Pk j).length
      · rw [h3o _ (by omega), hmem2 c hcl]
        simp only [e1]; rw [List.getElem_append_left hcl]
      · have hce : c = (nsrSel Pk j).length := by omega
        subst hce
        rw [h3]; simp only [e1]; simp
    · intro b hb
      rw [hm4, h3o b ?_, hso2' b ⟨hb.1, ?_⟩]
      · rw [hl1] at hb; rcases hb.2 with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      · rw [hl1] at hb; rcases hb.2 with h | h <;> omega
    · exact hr.trans (hrr.trans' (by exact fun z hz => hz)) |>.trans (Set.subset_insert _ _)
    · intro c hc
      rw [hl1] at hc
      by_cases hcl : c < (nsrSel Pk j).length
      · exact Set.mem_insert_of_mem _ (hrr (hlive c hcl))
      · have : c = (nsrSel Pk j).length := by omega
        subst this; exact Set.mem_insert _ _
  · have hnP : ¬ Pk j := fun hP => ht (by simpa using hret.mpr hP)
    have e1 := nsrSel_succ Pk j
    rw [if_neg hnP, List.append_nil] at e1
    refine IEnds.skip (nsr_kl_post (by rw [hk2 11 (by omega)]; exact hj) ha2 ?_ ?_ ?_ ?_ ?_)
    · rw [e1]; exact l12
    · intro c hc; simp only [e1] at hc ⊢; exact hmem2 c hc
    · simpa [e1] using hso2'
    · exact hr.trans hrr
    · intro c hc; rw [e1] at hc; exact hrr (hlive c hc)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5KlRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: `keyloop` as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- `keyloop` returns the number of passing slots and lists them at `lo`. -/
theorem nsr_kl_meets {lim : Limits} {P : Program} {d as pk : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {u0 qa0 sb dsc kp0 ws F cw qs keys lo W : ℕ} {Pk : ℕ → Prop} {Ts : ℕ → ℕ} {T : ℕ}
    (H : NsrKlH lim P d as μ r u0 qa0 sb dsc kp0 ws F cw qs keys lo W Pk Ts)
    (hP : P[pk]? = some (nsrKlBody as))
    (hT : (∑ k ∈ Finset.range keys, (Ts k+108))+40 ≤ T) :
    IMeets lim P pk d [(u0 : ℤ), qa0, sb, dsc, kp0, ws, F, cw, qs, keys, lo] μ r T
      (fun ret μ' r' => ret = ((nsrSel Pk keys).length : ℤ) ∧
        (∀ (c : ℕ) (h : c < (nsrSel Pk keys).length), μ' (lo+c) = (((nsrSel Pk keys)[c] : ℕ) : ℤ)) ∧
        SameOn (fun b => Outside ws W b ∧ Outside lo (nsrSel Pk keys).length b) μ μ' ∧ r ⊆ r' ∧
        ∀ c < (nsrSel Pk keys).length, ((lo+c : ℕ) : ℤ) ∈ r') := by
  have hS := H.std
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hKw : (keys : ℤ) ≤ lim.word := cS keys H.hsz.2.2.1
  set vals : List ℤ := [(u0 : ℤ), qa0, sb, dsc, kp0, ws, F, cw, qs, keys, lo] with hvals
  have hsum : ∑ k ∈ Finset.range keys, (1 + (Ts k + 100) + 7) = ∑ k ∈ Finset.range keys, (Ts k+108) :=
    Finset.sum_congr rfl fun f _ => by ring
  refine IMeets.of_body hP ?_
  unfold nsrKlBody
  have c1 : IPR lim ⟨frame vals, μ⟩ r (k 0) ((0 : ℕ) : ℤ) := IPR.const (n := 0) (by omega)
  refine IEnds.setI c1 (by simp [Expr.cost]; omega) fun σ1 h1 hoth1 hm1 => ?_
  have gl : ∀ i, i < 11 → σ1.loc i = frame vals i := fun i hi => by rw [hoth1 i (by omega)]
  have l9 : σ1.loc 9 = keys := by rw [gl 9 (by omega)]; simp [vals, frame]
  refine IEnds.thenI (∑ k ∈ Finset.range keys, ((v 9).cost + (Ts k+100) + 7) + (v 9).cost + 5)
    (Q₁ := fun σ' r' => NsrKlInv lim vals μ r ws W lo Pk keys σ' r') ?_
    (by simp [Expr.cost]; omega) ?_
  · refine IEnds.forVar (NsrKlInv lim vals μ r ws W lo Pk) keys (fun j => Ts j+100) ?_ ?_ ?_ ?_ hKw
      (by simp [Expr.cost])
    · refine ⟨fun i hi => ?_, ?_, fun c hc => ?_, ?_, subset_rfl, fun c hc => ?_⟩
      · simp only [Function.update_apply, if_neg (by omega : i ≠ 11)]; exact gl i hi
      · simp only [Function.update_apply, if_neg (by omega : (12:ℕ) ≠ 11)]
        rw [h1]; simp [nsrSel]
      · simp [nsrSel] at hc
      · intro b hb; simp only [hm1]
      · simp [nsrSel] at hc
    · intro j σ' r' hj hl hI
      exact nsr_kl_iter H rfl hj hl hI
    · intro σ' r' _ hI; exact hI
    · intro j σ' r' hj hl hI
      have := hI.1 9 (by omega)
      exact IPR.var (by rw [this]; simp [vals, frame])
  · intro σ2 r2 hI
    have h12 := hI.2.1
    refine IEnds.setL (IPR.var h12) (by simp [Expr.cost]; omega) fun σ3 h3 hoth3 hm3 => ?_
    refine ⟨h3, ?_, ?_, hI.2.2.2.2.1, hI.2.2.2.2.2⟩
    · rw [hm3]; exact hI.2.2.1
    · rw [hm3]; exact hI.2.2.2.1

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5SlotIter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: one iteration of `slot`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_slot_iter {lim : Limits} {P : Program} {d au : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {u0 qa0 sb dsc kp ws F cw qs W : ℕ} {x : ℕ → ℤ} {bF pF slF lenF : ℕ → ℕ} {omF : ℕ → ℤ}
    {Pf : ℕ → Prop} {Tu : ℕ → ℕ}
    (H : NsrSlotH lim P d au μ r u0 qa0 sb dsc kp ws F cw qs W x bF pF slF lenF omF Pf Tu)
    {vals : List ℤ} (hvals : vals = [(u0 : ℤ), qa0, sb, dsc, kp, ws, F, cw, qs])
    {PC : ℕ → Prop} (hPC : ∀ f < F, PC f ↔ 0 ≤ x f ∧ Pf f) {j : ℕ} (hjF : j < F)
    {σ : State} {r1 : Set ℤ} (hj : σ.loc 9 = j) (hI : NsrInv lim vals μ r ws W PC j σ r1) :
    IEnds lim P d (nsrSlotIter au) σ r1 (Tu j+120) fun σ' r' =>
      σ'.loc 9 = j ∧ NsrInv lim vals μ r ws W PC (j+1)
        { σ' with loc := Function.update σ'.loc 9 ((j : ℤ)+1) } r' := by
  obtain ⟨hargs, h10, hmem, hr⟩ := hI
  have hS := H.std
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have gl : ∀ i, i < 9 → σ.loc i = frame vals i := hargs
  have l4 : σ.loc 4 = kp := by rw [gl 4 (by omega), hvals]; simp [frame]
  have hxj := H.hx j hjF
  unfold nsrSlotIter
  have e11 : IPR lim σ r1 ((v 4 +' v 9) +' v 9) ((kp+j+j : ℕ) : ℤ) :=
    IPR.addN (IPR.addN (IPR.var l4) (IPR.var hj) (cS _ (by have := hxj.2.1; omega)))
      (IPR.var hj) (cS _ (by have := hxj.2.1; omega))
  refine IEnds.setI e11 (by simp [Expr.cost]) fun σ1 h11 hoth1 hm1 => ?_
  have e12 : IPR lim σ1 r1 (M (v 11)) (x j) :=
    IPR.load (IPR.var h11) hxj.2.1 (by rw [hm1]; exact (hmem _ hxj.2.2.2).trans hxj.1)
      (hr hxj.2.2.1)
  refine IEnds.setI e12 (by simp [Expr.cost]) fun σ2 h12 hoth2 hm2 => ?_
  have l9 : ∀ σk : State, (∀ y, y ≠ 12 → σk.loc y = σ1.loc y) → σk.loc 9 = j := fun σk h => by
    rw [h 9 (by omega), hoth1 9 (by omega), hj]
  have hk1 : ∀ y, y ≤ 9 → σ1.loc y = σ.loc y := fun y hy => hoth1 y (by omega)
  have hk2 : ∀ y, y ≤ 9 → σ2.loc y = σ.loc y := fun y hy => by
    rw [hoth2 y (by omega)]; exact hk1 y hy
  have ga : ∀ (σk : State), (∀ y, y ≤ 9 → σk.loc y = σ.loc y) → ∀ i, i < 9 →
      σk.loc i = frame vals i := fun σk h i hi => by rw [h i (by omega)]; exact gl i hi
  have g9 : ∀ (σk : State), (∀ y, y ≤ 9 → σk.loc y = σ.loc y) → σk.loc 9 = j := fun σk h => by
    rw [h 9 le_rfl]; exact hj
  have lc : ∀ (σk : State), (∀ y, y ≤ 9 → σk.loc y = σ.loc y) → ∀ i, i < 9 →
      ∀ z, frame vals i = z → σk.loc i = z := fun σk h i hi z hz => by
    rw [h i (by omega), gl i hi, hz]
  have c0 : (0 : ℤ) ≤ lim.word := by omega
  refine IEnds.iteL (t := x j < ((0 : ℕ) : ℤ)) (ICR.lt (IPR.var h12)
    (IPR.const (n := 0) (by simpa using c0))) (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost])
  · refine IEnds.setL (IPR.const (n := 0) (by simpa using c0)) (by simp [Expr.cost])
      fun σ3 h3 hoth3 hm3 => ?_
    have hk3 : ∀ y, y ≤ 9 → σ3.loc y = σ.loc y := fun y hy => by
      rw [hoth3 y (by omega)]; exact hk2 y hy
    refine nsr_post (g9 σ3 hk3) (ga σ3 hk3) ?_ ?_ hr
    · rw [h3, nsrOk_succ, if_neg]; · simp
      rintro ⟨-, hp⟩
      have := ((hPC j hjF).mp hp).1
      simp at ht; omega
    · rw [hm3, hm2, hm1]; exact hmem
  · have hx0 : 0 ≤ x j := by simpa using ht
    obtain ⟨hb, hp, hom, hsl, hln⟩ := H.hld j hjF hx0
    have l2 := lc σ2 hk2 2 (by omega) sb (by rw [hvals]; simp [frame])
    have l3 := lc σ2 hk2 3 (by omega) dsc (by rw [hvals]; simp [frame])
    have l9' := g9 σ2 hk2
    have hsb := H.hsz.2.2.2.1
    have hdsc := H.hsz.2.2.2.2
    -- set 13 := M(sb+f)
    have f13 : IPR lim σ2 r1 (M (v 2 +' v 9)) (bF j) :=
      IPR.load (IPR.addN (IPR.var l2) (IPR.var l9') (cS _ (by omega))) (by have := hb.2.1; omega)
        (by rw [hm2, hm1]; exact (hmem _ hb.2.2.2).trans hb.1) (hr hb.2.2.1)
    refine IEnds.setI f13 (by simp [Expr.cost]) fun σ3 h3 hoth3 hm3 => ?_
    have hk3 : ∀ y, y ≤ 9 → σ3.loc y = σ.loc y := fun y hy => by
      rw [hoth3 y (by omega)]; exact hk2 y hy
    have mm3 : σ3.mem = σ.mem := by rw [hm3, hm2, hm1]
    -- set 14 := M(dsc+2+(f+f))
    have f14 : IPR lim σ3 r1 (M ((v 3 +' k 2) +' (v 9 +' v 9))) (pF j) :=
      IPR.load (IPR.addN (IPR.addN (IPR.var (lc σ3 hk3 3 (by omega) dsc (by rw [hvals]; simp [frame])))
        (IPR.const (n := 2) (cS 2 (by omega))) (cS _ (by omega)))
        (IPR.addN (IPR.var (g9 σ3 hk3)) (IPR.var (g9 σ3 hk3)) (cS _ (by omega))) (cS _ (by omega)))
        (by have := hp.2.1; omega) (by rw [mm3]; exact (hmem _ hp.2.2.2).trans hp.1) (hr hp.2.2.1)
    refine IEnds.setI f14 (by simp [Expr.cost]) fun σ4 h4 hoth4 hm4 => ?_
    have hk4 : ∀ y, y ≤ 9 → σ4.loc y = σ.loc y := fun y hy => by
      rw [hoth4 y (by omega)]; exact hk3 y hy
    have mm4 : σ4.mem = σ.mem := by rw [hm4, mm3]
    have f17 : IPR lim σ4 r1 (M ((v 3 +' k 3) +' (v 9 +' v 9))) (omF j) :=
      IPR.load (IPR.addN (IPR.addN (IPR.var (lc σ4 hk4 3 (by omega) dsc (by rw [hvals]; simp [frame])))
        (IPR.const (n := 3) (cS 3 (by omega))) (cS _ (by omega)))
        (IPR.addN (IPR.var (g9 σ4 hk4)) (IPR.var (g9 σ4 hk4)) (cS _ (by omega))) (cS _ (by omega)))
        (by have := hom.2.1; omega) (by rw [mm4]; exact (hmem _ hom.2.2.2).trans hom.1) (hr hom.2.2.1)
    refine IEnds.setI f17 (by simp [Expr.cost]) fun σ5 h5 hoth5 hm5 => ?_
    have hk5 : ∀ y, y ≤ 9 → σ5.loc y = σ.loc y := fun y hy => by
      rw [hoth5 y (by omega)]; exact hk4 y hy
    have mm5 : σ5.mem = σ.mem := by rw [hm5, mm4]
    have l13 : σ5.loc 13 = (bF j : ℤ) := by
      rw [hoth5 13 (by omega), hoth4 13 (by omega)]; exact h3
    have l14 : σ5.loc 14 = (pF j : ℤ) := by rw [hoth5 14 (by omega)]; exact h4
    have f15 : IPR lim σ5 r1 (M ((v 13 +' v 14) +' v 14)) (slF j) :=
      IPR.load (IPR.addN (IPR.addN (IPR.var l13) (IPR.var l14) (cS _ (by have := hsl.2.1; omega)))
        (IPR.var l14) (cS _ (by have := hsl.2.1; omega)))
        hsl.2.1 (by rw [mm5]; exact (hmem _ hsl.2.2.2).trans hsl.1) (hr hsl.2.2.1)
    refine IEnds.setI f15 (by simp [Expr.cost]) fun σ6 h6 hoth6 hm6 => ?_
    have hk6 : ∀ y, y ≤ 9 → σ6.loc y = σ.loc y := fun y hy => by
      rw [hoth6 y (by omega)]; exact hk5 y hy
    have mm6 : σ6.mem = σ.mem := by rw [hm6, mm5]
    have l13' : σ6.loc 13 = (bF j : ℤ) := by rw [hoth6 13 (by omega)]; exact l13
    have l14' : σ6.loc 14 = (pF j : ℤ) := by rw [hoth6 14 (by omega)]; exact l14
    have f16 : IPR lim σ6 r1 (M (((v 13 +' v 14) +' v 14) +' k 1)) (lenF j) :=
      IPR.load (IPR.addN (IPR.addN (IPR.addN (IPR.var l13') (IPR.var l14')
        (cS _ (by have := hln.2.1; omega))) (IPR.var l14') (cS _ (by have := hln.2.1; omega)))
        (IPR.const (n := 1) (cS 1 (by omega))) (cS _ (by have := hln.2.1; omega)))
        hln.2.1 (by rw [mm6]; exact (hmem _ hln.2.2.2).trans hln.1) (hr hln.2.2.1)
    refine IEnds.setI f16 (by simp [Expr.cost]) fun σ7 h7 hoth7 hm7 => ?_
    have hk7 : ∀ y, y ≤ 9 → σ7.loc y = σ.loc y := fun y hy => by
      rw [hoth7 y (by omega)]; exact hk6 y hy
    have mm7 : σ7.mem = σ.mem := by rw [hm7, mm6]
    have l15 : σ7.loc 15 = (slF j : ℤ) := by rw [hoth7 15 (by omega)]; exact h6
    have l17 : σ7.loc 17 = omF j := by
      rw [hoth7 17 (by omega), hoth6 17 (by omega)]; exact h5
    have l11 : σ7.loc 11 = ((kp+j+j : ℕ) : ℤ) := by
      rw [hoth7 11 (by omega), hoth6 11 (by omega), hoth5 11 (by omega), hoth4 11 (by omega),
        hoth3 11 (by omega), hoth2 11 (by omega)]; exact h11
    have l10 : σ7.loc 10 = nsrOk PC j := by
      rw [hoth7 10 (by omega), hoth6 10 (by omega), hoth5 10 (by omega), hoth4 10 (by omega),
        hoth3 10 (by omega), hoth2 10 (by omega), hoth1 10 (by omega)]; exact h10
    have l0 := lc σ7 hk7 0 (by omega) u0 (by rw [hvals]; simp [frame])
    have l1 := lc σ7 hk7 1 (by omega) qa0 (by rw [hvals]; simp [frame])
    have l5 := lc σ7 hk7 5 (by omega) ws (by rw [hvals]; simp [frame])
    have l7 := lc σ7 hk7 7 (by omega) cw (by rw [hvals]; simp [frame])
    have l8 := lc σ7 hk7 8 (by omega) qs (by rw [hvals]; simp [frame])
    have l9'' := g9 σ7 hk7
    have hjcw : j*cw ≤ F*cw := Nat.mul_le_mul_right _ hjF.le
    have hjqs : j*qs ≤ F*qs := Nat.mul_le_mul_right _ hjF.le
    have hsz := H.hsz
    have a1 : IPR lim σ7 r1 (v 0 +' (v 9 *' v 7)) ((u0+j*cw : ℕ) : ℤ) :=
      IPR.addN (IPR.var l0) (IPR.mulN (IPR.var l9'') (IPR.var l7) (cS _ (by omega)))
        (cS _ (by omega))
    have a2 : IPR lim σ7 r1 (v 1 +' (v 9 *' v 8)) ((qa0+j*qs : ℕ) : ℤ) :=
      IPR.addN (IPR.var l1) (IPR.mulN (IPR.var l9'') (IPR.var l8) (cS _ (by omega)))
        (cS _ (by omega))
    have hargs7 : List.Forall₂ (IPR lim σ7 r1)
        [v 0 +' (v 9 *' v 7), v 1 +' (v 9 *' v 8), v 15, v 16, v 17, v 11, v 5]
        [((u0+j*cw : ℕ) : ℤ), ((qa0+j*qs : ℕ) : ℤ), (slF j : ℤ), (lenF j : ℤ), omF j,
          ((kp+j+j : ℕ) : ℤ), (ws : ℤ)] :=
      .cons a1 (.cons a2 (.cons (IPR.var l15) (.cons (IPR.var h7) (.cons (IPR.var l17)
        (.cons (IPR.var l11) (.cons (IPR.var l5) .nil))))))
    have hp7 := H.hU j hjF hx0 σ7.mem r1 (by rw [mm7]; exact hmem) hr
    refine IEnds.callI hp7 hargs7 H.hd (by simp [Expr.cost]; omega)
      fun ret μ' r' hR σ8 h8 hoth8 hm8 => ?_
    obtain ⟨hret, hr01, hso, hrr⟩ := hR
    have hk8 : ∀ y, y ≤ 9 → σ8.loc y = σ.loc y := fun y hy => by
      rw [hoth8 y (by omega)]; exact hk7 y hy
    have l10' : σ8.loc 10 = nsrOk PC j := by rw [hoth8 10 (by omega)]; exact l10
    have hm8' : SameOutside μ σ8.mem ws W := by
      intro b hb
      rw [hm8, hso b hb, mm7]; exact hmem b hb
    refine IEnds.iteL (t := ret = ((0 : ℕ) : ℤ)) (ICR.eq (IPR.var h8)
      (IPR.const (n := 0) (by simpa using c0))) (fun ht => ?_) (fun ht => ?_)
      (by simp [Cond.cost, Expr.cost]; omega)
    · have hnP : ¬ Pf j := fun hP => by
        have := hret.mpr hP
        simp at ht; omega
      refine IEnds.setL (IPR.const (n := 0) (by simpa using c0)) (by simp [Expr.cost]; omega)
        fun σ9 h9 hoth9 hm9 => ?_
      have hk9 : ∀ y, y ≤ 9 → σ9.loc y = σ.loc y := fun y hy => by
        rw [hoth9 y (by omega)]; exact hk8 y hy
      refine nsr_post (g9 σ9 hk9) (ga σ9 hk9) ?_ ?_ (hr.trans hrr)
      · rw [h9, nsrOk_succ, if_neg]; · simp
        rintro ⟨-, hp'⟩
        exact hnP ((hPC j hjF).mp hp').2
      · rw [hm9]; exact hm8'
    · have hP : Pf j := by
        apply hret.mp
        simp at ht
        rcases hr01 with h | h
        · exact absurd h ht
        · exact h
      refine IEnds.skip (nsr_post (g9 σ8 hk8) (ga σ8 hk8) ?_ hm8' (hr.trans hrr))
      have hpc : PC j := (hPC j hjF).mpr ⟨hx0, hP⟩
      rw [l10', nsrOk_succ]
      rcases nsrOk_01 PC j with h | h <;> simp [h, hpc]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5SlotRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the procedure `slot` as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- `slot` meets its specification: it returns `1` iff every unit's key is present and passes. -/
theorem nsr_slot_meets {lim : Limits} {P : Program} {d au ps : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {u0 qa0 sb dsc kp ws F cw qs W : ℕ} {x : ℕ → ℤ} {bF pF slF lenF : ℕ → ℕ} {omF : ℕ → ℤ}
    {Pf : ℕ → Prop} {Tu : ℕ → ℕ} {T : ℕ}
    (H : NsrSlotH lim P d au μ r u0 qa0 sb dsc kp ws F cw qs W x bF pF slF lenF omF Pf Tu)
    (hP : P[ps]? = some (nsrSlotBody au))
    (hT : (∑ f ∈ Finset.range F, (Tu f+128))+40 ≤ T) :
    IMeets lim P ps d [(u0 : ℤ), qa0, sb, dsc, kp, ws, F, cw, qs] μ r T
      (fun ret μ' r' => (ret = 1 ↔ ∀ f < F, 0 ≤ x f ∧ Pf f) ∧ (ret = 0 ∨ ret = 1) ∧
        SameOutside μ μ' ws W ∧ r ⊆ r') := by
  have hS := H.std
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hFw : (F : ℤ) ≤ lim.word := cS F H.hsz.2.2.1
  set vals : List ℤ := [(u0 : ℤ), qa0, sb, dsc, kp, ws, F, cw, qs] with hvals
  have hsum : ∑ f ∈ Finset.range F, (1 + (Tu f + 120) + 7) = ∑ f ∈ Finset.range F, (Tu f+128) :=
    Finset.sum_congr rfl fun f _ => by ring
  let PC : ℕ → Prop := fun f => 0 ≤ x f ∧ Pf f
  refine IMeets.of_body hP ?_
  unfold nsrSlotBody
  have c1 : IPR lim ⟨frame vals, μ⟩ r (k 1) ((1 : ℕ) : ℤ) := IPR.const (n := 1) (by omega)
  refine IEnds.setI c1 (by simp [Expr.cost]; omega) fun σ1 h1 hoth1 hm1 => ?_
  have gl : ∀ i, i < 9 → σ1.loc i = frame vals i := fun i hi => by rw [hoth1 i (by omega)]
  have l6 : σ1.loc 6 = F := by rw [gl 6 (by omega)]; simp [vals, frame]
  refine IEnds.thenI (∑ f ∈ Finset.range F, ((v 6).cost + (Tu f+120) + 7) + (v 6).cost + 5)
    (Q₁ := fun σ' r' => NsrInv lim vals μ r ws W PC F σ' r') ?_ (by simp [Expr.cost]; omega) ?_
  · refine IEnds.forVar (NsrInv lim vals μ r ws W PC) F (fun j => Tu j+120) ?_ ?_ ?_ ?_ hFw le_rfl
    · refine ⟨fun i hi => ?_, ?_, ?_, subset_rfl⟩
      · simp only [Function.update_apply, if_neg (by omega : i ≠ 9)]; exact gl i hi
      · simp only [Function.update_apply, if_neg (by omega : (10:ℕ) ≠ 9)]
        rw [h1]; simp [nsrOk]
      · intro b hb; simp only [hm1]
    · intro j σ' r' hj hl hI
      exact nsr_slot_iter H rfl (PC := PC) (fun f hf => Iff.rfl) hj hl hI
    · intro σ' r' _ hI; exact hI
    · intro j σ' r' hj hl hI
      have := hI.1 6 (by omega)
      exact IPR.var (by rw [this]; simp [vals, frame])
  · intro σ2 r2 hI
    have h10 := hI.2.1
    refine IEnds.setL (IPR.var h10) (by simp [Expr.cost]; omega) fun σ3 h3 hoth3 hm3 => ?_
    refine ⟨?_, ?_, ?_, hI.2.2.2⟩
    · rw [h3]; unfold nsrOk
      constructor
      · intro h; by_contra hc; rw [if_neg hc] at h; simp at h
      · intro h; rw [if_pos h]
    · rw [h3]; exact nsrOk_01 PC F
    · rw [hm3]; exact hI.2.2.1

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelK5Lib` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the library

`[row, rows, rec, ctxloop, qloop, keyloop, slot]` at `b` (`row` at `b`). The external calls go to
`A.cdig`, `A.ctx`, `A.qunit`, `A.utest`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

def nsrLib (A : H2Q3NSAddr) (b : ℕ) : Program :=
  [nsrRowBodyA (b+4) (b+1), nsrRowsBody (b+2), nsrRecBody A.cdig (b+3) (b+5),
   nsrCtxBody A.ctx, nsrQBody A.qunit, nsrKlBody (b+6), nsrSlotBody A.utest]

structure NsrLibP (A : H2Q3NSAddr) (P : Program) (b : ℕ) : Prop where
  row : P[b]? = some (nsrRowBodyA (b+4) (b+1))
  rows : P[b+1]? = some (nsrRowsBody (b+2))
  rcd : P[b+2]? = some (nsrRecBody A.cdig (b+3) (b+5))
  ctx : P[b+3]? = some (nsrCtxBody A.ctx)
  q : P[b+4]? = some (nsrQBody A.qunit)
  kl : P[b+5]? = some (nsrKlBody (b+6))
  slot : P[b+6]? = some (nsrSlotBody A.utest)

theorem nsr_lib_inst {A : H2Q3NSAddr} {P : Program} {b : ℕ} (h : Installed P b (nsrLib A b)) :
    NsrLibP A P b := by
  have g : ∀ i (hi : i < 7), P[b+i]? = (nsrLib A b)[i]? := fun i hi => h i (by simpa [nsrLib] using hi)
  exact ⟨by simpa [nsrLib] using g 0 (by norm_num), by simpa [nsrLib] using g 1 (by norm_num),
    by simpa [nsrLib] using g 2 (by norm_num), by simpa [nsrLib] using g 3 (by norm_num),
    by simpa [nsrLib] using g 4 (by norm_num), by simpa [nsrLib] using g 5 (by norm_num),
    by simpa [nsrLib] using g 6 (by norm_num)⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyFmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `policy`: the rule, formats and procedure specifications

The policy stage `H2Q3OCat → H2Q3OPol` (`frontierH2Q3O_policy`) writes, for every partition `τ`
and every class code `< NC`, the menu action of every unit (two words) and the menu entry.

## The rule (math, noncomputable data, fixed per certificate/menu/`ε`/`F`)

`PolicyGood` and `Dominates` are closed conditions on transcendental functions (binomial
entropies) of the **normalized profile** `p f d = c f d / h_f ∈ [0,1]` (with `F = F₀`,
`L = L₀ = |sizes|-1` on the regular set). A native rule cannot decide them exactly; it reads both
off a finite grid instead:
* `key`: the grid cell `(⌊c f d·Gr/h_f⌋)_{f,d}` in mixed radix `Gr+1` (natural arithmetic only);
* `selT key`, `entT key`: constant tables. For a cell holding some matching valid class `c₀`, the
  policy of `H2MPolExists` at `ε/2` at `c₀`, and the robust entry of `H2MMenuDomR` at `c₀`.
  Uniform continuity of the excesses and of `Z`, `table`, `route` in `p` (compact cube, finitely
  many policies `Fin F₀ → MenuAction`) gives, for `Gr` large, goodness at `ε` and domination at `ε`
  for every class of the cell.
Off `F = F₀ ∧ L = L₀` the rule is a fixed default (nothing is claimed there).

| part | content | size |
|---|---|---|
| Y1 `plits(out)` | straight-line stores of a literal list (the two tables) | S |
| Y2 `pcls(r₀, lt, polTab, entTab, τ, code, ws)` | digits of `code` (as `cdig`), the key (`h_f` from the unit table), copy `2F` action words and the entry | S/M |
| Y3 `pdrv` | header `[NC,polTab,entTab]`, `plits`, all `(τ, code < NC)`, then the record | M |
| math `h2q3op_cont` | uniform continuity on the cube (`continuous_actionBudgetExcess`, `mixCosts`) | M |
| math `h2q3op_bridge` | `meanProf`/`classRate` of a class are those of its normalized profile | S |
| math `h2q3op_rule` | the grid tables (choice per cell) and their property | M |
| math `h2q3op_cost`, `h2q3op_caps` | `T·NC ≤ n+sites+1` (`H2MGeoCap`), constant tables | S, S |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## The rule -/

/-- The constant data of the native rule, for `F₀` units and `L₀+1` shells. -/
structure H2Q3OPRule (C : MixCert) (F₀ L₀ : ℕ) where
  Gr : ℕ
  hGr : 0 < Gr
  selT : ℕ → Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree
  entT : ℕ → ℕ
  dflt : PriceTreeReplay.MenuAction C.g C.tree

/-- The grid cell of a class: digit `⌊c f d·Gr/h_f⌋` (capped at `Gr`) at position `f(L+1)+d`. -/
def h2Q3OPKey (Gr : ℕ) {F : ℕ} (fam : Mix.UnitFam F) (c : fam.Cls) : ℕ :=
  ∑ f : Fin F, ∑ d : Fin (fam.L+1),
    min Gr ((c f d : ℕ)*Gr/(fam.U f).h)*(Gr+1)^(f.val*(fam.L+1)+d.val)

/-- The number of grid cells. -/
def h2Q3OPS {C : MixCert} {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) : ℕ := (R.Gr+1)^(F₀*(L₀+1))

/-- The policy of the rule. -/
def h2Q3OPSel {C : MixCert} {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) {F : ℕ} (fam : Mix.UnitFam F)
    (c : fam.Cls) : Fin F → PriceTreeReplay.MenuAction C.g C.tree :=
  fun f => if h : F = F₀ ∧ fam.L = L₀ then R.selT (h2Q3OPKey R.Gr fam c) (Fin.cast h.1 f)
    else R.dflt

/-- The entry of the rule. -/
def h2Q3OPEnt {C : MixCert} {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) {F : ℕ} (fam : Mix.UnitFam F)
    (c : fam.Cls) : ℕ :=
  if F = F₀ ∧ fam.L = L₀ then R.entT (h2Q3OPKey R.Gr fam c) else 0

/-- The constant tables: per cell `2F₀` action words, then per cell the entry. -/
def h2Q3OPLits {C : MixCert} {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) : List ℤ :=
  (List.range (h2Q3OPS R)).flatMap (fun k => (List.finRange F₀).flatMap fun f =>
    [((R.selT k f).1.val : ℤ),((R.selT k f).2.val : ℤ)]) ++
  (List.range (h2Q3OPS R)).map fun k => (R.entT k : ℤ)

/-- **The property of the rule** (what `h2q3op_rule` proves): on every matching family with
`F₀` units and units of size `≥ Nh`, every valid class gets a policy good at `ε` and an entry
dominating its rate at `ε`. -/
def H2Q3OPRuleGood (C : MixCert) (M : H2MMenu) (ε : ℝ) (Nh : ℕ) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) : Prop :=
  ∀ {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ) (c : fam.Cls), F = F₀ →
    (∀ f, Nh ≤ (fam.U f).h) → UnitMatches C fam anchor → fam.ValidCls anchor c →
    PolicyGood C fam (h2Q3OPSel R fam c) c ε ∧ ∃ h : h2Q3OPEnt R fam c < M.entries.length,
      Dominates ε M.U M.rate (M.entries.get ⟨_, h⟩) (classRate C fam (h2Q3OPSel R fam c) c)

/-! ## Objects -/

/-- The objects of the policy stage: the shells record at `r₀` and its contents. -/
structure H2Q3OPObj (C : MixCert) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) where
  D : H2ADict x hp
  hc : D.AnchorsCapped
  F : ℕ
  T : ℕ
  G : H2MGeom D hc F T
  L : ℕ
  nmax : ℕ
  rd : ℕ
  frd : ℕ
  cat : ℕ
  sh : ℕ
  pre : ℕ
  r₀ : ℕ
  fr₀ : ℕ

namespace H2Q3OPObj

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OPObj C x hp)

/-- The input facts: the shells record. -/
def Rec (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ)
    (live : Set ℤ) : Prop :=
  Seg mem o.r₀ [(o.fr₀ : ℤ),(o.rd : ℤ),(o.cat : ℤ),(o.sh : ℤ),(o.pre : ℤ)] ∧
    oracleLightDenseSpan live o.r₀ 5 ∧ o.r₀+5 ≤ o.fr₀ ∧
    H2Q3OBase C Q ps o.D o.hc o.G lim hn source plan b hb mem live o.L o.nmax o.rd o.frd o.cat
      o.sh o.pre o.r₀

/-- The class-code count. -/
def NC : ℕ := (o.nmax+1)^(o.F*(o.L+1))

/-- The policy written by the stage. -/
def sel {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) : Sel C o.G := fun τ c => h2Q3OPSel R (o.G.fam τ) c

/-- The entries written by the stage. -/
def ent {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) : ∀ τ, (o.G.fam τ).Cls → ℕ :=
  fun τ c => h2Q3OPEnt R (o.G.fam τ) c

end H2Q3OPObj

/-- (proved) `H2Q3OCat` is `H2Q3OPObj.Rec` for some objects. -/
theorem h2q3op_pre_iff {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} :
    H2Q3OCat C Q ps lim x hp hn source plan b hb mem live r fr ↔
      ∃ o : H2Q3OPObj C x hp, o.r₀ = r ∧ o.fr₀ = fr ∧
        o.Rec Q ps lim hn source plan b hb mem live := by
  constructor
  · rintro ⟨rd,frd,cat,sh,pre,L,nmax,D,hc,F,T,G,h⟩
    exact ⟨⟨D,hc,F,T,G,L,nmax,rd,frd,cat,sh,pre,r,fr⟩,rfl,rfl,h⟩
  · rintro ⟨o,rfl,rfl,h⟩
    exact ⟨o.rd,o.frd,o.cat,o.sh,o.pre,o.L,o.nmax,o.D,o.hc,o.F,o.T,o.G,h⟩

/-- The native part of the policy output at `r'`: the record `[fr',rd,cat,sh,pre,pol]` and the
tables of the rule's policy and entries (`H2Q3OPolAt`). -/
def H2Q3OPPost (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (o : H2Q3OPObj C x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (r' fr' : ℕ) : Prop :=
  ∃ pol : ℕ, Seg mem r' [(fr' : ℤ),(o.rd : ℤ),(o.cat : ℤ),(o.sh : ℤ),(o.pre : ℤ),(pol : ℤ)] ∧
    oracleLightDenseSpan live r' 6 ∧ r'+6 ≤ fr' ∧
    H2Q3OBase C Q ps o.D o.hc o.G lim hn source plan b hb mem live o.L o.nmax o.rd o.frd o.cat
      o.sh o.pre r' ∧
    H2Q3OPolAt C o.G (o.sel R) (o.ent R) mem live o.NC pol r'

/-- (proved) The native part and the cost facts give `H2Q3OPol`. -/
theorem h2q3op_post {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {Nb : ℕ} {M : H2MMenu}
    {ε : ℝ} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {o : H2Q3OPObj C x hp} {mem : ℕ → ℤ}
    {live : Set ℤ} {r' fr' : ℕ} (h : H2Q3OPPost C Q ps R lim hn source plan b hb o mem live r' fr')
    (hg : H2Q3OPolGood C Nb M ε o.G (o.sel R) (o.ent R)) :
    H2Q3OPol C Q Nb M ε ps lim x hp hn source plan b hb mem live r' fr' := by
  obtain ⟨pol,h1,h2,h3,h4,h5⟩ := h
  exact ⟨o.rd,o.frd,o.cat,o.sh,o.pre,pol,o.L,o.nmax,o.NC,o.D,o.hc,o.F,o.T,o.G,o.sel R,o.ent R,
    h1,h2,h3,h4,h5,hg,rfl⟩

/-! ## Sizes, work and words -/

/-- Work of one class code: digits (`(F(L+1)+1)(nmax+2)`, as `cdig`), the key (one division per
digit, by `≤ Gr+1` subtractions), the copy. -/
def h2Q3OPClsW {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OPObj C x hp)
    (Gr : ℕ) : ℕ :=
  (o.F*(o.L+1)+1)*(o.nmax+2)*(Gr+2)+2*o.F+2

/-- The stage work. -/
def h2Q3OPWork {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) : ℕ :=
  o.T*o.NC*(h2Q3OPClsW o R.Gr+1)+(h2Q3OPLits R).length+o.F*(o.L+1)+1

/-- The stage cells: the tables, the literal tables, the scratch, the header and the record. -/
def h2Q3OPCells {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) : ℕ :=
  16+(h2Q3OPLits R).length+o.T*o.NC*(2*o.F+1)+o.F*(o.L+1)

/-- The word bound: codes and pointers, products `digit·Gr`, keys `< S`, the literals. -/
def h2Q3OPWord {C : MixCert} {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) : ℕ :=
  (x.n+h2QSites x hp+2)^2*(h2Q3OPS R+R.Gr+2)+((h2Q3OPLits R).map Int.natAbs).sum+
    (R.dflt.1.val+R.dflt.2.val)

/-! ## Linking -/

/-- Entry addresses of the policy procedures. -/
structure H2Q3OPAddr where
  lits : ℕ
  pcls : ℕ
  driver : ℕ

/-- A relocatable part of the policy library (as `H2Q3NIPart`). -/
structure H2Q3OPPart (m : ℕ) (own : H2Q3OPAddr → Fin m → ℕ)
    (Need Give : H2Q3OPAddr → Program → Prop) where
  lib : H2Q3OPAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3OPAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-! ## Specifications -/

/-- (Y1) `plits(out)`: the literal list `lits` at `out` (straight-line stores). -/
def H2Q3OPLitsSpec (c : ℕ) (lits : List ℤ) (A : H2Q3OPAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (out : ℕ),
    out+lits.length ≤ lim.space → Std lim → d+2 ≤ lim.depth →
    (∀ v ∈ lits, ((v.natAbs : ℕ) : ℤ) ≤ lim.word) →
    IMeets lim P A.lits d [(out : ℤ)] μ r (c*(lits.length+1))
      (fun _ μ' r' => SameOutside μ μ' out lits.length ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' out lits.length ∧ Seg μ' out lits)

/-- (Y2) `pcls(r₀, lt, polTab, entTab, τ, code, ws)`: the slots of `(τ, code)`, with the literal
tables at `lt`: the action words of `h2Q3OPSel` and the entry `h2Q3OPEnt` of the class
`h2Q3ClsOf code`. -/
def H2Q3OPClsSpec (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) (c : ℕ) (A : H2Q3OPAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OPObj C x hp)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (lt polTab entTab ws : ℕ) (τ : Fin o.T) (code : ℕ),
    o.Rec Q ps lim hn source plan b hb mem live → Seg mem lt (h2Q3OPLits R) →
    oracleLightDenseSpan live lt (h2Q3OPLits R).length → code < o.NC →
    o.fr₀ ≤ lt → o.fr₀ ≤ polTab → polTab+o.T*o.NC*o.F*2 ≤ ws → o.fr₀ ≤ entTab →
    lt+(h2Q3OPLits R).length ≤ polTab → lt+(h2Q3OPLits R).length ≤ entTab →
    entTab+o.T*o.NC ≤ ws → lt+(h2Q3OPLits R).length ≤ ws →
    polTab+o.T*o.NC*o.F*2 ≤ entTab → ws+o.F*(o.L+1)+4 ≤ lim.space →
    Std lim → d+4 ≤ lim.depth → ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.pcls d [(o.r₀ : ℤ),(lt : ℤ),(polTab : ℤ),(entTab : ℤ),(τ.val : ℤ),(code : ℤ),
      (ws : ℤ)] mem live (c*h2Q3OPClsW o R.Gr)
      (fun _ μ' r' =>
        SameOn (fun y => (y < ws ∨ ws+o.F*(o.L+1)+4 ≤ y) ∧
          (y < polTab+(τ.val*o.NC+code)*o.F*2 ∨ polTab+(τ.val*o.NC+code+1)*o.F*2 ≤ y) ∧
          y ≠ entTab+τ.val*o.NC+code) mem μ' ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' (polTab+(τ.val*o.NC+code)*o.F*2) (o.F*2) ∧
        oracleLightDenseSpan r' (entTab+τ.val*o.NC+code) 1 ∧
        μ' (entTab+τ.val*o.NC+code) = (o.ent R τ (h2Q3ClsOf (o.G.fam τ) code) : ℤ) ∧
        ∀ f : Fin o.F, Seg μ' (polTab+((τ.val*o.NC+code)*o.F+f.val)*2)
          [((o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f).1.val : ℤ),
            ((o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f).2.val : ℤ)])

/-- (Y3) **The stage body** at `driver`: cells below `fr₀` unchanged, the record is the top six
cells, `H2Q3OPPost` (the class codes `< NC` with `h2Q3S_clsOf_code_done` give `H2Q3OPolAt`). -/
def H2Q3OPDriverSpec (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) (c : ℕ) (A : H2Q3OPAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3OPObj C x hp),
    o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+8 ≤ lim.depth →
    o.fr₀+h2Q3OPCells R o ≤ lim.space → ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' : ℕ),
        t ≤ c*(h2Q3OPWork R o+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ o.fr₀ ≤ r' ∧ r'+6 ≤ o.fr₀+h2Q3OPCells R o ∧
        out.mem r' = ((r'+6 : ℕ) : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < o.fr₀, out.mem z = mem z) ∧
        H2Q3OPPost C Q ps R lim hn source plan b hb o out.mem live' r' (r'+6)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `policy`: part stubs, the kit, the stage and the composition

Part stubs (sizes from OWNER_SHELLS_POLICY_PLAN.md):
* native: Y1 `h2q3op_y1_lits` (S, ~120), Y2 `h2q3op_y2_pcls` (S/M, ~300), Y3 `h2q3op_y3_driver`
  (M, ~350);
* math: `h2q3op_cont` (M, ~250), `h2q3op_rule` (M, ~300, includes the `meanProf`/`classRate`
  bridge), `h2q3op_cost` (S, ~100), `h2q3op_caps` (S, ~120).

Proved here: `h2q3op_good` (the regular-set facts from the rule), `h2q3op_kit`,
`H2Q3OPKit.driver_spec`, `h2q3opStage`, `frontierH2Q3O_policy_of_parts`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## Math parts -/

/-- The mean profile of the units of action `a`, from a normalized profile `p`. -/
def h2Q3OPMean (C : MixCert) {F₀ L₀ : ℕ} (sel : Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree)
    (p : Fin F₀ → Fin (L₀+1) → ℝ) (a : PriceTreeReplay.MenuAction C.g C.tree) : List ℝ :=
  List.ofFn fun d : Fin (L₀+1) =>
    (∑ f ∈ Finset.univ.filter (fun f => sel f = a), p f d)/
      (Finset.univ.filter fun f => sel f = a).card

/-- The budget excesses of a policy at a normalized profile (`PolicyGood` is `≤ ε` for all `i`). -/
def h2Q3OPExc (C : MixCert) {F₀ L₀ : ℕ} (sel : Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree)
    (p : Fin F₀ → Fin (L₀+1) → ℝ) (i : Fin 3) : ℝ :=
  ∑ a, partWeight sel a*
    PriceTreeReplay.actionBudgetExcess C.g (h2Q3OPMean C sel p a) a.action i

/-- The class rate of a policy at a normalized profile (as `classRate`). -/
def h2Q3OPRate (C : MixCert) {F₀ L₀ : ℕ} (sel : Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree)
    (p : Fin F₀ → Fin (L₀+1) → ℝ) : ClassRate :=
  let r := fun a : PriceTreeReplay.MenuAction C.g C.tree =>
    Mix.actionRates C.g a.action (h2Q3OPMean C sel p a)
  let lam := partWeight sel
  let z := fun a => max 0 (r a).group
  ⟨Mix.mixZBar Finset.univ lam z, ∑ a, lam a*(r a).table, ∑ a, lam a*(r a).route,
    Mix.mixAvg Finset.univ lam z (fun a => (a.action.a : ℝ)),
    Mix.mixAvg Finset.univ lam z (fun a => (a.action.k : ℝ)),
    Mix.mixAvg Finset.univ lam z (fun a => ((r a).W : ℝ))⟩

/-- (M) **Uniform continuity on the cube.** The excesses and `Z`, `table`, `route` are continuous
in `p` (`continuous_actionBudgetExcess`, private in PriceTreeReplay, `open private` as in
FrontierH2_Q3_OwnerDecPolicy; `table`, `route`, `group` are affine in the three `mixCosts` with
the action's rational `W, k, a`, `k ≥ 1`; `max 0`, finite sums), hence uniformly continuous on
`[0,1]^{F₀×(L₀+1)}` (`IsCompact.uniformContinuousOn_of_continuous`), uniformly over the finitely
many policies. -/
theorem h2q3op_cont (C : MixCert) (F₀ L₀ : ℕ) (η : ℝ) (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (sel : Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree) (p p' : Fin F₀ → Fin (L₀+1) → ℝ),
      (∀ f d, 0 ≤ p f d ∧ p f d ≤ 1) → (∀ f d, 0 ≤ p' f d ∧ p' f d ≤ 1) →
      (∀ f d, |p f d-p' f d| ≤ δ) →
      (∀ i, |h2Q3OPExc C sel p i-h2Q3OPExc C sel p' i| ≤ η) ∧
      |(h2Q3OPRate C sel p).Z-(h2Q3OPRate C sel p').Z| ≤ η ∧
      |(h2Q3OPRate C sel p).table-(h2Q3OPRate C sel p').table| ≤ η ∧
      |(h2Q3OPRate C sel p).route-(h2Q3OPRate C sel p').route| ≤ η := by
  sorry

/-- (M) **The rule.** Proof outline:
* bridge (S): for `fam` with `F = F₀`, `fam.L = L₀ := |sizes|-1` (`UnitMatches`) and the
  normalized profile `p f d = c f d/h_f ∈ [0,1]` (`ValidCls`: `c f d ≤ shellSize ≤ h`;
  `h_f ≥ 1` once `Nh ≥ 1`, else both sides use `x/0 = 0`), `meanProf fam sel c a =
  h2Q3OPMean C sel p a` and `classRate C fam sel c` has the `Z`, `table`, `route` of
  `h2Q3OPRate C sel p` (after `Fin.cast`);
* `κ` from `hDomR`; `δ` from `h2q3op_cont` at `η := min (ε/2) κ`; `Gr := ⌈1/δ⌉₊+1`;
* two classes with the same key have `|p-p'| ≤ 1/Gr < δ` coordinatewise (floor digits);
* per key with some realizing matching valid class `(fam₀, c₀)` (`Classical.choose`): `selT key`
  the `hPolE` policy of `fam₀` at `c₀` (good at `ε/2`), `entT key` the `hDomR` entry at
  `(fam₀, selT key, c₀)`; then every class of the key is good at `ε/2+ε/2` and its rate is
  within `κ`, so the entry dominates it. -/
theorem h2q3op_rule (C : MixCert) (M : H2MMenu) (ε : ℝ) (F Nh : ℕ) (hDomR : H2MMenuDomR C M ε Nh)
    (hPolE : H2MPolExists C F Nh (ε/2)) (hε : 0 < ε) :
    ∃ R : H2Q3OPRule C F (C.g.sizes.length-1), H2Q3OPRuleGood C M ε Nh R := by
  sorry

/-- (S) **The regular-set clock**: `T·NC ≤ n+sites+1` (`H2MGeoCap`, every input),
`F(L+1)(nmax+2) ≤ polylog`, the literal tables are a constant; `h2Env ≥ n²` (`h2EnvU_le`). -/
theorem h2q3op_cost (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) : ∃ K₁ N : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OPObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3OPWork R o ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  sorry

/-- (S) **Every-input caps** (`H2MGeoCap`: `T·NC ≤ n+sites+1`, `F ≤ sites`, `L+1 ≤ |sizes|`,
`nmax ≤ n+sites`). -/
theorem h2q3op_caps (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) : ∃ s k : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OPObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Q3OPWork R o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3OPCells R o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3OPWord R x hp ≤ polyBound s k (foldedScratchOracleTask.pars x) := by
  sorry

/-- (proved) **The regular-set facts** of the rule's policy and entries: regularity at `Nb ≥ Q.N`
gives the a2 facts (`F = Q.F = F₀`, unit sizes, `UnitMatches`), and the rule property applies. -/
theorem h2q3op_good {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {M : H2MMenu} {ε : ℝ}
    {Nb F₀ L₀ Nh : ℕ} {R : H2Q3OPRule C F₀ L₀} (hR : H2Q3OPRuleGood C M ε Nh R) (hQF : Q.F = F₀)
    (hQh : Q.Nh = Nh) (hQN : Q.N ≤ Nb) {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {o : H2Q3OPObj C x hp} (hRec : o.Rec Q ps lim hn source plan b hb mem live) :
    H2Q3OPolGood C Nb M ε o.G (o.sel R) (o.ent R) := by
  intro hReg τ c hv
  obtain ⟨-,-,-,-,hDA,-,-,-⟩ := hRec
  obtain ⟨-,-,-,-,hRegF⟩ := hDA
  obtain ⟨hF,-,hNh,hUM,-⟩ := hRegF ⟨le_trans hQN hReg.1,hReg.2⟩
  exact hR (o.G.fam τ) o.D.anchor c (hF.trans hQF) (fun f => hQh ▸ hNh τ f) (hUM τ) hv

/-! ## Native parts -/

/-- (Y1, S) `plits`: straight-line stores of a literal list; the constant does not depend on
the list. -/
theorem h2q3op_y1_lits : ∃ c : ℕ, ∀ lits : List ℤ,
    Nonempty (H2Q3OPPart 1 (fun A _ => A.lits) (fun _ _ => True) (H2Q3OPLitsSpec c lits)) := by
  sorry

/-- (Y2, S/M) `pcls`. -/
theorem h2q3op_y2_pcls (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) : ∃ c : ℕ,
    Nonempty (H2Q3OPPart 1 (fun A _ => A.pcls) (fun _ _ => True) (H2Q3OPClsSpec C Q ps R c)) := by
  sorry

/-- (Y3, M) the driver: from `fr₀` the literal tables (`plits`), `polTab` (`T·NC·F·2`),
`entTab` (`T·NC`), the header `[NC,polTab,entTab]` at `pol`, the scratch, then the record. -/
theorem h2q3op_y3_driver (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) (c1 c2 : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3OPPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3OPLitsSpec c1 (h2Q3OPLits R) A P ∧ H2Q3OPClsSpec C Q ps R c2 A P)
      (H2Q3OPDriverSpec C Q ps R c)) := by
  sorry

/-! ## The kit (proved) -/

/-- All policy parts with their constants. -/
structure H2Q3OPKit (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) where
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  X1 : H2Q3OPPart 1 (fun A _ => A.lits) (fun _ _ => True) (H2Q3OPLitsSpec c1 (h2Q3OPLits R))
  X2 : H2Q3OPPart 1 (fun A _ => A.pcls) (fun _ _ => True) (H2Q3OPClsSpec C Q ps R c2)
  X3 : H2Q3OPPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3OPLitsSpec c1 (h2Q3OPLits R) A P ∧ H2Q3OPClsSpec C Q ps R c2 A P)
    (H2Q3OPDriverSpec C Q ps R c3)

/-- (proved) The kit from the parts. -/
theorem h2q3op_kit (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) : Nonempty (H2Q3OPKit C Q ps R) := by
  obtain ⟨c1, h1⟩ := h2q3op_y1_lits
  obtain ⟨X1⟩ := h1 (h2Q3OPLits R)
  obtain ⟨c2, ⟨X2⟩⟩ := h2q3op_y2_pcls C Q ps R
  obtain ⟨c3, ⟨X3⟩⟩ := h2q3op_y3_driver C Q ps R c1 c2
  exact ⟨⟨c1,c2,c3,X1,X2,X3⟩⟩

namespace H2Q3OPKit

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}
  (K : H2Q3OPKit C Q ps R)

def o2 : ℕ := K.X1.len
def o3 : ℕ := K.o2+K.X2.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3OPAddr where
  lits := base+K.X1.ent 0
  pcls := base+K.o2+K.X2.ent 0
  driver := base+K.o3+K.X3.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.X1.lib (K.addr base) ++ (K.X2.lib (K.addr base) ++ K.X3.lib (K.addr base))

/-- (proved) The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3OPDriverSpec C Q ps R K.c3 (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨h1, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2, h3⟩ := h2Q3S_installed_append h
  simp only [K.X1.hlen, K.X2.hlen] at h2 h3
  have g1 : H2Q3OPLitsSpec K.c1 (h2Q3OPLits R) A P :=
    K.X1.spec A P base (fun i => by fin_cases i; rfl) h1 trivial
  have g2 : H2Q3OPClsSpec C Q ps R K.c2 A P := K.X2.spec A P (base+K.o2)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2]) h2) trivial
  exact K.X3.spec A P (base+K.o3) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3]; omega) h3) ⟨g1, g2⟩

end H2Q3OPKit

/-! ## The stage (proved) -/

set_option maxHeartbeats 4000000 in
/-- (proved) The policy stage from the kit, the regular-set cost, the caps and the rule facts. -/
def h2q3opStage (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) (K : H2Q3OPKit C Q ps R) (K₁ N s k : ℕ)
    (hcost : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OPObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3OPWork R o ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OPObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Q3OPWork R o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3OPCells R o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3OPWord R x hp ≤ polyBound s k (foldedScratchOracleTask.pars x))
    (hgood : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OPObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      H2Q3OPolGood C Nb M ε o.G (o.sel R) (o.ent R)) :
    H2QStage (H2Q3OCat C Q ps) (H2Q3OPol C Q Nb M ε ps) where
  lib := K.lib
  entry := K.o3+K.X3.ent 0
  K := K.c3*(K₁+1)
  N := N
  g pars := K.c3*(polyBound s k pars+1)
  need pars := ⟨polyBound (s+7) k pars, polyBound (s+7) k pars, 8⟩
  need_poly := ⟨s+7, k, fun pars => ⟨le_rfl, le_rfl, by
    show 8 ≤ polyBound (s+7) k pars
    have := h2Q3S_polyBound_ge (s+7) k pars
    have h7 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨o, rfl, rfl, hRec⟩ := h2q3op_pre_iff.mp hPre
    obtain ⟨hWk, hCl, hWd⟩ := hcap lim x hp hn source plan b hb mem live o hRec
    have hW := hNeed.word
    have hC := hNeed.cells
    have hSp := hNeed.space
    have hD := hNeed.depth
    simp only at hW hC hD
    set pars := foldedScratchOracleTask.pars x with hpars
    have hle := h2Q3S_polyBound_le s k pars
    have h2s := h2Q3S_polyBound_ge (s+7) k pars
    have h27 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstd : Std lim := ⟨hSp, by
      have : ((100 : ℕ) : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast (by omega)
      push_cast at this
      linarith⟩
    have hwd : ∀ n : ℕ, n ≤ polyBound s k pars → (n : ℤ) ≤ lim.word := by
      intro n hn'
      have : (n : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast hn'.trans hle
      linarith
    obtain ⟨body,hbody,out,t,live',r',ht,hexec,hret,hfr,hcells,hrec,hlive,hkeep,hVals⟩ :=
      K.driver_spec hInst lim d x hp hn source plan b hb mem live o hRec hstd (by omega)
        (by have := hCl.trans hle; omega) (hwd _ hWd)
    have hc2 := hCl.trans hle
    refine ⟨body, ?_, out, t, live', r', r'+6, ?_, hexec, hret, hfr, by omega,
      (show r'+6 ≤ o.fr₀+polyBound (s+7) k pars by omega), hrec, hlive, hkeep,
      h2q3op_post hVals (hgood lim x hp hn source plan b hb mem live o hRec)⟩
    · simpa [H2Q3OPKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hRg
      · have hWk' : h2Q3OPWork R o ≤ K₁*(h2Env pars+1) :=
          hcost lim x hp hn source plan b hb mem live o hRec hRg
        have h2 := Nat.mul_le_mul_left K.c3 (Nat.add_le_add_right hWk' 1)
        rw [Nat.add_zero]
        have h4 : K.c3*(K₁*(h2Env pars+1)+1) ≤ K.c3*(K₁+1)*(h2Env pars+1) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; nlinarith
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.c3 (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.c3*(polyBound s k pars+1)) (K.c3*(K₁+1)*(h2Env pars+1))
        omega

/-- (policy, proved from the parts) -/
theorem frontierH2Q3O_policy_of_parts : type_of% @frontierH2Q3O_policy :=
  fun C ps M ε F Nh _Cp _Cs _hCost hDomR hPolE hε => by
  obtain ⟨R, hR⟩ := h2q3op_rule C M ε F Nh hDomR hPolE hε
  refine ⟨0, fun Q Nb hQF hQh _ hQN => ?_⟩
  obtain ⟨K₁, N, hcost⟩ := h2q3op_cost C Q ps R
  obtain ⟨s, k, hcap⟩ := h2q3op_caps C Q ps R
  obtain ⟨K⟩ := h2q3op_kit C Q ps R
  exact ⟨h2q3opStage C Q Nb M ε ps R K K₁ N s k hcost hcap
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hRec => h2q3op_good hR hQF hQh hQN hRec)⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3O_policy_of_parts

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: atoms of the shells record
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The atoms of the record: `F ≥ 1`, `T ≥ 1`, `F ≤ sites`, `L+1 ≤ |sizes|`, `T·NC ≤ n+sites+1`,
`nmax+1 ≤ NC`, and `F = Q.F` on the regular set. -/
theorem h2q3opx_atoms {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3OPObj C x hp)
    (h : o.Rec Q ps lim hn source plan b hb mem live) :
    0 < o.F ∧ o.F ≤ h2QSites x hp ∧ 0 < o.T ∧ o.L+1 ≤ C.g.sizes.length ∧
    o.T*o.NC ≤ x.n+h2QSites x hp+1 ∧ o.nmax+1 ≤ o.NC ∧
    (h2Regular Q.N (foldedScratchOracleTask.pars x) → o.F = Q.F) := by
  obtain ⟨-, -, -, -, hD, hLn, -⟩ := h
  obtain ⟨hF, -, hcap, -, hreg⟩ := hD
  have hT : 0 < o.T := by
    by_contra hT
    have hT0 : o.T = 0 := Nat.eq_zero_of_not_pos hT
    have := o.G.pick (fun _ => none)
    rw [hT0] at this
    exact this.elim0
  have hτ0 : Fin o.T := ⟨0, hT⟩
  have hLℓ : o.L+1 ≤ C.g.sizes.length := by
    have := (hcap.2 hτ0).1
    rwa [(hLn hτ0).1] at this
  have hcap2 := (hcap.2 hτ0).2
  rw [(hLn hτ0).2, (hLn hτ0).1] at hcap2
  have hexp : 1 ≤ o.F*(o.L+1) := Nat.mul_pos hF (Nat.succ_pos _)
  have hpow : o.nmax+1 ≤ o.NC := by
    show _ ≤ (o.nmax+1)^(o.F*(o.L+1))
    calc o.nmax+1 = (o.nmax+1)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hexp
  exact ⟨hF, hcap.1, hT, hLℓ, hcap2, hpow, fun hR => (hreg hR).1⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsFmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`: sub-skeleton of `frontierH2Q3K_tabs` (formats)

`tabs : H2Q3DWords → H2Q3KTabs` is four sequential native stages (`H2QStage.seq`), so each stage
has its own small loop and record. Every record starts `[fr, rw, …]` with the words record at
`rw` (below `frw ≤ r`), and every table lies below the record that points to it.

| stage | Pre → Post | new record | work |
|---|---|---|---|
| `pow` | `H2Q3DWords → TabP` | `[fr,rw,powT,mid,cut,reqs]` | `mid` (`pcClog4Body`, as `h2q3wc_partB_iends`), `cut = 2·mid·8024864471460624/10^17+1`, `reqs = len·(2·pcW+1)`, `powT = powList 2 (10·(2·mid)+3)` by doubling |
| `rep` | `TabP → TabR` | `[fr,rw,powT,mid,cut,repT]` | `repT`: `tags·cols` cells `-1`, then `repT[req z·cols+job z] := z` for `z < reqs` (last writer wins; no multiplication of unbounded words, `req z·cols` by `mul`, bounded by the volume cap) |
| `off` | `TabR → TabO` | `[fr,rw,powT,mid,cut,repT,offT,count]` | `offT`: masks by an odometer over the site bits, group counts against `capTab` through `siteTab`, `4^(sites-|mask|)` or `0`, prefix sums; `count = offT[2^sites]` |
| `ord` | `TabO → H2Q3KTabs` | `[fr,rw,repT,ordT,offT,powT,count,mid,cut,b]` | `ordT`: per mask block `[offT[c],offT[c+1])`, the cell is `sites - |mask| - 2·outer` (truncated), `b` from frame local 0 |

Clocks: `c·(reqs+tags·cols+2^sites·(sites+1)·(nG+1)+count·(sites+1)+mid+1+n)` (the `n` is the
`x.len` loop of `pow`); on the regular set `h2Q3K_fillCost` bounds all of it (`nG ≤ sites+1`,
`2^sites ≤ count`, `n ≤ h2EnvU`); off it every term is below `polyBound s k pars`
(`count ≤ 5^sites ≤ W`, `tags·cols ≤ polyBound` from the volume cap since `count ≥ 1`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The words part shared by every intermediate record: the record `rec` at `r`, the words record
at `rw` below it. -/
def H2Q3KTabHead (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (r fr : ℕ) (rec : List ℤ) (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp))
    (rw frw r₁ fr₁ dsc : ℕ) : Prop :=
  Seg mem r rec ∧ oracleLightDenseSpan live r rec.length ∧ frw ≤ r ∧ r+rec.length ≤ fr ∧
    H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem live D e r₁ fr₁ dsc rw frw

/-- The powers of two table. -/
def H2Q3KPowAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (mem : ℕ → ℤ) (live : Set ℤ)
    (powT fr : ℕ) : Prop :=
  powT+walshRedistributionWeightBits (2*mid x hp) ≤ fr ∧
  oracleLightDenseSpan live powT (walshRedistributionWeightBits (2*mid x hp)) ∧
  Seg mem powT (powList 2 (walshRedistributionWeightBits (2*mid x hp)))

open Classical in
/-- The mask-block offsets. -/
def H2Q3KOffAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (offT fr : ℕ) : Prop :=
  letI := D.fin
  letI := D.ord
  offT+(2^h2QSites x hp+1) ≤ fr ∧ oracleLightDenseSpan live offT (2^h2QSites x hp+1) ∧
  (∀ m < 2^h2QSites x hp+1, mem (offT+m) =
    (((alignedBlockOffsets (alignedMaskBlockSize D.sites D.cap)).toList.getD m 0 : ℕ) : ℤ))

open Classical in
/-- The orders. -/
def H2Q3KOrdAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (ordT fr : ℕ) : Prop :=
  letI := D.fin
  letI := D.ord
  ordT+D.count ≤ fr ∧ oracleLightDenseSpan live ordT D.count ∧
  (∀ j : Fin D.count, mem (ordT+j.val) =
    (((ordinaryLeafSites (h2Q3KLeaf D j)).card-2*outer x hp : ℕ) : ℤ))

open Classical in
/-- (proved) The static tables are the three pieces. -/
theorem H2Q3KStaticAt_iff {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (ordT offT powT fr : ℕ) :
    H2Q3KStaticAt D mem live ordT offT powT fr ↔
      H2Q3KOrdAt D mem live ordT fr ∧ H2Q3KOffAt D mem live offT fr ∧
        H2Q3KPowAt x hp mem live powT fr := by
  unfold H2Q3KStaticAt H2Q3KOrdAt H2Q3KOffAt H2Q3KPowAt
  constructor
  · rintro ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3⟩
    exact ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩
  · rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩
    exact ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3⟩

/-- After `pow`: `[fr,rw,powT,mid,cut,reqs]`. -/
def H2Q3KTabP (Q : H2MDictReq) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rw frw r₁ fr₁ dsc powT : ℕ) (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)),
    H2Q3KTabHead Q ps lim x hp hn source plan b hb mem live r fr
      [(fr : ℤ),(rw : ℤ),(powT : ℤ),(mid x hp : ℤ),(selectorLowFullFoldCutoff (mid x hp) : ℤ),
        (h2QReqs x hp : ℤ)] D e rw frw r₁ fr₁ dsc ∧
    H2Q3KPowAt x hp mem live powT r

/-- After `rep`: `[fr,rw,powT,mid,cut,repT]`. -/
def H2Q3KTabR (Q : H2MDictReq) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rw frw r₁ fr₁ dsc powT repT : ℕ) (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)),
    H2Q3KTabHead Q ps lim x hp hn source plan b hb mem live r fr
      [(fr : ℤ),(rw : ℤ),(powT : ℤ),(mid x hp : ℤ),(selectorLowFullFoldCutoff (mid x hp) : ℤ),
        (repT : ℤ)] D e rw frw r₁ fr₁ dsc ∧
    H2Q3KPowAt x hp mem live powT r ∧ H2Q3KRepAt D mem live repT r

/-- After `off`: `[fr,rw,powT,mid,cut,repT,offT,count]`. -/
def H2Q3KTabO (Q : H2MDictReq) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rw frw r₁ fr₁ dsc powT repT offT : ℕ) (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)),
    H2Q3KTabHead Q ps lim x hp hn source plan b hb mem live r fr
      [(fr : ℤ),(rw : ℤ),(powT : ℤ),(mid x hp : ℤ),(selectorLowFullFoldCutoff (mid x hp) : ℤ),
        (repT : ℤ),(offT : ℤ),(D.count : ℤ)] D e rw frw r₁ fr₁ dsc ∧
    H2Q3KPowAt x hp mem live powT r ∧ H2Q3KRepAt D mem live repT r ∧ H2Q3KOffAt D mem live offT r

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`: frame of the words record
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem H2Q3KWordsAt.frame {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {D : H2ADict x hp} {e : D.I ≃ Fin (h2QSites x hp)} {r₁ fr₁ dsc r fr : ℕ}
    (h : H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem live D e r₁ fr₁ dsc r fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem' live' D e r₁ fr₁ dsc r fr := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1.congr fun i hi => hSame _ (by simp at hi; omega), h2q3_dense_mono hLive h2, h3, h4,
    h5.frame (fun z hz => hSame z (by omega)) hLive,
    h6.frame (fun z hz => hSame z (by omega)) hLive, h7, h8, h9, h10⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsRepLoops` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `rep`: the two loops (fill with `-1`, scatter the requests)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Loop 1 body (counter register 14): `mem[fr+i] := -1`, with `fr` in register 2. -/
def h2q3ktFillBody : List Sm := [.stm1 (v 2 +' v 14) (k 0)]

/-- Loop 2 body: `t := reqTab[i]` (reg 15), `c := jobTab[i]` (reg 16), `mem[fr+t·cols+c] := i`. -/
def h2q3ktScatBody : List Sm :=
  [.ld 15 (v 9 +' v 14), .ld 16 (v 10 +' v 14), .st ((v 2 +' (v 15 *' v 5)) +' v 16) (v 14)]

def ktFillMem (μ : ℕ → ℤ) (fr j : ℕ) : ℕ → ℤ :=
  fun z => if fr ≤ z ∧ z < fr+j then -1 else μ z

section

variable (E : SmEnv)

theorem kt_fill_iter (s0 : SlSt) (fr : ℕ) (h2 : s0.ρ 2 = fr) :
    ∀ j, (∀ x, x ≠ 14 → (smIter E h2q3ktFillBody 14 s0 j).ρ x = s0.ρ x) ∧
      (smIter E h2q3ktFillBody 14 s0 j).ρ 14 = j ∧
      (smIter E h2q3ktFillBody 14 s0 j).μ = ktFillMem s0.μ fr j ∧
      s0.r ⊆ (smIter E h2q3ktFillBody 14 s0 j).r ∧
      m3cells fr j ⊆ (smIter E h2q3ktFillBody 14 s0 j).r := by
  intro j
  induction j with
  | zero =>
    simp only [smIter]
    refine ⟨fun x hx => by simp [Function.update_apply, hx], by simp, ?_, Set.Subset.refl _, ?_⟩
    · funext z; simp [ktFillMem]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      omega
  | succ j ih =>
    obtain ⟨h0, h1, hm, hr, hc⟩ := ih
    simp only [smIter]
    generalize smIter E h2q3ktFillBody 14 s0 j = s at *
    have h2' : s.ρ 2 = fr := by rw [h0 2 (by norm_num), h2]
    simp only [smRun, h2q3ktFillBody, Sm.step, slEv, Function.update_apply, h1, h2']
    refine ⟨fun x hx => by simp [hx, h0 x hx], by simp, ?_, fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
    · funext z
      by_cases hz : z = fr+j
      · subst hz; simp [ktFillMem]
      · rw [Function.update_of_ne hz, hm]; simp only [ktFillMem]
        by_cases h3 : fr ≤ z ∧ z < fr+(j+1)
        · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((fr+j : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

/-- The scatter invariant. `tf`, `cf` are the request tags and columns; `idx z = tf z·cols+cf z`. -/
def KtScatInv (μ0 μ : ℕ → ℤ) (fr N : ℕ) (idx : ℕ → ℕ) (j : ℕ) : Prop :=
  (∀ a, (a < fr ∨ fr+N ≤ a) → μ a = μ0 a) ∧
  ∀ q < N, ((∃ z < j, idx z = q) → ∃ z < j, idx z = q ∧ μ (fr+q) = z) ∧
    ((∀ z < j, idx z ≠ q) → μ (fr+q) = μ0 (fr+q))

theorem kt_scat_iter (s0 : SlSt) (fr N cols reqTab jobTab : ℕ) (tf cf : ℕ → ℕ)
    (h2 : s0.ρ 2 = fr) (h5 : s0.ρ 5 = cols) (h9 : s0.ρ 9 = reqTab) (h10 : s0.ρ 10 = jobTab)
    (reqs : ℕ) (hrt : ∀ z < reqs, s0.μ (reqTab+z) = tf z) (hjt : ∀ z < reqs, s0.μ (jobTab+z) = cf z)
    (hlt : ∀ z < reqs, reqTab+z < fr ∧ jobTab+z < fr)
    (hN : ∀ z < reqs, tf z*cols+cf z < N) :
    ∀ j, j ≤ reqs → (∀ x, x ≠ 14 → x ≠ 15 → x ≠ 16 → (smIter E h2q3ktScatBody 14 s0 j).ρ x = s0.ρ x) ∧
      (smIter E h2q3ktScatBody 14 s0 j).ρ 14 = j ∧
      KtScatInv s0.μ (smIter E h2q3ktScatBody 14 s0 j).μ fr N (fun z => tf z*cols+cf z) j ∧
      s0.r ⊆ (smIter E h2q3ktScatBody 14 s0 j).r := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter]
    refine ⟨fun x hx _ _ => by simp [Function.update_apply, hx], by simp, ⟨fun a _ => rfl, ?_⟩,
      Set.Subset.refl _⟩
    intro q hq
    exact ⟨fun ⟨z, hz, _⟩ => absurd hz (by omega), fun _ => rfl⟩
  | succ j ih =>
    intro hjr
    obtain ⟨h0, h1, ⟨hi1, hi2⟩, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3ktScatBody 14 s0 j = s at *
    have e2 : s.ρ 2 = fr := by rw [h0 2 (by norm_num) (by norm_num) (by norm_num), h2]
    have e5 : s.ρ 5 = cols := by rw [h0 5 (by norm_num) (by norm_num) (by norm_num), h5]
    have e9 : s.ρ 9 = reqTab := by rw [h0 9 (by norm_num) (by norm_num) (by norm_num), h9]
    have e10 : s.ρ 10 = jobTab := by rw [h0 10 (by norm_num) (by norm_num) (by norm_num), h10]
    obtain ⟨l1, l2⟩ := hlt j (by omega)
    have m1 : s.μ (reqTab+j) = tf j := by rw [hi1 _ (Or.inl l1), hrt j (by omega)]
    have m2 : s.μ (jobTab+j) = cf j := by rw [hi1 _ (Or.inl l2), hjt j (by omega)]
    simp +decide only [smRun, h2q3ktScatBody, Sm.step, slEv, Function.update_apply, h1, e2, e5, e9,
      e10, m1, m2, Int.toNat_natCast, add_assoc, ite_true, ite_false]
    beta_reduce at *
    have hNj := hN j (by omega)
    refine ⟨fun x hx h15 h16 => by simp [hx, h15, h16, h0 x hx h15 h16], by simp, ⟨?_, ?_⟩,
      fun z hz => Set.mem_insert_of_mem _ (hr hz)⟩
    · intro a ha
      rw [Function.update_of_ne (by omega), hi1 a ha]
    · intro q hq
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hz, hzq⟩
        by_cases hq' : tf j*cols+cf j = q
        · exact ⟨j, by omega, hq', by rw [← hq']; simp⟩
        · have hzj : z < j := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hz with h | h
            · exact h
            · exact absurd (by rw [h] at hzq; exact hzq) hq'
          obtain ⟨z', hz', hzq', hv⟩ := (hi2 q hq).1 ⟨z, hzj, hzq⟩
          exact ⟨z', by omega, hzq', by rw [Function.update_of_ne (by omega), hv]⟩
      · intro hall
        have hne : tf j*cols+cf j ≠ q := hall j (by omega)
        rw [Function.update_of_ne (by omega)]
        exact (hi2 q hq).2 fun z hz => hall z (by omega)

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsRepCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `rep`: the code and its first block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- No calls: any environment. -/
def ktE : SmEnv := ⟨fun _ _ _ => 0, fun _ _ μ => μ, fun _ _ r => r, fun _ _ => 0⟩

/-- Registers `3 rw, 4 tags, 5 cols, 6 N, 7 reqs, 8 dsc, 9 reqTab, 10 jobTab, 11 powT, 12 mid,
13 cut`. -/
def h2q3ktRepPre : List Sm :=
  [.ld 3 (v 1 +' k 1), .ld 4 (v 3 +' k 3), .ld 5 (v 3 +' k 4), .set 6 (v 4 *' v 5),
   .ld 7 (v 1 +' k 5), .ld 8 (v 3 +' k 2), .ld 9 (v 8 +' k 5), .ld 10 (v 8 +' k 6),
   .ld 11 (v 1 +' k 2), .ld 12 (v 1 +' k 3), .ld 13 (v 1 +' k 4)]

/-- The record `[fr', rw, powT, mid, cut, repT]` at `fr+N`, returned. -/
def h2q3ktRepPost : List Sm :=
  [.set 17 (v 2 +' v 6), .st (v 17) (v 17 +' k 6), .st (v 17 +' k 1) (v 3),
   .st (v 17 +' k 2) (v 11), .st (v 17 +' k 3) (v 12), .st (v 17 +' k 4) (v 13),
   .st (v 17 +' k 5) (v 2), .set 0 (v 17)]

def h2q3ktRepBody : Stmt :=
  (smStmt h2q3ktRepPre ;; (Stmt.for 14 (v 6) (smStmt h2q3ktFillBody) ;; smStmt [])) ;;
  (smStmt [] ;; (Stmt.for 14 (v 7) (smStmt h2q3ktScatBody) ;; smStmt h2q3ktRepPost))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem kt_pre {b r fr rw powT mid cut reqs dsc tags cols reqTab jobTab : ℕ} {mem : ℕ → ℤ}
    {live : Set ℤ} (hrf : r+6 ≤ fr) (hfr : fr ≤ lim.space) (hrw : rw+5 < fr) (hdsc : dsc+7 < fr)
    (m1 : mem (r+1) = rw) (m2 : mem (r+2) = powT) (m3 : mem (r+3) = mid) (m4 : mem (r+4) = cut)
    (m5 : mem (r+5) = reqs) (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (l3 : ((r+3 : ℕ) : ℤ) ∈ live) (l4 : ((r+4 : ℕ) : ℤ) ∈ live) (l5 : ((r+5 : ℕ) : ℤ) ∈ live)
    (n2 : mem (rw+2) = dsc) (n3 : mem (rw+3) = tags) (n4 : mem (rw+4) = cols)
    (k2 : ((rw+2 : ℕ) : ℤ) ∈ live) (k3 : ((rw+3 : ℕ) : ℤ) ∈ live) (k4 : ((rw+4 : ℕ) : ℤ) ∈ live)
    (q5 : mem (dsc+5) = reqTab) (q6 : mem (dsc+6) = jobTab)
    (j5 : ((dsc+5 : ℕ) : ℤ) ∈ live) (j6 : ((dsc+6 : ℕ) : ℤ) ∈ live) (B : ℕ) (hB : fr+1 ≤ B) (hNB : tags*cols ≤ B) :
    smOk ktE lim P d B h2q3ktRepPre (m3init [b,r,fr] mem live) ∧
    (let ρ := (smRun ktE h2q3ktRepPre (m3init [b,r,fr] mem live)).ρ;
      ρ 1 = r ∧ ρ 2 = fr ∧ ρ 3 = rw ∧ ρ 5 = cols ∧ ρ 6 = tags*cols ∧ ρ 7 = reqs ∧ ρ 9 = reqTab ∧
        ρ 10 = jobTab ∧ ρ 11 = powT ∧ ρ 12 = mid ∧ ρ 13 = cut) ∧
    (smRun ktE h2q3ktRepPre (m3init [b,r,fr] mem live)).μ = mem ∧
    (smRun ktE h2q3ktRepPre (m3init [b,r,fr] mem live)).r = live := by
  simp +decide only [smOk, smRun, h2q3ktRepPre, Sm.ok, Sm.step, slEv, slRok, m3init,
    Function.update_apply, m1, m2, m3, m4, m5, n2, n3, n4, q5, q6, Int.toNat_natCast, List.getD_cons_succ,
    List.getD_cons_zero, List.getD_nil, ite_true, ite_false]
  refine ⟨?_, ?_⟩
  · and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _
  · and_intros <;> first | rfl | trivial

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsRepBlock` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `rep`: the scatter block and the record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The record. -/
theorem kt_post {B fr N rw powT mid cut : ℕ} (sB : SlSt) (hsp : fr+N+6 ≤ lim.space)
    (hBs : lim.space ≤ B)
    (e2 : sB.ρ 2 = fr) (e3 : sB.ρ 3 = rw) (e6 : sB.ρ 6 = N) (e11 : sB.ρ 11 = powT)
    (e12 : sB.ρ 12 = mid) (e13 : sB.ρ 13 = cut) :
    smOk ktE lim P d B h2q3ktRepPost sB ∧ (smRun ktE h2q3ktRepPost sB).ρ 0 = fr+N ∧
    (∀ z, (z < fr+N ∨ fr+N+6 ≤ z) → (smRun ktE h2q3ktRepPost sB).μ z = sB.μ z) ∧
    Seg (smRun ktE h2q3ktRepPost sB).μ (fr+N)
      [((fr+N+6 : ℕ) : ℤ), (rw : ℤ), (powT : ℤ), (mid : ℤ), (cut : ℤ), (fr : ℤ)] ∧
    sB.r ⊆ (smRun ktE h2q3ktRepPost sB).r ∧
    (∀ i < 6, ((fr+N+i : ℕ) : ℤ) ∈ (smRun ktE h2q3ktRepPost sB).r) := by
  simp +decide only [smOk, smRun, h2q3ktRepPost, Sm.ok, Sm.step, slEv, slRok,
    Function.update_apply, e2, e3, e6, e11, e12, e13, ite_true, ite_false, add_assoc]
  refine ⟨?_, trivial, ?_, ?_, ?_, ?_⟩
  · and_intros <;> first | trivial | omega
  · intro z hz
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Function.update_apply, List.getElem_cons_zero, List.getElem_cons_succ] <;> split_ifs <;> first | rfl | (exfalso; omega) | skip
  · intro z hz
    simp [hz]
  · intro i hi
    interval_cases i <;> simp

/-- The scatter block, from the state `s2` after the fill. -/
theorem kt_block2 {B fr N rw powT mid cut reqs cols reqTab jobTab : ℕ} {mem : ℕ → ℤ}
    {live : Set ℤ} (tf cf : ℕ → ℕ) (hB : (B : ℤ) ≤ lim.word) (hBs : lim.space ≤ B)
    (hsp : fr+N+6 ≤ lim.space) (s2 : SlSt) (r0 : Set ℤ) (hr0 : s2.r ⊆ r0)
    (e2 : s2.ρ 2 = fr) (e3 : s2.ρ 3 = rw) (e5 : s2.ρ 5 = cols) (e6 : s2.ρ 6 = N)
    (e7 : s2.ρ 7 = reqs) (e9 : s2.ρ 9 = reqTab) (e10 : s2.ρ 10 = jobTab) (e11 : s2.ρ 11 = powT)
    (e12 : s2.ρ 12 = mid) (e13 : s2.ρ 13 = cut) (hμ : s2.μ = ktFillMem mem fr N)
    (hr : live ⊆ s2.r) (hrt : ∀ z < reqs, mem (reqTab+z) = tf z)
    (hjt : ∀ z < reqs, mem (jobTab+z) = cf z) (hlt : ∀ z < reqs, reqTab+z < fr ∧ jobTab+z < fr)
    (hlv : ∀ z < reqs, ((reqTab+z : ℕ) : ℤ) ∈ live ∧ ((jobTab+z : ℕ) : ℤ) ∈ live)
    (hN : ∀ z < reqs, tf z*cols+cf z < N) (hrq : (reqs : ℤ) ≤ lim.word) :
    ∃ sF : SlSt, IEnds lim P d (smStmt [] ;; (Stmt.for 14 (v 7) (smStmt h2q3ktScatBody) ;;
        smStmt h2q3ktRepPost)) s2.σ r0 (smCost ktE [] s2 + 1000+120*reqs) (fun σ' r' =>
      σ' = sF.σ ∧ sF.r ⊆ r') ∧ sF.ρ 0 = fr+N ∧ s2.r ⊆ sF.r ∧
      (∀ z, (z < fr ∨ fr+N+6 ≤ z) → sF.μ z = mem z) ∧
      (∀ i < 6, ((fr+N+i : ℕ) : ℤ) ∈ sF.r) ∧
      Seg sF.μ (fr+N) [((fr+N+6 : ℕ) : ℤ), (rw : ℤ), (powT : ℤ), (mid : ℤ), (cut : ℤ), (fr : ℤ)] ∧
      (∀ q < N, ((∃ z < reqs, tf z*cols+cf z = q) → ∃ z < reqs, tf z*cols+cf z = q ∧
          sF.μ (fr+q) = z) ∧
        ((∀ z < reqs, tf z*cols+cf z ≠ q) → sF.μ (fr+q) = -1)) := by
  have hit := kt_scat_iter ktE s2 fr N cols reqTab jobTab tf cf e2 e5 e9 e10 reqs
    (fun z hz => by rw [hμ]; simp only [ktFillMem]; rw [if_neg (by have := hlt z hz; omega)]; exact hrt z hz)
    (fun z hz => by rw [hμ]; simp only [ktFillMem]; rw [if_neg (by have := hlt z hz; omega)]; exact hjt z hz)
    hlt hN
  have hw : (B : ℤ) ≤ lim.word := hB
  have hcost : ∀ s, smCost ktE h2q3ktScatBody s ≤ 100 := by
    intro s; simp [smCost, h2q3ktScatBody, Sm.cost, Expr.cost]
  have hcostP : ∀ s, smCost ktE h2q3ktRepPost s ≤ 100 := by
    intro s; simp [smCost, h2q3ktRepPost, Sm.cost, Expr.cost]
  have hrt2 : ∀ z < reqs, s2.μ (reqTab+z) = tf z := fun z hz => by
    rw [hμ]; simp only [ktFillMem]; rw [if_neg (by have := hlt z hz; omega)]; exact hrt z hz
  have hjt2 : ∀ z < reqs, s2.μ (jobTab+z) = cf z := fun z hz => by
    rw [hμ]; simp only [ktFillMem]; rw [if_neg (by have := hlt z hz; omega)]; exact hjt z hz
  have hit := kt_scat_iter ktE s2 fr N cols reqTab jobTab tf cf e2 e5 e9 e10 reqs hrt2 hjt2 hlt hN
  obtain ⟨F0, F1, ⟨F2a, F2b⟩, Fr⟩ := hit reqs le_rfl
  have f2 : (smIter ktE h2q3ktScatBody 14 s2 reqs).ρ 2 = fr := by rw [F0 2 (by norm_num) (by norm_num) (by norm_num), e2]
  have f3 : (smIter ktE h2q3ktScatBody 14 s2 reqs).ρ 3 = rw := by rw [F0 3 (by norm_num) (by norm_num) (by norm_num), e3]
  have f6 : (smIter ktE h2q3ktScatBody 14 s2 reqs).ρ 6 = N := by rw [F0 6 (by norm_num) (by norm_num) (by norm_num), e6]
  have f11 : (smIter ktE h2q3ktScatBody 14 s2 reqs).ρ 11 = powT := by rw [F0 11 (by norm_num) (by norm_num) (by norm_num), e11]
  have f12 : (smIter ktE h2q3ktScatBody 14 s2 reqs).ρ 12 = mid := by rw [F0 12 (by norm_num) (by norm_num) (by norm_num), e12]
  have f13 : (smIter ktE h2q3ktScatBody 14 s2 reqs).ρ 13 = cut := by rw [F0 13 (by norm_num) (by norm_num) (by norm_num), e13]
  obtain ⟨pk, p0, pμ, pSeg, pr, pc⟩ := kt_post (lim := lim) (P := P) (d := d) (B := B)
    (smIter ktE h2q3ktScatBody 14 s2 reqs) hsp hBs f2 f3 f6 f11 f12 f13
  have hbody : ∀ a ∈ h2q3ktScatBody, a.dest ≠ some 14 := by
    simp [h2q3ktScatBody, Sm.dest]
  have hhi : ∀ j ≤ reqs, slRok (smIter ktE h2q3ktScatBody 14 (smRun ktE [] s2) j).ρ B (v 7) ∧
      slEv (smIter ktE h2q3ktScatBody 14 (smRun ktE [] s2) j).ρ (v 7) = reqs := fun j hj =>
    ⟨by simp [slRok], by simp only [slEv, smRun]; rw [(hit j hj).1 7 (by norm_num) (by norm_num) (by norm_num), e7]⟩
  have hok : ∀ j < reqs, smOk ktE lim P d B h2q3ktScatBody (smIter ktE h2q3ktScatBody 14 (smRun ktE [] s2) j) := by
    intro j hj
    obtain ⟨g0, g1, ⟨gi1, gi2⟩, gr⟩ := hit j hj.le
    simp only [smRun]
    generalize smIter ktE h2q3ktScatBody 14 s2 j = s at *
    have g2 : s.ρ 2 = fr := by rw [g0 2 (by norm_num) (by norm_num) (by norm_num), e2]
    have g5 : s.ρ 5 = cols := by rw [g0 5 (by norm_num) (by norm_num) (by norm_num), e5]
    have g9 : s.ρ 9 = reqTab := by rw [g0 9 (by norm_num) (by norm_num) (by norm_num), e9]
    have g10 : s.ρ 10 = jobTab := by rw [g0 10 (by norm_num) (by norm_num) (by norm_num), e10]
    obtain ⟨l1, l2⟩ := hlt j hj
    have m1 : s.μ (reqTab+j) = tf j := by rw [gi1 _ (Or.inl l1), hrt2 j hj]
    have m2 : s.μ (jobTab+j) = cf j := by rw [gi1 _ (Or.inl l2), hjt2 j hj]
    have hv1 : ((reqTab+j : ℕ) : ℤ) ∈ s.r := gr (hr (hlv j hj).1)
    have hv2 : ((jobTab+j : ℕ) : ℤ) ∈ s.r := gr (hr (hlv j hj).2)
    have hNj := hN j hj
    simp +decide only [smOk, h2q3ktScatBody, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, g1,
      g2, g5, g9, g10, m1, m2, Int.toNat_natCast, add_assoc, ite_true, ite_false]
    and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _
  have hI := smProc3_iends (lim := lim) (P := P) (d := d) ktE hB [] h2q3ktRepPost h2q3ktScatBody 14
    (v 7) reqs s2 r0 hr0 trivial hbody hhi hok pk hrq
  refine ⟨smRun ktE h2q3ktRepPost (smIter ktE h2q3ktScatBody 14 s2 reqs), hI.mono ?_ (fun σ r h => h), p0, Fr.trans pr, ?_, pc, pSeg, ?_⟩
  · have h1 : ∑ j ∈ Finset.range reqs, ((v 7).cost + smCost ktE h2q3ktScatBody
        (smIter ktE h2q3ktScatBody 14 (smRun ktE [] s2) j) + 7) ≤ reqs * 108 := by
      have := Finset.sum_le_card_nsmul (Finset.range reqs) (fun j => (v 7).cost + smCost ktE
        h2q3ktScatBody (smIter ktE h2q3ktScatBody 14 (smRun ktE [] s2) j) + 7) 108 (fun j _ => by
          have := hcost (smIter ktE h2q3ktScatBody 14 (smRun ktE [] s2) j)
          simp [Expr.cost]; omega)
      simpa using this
    have h2 := hcostP (smIter ktE h2q3ktScatBody 14 (smRun ktE [] s2) reqs)
    simp only [Expr.cost] at *
    omega
  · intro z hz
    rw [pμ z (by omega)]
    rcases hz with hz | hz
    · rw [F2a z (Or.inl hz), hμ]; simp only [ktFillMem]; rw [if_neg (by omega)]
    · rw [F2a z (Or.inr (by omega)), hμ]; simp only [ktFillMem]; rw [if_neg (by omega)]
  · intro q hq
    rw [pμ (fr+q) (by omega)]
    refine ⟨(F2b q hq).1, fun hall => ?_⟩
    rw [(F2b q hq).2 hall, hμ]; simp only [ktFillMem]; rw [if_pos ⟨by omega, by omega⟩]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsRepRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `rep`: the run of the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3kt_rep_run {b r fr rw powT mid cut reqs dsc tags cols reqTab jobTab : ℕ}
    {mem : ℕ → ℤ} {live : Set ℤ} (tf cf : ℕ → ℕ) (hS : Std lim)
    (hsp : fr+tags*cols+6 ≤ lim.space) (hrf : r+6 ≤ fr) (hrw : rw+5 < fr) (hdsc : dsc+7 < fr)
    (m1 : mem (r+1) = rw) (m2 : mem (r+2) = powT) (m3 : mem (r+3) = mid) (m4 : mem (r+4) = cut)
    (m5 : mem (r+5) = reqs) (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (l3 : ((r+3 : ℕ) : ℤ) ∈ live) (l4 : ((r+4 : ℕ) : ℤ) ∈ live) (l5 : ((r+5 : ℕ) : ℤ) ∈ live)
    (n2 : mem (rw+2) = dsc) (n3 : mem (rw+3) = tags) (n4 : mem (rw+4) = cols)
    (k2 : ((rw+2 : ℕ) : ℤ) ∈ live) (k3 : ((rw+3 : ℕ) : ℤ) ∈ live) (k4 : ((rw+4 : ℕ) : ℤ) ∈ live)
    (q5 : mem (dsc+5) = reqTab) (q6 : mem (dsc+6) = jobTab)
    (j5 : ((dsc+5 : ℕ) : ℤ) ∈ live) (j6 : ((dsc+6 : ℕ) : ℤ) ∈ live)
    (hrt : ∀ z < reqs, mem (reqTab+z) = tf z) (hjt : ∀ z < reqs, mem (jobTab+z) = cf z)
    (hlt : ∀ z < reqs, reqTab+z < fr ∧ jobTab+z < fr)
    (hlv : ∀ z < reqs, ((reqTab+z : ℕ) : ℤ) ∈ live ∧ ((jobTab+z : ℕ) : ℤ) ∈ live)
    (hN : ∀ z < reqs, tf z*cols+cf z < tags*cols) :
    IEnds lim P d h2q3ktRepBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live
      (108*(tags*cols)+120*reqs+1400) fun σ' r' => ∃ sF : SlSt, σ' = sF.σ ∧ sF.r ⊆ r' ∧
      sF.ρ 0 = fr+tags*cols ∧ live ⊆ sF.r ∧
      (∀ z, (z < fr ∨ fr+tags*cols+6 ≤ z) → sF.μ z = mem z) ∧
      (∀ i < 6, ((fr+tags*cols+i : ℕ) : ℤ) ∈ sF.r) ∧ (∀ i < tags*cols, ((fr+i : ℕ) : ℤ) ∈ sF.r) ∧
      Seg sF.μ (fr+tags*cols) [((fr+tags*cols+6 : ℕ) : ℤ), (rw : ℤ), (powT : ℤ), (mid : ℤ),
        (cut : ℤ), (fr : ℤ)] ∧
      (∀ q < tags*cols, ((∃ z < reqs, tf z*cols+cf z = q) → ∃ z < reqs, tf z*cols+cf z = q ∧
          sF.μ (fr+q) = z) ∧
        ((∀ z < reqs, tf z*cols+cf z ≠ q) → sF.μ (fr+q) = -1)) := by
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  have hw := hS.const_le
  obtain ⟨hpre, hρ, hμ0, hr0⟩ := kt_pre (lim := lim) (P := P) (d := d) (b := b) (fr := fr)
    (live := live) hrf (by omega) hrw hdsc m1 m2 m3 m4 m5 l1 l2 l3 l4 l5 n2 n3 n4 k2 k3 k4 q5 q6 j5 j6
    lim.space (by omega) (by omega)
  obtain ⟨ρ1, ρ2, ρ3, ρ5, ρ6, ρ7, ρ9, ρ10, ρ11, ρ12, ρ13⟩ := hρ
  generalize tags*cols = N at *
  set s1 := smRun ktE h2q3ktRepPre (m3init [b,r,fr] mem live) with hs1
  have hfill := kt_fill_iter ktE s1 fr ρ2
  have hbody : ∀ a ∈ h2q3ktFillBody, a.dest ≠ some 14 := by simp [h2q3ktFillBody, Sm.dest]
  have hhi : ∀ j ≤ N, slRok (smIter ktE h2q3ktFillBody 14 s1 j).ρ lim.space (v 6) ∧
      slEv (smIter ktE h2q3ktFillBody 14 s1 j).ρ (v 6) = N := fun j hj =>
    ⟨by simp [slRok], by simp only [slEv]; rw [(hfill j).1 6 (by norm_num)]; exact ρ6⟩
  have hok : ∀ j < N, smOk ktE lim P d lim.space h2q3ktFillBody (smIter ktE h2q3ktFillBody 14
      s1 j) := by
    intro j hj
    obtain ⟨g0, g1, -, -, -⟩ := hfill j
    have g2 : (smIter ktE h2q3ktFillBody 14 s1 j).ρ 2 = fr := by rw [g0 2 (by norm_num), ρ2]
    generalize smIter ktE h2q3ktFillBody 14 s1 j = s at *
    simp +decide only [smOk, h2q3ktFillBody, Sm.ok, slEv, slRok, g1, g2]
    and_intros <;> first | trivial | omega
  have hA := smProc3_iends (lim := lim) (P := P) (d := d) ktE hB h2q3ktRepPre [] h2q3ktFillBody 14
    (v 6) N (m3init [b,r,fr] mem live) live (by simp [m3init]) hpre hbody hhi hok trivial
    (by omega)
  have hcost1 : smCost ktE h2q3ktRepPre (m3init [b,r,fr] mem live) ≤ 300 := by
    simp [smCost, h2q3ktRepPre, Sm.cost, Expr.cost]
  have hcostF : ∀ s, smCost ktE h2q3ktFillBody s ≤ 100 := by
    intro s; simp [smCost, h2q3ktFillBody, Sm.cost, Expr.cost]
  have hreqW : (reqs : ℤ) ≤ lim.word := by
    rcases Nat.eq_zero_or_pos reqs with h | h
    · simp [h]; omega
    · have := (hlt (reqs-1) (by omega)).1
      have := hS.space_le
      omega
  have hT1 : smCost ktE h2q3ktRepPre (m3init [b,r,fr] mem live) +
      (((∑ j ∈ Finset.range N, ((v 6).cost + smCost ktE h2q3ktFillBody
        (smIter ktE h2q3ktFillBody 14 s1 j) + 7)) + (v 6).cost + 5) +
        smCost ktE [] (smIter ktE h2q3ktFillBody 14 s1 N)) ≤ 108*N+400 := by
    have h1 : ∑ j ∈ Finset.range N, ((v 6).cost + smCost ktE h2q3ktFillBody
        (smIter ktE h2q3ktFillBody 14 s1 j) + 7) ≤ N * 108 := by
      have := Finset.sum_le_card_nsmul (Finset.range N) (fun j => (v 6).cost + smCost ktE
        h2q3ktFillBody (smIter ktE h2q3ktFillBody 14 s1 j) + 7) 108 (fun j _ => by
          have := hcostF (smIter ktE h2q3ktFillBody 14 s1 j)
          simp [Expr.cost]; omega)
      simpa using this
    have h0 : smCost ktE [] (smIter ktE h2q3ktFillBody 14 s1 N) = 0 := rfl
    simp only [Expr.cost] at *
    omega
  rw [m3init_σ] at hA
  obtain ⟨a0, a1, aμ, ar1, ar2⟩ := hfill N
  refine IEnds.seq (108*N+400) (hA.mono hT1 (fun σ r h => h)) ?_ (by omega)
  rintro σ' r' ⟨rfl, hr'⟩
  obtain ⟨sF, hI, p0, p1, p2, p3, p4, p5⟩ := kt_block2 (lim := lim) (P := P) (d := d)
    (B := lim.space) (fr := fr) (N := N) (rw := rw) (powT := powT) (mid := mid) (cut := cut)
    (reqs := reqs) (cols := cols) (reqTab := reqTab) (jobTab := jobTab) (mem := mem) (live := live)
    tf cf hB le_rfl hsp (smIter ktE h2q3ktFillBody 14 s1 N) r' hr'
    (by rw [a0 2 (by norm_num)]; exact ρ2)
    (by rw [a0 3 (by norm_num)]; exact ρ3)
    (by rw [a0 5 (by norm_num)]; exact ρ5)
    (by rw [a0 6 (by norm_num)]; exact ρ6)
    (by rw [a0 7 (by norm_num)]; exact ρ7)
    (by rw [a0 9 (by norm_num)]; exact ρ9)
    (by rw [a0 10 (by norm_num)]; exact ρ10)
    (by rw [a0 11 (by norm_num)]; exact ρ11)
    (by rw [a0 12 (by norm_num)]; exact ρ12)
    (by rw [a0 13 (by norm_num)]; exact ρ13)
    (by show (smIter ktE h2q3ktFillBody 14 s1 N).μ = _; rw [aμ, hμ0])
    (by show live ⊆ (smIter ktE h2q3ktFillBody 14 s1 N).r; rw [← hr0]; exact ar1)
    hrt hjt hlt hlv hN hreqW
  refine hI.mono (by simp [smCost]; omega) ?_
  rintro σ'' r'' ⟨h1, h2⟩
  refine ⟨sF, h1, h2, p0, ?_, p2, p3, ?_, p4, p5⟩
  · exact (hr0 ▸ ar1 : live ⊆ _).trans p1
  · intro i hi
    exact p1 (ar2 (by simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega))

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsRepFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `rep`: cap and frame facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The `rep` cells fit the envelope: `tags·cols+6 ≤ polyBound 5000 5000`. -/
theorem h2q3kt_N_le (x : OracleInst) [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hvol : D.tags*(D.cols*D.count) ≤ polyBound h2Q3ValK h2Q3ValK [x.n]) :
    D.tags*D.cols+6 ≤ polyBound 5000 5000 (foldedScratchOracleTask.pars x) := by
  obtain ⟨PP, hPP, hq, hqn, hpb⟩ := h2q3kc_pb_all x
  have hT : D.tags*(D.cols*D.count) ≤ polyBound h2Q3ValK h2Q3ValK (foldedScratchOracleTask.pars x) :=
    hvol.trans (h2Q3_polyBound_n_le _ _ x)
  rw [hpb] at hT
  rw [hpb]
  have h1 : D.tags*D.cols ≤ D.tags*(D.cols*D.count) := by
    have := h2q3kc_count_pos D
    calc D.tags*D.cols = D.tags*(D.cols*1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
  have hT' : D.tags*(D.cols*D.count) ≤ 2^4096*PP^4096 := by simpa [h2Q3ValK] using hT
  have h2 : 2^4097*PP^4096 ≤ 2^5000*PP^5000 := h2q3kc_mono2 hPP (by norm_num) (by norm_num)
  have h3 : 2^4097*PP^4096 = 2*(2^4096*PP^4096) := by ring
  have h4 : 6 ≤ 2^4096*PP^4096 := by
    have := Nat.one_le_pow 4096 PP hPP
    calc 6 ≤ 2^4096*1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ this
  omega

/-- `reqs` fits the envelope. -/
theorem h2q3kt_reqs_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    h2QReqs x hp ≤ polyBound 5000 5000 (foldedScratchOracleTask.pars x) := by
  have h := (h2q3cr_poly (foldedScratchOracleTask.pars x)).1
  have hpos : 0 < ((foldedScratchOracleTask.pars x).map (· + 1)).prod := by
    apply List.prod_pos
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨b, -, rfl⟩ := ha
    omega
  have h2 : polyBound 8 5 (foldedScratchOracleTask.pars x) ≤
      polyBound 5000 5000 (foldedScratchOracleTask.pars x) := by
    unfold polyBound
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num))
      (Nat.pow_le_pow_right hpos (by norm_num))
  exact h.trans h2

theorem H2Q3KPowAt.frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {powT fr fr' : ℕ} (h : H2Q3KPowAt x hp mem live powT fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') (hf : fr ≤ fr') :
    H2Q3KPowAt x hp mem' live' powT fr' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by omega, h2q3_dense_mono hLive h2, h3.congr fun i hi => hSame _ (by simp at hi; omega)⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOffLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: a block calculus for nested loops

`Blk st f C s` : from the state `s`, the statement `st` ends within `C` steps in the state `f s`.
`loopIt f i s0 j` is the state at the start of round `j` of a `for i` loop whose body acts as `f`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

def loopIt (f : SlSt → SlSt) (i : ℕ) (s0 : SlSt) : ℕ → SlSt
  | 0 => { s0 with ρ := Function.update s0.ρ i 0 }
  | j+1 => { f (loopIt f i s0 j) with ρ := Function.update (f (loopIt f i s0 j)).ρ i (j+1) }

theorem smIter_eq_loopIt (E : SmEnv) (body : List Sm) (i : ℕ) (s0 : SlSt) (j : ℕ) :
    smIter E body i s0 j = loopIt (smRun E body) i s0 j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [smIter, loopIt, ih]

theorem loopIt_ρ_counter (f : SlSt → SlSt) (i : ℕ) (s0 : SlSt) (j : ℕ) :
    (loopIt f i s0 j).ρ i = j := by
  cases j <;> simp [loopIt]

theorem loopIt_inv (f : SlSt → SlSt) (i n : ℕ) (s0 : SlSt) (Inv : ℕ → SlSt → Prop)
    (h0 : Inv 0 { s0 with ρ := Function.update s0.ρ i 0 })
    (hstep : ∀ j < n, ∀ s, Inv j s →
      Inv (j+1) { f s with ρ := Function.update (f s).ρ i (j+1) }) :
    ∀ j ≤ n, Inv j (loopIt f i s0 j) := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih => intro hj; exact hstep j (by omega) _ (ih (by omega))

/-- `st` runs from `s` to `f s` in `C` steps (for every larger live set). -/
def Blk (lim : Limits) (P : Program) (d : ℕ) (st : Stmt) (f : SlSt → SlSt) (C : ℕ) (s : SlSt) :
    Prop :=
  ∀ r0 : Set ℤ, s.r ⊆ r0 → IEnds lim P d st s.σ r0 C fun σ' r' => σ' = (f s).σ ∧ (f s).r ⊆ r'

theorem Blk.mono {st f C C' s} (h : Blk lim P d st f C s) (hC : C ≤ C') : Blk lim P d st f C' s :=
  fun r0 hr => (h r0 hr).mono hC fun _ _ h => h

theorem blk_sm (E : SmEnv) (hB : (B : ℤ) ≤ lim.word) (l : List Sm) (s : SlSt)
    (h : smOk E lim P d B l s) : Blk lim P d (smStmt l) (smRun E l) (smCost E l s) s :=
  fun r0 hr => smIEnds E hB l s r0 hr h

theorem blk_seq {st1 st2 : Stmt} {f1 f2 : SlSt → SlSt} {C1 C2 : ℕ} {s : SlSt}
    (h1 : Blk lim P d st1 f1 C1 s) (h2 : Blk lim P d st2 f2 C2 (f1 s)) :
    Blk lim P d (st1 ;; st2) (fun s => f2 (f1 s)) (C1+C2) s := by
  intro r0 hr
  refine IEnds.seq C1 (h1 r0 hr) ?_ (by omega)
  rintro σ' r' ⟨rfl, hr'⟩
  exact (h2 r' hr').mono (by omega) fun _ _ h => h

theorem blk_for (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (body : Stmt)
    (f : SlSt → SlSt) (cb : ℕ) (s0 : SlSt)
    (hbody : ∀ j < n, Blk lim P d body f cb (loopIt f i s0 j))
    (hcnt : ∀ j < n, (f (loopIt f i s0 j)).ρ i = j)
    (hhi : ∀ j ≤ n, slRok (loopIt f i s0 j).ρ B hi ∧ slEv (loopIt f i s0 j).ρ hi = n)
    (hn : (n : ℤ) ≤ lim.word) :
    Blk lim P d (Stmt.for i hi body) (fun s => loopIt f i s n) (n*(hi.cost+cb+7)+hi.cost+5) s0 := by
  intro r0 hr0
  refine IEnds.forVar (fun j σ r => σ = (loopIt f i s0 j).σ ∧ (loopIt f i s0 j).r ⊆ r) n
    (fun _ => cb) ?_ ?_ ?_ ?_ hn ?_
  · refine ⟨?_, hr0⟩
    simp only [loopIt, SlSt.σ, State.mk.injEq, and_true]
    exact (update_σ_loc s0 i 0)
  · rintro j σ r hj hc ⟨rfl, hr⟩
    refine (hbody j hj r hr).mono le_rfl ?_
    rintro σ' r' ⟨rfl, hr'⟩
    have hc' := hcnt j hj
    refine ⟨?_, ?_, hr'⟩
    · simpa [SlSt.σ] using congrArg (fun z : ℕ => (z : ℤ)) hc'
    · simp only [loopIt, SlSt.σ, State.mk.injEq, and_true]
      exact (update_σ_loc (f (loopIt f i s0 j)) i (j+1))
  · rintro σ r _ ⟨h1, h2⟩; exact ⟨h1, h2⟩
  · rintro j σ r hj hc ⟨rfl, hr⟩
    have := slEsr (r := r) (lim := lim) (σ := (loopIt f i s0 j).σ)
      (fun x => rfl) hB hi (hhi j hj).1
    rw [(hhi j hj).2] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  · simp [Finset.sum_const]

/-- A loop from an invariant: `hstep` gives the body block, the counter and the next invariant. -/
theorem blk_loop (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (body : Stmt)
    (f : SlSt → SlSt) (cb : ℕ) (s0 : SlSt) (Inv : ℕ → SlSt → Prop)
    (h0 : Inv 0 { s0 with ρ := Function.update s0.ρ i 0 })
    (hstep : ∀ j < n, ∀ s, Inv j s → Blk lim P d body f cb s ∧ (f s).ρ i = j ∧
      Inv (j+1) { f s with ρ := Function.update (f s).ρ i (j+1) })
    (hhi : ∀ j ≤ n, ∀ s, Inv j s → slRok s.ρ B hi ∧ slEv s.ρ hi = n)
    (hn : (n : ℤ) ≤ lim.word) :
    Blk lim P d (Stmt.for i hi body) (fun s => loopIt f i s n) (n*(hi.cost+cb+7)+hi.cost+5) s0 ∧
      Inv n (loopIt f i s0 n) := by
  have hI := loopIt_inv f i n s0 Inv h0 (fun j hj s h => (hstep j hj s h).2.2)
  exact ⟨blk_for hB i hi n body f cb s0 (fun j hj => (hstep j hj _ (hI j hj.le)).1)
    (fun j hj => (hstep j hj _ (hI j hj.le)).2.1) (fun j hj => hhi j hj _ (hI j hj)) hn,
    hI n le_rfl⟩

/-- The same for a straight-line body. -/
theorem blk_loop_sm (E : SmEnv) (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ)
    (bd : List Sm) (cb : ℕ) (s0 : SlSt) (Inv : ℕ → SlSt → Prop)
    (hbd : ∀ a ∈ bd, a.dest ≠ some i) (hc : ∀ j s, Inv j s → s.ρ i = j)
    (h0 : Inv 0 { s0 with ρ := Function.update s0.ρ i 0 })
    (hstep : ∀ j < n, ∀ s, Inv j s → smOk E lim P d B bd s ∧ smCost E bd s ≤ cb ∧
      Inv (j+1) { smRun E bd s with ρ := Function.update (smRun E bd s).ρ i (j+1) })
    (hhi : ∀ j ≤ n, ∀ s, Inv j s → slRok s.ρ B hi ∧ slEv s.ρ hi = n)
    (hn : (n : ℤ) ≤ lim.word) :
    Blk lim P d (Stmt.for i hi (smStmt bd)) (fun s => loopIt (smRun E bd) i s n)
      (n*(hi.cost+cb+7)+hi.cost+5) s0 ∧ Inv n (loopIt (smRun E bd) i s0 n) :=
  blk_loop hB i hi n (smStmt bd) (smRun E bd) cb s0 Inv h0
    (fun j hj s h => ⟨(blk_sm E hB bd s (hstep j hj s h).1).mono (hstep j hj s h).2.1,
      by rw [smRun_ρ_ne E bd s hbd]; exact hc j s h, (hstep j hj s h).2.2⟩) hhi hn

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOffBits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: bit arrays, masks and block sizes (pure math)

A bit array is `b : ℕ → ℕ` with `b k ≤ 1` below `n`; it encodes `∑ b k·2^k`. The mask of the
array over `e : I ≃ Fin n` is `{i | b (e i) = 1}`; its code is the encoded number.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem off_prod_four (n : ℕ) (b : ℕ → ℕ) (hb : ∀ k < n, b k ≤ 1) :
    ∏ k ∈ Finset.range n, (4-3*b k) = 4^(n-∑ k ∈ Finset.range n, b k) ∧
      ∑ k ∈ Finset.range n, b k ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun k hk => hb k (by omega))
    have hbn := hb n (by omega)
    rw [Finset.prod_range_succ, Finset.sum_range_succ, h1]
    refine ⟨?_, by omega⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbn with h | h
    · rw [h]; simp only [mul_zero, Nat.sub_zero, Nat.add_zero]
      rw [show n+1-∑ k ∈ Finset.range n, b k = (n-∑ k ∈ Finset.range n, b k)+1 by omega, pow_succ]
    · rw [h]; norm_num
      rw [show n+1-(∑ k ∈ Finset.range n, b k+1) = n-∑ k ∈ Finset.range n, b k by omega]

theorem off_carry (v c : ℕ) (hv : v ≤ 1) (hc : c ≤ 1) :
    (v+c)-2*(c*v) ≤ 1 ∧ (v+c)-2*(c*v)+2*(c*v) = v+c ∧ c*v ≤ 1 ∧ 2*(c*v) ≤ v+c := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl <;> simp

theorem off_bits_mod (q j : ℕ) : q % 2^(j+1) = q % 2^j + (q/2^j % 2) * 2^j := by
  rw [Nat.mod_pow_succ]; ring

section

variable {I : Type} [Fintype I] [LinearOrder I] {n : ℕ}

open Classical in
theorem off_maskCode_val (e : I ≃ Fin n) (he : StrictMono e) (b : ℕ → ℕ) (hb : ∀ k < n, b k ≤ 1) :
    (alignedMaskCode (Finset.univ.filter (fun i : I => b (e i).val = 1))).val =
      ∑ k ∈ Finset.range n, b k * 2^k := by
  have hcard : Fintype.card I = n := by simpa using Fintype.card_congr e
  rw [h2q3m2_maskCode_val]
  let e' : I ≃ Fin (Fintype.card I) := e.trans (finCongr hcard.symm)
  have he' : StrictMono e' := fun a b hab => by
    simpa [e', finCongr] using he hab
  have h1 : ∀ i, (h2q3m2Ordered I i).val = (e i).val := fun i => by
    rw [← h2q3m2_ordered_eq e' he' i]; simp [e']
  simp only [h1]
  rw [Finset.sum_filter]
  have h2 : ∀ i : I, (if b (e i).val = 1 then 2^(e i).val else 0) = b (e i).val * 2^(e i).val := by
    intro i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb _ (e i).isLt) with h | h <;> simp [h]
  simp only [h2]
  rw [Equiv.sum_comp e (fun k : Fin n => b k.val * 2^k.val), Fin.sum_univ_eq_sum_range
    (fun k => b k * 2^k)]

open Classical in
theorem off_mask_symm (e : I ≃ Fin n) (he : StrictMono e) (b : ℕ → ℕ) (hb : ∀ k < n, b k ≤ 1)
    (m : ℕ) (hm : m < 2^Fintype.card I) (hsum : ∑ k ∈ Finset.range n, b k * 2^k = m) :
    alignedMaskCode.symm ⟨m, hm⟩ = Finset.univ.filter (fun i : I => b (e i).val = 1) := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [off_maskCode_val e he b hb]
  exact hsum.symm

open Classical in
theorem off_mask_card (e : I ≃ Fin n) (b : ℕ → ℕ) (hb : ∀ k < n, b k ≤ 1) :
    (Finset.univ.filter (fun i : I => b (e i).val = 1)).card = ∑ k ∈ Finset.range n, b k := by
  rw [Finset.card_filter]
  have h2 : ∀ i : I, (if b (e i).val = 1 then 1 else 0) = b (e i).val := by
    intro i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb _ (e i).isLt) with h | h <;> simp [h]
  simp only [h2]
  rw [Equiv.sum_comp e (fun k : Fin n => b k.val), Fin.sum_univ_eq_sum_range (fun k => b k)]

open Classical in
theorem off_filter_card (e : I ≃ Fin n) (b sb : ℕ → ℕ) (hb : ∀ k < n, b k ≤ 1) (s : Finset I)
    (hsb : ∀ i, sb (e i).val = if i ∈ s then 1 else 0) :
    (s.filter (· ∈ Finset.univ.filter (fun i : I => b (e i).val = 1))).card =
      ∑ k ∈ Finset.range n, sb k * b k := by
  rw [Finset.card_filter]
  have h2 : ∀ i : I, (if i ∈ Finset.univ.filter (fun i : I => b (e i).val = 1) then 1 else 0) = b (e i).val := by
    intro i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb _ (e i).isLt) with h | h <;> simp [h]
  simp only [h2]
  have h3 : ∑ i : I, sb (e i).val * b (e i).val = ∑ i ∈ s, b (e i).val := by
    have : ∀ i : I, sb (e i).val * b (e i).val = if i ∈ s then b (e i).val else 0 := by
      intro i; rw [hsb i]; split_ifs <;> simp
    simp only [this]
    rw [Finset.sum_ite_mem]; simp
  rw [← h3, Equiv.sum_comp e (fun k : Fin n => sb k.val * b k.val),
    Fin.sum_univ_eq_sum_range (fun k => sb k * b k)]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsOffMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: the block sizes and the offsets (pure math)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem off_offsets_getD {M : ℕ} (f : Fin M → ℕ) (m : ℕ) (hm : m ≤ M) :
    (alignedBlockOffsets f).toList.getD m 0 =
      ∑ j ∈ Finset.range m, if h : j < M then f ⟨j, h⟩ else 0 := by
  have h := alignedBlockOffsets_eq_sum f ⟨m, by omega⟩
  have h1 : (alignedBlockOffsets f).toList.getD m 0 = (alignedBlockOffsets f).get ⟨m, by omega⟩ := by
    simp [Vector.get, List.getD_eq_getElem?_getD, Vector.getElem?_eq_getElem (show m < M+1 by omega)]
  rw [h1, h]
  simp only
  rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < M then f ⟨j, h⟩ else 0) m]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [show (j:ℕ) < M from by omega, dite_true]
  rfl

section

variable {I : Type} [Fintype I] [LinearOrder I] {n : ℕ} {G : Type}

open Classical in
/-- The block size of the code `m`, from a bit array. -/
theorem off_size_eq (sites : G → Finset I) (cap : G → ℕ) (e : I ≃ Fin n) (he : StrictMono e)
    (nG : ℕ) (eG : G ≃ Fin nG) (sbF : ℕ → ℕ → ℕ) (capF : ℕ → ℕ)
    (hsite : ∀ g i, sbF (eG g).val (e i).val = if i ∈ sites g then 1 else 0)
    (hcap : ∀ g, capF (eG g).val = cap g)
    (b : ℕ → ℕ) (hb : ∀ k < n, b k ≤ 1) (m : ℕ) (hm : m < 2^Fintype.card I)
    (hsum : ∑ k ∈ Finset.range n, b k * 2^k = m) :
    alignedMaskBlockSize sites cap ⟨m, hm⟩ =
      if ∀ g' < nG, ∑ k ∈ Finset.range n, sbF g' k * b k ≤ capF g' then
        ∏ k ∈ Finset.range n, (4-3*b k) else 0 := by
  have hcardn : Fintype.card I = n := by simpa using Fintype.card_congr e
  unfold alignedMaskBlockSize
  simp only
  rw [off_mask_symm e he b hb m hm hsum]
  have hv : (∀ group, ((sites group).filter (· ∈ Finset.univ.filter (fun i : I => b (e i).val = 1))).card
      ≤ cap group) ↔ ∀ g' < nG, ∑ k ∈ Finset.range n, sbF g' k * b k ≤ capF g' := by
    constructor
    · intro h g' hg'
      have := h (eG.symm ⟨g', hg'⟩)
      rw [off_filter_card e b (sbF g') hb _ (by simpa using hsite (eG.symm ⟨g', hg'⟩))] at this
      simpa [← hcap] using this
    · intro h group
      have := h (eG group).val (eG group).isLt
      rw [← off_filter_card e b (sbF (eG group).val) hb _ (hsite group), hcap] at this
      exact this
  by_cases hh : ∀ g' < nG, ∑ k ∈ Finset.range n, sbF g' k * b k ≤ capF g'
  · rw [if_pos (hv.mpr hh), if_pos hh, off_mask_card e b hb, hcardn,
      (off_prod_four n b hb).1]
  · rw [if_neg (fun h => hh (hv.mp h)), if_neg hh]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`: the four stages and the composition

Sizes: `pow` M (reuses `h2q3wc_partB_iends`), `rep` S, `off` M, `ord` M. Math inputs:
`h2Q3KT_*_done` (FrontierH2_Q3_DictBankLTr), `h2q3km_pow_le_W`, `h2q3kc_count_le/pos`,
`h2q3km_log_le`, `h2Q3K_fillCost_done`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (pow, native M) -/
theorem frontierH2Q3KT_pow (Q : H2MDictReq) (ps : PlanStage) (hη : 0 < Q.η)
    (hηM : Q.η ≤ h2MEtaMax) :
    Nonempty (H2QStage (H2Q3DWords Q ps) (H2Q3KTabP Q ps)) := by
  sorry

/-- (rep, native S) -/
theorem frontierH2Q3KT_rep (Q : H2MDictReq) (ps : PlanStage) (hη : 0 < Q.η)
    (hηM : Q.η ≤ h2MEtaMax) :
    Nonempty (H2QStage (H2Q3KTabP Q ps) (H2Q3KTabR Q ps)) := by
  sorry

/-- (off, native M) -/
theorem frontierH2Q3KT_off (Q : H2MDictReq) (ps : PlanStage) (hη : 0 < Q.η)
    (hηM : Q.η ≤ h2MEtaMax) :
    Nonempty (H2QStage (H2Q3KTabR Q ps) (H2Q3KTabO Q ps)) := by
  sorry

/-- (ord, native M) -/
theorem frontierH2Q3KT_ord (Q : H2MDictReq) (ps : PlanStage) (hη : 0 < Q.η)
    (hηM : Q.η ≤ h2MEtaMax) :
    Nonempty (H2QStage (H2Q3KTabO Q ps) (H2Q3KTabs Q ps)) := by
  sorry

/-- (proved) `tabs` from the four stages. -/
theorem frontierH2Q3K_tabs_of_parts : type_of% @frontierH2Q3K_tabs := fun Q ps hη hηM => by
  obtain ⟨S₁⟩ := frontierH2Q3KT_pow Q ps hη hηM
  obtain ⟨S₂⟩ := frontierH2Q3KT_rep Q ps hη hηM
  obtain ⟨S₃⟩ := frontierH2Q3KT_off Q ps hη hηM
  obtain ⟨S₄⟩ := frontierH2Q3KT_ord Q ps hη hηM
  exact ⟨S₁.seq (S₂.seq (S₃.seq S₄))⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsPowLoops` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `pow`: the loops (a counting loop, the powers of two)

`ktCntBody` (counter register 9; `a,b,c` in registers 13, 12, 14, the count in 15) counts the
`i < n` with `i·a+b < c`; `ktPowBody` (counter 9; destination 22, power 23) writes `2^i` at `dst+i`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def ktCntBody : List Sm :=
  [.cset (.lt ((v 9 *' v 13) +' v 12) (v 14)) 15 (v 15 +' k 1)]

def ktPowBody : List Sm := [.st (v 22 +' v 9) (v 23), .set 23 (v 23 *' k 2)]

def ktPowMem (μ : ℕ → ℤ) (dst j : ℕ) : ℕ → ℤ :=
  fun z => if dst ≤ z ∧ z < dst+j then ((2^(z-dst) : ℕ) : ℤ) else μ z

section

variable (E : SmEnv)

theorem kt_cnt_iter (s0 : SlSt) (a b c Z : ℕ) (h12 : s0.ρ 12 = b) (h13 : s0.ρ 13 = a)
    (h14 : s0.ρ 14 = c) (hZ : ∀ i, i*a+b < c ↔ i < Z) :
    ∀ j, (∀ x, x ≠ 9 → x ≠ 15 → (smIter E ktCntBody 9 s0 j).ρ x = s0.ρ x) ∧
      (smIter E ktCntBody 9 s0 j).ρ 9 = j ∧
      (smIter E ktCntBody 9 s0 j).ρ 15 = s0.ρ 15 + min j Z ∧
      (smIter E ktCntBody 9 s0 j).μ = s0.μ ∧ (smIter E ktCntBody 9 s0 j).r = s0.r := by
  intro j
  induction j with
  | zero =>
    simp only [smIter]
    exact ⟨fun x hx _ => by simp [Function.update_apply, hx], by simp, by simp [Function.update_apply], by simp, by simp⟩
  | succ j ih =>
    obtain ⟨h0, h1, h2, hm, hr⟩ := ih
    simp only [smIter]
    generalize smIter E ktCntBody 9 s0 j = s at *
    have e12 : s.ρ 12 = b := by rw [h0 12 (by norm_num) (by norm_num), h12]
    have e13 : s.ρ 13 = a := by rw [h0 13 (by norm_num) (by norm_num), h13]
    have e14 : s.ρ 14 = c := by rw [h0 14 (by norm_num) (by norm_num), h14]
    have hc := hZ j
    by_cases hj : j < Z
    · have hlt : j*a+b < c := hc.mpr hj
      simp only [smRun, ktCntBody, Sm.step, slEv, Cn.b, Function.update_apply, h1, e12, e13, e14, hlt,
        decide_true, if_true]
      refine ⟨fun x hx h15 => by simp [hx, h15, h0 x hx h15], by simp, ?_, hm, hr⟩
      simp [h2, show min (j+1) Z = j+1 by omega, show min j Z = j by omega]; omega
    · have hlt : ¬ j*a+b < c := fun h => hj (hc.mp h)
      simp only [smRun, ktCntBody, Sm.step, slEv, Cn.b, Function.update_apply, h1, e12, e13, e14, hlt,
        decide_false, if_false]
      refine ⟨fun x hx h15 => by simp [hx, h15, h0 x hx h15], by simp, ?_, hm, hr⟩
      simp [h2, show min (j+1) Z = min j Z by omega]

theorem kt_pow_iter (s0 : SlSt) (dst : ℕ) (h22 : s0.ρ 22 = dst) (h23 : s0.ρ 23 = 1) :
    ∀ j, (∀ x, x ≠ 9 → x ≠ 23 → (smIter E ktPowBody 9 s0 j).ρ x = s0.ρ x) ∧
      (smIter E ktPowBody 9 s0 j).ρ 9 = j ∧ (smIter E ktPowBody 9 s0 j).ρ 23 = 2^j ∧
      (smIter E ktPowBody 9 s0 j).μ = ktPowMem s0.μ dst j ∧
      s0.r ⊆ (smIter E ktPowBody 9 s0 j).r ∧
      m3cells dst j ⊆ (smIter E ktPowBody 9 s0 j).r := by
  intro j
  induction j with
  | zero =>
    simp only [smIter]
    refine ⟨fun x hx _ => by simp [Function.update_apply, hx], by simp, by simp [h23], ?_,
      Set.Subset.refl _, ?_⟩
    · funext z; simp [ktPowMem]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      omega
  | succ j ih =>
    obtain ⟨h0, h1, h2, hm, hr, hc⟩ := ih
    simp only [smIter]
    generalize smIter E ktPowBody 9 s0 j = s at *
    have e22 : s.ρ 22 = dst := by rw [h0 22 (by norm_num) (by norm_num), h22]
    simp only [smRun, ktPowBody, Sm.step, slEv, Function.update_apply, h1, h2, e22]
    refine ⟨fun x hx h23' => by simp [hx, h23', h0 x hx h23'], by simp, by simp [pow_succ], ?_,
      fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
    · funext z
      by_cases hz : z = dst+j
      · subst hz; simp [ktPowMem]
      · rw [Function.update_of_ne hz, hm]; simp only [ktPowMem]
        by_cases h3 : dst ≤ z ∧ z < dst+(j+1)
        · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((dst+j : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsPowCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `pow`: the code, the `clog₄` call and the first block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The oracle of the only call (`clog₄`). -/
def ktPowE : SmEnv where
  O _ vals _ := Nat.clog 4 (vals.getD 0 0 * vals.getD 1 0)
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc _ vals := 12*Nat.clog 4 (vals.getD 0 0 * vals.getD 1 0)+20

/-- Registers `3 r₁, 4 ctx, 5 n, 6 s, 7 p, 8 mid, 10 dsc, 11 sites`; `12,13,14,15` set the count
of `i < n` with `i·s < n`. -/
def ktPowA1 : List Sm :=
  [.ld 3 (v 1 +' k 1), .ld 4 (v 3 +' k 1), .ld 5 (v 4), .ld 6 (v 4 +' k 5), .ld 7 (v 4 +' k 6)]

def ktPowA2 : List Sm :=
  [.ld 10 (v 1 +' k 2), .ld 11 (v 10), .set 12 (k 0), .set 13 (v 6), .set 14 (v 5), .set 15 (k 0)]

def ktPowA (pc : ℕ) : List Sm := ktPowA1 ++ (.call pc [v 6, v 7] 8 :: ktPowA2)

/-- After loop 1: `len`, `reqs`, `L`, `dst`, the power, and the arguments of the cutoff count. -/
def ktPowB1 : List Sm :=
  [.set 16 (v 5 *' v 5), .set 17 (v 15 *' v 16), .set 18 (v 11 +' k 1), .set 19 (v 17 *' v 18),
   .set 20 (v 8 *' k 20), .set 21 (v 20 +' k 3), .set 22 (v 2), .set 23 (k 1)]

def ktPowC1 : List Sm :=
  [.set 24 (v 8 *' k 16049728942921248), .set 14 (v 24 +' k 1), .set 12 (k 100000000000000000),
   .set 13 (k 100000000000000000), .set 15 (k 0)]

/-- The record `[fr', rw, powT, mid, cut, reqs]` at `fr+L`, returned. -/
def ktPowPost : List Sm :=
  [.set 26 (v 15 +' k 1), .set 27 (v 22 +' v 21), .st (v 27) (v 27 +' k 6), .st (v 27 +' k 1) (v 1),
   .st (v 27 +' k 2) (v 22), .st (v 27 +' k 3) (v 8), .st (v 27 +' k 4) (v 26),
   .st (v 27 +' k 5) (v 19), .set 0 (v 27)]

def h2q3ktPowBody (pc : ℕ) : Stmt :=
  (smStmt (ktPowA pc) ;; (Stmt.for 9 (v 5) (smStmt ktCntBody) ;; smStmt ktPowB1)) ;;
  ((smStmt [] ;; (Stmt.for 9 (v 21) (smStmt ktPowBody) ;; smStmt ktPowC1)) ;;
   (smStmt [] ;; (Stmt.for 9 (v 8) (smStmt ktCntBody) ;; smStmt ktPowPost)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `clog₄` as an initialized procedure. -/
theorem kt_clog_imeets {p s q B : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hp : P[p]? = some pcClog4Body)
    (hB : (B : ℤ) ≤ lim.word) (hB4 : 4^Nat.clog 4 (s*q) ≤ B) (hB1 : 4 ≤ B) :
    IMeets lim P p (d+1) [(s : ℤ), (q : ℤ)] μ r (12*Nat.clog 4 (s*q)+20)
      (fun ret μ' r' => ret = ((Nat.clog 4 (s*q) : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  obtain ⟨σ', c, hex, hc, h0, hm⟩ := pcClog4_ends (lim := lim) (P := P) (d := d+1) (s := s) (p := q)
    (μ := μ) hB hB4 hB1
  obtain ⟨r', hI⟩ := oracleNativeInitializedExec_of_noHeapReads hex
    (fun _ _ ha _ => Bool.noConfusion ha) pcLayout_noHeap.1 r
  exact ⟨pcClog4Body, hp, σ', c, r', hI, hc, h0, hm, hI.keeps⟩

theorem kt_call_ok {pc B s q : ℕ} (st : SlSt) (hpc : P[pc]? = some pcClog4Body) (hd : d < lim.depth)
    (hB : (B : ℤ) ≤ lim.word) (hB4 : 4^Nat.clog 4 (s*q) ≤ B) (hB1 : 4 ≤ B)
    (h6 : st.ρ 6 = s) (h7 : st.ρ 7 = q) :
    Sm.ok ktPowE lim P d B (.call pc [v 6, v 7] 8) st ∧
      Sm.step ktPowE (.call pc [v 6, v 7] 8) st =
        ⟨Function.update st.ρ 8 (Nat.clog 4 (s*q)), st.μ, st.r⟩ := by
  refine ⟨?_, ?_⟩
  · simp only [Sm.ok, slEv, slRok, List.map_cons, List.map_nil, h6, h7, ktPowE]
    refine ⟨by simp [slRok], hd, Set.Subset.refl _, fun r0 hr0 => ?_⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    exact (kt_clog_imeets (d := d) (μ := st.μ) (r := r0) hpc hB hB4 hB1).mono le_rfl
      (fun ret μ' r' ⟨h1, h2, h3⟩ => ⟨h1, h2, hr0.trans h3⟩)
  · simp only [Sm.step, slEv, List.map_cons, List.map_nil, h6, h7, ktPowE, List.getD_cons_zero,
      List.getD_cons_succ]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsPowPre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `pow`: the first block (loads, `clog₄`, the loop-1 arguments)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem kt_smOk_append {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv) :
    ∀ (l1 l2 : List Sm) (s : SlSt), smOk E lim P d B (l1 ++ l2) s ↔
      smOk E lim P d B l1 s ∧ smOk E lim P d B l2 (smRun E l1 s)
  | [], l2, s => by simp [smOk, smRun]
  | a :: l1, l2, s => by
      simp only [List.cons_append, smOk, smRun, kt_smOk_append E l1 l2 (a.step E s), and_assoc]

theorem kt_smCost_append (E : SmEnv) :
    ∀ (l1 l2 : List Sm) (s : SlSt), smCost E (l1 ++ l2) s = smCost E l1 s + smCost E l2 (smRun E l1 s)
  | [], l2, s => by simp [smCost, smRun]
  | a :: l1, l2, s => by
      simp only [List.cons_append, smCost, smRun, kt_smCost_append E l1 l2 (a.step E s)]; omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem kt_A1 {b r fr r₁ ctx n s p : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {B : ℕ}
    (hrf : r+3 < lim.space) (hB : r₁+1 < lim.space) (hc : ctx+6 < lim.space) (hBs : lim.space ≤ B)
    (m1 : mem (r+1) = r₁) (f1 : mem (r₁+1) = ctx) (c0 : mem ctx = n) (c5 : mem (ctx+5) = s)
    (c6 : mem (ctx+6) = p) (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (lf1 : ((r₁+1 : ℕ) : ℤ) ∈ live)
    (lc0 : ((ctx : ℕ) : ℤ) ∈ live) (lc5 : ((ctx+5 : ℕ) : ℤ) ∈ live)
    (lc6 : ((ctx+6 : ℕ) : ℤ) ∈ live) :
    smOk ktPowE lim P d B ktPowA1 (m3init [b,r,fr] mem live) ∧
    (let ρ := (smRun ktPowE ktPowA1 (m3init [b,r,fr] mem live)).ρ;
      ρ 1 = r ∧ ρ 2 = fr ∧ ρ 5 = n ∧ ρ 6 = s ∧ ρ 7 = p) ∧
    (smRun ktPowE ktPowA1 (m3init [b,r,fr] mem live)).μ = mem ∧
    (smRun ktPowE ktPowA1 (m3init [b,r,fr] mem live)).r = live := by
  simp +decide only [smOk, smRun, ktPowA1, Sm.ok, Sm.step, slEv, slRok, m3init,
    Function.update_apply, m1, f1, c0, c5, c6, Int.toNat_natCast, List.getD_cons_succ,
    List.getD_cons_zero, List.getD_nil, ite_true, ite_false, add_assoc]
  refine ⟨?_, ?_⟩
  · and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _
  · and_intros <;> first | rfl | trivial

theorem kt_A2 {r fr dsc n s sites : ℕ} {mem : ℕ → ℤ} {B : ℕ} (st : SlSt)
    (hd : dsc < lim.space) (hB : r+2 < lim.space) (hBs : lim.space ≤ B)
    (h1 : st.ρ 1 = r) (h5 : st.ρ 5 = n) (h6 : st.ρ 6 = s) (hμ : st.μ = mem)
    (m2 : mem (r+2) = dsc) (e0 : mem dsc = sites) (l2 : ((r+2 : ℕ) : ℤ) ∈ st.r)
    (le0 : ((dsc : ℕ) : ℤ) ∈ st.r) :
    smOk ktPowE lim P d B ktPowA2 st ∧
    (let ρ := (smRun ktPowE ktPowA2 st).ρ;
      ρ 1 = r ∧ ρ 5 = n ∧ ρ 6 = s ∧ ρ 11 = sites ∧ ρ 12 = 0 ∧ ρ 13 = s ∧ ρ 14 = n ∧ ρ 15 = 0 ∧
        (∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → ρ x = st.ρ x)) ∧
    (smRun ktPowE ktPowA2 st).μ = mem ∧ (smRun ktPowE ktPowA2 st).r = st.r := by
  simp +decide only [smOk, smRun, ktPowA2, Sm.ok, Sm.step, slEv, slRok, hμ,
    Function.update_apply, h1, h5, h6, m2, e0, Int.toNat_natCast, ite_true, ite_false, add_assoc]
  refine ⟨?_, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩, trivial⟩
  · and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _
  · intro x h10 h11 h12 h13 h14 h15
    simp [h10, h11, h12, h13, h14, h15]

theorem kt_powA {pc b r fr r₁ ctx dsc n s p sites : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {B : ℕ}
    (hpc : P[pc]? = some pcClog4Body) (hd : d < lim.depth) (hBw : (B : ℤ) ≤ lim.word)
    (hr : r+3 < lim.space) (hr₁ : r₁+1 < lim.space) (hc : ctx+6 < lim.space)
    (hds : dsc < lim.space) (hBs : lim.space ≤ B)
    (hB4 : 4^Nat.clog 4 (s*p) ≤ B) (hB1 : 4 ≤ B)
    (m1 : mem (r+1) = r₁) (f1 : mem (r₁+1) = ctx) (c0 : mem ctx = n) (c5 : mem (ctx+5) = s)
    (c6 : mem (ctx+6) = p) (m2 : mem (r+2) = dsc) (e0 : mem dsc = sites)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (lf1 : ((r₁+1 : ℕ) : ℤ) ∈ live)
    (lc0 : ((ctx : ℕ) : ℤ) ∈ live) (lc5 : ((ctx+5 : ℕ) : ℤ) ∈ live)
    (lc6 : ((ctx+6 : ℕ) : ℤ) ∈ live) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (le0 : ((dsc : ℕ) : ℤ) ∈ live) :
    smOk ktPowE lim P d B (ktPowA pc) (m3init [b,r,fr] mem live) ∧
    (let ρ := (smRun ktPowE (ktPowA pc) (m3init [b,r,fr] mem live)).ρ;
      ρ 1 = r ∧ ρ 2 = fr ∧ ρ 5 = n ∧ ρ 6 = s ∧ ρ 8 = Nat.clog 4 (s*p) ∧ ρ 11 = sites ∧
        ρ 12 = 0 ∧ ρ 13 = s ∧ ρ 14 = n ∧ ρ 15 = 0) ∧
    (smRun ktPowE (ktPowA pc) (m3init [b,r,fr] mem live)).μ = mem ∧
    (smRun ktPowE (ktPowA pc) (m3init [b,r,fr] mem live)).r = live ∧
    smCost ktPowE (ktPowA pc) (m3init [b,r,fr] mem live) ≤ 12*Nat.clog 4 (s*p)+300 := by
  obtain ⟨o1, ⟨a1, a2, a5, a6, a7⟩, aμ, ar⟩ := kt_A1 (lim := lim) (P := P) (d := d) (b := b)
    (fr := fr) (B := B) (by omega) hr₁ hc hBs m1 f1 c0 c5 c6 l1 lf1 lc0 lc5 lc6
  set s1 := smRun ktPowE ktPowA1 (m3init [b,r,fr] mem live) with hs1
  obtain ⟨ok, hst⟩ := kt_call_ok (lim := lim) (P := P) (d := d) (pc := pc) (B := B) (s := s) (q := p)
    s1 hpc hd hBw hB4 hB1 a6 a7
  set s2 := Sm.step ktPowE (.call pc [v 6, v 7] 8) s1 with hs2
  have b1 : s2.ρ 1 = r := by rw [hst]; simp [Function.update_apply, a1]
  have b5 : s2.ρ 5 = n := by rw [hst]; simp [Function.update_apply, a5]
  have b6 : s2.ρ 6 = s := by rw [hst]; simp [Function.update_apply, a6]
  have bμ : s2.μ = mem := by rw [hst]; exact aμ
  have br : s2.r = live := by rw [hst]; exact ar
  obtain ⟨o2, ⟨c1, c5', c6', c11, c12, c13, c14, c15, co⟩, cμ, cr⟩ := kt_A2 (lim := lim) (P := P)
    (d := d) (r := r) (fr := fr) (dsc := dsc) (n := n) (s := s) (sites := sites) (mem := mem) (B := B)
    s2 hds (by omega) hBs b1 b5 b6 bμ m2 e0 (by rw [br]; exact l2) (by rw [br]; exact le0)
  have hsm : smRun ktPowE (ktPowA pc) (m3init [b,r,fr] mem live) = smRun ktPowE ktPowA2 s2 := by
    rw [ktPowA, smRun_append]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ktPowA, kt_smOk_append]
    exact ⟨o1, ok, o2⟩
  · rw [hsm]
    refine ⟨c1, ?_, c5', c6', ?_, c11, c12, c13, c14, c15⟩
    · rw [co 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hst]
      simp [Function.update_apply, a2]
    · rw [co 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hst]
      simp
  · rw [hsm]; exact cμ
  · rw [hsm, cr, br]
  · rw [ktPowA, kt_smCost_append]
    have e1 : smCost ktPowE ktPowA1 (m3init [b,r,fr] mem live) ≤ 100 := by
      simp [smCost, ktPowA1, Sm.cost, Expr.cost]
    have h3 : smCost ktPowE ktPowA2 s2 ≤ 100 := by
      simp [smCost, ktPowA2, Sm.cost, Expr.cost]
    have h4 : Sm.cost ktPowE (.call pc [v 6, v 7] 8) s1 = 12*Nat.clog 4 (s*p)+24 := by
      simp [Sm.cost, Expr.cost, slEv, a6, a7, ktPowE]; omega
    have e2 : smCost ktPowE (.call pc [v 6, v 7] 8 :: ktPowA2) s1 ≤ 12*Nat.clog 4 (s*p)+200 := by
      show Sm.cost ktPowE _ s1 + smCost ktPowE ktPowA2 (Sm.step ktPowE _ s1) ≤ _
      rw [h4]; change _ + smCost ktPowE ktPowA2 s2 ≤ _; omega
    exact le_trans (Nat.add_le_add e1 e2) (by omega)

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsPowSeg1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `pow`: segment 1 (loads, `clog₄`, the count loop, the derived sizes)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem kt_ceil_lt (n s i : ℕ) (hs : 1 ≤ s) : i*s+0 < n ↔ i < (n+s-1)/s := by
  have : i < (n+s-1)/s ↔ (i+1)*s ≤ n+s-1 := by
    rw [Nat.lt_iff_add_one_le]; exact Nat.le_div_iff_mul_le (by omega)
  rw [this, Nat.add_mul, Nat.one_mul]; omega

theorem kt_cut_lt (A i : ℕ) : i*100000000000000000+100000000000000000 < A+1 ↔
    i < A/100000000000000000 := by
  have : i < A/100000000000000000 ↔ (i+1)*100000000000000000 ≤ A := by
    rw [Nat.lt_iff_add_one_le]; exact Nat.le_div_iff_mul_le (by omega)
  rw [this, Nat.add_mul, Nat.one_mul]; omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem kt_cnt_ok {B : ℕ} (E : SmEnv) (s0 : SlSt) (a b c Z N : ℕ) (h12 : s0.ρ 12 = b)
    (h13 : s0.ρ 13 = a) (h14 : s0.ρ 14 = c) (hZ : ∀ i, i*a+b < c ↔ i < Z)
    (hjb : ∀ j < N, j*a ≤ B ∧ j*a+b ≤ B) (hcnt : s0.ρ 15 + Z ≤ B) (hB1 : 1 ≤ B) :
    ∀ j < N, smOk E lim P d B ktCntBody (smIter E ktCntBody 9 s0 j) := by
  intro j hj
  obtain ⟨g0, g1, g2, -, -⟩ := kt_cnt_iter E s0 a b c Z h12 h13 h14 hZ j
  generalize smIter E ktCntBody 9 s0 j = s at *
  have e12 : s.ρ 12 = b := by rw [g0 12 (by norm_num) (by norm_num), h12]
  have e13 : s.ρ 13 = a := by rw [g0 13 (by norm_num) (by norm_num), h13]
  have e14 : s.ρ 14 = c := by rw [g0 14 (by norm_num) (by norm_num), h14]
  obtain ⟨hj1, hj2⟩ := hjb j hj
  have hm : min j Z ≤ Z := min_le_right _ _
  simp +decide only [smOk, ktCntBody, Sm.ok, Cn.ok, Cn.b, slEv, slRok, g1, g2, e12, e13, e14,
    add_assoc, Nat.add_zero]
  refine ⟨⟨⟨⟨⟨trivial, trivial, hj1⟩, trivial, hj2⟩, trivial⟩, fun hc => ?_⟩, trivial⟩
  have hjz : j < Z := (hZ j).mp (by simpa [e12, e13, e14] using hc)
  have : min j Z = j := by omega
  refine ⟨trivial, hB1, ?_⟩
  omega

theorem kt_seg1 {pc b r fr r₁ ctx dsc n s p sites : ℕ} {mem : ℕ → ℤ} {live r0 : Set ℤ}
    (hS : Std lim) (hpc : P[pc]? = some pcClog4Body) (hd : d < lim.depth) (hr0 : live ⊆ r0)
    (hr : r+3 < lim.space) (hr₁ : r₁+1 < lim.space) (hc : ctx+6 < lim.space)
    (hds : dsc < lim.space) (hB4 : 4^Nat.clog 4 (s*p) ≤ lim.space) (hB1 : 4 ≤ lim.space)
    (m1 : mem (r+1) = r₁) (f1 : mem (r₁+1) = ctx) (c0 : mem ctx = n) (c5 : mem (ctx+5) = s)
    (c6 : mem (ctx+6) = p) (m2 : mem (r+2) = dsc) (e0 : mem dsc = sites)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (lf1 : ((r₁+1 : ℕ) : ℤ) ∈ live)
    (lc0 : ((ctx : ℕ) : ℤ) ∈ live) (lc5 : ((ctx+5 : ℕ) : ℤ) ∈ live)
    (lc6 : ((ctx+6 : ℕ) : ℤ) ∈ live) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (le0 : ((dsc : ℕ) : ℤ) ∈ live) (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (hnn : n*n ≤ lim.space) (hlen : (n+s-1)/s*(n*n) ≤ lim.space)
    (hreq : (n+s-1)/s*(n*n)*(sites+1) ≤ lim.space) (hL : Nat.clog 4 (s*p)*20+3 ≤ lim.space)
    (hsit : sites+1 ≤ lim.space) (hc23 : 23 ≤ lim.space) :
    ∃ sF : SlSt, IEnds lim P d (smStmt (ktPowA pc) ;; (Stmt.for 9 (v 5) (smStmt ktCntBody) ;;
        smStmt ktPowB1)) (m3init [b,r,fr] mem live).σ r0
      (12*Nat.clog 4 (s*p)+108*n+700) (fun σ' r' => σ' = sF.σ ∧ sF.r ⊆ r') ∧
      sF.μ = mem ∧ live ⊆ sF.r ∧ sF.ρ 1 = r ∧ sF.ρ 2 = fr ∧ sF.ρ 8 = Nat.clog 4 (s*p) ∧
      sF.ρ 19 = (n+s-1)/s*(n*n)*(sites+1) ∧ sF.ρ 21 = Nat.clog 4 (s*p)*20+3 ∧ sF.ρ 22 = fr ∧
      sF.ρ 23 = 1 := by
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  obtain ⟨o1, ⟨a1, a2, a5, a6, a8, a11, a12, a13, a14, a15⟩, aμ, ar, ac⟩ := kt_powA (lim := lim)
    (P := P) (d := d) (pc := pc) (b := b) (B := lim.space) hpc hd hB hr hr₁ hc hds le_rfl hB4 hB1
    m1 f1 c0 c5 c6 m2 e0 l1 lf1 lc0 lc5 lc6 l2 le0
  set s0 := m3init [b,r,fr] mem live with hs0
  set sA := smRun ktPowE (ktPowA pc) s0 with hsA
  have hJn : (n+s-1)/s ≤ n := by
    refine Nat.div_le_of_le_mul ?_
    have e : s*n = s*(n-1)+s := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hsn; omega
      · rw [← Nat.mul_succ]; congr 1; omega
    have f : n-1 ≤ s*(n-1) := Nat.le_mul_of_pos_left _ hs1
    omega
  have hZ := kt_ceil_lt n s
  have hit := kt_cnt_iter ktPowE sA s 0 n ((n+s-1)/s) a12 a13 a14 (hZ · hs1)
  have hnB : n ≤ lim.space := by
    rcases Nat.eq_zero_or_pos n with h | h
    · omega
    · exact le_trans (Nat.le_mul_of_pos_right _ h) hnn
  have hjb : ∀ j < n, j*s ≤ lim.space ∧ j*s+0 ≤ lim.space := fun j hj =>
    ⟨le_trans (Nat.mul_le_mul hj.le hsn) hnn, by simpa using le_trans (Nat.mul_le_mul hj.le hsn) hnn⟩
  have hok := kt_cnt_ok (lim := lim) (P := P) (d := d) (B := lim.space) ktPowE sA s 0 n
    ((n+s-1)/s) n a12 a13 a14 (hZ · hs1) hjb (by rw [a15]; omega) (by omega)
  have hbody : ∀ a ∈ ktCntBody, a.dest ≠ some 9 := by simp [ktCntBody, Sm.dest]
  have hhi : ∀ j ≤ n, slRok (smIter ktPowE ktCntBody 9 sA j).ρ lim.space (v 5) ∧
      slEv (smIter ktPowE ktCntBody 9 sA j).ρ (v 5) = n := fun j hj =>
    ⟨by simp [slRok], by simp only [slEv]; rw [(hit j).1 5 (by norm_num) (by norm_num), a5]⟩
  obtain ⟨g0, g1, g2, gμ, gr⟩ := hit n
  set sN := smIter ktPowE ktCntBody 9 sA n with hsN
  have hpost : smOk ktPowE lim P d lim.space ktPowB1 sN := by
    have n5 : sN.ρ 5 = n := by rw [g0 5 (by norm_num) (by norm_num), a5]
    have n8 : sN.ρ 8 = Nat.clog 4 (s*p) := by rw [g0 8 (by norm_num) (by norm_num), a8]
    have n11 : sN.ρ 11 = sites := by rw [g0 11 (by norm_num) (by norm_num), a11]
    have n15 : sN.ρ 15 = (n+s-1)/s := by rw [g2, a15]; simp [min_eq_right hJn]
    generalize sN = st at *
    simp +decide only [smOk, ktPowB1, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, n5, n8,
      n11, n15, ite_true, ite_false, add_assoc]
    have c1 : 1 ≤ lim.space := le_trans (by norm_num) hc23
    have c20 : 20 ≤ lim.space := le_trans (by norm_num) hc23
    have c3 : 3 ≤ lim.space := le_trans (by norm_num) hc23
    have hM : Nat.clog 4 (s*p)*20 ≤ lim.space := le_trans (Nat.le_add_right _ _) hL
    exact ⟨⟨trivial, trivial, hnn⟩, ⟨trivial, trivial, hlen⟩, ⟨trivial, c1, hsit⟩,
      ⟨trivial, trivial, hreq⟩, ⟨trivial, c20, hM⟩, ⟨trivial, c3, hL⟩, trivial, c1, trivial⟩
  have key := smProc3_iends (lim := lim) (P := P) (d := d) (B := lim.space) ktPowE hB (ktPowA pc)
    ktPowB1 ktCntBody 9 (v 5) n s0 r0 (by rw [hs0]; exact hr0) o1 hbody hhi hok hpost
    (le_trans (by exact_mod_cast hnB) hB)
  have n5 : sN.ρ 5 = n := by rw [g0 5 (by norm_num) (by norm_num), a5]
  have n8 : sN.ρ 8 = Nat.clog 4 (s*p) := by rw [g0 8 (by norm_num) (by norm_num), a8]
  have n11 : sN.ρ 11 = sites := by rw [g0 11 (by norm_num) (by norm_num), a11]
  have n15 : sN.ρ 15 = (n+s-1)/s := by rw [g2, a15]; simp [min_eq_right hJn]
  have n1 : sN.ρ 1 = r := by rw [g0 1 (by norm_num) (by norm_num), a1]
  have n2 : sN.ρ 2 = fr := by rw [g0 2 (by norm_num) (by norm_num), a2]
  have hcb : ∀ st, smCost ktPowE ktCntBody st ≤ 100 := by
    intro st; simp [smCost, ktCntBody, Sm.cost, Cn.cost, Expr.cost]
  have hpc2 : smCost ktPowE ktPowB1 sN ≤ 200 := by
    simp [smCost, ktPowB1, Sm.cost, Expr.cost]
  refine ⟨smRun ktPowE ktPowB1 sN, key.mono ?_ (fun σ r h => h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ∑ j ∈ Finset.range n, ((v 5).cost + smCost ktPowE ktCntBody
        (smIter ktPowE ktCntBody 9 (smRun ktPowE (ktPowA pc) s0) j) + 7) ≤ n*108 := by
      have := Finset.sum_le_card_nsmul (Finset.range n) (fun j => (v 5).cost + smCost ktPowE
        ktCntBody (smIter ktPowE ktCntBody 9 (smRun ktPowE (ktPowA pc) s0) j) + 7) 108 (fun j _ => by
          have := hcb (smIter ktPowE ktCntBody 9 (smRun ktPowE (ktPowA pc) s0) j)
          simp [Expr.cost]; omega)
      simpa using this
    refine le_trans (Nat.add_le_add ac (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 le_rfl) le_rfl) hpc2)) ?_
    simp only [Expr.cost]
    omega
  · simp only [smRun, ktPowB1, Sm.step, slEv, Function.update_apply]; rw [gμ, aμ]
  · simp only [smRun, ktPowB1, Sm.step, slEv, Function.update_apply]; rw [gr, ar]
  · simp [smRun, ktPowB1, Sm.step, slEv, Function.update_apply, n1]
  · simp [smRun, ktPowB1, Sm.step, slEv, Function.update_apply, n2]
  · simp [smRun, ktPowB1, Sm.step, slEv, Function.update_apply, n8]
  · simp [smRun, ktPowB1, Sm.step, slEv, Function.update_apply, n5, n11, n15, n8]
  · simp [smRun, ktPowB1, Sm.step, slEv, Function.update_apply, n8]
  · simp [smRun, ktPowB1, Sm.step, slEv, Function.update_apply, n2]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsPowSeg2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `pow`: segment 2 (the powers of two, the cutoff arguments)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem kt_pow_ok {B : ℕ} (E : SmEnv) (s0 : SlSt) (fr L : ℕ) (h22 : s0.ρ 22 = fr)
    (h23 : s0.ρ 23 = 1) (hsp : fr+L ≤ lim.space) (hBs : lim.space ≤ B) (hpw : 2^L ≤ B)
    (hB2 : 2 ≤ B) :
    ∀ j < L, smOk E lim P d B ktPowBody (smIter E ktPowBody 9 s0 j) := by
  intro j hj
  obtain ⟨g0, g1, g2, -, -, -⟩ := kt_pow_iter E s0 fr h22 h23 j
  generalize smIter E ktPowBody 9 s0 j = s at *
  have e22 : s.ρ 22 = fr := by rw [g0 22 (by norm_num) (by norm_num), h22]
  have hp : 2^(j+1) ≤ 2^L := Nat.pow_le_pow_right (by norm_num) hj
  simp +decide only [smOk, ktPowBody, Sm.ok, slEv, slRok, Sm.step, g1, g2, e22, Function.update_apply,
    add_assoc]
  refine ⟨⟨⟨trivial, trivial, by omega⟩, trivial, by omega⟩, ⟨trivial, hB2, ?_⟩, trivial⟩
  calc 2^j*2 = 2^(j+1) := by ring
    _ ≤ 2^L := hp
    _ ≤ B := hpw

theorem kt_seg2 {r fr M R L : ℕ} {r0 : Set ℤ} (hS : Std lim) (s : SlSt) (hr0 : s.r ⊆ r0)
    (e1 : s.ρ 1 = r) (e2 : s.ρ 2 = fr) (e8 : s.ρ 8 = M) (e19 : s.ρ 19 = R) (e21 : s.ρ 21 = L)
    (e22 : s.ρ 22 = fr) (e23 : s.ρ 23 = 1) (hsp : fr+L ≤ lim.space) (hpw : 2^L ≤ lim.space)
    (hc : 100000000000000000 ≤ lim.space) (hA : M*16049728942921248+1 ≤ lim.space) :
    ∃ sF : SlSt, IEnds lim P d (smStmt [] ;; (Stmt.for 9 (v 21) (smStmt ktPowBody) ;;
        smStmt ktPowC1)) s.σ r0 (108*L+300) (fun σ' r' => σ' = sF.σ ∧ sF.r ⊆ r') ∧
      sF.μ = ktPowMem s.μ fr L ∧ s.r ⊆ sF.r ∧ m3cells fr L ⊆ sF.r ∧ sF.ρ 1 = r ∧ sF.ρ 2 = fr ∧
      sF.ρ 8 = M ∧ sF.ρ 19 = R ∧ sF.ρ 21 = L ∧ sF.ρ 22 = fr ∧ sF.ρ 12 = 100000000000000000 ∧
      sF.ρ 13 = 100000000000000000 ∧ sF.ρ 14 = M*16049728942921248+1 ∧ sF.ρ 15 = 0 := by
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  have hw := hS.const_le
  have hit := kt_pow_iter ktPowE s fr e22 e23
  have hLB : L ≤ lim.space := by
    have : L < 2^L := Nat.lt_two_pow_self
    omega
  have hok := kt_pow_ok (lim := lim) (P := P) (d := d) (B := lim.space) ktPowE s fr L e22 e23 hsp
    le_rfl hpw (by have := Nat.one_le_two_pow (n := L); omega)
  have hbody : ∀ a ∈ ktPowBody, a.dest ≠ some 9 := by simp [ktPowBody, Sm.dest]
  have hhi : ∀ j ≤ L, slRok (smIter ktPowE ktPowBody 9 s j).ρ lim.space (v 21) ∧
      slEv (smIter ktPowE ktPowBody 9 s j).ρ (v 21) = L := fun j hj =>
    ⟨by simp [slRok], by simp only [slEv]; rw [(hit j).1 21 (by norm_num) (by norm_num), e21]⟩
  obtain ⟨g0, g1, g2, gμ, gr, gc⟩ := hit L
  set sN := smIter ktPowE ktPowBody 9 s L with hsN
  have n1 : sN.ρ 1 = r := by rw [g0 1 (by norm_num) (by norm_num), e1]
  have n2 : sN.ρ 2 = fr := by rw [g0 2 (by norm_num) (by norm_num), e2]
  have n8 : sN.ρ 8 = M := by rw [g0 8 (by norm_num) (by norm_num), e8]
  have n19 : sN.ρ 19 = R := by rw [g0 19 (by norm_num) (by norm_num), e19]
  have n21 : sN.ρ 21 = L := by rw [g0 21 (by norm_num) (by norm_num), e21]
  have n22 : sN.ρ 22 = fr := by rw [g0 22 (by norm_num) (by norm_num), e22]
  have hpost : smOk ktPowE lim P d lim.space ktPowC1 sN := by
    generalize sN = st at *
    simp +decide only [smOk, ktPowC1, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, n8,
      ite_true, ite_false, add_assoc]
    have c1 : 1 ≤ lim.space := le_trans (by norm_num) hc
    have c2 : 16049728942921248 ≤ lim.space := le_trans (by norm_num) hc
    have c0 : 0 ≤ lim.space := Nat.zero_le _
    exact ⟨⟨trivial, c2, le_trans (Nat.le_add_right _ _) hA⟩, ⟨trivial, c1, hA⟩, hc, hc, c0, trivial⟩
  have key := smProc3_iends (lim := lim) (P := P) (d := d) (B := lim.space) ktPowE hB [] ktPowC1
    ktPowBody 9 (v 21) L s r0 hr0 trivial hbody hhi hok hpost (le_trans (by exact_mod_cast hLB) hB)
  have hcb : ∀ st, smCost ktPowE ktPowBody st ≤ 100 := by
    intro st; simp [smCost, ktPowBody, Sm.cost, Expr.cost]
  have hpc2 : smCost ktPowE ktPowC1 sN ≤ 200 := by
    simp [smCost, ktPowC1, Sm.cost, Expr.cost]
  refine ⟨smRun ktPowE ktPowC1 sN, key.mono ?_ (fun σ r h => h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · have h1 : ∑ j ∈ Finset.range L, ((v 21).cost + smCost ktPowE ktPowBody
        (smIter ktPowE ktPowBody 9 (smRun ktPowE [] s) j) + 7) ≤ L*108 := by
      have := Finset.sum_le_card_nsmul (Finset.range L) (fun j => (v 21).cost + smCost ktPowE
        ktPowBody (smIter ktPowE ktPowBody 9 (smRun ktPowE [] s) j) + 7) 108 (fun j _ => by
          have := hcb (smIter ktPowE ktPowBody 9 (smRun ktPowE [] s) j)
          simp [Expr.cost]; omega)
      simpa using this
    have h0 : smCost ktPowE [] s = 0 := rfl
    refine le_trans (Nat.add_le_add (le_of_eq h0) (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add h1 le_rfl) le_rfl) hpc2)) ?_
    simp only [Expr.cost]
    omega
  · simp only [smRun, ktPowC1, Sm.step, slEv, Function.update_apply]; exact gμ
  · exact gr
  · exact gc
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply, n1]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply, n2]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply, n8]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply, n19]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply, n21]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply, n22]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply, n8]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsPowSeg3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `pow`: segment 3 (the cutoff count and the record)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The record `[fr+L+6, r, fr, M, cut, R]` at `fr+L`. -/
theorem kt_pwpost {B fr L r M Z R : ℕ} (sB : SlSt) (hsp : fr+L+6 ≤ lim.space)
    (hBs : lim.space ≤ B) (hZ : Z+1 ≤ B)
    (e1 : sB.ρ 1 = r) (e8 : sB.ρ 8 = M) (e15 : sB.ρ 15 = Z) (e19 : sB.ρ 19 = R)
    (e21 : sB.ρ 21 = L) (e22 : sB.ρ 22 = fr) :
    smOk ktPowE lim P d B ktPowPost sB ∧ (smRun ktPowE ktPowPost sB).ρ 0 = fr+L ∧
    (∀ z, (z < fr+L ∨ fr+L+6 ≤ z) → (smRun ktPowE ktPowPost sB).μ z = sB.μ z) ∧
    Seg (smRun ktPowE ktPowPost sB).μ (fr+L)
      [((fr+L+6 : ℕ) : ℤ), (r : ℤ), (fr : ℤ), (M : ℤ), ((Z+1 : ℕ) : ℤ), (R : ℤ)] ∧
    sB.r ⊆ (smRun ktPowE ktPowPost sB).r ∧
    (∀ i < 6, ((fr+L+i : ℕ) : ℤ) ∈ (smRun ktPowE ktPowPost sB).r) := by
  simp +decide only [smOk, smRun, ktPowPost, Sm.ok, Sm.step, slEv, slRok,
    Function.update_apply, e1, e8, e15, e19, e21, e22, ite_true, ite_false, add_assoc]
  refine ⟨?_, trivial, ?_, ?_, ?_, ?_⟩
  · and_intros <;> first | trivial | omega
  · intro z hz
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Function.update_apply, List.getElem_cons_zero, List.getElem_cons_succ] <;> split_ifs <;> first | rfl | (exfalso; omega) | skip
  · intro z hz
    simp [hz]
  · intro i hi
    interval_cases i <;> simp

theorem kt_seg3 {r fr M R L : ℕ} {r0 : Set ℤ} (hS : Std lim) (s : SlSt) (hr0 : s.r ⊆ r0)
    (e1 : s.ρ 1 = r) (e8 : s.ρ 8 = M) (e19 : s.ρ 19 = R) (e21 : s.ρ 21 = L) (e22 : s.ρ 22 = fr)
    (e12 : s.ρ 12 = 100000000000000000) (e13 : s.ρ 13 = 100000000000000000)
    (e14 : s.ρ 14 = M*16049728942921248+1) (e15 : s.ρ 15 = 0) (hsp : fr+L+6 ≤ lim.space)
    (hMC : (M+1)*100000000000000000 ≤ lim.space) :
    ∃ sF : SlSt, IEnds lim P d (smStmt [] ;; (Stmt.for 9 (v 8) (smStmt ktCntBody) ;;
        smStmt ktPowPost)) s.σ r0 (108*M+300) (fun σ' r' => σ' = sF.σ ∧ sF.r ⊆ r') ∧
      sF.ρ 0 = fr+L ∧ (∀ z, (z < fr+L ∨ fr+L+6 ≤ z) → sF.μ z = s.μ z) ∧
      Seg sF.μ (fr+L) [((fr+L+6 : ℕ) : ℤ), (r : ℤ), (fr : ℤ), (M : ℤ),
        ((M*16049728942921248/100000000000000000+1 : ℕ) : ℤ), (R : ℤ)] ∧
      s.r ⊆ sF.r ∧ (∀ i < 6, ((fr+L+i : ℕ) : ℤ) ∈ sF.r) := by
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  have hZ := kt_cut_lt (M*16049728942921248)
  have hZM : M*16049728942921248/100000000000000000 ≤ M :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right M (by norm_num))
  have hMB : M ≤ lim.space := by omega
  have hit := kt_cnt_iter ktPowE s 100000000000000000 100000000000000000 (M*16049728942921248+1)
    (M*16049728942921248/100000000000000000) e12 e13 e14 hZ
  have hok := kt_cnt_ok (lim := lim) (P := P) (d := d) (B := lim.space) ktPowE s 100000000000000000
    100000000000000000 (M*16049728942921248+1) (M*16049728942921248/100000000000000000) M
    e12 e13 e14 hZ (fun j hj => ⟨by nlinarith, by nlinarith⟩) (by rw [e15]; omega) (by omega)
  have hbody : ∀ a ∈ ktCntBody, a.dest ≠ some 9 := by simp [ktCntBody, Sm.dest]
  have hhi : ∀ j ≤ M, slRok (smIter ktPowE ktCntBody 9 s j).ρ lim.space (v 8) ∧
      slEv (smIter ktPowE ktCntBody 9 s j).ρ (v 8) = M := fun j hj =>
    ⟨by simp [slRok], by simp only [slEv]; rw [(hit j).1 8 (by norm_num) (by norm_num), e8]⟩
  obtain ⟨g0, g1, g2, gμ, gr⟩ := hit M
  set sN := smIter ktPowE ktCntBody 9 s M with hsN
  have n1 : sN.ρ 1 = r := by rw [g0 1 (by norm_num) (by norm_num), e1]
  have n8 : sN.ρ 8 = M := by rw [g0 8 (by norm_num) (by norm_num), e8]
  have n19 : sN.ρ 19 = R := by rw [g0 19 (by norm_num) (by norm_num), e19]
  have n21 : sN.ρ 21 = L := by rw [g0 21 (by norm_num) (by norm_num), e21]
  have n22 : sN.ρ 22 = fr := by rw [g0 22 (by norm_num) (by norm_num), e22]
  have n15 : sN.ρ 15 = M*16049728942921248/100000000000000000 := by
    rw [g2, e15]; simp [min_eq_right hZM]
  obtain ⟨p1, p0, pμ, pSeg, pr, pc⟩ := kt_pwpost (lim := lim) (P := P) (d := d) (B := lim.space) sN
    hsp le_rfl (by omega) n1 n8 n15 n19 n21 n22
  have hcb : ∀ st, smCost ktPowE ktCntBody st ≤ 100 := by
    intro st; simp [smCost, ktCntBody, Sm.cost, Cn.cost, Expr.cost]
  have hpc2 : smCost ktPowE ktPowPost sN ≤ 200 := by
    simp [smCost, ktPowPost, Sm.cost, Expr.cost]
  have key := smProc3_iends (lim := lim) (P := P) (d := d) (B := lim.space) ktPowE hB [] ktPowPost
    ktCntBody 9 (v 8) M s r0 hr0 trivial hbody hhi hok p1 (le_trans (by exact_mod_cast hMB) hB)
  refine ⟨smRun ktPowE ktPowPost sN, key.mono ?_ (fun σ r h => h), p0, ?_, pSeg, ?_, pc⟩
  · have h1 : ∑ j ∈ Finset.range M, ((v 8).cost + smCost ktPowE ktCntBody
        (smIter ktPowE ktCntBody 9 (smRun ktPowE [] s) j) + 7) ≤ M*108 := by
      have := Finset.sum_le_card_nsmul (Finset.range M) (fun j => (v 8).cost + smCost ktPowE
        ktCntBody (smIter ktPowE ktCntBody 9 (smRun ktPowE [] s) j) + 7) 108 (fun j _ => by
          have := hcb (smIter ktPowE ktCntBody 9 (smRun ktPowE [] s) j)
          simp [Expr.cost]; omega)
      simpa using this
    have h0 : smCost ktPowE [] s = 0 := rfl
    refine le_trans (Nat.add_le_add (le_of_eq h0) (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add h1 le_rfl) le_rfl) hpc2)) ?_
    simp only [Expr.cost]
    omega
  · intro z hz
    rw [pμ z hz, gμ]
  · exact (gr.symm ▸ Set.Subset.refl _ : s.r ⊆ sN.r).trans pr

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsPowRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `pow`: the run of the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem kt_pow_run {pc b r fr r₁ ctx dsc n s p sites : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (hS : Std lim) (hpc : P[pc]? = some pcClog4Body) (hd : d < lim.depth)
    (hr : r+3 < lim.space) (hr₁ : r₁+1 < lim.space) (hc : ctx+6 < lim.space)
    (hds : dsc < lim.space) (hB4 : 4^Nat.clog 4 (s*p) ≤ lim.space) (hB1 : 4 ≤ lim.space)
    (m1 : mem (r+1) = r₁) (f1 : mem (r₁+1) = ctx) (c0 : mem ctx = n) (c5 : mem (ctx+5) = s)
    (c6 : mem (ctx+6) = p) (m2 : mem (r+2) = dsc) (e0 : mem dsc = sites)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (lf1 : ((r₁+1 : ℕ) : ℤ) ∈ live)
    (lc0 : ((ctx : ℕ) : ℤ) ∈ live) (lc5 : ((ctx+5 : ℕ) : ℤ) ∈ live)
    (lc6 : ((ctx+6 : ℕ) : ℤ) ∈ live) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (le0 : ((dsc : ℕ) : ℤ) ∈ live) (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (hnn : n*n ≤ lim.space) (hlen : (n+s-1)/s*(n*n) ≤ lim.space)
    (hreq : (n+s-1)/s*(n*n)*(sites+1) ≤ lim.space) (hL : Nat.clog 4 (s*p)*20+3 ≤ lim.space)
    (hsit : sites+1 ≤ lim.space) (hc23 : 23 ≤ lim.space)
    (hsp : fr+(Nat.clog 4 (s*p)*20+3)+6 ≤ lim.space)
    (hpw : 2^(Nat.clog 4 (s*p)*20+3) ≤ lim.space)
    (hcc : 100000000000000000 ≤ lim.space)
    (hA : Nat.clog 4 (s*p)*16049728942921248+1 ≤ lim.space)
    (hMC : (Nat.clog 4 (s*p)+1)*100000000000000000 ≤ lim.space) :
    IEnds lim P d (h2q3ktPowBody pc) ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live
      (12*Nat.clog 4 (s*p)+108*n+108*(Nat.clog 4 (s*p)*20+3)+108*Nat.clog 4 (s*p)+1300)
      fun σ' r' => ∃ sF : SlSt, σ' = sF.σ ∧ sF.r ⊆ r' ∧
        sF.ρ 0 = fr+(Nat.clog 4 (s*p)*20+3) ∧ live ⊆ sF.r ∧
        (∀ z, (z < fr ∨ fr+(Nat.clog 4 (s*p)*20+3)+6 ≤ z) → sF.μ z = mem z) ∧
        (∀ i < 6, ((fr+(Nat.clog 4 (s*p)*20+3)+i : ℕ) : ℤ) ∈ sF.r) ∧
        (∀ i < Nat.clog 4 (s*p)*20+3, ((fr+i : ℕ) : ℤ) ∈ sF.r) ∧
        Seg sF.μ (fr+(Nat.clog 4 (s*p)*20+3)) [((fr+(Nat.clog 4 (s*p)*20+3)+6 : ℕ) : ℤ), (r : ℤ),
          (fr : ℤ), (Nat.clog 4 (s*p) : ℤ),
          ((Nat.clog 4 (s*p)*16049728942921248/100000000000000000+1 : ℕ) : ℤ),
          (((n+s-1)/s*(n*n)*(sites+1) : ℕ) : ℤ)] ∧
        Seg sF.μ fr (powList 2 (Nat.clog 4 (s*p)*20+3)) := by
  have e : (m3init [b,r,fr] mem live).σ = ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ := by
    rw [m3init_σ]; rfl
  rw [← e]
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  obtain ⟨sF1, I1, μ1, l1', e1, e2, e8, e19, e21, e22, e23⟩ := kt_seg1 (lim := lim) (P := P) (d := d)
    (pc := pc) (b := b) (r0 := live) hS hpc hd (Set.Subset.refl _) hr hr₁ hc hds hB4 hB1 m1 f1 c0
    c5 c6 m2 e0 l1 lf1 lc0 lc5 lc6 l2 le0 hs1 hsn hnn hlen hreq hL hsit hc23
  unfold h2q3ktPowBody
  refine IEnds.seq (12*Nat.clog 4 (s*p)+108*n+700) I1 ?_ (by omega)
  rintro σ1 r1 ⟨rfl, hr1⟩
  obtain ⟨sF2, I2, μ2, s2a, s2b, f1', f2, f8, f19, f21, f22, f12, f13, f14, f15⟩ :=
    kt_seg2 (lim := lim) (P := P) (d := d) (r0 := r1) hS sF1 hr1 e1 e2 e8 e19 e21 e22 e23
      (by omega) hpw hcc hA
  refine IEnds.seq (108*(Nat.clog 4 (s*p)*20+3)+300) I2 ?_ (by omega)
  rintro σ2 r2 ⟨rfl, hr2⟩
  obtain ⟨sF3, I3, p0, pμ, pSeg, pr, pc'⟩ := kt_seg3 (lim := lim) (P := P) (d := d) (r0 := r2) hS
    sF2 hr2 f1' f8 f19 f21 f22 f12 f13 f14 f15 hsp hMC
  refine (I3.mono (by omega) ?_)
  rintro σ3 r3 ⟨rfl, hr3⟩
  refine ⟨sF3, rfl, hr3, p0, ?_, ?_, fun i hi => pc' i hi, fun i hi => ?_, ?_, ?_⟩
  · exact l1'.trans (s2a.trans pr)
  · intro z hz
    rw [pμ z (by omega), μ2]
    simp only [ktPowMem]
    rw [if_neg (by omega), μ1]
  · have := s2b (by simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega : ((fr+i : ℕ) : ℤ) ∈ m3cells fr (Nat.clog 4 (s*p)*20+3))
    exact pr this
  · exact pSeg
  · intro i hi
    rw [length_powList] at hi
    rw [pμ (fr+i) (by omega), μ2, getElem_powList]
    simp only [ktPowMem]
    rw [if_pos ⟨by omega, by omega⟩]
    congr 2
    omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsPowFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `pow`: the size facts (everything is below `polyBound 5000 5000`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem kt_pb_ge (x : OracleInst) [NeZero x.p] :
    10^18*(x.n+1)^3 ≤ polyBound 5000 5000 (foldedScratchOracleTask.pars x) := by
  have e : foldedScratchOracleTask.pars x = [x.n, x.U, x.s, x.p] := rfl
  rw [e]
  unfold polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  have h1 : x.n+1 ≤ (x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have h2 : (x.n+1)^3 ≤ ((x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))))^5000 :=
    calc (x.n+1)^3 ≤ (x.n+1)^5000 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ _ := Nat.pow_le_pow_left h1 _
  have h3 : 10^18 ≤ 2^5000 := by norm_num
  calc 10^18*(x.n+1)^3 ≤ 2^5000*(x.n+1)^3 := Nat.mul_le_mul_right _ h3
    _ ≤ _ := Nat.mul_le_mul_left _ h2

theorem kt_clog_pow (s p : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) :
    4^(Nat.clog 4 (s*p)) ≤ 4*(s*p) ∧ Nat.clog 4 (s*p) ≤ s*p := by
  have hsp : 1 ≤ s*p := Nat.mul_pos hs hp
  refine ⟨?_, Nat.clog_le_of_le_pow (Nat.lt_pow_self (by norm_num)).le⟩
  by_cases h : s*p ≤ 1
  · rw [Nat.clog_of_right_le_one h]; omega
  · have h1 := Nat.pow_pred_clog_lt_self (b := 4) (by norm_num) (show 1 < s*p by omega)
    have h2 : 0 < Nat.clog 4 (s*p) := Nat.clog_pos (by norm_num) (by omega)
    have : 4^(Nat.clog 4 (s*p)) = 4*4^(Nat.clog 4 (s*p)).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
    omega

theorem kt_W_le (x : OracleInst) [NeZero x.p] :
    h2Q3KW x ≤ polyBound 5000 5000 (foldedScratchOracleTask.pars x) :=
  (h2Q3_polyBound_n_le _ _ x).trans (polyBound_mono (by norm_num [h2Q3ValK]) (by norm_num [h2Q3ValK]) _)

theorem kt_pow_nums (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn0 : 0 < x.n) (hs1 : 1 ≤ x.s) (hpn : x.p ≤ x.n)
    (hsp4 : (x.s*x.p)^4 ≤ x.n) {sp : ℕ}
    (hsp : polyBound 5000 5000 (foldedScratchOracleTask.pars x) ≤ sp) :
    x.s ≤ x.n ∧ x.n*x.n ≤ sp ∧ (x.n+x.s-1)/x.s*(x.n*x.n) ≤ sp ∧
    (x.n+x.s-1)/x.s*(x.n*x.n)*(h2QSites x hp+1) ≤ sp ∧
    Nat.clog 4 (x.s*x.p)*20+9 ≤ sp ∧ h2QSites x hp+1 ≤ sp ∧ 23 ≤ sp ∧
    2^(Nat.clog 4 (x.s*x.p)*20+3) ≤ sp ∧ 100000000000000000 ≤ sp ∧
    Nat.clog 4 (x.s*x.p)*16049728942921248+1 ≤ sp ∧
    (Nat.clog 4 (x.s*x.p)+1)*100000000000000000 ≤ sp ∧ 4^Nat.clog 4 (x.s*x.p) ≤ sp ∧ 4 ≤ sp := by
  have hsp1 : 1 ≤ x.s*x.p := Nat.mul_pos hs1 (by omega)
  have hspn : x.s*x.p ≤ x.n := le_trans (Nat.le_self_pow (by norm_num) _) hsp4
  obtain ⟨hc1, hc2⟩ := kt_clog_pow x.s x.p hs1 (by omega)
  have hMn : Nat.clog 4 (x.s*x.p) ≤ x.n := hc2.trans hspn
  have hsn : x.s ≤ x.n := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hspn
  have hbig := kt_pb_ge x
  set pb := polyBound 5000 5000 (foldedScratchOracleTask.pars x) with hpb
  set n := x.n with hn
  have hn3 : n*n ≤ (n+1)^3 := by nlinarith [Nat.zero_le n]
  have hn3' : (n+1) ≤ (n+1)^3 := by nlinarith [Nat.zero_le n]
  have hbig2 : 10^18*(n+1) ≤ pb := le_trans (Nat.mul_le_mul_left _ hn3') hbig
  have hbig3 : n*n ≤ pb :=
    le_trans hn3 (le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) hbig)
  have hreq := h2q3kt_reqs_le x hp
  have hreq' : h2QReqs x hp ≤ sp := hreq.trans hsp
  have hlenpos : 0 < x.len :=
    Nat.mul_pos (Nat.div_pos (by omega) hs1) (Nat.mul_pos hn0 hn0)
  have hlen : (n+x.s-1)/x.s*(n*n) ≤ h2QReqs x hp := by
    show x.len ≤ x.len*runs x hp
    exact Nat.le_mul_of_pos_right _ (by simp [runs])
  have hrun : h2QSites x hp+1 ≤ runs x hp := by simp [runs, h2QSites]; omega
  have hW := h2q3km_pow_le_W x hp hpn hsp4 10 3 (by norm_num) (by norm_num)
  have hW2 := (kt_W_le x).trans hsp
  have hM2 : Nat.clog 4 (x.s*x.p)*20 ≤ 10*h2QSites x hp := by
    have : Nat.clog 4 (x.s*x.p) = mid x hp := rfl
    rw [this]; simp only [h2QSites]; omega
  have h4 : 4^Nat.clog 4 (x.s*x.p) ≤ 4*x.n := hc1.trans (Nat.mul_le_mul_left 4 hspn)
  have hbs : 10^18*(n+1) ≤ sp := hbig2.trans hsp
  refine ⟨hsn, hbig3.trans hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hlen.trans hreq'
  · have : (n+x.s-1)/x.s*(n*n)*(h2QSites x hp+1) ≤ h2QReqs x hp := by
      show x.len*(h2QSites x hp+1) ≤ x.len*runs x hp
      exact Nat.mul_le_mul_left _ hrun
    exact this.trans hreq'
  · omega
  · have : runs x hp ≤ h2QReqs x hp := by
      show runs x hp ≤ x.len*runs x hp
      exact Nat.le_mul_of_pos_left _ hlenpos
    omega
  · omega
  · calc 2^(Nat.clog 4 (x.s*x.p)*20+3) ≤ 2^(10*h2QSites x hp+3) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := hW.trans hW2
  · omega
  · omega
  · omega
  · omega
  · omega

theorem kt_n_le_reqs (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn0 : 0 < x.n) (hs1 : 1 ≤ x.s) :
    x.n ≤ h2QReqs x hp := by
  have hlenpos : 0 < x.len := Nat.mul_pos (Nat.div_pos (by omega) hs1) (Nat.mul_pos hn0 hn0)
  have h1 : x.n ≤ x.len := by
    show x.n ≤ (x.n+x.s-1)/x.s*(x.n*x.n)
    have hJ : 1 ≤ (x.n+x.s-1)/x.s := Nat.div_pos (by omega) hs1
    calc x.n ≤ x.n*x.n := Nat.le_mul_of_pos_right _ hn0
      _ = 1*(x.n*x.n) := (Nat.one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hJ
  exact h1.trans (Nat.le_mul_of_pos_right _ (by simp [runs]))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankTabsPowCtx` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `pow`: the pass context cells `n, s, p`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem kt_ctx_cells {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {mem : ℕ → ℤ}
    {live : Set ℤ} {ctx : ℕ} (h : H2QCtxOk ps lim x hp hn source plan b mem live ctx) :
    mem ctx = (x.n : ℤ) ∧ mem (ctx+5) = (x.s : ℤ) ∧ mem (ctx+6) = (x.p : ℤ) ∧
      ((ctx : ℕ) : ℤ) ∈ live ∧ ((ctx+5 : ℕ) : ℤ) ∈ live ∧ ((ctx+6 : ℕ) : ℤ) ∈ live := by
  obtain ⟨fr0, stop, hPI⟩ := h
  obtain ⟨⟨hIn,-,-,hFree⟩,-,hstop,hCtx,hCtxL,-⟩ := hPI
  have lc : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCtxL i (by positivity) (by exact_mod_cast hi); push_cast; simpa using this
  refine ⟨?_, ?_, ?_, by simpa using lc 0 (by norm_num), lc 5 (by norm_num), lc 6 (by norm_num)⟩
  · have := hCtx 0 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  · have := hCtx 5 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  · have := hCtx 6 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopFmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `top`: sub-skeleton (formats and specifications)

`h2Q3K1a_top` is the driver
```
tabs(r₀, z, side, oc) ; loc(r₀, oc) ; key(r₀, z, side, oc) ; band(...) ; fill(...) ; M[oc] := oc+2
```
(locals `0 r₀, 1 z, 2 side, 3 oc`, results into local `4`).

| sub-part | ABI | spec | size |
|---|---|---|---|
| `tabs` | `[r₀, z, side, oc]` | `H2Q3K1aTpTabsSpec` | M |
| `key` | `[r₀, z, side, oc]` | `H2Q3K1aTpKeySpec` | L |

* `tabs`: `run = ρ-L` at `oc+1` (the request split `z = ρ + runs·q`, one division), the reader
  record `[tab, p4, p3]` at `oc+2`, and the place tables `powList 4 (L+1)` at `oc+8`,
  `powList 3 L` at `oc+8+(S+1)`. It writes only below `lc`.
* `key`: after `loc`, the band key `[slab, bandNo, b]` at `oc+5`: `q = z/runs`, `slab = q/n²`, the
  residue of the pair `q mod n²` read from `red`, the position `(res mod side + side·j)`, `width =
  4^k·Σ good table` (the sum of the good table of the locator record), `bandNo = idx/width`. It
  writes only `[oc+5, oc+8)`.

Both fit `c·h2Q3KY` (`Y = (count+1)(sites+1)^4+log₂ n+1`): the divisions cost `O(log n)`, the table
loops `O(sites)`, the good-table sum `2^L ≤ count`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The `tabs` record: `run` at `oc+1`, the reader record at `oc+2`, the place tables. -/
def H2Q3K1aTpTabsAt (mem : ℕ → ℤ) (live : Set ℤ) (L S cnt oc : ℕ) (run : ℤ) : Prop :=
  mem (oc+1) = run ∧ ((oc+1 : ℕ) : ℤ) ∈ live ∧
  Seg mem (oc+2) [((h2q3k1aTab oc S cnt : ℕ) : ℤ),((oc+8 : ℕ) : ℤ),((oc+8+(S+1) : ℕ) : ℤ)] ∧
  oracleLightDenseSpan live (oc+2 : ℕ) 3 ∧
  Seg mem (oc+8) (powList 4 (L+1)) ∧ oracleLightDenseSpan live (oc+8 : ℕ) (L+1) ∧
  Seg mem (oc+8+(S+1)) (powList 3 L) ∧ oracleLightDenseSpan live (oc+8+(S+1) : ℕ) L

/-- (K1a-t1) `tabs(r₀, z, side, oc)`. -/
def H2Q3K1aTpTabsSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (a : ℕ) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp))
    (right : Bool) (oc : ℕ),
    H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc →
    IMeets lim P a d [(o.r₀ : ℤ),(z.val : ℤ),(if right then 1 else 0),(oc : ℤ)] mem live
      (c*h2Q3KY o.D)
      (fun _ μ' r' => (∀ y, (y < oc ∨ h2q3k1aLc oc (h2QSites x hp) ≤ y) → μ' y = mem y) ∧
        live ⊆ r' ∧ |h2q3k1aRun z| ≤ lim.word ∧
        H2Q3K1aTpTabsAt μ' r' (mid x hp+outer x hp) (h2QSites x hp) o.D.count oc (h2q3k1aRun z))

/-- (K1a-t2) `key(r₀, z, side, oc)`: the band key at `oc+5`, given the locator record. -/
def H2Q3K1aTpKeySpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (a : ℕ) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp))
    (right : Bool) (oc : ℕ),
    H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc →
    H2Q3K1aLocAt mem live (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)) →
    IMeets lim P a d [(o.r₀ : ℤ),(z.val : ℤ),(if right then 1 else 0),(oc : ℤ)] mem live
      (c*h2Q3KY o.D)
      (fun _ μ' r' => (∀ y, (y < oc+5 ∨ oc+8 ≤ y) → μ' y = mem y) ∧ live ⊆ r' ∧
        H2Q3K1aKeyAt μ' r' oc (h2q3k1aSlab z) (h2q3k1aBandNo hn source z right) b)

/-- The driver of `octx`. -/
def h2q3k1atpBody (A : H2Q3K1aAddr) (aT aK : ℕ) : Stmt :=
  .call aT [v 0, v 1, v 2, v 3] 4 ;;
  .call A.loc [v 0, v 3] 4 ;;
  .call aK [v 0, v 1, v 2, v 3] 4 ;;
  .call A.band [v 0, v 1, v 2, v 3] 4 ;;
  .call A.fill [v 0, v 1, v 2, v 3] 4 ;;
  .store (v 3) (v 3 +' k 2)

/-! ## Frames -/

theorem h2q3k1atp_mask_lt {n : ℕ} (Q : Finset (Fin n)) : h2q3k1aMask Q < 2^n := by
  unfold h2q3k1aMask
  calc ∑ i ∈ Q, 2^i.val ≤ ∑ i : Fin n, 2^i.val :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ i ∈ Finset.range n, 2^i := Fin.sum_univ_eq_sum_range (fun i => 2^i) n
    _ < 2^n := Nat.geomSum_lt (le_refl 2) (by simp)

/-- The locator record only reads `[lc, lc+(M+k)²+2^(M+k))`. -/
theorem h2q3k1atp_loc_frame {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {M k lc : ℕ}
    (h : H2Q3K1aLocAt mem live M k lc)
    (hSame : ∀ y, lc ≤ y → y < lc+((M+k)*(M+k)+2^(M+k)) → mem' y = mem y) (hLive : live ⊆ live') :
    H2Q3K1aLocAt mem' live' M k lc := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i j => ?_, fun i j => ?_, fun Q => ?_, fun i h0 hi => hLive (h4 i h0 hi)⟩
  · have hi := i.2; have hj := j.2
    have e : (i.val+1)*(M+k) ≤ (M+k)*(M+k) := Nat.mul_le_mul_right _ (by omega)
    rw [hSame _ (by omega) (by nlinarith [Nat.one_le_two_pow (n := M+k)]), h1 i j]
  · have hi := i.2; have hj := j.2
    have e : (M+i.val+1)*(M+k) ≤ (M+k)*(M+k) := Nat.mul_le_mul_right _ (by omega)
    rw [hSame _ (by omega) (by nlinarith [Nat.one_le_two_pow (n := M+k)]), h2 i j]
  · have := h2q3k1atp_mask_lt Q.1
    rw [hSame _ (by omega) (by omega), h3 Q]

/-- The key only reads `[oc+5, oc+8)`. -/
theorem h2q3k1atp_key_frame {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {oc s bn b : ℕ}
    (h : H2Q3K1aKeyAt mem live oc s bn b) (hSame : ∀ y, oc+5 ≤ y → y < oc+8 → mem' y = mem y)
    (hLive : live ⊆ live') : H2Q3K1aKeyAt mem' live' oc s bn b :=
  ⟨h.1.congr fun i hi => hSame _ (by omega) (by simp at hi; omega),
    fun i h0 hi => hLive (h.2 i h0 hi)⟩

/-- The tabs record only reads `[oc+1, oc+10+2·S+L)`. -/
theorem h2q3k1atp_tabs_frame {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {L S cnt oc : ℕ} {run : ℤ}
    (h : H2Q3K1aTpTabsAt mem live L S cnt oc run)
    (hSame : ∀ y, oc+1 ≤ y → y < oc+10+2*S+2*L → (y < oc+5 ∨ oc+8 ≤ y) → mem' y = mem y)
    (hLive : live ⊆ live')
    (hLS : L ≤ S) : H2Q3K1aTpTabsAt mem' live' L S cnt oc run := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, hLive h2, h3.congr fun i hi => ?_, fun i h0 hi => hLive (h4 i h0 hi),
    h5.congr fun i hi => ?_, fun i h0 hi => hLive (h6 i h0 hi),
    h7.congr fun i hi => ?_, fun i h0 hi => hLive (h8 i h0 hi)⟩
  · rw [hSame _ (by omega) (by omega) (by omega), h1]
  · simp at hi; exact hSame _ (by omega) (by omega) (by omega)
  · simp [powList] at hi; exact hSame _ (by omega) (by omega) (by omega)
  · simp [powList] at hi; exact hSame _ (by omega) (by omega) (by omega)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `top`: the run of the driver
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- The call of a procedure on the four locals (the result goes to local `4`). -/
theorem h2q3k1atp_call4 {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T p T' : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt} {Q : State → Set ℤ → Prop} {vals : List ℤ}
    (hv : [σ.loc 0, σ.loc 1, σ.loc 2, σ.loc 3] = vals)
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (hd : d < lim.depth) (hT : 6+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc 4 ret, μ'⟩ r' (T-(6+T')) Q) :
    IEnds lim P d (.call p [v 0, v 1, v 2, v 3] 4 ;; s) σ r T Q := by
  refine IEnds.callThenP5 (args := [v 0, v 1, v 2, v 3]) hp ?_ ?_ ?_ hd ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
  · simpa [Expr.val] using hv
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact reads_reg (by decide)
  · simp [Expr.cost]; omega
  · intro ret μ' r' hR
    have := h ret μ' r' hR
    simpa [Expr.cost] using this

/-- The call of a procedure on `r₀` and `oc`. -/
theorem h2q3k1atp_call2 {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T p T' : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt} {Q : State → Set ℤ → Prop} {vals : List ℤ}
    (hv : [σ.loc 0, σ.loc 3] = vals)
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (hd : d < lim.depth) (hT : 4+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc 4 ret, μ'⟩ r' (T-(4+T')) Q) :
    IEnds lim P d (.call p [v 0, v 3] 4 ;; s) σ r T Q := by
  refine IEnds.callThenP5 (args := [v 0, v 3]) hp ?_ ?_ ?_ hd ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [Expr.Safe]
  · simpa [Expr.val] using hv
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact reads_reg (by decide)
  · simp [Expr.cost]; omega
  · intro ret μ' r' hR
    have := h ret μ' r' hR
    simpa [Expr.cost] using this

/-- The final store `M[oc] := oc+2`. -/
theorem h2q3k1atp_store {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T oc : ℕ}
    {Q : State → Set ℤ → Prop} (h3 : σ.loc 3 = oc) (hsp : oc < lim.space)
    (hw : ((oc+2 : ℕ) : ℤ) ≤ lim.word) (hw0 : 2 ≤ lim.word) (hT : 10 ≤ T)
    (h : Q ⟨σ.loc, Function.update σ.mem oc ((oc : ℤ)+2)⟩ (insert (oc : ℤ) r)) :
    IEnds lim P d (.store (v 3) (v 3 +' k 2)) σ r T Q := by
  refine IEnds.store ?_ ?_ ?_ (reads_reg (by decide)) (reads_reg (by decide)) (by simp [Expr.cost]; omega) ?_
  · simp [Expr.Safe]
  · simp [Expr.Safe, Expr.val, h3]
    refine ⟨hw0, ?_⟩
    rw [abs_of_nonneg (by positivity)]; push_cast at hw; linarith
  · simp [Expr.val, h3, Limits.Addr]; omega
  · simpa [Expr.val, h3] using h

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `top`: the driver meets `H2Q3KOctxSpec`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

theorem h2q3k1atp_time (ct ck cl cb cf cr Y Y' : ℕ) (hY : Y' ≤ Y) (h1 : 1 ≤ Y) :
    ∃ Tt Tk Tl Tb Tf : ℕ, Tt = ct*Y ∧ Tk = ck*Y ∧ Tl = cl*Y' ∧ Tb = cb*Y' ∧ Tf = cf*Y' ∧
      Tt+Tk+Tl+Tb+Tf+60 ≤ (ct+ck+cl+cb+cf+cr+100)*Y := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have e1 : cl*Y' ≤ cl*Y := Nat.mul_le_mul_left _ hY
  have e2 : cb*Y' ≤ cb*Y := Nat.mul_le_mul_left _ hY
  have e3 : cf*Y' ≤ cf*Y := Nat.mul_le_mul_left _ hY
  have e : (ct+ck+cl+cb+cf+cr+100)*Y = ct*Y+ck*Y+cl*Y+cb*Y+cf*Y+cr*Y+100*Y := by ring
  rw [e]
  omega

/-- The reader contract with more fuel. -/
theorem h2q3k1atp_operOK_mono {lim : Limits} {P : Program} {pOper L : ℕ} {right : Bool} {run : ℤ}
    {ctx top fuel fuel' : ℕ} {operand : WalshOperandWords L → ℤ} {μ₀ : ℕ → ℤ} {live₀ : Set ℤ}
    (h : H2Q3KOperOK lim P pOper L right run ctx top fuel operand μ₀ live₀) (hf : fuel ≤ fuel') :
    H2Q3KOperOK lim P pOper L right run ctx top fuel' operand μ₀ live₀ := by
  intro d np op powers binLen fr u mem r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact (h d np op powers binLen fr u mem r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14).mono hf
    (fun _ _ _ hh => hh)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopCtx` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `top`: the reader record meets the reader contract
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- The reader record of `tabs`, `fill` and the final store, with the reader's fuel. -/
theorem h2q3k1atp_oper {lim : Limits} {P : Program} {pOper cr L S cnt oc top : ℕ} {right : Bool}
    {run : ℤ} {operand : WalshOperandWords L → ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hR : H2Q3K1aReaderSpec cr pOper P) (hStd : Std lim) (hS : S = 2*L)
    (hWk : h2q3k1aWk oc S cnt ≤ top) (htop : top ≤ lim.space) (hc : 12^L ≤ cnt)
    (h12 : ((12^L : ℕ) : ℤ) ≤ lim.word)
    (hT : H2Q3K1aTpTabsAt μ r L S cnt oc run)
    (hden : oracleLightDenseSpan r (h2q3k1aTab oc S cnt : ℕ) (12^L))
    (hval : ∀ u, μ (h2q3k1aTab oc S cnt+h2q3k1aIdx u) = operand u) :
    H2Q3KOperOK lim P pOper L right run (oc+2) top (cr*(L+1)) operand μ r := by
  obtain ⟨-, -, hs3, hd3, hs4, hd4, hs5, hd5⟩ := hT
  have hU : 16*S+64 ≤ (S+8)^2 := by nlinarith
  have hLc : h2q3k1aLc oc S = oc+16*(S+8)^2 := rfl
  have hTb : h2q3k1aTb oc S cnt = h2q3k1aLc oc S+S*S+cnt := rfl
  have hTab : h2q3k1aTab oc S cnt = h2q3k1aTb oc S cnt+cnt := rfl
  have hWk' : h2q3k1aWk oc S cnt = h2q3k1aTab oc S cnt+cnt := rfl
  have hsw := hStd.space_le
  refine hR lim L right run (oc+2) top operand μ r hStd h12
    (le_trans (by exact_mod_cast htop) hsw) ⟨h2q3k1aTab oc S cnt, oc+8, oc+8+(S+1), hs3, hd3, hs4, hd4,
    hs5, hd5, hval, hden, ?_, ?_, ?_, ?_⟩ <;> omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopDrv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `top`: the driver theorem
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

theorem h2q3k1atp_octx (Q : H2MDictReq) (ps : PlanStage) (hpc : ps.pairC ≤ planPairC)
    (ct ck cl cb cf cr : ℕ) (A : H2Q3K1aAddr) (aT aK : ℕ) (P : Program)
    (hP : P[A.octx]? = some (h2q3k1atpBody A aT aK))
    (hT : H2Q3K1aTpTabsSpec Q ps ct aT P) (hK : H2Q3K1aTpKeySpec Q ps ck aK P)
    (hL : H2Q3K1aLocSpec Q ps cl A P) (hB : H2Q3K1aBandSpec Q ps cb A P)
    (hF : H2Q3K1aFillSpec Q ps cf A P) (hR : H2Q3K1aReaderSpec cr A.oper P)
    (A' : H2Q3KAddr) (h1 : A'.octx = A.octx) (h2 : A'.oper = A.oper) :
    H2Q3KOctxSpec Q ps (ct+ck+cl+cb+cf+cr+100) A' P := by
  intro lim d x _ hp hn source plan b hb mem live o z right oc hRec hStd hd hfr hws hW
  rw [h1, h2]
  have hsw := hStd.space_le
  have hW2 : (2 : ℤ) ≤ lim.word := by have := hStd.const_le; omega
  obtain ⟨-, hpn, hsp⟩ := h2q3kw_of_rec hRec
  have hcnt12 := h2Q3KT_twelve_le_done hRec
  have hS : h2QSites x hp = 2*(mid x hp+outer x hp) := by simp only [h2QSites]; omega
  have hCW : h2Q3KColWs o.D = 64*(o.D.count+1)*(h2QSites x hp+8)^2+4096*(h2QSites x hp+8)^2 := rfl
  have hY : (o.D.count+1)*(h2QSites x hp+1)^4 ≤ h2Q3KY o.D := Nat.le_add_right _ _
  have hY1 : 1 ≤ h2Q3KY o.D := le_trans (Nat.mul_pos (by omega) (by positivity)) hY
  obtain ⟨Tt, Tk, Tl, Tb, Tf, eTt, eTk, eTl, eTb, eTf, hTot⟩ :=
    h2q3k1atp_time ct ck cl cb cf cr (h2Q3KY o.D) _ hY hY1
  have hpre : ∀ (dd : ℕ) (m : ℕ → ℤ) (l : Set ℤ), dd+20 ≤ lim.depth → (∀ y < oc, m y = mem y) →
      live ⊆ l → H2Q3K1aPre Q ps lim dd hn source plan b hb mem m live l o oc :=
    fun dd m l hdd hbl hl => ⟨hRec, hStd, hdd, hfr, hws, hW, hbl, hl⟩
  refine IMeets.of_body hP ?_
  unfold h2q3k1atpBody
  refine IEnds.mono (T := Tt+Tk+Tl+Tb+Tf+60) ?_ hTot (fun _ _ h => h)
  -- tabs
  have I1 := hT lim (d+1) hn source plan b hb mem mem live live o z right oc
    (hpre _ _ _ (by omega) (fun _ _ => rfl) (fun _ h => h))
  refine h2q3k1atp_call4 (by simp [frame]) I1 (by omega) (by omega) ?_
  intro ret1 μ1 r1 ⟨hf1, hl1, hrun, hTab1⟩
  -- loc
  have I2 := hL lim (d+1) hn source plan b hb mem μ1 live r1 o oc
    (hpre _ _ _ (by omega) (fun y hy => hf1 y (Or.inl hy)) hl1)
  refine h2q3k1atp_call2 (by simp [frame]) I2 (by omega) (by omega) ?_
  intro ret2 μ2 r2 ⟨hf2, hl2, hLoc2⟩
  -- the arithmetic of the layout
  obtain ⟨U, hU⟩ : ∃ U, U = (h2QSites x hp+8)^2 := ⟨_, rfl⟩
  have hU1 : 16*h2QSites x hp+64 ≤ U := by
    have e : (h2QSites x hp+8)^2 = h2QSites x hp*h2QSites x hp+16*h2QSites x hp+64 := by ring
    rw [hU, e]; omega
  have hU2 : h2QSites x hp*h2QSites x hp ≤ U := by
    have e : (h2QSites x hp+8)^2 = h2QSites x hp*h2QSites x hp+16*h2QSites x hp+64 := by ring
    rw [hU, e]; omega
  have hU3 : o.D.count ≤ o.D.count*U := Nat.le_mul_of_pos_right _ (by omega)
  have eLc : h2q3k1aLc oc (h2QSites x hp) = oc+16*U := by rw [hU]; rfl
  have eTb : h2q3k1aTb oc (h2QSites x hp) o.D.count =
      h2q3k1aLc oc (h2QSites x hp)+h2QSites x hp*h2QSites x hp+o.D.count := rfl
  have eTab : h2q3k1aTab oc (h2QSites x hp) o.D.count =
      h2q3k1aTb oc (h2QSites x hp) o.D.count+o.D.count := rfl
  have eWk : h2q3k1aWk oc (h2QSites x hp) o.D.count =
      h2q3k1aTab oc (h2QSites x hp) o.D.count+o.D.count := rfl
  have eCW : h2Q3KColWs o.D = 64*((o.D.count+1)*U)+4096*U := by rw [hCW, hU]; ring
  have hCW1 : o.D.count*U+U = (o.D.count+1)*U := by ring
  have hLsz : (mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp) ≤
      h2QSites x hp*h2QSites x hp+o.D.count := by
    have h2 : 2^(mid x hp+outer x hp) ≤ o.D.count :=
      le_trans (Nat.pow_le_pow_left (by norm_num) _) hcnt12
    have : (mid x hp+outer x hp)*(mid x hp+outer x hp) ≤ h2QSites x hp*h2QSites x hp :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hLS : mid x hp+outer x hp ≤ h2QSites x hp := by omega
  -- key
  have I3 := hK lim (d+1) hn source plan b hb mem μ2 live r2 o z right oc
    (hpre _ _ _ (by omega) (fun y hy => (hf2 y (Or.inl (by omega)) (Or.inl (by omega))).trans
      (hf1 y (Or.inl hy))) (hl1.trans hl2)) hLoc2
  refine h2q3k1atp_call4 (by simp [frame]) I3 (by omega) (by omega) ?_
  intro ret3 μ3 r3 ⟨hf3, hl3, hKey3⟩
  -- band
  have hLoc3 : H2Q3K1aLocAt μ3 r3 (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)) :=
    h2q3k1atp_loc_frame hLoc2 (fun y h1 h2 => hf3 y (Or.inr (by omega))) hl3
  have I4 := hB hpc lim (d+1) hn source plan b hb mem μ3 live r3 o z right oc
    (hpre _ _ _ (by omega) (fun y hy => (hf3 y (Or.inl (by omega))).trans
      ((hf2 y (Or.inl (by omega)) (Or.inl (by omega))).trans (hf1 y (Or.inl hy))))
      (hl1.trans (hl2.trans hl3))) hLoc3 hKey3
  refine h2q3k1atp_call4 (by simp [frame]) I4 (by omega) (by omega) ?_
  intro ret4 μ4 r4 ⟨hf4, hl4, hBand4⟩
  -- fill
  have hLoc4 : H2Q3K1aLocAt μ4 r4 (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)) :=
    h2q3k1atp_loc_frame hLoc3 (fun y h1 h2 => hf4 y (Or.inl (by omega)) (Or.inl (by omega)))
      hl4
  have hrun1 : μ1 (oc+1) = h2q3k1aRun z := hTab1.1
  have hrun4 : μ4 (oc+1) = h2q3k1aRun z := by
    rw [hf4 (oc+1) (Or.inl (by omega)) (Or.inl (by omega)), hf3 (oc+1) (Or.inl (by omega)),
      hf2 (oc+1) (Or.inl (by omega)) (Or.inl (by omega)), hrun1]
  have hlv4 : ((oc+1 : ℕ) : ℤ) ∈ r4 := hl4 (hl3 (hl2 hTab1.2.1))
  have I5 := hF hpc lim (d+1) hn source plan b hb mem μ4 live r4 o z right oc
    (hpre _ _ _ (by omega) (fun y hy => (hf4 y (Or.inl (by omega)) (Or.inl (by omega))).trans
      ((hf3 y (Or.inl (by omega))).trans
      ((hf2 y (Or.inl (by omega)) (Or.inl (by omega))).trans (hf1 y (Or.inl hy)))))
      (hl1.trans (hl2.trans (hl3.trans hl4)))) hLoc4 hBand4 hrun4 hlv4
  refine h2q3k1atp_call4 (by simp [frame]) I5 (by omega) (by omega) ?_
  intro ret5 μ5 r5 ⟨hf5, hl5, hden5, hval5⟩
  -- the frame chains
  have hch1 : ∀ y, oc+1 ≤ y → y < h2q3k1aLc oc (h2QSites x hp) → (y < oc+5 ∨ oc+8 ≤ y) →
      μ5 y = μ1 y := by
    intro y h1 h2 h3
    rw [hf5 y (Or.inl (by omega)) (Or.inl (by omega)), hf4 y (Or.inl (by omega)) (Or.inl (by omega)),
      hf3 y h3, hf2 y (Or.inl h2) (Or.inl (by omega))]
  have hch : ∀ y, (y < oc ∨ oc+h2Q3KColWs o.D ≤ y) → μ5 y = mem y := by
    intro y hy
    rcases hy with hy | hy
    · rw [hf5 y (Or.inl (by omega)) (Or.inl (by omega)), hf4 y (Or.inl (by omega)) (Or.inl (by omega)),
        hf3 y (Or.inl (by omega)), hf2 y (Or.inl (by omega)) (Or.inl (by omega)),
        hf1 y (Or.inl hy)]
    · rw [hf5 y (Or.inr (by omega)) (Or.inr hy), hf4 y (Or.inr (by omega)) (Or.inr hy),
        hf3 y (Or.inr (by omega)), hf2 y (Or.inr (by omega)) (Or.inr hy),
        hf1 y (Or.inr (by omega))]
  have hrun5 : μ5 (oc+1) = h2q3k1aRun z := by
    rw [hch1 (oc+1) le_rfl (by omega) (Or.inl (by omega)), hrun1]
  have hspc : oc+2 ≤ lim.space := by omega
  refine h2q3k1atp_store (oc := oc) (by simp [frame]) (by omega) (le_trans (by exact_mod_cast hspc) hsw) hW2
    (by omega) ?_
  have hupd : ∀ y, y ≠ oc → Function.update μ5 oc ((oc : ℤ)+2) y = μ5 y :=
    fun y hy => Function.update_of_ne hy _ _
  have hrun6 : Function.update μ5 oc ((oc : ℤ)+2) (oc+1) = h2q3k1aRun z := by
    rw [hupd _ (by omega), hrun5]
  dsimp only
  refine ⟨?_, ?_, oc+2, h2q3k1aRun z, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hupd y (by rcases hy with hy | hy <;> omega), hch y hy]
  · exact hl1.trans (hl2.trans (hl3.trans (hl4.trans (hl5.trans (Set.subset_insert _ _)))))
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp
    · simpa using hrun6
  · intro i h0 hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · exact Set.mem_insert_of_mem _ (by simpa using hl5 (hl4 (hl3 (hl2 hTab1.2.1))))
  · exact hrun
  · exact le_trans (by exact_mod_cast hspc) hsw
  · have hT6 := h2q3k1atp_tabs_frame hTab1 (mem' := Function.update μ5 oc ((oc : ℤ)+2))
      (live' := insert (oc : ℤ) r5)
      (fun y h1 h2 h3 => by
        rw [hupd y (by omega), hch1 y h1 (by omega) h3])
      (hl2.trans (hl3.trans (hl4.trans (hl5.trans (Set.subset_insert _ _))))) hLS
    have h12 : ((12^(mid x hp+outer x hp) : ℕ) : ℤ) ≤ lim.word := by
      have h1 := h2q3km_pow_le_W x hp hpn hsp 2 0 (by norm_num) (by norm_num)
      have h2 : 12^(mid x hp+outer x hp) ≤ 2^(2*h2QSites x hp+0) :=
        calc 12^(mid x hp+outer x hp) ≤ 16^(mid x hp+outer x hp) := Nat.pow_le_pow_left (by norm_num) _
          _ = 2^(4*(mid x hp+outer x hp)) := by
              rw [show (16 : ℕ) = 2^4 by norm_num, ← pow_mul]
          _ = 2^(2*h2QSites x hp+0) := by congr 1; omega
      exact le_trans (by exact_mod_cast le_trans h2 h1) hW
    have hOK := h2q3k1atp_oper (right := right) (operand := h2Q3KOp hn source plan b hb z right) (top := oc+h2Q3KColWs o.D) (hR := hR) hStd hS (hWk := by omega)
      (htop := by omega) hcnt12 h12 hT6
      (h2q3_dense_mono (Set.subset_insert _ _) hden5)
      (fun u => by rw [hupd _ (by omega)]; exact hval5 u)
    refine h2q3k1atp_operOK_mono hOK ?_
    have hc1 : cr ≤ ct+ck+cl+cb+cf+cr+100 := by omega
    have hc2 : (mid x hp+outer x hp)+1 ≤ (h2QSites x hp+1)^3 :=
      le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    exact Nat.mul_le_mul hc1 hc2

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopWord` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`: word bounds shared by `tabs` and `key`

`2^(i·S)·(n+1)^j ≤ h2Q3KW` for `i ≤ 50`, `j ≤ 3000`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k1tp_pow_mul_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hpn : x.p ≤ x.n)
    (hsp : (x.s*x.p)^4 ≤ x.n) (i j : ℕ) (hi : i ≤ 50) (hj : j ≤ 3000) :
    2^(i*h2QSites x hp)*(x.n+1)^j ≤ h2Q3KW x := by
  have h2 := h2Q3S_two_sites x hp
  have hQ := h2q3km_Q_le x hp hpn hsp
  have h7 : (2^(h2QSites x hp))^i ≤ (2^48*((x.s+1)*(x.p+1))^12)^i := Nat.pow_le_pow_left h2 _
  have h8 : ((x.s+1)*(x.p+1))^(12*i) ≤ (4*(x.n+1))^(12*i) := Nat.pow_le_pow_left hQ _
  have e1 : 2^(i*h2QSites x hp) = (2^(h2QSites x hp))^i := by rw [← pow_mul]; ring_nf
  have e2 : (2^48*((x.s+1)*(x.p+1))^12)^i = 2^(48*i)*((x.s+1)*(x.p+1))^(12*i) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have e3 : (4*(x.n+1))^(12*i) = 2^(24*i)*(x.n+1)^(12*i) := by
    rw [mul_pow, show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; ring_nf
  unfold h2Q3KW
  rw [h2q3kw_W_eq, e1]
  calc (2^(h2QSites x hp))^i*(x.n+1)^j ≤ (2^(48*i)*(2^(24*i)*(x.n+1)^(12*i)))*(x.n+1)^j := by
        refine Nat.mul_le_mul_right _ (h7.trans ?_)
        rw [e2]; refine Nat.mul_le_mul_left _ (h8.trans ?_); rw [e3]
    _ = 2^(72*i)*(x.n+1)^(12*i+j) := by ring
    _ ≤ 2^4096*(x.n+1)^4096 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopZb` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`: the size of a request `z` against the word

`z+1 ≤ n³·(S+1)`, `clog₄(z+1) ≤ 2(⌊log₂ n⌋+1)+S`, `2·(S+1)·2^(2c) ≤ h2Q3KW`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k1tp_sites_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    h2QSites x hp = 2*(mid x hp+outer x hp) := by
  simp only [h2QSites]; omega

theorem h2q3k1tp_z_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (z : Fin (h2QReqs x hp)) : z.val+1 ≤ x.n^3*(h2QSites x hp+1) := by
  have h1 := h2q3wr_len_le hn hs
  have h2 : z.val < x.len*(h2QSites x hp+1) := by
    have := z.2
    have e : h2QReqs x hp = x.len*(h2QSites x hp+1) := by
      simp only [h2QReqs, runs, h2q3k1tp_sites_eq x hp]
    omega
  have h3 : x.len*(h2QSites x hp+1) ≤ x.n^3*(h2QSites x hp+1) := Nat.mul_le_mul_right _ h1
  omega

theorem h2q3k1tp_n_lt (n : ℕ) (hn : 0 < n) : n < 2^(Nat.log 2 n+1) :=
  Nat.lt_pow_succ_log_self (by norm_num) n

theorem h2q3k1tp_clog_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (z : Fin (h2QReqs x hp)) :
    Nat.clog 4 (z.val+1) ≤ 2*(Nat.log 2 x.n+1)+h2QSites x hp := by
  have h1 := h2q3k1tp_z_le x hp hn hs z
  have h2 := h2q3k1tp_n_lt x.n hn
  set t := Nat.log 2 x.n+1 with ht
  set S := h2QSites x hp
  have h3 : S+1 ≤ 2^S := Nat.lt_two_pow_self
  have h4 : x.n^3 ≤ (2^t)^3 := Nat.pow_le_pow_left h2.le 3
  have h5 : z.val+1 ≤ 2^(3*t+S) := by
    calc z.val+1 ≤ x.n^3*(S+1) := h1
      _ ≤ (2^t)^3*2^S := Nat.mul_le_mul h4 h3
      _ = 2^(3*t+S) := by rw [← pow_mul, ← pow_add]; ring_nf
  have h6 : 2^(3*t+S) ≤ 4^(2*t+S) := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (h5.trans h6)

/-- The word bound of the division `z / (S+1)` with `m = 2·clog₄(z+1)`. -/
theorem h2q3k1tp_div_word (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hpn : x.p ≤ x.n) (hsp : (x.s*x.p)^4 ≤ x.n) (z : Fin (h2QReqs x hp)) :
    2*((h2QSites x hp+1)*2^(Nat.clog 4 (z.val+1)+Nat.clog 4 (z.val+1))) ≤ h2Q3KW x := by
  have h1 := h2q3k1tp_clog_le x hp hn hs z
  have h2 := h2q3k1tp_n_lt x.n hn
  have h2' : 2^(Nat.log 2 x.n+1) ≤ 2*(x.n+1) := by
    rw [pow_succ]; have := Nat.pow_log_le_self 2 (show x.n ≠ 0 by omega); omega
  set t := Nat.log 2 x.n+1 with ht
  set S := h2QSites x hp
  set c := Nat.clog 4 (z.val+1)
  have h3 : S+1 ≤ 2^S := Nat.lt_two_pow_self
  have h4 : 2^(c+c) ≤ 2^(4*t+2*S) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2^(4*t) ≤ 16*(x.n+1)^4 := by
    calc 2^(4*t) = (2^t)^4 := by rw [← pow_mul]; ring_nf
      _ ≤ (2*(x.n+1))^4 := Nat.pow_le_pow_left h2' 4
      _ = 16*(x.n+1)^4 := by ring
  have h6 : 2*((S+1)*2^(c+c)) ≤ 32*(2^(3*S)*(x.n+1)^4) := by
    calc 2*((S+1)*2^(c+c)) ≤ 2*(2^S*2^(4*t+2*S)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h3 h4)
      _ = 2*(2^(3*S)*2^(4*t)) := by rw [← pow_add, ← pow_add]; congr 2; ring_nf
      _ ≤ 2*(2^(3*S)*(16*(x.n+1)^4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h5)
      _ = 32*(2^(3*S)*(x.n+1)^4) := by ring
  have h7 : 32*(2^(3*S)*(x.n+1)^4) ≤ 2^(3*S)*(x.n+1)^9 := by
    have : 32 ≤ (x.n+1)^5 :=
      calc 32 = 2^5 := by norm_num
        _ ≤ (x.n+1)^5 := Nat.pow_le_pow_left (by omega) 5
    calc 32*(2^(3*S)*(x.n+1)^4) = 2^(3*S)*(32*(x.n+1)^4) := by ring
      _ ≤ 2^(3*S)*((x.n+1)^5*(x.n+1)^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)
      _ = 2^(3*S)*(x.n+1)^9 := by rw [← pow_add]
  exact h6.trans (h7.trans (h2q3k1tp_pow_mul_le x hp hpn hsp 3 9 (by norm_num) (by norm_num)))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `top`: the stubs and the composition

`h2Q3K1a_top_done : type_of% @h2Q3K1a_top` is proved here from the two leaf stubs below.

| stub | size | template | notes |
|---|---|---|---|
| `h2q3k1atp_tabs` | M | `h2q3sDivBody`/`h2q3bDiv_imeets` (the split `z = ρ+runs·q`), `powTable_meets` | `run := ρ-L` at `oc+1`, `[tab, p4, p3]` at `oc+2`, `powList 4 (L+1)` at `oc+8`, `powList 3 L` at `oc+8+(S+1)`. Writes only in `[oc+1, lc)`. The bounds `run ≤ word`, `4^L ≤ 12^L ≤ word` from `h2q3kw_of_rec`, `h2q3km_pow_le_W`. |
| `h2q3k1atp_key` | L | the position stage `FrontierH2_Q3_DictWordsPos*` (`h2q3wpBody`), `h2q3sDivBody` | `[slab, bandNo, b]` at `oc+5`. `q = z/runs`, `slab = q/n²`, residue from `red`, the position, `width = 4^k·Σ good table` (sum of the `2^L` good-table cells at `lc+L²`), `bandNo = idx/width`. Writes only `[oc+5, oc+8)`. |

The layout `h2q3k1aLc`, the word facts and the frames of the helpers are in `TopFmt`, the run of
the driver in `TopRun`, `TopMain`, `TopCtx`, `TopDrv` (`h2q3k1atp_octx`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (K1a-t1, M) `tabs`. -/
theorem h2q3k1atp_tabs (Q : H2MDictReq) (ps : PlanStage) : ∃ c : ℕ,
    Nonempty (H2Q3KSub ℕ 1 (fun a _ => a) (fun _ _ => True) (H2Q3K1aTpTabsSpec Q ps c)) := by
  sorry

/-- (K1a-t2, L) `key`. -/
theorem h2q3k1atp_key (Q : H2MDictReq) (ps : PlanStage) : ∃ c : ℕ,
    Nonempty (H2Q3KSub ℕ 1 (fun a _ => a) (fun _ _ => True) (H2Q3K1aTpKeySpec Q ps c)) := by
  sorry

/-- (proved) The top part from `tabs` and `key`. -/
def h2q3k1atpPart (Q : H2MDictReq) (ps : PlanStage) (hpc : ps.pairC ≤ planPairC)
    (cl cb cf cr ct ck : ℕ)
    (sT : H2Q3KSub ℕ 1 (fun a _ => a) (fun _ _ => True) (H2Q3K1aTpTabsSpec Q ps ct))
    (sK : H2Q3KSub ℕ 1 (fun a _ => a) (fun _ _ => True) (H2Q3K1aTpKeySpec Q ps ck)) :
    H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.octx)
      (fun A P => H2Q3K1aLocSpec Q ps cl A P ∧ H2Q3K1aBandSpec Q ps cb A P ∧
        H2Q3K1aFillSpec Q ps cf A P ∧ H2Q3K1aReaderSpec cr A.oper P)
      (H2Q3K1aTopSpec Q ps (ct+ck+cl+cb+cf+cr+100)) where
  lib A := [h2q3k1atpBody A (A.octx+1+sT.ent 0) (A.octx+1+sT.len+sK.ent 0)] ++
    (sT.lib (A.octx+1+sT.ent 0) ++ sK.lib (A.octx+1+sT.len+sK.ent 0))
  len := sT.len+sK.len+1
  hlen A := by simp [sT.hlen, sK.hlen]
  ent := ![0]
  spec A P base hown hinst hNeed A' hA1 hA2 := by
    obtain ⟨hL, hB, hF, hR⟩ := hNeed
    have hA : A.octx = base := by simpa using hown 0
    subst hA
    obtain ⟨h1, h23⟩ := h2Q3K_installed_append hinst
    obtain ⟨h2, h3⟩ := h2Q3K_installed_append h23
    have hP : P[A.octx]? = some (h2q3k1atpBody A (A.octx+1+sT.ent 0) (A.octx+1+sT.len+sK.ent 0)) := by
      simpa using h1 0 (by simp)
    have h2' : Installed P (A.octx+1) (sT.lib (A.octx+1+sT.ent 0)) := by simpa using h2
    have h3' : Installed P (A.octx+1+sT.len) (sK.lib (A.octx+1+sT.len+sK.ent 0)) := by
      simpa [sT.hlen, Nat.add_assoc] using h3
    have hTs := sT.spec (A.octx+1+sT.ent 0) P (A.octx+1)
      (fun i => by fin_cases i; simp [Nat.add_assoc]) h2' trivial
    have hKs := sK.spec (A.octx+1+sT.len+sK.ent 0) P (A.octx+1+sT.len)
      (fun i => by fin_cases i; simp [Nat.add_assoc]) h3' trivial
    exact h2q3k1atp_octx Q ps hpc ct ck cl cb cf cr A _ _ P hP hTs hKs hL hB hF hR A' hA1 hA2

/-- (F1a-t, proved from the two leaf stubs) -/
theorem h2Q3K1a_top_done : type_of% @h2Q3K1a_top := by
  intro Q ps hpc cl cb cf cr
  obtain ⟨ct, ⟨sT⟩⟩ := h2q3k1atp_tabs Q ps
  obtain ⟨ck, ⟨sK⟩⟩ := h2q3k1atp_key Q ps
  exact ⟨_, ⟨h2q3k1atpPart Q ps hpc cl cb cf cr ct ck sT sK⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3K1a_top_done

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyPow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the power procedure `b^e`

Frame `[b, e, i, acc]`; returns `b^e` in local `0`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1akPowBody : Stmt :=
  smStmt [.set 3 (k 1)] ;; (Stmt.for 2 (v 1) (smStmt [.set 3 (v 3 *' v 0)]) ;; smStmt [.set 0 (v 3)])

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem h2q3k1akPow_iter (b e : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ e, (smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j).ρ 0 = b ∧
      (smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j).ρ 1 = e ∧
      (smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j).ρ 2 = j ∧
      (smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j).ρ 3 = b^j ∧
      (smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j).μ = μ ∧
      (smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init, Sm.step, slEv, Function.update_apply]
  | succ j ih =>
    intro hj
    obtain ⟨a0, a1, a2, a3, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j = s at *
    simp [smRun, Sm.step, slEv, a0, a3, hm, hr, Function.update_apply, pow_succ, a1]

theorem h2q3k1akPow_imeets (E : SmEnv) {B p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3k1akPowBody)
    (b e : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hpw : ∀ j ≤ e, b^j ≤ B) (h1 : 1 ≤ B)
    (hn : (e : ℤ) ≤ lim.word) :
    IMeets lim P p d [(b : ℤ), (e : ℤ)] μ r0 (20*e+40)
      fun ret μ' r' => ret = ((b^e : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3k1akPow_iter E b e μ r0
  refine (m3proc3_imeets (d := d) E hB [.set 3 (k 1)] [.set 0 (v 3)] [.set 3 (v 3 *' v 0)] 2 (v 1) e
    [b, e] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono ?_ ?_
  · simp only [smOk, Sm.ok, slRok, and_true]; exact h1
  · simp [Sm.dest]
  · intro j hj
    obtain ⟨a0, a1, a2, a3, hm, hr⟩ := hit j hj
    generalize smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j = s at a0 a1 a2 a3 hm hr ⊢
    simp [slRok, slEv, a1]
  · intro j hj
    obtain ⟨a0, a1, a2, a3, hm, hr⟩ := hit j hj.le
    have := hpw (j+1) (by omega)
    generalize smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j = s at a0 a1 a2 a3 hm hr ⊢
    simp only [smOk, Sm.ok, slRok, slEv, a0, a3, and_true]
    exact ⟨trivial, trivial, by rw [← pow_succ]; exact this⟩
  · simp only [smOk, Sm.ok, slRok, and_true, trivial]
  · simp only [m3cost, smCost, Sm.cost, Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨a0, a1, a2, a3, hm, hr⟩ := hit e le_rfl
    unfold m3fin at h1 h2 h3
    generalize smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) e = s at *
    simp [smRun, Sm.step, slEv, a3, hm, hr] at h1 h2 h3
    exact ⟨h1, h2, h3⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyPcm` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the popcount procedure `pcm(m, L)`

Frame `[m, L, i, c, r, j, P]`. For `m < 2^L`: the greedy descent `j = L-1-i`, `P = 2^j`
(a `pow` call), `if P ≤ r then c += 1, r -= P`. Returns the popcount of `m` and never touches
memory. The oracle `pw` is the `pow` procedure.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The oracle of `pcm`: the power. -/
def h2q3k1akPcE : SmEnv where
  O _ vals _ := vals.getD 0 0 ^ vals.getD 1 0
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc _ vals := 20*vals.getD 1 0+40

def h2q3k1akPcBody (pw : ℕ) : List Sm :=
  [.set 5 ((v 1 -' k 1) -' v 2), .call pw [k 2, v 5] 6,
   .cset (.lt (v 6) (v 4 +' k 1)) 3 (v 3 +' k 1),
   .cset (.lt (v 6) (v 4 +' k 1)) 4 (v 4 -' v 6)]

def h2q3k1akPcProc (pw : ℕ) : Stmt :=
  smStmt [.set 3 (k 0), .set 4 (v 0)] ;;
    (Stmt.for 2 (v 1) (smStmt (h2q3k1akPcBody pw)) ;; smStmt [.set 0 (v 3)])

/-- The invariant of the descent. -/
def h2q3k1akPcInv (m L i c r : ℕ) : Prop :=
  c+h2q3k1abPc r = h2q3k1abPc m ∧ r < 2^(L-i) ∧ c ≤ i

theorem h2q3k1akPc_inv_step (m L i c r : ℕ) (hi : i < L) (h : h2q3k1akPcInv m L i c r) :
    h2q3k1akPcInv m L (i+1) (if 2^(L-1-i) < r+1 then c+1 else c)
      (if 2^(L-1-i) < r+1 then r-2^(L-1-i) else r) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : L-i = (L-1-i)+1 := by omega
  rw [e, pow_succ] at h2
  have e2 : L-(i+1) = L-1-i := by omega
  unfold h2q3k1akPcInv
  rw [e2]
  split_ifs with hc
  · have hr : 2^(L-1-i) ≤ r := by omega
    have hlog : Nat.log 2 r = L-1-i := Nat.log_eq_of_pow_le_of_lt_pow hr (by rw [pow_succ]; omega)
    have := h2q3k1abPc_step r (by have := Nat.one_le_two_pow (n := L-1-i); omega)
    rw [hlog] at this
    exact ⟨by omega, by omega, by omega⟩
  · exact ⟨h1, by omega, by omega⟩

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1akPc_body_run (pw : ℕ) (s : SlSt) (m L i c r : ℕ) (a0 : s.ρ 0 = m) (a1 : s.ρ 1 = L)
    (a2 : s.ρ 2 = i) (a3 : s.ρ 3 = c) (a4 : s.ρ 4 = r) (hi : i < L) :
    smRun h2q3k1akPcE (h2q3k1akPcBody pw) s = ⟨fun x => if x = 4 then
      (if 2^(L-1-i) < r+1 then r-2^(L-1-i) else r) else if x = 3 then
      (if 2^(L-1-i) < r+1 then c+1 else c) else if x = 6 then 2^(L-1-i) else if x = 5 then L-1-i
      else s.ρ x, s.μ, s.r⟩ := by
  by_cases hc : 2^(L-1-i) < r+1
  · simp [smRun, h2q3k1akPcBody, Sm.step, slEv, Cn.b, a0, a1, a2, a3, a4, h2q3k1akPcE, hc]
    funext x
    simp only [Function.update_apply]
    try (split_ifs <;> simp_all)
  · simp [smRun, h2q3k1akPcBody, Sm.step, slEv, Cn.b, a0, a1, a2, a3, a4, h2q3k1akPcE, hc]
    funext x
    simp only [Function.update_apply]
    try (split_ifs <;> simp_all)

/-- The state after `j` rounds. -/
def h2q3k1akPcS (pw m L : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) : SlSt :=
  smIter h2q3k1akPcE (h2q3k1akPcBody pw) 2
    (smRun h2q3k1akPcE [.set 3 (k 0), .set 4 (v 0)] (m3init [m, L] μ r0)) j

theorem h2q3k1akPc_iter (pw m L : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hm0 : m < 2^L) :
    ∀ j ≤ L, (h2q3k1akPcS pw m L μ r0 j).ρ 0 = m ∧ (h2q3k1akPcS pw m L μ r0 j).ρ 1 = L ∧
      (h2q3k1akPcS pw m L μ r0 j).ρ 2 = j ∧
      h2q3k1akPcInv m L j ((h2q3k1akPcS pw m L μ r0 j).ρ 3) ((h2q3k1akPcS pw m L μ r0 j).ρ 4) ∧
      (h2q3k1akPcS pw m L μ r0 j).μ = μ ∧ (h2q3k1akPcS pw m L μ r0 j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [h2q3k1akPcS, smIter, smRun, m3init, Sm.step, slEv, Function.update_apply, h2q3k1akPcInv, hm0]
  | succ j ih =>
    intro hj
    obtain ⟨a0, a1, a2, hI, hm, hr⟩ := ih (by omega)
    have hS : h2q3k1akPcS pw m L μ r0 (j+1) =
        { smRun h2q3k1akPcE (h2q3k1akPcBody pw) (h2q3k1akPcS pw m L μ r0 j) with
          ρ := Function.update (smRun h2q3k1akPcE (h2q3k1akPcBody pw) (h2q3k1akPcS pw m L μ r0 j)).ρ 2 (j+1) } := rfl
    rw [hS, h2q3k1akPc_body_run pw _ m L j _ _ a0 a1 a2 rfl rfl (by omega)]
    have := h2q3k1akPc_inv_step m L j _ _ (by omega) hI
    simp [Function.update_apply, hm, hr]
    exact ⟨a0, a1, by simpa [Nat.lt_succ_iff] using this⟩

theorem h2q3k1akPc_ok {B pw : ℕ} (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hP : P[pw]? = some h2q3k1akPowBody) (m L i c r : ℕ) (hLB : 2^L ≤ B) (h1B : 1 ≤ B) (h2B : 2 ≤ B)
    (s : SlSt) (a0 : s.ρ 0 = m) (a1 : s.ρ 1 = L)
    (a2 : s.ρ 2 = i) (a3 : s.ρ 3 = c) (a4 : s.ρ 4 = r) (hi : i < L) (hI : h2q3k1akPcInv m L i c r) :
    smOk h2q3k1akPcE lim P d B (h2q3k1akPcBody pw) s := by
  obtain ⟨-, hr, hci⟩ := hI
  have hp1 : 2^(L-i) ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp2 : 2^(L-1-i) ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : L < 2^L := Nat.lt_two_pow_self
  have hq0 : 0 < 2^(L-1-i) := by positivity
  have hcall : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P pw (d+1) [2, ((L-1-i : ℕ) : ℤ)] s.μ r0
      (20*(L-1-i)+40) (fun ret μ' r' => ret = 2^(L-1-i) ∧ μ' = s.μ ∧ s.r ⊆ r') := by
    intro r0 hr0
    have h := h2q3k1akPow_imeets (d := d+1) (P := P) h2q3k1akPcE hB hP 2 (L-1-i) s.μ r0
      (fun t ht => le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (hp2.trans hLB)) h1B
      (le_trans (by exact_mod_cast (by omega : L-1-i ≤ B)) hB)
    refine (h.mono le_rfl ?_)
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨by rw [h1]; push_cast; rfl, h2, hr0.trans h3⟩
  by_cases hc : 2^(L-1-i) ≤ r
  · simp [smOk, h2q3k1akPcBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, a0, a1, a2, a3, a4,
      h2q3k1akPcE, Function.update_apply, hc]
    exact ⟨⟨⟨h1B, by omega, by omega⟩, by omega, by omega⟩, ⟨h2B, hd, hcall⟩,
      ⟨⟨h1B, by omega⟩, h1B, by omega⟩, ⟨h1B, by omega⟩, by omega⟩
  · simp [smOk, h2q3k1akPcBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, a0, a1, a2, a3, a4,
      h2q3k1akPcE, Function.update_apply, hc]
    exact ⟨⟨⟨h1B, by omega, by omega⟩, by omega, by omega⟩, ⟨h2B, hd, hcall⟩, h1B, by omega⟩

theorem h2q3k1akPc_cost (pw : ℕ) (s : SlSt) (L i r : ℕ) (a1 : s.ρ 1 = L)
    (a2 : s.ρ 2 = i) (a4 : s.ρ 4 = r) (hi : i < L) :
    smCost h2q3k1akPcE (h2q3k1akPcBody pw) s ≤ 20*L+100 := by
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3k1akPcBody, Sm.step, slEv, a1, a2, a4,
    h2q3k1akPcE, Function.update_apply]
  omega

theorem h2q3k1akPc_imeets {B p pw : ℕ} (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hp : P[p]? = some (h2q3k1akPcProc pw)) (hP : P[pw]? = some h2q3k1akPowBody)
    (m L : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hm : m < 2^L) (hLB : 2^L ≤ B) (h2B : 2 ≤ B)
    (hn : (L : ℤ) ≤ lim.word) :
    IMeets lim P p d [(m : ℤ), (L : ℤ)] μ r0 (60*(L+1)^2)
      fun ret μ' r' => ret = ((h2q3k1abPc m : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3k1akPc_iter pw m L μ r0 hm
  have h1B : 1 ≤ B := by omega
  have hL : L < 2^L := Nat.lt_two_pow_self
  refine (m3proc3_imeets (d := d) h2q3k1akPcE hB [.set 3 (k 0), .set 4 (v 0)] [.set 0 (v 3)]
    (h2q3k1akPcBody pw) 2 (v 1) L [m, L] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono ?_ ?_
  · simp only [smOk, Sm.ok, slRok, and_true]; omega
  · simp [h2q3k1akPcBody, Sm.dest]
  · intro j hj
    obtain ⟨a0, a1, a2, hI, hm', hr⟩ := hit j hj
    simp only [h2q3k1akPcS] at a0 a1 a2 hI hm' hr
    generalize smIter h2q3k1akPcE (h2q3k1akPcBody pw) 2
      (smRun h2q3k1akPcE [.set 3 (k 0), .set 4 (v 0)] (m3init [m, L] μ r0)) j = s at *
    simp [slRok, slEv, a1]
  · intro j hj
    obtain ⟨a0, a1, a2, hI, hm', hr⟩ := hit j hj.le
    simp only [h2q3k1akPcS] at a0 a1 a2 hI hm' hr
    generalize smIter h2q3k1akPcE (h2q3k1akPcBody pw) 2
      (smRun h2q3k1akPcE [.set 3 (k 0), .set 4 (v 0)] (m3init [m, L] μ r0)) j = s at *
    exact h2q3k1akPc_ok hB hd hP m L j _ _ hLB h1B h2B s a0 a1 a2 rfl rfl hj hI
  · simp only [smOk, Sm.ok, slRok, and_true, trivial]
  · have hc : ∀ j ∈ Finset.range L, (1 + smCost h2q3k1akPcE (h2q3k1akPcBody pw)
        (smIter h2q3k1akPcE (h2q3k1akPcBody pw) 2
          (smRun h2q3k1akPcE [.set 3 (k 0), .set 4 (v 0)] (m3init [m, L] μ r0)) j) + 7) ≤ 20*L+108 := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      obtain ⟨a0, a1, a2, hI, hm', hr⟩ := hit j hj'.le
      simp only [h2q3k1akPcS] at a0 a1 a2 hI hm' hr
      have := h2q3k1akPc_cost pw (smIter h2q3k1akPcE (h2q3k1akPcBody pw) 2
          (smRun h2q3k1akPcE [.set 3 (k 0), .set 4 (v 0)] (m3init [m, L] μ r0)) j) L j _ a1 a2 rfl hj'
      omega
    have hs := Finset.sum_le_card_nsmul _ _ _ hc
    simp only [Finset.card_range, smul_eq_mul] at hs
    simp only [m3cost, smCost, Sm.cost, Expr.cost, Cn.cost]
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨a0, a1, a2, hI, hm', hr⟩ := hit L le_rfl
    simp only [h2q3k1akPcS] at a0 a1 a2 hI hm' hr
    unfold m3fin at h1 h2 h3
    generalize smIter h2q3k1akPcE (h2q3k1akPcBody pw) 2
      (smRun h2q3k1akPcE [.set 3 (k 0), .set 4 (v 0)] (m3init [m, L] μ r0)) L = s at *
    obtain ⟨hc, hr0, -⟩ := hI
    have : s.ρ 4 = 0 := by simp at hr0; omega
    simp [smRun, Sm.step, slEv] at h1 h2 h3
    refine ⟨by rw [h1]; simp; rw [this] at hc; simpa [h2q3k1abPc_zero] using hc, h2.trans hm', ?_⟩
    rw [← hr]; exact h3

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyGsum` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the good-table sum `gsum(gt, L, M, dummy)`

Frame `[gt, L, M, dummy, j, g, N, c, a, x]`. `N = 2^L` (a `pow` call); for each mask `j < N`
the popcount `c` (a `pcm` call); the table cell `gt+j` is read only if `c = M` (otherwise the
read goes to the cell `dummy`, which holds a nonnegative value); `g += cell` only if `c = M`.
Returns `g = #{j < N : pc j = M ∧ cell j = 1}` (the table is `0/1` at weight-`M` masks).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The oracles of `gsum`: `pcm` at `pcA`, the power otherwise. -/
def h2q3k1akGE (pcA : ℕ) : SmEnv where
  O p vals _ := if p = pcA then h2q3k1abPc (vals.getD 0 0) else vals.getD 0 0 ^ vals.getD 1 0
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc p vals := if p = pcA then 60*(vals.getD 1 0+1)^2 else 20*vals.getD 1 0+40

def h2q3k1akGPre (pwA : ℕ) : List Sm := [.call pwA [k 2, v 1] 6, .set 5 (k 0)]

def h2q3k1akGBody (pcA : ℕ) : List Sm :=
  [.call pcA [v 4, v 1] 7, .set 8 (v 3), .cset (.eq (v 7) (v 2)) 8 (v 0 +' v 4), .ld 9 (v 8),
   .cset (.eq (v 7) (v 2)) 5 (v 5 +' v 9)]

def h2q3k1akGProc (pwA pcA : ℕ) : Stmt :=
  smStmt (h2q3k1akGPre pwA) ;; (Stmt.for 4 (v 6) (smStmt (h2q3k1akGBody pcA)) ;; smStmt [.set 0 (v 5)])

/-- The facts about the table the scan needs. -/
structure H2q3k1akGHyp (M L gt dummy : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (space : ℕ) : Prop where
  h01 : ∀ m < 2^L, h2q3k1abPc m = M → μ (gt+m) = 0 ∨ μ (gt+m) = 1
  hlive : ∀ m < 2^L, h2q3k1abPc m = M → ((gt+m : ℕ) : ℤ) ∈ r0
  hsp : gt+2^L ≤ space
  hdl : (dummy : ℤ) ∈ r0
  hdn : 0 ≤ μ dummy
  hds : dummy < space

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1akG_body_run (pcA : ℕ) (s : SlSt) (gt L M dummy j g : ℕ)
    (a0 : s.ρ 0 = gt) (a1 : s.ρ 1 = L) (a2 : s.ρ 2 = M) (a3 : s.ρ 3 = dummy) (a4 : s.ρ 4 = j)
    (a5 : s.ρ 5 = g) :
    smRun (h2q3k1akGE pcA) (h2q3k1akGBody pcA) s = ⟨fun x => if x = 5 then
      (if h2q3k1abPc j = M then g+(s.μ (gt+j)).toNat else g) else if x = 9 then
      (s.μ (if h2q3k1abPc j = M then gt+j else dummy)).toNat else if x = 8 then
      (if h2q3k1abPc j = M then gt+j else dummy) else if x = 7 then h2q3k1abPc j else s.ρ x,
      s.μ, s.r⟩ := by
  by_cases hc : h2q3k1abPc j = M
  · simp [smRun, h2q3k1akGBody, Sm.step, slEv, Cn.b, a0, a1, a2, a3, a4, a5, h2q3k1akGE, hc]
    funext x
    simp only [Function.update_apply]
    try (split_ifs <;> simp_all)
  · simp [smRun, h2q3k1akGBody, Sm.step, slEv, Cn.b, a0, a1, a2, a3, a4, a5, h2q3k1akGE, hc]
    funext x
    simp only [Function.update_apply]
    try (split_ifs <;> simp_all)

theorem h2q3k1akG_sg_succ (M gt j : ℕ) (μ : ℕ → ℤ)
    (h : h2q3k1abPc j = M → μ (gt+j) = 0 ∨ μ (gt+j) = 1) :
    (h2q3k1abSg M μ gt (j+1)).length =
      (h2q3k1abSg M μ gt j).length + (if h2q3k1abPc j = M then (μ (gt+j)).toNat else 0) := by
  classical
  unfold h2q3k1abSg
  rw [List.range_succ, List.filter_append, List.length_append]
  congr 1
  by_cases hc : h2q3k1abPc j = M
  · rcases h hc with h0 | h1
    · simp [h2q3k1abGd, hc, h0]
    · simp [h2q3k1abGd, hc, h1]
  · simp [h2q3k1abGd, hc]

/-- The state after `j` rounds. -/
def h2q3k1akGS (pwA pcA gt L M dummy : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) : SlSt :=
  smIter (h2q3k1akGE pcA) (h2q3k1akGBody pcA) 4
    (smRun (h2q3k1akGE pcA) (h2q3k1akGPre pwA) (m3init [gt, L, M, dummy] μ r0)) j

theorem h2q3k1akG_iter (pwA pcA gt L M dummy : ℕ) (hne : pwA ≠ pcA) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (H : ∀ m < 2^L, h2q3k1abPc m = M → μ (gt+m) = 0 ∨ μ (gt+m) = 1) :
    ∀ j ≤ 2^L, (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).ρ 0 = gt ∧
      (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).ρ 1 = L ∧
      (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).ρ 2 = M ∧
      (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).ρ 3 = dummy ∧
      (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).ρ 4 = j ∧
      (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).ρ 5 = (h2q3k1abSg M μ gt j).length ∧
      (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).ρ 6 = 2^L ∧
      (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).μ = μ ∧
      (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [h2q3k1akGS, smIter, smRun, m3init, Sm.step, slEv, Function.update_apply, h2q3k1akGPre,
      h2q3k1akGE, hne, h2q3k1abSg]
  | succ j ih =>
    intro hj
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, hm, hr⟩ := ih (by omega)
    have hS : h2q3k1akGS pwA pcA gt L M dummy μ r0 (j+1) =
        { smRun (h2q3k1akGE pcA) (h2q3k1akGBody pcA) (h2q3k1akGS pwA pcA gt L M dummy μ r0 j) with
          ρ := Function.update (smRun (h2q3k1akGE pcA) (h2q3k1akGBody pcA)
            (h2q3k1akGS pwA pcA gt L M dummy μ r0 j)).ρ 4 (j+1) } := rfl
    rw [hS, h2q3k1akG_body_run pcA _ gt L M dummy j _ a0 a1 a2 a3 a4 a5]
    have hsg := h2q3k1akG_sg_succ M gt j μ (H j (by omega))
    simp [Function.update_apply, hm, hr, a0, a1, a2, a3, a6, hsg]
    split_ifs <;> rfl

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyGsumRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: `gsum`, the side conditions and the contract
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1akG_ok {B pwA pcA : ℕ} (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hPc : P[pcA]? = some (h2q3k1akPcProc pwA)) (hPw : P[pwA]? = some h2q3k1akPowBody)
    (gt L M dummy j g : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hj : j < 2^L) (hLB : 2^L ≤ B) (hgt : gt+2^L ≤ B) (h2B : 2 ≤ B) (hLw : (L : ℤ) ≤ lim.word)
    (hH : H2q3k1akGHyp M L gt dummy μ r0 lim.space) (hg : g ≤ j)
    (s : SlSt) (a0 : s.ρ 0 = gt) (a1 : s.ρ 1 = L) (a2 : s.ρ 2 = M) (a3 : s.ρ 3 = dummy)
    (a4 : s.ρ 4 = j) (a5 : s.ρ 5 = g) (hm : s.μ = μ) (hr : s.r = r0) :
    smOk (h2q3k1akGE pcA) lim P d B (h2q3k1akGBody pcA) s := by
  have hcall : ∀ r1 : Set ℤ, s.r ⊆ r1 → IMeets lim P pcA (d+1) [(j : ℤ), (L : ℤ)] s.μ r1
      (60*(L+1)^2) (fun ret μ' r' => ret = ((h2q3k1abPc j : ℕ) : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') := by
    intro r1 hr1
    have h := h2q3k1akPc_imeets (d := d+1) (P := P) hB hd hPc hPw j L s.μ r1 hj hLB h2B hLw
    refine (h.mono le_rfl ?_)
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩
  have hL : L < 2^L := Nat.lt_two_pow_self
  have hspace := hH.hsp
  have hdn := hH.hdn
  have hdl := hH.hdl
  have hds := hH.hds
  by_cases hc : h2q3k1abPc j = M
  · have hn1 := hH.h01 j hj hc
    have hl := hH.hlive j hj hc
    simp [smOk, h2q3k1akGBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, a0, a1, a2, a3, a4, a5,
      h2q3k1akGE, Function.update_apply, hc, hm, hr]
    rw [hc] at hcall
    rw [hm, hr] at hcall
    refine ⟨⟨by omega, fun r1 hr1 => ?_⟩, by omega, ⟨by omega, by push_cast at hl; exact hl, ?_⟩, ?_⟩
    · have := hcall r1 hr1
      exact this
    · rcases hn1 with h | h <;> rw [h] <;> norm_num
    · rcases hn1 with h | h <;> rw [h] <;> simp <;> omega
  · simp [smOk, h2q3k1akGBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, a0, a1, a2, a3, a4, a5,
      h2q3k1akGE, Function.update_apply, hc, hm, hr]
    rw [hm, hr] at hcall
    exact ⟨⟨by omega, fun r1 hr1 => hcall r1 hr1⟩, hds, hdl, hdn⟩

theorem h2q3k1akG_cost (pcA : ℕ) (s : SlSt) (L j : ℕ) (a1 : s.ρ 1 = L) (a4 : s.ρ 4 = j) :
    smCost (h2q3k1akGE pcA) (h2q3k1akGBody pcA) s ≤ 60*(L+1)^2+60 := by
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3k1akGBody, Sm.step, slEv, a1, a4, h2q3k1akGE,
    Function.update_apply]
  omega

theorem h2q3k1akG_imeets {B p pwA pcA : ℕ} (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hne : pwA ≠ pcA) (hp : P[p]? = some (h2q3k1akGProc pwA pcA))
    (hPc : P[pcA]? = some (h2q3k1akPcProc pwA)) (hPw : P[pwA]? = some h2q3k1akPowBody)
    (gt L M dummy : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hLB : 2^L ≤ B) (hgt : gt+2^L ≤ B) (h2B : 2 ≤ B)
    (hLw : (L : ℤ) ≤ lim.word) (hH : H2q3k1akGHyp M L gt dummy μ r0 lim.space) :
    IMeets lim P p d [(gt : ℤ), (L : ℤ), (M : ℤ), (dummy : ℤ)] μ r0
      (2^L*(60*(L+1)^2+70)+20*L+100)
      fun ret μ' r' => ret = ((h2q3k1abSg M μ gt (2^L)).length : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3k1akG_iter pwA pcA gt L M dummy hne μ r0 hH.h01
  have h1B : 1 ≤ B := by omega
  have hL : L < 2^L := Nat.lt_two_pow_self
  have hpow : ∀ r1 : Set ℤ, r0 ⊆ r1 → IMeets lim P pwA (d+1) [2, (L : ℤ)] μ r1 (20*L+40)
      (fun ret μ' r' => ret = ((2^L : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r') := by
    intro r1 hr1
    have h := h2q3k1akPow_imeets (d := d+1) (P := P) (h2q3k1akGE pcA) hB hPw 2 L μ r1
      (fun t ht => le_trans (Nat.pow_le_pow_right (by norm_num) ht) hLB) h1B hLw
    refine h.mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨by rw [h1], h2, hr1.trans h3⟩
  refine (m3proc3_imeets (d := d) (h2q3k1akGE pcA) hB (h2q3k1akGPre pwA) [.set 0 (v 5)]
    (h2q3k1akGBody pcA) 4 (v 6) (2^L) [gt, L, M, dummy] μ r0 hp ?_ ?_ ?_ ?_ ?_ (le_trans (by exact_mod_cast hLB) hB)).mono ?_ ?_
  · simp [smOk, h2q3k1akGPre, Sm.ok, Sm.step, slRok, slEv, m3init, h2q3k1akGE, hne]
    refine ⟨h2B, by omega, fun r1 hr1 => (hpow r1 hr1).mono le_rfl (fun ret μ' r' h => ⟨?_, h.2⟩)⟩
    rw [h.1]; push_cast; rfl
  · simp [h2q3k1akGBody, Sm.dest]
  · intro j hj
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, hm, hr⟩ := hit j hj
    simp only [slRok, slEv, true_and]
    exact a6
  · intro j hj
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, hm, hr⟩ := hit j hj.le
    have hg : (h2q3k1abSg M μ gt j).length ≤ j := by
      unfold h2q3k1abSg
      exact (List.length_filter_le _ _).trans (by simp)
    exact h2q3k1akG_ok hB hd hPc hPw gt L M dummy j _ μ r0 hj hLB hgt h2B hLw hH hg _ a0 a1 a2 a3 a4
      a5 hm hr
  · simp [smOk, Sm.ok, slRok]
  · have hc : ∀ j ∈ Finset.range (2^L), (1 + smCost (h2q3k1akGE pcA) (h2q3k1akGBody pcA)
        (smIter (h2q3k1akGE pcA) (h2q3k1akGBody pcA) 4
          (smRun (h2q3k1akGE pcA) (h2q3k1akGPre pwA) (m3init [gt, L, M, dummy] μ r0)) j) + 7) ≤
        60*(L+1)^2+68 := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, hm, hr⟩ := hit j hj'.le
      have := h2q3k1akG_cost pcA (smIter (h2q3k1akGE pcA) (h2q3k1akGBody pcA) 4
          (smRun (h2q3k1akGE pcA) (h2q3k1akGPre pwA) (m3init [gt, L, M, dummy] μ r0)) j) L j a1 a4
      omega
    have hs := Finset.sum_le_card_nsmul _ _ _ hc
    simp only [Finset.card_range, smul_eq_mul] at hs
    have hpre : smCost (h2q3k1akGE pcA) (h2q3k1akGPre pwA) (m3init [gt, L, M, dummy] μ r0) ≤ 20*L+60 := by
      simp [smCost, Sm.cost, Expr.cost, h2q3k1akGPre, Sm.step, slEv, m3init, h2q3k1akGE, hne]
      omega
    have hpo : ∀ s, smCost (h2q3k1akGE pcA) [.set 0 (v 5)] s ≤ 5 := by
      intro s; simp [smCost, Sm.cost, Expr.cost]
    have := hpo (smIter (h2q3k1akGE pcA) (h2q3k1akGBody pcA) 4
          (smRun (h2q3k1akGE pcA) (h2q3k1akGPre pwA) (m3init [gt, L, M, dummy] μ r0)) (2^L))
    unfold m3cost
    simp only [Expr.cost]
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, hm, hr⟩ := hit (2^L) le_rfl
    unfold m3fin at h1 h2 h3
    simp only [h2q3k1akGS] at a5 hm hr
    generalize smIter (h2q3k1akGE pcA) (h2q3k1akGBody pcA) 4
      (smRun (h2q3k1akGE pcA) (h2q3k1akGPre pwA) (m3init [gt, L, M, dummy] μ r0)) (2^L) = s at *
    simp [smRun, Sm.step, slEv, a5] at h1 h2 h3
    exact ⟨h1, h2.trans hm, by rw [← hr]; exact h3⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aTopKeyDoneC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: plain-ℕ arithmetic for the numeric hypotheses
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

theorem h2q3k1ak_idx_le {n sd res t rq rr tq tr f idx : ℕ} (hn : 1 ≤ n) (hsd : 1 ≤ sd)
    (hres : res < sd*sd) (ht : t < n*n) (hrq : rq = res/sd) (hrr : rr = res-rq*sd)
    (htq : tq = t/n) (htr : tr = t-tq*n)
    (hidx : idx = if f = 1 then rq+sd*tq else rr+sd*tr) : idx+1 ≤ sd*n := by
  subst hrq htq
  have h1 : res/sd < sd := Nat.div_lt_of_lt_mul hres
  have h2 : t/n < n := Nat.div_lt_of_lt_mul ht
  have h3 : rr < sd := by
    have := Nat.mod_lt res (show 0 < sd by omega)
    have h4 := Nat.mod_add_div res sd
    have h5 : sd*(res/sd) = res/sd*sd := Nat.mul_comm _ _
    omega
  have h6 : tr < n := by
    have := Nat.mod_lt t (show 0 < n by omega)
    have h4 := Nat.mod_add_div t n
    have h5 : n*(t/n) = t/n*n := Nat.mul_comm _ _
    omega
  have h7 : sd*(t/n+1) ≤ sd*n := Nat.mul_le_mul_left _ h2
  have h8 : sd*(tr+1) ≤ sd*n := Nat.mul_le_mul_left _ h6
  rw [hidx]
  split_ifs
  · rw [Nat.mul_add] at h7; omega
  · rw [Nat.mul_add] at h8; omega

theorem h2q3k1ak_pow_clog_lt (m : ℕ) (hm : 1 ≤ m) : 4^(Nat.clog 4 m) < 4*m := by
  rcases Nat.lt_or_ge 1 m with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 4) (by norm_num) h
    have h2 := Nat.clog_pos (b := 4) (by norm_num) h
    have : 4^(Nat.clog 4 m) = 4*4^((Nat.clog 4 m).pred) := by
      rw [← pow_succ']; congr 1; have := Nat.succ_pred_eq_of_pos h2; omega
    omega
  · have : m = 1 := by omega
    subst this; simp

theorem h2q3k1ak_clog_lg {n lg m : ℕ} (hn : n < 2^(lg+1)) (hm : m ≤ n*n) :
    Nat.clog 4 m ≤ lg+1 := by
  apply Nat.clog_le_of_le_pow
  have h1 : n*n ≤ 2^(lg+1)*2^(lg+1) := Nat.mul_le_mul hn.le hn.le
  have h2 : 2^(lg+1)*2^(lg+1) = 4^(lg+1) := by rw [← mul_pow]; norm_num
  omega

theorem h2q3k1ak_clog_lg' {n lg m : ℕ} (hn : n < 2^(lg+1)) (hm : m ≤ n) :
    Nat.clog 4 m ≤ lg+1 := by
  apply Nat.clog_le_of_le_pow
  have h1 : 2^(lg+1) ≤ 4^(lg+1) := Nat.pow_le_pow_left (by norm_num) _
  omega

theorem h2q3k1ak_cost {lg S L cnt c aa cb : ℕ} (hcb : cb ≤ lg+1) (haa : aa ≤ lg+1)
    (hc : c ≤ 2*(lg+1)+S) (hL : 2^L ≤ cnt) (hLS : L ≤ S) :
    100+(500+300*c+100*aa)+(2^L*(60*(L+1)^2+70)+100*L+400)+(200+100*cb) ≤
      2000*((cnt+1)*(S+1)^4+(lg+1)) := by
  have hY : (S+1)^2 ≤ (S+1)^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hY1 : S+1 ≤ (S+1)^2 := Nat.le_self_pow (by norm_num) _
  have hL2 : (L+1)^2 ≤ (S+1)^2 := Nat.pow_le_pow_left (by omega) _
  have h1 : 2^L*(60*(L+1)^2+70) ≤ cnt*(130*(S+1)^4) := by
    apply Nat.mul_le_mul hL; omega
  have h2 : cnt*(130*(S+1)^4) ≤ 130*((cnt+1)*(S+1)^4) := by nlinarith [Nat.zero_le ((S+1)^4)]
  have h3 : (S+1)^4 ≤ (cnt+1)*(S+1)^4 := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem h2q3k1ak_w_le {S L g k p4 w : ℕ} (hS : S = 2*L) (hg : g ≤ 2^L) (hk : k ≤ L)
    (hp4 : p4 = 4^k) (hw : w = g*p4) : w ≤ 2^(2*S) := by
  have h1 : 4^k ≤ 4^L := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : w ≤ 2^L*4^L := by rw [hw, hp4]; exact Nat.mul_le_mul hg h1
  have h3 : 2^L*4^L = 2^(3*L) := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
  have h4 : 2^(3*L) ≤ 2^(2*S) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem h2q3k1ak_dw {n S w X W : ℕ} (hn : 1 ≤ n) (hw : w ≤ 2^(2*S)) (hX : X < 4*(n*n))
    (hW : 2^(2*S)*(n+1)^5 ≤ W) : 2*(w*X) ≤ W := by
  have h8 : 8 ≤ (n+1)^3 := by
    calc 8 = 2^3 := by norm_num
      _ ≤ (n+1)^3 := Nat.pow_le_pow_left (by omega) 3
  have h1 : 2*(w*X) ≤ 2*(2^(2*S)*(4*(n*n))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul hw hX.le)
  have h2 : 8*(n*n) ≤ (n+1)^5 := by
    calc 8*(n*n) ≤ (n+1)^3*(n+1)^2 :=
          Nat.mul_le_mul h8 (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))
      _ = (n+1)^5 := by ring
  have h3 : 2*(2^(2*S)*(4*(n*n))) = 2^(2*S)*(8*(n*n)) := by ring
  have h4 : 2^(2*S)*(8*(n*n)) ≤ 2^(2*S)*(n+1)^5 := Nat.mul_le_mul_left _ h2
  omega

theorem h2q3k1ak_dw2 {n S m z X W : ℕ} (hn : 1 ≤ n) (hm : m ≤ n*n) (hX : X < 4*(z+1))
    (hz : z+1 ≤ n^3*(S+1)) (hS : S+1 ≤ 2^S) (hW : 2^(1*S)*(n+1)^8 ≤ W) : 2*(m*X) ≤ W := by
  have h8 : 8 ≤ (n+1)^3 := by
    calc 8 = 2^3 := by norm_num
      _ ≤ (n+1)^3 := Nat.pow_le_pow_left (by omega) 3
  have hX' : X ≤ 4*(n^3*(S+1)) := by omega
  have h1 : 2*(m*X) ≤ 2*((n*n)*(4*(n^3*(S+1)))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hX')
  have h2 : n^3*(S+1) ≤ n^3*2^S := Nat.mul_le_mul_left _ hS
  have h3 : 2*((n*n)*(4*(n^3*(S+1)))) ≤ 2*((n*n)*(4*(n^3*2^S))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2))
  have h4 : 2*((n*n)*(4*(n^3*2^S))) = 8*n^5*2^S := by ring
  have h5 : n^5 ≤ (n+1)^5 := Nat.pow_le_pow_left (by omega) _
  have h6 : 8*n^5*2^S ≤ (n+1)^3*(n+1)^5*2^S :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul h8 h5)
  have h7 : (n+1)^3*(n+1)^5*2^S = 2^(1*S)*(n+1)^8 := by ring
  omega

theorem h2q3k1ak_n8 {n : ℕ} (hn : 1 ≤ n) : 8*(n+1) ≤ (n+1)^4 ∧ 4*(n*n) ≤ (n+1)^4 := by
  have h8 : 8 ≤ (n+1)^3 := by
    calc 8 = 2^3 := by norm_num
      _ ≤ (n+1)^3 := Nat.pow_le_pow_left (by omega) 3
  have e : (n+1)^4 = (n+1)^3*(n+1) := by ring
  refine ⟨by rw [e]; nlinarith, ?_⟩
  have h2 : 4 ≤ (n+1)^2 := by
    calc 4 = 2^2 := by norm_num
      _ ≤ (n+1)^2 := Nat.pow_le_pow_left (by omega) 2
  have e2 : (n+1)^4 = (n+1)^2*(n+1)^2 := by ring
  rw [e2]
  have : n*n ≤ (n+1)^2 := by nlinarith
  nlinarith

theorem h2q3k1ak_U (S : ℕ) : 64 ≤ (S+8)*(S+8) ∧ 4*S+16 ≤ (S+8)*(S+8) ∧
    S*S ≤ (S+8)*(S+8) ∧ S+8 ≤ (S+8)*(S+8) := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem h2q3k1ak_spc (oc S cnt space : ℕ)
    (h : oc+(64*(cnt+1)*(S+8)^2+4096*(S+8)^2) ≤ space) :
    oc+16*((S+8)*(S+8))+S*S+cnt+cnt+16 ≤ space := by
  have hU : (S+8)*(S+8) = (S+8)^2 := by ring
  have hU64 : 64 ≤ (S+8)*(S+8) := by nlinarith
  have hSS : S*S ≤ (S+8)*(S+8) := Nat.mul_le_mul (by omega) (by omega)
  rw [← hU] at h
  generalize (S+8)*(S+8) = U at *
  nlinarith [Nat.zero_le (cnt*U)]

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopXorArith` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_xor`, the arithmetic (small contexts)
-/

namespace APSPResearch
namespace Frontier

set_option autoImplicit false

theorem h2xa_space {M pw out sp : ℕ} (hsp : out+(2^M+3*M) ≤ sp) (hpsp : pw+(M+1) ≤ sp) :
    pw+M ≤ sp ∧ out+2^M+M ≤ sp ∧ out+2^M+M+M ≤ sp ∧ out+2^M+M+M+M ≤ sp := by
  have := Nat.two_pow_pos M
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem h2xa_dis {M pw out : ℕ} (hdis : pw+(M+1) ≤ out ∨ out+(2^M+3*M) ≤ pw) :
    (out+2^M+M ≤ pw ∨ pw+M ≤ out+2^M) ∧ (out+2^M+M+M ≤ pw ∨ pw+M ≤ out+2^M+M) ∧
    (out+2^M+M+M+M ≤ pw ∨ pw+M ≤ out+2^M+M+M) := by
  have := Nat.two_pow_pos M
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem h2xa_gaps {M out : ℕ} : out+2^M+M ≤ out+2^M+M ∧ out+2^M+M+M ≤ out+2^M+M+M := ⟨le_rfl, le_rfl⟩

theorem h2xa_store {M pw out j : ℕ} (hj : j < 2^M) (hdis : pw+(M+1) ≤ out ∨ out+(2^M+3*M) ≤ pw) :
    (out+j < pw ∨ pw+M ≤ out+j) ∧ (out+j < out+2^M+M ∨ out+2^M+M+M ≤ out+j) ∧
    (out+j < out+2^M+M+M ∨ out+2^M+M+M+M ≤ out+j) ∧ out+j < out+2^M ∧ out+j < out+(2^M+3*M) := by
  have := Nat.two_pow_pos M
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem h2xa_idx {M out j sp : ℕ} (hj : j < 2^M) (hsp : out+(2^M+3*M) ≤ sp) : out+j < sp := by
  omega

theorem h2xa_fr1 {M out z : ℕ} (h : z < out ∨ out+(2^M+3*M) ≤ z) : z < out+2^M ∨ out+2^M+M ≤ z := by
  have := Nat.two_pow_pos M
  omega

theorem h2xa_fr2 {M out z : ℕ} (h : z < out ∨ out+(2^M+3*M) ≤ z) :
    z < out+2^M+M ∨ out+2^M+M+M ≤ z := by
  have := Nat.two_pow_pos M
  omega

theorem h2xa_fr3 {M out z : ℕ} (h : z < out ∨ out+(2^M+3*M) ≤ z) :
    z < out+2^M+M+M ∨ out+2^M+M+M+M ≤ z := by
  have := Nat.two_pow_pos M
  omega

theorem h2xa_cost {M N : ℕ} (hN : 1 ≤ N) :
    70*M+80 + ((80*M+60+8)*N+6) ≤ 400*(M*N+N) := by
  nlinarith [Nat.mul_le_mul_left M hN]

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopXorRound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_xor`, the loop invariant and one round
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The invariant after `j` rounds. -/
def H2XI (M s pw out : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  H2XL σ M s pw out ∧
  GRd σ.mem r pw M (fun t => ((2^t : ℕ) : ℤ)) ∧
  GRd σ.mem r (out+2^M+M) M (fun t => ((l2gBit s t : ℕ) : ℤ)) ∧
  GRd σ.mem r (out+2^M+M+M) M (fun t => ((l2gBit 0 t : ℕ) : ℤ)) ∧
  (∀ z, (z < out ∨ out+(2^M+3*M) ≤ z) → σ.mem z = mem z) ∧ live ⊆ r ∧
  ∀ t < j, σ.mem (out+t) = ((t ^^^ s : ℕ) : ℤ) ∧ ((out+t : ℕ) : ℤ) ∈ r

theorem GRd.store {μ μ' : ℕ → ℤ} {r : Set ℤ} {p n q : ℕ} {f : ℕ → ℤ} (h : GRd μ r p n f)
    (hq : q < p ∨ p+n ≤ q) (ho : ∀ y, y ≠ q → μ' y = μ y) : GRd μ' (insert (q : ℤ) r) p n f :=
  fun t ht => ⟨by rw [ho _ (by omega)]; exact (h t ht).1, Set.mem_insert_of_mem _ (h t ht).2⟩

/-- After the bits call: the invariant minus the `A` array. -/
theorem h2xi_mid {M s pw out j : ℕ} {mem μ' : ℕ → ℤ} {live r r' : Set ℤ} {σ : State}
    (hI : H2XI M s pw out mem live j σ r)
    (hW : GWr σ.mem μ' r r' (out+2^M) M (fun t => ((l2gBit j t : ℕ) : ℤ)))
    (hd : (out+2^M+M ≤ pw ∨ pw+M ≤ out+2^M)) (hj : j < 2^M) (hz : 0 < 2^M) :
    GRd μ' r' pw M (fun t => ((2^t : ℕ) : ℤ)) ∧
    GRd μ' r' (out+2^M+M) M (fun t => ((l2gBit s t : ℕ) : ℤ)) ∧
    GRd μ' r' (out+2^M+M+M) M (fun t => ((l2gBit 0 t : ℕ) : ℤ)) ∧
    (∀ z, (z < out ∨ out+(2^M+3*M) ≤ z) → μ' z = mem z) ∧ live ⊆ r' ∧
    ∀ t < j, μ' (out+t) = ((t ^^^ s : ℕ) : ℤ) ∧ ((out+t : ℕ) : ℤ) ∈ r' := by
  obtain ⟨-, rpw, rBs, rZ, hfr, hsub, hout⟩ := hI
  refine ⟨GRd.of_wr rpw hW hd.symm, GRd.of_wr rBs hW (Or.inr (by omega)), GRd.of_wr rZ hW (Or.inr (by omega)),
    fun z hz' => ?_, hsub.trans hW.2.2.1, fun t ht => ?_⟩
  · rw [hW.2.1 z (by omega), hfr z hz']
  · rw [hW.2.1 (out+t) (Or.inl (by omega))]
    exact ⟨(hout t ht).1, hW.2.2.1 (hout t ht).2⟩

/-- After the store. -/
theorem h2xi_fin {M s pw out j : ℕ} {mem μ μ' : ℕ → ℤ} {live r : Set ℤ} {σ : State}
    (hL : H2XL σ M s pw out)
    (h : GRd μ r pw M (fun t => ((2^t : ℕ) : ℤ)) ∧
      GRd μ r (out+2^M+M) M (fun t => ((l2gBit s t : ℕ) : ℤ)) ∧
      GRd μ r (out+2^M+M+M) M (fun t => ((l2gBit 0 t : ℕ) : ℤ)) ∧
      (∀ z, (z < out ∨ out+(2^M+3*M) ≤ z) → μ z = mem z) ∧ live ⊆ r ∧
      ∀ t < j, μ (out+t) = ((t ^^^ s : ℕ) : ℤ) ∧ ((out+t : ℕ) : ℤ) ∈ r)
    (hμ : σ.mem = μ') (hμ1 : μ' (out+j) = ((j ^^^ s : ℕ) : ℤ)) (ho : ∀ y, y ≠ out+j → μ' y = μ y)
    (hst : (out+j < pw ∨ pw+M ≤ out+j) ∧ (out+j < out+2^M+M ∨ out+2^M+M+M ≤ out+j) ∧
      (out+j < out+2^M+M+M ∨ out+2^M+M+M+M ≤ out+j) ∧ out+j < out+(2^M+3*M)) :
    H2XI M s pw out mem live (j+1) ⟨σ.loc, μ'⟩ (insert ((out+j : ℕ) : ℤ) r) := by
  obtain ⟨rpw, rBs, rZ, hfr, hsub, hout⟩ := h
  refine ⟨hL, rpw.store hst.1 ho, rBs.store hst.2.1 ho, rZ.store hst.2.2.1 ho, fun y hy => ?_,
    hsub.trans (Set.subset_insert _ _), fun t ht => ?_⟩
  · show μ' y = mem y
    rw [ho y (by omega), hfr y hy]
  · show μ' (out+t) = _ ∧ _
    by_cases htj : t = j
    · subst htj; exact ⟨hμ1, Set.mem_insert _ _⟩
    · rw [ho _ (by omega)]
      exact ⟨(hout t (by omega)).1, Set.mem_insert_of_mem _ (hout t (by omega)).2⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopXorStep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_xor`, one loop round as an `IEnds`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2xi_step {lim : Limits} {P : Program} {d b M s pw out : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (hb1 : P[b+1]? = some l2gBitsBody) (hb2 : P[b+2]? = some l2gXorBody) (hd : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hwM : ((2^M : ℕ) : ℤ) ≤ lim.word) (h8 : (8 : ℤ) ≤ lim.word)
    (hs : s < 2^M) (hdis : pw+(M+1) ≤ out ∨ out+(2^M+3*M) ≤ pw) (hsp : out+(2^M+3*M) ≤ lim.space)
    (hpsp : pw+(M+1) ≤ lim.space) {j : ℕ} (hj : j < 2^M) {σ : State} {r : Set ℤ}
    (h7 : σ.loc 7 = j) (hI : H2XI M s pw out mem live j σ r) :
    IEnds lim P d (h2xBody (b+1) (b+2)) σ r (80*M+60) (fun σ' r' => σ'.loc 7 = j ∧
      H2XI M s pw out mem live (j+1) { σ' with loc := Function.update σ'.loc 7 ((j : ℤ)+1) } r') := by
  have hsa := h2xa_space hsp hpsp
  have hda := h2xa_dis hdis
  have hst := h2xa_store hj hdis
  have hz : 0 < 2^M := Nat.two_pow_pos M
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have h0 : ((0 : ℕ) : ℤ) ≤ lim.word := le_trans (by norm_num) h8
  have h4 : (4 : ℤ) ≤ lim.word := le_trans (by norm_num) h8
  have hI0 := hI
  obtain ⟨L, rpw, rBs, rZ, -⟩ := hI
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x8⟩ := L
  unfold h2xBody
  refine IEnds.callG (x := 9) (T' := 32*M+6)
    (R := fun _ μ' r' => GWr σ.mem μ' r r' (out+2^M) M (fun t => ((l2gBit j t : ℕ) : ℤ)))
    (l2gBits_imeets hb1 hj rpw hsa.1 hsa.2.1 hda.1 hsw hwM)
    (.cons (ESR.var h7) (.cons (ESR.var x2) (.cons (ESR.var x4) (.cons (ESR.var x0) .nil)))) hd
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  intro ret μ1 r1 hR1 σ1 h9 hl1 hm1
  have hm1' : σ1.mem = μ1 := hm1
  have m1 := h2xi_mid hI0 hR1 hda.1 hj hz
  rw [← hm1'] at m1
  obtain ⟨m1a, m1b, m1c, m1d, m1e, m1f⟩ := m1
  have L1 : H2XL σ1 M s pw out := H2XL.of_loc ⟨x0, x1, x2, x3, x4, x5, x6, x8⟩ (Or.inr rfl) hl1
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y8⟩ := L1
  have y7 : σ1.loc 7 = j := by rw [hl1 7 (by decide)]; exact h7
  have hAr : GRd σ1.mem r1 (out+2^M) M (fun t => ((l2gBit j t : ℕ) : ℤ)) := by
    rw [hm1']; exact hR1.rd
  refine IEnds.callG (x := 9) (T' := 42*M+12)
    (R := fun ret μ' r' => ret = ((j ^^^ s ^^^ 0 : ℕ) : ℤ) ∧ μ' = σ1.mem ∧ r' = r1)
    (l2gXor_imeets hb2 hj hs hz m1a hAr m1b m1c hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2 hsw hwM h4)
    (.cons (ESR.var y2) (.cons (ESR.var y4) (.cons (ESR.var y5) (.cons (ESR.var y6) (.cons (ESR.var y0) .nil)))))
    hd (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  rintro ret μ2 r2 ⟨hret, rfl, rfl⟩ σ2 h9' hl2 hm2
  have hm2' : σ2.mem = σ1.mem := hm2
  have L2 : H2XL σ2 M s pw out := H2XL.of_loc ⟨y0, y1, y2, y3, y4, y5, y6, y8⟩ (Or.inr rfl) hl2
  have z3 : σ2.loc 3 = out := L2.2.2.2.1
  have z7 : σ2.loc 7 = j := by rw [hl2 7 (by decide)]; exact y7
  have hxs : j ^^^ s ^^^ 0 = j ^^^ s := Nat.xor_zero _
  rw [hxs] at hret
  refine IEnds.l2vsStoreL (b := out+j)
    (ESR.addN (za := out) (zb := j) (ESR.var z3) (ESR.var z7) (hW _ (h2xa_idx hj hsp).le))
    (ESR.var (by rw [h9', hret]) : ESR lim σ2 _ (v 9) ((j ^^^ s : ℕ) : ℤ)) (h2xa_idx hj hsp)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  intro σf hlf hmf hof
  have f7 : σf.loc 7 = j := by rw [hlf]; exact z7
  have Lf : H2XL ⟨Function.update σf.loc 7 ((j : ℤ)+1), σf.mem⟩ M s pw out :=
    H2XL.of_loc (σ := σ2) L2 (Or.inl rfl) (fun y hy => by
      show Function.update σf.loc 7 ((j : ℤ)+1) y = σ2.loc y
      rw [Function.update_of_ne hy, hlf])
  refine ⟨f7, h2xi_fin (σ := ⟨Function.update σf.loc 7 ((j : ℤ)+1), σf.mem⟩) (μ := σ1.mem) (j := j)
    Lf ⟨m1a, m1b, m1c, m1d, m1e, m1f⟩ rfl hmf (fun y hy => by rw [hof y hy, hm2'])
    ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.2⟩⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopXorLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_xor`, the loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2xi_loop {lim : Limits} {P : Program} {d b M s pw out : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (hb1 : P[b+1]? = some l2gBitsBody) (hb2 : P[b+2]? = some l2gXorBody) (hd : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hwM : ((2^M : ℕ) : ℤ) ≤ lim.word) (h8 : (8 : ℤ) ≤ lim.word)
    (hs : s < 2^M) (hdis : pw+(M+1) ≤ out ∨ out+(2^M+3*M) ≤ pw) (hsp : out+(2^M+3*M) ≤ lim.space)
    (hpsp : pw+(M+1) ≤ lim.space) {σ : State} {r : Set ℤ}
    (hI : H2XI M s pw out mem live 0 σ r) :
    IEnds lim P d (Stmt.for 7 (v 8) (h2xBody (b+1) (b+2))) σ r ((80*M+60+8)*2^M+6)
      (fun σ' r' => H2XI M s pw out mem live (2^M) σ' r') := by
  obtain ⟨L, rest⟩ := hI
  have x8 := L.2.2.2.2.2.2.2
  refine IEnds.forVar (i := 7) (I := fun j σ' r' => H2XI M s pw out mem live j σ' r') (2^M)
    (fun _ => 80*M+60) ?_ ?_ ?_ ?_ hwM ?_
  · exact ⟨H2XL.of_loc (σ := σ) L (Or.inl rfl) (fun y hy => by
      show Function.update σ.loc 7 0 y = σ.loc y
      rw [Function.update_of_ne hy]), rest⟩
  · intro j σ' r' hj h7 hI'
    exact h2xi_step hb1 hb2 hd hsw hwM h8 hs hdis hsp hpsp hj h7 hI'
  · intro σ' r' _ hI'; exact hI'
  · intro j σ' r' hj h7 hI'
    exact ESR.var hI'.1.2.2.2.2.2.2.2
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopXor` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_xor` (the proof)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2xl_pw {mem : ℕ → ℤ} {live : Set ℤ} {pw n : ℕ} (hs : Seg mem pw (powList 2 n))
    (hd : oracleLightDenseSpan live pw (n : ℕ)) : GRd mem live pw n (fun t => ((2^t : ℕ) : ℤ)) := by
  intro t ht
  refine ⟨by simpa [powList] using hs t (by simpa using ht), ?_⟩
  have := hd t (by positivity) (by exact_mod_cast ht)
  simpa using this

set_option maxHeartbeats 8000000 in
theorem h2q3k1at_xor_prefix (b : ℕ) (P : Program) (hI : Installed P b (h2q3k1atXorLib b)) :
    H2Q3K1atXorSpec 400 b P := by
  have h0 : P[b]? = some (h2q3k1atXorBody (b+1) (b+2)) := by
    simpa [h2q3k1atXorLib] using hI 0 (by simp [h2q3k1atXorLib])
  have h1 : P[b+1]? = some l2gBitsBody := by
    simpa [h2q3k1atXorLib] using hI 1 (by simp [h2q3k1atXorLib])
  have h2 : P[b+2]? = some l2gXorBody := by
    simpa [h2q3k1atXorLib] using hI 2 (by simp [h2q3k1atXorLib])
  intro lim d M s pw out mem live hS hd hw hs hseg hden hdis hsp hpsp
  rw [show (M+1)*2^M = M*2^M+2^M by ring]
  have hMP : M ≤ M*2^M := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos M)
  refine IMeets.of_body h0 ?_
  unfold h2q3k1atXorBody
  have hc := h2xa_cost (M := M) (N := 2^M) (Nat.two_pow_pos M)
  generalize hY : (80*M+60+8)*2^M+6 = Y at hc
  refine IEnds.mono (T := 70*M+80+Y) ?_ hc (fun _ _ h => h)
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hS.space_le
  have hN : 2^M ≤ 2^M+3*M := by omega
  have hMN : M ≤ 2^M := (Nat.lt_two_pow_self).le
  have hwN : ∀ z : ℕ, z ≤ 2^(M+1) → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hw
  have hpwM := h2xl_pw hseg hden
  set σ0 : State := ⟨frame [(M : ℤ),(s : ℤ),(pw : ℤ),(out : ℤ)], mem⟩ with hσ0
  have f0 : σ0.loc 0 = M := by simp [hσ0, frame]
  have f1 : σ0.loc 1 = s := by simp [hσ0, frame]
  have f2 : σ0.loc 2 = pw := by simp [hσ0, frame]
  have f3 : σ0.loc 3 = out := by simp [hσ0, frame]
  have hpM := hpwM M (by omega)
  refine IEnds.setG (x := 8) (z := ((2^M : ℕ) : ℤ))
    (ESR.load (ESR.addN (za := pw) (zb := M) (ESR.var f2) (ESR.var f0) (hW _ (by omega))) (by omega) hpM.1 hpM.2)
    (by simp only [Expr.cost]; omega) fun σ1 h8 hl1 hm1 => ?_
  have g0 : σ1.loc 0 = M := by rw [hl1 0 (by decide)]; exact f0
  have g1 : σ1.loc 1 = s := by rw [hl1 1 (by decide)]; exact f1
  have g2 : σ1.loc 2 = pw := by rw [hl1 2 (by decide)]; exact f2
  have g3 : σ1.loc 3 = out := by rw [hl1 3 (by decide)]; exact f3
  have hm1' : σ1.mem = mem := hm1
  refine IEnds.setG (x := 4) (z := ((out+2^M : ℕ) : ℤ))
    (ESR.addN (za := out) (zb := 2^M) (ESR.var g3) (ESR.var h8) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ2 h4 hl2 hm2 => ?_
  have k0 : σ2.loc 0 = M := by rw [hl2 0 (by decide)]; exact g0
  have k1 : σ2.loc 1 = s := by rw [hl2 1 (by decide)]; exact g1
  have k2 : σ2.loc 2 = pw := by rw [hl2 2 (by decide)]; exact g2
  have k3 : σ2.loc 3 = out := by rw [hl2 3 (by decide)]; exact g3
  have k8 : σ2.loc 8 = ((2^M : ℕ) : ℤ) := by rw [hl2 8 (by decide)]; exact h8
  refine IEnds.setG (x := 5) (z := ((out+2^M+M : ℕ) : ℤ))
    (ESR.addN (za := out+2^M) (zb := M) (ESR.var h4) (ESR.var k0) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ3 h5 hl3 hm3 => ?_
  have l0 : σ3.loc 0 = M := by rw [hl3 0 (by decide)]; exact k0
  have l1 : σ3.loc 1 = s := by rw [hl3 1 (by decide)]; exact k1
  have l2 : σ3.loc 2 = pw := by rw [hl3 2 (by decide)]; exact k2
  have l3 : σ3.loc 3 = out := by rw [hl3 3 (by decide)]; exact k3
  have l4 : σ3.loc 4 = ((out+2^M : ℕ) : ℤ) := by rw [hl3 4 (by decide)]; exact h4
  have l8 : σ3.loc 8 = ((2^M : ℕ) : ℤ) := by rw [hl3 8 (by decide)]; exact k8
  refine IEnds.setG (x := 6) (z := ((out+2^M+M+M : ℕ) : ℤ))
    (ESR.addN (za := out+2^M+M) (zb := M) (ESR.var h5) (ESR.var l0) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ4 h6 hl4 hm4 => ?_
  have XL : H2XL σ4 M s pw out := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h6, ?_⟩
    · rw [hl4 0 (by decide)]; exact l0
    · rw [hl4 1 (by decide)]; exact l1
    · rw [hl4 2 (by decide)]; exact l2
    · rw [hl4 3 (by decide)]; exact l3
    · rw [hl4 4 (by decide)]; exact l4
    · rw [hl4 5 (by decide)]; exact h5
    · rw [hl4 8 (by decide)]; exact l8
  have hm4' : σ4.mem = mem := by rw [hm4, hm3, hm2, hm1']
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x8⟩ := XL
  have hwM : ((2^M : ℕ) : ℤ) ≤ lim.word := hwN _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have rpw : GRd σ4.mem live pw M (fun t => ((2^t : ℕ) : ℤ)) := by
    rw [hm4']; exact hpwM.mono subset_rfl (by omega)
  have hsa := h2xa_space hsp hpsp
  have hda := h2xa_dis hdis
  have hz : 0 < 2^M := Nat.two_pow_pos M
  have h8 : (8 : ℤ) ≤ lim.word := by have := hS.const_le; linarith
  have hdep : d < lim.depth := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num)) hd
  refine IEnds.callG (x := 9) (T' := 32*M+6)
    (R := fun _ μ' r' => GWr σ4.mem μ' live r' (out+2^M+M) M (fun t => ((l2gBit s t : ℕ) : ℤ)))
    (l2gBits_imeets h1 hs rpw hsa.1 hsa.2.2.1 hda.2.1 hS.space_le hwM)
    (.cons (ESR.var x1) (.cons (ESR.var x2) (.cons (ESR.var x5) (.cons (ESR.var x0) .nil)))) hdep
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, Nat.sub_sub]; clear * - hY hc; omega) ?_
  intro ret μ5 r5 hR5 σ5 h9 hl5 hm5
  have XL5 : H2XL σ5 M s pw out := H2XL.of_loc ⟨x0, x1, x2, x3, x4, x5, x6, x8⟩ (Or.inr rfl) hl5
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y8⟩ := XL5
  have rpw5 : GRd σ5.mem r5 pw M (fun t => ((2^t : ℕ) : ℤ)) := by
    rw [hm5]; exact GRd.of_wr rpw hR5 hda.2.1.symm
  have hk0 : ((0 : ℕ) : ℤ) ≤ lim.word := le_trans (by norm_num) h8
  refine IEnds.callG (x := 9) (T' := 32*M+6)
    (R := fun _ μ' r' => GWr σ5.mem μ' r5 r' (out+2^M+M+M) M (fun t => ((l2gBit 0 t : ℕ) : ℤ)))
    (l2gBits_imeets h1 hz rpw5 hsa.1 hsa.2.2.2 hda.2.2 hS.space_le hwM)
    (.cons (ESR.const (n := 0) hk0) (.cons (ESR.var y2) (.cons (ESR.var y6) (.cons (ESR.var y0) .nil))))
    hdep (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, Nat.sub_sub]; clear * - hY hc; omega) ?_
  intro ret μ6 r6 hR6 σ6 h9' hl6 hm6
  have XL6 : H2XL σ6 M s pw out := H2XL.of_loc ⟨y0, y1, y2, y3, y4, y5, y6, y8⟩ (Or.inr rfl) hl6
  have hm6' : σ6.mem = μ6 := hm6
  have rpw6 : GRd σ6.mem r6 pw M (fun t => ((2^t : ℕ) : ℤ)) := by
    rw [hm6']; exact GRd.of_wr rpw5 hR6 hda.2.2.symm
  have rBs5 : GRd σ5.mem r5 (out+2^M+M) M (fun t => ((l2gBit s t : ℕ) : ℤ)) := by
    rw [hm5]; exact hR5.rd
  have rBs6 : GRd σ6.mem r6 (out+2^M+M) M (fun t => ((l2gBit s t : ℕ) : ℤ)) := by
    rw [hm6']; exact GRd.of_wr rBs5 hR6 (Or.inl le_rfl)
  have rZ6 : GRd σ6.mem r6 (out+2^M+M+M) M (fun t => ((l2gBit 0 t : ℕ) : ℤ)) := by
    rw [hm6']; exact hR6.rd
  have hfr6 : ∀ z, (z < out ∨ out+(2^M+3*M) ≤ z) → σ6.mem z = mem z := fun z hz => by
    rw [hm6', hR6.2.1 z (h2xa_fr3 hz), hm5, hR5.2.1 z (h2xa_fr2 hz), hm4']
  have hsub6 : live ⊆ r6 := hR5.2.2.1.trans hR6.2.2.1
  have hI6 : H2XI M s pw out mem live 0 σ6 r6 :=
    ⟨XL6, rpw6, rBs6, rZ6, hfr6, hsub6, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  refine IEnds.mono (h2xi_loop (b := b) h1 h2 hdep hS.space_le hwM h8 hs hdis hsp hpsp hI6)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, Nat.sub_sub]; clear * - hY hc; omega) ?_
  intro σ' r' hI'
  obtain ⟨-, -, -, -, hfr, hsub, hout⟩ := hI'
  refine ⟨fun y hy => hfr y (by unfold Outside at hy; omega), hsub, ?_, fun h hh => (hout h hh).1⟩
  intro i hi0 hi1
  lift i to ℕ using hi0
  have := (hout i (by exact_mod_cast hi1)).2
  simpa using this

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopXorDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_xor` (done)

STATUS: `h2q3k1at_xor_done` proved. Files `…BandTopXor{Code,Arith,Round,Step,Loop,}`, `…XorDone`.
The loop invariant is `H2XI`; one round is `h2xi_step`; the loop is `h2xi_loop`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- (xor) `h2q3k1at_xor`. -/
theorem h2q3k1at_xor_done : type_of% @h2q3k1at_xor :=
  ⟨400, ⟨fun A => h2q3k1atXorLib A, 3, fun _ => rfl, ![0], fun A P b hown hinst _ => by
    have hb : A = b := by simpa using hown 0
    subst hb
    exact h2q3k1at_xor_prefix A P hinst⟩⟩

#print axioms h2q3k1at_xor_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY2Pow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2/Y3 helper `ppow(B, N)`: `B^N` by a counting loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- `ppow(B, N)`: registers `2` accumulator, `3` counter. -/
def h2q3opx2PowBody : Stmt :=
  .set 2 (k 1) ;; Stmt.for 3 (v 1) (.set 2 (v 2 *' v 0)) ;; .set 0 (v 2)

theorem h2q3opx2_pow_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some h2q3opx2PowBody)
    (hS : Std lim) (B N : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (hB : ((B^N : ℕ) : ℤ) ≤ lim.word)
    (hB1 : 1 ≤ B) (hBw : (B : ℤ) ≤ lim.word) (hNw : (N : ℤ) ≤ lim.word) :
    IMeets lim P p d [(B : ℤ),(N : ℤ)] μ r (14*N+40)
      (fun ret μ' r' => ret = ((B^N : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hw := hS.const_le
  have hle : ∀ j, j ≤ N → ((B^j : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right hB1 hj) hB
  refine IMeets.of_body hp ?_
  unfold h2q3opx2PowBody
  refine IEnds.setToThen 1 (gk (n := 1) (by push_cast; omega)) (rk _) (by simp [Expr.cost]) ?_
  refine IEnds.seq (12*N+6) (IEnds.for (i := 3) (hi := v 1)
    (Q := fun σ' r' => σ' = ⟨frame [(B : ℤ),(N : ℤ),((B^N : ℕ) : ℤ),(N : ℤ)], μ⟩ ∧ r ⊆ r')
    (fun j σ r' => σ = ⟨frame [(B : ℤ),(N : ℤ),((B^j : ℕ) : ℤ),(j : ℤ)], μ⟩ ∧ r ⊆ r') N 4 ?_ ?_ ?_ ?_ hNw
    (by simp [Expr.cost]; omega)) ?_ (by simp [Expr.cost]; omega)
  · refine ⟨?_, subset_rfl⟩
    rw [update_frame_setLocal]
    simp [setLocal]
  · rintro j σ r' hj hl ⟨rfl, hr⟩
    have hj1 := hle (j+1) (by omega)
    refine IEnds.setTo (z := ((B^(j+1) : ℕ) : ℤ)) ?_ (rop (rv _) (rv _)) (by simp [Expr.cost]) ?_
    · have := gmul (lim := lim) (σ := ⟨frame [(B : ℤ),(N : ℤ),((B^j : ℕ) : ℤ),(j : ℤ)], μ⟩) (gv 2) (gv 0) (by
        simp [frame]; have := hj1; push_cast at this; rw [pow_succ] at this; exact this)
      simpa [frame, pow_succ] using this
    · refine ⟨by simp [frame, setLocal], ?_, hr⟩
      rw [update_frame_setLocal]
      simp [setLocal]
  · rintro σ r' hl ⟨rfl, hr⟩
    exact ⟨rfl, hr⟩
  · rintro j σ r' hj hl ⟨rfl, hr⟩
    exact ⟨trivial, by simp [Expr.val, frame], trivial⟩
  · rintro σ' r' ⟨rfl, hr⟩
    refine IEnds.setTo (z := ((B^N : ℕ) : ℤ)) (by simpa [frame] using gv (lim := lim) (σ := ⟨frame [(B : ℤ),(N : ℤ),((B^N : ℕ) : ℤ),(N : ℤ)], μ⟩) 2) (rv _) (by simp [Expr.cost]; omega) ⟨by simp [frame, setLocal], rfl, hr⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyCont` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: uniform continuity of the excesses and rates (`h2q3op_cont_done`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

open private continuous_actionBudgetExcess from Submission.M6

noncomputable section

/-- The mean profile as a function. -/
def h2q3opx_mv (C : MixCert) {F₀ L₀ : ℕ} (sel : Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree)
    (a : PriceTreeReplay.MenuAction C.g C.tree) (p : Fin F₀ → Fin (L₀+1) → ℝ) :
    Fin (L₀+1) → ℝ := fun d =>
  (∑ f ∈ Finset.univ.filter (fun f => sel f = a), p f d)/
      (Finset.univ.filter fun f => sel f = a).card

theorem h2q3opx_mean (C : MixCert) {F₀ L₀ : ℕ} (sel : Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree)
    (p : Fin F₀ → Fin (L₀+1) → ℝ) (a : PriceTreeReplay.MenuAction C.g C.tree) :
    h2Q3OPMean C sel p a = List.ofFn (h2q3opx_mv C sel a p) := rfl

theorem h2q3opx_mv_cont (C : MixCert) {F₀ L₀ : ℕ} (sel : Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree)
    (a : PriceTreeReplay.MenuAction C.g C.tree) :
    Continuous (fun p : Fin F₀ → Fin (L₀+1) → ℝ => h2q3opx_mv C sel a p) :=
  continuous_pi fun d => (continuous_finsetSum _ fun f _ =>
    (continuous_apply d).comp (continuous_apply f)).div_const _

theorem h2q3opx_grp (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)
    (hk : 0 < act.k) (n : ℕ) :
    Continuous (fun x : Fin n → ℝ => (actionRates g act (List.ofFn x)).group) := by
  have h := ActionReplay.continuous_replayActionCosts n g.sizes g.sizes g.c g.v act.depth
    act.owners act.a act.k g.xi 2
  have hk' : (act.k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine (h.div_const (act.k : ℝ)).congr fun x => ?_
  have e : (actionRates g act (List.ofFn x)).group * (act.k : ℝ) =
      (ActionReplay.replayActionCosts g.sizes g.sizes g.c g.v act.depth act.owners act.a act.k
        g.xi (List.ofFn x))[2]?.getD 0 := by
    show _ = (Mix.mixCosts _ _ _ _ _ _ _ _ _ _)[2]?.getD 0
    simp [Mix.mixCosts, Mix.actionRates, mul_comm]
  rw [← e]; field_simp

theorem h2q3opx_tab (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)
    (hk : 0 < act.k) (n : ℕ) :
    Continuous (fun x : Fin n → ℝ => (actionRates g act (List.ofFn x)).table) := by
  have h := ActionReplay.continuous_replayActionCosts n g.sizes g.sizes g.c g.v act.depth
    act.owners act.a act.k g.xi 0
  refine (h.sub ((continuous_const (y := (((Mix.mixOmega act.a act.k+g.xi-act.k-1 : ℚ)) : ℝ))).mul
    (h2q3opx_grp g act hk n))).congr fun x => ?_
  show _ = _
  have e : (ActionReplay.replayActionCosts g.sizes g.sizes g.c g.v act.depth act.owners act.a act.k
        g.xi (List.ofFn x))[0]?.getD 0 = (actionRates g act (List.ofFn x)).table +
      (((actionRates g act (List.ofFn x)).W-act.k-1 : ℚ) : ℝ) *
        (actionRates g act (List.ofFn x)).group := by
    show (Mix.mixCosts _ _ _ _ _ _ _ _ _ _)[0]?.getD 0 = _
    simp [Mix.mixCosts, Mix.actionRates]
  have hW : (actionRates g act (List.ofFn x)).W = Mix.mixOmega act.a act.k+g.xi := rfl
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [e, hW]
  ring

theorem h2q3opx_rte (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)
    (hk : 0 < act.k) (n : ℕ) :
    Continuous (fun x : Fin n → ℝ => (actionRates g act (List.ofFn x)).route) := by
  have h := ActionReplay.continuous_replayActionCosts n g.sizes g.sizes g.c g.v act.depth
    act.owners act.a act.k g.xi 1
  refine (h.sub ((continuous_const (y := (((Mix.mixOmega act.a act.k+g.xi-act.k-act.a : ℚ)) : ℝ))).mul
    (h2q3opx_grp g act hk n))).congr fun x => ?_
  show _ = _
  have e : (ActionReplay.replayActionCosts g.sizes g.sizes g.c g.v act.depth act.owners act.a act.k
        g.xi (List.ofFn x))[1]?.getD 0 = (actionRates g act (List.ofFn x)).route +
      (((actionRates g act (List.ofFn x)).W-act.k-act.a : ℚ) : ℝ) *
        (actionRates g act (List.ofFn x)).group := by
    show (Mix.mixCosts _ _ _ _ _ _ _ _ _ _)[1]?.getD 0 = _
    simp [Mix.mixCosts, Mix.actionRates]
  have hW : (actionRates g act (List.ofFn x)).W = Mix.mixOmega act.a act.k+g.xi := rfl
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [e, hW]
  ring

theorem h2q3opx_kpos (C : MixCert) (b : PriceTreeReplay.MenuAction C.g C.tree) :
    0 < b.action.k := by
  have := (C.hshape b).2.2.1
  exact lt_of_lt_of_le one_pos this

variable (C : MixCert) {F₀ L₀ : ℕ} (sel : Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree)

theorem h2q3opx_exc_cont (i : Fin 3) :
    Continuous (fun p : Fin F₀ → Fin (L₀+1) → ℝ => h2Q3OPExc C sel p i) := by
  unfold h2Q3OPExc
  refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
  exact (continuous_actionBudgetExcess C.g _ a.action i).comp (h2q3opx_mv_cont C sel a)

theorem h2q3opx_Z_cont :
    Continuous (fun p : Fin F₀ → Fin (L₀+1) → ℝ => (h2Q3OPRate C sel p).Z) := by
  unfold h2Q3OPRate
  simp only [Mix.mixZBar]
  refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
  exact continuous_const.max ((h2q3opx_grp C.g a.action (h2q3opx_kpos C a) _).comp
    (h2q3opx_mv_cont C sel a))

theorem h2q3opx_T_cont :
    Continuous (fun p : Fin F₀ → Fin (L₀+1) → ℝ => (h2Q3OPRate C sel p).table) := by
  unfold h2Q3OPRate
  refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
  exact (h2q3opx_tab C.g a.action (h2q3opx_kpos C a) _).comp (h2q3opx_mv_cont C sel a)

theorem h2q3opx_R_cont :
    Continuous (fun p : Fin F₀ → Fin (L₀+1) → ℝ => (h2Q3OPRate C sel p).route) := by
  unfold h2Q3OPRate
  refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
  exact (h2q3opx_rte C.g a.action (h2q3opx_kpos C a) _).comp (h2q3opx_mv_cont C sel a)

/-- All the quantities, indexed by the policy and the coordinate. -/
def h2q3opx_Phi (C : MixCert) (F₀ L₀ : ℕ) (p : Fin F₀ → Fin (L₀+1) → ℝ) :
    ((Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree) × (Fin 3 ⊕ Fin 3)) → ℝ
  | (sel, Sum.inl i) => h2Q3OPExc C sel p i
  | (sel, Sum.inr j) =>
    if j = 0 then (h2Q3OPRate C sel p).Z else if j = 1 then (h2Q3OPRate C sel p).table
    else (h2Q3OPRate C sel p).route

theorem h2q3opx_Phi_cont (C : MixCert) (F₀ L₀ : ℕ) :
    Continuous (h2q3opx_Phi C F₀ L₀) := by
  refine continuous_pi fun ⟨sel, j⟩ => ?_
  rcases j with i | j
  · exact h2q3opx_exc_cont C sel i
  · show Continuous fun p => if j = 0 then _ else if j = 1 then _ else _
    by_cases h0 : j = 0
    · simpa [h0] using h2q3opx_Z_cont C sel
    · by_cases h1 : j = 1
      · simpa [h0, h1] using h2q3opx_T_cont C sel
      · simpa [h0, h1] using h2q3opx_R_cont C sel

theorem h2q3op_cont_done : type_of% @h2q3op_cont := by
  intro C F₀ L₀ η hη
  let K : Set (Fin F₀ → Fin (L₀+1) → ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc 0 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hu := hK.uniformContinuousOn_of_continuous (h2q3opx_Phi_cont C F₀ L₀).continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  have hmem : ∀ q : Fin F₀ → Fin (L₀+1) → ℝ, (∀ f d, 0 ≤ q f d ∧ q f d ≤ 1) → q ∈ K := by
    intro q hq f _ d _
    exact hq f d
  refine ⟨δ/2, by positivity, fun sel p p' hp hp' hd => ?_⟩
  have hdist : dist p p' < δ := by
    rw [dist_pi_lt_iff hδ]
    intro f
    rw [dist_pi_lt_iff hδ]
    intro d
    rw [Real.dist_eq]
    have := hd f d
    rw [abs_lt] at *
    constructor <;> linarith [abs_le.mp this]
  have hc := hδ' p (hmem p hp) p' (hmem p' hp') hdist
  rw [dist_pi_lt_iff hη] at hc
  have g : ∀ j, |h2q3opx_Phi C F₀ L₀ p (sel, j) - h2q3opx_Phi C F₀ L₀ p' (sel, j)| ≤ η := by
    intro j
    have := hc (sel, j)
    rw [Real.dist_eq] at this
    exact this.le
  refine ⟨fun i => g (Sum.inl i), ?_, ?_, ?_⟩
  · simpa [h2q3opx_Phi] using g (Sum.inr 0)
  · simpa [h2q3opx_Phi] using g (Sum.inr 1)
  · simpa [h2q3opx_Phi] using g (Sum.inr 2)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3op_cont_done

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyRuleA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: the grid key (radix injectivity, digit closeness)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3opx_radix (B : ℕ) : ∀ (N : ℕ) (g g' : Fin N → ℕ), (∀ j, g j < B) → (∀ j, g' j < B) →
    ∑ j, g j * B^j.val = ∑ j, g' j * B^j.val → g = g' := by
  intro N
  induction N with
  | zero => intro g g' _ _ _; exact Subsingleton.elim _ _
  | succ N ih =>
    intro g g' hg hg' h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at h
    have hB : 0 < B := (Nat.zero_le _).trans_lt (hg 0)
    have e1 : ∀ g : Fin (N+1) → ℕ, ∑ j : Fin N, g j.succ * (B^j.val * B) =
        B * ∑ j : Fin N, g j.succ * B^j.val := by
      intro g; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e1] at h
    have h0 : g 0 = g' 0 := by
      have := congrArg (· % B) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg 0), Nat.mod_eq_of_lt (hg' 0)] using this
    have h1 : ∑ j : Fin N, g j.succ * B^j.val = ∑ j : Fin N, g' j.succ * B^j.val := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hB (by omega)
    have := ih (fun j => g j.succ) (fun j => g' j.succ) (fun j => hg _) (fun j => hg' _) h1
    funext j
    exact Fin.cases h0 (fun j => congrFun this j) j

theorem h2q3opx_digits (F M B : ℕ) (g g' : Fin F → Fin M → ℕ) (hg : ∀ f d, g f d < B)
    (hg' : ∀ f d, g' f d < B)
    (h : ∑ f, ∑ d, g f d * B^(f.val*M+d.val) = ∑ f, ∑ d, g' f d * B^(f.val*M+d.val)) :
    g = g' := by
  have key : ∀ g : Fin F → Fin M → ℕ, ∑ f, ∑ d, g f d * B^(f.val*M+d.val) =
      ∑ j : Fin (F*M), g (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 * B^j.val := by
    intro g
    rw [← Fintype.sum_prod_type' (fun f d => g f d * B^(f.val*M+d.val))]
    rw [← Equiv.sum_comp (finProdFinEquiv : Fin F × Fin M ≃ Fin (F*M))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.symm_apply_apply, finProdFinEquiv_apply_val]
    congr 2
    ring
  rw [key, key] at h
  have := h2q3opx_radix B (F*M) _ _ (fun j => hg _ _) (fun j => hg' _ _) h
  funext f d
  have := congrFun this (finProdFinEquiv (f, d))
  simpa using this

theorem h2q3opx_pg (Gr c h : ℕ) (hc : c ≤ h) :
    ((min Gr (c*Gr/h) : ℕ) : ℝ) ≤ (c : ℝ)/h*Gr ∧ (c : ℝ)/h*Gr < ((min Gr (c*Gr/h) : ℕ) : ℝ)+1 := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have : c = 0 := by omega
    subst this
    simp
  · have hmin : min Gr (c*Gr/h) = c*Gr/h := by
      apply min_eq_right
      rw [Nat.div_le_iff_le_mul_add_pred hh]
      nlinarith
    rw [hmin]
    have hf : ⌊((c*Gr : ℕ) : ℝ)/(h : ℝ)⌋₊ = c*Gr/h := Nat.floor_div_eq_div (K := ℝ) (c*Gr) h
    have e : (c : ℝ)/h*Gr = ((c*Gr : ℕ) : ℝ)/(h : ℝ) := by push_cast; ring
    rw [e, ← hf]
    have h0 : (0:ℝ) ≤ ((c*Gr : ℕ) : ℝ)/(h : ℝ) := by positivity
    exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩

theorem h2q3opx_close (Gr : ℕ) (hGr : 0 < Gr) (c c' h h' : ℕ) (hc : c ≤ h) (hc' : c' ≤ h')
    (heq : min Gr (c*Gr/h) = min Gr (c'*Gr/h')) :
    |(c : ℝ)/h - (c' : ℝ)/h'| ≤ 1/Gr := by
  obtain ⟨a1, a2⟩ := h2q3opx_pg Gr c h hc
  obtain ⟨b1, b2⟩ := h2q3opx_pg Gr c' h' hc'
  rw [heq] at a1 a2
  have hG : (0:ℝ) < Gr := by exact_mod_cast hGr
  rw [le_div_iff₀ hG]
  have h1 : |(c : ℝ)/h*Gr - (c' : ℝ)/h'*Gr| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  rw [← sub_mul, abs_mul, abs_of_pos hG] at h1
  exact h1.le

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyRuleB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: the bridge from classes to normalized profiles
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The normalized profile of a class. -/
def h2q3opx_pn {F : ℕ} (fam : Mix.UnitFam F) {L₀ : ℕ} (hL : fam.L = L₀) (c : fam.Cls) :
    Fin F → Fin (L₀+1) → ℝ :=
  fun f d => ((c f (Fin.cast (by rw [hL]) d) : ℕ) : ℝ)/((fam.U f).h : ℝ)

theorem h2q3opx_mean_eq {C : MixCert} {F : ℕ} (fam : Mix.UnitFam F) {L₀ : ℕ} (hL : fam.L = L₀)
    (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (c : fam.Cls)
    (a : PriceTreeReplay.MenuAction C.g C.tree) :
    meanProf fam sel c a = h2Q3OPMean C sel (h2q3opx_pn fam hL c) a := by
  subst hL
  rfl

theorem h2q3opx_good_iff {C : MixCert} {F : ℕ} (fam : Mix.UnitFam F) {L₀ : ℕ} (hL : fam.L = L₀)
    (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (c : fam.Cls) (ε : ℝ) :
    PolicyGood C fam sel c ε ↔ ∀ i, h2Q3OPExc C sel (h2q3opx_pn fam hL c) i ≤ ε := by
  unfold PolicyGood h2Q3OPExc
  simp only [h2q3opx_mean_eq fam hL sel c]

theorem h2q3opx_rate_eq {C : MixCert} {F : ℕ} (fam : Mix.UnitFam F) {L₀ : ℕ} (hL : fam.L = L₀)
    (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (c : fam.Cls) :
    (classRate C fam sel c).Z = (h2Q3OPRate C sel (h2q3opx_pn fam hL c)).Z ∧
    (classRate C fam sel c).table = (h2Q3OPRate C sel (h2q3opx_pn fam hL c)).table ∧
    (classRate C fam sel c).route = (h2Q3OPRate C sel (h2q3opx_pn fam hL c)).route := by
  unfold classRate h2Q3OPRate
  simp only [h2q3opx_mean_eq fam hL sel c, and_self]

theorem h2q3opx_cle {F : ℕ} (fam : Mix.UnitFam F) {anchor : ℕ} {c : fam.Cls}
    (hv : fam.ValidCls anchor c) (f : Fin F) (d : Fin (fam.L+1)) :
    (c f d : ℕ) ≤ (fam.U f).h := by
  have := hv.2 f ⟨d.val, by have := fam.hL f; have := d.isLt; omega⟩
  exact this.trans (mixPolicy_shellSize_le _ _)

theorem h2q3opx_pn_mem {F : ℕ} (fam : Mix.UnitFam F) {L₀ : ℕ} (hL : fam.L = L₀) {anchor : ℕ}
    {c : fam.Cls} (hv : fam.ValidCls anchor c) (f : Fin F) (d : Fin (L₀+1)) :
    0 ≤ h2q3opx_pn fam hL c f d ∧ h2q3opx_pn fam hL c f d ≤ 1 := by
  unfold h2q3opx_pn
  have hle := h2q3opx_cle fam hv f (Fin.cast (by rw [hL]) d)
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos (fam.U f).h with h0 | h0
  · rw [h0]; simp
  · rw [div_le_one (by exact_mod_cast h0)]
    exact_mod_cast hle

theorem h2q3opx_key_cast {F : ℕ} (B : ℕ) {L₀ : ℕ} (L : ℕ) (hL : L = L₀) (g : Fin F → Fin (L+1) → ℕ) :
    ∑ f : Fin F, ∑ d : Fin (L+1), g f d * B^(f.val*(L+1)+d.val) =
    ∑ f : Fin F, ∑ d : Fin (L₀+1), g f (Fin.cast (by rw [hL]) d) * B^(f.val*(L₀+1)+d.val) := by
  subst hL
  rfl

/-- Same key means close normalized profiles. -/
theorem h2q3opx_key_close {F : ℕ} (Gr : ℕ) (hGr : 0 < Gr) {L₀ : ℕ} (fam fam' : Mix.UnitFam F)
    (hL : fam.L = L₀) (hL' : fam'.L = L₀) {a a' : ℕ} {c : fam.Cls} {c' : fam'.Cls}
    (hv : fam.ValidCls a c) (hv' : fam'.ValidCls a' c')
    (hk : h2Q3OPKey Gr fam c = h2Q3OPKey Gr fam' c') (f : Fin F) (d : Fin (L₀+1)) :
    |h2q3opx_pn fam hL c f d - h2q3opx_pn fam' hL' c' f d| ≤ 1/Gr := by
  unfold h2Q3OPKey at hk
  rw [h2q3opx_key_cast (Gr+1) fam.L hL (fun f d => min Gr ((c f d : ℕ)*Gr/(fam.U f).h)),
    h2q3opx_key_cast (Gr+1) fam'.L hL' (fun f d => min Gr ((c' f d : ℕ)*Gr/(fam'.U f).h))] at hk
  have := congrFun (congrFun (h2q3opx_digits F (L₀+1) (Gr+1) _ _
    (fun f d => Nat.lt_succ_of_le (min_le_left _ _))
    (fun f d => Nat.lt_succ_of_le (min_le_left _ _)) hk) f) d
  exact h2q3opx_close Gr hGr _ _ _ _ (h2q3opx_cle fam hv f _) (h2q3opx_cle fam' hv' f _) this

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyMenuNe` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: the menu of an accepted certificate is nonempty
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

open private menu_actions_valid from Submission.M6

noncomputable section

theorem h2q3opx_menu_ne (C : MixCert) : Nonempty (PriceTreeReplay.MenuAction C.g C.tree) := by
  have hv0 : (0:ℝ) ≤ C.g.v := Rat.cast_nonneg.mpr C.hv
  have hv1 : (C.g.v : ℝ) ≤ 1 := by exact_mod_cast C.hv'
  have hsizeSum : ∑ d, (C.g.sizes.get d : ℝ) = 1 := by
    rw [← Rat.cast_sum, ← List.sum_ofFn, List.ofFn_get, C.hs, Rat.cast_one]
  have hs0 (d) : 0 ≤ (C.g.sizes.get d : ℝ) := Rat.cast_nonneg.mpr (C.nonneg d)
  have hvalid : List.Forall₂ (fun (c : ℚ) (x : ℝ) => 0 ≤ x ∧ x ≤ (c : ℝ)) C.g.sizes
      (List.ofFn fun d : Fin C.g.sizes.length => (C.g.v : ℝ) * (C.g.sizes.get d : ℝ)) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    have := hs0 ⟨i, h1⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    refine ⟨mul_nonneg hv0 this, ?_⟩
    change (C.g.v : ℝ) * (C.g.sizes[i] : ℝ) ≤ (C.g.sizes[i] : ℝ)
    have h3 : (0:ℝ) ≤ (C.g.sizes[i] : ℝ) := this
    nlinarith
  have hsum : (List.ofFn fun d : Fin C.g.sizes.length => (C.g.v : ℝ) * (C.g.sizes.get d : ℝ)).sum =
      (C.g.v : ℝ) := by
    rw [List.sum_ofFn, ← Finset.mul_sum, hsizeSum, mul_one]
  obtain ⟨actions, hmem, -⟩ := PriceTreeReplay.checkDecoded_sound C.g C.tree C.accepted _ hvalid
    C.hc C.hxi C.hs hsum (fun i => if i = 0 then 1 else 0)
    (fun i => by split_ifs <;> norm_num) (by simp)
  have hm : actions ∈ PriceTreeReplay.decodedMenu C.g C.tree := hmem
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  have hne := (menu_actions_valid C.g C.tree actions hm).1
  have hpos : 0 < ((PriceTreeReplay.decodedMenu C.g C.tree).get i).length := by
    rw [hi]; exact List.length_pos_iff.mpr hne
  exact ⟨⟨i, ⟨0, hpos⟩⟩⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyRule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: the grid rule (`h2q3op_rule_done`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3op_rule_done : type_of% @h2q3op_rule := by
  intro C M ε F Nh hDomR hPolE hε
  obtain ⟨κ, hκ, hD⟩ := hDomR
  obtain ⟨δ, hδ, hcont⟩ := h2q3op_cont_done C F (C.g.sizes.length-1) (min (ε/2) κ)
    (lt_min (by positivity) hκ)
  obtain ⟨n, hn⟩ := exists_nat_gt (1/δ)
  have hGr : 0 < n+1 := Nat.succ_pos _
  have hGrδ : 1/((n+1 : ℕ) : ℝ) ≤ δ := by
    have h1 := (div_lt_iff₀ hδ).mp hn
    have hpos : (0:ℝ) < ((n+1 : ℕ) : ℝ) := by exact_mod_cast hGr
    rw [div_le_iff₀ hpos]
    push_cast
    nlinarith
  have hcell : ∀ k : ℕ, ∃ (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (e : ℕ),
      (∃ (fam : Mix.UnitFam F) (anchor : ℕ) (c : fam.Cls), (∀ f, Nh ≤ (fam.U f).h) ∧
        UnitMatches C fam anchor ∧ fam.ValidCls anchor c ∧ h2Q3OPKey (n+1) fam c = k) →
      ∃ (fam : Mix.UnitFam F) (anchor : ℕ) (c : fam.Cls), (∀ f, Nh ≤ (fam.U f).h) ∧
        UnitMatches C fam anchor ∧ fam.ValidCls anchor c ∧ h2Q3OPKey (n+1) fam c = k ∧
        PolicyGood C fam sel c (ε/2) ∧ ∃ h : e < M.entries.length, ∀ r : ClassRate,
          |r.Z-(classRate C fam sel c).Z| ≤ κ → |r.table-(classRate C fam sel c).table| ≤ κ →
          |r.route-(classRate C fam sel c).route| ≤ κ →
          Dominates ε M.U M.rate (M.entries.get ⟨e, h⟩) r := by
    intro k
    by_cases hk : ∃ (fam : Mix.UnitFam F) (anchor : ℕ) (c : fam.Cls), (∀ f, Nh ≤ (fam.U f).h) ∧
        UnitMatches C fam anchor ∧ fam.ValidCls anchor c ∧ h2Q3OPKey (n+1) fam c = k
    · obtain ⟨fam, anchor, c, hNh, hUM, hv, hkey⟩ := hk
      obtain ⟨sel, hsel⟩ := hPolE fam anchor hNh hUM
      have hg := hsel c hv
      obtain ⟨i, hi⟩ := hD fam anchor (sel c) c hNh hUM hv hg
      exact ⟨sel c, i.val, fun _ => ⟨fam, anchor, c, hNh, hUM, hv, hkey, hg, i.isLt, hi⟩⟩
    · obtain ⟨b⟩ := h2q3opx_menu_ne C
      exact ⟨fun _ => b, 0, fun h => absurd h hk⟩
  choose selT entT hcell using hcell
  let R : H2Q3OPRule C F (C.g.sizes.length-1) :=
    ⟨n+1, hGr, selT, entT, (h2q3opx_menu_ne C).some⟩
  refine ⟨R, ?_⟩
  intro F' fam anchor c hF hNh hUM hv
  subst hF
  have hL : fam.L = C.g.sizes.length-1 := by have := hUM.1; omega
  obtain ⟨fam₀, anchor₀, c₀, hNh₀, hUM₀, hv₀, hk₀, hg₀, hlt, hdom⟩ :=
    hcell (h2Q3OPKey (n+1) fam c) ⟨fam, anchor, c, hNh, hUM, hv, rfl⟩
  have hL₀ : fam₀.L = C.g.sizes.length-1 := by have := hUM₀.1; omega
  have hsel : h2Q3OPSel R fam c = selT (h2Q3OPKey (n+1) fam c) := by
    funext f
    simp [h2Q3OPSel, R, hL]
  have hent : h2Q3OPEnt R fam c = entT (h2Q3OPKey (n+1) fam c) := by
    simp [h2Q3OPEnt, R, hL]
  have hc := hcont (selT (h2Q3OPKey (n+1) fam c)) (h2q3opx_pn fam hL c)
    (h2q3opx_pn fam₀ hL₀ c₀) (fun f d => h2q3opx_pn_mem fam hL hv f d)
    (fun f d => h2q3opx_pn_mem fam₀ hL₀ hv₀ f d) (fun f d =>
      (h2q3opx_key_close (n+1) hGr fam fam₀ hL hL₀ hv hv₀ hk₀.symm f d).trans hGrδ)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hc
  have hη1 : min (ε/2) κ ≤ ε/2 := min_le_left _ _
  have hη2 : min (ε/2) κ ≤ κ := min_le_right _ _
  rw [hsel]
  refine ⟨?_, ?_⟩
  · rw [h2q3opx_good_iff fam hL]
    have h0 := (h2q3opx_good_iff fam₀ hL₀ _ _ _).mp hg₀
    intro i
    have := abs_le.mp (hc1 i)
    linarith [h0 i]
  · rw [hent]
    refine ⟨hlt, hdom _ ?_ ?_ ?_⟩
    · rw [(h2q3opx_rate_eq fam hL _ c).1, (h2q3opx_rate_eq fam₀ hL₀ _ c₀).1]
      exact hc2.trans hη2
    · rw [(h2q3opx_rate_eq fam hL _ c).2.1, (h2q3opx_rate_eq fam₀ hL₀ _ c₀).2.1]
      exact hc3.trans hη2
    · rw [(h2q3opx_rate_eq fam hL _ c).2.2, (h2q3opx_rate_eq fam₀ hL₀ _ c₀).2.2]
      exact hc4.trans hη2

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3op_rule_done

end

/-! ### merged from `FrontierH2_Q3_OwnerPolicyY1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y1 `plits`: straight-line stores of a literal list (`h2q3op_y1_lits_done`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- A literal as an expression. -/
def h2q3opxLit (z : ℤ) : Expr := if 0 ≤ z then k z.toNat else k 0 -' k z.natAbs

/-- The stores of `l` from offset `i`. -/
def h2q3opxStores : ℕ → List ℤ → Stmt
  | _, [] => .skip
  | i, z :: l => .store (v 0 +' k i) (h2q3opxLit z) ;; h2q3opxStores (i+1) l

theorem h2q3opx_lit_cost (z : ℤ) : (h2q3opxLit z).cost ≤ 3 := by
  unfold h2q3opxLit; split_ifs <;> simp [Expr.cost]

theorem h2q3opx_lit_gives {lim : Limits} {σ : State} {z : ℤ} (h : |z| ≤ lim.word) :
    (h2q3opxLit z).Gives lim σ z := by
  unfold h2q3opxLit
  split_ifs with hz
  · have := gk (lim := lim) (σ := σ) (n := z.toNat) (by rw [Int.toNat_of_nonneg hz]; exact (le_abs_self z).trans h)
    simpa [Int.toNat_of_nonneg hz] using this
  · have hz' : z < 0 := by omega
    have h1 := gk (lim := lim) (σ := σ) (n := 0) (by have := (abs_nonneg z).trans h; simpa using this)
    have h2 := gk (lim := lim) (σ := σ) (n := z.natAbs) (by rw [Int.natCast_natAbs]; exact h)
    have := gsub h1 h2 (by simp [Int.natCast_natAbs]; exact h)
    simpa [Int.ofNat_natAbs_of_nonpos hz'.le] using this

theorem h2q3opx_lit_reads {σ : State} {r : Set ℤ} (z : ℤ) :
    OracleNativeExpressionReads σ r (h2q3opxLit z) := by
  unfold h2q3opxLit; split_ifs
  · exact rk _
  · exact rop (rk _) (rk _)

theorem h2q3opx_stores_ends {lim : Limits} {P : Program} {d : ℕ} (hs : Std lim) (out : ℕ) :
    ∀ (l : List ℤ) (i : ℕ) (μ : ℕ → ℤ) (r : Set ℤ), out+i+l.length ≤ lim.space →
      (∀ z ∈ l, |z| ≤ lim.word) →
      IEnds lim P d (h2q3opxStores i l) ⟨frame [(out : ℤ)], μ⟩ r (7*l.length)
        (fun σ' r' => σ'.loc = frame [(out : ℤ)] ∧
          (∀ y, (y < out+i ∨ out+i+l.length ≤ y) → σ'.mem y = μ y) ∧
          (∀ j (hj : j < l.length), σ'.mem (out+i+j) = l[j]) ∧ r ⊆ r' ∧
          ∀ j, j < l.length → ((out+i+j : ℕ) : ℤ) ∈ r')
  | [], i, μ, r, _, _ => by
    refine IEnds.skip ⟨rfl, fun y _ => rfl, fun j hj => by simp at hj, Set.Subset.rfl, fun j hj => by simp at hj⟩
  | z :: l, i, μ, r, hsp, hz => by
    simp only [List.length_cons] at hsp ⊢
    have hw := hs.space_le
    have hiw : ((out+i : ℕ) : ℤ) ≤ lim.word := by
      have : out+i ≤ lim.space := by omega
      exact (by exact_mod_cast this : ((out+i : ℕ) : ℤ) ≤ lim.space).trans hw
    have hi' : (i : ℤ) ≤ lim.word := by
      have : i ≤ out+i := by omega
      exact (by exact_mod_cast this : (i : ℤ) ≤ ((out+i : ℕ) : ℤ)).trans hiw
    have hza := hz z (List.mem_cons_self ..)
    have hadr : (v 0 +' k i).Gives lim ⟨frame [(out : ℤ)], μ⟩ ((out+i : ℕ) : ℤ) := by
      have := gadd (gv (lim := lim) (σ := ⟨frame [(out : ℤ)], μ⟩) 0) (gk hi') (by
        simp [frame]; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hiw)
      simpa [frame] using this
    refine IEnds.storeToThen (out+i) z ⟨hadr, h2q3opx_lit_gives hza, by omega⟩
      (rop (rv 0) (rk _)) (h2q3opx_lit_reads z) (by
        have := h2q3opx_lit_cost z
        simp [Expr.cost]; omega) ?_
    have ih := h2q3opx_stores_ends (P := P) (d := d) hs out l (i+1) (Function.update μ (out+i) z) (insert ((out+i : ℕ) : ℤ) r)
      (by omega) (fun w hw => hz w (List.mem_cons_of_mem _ hw))
    refine ih.mono (by have := h2q3opx_lit_cost z; simp [Expr.cost]; omega) ?_
    rintro σ' r' ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, fun y hy => ?_, fun j hj => ?_, fun w hw => h4 (Set.mem_insert_of_mem _ hw), fun j hj => ?_⟩
    · rw [h2 y (by omega), Function.update_apply, if_neg (by omega)]
    · rcases j with _ | j
      · simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [h2 (out+i) (by omega)]; simp
      · simp only [List.getElem_cons_succ]
        have := h3 j (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    · rcases j with _ | j
      · exact h4 (Set.mem_insert _ _)
      · have := h5 j (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

def h2q3opxY1Part (lits : List ℤ) :
    H2Q3OPPart 1 (fun A _ => A.lits) (fun _ _ => True) (H2Q3OPLitsSpec 7 lits) where
  lib _ := [h2q3opxStores 0 lits]
  len := 1
  hlen _ := rfl
  ent _ := 0
  spec A P base h hI _ := by
    have hb : A.lits = base := by simpa using h 0
    have hp : P[A.lits]? = some (h2q3opxStores 0 lits) := by
      rw [hb]; simpa using hI 0 (by simp)
    intro lim d μ r out hsp hstd hd hw
    refine IMeets.of_body hp ?_
    have hw' : ∀ z ∈ lits, |z| ≤ lim.word := fun z hz => by
      rw [Int.abs_eq_natAbs]; exact hw z hz
    have := h2q3opx_stores_ends (P := P) (d := d) hstd out lits 0 μ r (by simpa using hsp) hw'
    refine this.mono (by omega) ?_
    rintro σ' r' ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, h4, ?_, ?_⟩
    · intro y hy
      simp only [Outside] at hy
      exact h2 y (by omega)
    · intro i hi hi2
      have := h5 i.toNat (by omega)
      have e : ((out + 0 + i.toNat : ℕ) : ℤ) = out + i := by omega
      rw [e] at this
      simpa using this
    · intro i hi
      simpa using h3 i hi

theorem h2q3op_y1_lits_done : type_of% @h2q3op_y1_lits :=
  ⟨7, fun lits => ⟨h2q3opxY1Part lits⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3op_y1_lits_done

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsFmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `shells`: formats and procedure specifications

The shells stage `H2ADicted' → H2Q3OCat` (`frontierH2Q3O_shells`) writes
* per `(τ,f,t ≤ L)` the nested catalog `((G.fam τ).U f).catalog t` (`H2Q3OCatAt`, histories in
  fixed-width words `h2Q3HistWords L`), and
* per request `z` and unit `f`: the shell index of every unit site and the prefix index at every
  depth (`H2Q3OShellAt`),
then the record `[fr,rd,cat,sh,pre]`.

| part | procedure | calls | size |
|---|---|---|---|
| X1 | `ssub(n, par, k, out)`: the masks of `maskCandidates (sites \ par) k` (`enumerateMaskSublists` order: skip the first site, then take it) | – | S/M |
| X2 | `sgreedy(n, ca, nc, qa, nq, R, ws, out)`: `runGreedyMasks cs R qs.toFinset` (scores by `coveredQueries`, ties to the first candidate as `List.argmax`, `dropCovered` on a copy of the pool) | – | M |
| X3 | `schild(n, h, b, par, ws, out)`: `buildMaskChildren (finRange n) par h b`: two `ssub` calls (candidates `b-|par|`, pool `h-|par|`), `localMaskRounds` (binomials as the `ssub` counts; one division by repeated subtraction), `sgreedy`, then `par ∪ ·` | X1, X2 | S |
| X4 | `scat(n, L, u, ws, idx, out)`: all levels `t ≤ L` of `buildNestedMaskCatalog`: level `t` expands every history of level `t-1` (`schild`), writes `[child, parent.1, parent.2…]` padded to `L+2` | X3 | M |
| X5 | `sreq(r₀, z, cat, sh, pre, ws)`: request `z`: per unit the query letters (`qunit`'s letter part: descriptor + partition rows), the private mask, `fullPath` (first level-`L` history inside it), the shells (`-1` for sites in none) and the prefix index at every depth (`finIdxOf?` of `histTrunc`) | – | M |
| X6 | `sdrv`: read the a2 record and the geometry header, per `(τ,f)` `scat`, per `z` `sreq`, then the record | X4, X5 | M |
| math | `h2Q3OS_cost` (regular-set clock, with `hFε`), `h2Q3OS_caps` (every input) | | M, S |

**Reuse.**
* Catalog semantics: `maskCandidates`, `runGreedyMasks`, `localMaskRounds(_le)`,
  `buildMaskChildren(_spec)`, `buildNestedMaskCatalog(_spec)`, the counted variants
  `runGreedyMasksCounted_spec` and `buildNestedMaskCatalogCounted` (MaskCatalog), which give the
  test counts `≤ 9(n+2)·8^n` per parent.
* `fullPath` and prefix indices from catalog words: the samples P2a lemmas
  (`FrontierH2_Q3_SamplesP2aSem`: `h2q3s2aFirst`, `h2q3s2aFp`, the `finIdxOf?`/`histTrunc`
  lemma, `h2q3s2a_mask_sdiff` for the shells), on exactly the `h2Q3HistWords` layout.
* Query letters: the letter half of `qunit` (`H2Q3NQunitL`, FrontierH2_Q3_OwnersLib).
* Cost: `h2Q3S_cost_done` (`2^{O(n_f)} ≤ Dm^{O(|c|/F)}` with `hFε`), `h2q3nic_absorb` (requests
  times `Dm^{1/(5·10^11)}`), `h2q3nsc_absorb`; caps: `h2Q3S_caps_done` (`2^{sites} ≤ (4sp)^{11}`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## Objects -/

/-- The objects of the shells stage: the a2 dictionary and geometry, the uniform `L` and `nmax`
of the geometry header, the a2 record `r₀` and its frontier `fr₀`. -/
structure H2Q3OSObj (C : MixCert) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) where
  D : H2ADict x hp
  hc : D.AnchorsCapped
  F : ℕ
  T : ℕ
  G : H2MGeom D hc F T
  L : ℕ
  nmax : ℕ
  r₀ : ℕ
  fr₀ : ℕ

namespace H2Q3OSObj

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp)

/-- The input facts: a2's output at `r₀` and the uniform `L`, `nmax`. -/
def Rec (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ)
    (live : Set ℤ) : Prop :=
  H2ADictedAt' C Q ps o.D o.hc o.G lim hn source plan b hb mem live o.r₀ o.fr₀ ∧
    ∀ τ, (o.G.fam τ).L = o.L ∧ (o.G.fam τ).nmax = o.nmax

/-- The unit of `(τ, f)`. -/
abbrev U (τ : Fin o.T) (f : Fin o.F) : UnitSpec := (o.G.fam τ).U f

/-- The partition picked by request `z`. -/
def tau (z : Fin (h2QReqs x hp)) : Fin o.T := o.G.pick (o.D.query z)

end H2Q3OSObj

/-- (proved) `H2ADicted'` is `H2Q3OSObj.Rec` for some objects. -/
theorem h2q3os_pre_iff {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} :
    H2ADicted' C Q ps lim x hp hn source plan b hb mem live r fr ↔
      ∃ o : H2Q3OSObj C x hp, o.r₀ = r ∧ o.fr₀ = fr ∧
        o.Rec Q ps lim hn source plan b hb mem live := by
  constructor
  · rintro ⟨D,hc,F,T,G,h⟩
    have h' := h
    obtain ⟨-,⟨-,-,-,-,e,-,-,-,-,-,-,⟨L,nmax,-,-,-,-,-,-,hLn,-⟩⟩,-⟩ := h'
    exact ⟨⟨D,hc,F,T,G,L,nmax,r,fr⟩,rfl,rfl,h,hLn⟩
  · rintro ⟨o,rfl,rfl,h,-⟩
    exact ⟨o.D,o.hc,o.F,o.T,o.G,h⟩

/-! ## Sizes, work and words -/

/-- Work of the nested catalog of a unit with `n` sites and depth `L`: per level, per parent
`≤ 9(n+2)·8^n` tests (`localMaskStepCap`) and `≤ (n+2)^L·2^n` parents (`h2Q3S_cat_len`), plus
the history words. -/
def h2Q3OSCatW (n L : ℕ) : ℕ := (L+2)^2*(n+2)^(L+2)*16^n

/-- Work of `schild` (one parent). -/
def h2Q3OSChildW (n : ℕ) : ℕ := 16*(n+2)^2*8^n

/-- Work of one unit of one request: `fullPath` and the prefix indices scan the catalogs
(`≤ (n+2)^t·2^n` histories of `L+2` words at depth `t`), the shells `n·(L+1)`. -/
def h2Q3OSReqW (n L : ℕ) : ℕ := (L+3)^3*(n+2)^(L+2)*2^n

/-- The scratch of `scat`/`schild` for units of at most `S` sites: candidates, pool, its copy and
the children, each `≤ (S+2)·2^S` masks. -/
def h2Q3OSWs (S : ℕ) : ℕ := 16*(S+2)*4^S

/-- The catalog cells of one unit. -/
def h2Q3OSCatCellsU (U : UnitSpec) : ℕ := ∑ t : Fin (U.L+1), (U.L+2)*(U.catalog t.val).length

/-- The per-request scratch of `sreq`. -/
def h2Q3OSReqWs {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp) :
    ℕ :=
  4*(h2QSites x hp+o.L+2)

/-- The work of request `z`. -/
def h2Q3OSReqWz {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp)
    (z : Fin (h2QReqs x hp)) : ℕ :=
  (∑ f, h2Q3OSReqW (o.U (o.tau z) f).n o.L)+(h2QSites x hp+1)*(o.F+1)

/-- The stage work. -/
def h2Q3OSWork {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp) :
    ℕ :=
  (∑ τ, ∑ f, h2Q3OSCatW (o.U τ f).n o.L)+(∑ z, h2Q3OSReqWz o z)+o.T*o.F*(o.L+2)+
    h2QReqs x hp*(o.F+1)*(o.nmax+o.L+2)+1

/-- The stage cells: catalog index and catalogs, shell and prefix tables, scratch, record. -/
def h2Q3OSCells {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp) :
    ℕ :=
  16+o.T*o.F*(o.L+1)*2+(∑ τ, ∑ f, h2Q3OSCatCellsU (o.U τ f))+
    h2QReqs x hp*o.F*(o.nmax+o.L+1)+h2Q3OSWs (h2QSites x hp)+h2Q3OSReqWs o+
    (h2QSites x hp+2)*2^(h2QSites x hp)

/-- The word bound: masks `< 2^{sites}`, the test counts, and the pointers. -/
def h2Q3OSWord (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℕ :=
  16^(h2QSites x hp)+(x.n+h2QSites x hp+2)^2

/-! ## Linking -/

/-- Entry addresses of the shells procedures. -/
structure H2Q3OSAddr where
  ssub : ℕ
  sgreedy : ℕ
  schild : ℕ
  scat : ℕ
  sreq : ℕ
  driver : ℕ

/-- A relocatable part of the shells library (as `H2Q3NIPart`). -/
structure H2Q3OSPart (m : ℕ) (own : H2Q3OSAddr → Fin m → ℕ)
    (Need Give : H2Q3OSAddr → Program → Prop) where
  lib : H2Q3OSAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3OSAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-! ## Specifications -/

/-- The masks of a list of site sets. -/
def h2Q3OSMasks {n : ℕ} (l : List (Finset (Fin n))) : List ℤ := l.map fun s => (h2Q3Mask s : ℤ)

/-- The sites outside `par`, in increasing order (the `rest` of `buildMaskChildren`). -/
def h2Q3OSRest {n : ℕ} (par : Finset (Fin n)) : List (Fin n) := (List.finRange n).filter (· ∉ par)

/-- (X1) `ssub(n, par, k, out)`: the masks of `maskCandidates (rest par) k` at `out`; returns
their number (`C(|rest|, k) ≤ 2^n`). -/
def H2Q3OSSubSpec (c : ℕ) (A : H2Q3OSAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d n k : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r : Set ℤ) (out : ℕ),
    out+2^n ≤ lim.space → Std lim → d+2 ≤ lim.depth → ((16^n : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.ssub d [(n : ℤ),(h2Q3Mask par : ℤ),(k : ℤ),(out : ℤ)] μ r (c*((n+1)*2^n+1))
      (fun ret μ' r' => ret = ((maskCandidates (h2Q3OSRest par) k).length : ℤ) ∧
        SameOutside μ μ' out (2^n) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' out (maskCandidates (h2Q3OSRest par) k).length ∧
        Seg μ' out (h2Q3OSMasks (maskCandidates (h2Q3OSRest par) k)))

/-- (X2) `sgreedy(n, ca, nc, qa, nq, R, ws, out)`: `runGreedyMasks cs R qs.toFinset` at `out`
(the pool is copied to `[ws, ws+|qs|)` and shrunk there); returns its length. -/
def H2Q3OSGreedySpec (c : ℕ) (A : H2Q3OSAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d n R : ℕ) (cs qs : List (Finset (Fin n))) (μ : ℕ → ℤ) (r : Set ℤ)
    (ca qa ws out : ℕ), qs.Nodup → Seg μ ca (h2Q3OSMasks cs) → Seg μ qa (h2Q3OSMasks qs) →
    oracleLightDenseSpan r ca cs.length → oracleLightDenseSpan r qa qs.length →
    ca+cs.length ≤ ws → qa+qs.length ≤ ws → ws+qs.length ≤ out → out+R ≤ lim.space →
    Std lim → d+2 ≤ lim.depth → ((16^n : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.sgreedy d [(n : ℤ),(ca : ℤ),(cs.length : ℤ),(qa : ℤ),(qs.length : ℤ),(R : ℤ),
      (ws : ℤ),(out : ℤ)] μ r (c*((n+1)*(R+1)*(cs.length+1)*(qs.length+1)))
      (fun ret μ' r' => ret = ((runGreedyMasks cs R qs.toFinset).length : ℤ) ∧
        SameOn (fun y => (y < ws ∨ ws+qs.length ≤ y) ∧ (y < out ∨ out+R ≤ y)) μ μ' ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' out (runGreedyMasks cs R qs.toFinset).length ∧
        Seg μ' out (h2Q3OSMasks (runGreedyMasks cs R qs.toFinset)))

/-- (X3) `schild(n, h, b, par, ws, out)`: `buildMaskChildren (finRange n) par h b` at `out`
(`≤ localMaskRounds ≤ (n+2)·2^n` masks, `localMaskRounds_le`); returns its length. -/
def H2Q3OSChildSpec (c : ℕ) (A : H2Q3OSAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d n h b : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r : Set ℤ) (ws out : ℕ),
    par.card ≤ b → b ≤ h → h ≤ n → ws+h2Q3OSWs n ≤ out → out+(n+2)*2^n ≤ lim.space →
    Std lim → d+4 ≤ lim.depth → ((16^n : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.schild d [(n : ℤ),(h : ℤ),(b : ℤ),(h2Q3Mask par : ℤ),(ws : ℤ),(out : ℤ)] μ r
      (c*h2Q3OSChildW n)
      (fun ret μ' r' => ret = ((buildMaskChildren (List.finRange n) par h b).length : ℤ) ∧
        SameOn (fun y => (y < ws ∨ ws+h2Q3OSWs n ≤ y) ∧ (y < out ∨ out+(n+2)*2^n ≤ y)) μ μ' ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' out (buildMaskChildren (List.finRange n) par h b).length ∧
        Seg μ' out (h2Q3OSMasks (buildMaskChildren (List.finRange n) par h b)))

/-- (X4) `scat(n, L, u, ws, idx, out)`: with the unit spec `[h, sizes 0..L]` at `u`, all levels
of the nested catalog: per `t ≤ L` the pair `[ptr_t, |catalog t|]` at `idx+2t` and the
histories at `ptr_t`, all in `[out, e)`; returns `e`. -/
def H2Q3OSCatSpec (c : ℕ) (A : H2Q3OSAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (μ : ℕ → ℤ) (r : Set ℤ) (u ws idx out : ℕ),
    Seg μ u ((U.h : ℤ) :: (List.range (U.L+1)).map fun t => ((U.sizes t : ℕ) : ℤ)) →
    oracleLightDenseSpan r u (U.L+2) → u+(U.L+2) ≤ ws → ws+h2Q3OSWs U.n ≤ idx →
    idx+2*(U.L+1) ≤ out → out+h2Q3OSCatCellsU U+(U.n+2)*2^U.n ≤ lim.space →
    Std lim → d+6 ≤ lim.depth → ((16^U.n : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.scat d [(U.n : ℤ),(U.L : ℤ),(u : ℤ),(ws : ℤ),(idx : ℤ),(out : ℤ)] μ r
      (c*h2Q3OSCatW U.n U.L)
      (fun ret μ' r' => ∃ e : ℕ, ret = (e : ℤ) ∧ out ≤ e ∧ e ≤ out+h2Q3OSCatCellsU U ∧
        SameOn (fun y => (y < ws ∨ ws+h2Q3OSWs U.n ≤ y) ∧
          (y < idx ∨ idx+2*(U.L+1) ≤ y) ∧ (y < out ∨ e+(U.n+2)*2^U.n ≤ y)) μ μ' ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' idx (2*(U.L+1)) ∧
        ∀ t : Fin (U.L+1), ∃ ptr : ℕ,
          Seg μ' (idx+2*t.val) [(ptr : ℤ),((U.catalog t.val).length : ℤ)] ∧
          Seg μ' ptr ((U.catalog t.val).flatMap (h2Q3HistWords U.L)) ∧ out ≤ ptr ∧
          ptr+(U.L+2)*(U.catalog t.val).length ≤ e ∧
          oracleLightDenseSpan r' ptr ((U.L+2)*(U.catalog t.val).length))

/-- (X5) `sreq(r₀, z, cat, sh, pre, ws)`: the shells and the prefix indices of request `z`,
every unit (`H2Q3OShellAt` at `z`), with the catalogs of `H2Q3OCatAt` at `cat` (below `ws`).
Writes only the `z`-slices of `sh` and `pre` and its scratch. -/
def H2Q3OSReqSpec (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3OSAddr)
    (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (cat sh pre ws e : ℕ) (z : Fin (h2QReqs x hp)),
    o.Rec Q ps lim hn source plan b hb mem live → H2Q3OCatAt o.G o.L mem live cat e →
    o.fr₀ ≤ cat → e ≤ sh → sh+h2QReqs x hp*o.F*o.nmax ≤ pre →
    pre+h2QReqs x hp*o.F*(o.L+1) ≤ ws →
    ws+h2Q3OSReqWs o ≤ lim.space → Std lim → d+4 ≤ lim.depth →
    ((h2Q3OSWord x hp : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.sreq d [(o.r₀ : ℤ),(z.val : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(ws : ℤ)] mem live
      (c*(h2Q3OSReqWz o z+(o.F+1)*(o.nmax+o.L+2)))
      (fun _ μ' r' =>
        SameOn (fun y => (y < ws ∨ ws+h2Q3OSReqWs o ≤ y) ∧
          (y < sh+z.val*o.F*o.nmax ∨ sh+(z.val+1)*o.F*o.nmax ≤ y) ∧
          (y < pre+z.val*o.F*(o.L+1) ∨ pre+(z.val+1)*o.F*(o.L+1) ≤ y)) mem μ' ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' (sh+z.val*o.F*o.nmax) (o.F*o.nmax) ∧
        oracleLightDenseSpan r' (pre+z.val*o.F*(o.L+1)) (o.F*(o.L+1)) ∧
        ∀ f : Fin o.F,
          (∀ (j : Fin (o.U (o.tau z) f).n) (e : Fin ((o.U (o.tau z) f).L+1)),
            j ∈ (o.U (o.tau z) f).shell (o.G.qword (o.tau z) (o.D.query z) f) e ↔
              μ' (sh+(z.val*o.F+f.val)*o.nmax+j.val) = (e.val : ℤ)) ∧
          ∀ t : Fin (o.L+1), μ' (pre+(z.val*o.F+f.val)*(o.L+1)+t.val) =
            h2Q3Prefix (o.U (o.tau z) f) t.val (o.G.qword (o.tau z) (o.D.query z) f))

/-- (X6) **The stage body** at `driver`. Cells below `fr₀` are unchanged; the record is the top
five cells. -/
def H2Q3OSDriverSpec (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3OSAddr)
    (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3OSObj C x hp),
    o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+8 ≤ lim.depth →
    o.fr₀+h2Q3OSCells o ≤ lim.space → ((h2Q3OSWord x hp : ℕ) : ℤ) ≤ lim.word →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' : ℕ),
        t ≤ c*(h2Q3OSWork o+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ o.fr₀ ≤ r' ∧ r'+5 ≤ o.fr₀+h2Q3OSCells o ∧
        out.mem r' = ((r'+5 : ℕ) : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < o.fr₀, out.mem z = mem z) ∧
        H2Q3OCat C Q ps lim x hp hn source plan b hb out.mem live' r' (r'+5)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `shells`: part stubs, the kit, the stage and the composition

Part stubs (sizes from OWNER_SHELLS_POLICY_PLAN.md):
* X1 `h2q3os_x1_ssub` (S/M, ~250), X2 `h2q3os_x2_sgreedy` (M, ~350), X3 `h2q3os_x3_schild`
  (S, ~250), X4 `h2q3os_x4_scat` (M, ~350), X5 `h2q3os_x5_sreq` (M, ~400; may split off the
  `fullPath`/prefix scan), X6 `h2q3os_x6_driver` (M, ~350);
* math: `h2q3os_cost` (M, ~250), `h2q3os_caps` (S, ~150).

Proved here: `h2q3os_kit`, `H2Q3OSKit.driver_spec`, `h2q3osStage`,
`frontierH2Q3O_shells_of_parts : type_of% @frontierH2Q3O_shells`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## Native parts -/

/-- (X1, S/M) `ssub`. -/
theorem h2q3os_x1_ssub : ∃ c : ℕ,
    Nonempty (H2Q3OSPart 1 (fun A _ => A.ssub) (fun _ _ => True) (H2Q3OSSubSpec c)) := by
  sorry

/-- (X2, M) `sgreedy`. -/
theorem h2q3os_x2_sgreedy : ∃ c : ℕ,
    Nonempty (H2Q3OSPart 1 (fun A _ => A.sgreedy) (fun _ _ => True) (H2Q3OSGreedySpec c)) := by
  sorry

/-- (X3, S) `schild`, calling `ssub` and `sgreedy`. -/
theorem h2q3os_x3_schild (c1 c2 : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3OSPart 1 (fun A _ => A.schild)
      (fun A P => H2Q3OSSubSpec c1 A P ∧ H2Q3OSGreedySpec c2 A P) (H2Q3OSChildSpec c)) := by
  sorry

/-- (X4, M) `scat`, calling `schild`. -/
theorem h2q3os_x4_scat (c3 : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3OSPart 1 (fun A _ => A.scat) (H2Q3OSChildSpec c3) (H2Q3OSCatSpec c)) := by
  sorry

/-- (X5, M) `sreq`. -/
theorem h2q3os_x5_sreq (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) : ∃ c : ℕ,
    Nonempty (H2Q3OSPart 1 (fun A _ => A.sreq) (fun _ _ => True) (H2Q3OSReqSpec C Q ps c)) := by
  sorry

/-- (X6, M) the driver, calling `scat` and `sreq`. Layout from `fr₀`: the catalog index
`T·F·(L+1)·2`, the catalogs, `sh`, `pre`, the scratch `h2Q3OSWs sites`, finally the record. -/
theorem h2q3os_x6_driver (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (c4 c5 : ℕ) :
    ∃ c : ℕ, Nonempty (H2Q3OSPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3OSCatSpec c4 A P ∧ H2Q3OSReqSpec C Q ps c5 A P)
      (H2Q3OSDriverSpec C Q ps c)) := by
  sorry

/-! ## Math parts -/

/-- (M) **The regular-set clock.** On the regular set of `max Q.N N` (`F = Q.F`, `Sized`,
`UnitMatches`): `n_f ≤ |c|·h_f+2`, `h_f ≤ mass/F+1`, so `16^{n_f}·(n_f+2)^{L+2} ≤
O(1)·Dm^{6|c|/F}·polylog ≤ Dm^{ε/8}` (`hFε`, as `h2Q3S_cost_done`); `T ≤ |I|^{F-1}`; the request
terms are `reqs·F·Dm^{ε/8}·polylog`, absorbed by `h2q3nic_absorb` (`ε/8 ≤ 1/(5·10^11)`). -/
theorem h2q3os_cost (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1/10^11) (hFε : h2Q3MargConst C ≤ ε*Q.F) : ∃ K₁ N : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OSObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3OSWork o ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  sorry

/-- (S) **Every-input caps** from `H2MGeoCap` (`F ≤ sites`, `L+1 ≤ |sizes|`,
`T·(nmax+1)^{F(L+1)} ≤ n+sites+1`), `n_f ≤ sites` (partition rows, `H2MGeomAt`) and
`2^{sites} ≤ (4sp)^{11}` (as `h2Q3S_caps_done`). -/
theorem h2q3os_caps (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) : ∃ s k : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OSObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Q3OSWork o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3OSCells o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3OSWord x hp ≤ polyBound s k (foldedScratchOracleTask.pars x) := by
  sorry

/-! ## The kit (proved) -/

/-- All shells parts with their constants. -/
structure H2Q3OSKit (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) where
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  X1 : H2Q3OSPart 1 (fun A _ => A.ssub) (fun _ _ => True) (H2Q3OSSubSpec c1)
  X2 : H2Q3OSPart 1 (fun A _ => A.sgreedy) (fun _ _ => True) (H2Q3OSGreedySpec c2)
  X3 : H2Q3OSPart 1 (fun A _ => A.schild)
    (fun A P => H2Q3OSSubSpec c1 A P ∧ H2Q3OSGreedySpec c2 A P) (H2Q3OSChildSpec c3)
  X4 : H2Q3OSPart 1 (fun A _ => A.scat) (H2Q3OSChildSpec c3) (H2Q3OSCatSpec c4)
  X5 : H2Q3OSPart 1 (fun A _ => A.sreq) (fun _ _ => True) (H2Q3OSReqSpec C Q ps c5)
  X6 : H2Q3OSPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3OSCatSpec c4 A P ∧ H2Q3OSReqSpec C Q ps c5 A P) (H2Q3OSDriverSpec C Q ps c6)

/-- (proved) The kit from the parts. -/
theorem h2q3os_kit (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) :
    Nonempty (H2Q3OSKit C Q ps) := by
  obtain ⟨c1, ⟨X1⟩⟩ := h2q3os_x1_ssub
  obtain ⟨c2, ⟨X2⟩⟩ := h2q3os_x2_sgreedy
  obtain ⟨c3, ⟨X3⟩⟩ := h2q3os_x3_schild c1 c2
  obtain ⟨c4, ⟨X4⟩⟩ := h2q3os_x4_scat c3
  obtain ⟨c5, ⟨X5⟩⟩ := h2q3os_x5_sreq C Q ps
  obtain ⟨c6, ⟨X6⟩⟩ := h2q3os_x6_driver C Q ps c4 c5
  exact ⟨⟨c1,c2,c3,c4,c5,c6,X1,X2,X3,X4,X5,X6⟩⟩

namespace H2Q3OSKit

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} (K : H2Q3OSKit C Q ps)

/-- Slot offsets of the six libraries. -/
def o2 : ℕ := K.X1.len
def o3 : ℕ := K.o2+K.X2.len
def o4 : ℕ := K.o3+K.X3.len
def o5 : ℕ := K.o4+K.X4.len
def o6 : ℕ := K.o5+K.X5.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3OSAddr where
  ssub := base+K.X1.ent 0
  sgreedy := base+K.o2+K.X2.ent 0
  schild := base+K.o3+K.X3.ent 0
  scat := base+K.o4+K.X4.ent 0
  sreq := base+K.o5+K.X5.ent 0
  driver := base+K.o6+K.X6.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.X1.lib (K.addr base) ++ (K.X2.lib (K.addr base) ++ (K.X3.lib (K.addr base) ++
    (K.X4.lib (K.addr base) ++ (K.X5.lib (K.addr base) ++ K.X6.lib (K.addr base)))))

/-- (proved) The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3OSDriverSpec C Q ps K.c6 (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨h1, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2, h⟩ := h2Q3S_installed_append h
  obtain ⟨h3, h⟩ := h2Q3S_installed_append h
  obtain ⟨h4, h⟩ := h2Q3S_installed_append h
  obtain ⟨h5, h6⟩ := h2Q3S_installed_append h
  simp only [K.X1.hlen, K.X2.hlen, K.X3.hlen, K.X4.hlen, K.X5.hlen] at h2 h3 h4 h5 h6
  have g1 : H2Q3OSSubSpec K.c1 A P := K.X1.spec A P base (fun i => by fin_cases i; rfl) h1 trivial
  have g2 : H2Q3OSGreedySpec K.c2 A P := K.X2.spec A P (base+K.o2)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2]) h2) trivial
  have g3 : H2Q3OSChildSpec K.c3 A P := K.X3.spec A P (base+K.o3)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3]; omega) h3)
    ⟨g1, g2⟩
  have g4 : H2Q3OSCatSpec K.c4 A P := K.X4.spec A P (base+K.o4)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3, o4]; omega) h4) g3
  have g5 : H2Q3OSReqSpec C Q ps K.c5 A P := K.X5.spec A P (base+K.o5)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5]; omega) h5) trivial
  exact K.X6.spec A P (base+K.o6) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6]; omega) h6) ⟨g4, g5⟩

end H2Q3OSKit

/-! ## The stage (proved) -/

set_option maxHeartbeats 4000000 in
/-- (proved) The shells stage from the kit, the regular-set cost and the caps. -/
def h2q3osStage (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (K : H2Q3OSKit C Q ps)
    (K₁ N s k : ℕ)
    (hcost : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OSObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3OSWork o ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OSObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Q3OSWork o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3OSCells o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3OSWord x hp ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
    H2QStage (H2ADicted' C Q ps) (H2Q3OCat C Q ps) where
  lib := K.lib
  entry := K.o6+K.X6.ent 0
  K := K.c6*(K₁+1)
  N := N
  g pars := K.c6*(polyBound s k pars+1)
  need pars := ⟨polyBound (s+7) k pars, polyBound (s+7) k pars, 8⟩
  need_poly := ⟨s+7, k, fun pars => ⟨le_rfl, le_rfl, by
    show 8 ≤ polyBound (s+7) k pars
    have := h2Q3S_polyBound_ge (s+7) k pars
    have h7 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨o, rfl, rfl, hRec⟩ := h2q3os_pre_iff.mp hPre
    obtain ⟨hWk, hCl, hWd⟩ := hcap lim x hp hn source plan b hb mem live o hRec
    have hW := hNeed.word
    have hC := hNeed.cells
    have hSp := hNeed.space
    have hD := hNeed.depth
    simp only at hW hC hD
    set pars := foldedScratchOracleTask.pars x with hpars
    have hle := h2Q3S_polyBound_le s k pars
    have h2s := h2Q3S_polyBound_ge (s+7) k pars
    have h27 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstd : Std lim := ⟨hSp, by
      have : ((100 : ℕ) : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast (by omega)
      push_cast at this
      linarith⟩
    have hwd : ∀ n : ℕ, n ≤ polyBound s k pars → (n : ℤ) ≤ lim.word := by
      intro n hn'
      have : (n : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast hn'.trans hle
      linarith
    obtain ⟨body,hbody,out,t,live',r',ht,hexec,hret,hfr,hcells,hrec,hlive,hkeep,hVals⟩ :=
      K.driver_spec hInst lim d x hp hn source plan b hb mem live o hRec hstd (by omega)
        (by have := hCl.trans hle; omega) (hwd _ hWd)
    have hc2 := hCl.trans hle
    refine ⟨body, ?_, out, t, live', r', r'+5, ?_, hexec, hret, hfr, by omega,
      (show r'+5 ≤ o.fr₀+polyBound (s+7) k pars by omega), hrec, hlive, hkeep, hVals⟩
    · simpa [H2Q3OSKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hRg
      · have hWk' : h2Q3OSWork o ≤ K₁*(h2Env pars+1) :=
          hcost lim x hp hn source plan b hb mem live o hRec hRg
        have h2 := Nat.mul_le_mul_left K.c6 (Nat.add_le_add_right hWk' 1)
        rw [Nat.add_zero]
        have h4 : K.c6*(K₁*(h2Env pars+1)+1) ≤ K.c6*(K₁+1)*(h2Env pars+1) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; nlinarith
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.c6 (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.c6*(polyBound s k pars+1)) (K.c6*(K₁+1)*(h2Env pars+1))
        omega

/-- (shells, proved from the parts) -/
theorem frontierH2Q3O_shells_of_parts : type_of% @frontierH2Q3O_shells :=
  fun C Q ps ε hε hε1 hFε => by
  obtain ⟨K₁, N, hcost⟩ := h2q3os_cost C Q ps ε hε hε1 hFε
  obtain ⟨s, k, hcap⟩ := h2q3os_caps C Q ps
  obtain ⟨K⟩ := h2q3os_kit C Q ps
  exact ⟨h2q3osStage C Q ps K K₁ N s k hcost hcap⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3O_shells_of_parts

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsCapsFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells caps: the atoms of the a2 record (`h2q3osx_atoms`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Atoms of the shells object: `0 < F ≤ sites`, `0 < T ≤ n+sites+1`, `L+1 ≤ |sizes|`,
`nmax+1 ≤ n+sites+1`, `n_f ≤ sites`. -/
theorem h2q3osx_atoms {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3OSObj C x hp)
    (h : o.Rec Q ps lim hn source plan b hb mem live) :
    0 < o.F ∧ o.F ≤ h2QSites x hp ∧ 0 < o.T ∧ o.L+1 ≤ C.g.sizes.length ∧
    o.T ≤ x.n+h2QSites x hp+1 ∧ o.nmax+1 ≤ x.n+h2QSites x hp+1 ∧
    (∀ τ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp) := by
  obtain ⟨⟨hF, hNat, hcap, -, -⟩, hLn⟩ := h
  obtain ⟨ra, fra, dsc, geo, e, -, -, -, -, -, -, hgeo⟩ := hNat
  have hT : 0 < o.T := by
    by_contra hT
    have hT0 : o.T = 0 := Nat.eq_zero_of_not_pos hT
    have := o.G.pick (fun _ => none)
    rw [hT0] at this
    exact this.elim0
  have hτ0 : Fin o.T := ⟨0, hT⟩
  have hLℓ : o.L+1 ≤ C.g.sizes.length := by
    have := (hcap.2 hτ0).1
    rwa [(hLn hτ0).1] at this
  have hcap2 := (hcap.2 hτ0).2
  rw [(hLn hτ0).2, (hLn hτ0).1] at hcap2
  have hexp : 1 ≤ o.F*(o.L+1) := Nat.mul_pos hF (Nat.succ_pos _)
  have hpow : o.nmax+1 ≤ (o.nmax+1)^(o.F*(o.L+1)) := by
    calc o.nmax+1 = (o.nmax+1)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hexp
  refine ⟨hF, hcap.1, hT, hLℓ, ?_, ?_, ?_⟩
  · calc o.T = o.T*1 := (mul_one _).symm
      _ ≤ o.T*(o.nmax+1)^(o.F*(o.L+1)) := Nat.mul_le_mul_left _
          (Nat.one_le_pow _ _ (by omega))
      _ ≤ _ := hcap2
  · calc o.nmax+1 ≤ (o.nmax+1)^(o.F*(o.L+1)) := hpow
      _ ≤ o.T*(o.nmax+1)^(o.F*(o.L+1)) := Nat.le_mul_of_pos_left _ hT
      _ ≤ _ := hcap2
  · intro τ f
    obtain ⟨φ, -⟩ := h2q3nsm_geoEquiv o.G e mem live geo _ hgeo τ
    have hs : ∑ f, ((o.G.fam τ).U f).n = h2QSites x hp := by
      have := Fintype.card_congr φ
      simpa using this
    rw [← hs]
    exact Finset.single_le_sum (f := fun f => ((o.G.fam τ).U f).n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ f)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3osx_atoms

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsCostUnit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells cost: the per-unit real bounds
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- `CatW` and `ReqW` of a unit are `≤ Γ·Y^{ℓ+5}·D` from `25^n ≤ Xc·Y^4·D`, `n ≤ S`, `L+1 ≤ ℓ`. -/
theorem h2q3osc_unit (n L ℓ S : ℕ) (hn : n ≤ S) (hL : L+1 ≤ ℓ) (Xc D : ℝ) (hXc : 0 ≤ Xc)
    (h25 : (25 : ℝ)^n ≤ Xc*((S : ℝ)+1)^4*D) :
    ((h2Q3OSCatW n L : ℕ) : ℝ) ≤ ((ℓ : ℝ)+2)^3*2^(ℓ+1)*Xc*(((S : ℝ)+1)^(ℓ+5)*D) ∧
    ((h2Q3OSReqW n L : ℕ) : ℝ) ≤ ((ℓ : ℝ)+2)^3*2^(ℓ+1)*Xc*(((S : ℝ)+1)^(ℓ+5)*D) := by
  set Y : ℝ := (S : ℝ)+1 with hY
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hY1 : 1 ≤ Y := by rw [hY]; linarith
  have hn2 : (n : ℝ)+2 ≤ 2*Y := by
    have : (n : ℝ) ≤ S := by exact_mod_cast hn
    rw [hY]; linarith
  have hpow : ((n : ℝ)+2)^(L+2) ≤ (2*Y)^(ℓ+1) :=
    calc ((n : ℝ)+2)^(L+2) ≤ (2*Y)^(L+2) := pow_le_pow_left₀ (by positivity) hn2 _
      _ ≤ (2*Y)^(ℓ+1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hU0 : 0 ≤ Xc*Y^4*D := (by positivity : (0 : ℝ) ≤ 25^n).trans h25
  have h16 : (16 : ℝ)^n ≤ Xc*Y^4*D := (pow_le_pow_left₀ (by norm_num) (by norm_num) n).trans h25
  have h2 : (2 : ℝ)^n ≤ Xc*Y^4*D := (pow_le_pow_left₀ (by norm_num) (by norm_num) n).trans h25
  have hLℓ : (L : ℝ)+1 ≤ ℓ := by exact_mod_cast hL
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hL2 : ((L : ℝ)+2)^2 ≤ ((ℓ : ℝ)+2)^3 :=
    calc ((L : ℝ)+2)^2 ≤ ((ℓ : ℝ)+2)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ ((ℓ : ℝ)+2)^3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL3 : ((L : ℝ)+3)^3 ≤ ((ℓ : ℝ)+2)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hE : ((ℓ : ℝ)+2)^3*(2*Y)^(ℓ+1)*(Xc*Y^4*D) = ((ℓ : ℝ)+2)^3*2^(ℓ+1)*Xc*(Y^(ℓ+5)*D) := by
    rw [mul_pow]; ring
  constructor
  · unfold h2Q3OSCatW; push_cast
    calc ((L : ℝ)+2)^2*((n : ℝ)+2)^(L+2)*16^n ≤ ((ℓ : ℝ)+2)^3*(2*Y)^(ℓ+1)*(Xc*Y^4*D) :=
          mul_le_mul (mul_le_mul hL2 hpow (by positivity) (by positivity)) h16 (by positivity)
            (by positivity)
      _ = _ := hE
  · unfold h2Q3OSReqW; push_cast
    calc ((L : ℝ)+3)^3*((n : ℝ)+2)^(L+2)*2^n ≤ ((ℓ : ℝ)+2)^3*(2*Y)^(ℓ+1)*(Xc*Y^4*D) :=
          mul_le_mul (mul_le_mul hL3 hpow (by positivity) (by positivity)) h2 (by positivity)
            (by positivity)
      _ = _ := hE

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnerShellsCapsUnit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells caps: the unit terms below powers of `W = h2Q3SW ℓ S`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section Unit

variable (U : UnitSpec) (ℓ S : ℕ) (hn : U.n ≤ S) (hL : U.L+1 ≤ ℓ)

include hn hL in
theorem h2q3osx_catW : h2Q3OSCatW U.n U.L ≤ (h2Q3SW ℓ S)^(ℓ+7) := by
  have W2 := h2Q3SW_ge ℓ S
  have a1 : U.L+2 ≤ h2Q3SW ℓ S := by have := h2Q3SW_L U ℓ S hL; omega
  have a2 : (U.n+2)^(U.L+2) ≤ (h2Q3SW ℓ S)^(ℓ+1) :=
    (Nat.pow_le_pow_left (h2Q3SW_n U ℓ S hn) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have a3 : 16^U.n ≤ (h2Q3SW ℓ S)^4 := h2Q3SW_pw U ℓ S hn 16 4 (by norm_num)
  unfold h2Q3OSCatW
  calc (U.L+2)^2*(U.n+2)^(U.L+2)*16^U.n
      ≤ (h2Q3SW ℓ S)^2*(h2Q3SW ℓ S)^(ℓ+1)*(h2Q3SW ℓ S)^4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left a1 2) a2) a3
    _ = _ := by ring

include hn hL in
theorem h2q3osx_reqW : h2Q3OSReqW U.n U.L ≤ (h2Q3SW ℓ S)^(ℓ+7) := by
  have W2 := h2Q3SW_ge ℓ S
  have a1 : U.L+3 ≤ h2Q3SW ℓ S := by have := h2Q3SW_L U ℓ S hL; omega
  have a2 : (U.n+2)^(U.L+2) ≤ (h2Q3SW ℓ S)^(ℓ+1) :=
    (Nat.pow_le_pow_left (h2Q3SW_n U ℓ S hn) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have a3 : 2^U.n ≤ h2Q3SW ℓ S := h2Q3SW_two U ℓ S hn
  unfold h2Q3OSReqW
  calc (U.L+3)^3*(U.n+2)^(U.L+2)*2^U.n
      ≤ (h2Q3SW ℓ S)^3*(h2Q3SW ℓ S)^(ℓ+1)*(h2Q3SW ℓ S) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left a1 3) a2) a3
    _ = (h2Q3SW ℓ S)^(ℓ+5) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

include hn hL in
theorem h2q3osx_cellsU : h2Q3OSCatCellsU U ≤ (h2Q3SW ℓ S)^(ℓ+7) := by
  have W2 := h2Q3SW_ge ℓ S
  have c := h2Q3SW_catS U ℓ S hn hL
  have a1 : U.L+2 ≤ h2Q3SW ℓ S := by have := h2Q3SW_L U ℓ S hL; omega
  have e : h2Q3OSCatCellsU U = (U.L+2)*h2Q3SCatS U := by
    unfold h2Q3OSCatCellsU h2Q3SCatS
    rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun t => (U.catalog t).length)]
  rw [e]
  calc (U.L+2)*h2Q3SCatS U ≤ (h2Q3SW ℓ S)*(h2Q3SW ℓ S)^(ℓ+1) := Nat.mul_le_mul a1 c
    _ = (h2Q3SW ℓ S)^(ℓ+2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end Unit

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3osx_cellsU

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopGlueA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_glue`, the small facts
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2q3k1at_bits_lt {n : ℕ} (b : Fin n → Bool) : h2q3k1aBits b < 2^n := by
  rw [h2q3k1ab_bits_eq]; exact (walshWordIndex n b).isLt

theorem h2q3k1at_mask_eq {M k : ℕ} (Q : WalshBandBlock M k) :
    selectorPhysicalGoodMask Q = h2q3k1aMask Q.1 := by
  rw [← h2q3k1ab_mask_wwi]; rfl

/-- The inverse translation xors the bits with the shift rank. -/
theorem h2q3k1at_bits_shift {M : ℕ} (s : Fin M → ZMod 2) (h : Fin M → Bool) :
    h2q3k1aBits ((walshMiddleShift s).symm h) = h2q3k1aBits h ^^^ shiftRank M s := by
  rw [h2q3k1ab_bits_eq, h2q3k1ab_bits_eq, walshMiddleShift_symm_xor_rank]; rfl

/-- A mask of the sorted list is the mask of a good block. -/
theorem h2q3k1at_mem_sorted {M k : ℕ} (Q : WalshBandBlock M k) :
    h2q3k1aMask Q.1 ∈ h2q3k1a2Sorted M k ↔ Q ∈ selectorPhysicalGoodCatalog M k := by
  unfold h2q3k1a2Sorted
  rw [Finset.mem_sort, Finset.mem_map]
  constructor
  · rintro ⟨R, hR, hRQ⟩
    have : R = Q := selectorPhysicalGoodMask.injective
      (hRQ.trans (h2q3k1at_mask_eq Q).symm)
    exact this ▸ hR
  · intro hQ
    exact ⟨Q, hQ, h2q3k1at_mask_eq Q⟩

/-- The rank of a good mask. -/
theorem h2q3k1at_rank {M k : ℕ} (Q : WalshBandBlock M k)
    (hQ : Q ∈ selectorPhysicalGoodCatalog M k) :
    (h2q3k1a2Sorted M k)[(h2q3k1a2Sorted M k).idxOf (h2q3k1aMask Q.1)]? =
      some (h2q3k1aMask Q.1) := by
  have hm := (h2q3k1at_mem_sorted Q).2 hQ
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm)]
  simp

/-- The source table of a non-good block vanishes after the transform. -/
theorem h2q3k1at_transform_zero {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (slab bandNo : ℕ) (right : Bool)
    (Q : WalshBandBlock (mid x hp) (outer x hp))
    (hQ : Q ∉ selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
    (nb a : Fin (outer x hp) → Bool) (h : (Fin (mid x hp) → Bool) × (Fin (mid x hp) → Bool)) :
    walshTransformBand (h2q3k1a2Phys hp source slab bandNo right) Q nb a h = 0 := by
  unfold walshTransformBand h2q3k1a2Phys OraclePackedLayout.physicalWalshBand
  have : ¬ Q ∈ selectorPhysicalGoodCatalog
      (oracleUnitPackedLayout x (slab*(x.n*x.n)) hp).middleBits (outer x hp) := hQ
  refine Finset.sum_eq_zero fun i _ => ?_
  split
  · rename_i hh; exact absurd hh this
  · simp

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandTopGlue` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_glue` (`_done`)

The cell of a block `Q` is read at its rank `ρ`, the source at the xor of the middle bits with the
shift ranks, the gate at `ρ·2^M + h_side`. Blocks that are not good have rank `-1` and a zero
source.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2q3k1at_glue_done : type_of% @h2q3k1at_glue := by
  intro x _ hp source plan b hb right slab bandNo mem μ' live tb rk src gt s t hcat hsrc hgate hs ht
    hcell Q nb a h
  have hm := h2q3k1ab_mask_lt Q.1
  have hc := hcell _ hm _ (h2q3k1at_bits_lt nb) _ (h2q3k1at_bits_lt a) _ (h2q3k1at_bits_lt h.1)
    _ (h2q3k1at_bits_lt h.2)
  unfold h2q3k1aCell
  rw [hc]
  by_cases hQ : Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp)
  · have hmem := (h2q3k1at_mem_sorted Q).2 hQ
    have hrk := h2q3k1at_rank Q hQ
    simp only [if_pos hmem, Int.toNat_natCast]
    rw [if_neg (by omega)]
    have hg := hgate Q hQ _ hrk
    have hv := hsrc.1 Q hQ _ hrk nb a ((walshMiddleShift (plan.shiftsL.get (finProdFinEquiv.symm ⟨b,hb⟩).1)).symm h.1,
      (walshMiddleShift (plan.shiftsR.get (finProdFinEquiv.symm ⟨b,hb⟩).2)).symm h.2)
    unfold h2q3k1a2RIdx at hv
    simp only [h2q3k1at_bits_shift, ← hs, ← ht] at hv
    simp only [Nat.add_assoc] at hv hg ⊢
    rw [hv]
    unfold h2q3k1atGated walshRegionalSourceGatedBand walshMaskBandByBlock walshTranslatedBand
    cases right
    · have := hg h.1
      simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one] at this ⊢
      rw [this]
      unfold h2q3k1a2Gate
      rw [List.getD_eq_getElem _ _ (Fin.isLt _)]
      simp only [List.get_eq_getElem]
      split_ifs <;> simp
    · have := hg h.2
      simp only [↓reduceIte] at this ⊢
      rw [this]
      unfold h2q3k1a2Gate
      rw [List.getD_eq_getElem _ _ (Fin.isLt _)]
      simp only [List.get_eq_getElem]
      split_ifs <;> simp
  · have hmem : h2q3k1aMask Q.1 ∉ h2q3k1a2Sorted (mid x hp) (outer x hp) :=
      fun h' => hQ ((h2q3k1at_mem_sorted Q).1 h')
    simp only [if_neg hmem]
    rw [if_pos (by norm_num)]
    unfold h2q3k1atGated walshRegionalSourceGatedBand walshMaskBandByBlock walshTranslatedBand
    simp only [h2q3k1at_transform_zero hp source slab bandNo right Q hQ, ite_self]

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3k1at_glue_done

end

-- ported by pkg/scripts/port.py
